#!/usr/bin/env bash
# Install and build everything the benchmark of adglib/bench needs, on a Linux
# server (Debian/Ubuntu or similar; macOS works too).  Idempotent: each step is
# skipped when its result is already there.
#
#   adglib/bench/setup.sh            # all the steps
#   adglib/bench/setup.sh rocq larus_geo  # only some of them
#
# Steps: check, sources, rocq, geocoq, larus_geo
#
# Environment (all optional):
#   BENCH_HOME   where the other repositories and tools go (default ~/adglib-bench)
#   TARSKI2IMO   the Tarski2IMO checkout (default $BENCH_HOME/Tarski2IMO; cloned if missing)
#   LARUS_HOME   the Larus checkout      (default $BENCH_HOME/Larus; cloned if missing)
#   OPAM_SWITCH  the opam switch for Rocq (default adglib-bench)
#   JOBS         parallel build jobs (default: number of cores)
set -euo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"              # ADGLib-Theorems
BENCH_HOME="${BENCH_HOME:-$HOME/adglib-bench}"
TARSKI2IMO="${TARSKI2IMO:-$BENCH_HOME/Tarski2IMO}"
LARUS_HOME="${LARUS_HOME:-$BENCH_HOME/Larus}"
OPAM_SWITCH="${OPAM_SWITCH:-adglib-bench}"
JOBS="${JOBS:-$(getconf _NPROCESSORS_ONLN)}"

# Pinned versions (those of the reference runs).
TARSKI2IMO_URL=https://github.com/janicicpredrag/Tarski2IMO.git
TARSKI2IMO_REV=main
GEOCOQ_URL=git+https://github.com/GeoCoq/GeoCoq.git
LARUS_URL=https://github.com/janicicpredrag/Larus.git
LARUS_REV=master
OCAML_VERSION=5.3.0
ROCQ_VERSION=9.1.1
ROCQ_STDLIB_VERSION=9.1.0

mkdir -p "$BENCH_HOME"
say() { printf '\n== %s\n' "$*"; }
have() { command -v "$1" >/dev/null 2>&1; }

step_check() {
  say "check: the system tools"
  local missing=""
  for t in git python3 make gcc g++ curl unzip; do
    have "$t" || missing="$missing $t"
  done
  have opam || missing="$missing opam"
  if [ -n "$missing" ]; then
    echo "missing:$missing"
    echo "On Debian/Ubuntu:"
    echo "  sudo apt install git python3 build-essential curl unzip opam libgmp-dev libffi-dev libncurses-dev pkg-config zlib1g-dev"
    exit 1
  fi
  echo "ok"
}

step_sources() {
  say "sources: Tarski2IMO ($TARSKI2IMO_REV) and Larus ($LARUS_REV)"
  if [ ! -d "$TARSKI2IMO/.git" ]; then
    git clone "$TARSKI2IMO_URL" "$TARSKI2IMO"
  fi
  git -C "$TARSKI2IMO" fetch -q origin
  git -C "$TARSKI2IMO" checkout -q "$TARSKI2IMO_REV"
  git -C "$TARSKI2IMO" pull -q --ff-only || true
  echo "Tarski2IMO at $(git -C "$TARSKI2IMO" rev-parse --short HEAD)"
  if [ ! -d "$LARUS_HOME/.git" ]; then
    git clone "$LARUS_URL" "$LARUS_HOME"
  fi
  git -C "$LARUS_HOME" fetch -q origin
  git -C "$LARUS_HOME" checkout -q "$LARUS_REV"
  git -C "$LARUS_HOME" pull -q --ff-only || true
  echo "Larus at $(git -C "$LARUS_HOME" rev-parse --short HEAD)"
}

opam_env() { eval "$(opam env --switch="$OPAM_SWITCH" --set-switch)"; }

step_rocq() {
  say "rocq: opam switch $OPAM_SWITCH with Rocq $ROCQ_VERSION"
  [ -d "$HOME/.opam" ] || opam init -y --bare --disable-sandboxing
  if ! opam switch list -s | grep -qx "$OPAM_SWITCH"; then
    opam switch create -y "$OPAM_SWITCH" "ocaml-base-compiler.$OCAML_VERSION"
  fi
  opam_env
  opam repo add -y --this-switch rocq-released https://rocq-prover.org/opam/released 2>/dev/null || true
  opam install -y -j "$JOBS" "rocq-core.$ROCQ_VERSION" "rocq-stdlib.$ROCQ_STDLIB_VERSION" \
    dune
  rocq --version
}

step_geocoq() {
  say "geocoq: GeoCoq and the classes of ADGlib"
  opam_env
  cd "$ROOT"
  for p in coinc axioms main; do
    opam pin add -n -y "coq-geocoq-$p.dev" "$GEOCOQ_URL"
  done
  opam install -y -j "$JOBS" coq-geocoq-main
  adglib/build.sh
}

step_larus_geo() {
  say "larus_geo: Larus (Larus/geo, larus -egeo), compiled"
  TARSKI2IMO="$TARSKI2IMO" LARUS="$LARUS_HOME/larus" python3 "$ROOT/adglib/larus_geo/run.py" build
}

STEPS="${*:-check sources rocq geocoq larus_geo}"
for s in $STEPS; do "step_$s"; done

cat > "$BENCH_HOME/env.sh" <<EOF
# source this file before adglib/bench/run.sh
export BENCH_HOME="$BENCH_HOME"
export TARSKI2IMO="$TARSKI2IMO"
export TPTP_ADGLIB="$TARSKI2IMO/TPTP-ADGlib"
export LARUS="$LARUS_HOME/larus"
export OPAM_SWITCH="$OPAM_SWITCH"
eval "\$(opam env --switch=$OPAM_SWITCH --set-switch)"
EOF
say "done; environment in $BENCH_HOME/env.sh"
