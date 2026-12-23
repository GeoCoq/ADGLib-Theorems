#!/usr/bin/env bash
# Run the benchmark of the TPTP-ADGlib conjectures (Tarski2IMO) on this machine,
# with the same problems, time limits and parallelism for every experiment.
#
#   source ~/adglib-bench/env.sh          # written by setup.sh
#   adglib/bench/run.sh                   # all the experiments
#   adglib/bench/run.sh larus_geo         # some of them
#   ONLY=1988_p4,imo_2012_p1_faithful adglib/bench/run.sh   # a few problems (smoke test)
#
# Experiments:
#   larus_geo    Larus/geo (larus -egeo, $LARUS); the proofs translated into Rocq (classes and
#                Tarski), checked
#
# Environment (all optional):
#   JOBS        problems run in parallel (default: number of cores / 2)
#   TIME        seconds per problem (default 60): Larus/geo per problem
#   OUT         results directory (default $BENCH_HOME/results/<host>-<date>)
#   ONLY        comma-separated problem names (default: all 588)
set -uo pipefail

HERE="$(cd "$(dirname "$0")" && pwd)"
ADGLIB="$(cd "$HERE/.." && pwd)"
ROOT="$(cd "$ADGLIB/.." && pwd)"
: "${TARSKI2IMO:?source the env.sh written by setup.sh (TARSKI2IMO is not set)}"
BENCH_HOME="${BENCH_HOME:-$HOME/adglib-bench}"
NCPU="$(getconf _NPROCESSORS_ONLN)"
JOBS="${JOBS:-$(( NCPU > 1 ? NCPU / 2 : 1 ))}"
TIME="${TIME:-60}"
ONLY="${ONLY:-}"
OUT="${OUT:-$BENCH_HOME/results/$(hostname -s)-$(date +%Y%m%d-%H%M)}"
TPTP="$TARSKI2IMO/TPTP-ADGlib"
mkdir -p "$OUT"
OUT="$(cd "$OUT" && pwd)"

# /usr/bin/time: wall, CPU and memory of a whole experiment
if /usr/bin/time -v true >/dev/null 2>&1; then TIMEV=(/usr/bin/time -v)
elif /usr/bin/time -l true >/dev/null 2>&1; then TIMEV=(/usr/bin/time -l)
else TIMEV=(); fi

say() { printf '\n== %s  %s\n' "$(date '+%F %T')" "$*" | tee -a "$OUT/run.log"; }

machine() {
  {
    echo "date:        $(date -Iseconds 2>/dev/null || date)"
    echo "host:        $(hostname)"
    echo "uname:       $(uname -a)"
    echo "cores:       $NCPU"
    if [ -r /proc/cpuinfo ]; then
      echo "cpu:         $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ *//')"
      echo "memory:      $(awk '/MemTotal/ {printf "%.1f GB", $2/1048576}' /proc/meminfo)"
    else
      echo "cpu:         $(sysctl -n machdep.cpu.brand_string 2>/dev/null)"
      echo "memory:      $(( $(sysctl -n hw.memsize 2>/dev/null || echo 0) / 1073741824 )) GB"
    fi
    echo "load:        $(uptime | sed 's/.*load average[s]*: //')"
    echo "JOBS=$JOBS TIME=$TIME ONLY=${ONLY:-all}"
    echo
    echo "ADGLib-Theorems:   $(git -C "$ROOT" rev-parse --short HEAD) ($(git -C "$ROOT" rev-parse --abbrev-ref HEAD))$(git -C "$ROOT" diff --quiet HEAD -- adglib || echo ', modified')"
    echo "Tarski2IMO:        $(git -C "$TARSKI2IMO" rev-parse --short HEAD)"
    echo "Larus:             $(git -C "$(dirname "${LARUS:-x}")" rev-parse --short HEAD 2>/dev/null)"
    echo "problems:          $(ls "$TPTP"/Theorems/*.p "$TPTP"/Theorems/*/*.p 2>/dev/null | wc -l)"
    echo "rocq:              $(rocq --version 2>/dev/null | head -1)"
    echo "python:            $(python3 --version 2>&1)"
  } > "$OUT/machine.txt"
  cat "$OUT/machine.txt"
}

# timed <name> <command...>: run, log, and record wall/CPU/memory in <name>.time
timed() {
  local name="$1"; shift
  say "$name: $*"
  local t0; t0=$(date +%s)
  if [ ${#TIMEV[@]} -gt 0 ]; then
    "${TIMEV[@]}" -o "$OUT/$name.time" "$@" >> "$OUT/$name.log" 2>&1
  else
    "$@" >> "$OUT/$name.log" 2>&1
  fi
  local rc=$?
  echo "exit $rc, wall $(( $(date +%s) - t0 )) s" | tee -a "$OUT/run.log"
  return $rc
}

exp_larus_geo() {
  local d="$OUT/larus_geo"; mkdir -p "$d"
  local only=(); [ -n "$ONLY" ] && only=(--only "$ONLY")
  local g="$ADGLIB/larus_geo/run.py"
  rm -f "$ADGLIB/larus_geo/results.tsv"     # a fresh table, not the committed one
  timed larus_geo_prove     python3 "$g" prove     --jobs "$JOBS" --time "$TIME" ${only[@]+"${only[@]}"}
  timed larus_geo_translate python3 "$g" translate --jobs "$JOBS" ${only[@]+"${only[@]}"}
  timed larus_geo_check     python3 "$g" check     --jobs "$JOBS" ${only[@]+"${only[@]}"}
  timed larus_geo_report    python3 "$g" report
  cp "$ADGLIB"/larus_geo/{results.tsv,REPORT.md} "$d/"
  head -30 "$d/REPORT.md" | tee -a "$OUT/run.log"
}

EXPS="${*:-larus_geo}"
machine
for e in $EXPS; do "exp_$e" || echo "experiment $e failed (see $OUT/$e*.log)" | tee -a "$OUT/run.log"; done
say "done"
tar -C "$(dirname "$OUT")" -czf "$OUT.tar.gz" --exclude=work --exclude='*.vo' --exclude='*.glob' \
  --exclude='*.vos' --exclude='*.vok' "$(basename "$OUT")"
echo "results: $OUT  (archive: $OUT.tar.gz)"
