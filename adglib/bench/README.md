# Benchmark of the TPTP-ADGlib conjectures on one machine

Runs the proof experiment on all the conjectures of TPTP-ADGlib (Tarski2IMO,
`TPTP-ADGlib/Theorems/*.p` and its subfolders: 660 problems) on one machine,
with a time limit per problem and a number of parallel jobs:

| experiment | prover | proof checked by | driver |
|---|---|---|---|
| `larus_geo` | Larus/geo (`larus -egeo`, the former GeoClProver) | Rocq, over the classes and from Tarski's axioms | `../larus_geo/run.py` |

## 1. Get the sources

```bash
git clone https://github.com/GeoCoq/ADGLib-Theorems.git
cd ADGLib-Theorems
```

## 2. Install and build (once)

System packages (Debian/Ubuntu):

```bash
sudo apt install git python3 build-essential curl unzip opam libgmp-dev libffi-dev libncurses-dev pkg-config zlib1g-dev
```

Then, from the root of ADGLib-Theorems:

```bash
adglib/bench/setup.sh
```

It puts everything under `~/adglib-bench` (`BENCH_HOME`), needs no root
access, and can be rerun (each step is skipped when done):

| step | what |
|---|---|
| `sources` | clones Tarski2IMO (`main`) and Larus (`master`) |
| `rocq` | an opam switch `adglib-bench` with OCaml 5.3.0, Rocq 9.1.1, Stdlib 9.1.0, dune |
| `geocoq` | installs GeoCoq (`coq-geocoq-main`, development version) and compiles the classes of ADGlib (`adglib/build.sh`) |
| `larus_geo` | builds Larus (`$BENCH_HOME/Larus`, cloned by the step `sources`; make, C++17) |

Building GeoCoq takes the longest (about an hour on one core; `JOBS=N` uses N).
Steps can be run alone: `adglib/bench/setup.sh sources larus_geo`.  At the end
the script writes `~/adglib-bench/env.sh`.

## 3. Run

```bash
source ~/adglib-bench/env.sh
ONLY=7_Book_LLL_L023-3,imo_2012_p1_faithful TIME=20 adglib/bench/run.sh   # smoke test, a few minutes
JOBS=16 TIME=60 adglib/bench/run.sh                                       # the benchmark
```

Run it inside `tmux`/`screen` or with `nohup`; most of the time goes to the
Rocq check of the `G_` and `T_` files.

| variable | default | meaning |
|---|---|---|
| `JOBS` | cores / 2 | problems run in parallel |
| `TIME` | 60 | seconds per problem for Larus/geo (with its own SInE fallback) |
| `OUT` | `~/adglib-bench/results/<host>-<date>` | results directory |
| `ONLY` | all 660 | comma-separated problem names |

Please keep the machine otherwise idle during the run: the previous runs were
made on a loaded laptop, and their times are not comparable.

## 4. Send back

`run.sh` ends with an archive `~/adglib-bench/results/<host>-<date>.tar.gz`
(no `.vo` files, no work directories), containing:

* `machine.txt`: CPU, cores, memory, load, and the versions of every tool and repository;
* `run.log`, and per experiment `<exp>.log` (output) and `<exp>.time` (wall, CPU and peak memory from `/usr/bin/time -v`);
* `larus_geo/`: `results.tsv`, `REPORT.md`.

## Notes

* **Results on a loaded laptop (Mac, 8 cores), for comparison:** Larus/geo
  (Larus master b9f850f6, Tarski2IMO adglib-renames, 300 s): 660 / 660 proved,
  all translated, `G_` and `T_` checked by Rocq from Tarski's axioms (`../larus_geo/REPORT.md`).
