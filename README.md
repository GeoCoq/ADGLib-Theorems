# ADGLib-Theorems

[![Rocq](https://github.com/GeoCoq/ADGLib-Theorems/actions/workflows/rocq.yml/badge.svg)](https://github.com/GeoCoq/ADGLib-Theorems/actions/workflows/rocq.yml)

Theorems of plane geometry proved automatically and checked by [Rocq](https://rocq-prover.org), from Tarski's axioms.

- **The lemmas of ADGlib**, the TPTP library of the [ADG Foundation](https://github.com/ADG-Foundation/ADG-Lib), are
  proved from Tarski's axioms with [GeoCoq](https://github.com/GeoCoq/GeoCoq).
- **660 theorems** of its
  [corpus](https://github.com/ADG-Foundation/ADG-Lib/tree/main/TPTP/ADGlib_corpus_v1) (from Java Geometry Expert,
  Newclid, GCLC, the IMO, etc.) are proved from these lemmas by the automated prover Larus/geo, the engine `geo` of
  [Larus](https://github.com/janicicpredrag/Larus), and its proofs are translated into Rocq.

For each theorem, `adglib/theorems_larus_geo` contains two files:

- `G_<name>.v`: the proof found by Larus/geo, from the lemmas of ADGlib;
- `T_<name>.v`: the final theorem, about the points of any Euclidean Tarski plane, stated with the predicates of
  GeoCoq.

See [adglib/README.md](adglib/README.md) for the lemmas and their models, and
[adglib/larus_geo/README.md](adglib/larus_geo/README.md) for the translation of the proofs.

## Authors

This work was done by Predrag Janičić (University of Belgrade) and Julien Narboux (IRIF, Université Paris Cité). It is
described in the article:

> Predrag Janičić and Julien Narboux. *Building Verified Geometry Knowledge: From Tarski's Axioms to IMO Problems*.

## Installation

The library needs Rocq 9.0 or later, version 9.1 or later of its standard library, and the package `coq-geocoq-main`
of GeoCoq (development version). With [opam](https://opam.ocaml.org), which also installs GeoCoq:

```
opam repo add rocq-released https://rocq-prover.org/opam/released
opam pin add coq-adglib-theorems git+https://github.com/GeoCoq/ADGLib-Theorems.git
```

From a clone, once GeoCoq is installed:

```
dune build
```

Checking everything takes about two hours of CPU time. The lemmas alone, with their proofs from Tarski's axioms:

```
dune build adglib/ADGlib_instances.vo
```

## Use

```coq
From ADGlib.theorems_larus_geo Require Import T_gclc_thm_orthocenter.
Check gclc_thm_orthocenter.
```

## License

GNU General Public License, version 3 or later (see [LICENSE](LICENSE)), as the corpus from which the theorems come.
GeoCoq is under the LGPL, version 3. The origin of each problem is given in the
[corpus](https://github.com/ADG-Foundation/ADG-Lib/tree/main/TPTP/ADGlib_corpus_v1).
