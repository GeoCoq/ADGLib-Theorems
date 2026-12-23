# Larus/geo proofs of TPTP-ADGlib, from Tarski's axioms

Larus/geo is the forward-chaining coherent-logic prover with equality of
Larus (the engine `geo`, `larus -egeo`, https://github.com/janicicpredrag/Larus;
the former GeoClProver).  `run.py prove` runs `larus -egeo -vcoqplain`
(`LARUS`, default `~/Repository/Larus/larus`), which writes the proof as a
Rocq file without libraries, over one untyped sort, with the axioms of the
library as hypotheses: every step is an axiom applied to terms and to
earlier facts (`assert (sN : fact) by (first [ exact (axiom terms premises)
| ... ])`), followed by a `destruct` of a conjunctive conclusion; the
equality steps are lemmas of the file (`EqRefl`, `EqSym`, `EqTrans`,
`<f>EqSub<i>`, Larus master since 2026-12-17).  The file is copied to
`work/proofs/proof_<name>.v`.  Until 2026-12-16 the proofs came from
ADGlibProver (the same core on its own, now removed; see the git history).

This directory turns these proofs into proofs from Tarski's axioms
(GeoCoq), through the type classes of ADGlib:

1. `G_<name>.v` (in `../theorems_larus_geo`): the theorem over the type
   classes of the files included by every conjecture, split by geometry
   (`ADGlib_neutral`, `ADGlib_neutral_2D`, `ADGlib_euclidean`,
   `ADGlib_euclidean_2D`, their `_in_plane` classes, and the classes of the
   constants `ADGlib_euclidean_constants`, `ADGlib_euclidean_2D_constants`).  The steps
   are those of Larus/geo, one Rocq step per step of Larus/geo: the axioms
   are the fields of the classes, the sorts are those of ADGlib (points,
   directions, angles, numbers) and the equality steps of Larus/geo
   (`EqSym`, `EqTrans`, `<f>EqSub<i>`) become `symmetry`, `transitivity` and
   the morphism fields of `ADGlib_equality`.
2. `T_<name>.v`: the theorem in every Tarski plane, over its points, stated
   with the predicates of GeoCoq.  The proof takes an orthonormal grid, the
   model of ADGlib built from its coordinates (`../ADGlib_model.v`), the
   instances of the classes in this model (`../ADGlib_instances.v`: every
   axiom of ADGlib is a theorem of GeoCoq, `../ADGlib_*_GeoCoq.v`), applies
   `G_<name>` and transports the hypotheses and the conclusion between the
   points and their coordinates (`../ADGlib_bridges.v`).  The statement and
   the transport are written by `../tarski_statement.py`.  When the statement has no translation into the predicates of
   GeoCoq, the theorem is stated in the model.

Five kinds of conclusions have no predicate of GeoCoq and are stated with
auxiliary points; the conclusion in the model gives the statement in the
plane by a lemma of `../ADGlib_concl_*.v`:

| conclusion in ADGlib | statement in the plane | lemma |
|---|---|---|
| `harmonic(A,B,C,D)` | `collinear A B C /\ collinear A B D /\ equalRatios A C C B A D D B` (the elimination axioms of `harmonic`) | `harmonic_elim_*` and the bridges |
| `fullAngle(P) = plus(fullAngle(Q), fullAngle(R))` | for all X Y with X <> Y and d(Q34, XY) = d(R), d(P) = d(Q12, XY) | `fal_plus_concl` (`ADGlib_concl_anglesum.v`) |
| `times(r, r) = r_2_1` with r = AB/AO | for every X with a right angle X A O and AX = AO, AB = OX (AB is the diagonal of the square of side AO) | `ratio_sq2_concl` (`ADGlib_concl_ratio2.v`) |
| a product of 3 or 4 signed ratios a_i b_i / b_i c_i equal to 1 or -1 (Ceva, Menelaus) | the product of the ratios of lengths is 1, with 1 or 2 auxiliary segments and `equalRatios`; the sign by the parity of the `between a_i b_i c_i` | `sr3_one_concl`, `sr3_neg_concl`, `sr4_one_concl`, `sr4_neg_concl` (`ADGlib_concl_sr3.v`) |

These conclusions are only translated as conclusions, not as hypotheses.

## Strategies and hints

`run.py prove` runs Larus/geo once (`-l<time>`, 300 s for the published
results).  Larus/geo has its own fallback: after `ResourceOut` or `GaveUp`
with all the axioms, it tries again with SInE axiom selection (tolerance 3,
incomplete) in the remaining time; e.g. `ar_example_paper_distance_chasing`
and `gclc_thm_0060_MenelausGen` (with all the axioms, out of memory).


## Files

| File | Content |
|---|---|
| `run.py` | the driver: build, prove, translate, check, report |
| `larus2rocq.py` | the translation of one Larus/geo proof into `G_` and `T_` files |
| `results.tsv` | one line per conjecture: prover status, time, steps; translation; Rocq check of `G_` and `T_` |
| `REPORT.md` | the statistics (generated) |
| `work/` | the runs of Larus/geo (`work/larus/<name>`), the proofs and logs (generated, not in git) |

## Rerunning

```
eval $(opam env --switch=rocq-9.0)
adglib/build.sh                                    # the classes of ADGlib and their proofs in the model
TARSKI2IMO=~/Repository/Tarski2IMO LARUS=~/Repository/Larus/larus python3 adglib/larus_geo/run.py all --jobs 4 --time 300
```

`run.py all` builds Larus (`make` in the folder of `$LARUS`) if `$LARUS`
is missing, then runs the steps `prove`,
`translate`, `check` and `report`; each step can be run alone
(`run.py check --only NAME1,NAME2`).  After an update of the axioms of
TPTP-ADGlib, regenerate the classes first (`../README.md`).
