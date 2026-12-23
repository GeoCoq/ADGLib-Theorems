(** * The axioms of TPTP-ADGlib hold in GeoCoq

    The axioms are split by the geometry in which they hold (the files
    [ADGlib_<geometry>.ax] of TPTP-ADGlib, [Axioms/axiom_categories.tsv]):
    - [ADGlib_neutral]: neutral geometry, in any dimension; proved in every
      Tarski space without parallel postulate and upper dimension axiom
      ([ADGlib_neutral_in_neutral_space]);
    - [ADGlib_neutral_2D]: neutral plane geometry; proved in every Tarski
      plane without parallel postulate ([ADGlib_neutral_2D_in_neutral_plane]);
    - [ADGlib_euclidean]: Euclidean geometry, in any dimension; its axioms on
      points are proved in every Euclidean Tarski space
      ([ADGlib_euclidean_in_euclidean_space]);
    - [ADGlib_euclidean_2D]: Euclidean plane geometry.
    The axioms which use directions, angles, numbers or vectors, and the
    axioms whose proof needs more than the axioms of their geometry
    ([in_plane.txt]), are in the classes [<class>_in_plane]; they
    and the facts about the numeric constants are proved in the model of a
    Euclidean Tarski plane with an orthonormal grid ([ADGlib_model.v]), in
    which all the classes hold together ([ADGlib_core_from_GeoCoq],
    [ADGlib_all_from_GeoCoq]): the theorems over the classes
    ([theorems_larus_geo]) are applied in this model.  Orthonormal grids
    exist in every Tarski plane ([exists_grid_spec]). *)

Require Import GeoCoq.Main.main.
Require Import ADGlib.ADGlib_model.
Require Import ADGlib.ADGlib_point_model.
Require Import ADGlib.ADGlib_equality_GeoCoq.
Require Import ADGlib.ADGlib_constants_lemmas.
Require ADGlib.ADGlib_neutral_GeoCoq ADGlib.ADGlib_neutral_2D_GeoCoq
        ADGlib.ADGlib_euclidean_GeoCoq ADGlib.ADGlib_euclidean_2D_GeoCoq
        ADGlib.ADGlib_unused_neutral_GeoCoq ADGlib.ADGlib_unused_neutral_2D_GeoCoq
        ADGlib.ADGlib_unused_euclidean_GeoCoq ADGlib.ADGlib_unused_euclidean_2D_GeoCoq
        ADGlib.ADGlib_euclidean_constants_GeoCoq ADGlib.ADGlib_euclidean_2D_constants_GeoCoq
        ADGlib.ADGlib_unused_euclidean_constants_GeoCoq
        ADGlib.ADGlib_unused_euclidean_2D_constants_GeoCoq.
Require ADGlib.ADGlib_signature ADGlib.ADGlib_constant_symbols
        ADGlib.ADGlib_neutral ADGlib.ADGlib_neutral_2D ADGlib.ADGlib_euclidean ADGlib.ADGlib_euclidean_2D
        ADGlib.ADGlib_unused_neutral ADGlib.ADGlib_unused_neutral_2D ADGlib.ADGlib_unused_euclidean
        ADGlib.ADGlib_unused_euclidean_2D
        ADGlib.ADGlib_euclidean_constants ADGlib.ADGlib_euclidean_2D_constants
        ADGlib.ADGlib_unused_euclidean_constants ADGlib.ADGlib_unused_euclidean_2D_constants.

(** ** Each class in the Tarski spaces of its geometry *)

Section Neutral.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Theorem ADGlib_neutral_in_neutral_space :
  @ADGlib.ADGlib_neutral.ADGlib_neutral ADGlib_point_model ADGlib_point_equality /\
  @ADGlib.ADGlib_unused_neutral.ADGlib_unused_neutral ADGlib_point_model ADGlib_point_equality.
Proof.
split.
- exact ADGlib.ADGlib_neutral_GeoCoq.ADGlib_neutral_proofs.ADGlib_neutral_from_GeoCoq.
- exact ADGlib.ADGlib_unused_neutral_GeoCoq.ADGlib_unused_neutral_proofs.ADGlib_unused_neutral_from_GeoCoq.
Qed.

End Neutral.

Section Neutral_2D.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.

Theorem ADGlib_neutral_2D_in_neutral_plane :
  @ADGlib.ADGlib_neutral_2D.ADGlib_neutral_2D ADGlib_point_model ADGlib_point_equality /\
  @ADGlib.ADGlib_unused_neutral_2D.ADGlib_unused_neutral_2D ADGlib_point_model ADGlib_point_equality.
Proof.
split.
- exact ADGlib.ADGlib_neutral_2D_GeoCoq.ADGlib_neutral_2D_proofs.ADGlib_neutral_2D_from_GeoCoq.
- exact ADGlib.ADGlib_unused_neutral_2D_GeoCoq.ADGlib_unused_neutral_2D_proofs.ADGlib_unused_neutral_2D_from_GeoCoq.
Qed.

End Neutral_2D.

Section Euclidean.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Theorem ADGlib_euclidean_in_euclidean_space :
  @ADGlib.ADGlib_euclidean.ADGlib_euclidean ADGlib_point_model ADGlib_point_equality /\
  @ADGlib.ADGlib_unused_euclidean.ADGlib_unused_euclidean ADGlib_point_model ADGlib_point_equality.
Proof.
split.
- exact ADGlib.ADGlib_euclidean_GeoCoq.ADGlib_euclidean_proofs.ADGlib_euclidean_from_GeoCoq.
- exact ADGlib.ADGlib_unused_euclidean_GeoCoq.ADGlib_unused_euclidean_proofs.ADGlib_unused_euclidean_from_GeoCoq.
Qed.

End Euclidean.

(** ** All the classes in the model of a Euclidean plane *)

Section ADGlib_instances.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

(** The library included by every conjecture (without the facts about the
    numeric constants). *)
Definition ADGlib_core M ME : Prop :=
  @ADGlib.ADGlib_neutral.ADGlib_neutral M ME /\
  @ADGlib.ADGlib_neutral.ADGlib_neutral_in_plane M ME /\
  @ADGlib.ADGlib_neutral_2D.ADGlib_neutral_2D M ME /\
  @ADGlib.ADGlib_neutral_2D.ADGlib_neutral_2D_in_plane M ME /\
  @ADGlib.ADGlib_euclidean.ADGlib_euclidean M ME /\
  @ADGlib.ADGlib_euclidean.ADGlib_euclidean_in_plane M ME /\
  @ADGlib.ADGlib_euclidean_2D.ADGlib_euclidean_2D M ME.

Theorem ADGlib_core_from_GeoCoq : forall SS U1 U2 (og : Cs O coordinates_with_functions.E SS U1 U2),
  ADGlib_core (ADGlib_model SS U1 U2 og) (ADGlib_equality_GeoCoq SS U1 U2 og).
Proof.
intros SS U1 U2 og; unfold ADGlib_core.
repeat match goal with |- _ /\ _ => split end.
- exact (ADGlib.ADGlib_neutral_GeoCoq.ADGlib_neutral_plane_proofs.ADGlib_neutral_from_GeoCoq SS U1 U2 og).
- exact (ADGlib.ADGlib_neutral_GeoCoq.ADGlib_neutral_plane_proofs.ADGlib_neutral_in_plane_from_GeoCoq SS U1 U2 og).
- exact (ADGlib.ADGlib_neutral_2D_GeoCoq.ADGlib_neutral_2D_plane_proofs.ADGlib_neutral_2D_from_GeoCoq SS U1 U2 og).
- exact (ADGlib.ADGlib_neutral_2D_GeoCoq.ADGlib_neutral_2D_plane_proofs.ADGlib_neutral_2D_in_plane_from_GeoCoq SS U1 U2 og).
- exact (ADGlib.ADGlib_euclidean_GeoCoq.ADGlib_euclidean_plane_proofs.ADGlib_euclidean_from_GeoCoq SS U1 U2 og).
- exact (ADGlib.ADGlib_euclidean_GeoCoq.ADGlib_euclidean_plane_proofs.ADGlib_euclidean_in_plane_from_GeoCoq SS U1 U2 og).
- exact (ADGlib.ADGlib_euclidean_2D_GeoCoq.ADGlib_euclidean_2D_plane_proofs.ADGlib_euclidean_2D_from_GeoCoq SS U1 U2 og).
Qed.

(** The axioms included by no conjecture, all proved in the model. *)
Theorem ADGlib_unused_from_GeoCoq : forall SS U1 U2 (og : Cs O coordinates_with_functions.E SS U1 U2),
  let M := ADGlib_model SS U1 U2 og in
  let ME := ADGlib_equality_GeoCoq SS U1 U2 og in
  @ADGlib.ADGlib_unused_neutral.ADGlib_unused_neutral M ME /\
  @ADGlib.ADGlib_unused_neutral.ADGlib_unused_neutral_in_plane M ME /\
  @ADGlib.ADGlib_unused_neutral_2D.ADGlib_unused_neutral_2D M ME /\
  @ADGlib.ADGlib_unused_neutral_2D.ADGlib_unused_neutral_2D_in_plane M ME /\
  @ADGlib.ADGlib_unused_euclidean.ADGlib_unused_euclidean M ME /\
  @ADGlib.ADGlib_unused_euclidean.ADGlib_unused_euclidean_in_plane M ME /\
  @ADGlib.ADGlib_unused_euclidean_2D.ADGlib_unused_euclidean_2D M ME.
Proof.
intros SS U1 U2 og M ME.
repeat match goal with |- _ /\ _ => split end.
- exact (ADGlib.ADGlib_unused_neutral_GeoCoq.ADGlib_unused_neutral_plane_proofs.ADGlib_unused_neutral_from_GeoCoq SS U1 U2 og).
- exact (ADGlib.ADGlib_unused_neutral_GeoCoq.ADGlib_unused_neutral_plane_proofs.ADGlib_unused_neutral_in_plane_from_GeoCoq SS U1 U2 og).
- exact (ADGlib.ADGlib_unused_neutral_2D_GeoCoq.ADGlib_unused_neutral_2D_plane_proofs.ADGlib_unused_neutral_2D_from_GeoCoq SS U1 U2 og).
- exact (ADGlib.ADGlib_unused_neutral_2D_GeoCoq.ADGlib_unused_neutral_2D_plane_proofs.ADGlib_unused_neutral_2D_in_plane_from_GeoCoq SS U1 U2 og).
- exact (ADGlib.ADGlib_unused_euclidean_GeoCoq.ADGlib_unused_euclidean_plane_proofs.ADGlib_unused_euclidean_from_GeoCoq SS U1 U2 og).
- exact (ADGlib.ADGlib_unused_euclidean_GeoCoq.ADGlib_unused_euclidean_plane_proofs.ADGlib_unused_euclidean_in_plane_from_GeoCoq SS U1 U2 og).
- exact (ADGlib.ADGlib_unused_euclidean_2D_GeoCoq.ADGlib_unused_euclidean_2D_plane_proofs.ADGlib_unused_euclidean_2D_from_GeoCoq SS U1 U2 og).
Qed.

(** The facts about the numeric constants of the files included by every
    conjecture: the angle of 1 degree is replaced by any angle u with
    90 u = 90 degrees. *)
Definition ADGlib_constants_of M C : Prop :=
  @ADGlib.ADGlib_euclidean_constants.ADGlib_euclidean_constants M C /\
  @ADGlib.ADGlib_euclidean_2D_constants.ADGlib_euclidean_2D_constants M C.

Theorem ADGlib_constants_from_GeoCoq : forall SS U1 U2 (og : Cs O coordinates_with_functions.E SS U1 U2) u,
  eqProj (powA u 90) deg90M ->
  ADGlib_constants_of (ADGlib_model SS U1 U2 og)
    (ADGlib.ADGlib_euclidean_constants_GeoCoq.ADGC SS U1 U2 og u).
Proof.
intros SS U1 U2 og u Hu; split.
- first [ exact (ADGlib.ADGlib_euclidean_constants_GeoCoq.ADGlib_euclidean_constants_from_GeoCoq SS U1 U2 og u Hu) | exact (ADGlib.ADGlib_euclidean_constants_GeoCoq.ADGlib_euclidean_constants_from_GeoCoq SS U1 U2 og u) ].
- first [ exact (ADGlib.ADGlib_euclidean_2D_constants_GeoCoq.ADGlib_euclidean_2D_constants_from_GeoCoq SS U1 U2 og u Hu) | exact (ADGlib.ADGlib_euclidean_2D_constants_GeoCoq.ADGlib_euclidean_2D_constants_from_GeoCoq SS U1 U2 og u) ].
Qed.

(** The facts about the numeric constants of the files included by no
    conjecture. *)
Theorem ADGlib_unused_constants_from_GeoCoq : forall SS U1 U2 (og : Cs O coordinates_with_functions.E SS U1 U2) u,
  eqProj (powA u 90) deg90M ->
  let M := ADGlib_model SS U1 U2 og in
  let C := ADGlib.ADGlib_euclidean_constants_GeoCoq.ADGC SS U1 U2 og u in
  @ADGlib.ADGlib_unused_euclidean_constants.ADGlib_unused_euclidean_constants M C /\
  @ADGlib.ADGlib_unused_euclidean_2D_constants.ADGlib_unused_euclidean_2D_constants M C.
Proof.
intros SS U1 U2 og u Hu M C; split.
- first [ exact (ADGlib.ADGlib_unused_euclidean_constants_GeoCoq.ADGlib_unused_euclidean_constants_from_GeoCoq SS U1 U2 og u Hu) | exact (ADGlib.ADGlib_unused_euclidean_constants_GeoCoq.ADGlib_unused_euclidean_constants_from_GeoCoq SS U1 U2 og u) ].
- first [ exact (ADGlib.ADGlib_unused_euclidean_2D_constants_GeoCoq.ADGlib_unused_euclidean_2D_constants_from_GeoCoq SS U1 U2 og u Hu) | exact (ADGlib.ADGlib_unused_euclidean_2D_constants_GeoCoq.ADGlib_unused_euclidean_2D_constants_from_GeoCoq SS U1 U2 og u) ].
Qed.

Theorem ADGlib_all_from_GeoCoq : forall SS U1 U2 (og : Cs O coordinates_with_functions.E SS U1 U2),
  let M := ADGlib_model SS U1 U2 og in
  let ME := ADGlib_equality_GeoCoq SS U1 U2 og in
  ADGlib_core M ME /\
  forall u, eqProj (powA u 90) deg90M ->
    exists C : @ADGlib.ADGlib_constant_symbols.ADGlib_constant_symbols M, ADGlib_constants_of M C.
Proof.
intros SS U1 U2 og M ME; split.
- apply ADGlib_core_from_GeoCoq.
- intros u Hu; eexists; apply (ADGlib_constants_from_GeoCoq SS U1 U2 og u Hu).
Qed.

(** The model exists: every Tarski plane has an orthonormal grid, and the
    angle of 45 degrees gives the constants. *)
Theorem ADGlib_model_exists : exists SS U1 U2 (og : Cs O coordinates_with_functions.E SS U1 U2),
  let M := ADGlib_model SS U1 U2 og in
  let ME := ADGlib_equality_GeoCoq SS U1 U2 og in
  ADGlib_core M ME /\ exists C : @ADGlib.ADGlib_constant_symbols.ADGlib_constant_symbols M,
    ADGlib_constants_of M C.
Proof.
destruct exists_grid_spec as [SS [U1 [U2 og]]].
exists SS, U1, U2, og; intros M ME.
destruct (ADGlib_all_from_GeoCoq SS U1 U2 og) as [H1 H2].
split; [exact H1|exact (H2 _ deg45_right)].
Qed.

End ADGlib_instances.

Print Assumptions ADGlib_model_exists.
Print Assumptions ADGlib_neutral_in_neutral_space.
