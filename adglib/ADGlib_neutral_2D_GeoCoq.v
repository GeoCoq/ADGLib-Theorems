(** * The axioms of ADGlib_neutral_2D.ax (neutral plane geometry) hold in GeoCoq

    The class [ADGlib_neutral_2D] (the axioms on points) is proved in the model of points of
    every Tarski plane without parallel postulate ([ADGlib_point_model.v], [ADGlib_neutral_2D_proofs]).
    The class [ADGlib_neutral_2D_in_plane] (the axioms which use directions, angles,
    numbers or vectors, and those of [in_plane.txt]) and the class [ADGlib_neutral_2D]
    are proved in the model of a Euclidean Tarski plane ([ADGlib_neutral_2D_plane_proofs]),
    where the classes of all the geometries hold together, by the lemmas of
    [ADGlib_plane_*_GeoCoq.v].

    The proofs in the model of points are edited by hand (they were generated
    from proofs/point.proofs until 2026-12-17).  Rocq checks the final instances
    against the classes generated from the .ax files. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.full_angles_ratios_properties.
Require Import ADGlib.ADGlib_point_model.
Require Import ADGlib.ADGlib_point_tactics.
Require Import ADGlib.ADGlib_tactics.
Require Import ADGlib.ADGlib_lemmas.
Require Import ADGlib.ADGlib_signature.
Require ADGlib.ADGlib_neutral_2D.
Require ADGlib.ADGlib_plane_core_GeoCoq.
Require ADGlib.ADGlib_plane_definitions_GeoCoq.

(** The predicates of GeoCoq whose names are also those of predicates of
    ADGlib: in this file the names are those of ADGlib, and the proofs write
    the predicates of GeoCoq gc_<name>. *)
Local Notation gc_congruent := GeoCoq.Axioms.tarski_axioms.congruent (only parsing).
Local Notation gc_congruentTriangles := GeoCoq.Axioms.Definitions.congruentTriangles (only parsing).
Local Notation gc_oppositeSides := GeoCoq.Axioms.Definitions.oppositeSides (only parsing).
Local Notation gc_sameSide := GeoCoq.Axioms.Definitions.sameSide (only parsing).
Local Notation gc_rightAngle := GeoCoq.Axioms.Definitions.rightAngle (only parsing).
Local Notation gc_similarTriangles := GeoCoq.Axioms.Definitions.similarTriangles (only parsing).
Local Notation gc_sameOrientation := GeoCoq.Main.Annexes.line_angles_ratios.sameOrientation (only parsing).

Local Open Scope FAScope.
Local Open Scope ADGlib_scope.

Module ADGlib_neutral_2D_proofs.

Section ADGlib_neutral_2D_GeoCoq.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.

#[local] Instance ADGP : ADGlib_signature := ADGlib_point_model.
#[local] Instance ADGPE : ADGlib_equality := ADGlib_point_equality.

Ltac prep := point_prepare ADGP.

Lemma concyclic_ncol2 : forall X A B C, Definitions.concyclic X A B C ->
  ~ Definitions.collinear A B C -> X <> A -> X <> B -> ~ Definitions.collinear X A B.
Proof.
intros X A B C [_ [O [O' [H1 [H2 [H3 H4]]]]]] HNCol HXA HXB; unfold onCircle in *.
apply (full_angles_ratios_properties.ncoll_of_circle O); [assumption|assumption| |CongR|CongR].
intro; subst; apply HNCol; Col.
Qed.

Lemma concyclic_ncol : forall X A B C, Definitions.concyclic X A B C ->
  A <> B -> A <> C -> B <> C -> ~ Definitions.collinear A B C.
Proof.
intros X A B C [_ [O [O' [H1 [H2 [H3 H4]]]]]] HAB HAC HBC; unfold onCircle in *.
apply (full_angles_ratios_properties.ncoll_of_circle O); auto; CongR.
Qed.

Lemma betS_sym : forall A B C, Definitions.between A B C -> Definitions.between C B A.
Proof.
intros A B C [H [H1 H2]]; split; [apply between_symmetry, H|split; auto].
Qed.

Lemma nac_sym0 : forall A B C D, notAllCollinear4 A B C D -> notAllCollinear4 B A C D.
Proof.
unfold notAllCollinear4, notAllCollinear; cbn.
intros A B C D [H|[H|[H|H]]]; [left|right; left|right; right; right|right; right; left];
  intro; apply H; Col.
Qed.

Lemma nac_sym1 : forall A B C D, notAllCollinear4 A B C D -> notAllCollinear4 B C D A.
Proof.
unfold notAllCollinear4, notAllCollinear; cbn.
intros A B C D [H|[H|[H|H]]]; [right; left|right; right; left|right; right; right|left];
  intro; apply H; Col.
Qed.

(** A direction perpendicular to CI, as the direction of a line CQ. *)
Lemma mid_neq : forall M A B, Definitions.midpoint M A B -> A <> B -> M <> A.
Proof. intros M A B HM HAB HMA; subst; apply HAB; apply is_midpoint_id, HM. Qed.

Lemma betS_sym' : forall A B C, Definitions.between A B C -> Definitions.between C B A.
Proof.
intros A B C [H [H1 H2]]; split; [apply between_symmetry, H|split; auto].
Qed.

Lemma betS_neq13 : forall A B C, Definitions.between A B C -> A <> C.
Proof.
intros A B C [H [H1 H2]] HAC; subst C; apply H1; apply between_identity, H.
Qed.

(** A similar triangleNdg with one pair of corresponding sides gc_congruent is
    gc_congruent. *)

(** The signed ratio AB / CD, with C <> D and AB parallel to CD. *)
Lemma betS_sym'' : forall A B C, Definitions.between A B C -> Definitions.between C B A.
Proof.
intros A B C [H [H1 H2]]; split; [apply between_symmetry, H|split; auto].
Qed.

Lemma betS_neq13' : forall A B C, Definitions.between A B C -> A <> C.
Proof.
intros A B C [H [H1 H2]] HAC; subst C; apply H1; apply between_identity, H.
Qed.

Lemma ncoll_of_sor_1_proof :
  forall (A B C X Y Z : Point),
  sameOrientation A B C X Y Z -> not_collinear A B C.
Proof.
prep.
first [ solve [ unshelve (unfold gc_sameOrientation, eqo in *; spliter; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_of_reflections_proof :
  forall (A S T F G B C J : Point),
  midpoint F A S ->
  midpoint G A T ->
  collinear F B J ->
  collinear G C J ->
  perpendicular A F B J ->
  perpendicular A G C J ->
  not_collinear B C J ->
  not_equal S T.
Proof.
prep.
first [ solve [ unshelve (intro HST; subst T;
assert (HFG : F = G) by (apply (l7_17 A S); assumption); subst G;
assert (Hp : Definitions.parallel B J C J) by (apply (l12_9_2D B J C J A F); Perp);
match goal with Hn : ~ Definitions.collinear B C J |- _ => apply Hn end;
assert (Hc : Definitions.collinear J B C) by (apply par_id; Par); Col); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_of_feet_proof :
  forall (A B C D P Q : Point),
  foot P D B C -> foot Q D C A -> not_collinear A B C -> not_equal D C -> not_equal P Q.
Proof.
prep.
first [ solve [ unshelve (unfold footT in *; intro HPQ; subst Q;
repeat match goal with H : _ /\ _ |- _ => destruct H end;
assert (HPC : P = C) by (apply (l6_21 B C A C); Col);
subst P;
match goal with Hn : ~ Definitions.collinear A B C |- _ =>
  apply Hn end;
repeat match goal with H : _ \/ _ |- _ => destruct H end;
try (subst; contradiction);
assert (Hp : Definitions.parallel C B C A) by (apply l12_9_2D with C D; Perp);
apply par_id in Hp; Col); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgd_intro_proof :
  forall (A B C P Q R : Point),
  congruent A B P Q ->
  congruent B C Q R ->
  congruent C A R P ->
  sameOrientation A B C P Q R ->
  congruentTrianglesDirectly A B C P Q R.
Proof.
prep.
first [ solve [ unshelve (unfold congruentTrianglesDirect, gc_congruentTriangles; split; [repeat split; Cong|assumption]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgd_elim_1_proof :
  forall (A B C P Q R : Point),
  congruentTrianglesDirectly A B C P Q R -> congruent A B P Q.
Proof.
prep.
first [ solve [ unshelve (match goal with H : congruentTrianglesDirect _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgd_elim_2_proof :
  forall (A B C P Q R : Point),
  congruentTrianglesDirectly A B C P Q R -> congruent B C Q R.
Proof.
prep.
first [ solve [ unshelve (match goal with H : congruentTrianglesDirect _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgd_elim_3_proof :
  forall (A B C P Q R : Point),
  congruentTrianglesDirectly A B C P Q R -> congruent C A R P.
Proof.
prep.
first [ solve [ unshelve (match goal with H : congruentTrianglesDirect _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgd_elim_4_proof :
  forall (A B C P Q R : Point),
  congruentTrianglesDirectly A B C P Q R -> sameOrientation A B C P Q R.
Proof.
prep.
first [ solve [ unshelve (match goal with H : congruentTrianglesDirect _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgd_elim_5_proof :
  forall (A B C D E F : Point),
  congruentTrianglesDirectly A B C D E F -> congruentTriangles A B C D E F.
Proof.
prep.
first [ solve [ unshelve (unfold congruentTrianglesDirect in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgr_intro_proof :
  forall (A B C P Q R : Point),
  congruent A B P Q ->
  congruent B C Q R ->
  congruent C A R P ->
  sameOrientation A B C P R Q ->
  congruentTrianglesOppositely A B C P Q R.
Proof.
prep.
first [ solve [ unshelve (unfold congruentTrianglesReverse, gc_congruentTriangles; split; [repeat split; Cong|assumption]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgr_elim_1_proof :
  forall (A B C P Q R : Point),
  congruentTrianglesOppositely A B C P Q R -> congruent A B P Q.
Proof.
prep.
first [ solve [ unshelve (match goal with H : congruentTrianglesReverse _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgr_elim_2_proof :
  forall (A B C P Q R : Point),
  congruentTrianglesOppositely A B C P Q R -> congruent B C Q R.
Proof.
prep.
first [ solve [ unshelve (match goal with H : congruentTrianglesReverse _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgr_elim_3_proof :
  forall (A B C P Q R : Point),
  congruentTrianglesOppositely A B C P Q R -> congruent C A R P.
Proof.
prep.
first [ solve [ unshelve (match goal with H : congruentTrianglesReverse _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgr_elim_4_proof :
  forall (A B C P Q R : Point),
  congruentTrianglesOppositely A B C P Q R -> sameOrientation A B C P R Q.
Proof.
prep.
first [ solve [ unshelve (match goal with H : congruentTrianglesReverse _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma simd_elim_1_proof :
  forall (A B C P Q R : Point),
  similarTrianglesDirectly A B C P Q R -> similarTriangles A B C P Q R.
Proof.
prep.
first [ solve [ unshelve (match goal with Hs : similarTrianglesDirect _ _ _ _ _ _ |- _ => destruct Hs as [Hs Ho] end;
split; [assumption|unfold gc_sameOrientation, eqo in Ho; spliter; assumption]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma simd_elim_2_proof :
  forall (A B C P Q R : Point),
  similarTrianglesDirectly A B C P Q R -> sameOrientation A B C P Q R.
Proof.
prep.
first [ solve [ unshelve (unfold similarTrianglesDirect in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma simr_elim_1_proof :
  forall (A B C P Q R : Point),
  similarTrianglesOppositely A B C P Q R -> similarTriangles A B C P Q R.
Proof.
prep.
first [ solve [ unshelve (match goal with Hs : similarTrianglesReverse _ _ _ _ _ _ |- _ => destruct Hs as [Hs Ho] end;
split; [assumption|unfold gc_sameOrientation, eqo in Ho; spliter; assumption]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma simr_elim_2_proof :
  forall (A B C P Q R : Point),
  similarTrianglesOppositely A B C P Q R -> sameOrientation A B C P R Q.
Proof.
prep.
first [ solve [ unshelve (unfold similarTrianglesReverse in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ADGlib_neutral_2D_from_GeoCoq : @ADGlib_neutral_2D.ADGlib_neutral_2D _ ADGPE.
Proof.
exact {|
  ADGlib_neutral_2D.ncoll_of_sor_1 := ncoll_of_sor_1_proof;
  ADGlib_neutral_2D.diff_of_reflections := diff_of_reflections_proof;
  ADGlib_neutral_2D.diff_of_feet := diff_of_feet_proof;
  ADGlib_neutral_2D.cgd_intro := cgd_intro_proof;
  ADGlib_neutral_2D.cgd_elim_1 := cgd_elim_1_proof;
  ADGlib_neutral_2D.cgd_elim_2 := cgd_elim_2_proof;
  ADGlib_neutral_2D.cgd_elim_3 := cgd_elim_3_proof;
  ADGlib_neutral_2D.cgd_elim_4 := cgd_elim_4_proof;
  ADGlib_neutral_2D.cgd_elim_5 := cgd_elim_5_proof;
  ADGlib_neutral_2D.cgr_intro := cgr_intro_proof;
  ADGlib_neutral_2D.cgr_elim_1 := cgr_elim_1_proof;
  ADGlib_neutral_2D.cgr_elim_2 := cgr_elim_2_proof;
  ADGlib_neutral_2D.cgr_elim_3 := cgr_elim_3_proof;
  ADGlib_neutral_2D.cgr_elim_4 := cgr_elim_4_proof;
  ADGlib_neutral_2D.simd_elim_1 := simd_elim_1_proof;
  ADGlib_neutral_2D.simd_elim_2 := simd_elim_2_proof;
  ADGlib_neutral_2D.simr_elim_1 := simr_elim_1_proof;
  ADGlib_neutral_2D.simr_elim_2 := simr_elim_2_proof
|}.
Qed.

End ADGlib_neutral_2D_GeoCoq.

End ADGlib_neutral_2D_proofs.

(** ** In the model of a Euclidean Tarski plane *)

Module ADGlib_neutral_2D_plane_proofs.

Section ADGlib_neutral_2D_plane.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

#[local] Instance ADGM : ADGlib_signature := ADGlib_model SS U1 U2 og.
#[local] Instance ADGME : ADGlib_equality := ADGlib_equality_GeoCoq SS U1 U2 og.

Lemma ADGlib_neutral_2D_from_GeoCoq : @ADGlib_neutral_2D.ADGlib_neutral_2D _ ADGME.
Proof.
exact {|
  ADGlib_neutral_2D.ncoll_of_sor_1 := ADGlib.ADGlib_plane_core_GeoCoq.ncoll_of_sor_1 SS U1 U2 og;
  ADGlib_neutral_2D.diff_of_reflections := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_reflections SS U1 U2 og;
  ADGlib_neutral_2D.diff_of_feet := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_feet SS U1 U2 og;
  ADGlib_neutral_2D.cgd_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.cgd_intro SS U1 U2 og;
  ADGlib_neutral_2D.cgd_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.cgd_elim_1 SS U1 U2 og;
  ADGlib_neutral_2D.cgd_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.cgd_elim_2 SS U1 U2 og;
  ADGlib_neutral_2D.cgd_elim_3 := ADGlib.ADGlib_plane_definitions_GeoCoq.cgd_elim_3 SS U1 U2 og;
  ADGlib_neutral_2D.cgd_elim_4 := ADGlib.ADGlib_plane_definitions_GeoCoq.cgd_elim_4 SS U1 U2 og;
  ADGlib_neutral_2D.cgd_elim_5 := ADGlib.ADGlib_plane_definitions_GeoCoq.cgd_elim_5 SS U1 U2 og;
  ADGlib_neutral_2D.cgr_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.cgr_intro SS U1 U2 og;
  ADGlib_neutral_2D.cgr_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.cgr_elim_1 SS U1 U2 og;
  ADGlib_neutral_2D.cgr_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.cgr_elim_2 SS U1 U2 og;
  ADGlib_neutral_2D.cgr_elim_3 := ADGlib.ADGlib_plane_definitions_GeoCoq.cgr_elim_3 SS U1 U2 og;
  ADGlib_neutral_2D.cgr_elim_4 := ADGlib.ADGlib_plane_definitions_GeoCoq.cgr_elim_4 SS U1 U2 og;
  ADGlib_neutral_2D.simd_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.simd_elim_1 SS U1 U2 og;
  ADGlib_neutral_2D.simd_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.simd_elim_2 SS U1 U2 og;
  ADGlib_neutral_2D.simr_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.simr_elim_1 SS U1 U2 og;
  ADGlib_neutral_2D.simr_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.simr_elim_2 SS U1 U2 og
|}.
Qed.

Lemma ADGlib_neutral_2D_in_plane_from_GeoCoq : @ADGlib_neutral_2D.ADGlib_neutral_2D_in_plane _ ADGME.
Proof.
exact {|
  ADGlib_neutral_2D.ss_of_iso_apex := ADGlib.ADGlib_plane_core_GeoCoq.ss_of_iso_apex SS U1 U2 og;
  ADGlib_neutral_2D.sor_trans := ADGlib.ADGlib_plane_core_GeoCoq.sor_trans SS U1 U2 og;
  ADGlib_neutral_2D.sor_of_bet_1 := ADGlib.ADGlib_plane_core_GeoCoq.sor_of_bet_1 SS U1 U2 og;
  ADGlib_neutral_2D.sor_along_line := ADGlib.ADGlib_plane_core_GeoCoq.sor_along_line SS U1 U2 og;
  ADGlib_neutral_2D.sor_of_opposite_side := ADGlib.ADGlib_plane_core_GeoCoq.sor_of_opposite_side SS U1 U2 og;
  ADGlib_neutral_2D.simd_perm_2 := ADGlib.ADGlib_plane_core_GeoCoq.simd_perm_2 SS U1 U2 og;
  ADGlib_neutral_2D.sor_perm_1 := ADGlib.ADGlib_plane_core_GeoCoq.sor_perm_1 SS U1 U2 og;
  ADGlib_neutral_2D.sor_perm_3 := ADGlib.ADGlib_plane_core_GeoCoq.sor_perm_3 SS U1 U2 og;
  ADGlib_neutral_2D.sor_perm_4 := ADGlib.ADGlib_plane_core_GeoCoq.sor_perm_4 SS U1 U2 og;
  ADGlib_neutral_2D.diff_of_chords := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_chords SS U1 U2 og;
  ADGlib_neutral_2D.ss_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.ss_intro SS U1 U2 og;
  ADGlib_neutral_2D.ss_elim := ADGlib.ADGlib_plane_definitions_GeoCoq.ss_elim SS U1 U2 og;
  ADGlib_neutral_2D.os_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.os_intro SS U1 U2 og;
  ADGlib_neutral_2D.os_elim := ADGlib.ADGlib_plane_definitions_GeoCoq.os_elim SS U1 U2 og;
  ADGlib_neutral_2D.simd_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.simd_intro SS U1 U2 og;
  ADGlib_neutral_2D.simr_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.simr_intro SS U1 U2 og
|}.
Qed.

End ADGlib_neutral_2D_plane.

End ADGlib_neutral_2D_plane_proofs.
