(** * The axioms of ADGlib_unused_euclidean.ax (Euclidean geometry, in any dimension) hold in GeoCoq

    The class [ADGlib_unused_euclidean] (the axioms on points) is proved in the model of points of
    every Euclidean Tarski space, without upper dimension axiom ([ADGlib_point_model.v], [ADGlib_unused_euclidean_proofs]).
    The class [ADGlib_unused_euclidean_in_plane] (the axioms which use directions, angles,
    numbers or vectors, and those of [in_plane.txt]) and the class [ADGlib_unused_euclidean]
    are proved in the model of a Euclidean Tarski plane ([ADGlib_unused_euclidean_plane_proofs]),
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
Require ADGlib.ADGlib_unused_euclidean.
Require ADGlib.ADGlib_plane_unused_GeoCoq.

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

Module ADGlib_unused_euclidean_proofs.

Section ADGlib_unused_euclidean_GeoCoq.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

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

Lemma thales_circle_perp_proof :
  forall (O A C M : Point),
  midpoint O A C -> congruent O M O A -> not_equal M A -> not_equal M C -> perpendicular A M M C.
Proof.
prep.
first [ solve [ unshelve (assert (HAC : A <> C) by (intro; subst; treat_equalities; auto);
assert (HN : ~ Definitions.collinear A C M);
[ intro Hcol;
  assert (HOAC : Definitions.collinear O A C) by (apply midpoint_col; assumption);
  destruct (l7_20 O A M) as [Heq|Hm];
  [ ColR | Cong | match goal with Hx : M <> A |- _ => apply Hx; symmetry; assumption end
  | match goal with Hx : M <> C |- _ => apply Hx; apply (symmetric_point_uniqueness A O M C); assumption end ]
| apply per_perp; [neq|neq|apply (midpoint_thales O A C M); [assumption|assumption|Cong]] ]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ADGlib_unused_euclidean_from_GeoCoq : @ADGlib_unused_euclidean.ADGlib_unused_euclidean _ ADGPE.
Proof.
exact {|
  ADGlib_unused_euclidean.thales_circle_perp := thales_circle_perp_proof
|}.
Qed.

End ADGlib_unused_euclidean_GeoCoq.

End ADGlib_unused_euclidean_proofs.

(** ** In the model of a Euclidean Tarski plane *)

Module ADGlib_unused_euclidean_plane_proofs.

Section ADGlib_unused_euclidean_plane.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

#[local] Instance ADGM : ADGlib_signature := ADGlib_model SS U1 U2 og.
#[local] Instance ADGME : ADGlib_equality := ADGlib_equality_GeoCoq SS U1 U2 og.

Lemma ADGlib_unused_euclidean_from_GeoCoq : @ADGlib_unused_euclidean.ADGlib_unused_euclidean _ ADGME.
Proof.
exact {|
  ADGlib_unused_euclidean.thales_circle_perp := ADGlib.ADGlib_plane_unused_GeoCoq.thales_circle_perp SS U1 U2 og
|}.
Qed.

Lemma ADGlib_unused_euclidean_in_plane_from_GeoCoq : @ADGlib_unused_euclidean.ADGlib_unused_euclidean_in_plane _ ADGME.
Proof.
exact {|
  ADGlib_unused_euclidean.nbet_of_harm := ADGlib.ADGlib_plane_unused_GeoCoq.nbet_of_harm SS U1 U2 og;
  ADGlib_unused_euclidean.dir_of_coll3_1 := ADGlib.ADGlib_plane_unused_GeoCoq.dir_of_coll3_1 SS U1 U2 og;
  ADGlib_unused_euclidean.dir_of_coll3_2 := ADGlib.ADGlib_plane_unused_GeoCoq.dir_of_coll3_2 SS U1 U2 og;
  ADGlib_unused_euclidean.cgt_of_pgram := ADGlib.ADGlib_plane_unused_GeoCoq.cgt_of_pgram SS U1 U2 og;
  ADGlib_unused_euclidean.sim_ratio_1 := ADGlib.ADGlib_plane_unused_GeoCoq.sim_ratio_1 SS U1 U2 og;
  ADGlib_unused_euclidean.sim_ratio_2 := ADGlib.ADGlib_plane_unused_GeoCoq.sim_ratio_2 SS U1 U2 og;
  ADGlib_unused_euclidean.nz_of_negate := ADGlib.ADGlib_plane_unused_GeoCoq.nz_of_negate SS U1 U2 og;
  ADGlib_unused_euclidean.harm_perm_1 := ADGlib.ADGlib_plane_unused_GeoCoq.harm_perm_1 SS U1 U2 og;
  ADGlib_unused_euclidean.harm_perm_2 := ADGlib.ADGlib_plane_unused_GeoCoq.harm_perm_2 SS U1 U2 og;
  ADGlib_unused_euclidean.harm_perm_3 := ADGlib.ADGlib_plane_unused_GeoCoq.harm_perm_3 SS U1 U2 og;
  ADGlib_unused_euclidean.nz_of_ratio := ADGlib.ADGlib_plane_unused_GeoCoq.nz_of_ratio SS U1 U2 og;
  ADGlib_unused_euclidean.nz_of_times := ADGlib.ADGlib_plane_unused_GeoCoq.nz_of_times SS U1 U2 og;
  ADGlib_unused_euclidean.nz_of_sr_parts := ADGlib.ADGlib_plane_unused_GeoCoq.nz_of_sr_parts SS U1 U2 og;
  ADGlib_unused_euclidean.ratio_cancel := ADGlib.ADGlib_plane_unused_GeoCoq.ratio_cancel SS U1 U2 og;
  ADGlib_unused_euclidean.ratio_cancel_rev := ADGlib.ADGlib_plane_unused_GeoCoq.ratio_cancel_rev SS U1 U2 og;
  ADGlib_unused_euclidean.thales_1_3 := ADGlib.ADGlib_plane_unused_GeoCoq.thales_1_3 SS U1 U2 og;
  ADGlib_unused_euclidean.ratio_denom_cancel := ADGlib.ADGlib_plane_unused_GeoCoq.ratio_denom_cancel SS U1 U2 og;
  ADGlib_unused_euclidean.ratio_inv := ADGlib.ADGlib_plane_unused_GeoCoq.ratio_inv SS U1 U2 og;
  ADGlib_unused_euclidean.ratio_one_gen := ADGlib.ADGlib_plane_unused_GeoCoq.ratio_one_gen SS U1 U2 og;
  ADGlib_unused_euclidean.ratio_self_gen := ADGlib.ADGlib_plane_unused_GeoCoq.ratio_self_gen SS U1 U2 og;
  ADGlib_unused_euclidean.ratio_swap_means_gen := ADGlib.ADGlib_plane_unused_GeoCoq.ratio_swap_means_gen SS U1 U2 og;
  ADGlib_unused_euclidean.times_assoc := ADGlib.ADGlib_plane_unused_GeoCoq.times_assoc SS U1 U2 og;
  ADGlib_unused_euclidean.times_inv := ADGlib.ADGlib_plane_unused_GeoCoq.times_inv SS U1 U2 og;
  ADGlib_unused_euclidean.times_one := ADGlib.ADGlib_plane_unused_GeoCoq.times_one SS U1 U2 og;
  ADGlib_unused_euclidean.times_recip := ADGlib.ADGlib_plane_unused_GeoCoq.times_recip SS U1 U2 og;
  ADGlib_unused_euclidean.midline_converse := ADGlib.ADGlib_plane_unused_GeoCoq.midline_converse SS U1 U2 og;
  ADGlib_unused_euclidean.mid_of_reflection := ADGlib.ADGlib_plane_unused_GeoCoq.mid_of_reflection SS U1 U2 og;
  ADGlib_unused_euclidean.mid_of_pgram_diags := ADGlib.ADGlib_plane_unused_GeoCoq.mid_of_pgram_diags SS U1 U2 og;
  ADGlib_unused_euclidean.mid_eqratio := ADGlib.ADGlib_plane_unused_GeoCoq.mid_eqratio SS U1 U2 og;
  ADGlib_unused_euclidean.sq_congruent_2 := ADGlib.ADGlib_plane_unused_GeoCoq.sq_congruent_2 SS U1 U2 og;
  ADGlib_unused_euclidean.sq_congruent_3 := ADGlib.ADGlib_plane_unused_GeoCoq.sq_congruent_3 SS U1 U2 og;
  ADGlib_unused_euclidean.sq_congruent_4 := ADGlib.ADGlib_plane_unused_GeoCoq.sq_congruent_4 SS U1 U2 og;
  ADGlib_unused_euclidean.sq_perp_2 := ADGlib.ADGlib_plane_unused_GeoCoq.sq_perp_2 SS U1 U2 og;
  ADGlib_unused_euclidean.sq_perp_3 := ADGlib.ADGlib_plane_unused_GeoCoq.sq_perp_3 SS U1 U2 og;
  ADGlib_unused_euclidean.sq_perp_4 := ADGlib.ADGlib_plane_unused_GeoCoq.sq_perp_4 SS U1 U2 og;
  ADGlib_unused_euclidean.cyc_of_chords := ADGlib.ADGlib_plane_unused_GeoCoq.cyc_of_chords SS U1 U2 og;
  ADGlib_unused_euclidean.pedal_ratio_2 := ADGlib.ADGlib_plane_unused_GeoCoq.pedal_ratio_2 SS U1 U2 og;
  ADGlib_unused_euclidean.tangent_secant_ratio := ADGlib.ADGlib_plane_unused_GeoCoq.tangent_secant_ratio SS U1 U2 og;
  ADGlib_unused_euclidean.cyc_circ_congruent := ADGlib.ADGlib_plane_unused_GeoCoq.cyc_circ_congruent SS U1 U2 og;
  ADGlib_unused_euclidean.sr_of_harm := ADGlib.ADGlib_plane_unused_GeoCoq.sr_of_harm SS U1 U2 og;
  ADGlib_unused_euclidean.negate_negate := ADGlib.ADGlib_plane_unused_GeoCoq.negate_negate SS U1 U2 og;
  ADGlib_unused_euclidean.pgram_of_sr := ADGlib.ADGlib_plane_unused_GeoCoq.pgram_of_sr SS U1 U2 og;
  ADGlib_unused_euclidean.sr_of_pgram_sides := ADGlib.ADGlib_plane_unused_GeoCoq.sr_of_pgram_sides SS U1 U2 og;
  ADGlib_unused_euclidean.harm_of_sr := ADGlib.ADGlib_plane_unused_GeoCoq.harm_of_sr SS U1 U2 og;
  ADGlib_unused_euclidean.sr_base_between := ADGlib.ADGlib_plane_unused_GeoCoq.sr_base_between SS U1 U2 og;
  ADGlib_unused_euclidean.sr_base_same_1 := ADGlib.ADGlib_plane_unused_GeoCoq.sr_base_same_1 SS U1 U2 og;
  ADGlib_unused_euclidean.sr_base_same_2 := ADGlib.ADGlib_plane_unused_GeoCoq.sr_base_same_2 SS U1 U2 og;
  ADGlib_unused_euclidean.sr_between := ADGlib.ADGlib_plane_unused_GeoCoq.sr_between SS U1 U2 og;
  ADGlib_unused_euclidean.sr_midpoint := ADGlib.ADGlib_plane_unused_GeoCoq.sr_midpoint SS U1 U2 og;
  ADGlib_unused_euclidean.sr_one_swap := ADGlib.ADGlib_plane_unused_GeoCoq.sr_one_swap SS U1 U2 og;
  ADGlib_unused_euclidean.sr_one_trans := ADGlib.ADGlib_plane_unused_GeoCoq.sr_one_trans SS U1 U2 og;
  ADGlib_unused_euclidean.sr_outside_1 := ADGlib.ADGlib_plane_unused_GeoCoq.sr_outside_1 SS U1 U2 og;
  ADGlib_unused_euclidean.sr_outside_2 := ADGlib.ADGlib_plane_unused_GeoCoq.sr_outside_2 SS U1 U2 og;
  ADGlib_unused_euclidean.sr_parallel_triangles := ADGlib.ADGlib_plane_unused_GeoCoq.sr_parallel_triangles SS U1 U2 og;
  ADGlib_unused_euclidean.sr_same_vec := ADGlib.ADGlib_plane_unused_GeoCoq.sr_same_vec SS U1 U2 og;
  ADGlib_unused_euclidean.sr_self := ADGlib.ADGlib_plane_unused_GeoCoq.sr_self SS U1 U2 og;
  ADGlib_unused_euclidean.sr_thales := ADGlib.ADGlib_plane_unused_GeoCoq.sr_thales SS U1 U2 og;
  ADGlib_unused_euclidean.sr_thales_converse := ADGlib.ADGlib_plane_unused_GeoCoq.sr_thales_converse SS U1 U2 og;
  ADGlib_unused_euclidean.sr_thales_parts := ADGlib.ADGlib_plane_unused_GeoCoq.sr_thales_parts SS U1 U2 og;
  ADGlib_unused_euclidean.sr_vector := ADGlib.ADGlib_plane_unused_GeoCoq.sr_vector SS U1 U2 og;
  ADGlib_unused_euclidean.times_negate_left := ADGlib.ADGlib_plane_unused_GeoCoq.times_negate_left SS U1 U2 og;
  ADGlib_unused_euclidean.times_negate_right := ADGlib.ADGlib_plane_unused_GeoCoq.times_negate_right SS U1 U2 og;
  ADGlib_unused_euclidean.vec_null := ADGlib.ADGlib_plane_unused_GeoCoq.vec_null SS U1 U2 og;
  ADGlib_unused_euclidean.vplus_zero := ADGlib.ADGlib_plane_unused_GeoCoq.vplus_zero SS U1 U2 og
|}.
Qed.

End ADGlib_unused_euclidean_plane.

End ADGlib_unused_euclidean_plane_proofs.
