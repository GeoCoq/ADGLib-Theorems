(** * The axioms of ADGlib_euclidean.ax (Euclidean geometry, in any dimension) hold in GeoCoq

    The class [ADGlib_euclidean] (the axioms on points) is proved in the model of points of
    every Euclidean Tarski space, without upper dimension axiom ([ADGlib_point_model.v], [ADGlib_euclidean_proofs]).
    The class [ADGlib_euclidean_in_plane] (the axioms which use directions, angles,
    numbers or vectors, and those of [in_plane.txt]) and the class [ADGlib_euclidean]
    are proved in the model of a Euclidean Tarski plane ([ADGlib_euclidean_plane_proofs]),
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
Require ADGlib.ADGlib_euclidean.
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

Module ADGlib_euclidean_proofs.

Section ADGlib_euclidean_GeoCoq.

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

Lemma ncoll_of_parallels_proof :
  forall (M K L A B C : Point),
  parallel M K A B ->
  parallel M L A C ->
  not_collinear A B C ->
  not_equal M K ->
  not_equal M L ->
  not_collinear M K L.
Proof.
prep.
first [ solve [ unshelve (intro HC; match goal with Hn : ~ Definitions.collinear A B C |- _ => apply Hn end;
apply par_id; apply (par_trans A B M K A C); [Par|];
apply par_symmetry, (par_col_par A C M L K); [auto|Par|Col]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ADGlib_euclidean_from_GeoCoq : @ADGlib_euclidean.ADGlib_euclidean _ ADGPE.
Proof.
exact {|
  ADGlib_euclidean.ncoll_of_parallels := ncoll_of_parallels_proof
|}.
Qed.

End ADGlib_euclidean_GeoCoq.

End ADGlib_euclidean_proofs.

(** ** In the model of a Euclidean Tarski plane *)

Module ADGlib_euclidean_plane_proofs.

Section ADGlib_euclidean_plane.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

#[local] Instance ADGM : ADGlib_signature := ADGlib_model SS U1 U2 og.
#[local] Instance ADGME : ADGlib_equality := ADGlib_equality_GeoCoq SS U1 U2 og.

Lemma ADGlib_euclidean_from_GeoCoq : @ADGlib_euclidean.ADGlib_euclidean _ ADGME.
Proof.
exact {|
  ADGlib_euclidean.ncoll_of_parallels := ADGlib.ADGlib_plane_core_GeoCoq.ncoll_of_parallels SS U1 U2 og
|}.
Qed.

Lemma ADGlib_euclidean_in_plane_from_GeoCoq : @ADGlib_euclidean.ADGlib_euclidean_in_plane _ ADGME.
Proof.
exact {|
  ADGlib_euclidean.dir_of_coll := ADGlib.ADGlib_plane_core_GeoCoq.dir_of_coll SS U1 U2 og;
  ADGlib_euclidean.coll_of_dir := ADGlib.ADGlib_plane_core_GeoCoq.coll_of_dir SS U1 U2 og;
  ADGlib_euclidean.thales_3 := ADGlib.ADGlib_plane_core_GeoCoq.thales_3 SS U1 U2 og;
  ADGlib_euclidean.thales_2 := ADGlib.ADGlib_plane_core_GeoCoq.thales_2 SS U1 U2 og;
  ADGlib_euclidean.dir_perm := ADGlib.ADGlib_plane_core_GeoCoq.dir_perm SS U1 U2 og;
  ADGlib_euclidean.len_perm := ADGlib.ADGlib_plane_core_GeoCoq.len_perm SS U1 U2 og;
  ADGlib_euclidean.vplus_comm := ADGlib.ADGlib_plane_core_GeoCoq.vplus_comm SS U1 U2 og;
  ADGlib_euclidean.ncoll_of_circle := ADGlib.ADGlib_plane_core_GeoCoq.ncoll_of_circle SS U1 U2 og;
  ADGlib_euclidean.thales_1_2 := ADGlib.ADGlib_plane_core_GeoCoq.thales_1_2 SS U1 U2 og;
  ADGlib_euclidean.thales_4 := ADGlib.ADGlib_plane_core_GeoCoq.thales_4 SS U1 U2 og;
  ADGlib_euclidean.ratio_split := ADGlib.ADGlib_plane_core_GeoCoq.ratio_split SS U1 U2 og;
  ADGlib_euclidean.ratio_self := ADGlib.ADGlib_plane_core_GeoCoq.ratio_self SS U1 U2 og;
  ADGlib_euclidean.ratio_mul := ADGlib.ADGlib_plane_core_GeoCoq.ratio_mul SS U1 U2 og;
  ADGlib_euclidean.ratio_one := ADGlib.ADGlib_plane_core_GeoCoq.ratio_one SS U1 U2 og;
  ADGlib_euclidean.ratio_swap_means := ADGlib.ADGlib_plane_core_GeoCoq.ratio_swap_means SS U1 U2 og;
  ADGlib_euclidean.congruent_of_power := ADGlib.ADGlib_plane_core_GeoCoq.congruent_of_power SS U1 U2 og;
  ADGlib_euclidean.midline_para := ADGlib.ADGlib_plane_core_GeoCoq.midline_para SS U1 U2 og;
  ADGlib_euclidean.mid_ratio_half := ADGlib.ADGlib_plane_core_GeoCoq.mid_ratio_half SS U1 U2 og;
  ADGlib_euclidean.midline_ratio := ADGlib.ADGlib_plane_core_GeoCoq.midline_ratio SS U1 U2 og;
  ADGlib_euclidean.circ_radius := ADGlib.ADGlib_plane_core_GeoCoq.circ_radius SS U1 U2 og;
  ADGlib_euclidean.cyc_center_congruent := ADGlib.ADGlib_plane_core_GeoCoq.cyc_center_congruent SS U1 U2 og;
  ADGlib_euclidean.pedal_ratio_1 := ADGlib.ADGlib_plane_core_GeoCoq.pedal_ratio_1 SS U1 U2 og;
  ADGlib_euclidean.cyc_of_radical_axis := ADGlib.ADGlib_plane_core_GeoCoq.cyc_of_radical_axis SS U1 U2 og;
  ADGlib_euclidean.cyc_of_secants := ADGlib.ADGlib_plane_core_GeoCoq.cyc_of_secants SS U1 U2 og;
  ADGlib_euclidean.sr_midpoint_converse := ADGlib.ADGlib_plane_core_GeoCoq.sr_midpoint_converse SS U1 U2 og;
  ADGlib_euclidean.sr_vector_converse := ADGlib.ADGlib_plane_core_GeoCoq.sr_vector_converse SS U1 U2 og;
  ADGlib_euclidean.sr_reverse_first := ADGlib.ADGlib_plane_core_GeoCoq.sr_reverse_first SS U1 U2 og;
  ADGlib_euclidean.sr_reverse_second := ADGlib.ADGlib_plane_core_GeoCoq.sr_reverse_second SS U1 U2 og;
  ADGlib_euclidean.sr_chain := ADGlib.ADGlib_plane_core_GeoCoq.sr_chain SS U1 U2 og;
  ADGlib_euclidean.sr_inverse := ADGlib.ADGlib_plane_core_GeoCoq.sr_inverse SS U1 U2 og;
  ADGlib_euclidean.sr_midline := ADGlib.ADGlib_plane_core_GeoCoq.sr_midline SS U1 U2 og;
  ADGlib_euclidean.ratio_negate_left := ADGlib.ADGlib_plane_core_GeoCoq.ratio_negate_left SS U1 U2 og;
  ADGlib_euclidean.ratio_negate_right := ADGlib.ADGlib_plane_core_GeoCoq.ratio_negate_right SS U1 U2 og;
  ADGlib_euclidean.vec_chasles := ADGlib.ADGlib_plane_core_GeoCoq.vec_chasles SS U1 U2 og;
  ADGlib_euclidean.vplus_assoc := ADGlib.ADGlib_plane_core_GeoCoq.vplus_assoc SS U1 U2 og;
  ADGlib_euclidean.sr_one_vec := ADGlib.ADGlib_plane_core_GeoCoq.sr_one_vec SS U1 U2 og;
  ADGlib_euclidean.vec_sr_one := ADGlib.ADGlib_plane_core_GeoCoq.vec_sr_one SS U1 U2 og;
  ADGlib_euclidean.para_of_sr_one := ADGlib.ADGlib_plane_core_GeoCoq.para_of_sr_one SS U1 U2 og;
  ADGlib_euclidean.sr_of_pgram := ADGlib.ADGlib_plane_core_GeoCoq.sr_of_pgram SS U1 U2 og;
  ADGlib_euclidean.sr_thales_seg := ADGlib.ADGlib_plane_core_GeoCoq.sr_thales_seg SS U1 U2 og;
  ADGlib_euclidean.sr_complement := ADGlib.ADGlib_plane_core_GeoCoq.sr_complement SS U1 U2 og;
  ADGlib_euclidean.times_comm := ADGlib.ADGlib_plane_core_GeoCoq.times_comm SS U1 U2 og;
  ADGlib_euclidean.ratio_mul_negate := ADGlib.ADGlib_plane_core_GeoCoq.ratio_mul_negate SS U1 U2 og;
  ADGlib_euclidean.ratio_inv_gen := ADGlib.ADGlib_plane_core_GeoCoq.ratio_inv_gen SS U1 U2 og;
  ADGlib_euclidean.ratio_mul_gen := ADGlib.ADGlib_plane_core_GeoCoq.ratio_mul_gen SS U1 U2 og;
  ADGlib_euclidean.len_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.len_intro SS U1 U2 og;
  ADGlib_euclidean.len_elim := ADGlib.ADGlib_plane_definitions_GeoCoq.len_elim SS U1 U2 og;
  ADGlib_euclidean.para_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.para_intro SS U1 U2 og;
  ADGlib_euclidean.para_elim := ADGlib.ADGlib_plane_definitions_GeoCoq.para_elim SS U1 U2 og;
  ADGlib_euclidean.nz_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.nz_intro SS U1 U2 og;
  ADGlib_euclidean.nz_elim := ADGlib.ADGlib_plane_definitions_GeoCoq.nz_elim SS U1 U2 og;
  ADGlib_euclidean.mid_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.mid_intro SS U1 U2 og;
  ADGlib_euclidean.mid_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.mid_elim_1 SS U1 U2 og;
  ADGlib_euclidean.circ_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.circ_elim_1 SS U1 U2 og;
  ADGlib_euclidean.circ_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.circ_elim_2 SS U1 U2 og;
  ADGlib_euclidean.sim_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.sim_intro SS U1 U2 og;
  ADGlib_euclidean.sim_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.sim_elim_1 SS U1 U2 og;
  ADGlib_euclidean.sim_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.sim_elim_2 SS U1 U2 og;
  ADGlib_euclidean.harm_intro_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.harm_intro_1 SS U1 U2 og;
  ADGlib_euclidean.harm_intro_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.harm_intro_2 SS U1 U2 og;
  ADGlib_euclidean.harm_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.harm_elim_1 SS U1 U2 og;
  ADGlib_euclidean.harm_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.harm_elim_2 SS U1 U2 og;
  ADGlib_euclidean.harm_elim_3 := ADGlib.ADGlib_plane_definitions_GeoCoq.harm_elim_3 SS U1 U2 og
|}.
Qed.

End ADGlib_euclidean_plane.

End ADGlib_euclidean_plane_proofs.
