(** * The axioms of ADGlib_unused_euclidean_2D.ax (Euclidean plane geometry) hold in GeoCoq

    The class [ADGlib_unused_euclidean_2D] is proved in the model of a Euclidean Tarski plane with an
    orthonormal grid ([ADGlib_model.v], [ADGlib_unused_euclidean_2D_plane_proofs]) by the lemmas of
    [ADGlib_plane_*_GeoCoq.v].  Rocq checks the final instance against the
    class generated from the .ax file. *)

Require Import GeoCoq.Main.main.
Require Import ADGlib.ADGlib_tactics.
Require Import ADGlib.ADGlib_lemmas.
Require Import ADGlib.ADGlib_signature.
Require ADGlib.ADGlib_unused_euclidean_2D.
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

(** ** In the model of a Euclidean Tarski plane *)

Module ADGlib_unused_euclidean_2D_plane_proofs.

Section ADGlib_unused_euclidean_2D_plane.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

#[local] Instance ADGM : ADGlib_signature := ADGlib_model SS U1 U2 og.
#[local] Instance ADGME : ADGlib_equality := ADGlib_equality_GeoCoq SS U1 U2 og.

Lemma ADGlib_unused_euclidean_2D_from_GeoCoq : @ADGlib_unused_euclidean_2D.ADGlib_unused_euclidean_2D _ ADGME.
Proof.
exact {|
  ADGlib_unused_euclidean_2D.cgt_of_aas_ab_dir := ADGlib.ADGlib_plane_unused_GeoCoq.cgt_of_aas_ab_dir SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgt_of_aas_ab_rev := ADGlib.ADGlib_plane_unused_GeoCoq.cgt_of_aas_ab_rev SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgt_of_aas_ac_dir := ADGlib.ADGlib_plane_unused_GeoCoq.cgt_of_aas_ac_dir SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgt_of_aas_ac_rev := ADGlib.ADGlib_plane_unused_GeoCoq.cgt_of_aas_ac_rev SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgt_of_asa_dir := ADGlib.ADGlib_plane_unused_GeoCoq.cgt_of_asa_dir SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgt_of_asa_rev := ADGlib.ADGlib_plane_unused_GeoCoq.cgt_of_asa_rev SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgt_of_sas_dir := ADGlib.ADGlib_plane_unused_GeoCoq.cgt_of_sas_dir SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgt_of_sas_rev := ADGlib.ADGlib_plane_unused_GeoCoq.cgt_of_sas_rev SS U1 U2 og;
  ADGlib_unused_euclidean_2D.thales_1_1 := ADGlib.ADGlib_plane_unused_GeoCoq.thales_1_1 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgd_of_asa := ADGlib.ADGlib_plane_unused_GeoCoq.cgd_of_asa SS U1 U2 og;
  ADGlib_unused_euclidean_2D.simd_prop_1 := ADGlib.ADGlib_plane_unused_GeoCoq.simd_prop_1 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.simd_prop_3 := ADGlib.ADGlib_plane_unused_GeoCoq.simd_prop_3 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.simd_prop_5 := ADGlib.ADGlib_plane_unused_GeoCoq.simd_prop_5 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.simr_prop_3 := ADGlib.ADGlib_plane_unused_GeoCoq.simr_prop_3 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.simr_prop_5 := ADGlib.ADGlib_plane_unused_GeoCoq.simr_prop_5 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.simd_of_sss := ADGlib.ADGlib_plane_unused_GeoCoq.simd_of_sss SS U1 U2 og;
  ADGlib_unused_euclidean_2D.simr_of_sss := ADGlib.ADGlib_plane_unused_GeoCoq.simr_of_sss SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgd_of_sas := ADGlib.ADGlib_plane_unused_GeoCoq.cgd_of_sas SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgr_of_sas := ADGlib.ADGlib_plane_unused_GeoCoq.cgr_of_sas SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgd_of_ratios_side := ADGlib.ADGlib_plane_unused_GeoCoq.cgd_of_ratios_side SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgd_of_simd_side := ADGlib.ADGlib_plane_unused_GeoCoq.cgd_of_simd_side SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgr_of_ratios_side := ADGlib.ADGlib_plane_unused_GeoCoq.cgr_of_ratios_side SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgr_of_simr_side := ADGlib.ADGlib_plane_unused_GeoCoq.cgr_of_simr_side SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgd_prop_2 := ADGlib.ADGlib_plane_unused_GeoCoq.cgd_prop_2 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cgr_prop_2 := ADGlib.ADGlib_plane_unused_GeoCoq.cgr_prop_2 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.npara_of_arc_midpoint := ADGlib.ADGlib_plane_unused_GeoCoq.npara_of_arc_midpoint SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ncoll_of_eqangle_3 := ADGlib.ADGlib_plane_unused_GeoCoq.ncoll_of_eqangle_3 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ncoll_of_eqangle_2 := ADGlib.ADGlib_plane_unused_GeoCoq.ncoll_of_eqangle_2 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_rot_90 := ADGlib.ADGlib_plane_unused_GeoCoq.ang_rot_90 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_swap_means := ADGlib.ADGlib_plane_unused_GeoCoq.ang_swap_means SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_swap_means_90_2 := ADGlib.ADGlib_plane_unused_GeoCoq.ang_swap_means_90_2 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_swap_means_90_3 := ADGlib.ADGlib_plane_unused_GeoCoq.ang_swap_means_90_3 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_swap_means_90_4 := ADGlib.ADGlib_plane_unused_GeoCoq.ang_swap_means_90_4 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_swap_means_90_5 := ADGlib.ADGlib_plane_unused_GeoCoq.ang_swap_means_90_5 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_swap_means_90_6 := ADGlib.ADGlib_plane_unused_GeoCoq.ang_swap_means_90_6 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_swap_means_90_7 := ADGlib.ADGlib_plane_unused_GeoCoq.ang_swap_means_90_7 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_zero := ADGlib.ADGlib_plane_unused_GeoCoq.ang_zero SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_zero_90 := ADGlib.ADGlib_plane_unused_GeoCoq.ang_zero_90 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.bisector_of_chords := ADGlib.ADGlib_plane_unused_GeoCoq.bisector_of_chords SS U1 U2 og;
  ADGlib_unused_euclidean_2D.bisector_incenter_conv := ADGlib.ADGlib_plane_unused_GeoCoq.bisector_incenter_conv SS U1 U2 og;
  ADGlib_unused_euclidean_2D.perp_of_iso_bisector := ADGlib.ADGlib_plane_unused_GeoCoq.perp_of_iso_bisector SS U1 U2 og;
  ADGlib_unused_euclidean_2D.inv_inv := ADGlib.ADGlib_plane_unused_GeoCoq.inv_inv SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_90_perm := ADGlib.ADGlib_plane_unused_GeoCoq.ang_90_perm SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_plus90_move := ADGlib.ADGlib_plane_unused_GeoCoq.ang_plus90_move SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_plus90_twice := ADGlib.ADGlib_plane_unused_GeoCoq.ang_plus90_twice SS U1 U2 og;
  ADGlib_unused_euclidean_2D.plus_assoc := ADGlib.ADGlib_plane_unused_GeoCoq.plus_assoc SS U1 U2 og;
  ADGlib_unused_euclidean_2D.plus_comm := ADGlib.ADGlib_plane_unused_GeoCoq.plus_comm SS U1 U2 og;
  ADGlib_unused_euclidean_2D.plus_inv := ADGlib.ADGlib_plane_unused_GeoCoq.plus_inv SS U1 U2 og;
  ADGlib_unused_euclidean_2D.plus_zero := ADGlib.ADGlib_plane_unused_GeoCoq.plus_zero SS U1 U2 og;
  ADGlib_unused_euclidean_2D.dir_of_eq_angle := ADGlib.ADGlib_plane_unused_GeoCoq.dir_of_eq_angle SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_exchange_90_1 := ADGlib.ADGlib_plane_unused_GeoCoq.ang_exchange_90_1 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_exchange_90_2 := ADGlib.ADGlib_plane_unused_GeoCoq.ang_exchange_90_2 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_exchange_90_3 := ADGlib.ADGlib_plane_unused_GeoCoq.ang_exchange_90_3 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_exchange_90_6 := ADGlib.ADGlib_plane_unused_GeoCoq.ang_exchange_90_6 SS U1 U2 og;
  ADGlib_unused_euclidean_2D.bisector_ratio_conv := ADGlib.ADGlib_plane_unused_GeoCoq.bisector_ratio_conv SS U1 U2 og;
  ADGlib_unused_euclidean_2D.iso_of_base_angles := ADGlib.ADGlib_plane_unused_GeoCoq.iso_of_base_angles SS U1 U2 og;
  ADGlib_unused_euclidean_2D.tangent_angle := ADGlib.ADGlib_plane_unused_GeoCoq.tangent_angle SS U1 U2 og;
  ADGlib_unused_euclidean_2D.tangent_of_angle := ADGlib.ADGlib_plane_unused_GeoCoq.tangent_of_angle SS U1 U2 og;
  ADGlib_unused_euclidean_2D.diameter_rightAngle := ADGlib.ADGlib_plane_unused_GeoCoq.diameter_rightAngle SS U1 U2 og;
  ADGlib_unused_euclidean_2D.perp_bisector_congruent := ADGlib.ADGlib_plane_unused_GeoCoq.perp_bisector_congruent SS U1 U2 og;
  ADGlib_unused_euclidean_2D.perp_of_common_angle := ADGlib.ADGlib_plane_unused_GeoCoq.perp_of_common_angle SS U1 U2 og;
  ADGlib_unused_euclidean_2D.mid_of_right_triangle := ADGlib.ADGlib_plane_unused_GeoCoq.mid_of_right_triangle SS U1 U2 og;
  ADGlib_unused_euclidean_2D.circ_angle_sum := ADGlib.ADGlib_plane_unused_GeoCoq.circ_angle_sum SS U1 U2 og;
  ADGlib_unused_euclidean_2D.circ_angle_sum_len := ADGlib.ADGlib_plane_unused_GeoCoq.circ_angle_sum_len SS U1 U2 og;
  ADGlib_unused_euclidean_2D.ang_central_double := ADGlib.ADGlib_plane_unused_GeoCoq.ang_central_double SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cyc_of_circ := ADGlib.ADGlib_plane_unused_GeoCoq.cyc_of_circ SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cyc_trapezoid_angles := ADGlib.ADGlib_plane_unused_GeoCoq.cyc_trapezoid_angles SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cyc_of_bisectors := ADGlib.ADGlib_plane_unused_GeoCoq.cyc_of_bisectors SS U1 U2 og;
  ADGlib_unused_euclidean_2D.cyc_chord_angles := ADGlib.ADGlib_plane_unused_GeoCoq.cyc_chord_angles SS U1 U2 og;
  ADGlib_unused_euclidean_2D.sr_co_side_p := ADGlib.ADGlib_plane_unused_GeoCoq.sr_co_side_p SS U1 U2 og;
  ADGlib_unused_euclidean_2D.sr_co_side_q := ADGlib.ADGlib_plane_unused_GeoCoq.sr_co_side_q SS U1 U2 og
|}.
Qed.

End ADGlib_unused_euclidean_2D_plane.

End ADGlib_unused_euclidean_2D_plane_proofs.
