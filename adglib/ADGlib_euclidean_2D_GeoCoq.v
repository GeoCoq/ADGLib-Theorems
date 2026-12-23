(** * The axioms of ADGlib_euclidean_2D.ax (Euclidean plane geometry) hold in GeoCoq

    The class [ADGlib_euclidean_2D] is proved in the model of a Euclidean Tarski plane with an
    orthonormal grid ([ADGlib_model.v], [ADGlib_euclidean_2D_plane_proofs]) by the lemmas of
    [ADGlib_plane_*_GeoCoq.v].  Rocq checks the final instance against the
    class generated from the .ax file. *)

Require Import GeoCoq.Main.main.
Require Import ADGlib.ADGlib_tactics.
Require Import ADGlib.ADGlib_lemmas.
Require Import ADGlib.ADGlib_signature.
Require ADGlib.ADGlib_euclidean_2D.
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

(** ** In the model of a Euclidean Tarski plane *)

Module ADGlib_euclidean_2D_plane_proofs.

Section ADGlib_euclidean_2D_plane.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

#[local] Instance ADGM : ADGlib_signature := ADGlib_model SS U1 U2 og.
#[local] Instance ADGME : ADGlib_equality := ADGlib_equality_GeoCoq SS U1 U2 og.

Lemma ADGlib_euclidean_2D_from_GeoCoq : @ADGlib_euclidean_2D.ADGlib_euclidean_2D _ ADGME.
Proof.
exact {|
  ADGlib_euclidean_2D.bet_of_bisector_foot := ADGlib.ADGlib_plane_core_GeoCoq.bet_of_bisector_foot SS U1 U2 og;
  ADGlib_euclidean_2D.para_of_double_angle := ADGlib.ADGlib_plane_core_GeoCoq.para_of_double_angle SS U1 U2 og;
  ADGlib_euclidean_2D.ang_right_90 := ADGlib.ADGlib_plane_core_GeoCoq.ang_right_90 SS U1 U2 og;
  ADGlib_euclidean_2D.simd_of_aa := ADGlib.ADGlib_plane_core_GeoCoq.simd_of_aa SS U1 U2 og;
  ADGlib_euclidean_2D.simr_of_aa := ADGlib.ADGlib_plane_core_GeoCoq.simr_of_aa SS U1 U2 og;
  ADGlib_euclidean_2D.simd_prop_2 := ADGlib.ADGlib_plane_core_GeoCoq.simd_prop_2 SS U1 U2 og;
  ADGlib_euclidean_2D.simd_prop_4 := ADGlib.ADGlib_plane_core_GeoCoq.simd_prop_4 SS U1 U2 og;
  ADGlib_euclidean_2D.simr_prop_1 := ADGlib.ADGlib_plane_core_GeoCoq.simr_prop_1 SS U1 U2 og;
  ADGlib_euclidean_2D.simr_prop_2 := ADGlib.ADGlib_plane_core_GeoCoq.simr_prop_2 SS U1 U2 og;
  ADGlib_euclidean_2D.simr_prop_4 := ADGlib.ADGlib_plane_core_GeoCoq.simr_prop_4 SS U1 U2 og;
  ADGlib_euclidean_2D.simd_of_sas := ADGlib.ADGlib_plane_core_GeoCoq.simd_of_sas SS U1 U2 og;
  ADGlib_euclidean_2D.simr_of_sas := ADGlib.ADGlib_plane_core_GeoCoq.simr_of_sas SS U1 U2 og;
  ADGlib_euclidean_2D.simr_of_common_vertex := ADGlib.ADGlib_plane_core_GeoCoq.simr_of_common_vertex SS U1 U2 og;
  ADGlib_euclidean_2D.ang_plus90_comm := ADGlib.ADGlib_plane_core_GeoCoq.ang_plus90_comm SS U1 U2 og;
  ADGlib_euclidean_2D.ncoll_of_eqangle_1 := ADGlib.ADGlib_plane_core_GeoCoq.ncoll_of_eqangle_1 SS U1 U2 og;
  ADGlib_euclidean_2D.nperp_of_bisector := ADGlib.ADGlib_plane_core_GeoCoq.nperp_of_bisector SS U1 U2 og;
  ADGlib_euclidean_2D.nperp_of_antiparallel := ADGlib.ADGlib_plane_core_GeoCoq.nperp_of_antiparallel SS U1 U2 og;
  ADGlib_euclidean_2D.orthocenter_perp := ADGlib.ADGlib_plane_core_GeoCoq.orthocenter_perp SS U1 U2 og;
  ADGlib_euclidean_2D.iso_base_angles := ADGlib.ADGlib_plane_core_GeoCoq.iso_base_angles SS U1 U2 og;
  ADGlib_euclidean_2D.perp_bisector := ADGlib.ADGlib_plane_core_GeoCoq.perp_bisector SS U1 U2 og;
  ADGlib_euclidean_2D.incenter_angle := ADGlib.ADGlib_plane_core_GeoCoq.incenter_angle SS U1 U2 og;
  ADGlib_euclidean_2D.incenter_bisect := ADGlib.ADGlib_plane_core_GeoCoq.incenter_bisect SS U1 U2 og;
  ADGlib_euclidean_2D.iso_trapezoid_angles := ADGlib.ADGlib_plane_core_GeoCoq.iso_trapezoid_angles SS U1 U2 og;
  ADGlib_euclidean_2D.ang_antisym := ADGlib.ADGlib_plane_core_GeoCoq.ang_antisym SS U1 U2 og;
  ADGlib_euclidean_2D.ang_self := ADGlib.ADGlib_plane_core_GeoCoq.ang_self SS U1 U2 og;
  ADGlib_euclidean_2D.ang_add := ADGlib.ADGlib_plane_core_GeoCoq.ang_add SS U1 U2 og;
  ADGlib_euclidean_2D.ang_exchange := ADGlib.ADGlib_plane_core_GeoCoq.ang_exchange SS U1 U2 og;
  ADGlib_euclidean_2D.perp_of_double_angle := ADGlib.ADGlib_plane_core_GeoCoq.perp_of_double_angle SS U1 U2 og;
  ADGlib_euclidean_2D.ang_antisym_90 := ADGlib.ADGlib_plane_core_GeoCoq.ang_antisym_90 SS U1 U2 og;
  ADGlib_euclidean_2D.ang_add_90_1 := ADGlib.ADGlib_plane_core_GeoCoq.ang_add_90_1 SS U1 U2 og;
  ADGlib_euclidean_2D.ang_add_90_2 := ADGlib.ADGlib_plane_core_GeoCoq.ang_add_90_2 SS U1 U2 og;
  ADGlib_euclidean_2D.ang_add_90_3 := ADGlib.ADGlib_plane_core_GeoCoq.ang_add_90_3 SS U1 U2 og;
  ADGlib_euclidean_2D.ang_swap_means_90_1 := ADGlib.ADGlib_plane_core_GeoCoq.ang_swap_means_90_1 SS U1 U2 og;
  ADGlib_euclidean_2D.ang_exchange_90_4 := ADGlib.ADGlib_plane_core_GeoCoq.ang_exchange_90_4 SS U1 U2 og;
  ADGlib_euclidean_2D.ang_exchange_90_5 := ADGlib.ADGlib_plane_core_GeoCoq.ang_exchange_90_5 SS U1 U2 og;
  ADGlib_euclidean_2D.bisector_of_equidistant := ADGlib.ADGlib_plane_core_GeoCoq.bisector_of_equidistant SS U1 U2 og;
  ADGlib_euclidean_2D.bisector_of_ratio := ADGlib.ADGlib_plane_core_GeoCoq.bisector_of_ratio SS U1 U2 og;
  ADGlib_euclidean_2D.bisector_ratio := ADGlib.ADGlib_plane_core_GeoCoq.bisector_ratio SS U1 U2 og;
  ADGlib_euclidean_2D.hypotenuse_median := ADGlib.ADGlib_plane_core_GeoCoq.hypotenuse_median SS U1 U2 og;
  ADGlib_euclidean_2D.mid_of_bisector_refl := ADGlib.ADGlib_plane_core_GeoCoq.mid_of_bisector_refl SS U1 U2 og;
  ADGlib_euclidean_2D.ang_central_half := ADGlib.ADGlib_plane_core_GeoCoq.ang_central_half SS U1 U2 og;
  ADGlib_euclidean_2D.cyc_of_right_angles := ADGlib.ADGlib_plane_core_GeoCoq.cyc_of_right_angles SS U1 U2 og;
  ADGlib_euclidean_2D.cyc_of_arc_midpoint := ADGlib.ADGlib_plane_core_GeoCoq.cyc_of_arc_midpoint SS U1 U2 og;
  ADGlib_euclidean_2D.cyc_three_circles := ADGlib.ADGlib_plane_core_GeoCoq.cyc_three_circles SS U1 U2 og;
  ADGlib_euclidean_2D.sa_perm := ADGlib.ADGlib_plane_core_GeoCoq.sa_perm SS U1 U2 og;
  ADGlib_euclidean_2D.sa_antisym := ADGlib.ADGlib_plane_core_GeoCoq.sa_antisym SS U1 U2 og;
  ADGlib_euclidean_2D.sa_nonzero := ADGlib.ADGlib_plane_core_GeoCoq.sa_nonzero SS U1 U2 og;
  ADGlib_euclidean_2D.sr_co_side := ADGlib.ADGlib_plane_core_GeoCoq.sr_co_side SS U1 U2 og;
  ADGlib_euclidean_2D.perp_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.perp_intro SS U1 U2 og;
  ADGlib_euclidean_2D.perp_elim := ADGlib.ADGlib_plane_definitions_GeoCoq.perp_elim SS U1 U2 og;
  ADGlib_euclidean_2D.fang_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.fang_intro SS U1 U2 og;
  ADGlib_euclidean_2D.circ_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.circ_intro SS U1 U2 og;
  ADGlib_euclidean_2D.cyc_intro_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.cyc_intro_1 SS U1 U2 og;
  ADGlib_euclidean_2D.cyc_intro_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.cyc_intro_2 SS U1 U2 og;
  ADGlib_euclidean_2D.cyc_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.cyc_elim_1 SS U1 U2 og;
  ADGlib_euclidean_2D.cyc_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.cyc_elim_2 SS U1 U2 og;
  ADGlib_euclidean_2D.cyc_elim_3 := ADGlib.ADGlib_plane_definitions_GeoCoq.cyc_elim_3 SS U1 U2 og;
  ADGlib_euclidean_2D.cyc_elim_4 := ADGlib.ADGlib_plane_definitions_GeoCoq.cyc_elim_4 SS U1 U2 og
|}.
Qed.

End ADGlib_euclidean_2D_plane.

End ADGlib_euclidean_2D_plane_proofs.
