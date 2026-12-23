(** * The axioms of ADGlib_unused_neutral_2D.ax (neutral plane geometry) hold in GeoCoq

    The class [ADGlib_unused_neutral_2D] (the axioms on points) is proved in the model of points of
    every Tarski plane without parallel postulate ([ADGlib_point_model.v], [ADGlib_unused_neutral_2D_proofs]).
    The class [ADGlib_unused_neutral_2D_in_plane] (the axioms which use directions, angles,
    numbers or vectors, and those of [in_plane.txt]) and the class [ADGlib_unused_neutral_2D]
    are proved in the model of a Euclidean Tarski plane ([ADGlib_unused_neutral_2D_plane_proofs]),
    where the classes of all the geometries hold together, by the lemmas of
    [ADGlib_plane_*_GeoCoq.v].

    The proofs in the model of points are edited by hand (they were generated
    from proofs/point.proofs until 2026-12-17).  Rocq checks the final instances
    against the classes generated from the .ax files. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.full_angles_ratios_properties.
Require Import GeoCoq.Main.Annexes.triangle_circle_theorems.
Require Import ADGlib.ADGlib_point_model.
Require Import ADGlib.ADGlib_point_tactics.
Require Import ADGlib.ADGlib_tactics.
Require Import ADGlib.ADGlib_lemmas.
Require Import ADGlib.ADGlib_signature.
Require ADGlib.ADGlib_unused_neutral_2D.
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

Module ADGlib_unused_neutral_2D_proofs.

Section ADGlib_unused_neutral_2D_GeoCoq.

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

Lemma sor_refl_proof :
  forall (A B C : Point),
  not_collinear A B C -> sameOrientation A B C A B C.
Proof.
prep.
first [ solve [ unshelve (apply eqo_refl; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgd_of_cgt_proof :
  forall (A B C D E F : Point),
  congruentTriangles A B C D E F ->
  sameOrientation A B C D E F ->
  congruentTrianglesDirectly A B C D E F.
Proof.
prep.
first [ solve [ unshelve (split; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgr_of_cgt_proof :
  forall (A B C D E F : Point),
  congruentTriangles A B C D E F ->
  sameOrientation A B C D F E ->
  congruentTrianglesOppositely A B C D E F.
Proof.
prep.
first [ solve [ unshelve (split; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgt_of_cgr_proof :
  forall (A B C D E F : Point),
  congruentTrianglesOppositely A B C D E F -> congruentTriangles A B C D E F.
Proof.
prep.
first [ solve [ unshelve (unfold congruentTrianglesReverse in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgd_prop_1_proof :
  forall (A B C P Q R : Point),
  congruentTrianglesDirectly A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  similarTrianglesDirectly A B C P Q R.
Proof.
prep.
first [ solve [ unshelve (use (congruent_triangles_direct_properties A B C P Q R)); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgr_prop_1_proof :
  forall (A B C P Q R : Point),
  congruentTrianglesOppositely A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  similarTrianglesOppositely A B C P Q R.
Proof.
prep.
first [ solve [ unshelve (use (congruent_triangles_reverse_properties A B C P Q R)); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ncoll_of_sor_2_proof :
  forall (A B C X Y Z : Point),
  sameOrientation A B C X Y Z -> not_collinear X Y Z.
Proof.
prep.
first [ solve [ unshelve (unfold gc_sameOrientation, eqo in *; spliter; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ADGlib_unused_neutral_2D_from_GeoCoq : @ADGlib_unused_neutral_2D.ADGlib_unused_neutral_2D _ ADGPE.
Proof.
exact {|
  ADGlib_unused_neutral_2D.sor_refl := sor_refl_proof;
  ADGlib_unused_neutral_2D.cgd_of_cgt := cgd_of_cgt_proof;
  ADGlib_unused_neutral_2D.cgr_of_cgt := cgr_of_cgt_proof;
  ADGlib_unused_neutral_2D.cgt_of_cgr := cgt_of_cgr_proof;
  ADGlib_unused_neutral_2D.cgd_prop_1 := cgd_prop_1_proof;
  ADGlib_unused_neutral_2D.cgr_prop_1 := cgr_prop_1_proof;
  ADGlib_unused_neutral_2D.ncoll_of_sor_2 := ncoll_of_sor_2_proof
|}.
Qed.

End ADGlib_unused_neutral_2D_GeoCoq.

End ADGlib_unused_neutral_2D_proofs.

(** ** In the model of a Euclidean Tarski plane *)

Module ADGlib_unused_neutral_2D_plane_proofs.

Section ADGlib_unused_neutral_2D_plane.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

#[local] Instance ADGM : ADGlib_signature := ADGlib_model SS U1 U2 og.
#[local] Instance ADGME : ADGlib_equality := ADGlib_equality_GeoCoq SS U1 U2 og.

Lemma ADGlib_unused_neutral_2D_from_GeoCoq : @ADGlib_unused_neutral_2D.ADGlib_unused_neutral_2D _ ADGME.
Proof.
exact {|
  ADGlib_unused_neutral_2D.sor_refl := ADGlib.ADGlib_plane_unused_GeoCoq.sor_refl SS U1 U2 og;
  ADGlib_unused_neutral_2D.cgd_of_cgt := ADGlib.ADGlib_plane_unused_GeoCoq.cgd_of_cgt SS U1 U2 og;
  ADGlib_unused_neutral_2D.cgr_of_cgt := ADGlib.ADGlib_plane_unused_GeoCoq.cgr_of_cgt SS U1 U2 og;
  ADGlib_unused_neutral_2D.cgt_of_cgr := ADGlib.ADGlib_plane_unused_GeoCoq.cgt_of_cgr SS U1 U2 og;
  ADGlib_unused_neutral_2D.cgd_prop_1 := ADGlib.ADGlib_plane_unused_GeoCoq.cgd_prop_1 SS U1 U2 og;
  ADGlib_unused_neutral_2D.cgr_prop_1 := ADGlib.ADGlib_plane_unused_GeoCoq.cgr_prop_1 SS U1 U2 og;
  ADGlib_unused_neutral_2D.ncoll_of_sor_2 := ADGlib.ADGlib_plane_unused_GeoCoq.ncoll_of_sor_2 SS U1 U2 og
|}.
Qed.

Lemma ADGlib_unused_neutral_2D_in_plane_from_GeoCoq : @ADGlib_unused_neutral_2D.ADGlib_unused_neutral_2D_in_plane _ ADGME.
Proof.
exact {|
  ADGlib_unused_neutral_2D.bet_of_crossing := ADGlib.ADGlib_plane_unused_GeoCoq.bet_of_crossing SS U1 U2 og;
  ADGlib_unused_neutral_2D.sor_of_bet_2 := ADGlib.ADGlib_plane_unused_GeoCoq.sor_of_bet_2 SS U1 U2 og;
  ADGlib_unused_neutral_2D.sor_vertical := ADGlib.ADGlib_plane_unused_GeoCoq.sor_vertical SS U1 U2 og;
  ADGlib_unused_neutral_2D.cgd_perm := ADGlib.ADGlib_plane_unused_GeoCoq.cgd_perm SS U1 U2 og;
  ADGlib_unused_neutral_2D.cgr_perm := ADGlib.ADGlib_plane_unused_GeoCoq.cgr_perm SS U1 U2 og;
  ADGlib_unused_neutral_2D.sor_perm_2 := ADGlib.ADGlib_plane_unused_GeoCoq.sor_perm_2 SS U1 U2 og;
  ADGlib_unused_neutral_2D.simd_perm_1 := ADGlib.ADGlib_plane_unused_GeoCoq.simd_perm_1 SS U1 U2 og;
  ADGlib_unused_neutral_2D.simr_perm_1 := ADGlib.ADGlib_plane_unused_GeoCoq.simr_perm_1 SS U1 U2 og;
  ADGlib_unused_neutral_2D.simr_perm_2 := ADGlib.ADGlib_plane_unused_GeoCoq.simr_perm_2 SS U1 U2 og;
  ADGlib_unused_neutral_2D.simr_perm_3 := ADGlib.ADGlib_plane_unused_GeoCoq.simr_perm_3 SS U1 U2 og;
  ADGlib_unused_neutral_2D.ncoll_of_arc_midpoint := ADGlib.ADGlib_plane_unused_GeoCoq.ncoll_of_arc_midpoint SS U1 U2 og;
  ADGlib_unused_neutral_2D.radical_center := ADGlib.ADGlib_plane_unused_GeoCoq.radical_center SS U1 U2 og
|}.
Qed.

End ADGlib_unused_neutral_2D_plane.

End ADGlib_unused_neutral_2D_plane_proofs.
