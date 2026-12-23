(** * The axioms of ADGlib_neutral.ax (neutral geometry, in any dimension) hold in GeoCoq

    The class [ADGlib_neutral] (the axioms on points) is proved in the model of points of
    every Tarski space without parallel postulate and upper dimension axiom ([ADGlib_point_model.v], [ADGlib_neutral_proofs]).
    The class [ADGlib_neutral_in_plane] (the axioms which use directions, angles,
    numbers or vectors, and those of [in_plane.txt]) and the class [ADGlib_neutral]
    are proved in the model of a Euclidean Tarski plane ([ADGlib_neutral_plane_proofs]),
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
Require ADGlib.ADGlib_neutral.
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

Module ADGlib_neutral_proofs.

Section ADGlib_neutral_GeoCoq.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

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

Lemma coll_of_mid_proof :
  forall (X Y Z : Point),
  midpoint Y X Z -> collinear X Y Z.
Proof.
prep.
first [ solve [ unshelve (match goal with H : Definitions.midpoint _ _ _ |- _ => destruct H end; apply bet_col; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma bet_of_mid_proof :
  forall (X Y Z : Point),
  midpoint Z X Y -> not_equal X Y -> between X Z Y.
Proof.
prep.
first [ solve [ unshelve (match goal with Hm : Definitions.midpoint Z X Y |- _ =>
  assert (Hm' := Hm); destruct Hm' as [Hb _];
  split; [exact Hb|split; intro; subst;
    [apply is_midpoint_id in Hm|apply is_midpoint_id_2 in Hm]; congruence] end); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma coll_triv_proof :
  forall (A B : Point),
  collinear A A B.
Proof.
prep.
first [ solve [ unshelve (Col); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma coll_trans_proof :
  forall (A B C D : Point),
  collinear C A B -> collinear D A B -> not_equal A B -> collinear D A C.
Proof.
prep.
first [ solve [ unshelve (first [ColR | assert (Hc : Definitions.collinear A C D) by (apply (col_transitivity_1 A B); Col); Col]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma para_of_bisect_diags_proof :
  forall (A H C J D : Point),
  midpoint A H C -> midpoint A J D -> not_equal H J -> not_equal C D -> parallel H J D C.
Proof.
prep.
first [ solve [ unshelve (apply par_right_comm, (l12_17 H J C D A); assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma coll_of_bet_proof :
  forall (X Y Z : Point),
  between X Y Z -> collinear X Y Z.
Proof.
prep.
first [ solve [ unshelve (match goal with H : Definitions.between _ _ _ |- _ => destruct H end; apply bet_col; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma coll_of_foot_proof :
  forall (X Y U Z : Point),
  foot X Y U Z -> not_equal U Z -> collinear X U Z.
Proof.
prep.
first [ solve [ unshelve (unfold footT in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgt_perm_1_proof :
  forall (X Y Z U V W : Point),
  congruentTriangles X Y Z U V W -> congruentTriangles Z X Y W U V.
Proof.
prep.
first [ solve [ unshelve (unfold gc_congruentTriangles in *; saturate; repeat split; Cong); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma coll_perm_1_proof :
  forall (A B C : Point),
  collinear A B C -> collinear A C B.
Proof.
prep.
first [ solve [ unshelve (Col); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma coll_perm_2_proof :
  forall (A B C : Point),
  collinear A B C -> collinear B A C.
Proof.
prep.
first [ solve [ unshelve (Col); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma mid_perm_proof :
  forall (M A B : Point),
  midpoint M A B -> midpoint M B A.
Proof.
prep.
first [ solve [ unshelve (apply l7_2; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma circ_perm_1_proof :
  forall (O A B C : Point),
  circumcenter O A B C -> circumcenter O B A C.
Proof.
prep.
first [ solve [ unshelve (circ); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma circ_perm_2_proof :
  forall (O A B C : Point),
  circumcenter O A B C -> circumcenter O A C B.
Proof.
prep.
first [ solve [ unshelve (circ); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_perm_proof :
  forall (A B : Point),
  not_equal A B -> not_equal B A.
Proof.
prep.
first [ solve [ unshelve (neq); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ncoll_perm_1_proof :
  forall (A B C : Point),
  not_collinear A B C -> not_collinear B A C.
Proof.
prep.
first [ solve [ unshelve (intro; match goal with Hn : ~ Definitions.collinear _ _ _ |- _ => apply Hn; Col end); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ncoll_perm_2_proof :
  forall (A B C : Point),
  not_collinear A B C -> not_collinear A C B.
Proof.
prep.
first [ solve [ unshelve (intro; match goal with Hn : ~ Definitions.collinear _ _ _ |- _ => apply Hn; Col end); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ncoll4_perm_1_proof :
  forall (A B C D : Point),
  not_collinear4 A B C D -> not_collinear4 B A C D.
Proof.
prep.
first [ solve [ unshelve (apply nac_sym0; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ncoll4_perm_2_proof :
  forall (A B C D : Point),
  not_collinear4 A B C D -> not_collinear4 B C D A.
Proof.
prep.
first [ solve [ unshelve (apply nac_sym1; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma npara_perm_1_proof :
  forall (A B C D : Point),
  not_parallel A B C D -> not_parallel B A C D.
Proof.
prep.
first [ solve [ unshelve (intro; match goal with Hn : ~ Definitions.parallel _ _ _ _ |- _ => apply Hn; Par end); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma npara_perm_2_proof :
  forall (A B C D : Point),
  not_parallel A B C D -> not_parallel C D A B.
Proof.
prep.
first [ solve [ unshelve (intro; match goal with Hn : ~ Definitions.parallel _ _ _ _ |- _ => apply Hn; Par end); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma nperp_perm_proof :
  forall (A B C D : Point),
  not_perpendicular A B C D -> not_perpendicular C D A B.
Proof.
prep.
first [ solve [ unshelve (intro; match goal with Hn : ~ Definitions.perpendicular _ _ _ _ |- _ => apply Hn; Perp end); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sbet_perm_1_proof :
  forall (A B C D E F : Point),
  sameBetweenness A B C D E F -> sameBetweenness C B A D E F.
Proof.
prep.
first [ solve [ unshelve (split; intro; first [apply betS_sym; tauto | match goal with Hi : _ <-> _ |- _ => apply Hi; apply betS_sym; assumption end]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sbet_perm_2_proof :
  forall (A B C D E F : Point),
  sameBetweenness A B C D E F -> sameBetweenness A B C F E D.
Proof.
prep.
first [ solve [ unshelve (split; intro; first [apply betS_sym; tauto | match goal with Hi : _ <-> _ |- _ => apply Hi; apply betS_sym; assumption end]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma nos_perm_2_proof :
  forall (X Y Z U : Point),
  not_opposite_sides X Y Z U -> not_opposite_sides Y X U Z.
Proof.
prep.
first [ solve [ unshelve (intro; match goal with Hn : ~ gc_oppositeSides _ _ _ _ |- _ => apply Hn end;
apply invert_two_sides, l9_2; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgt_perm_2_proof :
  forall (X Y Z U V W : Point),
  congruentTriangles X Y Z U V W -> congruentTriangles U V W X Y Z.
Proof.
prep.
first [ solve [ unshelve (apply cong_3_sym; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma foot_perm_proof :
  forall (X Y U Z : Point),
  foot X Y U Z -> foot X Y Z U.
Proof.
prep.
first [ solve [ unshelve (unfold footT in *; match goal with H : _ /\ _ |- _ => destruct H as [H1 [H2 H3]] end;
split; [auto|split; [Col|destruct H3; [left; assumption|right; Perp]]]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_of_circ_1_proof :
  forall (O A B C : Point),
  circumcenter O A B C -> not_collinear A B C -> not_equal O A.
Proof.
prep.
first [ solve [ unshelve (intro Heq; subst;
match goal with H : circumcenter.circumcenter _ _ _ _ |- _ => destruct H as [HC1 [HC2 HC3]] end;
treat_equalities; match goal with Hn : ~ Definitions.collinear _ _ _ |- _ => apply Hn; Col end); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_of_circ_2_proof :
  forall (O A B C : Point),
  circumcenter O A B C -> not_collinear A B C -> not_equal O B.
Proof.
prep.
first [ solve [ unshelve (intro Heq; subst;
match goal with H : circumcenter.circumcenter _ _ _ _ |- _ => destruct H as [HC1 [HC2 HC3]] end;
treat_equalities; match goal with Hn : ~ Definitions.collinear _ _ _ |- _ => apply Hn; Col end); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_of_circ_3_proof :
  forall (O A B C : Point),
  circumcenter O A B C -> not_collinear A B C -> not_equal O C.
Proof.
prep.
first [ solve [ unshelve (intro Heq; subst;
match goal with H : circumcenter.circumcenter _ _ _ _ |- _ => destruct H as [HC1 [HC2 HC3]] end;
treat_equalities; match goal with Hn : ~ Definitions.collinear _ _ _ |- _ => apply Hn; Col end); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_of_ncoll_1_proof :
  forall (A B C : Point),
  not_collinear A B C -> not_equal A B.
Proof.
prep.
first [ solve [ unshelve (neq); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_of_ncoll_2_proof :
  forall (A B C : Point),
  not_collinear A B C -> not_equal A C.
Proof.
prep.
first [ solve [ unshelve (neq); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_of_ncoll_3_proof :
  forall (A B C : Point),
  not_collinear A B C -> not_equal B C.
Proof.
prep.
first [ solve [ unshelve (neq); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ncoll_of_perp_proof :
  forall (A B C : Point),
  perpendicular A B B C -> not_equal A B -> not_equal B C -> not_collinear A B C.
Proof.
prep.
first [ solve [ unshelve (match goal with H : Definitions.perpendicular ?A ?B ?B ?C |- _ =>
  assert (Hn : ~ Definitions.collinear B A C) by (apply perp_not_col; Perp) end;
intro; apply Hn; Col); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ncoll4_of_acd_proof :
  forall (A B C D : Point),
  not_collinear A C D -> not_collinear4 A B C D.
Proof.
prep.
first [ solve [ unshelve (unfold notAllCollinear4, notAllCollinear; cbn; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma npara_of_ncoll_proof :
  forall (A B C : Point),
  not_collinear A B C -> not_parallel A B A C.
Proof.
prep.
first [ solve [ unshelve (intro Hp; match goal with Hn : ~ Definitions.collinear _ _ _ |- _ => apply Hn end;
first [apply par_id; assumption | apply par_id_1; assumption | apply par_id_2; assumption | (assert (Hc : Definitions.collinear A B C) by (apply par_id; assumption); Col)]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_of_bet_1_proof :
  forall (X Y Z : Point),
  between X Y Z -> not_equal X Y.
Proof.
prep.
first [ solve [ unshelve (match goal with H : Definitions.between _ _ _ |- _ => destruct H as [? [? ?]] end; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_of_bet_2_proof :
  forall (X Y Z : Point),
  between X Y Z -> not_equal X Z.
Proof.
prep.
first [ solve [ unshelve (eapply betS_neq13; eassumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ncoll_of_coll_proof :
  forall (A B C D : Point),
  not_collinear A B C -> collinear A B D -> not_equal A D -> not_collinear A D C.
Proof.
prep.
first [ solve [ unshelve (intro; match goal with Hn : ~ Definitions.collinear A B C |- _ => apply Hn end; ColR); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_off_line_proof :
  forall (X A B C : Point),
  collinear X B C -> not_collinear A B C -> not_equal X A.
Proof.
prep.
first [ solve [ unshelve (intro Heq; subst; match goal with Hn : ~ Definitions.collinear _ _ _ |- _ => apply Hn; Col end); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_of_on_circle_proof :
  forall (O A X : Point),
  congruent O X O A -> not_equal O A -> not_equal O X.
Proof.
prep.
first [ solve [ unshelve (intro Heq; subst; treat_equalities; auto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_of_equidistant_proof :
  forall (R M N : Point),
  congruent R M R N -> not_equal M N -> not_equal R M.
Proof.
prep.
first [ solve [ unshelve (intro Heq; subst; treat_equalities; auto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ncoll_lines_meet_once_proof :
  forall (Z X Y B C P : Point),
  collinear Z X Y ->
  collinear Z B C ->
  collinear P X Y ->
  not_equal P Z ->
  not_collinear X B C ->
  not_equal X Y ->
  not_collinear P B C.
Proof.
prep.
first [ solve [ unshelve (intro HPc; match goal with Hn : ~ Definitions.collinear X B C |- _ => apply Hn end; assert_diffs; ColR); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_of_mid_ends_proof :
  forall (M A B : Point),
  midpoint M A B -> not_equal M A -> not_equal A B.
Proof.
prep.
first [ solve [ unshelve (intro Heq; subst B;
match goal with H : Definitions.midpoint _ _ _ |- _ => apply l7_3 in H end; contradiction); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma congruent_of_perp_bisector_proof :
  forall (A S F B J : Point),
  midpoint F A S ->
  collinear F B J ->
  perpendicular A F B J ->
  not_equal B J ->
  congruent J A J S.
Proof.
prep.
first [ solve [ unshelve (destruct (eq_dec_points J F) as [HJF|HJF];
[subst J; match goal with Hm : Definitions.midpoint F A S |- _ => destruct Hm as [_ Hc] end; Cong
|apply (per_double_cong J F A S); [apply perp_per_1; apply (perp_col2 B J); [Perp|auto|Col|Col]|assumption]]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma mid_of_equidistant_foot_proof :
  forall (J M B C S T : Point),
  foot M J B C ->
  congruent J S J T ->
  collinear S B C ->
  collinear T B C ->
  not_equal S T ->
  midpoint M S T.
Proof.
prep.
first [ solve [ unshelve (unfold footT in *;
repeat match goal with H : _ /\ _ |- _ => destruct H end;
match goal with H : _ \/ _ |- _ => destruct H as [HMJ|HP] end;
[subst M;
 assert (Hc : Definitions.collinear S J T) by ColR;
 destruct (l7_20 J S T Hc ltac:(assumption)) as [|]; [contradiction|assumption]
|destruct (midpoint_existence S T) as [M' HM'];
 assert (HcM : Definitions.collinear S M' T) by (apply midpoint_col in HM'; Col);
 assert (HnJ : ~ Definitions.collinear B C J)
   by (intro; destruct (perp_not_col2 B C M J) as [Hx|Hx]; [Perp|apply Hx; Col|apply Hx; Col]);
 destruct (cong_perp_or_mid S T M' J) as [Heq|[Hn Hpa]]; [assumption|assumption|Cong| |];
 [subst J; exfalso; apply HnJ; ColR
 |assert (Hq : Definitions.perpendicular S T J M') by (apply l8_14_2_1a in Hpa; Perp);
  assert (HMM : M = M');
  [apply (l8_18_uniqueness B C J); [assumption|Col|Perp|ColR|];
   apply perp_sym, (perp_col0 S T J M' B C); [assumption|assumption|ColR|ColR]
  |subst; assumption]]]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma mid_elim_2_proof :
  forall (M A B : Point),
  midpoint M A B -> not_equal A B -> collinear B M A.
Proof.
prep.
first [ solve [ unshelve (assert (Hc : Definitions.collinear M A B) by (apply midpoint_col; assumption); Col); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma foot_intro_proof :
  forall (X Y U Z : Point),
  collinear X U Z -> perpendicular X Y U Z -> not_equal X Y -> not_equal U Z -> foot X Y U Z.
Proof.
prep.
first [ solve [ unshelve (unfold footT; split; [assumption|split; [assumption|right; assumption]]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma foot_elim_proof :
  forall (X Y U Z : Point),
  foot X Y U Z -> not_equal X Y -> not_equal U Z -> collinear X U Z /\ perpendicular X Y U Z.
Proof.
prep.
first [ solve [ unshelve (match goal with Hf : footT _ _ _ _ |- _ => destruct Hf as [? [? [?|?]]] end;
[contradiction|split; assumption]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cyc_elim_5_proof :
  forall (X A B C : Point),
  concyclic X A B C ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_collinear A B C.
Proof.
prep.
first [ solve [ unshelve (apply concyclic_ncol with X; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cyc_elim_6_proof :
  forall (X A B C : Point),
  concyclic X A B C ->
  not_collinear A B C ->
  not_equal X A ->
  not_equal X B ->
  not_collinear X A B.
Proof.
prep.
first [ solve [ unshelve (apply concyclic_ncol2 with C; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma tri_intro_proof :
  forall (A B C : Point),
  not_collinear A B C -> triangleNdg A B C.
Proof.
prep.
first [ solve [ unshelve (assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma tri_elim_proof :
  forall (A B C : Point),
  triangleNdg A B C -> not_collinear A B C.
Proof.
prep.
first [ solve [ unshelve (assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma iso_intro_proof :
  forall (X Y Z : Point),
  congruent X Y Y Z -> not_collinear X Y Z -> isoscelesStrict X Y Z.
Proof.
prep.
first [ solve [ unshelve (assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma iso_elim_proof :
  forall (X Y Z : Point),
  isoscelesStrict X Y Z -> congruent X Y Y Z.
Proof.
prep.
first [ solve [ unshelve (assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma rt_intro_proof :
  forall (X Y Z : Point),
  perpendicular X Y Y Z -> not_equal X Y -> not_equal Y Z -> rightAngle X Y Z.
Proof.
prep.
first [ solve [ unshelve (assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma rt_elim_proof :
  forall (X Y Z : Point),
  rightAngle X Y Z -> not_equal X Y -> not_equal Y Z -> perpendicular X Y Y Z.
Proof.
prep.
first [ solve [ unshelve (assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma quad_intro_proof :
  forall (X Y Z U : Point),
  not_collinear X Y Z ->
  not_collinear Y Z U ->
  not_collinear Z U X ->
  not_collinear U X Y ->
  quadrilateral X Y Z U.
Proof.
prep.
first [ solve [ unshelve (unfold quadrilateralT; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma quad_elim_1_proof :
  forall (X Y Z U : Point),
  quadrilateral X Y Z U -> not_collinear X Y Z.
Proof.
prep.
first [ solve [ unshelve (unfold quadrilateralT in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma quad_elim_2_proof :
  forall (X Y Z U : Point),
  quadrilateral X Y Z U -> not_collinear Y Z U.
Proof.
prep.
first [ solve [ unshelve (unfold quadrilateralT in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma quad_elim_3_proof :
  forall (X Y Z U : Point),
  quadrilateral X Y Z U -> not_collinear Z U X.
Proof.
prep.
first [ solve [ unshelve (unfold quadrilateralT in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma quad_elim_4_proof :
  forall (X Y Z U : Point),
  quadrilateral X Y Z U -> not_collinear U X Y.
Proof.
prep.
first [ solve [ unshelve (unfold quadrilateralT in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma pgram_intro_proof :
  forall (A B C D : Point),
  parallel A B C D -> parallel A D B C -> not_collinear A B C -> parallelogram A B C D.
Proof.
prep.
first [ solve [ unshelve (unfold parallelogramT in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma pgram_elim_1_proof :
  forall (A B C D : Point),
  parallelogram A B C D -> parallel A B C D.
Proof.
prep.
first [ solve [ unshelve (unfold parallelogramT in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma pgram_elim_2_proof :
  forall (A B C D : Point),
  parallelogram A B C D -> parallel A D B C.
Proof.
prep.
first [ solve [ unshelve (unfold parallelogramT in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma rect_intro_proof :
  forall (A B C D : Point),
  parallelogram A B C D -> perpendicular A B B C -> rectangle A B C D.
Proof.
prep.
first [ solve [ unshelve (split; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma rect_elim_1_proof :
  forall (A B C D : Point),
  rectangle A B C D -> parallelogram A B C D.
Proof.
prep.
first [ solve [ unshelve (unfold rectangleT in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma rect_elim_2_proof :
  forall (A B C D : Point),
  rectangle A B C D -> perpendicular A B B C.
Proof.
prep.
first [ solve [ unshelve (unfold rectangleT in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sq_intro_proof :
  forall (A B C D : Point),
  rectangle A B C D -> congruent A B B C -> square A B C D.
Proof.
prep.
first [ solve [ unshelve (split; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sq_elim_1_proof :
  forall (A B C D : Point),
  square A B C D -> rectangle A B C D.
Proof.
prep.
first [ solve [ unshelve (unfold squareT in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sq_elim_2_proof :
  forall (A B C D : Point),
  square A B C D -> congruent A B B C.
Proof.
prep.
first [ solve [ unshelve (unfold squareT in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma bet4_intro_proof :
  forall (X Y Z U : Point),
  between X Y Z -> between X Y U -> between X Z U -> between Y Z U -> between_4 X Y Z U.
Proof.
prep.
first [ solve [ unshelve (split; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma bet4_elim_1_proof :
  forall (X Y Z U : Point),
  between_4 X Y Z U -> between X Y Z.
Proof.
prep.
first [ solve [ unshelve (assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma bet4_elim_4_proof :
  forall (X Y Z U : Point),
  between_4 X Y Z U -> between Y Z U.
Proof.
prep.
first [ solve [ unshelve (assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sbet_intro_1_proof :
  forall (A B C D E F : Point),
  between A B C -> between D E F -> sameBetweenness A B C D E F.
Proof.
prep.
first [ solve [ unshelve (split; intro; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sbet_intro_2_proof :
  forall (A B C D E F : Point),
  collinear A B C ->
  collinear D E F ->
  not_between A B C ->
  not_between D E F ->
  not_equal A B ->
  not_equal B C ->
  not_equal D E ->
  not_equal E F ->
  sameBetweenness A B C D E F.
Proof.
prep.
first [ solve [ unshelve (split; intro; contradiction); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sbet_elim_1_proof :
  forall (A B C D E F : Point),
  sameBetweenness A B C D E F -> between A B C -> collinear D E F -> between D E F.
Proof.
prep.
first [ solve [ unshelve (tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sbet_elim_2_proof :
  forall (A B C D E F : Point),
  sameBetweenness A B C D E F -> between D E F -> collinear A B C -> between A B C.
Proof.
prep.
first [ solve [ unshelve (tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sbet_elim_3_proof :
  forall (A B C D E F : Point),
  sameBetweenness A B C D E F ->
  not_between A B C ->
  collinear A B C ->
  not_equal A B ->
  not_equal B C ->
  not_between D E F.
Proof.
prep.
first [ solve [ unshelve (tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sbet_elim_4_proof :
  forall (A B C D E F : Point),
  sameBetweenness A B C D E F ->
  not_between D E F ->
  collinear D E F ->
  not_equal D E ->
  not_equal E F ->
  not_between A B C.
Proof.
prep.
first [ solve [ unshelve (tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgt_intro_proof :
  forall (X Y Z U V W : Point),
  not_collinear X Y Z ->
  congruent X Y U V ->
  congruent Y Z V W ->
  congruent Z X W U ->
  congruentTriangles X Y Z U V W.
Proof.
prep.
first [ solve [ unshelve (unfold gc_congruentTriangles; repeat split; Cong); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgt_elim_1_proof :
  forall (U V W X Y Z : Point),
  congruentTriangles U V W X Y Z -> congruent U V X Y.
Proof.
prep.
first [ solve [ unshelve (unfold gc_congruentTriangles in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgt_elim_2_proof :
  forall (U V W X Y Z : Point),
  congruentTriangles U V W X Y Z -> congruent U W X Z.
Proof.
prep.
first [ solve [ unshelve (unfold gc_congruentTriangles in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgt_elim_3_proof :
  forall (U V W X Y Z : Point),
  congruentTriangles U V W X Y Z -> congruent V W Y Z.
Proof.
prep.
first [ solve [ unshelve (unfold gc_congruentTriangles in *; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sim_elim_3_proof :
  forall (A B C P Q R : Point),
  similarTriangles A B C P Q R -> not_collinear A B C.
Proof.
prep.
first [ solve [ unshelve (tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ADGlib_neutral_from_GeoCoq : @ADGlib_neutral.ADGlib_neutral _ ADGPE.
Proof.
exact {|
  ADGlib_neutral.coll_of_mid := coll_of_mid_proof;
  ADGlib_neutral.bet_of_mid := bet_of_mid_proof;
  ADGlib_neutral.coll_triv := coll_triv_proof;
  ADGlib_neutral.coll_trans := coll_trans_proof;
  ADGlib_neutral.para_of_bisect_diags := para_of_bisect_diags_proof;
  ADGlib_neutral.coll_of_bet := coll_of_bet_proof;
  ADGlib_neutral.coll_of_foot := coll_of_foot_proof;
  ADGlib_neutral.cgt_perm_1 := cgt_perm_1_proof;
  ADGlib_neutral.coll_perm_1 := coll_perm_1_proof;
  ADGlib_neutral.coll_perm_2 := coll_perm_2_proof;
  ADGlib_neutral.mid_perm := mid_perm_proof;
  ADGlib_neutral.circ_perm_1 := circ_perm_1_proof;
  ADGlib_neutral.circ_perm_2 := circ_perm_2_proof;
  ADGlib_neutral.diff_perm := diff_perm_proof;
  ADGlib_neutral.ncoll_perm_1 := ncoll_perm_1_proof;
  ADGlib_neutral.ncoll_perm_2 := ncoll_perm_2_proof;
  ADGlib_neutral.ncoll4_perm_1 := ncoll4_perm_1_proof;
  ADGlib_neutral.ncoll4_perm_2 := ncoll4_perm_2_proof;
  ADGlib_neutral.npara_perm_1 := npara_perm_1_proof;
  ADGlib_neutral.npara_perm_2 := npara_perm_2_proof;
  ADGlib_neutral.nperp_perm := nperp_perm_proof;
  ADGlib_neutral.sbet_perm_1 := sbet_perm_1_proof;
  ADGlib_neutral.sbet_perm_2 := sbet_perm_2_proof;
  ADGlib_neutral.nos_perm_2 := nos_perm_2_proof;
  ADGlib_neutral.cgt_perm_2 := cgt_perm_2_proof;
  ADGlib_neutral.foot_perm := foot_perm_proof;
  ADGlib_neutral.diff_of_circ_1 := diff_of_circ_1_proof;
  ADGlib_neutral.diff_of_circ_2 := diff_of_circ_2_proof;
  ADGlib_neutral.diff_of_circ_3 := diff_of_circ_3_proof;
  ADGlib_neutral.diff_of_ncoll_1 := diff_of_ncoll_1_proof;
  ADGlib_neutral.diff_of_ncoll_2 := diff_of_ncoll_2_proof;
  ADGlib_neutral.diff_of_ncoll_3 := diff_of_ncoll_3_proof;
  ADGlib_neutral.ncoll_of_perp := ncoll_of_perp_proof;
  ADGlib_neutral.ncoll4_of_acd := ncoll4_of_acd_proof;
  ADGlib_neutral.npara_of_ncoll := npara_of_ncoll_proof;
  ADGlib_neutral.diff_of_bet_1 := diff_of_bet_1_proof;
  ADGlib_neutral.diff_of_bet_2 := diff_of_bet_2_proof;
  ADGlib_neutral.ncoll_of_coll := ncoll_of_coll_proof;
  ADGlib_neutral.diff_off_line := diff_off_line_proof;
  ADGlib_neutral.diff_of_on_circle := diff_of_on_circle_proof;
  ADGlib_neutral.diff_of_equidistant := diff_of_equidistant_proof;
  ADGlib_neutral.ncoll_lines_meet_once := ncoll_lines_meet_once_proof;
  ADGlib_neutral.diff_of_mid_ends := diff_of_mid_ends_proof;
  ADGlib_neutral.congruent_of_perp_bisector := congruent_of_perp_bisector_proof;
  ADGlib_neutral.mid_of_equidistant_foot := mid_of_equidistant_foot_proof;
  ADGlib_neutral.mid_elim_2 := mid_elim_2_proof;
  ADGlib_neutral.foot_intro := foot_intro_proof;
  ADGlib_neutral.foot_elim := foot_elim_proof;
  ADGlib_neutral.cyc_elim_5 := cyc_elim_5_proof;
  ADGlib_neutral.cyc_elim_6 := cyc_elim_6_proof;
  ADGlib_neutral.tri_intro := tri_intro_proof;
  ADGlib_neutral.tri_elim := tri_elim_proof;
  ADGlib_neutral.iso_intro := iso_intro_proof;
  ADGlib_neutral.iso_elim := iso_elim_proof;
  ADGlib_neutral.rt_intro := rt_intro_proof;
  ADGlib_neutral.rt_elim := rt_elim_proof;
  ADGlib_neutral.quad_intro := quad_intro_proof;
  ADGlib_neutral.quad_elim_1 := quad_elim_1_proof;
  ADGlib_neutral.quad_elim_2 := quad_elim_2_proof;
  ADGlib_neutral.quad_elim_3 := quad_elim_3_proof;
  ADGlib_neutral.quad_elim_4 := quad_elim_4_proof;
  ADGlib_neutral.pgram_intro := pgram_intro_proof;
  ADGlib_neutral.pgram_elim_1 := pgram_elim_1_proof;
  ADGlib_neutral.pgram_elim_2 := pgram_elim_2_proof;
  ADGlib_neutral.rect_intro := rect_intro_proof;
  ADGlib_neutral.rect_elim_1 := rect_elim_1_proof;
  ADGlib_neutral.rect_elim_2 := rect_elim_2_proof;
  ADGlib_neutral.sq_intro := sq_intro_proof;
  ADGlib_neutral.sq_elim_1 := sq_elim_1_proof;
  ADGlib_neutral.sq_elim_2 := sq_elim_2_proof;
  ADGlib_neutral.bet4_intro := bet4_intro_proof;
  ADGlib_neutral.bet4_elim_1 := bet4_elim_1_proof;
  ADGlib_neutral.bet4_elim_4 := bet4_elim_4_proof;
  ADGlib_neutral.sbet_intro_1 := sbet_intro_1_proof;
  ADGlib_neutral.sbet_intro_2 := sbet_intro_2_proof;
  ADGlib_neutral.sbet_elim_1 := sbet_elim_1_proof;
  ADGlib_neutral.sbet_elim_2 := sbet_elim_2_proof;
  ADGlib_neutral.sbet_elim_3 := sbet_elim_3_proof;
  ADGlib_neutral.sbet_elim_4 := sbet_elim_4_proof;
  ADGlib_neutral.cgt_intro := cgt_intro_proof;
  ADGlib_neutral.cgt_elim_1 := cgt_elim_1_proof;
  ADGlib_neutral.cgt_elim_2 := cgt_elim_2_proof;
  ADGlib_neutral.cgt_elim_3 := cgt_elim_3_proof;
  ADGlib_neutral.sim_elim_3 := sim_elim_3_proof
|}.
Qed.

End ADGlib_neutral_GeoCoq.

End ADGlib_neutral_proofs.

(** ** In the model of a Euclidean Tarski plane *)

Module ADGlib_neutral_plane_proofs.

Section ADGlib_neutral_plane.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

#[local] Instance ADGM : ADGlib_signature := ADGlib_model SS U1 U2 og.
#[local] Instance ADGME : ADGlib_equality := ADGlib_equality_GeoCoq SS U1 U2 og.

Lemma ADGlib_neutral_from_GeoCoq : @ADGlib_neutral.ADGlib_neutral _ ADGME.
Proof.
exact {|
  ADGlib_neutral.coll_of_mid := ADGlib.ADGlib_plane_core_GeoCoq.coll_of_mid SS U1 U2 og;
  ADGlib_neutral.bet_of_mid := ADGlib.ADGlib_plane_core_GeoCoq.bet_of_mid SS U1 U2 og;
  ADGlib_neutral.coll_triv := ADGlib.ADGlib_plane_core_GeoCoq.coll_triv SS U1 U2 og;
  ADGlib_neutral.coll_trans := ADGlib.ADGlib_plane_core_GeoCoq.coll_trans SS U1 U2 og;
  ADGlib_neutral.para_of_bisect_diags := ADGlib.ADGlib_plane_core_GeoCoq.para_of_bisect_diags SS U1 U2 og;
  ADGlib_neutral.coll_of_bet := ADGlib.ADGlib_plane_core_GeoCoq.coll_of_bet SS U1 U2 og;
  ADGlib_neutral.coll_of_foot := ADGlib.ADGlib_plane_core_GeoCoq.coll_of_foot SS U1 U2 og;
  ADGlib_neutral.cgt_perm_1 := ADGlib.ADGlib_plane_core_GeoCoq.cgt_perm_1 SS U1 U2 og;
  ADGlib_neutral.coll_perm_1 := ADGlib.ADGlib_plane_core_GeoCoq.coll_perm_1 SS U1 U2 og;
  ADGlib_neutral.coll_perm_2 := ADGlib.ADGlib_plane_core_GeoCoq.coll_perm_2 SS U1 U2 og;
  ADGlib_neutral.mid_perm := ADGlib.ADGlib_plane_core_GeoCoq.mid_perm SS U1 U2 og;
  ADGlib_neutral.circ_perm_1 := ADGlib.ADGlib_plane_core_GeoCoq.circ_perm_1 SS U1 U2 og;
  ADGlib_neutral.circ_perm_2 := ADGlib.ADGlib_plane_core_GeoCoq.circ_perm_2 SS U1 U2 og;
  ADGlib_neutral.diff_perm := ADGlib.ADGlib_plane_core_GeoCoq.diff_perm SS U1 U2 og;
  ADGlib_neutral.ncoll_perm_1 := ADGlib.ADGlib_plane_core_GeoCoq.ncoll_perm_1 SS U1 U2 og;
  ADGlib_neutral.ncoll_perm_2 := ADGlib.ADGlib_plane_core_GeoCoq.ncoll_perm_2 SS U1 U2 og;
  ADGlib_neutral.ncoll4_perm_1 := ADGlib.ADGlib_plane_core_GeoCoq.ncoll4_perm_1 SS U1 U2 og;
  ADGlib_neutral.ncoll4_perm_2 := ADGlib.ADGlib_plane_core_GeoCoq.ncoll4_perm_2 SS U1 U2 og;
  ADGlib_neutral.npara_perm_1 := ADGlib.ADGlib_plane_core_GeoCoq.npara_perm_1 SS U1 U2 og;
  ADGlib_neutral.npara_perm_2 := ADGlib.ADGlib_plane_core_GeoCoq.npara_perm_2 SS U1 U2 og;
  ADGlib_neutral.nperp_perm := ADGlib.ADGlib_plane_core_GeoCoq.nperp_perm SS U1 U2 og;
  ADGlib_neutral.sbet_perm_1 := ADGlib.ADGlib_plane_core_GeoCoq.sbet_perm_1 SS U1 U2 og;
  ADGlib_neutral.sbet_perm_2 := ADGlib.ADGlib_plane_core_GeoCoq.sbet_perm_2 SS U1 U2 og;
  ADGlib_neutral.nos_perm_2 := ADGlib.ADGlib_plane_core_GeoCoq.nos_perm_2 SS U1 U2 og;
  ADGlib_neutral.cgt_perm_2 := ADGlib.ADGlib_plane_core_GeoCoq.cgt_perm_2 SS U1 U2 og;
  ADGlib_neutral.foot_perm := ADGlib.ADGlib_plane_core_GeoCoq.foot_perm SS U1 U2 og;
  ADGlib_neutral.diff_of_circ_1 := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_circ_1 SS U1 U2 og;
  ADGlib_neutral.diff_of_circ_2 := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_circ_2 SS U1 U2 og;
  ADGlib_neutral.diff_of_circ_3 := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_circ_3 SS U1 U2 og;
  ADGlib_neutral.diff_of_ncoll_1 := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_ncoll_1 SS U1 U2 og;
  ADGlib_neutral.diff_of_ncoll_2 := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_ncoll_2 SS U1 U2 og;
  ADGlib_neutral.diff_of_ncoll_3 := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_ncoll_3 SS U1 U2 og;
  ADGlib_neutral.ncoll_of_perp := ADGlib.ADGlib_plane_core_GeoCoq.ncoll_of_perp SS U1 U2 og;
  ADGlib_neutral.ncoll4_of_acd := ADGlib.ADGlib_plane_core_GeoCoq.ncoll4_of_acd SS U1 U2 og;
  ADGlib_neutral.npara_of_ncoll := ADGlib.ADGlib_plane_core_GeoCoq.npara_of_ncoll SS U1 U2 og;
  ADGlib_neutral.diff_of_bet_1 := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_bet_1 SS U1 U2 og;
  ADGlib_neutral.diff_of_bet_2 := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_bet_2 SS U1 U2 og;
  ADGlib_neutral.ncoll_of_coll := ADGlib.ADGlib_plane_core_GeoCoq.ncoll_of_coll SS U1 U2 og;
  ADGlib_neutral.diff_off_line := ADGlib.ADGlib_plane_core_GeoCoq.diff_off_line SS U1 U2 og;
  ADGlib_neutral.diff_of_on_circle := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_on_circle SS U1 U2 og;
  ADGlib_neutral.diff_of_equidistant := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_equidistant SS U1 U2 og;
  ADGlib_neutral.ncoll_lines_meet_once := ADGlib.ADGlib_plane_core_GeoCoq.ncoll_lines_meet_once SS U1 U2 og;
  ADGlib_neutral.diff_of_mid_ends := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_mid_ends SS U1 U2 og;
  ADGlib_neutral.congruent_of_perp_bisector := ADGlib.ADGlib_plane_core_GeoCoq.congruent_of_perp_bisector SS U1 U2 og;
  ADGlib_neutral.mid_of_equidistant_foot := ADGlib.ADGlib_plane_core_GeoCoq.mid_of_equidistant_foot SS U1 U2 og;
  ADGlib_neutral.mid_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.mid_elim_2 SS U1 U2 og;
  ADGlib_neutral.foot_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.foot_intro SS U1 U2 og;
  ADGlib_neutral.foot_elim := ADGlib.ADGlib_plane_definitions_GeoCoq.foot_elim SS U1 U2 og;
  ADGlib_neutral.cyc_elim_5 := ADGlib.ADGlib_plane_definitions_GeoCoq.cyc_elim_5 SS U1 U2 og;
  ADGlib_neutral.cyc_elim_6 := ADGlib.ADGlib_plane_definitions_GeoCoq.cyc_elim_6 SS U1 U2 og;
  ADGlib_neutral.tri_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.tri_intro SS U1 U2 og;
  ADGlib_neutral.tri_elim := ADGlib.ADGlib_plane_definitions_GeoCoq.tri_elim SS U1 U2 og;
  ADGlib_neutral.iso_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.iso_intro SS U1 U2 og;
  ADGlib_neutral.iso_elim := ADGlib.ADGlib_plane_definitions_GeoCoq.iso_elim SS U1 U2 og;
  ADGlib_neutral.rt_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.rt_intro SS U1 U2 og;
  ADGlib_neutral.rt_elim := ADGlib.ADGlib_plane_definitions_GeoCoq.rt_elim SS U1 U2 og;
  ADGlib_neutral.quad_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.quad_intro SS U1 U2 og;
  ADGlib_neutral.quad_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.quad_elim_1 SS U1 U2 og;
  ADGlib_neutral.quad_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.quad_elim_2 SS U1 U2 og;
  ADGlib_neutral.quad_elim_3 := ADGlib.ADGlib_plane_definitions_GeoCoq.quad_elim_3 SS U1 U2 og;
  ADGlib_neutral.quad_elim_4 := ADGlib.ADGlib_plane_definitions_GeoCoq.quad_elim_4 SS U1 U2 og;
  ADGlib_neutral.pgram_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.pgram_intro SS U1 U2 og;
  ADGlib_neutral.pgram_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.pgram_elim_1 SS U1 U2 og;
  ADGlib_neutral.pgram_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.pgram_elim_2 SS U1 U2 og;
  ADGlib_neutral.rect_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.rect_intro SS U1 U2 og;
  ADGlib_neutral.rect_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.rect_elim_1 SS U1 U2 og;
  ADGlib_neutral.rect_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.rect_elim_2 SS U1 U2 og;
  ADGlib_neutral.sq_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.sq_intro SS U1 U2 og;
  ADGlib_neutral.sq_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.sq_elim_1 SS U1 U2 og;
  ADGlib_neutral.sq_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.sq_elim_2 SS U1 U2 og;
  ADGlib_neutral.bet4_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.bet4_intro SS U1 U2 og;
  ADGlib_neutral.bet4_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.bet4_elim_1 SS U1 U2 og;
  ADGlib_neutral.bet4_elim_4 := ADGlib.ADGlib_plane_definitions_GeoCoq.bet4_elim_4 SS U1 U2 og;
  ADGlib_neutral.sbet_intro_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.sbet_intro_1 SS U1 U2 og;
  ADGlib_neutral.sbet_intro_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.sbet_intro_2 SS U1 U2 og;
  ADGlib_neutral.sbet_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.sbet_elim_1 SS U1 U2 og;
  ADGlib_neutral.sbet_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.sbet_elim_2 SS U1 U2 og;
  ADGlib_neutral.sbet_elim_3 := ADGlib.ADGlib_plane_definitions_GeoCoq.sbet_elim_3 SS U1 U2 og;
  ADGlib_neutral.sbet_elim_4 := ADGlib.ADGlib_plane_definitions_GeoCoq.sbet_elim_4 SS U1 U2 og;
  ADGlib_neutral.cgt_intro := ADGlib.ADGlib_plane_definitions_GeoCoq.cgt_intro SS U1 U2 og;
  ADGlib_neutral.cgt_elim_1 := ADGlib.ADGlib_plane_definitions_GeoCoq.cgt_elim_1 SS U1 U2 og;
  ADGlib_neutral.cgt_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.cgt_elim_2 SS U1 U2 og;
  ADGlib_neutral.cgt_elim_3 := ADGlib.ADGlib_plane_definitions_GeoCoq.cgt_elim_3 SS U1 U2 og;
  ADGlib_neutral.sim_elim_3 := ADGlib.ADGlib_plane_definitions_GeoCoq.sim_elim_3 SS U1 U2 og
|}.
Qed.

Lemma ADGlib_neutral_in_plane_from_GeoCoq : @ADGlib_neutral.ADGlib_neutral_in_plane _ ADGME.
Proof.
exact {|
  ADGlib_neutral.os_transfer := ADGlib.ADGlib_plane_core_GeoCoq.os_transfer SS U1 U2 og;
  ADGlib_neutral.nos_of_bet := ADGlib.ADGlib_plane_core_GeoCoq.nos_of_bet SS U1 U2 og;
  ADGlib_neutral.nbet_of_tangent := ADGlib.ADGlib_plane_core_GeoCoq.nbet_of_tangent SS U1 U2 og;
  ADGlib_neutral.perp_touch_chord := ADGlib.ADGlib_plane_core_GeoCoq.perp_touch_chord SS U1 U2 og;
  ADGlib_neutral.orthocenter_perp_2 := ADGlib.ADGlib_plane_core_GeoCoq.orthocenter_perp_2 SS U1 U2 og;
  ADGlib_neutral.cyc_perm_1 := ADGlib.ADGlib_plane_core_GeoCoq.cyc_perm_1 SS U1 U2 og;
  ADGlib_neutral.cyc_perm_2 := ADGlib.ADGlib_plane_core_GeoCoq.cyc_perm_2 SS U1 U2 og;
  ADGlib_neutral.diff_of_tangent := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_tangent SS U1 U2 og;
  ADGlib_neutral.ncoll_of_feet_circle := ADGlib.ADGlib_plane_core_GeoCoq.ncoll_of_feet_circle SS U1 U2 og;
  ADGlib_neutral.diff_of_mids := ADGlib.ADGlib_plane_core_GeoCoq.diff_of_mids SS U1 U2 og;
  ADGlib_neutral.congruent_of_mid_halves := ADGlib.ADGlib_plane_core_GeoCoq.congruent_of_mid_halves SS U1 U2 og;
  ADGlib_neutral.congruent_of_perp_center := ADGlib.ADGlib_plane_core_GeoCoq.congruent_of_perp_center SS U1 U2 og;
  ADGlib_neutral.quad_of_pgram := ADGlib.ADGlib_plane_core_GeoCoq.quad_of_pgram SS U1 U2 og;
  ADGlib_neutral.cyc_swap := ADGlib.ADGlib_plane_core_GeoCoq.cyc_swap SS U1 U2 og;
  ADGlib_neutral.cyc_trans := ADGlib.ADGlib_plane_core_GeoCoq.cyc_trans SS U1 U2 og;
  ADGlib_neutral.bet4_elim_2 := ADGlib.ADGlib_plane_definitions_GeoCoq.bet4_elim_2 SS U1 U2 og;
  ADGlib_neutral.bet4_elim_3 := ADGlib.ADGlib_plane_definitions_GeoCoq.bet4_elim_3 SS U1 U2 og
|}.
Qed.

End ADGlib_neutral_plane.

End ADGlib_neutral_plane_proofs.
