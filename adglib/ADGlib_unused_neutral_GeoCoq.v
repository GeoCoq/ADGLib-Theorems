(** * The axioms of ADGlib_unused_neutral.ax (neutral geometry, in any dimension) hold in GeoCoq

    The class [ADGlib_unused_neutral] (the axioms on points) is proved in the model of points of
    every Tarski space without parallel postulate and upper dimension axiom ([ADGlib_point_model.v], [ADGlib_unused_neutral_proofs]).
    The class [ADGlib_unused_neutral_in_plane] (the axioms which use directions, angles,
    numbers or vectors, and those of [in_plane.txt]) and the class [ADGlib_unused_neutral]
    are proved in the model of a Euclidean Tarski plane ([ADGlib_unused_neutral_plane_proofs]),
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
Require ADGlib.ADGlib_unused_neutral.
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

Module ADGlib_unused_neutral_proofs.

Section ADGlib_unused_neutral_GeoCoq.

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

Lemma bet_trans_1_proof :
  forall (X Y Z U : Point),
  between X Y Z -> between Y Z U -> between X Y U.
Proof.
prep.
first [ solve [ unshelve (match goal with H1 : Definitions.between X Y Z, H2 : Definitions.between Y Z U |- _ =>
  assert (N1 := betS_neq13' X Y Z H1); assert (N2 := betS_neq13' Y Z U H2);
  destruct H1 as [B1 [? ?]]; destruct H2 as [B2 [? ?]] end;
split; [apply outer_transitivity_between with Z; assumption|split; assumption]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma bet_trans_2_proof :
  forall (X Y Z U : Point),
  between X Y Z -> between Y Z U -> between X Z U.
Proof.
prep.
first [ solve [ unshelve (match goal with H1 : Definitions.between X Y Z, H2 : Definitions.between Y Z U |- _ =>
  assert (N1 := betS_neq13' X Y Z H1); assert (N2 := betS_neq13' Y Z U H2);
  destruct H1 as [B1 [? ?]]; destruct H2 as [B2 [? ?]] end;
split; [apply outer_transitivity_between2 with Y; assumption|split; assumption]); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma bets_of_mid_proof :
  forall (X Y Z : Point),
  midpoint Y X Z -> betweenNonStrict X Y Z.
Proof.
prep.
first [ solve [ unshelve (match goal with H : Definitions.midpoint _ _ _ |- _ => destruct H; assumption end); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma os_along_line_proof :
  forall (X Y Z U V : Point),
  oppositeSides X Y Z U -> collinear X Y V -> not_equal X V -> oppositeSides X V Z U.
Proof.
prep.
first [ solve [ unshelve (eapply col_two_sides; eassumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma bets_of_bet_proof :
  forall (X Y Z : Point),
  between X Y Z -> betweenNonStrict X Y Z.
Proof.
prep.
first [ solve [ unshelve (match goal with H : Definitions.between _ _ _ |- _ => destruct H as [? [? ?]] end; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma nbet_of_bet_1_proof :
  forall (X A B : Point),
  between X A B -> not_between A X B.
Proof.
prep.
first [ solve [ unshelve (intros [Hb [Hq1 Hq2]];
match goal with Hc : Definitions.between X A B |- _ => destruct Hc as [Hc [Hq3 Hq4]] end;
apply Hq3; apply (between_equality X A B); assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma nbet_of_bet_2_proof :
  forall (X A B : Point),
  between A B X -> not_between A X B.
Proof.
prep.
first [ solve [ unshelve (intros [Hb [Hq1 Hq2]];
match goal with Hc : Definitions.between A B X |- _ => destruct Hc as [Hc [Hq3 Hq4]] end;
apply Hq4; apply (between_equality_2 A B X); assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sbet_of_nbet_proof :
  forall (A B C D E F : Point),
  not_between A B C ->
  not_between D E F ->
  collinear A B C ->
  collinear D E F ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal D E ->
  not_equal D F ->
  not_equal E F ->
  sameBetweenness A B C D E F.
Proof.
prep.
first [ solve [ unshelve (tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma coll_of_bets_proof :
  forall (X Y Z : Point),
  betweenNonStrict X Y Z -> collinear X Y Z.
Proof.
prep.
first [ solve [ unshelve (apply bet_col; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma inter_unique_proof :
  forall (X Y A B C D : Point),
  collinear X A B ->
  collinear X C D ->
  collinear Y A B ->
  collinear Y C D ->
  not_collinear A B C ->
  not_equal C D ->
  X =P= Y.
Proof.
prep.
first [ solve [ unshelve (apply (l6_21 A B C D X Y); Col); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma cgt_trans_proof :
  forall (U V W X Y Z R S T : Point),
  congruentTriangles X Y Z U V W ->
  congruentTriangles U V W R S T ->
  congruentTriangles X Y Z R S T.
Proof.
prep.
first [ solve [ unshelve (eapply cong3_transitivity; eassumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma bet_perm_proof :
  forall (X Y Z : Point),
  between X Y Z -> between Z Y X.
Proof.
prep.
first [ solve [ unshelve (apply betS_sym'; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma bets_perm_proof :
  forall (X Y Z : Point),
  betweenNonStrict X Y Z -> betweenNonStrict Z Y X.
Proof.
prep.
first [ solve [ unshelve (apply between_symmetry; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma nos_perm_1_proof :
  forall (X Y Z U : Point),
  not_opposite_sides X Y Z U -> not_opposite_sides X Y U Z.
Proof.
prep.
first [ solve [ unshelve (intro; match goal with Hn : ~ gc_oppositeSides _ _ _ _ |- _ => apply Hn end;
apply l9_2; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma os_perm_1_proof :
  forall (X Y Z U : Point),
  oppositeSides X Z Y U -> oppositeSides Z X Y U.
Proof.
prep.
first [ solve [ unshelve (apply invert_two_sides; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma os_perm_2_proof :
  forall (X Y Z U : Point),
  oppositeSides X Z Y U -> oppositeSides X Z U Y.
Proof.
prep.
first [ solve [ unshelve (apply l9_2; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma nbet_perm_proof :
  forall (X Y Z : Point),
  not_between X Y Z -> not_between Z Y X.
Proof.
prep.
first [ solve [ unshelve (intro; match goal with Hn : ~ Definitions.between _ _ _ |- _ => apply Hn end;
apply betS_sym''; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sat_perm_1_proof :
  forall (A B C D E F : Point),
  sameAngleType A B C D E F -> sameAngleType A C B D E F.
Proof.
prep.
first [ solve [ unshelve (apply sym_sameside_0; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sat_perm_2_proof :
  forall (A B C D E F : Point),
  sameAngleType A B C D E F -> sameAngleType A B C D F E.
Proof.
prep.
first [ solve [ unshelve (apply sym_sameside_1; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma diff_of_bet_3_proof :
  forall (X Y Z : Point),
  between X Y Z -> not_equal Y Z.
Proof.
prep.
first [ solve [ unshelve (match goal with H : Definitions.between _ _ _ |- _ => destruct H as [? [? ?]] end; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ncoll4_of_abc_proof :
  forall (A B C D : Point),
  not_collinear A B C -> not_collinear4 A B C D.
Proof.
prep.
first [ solve [ unshelve (unfold notAllCollinear4, notAllCollinear; cbn; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ncoll4_of_abd_proof :
  forall (A B C D : Point),
  not_collinear A B D -> not_collinear4 A B C D.
Proof.
prep.
first [ solve [ unshelve (unfold notAllCollinear4, notAllCollinear; cbn; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ncoll4_of_bcd_proof :
  forall (A B C D : Point),
  not_collinear B C D -> not_collinear4 A B C D.
Proof.
prep.
first [ solve [ unshelve (unfold notAllCollinear4, notAllCollinear; cbn; tauto); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma congruent_diff_proof :
  forall (X Y Z U V W : Point),
  betweenNonStrict X Y Z ->
  betweenNonStrict U V W ->
  congruent X Y U V ->
  congruent X Z U W ->
  congruent Y Z V W.
Proof.
prep.
first [ solve [ unshelve (assert (Hc : gc_congruent Z Y W V)
  by (apply (l4_3 Z Y X W V U); [apply between_symmetry; assumption
                                |apply between_symmetry; assumption|Cong|Cong]);
Cong); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma congruent_sum_proof :
  forall (X Y Z U V W : Point),
  betweenNonStrict X Y Z ->
  betweenNonStrict U V W ->
  congruent X Y U V ->
  congruent Y Z V W ->
  congruent X Z U W.
Proof.
prep.
first [ solve [ unshelve (eapply l2_11; eassumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma mid_of_coll_congruent_proof :
  forall (X Y Z : Point),
  not_equal Y Z -> congruent X Y X Z -> collinear X Y Z -> midpoint X Y Z.
Proof.
prep.
first [ solve [ unshelve (match goal with Hc : Definitions.collinear _ _ _ |- _ =>
  destruct (l7_20 X Y Z) as [|Hm]; [Col|Cong|contradiction|exact Hm] end); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma mid_of_bet_congruent_proof :
  forall (X Y Z : Point),
  between X Z Y -> congruent X Z Z Y -> midpoint Z X Y.
Proof.
prep.
first [ solve [ unshelve (match goal with H : Definitions.between _ _ _ |- _ => destruct H end; split; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma congruent_of_mid_proof :
  forall (X Y Z : Point),
  midpoint X Y Z -> congruent X Y X Z.
Proof.
prep.
first [ solve [ unshelve (match goal with H : Definitions.midpoint _ _ _ |- _ => destruct H end; Cong); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma mid_unique_proof :
  forall (M N A B : Point),
  midpoint M A B -> midpoint N A B -> M =P= N.
Proof.
prep.
first [ solve [ unshelve (eapply l7_17; eassumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma sq_perp_1_proof :
  forall (A B C D : Point),
  square A B C D -> perpendicular A B B C.
Proof.
prep.
first [ solve [ unshelve (match goal with H : squareT _ _ _ _ |- _ => destruct H as [[_ Hp] _] end; assumption); try exact tt; try assumption ] | point_auto ].
Unshelve. all: first [ exact tt | assumption ].
Qed.

Lemma ADGlib_unused_neutral_from_GeoCoq : @ADGlib_unused_neutral.ADGlib_unused_neutral _ ADGPE.
Proof.
exact {|
  ADGlib_unused_neutral.bet_trans_1 := bet_trans_1_proof;
  ADGlib_unused_neutral.bet_trans_2 := bet_trans_2_proof;
  ADGlib_unused_neutral.bets_of_mid := bets_of_mid_proof;
  ADGlib_unused_neutral.os_along_line := os_along_line_proof;
  ADGlib_unused_neutral.bets_of_bet := bets_of_bet_proof;
  ADGlib_unused_neutral.nbet_of_bet_1 := nbet_of_bet_1_proof;
  ADGlib_unused_neutral.nbet_of_bet_2 := nbet_of_bet_2_proof;
  ADGlib_unused_neutral.sbet_of_nbet := sbet_of_nbet_proof;
  ADGlib_unused_neutral.coll_of_bets := coll_of_bets_proof;
  ADGlib_unused_neutral.inter_unique := inter_unique_proof;
  ADGlib_unused_neutral.cgt_trans := cgt_trans_proof;
  ADGlib_unused_neutral.bet_perm := bet_perm_proof;
  ADGlib_unused_neutral.bets_perm := bets_perm_proof;
  ADGlib_unused_neutral.nos_perm_1 := nos_perm_1_proof;
  ADGlib_unused_neutral.os_perm_1 := os_perm_1_proof;
  ADGlib_unused_neutral.os_perm_2 := os_perm_2_proof;
  ADGlib_unused_neutral.nbet_perm := nbet_perm_proof;
  ADGlib_unused_neutral.sat_perm_1 := sat_perm_1_proof;
  ADGlib_unused_neutral.sat_perm_2 := sat_perm_2_proof;
  ADGlib_unused_neutral.diff_of_bet_3 := diff_of_bet_3_proof;
  ADGlib_unused_neutral.ncoll4_of_abc := ncoll4_of_abc_proof;
  ADGlib_unused_neutral.ncoll4_of_abd := ncoll4_of_abd_proof;
  ADGlib_unused_neutral.ncoll4_of_bcd := ncoll4_of_bcd_proof;
  ADGlib_unused_neutral.congruent_diff := congruent_diff_proof;
  ADGlib_unused_neutral.congruent_sum := congruent_sum_proof;
  ADGlib_unused_neutral.mid_of_coll_congruent := mid_of_coll_congruent_proof;
  ADGlib_unused_neutral.mid_of_bet_congruent := mid_of_bet_congruent_proof;
  ADGlib_unused_neutral.congruent_of_mid := congruent_of_mid_proof;
  ADGlib_unused_neutral.mid_unique := mid_unique_proof;
  ADGlib_unused_neutral.sq_perp_1 := sq_perp_1_proof
|}.
Qed.

End ADGlib_unused_neutral_GeoCoq.

End ADGlib_unused_neutral_proofs.

(** ** In the model of a Euclidean Tarski plane *)

Module ADGlib_unused_neutral_plane_proofs.

Section ADGlib_unused_neutral_plane.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

#[local] Instance ADGM : ADGlib_signature := ADGlib_model SS U1 U2 og.
#[local] Instance ADGME : ADGlib_equality := ADGlib_equality_GeoCoq SS U1 U2 og.

Lemma ADGlib_unused_neutral_from_GeoCoq : @ADGlib_unused_neutral.ADGlib_unused_neutral _ ADGME.
Proof.
exact {|
  ADGlib_unused_neutral.bet_trans_1 := ADGlib.ADGlib_plane_unused_GeoCoq.bet_trans_1 SS U1 U2 og;
  ADGlib_unused_neutral.bet_trans_2 := ADGlib.ADGlib_plane_unused_GeoCoq.bet_trans_2 SS U1 U2 og;
  ADGlib_unused_neutral.bets_of_mid := ADGlib.ADGlib_plane_unused_GeoCoq.bets_of_mid SS U1 U2 og;
  ADGlib_unused_neutral.os_along_line := ADGlib.ADGlib_plane_unused_GeoCoq.os_along_line SS U1 U2 og;
  ADGlib_unused_neutral.bets_of_bet := ADGlib.ADGlib_plane_unused_GeoCoq.bets_of_bet SS U1 U2 og;
  ADGlib_unused_neutral.nbet_of_bet_1 := ADGlib.ADGlib_plane_unused_GeoCoq.nbet_of_bet_1 SS U1 U2 og;
  ADGlib_unused_neutral.nbet_of_bet_2 := ADGlib.ADGlib_plane_unused_GeoCoq.nbet_of_bet_2 SS U1 U2 og;
  ADGlib_unused_neutral.sbet_of_nbet := ADGlib.ADGlib_plane_unused_GeoCoq.sbet_of_nbet SS U1 U2 og;
  ADGlib_unused_neutral.coll_of_bets := ADGlib.ADGlib_plane_unused_GeoCoq.coll_of_bets SS U1 U2 og;
  ADGlib_unused_neutral.inter_unique := ADGlib.ADGlib_plane_unused_GeoCoq.inter_unique SS U1 U2 og;
  ADGlib_unused_neutral.cgt_trans := ADGlib.ADGlib_plane_unused_GeoCoq.cgt_trans SS U1 U2 og;
  ADGlib_unused_neutral.bet_perm := ADGlib.ADGlib_plane_unused_GeoCoq.bet_perm SS U1 U2 og;
  ADGlib_unused_neutral.bets_perm := ADGlib.ADGlib_plane_unused_GeoCoq.bets_perm SS U1 U2 og;
  ADGlib_unused_neutral.nos_perm_1 := ADGlib.ADGlib_plane_unused_GeoCoq.nos_perm_1 SS U1 U2 og;
  ADGlib_unused_neutral.os_perm_1 := ADGlib.ADGlib_plane_unused_GeoCoq.os_perm_1 SS U1 U2 og;
  ADGlib_unused_neutral.os_perm_2 := ADGlib.ADGlib_plane_unused_GeoCoq.os_perm_2 SS U1 U2 og;
  ADGlib_unused_neutral.nbet_perm := ADGlib.ADGlib_plane_unused_GeoCoq.nbet_perm SS U1 U2 og;
  ADGlib_unused_neutral.sat_perm_1 := ADGlib.ADGlib_plane_unused_GeoCoq.sat_perm_1 SS U1 U2 og;
  ADGlib_unused_neutral.sat_perm_2 := ADGlib.ADGlib_plane_unused_GeoCoq.sat_perm_2 SS U1 U2 og;
  ADGlib_unused_neutral.diff_of_bet_3 := ADGlib.ADGlib_plane_unused_GeoCoq.diff_of_bet_3 SS U1 U2 og;
  ADGlib_unused_neutral.ncoll4_of_abc := ADGlib.ADGlib_plane_unused_GeoCoq.ncoll4_of_abc SS U1 U2 og;
  ADGlib_unused_neutral.ncoll4_of_abd := ADGlib.ADGlib_plane_unused_GeoCoq.ncoll4_of_abd SS U1 U2 og;
  ADGlib_unused_neutral.ncoll4_of_bcd := ADGlib.ADGlib_plane_unused_GeoCoq.ncoll4_of_bcd SS U1 U2 og;
  ADGlib_unused_neutral.congruent_diff := ADGlib.ADGlib_plane_unused_GeoCoq.congruent_diff SS U1 U2 og;
  ADGlib_unused_neutral.congruent_sum := ADGlib.ADGlib_plane_unused_GeoCoq.congruent_sum SS U1 U2 og;
  ADGlib_unused_neutral.mid_of_coll_congruent := ADGlib.ADGlib_plane_unused_GeoCoq.mid_of_coll_congruent SS U1 U2 og;
  ADGlib_unused_neutral.mid_of_bet_congruent := ADGlib.ADGlib_plane_unused_GeoCoq.mid_of_bet_congruent SS U1 U2 og;
  ADGlib_unused_neutral.congruent_of_mid := ADGlib.ADGlib_plane_unused_GeoCoq.congruent_of_mid SS U1 U2 og;
  ADGlib_unused_neutral.mid_unique := ADGlib.ADGlib_plane_unused_GeoCoq.mid_unique SS U1 U2 og;
  ADGlib_unused_neutral.sq_perp_1 := ADGlib.ADGlib_plane_unused_GeoCoq.sq_perp_1 SS U1 U2 og
|}.
Qed.

Lemma ADGlib_unused_neutral_in_plane_from_GeoCoq : @ADGlib_unused_neutral.ADGlib_unused_neutral_in_plane _ ADGME.
Proof.
exact {|
  ADGlib_unused_neutral.nos_of_bets := ADGlib.ADGlib_plane_unused_GeoCoq.nos_of_bets SS U1 U2 og;
  ADGlib_unused_neutral.ss_of_bet := ADGlib.ADGlib_plane_unused_GeoCoq.ss_of_bet SS U1 U2 og;
  ADGlib_unused_neutral.os_of_pgram_1 := ADGlib.ADGlib_plane_unused_GeoCoq.os_of_pgram_1 SS U1 U2 og;
  ADGlib_unused_neutral.os_of_pgram_2 := ADGlib.ADGlib_plane_unused_GeoCoq.os_of_pgram_2 SS U1 U2 og;
  ADGlib_unused_neutral.ss_of_pgram := ADGlib.ADGlib_plane_unused_GeoCoq.ss_of_pgram SS U1 U2 og;
  ADGlib_unused_neutral.cgt_of_ssa_right := ADGlib.ADGlib_plane_unused_GeoCoq.cgt_of_ssa_right SS U1 U2 og;
  ADGlib_unused_neutral.cgt_of_sas_right := ADGlib.ADGlib_plane_unused_GeoCoq.cgt_of_sas_right SS U1 U2 og;
  ADGlib_unused_neutral.pgram_perm_1 := ADGlib.ADGlib_plane_unused_GeoCoq.pgram_perm_1 SS U1 U2 og;
  ADGlib_unused_neutral.pgram_perm_2 := ADGlib.ADGlib_plane_unused_GeoCoq.pgram_perm_2 SS U1 U2 og;
  ADGlib_unused_neutral.ncoll_of_pgram_sides := ADGlib.ADGlib_plane_unused_GeoCoq.ncoll_of_pgram_sides SS U1 U2 og;
  ADGlib_unused_neutral.diff_of_mid := ADGlib.ADGlib_plane_unused_GeoCoq.diff_of_mid SS U1 U2 og;
  ADGlib_unused_neutral.diff_of_para_off_line := ADGlib.ADGlib_plane_unused_GeoCoq.diff_of_para_off_line SS U1 U2 og;
  ADGlib_unused_neutral.diff_of_para_through := ADGlib.ADGlib_plane_unused_GeoCoq.diff_of_para_through SS U1 U2 og;
  ADGlib_unused_neutral.diff_of_two_lines := ADGlib.ADGlib_plane_unused_GeoCoq.diff_of_two_lines SS U1 U2 og;
  ADGlib_unused_neutral.diff_of_two_sides := ADGlib.ADGlib_plane_unused_GeoCoq.diff_of_two_sides SS U1 U2 og;
  ADGlib_unused_neutral.congruent_of_symmetric_pairs := ADGlib.ADGlib_plane_unused_GeoCoq.congruent_of_symmetric_pairs SS U1 U2 og;
  ADGlib_unused_neutral.midline_para_2 := ADGlib.ADGlib_plane_unused_GeoCoq.midline_para_2 SS U1 U2 og;
  ADGlib_unused_neutral.pgram_of_congruent_para := ADGlib.ADGlib_plane_unused_GeoCoq.pgram_of_congruent_para SS U1 U2 og;
  ADGlib_unused_neutral.midline_para_3 := ADGlib.ADGlib_plane_unused_GeoCoq.midline_para_3 SS U1 U2 og;
  ADGlib_unused_neutral.circ_transfer := ADGlib.ADGlib_plane_unused_GeoCoq.circ_transfer SS U1 U2 og;
  ADGlib_unused_neutral.circ_unique := ADGlib.ADGlib_plane_unused_GeoCoq.circ_unique SS U1 U2 og
|}.
Qed.

End ADGlib_unused_neutral_plane.

End ADGlib_unused_neutral_plane_proofs.
