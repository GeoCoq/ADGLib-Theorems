(** * Lemmas of Tarski's geometry for the axioms of ADGlib

    Some axioms of ADGlib are versions of theorems of GeoCoq
    ([GeoCoq.Main.Annexes]) with fewer hypotheses: the orientation of two triangles follows from two equal
    directed angles, and the relative position of collinear points is given
    by betweenness.  These lemmas prove these versions. *)

Require Import ADGlib.ADGlib_tactics.

Local Open Scope FAScope.

Section ADGlib_lemmas.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRingL : ringF.
Add Field ADGlibFieldL : fieldF.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation cx := (full_angles_coordinates.cx SS U1 U2 og).
Local Notation cy := (full_angles_coordinates.cy SS U1 U2 og).

Ltac unf := unfold crossP, d2, FA, FAeqF, dotF, crossF, sqnF,
  full_angles_coordinates.vx, full_angles_coordinates.vy in *.

(** ** Orientation from two directed angles *)

(** If the directed angles at B and C of ABC are those at Q and R of PQR,
    then the two triangles have the same orientation: with
    s = (A - B) x (C - B), t = (P - Q) x (R - Q) and the dot products
    d_B, d_C, d_Q, d_R at the vertices, d_B t = s d_Q, d_C t = s d_R and
    d_B + d_C = BC^2, so BC^2 s t = s^2 QR^2 > 0. *)
Lemma eqangle2_eqo : forall A B C P Q R,
  equalLineAngles B A B C Q P Q R -> equalLineAngles C A C B R P R Q ->
  ~ collinear A B C -> P <> Q -> P <> R -> Q <> R -> eqo A B C P Q R.
Proof.
intros A B C P Q R H1 H2 HNCol HPQ HPR HQR.
apply (equalLineAngles_FA SS U1 U2 og) in H1, H2.
destruct H1 as [_ [_ [_ [_ F1]]]]; destruct H2 as [_ [_ [_ [_ F2]]]].
assert (HBC : B <> C) by (intro; subst; Col).
apply (eqo_crossP SS U1 U2 og).
assert (Hs : ~ crossP SS U1 U2 og A B C =F= 0)
  by (apply (ncol_crossP SS U1 U2 og); intro; apply HNCol; Col).
assert (E : crossP SS U1 U2 og A B C * crossP SS U1 U2 og P Q R * d2 SS U1 U2 og B C =F=
            crossP SS U1 U2 og A B C * crossP SS U1 U2 og A B C * d2 SS U1 U2 og Q R)
  by (revert F1 F2; unf; intros; nsatz).
apply (posF_cancel _ (d2 SS U1 U2 og B C)); [rewrite E|apply (d2_pos SS U1 U2 og), HBC].
apply posF_mul; [apply posF_square, Hs|apply (d2_pos SS U1 U2 og), HQR].
Qed.

Lemma eqangle2_eqo_rev : forall A B C P Q R,
  equalLineAngles B A B C Q R Q P -> equalLineAngles C A C B R Q R P ->
  ~ collinear A B C -> P <> Q -> P <> R -> Q <> R -> eqo A B C P R Q.
Proof.
intros A B C P Q R H1 H2 HNCol HPQ HPR HQR.
apply (equalLineAngles_FA SS U1 U2 og) in H1, H2.
destruct H1 as [_ [_ [_ [_ F1]]]]; destruct H2 as [_ [_ [_ [_ F2]]]].
assert (HBC : B <> C) by (intro; subst; Col).
apply (eqo_crossP SS U1 U2 og).
assert (Hs : ~ crossP SS U1 U2 og A B C =F= 0)
  by (apply (ncol_crossP SS U1 U2 og); intro; apply HNCol; Col).
assert (E : crossP SS U1 U2 og A B C * crossP SS U1 U2 og P R Q * d2 SS U1 U2 og B C =F=
            crossP SS U1 U2 og A B C * crossP SS U1 U2 og A B C * d2 SS U1 U2 og Q R)
  by (revert F1 F2; unf; intros; nsatz).
apply (posF_cancel _ (d2 SS U1 U2 og B C)); [rewrite E|apply (d2_pos SS U1 U2 og), HBC].
apply posF_mul; [apply posF_square, Hs|apply (d2_pos SS U1 U2 og), HQR].
Qed.

(** Two non-degenerate triangles have the same or the opposite orientation. *)
Lemma eqo_dichotomy : forall A B C P Q R,
  ~ collinear A B C -> ~ collinear P Q R -> eqo A B C P Q R \/ eqo A B C P R Q.
Proof.
intros A B C P Q R H1 H2.
assert (Hs : ~ crossP SS U1 U2 og A B C =F= 0)
  by (apply (ncol_crossP SS U1 U2 og); intro; apply H1; Col).
assert (Ht : ~ crossP SS U1 U2 og P Q R =F= 0)
  by (apply (ncol_crossP SS U1 U2 og); intro; apply H2; Col).
destruct (posF_trichotomy (crossP SS U1 U2 og A B C * crossP SS U1 U2 og P Q R))
  as [H|[H|H]].
- exfalso; apply (mulF_neq0 _ _ Hs Ht), H.
- left; apply (eqo_crossP SS U1 U2 og), H.
- right; apply (eqo_crossP SS U1 U2 og).
  setoid_replace (crossP SS U1 U2 og A B C * crossP SS U1 U2 og P R Q)
    with (- (crossP SS U1 U2 og A B C * crossP SS U1 U2 og P Q R)) by (unf; ring).
  exact H.
Qed.

(** ** Similar triangles *)

Lemma similar_ratios : forall A B C P Q R,
  similarTriangles A B C P Q R -> ~ collinear A B C ->
  ~ collinear P Q R /\ equalRatios B A B C Q P Q R /\ equalRatios B C A C Q R P R.
Proof.
intros A B C P Q R HS HNCol.
assert (HNCol' : ~ collinear P Q R)
  by (destruct HS as [HB _]; apply (ncol_conga_ncol A B C P Q R); assumption).
assert_diffs; split; [assumption|].
destruct (eqo_dichotomy A B C P Q R HNCol HNCol') as [HO|HO].
- assert (HSD : similarTrianglesDirect A B C P Q R) by (split; assumption).
  destruct (similar_triangles_direct_properties A B C P Q R HSD) as [_ [_ [_ [Hr1 Hr2]]]]; auto.
- assert (HSD : similarTrianglesReverse A B C P Q R) by (split; assumption).
  destruct (similar_triangles_reverse_properties A B C P Q R HSD) as [_ [_ [_ [Hr1 Hr2]]]]; auto.
Qed.

(** ** Relative position of collinear points *)

Lemma col_obtuse_between : forall A B C, collinear A B C -> A <> B -> A <> C -> B <> C ->
  (obtuse B A C <-> between B A C) /\ (acute B A C <-> ~ between B A C).
Proof.
intros A B C HCol HAB HAC HBC.
assert (Hob : between B A C -> obtuse B A C).
  {
  intros [HBet _]; apply (obtuse_dotP SS U1 U2 og); [auto|auto|].
  destruct (bet_coords SS U1 U2 og B A C HBet) as [t [H0 [H1 [Hx Hy]]]].
  assert (Ht : PosF t).
    { destruct H0 as [H0|H0]; [|exact H0]; exfalso; apply HAB.
      apply (d2_eq0 SS U1 U2 og); unf; rewrite H0 in Hx, Hy; nsatz. }
  assert (Ht' : PosF (1 - t)).
    { destruct H1 as [H1|H1]; [|exact H1]; exfalso; apply HAC.
      apply (d2_eq0 SS U1 U2 og); unf; assert (Ht1 : t =F= 1) by nsatz; rewrite Ht1 in Hx, Hy; nsatz. }
  setoid_replace (- dotP SS U1 U2 og B A C) with (t * (1 - t) * d2 SS U1 U2 og B C)
    by (unfold dotP; unf; nsatz).
  apply posF_mul; [apply posF_mul; assumption|apply (d2_pos SS U1 U2 og), HBC].
  }
assert (Hac : ~ between B A C -> acute B A C).
  {
  intro HN; apply out__acute, l6_4_2; split; [Col|].
  intro HBet; apply HN; split; [assumption|split; auto].
  }
assert (Hex : ~ (acute B A C /\ obtuse B A C)).
  {
  intros [H1 H2]; apply (acute_dotP SS U1 U2 og) in H1; [|auto|auto].
  apply (obtuse_dotP SS U1 U2 og) in H2; [|auto|auto].
  apply (posF_asym _ H1 H2).
  }
split; split; intro H; try tauto.
- destruct (bet_dec B A C) as [HB|HNB]; [split; [assumption|split; auto]|].
  exfalso; apply Hex; split; [apply Hac; intros [Hb _]; contradiction|assumption].
Qed.

Lemma lengthM_sym : forall p q, eqMN (lengthM p q) (lengthM q p).
Proof.
intros [a b] [c d]; unfold lengthM, distM; cbn [fst snd].
setoid_replace (PythF (c - a) (d - b)) with (PythF (a - c) (b - d)); [reflexivity|].
apply sqrt_unique; try apply pythF_nonneg; rewrite 2 pythF_sq; ring.
Qed.

Lemma mid_nP : forall M A B, midpoint M A B ->
  nP SS U1 U2 og A B =F= (1 + 1) * nP SS U1 U2 og M A.
Proof.
intros M A B HM; destruct (midpoint_coords SS U1 U2 og M A B HM) as [H1 H2].
apply sqrt_unique; [apply pythF_nonneg|apply nonnegF_mul; [right; apply two_pos|apply pythF_nonneg]|].
setoid_replace ((1 + 1) * nP SS U1 U2 og M A * ((1 + 1) * nP SS U1 U2 og M A))
  with ((1 + 1) * (1 + 1) * (nP SS U1 U2 og M A * nP SS U1 U2 og M A)) by ring.
rewrite 2 nP_sq; revert H1 H2; unf; unfold TwoF; intros; nsatz.
Qed.

Lemma srp_of_bet : forall A B C D E F,
  collinear A B C -> collinear D E F ->
  A <> B -> A <> C -> B <> C -> D <> E -> D <> F -> E <> F ->
  (between B A C <-> between E D F) -> sameRelativePosition A B C D E F.
Proof.
intros A B C D E F H1 H2 HAB HAC HBC HDE HDF HEF HI.
destruct (col_obtuse_between A B C H1 HAB HAC HBC) as [O1 A1].
destruct (col_obtuse_between D E F H2 HDE HDF HEF) as [O2 A2].
split; [rewrite A1, A2|rewrite O1, O2]; tauto.
Qed.

End ADGlib_lemmas.
