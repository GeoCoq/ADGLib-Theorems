(** * Lemmas for the axioms of ADGlib_GM.ax (Geometry Machine)

    Parallelograms, squares, the sides of a line, orientation and the
    midpoint theorems, proved in coordinates. *)

Require Import ADGlib.ADGlib_tactics.
Require Import ADGlib.ADGlib_lemmas.

Local Open Scope FAScope.

Section ADGlib_GM_lemmas.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRingG : ringF.
Add Field ADGlibFieldG : fieldF.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation cx := (full_angles_coordinates.cx SS U1 U2 og).
Local Notation cy := (full_angles_coordinates.cy SS U1 U2 og).
Local Notation crossP := (crossP SS U1 U2 og).
Local Notation d2 := (d2 SS U1 U2 og).

Ltac unf := unfold orientation_coordinates.crossP, full_angles_theorems.d2,
  full_angles_coordinates.fcross, full_angles_coordinates.fdot, full_angles_coordinates.sqn,
  FAeqF, dotF, crossF, sqnF, full_angles_coordinates.vx, full_angles_coordinates.vy in *.

Lemma ncol_cross : forall A B C, ~ collinear A B C -> ~ crossP A B C =F= 0.
Proof. intros A B C H; apply (ncol_crossP SS U1 U2 og); intro; apply H; Col. Qed.

Lemma col_cross : forall A B C, collinear A B C -> crossP A B C =F= 0.
Proof. intros A B C H; apply (col_crossP SS U1 U2 og), H. Qed.

Lemma cross_col : forall A B C, crossP A B C =F= 0 -> collinear A B C.
Proof. intros A B C H; apply (col_crossP SS U1 U2 og), H. Qed.

Lemma par_cross : forall A B C D, parallel A B C D ->
  fcross SS U1 U2 og A B C D =F= 0.
Proof. intros A B C D H; apply (parallel_fcross SS U1 U2 og) in H; tauto. Qed.

Lemma posF_nonneg_neg : forall x, NonnegF x -> PosF (- x) -> False.
Proof.
intros x [H|H] H'; [apply (posF_neq0 _ H'); rewrite H; ring|apply (posF_asym x H H')].
Qed.

(** Strict betweenness in coordinates. *)
Lemma betS_coords : forall A B C, between A B C ->
  exists t, PosF t /\ PosF (1 - t) /\
    t * (cx C - cx A) =F= cx B - cx A /\ t * (cy C - cy A) =F= cy B - cy A.
Proof.
intros A B C [HBet [HAB HBC]].
destruct (bet_coords SS U1 U2 og A B C HBet) as [t [H0 [H1 [Hx Hy]]]].
exists t; split; [|split; [|split; assumption]].
- destruct H0 as [H0|H0]; [|exact H0]; exfalso; apply HAB.
  apply (d2_eq0 SS U1 U2 og); unf; rewrite H0 in Hx, Hy; nsatz.
- destruct H1 as [H1|H1]; [|exact H1]; exfalso; apply HBC.
  apply (d2_eq0 SS U1 U2 og); unf; assert (Ht1 : t =F= 1) by nsatz; rewrite Ht1 in Hx, Hy; nsatz.
Qed.

(** ** Parallelograms *)

Lemma plg_coords : forall A B C D, parallelogramT A B C D ->
  cx D =F= cx A - cx B + cx C /\ cy D =F= cy A - cy B + cy C.
Proof.
intros A B C D [H1 [H2 H3]]; apply par_cross in H1; apply par_cross in H2.
assert (Hs := ncol_cross A B C H3); revert H1 H2 Hs; unf; intros H1 H2 Hs.
split; apply subF__eq0, (cancelF _ _ Hs); nsatz.
Qed.

Lemma plg_ncol : forall A B C D, parallelogramT A B C D ->
  ~ collinear B C D /\ ~ collinear C D A /\ ~ collinear D A B.
Proof.
intros A B C D HP; destruct (plg_coords A B C D HP) as [Hx Hy].
destruct HP as [_ [_ H3]]; assert (Hs := ncol_cross A B C H3).
split; [|split]; intro Hc; apply col_cross in Hc; apply Hs; revert Hc Hx Hy; unf; intros; nsatz.
Qed.

Lemma plg_sides : forall A B C D, parallelogramT A B C D ->
  oppositeSides A C B D /\ oppositeSides B D A C /\ sameSide A B C D.
Proof.
intros A B C D HP; destruct (plg_coords A B C D HP) as [Hx Hy].
destruct HP as [_ [_ H3]]; assert (Hs := ncol_cross A B C H3).
split; [|split].
- apply (os_crossP SS U1 U2 og).
  setoid_replace (- (crossP A C B * crossP A C D)) with (crossP A B C * crossP A B C)
    by (revert Hx Hy; unf; intros; nsatz).
  apply posF_square, Hs.
- apply (os_crossP SS U1 U2 og).
  setoid_replace (- (crossP B D A * crossP B D C)) with (crossP A B C * crossP A B C)
    by (revert Hx Hy; unf; intros; nsatz).
  apply posF_square, Hs.
- apply (ss_crossP SS U1 U2 og).
  setoid_replace (crossP A B C * crossP A B D) with (crossP A B C * crossP A B C)
    by (revert Hx Hy; unf; intros; nsatz).
  apply posF_square, Hs.
Qed.

Lemma square_props : forall A B C D, squareT A B C D ->
  congruent B C C D /\ congruent D A A B /\ perpendicular B C C D /\ perpendicular C D D A.
Proof.
intros A B C D [[HP HPerp] HC].
destruct (plg_coords A B C D HP) as [Hx Hy].
destruct (plg_ncol A B C D HP) as [N1 [N2 N3]].
assert (HP' := HP); destruct HP' as [_ [_ N0]].
apply (cong_d2 SS U1 U2 og) in HC.
apply (perpendicular_fdot SS U1 U2 og) in HPerp; destruct HPerp as [_ [_ HPerp]].
assert_diffs.
split; [|split; [|split]].
- apply (cong_d2 SS U1 U2 og); revert HC Hx Hy; clear; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
- apply (cong_d2 SS U1 U2 og); revert HC Hx Hy; clear; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
- apply (perpendicular_fdot SS U1 U2 og); split; [auto|split; [auto|]].
  revert HPerp Hx Hy; clear; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
- apply (perpendicular_fdot SS U1 U2 og); split; [auto|split; [auto|]].
  revert HPerp Hx Hy; clear; assert (NU := neq20); assert (NU4 := neq40); unf; intros; nsatz.
Qed.

(** Points inside three consecutive sides of a parallelogram are not
    collinear: the cross product is ((1 - x)(1 - y) + y z) s. *)
Lemma plg_three_sides : forall A B C D X Y Z, parallelogramT A B C D ->
  between A X B -> between B Y C -> between C Z D -> ~ collinear X Y Z.
Proof.
intros A B C D X Y Z HP H1 H2 H3.
destruct (plg_coords A B C D HP) as [Hx Hy].
destruct HP as [_ [_ N0]]; assert (Hs := ncol_cross A B C N0).
destruct (betS_coords A X B H1) as [x [Px [Px' [X1 X2]]]].
destruct (betS_coords B Y C H2) as [y [Py [Py' [Y1 Y2]]]].
destruct (betS_coords C Z D H3) as [z [Pz [Pz' [Z1 Z2]]]].
intro Hc; apply col_cross in Hc.
assert (Hk : PosF ((1 - x) * (1 - y) + y * z))
  by (apply posF_add; apply posF_mul; assumption).
apply (posF_neq0 _ Hk); apply (cancelF (crossP A B C)); [exact Hs|].
revert Hc Hx Hy X1 X2 Y1 Y2 Z1 Z2; unf; intros; nsatz.
Qed.

(** One pair of opposite sides equal and parallel, the other vertices on
    each side of a diagonal. *)
Lemma plg_cong_par : forall W X Y Z, congruent W X Y Z -> parallel W X Y Z ->
  oppositeSides W Y X Z -> ~ collinear W X Y -> parallelogramT W X Y Z.
Proof.
intros W X Y Z HC HPar HOS HNCol.
assert (HP := HPar); apply par_cross in HP.
apply (cong_d2 SS U1 U2 og) in HC; apply (os__crossP SS U1 U2 og) in HOS.
assert (Hs := ncol_cross W X Y HNCol).
assert (HWX : W <> X) by (intro; subst; Col).
assert (Hd := d2_neq SS U1 U2 og W X HWX).
(* Z - Y = l (X - W) with l^2 = 1 *)
set (l := ((cx Z - cx Y) * (cx X - cx W) + (cy Z - cy Y) * (cy X - cy W)) / d2 W X).
assert (Lx : cx Z - cx Y =F= l * (cx X - cx W)).
  { apply (cancel_eqF (d2 W X)); [exact Hd|].
    setoid_replace (d2 W X * (l * (cx X - cx W))) with
      (((cx Z - cx Y) * (cx X - cx W) + (cy Z - cy Y) * (cy X - cy W)) * (cx X - cx W))
      by (unfold l; field; exact Hd).
    revert HP; unf; intro; nsatz. }
assert (Ly : cy Z - cy Y =F= l * (cy X - cy W)).
  { apply (cancel_eqF (d2 W X)); [exact Hd|].
    setoid_replace (d2 W X * (l * (cy X - cy W))) with
      (((cx Z - cx Y) * (cx X - cx W) + (cy Z - cy Y) * (cy X - cy W)) * (cy X - cy W))
      by (unfold l; field; exact Hd).
    revert HP; unf; intro; nsatz. }
assert (Hl : (l - 1) * (l + 1) =F= 0).
  { apply (cancelF (d2 W X)); [exact Hd|]; revert HC Lx Ly; unf; intros; nsatz. }
apply Fmult_integral in Hl; destruct Hl as [Hl|Hl].
- exfalso; apply (posF_nonneg_neg (crossP W Y X * crossP W Y Z)); [|exact HOS].
  setoid_replace (crossP W Y X * crossP W Y Z) with (crossP W X Y * crossP W X Y)
    by (revert Lx Ly Hl; unf; intros; nsatz).
  apply nonnegF_square.
- split; [exact HPar|split; [|exact HNCol]].
  apply (parallel_fcross SS U1 U2 og); split; [|split].
  + intro; subst Z; apply HNCol.
    assert (HXY : X = Y) by (apply (d2_eq0 SS U1 U2 og); revert Lx Ly Hl; unf; intros; nsatz).
    subst; Col.
  + intro; subst Y; apply HNCol; Col.
  + revert Lx Ly Hl; unf; intros; nsatz.
Qed.

(** ** Isosceles triangles *)

Lemma isosceles_side : forall A B C E, congruent B A B C -> perpendicular A E A C ->
  A <> C -> sameSide A E B C.
Proof.
intros A B C E HC HPerp HAC.
assert (HAE : A <> E) by (apply perp_distinct in HPerp; tauto).
apply (perpendicular_fdot SS U1 U2 og) in HPerp; destruct HPerp as [_ [_ HPerp]].
apply (cong_d2 SS U1 U2 og) in HC.
apply (ss_crossP SS U1 U2 og).
apply (posF_cancel _ (1 + 1)); [|apply two_pos].
setoid_replace (crossP A E B * crossP A E C * (1 + 1)) with (d2 A E * d2 A C)
  by (revert HC HPerp; unf; intros; nsatz).
apply posF_mul; apply (d2_pos SS U1 U2 og); assumption.
Qed.

(** ** Sides of a line *)

Lemma side_trans : forall X Y Z U V, ~ collinear X Y V -> ~ oppositeSides X Y U V ->
  oppositeSides X Y Z U -> oppositeSides Y X Z V.
Proof.
intros X Y Z U V HNCol HNOS HOS.
assert (HOS' := os__crossP SS U1 U2 og X Y Z U HOS).
assert (Hr := ncol_cross X Y V HNCol).
assert (Hq : ~ crossP X Y U =F= 0)
  by (intro Hq; apply (posF_neq0 _ HOS'); rewrite Hq; ring).
assert (Hqr : PosF (crossP X Y U * crossP X Y V)).
  {
  destruct (posF_trichotomy (crossP X Y U * crossP X Y V)) as [H|[H|H]];
    [exfalso; apply (mulF_neq0 _ _ Hq Hr), H|exact H|].
  exfalso; apply HNOS, (os_crossP SS U1 U2 og), H.
  }
apply (os_crossP SS U1 U2 og).
apply (posF_cancel _ (crossP X Y U * crossP X Y U)); [|apply posF_square, Hq].
setoid_replace (- (crossP Y X Z * crossP Y X V) * (crossP X Y U * crossP X Y U))
  with (- (crossP X Y Z * crossP X Y U) * (crossP X Y U * crossP X Y V)) by (unf; ring).
apply posF_mul; assumption.
Qed.

Lemma bet_not_os : forall X Y Z U, betweenNonStrict U Z X -> U <> Z ->
  ~ collinear X Y Z -> ~ oppositeSides X Y Z U.
Proof.
intros X Y Z U HBet HUZ HNCol HOS; apply (os__crossP SS U1 U2 og) in HOS.
destruct (bet_coords SS U1 U2 og U Z X HBet) as [t [H0 [H1 [Hx Hy]]]].
apply (posF_nonneg_neg (crossP X Y Z * crossP X Y U)); [|exact HOS].
setoid_replace (crossP X Y Z * crossP X Y U) with ((1 - t) * (crossP X Y U * crossP X Y U))
  by (revert Hx Hy; unf; intros; nsatz).
apply nonnegF_mul; [exact H1|apply nonnegF_square].
Qed.

Lemma bet_same_side : forall X Y Z U, between X Y Z -> ~ collinear U X Y -> sameSide U X Y Z.
Proof.
intros X Y Z U HBet HNCol.
destruct (betS_coords X Y Z HBet) as [t [Ht [Ht' [Hx Hy]]]].
assert (Hs := ncol_cross U X Y HNCol).
apply (ss_crossP SS U1 U2 og).
assert (E : crossP U X Y =F= t * crossP U X Z) by (revert Hx Hy; unf; intros; nsatz).
assert (Hz : ~ crossP U X Z =F= 0) by (intro Hz; apply Hs; rewrite E, Hz; ring).
rewrite E; setoid_replace (t * crossP U X Z * crossP U X Z) with (t * (crossP U X Z * crossP U X Z))
  by ring.
apply posF_mul; [exact Ht|apply posF_square, Hz].
Qed.

(** ** Orientation *)

Lemma os_eqo : forall X Y P Q, oppositeSides X Y P Q -> eqo P X Y Q Y X.
Proof.
intros X Y P Q H; apply (os__crossP SS U1 U2 og) in H; apply (eqo_crossP SS U1 U2 og).
setoid_replace (crossP P X Y * crossP Q Y X) with (- (crossP X Y P * crossP X Y Q))
  by (unf; ring); exact H.
Qed.

Lemma ss_eqo : forall X Y P Q, sameSide X Y P Q -> eqo P X Y Q X Y.
Proof.
intros X Y P Q H; apply (ss__crossP SS U1 U2 og) in H; apply (eqo_crossP SS U1 U2 og).
setoid_replace (crossP P X Y * crossP Q X Y) with (crossP X Y P * crossP X Y Q)
  by (unf; ring); exact H.
Qed.

Lemma eqo_trans : forall A B C D E F G H I,
  eqo A B C D E F -> eqo D E F G H I -> eqo A B C G H I.
Proof.
intros A B C D E F G H I H1 H2; apply (eqo_crossP SS U1 U2 og) in H1, H2.
apply (eqo_crossP SS U1 U2 og).
assert (Hb : ~ crossP D E F =F= 0)
  by (intro Hb; apply (posF_neq0 _ H1); rewrite Hb; ring).
apply (posF_cancel _ (crossP D E F * crossP D E F)); [|apply posF_square, Hb].
setoid_replace (crossP A B C * crossP G H I * (crossP D E F * crossP D E F))
  with (crossP A B C * crossP D E F * (crossP D E F * crossP G H I)) by ring.
apply posF_mul; assumption.
Qed.

Lemma vertical_eqo : forall B F D C K, between B F D -> between C F K ->
  ~ collinear B F C -> eqo F B C F D K.
Proof.
intros B F D C K H1 H2 HNCol.
destruct (betS_coords B F D H1) as [t [Ht [Ht' [X1 Y1]]]].
destruct (betS_coords C F K H2) as [s [Hs [Hs' [X2 Y2]]]].
assert (Hc : ~ crossP F B C =F= 0) by (apply ncol_cross; intro; apply HNCol; Col).
apply (eqo_crossP SS U1 U2 og).
apply (posF_cancel _ (t * s)); [|apply posF_mul; assumption].
setoid_replace (crossP F B C * crossP F D K * (t * s))
  with ((1 - t) * (1 - s) * (crossP F B C * crossP F B C))
  by (revert X1 Y1 X2 Y2; unf; intros; nsatz).
apply posF_mul; [apply posF_mul; assumption|apply posF_square, Hc].
Qed.

(** ** Midpoints *)

Ltac mids := repeat match goal with
  | H : midpoint _ _ _ |- _ =>
      let H1 := fresh in let H2 := fresh in
      destruct (midpoint_coords SS U1 U2 og _ _ _ H) as [H1 H2]; clear H
  end.

Lemma midpoint_twice : forall X Y Z U V W, midpoint Y X Z -> midpoint V U W ->
  congruent X Z U W -> congruent X Y U V.
Proof.
intros X Y Z U V W H1 H2 HC; apply (cong_d2 SS U1 U2 og) in HC; apply (cong_d2 SS U1 U2 og).
mids; apply subF__eq0, (cancelF ((1 + 1) * (1 + 1))); [apply neq40|].
revert HC; unf; unfold TwoF in *; intros; nsatz.
Qed.

Lemma midpoint_par : forall X Y Z U V, midpoint U X Y -> midpoint V X Z ->
  Y <> Z -> U <> V -> parallel Y Z U V.
Proof.
intros X Y Z U V H1 H2 HYZ HUV; apply (parallel_fcross SS U1 U2 og).
split; [assumption|split; [assumption|]]; mids.
apply (cancelF (1 + 1)); [apply neq20|]; unf; unfold TwoF in *; nsatz.
Qed.

Lemma midpoint_neq : forall X Y Z U V, midpoint U X Y -> midpoint V X Z ->
  (Y <> Z <-> U <> V).
Proof.
intros X Y Z U V H1 H2; mids; split; intros Hn HE; apply Hn.
- subst V; apply (d2_eq0 SS U1 U2 og); unf; unfold TwoF in *.
  apply (cancelF ((1 + 1) * (1 + 1))); [apply neq40|nsatz].
- subst Z; apply (d2_eq0 SS U1 U2 og); unf; unfold TwoF in *.
  apply (cancelF ((1 + 1) * (1 + 1))); [apply neq40|nsatz].
Qed.

Lemma converse_midpoint : forall X Y Z U V, midpoint U X Y -> ~ collinear Z X Y ->
  parallel Y Z U V -> collinear X Z V -> midpoint V X Z.
Proof.
intros X Y Z U V H1 HNCol HPar HCol.
apply par_cross in HPar; apply col_cross in HCol.
assert (Hs := ncol_cross Z X Y HNCol).
rewrite (characterization_of_midpoint_F SS U1 U2 og X Z V).
destruct (midpoint_coords SS U1 U2 og U X Y H1) as [M1 M2].
revert HPar HCol Hs M1 M2; unfold orientation_coordinates.crossP,
  full_angles_coordinates.fcross, full_angles_coordinates.vx, full_angles_coordinates.vy, crossF;
  unfold full_angles_coordinates.cx, full_angles_coordinates.cy; unfold TwoF.
destruct (coordinates_of_point_F SS U1 U2 og X) as [[Xx Xy] HX].
destruct (coordinates_of_point_F SS U1 U2 og Y) as [[Yx Yy] HY].
destruct (coordinates_of_point_F SS U1 U2 og Z) as [[Zx Zy] HZ].
destruct (coordinates_of_point_F SS U1 U2 og U) as [[Ux Uy] HU].
destruct (coordinates_of_point_F SS U1 U2 og V) as [[Vx Vy] HV]; simpl.
intros HPar HCol Hs M1 M2.
split; apply (cancelF _ _ Hs); nsatz.
Qed.

Lemma midpoint_reflection_lemma : forall B C D F K, midpoint F B D -> parallel D K B C ->
  collinear C F K -> ~ collinear B C D -> midpoint F C K.
Proof.
intros B C D F K H1 HPar HCol HNCol.
apply par_cross in HPar; apply col_cross in HCol.
assert (Hs := ncol_cross B C D HNCol).
rewrite (characterization_of_midpoint_F SS U1 U2 og C K F).
destruct (midpoint_coords SS U1 U2 og F B D H1) as [M1 M2].
revert HPar HCol Hs M1 M2; unfold orientation_coordinates.crossP,
  full_angles_coordinates.fcross, full_angles_coordinates.vx, full_angles_coordinates.vy, crossF;
  unfold full_angles_coordinates.cx, full_angles_coordinates.cy; unfold TwoF.
destruct (coordinates_of_point_F SS U1 U2 og B) as [[Bx By] HB].
destruct (coordinates_of_point_F SS U1 U2 og C) as [[Cx Cy] HC].
destruct (coordinates_of_point_F SS U1 U2 og D) as [[Dx Dy] HD].
destruct (coordinates_of_point_F SS U1 U2 og F) as [[Fx Fy] HF].
destruct (coordinates_of_point_F SS U1 U2 og K) as [[Kx Ky] HK]; simpl.
intros HPar HCol Hs M1 M2.
split; apply (cancelF _ _ Hs); nsatz.
Qed.

Lemma eqo_ss : forall X Y P Q, eqo P X Y Q X Y -> sameSide X Y P Q.
Proof.
intros X Y P Q H; apply (eqo_crossP SS U1 U2 og) in H; apply (ss_crossP SS U1 U2 og).
setoid_replace (crossP X Y P * crossP X Y Q) with (crossP P X Y * crossP Q X Y)
  by (unf; ring); exact H.
Qed.

Lemma eqo_os : forall X Y P Q, eqo P X Y Q Y X -> oppositeSides X Y P Q.
Proof.
intros X Y P Q H; apply (eqo_crossP SS U1 U2 og) in H; apply (os_crossP SS U1 U2 og).
setoid_replace (- (crossP X Y P * crossP X Y Q)) with (crossP P X Y * crossP Q Y X)
  by (unf; ring); exact H.
Qed.

End ADGlib_GM_lemmas.
