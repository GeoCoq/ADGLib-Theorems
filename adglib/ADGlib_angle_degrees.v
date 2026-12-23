(** * Angles of an integer number of degrees, and the axioms they need

    [angleDegrees k A B C] (1 <= k <= 180): the angle ABC is k degrees,
    that is, with g = gcd(k, 90), some angle u is such that (90/g) u is a
    right angle and ABC is (k/g) u (the multiples are those of
    [ADGlib_degrees.v], without exceeding a straight angle).

    Which axioms are needed for the existence of an angle of k degrees:
    - k multiple of 45: none (neutral geometry, [angleDegrees_45]): the
      right angle and its bisector;
    - k multiple of 15: the parallel postulate ([angleDegrees_15]): the
      equilateral triangle ([prop_1_euclidean]) gives 30 degrees;
    - k multiple of 3: the parallel postulate ([angleDegrees_3]): the
      golden triangle ([golden_triangle], [ADGlib_golden.v]) gives 36
      degrees ([golden_angle]); 5 (36 - 30) = 30 gives 6 degrees, and its
      half is 3 degrees ([division_30]);
    - every k: the first-order Dedekind axiom (Tarski's continuity scheme,
      [angleDegrees_dedekind]), which divides a
      right angle into 90 equal parts ([right_angle_division]).  The other
      angles (1 degree, ...) cannot be constructed with ruler and compass.

    The angles of 181 to 359 degrees are oriented angles:
    [orientedDegrees k U O V P] says that the angle from the ray [O U] to
    the ray [O V] is k degrees, counted towards the side of [P]; with
    k > 180, it is the angle of 360 - k degrees on the other side
    ([orientedDegrees_45], [orientedDegrees_15], [orientedDegrees_3],
    [orientedDegrees_dedekind]). *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Axioms.continuity_axioms.
Require Import ADGlib.ADGlib_degrees.
Require Import ADGlib.ADGlib_golden.
From Stdlib Require Import Arith Lia List Bool.

Local Open Scope bool_scope.

Section Angle_degrees.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.

(** ** More on multiples *)

Lemma multA_1_inv : forall A B C D E F, multA 1 A B C D E F -> congruentAngles A B C D E F.
Proof.
intros A B C D E F H; inversion H as [|n A' B' C' D' E' F' G H' I HM HS]; [assumption|].
apply multA_pos in HM; lia.
Qed.

(** a u + b u = (a + b) u *)
Lemma multA_add : forall a b A B C X1 X2 X3 Y1 Y2 Y3 Z1 Z2 Z3,
  multA a A B C X1 X2 X3 -> multA b A B C Y1 Y2 Y3 ->
  sumAnglesProper X1 X2 X3 Y1 Y2 Y3 Z1 Z2 Z3 -> multA (a + b) A B C Z1 Z2 Z3.
Proof.
intros a b A B C X1 X2 X3 Y1 Y2 Y3 Z1 Z2 Z3 HX HY; revert X1 X2 X3 Z1 Z2 Z3 HX.
induction HY as [A B C Y1 Y2 Y3 HY|b A B C Y1 Y2 Y3 Y1' Y2' Y3' HY IH HS];
  intros X1 X2 X3 Z1 Z2 Z3 HX HZ.
- rewrite Nat.add_1_r; apply multA_S with X1 X2 X3; [assumption|].
  destruct (multA_distincts _ _ _ _ _ _ _ HX) as [_ [_ [HX12 HX32]]].
  destruct (sumAnglesProper_distincts _ _ _ _ _ _ _ _ _ HZ) as [_ [_ [_ [_ [HZ12 HZ23]]]]].
  apply conga3_sumAnglesProper__sumAnglesProper with X1 X2 X3 Y1 Y2 Y3 Z1 Z2 Z3;
    [assumption|apply conga_refl; auto|apply conga_sym, HY|apply conga_refl; auto].
- destruct (multA_distincts _ _ _ _ _ _ _ HX) as [_ [_ [HX12 HX32]]].
  assert (HSams : sumAnglesLessThanStraightAngle X1 X2 X3 Y1 Y2 Y3).
  { apply lea2_sumAnglesProper__sams with X1 X2 X3 Y1' Y2' Y3' Z1 Z2 Z3; [| |assumption].
    - apply lea_refl; auto.
    - apply sumAnglesProper__lea123789 with A B C, HS. }
  destruct (sams__ex_sumAnglesProper _ _ _ _ _ _ HSams) as [W1 [W2 [W3 HW]]].
  rewrite Nat.add_succ_r; apply multA_S with W1 W2 W3; [apply (IH X1 X2 X3); assumption|].
  apply (sumAnglesProper_assoc X1 X2 X3 Y1 Y2 Y3 A B C Z1 Z2 Z3 W1 W2 W3 Y1' Y2' Y3');
    assumption.
Qed.

(** b (a u) = (a b) u *)
Lemma multA_mult : forall a b A B C X1 X2 X3 Y1 Y2 Y3,
  multA a A B C X1 X2 X3 -> multA b X1 X2 X3 Y1 Y2 Y3 -> multA (a * b) A B C Y1 Y2 Y3.
Proof.
intros a b A B C X1 X2 X3 Y1 Y2 Y3 HX HY; revert HX.
induction HY as [X1 X2 X3 Y1 Y2 Y3 HC|b X1 X2 X3 Y1 Y2 Y3 Y1' Y2' Y3' HY IH HS]; intro HX.
- rewrite Nat.mul_1_r.
  destruct (multA_distincts _ _ _ _ _ _ _ HX) as [HAB [HCB _]].
  apply conga2_multA__multA with A B C X1 X2 X3; [assumption|apply conga_refl; auto|assumption].
- rewrite Nat.mul_succ_r; apply multA_add with Y1 Y2 Y3 X1 X2 X3; [apply IH|..]; assumption.
Qed.

(** If m u is a right angle, the multiples j u exist up to j = 2 m. *)
Lemma multA_multiples : forall m A B C R1 R2 R3,
  multA m A B C R1 R2 R3 -> rightAngle R1 R2 R3 ->
  forall j, 1 <= j <= 2 * m -> exists X1 X2 X3, multA j A B C X1 X2 X3.
Proof.
intros m A B C R1 R2 R3 HM HR j Hj.
destruct (le_lt_dec j m) as [Hjm|Hjm].
- destruct (multA_prefix _ _ _ _ _ _ _ HM j ltac:(lia)) as [X1 [X2 [X3 [HX _]]]].
  exists X1, X2, X3; assumption.
- destruct (multA_prefix _ _ _ _ _ _ _ HM (j - m) ltac:(lia)) as [Y1 [Y2 [Y3 [HY HLea]]]].
  destruct (multA_distincts _ _ _ _ _ _ _ HM) as [_ [_ [HR12 HR32]]].
  assert (HSams : sumAnglesLessThanStraightAngle R1 R2 R3 Y1 Y2 Y3).
  { apply sams_lea2__sams with R1 R2 R3 R1 R2 R3; [|apply lea_refl; auto|assumption].
    apply per2__sams; auto. }
  destruct (sams__ex_sumAnglesProper _ _ _ _ _ _ HSams) as [Z1 [Z2 [Z3 HZ]]].
  exists Z1, Z2, Z3; replace j with (m + (j - m)) by lia.
  apply multA_add with R1 R2 R3 Y1 Y2 Y3; assumption.
Qed.

(** Halving the unit doubles the number of parts. *)
Lemma multA_double : forall m A B C R1 R2 R3,
  multA m A B C R1 R2 R3 -> exists D E F, multA (2 * m) D E F R1 R2 R3.
Proof.
intros m A B C R1 R2 R3 HM.
destruct (multA_distincts _ _ _ _ _ _ _ HM) as [HAB [HCB _]].
destruct (bisector_existence A B C HAB (not_eq_sym HCB)) as [E [HIn HC]].
destruct (inangle_distincts _ _ _ _ HIn) as [_ [_ HEB]].
exists A, B, E; apply multA_mult with A B C; [|assumption].
apply multA_S with A B E; [apply multA_1, conga_refl; auto|].
apply conga3_sumAnglesProper__sumAnglesProper with A B E E B C A B C;
  [apply inangle__sumAnglesProper, HIn|apply conga_refl; auto|apply conga_sym, HC|apply conga_refl; auto].
Qed.

Lemma right_angle_exists : exists R1 R2 R3, rightAngle R1 R2 R3 /\ R1 <> R2 /\ R3 <> R2.
Proof.
destruct two_distinct_points as [X [Y HXY]].
destruct (not_col_exists X Y HXY) as [Z HZ].
destruct (ex_per_cong Y X X Z X Y (not_eq_sym HXY) HXY ltac:(Col) ltac:(intro; apply HZ; Col))
  as [P [HPer [HCong _]]].
assert (HPX : P <> X) by (intro; subst P; apply HXY, cong_identity with X; Cong).
exists P, X, Y; split; [assumption|split; auto].
Qed.

(** n (c + b) = n c + n b, including the bound on the sum. *)
Lemma multA_sum_sams : forall n C1 C2 C3 B1 B2 B3 A1 A2 A3 X1 X2 X3 Y1 Y2 Y3 W1 W2 W3,
  multA n C1 C2 C3 X1 X2 X3 -> multA n B1 B2 B3 Y1 Y2 Y3 ->
  sumAnglesProper C1 C2 C3 B1 B2 B3 A1 A2 A3 -> multA n A1 A2 A3 W1 W2 W3 ->
  sumAnglesProper X1 X2 X3 Y1 Y2 Y3 W1 W2 W3.
Proof.
intros n C1 C2 C3 B1 B2 B3 A1 A2 A3 X1 X2 X3 Y1 Y2 Y3 W1 W2 W3 HX.
revert B1 B2 B3 A1 A2 A3 Y1 Y2 Y3 W1 W2 W3.
induction HX as [C1 C2 C3 X1 X2 X3 HX|n C1 C2 C3 X1 X2 X3 X1' X2' X3' HX IH HSX];
  intros B1 B2 B3 A1 A2 A3 Y1 Y2 Y3 W1 W2 W3 HY HS HW.
- assert (HY' := multA_1_inv _ _ _ _ _ _ HY); assert (HW' := multA_1_inv _ _ _ _ _ _ HW).
  apply conga3_sumAnglesProper__sumAnglesProper with C1 C2 C3 B1 B2 B3 A1 A2 A3; assumption.
- assert (Hn := multA_pos _ _ _ _ _ _ _ HX).
  destruct (multA_S_inv _ _ _ _ _ _ _ HY Hn) as [Y1' [Y2' [Y3' [HY0 HSY]]]].
  destruct (multA_S_inv _ _ _ _ _ _ _ HW Hn) as [W1' [W2' [W3' [HW0 HSW]]]].
  assert (HXYW := IH _ _ _ _ _ _ _ _ _ _ _ _ HY0 HS HW0).
  destruct (sumAnglesProper_distincts _ _ _ _ _ _ _ _ _ HS) as [_ [_ [_ [_ [HA12 HA23]]]]].
  assert (HSams : sumAnglesLessThanStraightAngle Y1' Y2' Y3' A1 A2 A3).
  { apply lea2_sumAnglesProper__sams with W1' W2' W3' A1 A2 A3 W1 W2 W3; [| |assumption].
    - apply sumAnglesProper__lea456789 with X1 X2 X3, HXYW.
    - apply lea_refl; auto. }
  destruct (sams__ex_sumAnglesProper _ _ _ _ _ _ HSams) as [T1 [T2 [T3 HT]]].
  assert (H1 : sumAnglesProper X1 X2 X3 T1 T2 T3 W1 W2 W3)
    by (apply (sumAnglesProper_assoc X1 X2 X3 Y1' Y2' Y3' A1 A2 A3 W1 W2 W3 W1' W2' W3' T1 T2 T3);
        assumption).
  assert (H2 : sumAnglesProper C1 C2 C3 Y1 Y2 Y3 T1 T2 T3).
  { apply sumAnglesProper_comm.
    apply (sumAnglesProper_assoc Y1' Y2' Y3' B1 B2 B3 C1 C2 C3 T1 T2 T3 Y1 Y2 Y3 A1 A2 A3);
      [assumption|apply sumAnglesProper_comm, HS|assumption]. }
  apply (sumAnglesProper_assoc X1 X2 X3 C1 C2 C3 Y1 Y2 Y3 W1 W2 W3 X1' X2' X3' T1 T2 T3);
    assumption.
Qed.

(** (p + q) u = p u + q u *)
Lemma multA_split : forall p q A B C X1 X2 X3 Y1 Y2 Y3 W1 W2 W3,
  multA (p + q) A B C W1 W2 W3 -> multA p A B C X1 X2 X3 -> multA q A B C Y1 Y2 Y3 ->
  sumAnglesProper X1 X2 X3 Y1 Y2 Y3 W1 W2 W3.
Proof.
intros p q A B C X1 X2 X3 Y1 Y2 Y3 W1 W2 W3 HW HX HY; revert W1 W2 W3 HW X1 X2 X3 HX.
induction HY as [A B C Y1 Y2 Y3 HY|q A B C Y1 Y2 Y3 Y1' Y2' Y3' HY IH HSY];
  intros W1 W2 W3 HW X1 X2 X3 HX.
- rewrite Nat.add_1_r in HW.
  destruct (multA_S_inv _ _ _ _ _ _ _ HW (multA_pos _ _ _ _ _ _ _ HX)) as [V1 [V2 [V3 [HV HSV]]]].
  assert (HC := multA_unique _ _ _ _ _ _ _ _ _ _ HV HX).
  destruct (sumAnglesProper_distincts _ _ _ _ _ _ _ _ _ HSV) as [_ [_ [_ [_ [HW12 HW23]]]]].
  apply conga3_sumAnglesProper__sumAnglesProper with V1 V2 V3 A B C W1 W2 W3;
    [assumption|assumption|assumption|apply conga_refl; auto].
- rewrite Nat.add_succ_r in HW.
  destruct (multA_S_inv _ _ _ _ _ _ _ HW ltac:(apply multA_pos in HX; lia)) as [V1 [V2 [V3 [HV HSV]]]].
  assert (H := IH _ _ _ HV _ _ _ HX).
  apply (sumAnglesProper_assoc X1 X2 X3 Y1 Y2 Y3 A B C W1 W2 W3 V1 V2 V3 Y1' Y2' Y3'); assumption.
Qed.

(** If M u is an angle R and m divides M, then R is m times some angle. *)
Lemma multA_divisor : forall a m A B C R1 R2 R3, 1 <= a -> 1 <= m ->
  multA (a * m) A B C R1 R2 R3 -> exists D E F, multA m D E F R1 R2 R3.
Proof.
intros a m A B C R1 R2 R3 Ha Hm HM.
destruct (multA_prefix _ _ _ _ _ _ _ HM a ltac:(nia)) as [E1 [E2 [E3 [HE _]]]].
assert (H : forall j, 1 <= j <= m -> exists Z1 Z2 Z3,
          multA (a * j) A B C Z1 Z2 Z3 /\ multA j E1 E2 E3 Z1 Z2 Z3).
{ intro j; induction j as [|j IH]; intro Hj; [lia|].
  destruct (Nat.eq_dec j 0) as [->|Hj0].
  - exists E1, E2, E3; rewrite Nat.mul_1_r; split; [assumption|].
    apply multA_distincts in HE; apply multA_1, conga_refl; intuition.
  - destruct (IH ltac:(lia)) as [Z1 [Z2 [Z3 [HZ HZE]]]].
    destruct (multA_prefix _ _ _ _ _ _ _ HM (a * S j) ltac:(nia)) as [Z1' [Z2' [Z3' [HZ' _]]]].
    exists Z1', Z2', Z3'; split; [assumption|].
    apply multA_S with Z1 Z2 Z3; [assumption|].
    apply multA_split with (a * j) a A B C; [|assumption|assumption].
    replace (a * j + a) with (a * S j) by lia; assumption. }
destruct (H m ltac:(lia)) as [Z1 [Z2 [Z3 [HZ HZE]]]].
exists E1, E2, E3.
apply conga2_multA__multA with E1 E2 E3 Z1 Z2 Z3; [assumption| |].
- apply multA_distincts in HE; apply conga_refl; intuition.
- apply (multA_unique _ _ _ _ _ _ _ _ _ _ HZ HM).
Qed.

(** ** Angles of k degrees *)

Definition angleDegrees (k : nat) A B C : Prop :=
  1 <= k <= 180 /\
  exists D E F R1 R2 R3, rightAngle R1 R2 R3 /\
    multA (90 / Nat.gcd k 90) D E F R1 R2 R3 /\ multA (k / Nat.gcd k 90) D E F A B C.

Lemma angleDegrees_arith : forall k, 1 <= k <= 180 ->
  1 <= k / Nat.gcd k 90 <= 2 * (90 / Nat.gcd k 90).
Proof.
intros k Hk.
assert (H : forallb (fun k => (1 <=? k / Nat.gcd k 90) && (k / Nat.gcd k 90 <=? 2 * (90 / Nat.gcd k 90)))
                    (seq 1 180) = true) by (vm_compute; reflexivity).
rewrite forallb_forall in H; specialize (H k ltac:(apply in_seq; lia)).
apply andb_prop in H; destruct H as [H1 H2]; apply Nat.leb_le in H1, H2; lia.
Qed.

(** The angle of k degrees exists as soon as a right angle can be divided
    into 90 / gcd(k, 90) equal parts. *)
Lemma angleDegrees_of_division : forall k, 1 <= k <= 180 ->
  (exists D E F R1 R2 R3, rightAngle R1 R2 R3 /\ multA (90 / Nat.gcd k 90) D E F R1 R2 R3) ->
  exists A B C, angleDegrees k A B C.
Proof.
intros k Hk [D [E [F [R1 [R2 [R3 [HR HM]]]]]]].
destruct (multA_multiples _ _ _ _ _ _ _ HM HR (k / Nat.gcd k 90) (angleDegrees_arith k Hk))
  as [A [B [C HA]]].
exists A, B, C; split; [assumption|exists D, E, F, R1, R2, R3; repeat split; assumption].
Qed.

Lemma angleDegrees_conga : forall k A B C A' B' C',
  angleDegrees k A B C -> congruentAngles A B C A' B' C' -> angleDegrees k A' B' C'.
Proof.
intros k A B C A' B' C' [Hk [D [E [F [R1 [R2 [R3 [HR [HM HA]]]]]]]]] HC.
split; [assumption|exists D, E, F, R1, R2, R3; repeat split; try assumption].
destruct (multA_distincts _ _ _ _ _ _ _ HA) as [HDE [HFE _]].
apply conga2_multA__multA with D E F A B C; [assumption|apply conga_refl; auto|assumption].
Qed.

(** If m u is a right angle and 1 <= j < 2 m, j u is neither null nor flat. *)
Lemma multA_ncol : forall m j D E F R1 R2 R3 A B C, j < 2 * m ->
  rightAngle R1 R2 R3 -> multA m D E F R1 R2 R3 -> multA j D E F A B C -> ~ collinear A B C.
Proof.
intros m j D E F R1 R2 R3 A B C Hj2m HR HM HA HCol.
assert (Hj1 := multA_pos _ _ _ _ _ _ _ HA).
destruct (multA_distincts _ _ _ _ _ _ _ HM) as [HDE [HFE [HR12 HR32]]].
assert (HNCol : ~ collinear R1 R2 R3) by (apply per_not_col; auto).
(* the unit is not null *)
assert (HNOut : ~ onRay E D F).
{ intro HOut.
  assert (HM0 : multA m D E D R1 R2 R3).
  { apply conga2_multA__multA with D E F R1 R2 R3; [assumption| |apply conga_refl; auto].
    apply l11_21_b; [assumption|apply out_trivial; auto]. }
  assert (HC := multA_unique _ _ _ _ _ _ _ _ _ _
                  (multA_null m D E HDE ltac:(apply multA_pos in HM; lia)) HM0).
  assert (HO : onRay R2 R1 R3) by (apply l11_21_a with D E D; [apply out_trivial; auto|assumption]).
  apply out_col in HO; apply HNCol; Col. }
destruct (or_bet_out A B C) as [HBet|[HOut|HNC]]; [| |contradiction].
- (* j u flat *)
  destruct (le_lt_dec j m) as [Hjm'|Hjm'].
  + destruct (multA_prefix _ _ _ _ _ _ _ HM j ltac:(lia)) as [X1 [X2 [X3 [HX HLea]]]].
    assert (HC := multA_unique _ _ _ _ _ _ _ _ _ _ HA HX).
    apply HNCol, bet_col, (bet_lea__bet A B C R1 R2 R3 HBet).
    apply l11_30 with X1 X2 X3 R1 R2 R3; [assumption|apply conga_sym, HC|].
    apply conga_refl; auto.
  + (* j = m + i, 1 <= i < m: then i u is right, and (i + 1) u, at most m u, is larger *)
    destruct (multA_prefix _ _ _ _ _ _ _ HM (j - m) ltac:(lia)) as [Y1 [Y2 [Y3 [HY _]]]].
    assert (HSams : sumAnglesLessThanStraightAngle R1 R2 R3 Y1 Y2 Y3).
    { apply sams_lea2__sams with R1 R2 R3 R1 R2 R3; [apply per2__sams; auto|apply lea_refl; auto|].
      destruct (multA_prefix _ _ _ _ _ _ _ HM (j - m) ltac:(lia)) as [Y1' [Y2' [Y3' [HY' HLea']]]].
      apply l11_30 with Y1' Y2' Y3' R1 R2 R3; [assumption| |apply conga_refl; auto].
      apply (multA_unique _ _ _ _ _ _ _ _ _ _ HY' HY). }
    destruct (sams__ex_sumAnglesProper _ _ _ _ _ _ HSams) as [Z1 [Z2 [Z3 HZ]]].
    assert (HMZ : multA (m + (j - m)) D E F Z1 Z2 Z3) by (apply multA_add with R1 R2 R3 Y1 Y2 Y3; assumption).
    replace (m + (j - m)) with j in HMZ by lia.
    assert (HC := multA_unique _ _ _ _ _ _ _ _ _ _ HA HMZ).
    assert (HPerY : rightAngle Y1 Y2 Y3).
    { apply (bet_per_suma__per456 R1 R2 R3 Y1 Y2 Y3 A B C HR HBet).
      apply conga3_suma__suma with R1 R2 R3 Y1 Y2 Y3 Z1 Z2 Z3;
        [apply HZ|apply conga_refl; auto|..].
      - apply multA_distincts in HY; apply conga_refl; intuition.
      - apply conga_sym, HC. }
    destruct (multA_prefix _ _ _ _ _ _ _ HM (S (j - m)) ltac:(lia)) as [W1 [W2 [W3 [HW HLeaW]]]].
    destruct (multA_S_inv _ _ _ _ _ _ _ HW ltac:(lia)) as [V1 [V2 [V3 [HV HSV]]]].
    assert (HCV := multA_unique _ _ _ _ _ _ _ _ _ _ HY HV).
    assert (HLt : lessThanAngles V1 V2 V3 W1 W2 W3)
      by (apply sumAnglesProper_nnull__lta with D E F; assumption).
    destruct (multA_distincts _ _ _ _ _ _ _ HV) as [_ [_ [HV12 HV32]]].
    destruct (multA_distincts _ _ _ _ _ _ _ HY) as [_ [_ [HY12 HY32]]].
    assert (HPerV : rightAngle V1 V2 V3) by (apply l11_17 with Y1 Y2 Y3; assumption).
    apply (lta__nlea _ _ _ _ _ _ HLt).
    apply l11_30 with W1 W2 W3 R1 R2 R3; [assumption|apply multA_distincts in HW; apply conga_refl; intuition|].
    apply l11_16; auto.
- (* j u null *)
  apply HNOut, out_lea__out with A B C; [assumption|apply multA_lea_self with j, HA].
Qed.

(** An angle of k degrees, 1 <= k < 180, is neither null nor flat. *)
Lemma angleDegrees_ncol : forall k A B C, k < 180 -> angleDegrees k A B C -> ~ collinear A B C.
Proof.
intros k A B C Hk180 [Hk [D [E [F [R1 [R2 [R3 [HR [HM HA]]]]]]]]].
apply (multA_ncol (90 / Nat.gcd k 90) (k / Nat.gcd k 90) D E F R1 R2 R3); try assumption.
assert (H : forallb (fun k => k / Nat.gcd k 90 <? 2 * (90 / Nat.gcd k 90)) (seq 1 179) = true)
  by (vm_compute; reflexivity).
rewrite forallb_forall in H; specialize (H k ltac:(apply in_seq; lia)).
apply Nat.ltb_lt in H; exact H.
Qed.

(** An angle of k degrees can be drawn from every ray, on each side. *)
Lemma angleDegrees_place : forall k A B C, angleDegrees k A B C ->
  forall U O P, ~ collinear O U P ->
  exists V W, angleDegrees k U O V /\ angleDegrees k U O W /\
              (k < 180 -> sameSide O U P V /\ oppositeSides O U P W).
Proof.
intros k A B C HA U O P HNCol.
assert (HOU : O <> U) by (intro; subst; apply HNCol; Col).
assert (HOP : O <> P) by (intro; subst; apply HNCol; Col).
destruct (segment_construction P O P O) as [P' [HPOP' HCong]].
assert (HP'O : P' <> O) by (intro; subst P'; apply HOP, eq_sym, cong_identity with O; Cong).
assert (HTS : oppositeSides O U P P') by (apply bet__ts; auto; intro; apply HNCol; Col).
assert (HNCol' : ~ collinear U O P').
{ destruct HTS as [_ [HN _]]; intro; apply HN; Col. }
destruct (lt_dec k 180) as [Hk|Hk].
- assert (HNColA := angleDegrees_ncol k A B C Hk HA).
  destruct (l11_15 A B C U O P HNColA ltac:(intro; apply HNCol; Col)) as [V [HCV [HOSV _]]].
  destruct (l11_15 A B C U O P' HNColA HNCol') as [W [HCW [HOSW _]]].
  exists V, W; split; [apply angleDegrees_conga with A B C; assumption|].
  split; [apply angleDegrees_conga with A B C; assumption|].
  intros _; split; [apply one_side_symmetry, HOSV|].
  apply l9_2, l9_8_2 with P'; [apply l9_2, HTS|].
  apply one_side_symmetry, HOSW.
- (* 180 degrees: the flat angle *)
  destruct HA as [Hk' [D [E [F [R1 [R2 [R3 [HR [HM HA]]]]]]]]].
  assert (k = 180) by lia; subst k.
  change (180 / Nat.gcd 180 90) with 2 in HA; change (90 / Nat.gcd 180 90) with 1 in HM.
  destruct (multA_S_inv _ _ _ _ _ _ _ HA ltac:(lia)) as [X1 [X2 [X3 [HX HSX]]]].
  assert (HCR := multA_1_inv _ _ _ _ _ _ HM).
  assert (HCX := multA_1_inv _ _ _ _ _ _ HX).
  destruct (multA_distincts _ _ _ _ _ _ _ HM) as [HDE [HFE [HR12 HR32]]].
  assert (HBet : betweenNonStrict A B C).
  { apply (per2_suma__bet X1 X2 X3 D E F A B C); [| |apply HSX].
    - apply l11_17 with R1 R2 R3; [assumption|].
      apply conga_trans with D E F; [apply conga_sym|]; assumption.
    - apply l11_17 with R1 R2 R3; [assumption|apply conga_sym, HCR]. }
  destruct (segment_construction U O U O) as [V [HUOV HCV]].
  assert (HVO : V <> O) by (intro; subst V; apply HOU, eq_sym, cong_identity with O; Cong).
  destruct (sumAnglesProper_distincts _ _ _ _ _ _ _ _ _ HSX) as [_ [_ [_ [_ [HAB HBC]]]]].
  assert (HV : angleDegrees 180 U O V).
  { split; [lia|exists D, E, F, R1, R2, R3; split; [assumption|split; [exact HM|]]].
    change (180 / Nat.gcd 180 90) with 2.
    apply conga2_multA__multA with D E F A B C; [assumption|apply conga_refl; auto|].
    apply conga_line; auto. }
  exists V, V; split; [assumption|split; [assumption|intro; lia]].
Qed.

(** ** Oriented angles, from 1 to 359 degrees *)

(** The angle from the ray [O U] to the ray [O V] is k degrees, counted
    towards the side of [P]. *)
Definition orientedDegrees (k : nat) U O V P : Prop :=
  (1 <= k <= 180 /\ angleDegrees k U O V /\ (k < 180 -> sameSide O U P V)) \/
  (180 < k < 360 /\ angleDegrees (360 - k) U O V /\ oppositeSides O U P V).

Lemma orientedDegrees_of_angles : forall k, 1 <= k < 360 ->
  (exists A B C, angleDegrees (if k <=? 180 then k else 360 - k) A B C) ->
  forall U O P, ~ collinear O U P -> exists V, orientedDegrees k U O V P.
Proof.
intros k Hk [A [B [C HA]]] U O P HNCol.
destruct (Nat.leb k 180) eqn:Hk180.
- apply Nat.leb_le in Hk180.
  destruct (angleDegrees_place k A B C HA U O P HNCol) as [V [W [HV [_ HS]]]].
  exists V; left; split; [lia|split; [assumption|intro Hlt; apply (HS Hlt)]].
- apply Nat.leb_gt in Hk180.
  destruct (angleDegrees_place (360 - k) A B C HA U O P HNCol) as [V [W [_ [HW HS]]]].
  exists W; right; split; [lia|split; [assumption|apply (HS ltac:(lia))]].
Qed.

(** ** Which axioms give which angles *)

(** The numbers of parts 90 / gcd(k, 90) for the multiples of 45 and 15. *)
Lemma parts_45 : forall k, 1 <= k <= 180 -> k mod 45 = 0 ->
  90 / Nat.gcd k 90 = 1 \/ 90 / Nat.gcd k 90 = 2.
Proof.
intros k Hk H45.
assert (H : forallb (fun k => negb (k mod 45 =? 0) || (90 / Nat.gcd k 90 =? 1) ||
                              (90 / Nat.gcd k 90 =? 2)) (seq 1 180) = true)
  by (vm_compute; reflexivity).
rewrite forallb_forall in H; specialize (H k ltac:(apply in_seq; lia)).
rewrite H45 in H; simpl in H; apply orb_true_iff in H.
destruct H as [H|H]; apply Nat.eqb_eq in H; auto.
Qed.

Lemma parts_15 : forall k, 1 <= k <= 180 -> k mod 15 = 0 ->
  90 / Nat.gcd k 90 = 1 \/ 90 / Nat.gcd k 90 = 2 \/ 90 / Nat.gcd k 90 = 3 \/
  90 / Nat.gcd k 90 = 6.
Proof.
intros k Hk H15.
assert (H : forallb (fun k => negb (k mod 15 =? 0) || (90 / Nat.gcd k 90 =? 1) ||
                              (90 / Nat.gcd k 90 =? 2) || (90 / Nat.gcd k 90 =? 3) ||
                              (90 / Nat.gcd k 90 =? 6)) (seq 1 180) = true)
  by (vm_compute; reflexivity).
rewrite forallb_forall in H; specialize (H k ltac:(apply in_seq; lia)).
rewrite H15 in H; simpl in H; repeat rewrite orb_true_iff in H.
destruct H as [[[H|H]|H]|H]; apply Nat.eqb_eq in H; auto.
Qed.

Lemma parts_pos : forall k, 1 <= 90 / Nat.gcd k 90.
Proof.
intro k; destruct (Nat.eq_dec (Nat.gcd k 90) 0) as [H|H].
- apply Nat.gcd_eq_0 in H; lia.
- apply Nat.div_le_lower_bound; [assumption|].
  rewrite Nat.mul_1_r; apply Nat.divide_pos_le; [lia|apply Nat.gcd_divide_r].
Qed.

Lemma division_1 : exists D E F R1 R2 R3, rightAngle R1 R2 R3 /\ multA 1 D E F R1 R2 R3.
Proof.
destruct right_angle_exists as [R1 [R2 [R3 [HR [HR12 HR32]]]]].
exists R1, R2, R3, R1, R2, R3; split; [assumption|apply multA_1, conga_refl; auto].
Qed.

Lemma division_double : forall m,
  (exists D E F R1 R2 R3, rightAngle R1 R2 R3 /\ multA m D E F R1 R2 R3) ->
  exists D E F R1 R2 R3, rightAngle R1 R2 R3 /\ multA (2 * m) D E F R1 R2 R3.
Proof.
intros m [D [E [F [R1 [R2 [R3 [HR HM]]]]]]].
destruct (multA_double _ _ _ _ _ _ _ HM) as [D' [E' [F' HM']]].
exists D', E', F', R1, R2, R3; split; assumption.
Qed.

Lemma mod_360 : forall k, 180 < k < 360 -> k mod 15 = 0 -> (360 - k) mod 15 = 0.
Proof.
intros k Hk H.
assert (Hc : forallb (fun k => negb (k mod 15 =? 0) || ((360 - k) mod 15 =? 0)) (seq 181 179) = true)
  by (vm_compute; reflexivity).
rewrite forallb_forall in Hc; specialize (Hc k ltac:(apply in_seq; lia)).
rewrite H, Nat.eqb_refl in Hc; apply Nat.eqb_eq, Hc.
Qed.

Lemma mod_45_15 : forall k, k mod 45 = 0 -> k mod 15 = 0.
Proof.
intros k H; rewrite (Nat.div_mod_eq k 45), H, Nat.add_0_r.
replace (45 * (k / 45)) with ((k / 45 * 3) * 15) by lia.
apply Nat.Div0.mod_mul.
Qed.

Lemma mod_360_45 : forall k, 180 < k < 360 -> k mod 45 = 0 -> (360 - k) mod 45 = 0.
Proof.
intros k Hk H.
assert (Hc : forallb (fun k => negb (k mod 45 =? 0) || ((360 - k) mod 45 =? 0)) (seq 181 179) = true)
  by (vm_compute; reflexivity).
rewrite forallb_forall in Hc; specialize (Hc k ltac:(apply in_seq; lia)).
rewrite H, Nat.eqb_refl in Hc; apply Nat.eqb_eq, Hc.
Qed.

(** Multiples of 45 degrees: no continuity axiom, no parallel postulate. *)
Theorem angleDegrees_45 : forall k, 1 <= k <= 180 -> k mod 45 = 0 ->
  exists A B C, angleDegrees k A B C.
Proof.
intros k Hk H45; apply angleDegrees_of_division; [assumption|].
destruct (parts_45 k Hk H45) as [Hm|Hm]; rewrite Hm; [apply division_1|].
apply (division_double 1 division_1).
Qed.

(** Every k: the first-order Dedekind axiom. *)
Theorem angleDegrees_dedekind : first_order_dedekind ->
  forall k, 1 <= k <= 180 -> exists A B C, angleDegrees k A B C.
Proof.
intros Hded k Hk; apply angleDegrees_of_division; [assumption|].
destruct right_angle_exists as [R1 [R2 [R3 [HR [HR12 HR32]]]]].
destruct (right_angle_division Hded (90 / Nat.gcd k 90) R1 R2 R3 (parts_pos k) HR HR12 HR32)
  as [C [_ HM]].
exists R1, R2, C, R1, R2, R3; split; assumption.
Qed.

Theorem orientedDegrees_45 : forall k, 1 <= k < 360 -> k mod 45 = 0 ->
  forall U O P, ~ collinear O U P -> exists V, orientedDegrees k U O V P.
Proof.
intros k Hk H45; apply orientedDegrees_of_angles; [assumption|].
destruct (Nat.leb k 180) eqn:Hk180; [apply Nat.leb_le in Hk180; apply angleDegrees_45; [lia|assumption]|].
apply Nat.leb_gt in Hk180; apply angleDegrees_45; [lia|].
apply mod_360_45; [lia|assumption].
Qed.

Theorem orientedDegrees_dedekind : first_order_dedekind -> forall k, 1 <= k < 360 ->
  forall U O P, ~ collinear O U P -> exists V, orientedDegrees k U O V P.
Proof.
intros Hded k Hk; apply orientedDegrees_of_angles; [assumption|].
apply angleDegrees_dedekind; [assumption|].
destruct (Nat.leb k 180) eqn:Hk180; [apply Nat.leb_le in Hk180|apply Nat.leb_gt in Hk180]; lia.
Qed.

End Angle_degrees.

Section Angle_degrees_euclidean.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

(** 30 degrees: half the angle of an equilateral triangle. *)
Lemma division_3 : exists D E F R1 R2 R3, rightAngle R1 R2 R3 /\ multA 3 D E F R1 R2 R3.
Proof.
destruct two_distinct_points as [A [B HAB]].
destruct (prop_1_euclidean A B) as [C [HAC' HBC']].
assert (HAC : A <> C) by (apply cong_diff with A B; assumption).
assert (HBC : B <> C) by (apply cong_diff with A B; assumption).
assert (HCAB : congruent C A C B)
  by (apply cong_transitivity with A B; [apply cong_symmetry in HAC'; Cong|Cong]).
assert (HNCol : ~ collinear A B C).
{ intros [HBet|[HBet|HBet]].
  - apply HBC, (between_cong A C B HBet HAC').
  - apply HAC, eq_sym, (between_cong B A C HBet); Cong.
  - apply HAB, (between_cong C B A HBet HCAB). }
destruct (midpoint_existence B C) as [M HM].
assert (HBMC : betweenNonStrict B M C) by (apply midpoint_bet, HM).
assert (HMA : M <> A) by (intro; subst M; apply HNCol; Col).
assert (HMB : M <> B) by (intro; subst M; apply midpoint_cong in HM; apply HBC, cong_reverse_identity with B; assumption).
assert (HPer : rightAngle A M B) by (exists C; split; assumption).
assert (HIn : insideAngle M B A C).
{ repeat split; auto; exists M; split; [assumption|right; apply out_trivial; auto]. }
assert (HC1 : congruentAngles B A M M A C).
{ assert (HBM : congruent B M C M) by (apply midpoint_cong in HM; Cong).
  destruct (l11_51 A B M A C M) as [HC _]; auto; try Cong.
  apply conga_right_comm, HC. }
assert (HM2 : multA 2 B A M B A C).
{ apply multA_S with B A M; [apply multA_1, conga_refl; auto|].
  apply conga3_sumAnglesProper__sumAnglesProper with B A M M A C B A C;
    [apply inangle__sumAnglesProper, HIn|apply conga_refl; auto|apply conga_sym, HC1|apply conga_refl; auto]. }
(* the triangle AMB *)
destruct (ex_trisuma M A B) as [P [Q [R HT]]]; auto.
assert (HBet := trisuma__bet M A B P Q R HT).
destruct HT as [G [H [I [HS1 HS2]]]].
assert (HPerG : rightAngle G H I)
  by (apply (bet_per_suma__per123 G H I B M A P Q R); [apply l8_2, HPer|assumption|assumption]).
assert (HSP : sumAnglesProper M A B A B M G H I)
  by (split; [apply sams123231; auto|assumption]).
assert (HCB : congruentAngles A B M B A C).
{ apply conga_trans with A B C.
  - apply out2__conga; [apply out_trivial; auto|apply l6_6, bet_out; auto].
  - destruct (l11_51 A B C B A C) as [_ [HC _]]; auto; try Cong. }
exists B, A, M, G, H, I; split; [assumption|].
apply multA_S with B A C; [assumption|].
destruct (sumAnglesProper_distincts _ _ _ _ _ _ _ _ _ HSP) as [_ [_ [_ [_ [HGH HHI]]]]].
apply conga3_sumAnglesProper__sumAnglesProper with A B M M A B G H I;
  [apply sumAnglesProper_comm, HSP|assumption|apply conga_pseudo_refl; auto|apply conga_refl; auto].
Qed.

(** Multiples of 15 degrees: the parallel postulate, no continuity axiom. *)
Theorem angleDegrees_15 : forall k, 1 <= k <= 180 -> k mod 15 = 0 ->
  exists A B C, angleDegrees k A B C.
Proof.
intros k Hk H15; apply angleDegrees_of_division; [assumption|].
destruct (parts_15 k Hk H15) as [Hm|[Hm|[Hm|Hm]]]; rewrite Hm.
- apply division_1.
- apply (division_double 1 division_1).
- apply division_3.
- apply (division_double 3 division_3).
Qed.

Theorem orientedDegrees_15 : forall k, 1 <= k < 360 -> k mod 15 = 0 ->
  forall U O P, ~ collinear O U P -> exists V, orientedDegrees k U O V P.
Proof.
intros k Hk H15; apply orientedDegrees_of_angles; [assumption|].
destruct (Nat.leb k 180) eqn:Hk180; [apply Nat.leb_le in Hk180; apply angleDegrees_15; [lia|assumption]|].
apply Nat.leb_gt in Hk180; apply angleDegrees_15; [lia|].
apply mod_360; [lia|assumption].
Qed.

(** ** 36 degrees: the golden triangle *)

Lemma golden_angle : forall A B C D,
  ~ collinear A B C -> congruent A B A C -> congruent A D B D -> congruent A D B C ->
  betweenNonStrict A D C -> A <> D -> D <> C ->
  exists P Q R, betweenNonStrict P Q R /\ multA 5 D A B P Q R.
Proof.
intros A B C D HNCol HABC HADB HADC HBet HAD HDC.
destruct (not_col_distincts A B C HNCol) as [_ [HAB [HBC HAC]]].
assert (HDB : D <> B) by (intro; subst D; apply HNCol; Col).
assert (HCong1 : congruent D A D B) by Cong.
assert (HBDC : congruent B D B C) by (apply cong_transitivity with A D; Cong).
(* the triangle ABD is isosceles: DAB = ABD = x *)
assert (HC1 : congruentAngles D A B A B D)
  by (apply conga_right_comm, l11_44_1_a; auto).
destruct (ex_trisuma D A B) as [P [Q [R HT]]]; auto.
assert (HBetT := trisuma__bet D A B P Q R HT).
destruct HT as [G1 [G2 [G3 [HS1 HS2]]]].
assert (HSP1 : sumAnglesProper D A B A B D G1 G2 G3)
  by (split; [apply sams123231; auto|assumption]).
assert (HM2 : multA 2 D A B G1 G2 G3).
{ apply multA_S with D A B; [apply multA_1, conga_refl; auto|].
  destruct (sumAnglesProper_distincts _ _ _ _ _ _ _ _ _ HSP1) as [_ [_ [_ [_ [HG12 HG23]]]]].
  apply conga3_sumAnglesProper__sumAnglesProper with D A B A B D G1 G2 G3;
    [assumption|apply conga_refl; auto|apply conga_sym, HC1|apply conga_refl; auto]. }
destruct (sumAnglesProper_distincts _ _ _ _ _ _ _ _ _ HSP1) as [_ [_ [_ [_ [HG12 HG23]]]]].
(* the exterior angle BDC is 2 x *)
assert (HSP2 : sumAnglesProper G1 G2 G3 A D B A D C).
{ assert (HS2' : sumAngles G1 G2 G3 A D B A D C).
  { apply conga3_suma__suma with G1 G2 G3 B D A P Q R; [assumption|apply conga_refl; auto|
      apply conga_pseudo_refl; auto|].
    destruct (suma_distincts _ _ _ _ _ _ _ _ _ HS2) as [_ [_ [_ [_ [HPQ HQR]]]]].
    apply conga_line; auto. }
  split; [apply bet_suma__sams with A D C; assumption|assumption]. }
assert (HSP3 : sumAnglesProper B D C A D B A D C).
{ assert (HS3 : sumAngles B D C A D B A D C) by (apply suma_sym, bet__suma; auto).
  split; [apply bet_suma__sams with A D C; assumption|assumption]. }
assert (HG : congruentAngles G1 G2 G3 B D C)
  by (apply (sumAnglesProper2__conga123 _ _ _ _ _ _ _ _ _ _ _ _ HSP2 HSP3)).
(* the angles at B and C of ABC are 2 x *)
assert (HC2 : congruentAngles B D C B C D) by (apply l11_44_1_a; auto).
assert (HC3 : congruentAngles B C A B C D).
{ apply out2__conga; [apply out_trivial; auto|apply bet_out; [auto|apply between_symmetry, HBet]]. }
assert (HC4 : congruentAngles A B C A C B) by (apply l11_44_1_a; auto).
assert (HABC2 : congruentAngles A B C G1 G2 G3).
{ apply conga_trans with A C B; [assumption|].
  apply conga_trans with B C A; [apply conga_pseudo_refl; auto|].
  apply conga_trans with B C D; [assumption|].
  apply conga_trans with B D C; [apply conga_sym, HC2|apply conga_sym, HG]. }
assert (HBCA2 : congruentAngles B C A G1 G2 G3).
{ apply conga_trans with B C D; [assumption|].
  apply conga_trans with B D C; [apply conga_sym, HC2|apply conga_sym, HG]. }
(* the triangle ABC: 2 x + 2 x + x is flat *)
destruct (ex_trisuma A B C) as [P' [Q' [R' HT']]]; auto.
assert (HBetT' := trisuma__bet A B C P' Q' R' HT').
destruct HT' as [K1 [K2 [K3 [HS1' HS2']]]].
assert (HSPK : sumAnglesProper A B C B C A K1 K2 K3)
  by (split; [apply sams123231; auto|assumption]).
destruct (sumAnglesProper_distincts _ _ _ _ _ _ _ _ _ HSPK) as [_ [_ [_ [_ [HK12 HK23]]]]].
assert (HM4 : multA 4 D A B K1 K2 K3).
{ apply (multA_add 2 2) with G1 G2 G3 G1 G2 G3; [assumption|assumption|].
  apply conga3_sumAnglesProper__sumAnglesProper with A B C B C A K1 K2 K3;
    [assumption|assumption|assumption|apply conga_refl; auto]. }
assert (HCAB : congruentAngles C A B D A B).
{ apply out2__conga; [apply bet_out; auto|apply out_trivial; auto]. }
exists P', Q', R'; split; [assumption|].
apply multA_S with K1 K2 K3; [assumption|].
apply conga3_sumAnglesProper__sumAnglesProper with K1 K2 K3 C A B P' Q' R';
  [split; [apply bet_suma__sams with P' Q' R'|]; assumption|apply conga_refl; auto|assumption|].
destruct (suma_distincts _ _ _ _ _ _ _ _ _ HS2') as [_ [_ [_ [_ [HPQ HQR]]]]].
apply conga_refl; auto.
Qed.

Lemma angle_36 : exists A B C P Q R, betweenNonStrict P Q R /\ multA 5 A B C P Q R.
Proof.
destruct golden_triangle as [A [B [C [D [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]]]]].
destruct (golden_angle A B C D H1 H2 H3 H4 H5 H6 H7) as [P [Q [R [HBet HM]]]].
exists D, A, B, P, Q, R; split; assumption.
Qed.

(** ** 3 degrees: 36 - 30 = 6 and the half of 6 *)

Lemma division_30 : exists D E F R1 R2 R3, rightAngle R1 R2 R3 /\ multA 30 D E F R1 R2 R3.
Proof.
destruct angle_36 as [X1 [X2 [X3 [F1 [F2 [F3 [HF HMx]]]]]]].
destruct division_3 as [B1 [B2 [B3 [R1 [R2 [R3 [HR HMb]]]]]]].
destruct (multA_distincts _ _ _ _ _ _ _ HMb) as [HB12 [HB32 [HR12 HR32]]].
destruct (multA_distincts _ _ _ _ _ _ _ HMx) as [HX12 [HX32 [HF12 HF32]]].
(* 6 b is flat *)
destruct (sams__ex_sumAnglesProper R1 R2 R3 R1 R2 R3 (per2__sams R1 R2 R3 R1 R2 R3 HR12
            (not_eq_sym HR32) HR12 (not_eq_sym HR32) HR HR)) as [G1 [G2 [G3 HSG]]].
assert (HM6 : multA (3 + 3) B1 B2 B3 G1 G2 G3) by (apply multA_add with R1 R2 R3 R1 R2 R3; assumption).
simpl in HM6.
assert (HBetG : betweenNonStrict G1 G2 G3) by (apply (per2_suma__bet R1 R2 R3 R1 R2 R3); [..|apply HSG]; assumption).
destruct (multA_S_inv _ _ _ _ _ _ _ HM6 ltac:(lia)) as [Y1 [Y2 [Y3 [HY5 HSY]]]].
destruct (sumAnglesProper_distincts _ _ _ _ _ _ _ _ _ HSG) as [_ [_ [_ [_ [HG12 HG23]]]]].
(* b is not null *)
assert (HNOutb : ~ onRay B2 B1 B3).
{ intro HOut.
  assert (HM0 : multA 3 B1 B2 B1 R1 R2 R3).
  { apply conga2_multA__multA with B1 B2 B3 R1 R2 R3; [assumption| |apply conga_refl; auto].
    apply l11_21_b; [assumption|apply out_trivial; auto]. }
  assert (HC := multA_unique _ _ _ _ _ _ _ _ _ _ (multA_null 3 B1 B2 HB12 ltac:(lia)) HM0).
  apply (per_not_col R1 R2 R3); auto.
  assert (HO : onRay R2 R1 R3) by (apply l11_21_a with B1 B2 B1; [apply out_trivial; auto|assumption]).
  apply out_col in HO; Col. }
(* b <= x *)
assert (HLe : lessEqualAngles B1 B2 B3 X1 X2 X3).
{ destruct (lea_total B1 B2 B3 X1 X2 X3 HB12 (not_eq_sym HB32) HX12 (not_eq_sym HX32))
    as [HLe|HLe]; [assumption|exfalso].
  destruct (multA_lea_base _ _ _ _ _ _ _ HY5 X1 X2 X3 HLe) as [Z1 [Z2 [Z3 [HZ HLeZ]]]].
  assert (HC := multA_unique _ _ _ _ _ _ _ _ _ _ HMx HZ).
  assert (HBetY : betweenNonStrict Y1 Y2 Y3).
  { apply (bet_lea__bet F1 F2 F3); [assumption|].
    apply l11_30 with Z1 Z2 Z3 Y1 Y2 Y3; [assumption|apply conga_sym, HC|].
    apply multA_distincts in HY5; apply conga_refl; intuition. }
  destruct HSY as [[_ [HOr _]] _]; destruct HOr as [HOut|HNBet]; [contradiction|contradiction]. }
(* c = x - b *)
destruct HLe as [P [HIn HCb]].
assert (HSP := inangle__sumAnglesProper _ _ _ _ HIn).
destruct (inangle_distincts _ _ _ _ HIn) as [_ [_ HPX]].
assert (HScb : sumAnglesProper P X2 X3 B1 B2 B3 X1 X2 X3).
{ apply sumAnglesProper_comm.
  apply conga3_sumAnglesProper__sumAnglesProper with X1 X2 P P X2 X3 X1 X2 X3;
    [assumption|apply conga_sym, HCb|apply conga_refl; auto|apply conga_refl; auto]. }
destruct (multA_lea_base _ _ _ _ _ _ _ HMx P X2 X3 (sumAnglesProper__lea123789 _ _ _ _ _ _ _ _ _ HScb))
  as [C1 [C2 [C3 [HMc _]]]].
assert (H5 := multA_sum_sams _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HMc HY5 HScb HMx).
(* 5 c + 5 b = 5 x = 6 b = b + 5 b, so 5 c = b *)
assert (HSb : sumAnglesProper B1 B2 B3 Y1 Y2 Y3 F1 F2 F3).
{ apply conga3_sumAnglesProper__sumAnglesProper with B1 B2 B3 Y1 Y2 Y3 G1 G2 G3;
    [apply sumAnglesProper_comm, HSY|apply conga_refl; auto|..].
  - apply multA_distincts in HY5; apply conga_refl; intuition.
  - apply conga_line; auto. }
assert (HCcb := sumAnglesProper2__conga123 _ _ _ _ _ _ _ _ _ _ _ _ H5 HSb).
assert (HM5 : multA 5 P X2 X3 B1 B2 B3).
{ apply conga2_multA__multA with P X2 X3 C1 C2 C3; [assumption|apply conga_refl; auto|assumption]. }
assert (HM15 := multA_mult _ _ _ _ _ _ _ _ _ _ _ HM5 HMb); simpl in HM15.
destruct (multA_double _ _ _ _ _ _ _ HM15) as [D [E [F HM30]]].
exists D, E, F, R1, R2, R3; split; assumption.
Qed.

Lemma parts_3 : forall k, 1 <= k <= 180 -> k mod 3 = 0 ->
  1 <= 30 / (90 / Nat.gcd k 90) /\ 30 = 30 / (90 / Nat.gcd k 90) * (90 / Nat.gcd k 90).
Proof.
intros k Hk H3.
assert (H : forallb (fun k => negb (k mod 3 =? 0) ||
                              ((1 <=? 30 / (90 / Nat.gcd k 90)) &&
                               (30 =? 30 / (90 / Nat.gcd k 90) * (90 / Nat.gcd k 90))))
                    (seq 1 180) = true) by (vm_compute; reflexivity).
rewrite forallb_forall in H; specialize (H k ltac:(apply in_seq; lia)).
rewrite H3, Nat.eqb_refl in H; change (negb true) with false in H; rewrite orb_false_l in H.
apply andb_prop in H; destruct H as [H1 H2].
apply Nat.leb_le in H1; apply Nat.eqb_eq in H2; split; assumption.
Qed.

(** Multiples of 3 degrees: the parallel postulate, no continuity axiom. *)
Theorem angleDegrees_3 : forall k, 1 <= k <= 180 -> k mod 3 = 0 ->
  exists A B C, angleDegrees k A B C.
Proof.
intros k Hk H3; apply angleDegrees_of_division; [assumption|].
destruct division_30 as [D [E [F [R1 [R2 [R3 [HR HM]]]]]]].
destruct (parts_3 k Hk H3) as [Ha He]; rewrite He in HM.
destruct (multA_divisor _ _ _ _ _ _ _ _ Ha (parts_pos k) HM) as [D' [E' [F' HM']]].
exists D', E', F', R1, R2, R3; split; assumption.
Qed.

Lemma mod_360_3 : forall k, 180 < k < 360 -> k mod 3 = 0 -> (360 - k) mod 3 = 0.
Proof.
intros k Hk H.
assert (Hc : forallb (fun k => negb (k mod 3 =? 0) || ((360 - k) mod 3 =? 0)) (seq 181 179) = true)
  by (vm_compute; reflexivity).
rewrite forallb_forall in Hc; specialize (Hc k ltac:(apply in_seq; lia)).
rewrite H, Nat.eqb_refl in Hc; apply Nat.eqb_eq, Hc.
Qed.

Theorem orientedDegrees_3 : forall k, 1 <= k < 360 -> k mod 3 = 0 ->
  forall U O P, ~ collinear O U P -> exists V, orientedDegrees k U O V P.
Proof.
intros k Hk H3; apply orientedDegrees_of_angles; [assumption|].
destruct (Nat.leb k 180) eqn:Hk180; [apply Nat.leb_le in Hk180; apply angleDegrees_3; [lia|assumption]|].
apply Nat.leb_gt in Hk180; apply angleDegrees_3; [lia|].
apply mod_360_3; [lia|assumption].
Qed.

End Angle_degrees_euclidean.
