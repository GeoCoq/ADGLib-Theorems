(** * The angle of one degree in Tarski's geometry

    The constants [deg_k] of TPTP-ADGlib are read in a Tarski plane with
    "degree marks": points [f 0], [f 1], ... around a point [S] such that
    the line angles from [S f i] to [S f (i+1)] are all equal (as directed
    line angles), the marks [f 0], ..., [f 90] are in the right angle
    [f 0 S f 90] ([degreeMarks]).  The line angle of k degrees is then the
    line angle from [S f 0] to [S f k].  These conditions say that the
    angle [f 0 S f 1] is one degree (in either orientation).

    The angle of one degree cannot be constructed with ruler and compass,
    so its existence needs a continuity axiom: [degreeMarks_exist] proves
    that degree marks exist from the first-order Dedekind axiom (Tarski's
    continuity scheme, [first_order_dedekind]), by dividing a right angle
    into 90 equal parts ([right_angle_division]); the sets of points it
    uses are defined by formulas of Tarski's language ([multAF],
    [existsLe]).  Dedekind's axiom implies it ([dedekind__fod]).

    - [multA n A B C D E F]: the angle DEF is n times the angle ABC, the
      sums not exceeding a straight angle;
    - [right_angle_division]: with the first-order Dedekind axiom, every
      right angle is n times some angle;
    - [degreeMarks_exist]: with the first-order Dedekind axiom, degree marks exist
      around every point, starting from every other point. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
From Stdlib Require Import Arith Lia.

Section Degrees.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.

(** ** Multiples of an angle *)

(** [multA n A B C D E F]: the angle DEF is n times the angle ABC (n >= 1),
    each partial sum being at most a straight angle. *)
Inductive multA : nat -> Tpoint -> Tpoint -> Tpoint -> Tpoint -> Tpoint -> Tpoint -> Prop :=
  | multA_1 : forall A B C D E F,
      congruentAngles A B C D E F -> multA 1 A B C D E F
  | multA_S : forall n A B C D E F G H I,
      multA n A B C D E F -> sumAnglesProper D E F A B C G H I ->
      multA (S n) A B C G H I.

Lemma multA_distincts : forall n A B C D E F,
  multA n A B C D E F -> A <> B /\ C <> B /\ D <> E /\ F <> E.
Proof.
intros n A B C D E F H; induction H as [A B C D E F H|n A B C D E F G H I _ IH HS].
- apply conga_distinct in H; tauto.
- apply sumAnglesProper_distincts in HS; intuition.
Qed.

Lemma multA_pos : forall n A B C D E F, multA n A B C D E F -> 1 <= n.
Proof. intros n A B C D E F H; destruct H; lia. Qed.

Lemma conga2_multA__multA : forall n A B C D E F,
  multA n A B C D E F -> forall A' B' C' D' E' F',
  congruentAngles A B C A' B' C' -> congruentAngles D E F D' E' F' ->
  multA n A' B' C' D' E' F'.
Proof.
intros n A B C D E F H; induction H as [A B C D E F H|n A B C D E F G H I HM IH HS];
  intros A' B' C' D' E' F' H1 H2.
- apply multA_1; apply conga_trans with A B C; [apply conga_sym; assumption|].
  apply conga_trans with D E F; assumption.
- destruct (multA_distincts n A B C D E F HM) as [HAB [HCB [HDE HFE]]].
  apply multA_S with D E F.
  + apply IH; [assumption|apply conga_refl; auto].
  + apply conga3_sumAnglesProper__sumAnglesProper with D E F A B C G H I; try assumption.
    apply conga_refl; auto.
Qed.

Lemma multA_unique : forall n A B C D E F D' E' F',
  multA n A B C D E F -> multA n A B C D' E' F' -> congruentAngles D E F D' E' F'.
Proof.
intros n A B C D E F D' E' F' H; revert D' E' F'.
induction H as [A B C D E F H|n A B C D E F G H I HM IH HS]; intros D' E' F' H'.
- inversion H' as [A0 B0 C0 D0 E0 F0 H0|n0 A0 B0 C0 D0 E0 F0 G0 H0 I0 HM0 HS0]; subst.
  + apply conga_trans with A B C; [apply conga_sym|]; assumption.
  + apply multA_pos in HM0; lia.
- inversion H' as [A0 B0 C0 D0 E0 F0 H0|n0 A0 B0 C0 D0 E0 F0 G0 H0 I0 HM0 HS0]; subst.
  + apply multA_pos in HM; lia.
  + assert (HC := IH _ _ _ HM0).
    destruct (multA_distincts n A B C D E F HM) as [HAB [HCB _]].
    apply sumAnglesProper2__conga with D0 E0 F0 A B C; [|assumption].
    apply conga3_sumAnglesProper__sumAnglesProper with D E F A B C G H I; try assumption.
    * apply conga_refl; auto.
    * apply sumAnglesProper_distincts in HS; apply conga_refl; intuition.
Qed.

Lemma multA_lea_self : forall n A B C D E F,
  multA n A B C D E F -> lessEqualAngles A B C D E F.
Proof.
intros n A B C D E F H; induction H as [A B C D E F H|n A B C D E F G H I _ IH HS].
- apply conga__lea, H.
- apply lea_trans with D E F; [assumption|apply sumAnglesProper__lea123789 with A B C, HS].
Qed.

(** The multiples of a smaller angle are smaller. *)
Lemma multA_lea_base : forall n A B C D E F,
  multA n A B C D E F -> forall A' B' C', lessEqualAngles A' B' C' A B C ->
  exists D' E' F', multA n A' B' C' D' E' F' /\ lessEqualAngles D' E' F' D E F.
Proof.
intros n A B C D E F H; induction H as [A B C D E F H|n A B C D E F G H I HM IH HS];
  intros A' B' C' HLea.
- destruct (lea_distincts A' B' C' A B C HLea) as [HA'B' [HC'B' _]].
  exists A', B', C'; split; [apply multA_1, conga_refl; auto|].
  apply l11_30 with A' B' C' A B C; [assumption|apply conga_refl; auto|assumption].
- destruct (IH A' B' C' HLea) as [D' [E' [F' [HM' HLea']]]].
  assert (HSams : sumAnglesLessThanStraightAngle D' E' F' A' B' C')
    by (apply lea2_sumAnglesProper__sams with D E F A B C G H I; assumption).
  destruct (sams__ex_sumAnglesProper D' E' F' A' B' C' HSams) as [G' [H' [I' HS']]].
  exists G', H', I'; split; [apply multA_S with D' E' F'; assumption|].
  apply lea2_sumAnglesProper2__lea with D' E' F' A' B' C' D E F A B C; try assumption.
  apply HS'.
Qed.

Lemma multA_prefix : forall n A B C D E F,
  multA n A B C D E F -> forall k, 1 <= k <= n ->
  exists G H I, multA k A B C G H I /\ lessEqualAngles G H I D E F.
Proof.
intros n A B C D E F H; induction H as [A B C D E F H|n A B C D E F G H I HM IH HS];
  intros k Hk.
- assert (k = 1) by lia; subst k.
  exists D, E, F; split; [apply multA_1, H|].
  apply conga_distinct in H; apply lea_refl; intuition.
- destruct (Nat.eq_dec k (S n)) as [Heq|Hneq].
  + subst k; exists G, H, I; split; [apply multA_S with D E F; assumption|].
    apply sumAnglesProper_distincts in HS; apply lea_refl; intuition.
  + destruct (IH k ltac:(lia)) as [G' [H' [I' [HM' HLea]]]].
    exists G', H', I'; split; [assumption|].
    apply lea_trans with D E F; [assumption|apply sumAnglesProper__lea123789 with A B C, HS].
Qed.

Lemma multA_S_inv : forall n A B C G H I, multA (S n) A B C G H I -> 1 <= n ->
  exists D E F, multA n A B C D E F /\ sumAnglesProper D E F A B C G H I.
Proof.
intros n A B C G H I HM Hn; inversion HM; [lia|].
exists D, E, F; split; assumption.
Qed.

(** n times a null angle is null. *)
Lemma multA_null : forall n A B, A <> B -> 1 <= n -> multA n A B A A B A.
Proof.
intros n A B HAB Hn; induction n as [|n IH]; [lia|].
destruct n as [|n]; [apply multA_1, conga_refl; auto|].
apply multA_S with A B A; [apply IH; lia|].
split; [apply out546__sams|apply out546__suma]; auto; apply out_trivial; auto.
Qed.

(** n (a + b) = n a + n b. *)
Lemma multA_sumAnglesProper : forall n A B C D E F G H I X1 X2 X3 Y1 Y2 Y3 Z1 Z2 Z3,
  multA n A B C X1 X2 X3 -> multA n D E F Y1 Y2 Y3 ->
  sumAnglesProper A B C D E F G H I -> sumAnglesProper X1 X2 X3 Y1 Y2 Y3 Z1 Z2 Z3 ->
  multA n G H I Z1 Z2 Z3.
Proof.
intros n A B C D E F G H I X1 X2 X3 Y1 Y2 Y3 Z1 Z2 Z3 HX; revert Y1 Y2 Y3 Z1 Z2 Z3.
induction HX as [A B C X1 X2 X3 HX|n A B C X1 X2 X3 X1' X2' X3' HX IH HSX];
  intros Y1 Y2 Y3 Z1 Z2 Z3 HY HS HSXY.
- inversion HY as [D0 E0 F0 Y1' Y2' Y3' HY'|n0 D0 E0 F0 Y1' Y2' Y3' G0 H0 I0 HM0 HS0]; subst.
  + apply multA_1, sumAnglesProper2__conga with A B C D E F; [assumption|].
    apply conga3_sumAnglesProper__sumAnglesProper with X1 X2 X3 Y1 Y2 Y3 Z1 Z2 Z3;
      [assumption|apply conga_sym; assumption|apply conga_sym; assumption|].
    apply sumAnglesProper_distincts in HSXY; apply conga_refl; intuition.
  + apply multA_pos in HM0; lia.
- inversion HY as [D0 E0 F0 Y1' Y2' Y3' HY'|n0 D0 E0 F0 Y1' Y2' Y3' Y1'' Y2'' Y3'' HM0 HS0];
    subst; [apply multA_pos in HX; lia|].
  rename Y1' into W1, Y2' into W2, Y3' into W3.
  (* X' = X + a, Y' = Y + b, Z' = X' + Y', c = a + b; Z = X + Y and Z' = Z + c *)
  assert (HSams : sumAnglesLessThanStraightAngle X1 X2 X3 W1 W2 W3).
  { apply lea2_sumAnglesProper__sams with X1' X2' X3' Y1 Y2 Y3 Z1 Z2 Z3; [| |assumption].
    - apply sumAnglesProper__lea123789 with A B C, HSX.
    - apply sumAnglesProper__lea123789 with D E F, HS0. }
  destruct (sams__ex_sumAnglesProper X1 X2 X3 W1 W2 W3 HSams) as [V1 [V2 [V3 HSV]]].
  apply multA_S with V1 V2 V3; [apply (IH W1 W2 W3); assumption|].
  (* T = a + Y' *)
  assert (HSams2 : sumAnglesLessThanStraightAngle A B C Y1 Y2 Y3).
  { apply lea2_sumAnglesProper__sams with X1' X2' X3' Y1 Y2 Y3 Z1 Z2 Z3; [| |assumption].
    - apply sumAnglesProper__lea456789 with X1 X2 X3, HSX.
    - apply sumAnglesProper_distincts in HSXY; apply lea_refl; intuition. }
  destruct (sams__ex_sumAnglesProper A B C Y1 Y2 Y3 HSams2) as [T1 [T2 [T3 HST]]].
  (* X + T = Z' *)
  assert (H1 : sumAnglesProper X1 X2 X3 T1 T2 T3 Z1 Z2 Z3)
    by (apply (sumAnglesProper_assoc X1 X2 X3 A B C Y1 Y2 Y3 Z1 Z2 Z3 X1' X2' X3' T1 T2 T3);
        assumption).
  (* T = W + c *)
  assert (H2 : sumAnglesProper W1 W2 W3 G H I T1 T2 T3).
  { apply (sumAnglesProper_assoc W1 W2 W3 D E F A B C T1 T2 T3 Y1 Y2 Y3 G H I);
      [assumption|apply sumAnglesProper_comm, HS|apply sumAnglesProper_comm, HST]. }
  (* Z' = V + c *)
  apply (sumAnglesProper_assoc X1 X2 X3 W1 W2 W3 G H I Z1 Z2 Z3 V1 V2 V3 T1 T2 T3);
    assumption.
Qed.

(** ** Small multiples *)

Lemma inangle__sumAnglesProper : forall A B C P,
  insideAngle P A B C -> sumAnglesProper A B P P B C A B C.
Proof. intros; split; [apply inangle__sams|apply inangle__suma]; assumption. Qed.

(** Adding a non-null angle gives a larger angle. *)
Lemma sumAnglesProper_nnull__lta : forall A B C D E F G H I,
  sumAnglesProper A B C D E F G H I -> ~ onRay E D F -> lessThanAngles A B C G H I.
Proof.
intros A B C D E F G H I HS HNOut; split; [apply sumAnglesProper__lea123789 with D E F, HS|].
intro HC; apply HNOut; destruct HS as [HSams HS].
destruct (sumAnglesProper_distincts A B C D E F G H I (conj HSams HS)) as [HAB [HBC [HDE [HEF _]]]].
apply sams_suma__out546 with A B C; [|assumption].
apply conga3_suma__suma with A B C D E F G H I;
  [assumption|apply conga_refl; auto|apply conga_refl; auto|apply conga_sym, HC].
Qed.

(** Half of a non-null angle is non-null. *)
Lemma half_angle : forall D E F, D <> E -> F <> E -> ~ onRay E D F ->
  exists M, sumAnglesProper D E M M E F D E F /\ congruentAngles D E M M E F /\
            ~ onRay E D M /\ ~ onRay E M F.
Proof.
intros D E F HDE HFE HNOut.
destruct (bisector_existence D E F HDE (not_eq_sym HFE)) as [M [HIn HC]].
assert (HNOut1 : ~ onRay E D M).
{ intro HOut; apply HNOut, l6_7 with M; [assumption|].
  apply l11_21_a with D E M; assumption. }
exists M; split; [apply inangle__sumAnglesProper, HIn|split; [assumption|split; [assumption|]]].
intro HOut; apply HNOut1, l11_21_a with M E F; [assumption|apply conga_sym, HC].
Qed.

(** For every non-null angle and every n >= 1, some non-null angle is at
    most 1/n of it. *)
Lemma small_multiple : forall n, 1 <= n -> forall D E F,
  D <> E -> F <> E -> ~ onRay E D F ->
  exists A B C G H I, ~ onRay B A C /\ multA n A B C G H I /\ lessEqualAngles G H I D E F.
Proof.
intros n; induction n as [|m IH]; intros Hn D E F HDE HFE HNOut; [lia|].
destruct (Nat.eq_dec m 0) as [->|Hm].
{ exists D, E, F, D, E, F; split; [assumption|split; [apply multA_1, conga_refl; auto|]].
  apply lea_refl; auto. }
destruct (half_angle D E F HDE HFE HNOut) as [M [HS [HC [HNOut1 HNOut2]]]].
assert (HME : M <> E) by (apply sumAnglesProper_distincts in HS; intuition).
destruct (IH ltac:(lia) D E M HDE HME HNOut1) as [A0 [B0 [C0 [G0 [H0 [I0 [HNOut0 [HM0 HLea0]]]]]]]].
assert (Hsmall : exists A B C G H I, ~ onRay B A C /\ lessEqualAngles A B C D E M /\
                   multA m A B C G H I /\ lessEqualAngles G H I D E M).
{ destruct (multA_distincts _ _ _ _ _ _ _ HM0) as [HA0B0 [HC0B0 _]].
  destruct (lea_total A0 B0 C0 D E M HA0B0 (not_eq_sym HC0B0) HDE (not_eq_sym HME)) as [HLea|HLea].
  - exists A0, B0, C0, G0, H0, I0; repeat split; assumption.
  - destruct (multA_lea_base _ _ _ _ _ _ _ HM0 D E M HLea) as [G [H [I [HM HLea']]]].
    exists D, E, M, G, H, I; split; [assumption|split; [apply lea_refl; auto|split; [assumption|]]].
    apply lea_trans with G0 H0 I0; assumption. }
destruct Hsmall as [A [B [C [G [H [I [HNOutA [HLeaA [HM HLea]]]]]]]]].
assert (HLeaA' : lessEqualAngles A B C M E F).
{ destruct (lea_distincts _ _ _ _ _ _ HLeaA) as [HAB [HCB _]].
  apply l11_30 with A B C D E M; [assumption|apply conga_refl; auto|assumption]. }
assert (HSams : sumAnglesLessThanStraightAngle G H I A B C)
  by (apply lea2_sumAnglesProper__sams with D E M M E F D E F; assumption).
destruct (sams__ex_sumAnglesProper G H I A B C HSams) as [G' [H' [I' HS']]].
exists A, B, C, G', H', I'; split; [assumption|split; [apply multA_S with G H I; assumption|]].
apply lea2_sumAnglesProper2__lea with G H I A B C D E M M E F; try assumption; apply HS'.
Qed.

(** ** First-order formulas for multiples *)

(** [multAF n]: the formula of Tarski's language that says that DEF is
    n times ABC (it is [multA n], [multA_multAF]). *)
Fixpoint multAF (n : nat) (A B C D E F : Tpoint) : Prop :=
  match n with
  | 0 => A <> A
  | S m =>
    match m with
    | 0 => congruentAngles A B C D E F
    | S _ => exists G H I, multAF m A B C G H I /\ sumAnglesProper G H I A B C D E F
    end
  end.

Lemma multAF_fof : forall n A B C D E F, FOF (multAF n A B C D E F).
Proof.
intro n; induction n as [|n IH]; intros A B C D E F; [repeat constructor|].
destruct n as [|m]; [simpl; repeat constructor|].
change (FOF (exists G H I, multAF (S m) A B C G H I /\ sumAnglesProper G H I A B C D E F)).
apply exists_fof; intro G; apply exists_fof; intro H; apply exists_fof; intro I.
apply and_fof; [apply IH|repeat constructor].
Qed.

Lemma multA_multAF : forall n A B C D E F, multA n A B C D E F <-> multAF n A B C D E F.
Proof.
intro n; induction n as [|n IH]; intros A B C D E F; split; intro H.
- apply multA_pos in H; lia.
- exfalso; apply H; reflexivity.
- destruct n as [|m].
  + inversion H as [|n0 A0 B0 C0 D0 E0 F0 G0 H0 I0 HM HS]; [assumption|apply multA_pos in HM; lia].
  + destruct (multA_S_inv _ _ _ _ _ _ _ H ltac:(lia)) as [G [H' [I [HM HS]]]].
    exists G, H', I; split; [apply IH, HM|assumption].
- destruct n as [|m]; [apply multA_1, H|].
  destruct H as [G [H' [I [HM HS]]]].
  apply multA_S with G H' I; [apply IH, HM|assumption].
Qed.

(** [existsLe n P]: some k <= n satisfies P, as a finite disjunction. *)
Fixpoint existsLe (n : nat) (P : nat -> Prop) : Prop :=
  match n with
  | 0 => P 0
  | S m => P (S m) \/ existsLe m P
  end.

Lemma existsLe_iff : forall n P, existsLe n P <-> exists k, k <= n /\ P k.
Proof.
intro n; induction n as [|n IH]; intro P; simpl; split.
- intro H; exists 0; split; [lia|assumption].
- intros [k [Hk H]]; replace k with 0 in H by lia; assumption.
- intros [H|H]; [exists (S n); split; [lia|assumption]|].
  destruct (proj1 (IH P) H) as [k [Hk Hk']]; exists k; split; [lia|assumption].
- intros [k [Hk H]]; destruct (Nat.eq_dec k (S n)) as [->|Hne]; [left; assumption|].
  right; apply IH; exists k; split; [lia|assumption].
Qed.

Lemma existsLe_fof : forall n P, (forall k, FOF (P k)) -> FOF (existsLe n P).
Proof.
intro n; induction n as [|n IH]; intros P HP; simpl; [apply HP|].
apply or_fof; [apply HP|apply IH, HP].
Qed.

(** ** Dividing a right angle into n equal parts (first-order Dedekind axiom) *)

Theorem right_angle_division : first_order_dedekind ->
  forall n A O B, 1 <= n -> rightAngle A O B -> A <> O -> B <> O ->
  exists C, betweenNonStrict A C B /\ multA n A O C A O B.
Proof.
intros Hded n A O B Hn HPer HAO HBO.
assert (HNCol : ~ collinear A O B) by (apply per_not_col; auto).
destruct (Nat.eq_dec n 1) as [->|Hn1].
{ exists B; split; [apply between_trivial|apply multA_1, conga_refl; auto]. }
assert (Hseg : forall X, betweenNonStrict A X B -> X <> O /\ insideAngle X A O B).
{ intros X HX; assert (HXO : X <> O) by (intro; subst X; apply HNCol; Col).
  split; [assumption|repeat split; auto].
  exists X; split; [assumption|right; apply out_trivial; auto]. }
set (Alpha := fun X => betweenNonStrict A X B /\
                       exists P Q R, multA n A O X P Q R /\ lessEqualAngles P Q R A O B).
set (Beta := fun Y => betweenNonStrict A Y B /\
                      exists k P Q R, k <= n /\ multA k A O Y P Q R /\ lessThanAngles A O B P Q R).
(* every point of the segment is in Alpha or in Beta *)
assert (Htri : forall X, betweenNonStrict A X B -> Alpha X \/ Beta X).
{ intros X HX; destruct (Hseg X HX) as [HXO HIn].
  assert (Hgen : forall m, 1 <= m ->
            (exists P Q R, multA m A O X P Q R /\ lessEqualAngles P Q R A O B) \/
            (exists k P Q R, k <= m /\ multA k A O X P Q R /\ lessThanAngles A O B P Q R)).
  { intro m; induction m as [|m IH]; intro Hm; [lia|].
    destruct (Nat.eq_dec m 0) as [->|Hm0].
    - left; exists A, O, X; split; [apply multA_1, conga_refl; auto|apply inangle__lea, HIn].
    - destruct (IH ltac:(lia)) as [[P [Q [R [HM HLea]]]]|[k [P [Q [R [Hk [HM HLta]]]]]]].
      + assert (HSams : sumAnglesLessThanStraightAngle P Q R A O X).
        { apply sams_lea2__sams with A O B A O B; [apply per2__sams; auto|assumption|].
          apply inangle__lea, HIn. }
        destruct (sams__ex_sumAnglesProper _ _ _ _ _ _ HSams) as [P' [Q' [R' HS]]].
        assert (HM' : multA (S m) A O X P' Q' R') by (apply multA_S with P Q R; assumption).
        destruct (multA_distincts _ _ _ _ _ _ _ HM') as [_ [_ [HP'Q' HR'Q']]].
        destruct (lea_total P' Q' R' A O B HP'Q' (not_eq_sym HR'Q') HAO (not_eq_sym HBO))
          as [HLea'|HLea'].
        * left; exists P', Q', R'; split; assumption.
        * destruct (conga_dec A O B P' Q' R') as [HC|HNC].
          -- left; exists P', Q', R'; split; [assumption|apply conga__lea, conga_sym, HC].
          -- right; exists (S m), P', Q', R'; split; [lia|split; [assumption|split; assumption]].
      + right; exists k, P, Q, R; split; [lia|split; assumption]. }
  destruct (Hgen n Hn) as [H|H]; [left|right]; split; assumption. }
(* Alpha is before Beta *)
assert (Hsep : forall X Y, Alpha X -> Beta Y -> betweenNonStrict A X Y).
{ intros X Y [HX [P [Q [R [HM HLea]]]]] [HY [k [P' [Q' [R' [Hk [HM' HLta]]]]]]].
  destruct (l5_3 A X Y B HX HY) as [|HYX]; [assumption|exfalso].
  destruct (Hseg X HX) as [HXO _]; destruct (Hseg Y HY) as [HYO _].
  assert (HIn : insideAngle Y A O X).
  { repeat split; auto; exists Y; split; [assumption|right; apply out_trivial; auto]. }
  assert (Hk1 := multA_pos _ _ _ _ _ _ _ HM').
  destruct (multA_prefix _ _ _ _ _ _ _ HM k ltac:(lia)) as [P1 [Q1 [R1 [HM1 HLea1]]]].
  destruct (multA_lea_base _ _ _ _ _ _ _ HM1 A O Y (inangle__lea _ _ _ _ HIn))
    as [P2 [Q2 [R2 [HM2 HLea2]]]].
  assert (HC := multA_unique _ _ _ _ _ _ _ _ _ _ HM' HM2).
  apply (lta__nlea A O B P' Q' R' HLta).
  apply l11_30 with P2 Q2 R2 A O B; [|apply conga_sym, HC|apply conga_refl; auto].
  apply lea_trans with P1 Q1 R1; [assumption|apply lea_trans with P Q R; assumption]. }
assert (HAlphaA : Alpha A).
{ split; [apply between_trivial2|].
  exists A, O, A; split; [apply multA_null; auto|apply lea121345; auto]. }
assert (HBetaB : Beta B).
{ split; [apply between_trivial|].
  destruct (sams__ex_sumAnglesProper A O B A O B (per2__sams A O B A O B HAO (not_eq_sym HBO)
              HAO (not_eq_sym HBO) HPer HPer)) as [P [Q [R HS]]].
  exists 2, P, Q, R; split; [lia|split; [apply multA_S with A O B; [apply multA_1, conga_refl; auto|assumption]|]].
  apply sumAnglesProper_nnull__lta with A O B; [assumption|].
  intro HOut; apply HNCol; Col. }
(* the same sets, written as formulas of Tarski's language *)
pose (Alpha' := fun X => betweenNonStrict A X B /\
                        exists P Q R, multAF n A O X P Q R /\ lessEqualAngles P Q R A O B).
pose (Beta' := fun Y => betweenNonStrict A Y B /\
                       existsLe n (fun k => exists P Q R, multAF k A O Y P Q R /\
                                                         lessThanAngles A O B P Q R)).
assert (HAlpha : forall X, Alpha X <-> Alpha' X).
{ intro X; unfold Alpha, Alpha'; split; intros [HX [P [Q [R [HM HL]]]]];
    (split; [assumption|exists P, Q, R; split; [apply multA_multAF, HM|assumption]]). }
assert (HBeta : forall Y, Beta Y <-> Beta' Y).
{ intro Y; unfold Beta, Beta'; split; intros [HY HE]; split; try assumption.
  - destruct HE as [k [P [Q [R [Hk [HM HL]]]]]].
    apply existsLe_iff; exists k; split; [assumption|].
    exists P, Q, R; split; [apply multA_multAF, HM|assumption].
  - destruct (proj1 (existsLe_iff _ _) HE) as [k [Hk [P [Q [R [HM HL]]]]]].
    exists k, P, Q, R; split; [assumption|split; [apply multA_multAF, HM|assumption]]. }
destruct (Hded Alpha' Beta') as [C HC'].
{ intro X; apply and_fof; [repeat constructor|].
  apply exists_fof; intro P; apply exists_fof; intro Q; apply exists_fof; intro R.
  apply and_fof; [apply multAF_fof|repeat constructor]. }
{ intro Y; apply and_fof; [repeat constructor|].
  apply existsLe_fof; intro k.
  apply exists_fof; intro P; apply exists_fof; intro Q; apply exists_fof; intro R.
  apply and_fof; [apply multAF_fof|repeat constructor]. }
{ exists A; intros X Y HX HY; apply Hsep; [apply HAlpha|apply HBeta]; assumption. }
assert (HC : forall X Y, Alpha X -> Beta Y -> betweenNonStrict X C Y).
{ intros X Y HX HY; apply HC'; [apply HAlpha|apply HBeta]; assumption. }
assert (HACB : betweenNonStrict A C B) by (apply HC; assumption).
destruct (Hseg C HACB) as [HCO HInC].
destruct (Htri C HACB) as [[_ [P [Q [R [HM HLea]]]]]|[_ [k [P [Q [R [Hk [HM HLta]]]]]]]].
- (* n AOC <= AOB *)
  destruct (conga_dec P Q R A O B) as [HCg|HNCg].
  { exists C; split; [assumption|].
    apply conga2_multA__multA with A O C P Q R; [assumption|apply conga_refl; auto|assumption]. }
  exfalso.
  destruct HLea as [P' [HInP' HCP']].
  destruct (inangle_distincts _ _ _ _ HInP') as [_ [_ HP'O]].
  assert (HSP := inangle__sumAnglesProper _ _ _ _ HInP').
  assert (HNOut : ~ onRay O P' B).
  { intro HOut; apply HNCg, conga_trans with A O P'; [assumption|].
    apply out2__conga; [apply out_trivial; auto|apply l6_6, HOut]. }
  destruct (small_multiple n Hn P' O B HP'O HBO HNOut)
    as [E1 [E2 [E3 [X1 [X2 [X3 [HNOutE [HMe HLe]]]]]]]].
  assert (HSams1 : sumAnglesLessThanStraightAngle A O C E1 E2 E3).
  { apply lea2_sumAnglesProper__sams with A O P' P' O B A O B; [| |assumption].
    - apply lea_trans with P Q R; [apply multA_lea_self with n, HM|apply conga__lea, HCP'].
    - apply lea_trans with X1 X2 X3; [apply multA_lea_self with n, HMe|assumption]. }
  destruct (sams__ex_sumAnglesProper _ _ _ _ _ _ HSams1) as [S1 [S2 [S3 HSig]]].
  assert (HSams2 : sumAnglesLessThanStraightAngle P Q R X1 X2 X3)
    by (apply lea2_sumAnglesProper__sams with A O P' P' O B A O B; [apply conga__lea, HCP'|assumption|assumption]).
  destruct (sams__ex_sumAnglesProper _ _ _ _ _ _ HSams2) as [Z1 [Z2 [Z3 HZ]]].
  assert (HZle : lessEqualAngles Z1 Z2 Z3 A O B).
  { apply lea2_sumAnglesProper2__lea with P Q R X1 X2 X3 A O P' P' O B;
      [apply conga__lea, HCP'|assumption|apply HZ|assumption]. }
  assert (HMs : multA n S1 S2 S3 Z1 Z2 Z3)
    by (apply multA_sumAnglesProper with A O C E1 E2 E3 P Q R X1 X2 X3; assumption).
  assert (HSle : lessEqualAngles S1 S2 S3 A O B)
    by (apply lea_trans with Z1 Z2 Z3; [apply multA_lea_self with n, HMs|assumption]).
  destruct HSle as [Q0 [HInQ0 HCQ0]].
  destruct HInQ0 as [_ [_ [HQ0O [C' [HAC'B [HC'O|HOut]]]]]].
  { subst C'; apply HNCol; Col. }
  assert (HC'O : C' <> O) by (apply (Hseg C' HAC'B)).
  assert (HCS : congruentAngles S1 S2 S3 A O C').
  { apply conga_trans with A O Q0; [assumption|].
    apply out2__conga; [apply out_trivial; auto|assumption]. }
  assert (HAlphaC' : Alpha C').
  { split; [assumption|exists Z1, Z2, Z3; split; [|assumption]].
    apply conga2_multA__multA with S1 S2 S3 Z1 Z2 Z3; [assumption|assumption|].
    apply multA_distincts in HMs; apply conga_refl; intuition. }
  assert (HC'CB : betweenNonStrict C' C B) by (apply HC; assumption).
  assert (HAC'C : betweenNonStrict A C' C).
  { apply between_symmetry, between_exchange3 with B; apply between_symmetry; assumption. }
  assert (HLta : lessThanAngles A O C S1 S2 S3)
    by (apply sumAnglesProper_nnull__lta with E1 E2 E3; assumption).
  apply (lta__nlea _ _ _ _ _ _ HLta).
  apply l11_30 with A O C' A O C; [|apply conga_sym, HCS|apply conga_refl; auto].
  apply inangle__lea; repeat split; auto.
  exists C'; split; [assumption|right; apply out_trivial; auto].
- (* k AOC > AOB for some k <= n *)
  exfalso.
  assert (Hk1 := multA_pos _ _ _ _ _ _ _ HM).
  destruct (eq_dec_points C A) as [->|HCA].
  { assert (HC0 := multA_unique _ _ _ _ _ _ _ _ _ _ HM (multA_null k A O HAO Hk1)).
    apply (lta__nlea _ _ _ _ _ _ HLta).
    apply l11_30 with A O A A O B; [apply lea121345; auto|apply conga_sym, HC0|apply conga_refl; auto]. }
  assert (HNOutC : ~ onRay O A C).
  { intro HOut; apply HNCol.
    apply col_transitivity_1 with C; [auto|Col|].
    apply out_col in HOut. ColR. }
  destruct HLta as [[P' [HInP' HCP']] HNC].
  destruct (inangle_distincts _ _ _ _ HInP') as [HPQ [HRQ HP'Q]].
  assert (HSP := inangle__sumAnglesProper _ _ _ _ HInP').
  assert (HNOutd : ~ onRay Q P' R).
  { intro HOut; apply HNC, conga_trans with P Q P'; [assumption|].
    apply out2__conga; [apply out_trivial; auto|apply l6_6, HOut]. }
  destruct (half_angle P' Q R HP'Q HRQ HNOutd) as [M [HSPh [HCh [HNOuth HNOuth']]]].
  assert (HMQ : M <> Q) by (apply sumAnglesProper_distincts in HSPh; intuition).
  assert (HLth : lessThanAngles P' Q M P' Q R)
    by (apply sumAnglesProper_nnull__lta with M Q R; assumption).
  destruct (small_multiple k Hk1 P' Q M HP'Q HMQ HNOuth)
    as [E1 [E2 [E3 [X1 [X2 [X3 [HNOutE [HMe HLe]]]]]]]].
  assert (Hsmall : exists A1 B1 C1 Y1 Y2 Y3, ~ onRay B1 A1 C1 /\
                     lessEqualAngles A1 B1 C1 A O C /\
                     multA k A1 B1 C1 Y1 Y2 Y3 /\ lessEqualAngles Y1 Y2 Y3 P' Q M).
  { destruct (multA_distincts _ _ _ _ _ _ _ HMe) as [HE1E2 [HE3E2 _]].
    destruct (lea_total E1 E2 E3 A O C HE1E2 (not_eq_sym HE3E2) HAO (not_eq_sym HCO))
      as [HLea|HLea].
    - exists E1, E2, E3, X1, X2, X3; repeat split; assumption.
    - destruct (multA_lea_base _ _ _ _ _ _ _ HMe A O C HLea) as [Y1 [Y2 [Y3 [HMY HLeaY]]]].
      exists A, O, C, Y1, Y2, Y3; split; [assumption|split; [apply lea_refl; auto|split; [assumption|]]].
      apply lea_trans with X1 X2 X3; assumption. }
  destruct Hsmall as [A1 [B1 [C1 [X1' [X2' [X3' [HNOut1 [HLea1 [HM1 HLe1]]]]]]]]].
  apply lea_right_comm in HLea1.
  destruct HLea1 as [Q1 [HInQ1 HCQ1]].
  destruct HInQ1 as [_ [_ [HQ1O [Cpp [HCCppA [Heq|HOut]]]]]].
  { subst Cpp; apply HNCol; apply col_transitivity_1 with C; [auto|Col|].
    assert (collinear C O A) by Col. ColR. }
  assert (HCpp : congruentAngles A1 B1 C1 C O Cpp).
  { apply conga_trans with C O Q1; [assumption|].
    apply out2__conga; [apply out_trivial; auto|assumption]. }
  assert (HACppC : betweenNonStrict A Cpp C) by (apply between_symmetry, HCCppA).
  assert (HACppB : betweenNonStrict A Cpp B) by (apply between_exchange4 with C; assumption).
  destruct (Hseg Cpp HACppB) as [HCppO _].
  assert (HCppC : Cpp <> C).
  { intro; subst Cpp; apply HNOut1, l11_21_a with C O C; [apply out_trivial; auto|].
    apply conga_sym, HCpp. }
  assert (HInCpp : insideAngle Cpp A O C).
  { repeat split; auto; exists Cpp; split; [assumption|right; apply out_trivial; auto]. }
  assert (HSP2 := inangle__sumAnglesProper _ _ _ _ HInCpp).
  destruct (multA_lea_base _ _ _ _ _ _ _ HM A O Cpp (inangle__lea _ _ _ _ HInCpp))
    as [Y1 [Y2 [Y3 [HMY HLeaY]]]].
  assert (HBetaCpp : Beta Cpp).
  { split; [assumption|exists k, Y1, Y2, Y3; split; [assumption|split; [assumption|]]].
    destruct (multA_distincts _ _ _ _ _ _ _ HMY) as [_ [_ [HY1Y2 HY3Y2]]].
    assert (HY : lessThanAngles A O B Y1 Y2 Y3 \/ lessEqualAngles Y1 Y2 Y3 A O B).
    { destruct (lea_total Y1 Y2 Y3 A O B HY1Y2 (not_eq_sym HY3Y2) HAO (not_eq_sym HBO))
        as [HL|HL]; [right; assumption|].
      destruct (conga_dec A O B Y1 Y2 Y3) as [HCg|HNCg]; [right; apply conga__lea, conga_sym, HCg|].
      left; split; assumption. }
    destruct HY as [HY|HY]; [assumption|exfalso].
    assert (HYle : lessEqualAngles Y1 Y2 Y3 P Q P')
      by (apply l11_30 with Y1 Y2 Y3 A O B; [assumption|apply conga_refl; auto|assumption]).
    assert (HXlt : lessThanAngles X1' X2' X3' P' Q R) by (apply lea123456_lta__lta with P' Q M; assumption).
    assert (HSams : sumAnglesLessThanStraightAngle Y1 Y2 Y3 X1' X2' X3')
      by (apply lea2_sumAnglesProper__sams with P Q P' P' Q R P Q R; [assumption|apply HXlt|assumption]).
    destruct (sams__ex_sumAnglesProper _ _ _ _ _ _ HSams) as [Z1 [Z2 [Z3 HZ]]].
    assert (HZlt : lessThanAngles Z1 Z2 Z3 P Q R)
      by (apply lea_lta456_sumAnglesProper2__lta with Y1 Y2 Y3 X1' X2' X3' P Q P' P' Q R;
          [assumption|assumption|apply HZ|assumption]).
    assert (HMX : multA k Cpp O C X1' X2' X3').
    { apply conga2_multA__multA with A1 B1 C1 X1' X2' X3'; [assumption|apply conga_right_comm, HCpp|].
      apply multA_distincts in HM1; apply conga_refl; intuition. }
    assert (HMZ : multA k A O C Z1 Z2 Z3)
      by (apply multA_sumAnglesProper with A O Cpp Cpp O C Y1 Y2 Y3 X1' X2' X3'; assumption).
    assert (HCZ := multA_unique _ _ _ _ _ _ _ _ _ _ HM HMZ).
    apply (lta__nlea _ _ _ _ _ _ HZlt), conga__lea, HCZ. }
  assert (HACCpp : betweenNonStrict A C Cpp) by (apply HC; assumption).
  apply HCppC, eq_sym, between_equality_2 with A; assumption.
Qed.

(** ** Degree marks *)

(** [degreeMarks Z f]: the line angles from [Z f i] to [Z f (i+1)] are
    equal (for i < 360), [Z f 0] is perpendicular to [Z f 90], and
    [f 0], ..., [f 90] are in the right angle [f 0 Z f 90].  Then the
    angle [f 0 Z f 1] is one degree, and the line angle from [Z f 0] to
    [Z f k] is k degrees. *)
Definition degreeMarks (Z : Tpoint) (f : nat -> Tpoint) : Prop :=
  perpendicular Z (f 0) Z (f 90) /\
  (forall i, i <= 90 -> insideAngle (f i) (f 0) Z (f 90)) /\
  (forall i, i < 360 -> equalLineAngles Z (f i) Z (f (S i)) Z (f (S i)) Z (f (S (S i)))).

Lemma col__reflection : forall A B P, A <> B -> collinear P A B -> reflection P P A B.
Proof. intros A B P HAB HCol; left; split; [assumption|apply col__refl, HCol]. Qed.

Lemma degreeMarks_distincts : forall Z f, degreeMarks Z f -> forall i, i <= 361 -> Z <> f i.
Proof.
intros Z f [_ [_ HE]] i Hi; destruct (Nat.le_gt_cases i 359) as [Hi'|Hi'].
- destruct (HE i ltac:(lia)) as [H _]; exact H.
- destruct (HE 359 ltac:(lia)) as [_ [_ [H1 [H2 _]]]].
  destruct (Nat.eq_dec i 360) as [->|]; [exact H1|].
  replace i with 361 by lia; exact H2.
Qed.

(** Reflecting [P] in the line [Z Q] gives the next mark. *)
Lemma reflection__equalLineAngles : forall Z P Q R,
  Z <> P -> Z <> Q -> Z <> R -> reflection R P Z Q -> equalLineAngles Z P Z Q Z Q Z R.
Proof.
intros Z P Q R HSP HSQ HSR HR; repeat split; auto.
exists Z, Q, Z, R, Z, Q; repeat split; auto;
  try (apply col__reflection; [auto|Col]); try (apply par_reflexivity; auto); assumption.
Qed.

(** Successive reflections: [g (i+2)] is the reflection of [g i] in the
    line [Z (g (i+1))]. *)
Lemma reflection_chain : forall Z U C m, exists g : nat -> Tpoint,
  g 0 = U /\ g 1 = C /\
  forall i, i + 2 <= m -> reflection (g (S (S i))) (g i) Z (g (S i)).
Proof.
intros Z U C m; induction m as [|m IH].
{ exists (fun i => match i with 0 => U | _ => C end); repeat split; intros; lia. }
destruct m as [|m].
{ exists (fun i => match i with 0 => U | _ => C end); repeat split; intros; lia. }
destruct IH as [g [Hg0 [Hg1 Hg]]].
destruct (l10_2_existence Z (g (S m)) (g m)) as [P HP].
exists (fun j => if Nat.eqb j (S (S m)) then P else g j); repeat split.
- assumption.
- assumption.
- intros i Hi.
  destruct (Nat.eq_dec (i + 2) (S (S m))) as [Heq|Hneq].
  + assert (i = m) by lia; subst i.
    rewrite Nat.eqb_refl.
    replace (Nat.eqb m (S (S m))) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (Nat.eqb (S m) (S (S m))) with false by (symmetry; apply Nat.eqb_neq; lia).
    assumption.
  + replace (Nat.eqb (S (S i)) (S (S m))) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (Nat.eqb i (S (S m))) with false by (symmetry; apply Nat.eqb_neq; lia).
    replace (Nat.eqb (S i) (S (S m))) with false by (symmetry; apply Nat.eqb_neq; lia).
    apply Hg; lia.
Qed.

Lemma reflection_chain_distincts : forall Z (g : nat -> Tpoint) m,
  g 0 <> Z -> g 1 <> Z ->
  (forall i, i + 2 <= m -> reflection (g (S (S i))) (g i) Z (g (S i))) ->
  forall i, i <= m -> g i <> Z.
Proof.
intros Z g m H0 H1 Hg.
assert (H : forall i, i + 1 <= m -> g i <> Z /\ g (S i) <> Z).
{ intro i; induction i as [|i IH]; intro Hi; [split; assumption|].
  destruct (IH ltac:(lia)) as [Hi1 Hi2]; split; [assumption|].
  intro Heq; apply Hi1.
  assert (HC : congruent (g (S (S i))) Z (g i) Z).
  { apply is_image_col_cong with Z (g (S i)); [auto|apply Hg; lia|Col]. }
  rewrite Heq in HC; apply cong_identity with Z; Cong. }
intros i Hi; destruct (Nat.eq_dec i 0) as [->|Hi0]; [assumption|].
destruct i as [|i]; [lia|]; apply (H i ltac:(lia)).
Qed.

(** The successive reflections of a ray in the previous one add the angle
    [U Z C] each time, as long as the sum is at most [U Z B]. *)
Lemma chain_invariant : forall Z U B C (g : nat -> Tpoint),
  rightAngle U Z B -> U <> Z -> B <> Z -> betweenNonStrict U C B ->
  multA 90 U Z C U Z B -> g 0 = U -> g 1 = C ->
  (forall i, i + 2 <= 90 -> reflection (g (S (S i))) (g i) Z (g (S i))) ->
  forall j, j < 90 ->
    multA (S j) U Z C U Z (g (S j)) /\ congruentAngles (g j) Z (g (S j)) U Z C /\
    sameSide Z U B (g (S j)) /\ (j <> 0 -> sameSide Z (g (S j)) U (g j)).
Proof.
intros Z U B C g HPer HUZ HBZ HUCB HM90 Hg0 Hg1 Hg.
assert (HNCol : ~ collinear U Z B) by (apply per_not_col; auto).
assert (HCZ : C <> Z) by (intro Heq; rewrite Heq in HUCB; apply HNCol, bet_col, HUCB).
assert (HNOut : ~ onRay Z U C).
{ intro HOut.
  assert (HM : multA 90 U Z U U Z B).
  { apply conga2_multA__multA with U Z C U Z B; [assumption| |apply conga_refl; auto].
    apply l11_21_b; [assumption|apply out_trivial; auto]. }
  assert (HC := multA_unique _ _ _ _ _ _ _ _ _ _ (multA_null 90 U Z HUZ ltac:(lia)) HM).
  assert (HO : onRay Z U B) by (apply l11_21_a with U Z U; [apply out_trivial; auto|assumption]).
  apply out_col in HO; apply HNCol; Col. }
assert (HCU : C <> U) by (intro Heq; apply HNOut; rewrite Heq; apply out_trivial; auto).
assert (HOSC : sameSide Z U B C).
{ apply invert_one_side, out_one_side; [left; Col|].
  apply l6_6, bet_out; auto. }
(* the sum with the next angle *)
assert (Hsum : forall i P, i < 90 -> multA i U Z C U Z P ->
          exists W1 W2 W3, sumAnglesProper U Z P U Z C W1 W2 W3 /\ lessEqualAngles W1 W2 W3 U Z B).
{ intros i P Hi HMP.
  destruct (multA_prefix _ _ _ _ _ _ _ HM90 (S i) ltac:(split; [lia|lia])) as [W1 [W2 [W3 [HMW HLeaW]]]].
  assert (Hi1 := multA_pos _ _ _ _ _ _ _ HMP).
  destruct (multA_S_inv _ _ _ _ _ _ _ HMW Hi1) as [V1 [V2 [V3 [HMV HSV]]]].
  exists W1, W2, W3; split; [|assumption].
  assert (HCV := multA_unique _ _ _ _ _ _ _ _ _ _ HMV HMP).
  apply conga3_sumAnglesProper__sumAnglesProper with V1 V2 V3 U Z C W1 W2 W3;
    [assumption|assumption|apply conga_refl; auto|].
  apply sumAnglesProper_distincts in HSV; apply conga_refl; intuition. }
intro j; induction j as [|j IH]; intro Hj.
- rewrite Hg0, Hg1; split; [apply multA_1, conga_refl; auto|split; [apply conga_refl; auto|]].
  split; [assumption|intro; lia].
- destruct (IH ltac:(lia)) as [HMb [HCb [HOSb HOSa]]].
  set (a := g j) in *; set (b := g (S j)) in *; set (c := g (S (S j))).
  assert (Hr : reflection c a Z b) by (apply Hg; lia).
  assert (HNColb : ~ collinear Z U b) by (apply one_side_not_col124 with B, HOSb).
  assert (HbZ : b <> Z) by (intro Heq; rewrite Heq in HNColb; apply HNColb; Col).
  assert (HNCola : ~ collinear Z b a).
  { destruct (Nat.eq_dec j 0) as [Hj0|Hj0].
    - unfold a; rewrite Hj0, Hg0; intro; apply HNColb; Col.
    - apply one_side_not_col124 with U, HOSa, Hj0. }
  assert (Hca : c <> a).
  { intro Heq; rewrite Heq in Hr; apply HNCola; apply l10_8 in Hr; Col. }
  assert (HTSa : oppositeSides Z b a c) by (apply l9_2, l10_14; auto).
  assert (HTSU : oppositeSides Z b U c).
  { destruct (Nat.eq_dec j 0) as [Hj0|Hj0].
    - unfold a in HTSa; rewrite Hj0, Hg0 in HTSa; assumption.
    - apply l9_8_2 with a; [assumption|apply one_side_symmetry, HOSa, Hj0]. }
  assert (HaZ : a <> Z) by (intro Heq; rewrite Heq in HNCola; apply HNCola; Col).
  assert (Hab : a <> b) by (intro Heq; rewrite Heq in HNCola; apply HNCola; Col).
  assert (HC1 : congruent c Z a Z) by (apply is_image_col_cong with Z b; auto; Col).
  assert (HC2 : congruent c b a b) by (apply is_image_col_cong with Z b; auto; Col).
  assert (HcZ : c <> Z) by (intro Heq; rewrite Heq in HC1; apply HaZ, eq_sym, cong_identity with Z; Cong).
  assert (HCbc : congruentAngles b Z c U Z C).
  { apply conga_trans with a Z b; [|assumption].
    destruct (l11_51 Z a b Z c b) as [HC _]; auto; try Cong.
    apply conga_trans with c Z b; [apply conga_pseudo_refl; auto|apply conga_sym, HC]. }
  destruct (Hsum (S j) b ltac:(lia) HMb) as [W1 [W2 [W3 [HSW HLeaW]]]].
  assert (HSuma : sumAngles U Z b b Z c U Z c).
  { exists c; split; [apply conga_refl; auto|split; [apply l9_9, HTSU|split]].
    - apply all_coplanar.
    - apply conga_refl; auto. }
  assert (HSams : sumAnglesLessThanStraightAngle U Z b b Z c).
  { apply conga2_sams__sams with U Z b U Z C; [apply conga_refl; auto|apply conga_sym, HCbc|].
    apply HSW. }
  assert (HSP : sumAnglesProper U Z b U Z C U Z c).
  { apply conga3_sumAnglesProper__sumAnglesProper with U Z b b Z c U Z c;
      [split; assumption|apply conga_refl; auto|assumption|apply conga_refl; auto]. }
  assert (HLeac : lessEqualAngles U Z c U Z B).
  { apply l11_30 with W1 W2 W3 U Z B; [assumption| |apply conga_refl; auto].
    apply (sumAnglesProper2__conga U Z b U Z C); assumption. }
  assert (HMc : multA (S (S j)) U Z C U Z c) by (apply multA_S with U Z b; assumption).
  assert (HNColc : ~ collinear Z U c).
  { intro HCol; destruct (or_bet_out U Z c) as [HBet|[HOut|HNC]].
    - apply HNCol; apply bet_col, (bet_lea__bet U Z c U Z B HBet HLeac).
    - apply HNOut, out_lea__out with U Z c; [assumption|apply multA_lea_self with (S (S j)), HMc].
    - apply HNC; Col. }
  assert (HOSbc : sameSide Z U b c).
  { apply cop_nts__os; [apply all_coplanar|Col|Col|].
    intro HTS; apply (sams_nos__nts U Z b c HSams (l9_9 _ _ _ _ HTSU)), invert_two_sides, HTS. }
  split; [assumption|split; [assumption|split]].
  + apply one_side_transitivity with b; assumption.
  + intros _.
    assert (HIn : insideAngle b U Z c)
      by (apply os_ts__inangle; [assumption|apply one_side_symmetry, HOSbc]).
    apply l11_24 in HIn.
    assert (HNColbc : ~ collinear Z c b).
    { intro HCol; apply HNOut, l11_21_a with b Z c; [|assumption].
      apply col_one_side_out with U; [Col|assumption]. }
    apply one_side_symmetry, invert_one_side, in_angle_one_side; [intro; apply HNColc; Col|Col|assumption].
Qed.

(** ** Degree marks exist (Dedekind's axiom) *)

(** The successive reflections of a ray, starting with the 90th part of a
    right angle, are degree marks. *)
Lemma degreeMarks_chain : forall Z U B C (g : nat -> Tpoint),
  rightAngle U Z B -> U <> Z -> B <> Z -> betweenNonStrict U C B ->
  multA 90 U Z C U Z B -> g 0 = U -> g 1 = C ->
  (forall i, i + 2 <= 362 -> reflection (g (S (S i))) (g i) Z (g (S i))) ->
  degreeMarks Z g.
Proof.
intros Z U B C g HPer HUZ' HBZ HUCB HM90 Hg0 Hg1 Hg.
assert (HZU : Z <> U) by auto.
assert (HNCol : ~ collinear U Z B) by (apply per_not_col; auto).
assert (Hinv := chain_invariant Z U B C g HPer (not_eq_sym HZU) HBZ HUCB HM90 Hg0 Hg1
                 (fun i Hi => Hg i ltac:(lia))).
assert (HCZ : C <> Z) by (intro Heq; rewrite Heq in HUCB; apply HNCol, bet_col, HUCB).
assert (Hdist := reflection_chain_distincts Z g 362 ltac:(rewrite Hg0; auto) ltac:(rewrite Hg1; auto) Hg).
destruct (Hinv 89 ltac:(lia)) as [HM [_ [HOS _]]].
assert (HOut : onRay Z B (g 90)).
{ apply conga_os__out with U; [|apply invert_one_side, HOS].
  exact (multA_unique _ _ _ _ _ _ _ _ _ _ HM90 HM). }
split; [|split].
- rewrite Hg0; apply perp_left_comm, per_perp;
    [auto|apply not_eq_sym, Hdist; lia|].
  apply per_col with B; [auto|assumption|apply out_col, HOut].
- intros k Hk; rewrite Hg0.
  destruct k as [|i].
  { rewrite Hg0; apply inangle1123; [auto|apply Hdist; lia]. }
  destruct (Hinv i ltac:(lia)) as [HMi [_ [HOSi _]]].
  apply lea_in_angle.
  + destruct (multA_prefix _ _ _ _ _ _ _ HM90 (S i) ltac:(lia)) as [W1 [W2 [W3 [HMW HLeaW]]]].
    apply l11_30 with W1 W2 W3 U Z B.
    * assumption.
    * exact (multA_unique _ _ _ _ _ _ _ _ _ _ HMW HMi).
    * apply out2__conga; [apply out_trivial; auto|apply l6_6, HOut].
  + apply invert_one_side, one_side_transitivity with B; [apply one_side_symmetry|]; assumption.
- intros i Hi; apply reflection__equalLineAngles; try (apply not_eq_sym, Hdist; lia).
  apply Hg; lia.
Qed.

Theorem degreeMarks_exist : first_order_dedekind ->
  forall Z U, Z <> U -> exists f, f 0 = U /\ degreeMarks Z f.
Proof.
intros Hded Z U HZU.
destruct (not_col_exists Z U HZU) as [D HD].
destruct (ex_per_cong U Z Z D Z U (not_eq_sym HZU) HZU ltac:(Col) ltac:(intro; apply HD; Col)) as [B [HPer [HCong _]]].
assert (HBZ : B <> Z) by (intro; subst B; apply HZU, cong_identity with Z; Cong).
apply l8_2 in HPer.
destruct (right_angle_division Hded 90 U Z B ltac:(lia) HPer (not_eq_sym HZU) HBZ) as [C [HUCB HM90]].
destruct (reflection_chain Z U C 362) as [g [Hg0 [Hg1 Hg]]].
exists g; split; [assumption|].
apply degreeMarks_chain with U B C; auto.
Qed.

End Degrees.
