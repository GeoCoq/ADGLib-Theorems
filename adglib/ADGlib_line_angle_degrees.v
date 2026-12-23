(** * Line angles of k degrees, without degree marks

    [lineAngleDegrees k A B C D] (1 <= k < 180): the directed angle from the
    line AB to the line CD is k degrees.  The angle of k degrees is that of
    [ADGlib_angle_degrees.v] ([orientedDegrees]: k/g times the (90/g)-th part
    of a right angle, g = gcd(k, 90)); it is drawn from the ray [PA PB]
    towards the side of [PC], the three points given by the lower dimension
    axiom, which fix the orientation of the plane.  The definition has no
    parameter and assumes no angle of one degree.

    No continuity is needed to compute with these angles: an angle of k
    degrees contains, by definition, an angle of g degrees, which is the unit
    for all its multiples ([ADGlib_degree_unit_model.v]).

    - [angleDegrees_unique]: two angles of k degrees are congruent;
    - [unit_rays]: if some angle of k degrees exists and g = gcd(k, 90), the
      rays at g, 2 g, ... degrees are given by reflections, without Dedekind's
      axiom;
    - [lineAngleDegrees_exist_3], [lineAngleDegrees_exist]: line angles of k
      degrees exist, for the multiples of 3 by the parallel postulate, for
      every k by the first-order Dedekind axiom. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Axioms.continuity_axioms.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import GeoCoq.Main.Annexes.full_angles.
Require Import ADGlib.ADGlib_degrees.
Require Import ADGlib.ADGlib_angle_degrees.
From Stdlib Require Import Arith Lia.

Section Line_angle_degrees.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.

(** ** Multiples of a part of a right angle *)

(** (g j) u = j (g u) *)
Lemma multA_regroup : forall m g A B C R1 R2 R3 E1 E2 E3,
  multA m A B C R1 R2 R3 -> rightAngle R1 R2 R3 -> 1 <= g -> multA g A B C E1 E2 E3 ->
  forall j, 1 <= j -> g * j <= 2 * m ->
  forall X1 X2 X3, multA (g * j) A B C X1 X2 X3 -> multA j E1 E2 E3 X1 X2 X3.
Proof.
intros m g A B C R1 R2 R3 E1 E2 E3 HM HR Hg HE j; induction j as [|j IH]; intros Hj1 Hj X1 X2 X3 HX; [lia|].
destruct (Nat.eq_dec j 0) as [->|Hj0].
- rewrite Nat.mul_1_r in HX; apply multA_1, (multA_unique _ _ _ _ _ _ _ _ _ _ HE HX).
- destruct (multA_multiples _ _ _ _ _ _ _ HM HR (g * j) ltac:(nia)) as [Z1 [Z2 [Z3 HZ]]].
  apply multA_S with Z1 Z2 Z3; [apply IH; [lia|lia|assumption]|].
  apply multA_split with (g * j) g A B C; [|assumption|assumption].
  replace (g * j + g) with (g * S j) by lia; assumption.
Qed.

(** With a unit of G degrees, G m = 90, j units are G j degrees. *)
Lemma multA_angleDegrees : forall G m j D E F R1 R2 R3 A B C, G * m = 90 -> 1 <= j <= 2 * m ->
  multA j D E F A B C -> rightAngle R1 R2 R3 -> multA m D E F R1 R2 R3 -> angleDegrees (G * j) A B C.
Proof.
intros G m j D E F R1 R2 R3 A B C HG Hj HA HR HM; split; [nia|].
assert (HG0 : G <> 0) by (intro; subst G; lia).
assert (Hm0 : m <> 0) by (intro; subst m; lia).
replace (Nat.gcd (G * j) 90) with (G * Nat.gcd j m) by (rewrite <- HG, Nat.gcd_mul_mono_l; reflexivity).
destruct (Nat.gcd_divide j m) as [[a Ha] [b Hb]].
set (g := Nat.gcd j m) in *.
assert (Hg : 1 <= g) by (destruct g; lia).
assert (Hgm : g <= m) by (destruct b; [lia|rewrite Hb; simpl; lia]).
assert (Hka : G * j / (G * g) = a)
  by (replace (G * j) with (a * (G * g)) by nia; apply Nat.div_mul; nia).
assert (H9b : 90 / (G * g) = b)
  by (replace 90 with (b * (G * g)) by nia; apply Nat.div_mul; nia).
rewrite Hka, H9b.
destruct (multA_multiples _ _ _ _ _ _ _ HM HR g ltac:(lia)) as [E1 [E2 [E3 HE]]].
exists E1, E2, E3, R1, R2, R3; split; [assumption|split].
- apply (multA_regroup m g D E F R1 R2 R3 E1 E2 E3); try assumption; [nia|nia|].
  replace (g * b) with m by nia; assumption.
- apply (multA_regroup m g D E F R1 R2 R3 E1 E2 E3); try assumption; [nia|nia|].
  replace (g * a) with j by nia; assumption.
Qed.

(** ** Two angles of k degrees are congruent *)

(** If n u = n v then u = v. *)
Lemma multA_lea_inj : forall n A B C X1 X2 X3 A' B' C' Y1 Y2 Y3,
  multA n A B C X1 X2 X3 -> multA n A' B' C' Y1 Y2 Y3 -> congruentAngles X1 X2 X3 Y1 Y2 Y3 ->
  lessEqualAngles A B C A' B' C' -> congruentAngles A B C A' B' C'.
Proof.
intros n A B C X1 X2 X3 A' B' C' Y1 Y2 Y3 HX HY HC HLe.
assert (Hn := multA_pos _ _ _ _ _ _ _ HX).
destruct n as [|m]; [lia|destruct (Nat.eq_dec m 0) as [->|Hm]].
{ apply conga_trans with X1 X2 X3; [apply multA_1_inv, HX|].
  apply conga_trans with Y1 Y2 Y3; [assumption|apply conga_sym, multA_1_inv, HY]. }
destruct (multA_S_inv _ _ _ _ _ _ _ HX ltac:(lia)) as [V1 [V2 [V3 [HV [HSV HTV]]]]].
destruct (multA_S_inv _ _ _ _ _ _ _ HY ltac:(lia)) as [W1 [W2 [W3 [HW [HSW HTW]]]]].
apply lea_asym; [assumption|].
apply (sams_lea2_suma2__lea456 W1 W2 W3 A' B' C' Y1 Y2 Y3 V1 V2 V3 A B C X1 X2 X3); try assumption.
- destruct (multA_lea_base _ _ _ _ _ _ _ HW A B C HLe) as [Z1 [Z2 [Z3 [HZ HLeZ]]]].
  apply l11_30 with Z1 Z2 Z3 W1 W2 W3; [assumption|exact (multA_unique _ _ _ _ _ _ _ _ _ _ HZ HV)|].
  apply multA_distincts in HW; apply conga_refl; intuition.
- apply conga__lea, conga_sym, HC.
Qed.

Lemma multA_inj : forall n A B C X1 X2 X3 A' B' C' Y1 Y2 Y3,
  multA n A B C X1 X2 X3 -> multA n A' B' C' Y1 Y2 Y3 -> congruentAngles X1 X2 X3 Y1 Y2 Y3 ->
  congruentAngles A B C A' B' C'.
Proof.
intros n A B C X1 X2 X3 A' B' C' Y1 Y2 Y3 HX HY HC.
destruct (multA_distincts _ _ _ _ _ _ _ HX) as [HAB [HCB _]].
destruct (multA_distincts _ _ _ _ _ _ _ HY) as [HAB' [HCB' _]].
destruct (lea_total A B C A' B' C') as [HLe|HLe]; auto.
- apply (multA_lea_inj n A B C X1 X2 X3 A' B' C' Y1 Y2 Y3); assumption.
- apply conga_sym, (multA_lea_inj n A' B' C' Y1 Y2 Y3 A B C X1 X2 X3); try assumption.
  apply conga_sym, HC.
Qed.

Lemma angleDegrees_unique : forall k A B C A' B' C',
  angleDegrees k A B C -> angleDegrees k A' B' C' -> congruentAngles A B C A' B' C'.
Proof.
intros k A B C A' B' C' [_ [D [E [F [R1 [R2 [R3 [HR [HM HA]]]]]]]]]
       [_ [D' [E' [F' [R1' [R2' [R3' [HR' [HM' HA']]]]]]]]].
destruct (multA_distincts _ _ _ _ _ _ _ HM) as [_ [_ [HR12 HR32]]].
destruct (multA_distincts _ _ _ _ _ _ _ HM') as [_ [_ [HR12' HR32']]].
destruct (multA_distincts _ _ _ _ _ _ _ HA') as [_ [_ [HAB' HCB']]].
assert (HC : congruentAngles D E F D' E' F').
{ apply (multA_inj _ _ _ _ _ _ _ _ _ _ _ _ _ HM HM'), l11_16; auto. }
apply (multA_unique (k / Nat.gcd k 90) D E F); [assumption|].
apply conga2_multA__multA with D' E' F' A' B' C'; [assumption|apply conga_sym, HC|apply conga_refl; auto].
Qed.

(** ** The marks at k degrees, k < 180 *)

(** [chain_invariant] up to a straight angle, for the m-th part of a right
    angle. *)
Lemma chain_invariant_unit : forall m Z U B C (g : nat -> Tpoint),
  rightAngle U Z B -> U <> Z -> B <> Z -> sameSide Z U B C ->
  multA m U Z C U Z B -> g 0 = U -> g 1 = C ->
  (forall i, i + 2 <= 2 * m -> reflection (g (S (S i))) (g i) Z (g (S i))) ->
  forall j, S j < 2 * m ->
    multA (S j) U Z C U Z (g (S j)) /\ congruentAngles (g j) Z (g (S j)) U Z C /\
    sameSide Z U B (g (S j)) /\ (j <> 0 -> sameSide Z (g (S j)) U (g j)).
Proof.
intros m Z U B C g HPer HUZ HBZ HOSC HM90 Hg0 Hg1 Hg.
assert (Hm1 := multA_pos _ _ _ _ _ _ _ HM90).
assert (HNColC : ~ collinear Z U C) by (apply one_side_not_col124 with B, HOSC).
assert (HCZ : C <> Z) by (intro Heq; rewrite Heq in HNColC; apply HNColC; Col).
assert (HNOut : ~ onRay Z U C) by (intro HOut; apply out_col in HOut; apply HNColC; Col).
assert (HCU : C <> U) by (intro Heq; rewrite Heq in HNColC; apply HNColC; Col).
(* the sum with the next angle *)
assert (Hsum : forall i P, S i <= 2 * m -> multA i U Z C U Z P ->
          exists W1 W2 W3, sumAnglesProper U Z P U Z C W1 W2 W3).
{ intros i P Hi HMP; assert (Hi1 := multA_pos _ _ _ _ _ _ _ HMP).
  destruct (multA_multiples _ _ _ _ _ _ _ HM90 HPer (S i) ltac:(lia)) as [W1 [W2 [W3 HMW]]].
  destruct (multA_S_inv _ _ _ _ _ _ _ HMW Hi1) as [V1 [V2 [V3 [HMV HSV]]]].
  exists W1, W2, W3.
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
  destruct (Hsum (S j) b ltac:(lia) HMb) as [W1 [W2 [W3 HSW]]].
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
  assert (HMc : multA (S (S j)) U Z C U Z c) by (apply multA_S with U Z b; assumption).
  assert (HNColc : ~ collinear Z U c).
  { intro HCol; apply (multA_ncol m (S (S j)) U Z C U Z B U Z c Hj); try assumption; Col. }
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

(** An angle of k degrees gives a unit of G = gcd(k, 90) degrees, and the
    rays at G, 2 G, ... degrees from the ray [Z U] towards the side of [P]. *)
Theorem unit_rays : forall k A B C, k < 180 -> angleDegrees k A B C ->
  forall G m, Nat.gcd k 90 = G -> G * m = 90 -> forall Z U P, ~ collinear Z U P ->
  exists f : nat -> Tpoint, f 0 = U /\ (forall i, i <= 2 * m -> f i <> Z) /\ perpendicular Z U Z (f m) /\
    (forall i, i + 2 <= 2 * m -> equalLineAngles Z (f i) Z (f (S i)) Z (f (S i)) Z (f (S (S i)))) /\
    forall j, 1 <= j < 2 * m -> angleDegrees (G * j) U Z (f j) /\ sameSide Z U P (f j).
Proof.
intros k A0 B0 C0 Hk180 [Hk [D [E [F [R1 [R2 [R3 [HR [HM _]]]]]]]]] G m HGk HG Z U P HP.
rewrite HGk in HM.
assert (HG0 : G <> 0) by (intro; subst G; lia).
replace (90 / G) with m in HM by (rewrite <- HG, Nat.mul_comm; symmetry; apply Nat.div_mul; assumption).
assert (Hm1 := multA_pos _ _ _ _ _ _ _ HM).
destruct (multA_distincts _ _ _ _ _ _ _ HM) as [HDE [HFE [HR12 HR32]]].
assert (HZU : Z <> U) by (intro; subst; apply HP; Col).
destruct (ex_per_cong U Z Z P Z U (not_eq_sym HZU) HZU ltac:(Col) ltac:(intro; apply HP; Col)) as [B [HPer [HCong HOSB]]].
assert (HBZ : B <> Z) by (intro; subst B; apply HZU, cong_identity with Z; Cong).
apply l8_2 in HPer.
assert (HOSB' : sameSide Z U P B).
{ first [assumption|apply one_side_symmetry; assumption
        |apply invert_one_side; assumption|apply one_side_symmetry, invert_one_side; assumption]. }
assert (HNColD : ~ collinear D E F).
{ apply (multA_ncol m 1 D E F R1 R2 R3); [lia|assumption|assumption|apply multA_1, conga_refl; auto]. }
destruct (l11_15 D E F U Z P HNColD ltac:(intro; apply HP; Col)) as [C [HCC [HOSC _]]].
assert (HOSBC : sameSide Z U B C)
  by (apply one_side_transitivity with P; apply one_side_symmetry; assumption).
assert (HCZ : C <> Z) by (apply conga_distinct in HCC; intuition).
assert (HMC : multA m U Z C U Z B).
{ apply conga2_multA__multA with D E F R1 R2 R3; [assumption|assumption|apply l11_16; auto]. }
destruct (reflection_chain Z U C (2 * m)) as [g [Hg0 [Hg1 Hg]]].
assert (Hdist := reflection_chain_distincts Z g (2 * m) ltac:(rewrite Hg0; auto) ltac:(rewrite Hg1; auto) Hg).
assert (Hinv := chain_invariant_unit m Z U B C g HPer (not_eq_sym HZU) HBZ HOSBC HMC Hg0 Hg1 Hg).
exists g; split; [assumption|split; [exact Hdist|split; [|split]]].
- destruct m as [|m']; [lia|destruct (Hinv m' ltac:(lia)) as [HMm _]].
  apply perp_left_comm, per_perp; [auto|apply not_eq_sym, Hdist; lia|].
  apply l11_17 with U Z B; [assumption|exact (multA_unique _ _ _ _ _ _ _ _ _ _ HMC HMm)].
- intros i Hi; apply reflection__equalLineAngles; try (apply not_eq_sym, Hdist; lia).
  apply Hg; lia.
- intros j Hj; destruct j as [|j]; [lia|].
  destruct (Hinv j ltac:(lia)) as [HMj [_ [HOS _]]].
  split; [apply (multA_angleDegrees G m (S j) U Z C U Z B); [assumption|lia|assumption..]|].
  apply one_side_transitivity with B; assumption.
Qed.

(** ** Line angles of k degrees *)

Definition lineAngleDegrees (k : nat) A B C D : Prop :=
  1 <= k < 180 /\ exists V, orientedDegrees k PB PA V PC /\ equalLineAngles A B C D PA PB PA V.

End Line_angle_degrees.

Section Line_angle_degrees_euclidean.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Lemma equalLineAngles_out : forall A B C D O U V W,
  O <> U -> onRay O V W -> equalLineAngles A B C D O U O V -> equalLineAngles A B C D O U O W.
Proof.
intros A B C D O U V W HOU HOut H.
assert (HOut' := HOut); destruct HOut' as [HVO [HWO _]].
apply equalLineAngles_trans with O U O V; [assumption|].
apply equalLineAngles_antisym, equalLineAngles_parallel; [|assumption].
right; repeat split; auto; apply out_col in HOut; Col.
Qed.

Lemma PA_PB_PC_ncol : ~ collinear PA PB PC.
Proof. exact lower_dim. Qed.

(** The lines at k degrees are those of a ray at k degrees. *)
Lemma lineAngleDegrees_ray : forall k V, 1 <= k < 180 ->
  angleDegrees k PB PA V -> sameSide PA PB PC V ->
  forall A B C D, lineAngleDegrees k A B C D <-> equalLineAngles A B C D PA PB PA V.
Proof.
intros k W Hk HA HOS A B C D.
assert (HAB : PA <> PB) by (intro H; apply PA_PB_PC_ncol; rewrite H; Col).
split.
- intros [_ [V [[[_ [HV HOSV]]|[H _]] HE]]]; [|lia].
  apply equalLineAngles_out with V; [assumption| |assumption].
  apply conga_os__out with PB; [apply (angleDegrees_unique k); assumption|].
  apply invert_one_side, one_side_transitivity with PC; [apply one_side_symmetry, HOSV; lia|assumption].
- intro HE; split; [assumption|exists W; split; [|assumption]].
  left; split; [lia|split; [assumption|intros _; assumption]].
Qed.

Lemma lineAngleDegrees_of_angle : forall k, 1 <= k < 180 ->
  (exists A B C, angleDegrees k A B C) -> exists A B C D, lineAngleDegrees k A B C D.
Proof.
intros k Hk [A [B [C HA]]].
destruct (angleDegrees_place k A B C HA PB PA PC PA_PB_PC_ncol) as [V [W [HV [_ HS]]]].
destruct (HS ltac:(lia)) as [HOS _].
exists PA, PB, PA, V; apply (lineAngleDegrees_ray k V Hk HV HOS).
apply equalLineAngles_refl; [intro H; apply PA_PB_PC_ncol; rewrite H; Col|].
apply one_side_not_col124 in HOS; intro H; apply HOS; rewrite <- H; Col.
Qed.

(** Line angles of k degrees exist: for the multiples of 3, by the parallel
    postulate; for every k, by the first-order Dedekind axiom. *)
Corollary lineAngleDegrees_exist_3 : forall k, 1 <= k < 180 -> k mod 3 = 0 ->
  exists A B C D, lineAngleDegrees k A B C D.
Proof.
intros k Hk H3; apply lineAngleDegrees_of_angle; [assumption|].
apply angleDegrees_3; [lia|assumption].
Qed.

Corollary lineAngleDegrees_exist : first_order_dedekind -> forall k, 1 <= k < 180 ->
  exists A B C D, lineAngleDegrees k A B C D.
Proof.
intros Hded k Hk; apply lineAngleDegrees_of_angle; [assumption|].
apply angleDegrees_dedekind; [assumption|lia].
Qed.

End Line_angle_degrees_euclidean.
