(** * The golden triangle exists in every Tarski plane (no continuity)

    [golden_triangle]: there are A, B, C, D, with ABC not collinear,
    AB = AC, D on the segment AC, and AD = BD = BC.  (The angle at A is then
    36 degrees, see [ADGlib_angle_degrees.v].)

    The proof takes an orthonormal grid and the points of coordinates
    A = (0, 0), B = (8, 0), C = (2 + 2 s, 2 p), D = (4, (s - 1) p), where
    s = sqrt(1 + 2^2) = sqrt 5 and p = sqrt((s - 1)^2 + 2^2) = sqrt(10 - 2 s):
    both are hypotenuses, so they exist in every Tarski plane, without any
    continuity axiom (the field of coordinates is Pythagorean). *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import GeoCoq.Main.Annexes.ordered_field_coordinates.
Require Import GeoCoq.Main.Annexes.full_angles_theorems.
Require Import GeoCoq.Main.Annexes.orientation_coordinates.
Require Import ADGlib.ADGlib_model.
From Stdlib Require Import NsatzTactic Ring Field.

Local Open Scope FAScope.

Section Golden.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring GoldenRing : ringF.
Add Field GoldenField : fieldF.

Lemma golden_triangle : exists A B C D,
  ~ collinear A B C /\ congruent A B A C /\ congruent A D B D /\ congruent A D B C /\
  betweenNonStrict A D C /\ A <> D /\ D <> C.
Proof.
destruct exists_grid_spec as [SS [U1 [U2 og]]].
set (two := 1 + 1).
assert (Htwo : PosF two) by (apply posF_add; apply posF_one).
assert (Htwo0 : ~ two =F= 0) by (apply posF_neq0, Htwo).
set (s := PythF 1 two).
assert (Hs : s * s =F= 1 * 1 + two * two) by apply pythF_sq.
set (p := PythF (s - 1) two).
assert (Hp : p * p =F= (s - 1) * (s - 1) + two * two) by apply pythF_sq.
(* s > 1, s < 3, p > 0 *)
assert (Hs1 : PosF (s - 1)).
{ assert (H : PosF ((s - 1) * (1 + s))).
  { setoid_replace ((s - 1) * (1 + s)) with (two * two) by (unfold two in *; nsatz).
    apply posF_mul; assumption. }
  destruct (posF_mul_cases _ _ H) as [[H1 _]|[_ H2]]; [assumption|].
  exfalso; apply (posF_asym (1 + s)); [|assumption].
  apply posF_nonneg_add; [apply posF_one|apply pythF_nonneg]. }
assert (Hs3 : PosF (1 + two - s)).
{ assert (H : PosF ((1 + two - s) * (1 + two + s))).
  { setoid_replace ((1 + two - s) * (1 + two + s)) with (two * two) by (unfold two in *; nsatz).
    apply posF_mul; assumption. }
  destruct (posF_mul_cases _ _ H) as [[H1 _]|[_ H2]]; [assumption|].
  exfalso; apply (posF_asym (1 + two + s)); [|assumption].
  apply posF_nonneg_add; [apply posF_add; [apply posF_one|assumption]|apply pythF_nonneg]. }
assert (Hp0 : ~ p =F= 0).
{ apply posF_neq0, pythF_pos; apply posF_neq0.
  setoid_replace ((s - 1) * (s - 1) + two * two) with (two * two + (s - 1) * (s - 1)) by ring.
  apply posF_nonneg_add; [apply posF_mul; assumption|apply nonnegF_square]. }
(* the points *)
destruct (at_exists SS U1 U2 og (0, 0)) as [A [HAx HAy]].
destruct (at_exists SS U1 U2 og (two * two * two, 0)) as [B [HBx HBy]].
destruct (at_exists SS U1 U2 og (two + two * s, two * p)) as [C [HCx HCy]].
destruct (at_exists SS U1 U2 og (two * two, (s - 1) * p)) as [D [HDx HDy]].
unfold pt in *; simpl in HAx, HAy, HBx, HBy, HCx, HCy, HDx, HDy.
exists A, B, C, D; split; [|split; [|split; [|split; [|split; [|split]]]]].
- intro HCol; apply (col_crossP SS U1 U2 og) in HCol; unfold crossP, crossF in HCol.
  rewrite HAx, HAy, HBx, HBy, HCx, HCy in HCol.
  apply Hp0; apply (cancelF (two * two * two * two)); [|setoid_replace (two * two * two * two * p) with
    ((two * two * two - 0) * (two * p - 0) - (0 - 0) * (two + two * s - 0)) by ring; rewrite HCol; ring].
  apply posF_neq0; repeat apply posF_mul; assumption.
- apply (cong_d2 SS U1 U2 og); unfold d2, sqnF.
  rewrite HAx, HAy, HBx, HBy, HCx, HCy; unfold two in *; nsatz.
- apply (cong_d2 SS U1 U2 og); unfold d2, sqnF.
  rewrite HAx, HAy, HBx, HBy, HDx, HDy; unfold two; ring.
- apply (cong_d2 SS U1 U2 og); unfold d2, sqnF.
  rewrite HAx, HAy, HBx, HBy, HCx, HCy, HDx, HDy; apply subF__eq0.
  transitivity ((p * p - ((s - 1) * (s - 1) + two * two)) * ((s - 1) * (s - 1) - two * two) +
                (s * s - (1 * 1 + two * two)) * (s * s - two * two * s + (two * two * two - 1)));
    [unfold two; ring|].
  rewrite Hp, Hs; ring.
- apply (coords_bet SS U1 U2 og A D C ((s - 1) / two)).
  + right; setoid_replace ((s - 1) / two) with ((s - 1) * (1 / two)) by (field; assumption).
    apply posF_mul; [assumption|apply posF_inv, Htwo].
  + right; setoid_replace (1 - (s - 1) / two) with ((1 + two - s) * (1 / two)) by (field; assumption).
    apply posF_mul; [assumption|apply posF_inv, Htwo].
  + rewrite HAx, HCx, HDx.
    setoid_replace ((s - 1) / two * (two + two * s - 0)) with ((s - 1) * (1 + s)) by (field; assumption).
    unfold two in *; nsatz.
  + rewrite HAy, HCy, HDy; field; assumption.
- intro HAD; rewrite HAD in HAx; rewrite HAx in HDx.
  apply (posF_neq0 (two * two)); [apply posF_mul; assumption|rewrite <- HDx; reflexivity].
- intro HDC; rewrite HDC in HDx; rewrite HDx in HCx.
  assert (H4 : ~ two * two =F= 0) by (apply posF_neq0, posF_mul; assumption).
  apply (neqO_mul_neqO _ _ H4 H4); unfold two in *; nsatz.
Qed.

End Golden.
