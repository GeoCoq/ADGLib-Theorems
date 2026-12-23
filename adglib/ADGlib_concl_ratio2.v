(** * The conclusion (AB / AO)^2 = 2 in the model, in the predicates of GeoCoq

    In the model of ADGlib built from an orthonormal grid ([ADGlib_model.v]),
    the equation [times (ratio (length A B) (length A O))
    (ratio (length A B) (length A O)) =N= r_2_1] says AB^2 = 2 AO^2: AB is
    the diagonal of the square with side AO, that is AB = OP for every point
    P such that the angle PAO is right and AP = AO. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import GeoCoq.Main.Annexes.ordered_field_coordinates.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import GeoCoq.Main.Annexes.full_angles.
Require Import GeoCoq.Main.Annexes.full_angles_theorems.
Require Import GeoCoq.Main.Annexes.ratios.
Require Import GeoCoq.Main.Annexes.orientation_coordinates.
Require Import ADGlib.ADGlib_field.
Require Import ADGlib.ADGlib_model.
Require Import ADGlib.ADGlib_bridges.
From Stdlib Require Import NsatzTactic Ring Field Morphisms Setoid.

Local Open Scope FAScope.

Section ADGlib_concl_ratio2.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRingR2 : ringF.
Add Field ADGlibFieldR2 : fieldF.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation pt := (pt SS U1 U2 og).
Local Notation nP := (nP SS U1 U2 og).
Local Notation d2 := (d2 SS U1 U2 og).

Lemma two_neq0 : ~ (1 + 1) =F= 0.
Proof. apply posF_neq0, two_pos. Qed.

(** If the angle PAO is right, OP^2 = AP^2 + AO^2 (Pythagoras). *)
Lemma d2_rightAngle : forall P A O, A <> O -> P <> A -> rightAngle P A O ->
  d2 O P =F= d2 A P + d2 A O.
Proof.
intros P A O HAO HPA HPer.
destruct (proj1 (perpendicular_fdot SS U1 U2 og P A A O)
  (per_perp P A O HPA HAO HPer)) as [_ [_ Hd]].
setoid_replace (d2 O P) with (d2 A P + d2 A O + (1 + 1) * fdot SS U1 U2 og P A A O)
  by (unfold d2, fdot, dotF, sqnF, vx, vy; ring).
rewrite Hd; ring.
Qed.

Lemma ratio_sq2_concl : forall A B O, A <> O ->
  eqMN (timesM (ratioM (lengthM (pt A) (pt B)) (lengthM (pt A) (pt O)))
               (ratioM (lengthM (pt A) (pt B)) (lengthM (pt A) (pt O))))
       (1 + 1, 0) ->
  forall P, rightAngle P A O -> congruent A P A O -> congruent A B O P.
Proof.
intros A B O HAO H P HPer HC.
assert (HPA : P <> A).
  { intro; subst P; apply HAO, (cong_reverse_identity A A O HC). }
assert (NAO := nP_nz SS U1 U2 og A O HAO).
destruct (eq_dec_points A B) as [HAB|HAB].
- (* AB = 0: the equation does not hold. *)
  exfalso; subst B; apply two_neq0.
  assert (H0 : nP A A =F= 0).
    { apply (sqrt_unique (nP A A) 0); [apply pythF_nonneg|left; reflexivity|].
      rewrite nP_sq; unfold d2, sqnF; ring. }
  assert (L1 : eqMN (lengthM (pt A) (pt A)) (1, 1)).
    { rewrite <- (emb_zero _ H0); apply eqMN_eqF2, lengthM_pt. }
  assert (L2 : eqMN (lengthM (pt A) (pt O)) (nP A O, 0)).
    { rewrite <- (emb_nz _ NAO); apply eqMN_eqF2, lengthM_pt. }
  rewrite L1, L2 in H.
  destruct H as [_ H]; simpl in H; rewrite <- H; ring.
- rewrite (ratio_lengths SS U1 U2 og A B A O HAB HAO) in H.
  assert (NAB := nP_nz SS U1 U2 og A B HAB).
  assert (Nr := divF_neq0 _ _ NAB NAO).
  destruct H as [H _]; rewrite nval_timesM, (nval_id (_, 0) Nr) in H.
  rewrite (nval_id (1 + 1, 0) two_neq0) in H; simpl in H.
  (* AB^2 = 2 AO^2 *)
  assert (H2 : nP A B * nP A B =F= (1 + 1) * (nP A O * nP A O)).
    { rewrite <- H; field; exact NAO. }
  apply (cong_d2 SS U1 U2 og).
  rewrite (d2_rightAngle P A O HAO HPA HPer).
  rewrite <- (nP_sq SS U1 U2 og A B), H2, (nP_sq SS U1 U2 og A O).
  apply (cong_d2 SS U1 U2 og) in HC; rewrite HC; ring.
Qed.

End ADGlib_concl_ratio2.
