(** * Signed ratios in the model of ADGlib

    The signed ratio AB / CD of ADGlib is the number k such that the vector
    AB is k times the vector CD (C <> D).  In the Tarski plane:
    - [signedRatio A B C D =N= one] is [EqV A B C D], the vectors AB and CD
      are equal ([srone_iff]);
    - [signedRatio A B C D =N= r_2_1] is
      [exists P, EqV A P C D /\ midpoint P A B], AB is twice CD
      ([srtwo_iff]);
    - for O, A, B collinear and O, C, D collinear,
      [signedRatio O A O B =N= signedRatio O C O D] is
      [equalRatios O A O B O C O D /\ (betweenNonStrict A O B <-> betweenNonStrict C O D)]:
      the same ratio of lengths, and the same sign ([sreq_iff]). *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import GeoCoq.Main.Annexes.ordered_field_coordinates.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import ADGlib.ADGlib_field.
Require Import ADGlib.ADGlib_model.
Require Import ADGlib.ADGlib_bridges.
Require Import GeoCoq.Main.Annexes.orientation_coordinates.
Require Import GeoCoq.Main.Annexes.full_angles_theorems.
From Stdlib Require Import NsatzTactic Ring Field Morphisms Setoid.

Local Open Scope FAScope.

Section ADGlib_signed_model.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRingS : ringF.
Add Field ADGlibFieldS : fieldF.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation pt := (pt SS U1 U2 og).
Local Notation cx := (full_angles_coordinates.cx SS U1 U2 og).
Local Notation cy := (full_angles_coordinates.cy SS U1 U2 og).

Lemma midpoint_coords : forall M A B, midpoint M A B ->
  cx M * (1 + 1) =F= cx A + cx B /\ cy M * (1 + 1) =F= cy A + cy B.
Proof.
intros M A B H; apply (midM_pt SS U1 U2 og) in H; destruct H as [Hx Hy].
unfold midM, pt in Hx, Hy; simpl in Hx, Hy.
assert (N := neq20); unfold TwoF in N.
split; [rewrite Hx|rewrite Hy]; field; assumption.
Qed.

Lemma coords_midpoint : forall M A B,
  cx M * (1 + 1) =F= cx A + cx B -> cy M * (1 + 1) =F= cy A + cy B -> midpoint M A B.
Proof.
intros M A B Hx Hy; apply (midM_pt SS U1 U2 og).
assert (N := neq20); unfold TwoF in N.
unfold midM, pt; split; simpl; [rewrite <- Hx|rewrite <- Hy]; field; assumption.
Qed.

(** Equal vectors *)
Lemma eqv_coords : forall A B C D,
  EqV A B C D <-> (cx B - cx A =F= cx D - cx C /\ cy B - cy A =F= cy D - cy C).
Proof.
intros A B C D; split.
- intros [[_ [M [H1 H2]]]|[-> ->]]; [|split; ring].
  destruct (midpoint_coords M A D H1) as [H1x H1y].
  destruct (midpoint_coords M B C H2) as [H2x H2y].
  split; nsatz.
- intros [Hx Hy].
  destruct (eq_dec_points A D) as [HAD|HAD]; destruct (eq_dec_points B C) as [HBC|HBC].
  + subst D C; right.
    assert (HAB : A = B).
    { apply (pt_eq SS U1 U2 og); unfold pt; assert (N := neq20); unfold TwoF in N.
      assert (H0x : cx B - cx A =F= 0).
      { setoid_replace (cx B - cx A) with (((cx B - cx A) - (cx A - cx B)) / (1 + 1))
          by (field; assumption).
        rewrite Hx; field; assumption. }
      assert (H0y : cy B - cy A =F= 0).
      { setoid_replace (cy B - cy A) with (((cy B - cy A) - (cy A - cy B)) / (1 + 1))
          by (field; assumption).
        rewrite Hy; field; assumption. }
      split; simpl; nsatz. }
    subst B; split; reflexivity.
  + left; split; [right; assumption|].
    destruct (midpoint_existence A D) as [M HM]; exists M; split; [assumption|].
    destruct (midpoint_coords M A D HM) as [Hmx Hmy].
    apply coords_midpoint; [rewrite Hmx|rewrite Hmy]; nsatz.
  + left; split; [left; assumption|].
    destruct (midpoint_existence A D) as [M HM]; exists M; split; [assumption|].
    destruct (midpoint_coords M A D HM) as [Hmx Hmy].
    apply coords_midpoint; [rewrite Hmx|rewrite Hmy]; nsatz.
  + left; split; [left; assumption|].
    destruct (midpoint_existence A D) as [M HM]; exists M; split; [assumption|].
    destruct (midpoint_coords M A D HM) as [Hmx Hmy].
    apply coords_midpoint; [rewrite Hmx|rewrite Hmy]; nsatz.
Qed.

(** The signed ratio AB / CD is k (k <> 0): the vector AB is k CD. *)
Lemma sr_value : forall A B C D k, C <> D -> ~ k =F= 0 ->
  (eqMN (signed_ratioM (pt A) (pt B) (pt C) (pt D)) (k, 0) <->
   (cx B - cx A =F= k * (cx D - cx C) /\ cy B - cy A =F= k * (cy D - cy C))).
Proof.
intros A B C D k HCD Hk.
assert (Hv := sq2_pt_nz SS U1 U2 og C D HCD).
assert (N2 := neq20); unfold TwoF in N2.
unfold signed_ratioM, eqMN, sub2, cr2, dt2, sq2 in *; unfold pt in *; simpl in *.
set (a := cx B - cx A) in *; set (b := cy B - cy A) in *;
set (c := cx D - cx C) in *; set (d := cy D - cy C) in *.
rewrite (nval_id (k, 0) Hk); simpl.
repeat rewrite (ifzeroF_nonzero (c * c + d * d) _ _ Hv).
split.
- intros [H1 H2].
  destruct (eq_dec_F (a * d - b * c) 0) as [Hc|Hc];
    [|rewrite (ifzeroF_nonzero _ _ _ Hc) in H2; contradiction].
  repeat rewrite (ifzeroF_zero _ _ _ Hc) in H1; repeat rewrite (ifzeroF_zero _ _ _ Hc) in H2.
  destruct (eq_dec_F (a * c + b * d) 0) as [Hd|Hd];
    [rewrite (ifzeroF_zero _ _ _ Hd) in H2; exfalso; apply oneF_neq0, H2|].
  rewrite nval_id in H1; [simpl in H1|simpl; apply divF_neq0; assumption].
  assert (Hdot : a * c + b * d =F= k * (c * c + d * d))
    by (rewrite <- H1; field; assumption).
  split.
  + setoid_replace a with (((a * c + b * d) * c + (a * d - b * c) * d) / (c * c + d * d))
      by (field; assumption).
    rewrite Hdot, Hc; field; assumption.
  + setoid_replace b with (((a * c + b * d) * d - (a * d - b * c) * c) / (c * c + d * d))
      by (field; assumption).
    rewrite Hdot, Hc; field; assumption.
- intros [Ha Hb].
  assert (Hc : a * d - b * c =F= 0) by (rewrite Ha, Hb; ring).
  assert (Hdot : a * c + b * d =F= k * (c * c + d * d)) by (rewrite Ha, Hb; ring).
  assert (Hd : ~ a * c + b * d =F= 0) by (rewrite Hdot; apply mulF_neq0; assumption).
  repeat rewrite (ifzeroF_zero _ _ _ Hc); repeat rewrite (ifzeroF_nonzero _ _ _ Hd).
  rewrite nval_id; [simpl|simpl; apply divF_neq0; assumption].
  split; [rewrite Hdot; field; assumption|reflexivity].
Qed.

Lemma srone_iff : forall A B C D, C <> D ->
  (eqMN (signed_ratioM (pt A) (pt B) (pt C) (pt D)) oneM <-> EqV A B C D).
Proof.
intros A B C D HCD; unfold oneM; rewrite (sr_value A B C D 1 HCD oneF_neq0), eqv_coords.
split; intros [H1 H2]; split; [rewrite H1|rewrite H2|rewrite <- H1|rewrite <- H2]; ring.
Qed.

Lemma srtwo_iff : forall A B C D, C <> D ->
  (eqMN (signed_ratioM (pt A) (pt B) (pt C) (pt D)) (1 + 1, 0) <->
   exists P, EqV A P C D /\ midpoint P A B).
Proof.
intros A B C D HCD; assert (N2 := neq20); unfold TwoF in N2.
rewrite (sr_value A B C D (1 + 1) HCD N2); split.
- intros [Hx Hy].
  destruct (at_exists SS U1 U2 og (cx A + (cx D - cx C), cy A + (cy D - cy C))) as [P [HPx HPy]].
  unfold pt in HPx, HPy; simpl in HPx, HPy.
  exists P; split.
  + apply eqv_coords; split; [rewrite HPx|rewrite HPy]; ring.
  + apply coords_midpoint; [rewrite HPx|rewrite HPy]; nsatz.
- intros [P [HV HM]]; apply eqv_coords in HV; destruct HV as [Hx Hy].
  destruct (midpoint_coords P A B HM) as [Hmx Hmy]; split; nsatz.
Qed.

(** ** Two signed ratios on lines through a point *)

Local Notation nP := (orientation_coordinates.nP SS U1 U2 og).

Lemma col_scale : forall O A B, collinear O B A -> O <> B ->
  exists k, cx A - cx O =F= k * (cx B - cx O) /\ cy A - cy O =F= k * (cy B - cy O).
Proof.
intros O A B HCol HOB.
apply (colM_pt SS U1 U2 og) in HCol; assert (Hv := sq2_pt_nz SS U1 U2 og O B HOB).
unfold colM, cr2, sq2, sub2, pt in HCol, Hv; simpl in HCol, Hv.
exists (((cx A - cx O) * (cx B - cx O) + (cy A - cy O) * (cy B - cy O)) /
        ((cx B - cx O) * (cx B - cx O) + (cy B - cy O) * (cy B - cy O))).
split.
- setoid_replace (cx A - cx O) with
    ((((cx A - cx O) * (cx B - cx O) + (cy A - cy O) * (cy B - cy O)) * (cx B - cx O) -
      ((cx B - cx O) * (cy A - cy O) - (cy B - cy O) * (cx A - cx O)) * (cy B - cy O)) /
     ((cx B - cx O) * (cx B - cx O) + (cy B - cy O) * (cy B - cy O))) at 1 by (field; assumption).
  rewrite HCol; field; assumption.
- setoid_replace (cy A - cy O) with
    ((((cx A - cx O) * (cx B - cx O) + (cy A - cy O) * (cy B - cy O)) * (cy B - cy O) +
      ((cx B - cx O) * (cy A - cy O) - (cy B - cy O) * (cx A - cx O)) * (cx B - cx O)) /
     ((cx B - cx O) * (cx B - cx O) + (cy B - cy O) * (cy B - cy O))) at 1 by (field; assumption).
  rewrite HCol; field; assumption.
Qed.

Lemma scale_nz : forall O A B k, O <> A ->
  cx A - cx O =F= k * (cx B - cx O) -> cy A - cy O =F= k * (cy B - cy O) -> ~ k =F= 0.
Proof.
intros O A B k HOA Hx Hy Hk; apply HOA, (pt_eq SS U1 U2 og); unfold pt; split; simpl.
- symmetry; apply subF__eq0; rewrite Hx, Hk; ring.
- symmetry; apply subF__eq0; rewrite Hy, Hk; ring.
Qed.

(** O is between A and B iff k < 0. *)
Lemma bet_scale : forall O A B k, O <> B -> ~ k =F= 0 ->
  cx A - cx O =F= k * (cx B - cx O) -> cy A - cy O =F= k * (cy B - cy O) ->
  (betweenNonStrict A O B <-> PosF (- k)).
Proof.
intros O A B k HOB Hk Hx Hy.
assert (Hv := sq2_pt_nz SS U1 U2 og O B HOB); unfold sq2, sub2, pt in Hv; simpl in Hv.
split.
- intro HBet; destruct (bet_coords SS U1 U2 og A O B HBet) as [t [Ht0 [Ht1 [Htx Hty]]]].
  (* t (1 - k) = - k *)
  assert (E : (t * (1 - k) + k) * ((cx B - cx O) * (cx B - cx O) + (cy B - cy O) * (cy B - cy O)) =F= 0)
    by nsatz.
  destruct (Fmult_integral _ _ E) as [E1|E1]; [|contradiction].
  assert (Ht : t * (1 - k) =F= - k)
    by (setoid_replace (- k) with (t * (1 - k) - (t * (1 - k) + k)) by ring; rewrite E1; ring).
  destruct Ht1 as [Ht1|Ht1].
  + exfalso; apply oneF_neq0; nsatz.
  + destruct Ht0 as [Ht0|Ht0].
    * exfalso; apply Hk; nsatz.
    * setoid_replace (- k) with (t * (1 - k)) by (rewrite Ht; reflexivity).
      assert (H1k : PosF (1 - k)).
      { assert (N1t : ~ 1 - t =F= 0) by (apply posF_neq0, Ht1).
        assert (E2 : (1 - t) * (1 - k) =F= 1).
        { setoid_replace ((1 - t) * (1 - k)) with (1 - k - t * (1 - k)) by ring; rewrite Ht; ring. }
        setoid_replace (1 - k) with (((1 - t) * (1 - k)) / (1 - t)) by (field; assumption).
        rewrite E2; apply posF_inv, Ht1. }
      apply posF_mul; assumption.
- intro Hk'.
  assert (H1k : PosF (1 - k)) by (setoid_replace (1 - k) with (1 + - k) by ring;
                                  apply posF_add; [apply posF_one|assumption]).
  assert (H1k0 : ~ 1 - k =F= 0) by (apply posF_neq0, H1k).
  apply (coords_bet SS U1 U2 og A O B (- k / (1 - k))).
  + right; setoid_replace (- k / (1 - k)) with (- k * (1 / (1 - k))) by (field; assumption).
    apply posF_mul; [assumption|apply posF_inv, H1k].
  + right; setoid_replace (1 - - k / (1 - k)) with (1 / (1 - k)) by (field; assumption).
    apply posF_inv, H1k.
  + apply subF__eq0; setoid_replace (cx B - cx A) with ((cx B - cx O) - (cx A - cx O)) by ring.
    setoid_replace (cx O - cx A) with (- (cx A - cx O)) by ring.
    rewrite Hx; field; assumption.
  + apply subF__eq0; setoid_replace (cy B - cy A) with ((cy B - cy O) - (cy A - cy O)) by ring.
    setoid_replace (cy O - cy A) with (- (cy A - cy O)) by ring.
    rewrite Hy; field; assumption.
Qed.

(** The ratio of lengths OA / OB is |k|. *)
Lemma nP_scale : forall O A B k,
  cx A - cx O =F= k * (cx B - cx O) -> cy A - cy O =F= k * (cy B - cy O) ->
  nP O A * nP O A =F= k * k * (nP O B * nP O B).
Proof.
intros O A B k Hx Hy; rewrite 2 (nP_sq SS U1 U2 og); unfold d2, sqnF.
rewrite Hx, Hy; ring.
Qed.

Lemma sreq_iff : forall O A B C D,
  collinear O B A -> collinear O D C -> O <> A -> O <> B -> O <> C -> O <> D ->
  (eqMN (signed_ratioM (pt O) (pt A) (pt O) (pt B)) (signed_ratioM (pt O) (pt C) (pt O) (pt D)) <->
   equalRatios O A O B O C O D /\ (betweenNonStrict A O B <-> betweenNonStrict C O D)).
Proof.
intros O A B C D HC1 HC2 HOA HOB HOC HOD.
destruct (col_scale O A B HC1 HOB) as [k1 [H1x H1y]].
destruct (col_scale O C D HC2 HOD) as [k2 [H2x H2y]].
assert (Hk1 := scale_nz O A B k1 HOA H1x H1y); assert (Hk2 := scale_nz O C D k2 HOC H2x H2y).
rewrite (proj2 (sr_value O A O B k1 HOB Hk1) (conj H1x H1y)).
rewrite (proj2 (sr_value O C O D k2 HOD Hk2) (conj H2x H2y)).
rewrite (bet_scale O A B k1 HOB Hk1 H1x H1y), (bet_scale O C D k2 HOD Hk2 H2x H2y).
rewrite <- (ratio_equalRatios SS U1 U2 og O A O B O C O D HOA HOB HOC HOD).
rewrite (ratio_lengths SS U1 U2 og O A O B HOA HOB), (ratio_lengths SS U1 U2 og O C O D HOC HOD).
assert (NA := nP_nz SS U1 U2 og O A HOA); assert (NB := nP_nz SS U1 U2 og O B HOB).
assert (NC := nP_nz SS U1 U2 og O C HOC); assert (ND := nP_nz SS U1 U2 og O D HOD).
assert (HA := nP_scale O A B k1 H1x H1y); assert (HC := nP_scale O C D k2 H2x H2y).
unfold eqMN; rewrite (nval_id (k1, 0) Hk1), (nval_id (k2, 0) Hk2); simpl.
rewrite 2 nval_id; simpl; try (apply divF_neq0; assumption).
(* the ratios of lengths are |k1| and |k2| *)
assert (R1 : nP O A / nP O B * (nP O A / nP O B) =F= k1 * k1).
{ setoid_replace (nP O A / nP O B * (nP O A / nP O B)) with (nP O A * nP O A / (nP O B * nP O B))
    by (field; assumption).
  rewrite HA; field; assumption. }
assert (R2 : nP O C / nP O D * (nP O C / nP O D) =F= k2 * k2).
{ setoid_replace (nP O C / nP O D * (nP O C / nP O D)) with (nP O C * nP O C / (nP O D * nP O D))
    by (field; assumption).
  rewrite HC; field; assumption. }
assert (Hr : nP O A / nP O B =F= nP O C / nP O D <-> k1 * k1 =F= k2 * k2).
{ split; intro H.
  - rewrite <- R1, <- R2, H; reflexivity.
  - apply sqrt_unique.
    + right; setoid_replace (nP O A / nP O B) with (nP O A * (1 / nP O B)) by (field; assumption).
      apply posF_mul; [apply nP_pos, HOA|apply posF_inv, nP_pos, HOB].
    + right; setoid_replace (nP O C / nP O D) with (nP O C * (1 / nP O D)) by (field; assumption).
      apply posF_mul; [apply nP_pos, HOC|apply posF_inv, nP_pos, HOD].
    + rewrite R1, R2; exact H. }
rewrite Hr; split.
- intros [H _]; split; [split; [rewrite H; reflexivity|reflexivity]|].
  rewrite H; tauto.
- intros [[H _] Hs]; split; [|reflexivity].
  assert (H0 : (k1 - k2) * (k1 + k2) =F= 0) by (setoid_replace ((k1 - k2) * (k1 + k2))
    with (k1 * k1 - k2 * k2) by ring; rewrite H; ring).
  destruct (Fmult_integral _ _ H0) as [H1|H1]; [apply subF__eq0, H1|exfalso].
  assert (Hk : k1 =F= - k2) by (apply subF__eq0; rewrite <- H1; ring).
  destruct (posF_trichotomy k1) as [Hz|[Hp|Hn]]; [contradiction| |].
  + apply (posF_asym k1 Hp); apply Hs; setoid_replace (- k2) with k1 by (rewrite Hk; ring); assumption.
  + apply (posF_asym k1); [|assumption].
    setoid_replace k1 with (- k2) by assumption; apply Hs, Hn.
Qed.

End ADGlib_signed_model.
