(** * Bridges between the model of ADGlib and the predicates of GeoCoq

    For points of the Tarski plane, the equations between the terms of
    ADGlib (directions, angles, lengths, ratios, midpoints) are the
    predicates of GeoCoq (with [GeoCoq.Main.Annexes.line_angles_ratios]): parallelism,
    perpendicularity, equality of full angles, congruence, equality of ratios
    and midpoints.  The tactic [points] replaces the points of the model (the
    pairs of coordinates) by points of the Tarski plane. *)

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
From Stdlib Require Import NsatzTactic Ring Field Morphisms Setoid.

Local Open Scope FAScope.

Section ADGlib_bridges.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRing3 : ringF.
Add Field ADGlibField3 : fieldF.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation pt := (pt SS U1 U2 og).
Local Notation cx := (full_angles_coordinates.cx SS U1 U2 og).
Local Notation cy := (full_angles_coordinates.cy SS U1 U2 og).

#[export] Instance lift3_Proper R : Proper (eqF2 ==> eqF2 ==> eqF2 ==> iff) (lift3 SS U1 U2 og R).
Proof. intros p p' Hp q q' Hq r r' Hr; split; apply lift3_morphism; auto; symmetry; auto. Qed.

#[export] Instance lift4_Proper R :
  Proper (eqF2 ==> eqF2 ==> eqF2 ==> eqF2 ==> iff) (lift4 SS U1 U2 og R).
Proof. intros p p' Hp q q' Hq r r' Hr s s' Hs; split; apply lift4_morphism; auto; symmetry; auto. Qed.

#[export] Instance lift6_Proper R :
  Proper (eqF2 ==> eqF2 ==> eqF2 ==> eqF2 ==> eqF2 ==> eqF2 ==> iff) (lift6 SS U1 U2 og R).
Proof.
intros p p' Hp q q' Hq r r' Hr s s' Hs t t' Ht u u' Hu; split; apply lift6_morphism; auto;
  symmetry; auto.
Qed.

(** ** Points *)

Lemma pt_eq_iff : forall A B, eqF2 (pt A) (pt B) <-> A = B.
Proof. intros A B; split; [apply pt_eq|intro; subst; reflexivity]. Qed.

Lemma pt_neq_iff : forall A B, ~ eqF2 (pt A) (pt B) <-> A <> B.
Proof. intros A B; rewrite pt_eq_iff; tauto. Qed.

Lemma sq2_pt : forall A B, sq2 (sub2 (pt A) (pt B)) =F= sqn SS U1 U2 og A B.
Proof. intros; reflexivity. Qed.

Lemma sq2_pt_nz : forall A B, A <> B -> ~ sq2 (sub2 (pt A) (pt B)) =F= 0.
Proof. intros A B H; rewrite sq2_pt; apply (neq_sqn SS U1 U2 og), H. Qed.

Lemma sq2_pt_eq0 : forall A B, sq2 (sub2 (pt A) (pt B)) =F= 0 -> A = B.
Proof.
intros A B H; destruct (eq_dec_points A B) as [|HAB]; [assumption|].
exfalso; apply (sq2_pt_nz A B HAB), H.
Qed.

(** ** Lines *)

Lemma colM_pt : forall A B C, colM (pt A) (pt B) (pt C) <-> collinear A B C.
Proof. intros A B C; rewrite (collinear_fcross SS U1 U2 og); reflexivity. Qed.

Lemma onM_pt : forall A B C, onM (pt C) (lineM (pt A) (pt B)) <-> A <> B /\ collinear A B C.
Proof. intros A B C; unfold onM, lineM; simpl; rewrite pt_neq_iff, colM_pt; reflexivity. Qed.

Lemma eqML_pt : forall A B C D, A <> B -> C <> D ->
  (eqML (lineM (pt A) (pt B)) (lineM (pt C) (pt D)) <-> collinear A B C /\ collinear A B D).
Proof.
intros A B C D HAB HCD; unfold eqML, lineM; simpl; rewrite !pt_eq_iff, !colM_pt; tauto.
Qed.

(** ** Directions *)

Lemma dirn_pt : forall A B, A <> B ->
  eqF2 (nrm (dirnM (lineM (pt A) (pt B)))) (vx SS U1 U2 og A B, vy SS U1 U2 og A B).
Proof. intros A B H; apply nrm_id, sq2_pt_nz, H. Qed.

Lemma dirn_pt_deg : forall A, eqF2 (nrm (dirnM (lineM (pt A) (pt A)))) (1, 0).
Proof. intro A; apply nrm_zero; unfold dirnM, sub2, sq2, lineM; simpl; ring. Qed.

Lemma dirn_parallel : forall A B C D, A <> B -> C <> D ->
  (eqProj (dirnM (lineM (pt A) (pt B))) (dirnM (lineM (pt C) (pt D))) <-> parallel A B C D).
Proof.
intros A B C D HAB HCD; unfold eqProj; rewrite (dirn_pt A B HAB), (dirn_pt C D HCD).
rewrite (parallel_fcross SS U1 U2 og); unfold full_angles_coordinates.fcross, cr2; simpl; tauto.
Qed.

Lemma rotM_nrm : forall u, ~ sq2 u =F= 0 -> eqF2 (nrm (rotM u)) (- snd u, fst u).
Proof.
intros u Hu; rewrite (nrm_id _ (rotM_nz u)); unfold rotM; rewrite (nrm_id _ Hu); reflexivity.
Qed.

Lemma dirn_perpendicular : forall A B C D, A <> B -> C <> D ->
  (eqProj (dirnM (lineM (pt A) (pt B))) (rotM (dirnM (lineM (pt C) (pt D)))) <->
   perpendicular A B C D).
Proof.
intros A B C D HAB HCD; unfold eqProj.
rewrite (dirn_pt A B HAB), (rotM_nrm _ (sq2_pt_nz C D HCD)).
rewrite (perpendicular_fdot SS U1 U2 og); unfold full_angles_coordinates.fdot, dotF, cr2, dirnM, lineM, sub2; simpl.
split; [intro H; split; [assumption|split; [assumption|]]|intros [_ [_ H]]];
  unfold vx, vy in *; [setoid_replace ((cx B - cx A) * (cx D - cx C) + (cy B - cy A) * (cy D - cy C))
    with ((cx B - cx A) * (cx D - cx C) - (cy B - cy A) * - (cy D - cy C)) by ring; exact H|].
setoid_replace ((cx B - cx A) * (cx D - cx C) - (cy B - cy A) * - (cy D - cy C))
  with ((cx B - cx A) * (cx D - cx C) + (cy B - cy A) * (cy D - cy C)) by ring; exact H.
Qed.

(** ** Full angles *)

Lemma eqProj_falM : forall u v w t,
  eqProj (falM u v) (falM w t) <->
  dt2 (nrm u) (nrm v) * cr2 (nrm w) (nrm t) =F= cr2 (nrm u) (nrm v) * dt2 (nrm w) (nrm t).
Proof.
intros u v w t; unfold eqProj; rewrite (nrm_id _ (falM_nz u v)), (nrm_id _ (falM_nz w t)).
unfold falM, cr2 at 1; simpl; split; intro H; nsatz.
Qed.

Lemma fal_equalLineAngles : forall A B C D E F G H,
  A <> B -> C <> D -> E <> F -> G <> H ->
  (eqProj (falM (dirnM (lineM (pt A) (pt B))) (dirnM (lineM (pt C) (pt D))))
          (falM (dirnM (lineM (pt E) (pt F))) (dirnM (lineM (pt G) (pt H)))) <->
   equalLineAngles A B C D E F G H).
Proof.
intros A B C D E F G H HAB HCD HEF HGH.
rewrite eqProj_falM, (dirn_pt A B HAB), (dirn_pt C D HCD), (dirn_pt E F HEF), (dirn_pt G H HGH).
rewrite (equalLineAngles_FA SS U1 U2 og); unfold FA, FAeqF, dotF, crossF, dt2, cr2; simpl.
tauto.
Qed.

(** ** Numbers *)

Lemma emb_inj : forall a b, eqMN (emb a) (emb b) <-> a =F= b.
Proof.
intros a b; split; [|intro H; rewrite H; reflexivity].
destruct (eq_dec_F a 0) as [Ha|Ha]; destruct (eq_dec_F b 0) as [Hb|Hb].
- intros _; rewrite Ha, Hb; reflexivity.
- rewrite (emb_zero a Ha), (emb_nz b Hb); intros [_ H]; exfalso; apply oneF_neq0, H.
- rewrite (emb_nz a Ha), (emb_zero b Hb); intros [_ H]; exfalso; apply oneF_neq0; rewrite H;
    reflexivity.
- rewrite (emb_nz a Ha), (emb_nz b Hb); intros [H _]; rewrite 2 nval_id in H; auto.
Qed.

Lemma lengthM_pt : forall A B, eqF2 (lengthM (pt A) (pt B)) (emb (nP SS U1 U2 og A B)).
Proof. intros; reflexivity. Qed.

Lemma length_congruent : forall A B C D,
  eqMN (lengthM (pt A) (pt B)) (lengthM (pt C) (pt D)) <-> congruent A B C D.
Proof.
intros A B C D; rewrite 2 lengthM_pt, emb_inj; split; [|apply nP_cong].
intro H; apply (cong_d2 SS U1 U2 og); rewrite <- 2 nP_sq, H; reflexivity.
Qed.

Lemma nP_nz : forall A B, A <> B -> ~ nP SS U1 U2 og A B =F= 0.
Proof. intros A B H; apply posF_neq0, nP_pos, H. Qed.

Lemma divF_neq0 : forall a b, ~ a =F= 0 -> ~ b =F= 0 -> ~ a / b =F= 0.
Proof.
intros a b Ha Hb H; apply Ha; setoid_replace a with (a / b * b) by (field; exact Hb).
rewrite H; ring.
Qed.

Lemma ratioM_pair : forall a b, ~ a =F= 0 -> ~ b =F= 0 -> eqMN (ratioM (a, 0) (b, 0)) (a / b, 0).
Proof.
intros a b Ha Hb; unfold ratioM; split; [|simpl; ring].
rewrite nval_timesM, nval_reciprocalM, (nval_id (a, 0) Ha), (nval_id (b, 0) Hb).
rewrite (nval_id (a / b, 0)); [simpl; field; exact Hb|apply divF_neq0; assumption].
Qed.

Lemma ratio_lengths : forall A B C D, A <> B -> C <> D ->
  eqMN (ratioM (lengthM (pt A) (pt B)) (lengthM (pt C) (pt D)))
       (nP SS U1 U2 og A B / nP SS U1 U2 og C D, 0).
Proof.
intros A B C D HAB HCD; rewrite 2 lengthM_pt, (emb_nz _ (nP_nz A B HAB)),
  (emb_nz _ (nP_nz C D HCD)); apply ratioM_pair; apply nP_nz; assumption.
Qed.

Lemma ratio_equalRatios : forall A B C D E F G H,
  A <> B -> C <> D -> E <> F -> G <> H ->
  (eqMN (ratioM (lengthM (pt A) (pt B)) (lengthM (pt C) (pt D)))
        (ratioM (lengthM (pt E) (pt F)) (lengthM (pt G) (pt H))) <->
   equalRatios A B C D E F G H).
Proof.
intros A B C D E F G H HAB HCD HEF HGH.
rewrite (ratio_lengths A B C D HAB HCD), (ratio_lengths E F G H HEF HGH).
rewrite (equalRatios_ER SS U1 U2 og); unfold ER, eqMN; simpl.
assert (N1 := nP_nz A B HAB); assert (N2 := nP_nz C D HCD).
assert (N3 := nP_nz E F HEF); assert (N4 := nP_nz G H HGH).
rewrite 2 nval_id; [|apply divF_neq0; assumption|apply divF_neq0; assumption].
simpl; rewrite <- 4 nP_sq; split.
- intros [Hr _]; split; [assumption|split; [assumption|]].
  assert (Hr' : nP SS U1 U2 og A B * nP SS U1 U2 og G H =F= nP SS U1 U2 og C D * nP SS U1 U2 og E F).
    { setoid_replace (nP SS U1 U2 og A B * nP SS U1 U2 og G H)
        with (nP SS U1 U2 og A B / nP SS U1 U2 og C D * (nP SS U1 U2 og C D * nP SS U1 U2 og G H))
        by (field; assumption).
      rewrite Hr; field; assumption. }
  setoid_replace (nP SS U1 U2 og A B * nP SS U1 U2 og A B * (nP SS U1 U2 og G H * nP SS U1 U2 og G H))
    with ((nP SS U1 U2 og A B * nP SS U1 U2 og G H) * (nP SS U1 U2 og A B * nP SS U1 U2 og G H)) by ring.
  rewrite Hr'; ring.
- intros [_ [_ Hr]]; split; [|reflexivity].
  assert (Hr' : nP SS U1 U2 og A B * nP SS U1 U2 og G H =F= nP SS U1 U2 og C D * nP SS U1 U2 og E F).
    {
    apply sqrt_unique; try (apply nonnegF_mul; apply pythF_nonneg).
    setoid_replace (nP SS U1 U2 og A B * nP SS U1 U2 og G H * (nP SS U1 U2 og A B * nP SS U1 U2 og G H))
      with (nP SS U1 U2 og A B * nP SS U1 U2 og A B * (nP SS U1 U2 og G H * nP SS U1 U2 og G H)) by ring.
    rewrite Hr; ring.
    }
  setoid_replace (nP SS U1 U2 og A B / nP SS U1 U2 og C D)
    with (nP SS U1 U2 og A B * nP SS U1 U2 og G H / (nP SS U1 U2 og C D * nP SS U1 U2 og G H))
    by (field; split; assumption).
  rewrite Hr'; field; split; assumption.
Qed.

(** ** Midpoints *)

Lemma half_eq : forall x y, x * (1 + 1) - y =F= 0 -> x =F= y / (1 + 1).
Proof.
intros x y H; assert (Hy : y =F= x * (1 + 1)) by nsatz.
rewrite Hy; field; exact neq20.
Qed.

Lemma midM_pt : forall M A B, eqF2 (pt M) (midM (pt A) (pt B)) <-> midpoint M A B.
Proof.
intros M A B; rewrite (characterization_of_midpoint_F SS U1 U2 og A B M).
unfold eqF2, midM, pt, full_angles_coordinates.cx, full_angles_coordinates.cy; simpl.
destruct (coordinates_of_point_F SS U1 U2 og A) as [[Ax Ay] HA].
destruct (coordinates_of_point_F SS U1 U2 og B) as [[Bx By] HB].
destruct (coordinates_of_point_F SS U1 U2 og M) as [[Mx My] HM]; simpl.
assert (NU := neq20); unfold TwoF in *.
split; intros [H1 H2]; split.
- rewrite H1; field; exact NU.
- rewrite H2; field; exact NU.
- apply half_eq, H1.
- apply half_eq, H2.
Qed.

End ADGlib_bridges.

(** Replace the points of the model by points of the Tarski plane: for every
    hypothesis [p : Point], choose A with coordinates p and rewrite p into
    [pt A]. *)
Ltac points SS U1 U2 og :=
  repeat match goal with
    | p : ADGlib.ADGlib_signature.Point |- _ =>
        let A := fresh "A" in
        let HA := fresh "HA" in
        destruct (at_exists SS U1 U2 og p) as [A HA];
        unfold atM in HA; symmetry in HA;
        repeat match goal with H : context[p] |- _ =>
                 match H with HA => fail 1 | _ => rewrite HA in H end end;
        rewrite ?HA; clear HA; clear p
  end.
