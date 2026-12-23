(** * Conclusions with a sum of full angles

    In the model of ADGlib ([ADGlib_model.v]), a conclusion
    [fullAngle P1 P2 P3 P4 =A= plus (fullAngle Q1 Q2 Q3 Q4) (fullAngle R1 R2 R3 R4)]
    is an equality of directed angles of lines modulo 180 degrees.  It is
    stated in GeoCoq without the sum: for every line [X Y] such that the
    angle from [Q3 Q4] to [X Y] is the angle from [R1 R2] to [R3 R4], the
    angle from [P1 P2] to [P3 P4] is the angle from [Q1 Q2] to [X Y]. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import ADGlib.ADGlib_field.
Require Import ADGlib.ADGlib_model.
Require Import ADGlib.ADGlib_bridges.
From Stdlib Require Import Ring Field Morphisms Setoid.

Section ADGlib_concl_anglesum.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRingCA : ringF.

(** Chasles: the sum of the angles from u to v and from v to w is the
    angle from u to w. *)
Lemma plusM_falM_chasles : forall u v w,
  eqProj (plusM (falM u v) (falM v w)) (falM u w).
Proof.
intros u v w; unfold eqProj.
rewrite (nrm_id _ (plusM_nz (falM u v) (falM v w))), (nrm_id _ (falM_nz u w)).
destruct (nrm_id _ (falM_nz u v)) as [Ha Hb].
destruct (nrm_id _ (falM_nz v w)) as [Hc Hd].
unfold plusM, cmul, cr2; simpl; rewrite Ha, Hb, Hc, Hd.
unfold falM, dt2, cr2; simpl; ring.
Qed.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation pt := (pt SS U1 U2 og).
Local Notation dl A B := (dirnM (lineM (pt A) (pt B))).

Lemma fal_plus_concl : forall P1 P2 P3 P4 Q1 Q2 Q3 Q4 R1 R2 R3 R4,
  P1 <> P2 -> P3 <> P4 -> Q1 <> Q2 -> Q3 <> Q4 -> R1 <> R2 -> R3 <> R4 ->
  eqProj (falM (dl P1 P2) (dl P3 P4))
         (plusM (falM (dl Q1 Q2) (dl Q3 Q4)) (falM (dl R1 R2) (dl R3 R4))) ->
  forall X Y, X <> Y ->
  equalLineAngles Q3 Q4 X Y R1 R2 R3 R4 ->
  equalLineAngles P1 P2 P3 P4 Q1 Q2 X Y.
Proof.
intros P1 P2 P3 P4 Q1 Q2 Q3 Q4 R1 R2 R3 R4 H12 H34 HQ12 HQ34 HR12 HR34 Hm X Y HXY HR.
apply (fal_equalLineAngles SS U1 U2 og _ _ _ _ _ _ _ _ H12 H34 HQ12 HXY).
apply (proj2 (fal_equalLineAngles SS U1 U2 og _ _ _ _ _ _ _ _ HQ34 HXY HR12 HR34)) in HR.
rewrite Hm, <- HR; apply plusM_falM_chasles.
Qed.

End ADGlib_concl_anglesum.
