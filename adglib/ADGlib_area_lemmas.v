(** * Lemmas for the axioms of ADGlib_area_method.ax

    Numbers (negation, products), signed ratios and lengths in the model.
    The signed ratio AB / CD is k exactly when C <> D and AB = k CD
    ([sr_enc], [sr_dec]). *)

Require Import ADGlib.ADGlib_tactics.
Require Import ADGlib.ADGlib_lemmas.

Local Open Scope FAScope.

Section ADGlib_area_lemmas.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRingA : ringF.
Add Field ADGlibFieldA : fieldF.

(** ** Numbers *)

Lemma emb_eqMN : forall a b, a =F= b -> eqMN (emb a) (emb b).
Proof. intros a b H; rewrite H; reflexivity. Qed.

Lemma twoF_neq1 : ~ 1 + 1 =F= 1.
Proof. intro H; apply oneF_neq0; setoid_replace 1 with (1 + 1 - 1) by ring; rewrite H; ring. Qed.

Lemma emb_snd_0 : forall a, ~ a =F= 0 -> snd (emb a) =F= 0.
Proof. intros a Ha; apply ifzeroF_nonzero, Ha. Qed.

Lemma emb_snd_1 : forall a, a =F= 0 -> snd (emb a) =F= 1.
Proof. intros a Ha; apply ifzeroF_zero, Ha. Qed.

Lemma nonzero_emb : forall a, ~ a =F= 0 -> nonzeroM (emb a).
Proof. intros a Ha; apply emb_snd_0, Ha. Qed.

Lemma emb_nonzero : forall a, nonzeroM (emb a) -> ~ a =F= 0.
Proof.
intros a H Ha; unfold nonzeroM in H; rewrite (emb_snd_1 a Ha) in H; apply oneF_neq0, H.
Qed.

Lemma negate_negate_M : forall X, eqMN (negateM (negateM X)) X.
Proof.
intro X; split; [|reflexivity].
rewrite 2 nval_negateM; unfold negateM; cbn [snd].
destruct (eq_dec_F (snd X) 0) as [H|H];
  [rewrite !(ifzeroF_zero (snd X)) by exact H|rewrite !(ifzeroF_nonzero (snd X)) by exact H];
  ring.
Qed.

Lemma negate_emb : forall a, eqMN (negateM (emb a)) (emb (- a)).
Proof.
intro a; destruct (eq_dec_F a 0) as [Ha|Ha].
- rewrite (emb_zero a Ha), (emb_zero (- a)) by (rewrite Ha; ring).
  split; [|reflexivity]; rewrite nval_negateM; cbn [snd].
  rewrite ifzeroF_nonzero by apply oneF_neq0; reflexivity.
- rewrite (emb_nz a Ha), (emb_nz (- a)) by (apply oppF_neq0', Ha).
  split; [|cbn; ring]; rewrite nval_negateM; cbn [snd].
  rewrite ifzeroF_zero by reflexivity.
  rewrite (nval_id (a, 0) Ha), (nval_id (- a, 0)) by (apply oppF_neq0', Ha); reflexivity.
Qed.

Lemma times_emb : forall a b, ~ a =F= 0 -> ~ b =F= 0 ->
  eqMN (timesM (emb a) (emb b)) (emb (a * b)).
Proof.
intros a b Ha Hb; rewrite (emb_nz a Ha), (emb_nz b Hb), (emb_nz (a * b)) by (apply mulF_neq0; assumption).
split; [|cbn; ring]; rewrite nval_timesM, (nval_id (a, 0) Ha), (nval_id (b, 0) Hb).
rewrite (nval_id (a * b, 0)) by (apply mulF_neq0; assumption); reflexivity.
Qed.

Lemma recip_emb : forall a, ~ a =F= 0 -> eqMN (reciprocalM (emb a)) (emb (1 / a)).
Proof.
intros a Ha; rewrite (emb_nz a Ha), (emb_nz (1 / a)) by (apply invF_neq0, Ha).
split; [|cbn; ring]; rewrite nval_reciprocalM, (nval_id (a, 0) Ha).
rewrite (nval_id (1 / a, 0)) by (apply invF_neq0, Ha); reflexivity.
Qed.

Lemma divF_neq0' : forall a b, ~ a =F= 0 -> ~ b =F= 0 -> ~ a / b =F= 0.
Proof.
intros a b Ha Hb H; apply Ha; setoid_replace a with (a / b * b) by (field; exact Hb).
rewrite H; ring.
Qed.

Lemma ratio_emb : forall a b, ~ a =F= 0 -> ~ b =F= 0 ->
  eqMN (ratioM (emb a) (emb b)) (emb (a / b)).
Proof.
intros a b Ha Hb; unfold ratioM; rewrite (recip_emb b Hb), (times_emb a (1 / b) Ha)
  by (apply invF_neq0, Hb).
setoid_replace (a * (1 / b)) with (a / b) by (field; exact Hb); reflexivity.
Qed.

Lemma times_negate_left_M : forall X Y, nonzeroM X -> nonzeroM Y ->
  eqMN (timesM (negateM X) Y) (negateM (timesM X Y)).
Proof.
intros X Y HX HY; unfold nonzeroM in *; split.
- rewrite nval_timesM, 2 nval_negateM, nval_timesM; unfold timesM; cbn [snd].
  rewrite ifzeroF_zero by exact HX; rewrite ifzeroF_zero by (rewrite HX, HY; ring); ring.
- unfold timesM, negateM; cbn [snd]; reflexivity.
Qed.

Lemma times_negate_right_M : forall X Y, nonzeroM X -> nonzeroM Y ->
  eqMN (timesM X (negateM Y)) (negateM (timesM X Y)).
Proof.
intros X Y HX HY; unfold nonzeroM in *; split.
- rewrite nval_timesM, 2 nval_negateM, nval_timesM; unfold timesM; cbn [snd].
  rewrite ifzeroF_zero by exact HY; rewrite ifzeroF_zero by (rewrite HX, HY; ring); ring.
- unfold timesM, negateM; cbn [snd]; reflexivity.
Qed.

Lemma nonzero_negate_M : forall X, nonzeroM X -> nonzeroM (negateM X).
Proof. intros X H; exact H. Qed.

Lemma nonzero_ratio_M : forall X Y, nonzeroM X -> nonzeroM Y -> nonzeroM (ratioM X Y).
Proof. intros X Y HX HY; unfold nonzeroM, ratioM, timesM, reciprocalM in *; cbn; rewrite HX, HY; ring. Qed.

Lemma nonzero_times_M : forall X Y, nonzeroM X -> nonzeroM Y -> nonzeroM (timesM X Y).
Proof. intros X Y HX HY; unfold nonzeroM, timesM in *; cbn; rewrite HX, HY; ring. Qed.

Lemma ratio_negate_left_M : forall X Y, nonzeroM X -> nonzeroM Y ->
  eqMN (ratioM (negateM X) Y) (negateM (ratioM X Y)).
Proof.
intros X Y HX HY; unfold ratioM; apply times_negate_left_M; [exact HX|].
unfold nonzeroM, reciprocalM in *; cbn; rewrite HY; ring.
Qed.

Lemma ratio_negate_right_M : forall X Y, nonzeroM X -> nonzeroM Y ->
  eqMN (ratioM X (negateM Y)) (negateM (ratioM X Y)).
Proof.
intros X Y HX HY; unfold nonzeroM in *; split.
- unfold ratioM; rewrite nval_negateM, 2 nval_timesM, 2 nval_reciprocalM, nval_negateM.
  unfold timesM, reciprocalM; cbn [snd].
  rewrite ifzeroF_zero by exact HY; rewrite ifzeroF_zero by (rewrite HX, HY; ring).
  assert (HnY := nval_nz Y); field; split; [exact HnY|apply oppF_neq0', HnY].
- unfold ratioM, timesM, reciprocalM, negateM; cbn [snd]; ring.
Qed.

Lemma ratio_mul_negate_M : forall X Y Z, nonzeroM X -> nonzeroM Y -> nonzeroM Z ->
  eqMN (timesM (negateM (ratioM X Y)) (negateM (ratioM Y Z))) (ratioM X Z).
Proof.
intros X Y Z HX HY HZ; unfold nonzeroM in *; split.
- unfold ratioM; rewrite nval_timesM, 2 nval_negateM, !nval_timesM, !nval_reciprocalM.
  unfold timesM, reciprocalM; cbn [snd].
  rewrite 2 ifzeroF_zero by (rewrite ?HX, ?HY, ?HZ; ring).
  assert (HnY := nval_nz Y); assert (HnZ := nval_nz Z); field; split; assumption.
- unfold ratioM, timesM, reciprocalM, negateM; cbn [snd]; ring.
Qed.

(** ** Signed ratios *)

Lemma sr_junk : forall a b c d, ~ cr2 (sub2 a b) (sub2 c d) =F= 0 ->
  eqF2 (signed_ratioM a b c d) (1, 1 + 1).
Proof.
intros a b c d H; unfold signed_ratioM; split; cbn [fst snd];
  apply ifzeroF_nonzero, H.
Qed.

Lemma sr_enc : forall a b c d, cr2 (sub2 a b) (sub2 c d) =F= 0 -> ~ sq2 (sub2 c d) =F= 0 ->
  eqMN (signed_ratioM a b c d) (emb (dt2 (sub2 a b) (sub2 c d) / sq2 (sub2 c d))).
Proof.
intros a b c d Hc Hs; apply eqMN_eqF2; unfold signed_ratioM, emb; split; cbn [fst snd];
  rewrite (ifzeroF_zero (cr2 _ _)) by exact Hc; rewrite (ifzeroF_nonzero (sq2 _)) by exact Hs;
  [reflexivity|].
destruct (eq_dec_F (dt2 (sub2 a b) (sub2 c d)) 0) as [H|H].
- rewrite (ifzeroF_zero _ _ _ H), (ifzeroF_zero (_ / _)) by (rewrite H; field; exact Hs);
  reflexivity.
- rewrite (ifzeroF_nonzero _ _ _ H), (ifzeroF_nonzero (_ / _)) by (apply divF_neq0'; assumption);
  reflexivity.
Qed.

Lemma sr_enc_k : forall a b c d k, ~ sq2 (sub2 c d) =F= 0 ->
  fst (sub2 a b) =F= k * fst (sub2 c d) -> snd (sub2 a b) =F= k * snd (sub2 c d) ->
  eqMN (signed_ratioM a b c d) (emb k).
Proof.
intros a b c d k Hs H1 H2.
assert (Hc : cr2 (sub2 a b) (sub2 c d) =F= 0) by (unfold cr2; rewrite H1, H2; ring).
rewrite (sr_enc a b c d Hc Hs); apply emb_eqMN.
unfold dt2; rewrite H1, H2; unfold sq2 in *; field; exact Hs.
Qed.

Lemma sr_dec : forall a b c d k, ~ sq2 (sub2 c d) =F= 0 ->
  eqMN (signed_ratioM a b c d) (emb k) ->
  fst (sub2 a b) =F= k * fst (sub2 c d) /\ snd (sub2 a b) =F= k * snd (sub2 c d).
Proof.
intros a b c d k Hs H.
destruct (eq_dec_F (cr2 (sub2 a b) (sub2 c d)) 0) as [Hc|Hc].
- rewrite (sr_enc a b c d Hc Hs), emb_inj in H.
  assert (Hc' : cr2 (sub2 c d) (sub2 a b) =F= 0) by (revert Hc; unfold cr2; intro; nsatz).
  destruct (cr2_scale _ _ Hs Hc') as [E1 E2].
  assert (Ed : dt2 (sub2 c d) (sub2 a b) =F= dt2 (sub2 a b) (sub2 c d)) by (unfold dt2; ring).
  rewrite Ed, H in E1, E2; split; assumption.
- exfalso; rewrite (sr_junk a b c d Hc) in H; destruct H as [_ H]; cbn [snd] in H.
  destruct (eq_dec_F k 0) as [Hk|Hk].
  + rewrite (emb_snd_1 k Hk) in H; apply twoF_neq1, H.
  + rewrite (emb_snd_0 k Hk) in H; apply neq20, H.
Qed.

End ADGlib_area_lemmas.

Section ADGlib_area_points.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRingA2 : ringF.
Add Field ADGlibFieldA2 : fieldF.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation cx := (full_angles_coordinates.cx SS U1 U2 og).
Local Notation cy := (full_angles_coordinates.cy SS U1 U2 og).
Local Notation pt := (ADGlib_model.pt SS U1 U2 og).
Local Notation nP := (nP SS U1 U2 og).

Lemma sr_pt_enc : forall A B C D k, C <> D ->
  cx B - cx A =F= k * (cx D - cx C) -> cy B - cy A =F= k * (cy D - cy C) ->
  eqMN (signed_ratioM (pt A) (pt B) (pt C) (pt D)) (emb k).
Proof.
intros A B C D k HCD H1 H2; apply sr_enc_k; [apply (sq2_pt_nz SS U1 U2 og), HCD|exact H1|exact H2].
Qed.

Lemma sr_pt_dec : forall A B C D k, C <> D ->
  eqMN (signed_ratioM (pt A) (pt B) (pt C) (pt D)) (emb k) ->
  cx B - cx A =F= k * (cx D - cx C) /\ cy B - cy A =F= k * (cy D - cy C).
Proof.
intros A B C D k HCD H; apply sr_dec in H; [exact H|apply (sq2_pt_nz SS U1 U2 og), HCD].
Qed.

(** A signed ratio of parallel (or null) vectors is a number. *)
Lemma sr_pt_val : forall A B C D, C <> D ->
  crossF (cx B - cx A) (cy B - cy A) (cx D - cx C) (cy D - cy C) =F= 0 ->
  exists k, cx B - cx A =F= k * (cx D - cx C) /\ cy B - cy A =F= k * (cy D - cy C) /\
    eqMN (signed_ratioM (pt A) (pt B) (pt C) (pt D)) (emb k).
Proof.
intros A B C D HCD Hc.
assert (Hs := sq2_pt_nz SS U1 U2 og C D HCD).
assert (Hc' : cr2 (sub2 (pt A) (pt B)) (sub2 (pt C) (pt D)) =F= 0) by exact Hc.
exists (dt2 (sub2 (pt A) (pt B)) (sub2 (pt C) (pt D)) / sq2 (sub2 (pt C) (pt D))).
assert (He := sr_enc _ _ _ _ Hc' Hs).
destruct (sr_dec _ _ _ _ _ Hs He) as [E1 E2].
split; [exact E1|split; [exact E2|exact He]].
Qed.

(** The length of a multiple of a vector. *)
Lemma nP_scale : forall A B C D t, NonnegF t ->
  cx B - cx A =F= t * (cx D - cx C) -> cy B - cy A =F= t * (cy D - cy C) ->
  nP A B =F= t * nP C D.
Proof.
intros A B C D t Ht H1 H2; apply sqrt_unique;
  [apply pythF_nonneg|apply nonnegF_mul; [exact Ht|apply pythF_nonneg]|].
setoid_replace (t * nP C D * (t * nP C D)) with (t * t * (nP C D * nP C D)) by ring.
rewrite 2 nP_sq; unfold d2, sqnF; rewrite H1, H2; ring.
Qed.

Lemma length_emb : forall A B, eqF2 (lengthM (pt A) (pt B)) (emb (nP A B)).
Proof. intros; reflexivity. Qed.

Lemma ratio_lengths_emb : forall A B C D, A <> B -> C <> D ->
  eqMN (ratioM (lengthM (pt A) (pt B)) (lengthM (pt C) (pt D))) (emb (nP A B / nP C D)).
Proof.
intros A B C D HAB HCD; rewrite 2 length_emb.
apply ratio_emb; apply (nP_nz SS U1 U2 og); assumption.
Qed.

(** The signed ratio of parallel vectors is the ratio of their lengths, or
    its opposite, according to the sign of their dot product. *)
Lemma sr_ratio_aux : forall A B C D, C <> D ->
  crossF (cx B - cx A) (cy B - cy A) (cx D - cx C) (cy D - cy C) =F= 0 ->
  exists k, eqMN (signed_ratioM (pt A) (pt B) (pt C) (pt D)) (emb k) /\
    dotF (cx B - cx A) (cy B - cy A) (cx D - cx C) (cy D - cy C) =F=
      k * d2 SS U1 U2 og C D /\
    cx B - cx A =F= k * (cx D - cx C) /\ cy B - cy A =F= k * (cy D - cy C).
Proof.
intros A B C D HCD Hc.
destruct (sr_pt_val A B C D HCD Hc) as [k [H1 [H2 Hk]]].
exists k; split; [exact Hk|split; [|split; assumption]].
unfold dotF, d2, sqnF; rewrite H1, H2; ring.
Qed.

Lemma sr_ratio_pos : forall A B C D, C <> D ->
  crossF (cx B - cx A) (cy B - cy A) (cx D - cx C) (cy D - cy C) =F= 0 ->
  PosF (dotF (cx B - cx A) (cy B - cy A) (cx D - cx C) (cy D - cy C)) ->
  eqMN (signed_ratioM (pt A) (pt B) (pt C) (pt D))
       (ratioM (lengthM (pt A) (pt B)) (lengthM (pt C) (pt D))).
Proof.
intros A B C D HCD Hc Hp.
destruct (sr_ratio_aux A B C D HCD Hc) as [k [Hk [Hd [H1 H2]]]].
assert (HnCD := nP_nz SS U1 U2 og C D HCD).
assert (Hkp : PosF k).
  { apply (posF_cancel _ (d2 SS U1 U2 og C D)); [rewrite <- Hd; exact Hp|].
    apply (d2_pos SS U1 U2 og), HCD. }
assert (HAB : A <> B) by (intro; subst; apply (posF_neq0 _ Hp); unfold dotF; ring).
rewrite Hk, (ratio_lengths_emb A B C D HAB HCD), (nP_scale A B C D k) by first [right; assumption|assumption].
apply emb_eqMN; field; exact HnCD.
Qed.

Lemma sr_ratio_neg : forall A B C D, C <> D ->
  crossF (cx B - cx A) (cy B - cy A) (cx D - cx C) (cy D - cy C) =F= 0 ->
  PosF (- dotF (cx B - cx A) (cy B - cy A) (cx D - cx C) (cy D - cy C)) ->
  eqMN (signed_ratioM (pt A) (pt B) (pt C) (pt D))
       (negateM (ratioM (lengthM (pt A) (pt B)) (lengthM (pt C) (pt D)))).
Proof.
intros A B C D HCD Hc Hp.
destruct (sr_ratio_aux A B C D HCD Hc) as [k [Hk [Hd [H1 H2]]]].
assert (HnCD := nP_nz SS U1 U2 og C D HCD).
assert (Hkp : PosF (- k)).
  { apply (posF_cancel _ (d2 SS U1 U2 og C D)); [|apply (d2_pos SS U1 U2 og), HCD].
    setoid_replace (- k * d2 SS U1 U2 og C D) with (- (k * d2 SS U1 U2 og C D)) by ring.
    rewrite <- Hd; exact Hp. }
assert (HAB : A <> B) by (intro; subst; apply (posF_neq0 _ Hp); unfold dotF; ring).
rewrite Hk, (ratio_lengths_emb A B C D HAB HCD).
assert (E : nP A B =F= - k * nP C D).
  { rewrite (nP_sym SS U1 U2 og A B); apply nP_scale; [right; assumption|nsatz|nsatz]. }
rewrite E, negate_emb; apply emb_eqMN; field; exact HnCD.
Qed.

(** The coordinates of the midpoint. *)
Lemma midpoint_coords : forall M A B, midpoint M A B ->
  cx A + cx B =F= (1 + 1) * cx M /\ cy A + cy B =F= (1 + 1) * cy M.
Proof.
intros M A B H; apply (midM_pt SS U1 U2 og) in H; destruct H as [H1 H2].
unfold midM, ADGlib_model.pt in H1, H2; cbn [fst snd] in H1, H2.
split; [rewrite H1|rewrite H2]; field; apply neq20.
Qed.

Lemma coords_midpoint : forall M A B,
  cx A + cx B =F= (1 + 1) * cx M -> cy A + cy B =F= (1 + 1) * cy M -> midpoint M A B.
Proof.
intros M A B H1 H2; apply (midM_pt SS U1 U2 og); split; unfold midM, ADGlib_model.pt; cbn [fst snd];
  [rewrite H1|rewrite H2]; field; apply neq20.
Qed.

End ADGlib_area_points.
