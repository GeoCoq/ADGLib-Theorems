(** * The algebra of directions, angles and numbers in the model of ADGlib

    Directions and angles are nonzero vectors up to a factor (after the
    normalization [nrm]); numbers form a group.  These lemmas give the
    axioms of ADGlib about [rot], [fullAngleLines], [plus], [inverse],
    [ratio], [times], [reciprocal] and [negate]. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import ADGlib.ADGlib_field.
Require Import ADGlib.ADGlib_model.
From Stdlib Require Import NsatzTactic Ring Field Morphisms Setoid.

Local Open Scope FAScope.

Section ADGlib_algebra.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRing4 : ringF.
Add Field ADGlibField4 : fieldF.

(** ** Directions and angles *)

#[export] Instance cmul_morphism : Proper (eqF2 ==> eqF2 ==> eqF2) cmul.
Proof.
intros [a b] [a' b'] [H1 H2] [c d] [c' d'] [H3 H4]; unfold cmul; split; cbn [fst snd] in *;
  rewrite H1, H2, H3, H4; reflexivity.
Qed.

Lemma eqProj_cr2 : forall u v,
  eqProj u v <-> cr2 (nrm u) (nrm v) =F= 0.
Proof. intros; reflexivity. Qed.

(** The equality of two angles between directions, on the normalized
    vectors. *)
Lemma eqProj_falM_FA : forall X Y Z W,
  eqProj (falM X Y) (falM Z W) <->
  FAeqF (fst (nrm X)) (snd (nrm X)) (fst (nrm Y)) (snd (nrm Y))
        (fst (nrm Z)) (snd (nrm Z)) (fst (nrm W)) (snd (nrm W)).
Proof.
intros X Y Z W; unfold eqProj; rewrite (nrm_id _ (falM_nz X Y)), (nrm_id _ (falM_nz Z W)).
unfold falM, FAeqF, dotF, crossF, dt2, cr2; simpl; split; intro H; nsatz.
Qed.

Lemma nrm_sqn : forall X, ~ sqnF (fst (nrm X)) (snd (nrm X)) =F= 0.
Proof. intro X; apply (nrm_nz X). Qed.

Lemma rotM_nrm' : forall X, eqF2 (nrm (rotM X)) (- snd (nrm X), fst (nrm X)).
Proof. intro X; rewrite (nrm_id _ (rotM_nz X)); reflexivity. Qed.

Ltac nrms :=
  repeat match goal with
    | |- context[nrm (rotM ?X)] => rewrite (rotM_nrm' X)
    | |- context[nrm (falM ?X ?Y)] => rewrite (nrm_id _ (falM_nz X Y))
    | |- context[nrm (plusM ?X ?Y)] => rewrite (nrm_id _ (plusM_nz X Y))
    | |- context[nrm (inverseM ?X)] => rewrite (nrm_id _ (inverseM_nz X))
    | |- context[nrm (cmul (nrm ?X) (nrm ?Y))] => rewrite (nrm_id _ (plusM_nz X Y))
    | |- context[nrm (fst (nrm ?X), - snd (nrm ?X))] => rewrite (nrm_id _ (inverseM_nz X))
  end.

Lemma deg0_nrm : eqF2 (nrm deg0M) deg0M.
Proof. apply nrm_id; unfold sq2, deg0M; simpl; setoid_replace (1 * 1 + 0 * 0) with 1 by ring; apply oneF_neq0. Qed.

Lemma deg90_nrm : eqF2 (nrm deg90M) deg90M.
Proof. apply nrm_id; unfold sq2, deg90M; simpl; setoid_replace (0 * 0 + 1 * 1) with 1 by ring; apply oneF_neq0. Qed.

Ltac alg_proj := unfold eqProj; nrms;
  do 3 (try unfold plusM; nrms; try unfold inverseM; nrms); unfold falM; nrms; unfold cmul; rewrite ?deg0_nrm, ?deg90_nrm; unfold rotM;
  unfold cr2, dt2, deg0M, deg90M; cbn [fst snd].

Lemma rot_rot_M : forall X, eqProj (rotM (rotM X)) X.
Proof. intro X; alg_proj; ring. Qed.

Lemma fal_antisym_M : forall X Y, eqProj (falM Y X) (inverseM (falM X Y)).
Proof. intros; alg_proj; ring. Qed.

Lemma fal_self_M : forall X, eqProj (falM X X) deg0M.
Proof. intros; alg_proj; ring. Qed.

Lemma fal_rot_M : forall X, eqProj (falM X (rotM X)) deg90M.
Proof. intros; alg_proj; ring. Qed.

Lemma fal_rot_rot_M : forall X Y, eqProj (falM (rotM X) (rotM Y)) (falM X Y).
Proof. intros; alg_proj; ring. Qed.

Lemma fal_add_M : forall X Y Z, eqProj (plusM (falM X Y) (falM Y Z)) (falM X Z).
Proof. intros; alg_proj; ring. Qed.

Lemma fal_zero_M : forall X Y, eqProj (falM X Y) deg0M -> eqProj X Y.
Proof. intros X Y; alg_proj; intro H; unfold eqProj, cr2; nsatz. Qed.

Lemma fal_right_M : forall X Y, eqProj (falM X Y) deg90M -> eqProj Y (rotM X).
Proof. intros X Y; alg_proj; intro H; alg_proj; nsatz. Qed.

Lemma fal_swap_means_M : forall X Y Z W,
  eqProj (falM X Y) (falM Z W) -> eqProj (falM X Z) (falM Y W).
Proof.
intros X Y Z W; rewrite 2 eqProj_falM_FA; apply FAeqF_swap_means.
Qed.

Lemma fal_exchange_M : forall X Y Z W U V,
  eqProj (falM X Y) (falM Z W) -> eqProj (falM Y U) (falM V Z) ->
  eqProj (falM X U) (falM V W).
Proof.
intros X Y Z W U V; rewrite 3 eqProj_falM_FA; intros H1 H2.
apply (FAeqF_exchange _ _ (fst (nrm Y)) (snd (nrm Y)) (fst (nrm Z)) (snd (nrm Z)));
  try apply nrm_sqn; assumption.
Qed.

(** Twice the angle from X to Y is zero: X = Y or X is perpendicular to Y. *)
Lemma fal_double_M : forall X Y, eqProj (plusM (falM X Y) (falM X Y)) deg0M ->
  dt2 (nrm X) (nrm Y) =F= 0 \/ cr2 (nrm X) (nrm Y) =F= 0.
Proof.
intros X Y; alg_proj; intro H; apply Fmult_integral, (cancelF (1 + 1)); [apply neq20|].
nsatz.
Qed.

Lemma plus_comm_M : forall a b, eqProj (plusM a b) (plusM b a).
Proof. intros; alg_proj; ring. Qed.

Lemma plus_assoc_M : forall a b c, eqProj (plusM (plusM a b) c) (plusM a (plusM b c)).
Proof. intros; alg_proj; ring. Qed.

Lemma plus_zero_M : forall a, eqProj (plusM a deg0M) a.
Proof. intros; alg_proj; ring. Qed.

Lemma plus_neg_M : forall a, eqProj (plusM a (inverseM a)) deg0M.
Proof. intros; alg_proj; ring. Qed.

Lemma neg_neg_M : forall a, eqProj (inverseM (inverseM a)) a.
Proof. intros; alg_proj; ring. Qed.

Lemma inverse_deg90_M : eqProj (inverseM deg90M) deg90M.
Proof. alg_proj; ring. Qed.

(** The direction of AB is the direction of BA. *)
Lemma sq2_sub2_sym : forall p q, sq2 (sub2 p q) =F= sq2 (sub2 q p).
Proof. intros; unfold sq2, sub2; simpl; ring. Qed.

Lemma dirn_sym_M : forall p q, eqProj (dirnM (lineM p q)) (dirnM (lineM q p)).
Proof.
intros p q; unfold dirnM, lineM; cbn [fst snd].
destruct (eq_dec_F (sq2 (sub2 p q)) 0) as [H|H].
- assert (H' : sq2 (sub2 q p) =F= 0) by (rewrite <- sq2_sub2_sym; exact H).
  unfold eqProj; rewrite (nrm_zero _ H), (nrm_zero _ H'); unfold cr2; simpl; ring.
- assert (H' : ~ sq2 (sub2 q p) =F= 0) by (intro Hc; apply H; rewrite sq2_sub2_sym; exact Hc).
  rewrite (eqProj_nz _ _ H H'); unfold cr2, sub2; simpl; ring.
Qed.

(** ** Angles plus 90 degrees

    The lemmas of ADGlib.ax with [_p90] in their name are instances of the
    lemmas on [fullAngleLines] where an angle is replaced by the angle plus
    90 degrees.  The angle from X to Y plus 90 degrees is the angle from X to
    Y turned by 90 degrees. *)

Lemma plus90_rot_M : forall X Y, eqProj (plusM (falM X Y) deg90M) (falM X (rotM Y)).
Proof. intros; alg_proj; ring. Qed.

Lemma plus90_l_M : forall X Y, eqProj (plusM deg90M (falM X Y)) (falM X (rotM Y)).
Proof. intros; alg_proj; ring. Qed.

Lemma fal_rot_l_M : forall X Y, eqProj (falM (rotM X) Y) (falM X (rotM Y)).
Proof. intros; alg_proj; ring. Qed.

Lemma plus90_twice_M : forall a, eqProj (plusM (plusM a deg90M) deg90M) a.
Proof. intros; alg_proj; ring. Qed.

(** A rotation moves from one side of an equation of angles to the other. *)
Lemma fal_eq_rot_move_M : forall X Y Z W,
  eqProj (falM X (rotM Y)) (falM Z W) <-> eqProj (falM X Y) (falM Z (rotM W)).
Proof.
intros X Y Z W; rewrite <- !plus90_rot_M; split; intro H.
- rewrite <- H, plus90_twice_M; reflexivity.
- rewrite H, plus90_twice_M; reflexivity.
Qed.

Lemma fal_deg90_rot_M : forall X Y, eqProj (falM X Y) deg90M <-> eqProj X (rotM Y).
Proof.
intros X Y; split; intro H.
- apply fal_right_M in H; rewrite H, rot_rot_M; reflexivity.
- rewrite H, fal_rot_l_M; apply fal_rot_M.
Qed.

(** Normal form: no [plusM _ deg90M], no rotation on the left of an angle,
    no double rotation, and no rotation in the angle on the left of an
    equation of angles. *)
Ltac p90norm :=
  repeat (rewrite ?plus90_rot_M, ?plus90_l_M, ?fal_rot_l_M, ?rot_rot_M in * );
  repeat match goal with
    | H : eqProj (falM _ (rotM _)) (falM _ _) |- _ => rewrite fal_eq_rot_move_M in H
    | |- eqProj (falM _ (rotM _)) (falM _ _) => rewrite fal_eq_rot_move_M
  end;
  repeat (rewrite ?rot_rot_M in * ).

(** The [_p90] variants of [ang_swap_means] and of
    [ang_exchange]. *)
Ltac p90_swap := p90norm; apply fal_swap_means_M; p90norm; assumption.
Ltac p90_exchange := p90norm; eapply fal_exchange_M; [|eassumption]; p90norm; assumption.

(** ** Numbers *)

Lemma ratio_inv_M : forall X Y, eqMN (ratioM Y X) (reciprocalM (ratioM X Y)).
Proof.
intros X Y; split; [|unfold ratioM, timesM, reciprocalM; simpl; ring].
unfold ratioM; rewrite nval_reciprocalM, 2 nval_timesM, 2 nval_reciprocalM.
assert (HX := nval_nz X); assert (HY := nval_nz Y); field; split; assumption.
Qed.

Lemma ratio_self_M : forall X, eqMN (ratioM X X) oneM.
Proof.
intro X; split; [|unfold ratioM, timesM, reciprocalM, oneM; simpl; ring].
unfold ratioM; rewrite nval_timesM, nval_reciprocalM, nval_oneM.
assert (HX := nval_nz X); field; assumption.
Qed.

Lemma ratio_mul_M : forall X Y Z, eqMN (timesM (ratioM X Y) (ratioM Y Z)) (ratioM X Z).
Proof.
intros X Y Z; split; [|unfold ratioM, timesM, reciprocalM; simpl; ring].
unfold ratioM; rewrite !nval_timesM, !nval_reciprocalM.
assert (HY := nval_nz Y); assert (HZ := nval_nz Z); field; split; assumption.
Qed.

Lemma ratio_one_M : forall X Y, eqMN (ratioM X Y) oneM -> eqMN X Y.
Proof.
intros X Y [H1 H2]; unfold ratioM in *; rewrite nval_timesM, nval_reciprocalM, nval_oneM in H1.
unfold timesM, reciprocalM, oneM in H2; simpl in H2.
assert (HY := nval_nz Y); split.
- setoid_replace (nval X) with (nval X * (1 / nval Y) * nval Y) by (field; exact HY).
  rewrite H1; ring.
- nsatz.
Qed.

Lemma ratio_swap_means_M : forall X Y Z W,
  eqMN (ratioM X Y) (ratioM Z W) -> eqMN (ratioM X Z) (ratioM Y W).
Proof.
intros X Y Z W [H1 H2]; unfold ratioM in *.
rewrite !nval_timesM, !nval_reciprocalM in H1.
unfold timesM, reciprocalM in H2; cbn [fst snd] in H2.
assert (HY := nval_nz Y); assert (HZ := nval_nz Z); assert (HW := nval_nz W).
split; [rewrite !nval_timesM, !nval_reciprocalM|unfold timesM, reciprocalM; cbn [fst snd]; nsatz].
assert (E : nval X * nval W =F= nval Z * nval Y).
  { setoid_replace (nval X * nval W) with (nval X * (1 / nval Y) * (nval Y * nval W))
      by (field; exact HY).
    rewrite H1; field; exact HW. }
setoid_replace (nval X * (1 / nval Z)) with (nval X * nval W / (nval Z * nval W))
  by (field; split; assumption).
rewrite E; field; split; assumption.
Qed.

Lemma times_comm_M : forall X Y, eqMN (timesM X Y) (timesM Y X).
Proof.
intros X Y; split; [rewrite 2 nval_timesM; ring|unfold timesM; simpl; ring].
Qed.

Lemma times_assoc_M : forall X Y Z, eqMN (timesM (timesM X Y) Z) (timesM X (timesM Y Z)).
Proof.
intros X Y Z; split; [rewrite !nval_timesM; ring|unfold timesM; simpl; ring].
Qed.

Lemma times_one_M : forall X, eqMN (timesM X oneM) X.
Proof.
intros X; split; [rewrite nval_timesM, nval_oneM; ring|unfold timesM, oneM; simpl; ring].
Qed.

Lemma times_reciprocal_M : forall X, eqMN (timesM X (reciprocalM X)) oneM.
Proof.
intros X; split; [|unfold timesM, reciprocalM, oneM; simpl; ring].
rewrite nval_timesM, nval_reciprocalM, nval_oneM; assert (HX := nval_nz X); field; exact HX.
Qed.

End ADGlib_algebra.

(** The tactics of the section, outside of it. *)

Ltac nrms :=
  repeat match goal with
    | |- context[nrm (rotM ?X)] => rewrite (rotM_nrm' X)
    | |- context[nrm (falM ?X ?Y)] => rewrite (nrm_id _ (falM_nz X Y))
    | |- context[nrm (plusM ?X ?Y)] => rewrite (nrm_id _ (plusM_nz X Y))
    | |- context[nrm (inverseM ?X)] => rewrite (nrm_id _ (inverseM_nz X))
    | |- context[nrm (cmul (nrm ?X) (nrm ?Y))] => rewrite (nrm_id _ (plusM_nz X Y))
    | |- context[nrm (fst (nrm ?X), - snd (nrm ?X))] => rewrite (nrm_id _ (inverseM_nz X))
  end.

Ltac alg_proj := unfold eqProj; nrms;
  do 3 (try unfold plusM; nrms; try unfold inverseM; nrms); unfold falM; nrms; unfold cmul; rewrite ?deg0_nrm, ?deg90_nrm; unfold rotM;
  unfold cr2, dt2, deg0M, deg90M; cbn [fst snd].

Ltac p90norm :=
  repeat (rewrite ?plus90_rot_M, ?plus90_l_M, ?fal_rot_l_M, ?rot_rot_M in * );
  repeat match goal with
    | H : eqProj (falM _ (rotM _)) (falM _ _) |- _ => rewrite fal_eq_rot_move_M in H
    | |- eqProj (falM _ (rotM _)) (falM _ _) => rewrite fal_eq_rot_move_M
  end;
  repeat (rewrite ?rot_rot_M in * ).

Ltac p90_swap := p90norm; apply fal_swap_means_M; p90norm; assumption.
Ltac p90_exchange := p90norm; eapply fal_exchange_M; [|eassumption]; p90norm; assumption.
