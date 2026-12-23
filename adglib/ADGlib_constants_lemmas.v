(** * Lemmas for the ground facts of ADGlib_constants.ax

    The angle of k degrees is k u, for an angle u such that 90 u is the
    right angle ([powA u k]); the ratio and the length p/q are the pair
    (p/q, 0) of the numbers of the model. *)

Require Import ADGlib.ADGlib_tactics.
Require Import ADGlib.ADGlib_area_lemmas.
From Stdlib Require Import Arith PeanoNat Lia.

Local Open Scope FAScope.

Section ADGlib_constants_lemmas.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRingC : ringF.
Add Field ADGlibFieldC : fieldF.

(** ** Multiples of an angle *)

Fixpoint powA (u : F2) (n : nat) : F2 :=
  match n with
  | Datatypes.O => deg0M
  | S m => plusM (powA u m) u
  end.

Lemma powA_add : forall u m n, eqProj (plusM (powA u m) (powA u n)) (powA u (m + n)).
Proof.
intros u m n; induction n as [|n IH].
- rewrite Nat.add_0_r; apply plus_zero_M.
- rewrite Nat.add_succ_r; cbn [powA].
  rewrite <- plus_assoc_M, IH; reflexivity.
Qed.

Lemma deg90_twice : eqProj (plusM deg90M deg90M) deg0M.
Proof.
unfold eqProj; rewrite (nrm_id _ (plusM_nz _ _)), deg0_nrm.
unfold plusM, cmul; rewrite deg90_nrm; unfold deg90M, deg0M, cr2; cbn [fst snd]; ring.
Qed.

(** The angle of 45 degrees: 90 times this angle is the right angle, so
    the constants have a model in any Tarski plane. *)
Lemma deg45_right : eqProj (powA (1, 1) 90) deg90M.
Proof.
assert (H2 : eqProj (powA (1, 1) 2) deg90M).
  {
  cbn [powA]; rewrite (plus_comm_M deg0M (1, 1)), plus_zero_M.
  unfold eqProj; rewrite (nrm_id _ (plusM_nz _ _)), deg90_nrm.
  unfold plusM, cmul; rewrite (nrm_id (1, 1)).
  - unfold cr2, deg90M; cbn [fst snd]; ring.
  - unfold sq2; cbn [fst snd]; setoid_replace (1 * 1 + 1 * 1) with (1 + 1) by ring; apply neq20.
  }
assert (H4 : eqProj (powA (1, 1) 4) deg0M)
  by (change 4%nat with (2 + 2)%nat; rewrite <- powA_add, H2; apply deg90_twice).
assert (H : forall q, eqProj (powA (1, 1) (2 + 4 * q)) deg90M).
  {
  induction q as [|q IH]; [exact H2|].
  replace (2 + 4 * S q)%nat with ((2 + 4 * q) + 4)%nat by lia.
  rewrite <- powA_add, IH, H4; apply plus_zero_M.
  }
change 90%nat with (2 + 4 * 22)%nat; apply H.
Qed.

Variable u : F2.
Hypothesis Hu : eqProj (powA u 90) deg90M.

Lemma powA_180 : eqProj (powA u 180) deg0M.
Proof.
change 180%nat with (90 + 90)%nat; rewrite <- powA_add, Hu; apply deg90_twice.
Qed.

Lemma powA_mod : forall n, eqProj (powA u n) (powA u (n mod 180)).
Proof.
intro n; rewrite (Nat.div_mod n 180) at 1 by discriminate.
rewrite <- powA_add.
assert (H : forall q, eqProj (powA u (180 * q)) deg0M).
  {
  induction q as [|q IH]; [reflexivity|].
  rewrite Nat.mul_succ_r, <- powA_add, IH, powA_180; apply plus_zero_M.
  }
rewrite H, plus_comm_M; apply plus_zero_M.
Qed.

Lemma pow_sum : forall a b c, ((a + b) mod 180 = c mod 180)%nat ->
  eqProj (plusM (powA u a) (powA u b)) (powA u c).
Proof.
intros a b c H; rewrite powA_add, powA_mod, H, <- powA_mod; reflexivity.
Qed.

Lemma inverse_unique : forall x y, eqProj (plusM x y) deg0M -> eqProj (inverseM x) y.
Proof.
intros x y H.
rewrite <- (plus_zero_M (inverseM x)), <- H, <- plus_assoc_M.
rewrite (plus_comm_M (inverseM x) x), plus_neg_M, plus_comm_M; apply plus_zero_M.
Qed.

Lemma pow_inv : forall a c, ((a + c) mod 180 = 0)%nat ->
  eqProj (inverseM (powA u a)) (powA u c).
Proof.
intros a c H; apply inverse_unique; rewrite powA_add, powA_mod, H; reflexivity.
Qed.

(** ** Fractions *)

Fixpoint num (n : nat) : F :=
  match n with
  | Datatypes.O => 0
  | S Datatypes.O => 1
  | S m => num m + 1
  end.

Lemma num_pos : forall n, PosF (num (S n)).
Proof.
induction n as [|n IH]; [apply posF_one|].
change (num (S (S n))) with (num (S n) + 1); apply posF_add; [exact IH|apply posF_one].
Qed.

Lemma num_nz : forall n, ~ num (S n) =F= 0.
Proof. intro n; apply posF_neq0, num_pos. Qed.

Lemma frac_nz : forall a b, ~ a =F= 0 -> ~ b =F= 0 -> ~ a / b =F= 0.
Proof. exact divF_neq0'. Qed.

Lemma recip_frac : forall a b, ~ a =F= 0 -> ~ b =F= 0 ->
  eqMN (reciprocalM (a / b, 0)) (b / a, 0).
Proof.
intros a b Ha Hb; split; [|cbn; ring].
rewrite nval_reciprocalM, (nval_id (a / b, 0)) by (apply frac_nz; assumption).
rewrite (nval_id (b / a, 0)) by (apply frac_nz; assumption); cbn [fst].
field; split; assumption.
Qed.

Lemma times_frac : forall a b c d, ~ a =F= 0 -> ~ b =F= 0 -> ~ c =F= 0 -> ~ d =F= 0 ->
  eqMN (timesM (a / b, 0) (c / d, 0)) ((a * c) / (b * d), 0).
Proof.
intros a b c d Ha Hb Hc Hd; split; [|cbn; ring].
rewrite nval_timesM, (nval_id (a / b, 0)), (nval_id (c / d, 0)), (nval_id (a * c / (b * d), 0))
  by (cbn [fst]; apply frac_nz; try apply mulF_neq0; assumption).
cbn [fst]; field; split; assumption.
Qed.

Lemma ratio_frac : forall a b c d, ~ a =F= 0 -> ~ b =F= 0 -> ~ c =F= 0 -> ~ d =F= 0 ->
  eqMN (ratioM (a / b, 0) (c / d, 0)) ((a * d) / (b * c), 0).
Proof.
intros a b c d Ha Hb Hc Hd; unfold ratioM; rewrite (recip_frac c d Hc Hd).
rewrite (times_frac a b d c Ha Hb Hd Hc); reflexivity.
Qed.

Lemma frac_eq : forall a b c d, ~ a =F= 0 -> ~ b =F= 0 -> ~ c =F= 0 -> ~ d =F= 0 ->
  a * d =F= c * b -> eqMN (a / b, 0) (c / d, 0).
Proof.
intros a b c d Ha Hb Hc Hd H; split; [|reflexivity].
rewrite (nval_id (a / b, 0)), (nval_id (c / d, 0)) by (apply frac_nz; assumption); cbn [fst].
setoid_replace (a / b) with (a * d / (b * d)) by (field; split; assumption).
rewrite H; field; split; assumption.
Qed.

Lemma div1 : forall x, x / 1 =F= x.
Proof. intro x; field; exact oneF_neq0. Qed.

Lemma r11_num : eqMN (1, 0) (num 1 / num 1, 0).
Proof.
apply eqMN_eqF2; split; [|reflexivity]; cbn [fst]; cbv [num]; rewrite div1; reflexivity.
Qed.

Lemma r12_num : eqMN (1 / (1 + 1), 0) (num 1 / num 2, 0).
Proof. apply eqMN_eqF2; split; [|reflexivity]; cbn [fst]; cbv [num]; reflexivity. Qed.

Lemma r21_num : eqMN (1 + 1, 0) (num 2 / num 1, 0).
Proof.
apply eqMN_eqF2; split; [|reflexivity]; cbn [fst]; cbv [num]; rewrite div1; reflexivity.
Qed.

Lemma r14_num : eqMN (1 / ((1 + 1) * (1 + 1)), 0) (num 1 / num 4, 0).
Proof.
apply eqMN_eqF2; split; [|reflexivity]; cbn [fst]; cbv [num].
setoid_replace ((1 + 1) * (1 + 1)) with (1 + 1 + 1 + 1) by ring; reflexivity.
Qed.

Lemma r41_num : eqMN ((1 + 1) * (1 + 1), 0) (num 4 / num 1, 0).
Proof.
apply eqMN_eqF2; split; [|reflexivity]; cbn [fst]; cbv [num]; rewrite div1; ring.
Qed.

Lemma posF_div : forall a b, PosF a -> PosF b -> PosF (a / b).
Proof.
intros a b Ha Hb; setoid_replace (a / b) with (a * (1 / b)) by (field; apply posF_neq0, Hb).
apply posF_mul; [exact Ha|apply posF_inv, Hb].
Qed.

End ADGlib_constants_lemmas.

Arguments powA : simpl never.
Arguments num : simpl never.

Ltac posq := match goal with
  | |- PosF (_ / _) => apply posF_div; posq
  | |- PosF (_ * _) => apply posF_mul; posq
  | |- PosF (_ + _) => apply posF_add; posq
  | |- PosF (num _) => apply num_pos
  | |- PosF _ => apply posF_one
  end.

Ltac nzq := apply posF_neq0; posq.

Ltac numnz := first [ apply num_nz | apply mulF_neq0; numnz ].

(** A ground fact on the constants: angles (multiples of u) or fractions. *)
Ltac const_tac u Hu :=
  lazymatch goal with
    | |- eqProj _ _ =>
        try change deg0M with (powA u 0); rewrite <- ?Hu;
        lazymatch goal with
          | |- eqProj (plusM (powA u ?a) (powA u ?b)) (powA u ?c) =>
              apply (pow_sum u Hu a b c); reflexivity
          | |- eqProj (inverseM (powA u ?a)) (powA u ?c) =>
              apply (pow_inv u Hu a c); reflexivity
        end
    | |- eqMN _ _ =>
        rewrite ?r14_num, ?r41_num, ?r12_num, ?r21_num, ?r11_num;
        repeat first [ rewrite recip_frac by numnz | rewrite times_frac by numnz
                     | rewrite ratio_frac by numnz ];
        apply frac_eq; try numnz; cbv [num]; ring
  end.
