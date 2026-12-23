(** * Rulers in the model of ADGlib

    The points of a ruler ([ADGlib_rulers.v]) have the coordinates
    r 0 + k (r 1 - r 0), so that the segment [r 0 r k] is k times the
    segment [r 0 r 1] and [ratio (length A B) (length C D) =N= r_p_q] in
    the model is [equalRatios A B C D (r 0) (r p) (r 0) (r q)] in the
    Tarski plane ([rconst_hyp], [rconst_concl]). *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import GeoCoq.Main.Annexes.ordered_field_coordinates.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import GeoCoq.Main.Annexes.orientation_coordinates.
Require Import ADGlib.ADGlib_field.
Require Import ADGlib.ADGlib_model.
Require Import ADGlib.ADGlib_bridges.
Require Import ADGlib.ADGlib_constants_lemmas.
Require Import ADGlib.ADGlib_rulers.
From Stdlib Require Import NsatzTactic Ring Field Morphisms Setoid Arith Lia Bool.

Section ADGlib_rulers_model.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRingR : ringF.
Add Field ADGlibFieldR : fieldF.

Local Open Scope FAScope.
Local Notation num := ADGlib.ADGlib_constants_lemmas.num.

Lemma num_S : forall n, num (S n) =F= num n + 1.
Proof.
intro n; destruct n; [|reflexivity].
setoid_replace (num 1) with 1 by reflexivity; setoid_replace (num 0) with 0 by reflexivity; ring.
Qed.

Lemma num_0 : num 0 =F= 0.
Proof. reflexivity. Qed.

Lemma num_1 : num 1 =F= 1.
Proof. reflexivity. Qed.

Lemma num_nonneg : forall n, NonnegF (num n).
Proof. intro n; destruct n; [left; reflexivity|right; apply num_pos]. Qed.

(** The ratios of the signature of ADGlib, in the model. *)
Lemma num_2 : num 2 =F= 1 + 1.
Proof. reflexivity. Qed.

Lemma num_4 : num 4 =F= (1 + 1) * (1 + 1).
Proof. transitivity (((1 + 1) + 1) + 1); [reflexivity|ring]. Qed.

Lemma rval_1_1 : eqMN (num 1 / num 1, 0) (1, 0).
Proof. apply eqMN_eqF2; split; simpl; [rewrite num_1; field; apply oneF_neq0|reflexivity]. Qed.

Lemma rval_2_1 : eqMN (num 2 / num 1, 0) (1 + 1, 0).
Proof. apply eqMN_eqF2; split; simpl; [rewrite num_1, num_2; field; apply oneF_neq0|reflexivity]. Qed.

Lemma rval_1_2 : eqMN (num 1 / num 2, 0) (1 / (1 + 1), 0).
Proof.
apply eqMN_eqF2; split; simpl; [|reflexivity].
rewrite num_1, num_2; reflexivity.
Qed.

Lemma rval_4_1 : eqMN (num 4 / num 1, 0) ((1 + 1) * (1 + 1), 0).
Proof. apply eqMN_eqF2; split; simpl; [rewrite num_1, num_4; field; apply oneF_neq0|reflexivity]. Qed.

Lemma rval_1_4 : eqMN (num 1 / num 4, 0) (1 / ((1 + 1) * (1 + 1)), 0).
Proof.
apply eqMN_eqF2; split; simpl; [|reflexivity].
rewrite num_1, num_4; reflexivity.
Qed.

Lemma rval_refl : forall p q, eqMN (num p / num q, 0) (num p / num q, 0).
Proof. intros; reflexivity. Qed.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation pt := (pt SS U1 U2 og).
Local Notation cx := (full_angles_coordinates.cx SS U1 U2 og).
Local Notation cy := (full_angles_coordinates.cy SS U1 U2 og).
Local Notation nP := (nP SS U1 U2 og).


Lemma ruler_coords : forall r, ruler r -> forall k, (k <= 101)%nat ->
  (cx (r k) =F= cx (r 0%nat) + num k * (cx (r 1%nat) - cx (r 0%nat))) /\
  (cy (r k) =F= cy (r 0%nat) + num k * (cy (r 1%nat) - cy (r 0%nat))).
Proof.
intros r [_ Hm].
assert (H : forall k, (k <= 100)%nat ->
          ((cx (r k) =F= cx (r 0%nat) + num k * (cx (r 1%nat) - cx (r 0%nat))) /\
           (cy (r k) =F= cy (r 0%nat) + num k * (cy (r 1%nat) - cy (r 0%nat)))) /\
          ((cx (r (S k)) =F= cx (r 0%nat) + num (S k) * (cx (r 1%nat) - cx (r 0%nat))) /\
           (cy (r (S k)) =F= cy (r 0%nat) + num (S k) * (cy (r 1%nat) - cy (r 0%nat))))).
{ intro k; induction k as [|k IH]; intro Hk.
  - rewrite num_0, num_1; split; split; ring.
  - destruct (IH ltac:(lia)) as [[Hx0 Hy0] [Hx1 Hy1]]; split; [split; assumption|].
    assert (HM := proj2 (midM_pt SS U1 U2 og (r (S k)) (r k) (r (S (S k)))) (Hm k ltac:(lia))).
    destruct HM as [HMx HMy]; unfold midM in HMx, HMy; simpl in HMx, HMy.
    rewrite (num_S (S k)), (num_S k).
    assert (N2 := neq20); unfold TwoF in N2.
    split.
    + assert (Hx : (cx (r (S (S k))) =F= (1 + 1) * cx (r (S k)) - cx (r k)))
        by (rewrite HMx; field; assumption).
      rewrite Hx, Hx0, Hx1, (num_S k); ring.
    + assert (Hy : (cy (r (S (S k))) =F= (1 + 1) * cy (r (S k)) - cy (r k)))
        by (rewrite HMy; field; assumption).
      rewrite Hy, Hy0, Hy1, (num_S k); ring. }
intros k Hk; destruct (Nat.eq_dec k 101%nat) as [->|Hk'].
- apply (H 100%nat ltac:(lia)).
- apply (H k ltac:(lia)).
Qed.

Lemma nP_ruler : forall r, ruler r -> forall k, (k <= 101)%nat ->
  (nP (r 0%nat) (r k) =F= num k * nP (r 0%nat) (r 1%nat)).
Proof.
intros r Hr k Hk; destruct (ruler_coords r Hr k Hk) as [Hx Hy].
apply sqrt_unique; [apply pythF_nonneg|apply nonnegF_mul; [apply num_nonneg|apply pythF_nonneg]|].
unfold orientation_coordinates.nP.
setoid_replace (num k * PythF (cx (r 1%nat) - cx (r 0%nat)) (cy (r 1%nat) - cy (r 0%nat)) *
                (num k * PythF (cx (r 1%nat) - cx (r 0%nat)) (cy (r 1%nat) - cy (r 0%nat))))
  with (num k * num k * (PythF (cx (r 1%nat) - cx (r 0%nat)) (cy (r 1%nat) - cy (r 0%nat)) *
                         PythF (cx (r 1%nat) - cx (r 0%nat)) (cy (r 1%nat) - cy (r 0%nat)))) by ring.
rewrite 2 pythF_sq, Hx, Hy; ring.
Qed.

Lemma ratio_ruler : forall r p q, ruler r -> (1 <= p <= 101)%nat -> (1 <= q <= 101)%nat ->
  eqMN (ratioM (lengthM (pt (r 0%nat)) (pt (r p))) (lengthM (pt (r 0%nat)) (pt (r q))))
       (num p / num q, 0).
Proof.
intros r p q Hr Hp Hq.
assert (H0p := ruler_distincts r Hr p Hp); assert (H0q := ruler_distincts r Hr q Hq).
rewrite (ratio_lengths SS U1 U2 og _ _ _ _ H0p H0q).
apply eqMN_eqF2; split; simpl; [|reflexivity].
rewrite (nP_ruler r Hr p ltac:(lia)), (nP_ruler r Hr q ltac:(lia)).
destruct p as [|p]; [lia|]; destruct q as [|q]; [lia|].
assert (N1 := nP_nz SS U1 U2 og _ _ (ruler_distincts r Hr 1%nat ltac:(lia))).
field; repeat split; first [assumption|apply num_nz].
Qed.

Definition pq_ok (p q : nat) := Nat.leb 1 p && Nat.leb p 101 && Nat.leb 1 q && Nat.leb q 101.

Lemma pq_ok_spec : forall p q, pq_ok p q = true -> (1 <= p <= 101 /\ 1 <= q <= 101)%nat.
Proof.
intros p q H; unfold pq_ok in H; repeat rewrite andb_true_iff in H.
destruct H as [[[H1 H2] H3] H4]; apply Nat.leb_le in H1, H2, H3, H4; lia.
Qed.

(** [ratio (length A B) (length C D) =N= r_p_q] in the model. *)
Lemma rconst_hyp : forall r p q v A B C D, ruler r -> pq_ok p q = true ->
  eqMN (num p / num q, 0) v ->
  A <> B -> C <> D -> equalRatios A B C D (r 0%nat) (r p) (r 0%nat) (r q) ->
  eqMN (ratioM (lengthM (pt A) (pt B)) (lengthM (pt C) (pt D))) v.
Proof.
intros r p q v A B C D Hr Hpq Hv HAB HCD H; destruct (pq_ok_spec p q Hpq) as [Hp Hq].
exact (@Equivalence_Transitive _ eqMN eqMN_equivalence _ _ _
         (@Equivalence_Transitive _ eqMN eqMN_equivalence _ _ _
           (proj2 (ratio_equalRatios SS U1 U2 og A B C D (r 0%nat) (r p) (r 0%nat) (r q) HAB HCD
                     (ruler_distincts r Hr p Hp) (ruler_distincts r Hr q Hq)) H)
           (ratio_ruler r p q Hr Hp Hq)) Hv).
Qed.

Lemma rconst_concl : forall r p q v A B C D, ruler r -> pq_ok p q = true ->
  eqMN (num p / num q, 0) v ->
  A <> B -> C <> D ->
  eqMN (ratioM (lengthM (pt A) (pt B)) (lengthM (pt C) (pt D))) v ->
  equalRatios A B C D (r 0%nat) (r p) (r 0%nat) (r q).
Proof.
intros r p q v A B C D Hr Hpq Hv HAB HCD H; destruct (pq_ok_spec p q Hpq) as [Hp Hq].
exact (proj1 (ratio_equalRatios SS U1 U2 og A B C D (r 0%nat) (r p) (r 0%nat) (r q) HAB HCD
                (ruler_distincts r Hr p Hp) (ruler_distincts r Hr q Hq))
         (@Equivalence_Transitive _ eqMN eqMN_equivalence _ _ _
            (@Equivalence_Transitive _ eqMN eqMN_equivalence _ _ _ H
               (@Equivalence_Symmetric _ eqMN eqMN_equivalence _ _ Hv))
            (@Equivalence_Symmetric _ eqMN eqMN_equivalence _ _ (ratio_ruler r p q Hr Hp Hq)))).
Qed.

(** ** The unit of length

    The lengths of the model are measured with the unit [O E], that is the
    segment [PA PB] of the lower dimension axiom. *)

Lemma coords_SS : cx SS =F= 0 /\ cy SS =F= 0.
Proof.
assert (Hog := og); destruct Hog as [HOE [HC1 [HC2 HPer]]].
assert (HSU1 : SS <> U1) by (apply cong_diff with O coordinates_with_functions.E; assumption).
assert (HSU2 : SS <> U2) by (apply cong_diff with O coordinates_with_functions.E; assumption).
assert (H : CdF SS U1 U2 SS 0 0).
{ exists O, O; split; [apply val_O|split; [apply val_O|]].
  split; [assumption|split; [apply all_coplanar|split]].
  - exists SS; split; [split; [assumption|right; split; [Col|reflexivity]]|].
    repeat split; Cong.
  - exists SS; split; [split; [assumption|right; split; [Col|reflexivity]]|].
    repeat split; Cong. }
exact (Cd_Cd_EqF SS U1 U2 SS _ _ _ _ (proj2_sig (coordinates_of_point_F SS U1 U2 og SS)) H).
Qed.

Lemma coords_U1 : cx U1 =F= 1 /\ cy U1 =F= 0.
Proof.
assert (Hog := og); destruct Hog as [HOE [HC1 [HC2 HPer]]].
assert (HSU1 : SS <> U1) by (apply cong_diff with O coordinates_with_functions.E; assumption).
assert (HSU2 : SS <> U2) by (apply cong_diff with O coordinates_with_functions.E; assumption).
assert (H : CdF SS U1 U2 U1 1 0).
{ exists coordinates_with_functions.E, O; split; [apply val_one|split; [apply val_O|]].
  split; [assumption|split; [apply all_coplanar|split]].
  - exists U1; split; [split; [assumption|right; split; [Col|reflexivity]]|].
    repeat split; Cong.
  - exists SS; split.
    + split; [assumption|left; split; [Col|]].
      apply perp_sym, per_perp; auto.
    + repeat split; Cong. }
exact (Cd_Cd_EqF SS U1 U2 U1 _ _ _ _ (proj2_sig (coordinates_of_point_F SS U1 U2 og U1)) H).
Qed.

Lemma nP_unit : nP PA PB =F= 1.
Proof.
rewrite (nP_cong SS U1 U2 og PA PB SS U1); [|destruct og as [_ [HC _]]; exact HC].
unfold orientation_coordinates.nP.
destruct coords_SS as [Hx0 Hy0]; destruct coords_U1 as [Hx1 Hy1].
apply sqrt_unique; [apply pythF_nonneg|right; apply posF_one|].
rewrite pythF_sq, Hx0, Hy0, Hx1, Hy1; ring.
Qed.

(** [length A B =N= l_p_1] in the model, with a ruler of unit [PA PB]. *)
Lemma length_ruler : forall r p, ruler r -> congruent (r 0%nat) (r 1%nat) PA PB ->
  (1 <= p <= 101)%nat ->
  eqMN (lengthM (pt (r 0%nat)) (pt (r p))) (num p / num 1, 0).
Proof.
intros r p Hr HU Hp.
rewrite (lengthM_pt SS U1 U2 og).
assert (Hn : nP (r 0%nat) (r p) =F= num p).
{ rewrite (nP_ruler r Hr p ltac:(lia)), (nP_cong SS U1 U2 og _ _ _ _ HU), nP_unit; ring. }
destruct p as [|p]; [lia|].
rewrite (emb_nz _ (fun H => num_nz p (transitivity (symmetry Hn) H))).
apply eqMN_eqF2; split; simpl; [|reflexivity].
rewrite Hn, num_1; field; apply oneF_neq0.
Qed.

Definition p_ok (p : nat) := Nat.leb 1 p && Nat.leb p 101.

Lemma lconst_hyp : forall r p v A B, ruler r -> congruent (r 0%nat) (r 1%nat) PA PB ->
  p_ok p = true -> eqMN (num p / num 1, 0) v ->
  congruent A B (r 0%nat) (r p) -> eqMN (lengthM (pt A) (pt B)) v.
Proof.
intros r p v A B Hr HU Hp Hv H; unfold p_ok in Hp; apply andb_true_iff in Hp.
destruct Hp as [H1 H2]; apply Nat.leb_le in H1, H2.
exact (@Equivalence_Transitive _ eqMN eqMN_equivalence _ _ _
         (@Equivalence_Transitive _ eqMN eqMN_equivalence _ _ _
            (proj2 (length_congruent SS U1 U2 og A B (r 0%nat) (r p)) H)
            (length_ruler r p Hr HU ltac:(lia))) Hv).
Qed.

Lemma lconst_concl : forall r p v A B, ruler r -> congruent (r 0%nat) (r 1%nat) PA PB ->
  p_ok p = true -> eqMN (num p / num 1, 0) v ->
  eqMN (lengthM (pt A) (pt B)) v -> congruent A B (r 0%nat) (r p).
Proof.
intros r p v A B Hr HU Hp Hv H; unfold p_ok in Hp; apply andb_true_iff in Hp.
destruct Hp as [H1 H2]; apply Nat.leb_le in H1, H2.
apply (proj1 (length_congruent SS U1 U2 og A B (r 0%nat) (r p))).
exact (@Equivalence_Transitive _ eqMN eqMN_equivalence _ _ _
         (@Equivalence_Transitive _ eqMN eqMN_equivalence _ _ _ H
            (@Equivalence_Symmetric _ eqMN eqMN_equivalence _ _ Hv))
         (@Equivalence_Symmetric _ eqMN eqMN_equivalence _ _ (length_ruler r p Hr HU ltac:(lia)))).
Qed.

End ADGlib_rulers_model.
