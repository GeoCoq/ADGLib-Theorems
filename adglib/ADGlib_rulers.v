(** * Rulers: points at the integers of a line

    [ruler r]: [r 0] and [r 1] are distinct, and each [r (i+1)] is the
    midpoint of [r i] and [r (i+2)] (for i < 100), so that the segment
    [r 0 r k] is k times the segment [r 0 r 1].  The ratio p/q of two
    segments is [equalRatios A B C D (r 0) (r p) (r 0) (r q)]: this reads
    the constants [r_p_q] of TPTP-ADGlib in a Tarski plane, and with a
    unit segment [r 0 r 1], the lengths [l_p_1].  Rulers exist in neutral
    geometry ([ruler_exist]). *)

Require Import GeoCoq.Main.main.
From Stdlib Require Import Arith Lia.

Section Rulers.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}.

Definition ruler (r : nat -> Tpoint) : Prop :=
  r 0 <> r 1 /\ forall i, i < 100 -> midpoint (r (S i)) (r i) (r (S (S i))).

Lemma midpoint_chain : forall A B m, exists g : nat -> Tpoint,
  g 0 = A /\ g 1 = B /\ forall i, i + 2 <= m -> midpoint (g (S i)) (g i) (g (S (S i))).
Proof.
intros A B m; induction m as [|m IH].
{ exists (fun i => match i with 0 => A | _ => B end); repeat split; intros; lia. }
destruct m as [|m].
{ exists (fun i => match i with 0 => A | _ => B end); repeat split; intros; lia. }
destruct IH as [g [Hg0 [Hg1 Hg]]].
destruct (symmetric_point_construction (g m) (g (S m))) as [P HP].
exists (fun j => if Nat.eqb j (S (S m)) then P else g j); split; [assumption|split; [assumption|]].
intros i Hi; destruct (Nat.eq_dec (i + 2) (S (S m))) as [Heq|Hneq].
- assert (i = m) by lia; subst i; rewrite Nat.eqb_refl.
  replace (Nat.eqb m (S (S m))) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (Nat.eqb (S m) (S (S m))) with false by (symmetry; apply Nat.eqb_neq; lia).
  assumption.
- replace (Nat.eqb (S (S i)) (S (S m))) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (Nat.eqb i (S (S m))) with false by (symmetry; apply Nat.eqb_neq; lia).
  replace (Nat.eqb (S i) (S (S m))) with false by (symmetry; apply Nat.eqb_neq; lia).
  apply Hg; lia.
Qed.

Theorem ruler_exist : forall A B, A <> B -> exists r, r 0 = A /\ r 1 = B /\ ruler r.
Proof.
intros A B HAB; destruct (midpoint_chain A B 102) as [g [Hg0 [Hg1 Hg]]].
exists g; split; [assumption|split; [assumption|split]].
- rewrite Hg0, Hg1; assumption.
- intros i Hi; apply Hg; lia.
Qed.

Lemma ruler_distincts : forall r, ruler r -> forall i, 1 <= i <= 101 -> r 0 <> r i.
Proof.
intros r [H01 Hm].
assert (H : forall i, i <= 100 -> r i <> r (S i) /\ betweenNonStrict (r 0) (r i) (r (S i))).
{ intro i; induction i as [|i IH]; intro Hi; [split; [assumption|apply between_trivial2]|].
  destruct (IH ltac:(lia)) as [Hd HB].
  assert (HM := Hm i ltac:(lia)).
  assert (Hd' : r (S i) <> r (S (S i))).
  { intro Heq; apply Hd; assert (HC := midpoint_cong _ _ _ HM).
    rewrite <- Heq in HC; apply cong_identity with (r (S i)); Cong. }
  split; [assumption|].
  apply outer_transitivity_between2 with (r i); [assumption|apply midpoint_bet, HM|assumption]. }
intros i Hi; destruct i as [|i]; [lia|].
destruct (H i ltac:(lia)) as [Hd HB].
intro Heq; rewrite <- Heq in HB; apply between_identity in HB; apply Hd; rewrite <- HB; assumption.
Qed.

End Rulers.
