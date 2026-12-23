(** * Tools on the field F of GeoCoq for the model of ADGlib

    [F] is the field of the points of a line of a Tarski plane
    ([coordinates_with_functions.v]).  An element of [F] is a predicate on
    points, so an element can be defined by cases: [ifzeroF c x y] is [x] if
    [c = 0] and [y] otherwise.  The equality of [F] is the equivalence
    relation [=F=]. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import GeoCoq.Main.Annexes.ordered_field_coordinates.
From Stdlib Require Import NsatzTactic Ring Field Morphisms Setoid.

Local Open Scope FAScope.

Section ADGlib_field.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRing : ringF.
Add Field ADGlibField : fieldF.

(** ** Definition by cases *)

Lemma isF_ifzero : forall c x y,
  IsF (fun X => (c =F= 0 /\ ValF x X) \/ (~ c =F= 0 /\ ValF y X)).
Proof.
intros c x y; destruct (eq_dec_F c 0) as [Hc|Hc].
- destruct (valF_ex x) as [P [HP HxP]]; exists P; split; [assumption|].
  intro X; split.
  + intros [[_ HX]|[HN _]]; [apply (valF_unique x); assumption|contradiction].
  + intro; subst; left; split; assumption.
- destruct (valF_ex y) as [P [HP HyP]]; exists P; split; [assumption|].
  intro X; split.
  + intros [[HN _]|[_ HX]]; [contradiction|apply (valF_unique y); assumption].
  + intro; subst; right; split; assumption.
Qed.

Definition ifzeroF (c x y : F) : F := exist IsF _ (isF_ifzero c x y).

Lemma ifzeroF_zero : forall c x y, c =F= 0 -> ifzeroF c x y =F= x.
Proof.
intros c x y Hc X; unfold ValF, ifzeroF; simpl; split.
- intros [[_ H]|[H _]]; [exact H|contradiction].
- intro H; left; split; assumption.
Qed.

Lemma ifzeroF_nonzero : forall c x y, ~ c =F= 0 -> ifzeroF c x y =F= y.
Proof.
intros c x y Hc X; unfold ValF, ifzeroF; simpl; split.
- intros [[H _]|[_ H]]; [contradiction|exact H].
- intro H; right; split; assumption.
Qed.

#[export] Instance ifzeroF_morphism : Proper (EqF ==> EqF ==> EqF ==> EqF) ifzeroF.
Proof.
intros c c' Hc x x' Hx y y' Hy.
destruct (eq_dec_F c 0) as [H0|H0].
- rewrite (ifzeroF_zero c x y H0), (ifzeroF_zero c' x' y'); [exact Hx|].
  rewrite <- Hc; exact H0.
- rewrite (ifzeroF_nonzero c x y H0), (ifzeroF_nonzero c' x' y'); [exact Hy|].
  rewrite <- Hc; exact H0.
Qed.

(** ** Some facts on F *)

Lemma oneF_neq0 : ~ 1 =F= 0.
Proof.
intro H; apply neq20; setoid_replace (1 + 1) with ((1 + 1) * 1) by ring.
rewrite H; ring.
Qed.

Lemma mulF_neq0 : forall x y, ~ x =F= 0 -> ~ y =F= 0 -> ~ x * y =F= 0.
Proof. exact neqO_mul_neqO. Qed.

Lemma invF_neq0 : forall x, ~ x =F= 0 -> ~ 1 / x =F= 0.
Proof.
intros x Hx H; apply oneF_neq0.
setoid_replace 1 with (x * (1 / x)) by (field; exact Hx); rewrite H; ring.
Qed.

Lemma oppF_neq0' : forall x, ~ x =F= 0 -> ~ - x =F= 0.
Proof. intros x Hx; apply (proj1 (oppF_neq0 x)), Hx. Qed.

(** If x <> 0, then the "if" picks the value for nonzero. *)
Lemma sumsq_eq0 : forall x y, x * x + y * y =F= 0 -> x =F= 0 /\ y =F= 0.
Proof. exact sum_squares_null. Qed.

End ADGlib_field.

Ltac nz := first [ assumption | apply oneF_neq0 | apply neq20 | apply neq40
                 | apply mulF_neq0; nz | apply invF_neq0; nz | apply oppF_neq0'; nz ].
