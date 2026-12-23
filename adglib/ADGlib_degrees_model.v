(** * Degree marks in the model of ADGlib

    With degree marks [f] around [Z] ([ADGlib_degrees.v]), the angle
    u from the line [Z f 0] to the line [Z f 1] in the model of ADGlib
    satisfies 90 u = 90 degrees, so that it can interpret the angle of one
    degree ([ADGlib_euclidean_constants_GeoCoq.v]), and the angle from [Z f 0] to
    [Z f k] is k u.  So [fullAngle A B C D =A= deg_k] in the model is
    [equalLineAngles A B C D Z (f 0) Z (f k)] in the Tarski plane. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import ADGlib.ADGlib_field.
Require Import ADGlib.ADGlib_model.
Require Import ADGlib.ADGlib_bridges.
Require Import ADGlib.ADGlib_algebra.
Require Import ADGlib.ADGlib_constants_lemmas.
Require Import ADGlib.ADGlib_degrees.
From Stdlib Require Import NsatzTactic Ring Field Morphisms Setoid Arith Lia.



Section ADGlib_degrees_model.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRingD : ringF.
Add Field ADGlibFieldD : fieldF.

(** ** Angles between directions *)

Lemma falM_chasles : forall a b c, eqProj (plusM (falM a b) (falM b c)) (falM a c).
Proof.
intros a b c; unfold eqProj.
rewrite (nrm_id _ (plusM_nz _ _)), (nrm_id _ (falM_nz a c)).
unfold plusM, cmul; rewrite (nrm_id _ (falM_nz a b)), (nrm_id _ (falM_nz b c)).
unfold falM, cr2, dt2; simpl; ring.
Qed.

Lemma falM_refl : forall a, eqProj (falM a a) deg0M.
Proof.
intro a; unfold eqProj; rewrite (nrm_id _ (falM_nz a a)).
rewrite deg0_nrm.
unfold falM, deg0M, cr2, dt2; simpl; ring.
Qed.

Lemma falM_rot : forall a b, eqProj b (rotM a) -> eqProj (falM a b) deg90M.
Proof.
intros a b H; unfold eqProj; rewrite (nrm_id _ (falM_nz a b)).
rewrite deg90_nrm.
unfold falM; symmetry in H; destruct (eqProj_scale _ _ H) as [l [Hl He]]; rewrite He.
rewrite (nrm_id _ (rotM_nz a)); unfold rotM, deg90M, cr2, dt2; simpl; ring.
Qed.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation pt := (pt SS U1 U2 og).
Local Notation d X Y := (dirnM (lineM (pt X) (pt Y))).

Local Open Scope nat_scope.

(** The angle of one degree in the model, from degree marks. *)
Definition degreeM Z (f : nat -> Tpoint) := falM (d Z (f 0)) (d Z (f 1)).

(** The angle of k degrees. *)
Lemma degreeMarks_model : forall Z f, degreeMarks Z f ->
  eqProj (powA (degreeM Z f) 90) deg90M /\
  forall k, k <= 361 -> eqProj (falM (d Z (f 0)) (d Z (f k))) (powA (degreeM Z f) k).
Proof.
intros Z f HM; assert (Hd := degreeMarks_distincts Z f HM); destruct HM as [HP [_ HE]].
unfold degreeM; set (u := falM (d Z (f 0)) (d Z (f 1))).

assert (Hstep : forall i, i < 360 ->
          eqProj (falM (d Z (f i)) (d Z (f (S i)))) (falM (d Z (f (S i))) (d Z (f (S (S i)))))).
{ intros i Hi; apply (fal_equalLineAngles SS U1 U2 og); try (apply Hd; lia).
  apply HE, Hi. }
assert (Hcons : forall i, i <= 360 -> eqProj (falM (d Z (f i)) (d Z (f (S i)))) u).
{ intro i; induction i as [|i IH]; intro Hi; [reflexivity|].
  rewrite <- (IH ltac:(lia)); symmetry; apply Hstep; lia. }
assert (Hk : forall k, k <= 361 -> eqProj (falM (d Z (f 0)) (d Z (f k))) (powA u k)).
{ intro k; induction k as [|k IH]; intro Hk; [apply falM_refl|].
  rewrite <- (falM_chasles _ (d Z (f k))); cbn [powA].
  rewrite (IH ltac:(lia)), (Hcons k ltac:(lia)); reflexivity. }
split; [|exact Hk].
rewrite <- (Hk 90 ltac:(lia)); apply falM_rot.
apply (proj2 (dirn_perpendicular SS U1 U2 og Z (f 90) Z (f 0)
                (Hd 90 ltac:(lia)) (Hd 0 ltac:(lia)))).
apply perp_sym, HP.
Qed.


Lemma degreeM_right : forall Z f, degreeMarks Z f -> eqProj (powA (degreeM Z f) 90) deg90M.
Proof. intros Z f H; exact (proj1 (degreeMarks_model Z f H)). Qed.

(** [fullAngle A B C D =A= deg_k] in the model. *)
Lemma deg_hyp : forall Z f k A B C D, degreeMarks Z f -> Nat.leb k 361 = true ->
  A <> B -> C <> D -> equalLineAngles A B C D Z (f 0) Z (f k) ->
  eqProj (falM (d A B) (d C D)) (powA (degreeM Z f) k).
Proof.
intros Z f k A B C D HM Hk HAB HCD H; apply Nat.leb_le in Hk.
destruct (degreeMarks_model Z f HM) as [_ Hk'].
assert (H0 := degreeMarks_distincts Z f HM 0 ltac:(lia)).
assert (Hk0 := degreeMarks_distincts Z f HM k Hk).
exact (@Equivalence_Transitive _ eqProj eqProj_equivalence _ _ _
         (proj2 (fal_equalLineAngles SS U1 U2 og A B C D Z (f 0) Z (f k) HAB HCD H0 Hk0) H)
         (Hk' k Hk)).
Qed.

Lemma deg_concl : forall Z f k A B C D, degreeMarks Z f -> Nat.leb k 361 = true ->
  A <> B -> C <> D -> eqProj (falM (d A B) (d C D)) (powA (degreeM Z f) k) ->
  equalLineAngles A B C D Z (f 0) Z (f k).
Proof.
intros Z f k A B C D HM Hk HAB HCD H; apply Nat.leb_le in Hk.
destruct (degreeMarks_model Z f HM) as [_ Hk'].
assert (H0 := degreeMarks_distincts Z f HM 0 ltac:(lia)).
assert (Hk0 := degreeMarks_distincts Z f HM k Hk).
exact (proj1 (fal_equalLineAngles SS U1 U2 og A B C D Z (f 0) Z (f k) HAB HCD H0 Hk0)
         (@Equivalence_Transitive _ eqProj eqProj_equivalence _ _ _ H
            (@Equivalence_Symmetric _ eqProj eqProj_equivalence _ _ (Hk' k Hk)))).
Qed.

End ADGlib_degrees_model.
