(** * A model of the signature of ADGlib in GeoCoq

    The model is built from a Tarski plane (with the parallel postulate) and
    an orthonormal grid [og].  The field of coordinates is the field F of
    GeoCoq; its equality is the equivalence relation [=F=].

    - A point is a pair of coordinates (an element of F * F): every pair is
      the pair of coordinates of a unique point of the Tarski plane
      ([at_exists], [at_unique]), and [fun_midpoint] is defined.
    - A line is a pair of points; two pairs of distinct points are the same
      line if the four points are collinear, and all the pairs of equal points
      are the same (degenerate) line.
    - Directions and angles modulo 180 degrees are nonzero vectors up to a
      nonzero factor (the projective line on F).  The direction of a line is
      the vector of its two points, the angle from u to v is
      (u . v, u x v), and the sum of angles is the product of complex
      numbers.  The zero vector (the direction of a degenerate line) is
      identified with (1, 0), so that the directions and the angles form a
      group.
    - A number is a pair (x, k): k = 0 for a nonzero number x, and the
      number 0 is (1, 1).  The product is (x, k) (y, l) = (x y, k + l),
      so that the numbers form a group, which the TPTP axioms require
      (e.g. [ratio_self] and [ratio_mul] give ratio(0,Y) ratio(Y,0) = 1).
      A length is the distance, a ratio of two lengths is their quotient
      when they are not 0.
    - [similarTriangles] is the similarity of GeoCoq (equal angles) of
      non-degenerate triangles: two flat triangles have the same angles
      without having proportional sides.
    - The predicates on points are those of GeoCoq (with
      [GeoCoq.Main.Annexes.line_angles_ratios]) on the points of the Tarski plane
      with these coordinates. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import GeoCoq.Main.Annexes.ordered_field_coordinates.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import GeoCoq.Main.Annexes.full_angles_theorems.
Require Import GeoCoq.Main.Annexes.ratios.
Require Import GeoCoq.Main.Annexes.orientation_coordinates.
Require Import ADGlib.ADGlib_field.
Require ADGlib.ADGlib_signature.
From Stdlib Require Import NsatzTactic Ring Field Morphisms Setoid.

Local Open Scope FAScope.

Section ADGlib_model.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRing2 : ringF.
Add Field ADGlibField2 : fieldF.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation cx := (full_angles_coordinates.cx SS U1 U2 og).
Local Notation cy := (full_angles_coordinates.cy SS U1 U2 og).

(** ** Pairs of elements of F *)

Definition F2 := (F * F)%type.

Definition eqF2 (p q : F2) := fst p =F= fst q /\ snd p =F= snd q.

#[export] Instance eqF2_equivalence : Equivalence eqF2.
Proof.
split; [intros [x y]; split; reflexivity
       |intros [x y] [x' y'] [H1 H2]; split; symmetry; assumption
       |intros [x y] [x' y'] [x'' y''] [H1 H2] [H3 H4]; split; etransitivity; eauto].
Qed.

#[export] Instance fst_morphism : Proper (eqF2 ==> EqF) fst.
Proof. intros u v [H _]; exact H. Qed.

#[export] Instance snd_morphism : Proper (eqF2 ==> EqF) snd.
Proof. intros u v [_ H]; exact H. Qed.

#[export] Instance pair_morphism : Proper (EqF ==> EqF ==> eqF2) (@pair F F).
Proof. intros a a' Ha b b' Hb; split; assumption. Qed.

(** The vector from p to q, cross and dot products, squared norm. *)
Definition sub2 (p q : F2) : F2 := (fst q - fst p, snd q - snd p).
Definition cr2 (u v : F2) := fst u * snd v - snd u * fst v.
Definition dt2 (u v : F2) := fst u * fst v + snd u * snd v.
Definition sq2 (u : F2) := fst u * fst u + snd u * snd u.

#[export] Instance sub2_morphism : Proper (eqF2 ==> eqF2 ==> eqF2) sub2.
Proof. intros [a b] [a' b'] [H1 H2] [c d] [c' d'] [H3 H4]; simpl in *; split; simpl;
       rewrite ?H1, ?H2, ?H3, ?H4; reflexivity. Qed.
#[export] Instance cr2_morphism : Proper (eqF2 ==> eqF2 ==> EqF) cr2.
Proof. intros [a b] [a' b'] [H1 H2] [c d] [c' d'] [H3 H4]; unfold cr2; simpl in *;
       rewrite H1, H2, H3, H4; reflexivity. Qed.
#[export] Instance dt2_morphism : Proper (eqF2 ==> eqF2 ==> EqF) dt2.
Proof. intros [a b] [a' b'] [H1 H2] [c d] [c' d'] [H3 H4]; unfold dt2; simpl in *;
       rewrite H1, H2, H3, H4; reflexivity. Qed.
#[export] Instance sq2_morphism : Proper (eqF2 ==> EqF) sq2.
Proof. intros [a b] [a' b'] [H1 H2]; unfold sq2; simpl in *; rewrite H1, H2; reflexivity. Qed.

Lemma sq2_eq0 : forall u, sq2 u =F= 0 -> eqF2 u (0, 0).
Proof. intros [a b] H; apply sum_squares_null in H; exact H. Qed.

Lemma eqF2_sub2 : forall p q, eqF2 p q <-> sq2 (sub2 p q) =F= 0.
Proof.
intros [a b] [c d]; unfold eqF2, sq2, sub2; simpl; split.
- intros [H1 H2]; rewrite H1, H2; ring.
- intro H; apply sum_squares_null in H; destruct H as [H1 H2].
  split; nsatz.
Qed.

(** ** Normalization of vectors: the zero vector becomes (1, 0) *)

Definition nrm (u : F2) : F2 := (ifzeroF (sq2 u) 1 (fst u), ifzeroF (sq2 u) 0 (snd u)).

#[export] Instance nrm_morphism : Proper (eqF2 ==> eqF2) nrm.
Proof. intros [a b] [a' b'] [H1 H2]; unfold nrm, sq2; split; simpl in *;
       rewrite H1, H2; reflexivity. Qed.

Lemma nrm_id : forall u, ~ sq2 u =F= 0 -> eqF2 (nrm u) u.
Proof. intros u H; unfold nrm; split; simpl; apply ifzeroF_nonzero, H. Qed.

Lemma nrm_zero : forall u, sq2 u =F= 0 -> eqF2 (nrm u) (1, 0).
Proof. intros u H; unfold nrm; split; simpl; apply ifzeroF_zero, H. Qed.

Lemma nrm_nz : forall u, ~ sq2 (nrm u) =F= 0.
Proof.
intro u; destruct (eq_dec_F (sq2 u) 0) as [H|H].
- rewrite (nrm_zero u H); unfold sq2; simpl.
  setoid_replace (1 * 1 + 0 * 0) with 1 by ring; apply oneF_neq0.
- rewrite (nrm_id u H); exact H.
Qed.

Lemma nrm_nrm : forall u, eqF2 (nrm (nrm u)) (nrm u).
Proof. intro u; apply nrm_id, nrm_nz. Qed.

(** ** The projective line: directions and angles *)

Definition eqProj (u v : F2) := cr2 (nrm u) (nrm v) =F= 0.

(** If u and v are nonzero and parallel, then v is a multiple of u. *)
Lemma cr2_scale : forall u v, ~ sq2 u =F= 0 -> cr2 u v =F= 0 ->
  eqF2 v (dt2 u v / sq2 u * fst u, dt2 u v / sq2 u * snd u).
Proof.
intros [a b] [c d] Hu H; unfold eqF2, cr2, dt2, sq2 in *; simpl in *.
split; field_simplify_eq; try exact Hu; nsatz.
Qed.

Lemma cr2_trans : forall u v w, ~ sq2 v =F= 0 -> cr2 u v =F= 0 -> cr2 v w =F= 0 ->
  cr2 u w =F= 0.
Proof.
intros [a b] [c d] [e f] Hv H1 H2; unfold cr2, sq2 in *; simpl in *.
apply (cancelF (c * c + d * d)); [exact Hv|nsatz].
Qed.

#[export] Instance eqProj_equivalence : Equivalence eqProj.
Proof.
split.
- intro u; unfold eqProj, cr2; ring.
- intros u v H; unfold eqProj, cr2 in *; setoid_replace (fst (nrm v) * snd (nrm u) - snd (nrm v) * fst (nrm u))
    with (- (fst (nrm u) * snd (nrm v) - snd (nrm u) * fst (nrm v))) by ring; rewrite H; ring.
- intros u v w H1 H2; unfold eqProj in *; apply (cr2_trans _ (nrm v)); [apply nrm_nz|assumption|assumption].
Qed.

#[export] Instance eqProj_morphism : Proper (eqF2 ==> eqF2 ==> iff) eqProj.
Proof. intros u u' Hu v v' Hv; unfold eqProj; rewrite Hu, Hv; reflexivity. Qed.

(** v is equivalent to u: the normalized v is a nonzero multiple of the
    normalized u. *)
Lemma eqProj_scale : forall u v, eqProj u v -> exists l, ~ l =F= 0 /\
  eqF2 (nrm v) (l * fst (nrm u), l * snd (nrm u)).
Proof.
intros u v H; exists (dt2 (nrm u) (nrm v) / sq2 (nrm u)); split.
- intro Hl; apply (nrm_nz v).
  rewrite (cr2_scale (nrm u) (nrm v) (nrm_nz u) H); unfold sq2; simpl.
  rewrite Hl; ring.
- apply cr2_scale; [apply nrm_nz|exact H].
Qed.

Lemma eqProj_nz : forall u v, ~ sq2 u =F= 0 -> ~ sq2 v =F= 0 ->
  (eqProj u v <-> cr2 u v =F= 0).
Proof. intros u v Hu Hv; unfold eqProj; rewrite (nrm_id u Hu), (nrm_id v Hv); reflexivity. Qed.

Definition rotM (u : F2) : F2 := (- snd (nrm u), fst (nrm u)).

(** The angle from the direction u to the direction v. *)
Definition falM (u v : F2) : F2 := (dt2 (nrm u) (nrm v), cr2 (nrm u) (nrm v)).

(** The sum of two angles: the product of complex numbers. *)
Definition cmul (a b : F2) : F2 := (fst a * fst b - snd a * snd b, fst a * snd b + snd a * fst b).
Definition plusM (a b : F2) : F2 := cmul (nrm a) (nrm b).
Definition inverseM (a : F2) : F2 := (fst (nrm a), - snd (nrm a)).

Definition deg0M : F2 := (1, 0).
Definition deg90M : F2 := (0, 1).

Lemma sq2_cmul : forall a b, sq2 (cmul a b) =F= sq2 a * sq2 b.
Proof. intros [a b] [c d]; unfold sq2, cmul; simpl; ring. Qed.

Lemma sq2_falM : forall u v, sq2 (falM u v) =F= sq2 (nrm u) * sq2 (nrm v).
Proof. intros u v; unfold sq2, falM, dt2, cr2; simpl; ring. Qed.

Lemma falM_nz : forall u v, ~ sq2 (falM u v) =F= 0.
Proof. intros u v; rewrite sq2_falM; apply mulF_neq0; apply nrm_nz. Qed.

Lemma plusM_nz : forall a b, ~ sq2 (plusM a b) =F= 0.
Proof. intros a b; unfold plusM; rewrite sq2_cmul; apply mulF_neq0; apply nrm_nz. Qed.

Lemma rotM_nz : forall u, ~ sq2 (rotM u) =F= 0.
Proof.
intro u; unfold rotM, sq2; simpl.
setoid_replace (- snd (nrm u) * - snd (nrm u) + fst (nrm u) * fst (nrm u))
  with (sq2 (nrm u)) by (unfold sq2; ring); apply nrm_nz.
Qed.

Lemma inverseM_nz : forall u, ~ sq2 (inverseM u) =F= 0.
Proof.
intro u; unfold inverseM, sq2; simpl.
setoid_replace (fst (nrm u) * fst (nrm u) + - snd (nrm u) * - snd (nrm u))
  with (sq2 (nrm u)) by (unfold sq2; ring); apply nrm_nz.
Qed.

(** Replace the normalized vectors equivalent to u by a multiple of the
    normalized u. *)
Ltac scale H :=
  let l := fresh "l" in
  let Hl := fresh "Hl" in
  let He := fresh "He" in
  destruct (eqProj_scale _ _ H) as [l [Hl He]]; rewrite He; clear He.

#[export] Instance rotM_morphism : Proper (eqProj ==> eqProj) rotM.
Proof.
intros u v H; unfold eqProj; rewrite (nrm_id _ (rotM_nz u)), (nrm_id _ (rotM_nz v)).
unfold rotM; scale H; unfold cr2; simpl; ring.
Qed.

#[export] Instance falM_morphism : Proper (eqProj ==> eqProj ==> eqProj) falM.
Proof.
intros u u' Hu v v' Hv; unfold eqProj; rewrite (nrm_id _ (falM_nz u v)), (nrm_id _ (falM_nz u' v')).
unfold falM; scale Hu; scale Hv; unfold cr2, dt2; simpl; ring.
Qed.

#[export] Instance plusM_morphism : Proper (eqProj ==> eqProj ==> eqProj) plusM.
Proof.
intros a a' Ha b b' Hb; unfold eqProj; rewrite (nrm_id _ (plusM_nz a b)), (nrm_id _ (plusM_nz a' b')).
unfold plusM, cmul; scale Ha; scale Hb; unfold cr2; simpl; ring.
Qed.

#[export] Instance inverseM_morphism : Proper (eqProj ==> eqProj) inverseM.
Proof.
intros a a' Ha; unfold eqProj; rewrite (nrm_id _ (inverseM_nz a)), (nrm_id _ (inverseM_nz a')).
unfold inverseM; scale Ha; unfold cr2; simpl; ring.
Qed.

(** ** Lines *)

Definition colM (p q r : F2) := cr2 (sub2 p q) (sub2 p r) =F= 0.

#[export] Instance colM_morphism : Proper (eqF2 ==> eqF2 ==> eqF2 ==> iff) colM.
Proof. intros p p' Hp q q' Hq r r' Hr; unfold colM; rewrite Hp, Hq, Hr; reflexivity. Qed.

(** Three points of the line pq, with p <> q, are collinear. *)
Lemma colM_trans : forall p q a b c, ~ eqF2 p q ->
  colM p q a -> colM p q b -> colM p q c -> colM a b c.
Proof.
intros [p1 p2] [q1 q2] [a1 a2] [b1 b2] [c1 c2] Hpq Ha Hb Hc.
rewrite eqF2_sub2 in Hpq; unfold colM, cr2, sub2, sq2 in *; simpl in *.
apply (cancelF ((q1 - p1) * (q1 - p1) + (q2 - p2) * (q2 - p2))); [exact Hpq|nsatz].
Qed.

Lemma colM_triv1 : forall p q, colM p q p.
Proof. intros; unfold colM, cr2, sub2; simpl; ring. Qed.

Lemma colM_triv2 : forall p q, colM p q q.
Proof. intros; unfold colM, cr2, sub2; simpl; ring. Qed.

Lemma colM_triv3 : forall p r, colM p p r.
Proof. intros; unfold colM, cr2, sub2; simpl; ring. Qed.

Definition MLine := (F2 * F2)%type.

Definition eqML (l m : MLine) :=
  (eqF2 (fst l) (snd l) /\ eqF2 (fst m) (snd m)) \/
  (~ eqF2 (fst l) (snd l) /\ ~ eqF2 (fst m) (snd m) /\
   colM (fst l) (snd l) (fst m) /\ colM (fst l) (snd l) (snd m)).

#[export] Instance eqML_equivalence : Equivalence eqML.
Proof.
split.
- intros [p q]; destruct (eq_dec_F (sq2 (sub2 p q)) 0) as [H|H]; rewrite <- eqF2_sub2 in H;
    [left; split; assumption|right; split; [|split; [|split]]; simpl;
     [assumption|assumption|apply colM_triv1|apply colM_triv2]].
- intros [p q] [r s] [[H1 H2]|[H1 [H2 [H3 H4]]]]; [left; split; assumption|].
  right; simpl in *; split; [assumption|split; [assumption|]].
  split; apply (colM_trans p q); auto using colM_triv1, colM_triv2.
- intros [p q] [r s] [t u] [[H1 H2]|[H1 [H2 [H3 H4]]]] [[H5 H6]|[H5 [H6 [H7 H8]]]];
    simpl in *; try contradiction; [left; split; assumption|].
  right; simpl; split; [assumption|split; [assumption|]].
  assert (Hr : colM r s p) by (apply (colM_trans p q); auto using colM_triv1).
  assert (Hs : colM r s q) by (apply (colM_trans p q); auto using colM_triv2).
  split; apply (colM_trans r s); auto.
Qed.

Definition onM (p : F2) (l : MLine) := ~ eqF2 (fst l) (snd l) /\ colM (fst l) (snd l) p.

Definition lineM (p q : F2) : MLine := (p, q).

Definition dirnM (l : MLine) : F2 := sub2 (fst l) (snd l).

#[export] Instance onM_morphism : Proper (eqF2 ==> eqML ==> iff) onM.
Proof.
assert (H : forall p p' l l', eqF2 p p' -> eqML l l' -> onM p l -> onM p' l').
  {
  intros p p' [a b] [c d] Hp [[H1 H2]|[H1 [H2 [H3 H4]]]] [Hab Hc]; simpl in *;
    [contradiction|].
  split; [assumption|]; rewrite <- Hp.
  apply (colM_trans a b); assumption.
  }
intros p p' Hp l l' Hl; split; apply H; auto; symmetry; assumption.
Qed.

#[export] Instance lineM_morphism : Proper (eqF2 ==> eqF2 ==> eqML) lineM.
Proof.
intros p p' Hp q q' Hq; unfold lineM.
destruct (eq_dec_F (sq2 (sub2 p q)) 0) as [H|H]; rewrite <- eqF2_sub2 in H.
- left; simpl; split; [assumption|rewrite <- Hp, <- Hq; assumption].
- right; simpl; split; [assumption|split; [rewrite <- Hp, <- Hq; assumption|]].
  rewrite <- Hp, <- Hq; split; [apply colM_triv1|apply colM_triv2].
Qed.

#[export] Instance dirnM_morphism : Proper (eqML ==> eqProj) dirnM.
Proof.
intros [a b] [c d] [[H1 H2]|[H1 [H2 [H3 H4]]]]; simpl in *; unfold eqProj, dirnM; simpl.
- rewrite eqF2_sub2 in H1, H2; rewrite (nrm_zero _ H1), (nrm_zero _ H2); unfold cr2; simpl; ring.
- rewrite eqF2_sub2 in H1, H2; rewrite (nrm_id _ H1), (nrm_id _ H2).
  revert H3 H4; destruct a, b, c, d; unfold colM, cr2, sub2; simpl; intros; nsatz.
Qed.

(** ** Numbers *)

Definition nval (x : F2) := ifzeroF (fst x) 1 (fst x).

Definition eqMN (x y : F2) := nval x =F= nval y /\ snd x =F= snd y.

#[export] Instance eqMN_equivalence : Equivalence eqMN.
Proof.
split; [intros x; split; reflexivity
       |intros x y [H1 H2]; split; symmetry; assumption
       |intros x y z [H1 H2] [H3 H4]; split; etransitivity; eauto].
Qed.

#[export] Instance nval_morphism : Proper (eqF2 ==> EqF) nval.
Proof. intros [a b] [a' b'] [H1 H2]; unfold nval; simpl in *; rewrite H1; reflexivity. Qed.

Lemma nval_nz : forall x, ~ nval x =F= 0.
Proof.
intro x; unfold nval; destruct (eq_dec_F (fst x) 0) as [H|H].
- rewrite (ifzeroF_zero _ _ _ H); apply oneF_neq0.
- rewrite (ifzeroF_nonzero _ _ _ H); exact H.
Qed.

Lemma nval_id : forall x, ~ fst x =F= 0 -> nval x =F= fst x.
Proof. intros x H; unfold nval; apply ifzeroF_nonzero, H. Qed.

Lemma nval_zero : forall x, fst x =F= 0 -> nval x =F= 1.
Proof. intros x H; unfold nval; apply ifzeroF_zero, H. Qed.

(** The number a: the pair (a, 0) if a <> 0 and (1, 1) if a = 0. *)
Definition emb (a : F) : F2 := (a, ifzeroF a 1 0).

#[export] Instance emb_morphism : Proper (EqF ==> eqF2) emb.
Proof. intros a a' H; unfold emb; split; simpl; rewrite H; reflexivity. Qed.

Lemma emb_nz : forall a, ~ a =F= 0 -> eqMN (emb a) (a, 0).
Proof.
intros a H; unfold emb, eqMN, nval; simpl; split; [reflexivity|apply ifzeroF_nonzero, H].
Qed.

Lemma emb_zero : forall a, a =F= 0 -> eqMN (emb a) (1, 1).
Proof.
intros a H; unfold emb, eqMN, nval; simpl; split.
- rewrite (ifzeroF_zero a 1 a H), (ifzeroF_nonzero 1 1 1 oneF_neq0); reflexivity.
- apply ifzeroF_zero, H.
Qed.

Definition timesM (x y : F2) : F2 := (nval x * nval y, snd x + snd y).
Definition reciprocalM (x : F2) : F2 := (1 / nval x, - snd x).
Definition ratioM (x y : F2) : F2 := timesM x (reciprocalM y).
Definition negateM (x : F2) : F2 := (ifzeroF (snd x) (- nval x) (nval x), snd x).
Definition oneM : F2 := (1, 0).
Definition nonzeroM (x : F2) := snd x =F= 0.

Lemma nval_timesM : forall x y, nval (timesM x y) =F= nval x * nval y.
Proof. intros; apply nval_id; simpl; apply mulF_neq0; apply nval_nz. Qed.

Lemma nval_reciprocalM : forall x, nval (reciprocalM x) =F= 1 / nval x.
Proof. intros; apply nval_id; simpl; apply invF_neq0, nval_nz. Qed.

Lemma nval_negateM : forall x, nval (negateM x) =F= ifzeroF (snd x) (- nval x) (nval x).
Proof.
intro x; apply nval_id; simpl; destruct (eq_dec_F (snd x) 0) as [H|H].
- rewrite ifzeroF_zero; [apply oppF_neq0', nval_nz|exact H].
- rewrite ifzeroF_nonzero; [apply nval_nz|exact H].
Qed.

Lemma nval_oneM : nval oneM =F= 1.
Proof. apply nval_id; apply oneF_neq0. Qed.

#[export] Instance timesM_morphism : Proper (eqMN ==> eqMN ==> eqMN) timesM.
Proof.
intros x x' [H1 H2] y y' [H3 H4]; split; [rewrite 2 nval_timesM, H1, H3; reflexivity|simpl].
rewrite H2, H4; reflexivity.
Qed.

#[export] Instance reciprocalM_morphism : Proper (eqMN ==> eqMN) reciprocalM.
Proof.
intros x x' [H1 H2]; split; [rewrite 2 nval_reciprocalM, H1; reflexivity|simpl].
rewrite H2; reflexivity.
Qed.

#[export] Instance ratioM_morphism : Proper (eqMN ==> eqMN ==> eqMN) ratioM.
Proof. intros x x' Hx y y' Hy; unfold ratioM; rewrite Hx, Hy; reflexivity. Qed.

#[export] Instance negateM_morphism : Proper (eqMN ==> eqMN) negateM.
Proof.
intros x x' [H1 H2]; split; [rewrite 2 nval_negateM, H1, H2; reflexivity|simpl; exact H2].
Qed.

#[export] Instance nonzeroM_morphism : Proper (eqMN ==> iff) nonzeroM.
Proof. intros x x' [_ H]; unfold nonzeroM; rewrite H; reflexivity. Qed.

#[export] Instance eqMN_eqF2 : subrelation eqF2 eqMN.
Proof. intros x y [H1 H2]; split; [unfold nval; rewrite H1; reflexivity|exact H2]. Qed.

(** ** Lengths, signed areas and signed ratios *)

#[export] Instance pythF_morphism : Proper (EqF ==> EqF ==> EqF) PythF.
Proof.
intros a a' Ha b b' Hb; apply sqrt_unique; try apply pythF_nonneg.
rewrite 2 pythF_sq, Ha, Hb; reflexivity.
Qed.

Definition distM (p q : F2) := PythF (fst q - fst p) (snd q - snd p).

#[export] Instance distM_morphism : Proper (eqF2 ==> eqF2 ==> EqF) distM.
Proof. intros [a b] [a' b'] [H1 H2] [c d] [c' d'] [H3 H4]; unfold distM; simpl in *;
       rewrite H1, H2, H3, H4; reflexivity. Qed.

Definition lengthM (p q : F2) : F2 := emb (distM p q).

(** The signed area of the triangle pqr. *)
Definition signed_areaM (p q r : F2) : F2 := emb (cr2 (sub2 p q) (sub2 p r) / (1 + 1)).

(** The signed ratio AB / CD: the number k such that AB = k CD if AB is
    parallel to CD (or null) and C <> D, and a number which is not the
    signed ratio of parallel vectors otherwise. *)
Definition signed_ratioM (a b c d : F2) : F2 :=
  (ifzeroF (cr2 (sub2 a b) (sub2 c d))
     (ifzeroF (sq2 (sub2 c d)) 1 (dt2 (sub2 a b) (sub2 c d) / sq2 (sub2 c d))) 1,
   ifzeroF (cr2 (sub2 a b) (sub2 c d))
     (ifzeroF (sq2 (sub2 c d)) (1 + 1) (ifzeroF (dt2 (sub2 a b) (sub2 c d)) 1 0)) (1 + 1)).

#[export] Instance lengthM_morphism : Proper (eqF2 ==> eqF2 ==> eqMN) lengthM.
Proof. intros p p' Hp q q' Hq; unfold lengthM; rewrite Hp, Hq; reflexivity. Qed.

#[export] Instance signed_areaM_morphism : Proper (eqF2 ==> eqF2 ==> eqF2 ==> eqMN) signed_areaM.
Proof. intros p p' Hp q q' Hq r r' Hr; unfold signed_areaM; rewrite Hp, Hq, Hr; reflexivity. Qed.

#[export] Instance signed_ratioM_morphism :
  Proper (eqF2 ==> eqF2 ==> eqF2 ==> eqF2 ==> eqMN) signed_ratioM.
Proof.
intros a a' Ha b b' Hb c c' Hc d d' Hd; apply eqMN_eqF2; unfold signed_ratioM.
split; simpl; rewrite Ha, Hb, Hc, Hd; reflexivity.
Qed.

(** ** Vectors and midpoints *)

Definition vplusM (u v : F2) : F2 := (fst u + fst v, snd u + snd v).
Definition vzeroM : F2 := (0, 0).
Definition midM (p q : F2) : F2 := ((fst p + fst q) / (1 + 1), (snd p + snd q) / (1 + 1)).

#[export] Instance vplusM_morphism : Proper (eqF2 ==> eqF2 ==> eqF2) vplusM.
Proof. intros [a b] [a' b'] [H1 H2] [c d] [c' d'] [H3 H4]; split; simpl in *;
       rewrite ?H1, ?H2, ?H3, ?H4; reflexivity. Qed.

#[export] Instance midM_morphism : Proper (eqF2 ==> eqF2 ==> eqF2) midM.
Proof. intros [a b] [a' b'] [H1 H2] [c d] [c' d'] [H3 H4]; split; simpl in *;
       rewrite ?H1, ?H2, ?H3, ?H4; reflexivity. Qed.

(** ** Points of the Tarski plane *)

(** The point A of the Tarski plane has the coordinates p. *)
Definition pt (A : Tpoint) : F2 := (cx A, cy A).
Definition atM (A : Tpoint) (p : F2) := eqF2 (pt A) p.

Lemma at_exists : forall p, exists A, atM A p.
Proof.
intros [x y]; destruct (point_of_F SS U1 U2 og x y) as [A [H1 H2]].
exists A; split; assumption.
Qed.

Lemma pt_eq : forall A B, eqF2 (pt A) (pt B) -> A = B.
Proof.
intros A B [H1 H2]; apply (d2_eq0 SS U1 U2 og); unfold d2, sqnF; simpl in *.
rewrite H1, H2; ring.
Qed.

Lemma at_unique : forall A B p, atM A p -> atM B p -> A = B.
Proof. intros A B p HA HB; apply pt_eq; unfold atM in *; rewrite HA, HB; reflexivity. Qed.

Lemma at_pt : forall A, atM A (pt A).
Proof. intro; unfold atM; reflexivity. Qed.

#[export] Instance atM_morphism : Proper (eq ==> eqF2 ==> iff) atM.
Proof. intros A A' HA p p' Hp; subst; unfold atM; rewrite Hp; reflexivity. Qed.

(** The predicates on points of the Tarski plane, on coordinates. *)
Definition lift2 (R : Tpoint -> Tpoint -> Prop) p q :=
  exists A B, atM A p /\ atM B q /\ R A B.
Definition lift3 (R : Tpoint -> Tpoint -> Tpoint -> Prop) p q r :=
  exists A B C, atM A p /\ atM B q /\ atM C r /\ R A B C.
Definition lift4 (R : Tpoint -> Tpoint -> Tpoint -> Tpoint -> Prop) p q r s :=
  exists A B C D, atM A p /\ atM B q /\ atM C r /\ atM D s /\ R A B C D.
Definition lift6 (R : Tpoint -> Tpoint -> Tpoint -> Tpoint -> Tpoint -> Tpoint -> Prop)
  p q r s t u :=
  exists A B C D E F, atM A p /\ atM B q /\ atM C r /\ atM D s /\ atM E t /\ atM F u /\
    R A B C D E F.

Lemma lift3_pt : forall R A B C, lift3 R (pt A) (pt B) (pt C) <-> R A B C.
Proof.
intros R A B C; split; [|intro H; exists A, B, C; repeat (split; [apply at_pt|]); exact H].
intros [A' [B' [C' [HA [HB [HC H]]]]]].
rewrite (at_unique A' A (pt A)), (at_unique B' B (pt B)), (at_unique C' C (pt C)) in H;
  first [exact H|assumption|apply at_pt].
Qed.

Lemma lift4_pt : forall R A B C D, lift4 R (pt A) (pt B) (pt C) (pt D) <-> R A B C D.
Proof.
intros R A B C D; split; [|intro H; exists A, B, C, D; repeat (split; [apply at_pt|]); exact H].
intros [A' [B' [C' [D' [HA [HB [HC [HD H]]]]]]]].
rewrite (at_unique A' A (pt A)), (at_unique B' B (pt B)), (at_unique C' C (pt C)),
  (at_unique D' D (pt D)) in H; first [exact H|assumption|apply at_pt].
Qed.

Lemma lift6_pt : forall R A B C D E F,
  lift6 R (pt A) (pt B) (pt C) (pt D) (pt E) (pt F) <-> R A B C D E F.
Proof.
intros R A B C D E F; split; [|intro H; exists A, B, C, D, E, F; repeat (split; [apply at_pt|]); exact H].
intros [A' [B' [C' [D' [E' [F' [HA [HB [HC [HD [HE [HF H]]]]]]]]]]]].
rewrite (at_unique A' A (pt A)), (at_unique B' B (pt B)), (at_unique C' C (pt C)),
  (at_unique D' D (pt D)), (at_unique E' E (pt E)), (at_unique F' F (pt F)) in H;
  first [exact H|assumption|apply at_pt].
Qed.

Lemma lift3_morphism : forall R p p' q q' r r', eqF2 p p' -> eqF2 q q' -> eqF2 r r' ->
  lift3 R p q r -> lift3 R p' q' r'.
Proof.
intros R p p' q q' r r' Hp Hq Hr [A [B [C [HA [HB [HC H]]]]]].
exists A, B, C; rewrite <- Hp, <- Hq, <- Hr; auto.
Qed.

Lemma lift4_morphism : forall R p p' q q' r r' s s',
  eqF2 p p' -> eqF2 q q' -> eqF2 r r' -> eqF2 s s' ->
  lift4 R p q r s -> lift4 R p' q' r' s'.
Proof.
intros R p p' q q' r r' s s' Hp Hq Hr Hs [A [B [C [D [HA [HB [HC [HD H]]]]]]]].
exists A, B, C, D; rewrite <- Hp, <- Hq, <- Hr, <- Hs; auto.
Qed.

Lemma lift6_morphism : forall R p p' q q' r r' s s' t t' u u',
  eqF2 p p' -> eqF2 q q' -> eqF2 r r' -> eqF2 s s' -> eqF2 t t' -> eqF2 u u' ->
  lift6 R p q r s t u -> lift6 R p' q' r' s' t' u'.
Proof.
intros R p p' q q' r r' s s' t t' u u' Hp Hq Hr Hs Ht Hu
  [A [B [C [D [E [F [HA [HB [HC [HD [HE [HF H]]]]]]]]]]]].
exists A, B, C, D, E, F; rewrite <- Hp, <- Hq, <- Hr, <- Hs, <- Ht, <- Hu; tauto.
Qed.

(** ** The predicates *)

Definition notAllCollinear4 A B C D := notAllCollinear A B C D.

Definition footT X Y U Z :=
  U <> Z /\ collinear X U Z /\ (X = Y \/ perpendicular X Y U Z).

Definition quadrilateralT X Y Z U :=
  ~ collinear X Y Z /\ ~ collinear Y Z U /\ ~ collinear Z U X /\ ~ collinear U X Y.

Definition parallelogramT A B C D :=
  parallel A B C D /\ parallel A D B C /\ ~ collinear A B C.

Definition rectangleT A B C D := parallelogramT A B C D /\ perpendicular A B B C.

Definition squareT A B C D := rectangleT A B C D /\ congruent A B B C.

(** A, B, C and D are four distinct points of a line and (A, B; C, D) is a
    harmonic division: AC / CB = - AD / DB as signed ratios, that is
    AC . DB + AD . CB = 0. *)
Definition harmonicT A B C D :=
  A <> B /\ A <> C /\ A <> D /\ B <> C /\ B <> D /\ C <> D /\
  collinear A B C /\ collinear A B D /\
  dt2 (sub2 (pt A) (pt C)) (sub2 (pt D) (pt B)) +
  dt2 (sub2 (pt A) (pt D)) (sub2 (pt C) (pt B)) =F= 0.

Definition ADGlib_model : ADGlib_signature.ADGlib_signature := {|
  ADGlib_signature.Point := F2; ADGlib_signature.Dir := F2; ADGlib_signature.Angle := F2; ADGlib_signature.Num := F2; ADGlib_signature.Vec := F2;
  ADGlib_signature.eqP := eqF2; ADGlib_signature.eqD := eqProj; ADGlib_signature.eqA := eqProj; ADGlib_signature.eqN := eqMN; ADGlib_signature.eqV := eqF2;
  ADGlib_signature.direction := fun a b => dirnM (lineM a b);
  ADGlib_signature.fullAngleLines := falM;
  ADGlib_signature.fullAngle := fun a b c d => falM (dirnM (lineM a b)) (dirnM (lineM c d));
  ADGlib_signature.plus := plusM;
  ADGlib_signature.inverse := inverseM;
  ADGlib_signature.deg_0 := deg0M;
  ADGlib_signature.deg_90 := deg90M;
  ADGlib_signature.length := lengthM;
  ADGlib_signature.ratio := ratioM;
  ADGlib_signature.times := timesM;
  ADGlib_signature.reciprocal := reciprocalM;
  ADGlib_signature.negate := negateM;
  ADGlib_signature.one := oneM;
  ADGlib_signature.r_1_1 := (1, 0);
  ADGlib_signature.r_1_2 := (1 / (1 + 1), 0);
  ADGlib_signature.r_2_1 := (1 + 1, 0);
  ADGlib_signature.r_1_4 := (1 / ((1 + 1) * (1 + 1)), 0);
  ADGlib_signature.r_4_1 := ((1 + 1) * (1 + 1), 0);
  ADGlib_signature.signedRatio := signed_ratioM;
  ADGlib_signature.signedAreaTriangle := signed_areaM;
  ADGlib_signature.vec := sub2;
  ADGlib_signature.vplus := vplusM;
  ADGlib_signature.vzero := vzeroM;
  ADGlib_signature.not_equal := fun p q => ~ eqF2 p q;
  ADGlib_signature.nonzero := nonzeroM;
  ADGlib_signature.collinear := lift3 collinear;
  ADGlib_signature.not_collinear := lift3 (fun A B C => ~ collinear A B C);
  ADGlib_signature.between := lift3 between;
  ADGlib_signature.not_between := lift3 (fun A B C => ~ between A B C);
  ADGlib_signature.betweenNonStrict := lift3 betweenNonStrict;
  ADGlib_signature.triangleNdg := lift3 (fun A B C => ~ collinear A B C);
  ADGlib_signature.isoscelesStrict := lift3 (fun X Y Z => congruent X Y Y Z);
  ADGlib_signature.rightAngle := lift3 (fun X Y Z => perpendicular X Y Y Z);
  ADGlib_signature.midpoint := lift3 midpoint;
  ADGlib_signature.not_collinear4 := lift4 notAllCollinear4;
  ADGlib_signature.congruent := lift4 congruent;
  ADGlib_signature.parallel := lift4 parallel;
  ADGlib_signature.perpendicular := lift4 perpendicular;
  ADGlib_signature.not_parallel := lift4 (fun A B C D => ~ parallel A B C D);
  ADGlib_signature.not_perpendicular := lift4 (fun A B C D => ~ perpendicular A B C D);
  ADGlib_signature.foot := lift4 footT;
  ADGlib_signature.concyclic := lift4 Definitions.concyclic;
  ADGlib_signature.circumcenter := lift4 circumcenter;
  ADGlib_signature.between_4 := lift4 (fun X Y Z U => between X Y Z /\ between Y Z U);
  ADGlib_signature.harmonic := lift4 harmonicT;
  ADGlib_signature.quadrilateral := lift4 quadrilateralT;
  ADGlib_signature.parallelogram := lift4 parallelogramT;
  ADGlib_signature.rectangle := lift4 rectangleT;
  ADGlib_signature.square := lift4 squareT;
  ADGlib_signature.oppositeSides := lift4 oppositeSides;
  ADGlib_signature.sameSide := lift4 sameSide;
  ADGlib_signature.not_opposite_sides := lift4 (fun A B C D => ~ oppositeSides A B C D);
  ADGlib_signature.similarTrianglesDirectly := lift6 similarTrianglesDirect;
  ADGlib_signature.similarTrianglesOppositely := lift6 similarTrianglesReverse;
  ADGlib_signature.congruentTrianglesDirectly := lift6 congruentTrianglesDirect;
  ADGlib_signature.congruentTrianglesOppositely := lift6 congruentTrianglesReverse;
  ADGlib_signature.similarTriangles := lift6 (fun A B C P Q R => similarTriangles A B C P Q R /\ ~ collinear A B C);
  ADGlib_signature.sameOrientation := lift6 sameOrientation;
  ADGlib_signature.sameBetweenness := lift6 (fun A B C D E F => between A B C <-> between D E F);
  ADGlib_signature.sameAngleType := lift6 sameRelativePosition;
  ADGlib_signature.congruentTriangles := lift6 congruentTriangles;
  ADGlib_signature.congruent_directed_angles := fun a b c d e f g h =>
    eqProj (falM (dirnM (lineM a b)) (dirnM (lineM c d))) (falM (dirnM (lineM e f)) (dirnM (lineM g h)));
  ADGlib_signature.same_ratio := fun a b c d e f g h =>
    eqMN (ratioM (lengthM a b) (lengthM c d)) (ratioM (lengthM e f) (lengthM g h))
|}.

End ADGlib_model.
