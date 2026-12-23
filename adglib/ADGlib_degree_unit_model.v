(** * Angles of k degrees in the model of ADGlib, with a unit of G degrees

    The axioms of ADGlib relate few constants [deg_k]: 30, 60, 120 and 150 to
    the right angle, 10, 20, 50, ... to each other and to 30, 63, 117 and 153
    to the right angle, 1 to 5 to each other.  So they hold in the model for
    other values than the multiples of an angle of one degree.  Let G divide
    90, G m = 90, and let u be an angle with m u = 90 degrees (the unit, G
    degrees).  The multiples G j of G are interpreted by j u, and the
    other constants by any values that satisfy the axioms ([unit_index]);
    the axioms are checked by computation, modulo 2 m ([unit_relations]).

    The unit comes from the hypotheses: an angle of k degrees contains, by
    definition, an angle of G = gcd(k, 90) degrees.  With this unit,
    [lineAngleDegrees (G j)] is the angle j u in the model
    ([lineAngleDegrees_unit]).  So a theorem on angles of k degrees needs no
    continuity axiom, even when the angles cannot be constructed with ruler
    and compass (20 degrees): its hypotheses provide them. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import ADGlib.ADGlib_field.
Require Import ADGlib.ADGlib_model.
Require Import ADGlib.ADGlib_bridges.
Require Import ADGlib.ADGlib_algebra.
Require Import ADGlib.ADGlib_constants_lemmas.
Require Import ADGlib.ADGlib_angle_degrees.
Require Import ADGlib.ADGlib_line_angle_degrees.
Require Import ADGlib.ADGlib_degrees_model.
Require Import ADGlib.ADGlib_signature.
Require Import ADGlib.ADGlib_constant_symbols.
Require ADGlib.ADGlib_euclidean_constants ADGlib.ADGlib_euclidean_2D_constants.
Require ADGlib.ADGlib_euclidean_constants_GeoCoq.
Require ADGlib.ADGlib_instances.
From Stdlib Require Import Morphisms Setoid Arith Lia List Bool.
Import GeoCoq.Axioms.tarski_axioms GeoCoq.Axioms.Definitions.

(** ** The relations between the constants *)

(** The axioms on the constants: (a, b, c) for deg_a + deg_b = deg_c;
    (a, b, 0) also for the inverse of deg_a. *)
Definition degree_relations : list (nat * nat * nat) :=
  ((15, 165, 0) :: (20, 160, 0) :: (30, 150, 0) :: (63, 117, 0) :: (70, 110, 0) ::
   (150, 30, 0) :: (30, 90, 120) :: (50, 160, 30) :: (110, 120, 50) :: (117, 153, 90) ::
   (150, 90, 60) :: (150, 150, 120) :: (160, 100, 80) :: (160, 120, 100) :: (1, 1, 2) ::
   (2, 1, 3) :: (3, 1, 4) :: (4, 1, 5) :: (60, 120, 0) :: (120, 60, 0) ::
   (160, 20, 0) :: (30, 120, 150) :: (60, 60, 120) :: (120, 120, 60) :: (150, 10, 160) ::
   (150, 60, 30) :: (90, 90, 0) :: (90, 90, 0) :: (0, 90, 90) :: (90, 0, 90) :: nil)%nat.

Definition unit_relations (m : nat) (n : nat -> nat) : bool :=
  (n 0 =? 0)%nat && (n 90 =? m)%nat && negb (m =? 0)%nat &&
  forallb (fun r => match r with (a, b, c) =>
             ((n a + n b) mod (2 * m) =? n c mod (2 * m))%nat end) degree_relations.

(** The constant deg_k is [unit_index G k] times the unit: k / G when G divides
    k; otherwise deg_20 = 0, deg_30 is 30 degrees, or 90 degrees when G does
    not divide 30, and the others follow. *)
Definition unit_index (G k : nat) : nat :=
  let among l := existsb (Nat.eqb k) l in
  (if k mod G =? 0 then k / G
   else if 30 mod G =? 0 then
     if among (10 :: 50 :: nil) then 30 / G
     else if among (70 :: 110 :: 153 :: nil) then 90 / G
     else if among (80 :: 100 :: nil) then 120 / G else 0
   else if among (10 :: 30 :: 50 :: 70 :: 110 :: 150 :: 153 :: nil) then 90 / G else 0)%nat.

Lemma unit_relations_check :
  forallb (fun G => unit_relations (90 / G) (unit_index G)) (1 :: 6 :: 9 :: 10 :: 15 :: 18 :: 30 :: 45 :: 90 :: nil)
  = true.
Proof. vm_compute; reflexivity. Qed.

Section ADGlib_degree_unit_model.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation pt := (pt SS U1 U2 og).
Local Notation d X Y := (dirnM (lineM (pt X) (pt Y))).

Local Open Scope nat_scope.

(** ** The unit given by an angle of k degrees *)

Theorem lineAngleDegrees_unit : forall k A B C D, lineAngleDegrees k A B C D ->
  forall G m, Nat.gcd k 90 = G -> G * m = 90 ->
  exists u, eqProj (powA u m) deg90M /\
    forall j, (1 <=? j) && (j <? 2 * m) = true -> forall A B C D,
      lineAngleDegrees (G * j) A B C D <->
      A <> B /\ C <> D /\ eqProj (falM (d A B) (d C D)) (powA u j).
Proof.
intros k A0 B0 C0 D0 [Hk [V [HV _]]] G m HGk HG.
assert (HA : angleDegrees k PB PA V) by (destruct HV as [[_ [HA _]]|[H _]]; [assumption|lia]).
destruct (unit_rays k PB PA V ltac:(lia) HA G m HGk HG PA PB PC PA_PB_PC_ncol)
  as [f [Hf0 [Hd [HP [HE Hf]]]]].
assert (Hm : 1 <= m) by (destruct m; lia).
assert (Hd' : forall i, i <= 2 * m -> PA <> f i) by (intros i Hi H; apply (Hd i Hi); auto).
set (u := falM (d PA (f 0)) (d PA (f 1))).
assert (Hstep : forall i, i + 2 <= 2 * m ->
          eqProj (falM (d PA (f i)) (d PA (f (S i)))) (falM (d PA (f (S i))) (d PA (f (S (S i)))))).
{ intros i Hi; apply (fal_equalLineAngles SS U1 U2 og); try (apply Hd'; lia).
  apply HE, Hi. }
assert (Hcons : forall i, S i <= 2 * m -> eqProj (falM (d PA (f i)) (d PA (f (S i)))) u).
{ intro i; induction i as [|i IH]; intro Hi; [reflexivity|].
  rewrite <- (IH ltac:(lia)); symmetry; apply Hstep; lia. }
assert (Hj : forall j, j <= 2 * m -> eqProj (falM (d PA (f 0)) (d PA (f j))) (powA u j)).
{ intro j; induction j as [|j IH]; intro Hj; [apply falM_refl|].
  rewrite <- (falM_chasles _ (d PA (f j))); cbn [powA].
  rewrite (IH ltac:(lia)), (Hcons j ltac:(lia)); reflexivity. }
exists u; split.
- rewrite <- (Hj m ltac:(lia)); apply falM_rot.
  apply (proj2 (dirn_perpendicular SS U1 U2 og PA (f m) PA (f 0)
                  (Hd' m ltac:(lia)) (Hd' 0 ltac:(lia)))).
  apply perp_sym; rewrite Hf0; exact HP.
- intros j Hjm A B C D; apply andb_prop in Hjm; destruct Hjm as [Hj1 Hj2].
  apply Nat.leb_le in Hj1; apply Nat.ltb_lt in Hj2.
  destruct (Hf j ltac:(lia)) as [HAj HOS].
  rewrite (lineAngleDegrees_ray (G * j) (f j) ltac:(nia) HAj HOS), <- Hf0.
  split.
  + intro H; assert (HAB := proj1 H); assert (HCD := proj1 (proj2 H)).
    split; [assumption|split; [assumption|]].
    rewrite <- (Hj j ltac:(lia)).
    apply (fal_equalLineAngles SS U1 U2 og); try assumption; apply Hd'; lia.
  + intros [HAB [HCD H]].
    rewrite <- (Hj j ltac:(lia)) in H.
    apply (fal_equalLineAngles SS U1 U2 og) in H; try assumption; apply Hd'; lia.
Qed.

(** ** The constants *)

Variable n : nat -> nat.
Variable u : F2.

Local Open Scope FAScope.
Local Open Scope ADGlib_scope.

#[local] Instance ADGM : ADGlib_signature := ADGlib_model SS U1 U2 og.

(** The lengths and the ratios are those of [ADGC]. *)
Let ADGC1 := ADGlib.ADGlib_euclidean_constants_GeoCoq.ADGC SS U1 U2 og (OneF, OneF).

Definition ADGU : ADGlib_constant_symbols := {|
  ADGlib_constant_symbols.deg_1 := powA u (n 1);
  ADGlib_constant_symbols.deg_2 := powA u (n 2);
  ADGlib_constant_symbols.deg_3 := powA u (n 3);
  ADGlib_constant_symbols.deg_4 := powA u (n 4);
  ADGlib_constant_symbols.deg_5 := powA u (n 5);
  ADGlib_constant_symbols.deg_10 := powA u (n 10);
  ADGlib_constant_symbols.deg_15 := powA u (n 15);
  ADGlib_constant_symbols.deg_20 := powA u (n 20);
  ADGlib_constant_symbols.deg_30 := powA u (n 30);
  ADGlib_constant_symbols.deg_45 := powA u (n 45);
  ADGlib_constant_symbols.deg_50 := powA u (n 50);
  ADGlib_constant_symbols.deg_60 := powA u (n 60);
  ADGlib_constant_symbols.deg_63 := powA u (n 63);
  ADGlib_constant_symbols.deg_70 := powA u (n 70);
  ADGlib_constant_symbols.deg_80 := powA u (n 80);
  ADGlib_constant_symbols.deg_100 := powA u (n 100);
  ADGlib_constant_symbols.deg_108 := powA u (n 108);
  ADGlib_constant_symbols.deg_110 := powA u (n 110);
  ADGlib_constant_symbols.deg_117 := powA u (n 117);
  ADGlib_constant_symbols.deg_120 := powA u (n 120);
  ADGlib_constant_symbols.deg_130 := powA u (n 130);
  ADGlib_constant_symbols.deg_135 := powA u (n 135);
  ADGlib_constant_symbols.deg_150 := powA u (n 150);
  ADGlib_constant_symbols.deg_153 := powA u (n 153);
  ADGlib_constant_symbols.deg_160 := powA u (n 160);
  ADGlib_constant_symbols.deg_165 := powA u (n 165);
  ADGlib_constant_symbols.deg_170 := powA u (n 170);
  ADGlib_constant_symbols.l_2_1 := @ADGlib_constant_symbols.l_2_1 _ ADGC1;
  ADGlib_constant_symbols.l_3_1 := @ADGlib_constant_symbols.l_3_1 _ ADGC1;
  ADGlib_constant_symbols.l_4_1 := @ADGlib_constant_symbols.l_4_1 _ ADGC1;
  ADGlib_constant_symbols.l_6_1 := @ADGlib_constant_symbols.l_6_1 _ ADGC1;
  ADGlib_constant_symbols.l_8_1 := @ADGlib_constant_symbols.l_8_1 _ ADGC1;
  ADGlib_constant_symbols.l_12_1 := @ADGlib_constant_symbols.l_12_1 _ ADGC1;
  ADGlib_constant_symbols.l_16_1 := @ADGlib_constant_symbols.l_16_1 _ ADGC1;
  ADGlib_constant_symbols.r_1_3 := @ADGlib_constant_symbols.r_1_3 _ ADGC1;
  ADGlib_constant_symbols.r_2_3 := @ADGlib_constant_symbols.r_2_3 _ ADGC1;
  ADGlib_constant_symbols.r_3_1 := @ADGlib_constant_symbols.r_3_1 _ ADGC1;
  ADGlib_constant_symbols.r_3_4 := @ADGlib_constant_symbols.r_3_4 _ ADGC1
|}.

Variable m : nat.
Hypothesis Hn : unit_relations m n = true.
Hypothesis Hu : eqProj (powA u m) deg90M.

Lemma powA_mod_unit : m <> 0%nat -> forall i, eqProj (powA u i) (powA u (i mod (2 * m))).
Proof.
intros Hm i.
assert (H0 : eqProj (powA u (2 * m)) deg0M).
{ replace (2 * m)%nat with (m + m)%nat by lia; rewrite <- powA_add, Hu; apply deg90_twice. }
assert (H : forall q, eqProj (powA u (2 * m * q)) deg0M).
{ induction q as [|q IH]; [rewrite Nat.mul_0_r; reflexivity|].
  rewrite Nat.mul_succ_r, <- powA_add, IH, H0; apply plus_zero_M. }
rewrite (Nat.div_mod i (2 * m)) at 1 by lia.
rewrite <- powA_add, H, plus_comm_M; apply plus_zero_M.
Qed.

Lemma unit_facts : n 0%nat = 0%nat /\ n 90%nat = m /\ forall a b c, In (a, b, c) degree_relations ->
  eqProj (plusM (powA u (n a)) (powA u (n b))) (powA u (n c)).
Proof.
assert (H := Hn); unfold unit_relations in H.
apply andb_prop in H; destruct H as [H H4]; apply andb_prop in H; destruct H as [H H3].
apply andb_prop in H; destruct H as [H1 H2]; apply Nat.eqb_eq in H1, H2.
apply negb_true_iff, Nat.eqb_neq in H3.
split; [assumption|split; [assumption|]]; intros a b c HIn.
rewrite forallb_forall in H4; specialize (H4 _ HIn); cbn beta iota in H4; apply Nat.eqb_eq in H4.
rewrite powA_add, (powA_mod_unit H3), H4, <- (powA_mod_unit H3); reflexivity.
Qed.

Lemma deg0_unit : eqProj deg0M (powA u (n 0%nat)).
Proof. rewrite (proj1 unit_facts); reflexivity. Qed.

Lemma deg90_unit : eqProj deg90M (powA u (n 90%nat)).
Proof. rewrite (proj1 (proj2 unit_facts)); symmetry; exact Hu. Qed.

Lemma rel_plus : forall a b c, In (a, b, c) degree_relations ->
  forall x y z, eqProj x (powA u (n a)) -> eqProj y (powA u (n b)) -> eqProj z (powA u (n c)) ->
  eqProj (plusM x y) z.
Proof. intros a b c H x y z Hx Hy Hz; rewrite Hx, Hy, Hz; apply (proj2 (proj2 unit_facts)), H. Qed.

Lemma rel_inv : forall a b, In (a, b, 0%nat) degree_relations ->
  forall x y, eqProj x (powA u (n a)) -> eqProj y (powA u (n b)) -> eqProj (inverseM x) y.
Proof.
intros a b H x y Hx Hy; apply inverse_unique, (rel_plus a b 0%nat); try assumption; apply deg0_unit.
Qed.

Ltac rel t := cbn; apply t; [cbv; tauto|first [apply deg0_unit|apply deg90_unit|reflexivity]..].

Theorem ADGlib_constants_unit :
  ADGlib.ADGlib_instances.ADGlib_constants_of (ADGlib_model SS U1 U2 og) ADGU.
Proof.
split.
- assert (H := ADGlib.ADGlib_euclidean_constants_GeoCoq.ADGlib_euclidean_constants_from_GeoCoq
                 SS U1 U2 og (OneF, OneF)).
  constructor.
  + exact (@ADGlib.ADGlib_euclidean_constants.len_x_l8_of_one _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.len_l16_x_of_one _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.ratio_mul_x_x_l2 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.ratio_mul_x_l4_l8 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.ratio_mul_x_l6_l4 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.ratio_mul_l16_x_x _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.ratio_mul_l16_x_l16 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.recip_r1_4 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.ratio_l2_l3 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.ratio_l4_l6 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.ratio_l6_l6 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.ratio_l8_l4 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.ratio_l12_l16 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.r1_2_times_r1_2 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.ratio_l4_l2 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.r1_4_times_r2_1 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.nz_l3 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.nz_l4 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.nz_l6 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.nz_l12 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.ratio_l16_l16_one _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.r1_2_times_r2_1 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.recip_r2_1 _ _ H).
  + exact (@ADGlib.ADGlib_euclidean_constants.one_r1_1 _ _ H).
- constructor.
  + (* inv_d15 *) rel (rel_inv 15 165).
  + (* inv_d20 *) rel (rel_inv 20 160).
  + (* inv_d30 *) rel (rel_inv 30 150).
  + (* inv_d63 *) rel (rel_inv 63 117).
  + (* inv_d70 *) rel (rel_inv 70 110).
  + (* inv_d150 *) rel (rel_inv 150 30).
  + (* d30_plus_d90 *) rel (rel_plus 30 90 120).
  + (* d50_plus_d160 *) rel (rel_plus 50 160 30).
  + (* d110_plus_d120 *) rel (rel_plus 110 120 50).
  + (* d117_plus_d153 *) rel (rel_plus 117 153 90).
  + (* d150_plus_d90 *) rel (rel_plus 150 90 60).
  + (* d150_plus_d150 *) rel (rel_plus 150 150 120).
  + (* d160_plus_d100 *) rel (rel_plus 160 100 80).
  + (* d160_plus_d120 *) rel (rel_plus 160 120 100).
  + (* d1_plus_d1 *) rel (rel_plus 1 1 2).
  + (* d2_plus_d1 *) rel (rel_plus 2 1 3).
  + (* d3_plus_d1 *) rel (rel_plus 3 1 4).
  + (* d4_plus_d1 *) rel (rel_plus 4 1 5).
  + (* inv_d60 *) rel (rel_inv 60 120).
  + (* inv_d120 *) rel (rel_inv 120 60).
  + (* inv_d160 *) rel (rel_inv 160 20).
  + (* d30_plus_d120 *) rel (rel_plus 30 120 150).
  + (* d60_plus_d60 *) rel (rel_plus 60 60 120).
  + (* d120_plus_d120 *) rel (rel_plus 120 120 60).
  + (* d150_plus_d10 *) rel (rel_plus 150 10 160).
  + (* d150_plus_d60 *) rel (rel_plus 150 60 30).
  + (* inv_d90 *) rel (rel_inv 90 90).
  + (* d90_plus_d90 *) rel (rel_plus 90 90 0).
  + (* d0_plus_d90 *) rel (rel_plus 0 90 90).
  + (* d90_plus_d0 *) rel (rel_plus 90 0 90).
Qed.

End ADGlib_degree_unit_model.
