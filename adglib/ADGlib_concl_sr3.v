(** * Products of three signed ratios in the model of ADGlib

    The conclusions of Ceva's and Menelaus' theorems are products of three
    signed ratios a_i b_i / b_i c_i (the vector a_i b_i is r_i times the
    vector b_i c_i, a_i, b_i, c_i collinear):
      r1 r2 r3 = eps, with eps = 1 or eps = -1.
    In the Tarski plane, this is
    - the absolute value: |r1| = |b2c2 / a2b2| |b3c3 / a3b3|, stated with an
      auxiliary segment UV with UV / b3c3 = b2c2 / a2b2 and
      a1b1 / b1c1 = UV / a3b3 ([equalRatios]);
    - the sign: r_i > 0 iff b_i is between a_i and c_i, and the product is
      positive iff the number of negative ratios is even.
    [sr3_one_concl] (eps = 1) and [sr3_neg_concl] (eps = -1) transport the
    conclusion in the model to this conclusion over the points. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.full_angles_coordinates.
Require Import GeoCoq.Main.Annexes.ordered_field_coordinates.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import GeoCoq.Main.Annexes.ratios.
Require Import GeoCoq.Main.Annexes.full_angles_theorems.
Require Import ADGlib.ADGlib_field.
Require Import ADGlib.ADGlib_model.
Require Import ADGlib.ADGlib_bridges.
Require Import ADGlib.ADGlib_signed_model.
From Stdlib Require Import NsatzTactic Ring Field Morphisms Setoid.

Local Open Scope FAScope.

Section ADGlib_concl_sr3.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Add Ring ADGlibRingC : ringF.
Add Field ADGlibFieldC : fieldF.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

Local Notation pt := (pt SS U1 U2 og).
Local Notation cx := (full_angles_coordinates.cx SS U1 U2 og).
Local Notation cy := (full_angles_coordinates.cy SS U1 U2 og).
Local Notation D2 := (d2 SS U1 U2 og).

(** The signed ratio ab / bc is m: the vector ab is m bc, the square of ab
    is m^2 times the square of bc, and m > 0 iff b is between a and c. *)
Lemma sr_abc : forall a b c, collinear a b c -> a <> b -> b <> c ->
  exists m, ~ m =F= 0 /\
    eqMN (signed_ratioM (pt a) (pt b) (pt b) (pt c)) (m, 0) /\
    D2 a b =F= m * m * D2 b c /\
    (between a b c <-> PosF m).
Proof.
intros a b c HCol Hab Hbc.
assert (HCol' : collinear b c a) by Col.
destruct (col_scale SS U1 U2 og b a c HCol' Hbc) as [k [Hx Hy]].
assert (Hk := scale_nz SS U1 U2 og b a c k (fun h => Hab (eq_sym h)) Hx Hy).
assert (Hmk : ~ - k =F= 0) by (apply oppF_neq0', Hk).
assert (Hx' : cx b - cx a =F= - k * (cx c - cx b)) by
  (setoid_replace (cx b - cx a) with (- (cx a - cx b)) by ring; rewrite Hx; ring).
assert (Hy' : cy b - cy a =F= - k * (cy c - cy b)) by
  (setoid_replace (cy b - cy a) with (- (cy a - cy b)) by ring; rewrite Hy; ring).
exists (- k); split; [exact Hmk|split; [|split]].
- apply (sr_value SS U1 U2 og a b b c (- k) Hbc Hmk); split; assumption.
- unfold d2, sqnF; rewrite Hx', Hy'; ring.
- rewrite <- (bet_scale SS U1 U2 og b a c k Hbc Hk Hx Hy).
  unfold between; split; [intros [H _]; exact H|intro H; split; [exact H|split; assumption]].
Qed.

(** The sign of a product of three nonzero numbers. *)
Lemma sign3 : forall m1 m2 m3, ~ m1 =F= 0 -> ~ m2 =F= 0 -> ~ m3 =F= 0 ->
  (PosF (m1 * m2 * m3) <-> ((PosF m1 <-> PosF m2) <-> PosF m3)).
Proof.
intros m1 m2 m3 H1 H2 H3.
assert (PP : forall x y, PosF x -> PosF y -> PosF (x * y)) by apply posF_mul.
assert (PN : forall x y, PosF x -> PosF (- y) -> PosF (- (x * y))) by apply posF_mul_neg.
assert (NP : forall x y, PosF (- x) -> PosF y -> PosF (- (x * y))).
{ intros x y Hx Hy; setoid_replace (- (x * y)) with (- x * y) by ring; apply posF_mul; assumption. }
assert (NN : forall x y, PosF (- x) -> PosF (- y) -> PosF (x * y)).
{ intros x y Hx Hy; setoid_replace (x * y) with (- x * - y) by ring; apply posF_mul; assumption. }
assert (Hn : forall x, PosF (- x) -> ~ PosF x) by (intros x Hm Hp; exact (posF_asym x Hp Hm)).
destruct (posF_trichotomy m1) as [Z|[S1|S1]]; [contradiction| |];
destruct (posF_trichotomy m2) as [Z|[S2|S2]]; try contradiction;
destruct (posF_trichotomy m3) as [Z|[S3|S3]]; try contradiction;
first [ assert (P : PosF (m1 * m2 * m3)) by eauto
      | assert (P : PosF (- (m1 * m2 * m3))) by eauto ];
repeat match goal with H : PosF (- ?x) |- _ => apply Hn in H end;
tauto.
Qed.

(** The common part: the absolute values and the sign. *)
Lemma sr3_concl : forall a1 b1 c1 a2 b2 c2 a3 b3 c3 eps,
  collinear a1 b1 c1 -> collinear a2 b2 c2 -> collinear a3 b3 c3 ->
  a1 <> b1 -> b1 <> c1 -> a2 <> b2 -> b2 <> c2 -> a3 <> b3 -> b3 <> c3 ->
  eps * eps =F= 1 ->
  eqMN (timesM (timesM (signed_ratioM (pt a1) (pt b1) (pt b1) (pt c1))
                       (signed_ratioM (pt a2) (pt b2) (pt b2) (pt c2)))
               (signed_ratioM (pt a3) (pt b3) (pt b3) (pt c3))) (eps, 0) ->
  (exists U V, equalRatios U V b3 c3 b2 c2 a2 b2 /\ equalRatios a1 b1 b1 c1 U V a3 b3) /\
  (PosF eps <-> ((between a1 b1 c1 <-> between a2 b2 c2) <-> between a3 b3 c3)).
Proof.
intros a1 b1 c1 a2 b2 c2 a3 b3 c3 eps HC1 HC2 HC3 H1 H1' H2 H2' H3 H3' He Hm.
destruct (sr_abc a1 b1 c1 HC1 H1 H1') as [m1 [N1 [E1 [D1 B1]]]].
destruct (sr_abc a2 b2 c2 HC2 H2 H2') as [m2 [N2 [E2 [D2' B2]]]].
destruct (sr_abc a3 b3 c3 HC3 H3 H3') as [m3 [N3 [E3 [D3 B3]]]].
rewrite E1, E2, E3 in Hm.
assert (Heps : ~ eps =F= 0) by (intro Z; apply oneF_neq0; rewrite <- He, Z; ring).
destruct Hm as [Hm _]; rewrite 2 nval_timesM, (nval_id (m1, 0) N1), (nval_id (m2, 0) N2),
  (nval_id (m3, 0) N3), (nval_id (eps, 0) Heps) in Hm; simpl in Hm.
split.
- destruct (at_exists SS U1 U2 og
              (cx b3 + (cx c3 - cx b3) / m2, cy b3 + (cy c3 - cy b3) / m2)) as [V [HVx HVy]].
  unfold ADGlib_model.pt in HVx, HVy; simpl in HVx, HVy.
  assert (DV : D2 b3 V =F= 1 / m2 * (1 / m2) * D2 b3 c3).
  { unfold d2, sqnF; rewrite HVx, HVy; field; assumption. }
  exists b3, V; split; apply (equalRatios_ER SS U1 U2 og); unfold ER;
    (split; [assumption|split; [assumption|]]).
  + rewrite DV, D2'; field; assumption.
  + rewrite D1, D3, DV.
    set (w := 1 / m2); assert (Hw : w * m2 =F= 1) by (unfold w; field; assumption).
    clearbody w; nsatz.
- rewrite B1, B2, B3, <- (sign3 m1 m2 m3 N1 N2 N3), Hm; reflexivity.
Qed.

Lemma sr3_one_concl : forall a1 b1 c1 a2 b2 c2 a3 b3 c3,
  collinear a1 b1 c1 -> collinear a2 b2 c2 -> collinear a3 b3 c3 ->
  a1 <> b1 -> b1 <> c1 -> a2 <> b2 -> b2 <> c2 -> a3 <> b3 -> b3 <> c3 ->
  eqMN (timesM (timesM (signed_ratioM (pt a1) (pt b1) (pt b1) (pt c1))
                       (signed_ratioM (pt a2) (pt b2) (pt b2) (pt c2)))
               (signed_ratioM (pt a3) (pt b3) (pt b3) (pt c3))) oneM ->
  (exists U V, equalRatios U V b3 c3 b2 c2 a2 b2 /\ equalRatios a1 b1 b1 c1 U V a3 b3) /\
  ((between a1 b1 c1 <-> between a2 b2 c2) <-> between a3 b3 c3).
Proof.
intros a1 b1 c1 a2 b2 c2 a3 b3 c3 HC1 HC2 HC3 H1 H1' H2 H2' H3 H3' Hm.
destruct (sr3_concl a1 b1 c1 a2 b2 c2 a3 b3 c3 1 HC1 HC2 HC3 H1 H1' H2 H2' H3 H3')
  as [HR HS]; [ring|exact Hm|].
split; [exact HR|apply HS, posF_one].
Qed.

Lemma sr3_neg_concl : forall a1 b1 c1 a2 b2 c2 a3 b3 c3,
  collinear a1 b1 c1 -> collinear a2 b2 c2 -> collinear a3 b3 c3 ->
  a1 <> b1 -> b1 <> c1 -> a2 <> b2 -> b2 <> c2 -> a3 <> b3 -> b3 <> c3 ->
  eqMN (timesM (timesM (signed_ratioM (pt a1) (pt b1) (pt b1) (pt c1))
                       (signed_ratioM (pt a2) (pt b2) (pt b2) (pt c2)))
               (signed_ratioM (pt a3) (pt b3) (pt b3) (pt c3))) (negateM oneM) ->
  (exists U V, equalRatios U V b3 c3 b2 c2 a2 b2 /\ equalRatios a1 b1 b1 c1 U V a3 b3) /\
  ~ ((between a1 b1 c1 <-> between a2 b2 c2) <-> between a3 b3 c3).
Proof.
intros a1 b1 c1 a2 b2 c2 a3 b3 c3 HC1 HC2 HC3 H1 H1' H2 H2' H3 H3' Hm.
assert (Hneg : eqMN (negateM oneM) (- (1), 0)).
{ unfold eqMN; rewrite nval_negateM, nval_oneM; simpl.
  rewrite ifzeroF_zero by reflexivity.
  rewrite nval_id by (simpl; apply oppF_neq0', oneF_neq0); simpl; split; reflexivity. }
rewrite Hneg in Hm.
destruct (sr3_concl a1 b1 c1 a2 b2 c2 a3 b3 c3 (- (1)) HC1 HC2 HC3 H1 H1' H2 H2' H3 H3')
  as [HR HS]; [ring|exact Hm|].
split; [exact HR|].
intro H; apply HS in H; apply (posF_asym 1 posF_one), H.
Qed.

(** ** Products of four signed ratios (generalized Menelaus) *)

Lemma sign2 : forall x y, ~ x =F= 0 -> ~ y =F= 0 -> (PosF (x * y) <-> (PosF x <-> PosF y)).
Proof.
intros x y Hx Hy.
assert (Hn : forall z, PosF (- z) -> ~ PosF z) by (intros z Hm Hp; exact (posF_asym z Hp Hm)).
destruct (posF_trichotomy x) as [Z|[S1|S1]]; [contradiction| |];
destruct (posF_trichotomy y) as [Z|[S2|S2]]; try contradiction.
- assert (P := posF_mul x y S1 S2); tauto.
- assert (P := posF_mul_neg x y S1 S2); apply Hn in P; apply Hn in S2; tauto.
- assert (P : PosF (- (x * y))) by
    (setoid_replace (- (x * y)) with (- x * y) by ring; apply posF_mul; assumption).
  apply Hn in P; apply Hn in S1; tauto.
- assert (P : PosF (x * y)) by
    (setoid_replace (x * y) with (- x * - y) by ring; apply posF_mul; assumption).
  apply Hn in S1; apply Hn in S2; tauto.
Qed.

Lemma sign4 : forall m1 m2 m3 m4, ~ m1 =F= 0 -> ~ m2 =F= 0 -> ~ m3 =F= 0 -> ~ m4 =F= 0 ->
  (PosF (m1 * m2 * m3 * m4) <-> (((PosF m1 <-> PosF m2) <-> PosF m3) <-> PosF m4)).
Proof.
intros m1 m2 m3 m4 H1 H2 H3 H4.
rewrite (sign2 (m1 * m2 * m3) m4); [|repeat apply mulF_neq0; assumption|assumption].
rewrite (sign3 m1 m2 m3 H1 H2 H3); reflexivity.
Qed.

Lemma sr4_concl : forall a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 eps,
  collinear a1 b1 c1 -> collinear a2 b2 c2 -> collinear a3 b3 c3 -> collinear a4 b4 c4 ->
  a1 <> b1 -> b1 <> c1 -> a2 <> b2 -> b2 <> c2 -> a3 <> b3 -> b3 <> c3 -> a4 <> b4 -> b4 <> c4 ->
  eps * eps =F= 1 ->
  eqMN (timesM (timesM (timesM (signed_ratioM (pt a1) (pt b1) (pt b1) (pt c1))
                               (signed_ratioM (pt a2) (pt b2) (pt b2) (pt c2)))
                       (signed_ratioM (pt a3) (pt b3) (pt b3) (pt c3)))
               (signed_ratioM (pt a4) (pt b4) (pt b4) (pt c4))) (eps, 0) ->
  (exists U V W Z, equalRatios U V b3 c3 b2 c2 a2 b2 /\ equalRatios W Z b4 c4 U V a3 b3 /\
                   equalRatios a1 b1 b1 c1 W Z a4 b4) /\
  (PosF eps <-> (((between a1 b1 c1 <-> between a2 b2 c2) <-> between a3 b3 c3) <-> between a4 b4 c4)).
Proof.
intros a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 eps HC1 HC2 HC3 HC4 H1 H1' H2 H2' H3 H3' H4 H4' He Hm.
destruct (sr_abc a1 b1 c1 HC1 H1 H1') as [m1 [N1 [E1 [D1 B1]]]].
destruct (sr_abc a2 b2 c2 HC2 H2 H2') as [m2 [N2 [E2 [D2' B2]]]].
destruct (sr_abc a3 b3 c3 HC3 H3 H3') as [m3 [N3 [E3 [D3 B3]]]].
destruct (sr_abc a4 b4 c4 HC4 H4 H4') as [m4 [N4 [E4 [D4 B4]]]].
rewrite E1, E2, E3, E4 in Hm.
assert (Heps : ~ eps =F= 0) by (intro Z; apply oneF_neq0; rewrite <- He, Z; ring).
destruct Hm as [Hm _]; rewrite 3 nval_timesM, (nval_id (m1, 0) N1), (nval_id (m2, 0) N2),
  (nval_id (m3, 0) N3), (nval_id (m4, 0) N4), (nval_id (eps, 0) Heps) in Hm; simpl in Hm.
assert (N23 : ~ m2 * m3 =F= 0) by (apply mulF_neq0; assumption).
split.
- destruct (at_exists SS U1 U2 og
              (cx b3 + (cx c3 - cx b3) / m2, cy b3 + (cy c3 - cy b3) / m2)) as [V [HVx HVy]].
  unfold ADGlib_model.pt in HVx, HVy; simpl in HVx, HVy.
  assert (DV : D2 b3 V =F= 1 / m2 * (1 / m2) * D2 b3 c3).
  { unfold d2, sqnF; rewrite HVx, HVy; field; assumption. }
  destruct (at_exists SS U1 U2 og
              (cx b4 + (cx c4 - cx b4) / (m2 * m3), cy b4 + (cy c4 - cy b4) / (m2 * m3)))
    as [Z [HZx HZy]].
  unfold ADGlib_model.pt in HZx, HZy; simpl in HZx, HZy.
  assert (DZ : D2 b4 Z =F= 1 / (m2 * m3) * (1 / (m2 * m3)) * D2 b4 c4).
  { unfold d2, sqnF; rewrite HZx, HZy; field; split; assumption. }
  exists b3, V, b4, Z; split; [|split]; apply (equalRatios_ER SS U1 U2 og); unfold ER;
    (split; [assumption|split; [assumption|]]).
  + rewrite DV, D2'; field; assumption.
  + rewrite DZ, D3, DV; field; split; assumption.
  + rewrite D1, D4, DZ.
    set (w := 1 / (m2 * m3)); assert (Hw : w * (m2 * m3) =F= 1) by (unfold w; field; split; assumption).
    clearbody w; nsatz.
- rewrite B1, B2, B3, B4, <- (sign4 m1 m2 m3 m4 N1 N2 N3 N4), Hm; reflexivity.
Qed.

Lemma sr4_one_concl : forall a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4,
  collinear a1 b1 c1 -> collinear a2 b2 c2 -> collinear a3 b3 c3 -> collinear a4 b4 c4 ->
  a1 <> b1 -> b1 <> c1 -> a2 <> b2 -> b2 <> c2 -> a3 <> b3 -> b3 <> c3 -> a4 <> b4 -> b4 <> c4 ->
  eqMN (timesM (timesM (timesM (signed_ratioM (pt a1) (pt b1) (pt b1) (pt c1))
                               (signed_ratioM (pt a2) (pt b2) (pt b2) (pt c2)))
                       (signed_ratioM (pt a3) (pt b3) (pt b3) (pt c3)))
               (signed_ratioM (pt a4) (pt b4) (pt b4) (pt c4))) oneM ->
  (exists U V W Z, equalRatios U V b3 c3 b2 c2 a2 b2 /\ equalRatios W Z b4 c4 U V a3 b3 /\
                   equalRatios a1 b1 b1 c1 W Z a4 b4) /\
  (((between a1 b1 c1 <-> between a2 b2 c2) <-> between a3 b3 c3) <-> between a4 b4 c4).
Proof.
intros a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 HC1 HC2 HC3 HC4 H1 H1' H2 H2' H3 H3' H4 H4' Hm.
destruct (sr4_concl a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 1 HC1 HC2 HC3 HC4 H1 H1' H2 H2' H3 H3' H4 H4')
  as [HR HS]; [ring|exact Hm|].
split; [exact HR|apply HS, posF_one].
Qed.

Lemma sr4_neg_concl : forall a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4,
  collinear a1 b1 c1 -> collinear a2 b2 c2 -> collinear a3 b3 c3 -> collinear a4 b4 c4 ->
  a1 <> b1 -> b1 <> c1 -> a2 <> b2 -> b2 <> c2 -> a3 <> b3 -> b3 <> c3 -> a4 <> b4 -> b4 <> c4 ->
  eqMN (timesM (timesM (timesM (signed_ratioM (pt a1) (pt b1) (pt b1) (pt c1))
                               (signed_ratioM (pt a2) (pt b2) (pt b2) (pt c2)))
                       (signed_ratioM (pt a3) (pt b3) (pt b3) (pt c3)))
               (signed_ratioM (pt a4) (pt b4) (pt b4) (pt c4))) (negateM oneM) ->
  (exists U V W Z, equalRatios U V b3 c3 b2 c2 a2 b2 /\ equalRatios W Z b4 c4 U V a3 b3 /\
                   equalRatios a1 b1 b1 c1 W Z a4 b4) /\
  ~ (((between a1 b1 c1 <-> between a2 b2 c2) <-> between a3 b3 c3) <-> between a4 b4 c4).
Proof.
intros a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 HC1 HC2 HC3 HC4 H1 H1' H2 H2' H3 H3' H4 H4' Hm.
assert (Hneg : eqMN (negateM oneM) (- (1), 0)).
{ unfold eqMN; rewrite nval_negateM, nval_oneM; simpl.
  rewrite ifzeroF_zero by reflexivity.
  rewrite nval_id by (simpl; apply oppF_neq0', oneF_neq0); simpl; split; reflexivity. }
rewrite Hneg in Hm.
destruct (sr4_concl a1 b1 c1 a2 b2 c2 a3 b3 c3 a4 b4 c4 (- (1)) HC1 HC2 HC3 HC4
            H1 H1' H2 H2' H3 H3' H4 H4') as [HR HS]; [ring|exact Hm|].
split; [exact HR|].
intro H; apply HS in H; apply (posF_asym 1 posF_one), H.
Qed.

End ADGlib_concl_sr3.
