(** * The axioms of the former ADGlib_unused.ax hold in the model of the Euclidean plane

    One lemma per axiom, in the model of a Euclidean Tarski plane with an
    orthonormal grid ([ADGlib_model.v]).  Since the split of TPTP-ADGlib by
    geometry, the axioms of ADGlib_unused.ax are in the files ADGlib_<geometry>.ax; the
    instances of their classes are in [ADGlib_<geometry>_GeoCoq.v]. *)

Require Import GeoCoq.Main.main.
Require Import ADGlib.ADGlib_tactics.
Require Import ADGlib.ADGlib_lemmas.
Require Import ADGlib.ADGlib_GM_lemmas.
Require Import ADGlib.ADGlib_area_lemmas.
Require Import ADGlib.ADGlib_constants_lemmas.
Require Import ADGlib.ADGlib_signature.
Require ADGlib.ADGlib_plane_core_GeoCoq.

(** The predicates of GeoCoq whose names are also those of predicates of
    ADGlib (the names of the ADG signature): in this file the names are those
    of ADGlib, and the proofs write the predicates of GeoCoq gc_<name>. *)
Local Notation gc_congruent := GeoCoq.Axioms.tarski_axioms.congruent (only parsing).
Local Notation gc_congruentTriangles := GeoCoq.Axioms.Definitions.congruentTriangles (only parsing).
Local Notation gc_oppositeSides := GeoCoq.Axioms.Definitions.oppositeSides (only parsing).
Local Notation gc_sameSide := GeoCoq.Axioms.Definitions.sameSide (only parsing).
Local Notation gc_rightAngle := GeoCoq.Axioms.Definitions.rightAngle (only parsing).
Local Notation gc_similarTriangles := GeoCoq.Axioms.Definitions.similarTriangles (only parsing).

Local Open Scope FAScope.
Local Open Scope ADGlib_scope.

Section ADGlib_plane_unused_GeoCoq.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

#[local] Instance ADGM : ADGlib_signature := ADGlib_model SS U1 U2 og.
#[local] Instance ADGME : ADGlib_equality := ADGlib_equality_GeoCoq SS U1 U2 og.

Add Ring ADGlibRingP : ringF.
Add Field ADGlibFieldP : fieldF.

Ltac prep := prepare ADGM SS U1 U2 og.

Local Notation pt := (pt SS U1 U2 og).

Lemma midM_comm : forall p q, eqF2 (midM p q) (midM q p).
Proof. intros; unfold midM; split; cbn [fst snd]; field; apply neq20. Qed.

Lemma concyclic_ncol2 : forall X A B C, Definitions.concyclic X A B C ->
  ~ Definitions.collinear A B C -> X <> A -> X <> B -> ~ Definitions.collinear X A B.
Proof.
intros X A B C [_ [O [O' [H1 [H2 [H3 H4]]]]]] HNCol HXA HXB; unfold onCircle in *.
apply (full_angles_ratios_properties.ncoll_of_circle O); [assumption|assumption| |CongR|CongR].
intro; subst; apply HNCol; Col.
Qed.

Lemma concyclic_ncol : forall X A B C, Definitions.concyclic X A B C ->
  A <> B -> A <> C -> B <> C -> ~ Definitions.collinear A B C.
Proof.
intros X A B C [_ [O [O' [H1 [H2 [H3 H4]]]]]] HAB HAC HBC; unfold onCircle in *.
apply (full_angles_ratios_properties.ncoll_of_circle O); auto; CongR.
Qed.

Lemma betS_sym : forall A B C, Definitions.between A B C -> Definitions.between C B A.
Proof.
intros A B C [H [H1 H2]]; split; [apply between_symmetry, H|split; auto].
Qed.

Lemma nac_sym0 : forall A B C D, notAllCollinear4 A B C D -> notAllCollinear4 B A C D.
Proof.
unfold notAllCollinear4, notAllCollinear; cbn.
intros A B C D [H|[H|[H|H]]]; [left|right; left|right; right; right|right; right; left];
  intro; apply H; Col.
Qed.

Lemma nac_sym1 : forall A B C D, notAllCollinear4 A B C D -> notAllCollinear4 B C D A.
Proof.
unfold notAllCollinear4, notAllCollinear; cbn.
intros A B C D [H|[H|[H|H]]]; [right; left|right; right; left|right; right; right|left];
  intro; apply H; Col.
Qed.

(** A direction perpendicular to CI, as the direction of a line CQ. *)
Lemma rot_dir_point : forall C I, C <> I -> exists Q, C <> Q /\
  eqProj (dirnM (lineM (pt C) (pt Q))) (rotM (dirnM (lineM (pt C) (pt I)))).
Proof.
intros C I HCI.
destruct (at_exists SS U1 U2 og (fst (pt C) - (snd (pt I) - snd (pt C)),
                                 snd (pt C) + (fst (pt I) - fst (pt C)))) as [Q HQ].
assert (HCQ : C <> Q).
  { intro; subst Q; apply (sq2_pt_nz SS U1 U2 og C I HCI).
    destruct HQ as [H1 H2]; cbn [fst snd] in *; unfold sq2, sub2; cbn [fst snd]; nsatz. }
exists Q; split; [assumption|].
unfold eqProj; rewrite (rotM_nrm _ (sq2_pt_nz SS U1 U2 og C I HCI)),
  (nrm_id _ (sq2_pt_nz SS U1 U2 og C Q HCQ)).
destruct HQ as [H1 H2]; unfold dirnM, lineM, sub2, cr2; cbn [fst snd] in *; nsatz.
Qed.

Lemma dirn_dt2_perp : forall A B C D, A <> B -> C <> D ->
  dt2 (nrm (dirnM (lineM (pt A) (pt B)))) (nrm (dirnM (lineM (pt C) (pt D)))) =F= 0 ->
  Definitions.perpendicular A B C D.
Proof.
intros A B C D HAB HCD H; rewrite (dirn_pt SS U1 U2 og A B HAB), (dirn_pt SS U1 U2 og C D HCD) in H.
apply (perpendicular_fdot SS U1 U2 og); split; [assumption|split; [assumption|exact H]].
Qed.

Lemma dirn_cr2_par : forall A B C D, A <> B -> C <> D ->
  cr2 (nrm (dirnM (lineM (pt A) (pt B)))) (nrm (dirnM (lineM (pt C) (pt D)))) =F= 0 ->
  Definitions.parallel A B C D.
Proof.
intros A B C D HAB HCD H; rewrite (dirn_pt SS U1 U2 og A B HAB), (dirn_pt SS U1 U2 og C D HCD) in H.
apply (parallel_fcross SS U1 U2 og); split; [assumption|split; [assumption|exact H]].
Qed.

Lemma sum90_M : forall U V W Z, eqProj (falM U V) (falM W (rotM Z)) ->
  eqProj (plusM (falM U V) (falM Z W)) deg90M.
Proof.
intros U V W Z H; rewrite H, plus_comm_M, fal_add_M; apply fal_rot_M.
Qed.

Lemma double_M : forall U R V G, eqProj (falM U R) G -> eqProj (falM R V) G ->
  eqProj (falM U V) (plusM G G).
Proof.
intros U R V G H1 H2; rewrite <- (fal_add_M U R V), H1, H2; reflexivity.
Qed.

Lemma plus_deg90_M : forall X Y, eqProj (plusM (falM X Y) deg90M) (falM X (rotM Y)).
Proof.
intros X Y; unfold eqProj; rewrite (nrm_id _ (plusM_nz _ _)), (nrm_id _ (falM_nz _ _)).
unfold plusM, cmul; rewrite (nrm_id _ (falM_nz _ _)), deg90_nrm; unfold falM.
rewrite (nrm_id _ (rotM_nz Y)); unfold rotM, cr2, dt2, deg90M; cbn [fst snd]; ring.
Qed.

Lemma recip_pair : forall a, ~ a =F= 0 -> eqMN (reciprocalM (a, 0)) (1 / a, 0).
Proof.
intros a Ha; split; [|unfold reciprocalM; cbn [snd]; ring].
rewrite nval_reciprocalM, (nval_id (a, 0) Ha), (nval_id (1 / a, 0)); [reflexivity|].
cbn [fst]; apply invF_neq0, Ha.
Qed.

Lemma eq_pair : forall a b, ~ a =F= 0 -> ~ b =F= 0 -> a =F= b -> eqMN (a, 0) (b, 0).
Proof.
intros a b Ha Hb H; split; [rewrite (nval_id (a, 0) Ha), (nval_id (b, 0) Hb); exact H|reflexivity].
Qed.

Lemma inv_inv_h : forall a, ~ a =F= 0 -> 1 / (1 / a) =F= a.
Proof.
intros a Ha; field; split; [exact Ha|exact oneF_neq0].
Qed.

Lemma mid_neq : forall M A B, Definitions.midpoint M A B -> A <> B -> M <> A.
Proof. intros M A B HM HAB HMA; subst; apply HAB; apply is_midpoint_id, HM. Qed.

Lemma betS_sym' : forall A B C, Definitions.between A B C -> Definitions.between C B A.
Proof.
intros A B C [H [H1 H2]]; split; [apply between_symmetry, H|split; auto].
Qed.

Lemma betS_neq13 : forall A B C, Definitions.between A B C -> A <> C.
Proof.
intros A B C [H [H1 H2]] HAC; subst C; apply H1; apply between_identity, H.
Qed.

(** A similar triangle with one pair of corresponding sides gc_congruent is
    gc_congruent. *)
Lemma simtrir_cong : forall A B C P Q R, similarTrianglesReverse A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  gc_congruent A B P Q \/ gc_congruent B C Q R \/ gc_congruent A C P R ->
  gc_congruentTriangles A B C P Q R.
Proof.
intros A B C P Q R HS HAB HAC HBC HPQ HPR HQR HC.
destruct (similar_triangles_reverse_properties A B C P Q R HS HAB HAC HBC HPQ HPR HQR) as [_ [_ [_ [E1 E2]]]].
assert (H1 : gc_congruent A B P Q).
  {
  destruct HC as [H|[H|H]]; [exact H| |].
  - apply cong_commutativity, (denominator_cancelling B A B C Q P Q R); auto.
  - apply cong_commutativity, (denominator_cancelling B A B C Q P Q R); auto.
    apply (denominator_cancelling B C A C Q R P R); auto.
  }
destruct (similar_reverse_cong__congruent_reverse A B C P Q R HS H1 HAB HAC HBC HPQ HPR HQR) as [HC3 _]; exact HC3.
Qed.

Lemma simtri_cong : forall A B C P Q R, similarTrianglesDirect A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  gc_congruent A B P Q \/ gc_congruent B C Q R \/ gc_congruent A C P R ->
  gc_congruentTriangles A B C P Q R.
Proof.
intros A B C P Q R HS HAB HAC HBC HPQ HPR HQR HC.
destruct (similar_triangles_direct_properties A B C P Q R HS HAB HAC HBC HPQ HPR HQR) as [_ [_ [_ [E1 E2]]]].
assert (H1 : gc_congruent A B P Q).
  {
  destruct HC as [H|[H|H]]; [exact H| |].
  - apply cong_commutativity, (denominator_cancelling B A B C Q P Q R); auto.
  - apply cong_commutativity, (denominator_cancelling B A B C Q P Q R); auto.
    apply (denominator_cancelling B C A C Q R P R); auto.
  }
destruct (similar_direct_cong__congruent_direct A B C P Q R HS H1 HAB HAC HBC HPQ HPR HQR) as [HC3 _]; exact HC3.
Qed.

Local Notation cx := (full_angles_coordinates.cx SS U1 U2 og).
Local Notation cy := (full_angles_coordinates.cy SS U1 U2 og).

Ltac coords := repeat match goal with
  | H : Definitions.collinear _ _ _ |- _ => apply (col_cross SS U1 U2 og) in H
  | H : Definitions.parallel _ _ _ _ |- _ => apply (par_cross SS U1 U2 og) in H
  end;
  unfold orientation_coordinates.crossP, full_angles_coordinates.fcross, full_angles_coordinates.vx,
    full_angles_coordinates.vy, crossF, dotF, dt2, cr2, sub2, ADGlib_model.pt in *; cbn [fst snd] in *.

Ltac bet_c := repeat match goal with
  | H : Definitions.between ?A ?B ?C |- _ =>
      let t := fresh "t" in let Ht := fresh "Ht" in let Ht' := fresh "Ht" in
      let Hx := fresh "Hx" in let Hy := fresh "Hy" in
      destruct (betS_coords SS U1 U2 og A B C H) as [t [Ht [Ht' [Hx Hy]]]]; clear H
  end.

Ltac d2pos := apply (d2_pos SS U1 U2 og); neq.
Ltac d2nz := apply (d2_neq SS U1 U2 og); neq.
Ltac unfd2 := unfold full_angles_theorems.d2, sqnF.

(** The signed ratio AB / CD, with C <> D and AB parallel to CD. *)
Ltac srk A B C D k :=
  let H1 := fresh "Hk" in let H2 := fresh "Hk" in let H := fresh "Hsr" in
  destruct (sr_pt_val SS U1 U2 og A B C D ltac:(neq) ltac:(coords; unfold crossF; nsatz))
    as [k [H1 [H2 H]]].

Lemma one_emb : eqMN oneM (emb 1).
Proof. symmetry; apply emb_nz, oneF_neq0. Qed.

Lemma sr_degenerate : forall a b c, eqF2 (signed_ratioM a b c c) (1, 1 + 1).
Proof.
intros a b c; unfold signed_ratioM.
assert (H0 : sq2 (sub2 c c) =F= 0) by (unfold sq2, sub2; cbn; ring).
assert (H1 : cr2 (sub2 a b) (sub2 c c) =F= 0) by (unfold cr2, sub2; cbn; ring).
split; cbn [fst snd]; rewrite (ifzeroF_zero (cr2 _ _)) by exact H1;
  apply ifzeroF_zero, H0.
Qed.

Lemma negate_junk : eqMN (negateM (1, 1 + 1)) (1, 1 + 1).
Proof.
split; [|reflexivity]; rewrite nval_negateM; cbn [snd].
rewrite ifzeroF_nonzero by apply neq20; reflexivity.
Qed.

Lemma midM_eq : forall p q r s, eqF2 (midM p q) (midM r s) <->
  fst p + fst q =F= fst r + fst s /\ snd p + snd q =F= snd r + snd s.
Proof.
intros p q r s; unfold midM, eqF2; cbn [fst snd]; assert (NU := neq20); split.
- intros [H1 H2]; split.
  + setoid_replace (fst p + fst q) with ((fst p + fst q) / (1 + 1) * (1 + 1)) by (field; exact NU).
    rewrite H1; field; exact NU.
  + setoid_replace (snd p + snd q) with ((snd p + snd q) / (1 + 1) * (1 + 1)) by (field; exact NU).
    rewrite H2; field; exact NU.
- intros [H1 H2]; rewrite H1, H2; split; reflexivity.
Qed.

Lemma k_nz : forall A B C D k, A <> B ->
  cx B - cx A =F= k * (cx D - cx C) -> cy B - cy A =F= k * (cy D - cy C) -> ~ k =F= 0.
Proof.
intros A B C D k HAB H1 H2 Hk; apply HAB, (d2_eq0 SS U1 U2 og); unfd2.
rewrite H1, H2, Hk; ring.
Qed.

Lemma sr_rev1 : forall A B C D, C <> D ->
  eqMN (signed_ratioM (pt B) (pt A) (pt C) (pt D))
       (negateM (signed_ratioM (pt A) (pt B) (pt C) (pt D))).
Proof.
intros A B C D HCD.
destruct (eq_dec_F (cr2 (sub2 (pt A) (pt B)) (sub2 (pt C) (pt D))) 0) as [Hc|Hc].
- destruct (sr_pt_val SS U1 U2 og A B C D HCD Hc) as [k [H1 [H2 Hk]]].
  rewrite Hk, negate_emb; apply (sr_pt_enc SS U1 U2 og); [assumption|nsatz|nsatz].
- rewrite (sr_junk _ _ _ _ Hc), (sr_junk (pt B) (pt A)), negate_junk; [reflexivity|].
  intro Hc'; apply Hc; revert Hc'; unfold cr2, sub2; cbn [fst snd]; intro; nsatz.
Qed.

Lemma sr_rev2 : forall A B C D, A <> B -> C <> D ->
  eqMN (signed_ratioM (pt A) (pt B) (pt D) (pt C))
       (negateM (signed_ratioM (pt A) (pt B) (pt C) (pt D))).
Proof.
intros A B C D HAB HCD.
destruct (eq_dec_F (cr2 (sub2 (pt A) (pt B)) (sub2 (pt C) (pt D))) 0) as [Hc|Hc].
- destruct (sr_pt_val SS U1 U2 og A B C D HCD Hc) as [k [H1 [H2 Hk]]].
  rewrite Hk, negate_emb; apply (sr_pt_enc SS U1 U2 og); [auto|nsatz|nsatz].
- rewrite (sr_junk _ _ _ _ Hc), (sr_junk (pt A) (pt B) (pt D) (pt C)), negate_junk;
    [reflexivity|].
  intro Hc'; apply Hc; revert Hc'; unfold cr2, sub2; cbn [fst snd]; intro; nsatz.
Qed.

Lemma len_snd0 : forall A B, A <> B -> snd (lengthM (pt A) (pt B)) =F= 0.
Proof. intros A B H; apply emb_snd_0, (nP_nz SS U1 U2 og), H. Qed.

Lemma len_snd1 : forall A, snd (lengthM (pt A) (pt A)) =F= 1.
Proof. intro A; apply emb_snd_1; unfold distM; cbn; apply sqrt_unique; try apply pythF_nonneg;
  [left; reflexivity|rewrite pythF_sq; ring]. Qed.

Lemma ratio_snd : forall x y, snd (ratioM x y) =F= snd x - snd y.
Proof. intros; unfold ratioM, timesM, reciprocalM; cbn; ring. Qed.

Lemma sa_emb : forall A B C, eqF2 (signed_areaM (pt A) (pt B) (pt C))
  (emb (crossP SS U1 U2 og A B C / (1 + 1))).
Proof. intros; reflexivity. Qed.


Lemma betS_sym'' : forall A B C, Definitions.between A B C -> Definitions.between C B A.
Proof.
intros A B C [H [H1 H2]]; split; [apply between_symmetry, H|split; auto].
Qed.

Lemma betS_neq13' : forall A B C, Definitions.between A B C -> A <> C.
Proof.
intros A B C [H [H1 H2]] HAC; subst C; apply H1; apply between_identity, H.
Qed.

Lemma simtri_cong' : forall A B C P Q R, similarTrianglesDirect A B C P Q R ->
  A <> B -> A <> C -> B <> C -> P <> Q -> P <> R -> Q <> R ->
  gc_congruent A B P Q \/ gc_congruent B C Q R \/ gc_congruent A C P R ->
  gc_congruentTriangles A B C P Q R.
Proof.
intros A B C P Q R HS HAB HAC HBC HPQ HPR HQR HC.
destruct (similar_triangles_direct_properties A B C P Q R HS HAB HAC HBC HPQ HPR HQR) as [_ [_ [_ [E1 E2]]]].
assert (H1 : gc_congruent A B P Q).
  {
  destruct HC as [H|[H|H]]; [exact H| |].
  - apply cong_commutativity, (denominator_cancelling B A B C Q P Q R); auto.
  - apply cong_commutativity, (denominator_cancelling B A B C Q P Q R); auto.
    apply (denominator_cancelling B C A C Q R P R); auto.
  }
destruct (similar_direct_cong__congruent_direct A B C P Q R HS H1 HAB HAC HBC HPQ HPR HQR) as [HC3 _]; exact HC3.
Qed.

Lemma right_pyth : forall X Y Z, Definitions.perpendicular Y X Y Z ->
  d2 SS U1 U2 og X Z =F= d2 SS U1 U2 og X Y + d2 SS U1 U2 og Y Z.
Proof.
intros X Y Z H; apply (perpendicular_fdot SS U1 U2 og) in H; destruct H as [_ [_ H]].
revert H; unfold full_angles_coordinates.fdot, dotF, full_angles_coordinates.vx, full_angles_coordinates.vy,
  full_angles_theorems.d2, sqnF; intro; nsatz.
Qed.

Lemma bet_trans_1 :
  forall (X Y Z U : Point),
  between X Y Z -> between Y Z U -> between X Y U.
Proof.
prep.
match goal with H1 : Definitions.between X Y Z, H2 : Definitions.between Y Z U |- _ =>
  assert (N1 := betS_neq13' X Y Z H1); assert (N2 := betS_neq13' Y Z U H2);
  destruct H1 as [B1 [? ?]]; destruct H2 as [B2 [? ?]] end;
split; [apply outer_transitivity_between with Z; assumption|split; assumption].
Qed.

Lemma bet_trans_2 :
  forall (X Y Z U : Point),
  between X Y Z -> between Y Z U -> between X Z U.
Proof.
prep.
match goal with H1 : Definitions.between X Y Z, H2 : Definitions.between Y Z U |- _ =>
  assert (N1 := betS_neq13' X Y Z H1); assert (N2 := betS_neq13' Y Z U H2);
  destruct H1 as [B1 [? ?]]; destruct H2 as [B2 [? ?]] end;
split; [apply outer_transitivity_between2 with Y; assumption|split; assumption].
Qed.

Lemma bets_of_mid :
  forall (X Y Z : Point),
  midpoint Y X Z -> betweenNonStrict X Y Z.
Proof.
prep.
match goal with H : Definitions.midpoint _ _ _ |- _ => destruct H; assumption end.
Qed.

Lemma os_along_line :
  forall (X Y Z U V : Point),
  oppositeSides X Y Z U -> collinear X Y V -> not_equal X V -> oppositeSides X V Z U.
Proof.
prep.
eapply col_two_sides; eassumption.
Qed.

Lemma nos_of_bets :
  forall (X Y Z U : Point),
  betweenNonStrict U Z X ->
  not_equal U Z ->
  not_collinear X Y Z ->
  not_opposite_sides X Y Z U.
Proof.
prep.
apply (bet_not_os SS U1 U2 og); assumption.
Qed.

Lemma ss_of_bet :
  forall (X Y Z U : Point),
  between X Y Z -> not_collinear U X Y -> sameSide U X Y Z.
Proof.
prep.
apply (bet_same_side SS U1 U2 og); assumption.
Qed.

Lemma bets_of_bet :
  forall (X Y Z : Point),
  between X Y Z -> betweenNonStrict X Y Z.
Proof.
prep.
match goal with H : Definitions.between _ _ _ |- _ => destruct H as [? [? ?]] end; assumption.
Qed.

Lemma nbet_of_bet_1 :
  forall (X A B : Point),
  between X A B -> not_between A X B.
Proof.
prep.
intros [Hb [Hq1 Hq2]];
match goal with Hc : Definitions.between X A B |- _ => destruct Hc as [Hc [Hq3 Hq4]] end;
apply Hq3; apply (between_equality X A B); assumption.
Qed.

Lemma nbet_of_bet_2 :
  forall (X A B : Point),
  between A B X -> not_between A X B.
Proof.
prep.
intros [Hb [Hq1 Hq2]];
match goal with Hc : Definitions.between A B X |- _ => destruct Hc as [Hc [Hq3 Hq4]] end;
apply Hq4; apply (between_equality_2 A B X); assumption.
Qed.

Lemma nbet_of_harm :
  forall (A B C D : Point),
  harmonic A B C D -> between A C B -> not_between A D B.
Proof.
prep.
unfold harmonicT in *; saturate; intro; bet_c; coords; assert (NU := neq20);
apply (posF_neq0 ((t * (1 - t0) + t0 * (1 - t)) * full_angles_theorems.d2 SS U1 U2 og A B));
[apply posF_mul; [apply posF_add; apply posF_mul; assumption|d2pos]|unfd2; nsatz].
Qed.

Lemma sbet_of_nbet :
  forall (A B C D E F : Point),
  not_between A B C ->
  not_between D E F ->
  collinear A B C ->
  collinear D E F ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal D E ->
  not_equal D F ->
  not_equal E F ->
  sameBetweenness A B C D E F.
Proof.
prep.
tauto.
Qed.

Lemma os_of_pgram_1 :
  forall (A B C D : Point),
  parallelogram A B C D -> oppositeSides A C B D.
Proof.
prep.
match goal with H : parallelogramT _ _ _ _ |- _ => use (plg_sides SS U1 U2 og _ _ _ _ H) end.
Qed.

Lemma os_of_pgram_2 :
  forall (A B C D : Point),
  parallelogram A B C D -> oppositeSides B D A C.
Proof.
prep.
match goal with H : parallelogramT _ _ _ _ |- _ => use (plg_sides SS U1 U2 og _ _ _ _ H) end.
Qed.

Lemma ss_of_pgram :
  forall (A B C D : Point),
  parallelogram A B C D -> sameSide A B C D.
Proof.
prep.
match goal with H : parallelogramT _ _ _ _ |- _ => use (plg_sides SS U1 U2 og _ _ _ _ H) end.
Qed.

Lemma sor_refl :
  forall (A B C : Point),
  not_collinear A B C -> sameOrientation A B C A B C.
Proof.
prep.
apply eqo_refl; assumption.
Qed.

Lemma sor_vertical :
  forall (B F D C K : Point),
  between B F D -> between C F K -> not_collinear B F C -> sameOrientation F B C F D K.
Proof.
prep.
apply (vertical_eqo SS U1 U2 og); assumption.
Qed.

Lemma coll_of_bets :
  forall (X Y Z : Point),
  betweenNonStrict X Y Z -> collinear X Y Z.
Proof.
prep.
apply bet_col; assumption.
Qed.

Lemma inter_unique :
  forall (X Y A B C D : Point),
  collinear X A B ->
  collinear X C D ->
  collinear Y A B ->
  collinear Y C D ->
  not_collinear A B C ->
  not_equal C D ->
  X =P= Y.
Proof.
prep.
apply (l6_21 A B C D X Y); Col.
Qed.

Lemma dir_of_coll3_1 :
  forall (A B C : Point),
  collinear C A B ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  direction A B =D= direction B C.
Proof.
prep.
use (para_of_coll A B C).
Qed.

Lemma dir_of_coll3_2 :
  forall (A B C : Point),
  collinear C A B ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  direction A B =D= direction A C.
Proof.
prep.
use (para_of_coll A B C).
Qed.

Lemma cgt_of_pgram :
  forall (X Y U V : Point),
  not_collinear V U X ->
  parallel V U X Y ->
  parallel V Y U X ->
  congruentTriangles V U X X Y V.
Proof.
prep.
assert (HP : parallelogramT V U X Y) by (repeat split; assumption);
destruct (plg_coords SS U1 U2 og V U X Y HP) as [Hx Hy];
unfold gc_congruentTriangles; repeat split; try Cong;
apply (cong_d2 SS U1 U2 og); revert Hx Hy; clear;
unfold full_angles_theorems.d2, sqnF; intros; nsatz.
Qed.

Lemma cgt_of_ssa_right :
  forall (X Y Z U V W : Point),
  congruent X Y U V ->
  perpendicular Y X Y Z ->
  perpendicular V U V W ->
  congruent X Z U W ->
  congruentTriangles X Y Z U V W.
Proof.
prep.
unfold gc_congruentTriangles; split; [assumption|split; [assumption|]];
apply (cong_d2 SS U1 U2 og);
assert (E1 := right_pyth X Y Z ltac:(assumption));
assert (E2 := right_pyth U V W ltac:(assumption));
match goal with H1 : gc_congruent X Y U V, H2 : gc_congruent X Z U W |- _ =>
  apply (cong_d2 SS U1 U2 og) in H1; apply (cong_d2 SS U1 U2 og) in H2 end;
nsatz.
Qed.

Lemma cgt_trans :
  forall (U V W X Y Z R S T : Point),
  congruentTriangles X Y Z U V W ->
  congruentTriangles U V W R S T ->
  congruentTriangles X Y Z R S T.
Proof.
prep.
eapply cong3_transitivity; eassumption.
Qed.

Lemma cgt_of_aas_ab_dir :
  forall (A B C P Q R : Point),
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q P) (direction Q R) ->
  fullAngleLines (direction C A) (direction C B) =A= fullAngleLines (direction R P) (direction R Q) ->
  congruent A B P Q ->
  not_collinear A B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  congruentTriangles A B C P Q R.
Proof.
prep.
use (eqangle2_eqo SS U1 U2 og A B C P Q R); use (aa_similarity_of_triangles_direct B A C Q P R);
apply (simtri_cong A B C P Q R); auto.
Qed.

Lemma cgt_of_aas_ab_rev :
  forall (A B C P Q R : Point),
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q R) (direction Q P) ->
  fullAngleLines (direction C A) (direction C B) =A= fullAngleLines (direction R Q) (direction R P) ->
  congruent A B P Q ->
  not_collinear A B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  congruentTriangles A B C P Q R.
Proof.
prep.
use (eqangle2_eqo_rev SS U1 U2 og A B C P Q R); use (aa_similarity_of_triangles_reverse B A C Q R P);
apply (simtrir_cong A B C P Q R); auto.
Qed.

Lemma cgt_of_aas_ac_dir :
  forall (A B C P Q R : Point),
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q P) (direction Q R) ->
  fullAngleLines (direction C A) (direction C B) =A= fullAngleLines (direction R P) (direction R Q) ->
  congruent A C P R ->
  not_collinear A B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  congruentTriangles A B C P Q R.
Proof.
prep.
use (eqangle2_eqo SS U1 U2 og A B C P Q R); use (aa_similarity_of_triangles_direct B A C Q P R);
apply (simtri_cong' A B C P Q R); auto.
Qed.

Lemma cgt_of_aas_ac_rev :
  forall (A B C P Q R : Point),
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q R) (direction Q P) ->
  fullAngleLines (direction C A) (direction C B) =A= fullAngleLines (direction R Q) (direction R P) ->
  congruent A C P R ->
  not_collinear A B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  congruentTriangles A B C P Q R.
Proof.
prep.
use (eqangle2_eqo_rev SS U1 U2 og A B C P Q R); use (aa_similarity_of_triangles_reverse B A C Q R P);
apply (simtrir_cong A B C P Q R); auto.
Qed.

Lemma cgt_of_asa_dir :
  forall (A B C P Q R : Point),
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q P) (direction Q R) ->
  fullAngleLines (direction C A) (direction C B) =A= fullAngleLines (direction R P) (direction R Q) ->
  congruent B C Q R ->
  not_collinear A B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  congruentTriangles A B C P Q R.
Proof.
prep.
use (eqangle2_eqo SS U1 U2 og A B C P Q R); use (aa_similarity_of_triangles_direct B A C Q P R);
apply (simtri_cong' A B C P Q R); auto.
Qed.

Lemma cgt_of_asa_rev :
  forall (A B C P Q R : Point),
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q R) (direction Q P) ->
  fullAngleLines (direction C A) (direction C B) =A= fullAngleLines (direction R Q) (direction R P) ->
  congruent B C Q R ->
  not_collinear A B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  congruentTriangles A B C P Q R.
Proof.
prep.
use (eqangle2_eqo_rev SS U1 U2 og A B C P Q R); use (aa_similarity_of_triangles_reverse B A C Q R P);
apply (simtrir_cong A B C P Q R); auto.
Qed.

Lemma cgd_of_cgt :
  forall (A B C D E F : Point),
  congruentTriangles A B C D E F ->
  sameOrientation A B C D E F ->
  congruentTrianglesDirectly A B C D E F.
Proof.
prep.
split; assumption.
Qed.

Lemma cgr_of_cgt :
  forall (A B C D E F : Point),
  congruentTriangles A B C D E F ->
  sameOrientation A B C D F E ->
  congruentTrianglesOppositely A B C D E F.
Proof.
prep.
split; assumption.
Qed.

Lemma cgt_of_cgr :
  forall (A B C D E F : Point),
  congruentTrianglesOppositely A B C D E F -> congruentTriangles A B C D E F.
Proof.
prep.
unfold congruentTrianglesReverse in *; tauto.
Qed.

Lemma cgt_of_sas_dir :
  forall (X Y Z U V W : Point),
  congruent X Y U V ->
  congruent Y Z V W ->
  fullAngleLines (direction Y X) (direction Y Z) =A= fullAngleLines (direction V U) (direction V W) ->
  sameOrientation X Y Z U V W ->
  not_equal X Y ->
  not_equal Y Z ->
  not_equal X Z ->
  not_equal U V ->
  not_equal V W ->
  not_equal U W ->
  congruentTriangles X Y Z U V W.
Proof.
prep.
use (sas_congruence_of_triangles_direct X Y U V Z W); unfold congruentTrianglesDirect in *; tauto.
Qed.

Lemma cgt_of_sas_rev :
  forall (X Y Z U V W : Point),
  congruent X Y U V ->
  congruent Y Z V W ->
  fullAngleLines (direction Y X) (direction Y Z) =A= fullAngleLines (direction V W) (direction V U) ->
  sameOrientation X Y Z U W V ->
  not_equal X Y ->
  not_equal Y Z ->
  not_equal X Z ->
  not_equal U V ->
  not_equal V W ->
  not_equal U W ->
  congruentTriangles X Y Z U V W.
Proof.
prep.
use (sas_congruence_of_triangles_reverse X Y U V Z W); unfold congruentTrianglesReverse in *; tauto.
Qed.

Lemma cgt_of_sas_right :
  forall (X Y Z U V W : Point),
  perpendicular Y X Y Z ->
  perpendicular V U V W ->
  congruent X Y U V ->
  congruent Y Z V W ->
  congruentTriangles X Y Z U V W.
Proof.
prep.
unfold gc_congruentTriangles; split; [assumption|split; [|assumption]];
apply (cong_d2 SS U1 U2 og);
rewrite (right_pyth X Y Z), (right_pyth U V W) by assumption;
match goal with H1 : gc_congruent X Y U V, H2 : gc_congruent Y Z V W |- _ =>
  apply (cong_d2 SS U1 U2 og) in H1; apply (cong_d2 SS U1 U2 og) in H2 end;
rewrite H1, H2; reflexivity.
Qed.

Lemma thales_1_1 :
  forall (A B C D O : Point),
  direction A B =D= direction C D ->
  collinear C O A ->
  collinear D O B ->
  not_collinear O A B ->
  not_equal A C ->
  not_equal B D ->
  not_equal C D ->
  not_equal C O ->
  not_equal D O ->
  similarTrianglesDirectly O A B O C D.
Proof.
prep.
use (thales_theorem_1 A B C D O).
Qed.

Lemma cgd_of_asa :
  forall (B A C Q P R : Point),
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q P) (direction Q R) ->
  fullAngleLines (direction C A) (direction C B) =A= fullAngleLines (direction R P) (direction R Q) ->
  length A B =N= length P Q ->
  sameOrientation A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  congruentTrianglesDirectly A B C P Q R.
Proof.
prep.
use (asa_congruence_of_triangles_direct B A C Q P R).
Qed.

Lemma simd_prop_1 :
  forall (A B C P Q R : Point),
  similarTrianglesDirectly A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q P) (direction Q R).
Proof.
prep.
use (similar_triangles_direct_properties A B C P Q R).
Qed.

Lemma simd_prop_3 :
  forall (A B C P Q R : Point),
  similarTrianglesDirectly A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  fullAngleLines (direction A C) (direction B C) =A= fullAngleLines (direction P R) (direction Q R).
Proof.
prep.
use (similar_triangles_direct_properties A B C P Q R).
Qed.

Lemma simd_prop_5 :
  forall (A B C P Q R : Point),
  similarTrianglesDirectly A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  ratio (length B C) (length A C) =N= ratio (length Q R) (length P R).
Proof.
prep.
use (similar_triangles_direct_properties A B C P Q R).
Qed.

Lemma simr_prop_3 :
  forall (A B C P Q R : Point),
  similarTrianglesOppositely A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  fullAngleLines (direction A C) (direction B C) =A= fullAngleLines (direction Q R) (direction P R).
Proof.
prep.
use (similar_triangles_reverse_properties A B C P Q R).
Qed.

Lemma simr_prop_5 :
  forall (A B C P Q R : Point),
  similarTrianglesOppositely A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  ratio (length B C) (length A C) =N= ratio (length Q R) (length P R).
Proof.
prep.
use (similar_triangles_reverse_properties A B C P Q R).
Qed.

Lemma simd_of_sss :
  forall (B A C Q P R : Point),
  ratio (length B A) (length B C) =N= ratio (length Q P) (length Q R) ->
  ratio (length C A) (length C B) =N= ratio (length R P) (length R Q) ->
  sameOrientation A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  similarTrianglesDirectly A B C P Q R.
Proof.
prep.
use (sss_similarity_of_triangles_direct B A C Q P R).
Qed.

Lemma simr_of_sss :
  forall (B A C Q P R : Point),
  ratio (length B A) (length B C) =N= ratio (length Q P) (length Q R) ->
  ratio (length C A) (length C B) =N= ratio (length R P) (length R Q) ->
  sameOrientation A B C P R Q ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  similarTrianglesOppositely A B C P Q R.
Proof.
prep.
use (sss_similarity_of_triangles_reverse B A C Q P R).
Qed.

Lemma cgd_of_sas :
  forall (A B P Q C R : Point),
  length A B =N= length P Q ->
  length B C =N= length Q R ->
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q P) (direction Q R) ->
  sameOrientation A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  congruentTrianglesDirectly A B C P Q R.
Proof.
prep.
use (sas_congruence_of_triangles_direct A B P Q C R).
Qed.

Lemma cgr_of_sas :
  forall (A B P Q C R : Point),
  length A B =N= length P Q ->
  length B C =N= length Q R ->
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q R) (direction Q P) ->
  sameOrientation A B C P R Q ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  congruentTrianglesOppositely A B C P Q R.
Proof.
prep.
use (sas_congruence_of_triangles_reverse A B P Q C R).
Qed.

Lemma cgd_of_ratios_side :
  forall (B A C Q P R : Point),
  ratio (length B A) (length B C) =N= ratio (length Q P) (length Q R) ->
  ratio (length C A) (length C B) =N= ratio (length R P) (length R Q) ->
  length A B =N= length P Q ->
  sameOrientation A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  congruentTrianglesDirectly A B C P Q R.
Proof.
prep.
use (similarity_without_scaling_direct B A C Q P R).
Qed.

Lemma cgd_of_simd_side :
  forall (A B C P Q R : Point),
  similarTrianglesDirectly A B C P Q R ->
  length A B =N= length P Q ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  congruentTrianglesDirectly A B C P Q R.
Proof.
prep.
use (similar_direct_cong__congruent_direct A B C P Q R).
Qed.

Lemma cgr_of_ratios_side :
  forall (B A C Q P R : Point),
  ratio (length B A) (length B C) =N= ratio (length Q P) (length Q R) ->
  ratio (length C A) (length C B) =N= ratio (length R P) (length R Q) ->
  length A B =N= length P Q ->
  sameOrientation A B C P R Q ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  congruentTrianglesOppositely A B C P Q R.
Proof.
prep.
use (similarity_without_scaling_reverse B A C Q P R).
Qed.

Lemma cgr_of_simr_side :
  forall (A B C P Q R : Point),
  similarTrianglesOppositely A B C P Q R ->
  length A B =N= length P Q ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  congruentTrianglesOppositely A B C P Q R.
Proof.
prep.
use (similar_reverse_cong__congruent_reverse A B C P Q R).
Qed.

Lemma cgd_prop_1 :
  forall (A B C P Q R : Point),
  congruentTrianglesDirectly A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  similarTrianglesDirectly A B C P Q R.
Proof.
prep.
use (congruent_triangles_direct_properties A B C P Q R).
Qed.

Lemma cgd_prop_2 :
  forall (A B C P Q R : Point),
  congruentTrianglesDirectly A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  length A B =N= length P Q.
Proof.
prep.
use (congruent_triangles_direct_properties A B C P Q R).
Qed.

Lemma cgr_prop_1 :
  forall (A B C P Q R : Point),
  congruentTrianglesOppositely A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  similarTrianglesOppositely A B C P Q R.
Proof.
prep.
use (congruent_triangles_reverse_properties A B C P Q R).
Qed.

Lemma cgr_prop_2 :
  forall (A B C P Q R : Point),
  congruentTrianglesOppositely A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  length A B =N= length P Q.
Proof.
prep.
use (congruent_triangles_reverse_properties A B C P Q R).
Qed.

Lemma sim_ratio_1 :
  forall (A B C P Q R : Point),
  similarTriangles A B C P Q R ->
  not_equal B C ->
  not_equal Q R ->
  ratio (length A B) (length B C) =N= ratio (length P Q) (length Q R).
Proof.
prep.
use (similar_ratios SS U1 U2 og A B C P Q R); saturate;
rewrite (lengthM_sym (pt A) (pt B)), (lengthM_sym (pt P) (pt Q));
bridges SS U1 U2 og; assumption.
Qed.

Lemma sim_ratio_2 :
  forall (A B C P Q R : Point),
  similarTriangles A B C P Q R ->
  not_equal C A ->
  not_equal R P ->
  ratio (length B C) (length C A) =N= ratio (length Q R) (length R P).
Proof.
prep.
use (similar_ratios SS U1 U2 og A B C P Q R); saturate;
rewrite (lengthM_sym (pt C) (pt A)), (lengthM_sym (pt R) (pt P));
bridges SS U1 U2 og; assumption.
Qed.

Lemma bet_perm :
  forall (X Y Z : Point),
  between X Y Z -> between Z Y X.
Proof.
prep.
apply betS_sym'; assumption.
Qed.

Lemma bets_perm :
  forall (X Y Z : Point),
  betweenNonStrict X Y Z -> betweenNonStrict Z Y X.
Proof.
prep.
apply between_symmetry; assumption.
Qed.

Lemma nos_perm_1 :
  forall (X Y Z U : Point),
  not_opposite_sides X Y Z U -> not_opposite_sides X Y U Z.
Proof.
prep.
intro; match goal with Hn : ~ gc_oppositeSides _ _ _ _ |- _ => apply Hn end;
apply l9_2; assumption.
Qed.

Lemma os_perm_1 :
  forall (X Y Z U : Point),
  oppositeSides X Z Y U -> oppositeSides Z X Y U.
Proof.
prep.
apply invert_two_sides; assumption.
Qed.

Lemma os_perm_2 :
  forall (X Y Z U : Point),
  oppositeSides X Z Y U -> oppositeSides X Z U Y.
Proof.
prep.
apply l9_2; assumption.
Qed.

Lemma nz_of_negate :
  forall (X : Num),
  nonzero X -> nonzero (negate X).
Proof.
prep.
apply nonzero_negate_M; assumption.
Qed.

Lemma nbet_perm :
  forall (X Y Z : Point),
  not_between X Y Z -> not_between Z Y X.
Proof.
prep.
intro; match goal with Hn : ~ Definitions.between _ _ _ |- _ => apply Hn end;
apply betS_sym''; assumption.
Qed.

Lemma pgram_perm_1 :
  forall (A B C D : Point),
  parallelogram A B C D -> parallelogram B C D A.
Proof.
prep.
match goal with H : parallelogramT _ _ _ _ |- _ =>
  destruct (plg_ncol SS U1 U2 og _ _ _ _ H) as [N1 [N2 N3]]; destruct H as [P1 [P2 N0]] end;
split; [Par|split; [Par|assumption]].
Qed.

Lemma pgram_perm_2 :
  forall (A B C D : Point),
  parallelogram A B C D -> parallelogram A D C B.
Proof.
prep.
match goal with H : parallelogramT _ _ _ _ |- _ =>
  destruct (plg_ncol SS U1 U2 og _ _ _ _ H) as [N1 [N2 N3]]; destruct H as [P1 [P2 N0]] end;
split; [Par|split; [Par|intro; apply N2; Col]].
Qed.

Lemma cgd_perm :
  forall (A B C D E F : Point),
  congruentTrianglesDirectly A B C D E F -> congruentTrianglesDirectly B C A E F D.
Proof.
prep.
apply full_angles_ratios_properties.sym_contri_1; assumption.
Qed.

Lemma cgr_perm :
  forall (A B C D E F : Point),
  congruentTrianglesOppositely A B C D E F -> congruentTrianglesOppositely B C A E F D.
Proof.
prep.
apply full_angles_ratios_properties.sym_contrir_1; assumption.
Qed.

Lemma harm_perm_1 :
  forall (A B C D : Point),
  harmonic A B C D -> harmonic B A C D.
Proof.
prep.
unfold harmonicT in *; saturate;
do 6 (split; [neq|]); split; [ColR|split; [ColR|]];
coords; nsatz.
Qed.

Lemma harm_perm_2 :
  forall (A B C D : Point),
  harmonic A B C D -> harmonic A B D C.
Proof.
prep.
unfold harmonicT in *; saturate;
do 6 (split; [neq|]); split; [ColR|split; [ColR|]];
coords; nsatz.
Qed.

Lemma harm_perm_3 :
  forall (A B C D : Point),
  harmonic A B C D -> harmonic C D A B.
Proof.
prep.
unfold harmonicT in *; saturate;
do 6 (split; [neq|]); split; [ColR|split; [ColR|]];
coords; nsatz.
Qed.

Lemma sat_perm_1 :
  forall (A B C D E F : Point),
  sameAngleType A B C D E F -> sameAngleType A C B D E F.
Proof.
prep.
apply sym_sameside_0; assumption.
Qed.

Lemma sat_perm_2 :
  forall (A B C D E F : Point),
  sameAngleType A B C D E F -> sameAngleType A B C D F E.
Proof.
prep.
apply sym_sameside_1; assumption.
Qed.

Lemma sor_perm_2 :
  forall (A B C D E F : Point),
  sameOrientation A B C D E F -> sameOrientation A B C E F D.
Proof.
prep.
apply eqo_perm_123_231; assumption.
Qed.

Lemma simd_perm_1 :
  forall (A B C D E F : Point),
  similarTrianglesDirectly A B C D E F -> similarTrianglesDirectly B A C E D F.
Proof.
prep.
apply full_angles_ratios_properties.sym_simtri_0; assumption.
Qed.

Lemma simr_perm_1 :
  forall (A B C D E F : Point),
  similarTrianglesOppositely A B C D E F -> similarTrianglesOppositely B A C E D F.
Proof.
prep.
apply full_angles_ratios_properties.sym_simtrir_0; assumption.
Qed.

Lemma simr_perm_2 :
  forall (A B C D E F : Point),
  similarTrianglesOppositely A B C D E F -> similarTrianglesOppositely B C A E F D.
Proof.
prep.
apply full_angles_ratios_properties.sym_simtrir_1; assumption.
Qed.

Lemma simr_perm_3 :
  forall (A B C D E F : Point),
  similarTrianglesOppositely A B C D E F -> similarTrianglesOppositely D E F A B C.
Proof.
prep.
apply full_angles_ratios_properties.sym_simtrir_2; assumption.
Qed.

Lemma diff_of_bet_3 :
  forall (X Y Z : Point),
  between X Y Z -> not_equal Y Z.
Proof.
prep.
match goal with H : Definitions.between _ _ _ |- _ => destruct H as [? [? ?]] end; assumption.
Qed.

Lemma ncoll_of_pgram_sides :
  forall (A B C D X Y Z : Point),
  parallelogram A B C D ->
  between A X B ->
  between B Y C ->
  between C Z D ->
  not_collinear X Y Z.
Proof.
prep.
eapply (plg_three_sides SS U1 U2 og); eassumption.
Qed.

Lemma diff_of_para_off_line :
  forall (O J A D : Point),
  parallel O J A D -> not_collinear O A D -> not_equal J A.
Proof.
prep.
intro Heq; subst J;
match goal with HN : ~ Definitions.collinear O A D |- _ => apply HN end;
assert (Hc : Definitions.collinear A O D)
  by (apply overlapping_parallels; [apply par_left_comm; assumption|neq|neq]); Col.
Qed.

Lemma ncoll4_of_abc :
  forall (A B C D : Point),
  not_collinear A B C -> not_collinear4 A B C D.
Proof.
prep.
unfold notAllCollinear4, notAllCollinear; cbn; tauto.
Qed.

Lemma ncoll4_of_abd :
  forall (A B C D : Point),
  not_collinear A B D -> not_collinear4 A B C D.
Proof.
prep.
unfold notAllCollinear4, notAllCollinear; cbn; tauto.
Qed.

Lemma ncoll4_of_bcd :
  forall (A B C D : Point),
  not_collinear B C D -> not_collinear4 A B C D.
Proof.
prep.
unfold notAllCollinear4, notAllCollinear; cbn; tauto.
Qed.

Lemma ncoll_of_eqangle_2 :
  forall (P A B Q : Point),
  fullAngleLines (direction P A) (direction P B) =A= fullAngleLines (direction Q A) (direction Q B) ->
  not_collinear4 P Q A B ->
  not_equal A B ->
  not_equal A P ->
  not_equal B P ->
  not_equal A Q ->
  not_equal B Q ->
  not_collinear A B Q.
Proof.
prep.
use (full_angles_ratios_properties.ncoll_of_eqangle P A B Q).
Qed.

Lemma nz_of_ratio :
  forall (X Y : Num),
  nonzero X -> nonzero Y -> nonzero (ratio X Y).
Proof.
prep.
apply nonzero_ratio_M; assumption.
Qed.

Lemma nz_of_times :
  forall (X Y : Num),
  nonzero X -> nonzero Y -> nonzero (times X Y).
Proof.
prep.
apply nonzero_times_M; assumption.
Qed.

Lemma ncoll_of_sor_2 :
  forall (A B C X Y Z : Point),
  sameOrientation A B C X Y Z -> not_collinear X Y Z.
Proof.
prep.
eapply sameclock_ncoll_1; eassumption.
Qed.

Lemma nz_of_sr_parts :
  forall (A B C : Point),
  collinear A B C -> not_equal A B -> not_equal B C -> nonzero (signedRatio A B B C).
Proof.
prep.
srk A B B C k; rewrite Hsr; apply nonzero_emb, (k_nz A B B C); [neq|assumption|assumption].
Qed.

Lemma ang_rot_90 :
  forall (X1 X2 : Point),
  plus (fullAngleLines (direction X1 X2) (direction X1 X2)) deg_90 =A= deg_90.
Proof.
prep.
alg_proj; ring.
Qed.

Lemma ang_swap_means :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 : Point),
  fullAngleLines (direction X1 X2) (direction Y1 Y2) =A= fullAngleLines (direction Z1 Z2) (direction W1 W2) ->
  fullAngleLines (direction X1 X2) (direction Z1 Z2) =A= fullAngleLines (direction Y1 Y2) (direction W1 W2).
Proof.
prep.
apply fal_swap_means_M; assumption.
Qed.

Lemma ang_swap_means_90_2 :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 : Point),
  fullAngleLines (direction X1 X2) (direction Y1 Y2) =A= plus (fullAngleLines (direction Z1 Z2) (direction W1 W2)) deg_90 ->
  plus (fullAngleLines (direction X1 X2) (direction Z1 Z2)) deg_90 =A= fullAngleLines (direction Y1 Y2) (direction W1 W2).
Proof.
prep.
p90_swap.
Qed.

Lemma ang_swap_means_90_3 :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 : Point),
  fullAngleLines (direction X1 X2) (direction Y1 Y2) =A= fullAngleLines (direction Z1 Z2) (direction W1 W2) ->
  plus (fullAngleLines (direction X1 X2) (direction Z1 Z2)) deg_90 =A= plus (fullAngleLines (direction Y1 Y2) (direction W1 W2)) deg_90.
Proof.
prep.
p90_swap.
Qed.

Lemma ang_swap_means_90_4 :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 : Point),
  plus (fullAngleLines (direction X1 X2) (direction Y1 Y2)) deg_90 =A= fullAngleLines (direction Z1 Z2) (direction W1 W2) ->
  fullAngleLines (direction X1 X2) (direction Z1 Z2) =A= plus (fullAngleLines (direction Y1 Y2) (direction W1 W2)) deg_90.
Proof.
prep.
p90_swap.
Qed.

Lemma ang_swap_means_90_5 :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 : Point),
  plus (fullAngleLines (direction X1 X2) (direction Y1 Y2)) deg_90 =A= plus (fullAngleLines (direction Z1 Z2) (direction W1 W2)) deg_90 ->
  fullAngleLines (direction X1 X2) (direction Z1 Z2) =A= fullAngleLines (direction Y1 Y2) (direction W1 W2).
Proof.
prep.
p90_swap.
Qed.

Lemma ang_swap_means_90_6 :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 : Point),
  plus (fullAngleLines (direction X1 X2) (direction Y1 Y2)) deg_90 =A= plus (fullAngleLines (direction Z1 Z2) (direction W1 W2)) deg_90 ->
  plus (fullAngleLines (direction X1 X2) (direction Z1 Z2)) deg_90 =A= plus (fullAngleLines (direction Y1 Y2) (direction W1 W2)) deg_90.
Proof.
prep.
p90_swap.
Qed.

Lemma ang_swap_means_90_7 :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 : Point),
  plus (fullAngleLines (direction X1 X2) (direction Y1 Y2)) deg_90 =A= fullAngleLines (direction Z1 Z2) (direction W1 W2) ->
  plus (fullAngleLines (direction X1 X2) (direction Z1 Z2)) deg_90 =A= fullAngleLines (direction Y1 Y2) (direction W1 W2).
Proof.
prep.
p90_swap.
Qed.

Lemma ang_zero :
  forall (X1 X2 Y1 Y2 : Point),
  fullAngleLines (direction X1 X2) (direction Y1 Y2) =A= deg_0 ->
  direction X1 X2 =D= direction Y1 Y2.
Proof.
prep.
apply fal_zero_M; assumption.
Qed.

Lemma ang_zero_90 :
  forall (X1 X2 Y1 Y2 : Point),
  plus (fullAngleLines (direction X1 X2) (direction Y1 Y2)) deg_90 =A= deg_0 ->
  fullAngleLines (direction X1 X2) (direction Y1 Y2) =A= deg_90.
Proof.
prep.
p90norm; match goal with H : eqProj (falM ?X (rotM ?Y)) deg0M |- _ =>
  apply fal_zero_M in H; rewrite H; p90norm; apply fal_rot_M end.
Qed.

Lemma inv_inv :
  forall (Z : Angle),
  inverse (inverse Z) =A= Z.
Proof.
prep.
apply neg_neg_M.
Qed.

Lemma ang_90_perm :
  forall (A B C D : Point),
  fullAngleLines (direction A B) (direction C D) =A= deg_90 ->
  fullAngleLines (direction C D) (direction A B) =A= deg_90.
Proof.
prep.
match goal with H : eqProj (falM ?X ?Y) deg90M |- _ =>
  rewrite fal_antisym_M, H; apply inverse_deg90_M end.
Qed.

Lemma ang_plus90_move :
  forall (A B C D E G H K : Point),
  plus (fullAngleLines (direction A B) (direction C D)) deg_90 =A= fullAngleLines (direction E G) (direction H K) ->
  fullAngleLines (direction A B) (direction C D) =A= plus (fullAngleLines (direction E G) (direction H K)) deg_90.
Proof.
prep.
p90norm; assumption.
Qed.

Lemma ang_plus90_twice :
  forall (A B C D : Point),
  plus (plus (fullAngleLines (direction A B) (direction C D)) deg_90) deg_90 =A= fullAngleLines (direction A B) (direction C D).
Proof.
prep.
apply plus90_twice_M.
Qed.

Lemma plus_assoc :
  forall (X Y Z : Angle),
  plus (plus X Y) Z =A= plus X (plus Y Z).
Proof.
prep.
apply plus_assoc_M.
Qed.

Lemma plus_comm :
  forall (X Y : Angle),
  plus X Y =A= plus Y X.
Proof.
prep.
apply plus_comm_M.
Qed.

Lemma plus_inv :
  forall (X : Angle),
  plus X (inverse X) =A= deg_0.
Proof.
prep.
apply plus_neg_M.
Qed.

Lemma plus_zero :
  forall (X : Angle),
  plus X deg_0 =A= X.
Proof.
prep.
apply plus_zero_M.
Qed.

Lemma dir_of_eq_angle :
  forall (A B P Q C D : Point),
  fullAngleLines (direction A B) (direction P Q) =A= fullAngleLines (direction C D) (direction P Q) ->
  not_equal A B ->
  not_equal C D ->
  not_equal P Q ->
  direction A B =D= direction C D.
Proof.
prep.
use (parallel_from_inclination A B P Q C D).
Qed.

Lemma ang_exchange_90_1 :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 U1 U2 V1 V2 : Point),
  fullAngleLines (direction X1 X2) (direction Y1 Y2) =A= fullAngleLines (direction Z1 Z2) (direction W1 W2) ->
  fullAngleLines (direction Y1 Y2) (direction U1 U2) =A= plus (fullAngleLines (direction V1 V2) (direction Z1 Z2)) deg_90 ->
  fullAngleLines (direction X1 X2) (direction U1 U2) =A= plus (fullAngleLines (direction V1 V2) (direction W1 W2)) deg_90.
Proof.
prep.
p90_exchange.
Qed.

Lemma ang_exchange_90_2 :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 U1 U2 V1 V2 : Point),
  fullAngleLines (direction X1 X2) (direction Y1 Y2) =A= fullAngleLines (direction Z1 Z2) (direction W1 W2) ->
  plus (fullAngleLines (direction Y1 Y2) (direction U1 U2)) deg_90 =A= plus (fullAngleLines (direction V1 V2) (direction Z1 Z2)) deg_90 ->
  plus (fullAngleLines (direction X1 X2) (direction U1 U2)) deg_90 =A= plus (fullAngleLines (direction V1 V2) (direction W1 W2)) deg_90.
Proof.
prep.
p90_exchange.
Qed.

Lemma ang_exchange_90_3 :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 U1 U2 V1 V2 : Point),
  fullAngleLines (direction X1 X2) (direction Y1 Y2) =A= plus (fullAngleLines (direction Z1 Z2) (direction W1 W2)) deg_90 ->
  fullAngleLines (direction Y1 Y2) (direction U1 U2) =A= fullAngleLines (direction V1 V2) (direction Z1 Z2) ->
  fullAngleLines (direction X1 X2) (direction U1 U2) =A= plus (fullAngleLines (direction V1 V2) (direction W1 W2)) deg_90.
Proof.
prep.
p90_exchange.
Qed.

Lemma ang_exchange_90_6 :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 U1 U2 V1 V2 : Point),
  plus (fullAngleLines (direction X1 X2) (direction Y1 Y2)) deg_90 =A= plus (fullAngleLines (direction Z1 Z2) (direction W1 W2)) deg_90 ->
  plus (fullAngleLines (direction Y1 Y2) (direction U1 U2)) deg_90 =A= plus (fullAngleLines (direction V1 V2) (direction Z1 Z2)) deg_90 ->
  fullAngleLines (direction X1 X2) (direction U1 U2) =A= fullAngleLines (direction V1 V2) (direction W1 W2).
Proof.
prep.
p90_exchange.
Qed.

Lemma bisector_ratio_conv :
  forall (D B C A : Point),
  ratio (length D B) (length D C) =N= ratio (length A B) (length A C) ->
  collinear C D B ->
  not_collinear A B C ->
  not_equal A D ->
  not_equal B D ->
  not_equal C D ->
  fullAngleLines (direction A B) (direction A D) =A= fullAngleLines (direction A D) (direction A C).
Proof.
prep.
use (bisector_theorem_1 D B C A).
Qed.

Lemma iso_of_base_angles :
  forall (A O B : Point),
  fullAngleLines (direction A O) (direction A B) =A= fullAngleLines (direction B A) (direction B O) ->
  not_collinear O A B ->
  length O A =N= length O B.
Proof.
prep.
use (equal_base_angles_imply_isosceles A O B).
Qed.

Lemma tangent_angle :
  forall (O A B C X : Point),
  circumcenter O A B C ->
  fullAngleLines (direction O A) (direction A X) =A= deg_90 ->
  not_collinear A B C ->
  not_equal A O ->
  not_equal A X ->
  not_equal B O ->
  not_equal C O ->
  fullAngleLines (direction A X) (direction A B) =A= fullAngleLines (direction C A) (direction C B).
Proof.
prep.
use (arc_determines_inscribed_angles_tangent O A B C X).
Qed.

Lemma tangent_of_angle :
  forall (O A B C X : Point),
  circumcenter O A B C ->
  fullAngleLines (direction A X) (direction A B) =A= fullAngleLines (direction C A) (direction C B) ->
  not_collinear A B C ->
  not_equal A O ->
  not_equal A X ->
  not_equal B O ->
  not_equal C O ->
  fullAngleLines (direction O A) (direction A X) =A= deg_90.
Proof.
prep.
use (same_arc_giving_tangent O A B C X).
Qed.

Lemma diameter_rightAngle :
  forall (O A B C : Point),
  circumcenter O A B C ->
  collinear C O A ->
  not_collinear A B C ->
  not_equal A O ->
  not_equal B O ->
  not_equal C O ->
  fullAngleLines (direction A B) (direction B C) =A= deg_90.
Proof.
prep.
use (diameter_is_hypotenuse O A B C).
Qed.

Lemma perp_bisector_congruent :
  forall (M A B O : Point),
  midpoint M A B ->
  fullAngleLines (direction O M) (direction A B) =A= deg_90 ->
  not_equal A B ->
  not_equal M O ->
  length O A =N= length O B.
Proof.
prep.
use (bisector_construction M A B O).
Qed.

Lemma perp_of_common_angle :
  forall (A B P Q C D U V : Point),
  fullAngleLines (direction A B) (direction P Q) =A= fullAngleLines (direction C D) (direction U V) ->
  fullAngleLines (direction P Q) (direction U V) =A= deg_90 ->
  not_equal A B ->
  not_equal C D ->
  not_equal P Q ->
  not_equal U V ->
  fullAngleLines (direction A B) (direction C D) =A= deg_90.
Proof.
prep.
use (right_triangles_common_angle_2 A B P Q C D U V).
Qed.

Lemma mid_of_right_triangle :
  forall (A M B C : Point),
  length A M =N= length B M ->
  collinear C B M ->
  fullAngleLines (direction A B) (direction A C) =A= deg_90 ->
  not_equal A B ->
  not_equal A C ->
  not_equal A M ->
  not_equal B C ->
  not_equal B M ->
  not_equal C M ->
  midpoint M B C.
Proof.
prep.
use (center_dia A M B C).
Qed.

Lemma circ_angle_sum :
  forall (O A B C : Point),
  circumcenter O A B C ->
  not_collinear A B C ->
  not_equal A O ->
  not_equal B O ->
  not_equal C O ->
  plus (fullAngleLines (direction A B) (direction B C)) (fullAngleLines (direction C A) (direction A O)) =A= deg_90.
Proof.
prep.
destruct (rot_dir_point C A) as [Q [HCQ HD]]; [neq|];
apply (sum90_M _ _ _ (dirnM (lineM (pt C) (pt A)))); rewrite <- HD; bridges SS U1 U2 og;
use (circumcenter_characterization_2 O A B C C Q).
Qed.

Lemma circ_angle_sum_len :
  forall (O A B C : Point),
  length O A =N= length O B ->
  length O A =N= length O C ->
  not_equal A B ->
  not_equal B C ->
  not_equal A C ->
  not_equal O A ->
  plus (fullAngleLines (direction A B) (direction B C)) (fullAngleLines (direction C A) (direction A O)) =A= deg_90.
Proof.
prep.
destruct (rot_dir_point C A) as [Q [HCQ HD]]; [neq|];
apply (sum90_M _ _ _ (dirnM (lineM (pt C) (pt A)))); rewrite <- HD; bridges SS U1 U2 og;
use (full_angles_ratios_properties.circumcenter_characterization_2_lengths O A B C C Q).
Qed.

Lemma congruent_diff :
  forall (X Y Z U V W : Point),
  betweenNonStrict X Y Z ->
  betweenNonStrict U V W ->
  congruent X Y U V ->
  congruent X Z U W ->
  congruent Y Z V W.
Proof.
prep.
assert (Hc : gc_congruent Z Y W V)
  by (apply (l4_3 Z Y X W V U); [apply between_symmetry; assumption
                                |apply between_symmetry; assumption|Cong|Cong]);
Cong.
Qed.

Lemma congruent_sum :
  forall (X Y Z U V W : Point),
  betweenNonStrict X Y Z ->
  betweenNonStrict U V W ->
  congruent X Y U V ->
  congruent Y Z V W ->
  congruent X Z U W.
Proof.
prep.
eapply l2_11; eassumption.
Qed.

Lemma thales_1_3 :
  forall (A B C D O : Point),
  direction A B =D= direction C D ->
  collinear C O A ->
  collinear D O B ->
  not_collinear O A B ->
  not_equal A C ->
  not_equal B D ->
  not_equal C D ->
  not_equal C O ->
  not_equal D O ->
  ratio (length O C) (length A C) =N= ratio (length O D) (length B D).
Proof.
prep.
use (thales_theorem_1 A B C D O).
Qed.

Lemma ratio_denom_cancel :
  forall (A B P Q C D U V : Point),
  ratio (length A B) (length P Q) =N= ratio (length C D) (length U V) ->
  length P Q =N= length U V ->
  not_equal A B ->
  not_equal C D ->
  not_equal P Q ->
  not_equal U V ->
  length A B =N= length C D.
Proof.
prep.
use (denominator_cancelling A B P Q C D U V).
Qed.

Lemma ratio_inv :
  forall (X1 X2 Y1 Y2 : Point),
  ratio (length Y1 Y2) (length X1 X2) =N= reciprocal (ratio (length X1 X2) (length Y1 Y2)).
Proof.
prep.
apply ratio_inv_M.
Qed.

Lemma ratio_one_gen :
  forall (X Y : Num),
  ratio X Y =N= one -> X =N= Y.
Proof.
prep.
apply ratio_one_M; assumption.
Qed.

Lemma ratio_self_gen :
  forall (X : Num),
  ratio X X =N= one.
Proof.
prep.
apply ratio_self_M.
Qed.

Lemma ratio_swap_means_gen :
  forall (X Y Z W : Num),
  ratio X Y =N= ratio Z W -> nonzero Y -> nonzero Z -> ratio X Z =N= ratio Y W.
Proof.
prep.
apply ratio_swap_means_M; assumption.
Qed.

Lemma times_assoc :
  forall (X Y Z : Num),
  nonzero X -> nonzero Y -> nonzero Z -> times (times X Y) Z =N= times X (times Y Z).
Proof.
prep.
apply times_assoc_M.
Qed.

Lemma times_inv :
  forall (X : Num),
  times X (reciprocal X) =N= one.
Proof.
prep.
apply times_reciprocal_M.
Qed.

Lemma times_one :
  forall (X : Num),
  times X one =N= X.
Proof.
prep.
apply times_one_M.
Qed.

Lemma times_recip :
  forall (X : Num),
  nonzero X -> times X (reciprocal X) =N= one.
Proof.
prep.
apply times_reciprocal_M.
Qed.

Lemma midline_converse :
  forall (X Y Z U V : Point),
  midpoint U X Y ->
  not_collinear Z X Y ->
  parallel Y Z U V ->
  collinear X Z V ->
  midpoint V X Z.
Proof.
prep.
eapply (converse_midpoint SS U1 U2 og); eassumption.
Qed.

Lemma mid_of_coll_congruent :
  forall (X Y Z : Point),
  not_equal Y Z -> congruent X Y X Z -> collinear X Y Z -> midpoint X Y Z.
Proof.
prep.
match goal with Hc : Definitions.collinear _ _ _ |- _ =>
  destruct (l7_20 X Y Z) as [|Hm]; [Col|Cong|contradiction|exact Hm] end.
Qed.

Lemma mid_of_bet_congruent :
  forall (X Y Z : Point),
  between X Z Y -> congruent X Z Z Y -> midpoint Z X Y.
Proof.
prep.
match goal with H : Definitions.between _ _ _ |- _ => destruct H end; split; assumption.
Qed.

Lemma midline_para_2 :
  forall (X Y Z U V : Point),
  midpoint U X Y -> midpoint V X Z -> not_equal Y Z -> parallel Y Z U V.
Proof.
prep.
apply (midpoint_par SS U1 U2 og X); try assumption;
apply (midpoint_neq SS U1 U2 og X Y Z U V); assumption.
Qed.

Lemma congruent_of_mid :
  forall (X Y Z : Point),
  midpoint X Y Z -> congruent X Y X Z.
Proof.
prep.
match goal with H : Definitions.midpoint _ _ _ |- _ => destruct H end; Cong.
Qed.

Lemma pgram_of_congruent_para :
  forall (X Y Z W : Point),
  congruent W X Y Z ->
  parallel W X Y Z ->
  oppositeSides W Y X Z ->
  not_collinear W X Y ->
  parallelogram W X Y Z.
Proof.
prep.
apply (plg_cong_par SS U1 U2 og); assumption.
Qed.

Lemma thales_circle_perp :
  forall (O A C M : Point),
  midpoint O A C ->
  congruent O M O A ->
  not_equal M A ->
  not_equal M C ->
  perpendicular A M M C.
Proof.
prep.
assert (HAC : A <> C) by (intro; subst; treat_equalities; auto);
assert (HN : ~ Definitions.collinear A C M);
[ intro Hcol;
  assert (HOAC : Definitions.collinear O A C) by (apply midpoint_col; assumption);
  destruct (l7_20 O A M) as [Heq|Hm];
  [ ColR | Cong | match goal with Hx : M <> A |- _ => apply Hx; symmetry; assumption end
  | match goal with Hx : M <> C |- _ => apply Hx; apply (symmetric_point_uniqueness A O M C); assumption end ]
| apply per_perp; [neq|neq|apply (midpoint_thales O A C M); [assumption|assumption|Cong]] ].
Qed.

Lemma mid_of_reflection :
  forall (B C D F K : Point),
  midpoint F B D ->
  parallel D K B C ->
  collinear C F K ->
  not_collinear B C D ->
  midpoint F C K.
Proof.
prep.
eapply (midpoint_reflection_lemma SS U1 U2 og); eassumption.
Qed.

Lemma midline_para_3 :
  forall (X Y Z U V : Point),
  midpoint U X Y -> midpoint V X Z -> not_equal U V -> parallel Y Z U V.
Proof.
prep.
apply (midpoint_par SS U1 U2 og X); try assumption;
apply (midpoint_neq SS U1 U2 og X Y Z U V); assumption.
Qed.

Lemma mid_unique :
  forall (M N A B : Point),
  midpoint M A B -> midpoint N A B -> M =P= N.
Proof.
prep.
eapply l7_17; eassumption.
Qed.

Lemma mid_of_pgram_diags :
  forall (A B C D M : Point),
  parallel A B C D ->
  parallel A D B C ->
  not_collinear A B C ->
  midpoint M A C ->
  midpoint M B D.
Proof.
prep.
assert (HP : parallelogramT A B C D) by (repeat split; assumption);
destruct (plg_coords SS U1 U2 og A B C D HP) as [Hx Hy];
repeat match goal with Hm : Definitions.midpoint _ _ _ |- _ =>
  apply (midpoint_coords SS U1 U2 og) in Hm; destruct Hm end;
apply (coords_midpoint SS U1 U2 og); nsatz.
Qed.

Lemma mid_eqratio :
  forall (M A B N C D : Point),
  midpoint M A B ->
  midpoint N C D ->
  not_equal A B ->
  not_equal C D ->
  ratio (length M A) (length A B) =N= ratio (length N C) (length C D).
Proof.
prep.
assert (HMA : M <> A) by (intro; subst; match goal with Hm : Definitions.midpoint A A B |- _ =>
  apply is_midpoint_id in Hm; contradiction end);
assert (HNC : N <> C) by (intro; subst; match goal with Hm : Definitions.midpoint C C D |- _ =>
  apply is_midpoint_id in Hm; contradiction end);
bridges SS U1 U2 og; use (midpoint_is_an_eqratio M A B N C D).
Qed.

Lemma sq_congruent_2 :
  forall (A B C D : Point),
  square A B C D -> congruent B C C D.
Proof.
prep.
match goal with H : squareT _ _ _ _ |- _ => use (square_props SS U1 U2 og _ _ _ _ H) end.
Qed.

Lemma sq_congruent_3 :
  forall (A B C D : Point),
  square A B C D -> congruent C D D A.
Proof.
prep.
match goal with H : squareT _ _ _ _ |- _ =>
  destruct (square_props SS U1 U2 og _ _ _ _ H) as [C1 [C2 _]]; destruct H as [_ C3] end;
CongR.
Qed.

Lemma sq_congruent_4 :
  forall (A B C D : Point),
  square A B C D -> congruent D A A B.
Proof.
prep.
match goal with H : squareT _ _ _ _ |- _ => use (square_props SS U1 U2 og _ _ _ _ H) end.
Qed.

Lemma sq_perp_1 :
  forall (A B C D : Point),
  square A B C D -> perpendicular A B B C.
Proof.
prep.
match goal with H : squareT _ _ _ _ |- _ => destruct H as [[_ Hp] _] end; assumption.
Qed.

Lemma sq_perp_2 :
  forall (A B C D : Point),
  square A B C D -> perpendicular B C C D.
Proof.
prep.
match goal with H : squareT _ _ _ _ |- _ => use (square_props SS U1 U2 og _ _ _ _ H) end.
Qed.

Lemma sq_perp_3 :
  forall (A B C D : Point),
  square A B C D -> perpendicular C D D A.
Proof.
prep.
match goal with H : squareT _ _ _ _ |- _ => use (square_props SS U1 U2 og _ _ _ _ H) end.
Qed.

Lemma sq_perp_4 :
  forall (A B C D : Point),
  square A B C D -> perpendicular D A A B.
Proof.
prep.
match goal with H : squareT _ _ _ _ |- _ => destruct H as [[HP HPerp] _] end;
destruct (plg_coords SS U1 U2 og A B C D HP) as [Hx Hy];
assert (N := HP); destruct N as [_ [_ N0]]; saturate;
apply (perpendicular_fdot SS U1 U2 og) in HPerp; destruct HPerp as [_ [_ HPerp]];
apply (perpendicular_fdot SS U1 U2 og); split; [intro; subst D; apply N0;
  assert (B = C) by (apply (d2_eq0 SS U1 U2 og); unfold full_angles_theorems.d2, sqnF; nsatz);
  subst; Col|split; [neq|]];
revert HPerp Hx Hy; unfold full_angles_coordinates.fdot, dotF, full_angles_coordinates.vx,
  full_angles_coordinates.vy; intros; nsatz.
Qed.

Lemma ang_central_double :
  forall (O A B P : Point),
  circumcenter O A B P ->
  not_collinear A B P ->
  not_equal O A ->
  not_equal O B ->
  fullAngleLines (direction O A) (direction O B) =A= plus (fullAngleLines (direction P A) (direction P B)) (fullAngleLines (direction P A) (direction P B)).
Proof.
prep.
destruct (rot_dir_point A B) as [Q [HAQ HD]]; [neq|];
assert (Hp : Definitions.perpendicular A Q A B)
  by (apply (dirn_perpendicular SS U1 U2 og); assumption);
apply (double_M _ (dirnM (lineM (pt A) (pt Q)))); bridges SS U1 U2 og;
use (more_full_angles_theorems.central_double O A B P A Q).
Qed.

Lemma cyc_of_circ :
  forall (O P A B C : Point),
  circumcenter O A B C ->
  length O P =N= length O A ->
  not_collinear A B C ->
  concyclic P A B C.
Proof.
prep.
use (full_angles_ratios_properties.circumcenter_concyclic O A B C P); cyc.
Qed.

Lemma circ_transfer :
  forall (O D A B C : Point),
  circumcenter O A B C ->
  concyclic D A B C ->
  not_collinear A B C ->
  not_collinear A B D ->
  circumcenter O A B D.
Proof.
prep.
use (full_angles_ratios_properties.circumcenter_radius O A B C D);
match goal with Hc : g_circumcenter O A B C |- _ => destruct Hc as [Ha [Hb Hc]] end;
split; [assumption|split; [CongR|apply all_coplanar]].
Qed.

Lemma circ_unique :
  forall (O P A B C : Point),
  circumcenter O A B C -> circumcenter P A B C -> not_collinear A B C -> O =P= P.
Proof.
prep.
match goal with H1 : g_circumcenter O A B C, H2 : g_circumcenter P A B C |- _ =>
  apply (circumcenter_d2 SS U1 U2 og) in H1; apply (circumcenter_d2 SS U1 U2 og) in H2;
  destruct H1 as [E1 E2]; destruct H2 as [E3 E4] end;
assert (Hs := ncol_cross SS U1 U2 og A B C ltac:(assumption));
apply (d2_eq0 SS U1 U2 og);
revert E1 E2 E3 E4 Hs; unfold orientation_coordinates.crossP, full_angles_theorems.d2,
  sqnF, crossF; intros; assert (NU := neq20);
assert (Ex : cx O - cx P =F= 0) by (apply (cancelF _ _ Hs); nsatz);
assert (Ey : cy O - cy P =F= 0) by (apply (cancelF _ _ Hs); nsatz);
nsatz.
Qed.

Lemma cyc_trapezoid_angles :
  forall (A B C D : Point),
  concyclic D A B C ->
  direction A B =D= direction C D ->
  not_collinear A B C ->
  not_equal A D ->
  not_equal B D ->
  not_equal C D ->
  fullAngleLines (direction A D) (direction C D) =A= fullAngleLines (direction C D) (direction C B).
Proof.
prep.
use (cyclic_trapezoid A B C D).
Qed.

Lemma cyc_circ_congruent :
  forall (O A B C D : Point),
  circumcenter O A B C ->
  concyclic D A B C ->
  not_collinear A B C ->
  not_equal A D ->
  not_equal A O ->
  not_equal B D ->
  not_equal B O ->
  not_equal C D ->
  not_equal C O ->
  length O A =N= length O D.
Proof.
prep.
use (recognize_center_of_circle_cyclic O A B C D).
Qed.

Lemma cyc_of_bisectors :
  forall (C A D B : Point),
  fullAngleLines (direction C A) (direction C D) =A= fullAngleLines (direction C D) (direction C B) ->
  length D A =N= length D B ->
  not_collinear4 A B C D ->
  not_perpendicular A B C D ->
  not_collinear A B C ->
  not_equal A D ->
  not_equal B D ->
  not_equal C D ->
  concyclic D A B C.
Proof.
prep.
use (intersection_bisectors C A D B); cyc.
Qed.

Lemma cyc_chord_angles :
  forall (A B P Q : Point),
  concyclic Q A B P ->
  length A B =N= length P Q ->
  not_parallel A P B Q ->
  not_collinear A B P ->
  not_equal A Q ->
  not_equal B Q ->
  not_equal P Q ->
  fullAngleLines (direction P A) (direction P B) =A= fullAngleLines (direction P B) (direction Q B).
Proof.
prep.
use (same_chord_same_arc_3 A B P Q).
Qed.

Lemma sr_co_side_p :
  forall (A B M Q : Point),
  collinear M A B ->
  not_collinear A M Q ->
  not_collinear B M Q ->
  signedRatio A M B M =N= ratio (signedAreaTriangle A M Q) (signedAreaTriangle B M Q).
Proof.
prep.
assert (HBM : B <> M) by neq;
assert (HsA := ncol_cross SS U1 U2 og A M Q ltac:(assumption));
assert (HsB := ncol_cross SS U1 U2 og B M Q ltac:(assumption));
rewrite (sa_emb A M Q), (sa_emb B M Q), ratio_emb
  by (apply divF_neq0'; [assumption|exact neq20]);
transitivity (emb (crossP SS U1 U2 og A M Q / crossP SS U1 U2 og B M Q));
[|apply emb_eqMN; field; repeat split; first [exact neq20|assumption]];
apply (sr_pt_enc SS U1 U2 og); [assumption| |];
apply (cancel_eqF _ _ _ HsB);
[setoid_replace (crossP SS U1 U2 og B M Q * (crossP SS U1 U2 og A M Q / crossP SS U1 U2 og B M Q * (cx M - cx B)))
   with (crossP SS U1 U2 og A M Q * (cx M - cx B)) by (field; exact HsB)
|setoid_replace (crossP SS U1 U2 og B M Q * (crossP SS U1 U2 og A M Q / crossP SS U1 U2 og B M Q * (cy M - cy B)))
   with (crossP SS U1 U2 og A M Q * (cy M - cy B)) by (field; exact HsB)];
coords; nsatz.
Qed.

Lemma sr_co_side_q :
  forall (A B M P : Point),
  collinear M A B ->
  not_collinear A P M ->
  not_collinear B P M ->
  signedRatio A M B M =N= ratio (signedAreaTriangle A P M) (signedAreaTriangle B P M).
Proof.
prep.
assert (HBM : B <> M) by neq;
assert (HsA := ncol_cross SS U1 U2 og A P M ltac:(assumption));
assert (HsB := ncol_cross SS U1 U2 og B P M ltac:(assumption));
rewrite (sa_emb A P M), (sa_emb B P M), ratio_emb
  by (apply divF_neq0'; [assumption|exact neq20]);
transitivity (emb (crossP SS U1 U2 og A P M / crossP SS U1 U2 og B P M));
[|apply emb_eqMN; field; repeat split; first [exact neq20|assumption]];
apply (sr_pt_enc SS U1 U2 og); [assumption| |];
apply (cancel_eqF _ _ _ HsB);
[setoid_replace (crossP SS U1 U2 og B P M * (crossP SS U1 U2 og A P M / crossP SS U1 U2 og B P M * (cx M - cx B)))
   with (crossP SS U1 U2 og A P M * (cx M - cx B)) by (field; exact HsB)
|setoid_replace (crossP SS U1 U2 og B P M * (crossP SS U1 U2 og A P M / crossP SS U1 U2 og B P M * (cy M - cy B)))
   with (crossP SS U1 U2 og A P M * (cy M - cy B)) by (field; exact HsB)];
coords; nsatz.
Qed.

Lemma sr_of_harm :
  forall (A B C D : Point),
  harmonic A B C D ->
  not_equal C B ->
  not_equal D B ->
  signedRatio A C C B =N= negate (signedRatio A D D B).
Proof.
prep.
unfold harmonicT in *; saturate;
assert (HAB : ~ full_angles_theorems.d2 SS U1 U2 og A B =F= 0) by d2nz;
assert (HCB : ~ full_angles_theorems.d2 SS U1 U2 og C B =F= 0) by d2nz;
assert (HDB : ~ full_angles_theorems.d2 SS U1 U2 og D B =F= 0) by d2nz;
srk A C C B k1; srk A D D B k2;
rewrite Hsr, Hsr0, negate_emb; apply emb_eqMN;
coords; unfold full_angles_theorems.d2, sqnF in *; assert (NU := neq20);
assert (C3 : ((cx B - cx C) * (cy B - cy D) - (cy B - cy C) * (cx B - cx D)) =F= 0) by (apply (cancelF _ _ HAB); nsatz);
assert (Hd : ~ (cx B - cx C) * (cx B - cx D) + (cy B - cy C) * (cy B - cy D) =F= 0)
  by (intro Hd; apply (mulF_neq0 _ _ HCB HDB); nsatz);
apply subF__eq0, (cancelF _ _ Hd); nsatz.
Qed.

Lemma negate_negate :
  forall (X : Num),
  negate (negate X) =N= X.
Proof.
prep.
apply negate_negate_M.
Qed.

Lemma pgram_of_sr :
  forall (A B C D : Point),
  signedRatio A B D C =N= one -> not_collinear A B C -> parallelogram A B C D.
Proof.
prep.
match goal with Hn : ~ Definitions.collinear A B C |- _ => rename Hn into Hncol end;
destruct (eq_dec_points D C) as [|HDC];
[subst; exfalso; match goal with Hs : eqMN _ oneM |- _ =>
   rewrite sr_degenerate in Hs; destruct Hs as [_ Hs]; cbn in Hs; apply neq20, Hs end|];
match goal with Hs : eqMN _ oneM |- _ => rewrite one_emb in Hs;
  apply (sr_pt_dec SS U1 U2 og) in Hs; [destruct Hs as [S1 S2]|exact HDC] end;
assert (HAD : A <> D)
  by (intro; subst; assert (B = C) by (apply (d2_eq0 SS U1 U2 og); unfd2; nsatz);
      subst; apply Hncol; Col);
split; [|split; [|exact Hncol]]; apply (parallel_fcross SS U1 U2 og);
(split; [neq|split; [neq|]]);
unfold full_angles_coordinates.fcross, full_angles_coordinates.vx, full_angles_coordinates.vy, crossF; nsatz.
Qed.

Lemma sr_of_pgram_sides :
  forall (A B C D : Point),
  parallel A B C D -> parallel A D B C -> not_collinear A B C -> signedRatio A B D C =N= one.
Proof.
prep.
assert (HP : parallelogramT A B C D) by (repeat split; assumption);
destruct (plg_coords SS U1 U2 og A B C D HP) as [Hx Hy];
rewrite one_emb; apply (sr_pt_enc SS U1 U2 og); [neq|nsatz|nsatz].
Qed.

Lemma harm_of_sr :
  forall (A B C D : Point),
  signedRatio A C C B =N= negate (signedRatio A D D B) ->
  collinear A B C ->
  collinear A B D ->
  not_equal A B ->
  not_equal C B ->
  not_equal D B ->
  not_equal C D ->
  harmonic A B C D.
Proof.
prep.
assert (HAB : ~ full_angles_theorems.d2 SS U1 U2 og A B =F= 0) by d2nz;
assert (HCB : ~ full_angles_theorems.d2 SS U1 U2 og C B =F= 0) by d2nz;
assert (HDB : ~ full_angles_theorems.d2 SS U1 U2 og D B =F= 0) by d2nz;
srk A C C B k1; srk A D D B k2;
match goal with Hs : eqMN (signed_ratioM _ _ _ _) (negateM _) |- _ =>
  rewrite Hsr, Hsr0, negate_emb, emb_inj in Hs end;
assert (HAC : A <> C)
  by (intro; subst; apply (d2_neq SS U1 U2 og C D); [neq|];
      assert (K1 : k1 =F= 0) by (apply (cancelF _ _ HCB); unfd2; nsatz);
      unfd2; nsatz);
assert (HAD : A <> D)
  by (intro; subst; apply (d2_neq SS U1 U2 og C D); [neq|];
      assert (K2 : k2 =F= 0) by (apply (cancelF _ _ HDB); unfd2; nsatz);
      unfd2; nsatz);
unfold harmonicT; do 6 (split; [neq|]); split; [assumption|split; [assumption|]];
coords; nsatz.
Qed.

Lemma sr_base_between :
  forall (O A B : Point),
  between A O B -> signedRatio O A O B =N= negate (ratio (length O A) (length O B)).
Proof.
prep.
bet_c; apply (sr_ratio_neg SS U1 U2 og O A O B ltac:(neq) ltac:(unfold crossF; nsatz));
match goal with |- PosF ?e => setoid_replace e with (t * (1 - t) * full_angles_theorems.d2 SS U1 U2 og A B)
  by (unfd2; unfold dotF; nsatz) end;
apply posF_mul; [apply posF_mul; assumption|d2pos].
Qed.

Lemma sr_base_same_1 :
  forall (O A B : Point),
  between O A B -> signedRatio O A O B =N= ratio (length O A) (length O B).
Proof.
prep.
bet_c; apply (sr_ratio_pos SS U1 U2 og O A O B ltac:(neq) ltac:(unfold crossF; nsatz));
match goal with |- PosF ?e => setoid_replace e with (t * full_angles_theorems.d2 SS U1 U2 og O B)
  by (unfd2; unfold dotF; nsatz) end;
apply posF_mul; [assumption|d2pos].
Qed.

Lemma sr_base_same_2 :
  forall (O A B : Point),
  between O B A -> signedRatio O A O B =N= ratio (length O A) (length O B).
Proof.
prep.
bet_c; apply (sr_ratio_pos SS U1 U2 og O A O B ltac:(neq) ltac:(unfold crossF; nsatz));
match goal with |- PosF ?e => setoid_replace e with (t * full_angles_theorems.d2 SS U1 U2 og O A)
  by (unfd2; unfold dotF; nsatz) end;
apply posF_mul; [assumption|d2pos].
Qed.

Lemma sr_between :
  forall (X Y Z : Point),
  between X Y Z -> signedRatio X Y Y Z =N= ratio (length X Y) (length Y Z).
Proof.
prep.
bet_c; apply (sr_ratio_pos SS U1 U2 og X Y Y Z ltac:(neq) ltac:(unfold crossF; nsatz));
match goal with |- PosF ?e => setoid_replace e with (t * (1 - t) * full_angles_theorems.d2 SS U1 U2 og X Z)
  by (unfd2; unfold dotF; nsatz) end;
apply posF_mul; [apply posF_mul; assumption|d2pos].
Qed.

Lemma sr_midpoint :
  forall (M A B : Point),
  midpoint M A B -> not_equal A B -> signedRatio A M M B =N= one.
Proof.
prep.
assert (HMB : M <> B) by (intro; subst; apply is_midpoint_id_2 in H; auto);
match goal with Hm : Definitions.midpoint M A B |- _ =>
  destruct (midpoint_coords SS U1 U2 og M A B Hm) as [M1 M2] end;
rewrite one_emb; apply (sr_pt_enc SS U1 U2 og); [assumption| |];
unfold TwoF in *; nsatz.
Qed.

Lemma sr_one_swap :
  forall (A B C D : Point),
  signedRatio A B D C =N= one ->
  not_equal D C ->
  not_equal B C ->
  signedRatio A D B C =N= one.
Proof.
prep.
rewrite one_emb in *;
repeat match goal with Hs : eqMN (signed_ratioM _ _ _ _) (emb _) |- _ =>
  apply (sr_pt_dec SS U1 U2 og) in Hs; [destruct Hs|neq] end;
apply (sr_pt_enc SS U1 U2 og); [neq|nsatz|nsatz].
Qed.

Lemma sr_one_trans :
  forall (A B C D E F : Point),
  signedRatio A B C D =N= one ->
  signedRatio C D E F =N= one ->
  not_equal C D ->
  not_equal E F ->
  signedRatio A B E F =N= one.
Proof.
prep.
rewrite one_emb in *;
repeat match goal with Hs : eqMN (signed_ratioM _ _ _ _) (emb _) |- _ =>
  apply (sr_pt_dec SS U1 U2 og) in Hs; [destruct Hs|neq] end;
apply (sr_pt_enc SS U1 U2 og); [neq|nsatz|nsatz].
Qed.

Lemma sr_outside_1 :
  forall (X Y Z : Point),
  between Y X Z -> signedRatio X Y Y Z =N= negate (ratio (length X Y) (length Y Z)).
Proof.
prep.
bet_c; apply (sr_ratio_neg SS U1 U2 og X Y Y Z ltac:(neq) ltac:(unfold crossF; nsatz));
match goal with |- PosF ?e => setoid_replace e with (t * full_angles_theorems.d2 SS U1 U2 og Y Z)
  by (unfd2; unfold dotF; nsatz) end;
apply posF_mul; [assumption|d2pos].
Qed.

Lemma sr_outside_2 :
  forall (X Y Z : Point),
  between X Z Y -> signedRatio X Y Y Z =N= negate (ratio (length X Y) (length Y Z)).
Proof.
prep.
bet_c; apply (sr_ratio_neg SS U1 U2 og X Y Y Z ltac:(neq) ltac:(unfold crossF; nsatz));
match goal with |- PosF ?e => setoid_replace e with ((1 - t) * full_angles_theorems.d2 SS U1 U2 og X Y)
  by (unfd2; unfold dotF; nsatz) end;
apply posF_mul; [assumption|d2pos].
Qed.

Lemma sr_parallel_triangles :
  forall (A B C X Y Z : Point),
  parallel A B X Y ->
  parallel A C X Z ->
  parallel B C Y Z ->
  not_collinear A B C ->
  not_collinear X Y Z ->
  signedRatio A C X Z =N= signedRatio A B X Y.
Proof.
prep.
srk A C X Z k1; srk A B X Y k2; srk B C Y Z k3; rewrite Hsr, Hsr0; apply emb_eqMN;
assert (Hs := ncol_cross SS U1 U2 og X Y Z ltac:(assumption));
coords; apply subF__eq0, (cancelF _ _ Hs); nsatz.
Qed.

Lemma sr_same_vec :
  forall (X Y Z W A B : Point),
  signedRatio X Y A B =N= signedRatio Z W A B ->
  parallel X Y A B ->
  parallel Z W A B ->
  not_equal A B ->
  vec X Y =V= vec Z W.
Proof.
prep.
srk X Y A B k1; srk Z W A B k2;
match goal with Hs : eqMN (signed_ratioM _ _ _ _) (signed_ratioM _ _ _ _) |- _ =>
  rewrite Hsr, Hsr0, emb_inj in Hs end;
split; unfold sub2, ADGlib_model.pt; cbn [fst snd]; nsatz.
Qed.

Lemma sr_self :
  forall (A B : Point),
  not_equal A B -> signedRatio A B A B =N= one.
Proof.
prep.
rewrite one_emb; apply (sr_pt_enc SS U1 U2 og); [neq|ring|ring].
Qed.

Lemma sr_thales :
  forall (O A B C D : Point),
  collinear O A B ->
  collinear O C D ->
  parallel A C B D ->
  not_collinear O A C ->
  not_equal O A ->
  not_equal O B ->
  not_equal O C ->
  not_equal O D ->
  signedRatio O A O B =N= signedRatio O C O D.
Proof.
prep.
srk O A O B k1; srk O C O D k2; rewrite Hsr, Hsr0; apply emb_eqMN;
assert (Hs := ncol_cross SS U1 U2 og O A C ltac:(assumption));
coords;
assert (Hbd : ~ ((cx B - cx O) * (cy D - cy O) - (cy B - cy O) * (cx D - cx O)) =F= 0) by (intro Hz; apply Hs; nsatz);
apply subF__eq0, (cancelF _ _ Hbd); nsatz.
Qed.

Lemma sr_thales_converse :
  forall (T A A1 H O : Point),
  collinear T A A1 ->
  parallel A H A1 O ->
  signedRatio A H A1 O =N= signedRatio T A T A1 ->
  not_equal T A1 ->
  not_equal A1 O ->
  not_collinear T A H ->
  collinear T H O.
Proof.
prep.
srk A H A1 O k1; srk T A T A1 k2;
match goal with Hs : eqMN (signed_ratioM _ _ _ _) (signed_ratioM _ _ _ _) |- _ =>
  rewrite Hsr, Hsr0, emb_inj in Hs end;
apply (cross_col SS U1 U2 og); coords; nsatz.
Qed.

Lemma sr_thales_parts :
  forall (F D A C B : Point),
  collinear F D A ->
  collinear F C B ->
  parallel D C A B ->
  not_collinear F D C ->
  not_equal D A ->
  not_equal C B ->
  not_equal F D ->
  not_equal F C ->
  signedRatio F D D A =N= signedRatio F C C B.
Proof.
prep.
srk F D D A k1; srk F C C B k2; rewrite Hsr, Hsr0; apply emb_eqMN;
assert (Hs := ncol_cross SS U1 U2 og F D C ltac:(assumption));
coords; apply subF__eq0, (cancelF _ _ Hs); nsatz.
Qed.

Lemma sr_vector :
  forall (A B C D M : Point),
  midpoint M A C -> midpoint M B D -> not_equal D C -> signedRatio A B D C =N= one.
Proof.
prep.
repeat match goal with Hm : Definitions.midpoint _ _ _ |- _ =>
  apply (midpoint_coords SS U1 U2 og) in Hm; destruct Hm end;
rewrite one_emb; apply (sr_pt_enc SS U1 U2 og); [neq|nsatz|nsatz].
Qed.

Lemma times_negate_left :
  forall (X Y : Num),
  nonzero X -> nonzero Y -> times (negate X) Y =N= negate (times X Y).
Proof.
prep.
apply times_negate_left_M; assumption.
Qed.

Lemma times_negate_right :
  forall (X Y : Num),
  nonzero X -> nonzero Y -> times X (negate Y) =N= negate (times X Y).
Proof.
prep.
apply times_negate_right_M; assumption.
Qed.

Lemma vec_null :
  forall (A : Point),
  vec A A =V= vzero.
Proof.
prep.
split; unfold vzeroM, sub2; cbn [fst snd]; ring.
Qed.

Lemma vplus_zero :
  forall (X : Vec),
  vplus X vzero =V= X.
Proof.
prep.
split; unfold vplusM, vzeroM; cbn [fst snd]; ring.
Qed.

(** The last 19 axioms, proved after the split by geometry. *)

Lemma diff_of_mid :
  forall (M A B : Point),
  midpoint M A B -> not_equal A B -> not_equal M A.
Proof.
prep.
intro Heq; subst M;
match goal with H : Definitions.midpoint _ _ _ |- _ => destruct H as [_ Hc] end;
treat_equalities; tauto.
Qed.

Lemma diff_of_two_lines :
  forall (P R A B E : Point),
  collinear P A B ->
  collinear R A E ->
  not_equal P A ->
  not_collinear A B E ->
  not_equal P R.
Proof.
prep.
intro Heq; subst R;
match goal with Hn : ~ Definitions.collinear A B E |- _ => apply Hn end; ColR.
Qed.

Lemma diff_of_two_sides :
  forall (A B C P Q : Point),
  between C P A -> between A Q B -> not_collinear A B C -> not_equal P Q.
Proof.
prep.
intro Heq; subst Q;
match goal with Hn : ~ Definitions.collinear A B C |- _ => apply Hn end;
repeat match goal with H : Definitions.between _ _ _ |- _ => destruct H as [H [? ?]]; apply bet_col in H end;
ColR.
Qed.

Lemma diff_of_para_through :
  forall (O J A D B C : Point),
  parallel O J A D ->
  collinear O B C ->
  not_parallel A D B C ->
  not_equal O C ->
  not_equal B C ->
  not_equal J C.
Proof.
prep.
intro Heq; subst J;
match goal with Hn : ~ Definitions.parallel A D B C |- _ => apply Hn end;
apply par_col2_par with O C; [auto|apply par_symmetry; assumption|Col|Col].
Qed.

Lemma ncoll_of_eqangle_3 :
  forall (M A N D : Point),
  fullAngle M A M N =A= fullAngle D A D N ->
  not_collinear D A N ->
  not_equal M A ->
  not_equal M N ->
  not_collinear A M N.
Proof.
prep.
destruct (full_angles_ratios_properties.ncoll_of_eqangle M A N D) as [Hc _];
  [assumption|right; right; right; assumption|auto|auto|auto|auto|auto|];
intro; apply Hc; Col.
Qed.

Lemma sor_of_bet_2 :
  forall (X P Y Z : Point),
  between X P Y -> not_collinear X Y Z -> sameOrientation P Y Z X Y Z.
Proof.
prep.
unfold line_angles_ratios.sameOrientation in *; apply (eqo_crossP SS U1 U2 og);
match goal with H : Definitions.between X P Y |- _ =>
  destruct (betS_coords SS U1 U2 og X P Y H) as [t [Ht [Ht' [Hx Hy]]]] end;
assert (Hc : ~ crossP SS U1 U2 og X Y Z =F= 0) by (apply (ncol_cross SS U1 U2 og); assumption);
setoid_replace (crossP SS U1 U2 og P Y Z * crossP SS U1 U2 og X Y Z)
  with ((1 - t) * (crossP SS U1 U2 og X Y Z * crossP SS U1 U2 og X Y Z)) by (coords; nsatz);
apply posF_mul; [assumption|apply posF_square; assumption].
Qed.

Lemma bet_of_crossing :
  forall (B T C Q : Point),
  collinear C T Q ->
  sameOrientation B T C T B Q ->
  not_equal T C ->
  not_equal T Q ->
  between C T Q.
Proof.
prep.
unfold line_angles_ratios.sameOrientation in *;
match goal with H : eqo B T C T B Q |- _ => apply (eqo_crossP SS U1 U2 og) in H; rename H into HQ end;
assert (Hos : gc_oppositeSides B T C Q).
{ apply (os_crossP SS U1 U2 og).
  setoid_replace (- (crossP SS U1 U2 og B T C * crossP SS U1 U2 og B T Q))
    with (crossP SS U1 U2 og B T C * crossP SS U1 U2 og T B Q)
    by (unfold orientation_coordinates.crossP, crossF; ring); exact HQ. }
destruct Hos as [HnC [HnQ [T' [HTc HTb]]]];
assert (HCQ : C <> Q) by (intro; subst Q; treat_equalities; apply HnC; Col);
assert (HTT : T' = T)
  by (apply (l6_21 B T C Q T' T); [intro; apply HnC; Col|assumption|Col|Col|apply bet_col in HTb; Col|Col]);
subst T'; split; [exact HTb|split; auto].
Qed.

Lemma poly_sym : forall rx ry cx cy px py qx qy : F,
  rx*rx+ry*ry =F= cx*cx+cy*cy -> px*px+py*py =F= qx*qx+qy*qy ->
  crossF (rx-px) (ry-py) (cx-px) (cy-py) =F= 0 ->
  crossF (rx-qx) (ry-qy) (cx-qx) (cy-qy) =F= 0 ->
  sqnF (cx-rx) (cy-ry) * sqnF (qx-px) (qy-py) * (sqnF (px-rx) (py-ry) - sqnF (qx-cx) (qy-cy)) =F= 0.
Proof. intros; unfold sqnF, dotF, crossF in *; nsatz; simpl; try rewrite <- oppF_neq0; repeat apply neqO_mul_neqO; apply neq20. Qed.

Lemma congruent_of_symmetric_pairs :
  forall (O R C P Q : Point),
  congruent O R O C ->
  congruent O P O Q ->
  collinear P R C ->
  collinear Q R C ->
  not_equal R C ->
  not_equal P Q ->
  congruent R P C Q.
Proof.
prep.
repeat match goal with Hc : tarski_axioms.congruent _ _ _ _ |- _ =>
  apply (cong_d2 SS U1 U2 og) in Hc; unfold full_angles_theorems.d2, sqnF in Hc end.
coords.
assert (K := poly_sym (cx R - cx O) (cy R - cy O) (cx C - cx O) (cy C - cy O)
  (cx P - cx O) (cy P - cy O) (cx Q - cx O) (cy Q - cy O)
  ltac:(nsatz) ltac:(nsatz) ltac:(unfold crossF; nsatz) ltac:(unfold crossF; nsatz)).
apply (cong_d2 SS U1 U2 og); apply subF__eq0.
apply (cancelF _ _ (neqO_mul_neqO _ _ (d2_neq SS U1 U2 og R C ltac:(assumption))
  (d2_neq SS U1 U2 og P Q ltac:(assumption)))).
match type of K with ?x =F= _ => transitivity x; [|exact K] end.
unfold full_angles_theorems.d2, sqnF; ring.
Qed.

Lemma poly_iso : forall mx my nx ny rx ry : F,
  mx*mx+my*my =F= nx*nx+ny*ny ->
  dotF mx my rx ry * crossF rx ry nx ny =F= crossF mx my rx ry * dotF rx ry nx ny ->
  sqnF rx ry * sqnF nx ny * ((crossF rx ry mx my - crossF rx ry nx ny) * dotF rx ry (nx-mx) (ny-my)) =F= 0.
Proof. intros; unfold sqnF, dotF, crossF in *; nsatz; simpl; try rewrite <- oppF_neq0; repeat apply neqO_mul_neqO; apply neq20. Qed.

Lemma perp_of_iso_bisector :
  forall (O M N R : Point),
  congruent O M O N ->
  fullAngle O M O R =A= fullAngle O R O N ->
  sameOrientation O M R O R N ->
  not_equal M N ->
  perpendicular O R M N.
Proof.
prep.
match goal with Ho : line_angles_ratios.sameOrientation O M R O R N |- _ => rename Ho into HO;
  assert (Ho' := HO); destruct Ho' as [Hn1 [Hn2 _]];
  apply (eqo_crossP SS U1 U2 og) in HO end.
assert (HOR : O <> R) by (intro; subst; apply Hn1; Col).
assert (HOM : O <> M) by (intro; subst; apply Hn1; Col).
assert (HON : O <> N) by (intro; subst; apply Hn2; Col).
bridges SS U1 U2 og.
match goal with Hf : equalLineAngles O M O R O R O N |- _ =>
  apply (FA_FAeqF SS U1 U2 og) in Hf; unfold FAeqF in Hf; rename Hf into HF end.
match goal with Hc : tarski_axioms.congruent O M O N |- _ =>
  apply (cong_d2 SS U1 U2 og) in Hc; unfold full_angles_theorems.d2, sqnF in Hc end.
assert (K := poly_iso (cx M - cx O) (cy M - cy O) (cx N - cx O) (cy N - cy O)
  (cx R - cx O) (cy R - cy O) ltac:(nsatz) ltac:(exact HF)).
apply (dotF_perpendicular SS U1 U2 og); [assumption|assumption|].
assert (Hnz : ~ crossF (cx R - cx O) (cy R - cy O) (cx M - cx O) (cy M - cy O)
               - crossF (cx R - cx O) (cy R - cy O) (cx N - cx O) (cy N - cy O) =F= 0).
{ intro Hz.
  apply (posF_nonneg_neg (crossP SS U1 U2 og O R N * crossP SS U1 U2 og O R N));
    [apply nonnegF_square|].
  assert (E : crossP SS U1 U2 og O M R * crossP SS U1 U2 og O R N =F=
              - (crossP SS U1 U2 og O R N * crossP SS U1 U2 og O R N))
    by (revert Hz; unfold orientation_coordinates.crossP, crossF; intro; nsatz).
  rewrite <- E; exact HO. }
apply (cancelF _ _ Hnz).
apply (cancelF _ _ (neqO_mul_neqO _ _ (d2_neq SS U1 U2 og O R ltac:(assumption))
  (d2_neq SS U1 U2 og O N ltac:(assumption)))).
match type of K with ?x =F= _ => transitivity x; [|exact K] end.
unfold full_angles_theorems.d2, sqnF, dotF, crossF; ring.
Qed.

Lemma poly_chords : forall ax ay ex ey fx fy cx cy : F,
  ex*ex+ey*ey =F= ax*ax+ay*ay -> fx*fx+fy*fy =F= ax*ax+ay*ay -> cx*cx+cy*cy =F= ax*ax+ay*ay ->
  (ex-ax)*(ex-ax)+(ey-ay)*(ey-ay) =F= (fx-ax)*(fx-ax)+(fy-ay)*(fy-ay) ->
  sqnF (fx-ex) (fy-ey) * (dotF (ex-cx) (ey-cy) (ax-cx) (ay-cy) * crossF (ax-cx) (ay-cy) (fx-cx) (fy-cy)
   - crossF (ex-cx) (ey-cy) (ax-cx) (ay-cy) * dotF (ax-cx) (ay-cy) (fx-cx) (fy-cy)) =F= 0.
Proof. intros; unfold sqnF, dotF, crossF; nsatz. Qed.

Lemma bisector_of_chords :
  forall (O A E F C : Point),
  congruent O E O A ->
  congruent O F O A ->
  congruent O C O A ->
  congruent A E A F ->
  not_equal C E ->
  not_equal C F ->
  not_equal C A ->
  not_equal E F ->
  fullAngle C E C A =A= fullAngle C A C F.
Proof.
prep.
repeat match goal with Hc : tarski_axioms.congruent _ _ _ _ |- _ =>
  apply (cong_d2 SS U1 U2 og) in Hc; unfold full_angles_theorems.d2, sqnF in Hc end.
assert (K := poly_chords (cx A - cx O) (cy A - cy O) (cx E - cx O) (cy E - cy O)
  (cx F - cx O) (cy F - cy O) (cx C - cx O) (cy C - cy O)
  ltac:(nsatz) ltac:(nsatz) ltac:(nsatz) ltac:(nsatz)).
apply (FAeqF_FA SS U1 U2 og); [assumption|assumption|assumption|assumption|].
unfold FAeqF; apply subF__eq0.
apply (cancelF _ _ (d2_neq SS U1 U2 og E F ltac:(assumption))).
match type of K with ?x =F= _ => transitivity x; [|exact K] end.
unfold full_angles_theorems.d2, sqnF, dotF, crossF; ring.
Qed.

Lemma poly_inc : forall ax ay ex ey fx fy cx cy jx jy : F,
  ex*ex+ey*ey =F= ax*ax+ay*ay -> fx*fx+fy*fy =F= ax*ax+ay*ay -> cx*cx+cy*cy =F= ax*ax+ay*ay ->
  (ex-ax)*(ex-ax)+(ey-ay)*(ey-ay) =F= (fx-ax)*(fx-ax)+(fy-ay)*(fy-ay) ->
  (jx-ax)*(jx-ax)+(jy-ay)*(jy-ay) =F= (ex-ax)*(ex-ax)+(ey-ay)*(ey-ay) ->
  crossF (jx-cx) (jy-cy) (ax-cx) (ay-cy) =F= 0 ->
  sqnF (fx-ex) (fy-ey) * sqnF (ax-cx) (ay-cy) * (dotF (cx-ex) (cy-ey) (jx-ex) (jy-ey) * crossF (jx-ex) (jy-ey) (fx-ex) (fy-ey)
   - crossF (cx-ex) (cy-ey) (jx-ex) (jy-ey) * dotF (jx-ex) (jy-ey) (fx-ex) (fy-ey)) =F= 0.
Proof. intros; unfold sqnF, dotF, crossF in *; nsatz; simpl; try rewrite <- oppF_neq0; repeat apply neqO_mul_neqO; apply neq20. Qed.

Lemma bisector_incenter_conv :
  forall (O A E F C J : Point),
  congruent O E O A ->
  congruent O F O A ->
  congruent O C O A ->
  congruent A E A F ->
  collinear J C A ->
  congruent A J A E ->
  not_equal C E ->
  not_equal C F ->
  not_equal C A ->
  not_equal E F ->
  not_equal J E ->
  fullAngle E C E J =A= fullAngle E J E F.
Proof.
prep.
repeat match goal with Hc : tarski_axioms.congruent _ _ _ _ |- _ =>
  apply (cong_d2 SS U1 U2 og) in Hc; unfold full_angles_theorems.d2, sqnF in Hc end.
coords.
assert (K := poly_inc (cx A - cx O) (cy A - cy O) (cx E - cx O) (cy E - cy O)
  (cx F - cx O) (cy F - cy O) (cx C - cx O) (cy C - cy O) (cx J - cx O) (cy J - cy O)
  ltac:(nsatz) ltac:(nsatz) ltac:(nsatz) ltac:(nsatz) ltac:(nsatz)
  ltac:(unfold crossF; nsatz)).
apply (FAeqF_FA SS U1 U2 og); [neq|neq|neq|assumption|].
unfold FAeqF; apply subF__eq0.
apply (cancelF _ _ (neqO_mul_neqO _ _ (d2_neq SS U1 U2 og E F ltac:(assumption))
  (d2_neq SS U1 U2 og C A ltac:(assumption)))).
match type of K with ?x =F= _ => transitivity x; [|exact K] end.
unfold full_angles_theorems.d2, sqnF, dotF, crossF; ring.
Qed.

Lemma ncoll_of_arc_midpoint :
  forall (O A B C D : Point),
  circumcenter O A B C ->
  congruent O D O A ->
  congruent D A D B ->
  sameOrientation A B D B A C ->
  not_collinear A B C ->
  not_collinear O A D.
Proof.
prep.
intro Hc.
assert (HOB : gc_congruent O A O B) by (destruct H as [Hc1 Hc2]; spliter; Cong).
destruct (l7_20 O A D) as [Heq|Hm]; [Col|Cong| |].
- subst D; apply H4; apply (cong_reverse_identity A); Cong.
- apply (d2_neq SS U1 U2 og A B H4).
  apply (cong_d2 SS U1 U2 og) in HOB; apply (cong_d2 SS U1 U2 og) in H0;
  apply (cong_d2 SS U1 U2 og) in H1;
  destruct (midpoint_coords SS U1 U2 og O A D Hm) as [Mx My].
  revert HOB H0 H1 Mx My; unfold full_angles_theorems.d2, sqnF; intros; nsatz.
Qed.

(** The algebra, with the vectors a, b, d, e, f from the centre O
    (C - O = - b). *)
Lemma npara_arc_alg : forall a1 a2 b1 b2 d1 d2 e1 e2 f1 f2 : F,
  sqnF b1 b2 =F= sqnF a1 a2 ->
  sqnF d1 d2 =F= sqnF a1 a2 ->
  sqnF e1 e2 =F= sqnF a1 a2 ->
  sqnF f1 f2 =F= sqnF a1 a2 ->
  sqnF (e1 - a1) (e2 - a2) =F= sqnF e1 e2 ->
  sqnF (f1 - a1) (f2 - a2) =F= sqnF f1 f2 ->
  sqnF (d1 - a1) (d2 - a2) =F= sqnF (d1 - b1) (d2 - b2) ->
  crossF (d1 - a1) (d2 - a2) b1 b2 =F= 0 ->
  ~ sqnF (a1 - b1) (a2 - b2) =F= 0 ->
  ~ sqnF (a1 + b1) (a2 + b2) =F= 0 ->
  ~ sqnF (e1 - f1) (e2 - f2) =F= 0 ->
  ~ sqnF (b1 + e1) (b2 + e2) =F= 0 ->
  ~ sqnF (b1 + f1) (b2 + f2) =F= 0 ->
  False.
Proof.
intros a1 a2 b1 b2 d1 d2 e1 e2 f1 f2 Hb Hd He Hf HeA HfA HdA Hpar Nab Napb Nef Nbe Nbf.
assert (Ns : ~ crossF a1 a2 b1 b2 =F= 0).
{ intro Z; apply (neqO_mul_neqO _ _ Nab Napb).
  clear - Hb Z; unfold sqnF, crossF in *; nsatz. }
assert (S1 : crossF d1 d2 (a1 + b1) (a2 + b2) =F= 0).
{ apply (cancelF ((1 + 1) * sqnF (a1 - b1) (a2 - b2)));
    [apply neqO_mul_neqO; [apply neq20|exact Nab]|].
  clear - Hb HdA; unfold sqnF, crossF in *; nsatz. }
assert (W1 : d1 - (a1 + b1) =F= 0).
{ apply (cancelF (crossF a1 a2 b1 b2)); [exact Ns|].
  clear - S1 Hpar; unfold sqnF, crossF in *; nsatz. }
assert (W2 : d2 - (a2 + b2) =F= 0).
{ apply (cancelF (crossF a1 a2 b1 b2)); [exact Ns|].
  clear - S1 Hpar; unfold sqnF, crossF in *; nsatz. }
assert (S3 : sqnF a1 a2 + (1 + 1) * dotF a1 a2 b1 b2 =F= 0).
{ clear - W1 W2 Hd Hb; unfold sqnF, dotF in *; nsatz. }
assert (S4e : dotF a1 a2 (- b1 - e1) (- b2 - e2) =F= 0).
{ apply (cancelF (1 + 1)); [apply neq20|].
  clear - S3 HeA He; unfold sqnF, dotF in *; nsatz. }
assert (S4f : dotF a1 a2 (- b1 - f1) (- b2 - f2) =F= 0).
{ apply (cancelF (1 + 1)); [apply neq20|].
  clear - S3 HfA Hf; unfold sqnF, dotF in *; nsatz. }
assert (S5 : crossF (- b1 - e1) (- b2 - e2) (- b1 - f1) (- b2 - f2) =F= 0).
{ apply (cancelF (crossF a1 a2 b1 b2)); [exact Ns|].
  clear - S4e S4f; unfold crossF, dotF in *; nsatz. }
apply (neqO_mul_neqO _ _ (neqO_mul_neqO _ _ Nbe Nbf) Nef).
clear - S5 Hb He Hf; unfold sqnF, crossF in *; nsatz.
Qed.

Lemma npara_of_arc_midpoint :
  forall (O A B C D E F : Point),
  midpoint O B C ->
  congruent O A O B ->
  not_equal A B ->
  not_equal A C ->
  congruent O E O B ->
  congruent E A E O ->
  congruent O F O B ->
  congruent F A F O ->
  not_equal E F ->
  not_equal C E ->
  not_equal C F ->
  congruent O D O B ->
  congruent D A D B ->
  sameOrientation A B D B A C ->
  not_parallel A D B C.
Proof.
prep.
intro Hp; apply (par_cross SS U1 U2 og) in Hp.
destruct (midpoint_coords SS U1 U2 og O B C H) as [Mx My].
apply (cong_d2 SS U1 U2 og) in H0, H3, H4, H5, H6, H10, H11.
assert (HCx : cx C =F= cx O + cx O - cx B) by (clear - Mx; nsatz).
assert (HCy : cy C =F= cy O + cy O - cy B) by (clear - My; nsatz).
apply (npara_arc_alg (cx A - cx O) (cy A - cy O) (cx B - cx O) (cy B - cy O)
  (cx D - cx O) (cy D - cy O) (cx E - cx O) (cy E - cy O) (cx F - cx O) (cy F - cy O));
  unfold full_angles_theorems.d2, fcross, vx, vy in *.
- clear - H0; unfold sqnF in *; nsatz.
- clear - H0 H10; unfold sqnF in *; nsatz.
- clear - H0 H3; unfold sqnF in *; nsatz.
- clear - H0 H5; unfold sqnF in *; nsatz.
- clear - H4; unfold sqnF in *; nsatz.
- clear - H6; unfold sqnF in *; nsatz.
- clear - H11; unfold sqnF in *; nsatz.
- apply (cancelF (1 + 1)); [apply neq20|].
  clear - Hp HCx HCy; unfold crossF in *; rewrite HCx, HCy in Hp; nsatz.
- intro Z; apply (d2_neq SS U1 U2 og A B H1); unfold full_angles_theorems.d2, sqnF in *; nsatz.
- intro Z; apply (d2_neq SS U1 U2 og A C H2); unfold full_angles_theorems.d2, sqnF in *;
  rewrite HCx, HCy; nsatz.
- intro Z; apply (d2_neq SS U1 U2 og E F H7); unfold full_angles_theorems.d2, sqnF in *; nsatz.
- intro Z; apply (d2_neq SS U1 U2 og C E H8); unfold full_angles_theorems.d2, sqnF in *;
  rewrite HCx, HCy; nsatz.
- intro Z; apply (d2_neq SS U1 U2 og C F H9); unfold full_angles_theorems.d2, sqnF in *;
  rewrite HCx, HCy; nsatz.
Qed.

Lemma ratio_cancel_M : forall a b c d e f g,
  eqMN (ratioM a b) (ratioM e f) -> eqMN (ratioM c d) (ratioM e g) ->
  eqMN (ratioM b d) (ratioM f g) ->
  nonzeroM b -> nonzeroM d -> nonzeroM f -> nonzeroM g -> eqMN a c.
Proof.
intros a b c d e f g [H1 H2] [H3 H4] [H5 H6] Hb Hd Hf Hg.
unfold ratioM, nonzeroM in *; rewrite !nval_timesM, !nval_reciprocalM in H1, H3, H5.
unfold timesM, reciprocalM in H2, H4, H6; cbn [fst snd] in H2, H4, H6.
assert (NB := nval_nz b); assert (ND := nval_nz d); assert (NF := nval_nz f); assert (NG := nval_nz g).
assert (E1 : nval a * nval f =F= nval e * nval b).
{ setoid_replace (nval a * nval f) with (nval a * (1 / nval b) * (nval b * nval f)) by (field; exact NB).
  rewrite H1; field; exact NF. }
assert (E2 : nval c * nval g =F= nval e * nval d).
{ setoid_replace (nval c * nval g) with (nval c * (1 / nval d) * (nval d * nval g)) by (field; exact ND).
  rewrite H3; field; exact NG. }
assert (E3 : nval b * nval g =F= nval f * nval d).
{ setoid_replace (nval b * nval g) with (nval b * (1 / nval d) * (nval d * nval g)) by (field; exact ND).
  rewrite H5; field; exact NG. }
split; [|nsatz].
assert (Z : nval a - nval c =F= 0).
{ apply (cancelF (nval f * nval g)); [apply mulF_neq0; assumption|nsatz]. }
nsatz.
Qed.

Lemma ratio_cancel :
  forall (X11 X12 Y11 Y12 X21 X22 Y21 Y22 Z1 Z2 W11 W12 W21 W22 : Point),
  ratio (length X11 X12) (length Y11 Y12) =N= ratio (length Z1 Z2) (length W11 W12) ->
  ratio (length X21 X22) (length Y21 Y22) =N= ratio (length Z1 Z2) (length W21 W22) ->
  ratio (length Y11 Y12) (length Y21 Y22) =N= ratio (length W11 W12) (length W21 W22) ->
  nonzero (length Y11 Y12) ->
  nonzero (length Y21 Y22) ->
  nonzero (length W11 W12) ->
  nonzero (length W21 W22) ->
  length X11 X12 =N= length X21 X22.
Proof.
prep.
apply (length_congruent SS U1 U2 og); eapply ratio_cancel_M; eassumption.
Qed.

Lemma ratio_cancel_rev_M : forall a b c d e f g,
  eqMN a c ->
  eqMN (ratioM a b) (ratioM e f) -> eqMN (ratioM c d) (ratioM e g) ->
  nonzeroM a -> nonzeroM b -> nonzeroM d -> nonzeroM e -> nonzeroM f -> nonzeroM g ->
  eqMN (ratioM b d) (ratioM f g).
Proof.
intros a b c d e f g [H0 H0'] [H1 H2] [H3 H4] Ha Hb Hd He Hf Hg.
unfold ratioM, nonzeroM in *; rewrite !nval_timesM, !nval_reciprocalM in H1, H3.
unfold timesM, reciprocalM in H2, H4; cbn [fst snd] in H2, H4.
assert (NB := nval_nz b); assert (ND := nval_nz d); assert (NF := nval_nz f);
assert (NG := nval_nz g); assert (NE := nval_nz e).
assert (E1 : nval a * nval f =F= nval e * nval b).
{ setoid_replace (nval a * nval f) with (nval a * (1 / nval b) * (nval b * nval f)) by (field; exact NB).
  rewrite H1; field; exact NF. }
assert (E2 : nval c * nval g =F= nval e * nval d).
{ setoid_replace (nval c * nval g) with (nval c * (1 / nval d) * (nval d * nval g)) by (field; exact ND).
  rewrite H3; field; exact NG. }
assert (E3 : nval b * nval g - nval f * nval d =F= 0).
{ apply (cancelF (nval e)); [assumption|nsatz]. }
split; [|unfold timesM, reciprocalM; cbn [fst snd]; nsatz].
rewrite !nval_timesM, !nval_reciprocalM.
setoid_replace (nval b * (1 / nval d)) with (nval b * nval g / (nval d * nval g)) by (field; split; assumption).
setoid_replace (nval b * nval g) with (nval f * nval d) by nsatz.
field; split; assumption.
Qed.

Lemma ratio_cancel_rev :
  forall (X11 X12 Y11 Y12 X21 X22 Y21 Y22 Z1 Z2 W11 W12 W21 W22 : Point),
  length X11 X12 =N= length X21 X22 ->
  ratio (length X11 X12) (length Y11 Y12) =N= ratio (length Z1 Z2) (length W11 W12) ->
  ratio (length X21 X22) (length Y21 Y22) =N= ratio (length Z1 Z2) (length W21 W22) ->
  nonzero (length X11 X12) ->
  nonzero (length Y11 Y12) ->
  nonzero (length Y21 Y22) ->
  nonzero (length Z1 Z2) ->
  nonzero (length W11 W12) ->
  nonzero (length W21 W22) ->
  ratio (length Y11 Y12) (length Y21 Y22) =N= ratio (length W11 W12) (length W21 W22).
Proof.
prep.
match goal with Hc : tarski_axioms.congruent _ _ _ _ |- _ =>
  apply (length_congruent SS U1 U2 og) in Hc; eapply ratio_cancel_rev_M; [exact Hc|..] end;
eassumption.
Qed.

Lemma tangent_secant_ratio :
  forall (O A B C S : Point),
  perpendicular O C C S ->
  circumcenter O A B C ->
  collinear S A B ->
  not_collinear A B C ->
  not_equal S A ->
  not_equal S B ->
  ratio (length S C) (length S A) =N= ratio (length S B) (length S C).
Proof.
prep.
match goal with Hc : circumcenter.circumcenter O A B C |- _ =>
  apply (circumcenter_d2 SS U1 U2 og) in Hc; destruct Hc as [HO1 HO2] end.
match goal with Hp : Definitions.perpendicular O C C S |- _ =>
  apply (perpendicular_fdot SS U1 U2 og) in Hp; destruct Hp as [HOC [HCS Hd]] end.
assert (HAB : A <> B) by (intro; subst; apply H2; Col).
destruct (sr_pt_val SS U1 U2 og A S A B HAB (col_crossF SS U1 U2 og A S B ltac:(Col))) as [l [Lx [Ly _]]].
apply (equalRatios_ER SS U1 U2 og); split; [auto|split; [auto|]].
clear - HO1 HO2 Hd Lx Ly; revert HO1 HO2 Hd Lx Ly;
unfold d2, sqnF, fdot, dotF, full_angles_coordinates.vx, full_angles_coordinates.vy; intros; nsatz.
Qed.

Lemma betS_neq13_l : forall A B C, Definitions.between A B C -> A <> C.
Proof.
intros A B C [H [H1 H2]] HAC; subst C; apply H1; apply between_identity, H.
Qed.

Lemma cyc_of_chords :
  forall (T C Q D S : Point),
  between C T Q ->
  between D T S ->
  ratio (length T Q) (length T D) =N= ratio (length T S) (length T C) ->
  not_collinear C T D ->
  concyclic Q C D S.
Proof.
prep.
destruct (betS_coords SS U1 U2 og C T Q ltac:(assumption)) as [t [Ht [Ht' [Hx Hy]]]].
destruct (betS_coords SS U1 U2 og D T S ltac:(assumption)) as [s [Hs [Hs' [Hx' Hy']]]].
match goal with Hr : equalRatios T Q T D T S T C |- _ =>
  apply (equalRatios_ER SS U1 U2 og) in Hr; destruct Hr as [_ [_ Er]] end.
assert (HCQ : C <> Q) by (apply (betS_neq13_l C T Q); assumption).
assert (HDS : D <> S) by (apply (betS_neq13_l D T S); assumption).
assert (HCT : C <> T) by (intro; subst; apply H2; Col).
assert (Hn : ~ Definitions.collinear C D Q).
{ intro Hc; apply H2.
  assert (Hc' : Definitions.collinear C T Q) by (match goal with Hb : Definitions.between C T Q |- _ => destruct Hb as [Hb _]; apply bet_col, Hb end).
  ColR. }
destruct (exists_circumcenter C D Q Hn) as [O HO].
assert (HO' := HO); apply (circumcenter_d2 SS U1 U2 og) in HO'; destruct HO' as [HO1 HO2].
assert (Hz : t * (1 - t) * d2 SS U1 U2 og C Q =F= s * (1 - s) * d2 SS U1 U2 og D S).
{ apply sq_eq_pos;
  [revert Er Hx Hy Hx' Hy'; unfold d2, sqnF; intros; nsatz
  |apply posF_mul; (apply posF_mul; [apply posF_mul; assumption|apply (d2_pos SS U1 U2 og); assumption])]. }
assert (HOS : gc_congruent O S O C).
{ apply (cong_d2 SS U1 U2 og), subF__eq0, (cancelF s _ (posF_neq0 _ Hs)).
  clear - Hz HO1 HO2 Hx Hy Hx' Hy'; revert Hz HO1 HO2 Hx Hy Hx' Hy'; unfold d2, sqnF; intros; nsatz. }
assert (Hc := circumcenter_concyclic O C D Q S HO HOS); cyc.
Qed.

Lemma pedal_ratio_2 :
  forall (A B C D P Q : Point),
  concyclic D A B C ->
  foot P D B C ->
  foot Q D C A ->
  not_equal A B ->
  not_equal D A ->
  not_equal D B ->
  not_equal D C ->
  ratio (length P Q) (length B A) =N= ratio (length D P) (length D B).
Proof.
intros A B C D P Q H H0 H1 H2 H3 H4 H5.
assert (K1 : concyclic D B A C) by (clear - H; prep; cyc).
assert (K2 : foot Q D A C).
clear - H1; prep. unfold footT in *. destruct H1 as [Ha [Hb [Hc|Hc]]].
split; [neq|split; [Col|left; assumption]].
split; [neq|split; [Col|right; Perp]].
assert (K3 : foot P D C B).
clear - H0; prep. unfold footT in *. destruct H0 as [Ha [Hb [Hc|Hc]]].
split; [neq|split; [Col|left; assumption]].
split; [neq|split; [Col|right; Perp]].
assert (K4 : not_equal B A) by (clear - H2; prep; neq).
pose proof (ADGlib_plane_core_GeoCoq.pedal_ratio_1 SS U1 U2 og B A C D Q P K1 K2 K3 K4 H4 H3 H5) as K.
unfold ADGM in *; simpl in *.
rewrite (lengthM_sym P Q), (lengthM_sym B A); exact K.
Qed.

(** Two points v, w with g.v = g.w = 0 (g <> 0) are parallel. *)
Lemma rc_perp_par : forall g1 g2 u1 u2 v1 v2 : F,
  ~ sqnF g1 g2 =F= 0 -> dotF g1 g2 u1 u2 =F= 0 -> dotF g1 g2 v1 v2 =F= 0 ->
  crossF u1 u2 v1 v2 =F= 0.
Proof.
intros g1 g2 u1 u2 v1 v2 Ng Hu Hv; apply (cancelF (sqnF g1 g2)); [exact Ng|].
unfold sqnF, dotF, crossF in *; nsatz.
Qed.

(** A vector u parallel to v (v <> 0) with g.v = 0 satisfies g.u = 0. *)
Lemma rc_par_perp : forall g1 g2 u1 u2 v1 v2 : F,
  ~ sqnF v1 v2 =F= 0 -> crossF u1 u2 v1 v2 =F= 0 -> dotF g1 g2 v1 v2 =F= 0 ->
  dotF g1 g2 u1 u2 =F= 0.
Proof.
intros g1 g2 u1 u2 v1 v2 Nv Hc Hd; apply (cancelF (sqnF v1 v2)); [exact Nv|].
unfold sqnF, dotF, crossF in *; nsatz.
Qed.

(** Three distinct points of a circle are not collinear. *)
Lemma rc_circle_ncol : forall o1 o2 a1 a2 b1 b2 c1 c2 : F,
  sqnF (b1 - o1) (b2 - o2) =F= sqnF (a1 - o1) (a2 - o2) ->
  sqnF (c1 - o1) (c2 - o2) =F= sqnF (a1 - o1) (a2 - o2) ->
  crossF (b1 - a1) (b2 - a2) (c1 - a1) (c2 - a2) =F= 0 ->
  ~ sqnF (b1 - a1) (b2 - a2) =F= 0 -> ~ sqnF (c1 - a1) (c2 - a2) =F= 0 ->
  ~ sqnF (c1 - b1) (c2 - b2) =F= 0 -> False.
Proof.
intros o1 o2 a1 a2 b1 b2 c1 c2 Hb Hc Hx N1 N2 N3.
apply (neqO_mul_neqO _ _ (neqO_mul_neqO _ _ N1 N2) N3).
unfold sqnF, crossF in *; nsatz.
Qed.

Lemma radical_center :
  forall (O1 O2 X Y A M D N Q : Point),
  congruent O1 Y O1 X ->
  congruent O1 A O1 X ->
  congruent O1 M O1 X ->
  congruent O2 Y O2 X ->
  congruent O2 D O2 X ->
  congruent O2 N O2 X ->
  concyclic D A M N ->
  not_equal X Y ->
  not_equal A M ->
  not_equal D N ->
  not_collinear A M N ->
  not_equal O1 O2 ->
  not_equal A X ->
  not_equal A Y ->
  collinear Q A M ->
  collinear Q X Y ->
  collinear Q D N.
Proof.
prep.
apply (collinear_fcross SS U1 U2 og).
apply (col_crossF SS U1 U2 og) in H13, H14.
destruct (full_angles_theorems.concyclic_center SS U1 U2 og D A M N H5) as [O3 [Oc1 [Oc2 Oc3]]].
apply (cong_d2 SS U1 U2 og) in H, H0, H1, H2, H3, H4.
assert (NXY := d2_neq SS U1 U2 og X Y H6).
assert (NAM := d2_neq SS U1 U2 og A M H7).
assert (NDN := d2_neq SS U1 U2 og D N H8).
assert (N12 := d2_neq SS U1 U2 og O2 O1 ltac:(neq)).
assert (NAX := d2_neq SS U1 U2 og A X H11).
assert (NAY := d2_neq SS U1 U2 og A Y H12).
unfold full_angles_theorems.d2, fcross, vx, vy in *.
(* the power of Q to the first circle is its power to the second one *)
assert (P12 : dotF (cx O1 - cx O2) (cy O1 - cy O2) (cx Q - cx X) (cy Q - cy X) =F= 0).
{ apply (rc_par_perp _ _ _ _ (cx Y - cx X) (cy Y - cy X));
    [intro Z; apply NXY; clear - Z; unfold sqnF in *; nsatz
    |clear - H14; unfold crossF in *; nsatz
    |apply (cancelF (1 + 1)); [apply neq20|]; clear - H H2; unfold sqnF, dotF in *; nsatz]. }
(* the power of Q to the first circle is its power to the third one *)
assert (P13 : dotF (cx O1 - cx O3) (cy O1 - cy O3) (cx Q - cx A) (cy Q - cy A) =F=
              dotF (cx O1 - cx O3) (cy O1 - cy O3) (cx A - cx A) (cy A - cy A)).
{ assert (K : dotF (cx O1 - cx O3) (cy O1 - cy O3) (cx Q - cx A) (cy Q - cy A) =F= 0).
  { apply (rc_par_perp _ _ _ _ (cx M - cx A) (cy M - cy A));
      [exact NAM
      |clear - H13; unfold crossF in *; nsatz
      |apply (cancelF (1 + 1)); [apply neq20|]; clear - H0 H1 Oc1 Oc2; unfold sqnF, dotF in *; nsatz]. }
  rewrite K; unfold dotF; ring. }
destruct (eq_dec_points O2 O3) as [Heq|Hneq].
- subst O3.
  (* A is on the first two circles, which meet at X and Y only *)
  exfalso; apply (rc_circle_ncol (cx O1) (cy O1) (cx X) (cy X) (cx Y) (cy Y) (cx A) (cy A)).
  + clear - H; unfold sqnF in *; nsatz.
  + clear - H0; unfold sqnF in *; nsatz.
  + apply (rc_perp_par (cx O1 - cx O2) (cy O1 - cy O2)); [exact N12| |];
      apply (cancelF (1 + 1)); try apply neq20.
    * clear - H H2; unfold sqnF, dotF in *; nsatz.
    * clear - H0 H3 Oc1; unfold sqnF, dotF in *; nsatz.
  + intro Z; apply NXY; clear - Z; unfold sqnF in *; nsatz.
  + intro Z; apply NAX; clear - Z; unfold sqnF in *; nsatz.
  + intro Z; apply NAY; clear - Z; unfold sqnF in *; nsatz.
- assert (N23 := d2_neq SS U1 U2 og O3 O2 ltac:(neq)); unfold full_angles_theorems.d2 in N23.
  apply (rc_perp_par (cx O2 - cx O3) (cy O2 - cy O3));
    [intro Z; apply N23; clear - Z; unfold sqnF in *; nsatz| |];
    apply (cancelF (1 + 1)); try apply neq20.
  + clear - H H0 H2 H3 Oc1 P12 P13; unfold sqnF, dotF in *; nsatz.
  + clear - H H0 H2 H3 H4 Oc1 Oc3 P12 P13; unfold sqnF, dotF in *; nsatz.
Qed.

End ADGlib_plane_unused_GeoCoq.
