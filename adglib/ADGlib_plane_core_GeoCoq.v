(** * The axioms of the former ADGlib.ax hold in the model of the Euclidean plane

    One lemma per axiom, in the model of a Euclidean Tarski plane with an
    orthonormal grid ([ADGlib_model.v]).  Since the split of TPTP-ADGlib by
    geometry, the axioms of ADGlib.ax are in the files ADGlib_<geometry>.ax; the
    instances of their classes are in [ADGlib_<geometry>_GeoCoq.v]. *)

Require Import GeoCoq.Main.main.
Require Import ADGlib.ADGlib_tactics.
Require Import ADGlib.ADGlib_lemmas.
Require Import ADGlib.ADGlib_GM_lemmas.
Require Import ADGlib.ADGlib_area_lemmas.
Require Import ADGlib.ADGlib_constants_lemmas.
Require Import ADGlib.ADGlib_signature.

(** The predicates of GeoCoq whose names are also those of predicates of
    ADGlib (the names of the ADG signature): in this file the names are those
    of ADGlib, and the proofs write the predicates of GeoCoq gc_<name>. *)
Local Notation gc_congruent := GeoCoq.Axioms.tarski_axioms.congruent (only parsing).
Local Notation gc_congruentTriangles := GeoCoq.Axioms.Definitions.congruentTriangles (only parsing).
Local Notation gc_oppositeSides := GeoCoq.Axioms.Definitions.oppositeSides (only parsing).
Local Notation gc_sameSide := GeoCoq.Axioms.Definitions.sameSide (only parsing).
Local Notation gc_rightAngle := GeoCoq.Axioms.Definitions.rightAngle (only parsing).
Local Notation gc_similarTriangles := GeoCoq.Axioms.Definitions.similarTriangles (only parsing).
Local Notation gc_sameOrientation := GeoCoq.Main.Annexes.line_angles_ratios.sameOrientation (only parsing).

Local Open Scope FAScope.
Local Open Scope ADGlib_scope.

Section ADGlib_plane_core_GeoCoq.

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

Lemma os_transfer :
  forall (X Y Z U V : Point),
  not_collinear X Y V ->
  not_opposite_sides X Y U V ->
  oppositeSides X Y Z U ->
  oppositeSides Y X Z V.
Proof.
prep.
eapply (side_trans SS U1 U2 og); eassumption.
Qed.

Lemma nos_of_bet :
  forall (X Y Z U : Point),
  between U Z X -> not_collinear X Y Z -> not_opposite_sides X Y Z U.
Proof.
prep.
match goal with H : Definitions.between _ _ _ |- _ => destruct H as [? [? ?]] end;
apply (bet_not_os SS U1 U2 og); assumption.
Qed.

Lemma coll_of_mid :
  forall (X Y Z : Point),
  midpoint Y X Z -> collinear X Y Z.
Proof.
prep.
match goal with H : Definitions.midpoint _ _ _ |- _ => destruct H end; apply bet_col; assumption.
Qed.

Lemma bet_of_mid :
  forall (X Y Z : Point),
  midpoint Z X Y -> not_equal X Y -> between X Z Y.
Proof.
prep.
match goal with Hm : Definitions.midpoint Z X Y |- _ =>
  assert (Hm' := Hm); destruct Hm' as [Hb _];
  split; [exact Hb|split; intro; subst;
    [apply is_midpoint_id in Hm|apply is_midpoint_id_2 in Hm]; congruence] end.
Qed.

Lemma ss_of_iso_apex :
  forall (A B C E : Point),
  congruent B A B C -> perpendicular A E A C -> not_equal A C -> sameSide A E B C.
Proof.
prep.
apply (isosceles_side SS U1 U2 og); assumption.
Qed.

Lemma sor_trans :
  forall (A B C D E F G H I : Point),
  sameOrientation A B C D E F -> sameOrientation D E F G H I -> sameOrientation A B C G H I.
Proof.
prep.
eapply (eqo_trans SS U1 U2 og); eassumption.
Qed.

Lemma sor_of_bet_1 :
  forall (X P Y Z : Point),
  between X P Y -> not_collinear X Y Z -> sameOrientation X P Z X Y Z.
Proof.
prep.
unfold gc_sameOrientation in *; apply (eqo_crossP SS U1 U2 og);
match goal with H : Definitions.between X P Y |- _ =>
  destruct (betS_coords SS U1 U2 og X P Y H) as [t [Ht [Ht' [Hx Hy]]]] end;
assert (Hc : ~ crossP SS U1 U2 og X Y Z =F= 0) by (apply (ncol_cross SS U1 U2 og); assumption);
setoid_replace (crossP SS U1 U2 og X P Z * crossP SS U1 U2 og X Y Z)
  with (t * (crossP SS U1 U2 og X Y Z * crossP SS U1 U2 og X Y Z)) by (coords; nsatz);
apply posF_mul; [assumption|apply posF_square; assumption].
Qed.

Lemma nbet_of_tangent :
  forall (O A B C S : Point),
  perpendicular O C C S ->
  circumcenter O A B C ->
  collinear S A B ->
  not_collinear A B C ->
  not_between A S B.
Proof.
prep.
intro Hb; bet_c;
match goal with H : circumcenter.circumcenter _ _ _ _ |- _ => destruct H as [HC1 [HC2 _]] end;
apply (cong_d2 SS U1 U2 og) in HC1; apply (cong_d2 SS U1 U2 og) in HC2;
assert (Hp := right_pyth O C S ltac:(Perp));
assert (Hpos : PosF (d2 SS U1 U2 og C S + t * (1 - t) * d2 SS U1 U2 og A B))
  by (apply posF_add; [d2pos|apply posF_mul; [apply posF_mul; assumption|d2pos]]);
apply (posF_neq0 _ Hpos);
revert HC1 HC2 Hp; unfold full_angles_theorems.d2, sqnF; intros; nsatz.
Qed.

Lemma bet_of_bisector_foot :
  forall (A B C K : Point),
  fullAngle A B A K =A= fullAngle A K A C ->
  sameOrientation A B K A K C ->
  collinear K B C ->
  not_collinear A B C ->
  between B K C.
Proof.
prep.
match goal with Ho : gc_sameOrientation A B K A K C |- _ =>
  assert (Hos : gc_oppositeSides A K B C) by
    (apply (eqo_os SS U1 U2 og); apply eqo_perm_123_231, eqo_perm_123_231, eqo_perm_213; exact Ho) end;
destruct Hos as [HnB [HnC [T [HTc HTb]]]];
assert (HTK : T = K)
  by (apply (l6_21 A K B C T K); [intro; apply HnB; Col|assumption|Col|Col|apply bet_col in HTb; Col|Col]);
subst T; split; [exact HTb|split; intro; subst; [apply HnB; Col|apply HnC; Col]].
Qed.

Lemma sor_along_line :
  forall (A B C R K : Point),
  sameOrientation A B R A R C ->
  collinear K A R ->
  not_equal K A ->
  not_collinear A B K ->
  not_collinear A K C ->
  sameOrientation A B K A K C.
Proof.
prep.
unfold gc_sameOrientation in *; apply (eqo_crossP SS U1 U2 og);
match goal with H : eqo A B R A R C |- _ => apply (eqo_crossP SS U1 U2 og) in H; rename H into HQ end;
assert (Hk1 : ~ crossP SS U1 U2 og A B K =F= 0) by (apply (ncol_cross SS U1 U2 og); assumption);
assert (Hk2 : ~ crossP SS U1 U2 og A R C =F= 0)
  by (intro Hz; apply (posF_neq0 _ HQ); rewrite Hz; ring);
assert (Hpl : crossP SS U1 U2 og A B K * crossP SS U1 U2 og A R C =F=
              crossP SS U1 U2 og A B R * crossP SS U1 U2 og A K C)
  by (match goal with H : Definitions.collinear K A R |- _ =>
        apply (col_cross SS U1 U2 og) in H; revert H end;
      unfold orientation_coordinates.crossP, crossF; intro; nsatz);
apply (posF_cancel _ (crossP SS U1 U2 og A B R * crossP SS U1 U2 og A R C)); [|exact HQ];
setoid_replace (crossP SS U1 U2 og A B K * crossP SS U1 U2 og A K C *
                (crossP SS U1 U2 og A B R * crossP SS U1 U2 og A R C))
  with ((crossP SS U1 U2 og A B K * crossP SS U1 U2 og A R C) *
        (crossP SS U1 U2 og A B K * crossP SS U1 U2 og A R C)) by nsatz;
apply posF_square, neqO_mul_neqO; assumption.
Qed.

Lemma sor_of_opposite_side :
  forall (A P M X Y : Point),
  between A P M -> collinear P X Y -> not_collinear X Y A -> sameOrientation X Y M Y X A.
Proof.
prep.
unfold gc_sameOrientation in *; apply eqo_perm_123_231, eqo_perm_231, (os_eqo SS U1 U2 og);
match goal with Hb : Definitions.between A P M |- _ => destruct Hb as [Hb [HAP HPM]] end;
assert (HAPM : Definitions.collinear A P M) by (apply bet_col; assumption);
split; [intro; match goal with Hn : ~ Definitions.collinear X Y A |- _ => apply Hn end; assert_diffs; ColR|];
split; [intro; match goal with Hn : ~ Definitions.collinear X Y A |- _ => apply Hn; Col end|];
exists P; split; [Col|apply between_symmetry; assumption].
Qed.

Lemma coll_triv :
  forall (A B : Point),
  collinear A A B.
Proof.
prep.
Col.
Qed.

Lemma coll_trans :
  forall (A B C D : Point),
  collinear C A B -> collinear D A B -> not_equal A B -> collinear D A C.
Proof.
prep.
first [ColR | assert (Hc : Definitions.collinear A C D) by (apply (col_transitivity_1 A B); Col); Col].
Qed.

Lemma dir_of_coll :
  forall (P Q R S : Point),
  collinear P R S ->
  collinear Q R S ->
  not_equal P Q ->
  not_equal R S ->
  direction R S =D= direction P Q.
Proof.
prep.
right; repeat split; try neq; ColR.
Qed.

Lemma coll_of_dir :
  forall (A B C : Point),
  direction A B =D= direction A C -> not_equal A B -> not_equal A C -> collinear C A B.
Proof.
prep.
use (overlapping_parallels A B C); Col.
Qed.

Lemma thales_3 :
  forall (A B C D M N : Point),
  direction A B =D= direction C D ->
  collinear D M A ->
  collinear C N B ->
  ratio (length M A) (length M D) =N= ratio (length N B) (length N C) ->
  sameBetweenness A M D B N C ->
  not_equal A B ->
  not_equal A D ->
  not_equal A M ->
  not_equal B C ->
  not_equal B N ->
  not_equal C D ->
  not_equal C N ->
  not_equal D M ->
  not_equal M N ->
  direction M N =D= direction A B.
Proof.
prep.
use (srp_of_bet SS U1 U2 og M A D N B C); use (thales_theorem_3 A B C D M N).
Qed.

Lemma para_of_double_angle :
  forall (A B C D : Point),
  plus (fullAngleLines (direction A B) (direction C D)) (fullAngleLines (direction A B) (direction C D)) =A= deg_0 ->
  not_perpendicular A B C D ->
  not_equal A B ->
  not_equal C D ->
  direction A B =D= direction C D.
Proof.
prep.
match goal with Hd : eqProj (plusM _ _) deg0M |- _ =>
  destruct (fal_double_M _ _ Hd) as [Hx|Hx] end;
[exfalso; apply dirn_dt2_perp in Hx; auto|apply dirn_cr2_par in Hx; auto].
Qed.

Lemma thales_2 :
  forall (O A B C D : Point),
  ratio (length O A) (length A C) =N= ratio (length O B) (length B D) ->
  collinear C O A ->
  collinear D O B ->
  not_collinear A B C ->
  sameBetweenness O A C O B D ->
  not_equal A O ->
  not_equal B D ->
  not_equal B O ->
  not_equal C D ->
  not_equal C O ->
  not_equal D O ->
  direction A B =D= direction C D.
Proof.
prep.
use (srp_of_bet SS U1 U2 og A O C B O D); use (thales_theorem_2 O A B C D).
Qed.

Lemma ang_right_90 :
  forall (X1 X2 Y1 Y2 : Point),
  plus (fullAngleLines (direction X1 X2) (direction Y1 Y2)) deg_90 =A= deg_90 ->
  direction Y1 Y2 =D= direction X1 X2.
Proof.
prep.
p90norm; match goal with H : eqProj (falM ?X (rotM ?Y)) deg90M |- _ =>
  apply fal_right_M in H; rewrite <- (rot_rot_M Y), H, rot_rot_M; reflexivity end.
Qed.

Lemma para_of_bisect_diags :
  forall (A H C J D : Point),
  midpoint A H C -> midpoint A J D -> not_equal H J -> not_equal C D -> parallel H J D C.
Proof.
prep.
apply par_right_comm, (l12_17 H J C D A); assumption.
Qed.

Lemma coll_of_bet :
  forall (X Y Z : Point),
  between X Y Z -> collinear X Y Z.
Proof.
prep.
match goal with H : Definitions.between _ _ _ |- _ => destruct H end; apply bet_col; assumption.
Qed.

Lemma perp_touch_chord :
  forall (A B C J K L M F : Point),
  not_collinear A B C ->
  foot M J B C ->
  foot L J C A ->
  foot K J A B ->
  congruent J M J K ->
  congruent J M J L ->
  collinear F L M ->
  collinear F B J ->
  not_equal L M ->
  not_equal B J ->
  perpendicular A F B J.
Proof.
prep.
assert (key0 : forall kx ky lx ly mx my r2,
  kx*kx+ky*ky =F= r2 -> lx*lx+ly*ly =F= r2 -> mx*mx+my*my =F= r2 ->
  ((mx-kx)*(mx-kx)+(my-ky)*(my-ky)) * (kx*ly-ky*lx) * (lx*my-ly*mx) =F=
  r2 * ((lx-kx)*(mx-kx)+(ly-ky)*(my-ky)) * ((mx-kx)*(mx-lx)+(my-ky)*(my-ly)))
  by (intros; nsatz);
assert (alg : forall ax ay bx by' cx cy kx ky lx ly mx my r2,
  kx*kx+ky*ky =F= r2 -> lx*lx+ly*ly =F= r2 -> mx*mx+my*my =F= r2 ->
  ax*kx+ay*ky =F= r2 -> ax*lx+ay*ly =F= r2 -> bx*kx+by'*ky =F= r2 -> bx*mx+by'*my =F= r2 ->
  cx*lx+cy*ly =F= r2 -> cx*mx+cy*my =F= r2 ->
  ~ kx*ly-ky*lx =F= 0 -> ~ kx*my-ky*mx =F= 0 -> ~ lx*my-ly*mx =F= 0 ->
  r2 * (bx*bx+by'*by') =F= (ax*bx+ay*by')*(bx*cx+by'*cy))
  by (intros ax ay bx by' cx cy kx ky lx ly mx my r2 h1 h2 h3 h4 h5 h6 h7 h8 h9 n1 n2 n3;
      assert (K0 := key0 kx ky lx ly mx my r2 h1 h2 h3);
      assert (B1 : (kx*my-ky*mx) * bx =F= r2 * (my - ky)) by nsatz;
      assert (B2 : (kx*my-ky*mx) * by' =F= r2 * (kx - mx)) by nsatz;
      assert (A1 : (kx*ly-ky*lx) * ax =F= r2 * (ly - ky)) by nsatz;
      assert (A2 : (kx*ly-ky*lx) * ay =F= r2 * (kx - lx)) by nsatz;
      assert (C1 : (lx*my-ly*mx) * cx =F= r2 * (my - ly)) by nsatz;
      assert (C2 : (lx*my-ly*mx) * cy =F= r2 * (lx - mx)) by nsatz;
      apply subF__eq0, (cancelF ((kx*ly-ky*lx) * (kx*my-ky*mx) * (kx*my-ky*mx) * (lx*my-ly*mx)));
      [apply neqO_mul_neqO; [apply neqO_mul_neqO; [apply neqO_mul_neqO|]|]; assumption
      |clear - K0 B1 B2 A1 A2 C1 C2; nsatz]);
assert (ndv : forall ux uy vx vy wx wy px py qx qy r2, ~ r2 =F= 0 ->
  px*px+py*py =F= r2 -> qx*qx+qy*qy =F= r2 ->
  ux*px+uy*py =F= r2 -> vx*px+vy*py =F= r2 -> vx*qx+vy*qy =F= r2 -> wx*qx+wy*qy =F= r2 ->
  px*qy-py*qx =F= 0 -> (ux-vx)*(wy-vy)-(uy-vy)*(wx-vx) =F= 0)
  by (intros ux uy vx vy wx wy px py qx qy r2 Hr h1 h2 h3 h4 h5 h6 hc;
      assert (E1 : r2 * (qx - px) =F= 0) by nsatz;
      assert (E2 : r2 * (qy - py) =F= 0) by nsatz;
      apply (cancelF _ _ Hr) in E1; apply (cancelF _ _ Hr) in E2;
      apply (cancelF _ _ Hr); nsatz);
assert (FP : forall X U V, footT X J U V ->
   (cx U - cx J) * (cx X - cx J) + (cy U - cy J) * (cy X - cy J) =F= d2 SS U1 U2 og J X /\
   (cx V - cx J) * (cx X - cx J) + (cy V - cy J) * (cy X - cy J) =F= d2 SS U1 U2 og J X)
  by (intros X U V [HUV [HcX HpX]];
      assert (DX : dotF (cx J - cx X) (cy J - cy X) (cx V - cx U) (cy V - cy U) =F= 0)
        by (destruct HpX as [HpX|HpX];
            [subst X; unfold dotF; ring|apply (perpendicular_dotF SS U1 U2 og); exact HpX]);
      apply (collinear_fcross SS U1 U2 og) in HcX;
      unfold full_angles_coordinates.fcross, full_angles_coordinates.vx, full_angles_coordinates.vy in HcX;
      assert (Hn := d2_neq SS U1 U2 og U V HUV);
      split; apply subF__eq0, (cancelF _ _ Hn); clear - DX HcX; revert DX HcX;
      unfold d2, dotF, crossF, sqnF; intros; nsatz);
assert (HK : d2 SS U1 U2 og J M =F= d2 SS U1 U2 og J K) by (apply (cong_d2 SS U1 U2 og); assumption);
assert (HL : d2 SS U1 U2 og J M =F= d2 SS U1 U2 og J L) by (apply (cong_d2 SS U1 U2 og); assumption);
assert (HJM : J <> M)
  by (intro HJM'; subst M;
      assert (HJK : J = K)
        by (apply (d2_eq0 SS U1 U2 og); rewrite <- HK; unfold d2, sqnF; ring);
      subst K;
      match goal with HfM : footT J J B C, HfK : footT J J A B, Hn : B <> J |- _ =>
        destruct HfM as [_ [HcM _]]; destruct HfK as [_ [HcK _]]; apply Hn end;
      symmetry; apply (l6_21 A B C B J B); [assumption|neq|Col|Col|Col|Col]);
assert (Hr := d2_neq SS U1 U2 og J M HJM);
destruct (FP K A B ltac:(assumption)) as [PA1 PB1];
destruct (FP M B C ltac:(assumption)) as [PB2 PC1];
destruct (FP L C A ltac:(assumption)) as [PC2 PA2];
rewrite <- HK in PA1, PB1; rewrite <- HL in PC2, PA2;
assert (h1 : ((cx K - cx J) * (cx K - cx J) + (cy K - cy J) * (cy K - cy J)) =F= d2 SS U1 U2 og J M) by (rewrite HK; unfold d2, sqnF; reflexivity);
assert (h2 : ((cx L - cx J) * (cx L - cx J) + (cy L - cy J) * (cy L - cy J)) =F= d2 SS U1 U2 og J M) by (rewrite HL; unfold d2, sqnF; reflexivity);
assert (h3 : ((cx M - cx J) * (cx M - cx J) + (cy M - cy J) * (cy M - cy J)) =F= d2 SS U1 U2 og J M) by (unfold d2, sqnF; reflexivity);
match goal with HnABC : ~ Definitions.collinear A B C |- _ =>
assert (n1 : ~ ((cx K - cx J) * (cy L - cy J) - (cy K - cy J) * (cx L - cx J)) =F= 0)
  by (intro Hc; assert (Z := ndv (cx B - cx J) (cy B - cy J) (cx A - cx J) (cy A - cy J) (cx C - cx J) (cy C - cy J) (cx K - cx J) (cy K - cy J) (cx L - cx J) (cy L - cy J) (d2 SS U1 U2 og J M) Hr h1 h2 PB1 PA1 PA2 PC2 Hc);
      apply HnABC, (collinear_fcross SS U1 U2 og);
      unfold full_angles_coordinates.fcross, full_angles_coordinates.vx, full_angles_coordinates.vy, crossF;
      revert Z; intro; nsatz);
assert (n2 : ~ ((cx K - cx J) * (cy M - cy J) - (cy K - cy J) * (cx M - cx J)) =F= 0)
  by (intro Hc; assert (Z := ndv (cx A - cx J) (cy A - cy J) (cx B - cx J) (cy B - cy J) (cx C - cx J) (cy C - cy J) (cx K - cx J) (cy K - cy J) (cx M - cx J) (cy M - cy J) (d2 SS U1 U2 og J M) Hr h1 h3 PA1 PB1 PB2 PC1 Hc);
      assert (Hcol : Definitions.collinear B A C)
        by (apply (collinear_fcross SS U1 U2 og);
            unfold full_angles_coordinates.fcross, full_angles_coordinates.vx, full_angles_coordinates.vy, crossF;
            revert Z; intro; nsatz);
      apply HnABC; Col);
assert (n3 : ~ ((cx L - cx J) * (cy M - cy J) - (cy L - cy J) * (cx M - cx J)) =F= 0)
  by (intro Hc; assert (Z := ndv (cx A - cx J) (cy A - cy J) (cx C - cx J) (cy C - cy J) (cx B - cx J) (cy B - cy J) (cx L - cx J) (cy L - cy J) (cx M - cx J) (cy M - cy J) (d2 SS U1 U2 og J M) Hr h2 h3 PA2 PC2 PC1 PB2 Hc);
      assert (Hcol : Definitions.collinear C A B)
        by (apply (collinear_fcross SS U1 U2 og);
            unfold full_angles_coordinates.fcross, full_angles_coordinates.vx, full_angles_coordinates.vy, crossF;
            revert Z; intro; nsatz);
      apply HnABC; Col) end;
assert (KEY := alg (cx A - cx J) (cy A - cy J) (cx B - cx J) (cy B - cy J) (cx C - cx J) (cy C - cy J) (cx K - cx J) (cy K - cy J) (cx L - cx J) (cy L - cy J) (cx M - cx J) (cy M - cy J) (d2 SS U1 U2 og J M) h1 h2 h3 PA1 PA2 PB1 PB2 PC2 PC1 n1 n2 n3);
destruct (sr_pt_val SS U1 U2 og J F J B ltac:(neq) (col_crossF SS U1 U2 og J F B ltac:(Col))) as [s [Sx [Sy _]]];
destruct (sr_pt_val SS U1 U2 og L F L M ltac:(assumption) (col_crossF SS U1 U2 og L F M ltac:(Col))) as [t [Tx [Ty _]]];
assert (FC : s * ((cx B - cx J) * (cx C - cx J) + (cy B - cy J) * (cy C - cy J)) =F= d2 SS U1 U2 og J M)
  by (clear - Sx Sy Tx Ty PC1 PC2; revert Sx Sy Tx Ty PC1 PC2; generalize (d2 SS U1 U2 og J M); intros; nsatz);
assert (Hbc : ~ ((cx B - cx J) * (cx C - cx J) + (cy B - cy J) * (cy C - cy J)) =F= 0) by (intro Hz; apply Hr; rewrite <- FC, Hz; ring);
assert (HAF : A <> F)
  by (intro HAF'; subst F;
      assert (Hs1 : s - 1 =F= 0)
        by (apply (cancelF _ _ Hr); clear - Sx Sy PA1 PB1; revert Sx Sy PA1 PB1; generalize (d2 SS U1 U2 og J M); intros; nsatz);
      assert (HAB' : A = B)
        by (apply (d2_eq0 SS U1 U2 og); clear - Sx Sy Hs1; revert Sx Sy Hs1; unfold d2, sqnF; intros; nsatz);
      match goal with Hn : A <> B |- _ => apply Hn, HAB' end);
apply (perpendicular_fdot SS U1 U2 og); split; [exact HAF|split; [neq|]];
unfold full_angles_coordinates.fdot, full_angles_coordinates.vx, full_angles_coordinates.vy, dotF;
apply (cancelF _ _ Hbc); clear - Sx Sy KEY FC; revert Sx Sy KEY FC; generalize (d2 SS U1 U2 og J M); intros; nsatz.
Qed.

Lemma coll_of_foot :
  forall (X Y U Z : Point),
  foot X Y U Z -> not_equal U Z -> collinear X U Z.
Proof.
prep.
unfold footT in *; tauto.
Qed.

Lemma orthocenter_perp_2 :
  forall (A B C H : Point),
  perpendicular A H B C ->
  perpendicular B H C A ->
  not_collinear A B C ->
  not_equal C H ->
  perpendicular C H A B.
Proof.
prep.
apply (orthocenter_theorem C A B H); first [Perp | neq].
Qed.

Lemma simd_of_aa :
  forall (B A C Q P R : Point),
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q P) (direction Q R) ->
  fullAngleLines (direction C A) (direction C B) =A= fullAngleLines (direction R P) (direction R Q) ->
  not_collinear A B C ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  similarTrianglesDirectly A B C P Q R.
Proof.
prep.
use (eqangle2_eqo SS U1 U2 og A B C P Q R); use (aa_similarity_of_triangles_direct B A C Q P R).
Qed.

Lemma simr_of_aa :
  forall (B A C Q R P : Point),
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q R) (direction Q P) ->
  fullAngleLines (direction C A) (direction C B) =A= fullAngleLines (direction R Q) (direction R P) ->
  not_collinear A B C ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  similarTrianglesOppositely A B C P Q R.
Proof.
prep.
use (eqangle2_eqo_rev SS U1 U2 og A B C P Q R); use (aa_similarity_of_triangles_reverse B A C Q R P).
Qed.

Lemma simd_prop_2 :
  forall (A B C P Q R : Point),
  similarTrianglesDirectly A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  fullAngleLines (direction A B) (direction A C) =A= fullAngleLines (direction P Q) (direction P R).
Proof.
prep.
use (similar_triangles_direct_properties A B C P Q R).
Qed.

Lemma simd_prop_4 :
  forall (A B C P Q R : Point),
  similarTrianglesDirectly A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  ratio (length B A) (length B C) =N= ratio (length Q P) (length Q R).
Proof.
prep.
use (similar_triangles_direct_properties A B C P Q R).
Qed.

Lemma simr_prop_1 :
  forall (A B C P Q R : Point),
  similarTrianglesOppositely A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q R) (direction Q P).
Proof.
prep.
use (similar_triangles_reverse_properties A B C P Q R).
Qed.

Lemma simr_prop_2 :
  forall (A B C P Q R : Point),
  similarTrianglesOppositely A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  fullAngleLines (direction A B) (direction A C) =A= fullAngleLines (direction P R) (direction P Q).
Proof.
prep.
use (similar_triangles_reverse_properties A B C P Q R).
Qed.

Lemma simr_prop_4 :
  forall (A B C P Q R : Point),
  similarTrianglesOppositely A B C P Q R ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  ratio (length B A) (length B C) =N= ratio (length Q P) (length Q R).
Proof.
prep.
use (similar_triangles_reverse_properties A B C P Q R).
Qed.

Lemma simd_of_sas :
  forall (B A C Q P R : Point),
  ratio (length B A) (length B C) =N= ratio (length Q P) (length Q R) ->
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q P) (direction Q R) ->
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
use (sas_similarity_of_triangles_direct B A C Q P R).
Qed.

Lemma simr_of_sas :
  forall (B A C Q P R : Point),
  ratio (length B A) (length B C) =N= ratio (length Q P) (length Q R) ->
  fullAngleLines (direction B A) (direction B C) =A= fullAngleLines (direction Q R) (direction Q P) ->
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
use (sas_similarity_of_triangles_reverse B A C Q P R).
Qed.

Lemma cgt_perm_1 :
  forall (X Y Z U V W : Point),
  congruentTriangles X Y Z U V W -> congruentTriangles Z X Y W U V.
Proof.
prep.
unfold gc_congruentTriangles in *; saturate; repeat split; Cong.
Qed.

Lemma simr_of_common_vertex :
  forall (S A B P : Point),
  ratio (length S P) (length S A) =N= ratio (length S B) (length S P) ->
  collinear S A B ->
  not_between A S B ->
  not_collinear S A P ->
  not_equal S B ->
  similarTrianglesOppositely S P A S B P.
Proof.
prep.
assert (HBP : B <> P)
  by (intro; subst; match goal with Hn : ~ Definitions.collinear S A _ |- _ => apply Hn; Col end);
assert (Hout : Definitions.onRay S A B)
  by (apply l6_4_2; split; [Col|intro Hb;
      match goal with Hn : ~ Definitions.between A S B |- _ => apply Hn; split; [exact Hb|split; neq] end]);
destruct (out_coords SS U1 U2 og S A B Hout) as [Hcr Hdot];
assert (Hpar : Definitions.parallel S A S B)
  by (apply (parallel_fcross SS U1 U2 og); split; [neq|split; [neq|exact Hcr]]);
assert (Hang : equalLineAngles S P S A S P S B)
  by (apply equalLineAngles_antisym, equalLineAngles_parallel; [exact Hpar|neq]);
assert (Hor : gc_sameOrientation P S A B P S)
  by (unfold gc_sameOrientation; apply (eqo_crossP SS U1 U2 og);
      apply (posF_cancel _ (d2 SS U1 U2 og S A)); [|d2pos];
      setoid_replace (crossP SS U1 U2 og P S A * crossP SS U1 U2 og B P S * d2 SS U1 U2 og S A)
        with (dotF (cx A - cx S) (cy A - cy S) (cx B - cx S) (cy B - cy S) *
              (crossP SS U1 U2 og S A P * crossP SS U1 U2 og S A P))
        by (unfold full_angles_theorems.d2, sqnF in *; coords; nsatz);
      apply posF_mul; [exact Hdot|apply posF_square, (ncol_cross SS U1 U2 og); assumption]);
use (sas_similarity_of_triangles_reverse S P A S B P); apply full_angles_ratios_properties.sym_simtrir_0; assumption.
Qed.

Lemma dir_perm :
  forall (A B : Point),
  direction A B =D= direction B A.
Proof.
prep.
apply dirn_sym_M.
Qed.

Lemma coll_perm_1 :
  forall (A B C : Point),
  collinear A B C -> collinear A C B.
Proof.
prep.
Col.
Qed.

Lemma coll_perm_2 :
  forall (A B C : Point),
  collinear A B C -> collinear B A C.
Proof.
prep.
Col.
Qed.

Lemma len_perm :
  forall (A B : Point),
  length A B =N= length B A.
Proof.
prep.
Cong.
Qed.

Lemma mid_perm :
  forall (M A B : Point),
  midpoint M A B -> midpoint M B A.
Proof.
prep.
apply l7_2; assumption.
Qed.

Lemma cyc_perm_1 :
  forall (X A B C : Point),
  concyclic X A B C -> concyclic X B A C.
Proof.
prep.
cyc.
Qed.

Lemma cyc_perm_2 :
  forall (X A B C : Point),
  concyclic X A B C -> concyclic X A C B.
Proof.
prep.
cyc.
Qed.

Lemma circ_perm_1 :
  forall (O A B C : Point),
  circumcenter O A B C -> circumcenter O B A C.
Proof.
prep.
circ.
Qed.

Lemma circ_perm_2 :
  forall (O A B C : Point),
  circumcenter O A B C -> circumcenter O A C B.
Proof.
prep.
circ.
Qed.

Lemma simd_perm_2 :
  forall (A B C D E F : Point),
  similarTrianglesDirectly A B C D E F -> similarTrianglesDirectly B C A E F D.
Proof.
prep.
apply full_angles_ratios_properties.sym_simtri_1; assumption.
Qed.

Lemma diff_perm :
  forall (A B : Point),
  not_equal A B -> not_equal B A.
Proof.
prep.
neq.
Qed.

Lemma ncoll_perm_1 :
  forall (A B C : Point),
  not_collinear A B C -> not_collinear B A C.
Proof.
prep.
intro; match goal with Hn : ~ Definitions.collinear _ _ _ |- _ => apply Hn; Col end.
Qed.

Lemma ncoll_perm_2 :
  forall (A B C : Point),
  not_collinear A B C -> not_collinear A C B.
Proof.
prep.
intro; match goal with Hn : ~ Definitions.collinear _ _ _ |- _ => apply Hn; Col end.
Qed.

Lemma ncoll4_perm_1 :
  forall (A B C D : Point),
  not_collinear4 A B C D -> not_collinear4 B A C D.
Proof.
prep.
apply nac_sym0; assumption.
Qed.

Lemma ncoll4_perm_2 :
  forall (A B C D : Point),
  not_collinear4 A B C D -> not_collinear4 B C D A.
Proof.
prep.
apply nac_sym1; assumption.
Qed.

Lemma npara_perm_1 :
  forall (A B C D : Point),
  not_parallel A B C D -> not_parallel B A C D.
Proof.
prep.
intro; match goal with Hn : ~ Definitions.parallel _ _ _ _ |- _ => apply Hn; Par end.
Qed.

Lemma npara_perm_2 :
  forall (A B C D : Point),
  not_parallel A B C D -> not_parallel C D A B.
Proof.
prep.
intro; match goal with Hn : ~ Definitions.parallel _ _ _ _ |- _ => apply Hn; Par end.
Qed.

Lemma nperp_perm :
  forall (A B C D : Point),
  not_perpendicular A B C D -> not_perpendicular C D A B.
Proof.
prep.
intro; match goal with Hn : ~ Definitions.perpendicular _ _ _ _ |- _ => apply Hn; Perp end.
Qed.

Lemma sor_perm_1 :
  forall (A B C D E F : Point),
  sameOrientation A B C D E F -> sameOrientation B C A D E F.
Proof.
prep.
apply eqo_perm_231; assumption.
Qed.

Lemma sor_perm_3 :
  forall (A B C D E F : Point),
  sameOrientation A B C D E F -> sameOrientation D E F A B C.
Proof.
prep.
apply eqo_sym; assumption.
Qed.

Lemma sor_perm_4 :
  forall (A B C D E F : Point),
  sameOrientation A B C D E F -> sameOrientation A C B D F E.
Proof.
prep.
apply eqo_perm_132; assumption.
Qed.

Lemma sbet_perm_1 :
  forall (A B C D E F : Point),
  sameBetweenness A B C D E F -> sameBetweenness C B A D E F.
Proof.
prep.
split; intro; first [apply betS_sym; tauto | match goal with Hi : _ <-> _ |- _ => apply Hi; apply betS_sym; assumption end].
Qed.

Lemma sbet_perm_2 :
  forall (A B C D E F : Point),
  sameBetweenness A B C D E F -> sameBetweenness A B C F E D.
Proof.
prep.
split; intro; first [apply betS_sym; tauto | match goal with Hi : _ <-> _ |- _ => apply Hi; apply betS_sym; assumption end].
Qed.

Lemma ang_plus90_comm :
  forall (A B C D : Point),
  plus deg_90 (fullAngleLines (direction A B) (direction C D)) =A= plus (fullAngleLines (direction A B) (direction C D)) deg_90.
Proof.
prep.
alg_proj; ring.
Qed.

Lemma vplus_comm :
  forall (X Y : Vec),
  vplus X Y =V= vplus Y X.
Proof.
prep.
split; unfold vplusM; cbn [fst snd]; ring.
Qed.

Lemma nos_perm_2 :
  forall (X Y Z U : Point),
  not_opposite_sides X Y Z U -> not_opposite_sides Y X U Z.
Proof.
prep.
intro; match goal with Hn : ~ gc_oppositeSides _ _ _ _ |- _ => apply Hn end;
apply invert_two_sides, l9_2; assumption.
Qed.

Lemma cgt_perm_2 :
  forall (X Y Z U V W : Point),
  congruentTriangles X Y Z U V W -> congruentTriangles U V W X Y Z.
Proof.
prep.
apply cong_3_sym; assumption.
Qed.

Lemma foot_perm :
  forall (X Y U Z : Point),
  foot X Y U Z -> foot X Y Z U.
Proof.
prep.
unfold footT in *; match goal with H : _ /\ _ |- _ => destruct H as [H1 [H2 H3]] end;
split; [auto|split; [Col|destruct H3; [left; assumption|right; Perp]]].
Qed.

Lemma diff_of_circ_1 :
  forall (O A B C : Point),
  circumcenter O A B C -> not_collinear A B C -> not_equal O A.
Proof.
prep.
intro Heq; subst;
match goal with H : circumcenter.circumcenter _ _ _ _ |- _ => destruct H as [HC1 [HC2 HC3]] end;
treat_equalities; match goal with Hn : ~ Definitions.collinear _ _ _ |- _ => apply Hn; Col end.
Qed.

Lemma diff_of_circ_2 :
  forall (O A B C : Point),
  circumcenter O A B C -> not_collinear A B C -> not_equal O B.
Proof.
prep.
intro Heq; subst;
match goal with H : circumcenter.circumcenter _ _ _ _ |- _ => destruct H as [HC1 [HC2 HC3]] end;
treat_equalities; match goal with Hn : ~ Definitions.collinear _ _ _ |- _ => apply Hn; Col end.
Qed.

Lemma diff_of_circ_3 :
  forall (O A B C : Point),
  circumcenter O A B C -> not_collinear A B C -> not_equal O C.
Proof.
prep.
intro Heq; subst;
match goal with H : circumcenter.circumcenter _ _ _ _ |- _ => destruct H as [HC1 [HC2 HC3]] end;
treat_equalities; match goal with Hn : ~ Definitions.collinear _ _ _ |- _ => apply Hn; Col end.
Qed.

Lemma diff_of_ncoll_1 :
  forall (A B C : Point),
  not_collinear A B C -> not_equal A B.
Proof.
prep.
neq.
Qed.

Lemma diff_of_ncoll_2 :
  forall (A B C : Point),
  not_collinear A B C -> not_equal A C.
Proof.
prep.
neq.
Qed.

Lemma diff_of_ncoll_3 :
  forall (A B C : Point),
  not_collinear A B C -> not_equal B C.
Proof.
prep.
neq.
Qed.

Lemma ncoll_of_perp :
  forall (A B C : Point),
  perpendicular A B B C -> not_equal A B -> not_equal B C -> not_collinear A B C.
Proof.
prep.
match goal with H : Definitions.perpendicular ?A ?B ?B ?C |- _ =>
  assert (Hn : ~ Definitions.collinear B A C) by (apply perp_not_col; Perp) end;
intro; apply Hn; Col.
Qed.

Lemma ncoll4_of_acd :
  forall (A B C D : Point),
  not_collinear A C D -> not_collinear4 A B C D.
Proof.
prep.
unfold notAllCollinear4, notAllCollinear; cbn; tauto.
Qed.

Lemma npara_of_ncoll :
  forall (A B C : Point),
  not_collinear A B C -> not_parallel A B A C.
Proof.
prep.
intro Hp; match goal with Hn : ~ Definitions.collinear _ _ _ |- _ => apply Hn end;
first [apply par_id; assumption | apply par_id_1; assumption | apply par_id_2; assumption | (assert (Hc : Definitions.collinear A B C) by (apply par_id; assumption); Col)].
Qed.

Lemma ncoll_of_sor_1 :
  forall (A B C X Y Z : Point),
  sameOrientation A B C X Y Z -> not_collinear A B C.
Proof.
prep.
eapply sameclock_ncoll_0; eassumption.
Qed.

Lemma ncoll_of_circle :
  forall (O A B C : Point),
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  length O A =N= length O B ->
  length O B =N= length O C ->
  not_collinear A B C.
Proof.
prep.
use (full_angles_ratios_properties.ncoll_of_circle O A B C).
Qed.

Lemma ncoll_of_eqangle_1 :
  forall (P A B Q : Point),
  fullAngleLines (direction P A) (direction P B) =A= fullAngleLines (direction Q A) (direction Q B) ->
  not_collinear4 P Q A B ->
  not_equal A B ->
  not_equal A P ->
  not_equal B P ->
  not_equal A Q ->
  not_equal B Q ->
  not_collinear A B P.
Proof.
prep.
use (full_angles_ratios_properties.ncoll_of_eqangle P A B Q).
Qed.

Lemma diff_of_bet_1 :
  forall (X Y Z : Point),
  between X Y Z -> not_equal X Y.
Proof.
prep.
match goal with H : Definitions.between _ _ _ |- _ => destruct H as [? [? ?]] end; assumption.
Qed.

Lemma diff_of_bet_2 :
  forall (X Y Z : Point),
  between X Y Z -> not_equal X Z.
Proof.
prep.
eapply betS_neq13; eassumption.
Qed.

Lemma ncoll_of_coll :
  forall (A B C D : Point),
  not_collinear A B C -> collinear A B D -> not_equal A D -> not_collinear A D C.
Proof.
prep.
intro; match goal with Hn : ~ Definitions.collinear A B C |- _ => apply Hn end; ColR.
Qed.

Lemma diff_of_reflections :
  forall (A S T F G B C J : Point),
  midpoint F A S ->
  midpoint G A T ->
  collinear F B J ->
  collinear G C J ->
  perpendicular A F B J ->
  perpendicular A G C J ->
  not_collinear B C J ->
  not_equal S T.
Proof.
prep.
intro HST; subst T;
assert (HFG : F = G) by (apply (l7_17 A S); assumption); subst G;
assert (Hp : Definitions.parallel B J C J) by (apply (l12_9_2D B J C J A F); Perp);
match goal with Hn : ~ Definitions.collinear B C J |- _ => apply Hn end;
assert (Hc : Definitions.collinear J B C) by (apply par_id; Par); Col.
Qed.

Lemma diff_off_line :
  forall (X A B C : Point),
  collinear X B C -> not_collinear A B C -> not_equal X A.
Proof.
prep.
intro Heq; subst; match goal with Hn : ~ Definitions.collinear _ _ _ |- _ => apply Hn; Col end.
Qed.

Lemma diff_of_tangent :
  forall (O C S X : Point),
  perpendicular O C C S -> congruent O X O C -> not_equal X C -> not_equal S X.
Proof.
prep.
intro Heq; subst S;
assert (Hp := right_pyth O C X ltac:(Perp));
match goal with H : gc_congruent O X O C |- _ => apply (cong_d2 SS U1 U2 og) in H end;
apply (d2_neq SS U1 U2 og C X); [neq|nsatz].
Qed.

Lemma diff_of_chords :
  forall (O A B C P K L : Point),
  circumcenter O A B C ->
  sameOrientation A B P A B C ->
  sameOrientation B C P A B C ->
  sameOrientation C A P A B C ->
  collinear K A P ->
  congruent O K O A ->
  not_equal K A ->
  collinear L B P ->
  congruent O L O A ->
  not_equal L B ->
  not_equal K L.
Proof.
prep.
intro HKL; subst L;
assert (HnABP : ~ Definitions.collinear A B P) by (eapply sameclock_ncoll_0; eassumption);
assert (HnABC : ~ Definitions.collinear A B C) by (eapply sameclock_ncoll_1; eassumption);
destruct (ncoll_diff A B C HnABC) as [HAB [HAC HBC]];
assert (HKP : K = P)
  by (apply (l6_21 A P B P K P); [intro; apply HnABP; Col|intro; subst; apply HnABP; Col|Col|Col|Col|Col]);
subst K;
match goal with Hc : circumcenter.circumcenter O A B C |- _ =>
  apply (circumcenter_d2 SS U1 U2 og) in Hc; destruct Hc as [HO1 HO2] end;
assert (HOP : d2 SS U1 U2 og O P =F= d2 SS U1 U2 og O A) by (apply (cong_d2 SS U1 U2 og); assumption);
match goal with
  E1 : gc_sameOrientation A B P A B C, E2 : gc_sameOrientation B C P A B C,
  E3 : gc_sameOrientation C A P A B C |- _ =>
  assert (Pg := eqo_pos SS U1 U2 og A B P A B C E1);
  assert (Pa := eqo_pos SS U1 U2 og B C P A B C E2);
  assert (Pb := eqo_pos SS U1 U2 og C A P A B C E3) end;
let S := constr:(crossF (cx A - cx B) (cy A - cy B) (cx C - cx B) (cy C - cy B)) in
let g := constr:(crossF (cx A - cx B) (cy A - cy B) (cx P - cx B) (cy P - cy B)) in
let a := constr:(crossF (cx B - cx C) (cy B - cy C) (cx P - cx C) (cy P - cy C)) in
let b := constr:(crossF (cx C - cx A) (cy C - cy A) (cx P - cx A) (cy P - cy A)) in
assert (E0 : S * S * (d2 SS U1 U2 og O P - d2 SS U1 U2 og O A) +
             (a * b * d2 SS U1 U2 og A B + b * g * d2 SS U1 U2 og B C + g * a * d2 SS U1 U2 og C A) =F=
             S * b * (d2 SS U1 U2 og O B - d2 SS U1 U2 og O A) + S * g * (d2 SS U1 U2 og O C - d2 SS U1 U2 og O A))
  by (unfold d2, sqnF, crossF; ring);
assert (Y0 : (a * S) * (b * S) * d2 SS U1 U2 og A B + (b * S) * (g * S) * d2 SS U1 U2 og B C +
             (g * S) * (a * S) * d2 SS U1 U2 og C A =F= 0)
  by (clear - E0 HO1 HO2 HOP; revert E0 HO1 HO2 HOP; generalize (d2 SS U1 U2 og O A), (d2 SS U1 U2 og O B),
        (d2 SS U1 U2 og O C), (d2 SS U1 U2 og O P), (d2 SS U1 U2 og A B), (d2 SS U1 U2 og B C), (d2 SS U1 U2 og C A),
        S, a, b, g; intros; nsatz);
match type of Y0 with ?y =F= 0 =>
  assert (HY : PosF y)
    by (apply posF_add; [apply posF_add|];
        (apply posF_mul; [apply posF_mul; assumption|apply (d2_pos SS U1 U2 og); neq])) end;
exact (posF_neq0 _ HY Y0).
Qed.

Lemma diff_of_on_circle :
  forall (O A X : Point),
  congruent O X O A -> not_equal O A -> not_equal O X.
Proof.
prep.
intro Heq; subst; treat_equalities; auto.
Qed.

Lemma diff_of_feet :
  forall (A B C D P Q : Point),
  foot P D B C -> foot Q D C A -> not_collinear A B C -> not_equal D C -> not_equal P Q.
Proof.
prep.
unfold footT in *; intro HPQ; subst Q;
repeat match goal with H : _ /\ _ |- _ => destruct H end;
assert (HPC : P = C) by (apply (l6_21 B C A C); Col);
subst P;
match goal with Hn : ~ Definitions.collinear A B C |- _ =>
  apply Hn end;
repeat match goal with H : _ \/ _ |- _ => destruct H end;
try (subst; contradiction);
assert (Hp : Definitions.parallel C B C A) by (apply l12_9_2D with C D; Perp);
apply par_id in Hp; Col.
Qed.

Lemma nperp_of_bisector :
  forall (A B C O R : Point),
  midpoint O B C ->
  not_perpendicular A O B C ->
  fullAngle A B A R =A= fullAngle A R A C ->
  not_equal A R ->
  not_collinear A B C ->
  not_perpendicular A R B C.
Proof.
prep.
assert (ALG : forall ux uy wx wy rx ry,
  FAeqF ux uy rx ry rx ry wx wy ->
  dotF rx ry (wx - ux) (wy - uy) =F= 0 ->
  sqnF rx ry * sqnF rx ry * crossF ux uy wx wy * dotF (ux + wx) (uy + wy) (wx - ux) (wy - uy) =F= 0)
  by (intros; unfold FAeqF, dotF, crossF, sqnF in *; nsatz);
intro Hp;
assert (HAO : A <> O) by (intro; subst O;
  match goal with Hm : Definitions.midpoint A B C, Hn : ~ Definitions.collinear A B C |- _ =>
    apply Hn; apply midpoint_col in Hm; Col end);
match goal with
 HE : equalLineAngles A B A R A R A C, Hm : Definitions.midpoint O B C,
 Hnp : ~ Definitions.perpendicular A O B C, Hn : ~ Definitions.collinear A B C |- _ =>
 assert (HF := FA_FAeqF SS U1 U2 og A B A R A R A C HE);
 destruct (ADGlib_area_lemmas.midpoint_coords SS U1 U2 og O B C Hm) as [Ox Oy];
 assert (Hnd := nperpendicular_dotF SS U1 U2 og A O B C HAO ltac:(neq) Hnp);
 assert (Hnc := ncol_crossF SS U1 U2 og A B C Hn)
end;
assert (Hd := perpendicular_dotF SS U1 U2 og A R B C Hp);
assert (Hd' : dotF (cx R - cx A) (cy R - cy A) ((cx C - cx A) - (cx B - cx A)) ((cy C - cy A) - (cy B - cy A)) =F= 0)
  by (revert Hd; unfold dotF; intro; nsatz);
assert (Hn2 : ~ dotF ((cx B - cx A) + (cx C - cx A)) ((cy B - cy A) + (cy C - cy A))
                     ((cx C - cx A) - (cx B - cx A)) ((cy C - cy A) - (cy B - cy A)) =F= 0)
  by (intro Hz; apply Hnd; apply (cancelF (1 + 1)); [exact neq20|];
      revert Hz Ox Oy; unfold dotF; intros; nsatz);
apply (neq_mul4 _ _ _ _ (d2_neq SS U1 U2 og A R ltac:(neq)) (d2_neq SS U1 U2 og A R ltac:(neq)) Hnc Hn2);
exact (ALG _ _ _ _ _ _ HF Hd').
Qed.

Lemma nperp_of_antiparallel :
  forall (A B C M N R : Point),
  fullAngle A B A R =A= fullAngle A R A C ->
  collinear M A B ->
  collinear N A C ->
  not_equal M A ->
  not_equal N A ->
  fullAngle M A M N =A= fullAngle C B C A ->
  not_perpendicular A R B C ->
  not_collinear A B C ->
  not_perpendicular A R M N.
Proof.
prep.
assert (ALG : forall a1 a2 r1 r2 c1 c2 m1 m2 b1 b2,
  FAeqF a1 a2 r1 r2 r1 r2 c1 c2 -> FAeqF a1 a2 m1 m2 b1 b2 c1 c2 ->
  dotF r1 r2 m1 m2 =F= 0 ->
  sqnF a1 a2 * sqnF c1 c2 * sqnF r1 r2 * sqnF m1 m2 * dotF r1 r2 b1 b2 =F= 0)
  by (intros; unfold FAeqF, dotF, crossF, sqnF in *; nsatz);
intro Hp;
destruct (perp_distinct A R M N Hp) as [HAR HMN];
apply (dirn_perpendicular SS U1 U2 og A R M N HAR HMN) in Hp;
assert (E1 : eqProj (dirnM (lineM (pt M) (pt A))) (dirnM (lineM (pt A) (pt B))))
  by (rewrite (dirn_parallel SS U1 U2 og M A A B) by neq; right; repeat split; first [neq|Col]);
assert (E2 := dirn_sym_M (pt C) (pt B));
assert (E3 := dirn_sym_M (pt C) (pt A));
match goal with H2 : eqProj (falM (dirnM (lineM (pt M) (pt A))) _) _ |- _ =>
  rewrite E1, E2, E3 in H2 end;
match goal with Hn : ~ Definitions.perpendicular A R B C |- _ => apply Hn end;
rewrite <- (dirn_perpendicular SS U1 U2 og A R B C HAR ltac:(neq));
set (a := dirnM (lineM (pt A) (pt B))) in *;
set (r := dirnM (lineM (pt A) (pt R))) in *;
set (c := dirnM (lineM (pt A) (pt C))) in *;
set (m := dirnM (lineM (pt M) (pt N))) in *;
set (b := dirnM (lineM (pt B) (pt C))) in *;
match goal with
 H1 : eqProj (falM a r) (falM r c), H2 : eqProj (falM a m) (falM b c) |- _ =>
  rewrite eqProj_falM_FA in H1, H2;
  assert (Hpd : dotF (fst (nrm r)) (snd (nrm r)) (fst (nrm m)) (snd (nrm m)) =F= 0)
    by (revert Hp; unfold eqProj; rewrite rotM_nrm'; unfold cr2, dotF; cbn [fst snd]; intro; nsatz);
  assert (K := ALG _ _ _ _ _ _ _ _ _ _ H1 H2 Hpd)
end;
apply (cancelF _ _ (neq_mul4 _ _ _ _ (nrm_sqn a) (nrm_sqn c) (nrm_sqn r) (nrm_sqn m))) in K;
unfold eqProj; rewrite rotM_nrm'; revert K; unfold cr2, dotF; cbn [fst snd]; intro; nsatz.
Qed.

Lemma ncoll_of_feet_circle :
  forall (A B C O M N R : Point),
  midpoint O B C ->
  congruent O M O B ->
  congruent O N O B ->
  between A M B ->
  between A N C ->
  concyclic R A M N ->
  not_collinear R B C.
Proof.
prep.
intro Hcol;
assert (HBC : B <> C)
  by (intro; subst C; match goal with Hm : Definitions.midpoint O B B |- _ => apply l7_3 in Hm end;
      subst O; treat_equalities; congruence);
match goal with Hb : Definitions.between A M B |- _ =>
  destruct (betS_coords SS U1 U2 og A M B Hb) as [t [Ht [Ht' [Mx My]]]] end;
match goal with Hb : Definitions.between A N C |- _ =>
  destruct (betS_coords SS U1 U2 og A N C Hb) as [s [Hs [Hs' [Nx Ny]]]] end;
match goal with Hm : Definitions.midpoint O B C |- _ =>
  destruct (ADGlib_area_lemmas.midpoint_coords SS U1 U2 og O B C Hm) as [Ox Oy] end;
match goal with K1 : gc_congruent O M O B, K2 : gc_congruent O N O B |- _ =>
  apply (cong_d2 SS U1 U2 og) in K1; apply (cong_d2 SS U1 U2 og) in K2;
  rename K1 into HOM; rename K2 into HON end;
match goal with Hc : Definitions.concyclic R A M N |- _ =>
  destruct (full_angles_theorems.concyclic_center SS U1 U2 og R A M N Hc) as [Q [Q1 [Q2 Q3]]] end;
apply (collinear_fcross SS U1 U2 og) in Hcol;
assert (S1 : t * sqnF (cx B - cx A) (cy B - cy A) =F=
             (1 + 1) * dotF (cx B - cx A) (cy B - cy A) (cx Q - cx A) (cy Q - cy A))
  by (apply subF__eq0, (cancelF t); [exact (posF_neq0 _ Ht)|];
      clear - Mx My Q1 Q2; unfold full_angles_theorems.d2, sqnF, dotF in *; nsatz);
assert (S2 : s * sqnF (cx C - cx A) (cy C - cy A) =F=
             (1 + 1) * dotF (cx C - cx A) (cy C - cy A) (cx Q - cx A) (cy Q - cy A))
  by (apply subF__eq0, (cancelF s); [exact (posF_neq0 _ Hs)|];
      clear - Nx Ny Q1 Q3; unfold full_angles_theorems.d2, sqnF, dotF in *; nsatz);
assert (S3 : t * sqnF (cx B - cx A) (cy B - cy A) =F=
             dotF (cx B - cx A) (cy B - cy A) (cx C - cx A) (cy C - cy A))
  by (apply subF__eq0, (cancelF (1 - t)); [exact (posF_neq0 _ Ht')|];
      clear - Mx My HOM Ox Oy; unfold full_angles_theorems.d2, sqnF, dotF in *; nsatz);
assert (S4 : s * sqnF (cx C - cx A) (cy C - cy A) =F=
             dotF (cx B - cx A) (cy B - cy A) (cx C - cx A) (cy C - cy A))
  by (apply subF__eq0, (cancelF (1 - s)); [exact (posF_neq0 _ Hs')|];
      clear - Nx Ny HON Ox Oy; unfold full_angles_theorems.d2, sqnF, dotF in *; nsatz);
assert (S6 : (1 + 1) * dotF (cx Q - cx A) (cy Q - cy A) (cx R - cx B) (cy R - cy B) =F= 0)
  by (apply (cancelF _ _ (d2_neq SS U1 U2 og B C HBC));
      clear - S1 S2 S3 S4 Hcol;
      unfold full_angles_theorems.d2, full_angles_coordinates.fcross, full_angles_coordinates.vx,
        full_angles_coordinates.vy, sqnF, dotF, crossF in *; nsatz);
assert (S7 : sqnF (cx R - cx A) (cy R - cy A) =F=
             dotF (cx B - cx A) (cy B - cy A) (cx C - cx A) (cy C - cy A))
  by (clear - Q1 S6 S1 S3; unfold full_angles_theorems.d2, sqnF, dotF in *; nsatz);
assert (HT : full_angles_theorems.d2 SS U1 U2 og B C *
   ((1 - t) * full_angles_theorems.d2 SS U1 U2 og A B * full_angles_theorems.d2 SS U1 U2 og C R
  + (1 - s) * full_angles_theorems.d2 SS U1 U2 og A C * full_angles_theorems.d2 SS U1 U2 og B R) =F= 0)
  by (clear - S3 S4 S7 Hcol;
      unfold full_angles_theorems.d2, full_angles_coordinates.fcross, full_angles_coordinates.vx,
        full_angles_coordinates.vy, sqnF, dotF, crossF in *; nsatz);
apply (cancelF _ _ (d2_neq SS U1 U2 og B C HBC)) in HT;
destruct (eq_dec_points R C) as [HRC|HRC];
[subst R;
 apply (posF_neq0 ((1 - s) * full_angles_theorems.d2 SS U1 U2 og A C * full_angles_theorems.d2 SS U1 U2 og B C));
 [apply posF_mul; [apply posF_mul; [exact Hs'|apply (d2_pos SS U1 U2 og); neq]|apply (d2_pos SS U1 U2 og); exact HBC]
 |clear - HT; unfold full_angles_theorems.d2, sqnF in *; nsatz]
|assert (HN : NonnegF ((1 - s) * full_angles_theorems.d2 SS U1 U2 og A C * full_angles_theorems.d2 SS U1 U2 og B R))
   by (apply nonnegF_mul; [right; apply posF_mul; [exact Hs'|apply (d2_pos SS U1 U2 og); neq]
                          |unfold full_angles_theorems.d2, sqnF; apply nonnegF_add; apply nonnegF_square]);
 apply (posF_neq0 _ (posF_nonneg_add _ _ (posF_mul _ _ (posF_mul _ _ Ht' (d2_pos SS U1 U2 og A B ltac:(neq)))
                                                        (d2_pos SS U1 U2 og C R ltac:(neq))) HN));
 exact HT].
Qed.

Lemma diff_of_equidistant :
  forall (R M N : Point),
  congruent R M R N -> not_equal M N -> not_equal R M.
Proof.
prep.
intro Heq; subst; treat_equalities; auto.
Qed.

Lemma diff_of_mids :
  forall (M K P Q B : Point),
  midpoint M P Q -> midpoint K P B -> not_equal Q B -> not_equal M K.
Proof.
prep.
destruct (midpoint_neq SS U1 U2 og P Q B M K) as [Hi _]; auto.
Qed.

Lemma ncoll_of_parallels :
  forall (M K L A B C : Point),
  parallel M K A B ->
  parallel M L A C ->
  not_collinear A B C ->
  not_equal M K ->
  not_equal M L ->
  not_collinear M K L.
Proof.
prep.
intro HC; match goal with Hn : ~ Definitions.collinear A B C |- _ => apply Hn end;
apply par_id; apply (par_trans A B M K A C); [Par|];
apply par_symmetry, (par_col_par A C M L K); [auto|Par|Col].
Qed.

Lemma ncoll_lines_meet_once :
  forall (Z X Y B C P : Point),
  collinear Z X Y ->
  collinear Z B C ->
  collinear P X Y ->
  not_equal P Z ->
  not_collinear X B C ->
  not_equal X Y ->
  not_collinear P B C.
Proof.
prep.
intro HPc; match goal with Hn : ~ Definitions.collinear X B C |- _ => apply Hn end; assert_diffs; ColR.
Qed.

Lemma diff_of_mid_ends :
  forall (M A B : Point),
  midpoint M A B -> not_equal M A -> not_equal A B.
Proof.
prep.
intro Heq; subst B;
match goal with H : Definitions.midpoint _ _ _ |- _ => apply l7_3 in H end; contradiction.
Qed.

Lemma orthocenter_perp :
  forall (A B C D : Point),
  fullAngleLines (direction A B) (direction C D) =A= deg_90 ->
  fullAngleLines (direction A C) (direction B D) =A= deg_90 ->
  not_equal A B ->
  not_equal A C ->
  not_equal A D ->
  not_equal B C ->
  not_equal B D ->
  not_equal C D ->
  fullAngleLines (direction A D) (direction B C) =A= deg_90.
Proof.
prep.
use (orthocenter_theorem A B C D).
Qed.

Lemma iso_base_angles :
  forall (O A B : Point),
  length O A =N= length O B ->
  not_equal A B ->
  not_equal A O ->
  not_equal B O ->
  fullAngleLines (direction O A) (direction A B) =A= fullAngleLines (direction A B) (direction O B).
Proof.
prep.
use (isosceles_triangle_equal_angles O A B).
Qed.

Lemma perp_bisector :
  forall (A P B Q : Point),
  length A P =N= length B P ->
  length A Q =N= length B Q ->
  not_equal A B ->
  not_equal A P ->
  not_equal A Q ->
  not_equal B P ->
  not_equal B Q ->
  not_equal P Q ->
  fullAngleLines (direction A B) (direction P Q) =A= deg_90.
Proof.
prep.
use (bisector_is_perpendicular A P B Q).
Qed.

Lemma incenter_angle :
  forall (A B C I : Point),
  fullAngleLines (direction A B) (direction A I) =A= fullAngleLines (direction A I) (direction A C) ->
  fullAngleLines (direction B A) (direction B I) =A= fullAngleLines (direction B I) (direction B C) ->
  fullAngleLines (direction C A) (direction C I) =A= fullAngleLines (direction C I) (direction C B) ->
  not_collinear A B C ->
  not_equal A I ->
  not_equal B I ->
  not_equal C I ->
  fullAngleLines (direction A I) (direction B I) =A= plus (fullAngleLines (direction A C) (direction C I)) deg_90.
Proof.
prep.
rewrite plus_deg90_M; destruct (rot_dir_point C I) as [Q [HCQ HD]]; [neq|];
rewrite <- HD; bridges SS U1 U2 og;
use (full_angles_ratios_properties.incenter_lemma A B C I C Q).
Qed.

Lemma incenter_bisect :
  forall (A B X C : Point),
  fullAngleLines (direction A B) (direction A X) =A= fullAngleLines (direction A X) (direction A C) ->
  fullAngleLines (direction B A) (direction B X) =A= fullAngleLines (direction B X) (direction B C) ->
  not_collinear A B C ->
  not_equal A X ->
  not_equal B X ->
  not_equal C X ->
  fullAngleLines (direction C B) (direction C X) =A= fullAngleLines (direction C X) (direction C A).
Proof.
prep.
use (incenter_theorem A B X C).
Qed.

Lemma iso_trapezoid_angles :
  forall (A B C D : Point),
  length A B =N= length C D ->
  direction A D =D= direction B C ->
  not_parallel A B C D ->
  not_equal A B ->
  not_equal A C ->
  not_equal A D ->
  not_equal B C ->
  not_equal B D ->
  not_equal C D ->
  fullAngleLines (direction C A) (direction C B) =A= fullAngleLines (direction B C) (direction B D).
Proof.
prep.
use (angles_of_iso_trapezoid A B C D).
Qed.

Lemma ang_antisym :
  forall (X1 X2 Y1 Y2 : Point),
  fullAngleLines (direction Y1 Y2) (direction X1 X2) =A= inverse (fullAngleLines (direction X1 X2) (direction Y1 Y2)).
Proof.
prep.
apply fal_antisym_M.
Qed.

Lemma ang_self :
  forall (X1 X2 : Point),
  fullAngleLines (direction X1 X2) (direction X1 X2) =A= deg_0.
Proof.
prep.
apply fal_self_M.
Qed.

Lemma ang_add :
  forall (X1 X2 Y1 Y2 Z1 Z2 : Point),
  plus (fullAngleLines (direction X1 X2) (direction Y1 Y2)) (fullAngleLines (direction Y1 Y2) (direction Z1 Z2)) =A= fullAngleLines (direction X1 X2) (direction Z1 Z2).
Proof.
prep.
apply fal_add_M.
Qed.

Lemma ang_exchange :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 U1 U2 V1 V2 : Point),
  fullAngleLines (direction X1 X2) (direction Y1 Y2) =A= fullAngleLines (direction Z1 Z2) (direction W1 W2) ->
  fullAngleLines (direction Y1 Y2) (direction U1 U2) =A= fullAngleLines (direction V1 V2) (direction Z1 Z2) ->
  fullAngleLines (direction X1 X2) (direction U1 U2) =A= fullAngleLines (direction V1 V2) (direction W1 W2).
Proof.
prep.
p90_exchange.
Qed.

Lemma perp_of_double_angle :
  forall (A B C D : Point),
  plus (fullAngleLines (direction A B) (direction C D)) (fullAngleLines (direction A B) (direction C D)) =A= deg_0 ->
  not_parallel A B C D ->
  not_equal A B ->
  not_equal C D ->
  fullAngleLines (direction A B) (direction C D) =A= deg_90.
Proof.
prep.
match goal with Hd : eqProj (plusM _ _) deg0M |- _ =>
  destruct (fal_double_M _ _ Hd) as [Hx|Hx] end;
[apply dirn_dt2_perp in Hx; auto|exfalso; apply dirn_cr2_par in Hx; auto].
Qed.

Lemma ang_antisym_90 :
  forall (X1 X2 Y1 Y2 : Point),
  plus (fullAngleLines (direction Y1 Y2) (direction X1 X2)) deg_90 =A= inverse (plus (fullAngleLines (direction X1 X2) (direction Y1 Y2)) deg_90).
Proof.
prep.
p90norm; rewrite fal_antisym_M; p90norm; reflexivity.
Qed.

Lemma ang_add_90_1 :
  forall (X1 X2 Y1 Y2 Z1 Z2 : Point),
  plus (fullAngleLines (direction X1 X2) (direction Y1 Y2)) (plus (fullAngleLines (direction Y1 Y2) (direction Z1 Z2)) deg_90) =A= plus (fullAngleLines (direction X1 X2) (direction Z1 Z2)) deg_90.
Proof.
prep.
p90norm; apply fal_add_M.
Qed.

Lemma ang_add_90_2 :
  forall (X1 X2 Y1 Y2 Z1 Z2 : Point),
  plus (plus (fullAngleLines (direction X1 X2) (direction Y1 Y2)) deg_90) (plus (fullAngleLines (direction Y1 Y2) (direction Z1 Z2)) deg_90) =A= fullAngleLines (direction X1 X2) (direction Z1 Z2).
Proof.
prep.
p90norm; match goal with |- eqProj (plusM (falM ?X (rotM ?Y)) (falM ?Y (rotM ?Z))) _ =>
  rewrite <- (fal_rot_l_M Y Z) end; apply fal_add_M.
Qed.

Lemma ang_add_90_3 :
  forall (X1 X2 Y1 Y2 Z1 Z2 : Point),
  plus (plus (fullAngleLines (direction X1 X2) (direction Y1 Y2)) deg_90) (fullAngleLines (direction Y1 Y2) (direction Z1 Z2)) =A= plus (fullAngleLines (direction X1 X2) (direction Z1 Z2)) deg_90.
Proof.
prep.
p90norm; match goal with |- eqProj (plusM (falM ?X (rotM ?Y)) (falM ?Y ?Z)) _ =>
  rewrite <- (fal_rot_rot_M Y Z) end; apply fal_add_M.
Qed.

Lemma ang_swap_means_90_1 :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 : Point),
  fullAngleLines (direction X1 X2) (direction Y1 Y2) =A= plus (fullAngleLines (direction Z1 Z2) (direction W1 W2)) deg_90 ->
  fullAngleLines (direction X1 X2) (direction Z1 Z2) =A= plus (fullAngleLines (direction Y1 Y2) (direction W1 W2)) deg_90.
Proof.
prep.
p90_swap.
Qed.

Lemma ang_exchange_90_4 :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 U1 U2 V1 V2 : Point),
  plus (fullAngleLines (direction X1 X2) (direction Y1 Y2)) deg_90 =A= fullAngleLines (direction Z1 Z2) (direction W1 W2) ->
  plus (fullAngleLines (direction Y1 Y2) (direction U1 U2)) deg_90 =A= fullAngleLines (direction V1 V2) (direction Z1 Z2) ->
  fullAngleLines (direction X1 X2) (direction U1 U2) =A= fullAngleLines (direction V1 V2) (direction W1 W2).
Proof.
prep.
p90_exchange.
Qed.

Lemma ang_exchange_90_5 :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 U1 U2 V1 V2 : Point),
  plus (fullAngleLines (direction X1 X2) (direction Y1 Y2)) deg_90 =A= fullAngleLines (direction Z1 Z2) (direction W1 W2) ->
  plus (fullAngleLines (direction Y1 Y2) (direction U1 U2)) deg_90 =A= plus (fullAngleLines (direction V1 V2) (direction Z1 Z2)) deg_90 ->
  fullAngleLines (direction X1 X2) (direction U1 U2) =A= plus (fullAngleLines (direction V1 V2) (direction W1 W2)) deg_90.
Proof.
prep.
p90_exchange.
Qed.

Lemma bisector_of_equidistant :
  forall (A B C J K M : Point),
  foot K J A B ->
  foot M J B C ->
  congruent J K J M ->
  not_collinear A B C ->
  not_equal B J ->
  fullAngle B A B J =A= fullAngle B J B C.
Proof.
prep.
match goal with HK : footT K J A B, HM : footT M J B C |- _ =>
  destruct HK as [_ [HcK HpK]]; destruct HM as [_ [HcM HpM]] end;
assert (DK : dotF (cx J - cx K) (cy J - cy K) (cx B - cx A) (cy B - cy A) =F= 0)
  by (destruct HpK as [HpK|HpK]; [subst K; unfold dotF; ring|apply (perpendicular_dotF SS U1 U2 og); exact HpK]);
assert (DM : dotF (cx J - cx M) (cy J - cy M) (cx C - cx B) (cy C - cy B) =F= 0)
  by (destruct HpM as [HpM|HpM]; [subst M; unfold dotF; ring|apply (perpendicular_dotF SS U1 U2 og); exact HpM]);
apply (collinear_fcross SS U1 U2 og) in HcK; apply (collinear_fcross SS U1 U2 og) in HcM;
assert (HC : d2 SS U1 U2 og J K =F= d2 SS U1 U2 og J M) by (apply (cong_d2 SS U1 U2 og); assumption);
match goal with Hn : ~ Definitions.collinear A B C |- _ =>
  assert (Hn' := ncol_crossF SS U1 U2 og B A C ltac:(intro; apply Hn; Col)) end;
assert (Hv := d2_neq SS U1 U2 og B J ltac:(assumption));
unfold full_angles_coordinates.fcross, full_angles_coordinates.vx, full_angles_coordinates.vy in HcK, HcM;
assert (E1 : crossF (cx A - cx B) (cy A - cy B) (cx J - cx B) (cy J - cy B) *
             crossF (cx A - cx B) (cy A - cy B) (cx J - cx B) (cy J - cy B) =F=
             sqnF (cx A - cx B) (cy A - cy B) * d2 SS U1 U2 og J K)
  by (revert DK HcK; unfold d2, dotF, crossF, sqnF; intros; nsatz);
assert (E2 : crossF (cx J - cx B) (cy J - cy B) (cx C - cx B) (cy C - cy B) *
             crossF (cx J - cx B) (cy J - cy B) (cx C - cx B) (cy C - cy B) =F=
             sqnF (cx C - cx B) (cy C - cy B) * d2 SS U1 U2 og J M)
  by (revert DM HcM; unfold d2, dotF, crossF, sqnF; intros; nsatz);
apply (FAeqF_FA SS U1 U2 og); [neq|neq|neq|neq|];
unfold FAeqF; apply subF__eq0;
apply (cancelF _ _ (neqO_mul_neqO _ _ Hv Hn'));
assert (E3 : d2 SS U1 U2 og B J * crossF (cx A - cx B) (cy A - cy B) (cx C - cx B) (cy C - cy B) *
  (dotF (cx A - cx B) (cy A - cy B) (cx J - cx B) (cy J - cy B) * crossF (cx J - cx B) (cy J - cy B) (cx C - cx B) (cy C - cy B) - crossF (cx A - cx B) (cy A - cy B) (cx J - cx B) (cy J - cy B) * dotF (cx J - cx B) (cy J - cy B) (cx C - cx B) (cy C - cy B)) =F=
  d2 SS U1 U2 og B J * (sqnF (cx A - cx B) (cy A - cy B) * (crossF (cx J - cx B) (cy J - cy B) (cx C - cx B) (cy C - cy B) * crossF (cx J - cx B) (cy J - cy B) (cx C - cx B) (cy C - cy B)) - sqnF (cx C - cx B) (cy C - cy B) * (crossF (cx A - cx B) (cy A - cy B) (cx J - cx B) (cy J - cy B) * crossF (cx A - cx B) (cy A - cy B) (cx J - cx B) (cy J - cy B))))
  by (unfold d2, dotF, crossF, sqnF; ring);
rewrite E3, E1, E2, HC; ring.
Qed.

Lemma bisector_of_ratio :
  forall (A C D X : Point),
  between A X C ->
  ratio (length A X) (length X C) =N= ratio (length D A) (length D C) ->
  not_collinear A C D ->
  fullAngle D A D X =A= fullAngle D X D C.
Proof.
prep.
assert (HcAXC : Definitions.collinear A X C)
  by (match goal with Hb : Definitions.between A X C |- _ => destruct Hb as [Hb _]; apply bet_col, Hb end);
assert (HDX : D <> X) by (intro; subst X; match goal with Hn : ~ Definitions.collinear A C D |- _ => apply Hn; Col end);
bridges SS U1 U2 og;
assert (HR : equalRatios X A X C D A D C)
  by (match goal with Hr : equalRatios A X X C D A D C |- _ =>
        apply (equalRatios_ER SS U1 U2 og) in Hr; destruct Hr as [_ [_ Er]] end;
      apply (equalRatios_ER SS U1 U2 og); split; [neq|split; [neq|]];
      revert Er; unfold full_angles_theorems.d2, sqnF; intro; nsatz);
apply (bisector_theorem_1 X A C D); [exact HR|Col|intro; match goal with Hn : ~ Definitions.collinear A C D |- _ => apply Hn; Col end|auto|auto|auto].
Qed.

Lemma thales_1_2 :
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
  ratio (length O A) (length C A) =N= ratio (length O B) (length B D).
Proof.
prep.
use (thales_theorem_1 A B C D O).
Qed.

Lemma thales_4 :
  forall (A B C D M N : Point),
  direction A B =D= direction C D ->
  collinear D M A ->
  collinear C N B ->
  direction M N =D= direction A B ->
  not_collinear A B C ->
  not_equal A D ->
  not_equal A M ->
  not_equal B N ->
  not_equal C D ->
  not_equal C N ->
  not_equal D M ->
  not_equal M N ->
  ratio (length M A) (length M D) =N= ratio (length N B) (length N C).
Proof.
prep.
use (thales_theorem_4 A B C D M N).
Qed.

Lemma ratio_split :
  forall (A B C D E F : Point),
  ratio (length A B) (length A C) =N= ratio (length D E) (length D F) ->
  collinear C A B ->
  collinear F D E ->
  sameBetweenness B A C E D F ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_equal D E ->
  not_equal D F ->
  not_equal E F ->
  ratio (length A B) (length B C) =N= ratio (length D E) (length E F).
Proof.
prep.
use (srp_of_bet SS U1 U2 og A B C D E F); use (resolution_of_ratios A B C D E F).
Qed.

Lemma bisector_ratio :
  forall (A B D C : Point),
  fullAngleLines (direction A B) (direction A D) =A= fullAngleLines (direction A D) (direction A C) ->
  collinear C D B ->
  not_collinear A B C ->
  not_equal A D ->
  not_equal B D ->
  not_equal C D ->
  ratio (length D B) (length D C) =N= ratio (length A B) (length A C).
Proof.
prep.
use (bisector_theorem_2 A B D C).
Qed.

Lemma ratio_self :
  forall (X1 X2 : Point),
  ratio (length X1 X2) (length X1 X2) =N= one.
Proof.
prep.
apply ratio_self_M.
Qed.

Lemma ratio_mul :
  forall (X1 X2 Y1 Y2 Z1 Z2 : Point),
  nonzero (length Y1 Y2) ->
  times (ratio (length X1 X2) (length Y1 Y2)) (ratio (length Y1 Y2) (length Z1 Z2)) =N= ratio (length X1 X2) (length Z1 Z2).
Proof.
prep.
apply ratio_mul_M.
Qed.

Lemma ratio_one :
  forall (X1 X2 Y1 Y2 : Point),
  ratio (length X1 X2) (length Y1 Y2) =N= one -> length X1 X2 =N= length Y1 Y2.
Proof.
prep.
apply (length_congruent SS U1 U2 og); apply ratio_one_M; assumption.
Qed.

Lemma ratio_swap_means :
  forall (X1 X2 Y1 Y2 Z1 Z2 W1 W2 : Point),
  ratio (length X1 X2) (length Y1 Y2) =N= ratio (length Z1 Z2) (length W1 W2) ->
  nonzero (length Y1 Y2) ->
  nonzero (length Z1 Z2) ->
  ratio (length X1 X2) (length Z1 Z2) =N= ratio (length Y1 Y2) (length W1 W2).
Proof.
prep.
apply ratio_swap_means_M; assumption.
Qed.

Lemma congruent_of_mid_halves :
  forall (X Y Z U V W : Point),
  midpoint Y X Z -> midpoint V U W -> congruent X Z U W -> congruent X Y U V.
Proof.
prep.
eapply (midpoint_twice SS U1 U2 og); eassumption.
Qed.

Lemma congruent_of_perp_bisector :
  forall (A S F B J : Point),
  midpoint F A S ->
  collinear F B J ->
  perpendicular A F B J ->
  not_equal B J ->
  congruent J A J S.
Proof.
prep.
destruct (eq_dec_points J F) as [HJF|HJF];
[subst J; match goal with Hm : Definitions.midpoint F A S |- _ => destruct Hm as [_ Hc] end; Cong
|apply (per_double_cong J F A S); [apply perp_per_1; apply (perp_col2 B J); [Perp|auto|Col|Col]|assumption]].
Qed.

Lemma congruent_of_perp_center :
  forall (O K L M : Point),
  congruent O K O L -> perpendicular K L O M -> congruent M K M L.
Proof.
prep.
apply (cong_d2 SS U1 U2 og);
match goal with H : gc_congruent O K O L |- _ => apply (cong_d2 SS U1 U2 og) in H end;
match goal with H : Definitions.perpendicular K L O M |- _ =>
  apply (perpendicular_fdot SS U1 U2 og) in H; destruct H as [_ [_ Hd]] end;
unfold full_angles_theorems.d2, sqnF, full_angles_coordinates.fdot, dotF,
  full_angles_coordinates.vx, full_angles_coordinates.vy in *; nsatz.
Qed.

Lemma congruent_of_power :
  forall (O A B C P Q : Point),
  circumcenter O A B C ->
  not_collinear A B C ->
  between C P A ->
  between A Q B ->
  ratio (length A P) (length A Q) =N= ratio (length Q B) (length P C) ->
  congruent O P O Q.
Proof.
prep.
destruct (betS_coords SS U1 U2 og C P A ltac:(assumption)) as [t [Ht [Ht' [Hx Hy]]]];
destruct (betS_coords SS U1 U2 og A Q B ltac:(assumption)) as [s [Hs [Hs' [Hx' Hy']]]];
match goal with Hc : circumcenter.circumcenter O A B C |- _ =>
  apply (circumcenter_d2 SS U1 U2 og) in Hc; destruct Hc as [HO1 HO2] end;
match goal with Hr : equalRatios A P A Q Q B P C |- _ =>
  apply (equalRatios_ER SS U1 U2 og) in Hr; destruct Hr as [_ [_ Er]] end;
assert (Hz : t * (1 - t) * full_angles_theorems.d2 SS U1 U2 og A C =F=
             s * (1 - s) * full_angles_theorems.d2 SS U1 U2 og A B);
[apply sq_eq_pos;
  [revert Er Hx Hy Hx' Hy'; unfold full_angles_theorems.d2, sqnF; intros; nsatz
  |apply posF_mul; (apply posF_mul; [apply posF_mul; assumption|apply (d2_pos SS U1 U2 og); neq])]
|apply (cong_d2 SS U1 U2 og); revert Hz HO1 HO2 Hx Hy Hx' Hy';
 unfold full_angles_theorems.d2, sqnF; intros; nsatz].
Qed.

Lemma midline_para :
  forall (E A B F C : Point),
  midpoint E A B ->
  midpoint F A C ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  direction E F =D= direction B C.
Proof.
prep.
assert (HEF : E <> F) by (intro; subst; apply (symmetric_point_uniqueness A F B C) in H; auto);
bridges SS U1 U2 og; use (base_of_half_triangle E A B F C).
Qed.

Lemma mid_ratio_half :
  forall (M A B : Point),
  midpoint M A B -> not_equal A B -> ratio (length M A) (length A B) =N= r_1_2.
Proof.
prep.
assert (HMA : M <> A) by (apply (mid_neq M A B); assumption);
rewrite (ratio_lengths SS U1 U2 og M A A B) by neq; apply eq_pair;
[apply divF_neq0; apply (nP_nz SS U1 U2 og); neq|apply invF_neq0, neq20|];
rewrite (mid_nP SS U1 U2 og M A B) by assumption; field;
split; [apply neq20|apply (nP_nz SS U1 U2 og); neq].
Qed.

Lemma hypotenuse_median :
  forall (A B C M : Point),
  fullAngleLines (direction A B) (direction B C) =A= deg_90 ->
  midpoint M A C ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  length A M =N= length B M.
Proof.
prep.
use (hypotenuse_is_diameter A B C M).
Qed.

Lemma quad_of_pgram :
  forall (A B C D : Point),
  parallelogram A B C D -> quadrilateral A B C D.
Proof.
prep.
match goal with H : parallelogramT _ _ _ _ |- _ =>
  destruct (plg_ncol SS U1 U2 og _ _ _ _ H) as [N1 [N2 N3]]; destruct H as [_ [_ N0]] end;
unfold quadrilateralT; repeat split; intro; [apply N0|apply N1|apply N2|apply N3]; Col.
Qed.

Lemma mid_of_bisector_refl :
  forall (A B C J F S : Point),
  fullAngle B A B J =A= fullAngle B J B C ->
  collinear F B J ->
  perpendicular A F B J ->
  collinear S A F ->
  collinear S B C ->
  not_collinear A B C ->
  not_equal B J ->
  midpoint F A S.
Proof.
prep.
match goal with H : equalLineAngles B A B J B J B C |- _ =>
  apply (equalLineAngles_FA SS U1 U2 og) in H; destruct H as [_ [_ [_ [_ Hfa]]]] end;
match goal with H : Definitions.perpendicular A F B J |- _ =>
  apply (perpendicular_fdot SS U1 U2 og) in H; destruct H as [_ [_ Hp]] end;
match goal with H : ~ Definitions.collinear A B C |- _ =>
  assert (Hnc := ncol_cross SS U1 U2 og A B C H) end;
assert (Hj := d2_neq SS U1 U2 og B J ltac:(neq));
assert (Haf := d2_neq SS U1 U2 og A F ltac:(neq));
assert (Hbc := d2_neq SS U1 U2 og B C ltac:(neq));
unfold FAeqF, full_angles_coordinates.fdot, full_angles_theorems.d2, sqnF in *; coords;
assert (Hnp : ~ (cx F - cx A) * (cy C - cy B) - (cy F - cy A) * (cx C - cx B) =F= 0)
  by (intro Hz;
      assert (D1 : (cx J - cx B) * (cx C - cx B) + (cy J - cy B) * (cy C - cy B) =F= 0)
        by (apply (cancelF _ _ Haf); nsatz);
      assert (D2 : (cx A - cx B) * (cx J - cx B) + (cy A - cy B) * (cy J - cy B) =F= 0)
        by (apply (cancelF _ _ (neqO_mul_neqO _ _ Hj Hbc)); nsatz);
      apply Hnc; apply (cancelF _ _ Hj); nsatz);
assert (Hg : (cx C - cx B) * ((1 + 1) * cy F - cy A - cy B)
             - (cy C - cy B) * ((1 + 1) * cx F - cx A - cx B) =F= 0)
  by (apply (cancelF _ _ Hj); nsatz);
apply (coords_midpoint SS U1 U2 og); apply (cancel_eqF _ _ _ Hnp); nsatz.
Qed.

Lemma mid_of_equidistant_foot :
  forall (J M B C S T : Point),
  foot M J B C ->
  congruent J S J T ->
  collinear S B C ->
  collinear T B C ->
  not_equal S T ->
  midpoint M S T.
Proof.
prep.
unfold footT in *;
repeat match goal with H : _ /\ _ |- _ => destruct H end;
match goal with H : _ \/ _ |- _ => destruct H as [HMJ|HP] end;
[subst M;
 assert (Hc : Definitions.collinear S J T) by ColR;
 destruct (l7_20 J S T Hc ltac:(assumption)) as [|]; [contradiction|assumption]
|destruct (midpoint_existence S T) as [M' HM'];
 assert (HcM : Definitions.collinear S M' T) by (apply midpoint_col in HM'; Col);
 assert (HnJ : ~ Definitions.collinear B C J)
   by (intro; destruct (perp_not_col2 B C M J) as [Hx|Hx]; [Perp|apply Hx; Col|apply Hx; Col]);
 destruct (cong_perp_or_mid S T M' J) as [Heq|[Hn Hpa]]; [assumption|assumption|Cong| |];
 [subst J; exfalso; apply HnJ; ColR
 |assert (Hq : Definitions.perpendicular S T J M') by (apply l8_14_2_1a in Hpa; Perp);
  assert (HMM : M = M');
  [apply (l8_18_uniqueness B C J); [assumption|Col|Perp|ColR|];
   apply perp_sym, (perp_col0 S T J M' B C); [assumption|assumption|ColR|ColR]
  |subst; assumption]]].
Qed.

Lemma midline_ratio :
  forall (M K L X Y U V : Point),
  midpoint M X Y ->
  midpoint K X U ->
  midpoint L Y V ->
  not_equal Y U ->
  not_equal X V ->
  ratio (length M K) (length M L) =N= ratio (length Y U) (length X V).
Proof.
prep.
assert (HMK : M <> K)
  by (intro Heq; subst K; match goal with Hn : Y <> U |- _ => apply Hn end;
      apply (symmetric_point_uniqueness X M); assumption);
assert (HML : M <> L)
  by (intro Heq; subst L; match goal with Hn : X <> V |- _ => apply Hn end;
      apply (symmetric_point_uniqueness Y M); [apply l7_2; assumption|assumption]);
bridges SS U1 U2 og;
apply (equalRatios_ER SS U1 U2 og); split; [neq|split; [neq|]];
repeat match goal with Hm : Definitions.midpoint _ _ _ |- _ =>
  apply (midpoint_coords SS U1 U2 og) in Hm; destruct Hm end;
assert (E1 : (1 + 1) * (1 + 1) * d2 SS U1 U2 og M K =F= d2 SS U1 U2 og Y U)
  by (unfold full_angles_theorems.d2, sqnF; nsatz);
assert (E2 : (1 + 1) * (1 + 1) * d2 SS U1 U2 og M L =F= d2 SS U1 U2 og X V)
  by (unfold full_angles_theorems.d2, sqnF; nsatz);
apply (cancel_eqF _ _ _ neq40); nsatz.
Qed.

Lemma cyc_swap :
  forall (X A B C : Point),
  concyclic X A B C -> not_collinear A B C -> not_collinear X B C -> concyclic A X B C.
Proof.
prep.
cyc.
Qed.

Lemma cyc_trans :
  forall (D E A B C : Point),
  concyclic D A B C ->
  concyclic E A B C ->
  not_collinear A B C ->
  not_collinear A B D ->
  concyclic E A B D.
Proof.
prep.
use (concyclic_trans' A B C D E); cyc.
Qed.

Lemma circ_radius :
  forall (O D A B C : Point),
  circumcenter O A B C ->
  concyclic D A B C ->
  not_collinear A B C ->
  length O D =N= length O A.
Proof.
prep.
use (full_angles_ratios_properties.circumcenter_radius O A B C D); Cong.
Qed.

Lemma cyc_center_congruent :
  forall (A B C D O : Point),
  concyclic D A B C ->
  length O A =N= length O B ->
  length O C =N= length O D ->
  not_parallel A B C D ->
  not_collinear A B C ->
  not_equal A D ->
  not_equal A O ->
  not_equal B D ->
  not_equal B O ->
  not_equal C D ->
  not_equal C O ->
  not_equal D O ->
  length O A =N= length O C.
Proof.
prep.
use (recognize_center_of_cyclic_cong A B C D O).
Qed.

Lemma ang_central_half :
  forall (O A B P : Point),
  circumcenter O A B P ->
  not_collinear A B P ->
  not_equal O A ->
  plus (fullAngleLines (direction O A) (direction A B)) deg_90 =A= fullAngleLines (direction P A) (direction P B).
Proof.
prep.
rewrite plus90_rot_M;
destruct (rot_dir_point A B) as [Q [HAQ HD]]; [neq|];
assert (Hp : Definitions.perpendicular A Q A B)
  by (apply (dirn_perpendicular SS U1 U2 og); assumption);
rewrite <- HD; bridges SS U1 U2 og;
use (more_full_angles_theorems.central_half O A B P A Q).
Qed.

Lemma cyc_of_right_angles :
  forall (D B E F : Point),
  fullAngleLines (direction D E) (direction E B) =A= deg_90 ->
  fullAngleLines (direction D F) (direction F B) =A= deg_90 ->
  not_equal D E ->
  not_equal E B ->
  not_equal D F ->
  not_equal F B ->
  concyclic F D B E.
Proof.
prep.
assert (HDB : D <> B) by (intro Heq; subst; apply (l8_14_1 B E); Perp);
destruct (midpoint_existence D B) as [M HM];
assert (Hth1 : gc_congruent D M E M) by (apply (hypotenuse_is_diameter D E B M); assumption);
assert (Hth2 : gc_congruent D M F M) by (apply (hypotenuse_is_diameter D F B M); assumption);
assert (Hth3 := HM); destruct Hth3 as [_ Hth3];
split; [apply all_coplanar|exists M, D; unfold onCircle; repeat split; Cong].
Qed.

Lemma pedal_ratio_1 :
  forall (A B C D P Q : Point),
  concyclic D A B C ->
  foot P D B C ->
  foot Q D C A ->
  not_equal A B ->
  not_equal D A ->
  not_equal D B ->
  not_equal D C ->
  ratio (length P Q) (length B A) =N= ratio (length D Q) (length D A).
Proof.
prep.
assert (ALG : forall xa ya xb yb xc yc xd yd xp yp xq yq xo yo,
  crossF (xb - xp) (yb - yp) (xc - xp) (yc - yp) =F= 0 ->
  dotF (xd - xp) (yd - yp) (xc - xb) (yc - yb) =F= 0 ->
  crossF (xc - xq) (yc - yq) (xa - xq) (ya - yq) =F= 0 ->
  dotF (xd - xq) (yd - yq) (xa - xc) (ya - yc) =F= 0 ->
  sqnF (xd - xo) (yd - yo) =F= sqnF (xa - xo) (ya - yo) ->
  sqnF (xd - xo) (yd - yo) =F= sqnF (xb - xo) (yb - yo) ->
  sqnF (xd - xo) (yd - yo) =F= sqnF (xc - xo) (yc - yo) ->
  ~ sqnF (xc - xb) (yc - yb) =F= 0 ->
  ~ sqnF (xa - xc) (ya - yc) =F= 0 ->
  ~ sqnF (xc - xo) (yc - yo) =F= 0 ->
  ~ sqnF (xc - xd) (yc - yd) =F= 0 ->
  ~ sqnF (xa - xd) (ya - yd) =F= 0 ->
  ~ sqnF (xb - xa) (yb - ya) =F= 0 ->
  ~ sqnF (xq - xp) (yq - yp) =F= 0 /\ ~ sqnF (xq - xd) (yq - yd) =F= 0 /\
  sqnF (xq - xp) (yq - yp) * sqnF (xa - xd) (ya - yd) =F=
  sqnF (xa - xb) (ya - yb) * sqnF (xq - xd) (yq - yd))
  by (intros xa ya xb yb xc yc xd yd xp yp xq yq xo yo Hcp Hdp Hcq Hdq Ho1 Ho2 Ho3 Nb0 Na0 R0
        NDC NDA NAB;
      assert (QX : sqnF (xa - xc) (ya - yc) * (xq - xc) =F=
                   dotF (xd - xc) (yd - yc) (xa - xc) (ya - yc) * (xa - xc))
        by (apply (cancel_eqF _ _ _ Na0); clear - Hcq Hdq; unfold sqnF, dotF, crossF in *; nsatz);
      assert (QY : sqnF (xa - xc) (ya - yc) * (yq - yc) =F=
                   dotF (xd - xc) (yd - yc) (xa - xc) (ya - yc) * (ya - yc))
        by (apply (cancel_eqF _ _ _ Na0); clear - Hcq Hdq; unfold sqnF, dotF, crossF in *; nsatz);
      assert (PX : sqnF (xc - xb) (yc - yb) * (xp - xc) =F=
                   dotF (xd - xc) (yd - yc) (xb - xc) (yb - yc) * (xb - xc))
        by (apply (cancel_eqF _ _ _ Nb0); clear - Hcp Hdp; unfold sqnF, dotF, crossF in *; nsatz);
      assert (PY : sqnF (xc - xb) (yc - yb) * (yp - yc) =F=
                   dotF (xd - xc) (yd - yc) (xb - xc) (yb - yc) * (yb - yc))
        by (apply (cancel_eqF _ _ _ Nb0); clear - Hcp Hdp; unfold sqnF, dotF, crossF in *; nsatz);
      assert (S1 : sqnF (xa - xc) (ya - yc) * sqnF (xq - xd) (yq - yd) =F=
                   crossF (xa - xc) (ya - yc) (xd - xc) (yd - yc) *
                   crossF (xa - xc) (ya - yc) (xd - xc) (yd - yc))
        by (apply (cancel_eqF _ _ _ Na0); clear - QX QY; unfold sqnF, dotF, crossF in *; nsatz);
      assert (PQX : sqnF (xa - xc) (ya - yc) * sqnF (xc - xb) (yc - yb) * (xp - xq) =F=
                    sqnF (xa - xc) (ya - yc) * dotF (xd - xc) (yd - yc) (xb - xc) (yb - yc) * (xb - xc)
                  - sqnF (xc - xb) (yc - yb) * dotF (xd - xc) (yd - yc) (xa - xc) (ya - yc) * (xa - xc))
        by (clear - QX PX; nsatz);
      assert (PQY : sqnF (xa - xc) (ya - yc) * sqnF (xc - xb) (yc - yb) * (yp - yq) =F=
                    sqnF (xa - xc) (ya - yc) * dotF (xd - xc) (yd - yc) (xb - xc) (yb - yc) * (yb - yc)
                  - sqnF (xc - xb) (yc - yb) * dotF (xd - xc) (yd - yc) (xa - xc) (ya - yc) * (ya - yc))
        by (clear - QY PY; nsatz);
      assert (S2 : sqnF (xa - xc) (ya - yc) * sqnF (xc - xb) (yc - yb) * sqnF (xq - xp) (yq - yp) =F=
                   sqnF (xd - xc) (yd - yc) *
                   (crossF (xa - xc) (ya - yc) (xb - xc) (yb - yc) *
                    crossF (xa - xc) (ya - yc) (xb - xc) (yb - yc)))
        by (apply (cancel_eqF _ _ _ (neqO_mul_neqO _ _ Na0 Nb0)); clear - PQX PQY;
            unfold sqnF, dotF, crossF in *; nsatz);
      assert (S3 : (1 + 1) * (1 + 1) * sqnF (xc - xo) (yc - yo) *
                   (crossF (xa - xc) (ya - yc) (xd - xc) (yd - yc) *
                    crossF (xa - xc) (ya - yc) (xd - xc) (yd - yc)) =F=
                   sqnF (xa - xc) (ya - yc) * sqnF (xd - xc) (yd - yc) * sqnF (xa - xd) (ya - yd))
        by (clear - Ho1 Ho3; unfold sqnF, dotF, crossF in *; nsatz);
      assert (S4 : (1 + 1) * (1 + 1) * sqnF (xc - xo) (yc - yo) *
                   (crossF (xa - xc) (ya - yc) (xb - xc) (yb - yc) *
                    crossF (xa - xc) (ya - yc) (xb - xc) (yb - yc)) =F=
                   sqnF (xa - xc) (ya - yc) * sqnF (xc - xb) (yc - yb) * sqnF (xa - xb) (ya - yb))
        by (clear - Ho1 Ho2 Ho3; unfold sqnF, dotF, crossF in *; nsatz);
      assert (Ndc : ~ sqnF (xd - xc) (yd - yc) =F= 0)
        by (intro Z; apply NDC; clear - Z; unfold sqnF in *; nsatz);
      split;
      [intro Z;
       assert (Cab : crossF (xa - xc) (ya - yc) (xb - xc) (yb - yc) *
                     crossF (xa - xc) (ya - yc) (xb - xc) (yb - yc) =F= 0)
         by (apply (cancelF _ _ Ndc); clear - S2 Z; nsatz);
       apply NAB; apply (cancelF _ _ (neqO_mul_neqO _ _ Na0 Nb0)); clear - S4 Cab;
       unfold sqnF in *; nsatz
      |split;
      [intro Z; apply NDA; apply (cancelF _ _ (neqO_mul_neqO _ _ Na0 Ndc)); clear - S1 S3 Z; nsatz
      |]];
      apply (cancel_eqF ((1 + 1) * (1 + 1) * sqnF (xc - xo) (yc - yo) *
                         sqnF (xa - xc) (ya - yc) * sqnF (xc - xb) (yc - yb)));
      [exact (neqO_mul_neqO _ _ (neqO_mul_neqO _ _ (neqO_mul_neqO _ _ neq40 R0) Na0) Nb0)|];
      clear - S1 S2 S3 S4; nsatz);
match goal with Hf : footT P D B C |- _ => destruct Hf as [HBC [HcolP HorP]] end;
match goal with Hf : footT Q D C A |- _ => destruct Hf as [HCA [HcolQ HorQ]] end;
assert (HdP : dotF (cx D - cx P) (cy D - cy P) (cx C - cx B) (cy C - cy B) =F= 0)
  by (destruct HorP as [He|He];
      [rewrite He; unfold dotF; nsatz|exact (perpendicular_dotF SS U1 U2 og _ _ _ _ He)]);
assert (HdQ : dotF (cx D - cx Q) (cy D - cy Q) (cx A - cx C) (cy A - cy C) =F= 0)
  by (destruct HorQ as [He|He];
      [rewrite He; unfold dotF; nsatz|exact (perpendicular_dotF SS U1 U2 og _ _ _ _ He)]);
apply (collinear_fcross SS U1 U2 og) in HcolP; apply (collinear_fcross SS U1 U2 og) in HcolQ;
match goal with Hc : Definitions.concyclic D A B C |- _ =>
  destruct (full_angles_theorems.concyclic_center SS U1 U2 og D A B C Hc) as [Oc [Oc1 [Oc2 Oc3]]] end;
assert (HOC : Oc <> C)
  by (intro Heq; subst Oc; apply (d2_neq SS U1 U2 og C D); [neq|];
      rewrite Oc3; unfold full_angles_theorems.d2, sqnF; nsatz);
destruct (ALG (cx A) (cy A) (cx B) (cy B) (cx C) (cy C) (cx D) (cy D) (cx P) (cy P) (cx Q) (cy Q)
  (cx Oc) (cy Oc) HcolP HdP HcolQ HdQ Oc1 Oc2 Oc3
  (d2_neq SS U1 U2 og B C HBC) (d2_neq SS U1 U2 og C A HCA) (d2_neq SS U1 U2 og Oc C HOC)
  (d2_neq SS U1 U2 og D C ltac:(neq)) (d2_neq SS U1 U2 og D A ltac:(neq))
  (d2_neq SS U1 U2 og A B ltac:(neq))) as [NPQ [NDQ Fin]];
assert (HPQ : P <> Q) by (intro Heq; subst Q; apply NPQ; unfold sqnF; nsatz);
assert (HDQ : D <> Q) by (intro Heq; subst Q; apply NDQ; unfold sqnF; nsatz);
bridges SS U1 U2 og;
apply (equalRatios_ER SS U1 U2 og); split; [neq|split; [neq|]];
exact Fin.
Qed.

Lemma cyc_of_arc_midpoint :
  forall (A M N R : Point),
  congruent R M R N ->
  fullAngle A M A R =A= fullAngle A R A N ->
  not_perpendicular A R M N ->
  not_collinear A M N ->
  not_equal A R ->
  concyclic R A M N.
Proof.
prep.
assert (HMR : M <> R) by (intro; subst R; treat_equalities; contradiction);
assert (HNR : N <> R) by (intro; subst R; treat_equalities; contradiction);
assert (Hc : Definitions.concyclic M N A R);
[apply (full_angles_theorems.intersection_bisectors A M R N);
  [assumption|assumption
  |left; intro; match goal with Hn : ~ Definitions.collinear A M N |- _ => apply Hn end; Col
  |intro; match goal with Hn : ~ Definitions.perpendicular A R M N |- _ => apply Hn end; Perp
  |intro; match goal with Hn : ~ Definitions.collinear A M N |- _ => apply Hn end; Col
  |assumption|assumption|assumption]
|cyc].
Qed.

Lemma cyc_of_radical_axis :
  forall (D E H C A1 A2 B1 B2 : Point),
  congruent D A1 D H ->
  congruent D A2 D H ->
  congruent E B1 E H ->
  congruent E B2 E H ->
  collinear A1 C A2 ->
  collinear B1 C B2 ->
  perpendicular C H D E ->
  not_equal A1 A2 ->
  not_equal B1 B2 ->
  not_collinear A1 A2 B1 ->
  concyclic B2 A1 A2 B1.
Proof.
prep.
assert (ALG1 : forall xc yc xa ya xb yb xz yz,
  sqnF (xa - xz) (ya - yz) =F= sqnF (xb - xz) (yb - yz) ->
  crossF (xa - xc) (ya - yc) (xb - xc) (yb - yc) =F= 0 ->
  sqnF (xa - xb) (ya - yb) * (dotF (xa - xc) (ya - yc) (xb - xc) (yb - yc)
    - (sqnF (xz - xc) (yz - yc) - sqnF (xa - xz) (ya - yz))) =F= 0)
  by (intros; unfold sqnF, crossF, dotF in *; nsatz);
assert (ALG2 : forall xc yc x1 y1 x2 y2 xo yo r,
  sqnF (x1 - xo) (y1 - yo) =F= r ->
  dotF (x1 - xc) (y1 - yc) (x2 - xc) (y2 - yc) =F= sqnF (xo - xc) (yo - yc) - r ->
  crossF (x1 - xc) (y1 - yc) (x2 - xc) (y2 - yc) =F= 0 ->
  sqnF (x1 - xc) (y1 - yc) * (sqnF (x2 - xo) (y2 - yo) - r) =F= 0)
  by (intros; unfold sqnF, crossF, dotF in *; nsatz);
assert (ALG3 : forall xc yc x1 y1 x2 y2,
  dotF (x1 - xc) (y1 - yc) (x2 - xc) (y2 - yc) =F= 0 ->
  crossF (x1 - xc) (y1 - yc) (x2 - xc) (y2 - yc) =F= 0 ->
  sqnF (x1 - xc) (y1 - yc) * sqnF (x2 - xc) (y2 - yc) =F= 0)
  by (intros; unfold sqnF, crossF, dotF in *; nsatz);
match goal with Hn : ~ Definitions.collinear A1 A2 B1 |- _ =>
  destruct (exists_circumcenter A1 A2 B1 Hn) as [O HO] end;
apply (circumcenter_d2 SS U1 U2 og) in HO; destruct HO as [HO1 HO2];
match goal with
  K1 : gc_congruent D A1 D H, K2 : gc_congruent D A2 D H,
  K3 : gc_congruent E B1 E H, K4 : gc_congruent E B2 E H |- _ =>
  apply (cong_d2 SS U1 U2 og) in K1; apply (cong_d2 SS U1 U2 og) in K2;
  apply (cong_d2 SS U1 U2 og) in K3; apply (cong_d2 SS U1 U2 og) in K4;
  rename K1 into Hd1; rename K2 into Hd2; rename K3 into Hd3; rename K4 into Hd4 end;
assert (Hc1 : Definitions.collinear C A1 A2) by Col;
assert (Hc2 : Definitions.collinear C B1 B2) by Col;
apply (collinear_fcross SS U1 U2 og) in Hc1; apply (collinear_fcross SS U1 U2 og) in Hc2;
match goal with Hp : Definitions.perpendicular C H D E |- _ =>
  assert (Hpd := perpendicular_dotF SS U1 U2 og C H D E Hp) end;
unfold full_angles_coordinates.fcross, full_angles_coordinates.vx, full_angles_coordinates.vy,
  full_angles_theorems.d2 in *;
assert (PA := ALG1 (cx C) (cy C) (cx A1) (cy A1) (cx A2) (cy A2) (cx D) (cy D)
  ltac:(rewrite Hd1, Hd2; reflexivity) Hc1);
apply (cancelF _ _ (d2_neq SS U1 U2 og A2 A1 ltac:(neq))) in PA;
assert (PB := ALG1 (cx C) (cy C) (cx B1) (cy B1) (cx B2) (cy B2) (cx E) (cy E)
  ltac:(rewrite Hd3, Hd4; reflexivity) Hc2);
apply (cancelF _ _ (d2_neq SS U1 U2 og B2 B1 ltac:(neq))) in PB;
assert (PO := ALG1 (cx C) (cy C) (cx A1) (cy A1) (cx A2) (cy A2) (cx O) (cy O) HO1 Hc1);
apply (cancelF _ _ (d2_neq SS U1 U2 og A2 A1 ltac:(neq))) in PO;
assert (Hkey : dotF (cx B1 - cx C) (cy B1 - cy C) (cx B2 - cx C) (cy B2 - cy C) =F=
               sqnF (cx O - cx C) (cy O - cy C) - sqnF (cx A1 - cx O) (cy A1 - cy O))
  by (clear - PA PB PO Hpd Hd1 Hd3; unfold sqnF, dotF in *; nsatz);
destruct (eq_dec_points B1 C) as [HBC|HBC];
[subst B1;
 assert (P3 := ALG3 (cx C) (cy C) (cx A1) (cy A1) (cx A2) (cy A2)
   ltac:(clear - Hkey PO; unfold sqnF, dotF in *; nsatz) Hc1);
 exfalso; apply (neqO_mul_neqO _ _ (d2_neq SS U1 U2 og C A1 ltac:(neq))
                                   (d2_neq SS U1 U2 og C A2 ltac:(neq))), P3
|assert (P4 := ALG2 (cx C) (cy C) (cx B1) (cy B1) (cx B2) (cy B2) (cx O) (cy O)
   (sqnF (cx A1 - cx O) (cy A1 - cy O)) ltac:(symmetry; exact HO2) Hkey Hc2);
 apply (cancelF _ _ (d2_neq SS U1 U2 og C B1 ltac:(neq))) in P4;
 apply (center_concyclic SS U1 U2 og O); unfold full_angles_theorems.d2;
 clear - P4 HO1 HO2; unfold sqnF in *; nsatz].
Qed.

Lemma cyc_three_circles :
  forall (A B C A1 A2 B1 B2 C1 C2 : Point),
  not_collinear A B C ->
  collinear A1 B C ->
  collinear A2 B C ->
  collinear B1 C A ->
  collinear B2 C A ->
  collinear C1 A B ->
  collinear C2 A B ->
  concyclic B2 A1 A2 B1 ->
  concyclic C2 B1 B2 C1 ->
  concyclic A2 C1 C2 A1 ->
  not_collinear A1 A2 B1 ->
  not_collinear B1 B2 C1 ->
  not_collinear C1 C2 A1 ->
  concyclic C1 A1 A2 B1.
Proof.
prep.
match goal with
  H1 : Definitions.concyclic B2 A1 A2 B1, H2 : Definitions.concyclic C2 B1 B2 C1,
  H3 : Definitions.concyclic A2 C1 C2 A1 |- _ =>
  destruct (concyclic_center SS U1 U2 og _ _ _ _ H1) as [O1 [P1 [P2 P3]]];
  destruct (concyclic_center SS U1 U2 og _ _ _ _ H2) as [O2 [Q1 [Q2 Q3]]];
  destruct (concyclic_center SS U1 U2 og _ _ _ _ H3) as [O3 [R1 [R2 R3]]] end;
assert (K1 : Definitions.collinear B1 A B2) by ColR;
assert (K2 : Definitions.collinear C1 A C2) by ColR;
assert (K3 : Definitions.collinear A1 B A2) by ColR;
destruct (sr_pt_val SS U1 U2 og B1 A B1 B2 ltac:(neq) (col_crossF SS U1 U2 og B1 A B2 K1)) as [t1 [T1x [T1y _]]];
destruct (sr_pt_val SS U1 U2 og C1 A C1 C2 ltac:(neq) (col_crossF SS U1 U2 og C1 A C2 K2)) as [t2 [T2x [T2y _]]];
destruct (sr_pt_val SS U1 U2 og A1 B A1 A2 ltac:(neq) (col_crossF SS U1 U2 og A1 B A2 K3)) as [t3 [T3x [T3y _]]];
destruct (sr_pt_val SS U1 U2 og A C1 A B ltac:(neq) (col_crossF SS U1 U2 og A C1 B ltac:(Col))) as [c [Cx [Cy _]]];
assert (G1 : d2 SS U1 U2 og O1 A - d2 SS U1 U2 og O1 B2 =F= d2 SS U1 U2 og O2 A - d2 SS U1 U2 og O2 C2)
  by (clear - P3 Q1 Q2 T1x T1y; revert P3 Q1 Q2 T1x T1y; unfold d2, sqnF; intros; nsatz);
assert (G2 : d2 SS U1 U2 og O2 A - d2 SS U1 U2 og O2 C2 =F= d2 SS U1 U2 og O3 A - d2 SS U1 U2 og O3 A2)
  by (clear - Q3 R1 R2 T2x T2y; revert Q3 R1 R2 T2x T2y; unfold d2, sqnF; intros; nsatz);
assert (G3 : d2 SS U1 U2 og O1 B - d2 SS U1 U2 og O1 B2 =F= d2 SS U1 U2 og O3 B - d2 SS U1 U2 og O3 A2)
  by (clear - P1 P2 R3 T3x T3y; revert P1 P2 R3 T3x T3y; unfold d2, sqnF; intros; nsatz);
assert (G4 : d2 SS U1 U2 og O1 C1 =F= d2 SS U1 U2 og O1 B2)
  by (clear - G1 G2 G3 R1 Cx Cy; revert G1 G2 G3 R1 Cx Cy; unfold d2, sqnF; intros; nsatz);
assert (HO : circumcenter.circumcenter O1 A1 A2 B1)
  by (apply (circumcenter_d2 SS U1 U2 og); split; [rewrite <- P1, <- P2; reflexivity|rewrite <- P1, <- P3; reflexivity]);
assert (HC : gc_congruent O1 C1 O1 A1) by (apply (cong_d2 SS U1 U2 og); rewrite G4; exact P1);
assert (Hc := circumcenter_concyclic O1 A1 A2 B1 C1 HO HC); cyc.
Qed.

Lemma cyc_of_secants :
  forall (O1 O2 X Y C M B N P : Point),
  congruent O1 Y O1 X ->
  congruent O1 C O1 X ->
  congruent O1 M O1 X ->
  congruent O2 Y O2 X ->
  congruent O2 B O2 X ->
  congruent O2 N O2 X ->
  not_equal X Y ->
  collinear P X Y ->
  collinear M C P ->
  not_equal M C ->
  collinear N B P ->
  not_equal N B ->
  not_collinear C M B ->
  concyclic N C M B.
Proof.
prep.
destruct (exists_circumcenter C M B ltac:(assumption)) as [O HO];
assert (HO' := HO); apply (circumcenter_d2 SS U1 U2 og) in HO'; destruct HO' as [HO1 HO2];
assert (R1 : d2 SS U1 U2 og O1 Y =F= d2 SS U1 U2 og O1 X) by (apply (cong_d2 SS U1 U2 og); assumption);
assert (R2 : d2 SS U1 U2 og O1 C =F= d2 SS U1 U2 og O1 X) by (apply (cong_d2 SS U1 U2 og); assumption);
assert (R3 : d2 SS U1 U2 og O1 M =F= d2 SS U1 U2 og O1 X) by (apply (cong_d2 SS U1 U2 og); assumption);
assert (R4 : d2 SS U1 U2 og O2 Y =F= d2 SS U1 U2 og O2 X) by (apply (cong_d2 SS U1 U2 og); assumption);
assert (R5 : d2 SS U1 U2 og O2 B =F= d2 SS U1 U2 og O2 X) by (apply (cong_d2 SS U1 U2 og); assumption);
assert (R6 : d2 SS U1 U2 og O2 N =F= d2 SS U1 U2 og O2 X) by (apply (cong_d2 SS U1 U2 og); assumption);
destruct (sr_pt_val SS U1 U2 og X P X Y ltac:(neq) (col_crossF SS U1 U2 og X P Y ltac:(Col))) as [l [Lx [Ly _]]];
destruct (sr_pt_val SS U1 U2 og C P C M ltac:(neq) (col_crossF SS U1 U2 og C P M ltac:(Col))) as [m [Mx [My _]]];
destruct (sr_pt_val SS U1 U2 og B P B N ltac:(neq) (col_crossF SS U1 U2 og B P N ltac:(Col))) as [n [Nx [Ny _]]];
assert (S1 : d2 SS U1 U2 og O P - d2 SS U1 U2 og O C =F= m * (m - 1) * d2 SS U1 U2 og C M)
  by (clear - HO1 Mx My; revert HO1 Mx My; unfold d2, sqnF; intros; nsatz);
assert (S2 : d2 SS U1 U2 og O1 P - d2 SS U1 U2 og O1 X =F= m * (m - 1) * d2 SS U1 U2 og C M)
  by (clear - R2 R3 Mx My; revert R2 R3 Mx My; unfold d2, sqnF; intros; nsatz);
assert (S3 : d2 SS U1 U2 og O1 P - d2 SS U1 U2 og O1 X =F= l * (l - 1) * d2 SS U1 U2 og X Y)
  by (clear - R1 Lx Ly; revert R1 Lx Ly; unfold d2, sqnF; intros; nsatz);
assert (S4 : d2 SS U1 U2 og O2 P - d2 SS U1 U2 og O2 X =F= l * (l - 1) * d2 SS U1 U2 og X Y)
  by (clear - R4 Lx Ly; revert R4 Lx Ly; unfold d2, sqnF; intros; nsatz);
assert (S5 : d2 SS U1 U2 og O2 P - d2 SS U1 U2 og O2 X =F= n * (n - 1) * d2 SS U1 U2 og B N)
  by (clear - R5 R6 Nx Ny; revert R5 R6 Nx Ny; unfold d2, sqnF; intros; nsatz);
assert (Hn0 : ~ n =F= 0)
  by (intro Hz; assert (HPB : P = B)
        by (apply (d2_eq0 SS U1 U2 og); clear - Hz Nx Ny; revert Hz Nx Ny; unfold d2, sqnF; intros; nsatz);
      subst P; match goal with Hn : ~ Definitions.collinear C M B |- _ => apply Hn; Col end);
assert (HON : gc_congruent O N O C);
[apply (cong_d2 SS U1 U2 og), subF__eq0, (cancelF n _ Hn0);
 clear - S1 S2 S3 S4 S5 HO2 Nx Ny; revert S1 S2 S3 S4 S5 HO2 Nx Ny; unfold d2, sqnF; intros; nsatz
|assert (Hc := circumcenter_concyclic O C M B N HO HON); cyc].
Qed.

Lemma sr_midpoint_converse :
  forall (M A B : Point),
  signedRatio A M M B =N= one -> not_equal M B -> midpoint M A B.
Proof.
prep.
match goal with Hs : eqMN _ oneM |- _ => rewrite one_emb in Hs;
  apply (sr_pt_dec SS U1 U2 og) in Hs; [destruct Hs as [S1 S2]|neq] end;
apply (midM_pt SS U1 U2 og); split; cbn [fst snd]; apply half_eq; nsatz.
Qed.

Lemma sr_vector_converse :
  forall (A B C D M : Point),
  signedRatio A B D C =N= one -> not_equal D C -> midpoint M A C -> midpoint M B D.
Proof.
prep.
match goal with Hs : eqMN _ oneM |- _ => rewrite one_emb in Hs;
  apply (sr_pt_dec SS U1 U2 og) in Hs; [destruct Hs as [S1 S2]|neq] end;
repeat match goal with Hm : Definitions.midpoint _ _ _ |- _ =>
  apply (midpoint_coords SS U1 U2 og) in Hm; destruct Hm end;
apply (coords_midpoint SS U1 U2 og); nsatz.
Qed.

Lemma sr_reverse_first :
  forall (A B C D : Point),
  not_equal C D -> signedRatio B A C D =N= negate (signedRatio A B C D).
Proof.
prep.
apply sr_rev1; neq.
Qed.

Lemma sr_reverse_second :
  forall (A B C D : Point),
  not_equal C D -> not_equal A B -> signedRatio A B D C =N= negate (signedRatio A B C D).
Proof.
prep.
apply sr_rev2; neq.
Qed.

Lemma sr_chain :
  forall (A B C D E F : Point),
  parallel A B C D ->
  parallel C D E F ->
  not_equal C D ->
  not_equal E F ->
  times (signedRatio A B C D) (signedRatio C D E F) =N= signedRatio A B E F.
Proof.
prep.
srk A B C D k1; srk C D E F k2;
assert (N1 : ~ k1 =F= 0) by (apply (k_nz A B C D); [neq|assumption|assumption]);
assert (N2 : ~ k2 =F= 0) by (apply (k_nz C D E F); [neq|assumption|assumption]);
rewrite Hsr, Hsr0, (times_emb k1 k2 N1 N2); symmetry;
apply (sr_pt_enc SS U1 U2 og); [neq|nsatz|nsatz].
Qed.

Lemma sr_inverse :
  forall (A B C D : Point),
  parallel A B C D ->
  not_equal A B ->
  not_equal C D ->
  signedRatio C D A B =N= reciprocal (signedRatio A B C D).
Proof.
prep.
srk A B C D k;
assert (N : ~ k =F= 0) by (apply (k_nz A B C D); [neq|assumption|assumption]);
rewrite Hsr, (recip_emb k N); apply (sr_pt_enc SS U1 U2 og);
[neq|rewrite Hk; field; exact N|rewrite Hk0; field; exact N].
Qed.

Lemma sr_midline :
  forall (P A D M N : Point),
  midpoint M P A -> midpoint N P D -> not_collinear P A D -> signedRatio A D M N =N= r_2_1.
Proof.
prep.
assert (HMN : M <> N) by (apply (midpoint_neq SS U1 U2 og P A D M N); assumption);
match goal with H1 : Definitions.midpoint M P A, H2 : Definitions.midpoint N P D |- _ =>
  destruct (midpoint_coords SS U1 U2 og M P A H1) as [M1 M2];
  destruct (midpoint_coords SS U1 U2 og N P D H2) as [N1 N2] end;
transitivity (emb (1 + 1)); [|apply emb_nz, neq20];
apply (sr_pt_enc SS U1 U2 og); [assumption| |]; unfold TwoF in *; nsatz.
Qed.

Lemma sa_perm :
  forall (A B C : Point),
  signedAreaTriangle A B C =N= signedAreaTriangle B C A.
Proof.
prep.
unfold signed_areaM; apply emb_eqMN; unfold cr2, sub2; cbn [fst snd]; field; exact neq20.
Qed.

Lemma sa_antisym :
  forall (A B C : Point),
  signedAreaTriangle B A C =N= negate (signedAreaTriangle A B C).
Proof.
prep.
unfold signed_areaM; rewrite negate_emb; apply emb_eqMN; unfold cr2, sub2; cbn [fst snd];
field; exact neq20.
Qed.

Lemma sa_nonzero :
  forall (A B C : Point),
  not_collinear A B C -> nonzero (signedAreaTriangle A B C).
Proof.
prep.
unfold signed_areaM; apply nonzero_emb, divF_neq0'; [|exact neq20];
apply (ncol_cross SS U1 U2 og); assumption.
Qed.

Lemma sr_co_side :
  forall (A B M P Q : Point),
  collinear M A B ->
  collinear M P Q ->
  not_collinear A P Q ->
  not_collinear B P Q ->
  signedRatio A M B M =N= ratio (signedAreaTriangle A P Q) (signedAreaTriangle B P Q).
Proof.
prep.
assert (HBM : B <> M) by (intro; subst; contradiction);
assert (HsA := ncol_cross SS U1 U2 og A P Q ltac:(assumption));
assert (HsB := ncol_cross SS U1 U2 og B P Q ltac:(assumption));
rewrite (sa_emb A P Q), (sa_emb B P Q), ratio_emb
  by (apply divF_neq0'; [assumption|exact neq20]);
transitivity (emb (crossP SS U1 U2 og A P Q / crossP SS U1 U2 og B P Q));
[|apply emb_eqMN; field; repeat split; first [exact neq20|assumption]];
apply (sr_pt_enc SS U1 U2 og); [assumption| |];
apply (cancel_eqF _ _ _ HsB);
[setoid_replace (crossP SS U1 U2 og B P Q * (crossP SS U1 U2 og A P Q / crossP SS U1 U2 og B P Q * (cx M - cx B)))
   with (crossP SS U1 U2 og A P Q * (cx M - cx B)) by (field; exact HsB)
|setoid_replace (crossP SS U1 U2 og B P Q * (crossP SS U1 U2 og A P Q / crossP SS U1 U2 og B P Q * (cy M - cy B)))
   with (crossP SS U1 U2 og A P Q * (cy M - cy B)) by (field; exact HsB)];
coords; nsatz.
Qed.

Lemma ratio_negate_left :
  forall (X Y : Num),
  nonzero X -> nonzero Y -> ratio (negate X) Y =N= negate (ratio X Y).
Proof.
prep.
apply ratio_negate_left_M; assumption.
Qed.

Lemma ratio_negate_right :
  forall (X Y : Num),
  nonzero X -> nonzero Y -> ratio X (negate Y) =N= negate (ratio X Y).
Proof.
prep.
apply ratio_negate_right_M; assumption.
Qed.

Lemma vec_chasles :
  forall (A B C : Point),
  vplus (vec A B) (vec B C) =V= vec A C.
Proof.
prep.
split; unfold vplusM, sub2; cbn [fst snd]; ring.
Qed.

Lemma vplus_assoc :
  forall (X Y Z : Vec),
  vplus (vplus X Y) Z =V= vplus X (vplus Y Z).
Proof.
prep.
split; unfold vplusM; cbn [fst snd]; ring.
Qed.

Lemma sr_one_vec :
  forall (A B C D : Point),
  signedRatio A B C D =N= one -> not_equal C D -> vec A B =V= vec C D.
Proof.
prep.
match goal with Hs : eqMN _ oneM |- _ => rewrite one_emb in Hs;
  apply (sr_pt_dec SS U1 U2 og) in Hs; [destruct Hs as [S1 S2]|neq] end;
split; unfold sub2; cbn [fst snd]; nsatz.
Qed.

Lemma vec_sr_one :
  forall (A B C D : Point),
  vec A B =V= vec C D -> not_equal C D -> signedRatio A B C D =N= one.
Proof.
prep.
match goal with Hv : eqF2 (sub2 _ _) (sub2 _ _) |- _ => destruct Hv as [S1 S2];
  unfold sub2 in S1, S2; cbn [fst snd] in S1, S2 end;
rewrite one_emb; apply (sr_pt_enc SS U1 U2 og); [neq|nsatz|nsatz].
Qed.

Lemma para_of_sr_one :
  forall (A B C D : Point),
  signedRatio A B C D =N= one -> not_equal A B -> not_equal C D -> parallel A B C D.
Proof.
prep.
match goal with Hs : eqMN _ oneM |- _ => rewrite one_emb in Hs;
  apply (sr_pt_dec SS U1 U2 og) in Hs; [destruct Hs as [S1 S2]|neq] end;
apply (parallel_fcross SS U1 U2 og); split; [neq|split; [neq|]];
unfold full_angles_coordinates.fcross, full_angles_coordinates.vx, full_angles_coordinates.vy, crossF; nsatz.
Qed.

Lemma sr_of_pgram :
  forall (A B C D : Point),
  parallelogram A B C D -> signedRatio A B D C =N= one.
Proof.
prep.
match goal with H : parallelogramT _ _ _ _ |- _ =>
  destruct (plg_ncol SS U1 U2 og _ _ _ _ H) as [N1 [N2 N3]];
  destruct (plg_coords SS U1 U2 og _ _ _ _ H) as [Hx Hy] end;
saturate; rewrite one_emb; apply (sr_pt_enc SS U1 U2 og); [neq|nsatz|nsatz].
Qed.

Lemma sr_thales_seg :
  forall (O A B C D : Point),
  collinear O A B ->
  collinear O C D ->
  parallel A C B D ->
  not_collinear O A C ->
  not_equal O B ->
  not_equal B D ->
  signedRatio A C B D =N= signedRatio O A O B.
Proof.
prep.
assert (Hs := ncol_cross SS U1 U2 og O A C ltac:(assumption));
assert (HOD : O <> D)
  by (intro HOD'; subst D;
      assert (HOB : ~ full_angles_theorems.d2 SS U1 U2 og O B =F= 0) by d2nz;
      apply Hs; coords; unfold full_angles_theorems.d2, sqnF in *;
      apply (cancelF _ _ HOB); nsatz);
srk O A O B k1; srk O C O D k2; rewrite Hsr;
coords;
assert (Hbd : ~ ((cx B - cx O) * (cy D - cy O) - (cy B - cy O) * (cx D - cx O)) =F= 0) by (intro Hz; apply Hs; nsatz);
assert (K : k1 =F= k2) by (apply subF__eq0, (cancelF _ _ Hbd); nsatz);
apply (sr_pt_enc SS U1 U2 og); [neq|nsatz|nsatz].
Qed.

Lemma sr_complement :
  forall (A H D G C : Point),
  collinear A H D ->
  collinear A G C ->
  signedRatio A H A D =N= signedRatio A G A C ->
  not_equal A D ->
  not_equal A C ->
  signedRatio D H D A =N= signedRatio C G C A.
Proof.
prep.
srk A H A D k1; srk A G A C k2;
match goal with Hs : eqMN (signed_ratioM _ _ _ _) (signed_ratioM _ _ _ _) |- _ =>
  rewrite Hsr, Hsr0, emb_inj in Hs end;
transitivity (emb (1 - k1));
[apply (sr_pt_enc SS U1 U2 og); [neq|nsatz|nsatz]
|symmetry; apply (sr_pt_enc SS U1 U2 og); [neq|nsatz|nsatz]].
Qed.

Lemma times_comm :
  forall (X Y : Num),
  times X Y =N= times Y X.
Proof.
prep.
apply times_comm_M.
Qed.

Lemma ratio_mul_negate :
  forall (X Y Z : Num),
  nonzero X ->
  nonzero Y ->
  nonzero Z ->
  times (negate (ratio X Y)) (negate (ratio Y Z)) =N= ratio X Z.
Proof.
prep.
apply ratio_mul_negate_M; assumption.
Qed.

Lemma ratio_inv_gen :
  forall (X Y : Num),
  ratio Y X =N= reciprocal (ratio X Y).
Proof.
prep.
apply ratio_inv_M.
Qed.

Lemma ratio_mul_gen :
  forall (X Y Z : Num),
  nonzero Y -> times (ratio X Y) (ratio Y Z) =N= ratio X Z.
Proof.
prep.
apply ratio_mul_M.
Qed.


End ADGlib_plane_core_GeoCoq.
