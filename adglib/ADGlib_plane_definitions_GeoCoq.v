(** * The axioms of the former ADGlib_definitions.ax hold in the model of the Euclidean plane

    One lemma per axiom, in the model of a Euclidean Tarski plane with an
    orthonormal grid ([ADGlib_model.v]).  Since the split of TPTP-ADGlib by
    geometry, the axioms of ADGlib_definitions.ax are in the files ADGlib_<geometry>.ax; the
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

Local Open Scope FAScope.
Local Open Scope ADGlib_scope.

Section ADGlib_plane_definitions_GeoCoq.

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

Lemma len_intro :
  forall (A B C D : Point),
  congruent A B C D -> length A B =N= length C D.
Proof.
prep.
assumption.
Qed.

Lemma len_elim :
  forall (A B C D : Point),
  length A B =N= length C D -> congruent A B C D.
Proof.
prep.
assumption.
Qed.

Lemma para_intro :
  forall (A B C D : Point),
  direction A B =D= direction C D -> not_equal A B -> not_equal C D -> parallel A B C D.
Proof.
prep.
assumption.
Qed.

Lemma para_elim :
  forall (A B C D : Point),
  parallel A B C D -> direction A B =D= direction C D.
Proof.
prep.
assumption.
Qed.

Lemma perp_intro :
  forall (A B C D : Point),
  fullAngleLines (direction A B) (direction C D) =A= deg_90 ->
  not_equal A B ->
  not_equal C D ->
  perpendicular A B C D.
Proof.
prep.
assumption.
Qed.

Lemma perp_elim :
  forall (A B C D : Point),
  perpendicular A B C D -> fullAngleLines (direction A B) (direction C D) =A= deg_90.
Proof.
prep.
assumption.
Qed.

Lemma fang_intro :
  forall (A B C D : Point),
  fullAngle A B C D =A= fullAngleLines (direction A B) (direction C D).
Proof.
prep.
reflexivity.
Qed.

Lemma nz_intro :
  forall (A B : Point),
  not_equal A B -> nonzero (length A B).
Proof.
prep.
unfold nonzeroM, lengthM, emb; cbn [snd]; apply ifzeroF_nonzero;
apply (nP_nz SS U1 U2 og); assumption.
Qed.

Lemma nz_elim :
  forall (A B : Point),
  nonzero (length A B) -> not_equal A B.
Proof.
prep.
intro Heq; subst;
match goal with H : nonzeroM _ |- _ =>
  change (nonzeroM (emb (nP SS U1 U2 og B B))) in H; apply emb_nonzero in H; apply H end;
assert (Hsq := nP_sq SS U1 U2 og B B);
assert (Hd : d2 SS U1 U2 og B B =F= 0) by (first [unfold d2, sqnF; ring | unfold d2, full_angles_theorems.d2, sqnF; ring | unfold d2; cbn; ring | unfd2; ring]);
rewrite Hd in Hsq; destruct (Fmult_integral _ _ Hsq) as [Hz|Hz]; exact Hz.
Qed.

Lemma mid_intro :
  forall (M A B : Point),
  length M A =N= length M B ->
  collinear B M A ->
  not_equal A B ->
  not_equal A M ->
  not_equal B M ->
  midpoint M A B.
Proof.
prep.
use (definition_of_midpoint M A B).
Qed.

Lemma mid_elim_1 :
  forall (M A B : Point),
  midpoint M A B -> not_equal A B -> length M A =N= length M B.
Proof.
prep.
use (midpoint_cong_properties M A B).
Qed.

Lemma mid_elim_2 :
  forall (M A B : Point),
  midpoint M A B -> not_equal A B -> collinear B M A.
Proof.
prep.
assert (Hc : Definitions.collinear M A B) by (apply midpoint_col; assumption); Col.
Qed.

Lemma circ_intro :
  forall (O A B C : Point),
  length O A =N= length O B ->
  length O B =N= length O C ->
  not_collinear A B C ->
  not_equal A O ->
  not_equal B O ->
  not_equal C O ->
  circumcenter O A B C.
Proof.
prep.
use (definition_of_circle O A B C).
Qed.

Lemma circ_elim_1 :
  forall (O A B C : Point),
  circumcenter O A B C ->
  not_collinear A B C ->
  not_equal A O ->
  not_equal B O ->
  not_equal C O ->
  length O A =N= length O B.
Proof.
prep.
use (disassembling_a_circle O A B C).
Qed.

Lemma circ_elim_2 :
  forall (O A B C : Point),
  circumcenter O A B C ->
  not_collinear A B C ->
  not_equal A O ->
  not_equal B O ->
  not_equal C O ->
  length O B =N= length O C.
Proof.
prep.
use (disassembling_a_circle O A B C).
Qed.

Lemma foot_intro :
  forall (X Y U Z : Point),
  collinear X U Z -> perpendicular X Y U Z -> not_equal X Y -> not_equal U Z -> foot X Y U Z.
Proof.
prep.
unfold footT; split; [assumption|split; [assumption|right; assumption]].
Qed.

Lemma foot_elim :
  forall (X Y U Z : Point),
  foot X Y U Z -> not_equal X Y -> not_equal U Z -> collinear X U Z /\ perpendicular X Y U Z.
Proof.
prep.
match goal with Hf : footT _ _ _ _ |- _ => destruct Hf as [? [? [?|?]]] end;
[contradiction|split; assumption].
Qed.

Lemma cyc_intro_1 :
  forall (P A B Q : Point),
  fullAngleLines (direction P A) (direction P B) =A= fullAngleLines (direction Q A) (direction Q B) ->
  not_collinear4 P Q A B ->
  not_collinear A B P ->
  not_equal A Q ->
  not_equal B Q ->
  not_equal P Q ->
  concyclic Q A B P.
Proof.
prep.
use (congruent_angles_are_in_a_cyclic P A B Q); cyc.
Qed.

Lemma cyc_intro_2 :
  forall (O A B C D : Point),
  length O A =N= length O B ->
  length O B =N= length O C ->
  length O C =N= length O D ->
  not_collinear A B C ->
  not_equal A O ->
  not_equal B O ->
  not_equal C O ->
  not_equal D O ->
  concyclic D A B C.
Proof.
prep.
use (definition_of_cyclic O A B C D); cyc.
Qed.

Lemma cyc_elim_1 :
  forall (A B P Q : Point),
  concyclic Q A B P ->
  not_collinear A B P ->
  not_equal A Q ->
  not_equal B Q ->
  not_equal P Q ->
  fullAngleLines (direction P A) (direction P B) =A= fullAngleLines (direction Q A) (direction Q B).
Proof.
prep.
use (arc_determines_internal_angles A B P Q).
Qed.

Lemma cyc_elim_2 :
  forall (A B P Q : Point),
  concyclic Q A B P ->
  not_collinear A B P ->
  not_equal A Q ->
  not_equal B Q ->
  not_equal P Q ->
  fullAngleLines (direction A Q) (direction A P) =A= fullAngleLines (direction B Q) (direction B P).
Proof.
prep.
use (arc_determines_internal_angles A B P Q).
Qed.

Lemma cyc_elim_3 :
  forall (A B P Q : Point),
  concyclic Q A B P ->
  not_collinear A B P ->
  not_equal A Q ->
  not_equal B Q ->
  not_equal P Q ->
  fullAngleLines (direction A B) (direction B Q) =A= fullAngleLines (direction A P) (direction P Q).
Proof.
prep.
use (arc_determines_internal_angles A B P Q).
Qed.

Lemma cyc_elim_4 :
  forall (A B P Q : Point),
  concyclic Q A B P ->
  not_collinear A B P ->
  not_equal A Q ->
  not_equal B Q ->
  not_equal P Q ->
  fullAngleLines (direction A B) (direction A P) =A= fullAngleLines (direction Q B) (direction Q P).
Proof.
prep.
use (arc_determines_internal_angles A B P Q).
Qed.

Lemma cyc_elim_5 :
  forall (X A B C : Point),
  concyclic X A B C ->
  not_equal A B ->
  not_equal A C ->
  not_equal B C ->
  not_collinear A B C.
Proof.
prep.
apply concyclic_ncol with X; assumption.
Qed.

Lemma cyc_elim_6 :
  forall (X A B C : Point),
  concyclic X A B C ->
  not_collinear A B C ->
  not_equal X A ->
  not_equal X B ->
  not_collinear X A B.
Proof.
prep.
apply concyclic_ncol2 with C; assumption.
Qed.

Lemma tri_intro :
  forall (A B C : Point),
  not_collinear A B C -> triangleNdg A B C.
Proof.
prep.
assumption.
Qed.

Lemma tri_elim :
  forall (A B C : Point),
  triangleNdg A B C -> not_collinear A B C.
Proof.
prep.
assumption.
Qed.

Lemma iso_intro :
  forall (X Y Z : Point),
  congruent X Y Y Z -> not_collinear X Y Z -> isoscelesStrict X Y Z.
Proof.
prep.
assumption.
Qed.

Lemma iso_elim :
  forall (X Y Z : Point),
  isoscelesStrict X Y Z -> congruent X Y Y Z.
Proof.
prep.
assumption.
Qed.

Lemma rt_intro :
  forall (X Y Z : Point),
  perpendicular X Y Y Z -> not_equal X Y -> not_equal Y Z -> rightAngle X Y Z.
Proof.
prep.
assumption.
Qed.

Lemma rt_elim :
  forall (X Y Z : Point),
  rightAngle X Y Z -> not_equal X Y -> not_equal Y Z -> perpendicular X Y Y Z.
Proof.
prep.
assumption.
Qed.

Lemma quad_intro :
  forall (X Y Z U : Point),
  not_collinear X Y Z ->
  not_collinear Y Z U ->
  not_collinear Z U X ->
  not_collinear U X Y ->
  quadrilateral X Y Z U.
Proof.
prep.
unfold quadrilateralT; tauto.
Qed.

Lemma quad_elim_1 :
  forall (X Y Z U : Point),
  quadrilateral X Y Z U -> not_collinear X Y Z.
Proof.
prep.
unfold quadrilateralT in *; tauto.
Qed.

Lemma quad_elim_2 :
  forall (X Y Z U : Point),
  quadrilateral X Y Z U -> not_collinear Y Z U.
Proof.
prep.
unfold quadrilateralT in *; tauto.
Qed.

Lemma quad_elim_3 :
  forall (X Y Z U : Point),
  quadrilateral X Y Z U -> not_collinear Z U X.
Proof.
prep.
unfold quadrilateralT in *; tauto.
Qed.

Lemma quad_elim_4 :
  forall (X Y Z U : Point),
  quadrilateral X Y Z U -> not_collinear U X Y.
Proof.
prep.
unfold quadrilateralT in *; tauto.
Qed.

Lemma pgram_intro :
  forall (A B C D : Point),
  parallel A B C D -> parallel A D B C -> not_collinear A B C -> parallelogram A B C D.
Proof.
prep.
unfold parallelogramT in *; tauto.
Qed.

Lemma pgram_elim_1 :
  forall (A B C D : Point),
  parallelogram A B C D -> parallel A B C D.
Proof.
prep.
unfold parallelogramT in *; tauto.
Qed.

Lemma pgram_elim_2 :
  forall (A B C D : Point),
  parallelogram A B C D -> parallel A D B C.
Proof.
prep.
unfold parallelogramT in *; tauto.
Qed.

Lemma rect_intro :
  forall (A B C D : Point),
  parallelogram A B C D -> perpendicular A B B C -> rectangle A B C D.
Proof.
prep.
split; assumption.
Qed.

Lemma rect_elim_1 :
  forall (A B C D : Point),
  rectangle A B C D -> parallelogram A B C D.
Proof.
prep.
unfold rectangleT in *; tauto.
Qed.

Lemma rect_elim_2 :
  forall (A B C D : Point),
  rectangle A B C D -> perpendicular A B B C.
Proof.
prep.
unfold rectangleT in *; tauto.
Qed.

Lemma sq_intro :
  forall (A B C D : Point),
  rectangle A B C D -> congruent A B B C -> square A B C D.
Proof.
prep.
split; assumption.
Qed.

Lemma sq_elim_1 :
  forall (A B C D : Point),
  square A B C D -> rectangle A B C D.
Proof.
prep.
unfold squareT in *; tauto.
Qed.

Lemma sq_elim_2 :
  forall (A B C D : Point),
  square A B C D -> congruent A B B C.
Proof.
prep.
unfold squareT in *; tauto.
Qed.

Lemma bet4_intro :
  forall (X Y Z U : Point),
  between X Y Z -> between X Y U -> between X Z U -> between Y Z U -> between_4 X Y Z U.
Proof.
prep.
split; assumption.
Qed.

Lemma bet4_elim_1 :
  forall (X Y Z U : Point),
  between_4 X Y Z U -> between X Y Z.
Proof.
prep.
assumption.
Qed.

Lemma bet4_elim_2 :
  forall (X Y Z U : Point),
  between_4 X Y Z U -> between X Y U.
Proof.
prep.
match goal with H1 : Definitions.between X Y Z, H2 : Definitions.between Y Z U |- _ =>
  assert (N1 := betS_neq13 X Y Z H1); assert (N2 := betS_neq13 Y Z U H2);
  destruct H1 as [B1 [? ?]]; destruct H2 as [B2 [? ?]] end;
split; [apply outer_transitivity_between with Z; assumption|split; assumption].
Qed.

Lemma bet4_elim_3 :
  forall (X Y Z U : Point),
  between_4 X Y Z U -> between X Z U.
Proof.
prep.
match goal with H1 : Definitions.between X Y Z, H2 : Definitions.between Y Z U |- _ =>
  assert (N1 := betS_neq13 X Y Z H1); assert (N2 := betS_neq13 Y Z U H2);
  destruct H1 as [B1 [? ?]]; destruct H2 as [B2 [? ?]] end;
split; [apply outer_transitivity_between2 with Y; assumption|split; assumption].
Qed.

Lemma bet4_elim_4 :
  forall (X Y Z U : Point),
  between_4 X Y Z U -> between Y Z U.
Proof.
prep.
assumption.
Qed.

Lemma sbet_intro_1 :
  forall (A B C D E F : Point),
  between A B C -> between D E F -> sameBetweenness A B C D E F.
Proof.
prep.
split; intro; assumption.
Qed.

Lemma sbet_intro_2 :
  forall (A B C D E F : Point),
  collinear A B C ->
  collinear D E F ->
  not_between A B C ->
  not_between D E F ->
  not_equal A B ->
  not_equal B C ->
  not_equal D E ->
  not_equal E F ->
  sameBetweenness A B C D E F.
Proof.
prep.
split; intro; contradiction.
Qed.

Lemma sbet_elim_1 :
  forall (A B C D E F : Point),
  sameBetweenness A B C D E F -> between A B C -> collinear D E F -> between D E F.
Proof.
prep.
tauto.
Qed.

Lemma sbet_elim_2 :
  forall (A B C D E F : Point),
  sameBetweenness A B C D E F -> between D E F -> collinear A B C -> between A B C.
Proof.
prep.
tauto.
Qed.

Lemma sbet_elim_3 :
  forall (A B C D E F : Point),
  sameBetweenness A B C D E F ->
  not_between A B C ->
  collinear A B C ->
  not_equal A B ->
  not_equal B C ->
  not_between D E F.
Proof.
prep.
tauto.
Qed.

Lemma sbet_elim_4 :
  forall (A B C D E F : Point),
  sameBetweenness A B C D E F ->
  not_between D E F ->
  collinear D E F ->
  not_equal D E ->
  not_equal E F ->
  not_between A B C.
Proof.
prep.
tauto.
Qed.

Lemma ss_intro :
  forall (X Y P Q : Point),
  sameOrientation P X Y Q X Y -> sameSide X Y P Q.
Proof.
prep.
apply (eqo_ss SS U1 U2 og); assumption.
Qed.

Lemma ss_elim :
  forall (X Y P Q : Point),
  sameSide X Y P Q -> sameOrientation P X Y Q X Y.
Proof.
prep.
apply (ss_eqo SS U1 U2 og); assumption.
Qed.

Lemma os_intro :
  forall (X Y P Q : Point),
  sameOrientation P X Y Q Y X -> oppositeSides X Y P Q.
Proof.
prep.
apply (eqo_os SS U1 U2 og); assumption.
Qed.

Lemma os_elim :
  forall (X Y P Q : Point),
  oppositeSides X Y P Q -> sameOrientation P X Y Q Y X.
Proof.
prep.
apply (os_eqo SS U1 U2 og); assumption.
Qed.

Lemma cgt_intro :
  forall (X Y Z U V W : Point),
  not_collinear X Y Z ->
  congruent X Y U V ->
  congruent Y Z V W ->
  congruent Z X W U ->
  congruentTriangles X Y Z U V W.
Proof.
prep.
unfold gc_congruentTriangles; repeat split; Cong.
Qed.

Lemma cgt_elim_1 :
  forall (U V W X Y Z : Point),
  congruentTriangles U V W X Y Z -> congruent U V X Y.
Proof.
prep.
unfold gc_congruentTriangles in *; tauto.
Qed.

Lemma cgt_elim_2 :
  forall (U V W X Y Z : Point),
  congruentTriangles U V W X Y Z -> congruent U W X Z.
Proof.
prep.
unfold gc_congruentTriangles in *; tauto.
Qed.

Lemma cgt_elim_3 :
  forall (U V W X Y Z : Point),
  congruentTriangles U V W X Y Z -> congruent V W Y Z.
Proof.
prep.
unfold gc_congruentTriangles in *; tauto.
Qed.

Lemma cgd_intro :
  forall (A B C P Q R : Point),
  congruent A B P Q ->
  congruent B C Q R ->
  congruent C A R P ->
  sameOrientation A B C P Q R ->
  congruentTrianglesDirectly A B C P Q R.
Proof.
prep.
unfold congruentTrianglesDirect, gc_congruentTriangles; split; [repeat split; Cong|assumption].
Qed.

Lemma cgd_elim_1 :
  forall (A B C P Q R : Point),
  congruentTrianglesDirectly A B C P Q R -> congruent A B P Q.
Proof.
prep.
match goal with H : congruentTrianglesDirect _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong].
Qed.

Lemma cgd_elim_2 :
  forall (A B C P Q R : Point),
  congruentTrianglesDirectly A B C P Q R -> congruent B C Q R.
Proof.
prep.
match goal with H : congruentTrianglesDirect _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong].
Qed.

Lemma cgd_elim_3 :
  forall (A B C P Q R : Point),
  congruentTrianglesDirectly A B C P Q R -> congruent C A R P.
Proof.
prep.
match goal with H : congruentTrianglesDirect _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong].
Qed.

Lemma cgd_elim_4 :
  forall (A B C P Q R : Point),
  congruentTrianglesDirectly A B C P Q R -> sameOrientation A B C P Q R.
Proof.
prep.
match goal with H : congruentTrianglesDirect _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong].
Qed.

Lemma cgd_elim_5 :
  forall (A B C D E F : Point),
  congruentTrianglesDirectly A B C D E F -> congruentTriangles A B C D E F.
Proof.
prep.
unfold congruentTrianglesDirect in *; tauto.
Qed.

Lemma cgr_intro :
  forall (A B C P Q R : Point),
  congruent A B P Q ->
  congruent B C Q R ->
  congruent C A R P ->
  sameOrientation A B C P R Q ->
  congruentTrianglesOppositely A B C P Q R.
Proof.
prep.
unfold congruentTrianglesReverse, gc_congruentTriangles; split; [repeat split; Cong|assumption].
Qed.

Lemma cgr_elim_1 :
  forall (A B C P Q R : Point),
  congruentTrianglesOppositely A B C P Q R -> congruent A B P Q.
Proof.
prep.
match goal with H : congruentTrianglesReverse _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong].
Qed.

Lemma cgr_elim_2 :
  forall (A B C P Q R : Point),
  congruentTrianglesOppositely A B C P Q R -> congruent B C Q R.
Proof.
prep.
match goal with H : congruentTrianglesReverse _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong].
Qed.

Lemma cgr_elim_3 :
  forall (A B C P Q R : Point),
  congruentTrianglesOppositely A B C P Q R -> congruent C A R P.
Proof.
prep.
match goal with H : congruentTrianglesReverse _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong].
Qed.

Lemma cgr_elim_4 :
  forall (A B C P Q R : Point),
  congruentTrianglesOppositely A B C P Q R -> sameOrientation A B C P R Q.
Proof.
prep.
match goal with H : congruentTrianglesReverse _ _ _ _ _ _ |- _ =>
  destruct H as [[? [? ?]] ?] end; first [assumption | Cong].
Qed.

Lemma sim_intro :
  forall (B A C Q P R : Point),
  ratio (length B A) (length B C) =N= ratio (length Q P) (length Q R) ->
  ratio (length C A) (length C B) =N= ratio (length R P) (length R Q) ->
  not_collinear A B C ->
  not_equal P Q ->
  not_equal P R ->
  not_equal Q R ->
  similarTriangles A B C P Q R.
Proof.
prep.
split; [|assumption]; apply (similar_triangles_theorems.sss_similar SS U1 U2 og);
first [apply (equalRatios_ER SS U1 U2 og); assumption | neq].
Qed.

Lemma sim_elim_1 :
  forall (A B C P Q R : Point),
  similarTriangles A B C P Q R ->
  ratio (length B A) (length B C) =N= ratio (length Q P) (length Q R).
Proof.
prep.
use (similar_ratios SS U1 U2 og A B C P Q R); saturate; bridges SS U1 U2 og; assumption.
Qed.

Lemma sim_elim_2 :
  forall (A B C P Q R : Point),
  similarTriangles A B C P Q R ->
  ratio (length C A) (length C B) =N= ratio (length R P) (length R Q).
Proof.
prep.
match goal with H : gc_similarTriangles A B C P Q R |- _ =>
  assert (Hs := similar_perm_231 _ _ _ _ _ _ (similar_perm_213 _ _ _ _ _ _ H)) end;
assert (Hn : ~ Definitions.collinear A C B)
  by (intro Hc; match goal with Hn : ~ Definitions.collinear A B C |- _ => apply Hn; Col end);
use (similar_ratios SS U1 U2 og A C B P R Q); saturate; bridges SS U1 U2 og; assumption.
Qed.

Lemma sim_elim_3 :
  forall (A B C P Q R : Point),
  similarTriangles A B C P Q R -> not_collinear A B C.
Proof.
prep.
tauto.
Qed.

Lemma simd_intro :
  forall (A B C P Q R : Point),
  similarTriangles A B C P Q R ->
  sameOrientation A B C P Q R ->
  similarTrianglesDirectly A B C P Q R.
Proof.
prep.
split; assumption.
Qed.

Lemma simd_elim_1 :
  forall (A B C P Q R : Point),
  similarTrianglesDirectly A B C P Q R -> similarTriangles A B C P Q R.
Proof.
prep.
match goal with Hs : similarTrianglesDirect _ _ _ _ _ _ |- _ => destruct Hs as [Hs Ho] end;
split; [assumption|eapply sameclock_ncoll_0; eassumption].
Qed.

Lemma simd_elim_2 :
  forall (A B C P Q R : Point),
  similarTrianglesDirectly A B C P Q R -> sameOrientation A B C P Q R.
Proof.
prep.
unfold similarTrianglesDirect in *; tauto.
Qed.

Lemma simr_intro :
  forall (A B C P Q R : Point),
  similarTriangles A B C P Q R ->
  sameOrientation A B C P R Q ->
  similarTrianglesOppositely A B C P Q R.
Proof.
prep.
split; assumption.
Qed.

Lemma simr_elim_1 :
  forall (A B C P Q R : Point),
  similarTrianglesOppositely A B C P Q R -> similarTriangles A B C P Q R.
Proof.
prep.
match goal with Hs : similarTrianglesReverse _ _ _ _ _ _ |- _ => destruct Hs as [Hs Ho] end;
split; [assumption|eapply sameclock_ncoll_0; eassumption].
Qed.

Lemma simr_elim_2 :
  forall (A B C P Q R : Point),
  similarTrianglesOppositely A B C P Q R -> sameOrientation A B C P R Q.
Proof.
prep.
unfold similarTrianglesReverse in *; tauto.
Qed.

Lemma harm_intro_1 :
  forall (A B C D : Point),
  between A C B ->
  collinear A B D ->
  not_equal C D ->
  not_equal D B ->
  ratio (length A C) (length C B) =N= ratio (length A D) (length D B) ->
  harmonic A B C D.
Proof.
prep.
destruct (eq_dec_points A D) as [|HAD];
[subst; exfalso;
 match goal with Hr : eqMN (ratioM _ _) (ratioM _ _) |- _ =>
   destruct Hr as [_ Hr0]; rewrite 2 ratio_snd in Hr0;
   repeat match type of Hr0 with
     | context[snd (lengthM (pt ?X) (pt ?X))] => rewrite (len_snd1 X) in Hr0
     | context[snd (lengthM (pt ?X) (pt ?Y))] => rewrite (len_snd0 X Y) in Hr0 by neq end;
   apply oneF_neq0; nsatz end|];
bridges SS U1 U2 og;
match goal with Hr : equalRatios _ _ _ _ _ _ _ _ |- _ =>
  rewrite (equalRatios_ER SS U1 U2 og) in Hr; destruct Hr as [_ [_ Hr]] end;
assert (HAB : ~ full_angles_theorems.d2 SS U1 U2 og A B =F= 0) by d2nz;
assert (HCD : ~ full_angles_theorems.d2 SS U1 U2 og C D =F= 0) by d2nz;
match goal with Hb : Definitions.between _ _ _ |- _ =>
  let Hbb := fresh in assert (Hbb := Hb); destruct Hbb as [Hbb _]; apply bet_col in Hbb end;
assert (Cab : Definitions.collinear A B C /\ Definitions.collinear A B D)
  by (split; Col);
destruct Cab as [Cab1 Cab2];
unfold harmonicT; do 6 (split; [neq|]); split; [assumption|split; [assumption|]];
coords; unfold full_angles_theorems.d2, sqnF in *; assert (NU := neq20);
assert (C1 : ((cx C - cx A) * (cy B - cy D) - (cy C - cy A) * (cx B - cx D)) =F= 0) by (apply (cancelF _ _ HAB); nsatz);
assert (C2 : ((cx D - cx A) * (cy B - cy C) - (cy D - cy A) * (cx B - cx C)) =F= 0) by (apply (cancelF _ _ HAB); nsatz);
assert (C3 : ((cx C - cx D) * (cy B - cy A) - (cy C - cy D) * (cx B - cx A)) =F= 0) by (apply (cancelF _ _ HAB); nsatz);
match goal with |- ?e =F= 0 =>
  assert (Hm : (((cx C - cx A) * (cx B - cx D) + (cy C - cy A) * (cy B - cy D)) -
                ((cx D - cx A) * (cx B - cx C) + (cy D - cy A) * (cy B - cy C))) * e =F= 0)
    by nsatz end;
apply Fmult_integral in Hm; destruct Hm as [Hm|Hm]; [exfalso|exact Hm];
apply (mulF_neq0 _ _ HCD HAB); nsatz.
Qed.

Lemma harm_intro_2 :
  forall (A B C D : Point),
  between A D B ->
  collinear A B C ->
  not_equal C D ->
  not_equal C B ->
  ratio (length A C) (length C B) =N= ratio (length A D) (length D B) ->
  harmonic A B C D.
Proof.
prep.
destruct (eq_dec_points A C) as [|HAC];
[subst; exfalso;
 match goal with Hr : eqMN (ratioM _ _) (ratioM _ _) |- _ =>
   destruct Hr as [_ Hr0]; rewrite 2 ratio_snd in Hr0;
   repeat match type of Hr0 with
     | context[snd (lengthM (pt ?X) (pt ?X))] => rewrite (len_snd1 X) in Hr0
     | context[snd (lengthM (pt ?X) (pt ?Y))] => rewrite (len_snd0 X Y) in Hr0 by neq end;
   apply oneF_neq0; nsatz end|];
bridges SS U1 U2 og;
match goal with Hr : equalRatios _ _ _ _ _ _ _ _ |- _ =>
  rewrite (equalRatios_ER SS U1 U2 og) in Hr; destruct Hr as [_ [_ Hr]] end;
assert (HAB : ~ full_angles_theorems.d2 SS U1 U2 og A B =F= 0) by d2nz;
assert (HCD : ~ full_angles_theorems.d2 SS U1 U2 og C D =F= 0) by d2nz;
match goal with Hb : Definitions.between _ _ _ |- _ =>
  let Hbb := fresh in assert (Hbb := Hb); destruct Hbb as [Hbb _]; apply bet_col in Hbb end;
assert (Cab : Definitions.collinear A B C /\ Definitions.collinear A B D)
  by (split; Col);
destruct Cab as [Cab1 Cab2];
unfold harmonicT; do 6 (split; [neq|]); split; [assumption|split; [assumption|]];
coords; unfold full_angles_theorems.d2, sqnF in *; assert (NU := neq20);
assert (C1 : ((cx C - cx A) * (cy B - cy D) - (cy C - cy A) * (cx B - cx D)) =F= 0) by (apply (cancelF _ _ HAB); nsatz);
assert (C2 : ((cx D - cx A) * (cy B - cy C) - (cy D - cy A) * (cx B - cx C)) =F= 0) by (apply (cancelF _ _ HAB); nsatz);
assert (C3 : ((cx C - cx D) * (cy B - cy A) - (cy C - cy D) * (cx B - cx A)) =F= 0) by (apply (cancelF _ _ HAB); nsatz);
match goal with |- ?e =F= 0 =>
  assert (Hm : (((cx C - cx A) * (cx B - cx D) + (cy C - cy A) * (cy B - cy D)) -
                ((cx D - cx A) * (cx B - cx C) + (cy D - cy A) * (cy B - cy C))) * e =F= 0)
    by nsatz end;
apply Fmult_integral in Hm; destruct Hm as [Hm|Hm]; [exfalso|exact Hm];
apply (mulF_neq0 _ _ HCD HAB); nsatz.
Qed.

Lemma harm_elim_1 :
  forall (A B C D : Point),
  harmonic A B C D -> ratio (length A C) (length C B) =N= ratio (length A D) (length D B).
Proof.
prep.
unfold harmonicT in *; saturate;
rewrite (ratio_equalRatios SS U1 U2 og A C C B A D D B) by neq;
rewrite (equalRatios_ER SS U1 U2 og); unfold ER; split; [neq|split; [neq|]];
assert (HAB : ~ full_angles_theorems.d2 SS U1 U2 og A B =F= 0) by d2nz;
coords; unfold full_angles_theorems.d2, sqnF in *;
assert (C1 : ((cx C - cx A) * (cy B - cy D) - (cy C - cy A) * (cx B - cx D)) =F= 0) by (apply (cancelF _ _ HAB); nsatz);
assert (C2 : ((cx D - cx A) * (cy B - cy C) - (cy D - cy A) * (cx B - cx C)) =F= 0) by (apply (cancelF _ _ HAB); nsatz);
nsatz.
Qed.

Lemma harm_elim_2 :
  forall (A B C D : Point),
  harmonic A B C D -> collinear A B C.
Proof.
prep.
unfold harmonicT in *; saturate; assumption.
Qed.

Lemma harm_elim_3 :
  forall (A B C D : Point),
  harmonic A B C D -> collinear A B D.
Proof.
prep.
unfold harmonicT in *; saturate; assumption.
Qed.


End ADGlib_plane_definitions_GeoCoq.
