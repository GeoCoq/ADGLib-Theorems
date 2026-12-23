(** * Tactics for the proofs of the axioms of ADGlib in the model of GeoCoq

    [prepare M SS U1 U2 og] introduces the variables of an axiom, replaces
    the points of the model by points of the Tarski plane, unfolds the
    interpretation of the symbols, and rewrites the equations between terms
    into the predicates of GeoCoq when the points are distinct
    ([ADGlib_bridges.v]). *)

Require Export GeoCoq.Main.main.
Require Export GeoCoq.Main.Annexes.full_angles_coordinates.
Require Export GeoCoq.Main.Annexes.ordered_field_coordinates.
Require Export GeoCoq.Main.Annexes.line_angles_ratios.
Require Export GeoCoq.Main.Annexes.full_angles.
Require Export GeoCoq.Main.Annexes.full_angles_theorems.
Require Export GeoCoq.Main.Annexes.ratios.
Require Export GeoCoq.Main.Annexes.orientation_coordinates.
Require Export GeoCoq.Main.Annexes.triangle_circle_theorems.
Require Export GeoCoq.Main.Annexes.similar_triangles_theorems.
Require Export GeoCoq.Main.Annexes.full_angles_ratios_properties.
Require Export GeoCoq.Main.Annexes.more_full_angles_theorems.
Require Export ADGlib.ADGlib_field.
Require Export ADGlib.ADGlib_model.
Require Export ADGlib.ADGlib_bridges.
Require Export ADGlib.ADGlib_equality_GeoCoq.
Require Export ADGlib.ADGlib_algebra.
From Stdlib Require Export NsatzTactic Ring Field Morphisms Setoid.

(** A disequality from the context. *)
Ltac neq := solve [ assumption | apply not_eq_sym; assumption
                  | intro; subst; contradiction
                  | intro; subst; auto ].

Ltac get_points SS U1 U2 og :=
  repeat match goal with
    | p : ADGlib.ADGlib_signature.Point |- _ =>
        lazymatch goal with
          | _ : atM SS U1 U2 og _ p |- _ => fail
          | _ => let A := fresh "A" in
                 destruct (at_exists SS U1 U2 og p) as [A ?]
        end
  end.

Ltac subst_points SS U1 U2 og :=
  repeat match goal with
    | H : atM SS U1 U2 og ?A ?p |- _ =>
        unfold atM in H; symmetry in H;
        repeat match goal with
          | H' : context[p] |- _ =>
              match H' with H => fail 1 | _ => rewrite H in H' end
        end;
        try rewrite H; clear H; try (clear p; rename A into p)
  end.

(** Rewrite the equations between terms into predicates. *)
Ltac bridges SS U1 U2 og :=
  repeat (rewrite ?lift3_pt, ?lift4_pt, ?lift6_pt, ?pt_neq_iff, ?pt_eq_iff, ?onM_pt,
                  ?length_congruent, ?midM_pt in *);
  repeat match goal with
    | Hb : eqProj (dirnM (lineM (pt _ _ _ _ ?A) (pt _ _ _ _ ?B)))
                 (dirnM (lineM (pt _ _ _ _ ?C) (pt _ _ _ _ ?D))) |- _ =>
        rewrite (dirn_parallel SS U1 U2 og A B C D) in Hb by neq
    | |- eqProj (dirnM (lineM (pt _ _ _ _ ?A) (pt _ _ _ _ ?B)))
                (dirnM (lineM (pt _ _ _ _ ?C) (pt _ _ _ _ ?D))) =>
        rewrite (dirn_parallel SS U1 U2 og A B C D) by neq
    | Hb : eqProj (dirnM (lineM (pt _ _ _ _ ?A) (pt _ _ _ _ ?B)))
                 (rotM (dirnM (lineM (pt _ _ _ _ ?C) (pt _ _ _ _ ?D)))) |- _ =>
        rewrite (dirn_perpendicular SS U1 U2 og A B C D) in Hb by neq
    | |- eqProj (dirnM (lineM (pt _ _ _ _ ?A) (pt _ _ _ _ ?B)))
                (rotM (dirnM (lineM (pt _ _ _ _ ?C) (pt _ _ _ _ ?D)))) =>
        rewrite (dirn_perpendicular SS U1 U2 og A B C D) by neq
    | Hb : eqProj (falM (dirnM (lineM (pt _ _ _ _ ?A) (pt _ _ _ _ ?B)))
                       (dirnM (lineM (pt _ _ _ _ ?C) (pt _ _ _ _ ?D)))) deg90M |- _ =>
        rewrite fal_deg90_rot_M, (dirn_perpendicular SS U1 U2 og A B C D) in Hb by neq
    | |- eqProj (falM (dirnM (lineM (pt _ _ _ _ ?A) (pt _ _ _ _ ?B)))
                      (dirnM (lineM (pt _ _ _ _ ?C) (pt _ _ _ _ ?D)))) deg90M =>
        rewrite fal_deg90_rot_M, (dirn_perpendicular SS U1 U2 og A B C D) by neq
    | Hb : eqProj (falM (dirnM (lineM (pt _ _ _ _ ?A) (pt _ _ _ _ ?B)))
                       (dirnM (lineM (pt _ _ _ _ ?C) (pt _ _ _ _ ?D))))
                 (falM (dirnM (lineM (pt _ _ _ _ ?E) (pt _ _ _ _ ?F)))
                       (dirnM (lineM (pt _ _ _ _ ?G) (pt _ _ _ _ ?H)))) |- _ =>
        rewrite (fal_equalLineAngles SS U1 U2 og A B C D E F G H) in Hb by neq
    | |- eqProj (falM (dirnM (lineM (pt _ _ _ _ ?A) (pt _ _ _ _ ?B)))
                      (dirnM (lineM (pt _ _ _ _ ?C) (pt _ _ _ _ ?D))))
                (falM (dirnM (lineM (pt _ _ _ _ ?E) (pt _ _ _ _ ?F)))
                      (dirnM (lineM (pt _ _ _ _ ?G) (pt _ _ _ _ ?H)))) =>
        rewrite (fal_equalLineAngles SS U1 U2 og A B C D E F G H) by neq
    | Hb : eqMN (ratioM (lengthM (pt _ _ _ _ ?A) (pt _ _ _ _ ?B))
                       (lengthM (pt _ _ _ _ ?C) (pt _ _ _ _ ?D)))
               (ratioM (lengthM (pt _ _ _ _ ?E) (pt _ _ _ _ ?F))
                       (lengthM (pt _ _ _ _ ?G) (pt _ _ _ _ ?H))) |- _ =>
        rewrite (ratio_equalRatios SS U1 U2 og A B C D E F G H) in Hb by neq
    | |- eqMN (ratioM (lengthM (pt _ _ _ _ ?A) (pt _ _ _ _ ?B))
                      (lengthM (pt _ _ _ _ ?C) (pt _ _ _ _ ?D)))
              (ratioM (lengthM (pt _ _ _ _ ?E) (pt _ _ _ _ ?F))
                      (lengthM (pt _ _ _ _ ?G) (pt _ _ _ _ ?H))) =>
        rewrite (ratio_equalRatios SS U1 U2 og A B C D E F G H) by neq
  end.

Ltac add_neq A B :=
  lazymatch goal with
    | _ : A <> B |- _ => idtac
    | _ : B <> A |- _ => idtac
    | _ => assert (A <> B) by (intro; subst; auto with col)
  end.

(** The points of a non-collinear triple are distinct. *)
Ltac saturate :=
  repeat match goal with
    | H : _ /\ _ |- _ => destruct H
  end;
  repeat match goal with
    | H : Definitions.between ?A ?B ?C |- _ =>
        lazymatch goal with
          | _ : A <> B, _ : B <> C, _ : A <> C |- _ => fail
          | _ => let H' := fresh in assert (H' := H); destruct H' as [_ [? ?]];
                 assert (A <> C) by (intro; subst; destruct H as [?Hb [?Hn _]];
                                     apply Hn, between_identity, Hb)
        end
  end;
  repeat match goal with
    | H : ~ Definitions.collinear ?A ?B ?C |- _ =>
        lazymatch goal with
          | _ : A <> B, _ : A <> C, _ : B <> C |- _ => fail
          | _ => add_neq A B; add_neq A C; add_neq B C
        end
  end.

Ltac add_par_neqs :=
  repeat match goal with
    | H : Definitions.parallel ?A ?B ?C ?D |- _ =>
        lazymatch goal with
          | _ : A <> B, _ : C <> D |- _ => fail
          | _ => let H1 := fresh in let H2 := fresh in
                 assert (H1 := par_neq1 A B C D H); assert (H2 := par_neq2 A B C D H)
        end
    | H : Definitions.perpendicular ?A ?B ?C ?D |- _ =>
        lazymatch goal with
          | _ : A <> B, _ : C <> D |- _ => fail
          | _ => let H1 := fresh in destruct (perp_distinct A B C D H) as [? ?]
        end
  end.

Ltac prepare M SS U1 U2 og :=
  intros; get_points SS U1 U2 og; unfold M in *; simpl in *;
  subst_points SS U1 U2 og;
  repeat (rewrite ?lift3_pt, ?lift4_pt, ?lift6_pt, ?pt_neq_iff, ?pt_eq_iff, ?onM_pt in * );
  saturate; add_par_neqs; bridges SS U1 U2 og; saturate; add_par_neqs; bridges SS U1 U2 og.

(** Close a goal [concyclic A B C D] from a permutation in the context. *)
Ltac cyc_n n :=
  match n with
    | O => assumption
    | S ?m => first [ assumption
                    | apply GeoCoq.Main.Annexes.circles.concyclic_perm_6; cyc_n m
                    | apply GeoCoq.Main.Annexes.circles.concyclic_perm_2; cyc_n m
                    | apply GeoCoq.Main.Annexes.circles.concyclic_perm_1; cyc_n m ]
  end.
Ltac cyc := solve [cyc_n 6].

Ltac circ_n n :=
  match n with
    | O => assumption
    | S ?m => first [ assumption
                    | apply GeoCoq.Main.Highschool.circumcenter.is_circumcenter_perm_2; circ_n m
                    | apply GeoCoq.Main.Highschool.circumcenter.is_circumcenter_perm_1; circ_n m ]
  end.
Ltac circ := solve [circ_n 3].

(** Use a lemma applied to its points: prove its hypotheses from the
    context, then add its conclusions to the context. *)
Ltac side := first [ assumption | neq | solve [Col] | cyc | circ | solve [Cong] ].

Ltac use L :=
  let H := fresh "U" in
  pose proof L as H;
  repeat match type of H with
    | ?P -> _ =>
        let Hp := fresh "Up" in
        assert (Hp : P) by (unfold notAllCollinear4, notAllCollinear in *;
                            cbn in *; side);
        specialize (H Hp); clear Hp
  end;
  repeat match type of H with
    | _ /\ _ => let H1 := fresh "U" in destruct H as [H1 H]
  end;
  try assumption.

Notation g_circumcenter := circumcenter (only parsing).
