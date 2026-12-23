(** * A model of the points of ADGlib in any Tarski space

    The axioms of the neutral classes ([ADGlib_neutral], [ADGlib_neutral_2D],
    and the axioms on points of [ADGlib_euclidean]) speak only of points and
    of the predicates on points.  They are proved in this model, built from a
    neutral Tarski space of any dimension (no parallel postulate, no upper
    dimension axiom): a point is a point of the space and the predicates are
    those of GeoCoq (with [GeoCoq.Main.Annexes.line_angles_ratios]), which
    depend only on [Tarski_neutral].

    The other sorts (directions, angles, numbers and vectors) need the
    parallel postulate (and, for directed angles, a plane); they are not
    used by these classes and are interpreted by a single element, and the
    predicates which need them ([harmonic], [congruent_directed_angles],
    [same_ratio]) by [False].  The predicates on points are interpreted
    as in the model of the Euclidean plane ([ADGlib_model.v]), whose
    auxiliary definitions ([footT], [parallelogramT], ...) depend only on
    [Tarski_neutral]. *)

Require Import GeoCoq.Main.main.
Require Import GeoCoq.Main.Annexes.line_angles_ratios.
Require Import ADGlib.ADGlib_model.
Require ADGlib.ADGlib_signature.
From Stdlib Require Import Morphisms Setoid.

Section ADGlib_point_model.

Context {Tn : Tarski_neutral}.

Definition ADGlib_point_model : ADGlib_signature.ADGlib_signature := {|
  ADGlib_signature.Point := Tpoint; ADGlib_signature.Dir := unit; ADGlib_signature.Angle := unit;
  ADGlib_signature.Num := unit; ADGlib_signature.Vec := unit;
  ADGlib_signature.eqP := eq; ADGlib_signature.eqD := fun _ _ => True;
  ADGlib_signature.eqA := fun _ _ => True; ADGlib_signature.eqN := fun _ _ => True;
  ADGlib_signature.eqV := fun _ _ => True;
  ADGlib_signature.direction := fun _ _ => tt;
  ADGlib_signature.fullAngleLines := fun _ _ => tt;
  ADGlib_signature.fullAngle := fun _ _ _ _ => tt;
  ADGlib_signature.plus := fun _ _ => tt;
  ADGlib_signature.inverse := fun _ => tt;
  ADGlib_signature.deg_0 := tt;
  ADGlib_signature.deg_90 := tt;
  ADGlib_signature.length := fun _ _ => tt;
  ADGlib_signature.ratio := fun _ _ => tt;
  ADGlib_signature.times := fun _ _ => tt;
  ADGlib_signature.reciprocal := fun _ => tt;
  ADGlib_signature.negate := fun _ => tt;
  ADGlib_signature.one := tt;
  ADGlib_signature.r_1_1 := tt;
  ADGlib_signature.r_1_2 := tt;
  ADGlib_signature.r_2_1 := tt;
  ADGlib_signature.r_1_4 := tt;
  ADGlib_signature.r_4_1 := tt;
  ADGlib_signature.signedRatio := fun _ _ _ _ => tt;
  ADGlib_signature.signedAreaTriangle := fun _ _ _ => tt;
  ADGlib_signature.vec := fun _ _ => tt;
  ADGlib_signature.vplus := fun _ _ => tt;
  ADGlib_signature.vzero := tt;
  ADGlib_signature.not_equal := fun A B => A <> B;
  ADGlib_signature.nonzero := fun _ => True;
  ADGlib_signature.collinear := collinear;
  ADGlib_signature.not_collinear := fun A B C => ~ collinear A B C;
  ADGlib_signature.between := between;
  ADGlib_signature.not_between := fun A B C => ~ between A B C;
  ADGlib_signature.betweenNonStrict := betweenNonStrict;
  ADGlib_signature.triangleNdg := fun A B C => ~ collinear A B C;
  ADGlib_signature.isoscelesStrict := fun X Y Z => congruent X Y Y Z;
  ADGlib_signature.rightAngle := fun X Y Z => perpendicular X Y Y Z;
  ADGlib_signature.midpoint := midpoint;
  ADGlib_signature.not_collinear4 := notAllCollinear4;
  ADGlib_signature.congruent := congruent;
  ADGlib_signature.parallel := parallel;
  ADGlib_signature.perpendicular := perpendicular;
  ADGlib_signature.not_parallel := fun A B C D => ~ parallel A B C D;
  ADGlib_signature.not_perpendicular := fun A B C D => ~ perpendicular A B C D;
  ADGlib_signature.foot := footT;
  ADGlib_signature.concyclic := Definitions.concyclic;
  ADGlib_signature.circumcenter := circumcenter;
  ADGlib_signature.between_4 := fun X Y Z U => between X Y Z /\ between Y Z U;
  ADGlib_signature.harmonic := fun _ _ _ _ => False;
  ADGlib_signature.quadrilateral := quadrilateralT;
  ADGlib_signature.parallelogram := parallelogramT;
  ADGlib_signature.rectangle := rectangleT;
  ADGlib_signature.square := squareT;
  ADGlib_signature.oppositeSides := oppositeSides;
  ADGlib_signature.sameSide := sameSide;
  ADGlib_signature.not_opposite_sides := fun A B C D => ~ oppositeSides A B C D;
  ADGlib_signature.similarTrianglesDirectly := similarTrianglesDirect;
  ADGlib_signature.similarTrianglesOppositely := similarTrianglesReverse;
  ADGlib_signature.congruentTrianglesDirectly := congruentTrianglesDirect;
  ADGlib_signature.congruentTrianglesOppositely := congruentTrianglesReverse;
  ADGlib_signature.similarTriangles := fun A B C P Q R => similarTriangles A B C P Q R /\ ~ collinear A B C;
  ADGlib_signature.sameOrientation := sameOrientation;
  ADGlib_signature.sameBetweenness := fun A B C D E F => between A B C <-> between D E F;
  ADGlib_signature.sameAngleType := sameRelativePosition;
  ADGlib_signature.congruentTriangles := congruentTriangles;
  ADGlib_signature.congruent_directed_angles := fun _ _ _ _ _ _ _ _ => False;
  ADGlib_signature.same_ratio := fun _ _ _ _ _ _ _ _ => False
|}.

Lemma unit_rel_equivalence : Equivalence (fun _ _ : unit => True).
Proof. split; intro; intros; exact I. Qed.

Lemma ADGlib_point_equality : @ADGlib_signature.ADGlib_equality ADGlib_point_model.
Proof.
constructor; cbn.
all: try apply eq_equivalence; try apply unit_rel_equivalence.
all: intros; repeat match goal with H : @eq Tpoint _ _ |- _ => subst end; try first [exact I | assumption].
all: exact tt.
Qed.

End ADGlib_point_model.
