(** * The tactic [point_prepare], used at the start of the proofs in the model of points

    It introduces the variables and the hypotheses of an axiom and unfolds
    the interpretation of the symbols in the model of points
    ([ADGlib_point_model.v]), so that the goal is stated with the predicates
    of GeoCoq on the points of the Tarski space, as after
    [prepare] in the model of the Euclidean plane ([ADGlib_tactics.v]). *)

Require Export GeoCoq.Main.main.
Require Export GeoCoq.Main.Annexes.line_angles_ratios.
Require Export ADGlib.ADGlib_model.
Require Export ADGlib.ADGlib_point_model.
Require Import ADGlib.ADGlib_signature.

Ltac point_prepare M :=
  intros; unfold M in *;
  cbn [ADGlib_point_model ADGlib_signature.Point ADGlib_signature.not_equal ADGlib_signature.collinear
       ADGlib_signature.not_collinear ADGlib_signature.between ADGlib_signature.not_between
       ADGlib_signature.betweenNonStrict ADGlib_signature.triangleNdg ADGlib_signature.isoscelesStrict
       ADGlib_signature.rightAngle ADGlib_signature.midpoint ADGlib_signature.not_collinear4
       ADGlib_signature.congruent ADGlib_signature.parallel ADGlib_signature.perpendicular
       ADGlib_signature.not_parallel ADGlib_signature.not_perpendicular ADGlib_signature.foot
       ADGlib_signature.concyclic ADGlib_signature.circumcenter ADGlib_signature.between_4
       ADGlib_signature.quadrilateral ADGlib_signature.parallelogram ADGlib_signature.rectangle
       ADGlib_signature.square ADGlib_signature.oppositeSides ADGlib_signature.sameSide
       ADGlib_signature.not_opposite_sides ADGlib_signature.similarTrianglesDirectly
       ADGlib_signature.similarTrianglesOppositely ADGlib_signature.congruentTrianglesDirectly
       ADGlib_signature.congruentTrianglesOppositely ADGlib_signature.similarTriangles
       ADGlib_signature.sameOrientation ADGlib_signature.sameBetweenness
       ADGlib_signature.sameAngleType ADGlib_signature.congruentTriangles
       ADGlib_signature.eqP] in *.

(** A generic proof attempt, for the axioms whose tactic in the model of the
    Euclidean plane uses lemmas on coordinates. *)
Ltac point_auto :=
  first [ solve [ assumption ] | solve [ tauto ] | solve [ finish ] | solve [ ColR ]
        | solve [ eauto ] | solve [ intuition ]
        | solve [ unfold quadrilateralT, parallelogramT, rectangleT, squareT, footT,
                         notAllCollinear4, notAllCollinear in *;
                  spliter; repeat split; first [ finish | ColR | intro; subst; finish ] ]
        | solve [ assert_diffs; finish ] ].
