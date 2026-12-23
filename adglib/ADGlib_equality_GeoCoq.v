(** * The axioms of equality hold in the model of ADGlib in GeoCoq *)

Require Import GeoCoq.Main.main.
Require Import ADGlib.ADGlib_field.
Require Import ADGlib.ADGlib_model.
Require ADGlib.ADGlib_signature.
From Stdlib Require Import Morphisms Setoid.

Section ADGlib_equality_GeoCoq.

Context {Tn   : Tarski_neutral}
        {TnEQD: Tarski_neutral_dec Tn}
        {TL2D : Tarski_lower_2D Tn}
        {T2D  : Tarski_2D TnEQD TL2D}.
Context {TE   : Tarski_euclidean TnEQD TL2D}.

Variable SS U1 U2 : Tpoint.
Variable og : Cs O coordinates_with_functions.E SS U1 U2.

#[local] Existing Instance ADGlib_model.

Lemma ADGlib_equality_GeoCoq : @ADGlib_signature.ADGlib_equality (ADGlib_model SS U1 U2 og).
Proof.
constructor; simpl; try typeclasses eauto.
all: intros;
  first [ eapply lift3_morphism; eassumption
        | eapply lift4_morphism; eassumption
        | eapply lift6_morphism; eassumption
        | idtac ].
all: repeat match goal with H : ?R ?x ?y |- _ =>
       match R with eqF2 => idtac | eqML => idtac | eqProj => idtac | eqMN => idtac end;
       rewrite H in *; clear H end.
all: first [ reflexivity | assumption ].
Qed.

End ADGlib_equality_GeoCoq.
