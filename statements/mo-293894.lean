import Mathlib

/-!
# MathOverflow 293894: About cartesian closed categories of models of a cartesian theory

Source: https://mathoverflow.net/questions/293894
Credit: @YevhenDiachenko0

The post recalls that if `T` is a commutative algebraic theory then its category of models
`Mod(T)` is cartesian closed, and asks (first question) for the converse: if `Mod(T)` is
cartesian closed, must `T` be commutative? Commutativity is defined for algebraic (Lawvere)
theories, so we state the converse for them: `T` is a small category with finite products and an
object `x` such that every object is isomorphic to a finite power `x^n`; `Mod(T)` is the full
subcategory of functors `T ⥤ Type` preserving finite products (the models of an algebraic theory);
"cartesian closed" means `Mod(T)` admits a cartesian monoidal structure that is monoidal closed;
`T` is commutative when every `n`-ary operation `f` and `m`-ary operation `g` commute:
`f(g(x₁₁,…,x₁ₘ),…,g(xₙ₁,…,xₙₘ)) = g(f(x₁₁,…,xₙ₁),…,f(x₁ₘ,…,xₙₘ))`, as morphisms `x^(n×m) ⟶ x`.
-/

namespace OMA.S_mo_293894

open CategoryTheory Limits

/-- Models of a theory `T`: finite-product-preserving functors `T ⥤ Type`. -/
abbrev Models (T : Type) [SmallCategory T] : Type 1 :=
  ObjectProperty.FullSubcategory (fun F : T ⥤ Type => PreservesFiniteProducts F)

/-- All operations of the algebraic theory `(T, x)` commute with each other. -/
def IsCommutative (T : Type) [SmallCategory T] [HasFiniteProducts T] (x : T) : Prop :=
  ∀ (n m : ℕ) (f : (∏ᶜ fun _ : Fin n => x) ⟶ x) (g : (∏ᶜ fun _ : Fin m => x) ⟶ x),
    Pi.lift (fun i : Fin n =>
        Pi.lift (fun j : Fin m => Pi.π (fun _ : Fin n × Fin m => x) (i, j)) ≫ g) ≫ f =
      Pi.lift (fun j : Fin m =>
        Pi.lift (fun i : Fin n => Pi.π (fun _ : Fin n × Fin m => x) (i, j)) ≫ f) ≫ g

theorem main : ∀ (T : Type) [SmallCategory T] [HasFiniteProducts T] (x : T),
    (∀ X : T, ∃ n : ℕ, Nonempty (X ≅ ∏ᶜ fun _ : Fin n => x)) →
    (∃ _ : CartesianMonoidalCategory (Models T), Nonempty (MonoidalClosed (Models T))) →
    IsCommutative T x := by
  sorry

end OMA.S_mo_293894
