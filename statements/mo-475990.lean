import Mathlib

/-!
# Conduché fibrations

Source: https://mathoverflow.net/questions/475990 (Siya, 29 July 2024)
Credit: @sobrien032

Question. “A functor $p \colon E \to B$ between small categories is exponential as an object
of $\mathbf{Cat}/B$ if and only if it is a Conduché fibration.”

`main` states this equivalence for all small categories `E` and `B` and all functors `p`.

* `Cat.{u,u}` is the ordinary category of small categories in universe `u`, with functors
  as morphisms. `Over B` is its slice over `B`, with strictly commuting triangles as arrows.
* `prod.functor.flip.obj (Over.mk p.toCatHom)` is product on the right by the slice object
  `p`. Its `IsLeftAdjoint` predicate asserts the existence of a right adjoint.
* “Conduché fibration” uses the sense of Conduché functor referenced in the question.
  For each composable pair `f, g` in the base and each arrow `k` above `f ≫ g`, the
  category of factorizations of `k` above `f, g` is nonempty and connected. The endpoints
  use Mathlib's strict fibers `p.Fiber`. Lying over an arrow uses `Functor.IsHomLift`,
  which accounts for equality of endpoints. A morphism of factorizations is a middle
  arrow over the identity satisfying the two triangle equations. `Relation.EqvGen` gives
  the finite zigzags of these morphisms in either direction. The quantification includes
  identity arrows and empty categories.
* The final question about exponentiability in Cat is a question about the proof method.
  The supplied definition and Naïm Camille Favier's clarification identify
  exponentiability of the morphism in Cat with the slice condition already stated here.
  The references and surrounding motivation give context for the theorem.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_475990

universe u

/-- A morphism of the total category that lies over a specified base morphism. -/
abbrev Lift {B E : Cat.{u,u}} (p : E ⥤ B) {b c : B} (f : b ⟶ c)
    (x : p.Fiber b) (y : p.Fiber c) :=
  { k : x.val ⟶ y.val // p.IsHomLift f k }

/-- A lift of a base factorization with a prescribed composite upstairs. -/
structure Factorization {B E : Cat.{u,u}} (p : E ⥤ B) {a b c : B}
    (f : a ⟶ b) (g : b ⟶ c) {x : p.Fiber a} {z : p.Fiber c}
    (k : Lift p (f ≫ g) x z) where
  mid : p.Fiber b
  left : Lift p f x mid
  right : Lift p g mid z
  fac : left.val ≫ right.val = k.val

/-- An arrow between factorizations is vertical and commutes with both factors. -/
def Factorization.Step {B E : Cat.{u,u}} {p : E ⥤ B} {a b c : B}
    {f : a ⟶ b} {g : b ⟶ c} {x : p.Fiber a} {z : p.Fiber c}
    {k : Lift p (f ≫ g) x z} (A D : Factorization p f g k) : Prop :=
  ∃ t : Lift p (𝟙 b) A.mid D.mid,
    A.left.val ≫ t.val = D.left.val ∧ t.val ≫ D.right.val = A.right.val

/-- Each category of lifted factorizations is inhabited and connected. -/
def IsConduche {B E : Cat.{u,u}} (p : E ⥤ B) : Prop :=
  ∀ {a b c : B} (f : a ⟶ b) (g : b ⟶ c) {x : p.Fiber a} {z : p.Fiber c}
    (k : Lift p (f ≫ g) x z),
    Nonempty (Factorization p f g k) ∧
      ∀ A D : Factorization p f g k, Relation.EqvGen Factorization.Step A D

/-- Exponentiability in the slice is equivalent to the Conduché condition. -/
theorem main : ∀ (E B : Cat.{u,u}) (p : E ⥤ B),
    (prod.functor.flip.obj (Over.mk p.toCatHom)).IsLeftAdjoint ↔ IsConduche p := by
  sorry

end OMA.S_mo_475990
