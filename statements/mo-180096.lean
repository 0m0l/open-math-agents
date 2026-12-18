import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Module.Equiv.Basic

namespace OMA.S_mo_180096

open TensorProduct

/-!
# MO 180096. Equations for the full irregular group

For every commutative complex algebra R take the product of GL(Eₓ ⊗ R)
over ALL algebraic flat bundles E. Cut it out by the following equations.

* Fix the values at x of global algebraic horizontal sections.
* On the internal Hom bundle use ordinary matrix conjugation
  H ↦ g_F H g_E⁻¹, for every pair E,F.

Thus one only needs to solve for global horizontal vectors of single
connections and use the canonical fibre identifications. No search for
tensor automorphisms of subcategories or regularity condition is needed.
In frames the second equations can be written without inverses. These
are closed subgroup equations on the product, valid over nonreduced
test rings too. The group law is componentwise multiplication.

We prove this uniformly at the level of the fibre data of a closed
tensor category, so the variety need not be affine or a curve. Take I
to index the bundles, V the scalar extended fibres, and arrow the maps
of fibres induced by horizontal bundle maps. The only structural arrows
needed below are evaluation and the adjoint of the tensor identity
(v ↦ (w ↦ v ⊗ w)). Both are horizontal by the Leibniz rule. The Hom
connection is ∇H = ∇_F ∘ H - (1 ⊗ H) ∘ ∇_E, so its global horizontal
sections are exactly horizontal bundle maps. We encode this by using
arrow itself to index the sections of Hom. For arbitrary E its sections
are arrows from the unit. No fullness of the fibre functor is required.
-/

variable {I R : Type} [CommRing R] (V : I → Type)
  [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]

structure Fibres where
  unit : I
  eps : R ≃ₗ[R] V unit
  prod : I → I → I
  times : ∀ i j, (V i ⊗[R] V j) ≃ₗ[R] V (prod i j)
  hom : I → I → I
  read : ∀ i j, V (hom i j) ≃ₗ[R] (V i →ₗ[R] V j)
  arrow : ∀ i j, (V i →ₗ[R] V j) → Prop
  eval : ∀ i j, ∃ e : V (prod (hom i j) i) →ₗ[R] V j,
    arrow _ _ e ∧ ∀ h v, e (times (hom i j) i (h ⊗ₜ[R] v)) = read i j h v
  curry : ∀ i j, ∃ c : V i →ₗ[R] V (hom j (prod i j)),
    arrow _ _ c ∧ ∀ v w, read j (prod i j) (c v) w = times i j (v ⊗ₜ[R] w)
  sectionOf : ∀ i j (f : V i →ₗ[R] V j), arrow i j f →
    ∃ s : V unit →ₗ[R] V (hom i j), arrow _ _ s ∧
      read i j (s (eps 1)) = f
  identitySection : ∃ s : V unit →ₗ[R] V unit,
    arrow _ _ s ∧ s (eps 1) = eps 1

variable {V}

def TensorAut (D : Fibres (R := R) V) (g : ∀ i, V i ≃ₗ[R] V i) : Prop :=
  g _ (D.eps 1) = D.eps 1 ∧
  (∀ i j (f : V i →ₗ[R] V j), D.arrow i j f → ∀ v, g j (f v) = f (g i v)) ∧
  ∀ i j v w, g _ (D.times i j (v ⊗ₜ[R] w)) = D.times i j (g i v ⊗ₜ[R] g j w)

def Equations (D : Fibres (R := R) V) (g : ∀ i, V i ≃ₗ[R] V i) : Prop :=
  (∀ i (s : V D.unit →ₗ[R] V i), D.arrow _ _ s →
    g i (s (D.eps 1)) = s (D.eps 1)) ∧
  ∀ i j h v, D.read i j (g _ h) (g i v) = g j (D.read i j h v)

theorem main : ∀ (I R : Type) [CommRing R] (V : I → Type)
    [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (D : Fibres (R := R) V) (g : ∀ i, V i ≃ₗ[R] V i),
    TensorAut D g ↔ Equations D g := by
  sorry

end OMA.S_mo_180096
