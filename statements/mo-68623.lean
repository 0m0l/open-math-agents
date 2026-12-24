import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.Data.Complex.Basic

/-!
# MO 68623, question 1: higher direct images need not vanish

Take n=d=1 and k=0. A genus-zero domain has a tree of components.
Its vertex degrees sum to one, the valences sum to twice the number
of edges, and every contracted vertex has valence at least three.
The first conclusion rules out any extra components. Thus the map
is a degree-one morphism of projective lines, hence an isomorphism.
It identifies its domain canonically with the target, with no
automorphisms left. This identification works in families too: the
map to P¹ times the base is an isomorphism on every fibre of flat
families, hence an isomorphism. The moduli space is a point, the
universal curve is P¹ and evaluation is the identity.

Consequently R¹π₁*π₂*O(a) is simply H¹(P¹,O(a)). Use the two standard
affine charts with affine overlap, so the Čech complex computes it.
In one frame, sections on the overlap are Laurent polynomials with
complex coefficients, and the two chart images are ℂ[z] and
z^a ℂ[z⁻¹]. Their intersection gives H⁰ and quotient by their sum
gives H¹. We exhibit an actual nonzero class for a=-2. The last claim
also detects failure of exactness directly: even the map on H⁰ induced
by O(-1)² → O, (s,t) ↦ Xs+Yt, cannot be surjective, though X,Y have
no common zero on P¹.
-/

namespace OMA.S_mo_68623

abbrev Laurent := ℤ →₀ ℂ

def leftChart : Submodule ℂ Laurent := Finsupp.supported ℂ ℂ (Set.Ici 0)
def rightChart (a : ℤ) : Submodule ℂ Laurent := Finsupp.supported ℂ ℂ (Set.Iic a)

abbrev H0 (a : ℤ) := ↥(leftChart ⊓ rightChart a)
abbrev H1 (a : ℤ) := Laurent ⧸ (leftChart ⊔ rightChart a)

theorem main :
    (∀ (V : Type) [Fintype V] (d val : V → ℕ),
      (∑ v, d v) = 1 → (∑ v, val v) + 2 = 2 * Fintype.card V →
      (∀ v, d v = 0 → 3 ≤ val v) → Fintype.card V = 1) ∧
    (Submodule.Quotient.mk (Finsupp.single (-1 : ℤ) (1 : ℂ)) : H1 (-2)) ≠ 0 ∧
    (∀ a : ℤ, Nontrivial (H1 a) ↔ a ≤ -2) ∧
    (∀ f : H0 (-1) × H0 (-1) →ₗ[ℂ] H0 0, ¬ Function.Surjective f) := by
  sorry

end OMA.S_mo_68623
