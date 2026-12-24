import Mathlib

/-!
# Product-shaped edge-isoperimetric minimizers in the discrete Heisenberg group

MathOverflow question 218460 by ARG
https://mathoverflow.net/questions/218460

The post asks for optimal sets at a sequence of ratios tending to zero
and suggests products of sets in the two factors of a semidirect product.
We state this suggested shape as existence of a product-shaped minimizer
at each ratio, for a single finite symmetric generating set.

We use the usual integral upper unitriangular group in semidirect product
coordinates. A normal element `(y, z)` occupies the `(2, 3)` and `(1, 3)`
entries, while the acting integer `x` occupies `(1, 2)`. Conjugation is
the shear `(y, z) ↦ (y, z + x * y)`. A product set uses these two factors.

The Cayley graph uses right multiplication by the generators. For symmetric
generators every edge leaving a finite set has exactly one inside endpoint,
so counting its inside endpoint and outward generator counts the edge once.
The boundary bound is expressed after multiplying by the positive cardinality
of a nonempty set. Optimality is among all nonempty finite sets at the given
positive ratio threshold.
-/

namespace OMA.S_mo_218460

open Filter
open scoped Topology

abbrev Normal := Multiplicative (ℤ × ℤ)
abbrev Horizontal := Multiplicative ℤ

def shear (x : Horizontal) : MulAut Normal where
  toFun q := Multiplicative.ofAdd (q.toAdd.1, q.toAdd.2 + x.toAdd * q.toAdd.1)
  invFun q := Multiplicative.ofAdd (q.toAdd.1, q.toAdd.2 - x.toAdd * q.toAdd.1)
  left_inv q := by
    change (q.toAdd.1, q.toAdd.2 + x.toAdd * q.toAdd.1 - x.toAdd * q.toAdd.1) = q.toAdd
    exact Prod.ext rfl (by ring)
  right_inv q := by
    change (q.toAdd.1, q.toAdd.2 - x.toAdd * q.toAdd.1 + x.toAdd * q.toAdd.1) = q.toAdd
    exact Prod.ext rfl (by ring)
  map_mul' p q := by
    change (p.toAdd.1 + q.toAdd.1,
      p.toAdd.2 + q.toAdd.2 + x.toAdd * (p.toAdd.1 + q.toAdd.1)) =
      (p.toAdd.1 + q.toAdd.1, (p.toAdd.2 + x.toAdd * p.toAdd.1) +
        (q.toAdd.2 + x.toAdd * q.toAdd.1))
    exact Prod.ext rfl (by ring)

def shearAction : Horizontal →* MulAut Normal where
  toFun := shear
  map_one' := by
    apply MulEquiv.ext
    intro q
    change (q.toAdd.1, q.toAdd.2 + 0 * q.toAdd.1) = q.toAdd
    exact Prod.ext rfl (by ring)
  map_mul' x y := by
    apply MulEquiv.ext
    intro q
    change (q.toAdd.1, q.toAdd.2 + (x.toAdd + y.toAdd) * q.toAdd.1) =
      (q.toAdd.1, q.toAdd.2 + y.toAdd * q.toAdd.1 + x.toAdd * q.toAdd.1)
    exact Prod.ext rfl (by ring)

abbrev Heisenberg := Normal ⋊[shearAction] Horizontal

def productSet (A : Finset Normal) (B : Finset Horizontal) : Finset Heisenberg :=
  (A.product B).image (fun p => ⟨p.1, p.2⟩)

def boundarySize (S F : Finset Heisenberg) : ℕ :=
  ((F.product S).filter (fun p => p.1 * p.2 ∉ F)).card

def Admissible (S : Finset Heisenberg) (ε : ℝ) (F : Finset Heisenberg) : Prop :=
  F.Nonempty ∧ (boundarySize S F : ℝ) ≤ ε * (F.card : ℝ)

theorem main :
    ∃ (S : Finset Heisenberg) (ε : ℕ → ℝ),
      (∀ s ∈ S, s⁻¹ ∈ S) ∧ Subgroup.closure (S : Set Heisenberg) = ⊤ ∧
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n : ℕ, ∃ (A : Finset Normal) (B : Finset Horizontal),
        let F := productSet A B
        Admissible S (ε n) F ∧
          ∀ E : Finset Heisenberg, Admissible S (ε n) E → F.card ≤ E.card := by
  sorry

end OMA.S_mo_218460
