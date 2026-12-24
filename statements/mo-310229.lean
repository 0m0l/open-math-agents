import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
Source: https://mathoverflow.net/questions/310229
Credit: @Kay0k1

An obstruction to a covering functor explaining the prime geodesic
analogy by preserving deck transformations. Consider the circle R/Z
and its affine oriented smooth self-coverings t ↦ n t + r, with n
a positive integer. This is a subcategory for smooth coverings, not
for maps required to be local isometries for a fixed metric.

A functor to a one-object finite group is exactly a multiplicative
function of degree: even without continuity all rotations disappear.
In particular it cannot distinguish the two deck transformations of
the double cover. The finite group can be the automorphism group of
the number field assigned to the circle (field self-embeddings of a
number field are automorphisms). This excludes deck-faithful functors
on this category, not arbitrary functors or zeta correspondences.
-/

namespace OMA.S_mo_310229

def Functorial {H : Type} [Group H] (F : ℕ → ℝ → H) : Prop :=
  F 1 0 = 1 ∧ (∀ n, 0 < n → ∀ r, F n (r+1) = F n r) ∧
    ∀ n m : ℕ, 0 < n → 0 < m → ∀ r s : ℝ,
      F (n*m) (n*s+r) = F n r * F m s

theorem main :
    ∀ (H : Type) [Group H] [Finite H] (F : ℕ → ℝ → H),
    (Functorial F ↔ ∃ d : ℕ → H, d 1 = 1 ∧
      (∀ n m, 0 < n → 0 < m → d (n*m) = d n * d m) ∧
      ∀ n, 0 < n → ∀ r, F n r = d n) ∧
    (Functorial F → ∃ r : ℝ, 0 < r ∧ r < 1 ∧ 2*r = 1 ∧ F 1 r = F 1 0) := by
  sorry

end OMA.S_mo_310229
