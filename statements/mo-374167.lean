import Mathlib

/-!
# Existence of a strong antichain in P(ω)/fin

Source: https://mathoverflow.net/questions/374167

An antichain `A` of a poset `P` (a set of pairwise incomparable elements) is strong if for
all `p ≤ q` in `P` there is `a ∈ A` comparable with both `p` and `q`. Let `P` be
`P(ω)/fin` with its smallest and largest elements removed. A strong antichain of `P` can
be built under the assumption that the reaping number is the continuum. The question asks
whether the existence of a strong antichain of `P` is provable in ZFC alone.

Following the usual convention, this statement asserts the existence of a strong antichain
of `P` outright. (Lean's foundations are somewhat stronger than ZFC.)

Encoding: an element of `P` is the class of an infinite, co-infinite set `X ⊆ ℕ`, and
`[X] ≤ [Y]` in `P(ω)/fin` iff `X \ Y` is finite (written `AlmostSubset X Y`). A strong
antichain is given by a family `𝒜` of representatives. For distinct members `a ≠ b`,
`a` is not almost contained in `b`, so the members represent distinct, pairwise
incomparable classes. Conversely, choosing one representative per class of a strong
antichain gives such a family.
-/

namespace OMA.S_mo_374167

/-- `X ⊆* Y`: `X \ Y` is finite, i.e. `[X] ≤ [Y]` in `P(ω)/fin`. -/
def AlmostSubset (X Y : Set ℕ) : Prop := (X \ Y).Finite

/-- `X` represents an element of `P(ω)/fin` other than the smallest and largest. -/
def IsMiddle (X : Set ℕ) : Prop := X.Infinite ∧ Xᶜ.Infinite

/-- The classes of `X` and `Y` are comparable in `P(ω)/fin`. -/
def Comparable (X Y : Set ℕ) : Prop := AlmostSubset X Y ∨ AlmostSubset Y X

/-- `𝒜` represents a strong antichain of `P(ω)/fin` minus its smallest and largest
elements. -/
def IsStrongAntichain (𝒜 : Set (Set ℕ)) : Prop :=
  (∀ a ∈ 𝒜, IsMiddle a) ∧
  (∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a ≠ b → ¬ AlmostSubset a b) ∧
  ∀ p q : Set ℕ, IsMiddle p → IsMiddle q → AlmostSubset p q →
    ∃ a ∈ 𝒜, Comparable a p ∧ Comparable a q

theorem main : ∃ 𝒜 : Set (Set ℕ), IsStrongAntichain 𝒜 := by
  sorry

end OMA.S_mo_374167
