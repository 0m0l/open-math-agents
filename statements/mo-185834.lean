import Mathlib

/-!
# An invertible element of odd degree in a graded commutative ring forces 2 = 0

Source: https://mathoverflow.net/questions/185834, comment (score 2) on the question (which has
no answer): "if any element β of odd degree in a graded commutative ring is invertible with
respect to multiplication, then β^2 being 2-torsion implies the entire ring is 2-torsion".
That statement is stated here.

Conventions: A is a ring with a ℤ-grading 𝒜 : ℤ → AddSubgroup A (a graded monoid:
𝒜 i · 𝒜 j ⊆ 𝒜 (i + j)), and graded commutative means x y = (-1)^{ij} y x for x ∈ 𝒜 i and
y ∈ 𝒜 j (the sign written as (-1 : ℤ)^{|ij|} acting by ℤ-multiplication). The conclusion "the
entire ring is 2-torsion" is 2 • a = 0 for every a ∈ A.

Credit: @yhay81

Not stated: the question itself (periodicity phenomena with odd period in manifold topology).
-/

namespace OMA.S_mo_185834

theorem main : ∀ (A : Type) [Ring A] (𝒜 : ℤ → AddSubgroup A) [SetLike.GradedMonoid 𝒜],
    (∀ (i j : ℤ) (x y : A), x ∈ 𝒜 i → y ∈ 𝒜 j → x * y = ((-1 : ℤ) ^ (i * j).natAbs) • (y * x)) →
    ∀ (n : ℤ) (β : A), Odd n → β ∈ 𝒜 n → IsUnit β → ∀ a : A, 2 • a = 0 := by
  sorry

end OMA.S_mo_185834
