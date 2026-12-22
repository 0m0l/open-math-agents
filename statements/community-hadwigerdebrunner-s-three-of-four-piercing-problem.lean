import Mathlib

/-!
# Hadwiger–Debrunner's three-of-four piercing problem

Source: https://users.renyi.hu/~gyarfas/Cikkek/97_threeoffourconvex.pdf
Credit: @JieMing-0625

Determine the smallest t such that any finite family of at least four nonempty compact convex
subsets of the plane, with a common point in some three members of each group of four, can be
pierced by t points. In particular, does t = 3 suffice?

We formalize the question "does t = 3 suffice?": for every finite family of at least four
nonempty compact convex subsets of ℝ × ℝ such that among any four distinct members some three
have a common point, there are at most 3 points that pierce every member of the family.
-/

namespace OMA.S_community_hadwigerdebrunner_s_three_of_four_piercing_problem

/-- Among any four distinct members of the family `F`, some three have a common point. -/
def ThreeOfFour {n : ℕ} (F : Fin n → Set (ℝ × ℝ)) : Prop :=
  ∀ i j k l : Fin n, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
    (F i ∩ F j ∩ F k).Nonempty ∨ (F i ∩ F j ∩ F l).Nonempty ∨
      (F i ∩ F k ∩ F l).Nonempty ∨ (F j ∩ F k ∩ F l).Nonempty

/-- There is a finite set of at most `t` points meeting every member of the family `F`. -/
def PiercedBy {n : ℕ} (F : Fin n → Set (ℝ × ℝ)) (t : ℕ) : Prop :=
  ∃ S : Finset (ℝ × ℝ), S.card ≤ t ∧ ∀ i, ∃ p ∈ S, p ∈ F i

theorem main :
    ∀ (n : ℕ), 4 ≤ n → ∀ (F : Fin n → Set (ℝ × ℝ)),
      (∀ i, (F i).Nonempty) → (∀ i, IsCompact (F i)) → (∀ i, Convex ℝ (F i)) →
      ThreeOfFour F → PiercedBy F 3 := by
  sorry

end OMA.S_community_hadwigerdebrunner_s_three_of_four_piercing_problem
