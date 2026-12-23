import Mathlib

/-!
# Counting the zero-sum subsets by dynamic programming

Source: https://mathoverflow.net/questions/94992
Credit: @jaredwilder

READING CHOICES:
- An input finite sequence of integers represents the indexed set of items; duplicate-valued items have distinct choices.
- Each subset is counted once by choosing or omitting each indexed item, as in the accepted dynamic-programming recurrence in the source comments.
- The empty subset contributes one to the count at target zero, matching the proposed base case Q(0,0)=1.
- The function below computes the entire finite-support table of counts for integer sums; for every new item a, its recurrence is old(s)+old(s-a).
- Its support is finite by construction and the result is exact at every target, not merely a Boolean reachability test.
- The source additionally asks for a pseudo-polynomial runtime; this theorem verifies the core finite-table algorithm but does not formalize an operation-count upper bound.
-/

namespace OMA.S_mo_94992

open Classical in
noncomputable def subsetSumTable : List ℤ → (ℤ →₀ ℕ)
  | [] => Finsupp.single 0 1
  | a :: xs =>
    let old := subsetSumTable xs
    Finsupp.onFinset
      (old.support ∪ (old.support.image (fun z => z + a)))
      (fun z => old z + old (z - a))
      (by
        intro z hz
        by_cases h1 : z ∈ old.support
        · exact Finset.mem_union_left _ h1
        · have h2 : z - a ∈ old.support := by
            by_contra h2
            have hz1 : old z = 0 := by
              by_contra q
              exact h1 (Finsupp.mem_support_iff.mpr q)
            have hz2 : old (z-a) = 0 := by
              by_contra q
              exact h2 (Finsupp.mem_support_iff.mpr q)
            simp [hz1, hz2] at hz
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨z-a, h2, by omega⟩))

/-- The finite-support count-table update computes exactly the number of
indexed subsets with the prescribed integer sum (including the empty subset). -/
theorem main : ∀ (xs : List ℤ) (target : ℤ),
    subsetSumTable xs target =
      (xs.sublists').countP (fun ys => decide (ys.sum = target)) := by
  sorry

end OMA.S_mo_94992
