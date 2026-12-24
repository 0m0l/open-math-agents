import OMAStatements.S_mo_477109
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_477109.main := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · -- 1. Exact classification of (n, m) with 2 <= n, m
    intro n m hn hm
    constructor
    · constructor
      · rintro ⟨hn3, hm3, hprod⟩
        interval_cases n <;> interval_cases m <;> simp_all
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    · constructor
      · intro hnot
        by_contra hc
        push Not at hc
        have hmax : max n m < 4 := hc.1
        have hn3 : n ≤ 3 := by omega
        have hm3 : m ≤ 3 := by omega
        interval_cases n <;> interval_cases m <;> simp_all
      · rintro (h4 | ⟨rfl, rfl⟩) ⟨hn3, hm3, hprod⟩ <;> omega
  · -- 2. Clebsch-Gordan dimension sum identity
    intro a b hab
    induction a with
    | zero => simp
    | succ r ih =>
      have ih' := ih (by omega)
      -- Compare sum_{k=0}^{r+1} (b + (r+1) - 2k + 1) with sum_{k=0}^r (b + r - 2k + 1)
      rw [Finset.sum_range_succ]
      have hshift : ∑ k ∈ Finset.range (r + 1), (b + (r + 1) - 2 * k + 1) =
          (∑ k ∈ Finset.range (r + 1), (b + r - 2 * k + 1)) + (r + 1) := by
        have hones : r + 1 = ∑ _k ∈ Finset.range (r + 1), 1 := by simp
        calc ∑ k ∈ Finset.range (r + 1), (b + (r + 1) - 2 * k + 1)
            = ∑ k ∈ Finset.range (r + 1), ((b + r - 2 * k + 1) + 1) := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              omega
          _ = (∑ k ∈ Finset.range (r + 1), (b + r - 2 * k + 1)) + ∑ _k ∈ Finset.range (r + 1), 1 :=
              Finset.sum_add_distrib
          _ = (∑ k ∈ Finset.range (r + 1), (b + r - 2 * k + 1)) + (r + 1) := by rw [← hones]
      rw [hshift, ih']
      have hlast : b + (r + 1) - 2 * (r + 1) + 1 = b - r := by omega
      rw [hlast]
      zify [show r ≤ b by omega]; ring
  · -- 3. Spin rep degree 2^d vs 2d
    intro d
    refine ⟨by rintro (rfl | rfl) <;> decide, fun hd ↦ ?_⟩
    induction d with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 2
      · subst hm; decide
      · have hm3 : 3 ≤ m := by omega
        have h := ih hm3
        rw [pow_succ]; omega
