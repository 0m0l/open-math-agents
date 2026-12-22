import OMAReductions.R_oeis_a351261_R1

/-!
# Partial sums of prime reciprocals are unbounded

This is Euler's theorem that `∑ 1/p` diverges, taken from Mathlib's
`not_summable_one_div_on_primes`: if every partial sum over primes up to `N` were at most `C`,
the nonnegative series would be summable by `summable_of_sum_range_le`.
-/

namespace OMA.R_oeis_a351261_R1.H1Proof

open Set

theorem main : OMA.R_oeis_a351261_R1.H1 := by
  intro C
  by_contra hcon
  push_neg at hcon
  apply not_summable_one_div_on_primes
  refine summable_of_sum_range_le (c := C) (fun n => ?_) (fun N => ?_)
  · by_cases hn : n ∈ {p : ℕ | p.Prime}
    · rw [indicator_of_mem hn]; positivity
    · rw [indicator_of_notMem hn]
  · have hsub : ∑ i ∈ Finset.range N, indicator {p : ℕ | p.Prime} (fun n : ℕ => (1 : ℝ) / n) i ≤
        ∑ p ∈ (Finset.Icc 2 (N + 2)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
      rw [Finset.sum_indicator_eq_sum_filter]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_range, Set.mem_setOf_eq] at hp
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hp.2.two_le, by omega⟩, hp.2⟩
      · intro p _ _; positivity
    exact hsub.trans (hcon (N + 2) (by omega))

end OMA.R_oeis_a351261_R1.H1Proof

theorem OMA.solution : OMA.R_oeis_a351261_R1.H1 := OMA.R_oeis_a351261_R1.H1Proof.main
