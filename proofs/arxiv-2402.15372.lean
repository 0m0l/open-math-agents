import OMAStatements.S_arxiv_2402_15372
import Mathlib
open OMA.S_arxiv_2402_15372 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372.main := by
  intro n d hn u hu hdiff
  unfold cliqueWeight
  set N : ℤ := (n : ℤ) + d + 1 with hN
  have hNpos : 0 < N := by positivity
  have key : ∀ i j, u i / N ≤ u j / N + 1 := by
    intro i j
    have := Int.ediv_le_ediv hNpos (show u i ≤ u j + 1 * N by linarith [hdiff i j])
    rwa [Int.add_mul_ediv_right _ _ hNpos.ne'] at this
  constructor
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    exact Int.ediv_eq_zero_of_lt (h i).1 (by linarith [(h i).2])
  · intro hs i
    by_contra hc
    rw [not_and_or] at hc
    rcases hc with hc | hc
    · push Not at hc
      have hi : u i / N < 0 := by rw [Int.ediv_lt_iff_lt_mul hNpos]; simpa using hc
      have : ∑ j, u j / N < ∑ j : Fin n, (0 : ℤ) :=
        Finset.sum_lt_sum (fun j _ => by linarith [key j i]) ⟨i, Finset.mem_univ _, hi⟩
      simp only [Finset.sum_const_zero] at this
      omega
    · push Not at hc
      have hi : 1 ≤ u i / N := by rw [Int.le_ediv_iff_mul_le hNpos]; linarith
      have : ∑ j : Fin n, (0 : ℤ) < ∑ j, u j / N :=
        Finset.sum_lt_sum (fun j _ => by linarith [key i j]) ⟨i, Finset.mem_univ _, by linarith⟩
      simp only [Finset.sum_const_zero] at this
      omega
