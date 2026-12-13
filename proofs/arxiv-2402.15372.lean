import OMAStatements.S_arxiv_2402_15372
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15372.main := by
  intro n d hn u _ hdiff
  set M : ℤ := (n : ℤ) + (d : ℤ) + 1
  have hM : 0 < M := by omega
  constructor
  · intro hu
    unfold OMA.S_arxiv_2402_15372.cliqueWeight
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi := hu i
    exact Int.ediv_eq_zero_of_lt hi.1 (by omega)
  · intro hsum
    unfold OMA.S_arxiv_2402_15372.cliqueWeight at hsum
    have hsign : (∀ i : Fin n, 0 ≤ u i / M) ∨ (∀ i : Fin n, u i / M ≤ 0) := by
      by_contra h
      have h1 : ∃ i : Fin n, u i / M < 0 := by
        by_contra h'
        exact h (Or.inl fun i => not_lt.mp fun hlt => h' ⟨i, hlt⟩)
      have h2 : ∃ j : Fin n, 0 < u j / M := by
        by_contra h'
        exact h (Or.inr fun j => not_lt.mp fun hlt => h' ⟨j, hlt⟩)
      rcases h1 with ⟨i, hi⟩
      rcases h2 with ⟨j, hj⟩
      have hd1 := Int.mul_ediv_add_emod (u i) M
      have hm1 := Int.emod_lt_of_pos (u i) hM
      have hd2 := Int.mul_ediv_add_emod (u j) M
      have hm2 := Int.emod_nonneg (u j) (ne_of_gt hM)
      have hui : u i ≤ -1 := by nlinarith
      have huj : M ≤ u j := by nlinarith
      have hdj := hdiff j i
      omega
    have hall0 : ∀ i : Fin n, u i / M = 0 := by
      rcases hsign with hpos | hneg
      · intro i
        exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hpos j).mp hsum i (Finset.mem_univ i)
      · intro i
        have hsum' : ∑ j : Fin n, -(u j / M) = 0 := by
          rw [Finset.sum_neg_distrib, hsum, neg_zero]
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by linarith [hneg j]).mp hsum' i
          (Finset.mem_univ i)
        linarith
    intro i
    have hi0 := hall0 i
    have hdm := Int.mul_ediv_add_emod (u i) M
    have hmod1 : 0 ≤ u i % M := Int.emod_nonneg (u i) (ne_of_gt hM)
    have hmod2 : u i % M < M := Int.emod_lt_of_pos (u i) hM
    rw [hi0, mul_zero, zero_add] at hdm
    omega
