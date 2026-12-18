import OMAStatements.S_arxiv_2606_15086
import Mathlib

-- Problem: arXiv 2606.15086, Theorem thm:finite-scale-survival-alternative
-- Credit: @yhay81
-- The paper's proof: ∑ (B_{k+1} - (1-λ)B_k) = B_N - B_0 + λ ∑ B_k ≥ -B_0 + λεN, the ledger
-- bounds the same sum by ∑ (Sup - Tax) + ∑ Leak, and x ≤ max x 0.

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_15086.main := by
  intro l ε N B Sup Tax Leak hl0 _ hB hled hε
  have tel : ∀ n, ∑ k ∈ Finset.range n, (B (k + 1) - (1 - l) * B k) =
      B n - B 0 + l * ∑ k ∈ Finset.range n, B k := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
  have h1 : ∑ k ∈ Finset.range N, (B (k + 1) - (1 - l) * B k) ≤
      ∑ k ∈ Finset.range N, max (Sup k - Tax k) 0 + ∑ k ∈ Finset.range N, Leak k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have := hled k (Finset.mem_range.mp hk)
    have := le_max_left (Sup k - Tax k) 0
    linarith
  have h2 : ε * N ≤ ∑ k ∈ Finset.range N, B k := by
    have := Finset.sum_le_sum fun k (hk : k ∈ Finset.range N) => hε k (Finset.mem_range.mp hk)
    simpa [mul_comm] using this
  rw [tel] at h1
  have := hB N
  nlinarith
