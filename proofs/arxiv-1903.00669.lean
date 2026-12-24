import OMAStatements.S_arxiv_1903_00669
import Mathlib

open OMA.S_arxiv_1903_00669

lemma OMA.P1903.partSum (β : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 n, J β i = 1 - ∏ k ∈ Finset.Icc 1 n, (1 - β k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.prod_Icc_succ_top (by omega)]
    have : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
      ext x; simp [Finset.mem_Ico, Finset.mem_Icc]
    simp only [J, this]
    ring

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_00669.main := by
  intro β N hN hβN
  refine ⟨?_, ?_⟩
  · rw [OMA.P1903.partSum]
    have : ∏ k ∈ Finset.Icc 1 N, (1 - β k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨hN, le_rfl⟩) (by rw [hβN]; ring)
    rw [this]; ring
  · intro h i _
    unfold J
    exact mul_nonneg (h i).1 (Finset.prod_nonneg fun k _ => by linarith [(h k).2])
