import OMAStatements.S_arxiv_2501_12566
import Mathlib

namespace OMA_H_S

theorem odd_sum (n : ℕ) : ∑ j ∈ Finset.range n, (2 * (j : ℤ) + 1) = (n : ℤ) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem rows (μ : YoungDiagram) :
    ∑ c ∈ μ.cells, (2 * (c.2 : ℤ) + 1) = ∑ i ∈ Finset.range (μ.colLen 0), ((μ.rowLen i : ℤ) ^ 2) := by
  have hm : ∀ c ∈ μ.cells, c.1 ∈ Finset.range (μ.colLen 0) := by
    rintro ⟨i, j⟩ h
    rw [Finset.mem_range, ← YoungDiagram.mem_iff_lt_colLen]
    exact μ.up_left_mem le_rfl (Nat.zero_le _) h
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : μ.cells.filter (fun c => c.1 = i) = {i} ×ˢ Finset.range (μ.rowLen i) := μ.row_eq_prod
  rw [h, Finset.sum_product, Finset.sum_singleton]
  exact odd_sum _

theorem tsum (μ : YoungDiagram) (f : ℕ × ℕ → ℤ) :
    ∑ c ∈ μ.transpose.cells, f c = ∑ c ∈ μ.cells, f c.swap := by
  refine Finset.sum_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_ ?_
  · intro c hc; simpa [YoungDiagram.mem_cells, YoungDiagram.mem_transpose] using hc
  · intro c hc; simpa [YoungDiagram.mem_cells, YoungDiagram.mem_transpose] using hc
  · intro c _; simp
  · intro c _; simp
  · intro c _; simp


end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12566.main := by
  show OMA.S_arxiv_2501_12566.MainClaim
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ
    have hk : OMA.S_arxiv_2501_12566.kappa μ = OMA.S_arxiv_2501_12566.rowSqNorm μ - OMA.S_arxiv_2501_12566.colSqNorm μ := by
      have h1 := OMA_H_S.rows μ
      have h2 := OMA_H_S.rows μ.transpose
      rw [OMA_H_S.tsum] at h2
      simp only [YoungDiagram.colLen_transpose, YoungDiagram.rowLen_transpose, Prod.snd_swap] at h2
      unfold OMA.S_arxiv_2501_12566.kappa OMA.S_arxiv_2501_12566.rowSqNorm OMA.S_arxiv_2501_12566.colSqNorm
      rw [← h1, ← h2, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have hn : OMA.S_arxiv_2501_12566.kappa μ.transpose = -OMA.S_arxiv_2501_12566.kappa μ := by
      unfold OMA.S_arxiv_2501_12566.kappa
      rw [OMA_H_S.tsum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ => by simp
    refine ⟨YoungDiagram.transpose_transpose μ, ?_, hk, hn, ?_⟩
    · have := OMA_H_S.tsum μ (fun _ => 1)
      simpa using this
    · intro h
      rw [h] at hn
      omega
  · intro ν lam h
    refine ⟨Finset.card_sdiff_of_subset h, ?_⟩
    ext ⟨a, b⟩
    simp [OMA.S_arxiv_2501_12566.skewCells, YoungDiagram.mem_transpose]
  · have s1 : List.SortedGE [6, 5, 3, 2, 1] := by decide
    have s2 : List.SortedGE [2, 2, 1] := by decide
    refine ⟨YoungDiagram.ofRowLens _ s1, YoungDiagram.ofRowLens _ s2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
    · exact YoungDiagram.rowLens_ofRowLens_eq_self (by decide)
    · show (YoungDiagram.ofRowLens _ s2).cells ⊆ (YoungDiagram.ofRowLens _ s1).cells
      change YoungDiagram.cellsOfRowLens [2, 2, 1] ⊆ YoungDiagram.cellsOfRowLens [6, 5, 3, 2, 1]
      decide
    · rfl
    · rfl
    · rfl
  · intro M N H π _ hH
    rw [← Fintype.sum_prod_type']
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.card_filter]
    have : (Finset.range H).filter (fun k => k < π p.1 p.2) = Finset.range (π p.1 p.2) := by
      ext k
      have := hH p.1 p.2
      simp; omega
    rw [this, Finset.card_range]
  · intro Qb Qf t q
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [OMA.S_arxiv_2501_12566.z00Q1, OMA.S_arxiv_2501_12566.z00Q2b,
        OMA.S_arxiv_2501_12566.z00Q2bf, OMA.S_arxiv_2501_12566.z00Q2f] <;> ring
