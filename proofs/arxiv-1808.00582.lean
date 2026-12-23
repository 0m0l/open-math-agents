import OMAStatements.S_arxiv_1808_00582
import Mathlib

open Nat Finset List Multiset Function Polynomial
namespace OMA1808

open MvPolynomial OMA.S_arxiv_1808_00582

abbrev R := MvPolynomial (Fin 2) ℚ

theorem vieta (s : Multiset R) (t : R) :
    ∑ j ∈ Finset.range (card s + 1), (-t) ^ j * s.esymm (card s - j) =
      (s.map fun r => r - t).prod := by
  have h := congrArg (Polynomial.eval (-t)) (prod_X_add_C_eq_sum_esymm s)
  rw [eval_multiset_prod, eval_finsetSum, Multiset.map_map] at h
  simp only [comp_def, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
    Polynomial.eval_mul, Polynomial.eval_pow] at h
  have h2 : (s.map fun r => r - t) = s.map fun r => -t + r := by
    congr 1; funext r; ring
  rw [h2, h, ← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [show card s + 1 - 1 - j = card s - j by omega,
    Nat.sub_sub_self (by omega : j ≤ Multiset.card s), mul_comm]

theorem card_cw {n : ℕ} (μ : Partition n) : card (cellWeights μ) = n := by
  unfold cellWeights
  rw [coe_card, length_flatMap]
  simp only [length_map, length_range]
  have : ((rows μ).zipIdx.map fun p => p.1) = rows μ := by
    simpa using map_fst_zipIdx (rows μ)
  rw [this]
  have h2 : ((rows μ : List ℕ) : Multiset ℕ) = μ.parts := sort_eq _ _
  rw [← sum_coe, h2, μ.parts_sum]

theorem rows_ind {n : ℕ} (hn : 1 ≤ n) : rows (Partition.indiscrete n) = [n] := by
  unfold rows
  rw [Partition.indiscrete_parts (by omega)]
  simp

theorem X1_mem {n : ℕ} (hn : 1 ≤ n) (μ : Partition n) (hμ : μ ≠ Partition.indiscrete n) :
    (X 1 : R) ∈ cellWeights μ := by
  have hpos : ∀ a ∈ rows μ, 0 < a := by
    intro a ha
    exact μ.parts_pos (by
      have : a ∈ ((rows μ : List ℕ) : Multiset ℕ) := ha
      rwa [show ((rows μ : List ℕ) : Multiset ℕ) = μ.parts from sort_eq _ _] at this)
  have hlen : 2 ≤ (rows μ).length := by
    have hc : (rows μ).length = card μ.parts := by
      unfold rows; simp
    rw [hc]
    by_contra hlt
    push Not at hlt
    rcases (by omega : card μ.parts = 0 ∨ card μ.parts = 1) with h0 | h1
    · rw [Multiset.card_eq_zero] at h0
      have := μ.parts_sum
      rw [h0] at this
      simp at this
      omega
    · rw [Multiset.card_eq_one] at h1
      obtain ⟨a, ha⟩ := h1
      apply hμ
      have hs := μ.parts_sum
      rw [ha, Multiset.sum_singleton] at hs
      ext1
      rw [ha, Partition.indiscrete_parts (by omega), hs]
  obtain ⟨a, b, l, hl⟩ : ∃ a b l, rows μ = a :: b :: l := by
    match h : rows μ, hlen with
    | a :: b :: l, _ => exact ⟨a, b, l, rfl⟩
  have hb : 0 < b := hpos b (by rw [hl]; simp)
  unfold cellWeights
  rw [Multiset.mem_coe, mem_flatMap]
  refine ⟨(b, 1), ?_, ?_⟩
  · rw [hl, mem_iff_getElem]
    refine ⟨1, by simp, ?_⟩
    simp
  · rw [List.mem_map]
    exact ⟨0, List.mem_range.mpr hb, by simp⟩

end OMA1808

theorem OMA.solution : type_of% @OMA.S_arxiv_1808_00582.main := by
  intro n hn μ
  have key := OMA1808.vieta (OMA.S_arxiv_1808_00582.cellWeights μ) (MvPolynomial.X 1)
  rw [OMA1808.card_cw] at key
  rw [key]
  split_ifs with h
  · subst h
    unfold OMA.S_arxiv_1808_00582.cellWeights
    rw [OMA1808.rows_ind hn]
    simp [prod_eq_multiset_prod]
    rw [show Multiset.range n = ((List.range n : List ℕ) : Multiset ℕ) from rfl, map_coe,
      prod_coe]
    rfl
  · apply Multiset.prod_eq_zero
    rw [Multiset.mem_map]
    exact ⟨_, OMA1808.X1_mem hn μ h, sub_self _⟩
