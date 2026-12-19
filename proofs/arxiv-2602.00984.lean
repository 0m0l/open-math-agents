import OMAStatements.S_arxiv_2602_00984
import Mathlib

open OMA.S_arxiv_2602_00984

namespace OMA.P2602

lemma expand (s : Fin 4 → ℤ) (μ : YoungDiagram) :
    mono s * Z μ * Zdual μ =
      ∑ p ∈ μ.cells ×ˢ μ.cells, AddMonoidAlgebra.single (s + ex p.1 + -ex p.2) 1 := by
  unfold mono Z Zdual
  simp only [Finset.mul_sum, Finset.sum_mul, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [Finset.sum_product_right]

lemma dimT_sum {α : Type} (P : Finset α) (w : α → Fin 4 → ℤ) :
    dimT (∑ p ∈ P, AddMonoidAlgebra.single (w p) 1) = ((P.filter fun p => TFixed (w p)).card : ℤ) := by
  unfold dimT
  rw [AddMonoidAlgebra.coeff_sum, ← Finsupp.sum_finsetSum_index (fun _ => by simp)
    (fun _ _ _ => by split_ifs <;> simp)]
  simp only [AddMonoidAlgebra.coeff_single]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finsupp.sum_single_index (by simp)]
  split_ifs <;> simp

lemma never (μ : YoungDiagram) (s : Fin 4 → ℤ) (hs : s 2 = 1) (hs3 : s 3 = 0) :
    dimT (mono s * Z μ * Zdual μ) = 0 := by
  rw [expand, dimT_sum]
  have : ((μ.cells ×ˢ μ.cells).filter fun p => TFixed (s + ex p.1 + -ex p.2)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro p - ⟨-, -, h⟩
    simp only [Pi.add_apply, Pi.neg_apply] at h
    rw [hs, hs3] at h
    simp [ex] at h
  rw [this]; simp

lemma colLen_card (μ : YoungDiagram) :
    (μ.cells.filter fun b => b.2 = 0).card = μ.colLen 0 := by
  rw [← Finset.card_range (μ.colLen 0)]
  refine Finset.card_nbij' (fun b => b.1) (fun i => (i, 0)) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [← YoungDiagram.mem_iff_lt_colLen, ← hb.2]; exact hb.1
  · intro i hi
    simp only [Finset.coe_range, Set.mem_Iio] at hi
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, and_true]
    exact YoungDiagram.mem_iff_lt_colLen.mpr hi
  · intro b hb
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
    ext <;> simp [hb.2]
  · intro i _; rfl

lemma rowLen_card (μ : YoungDiagram) :
    (μ.cells.filter fun b => b.1 = 0).card = μ.rowLen 0 := by
  rw [← Finset.card_range (μ.rowLen 0)]
  refine Finset.card_nbij' (fun b => b.2) (fun j => (0, j)) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
    simp only [Finset.coe_range, Set.mem_Iio]
    rw [← YoungDiagram.mem_iff_lt_rowLen, ← hb.2]; exact hb.1
  · intro j hj
    simp only [Finset.coe_range, Set.mem_Iio] at hj
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, and_true]
    exact YoungDiagram.mem_iff_lt_rowLen.mpr hj
  · intro b hb
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hb
    ext <;> simp [hb.2]
  · intro j _; rfl

lemma pairs1 (μ : YoungDiagram) :
    ((μ.cells ×ˢ μ.cells).filter fun p => TFixed (![0, 1, 0, 0] + ex p.1 + -ex p.2)).card =
      (μ.cells.filter fun b => ¬ b.2 = 0).card := by
  refine Finset.card_nbij' (fun p => p.2) (fun b => ((b.1, b.2 - 1), b)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at h
    obtain ⟨⟨-, hb⟩, h1, h2, -⟩ := h
    simp [ex] at h1 h2
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨hb, by omega⟩
  · rintro b h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at h
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq]
    refine ⟨⟨?_, h.1⟩, ?_⟩
    · exact μ.up_left_mem le_rfl (Nat.sub_le _ _) (by simpa using h.1)
    · simp [TFixed, ex]; omega
  · rintro ⟨a, b⟩ h
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at h
    obtain ⟨-, h1, h2, -⟩ := h
    simp [ex] at h1 h2
    ext <;> simp <;> omega
  · intro b _; rfl

lemma pairs3 (μ : YoungDiagram) :
    ((μ.cells ×ˢ μ.cells).filter fun p => TFixed (![1, 1, 0, 0] + ex p.1 + -ex p.2)).card =
      (μ.cells.filter fun b => ¬ (b.1 = 0 ∨ b.2 = 0)).card := by
  refine Finset.card_nbij' (fun p => p.2) (fun b => ((b.1 - 1, b.2 - 1), b)) ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at h
    obtain ⟨⟨-, hb⟩, h1, h2, -⟩ := h
    simp [ex] at h1 h2
    simp only [Finset.coe_filter, Set.mem_ofPred_eq]
    exact ⟨hb, by omega⟩
  · rintro b h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at h
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq]
    refine ⟨⟨?_, h.1⟩, ?_⟩
    · exact μ.up_left_mem (Nat.sub_le _ _) (Nat.sub_le _ _) (by simpa using h.1)
    · simp [TFixed, ex]; omega
  · rintro ⟨a, b⟩ h
    simp only [Finset.coe_filter, Finset.mem_product, Set.mem_ofPred_eq] at h
    obtain ⟨-, h1, h2, -⟩ := h
    simp [ex] at h1 h2
    ext <;> simp <;> omega
  · intro b _; rfl

end OMA.P2602

theorem OMA.solution : type_of% @OMA.S_arxiv_2602_00984.main := by
  intro μ
  refine ⟨?_, OMA.P2602.never μ _ (by simp) (by simp), ?_, OMA.P2602.never μ _ (by simp) (by simp)⟩
  · rw [OMA.P2602.expand, OMA.P2602.dimT_sum, OMA.P2602.pairs1]
    have h := Finset.card_filter_add_card_filter_not (s := μ.cells) (fun b => b.2 = 0)
    rw [OMA.P2602.colLen_card] at h
    omega
  · intro h00
    rw [OMA.P2602.expand, OMA.P2602.dimT_sum, OMA.P2602.pairs3]
    have h := Finset.card_filter_add_card_filter_not (s := μ.cells)
      (fun b => b.1 = 0 ∨ b.2 = 0)
    have hu := Finset.card_union_add_card_inter (μ.cells.filter fun b => b.1 = 0)
      (μ.cells.filter fun b => b.2 = 0)
    rw [← Finset.filter_or, ← Finset.filter_and, OMA.P2602.rowLen_card,
      OMA.P2602.colLen_card] at hu
    have hi : (μ.cells.filter fun b => b.1 = 0 ∧ b.2 = 0) = {(0, 0)} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, h1, h2⟩; ext <;> simp [h1, h2]
      · rintro rfl; exact ⟨by simpa using h00, rfl, rfl⟩
    rw [hi, Finset.card_singleton] at hu
    have hr : 1 ≤ μ.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp h00
    push_cast [Nat.sub_add_cancel (le_trans hr (Nat.le_add_right _ _))]
    omega
