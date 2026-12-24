import OMAStatements.S_arxiv_2501_12566
import Mathlib

open OMA.S_arxiv_2501_12566

private lemma sum_two_mul_add_one (L : ℕ) :
    (∑ j ∈ Finset.range L, (2 * (j : ℤ) + 1)) = (L : ℤ) ^ 2 := by
  induction L with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

private lemma cells_eq_biUnion_row (μ : YoungDiagram) :
    μ.cells = (Finset.range (μ.colLen 0)).biUnion (fun i => μ.row i) := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
    YoungDiagram.mem_row_iff]
  constructor
  · intro h
    refine ⟨i, ?_, h, rfl⟩
    have h0 : (i, 0) ∈ μ := μ.up_left_mem (le_refl i) (Nat.zero_le j) h
    exact YoungDiagram.mem_iff_lt_colLen.mp h0
  · rintro ⟨_, _, h, _⟩; exact h

private lemma cells_eq_biUnion_col (μ : YoungDiagram) :
    μ.cells = (Finset.range (μ.rowLen 0)).biUnion (fun j => μ.col j) := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, Finset.mem_biUnion, Finset.mem_range,
    YoungDiagram.mem_col_iff]
  constructor
  · intro h
    refine ⟨j, ?_, h, rfl⟩
    have h0 : (0, j) ∈ μ := μ.up_left_mem (Nat.zero_le i) (le_refl j) h
    exact YoungDiagram.mem_iff_lt_rowLen.mp h0
  · rintro ⟨_, _, h, _⟩; exact h

private lemma sum_two_snd_add_one (μ : YoungDiagram) :
    (∑ c ∈ μ.cells, (2 * (c.2 : ℤ) + 1)) = rowSqNorm μ := by
  rw [cells_eq_biUnion_row, Finset.sum_biUnion]
  · unfold rowSqNorm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [YoungDiagram.row_eq_prod, Finset.sum_product]
    simp [sum_two_mul_add_one]
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hne (((YoungDiagram.mem_row_iff.mp hc1).2).symm.trans (YoungDiagram.mem_row_iff.mp hc2).2)

private lemma sum_two_fst_add_one (μ : YoungDiagram) :
    (∑ c ∈ μ.cells, (2 * (c.1 : ℤ) + 1)) = colSqNorm μ := by
  rw [cells_eq_biUnion_col, Finset.sum_biUnion]
  · unfold colSqNorm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [YoungDiagram.col_eq_prod, Finset.sum_product]
    simp [sum_two_mul_add_one]
  · intro j₁ _ j₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact hne (((YoungDiagram.mem_col_iff.mp hc1).2).symm.trans (YoungDiagram.mem_col_iff.mp hc2).2)

private lemma kappa_eq_norms (μ : YoungDiagram) :
    kappa μ = rowSqNorm μ - colSqNorm μ := by
  rw [← sum_two_snd_add_one, ← sum_two_fst_add_one, ← Finset.sum_sub_distrib]
  unfold kappa
  exact Finset.sum_congr rfl fun c _ => by ring

private lemma transpose_cells_eq_image (μ : YoungDiagram) :
    μ.transpose.cells = μ.cells.image Prod.swap := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Finset.mem_image,
    Prod.exists, Prod.swap_prod_mk]
  constructor
  · intro h; exact ⟨j, i, h, rfl⟩
  · rintro ⟨a, b, h, heq⟩
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact h

theorem OMA.solution : type_of% @OMA.S_arxiv_2501_12566.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro μ
    have hcard : μ.transpose.cells.card = μ.cells.card := by
      rw [transpose_cells_eq_image, Finset.card_image_of_injective _ Prod.swap_injective]
    have hkt : kappa μ.transpose = -kappa μ := by
      unfold kappa
      rw [transpose_cells_eq_image, Finset.sum_image (fun a _ b _ h => Prod.swap_injective h),
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ => by simp [Prod.swap]
    refine ⟨μ.transpose_transpose, hcard, kappa_eq_norms μ, hkt, fun hself => ?_⟩
    have h := hkt
    rw [hself] at h
    omega
  · intro ν lam hle
    have hsub : lam.cells ⊆ ν.cells := YoungDiagram.cells_subset_iff.mpr hle
    refine ⟨by unfold skewCells; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub], ?_⟩
    unfold skewCells
    ext ⟨i, j⟩
    simp only [Finset.mem_sdiff, Finset.mem_image, YoungDiagram.mem_cells,
      YoungDiagram.mem_transpose, Prod.exists, Prod.swap_prod_mk]
    constructor
    · rintro ⟨a, b, ⟨h1, h2⟩, heq⟩
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨j, i, ⟨h1, h2⟩, rfl⟩
  · let ν : YoungDiagram := YoungDiagram.ofRowLens [6, 5, 3, 2, 1] (by decide)
    let lam : YoungDiagram := YoungDiagram.ofRowLens [2, 2, 1] (by decide)
    refine ⟨ν, lam, YoungDiagram.rowLens_ofRowLens_eq_self (by decide),
      YoungDiagram.rowLens_ofRowLens_eq_self (by decide), ?_, ?_, ?_, ?_⟩
    · rw [← YoungDiagram.cells_subset_iff]
      decide
    · decide
    · decide
    · decide
  · intro M N H π _ hle
    calc (∑ i : Fin M, ∑ j : Fin N, π i j)
        = ∑ p : Fin M × Fin N, π p.1 p.2 := (Fintype.sum_prod_type (fun p : Fin M × Fin N => π p.1 p.2)).symm
      _ = ∑ p : Fin M × Fin N,
            ∑ k ∈ Finset.range H, if k < π p.1 p.2 then 1 else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_boole]
          have : (Finset.range H).filter (fun k => k < π p.1 p.2) = Finset.range (π p.1 p.2) := by
            ext k
            simp only [Finset.mem_filter, Finset.mem_range]
            have hp := hle p.1 p.2
            omega
          rw [this, Finset.card_range]
          simp
      _ = ∑ k ∈ Finset.range H, ∑ p : Fin M × Fin N, if k < π p.1 p.2 then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ k ∈ Finset.range H,
            ((Finset.univ : Finset (Fin M × Fin N)).filter (fun p => k < π p.1 p.2)).card := by
          refine Finset.sum_congr rfl fun k _ => by simp [Finset.sum_boole]
  · intro Qb Qf t q
    refine ⟨by unfold z00Q1; ring, by unfold z00Q2b; ring,
      by unfold z00Q2bf; ring, by unfold z00Q2f; ring⟩
