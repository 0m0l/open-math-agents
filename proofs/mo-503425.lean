import OMAStatements.S_mo_503425
import Mathlib

open OMA.S_mo_503425 in
theorem OMA.solution : type_of% @OMA.S_mo_503425.main := by
  rintro ⟨inc, rs, rl, h1, h2, h3, h4⟩
  have hS : ∀ V : SmallCover, (V : Set ℝ) = centers := by
    rintro ⟨V, x, hx, rfl⟩
    ext y
    simp only [centers, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [Set.mem_inter_iff, centers, Set.mem_insert_iff, Set.mem_singleton_iff,
      Metric.mem_ball, Real.dist_eq]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      rcases hx with rfl | rfl <;> rcases h with rfl | rfl <;> norm_num [abs_lt]
  have hsub : ∀ V : SmallCover, rs V = V := fun V => Subtype.ext (by rw [hS, hS])
  have hK : ∀ W : LargeCover, ((1:ℝ) ∈ (W : Set ℝ) ↔ (-1:ℝ) ∉ (W : Set ℝ)) := by
    rintro ⟨W, x, hx, rfl⟩
    simp only [centers, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    simp only [Set.mem_inter_iff, augmented, centers, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Metric.mem_ball, Real.dist_eq]
    rcases hx with rfl | rfl <;> norm_num [abs_lt]
  obtain ⟨U0⟩ : Nonempty SmallCover :=
    ⟨⟨centers ∩ Metric.ball (1/4) 1, 1/4, by simp [centers], rfl⟩⟩
  have hW : ∀ y ∈ (inc U0 : Set ℝ), -y ∈ (inc U0 : Set ℝ) := by
    intro y hy
    have := h3 (inc U0) ⟨y, hy, rfl⟩
    rwa [← h4, hsub] at this
  by_cases h : (1:ℝ) ∈ (inc U0 : Set ℝ)
  · exact (hK _).mp h (hW 1 h)
  · have hm : (-1:ℝ) ∈ (inc U0 : Set ℝ) := by
      by_contra hm; exact h ((hK _).mpr hm)
    have := hW _ hm
    rw [neg_neg] at this
    exact h this
