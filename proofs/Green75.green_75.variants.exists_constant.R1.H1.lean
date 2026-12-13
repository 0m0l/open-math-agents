import OMAReductions.R_Green75_green_75_variants_exists_constant_R1

/-! The collinear case of Green's problem 75. -/

open scoped Finset
open Green75

/-- When every point of `X` lies on the line `pq`, no point is strictly on either side of it, so
that line has imbalance `0`. -/
theorem OMA.solution : OMA.R_Green75_green_75_variants_exists_constant_R1.H1 := by
  refine ⟨0, fun X _ ⟨p, hp, q, hq, hpq, hcol⟩ => ⟨p, hp, q, hq, hpq, ?_⟩⟩
  have hl : leftCount X p q = 0 := by
    unfold leftCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [hcol x hx]
    exact lt_irrefl 0
  have hr : rightCount X p q = 0 := by
    unfold rightCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx
    rw [hcol x hx]
    exact lt_irrefl 0
  simp [imbalance, hl, hr]
