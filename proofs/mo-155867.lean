import OMAStatements.S_mo_155867

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_155867

private theorem peak_le (l : List E) (x : E) {a : ℝ} (ha : 0 ≤ a) :
    peak l x ≤ a ↔ ∀ u ∈ l, |inner ℝ u x| ≤ a := by
  induction l with
  | nil => simp [peak, ha]
  | cons u l ih =>
    change max _ (peak l x) ≤ a ↔ _
    simp [max_le_iff, ih]

theorem OMA.solution : type_of% @OMA.S_mo_155867.main := by
  intro p k Q r hr
  constructor
  · intro h x
    have sublevel (t : ℝ) (ht : 0 < t) :
        p x ≤ t ↔ peak (normals k) (Q x) / r ≤ t := by
      have hs := h (t⁻¹ • x)
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht),
        inv_mul_le_iff₀ ht, mul_one] at hs
      rw [div_le_iff₀ hr, peak_le _ _ (by positivity)]
      simpa only [map_smul, real_inner_smul_right, abs_mul,
        abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht] using hs
    have hp := apply_nonneg p x
    have hq : 0 ≤ peak (normals k) (Q x) / r := by
      apply div_nonneg _ hr.le
      cases he : normals k with
      | nil => simp [peak]
      | cons u l => exact (abs_nonneg _).trans (le_max_left _ _)
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt | gt
    · let t := (p x + peak (normals k) (Q x) / r) / 2
      have ht : 0 < t := by dsimp [t]; linarith
      have hh := (sublevel t ht).1 (show p x ≤ t by dsimp [t]; linarith)
      dsimp [t] at hh
      linarith
    · let t := (p x + peak (normals k) (Q x) / r) / 2
      have ht : 0 < t := by dsimp [t]; linarith
      have hh := (sublevel t ht).2 (show peak (normals k) (Q x) / r ≤ t by dsimp [t]; linarith)
      dsimp [t] at hh
      linarith
  · intro h x
    rw [h, div_le_iff₀ hr, one_mul, peak_le _ _ hr.le]
