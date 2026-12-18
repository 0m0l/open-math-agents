import OMAStatements.S_mo_264852

open OMA.S_mo_264852
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_264852.main := by
  classical
  intro n m A B C hA hC hCunit
  have hCi : C⁻¹.PosDef :=
    (hC.posDef_iff_isUnit.mpr ((isUnit_iff_isUnit_det C).mpr hCunit)).inv
  rw [isUnit_iff_ne_zero]
  change (¬ (A + B * C⁻¹ * Bᵀ).det = 0) ↔ _
  rw [← exists_mulVec_eq_zero_iff]
  constructor
  · intro h x hx hy
    by_contra hn
    apply h
    refine ⟨x, hn, ?_⟩
    rw [add_mulVec, hx, ← mulVec_mulVec, ← mulVec_mulVec, hy]
    simp
  · intro h
    rintro ⟨x, hn, hx⟩
    have hq : x ⬝ᵥ ((A + B * C⁻¹ * Bᵀ) *ᵥ x) =
        x ⬝ᵥ (A *ᵥ x) + (Bᵀ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) := by
      rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec x B, ← mulVec_transpose]
    have h1 : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_nonneg x
    have h2 : 0 ≤ (Bᵀ *ᵥ x) ⬝ᵥ (C⁻¹ *ᵥ (Bᵀ *ᵥ x)) := by
      simpa only [star_trivial] using hCi.posSemidef.dotProduct_mulVec_nonneg (Bᵀ *ᵥ x)
    rw [hx, dotProduct_zero] at hq
    have ha : A *ᵥ x = 0 := (hA.dotProduct_mulVec_zero_iff x).mp (by
      rw [star_trivial]
      linarith)
    have hb : Bᵀ *ᵥ x = 0 := by
      by_contra hb
      have hp := hCi.dotProduct_mulVec_pos hb
      rw [star_trivial] at hp
      linarith
    exact hn (h x ha hb)
