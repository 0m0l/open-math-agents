import OMAStatements.S_mo_293360
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293360.main := by
  intro E F _ _ _ _ _ _ f h x _ _ B K
  obtain ⟨μ, hμ⟩ := K.starProjection_apply_mem (-gradient f x)
  refine ⟨μ, hμ, fun ν => ?_⟩
  have hmin := K.starProjection_minimal (-gradient f x)
  have h1 : ‖gradient f x + B μ‖ = ‖-gradient f x - K.starProjection (-gradient f x)‖ := by
    rw [← hμ, ← norm_neg]; congr 1; simp; abel
  have h2 : ‖-gradient f x - K.starProjection (-gradient f x)‖ ≤ ‖gradient f x + B ν‖ := by
    rw [hmin]
    have hmem : B ν ∈ K := ⟨ν, rfl⟩
    refine (ciInf_le ⟨0, ?_⟩ ⟨B ν, hmem⟩).trans_eq ?_
    · rintro _ ⟨y, rfl⟩; exact norm_nonneg _
    · rw [← norm_neg]; congr 1; simp; abel
  have : ‖gradient f x + B μ‖ ^ 2 ≤ ‖gradient f x + B ν‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (h1 ▸ h2) 2
  linarith
