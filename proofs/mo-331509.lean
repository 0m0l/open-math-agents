import OMAStatements.S_mo_331509
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_331509.main := by
  intro Ω _ μ _ Y _ f g hg
  constructor
  · intro hbest
    obtain ⟨ψ, hψ1, hψx⟩ := exists_dual_vector'' ℝ ((Y.mkQ (f - g)) : Lp ℝ 1 μ ⧸ Y)
    let ℓ : Lp ℝ 1 μ →L[ℝ] ℝ :=
      { toLinearMap := ψ.toLinearMap ∘ₗ Y.mkQ
        cont := ψ.continuous.comp continuous_quot_mk }
    have hℓ : ∀ x, ℓ x = ψ (Y.mkQ x) := fun x => rfl
    have hmk : ‖(Y.mkQ (f - g) : Lp ℝ 1 μ ⧸ Y)‖ = ‖f - g‖ := by
      have h1 : ‖(Y.mkQ (f - g) : Lp ℝ 1 μ ⧸ Y)‖ = Metric.infDist (f - g) (Y : Set (Lp ℝ 1 μ)) :=
        QuotientAddGroup.norm_mk (S := Y.toAddSubgroup) (f - g)
      rw [h1]
      apply le_antisymm
      · have := Metric.infDist_le_dist_of_mem (x := f - g) (Y.zero_mem)
        simpa [dist_eq_norm] using this
      · rw [Metric.le_infDist ⟨0, Y.zero_mem⟩]
        intro y hy
        rw [dist_eq_norm]
        have := hbest (g + y) (Y.add_mem hg hy)
        have e : f - g - y = f - (g + y) := by abel
        rw [e]; exact this
    refine ⟨ℓ, ?_, ?_, ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => ?_)
      rw [hℓ, one_mul]
      calc ‖ψ (Y.mkQ x)‖ ≤ ‖ψ‖ * ‖(Y.mkQ x : Lp ℝ 1 μ ⧸ Y)‖ := ψ.le_opNorm _
        _ ≤ 1 * ‖x‖ := by
          gcongr
          exact Submodule.Quotient.norm_mk_le Y x
        _ = ‖x‖ := one_mul _
    · intro h hh
      rw [hℓ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero Y).mpr hh, map_zero]
    · rw [hℓ, hψx, hmk]; rfl
  · rintro ⟨ℓ, hℓ1, hℓY, hℓx⟩ h hh
    have e : f - g = (f - h) + (h - g) := by abel
    have hz : ℓ (h - g) = 0 := hℓY _ (Y.sub_mem hh hg)
    calc ‖f - g‖ = ℓ (f - g) := hℓx.symm
      _ = ℓ (f - h) := by rw [e, map_add, hz, add_zero]
      _ ≤ ‖ℓ (f - h)‖ := Real.le_norm_self _
      _ ≤ ‖ℓ‖ * ‖f - h‖ := ℓ.le_opNorm _
      _ ≤ 1 * ‖f - h‖ := by gcongr
      _ = ‖f - h‖ := one_mul _
