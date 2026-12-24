import OMAStatements.S_mo_302691
import Mathlib
open Real

theorem OMA.solution : type_of% @OMA.S_mo_302691.main := by
  intro G _ δ hpos hne
  obtain ⟨g0, hg0⟩ := hne
  have hL : log (δ g0) ≠ 0 := log_ne_zero_of_pos_of_ne_one (hpos g0) hg0
  let D : G →* ℂ :=
    { toFun := fun g => Complex.exp (((π / log (δ g0) * log (δ g) : ℝ) : ℂ) * Complex.I)
      map_one' := by simp
      map_mul' := by
        intro a b
        simp only [map_mul]
        rw [log_mul (hpos a).ne' (hpos b).ne', ← Complex.exp_add]
        congr 1
        push_cast
        ring }
  refine ⟨D, g0, ?_⟩
  show Complex.exp (((π / log (δ g0) * log (δ g0) : ℝ) : ℂ) * Complex.I) = -1
  rw [div_mul_cancel₀ _ hL]
  exact Complex.exp_pi_mul_I
