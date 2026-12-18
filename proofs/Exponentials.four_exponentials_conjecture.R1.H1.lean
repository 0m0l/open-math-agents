import OMAReductions.R_Exponentials_four_exponentials_conjecture_R1
import Mathlib

/-! Put `w = x₀ y₀`, `α = x₁ / x₀`, `β = y₁ / y₀`: linear independence makes `x₀, y₀ ≠ 0` and
`α, β` irrational, and the four exponentials become `exp (xᵢ yⱼ)`. -/

namespace FourExpBridge

lemma ne_rat (x : Fin 2 → ℂ) (hx : LinearIndependent ℚ x) :
    x 0 ≠ 0 ∧ ∀ q : ℚ, x 1 / x 0 ≠ (q : ℂ) := by
  have h0 : x 0 ≠ 0 := hx.ne_zero 0
  refine ⟨h0, fun q hq => ?_⟩
  have hx' : LinearIndependent ℚ ![x 0, x 1] := by
    convert hx using 1
    ext i; fin_cases i <;> rfl
  rw [LinearIndependent.pair_iff] at hx'
  have hq' : x 1 = q * x 0 := (div_eq_iff h0).mp hq
  have := hx' q (-1) (by
    rw [Rat.smul_def, Rat.smul_def]
    push_cast
    linear_combination (-1 : ℂ) * hq')
  norm_num at this

end FourExpBridge

theorem OMA.solution : OMA.R_Exponentials_four_exponentials_conjecture_R1.H1 := by
  intro h x y hx hy
  obtain ⟨hx0, hxq⟩ := FourExpBridge.ne_rat x hx
  obtain ⟨hy0, hyq⟩ := FourExpBridge.ne_rat y hy
  rcases h (x 0 * y 0) (x 1 / x 0) (y 1 / y 0) (mul_ne_zero hx0 hy0) hxq hyq with
    h1 | h1 | h1 | h1
  · exact ⟨0, 0, h1⟩
  · refine ⟨1, 0, ?_⟩
    rwa [show x 1 / x 0 * (x 0 * y 0) = x 1 * y 0 by field_simp <;> ring] at h1
  · refine ⟨0, 1, ?_⟩
    rwa [show y 1 / y 0 * (x 0 * y 0) = x 0 * y 1 by field_simp <;> ring] at h1
  · refine ⟨1, 1, ?_⟩
    rwa [show x 1 / x 0 * (y 1 / y 0) * (x 0 * y 0) = x 1 * y 1 by field_simp <;> ring] at h1
