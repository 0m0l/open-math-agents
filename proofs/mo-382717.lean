import OMAStatements.S_mo_382717
import Mathlib
open OMA.S_mo_382717

/-! Write `F = f / (2 ω₀)` and `D = δ + 3 β a² / (8 ω₀)`. The hypotheses say `γ a = F sin Ψ`
and `D a = F cos Ψ`; adding squares gives `(γ² + D²) a² = F²`. Then `(γ a)² ≤ F²` gives the
amplitude bound, with equality exactly when `D² a² = 0`, i.e. `D = 0`. -/

namespace MO382717

theorem key (γ ω₀ δ β f a Ψ : ℝ) (hω : 0 < ω₀) (ha : 0 < a)
    (h1 : -γ * a + (f / (2 * ω₀)) * Real.sin Ψ = 0)
    (h2 : δ + (3 * β * a ^ 2) / (8 * ω₀) - (f / (2 * ω₀ * a)) * Real.cos Ψ = 0) :
    (γ ^ 2 + (δ + (3 * β * a ^ 2) / (8 * ω₀)) ^ 2) * a ^ 2 = (f / (2 * ω₀)) ^ 2 := by
  set D := δ + (3 * β * a ^ 2) / (8 * ω₀)
  have hs : γ * a = f / (2 * ω₀) * Real.sin Ψ := by linarith
  have hc : D * a = f / (2 * ω₀) * Real.cos Ψ := by
    have : D = f / (2 * ω₀ * a) * Real.cos Ψ := by linarith
    rw [this]; field_simp
  have := Real.sin_sq_add_cos_sq Ψ
  calc (γ ^ 2 + D ^ 2) * a ^ 2 = (γ * a) ^ 2 + (D * a) ^ 2 := by ring
    _ = (f / (2 * ω₀)) ^ 2 * (Real.sin Ψ ^ 2 + Real.cos Ψ ^ 2) := by rw [hs, hc]; ring
    _ = (f / (2 * ω₀)) ^ 2 := by rw [this, mul_one]

end MO382717

theorem OMA.solution : type_of% @OMA.S_mo_382717.main := by
  intro γ ω₀ δ β f a Ψ hγ hω ha h1 h2
  have K := MO382717.key γ ω₀ δ β f a Ψ hω ha h1 h2
  set D := δ + (3 * β * a ^ 2) / (8 * ω₀) with hD
  have hF : |f| / (2 * ω₀ * γ) = |f / (2 * ω₀)| / γ := by
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * ω₀)]; field_simp
  have hγa : 0 ≤ γ * a := by positivity
  have hsq : (γ * a) ^ 2 + (D * a) ^ 2 = |f / (2 * ω₀)| ^ 2 := by rw [sq_abs, ← K]; ring
  refine ⟨K, ?_, ?_⟩
  · rw [hF, le_div_iff₀ hγ, mul_comm]
    nlinarith [sq_nonneg (D * a), abs_nonneg (f / (2 * ω₀))]
  · rw [hF, eq_div_iff hγ.ne', mul_comm]
    constructor
    · intro he
      rw [he] at hsq
      have : (D * a) ^ 2 = 0 := by linarith
      have hDa : D * a = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      have hD0 : D = 0 := by
        rcases mul_eq_zero.mp hDa with h | h
        · exact h
        · exact absurd h ha.ne'
      rw [hD] at hD0; rw [neg_div]; linarith
    · intro hδ
      have hD0 : D = 0 := by rw [hD, hδ]; ring
      rw [hD0] at hsq
      have h0 : (γ * a) ^ 2 = |f / (2 * ω₀)| ^ 2 := by linarith
      have hF0 := abs_nonneg (f / (2 * ω₀))
      exact le_antisymm (by nlinarith) (by nlinarith)
