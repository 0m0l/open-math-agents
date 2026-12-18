import OMAStatements.S_mo_246926
import Mathlib

namespace OMA.MO246926

open OMA.S_mo_246926

open OMA.S_mo_246926

theorem main' : 
    (∀ {G M : Type} [Group G] [MetricSpace M] [MulAction G M] [IsIsometricSMul G M]
      (x y : M) (S : Set M) (r : ℝ),
      IsSlice (G := G) x S →
      Metric.ball x r ⊆ S →
      (∀ g : G, ¬ (MulAction.stabilizer G y ≤ MulAction.stabilizer G (g • x))) →
      ∀ g : G, r ≤ dist (g • x) y) ∧
    (¬ ∃ ε : ℝ, 0 < ε ∧
      ∀ x : ℂ, x ≠ 0 → ∃ S : Set ℂ, IsSlice (G := Circle) x S ∧ Metric.ball x ε ⊆ S)
    := by
  constructor
  · intro G M _ _ _ _ x y S r hS hball hstab g
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨-, -, h3⟩ := hS
    have hs : g⁻¹ • y ∈ S := by
      apply hball
      rw [Metric.mem_ball, ← dist_smul g, smul_inv_smul, dist_comm]
      exact hlt
    refine hstab g fun k hk => ?_
    have hk' : k • y = y := hk
    have h4 : g⁻¹ * k * g ∈ MulAction.stabilizer G x := by
      refine h3 _ _ hs ?_
      rw [mul_smul, mul_smul, smul_inv_smul, hk']
      exact hs
    rw [MulAction.mem_stabilizer_iff] at h4 ⊢
    calc k • g • x = g • (g⁻¹ * k * g) • x := by rw [mul_smul, mul_smul, smul_inv_smul]
      _ = g • x := by rw [h4]
  · rintro ⟨ε, hε, h⟩
    obtain ⟨x, hx0, hxn⟩ : ∃ x : ℂ, x ≠ 0 ∧ dist (-x) x < ε := by
      have h2 : (0 : ℝ) < ε / 2 := by positivity
      refine ⟨((ε / 4 : ℝ) : ℂ), Complex.ofReal_ne_zero.mpr (by positivity), ?_⟩
      have e : -((ε / 4 : ℝ) : ℂ) - ((ε / 4 : ℝ) : ℂ) = ((-(ε / 2) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [dist_eq_norm, e, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos h2]
      linarith
    obtain ⟨S, ⟨hxS, -, h3⟩, hball⟩ := h x hx0
    have key : (-1 : Circle) • x = -x := by
      rw [Circle.smul_def]
      simp
    have h4 := h3 (-1) x hxS (by
      rw [key]
      exact hball (Metric.mem_ball.mpr hxn))
    rw [MulAction.mem_stabilizer_iff, key] at h4
    exact hx0 (by linear_combination (-(1 / 2 : ℂ)) * h4)

end OMA.MO246926

theorem OMA.solution : type_of% @OMA.S_mo_246926.main := by
  exact OMA.MO246926.main'
