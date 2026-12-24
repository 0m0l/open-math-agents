import OMAStatements.S_mo_468544
import Mathlib
-- Credit: @pankajarm

open OMA.S_mo_468544

namespace OMA.X468544

lemma ac_pos : 0 < a - c := by
  unfold a c
  have h2 : (1:ℝ) < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

lemma crest (x : ℝ) (hs : Real.sin (2 * x) = 1) (hc : Real.cos (2 * x) = 0) :
    gap x = a - c ∧ cx x = x ∧ cy x = a + c ∧ cy' x = 0 ∧ OMA.S_mo_468544.grade x = 0 ∧
      cy'' x = -c / (a - c) ^ 2 ∧
      kineticFactor x = (1 + c / (a - c)) ^ 2 + (3 / 16 : ℝ) / (a - c) ^ 2 := by
  have hp := ac_pos
  have hg : gap x = a - c := by simp [gap, hs]
  have hgr : OMA.S_mo_468544.grade x = 0 := by simp [OMA.S_mo_468544.grade, hc]
  have hvx : vx x = 0 := by simp [vx, hgr]
  have hvy : vy x = 1 := by
    simp only [vy, hs, hg, mul_one]; field_simp
  refine ⟨hg, ?_, ?_, ?_, hgr, ?_, ?_⟩
  · simp [cx, hvx]
  · simp [cy, hvy]
  · simp [cy', hvx]
  · simp [cy'', hvy, hvx, hg]
  · simp [kineticFactor, cx', cy', hvx, hvy, hg]

theorem key : ∀ g θ : ℝ, 0 < g → 0 < Real.sin θ →
      ¬ ∃ (x₀ E : ℝ) (u : ℝ → ℝ),
        ∀ x > x₀, 0 ≤ u x ∧ DifferentiableAt ℝ u x ∧
          u x / 2 * kineticFactor x + potential g θ x = E ∧
          0 ≤ normalReaction g θ u x := by
  intro g θ hg hsθ ⟨x₀, E, u, h⟩
  have hp := ac_pos
  have hcpos : (0:ℝ) < c := by unfold c; norm_num
  set K0 : ℝ := (1 + c / (a - c)) ^ 2 + (3 / 16 : ℝ) / (a - c) ^ 2 with hK0
  have hK0pos : 0 < K0 := by positivity
  set M : ℝ := g * Real.cos θ * (a - c) ^ 2 / c with hM
  set B : ℝ := M * K0 / 2 + g * (a + c) * Real.cos θ - E with hB
  set T : ℝ := max x₀ (B / (g * Real.sin θ)) with hT
  obtain ⟨k, hk⟩ := exists_nat_gt (T / Real.pi)
  set x : ℝ := Real.pi / 4 + k * Real.pi with hx
  have hxT : T < x := by
    have := Real.pi_pos
    have : T < k * Real.pi := by rwa [div_lt_iff₀ this] at hk
    linarith [Real.pi_pos]
  have h2x : 2 * x = Real.pi / 2 + k * (2 * Real.pi) := by rw [hx]; ring
  have hs : Real.sin (2 * x) = 1 := by
    rw [h2x, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hc : Real.cos (2 * x) = 0 := by
    rw [h2x, Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  obtain ⟨hg', hcx, hcy, hcy', hgr, hcy'', hkf⟩ := crest x hs hc
  have hx0 : x > x₀ := lt_of_le_of_lt (le_max_left _ _) hxT
  obtain ⟨hu0, -, hE, hN⟩ := h x hx0
  rw [hkf] at hE
  simp only [potential, hcx, hcy] at hE
  simp only [normalReaction, hcy', hgr, hcy''] at hN
  have huM : u x ≤ M := by
    rw [hM, le_div_iff₀ hcpos]
    have hq : 0 < (a - c) ^ 2 := by positivity
    have : c / (a - c) ^ 2 * u x ≤ g * Real.cos θ := by
      have := hN; ring_nf at this ⊢; linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hq] at this
    linarith
  have hxB : x * (g * Real.sin θ) ≤ B := by
    have : u x * K0 ≤ M * K0 := mul_le_mul_of_nonneg_right huM hK0pos.le
    rw [hB]; nlinarith
  have hgs : 0 < g * Real.sin θ := mul_pos hg hsθ
  have : x ≤ B / (g * Real.sin θ) := by rw [le_div_iff₀ hgs]; exact hxB
  have : x ≤ T := le_trans this (le_max_right _ _)
  linarith

end OMA.X468544

theorem OMA.solution : type_of% @OMA.S_mo_468544.main := OMA.X468544.key
