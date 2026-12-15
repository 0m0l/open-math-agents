import OMAStatements.S_mo_320541
import Mathlib

open OMA.S_mo_320541 in
theorem OMA.solution : type_of% @OMA.S_mo_320541.main := by
  intro f g hf hg hmass
  -- basic facts about a positive periodic function
  have hcont : ∀ h : ℝ → ℝ, PositivePeriodic h → Continuous h := fun h hh => hh.1.continuous
  have hmpos : ∀ h : ℝ → ℝ, PositivePeriodic h → 0 < mass h := by
    intro h hh
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact ((hcont h hh).pow 2).intervalIntegrable _ _
    · intro x _; exact pow_pos (hh.2.2 x) 2
    · norm_num
  have hscale : ∀ h : ℝ → ℝ, PositivePeriodic h → ∀ c : ℝ, 0 < c →
      PositivePeriodic (fun y => c * h y) ∧ mass (fun y => c * h y) = c ^ 2 * mass h ∧
      energy (fun y => c * h y) = c ^ 2 * energy h - c ^ 2 * Real.log c * mass h := by
    intro h hh c hc
    obtain ⟨hcd, hper, hpos⟩ := hh
    have hdiff : Differentiable ℝ h := hcd.differentiable (by simp)
    have hc1 : Continuous h := hcd.continuous
    have hc2 : Continuous (deriv h) := hcd.continuous_deriv (by simp)
    have hc3 : Continuous (fun y => Real.log (h y)) := hc1.log (fun y => (hpos y).ne')
    refine ⟨⟨contDiff_const.mul hcd, fun y => by simp [hper y], fun y => mul_pos hc (hpos y)⟩,
      ?_, ?_⟩
    · unfold mass
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext y; ring
    · unfold energy mass
      have hd : deriv (fun y => c * h y) = fun y => c * deriv h y := by
        funext y; exact deriv_const_mul c (hdiff y)
      rw [hd]
      have e1 : ∫ x in (0 : ℝ)..1, (c * deriv h x) ^ 2 = c ^ 2 * ∫ x in (0 : ℝ)..1, (deriv h x) ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; funext y; ring
      have e2 : ∫ x in (0 : ℝ)..1, (c * h x) ^ 2 * Real.log (c * h x) =
          c ^ 2 * Real.log c * (∫ x in (0 : ℝ)..1, h x ^ 2) +
            c ^ 2 * (∫ x in (0 : ℝ)..1, h x ^ 2 * Real.log (h x)) := by
        have hfun : ∀ y, (c * h y) ^ 2 * Real.log (c * h y) =
            c ^ 2 * Real.log c * h y ^ 2 + c ^ 2 * (h y ^ 2 * Real.log (h y)) := by
          intro y; rw [Real.log_mul hc.ne' (hpos y).ne']; ring
        simp_rw [hfun]
        rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
        · exact (show Continuous (fun x => c ^ 2 * Real.log c * h x ^ 2) from
            continuous_const.mul (hc1.pow 2)).intervalIntegrable 0 1
        · exact (show Continuous (fun x => c ^ 2 * (h x ^ 2 * Real.log (h x))) from
            continuous_const.mul ((hc1.pow 2).mul hc3)).intervalIntegrable 0 1
      rw [e1, e2]; ring
  have hmf := hmpos f hf
  have hmg := hmpos g hg
  set mf := mass f
  set mg := mass g
  set A := energy f / mf
  set B := energy g / mg
  let Φ : ℝ → ℝ := fun x => x * A + (1 - x) * B +
    (Real.negMulLog x + Real.negMulLog (1 - x)) / 2 + x / 2 * Real.log mf + (1 - x) / 2 * Real.log mg
  have hΦ0 : Φ mf = energy f + energy g := by
    have h1 : 1 - mf = mg := by linarith
    simp only [Φ, h1, Real.negMulLog, A, B]
    field_simp
    ring
  -- strict concavity gives a better point
  set δ := min mf mg / 2 with hδ
  have hδpos : 0 < δ := by positivity
  have hδf : δ < mf := by have := min_le_left mf mg; linarith
  have hδg : δ < mg := by have := min_le_right mf mg; linarith
  have hconc : ∀ z : ℝ, δ < z →
      (Real.negMulLog (z - δ) + Real.negMulLog (z + δ)) / 2 < Real.negMulLog z := by
    intro z hz
    have := Real.strictConcaveOn_negMulLog.2
      (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ z - δ)) (Set.mem_Ici.mpr (by linarith : (0 : ℝ) ≤ z + δ))
      (by linarith : z - δ ≠ z + δ) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    have e : (1 / 2 : ℝ) • (z - δ) + (1 / 2 : ℝ) • (z + δ) = z := by
      simp only [smul_eq_mul]; ring
    rw [e] at this
    simp only [smul_eq_mul] at this
    linarith
  have hsum : Φ (mf - δ) + Φ (mf + δ) < 2 * Φ mf := by
    have c1 := hconc mf hδf
    have c2 := hconc (1 - mf) (by linarith)
    have e1 : 1 - (mf - δ) = (1 - mf) + δ := by ring
    have e2 : 1 - (mf + δ) = (1 - mf) - δ := by ring
    simp only [Φ, e1, e2]
    nlinarith [c1, c2]
  obtain ⟨x, hx0, hx1, hxlt⟩ : ∃ x : ℝ, 0 < x ∧ x < 1 ∧ Φ x < Φ mf := by
    by_cases h : Φ (mf - δ) < Φ mf
    · exact ⟨mf - δ, by linarith, by linarith, h⟩
    · exact ⟨mf + δ, by linarith, by linarith, by push Not at h; linarith⟩
  set s := Real.sqrt (x / mf)
  set t := Real.sqrt ((1 - x) / mg)
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos hx0 hmf)
  have ht : 0 < t := Real.sqrt_pos.mpr (div_pos (by linarith) hmg)
  have hs2 : s ^ 2 = x / mf := Real.sq_sqrt (div_pos hx0 hmf).le
  have ht2 : t ^ 2 = (1 - x) / mg := Real.sq_sqrt (div_pos (by linarith) hmg).le
  have hls : Real.log s = (Real.log x - Real.log mf) / 2 := by
    rw [Real.log_sqrt (div_pos hx0 hmf).le, Real.log_div hx0.ne' hmf.ne']
  have hlt : Real.log t = (Real.log (1 - x) - Real.log mg) / 2 := by
    rw [Real.log_sqrt (div_pos (by linarith) hmg).le, Real.log_div (by linarith) hmg.ne']
  obtain ⟨hu, hmu, heu⟩ := hscale f hf s hs
  obtain ⟨hv, hmv, hev⟩ := hscale g hg t ht
  refine ⟨_, _, hu, hv, ?_, ?_⟩
  · rw [hmu, hmv, hs2, ht2]; field_simp; ring
  · rw [heu, hev, ← hΦ0]
    refine lt_of_eq_of_lt ?_ hxlt
    simp only [Φ, Real.negMulLog, A, B]
    rw [hs2, ht2, hls, hlt]
    field_simp
    ring
