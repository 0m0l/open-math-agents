import OMAStatements.S_mo_265257
import Mathlib

open MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_265257.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Pointwise Willmore–Gauss–Bonnet identity.
    intro k1 k2
    refine ⟨by ring, by nlinarith [sq_nonneg (k1 - k2)], ?_⟩
    constructor
    · intro h; nlinarith
    · intro h; subst h; ring
  · -- 2. Scale covariance of Helfrich energy and scale invariance of Willmore energy.
    intro α _ μ H H0 lam hlam
    have hscale : ∀ c : ℝ,
        (∫ x, (lam⁻¹ * H x - c) ^ 2 ∂(ENNReal.ofReal (lam ^ 2) • μ)) =
          ∫ x, (H x - lam * c) ^ 2 ∂μ := by
      intro c
      rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hlam.le 2), smul_eq_mul,
        ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      field_simp [hlam.ne']
    exact ⟨hscale H0, by simpa using hscale 0⟩
  · -- 3. Round sphere Helfrich/Willmore energy.
    intro H0 R hR
    have hform : ∀ r : ℝ, 0 < r →
        4 * Real.pi * r ^ 2 * (1 / r - H0) ^ 2 = 4 * Real.pi * (1 - H0 * r) ^ 2 := by
      intro r hr; field_simp [hr.ne']
    refine ⟨hform R hR, fun h0 => by dsimp only; rw [hform R hR, h0]; ring, ?_, ?_⟩
    · intro hpos
      dsimp only
      rw [hform R hR]
      refine ⟨by positivity, ?_⟩
      constructor
      · intro hz
        have hsq : (1 - H0 * R) ^ 2 = 0 := by nlinarith [Real.pi_pos]
        have h1 : 1 - H0 * R = 0 := sq_eq_zero_iff.mp hsq
        field_simp [hpos.ne']; linarith
      · intro hReq; rw [hReq]; field_simp [hpos.ne']; ring
    · intro hneg
      refine ⟨?_, ?_⟩
      · dsimp only
        rw [hform R hR]
        have hgt : 1 < 1 - H0 * R := by nlinarith
        have hsq : 1 < (1 - H0 * R) ^ 2 := by nlinarith
        nlinarith [Real.pi_pos]
      · intro a ha b hb hab
        dsimp only
        rw [hform a ha, hform b hb]
        have ha1 : 1 < 1 - H0 * a := by nlinarith [Set.mem_Ioi.mp ha]
        have hab1 : 1 - H0 * a < 1 - H0 * b := by nlinarith
        have hsq : (1 - H0 * a) ^ 2 < (1 - H0 * b) ^ 2 := by nlinarith
        nlinarith [Real.pi_pos]
  · -- 4. Cylinder neck Helfrich energy and narrow-neck blow-up.
    intro H0 r L hr hL
    have hform : ∀ s : ℝ, 0 < s →
        2 * Real.pi * s * L * (1 / (2 * s) - H0) ^ 2 =
          Real.pi * L / (2 * s) * (1 - 2 * H0 * s) ^ 2 := by
      intro s hs; field_simp [hs.ne']
    refine ⟨hform r hr, ?_, ?_⟩
    · intro hpos
      dsimp only
      rw [hform (1 / (2 * H0)) (by positivity)]
      field_simp [hpos.ne']; ring
    · -- Eventually |2 H₀ s| ≤ 1/2, so (1 - 2 H₀ s)² ≥ 1/4 and Ecyl(s) ≥ π L / (8 s) → ∞.
      have hsmall : ∀ᶠ s : ℝ in 𝓝[>] 0, |2 * H0 * s| ≤ 1 / 2 := by
        have hcont : Tendsto (fun s : ℝ => |2 * H0 * s|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc : Continuous (fun s : ℝ => |2 * H0 * s|) := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        exact hcont.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      have hdiv_top : Tendsto (fun s : ℝ => (Real.pi * L / 8) * s⁻¹) (𝓝[>] 0) atTop :=
        tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity)
      refine tendsto_atTop_mono' _ ?_ hdiv_top
      filter_upwards [hsmall, self_mem_nhdsWithin] with s hsm (hs : 0 < s)
      rw [hform s hs]
      have h1 : 1 / 2 ≤ 1 - 2 * H0 * s := by linarith [(abs_le.mp hsm).2]
      have hsq : (1 / 4 : ℝ) ≤ (1 - 2 * H0 * s) ^ 2 := by nlinarith
      calc (Real.pi * L / 8) * s⁻¹
          = (Real.pi * L / (2 * s)) * (1 / 4) := by field_simp [hs.ne']; ring
        _ ≤ (Real.pi * L / (2 * s)) * (1 - 2 * H0 * s) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
  · -- 5. Two-sphere dumbbell with infinitesimally narrow neck at fixed volume.
    intro H0 R hR
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) := by positivity
    have h2cube : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 3 = 2 := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    have h2gt1 : (1 : ℝ) < (2 : ℝ) ^ (1 / 3 : ℝ) :=
      Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 3)
    have h2lt2 : (2 : ℝ) ^ (1 / 3 : ℝ) < 2 := by
      have : (2 : ℝ) ^ (1 / 3 : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
      simpa using this
    let r2 : ℝ := R / (2 : ℝ) ^ (1 / 3 : ℝ)
    have hr2_pos : 0 < r2 := div_pos hR h2pos
    refine ⟨fun s1 s2 hs1 hs2 => ⟨by field_simp [hs1.ne', hs2.ne']; ring, by linarith [Real.pi_pos]⟩,
      ?_, ?_, ?_⟩
    · rw [div_pow, h2cube]; ring
    · rw [div_pow]
      have hsq_lt : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 < 2 := by
        have h1 : ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (2 : ℝ) ^ (2 / 3 : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        rw [h1]
        have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 / 3 : ℝ) < 1)
        simpa using this
      have hratio : 1 < 2 / ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := (one_lt_div (pow_pos h2pos 2)).mpr hsq_lt
      calc 4 * Real.pi * R ^ 2
          = 4 * Real.pi * R ^ 2 * 1 := (mul_one _).symm
        _ < 4 * Real.pi * R ^ 2 * (2 / ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2) :=
            mul_lt_mul_of_pos_left hratio (by positivity)
        _ = 4 * Real.pi * (R ^ 2 / ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2) +
              4 * Real.pi * (R ^ 2 / ((2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2) := by ring
    · intro hH0
      dsimp only [r2]
      rw [hH0]
      constructor
      · field_simp [hR.ne', h2pos.ne']; ring
      · have hne : (1 : ℝ) - (2 : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := by linarith
        have h1 : 4 * Real.pi * R ^ 2 * (1 / R - (2 : ℝ) ^ (1 / 3 : ℝ) / R) ^ 2 =
            4 * Real.pi * (1 - (2 : ℝ) ^ (1 / 3 : ℝ)) ^ 2 := by field_simp [hR.ne']
        rw [h1]; exact mul_pos (by positivity) (sq_pos_of_ne_zero hne)
  · -- 6. Willmore lower bound from Gauss–Bonnet.
    intro α _ μ k1 k2 hiH hiK hGB
    rw [← hGB]
    exact integral_mono hiK hiH fun x => by nlinarith [sq_nonneg (k1 x - k2 x)]
