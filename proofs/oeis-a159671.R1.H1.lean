import OMAReductions.R_oeis_a159671_R1

-- Step oeis-a159671.R1.H1: hypothesis H1 of reduction oeis-a159671.R1
-- Credit: @scipher888
-- Rademacher's 1943 upper bound for Landau's constant via the universal covering map
-- of ℂ \ Λ built from H'(z) = η(z)^4, Ramanujan's Serre derivative identities on E₄, E₆,
-- and the Weierstrass ℘-function of the equilateral lattice ℤ + ρ ℤ.

noncomputable section

open Complex Real Filter MeasureTheory Set Metric Topology Function
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries Derivative MatrixGroups
open scoped Real Topology BigOperators ModularForm

namespace RademacherLandau

/-! ### Section 1: Beta Integral (Real Form) and Gamma Ratio Identity -/

private lemma real_betaIntegral_eq_gamma {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (∫ x : ℝ in (0 : ℝ)..1, x ^ (u - 1) * (1 - x) ^ (v - 1)) =
      Real.Gamma u * Real.Gamma v / Real.Gamma (u + v) := by
  have huC : 0 < ((u : ℂ)).re := by simpa using hu
  have hvC : 0 < ((v : ℂ)).re := by simpa using hv
  have hB := Complex.Gamma_mul_Gamma_eq_betaIntegral huC hvC
  have hGamma : (Complex.Gamma (u : ℂ) * Complex.Gamma (v : ℂ)) =
      Complex.Gamma ((u + v : ℝ) : ℂ) * Complex.betaIntegral (u : ℂ) (v : ℂ) := by
    simpa [Complex.ofReal_add] using hB
  have hne : Real.Gamma (u + v) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hInt : Complex.betaIntegral (u : ℂ) (v : ℂ) =
      ↑(∫ x : ℝ in (0 : ℝ)..1, x ^ (u - 1) * (1 - x) ^ (v - 1)) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr_ae
    filter_upwards with x hx
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hx0 : 0 ≤ x := hx.1.le
    have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
    rw [show ((u : ℂ) - 1) = ((u - 1 : ℝ) : ℂ) by push_cast; rfl,
        show ((v : ℂ) - 1) = ((v - 1 : ℝ) : ℂ) by push_cast; rfl,
        show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_mul, ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow hx1]
  rw [hInt] at hGamma
  have hRe := congrArg Complex.re hGamma
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at hRe
  rw [eq_div_iff hne, mul_comm]
  exact hRe.symm

private lemma intervalIntegrable_real_beta {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntervalIntegrable (fun x : ℝ => x ^ (u - 1) * (1 - x) ^ (v - 1)) volume 0 1 := by
  have hC := Complex.betaIntegral_convergent (u := (u : ℂ)) (v := (v : ℂ))
    (by simpa using hu) (by simpa using hv)
  have hRe : IntervalIntegrable (fun x : ℝ => ((x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)).re) volume 0 1 :=
    ⟨Complex.reCLM.integrable_comp hC.1, Complex.reCLM.integrable_comp hC.2⟩
  refine hRe.congr_ae ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with x hx
  rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : 0 ≤ 1 - x := sub_nonneg.mpr hx.2
  change ((x : ℂ) ^ ((u : ℂ) - 1) * (1 - (x : ℂ)) ^ ((v : ℂ) - 1)).re = _
  rw [show ((u : ℂ) - 1) = ((u - 1 : ℝ) : ℂ) by push_cast; rfl,
      show ((v : ℂ) - 1) = ((v - 1 : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (x : ℂ)) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow hx1, ← Complex.ofReal_mul,
      Complex.ofReal_re]

private lemma gamma_ratio_identity :
    let B₁ : ℝ := Real.Gamma (1 / 3) * Real.Gamma (1 / 6) / Real.Gamma (1 / 2)
    let B₂ : ℝ := Real.Gamma (1 / 6) * Real.Gamma (1 / 2) / Real.Gamma (2 / 3)
    let g₃_16 : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) / 3 * B₂
    let eta4_rho : ℝ := Real.sqrt 3 * g₃_16 ^ 2 / (4 * Real.pi ^ 2)
    (B₁ / (4 * Real.pi * Real.sqrt 3)) / (eta4_rho * Real.sqrt 3) =
      Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) := by
  intro B₁ B₂ g₃_16 eta4_rho
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 3 : ℝ)
  have href := Real.Gamma_mul_Gamma_one_sub (1 / 3 : ℝ)
  have h12 : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have hsin : Real.sin (Real.pi * (1 / 3)) = Real.sqrt 3 / 2 := by
    rw [show Real.pi * (1 / 3) = Real.pi / 3 by ring, Real.sin_pi_div_three]
  rw [show (1 : ℝ) / 3 + 1 / 2 = 5 / 6 by norm_num,
      show (2 : ℝ) * (1 / 3) = 2 / 3 by norm_num,
      show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num] at hdup
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, hsin] at href
  have hG13 : Real.Gamma (1 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG23 : Real.Gamma (2 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG16 : Real.Gamma (1 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hG56 : Real.Gamma (5 / 6 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsqpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have h2cube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hsqpi2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hsq32 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrel : Real.Gamma (5 / 6 : ℝ) * (2 * Real.pi) =
      Real.sqrt 3 * Real.Gamma (2 / 3 : ℝ) ^ 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt Real.pi := by
    have h1 : Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * Real.Gamma (5 / 6) =
        Real.Gamma (2 / 3) ^ 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt Real.pi := by
      calc Real.Gamma (1 / 3) * Real.Gamma (2 / 3) * Real.Gamma (5 / 6)
          = Real.Gamma (2 / 3) * (Real.Gamma (1 / 3) * Real.Gamma (5 / 6)) := by ring
        _ = Real.Gamma (2 / 3) * (Real.Gamma (2 / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt Real.pi) := by
            rw [hdup]
        _ = _ := by ring
    rw [href] at h1
    have h2 : Real.pi / (Real.sqrt 3 / 2) * Real.Gamma (5 / 6) * Real.sqrt 3 =
        Real.Gamma (5 / 6) * (2 * Real.pi) := by field_simp [hsq3]
    calc Real.Gamma (5 / 6) * (2 * Real.pi)
        = Real.pi / (Real.sqrt 3 / 2) * Real.Gamma (5 / 6) * Real.sqrt 3 := h2.symm
      _ = (Real.Gamma (2 / 3) ^ 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt Real.pi) * Real.sqrt 3 := by
          rw [h1]
      _ = _ := by ring
  dsimp only [B₁, B₂, g₃_16, eta4_rho]
  rw [h12]
  field_simp [hG13, hG23, hG16, hpi, hsqpi, hsq3, h2pow]
  -- Reduce both sides using hrel, h2cube, hsqpi2, hsq32
  have h2eq : 2 * (Real.sqrt Real.pi ^ 3 * Real.sqrt 3 ^ 3 * ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 * Real.Gamma (5 / 6)) =
      2 * (3 ^ 2 * Real.pi * Real.Gamma (2 / 3) ^ 2) := by
    calc 2 * (Real.sqrt Real.pi ^ 3 * Real.sqrt 3 ^ 3 * ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 * Real.Gamma (5 / 6))
        = (Real.sqrt Real.pi ^ 2) * Real.sqrt Real.pi * (Real.sqrt 3 ^ 2) * Real.sqrt 3 *
            ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 * (Real.Gamma (5 / 6) * 2) := by ring
      _ = Real.pi * Real.sqrt Real.pi * 3 * Real.sqrt 3 *
            ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 * (Real.Gamma (5 / 6) * 2) := by rw [hsqpi2, hsq32]
      _ = 3 * Real.sqrt 3 * Real.sqrt Real.pi * ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 *
            (Real.Gamma (5 / 6) * (2 * Real.pi)) := by ring
      _ = 3 * Real.sqrt 3 * Real.sqrt Real.pi * ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 *
            (Real.sqrt 3 * Real.Gamma (2 / 3) ^ 2 * (2 : ℝ) ^ ((1 : ℝ) / 3) * Real.sqrt Real.pi) := by rw [hrel]
      _ = 3 * (Real.sqrt 3 ^ 2) * (Real.sqrt Real.pi ^ 2) *
            (((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) * Real.Gamma (2 / 3) ^ 2 := by ring
      _ = 3 * 3 * Real.pi * 2 * Real.Gamma (2 / 3) ^ 2 := by rw [hsq32, hsqpi2, h2cube]
      _ = 2 * (3 ^ 2 * Real.pi * Real.Gamma (2 / 3) ^ 2) := by ring
  linarith

/-! ### Section 2: Sixth Root of Unity ω, Basepoint ρ, and Hexagonal Lattice Covering -/

private def omega : ℂ := Complex.exp (Real.pi * I / 3)

private lemma omega_eq : omega = (1 / 2 : ℂ) + I * (Real.sqrt 3 / 2 : ℝ) := by
  rw [omega, show (Real.pi : ℂ) * I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

private lemma omega_re : omega.re = 1 / 2 := by
  rw [omega_eq]; simp

private lemma omega_im : omega.im = Real.sqrt 3 / 2 := by
  rw [omega_eq]; simp

private lemma omega_sq : omega ^ 2 = omega - 1 := by
  rw [omega_eq]
  apply Complex.ext
  · simp [pow_two, Complex.mul_re]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  · simp [pow_two, Complex.mul_im]; ring

private lemma omega_pow_six : omega ^ 6 = 1 := by
  rw [omega, ← Complex.exp_nat_mul]
  rw [show (6 : ℕ) * (Real.pi * I / 3) = 2 * Real.pi * I by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

private lemma norm_omega : ‖omega‖ = 1 := by
  rw [omega, show (Real.pi : ℂ) * I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma norm_one_add_omega : ‖(1 : ℂ) + omega‖ = Real.sqrt 3 := by
  have hsq : ‖(1 : ℂ) + omega‖ ^ 2 = 3 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [omega_re, omega_im]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private def rhoC : ℂ := -(1 / 2 : ℂ) + I * (Real.sqrt 3 / 2 : ℝ)

private lemma rhoC_im : rhoC.im = Real.sqrt 3 / 2 := by
  simp [rhoC]

private lemma rhoC_im_pos : 0 < rhoC.im := by
  rw [rhoC_im]; positivity

private def rho : ℍ := ⟨rhoC, rhoC_im_pos⟩

private lemma rhoC_add_one : rhoC + 1 = omega := by
  rw [rhoC, omega_eq]; ring

private lemma neg_inv_rhoC_add_one : -(1 : ℂ) / (rhoC + 1) = rhoC := by
  rw [rhoC_add_one]
  have hne : omega ≠ 0 := by rw [omega]; exact Complex.exp_ne_zero _
  rw [div_eq_iff hne]
  have h : rhoC = omega - 1 := by rw [← rhoC_add_one]; ring
  rw [h]
  linear_combination -omega_sq

private def hexLattice (u₀ : ℂ) : Set ℂ :=
  {z : ℂ | ∃ m n : ℤ, z = (m : ℂ) * u₀ + (n : ℂ) * (omega * u₀)}

private lemma zero_mem_hexLattice (u₀ : ℂ) : (0 : ℂ) ∈ hexLattice u₀ :=
  ⟨0, 0, by simp⟩

private lemma hexLattice_mul_omega {u₀ z : ℂ} (hz : z ∈ hexLattice u₀) :
    omega * z ∈ hexLattice u₀ := by
  rcases hz with ⟨m, n, rfl⟩
  refine ⟨-n, m + n, ?_⟩
  push_cast
  linear_combination (n : ℂ) * u₀ * omega_sq

private lemma hexLattice_mul_omega_iff {u₀ z : ℂ} :
    omega * z ∈ hexLattice u₀ ↔ z ∈ hexLattice u₀ := by
  constructor
  · intro h
    have h6 : omega ^ 5 * (omega * z) ∈ hexLattice u₀ := by
      have h1 := hexLattice_mul_omega h
      have h2 := hexLattice_mul_omega h1
      have h3 := hexLattice_mul_omega h2
      have h4 := hexLattice_mul_omega h3
      have h5 := hexLattice_mul_omega h4
      convert h5 using 1; ring
    have heq : omega ^ 5 * (omega * z) = z := by
      calc omega ^ 5 * (omega * z) = omega ^ 6 * z := by ring
        _ = 1 * z := by rw [omega_pow_six]
        _ = z := one_mul z
    rwa [heq] at h6
  · exact hexLattice_mul_omega

private lemma hexLattice_neg_add_iff {u₀ z : ℂ} :
    -z + u₀ ∈ hexLattice u₀ ↔ z ∈ hexLattice u₀ := by
  constructor
  · rintro ⟨m, n, h⟩
    refine ⟨1 - m, -n, ?_⟩
    push_cast
    linear_combination -h
  · rintro ⟨m, n, rfl⟩
    refine ⟨1 - m, -n, ?_⟩
    push_cast; ring

private lemma norm_sq_add_mul_omega (a b : ℝ) :
    ‖(a : ℂ) + (b : ℂ) * omega‖ ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    omega_re, omega_im, Complex.add_im, Complex.mul_im]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma norm_ge_of_mem_hexLattice_ne_zero {u₀ z : ℂ}
    (hz : z ∈ hexLattice u₀) (hne : z ≠ 0) : ‖u₀‖ ≤ ‖z‖ := by
  rcases hz with ⟨m, n, rfl⟩
  have hmn : m ≠ 0 ∨ n ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (by simp [h.1, h.2])
  have hfactor : (m : ℂ) * u₀ + (n : ℂ) * (omega * u₀) = ((m : ℂ) + (n : ℂ) * omega) * u₀ := by
    ring
  rw [hfactor, norm_mul]
  suffices h1 : 1 ≤ ‖(m : ℂ) + (n : ℂ) * omega‖ by
    simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg u₀)
  have hsq : 1 ≤ ‖(m : ℂ) + (n : ℂ) * omega‖ ^ 2 := by
    have heq := norm_sq_add_mul_omega (m : ℝ) (n : ℝ)
    simp only [Complex.ofReal_intCast] at heq
    rw [heq]
    have hint : (1 : ℤ) ≤ m ^ 2 + m * n + n ^ 2 := by
      have h4 : (4 : ℤ) * (m ^ 2 + m * n + n ^ 2) = (2 * m + n) ^ 2 + 3 * n ^ 2 := by ring
      rcases hmn with hm | hn
      · by_cases hn0 : n = 0
        · subst hn0; nlinarith [sq_pos_of_ne_zero hm]
        · nlinarith [sq_nonneg (2 * m + n), sq_pos_of_ne_zero hn0]
      · nlinarith [sq_nonneg (2 * m + n), sq_pos_of_ne_zero hn]
    exact_mod_cast hint
  nlinarith [norm_nonneg ((m : ℂ) + (n : ℂ) * omega)]

private lemma unit_rhombus_cover (a b : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    ∃ p q : ℤ, ‖((a - p : ℝ) : ℂ) + ((b - q : ℝ) : ℂ) * omega‖ ^ 2 ≤ 1 / 3 := by
  have corner : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 2 * x + y ≤ 1 → x + 2 * y ≤ 1 →
      x ^ 2 + x * y + y ^ 2 ≤ 1 / 3 := by
    intro x y hx hy h1 h2
    nlinarith
  by_cases hab : a + b ≤ 1
  · by_cases h1 : 2 * a + b ≤ 1
    · by_cases h2 : a + 2 * b ≤ 1
      · refine ⟨0, 0, ?_⟩
        rw [norm_sq_add_mul_omega]; simpa using corner a b ha0 hb0 h1 h2
      · refine ⟨0, 1, ?_⟩
        rw [norm_sq_add_mul_omega]
        have := corner a (1 - a - b) ha0 (by linarith) (by linarith) (by linarith)
        nlinarith
    · by_cases h3 : a ≥ b
      · refine ⟨1, 0, ?_⟩
        rw [norm_sq_add_mul_omega]
        have := corner (1 - a - b) b (by linarith) hb0 (by linarith) (by linarith)
        nlinarith
      · refine ⟨0, 1, ?_⟩
        rw [norm_sq_add_mul_omega]
        have := corner a (1 - a - b) ha0 (by linarith) (by linarith) (by linarith)
        nlinarith
  · -- Upper triangle `a + b ≥ 1`: apply the lower triangle to `a' = 1 - a`, `b' = 1 - b`
    set a' := 1 - a
    set b' := 1 - b
    have ha'0 : 0 ≤ a' := by linarith
    have hb'0 : 0 ≤ b' := by linarith
    have hab' : a' + b' ≤ 1 := by linarith
    by_cases h1 : 2 * a' + b' ≤ 1
    · by_cases h2 : a' + 2 * b' ≤ 1
      · refine ⟨1, 1, ?_⟩
        rw [norm_sq_add_mul_omega]
        have := corner a' b' ha'0 hb'0 h1 h2
        nlinarith
      · refine ⟨1, 0, ?_⟩
        rw [norm_sq_add_mul_omega]
        have := corner a' (1 - a' - b') ha'0 (by linarith) (by linarith) (by linarith)
        nlinarith
    · by_cases h3 : a' ≥ b'
      · refine ⟨0, 1, ?_⟩
        rw [norm_sq_add_mul_omega]
        have := corner (1 - a' - b') b' (by linarith) hb'0 (by linarith) (by linarith)
        nlinarith
      · refine ⟨1, 0, ?_⟩
        rw [norm_sq_add_mul_omega]
        have := corner a' (1 - a' - b') ha'0 (by linarith) (by linarith) (by linarith)
        nlinarith

private lemma exists_mem_hexLattice_dist_le {u₀ : ℂ} (hu : u₀ ≠ 0) (c : ℂ) :
    ∃ z ∈ hexLattice u₀, dist z c ≤ ‖u₀‖ / Real.sqrt 3 := by
  have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  set w : ℂ := c / u₀
  set y : ℝ := 2 * w.im / Real.sqrt 3
  set x : ℝ := w.re - y / 2
  have hw : w = (x : ℂ) + (y : ℂ) * omega := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        omega_re, omega_im, zero_mul, sub_zero, x]; ring
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        omega_re, omega_im, zero_mul, add_zero, zero_add, y]
      field_simp [hsq3.ne']
  set m : ℤ := ⌊x⌋
  set n : ℤ := ⌊y⌋
  have ha0 : 0 ≤ x - m := sub_nonneg.mpr (Int.floor_le x)
  have ha1 : x - m ≤ 1 := (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)).le
  have hb0 : 0 ≤ y - n := sub_nonneg.mpr (Int.floor_le y)
  have hb1 : y - n ≤ 1 := (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one y)).le
  obtain ⟨p, q, hpq⟩ := unit_rhombus_cover (x - m) (y - n) ha0 ha1 hb0 hb1
  refine ⟨((m + p : ℤ) : ℂ) * u₀ + ((n + q : ℤ) : ℂ) * (omega * u₀), ⟨m + p, n + q, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  have hdiff : ((m + p : ℤ) : ℂ) * u₀ + ((n + q : ℤ) : ℂ) * (omega * u₀) - c =
      -(((x - m - p : ℝ) : ℂ) + ((y - n - q : ℝ) : ℂ) * omega) * u₀ := by
    have hc : c = w * u₀ := (div_mul_cancel₀ c hu).symm
    rw [hc, hw]
    push_cast
    ring
  rw [hdiff, norm_mul, norm_neg]
  have hnorm_le : ‖((x - m - p : ℝ) : ℂ) + ((y - n - q : ℝ) : ℂ) * omega‖ ≤ 1 / Real.sqrt 3 := by
    have hsq' : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hnn : 0 ≤ 1 / Real.sqrt 3 := by positivity
    nlinarith [norm_nonneg (((x - m - p : ℝ) : ℂ) + ((y - n - q : ℝ) : ℂ) * omega)]
  calc ‖((x - m - p : ℝ) : ℂ) + ((y - n - q : ℝ) : ℂ) * omega‖ * ‖u₀‖
      ≤ (1 / Real.sqrt 3) * ‖u₀‖ := mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg u₀)
    _ = ‖u₀‖ / Real.sqrt 3 := by ring

/-! ### Section 3: The Universal Covering Primitive `H` with `H' = η^4` -/

private def psi (q : ℂ) : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1)) ^ 4

private lemma differentiableOn_psi : DifferentiableOn ℂ psi (Metric.ball (0 : ℂ) 1) :=
  ModularForm.differentiableOn_tprod_one_sub_pow_pow 4

private lemma psi_zero : psi 0 = 1 := by
  simp [psi, zero_pow (Nat.succ_ne_zero _)]

private def Psi (u : ℂ) : ℂ :=
  (3 / ((Real.pi : ℂ) * I)) * ∫ t : ℝ in (0 : ℝ)..1, u * psi ((t * u) ^ 6)

private lemma hasDerivAt_Psi {u : ℂ} (hu : ‖u‖ < 1) :
    HasDerivAt Psi ((3 / ((Real.pi : ℂ) * I)) * psi (u ^ 6)) u := by
  have hball : u ∈ Metric.ball (0 : ℂ) 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
  obtain ⟨δ, hδ_pos, hδ_sub⟩ : ∃ δ > 0, Metric.closedBall u δ ⊆ Metric.ball (0 : ℂ) 1 := by
    refine ⟨(1 - ‖u‖) / 2, by linarith, ?_⟩
    intro v hv
    rw [Metric.mem_closedBall, dist_eq_norm] at hv
    rw [Metric.mem_ball, dist_zero_right]
    have := norm_sub_norm_le v u
    linarith
  have hrad : ∀ v ∈ Metric.closedBall u δ, ‖v‖ < 1 := fun v hv => by
    simpa [Metric.mem_ball, dist_zero_right] using hδ_sub hv
  -- Compact set K = { (t * v)^6 | t ∈ [0, 1], v ∈ closedBall u δ } ⊂ ball 0 1
  set r₀ : ℝ := (‖u‖ + δ) ^ 6
  have hr₀_lt : r₀ < 1 := by
    have h1 : ‖u‖ + δ < 1 := by
      have : u + (δ : ℂ) ∈ Metric.closedBall u δ := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
            Real.norm_of_nonneg hδ_pos.le]
      -- directly from hδ_sub using the radius choice? Wait: we only know hδ_sub, so compute from a point
      by_cases hu0 : u = 0
      · subst hu0
        have hmem : (δ : ℂ) ∈ Metric.closedBall (0 : ℂ) δ := by
          simp [Metric.mem_closedBall, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        have := hrad δ hmem
        simpa [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le] using this
      · have hmem : u + ((δ / ‖u‖ : ℝ) : ℂ) * u ∈ Metric.closedBall u δ := by
          rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (div_nonneg hδ_pos.le (norm_nonneg u)),
              div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu0)]
        have := hrad _ hmem
        have heq : u + ((δ / ‖u‖ : ℝ) : ℂ) * u = ((1 + δ / ‖u‖ : ℝ) : ℂ) * u := by push_cast; ring
        rw [heq, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ 1 + δ / ‖u‖)] at this
        have hmul : (1 + δ / ‖u‖) * ‖u‖ = ‖u‖ + δ := by
          field_simp [norm_ne_zero_iff.mpr hu0]
        linarith
    have hnn : 0 ≤ ‖u‖ + δ := by positivity
    exact pow_lt_one₀ hnn h1 (by norm_num)
  have hcomp_sub : Metric.closedBall (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) 1 := by
    intro w hw
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  have hdiff_psi : ∀ w ∈ Metric.closedBall (0 : ℂ) r₀, DifferentiableAt ℂ psi w := fun w hw =>
    differentiableOn_psi.differentiableAt (Metric.isOpen_ball.mem_nhds (hcomp_sub hw))
  have hcont_psi : ContinuousOn psi (Metric.closedBall (0 : ℂ) r₀) :=
    differentiableOn_psi.continuousOn.mono hcomp_sub
  have hcont_dpsi : ContinuousOn (deriv psi) (Metric.closedBall (0 : ℂ) r₀) := by
    have hd : DifferentiableOn ℂ (deriv psi) (Metric.ball (0 : ℂ) 1) :=
      differentiableOn_psi.deriv Metric.isOpen_ball
    exact hd.continuousOn.mono hcomp_sub
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn hcont_psi
  obtain ⟨M₂, hM₂⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_bound_of_continuousOn hcont_dpsi
  have hmem_cb : ∀ v ∈ Metric.closedBall u δ, ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ((t : ℂ) * v) ^ 6 ∈ Metric.closedBall (0 : ℂ) r₀ := by
    intro v hv t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    rw [Metric.mem_closedBall, dist_zero_right, norm_pow, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le]
    have hv_le : ‖v‖ ≤ ‖u‖ + δ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hv
      linarith [norm_sub_norm_le v u]
    have htv : t * ‖v‖ ≤ ‖u‖ + δ := by nlinarith [ht.2, norm_nonneg v]
    have htv_nn : 0 ≤ t * ‖v‖ := mul_nonneg ht.1.le (norm_nonneg v)
    exact pow_le_pow_left₀ htv_nn htv 6
  let F : ℂ → ℝ → ℂ := fun v t => v * psi (((t : ℂ) * v) ^ 6)
  let F' : ℂ → ℝ → ℂ := fun v t =>
    psi (((t : ℂ) * v) ^ 6) + v * (deriv psi (((t : ℂ) * v) ^ 6) * (6 * ((t : ℂ) * v) ^ 5 * (t : ℂ)))
  have hF_deriv : ∀ v ∈ Metric.ball u δ, ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      HasDerivAt (F · t) (F' v t) v := by
    intro v hv t ht
    have hv' : v ∈ Metric.closedBall u δ := Metric.ball_subset_closedBall hv
    have hd1 : HasDerivAt (fun x : ℂ => ((t : ℂ) * x) ^ 6) (6 * ((t : ℂ) * v) ^ 5 * (t : ℂ)) v := by
      have hlin : HasDerivAt (fun x : ℂ => (t : ℂ) * x) (t : ℂ) v :=
        ((hasDerivAt_id v).const_mul (t : ℂ)).congr_deriv (mul_one _)
      exact (hlin.fun_pow 6).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x : ℂ => psi (((t : ℂ) * x) ^ 6))
        (deriv psi (((t : ℂ) * v) ^ 6) * (6 * ((t : ℂ) * v) ^ 5 * (t : ℂ))) v := by
      simpa only [Function.comp_def] using HasDerivAt.comp v (hdiff_psi _ (hmem_cb v hv' t ht)).hasDerivAt hd1
    have hd3 := (hasDerivAt_id' v).fun_mul hd2
    exact hd3.congr_deriv (by dsimp only [F']; ring)
  have hbound : ∀ v ∈ Metric.ball u δ, ∀ t ∈ Set.uIoc (0 : ℝ) 1,
      ‖F' v t‖ ≤ M₁ + 6 * M₂ := by
    intro v hv t ht
    have hv' : v ∈ Metric.closedBall u δ := Metric.ball_subset_closedBall hv
    have hmem := hmem_cb v hv' t ht
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hv1 : ‖v‖ ≤ 1 := (hrad v hv').le
    have htv1 : ‖(t : ℂ) * v‖ ≤ 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.2, norm_nonneg v]
    have hM2_nn : 0 ≤ M₂ := le_trans (norm_nonneg _) (hM₂ _ hmem)
    have h1 := hM₁ _ hmem
    have h2 := hM₂ _ hmem
    calc ‖F' v t‖
        ≤ ‖psi (((t : ℂ) * v) ^ 6)‖ +
          ‖v * (deriv psi (((t : ℂ) * v) ^ 6) * (6 * ((t : ℂ) * v) ^ 5 * (t : ℂ)))‖ := norm_add_le _ _
      _ ≤ M₁ + 1 * (M₂ * (6 * 1 ^ 5 * 1)) := by
          gcongr
          rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_ofNat,
              Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          have hpow : ‖(t : ℂ) * v‖ ^ 5 ≤ 1 ^ 5 := pow_le_pow_left₀ (norm_nonneg _) htv1 5
          have h6 : 6 * ‖(t : ℂ) * v‖ ^ 5 * t ≤ 6 * 1 ^ 5 * 1 := by
            have : 0 ≤ 6 * ‖(t : ℂ) * v‖ ^ 5 := by positivity
            nlinarith [ht.2, hpow]
          have hmul1 : ‖deriv psi (((t : ℂ) * v) ^ 6)‖ * (6 * ‖(t : ℂ) * v‖ ^ 5 * t) ≤
              M₂ * (6 * 1 ^ 5 * 1) := by
            exact mul_le_mul h2 h6 (mul_nonneg (by positivity) ht.1.le) hM2_nn
          exact mul_le_mul hv1 hmul1 (mul_nonneg (norm_nonneg _) (mul_nonneg (by positivity) ht.1.le)) zero_le_one
      _ = M₁ + 6 * M₂ := by ring
  have hcont_F : ∀ v ∈ Metric.ball u δ, ContinuousOn (F v) (Set.uIcc 0 1) := by
    intro v hv
    have hv' : v ∈ Metric.closedBall u δ := Metric.ball_subset_closedBall hv
    have hsub : Set.MapsTo (fun t : ℝ => ((t : ℂ) * v) ^ 6) (Set.uIcc 0 1) (Metric.closedBall (0 : ℂ) r₀) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [Metric.mem_closedBall, dist_zero_right, norm_pow, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1]
      have hv_le : ‖v‖ ≤ ‖u‖ + δ := by
        rw [Metric.mem_closedBall, dist_eq_norm] at hv'
        linarith [norm_sub_norm_le v u]
      exact pow_le_pow_left₀ (mul_nonneg ht.1 (norm_nonneg v)) (by nlinarith [ht.2, norm_nonneg v]) 6
    exact continuousOn_const.mul (hcont_psi.comp (by fun_prop) hsub)
  have hcont_F' : ContinuousOn (F' u) (Set.uIcc 0 1) := by
    have hu' : u ∈ Metric.closedBall u δ := Metric.mem_closedBall_self hδ_pos.le
    have hsub : Set.MapsTo (fun t : ℝ => ((t : ℂ) * u) ^ 6) (Set.uIcc 0 1) (Metric.closedBall (0 : ℂ) r₀) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [Metric.mem_closedBall, dist_zero_right, norm_pow, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1]
      exact pow_le_pow_left₀ (mul_nonneg ht.1 (norm_nonneg u)) (by nlinarith [ht.2, norm_nonneg u, hδ_pos]) 6
    exact (hcont_psi.comp (by fun_prop) hsub).add
      (continuousOn_const.mul ((hcont_dpsi.comp (by fun_prop) hsub).mul (by fun_prop)))
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (Metric.ball_mem_nhds u hδ_pos)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds u hδ_pos) fun v hv =>
      ((hcont_F v hv).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hcont_F u (Metric.mem_ball_self hδ_pos)).intervalIntegrable)
    ((hcont_F'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht => fun v hv => hbound v hv t ht)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht => fun v hv => hF_deriv v hv t ht)
  -- Evaluate ∫ t in 0..1, F' u t = psi (u ^ 6) via FTC on t ↦ t * psi ((t * u) ^ 6)
  have hFTC : ∫ t : ℝ in (0 : ℝ)..1, F' u t = psi (u ^ 6) := by
    have hderiv_t : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => (s : ℂ) * psi (((s : ℂ) * u) ^ 6)) (F' u t) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hmem : ((t : ℂ) * u) ^ 6 ∈ Metric.closedBall (0 : ℂ) r₀ := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_pow, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ht.1]
        exact pow_le_pow_left₀ (mul_nonneg ht.1 (norm_nonneg u)) (by nlinarith [ht.2, norm_nonneg u, hδ_pos]) 6
      have hcast : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t :=
        (hcast.mul_const u).congr_deriv (one_mul u)
      have hpow : HasDerivAt (fun s : ℝ => ((s : ℂ) * u) ^ 6) (6 * ((t : ℂ) * u) ^ 5 * u) t :=
        (hlin.fun_pow 6).congr_deriv (by ring)
      have hcomp : HasDerivAt (fun s : ℝ => psi (((s : ℂ) * u) ^ 6))
          (deriv psi (((t : ℂ) * u) ^ 6) * (6 * ((t : ℂ) * u) ^ 5 * u)) t := by
        have h0 := ((hdiff_psi _ hmem).hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hpow
        exact h0.congr_deriv (by simp; ring)
      exact (hcast.fun_mul hcomp).congr_deriv (by dsimp only [F']; ring)
    have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_t hcont_F'.intervalIntegrable
    simpa using heval
  rw [hFTC] at hmain
  exact hmain.2.const_mul (3 / ((Real.pi : ℂ) * I))

private def HFun (z : ℂ) : ℂ := Psi (Complex.exp ((Real.pi : ℂ) * I * z / 3))

private lemma eta_pow_four_eq {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ModularForm.eta z ^ 4 =
      Complex.exp ((Real.pi : ℂ) * I * z / 3) * psi (Complex.exp (2 * Real.pi * I * z)) := by
  rw [ModularForm.eta, mul_pow, psi]
  congr 1
  · simp only [Periodic.qParam, ← Complex.exp_nsmul, nsmul_eq_mul]
    congr 1; push_cast; ring
  · have hm := ModularForm.multipliableLocallyUniformlyOn_eta.multipliable hz
    rw [← hm.tprod_pow 4]
    congr 1; ext n
    rw [ModularForm.eta_q_eq_pow]

private lemma norm_exp_pi_I_div_three {z : ℂ} :
    ‖Complex.exp ((Real.pi : ℂ) * I * z / 3)‖ = Real.exp (-Real.pi * z.im / 3) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.div_ofNat_re]

private lemma hasDerivAt_HFun {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    HasDerivAt HFun (ModularForm.eta z ^ 4) z := by
  have him : 0 < z.im := hz
  have hu : ‖Complex.exp ((Real.pi : ℂ) * I * z / 3)‖ < 1 := by
    rw [norm_exp_pi_I_div_three]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hlin : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * I * w / 3) ((Real.pi : ℂ) * I / 3) z := by
    have h1 : HasDerivAt (fun w : ℂ => (Real.pi : ℂ) * I * w) ((Real.pi : ℂ) * I) z :=
      ((hasDerivAt_id z).const_mul ((Real.pi : ℂ) * I)).congr_deriv (mul_one _)
    exact h1.div_const 3
  have hexp : HasDerivAt (fun w : ℂ => Complex.exp ((Real.pi : ℂ) * I * w / 3))
      (Complex.exp ((Real.pi : ℂ) * I * z / 3) * ((Real.pi : ℂ) * I / 3)) z :=
    hlin.cexp
  have hcomp := HasDerivAt.comp z (hasDerivAt_Psi hu) hexp
  have hpow6 : Complex.exp ((Real.pi : ℂ) * I * z / 3) ^ 6 = Complex.exp (2 * Real.pi * I * z) := by
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hpow6] at hcomp
  refine hcomp.congr_deriv ?_
  rw [eta_pow_four_eq hz]
  have hpiI : (Real.pi : ℂ) * I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') I_ne_zero
  field_simp [hpiI]

private lemma HFun_add_one (z : ℂ) : HFun (z + 1) = omega * HFun z := by
  simp only [HFun, Psi]
  have hexp : Complex.exp ((Real.pi : ℂ) * I * (z + 1) / 3) =
      omega * Complex.exp ((Real.pi : ℂ) * I * z / 3) := by
    rw [omega, ← Complex.exp_add]
    congr 1; ring
  rw [hexp]
  have hfun : (fun t : ℝ => omega * Complex.exp ((Real.pi : ℂ) * I * z / 3) *
      psi ((↑t * (omega * Complex.exp ((Real.pi : ℂ) * I * z / 3))) ^ 6)) =
      fun t : ℝ => omega * (Complex.exp ((Real.pi : ℂ) * I * z / 3) *
        psi ((↑t * Complex.exp ((Real.pi : ℂ) * I * z / 3)) ^ 6)) := by
    ext t
    have h6 : (↑t * (omega * Complex.exp ((Real.pi : ℂ) * I * z / 3))) ^ 6 =
        (↑t * Complex.exp ((Real.pi : ℂ) * I * z / 3)) ^ 6 := by
      calc (↑t * (omega * Complex.exp ((Real.pi : ℂ) * I * z / 3))) ^ 6
          = omega ^ 6 * (↑t * Complex.exp ((Real.pi : ℂ) * I * z / 3)) ^ 6 := by ring
        _ = (↑t * Complex.exp ((Real.pi : ℂ) * I * z / 3)) ^ 6 := by rw [omega_pow_six, one_mul]
    rw [h6, mul_assoc]
  rw [hfun, intervalIntegral.integral_const_mul]
  ring

private lemma eta_pow_four_S {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    ModularForm.eta (-1 / z) ^ 4 = -(z ^ 2) * ModularForm.eta z ^ 4 := by
  have he := ModularForm.eta_comp_eq_csqrt_I_inv hz
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at he
  rw [he, mul_pow, mul_pow, inv_pow]
  have hsq : ∀ w : ℂ, w ≠ 0 → Complex.sqrt w ^ 2 = w := by
    intro w hw
    rw [Complex.sqrt, Complex.cpow_def_of_ne_zero hw, ← Complex.exp_nat_mul]
    have hmul : (2 : ℕ) * (Complex.log w * 2⁻¹) = Complex.log w := by push_cast; ring
    rw [hmul, Complex.exp_log hw]
  have hI4 : Complex.sqrt I ^ 4 = -1 := by
    calc Complex.sqrt I ^ 4 = (Complex.sqrt I ^ 2) ^ 2 := by ring
      _ = I ^ 2 := by rw [hsq I I_ne_zero]
      _ = -1 := Complex.I_sq
  have hz_ne : z ≠ 0 := UpperHalfPlane.ne_zero ⟨z, hz⟩
  have hz4 : Complex.sqrt z ^ 4 = z ^ 2 := by
    calc Complex.sqrt z ^ 4 = (Complex.sqrt z ^ 2) ^ 2 := by ring
      _ = z ^ 2 := by rw [hsq z hz_ne]
  rw [hI4, hz4]
  ring

private def u₀ : ℂ := (1 + omega) * HFun rhoC

private lemma HFun_neg_inv {z : ℂ} (hz : z ∈ upperHalfPlaneSet) :
    HFun (-1 / z) = -HFun z + u₀ := by
  have hderiv_zero : ∀ w ∈ upperHalfPlaneSet,
      HasDerivAt (fun x : ℂ => HFun (-1 / x) + HFun x) 0 w := by
    intro w hw
    have hw_ne : w ≠ 0 := UpperHalfPlane.ne_zero ⟨w, hw⟩
    have hinv_mem : -1 / w ∈ upperHalfPlaneSet := by
      have := UpperHalfPlane.im_inv_neg_coe_pos ⟨w, hw⟩
      simpa [neg_div, inv_neg] using this
    have hinv_d : HasDerivAt (fun x : ℂ => -1 / x) (1 / w ^ 2) w := by
      have h1 : HasDerivAt (fun x : ℂ => -(x⁻¹)) (-(-(w ^ 2)⁻¹)) w := (hasDerivAt_inv hw_ne).fun_neg
      have hfun : (fun x : ℂ => -(x⁻¹)) = fun x : ℂ => -1 / x := by
        ext x; rw [neg_div, one_div]
      rw [hfun] at h1
      exact h1.congr_deriv (by rw [neg_neg, one_div])
    have hcomp := HasDerivAt.comp w (hasDerivAt_HFun hinv_mem) hinv_d
    have hsum := hcomp.fun_add (hasDerivAt_HFun hw)
    refine hsum.congr_deriv ?_
    rw [eta_pow_four_S hw]
    field_simp [hw_ne]
    ring
  have hconst : ∀ w ∈ upperHalfPlaneSet, HFun (-1 / w) + HFun w = HFun (-1 / (rhoC + 1)) + HFun (rhoC + 1) := by
    have hrho1 : rhoC + 1 ∈ upperHalfPlaneSet := by
      change 0 < (rhoC + 1).im; simpa using rhoC_im_pos
    intro w hw
    exact Convex.is_const_of_fderivWithin_eq_zero (convex_halfSpace_im_gt 0)
      (fun x hx => (hderiv_zero x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [fderivWithin_of_isOpen isOpen_upperHalfPlaneSet hx,
            (hderiv_zero x hx).hasFDerivAt.fderiv]
        ext; simp)
      hw hrho1
  have hval := hconst z hz
  rw [neg_inv_rhoC_add_one, HFun_add_one] at hval
  have hu0 : HFun rhoC + omega * HFun rhoC = u₀ := by rw [u₀]; ring
  rw [hu0] at hval
  linear_combination hval

private lemma HFun_mem_hexLattice_smul (g : SL(2, ℤ)) (z : ℍ) :
    HFun ↑(g • z) ∈ hexLattice u₀ ↔ HFun (z : ℂ) ∈ hexLattice u₀ := by
  have hg : g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hg using Subgroup.closure_induction generalizing z with
  | mem x hx =>
    rcases hx with rfl | rfl
    · rw [UpperHalfPlane.modular_S_smul]
      have hS := HFun_neg_inv z.2
      have hcoe : (↑(⟨(-(z : ℂ))⁻¹, z.im_inv_neg_coe_pos⟩ : ℍ) : ℂ) = -1 / (z : ℂ) := by
        simp [neg_div, one_div, inv_neg]
      rw [hcoe, hS]
      exact hexLattice_neg_add_iff
    · rw [UpperHalfPlane.modular_T_smul]
      simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one]
      rw [add_comm, HFun_add_one]
      exact hexLattice_mul_omega_iff
  | one => simp
  | mul x y _ _ ihx ihy =>
    rw [mul_smul]
    exact (ihx (y • z)).trans (ihy z)
  | inv x _ ihx =>
    have := (ihx (x⁻¹ • z)).symm
    simpa [smul_inv_smul] using this

/-! #### Elementary Product Tail Bound on `psi q` for `‖q‖ ≤ exp(-π √3)` -/

private lemma norm_finset_prod_sub_one_le {N : ℕ} {a : ℕ → ℂ} :
    ‖(∏ k ∈ Finset.range N, (1 + a k)) - 1‖ ≤
      Real.exp (∑ k ∈ Finset.range N, ‖a k‖) - 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.prod_range_succ, Finset.sum_range_succ, Real.exp_add]
    set P : ℂ := ∏ k ∈ Finset.range N, (1 + a k)
    set S : ℝ := ∑ k ∈ Finset.range N, ‖a k‖
    have hsplit : P * (1 + a N) - 1 = (P - 1) + (P - 1) * a N + a N := by ring
    have h1 : ‖P * (1 + a N) - 1‖ ≤ ‖P - 1‖ * (1 + ‖a N‖) + ‖a N‖ := by
      calc ‖P * (1 + a N) - 1‖
          = ‖(P - 1) + (P - 1) * a N + a N‖ := by rw [hsplit]
        _ ≤ ‖(P - 1) + (P - 1) * a N‖ + ‖a N‖ := norm_add_le _ _
        _ ≤ ‖P - 1‖ + ‖(P - 1) * a N‖ + ‖a N‖ := by gcongr; exact norm_add_le _ _
        _ = ‖P - 1‖ * (1 + ‖a N‖) + ‖a N‖ := by rw [norm_mul]; ring
    have hexpN : 1 + ‖a N‖ ≤ Real.exp ‖a N‖ := by linarith [Real.add_one_le_exp ‖a N‖]
    have hS_nn : 0 ≤ Real.exp S - 1 := sub_nonneg.mpr (Real.one_le_exp (Finset.sum_nonneg fun _ _ => norm_nonneg _))
    calc ‖P * (1 + a N) - 1‖
        ≤ (Real.exp S - 1) * (1 + ‖a N‖) + ‖a N‖ := by
          nlinarith [ih, norm_nonneg (a N)]
      _ ≤ (Real.exp S - 1) * Real.exp ‖a N‖ + (Real.exp ‖a N‖ - 1) := by
          nlinarith [hexpN, hS_nn]
      _ = Real.exp S * Real.exp ‖a N‖ - 1 := by ring

private lemma norm_psi_sub_one_le {q : ℂ} (hq : ‖q‖ ≤ 1 / 100) :
    ‖psi q - 1‖ ≤ 1 / 20 := by
  have hq_lt : ‖q‖ < 1 := by linarith
  have hm1 : Multipliable fun n : ℕ => (1 : ℂ) - q ^ (n + 1) :=
    ModularForm.multipliable_one_sub_pow hq_lt
  have hpsi_eq : psi q = (∏' n : ℕ, (1 - q ^ (n + 1))) ^ 4 := by
    rw [psi, hm1.tprod_pow 4]
  have hprod_bound : ‖(∏' n : ℕ, (1 - q ^ (n + 1))) - 1‖ ≤ 1 / 90 := by
    have htend : Tendsto (fun N : ℕ => ‖(∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) - 1‖) atTop
        (𝓝 ‖(∏' n : ℕ, (1 - q ^ (n + 1))) - 1‖) :=
      ((hm1.hasProd.tendsto_prod_nat).sub tendsto_const_nhds).norm
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun N => ?_)
    have hstep := norm_finset_prod_sub_one_le (N := N) (a := fun n => -(q ^ (n + 1)))
    have heq : (∏ n ∈ Finset.range N, (1 - q ^ (n + 1))) =
        ∏ n ∈ Finset.range N, (1 + -(q ^ (n + 1))) := by
      simp only [sub_eq_add_neg]
    rw [heq]
    have hsum_le : ∑ n ∈ Finset.range N, ‖-(q ^ (n + 1))‖ ≤ 1 / 99 := by
      have hgeom : ∑ n ∈ Finset.range N, (1 / 100 : ℝ) ^ (n + 1) ≤ 1 / 99 := by
        have hsum_eq : ∑ n ∈ Finset.range N, (1 / 100 : ℝ) ^ (n + 1) =
            (1 / 100 : ℝ) * ∑ n ∈ Finset.range N, (1 / 100 : ℝ) ^ n := by
          rw [Finset.mul_sum]; congr 1; ext n; ring
        rw [hsum_eq, geom_sum_eq (by norm_num : (1 / 100 : ℝ) ≠ 1)]
        have hnn : 0 ≤ (1 / 100 : ℝ) ^ N := by positivity
        have hsimp : (1 / 100 : ℝ) * (((1 / 100 : ℝ) ^ N - 1) / (1 / 100 - 1)) =
            (1 - (1 / 100 : ℝ) ^ N) / 99 := by ring
        rw [hsimp]; linarith
      refine le_trans (Finset.sum_le_sum fun n _ => ?_) hgeom
      rw [norm_neg, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg q) hq (n + 1)
    have hexp_le : Real.exp (1 / 99 : ℝ) - 1 ≤ 1 / 90 := by
      have hbound := Real.exp_bound (x := (1 / 99 : ℝ)) (by norm_num) (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial_zero,
        Nat.factorial_one, Nat.cast_one, div_one, zero_add] at hbound
      have h1 := (abs_le.mp hbound).2
      norm_num at h1
      linarith
    exact le_trans hstep (le_trans (sub_le_sub_right (Real.exp_le_exp.mpr hsum_le) 1) hexp_le)
  rw [hpsi_eq]
  set P : ℂ := ∏' n : ℕ, (1 - q ^ (n + 1))
  have hdiff : P ^ 4 - 1 = (P - 1) * (4 + 6 * (P - 1) + 4 * (P - 1) ^ 2 + (P - 1) ^ 3) := by ring
  rw [hdiff, norm_mul]
  have h1 : ‖4 + 6 * (P - 1) + 4 * (P - 1) ^ 2 + (P - 1) ^ 3‖ ≤
      4 + 6 * ‖P - 1‖ + 4 * ‖P - 1‖ ^ 2 + ‖P - 1‖ ^ 3 := by
    calc ‖4 + 6 * (P - 1) + 4 * (P - 1) ^ 2 + (P - 1) ^ 3‖
        ≤ ‖4 + 6 * (P - 1) + 4 * (P - 1) ^ 2‖ + ‖(P - 1) ^ 3‖ := norm_add_le _ _
      _ ≤ (‖4 + 6 * (P - 1)‖ + ‖4 * (P - 1) ^ 2‖) + ‖(P - 1) ^ 3‖ := by gcongr; exact norm_add_le _ _
      _ ≤ ((‖(4 : ℂ)‖ + ‖6 * (P - 1)‖) + ‖4 * (P - 1) ^ 2‖) + ‖(P - 1) ^ 3‖ := by
          gcongr; exact norm_add_le _ _
      _ = 4 + 6 * ‖P - 1‖ + 4 * ‖P - 1‖ ^ 2 + ‖P - 1‖ ^ 3 := by
          simp [norm_pow]
  have hnn : 0 ≤ ‖P - 1‖ := norm_nonneg _
  have hsq_le : ‖P - 1‖ ^ 2 ≤ (1 / 90 : ℝ) ^ 2 := by nlinarith
  have hcube_le : ‖P - 1‖ ^ 3 ≤ (1 / 90 : ℝ) ^ 3 := by nlinarith
  have hfac_le : ‖4 + 6 * (P - 1) + 4 * (P - 1) ^ 2 + (P - 1) ^ 3‖ ≤ 41 / 10 := by linarith
  calc ‖P - 1‖ * ‖4 + 6 * (P - 1) + 4 * (P - 1) ^ 2 + (P - 1) ^ 3‖
      ≤ (1 / 90 : ℝ) * (41 / 10) := mul_le_mul hprod_bound hfac_le (norm_nonneg _) (by norm_num)
    _ ≤ 1 / 20 := by norm_num

private lemma exp_neg_pi_sqrt_three_le : Real.exp (-Real.pi * Real.sqrt 3) ≤ 1 / 100 := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hsq3 : (1.73 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hprod : (5 : ℝ) ≤ Real.pi * Real.sqrt 3 := by nlinarith
  have h5 : (100 : ℝ) ≤ Real.exp 5 := by
    have h1 := Real.sum_le_exp_of_nonneg (x := (5 : ℝ)) (by norm_num) 8
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, div_one, zero_add] at h1
    norm_num at h1
    linarith
  calc Real.exp (-Real.pi * Real.sqrt 3)
      = (Real.exp (Real.pi * Real.sqrt 3))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    _ ≤ (Real.exp 5)⁻¹ := inv_anti₀ (Real.exp_pos 5) (Real.exp_le_exp.mpr hprod)
    _ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h5
    _ = 1 / 100 := by norm_num

private lemma norm_HFun_bounds {z : ℂ} (hz : Real.sqrt 3 / 2 ≤ z.im) :
    (19 / 20 : ℝ) * (3 / Real.pi) * Real.exp (-Real.pi * z.im / 3) ≤ ‖HFun z‖ ∧
    ‖HFun z‖ ≤ (21 / 20 : ℝ) * (3 / Real.pi) * Real.exp (-Real.pi * z.im / 3) := by
  set u : ℂ := Complex.exp ((Real.pi : ℂ) * I * z / 3)
  have hu_norm : ‖u‖ = Real.exp (-Real.pi * z.im / 3) := norm_exp_pi_I_div_three
  have hu6_le : ‖u‖ ^ 6 ≤ 1 / 100 := by
    rw [hu_norm, ← Real.exp_nat_mul]
    have hexp_eq : (6 : ℕ) * (-Real.pi * z.im / 3) = -2 * Real.pi * z.im := by push_cast; ring
    rw [hexp_eq]
    have hle : -2 * Real.pi * z.im ≤ -Real.pi * Real.sqrt 3 := by nlinarith [Real.pi_pos]
    exact le_trans (Real.exp_le_exp.mpr hle) exp_neg_pi_sqrt_three_le
  have hpsi_t : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖psi (((t : ℂ) * u) ^ 6) - 1‖ ≤ 1 / 20 := by
    intro t ht
    apply norm_psi_sub_one_le
    rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1, mul_pow]
    have ht6 : t ^ 6 ≤ 1 := pow_le_one₀ ht.1 ht.2
    nlinarith [pow_nonneg (norm_nonneg u) 6, hu6_le]
  have hI_err : ‖(∫ t : ℝ in (0 : ℝ)..1, (psi (((t : ℂ) * u) ^ 6) - 1))‖ ≤ 1 / 20 := by
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := (1 / 20 : ℝ)) (f := fun t : ℝ => psi (((t : ℂ) * u) ^ 6) - 1)
      (fun t ht => by
        rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
        exact hpsi_t t ⟨ht.1.le, ht.2⟩)
    simpa using hle
  have hint_psi : IntervalIntegrable (fun t : ℝ => psi (((t : ℂ) * u) ^ 6)) volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ => psi (((t : ℂ) * u) ^ 6)) (Set.uIcc 0 1) := by
      refine differentiableOn_psi.continuousOn.comp (by fun_prop) (fun t ht => ?_)
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [Metric.mem_ball, dist_zero_right, norm_pow, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht.1, mul_pow]
      have ht6 : t ^ 6 ≤ 1 := pow_le_one₀ ht.1 ht.2
      nlinarith [pow_nonneg (norm_nonneg u) 6, hu6_le]
    exact hcont.intervalIntegrable
  have hH_eq : HFun z = (3 / ((Real.pi : ℂ) * I)) * u * (1 + ∫ t : ℝ in (0 : ℝ)..1, (psi (((t : ℂ) * u) ^ 6) - 1)) := by
    rw [HFun, Psi, intervalIntegral.integral_const_mul]
    have hsub : ∫ t : ℝ in (0 : ℝ)..1, (psi (((t : ℂ) * u) ^ 6) - 1) =
        (∫ t : ℝ in (0 : ℝ)..1, psi (((t : ℂ) * u) ^ 6)) - 1 := by
      rw [intervalIntegral.integral_sub hint_psi intervalIntegrable_const]
      simp
    rw [hsub]
    ring
  rw [hH_eq, norm_mul, norm_mul]
  have hc_norm : ‖(3 / ((Real.pi : ℂ) * I))‖ = 3 / Real.pi := by
    rw [norm_div, Complex.norm_ofNat, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
        Complex.norm_I, mul_one]
  rw [hc_norm, hu_norm]
  set E : ℂ := ∫ t : ℝ in (0 : ℝ)..1, (psi (((t : ℂ) * u) ^ 6) - 1)
  have hlow : 19 / 20 ≤ ‖(1 : ℂ) + E‖ := by
    have := norm_sub_norm_le 1 (-E)
    simp only [sub_neg_eq_add, norm_one, norm_neg] at this
    linarith
  have hhigh : ‖(1 : ℂ) + E‖ ≤ 21 / 20 := by
    have := norm_add_le (1 : ℂ) E
    simp only [norm_one] at this
    linarith
  have hpos : 0 ≤ (3 / Real.pi) * Real.exp (-Real.pi * z.im / 3) := by positivity
  constructor <;> nlinarith

private lemma HFun_notMem_hexLattice (z : ℍ) : HFun (z : ℂ) ∉ hexLattice u₀ := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  rw [← HFun_mem_hexLattice_smul g z]
  set w : ℍ := g • z
  have hw_im : Real.sqrt 3 / 2 ≤ (w : ℂ).im := by
    have h34 : 3 ≤ 4 * (w : ℂ).im ^ 2 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hg
    have hw_pos : 0 < (w : ℂ).im := w.2
    have hsq : (Real.sqrt 3 / 2) ^ 2 ≤ (w : ℂ).im ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith
    nlinarith [Real.sqrt_nonneg 3]
  obtain ⟨hw_lo, hw_hi⟩ := norm_HFun_bounds hw_im
  obtain ⟨hrho_lo, _⟩ := norm_HFun_bounds (z := rhoC) (by rw [rhoC_im])
  have hw_ne : HFun (w : ℂ) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hw_lo
    have : 0 < (19 / 20 : ℝ) * (3 / Real.pi) * Real.exp (-Real.pi * (w : ℂ).im / 3) := by positivity
    linarith
  intro hmem
  have hge := norm_ge_of_mem_hexLattice_ne_zero hmem hw_ne
  have hu0_norm : ‖u₀‖ = Real.sqrt 3 * ‖HFun rhoC‖ := by
    rw [u₀, norm_mul, norm_one_add_omega]
  have hexp_le : Real.exp (-Real.pi * (w : ℂ).im / 3) ≤ Real.exp (-Real.pi * rhoC.im / 3) := by
    apply Real.exp_le_exp.mpr
    rw [rhoC_im]
    nlinarith [Real.pi_pos]
  have hstrict : ‖HFun (w : ℂ)‖ < ‖u₀‖ := by
    rw [hu0_norm]
    have hsq3 : (1.7 : ℝ) < Real.sqrt 3 := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hpos : 0 < (3 / Real.pi) * Real.exp (-Real.pi * rhoC.im / 3) := by positivity
    have h1 : ‖HFun (w : ℂ)‖ ≤ (21 / 20 : ℝ) * ((3 / Real.pi) * Real.exp (-Real.pi * rhoC.im / 3)) := by
      have hmul : (21 / 20 : ℝ) * (3 / Real.pi) * Real.exp (-Real.pi * (w : ℂ).im / 3) ≤
          (21 / 20 : ℝ) * (3 / Real.pi) * Real.exp (-Real.pi * rhoC.im / 3) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      linarith [hw_hi, hmul]
    have h2 : (19 / 20 : ℝ) * ((3 / Real.pi) * Real.exp (-Real.pi * rhoC.im / 3)) ≤ ‖HFun rhoC‖ := by
      linarith
    nlinarith
  linarith

/-! #### Cayley Pullback to the Unit Disc and Landau Upper Bound -/

private lemma landauRadii_le_ratio :
    ∀ r ∈ OMA.S_oeis_a159671.landauRadii,
      r ≤ ‖HFun rhoC‖ / (‖ModularForm.eta rhoC ^ 4‖ * Real.sqrt 3) := by
  intro r hr
  -- Cayley map τ(w) = (rhoC - w * star rhoC) / (1 - w) maps ball 0 1 to upperHalfPlaneSet
  let τ : ℂ → ℂ := fun w => (rhoC - w * star rhoC) / (1 - w)
  let c_deriv : ℂ := ModularForm.eta rhoC ^ 4 * (rhoC - star rhoC)
  have hdiff_rho : rhoC - star rhoC = I * (Real.sqrt 3 : ℂ) := by
    apply Complex.ext <;> simp [rhoC]
  have hc_norm : ‖c_deriv‖ = ‖ModularForm.eta rhoC ^ 4‖ * Real.sqrt 3 := by
    rw [show c_deriv = ModularForm.eta rhoC ^ 4 * (I * (Real.sqrt 3 : ℂ)) by dsimp only [c_deriv]; rw [hdiff_rho],
        norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg 3)]
  have hc_ne : c_deriv ≠ 0 := by
    rw [← norm_ne_zero_iff, hc_norm]
    exact mul_ne_zero (norm_ne_zero_iff.mpr (pow_ne_zero 4 (ModularForm.eta_ne_zero rhoC_im_pos)))
      (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hτ_im : ∀ w ∈ Metric.ball (0 : ℂ) 1, τ w ∈ upperHalfPlaneSet := by
    intro w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    have h1w : (1 : ℂ) - w ≠ 0 := by
      intro h0
      have : w = 1 := by linear_combination -h0
      subst this; simp at hw
    change 0 < ((rhoC - w * star rhoC) / (1 - w)).im
    rw [Complex.div_im, ← sub_div]
    have hden_pos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr h1w
    apply div_pos _ hden_pos
    have hnum : (rhoC - w * star rhoC).im * (1 - w).re - (rhoC - w * star rhoC).re * (1 - w).im =
        rhoC.im * (1 - Complex.normSq w) := by
      simp [Complex.normSq_apply]; ring
    rw [hnum]
    have hnsq : Complex.normSq w < 1 := by
      rw [← Complex.sq_norm]; nlinarith [norm_nonneg w]
    exact mul_pos rhoC_im_pos (by linarith)
  let f : ℂ → ℂ := fun w => HFun (τ w) / c_deriv
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    have h1w : (1 : ℂ) - w ≠ 0 := by
      rw [Metric.mem_ball, dist_zero_right] at hw
      intro h0; have : w = 1 := by linear_combination -h0
      subst this; simp at hw
    have hτ_diff : DifferentiableAt ℂ τ w := by
      dsimp only [τ]
      exact (differentiableAt_const rhoC |>.sub ((differentiableAt_id).mul (differentiableAt_const _))).div
        ((differentiableAt_const 1).sub differentiableAt_id) h1w
    exact (((hasDerivAt_HFun (hτ_im w hw)).differentiableAt.comp w hτ_diff).div_const c_deriv).differentiableWithinAt
  have hf_deriv : deriv f 0 = 1 := by
    have hτ0 : τ 0 = rhoC := by simp [τ]
    have hτ_d : HasDerivAt τ (rhoC - star rhoC) 0 := by
      have hnum : HasDerivAt (fun w : ℂ => rhoC - w * star rhoC) (-star rhoC) 0 :=
        ((hasDerivAt_const (0 : ℂ) rhoC).fun_sub ((hasDerivAt_id (0 : ℂ)).mul_const (star rhoC))).congr_deriv (by ring)
      have hden : HasDerivAt (fun w : ℂ => (1 : ℂ) - w) (-1) 0 :=
        ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub (hasDerivAt_id (0 : ℂ))).congr_deriv (by ring)
      have hq := hnum.fun_div hden (by norm_num : (1 : ℂ) - 0 ≠ 0)
      exact hq.congr_deriv (by ring)
    have hH_d : HasDerivAt (fun w : ℂ => HFun (τ w)) c_deriv 0 := by
      have hH_at : HasDerivAt HFun (ModularForm.eta rhoC ^ 4) (τ 0) := by
        rw [hτ0]; exact hasDerivAt_HFun rhoC_im_pos
      exact (HasDerivAt.comp (0 : ℂ) hH_at hτ_d).congr_deriv (by dsimp only [c_deriv])
    have hf_d : HasDerivAt f 1 0 :=
      (hH_d.div_const c_deriv).congr_deriv (div_self hc_ne)
    exact hf_d.deriv
  obtain ⟨c, hc⟩ := hr f hf_diff hf_deriv
  have hu0_ne : u₀ / c_deriv ≠ 0 := by
    apply div_ne_zero _ hc_ne
    rw [← norm_ne_zero_iff, u₀, norm_mul, norm_one_add_omega]
    have hrho_lo := (norm_HFun_bounds (z := rhoC) (by rw [rhoC_im])).1
    have hpos : 0 < (19 / 20 : ℝ) * (3 / Real.pi) * Real.exp (-Real.pi * rhoC.im / 3) := by positivity
    exact mul_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne' (by linarith)
  obtain ⟨z, hz_mem, hz_dist⟩ := exists_mem_hexLattice_dist_le hu0_ne c
  by_contra hgt
  push Not at hgt
  have hR_eq : ‖u₀ / c_deriv‖ / Real.sqrt 3 = ‖HFun rhoC‖ / (‖ModularForm.eta rhoC ^ 4‖ * Real.sqrt 3) := by
    rw [norm_div, u₀, norm_mul, norm_one_add_omega, hc_norm]
    have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hsq3]
  have hz_ball : z ∈ Metric.ball c r := by
    rw [Metric.mem_ball]
    linarith [hz_dist, hR_eq]
  obtain ⟨w, hw_ball, hw_eq⟩ := hc hz_ball
  have hH_eq : HFun (τ w) = z * c_deriv := by
    have : HFun (τ w) / c_deriv = z := hw_eq
    exact (div_eq_iff hc_ne).mp this
  have hH_mem : HFun (τ w) ∈ hexLattice u₀ := by
    rcases hz_mem with ⟨m, n, rfl⟩
    refine ⟨m, n, ?_⟩
    rw [hH_eq]
    field_simp [hc_ne]
  exact HFun_notMem_hexLattice ⟨τ w, hτ_im w hw_ball⟩ hH_mem

/-! ### Section 4: Ramanujan Identities and Evaluating `‖HFun rhoC‖ = B(1/3, 1/6) / (4 π √3)` -/

private lemma normalizedDeriv_eq_qParam_mul_deriv_cusp {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    D f z = Periodic.qParam 1 (z : ℂ) * deriv (UpperHalfPlane.cuspFunction 1 f) (Periodic.qParam 1 (z : ℂ)) := by
  rw [Derivative.normalizedDerivOfComplex]
  have hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
  have hcusp_eq : (f ∘ UpperHalfPlane.ofComplex) =ᶠ[𝓝 (z : ℂ)]
      (UpperHalfPlane.cuspFunction 1 f ∘ Periodic.qParam 1) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds z.2] with w hw
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hw]
    exact (SlashInvariantFormClass.eq_cuspFunction (f := f) (⟨w, hw⟩ : ℍ) one_mem_strictPeriods_SL one_ne_zero).symm
  have hq_norm : ‖Periodic.qParam 1 (z : ℂ)‖ < 1 := by simpa using norm_qParam_lt_one (1 : ℕ) z
  have hdiff_c : DifferentiableAt ℂ (UpperHalfPlane.cuspFunction 1 f) (Periodic.qParam 1 (z : ℂ)) :=
    ModularFormClass.differentiableAt_cuspFunction (f := f) one_pos one_mem_strictPeriods_SL hq_norm
  have hq_deriv : HasDerivAt (Periodic.qParam 1) (2 * Real.pi * I * Periodic.qParam 1 (z : ℂ)) (z : ℂ) := by
    have hfun : Periodic.qParam 1 = fun w : ℂ => Complex.exp (2 * Real.pi * I * w) := by
      ext w; simp [Periodic.qParam]
    rw [hfun]
    have hlin : HasDerivAt (fun w : ℂ => 2 * Real.pi * I * w) (2 * Real.pi * I) (z : ℂ) := by
      simpa using (hasDerivAt_id (z : ℂ)).const_mul (2 * Real.pi * I)
    simpa [mul_comm] using hlin.cexp
  have hcomp := (hdiff_c.hasDerivAt.comp (z : ℂ) hq_deriv).deriv
  rw [hcusp_eq.deriv_eq, hcomp]
  have h2piI : (2 : ℂ) * Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  field_simp [h2piI]

private lemma tendsto_normalizedDeriv_atImInfty {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    Tendsto (D f) atImInfty (𝓝 0) := by
  have hper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
  have hdiff_ball : DifferentiableOn ℂ (UpperHalfPlane.cuspFunction 1 f) (Metric.ball 0 1) :=
    UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos hper f.holo' (ModularFormClass.bdd_at_infty f)
  have hcont_deriv : ContinuousAt (deriv (UpperHalfPlane.cuspFunction 1 f)) 0 :=
    ((hdiff_ball.deriv Metric.isOpen_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))).continuousAt
  have hq0 : Tendsto (fun z : ℍ => Periodic.qParam 1 (z : ℂ)) atImInfty (𝓝 0) :=
    UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one
  have hprod : Tendsto (fun z : ℍ => Periodic.qParam 1 (z : ℂ) *
      deriv (UpperHalfPlane.cuspFunction 1 f) (Periodic.qParam 1 (z : ℂ))) atImInfty (𝓝 0) := by
    simpa using hq0.mul (hcont_deriv.tendsto.comp hq0)
  exact hprod.congr fun z => (normalizedDeriv_eq_qParam_mul_deriv_cusp f z).symm

private def serreDerivativeMF {k : ℤ} (f : ModularForm 𝒮ℒ k) : ModularForm 𝒮ℒ (k + 2) where
  toFun := serreDerivative (k : ℂ) f
  slash_action_eq' := by
    intro g hg
    obtain ⟨γ, rfl⟩ := hg
    have heq := Derivative.serreDerivative_slash_equivariant (k := k) (F := f) f.holo' (γ := γ)
    have hfγ : (f : ℍ → ℂ) ∣[k] γ = f := by
      have h1 := SlashInvariantForm.slash_action_eqn f (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩
      simpa [ModularForm.SL_slash, Matrix.SpecialLinearGroup.mapGL] using h1
    rw [hfγ] at heq
    simpa [ModularForm.SL_slash, Matrix.SpecialLinearGroup.mapGL] using heq
  holo' := Derivative.serreDerivative_mdifferentiable (k : ℂ) f.holo'
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    have heq := Derivative.serreDerivative_slash_equivariant (k := k) (F := f) f.holo' (γ := γ)
    have hfγ : (f : ℍ → ℂ) ∣[k] γ = f := by
      have h1 := SlashInvariantForm.slash_action_eqn f (Matrix.SpecialLinearGroup.mapGL ℝ γ) ⟨γ, rfl⟩
      simpa [ModularForm.SL_slash, Matrix.SpecialLinearGroup.mapGL] using h1
    rw [hfγ] at heq
    rw [heq]
    have hD : IsBoundedAtImInfty (D f) :=
      ((tendsto_normalizedDeriv_atImInfty f).norm.isBoundedUnder_le).isBigO_one ℝ
    have hE2f : IsBoundedAtImInfty (fun z : ℍ => (k : ℂ) * 12⁻¹ * E2 z * f z) := by
      have h1 : IsBoundedAtImInfty (fun z : ℍ => E2 z * f z) :=
        EisensteinSeries.isBoundedAtImInfty_E2.mul (ModularFormClass.bdd_at_infty f)
      change (fun z : ℍ => (k : ℂ) * 12⁻¹ * E2 z * f z) =O[atImInfty] (1 : ℍ → ℝ)
      simpa [mul_assoc] using h1.const_mul_left ((k : ℂ) * 12⁻¹)
    exact hD.sub hE2f

private lemma tendsto_E2_atImInfty : Tendsto E2 atImInfty (𝓝 1) := by
  have hsum : ∀ z : ℍ, E2 z = 1 - 24 * ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
      Complex.exp (2 * Real.pi * I * z) ^ (n + 1) := by
    intro z
    rw [EisensteinSeries.E2_eq_tsum_cexp]
    congr 2
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma 1 n : ℂ) *
      Complex.exp (2 * Real.pi * I * z) ^ n)]
  have htail : Tendsto (fun z : ℍ => ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
      Complex.exp (2 * Real.pi * I * z) ^ (n + 1)) atImInfty (𝓝 0) := by
    have hq_le : ∀ᶠ z : ℍ in atImInfty, ‖Complex.exp (2 * Real.pi * I * z)‖ ≤ 1 / 2 := by
      have hq0 := UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one
      filter_upwards [hq0.eventually (Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2))] with z hz
      simpa [Periodic.qParam, Metric.mem_ball, dist_zero_right] using hz.le
    have hdom : ∀ᶠ z : ℍ in atImInfty,
        ‖∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (2 * Real.pi * I * z) ^ (n + 1)‖ ≤
          ‖Complex.exp (2 * Real.pi * I * z)‖ * ∑' n : ℕ, ((n + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ n := by
      filter_upwards [hq_le] with z hz
      have hfactor : (∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
          Complex.exp (2 * Real.pi * I * z) ^ (n + 1)) =
          Complex.exp (2 * Real.pi * I * z) *
            ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) * Complex.exp (2 * Real.pi * I * z) ^ n := by
        rw [← tsum_mul_left]
        congr 1; ext n; ring
      rw [hfactor, norm_mul]
      gcongr
      have hs : Summable fun n : ℕ => ((n + 1 : ℝ) ^ 2) * (1 / 2 : ℝ) ^ n := by
        have h1 := summable_norm_pow_mul_geometric_of_norm_lt_one 2
          (show ‖(1 / 2 : ℝ)‖ < 1 by norm_num)
        have h2 := (summable_nat_add_iff 1).mpr h1
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (h2.mul_left 2)
        have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 * (1 / 2 : ℝ) ^ (n + 1) := by positivity
        rw [Real.norm_of_nonneg hnn]
        push_cast
        rw [pow_succ']
        ring_nf; linarith
      refine (norm_tsum_le_tsum_norm ?_).trans (Summable.tsum_le_tsum (fun n => ?_) ?_ hs)
      · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
          rw [norm_mul, Complex.norm_natCast, norm_pow]
          have hsig : ArithmeticFunction.sigma 1 (n + 1) ≤ (n + 1) ^ 2 := by
            simpa using ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)
          have hsigR : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by exact_mod_cast hsig
          exact mul_le_mul hsigR (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity) (by positivity)) hs
      · rw [norm_mul, Complex.norm_natCast, norm_pow]
        have hsig : ArithmeticFunction.sigma 1 (n + 1) ≤ (n + 1) ^ 2 := by
          simpa using ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)
        have hsigR : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by exact_mod_cast hsig
        exact mul_le_mul hsigR (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity) (by positivity)
      · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
          rw [norm_mul, Complex.norm_natCast, norm_pow]
          have hsig : ArithmeticFunction.sigma 1 (n + 1) ≤ (n + 1) ^ 2 := by
            simpa using ArithmeticFunction.sigma_le_pow_succ 1 (n + 1)
          have hsigR : (ArithmeticFunction.sigma 1 (n + 1) : ℝ) ≤ (n + 1 : ℝ) ^ 2 := by exact_mod_cast hsig
          exact mul_le_mul hsigR (pow_le_pow_left₀ (norm_nonneg _) hz n) (by positivity) (by positivity)) hs
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) hdom ?_
    have hq0 : Tendsto (fun z : ℍ => ‖Complex.exp (2 * Real.pi * I * z)‖) atImInfty (𝓝 0) := by
      have := (UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one).norm
      simpa [Periodic.qParam] using this
    simpa using hq0.mul_const _
  have h1 : Tendsto (fun z : ℍ => (1 : ℂ) - 24 * ∑' n : ℕ, (ArithmeticFunction.sigma 1 (n + 1) : ℂ) *
      Complex.exp (2 * Real.pi * I * z) ^ (n + 1)) atImInfty (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (htail.const_mul (24 : ℂ))
  exact h1.congr fun z => (hsum z).symm

private lemma tendsto_E_atImInfty {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    Tendsto (E hk) atImInfty (𝓝 1) := by
  have hcont : ContinuousAt (UpperHalfPlane.cuspFunction 1 (E hk)) 0 :=
    (ModularFormClass.differentiableAt_cuspFunction (f := E hk) one_pos one_mem_strictPeriods_SL
      (by simp : ‖(0 : ℂ)‖ < 1)).continuousAt
  have h0 : UpperHalfPlane.cuspFunction 1 (E hk) 0 = 1 := by
    simpa [UpperHalfPlane.qExpansion_coeff] using EisensteinSeries.E_qExpansion_coeff_zero hk hk2
  have hq0 := UpperHalfPlane.qParam_tendsto_atImInfty zero_lt_one
  have ht := hcont.tendsto.comp hq0
  rw [h0] at ht
  exact ht.congr fun z => SlashInvariantFormClass.eq_cuspFunction (f := E hk) z one_mem_strictPeriods_SL one_ne_zero

private lemma serreDerivative_E₄ : ∀ z : ℍ, serreDerivative 4 E₄ z = -(1 / 3 : ℂ) * E₆ z := by
  have hfin : Module.finrank ℂ (ModularForm 𝒮ℒ 6) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp ModularForm.levelOne_weight_six_rank_one
  have hne : (E₆ : ModularForm 𝒮ℒ 6) ≠ 0 := EisensteinSeries.E_ne_zero (by norm_num) ⟨3, rfl⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' E₆ hne).mp hfin (serreDerivativeMF E₄)
  have ht_lhs : Tendsto (fun z : ℍ => (serreDerivativeMF E₄ : ℍ → ℂ) z) atImInfty (𝓝 (-(1 / 3 : ℂ))) := by
    have h1 := tendsto_normalizedDeriv_atImInfty E₄
    have h2 := tendsto_E2_atImInfty
    have h3 := tendsto_E_atImInfty (k := 4) (by norm_num) ⟨2, rfl⟩
    have hsub : Tendsto (fun z : ℍ => D E₄ z - (4 : ℂ) * 12⁻¹ * E2 z * E₄ z) atImInfty
        (𝓝 (0 - (4 : ℂ) * 12⁻¹ * 1 * 1)) :=
      h1.sub ((h2.const_mul ((4 : ℂ) * 12⁻¹)).mul h3)
    have hval : (0 : ℂ) - (4 : ℂ) * 12⁻¹ * 1 * 1 = -(1 / 3 : ℂ) := by norm_num
    rw [hval] at hsub
    exact hsub.congr fun z => rfl
  have ht_rhs : Tendsto (fun z : ℍ => (c • E₆ : ModularForm 𝒮ℒ 6) z) atImInfty (𝓝 c) := by
    simpa using (tendsto_E_atImInfty (k := 6) (by norm_num) ⟨3, rfl⟩).const_mul c
  rw [hc] at ht_rhs
  have hc_eq : c = -(1 / 3 : ℂ) := tendsto_nhds_unique ht_rhs ht_lhs
  intro z
  change (serreDerivativeMF E₄ : ℍ → ℂ) z = -(1 / 3 : ℂ) * E₆ z
  rw [← hc, hc_eq]
  rfl

private lemma serreDerivative_E₆ : ∀ z : ℍ, serreDerivative 6 E₆ z = -(1 / 2 : ℂ) * E₄ z ^ 2 := by
  have hrank8 : Module.rank ℂ (ModularForm 𝒮ℒ 8) = 1 := by
    have h1 := ModularForm.rank_eq_one_add_rank_cuspForm (k := 8) (by norm_num) ⟨4, rfl⟩
    have h2 := CuspForm.rank_eq_zero_of_weight_lt_twelve (k := 8) (by norm_num)
    simpa [h2] using h1
  have hfin : Module.finrank ℂ (ModularForm 𝒮ℒ 8) = 1 :=
    Module.rank_eq_one_iff_finrank_eq_one.mp hrank8
  let E₄sq : ModularForm 𝒮ℒ 8 := ModularForm.mcast (by decide) (E₄.pow 2)
  have hE₄sq_apply : ∀ z : ℍ, E₄sq z = E₄ z ^ 2 := fun z => by
    change (ModularForm.mcast (by decide) (E₄.pow 2) : ℍ → ℂ) z = E₄ z ^ 2
    rw [ModularForm.coe_mcast, ModularForm.coe_pow]
    rfl
  have hE₄sq_lim : Tendsto (fun z : ℍ => E₄sq z) atImInfty (𝓝 1) := by
    have h4 := (tendsto_E_atImInfty (k := 4) (by norm_num) ⟨2, rfl⟩).pow 2
    simpa [hE₄sq_apply] using h4
  have hne : E₄sq ≠ 0 := by
    intro h0
    have hz : Tendsto (fun z : ℍ => E₄sq z) atImInfty (𝓝 0) := by simp [h0]
    exact one_ne_zero (tendsto_nhds_unique hE₄sq_lim hz)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' E₄sq hne).mp hfin (serreDerivativeMF E₆)
  have ht_lhs : Tendsto (fun z : ℍ => (serreDerivativeMF E₆ : ℍ → ℂ) z) atImInfty (𝓝 (-(1 / 2 : ℂ))) := by
    have h1 := tendsto_normalizedDeriv_atImInfty E₆
    have h2 := tendsto_E2_atImInfty
    have h3 := tendsto_E_atImInfty (k := 6) (by norm_num) ⟨3, rfl⟩
    have hsub : Tendsto (fun z : ℍ => D E₆ z - (6 : ℂ) * 12⁻¹ * E2 z * E₆ z) atImInfty
        (𝓝 (0 - (6 : ℂ) * 12⁻¹ * 1 * 1)) :=
      h1.sub ((h2.const_mul ((6 : ℂ) * 12⁻¹)).mul h3)
    have hval : (0 : ℂ) - (6 : ℂ) * 12⁻¹ * 1 * 1 = -(1 / 2 : ℂ) := by norm_num
    rw [hval] at hsub
    exact hsub.congr fun z => rfl
  have ht_rhs : Tendsto (fun z : ℍ => (c • E₄sq : ModularForm 𝒮ℒ 8) z) atImInfty (𝓝 c) := by
    simpa using hE₄sq_lim.const_mul c
  rw [hc] at ht_rhs
  have hc_eq : c = -(1 / 2 : ℂ) := tendsto_nhds_unique ht_rhs ht_lhs
  intro z
  change (serreDerivativeMF E₆ : ℍ → ℂ) z = -(1 / 2 : ℂ) * E₄ z ^ 2
  rw [← hc, hc_eq]
  change (-(1 / 2 : ℂ)) * E₄sq z = -(1 / 2 : ℂ) * E₄ z ^ 2
  rw [hE₄sq_apply]

private lemma D_E₄_eq (z : ℍ) : D E₄ z = (1 / 3 : ℂ) * (E2 z * E₄ z - E₆ z) := by
  have h := serreDerivative_E₄ z
  simp only [serreDerivative_apply] at h
  linear_combination h

private lemma D_E₆_eq (z : ℍ) : D E₆ z = (1 / 2 : ℂ) * (E2 z * E₆ z - E₄ z ^ 2) := by
  have h := serreDerivative_E₆ z
  simp only [serreDerivative_apply] at h
  linear_combination h

private lemma E₄_rho_eq_zero : E₄ rho = 0 := by
  let g : SL(2, ℤ) := ModularGroup.S * ModularGroup.T
  have hg_smul : g • rho = rho := by
    apply UpperHalfPlane.ext
    rw [mul_smul, UpperHalfPlane.modular_S_smul, UpperHalfPlane.modular_T_smul]
    simp only [UpperHalfPlane.coe_vadd, Complex.ofReal_one]
    change (-(1 + rhoC))⁻¹ = rhoC
    have h := neg_inv_rhoC_add_one
    rw [neg_div, one_div, add_comm, ← inv_neg] at h
    exact h
  have hdenom : denom g rho = omega := by
    rw [ModularGroup.denom_apply]
    have hg10 : g 1 0 = 1 := by decide
    have hg11 : g 1 1 = 1 := by decide
    simp [hg10, hg11, rho, rhoC_add_one]
  have hsl : E₄ (g • rho) = denom g rho ^ (4 : ℤ) * E₄ rho :=
    SlashInvariantForm.slash_action_eqn'' E₄ (show Matrix.SpecialLinearGroup.mapGL ℝ g ∈ 𝒮ℒ from ⟨g, rfl⟩) rho
  rw [hg_smul, hdenom] at hsl
  have homega4 : omega ^ 4 ≠ 1 := by
    intro h1
    have hsq2 : omega ^ 4 = -omega := by
      have h3 : omega ^ 3 = -1 := by
        calc omega ^ 3 = omega * omega ^ 2 := by ring
          _ = omega * (omega - 1) := by rw [omega_sq]
          _ = omega ^ 2 - omega := by ring
          _ = (omega - 1) - omega := by rw [omega_sq]
          _ = -1 := by ring
      calc omega ^ 4 = omega ^ 3 * omega := by ring
        _ = -omega := by rw [h3]; ring
    rw [hsq2] at h1
    have him := congrArg Complex.im h1
    simp [omega_im] at him
  have hmul : E₄ rho * (omega ^ 4 - 1) = 0 := by
    norm_cast at hsl
    linear_combination -hsl
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr homega4)

/-! #### Ray `z(y) = -1/2 + I * y` (`y > 0`): Reality, Positivity, and Beta Substitution -/

private def rayC (y : ℝ) : ℂ := -(1 / 2 : ℂ) + I * (y : ℂ)

private lemma rayC_im (y : ℝ) : (rayC y).im = y := by simp [rayC]

private def rayH (y : ℝ) (hy : 0 < y) : ℍ := ⟨rayC y, by simpa [rayC_im] using hy⟩

private lemma rayC_exp_two_pi_I (y : ℝ) :
    Complex.exp (2 * Real.pi * I * rayC y) = (-Real.exp (-2 * Real.pi * y) : ℝ) := by
  have h : (2 : ℂ) * Real.pi * I * rayC y = -(Real.pi : ℂ) * I + ((-2 * Real.pi * y : ℝ) : ℂ) := by
    simp only [rayC]; push_cast; ring_nf; rw [I_sq]; ring
  rw [h, Complex.exp_add, show -(Real.pi : ℂ) * I = -(Real.pi * I) by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, ← Complex.ofReal_exp]
  push_cast; ring

private lemma E_rayH_im_zero {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) {y : ℝ} (hy : 0 < y) :
    (E hk (rayH y hy)).im = 0 := by
  rw [EisensteinSeries.q_expansion_bernoulli hk hk2 (rayH y hy)]
  have hq : Complex.exp (2 * Real.pi * I * (rayH y hy : ℂ)) = ((-Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) :=
    rayC_exp_two_pi_I y
  have htsum_eq : (∑' n : ℕ+, (ArithmeticFunction.sigma (k - 1) n : ℂ) *
      Complex.exp (2 * Real.pi * I * (rayH y hy : ℂ)) ^ (n : ℤ)) =
      ↑(∑' n : ℕ+, (ArithmeticFunction.sigma (k - 1) n : ℝ) * (-Real.exp (-2 * Real.pi * y)) ^ (n : ℕ)) := by
    have hcast : (fun n : ℕ+ => (ArithmeticFunction.sigma (k - 1) n : ℂ) *
        Complex.exp (2 * Real.pi * I * (rayH y hy : ℂ)) ^ (n : ℤ)) =
        fun n : ℕ+ => (((ArithmeticFunction.sigma (k - 1) n : ℝ) *
          (-Real.exp (-2 * Real.pi * y)) ^ (n : ℕ) : ℝ) : ℂ) := by
      ext n
      rw [hq, zpow_natCast]
      push_cast; rfl
    rw [hcast, ← Complex.ofReal_tsum]
  have hcoeff_eq : (2 * (k : ℂ) / (bernoulli k : ℂ)) =
      (((2 * (k : ℝ) / (bernoulli k : ℝ)) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [htsum_eq, hcoeff_eq, ← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.ofReal_im]

private def GReal (y : ℝ) : ℝ :=
  Real.exp (-Real.pi * y / 3) * ∏' n : ℕ, (1 - (-Real.exp (-2 * Real.pi * y)) ^ (n + 1)) ^ 4

private lemma GReal_pos {y : ℝ} (hy : 0 < y) : 0 < GReal y := by
  have hr : |(-Real.exp (-2 * Real.pi * y))| < 1 := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hmult : Multipliable fun n : ℕ => (1 : ℝ) - (-Real.exp (-2 * Real.pi * y)) ^ (n + 1) := by
    have hsum : Summable fun n : ℕ => ‖-((-Real.exp (-2 * Real.pi * y)) ^ (n + 1))‖ := by
      have hg := summable_geometric_of_lt_one (abs_nonneg _) hr
      have hg1 := (summable_nat_add_iff 1).mpr hg
      refine hg1.congr fun n => ?_
      rw [norm_neg, Real.norm_eq_abs, abs_pow]
    have hm := multipliable_one_add_of_summable (f := fun n : ℕ => -((-Real.exp (-2 * Real.pi * y)) ^ (n + 1))) hsum
    exact hm.congr fun n => by ring
  have hprod_ne : (∏' n : ℕ, ((1 : ℝ) - (-Real.exp (-2 * Real.pi * y)) ^ (n + 1))) ≠ 0 := by
    have hne : ∀ n : ℕ, (1 : ℝ) + -((-Real.exp (-2 * Real.pi * y)) ^ (n + 1)) ≠ 0 := by
      intro n
      have hpow : |(-Real.exp (-2 * Real.pi * y)) ^ (n + 1)| < 1 := by
        rw [abs_pow]
        exact pow_lt_one₀ (abs_nonneg _) hr (Nat.succ_ne_zero n)
      linarith [(abs_lt.mp hpow).2]
    have hsum : Summable fun n : ℕ => ‖-((-Real.exp (-2 * Real.pi * y)) ^ (n + 1))‖ := by
      have hg := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (abs_nonneg _) hr)
      exact hg.congr fun n => by rw [norm_neg, Real.norm_eq_abs, abs_pow]
    have h1 := tprod_one_add_ne_zero_of_summable hne hsum
    simpa [sub_eq_add_neg] using h1
  have hprod_pos : 0 < ∏' n : ℕ, (1 - (-Real.exp (-2 * Real.pi * y)) ^ (n + 1)) ^ 4 := by
    rw [hmult.tprod_pow 4]
    have hsq : 0 < (∏' n : ℕ, (1 - (-Real.exp (-2 * Real.pi * y)) ^ (n + 1))) ^ 2 :=
      sq_pos_of_ne_zero hprod_ne
    have : (∏' n : ℕ, (1 - (-Real.exp (-2 * Real.pi * y)) ^ (n + 1))) ^ 4 =
        ((∏' n : ℕ, (1 - (-Real.exp (-2 * Real.pi * y)) ^ (n + 1))) ^ 2) ^ 2 := by ring
    rw [this]; positivity
  exact mul_pos (Real.exp_pos _) hprod_pos

private lemma eta_pow_four_rayC {y : ℝ} (hy : 0 < y) :
    ModularForm.eta (rayC y) ^ 4 =
      Complex.exp (-(Real.pi : ℂ) * I / 6) * (GReal y : ℂ) := by
  have hz : rayC y ∈ upperHalfPlaneSet := by simpa [rayC_im] using hy
  rw [eta_pow_four_eq hz, rayC_exp_two_pi_I y, psi, GReal]
  have hexp : Complex.exp ((Real.pi : ℂ) * I * rayC y / 3) =
      Complex.exp (-(Real.pi : ℂ) * I / 6) * (Real.exp (-Real.pi * y / 3) : ℂ) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [rayC]; push_cast; ring_nf; rw [I_sq]; ring
  rw [hexp, Complex.ofReal_mul, mul_assoc]
  congr 2
  have hr : |(-Real.exp (-2 * Real.pi * y))| < 1 := by
    rw [abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hmultR : Multipliable fun n : ℕ => (1 : ℝ) - (-Real.exp (-2 * Real.pi * y)) ^ (n + 1) := by
    have hsum : Summable fun n : ℕ => ‖-((-Real.exp (-2 * Real.pi * y)) ^ (n + 1))‖ := by
      have hg := (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (abs_nonneg _) hr)
      exact hg.congr fun n => by rw [norm_neg, Real.norm_eq_abs, abs_pow]
    exact (multipliable_one_add_of_summable hsum).congr fun n => by ring
  have hmultR4 : Multipliable fun n : ℕ => ((1 : ℝ) - (-Real.exp (-2 * Real.pi * y)) ^ (n + 1)) ^ 4 := by
    have hp := hmultR.hasProd.pow 4
    exact ⟨_, hp⟩
  have hhas : HasProd (fun n : ℕ => (1 - ((-Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) ^ (n + 1)) ^ 4)
      ((∏' n : ℕ, ((1 : ℝ) - (-Real.exp (-2 * Real.pi * y)) ^ (n + 1)) ^ 4 : ℝ) : ℂ) := by
    have hmap := hmultR4.hasProd.map Complex.ofRealHom Complex.continuous_ofReal
    refine hmap.congr_fun fun n => ?_
    simp [Complex.ofRealHom]
  exact hhas.tprod_eq

private lemma norm_eta_pow_four_rayC {y : ℝ} (hy : 0 < y) :
    ‖ModularForm.eta (rayC y) ^ 4‖ = GReal y := by
  rw [eta_pow_four_rayC hy, norm_mul,
      show -(Real.pi : ℂ) * I / 6 = ((-(Real.pi / 6) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (GReal_pos hy).le]

private lemma discriminant_rayH {y : ℝ} (hy : 0 < y) :
    ModularForm.discriminant (rayH y hy) = -(GReal y ^ 6 : ℂ) := by
  have h : ModularForm.discriminant (rayH y hy) = (ModularForm.eta (rayC y) ^ 4) ^ 6 := by
    change ModularForm.eta (rayC y) ^ 24 = (ModularForm.eta (rayC y) ^ 4) ^ 6
    ring
  rw [h, eta_pow_four_rayC hy, mul_pow, ← Complex.exp_nat_mul]
  have hpi : (6 : ℕ) * (-(Real.pi : ℂ) * I / 6) = -(Real.pi * I) := by push_cast; ring
  rw [hpi, Complex.exp_neg, Complex.exp_pi_mul_I]
  ring

private def e4R (y : ℝ) : ℝ := (E₄ (UpperHalfPlane.ofComplex (rayC y))).re
private def e6R (y : ℝ) : ℝ := (E₆ (UpperHalfPlane.ofComplex (rayC y))).re

private lemma e4R_eq {y : ℝ} (hy : 0 < y) : ((e4R y : ℝ) : ℂ) = E₄ (rayH y hy) := by
  have hz : UpperHalfPlane.ofComplex (rayC y) = rayH y hy :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa [rayC_im] using hy)
  rw [e4R, hz]
  exact Complex.ext rfl (E_rayH_im_zero (k := 4) (by norm_num) ⟨2, rfl⟩ hy).symm

private lemma e6R_eq {y : ℝ} (hy : 0 < y) : ((e6R y : ℝ) : ℂ) = E₆ (rayH y hy) := by
  have hz : UpperHalfPlane.ofComplex (rayC y) = rayH y hy :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa [rayC_im] using hy)
  rw [e6R, hz]
  exact Complex.ext rfl (E_rayH_im_zero (k := 6) (by norm_num) ⟨3, rfl⟩ hy).symm

private lemma e6R_sq_sub_e4R_cube {y : ℝ} (hy : 0 < y) :
    e6R y ^ 2 - e4R y ^ 3 = 1728 * GReal y ^ 6 := by
  have hd := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (rayH y hy)
  rw [discriminant_rayH hy, ← e4R_eq hy, ← e6R_eq hy] at hd
  have h1 := congrArg Complex.re (show (1728 : ℂ) * -(GReal y ^ 6 : ℂ) = (e4R y : ℂ) ^ 3 - (e6R y : ℂ) ^ 2 by
    linear_combination 1728 * hd)
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_sub, ← Complex.ofReal_neg,
    show (1728 : ℂ) = ((1728 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re] at h1
  linarith

private lemma hasDerivAt_ray_re {k : ℤ} (f : ModularForm 𝒮ℒ k)
    (_hreal : ∀ y : ℝ, 0 < y → (f (UpperHalfPlane.ofComplex (rayC y))).im = 0)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun s : ℝ => (f (UpperHalfPlane.ofComplex (rayC s))).re)
      (-2 * Real.pi * (D f (rayH y hy)).re) y := by
  have hz : rayC y ∈ upperHalfPlaneSet := by simpa [rayC_im] using hy
  have hdiff : DifferentiableAt ℂ (f ∘ UpperHalfPlane.ofComplex) (rayC y) :=
    UpperHalfPlane.mdifferentiableAt_iff.mp (f.holo' (rayH y hy))
  have hray_d : HasDerivAt rayC I y := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (fun s : ℝ => -(1 / 2 : ℂ) + I * (s : ℂ)) (0 + I * 1) y :=
      (hasDerivAt_const y (-(1 / 2 : ℂ))).fun_add (h1.const_mul I)
    exact h2.congr_deriv (by ring)
  have hcomp : HasDerivAt (fun s : ℝ => f (UpperHalfPlane.ofComplex (rayC s)))
      (deriv (f ∘ UpperHalfPlane.ofComplex) (rayC y) * I) y :=
    ((hdiff.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hray_d).congr_deriv (by simp [mul_comm])
  have hderiv_eq : deriv (f ∘ UpperHalfPlane.ofComplex) (rayC y) * I =
      (-2 * Real.pi : ℂ) * D f (rayH y hy) := by
    rw [Derivative.normalizedDerivOfComplex]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hI2 : I * I = -1 := by rw [← pow_two, I_sq]
    change deriv (f ∘ UpperHalfPlane.ofComplex) (rayC y) * I =
      (-2 * Real.pi : ℂ) * ((2 * Real.pi * I)⁻¹ * deriv (f ∘ UpperHalfPlane.ofComplex) (rayC y))
    field_simp [hpi, I_ne_zero]
    linear_combination deriv (f ∘ UpperHalfPlane.ofComplex) (rayC y) * hI2
  rw [hderiv_eq] at hcomp
  have hre : HasDerivAt (fun s : ℝ => (f (UpperHalfPlane.ofComplex (rayC s))).re)
      ((-2 * Real.pi : ℂ) * D f (rayH y hy)).re y :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hcomp
  refine hre.congr_deriv ?_
  simp [Complex.mul_re]

private lemma exp_neg_pi_sqrt_three_le_200 : Real.exp (-Real.pi * Real.sqrt 3) ≤ 1 / 200 := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hsq3 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hprod : (5.4 : ℝ) ≤ Real.pi * Real.sqrt 3 := by nlinarith
  have h200 : (200 : ℝ) ≤ Real.exp 5.4 := by
    have h1 := Real.sum_le_exp_of_nonneg (x := (5.4 : ℝ)) (by norm_num) 10
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, Nat.factorial,
      Nat.cast_one, Nat.cast_mul, div_one, zero_add] at h1
    norm_num at h1
    linarith
  calc Real.exp (-Real.pi * Real.sqrt 3)
      = (Real.exp (Real.pi * Real.sqrt 3))⁻¹ := by rw [← Real.exp_neg]; congr 1; ring
    _ ≤ (Real.exp 5.4)⁻¹ := inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hprod)
    _ ≤ (200 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h200
    _ = 1 / 200 := by norm_num

private lemma nat_pow_six_le_nine_pow (n : ℕ) (hn : 3 ≤ n) : n ^ 6 ≤ 9 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have h1 : (k + 1) ^ 6 ≤ 9 * k ^ 6 := by
      -- (1 + 1/k)^6 ≤ (4/3)^6 = 4096/729 < 9, i.e. 3^6 * (k+1)^6 ≤ 9 * 3^6 * k^6, wait: (k+1)^6 ≤ (4/3)^6 k^6
      have h43 : 3 * (k + 1) ≤ 4 * k := by omega
      have hpow := Nat.pow_le_pow_left h43 6
      rw [mul_pow, mul_pow] at hpow
      have h729 : 3 ^ 6 = 729 := by norm_num
      have h4096 : 4 ^ 6 = 4096 := by norm_num
      rw [h729, h4096] at hpow
      omega
    calc (k + 1) ^ 6 ≤ 9 * k ^ 6 := h1
      _ ≤ 9 * 9 ^ k := Nat.mul_le_mul_left 9 ih
      _ = 9 ^ (k + 1) := by rw [pow_succ']

private lemma e6R_pos_of_ge {y : ℝ} (hy : Real.sqrt 3 / 2 ≤ y) : 0 < e6R y := by
  have hy_pos : 0 < y := lt_of_lt_of_le (by positivity) hy
  have hq_exp : Real.exp (-2 * Real.pi * y) ≤ 1 / 200 := by
    have hle : -2 * Real.pi * y ≤ -Real.pi * Real.sqrt 3 := by nlinarith [Real.pi_pos]
    exact le_trans (Real.exp_le_exp.mpr hle) exp_neg_pi_sqrt_three_le_200
  have hq_eq : E₆ (rayH y hy_pos) =
      1 - (504 : ℂ) * ∑' n : ℕ+, (ArithmeticFunction.sigma 5 n : ℂ) *
        ((-Real.exp (-2 * Real.pi * y) : ℝ) : ℂ) ^ (n : ℕ) := by
    have h := EisensteinSeries.q_expansion_bernoulli (k := 6) (by norm_num) ⟨3, rfl⟩ (rayH y hy_pos)
    have hB6 : bernoulli 6 = 1 / 42 := by decide +kernel
    have hcoef : (2 * ((6 : ℕ) : ℂ) / (bernoulli 6 : ℂ)) = 504 := by
      rw [hB6]; push_cast; norm_num
    rw [h, hcoef]
    refine congrArg (fun s : ℂ => (1 : ℂ) - 504 * s) (tsum_congr fun n => ?_)
    rw [zpow_natCast]
    exact congrArg _ (congrArg (· ^ (n : ℕ)) (rayC_exp_two_pi_I y))
  set r : ℝ := Real.exp (-2 * Real.pi * y)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ 1 / 200 := hq_exp
  have hr_lt : r < 1 := by linarith
  have hsumm : Summable fun n : ℕ => (ArithmeticFunction.sigma 5 n : ℝ) * (-r) ^ n := by
    have hC := EisensteinSeries.summable_sigma_mul_cexp_pow (k := 6) (by norm_num) (rayH y hy_pos)
    have hRe := hC.map Complex.reCLM Complex.reCLM.continuous
    refine hRe.congr fun n => ?_
    change ((ArithmeticFunction.sigma 5 n : ℂ) * Complex.exp (2 * Real.pi * I * rayC y) ^ n).re = _
    rw [rayC_exp_two_pi_I y]
    have hcast : (ArithmeticFunction.sigma 5 n : ℂ) * ((-r : ℝ) : ℂ) ^ n =
        (((ArithmeticFunction.sigma 5 n : ℝ) * (-r) ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have he6_re : e6R y = 1 - 504 * ∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 1) : ℝ) * (-r) ^ (n + 1) := by
    have h1 := congrArg Complex.re (e6R_eq hy_pos)
    rw [Complex.ofReal_re, hq_eq] at h1
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma 5 n : ℂ) * ((-r : ℝ) : ℂ) ^ n)] at h1
    have hcast : (fun n : ℕ => (ArithmeticFunction.sigma 5 (n + 1) : ℂ) * ((-r : ℝ) : ℂ) ^ (n + 1)) =
        fun n : ℕ => (((ArithmeticFunction.sigma 5 (n + 1) : ℝ) * (-r) ^ (n + 1) : ℝ) : ℂ) := by
      ext n; push_cast; rfl
    rw [hcast, ← Complex.ofReal_tsum] at h1
    simpa [Complex.sub_re, Complex.mul_re] using h1
  rw [he6_re]
  have hsumm1 : Summable fun n : ℕ => (ArithmeticFunction.sigma 5 (n + 1) : ℝ) * (-r) ^ (n + 1) :=
    (summable_nat_add_iff 1).mpr hsumm
  have hsplit1 := hsumm1.tsum_eq_zero_add
  have hsumm2 : Summable fun n : ℕ => (ArithmeticFunction.sigma 5 (n + 2) : ℝ) * (-r) ^ (n + 2) :=
    (summable_nat_add_iff 1).mpr hsumm1
  have hsplit2 := hsumm2.tsum_eq_zero_add
  have hsig1 : ArithmeticFunction.sigma 5 1 = 1 := by decide
  have hsig2 : ArithmeticFunction.sigma 5 2 = 33 := by decide
  have htail_le : |∑' n : ℕ, (ArithmeticFunction.sigma 5 (n + 3) : ℝ) * (-r) ^ (n + 3)| ≤
      (9 / 200 : ℝ) ^ 3 / (1 - 9 / 200) := by
    have hgeom : Summable fun n : ℕ => (9 / 200 : ℝ) ^ (n + 3) :=
      (summable_nat_add_iff 3).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num))
    have hterm : ∀ n : ℕ, ‖(ArithmeticFunction.sigma 5 (n + 3) : ℝ) * (-r) ^ (n + 3)‖ ≤
        (9 / 200 : ℝ) ^ (n + 3) := by
      intro n
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg,
          abs_of_pos hr_pos]
      have hs1 : ArithmeticFunction.sigma 5 (n + 3) ≤ (n + 3) ^ 6 := by
        simpa using ArithmeticFunction.sigma_le_pow_succ 5 (n + 3)
      have hs2 : (n + 3) ^ 6 ≤ 9 ^ (n + 3) := nat_pow_six_le_nine_pow (n + 3) (by omega)
      have hsR : (ArithmeticFunction.sigma 5 (n + 3) : ℝ) ≤ (9 : ℝ) ^ (n + 3) := by
        exact_mod_cast le_trans hs1 hs2
      calc (ArithmeticFunction.sigma 5 (n + 3) : ℝ) * r ^ (n + 3)
          ≤ (9 : ℝ) ^ (n + 3) * (1 / 200 : ℝ) ^ (n + 3) :=
            mul_le_mul hsR (pow_le_pow_left₀ hr_pos.le hr_le _) (by positivity) (by positivity)
        _ = (9 / 200 : ℝ) ^ (n + 3) := by rw [← mul_pow]; norm_num
    have hnorm_sum : Summable fun n : ℕ => ‖(ArithmeticFunction.sigma 5 (n + 3) : ℝ) * (-r) ^ (n + 3)‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom
    have h1 := (norm_tsum_le_tsum_norm hnorm_sum).trans (Summable.tsum_le_tsum hterm hnorm_sum hgeom)
    have hgeom_val : ∑' n : ℕ, (9 / 200 : ℝ) ^ (n + 3) = (9 / 200 : ℝ) ^ 3 / (1 - 9 / 200) := by
      have hfactor : (fun n : ℕ => (9 / 200 : ℝ) ^ (n + 3)) =
          fun n : ℕ => (9 / 200 : ℝ) ^ 3 * (9 / 200 : ℝ) ^ n := by
        ext n; rw [pow_add, mul_comm]
      rw [hfactor, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    rwa [Real.norm_eq_abs, hgeom_val] at h1
  rw [hsplit1, hsplit2]
  simp only [Nat.zero_add, hsig1, hsig2, Nat.cast_one, Nat.cast_ofNat, pow_one, one_mul]
  have hr2 : r ^ 2 ≤ (1 / 200 : ℝ) ^ 2 := by nlinarith
  have htail_upper := (abs_le.mp htail_le).2
  nlinarith

private lemma e4R_sqrt_three_div_two : e4R (Real.sqrt 3 / 2) = 0 := by
  have hy : 0 < Real.sqrt 3 / 2 := by positivity
  have h1 := e4R_eq hy
  have hray : rayH (Real.sqrt 3 / 2) hy = rho := by
    apply UpperHalfPlane.ext
    simp [rayH, rayC, rho, rhoC]
  rw [hray, E₄_rho_eq_zero] at h1
  exact Complex.ofReal_eq_zero.mp h1

private lemma hasDerivAt_e4R {y : ℝ} (hy : 0 < y) :
    HasDerivAt e4R (-2 * Real.pi * ((1 / 3 : ℝ) * ((E2 (rayH y hy)).re * e4R y - e6R y))) y := by
  have hd := hasDerivAt_ray_re E₄ (fun s hs => by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa [rayC_im] using hs)]
    exact E_rayH_im_zero (k := 4) (by norm_num) ⟨2, rfl⟩ hs) hy
  have hD : (D E₄ (rayH y hy)).re = (1 / 3 : ℝ) * ((E2 (rayH y hy)).re * e4R y - e6R y) := by
    rw [D_E₄_eq, ← e4R_eq hy, ← e6R_eq hy]
    simp [Complex.mul_re, Complex.sub_re]
  rw [hD] at hd
  exact hd

private lemma hasDerivAt_e6R {y : ℝ} (hy : 0 < y) :
    HasDerivAt e6R (-2 * Real.pi * ((1 / 2 : ℝ) * ((E2 (rayH y hy)).re * e6R y - e4R y ^ 2))) y := by
  have hd := hasDerivAt_ray_re E₆ (fun s hs => by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa [rayC_im] using hs)]
    exact E_rayH_im_zero (k := 6) (by norm_num) ⟨3, rfl⟩ hs) hy
  have hD : (D E₆ (rayH y hy)).re = (1 / 2 : ℝ) * ((E2 (rayH y hy)).re * e6R y - e4R y ^ 2) := by
    rw [D_E₆_eq, ← e4R_eq hy, ← e6R_eq hy]
    simp [Complex.mul_re, Complex.sub_re, pow_two]
  rw [hD] at hd
  exact hd

private lemma e4R_pos_of_gt {y : ℝ} (hy : Real.sqrt 3 / 2 < y) : 0 < e4R y := by
  set y₀ : ℝ := Real.sqrt 3 / 2
  have hy₀_pos : 0 < y₀ := by positivity
  have hderiv_at_zero : ∀ (s : ℝ) (hs : y₀ ≤ s), e4R s = 0 →
      0 < -2 * Real.pi * ((1 / 3 : ℝ) * ((E2 (rayH s (lt_of_lt_of_le hy₀_pos hs))).re * e4R s - e6R s)) := by
    intro s hs he0
    rw [he0, mul_zero, zero_sub]
    have h6 := e6R_pos_of_ge hs
    nlinarith [Real.pi_pos]
  -- At y₀, e4R y₀ = 0 and deriv e4R y₀ > 0, so e4R > 0 on (y₀, y₀ + ε)
  have hd0 := hasDerivAt_e4R hy₀_pos
  have hdp0 : 0 < -2 * Real.pi * ((1 / 3 : ℝ) * ((E2 (rayH y₀ hy₀_pos)).re * e4R y₀ - e6R y₀)) :=
    hderiv_at_zero y₀ le_rfl e4R_sqrt_three_div_two
  -- First show ∃ δ > 0, ∀ s ∈ (y₀, y₀ + δ), 0 < e4R s
  have hpos_right : ∃ δ > 0, ∀ s : ℝ, y₀ < s → s < y₀ + δ → 0 < e4R s := by
    have ht := hd0.tendsto_slope_zero_right
    have hev := ht.eventually (Ioi_mem_nhds hdp0)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hprop⟩ := hev
    refine ⟨δ, hδ, fun s hs1 hs2 => ?_⟩
    have hsub : dist (s - y₀) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
    have hslope := hprop hsub (show s - y₀ ∈ Set.Ioi 0 by simp; linarith)
    simp only [smul_eq_mul, add_sub_cancel] at hslope
    rw [show e4R y₀ = 0 from e4R_sqrt_three_div_two, sub_zero] at hslope
    have hinv : 0 < (s - y₀)⁻¹ := inv_pos.mpr (by linarith)
    nlinarith
  obtain ⟨δ, hδ_pos, hδ_pos_e4⟩ := hpos_right
  by_contra hle
  push Not at hle
  let S : Set ℝ := {s : ℝ | y₀ < s ∧ e4R s ≤ 0}
  have hS_ne : S.Nonempty := ⟨y, hy, hle⟩
  have hS_bdd : BddBelow S := ⟨y₀, fun s hs => hs.1.le⟩
  set y₁ : ℝ := sInf S
  have hy₁_ge : y₀ + min δ (y - y₀) ≤ y₁ := by
    apply le_csInf hS_ne
    intro s hs
    by_contra hlt
    push Not at hlt
    have hs_lt : s < y₀ + δ := by linarith [min_le_left δ (y - y₀)]
    linarith [hδ_pos_e4 s hs.1 hs_lt, hs.2]
  have hy₁_gt : y₀ < y₁ := by linarith [lt_min hδ_pos (show 0 < y - y₀ by linarith)]
  have hy₁_pos : 0 < y₁ := lt_trans hy₀_pos hy₁_gt
  have hcont_y₁ : ContinuousAt e4R y₁ := (hasDerivAt_e4R hy₁_pos).continuousAt
  have he4_y₁_le : e4R y₁ ≤ 0 := by
    by_contra hgt
    push Not at hgt
    have hev := hcont_y₁.eventually (Ioi_mem_nhds hgt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨eps, heps, hprop⟩ := hev
    obtain ⟨s, hsS, hs_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp (by linarith : y₁ < y₁ + eps)
    have hs_ge : y₁ ≤ s := csInf_le hS_bdd hsS
    have hdist : dist s y₁ < eps := by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    linarith [hprop hdist, hsS.2]
  have he4_lt_y₁ : ∀ s : ℝ, y₀ < s → s < y₁ → 0 < e4R s := by
    intro s hs1 hs2
    by_contra hbad
    push Not at hbad
    have : y₁ ≤ s := csInf_le hS_bdd ⟨hs1, hbad⟩
    linarith
  have he4_y₁_ge : 0 ≤ e4R y₁ := by
    by_contra hlt
    push Not at hlt
    have hev := hcont_y₁.eventually (Iio_mem_nhds hlt)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨eps, heps, hprop⟩ := hev
    set s := max ((y₀ + y₁) / 2) (y₁ - eps / 2)
    have hs1 : y₀ < s := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hs2 : s < y₁ := max_lt (by linarith) (by linarith)
    have hdist : dist s y₁ < eps := by
      rw [Real.dist_eq, abs_of_neg (by linarith)]
      linarith [le_max_right ((y₀ + y₁) / 2) (y₁ - eps / 2)]
    linarith [he4_lt_y₁ s hs1 hs2, hprop hdist]
  have he4_y₁ : e4R y₁ = 0 := le_antisymm he4_y₁_le he4_y₁_ge
  have hd1 := hasDerivAt_e4R hy₁_pos
  have hdp1 := hderiv_at_zero y₁ hy₁_gt.le he4_y₁
  have ht := hd1.tendsto_slope_zero_left
  have hev := ht.eventually (Ioi_mem_nhds hdp1)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨eps, heps, hprop⟩ := hev
  set h := -min ((y₁ - y₀) / 2) (eps / 2)
  have hh_neg : h < 0 := by
    simp only [h, neg_lt_zero]
    exact lt_min (by linarith) (by linarith)
  have hh_ball : dist h 0 < eps := by
    rw [Real.dist_eq, sub_zero, abs_of_neg hh_neg]
    simp only [h, neg_neg]
    linarith [min_le_right ((y₁ - y₀) / 2) (eps / 2)]
  have hslope := hprop hh_ball (show h ∈ Set.Iio 0 from hh_neg)
  simp only [smul_eq_mul, he4_y₁, sub_zero] at hslope
  have hs1 : y₀ < y₁ + h := by
    simp only [h]
    linarith [min_le_left ((y₁ - y₀) / 2) (eps / 2)]
  have hs2 : y₁ + h < y₁ := by linarith
  have hpos := he4_lt_y₁ (y₁ + h) hs1 hs2
  have hinv_neg : h⁻¹ < 0 := inv_lt_zero.mpr hh_neg
  nlinarith

private def tFun (y : ℝ) : ℝ := e4R y ^ 3 / e6R y ^ 2

private lemma tFun_bounds {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    0 < tFun y ∧ tFun y < 1 ∧ 1 - tFun y = 1728 * GReal y ^ 6 / e6R y ^ 2 := by
  have hy_pos : 0 < y := lt_trans (by positivity) hy
  have h4 := e4R_pos_of_gt hy
  have h6 := e6R_pos_of_ge hy.le
  have hdiff := e6R_sq_sub_e4R_cube hy_pos
  have hG := GReal_pos hy_pos
  refine ⟨div_pos (pow_pos h4 3) (pow_pos h6 2), ?_, ?_⟩
  · rw [tFun, div_lt_one (pow_pos h6 2)]
    nlinarith [pow_pos hG 6]
  · rw [tFun, one_sub_div (pow_ne_zero 2 h6.ne'), hdiff]

private lemma hasDerivAt_tFun {y : ℝ} (hy : Real.sqrt 3 / 2 < y) :
    HasDerivAt tFun (2 * Real.pi * (1728 * GReal y ^ 6) * e4R y ^ 2 / e6R y ^ 3) y := by
  have hy_pos : 0 < y := lt_trans (by positivity) hy
  have h6 := e6R_pos_of_ge hy.le
  have hd4 := (hasDerivAt_e4R hy_pos).fun_pow 3
  have hd6 := (hasDerivAt_e6R hy_pos).fun_pow 2
  have hq := hd4.fun_div hd6 (pow_ne_zero 2 h6.ne')
  refine hq.congr_deriv ?_
  have hdiff := e6R_sq_sub_e4R_cube hy_pos
  rw [← hdiff]
  norm_num
  field_simp [h6.ne']
  ring

private lemma tendsto_ofComplex_rayC_atImInfty :
    Tendsto (fun y : ℝ => UpperHalfPlane.ofComplex (rayC y)) atTop atImInfty := by
  rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
  have hev : (fun y : ℝ => (UpperHalfPlane.ofComplex (rayC y)).im) =ᶠ[atTop] id := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with y hy
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa [rayC_im] using hy)]
    exact rayC_im y
  exact tendsto_id.congr' hev.symm

private lemma tendsto_tFun_atTop : Tendsto tFun atTop (𝓝 1) := by
  have he4 : Tendsto e4R atTop (𝓝 1) :=
    (Complex.reCLM.continuous.tendsto (1 : ℂ)).comp
      ((tendsto_E_atImInfty (k := 4) (by norm_num) ⟨2, rfl⟩).comp tendsto_ofComplex_rayC_atImInfty)
  have he6 : Tendsto e6R atTop (𝓝 1) :=
    (Complex.reCLM.continuous.tendsto (1 : ℂ)).comp
      ((tendsto_E_atImInfty (k := 6) (by norm_num) ⟨3, rfl⟩).comp tendsto_ofComplex_rayC_atImInfty)
  have hdiv : Tendsto (fun y : ℝ => e4R y ^ 3 / e6R y ^ 2) atTop (𝓝 ((1 : ℝ) ^ 3 / (1 : ℝ) ^ 2)) :=
    (he4.pow 3).div (he6.pow 2) (by norm_num)
  rw [show ((1 : ℝ) ^ 3 / (1 : ℝ) ^ 2) = 1 by norm_num] at hdiv
  exact hdiv

private lemma tendsto_tFun_right : Tendsto tFun (𝓝[>] (Real.sqrt 3 / 2)) (𝓝 0) := by
  have hy₀ : 0 < Real.sqrt 3 / 2 := by positivity
  have hc4 : ContinuousAt e4R (Real.sqrt 3 / 2) := (hasDerivAt_e4R hy₀).continuousAt
  have hc6 : ContinuousAt e6R (Real.sqrt 3 / 2) := (hasDerivAt_e6R hy₀).continuousAt
  have h6ne : e6R (Real.sqrt 3 / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (e6R_pos_of_ge le_rfl).ne'
  have hc : ContinuousAt tFun (Real.sqrt 3 / 2) := (hc4.pow 3).div (hc6.pow 2) h6ne
  have h0 : tFun (Real.sqrt 3 / 2) = 0 := by simp [tFun, e4R_sqrt_three_div_two]
  rw [← h0]
  exact hc.tendsto.mono_left nhdsWithin_le_nhds

private lemma norm_HFun_rhoC_eq :
    ‖HFun rhoC‖ = (Real.Gamma (1 / 3) * Real.Gamma (1 / 6) / Real.Gamma (1 / 2)) / (4 * Real.pi * Real.sqrt 3) := by
  set y₀ : ℝ := Real.sqrt 3 / 2
  -- Define K(y) = -I * exp(π I / 6) * HFun (rayC y); then d/dy K(y) = GReal y (real & positive!).
  let α : ℂ := -I * Complex.exp ((Real.pi : ℂ) * I / 6)
  have hα_norm : ‖α‖ = 1 := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul,
        show (Real.pi : ℂ) * I / 6 = ((Real.pi / 6 : ℝ) : ℂ) * I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
  have hK_deriv : ∀ y : ℝ, 0 < y →
      HasDerivAt (fun s : ℝ => α * HFun (rayC s)) (GReal y : ℂ) y := by
    intro y hy
    have hz : rayC y ∈ upperHalfPlaneSet := by simpa [rayC_im] using hy
    have hray_d : HasDerivAt rayC I y := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ => -(1 / 2 : ℂ) + I * (s : ℂ)) (0 + I * 1) y :=
        (hasDerivAt_const y (-(1 / 2 : ℂ))).fun_add (h1.const_mul I)
      exact h2.congr_deriv (by ring)
    have hH_d : HasDerivAt (fun s : ℝ => HFun (rayC s)) (ModularForm.eta (rayC y) ^ 4 * I) y :=
      (((hasDerivAt_HFun hz).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hray_d).congr_deriv
        (by simp [mul_comm])
    have hmul := hH_d.const_mul α
    refine hmul.congr_deriv ?_
    rw [eta_pow_four_rayC hy]
    dsimp only [α]
    have hexp : Complex.exp ((Real.pi : ℂ) * I / 6) * Complex.exp (-(Real.pi : ℂ) * I / 6) = 1 := by
      rw [← Complex.exp_add]
      have : (Real.pi : ℂ) * I / 6 + -(Real.pi : ℂ) * I / 6 = 0 := by ring
      rw [this, Complex.exp_zero]
    have hI2 : (-I) * I = 1 := by rw [neg_mul, ← pow_two, I_sq, neg_neg]
    calc -I * Complex.exp ((Real.pi : ℂ) * I / 6) *
            (Complex.exp (-(Real.pi : ℂ) * I / 6) * (GReal y : ℂ) * I)
        = ((-I) * I) * (Complex.exp ((Real.pi : ℂ) * I / 6) *
            Complex.exp (-(Real.pi : ℂ) * I / 6)) * (GReal y : ℂ) := by ring
      _ = (GReal y : ℂ) := by rw [hI2, hexp]; ring
  -- Compact-interval identity for y₀ < a < b:
  --   4 * π * √3 * (α * HFun (rayC b) - α * HFun (rayC a)) = ↑(∫ u in (tFun a)..(tFun b), u^(-2/3) * (1-u)^(-5/6))
  let betaIntegrand : ℝ → ℝ := fun u => u ^ (-(2 : ℝ) / 3) * (1 - u) ^ (-(5 : ℝ) / 6)
  have hbeta_int : IntervalIntegrable betaIntegrand volume 0 1 := by
    have h := intervalIntegrable_real_beta (u := (1 / 3 : ℝ)) (v := (1 / 6 : ℝ)) (by norm_num) (by norm_num)
    refine h.congr_ae ?_
    filter_upwards with x
    dsimp only [betaIntegrand]; norm_num
  have hsub_eq : ∀ a b : ℝ, y₀ < a → a ≤ b →
      (4 * Real.pi * Real.sqrt 3 : ℝ) * ((α * HFun (rayC b)).re - (α * HFun (rayC a)).re) =
        ∫ u : ℝ in tFun a..tFun b, betaIntegrand u ∧
      (α * HFun (rayC b)).im = (α * HFun (rayC a)).im := by
    intro a b ha hab
    have hK_re : ∀ y ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ => (α * HFun (rayC s)).re) (GReal y) y := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le (lt_trans (by positivity) ha) hy.1
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hK_deriv y hy_pos)).congr_deriv (by simp)
    have hK_im : ∀ y ∈ Set.uIcc a b,
        HasDerivAt (fun s : ℝ => (α * HFun (rayC s)).im) 0 y := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le (lt_trans (by positivity) ha) hy.1
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hK_deriv y hy_pos)).congr_deriv (by simp)
    have hG_cont : ContinuousOn GReal (Set.uIcc a b) := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le (lt_trans (by positivity) ha) hy.1
      have h1 : ContinuousAt (fun s : ℝ => ‖ModularForm.eta (rayC s) ^ 4‖) y := by
        have hdiff_eta : DifferentiableAt ℂ (fun w : ℂ => ModularForm.eta w ^ 4) (rayC y) :=
          (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet (by simpa [rayC_im] using hy_pos)).pow 4
        have hray_c : ContinuousAt rayC y := by unfold rayC; fun_prop
        exact (hdiff_eta.continuousAt.comp hray_c).norm
      have heq : (fun s : ℝ => ‖ModularForm.eta (rayC s) ^ 4‖) =ᶠ[𝓝 y] GReal := by
        filter_upwards [Ioi_mem_nhds hy_pos] with s hs
        exact norm_eta_pow_four_rayC hs
      exact (h1.congr heq).continuousWithinAt
    have hFTC_re : ∫ y : ℝ in a..b, GReal y = (α * HFun (rayC b)).re - (α * HFun (rayC a)).re :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hK_re hG_cont.intervalIntegrable
    have hFTC_im : (α * HFun (rayC b)).im - (α * HFun (rayC a)).im = 0 := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hK_im intervalIntegrable_const
      simpa using this.symm
    -- Substitution u = tFun y on [a, b]
    have ht_deriv : ∀ y ∈ Set.uIcc a b,
        HasDerivAt tFun (2 * Real.pi * (1728 * GReal y ^ 6) * e4R y ^ 2 / e6R y ^ 3) y := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      exact hasDerivAt_tFun (lt_of_lt_of_le ha hy.1)
    have ht'_cont : ContinuousOn (fun y : ℝ => 2 * Real.pi * (1728 * GReal y ^ 6) * e4R y ^ 2 / e6R y ^ 3)
        (Set.uIcc a b) := by
      have he4_c : ContinuousOn e4R (Set.uIcc a b) := fun y hy => by
        rw [Set.uIcc_of_le hab] at hy
        exact (hasDerivAt_e4R (lt_of_lt_of_le (lt_trans (by positivity) ha) hy.1)).continuousAt.continuousWithinAt
      have he6_c : ContinuousOn e6R (Set.uIcc a b) := fun y hy => by
        rw [Set.uIcc_of_le hab] at hy
        exact (hasDerivAt_e6R (lt_of_lt_of_le (lt_trans (by positivity) ha) hy.1)).continuousAt.continuousWithinAt
      refine (((continuousOn_const.mul (continuousOn_const.mul (hG_cont.pow 6))).mul (he4_c.pow 2)).div
        (he6_c.pow 3) ?_)
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      exact pow_ne_zero 3 (e6R_pos_of_ge (lt_of_lt_of_le ha hy.1).le).ne'
    have hbeta_cont : ContinuousOn betaIntegrand (tFun '' Set.uIcc a b) := by
      rintro u ⟨y, hy, rfl⟩
      rw [Set.uIcc_of_le hab] at hy
      obtain ⟨ht0, ht1, _⟩ := tFun_bounds (lt_of_lt_of_le ha hy.1)
      have hc1 : ContinuousAt (fun x : ℝ => x ^ (-(2 : ℝ) / 3)) (tFun y) :=
        Real.continuousAt_rpow_const _ _ (Or.inl ht0.ne')
      have hc2 : ContinuousAt (fun x : ℝ => (1 - x) ^ (-(5 : ℝ) / 6)) (tFun y) :=
        (Real.continuousAt_rpow_const _ _ (Or.inl (sub_pos.mpr ht1).ne')).comp
          (continuous_const.sub continuous_id).continuousAt
      exact (hc1.mul hc2).continuousWithinAt
    have hsubst := intervalIntegral.integral_comp_mul_deriv' ht_deriv ht'_cont hbeta_cont
    have hpoint : ∀ y ∈ Set.uIcc a b,
        betaIntegrand (tFun y) * (2 * Real.pi * (1728 * GReal y ^ 6) * e4R y ^ 2 / e6R y ^ 3) =
          (4 * Real.pi * Real.sqrt 3) * GReal y := by
      intro y hy
      rw [Set.uIcc_of_le hab] at hy
      have hy_gt : y₀ < y := lt_of_lt_of_le ha hy.1
      have hy_pos : 0 < y := lt_trans (by positivity) hy_gt
      have h4 := e4R_pos_of_gt hy_gt
      have h6 := e6R_pos_of_ge hy_gt.le
      have hG := GReal_pos hy_pos
      obtain ⟨_, _, h1mt⟩ := tFun_bounds hy_gt
      dsimp only [betaIntegrand]
      rw [h1mt, tFun]
      -- (e4^3 / e6^2)^(-2/3) = e6^(4/3) / e4^2
      have hterm1 : (e4R y ^ 3 / e6R y ^ 2) ^ (-(2 : ℝ) / 3) =
          e6R y ^ ((4 : ℝ) / 3) / e4R y ^ 2 := by
        rw [Real.div_rpow (pow_nonneg h4.le 3) (pow_nonneg h6.le 2),
            ← Real.rpow_natCast (e4R y) 3, ← Real.rpow_natCast (e6R y) 2,
            ← Real.rpow_mul h4.le, ← Real.rpow_mul h6.le, Nat.cast_ofNat, Nat.cast_ofNat,
            show (3 : ℝ) * (-(2 : ℝ) / 3) = -2 by norm_num,
            show (2 : ℝ) * (-(2 : ℝ) / 3) = -((4 : ℝ) / 3) by norm_num,
            Real.rpow_neg h4.le, Real.rpow_neg h6.le, Real.rpow_two, div_eq_mul_inv, inv_inv]
        rw [mul_comm, ← div_eq_mul_inv]
      -- (1728 * G^6 / e6^2)^(-5/6) = e6^(5/3) / (1728^(5/6) * G^5)
      have hterm2 : (1728 * GReal y ^ 6 / e6R y ^ 2) ^ (-(5 : ℝ) / 6) =
          e6R y ^ ((5 : ℝ) / 3) / ((1728 : ℝ) ^ ((5 : ℝ) / 6) * GReal y ^ 5) := by
        rw [Real.div_rpow (by positivity) (pow_nonneg h6.le 2),
            Real.mul_rpow (by norm_num) (pow_nonneg hG.le 6),
            ← Real.rpow_natCast (GReal y) 6, ← Real.rpow_natCast (e6R y) 2,
            ← Real.rpow_mul hG.le, ← Real.rpow_mul h6.le, Nat.cast_ofNat, Nat.cast_ofNat,
            show -(5 : ℝ) / 6 = -((5 : ℝ) / 6) by ring,
            show (6 : ℝ) * -((5 : ℝ) / 6) = -5 by norm_num,
            show (2 : ℝ) * -((5 : ℝ) / 6) = -((5 : ℝ) / 3) by norm_num,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1728), Real.rpow_neg hG.le, Real.rpow_neg h6.le]
        have hG5 : GReal y ^ (5 : ℝ) = GReal y ^ (5 : ℕ) := Real.rpow_natCast (GReal y) 5
        rw [hG5]
        field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1728) _).ne', hG.ne',
          (Real.rpow_pos_of_pos h6 _).ne']
      have he6_3 : e6R y ^ ((4 : ℝ) / 3) * e6R y ^ ((5 : ℝ) / 3) = e6R y ^ 3 := by
        rw [← Real.rpow_add h6]
        norm_num
      have h1728_16 : (1728 : ℝ) / (1728 : ℝ) ^ ((5 : ℝ) / 6) = 2 * Real.sqrt 3 := by
        have h1728_eq : (1728 : ℝ) = (2 * Real.sqrt 3) ^ 6 := by
          have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          symm
          calc (2 * Real.sqrt 3) ^ 6 = 64 * (Real.sqrt 3 ^ 2) ^ 3 := by ring
            _ = 64 * 3 ^ 3 := by rw [hsq3]
            _ = 1728 := by norm_num
        have hpow56 : (1728 : ℝ) ^ ((5 : ℝ) / 6) = (2 * Real.sqrt 3) ^ 5 := by
          rw [h1728_eq, ← Real.rpow_natCast (2 * Real.sqrt 3) 6, ← Real.rpow_mul (by positivity)]
          norm_num
        rw [hpow56, h1728_eq]
        have hne : (2 * Real.sqrt 3) ≠ 0 := by positivity
        field_simp [hne]
      rw [hterm1, hterm2]
      have h1728_pos : (1728 : ℝ) ^ ((5 : ℝ) / 6) ≠ 0 :=
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 1728) _).ne'
      calc (e6R y ^ ((4 : ℝ) / 3) / e4R y ^ 2) *
              (e6R y ^ ((5 : ℝ) / 3) / ((1728 : ℝ) ^ ((5 : ℝ) / 6) * GReal y ^ 5)) *
              (2 * Real.pi * (1728 * GReal y ^ 6) * e4R y ^ 2 / e6R y ^ 3)
          = (e6R y ^ ((4 : ℝ) / 3) * e6R y ^ ((5 : ℝ) / 3) / e6R y ^ 3) *
              (e4R y ^ 2 / e4R y ^ 2) *
              (2 * Real.pi * ((1728 : ℝ) / (1728 : ℝ) ^ ((5 : ℝ) / 6)) * (GReal y ^ 6 / GReal y ^ 5)) := by
              field_simp [h4.ne', h6.ne', hG.ne', h1728_pos]
        _ = 1 * 1 * (2 * Real.pi * (2 * Real.sqrt 3) * GReal y) := by
              rw [he6_3, div_self (pow_ne_zero 3 h6.ne'), div_self (pow_ne_zero 2 h4.ne'), h1728_16,
                  show GReal y ^ 6 / GReal y ^ 5 = GReal y by field_simp [hG.ne']]
        _ = (4 * Real.pi * Real.sqrt 3) * GReal y := by ring
    have hint_eq : ∫ y : ℝ in a..b, (4 * Real.pi * Real.sqrt 3) * GReal y =
        ∫ u : ℝ in tFun a..tFun b, betaIntegrand u := by
      rw [← hsubst]
      apply intervalIntegral.integral_congr
      intro y hy
      exact (hpoint y hy).symm
    rw [intervalIntegral.integral_const_mul, hFTC_re] at hint_eq
    exact ⟨hint_eq, sub_eq_zero.mp hFTC_im⟩
  -- Pass b → +∞ first for fixed a > y₀
  have hH_zero : Tendsto (fun b : ℝ => HFun (rayC b)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun b : ℝ => (21 / 20 : ℝ) * (3 / Real.pi) * Real.exp (-Real.pi * b / 3))
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop y₀] with b hb
      have h := (norm_HFun_bounds (z := rayC b) (by simpa [rayC_im, y₀] using hb)).2
      simpa [rayC_im] using h
    · have hexp0 : Tendsto (fun b : ℝ => Real.exp (-Real.pi * b / 3)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hlin : (fun b : ℝ => -Real.pi * b / 3) = fun b : ℝ => (-(Real.pi / 3)) * b := by
          ext b; ring
        rw [hlin]
        exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith [Real.pi_pos]) tendsto_id
      simpa using hexp0.const_mul ((21 / 20 : ℝ) * (3 / Real.pi))
  have hK_zero : Tendsto (fun b : ℝ => α * HFun (rayC b)) atTop (𝓝 0) := by
    simpa using hH_zero.const_mul α
  -- Continuity of u ↦ ∫ x in 0..u, betaIntegrand x on [0, 1]
  have hprim_cont : ContinuousOn (fun u : ℝ => ∫ x : ℝ in (0 : ℝ)..u, betaIntegrand x) (Set.Icc 0 1) := by
    intro u hu
    have h1 := intervalIntegral.continuousOn_primitive_interval' hbeta_int
      (by simp : (0 : ℝ) ∈ Set.uIcc 0 1)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h1
    exact h1 u hu
  have h_for_a : ∀ a : ℝ, y₀ < a →
      (4 * Real.pi * Real.sqrt 3 : ℝ) * (-(α * HFun (rayC a)).re) =
        ∫ u : ℝ in tFun a..1, betaIntegrand u ∧
      (α * HFun (rayC a)).im = 0 := by
    intro a ha
    have ht_lhs : Tendsto (fun b : ℝ => (4 * Real.pi * Real.sqrt 3 : ℝ) *
        ((α * HFun (rayC b)).re - (α * HFun (rayC a)).re)) atTop
        (𝓝 ((4 * Real.pi * Real.sqrt 3 : ℝ) * (-(α * HFun (rayC a)).re))) := by
      have hre0 := (Complex.reCLM.continuous.tendsto 0).comp hK_zero
      simp only [Complex.reCLM_apply, Complex.zero_re] at hre0
      have h := (hre0.sub_const (α * HFun (rayC a)).re).const_mul (4 * Real.pi * Real.sqrt 3)
      rw [zero_sub] at h
      exact h
    have ht_rhs : Tendsto (fun b : ℝ => ∫ u : ℝ in tFun a..tFun b, betaIntegrand u) atTop
        (𝓝 (∫ u : ℝ in tFun a..1, betaIntegrand u)) := by
      have hsplit : ∀ᶠ b : ℝ in atTop,
          (∫ u : ℝ in tFun a..tFun b, betaIntegrand u) =
            (∫ u : ℝ in (0 : ℝ)..tFun b, betaIntegrand u) - (∫ u : ℝ in (0 : ℝ)..tFun a, betaIntegrand u) := by
        filter_upwards [Filter.eventually_gt_atTop a] with b hb
        have ha1 := tFun_bounds ha
        have hb1 := tFun_bounds (lt_trans ha hb)
        have hi1 : IntervalIntegrable betaIntegrand volume 0 (tFun a) :=
          hbeta_int.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha1.1.le, ha1.2.1.le⟩))
        have hi2 : IntervalIntegrable betaIntegrand volume (tFun a) (tFun b) :=
          hbeta_int.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha1.1.le, ha1.2.1.le⟩)
            (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨hb1.1.le, hb1.2.1.le⟩))
        have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
        linarith
      have hlim1 : Tendsto (fun b : ℝ => ∫ u : ℝ in (0 : ℝ)..tFun b, betaIntegrand u) atTop
          (𝓝 (∫ u : ℝ in (0 : ℝ)..1, betaIntegrand u)) := by
        have hmem : ∀ᶠ b : ℝ in atTop, tFun b ∈ Set.Icc (0 : ℝ) 1 := by
          filter_upwards [Filter.eventually_gt_atTop y₀] with b hb
          have hb1 := tFun_bounds hb
          exact ⟨hb1.1.le, hb1.2.1.le⟩
        have hto : Tendsto tFun atTop (𝓝[Set.Icc (0 : ℝ) 1] 1) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_tFun_atTop hmem
        exact (hprim_cont 1 (by simp)).tendsto.comp hto
      have hlim_eq : (∫ u : ℝ in (0 : ℝ)..1, betaIntegrand u) - (∫ u : ℝ in (0 : ℝ)..tFun a, betaIntegrand u) =
          ∫ u : ℝ in tFun a..1, betaIntegrand u := by
        have ha1 := tFun_bounds ha
        have hi1 : IntervalIntegrable betaIntegrand volume 0 (tFun a) :=
          hbeta_int.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha1.1.le, ha1.2.1.le⟩))
        have hi2 : IntervalIntegrable betaIntegrand volume (tFun a) 1 :=
          hbeta_int.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha1.1.le, ha1.2.1.le⟩) (by simp))
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      rw [← hlim_eq]
      exact (hlim1.sub_const _).congr' (hsplit.mono fun _ h => h.symm)
    have hev_eq : ∀ᶠ b : ℝ in atTop,
        (4 * Real.pi * Real.sqrt 3 : ℝ) * ((α * HFun (rayC b)).re - (α * HFun (rayC a)).re) =
          ∫ u : ℝ in tFun a..tFun b, betaIntegrand u := by
      filter_upwards [Filter.eventually_ge_atTop a] with b hb
      exact (hsub_eq a b ha hb).1
    have hev_im : ∀ᶠ b : ℝ in atTop, (α * HFun (rayC b)).im = (α * HFun (rayC a)).im := by
      filter_upwards [Filter.eventually_ge_atTop a] with b hb
      exact (hsub_eq a b ha hb).2
    have him0 : (α * HFun (rayC a)).im = 0 := by
      have him_lim := (Complex.imCLM.continuous.tendsto 0).comp hK_zero
      simp only [Complex.imCLM_apply, Complex.zero_im] at him_lim
      exact tendsto_nhds_unique (tendsto_const_nhds.congr' (hev_im.mono fun _ h => h.symm)) him_lim
    exact ⟨tendsto_nhds_unique (ht_lhs.congr' hev_eq) ht_rhs, him0⟩
  -- Now pass a → y₀⁺!
  have hray_y₀ : rayC y₀ = rhoC := by simp [rayC, rhoC, y₀]
  have hK_cont_y₀ : ContinuousAt (fun a : ℝ => α * HFun (rayC a)) y₀ :=
    (hK_deriv y₀ (by positivity)).continuousAt
  have h_lhs_lim : Tendsto (fun a : ℝ => (4 * Real.pi * Real.sqrt 3 : ℝ) * (-(α * HFun (rayC a)).re))
      (𝓝[>] y₀) (𝓝 ((4 * Real.pi * Real.sqrt 3 : ℝ) * (-(α * HFun rhoC).re))) := by
    have hre := (Complex.reCLM.continuous.tendsto _).comp
      (hK_cont_y₀.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi y₀)))
    rw [hray_y₀] at hre
    exact (hre.neg).const_mul _
  have h_rhs_lim : Tendsto (fun a : ℝ => ∫ u : ℝ in tFun a..1, betaIntegrand u)
      (𝓝[>] y₀) (𝓝 (∫ u : ℝ in (0 : ℝ)..1, betaIntegrand u)) := by
    have hsplit : ∀ᶠ a : ℝ in 𝓝[>] y₀,
        (∫ u : ℝ in tFun a..1, betaIntegrand u) =
          (∫ u : ℝ in (0 : ℝ)..1, betaIntegrand u) - (∫ u : ℝ in (0 : ℝ)..tFun a, betaIntegrand u) := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      have ha1 := tFun_bounds ha
      have hi1 : IntervalIntegrable betaIntegrand volume 0 (tFun a) :=
        hbeta_int.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha1.1.le, ha1.2.1.le⟩))
      have hi2 : IntervalIntegrable betaIntegrand volume (tFun a) 1 :=
        hbeta_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha1.1.le, ha1.2.1.le⟩) (by simp))
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hmem : ∀ᶠ a : ℝ in 𝓝[>] y₀, tFun a ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      have ha1 := tFun_bounds ha
      exact ⟨ha1.1.le, ha1.2.1.le⟩
    have hto : Tendsto tFun (𝓝[>] y₀) (𝓝[Set.Icc (0 : ℝ) 1] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_tFun_right hmem
    have hlim0 : Tendsto (fun a : ℝ => ∫ u : ℝ in (0 : ℝ)..tFun a, betaIntegrand u) (𝓝[>] y₀) (𝓝 0) := by
      have h := (hprim_cont 0 (by simp)).tendsto.comp hto
      rw [intervalIntegral.integral_same] at h
      exact h
    simpa using (tendsto_const_nhds.sub hlim0).congr' (hsplit.mono fun _ h => h.symm)
  have hfinal_re : (4 * Real.pi * Real.sqrt 3 : ℝ) * (-(α * HFun rhoC).re) =
      ∫ u : ℝ in (0 : ℝ)..1, betaIntegrand u := by
    have hev : ∀ᶠ a : ℝ in 𝓝[>] y₀,
        (4 * Real.pi * Real.sqrt 3 : ℝ) * (-(α * HFun (rayC a)).re) =
          ∫ u : ℝ in tFun a..1, betaIntegrand u := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (h_for_a a ha).1
    exact tendsto_nhds_unique (h_lhs_lim.congr' hev) h_rhs_lim
  have hfinal_im : (α * HFun rhoC).im = 0 := by
    have him := (Complex.imCLM.continuous.tendsto _).comp
      (hK_cont_y₀.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi y₀)))
    rw [hray_y₀] at him
    have hev : ∀ᶠ a : ℝ in 𝓝[>] y₀, (α * HFun (rayC a)).im = 0 := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (h_for_a a ha).2
    exact tendsto_nhds_unique him (tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm))
  have hbeta_val : (∫ u : ℝ in (0 : ℝ)..1, betaIntegrand u) =
      Real.Gamma (1 / 3) * Real.Gamma (1 / 6) / Real.Gamma (1 / 2) := by
    have h := real_betaIntegral_eq_gamma (u := (1 / 3 : ℝ)) (v := (1 / 6 : ℝ)) (by norm_num) (by norm_num)
    convert h using 1
    · apply intervalIntegral.integral_congr
      intro x _
      dsimp only [betaIntegrand]; norm_num
    · norm_num
  rw [hbeta_val] at hfinal_re
  have hbeta_pos : 0 < Real.Gamma (1 / 3) * Real.Gamma (1 / 6) / Real.Gamma (1 / 2) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by norm_num)))
      (Real.Gamma_pos_of_pos (by norm_num))
  have hneg_re_pos : 0 < -(α * HFun rhoC).re := by
    have hpos4 : 0 < 4 * Real.pi * Real.sqrt 3 := by positivity
    nlinarith
  have hnorm_eq : ‖HFun rhoC‖ = -(α * HFun rhoC).re := by
    have h1 : ‖HFun rhoC‖ = ‖α * HFun rhoC‖ := by rw [norm_mul, hα_norm, one_mul]
    have hreal : α * HFun rhoC = ((α * HFun rhoC).re : ℂ) := Complex.ext rfl hfinal_im
    calc ‖HFun rhoC‖ = ‖α * HFun rhoC‖ := h1
      _ = ‖((α * HFun rhoC).re : ℂ)‖ := by rw [← hreal]
      _ = |(α * HFun rhoC).re| := by rw [Complex.norm_real, Real.norm_eq_abs]
      _ = -(α * HFun rhoC).re := abs_of_neg (by linarith)
  rw [hnorm_eq, eq_div_iff (by positivity : (4 * Real.pi * Real.sqrt 3 : ℝ) ≠ 0), mul_comm]
  exact hfinal_re

/-! ### Section 5: Weierstrass `℘` on `ℤ + ρ ℤ` and Evaluating `‖η(ρ)^4‖` -/

private def hexPeriodPair : PeriodPair where
  ω₁ := 1
  ω₂ := rhoC
  indep := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have him := congrArg Complex.im hab
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, rhoC_im, Complex.zero_im,
      mul_zero, zero_mul, add_zero, zero_add] at him
    have hb : b = 0 := (mul_eq_zero.mp him).resolve_right (by positivity)
    subst hb
    have hre := congrArg Complex.re hab
    simp at hre
    exact ⟨hre, rfl⟩

private lemma hexPeriodPair_mul_rho_mem {l : ℂ} (hl : l ∈ hexPeriodPair.lattice) :
    rhoC * l ∈ hexPeriodPair.lattice := by
  rw [PeriodPair.mem_lattice] at hl ⊢
  rcases hl with ⟨m, n, rfl⟩
  refine ⟨-n, m - n, ?_⟩
  simp only [hexPeriodPair, Int.cast_neg, Int.cast_sub, mul_one]
  have hrho_sq : rhoC ^ 2 = -rhoC - 1 := by
    have h1 : rhoC = omega - 1 := by rw [← rhoC_add_one]; ring
    rw [h1]; linear_combination omega_sq
  linear_combination -(n : ℂ) * hrho_sq

private lemma hexPeriodPair_star_mem {l : ℂ} (hl : l ∈ hexPeriodPair.lattice) :
    star l ∈ hexPeriodPair.lattice := by
  rw [PeriodPair.mem_lattice] at hl ⊢
  rcases hl with ⟨m, n, rfl⟩
  refine ⟨m - n, -n, ?_⟩
  simp only [hexPeriodPair, mul_one, star_add, star_mul', Complex.star_def, map_intCast]
  have hconj : (starRingEnd ℂ) rhoC = -1 - rhoC := by
    rw [rhoC, map_add, map_neg, map_div₀, map_one, map_ofNat, map_mul, Complex.conj_I,
        Complex.conj_ofReal]
    ring
  rw [hconj]
  push_cast; ring

private lemma hexPeriodPair_g₂_eq_zero : hexPeriodPair.g₂ = 0 := by
  rw [PeriodPair.g₂]
  suffices hG4 : hexPeriodPair.G 4 = 0 by simp [hG4]
  have hrho3 : rhoC ^ 3 = 1 := by
    have h1 : rhoC = omega - 1 := by rw [← rhoC_add_one]; ring
    rw [h1]
    have h2 : omega ^ 2 = omega - 1 := omega_sq
    linear_combination (omega - 2) * h2
  have hrho_ne : rhoC ≠ 0 := by
    intro h0; have := rhoC_im_pos; rw [h0, Complex.zero_im] at this; linarith
  -- Multiplication by rhoC is a bijection on hexPeriodPair.lattice
  let e : hexPeriodPair.lattice ≃ hexPeriodPair.lattice :=
    { toFun := fun l => ⟨rhoC * l.1, hexPeriodPair_mul_rho_mem l.2⟩
      invFun := fun l => ⟨rhoC ^ 2 * l.1, by
        simpa [pow_two, mul_assoc] using hexPeriodPair_mul_rho_mem (hexPeriodPair_mul_rho_mem l.2)⟩
      left_inv := fun l => Subtype.ext (by
        change rhoC ^ 2 * (rhoC * l.1) = l.1
        calc rhoC ^ 2 * (rhoC * l.1) = rhoC ^ 3 * l.1 := by ring
          _ = l.1 := by rw [hrho3, one_mul])
      right_inv := fun l => Subtype.ext (by
        change rhoC * (rhoC ^ 2 * l.1) = l.1
        calc rhoC * (rhoC ^ 2 * l.1) = rhoC ^ 3 * l.1 := by ring
          _ = l.1 := by rw [hrho3, one_mul]) }
  have hscale : hexPeriodPair.G 4 = (rhoC ^ 4)⁻¹ * hexPeriodPair.G 4 := by
    nth_rw 1 [PeriodPair.G, ← e.tsum_eq]
    rw [PeriodPair.G, ← tsum_mul_left]
    congr 1; ext l
    simp only [e, Equiv.coe_fn_mk, mul_pow, mul_inv]
  have hrho4_ne : rhoC ^ 4 ≠ 1 := by
    rw [show rhoC ^ 4 = rhoC ^ 3 * rhoC by ring, hrho3, one_mul]
    intro h1
    have him := congrArg Complex.im h1
    rw [rhoC_im, Complex.one_im] at him
    have : 0 < Real.sqrt 3 / 2 := by positivity
    linarith
  have hmul : (rhoC ^ 4 - 1) * hexPeriodPair.G 4 = 0 := by
    have h1 : rhoC ^ 4 * hexPeriodPair.G 4 = hexPeriodPair.G 4 := by
      calc rhoC ^ 4 * hexPeriodPair.G 4
          = rhoC ^ 4 * ((rhoC ^ 4)⁻¹ * hexPeriodPair.G 4) := by nth_rw 1 [hscale]
        _ = hexPeriodPair.G 4 := mul_inv_cancel_left₀ (pow_ne_zero 4 hrho_ne) _
    linear_combination h1
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hrho4_ne)

private lemma riemannZeta_six_eq : riemannZeta 6 = (Real.pi : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  have hB6 : bernoulli 6 = 1 / 42 := by decide +kernel
  have hfact : (Nat.factorial 6 : ℂ) = 720 := by norm_num [Nat.factorial]
  rw [show (2 : ℂ) * ((3 : ℕ) : ℂ) = 6 by norm_num] at h
  rw [h, hB6, hfact]
  push_cast
  norm_num [pow_succ]
  ring

private lemma hexPeriodPair_g₃_eq :
    hexPeriodPair.g₃ = (8 * (Real.pi : ℂ) ^ 6 / 27) * E₆ rho := by
  rw [PeriodPair.g₃, PeriodPair.G]
  -- Bijection between Fin 2 → ℤ and hexPeriodPair.lattice mapping ![a, b] to b * 1 + a * rhoC
  let eFinPair : (Fin 2 → ℤ) ≃ ℤ × ℤ :=
    { toFun := fun v => (v 1, v 0)
      invFun := fun p => ![p.2, p.1]
      left_inv := fun v => by ext i; fin_cases i <;> rfl
      right_inv := fun p => by cases p; rfl }
  let eFin : (Fin 2 → ℤ) ≃ hexPeriodPair.lattice :=
    eFinPair.trans hexPeriodPair.latticeEquivProd.symm.toEquiv
  have hsum : (∑' l : hexPeriodPair.lattice, (l.1 ^ 6)⁻¹) =
      ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand 6 v rho := by
    rw [← eFin.tsum_eq]
    congr 1; ext v
    have heval : (eFin v).1 = (v 0 : ℂ) * rhoC + (v 1 : ℂ) := by
      change (hexPeriodPair.latticeEquivProd.symm (v 1, v 0)).1 = _
      rw [PeriodPair.latticeEquiv_symm_apply]
      simp [hexPeriodPair, add_comm]
    rw [heval, EisensteinSeries.eisSummand]
    simp [rho, zpow_neg]
  rw [hsum]
  change 140 * ∑' v : Fin 2 → ℤ, EisensteinSeries.eisSummand ((6 : ℕ) : ℤ) v rho = _
  rw [tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries (k := 6) (by norm_num) rho]
  have hE6 : E₆ rho = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 6 rho := rfl
  rw [hE6]
  norm_cast
  rw [riemannZeta_six_eq]
  push_cast
  ring

private lemma norm_eta_pow_four_rhoC_of_g₃ :
    ‖ModularForm.eta rhoC ^ 4‖ =
      Real.sqrt 3 * ((hexPeriodPair.g₃.re) ^ ((1 : ℝ) / 6)) ^ 2 / (4 * Real.pi ^ 2) ∧
    0 < hexPeriodPair.g₃.re ∧ hexPeriodPair.g₃.im = 0 := by
  have hy₀ : 0 < Real.sqrt 3 / 2 := by positivity
  have hray : rayH (Real.sqrt 3 / 2) hy₀ = rho := by
    apply UpperHalfPlane.ext; simp [rayH, rayC, rho, rhoC]
  have he6_pos : 0 < e6R (Real.sqrt 3 / 2) := e6R_pos_of_ge le_rfl
  have hE6_eq : E₆ rho = (e6R (Real.sqrt 3 / 2) : ℂ) := by
    rw [← hray, ← e6R_eq hy₀]
  have hg₃_eq : hexPeriodPair.g₃ = (((8 * Real.pi ^ 6 / 27) * e6R (Real.sqrt 3 / 2) : ℝ) : ℂ) := by
    rw [hexPeriodPair_g₃_eq, hE6_eq]; push_cast; ring
  have hg₃_re : hexPeriodPair.g₃.re = (8 * Real.pi ^ 6 / 27) * e6R (Real.sqrt 3 / 2) := by
    rw [hg₃_eq, Complex.ofReal_re]
  have hg₃_im : hexPeriodPair.g₃.im = 0 := by
    rw [hg₃_eq, Complex.ofReal_im]
  have hg₃_pos : 0 < hexPeriodPair.g₃.re := by rw [hg₃_re]; positivity
  refine ⟨?_, hg₃_pos, hg₃_im⟩
  have hsq : e6R (Real.sqrt 3 / 2) ^ 2 = 1728 * GReal (Real.sqrt 3 / 2) ^ 6 := by
    have h := e6R_sq_sub_e4R_cube hy₀
    rw [e4R_sqrt_three_div_two] at h
    linarith
  have hG_pos : 0 < GReal (Real.sqrt 3 / 2) := GReal_pos hy₀
  have hnorm_eta : ‖ModularForm.eta rhoC ^ 4‖ = GReal (Real.sqrt 3 / 2) := by
    have hrayC : rayC (Real.sqrt 3 / 2) = rhoC := by simp [rayC, rhoC]
    rw [← hrayC]
    exact norm_eta_pow_four_rayC hy₀
  rw [hnorm_eta]
  -- Compare 6th powers (both sides positive!)
  set R : ℝ := Real.sqrt 3 * (hexPeriodPair.g₃.re ^ ((1 : ℝ) / 6)) ^ 2 / (4 * Real.pi ^ 2)
  have hR_pos : 0 < R := by dsimp [R]; positivity
  have hpow6 : R ^ 6 = GReal (Real.sqrt 3 / 2) ^ 6 := by
    dsimp only [R]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hg16 : (hexPeriodPair.g₃.re ^ ((1 : ℝ) / 6)) ^ 12 = hexPeriodPair.g₃.re ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hg₃_pos.le]
      norm_num
    have hR6 : (Real.sqrt 3 * (hexPeriodPair.g₃.re ^ ((1 : ℝ) / 6)) ^ 2 / (4 * Real.pi ^ 2)) ^ 6 =
        27 * hexPeriodPair.g₃.re ^ 2 / (4096 * Real.pi ^ 12) := by
      calc (Real.sqrt 3 * (hexPeriodPair.g₃.re ^ ((1 : ℝ) / 6)) ^ 2 / (4 * Real.pi ^ 2)) ^ 6
          = (Real.sqrt 3 ^ 2) ^ 3 * (hexPeriodPair.g₃.re ^ ((1 : ℝ) / 6)) ^ 12 / (4096 * Real.pi ^ 12) := by
              ring
        _ = 27 * hexPeriodPair.g₃.re ^ 2 / (4096 * Real.pi ^ 12) := by
              rw [hsq3, hg16]; ring
    rw [hR6, hg₃_re]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc 27 * ((8 * Real.pi ^ 6 / 27) * e6R (Real.sqrt 3 / 2)) ^ 2 / (4096 * Real.pi ^ 12)
        = e6R (Real.sqrt 3 / 2) ^ 2 / 1728 := by field_simp [hpi]; ring
      _ = GReal (Real.sqrt 3 / 2) ^ 6 := by rw [hsq]; ring
  exact (pow_left_inj₀ hG_pos.le hR_pos.le (by norm_num : 6 ≠ 0)).mp hpow6.symm

/-! #### Evaluating `hexPeriodPair.g₃.re` via the Weierstrass Differential Equation on `(0, 1/2]` -/

private lemma ofReal_notMem_hexLattice {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (x : ℂ) ∉ hexPeriodPair.lattice := by
  rw [PeriodPair.mem_lattice]
  rintro ⟨m, n, h⟩
  have him := congrArg Complex.im h
  simp only [hexPeriodPair, Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im,
    Complex.one_re, Complex.one_im, rhoC_im, Complex.ofReal_im, mul_zero, zero_mul, add_zero,
    zero_add] at him
  have hn : n = 0 := by
    have : (n : ℝ) = 0 := (mul_eq_zero.mp him).resolve_right (by positivity)
    exact_mod_cast this
  subst hn
  have hre := congrArg Complex.re h
  simp only [hexPeriodPair, Int.cast_zero, zero_mul, add_zero, mul_one, Complex.intCast_re,
    Complex.ofReal_re] at hre
  have hm0 : (0 : ℤ) < m := by exact_mod_cast (hre ▸ hx0 : (0 : ℝ) < (m : ℝ))
  have hm1 : m < 1 := by exact_mod_cast (hre ▸ hx1 : (m : ℝ) < (1 : ℝ))
  omega

private lemma weierstrassP_real_im_zero {x : ℝ} (_hx0 : 0 < x) (_hx1 : x < 1) :
    (hexPeriodPair.weierstrassP (x : ℂ)).im = 0 ∧
    (hexPeriodPair.derivWeierstrassP (x : ℂ)).im = 0 := by
  let e : hexPeriodPair.lattice ≃ hexPeriodPair.lattice :=
    { toFun := fun l => ⟨star l.1, hexPeriodPair_star_mem l.2⟩
      invFun := fun l => ⟨star l.1, hexPeriodPair_star_mem l.2⟩
      left_inv := fun l => Subtype.ext (star_star l.1)
      right_inv := fun l => Subtype.ext (star_star l.1) }
  have hconjP : star (hexPeriodPair.weierstrassP (x : ℂ)) = hexPeriodPair.weierstrassP (x : ℂ) := by
    rw [PeriodPair.weierstrassP, Complex.star_def, Complex.conj_tsum, ← e.tsum_eq]
    refine tsum_congr fun l => ?_
    simp only [e, Equiv.coe_fn_mk, Complex.star_def, map_sub, map_div₀, map_one, map_pow,
      Complex.conj_ofReal, Complex.conj_conj]
  have hconjP' : star (hexPeriodPair.derivWeierstrassP (x : ℂ)) = hexPeriodPair.derivWeierstrassP (x : ℂ) := by
    rw [PeriodPair.derivWeierstrassP, Complex.star_def, map_neg, Complex.conj_tsum, ← e.tsum_eq]
    refine congrArg Neg.neg (tsum_congr fun l => ?_)
    simp only [e, Equiv.coe_fn_mk, Complex.star_def, map_div₀, map_ofNat, map_pow,
      map_sub, Complex.conj_ofReal, Complex.conj_conj]
  exact ⟨Complex.conj_eq_iff_im.mp hconjP, Complex.conj_eq_iff_im.mp hconjP'⟩

private def wpR (x : ℝ) : ℝ := (hexPeriodPair.weierstrassP (x : ℂ)).re
private def wpR' (x : ℝ) : ℝ := (hexPeriodPair.derivWeierstrassP (x : ℂ)).re

private lemma wpR_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ((wpR x : ℝ) : ℂ) = hexPeriodPair.weierstrassP (x : ℂ) :=
  Complex.ext rfl (weierstrassP_real_im_zero hx0 hx1).1.symm

private lemma wpR'_eq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ((wpR' x : ℝ) : ℂ) = hexPeriodPair.derivWeierstrassP (x : ℂ) :=
  Complex.ext rfl (weierstrassP_real_im_zero hx0 hx1).2.symm

private lemma hasDerivAt_wpR {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt wpR (wpR' x) x := by
  have hnot := ofReal_notMem_hexLattice hx0 hx1
  have hdiff : DifferentiableAt ℂ hexPeriodPair.weierstrassP (x : ℂ) :=
    (hexPeriodPair.analyticOnNhd_weierstrassP (x : ℂ) hnot).differentiableAt
  have hd : HasDerivAt hexPeriodPair.weierstrassP (hexPeriodPair.derivWeierstrassP (x : ℂ)) (x : ℂ) := by
    rw [← PeriodPair.deriv_weierstrassP]
    exact hdiff.hasDerivAt
  have hcomp : HasDerivAt wpR (hexPeriodPair.derivWeierstrassP (x : ℂ)).re x :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hd.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt)).congr_deriv
      (by simp)
  exact hcomp

private lemma wpR'_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    wpR' x ^ 2 = 4 * wpR x ^ 3 - hexPeriodPair.g₃.re := by
  have hnot := ofReal_notMem_hexLattice hx0 hx1
  have hsq := hexPeriodPair.derivWeierstrassP_sq (x : ℂ) hnot
  rw [hexPeriodPair_g₂_eq_zero, zero_mul, sub_zero, ← wpR_eq hx0 hx1, ← wpR'_eq hx0 hx1] at hsq
  have hre := congrArg Complex.re hsq
  simp only [← Complex.ofReal_pow, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul,
    Complex.sub_re, Complex.ofReal_re] at hre
  exact hre

private lemma wpR'_half : wpR' (1 / 2) = 0 := by
  have hodd := hexPeriodPair.derivWeierstrassP_neg ((1 / 2 : ℝ) : ℂ)
  have hper := hexPeriodPair.derivWeierstrassP_add_coe (-(1 / 2 : ℂ)) ⟨1, hexPeriodPair.ω₁_mem_lattice⟩
  have hadd : -(1 / 2 : ℂ) + (1 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hadd] at hper
  have hzero : hexPeriodPair.derivWeierstrassP ((1 / 2 : ℝ) : ℂ) = 0 := by
    have h1 : hexPeriodPair.derivWeierstrassP ((1 / 2 : ℝ) : ℂ) =
        -hexPeriodPair.derivWeierstrassP ((1 / 2 : ℝ) : ℂ) := by
      calc hexPeriodPair.derivWeierstrassP ((1 / 2 : ℝ) : ℂ)
          = hexPeriodPair.derivWeierstrassP (-(1 / 2 : ℂ)) := hper
        _ = -hexPeriodPair.derivWeierstrassP ((1 / 2 : ℝ) : ℂ) := by
            rw [show (-(1 / 2 : ℂ)) = -((1 / 2 : ℝ) : ℂ) by push_cast; ring]
            exact hodd
    linear_combination h1 / 2
  rw [wpR', hzero, Complex.zero_re]

private lemma tendsto_wpR_zero_right : Tendsto wpR (𝓝[>] (0 : ℝ)) atTop := by
  have hcont : ContinuousAt (hexPeriodPair.weierstrassPExcept 0) 0 :=
    (hexPeriodPair.analyticOnNhd_weierstrassPExcept 0 0 (by simp)).continuousAt
  have hev : ∀ᶠ x : ℝ in 𝓝[>] (0 : ℝ),
      wpR x = 1 / x ^ 2 + (hexPeriodPair.weierstrassPExcept 0 (x : ℂ)).re := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    filter_upwards [hmem] with x hx
    have hdef := hexPeriodPair.weierstrassPExcept_def (0 : hexPeriodPair.lattice) (x : ℂ)
    simp only [ZeroMemClass.coe_zero, zero_pow two_ne_zero, div_zero, zero_sub, sub_zero] at hdef
    have h1 : hexPeriodPair.weierstrassP (x : ℂ) = 1 / (x : ℂ) ^ 2 + hexPeriodPair.weierstrassPExcept 0 (x : ℂ) := by
      linear_combination -hdef
    have hre := congrArg Complex.re h1
    simpa [wpR, ← Complex.ofReal_pow, ← Complex.ofReal_div] using hre
  have h1x2 : Tendsto (fun x : ℝ => 1 / x ^ 2) (𝓝[>] (0 : ℝ)) atTop := by
    have hx2 : Tendsto (fun x : ℝ => x ^ 2) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have h := ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          simpa using h)
        (Filter.Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) => sq_pos_of_pos hx)
    exact (tendsto_inv_nhdsGT_zero.comp hx2).congr fun x => (one_div _).symm
  have h2 : Tendsto (fun x : ℝ => (hexPeriodPair.weierstrassPExcept 0 (x : ℂ)).re) (𝓝[>] (0 : ℝ))
      (𝓝 (hexPeriodPair.weierstrassPExcept 0 0).re) :=
    (Complex.reCLM.continuous.tendsto _).comp
      (hcont.tendsto.comp (Complex.ofRealCLM.continuous.tendsto 0 |>.mono_left nhdsWithin_le_nhds))
  exact (h1x2.atTop_add h2).congr' (hev.mono fun _ h => h.symm)

private lemma hasDerivAt_wpR' {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt wpR' (6 * wpR x ^ 2) x := by
  -- Use analyticity on the convex open strip S = {0 < re < 1, |im| < √3/2} ⊂ latticeᶜ
  let S : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1 ∧ |z.im| < Real.sqrt 3 / 2}
  have hS_sub : S ⊆ (hexPeriodPair.lattice : Set ℂ)ᶜ := by
    intro z hz hmem
    rw [SetLike.mem_coe, PeriodPair.mem_lattice] at hmem
    rcases hmem with ⟨m, n, rfl⟩
    have him : ((m : ℂ) * 1 + (n : ℂ) * rhoC).im = (n : ℝ) * (Real.sqrt 3 / 2) := by
      simp [rhoC]
    have hre : ((m : ℂ) * 1 + (n : ℂ) * rhoC).re = (m : ℝ) - (n : ℝ) / 2 := by
      simp [rhoC]; ring
    simp only [hexPeriodPair] at hz
    have hn0 : n = 0 := by
      have habs : |(n : ℝ)| * (Real.sqrt 3 / 2) < Real.sqrt 3 / 2 := by
        have h1 := hz.2.2
        rw [him, abs_mul, abs_of_pos (by positivity : 0 < Real.sqrt 3 / 2)] at h1
        exact h1
      have hlt1 : |(n : ℝ)| < 1 := by nlinarith [show (0 : ℝ) < Real.sqrt 3 / 2 by positivity]
      have hlt1' : |n| < 1 := by exact_mod_cast hlt1
      exact Int.abs_lt_one_iff.mp hlt1'
    subst hn0
    have hzre1 : 0 < ((m : ℂ) * 1 + (0 : ℤ) * rhoC).re := hz.1
    have hzre2 : ((m : ℂ) * 1 + (0 : ℤ) * rhoC).re < 1 := hz.2.1
    rw [hre] at hzre1 hzre2
    simp only [Int.cast_zero, zero_div, sub_zero] at hzre1 hzre2
    have hm0 : (0 : ℤ) < m := by exact_mod_cast hzre1
    have hm1 : m < 1 := by exact_mod_cast hzre2
    omega
  have hS_open : IsOpen S := by
    have h1 : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
    have h3 : IsOpen {z : ℂ | |z.im| < Real.sqrt 3 / 2} :=
      isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    exact h1.inter (h2.inter h3)
  have hS_conv : Convex ℝ S := by
    intro z hz w hw a b ha hb hab
    refine ⟨?_, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hw.1
      · nlinarith [hz.1, hw.1]
    · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; simpa using hw.2.1
      · nlinarith [hz.2.1, hw.2.1]
    · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero]
      have htri : |a * z.im + b * w.im| ≤ a * |z.im| + b * |w.im| := by
        calc |a * z.im + b * w.im| ≤ |a * z.im| + |b * w.im| := abs_add_le _ _
          _ = a * |z.im| + b * |w.im| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp at hab; subst hab; linarith [htri, hw.2.2]
      · have h1 : a * |z.im| < a * (Real.sqrt 3 / 2) := mul_lt_mul_of_pos_left hz.2.2 ha'
        have h2 : b * |w.im| ≤ b * (Real.sqrt 3 / 2) := mul_le_mul_of_nonneg_left hw.2.2.le hb
        have hsum : a * (Real.sqrt 3 / 2) + b * (Real.sqrt 3 / 2) = Real.sqrt 3 / 2 := by
          linear_combination (Real.sqrt 3 / 2) * hab
        linarith [htri]
  -- On S, 2 * ℘' * (℘'' - 6 * ℘^2) = 0
  have hprod_zero : ∀ z ∈ S,
      hexPeriodPair.derivWeierstrassP z *
        (deriv hexPeriodPair.derivWeierstrassP z - 6 * hexPeriodPair.weierstrassP z ^ 2) = 0 := by
    intro z hz
    have hnot : z ∉ hexPeriodPair.lattice := hS_sub hz
    have hP_d : HasDerivAt hexPeriodPair.weierstrassP (hexPeriodPair.derivWeierstrassP z) z := by
      rw [← PeriodPair.deriv_weierstrassP]
      exact (hexPeriodPair.analyticOnNhd_weierstrassP z hnot).differentiableAt.hasDerivAt
    have hP'_d : HasDerivAt hexPeriodPair.derivWeierstrassP (deriv hexPeriodPair.derivWeierstrassP z) z :=
      (hexPeriodPair.analyticOnNhd_derivWeierstrassP z hnot).differentiableAt.hasDerivAt
    have heq_fn : (fun w : ℂ => hexPeriodPair.derivWeierstrassP w ^ 2 - 4 * hexPeriodPair.weierstrassP w ^ 3 +
        hexPeriodPair.g₃) =ᶠ[𝓝 z] 0 := by
      filter_upwards [hS_open.mem_nhds hz] with w hw
      have hsq := hexPeriodPair.derivWeierstrassP_sq w (hS_sub hw)
      rw [hexPeriodPair_g₂_eq_zero, zero_mul, sub_zero] at hsq
      simp only [Pi.zero_apply]
      linear_combination hsq
    have hderiv0 : HasDerivAt (fun w : ℂ => hexPeriodPair.derivWeierstrassP w ^ 2 -
        4 * hexPeriodPair.weierstrassP w ^ 3 + hexPeriodPair.g₃) 0 z :=
      (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq heq_fn
    have hderiv1 : HasDerivAt (fun w : ℂ => hexPeriodPair.derivWeierstrassP w ^ 2 -
        4 * hexPeriodPair.weierstrassP w ^ 3 + hexPeriodPair.g₃)
        (2 * hexPeriodPair.derivWeierstrassP z * deriv hexPeriodPair.derivWeierstrassP z -
         12 * hexPeriodPair.weierstrassP z ^ 2 * hexPeriodPair.derivWeierstrassP z) z := by
      have h1 := hP'_d.fun_pow 2
      have h2 := (hP_d.fun_pow 3).const_mul (4 : ℂ)
      have h3 := (h1.fun_sub h2).fun_add (hasDerivAt_const z hexPeriodPair.g₃)
      exact h3.congr_deriv (by ring)
    have heq := hderiv1.unique hderiv0
    linear_combination heq / 2
  -- Show ℘'' z = 6 * ℘ z ^ 2 for all z ∈ S (since ℘' is not identically zero on S)
  have hP''_eq : ∀ z ∈ S, deriv hexPeriodPair.derivWeierstrassP z = 6 * hexPeriodPair.weierstrassP z ^ 2 := by
    have hP'_an : AnalyticOnNhd ℂ hexPeriodPair.derivWeierstrassP S :=
      fun z hz => hexPeriodPair.analyticOnNhd_derivWeierstrassP z (hS_sub hz)
    have hQ_an : AnalyticOnNhd ℂ (fun z => deriv hexPeriodPair.derivWeierstrassP z - 6 * hexPeriodPair.weierstrassP z ^ 2) S := by
      intro z hz
      have h1 : AnalyticAt ℂ (deriv hexPeriodPair.derivWeierstrassP) z :=
        (hP'_an z hz).deriv
      have h2 : AnalyticAt ℂ hexPeriodPair.weierstrassP z :=
        hexPeriodPair.analyticOnNhd_weierstrassP z (hS_sub hz)
      exact h1.sub (analyticAt_const.mul (h2.pow 2))
    by_contra hnotall
    push Not at hnotall
    obtain ⟨z₀, hz₀, hQ_ne⟩ := hnotall
    have hQ_ne' : deriv hexPeriodPair.derivWeierstrassP z₀ - 6 * hexPeriodPair.weierstrassP z₀ ^ 2 ≠ 0 :=
      sub_ne_zero.mpr hQ_ne
    have hP'_zero_nhd : ∀ᶠ z in 𝓝 z₀, hexPeriodPair.derivWeierstrassP z = 0 := by
      have hQ_ev : ∀ᶠ z in 𝓝 z₀, deriv hexPeriodPair.derivWeierstrassP z - 6 * hexPeriodPair.weierstrassP z ^ 2 ≠ 0 :=
        (hQ_an z₀ hz₀).continuousAt.eventually_ne hQ_ne'
      filter_upwards [hS_open.mem_nhds hz₀, hQ_ev] with z hz hQz
      exact (mul_eq_zero.mp (hprod_zero z hz)).resolve_right hQz
    have hP'_zero_S : Set.EqOn hexPeriodPair.derivWeierstrassP 0 S :=
      hP'_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hS_conv.isPreconnected hz₀ hP'_zero_nhd
    -- Then wpR is constant on (0, 1), contradicting tendsto_wpR_zero_right!
    have hconst : ∀ s : ℝ, 0 < s → s < 1 → wpR s = wpR (1 / 2) := by
      intro s hs0 hs1
      have hconvI : Convex ℝ (Set.Ioo (0 : ℝ) 1) := convex_Ioo 0 1
      have h0 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt wpR 0 t := by
        intro t ht
        have htS : (t : ℂ) ∈ S := ⟨ht.1, ht.2, by simp⟩
        have hzero : wpR' t = 0 := by
          have := hP'_zero_S htS
          simp [wpR', this]
        rw [← hzero]
        exact hasDerivAt_wpR ht.1 ht.2
      exact hconvI.is_const_of_fderivWithin_eq_zero
        (fun t ht => (h0 t ht).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [fderivWithin_of_isOpen isOpen_Ioo ht, (h0 t ht).hasFDerivAt.fderiv]
          ext; simp)
        ⟨hs0, hs1⟩ (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
    have hlim_const : Tendsto wpR (𝓝[>] (0 : ℝ)) (𝓝 (wpR (1 / 2))) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact (hconst s hs.1 hs.2).symm
    exact not_tendsto_nhds_of_tendsto_atTop tendsto_wpR_zero_right (wpR (1 / 2)) hlim_const
  have hxS : (x : ℂ) ∈ S := ⟨hx0, hx1, by simp⟩
  have hP'_d : HasDerivAt hexPeriodPair.derivWeierstrassP (6 * hexPeriodPair.weierstrassP (x : ℂ) ^ 2) (x : ℂ) := by
    rw [← hP''_eq (x : ℂ) hxS]
    exact (hexPeriodPair.analyticOnNhd_derivWeierstrassP (x : ℂ) (hS_sub hxS)).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt wpR' (6 * hexPeriodPair.weierstrassP (x : ℂ) ^ 2).re x :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      ((hP'_d.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x Complex.ofRealCLM.hasDerivAt)).congr_deriv
      (by simp)
  rw [← wpR_eq hx0 hx1] at hcomp
  refine hcomp.congr_deriv ?_
  simp only [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  ring

private lemma wpR'_neg_on_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    wpR' x < 0 ∧ (hexPeriodPair.g₃.re / 4) ^ ((1 : ℝ) / 3) < wpR x := by
  have hg₃_pos : 0 < hexPeriodPair.g₃.re := (norm_eta_pow_four_rhoC_of_g₃).2.1
  have hno_zero : ∀ s : ℝ, 0 < s → s < 1 / 2 → wpR' s ≠ 0 := by
    intro s hs0 hs1 h0
    -- On [s, 1/2], wpR is continuous, wpR'(s) = 0 with wpR''(s) > 0, wpR'(1/2) = 0 with wpR''(1/2) > 0
    have hcont : ContinuousOn wpR (Set.Icc s (1 / 2)) := fun t ht =>
      (hasDerivAt_wpR (lt_of_lt_of_le hs0 ht.1) (lt_of_le_of_lt ht.2 (by norm_num))).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_max⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hs1.le) hcont
    have hc0 : 0 < c := lt_of_lt_of_le hs0 hc_mem.1
    have hc1 : c < 1 := lt_of_le_of_lt hc_mem.2 (by norm_num)
    have hpos_wp'' : ∀ t : ℝ, 0 < t → t < 1 → wpR' t = 0 → 0 < 6 * wpR t ^ 2 := by
      intro t ht0 ht1 hzt
      have hsq := wpR'_sq ht0 ht1
      rw [hzt, zero_pow two_ne_zero] at hsq
      have hne : wpR t ≠ 0 := by
        intro hz; rw [hz, zero_pow (by norm_num)] at hsq; linarith
      positivity
    -- Show c ≠ s (since wpR'(s) = 0 and wpR''(s) > 0 implies wpR' > 0 right of s)
    have hcs : c ≠ s := by
      intro hcs_eq
      rw [hcs_eq] at hc_max
      have hd2 := hasDerivAt_wpR' hs0 (lt_trans hs1 (by norm_num))
      have h2pos := hpos_wp'' s hs0 (lt_trans hs1 (by norm_num)) h0
      have hev := (hd2.tendsto_slope_zero_right).eventually (Ioi_mem_nhds h2pos)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hprop⟩ := hev
      set b := min (1 / 2) (s + δ / 2)
      have hsb : s < b := lt_min hs1 (by linarith)
      have hb_le : b ≤ 1 / 2 := min_le_left _ _
      have hwp'_pos : ∀ t ∈ Set.Ioo s b, 0 < wpR' t := by
        intro t ht
        have hball : dist (t - s) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [ht.1])]
          have : b ≤ s + δ / 2 := min_le_right _ _
          linarith [ht.2]
        have hsl := hprop hball (show t - s ∈ Set.Ioi 0 by simp; linarith [ht.1])
        simp only [smul_eq_mul, add_sub_cancel, h0, sub_zero] at hsl
        have hinv : 0 < (t - s)⁻¹ := inv_pos.mpr (by linarith [ht.1])
        nlinarith
      have hlt : wpR s < wpR b := by
        have hm := strictMonoOn_of_deriv_pos (convex_Icc s b)
          (hcont.mono (Set.Icc_subset_Icc_right hb_le))
          (fun t ht => by
            rw [interior_Icc] at ht
            rw [(hasDerivAt_wpR (lt_trans hs0 ht.1) (lt_of_lt_of_le ht.2 (by linarith))).deriv]
            exact hwp'_pos t ht)
        exact hm (Set.left_mem_Icc.mpr hsb.le) (Set.right_mem_Icc.mpr hsb.le) hsb
      have hle : wpR b ≤ wpR s := hc_max ⟨hsb.le, hb_le⟩
      linarith
    -- Show c ≠ 1/2 (since wpR'(1/2) = 0 and wpR''(1/2) > 0 implies wpR' < 0 left of 1/2)
    have hc_half : c ≠ 1 / 2 := by
      intro hc_eq
      rw [hc_eq] at hc_max
      have hd2 := hasDerivAt_wpR' (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      have h2pos := hpos_wp'' (1 / 2) (by norm_num) (by norm_num) wpR'_half
      have hev := (hd2.tendsto_slope_zero_left).eventually (Ioi_mem_nhds h2pos)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨δ, hδ, hprop⟩ := hev
      set a := max s (1 / 2 - δ / 2)
      have ha_lt : a < 1 / 2 := max_lt hs1 (by linarith)
      have hs_le : s ≤ a := le_max_left _ _
      have hwp'_neg : ∀ t ∈ Set.Ioo a (1 / 2), wpR' t < 0 := by
        intro t ht
        have hball : dist (t - 1 / 2) 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith [ht.2])]
          have : 1 / 2 - δ / 2 ≤ a := le_max_right _ _
          linarith [ht.1]
        have hsl := hprop hball (show t - 1 / 2 ∈ Set.Iio 0 by simp; linarith [ht.2])
        simp only [smul_eq_mul, add_sub_cancel, wpR'_half, sub_zero] at hsl
        have hinv : (t - 1 / 2)⁻¹ < 0 := inv_lt_zero.mpr (by linarith [ht.2])
        nlinarith
      have hlt : wpR (1 / 2) < wpR a := by
        have hm := strictAntiOn_of_deriv_neg (convex_Icc a (1 / 2))
          (hcont.mono (Set.Icc_subset_Icc_left hs_le))
          (fun t ht => by
            rw [interior_Icc] at ht
            rw [(hasDerivAt_wpR (lt_of_lt_of_le hs0 (le_trans hs_le ht.1.le)) (lt_trans ht.2 (by norm_num))).deriv]
            exact hwp'_neg t ht)
        exact hm (Set.left_mem_Icc.mpr ha_lt.le) (Set.right_mem_Icc.mpr ha_lt.le) ha_lt
      have hle : wpR a ≤ wpR (1 / 2) := hc_max ⟨hs_le, ha_lt.le⟩
      linarith
    -- Interior local max c ∈ (s, 1/2): wpR'(c) = 0, so wpR''(c) > 0, contradicting max!
    have hc_int : c ∈ Set.Ioo s (1 / 2) := ⟨lt_of_le_of_ne hc_mem.1 hcs.symm, lt_of_le_of_ne hc_mem.2 hc_half⟩
    have hc_loc : IsLocalMax wpR c := hc_max.isLocalMax (Icc_mem_nhds hc_int.1 hc_int.2)
    have hzc : wpR' c = 0 := hc_loc.hasDerivAt_eq_zero (hasDerivAt_wpR hc0 hc1)
    have hd2 := hasDerivAt_wpR' hc0 hc1
    have h2pos := hpos_wp'' c hc0 hc1 hzc
    have hev := (hd2.tendsto_slope_zero_right).eventually (Ioi_mem_nhds h2pos)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hprop⟩ := hev
    set b := min (1 / 2) (c + δ / 2)
    have hcb : c < b := lt_min hc_int.2 (by linarith)
    have hb_le : b ≤ 1 / 2 := min_le_left _ _
    have hwp'_pos : ∀ t ∈ Set.Ioo c b, 0 < wpR' t := by
      intro t ht
      have hball : dist (t - c) 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith [ht.1])]
        have : b ≤ c + δ / 2 := min_le_right _ _
        linarith [ht.2]
      have hsl := hprop hball (show t - c ∈ Set.Ioi 0 by simp; linarith [ht.1])
      simp only [smul_eq_mul, add_sub_cancel, hzc, sub_zero] at hsl
      have hinv : 0 < (t - c)⁻¹ := inv_pos.mpr (by linarith [ht.1])
      nlinarith
    have hlt : wpR c < wpR b := by
      have hm := strictMonoOn_of_deriv_pos (convex_Icc c b)
        (hcont.mono (Set.Icc_subset_Icc hc_mem.1 hb_le))
        (fun t ht => by
          rw [interior_Icc] at ht
          rw [(hasDerivAt_wpR (lt_trans hc0 ht.1) (lt_of_lt_of_le ht.2 (by linarith))).deriv]
          exact hwp'_pos t ht)
      exact hm (Set.left_mem_Icc.mpr hcb.le) (Set.right_mem_Icc.mpr hcb.le) hcb
    have hle : wpR b ≤ wpR c := hc_max ⟨le_trans hc_mem.1 hcb.le, hb_le⟩
    linarith
  -- Since wpR' has no zero on (0, 1/2) and is continuous, it has constant sign; since wpR → +∞ at 0⁺, it must be < 0
  have hneg : wpR' x < 0 := by
    by_contra hge
    push Not at hge
    have hpos_x : 0 < wpR' x := lt_of_le_of_ne hge (hno_zero x hx0 hx1).symm
    have hall_pos : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), 0 < wpR' t := by
      intro t ht
      by_contra hle
      push Not at hle
      have hneg_t : wpR' t < 0 := lt_of_le_of_ne hle (hno_zero t ht.1 ht.2)
      have hcont' : ContinuousOn wpR' (Set.uIcc t x) := fun s hs => by
        have hs0 : 0 < s := by
          rcases le_total t x with htx | hxt
          · rw [Set.uIcc_of_le htx] at hs; exact lt_of_lt_of_le ht.1 hs.1
          · rw [Set.uIcc_of_ge hxt] at hs; exact lt_of_lt_of_le hx0 hs.1
        have hs1 : s < 1 := by
          rcases le_total t x with htx | hxt
          · rw [Set.uIcc_of_le htx] at hs; exact lt_of_le_of_lt hs.2 (lt_trans hx1 (by norm_num))
          · rw [Set.uIcc_of_ge hxt] at hs; exact lt_of_le_of_lt hs.2 (lt_trans ht.2 (by norm_num))
        exact (hasDerivAt_wpR' hs0 hs1).continuousAt.continuousWithinAt
      have h0mem : (0 : ℝ) ∈ Set.uIcc (wpR' t) (wpR' x) := by
        rw [Set.uIcc_of_le (le_trans hneg_t.le hpos_x.le)]
        exact ⟨hneg_t.le, hpos_x.le⟩
      obtain ⟨c, hc, hzc⟩ := intermediate_value_uIcc hcont' h0mem
      have hc0 : 0 < c := by
        rcases le_total t x with htx | hxt
        · rw [Set.uIcc_of_le htx] at hc; exact lt_of_lt_of_le ht.1 hc.1
        · rw [Set.uIcc_of_ge hxt] at hc; exact lt_of_lt_of_le hx0 hc.1
      have hc1 : c < 1 / 2 := by
        rcases le_total t x with htx | hxt
        · rw [Set.uIcc_of_le htx] at hc; exact lt_of_le_of_lt hc.2 hx1
        · rw [Set.uIcc_of_ge hxt] at hc; exact lt_of_le_of_lt hc.2 ht.2
      exact hno_zero c hc0 hc1 hzc
    -- Then wpR is increasing on (0, x], so wpR t ≤ wpR x for all t ∈ (0, x), contradicting tendsto_wpR_zero_right!
    have hle_x : ∀ t : ℝ, 0 < t → t < x → wpR t ≤ wpR x := by
      intro t ht0 htx
      have hmono := monotoneOn_of_deriv_nonneg (convex_Icc t x)
        (fun s hs => (hasDerivAt_wpR (lt_of_lt_of_le ht0 hs.1) (lt_of_le_of_lt hs.2 (lt_trans hx1 (by norm_num)))).continuousAt.continuousWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact (hasDerivAt_wpR (lt_trans ht0 hs.1) (lt_trans hs.2 (lt_trans hx1 (by norm_num)))).differentiableAt.differentiableWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          rw [(hasDerivAt_wpR (lt_trans ht0 hs.1) (lt_trans hs.2 (lt_trans hx1 (by norm_num)))).deriv]
          exact (hall_pos s ⟨lt_trans ht0 hs.1, lt_trans hs.2 hx1⟩).le)
      exact hmono (Set.left_mem_Icc.mpr htx.le) (Set.right_mem_Icc.mpr htx.le) htx.le
    have hev_big := tendsto_wpR_zero_right.eventually (Filter.eventually_gt_atTop (wpR x))
    have hev_small : Set.Ioo (0 : ℝ) x ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hx0
    obtain ⟨t, ht_big, ht_small⟩ := (hev_big.and hev_small).exists
    linarith [hle_x t ht_small.1 ht_small.2, (show wpR x < wpR t from ht_big)]
  refine ⟨hneg, ?_⟩
  have hsq := wpR'_sq hx0 (lt_trans hx1 (by norm_num))
  have hpos_sq : 0 < wpR' x ^ 2 := sq_pos_of_ne_zero hneg.ne
  have hgt : hexPeriodPair.g₃.re / 4 < wpR x ^ 3 := by linarith
  have hbase : 0 < (hexPeriodPair.g₃.re / 4) ^ ((1 : ℝ) / 3) := by positivity
  have hcube : ((hexPeriodPair.g₃.re / 4) ^ ((1 : ℝ) / 3)) ^ 3 = hexPeriodPair.g₃.re / 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hlt3 : ((hexPeriodPair.g₃.re / 4) ^ ((1 : ℝ) / 3)) ^ 3 < wpR x ^ 3 := by linarith
  by_contra hle
  push Not at hle
  have hle3 : wpR x ^ 3 ≤ ((hexPeriodPair.g₃.re / 4) ^ ((1 : ℝ) / 3)) ^ 3 := by
    rcases le_or_gt 0 (wpR x) with hnn | hlt0
    · exact pow_le_pow_left₀ hnn hle 3
    · have : wpR x ^ 3 < 0 := by nlinarith [sq_pos_of_neg hlt0]
      linarith
  linarith

private lemma g₃_rpow_one_sixth_eq :
    hexPeriodPair.g₃.re ^ ((1 : ℝ) / 6) =
      ((2 : ℝ) ^ ((1 : ℝ) / 3) / 3) * (Real.Gamma (1 / 6) * Real.Gamma (1 / 2) / Real.Gamma (2 / 3)) := by
  set g₃ : ℝ := hexPeriodPair.g₃.re
  have hg₃_pos : 0 < g₃ := (norm_eta_pow_four_rhoC_of_g₃).2.1
  let u : ℝ → ℝ := fun x => (g₃ / 4) / wpR x ^ 3
  let hB : ℝ → ℝ := fun v => v ^ (-(5 : ℝ) / 6) * (1 - v) ^ (-(1 : ℝ) / 2)
  have hhB_int : IntervalIntegrable hB volume 0 1 := by
    have h := intervalIntegrable_real_beta (u := (1 / 6 : ℝ)) (v := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    refine h.congr_ae ?_
    filter_upwards with v
    dsimp only [hB]; norm_num
  have hu_bounds : ∀ x : ℝ, 0 < x → x < 1 / 2 →
      0 < u x ∧ u x < 1 ∧ 1 - u x = wpR' x ^ 2 / (4 * wpR x ^ 3) := by
    intro x hx0 hx1
    obtain ⟨hneg, hgt⟩ := wpR'_neg_on_Ioo hx0 hx1
    have hp_pos : 0 < wpR x := lt_trans (by positivity) hgt
    have hsq := wpR'_sq hx0 (lt_trans hx1 (by norm_num))
    have h4p3 : g₃ < 4 * wpR x ^ 3 := by nlinarith [sq_pos_of_neg hneg]
    refine ⟨div_pos (by positivity) (pow_pos hp_pos 3), ?_, ?_⟩
    · rw [show u x = (g₃ / 4) / wpR x ^ 3 from rfl, div_lt_one (pow_pos hp_pos 3)]
      linarith
    · dsimp only [u]
      rw [one_sub_div (pow_ne_zero 3 hp_pos.ne')]
      field_simp [hp_pos.ne']
      linarith
  have hsub_eq : ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 / 2 →
      (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6)) * (b - a) =
        ∫ v : ℝ in u a..u b, hB v := by
    intro a b ha hab hb
    have hu_deriv : ∀ x ∈ Set.uIcc a b,
        HasDerivAt u (-(3 * (g₃ / 4) * wpR' x) / wpR x ^ 4) x := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
      have hx1 : x < 1 / 2 := lt_of_le_of_lt hx.2 hb
      have hp_pos : 0 < wpR x := lt_trans (by positivity) (wpR'_neg_on_Ioo hx0 hx1).2
      have h1 := (hasDerivAt_wpR hx0 (lt_trans hx1 (by norm_num))).fun_pow 3
      have h2 := (hasDerivAt_const x (g₃ / 4)).fun_div h1 (pow_ne_zero 3 hp_pos.ne')
      exact h2.congr_deriv (by field_simp [hp_pos.ne']; ring)
    have hu'_cont : ContinuousOn (fun x : ℝ => -(3 * (g₃ / 4) * wpR' x) / wpR x ^ 4) (Set.uIcc a b) := by
      have hp_c : ContinuousOn wpR (Set.uIcc a b) := fun x hx => by
        rw [Set.uIcc_of_le hab] at hx
        exact (hasDerivAt_wpR (lt_of_lt_of_le ha hx.1) (lt_of_le_of_lt hx.2 (lt_trans hb (by norm_num)))).continuousAt.continuousWithinAt
      have hp'_c : ContinuousOn wpR' (Set.uIcc a b) := fun x hx => by
        rw [Set.uIcc_of_le hab] at hx
        exact (hasDerivAt_wpR' (lt_of_lt_of_le ha hx.1) (lt_of_le_of_lt hx.2 (lt_trans hb (by norm_num)))).continuousAt.continuousWithinAt
      refine ((continuousOn_const.mul hp'_c).neg.div (hp_c.pow 4) ?_)
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hp_pos : 0 < wpR x := lt_trans (by positivity) (wpR'_neg_on_Ioo (lt_of_lt_of_le ha hx.1) (lt_of_le_of_lt hx.2 hb)).2
      exact pow_ne_zero 4 hp_pos.ne'
    have hhB_cont : ContinuousOn hB (u '' Set.uIcc a b) := by
      rintro v ⟨x, hx, rfl⟩
      rw [Set.uIcc_of_le hab] at hx
      obtain ⟨hu0, hu1, _⟩ := hu_bounds x (lt_of_lt_of_le ha hx.1) (lt_of_le_of_lt hx.2 hb)
      have hc1 : ContinuousAt (fun y : ℝ => y ^ (-(5 : ℝ) / 6)) (u x) :=
        Real.continuousAt_rpow_const _ _ (Or.inl hu0.ne')
      have hc2 : ContinuousAt (fun y : ℝ => (1 - y) ^ (-(1 : ℝ) / 2)) (u x) :=
        (Real.continuousAt_rpow_const _ _ (Or.inl (sub_pos.mpr hu1).ne')).comp
          (continuous_const.sub continuous_id).continuousAt
      exact (hc1.mul hc2).continuousWithinAt
    have hsubst := intervalIntegral.integral_comp_mul_deriv' hu_deriv hu'_cont hhB_cont
    have hpoint : ∀ x ∈ Set.uIcc a b,
        hB (u x) * (-(3 * (g₃ / 4) * wpR' x) / wpR x ^ 4) =
          3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6) := by
      intro x hx
      rw [Set.uIcc_of_le hab] at hx
      have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
      have hx1 : x < 1 / 2 := lt_of_le_of_lt hx.2 hb
      obtain ⟨hneg, hgt⟩ := wpR'_neg_on_Ioo hx0 hx1
      have hp_pos : 0 < wpR x := lt_trans (by positivity) hgt
      obtain ⟨_, _, h1mu⟩ := hu_bounds x hx0 hx1
      dsimp only [hB]
      rw [h1mu]
      have hterm1 : (u x) ^ (-(5 : ℝ) / 6) =
          wpR x ^ ((5 : ℝ) / 2) / (g₃ / 4) ^ ((5 : ℝ) / 6) := by
        dsimp only [u]
        rw [Real.div_rpow (by positivity) (pow_nonneg hp_pos.le 3),
            ← Real.rpow_natCast (wpR x) 3, ← Real.rpow_mul hp_pos.le, Nat.cast_ofNat,
            show -(5 : ℝ) / 6 = -((5 : ℝ) / 6) by ring,
            show (3 : ℝ) * -((5 : ℝ) / 6) = -((5 : ℝ) / 2) by norm_num,
            Real.rpow_neg (by positivity), Real.rpow_neg hp_pos.le,
            div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
      have hterm2 : (wpR' x ^ 2 / (4 * wpR x ^ 3)) ^ (-(1 : ℝ) / 2) =
          (2 * wpR x ^ ((3 : ℝ) / 2)) / (-wpR' x) := by
        have hpos_neg : 0 < -wpR' x := neg_pos.mpr hneg
        have hsq_eq : wpR' x ^ 2 = (-wpR' x) ^ 2 := by ring
        rw [hsq_eq, Real.div_rpow (sq_nonneg _) (by positivity),
            Real.mul_rpow (by norm_num) (pow_nonneg hp_pos.le 3),
            ← Real.rpow_natCast (-wpR' x) 2, ← Real.rpow_natCast (wpR x) 3,
            ← Real.rpow_mul hpos_neg.le, ← Real.rpow_mul hp_pos.le, Nat.cast_ofNat, Nat.cast_ofNat,
            show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
            show (2 : ℝ) * -((1 : ℝ) / 2) = -1 by norm_num,
            show (3 : ℝ) * -((1 : ℝ) / 2) = -((3 : ℝ) / 2) by norm_num,
            Real.rpow_neg_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
            Real.rpow_neg hp_pos.le]
        have h4half : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        rw [h4half]
        field_simp [hpos_neg.ne', (Real.rpow_pos_of_pos hp_pos _).ne']
      rw [hterm1, hterm2]
      have hp4 : wpR x ^ ((5 : ℝ) / 2) * wpR x ^ ((3 : ℝ) / 2) = wpR x ^ 4 := by
        rw [← Real.rpow_add hp_pos]
        norm_num
      have hg4_16 : (g₃ / 4) / (g₃ / 4) ^ ((5 : ℝ) / 6) = (g₃ / 4) ^ ((1 : ℝ) / 6) := by
        have h1 : (g₃ / 4) ^ ((1 : ℝ) / 6) * (g₃ / 4) ^ ((5 : ℝ) / 6) = g₃ / 4 := by
          rw [← Real.rpow_add (by positivity : 0 < g₃ / 4)]
          norm_num
        rw [div_eq_iff (Real.rpow_pos_of_pos (by positivity) _).ne']
        exact h1.symm
      have hg4_split : 2 * (g₃ / 4) ^ ((1 : ℝ) / 6) = (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6) := by
        rw [Real.div_rpow hg₃_pos.le (by norm_num : (0 : ℝ) ≤ 4),
            show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
            ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_ofNat,
            show (2 : ℝ) * ((1 : ℝ) / 6) = 1 / 3 by norm_num]
        have h2mul : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          norm_num
        have h2ne : (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
        rw [← mul_div_assoc, div_eq_iff h2ne]
        linear_combination g₃ ^ ((1 : ℝ) / 6) * h2mul.symm
      have hg56_ne : (g₃ / 4) ^ ((5 : ℝ) / 6) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
      have hpos_neg : (-wpR' x) ≠ 0 := (neg_pos.mpr hneg).ne'
      calc (wpR x ^ ((5 : ℝ) / 2) / (g₃ / 4) ^ ((5 : ℝ) / 6)) *
              (2 * wpR x ^ ((3 : ℝ) / 2) / (-wpR' x)) *
              (-(3 * (g₃ / 4) * wpR' x) / wpR x ^ 4)
          = 3 * (2 * ((g₃ / 4) / (g₃ / 4) ^ ((5 : ℝ) / 6))) *
              (wpR x ^ ((5 : ℝ) / 2) * wpR x ^ ((3 : ℝ) / 2) / wpR x ^ 4) *
              ((-wpR' x) / (-wpR' x)) := by
              field_simp [hp_pos.ne', hg56_ne, hpos_neg]
        _ = 3 * ((2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6)) * 1 * 1 := by
              rw [hg4_16, hg4_split, hp4, div_self (pow_ne_zero 4 hp_pos.ne'), div_self hpos_neg]
        _ = 3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6) := by ring
    have hint_eq : ∫ x : ℝ in a..b, (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6)) =
        ∫ v : ℝ in u a..u b, hB v := by
      rw [← hsubst]
      apply intervalIntegral.integral_congr
      intro x hx
      exact (hpoint x hx).symm
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hint_eq
    exact hint_eq
  -- Continuity of primitive of hB on [0, 1]
  have hprim_cont : ContinuousOn (fun v : ℝ => ∫ x : ℝ in (0 : ℝ)..v, hB x) (Set.Icc 0 1) := by
    intro v hv
    have h1 := intervalIntegral.continuousOn_primitive_interval' hhB_int
      (by simp : (0 : ℝ) ∈ Set.uIcc 0 1)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h1
    exact h1 v hv
  -- Limit u b → 1 as b → (1/2)⁻
  have hu_half : Tendsto u (𝓝[<] (1 / 2)) (𝓝 1) := by
    have hcont_wp : ContinuousAt wpR (1 / 2) :=
      (hasDerivAt_wpR (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).continuousAt
    have hwp_half_cube : wpR (1 / 2) ^ 3 = g₃ / 4 := by
      have hsq := wpR'_sq (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      rw [wpR'_half, zero_pow two_ne_zero] at hsq
      linarith
    have hne : wpR (1 / 2) ^ 3 ≠ 0 := by rw [hwp_half_cube]; positivity
    have hcont_u : ContinuousAt u (1 / 2) := continuousAt_const.div (hcont_wp.pow 3) hne
    have hu1 : u (1 / 2) = 1 := by dsimp [u]; rw [hwp_half_cube, div_self (by positivity)]
    have h := hcont_u.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 / 2 : ℝ)))
    rw [hu1] at h
    exact h
  -- Limit u a → 0 as a → 0⁺
  have hu_zero : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hcube : Tendsto (fun x : ℝ => wpR x ^ 3) (𝓝[>] (0 : ℝ)) atTop :=
      (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_wpR_zero_right
    simpa [u] using tendsto_const_nhds.div_atTop hcube
  -- Pass b → (1/2)⁻ for fixed a ∈ (0, 1/2)
  have h_for_a : ∀ a : ℝ, 0 < a → a < 1 / 2 →
      (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6)) * (1 / 2 - a) =
        ∫ v : ℝ in u a..1, hB v := by
    intro a ha0 ha1
    have h_lhs : Tendsto (fun b : ℝ => (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6)) * (b - a))
        (𝓝[<] (1 / 2)) (𝓝 ((3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6)) * (1 / 2 - a))) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const a).const_mul _
    have h_rhs : Tendsto (fun b : ℝ => ∫ v : ℝ in u a..u b, hB v) (𝓝[<] (1 / 2))
        (𝓝 (∫ v : ℝ in u a..1, hB v)) := by
      have hsplit : ∀ᶠ b : ℝ in 𝓝[<] (1 / 2),
          (∫ v : ℝ in u a..u b, hB v) =
            (∫ v : ℝ in (0 : ℝ)..u b, hB v) - (∫ v : ℝ in (0 : ℝ)..u a, hB v) := by
        filter_upwards [Ioo_mem_nhdsLT ha1] with b hb
        have ha' := hu_bounds a ha0 ha1
        have hb' := hu_bounds b (lt_trans ha0 hb.1) hb.2
        have hi1 : IntervalIntegrable hB volume 0 (u a) :=
          hhB_int.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha'.1.le, ha'.2.1.le⟩))
        have hi2 : IntervalIntegrable hB volume (u a) (u b) :=
          hhB_int.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha'.1.le, ha'.2.1.le⟩)
            (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨hb'.1.le, hb'.2.1.le⟩))
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have hmem : ∀ᶠ b : ℝ in 𝓝[<] (1 / 2), u b ∈ Set.Icc (0 : ℝ) 1 := by
        filter_upwards [Ioo_mem_nhdsLT ha1] with b hb
        have hb' := hu_bounds b (lt_trans ha0 hb.1) hb.2
        exact ⟨hb'.1.le, hb'.2.1.le⟩
      have hto : Tendsto u (𝓝[<] (1 / 2)) (𝓝[Set.Icc (0 : ℝ) 1] 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_half hmem
      have hlim1 := (hprim_cont 1 (by simp)).tendsto.comp hto
      have hlim_eq : (∫ v : ℝ in (0 : ℝ)..1, hB v) - (∫ v : ℝ in (0 : ℝ)..u a, hB v) =
          ∫ v : ℝ in u a..1, hB v := by
        have ha' := hu_bounds a ha0 ha1
        have hi1 : IntervalIntegrable hB volume 0 (u a) :=
          hhB_int.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha'.1.le, ha'.2.1.le⟩))
        have hi2 : IntervalIntegrable hB volume (u a) 1 :=
          hhB_int.mono_set (Set.uIcc_subset_uIcc
            (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha'.1.le, ha'.2.1.le⟩) (by simp))
        linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      rw [← hlim_eq]
      exact (hlim1.sub_const _).congr' (hsplit.mono fun _ h => h.symm)
    have hev : ∀ᶠ b : ℝ in 𝓝[<] (1 / 2),
        (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6)) * (b - a) =
          ∫ v : ℝ in u a..u b, hB v := by
      filter_upwards [Ioo_mem_nhdsLT ha1] with b hb
      exact hsub_eq a b ha0 hb.1.le hb.2
    exact tendsto_nhds_unique (h_lhs.congr' hev) h_rhs
  -- Now pass a → 0⁺!
  have h_lhs0 : Tendsto (fun a : ℝ => (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6)) * (1 / 2 - a))
      (𝓝[>] (0 : ℝ)) (𝓝 ((3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6)) * (1 / 2))) := by
    have h : Tendsto (fun a : ℝ => (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6)) * (1 / 2 - a))
        (𝓝[>] (0 : ℝ)) (𝓝 ((3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6)) * (1 / 2 - 0))) :=
      (tendsto_const_nhds.sub (tendsto_id.mono_left nhdsWithin_le_nhds)).const_mul _
    rwa [sub_zero] at h
  have h_rhs0 : Tendsto (fun a : ℝ => ∫ v : ℝ in u a..1, hB v) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ v : ℝ in (0 : ℝ)..1, hB v)) := by
    have hsplit : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
        (∫ v : ℝ in u a..1, hB v) =
          (∫ v : ℝ in (0 : ℝ)..1, hB v) - (∫ v : ℝ in (0 : ℝ)..u a, hB v) := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with a ha
      have ha' := hu_bounds a ha.1 ha.2
      have hi1 : IntervalIntegrable hB volume 0 (u a) :=
        hhB_int.mono_set (Set.uIcc_subset_uIcc (by simp) (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha'.1.le, ha'.2.1.le⟩))
      have hi2 : IntervalIntegrable hB volume (u a) 1 :=
        hhB_int.mono_set (Set.uIcc_subset_uIcc
          (by rw [Set.uIcc_of_le (by norm_num)]; exact ⟨ha'.1.le, ha'.2.1.le⟩) (by simp))
      linarith [intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hmem : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), u a ∈ Set.Icc (0 : ℝ) 1 := by
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with a ha
      have ha' := hu_bounds a ha.1 ha.2
      exact ⟨ha'.1.le, ha'.2.1.le⟩
    have hto : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝[Set.Icc (0 : ℝ) 1] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_zero hmem
    have hlim0 : Tendsto (fun a : ℝ => ∫ v : ℝ in (0 : ℝ)..u a, hB v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h := (hprim_cont 0 (by simp)).tendsto.comp hto
      rw [intervalIntegral.integral_same] at h
      exact h
    simpa using (tendsto_const_nhds.sub hlim0).congr' (hsplit.mono fun _ h => h.symm)
  have hev0 : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ),
      (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6)) * (1 / 2 - a) =
        ∫ v : ℝ in u a..1, hB v := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with a ha
    exact h_for_a a ha.1 ha.2
  have heq_int : (3 * (2 : ℝ) ^ ((2 : ℝ) / 3) * g₃ ^ ((1 : ℝ) / 6)) * (1 / 2) =
      ∫ v : ℝ in (0 : ℝ)..1, hB v :=
    tendsto_nhds_unique (h_lhs0.congr' hev0) h_rhs0
  have hB2_val : (∫ v : ℝ in (0 : ℝ)..1, hB v) =
      Real.Gamma (1 / 6) * Real.Gamma (1 / 2) / Real.Gamma (2 / 3) := by
    have h := real_betaIntegral_eq_gamma (u := (1 / 6 : ℝ)) (v := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    convert h using 1
    · apply intervalIntegral.integral_congr
      intro x _
      dsimp only [hB]; norm_num
    · norm_num
  rw [hB2_val] at heq_int
  have h2mul : (2 : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have h2pos : (2 : ℝ) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hsolve : g₃ ^ ((1 : ℝ) / 6) =
      (2 / (3 * (2 : ℝ) ^ ((2 : ℝ) / 3))) * (Real.Gamma (1 / 6) * Real.Gamma (1 / 2) / Real.Gamma (2 / 3)) := by
    field_simp [h2pos] at heq_int ⊢
    linarith
  rw [hsolve]
  congr 1
  field_simp [h2pos]
  linarith

end RademacherLandau

theorem OMA.solution : OMA.R_oeis_a159671_R1.H1 := by
  intro r hr
  have hle := RademacherLandau.landauRadii_le_ratio r hr
  rw [RademacherLandau.norm_HFun_rhoC_eq, (RademacherLandau.norm_eta_pow_four_rhoC_of_g₃).1,
      RademacherLandau.g₃_rpow_one_sixth_eq] at hle
  exact hle.trans_eq RademacherLandau.gamma_ratio_identity

end

