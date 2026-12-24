import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2

open Filter Real Finset
open scoped Topology BigOperators

-- Effective Landau-Page von Mangoldt progression discrepancy outside at most one exceptional real modulus.
def H1 : Prop :=
  ∃ c₁ c₂ A : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ 0 < A ∧
    ∀ᶠ X : ℕ in Filter.atTop,
      ∃ d₀ : ℕ,
        (d₀ = 1 ∨ ∃ (_ : NeZero d₀) (χ₀ : DirichletCharacter ℂ d₀),
          χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧
          ∃ β₀ : ℝ, 1 - A / Real.sqrt (Real.log (X : ℝ)) ≤ β₀ ∧ β₀ < 1 ∧
            χ₀.LFunction (β₀ : ℂ) = 0) ∧
        ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log (X : ℝ))) →
          (d₀ = 1 ∨ ¬ d₀ ∣ q) →
          ∀ a : ℕ, Nat.Coprime a q →
            ∀ n : ℕ, (X : ℝ) ^ (1 / 20 : ℝ) / 2 ≤ (n : ℝ) → n ≤ 3 * X →
              |(∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % q = a % q),
                  ArithmeticFunction.vonMangoldt k) -
                Chebyshev.psi (n : ℝ) / (q.totient : ℝ)| ≤
                2 * (n : ℝ) * Real.exp (-c₂ * Real.sqrt (Real.log (X : ℝ)))

-- Effective Prime Number Theorem for Chebyshev psi with de la Vallee Poussin error term.
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, 0 < C ∧
    ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * x * Real.exp (-c * Real.sqrt (Real.log x))

-- Exceptional primitive quadratic conductor growth and largest prime factor lower bound.
def H3 : Prop :=
  ∀ A : ℝ, 0 < A →
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ X : ℕ in Filter.atTop,
        ∀ (d₀ : ℕ) [NeZero d₀] (χ₀ : DirichletCharacter ℂ d₀),
          χ₀.IsPrimitive → χ₀ ≠ 1 → χ₀ ^ 2 = 1 →
          (∃ β₀ : ℝ, 1 - A / Real.sqrt (Real.log (X : ℝ)) ≤ β₀ ∧ β₀ < 1 ∧
            χ₀.LFunction (β₀ : ℂ) = 0) →
          ∃ p₀ : ℕ, p₀.Prime ∧ p₀ ∣ d₀ ∧ c * Real.log (Real.log (X : ℝ)) ≤ (p₀ : ℝ)

lemma poly_exp_sqrt_absorb (k : ℕ) {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ∀ᶠ X : ℕ in atTop, K * (Real.sqrt (Real.log (X : ℝ))) ^ k ≤
      Real.exp (a * Real.sqrt (Real.log (X : ℝ))) := by
  have hu : Tendsto (fun X : ℕ => Real.sqrt (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun u : ℝ => (a * u) ^ k * Real.exp (-(a * u))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp (tendsto_id.const_mul_atTop ha)
  have h2 : Tendsto (fun u : ℝ => (|K| / a ^ k) * ((a * u) ^ k * Real.exp (-(a * u))))
      atTop (𝓝 0) := by
    simpa using h1.const_mul (|K| / a ^ k)
  filter_upwards [hu.eventually (h2.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1))),
    hu.eventually (eventually_ge_atTop (0 : ℝ))] with X hsmall hu0
  set u := Real.sqrt (Real.log (X : ℝ))
  have hrew : (|K| / a ^ k) * ((a * u) ^ k * Real.exp (-(a * u))) =
      |K| * u ^ k / Real.exp (a * u) := by
    rw [mul_pow, Real.exp_neg]
    field_simp [(pow_pos ha k).ne', (Real.exp_pos (a * u)).ne']
  rw [hrew] at hsmall
  have h3 : |K| * u ^ k ≤ Real.exp (a * u) := by
    have := (div_le_iff₀ (Real.exp_pos (a * u))).mp hsmall
    linarith only [this]
  exact (mul_le_mul_of_nonneg_right (le_abs_self K) (pow_nonneg hu0 k)).trans h3

lemma ap_theta_sub_psi_abs_le (n q a : ℕ) (hn1 : 1 ≤ n) :
    |(∑ p ∈ (Finset.Iic n).filter (fun p => p.Prime ∧ p % q = a % q), Real.log (p : ℝ)) -
      (∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % q = a % q),
        ArithmeticFunction.vonMangoldt k)| ≤
      2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  set T := (Finset.Icc 1 n).filter (fun k => k % q = a % q)
  have hsplit : (∑ k ∈ T, ArithmeticFunction.vonMangoldt k) =
      (∑ k ∈ T.filter Nat.Prime, ArithmeticFunction.vonMangoldt k) +
      (∑ k ∈ T.filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k) :=
    (Finset.sum_filter_add_sum_filter_not T Nat.Prime ArithmeticFunction.vonMangoldt).symm
  have hprime_set : T.filter Nat.Prime =
      (Finset.Iic n).filter (fun p => p.Prime ∧ p % q = a % q) := by
    ext p
    simp only [T, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Iic]
    constructor
    · rintro ⟨⟨⟨_, hpn⟩, hmod⟩, hp⟩
      exact ⟨hpn, hp, hmod⟩
    · rintro ⟨hpn, hp, hmod⟩
      exact ⟨⟨⟨hp.one_le, hpn⟩, hmod⟩, hp⟩
  have hprime_sum : (∑ k ∈ T.filter Nat.Prime, ArithmeticFunction.vonMangoldt k) =
      ∑ p ∈ (Finset.Iic n).filter (fun p => p.Prime ∧ p % q = a % q), Real.log (p : ℝ) := by
    rw [hprime_set]
    refine Finset.sum_congr rfl fun p hp => ?_
    exact ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1
  have hdiff : (∑ p ∈ (Finset.Iic n).filter (fun p => p.Prime ∧ p % q = a % q), Real.log (p : ℝ)) -
      (∑ k ∈ T, ArithmeticFunction.vonMangoldt k) =
      -(∑ k ∈ T.filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k) := by
    rw [hsplit, hprime_sum]
    ring
  rw [hdiff, abs_neg]
  have hnn : 0 ≤ ∑ k ∈ T.filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k :=
    Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
  rw [abs_of_nonneg hnn]
  have hsub : T.filter (fun k => ¬ k.Prime) ⊆
      (Finset.Ioc 0 n).filter (fun k => ¬ k.Prime) := by
    intro k hk
    obtain ⟨hkT, hnp⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkI, _⟩ := Finset.mem_filter.mp hkT
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hkI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hkn⟩, hnp⟩
  have hle1 : (∑ k ∈ T.filter (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k) ≤
      Chebyshev.psi (n : ℝ) - Chebyshev.theta (n : ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  exact hle1.trans (Chebyshev.psi_sub_theta_le hn1R)

set_option maxHeartbeats 4000000 in
theorem main :
    H1 → H2 → H3 →
      OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1.H1 := by
  intro h1 h2 h3
  obtain ⟨c₁, c₂, A, hc₁_pos, hc₁₂, hA_pos, h1_ev⟩ := h1
  have hc₂_pos : 0 < c₂ := lt_trans hc₁_pos hc₁₂
  obtain ⟨c_p, hc_p_pos, C_p, hC_p_pos, h2_all⟩ := h2
  obtain ⟨c, hc_pos, h3_ev⟩ := h3 A hA_pos
  set c₀ : ℝ := min (min c₁ (c₂ / 2)) (min (c_p / 20) 1)
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    exact lt_min (lt_min hc₁_pos (by positivity)) (lt_min (by positivity) one_pos)
  have hc₀_le1 : c₀ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hc₀_le_c₁ : c₀ ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h2c₀_le_c₂ : 2 * c₀ ≤ c₂ := by
    have h : c₀ ≤ c₂ / 2 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have h20c₀_le_cp : 20 * c₀ ≤ c_p := by
    have h : c₀ ≤ c_p / 20 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  refine ⟨c, c₀, hc_pos, hc₀_pos, hc₀_le1, ?_⟩
  have hX_top : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog_top : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hX_top
  have hu_top : Tendsto (fun X : ℕ => Real.sqrt (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog_top
  have hrpow20 : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / 20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 20)).comp hX_top
  have hrpow100 : Tendsto (fun X : ℕ => (X : ℝ) ^ (1 / 100 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp hX_top
  have hexp_c₀ : Tendsto (fun X : ℕ => Real.exp (c₀ * Real.sqrt (Real.log (X : ℝ)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hu_top.const_mul_atTop hc₀_pos)
  filter_upwards [
    h1_ev,
    h3_ev,
    eventually_ge_atTop (10 : ℕ),
    hlog_top.eventually (eventually_ge_atTop (4 : ℝ)),
    hu_top.eventually (eventually_ge_atTop (80 * c₀ + 4)),
    hrpow20.eventually (eventually_ge_atTop (16 : ℝ)),
    hrpow100.eventually (eventually_ge_atTop (2 : ℝ)),
    hexp_c₀.eventually (eventually_ge_atTop (max 8 (4 * C_p))),
    poly_exp_sqrt_absorb 2 hc₀_pos 20]
    with X h1X h3X hX10 hlog4 hu_big hX20_16 hX100_2 hexp_big hpoly_abs
  obtain ⟨d₀, hd₀_cases, hLP⟩ := h1X
  have hp₀_ex : ∃ p₀ : ℕ,
      (p₀ = 1 ∨ (p₀.Prime ∧ c * Real.log (Real.log (X : ℝ)) ≤ (p₀ : ℝ))) ∧
      (∀ q : ℕ, (p₀.Prime → ¬ p₀ ∣ q) → (d₀ = 1 ∨ ¬ d₀ ∣ q)) := by
    rcases hd₀_cases with hd1 | ⟨hd₀_nz, χ₀, hp₀_prim, hχ₀_ne1, hχ₀_sq, β₀, hβ_lo, hβ_hi, hβ_zero⟩
    · exact ⟨1, Or.inl rfl, fun _ _ => Or.inl hd1⟩
    · letI : NeZero d₀ := hd₀_nz
      obtain ⟨p₀, hp_prime, hp_dvd, hp_ge⟩ :=
        h3X d₀ χ₀ hp₀_prim hχ₀_ne1 hχ₀_sq ⟨β₀, hβ_lo, hβ_hi, hβ_zero⟩
      refine ⟨p₀, Or.inr ⟨hp_prime, hp_ge⟩, fun q hnot => Or.inr ?_⟩
      intro hd_q
      exact hnot hp_prime (dvd_trans hp_dvd hd_q)
  obtain ⟨p₀, hp₀_cond, hp₀_avoid⟩ := hp₀_ex
  refine ⟨p₀, hp₀_cond, ?_⟩
  intro q hq1 hq_exp hp₀_q a hcop y hy_lo hy_hi
  set u : ℝ := Real.sqrt (Real.log (X : ℝ))
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by linarith)
  have hu2 : u ^ 2 = Real.log (X : ℝ) := Real.sq_sqrt (by linarith)
  have hq_exp1 : (q : ℝ) ≤ Real.exp (c₁ * u) :=
    hq_exp.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc₀_le_c₁ hu_pos.le))
  have hy_ge16 : 16 ≤ y := hX20_16.trans hy_lo
  have hy_pos : 0 < y := by linarith
  set n : ℕ := ⌊y⌋₊
  have hn_le_y : (n : ℝ) ≤ y := Nat.floor_le hy_pos.le
  have hy_lt_n1 : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  have hn_ge_half_y : y / 2 ≤ (n : ℝ) := by linarith
  have hn_ge_X20 : (X : ℝ) ^ (1 / 20 : ℝ) / 2 ≤ (n : ℝ) := by
    have := div_le_div_of_nonneg_right hy_lo (by norm_num : (0 : ℝ) ≤ 2)
    linarith
  have hn_ge2R : (2 : ℝ) ≤ (n : ℝ) := by linarith
  have hn_ge1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  have hn_le_3X : n ≤ 3 * X := by
    have hy3 : y ≤ ((3 * X : ℕ) : ℝ) := by push_cast; exact hy_hi
    exact Nat.floor_le_of_le hy3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hLP_n := hLP q hq1 hq_exp1 (hp₀_avoid q hp₀_q) a hcop n hn_ge_X20 hn_le_3X
  have hθ_ψ := ap_theta_sub_psi_abs_le n q a hn_ge1
  have hPNT_n := h2_all (n : ℝ) hn_ge2R
  have hφ_ge1 : (1 : ℝ) ≤ (q.totient : ℝ) := by
    exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < q))
  have hφ_pos : (0 : ℝ) < (q.totient : ℝ) := by linarith
  -- Bound log n from below by (1 / 25) * u ^ 2 and from above by 2 * u ^ 2
  have hn_ge_X25 : (X : ℝ) ^ (1 / 25 : ℝ) ≤ (n : ℝ) := by
    have hsplit_pow : (X : ℝ) ^ (1 / 20 : ℝ) = (X : ℝ) ^ (1 / 100 : ℝ) * (X : ℝ) ^ (1 / 25 : ℝ) := by
      rw [← Real.rpow_add hXpos]
      norm_num
    have h2mul : 2 * (X : ℝ) ^ (1 / 25 : ℝ) ≤ (X : ℝ) ^ (1 / 20 : ℝ) := by
      rw [hsplit_pow]
      exact mul_le_mul_of_nonneg_right hX100_2 (Real.rpow_nonneg hXpos.le _)
    linarith
  have hlogn_ge : (1 / 25 : ℝ) * u ^ 2 ≤ Real.log (n : ℝ) := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hn_ge_X25
    rw [Real.log_rpow hXpos, ← hu2] at h1
    linarith
  have hlogn_le : Real.log (n : ℝ) ≤ 2 * u ^ 2 := by
    have hn_le_3XR : (n : ℝ) ≤ 3 * (X : ℝ) := hn_le_y.trans hy_hi
    have h1 := Real.log_le_log hn_pos hn_le_3XR
    rw [Real.log_mul (by norm_num) hXpos.ne', ← hu2] at h1
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    linarith
  have hsqrtn_log : (1 / 5 : ℝ) * u ≤ Real.sqrt (Real.log (n : ℝ)) := by
    apply Real.le_sqrt_of_sq_le
    nlinarith
  -- Term 1: 2 * sqrt n * log n + 1 <= (1 / 4) * y * exp(-c₀ * u)
  have hterm1 : 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) + 1 ≤
      (1 / 4 : ℝ) * y * Real.exp (-c₀ * u) := by
    have hneg : Real.exp (-(1 / 40 : ℝ) * u ^ 2) = (Real.exp ((1 / 40 : ℝ) * u ^ 2))⁻¹ := by
      rw [← Real.exp_neg]
      congr 1
      ring
    have hsqrtn_le : Real.sqrt (n : ℝ) ≤ y * Real.exp (-(1 / 40 : ℝ) * u ^ 2) := by
      have hsq_y : Real.sqrt (n : ℝ) ≤ Real.sqrt y := Real.sqrt_le_sqrt hn_le_y
      have hsq_self : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy_pos.le
      have hy_sqrt_ge : Real.exp ((1 / 40 : ℝ) * u ^ 2) ≤ Real.sqrt y := by
        have h1 : (X : ℝ) ^ (1 / 40 : ℝ) ≤ Real.sqrt y := by
          rw [Real.sqrt_eq_rpow]
          have := Real.rpow_le_rpow (by positivity) hy_lo (by norm_num : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_mul hXpos.le] at this
          norm_num at this
          exact this
        rwa [Real.rpow_def_of_pos hXpos, ← hu2, mul_comm] at h1
      have hmul : Real.sqrt y * Real.exp ((1 / 40 : ℝ) * u ^ 2) ≤ y := by
        calc Real.sqrt y * Real.exp ((1 / 40 : ℝ) * u ^ 2)
            ≤ Real.sqrt y * Real.sqrt y := mul_le_mul_of_nonneg_left hy_sqrt_ge (Real.sqrt_nonneg y)
          _ = y := hsq_self
      have hdiv : Real.sqrt y ≤ y * Real.exp (-(1 / 40 : ℝ) * u ^ 2) := by
        rw [hneg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
        exact hmul
      exact hsq_y.trans hdiv
    have h1_le : (1 : ℝ) ≤ y * Real.exp (-(1 / 40 : ℝ) * u ^ 2) := by
      have h1 : Real.exp ((1 / 40 : ℝ) * u ^ 2) ≤ y := by
        have h2 : (X : ℝ) ^ (1 / 40 : ℝ) ≤ (X : ℝ) ^ (1 / 20 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X)) (by norm_num)
        have h3 := h2.trans hy_lo
        rwa [Real.rpow_def_of_pos hXpos, ← hu2, mul_comm] at h3
      rw [hneg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith
    have hexp_dom : Real.exp (-(1 / 40 : ℝ) * u ^ 2) ≤
        Real.exp (-c₀ * u) * Real.exp (-c₀ * u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hu_big hu_pos.le, hu_pos, hc₀_pos]
    have hpoly_le : (4 * u ^ 2 + 1) * Real.exp (-c₀ * u) ≤ 1 / 4 := by
      have hu1 : 1 ≤ u ^ 2 := by nlinarith [hu_big, hc₀_pos]
      have h20 : 4 * (4 * u ^ 2 + 1) ≤ 20 * u ^ 2 := by linarith
      have habs : 4 * (4 * u ^ 2 + 1) ≤ Real.exp (c₀ * u) := h20.trans hpoly_abs
      have hmul := mul_le_mul_of_nonneg_right habs (Real.exp_pos (-c₀ * u)).le
      rw [← Real.exp_add] at hmul
      have hz : c₀ * u + -c₀ * u = 0 := by ring
      rw [hz, Real.exp_zero] at hmul
      linarith
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    calc 2 * Real.sqrt (n : ℝ) * Real.log (n : ℝ) + 1
        ≤ 2 * (y * Real.exp (-(1 / 40 : ℝ) * u ^ 2)) * (2 * u ^ 2) +
            y * Real.exp (-(1 / 40 : ℝ) * u ^ 2) := by
          have hm1 : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
              (y * Real.exp (-(1 / 40 : ℝ) * u ^ 2)) * (2 * u ^ 2) :=
            mul_le_mul hsqrtn_le hlogn_le hlogn_nn (by positivity)
          linarith
      _ = y * (4 * u ^ 2 + 1) * Real.exp (-(1 / 40 : ℝ) * u ^ 2) := by ring
      _ ≤ y * (4 * u ^ 2 + 1) * (Real.exp (-c₀ * u) * Real.exp (-c₀ * u)) :=
          mul_le_mul_of_nonneg_left hexp_dom (by positivity)
      _ = y * ((4 * u ^ 2 + 1) * Real.exp (-c₀ * u)) * Real.exp (-c₀ * u) := by ring
      _ ≤ y * (1 / 4 : ℝ) * Real.exp (-c₀ * u) := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpoly_le hy_pos.le) (Real.exp_pos (-c₀ * u)).le
          linarith
      _ = (1 / 4 : ℝ) * y * Real.exp (-c₀ * u) := by ring
  -- Term 2: 2 * n * exp(-c₂ * u) <= (1 / 4) * y * exp(-c₀ * u)
  have hterm2 : 2 * (n : ℝ) * Real.exp (-c₂ * u) ≤
      (1 / 4 : ℝ) * y * Real.exp (-c₀ * u) := by
    have hexp2 : Real.exp (-c₂ * u) ≤ Real.exp (-c₀ * u) * Real.exp (-c₀ * u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith
    have h8 : 8 ≤ Real.exp (c₀ * u) := (le_max_left _ _).trans hexp_big
    have h2e : 2 * Real.exp (-c₀ * u) ≤ 1 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right h8 (Real.exp_pos (-c₀ * u)).le
      rw [← Real.exp_add, show c₀ * u + -c₀ * u = 0 by ring, Real.exp_zero] at hmul
      linarith
    calc 2 * (n : ℝ) * Real.exp (-c₂ * u)
        ≤ 2 * y * (Real.exp (-c₀ * u) * Real.exp (-c₀ * u)) :=
          mul_le_mul (by linarith) hexp2 (Real.exp_pos _).le (by positivity)
      _ = y * (2 * Real.exp (-c₀ * u)) * Real.exp (-c₀ * u) := by ring
      _ ≤ y * (1 / 4 : ℝ) * Real.exp (-c₀ * u) := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h2e hy_pos.le) (Real.exp_pos (-c₀ * u)).le
          linarith
      _ = (1 / 4 : ℝ) * y * Real.exp (-c₀ * u) := by ring
  -- Term 3: |psi(n) - n| / phi(q) <= (1 / 4) * y * exp(-c₀ * u)
  have hterm3 : |Chebyshev.psi (n : ℝ) - (n : ℝ)| / (q.totient : ℝ) ≤
      (1 / 4 : ℝ) * y * Real.exp (-c₀ * u) := by
    have hdiv1 : |Chebyshev.psi (n : ℝ) - (n : ℝ)| / (q.totient : ℝ) ≤
        |Chebyshev.psi (n : ℝ) - (n : ℝ)| :=
      div_le_self (abs_nonneg _) hφ_ge1
    have hexp_p : Real.exp (-c_p * Real.sqrt (Real.log (n : ℝ))) ≤
        Real.exp (-c₀ * u) * Real.exp (-c₀ * u) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : 20 * c₀ * ((1 / 5 : ℝ) * u) ≤ c_p * Real.sqrt (Real.log (n : ℝ)) :=
        mul_le_mul h20c₀_le_cp hsqrtn_log (by positivity) hc_p_pos.le
      have hcu : 0 < c₀ * u := mul_pos hc₀_pos hu_pos
      nlinarith [h1, hcu]
    have h4C : 4 * C_p ≤ Real.exp (c₀ * u) := (le_max_right _ _).trans hexp_big
    have hCe : C_p * Real.exp (-c₀ * u) ≤ 1 / 4 := by
      have hmul := mul_le_mul_of_nonneg_right h4C (Real.exp_pos (-c₀ * u)).le
      rw [← Real.exp_add, show c₀ * u + -c₀ * u = 0 by ring, Real.exp_zero] at hmul
      linarith
    calc |Chebyshev.psi (n : ℝ) - (n : ℝ)| / (q.totient : ℝ)
        ≤ C_p * (n : ℝ) * Real.exp (-c_p * Real.sqrt (Real.log (n : ℝ))) :=
          hdiv1.trans hPNT_n
      _ ≤ C_p * y * (Real.exp (-c₀ * u) * Real.exp (-c₀ * u)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn_le_y hC_p_pos.le) hexp_p
            (Real.exp_pos _).le (by positivity)
      _ = y * (C_p * Real.exp (-c₀ * u)) * Real.exp (-c₀ * u) := by ring
      _ ≤ y * (1 / 4 : ℝ) * Real.exp (-c₀ * u) := by
          have := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hCe hy_pos.le) (Real.exp_pos (-c₀ * u)).le
          linarith
      _ = (1 / 4 : ℝ) * y * Real.exp (-c₀ * u) := by ring
  -- Term 4: |(n - y) / phi(q)| <= 1
  have hterm4 : |((n : ℝ) - y) / (q.totient : ℝ)| ≤ 1 := by
    rw [abs_div, abs_of_pos hφ_pos]
    have hny : |(n : ℝ) - y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact (div_le_self (abs_nonneg _) hφ_ge1).trans hny
  -- Combine all four pieces by triangle inequality
  set S_θ := ∑ p ∈ (Finset.Iic n).filter (fun p => p.Prime ∧ p % q = a % q), Real.log (p : ℝ)
  set S_ψ := ∑ k ∈ (Finset.Icc 1 n).filter (fun k => k % q = a % q),
    ArithmeticFunction.vonMangoldt k
  have hdecomp : S_θ - y / (q.totient : ℝ) =
      (S_θ - S_ψ) + (S_ψ - Chebyshev.psi (n : ℝ) / (q.totient : ℝ)) +
      ((Chebyshev.psi (n : ℝ) - (n : ℝ)) / (q.totient : ℝ)) +
      (((n : ℝ) - y) / (q.totient : ℝ)) := by
    field_simp [hφ_pos.ne']
    ring
  have h3_eq : |((Chebyshev.psi (n : ℝ) - (n : ℝ)) / (q.totient : ℝ))| =
      |Chebyshev.psi (n : ℝ) - (n : ℝ)| / (q.totient : ℝ) := by
    rw [abs_div, abs_of_pos hφ_pos]
  have htri1 := abs_add_le
    ((S_θ - S_ψ) + (S_ψ - Chebyshev.psi (n : ℝ) / (q.totient : ℝ)) +
      ((Chebyshev.psi (n : ℝ) - (n : ℝ)) / (q.totient : ℝ)))
    (((n : ℝ) - y) / (q.totient : ℝ))
  have htri2 := abs_add_le
    ((S_θ - S_ψ) + (S_ψ - Chebyshev.psi (n : ℝ) / (q.totient : ℝ)))
    ((Chebyshev.psi (n : ℝ) - (n : ℝ)) / (q.totient : ℝ))
  have htri3 := abs_add_le
    (S_θ - S_ψ) (S_ψ - Chebyshev.psi (n : ℝ) / (q.totient : ℝ))
  rw [hdecomp]
  rw [h3_eq] at htri2
  have hpos_quarter : 0 ≤ (1 / 4 : ℝ) * y * Real.exp (-c₀ * u) := by positivity
  linarith

end OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R2_H1_R1_H1_R2
