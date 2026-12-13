import OMAStatements.S_mo_231577
import Mathlib

open Polynomial Filter Topology in
theorem OMA.aux231577 (c₁ c₄ K : ℝ) (hc₁ : 0 < c₁) :
    ∃ n : ℕ, 0 < n ∧ (4 * (5/6:ℝ)^n) ^ c₁ * K * (n:ℝ) ^ c₄ < 1/4 := by
  set r : ℝ := (5/6:ℝ) ^ c₁ with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hc₁
  set b : ℝ := - Real.log r
  have hb : 0 < b := by
    have := Real.log_neg hr0 hr1
    simp only [b]; linarith
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero c₄ b hb).comp
    tendsto_natCast_atTop_atTop
  have ht2 : Tendsto (fun n : ℕ => (4:ℝ) ^ c₁ * K * (((n:ℝ) ^ c₄ * Real.exp (-b * n)))) atTop
      (𝓝 ((4:ℝ) ^ c₁ * K * 0)) := ht.const_mul _
  rw [mul_zero] at ht2
  have hev := (ht2.eventually (gt_mem_nhds (show (0:ℝ) < 1/4 by norm_num)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  refine ⟨max N 1, by omega, ?_⟩
  have h := hN (max N 1) (le_max_left _ _)
  have heq : (4 * (5/6:ℝ)^(max N 1)) ^ c₁ = (4:ℝ) ^ c₁ * Real.exp (-b * ((max N 1 : ℕ):ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    have : -b * ((max N 1 : ℕ):ℝ) = ((max N 1 : ℕ):ℝ) * Real.log r := by simp only [b]; ring
    rw [this, Real.exp_nat_mul, Real.exp_log hr0, hr, Real.rpow_pow_comm (by norm_num)]
  rw [heq]
  calc (4:ℝ) ^ c₁ * Real.exp (-b * ((max N 1 : ℕ):ℝ)) * K * ((max N 1 : ℕ):ℝ) ^ c₄
      = (4:ℝ) ^ c₁ * K * ((((max N 1 : ℕ):ℝ) ^ c₄ * Real.exp (-b * ((max N 1 : ℕ):ℝ)))) := by ring
    _ < 1/4 := h

open Polynomial in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231577.main) := by
  rintro ⟨c₁, c₂, c₃, c₄, hc₁, h⟩
  obtain ⟨n, hn1, hsmall⟩ := OMA.aux231577 c₁ c₄ ((1/4:ℝ) ^ c₂ * (7/4:ℝ) ^ c₃) hc₁
  set η : ℝ := (2/3:ℝ)^n / 4 with hη
  have hη0 : 0 < η := by positivity
  have hηD : η * (3/2:ℝ)^n = 1/4 := by
    rw [hη, div_mul_eq_mul_div, ← mul_pow]; norm_num
  set p : ℂ[X] := (X - C (1/2:ℂ))^n with hp
  set D : ℂ[X] := (X + C (1/2:ℂ))^n with hD
  set q : ℂ[X] := C 1 + C (1/2:ℂ) * X^n with hq
  set qh : ℂ[X] := q + C (η:ℂ) * D with hqh
  have epz : ∀ z : ℂ, p.eval z = (z - 1/2)^n := by intro z; simp [hp]
  have eDz : ∀ z : ℂ, D.eval z = (z + 1/2)^n := by intro z; simp [hD]
  have eqz : ∀ z : ℂ, q.eval z = 1 + 1/2 * z^n := by intro z; simp [hq]
  have eqhz : ∀ z : ℂ, qh.eval z = 1 + 1/2 * z^n + η * (z + 1/2)^n := by
    intro z; simp [hqh, hq, hD]
  have hpm : p.Monic := (monic_X_sub_C _).pow n
  have hpd : p.natDegree = n := by simp [hp]
  have hDm : D.Monic := (monic_X_add_C _).pow n
  have hDd : D.natDegree = n := by simp [hD]
  have hqle : q.natDegree ≤ n := by
    rw [hq]
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  have hqc : q.coeff n = 1/2 := by
    rw [hq, coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]; simp; omega
  have hqd : q.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero hqle; rw [hqc]; norm_num
  have hqhd : qh.natDegree = n := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · rw [hqh]
      refine (natDegree_add_le _ _).trans (max_le hqle ?_)
      exact (natDegree_C_mul_le _ _).trans hDd.le
    · rw [hqh, coeff_add, coeff_C_mul, hqc]
      have : D.coeff n = 1 := by rw [← hDd]; exact hDm
      rw [this]
      intro h0
      have := congrArg Complex.re h0
      simp at this
      linarith
  -- norm facts on the circle
  have hzn : ∀ z : ℂ, ‖z‖ = 1 → ‖z^n‖ = 1 := by intro z hz; rw [norm_pow, hz, one_pow]
  have hqlo : ∀ z : ℂ, ‖z‖ = 1 → 1/2 ≤ ‖q.eval z‖ := by
    intro z hz; rw [eqz]
    have h1 := norm_sub_norm_le (1:ℂ) (-(1/2 * z^n))
    rw [norm_neg, norm_mul, hzn z hz] at h1
    simp only [sub_neg_eq_add] at h1
    norm_num at h1 ⊢; linarith
  have hqhi : ∀ z : ℂ, ‖z‖ = 1 → ‖q.eval z‖ ≤ 3/2 := by
    intro z hz; rw [eqz]
    have h1 := norm_add_le (1:ℂ) (1/2 * z^n)
    rw [norm_mul, hzn z hz] at h1
    norm_num at h1 ⊢; linarith
  have hDb : ∀ z : ℂ, ‖z‖ = 1 → ‖(η:ℂ) * (z + 1/2)^n‖ ≤ 1/4 := by
    intro z hz
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hη0.le, ← hηD]
    gcongr
    have := norm_add_le z (1/2:ℂ)
    rw [hz] at this; norm_num at this ⊢; linarith
  have hqhlo : ∀ z : ℂ, ‖z‖ = 1 → 1/4 ≤ ‖qh.eval z‖ := by
    intro z hz
    rw [eqhz]
    have h1 := norm_sub_norm_le (1 + 1/2 * z^n) (-((η:ℂ) * (z + 1/2)^n))
    rw [norm_neg, sub_neg_eq_add] at h1
    have h2 := hqlo z hz; rw [eqz] at h2
    have h3 := hDb z hz
    linarith
  have hqhhi : ∀ z : ℂ, ‖z‖ = 1 → ‖qh.eval z‖ ≤ 7/4 := by
    intro z hz
    rw [eqhz]
    have h1 := norm_add_le (1 + 1/2 * z^n) ((η:ℂ) * (z + 1/2)^n)
    have h2 := hqhi z hz; rw [eqz] at h2
    have h3 := hDb z hz
    linarith
  have key := h n (4 * (5/6:ℝ)^n) (1/4) (7/4) hn1 (by positivity) (by norm_num) (by norm_num)
    p q p qh hpd hqd hpd hqhd hpm hpm
    (by
      intro z hz
      have hz' : (z - 1/2)^n = 0 := by rw [← epz]; exact hz
      have := pow_eq_zero_iff (n := n) (by omega) |>.1 hz'
      rw [sub_eq_zero.1 this]; norm_num)
    (by
      intro z hz
      have h0 : 1 + 1/2 * z^n = 0 := by rw [← eqz]; exact hz
      have h1 : z^n = -2 := by linear_combination 2 * h0
      have h2 : ‖z‖^n = 2 := by rw [← norm_pow, h1]; norm_num
      by_contra hle
      rw [not_lt] at hle
      have : ‖z‖^n ≤ 1 := pow_le_one₀ (norm_nonneg _) hle
      linarith)
    (fun z hz => ⟨(by linarith [hqlo z hz]), (by linarith [hqhi z hz])⟩)
    (fun z hz => ⟨hqhlo z hz, hqhhi z hz⟩)
    (by
      intro z hz
      have hq0 : q.eval z ≠ 0 := by
        intro h0; have := hqlo z hz; rw [h0, norm_zero] at this; norm_num at this
      have hqh0 : qh.eval z ≠ 0 := by
        intro h0; have := hqhlo z hz; rw [h0, norm_zero] at this; norm_num at this
      have hdiff : p.eval z / q.eval z - p.eval z / qh.eval z
          = (η:ℂ) * ((z - 1/2) * (z + 1/2))^n / (q.eval z * qh.eval z) := by
        rw [div_sub_div _ _ hq0 hqh0, mul_pow]
        congr 1
        rw [epz, eqhz, eqz]; ring
      rw [hdiff, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hη0.le]
      have hzz : ‖(z - 1/2) * (z + 1/2)‖ ≤ 5/4 := by
        have : (z - 1/2) * (z + 1/2) = z^2 + (-(1/4)) := by ring
        rw [this]
        refine (norm_add_le _ _).trans ?_
        rw [norm_pow, hz, norm_neg]; norm_num
      have hden : 1/8 ≤ ‖q.eval z‖ * ‖qh.eval z‖ := by
        have := hqlo z hz; have := hqhlo z hz
        nlinarith
      rw [div_lt_iff₀ (by linarith)]
      calc η * ‖(z - 1/2) * (z + 1/2)‖ ^ n ≤ η * (5/4:ℝ)^n := by gcongr
        _ < 4 * (5/6:ℝ)^n * (1/8) := by
          rw [hη, show (5/6:ℝ) = 2/3 * (5/4) by norm_num, mul_pow]
          have : 0 < (2/3:ℝ)^n * (5/4:ℝ)^n := by positivity
          nlinarith
        _ ≤ 4 * (5/6:ℝ)^n * (‖q.eval z‖ * ‖qh.eval z‖) := by gcongr)
    1 (by simp)
  have hval : ‖q.eval 1 - qh.eval 1‖ = 1/4 := by
    rw [eqz, eqhz, ← hηD]
    have : (1 + 1/2 * (1:ℂ)^n) - (1 + 1/2 * (1:ℂ)^n + (η:ℂ) * (1 + 1/2)^n)
        = -((η * (3/2:ℝ)^n : ℝ) : ℂ) := by push_cast; ring
    rw [this, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hval] at key
  have : (4 * (5/6:ℝ)^n) ^ c₁ * (1/4:ℝ) ^ c₂ * (7/4:ℝ) ^ c₃ * (n:ℝ) ^ c₄
      = (4 * (5/6:ℝ)^n) ^ c₁ * ((1/4:ℝ) ^ c₂ * (7/4:ℝ) ^ c₃) * (n:ℝ) ^ c₄ := by ring
  linarith
