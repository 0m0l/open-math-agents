import OMAStatements.S_mo_402335
import Mathlib

open Filter Topology Finset BigOperators
open OMA.S_mo_402335

private lemma inv_one_sub_le_exp_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (1 - x)⁻¹ ≤ Real.exp (2 * x) := by
  have h1mx : 0 < 1 - x := by linarith
  have hstep : 1 ≤ Real.exp (2 * x) * (1 - x) := by
    have h := Real.add_one_le_exp (2 * x)
    nlinarith
  rw [inv_eq_one_div, div_le_iff₀ h1mx]
  exact hstep

theorem OMA.solution : type_of% @OMA.S_mo_402335.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Strict hierarchy: (log q)^A = o(xiannanLiBound C q) and xiannanLiBound C q = o(q^eps)
    intro A C ε hA hC hε
    constructor
    · -- (log q)^A / exp(C * (log q)^(1/2) * (log log q)^(1/4)) -> 0
      have hlog_div : Tendsto (fun u : ℝ ↦ Real.log u / u ^ ((1 : ℝ) / 2)) atTop (nhds 0) :=
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero
      have hsmall : ∀ᶠ u : ℝ in atTop, A * (Real.log u / u ^ ((1 : ℝ) / 2)) ≤ C / 2 := by
        have hlim : Tendsto (fun u : ℝ ↦ A * (Real.log u / u ^ ((1 : ℝ) / 2))) atTop (nhds 0) := by
          simpa only [mul_zero] using hlog_div.const_mul A
        exact hlim.eventually (Iic_mem_nhds (half_pos hC))
      have harg_atBot : Tendsto
          (fun u : ℝ ↦ A * Real.log u - C * u ^ ((1 : ℝ) / 2) * (Real.log u) ^ ((1 : ℝ) / 4))
          atTop atBot := by
        have hbound : ∀ᶠ u : ℝ in atTop,
            A * Real.log u - C * u ^ ((1 : ℝ) / 2) * (Real.log u) ^ ((1 : ℝ) / 4) ≤
              -(C / 2) * u ^ ((1 : ℝ) / 2) := by
          filter_upwards [eventually_ge_atTop (Real.exp 1), hsmall] with u hu hs
          have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
          have hlu1 : 1 ≤ Real.log u := by
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
          have hlu_pos : 0 < Real.log u := lt_of_lt_of_le one_pos hlu1
          have hpow14_ge : 1 ≤ (Real.log u) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hlu1 (by norm_num)
          have hpow14_le : (Real.log u) ^ ((1 : ℝ) / 4) ≤ Real.log u := by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlu1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
          have hupow_pos : 0 < u ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hu_pos _
          have hAl : A * Real.log u ≤ (C / 2) * u ^ ((1 : ℝ) / 2) := by
            have hs' : A * Real.log u / u ^ ((1 : ℝ) / 2) ≤ C / 2 := by rw [mul_div_assoc]; exact hs
            exact (div_le_iff₀ hupow_pos).mp hs'
          have hCl : C * u ^ ((1 : ℝ) / 2) ≤ C * u ^ ((1 : ℝ) / 2) * (Real.log u) ^ ((1 : ℝ) / 4) :=
            le_mul_of_one_le_right (by positivity) hpow14_ge
          linarith
        have hneg : Tendsto (fun u : ℝ ↦ -(C / 2) * u ^ ((1 : ℝ) / 2)) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_rpow_atTop (by norm_num))
        exact tendsto_atBot_mono' atTop hbound hneg
      have hcomp := (Real.tendsto_exp_atBot.comp harg_atBot).comp Real.tendsto_log_atTop
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
      have hlog_pos : 0 < Real.log q := Real.log_pos hq
      unfold xiannanLiBound
      dsimp only [Function.comp_def]
      rw [Real.exp_sub]; congr 1; rw [Real.rpow_def_of_pos hlog_pos, mul_comm]
    · -- exp(C * (log q)^(1/2) * (log log q)^(1/4)) / q^eps -> 0
      have harg_atBot : Tendsto
          (fun u : ℝ ↦ C * u ^ ((1 : ℝ) / 2) * (Real.log u) ^ ((1 : ℝ) / 4) - ε * u)
          atTop atBot := by
        have hu14 : Tendsto (fun u : ℝ ↦ C * u ^ (-(1 : ℝ) / 4)) atTop (nhds 0) := by
          have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul C
          rw [mul_zero] at h
          exact h.congr fun u ↦ by congr 2; ring
        have hsmall : ∀ᶠ u : ℝ in atTop, C * u ^ (-(1 : ℝ) / 4) ≤ ε / 2 :=
          hu14.eventually (Iic_mem_nhds (by linarith))
        have hbound : ∀ᶠ u : ℝ in atTop,
            C * u ^ ((1 : ℝ) / 2) * (Real.log u) ^ ((1 : ℝ) / 4) - ε * u ≤ -(ε / 2) * u := by
          filter_upwards [eventually_ge_atTop (Real.exp 1), hsmall] with u hu hs
          have hu_pos : 0 < u := lt_of_lt_of_le (Real.exp_pos 1) hu
          have hlu1 : 1 ≤ Real.log u := by
            simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu
          have hlu_le : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
          have h14_le : (Real.log u) ^ ((1 : ℝ) / 4) ≤ u ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by linarith) hlu_le (by norm_num)
          have hprod : u ^ ((1 : ℝ) / 2) * (Real.log u) ^ ((1 : ℝ) / 4) ≤ u ^ ((3 : ℝ) / 4) := by
            calc u ^ ((1 : ℝ) / 2) * (Real.log u) ^ ((1 : ℝ) / 4)
                ≤ u ^ ((1 : ℝ) / 2) * u ^ ((1 : ℝ) / 4) :=
                  mul_le_mul_of_nonneg_left h14_le (Real.rpow_nonneg hu_pos.le _)
              _ = u ^ ((3 : ℝ) / 4) := by rw [← Real.rpow_add hu_pos]; norm_num
          have h34_eq : u ^ ((3 : ℝ) / 4) = u ^ (-(1 : ℝ) / 4) * u := by
            rw [show u ^ (-(1 : ℝ) / 4) * u = u ^ (-(1 : ℝ) / 4) * u ^ (1 : ℝ) by rw [Real.rpow_one],
              ← Real.rpow_add hu_pos]; norm_num
          calc C * u ^ ((1 : ℝ) / 2) * (Real.log u) ^ ((1 : ℝ) / 4) - ε * u
              = C * (u ^ ((1 : ℝ) / 2) * (Real.log u) ^ ((1 : ℝ) / 4)) - ε * u := by ring
            _ ≤ C * u ^ ((3 : ℝ) / 4) - ε * u := by nlinarith
            _ = (C * u ^ (-(1 : ℝ) / 4)) * u - ε * u := by rw [h34_eq]; ring
            _ ≤ (ε / 2) * u - ε * u := by nlinarith
            _ = -(ε / 2) * u := by ring
        have hneg : Tendsto (fun u : ℝ ↦ -(ε / 2) * u) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        exact tendsto_atBot_mono' atTop hbound hneg
      have hcomp := (Real.tendsto_exp_atBot.comp harg_atBot).comp Real.tendsto_log_atTop
      refine hcomp.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with q hq
      have hq_pos : 0 < q := by linarith
      unfold xiannanLiBound
      dsimp only [Function.comp_def]
      rw [Real.exp_sub, Real.rpow_def_of_pos hq_pos, mul_comm (Real.log q) ε]
  · -- 2. Ramanujan bound and nonvanishing
    intro α β X hα hβ
    constructor
    · unfold sym2Coeff
      calc ‖α ^ 2 + 1 + β ^ 2‖
          ≤ ‖α ^ 2 + 1‖ + ‖β ^ 2‖ := norm_add_le _ _
        _ ≤ (‖α ^ 2‖ + ‖(1 : ℂ)‖) + ‖β ^ 2‖ := by gcongr; exact norm_add_le _ _
        _ = 3 := by rw [norm_pow, norm_pow, hα, hβ]; norm_num
    · intro hX
      unfold sym2Euler
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · intro h0
        have h1 : ‖α ^ 2 * X‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
        rw [norm_mul, norm_pow, hα] at h1; simp at h1; linarith
      · intro h0
        have h1 : ‖X‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
        linarith
      · intro h0
        have h1 : ‖β ^ 2 * X‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
        rw [norm_mul, norm_pow, hβ] at h1; simp at h1; linarith
  · -- 3. Partial Ramanujan (Kim-Sarnak) bound & sharpness
    intro p θ α β s hp hθ hα hβ
    have hp_pos : 0 < p := by linarith
    have hp_gt1 : 1 < p := by linarith
    refine ⟨?_, ?_, ?_⟩
    · unfold sym2Coeff
      have hα2 : ‖α ^ 2‖ ≤ p ^ (2 * θ) := by
        rw [norm_pow]
        calc ‖α‖ ^ 2 ≤ (p ^ θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hα 2
          _ = p ^ (2 * θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; ring_nf
      have hβ2 : ‖β ^ 2‖ ≤ p ^ (2 * θ) := by
        rw [norm_pow]
        calc ‖β‖ ^ 2 ≤ (p ^ θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ 2
          _ = p ^ (2 * θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; ring_nf
      calc ‖α ^ 2 + 1 + β ^ 2‖
          ≤ ‖α ^ 2 + 1‖ + ‖β ^ 2‖ := norm_add_le _ _
        _ ≤ (‖α ^ 2‖ + ‖(1 : ℂ)‖) + ‖β ^ 2‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 2 * p ^ (2 * θ) + 1 := by rw [norm_one]; linarith
    · intro hre
      have hX_norm : ‖(p : ℂ) ^ (-s)‖ = p ^ (-s.re) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]; simp
      have hprod_lt : p ^ (2 * θ) * p ^ (-s.re) < 1 := by
        rw [← Real.rpow_add hp_pos]
        exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
      have hα2 : ‖α ^ 2‖ ≤ p ^ (2 * θ) := by
        rw [norm_pow]
        calc ‖α‖ ^ 2 ≤ (p ^ θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hα 2
          _ = p ^ (2 * θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; ring_nf
      have hβ2 : ‖β ^ 2‖ ≤ p ^ (2 * θ) := by
        rw [norm_pow]
        calc ‖β‖ ^ 2 ≤ (p ^ θ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hβ 2
          _ = p ^ (2 * θ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]; ring_nf
      unfold sym2Euler
      refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
      · intro h0
        have h1 : ‖α ^ 2 * (p : ℂ) ^ (-s)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
        rw [norm_mul, hX_norm] at h1
        have := mul_le_mul_of_nonneg_right hα2 (Real.rpow_nonneg hp_pos.le (-s.re))
        linarith
      · intro h0
        have h1 : ‖(p : ℂ) ^ (-s)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
        rw [hX_norm] at h1
        have hlt : p ^ (-s.re) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
        linarith
      · intro h0
        have h1 : ‖β ^ 2 * (p : ℂ) ^ (-s)‖ = 1 := by rw [(sub_eq_zero.mp h0).symm, norm_one]
        rw [norm_mul, hX_norm] at h1
        have := mul_le_mul_of_nonneg_right hβ2 (Real.rpow_nonneg hp_pos.le (-s.re))
        linarith
    · unfold sym2Euler
      have h1 : ((p ^ θ : ℝ) : ℂ) ^ 2 * (p : ℂ) ^ (-((2 * θ : ℝ) : ℂ)) = 1 := by
        rw [← Complex.ofReal_pow, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le,
          show -((2 * θ : ℝ) : ℂ) = ((-(2 * θ) : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow hp_pos.le, ← Complex.ofReal_mul, ← Real.rpow_add hp_pos]
        simp [mul_comm]
      rw [h1, sub_self, zero_mul, zero_mul]
  · -- 4. Uniform Ramanujan Euler-product envelope
    intro S φ hS
    have hloc : ∀ p ∈ S,
        ((1 + 1 / (p : ℝ)) ^ 2 * (1 - 1 / (p : ℝ)))⁻¹ ≤ sym2InvLocal p (φ p) ∧
        sym2InvLocal p (φ p) ≤ (1 - 1 / (p : ℝ))⁻¹ ^ 3 ∧
        (1 - 1 / (p : ℝ))⁻¹ ^ 3 ≤ Real.exp (6 * ((1 : ℝ) / (p : ℝ))) := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have h1mp_pos : 0 < 1 - 1 / (p : ℝ) := by
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        linarith
      have hcos_lo : -1 ≤ Real.cos (φ p) := Real.neg_one_le_cos (φ p)
      have hcos_hi : Real.cos (φ p) ≤ 1 := Real.cos_le_one (φ p)
      have hq_lo : (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 - 2 * Real.cos (φ p) / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by
        have h : 0 ≤ 2 * (1 - Real.cos (φ p)) / (p : ℝ) := by positivity
        nlinarith [show (1 - 1 / (p : ℝ)) ^ 2 = 1 - 2 / (p : ℝ) + 1 / (p : ℝ) ^ 2 by field_simp; ring,
          show 2 * Real.cos (φ p) / (p : ℝ) ≤ 2 / (p : ℝ) by
            rw [div_le_div_iff_of_pos_right hp_pos]; linarith]
      have hq_hi : 1 - 2 * Real.cos (φ p) / (p : ℝ) + 1 / (p : ℝ) ^ 2 ≤ (1 + 1 / (p : ℝ)) ^ 2 := by
        have hbd : -(2 * Real.cos (φ p) / (p : ℝ)) ≤ 2 / (p : ℝ) := by
          rw [← neg_div, div_le_div_iff_of_pos_right hp_pos]; linarith
        have hexp : (1 + 1 / (p : ℝ)) ^ 2 = 1 + 2 / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by field_simp; ring
        rw [hexp]; linarith
      have hq_pos : 0 < 1 - 2 * Real.cos (φ p) / (p : ℝ) + 1 / (p : ℝ) ^ 2 :=
        lt_of_lt_of_le (sq_pos_of_pos h1mp_pos) hq_lo
      refine ⟨?_, ?_, ?_⟩
      · unfold sym2InvLocal
        exact inv_anti₀ (mul_pos hq_pos h1mp_pos) (mul_le_mul_of_nonneg_right hq_hi h1mp_pos.le)
      · unfold sym2InvLocal
        rw [inv_pow]
        exact inv_anti₀ (pow_pos h1mp_pos 3) (by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_right hq_lo h1mp_pos.le)
      · have hx1 : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
        have hstep := inv_one_sub_le_exp_two_mul (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ)) hx1
        calc (1 - 1 / (p : ℝ))⁻¹ ^ 3
            ≤ (Real.exp (2 * ((1 : ℝ) / (p : ℝ)))) ^ 3 :=
              pow_le_pow_left₀ (inv_nonneg.mpr h1mp_pos.le) hstep 3
          _ = Real.exp (6 * ((1 : ℝ) / (p : ℝ))) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.prod_le_prod (fun p hp ↦ ?_) (fun p hp ↦ (hloc p hp).1)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p hp
      have : 0 < 1 - 1 / (p : ℝ) := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2; linarith
      positivity
    · refine Finset.prod_le_prod (fun p hp ↦ ?_) (fun p hp ↦ (hloc p hp).2.1)
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
      have h1mp_pos : 0 < 1 - 1 / (p : ℝ) := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2; linarith
      unfold sym2InvLocal
      have hq_pos : 0 < 1 - 2 * Real.cos (φ p) / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by
        have hcos_hi : Real.cos (φ p) ≤ 1 := Real.cos_le_one (φ p)
        have hlo : (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 - 2 * Real.cos (φ p) / (p : ℝ) + 1 / (p : ℝ) ^ 2 := by
          nlinarith [show (1 - 1 / (p : ℝ)) ^ 2 = 1 - 2 / (p : ℝ) + 1 / (p : ℝ) ^ 2 by field_simp; ring,
            show 2 * Real.cos (φ p) / (p : ℝ) ≤ 2 / (p : ℝ) by
              rw [div_le_div_iff_of_pos_right hp_pos]; linarith]
        exact lt_of_lt_of_le (sq_pos_of_pos h1mp_pos) hlo
      positivity
    · calc ∏ p ∈ S, (1 - 1 / (p : ℝ))⁻¹ ^ 3
          ≤ ∏ p ∈ S, Real.exp (6 * ((1 : ℝ) / (p : ℝ))) :=
            Finset.prod_le_prod (fun p hp ↦ by
              have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p hp
              have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
              have : 0 < 1 - 1 / (p : ℝ) := by linarith
              positivity) (fun p hp ↦ (hloc p hp).2.2)
        _ = Real.exp (∑ p ∈ S, 6 * ((1 : ℝ) / (p : ℝ))) := (Real.exp_sum _ _).symm
        _ = Real.exp (6 * ∑ p ∈ S, (1 : ℝ) / (p : ℝ)) := by rw [← Finset.mul_sum]
