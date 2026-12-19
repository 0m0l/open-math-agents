import OMAStatements.S_mo_477841
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Linarith

open OMA.S_mo_477841 Filter Topology

private lemma pochhammer_half_mul (n : ℕ) :
    pochhammer (1 / 2 : ℂ) n * (n.factorial : ℂ) * (4 : ℂ) ^ n = ((2 * n).factorial : ℂ) := by
  induction n with
  | zero =>
    simp [pochhammer]
  | succ n ih =>
    rw [pochhammer, Finset.prod_range_succ, ← pochhammer]
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h2, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, pow_succ]
    push_cast
    calc
      pochhammer (1 / 2) n * (1 / 2 + (n : ℂ)) * (((n : ℂ) + 1) * (n.factorial : ℂ)) *
          ((4 : ℂ) ^ n * 4)
        = (pochhammer (1 / 2) n * (n.factorial : ℂ) * (4 : ℂ) ^ n) *
            ((1 / 2 + (n : ℂ)) * ((n : ℂ) + 1) * 4) := by ring
      _ = ((2 * n).factorial : ℂ) * ((1 / 2 + (n : ℂ)) * ((n : ℂ) + 1) * 4) := by rw [ih]
      _ = (2 * (n : ℂ) + 1 + 1) * ((2 * (n : ℂ) + 1) * ((2 * n).factorial : ℂ)) := by ring

private lemma pochhammer_half_mul_ne_zero (n : ℕ) :
    pochhammer (1 / 2 : ℂ) n * (n.factorial : ℂ) ≠ 0 := by
  intro h
  have h1 := pochhammer_half_mul n
  rw [h, zero_mul] at h1
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n)) h1.symm

private lemma pochhammer_div_pow (a : ℂ) (ha : a ≠ 0) (n : ℕ) :
    pochhammer a n / a ^ n = ∏ j ∈ Finset.range n, (1 + (j : ℂ) / a) := by
  have hpow : a ^ n = ∏ _j ∈ Finset.range n, a := by simp
  rw [pochhammer, hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [add_div, div_self ha]

private lemma prod_one_add_range (n : ℕ) :
    ∏ j ∈ Finset.range n, (1 + (j : ℝ)) = (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma term0_eq (w : ℂ) (n : ℕ) :
    (-w ^ 2 / 4) ^ n / (pochhammer (1 / 2) n * (n.factorial : ℂ)) =
      (-1) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℂ) := by
  have hne : pochhammer (1 / 2 : ℂ) n * (n.factorial : ℂ) ≠ 0 := pochhammer_half_mul_ne_zero n
  have h4 : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hf : ((2 * n).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * n))
  rw [← pochhammer_half_mul n, div_pow, neg_eq_neg_one_mul, mul_pow, ← pow_mul]
  field_simp [hne, h4]

private lemma term1_eq (w a : ℂ) (ha : a ≠ 0) (n : ℕ) :
    pochhammer a n / (pochhammer (1 / 2) n * (n.factorial : ℂ)) * (-w ^ 2 / (4 * a)) ^ n =
      (∏ j ∈ Finset.range n, (1 + (j : ℂ) / a)) *
        ((-1) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℂ)) := by
  have h1 : (-w ^ 2 / (4 * a)) ^ n = (-w ^ 2 / 4) ^ n / a ^ n := by
    rw [div_mul_eq_div_div, div_pow]
  rw [h1, ← pochhammer_div_pow a ha n, ← term0_eq w n]
  have hne : pochhammer (1 / 2 : ℂ) n * (n.factorial : ℂ) ≠ 0 := pochhammer_half_mul_ne_zero n
  have ha' : a ^ n ≠ 0 := pow_ne_zero n ha
  field_simp [hne, ha']

private lemma factorial_sq_le (n : ℕ) : n.factorial * n.factorial ≤ (2 * n).factorial := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    have hmul : (k + 1) * (k + 1) ≤ (2 * k + 1 + 1) * (2 * k + 1) := by nlinarith
    calc
      (k + 1) * k.factorial * ((k + 1) * k.factorial)
        = (k + 1) * (k + 1) * (k.factorial * k.factorial) := by ring
      _ ≤ (2 * k + 1 + 1) * (2 * k + 1) * (2 * k).factorial := Nat.mul_le_mul hmul ih
      _ = (2 * k + 1 + 1) * ((2 * k + 1) * (2 * k).factorial) := by ring

theorem OMA.solution : type_of% @OMA.S_mo_477841.main := by
  intro w
  refine ⟨?_, ?_⟩
  · rw [hyp0F1, Complex.cos_eq_tsum]
    congr 1
    ext n
    exact term0_eq w n
  · rw [Complex.cos_eq_tsum]
    have h_sum : Summable (fun n : ℕ => (‖w‖ ^ 2) ^ n / (n.factorial : ℝ)) :=
      Real.summable_pow_div_factorial (‖w‖ ^ 2)
    have h_ev1 : ∀ᶠ a : ℂ in cocompact ℂ, (1 : ℝ) ≤ ‖a‖ :=
      tendsto_norm_cocompact_atTop.eventually_ge_atTop 1
    have h_inv : Tendsto (fun a : ℂ => a⁻¹) (cocompact ℂ) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <| by
        simpa [Function.comp_def, norm_inv] using
          tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
    have h_pt : ∀ n : ℕ,
        Tendsto (fun a : ℂ =>
            pochhammer a n / (pochhammer (1 / 2) n * (n.factorial : ℂ)) * (-w ^ 2 / (4 * a)) ^ n)
          (cocompact ℂ) (𝓝 ((-1) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℂ))) := by
      intro n
      have hprod :
          Tendsto (fun a : ℂ => ∏ j ∈ Finset.range n, (1 + (j : ℂ) / a))
            (cocompact ℂ) (𝓝 1) := by
        have h_each : ∀ j ∈ Finset.range n,
            Tendsto (fun a : ℂ => (1 : ℂ) + (j : ℂ) / a) (cocompact ℂ) (𝓝 1) := by
          intro j _
          have hdiv : Tendsto (fun a : ℂ => (j : ℂ) * a⁻¹) (cocompact ℂ) (𝓝 0) := by
            simpa using tendsto_const_nhds.mul h_inv
          simpa [div_eq_mul_inv] using tendsto_const_nhds.add hdiv
        simpa using tendsto_finsetProd (Finset.range n) h_each
      have hmul :
          Tendsto (fun a : ℂ =>
              (∏ j ∈ Finset.range n, (1 + (j : ℂ) / a)) *
                ((-1) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℂ)))
            (cocompact ℂ) (𝓝 ((-1) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℂ))) := by
        simpa using hprod.mul tendsto_const_nhds
      refine hmul.congr' ?_
      filter_upwards [h_ev1] with a ha
      have ha0 : a ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at ha
        linarith
      exact (term1_eq w a ha0 n).symm
    have h_bound :
        ∀ᶠ a : ℂ in cocompact ℂ, ∀ n : ℕ,
          ‖pochhammer a n / (pochhammer (1 / 2) n * (n.factorial : ℂ)) * (-w ^ 2 / (4 * a)) ^ n‖ ≤
            (‖w‖ ^ 2) ^ n / (n.factorial : ℝ) := by
      filter_upwards [h_ev1] with a ha n
      have ha0 : a ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at ha
        linarith
      rw [term1_eq w a ha0 n, norm_mul, norm_prod]
      have hprod_le :
          ∏ j ∈ Finset.range n, ‖(1 : ℂ) + (j : ℂ) / a‖ ≤ (n.factorial : ℝ) := by
        calc
          ∏ j ∈ Finset.range n, ‖(1 : ℂ) + (j : ℂ) / a‖
            ≤ ∏ j ∈ Finset.range n, (1 + (j : ℝ)) := by
              refine Finset.prod_le_prod (fun j _ => norm_nonneg _) fun j _ => ?_
              calc
                ‖(1 : ℂ) + (j : ℂ) / a‖ ≤ ‖(1 : ℂ)‖ + ‖(j : ℂ) / a‖ := norm_add_le _ _
                _ = 1 + (j : ℝ) / ‖a‖ := by simp
                _ ≤ 1 + (j : ℝ) := by
                  gcongr
                  exact div_le_self (Nat.cast_nonneg j) ha
          _ = (n.factorial : ℝ) := prod_one_add_range n
      have hterm_norm :
          ‖(-1 : ℂ) ^ n * w ^ (2 * n) / ((2 * n).factorial : ℂ)‖ =
            (‖w‖ ^ 2) ^ n / ((2 * n).factorial : ℝ) := by
        rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
          Complex.norm_natCast, pow_mul]
      rw [hterm_norm]
      have hfac_nat : n.factorial * n.factorial ≤ (2 * n).factorial := factorial_sq_le n
      have hfac_real : (n.factorial : ℝ) * (n.factorial : ℝ) ≤ ((2 * n).factorial : ℝ) := by
        exact_mod_cast hfac_nat
      have hfn_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hf2n_pos : (0 : ℝ) < ((2 * n).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (2 * n))
      calc
        (∏ j ∈ Finset.range n, ‖(1 : ℂ) + (j : ℂ) / a‖) *
            ((‖w‖ ^ 2) ^ n / ((2 * n).factorial : ℝ))
          ≤ (n.factorial : ℝ) * ((‖w‖ ^ 2) ^ n / ((2 * n).factorial : ℝ)) := by
            gcongr
        _ ≤ (‖w‖ ^ 2) ^ n / (n.factorial : ℝ) := by
            rw [mul_div_assoc', div_le_div_iff₀ hf2n_pos hfn_pos]
            have hw_nonneg : 0 ≤ (‖w‖ ^ 2) ^ n := by positivity
            calc
              (n.factorial : ℝ) * (‖w‖ ^ 2) ^ n * (n.factorial : ℝ)
                = (‖w‖ ^ 2) ^ n * ((n.factorial : ℝ) * (n.factorial : ℝ)) := by ring
              _ ≤ (‖w‖ ^ 2) ^ n * ((2 * n).factorial : ℝ) := by gcongr
    exact tendsto_tsum_of_dominated_convergence h_sum h_pt h_bound
