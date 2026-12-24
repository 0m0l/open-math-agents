import OMAStatements.S_mo_418430
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

-- Problem: Hardy space H²(𝔻) radial Parseval identity and monotonicity (MathOverflow 418430)
-- Upstream: statements/mo-418430.lean (declaration OMA.S_mo_418430.main)
-- Credit: @yhay81

namespace OMA.P_mo_418430

open OMA.S_mo_418430

private lemma integral_exp_int_I (m : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hmI : ((m : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.2 hm) Complex.I_ne_zero
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt
          (fun t : ℝ => Complex.exp ((m : ℂ) * Complex.I * (t : ℂ)) / ((m : ℂ) * Complex.I))
          (Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) θ := by
      intro θ _
      have hlin : HasDerivAt (fun t : ℝ => (m : ℂ) * Complex.I * (t : ℂ)) ((m : ℂ) * Complex.I) θ := by
        have h1 := (Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul ((m : ℂ) * Complex.I)
        simpa using h1
      have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((m : ℂ) * Complex.I * (t : ℂ)))
          (Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ)) * ((m : ℂ) * Complex.I)) θ :=
        hlin.cexp
      have hdiv := hexp.div_const ((m : ℂ) * Complex.I)
      exact hdiv.congr_deriv (mul_div_cancel_right₀ _ hmI)
    have hint : IntervalIntegrable
        (fun t : ℝ => Complex.exp ((m : ℂ) * Complex.I * (t : ℂ))) MeasureTheory.volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have h2pi : Complex.exp ((m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : (m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
          (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h2pi]
    simp

end OMA.P_mo_418430

open OMA.S_mo_418430 OMA.P_mo_418430 in
theorem OMA.solution : type_of% @OMA.S_mo_418430.main := by
  intro N c
  have hparseval : ∀ r : ℝ,
      (1 / (2 * Real.pi)) *
          (∫ θ in (0 : ℝ)..(2 * Real.pi),
            ‖polyEval N c ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2) =
        ∑ n ∈ Finset.range N, ‖c n‖ ^ 2 * r ^ (2 * n) := by
    intro r
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    apply Complex.ofReal_injective
    have hof : (((∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖polyEval N c ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ ^ 2 : ℝ) : ℂ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((‖polyEval N c ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ) ^ 2) := by
      rw [← intervalIntegral.integral_ofReal]
      congr 1
      ext θ
      push_cast
      rfl
    have hsq : ∀ z : ℂ, ((‖z‖ : ℂ) ^ 2) = z * star z := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast
      rfl
    have hexpand : ∀ θ : ℝ,
        ((‖polyEval N c ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ) ^ 2) =
        ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range N,
          (c n * star (c m) * (r : ℂ) ^ (n + m)) *
            Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
      intro θ
      rw [hsq, polyEval, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_pow, mul_pow, star_mul', star_mul', ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
        Complex.star_def, ← Complex.exp_conj, map_pow, Complex.conj_ofReal]
      have hconj : (starRingEnd ℂ) ((m : ℂ) * (Complex.I * (θ : ℂ))) =
          -((m : ℂ) * (Complex.I * (θ : ℂ))) := by
        simp [Complex.conj_ofReal, Complex.conj_I]
      rw [hconj]
      have hexp : Complex.exp ((n : ℂ) * (Complex.I * (θ : ℂ))) *
          Complex.exp (-((m : ℂ) * (Complex.I * (θ : ℂ)))) =
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have hrpow : (r : ℂ) ^ n * (r : ℂ) ^ m = (r : ℂ) ^ (n + m) := (pow_add _ n m).symm
      rw [← hexp, ← hrpow]
      ring
    have hint_term : ∀ n m : ℕ, IntervalIntegrable
        (fun θ : ℝ => (c n * star (c m) * (r : ℂ) ^ (n + m)) *
          Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) := fun n m =>
      (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
    have hint_val : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        ((‖polyEval N c ((r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)))‖ : ℂ) ^ 2)) =
        ((2 * Real.pi : ℝ) : ℂ) * ∑ n ∈ Finset.range N, ((‖c n‖ : ℂ) ^ 2) * (r : ℂ) ^ (2 * n) := by
      simp_rw [hexpand]
      have hint_row : ∀ n ∈ Finset.range N, IntervalIntegrable
          (fun θ : ℝ => ∑ m ∈ Finset.range N,
            (c n * star (c m) * (r : ℂ) ^ (n + m)) *
              Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ)))
          MeasureTheory.volume 0 (2 * Real.pi) := fun n _ =>
        (continuous_finsetSum _ fun m _ =>
          continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable _ _
      rw [intervalIntegral.integral_finsetSum hint_row]
      have hinner : ∀ n ∈ Finset.range N,
          (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ m ∈ Finset.range N,
            (c n * star (c m) * (r : ℂ) ^ (n + m)) *
              Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ))) =
          ((2 * Real.pi : ℝ) : ℂ) * (((‖c n‖ : ℂ) ^ 2) * (r : ℂ) ^ (2 * n)) := by
        intro n hn
        rw [intervalIntegral.integral_finsetSum (fun m _ => hint_term n m)]
        have hstep : ∀ m ∈ Finset.range N,
            (∫ θ in (0 : ℝ)..(2 * Real.pi),
              (c n * star (c m) * (r : ℂ) ^ (n + m)) *
                Complex.exp ((((n : ℤ) - (m : ℤ) : ℤ) : ℂ) * Complex.I * (θ : ℂ))) =
            if m = n then ((2 * Real.pi : ℝ) : ℂ) * (((‖c n‖ : ℂ) ^ 2) * (r : ℂ) ^ (2 * n)) else 0 := by
          intro m _
          rw [intervalIntegral.integral_const_mul, integral_exp_int_I]
          by_cases hmn : m = n
          · subst hmn
            simp only [sub_self, ↓reduceIte, hsq]
            rw [show m + m = 2 * m by omega]
            ring
          · have hsub : (n : ℤ) - (m : ℤ) ≠ 0 := by omega
            simp [hmn, hsub]
        rw [Finset.sum_congr rfl hstep]
        simp [hn]
      rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    push_cast
    rw [hof, hint_val]
    have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hpi
    push_cast at hpiC ⊢
    field_simp [hpiC]
  refine ⟨hparseval, ?_, ?_⟩
  · intro r₁ r₂ hr₁ hle
    rw [hparseval r₁, hparseval r₂]
    refine Finset.sum_le_sum fun n _ => ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hle (2 * n)) (sq_nonneg _)
  · intro r hr0 hr1
    rw [hparseval r]
    refine Finset.sum_le_sum fun n _ => ?_
    have hpow : r ^ (2 * n) ≤ 1 := pow_le_one₀ hr0 hr1
    calc ‖c n‖ ^ 2 * r ^ (2 * n) ≤ ‖c n‖ ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hpow (sq_nonneg _)
      _ = ‖c n‖ ^ 2 := mul_one _
