import OMAStatements.S_mo_447599
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
Proof of the higher-order fractional Laplacian energy identities:
1. For `r = √(∑ ξ_j²) ≥ 0` and `s ≥ 0`: `r^(2(m+s)) * uhat² = r^(2s) * (r^m * uhat)²` by splitting
   `r = 0` vs `r > 0` (`Real.rpow_add`, `Real.rpow_natCast`), and `r^(2m) = (r²)^m = (∑ ξ_j²)^m`.
2. For `u ∈ C^{2m}` vanishing with derivatives of order `< 2m` at `a, b`, prove by induction on
   `j ≤ m` that
   `∫_a^b u^{(m - j)} * ((-1)^j * u^{(m + j)}) = ∫_a^b (u^{(m)})²`
   using `intervalIntegral.integral_mul_deriv_eq_deriv_mul`, then specialize to `j = m`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_447599.main := by
  refine ⟨?_, ?_⟩
  · intro n m s ξ uhat hs
    dsimp only
    let r : ℝ := Real.sqrt (∑ j : Fin n, (ξ j) ^ 2)
    have hsum_nonneg : 0 ≤ ∑ j : Fin n, (ξ j) ^ 2 :=
      Finset.sum_nonneg fun j _ => sq_nonneg (ξ j)
    have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
    have hr_sq : r ^ 2 = ∑ j : Fin n, (ξ j) ^ 2 := Real.sq_sqrt hsum_nonneg
    refine ⟨?_, ?_⟩
    · change r ^ (2 * ((m : ℝ) + s)) * uhat ^ 2 = r ^ (2 * s) * (r ^ m * uhat) ^ 2
      rcases eq_or_lt_of_le hr_nonneg with hr0 | hrpos
      · rw [← hr0]
        rcases Nat.eq_zero_or_pos m with rfl | hmpos
        · simp
        · have hexp : (2 * ((m : ℝ) + s)) ≠ 0 := by
            have : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
            linarith
          rw [Real.zero_rpow hexp, zero_pow (Nat.ne_of_gt hmpos)]
          ring
      · rw [mul_add, Real.rpow_add hrpos]
        have hnat : r ^ (2 * (m : ℝ)) = (r ^ m) ^ 2 := by
          have : (2 * (m : ℝ)) = ((2 * m : ℕ) : ℝ) := by push_cast; ring
          rw [this, Real.rpow_natCast, mul_comm 2 m, pow_mul]
        rw [hnat]
        ring
    · rw [pow_mul, hr_sq]
  · intro m a b u hab hu hbdry
    have hstep : ∀ j ≤ m,
        (∫ x in a..b, iteratedDeriv (m - j) u x *
          ((-1 : ℝ) ^ j * iteratedDeriv (m + j) u x)) =
        ∫ x in a..b, (iteratedDeriv m u x) ^ 2 := by
      intro j
      induction j with
      | zero =>
        intro _
        simp [sq]
      | succ j ih =>
        intro hj
        let p : ℕ := m - (j + 1)
        let q : ℕ := m + j
        have hp1 : p + 1 = m - j := by omega
        have hq1 : q + 1 = m + (j + 1) := by omega
        have hp_lt : p < 2 * m := by omega
        have hq_lt : q < 2 * m := by omega
        have hp1_le : ((p + 1 : ℕ) : WithTop ℕ∞) ≤ ((2 * m : ℕ) : ℕ∞) := by
          exact_mod_cast (show p + 1 ≤ 2 * m by omega)
        have hq1_le : ((q + 1 : ℕ) : WithTop ℕ∞) ≤ ((2 * m : ℕ) : ℕ∞) := by
          exact_mod_cast (show q + 1 ≤ 2 * m by omega)
        have hfp : ∀ x ∈ Set.uIcc a b,
            HasDerivAt (iteratedDeriv p u) (iteratedDeriv (p + 1) u x) x := by
          intro x _
          rw [iteratedDeriv_succ]
          exact (hu.differentiable_iteratedDeriv p (by exact_mod_cast hp_lt) x).hasDerivAt
        have hgq : ∀ x ∈ Set.uIcc a b,
            HasDerivAt (iteratedDeriv q u) (iteratedDeriv (q + 1) u x) x := by
          intro x _
          rw [iteratedDeriv_succ]
          exact (hu.differentiable_iteratedDeriv q (by exact_mod_cast hq_lt) x).hasDerivAt
        have hfp_int : IntervalIntegrable (iteratedDeriv (p + 1) u) MeasureTheory.volume a b :=
          (hu.continuous_iteratedDeriv (p + 1) hp1_le).intervalIntegrable a b
        have hgq_int : IntervalIntegrable (iteratedDeriv (q + 1) u) MeasureTheory.volume a b :=
          (hu.continuous_iteratedDeriv (q + 1) hq1_le).intervalIntegrable a b
        have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hfp hgq hfp_int hgq_int
        have hfa : iteratedDeriv p u a = 0 := (hbdry p hp_lt).1
        have hfb : iteratedDeriv p u b = 0 := (hbdry p hp_lt).2
        rw [hfa, hfb] at hibp
        simp only [zero_mul, sub_self, zero_sub] at hibp
        have hlhs : (∫ x in a..b, iteratedDeriv p u x *
            ((-1 : ℝ) ^ (j + 1) * iteratedDeriv (q + 1) u x)) =
            (-1 : ℝ) ^ (j + 1) * ∫ x in a..b, iteratedDeriv p u x * iteratedDeriv (q + 1) u x := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ => ?_
          ring
        have hrhs : (∫ x in a..b, iteratedDeriv (p + 1) u x *
            ((-1 : ℝ) ^ j * iteratedDeriv q u x)) =
            (-1 : ℝ) ^ j * ∫ x in a..b, iteratedDeriv (p + 1) u x * iteratedDeriv q u x := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun x _ => ?_
          ring
        change (∫ x in a..b, iteratedDeriv p u x *
          ((-1 : ℝ) ^ (j + 1) * iteratedDeriv (q + 1) u x)) = _
        rw [hlhs, hibp, ← ih (Nat.le_of_succ_le hj)]
        have hprev : (∫ x in a..b, iteratedDeriv (m - j) u x *
            ((-1 : ℝ) ^ j * iteratedDeriv (m + j) u x)) =
            (-1 : ℝ) ^ j * ∫ x in a..b, iteratedDeriv (p + 1) u x * iteratedDeriv q u x := by
          simpa [hp1, q] using hrhs
        rw [hprev, pow_succ]
        ring
    have hfinal := hstep m le_rfl
    simpa [Nat.sub_self, two_mul, iteratedDeriv_zero] using hfinal
