import OMAStatements.S_mo_447599
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

theorem OMA.solution : type_of% @OMA.S_mo_447599.main := by
  constructor
  · intro n m s ξ uhat hs
    dsimp only
    let q : ℝ := ∑ j : Fin n, (ξ j) ^ 2
    let r : ℝ := Real.sqrt q
    change r ^ (2 * ((m : ℝ) + s)) * uhat ^ 2 =
      r ^ (2 * s) * (r ^ m * uhat) ^ 2 ∧ r ^ (2 * m) = q ^ m
    have hq : 0 ≤ q := Finset.sum_nonneg fun j _ => sq_nonneg (ξ j)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    constructor
    · have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hexp : 2 * ((m : ℝ) + s) = (m + (m : ℝ)) + 2 * s := by ring
      rw [hexp, Real.rpow_add_of_nonneg hr (add_nonneg hm hm) (by positivity),
        Real.rpow_add_of_nonneg hr hm hm, Real.rpow_natCast]
      ring
    · rw [pow_mul, Real.sq_sqrt hq]
  · intro m a b u _ hu hzero
    obtain ⟨hc, hd⟩ := contDiff_nat_iff_iteratedDeriv.mp hu
    let D := fun k => iteratedDeriv k u
    let J := fun k => ∫ x in a..b, D k x * D (2 * m - k) x
    have hder (k : ℕ) (hk : k < 2 * m) (x : ℝ) :
        HasDerivAt (D k) (D (k + 1) x) x := by
      simpa only [D, iteratedDeriv_succ] using (hd k hk x).hasDerivAt
    have hstep (k : ℕ) (hk : k < m) : J k = -J (k + 1) := by
      let l := 2 * m - (k + 1)
      have hl : l + 1 = 2 * m - k := by dsimp [l]; omega
      have hk' : k < 2 * m := by omega
      have hl' : l < 2 * m := by omega
      have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        (hc k (by omega)).continuousOn (hc l (by omega)).continuousOn
        (fun x _ => hder k hk' x) (fun x _ => hder l hl' x)
        ((hc (k + 1) (by omega)).intervalIntegrable a b)
        ((hc (l + 1) (by omega)).intervalIntegrable a b)
      change (∫ x in a..b, D k x * D (l + 1) x) =
        D k b * D l b - D k a * D l a - ∫ x in a..b, D (k + 1) x * D l x at hparts
      have ha : D k a = 0 := (hzero k hk').1
      have hb : D k b = 0 := (hzero k hk').2
      rw [ha, hb, zero_mul, zero_mul, sub_self, zero_sub] at hparts
      rw [hl] at hparts
      exact hparts
    have hiter (k : ℕ) (hk : k ≤ m) : J 0 = (-1 : ℝ) ^ k * J k := by
      induction k with
      | zero => simp
      | succ k ih =>
        calc
          J 0 = (-1 : ℝ) ^ k * J k := ih (by omega)
          _ = (-1 : ℝ) ^ (k + 1) * J (k + 1) := by rw [hstep k (by omega), pow_succ]; ring
    have hm : 2 * m - m = m := by omega
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
      rw [← mul_pow]
      simp
    calc
      _ = (-1 : ℝ) ^ m * J 0 := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        simp only [D, iteratedDeriv_zero, Nat.sub_zero]
        ring
      _ = J m := by rw [hiter m le_rfl, ← mul_assoc, hsign, one_mul]
      _ = _ := by simp only [J, hm, D, pow_two]
