import OMAStatements.S_mo_277010
import Mathlib

private lemma eq_zero_of_fin2 {p : Fin 2 → ℂ} (h0 : p 0 = 0) (h1 : p 1 = 0) : p = 0 := by
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem OMA.solution : type_of% @OMA.S_mo_277010.main := by
  intro t p
  cases t with
  | A n hn =>
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [OMA.S_mo_277010.isSingularAt, OMA.S_mo_277010.adePoly,
      map_add, map_pow, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne h10, MvPolynomial.pderiv_X_of_ne h01,
      map_mul, map_natCast, MvPolynomial.eval_X, mul_zero, zero_mul, add_zero, zero_add,
      mul_one, pow_one, Nat.add_sub_cancel]
    constructor
    · rintro ⟨_, hx, hy⟩
      have hp0 : p 0 = 0 := by
        have h2 : (2 : ℂ) ≠ 0 := by norm_num
        simpa using (mul_eq_zero.mp hx).resolve_left h2
      have hp1 : p 1 = 0 := by
        have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpow : p 1 ^ n = 0 := (mul_eq_zero.mp hy).resolve_left hn1
        exact pow_eq_zero_iff (by omega : n ≠ 0) |>.mp hpow
      exact eq_zero_of_fin2 hp0 hp1
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · simp [zero_pow (by omega : n + 1 ≠ 0)]
      · simp
      · simp [zero_pow (by omega : n ≠ 0)]
  | D n hn =>
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [OMA.S_mo_277010.isSingularAt, OMA.S_mo_277010.adePoly,
      map_add, map_mul, map_pow, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne h10,
      MvPolynomial.pderiv_X_of_ne h01, map_natCast, MvPolynomial.eval_X,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, pow_one]
    constructor
    · rintro ⟨_, hx, hy⟩
      have hxy : p 0 = 0 ∨ p 1 = 0 := by
        have h2 : (2 : ℂ) ≠ 0 := by norm_num
        have hmul : p 0 * p 1 = 0 := by
          have : (2 : ℂ) * (p 0 * p 1) = 0 := by linear_combination hx
          exact (mul_eq_zero.mp this).resolve_left h2
        exact mul_eq_zero.mp hmul
      rcases hxy with hp0 | hp1
      · rw [hp0] at hy
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hy
        have hn1 : ((n - 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hpow : p 1 ^ (n - 1 - 1) = 0 := (mul_eq_zero.mp hy).resolve_left hn1
        have hp1 : p 1 = 0 := pow_eq_zero_iff (by omega : n - 1 - 1 ≠ 0) |>.mp hpow
        exact eq_zero_of_fin2 hp0 hp1
      · rw [hp1] at hy
        rw [zero_pow (by omega : n - 1 - 1 ≠ 0), mul_zero, add_zero] at hy
        have hp0 : p 0 = 0 := pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hy
        exact eq_zero_of_fin2 hp0 hp1
    · rintro rfl
      refine ⟨?_, ?_, ?_⟩
      · simp [zero_pow (by omega : n - 1 ≠ 0)]
      · simp
      · simp [zero_pow (by omega : n - 1 - 1 ≠ 0)]
  | E6 =>
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [OMA.S_mo_277010.isSingularAt, OMA.S_mo_277010.adePoly,
      map_add, map_pow, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne h10, MvPolynomial.pderiv_X_of_ne h01,
      map_mul, map_natCast, MvPolynomial.eval_X, mul_zero, zero_mul, add_zero, zero_add,
      mul_one]
    constructor
    · rintro ⟨_, hx, hy⟩
      have hp0 : p 0 = 0 := by
        have h3 : (3 : ℂ) ≠ 0 := by norm_num
        have hpow : p 0 ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_left h3
        exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hpow
      have hp1 : p 1 = 0 := by
        have h4 : (4 : ℂ) ≠ 0 := by norm_num
        have hpow : p 1 ^ 3 = 0 := (mul_eq_zero.mp hy).resolve_left h4
        exact pow_eq_zero_iff (by decide : 3 ≠ 0) |>.mp hpow
      exact eq_zero_of_fin2 hp0 hp1
    · rintro rfl
      norm_num
  | E7 =>
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [OMA.S_mo_277010.isSingularAt, OMA.S_mo_277010.adePoly,
      map_add, map_mul, map_pow, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne h10,
      MvPolynomial.pderiv_X_of_ne h01, map_natCast, MvPolynomial.eval_X,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    constructor
    · rintro ⟨_, hx, hy⟩
      have hxy : p 0 = 0 ∨ p 1 = 0 := by
        have h3 : (3 : ℂ) ≠ 0 := by norm_num
        have hmul : p 0 * p 1 ^ 2 = 0 := by
          have : (3 : ℂ) * (p 0 * p 1 ^ 2) = 0 := by linear_combination hy
          exact (mul_eq_zero.mp this).resolve_left h3
        rcases mul_eq_zero.mp hmul with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp h1)
      rcases hxy with hp0 | hp1
      · rw [hp0] at hx
        norm_num at hx
        exact eq_zero_of_fin2 hp0 hx
      · rw [hp1] at hx
        norm_num at hx
        exact eq_zero_of_fin2 hx hp1
    · rintro rfl
      norm_num
  | E8 =>
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [OMA.S_mo_277010.isSingularAt, OMA.S_mo_277010.adePoly,
      map_add, map_pow, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self,
      MvPolynomial.pderiv_X_of_ne h10, MvPolynomial.pderiv_X_of_ne h01,
      map_mul, map_natCast, MvPolynomial.eval_X, mul_zero, zero_mul, add_zero, zero_add,
      mul_one]
    constructor
    · rintro ⟨_, hx, hy⟩
      have hp0 : p 0 = 0 := by
        have h3 : (3 : ℂ) ≠ 0 := by norm_num
        have hpow : p 0 ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_left h3
        exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp hpow
      have hp1 : p 1 = 0 := by
        have h5 : (5 : ℂ) ≠ 0 := by norm_num
        have hpow : p 1 ^ 4 = 0 := (mul_eq_zero.mp hy).resolve_left h5
        exact pow_eq_zero_iff (by decide : 4 ≠ 0) |>.mp hpow
      exact eq_zero_of_fin2 hp0 hp1
    · rintro rfl
      norm_num
