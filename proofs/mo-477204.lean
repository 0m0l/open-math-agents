import OMAStatements.S_mo_477204
import Mathlib

open OMA.S_mo_477204 in
theorem OMA.mo477204_ti (k : ℕ) : |totientInverse k| ≤ (k : ℤ) ^ 2 := by
  unfold totientInverse
  calc |∑ d ∈ k.divisors, ArithmeticFunction.moebius d * (d : ℤ)|
      ≤ ∑ d ∈ k.divisors, |ArithmeticFunction.moebius d * (d : ℤ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ k.divisors, (k : ℤ) := by
        apply Finset.sum_le_sum
        intro d hd
        rw [abs_mul]
        have h1 : |(ArithmeticFunction.moebius d : ℤ)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
        have h2 : d ≤ k := Nat.divisor_le hd
        have h3 : (d : ℤ) ≤ k := by exact_mod_cast h2
        have h4 : |(d : ℤ)| = d := abs_of_nonneg (by positivity)
        rw [h4]
        nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℤ)]
    _ = (k.divisors.card : ℤ) * k := by simp
    _ ≤ (k : ℤ) * k := by
        have := Nat.card_divisors_le_self k
        have h : (k.divisors.card : ℤ) ≤ k := by exact_mod_cast this
        nlinarith
    _ = (k : ℤ) ^ 2 := by ring

open OMA.S_mo_477204 in
theorem OMA.mo477204_T (n : ℕ) (hn : 1 ≤ n) :
    |∑ y ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n,
      totientInverse (Int.gcd (curvePolynomial x y) (n : ℤ))| ≤ (n : ℤ) ^ 4 := by
  have hb : ∀ y ∈ Finset.Icc 1 n, ∀ x ∈ Finset.Icc 1 n,
      |totientInverse (Int.gcd (curvePolynomial x y) (n : ℤ))| ≤ (n : ℤ) ^ 2 := by
    intro y _ x _
    refine (OMA.mo477204_ti _).trans ?_
    have hd : Int.gcd (curvePolynomial x y) (n : ℤ) ∣ n := by
      have := Int.gcd_dvd_right (curvePolynomial x y) (n : ℤ)
      exact_mod_cast this
    have hle := Nat.le_of_dvd (by omega) hd
    have : ((Int.gcd (curvePolynomial x y) (n : ℤ) : ℕ) : ℤ) ≤ n := by exact_mod_cast hle
    have h0 : (0 : ℤ) ≤ ((Int.gcd (curvePolynomial x y) (n : ℤ) : ℕ) : ℤ) := by positivity
    nlinarith
  calc _ ≤ ∑ y ∈ Finset.Icc 1 n, |∑ x ∈ Finset.Icc 1 n,
      totientInverse (Int.gcd (curvePolynomial x y) (n : ℤ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ y ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n, (n : ℤ) ^ 2 := by
        apply Finset.sum_le_sum
        intro y hy
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        exact Finset.sum_le_sum (fun x hx => hb y hy x hx)
    _ = (n : ℤ) ^ 4 := by simp; ring

open OMA.S_mo_477204 in
theorem OMA.mo477204_den (n : ℕ) (hn : 1 ≤ n) : (denominator n : ℤ) ≤ (n : ℤ) ^ 4 := by
  unfold denominator
  split_ifs with h
  · push_cast
    have : (1 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℤ) ≤ 1) this 4]
  · set T : ℤ := ∑ y ∈ Finset.Icc 1 n, ∑ x ∈ Finset.Icc 1 n,
      totientInverse (Int.gcd (curvePolynomial x y) (n : ℤ)) with hT
    have hw : weightedSum n = (T : ℚ) / n := by
      simp [weightedSum, hT]
    have hn0 : (n : ℚ) ≠ 0 := by positivity
    have hT0 : T ≠ 0 := by
      intro h0; apply h; rw [hw, h0]; simp
    have hq : (etaCoeff n : ℚ) / weightedSum n = Rat.divInt (etaCoeff n * n) T := by
      rw [hw, Rat.divInt_eq_div]; push_cast; field_simp
    rw [hq]
    have hd := Rat.den_dvd (etaCoeff n * n) T
    have hle : ((Rat.divInt (etaCoeff n * n) T).den : ℤ) ≤ |T| :=
      Int.le_of_dvd (abs_pos.mpr hT0) ((dvd_abs _ _).mpr hd)
    exact hle.trans (OMA.mo477204_T n hn)

open OMA.S_mo_477204 in
theorem OMA.solution : type_of% @OMA.S_mo_477204.main := by
  refine ⟨5, fun s hs => ?_⟩
  apply LSeriesSummable_of_le_const_mul_rpow hs
  refine ⟨1, fun n hn => ?_⟩
  have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hd := OMA.mo477204_den n h1
  have hd' : (denominator n : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast hd
  rw [Complex.norm_natCast, one_mul]
  have : ((5 : ℝ) - 1) = ((4 : ℕ) : ℝ) := by norm_num
  rw [this, Real.rpow_natCast]
  exact hd'
