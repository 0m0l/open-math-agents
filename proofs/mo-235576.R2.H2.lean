import OMAReductions.R_mo_235576_R2

-- Adapted from the Apache-2.0 open batch PR #183300 by zxcipo753.

/-! Both square exponents reduce to one. The product equation then forces two positive even roots whose sum is too large for their product. -/

theorem OMA.solution : OMA.R_mo_235576_R2.H2 := by
  intro pn rn qn hpPrime hrPrime hp5 hpr hqPrime hq3 hqp
  let p : ℤ := pn
  let r : ℤ := rn
  let q : ℤ := qn
  let x := p - q - 1
  let y := r - q - 1
  let d := q * (q + 1) - x * y
  change 0 < d → ∀ a b : ℤ, 0 < a → 0 < b →
    a * b = (p - 1) * (r - 1) * x * y →
    ¬ ((∃ i : ℕ, 0 < i ∧ d * (p ^ i) ^ 2 = a + q * r) ∧
      (∃ j : ℕ, 0 < j ∧ d * (r ^ j) ^ 2 = b + q * p))
  rintro hd a b ha hb hab ⟨⟨i, hi, hai⟩, ⟨j, hj, hbj⟩⟩
  have hqp' : q + 1 < p := by
    have hpodd := (hpPrime.eq_two_or_odd.resolve_left (by omega))
    have hqodd := (hqPrime.eq_two_or_odd.resolve_left (by omega))
    dsimp [p, q]
    omega
  have hq : 3 < q := by dsimp only [q]; exact_mod_cast hq3
  have hp : 5 ≤ p := by dsimp only [p]; exact_mod_cast hp5
  have hpr' : p < r := by dsimp only [p, r]; exact_mod_cast hpr
  have hx : 1 ≤ x := by dsimp only [x]; omega
  have hy : 1 ≤ y := by dsimp only [y]; omega
  have hxp : x ≤ p := by dsimp only [x]; omega
  have hyr : y ≤ r := by dsimp only [y]; omega
  have hpy : p - 1 ≤ p := by omega
  have hry : r - 1 ≤ r := by omega
  have hq1 : 0 ≤ q := by omega
  have hp1 : 1 ≤ p := by omega
  have hr1 : 1 ≤ r := by omega
  have powLower (t : ℤ) (ht : 1 ≤ t) (k m : ℕ) (hkm : m ≤ k * 2) :
      t ^ m ≤ (t ^ k) ^ 2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ ht hkm
  have hqr : r ≤ (q + 1) ^ 2 := by
    have hxY : 0 ≤ (x - 1) * y := mul_nonneg (by omega) (by omega)
    dsimp only [d] at hd
    dsimp only [y] at hxY hd
    nlinarith only [hxY, hd]
  have hbmin : (r - 1) * y ≤ b := by
    have hlow := powLower r hr1 j 2 (by omega)
    have hd1 : 1 ≤ d := by omega
    have hscale := mul_le_mul_of_nonneg_right hd1 (sq_nonneg (r ^ j))
    have hpq := mul_le_mul_of_nonneg_left (show p ≤ r by omega) hq1
    dsimp only [y] at hy ⊢
    nlinarith only [hlow, hscale, hpq, hbj, hpr', hp, hy]
  have hbminpos : 0 < (r - 1) * y := mul_pos (by omega) (by omega)
  have hamax : a ≤ (p - 1) * x := by
    apply (mul_le_mul_iff_left₀ hbminpos).mp
    calc
      a * ((r - 1) * y) ≤ a * b := mul_le_mul_of_nonneg_left hbmin ha.le
      _ = ((p - 1) * x) * ((r - 1) * y) := hab.trans (by ring)
  have hbmax : b ≤ (p - 1) * (r - 1) * x * y := by
    calc
      b ≤ a * b := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) hb.le
      _ = _ := hab
  have hpBound : (p - 1) * x ≤ p ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hpy hxp (by omega) (by omega)
  have hrBound : (r - 1) * y ≤ r ^ 2 := by
    rw [pow_two]
    exact mul_le_mul hry hyr (by omega) (by omega)
  have hqBound : q * r ≤ q * (q + 1) ^ 2 := mul_le_mul_of_nonneg_left hqr hq1
  have hqCube : q * (q + 1) ^ 2 ≤ p ^ 3 := by
    rw [show p ^ 3 = p * p ^ 2 by ring]
    gcongr <;> omega
  have hi1 : i = 1 := by
    by_contra h
    have hlow := powLower p hp1 i 4 (by omega)
    have hscale := mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) (sq_nonneg (p ^ i))
    have h1 := mul_nonneg (show 0 ≤ p - 1 by omega) (sq_nonneg p)
    have h2 := mul_pos (show 0 < p - 2 by omega) (show 0 < p ^ 3 by positivity)
    nlinarith only [hlow, hscale, hamax, hpBound, hqBound, hqCube, hai, h1, h2]
  have hj1 : j = 1 := by
    by_contra h
    have hlow := powLower r hr1 j 4 (by omega)
    have hscale := mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) (sq_nonneg (r ^ j))
    have hprod : (p - 1) * (r - 1) * x * y ≤ p ^ 2 * r ^ 2 := by
      rw [show (p - 1) * (r - 1) * x * y = ((p - 1) * x) * ((r - 1) * y) by ring]
      exact mul_le_mul hpBound hrBound (by positivity) (sq_nonneg p)
    have hsmall : q * p < r ^ 2 := by
      rw [pow_two]
      exact mul_lt_mul_of_pos (show q < r by omega) (show p < r by omega) (by omega) (by omega)
    have hprsq : p ^ 2 + 1 ≤ r ^ 2 := by
      nlinarith only [mul_nonneg (show 0 ≤ r - p - 1 by omega) (show 0 ≤ r + p by omega), hp, hpr']
    have hmargin := mul_le_mul_of_nonneg_right hprsq (sq_nonneg r)
    nlinarith only [hlow, hscale, hbmax, hprod, hsmall, hmargin, hbj]
  subst i j
  simp only [pow_one] at hai hbj
  have hdq : d ≤ q := by
    by_contra h
    have hscale := mul_le_mul_of_nonneg_right (show q + 1 ≤ d by omega) (sq_nonneg p)
    have hstrict := mul_lt_mul_of_pos_right (show q < p by omega) (show 0 < (q + 1) ^ 2 by positivity)
    have hmargin := mul_nonneg (show 0 ≤ p * x by positivity) hq1
    have hmax := mul_le_mul_of_nonneg_right (show p - 1 ≤ p by omega) (show 0 ≤ x by omega)
    dsimp only [x] at hmargin hmax hamax
    nlinarith only [hscale, hstrict, hmargin, hmax, hamax, hqBound, hai]
  let n := p + r
  let m := d * (q + 2) + 3 * q + 2 - n
  have hfac : (p - 1) * (r - 1) * d * (n * m - d * (d + q + 2)) = 0 := by
    have hid : (p - 1) * (r - 1) * d * (n * m - d * (d + q + 2)) =
        (d * p ^ 2 - q * r) * (d * r ^ 2 - q * p) - (p - 1) * (r - 1) * x * y := by
      dsimp [n, m, d, x, y]
      ring
    calc
      _ = a * b - (p - 1) * (r - 1) * x * y := by rw [hid, hai, hbj]; ring
      _ = 0 := by rw [hab]; ring
  have hnm : n * m = d * (d + q + 2) := by
    have hne : (p - 1) * (r - 1) * d ≠ 0 := mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hne)
  have hnp : 2 ≤ n := by dsimp only [n]; omega
  have hmp : 0 < m := by
    by_contra h
    have hnmp := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ n by omega) (show m ≤ 0 by omega)
    have hdmp := mul_pos hd (show 0 < d + q + 2 by omega)
    omega
  have hpodd : p % 2 = 1 := by
    dsimp only [p]
    exact_mod_cast (hpPrime.eq_two_or_odd.resolve_left (by omega))
  have hrodd : r % 2 = 1 := by
    dsimp only [r]
    exact_mod_cast (hrPrime.eq_two_or_odd.resolve_left (by omega))
  have hqodd : q % 2 = 1 := by
    dsimp only [q]
    exact_mod_cast (hqPrime.eq_two_or_odd.resolve_left (by omega))
  have hxodd : x % 2 = 1 := by dsimp only [x]; omega
  have hyodd : y % 2 = 1 := by dsimp only [y]; omega
  have hdodd : d % 2 = 1 := by
    dsimp only [d]
    rw [Int.sub_emod, Int.mul_emod q, Int.mul_emod x, hqodd, hxodd, hyodd,
      show (q + 1) % 2 = 0 by omega]
    norm_num
  have hdm : (d * (q + 2)) % 2 = 1 := by
    rw [Int.mul_emod, hdodd, show (q + 2) % 2 = 1 by omega]
    norm_num
  have hm2 : 2 ≤ m := by
    have heven : m % 2 = 0 := by dsimp only [m, n]; omega
    omega
  have hadd : n + m = d * (q + 2) + 3 * q + 2 := by dsimp only [m]; ring
  have hnonneg := mul_nonneg (show 0 ≤ n - 2 by omega) (show 0 ≤ m - 2 by omega)
  have hbad := mul_nonpos_of_nonneg_of_nonpos hd.le (show d - q - 2 ≤ 0 by omega)
  nlinarith only [hnonneg, hbad, hnm, hadd, hq]
