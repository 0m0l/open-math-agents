import OMAReductions.R_oeis_a076980_R1

-- Credit: @para1lel; parent reduction by @perturbedmuffin.

namespace OMA.R_oeis_a076980_R1_H2_R1

/-- Initial decimal exponents, with both bases unrestricted. -/
def H1 : Prop := ∀ k x y : ℕ, 11 ≤ k → k ≤ 256 → 10 ≤ x → x ≤ y →
  max (x^y) (y^x) < 10^k → 10^k ≤ x^y+y^x → 10^k+k^10 ≤ x^y+y^x

/-- Matveev's two-logarithm lower bound for the positive relative gap of 10^k and x^y.
Theorem 3, https://arxiv.org/pdf/2206.13625#page=3, with degree one and B=k. -/
def H2 : Prop := ∀ k x y : ℕ, 10 ≤ x → y ≤ k → x^y < 10^k →
  Real.exp (-(2000000000*(1+Real.log k)*Real.log x)) < (10:ℝ)^k/(x:ℝ)^y-1

/-- Exact powers of ten among the near-diagonal sums are a separate Diophantine question. -/
def H3 : Prop := ∀ k x y : ℕ, 256 < k → 10 ≤ x → x ≤ y → y < k →
  ((y:ℝ)-x < 4000000000*(1+Real.log k)) → (y < 3*x ∨ k.Coprime y) → x^y+y^x ≠ 10^k

/-- Strict crossings survive only in a logarithmic strip, with a small common decimal factor. -/
def H4 : Prop := ∀ k x y : ℕ, 256 < k → 10 ≤ x → x ≤ y → y < k →
  ((y:ℝ)-x < 4000000000*(1+Real.log k)) → (y < 3*x ∨ k.Coprime y) →
  (Nat.gcd 10 (x.gcd y))^x < k^10 → max (x^y) (y^x) < 10^k → 10^k < x^y+y^x →
  10^k+k^10 ≤ x^y+y^x


theorem leyland_square_lt_of_three_mul_le {x y : ℕ} (hx : 10 ≤ x)
    (hxy : 3 * x ≤ y) : (y ^ x) ^ 2 < x ^ y := by
  rw [← pow_mul, mul_comm x 2]
  induction y, hxy using Nat.le_induction with
  | base =>
    rw [pow_mul (3 * x) 2 x, pow_mul x 3 x]
    have hbase : (3 * x) ^ 2 < x ^ 3 := calc
      (3 * x) ^ 2 = 9 * x ^ 2 := by ring
      _ < x * x ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = x ^ 3 := by ring
    exact Nat.pow_lt_pow_left hbase (by omega)
  | succ n hn ih =>
    have hcast : 3 * (x : ℤ) ≤ (n : ℤ) := by exact_mod_cast hn
    have hpos : 0 ≤ (n : ℤ) + 1 := by positivity
    have he : 2 * x - 1 + 1 = 2 * x := by omega
    have hpow : ((n : ℤ) + 1) ^ (2 * x - 1) * ((n : ℤ) + 1) =
        ((n : ℤ) + 1) ^ (2 * x) := by rw [← pow_succ, he]
    -- Bernoulli's inequality at increment -1 bounds one step of polynomial growth.
    have hb := pow_add_mul_le_add_pow (a := (n : ℤ) + 1) (b := -1) hpos
      (by linarith : 0 ≤ 2 * ((n : ℤ) + 1) + -1) (2 * x)
    push_cast at hb
    rw [show (n : ℤ) + 1 + -1 = n by ring, ← hpow] at hb
    have hbound : ((n : ℤ) + 1) ^ (2 * x - 1) * ((n : ℤ) + 1 - 2 * x) ≤
        (n : ℤ) ^ (2 * x) := by linarith only [hb]
    have hstep : (n + 1) ^ (2 * x) ≤ 3 * n ^ (2 * x) := by
      exact_mod_cast (calc
        ((n : ℤ) + 1) ^ (2 * x) = _ := hpow.symm
        _ ≤ ((n : ℤ) + 1) ^ (2 * x - 1) * (3 * ((n : ℤ) + 1 - 2 * x)) :=
          mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hpos _)
        _ = 3 * (((n : ℤ) + 1) ^ (2 * x - 1) * ((n : ℤ) + 1 - 2 * x)) := by ring
        _ ≤ 3 * (n : ℤ) ^ (2 * x) := mul_le_mul_of_nonneg_left hbound (by decide))
    calc
      (n + 1) ^ (2 * x) ≤ 3 * n ^ (2 * x) := hstep
      _ ≤ x * n ^ (2 * x) := Nat.mul_le_mul_right _ (by omega)
      _ < x * x ^ n := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = x ^ (n + 1) := (pow_succ' x n).symm

/-- A shared exponent keeps the Leyland sum below the decimal threshold when `y ≥ 3 * x`. -/
lemma leyland_sum_lt_ten_pow_of_common_exponent {k x y : ℕ} (hx : 10 ≤ x)
    (hxy : 3 * x ≤ y) (hg : 1 < k.gcd y) (hbelow : x ^ y < 10 ^ k) :
    x ^ y + y ^ x < 10 ^ k := by
  let d := k.gcd y
  change 1 < d at hg
  obtain ⟨a, ha⟩ : d ∣ k := Nat.gcd_dvd_left k y
  obtain ⟨b, hb⟩ : d ∣ y := Nat.gcd_dvd_right k y
  let A := (10 : ℕ) ^ a
  let B := x ^ b
  have hA : 10 ^ k = A ^ d := by rw [ha, mul_comm d a, pow_mul]
  have hB : x ^ y = B ^ d := by rw [hb, mul_comm d b, pow_mul]
  have hlt : B < A := lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) (hB ▸ hA ▸ hbelow)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hBpos : 0 < B := pow_pos (by omega : 0 < x) _
  have hsize : x ^ y ≤ (B ^ j) ^ 2 := by
    rw [hB, hj, ← pow_mul B j 2]
    exact Nat.pow_le_pow_right hBpos (by omega)
  have hsmall : y ^ x < B ^ j := lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _)
    ((leyland_square_lt_of_three_mul_le hx hxy).trans_le hsize)
  calc
    x ^ y + y ^ x < x ^ y + B ^ j := Nat.add_lt_add_left hsmall _
    _ = B ^ j * (B + 1) := by rw [hB, hj, pow_succ, Nat.mul_succ]
    _ ≤ A ^ j * A := Nat.mul_le_mul (Nat.pow_le_pow_left hlt.le j) hlt
    _ = 10 ^ k := by rw [hA, hj, pow_succ]



/-- A crossing bounds the relative gap between two integer powers. Matveev's
large-gap lower bound converts this into an explicit strip about the diagonal. -/
theorem diagonal_strip {x y k : ℕ} (hx : 10 ≤ x) (hxy : x ≤ y)
    (cross : 10^k ≤ x^y+y^x)
    (lb : Real.exp (-(2000000000*(1+Real.log k)*Real.log x)) <
      (10:ℝ)^k/(x:ℝ)^y-1) :
    (y:ℝ)-x < 4000000000*(1+Real.log k) := by
  have xp : (0:ℝ)<x := by exact_mod_cast (show 0<x by omega)
  have yp : (0:ℝ)<y := by exact_mod_cast (show 0<y by omega)
  have xyp : (x:ℝ)≤y := by exact_mod_cast hxy
  have lx : 2 ≤ Real.log x := by
    apply Real.le_log_iff_exp_le xp |>.2
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    have := Real.exp_one_lt_three
    have := Real.exp_pos 1
    nlinarith [show (10:ℝ)≤x by exact_mod_cast hx]
  have cross' : (10:ℝ)^k ≤ (x:ℝ)^y+(y:ℝ)^x := by exact_mod_cast cross
  have ub : (10:ℝ)^k/(x:ℝ)^y-1 ≤ (y:ℝ)^x/(x:ℝ)^y := by
    apply sub_le_iff_le_add.mpr
    calc
      _ ≤ ((y:ℝ)^x+(x:ℝ)^y)/(x:ℝ)^y := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [add_div,div_self (by positivity)]
  have loglt := Real.log_lt_log (Real.exp_pos _) (lb.trans_le ub)
  rw [Real.log_exp,Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at loglt
  have ratio := Real.log_le_sub_one_of_pos (div_pos yp xp)
  rw [Real.log_div yp.ne' xp.ne'] at ratio
  have hr := mul_le_mul_of_nonneg_left ratio xp.le
  have ident : (x:ℝ)*((y:ℝ)/x-1)=y-x := by field_simp
  rw [ident] at hr
  have hl := mul_nonneg (sub_nonneg.mpr xyp) (show 0≤Real.log x-2 by linarith)
  apply (mul_lt_mul_iff_left₀ (show 0<Real.log x by linarith)).mp
  nlinarith


theorem decimal_divisor {x y k : ℕ} (hxy : x ≤ y) (hyk : y ≤ k) :
    (Nat.gcd 10 (x.gcd y))^x ∣ x^y+y^x-10^k := by
  let d := Nat.gcd 10 (x.gcd y)
  have dx : d ∣ x := (Nat.gcd_dvd_right 10 _).trans (Nat.gcd_dvd_left x y)
  have dy : d ∣ y := (Nat.gcd_dvd_right 10 _).trans (Nat.gcd_dvd_right x y)
  have dt : d ∣ 10 := Nat.gcd_dvd_left 10 _
  have a : d^x ∣ x^y := (pow_dvd_pow_of_dvd dx x).trans (pow_dvd_pow x hxy)
  have b := pow_dvd_pow_of_dvd dy x
  have c : d^x ∣ 10^k := (pow_dvd_pow_of_dvd dt x).trans (pow_dvd_pow 10 (hxy.trans hyk))
  exact Nat.dvd_sub (dvd_add a b) c

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a076980_R1.H2 := by
  intro finite linear exactPower near k x y hk hx hxy hm hc
  by_cases hs : k ≤ 256
  · exact finite k x y hk hs hx hxy hm hc
  have hpow : x^y < 10^k := (le_max_left _ _).trans_lt hm
  have hyk : y < k := by
    by_contra! h
    exact hpow.not_ge ((Nat.pow_le_pow_right (by decide : 0<10) h).trans (Nat.pow_le_pow_left hx y))
  have strip := diagonal_strip hx hxy hc (linear k x y hx hyk.le hpow)
  have common : y < 3*x ∨ k.Coprime y := by
    by_cases h : y < 3*x
    · exact Or.inl h
    right
    change Nat.gcd k y = 1
    have pos := Nat.gcd_pos_of_pos_left y (show 0<k by omega)
    by_contra! hn
    exact (leyland_sum_lt_ten_pow_of_common_exponent hx (by omega) (by omega) hpow).not_ge hc
  have hstrict : 10^k < x^y+y^x := lt_of_le_of_ne hc (Ne.symm (exactPower k x y (by omega) hx hxy hyk strip common))
  by_cases small : (Nat.gcd 10 (x.gcd y))^x < k^10
  · exact near k x y (by omega) hx hxy hyk strip common small hm hstrict
  have size := Nat.le_of_dvd (Nat.sub_pos_of_lt hstrict) (decimal_divisor hxy hyk.le)
  omega

end OMA.R_oeis_a076980_R1_H2_R1
