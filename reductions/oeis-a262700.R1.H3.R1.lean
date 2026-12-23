import OMAReductions.R_oeis_a262700_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Factorization.Root

/-! For each pair of inputs there is an explicit bound on the exponents that require testing.
Above it, Chebyshev's lower estimate puts the product strictly between consecutive powers.
Below it, odd prime exponents give a single-count question on the diagonal and a complementary
power class for two distinct, ordered inputs. A solution with root z satisfies
(x*y)^2 ≤ 36*z^3. Consequently each specified positive root leaves finite input and exponent searches.

Credit: @dchaplinsky -/
namespace OMA.R_oeis_a262700_R1_H3_R1

open Real

private theorem log_two_half : (1:ℝ)/2 ≤ log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h ⊢
  linarith

private theorem log_saving {m : ℕ} (hm : 7 ≤ m) :
    log ((m : ℝ)+1) ≤ (m : ℝ)/2 * log 2 := by
  induction m, hm using Nat.le_induction with
  | base =>
    norm_num only [Nat.cast_ofNat]
    rw [show (8:ℝ) = 2^3 by norm_num, Real.log_pow]
    norm_num at *
    linarith [log_two_half]
  | succ m hm ih =>
    have hm' : (7:ℝ) ≤ m := by exact_mod_cast hm
    have hl : log ((m:ℝ)+1+1) ≤ log (((m:ℝ)+1)*(5/4)) := by
      apply Real.log_le_log (by positivity)
      linarith
    rw [Real.log_mul (by positivity) (by norm_num)] at hl
    have he := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5/4)
    push_cast
    nlinarith [log_two_half]

private theorem count_lower {x d : ℕ} (hx : 2 ≤ x) (hd : 3 ≤ d) :
    (x : ℝ)^d / 4 ≤ ((x^d).primeCounting : ℝ) * ((d : ℝ) * log x) := by
  have h7 : 7 ≤ x^d := calc
    7 ≤ 2^3 := by decide
    _ ≤ x^3 := Nat.pow_le_pow_left hx _
    _ ≤ x^d := Nat.pow_le_pow_right (by omega) hd
  have hlog := Real.log_pos (show (1:ℝ) < (x^d : ℕ) by exact_mod_cast (show 1 < x^d by omega))
  have h := (div_le_iff₀ hlog).mp (Chebyshev.pi_ge (x^d))
  have hs := log_saving h7
  push_cast at h hs
  rw [Real.log_pow] at h
  nlinarith only [h, hs, mul_nonneg (show 0 ≤ (x:ℝ)^d by positivity)
    (sub_nonneg.mpr log_two_half)]

private theorem log_quarter {t : ℝ} (ht : 16 ≤ t) : log t ≤ t/4 := by
  have ht0 : 0 < t := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < t/8 by positivity)
  rw [Real.log_div ht0.ne' (by norm_num), show (8:ℝ) = 2^3 by norm_num, Real.log_pow] at h
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  linarith

/-- The exponential gap between consecutive possible bases beats the polynomial loss from
Chebyshev's lower estimate. -/
private theorem real_gap {a d : ℝ} (ha : 4 ≤ a) (hd : 16*a*log (2*a) ≤ d) :
    16*d^2*a < (a/(a-1))^d := by
  have ha0 : 0 < a := by linarith
  have hprev : 0 < a-1 := by linarith
  have h4 : (1:ℝ) ≤ log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [log_two_half]
  have hlog : 1 ≤ log (2*a) :=
    h4.trans (Real.log_le_log (by norm_num) (by linarith))
  have ht : 16*log (2*a) ≤ d/a := (le_div_iff₀ ha0).mpr (by linarith)
  have ht16 : 16 ≤ d/a := by linarith
  have hd0 : 0 < d := by nlinarith [mul_pos ha0 (show 0 < log (2*a) by linarith)]
  have hdlog : log d = log (d/a) + log a := by rw [Real.log_div hd0.ne' ha0.ne']; ring
  have hl16 : log 16 = 4*log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  have hlhs : log (16*d^2*a) < d/a := by
    rw [Real.log_mul (by positivity) ha0.ne', Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, hdlog, hl16]
    have he := Real.log_mul (by norm_num : (2:ℝ) ≠ 0) ha0.ne'
    have hla := Real.log_nonneg (show 1 ≤ a by linarith)
    linarith [log_quarter ht16]
  have hbase : 1/a ≤ log (a/(a-1)) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos ha0 hprev)
    convert h using 1
    field_simp
    ring
  apply (Real.log_lt_log_iff (by positivity) (Real.rpow_pos_of_pos (div_pos ha0 hprev) _)).mp
  rw [Real.log_rpow (div_pos ha0 hprev)]
  exact hlhs.trans_le (by simpa only [div_eq_mul_inv, one_mul] using mul_le_mul_of_nonneg_left hbase hd0.le)

private theorem count_lt {m : ℕ} (hm : 0 < m) : m.primeCounting < m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => decide
    | succ m =>
      have h := ih (Nat.zero_lt_succ _)
      change Nat.count Nat.Prime ((m+1)+1) < m+1 at h
      change Nat.count Nat.Prime (((m+1)+1)+1) < (m+1)+1
      rw [Nat.count_succ]
      change Nat.count Nat.Prime (m+2) < m+1 at h
      split <;> omega

/-- Above this explicit threshold the product lies strictly between consecutive dth powers. -/
theorem between_consecutive_powers {x y d : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hd : 3 ≤ d)
    (hcut : 16 * (x*y : ℝ) * log (2*(x*y : ℝ)) ≤ d) :
    (x*y-1)^d < (x^d).primeCounting * (y^d).primeCounting ∧
      (x^d).primeCounting * (y^d).primeCounting < (x*y)^d := by
  have hx0 : 0 < x := by omega
  have hy0 : 0 < y := by omega
  have hd0 : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have ha : (4:ℝ) ≤ (x:ℝ)*y := by exact_mod_cast (show 4 ≤ x*y by nlinarith [Nat.mul_le_mul hx hy])
  have ha1 : 1 ≤ x*y := by nlinarith [Nat.mul_le_mul hx hy]
  have hprev : 0 < (x*y : ℝ)-1 := by linarith
  have hgap := real_gap ha hcut
  rw [Real.rpow_natCast, div_pow] at hgap
  have hsmall := (lt_div_iff₀ (pow_pos hprev d)).mp hgap
  have hlogs : log (x:ℝ) * log y ≤ (x : ℝ)*y :=
    mul_le_mul (Real.log_le_self (by positivity)) (Real.log_le_self (by positivity))
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ y by omega))) (by positivity)
  have hxL := count_lower hx hd
  have hyL := count_lower hy hd
  have hlx : 0 ≤ log (x:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hprod := mul_le_mul hxL hyL (by positivity) (by positivity)
  have hh : ((x:ℝ)*y)^d ≤ 16*(d:ℝ)^2*((x:ℝ)*y) *
      (((x^d).primeCounting : ℝ) * (y^d).primeCounting) := calc
    _ ≤ 16*(d:ℝ)^2*(log x * log y) * (((x^d).primeCounting : ℝ) * (y^d).primeCounting) := by
      rw [mul_pow]
      nlinarith only [hprod]
    _ ≤ _ := by gcongr
  constructor
  · have hr : (((x:ℝ)*y)-1)^d < ((x^d).primeCounting : ℝ) * (y^d).primeCounting := by
      apply lt_of_mul_lt_mul_left (a := 16*(d:ℝ)^2*((x:ℝ)*y)) _ (by positivity)
      exact hsmall.trans_le hh
    exact_mod_cast (by simpa [Nat.cast_sub ha1] using hr :
      ((x*y-1 : ℕ):ℝ)^d < ((x^d).primeCounting : ℝ) * (y^d).primeCounting)
  · rw [mul_pow]
    exact (Nat.mul_le_mul_right _ (count_lt (pow_pos hx0 d)).le).trans_lt
      (Nat.mul_lt_mul_of_pos_left (count_lt (pow_pos hy0 d)) (pow_pos hx0 d))

theorem no_root_above_cutoff {x y d : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hd : 3 ≤ d)
    (hcut : 16 * (x*y : ℝ) * log (2*(x*y : ℝ)) ≤ d) (z : ℕ) :
    (x^d).primeCounting * (y^d).primeCounting ≠ z^d := by
  obtain ⟨hl, hu⟩ := between_consecutive_powers hx hy hd hcut
  rcases le_or_gt z (x*y-1) with hz | hz
  · exact ne_of_gt ((Nat.pow_le_pow_left hz d).trans_lt hl)
  · exact ne_of_lt (hu.trans_le (Nat.pow_le_pow_left (by omega : x*y ≤ z) d))

private lemma log_ge_one_of_four_le {a : ℝ} (ha : 4 ≤ a) : 1 ≤ log a := by
  have h4 : (1 : ℝ) ≤ log 4 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
    linarith [log_two_half]
  exact h4.trans (Real.log_le_log (by norm_num) ha)

/-- A root budget bounds the ratio of the input product to that budget at each exponent. -/
theorem root_budget_ratio {x y d z Z : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hd : 3 ≤ d)
    (hz : 0 < z) (hzZ : z ≤ Z) (he : (x^d).primeCounting * (y^d).primeCounting = z^d) :
    (((x:ℝ)*y)/Z)^d ≤ 4*(d:ℝ)^2*(log ((x:ℝ)*y))^2 := by
  have hz0 : (0:ℝ) < z := by exact_mod_cast hz
  have hZ : (z:ℝ) ≤ Z := by exact_mod_cast hzZ
  have hlx : 0 ≤ log (x:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x by omega))
  have hxL := count_lower hx hd
  have hyL := count_lower hy hd
  have hprod := mul_le_mul hxL hyL (by positivity) (by positivity)
  have hcounts : ((x^d).primeCounting : ℝ) * (y^d).primeCounting = (z:ℝ)^d := by exact_mod_cast he
  have hb : ((x:ℝ)*y)^d ≤ (16*(d:ℝ)^2*(log x*log y))*(z:ℝ)^d := by
    rw [mul_pow, ← hcounts]
    nlinarith only [hprod]
  have hlogs : 4 * (log (x:ℝ)*log y) ≤ (log ((x:ℝ)*y))^2 := by
    rw [Real.log_mul (by positivity) (by positivity)]
    nlinarith only [sq_nonneg (log (x:ℝ)-log y)]
  calc
    _ ≤ (((x:ℝ)*y)/z)^d := pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left (by positivity) hz0 hZ) _
    _ ≤ _ := by
      rw [div_pow]
      apply (div_le_iff₀ (pow_pos hz0 d)).mpr
      apply hb.trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith only [mul_nonneg (show 0 ≤ 4*(d:ℝ)^2 by positivity) (sub_nonneg.mpr hlogs)]

/-- Once the exponential overtakes the quadratic term above this starting point, it stays ahead. -/
theorem power_exceeds_quadratic {q c : ℝ} (hq : 1 < q) (hc : 0 < c) {k d : ℕ}
    (hk : 3 ≤ k) (hkd : k ≤ d) (hstep : 3 ≤ (k:ℝ)*(q-1)) (hfirst : c*(k:ℝ)^2 < q^k) :
    c*(d:ℝ)^2 < q^d := by
  induction d, hkd using Nat.le_induction with
  | base => exact hfirst
  | succ d hd ih =>
    have hdR : (k:ℝ) ≤ d := by exact_mod_cast hd
    have hdk : (3:ℝ) ≤ d := by exact_mod_cast hk.trans hd
    have hlin := hstep.trans (mul_le_mul_of_nonneg_right hdR (by linarith))
    have hs : ((d:ℝ)+1)^2 ≤ (d:ℝ)^2*q := by
      nlinarith only [mul_le_mul_of_nonneg_left hlin (show 0 ≤ (d:ℝ) by positivity), hdk]
    push_cast
    calc
      _ ≤ c * ((d:ℝ)^2*q) := mul_le_mul_of_nonneg_left hs hc.le
      _ = c*(d:ℝ)^2*q := by ring
      _ < q^d*q := mul_lt_mul_of_pos_right ih (by linarith)
      _ = q^(d+1) := (pow_succ q d).symm

/-- The input product admits one bound that is valid for every exponent d ≥ 3. -/
theorem root_budget_product {x y d z Z : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hd : 3 ≤ d)
    (hz : 0 < z) (hzZ : z ≤ Z) (he : (x^d).primeCounting * (y^d).primeCounting = z^d) :
    ((x:ℝ)*y)^3 ≤ 36*(Z:ℝ)^3*(log ((x:ℝ)*y))^2 := by
  let a : ℝ := (x:ℝ)*y
  let q : ℝ := a/Z
  have ha : 4 ≤ a := by
    dsimp only [a]
    exact_mod_cast (show 4 ≤ x*y by nlinarith [Nat.mul_le_mul hx hy])
  have hZ : (0:ℝ) < Z := by exact_mod_cast hz.trans_le hzZ
  have hlog := log_ge_one_of_four_le ha
  have hq0 : 0 ≤ q := div_nonneg (by linarith) hZ.le
  by_contra! hbad
  have hcube : 36*(log a)^2 < q^3 := by
    change _ < (a/Z)^3
    rw [div_pow]
    apply (lt_div_iff₀ (pow_pos hZ 3)).mpr
    change 36*(Z:ℝ)^3*(log a)^2 < a^3 at hbad
    linarith only [hbad]
  have hq2 : 2 ≤ q := by
    by_contra! hsmall
    have h := pow_le_pow_left₀ hq0 hsmall.le 3
    nlinarith only [h, hcube, sq_nonneg (log a-1), hlog]
  have hp := power_exceeds_quadratic (q:=q) (c:=4*(log a)^2) (k:=3) (d:=d)
    (by linarith) (by positivity) (by decide) hd (by norm_num; linarith) (by norm_num; linarith)
  exact (not_lt_of_ge (root_budget_ratio hx hy hd hz hzZ he)) (by simpa only [mul_right_comm] using hp)

/-- An integer inequality that bounds both inputs once the positive root is specified. -/
theorem product_square_le_root_cube {x y d z : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hd : 3 ≤ d)
    (hz : 0 < z) (he : (x^d).primeCounting * (y^d).primeCounting = z^d) :
    (x*y)^2 ≤ 36*z^3 := by
  let a : ℝ := (x:ℝ)*y
  have ha : 0 < a := by dsimp only [a]; positivity
  have ha1 : 1 ≤ a := by
    dsimp only [a]
    exact_mod_cast (show 1 ≤ x*y by nlinarith [Nat.mul_le_mul hx hy])
  have hlog : log a ≤ √a := calc
    _ = 2*log (√a/2) + 2*log 2 := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt ha.le]
      ring
    _ ≤ _ := by linarith only [Real.log_le_sub_one_of_pos (by positivity : 0 < √a/2), Real.log_two_lt_d9]
  have hsq : (log a)^2 ≤ a := (pow_le_pow_left₀ (Real.log_nonneg ha1) hlog 2).trans_eq
    (Real.sq_sqrt ha.le)
  have hb := root_budget_product hx hy hd hz (le_refl z) he
  change a^3 ≤ 36*(z:ℝ)^3*(log a)^2 at hb
  have hh : a^2 ≤ 36*(z:ℝ)^3 := by
    apply le_of_mul_le_mul_right (a := a) _ ha
    calc
      a^2*a = a^3 := by ring
      _ ≤ _ := hb
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)
  dsimp only [a] at hh
  exact_mod_cast hh

lemma eq_power_of_factorization {m d : ℕ} (hm : m ≠ 0)
    (h : ∀ p : ℕ, p.Prime → d ∣ m.factorization p) : ∃ z : ℕ, m = z ^ d := by
  refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / d), ?_⟩
  rw [← Finset.prod_pow]
  calc
    m = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
      Nat.prod_primeFactors_pow_factorization hm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (h p (Nat.prime_of_mem_primeFactors hp))]

lemma partner_of_power {u v z d : ℕ} (hu : 0 < u) (hd : d ≠ 0) (hz : u * v = z ^ d) :
    Nat.ceilRoot d u ∣ z ∧ v = (Nat.ceilRoot d u ^ d / u) * (z / Nat.ceilRoot d u) ^ d := by
  have hdiv := (Nat.dvd_pow_iff_ceilRoot_dvd hd).mp (show u ∣ z^d from ⟨v,hz.symm⟩)
  refine ⟨hdiv, Nat.eq_of_mul_eq_mul_left hu ?_⟩
  rw [← mul_assoc, Nat.mul_div_cancel' (Nat.dvd_ceilRoot_pow hd), hz, ← mul_pow, Nat.mul_div_cancel' hdiv]

private lemma count_at_least_two {x p : ℕ} (hx : 2 ≤ x) (hp : 2 < p) :
    2 ≤ (x^p).primeCounting := by
  apply (by decide : 2 ≤ Nat.primeCounting (2^3)).trans
  apply Nat.monotone_primeCounting
  exact (Nat.pow_le_pow_left hx 3).trans (Nat.pow_le_pow_right (by omega) hp)

/-- At equal inputs, each specified base t leaves a finite range of inputs and exponents. -/
def H1 : Prop := ∀ p x t : ℕ, p.Prime → 2 < p → 2 ≤ x → 1 < t → t < x →
    x^4 ≤ 36*t^6 → (p : ℝ) < 16 * (x*x : ℝ) * Real.log (2*(x*x : ℝ)) →
    (x^p).primeCounting ≠ t^p

/-- For a fixed root, both inputs and the exponent are bounded, and the partner count is specified. -/
def H2 : Prop := ∀ z p x y : ℕ, p.Prime → 2 < p → 2 ≤ x → x < y →
    (x*y)^2 ≤ 36*z^3 → (p : ℝ) < 16 * (x*y : ℝ) * Real.log (2*(x*y : ℝ)) →
    let u := (x^p).primeCounting
    let b := Nat.ceilRoot p u
    b ∣ z → (y^p).primeCounting ≠ (b^p / u) * (z/b)^p

theorem main : H1 → H2 → OMA.R_oeis_a262700_R1.H3 := by
  intro diagonal distinct p x y hp hp2 hx hy
  let u := (x^p).primeCounting
  let v := (y^p).primeCounting
  have hu2 : 2 ≤ u := count_at_least_two hx hp2
  have hv2 : 2 ≤ v := count_at_least_two hy hp2
  have hu : 0 < u := by omega
  have hv : 0 < v := by omega
  by_contra h
  have hsum (q : ℕ) (hq : q.Prime) : p ∣ u.factorization q + v.factorization q := by
    by_contra hbad
    exact h ⟨q, hq, hbad⟩
  obtain ⟨z, hz⟩ : ∃ z : ℕ, u*v = z^p := by
    apply eq_power_of_factorization (Nat.mul_ne_zero hu.ne' hv.ne')
    intro q hq
    simpa [Nat.factorization_mul hu.ne' hv.ne'] using hsum q hq
  have hcut : (p : ℝ) < 16 * (x*y : ℝ) * Real.log (2*(x*y : ℝ)) := by
    apply lt_of_not_ge
    intro hc
    exact no_root_above_cutoff hx hy hp2 hc z hz
  have hzpos : 0 < z := by
    by_contra! hz0
    rw [show z = 0 by omega, zero_pow hp.ne_zero] at hz
    exact (Nat.mul_ne_zero hu.ne' hv.ne') hz
  have hsize := product_square_le_root_cube hx hy hp2 hzpos hz
  rcases lt_trichotomy x y with hxy | hxy | hyx
  · obtain ⟨hdiv, ht⟩ := partner_of_power hu hp.ne_zero hz
    exact distinct z p x y hp hp2 hx hxy hsize hcut hdiv ht
  · subst y
    have hall (q : ℕ) (hq : q.Prime) : p ∣ u.factorization q := by
      have hh : p ∣ 2 * u.factorization q := by simpa [two_mul, u, v] using hsum q hq
      exact (hp.dvd_mul.mp hh).resolve_left (fun htwo => (not_le.mpr hp2) (Nat.le_of_dvd (by decide) htwo))
    obtain ⟨t, ht⟩ := eq_power_of_factorization hu.ne' hall
    have ht1 : 1 < t := by
      by_contra! hsmall
      have hh := Nat.pow_le_pow_left hsmall p
      rw [one_pow, ← ht] at hh
      omega
    have htx : t < x := by
      by_contra! hlarge
      have hh : x^p ≤ u := (Nat.pow_le_pow_left hlarge p).trans_eq ht.symm
      exact (not_le.mpr (count_lt (pow_pos (show 0 < x by omega) p))) hh
    have hdiag : u*u = (t^2)^p := by rw [ht, pow_two, mul_pow]
    have hsize' := product_square_le_root_cube hx hx hp2 (show 0 < t^2 by positivity) hdiag
    have hbound : x^4 ≤ 36*t^6 := by convert hsize' using 1 <;> ring
    exact diagonal p x t hp hp2 hx ht1 htx hbound hcut ht
  · obtain ⟨hdiv, ht⟩ := partner_of_power hv hp.ne_zero ((Nat.mul_comm v u).trans hz)
    have hc : (p : ℝ) < 16 * (y*x : ℝ) * Real.log (2*(y*x : ℝ)) := by
      simpa only [mul_comm (y : ℝ) (x : ℝ)] using hcut
    exact distinct z p y x hp hp2 hy hyx (by simpa only [Nat.mul_comm y x] using hsize) hc hdiv ht

end OMA.R_oeis_a262700_R1_H3_R1
