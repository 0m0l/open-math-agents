import OMAStatements.S_oeis_a000521

-- Reduction oeis-a000521.R1
-- Credit: @UlteriorAI

/-!
# Perfect powers and strict log-concavity of the coefficients of the modular invariant j

Zhi-Wei Sun posed both questions in OEIS A000521 and MathOverflow 484846.
The first hypothesis only tests prime exponents surviving the valuations at
primes up to 31. The proof computes the first four coefficients from the
published formal series and excludes perfect powers at those four indices.

For the ratio assertion, the analytic input is the third-order remainder in
N. Brisebarre and G. Philibert, “Effective lower and upper bounds for the
Fourier coefficients of powers of the modular invariant j”, JRMS 20 (2005),
Theorem 1.3, as stated in Z. Li, arXiv:2506.19292, Lemma 2.1.
Li proves log-concavity in Theorem 3.1. Here an explicit bound on the second
difference of the square root shows directly that the third-order pointwise
error suffices for the strict comparison. The proof also gives the numerical
cutoff and checks the two boundary comparisons.
-/

namespace OMA.R_oeis_a000521_R1

open OMA.S_oeis_a000521 Real

/-- For an exponent surviving the tests at every prime through 31, find
a larger prime whose valuation excludes that exponent. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → ∀ l : ℕ, l.Prime →
  l ≤ max 2 (Nat.log 2 (a n).natAbs) →
  (∀ p : ℕ, p.Prime → p ≤ 31 → l ∣ (a n).natAbs.factorization p) →
  ∃ q : ℕ, q.Prime ∧ 31 < q ∧ ¬ l ∣ (a n).natAbs.factorization q

/-- The p = 3 remainder estimate of Brisebarre and Philibert for the published
Fourier coefficients, in the normalization of Li's Lemma 2.1. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n →
  let x := (n : ℝ)
  let s := Real.sqrt x
  let scale := Real.exp (4 * Real.pi * s - (3 / 4) * Real.log x - Real.log 2 / 2)
  let d := 1 - (3 / (32 * Real.pi)) / s - (15 / (2048 * Real.pi ^ 2)) / x
  |(a n : ℝ) / scale - d| ≤
    (105 / (128 * Real.sqrt 2 * (4 * Real.pi) ^ 3)) / (x * s) +
      62 * Real.sqrt 2 * Real.exp (-(2 * Real.pi * s))

theorem prime_exponent_of_power {z m : ℤ} {k : ℕ} (hk : 2 ≤ k) (hz : z = m ^ k) :
    ∃ l : ℕ, l.Prime ∧ l ≤ max 2 (Nat.log 2 z.natAbs) ∧ ∀ p, l ∣ z.natAbs.factorization p := by
  have hmag : z.natAbs = m.natAbs ^ k := by simp [hz, Int.natAbs_pow]
  by_cases hm : 2 ≤ m.natAbs
  · have hlog : k ≤ Nat.log 2 z.natAbs := by
      apply Nat.le_log_of_pow_le (by decide)
      rw [hmag]
      exact Nat.pow_le_pow_left hm k
    refine ⟨k.minFac, Nat.minFac_prime (by omega),
      (Nat.minFac_le (by omega)).trans (hlog.trans (le_max_right _ _)), ?_⟩
    intro p
    rw [hmag, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    exact (Nat.minFac_dvd k).trans (dvd_mul_right _ _)
  · refine ⟨2, Nat.prime_two, le_max_left _ _, ?_⟩
    intro p
    rcases (show m.natAbs = 0 ∨ m.natAbs = 1 by omega) with hm | hm <;>
      simp [hmag, hm, Nat.ne_of_gt (show 0 < k by omega)]

section InitialCoefficients

open PowerSeries

private def conv (f g : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

private noncomputable def seriesCoeffs (f : PowerSeries ℤ) (n : ℕ) := coeff n f

private theorem seriesCoeffs_mul (f g : PowerSeries ℤ) :
    seriesCoeffs (f * g) = conv (seriesCoeffs f) (seriesCoeffs g) := by
  funext n
  rw [seriesCoeffs, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

private def cubeSeq (f : ℕ → ℤ) := conv (conv f f) f
private def sqSeq (f : ℕ → ℤ) := conv f f
private def pow24Seq (f : ℕ → ℤ) := cubeSeq (sqSeq (sqSeq (sqSeq f)))

private theorem seriesCoeffs_cube (f : PowerSeries ℤ) :
    seriesCoeffs (f ^ 3) = cubeSeq (seriesCoeffs f) := by
  rw [show f ^ 3 = f * f * f by ring, seriesCoeffs_mul, seriesCoeffs_mul, cubeSeq]

private theorem seriesCoeffs_sq (f : PowerSeries ℤ) :
    seriesCoeffs (f ^ 2) = sqSeq (seriesCoeffs f) := by
  rw [pow_two, seriesCoeffs_mul, sqSeq]

private theorem seriesCoeffs_pow24 (f : PowerSeries ℤ) :
    seriesCoeffs (f ^ 24) = pow24Seq (seriesCoeffs f) := by
  rw [show f ^ 24 = (((f ^ 2) ^ 2) ^ 2) ^ 3 by ring, seriesCoeffs_cube,
    seriesCoeffs_sq, seriesCoeffs_sq, seriesCoeffs_sq, pow24Seq]

private def unitSeq (n : ℕ) : ℤ := if n = 0 then 1 else 0

private def eulerPrefix : ℕ → ℕ → ℤ
  | 0 => unitSeq
  | r + 1 => conv (eulerPrefix r)
      (pow24Seq fun n => unitSeq n - if n = r + 1 then 1 else 0)

private theorem eulerPrefix_spec (r : ℕ) :
    seriesCoeffs (∏ k ∈ Finset.range r, (1 - X ^ (k + 1) : PowerSeries ℤ) ^ 24) =
      eulerPrefix r := by
  induction r with
  | zero =>
    funext n
    simp [seriesCoeffs, eulerPrefix, unitSeq, coeff_one]
  | succ r ih =>
    rw [Finset.prod_range_succ, seriesCoeffs_mul, ih, seriesCoeffs_pow24, eulerPrefix]
    congr 2
    funext n
    simp [seriesCoeffs, map_sub, unitSeq, coeff_one, coeff_X_pow]

private def denSeq (n : ℕ) := eulerPrefix n n

private theorem denSeq_spec : seriesCoeffs D = denSeq := by
  funext n
  simpa [D, seriesCoeffs, denSeq] using congrFun (eulerPrefix_spec n) n

private def e4Seq (n : ℕ) : ℤ :=
  if n = 0 then 1 else 240 * (∑ d ∈ n.divisors, d ^ 3 : ℕ)

private theorem e4Seq_spec : seriesCoeffs E4 = e4Seq := by
  funext n
  simp [E4, seriesCoeffs, e4Seq, ArithmeticFunction.sigma_apply]

private theorem coefficient_identity (n : ℕ) :
    conv (seriesCoeffs qj) denSeq n = cubeSeq e4Seq n := by
  have h0 : constantCoeff D = (↑(1 : ℤˣ) : ℤ) := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    change seriesCoeffs D 0 = _
    rw [denSeq_spec]
    decide
  have h : qj * D = E4 ^ 3 := by
    rw [qj, mul_assoc, mul_comm (invOfUnit D 1) D, mul_invOfUnit D 1 h0, mul_one]
  have heq := congrArg seriesCoeffs h
  rw [seriesCoeffs_mul, denSeq_spec, seriesCoeffs_cube, e4Seq_spec] at heq
  exact congrFun heq n

/-- A proposed prefix of q*j is certified by multiplying back by the denominator. -/
private theorem certify_prefix {N : ℕ} (v : ℕ → ℤ)
    (h : ∀ i : Fin N, conv v denSeq i = cubeSeq e4Seq i) :
    ∀ n < N, seriesCoeffs qj n = v n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have he := (coefficient_identity n).trans (h ⟨n, hn⟩).symm
    have hs : ∑ i ∈ Finset.range n, seriesCoeffs qj i * denSeq (n - i) =
        ∑ i ∈ Finset.range n, v i * denSeq (n - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [ih i hi' (hi'.trans hn)]
    have hd : denSeq 0 = 1 := by decide
    simpa only [conv, Finset.sum_range_succ, Nat.sub_self, hd, mul_one, hs,
      add_right_inj] using he

private def firstCoeffs : ℕ → ℤ
  | 0 => 1
  | 1 => 744
  | 2 => 196884
  | 3 => 21493760
  | 4 => 864299970
  | _ => 0

theorem first_values : a 0 = 744 ∧ a 1 = 196884 ∧ a 2 = 21493760 ∧ a 3 = 864299970 := by
  have h := certify_prefix (N := 5) firstCoeffs (by decide)
  exact ⟨h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide)⟩

end InitialCoefficients

private theorem no_power (h : H1) (n : ℕ) :
    ¬ ∃ (m : ℤ) (k : ℕ), 2 ≤ k ∧ a n = m ^ k := by
  rintro ⟨m, k, hk, he⟩
  obtain ⟨l, hl, hbound, hall⟩ := prime_exponent_of_power hk he
  by_cases hn : 4 ≤ n
  · obtain ⟨q, _, _, hq⟩ := h n hn l hl hbound (fun p _ _ => hall p)
    exact hq (hall q)
  · have hd := Nat.dvd_gcd (hall 2) (Nat.dvd_gcd (hall 3) (hall 5))
    have hn' : n ≤ 3 := by omega
    have hg : ((a n).natAbs.factorization 2).gcd
        (((a n).natAbs.factorization 3).gcd ((a n).natAbs.factorization 5)) = 1 := by
      obtain ⟨h₀, h₁, h₂, h₃⟩ := first_values
      interval_cases n <;> simp only [h₀, h₁, h₂, h₃,
        Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_three,
        Nat.factorization_def _ (by decide : Nat.Prime 5)] <;> decide +kernel
    exact hl.not_dvd_one (hg ▸ hd)

/-- Logarithm of the leading Petersson–Rademacher factor. -/
private noncomputable def logScale (x : ℝ) : ℝ :=
  4 * π * √x - (3 / 4) * log x - log 2 / 2

/-- The first three terms in the normalized coefficient expansion. -/
private noncomputable def correction (x : ℝ) : ℝ :=
  1 - (3 / (32 * π)) / √x - (15 / (2048 * π ^ 2)) / x

private noncomputable def center (x : ℝ) := logScale x + log (correction x)
private noncomputable def radius (x : ℝ) := 1 / (8 * x * √x)

/-- After the first three terms the exponentially small part of the remainder,
times x^(3/2), is uniformly bounded starting at x = 2. -/
private theorem exponential_tail {x : ℝ} (hx : 2 ≤ x) :
    62 * √2 * exp (-(2 * π * √x)) ≤ (3 / 50) / (x * √x) := by
  let t := √x
  have ht : 0 < t := Real.sqrt_pos.2 (by linarith)
  have ht₂ : t ^ 2 = x := Real.sq_sqrt (by linarith)
  have htlow : 7 / 5 ≤ t := (Real.lt_sqrt_of_sq_lt (by linarith : (7 / 5 : ℝ) ^ 2 < x)).le
  have base : (161 / 10 : ℝ) ≤ exp (14 / 5) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := 14 / 5) (by norm_num) 10)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hlin : 23 / 2 * t ≤ exp (2 * t) := calc
    _ ≤ (161 / 10) * (2 * t - 14 / 5 + 1) := by linarith
    _ ≤ exp (14 / 5) * exp (2 * t - 14 / 5) :=
      mul_le_mul base (Real.add_one_le_exp _) (by linarith) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring
  have hexp : 1500 * (x * t) ≤ exp (2 * π * t) := calc
    _ ≤ (23 / 2 * t) ^ 3 := by rw [← ht₂]; nlinarith only [pow_nonneg ht.le 3]
    _ ≤ (exp (2 * t)) ^ 3 := pow_le_pow_left₀ (by positivity) hlin _
    _ = exp (3 * (2 * t)) := by simpa using (Real.exp_nat_mul (2 * t) 3).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right Real.pi_gt_three.le ht.le])
  have hc : 62 * √2 ≤ 90 := by
    have : √(2 : ℝ) ≤ 45 / 31 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  change 62 * √2 * exp (-(2 * π * t)) ≤ (3 / 50) / (x * t)
  rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by positivity)]
  linarith only [hexp, mul_le_mul_of_nonneg_right hc (show 0 ≤ x * t by positivity)]

private theorem third_coefficient_bound : 105 / (128 * √2 * (4 * π) ^ 3) ≤ (1 / 1000 : ℝ) := by
  have h := Real.pi_gt_three
  have hs : 1 ≤ √(2 : ℝ) := Real.one_lt_sqrt_two.le
  have hc : (12 : ℝ) ^ 3 ≤ (4 * π) ^ 3 := by gcongr; linarith
  rw [div_le_iff₀ (by positivity)]
  have hd : (128 : ℝ) * 1 * 12 ^ 3 ≤ 128 * √2 * (4 * π) ^ 3 := by gcongr
  linarith only [hd]

private theorem uniform_remainder (h : H2) (n : ℕ) (hn : 2 ≤ n) :
    |(a n : ℝ) / exp (logScale n) - correction n| ≤ 1 / (16 * (n : ℝ) * √(n : ℝ)) := by
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hsmall := div_le_div_of_nonneg_right third_coefficient_bound
    (show 0 ≤ (n : ℝ) * √(n : ℝ) by positivity)
  have hbound := add_le_add hsmall (exponential_tail hx)
  apply (h n hn).trans
  apply hbound.trans
  have hp : 0 < (n : ℝ) * √(n : ℝ) := by positivity
  rw [show 16 * (n : ℝ) * √(n : ℝ) = 16 * ((n : ℝ) * √(n : ℝ)) by ring]
  rw [← add_div]
  calc
    _ ≤ (1 / 16 : ℝ) / ((n : ℝ) * √(n : ℝ)) :=
      div_le_div_of_nonneg_right (by norm_num : (1 / 1000 + 3 / 50 : ℝ) ≤ 1 / 16) hp.le
    _ = _ := by ring

private theorem correction_lower {x : ℝ} (hx : 2 ≤ x) : 3 / 4 ≤ correction x := by
  have hπ := Real.pi_gt_three
  have hx' : 0 < x := by linarith
  have hs : 1 ≤ √x := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ x by linarith)
    simpa using this
  have ha : 3 / (32 * π) / √x ≤ 1 / 8 := by
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hs Real.pi_pos.le]
  have hb : 15 / (2048 * π ^ 2) / x ≤ 1 / 8 := by
    rw [div_le_iff₀ hx', div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg π), sq_nonneg (π - 3)]
  unfold correction
  linarith

/-- On [1/2, infinity), log changes by at most twice the change of argument. -/
private theorem log_change {x y : ℝ} (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y)
    {e : ℝ} (he : |x - y| ≤ e) : |log x - log y| ≤ 2 * e := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  have he' : 0 ≤ e := (abs_nonneg _).trans he
  obtain ⟨h₁, h₂⟩ := abs_le.mp he
  have upper {u v : ℝ} (hu : 0 < u) (hv : 1 / 2 ≤ v) (hd : u - v ≤ e) :
      log u - log v ≤ 2 * e := by
    have hv' : 0 < v := by linarith
    rw [← Real.log_div hu.ne' hv'.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hu hv')).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hv']
    nlinarith [mul_le_mul_of_nonneg_left hv he']
  exact abs_le.mpr ⟨by linarith [upper hy' hx (by linarith)], upper hx' hy h₂⟩

private theorem log_band (hb : H2) {n : ℕ} (hn : 2 ≤ n) :
    0 < (a n : ℝ) ∧ |log (a n : ℝ) - center n| ≤ radius n := by
  have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 1 ≤ √(n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by linarith)
  have hp : 0 < 16 * (n : ℝ) * √(n : ℝ) := by positivity
  have het : 1 / (16 * (n : ℝ) * √(n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hs (show 0 ≤ (n : ℝ) by positivity)]
  have hb' := uniform_remainder hb n hn
  have hc := correction_lower hx
  have hy : 1 / 2 ≤ (a n : ℝ) / exp (logScale n) := by
    have := (abs_le.mp hb').1
    linarith
  have hy' : 0 < (a n : ℝ) / exp (logScale n) := by linarith
  have ha := (div_pos_iff_of_pos_right (exp_pos _)).mp hy'
  refine ⟨ha, ?_⟩
  have hh := log_change hy (by linarith : 1 / 2 ≤ correction n) hb'
  rw [Real.log_div ha.ne' (exp_pos _).ne', Real.log_exp] at hh
  convert hh using 1
  · unfold center
    congr 1
    ring
  · unfold radius
    ring

private theorem sqrt_gap {x : ℝ} (hx : 0 < x) :
    1 / (4 * (√(x + 2)) ^ 3) ≤ 2 * √(x + 1) - √x - √(x + 2) := by
  let u := √x
  let v := √(x + 1)
  let w := √(x + 2)
  change 1 / (4 * w ^ 3) ≤ 2 * v - u - w
  have hu : 0 < u := Real.sqrt_pos.2 hx
  have hv : 0 < v := Real.sqrt_pos.2 (by linarith)
  have hw : 0 < w := Real.sqrt_pos.2 (by linarith)
  have hu₂ : u ^ 2 = x := Real.sq_sqrt hx.le
  have hv₂ : v ^ 2 = x + 1 := Real.sq_sqrt (by linarith)
  have hw₂ : w ^ 2 = x + 2 := Real.sq_sqrt (by linarith)
  have huw : u ≤ w := Real.sqrt_le_sqrt (by linarith)
  have hvw : v ≤ w := Real.sqrt_le_sqrt (by linarith)
  have hvu : (v - u) * (v + u) = 1 := by nlinarith
  have hwv : (w - v) * (w + v) = 1 := by nlinarith
  have hwu : (w - u) * (w + u) = 2 := by nlinarith
  have hid : 2 * v - u - w = 2 / ((v + u) * (w + v) * (w + u)) := by
    apply (eq_div_iff (by positivity)).2
    calc
      _ = ((v - u) * (v + u) * (w + v) - (w - v) * (w + v) * (v + u)) * (w + u) := by ring
      _ = (w - u) * (w + u) := by rw [hvu, hwv]; ring
      _ = 2 := hwu
  rw [hid, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ 1 * ((w + w) * (w + w) * (w + w)) := by gcongr
    _ = _ := by ring

private theorem log_gap {x : ℝ} (hx : 0 < x) :
    2 * log (x + 1) - log x - log (x + 2) ≤ 1 / (x * (x + 2)) := by
  have h₁ : 0 < x + 1 := by linarith
  have h₂ : 0 < x + 2 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos h₁) (mul_pos hx h₂))
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul hx.ne' h₂.ne'] at h
  convert h using 1 <;> push_cast <;> field_simp <;> ring

private theorem reciprocal_midpoint {u v w : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) (hm : u + w ≤ 2 * v) :
    2 / v ≤ 1 / u + 1 / w := by
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ u + w by positivity),
    sq_nonneg (u - w)]

private theorem correction_midpoint {x : ℝ} (hx : 2 ≤ x) :
    correction x + correction (x + 2) ≤ 2 * correction (x + 1) := by
  have hx' : 0 < x := by linarith
  have hgap := sqrt_gap hx'
  have hm : √x + √(x + 2) ≤ 2 * √(x + 1) := by
    have : 0 ≤ 1 / (4 * (√(x + 2)) ^ 3) := by positivity
    linarith
  have hs := reciprocal_midpoint (Real.sqrt_pos.2 hx')
    (Real.sqrt_pos.2 (show 0 < x + 1 by linarith)) (Real.sqrt_pos.2 (show 0 < x + 2 by linarith)) hm
  have hn := reciprocal_midpoint hx' (show 0 < x + 1 by linarith)
    (show 0 < x + 2 by linarith) (show x + (x + 2) ≤ 2 * (x + 1) by linarith)
  have hA := mul_le_mul_of_nonneg_left hs (show 0 ≤ 3 / (32 * π) by positivity)
  have hB := mul_le_mul_of_nonneg_left hn (show 0 ≤ 15 / (2048 * π ^ 2) by positivity)
  unfold correction
  simp only [div_eq_mul_inv] at hA hB ⊢
  linear_combination hA + hB

private theorem log_correction_midpoint {x : ℝ} (hx : 2 ≤ x) :
    log (correction x) + log (correction (x + 2)) ≤ 2 * log (correction (x + 1)) := by
  have hu := correction_lower hx
  have hv := correction_lower (show 2 ≤ x + 1 by linarith)
  have hw := correction_lower (show 2 ≤ x + 2 by linarith)
  have hm := correction_midpoint hx
  have hprod : correction x * correction (x + 2) ≤ correction (x + 1) ^ 2 := by
    nlinarith [sq_nonneg (correction x - correction (x + 2)),
      mul_self_le_mul_self (show 0 ≤ correction x + correction (x + 2) by linarith) hm]
  have h := Real.log_le_log (show 0 < correction x * correction (x + 2) by
    exact mul_pos (by linarith) (by linarith)) hprod
  simpa only [Real.log_mul (by linarith : correction x ≠ 0)
    (by linarith : correction (x + 2) ≠ 0), Real.log_pow, Nat.cast_ofNat] using h

private theorem radius_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    radius y ≤ radius x := by
  have hy := hx.trans_le hxy
  unfold radius
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

/-- The second difference of the center dominates the total of all three errors. -/
private theorem band_separation {x : ℝ} (hx : 2 ≤ x) :
    radius x + 2 * radius (x + 1) + radius (x + 2) <
      2 * center (x + 1) - center x - center (x + 2) := by
  have hx' : 0 < x := by linarith
  let w := √(x + 2)
  have hw : 0 < w := Real.sqrt_pos.2 (by linarith)
  have hw₂ : w ^ 2 = x + 2 := Real.sq_sqrt (by linarith)
  have hs : 0 < √x := Real.sqrt_pos.2 hx'
  have hs₂ := Real.sq_sqrt hx'.le
  have hquad := mul_nonneg (show 0 ≤ x - 2 by linarith) (show 0 ≤ x + 1 by linarith)
  have hwx : w ≤ x := Real.sqrt_le_iff.mpr ⟨hx'.le, by nlinarith⟩
  have hws : w ≤ 3 / 2 * √x :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  have hw₃ : w ^ 3 ≤ 3 * (x * √x) := calc
    w ^ 3 = (x + 2) * w := by rw [← hw₂]; ring
    _ ≤ (2 * x) * (3 / 2 * √x) := mul_le_mul (by linarith) hws hw.le (by positivity)
    _ = _ := by ring
  have he : radius x ≤ (3 / 8) / w ^ 3 := by
    unfold radius
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [hw₃]
  have hlog : 1 / (x * (x + 2)) ≤ 1 / w ^ 3 := by
    apply one_div_le_one_div_of_le (by positivity)
    calc
      w ^ 3 = w * (x + 2) := by rw [← hw₂]; ring
      _ ≤ x * (x + 2) := by gcongr
  have hsqrt := mul_le_mul_of_nonneg_left (sqrt_gap hx') (show 0 ≤ 4 * π by positivity)
  change 4 * π * (1 / (4 * w ^ 3)) ≤ _ at hsqrt
  have hpi : 3 / w ^ 3 < 4 * π * (1 / (4 * w ^ 3)) := by
    calc
      _ < π / w ^ 3 := (div_lt_div_iff_of_pos_right (by positivity)).2 Real.pi_gt_three
      _ = _ := by ring
  have hmid := log_correction_midpoint hx
  have hlogs := (log_gap hx').trans hlog
  have he₁ := radius_antitone hx' (show x ≤ x + 1 by linarith)
  have he₂ := radius_antitone hx' (show x ≤ x + 2 by linarith)
  have hwpos : 0 < 1 / w ^ 3 := by positivity
  unfold center logScale
  linear_combination (hpi.trans_le hsqrt) + hmid + (3 / 4) * hlogs + 4 * he +
    2 * he₁ + he₂ + (3 / 4) * hwpos

private theorem tail_ratios (hb : H2) (n : ℕ) (hn : 2 ≤ n) :
    (a (n + 2) : ℚ) / a (n + 1) < (a (n + 1) : ℚ) / a n := by
  obtain ⟨hp₀, b₀⟩ := log_band hb hn
  obtain ⟨hp₁, b₁⟩ := log_band hb (n := n + 1) (by omega)
  obtain ⟨hp₂, b₂⟩ := log_band hb (n := n + 2) (by omega)
  push_cast at b₁ b₂
  have hgap := band_separation (x := n) (by exact_mod_cast hn)
  have hl : log ((a (n + 2) : ℝ) / a (n + 1)) < log ((a (n + 1) : ℝ) / a n) := by
    rw [Real.log_div hp₂.ne' hp₁.ne', Real.log_div hp₁.ne' hp₀.ne']
    linarith only [(abs_le.mp b₀).2, (abs_le.mp b₁).1, (abs_le.mp b₂).2, hgap]
  have hr := (Real.log_lt_log_iff (div_pos hp₂ hp₁) (div_pos hp₁ hp₀)).mp hl
  exact_mod_cast hr

/-- A pointwise third-order remainder suffices at every index, including the
two initial comparisons certified from the defining series. -/
theorem ratio_of_remainder (h : H2) (n : ℕ) :
    (a (n + 2) : ℚ) / a (n + 1) < (a (n + 1) : ℚ) / a n := by
  by_cases hn : 2 ≤ n
  · exact tail_ratios h n hn
  · obtain ⟨h₀, h₁, h₂, h₃⟩ := first_values
    have hn' : n ≤ 1 := by omega
    interval_cases n <;> norm_num [h₀, h₁, h₂, h₃]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000521.main := by
  intro h₁ h₂
  exact ⟨no_power h₁, ratio_of_remainder h₂⟩

end OMA.R_oeis_a000521_R1
