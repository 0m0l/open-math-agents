import OMAReductions.R_OeisA111114_conjecture_R2
import Mathlib.NumberTheory.Chebyshev

/-!
Proof of `OeisA111114.conjecture.R2.H1` via Chebyshev's `30n` factorial ratio.

The ratio `A(n) / B(n) = (30n)! n! / ((15n)! (10n)! (6n)!)` is an integer dividing
`Chebyshev.lcmUpto (30n)` (each `p`-adic Legendre summand lies in `{0, 1}`), while
elementary factorial comparison gives `2 ^ (35 * (n - 9)) * B(n) ≤ A(n)` for `n ≥ 9`.
Hence `2 ^ (35 * (n - 9)) ≤ Chebyshev.lcmUpto (30n)`, which via `Chebyshev.psi_eq_log_lcmUpto`
and `Chebyshev.psi_le_primeCounting_mul_log` yields `π(N) * log N ≥ (23 / 20) * N * log 2`
for all `N ≥ 30000`. Applying this twice at `2^k` and `k^2 * π(2^k)` cancels `log 2`
completely and proves `2^k ≤ π(k^2 * π(2^k))` for all `k ≥ 70`.
-/

-- Credit: @Typelin

open Finset Filter

private lemma cheb30_step (n d : ℕ) (hd : 0 < d) :
    15 * n / d + 10 * n / d + 6 * n / d ≤ 30 * n / d + n / d ∧
    30 * n / d + n / d ≤ 15 * n / d + 10 * n / d + 6 * n / d + 1 := by
  have hdiv := Nat.div_add_mod n d
  have hr : n % d < d := Nat.mod_lt n hd
  have hmul : ∀ c : ℕ, c * n / d = c * (n % d) / d + c * (n / d) := by
    intro c
    have h1 : c * n = c * (n % d) + d * (c * (n / d)) := by
      calc c * n = c * (d * (n / d) + n % d) := by rw [hdiv]
        _ = c * (n % d) + d * (c * (n / d)) := by ring
    rw [h1, Nat.add_mul_div_left _ _ hd]
  have ht_lt : 30 * (n % d) / d < 30 := by
    rw [Nat.div_lt_iff_lt_mul hd]
    omega
  have ht2 : 15 * (n % d) / d = (30 * (n % d) / d) / 2 := by
    rw [Nat.div_div_eq_div_mul, mul_comm d 2, show 30 * (n % d) = 2 * (15 * (n % d)) by ring,
      Nat.mul_div_mul_left _ _ (by norm_num)]
  have ht3 : 10 * (n % d) / d = (30 * (n % d) / d) / 3 := by
    rw [Nat.div_div_eq_div_mul, mul_comm d 3, show 30 * (n % d) = 3 * (10 * (n % d)) by ring,
      Nat.mul_div_mul_left _ _ (by norm_num)]
  have ht5 : 6 * (n % d) / d = (30 * (n % d) / d) / 5 := by
    rw [Nat.div_div_eq_div_mul, mul_comm d 5, show 30 * (n % d) = 5 * (6 * (n % d)) by ring,
      Nat.mul_div_mul_left _ _ (by norm_num)]
  have hfin : ∀ t < 30, t / 2 + t / 3 + t / 5 ≤ t ∧ t ≤ t / 2 + t / 3 + t / 5 + 1 := by
    decide
  have h0 := hfin (30 * (n % d) / d) ht_lt
  rw [hmul 30, hmul 15, hmul 10, hmul 6, ht2, ht3, ht5]
  omega

private lemma cheb30_dvd (n : ℕ) :
    (15 * n).factorial * (10 * n).factorial * (6 * n).factorial ∣
      (30 * n).factorial * n.factorial ∧
    (30 * n).factorial * n.factorial ∣
      (15 * n).factorial * (10 * n).factorial * (6 * n).factorial *
        Nat.lcmUpto (30 * n) := by
  have hA0 : (30 * n).factorial * n.factorial ≠ 0 := by positivity
  have hB0 : (15 * n).factorial * (10 * n).factorial * (6 * n).factorial ≠ 0 := by positivity
  have hL0 : Nat.lcmUpto (30 * n) ≠ 0 := Nat.lcmUpto_ne_zero (30 * n)
  have hval : ∀ p : ℕ, p.Prime →
      ((15 * n).factorial * (10 * n).factorial * (6 * n).factorial).factorization p ≤
        ((30 * n).factorial * n.factorial).factorization p ∧
      ((30 * n).factorial * n.factorial).factorization p ≤
        ((15 * n).factorial * (10 * n).factorial * (6 * n).factorial *
          Nat.lcmUpto (30 * n)).factorization p := by
    intro p hp
    have : Fact p.Prime := ⟨hp⟩
    set b := Nat.log p (30 * n) + 1
    have hlog : ∀ m : ℕ, m ≤ 30 * n → Nat.log p m < b := fun m hm =>
      Nat.lt_succ_of_le (Nat.log_mono_right hm)
    have hfac : ∀ m : ℕ, m ≤ 30 * n →
        m.factorial.factorization p = ∑ i ∈ Finset.Ico 1 b, m / p ^ i := by
      intro m hm
      rw [Nat.factorization_def _ hp, padicValNat_factorial (hlog m hm)]
    rw [Nat.factorization_mul hB0 hL0, Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul (by positivity) (by positivity)]
    simp only [Finsupp.coe_add, Pi.add_apply]
    rw [hfac (30 * n) le_rfl, hfac n (by omega), hfac (15 * n) (by omega),
      hfac (10 * n) (by omega), hfac (6 * n) (by omega),
      Nat.factorization_lcmUpto (30 * n) hp]
    have hcard : Nat.log p (30 * n) = ∑ _i ∈ Finset.Ico 1 b, (1 : ℕ) := by
      simp [b]
    rw [hcard, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    constructor
    · exact Finset.sum_le_sum fun i _ => (cheb30_step n (p ^ i) (pow_pos hp.pos i)).1
    · exact Finset.sum_le_sum fun i _ => (cheb30_step n (p ^ i) (pow_pos hp.pos i)).2
  constructor
  · rw [← Nat.factorization_prime_le_iff_dvd hB0 hA0]
    exact fun p hp => (hval p hp).1
  · rw [← Nat.factorization_prime_le_iff_dvd hA0 (mul_ne_zero hB0 hL0)]
    exact fun p hp => (hval p hp).2

private lemma factorial_add_eq_mul_prod (m c : ℕ) :
    (m + c).factorial = m.factorial * ∏ i ∈ Finset.Icc 1 c, (m + i) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hIcc : Finset.Icc 1 (c + 1) = insert (c + 1) (Finset.Icc 1 c) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnm : c + 1 ∉ Finset.Icc 1 c := by simp
    rw [← add_assoc, Nat.factorial_succ, ih, hIcc, Finset.prod_insert hnm]
    ring

private lemma prod_Icc_le_pow (c n : ℕ) :
    ∏ i ∈ Finset.Icc 1 c, (c * n + i) ≤ (c * (n + 1)) ^ c := by
  calc ∏ i ∈ Finset.Icc 1 c, (c * n + i)
      ≤ ∏ _i ∈ Finset.Icc 1 c, (c * (n + 1)) := by
        refine Finset.prod_le_prod' fun i hi => ?_
        have hi' := Finset.mem_Icc.mp hi
        rw [Nat.mul_add, mul_one]
        omega
    _ = (c * (n + 1)) ^ c := by simp

private lemma pow_le_prod_Icc (c n : ℕ) :
    (c * n) ^ c ≤ ∏ i ∈ Finset.Icc 1 c, (c * n + i) := by
  calc (c * n) ^ c
      = ∏ _i ∈ Finset.Icc 1 c, (c * n) := by simp
    _ ≤ ∏ i ∈ Finset.Icc 1 c, (c * n + i) :=
        Finset.prod_le_prod' fun i _ => Nat.le_add_right _ _

private lemma cheb30_ratio_step (n : ℕ) (hn : 9 ≤ n) :
    2 ^ 35 *
      ((15 * (n + 1)).factorial * (10 * (n + 1)).factorial * (6 * (n + 1)).factorial) *
      ((30 * n).factorial * n.factorial) ≤
    ((30 * (n + 1)).factorial * (n + 1).factorial) *
      ((15 * n).factorial * (10 * n).factorial * (6 * n).factorial) := by
  have h15 : (15 * (n + 1)).factorial =
      (15 * n).factorial * ∏ i ∈ Finset.Icc 1 15, (15 * n + i) := by
    rw [show 15 * (n + 1) = 15 * n + 15 by ring]
    exact factorial_add_eq_mul_prod (15 * n) 15
  have h10 : (10 * (n + 1)).factorial =
      (10 * n).factorial * ∏ i ∈ Finset.Icc 1 10, (10 * n + i) := by
    rw [show 10 * (n + 1) = 10 * n + 10 by ring]
    exact factorial_add_eq_mul_prod (10 * n) 10
  have h6 : (6 * (n + 1)).factorial =
      (6 * n).factorial * ∏ i ∈ Finset.Icc 1 6, (6 * n + i) := by
    rw [show 6 * (n + 1) = 6 * n + 6 by ring]
    exact factorial_add_eq_mul_prod (6 * n) 6
  have h30 : (30 * (n + 1)).factorial =
      (30 * n).factorial * ∏ i ∈ Finset.Icc 1 30, (30 * n + i) := by
    rw [show 30 * (n + 1) = 30 * n + 30 by ring]
    exact factorial_add_eq_mul_prod (30 * n) 30
  have h1 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
  have hmain :
      2 ^ 35 *
        ((∏ i ∈ Finset.Icc 1 15, (15 * n + i)) *
          (∏ i ∈ Finset.Icc 1 10, (10 * n + i)) *
          (∏ i ∈ Finset.Icc 1 6, (6 * n + i))) ≤
      (∏ i ∈ Finset.Icc 1 30, (30 * n + i)) * (n + 1) := by
    have hU :
        (∏ i ∈ Finset.Icc 1 15, (15 * n + i)) *
          (∏ i ∈ Finset.Icc 1 10, (10 * n + i)) *
          (∏ i ∈ Finset.Icc 1 6, (6 * n + i)) ≤
        (15 * (n + 1)) ^ 15 * (10 * (n + 1)) ^ 10 * (6 * (n + 1)) ^ 6 :=
      Nat.mul_le_mul (Nat.mul_le_mul (prod_Icc_le_pow 15 n) (prod_Icc_le_pow 10 n))
        (prod_Icc_le_pow 6 n)
    have hL : (30 * n) ^ 30 * (n + 1) ≤ (∏ i ∈ Finset.Icc 1 30, (30 * n + i)) * (n + 1) :=
      Nat.mul_le_mul_right (n + 1) (pow_le_prod_Icc 30 n)
    have hcore : 2 ^ 35 * ((15 * (n + 1)) ^ 15 * (10 * (n + 1)) ^ 10 * (6 * (n + 1)) ^ 6) ≤
        (30 * n) ^ 30 * (n + 1) := by
      have hratio : 9 ^ 30 * (n + 1) ^ 30 ≤ 10 ^ 30 * n ^ 30 := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left (by omega) 30
      have hnum : 2 ^ 35 * (15 ^ 15 * 10 ^ 10 * 6 ^ 6) * 10 ^ 30 ≤ 30 ^ 30 * 9 ^ 30 := by
        norm_num
      have hmul9 : 9 ^ 30 * (2 ^ 35 * (15 ^ 15 * 10 ^ 10 * 6 ^ 6) * (n + 1) ^ 30) ≤
          9 ^ 30 * (30 ^ 30 * n ^ 30) := by
        calc 9 ^ 30 * (2 ^ 35 * (15 ^ 15 * 10 ^ 10 * 6 ^ 6) * (n + 1) ^ 30)
            = 2 ^ 35 * (15 ^ 15 * 10 ^ 10 * 6 ^ 6) * (9 ^ 30 * (n + 1) ^ 30) := by ring
          _ ≤ 2 ^ 35 * (15 ^ 15 * 10 ^ 10 * 6 ^ 6) * (10 ^ 30 * n ^ 30) :=
              Nat.mul_le_mul_left _ hratio
          _ = (2 ^ 35 * (15 ^ 15 * 10 ^ 10 * 6 ^ 6) * 10 ^ 30) * n ^ 30 := by ring
          _ ≤ (30 ^ 30 * 9 ^ 30) * n ^ 30 := Nat.mul_le_mul_right _ hnum
          _ = 9 ^ 30 * (30 ^ 30 * n ^ 30) := by ring
      have hbase := Nat.le_of_mul_le_mul_left hmul9 (by positivity : 0 < 9 ^ 30)
      have hstep := Nat.mul_le_mul_right (n + 1) hbase
      calc 2 ^ 35 * ((15 * (n + 1)) ^ 15 * (10 * (n + 1)) ^ 10 * (6 * (n + 1)) ^ 6)
          = (2 ^ 35 * (15 ^ 15 * 10 ^ 10 * 6 ^ 6) * (n + 1) ^ 30) * (n + 1) := by ring
        _ ≤ (30 ^ 30 * n ^ 30) * (n + 1) := hstep
        _ = (30 * n) ^ 30 * (n + 1) := by ring
    exact (Nat.mul_le_mul_left (2 ^ 35) hU).trans (hcore.trans hL)
  rw [h15, h10, h6, h30, h1]
  have hfinal := Nat.mul_le_mul_right
    ((30 * n).factorial * n.factorial * ((15 * n).factorial * (10 * n).factorial * (6 * n).factorial))
    hmain
  calc _ = (2 ^ 35 *
        ((∏ i ∈ Finset.Icc 1 15, (15 * n + i)) *
          (∏ i ∈ Finset.Icc 1 10, (10 * n + i)) *
          (∏ i ∈ Finset.Icc 1 6, (6 * n + i)))) *
        ((30 * n).factorial * n.factorial *
          ((15 * n).factorial * (10 * n).factorial * (6 * n).factorial)) := by ring
    _ ≤ ((∏ i ∈ Finset.Icc 1 30, (30 * n + i)) * (n + 1)) *
        ((30 * n).factorial * n.factorial *
          ((15 * n).factorial * (10 * n).factorial * (6 * n).factorial)) := hfinal
    _ = _ := by ring

private lemma two_pow_35_le_lcmUpto (n : ℕ) (hn : 9 ≤ n) :
    2 ^ (35 * (n - 9)) ≤ Nat.lcmUpto (30 * n) := by
  have hexp : ∀ m : ℕ,
      2 ^ (35 * m) * ((15 * (m + 9)).factorial * (10 * (m + 9)).factorial * (6 * (m + 9)).factorial) ≤
        (30 * (m + 9)).factorial * (m + 9).factorial := by
    intro m
    induction m with
    | zero =>
      simp only [mul_zero, pow_zero, one_mul, zero_add]
      exact Nat.le_of_dvd (by positivity) (cheb30_dvd 9).1
    | succ m ih =>
      have hstep := cheb30_ratio_step (m + 9) (by omega)
      have hApos : 0 < (30 * (m + 9)).factorial * (m + 9).factorial := by positivity
      have hcomb :
          ((30 * (m + 9)).factorial * (m + 9).factorial) *
            (2 ^ (35 * (m + 1)) *
              ((15 * (m + 1 + 9)).factorial * (10 * (m + 1 + 9)).factorial *
                (6 * (m + 1 + 9)).factorial)) ≤
          ((30 * (m + 9)).factorial * (m + 9).factorial) *
            ((30 * (m + 1 + 9)).factorial * (m + 1 + 9).factorial) := by
        have h1 : 2 ^ (35 * (m + 1)) = 2 ^ (35 * m) * 2 ^ 35 := by
          rw [mul_add, mul_one, pow_add]
        have h2 : m + 1 + 9 = (m + 9) + 1 := by omega
        rw [h1, h2]
        calc ((30 * (m + 9)).factorial * (m + 9).factorial) *
              (2 ^ (35 * m) * 2 ^ 35 *
                ((15 * (m + 9 + 1)).factorial * (10 * (m + 9 + 1)).factorial *
                  (6 * (m + 9 + 1)).factorial))
            = 2 ^ (35 * m) *
              (2 ^ 35 *
                ((15 * (m + 9 + 1)).factorial * (10 * (m + 9 + 1)).factorial *
                  (6 * (m + 9 + 1)).factorial) *
                ((30 * (m + 9)).factorial * (m + 9).factorial)) := by ring
          _ ≤ 2 ^ (35 * m) *
              (((30 * (m + 9 + 1)).factorial * (m + 9 + 1).factorial) *
                ((15 * (m + 9)).factorial * (10 * (m + 9)).factorial *
                  (6 * (m + 9)).factorial)) := Nat.mul_le_mul_left _ hstep
          _ = ((30 * (m + 9 + 1)).factorial * (m + 9 + 1).factorial) *
              (2 ^ (35 * m) *
                ((15 * (m + 9)).factorial * (10 * (m + 9)).factorial *
                  (6 * (m + 9)).factorial)) := by ring
          _ ≤ ((30 * (m + 9 + 1)).factorial * (m + 9 + 1).factorial) *
              ((30 * (m + 9)).factorial * (m + 9).factorial) :=
              Nat.mul_le_mul_left _ ih
          _ = ((30 * (m + 9)).factorial * (m + 9).factorial) *
              ((30 * (m + 9 + 1)).factorial * (m + 9 + 1).factorial) := by ring
      exact Nat.le_of_mul_le_mul_left hcomb hApos
  have hlow := hexp (n - 9)
  rw [Nat.sub_add_cancel hn] at hlow
  have hup : (30 * n).factorial * n.factorial ≤
      ((15 * n).factorial * (10 * n).factorial * (6 * n).factorial) *
        Nat.lcmUpto (30 * n) :=
    Nat.le_of_dvd (mul_pos (by positivity) (Nat.lcmUpto_pos (30 * n))) (cheb30_dvd n).2
  have hBpos : 0 < (15 * n).factorial * (10 * n).factorial * (6 * n).factorial := by positivity
  exact Nat.le_of_mul_le_mul_right (hlow.trans (by simpa [mul_comm] using hup)) hBpos

private lemma primeCounting_ge_strong (N : ℕ) (hN : 30000 ≤ N) :
    (23 / 20 : ℝ) * (N : ℝ) * Real.log 2 ≤ (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) := by
  set n := N / 30
  have hn : 1000 ≤ n := by omega
  have h30n_le : 30 * n ≤ N := Nat.mul_div_le N 30
  have hN_le : N ≤ 30 * n + 29 := by
    have := Nat.div_add_mod N 30
    have := Nat.mod_lt N (by norm_num : 0 < 30)
    omega
  have h23 : 23 * N ≤ 20 * (35 * (n - 9)) := by omega
  have h23R : (23 / 20 : ℝ) * (N : ℝ) ≤ ((35 * (n - 9) : ℕ) : ℝ) := by
    have h23' : (23 : ℝ) * (N : ℝ) ≤ (20 : ℝ) * ((35 * (n - 9) : ℕ) : ℝ) := by
      exact_mod_cast h23
    linarith
  have hlcm : ((2 ^ (35 * (n - 9)) : ℕ) : ℝ) ≤ (Nat.lcmUpto (30 * n) : ℝ) := by
    exact_mod_cast two_pow_35_le_lcmUpto n (by omega)
  have hlog_lcm : ((35 * (n - 9) : ℕ) : ℝ) * Real.log 2 ≤ Chebyshev.psi (30 * n : ℕ) := by
    rw [Chebyshev.psi_eq_log_lcmUpto]
    have h1 := Real.log_le_log (by positivity) hlcm
    simpa [Real.log_pow] using h1
  have hpsi : Chebyshev.psi (30 * n : ℕ) ≤ (Nat.primeCounting (30 * n) : ℝ) * Real.log (30 * n : ℕ) :=
    Chebyshev.psi_le_primeCounting_mul_log (30 * n)
  have hpi_mono : (Nat.primeCounting (30 * n) : ℝ) ≤ (Nat.primeCounting N : ℝ) := by
    exact_mod_cast Nat.monotone_primeCounting h30n_le
  have hlog_mono : Real.log (30 * n : ℕ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h30n_le)
  have hlog30_nonneg : 0 ≤ Real.log (30 * n : ℕ) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 30 * n by omega))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc (23 / 20 : ℝ) * (N : ℝ) * Real.log 2
      ≤ ((35 * (n - 9) : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_right h23R hlog2_pos.le
    _ ≤ Chebyshev.psi (30 * n : ℕ) := hlog_lcm
    _ ≤ (Nat.primeCounting (30 * n) : ℝ) * Real.log (30 * n : ℕ) := hpsi
    _ ≤ (Nat.primeCounting N : ℝ) * Real.log (N : ℝ) :=
        mul_le_mul hpi_mono hlog_mono hlog30_nonneg (Nat.cast_nonneg _)

private lemma thirtytwo_mul_pow_ten_le_two_pow (k : ℕ) (hk : 70 ≤ k) :
    32 * k ^ 10 ≤ 2 ^ k := by
  have haux : ∀ m : ℕ, 32 * (m + 70) ^ 10 ≤ 2 ^ (m + 70) := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      have h1 : 70 * (m + 1 + 70) ≤ 71 * (m + 70) := by omega
      have h2 : 70 ^ 10 * (m + 1 + 70) ^ 10 ≤ 71 ^ 10 * (m + 70) ^ 10 := by
        rw [← mul_pow, ← mul_pow]
        exact Nat.pow_le_pow_left h1 10
      have h3 : 71 ^ 10 ≤ 2 * 70 ^ 10 := by norm_num
      have h4 : 70 ^ 10 * (m + 1 + 70) ^ 10 ≤ 70 ^ 10 * (2 * (m + 70) ^ 10) := by
        calc 70 ^ 10 * (m + 1 + 70) ^ 10
            ≤ 71 ^ 10 * (m + 70) ^ 10 := h2
          _ ≤ (2 * 70 ^ 10) * (m + 70) ^ 10 := Nat.mul_le_mul_right _ h3
          _ = 70 ^ 10 * (2 * (m + 70) ^ 10) := by ring
      have h5 := Nat.le_of_mul_le_mul_left h4 (by positivity : 0 < 70 ^ 10)
      calc 32 * (m + 1 + 70) ^ 10
          ≤ 32 * (2 * (m + 70) ^ 10) := Nat.mul_le_mul_left 32 h5
        _ = 2 * (32 * (m + 70) ^ 10) := by ring
        _ ≤ 2 * 2 ^ (m + 70) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1 + 70) := by rw [show m + 1 + 70 = (m + 70) + 1 by omega, ← pow_succ']
  simpa [Nat.sub_add_cancel hk] using haux (k - 70)

theorem OMA.solution : OMA.R_OeisA111114_conjecture_R2.H1 := by
  unfold OMA.R_OeisA111114_conjecture_R2.H1
  rw [Filter.eventually_atTop]
  refine ⟨70, fun k hk => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h2k_ge : 30000 ≤ 2 ^ k :=
    le_trans (by norm_num : 30000 ≤ 2 ^ 70) (Nat.pow_le_pow_right (by norm_num) hk)
  have hpi1 := primeCounting_ge_strong (2 ^ k) h2k_ge
  have hlog_2k : Real.log ((2 ^ k : ℕ) : ℝ) = (k : ℝ) * Real.log 2 := by
    push_cast
    exact Real.log_pow 2 k
  rw [hlog_2k] at hpi1
  have hpi1_cancel : (23 / 20 : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ (Nat.primeCounting (2 ^ k) : ℝ) * (k : ℝ) := by
    have hmul : ((23 / 20 : ℝ) * ((2 ^ k : ℕ) : ℝ)) * Real.log 2 ≤
        ((Nat.primeCounting (2 ^ k) : ℝ) * (k : ℝ)) * Real.log 2 := by
      linarith
    exact le_of_mul_le_mul_right hmul hlog2_pos
  set N₂ := k ^ 2 * Nat.primeCounting (2 ^ k)
  have hN₂_lo : (23 / 20 : ℝ) * (k : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ (N₂ : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hpi1_cancel hk_pos.le
    have hN₂_cast : (N₂ : ℝ) = (k : ℝ) * ((Nat.primeCounting (2 ^ k) : ℝ) * (k : ℝ)) := by
      dsimp only [N₂]
      push_cast
      ring
    linarith
  have hN₂_ge : 30000 ≤ N₂ := by
    have h1 : (30000 : ℝ) ≤ (N₂ : ℝ) := by
      have h2 : (30000 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast h2k_ge
      have h3 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith
    exact_mod_cast h1
  have hpi_le_add : Nat.primeCounting (2 ^ k) ≤ 2 ^ k + 1 := Nat.count_le Nat.Prime
  have hN₂_le : N₂ ≤ 2 * k ^ 2 * 2 ^ k := by
    have h1 : 2 ^ k + 1 ≤ 2 * 2 ^ k := by omega
    calc N₂ = k ^ 2 * Nat.primeCounting (2 ^ k) := rfl
      _ ≤ k ^ 2 * (2 ^ k + 1) := Nat.mul_le_mul_left _ hpi_le_add
      _ ≤ k ^ 2 * (2 * 2 ^ k) := Nat.mul_le_mul_left _ h1
      _ = 2 * k ^ 2 * 2 ^ k := by ring
  have hN₂_pow5 : N₂ ^ 5 ≤ 2 ^ (6 * k) := by
    calc N₂ ^ 5
        ≤ (2 * k ^ 2 * 2 ^ k) ^ 5 := Nat.pow_le_pow_left hN₂_le 5
      _ = (32 * k ^ 10) * (2 ^ k) ^ 5 := by ring
      _ ≤ 2 ^ k * (2 ^ k) ^ 5 := Nat.mul_le_mul_right _ (thirtytwo_mul_pow_ten_le_two_pow k hk)
      _ = 2 ^ (6 * k) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have hlog_N₂ : Real.log (N₂ : ℝ) ≤ (6 / 5 : ℝ) * (k : ℝ) * Real.log 2 := by
    have hpos : (0 : ℝ) < (N₂ : ℝ) ^ 5 := by positivity
    have hcast : ((N₂ : ℝ) ^ 5) ≤ ((2 : ℝ) ^ (6 * k)) := by exact_mod_cast hN₂_pow5
    have h1 := Real.log_le_log hpos hcast
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  have hpi2 := primeCounting_ge_strong N₂ hN₂_ge
  have hchain : (529 / 400 : ℝ) * ((2 ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2) ≤
      (6 / 5 : ℝ) * (Nat.primeCounting N₂ : ℝ) * ((k : ℝ) * Real.log 2) := by
    have hA : (529 / 400 : ℝ) * ((2 ^ k : ℕ) : ℝ) * ((k : ℝ) * Real.log 2) ≤
        (23 / 20 : ℝ) * (N₂ : ℝ) * Real.log 2 := by
      have h1 := mul_le_mul_of_nonneg_left hN₂_lo (by norm_num : (0 : ℝ) ≤ 23 / 20)
      have h2 := mul_le_mul_of_nonneg_right h1 hlog2_pos.le
      linarith
    have hB : (Nat.primeCounting N₂ : ℝ) * Real.log (N₂ : ℝ) ≤
        (6 / 5 : ℝ) * (Nat.primeCounting N₂ : ℝ) * ((k : ℝ) * Real.log 2) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_N₂ (Nat.cast_nonneg (Nat.primeCounting N₂))
      linarith
    exact hA.trans (hpi2.trans hB)
  have hfac_pos : 0 < (k : ℝ) * Real.log 2 := mul_pos hk_pos hlog2_pos
  have hdone : (529 / 400 : ℝ) * ((2 ^ k : ℕ) : ℝ) ≤ (6 / 5 : ℝ) * (Nat.primeCounting N₂ : ℝ) :=
    le_of_mul_le_mul_right hchain hfac_pos
  have hR : ((2 ^ k : ℕ) : ℝ) ≤ (Nat.primeCounting N₂ : ℝ) := by
    have h2pos : (0 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact_mod_cast hR
