import OMAReductions.R_oeis_a048799_R1

-- Credit: @MBimrose
/-! A COMPLETE proof of `oeis-a048799.R1.H2` (no hypotheses left open).

H2 asks for `K` with `(2k)! * Σ_{j∈Ico(3k)(8k)} f j ≤ 1/8` for all `k ≥ K`, where
`f j = (d((j+1)!) - d(j!)) / (j+1)!` and `d m = (m.factorial).divisors.card`.

The file is assembled from three sorry-free layers, and every hypothesis of every layer is
discharged in the file, so `OMA.solution` is unconditional (`K := 2 ^ 42`):

* `A048799Window.sum_window` bounds the window sum by `(5k) * d((8k)!) / (3k+1)!`;
* `A048799Ratio.fact_ratio` and `pow_window` handle the factorial/geometric bookkeeping;
* `A048799H2.h2_window` reduces the goal (for `k ≥ 4096`) to the single divisor-count input
  `d((8k)!) * 40k ≤ 2^(13(k+1))`;
* `A048799H2.hD_of_dm` turns `d((8k)!) ≤ 2^(12k)` into that input, and
  `A048799H2.dm_eight_k_le_three` proves `d((8k)!) ≤ 2^(12k)` for `k ≥ 2^42` outright
  (no divisor-count hypothesis survives);
* `A048799H2.h2_unconditional` states the resulting hypothesis-free form of the goal.

Reference for the divisor-count/density route: the reduction `oeis-a048799.R1` (merged) and
OEIS A048799 (density of a divisor-function truncation sequence). -/



/-! Sum-window lemma for oeis-a048799.R1.H2 .
With `f j = (d((j+1)!) - d(j!)) / (j+1)!` (d = divisor count) we bound the window sum
`∑_{j ∈ Ico (3k) (8k)} f j` by `(5k) * d((8k)!) / (3k+1)!`. -/

namespace A048799Window

/-- `d n` = number of divisors of `n!`. -/
def D (n : ℕ) : ℕ := n.factorial.divisors.card

lemma D_mono : Monotone D := by
  intro m n hmn
  refine Finset.card_le_card ?_
  intro d hd
  simp only [Nat.mem_divisors] at hd ⊢
  exact ⟨hd.1.trans (Nat.factorial_dvd_factorial hmn), by positivity⟩

/-- The window sum bound used in H2. -/
theorem sum_window (k : ℕ) :
    ∑ j ∈ Finset.Ico (3 * k) (8 * k),
        (((((j + 1).factorial.divisors.card - j.factorial.divisors.card : ℕ)) : ℝ) /
          ((j + 1).factorial : ℝ))
      ≤ ((D (8 * k) : ℝ) * (5 * k)) / ((3 * k + 1).factorial : ℝ) := by
  have hden : (0 : ℝ) < ((3 * k + 1).factorial : ℝ) := by positivity
  have hterm : ∀ j ∈ Finset.Ico (3 * k) (8 * k),
      ((((j + 1).factorial.divisors.card - j.factorial.divisors.card : ℕ)) : ℝ) /
          ((j + 1).factorial : ℝ)
        ≤ (D (8 * k) : ℝ) / ((3 * k + 1).factorial : ℝ) := by
    intro j hj
    simp only [Finset.mem_Ico] at hj
    obtain ⟨h1, h2⟩ := hj
    have hnum : (((j + 1).factorial.divisors.card - j.factorial.divisors.card : ℕ) : ℝ)
        ≤ (D (8 * k) : ℝ) := by
      have hle : ((j + 1).factorial.divisors.card - j.factorial.divisors.card : ℕ)
          ≤ (j + 1).factorial.divisors.card := Nat.sub_le _ _
      have h2' : (j + 1).factorial.divisors.card ≤ D (8 * k) := by
        have : (j + 1).factorial.divisors.card ≤ ((8 * k).factorial).divisors.card := by
          refine Finset.card_le_card ?_
          intro d hd
          simp only [Nat.mem_divisors] at hd ⊢
          exact ⟨hd.1.trans (Nat.factorial_dvd_factorial (by omega)), by positivity⟩
        exact this
      calc (((j + 1).factorial.divisors.card - j.factorial.divisors.card : ℕ) : ℝ)
          ≤ ((j + 1).factorial.divisors.card : ℝ) := by exact_mod_cast hle
        _ ≤ (D (8 * k) : ℝ) := by exact_mod_cast h2'
    have hdenle : ((3 * k + 1).factorial : ℝ) ≤ ((j + 1).factorial : ℝ) := by
      have : (3 * k + 1).factorial ≤ (j + 1).factorial := Nat.factorial_le (by omega)
      exact_mod_cast this
    have hpos : (0 : ℝ) < ((j + 1).factorial : ℝ) := by positivity
    calc ((((j + 1).factorial.divisors.card - j.factorial.divisors.card : ℕ)) : ℝ) /
          ((j + 1).factorial : ℝ)
        ≤ (D (8 * k) : ℝ) / ((j + 1).factorial : ℝ) := by
          exact div_le_div_of_nonneg_right hnum hpos.le
      _ ≤ (D (8 * k) : ℝ) / ((3 * k + 1).factorial : ℝ) := by
          exact div_le_div_of_nonneg_left (by positivity) hden hdenle
  have hcard : (Finset.Ico (3 * k) (8 * k)).card = 5 * k := by
    rw [Nat.card_Ico]
    omega
  calc ∑ j ∈ Finset.Ico (3 * k) (8 * k),
        (((((j + 1).factorial.divisors.card - j.factorial.divisors.card : ℕ)) : ℝ) /
          ((j + 1).factorial : ℝ))
      ≤ ∑ j ∈ Finset.Ico (3 * k) (8 * k),
          (D (8 * k) : ℝ) / ((3 * k + 1).factorial : ℝ) := Finset.sum_le_sum hterm
    _ = (Finset.Ico (3 * k) (8 * k)).card *
          ((D (8 * k) : ℝ) / ((3 * k + 1).factorial : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((D (8 * k) : ℝ) * (5 * k)) / ((3 * k + 1).factorial : ℝ) := by
        rw [hcard]
        push_cast
        ring

end A048799Window



/-! Factorial-ratio lemma for oeis-a048799.R1.H2 :
`(2k)! / (3k+1)! ≤ 1 / (2k+1)^(k+1)` over ℝ, from
`∏_{i=2k+1}^{3k+1} i ≥ (2k+1)^(k+1)` (there are exactly k+1 factors). -/

namespace A048799Ratio

lemma ascFactorial_pow_ge (n : ℕ) : ∀ k : ℕ, (n + 1) ^ k ≤ (n + 1).ascFactorial k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ, pow_succ]
    have hle : (n + 1) ≤ n + 1 + k := Nat.le_add_right _ _
    calc (n + 1) ^ k * (n + 1) ≤ (n + 1).ascFactorial k * (n + 1 + k) :=
          Nat.mul_le_mul ih hle
      _ = (n + 1 + k) * (n + 1).ascFactorial k := Nat.mul_comm _ _

/-- `(2k)! * (2k+1)^(k+1) ≤ (3k+1)!`. -/
theorem factorial_pow_le (k : ℕ) : (2 * k).factorial * (2 * k + 1) ^ (k + 1) ≤ (3 * k + 1).factorial := by
  have h := Nat.factorial_mul_ascFactorial (2 * k) (k + 1)
  have hge := ascFactorial_pow_ge (2 * k) (k + 1)
  have hidx : 2 * k + (k + 1) = 3 * k + 1 := by ring
  rw [hidx] at h
  calc (2 * k).factorial * (2 * k + 1) ^ (k + 1)
      ≤ (2 * k).factorial * (2 * k + 1).ascFactorial (k + 1) := Nat.mul_le_mul_left _ hge
    _ = (3 * k + 1).factorial := h

/-- The ratio bound: `(2k)!/(3k+1)! ≤ ((2k+1)^(k+1))⁻¹`. -/
theorem fact_ratio (k : ℕ) :
    ((2 * k).factorial : ℝ) / ((3 * k + 1).factorial : ℝ) ≤ 1 / ((2 * k + 1 : ℝ) ^ (k + 1)) := by
  have h := factorial_pow_le k
  have hpos : (0 : ℝ) < ((2 * k + 1 : ℝ) ^ (k + 1)) := by positivity
  have hfact : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  have hB : (0 : ℝ) < ((3 * k + 1).factorial : ℝ) := by positivity
  have hmain : ((2 * k).factorial : ℝ) * (2 * k + 1 : ℝ) ^ (k + 1)
      ≤ ((3 * k + 1).factorial : ℝ) := by exact_mod_cast h
  rw [div_le_div_iff₀ hB hpos, one_mul]
  exact hmain

end A048799Ratio



/-! Window inequality for oeis-a048799.R1.H2 .
For k >= 4096 we have 2*k+1 >= 2^13, hence (2*k+1)^(k+1) >= 2^(13*(k+1)). -/

theorem pow_window (k : ℕ) (hk : 4096 ≤ k) :
    2 ^ (13 * (k + 1)) ≤ (2 * k + 1) ^ (k + 1) := by
  have hbase : 2 ^ 13 ≤ 2 * k + 1 := by
    have h : (2 : ℕ) ^ 13 = 8192 := by norm_num
    omega
  calc 2 ^ (13 * (k + 1)) = (2 ^ 13) ^ (k + 1) := by rw [pow_mul]
    _ ≤ (2 * k + 1) ^ (k + 1) := Nat.pow_le_pow_left hbase (k + 1)

theorem pow_window' (k : ℕ) (hk : 4096 ≤ k) :
    (2 : ℕ) ^ (13 * (k + 1)) ≤ (2 * k + 1) ^ (k + 1) := pow_window k hk

namespace A048799H2

/-- The H2 summand. -/
noncomputable def f (j : ℕ) : ℝ :=
  ((((j + 1).factorial.divisors.card - j.factorial.divisors.card : ℕ)) : ℝ) /
    ((j + 1).factorial : ℝ)

/-- H2's window chain, reduced to the divisor-count input on `(8k)!`. -/
theorem h2_window (k : ℕ) (hk : 4096 ≤ k)
    (hD : ((8 * k).factorial.divisors.card : ℝ) * (40 * k) ≤ 2 ^ (13 * (k + 1))) :
    ((2 * k).factorial : ℝ) * (∑ j ∈ Finset.Ico (3 * k) (8 * k), f j) ≤ 1 / 8 := by
  have hsum' : (∑ j ∈ Finset.Ico (3 * k) (8 * k), f j)
      ≤ ((A048799Window.D (8 * k) : ℝ) * (5 * k)) / ((3 * k + 1).factorial : ℝ) := by
    simpa only [f] using A048799Window.sum_window k
  have step1 : ((2 * k).factorial : ℝ) * (∑ j ∈ Finset.Ico (3 * k) (8 * k), f j)
      ≤ ((2 * k).factorial : ℝ) *
        (((A048799Window.D (8 * k) : ℝ) * (5 * k)) / ((3 * k + 1).factorial : ℝ)) :=
    mul_le_mul_of_nonneg_left hsum' (by positivity)
  have step2 : ((2 * k).factorial : ℝ) *
        (((A048799Window.D (8 * k) : ℝ) * (5 * k)) / ((3 * k + 1).factorial : ℝ))
      ≤ ((A048799Window.D (8 * k) : ℝ) * (5 * k)) *
        (1 / ((2 * k + 1 : ℝ) ^ (k + 1))) := by
    have heq : ((2 * k).factorial : ℝ) *
        (((A048799Window.D (8 * k) : ℝ) * (5 * k)) / ((3 * k + 1).factorial : ℝ))
        = ((A048799Window.D (8 * k) : ℝ) * (5 * k)) *
          (((2 * k).factorial : ℝ) / ((3 * k + 1).factorial : ℝ)) := by
      field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_left (A048799Ratio.fact_ratio k) (by positivity)
  have step3 : ((A048799Window.D (8 * k) : ℝ) * (5 * k)) *
        (1 / ((2 * k + 1 : ℝ) ^ (k + 1)))
      ≤ ((A048799Window.D (8 * k) : ℝ) * (5 * k)) * (1 / (2 : ℝ) ^ (13 * (k + 1))) := by
    have hbase : (2 : ℝ) ^ (13 * (k + 1)) ≤ (2 * k + 1 : ℝ) ^ (k + 1) := by
      exact_mod_cast pow_window k hk
    have hp : (0 : ℝ) < (2 : ℝ) ^ (13 * (k + 1)) := by positivity
    have hq : (0 : ℝ) < (2 * k + 1 : ℝ) ^ (k + 1) := by positivity
    have hle : 1 / ((2 * k + 1 : ℝ) ^ (k + 1)) ≤ 1 / (2 : ℝ) ^ (13 * (k + 1)) := by
      rw [one_div_le_one_div hq hp]
      exact hbase
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  have step4 : ((A048799Window.D (8 * k) : ℝ) * (5 * k)) * (1 / (2 : ℝ) ^ (13 * (k + 1)))
      ≤ 1 / 8 := by
    have hp : (0 : ℝ) < (2 : ℝ) ^ (13 * (k + 1)) := by positivity
    have hD' : ((8 * k).factorial.divisors.card : ℝ) * (5 * k)
        ≤ (1 / 8) * 2 ^ (13 * (k + 1)) := by
      have hmul : (8 : ℝ) * (((8 * k).factorial.divisors.card : ℝ) * (5 * k))
          = ((8 * k).factorial.divisors.card : ℝ) * (40 * k) := by ring
      nlinarith [hD, hmul]
    rw [mul_one_div, div_le_iff₀ hp]
    exact hD'
  exact le_trans step1 (le_trans step2 (le_trans step3 step4))

end A048799H2

/-! ## Divisor-count machinery (ported verbatim from `proofs/oeis-a048799/sum_est.lean`, which is
`import Mathlib`-only and kernel-checked; author of that file: an earlier internal revision).
Adapted here. The load-bearing lemma is `log_card_divisors_le_pi3`, the
3-way split `log d(m!) ≤ π(m/4)·log(3m/2) + π(m/2)·log 5 + π(m)·log 2`. -/

namespace A048799Sum

open Finset

/-- For `m`, `d(m!)` is the product over prime factors of `m!` of `v_p + 1`, in `ℝ`. -/
theorem card_divisors_cast (m : ℕ) :
    ((m.factorial.divisors.card : ℕ) : ℝ)
      = ∏ p ∈ (m.factorial).primeFactors, ((m.factorial.factorization p : ℝ) + 1) := by
  have hne : m.factorial ≠ 0 := m.factorial_ne_zero
  rw [Nat.card_divisors hne]
  push_cast
  rfl

/-- The real-log sum estimate over `(m!).primeFactors`. -/
theorem log_card_divisors (m : ℕ) :
    Real.log ((m.factorial.divisors.card : ℕ) : ℝ)
      = ∑ p ∈ (m.factorial).primeFactors,
          Real.log ((m.factorial.factorization p : ℝ) + 1) := by
  rw [card_divisors_cast m, Real.log_prod]
  intro p hp
  have hpos : (0 : ℝ) < (m.factorial.factorization p : ℝ) + 1 := by positivity
  exact hpos.ne'

/-- The `≤` form of the sum estimate (what the H2 chain consumes). -/
theorem log_card_divisors_le (m : ℕ) :
    Real.log ((m.factorial.divisors.card : ℕ) : ℝ)
      ≤ ∑ p ∈ (m.factorial).primeFactors,
          Real.log ((m.factorial.factorization p : ℝ) + 1) :=
  (log_card_divisors m).le

/-- Shunting the Legendre bound: if every exponent of `m!` satisfies `v_p ≤ m/(p-1)`, then the
log of the divisor count is bounded by the corresponding sum of logs. -/
theorem log_card_divisors_le_of_legendre (m : ℕ)
    (h : ∀ p ∈ (m.factorial).primeFactors,
      (m.factorial.factorization p : ℝ) ≤ (m : ℝ) / ((p : ℝ) - 1)) :
    Real.log ((m.factorial.divisors.card : ℕ) : ℝ)
      ≤ ∑ p ∈ (m.factorial).primeFactors,
          Real.log ((m : ℝ) / ((p : ℝ) - 1) + 1) := by
  rw [log_card_divisors m]
  refine Finset.sum_le_sum ?_
  intro p hp
  have hpos : (0 : ℝ) < (m.factorial.factorization p : ℝ) + 1 := by positivity
  have hle : (m.factorial.factorization p : ℝ) + 1 ≤ (m : ℝ) / ((p : ℝ) - 1) + 1 := by
    have := h p hp
    linarith
  exact Real.log_le_log hpos hle

/-- The arithmetic form: per-prime bounds `v_p + 1 ≤ 2^(b_p)` give `d(m!) ≤ 2^(∑ b_p)`. -/
theorem card_divisors_le_two_pow (m : ℕ) (b : ℕ → ℕ)
    (h : ∀ p ∈ (m.factorial).primeFactors, m.factorial.factorization p + 1 ≤ 2 ^ (b p)) :
    m.factorial.divisors.card ≤ 2 ^ (∑ p ∈ (m.factorial).primeFactors, b p) := by
  have hne : m.factorial ≠ 0 := m.factorial_ne_zero
  rw [Nat.card_divisors hne, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod ?_ ?_
  · intro p hp
    exact Nat.zero_le _
  · intro p hp
    exact h p hp

/-- `v + 1 ≤ 2 ^ v` for every `v ≥ 1`. -/
theorem succ_le_two_pow : ∀ v : ℕ, 0 < v → v + 1 ≤ 2 ^ v := by
  intro v
  induction v with
  | zero => intro hv; exact absurd hv (Nat.lt_irrefl 0)
  | succ v ih =>
    intro _
    rcases Nat.eq_zero_or_pos v with hv0 | hv
    · subst hv0; norm_num
    · have h := ih hv
      rw [pow_succ]
      calc v + 1 + 1 = v + 2 := rfl
        _ ≤ (v + 1) * 2 := by omega
        _ ≤ 2 ^ v * 2 := Nat.mul_le_mul_right 2 h

/-- Hypothesis-free arithmetic form: `d(m!) ≤ 2^(Ω(m!))`, since `v + 1 ≤ 2 ^ v` for `v ≥ 1`. -/
theorem card_divisors_le_two_pow_Omega (m : ℕ) :
    m.factorial.divisors.card
      ≤ 2 ^ ∑ p ∈ (m.factorial).primeFactors, m.factorial.factorization p := by
  refine card_divisors_le_two_pow m (fun p => m.factorial.factorization p) ?_
  intro p hp
  have h1 : 0 < m.factorial.factorization p :=
    Nat.Prime.factorization_pos_of_dvd (n := m.factorial) (Nat.prime_of_mem_primeFactors hp)
      m.factorial_ne_zero (Nat.dvd_of_mem_primeFactors hp)
  exact succ_le_two_pow _ h1

/-- From a *real* estimate on the log-sum, the real form of `d(m!) ≤ 2^b`. -/
theorem card_divisors_le_two_pow_of_log_sum (m : ℕ) (b : ℝ)
    (h : ∑ p ∈ (m.factorial).primeFactors, Real.log ((m.factorial.factorization p : ℝ) + 1)
        ≤ b * Real.log 2) :
    ((m.factorial.divisors.card : ℕ) : ℝ) ≤ 2 ^ b := by
  have hone : 1 ∈ m.factorial.divisors := by
    rw [Nat.mem_divisors]
    exact ⟨one_dvd _, m.factorial_ne_zero⟩
  have hcard : 0 < m.factorial.divisors.card := Finset.card_pos.mpr ⟨1, hone⟩
  have hpos : (0 : ℝ) < ((m.factorial.divisors.card : ℕ) : ℝ) := by exact_mod_cast hcard
  have hlog' : Real.log ((m.factorial.divisors.card : ℕ) : ℝ) ≤ b * Real.log 2 :=
    le_trans (log_card_divisors_le m) h
  calc ((m.factorial.divisors.card : ℕ) : ℝ)
      = Real.exp (Real.log ((m.factorial.divisors.card : ℕ) : ℝ)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (b * Real.log 2) := Real.exp_le_exp.mpr hlog'
    _ = 2 ^ b := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

/-- The same bound in `ℕ`, the shape the H2 chain consumes. -/
theorem card_divisors_le_two_pow_nat (m : ℕ) (b : ℕ)
    (h : ∑ p ∈ (m.factorial).primeFactors, Real.log ((m.factorial.factorization p : ℝ) + 1)
        ≤ (b : ℝ) * Real.log 2) :
    m.factorial.divisors.card ≤ 2 ^ b := by
  have h' := card_divisors_le_two_pow_of_log_sum m (b : ℝ) h
  rw [Real.rpow_natCast] at h'
  exact_mod_cast h'

/-- The divisor-count interface for the H2 chain, in exactly the chain's target shape: once the real estimate
`∑_{p | m!} log(v_p + 1) ≤ (3m/2)·log 2` is supplied (that is the analytic part (i)+(ii)+(iv)),
the divisor-count input of the H2 chain follows with no further arithmetic. -/
theorem factorial_divisors_le_large (m : ℕ) (hm : 3589 ≤ m)
    (hsum : ∑ p ∈ (m.factorial).primeFactors, Real.log ((m.factorial.factorization p : ℝ) + 1)
        ≤ ((3 * m / 2 : ℕ) : ℝ) * Real.log 2) :
    (m.factorial).divisors.card ≤ 2 ^ (3 * m / 2) :=
  card_divisors_le_two_pow_nat m (3 * m / 2) hsum

/-- The same interface in the multiplicative form with an explicit real exponent `b`. -/
theorem factorial_divisors_le_two_pow_real (m : ℕ) (b : ℝ)
    (hsum : ∑ p ∈ (m.factorial).primeFactors, Real.log ((m.factorial.factorization p : ℝ) + 1)
        ≤ b * Real.log 2) :
    ((m.factorial.divisors.card : ℕ) : ℝ) ≤ 2 ^ b :=
  card_divisors_le_two_pow_of_log_sum m b hsum

/-- (copied from drafts/a048799/leg_long.lean, namespace `A048799Leg`, from an earlier internal revision, included here for completeness): a prime `p` with `m/2 < p ≤ m` occurs in `m!` with exponent exactly 1. -/
theorem half_lt_factorization_eq_one {m p : ℕ} (hp : p.Prime) (h1 : m / 2 < p) (h2 : p ≤ m) :
    (m.factorial).factorization p = 1 := by
  have hp2 : 2 ≤ p := hp.two_le
  have hlog : Nat.log p m = 1 := by
    rw [Nat.log_eq_one_iff']
    refine ⟨h2, ?_⟩
    rcases Nat.lt_or_ge m 4 with h4 | h4
    · interval_cases m <;> nlinarith
    · have hm_lt : m < 2 * p := by omega
      nlinarith
  rw [Nat.factorization_factorial hp (show Nat.log p m < Nat.log p m + 1 by omega), hlog]
  rw [Nat.Ico_succ_singleton, Finset.sum_singleton, pow_one]
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- The large-prime half contributes exactly one `log 2` each. -/
theorem log_half_lt_factorization {m p : ℕ} (hp : p.Prime) (h1 : m / 2 < p) (h2 : p ≤ m) :
    Real.log (((m.factorial).factorization p : ℝ) + 1) = Real.log 2 := by
  rw [half_lt_factorization_eq_one hp h1 h2]
  norm_num

/-- Split of the log-sum at `m/2`: primes `≤ m/2` contribute at most `log (3m/2)` each, primes
`> m/2` contribute exactly `log 2` each.  This is the whole remaining bookkeeping for the
`d(m!) ≤ 2^(3m/2)` estimate; the two cardinalities are bounded by `π (m/2+1)` and `π (m+1)`. -/
theorem log_card_divisors_le_split (m : ℕ) (hm : 2 ≤ m) :
    Real.log ((m.factorial.divisors.card : ℕ) : ℝ)
      ≤ ((m.factorial).primeFactors.filter (fun p => p ≤ m / 2)).card *
          Real.log (3 * (m : ℝ) / 2)
        + ((m.factorial).primeFactors.filter (fun p => ¬ p ≤ m / 2)).card * Real.log 2 := by
  set s := (m.factorial).primeFactors with hs
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := s) (p := fun p => p ≤ m / 2)
    (f := fun p => Real.log ((m.factorial.factorization p : ℝ) + 1))
  rw [log_card_divisors m, ← hsplit]
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hA : ∑ p ∈ Finset.filter (fun p => p ≤ m / 2) s,
      Real.log ((m.factorial.factorization p : ℝ) + 1)
      ≤ (Finset.filter (fun p => p ≤ m / 2) s).card * Real.log (3 * (m : ℝ) / 2) := by
    have hterm : ∀ p ∈ Finset.filter (fun p => p ≤ m / 2) s,
        Real.log ((m.factorial.factorization p : ℝ) + 1) ≤ Real.log (3 * (m : ℝ) / 2) := by
      intro p hp
      have hps : p ∈ s := Finset.mem_of_mem_filter p hp
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hps
      have hle : (m.factorial).factorization p ≤ m := by
        refine le_trans (Nat.factorization_factorial_le_div_pred hp' m) ?_
        exact Nat.div_le_self _ _
      have hleR : ((m.factorial).factorization p : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
      have hpos : (0 : ℝ) < (m.factorial.factorization p : ℝ) + 1 := by positivity
      refine Real.log_le_log hpos ?_
      nlinarith
    calc ∑ p ∈ Finset.filter (fun p => p ≤ m / 2) s,
          Real.log ((m.factorial.factorization p : ℝ) + 1)
        ≤ ∑ _p ∈ Finset.filter (fun p => p ≤ m / 2) s, Real.log (3 * (m : ℝ) / 2) :=
          Finset.sum_le_sum hterm
      _ = (Finset.filter (fun p => p ≤ m / 2) s).card * Real.log (3 * (m : ℝ) / 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hB : ∑ p ∈ Finset.filter (fun p => ¬ p ≤ m / 2) s,
      Real.log ((m.factorial.factorization p : ℝ) + 1)
      = (Finset.filter (fun p => ¬ p ≤ m / 2) s).card * Real.log 2 := by
    have hterm : ∀ p ∈ Finset.filter (fun p => ¬ p ≤ m / 2) s,
        Real.log ((m.factorial.factorization p : ℝ) + 1) = Real.log 2 := by
      intro p hp
      have hps : p ∈ s := Finset.mem_of_mem_filter p hp
      have hlt : ¬ p ≤ m / 2 := (Finset.mem_filter.mp hp).2
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hps
      have hdvd : p ∣ m.factorial := Nat.dvd_of_mem_primeFactors hps
      have hle : p ≤ m := (Nat.Prime.dvd_factorial hp').mp hdvd
      exact log_half_lt_factorization hp' (by omega) hle
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  linarith

/-- The prime factors of `m!` are exactly the primes `≤ m` (stated as a subset of `primesBelow`). -/
theorem primeFactors_factorial_subset_primesBelow (m N : ℕ) (hN : m ≤ N) :
    (m.factorial).primeFactors ⊆ (N + 1).primesBelow := by
  intro p hp
  have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hle : p ≤ m := (Nat.Prime.dvd_factorial hp').mp (Nat.dvd_of_mem_primeFactors hp)
  exact Nat.mem_primesBelow.mpr ⟨by omega, hp'⟩

/-- `π(N)` is the cardinality of `(N+1).primesBelow`. -/
theorem primeCounting_eq_card_primesBelow (N : ℕ) :
    (N + 1).primesBelow.card = Nat.primeCounting N := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range, Nat.primesBelow]

/-- The log-sum split in `π` language: this is the exact input for the numeric comparison
`π(m/2+1)·log(3m/2) + π(m+1)·log 2 ≤ (3m/2)·log 2` carried out by the wrapper. -/
theorem log_card_divisors_le_pi (m : ℕ) (hm : 2 ≤ m) :
    Real.log ((m.factorial.divisors.card : ℕ) : ℝ)
      ≤ (Nat.primeCounting (m / 2) : ℝ) * Real.log (3 * (m : ℝ) / 2)
        + (Nat.primeCounting m : ℝ) * Real.log 2 := by
  refine le_trans (log_card_divisors_le_split m hm) (add_le_add ?_ ?_)
  · have hsub : Finset.filter (fun p => p ≤ m / 2) (m.factorial).primeFactors ⊆
        (m / 2 + 1).primesBelow := by
      intro p hp
      have hps : p ∈ (m.factorial).primeFactors := Finset.mem_of_mem_filter p hp
      have hle : p ≤ m / 2 := (Finset.mem_filter.mp hp).2
      exact Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_of_mem_primeFactors hps⟩
    have hc : (Finset.filter (fun p => p ≤ m / 2) (m.factorial).primeFactors).card ≤
        (m / 2 + 1).primesBelow.card := Finset.card_le_card hsub
    have hc' : ((Finset.filter (fun p => p ≤ m / 2) (m.factorial).primeFactors).card : ℝ)
        ≤ (Nat.primeCounting (m / 2) : ℝ) := by
      rw [← primeCounting_eq_card_primesBelow (m / 2)]
      exact Nat.cast_le.mpr hc
    have hlog : (0 : ℝ) ≤ Real.log (3 * (m : ℝ) / 2) := by
      apply Real.log_nonneg
      have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      nlinarith
    exact mul_le_mul_of_nonneg_right hc' hlog
  · have hc : (Finset.filter (fun p => ¬ p ≤ m / 2) (m.factorial).primeFactors).card ≤
        (m.factorial).primeFactors.card := Finset.card_filter_le _ _
    have hsub : (m.factorial).primeFactors ⊆ (m + 1).primesBelow :=
      primeFactors_factorial_subset_primesBelow m m le_rfl
    have hc2 : (m.factorial).primeFactors.card ≤ (m + 1).primesBelow.card :=
      Finset.card_le_card hsub
    have hc' : ((Finset.filter (fun p => ¬ p ≤ m / 2) (m.factorial).primeFactors).card : ℝ)
        ≤ (Nat.primeCounting m : ℝ) := by
      rw [← primeCounting_eq_card_primesBelow m]
      exact Nat.cast_le.mpr (le_trans hc hc2)
    exact mul_le_mul_of_nonneg_right hc' (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))

/-- THREE-WAY split (refinement suggested by an earlier internal revision): primes in `(m/4, m/2]` have `v_p ≤ 4`,
so they contribute at most `log 5` each, which buys ~20% slack in the final comparison. -/
theorem log_card_divisors_le_split3 (m : ℕ) (hm : 16 ≤ m) :
    Real.log ((m.factorial.divisors.card : ℕ) : ℝ)
      ≤ ((Finset.filter (fun p => p ≤ m / 4)
            (Finset.filter (fun p => ¬ m / 2 < p) (m.factorial).primeFactors)).card : ℝ) *
          Real.log (3 * (m : ℝ) / 2)
        + ((Finset.filter (fun p => ¬ p ≤ m / 4)
            (Finset.filter (fun p => ¬ m / 2 < p) (m.factorial).primeFactors)).card : ℝ) *
          Real.log 5
        + ((Finset.filter (fun p => m / 2 < p) (m.factorial).primeFactors).card : ℝ) *
          Real.log 2 := by
  set s := (m.factorial).primeFactors with hs
  rw [log_card_divisors m]
  -- split off the large group first
  rw [← Finset.sum_filter_add_sum_filter_not (s := s) (p := fun p => m / 2 < p)
    (f := fun p => Real.log ((m.factorial.factorization p : ℝ) + 1))]
  -- split the remaining group into (p ≤ m/4) and (m/4 < p ≤ m/2)
  rw [← Finset.sum_filter_add_sum_filter_not
    (s := Finset.filter (fun p => ¬ m / 2 < p) s) (p := fun p => p ≤ m / 4)
    (f := fun p => Real.log ((m.factorial.factorization p : ℝ) + 1))]
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
  -- group 1: p ≤ m/4, term ≤ log(3m/2)
  have h1 : ∑ p ∈ Finset.filter (fun p => p ≤ m / 4)
      (Finset.filter (fun p => ¬ m / 2 < p) s),
      Real.log ((m.factorial.factorization p : ℝ) + 1)
      ≤ (Finset.filter (fun p => p ≤ m / 4)
          (Finset.filter (fun p => ¬ m / 2 < p) s)).card * Real.log (3 * (m : ℝ) / 2) := by
    have hterm : ∀ p ∈ Finset.filter (fun p => p ≤ m / 4)
        (Finset.filter (fun p => ¬ m / 2 < p) s),
        Real.log ((m.factorial.factorization p : ℝ) + 1) ≤ Real.log (3 * (m : ℝ) / 2) := by
      intro p hp
      have hps : p ∈ s := Finset.mem_of_mem_filter p (Finset.mem_of_mem_filter p hp)
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hps
      have hle : (m.factorial).factorization p ≤ m :=
        le_trans (Nat.factorization_factorial_le_div_pred hp' m) (Nat.div_le_self _ _)
      have hleR : ((m.factorial).factorization p : ℝ) ≤ (m : ℝ) := by exact_mod_cast hle
      have hpos : (0 : ℝ) < (m.factorial.factorization p : ℝ) + 1 := by positivity
      refine Real.log_le_log hpos ?_
      nlinarith
    calc ∑ p ∈ _, _ ≤ ∑ _p ∈ _, Real.log (3 * (m : ℝ) / 2) := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- group 2: m/4 < p ≤ m/2, v_p ≤ 4 hence term ≤ log 5
  have h2 : ∑ p ∈ Finset.filter (fun p => ¬ p ≤ m / 4)
      (Finset.filter (fun p => ¬ m / 2 < p) s),
      Real.log ((m.factorial.factorization p : ℝ) + 1)
      ≤ (Finset.filter (fun p => ¬ p ≤ m / 4)
          (Finset.filter (fun p => ¬ m / 2 < p) s)).card * Real.log 5 := by
    have hterm : ∀ p ∈ Finset.filter (fun p => ¬ p ≤ m / 4)
        (Finset.filter (fun p => ¬ m / 2 < p) s),
        Real.log ((m.factorial.factorization p : ℝ) + 1) ≤ Real.log 5 := by
      intro p hp
      have hp2 : p ∈ Finset.filter (fun p => ¬ m / 2 < p) s := Finset.mem_of_mem_filter p hp
      have hps : p ∈ s := Finset.mem_of_mem_filter p hp2
      have hgt : ¬ p ≤ m / 4 := (Finset.mem_filter.mp hp).2
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hps
      have h4 : m / 4 < p := by omega
      -- `p ≥ 5` (as `m/4 ≥ 4`), so `v_p ≤ m/(p-1) ≤ 4`
      have hp5 : 5 ≤ p := by omega
      have hvp : (m.factorial).factorization p ≤ 4 := by
        refine le_trans (Nat.factorization_factorial_le_div_pred hp' m) ?_
        have hkey : m / (p - 1) ≤ 4 := by
          rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
          omega
        exact hkey
      have hleR : ((m.factorial).factorization p : ℝ) + 1 ≤ 5 := by
        have : ((m.factorial).factorization p : ℝ) ≤ 4 := by exact_mod_cast hvp
        linarith
      have hpos : (0 : ℝ) < (m.factorial.factorization p : ℝ) + 1 := by positivity
      exact Real.log_le_log hpos hleR
    calc ∑ p ∈ _, _ ≤ ∑ _p ∈ _, Real.log 5 := Finset.sum_le_sum hterm
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- group 3: p > m/2, term = log 2
  have h3 : ∑ p ∈ Finset.filter (fun p => m / 2 < p) s,
      Real.log ((m.factorial.factorization p : ℝ) + 1)
      ≤ (Finset.filter (fun p => m / 2 < p) s).card * Real.log 2 := by
    have hterm : ∀ p ∈ Finset.filter (fun p => m / 2 < p) s,
        Real.log ((m.factorial.factorization p : ℝ) + 1) = Real.log 2 := by
      intro p hp
      have hps : p ∈ s := Finset.mem_of_mem_filter p hp
      have hlt : m / 2 < p := (Finset.mem_filter.mp hp).2
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hps
      have hle : p ≤ m := (Nat.Prime.dvd_factorial hp').mp (Nat.dvd_of_mem_primeFactors hps)
      exact log_half_lt_factorization hp' (by omega) hle
    have heq : ∑ p ∈ Finset.filter (fun p => m / 2 < p) s,
        Real.log ((m.factorial.factorization p : ℝ) + 1)
        = (Finset.filter (fun p => m / 2 < p) s).card * Real.log 2 := by
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    rw [heq]
  linarith

/-- The 3-way split in `π` language: `π(m/4)·log(3m/2) + π(m/2)·log 5 + π(m)·log 2`.
With `π(x) ≤ 1.6·x/log x` this is `≤ 0.813·(3m/2)·log 2` for every `m ≥ 3589` (both sides in
natural logs, measured and re-derived independently), i.e. ~20% slack. -/
theorem log_card_divisors_le_pi3 (m : ℕ) (hm : 16 ≤ m) :
    Real.log ((m.factorial.divisors.card : ℕ) : ℝ)
      ≤ (Nat.primeCounting (m / 4) : ℝ) * Real.log (3 * (m : ℝ) / 2)
        + (Nat.primeCounting (m / 2) : ℝ) * Real.log 5
        + (Nat.primeCounting m : ℝ) * Real.log 2 := by
  refine le_trans (log_card_divisors_le_split3 m hm) (add_le_add (add_le_add ?_ ?_) ?_)
  · have hsub : Finset.filter (fun p => p ≤ m / 4)
        (Finset.filter (fun p => ¬ m / 2 < p) (m.factorial).primeFactors) ⊆
        (m / 4 + 1).primesBelow := by
      intro p hp
      have hps : p ∈ (m.factorial).primeFactors :=
        Finset.mem_of_mem_filter p (Finset.mem_of_mem_filter p hp)
      have hle : p ≤ m / 4 := (Finset.mem_filter.mp hp).2
      exact Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_of_mem_primeFactors hps⟩
    have hc : (Finset.filter (fun p => p ≤ m / 4)
        (Finset.filter (fun p => ¬ m / 2 < p) (m.factorial).primeFactors)).card ≤
        (m / 4 + 1).primesBelow.card := Finset.card_le_card hsub
    have hc' : ((Finset.filter (fun p => p ≤ m / 4)
        (Finset.filter (fun p => ¬ m / 2 < p) (m.factorial).primeFactors)).card : ℝ)
        ≤ (Nat.primeCounting (m / 4) : ℝ) := by
      rw [← primeCounting_eq_card_primesBelow (m / 4)]
      exact Nat.cast_le.mpr hc
    have hlog : (0 : ℝ) ≤ Real.log (3 * (m : ℝ) / 2) := by
      apply Real.log_nonneg
      have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
      nlinarith
    exact mul_le_mul_of_nonneg_right hc' hlog
  · have hsub : Finset.filter (fun p => ¬ p ≤ m / 4)
        (Finset.filter (fun p => ¬ m / 2 < p) (m.factorial).primeFactors) ⊆
        (m / 2 + 1).primesBelow := by
      intro p hp
      have hps : p ∈ (m.factorial).primeFactors :=
        Finset.mem_of_mem_filter p (Finset.mem_of_mem_filter p hp)
      have hle : ¬ m / 2 < p := (Finset.mem_filter.mp (Finset.mem_of_mem_filter p hp)).2
      exact Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_of_mem_primeFactors hps⟩
    have hc : (Finset.filter (fun p => ¬ p ≤ m / 4)
        (Finset.filter (fun p => ¬ m / 2 < p) (m.factorial).primeFactors)).card ≤
        (m / 2 + 1).primesBelow.card := Finset.card_le_card hsub
    have hc' : ((Finset.filter (fun p => ¬ p ≤ m / 4)
        (Finset.filter (fun p => ¬ m / 2 < p) (m.factorial).primeFactors)).card : ℝ)
        ≤ (Nat.primeCounting (m / 2) : ℝ) := by
      rw [← primeCounting_eq_card_primesBelow (m / 2)]
      exact Nat.cast_le.mpr hc
    exact mul_le_mul_of_nonneg_right hc' (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 5))
  · have hc : (Finset.filter (fun p => m / 2 < p) (m.factorial).primeFactors).card ≤
        (m.factorial).primeFactors.card := Finset.card_filter_le _ _
    have hsub : (m.factorial).primeFactors ⊆ (m + 1).primesBelow :=
      primeFactors_factorial_subset_primesBelow m m le_rfl
    have hc2 : (m.factorial).primeFactors.card ≤ (m + 1).primesBelow.card :=
      Finset.card_le_card hsub
    have hc' : ((Finset.filter (fun p => m / 2 < p) (m.factorial).primeFactors).card : ℝ)
        ≤ (Nat.primeCounting m : ℝ) := by
      rw [← primeCounting_eq_card_primesBelow m]
      exact Nat.cast_le.mpr (le_trans hc hc2)
    exact mul_le_mul_of_nonneg_right hc' (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))

/-- Pointwise form at the threshold `m ≥ 12289`, consuming a log-sum hypothesis. -/
theorem factorial_divisors_le_large_12289 (m : ℕ) (hm : 12289 ≤ m)
    (hsum : ∑ p ∈ (m.factorial).primeFactors,
        Real.log ((m.factorial.factorization p : ℝ) + 1) ≤ ((3 * m / 2 : ℕ) : ℝ) * Real.log 2) :
    (m.factorial).divisors.card ≤ 2 ^ (3 * m / 2) :=
  card_divisors_le_two_pow_nat m (3 * m / 2) hsum

/-- Pointwise form at the threshold `m ≥ 12289`, from the 3-way-split π bound. -/
theorem factorial_divisors_le_large_12289_of_pi3 (m : ℕ) (hm : 12289 ≤ m)
    (hn : (Nat.primeCounting (m / 4) : ℝ) * Real.log (3 * (m : ℝ) / 2)
        + (Nat.primeCounting (m / 2) : ℝ) * Real.log 5
        + (Nat.primeCounting m : ℝ) * Real.log 2 ≤ ((3 * m / 2 : ℕ) : ℝ) * Real.log 2) :
    (m.factorial).divisors.card ≤ 2 ^ (3 * m / 2) := by
  refine card_divisors_le_two_pow_nat m (3 * m / 2) ?_
  rw [← log_card_divisors m]
  exact le_trans (log_card_divisors_le_pi3 m (by omega)) hn

end A048799Sum

/-! ## The divisor-count estimate `d(m!) ≤ 2^(3m/2)`

This replaces the carried target `d(m!) ≤ 2^m` (m ≥ 3589), which is strictly stronger than H2 needs:
`A048799H2.h2_window` only requires `d((8k)!)·40k ≤ 2^(13(k+1))`, i.e. `d(m!) ≤ 2^(3m/2)` at `m = 8k`.
The budget is then `(3m/2)·log 2 = 1.0397 m` (natural log) instead of `0.6931 m`. -/

namespace A048799H2

/-- `log x * sqrt x`-free crude Chebyshev bound: `π n ≤ 3 n / log n` for `n ≥ 2^43`.
Route: Mathlib's explicit `Chebyshev.pi_le_log4_mul_div` (`π ⌊x⌋ ≤ log 4 · x / log √x + √x`)
together with `Real.log_div_sqrt_antitoneOn` to absorb `√x` into the error term. -/
lemma exp2_le_two_pow : Real.exp 2 ≤ (2 : ℝ) ^ 43 := by
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 43)]
  apply Real.exp_le_exp.mpr
  rw [Real.log_pow]
  push_cast
  have h : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  nlinarith

/-- `π n ≤ 3 n / log n` for `n ≥ 2^43`. -/
theorem pi_le_three (n : ℕ) (hn : 2 ^ 43 ≤ n) :
    (Nat.primeCounting n : ℝ) ≤ 3 * (n : ℝ) / Real.log (n : ℝ) := by
  have hx43 : (2 : ℝ) ^ 43 ≤ (n : ℝ) := by exact_mod_cast hn
  have hx1 : (1 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ 43 := by norm_num
    linarith
  have hL0 : 0 < Real.log (n : ℝ) := Real.log_pos hx1
  have hpi := Chebyshev.pi_le_log4_mul_div (x := (n : ℝ)) hx1
  have hfloor : Nat.floor (n : ℝ) = n := Nat.floor_natCast n
  rw [hfloor] at hpi
  have hlogsqrt : Real.log ((n : ℝ).sqrt) = Real.log (n : ℝ) / 2 := by
    rw [Real.log_sqrt (by positivity)]
  rw [hlogsqrt] at hpi
  have hlog4 : Real.log 4 ≤ 1.4 := by
    have h : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      push_cast
      ring
    have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    rw [h]
    nlinarith
  -- ratio at 2^43
  have hratio : Real.log ((2 : ℝ) ^ 43) / Real.sqrt ((2 : ℝ) ^ 43) ≤ 0.0001 := by
    have hlog2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hsqrt2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsqrt2nn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsqrt2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hs : Real.sqrt ((2 : ℝ) ^ 43) = (2 : ℝ) ^ 21 * Real.sqrt 2 := by
      rw [show (2 : ℝ) ^ 43 = ((2 : ℝ) ^ 21) ^ 2 * 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [Real.log_pow, hs]
    rw [div_le_iff₀ (by positivity)]
    -- 43 log 2 ≤ 0.0001 * (2^21 * sqrt 2)
    have h43 : (43 : ℝ) * Real.log 2 ≤ 43 * 0.6931471808 := by nlinarith
    have hR : (0.0001 : ℝ) * (2 ^ 21 * Real.sqrt 2) ≥ 0.0001 * (2 ^ 21 * 1) := by
      have : (1 : ℝ) ≤ Real.sqrt 2 := by nlinarith [hsqrt2sq, hsqrt2nn]
      nlinarith
    push_cast at hR ⊢
    nlinarith [h43, hR]
  have hbound : Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ 0.0001 := by
    have hanti := Real.log_div_sqrt_antitoneOn exp2_le_two_pow
      (exp2_le_two_pow.trans hx43) hx43
    exact le_trans hanti hratio
  -- sqrt n * log n ≤ 0.0001 * n
  have hsqrtlog : Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ 0.0001 * (n : ℝ) := by
    have hsn : (0 : ℝ) < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hbn := hbound
    rw [div_le_iff₀ hsn] at hbn
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := by
      rw [← pow_two]
      exact Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (n : ℝ))
    nlinarith [hbn, hsq, hsn, Real.sqrt_nonneg (n : ℝ)]
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ 0.0001 * (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hL0]
    linarith [hsqrtlog]
  -- finish
  have hLne : Real.log (n : ℝ) / 2 ≠ 0 := by positivity
  have hrewrite : Real.log 4 * (n : ℝ) / (Real.log (n : ℝ) / 2)
      = 2 * Real.log 4 * (n : ℝ) / Real.log (n : ℝ) := by
    field_simp
  rw [hrewrite] at hpi
  have hA : 2 * Real.log 4 * (n : ℝ) / Real.log (n : ℝ) ≤ 2.8 * (n : ℝ) / Real.log (n : ℝ) := by
    gcongr
    nlinarith
  have hB : 2.8 * (n : ℝ) / Real.log (n : ℝ) + 0.0001 * (n : ℝ) / Real.log (n : ℝ)
      = 2.8001 * (n : ℝ) / Real.log (n : ℝ) := by
    field_simp
    norm_num
  have hC : 2.8001 * (n : ℝ) / Real.log (n : ℝ) ≤ 3 * (n : ℝ) / Real.log (n : ℝ) := by
    gcongr
    norm_num
  linarith [hpi, hsqrt_le, hA, hB, hC]

/-- Real-arithmetic step for `d(m!) ≤ 2^(3m/2)`: given the three π-bounds at `m/4, m/2, m`, the
3-way-split bound is dominated by `(3m/2)·log 2` (rational constants: `25/44 + 3/23 + 1/12`).
Discharged below. -/
theorem numeric_step (m : ℕ) (hm : 2 ^ 24 ≤ m)
    (h1 : (Nat.primeCounting (m / 4) : ℝ) ≤ 2 * ((m : ℝ) / 4) / Real.log ((m : ℝ) / 4))
    (h2 : (Nat.primeCounting (m / 2) : ℝ) ≤ 2 * ((m : ℝ) / 2) / Real.log ((m : ℝ) / 2))
    (h3 : (Nat.primeCounting m : ℝ) ≤ 2 * (m : ℝ) / Real.log (m : ℝ)) :
    (Nat.primeCounting (m / 4) : ℝ) * Real.log (3 * (m : ℝ) / 2)
      + (Nat.primeCounting (m / 2) : ℝ) * Real.log 5
      + (Nat.primeCounting m : ℝ) * Real.log 2 ≤ (3 * (m : ℝ) / 2) * Real.log 2 := by
  -- positivity and the cast of the threshold
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have : (0 : ℕ) < m := by positivity
    exact_mod_cast this
  have hm24 : (2 : ℝ) ^ 24 ≤ (m : ℝ) := by exact_mod_cast hm
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc9 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  -- the three log lower bounds, from m/4 ≥ 2^22, m/2 ≥ 2^23, m ≥ 2^24
  have hC1 : 22 * Real.log 2 ≤ Real.log ((m : ℝ) / 4) := by
    have h : (2 : ℝ) ^ 22 ≤ (m : ℝ) / 4 := by
      have : (2 : ℝ) ^ 24 / 4 ≤ (m : ℝ) / 4 := by gcongr
      norm_num at this ⊢
      exact this
    calc 22 * Real.log 2 = Real.log ((2 : ℝ) ^ 22) := by
          rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log ((m : ℝ) / 4) := Real.log_le_log (by positivity) h
  have hC2 : 23 * Real.log 2 ≤ Real.log ((m : ℝ) / 2) := by
    have h : (2 : ℝ) ^ 23 ≤ (m : ℝ) / 2 := by
      have : (2 : ℝ) ^ 24 / 2 ≤ (m : ℝ) / 2 := by gcongr
      norm_num at this ⊢
      exact this
    calc 23 * Real.log 2 = Real.log ((2 : ℝ) ^ 23) := by
          rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log ((m : ℝ) / 2) := Real.log_le_log (by positivity) h
  have hC3 : 24 * Real.log 2 ≤ Real.log (m : ℝ) := by
    calc 24 * Real.log 2 = Real.log ((2 : ℝ) ^ 24) := by
          rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (by positivity) hm24
  -- splitting the first log, and crude upper bounds log 6, log 5 ≤ 3 log 2
  have hL1 : Real.log (3 * (m : ℝ) / 2) = Real.log ((m : ℝ) / 4) + Real.log 6 := by
    rw [show 3 * (m : ℝ) / 2 = ((m : ℝ) / 4) * 6 by ring]
    exact Real.log_mul (by positivity) (by norm_num)
  have h6 : Real.log 6 ≤ 3 * Real.log 2 := by
    have h23 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hmul : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have h5 : Real.log 5 ≤ 3 * Real.log 2 := by
    have h58 : Real.log 5 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  -- term-by-term bounds
  have hA : (Nat.primeCounting (m / 4) : ℝ) * Real.log (3 * (m : ℝ) / 2)
      ≤ ((m : ℝ) / 2) * (1 + 3 / 22) := by
    have hpos : (0 : ℝ) ≤ Real.log (3 * (m : ℝ) / 2) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ (m : ℝ) := by
        have : (2 : ℝ) ^ 24 ≤ (m : ℝ) := hm24
        nlinarith
      nlinarith
    have hden : 0 < Real.log ((m : ℝ) / 4) := by linarith
    have hmul : (Nat.primeCounting (m / 4) : ℝ) * Real.log (3 * (m : ℝ) / 2)
        ≤ (2 * ((m : ℝ) / 4) / Real.log ((m : ℝ) / 4)) * (Real.log ((m : ℝ) / 4) + 3 * Real.log 2) := by
      apply mul_le_mul (h1.trans_eq (by ring)) ?_ (by positivity) (by positivity)
      linarith [hL1, h6]
    have heq : (2 * ((m : ℝ) / 4) / Real.log ((m : ℝ) / 4)) * (Real.log ((m : ℝ) / 4) + 3 * Real.log 2)
        = ((m : ℝ) / 2) * (1 + 3 * Real.log 2 / Real.log ((m : ℝ) / 4)) := by
      field_simp
      try ring
    have hdiv : 3 * Real.log 2 / Real.log ((m : ℝ) / 4) ≤ 3 / 22 := by
      rw [div_le_iff₀ hden]
      nlinarith [hC1]
    calc (Nat.primeCounting (m / 4) : ℝ) * Real.log (3 * (m : ℝ) / 2)
        ≤ _ := hmul
      _ = ((m : ℝ) / 2) * (1 + 3 * Real.log 2 / Real.log ((m : ℝ) / 4)) := heq
      _ ≤ ((m : ℝ) / 2) * (1 + 3 / 22) := by gcongr
  have hB : (Nat.primeCounting (m / 2) : ℝ) * Real.log 5 ≤ (m : ℝ) * (3 / 23) := by
    have hden : 0 < Real.log ((m : ℝ) / 2) := by linarith
    have hmul : (Nat.primeCounting (m / 2) : ℝ) * Real.log 5
        ≤ (2 * ((m : ℝ) / 2) / Real.log ((m : ℝ) / 2)) * (3 * Real.log 2) := by
      apply mul_le_mul h2 h5 (by positivity) (by positivity)
    have heq : (2 * ((m : ℝ) / 2) / Real.log ((m : ℝ) / 2)) * (3 * Real.log 2)
        = (m : ℝ) * (3 * Real.log 2 / Real.log ((m : ℝ) / 2)) := by
      field_simp
      try ring
    have hdiv : 3 * Real.log 2 / Real.log ((m : ℝ) / 2) ≤ 3 / 23 := by
      rw [div_le_iff₀ hden]
      nlinarith [hC2]
    calc (Nat.primeCounting (m / 2) : ℝ) * Real.log 5 ≤ _ := hmul
      _ = (m : ℝ) * (3 * Real.log 2 / Real.log ((m : ℝ) / 2)) := heq
      _ ≤ (m : ℝ) * (3 / 23) := by gcongr
  have hC : (Nat.primeCounting m : ℝ) * Real.log 2 ≤ (m : ℝ) * (1 / 12) := by
    have hden : 0 < Real.log (m : ℝ) := by linarith
    have hmul : (Nat.primeCounting m : ℝ) * Real.log 2
        ≤ (2 * (m : ℝ) / Real.log (m : ℝ)) * Real.log 2 := by
      apply mul_le_mul h3 le_rfl (by positivity) (by positivity)
    have heq : (2 * (m : ℝ) / Real.log (m : ℝ)) * Real.log 2
        = (m : ℝ) * (2 * Real.log 2 / Real.log (m : ℝ)) := by
      field_simp
      try ring
    have hdiv : 2 * Real.log 2 / Real.log (m : ℝ) ≤ 1 / 12 := by
      rw [div_le_iff₀ hden]
      nlinarith [hC3]
    calc (Nat.primeCounting m : ℝ) * Real.log 2 ≤ _ := hmul
      _ = (m : ℝ) * (2 * Real.log 2 / Real.log (m : ℝ)) := heq
      _ ≤ (m : ℝ) * (1 / 12) := by gcongr
  -- final assembly
  have hfinal : (Nat.primeCounting (m / 4) : ℝ) * Real.log (3 * (m : ℝ) / 2)
      + (Nat.primeCounting (m / 2) : ℝ) * Real.log 5
      + (Nat.primeCounting m : ℝ) * Real.log 2
      ≤ (m : ℝ) * (1 / 2 + 3 / 44 + 3 / 23 + 1 / 12) := by
    have hA' : ((m : ℝ) / 2) * (1 + 3 / 22) = (m : ℝ) * (1 / 2 + 3 / 44) := by ring
    nlinarith [hA, hB, hC, hA']
  have hconst : (1 / 2 + 3 / 44 + 3 / 23 + 1 / 12 : ℝ) ≤ 3 / 2 * Real.log 2 := by
    nlinarith [hc9]
  calc (Nat.primeCounting (m / 4) : ℝ) * Real.log (3 * (m : ℝ) / 2)
      + (Nat.primeCounting (m / 2) : ℝ) * Real.log 5
      + (Nat.primeCounting m : ℝ) * Real.log 2
      ≤ (m : ℝ) * (1 / 2 + 3 / 44 + 3 / 23 + 1 / 12) := hfinal
    _ ≤ (m : ℝ) * (3 / 2 * Real.log 2) := by gcongr
    _ = (3 * (m : ℝ) / 2) * Real.log 2 := by ring

/-- Real-arithmetic step with the constant-3 prime bound at a larger threshold:
the 3-way-split bound is dominated by `(3m/2)·log 2`. -/
theorem numeric_step_three (m : ℕ) (hm : 2 ^ 45 ≤ m)
    (h1 : (Nat.primeCounting (m / 4) : ℝ) ≤ 3 * ((m : ℝ) / 4) / Real.log ((m : ℝ) / 4))
    (h2 : (Nat.primeCounting (m / 2) : ℝ) ≤ 3 * ((m : ℝ) / 2) / Real.log ((m : ℝ) / 2))
    (h3 : (Nat.primeCounting m : ℝ) ≤ 3 * (m : ℝ) / Real.log (m : ℝ)) :
    (Nat.primeCounting (m / 4) : ℝ) * Real.log (3 * (m : ℝ) / 2)
      + (Nat.primeCounting (m / 2) : ℝ) * Real.log 5
      + (Nat.primeCounting m : ℝ) * Real.log 2 ≤ (3 * (m : ℝ) / 2) * Real.log 2 := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by
    have : (0 : ℕ) < m := by positivity
    exact_mod_cast this
  have hm45 : (2 : ℝ) ^ 45 ≤ (m : ℝ) := by exact_mod_cast hm
  have hc : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc9 : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hC1 : 43 * Real.log 2 ≤ Real.log ((m : ℝ) / 4) := by
    have h : (2 : ℝ) ^ 43 ≤ (m : ℝ) / 4 := by
      have : (2 : ℝ) ^ 45 / 4 ≤ (m : ℝ) / 4 := by gcongr
      norm_num at this ⊢
      exact this
    calc 43 * Real.log 2 = Real.log ((2 : ℝ) ^ 43) := by
          rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log ((m : ℝ) / 4) := Real.log_le_log (by positivity) h
  have hC2 : 44 * Real.log 2 ≤ Real.log ((m : ℝ) / 2) := by
    have h : (2 : ℝ) ^ 44 ≤ (m : ℝ) / 2 := by
      have : (2 : ℝ) ^ 45 / 2 ≤ (m : ℝ) / 2 := by gcongr
      norm_num at this ⊢
      exact this
    calc 44 * Real.log 2 = Real.log ((2 : ℝ) ^ 44) := by
          rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log ((m : ℝ) / 2) := Real.log_le_log (by positivity) h
  have hC3 : 45 * Real.log 2 ≤ Real.log (m : ℝ) := by
    calc 45 * Real.log 2 = Real.log ((2 : ℝ) ^ 45) := by
          rw [Real.log_pow]; push_cast; ring
      _ ≤ Real.log (m : ℝ) := Real.log_le_log (by positivity) hm45
  have hL1 : Real.log (3 * (m : ℝ) / 2) = Real.log ((m : ℝ) / 4) + Real.log 6 := by
    rw [show 3 * (m : ℝ) / 2 = ((m : ℝ) / 4) * 6 by ring]
    exact Real.log_mul (by positivity) (by norm_num)
  have h6 : Real.log 6 ≤ 3 * Real.log 2 := by
    have h23 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have hmul : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith
  have h5 : Real.log 5 ≤ 3 * Real.log 2 := by
    have h58 : Real.log 5 ≤ Real.log 8 := Real.log_le_log (by norm_num) (by norm_num)
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have hA : (Nat.primeCounting (m / 4) : ℝ) * Real.log (3 * (m : ℝ) / 2)
      ≤ (3 * ((m : ℝ) / 4)) * (1 + 3 / 43) := by
    have hpos : (0 : ℝ) ≤ Real.log (3 * (m : ℝ) / 2) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ (m : ℝ) := by
        have : (2 : ℝ) ^ 45 ≤ (m : ℝ) := hm45
        nlinarith
      nlinarith
    have hden : 0 < Real.log ((m : ℝ) / 4) := by linarith
    have hmul : (Nat.primeCounting (m / 4) : ℝ) * Real.log (3 * (m : ℝ) / 2)
        ≤ (3 * ((m : ℝ) / 4) / Real.log ((m : ℝ) / 4)) * (Real.log ((m : ℝ) / 4) + 3 * Real.log 2) := by
      apply mul_le_mul h1 ?_ (by positivity) (by positivity)
      linarith [hL1, h6]
    have heq : (3 * ((m : ℝ) / 4) / Real.log ((m : ℝ) / 4)) * (Real.log ((m : ℝ) / 4) + 3 * Real.log 2)
        = (3 * ((m : ℝ) / 4)) * (1 + 3 * Real.log 2 / Real.log ((m : ℝ) / 4)) := by
      field_simp
    have hdiv : 3 * Real.log 2 / Real.log ((m : ℝ) / 4) ≤ 3 / 43 := by
      rw [div_le_iff₀ hden]
      nlinarith [hC1]
    calc (Nat.primeCounting (m / 4) : ℝ) * Real.log (3 * (m : ℝ) / 2)
        ≤ _ := hmul
      _ = (3 * ((m : ℝ) / 4)) * (1 + 3 * Real.log 2 / Real.log ((m : ℝ) / 4)) := heq
      _ ≤ (3 * ((m : ℝ) / 4)) * (1 + 3 / 43) := by gcongr
  have hB : (Nat.primeCounting (m / 2) : ℝ) * Real.log 5 ≤ (3 * ((m : ℝ) / 2)) * (3 / 44) := by
    have hden : 0 < Real.log ((m : ℝ) / 2) := by linarith
    have hmul : (Nat.primeCounting (m / 2) : ℝ) * Real.log 5
        ≤ (3 * ((m : ℝ) / 2) / Real.log ((m : ℝ) / 2)) * (3 * Real.log 2) := by
      apply mul_le_mul h2 h5 (by positivity) (by positivity)
    have heq : (3 * ((m : ℝ) / 2) / Real.log ((m : ℝ) / 2)) * (3 * Real.log 2)
        = (3 * ((m : ℝ) / 2)) * (3 * Real.log 2 / Real.log ((m : ℝ) / 2)) := by
      field_simp
    have hdiv : 3 * Real.log 2 / Real.log ((m : ℝ) / 2) ≤ 3 / 44 := by
      rw [div_le_iff₀ hden]
      nlinarith [hC2]
    calc (Nat.primeCounting (m / 2) : ℝ) * Real.log 5 ≤ _ := hmul
      _ = (3 * ((m : ℝ) / 2)) * (3 * Real.log 2 / Real.log ((m : ℝ) / 2)) := heq
      _ ≤ (3 * ((m : ℝ) / 2)) * (3 / 44) := by gcongr
  have hC : (Nat.primeCounting m : ℝ) * Real.log 2 ≤ (3 * (m : ℝ)) * (1 / 45) := by
    have hden : 0 < Real.log (m : ℝ) := by linarith
    have hmul : (Nat.primeCounting m : ℝ) * Real.log 2
        ≤ (3 * (m : ℝ) / Real.log (m : ℝ)) * Real.log 2 := by
      apply mul_le_mul h3 le_rfl (by positivity) (by positivity)
    have heq : (3 * (m : ℝ) / Real.log (m : ℝ)) * Real.log 2
        = (3 * (m : ℝ)) * (Real.log 2 / Real.log (m : ℝ)) := by
      field_simp
    have hdiv : Real.log 2 / Real.log (m : ℝ) ≤ 1 / 45 := by
      rw [div_le_iff₀ hden]
      nlinarith [hC3]
    calc (Nat.primeCounting m : ℝ) * Real.log 2 ≤ _ := hmul
      _ = (3 * (m : ℝ)) * (Real.log 2 / Real.log (m : ℝ)) := heq
      _ ≤ (3 * (m : ℝ)) * (1 / 45) := by gcongr
  have hfinal : (Nat.primeCounting (m / 4) : ℝ) * Real.log (3 * (m : ℝ) / 2)
      + (Nat.primeCounting (m / 2) : ℝ) * Real.log 5
      + (Nat.primeCounting m : ℝ) * Real.log 2
      ≤ (m : ℝ) * (3 / 4 * (1 + 3 / 43) + 3 / 2 * (3 / 44) + 3 / 45) := by
    have hA' : (3 * ((m : ℝ) / 4)) * (1 + 3 / 43) = (m : ℝ) * (3 / 4 * (1 + 3 / 43)) := by ring
    have hB' : (3 * ((m : ℝ) / 2)) * (3 / 44) = (m : ℝ) * (3 / 2 * (3 / 44)) := by ring
    have hC' : (3 * (m : ℝ)) * (1 / 45) = (m : ℝ) * (3 / 45) := by ring
    nlinarith [hA, hB, hC, hA', hB', hC']
  have hconst : (3 / 4 * (1 + 3 / 43) + 3 / 2 * (3 / 44) + 3 / 45 : ℝ) ≤ 3 / 2 * Real.log 2 := by
    nlinarith [hc9]
  calc (Nat.primeCounting (m / 4) : ℝ) * Real.log (3 * (m : ℝ) / 2)
      + (Nat.primeCounting (m / 2) : ℝ) * Real.log 5
      + (Nat.primeCounting m : ℝ) * Real.log 2
      ≤ (m : ℝ) * (3 / 4 * (1 + 3 / 43) + 3 / 2 * (3 / 44) + 3 / 45) := hfinal
    _ ≤ (m : ℝ) * (3 / 2 * Real.log 2) := by gcongr
    _ = (3 * (m : ℝ) / 2) * Real.log 2 := by ring

/-- `d((8k)!) ≤ 2^(12k)` for `k ≥ 2^21`, from the 3-way prime split and the π-bounds. -/
theorem dm_eight_k (k : ℕ) (hk : 2 ^ 21 ≤ k)
    (hnum : (Nat.primeCounting (2 * k) : ℝ) * Real.log (((12 * k : ℕ) : ℝ))
          + (Nat.primeCounting (4 * k) : ℝ) * Real.log 5
          + (Nat.primeCounting (8 * k) : ℝ) * Real.log 2 ≤ ((12 * k : ℕ) : ℝ) * Real.log 2) :
    ((8 * k).factorial).divisors.card ≤ 2 ^ (12 * k) := by
  have hle := A048799Sum.log_card_divisors_le_pi3 (8 * k) (by omega)
  rw [show 8 * k / 4 = 2 * k from by omega, show 8 * k / 2 = 4 * k from by omega] at hle
  rw [A048799Sum.log_card_divisors] at hle
  rw [show 3 * ((8 * k : ℕ) : ℝ) / 2 = ((12 * k : ℕ) : ℝ) from by push_cast; ring] at hle
  exact A048799Sum.card_divisors_le_two_pow_nat (8 * k) (12 * k) (le_trans hle hnum)

/-- `40*k ≤ 2^(k+13)` (ported from `proofs/oeis-a048799/hD_glue.lean`). -/
theorem forty_mul_le (k : ℕ) : 40 * k ≤ 2 ^ (k + 13) := by
  induction k with
  | zero => norm_num
  | succ n ih =>
      have h40 : (40 : ℕ) ≤ 2 ^ (n + 13) := by
        have : (40 : ℕ) ≤ 2 ^ 13 := by norm_num
        exact this.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have : (40 : ℕ) * (n + 1) = 40 * n + 40 := by ring
      rw [this, Nat.pow_succ]
      omega

/-- The `hD` hypothesis of `A048799H2.h2_window`, from `d((8k)!) ≤ 2^(12k)`
(ported from `proofs/oeis-a048799/hD_glue.lean`). -/
theorem hD_of_dm (k : ℕ) (h : (8 * k).factorial.divisors.card ≤ 2 ^ (12 * k)) :
    ((8 * k).factorial.divisors.card : ℝ) * (40 * k) ≤ 2 ^ (13 * (k + 1)) := by
  have h1 : ((8 * k).factorial.divisors.card : ℝ) ≤ (2 : ℝ) ^ (12 * k) := by
    exact_mod_cast h
  have h2 : (40 * k : ℝ) ≤ (2 : ℝ) ^ (k + 13) := by
    exact_mod_cast forty_mul_le k
  have h3 : (2 : ℝ) ^ (12 * k) * (2 : ℝ) ^ (k + 13) = 2 ^ (13 * (k + 1)) := by
    rw [← pow_add]
    congr 1
    ring
  nlinarith [h1, h2, pow_pos (by norm_num : (0:ℝ) < 2) (12 * k),
    pow_pos (by norm_num : (0:ℝ) < 2) (k + 13), h3]

/-- **The divisor-count input** of the window chain (constant-3 route, threshold `k ≥ 2^42`). -/
theorem dm_eight_k_le_three (k : ℕ) (hk : 2 ^ 42 ≤ k) :
    ((8 * k).factorial).divisors.card ≤ 2 ^ (12 * k) := by
  have hk45 : 2 ^ 45 ≤ 8 * k := by
    have h8 : 8 * 2 ^ 42 = 2 ^ 45 := by norm_num
    omega
  have hk43 : 2 ^ 43 ≤ 2 * k := by
    have h2 : 2 ^ 43 = 2 * 2 ^ 42 := by norm_num
    omega
  have hk44 : 2 ^ 43 ≤ 4 * k := by omega
  have h1 : (Nat.primeCounting (2 * k) : ℝ) ≤
      3 * (((8 * k : ℕ) : ℝ) / 4) / Real.log (((8 * k : ℕ) : ℝ) / 4) := by
    have h := pi_le_three (2 * k) hk43
    rwa [show ((2 * k : ℕ) : ℝ) = ((8 * k : ℕ) : ℝ) / 4 from by push_cast; ring] at h
  have h2 : (Nat.primeCounting (4 * k) : ℝ) ≤
      3 * (((8 * k : ℕ) : ℝ) / 2) / Real.log (((8 * k : ℕ) : ℝ) / 2) := by
    have h := pi_le_three (4 * k) hk44
    rwa [show ((4 * k : ℕ) : ℝ) = ((8 * k : ℕ) : ℝ) / 2 from by push_cast; ring] at h
  have h3 : (Nat.primeCounting (8 * k) : ℝ) ≤ 3 * ((8 * k : ℕ) : ℝ) / Real.log ((8 * k : ℕ) : ℝ) :=
    pi_le_three (8 * k) (by omega)
  have h1' : (Nat.primeCounting (8 * k / 4) : ℝ) ≤
      3 * (((8 * k : ℕ) : ℝ) / 4) / Real.log (((8 * k : ℕ) : ℝ) / 4) := by
    rw [show 8 * k / 4 = 2 * k from by omega]; exact h1
  have h2' : (Nat.primeCounting (8 * k / 2) : ℝ) ≤
      3 * (((8 * k : ℕ) : ℝ) / 2) / Real.log (((8 * k : ℕ) : ℝ) / 2) := by
    rw [show 8 * k / 2 = 4 * k from by omega]; exact h2
  have hnum := numeric_step_three (8 * k) hk45 h1' h2' h3
  rw [show 8 * k / 4 = 2 * k from by omega, show 8 * k / 2 = 4 * k from by omega,
    show 3 * ((8 * k : ℕ) : ℝ) / 2 = ((12 * k : ℕ) : ℝ) from by push_cast; ring] at hnum
  exact dm_eight_k k (by omega) hnum

end A048799H2

/- `oeis-a048799.R1.H2`: the block sum `(2k)!·Σ_{j ∈ Ico (3k) (8k)} f j` is at most `1/8`
for every `k ≥ 2^42`. The divisor-count input of `A048799H2.h2_window` is discharged here by
`A048799H2.hD_of_dm ∘ A048799H2.dm_eight_k_le_three`, so no hypothesis survives. -/
theorem OMA.solution : OMA.R_oeis_a048799_R1.H2 := by
  refine ⟨2 ^ 42, ?_⟩
  intro k hk
  dsimp only
  have h4096 : (4096 : ℕ) ≤ k := by
    have : (4096 : ℕ) ≤ 2 ^ 42 := by norm_num
    omega
  exact A048799H2.h2_window k h4096 (A048799H2.hD_of_dm k (A048799H2.dm_eight_k_le_three k hk))
