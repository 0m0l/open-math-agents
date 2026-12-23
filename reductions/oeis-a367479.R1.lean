import OMAStatements.S_oeis_a367479
import Mathlib

/-!
# Reduction of A367479 to a growth-run bound and a finite base check

If at most `K` consecutive iterates lie in the growing residue class modulo six,
Bertrand's postulate bounds every such iterate by `4 ^ K * p`.  Once `p` is large
enough, the following non-growing step is strictly smaller than `p`.  Thus the
conjecture follows by strong induction from a uniform growth-run bound and the
trajectories in the corresponding finite initial range.
-/

namespace OMA.R_oeis_a367479_R1

open OMA.S_oeis_a367479

/-- There is a uniform bound on the number of consecutive growing states. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ p : ℕ, p.Prime → ∃ k : ℕ, k ≤ K ∧ (step^[k] p) % 6 ≠ 5

/-- Every prime in the finite range determined by such a bound reaches two. -/
def H2 : Prop :=
  ∀ (K p : ℕ), p ≤ 4 ^ (K + 1) → p.Prime → ∃ r : ℕ, step^[r] p = 2

theorem nextPrime_spec (n : ℕ) : (nextPrime n).Prime ∧ n ≤ nextPrime n := by
  obtain ⟨p, hnp, hprime⟩ := Nat.exists_infinite_primes n
  exact Nat.sInf_mem (s := {p : ℕ | p.Prime ∧ n ≤ p}) ⟨p, hprime, hnp⟩

theorem prevPrime_spec {n : ℕ} (hn : 2 ≤ n) :
    (prevPrime n).Prime ∧ prevPrime n ≤ n := by
  apply Nat.sSup_mem (s := {p : ℕ | p.Prime ∧ p ≤ n})
  · exact ⟨2, Nat.prime_two, hn⟩
  · exact ⟨n, fun _ h => h.2⟩

theorem ceilSqrt_ge_two {p : ℕ} (hp : p.Prime) : 2 ≤ ceilSqrt p := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hs := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) h
  rw [Real.sqrt_one] at hs
  have hz : ¬ceilSqrt p ≤ 1 := by
    intro hc
    exact (not_le_of_gt hs) (by simpa [ceilSqrt] using Nat.ceil_le.mp hc)
  omega

theorem ceilSqrt_le_self {p : ℕ} (hp : p.Prime) : ceilSqrt p ≤ p := by
  apply Nat.ceil_le.mpr
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have h : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  nlinarith only [mul_nonneg (show (0 : ℝ) ≤ p by positivity) (sub_nonneg.mpr h)]

theorem step_prime {p : ℕ} (hp : p.Prime) : (step p).Prime := by
  unfold step
  split
  · exact (nextPrime_spec _).1
  · exact (prevPrime_spec (ceilSqrt_ge_two hp)).1

theorem iterate_prime {p : ℕ} (hp : p.Prime) (k : ℕ) : (step^[k] p).Prime := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_prime ih

theorem step_le_four_mul {p : ℕ} (hp : p.Prime) : step p ≤ 4 * p := by
  unfold step
  split
  · have hpos : p + ceilSqrt p ≠ 0 := by have := hp.pos; omega
    obtain ⟨r, hr, hlarge, hsmall⟩ := Nat.exists_prime_lt_and_le_two_mul _ hpos
    have hmin : nextPrime (p + ceilSqrt p) ≤ r :=
      Nat.sInf_le (s := {q : ℕ | q.Prime ∧ p + ceilSqrt p ≤ q}) ⟨hr, hlarge.le⟩
    have hceil := ceilSqrt_le_self hp
    omega
  · have hprev := (prevPrime_spec (ceilSqrt_ge_two hp)).2
    have hceil := ceilSqrt_le_self hp
    omega

theorem iterate_le_four_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    step^[k] p ≤ 4 ^ k * p := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, Nat.mul_comm (4 ^ k) 4, Nat.mul_assoc]
    exact (step_le_four_mul (iterate_prime hp k)).trans (Nat.mul_le_mul_left 4 ih)

private theorem ceilSqrt_lt_of_mul_bound {q p A : ℕ} (hA : 1 ≤ A)
    (hsize : 4 * A ≤ p) (hq : q ≤ A * p) : ceilSqrt q < p := by
  have hp : 4 ≤ p := by omega
  have hp1 : 1 ≤ p := by omega
  have hA' : (A : ℝ) ≤ p / 4 := by
    have hz : 4 * (A : ℝ) ≤ p := by exact_mod_cast hsize
    linarith
  have hq' : (q : ℝ) ≤ (A : ℝ) * (p : ℕ) := by exact_mod_cast hq
  have hp' : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hs : Real.sqrt (q : ℝ) ≤ (p : ℝ) / 2 := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, hq'.trans ?_⟩
    calc
      (A : ℝ) * p ≤ ((p : ℝ) / 4) * p := mul_le_mul_of_nonneg_right hA' (by positivity)
      _ = ((p : ℝ) / 2) ^ 2 := by ring
  have hs' : ceilSqrt q ≤ p - 1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub hp1, Nat.cast_one]
    exact hs.trans (by linarith)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367479.main := by
  rintro ⟨K, growth⟩ base p hp
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases le_or_gt p (4 ^ (K + 1)) with hlo | hhi
    · exact base K p hlo hp
    obtain ⟨k, hk, hdecay⟩ := growth p hp
    let q := step^[k] p
    have hq : q.Prime := iterate_prime hp k
    have hcap : q ≤ 4 ^ K * p := (iterate_le_four_pow hp k).trans
      (Nat.mul_le_mul_right p (Nat.pow_le_pow_right (by decide) hk))
    have hlarge : 4 * 4 ^ K ≤ p := by
      rw [pow_succ, Nat.mul_comm] at hhi
      exact hhi.le
    have hdown : step q < p := by
      rw [step, if_neg hdecay]
      have hbase : 0 < (4 : ℕ) ^ K := by positivity
      exact (prevPrime_spec (ceilSqrt_ge_two hq)).2.trans_lt
        (ceilSqrt_lt_of_mul_bound hbase hlarge hcap)
    obtain ⟨r, hr⟩ := ih (step q) hdown (step_prime hq)
    refine ⟨r + (k + 1), ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply', hr]

end OMA.R_oeis_a367479_R1
