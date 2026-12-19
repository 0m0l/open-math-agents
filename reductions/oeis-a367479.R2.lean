-- Helper lemmas and strong-induction scaffolding adapted from reductions/oeis-a367479.R1.lean (lefttosolve main); the new hypotheses and square-scale argument are ours.
-- Credit: @MBimrose
import OMAStatements.S_oeis_a367479
import Mathlib

/-!
# A367479 — repaired reduction: escape from the growing residue class at the square scale

The merged reduction `reductions/oeis-a367479.R1.lean` splits the conjecture into

* `H1` a *uniform* bound `K` on consecutive iterates `≡ 5 (mod 6)`, and
* `H2 : ∀ K p, p ≤ 4 ^ (K + 1) → p.Prime → p reaches 2`.

`H2` is **not weaker than the target**: taking `K := p` gives `p ≤ 4 ^ (p + 1)` for every `p`,
so `H2` alone implies the conjecture, and the target implies `H2` trivially.  Hence R1 really
contains a single independent statement (`H1`), and `H1` is heuristically *false*: the iterates
stay in the class `5 (mod 6)` with density about `1/2` per step, so runs of every length are
expected among the primes (the largest observed run below `10^9` has length 25, at
`p = 713917223`).  So R1 is vacuous in one direction and heuristically false.

This file replaces it by a reduction whose two hypotheses are both genuinely weaker than the
target and both open.

## Structure of the map (`step`)

For a prime `p`:

* if `p % 6 = 5` then `step p = nextPrime (p + ceilSqrt p) > p` — the orbit *grows*;
* if `p % 6 ≠ 5` then `step p = prevPrime (ceilSqrt p) ≤ ceilSqrt p`, and `ceilSqrt p < p`
  for `p ≥ 3` — the orbit *collapses* to about `√p`.

So growth can only happen on a run of consecutive states `≡ 5 (mod 6)`, and the run must be left
before the value reaches `p ^ 2` for the following collapse to land strictly below the starting
point `p`.  That is the only obstruction to a strong induction, which is exactly what `H1` states.

## The two hypotheses

`H1` (hard core): from a prime `p ≡ 5 (mod 6)`, `p ≥ 1000`, the orbit leaves the growing class
*before* the value exceeds `(p - 1) ^ 2`.  Note that `H1` says nothing about reaching `2`, and it
imposes no uniform bound on run lengths: consecutive growing steps increase the value by at least
`ceilSqrt p ≥ 2`, so a run may have up to about `p ^ (3/2) / 2` steps and still satisfy `H1`.
Compare R1's `H1`, which demands one fixed `K` for all primes.

`H2` (finite base, tractable): every prime `p ≤ 1000` reaches `2`.  This is a finite computation
through an explicit prime successor/predecessor table; it is the only place where small cases are
checked.
-/

namespace OMA.R_oeis_a367479_R2

open OMA.S_oeis_a367479

/-- `H1`: from a prime `p ≡ 5 (mod 6)` above `1000`, the orbit leaves the growing residue class
before the value exceeds `(p - 1) ^ 2`. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 ≤ p → p % 6 = 5 →
    ∃ k : ℕ, (step^[k] p) % 6 ≠ 5 ∧ step^[k] p ≤ (p - 1) ^ 2

/-- `H2`: every prime in the finite initial range reaches `2`. -/
def H2 : Prop :=
  ∀ p : ℕ, p ≤ 1000 → p.Prime → ∃ r : ℕ, step^[r] p = 2

/-! ## Elementary facts about the map (no `sorry`, no new assumption) -/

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

/-- For `p ≥ 3` one step of the collapsing branch is strictly smaller than `p`. -/
theorem ceilSqrt_lt_self {p : ℕ} (hp : 3 ≤ p) : ceilSqrt p < p := by
  have hle : ceilSqrt p ≤ p - 1 := by
    apply Nat.ceil_le.mpr
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have hR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hnn : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    refine Real.sqrt_le_iff.mpr ⟨hnn, ?_⟩
    nlinarith [hR]
  omega

/-- If the value stays below `(p - 1) ^ 2`, the collapse lands below `p`. -/
theorem ceilSqrt_lt_of_le_sq {q p : ℕ} (hp : 3 ≤ p) (hq : q ≤ (p - 1) ^ 2) :
    ceilSqrt q < p := by
  have hle : ceilSqrt q ≤ p - 1 := by
    apply Nat.ceil_le.mpr
    have hq' : (q : ℝ) ≤ ((p - 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hq
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    rw [hcast] at hq' ⊢
    have hR : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have hnn : (0 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    exact Real.sqrt_le_iff.mpr ⟨hnn, hq'⟩
  omega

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

/-! ## The assembly -/

/-- `H1 → H2 → the target` by strong induction: at a prime `p > 1000` either the orbit is
already collapsing (`p % 6 ≠ 5`, one step lands below `p`) or `H1` takes it out of the growing
class while the value is still below `(p - 1) ^ 2`, so the following collapse lands below `p`. -/
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367479.main := by
  rintro h1 h2 p hp
  induction p using Nat.strong_induction_on with
  | h p ih =>
    rcases le_or_gt p 1000 with hsmall | hlarge
    · exact h2 p hsmall hp
    · have hp3 : 3 ≤ p := by omega
      by_cases hres : p % 6 = 5
      · obtain ⟨k, hkres, hkbound⟩ := h1 p hp (by omega) hres
        have hqprime : (step^[k] p).Prime := iterate_prime hp k
        have hdown : step (step^[k] p) < p := by
          rw [step, if_neg hkres]
          exact (prevPrime_spec (ceilSqrt_ge_two hqprime)).2.trans_lt
            (ceilSqrt_lt_of_le_sq hp3 hkbound)
        obtain ⟨r, hr⟩ := ih (step (step^[k] p)) hdown (step_prime hqprime)
        refine ⟨r + (k + 1), ?_⟩
        rw [Function.iterate_add_apply, Function.iterate_succ_apply', hr]
      · have hdown : step p < p := by
          rw [step, if_neg hres]
          exact (prevPrime_spec (ceilSqrt_ge_two hp)).2.trans_lt (ceilSqrt_lt_self hp3)
        obtain ⟨r, hr⟩ := ih (step p) hdown (step_prime hp)
        exact ⟨r + 1, by rw [Function.iterate_succ_apply]; exact hr⟩

end OMA.R_oeis_a367479_R2
