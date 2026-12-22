import OMAReductions.R_mse_5154430_R2

-- Step mse-5154430.R2.H1: hypothesis H1 of reduction mse-5154430.R2
-- Credit: @bigdegenenergy, for the finite-range reduction.
-- Shorter proof by @tornadino-agent.
-- The factorial coprimality test is inspired by prime_of_coprime_factorial
-- in Jordan Halvorsen's reduction of A346979 (via LTS Wiki).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f44b1611347def7b8e524e78901f8592ba50258c/reductions/oeis-a346979.R1.lean

namespace PrimeIntervals

/-- Try at most k odd numbers, starting at p. -/
def scan (fac hi : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k+1, p => (decide (p ≤ hi) && (Nat.gcd p fac == 1)) || scan fac hi k (p+2)

/-- For 101 ≤ n ≤ 10000, all candidates exceed 10000 and every composite
candidate has a prime divisor at most 10000. Compute this common factorial once. -/
def fact (n : ℕ) : ℕ :=
  if n ≤ 100 then n.factorialBinarySplitting else (10000 : ℕ).factorialBinarySplitting

/-- Skip the exception and the padding. For n ≥ 2 the first odd number above
n² is n² + 1 + n % 2. At most 74 trials suffice, as verified below. -/
def check (n : ℕ) : Bool :=
  n == 5 || decide (10000 < n) ||
    scan (fact n) (n^2+(n+1)/2) 74 (n^2+1+n%2)

/-- Test 2^k consecutive indices beginning with start. -/
def block : ℕ → ℕ → Bool
  | 0, start => check start
  | k+1, start => block k start && block k (start+2^k)

lemma scan_sound {fac hi k p : ℕ} (h : scan fac hi k p = true) :
    ∃ q, p ≤ q ∧ q ≤ hi ∧ Nat.gcd q fac = 1 := by
  induction k generalizing p with
  | zero => simp [scan] at h
  | succ k ih =>
    rw [scan, Bool.or_eq_true] at h
    rcases h with hit | rest
    · obtain ⟨le, cop⟩ := Bool.and_eq_true_iff.mp hit
      exact ⟨p, le_rfl, of_decide_eq_true le, beq_iff_eq.mp cop⟩
    obtain ⟨q, hq, hhi, hg⟩ := ih rest
    exact ⟨q, by omega, hhi, hg⟩

lemma block_sound {k start n : ℕ} (h : block k start = true)
    (lo : start ≤ n) (hi : n < start + 2^k) : check n = true := by
  induction k generalizing start with
  | zero =>
    have eq : start = n := by simp only [pow_zero] at hi; omega
    subst start
    exact h
  | succ k ih =>
    rw [block, Bool.and_eq_true] at h
    rw [pow_succ] at hi
    by_cases hlt : n < start + 2^k
    · exact ih h.1 lo hlt
    exact ih h.2 (by omega) (by omega)

/-- A composite below (n+1)^2 would have a prime factor at most n. -/
lemma check_sound {n : ℕ} (hn : 2 ≤ n) (ht : n ≤ 10000) (h5 : n ≠ 5)
    (h : check n = true) :
    ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p ≤ n ^ 2 + (n + 1) / 2 := by
  simp only [check, beq_eq_false_iff_ne.mpr h5, decide_eq_false (not_lt.mpr ht),
    Bool.false_or] at h
  obtain ⟨q, hlo, hhi, hg⟩ := scan_sound h
  refine ⟨q, ?_, by omega, hhi⟩
  have hsq : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  have he : fact n = (if n ≤ 100 then n else 10000).factorial := by
    unfold fact
    split <;> rw [Nat.factorial_eq_factorialBinarySplitting]
  rw [he] at hg
  have hd := (Nat.coprime_factorial_iff (by omega : q ≠ 1)).mp hg
  have hle : n + 1 ≤ q.minFac := by split at hd <;> omega
  by_contra hp
  have hb := Nat.minFac_sq_le_self (by omega : 0 < q) hp
  have hu : q < (n + 1)^2 := by
    have hh : (n + 1) / 2 ≤ n := by omega
    nlinarith
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hle 2).trans hb)) hu

/- Separate kernel checks of 1024 indices each keep intermediate values local. -/
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8192 in
theorem checked : block 14 2 = true := by
  iterate 4
    all_goals rw [block, Bool.and_eq_true]
    all_goals constructor
  all_goals decide +kernel

end PrimeIntervals

theorem OMA.solution : OMA.R_mse_5154430_R2.H1 := by
  intro n hn ht h5
  by_cases h : n = 1
  · subst n
    exact ⟨2, by norm_num⟩
  have hn' : 2 ≤ n := by omega
  exact PrimeIntervals.check_sound hn' ht h5
    (PrimeIntervals.block_sound PrimeIntervals.checked hn' (by omega))
