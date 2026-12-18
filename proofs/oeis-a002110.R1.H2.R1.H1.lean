import OMAReductions.R_oeis_a002110_R1_H2_R1
import Mathlib

/-!
# First occurrences for up to three common prime divisors

Credit: @csjune, who proved this first. The argument is unchanged here: the
prime chain is stored as the gaps between its endpoints instead of as
absolute values.

The four explicit pairs are listed by Alon Kellner in OEIS A270592.
To certify minimality, cover the preceding primes by intervals with prime
right endpoints. Most intervals are shorter than the primorial. For each
remaining interval, check that its interior contains no prime and that its
endpoints have the wrong common-prime count. All checks use kernel reduction.
-/

open OMA.S_oeis_a002110

namespace PrimorialFirstPairs

private def primeFlag (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

private theorem primeFlag_iff (n : ℕ) : primeFlag n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [primeFlag, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨lower, checked⟩
    refine ⟨lower, fun d hd hs div => ?_⟩
    exact ((checked d (by omega)).resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd div)
  · rintro ⟨lower, noDiv⟩
    refine ⟨lower, fun d hd => ?_⟩
    by_cases small : d < 2
    · exact Or.inl small
    · exact Or.inr (fun h => noDiv d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h))

private theorem primeFlag_false (n : ℕ) : primeFlag n = false ↔ ¬n.Prime := by
  rw [← primeFlag_iff]
  cases primeFlag n <;> simp

private def stepOK (n bound a b : ℕ) : Bool :=
  primeFlag b && (decide (b-a < bound) ||
    (decide (∀ i : Fin (b-(a+1)), primeFlag (a+1+i.val) = false) &&
     decide (((a+1).gcd (b+1)).primeFactors.card ≠ n)))

private def chainOK (n bound finish a : ℕ) : List ℕ → Bool
  | [] => decide (a = finish)
  | b :: rest => stepOK n bound a b && chainOK n bound finish b rest

private theorem checked_chain {n bound a finish p q : ℕ} (width : bound = primorialFirst n)
    (xs : List ℕ) (checked : chainOK n bound finish a xs = true)
    (pair : GoodPair n p q) (start : a ≤ p) : finish ≤ p := by
  induction xs generalizing a with
  | nil =>
    have eq : a = finish := of_decide_eq_true checked
    exact eq ▸ start
  | cons b rest ih =>
    simp only [chainOK, Bool.and_eq_true] at checked
    obtain ⟨ok, tail⟩ := checked
    apply ih tail
    by_contra! hpb
    simp only [stepOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, primeFlag_iff, primeFlag_false] at ok
    obtain ⟨prime, cases⟩ := ok
    have hqb : q ≤ b := le_of_not_gt (fun gt => pair.2.2.2.1 b hpb gt prime)
    rcases cases with short | ⟨empty, wrong⟩
    · have lower := OMA.R_oeis_a002110_R1.primorial_le_gap pair
      omega
    · have noPrime (x : ℕ) (ax : a < x) (xb : x < b) : ¬ x.Prime := by
        let i : Fin (b-(a+1)) := ⟨x-(a+1), by omega⟩
        have eq : a+1+i.val=x := by dsimp [i]; omega
        exact eq ▸ empty i
      have ap : a = p := le_antisymm start (le_of_not_gt (fun h => noPrime p h hpb pair.1))
      have qb : q = b := le_antisymm hqb (le_of_not_gt (fun h => noPrime q (by have := pair.2.2.1; omega) h pair.2.1))
      apply wrong
      simpa [ap, ← qb, Nat.primeFactors_gcd (by omega : p+1 ≠ 0) (by omega : q+1 ≠ 0)] using pair.2.2.2.2

private theorem checked_pair {n p q : ℕ} (hp : primeFlag p = true) (hq : primeFlag q = true) (lt : p < q)
    (interior : ∀ i : Fin (q-(p+1)), primeFlag (p+1+i.val) = false)
    (count : ((p+1).gcd (q+1)).primeFactors.card = n) : GoodPair n p q := by
  refine ⟨(primeFlag_iff _).mp hp, (primeFlag_iff _).mp hq, lt, ?_, ?_⟩
  · intro r pr rq
    let i : Fin (q-(p+1)) := ⟨r-(p+1), by omega⟩
    have eq : p+1+i.val = r := by dsimp [i]; omega
    exact eq ▸ (primeFlag_false _).mp (interior i)
  · rwa [← Nat.primeFactors_gcd (by omega : p+1 ≠ 0) (by omega : q+1 ≠ 0)]

/-- A prime chain stored as the gaps between its endpoints -/
private def chain (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | d :: ds => (a + d) :: chain (a + d) ds

private theorem first_0 : GoodPair 0 2 3 ∧
    3 - 2 = primorialFirst 0 ∧ ∀ p q : ℕ, GoodPair 0 p q → 2 ≤ p := by
  have width : 1 = primorialFirst 0 := by
    norm_num [primorialFirst, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  refine ⟨checked_pair (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), width, ?_⟩
  intro p q pair
  have start : 2 ≤ p := pair.1.two_le
  exact start

private theorem first_1 : GoodPair 1 3 5 ∧
    5 - 3 = primorialFirst 1 ∧ ∀ p q : ℕ, GoodPair 1 p q → 3 ≤ p := by
  have width : 2 = primorialFirst 1 := by
    norm_num [primorialFirst, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  refine ⟨checked_pair (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), width, ?_⟩
  intro p q pair
  have start : 2 ≤ p := pair.1.two_le
  exact checked_chain (a := 2) (finish := 3) width
    (chain 2 [1]) (by decide +kernel) pair start

private theorem first_2 : GoodPair 2 23 29 ∧
    29 - 23 = primorialFirst 2 ∧ ∀ p q : ℕ, GoodPair 2 p q → 23 ≤ p := by
  have width : 6 = primorialFirst 2 := by
    norm_num [primorialFirst, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  refine ⟨checked_pair (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), width, ?_⟩
  intro p q pair
  have start : 2 ≤ p := pair.1.two_le
  exact checked_chain (a := 2) (finish := 23) width
    (chain 2 [5, 4, 2, 4, 2, 4]) (by decide +kernel) pair start

private theorem first_3 : GoodPair 3 18869 18899 ∧
    18899 - 18869 = primorialFirst 3 ∧ ∀ p q : ℕ, GoodPair 3 p q → 18869 ≤ p := by
  have width : 30 = primorialFirst 3 := by
    norm_num [primorialFirst, Finset.prod_range_succ, Nat.nth_prime_zero_eq_two,
      Nat.nth_prime_one_eq_three, Nat.nth_prime_two_eq_five]
  refine ⟨checked_pair (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel), width, ?_⟩
  intro p q pair
  have start : 2 ≤ p := pair.1.two_le
  exact checked_chain (a := 2) (finish := 18869) width
    (chain 2 [
      29, 28, 24, 26, 28, 26, 28, 20, 28, 24, 20, 28, 26, 22, 24, 26,
      24, 28, 26, 22, 14, 24, 24, 28, 20, 28, 26, 28, 26, 24, 22, 24,
      26, 16, 24, 24, 24, 26, 16, 24, 20, 24, 28, 20, 28, 26, 28, 20,
      22, 24, 20, 22, 24, 24, 20, 34, 20, 28, 24, 26, 28, 24, 20, 28,
      24, 26, 28, 26, 6, 28, 26, 24, 12, 28, 24, 20, 16, 26, 28, 12,
      20, 18, 28, 24, 26, 24, 28, 18, 14, 28, 20, 18, 28, 14, 22, 26,
      28, 14, 28, 18, 26, 28, 26, 22, 18, 26, 28, 26, 22, 14, 28, 26,
      24, 28, 20, 22, 26, 24, 28, 24, 18, 26, 22, 18, 26, 18, 28, 24,
      26, 18, 22, 20, 28, 26, 28, 26, 12, 28, 14, 28, 24, 24, 26, 18,
      22, 20, 28, 8, 22, 26, 24, 18, 24, 24, 24, 28, 18, 24, 26, 12,
      28, 26, 28, 26, 16, 26, 28, 26, 24, 22, 24, 14, 24, 28, 20, 28,
      26, 24, 24, 28, 24, 20, 24, 30, 22, 24, 24, 26, 28, 12, 20, 24,
      16, 26, 18, 24, 12, 18, 28, 24, 18, 12, 26, 22, 8, 28, 26, 18,
      30, 28, 20, 28, 20, 16, 26, 24, 28, 26, 24, 18, 28, 24, 26, 12,
      28, 24, 20, 28, 24, 18, 30, 26, 24, 18, 28, 26, 28, 26, 24, 10,
      32, 28, 18, 24, 24, 26, 6, 30, 28, 20, 24, 28, 24, 24, 26, 28,
      26, 22, 24, 26, 22, 20, 22, 20, 10, 26, 22, 26, 24, 28, 24, 20,
      24, 22, 8, 24, 28, 24, 18, 30, 26, 24, 28, 20, 18, 24, 28, 20,
      28, 26, 28, 12, 26, 28, 26, 28, 6, 30, 24, 26, 22, 24, 26, 10,
      24, 26, 22, 26, 16, 26, 28, 6, 30, 26, 24, 18, 18, 24, 24, 16,
      26, 28, 20, 22, 20, 28, 26, 18, 28, 24, 26, 28, 26, 6, 30, 28,
      24, 26, 16, 24, 26, 18, 12, 30, 24, 22, 20, 28, 24, 12, 24, 24,
      20, 28, 24, 26, 28, 20, 12, 24, 24, 12, 30, 28, 20, 34, 26, 16,
      20, 18, 28, 20, 18, 22, 24, 26, 28, 14, 22, 24, 24, 18, 18, 26,
      30, 28, 20, 28, 14, 28, 26, 24, 18, 28, 24, 26, 22, 18, 14, 16,
      26, 28, 26, 12, 28, 26, 28, 8, 28, 24, 20, 28, 12, 36, 26, 18,
      18, 28, 20, 24, 28, 20, 22, 26, 22, 20, 28, 20, 24, 18, 24, 34,
      2, 28, 24, 18, 24, 8, 28, 24, 18, 12, 18, 12, 24, 26, 28, 20,
      22, 26, 22, 8, 28, 26, 24, 24, 28, 2, 28, 8, 22, 24, 26, 28,
      24, 20, 28, 14, 28, 18, 32, 28, 24, 26, 28, 20, 22, 24, 24, 20,
      24, 22, 26, 12, 28, 18, 20, 16, 26, 22, 26, 24, 18, 24, 16, 24,
      18, 26, 10, 24, 26, 22, 8, 24, 28, 18, 24, 12, 24, 24, 20, 18,
      24, 34, 24, 26, 12, 28, 20, 22, 24, 26, 28, 24, 26, 12, 24, 28,
      18, 24, 20, 34, 14, 28, 24, 26, 12, 28, 18, 26, 28, 20, 16, 20,
      22, 24, 24, 26, 24, 24, 18, 28, 24, 26, 24, 22, 20, 28, 18, 20,
      24, 36, 28, 24, 26, 16, 26, 28, 26, 30, 28, 26, 24, 16, 30, 24,
      26, 24, 22, 26, 28, 14, 18, 22, 20, 28, 18, 26, 24, 16, 24, 20,
      22, 14, 16, 20, 28, 26, 28, 12, 26, 18, 24, 28, 24, 24, 26, 30,
      4, 30, 14, 22, 24, 26, 24, 36, 16, 18, 20, 24, 28, 2, 30, 22,
      24, 20, 22, 20, 22, 26, 24, 28, 14, 16, 24, 20, 28, 2, 28, 18,
      18, 26, 16, 24, 24, 24, 26, 24, 22, 26, 28, 26, 28, 18, 14, 30,
      18, 22, 24, 24, 20, 28, 24, 26, 28, 14, 28, 20, 24, 18, 28, 24,
      18, 26, 24, 22, 24, 14, 16, 24, 18, 14, 24, 22, 20, 22, 12, 44,
      22, 24, 24, 26, 36, 28, 26, 24, 22, 14, 28, 6, 26, 28, 26, 24,
      28, 2, 42, 10, 24, 14, 22, 20, 28, 18, 20, 24, 18, 30, 22, 20,
      28, 12, 26, 28, 26, 30, 28, 26, 16, 26, 4, 26, 18, 16, 24, 24,
      20, 12, 28, 18, 14, 28, 12, 20, 24, 24, 22, 20, 24, 22, 24, 14,
      22, 24, 26, 22, 26, 34, 26, 24, 18, 28, 14, 18, 24, 28, 26, 22,
      20, 12, 28, 20, 28, 30, 26, 24, 22, 20, 12, 28, 18, 20, 24, 12,
      28, 20, 28, 20, 28, 26, 28, 20, 28, 8, 24, 28, 20, 22, 26, 16,
      24, 12, 20, 24, 28, 26, 12, 22, 26, 24, 10, 20, 22, 20, 18, 12,
      30, 10, 24, 20, 24, 18, 22, 18, 24, 14, 16, 24, 6, 36, 20, 10
      ]) (by decide +kernel) pair start

end PrimorialFirstPairs

theorem OMA.solution : OMA.R_oeis_a002110_R1_H2_R1.H1 := by
  intro n hn
  interval_cases n
  · exact ⟨_, _, PrimorialFirstPairs.first_0⟩
  · exact ⟨_, _, PrimorialFirstPairs.first_1⟩
  · exact ⟨_, _, PrimorialFirstPairs.first_2⟩
  · exact ⟨_, _, PrimorialFirstPairs.first_3⟩
