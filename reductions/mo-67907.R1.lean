import OMAStatements.S_mo_67907
import Mathlib

/-!
Reduction of MathOverflow 67907.

The equality jlin(P_n) = 4 * jlin(P_n / 2) is the claim that an optimal dual
sieve for the primorial is antisymmetric in the prime 2. It fails for a general
odd squarefree modulus (for example 77), so the proof has to use the primorial.

H1 is the upper bound, true for every odd positive m: the odd-divisor layer of a
feasible point at I, halved, is feasible at I / 4.

H2 is the matching lower bound, under the threshold that every prime factor of m
is at most 2 * jlin(m). That threshold is forced: a row tight from below at a
divisor larger than 2 * jlin(m) makes the even layer negative.

H3 is the primorial case of the threshold. The product of the first n primes is
2 times the product of the later ones, which is odd and squarefree, and H3 bounds
its largest prime factor.
-/

namespace OMA.R_mo_67907_R1

open OMA.S_mo_67907

/-- Halving the odd layer gives the factor-four upper bound for every odd modulus. -/
def H1 : Prop :=
  ∀ m : ℕ, 0 < m → Odd m → jlin (2 * m) ≤ 4 * jlin m

/-- The reverse inequality when every prime factor of m is at most twice jlin(m). -/
def H2 : Prop :=
  ∀ m : ℕ, Odd m → Squarefree m →
    (∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) ≤ 2 * jlin m) →
      4 * jlin m ≤ jlin (2 * m)

/-- For the product of the first n - 1 odd primes, the largest prime is at most twice jlin. -/
def H3 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    (Nat.nth Nat.Prime (n - 1) : ℝ) ≤
      2 * jlin (∏ i ∈ Finset.range (n - 1), Nat.nth Nat.Prime (i + 1))

lemma tail_pos (k : ℕ) : 0 < ∏ i ∈ Finset.range k, Nat.nth Nat.Prime (i + 1) :=
  Finset.prod_pos fun i _ => (Nat.prime_nth_prime (i + 1)).pos

lemma odd_tail (k : ℕ) : Odd (∏ i ∈ Finset.range k, Nat.nth Nat.Prime (i + 1)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    refine Odd.mul ih ?_
    refine Nat.Prime.odd_of_ne_two (Nat.prime_nth_prime (k + 1)) ?_
    intro h
    have heq : Nat.nth Nat.Prime (k + 1) = Nat.nth Nat.Prime 0 := by
      rw [h, Nat.nth_prime_zero_eq_two]
    have : k + 1 = 0 := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective heq
    omega

lemma squarefree_tail (k : ℕ) :
    Squarefree (∏ i ∈ Finset.range k, Nat.nth Nat.Prime (i + 1)) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ ?_
  · intro a ha b hb hab
    simp only [Function.onFun]
    rw [← Nat.coprime_iff_isRelPrime]
    refine (Nat.coprime_primes (Nat.prime_nth_prime (a + 1)) (Nat.prime_nth_prime (b + 1))).2 ?_
    intro h
    exact hab (Nat.succ_injective ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h))
  · intro i hi
    exact (Nat.prime_nth_prime (i + 1)).squarefree

lemma exists_tail_factor {k p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ ∏ i ∈ Finset.range k, Nat.nth Nat.Prime (i + 1)) :
    ∃ i ∈ Finset.range k, p = Nat.nth Nat.Prime (i + 1) := by
  obtain ⟨i, hi, hdiv⟩ :=
    ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun j => Nat.nth Nat.Prime (j + 1))).1 hdvd
  exact ⟨i, hi, (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_nth_prime (i + 1))).1 hdiv⟩

lemma primorial_eq_two_mul (n : ℕ) (hn : 1 ≤ n) :
    primorial' n = 2 * ∏ i ∈ Finset.range (n - 1), Nat.nth Nat.Prime (i + 1) := by
  cases n with
  | zero => omega
  | succ k =>
    rw [Nat.succ_sub_one]
    simp only [primorial']
    rw [Finset.prod_range_succ', Nat.nth_prime_zero_eq_two, mul_comm]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_67907.main := by
  intro h1 h2 h3 n hn
  let m : ℕ := ∏ i ∈ Finset.range (n - 1), Nat.nth Nat.Prime (i + 1)
  have hsplit : primorial' n = 2 * m := by
    simpa [m] using primorial_eq_two_mul n hn
  have hdiv : primorial' n / 2 = m := by
    rw [hsplit]
    exact Nat.mul_div_cancel_left m (by decide : 0 < 2)
  have hm_pos : 0 < m := by simpa [m] using tail_pos (n - 1)
  have hm_odd : Odd m := by simpa [m] using odd_tail (n - 1)
  have hm_sq : Squarefree m := by simpa [m] using squarefree_tail (n - 1)
  have hupper : jlin (primorial' n) ≤ 4 * jlin m := by
    have h := h1 m hm_pos hm_odd
    simpa [hsplit] using h
  have hth : ∀ p : ℕ, p.Prime → p ∣ m → (p : ℝ) ≤ 2 * jlin m := by
    intro p hp hdvd
    by_cases hn1 : n = 1
    · have hdvd1 : p ∣ 1 := by simpa [m, hn1] using hdvd
      exact (hp.not_dvd_one hdvd1).elim
    · have hn2 : 2 ≤ n := by omega
      obtain ⟨i, hi, rfl⟩ := exists_tail_factor hp (by simpa [m] using hdvd)
      have hi' : i + 1 ≤ n - 1 := by
        rw [Finset.mem_range] at hi
        omega
      have hp_le : Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime (n - 1) :=
        (Nat.nth_le_nth Nat.infinite_setOfPred_prime).2 hi'
      have hbig : (Nat.nth Nat.Prime (n - 1) : ℝ) ≤ 2 * jlin m := by
        simpa [m] using h3 n hn2
      exact (Nat.cast_le.2 hp_le).trans hbig
  have hlower : 4 * jlin m ≤ jlin (primorial' n) := by
    have h := h2 m hm_odd hm_sq hth
    simpa [hsplit] using h
  rw [hdiv]
  exact le_antisymm hupper hlower

end OMA.R_mo_67907_R1
