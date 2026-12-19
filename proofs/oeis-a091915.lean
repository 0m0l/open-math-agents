import OMAStatements.S_oeis_a091915
import Mathlib

-- A091915. First solve: @canneyi. Generalization: @green87945.
-- Previous shorter proofs: @coleman415 and @Pascallisch.
-- Reserve the prime factors (with multiplicity) of an arbitrary required divisor.
namespace PartitionProduct
open Nat Finset

def cost (k : ℕ) := k.primeFactorsList.sum

lemma add_cost {u v : ℕ} (hu : u ≠ 0) (hv : v ≠ 0) :
    cost (u*v) = cost u + cost v := by
  simpa [cost] using (perm_primeFactorsList_mul hu hv).sum_eq

lemma cheap (k : ℕ) : cost k ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : 2 ≤ k
    · by_cases hp : k.Prime
      · simp [cost, primeFactorsList_prime hp]
      · obtain ⟨u, v, hu, hv, rfl⟩ := (not_prime_iff_exists_mul_eq h).mp hp
        have a : 2 ≤ u := by nlinarith
        have b : 2 ≤ v := by nlinarith
        rw [add_cost (by omega) (by omega)]
        nlinarith [ih u hu, ih v hv]
    · interval_cases k <;> simp [cost]

lemma lower_cost (s : Multiset ℕ) (h : s.prod ≠ 0) : cost s.prod ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp [cost]
  | @cons k s ih =>
    rw [Multiset.prod_cons, mul_ne_zero_iff] at h
    rw [Multiset.prod_cons, Multiset.sum_cons, add_cost h.1 h.2]
    exact Nat.add_le_add (cheap k) (ih h.2)

-- Conversely, pad the prime factorization with ones.
lemma realize {k n : ℕ} (hk : k ≠ 0) (h : cost k ≤ n) :
    ∃ p : Partition n, p.parts.prod = k := by
  let s : Multiset ℕ := (k.primeFactorsList : Multiset ℕ) + Multiset.replicate (n-cost k) 1
  have hs : s.sum = n := by simp [s, cost] at *; omega
  have hp : s.prod = k := by simp [s, prod_primeFactorsList hk]
  refine ⟨⟨s, ?_, hs⟩, hp⟩
  intro x hx
  by_contra! hz
  have : x = 0 := by omega
  subst x
  exact hk (hp.symm.trans (Multiset.prod_eq_zero hx))

-- Optimal unrestricted product for budget n, including the empty product.
def F (n : ℕ) := if n < 2 then 1 else (2 + (n-2)%3) * 3^((n-2)/3)

lemma shift (n : ℕ) (h : 2 ≤ n) : F (n+3) = 3 * F n := by
  unfold F
  split_ifs <;> try omega
  rw [show (n+3-2)%3 = (n-2)%3 by omega,
    show (n+3-2)/3 = (n-2)/3 + 1 by omega, pow_succ]
  ring

lemma bounds (n : ℕ) : 0 < F n ∧ cost (F n) ≤ n ∧ F n ≤ F (n+1) ∧
    2 * F n ≤ F (n+2) ∧ 3 * F n ≤ F (n+3) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n < 5
    · interval_cases n <;> decide +kernel
    · obtain ⟨m, rfl⟩ : ∃ m, n = m+3 := ⟨n-3, by omega⟩
      obtain ⟨a, b, c, d, e⟩ := ih m (by omega)
      have step (i : ℕ) : F (m+3+i) = 3 * F (m+i) := by
        rw [Nat.add_right_comm, shift _ (by omega)]
      rw [step 1, step 2, step 3, shift m (by omega), add_cost (by decide) (by omega)]
      have := cheap 3
      omega

-- Any single part can be absorbed: if k ≥ 4 use 2(k-2) ≥ k.
lemma absorb (k n : ℕ) : k * F n ≤ F (n+k) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases h : k < 4
    · obtain ⟨_, _, h1, h2, h3⟩ := bounds n
      interval_cases k <;> omega
    · have h1 := ih (k-2) (by omega)
      have h2 := (bounds (n+(k-2))).2.2.2.1
      rw [show n+(k-2)+2 = n+k by omega] at h2
      have := Nat.mul_le_mul_right (F n) (show k ≤ 2*(k-2) by omega)
      rw [mul_assoc] at this
      omega

lemma upper (s : Multiset ℕ) : s.prod ≤ F s.sum := by
  induction s using Multiset.induction_on with
  | empty => decide
  | @cons k s ih =>
    rw [Multiset.prod_cons, Multiset.sum_cons, add_comm]
    exact (Nat.mul_le_mul_left k ih).trans (absorb k s.sum)

def best (d n : ℕ) :=
  ((univ : Finset (Partition n)).filter (fun p => d ∣ p.parts.prod)).sup
    (fun p => p.parts.prod)

-- Exact value for all n and all positive d. Zero denotes infeasibility.
lemma maximum (d n : ℕ) (hd : d ≠ 0) :
    best d n = if cost d ≤ n then d * F (n - cost d) else 0 := by
  unfold best
  apply le_antisymm
  · refine Finset.sup_le fun p hp => ?_
    obtain ⟨k, hk⟩ := (mem_filter.mp hp).2
    by_cases h : k = 0
    · simp [hk, h]
    have a := lower_cost p.parts (by simp [hk, hd, h])
    rw [p.parts_sum, hk, add_cost hd h] at a
    obtain ⟨q, hq⟩ := realize (n := n-cost d) h (by omega)
    have b := upper q.parts
    rw [hq, q.parts_sum] at b
    simp [hk, show cost d ≤ n by omega, Nat.mul_le_mul_left d b]
  · split_ifs with h
    · obtain ⟨u, v, _⟩ := bounds (n-cost d)
      have hc : cost (d * F (n-cost d)) ≤ n := by
        rw [add_cost hd (by omega)]
        omega
      obtain ⟨p, hp⟩ := realize (mul_ne_zero hd (by omega)) hc
      rw [← hp]
      exact Finset.le_sup (f := fun p : Partition n => p.parts.prod) (by simp [hp])
    · exact Nat.zero_le _

lemma recurrence (d n : ℕ) (hd : d ≠ 0) (hn : cost d + 2 ≤ n) :
    best d (n+3) = 3 * best d n := by
  simp only [maximum _ _ hd, show cost d ≤ n by omega, show cost d ≤ n+3 by omega,
    ↓reduceIte, show n+3-cost d = (n-cost d)+3 by omega, shift (n-cost d) (by omega)]
  ring

-- The uniform onset above cannot be lowered, even for a fixed d.
lemma sharp (d : ℕ) (hd : d ≠ 0) :
    best d (cost d+4) ≠ 3 * best d (cost d+1) := by
  simp [maximum _ _ hd, F]
  omega

end PartitionProduct

open PartitionProduct OMA.S_oeis_a091915

theorem OMA.solution : type_of% @OMA.S_oeis_a091915.main := by
  intro n hn
  have h : cost 2 = 2 := by simp [cost, Nat.primeFactorsList_two]
  simpa [best, a, even_iff_two_dvd] using recurrence 2 n (by decide) (by omega)
