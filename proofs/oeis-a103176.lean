import OMAStatements.S_oeis_a103176
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Tactic

-- Shortened from the proof by usjpin, previously on main; the idea of the argument is theirs.

-- If n is composite then σ(n) - φ(n) ≥ 4, and five steps between consecutive primes add at least 9.

open scoped ArithmeticFunction.sigma in
theorem OMA.solution : type_of% @OMA.S_oeis_a103176.main := by
  intro n hn hd
  have I := Nat.infinite_setOfPred_prime
  have M : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono I
  have O (k) : Nat.nth Nat.Prime (k + 1) % 2 = 1 :=
    Nat.odd_iff.1 <| (Nat.nth_mem_of_infinite I _).odd_of_ne_two
      (Nat.nth_prime_zero_eq_two.symm.trans_lt (M k.succ_pos)).ne'
  have G (k) : Nat.nth Nat.Prime k + 9 ≤ Nat.nth Nat.Prime (k + 5) := by
    have h (j) : Nat.nth Nat.Prime (k + j + 1) + 2 ≤ Nat.nth Nat.Prime (k + j + 2) := by
      have : Nat.nth Nat.Prime (k + j + 1) < Nat.nth Nat.Prime (k + j + 2) := M (Nat.lt_add_one _)
      have := O (k + j)
      have : Nat.nth Nat.Prime (k + j + 2) % 2 = 1 := O (k + j + 1)
      omega
    have := M (Nat.lt_add_one k)
    have := h 0
    have := h 1
    have := h 2
    have := h 3
    simp only [add_assoc, Nat.reduceAdd, add_zero] at *
    omega
  by_cases hp : n.Prime
  · refine ⟨?_, hp⟩
    rw [ArithmeticFunction.sigma_one_apply, hp.sum_divisors, Nat.totient_prime hp]
    have := hp.two_le
    omega
  obtain rfl | h2 : n = 1 ∨ 1 < n := by omega
  · simp at hd
  obtain ⟨m, hm, hm2, hmn⟩ := Nat.exists_dvd_of_not_prime2 h2 hp
  have hs : ∑ x ∈ ({1, m} : Finset ℕ), x ≤ ∑ x ∈ n.properDivisors, x :=
    Finset.sum_le_sum_of_subset (by simp [Finset.insert_subset_iff, hm, h2, hmn])
  rw [Finset.sum_pair (by omega)] at hs
  have : σ 1 n = ∑ x ∈ n.properDivisors, x + n := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have := Nat.totient_lt n h2
  have := (Nat.totient_eq_iff_prime (by omega)).not.mpr hp
  have := Nat.totient_pos.2 (show 0 < n by omega)
  have := M.monotone (show n.totient - 1 + 5 ≤ σ 1 n - 1 by omega)
  have := G (n.totient - 1)
  omega
