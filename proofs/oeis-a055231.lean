import OMAStatements.S_oeis_a055231
import Mathlib

-- A shorter proof, written independently of the proof that was merged first.

namespace A055231
open OMA.S_oeis_a055231

lemma mem_iff (n p : ℕ) :
    p ∈ n.primeFactors.filter (fun p => n.factorization p = 1) ↔ n.factorization p = 1 := by
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega

lemma fa (n p : ℕ) : (a n).factorization p = if n.factorization p = 1 then 1 else 0 := by
  unfold a
  have hne : ∀ x ∈ n.primeFactors.filter (fun p => n.factorization p = 1), x ≠ 0 := by
    intro x hx
    exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hx).1).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hterm : ∀ x ∈ n.primeFactors.filter (fun p => n.factorization p = 1),
      x.factorization p = if x = p then 1 else 0 := by
    intro x hx
    have hxp : x.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hx).1
    rw [hxp.factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases h : n.factorization p = 1
  · rw [if_pos ((mem_iff n p).2 h), if_pos h]
  · rw [if_neg (fun hm => h ((mem_iff n p).1 hm)), if_neg h]

lemma a_ne_zero (n : ℕ) : a n ≠ 0 := by
  unfold a
  rw [Finset.prod_ne_zero_iff]
  intro x hx
  exact (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hx).1).ne_zero

lemma key (n m : ℕ) (hn : n ≠ 0) (hm : m ≠ 0) :
    a (n * m) * (Nat.gcd n (a m) * Nat.gcd m (a n)) = a n * a m := by
  have h1 : Nat.gcd n (a m) ≠ 0 := Nat.gcd_ne_zero_left hn
  have h2 : Nat.gcd m (a n) ≠ 0 := Nat.gcd_ne_zero_left hm
  have h3 := a_ne_zero n
  have h4 := a_ne_zero m
  have h5 := a_ne_zero (n * m)
  apply Nat.eq_of_factorization_eq (mul_ne_zero h5 (mul_ne_zero h1 h2)) (mul_ne_zero h3 h4)
  intro p
  rw [Nat.factorization_mul h5 (mul_ne_zero h1 h2), Nat.factorization_mul h1 h2,
    Nat.factorization_mul h3 h4, Nat.factorization_gcd hn h4, Nat.factorization_gcd hm h3]
  simp only [Finsupp.add_apply, Finsupp.inf_apply, fa]
  rw [Nat.factorization_mul hn hm, Finsupp.add_apply]
  generalize n.factorization p = x
  generalize m.factorization p = y
  split_ifs <;> omega

end A055231

theorem OMA.solution : type_of% @OMA.S_oeis_a055231.main := by
  intro n m hn hm
  have h := A055231.key n m (by omega) (by omega)
  have hpos : 0 < Nat.gcd n (OMA.S_oeis_a055231.a m) * Nat.gcd m (OMA.S_oeis_a055231.a n) :=
    Nat.mul_pos (Nat.gcd_pos_of_pos_left _ hn) (Nat.gcd_pos_of_pos_left _ hm)
  exact (Nat.div_eq_of_eq_mul_left hpos h.symm).symm
