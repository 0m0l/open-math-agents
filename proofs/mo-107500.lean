import OMAStatements.S_mo_107500
import Mathlib

namespace OMA_H_S

lemma sq (S : Finset ℕ) (h : ∀ p ∈ S, p.Prime) (k : ℕ) :
    ((∏ p ∈ S, p) ^ k).divisors.card = (k+1) ^ S.card := by
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_pow, Nat.Coprime.card_divisors_mul, ih (fun p hp => h p (Finset.mem_insert_of_mem hp)),
      Nat.divisors_prime_pow (h a (Finset.mem_insert_self _ _)), Finset.card_insert_of_notMem ha]
    · simp [pow_succ, mul_comm]
    · apply Nat.Coprime.pow
      apply Nat.Coprime.prod_right
      intro i hi
      exact (Nat.coprime_primes (h a (Finset.mem_insert_self _ _)) (h i (Finset.mem_insert_of_mem hi))).2 (fun e => ha (e ▸ hi))

end OMA_H_S

theorem OMA.solution : type_of% @OMA.S_mo_107500.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S E hS N hN hq hv
    have hN0 : N ≠ 0 := by omega
    have hP : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun p hp => (hS p hp).ne_zero)
    rw [← Nat.factorization_le_iff_dvd hN0 (pow_ne_zero _ hP)]
    intro q
    by_cases h : q.Prime ∧ q ∣ N
    · have hqS := hq q h.1 h.2
      have h1 : N.factorization q ≤ E := by
        rw [Nat.factorization_def N h.1]; exact hv q hqS
      have h2 : 1 ≤ (∏ p ∈ S, p).factorization q :=
        h.1.factorization_pos_of_dvd hP (Finset.dvd_prod_of_mem _ hqS)
      rw [Nat.factorization_pow]
      simp only [Finsupp.smul_apply, smul_eq_mul]
      exact h1.trans (Nat.le_mul_of_pos_right E h2)
    · have : N.factorization q = 0 := by
        rcases not_and_or.1 h with h | h
        · exact Nat.factorization_eq_zero_of_not_prime _ h
        · exact Nat.factorization_eq_zero_of_not_dvd h
      omega
  · intro S hS
    simpa using OMA_H_S.sq S hS 1
  · intro S hS
    have c : ∀ p ∈ S, Nat.Coprime 6 p := by
      intro p hp
      have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two (hS p hp).1).2 (by have := (hS p hp).2; omega)
      have h3 : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three (hS p hp).1).2 (by have := (hS p hp).2; omega)
      exact Nat.Coprime.mul h2 h3
    have c6 : Nat.Coprime 6 (∏ p ∈ S, p) := Nat.Coprime.prod_right c
    have c2 : Nat.Coprime 2 (∏ p ∈ S, p) := Nat.Coprime.coprime_dvd_left (by norm_num) c6
    have c3 : Nat.Coprime 3 (∏ p ∈ S, p) := Nat.Coprime.coprime_dvd_left (by norm_num) c6
    rw [Nat.Coprime.card_divisors_mul, Nat.Coprime.card_divisors_mul, OMA_H_S.sq S (fun p hp => (hS p hp).1) 2,
      Nat.divisors_prime_pow Nat.prime_two, Nat.divisors_prime_pow Nat.prime_three]
    · simp
    · exact Nat.Coprime.pow _ _ (by norm_num)
    · exact Nat.Coprime.mul (Nat.Coprime.pow _ _ c2) (Nat.Coprime.pow _ _ c3)
  · intro α C F h
    exact Set.Finite.biUnion C.finite_toSet h
