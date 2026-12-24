import OMAStatements.S_oeis_a387201
import Mathlib
-- Credit: @pankajarm

open OMA.S_oeis_a387201 in
theorem OMA.a387201_23 (n : ℕ) (h0 : n ≠ 0) (h : n.primeFactors ⊆ ({2, 3} : Finset ℕ)) :
    n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self h0]
  rw [Finsupp.prod_of_support_subset _ (by simpa [Nat.support_factorization] using h)]
  · simp
  · simp

theorem OMA.a387201_pf (a b : ℕ) : (2 ^ a * 3 ^ b).primeFactors ⊆ ({2, 3} : Finset ℕ) := by
  intro p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨pp, hd, -⟩ := hp
  rcases (Nat.Prime.dvd_mul pp).1 hd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 (pp.dvd_of_dvd_pow h)
    simp [this]
  · have := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).1 (pp.dvd_of_dvd_pow h)
    simp [this]

open OMA.S_oeis_a387201 in
theorem OMA.a387201_mem (n : ℕ) : n ∈ ({n ∈ Finset.range 2592 | dan n} : Finset ℕ) ↔
    n ∈ ({4, 6, 12, 18, 72, 108, 192, 432, 1152} : Finset ℕ) := by
  rw [Finset.mem_filter, Finset.mem_range]
  unfold dan
  constructor
  · rintro ⟨hlt, h0, hs, hp1, hp2⟩
    have e := OMA.a387201_23 n h0 hs
    generalize n.factorization 2 = a at e
    generalize n.factorization 3 = b at e
    subst e
    have ha : a < 12 := by
      by_contra hc
      have : 2 ^ 12 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ 3 ^ b := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    have hb : b < 8 := by
      by_contra hc
      have : 3 ^ 8 ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    clear hs h0
    interval_cases a <;> interval_cases b <;> revert hlt hp1 hp2 <;> norm_num
  · intro hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩ <;>
      first
        | exact OMA.a387201_pf 2 0 | exact OMA.a387201_pf 1 1 | exact OMA.a387201_pf 2 1
        | exact OMA.a387201_pf 1 2 | exact OMA.a387201_pf 3 2 | exact OMA.a387201_pf 2 3
        | exact OMA.a387201_pf 6 1 | exact OMA.a387201_pf 4 3 | exact OMA.a387201_pf 7 2

open Finset OMA.S_oeis_a387201 in
theorem OMA.solution : type_of% @OMA.S_oeis_a387201.main := by
  refine ⟨by norm_num [center], by norm_num [center], by norm_num [center], ?_⟩
  rw [Finset.ext OMA.a387201_mem]
  rfl
