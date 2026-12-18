import OMAStatements.S_oeis_a171870
import Mathlib

namespace OMA.S_oeis_a171870

open Polynomial

def oddPart (m : ℕ) : ℕ := m / 2 ^ m.factorization 2

lemma shift (n j : ℕ) : oddTerm n (j + 1) = oddTerm (oddTerm n 1) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [oddTerm] at ih ⊢; rw [ih]

lemma oddPart_odd {m : ℕ} (h : ¬ 2 ∣ m) : oddPart m = m := by
  simp [oddPart, Nat.factorization_eq_zero_of_not_dvd h]

lemma oddPart_half {m : ℕ} (hm : 0 < m) (h : 2 ∣ m) : oddPart (m / 2) = oddPart m := by
  obtain ⟨k, rfl⟩ := h
  have hk : k ≠ 0 := by omega
  simp only [oddPart, Nat.mul_div_cancel_left k two_pos]
  rw [Nat.factorization_mul two_ne_zero hk, Finsupp.add_apply,
    Nat.Prime.factorization_self Nat.prime_two, pow_add, pow_one,
    Nat.mul_div_mul_left _ _ two_pos]

lemma reach (t : ℕ) : ∀ m, 0 < m → (collatzStep^[t]) m = 1 → ∃ j, oddTerm (oddPart m) j = 1 := by
  induction t with
  | zero => intro m _ h; subst h; exact ⟨0, by simp [oddPart, oddTerm]⟩
  | succ t ih =>
    intro m hm h
    rw [Function.iterate_succ_apply] at h
    by_cases h2 : 2 ∣ m
    · have hs : collatzStep m = m / 2 := if_pos h2
      rw [hs] at h
      obtain ⟨j, hj⟩ := ih (m / 2) (by omega) h
      exact ⟨j, by rwa [oddPart_half hm h2] at hj⟩
    · have hs : collatzStep m = 3 * m + 1 := if_neg h2
      rw [hs] at h
      obtain ⟨j, hj⟩ := ih _ (by omega) h
      refine ⟨j + 1, ?_⟩
      rw [oddPart_odd h2, shift]
      exact hj

lemma evalNum (n j : ℕ) :
    (numerator n j).eval 3 = 2 ^ totalHalvings n j * (oddTerm n j : ℤ) := by
  induction j with
  | zero => simp [numerator, totalHalvings, oddTerm]
  | succ j ih =>
    simp only [numerator, eval_add, eval_mul, eval_X, eval_C, ih, totalHalvings,
      Finset.sum_range_succ, pow_add, oddTerm]
    have hd : 2 ^ halvings (oddTerm n j) ∣ 3 * oddTerm n j + 1 :=
      Nat.ordProj_dvd _ _
    have := Nat.div_mul_cancel hd
    simp only [totalHalvings] at *
    have h2 : ((3 * oddTerm n j + 1) / 2 ^ halvings (oddTerm n j) : ℕ) * (2 : ℤ) ^ halvings (oddTerm n j)
        = 3 * oddTerm n j + 1 := by exact_mod_cast this
    linear_combination -(2 : ℤ) ^ (∑ i ∈ Finset.range j, halvings (oddTerm n i)) * h2

lemma numForm (n p : ℕ) : numerator n p = C (n : ℤ) * X ^ p +
    ∑ j ∈ Finset.range p, C (2 ^ totalHalvings n j) * X ^ (p - 1 - j) := by
  induction p with
  | zero => simp [numerator]
  | succ p ih =>
    rw [numerator, ih, Finset.sum_range_succ, mul_add, Finset.mul_sum]
    have : ∀ j ∈ Finset.range p, X * (C ((2 : ℤ) ^ totalHalvings n j) * X ^ (p - 1 - j)) =
        C (2 ^ totalHalvings n j) * X ^ (p + 1 - 1 - j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have : p + 1 - 1 - j = (p - 1 - j) + 1 := by omega
      rw [this, pow_succ]; ring
    rw [Finset.sum_congr rfl this]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, pow_succ]
    ring

end OMA.S_oeis_a171870

open Polynomial OMA.S_oeis_a171870 in
theorem OMA.solution : type_of% @OMA.S_oeis_a171870.main := by
  intro hc n hn
  have hn2 : ¬ 2 ∣ n := by rintro ⟨k, rfl⟩; obtain ⟨r, hr⟩ := hn; omega
  obtain ⟨t, ht⟩ := hc n hn.pos
  obtain ⟨j, hj⟩ := reach t n hn.pos ht
  rw [oddPart_odd hn2] at hj
  have h4 : Nat.factorization 4 2 = 2 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two]; simp
  have hex : ∃ p, 0 < p ∧ oddTerm n p = 1 := ⟨j + 1, by omega, by simp [oddTerm, hj, halvings, h4]⟩
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2,
    fun k hk hkp h => Nat.find_min hex hkp ⟨hk, h⟩, ?_, ?_⟩
  · rw [trajectoryPolynomial, numForm]
  · rw [dvd_iff_isRoot, IsRoot, trajectoryPolynomial, eval_sub, evalNum, eval_C,
      (Nat.find_spec hex).2]
    simp
