import OMAStatements.S_oeis_a298206
import Mathlib
namespace OMA.A298206H
open Polynomial

theorem cyc18 : cyclotomic 18 ℤ = X ^ 6 - X ^ 3 + 1 := by
  have h9 : cyclotomic 9 ℤ = 1 + X ^ 3 + X ^ 6 := by
    have := cyclotomic_prime_pow_eq_geom_sum (R := ℤ) (p := 3) (n := 1) Nat.prime_three
    norm_num at this
    rw [this]
    simp [Finset.sum_range_succ]
    ring
  have he := cyclotomic_expand_eq_cyclotomic_mul (p := 2) (n := 9) Nat.prime_two (by norm_num) ℤ
  rw [h9] at he
  simp only [map_add, map_one, map_pow, expand_X] at he
  have hne : (1 + X ^ 3 + X ^ 6 : ℤ[X]) ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simp at this
  apply mul_right_cancel₀ hne
  have h18 : (9 * 2 : ℕ) = 18 := by norm_num
  rw [h18] at he
  rw [← he]
  ring

theorem cycN (n : ℕ) : cyclotomic (18 * 2 ^ n) ℤ = X ^ (6 * 2 ^ n) - X ^ (3 * 2 ^ n) + 1 := by
  induction n with
  | zero => simpa using cyc18
  | succ n ih =>
    have := cyclotomic_expand_eq_cyclotomic (p := 2) (n := 18 * 2 ^ n) Nat.prime_two
      (dvd_mul_of_dvd_left (by norm_num) _) ℤ
    rw [ih] at this
    rw [show 18 * 2 ^ (n + 1) = 18 * 2 ^ n * 2 by ring, ← this]
    simp only [map_add, map_sub, map_one, map_pow, expand_X]
    rw [← pow_mul, ← pow_mul]
    ring_nf

theorem z2 : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
theorem z3 : ∀ y : ZMod 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
theorem t4 : (2 : ZMod 3) ^ 2 = 1 := by decide

end OMA.A298206H

open Polynomial OMA.S_oeis_a298206 in
theorem OMA.solution : type_of% @OMA.S_oeis_a298206.main := by
  refine ⟨OMA.A298206H.cycN, ?_, ?_⟩
  · intro n b q hn hb hq hdvd
    haveI := Fact.mk hq
    have hcast : ((value n b : ℕ) : ZMod q) =
        (b : ZMod q) ^ (6 * 2 ^ n) - (b : ZMod q) ^ (3 * 2 ^ n) + 1 := by
      unfold value
      rw [Nat.cast_add, Nat.cast_sub (Nat.pow_le_pow_right (by omega) (by omega)),
        Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
    have h0 : ((value n b : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    rw [hcast] at h0
    have hp6 : 0 < 6 * 2 ^ n := by positivity
    have hp3 : 0 < 3 * 2 ^ n := by positivity
    have hq2 : q ≠ 2 := by
      rintro rfl
      generalize (b : ZMod 2) = x at h0
      rcases OMA.A298206H.z2 x with rfl | rfl
      · rw [zero_pow hp6.ne', zero_pow hp3.ne'] at h0
        simp at h0
      · simp at h0
    have hq3 : q ≠ 3 := by
      rintro rfl
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      generalize (b : ZMod 3) = x at h0
      rcases OMA.A298206H.z3 x with rfl | rfl | rfl
      · rw [zero_pow hp6.ne', zero_pow hp3.ne'] at h0
        simp at h0
      · simp at h0
      · have e6 : 6 * 2 ^ (m + 1) = 2 * (6 * 2 ^ m) := by ring
        have e3 : 3 * 2 ^ (m + 1) = 2 * (3 * 2 ^ m) := by ring
        rw [e6, e3, pow_mul (2 : ZMod 3) 2 (6 * 2 ^ m), pow_mul (2 : ZMod 3) 2 (3 * 2 ^ m), OMA.A298206H.t4, one_pow, one_pow] at h0
        rw [sub_self, zero_add] at h0; exact one_ne_zero h0
    have hne : NeZero (((18 * 2 ^ n : ℕ)) : ZMod q) := by
      constructor
      intro h
      have hd := (ZMod.natCast_eq_zero_iff _ _).mp h
      have e : 18 * 2 ^ n = 2 ^ (n + 1) * 3 ^ 2 := by ring
      rw [e] at hd
      rcases (Nat.Prime.dvd_mul hq).mp hd with h1 | h1
      · exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h1))
      · exact hq3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h1))
    have hroot : IsRoot (cyclotomic (18 * 2 ^ n) (ZMod q)) (b : ZMod q) := by
      rw [← map_cyclotomic_int, OMA.A298206H.cycN]
      simp only [IsRoot, eval_map, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
        Polynomial.map_X, Polynomial.map_one, eval_add, eval_sub, eval_pow, eval_X, eval_one]
      exact h0
    have hprim := (isRoot_cyclotomic_iff).mp hroot
    have hb0 : (b : ZMod q) ≠ 0 := hprim.ne_zero (by positivity)
    refine ⟨hprim.eq_orderOf.symm, ?_⟩
    rw [hprim.eq_orderOf]
    exact ZMod.orderOf_dvd_card_sub_one hb0
  · refine ⟨by norm_num, by norm_num [value], fun c hc hp => ?_⟩
    by_contra h
    have : c = 2 := by omega
    subst this
    norm_num [value] at hp
