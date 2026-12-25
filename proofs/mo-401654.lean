import OMAStatements.S_mo_401654
import Mathlib
namespace OMA_H_O
open Polynomial OMA.S_mo_401654

lemma comm3 (h : ℝ) (p : ℝ[X]) : virL1 h (virLm1 p) - virLm1 (virL1 h p) = (2 : ℝ) • virL0 h p := by
  simp only [virL1, virLm1, virL0, smul_eq_C_mul, derivative_mul, derivative_sub, derivative_neg, derivative_X_pow, derivative_X, derivative_C, map_mul, map_ofNat, derivative_ofNat]
  simp
  have c2 : (C (2:ℝ) : ℝ[X]) = 2 := map_ofNat C 2
  simp only [c2]
  ring

lemma cas (h : ℝ) (p : ℝ[X]) : virCas h p = (h^2-h) • p := by
  have e : virL1 h (virLm1 p) + virLm1 (virL1 h p) = (2:ℝ) • (virL1 h (virLm1 p) - virL0 h p) := by
    rw [smul_sub, ← comm3, two_smul]; ring
  rw [virCas, e, smul_smul]
  norm_num
  simp only [virL1, virLm1, virL0, smul_eq_C_mul, derivative_mul, derivative_sub, derivative_neg, derivative_X, derivative_C, map_mul, map_ofNat, map_sub, map_pow]
  ring

lemma l0 (h : ℝ) (p : ℝ[X]) (k : ℕ) : derivative^[k] (virL0 h p) = virL0 (h+k) (derivative^[k] p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    simp only [virL0, smul_eq_C_mul, derivative_mul, derivative_sub, derivative_neg, derivative_X, derivative_C, map_add, map_natCast, Nat.cast_add, Nat.cast_one, map_one, derivative_natCast]
    simp
    ring

lemma l1 (h : ℝ) (p : ℝ[X]) (k : ℕ) : derivative^[k+1] (virL1 h p) = virL1 (h+k+1) (derivative^[k+1] p) - C (((k:ℝ)+1)*(k+2*h)) * derivative^[k] p := by
  induction k with
  | zero =>
    simp [virL1, smul_eq_C_mul]
    have c2 : (C (2:ℝ) : ℝ[X]) = 2 := map_ofNat C 2
    simp only [c2]
    ring
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply' _ (k+1), Function.iterate_succ_apply' _ k]
    simp [virL1, smul_eq_C_mul]
    have c2 : (C (2:ℝ) : ℝ[X]) = 2 := map_ofNat C 2
    simp only [c2]
    ring

lemma lm (p : ℝ[X]) (k : ℕ) : derivative^[k] (virLm1 p) = virLm1 (derivative^[k] p) := by
  simp only [virLm1, iterate_derivative_neg]
  rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']

lemma ker (p : ℝ[X]) (n : ℕ) : derivative^[n] p = 0 ↔ p.degree < (n : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  constructor
  · intro H m hm
    have := congrArg (fun q => coeff q (m-n)) H
    simp only [coeff_iterate_derivative, coeff_zero, Nat.sub_add_cancel hm, nsmul_eq_mul, mul_eq_zero, Nat.cast_eq_zero, Nat.descFactorial_eq_zero_iff_lt] at this
    rcases this with h | h
    · omega
    · exact h
  · intro H
    ext m
    rw [coeff_iterate_derivative, H _ (by omega)]
    simp

lemma b0 (n : ℕ) (p : ℝ[X]) : derivative^[n] (virL0 (-(((n:ℝ)-1)/2)) p) = virL0 (((n:ℝ)+1)/2) (derivative^[n] p) := by
  rw [l0]; congr 1; ring

lemma b1 (n : ℕ) (hn : 1 ≤ n) (p : ℝ[X]) : derivative^[n] (virL1 (-(((n:ℝ)-1)/2)) p) = virL1 (((n:ℝ)+1)/2) (derivative^[n] p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [l1]
  have e : ((k:ℝ)+1)*(k+2*(-((((k+1:ℕ):ℝ)-1)/2))) = 0 := by push_cast; ring
  rw [e, C_0, zero_mul, sub_zero]
  congr 1; push_cast; ring

end OMA_H_O
open Polynomial OMA.S_mo_401654 OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_mo_401654.main := by
  refine ⟨fun h p => ⟨?_, ?_, comm3 h p⟩, ?_, ?_⟩
  · simp [virLm1, virL0, smul_eq_C_mul]
    ring
  · simp [virL1, virL0, smul_eq_C_mul]
    ring
  · intro n hn h
    refine ⟨fun p hp => ?_, ?_, fun p => ?_⟩
    · have hp' := (ker p n).2 hp
      refine ⟨(ker _ n).1 ?_, (ker _ n).1 ?_, (ker _ n).1 ?_⟩
      · rw [lm, hp']; simp [virLm1]
      · rw [b0, hp']; simp [virL0]
      · rw [b1 n hn, hp']; simp [virL1]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have e : 2 * h = -(k:ℝ) := by simp only [h]; push_cast; ring
      rw [virL1, e]
      rcases k with _ | k
      · simp
      · simp [smul_eq_C_mul]
        ring
    · rw [cas]; congr 1; simp only [h]; ring
  · intro n hn hm hp p
    exact ⟨lm p n, b0 n p, b1 n hn p, ker p n⟩
