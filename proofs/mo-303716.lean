import OMAStatements.S_mo_303716
import Mathlib

namespace OMA.W233

open Polynomial

abbrev K2 := RatFunc (ZMod 2)

theorem P1 : ((X : (ZMod 2)[X]) ^ 2 * (X ^ 3 + X + 1) ^ 4 + X * (X ^ 3 + X ^ 2 + 1) ^ 4 =
    ((X ^ 2 + 1) ^ 2 + X * (X ^ 3 + X ^ 2 + 1) ^ 2) ^ 2 +
      ((X ^ 2 + 1) ^ 2 + X * (X ^ 3 + X ^ 2 + 1) ^ 2) * (X ^ 3 + X ^ 2 + 1) ^ 2) := by
  ring_nf
  reduce_mod_char

theorem P3 : ((X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X])) ^ 4 + X * (X ^ 3 + X + 1) ^ 4 =
    (X + (X ^ 3 + X + 1) ^ 2) ^ 2 + (X + (X ^ 3 + X + 1) ^ 2) * X * (X ^ 3 + X + 1) ^ 2 := by
  ring_nf
  reduce_mod_char

theorem PE : ((X ^ 3 + X + 1 : (ZMod 2)[X])) ^ 4 = X ^ 12 + X ^ 4 + 1 := by
  ring_nf
  reduce_mod_char

theorem PD : ((X ^ 3 + X ^ 2 + 1 : (ZMod 2)[X])) ^ 4 = X ^ 12 + X ^ 8 + 1 := by
  ring_nf
  reduce_mod_char

theorem R1 : (RatFunc.X : K2) ^ 2 * (RatFunc.X ^ 3 + RatFunc.X + 1) ^ 4 +
    RatFunc.X * (RatFunc.X ^ 3 + RatFunc.X ^ 2 + 1) ^ 4 =
    ((RatFunc.X ^ 2 + 1) ^ 2 + RatFunc.X * (RatFunc.X ^ 3 + RatFunc.X ^ 2 + 1) ^ 2) ^ 2 +
      ((RatFunc.X ^ 2 + 1) ^ 2 + RatFunc.X * (RatFunc.X ^ 3 + RatFunc.X ^ 2 + 1) ^ 2) *
        (RatFunc.X ^ 3 + RatFunc.X ^ 2 + 1) ^ 2 := by
  have := congrArg (Polynomial.aeval (RatFunc.X : K2)) P1
  simpa only [map_add, map_mul, map_pow, aeval_X, map_one] using this

theorem R3 : ((RatFunc.X : K2) ^ 3 + RatFunc.X ^ 2 + 1) ^ 4 +
    RatFunc.X * (RatFunc.X ^ 3 + RatFunc.X + 1) ^ 4 =
    (RatFunc.X + (RatFunc.X ^ 3 + RatFunc.X + 1) ^ 2) ^ 2 +
      (RatFunc.X + (RatFunc.X ^ 3 + RatFunc.X + 1) ^ 2) * RatFunc.X *
        (RatFunc.X ^ 3 + RatFunc.X + 1) ^ 2 := by
  have := congrArg (Polynomial.aeval (RatFunc.X : K2)) P3
  simpa only [map_add, map_mul, map_pow, aeval_X, map_one] using this

theorem alg (p : (ZMod 2)[X]) : algebraMap (ZMod 2)[X] K2 p = Polynomial.aeval (RatFunc.X : K2) p :=
  (RatFunc.aeval_X_left_eq_algebraMap p).symm

theorem nz (p : (ZMod 2)[X]) (hp : p.eval 0 ≠ 0) : Polynomial.aeval (RatFunc.X : K2) p ≠ 0 := by
  rw [← alg, ne_eq, map_eq_zero_iff _ (RatFunc.algebraMap_injective (ZMod 2))]
  intro h; rw [h] at hp; simp at hp

theorem hD : ((RatFunc.X : K2) ^ 3 + RatFunc.X ^ 2 + 1) ≠ 0 := by
  have := nz (X ^ 3 + X ^ 2 + 1) (by simp)
  simpa only [map_add, map_mul, map_pow, aeval_X, map_one] using this

theorem hE : ((RatFunc.X : K2) ^ 3 + RatFunc.X + 1) ≠ 0 := by
  have := nz (X ^ 3 + X + 1) (by simp)
  simpa only [map_add, map_mul, map_pow, aeval_X, map_one] using this

theorem hT : (RatFunc.X : K2) ≠ 0 := RatFunc.X_ne_zero

end OMA.W233

theorem OMA.W233.gen1 {K : Type} [Field K] (T D E : K) (hD : D ≠ 0)
    (R : T ^ 2 * E ^ 4 + T * D ^ 4 = ((T ^ 2 + 1) ^ 2 + T * D ^ 2) ^ 2 +
      ((T ^ 2 + 1) ^ 2 + T * D ^ 2) * D ^ 2) :
    T ^ 2 * E ^ 4 / D ^ 4 + T = (((T ^ 2 + 1) / D) ^ 2 + T) ^ 2 + (((T ^ 2 + 1) / D) ^ 2 + T) := by
  field_simp
  linear_combination R

theorem OMA.W233.gen3 {K : Type} [Field K] (T D E : K) (_hD : D ≠ 0) (hE : E ≠ 0) (hT : T ≠ 0)
    (R : D ^ 4 + T * E ^ 4 = (T + E ^ 2) ^ 2 + (T + E ^ 2) * T * E ^ 2) :
    (T ^ 2 * E ^ 4 / D ^ 4)⁻¹ + T⁻¹ = ((1 / E) ^ 2 + T⁻¹) ^ 2 + ((1 / E) ^ 2 + T⁻¹) := by
  field_simp
  linear_combination R

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_303716.main := by
  intro h
  have e1 := OMA.W233.gen1 _ _ _ OMA.W233.hD OMA.W233.R1
  have e3 := OMA.W233.gen3 _ _ _ OMA.W233.hD OMA.W233.hE OMA.W233.hT OMA.W233.R3
  obtain ⟨n, hn, hx⟩ := (h (ZMod 2) _).2 ⟨_, _, _, _, e1, rfl, e3, rfl⟩
  rw [div_eq_iff (pow_ne_zero 4 OMA.W233.hD)] at hx
  have h2 : Polynomial.aeval (RatFunc.X : OMA.W233.K2) ((X : (ZMod 2)[X]) ^ 2 * (X ^ 3 + X + 1) ^ 4) =
      Polynomial.aeval (RatFunc.X : OMA.W233.K2) ((X : (ZMod 2)[X]) ^ (2 ^ n) * (X ^ 3 + X ^ 2 + 1) ^ 4) := by
    simp only [map_add, map_mul, map_pow, aeval_X, map_one]; exact hx
  rw [← OMA.W233.alg, ← OMA.W233.alg] at h2
  have h3 := RatFunc.algebraMap_injective (ZMod 2) h2
  rw [OMA.W233.PE, OMA.W233.PD] at h3
  have h4 := congrArg (fun p => Polynomial.coeff p 6) h3
  simp only [mul_add, ← pow_add, mul_one, coeff_add, coeff_X_pow] at h4
  have hb : 8 ≤ 2 ^ n ∨ n = 1 ∨ n = 2 := by
    rcases Nat.lt_or_ge n 3 with h | h
    · omega
    · left; calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) h
  rcases hb with hb | rfl | rfl
  · split_ifs at h4 <;> first | omega | simp_all
  · simp at h4
  · simp at h4
