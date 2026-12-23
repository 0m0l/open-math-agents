import OMAStatements.S_oeis_a267926
import Mathlib

namespace CAOEISA267926Aux

def F (t : ℕ) (i : ℤ) : Prop :=
  (((t : ℤ) % 2 = 0) ∧ (-(t : ℤ) ≤ i ∧ i ≤ (t : ℤ) ∧ ¬((i + (t : ℤ)) % 4 = 1))) ∨
  (((t : ℤ) % 2 = 1) ∧ (-(t : ℤ) ≤ i ∧ i ≤ (t : ℤ) ∧ ¬((i + (t : ℤ)) % 4 = 3)))

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a267926 in
lemma cell_iff : ∀ (t : ℕ) (i : ℤ), cell 246 t i = true ↔ F t i := by
  intro t
  induction t with
  | zero => intro i; simp [cell, F]; omega
  | succ t ih =>
    intro i
    have a1 := ih (i - 1)
    have a2 := ih i
    have a3 := ih (i + 1)
    rw [cell]
    cases h1 : cell 246 t (i - 1) <;> cases h2 : cell 246 t i <;> cases h3 : cell 246 t (i + 1) <;>
      simp [ruleOut, Nat.testBit, F, h1, h2, h3] at a1 a2 a3 ⊢ <;> omega

open OMA.S_oeis_a267926 in
def wd (t j : ℕ) : ℤ := if cell 246 t ((j : ℤ) - t) = true then (2 : ℤ) ^ (2 * t - j) else 0

open OMA.S_oeis_a267926 in
lemma a_wd (t : ℕ) : a t = ∑ j ∈ Finset.range (2 * t + 1), wd t j := rfl

lemma wd_pos (t j : ℕ) (h : F t ((j : ℤ) - t)) : wd t j = (2 : ℤ) ^ (2 * t - j) := by
  unfold wd
  rw [if_pos ((cell_iff _ _).mpr h)]

lemma wd_zero (t j : ℕ) (h : ¬ F t ((j : ℤ) - t)) : wd t j = 0 := by
  unfold wd
  rw [if_neg (fun hc => h ((cell_iff _ _).mp hc))]

lemma wd_congr (t t' j j' e : ℕ) (h : F t' ((j' : ℤ) - t') ↔ F t ((j : ℤ) - t))
    (he : 2 * t' - j' = e + (2 * t - j)) : wd t' j' = 2 ^ e * wd t j := by
  by_cases hf : F t ((j : ℤ) - t)
  · rw [wd_pos t' j' (h.mpr hf), wd_pos t j hf, he, pow_add]
  · rw [wd_zero t' j' (fun h' => hf (h.mp h')), wd_zero t j hf, mul_zero]


lemma sum_cutZ (f g : ℕ → ℤ) (c : ℤ) (A e B s1 s2 s3 : ℕ)
    (h1 : ∀ j, j < A → f (s1 + j) = c * g j)
    (h2 : ∀ x, x < B → f (s1 + A + s2 + x) = c * g (A + e + x)) :
    ∑ j ∈ Finset.range (s1 + A + s2 + B + s3), f j =
      c * (∑ j ∈ Finset.range (A + e + B), g j) - c * (∑ k ∈ Finset.range e, g (A + k))
        + (∑ k ∈ Finset.range s1, f k + ∑ k ∈ Finset.range s2, f (s1 + A + k)
        + ∑ k ∈ Finset.range s3, f (s1 + A + s2 + B + k)) := by
  rw [Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add, Finset.sum_range_add,
    Finset.sum_range_add g (A + e) B, Finset.sum_range_add g A e]
  rw [Finset.sum_congr rfl (fun x hx => h1 x (Finset.mem_range.mp hx)),
    Finset.sum_congr rfl (fun x hx => h2 x (Finset.mem_range.mp hx)), ← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma wdv (t j e : ℕ) (hF : F t ((j : ℤ) - t)) (he : 2 * t - j = e) : wd t j = 2 ^ e :=
  (wd_pos t j hF).trans (by rw [he])

open OMA.S_oeis_a267926 in
lemma stepd (t : ℕ) : a (t + 2) = 2 ^ 4 * a t + 7 := by
  have e1 : a (t + 2) = ∑ j ∈ Finset.range (2 * t + 1), wd (t + 2) j +
      ∑ j ∈ Finset.range 4, wd (t + 2) (2 * t + 1 + j) := by
    rw [a_wd, show 2 * (t + 2) + 1 = 2 * t + 1 + 4 from by omega, Finset.sum_range_add]
  have h4 : ∑ j ∈ Finset.range 4, wd (t + 2) (2 * t + 1 + j) = 7 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    rw [wdv (t + 2) (2 * t + 1 + 1) 2 (by unfold F; omega) (by omega),
      wdv (t + 2) (2 * t + 1 + 2) 1 (by unfold F; omega) (by omega),
      wdv (t + 2) (2 * t + 1 + 3) 0 (by unfold F; omega) (by omega),
      wd_zero (t + 2) (2 * t + 1 + 0) (by unfold F; omega)]
    norm_num
  rw [e1, h4, a_wd, Finset.mul_sum, Finset.sum_congr rfl fun j hj => by
      have := Finset.mem_range.1 hj
      exact wd_congr t (t + 2) j j 4 (by unfold F; omega) (by omega)]

open OMA.S_oeis_a267926 in
lemma ad0 : a 0 = 1 := by decide +kernel

open OMA.S_oeis_a267926 in
lemma ad1 : a 1 = 7 := by decide +kernel

open OMA.S_oeis_a267926 in
lemma ad2 : a 2 = 23 := by decide +kernel

open PowerSeries in
lemma coeff_term (f : ℕ → ℚ) (c : ℚ) (k n : ℕ) :
    coeff n (mk f * (C c * X ^ k)) = if k ≤ n then c * f (n - k) else 0 := by
  rw [← mul_assoc, mul_comm (mk f) (C c), mul_assoc, coeff_C_mul, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mk]

end CAOEISA267926Aux

set_option maxHeartbeats 4000000 in
open OMA.S_oeis_a267926 CAOEISA267926Aux in
theorem OMA.solution : type_of% @OMA.S_oeis_a267926.main := by
  refine ⟨?_, ?_⟩
  · intro n hn
    rcases Nat.lt_or_ge n 3 with h | h
    · omega
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [show m + 3 - 1 = m + 2 from by omega, show m + 3 - 2 = m + 1 from by omega, show m + 3 - 3 = m from by omega]
      have hz : a (m + 3) = a (m + 2) + 16 * a (m + 1) - 16 * a m := by
        linear_combination stepd (m + 1) - stepd m
      exact_mod_cast hz
  · have hD : (((1 - PowerSeries.X) * (1 - 4 * PowerSeries.X) * (1 + 4 * PowerSeries.X)) : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C (-1) * PowerSeries.X ^ 1 + PowerSeries.C (-16) * PowerSeries.X ^ 2 + PowerSeries.C 16 * PowerSeries.X ^ 3 := by
      simp only [map_one, map_ofNat, map_neg]
      ring
    have hN : ((1 + 6 * PowerSeries.X) : PowerSeries ℚ) =
        PowerSeries.C 1 * PowerSeries.X ^ 0 + PowerSeries.C 6 * PowerSeries.X ^ 1 := by
      simp only [map_one, map_ofNat]
      ring
    rw [hD, hN]
    ext n
    simp only [mul_add, map_add, coeff_term, PowerSeries.coeff_C_mul_X_pow]
    rcases Nat.lt_or_ge n 3 with h | h
    · interval_cases n
      · norm_num [ad0]
      · norm_num [ad0, ad1]
      · norm_num [ad0, ad1, ad2]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      rw [if_pos (show 0 ≤ m + 3 from by omega), if_pos (show 1 ≤ m + 3 from by omega), if_pos (show 2 ≤ m + 3 from by omega), if_pos (show 3 ≤ m + 3 from by omega)]
      rw [if_neg (show ¬ (m + 3 = 0) from by omega), if_neg (show ¬ (m + 3 = 1) from by omega)]
      rw [show m + 3 - 3 = m from by omega, show m + 3 - 2 = m + 1 from by omega, show m + 3 - 1 = m + 2 from by omega, show m + 3 - 0 = m + 3 from by omega]
      have hz : (1) * a (m + 3) + (-1) * a (m + 2) + (-16) * a (m + 1) + (16) * a m = 0 := by
        linear_combination stepd (m + 1) - stepd m
      have hq : ((((1) * a (m + 3) + (-1) * a (m + 2) + (-16) * a (m + 1) + (16) * a m : ℤ)) : ℚ) = 0 := by
        rw [hz]
        norm_num
      push_cast at hq
      linarith
