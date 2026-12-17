import OMAReductions.R_Erdos1087_erdos_1087_R1_H2_R1
import Mathlib

/-! From `f(n)^m ≤ C n^(3m+1)` for every `m ≥ 3` to `f(n) = O(n^(3+ε))`: take `m ≥ 1/ε`;
then `f(n)^m ≤ (C n^(3+ε))^m`. -/

namespace Erdos1087Bridge

lemma key (x y C ε : ℝ) (m : ℕ) (hm : 1 ≤ m) (hmε : 1 ≤ (m : ℝ) * ε) (hx : 0 ≤ x)
    (hy : 1 ≤ y) (hC : 1 ≤ C) (h : x ^ m ≤ C * y ^ (3 * m + 1)) :
    x ≤ C * y ^ (3 + ε) := by
  have hy0 : 0 ≤ y := by linarith
  have hCm : C ≤ C ^ m := le_self_pow₀ hC (by omega)
  have hexp : y ^ (3 * m + 1) ≤ (y ^ (3 + ε)) ^ m := by
    rw [← Real.rpow_mul_natCast hy0, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hy
    push_cast
    nlinarith
  have h2 : x ^ m ≤ (C * y ^ (3 + ε)) ^ m := by
    rw [mul_pow]
    calc x ^ m ≤ C * y ^ (3 * m + 1) := h
      _ ≤ C ^ m * (y ^ (3 + ε)) ^ m := by
        apply mul_le_mul hCm hexp (by positivity) (by positivity)
  exact (pow_le_pow_iff_left₀ hx (by positivity) (by omega : m ≠ 0)).mp h2

end Erdos1087Bridge

open Erdos1087 in
theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R1_H2_R1.H1 := by
  intro h ε hε _
  have hm3 : 3 ≤ max 3 ⌈1 / ε⌉₊ := le_max_left _ _
  have hmε : 1 ≤ ((max 3 ⌈1 / ε⌉₊ : ℕ) : ℝ) * ε := by
    have : 1 / ε ≤ ((max 3 ⌈1 / ε⌉₊ : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
    rw [div_le_iff₀ hε] at this
    linarith
  obtain ⟨C, N, hC, hN⟩ := h _ hm3
  apply Asymptotics.IsBigO.of_bound (C : ℝ)
  rw [Filter.eventually_atTop]
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hb := hN n (le_of_max_le_left hn)
  have hr : ((f n : ℕ) : ℝ) ^ (max 3 ⌈1 / ε⌉₊) ≤
      (C : ℝ) * (n : ℝ) ^ (3 * (max 3 ⌈1 / ε⌉₊) + 1) := by exact_mod_cast hb
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact Erdos1087Bridge.key _ _ _ ε _ (by omega) hmε (by positivity) hn1
    (by exact_mod_cast hC) hr
