import OMAReductions.R_JugglerConjecture_juggler_conjecture_R2_H2_R1
import Mathlib

-- Step JugglerConjecture.juggler_conjecture.R2.H2.R1.H1: hypothesis H1 of reduction JugglerConjecture.juggler_conjecture.R2.H2.R1

/-!
# JugglerConjecture.juggler_conjecture.R2.H2.R1.H1

For odd `x ≥ 3`, `x ^ (3/2) = x √x` with `√x ≥ √3 > 1.7` and `√x < x`, so the odd step lands in
`[x + 1, x ^ 2)`. One step therefore moves `n`; after two steps an even intermediate value `m < n ^ 2`
gives `⌊√m⌋ < n`, and an odd one gives a value above `m > n`.
-/

namespace JugglerW

theorem up (x : ℕ) (hx : 3 ≤ x) :
    x + 1 ≤ ⌊(x : ℝ) ^ (3 / 2 : ℝ)⌋₊ ∧ (⌊(x : ℝ) ^ (3 / 2 : ℝ)⌋₊ : ℝ) < (x : ℝ) ^ 2 := by
  have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : (0 : ℝ) < x := by linarith
  have e : (x : ℝ) ^ (3 / 2 : ℝ) = x * Real.sqrt x := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have hs3 : Real.sqrt 3 ≤ Real.sqrt x := Real.sqrt_le_sqrt hx3
  have hs : (1.7 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hsx : Real.sqrt x < x := by
    rw [Real.sqrt_lt' hx0]
    nlinarith
  constructor
  · apply Nat.le_floor
    rw [e]
    push_cast
    nlinarith
  · calc (⌊(x : ℝ) ^ (3 / 2 : ℝ)⌋₊ : ℝ) ≤ (x : ℝ) ^ (3 / 2 : ℝ) := Nat.floor_le (by positivity)
      _ = x * Real.sqrt x := e
      _ < x * x := by gcongr
      _ = (x : ℝ) ^ 2 := by ring

end JugglerW

open JugglerConjecture in
theorem OMA.solution : OMA.R_JugglerConjecture_juggler_conjecture_R2_H2_R1.H1 := by
  intro n k hn ho hk hk2
  have h3 : 3 ≤ n := by
    obtain ⟨r, hr⟩ := ho
    omega
  obtain ⟨u1, u2⟩ := JugglerW.up n h3
  have hj : jugglerStep n = ⌊(n : ℝ) ^ (3 / 2 : ℝ)⌋₊ := by
    unfold jugglerStep
    rw [if_neg (Nat.not_even_iff_odd.mpr ho)]
  generalize hm : ⌊(n : ℝ) ^ (3 / 2 : ℝ)⌋₊ = m at u1 u2 hj
  rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
  · rw [Function.iterate_one, hj]
    omega
  · rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one, hj]
    by_cases hme : Even m
    · have hjm : jugglerStep m = ⌊(m : ℝ) ^ (1 / 2 : ℝ)⌋₊ := by
        unfold jugglerStep
        rw [if_pos hme]
      rw [hjm]
      apply Nat.ne_of_lt
      rw [Nat.floor_lt (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_lt' (by exact_mod_cast (by omega : 0 < n))]
      exact u2
    · have hmo : Odd m := Nat.not_even_iff_odd.mp hme
      obtain ⟨v1, -⟩ := JugglerW.up m (by omega)
      have hjm : jugglerStep m = ⌊(m : ℝ) ^ (3 / 2 : ℝ)⌋₊ := by
        unfold jugglerStep
        rw [if_neg hme]
      rw [hjm]
      omega
