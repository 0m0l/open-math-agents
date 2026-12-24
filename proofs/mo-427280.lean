import OMAStatements.S_mo_427280
import Mathlib.Tactic

open OMA.S_mo_427280

namespace OMA.P_mo_427280

lemma ceil_bounds (d : ℕ) (n c : ℤ) (hd : 0 < (d : ℚ)) :
    ⌈(n : ℚ) / (d : ℚ)⌉ = c ↔
      (c - 1) * (d : ℤ) < n ∧ n ≤ c * (d : ℤ) := by
  rw [Int.ceil_eq_iff, lt_div_iff₀ hd, div_le_iff₀ hd]
  norm_cast

lemma ceil_succ (d : ℕ) (n : ℤ) (hd : 1 ≤ d) :
    ⌈((n + 1 : ℤ) : ℚ) / (d : ℚ)⌉ =
      ⌈(n : ℚ) / (d : ℚ)⌉ + (if (d : ℤ) ∣ n then 1 else 0) := by
  have hdq : 0 < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
  let c := ⌈(n : ℚ) / (d : ℚ)⌉
  change ⌈((n + 1 : ℤ) : ℚ) / (d : ℚ)⌉ = c + _
  obtain ⟨hl, hu⟩ := (ceil_bounds d n c hdq).mp rfl
  by_cases h : (d : ℤ) ∣ n
  · rw [if_pos h, ceil_bounds d (n + 1) (c + 1) hdq]
    obtain ⟨t, ht⟩ := h
    have hc : c = t := by
      dsimp [c]
      rw [ht]
      push_cast
      rw [mul_comm (d : ℚ), mul_div_cancel_right₀ _ hdq.ne', Int.ceil_intCast]
    have hn : n = c * (d : ℤ) := by rw [hc, ht, mul_comm]
    rw [add_sub_cancel_right, add_mul, one_mul]
    omega
  · rw [if_neg h, add_zero, ceil_bounds d (n + 1) c hdq]
    have hn : n ≠ c * (d : ℤ) := by
      intro he
      exact h ⟨c, by rw [he, mul_comm]⟩
    omega

end OMA.P_mo_427280

open OMA.P_mo_427280

theorem OMA.solution : type_of% @OMA.S_mo_427280.main := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d n hd
    rw [ceil_succ d n hd]
    split <;> omega
  · intro d n hd
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hs := ceil_succ d (n : ℤ) hd
      push_cast at hs ⊢
      rw [hs]
      split <;> simp_all <;> omega
  · intro d n hd h
    rw [ceil_succ d n (by omega), if_neg h]
    omega
  · intro d m k n hd hdm
    have hdq : 0 < (d : ℚ) := by exact_mod_cast (show 0 < d by omega)
    have hm : (m : ℚ) = ((m / d : ℕ) : ℚ) * (d : ℚ) := by
      exact_mod_cast (Nat.div_mul_cancel hdm).symm
    have hq : ((n + k * (m : ℤ) : ℤ) : ℚ) / (d : ℚ) =
        (n : ℚ) / (d : ℚ) + ((k * ((m / d : ℕ) : ℤ) : ℤ) : ℚ) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      rw [add_div, hm, ← mul_assoc, mul_div_cancel_right₀ _ hdq.ne']
    rw [hq, Int.ceil_add_intCast]
    omega
