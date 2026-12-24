import OMAStatements.S_mo_199986
import Mathlib

open OMA.S_mo_199986

theorem OMA.solution : type_of% @OMA.S_mo_199986.main := by
  intro s _ hs h a
  constructor
  · intro ha
    by_contra hn
    have hn' : (1 - 2*s) - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hn)
    have hd := (ha.sub h.summable).mul_left (((1 - 2*s) - a)⁻¹)
    have he : Summable (fun k : ℕ => 1 / (((k+1 : ℕ) : ℂ)^s)) := by
      apply hd.congr
      intro k
      simp only [term, Pi.sub_apply, Nat.cast_add, Nat.cast_one]
      rw [show (↑k + 1) / (↑k + 1 + 1) ^ s - a / (↑k + 1) ^ s - (↑k + 1 - 1) / (↑k + 1 - 1) ^ s - ((↑k + 1) / (↑k + 1 + 1) ^ s - (1 - 2*s) / (↑k + 1) ^ s - (↑k + 1 - 1) / (↑k + 1 - 1) ^ s) = ((1 - 2*s) - a) * (1 / (↑k + 1) ^ s) by ring]
      rw [← mul_assoc, inv_mul_cancel₀ hn', one_mul]
    have hf := (summable_nat_add_iff (f := fun k : ℕ => 1 / (k : ℂ)^s) 1).mp he
    linarith [Complex.summable_one_div_nat_cpow.mp hf]
  · rintro rfl
    exact h.summable
