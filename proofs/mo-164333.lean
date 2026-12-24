import OMAStatements.S_mo_164333
import Mathlib
theorem OMA.zmod2_aux164333 : ∀ v : ZMod 2, v ^ 2 + v + 1 ≠ 0 := by decide

theorem OMA.solution : type_of% @OMA.S_mo_164333.main := by
  intro f hf h3 x
  have hnat : ∀ n : ℕ, f n = n * f 1 := by
    intro n
    have := map_nsmul f n 1
    simpa [nsmul_eq_mul] using this
  have hall : ∀ y, f y = y * f 1 := by
    have key : (fun y => f y) = (fun y => y * f 1) := by
      apply PadicInt.denseRange_natCast.equalizer hf (continuous_id.mul continuous_const)
      funext n
      simp [hnat]
    intro y
    exact congrFun key y
  have hu3 : f 1 ^ 3 = 1 := by
    have := h3 1
    rw [hall (f (f 1)), hall (f 1)] at this
    linear_combination this
  have hu : f 1 = 1 := by
    have h : (f 1 - 1) * (f 1 ^ 2 + f 1 + 1) = 0 := by linear_combination hu3
    rcases mul_eq_zero.1 h with h | h
    · linear_combination h
    · exfalso
      have h' := congrArg PadicInt.toZMod h
      simp only [map_add, map_pow, map_one, map_zero] at h'
      exact OMA.zmod2_aux164333 _ h'
  rw [hall, hu, mul_one]
