import OMAStatements.S_mo_375826
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_375826.main := by
  have c : ∀ d w : ℕ, (OMA.S_mo_375826.abVarHT d).count w = (if w = 0 then d else 0) + (if w = 1 then d else 0) := by
    intro d w
    simp [OMA.S_mo_375826.abVarHT, Multiset.count_replicate, eq_comm]
  have key : ∀ d n : ℕ, (∀ w : ℕ, (OMA.S_mo_375826.abVarHT d).count w ≤ n) ↔ d ≤ n := by
    intro d n
    constructor
    · intro h
      have := h 0
      simpa [c] using this
    · intro h w
      rw [c]
      split_ifs <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [OMA.S_mo_375826.abVarHT]; omega
    · simp [OMA.S_mo_375826.abVarHT]
    · simp [c]
    · simp [c]
    · intro w h0 h1
      simp [c, h0, h1]
  · intro d
    refine ⟨key d 1, key d 2, ?_⟩
    have := key d 2
    constructor
    · rintro ⟨w, hw⟩
      by_contra h
      have := this.2 (by omega) w
      omega
    · intro h
      refine ⟨0, ?_⟩
      simp [c, h]
  · intro d hd
    constructor
    · rw [Finset.sum_range_id]
      rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    · have : 1 < 2 * d - 1 := by omega
      exact lt_mul_of_one_lt_right (by omega) this
  · intro k
    exact ⟨Fin.val_injective, by simp⟩
