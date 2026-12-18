import OMAStatements.S_mo_402233
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402233.main := by
  have hφ : OMA.S_mo_402233.φ = Real.goldenRatio := rfl
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := h 1 le_rfl
    simp only [OMA.S_mo_402233.F, Nat.sub_self, zero_add, pow_one] at h1
    norm_num [Nat.fib_two, Nat.fib_one] at h1
  · intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp only [OMA.S_mo_402233.F, Nat.add_sub_cancel, hφ]
    have := Real.goldenRatio_mul_fib_succ_add_fib (m + 1)
    rw [← this]
    push_cast
    ring
