import OMAStatements.S_oeis_a303273
import Mathlib

open OMA.S_oeis_a303273

theorem OMA.solution : type_of% @OMA.S_oeis_a303273.main := fun n => by
  have h : ∀ m k : ℕ, (T m k : ℚ) = m * (m - 1) / 2 + k * m + 1 := fun m k => by
    simp [T, Nat.cast_choose_two]
  refine ⟨?_, ?_, ?_⟩
  · unfold A186353
    have hf : ((Finset.Icc 1 ((4 * n + 1) * (4 * n + 1 + 1) / 2)).filter fun i =>
        2 * i - 1 < (4 * n + 1) * (4 * n + 1 + 1) / 2) = Finset.Icc 1 (4 * n ^ 2 + 3 * n) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_Icc]
      ring_nf
      omega
    rw [hf, Nat.card_Icc, Nat.add_sub_cancel]
    apply @Nat.cast_injective ℚ
    push_cast [h]
    ring
  · have hc : ⌈(((8 * n + 1 : ℕ) : ℚ) ^ 2 / 16)⌉ = (T (2 * n) (n + 5) : ℤ) - 8 * n :=
      Int.ceil_eq_iff.2 (by push_cast [h]; constructor <;> nlinarith [sq_nonneg (n : ℚ)])
    unfold A184103
    rw [hc]
    push_cast
    ring
  · unfold A249013
    rw [eq_comm, Int.floor_eq_iff]
    push_cast [h]
    constructor <;> nlinarith
