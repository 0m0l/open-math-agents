import OMAStatements.S_mo_393574
import Mathlib
-- Credit: @pankajarm

theorem OMA.aux393574 (n : ℕ) :
    OMA.S_mo_393574.projPoly n (-1) = if Even n then 1 else 0 := by
  induction n with
  | zero => simp [OMA.S_mo_393574.projPoly]
  | succ n ih =>
    unfold OMA.S_mo_393574.projPoly at *
    rw [Finset.sum_range_succ, ih]
    rcases Nat.even_or_odd n with h | h
    · have h1 : ¬ Even (n + 1) := by rw [Nat.even_add_one]; exact not_not.mpr h
      rw [if_pos h, if_neg h1, pow_succ, h.neg_one_pow]
      ring
    · have h0 : ¬ Even n := Nat.not_even_iff_odd.mpr h
      have h1 : Even (n + 1) := by rw [Nat.even_add_one]; exact h0
      rw [if_neg h0, if_pos h1, h1.neg_one_pow]
      ring

theorem OMA.solution : type_of% @OMA.S_mo_393574.main := by
  intro n
  refine ⟨fun q => ?_, ?_, OMA.aux393574 n⟩
  · unfold OMA.S_mo_393574.projPoly
    rw [mul_comm, geom_sum_mul]
  · simp [OMA.S_mo_393574.projPoly]
