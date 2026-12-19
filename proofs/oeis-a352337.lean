import OMAStatements.S_oeis_a352337
import Mathlib

open OMA.S_oeis_a352337

theorem OMA.solution : type_of% @OMA.S_oeis_a352337.main := by
  intro hyp m hm hterm
  classical
  let j0 := Nat.find hterm
  have hj0 : 1 ≤ j0 ∧ A m j0 = 1 := Nat.find_spec hterm
  have hmin : ∀ j < j0, ¬ (1 ≤ j ∧ A m j = 1) := fun j hj => Nat.find_min hterm hj
  have hne1 : j0 ≠ 1 := by
    intro h
    have := hj0.2
    rw [h] at this
    simp [A] at this
    omega
  set i := j0 - 1 with hi
  have hi1 : 1 ≤ i := by omega
  have hstep : step (A m i) = 1 := by
    have h := hj0.2
    unfold A at h ⊢
    rw [show j0 - 1 = (i - 1) + 1 by omega, Function.iterate_succ_apply'] at h
    exact h
  have hpos : 0 < A m i := by
    rcases Nat.eq_zero_or_pos (A m i) with h | h
    · rw [h] at hstep
      simp [step] at hstep
    · exact h
  obtain ⟨r, hr⟩ := hyp (A m i) hpos hstep
  refine ⟨i, r, hi1, ?_, hr⟩
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · exfalso
    rw [h0, pow_zero] at hr
    exact hmin i (by omega) ⟨hi1, hr⟩
  · exact h0
