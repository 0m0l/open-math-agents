import OMAStatements.S_mo_212440
import Mathlib.Algebra.Group.Subgroup.Pointwise

open OMA.S_mo_212440

theorem OMA.solution : type_of% @OMA.S_mo_212440.main := by
  intro H _ A _
  have incl (i q : ℕ) : A (q, q + i) ≤ shiftedDiag A i :=
    le_iSup (fun n => A (n, n + i)) q
  have prod (i j : ℕ) (x y : H) (hx : x ∈ shiftedDiag A i) (hy : y ∈ shiftedDiag A j) :
      x * y ∈ shiftedDiag A (i + j) := by
    unfold shiftedDiag at hx hy
    refine AddSubgroup.iSup_induction _ (C := fun a => a * y ∈ shiftedDiag A (i + j)) hx ?_ ?_ ?_
    · intro p a ha
      refine AddSubgroup.iSup_induction _ (C := fun b => a * b ∈ shiftedDiag A (i + j)) hy ?_ ?_ ?_
      · intro q b hb
        apply incl (i + j) (p + q)
        rw [add_add_add_comm p q i j]
        exact SetLike.mul_mem_graded ha hb
      · rw [mul_zero]; exact zero_mem _
      · intro b c hb hc; rw [mul_add]; exact add_mem hb hc
    · rw [zero_mul]; exact zero_mem _
    · intro a b ha hb; rw [add_mul]; exact add_mem ha hb
  refine ⟨prod, ?_, ?_⟩
  · exact ⟨{ shiftedDiag A 0 with
              one_mem' := incl 0 0 (SetLike.one_mem_graded A)
              mul_mem' := fun hx hy => prod 0 0 _ _ hx hy }, rfl⟩
  · intro j a x ha hx
    exact ⟨by simpa only [zero_add] using prod 0 j a x ha hx, prod j 0 x a hx ha⟩
