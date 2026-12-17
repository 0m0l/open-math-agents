import OMAStatements.S_mo_106899
import Mathlib

open OMA.S_mo_106899

theorem OMA.solution : type_of% @OMA.S_mo_106899.main := by
  intro R _ n A B
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    simp only [liftA, Prod.fst, Prod.snd] at *
    split_ifs <;> first | rfl | omega
  · intro p; simp [liftA]
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    simp only [liftB, Prod.fst, Prod.snd] at *
    split_ifs <;> first | rfl | omega
  · intro p; simp [liftB]
  · funext ⟨i,a⟩ ⟨j,b⟩
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, liftA, liftB, ite_mul, mul_ite]
