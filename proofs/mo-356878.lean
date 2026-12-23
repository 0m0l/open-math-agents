import OMAStatements.S_mo_356878
import Mathlib

open OMA.S_mo_356878

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356878.main) := by
  intro h
  have hred : IsReducedWord 2 [0, 1, 0] := by
    apply le_antisymm
    · exact csInf_le' ⟨[0, 1, 0], rfl, rfl⟩
    · refine le_csInf ⟨3, [0, 1, 0], rfl, rfl⟩ ?_
      rintro _ ⟨l, rfl, hw⟩
      match l with
      | [] => revert hw; decide
      | [i] => fin_cases i <;> revert hw <;> decide
      | [i, j] => fin_cases i <;> fin_cases j <;> revert hw <;> decide
      | _ :: _ :: _ :: _ => simp
  have h2 := (h 2 [0, 1, 0] hred 1 (by decide)).2 (.inl fun j _ hj => by obtain rfl : j = 0 := (by omega); simp)
  have h0 : coxLength 2 (wordProd 2 [0, 0]) ≤ 0 :=
    csInf_le' ⟨[], rfl, Equiv.ext fun x => by fin_cases x <;> decide⟩
  exact absurd (h2.symm.trans_le h0) (by decide)
