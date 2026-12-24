import OMAStatements.S_mo_331882
import Mathlib

/-!
The two spectrum fields are independent of the operator equations.
Take zero operators and distinguish the fields by membership of zero.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331882.main) := by
  intro h
  let D : OMA.S_mo_331882.ScatteringData ℂ :=
    ⟨0, 0, 0, 0, 0, ∅, Set.univ⟩
  have he : (∅ : Set ℂ) = Set.univ :=
    (h D (fun _ => (zero_add 0).symm) (fun _ => (zero_add 0).symm)).1
  exact Set.empty_ne_univ he
