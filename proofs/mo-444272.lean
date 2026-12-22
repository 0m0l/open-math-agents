import OMAStatements.S_mo_444272
import Mathlib

/-!
The record permits a zero pseudovolume. At dimension parameter four
this already contradicts the last conjunct.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444272.main) := by
  intro h
  let D : OMA.S_mo_444272.AleskerValuationsData ℝ := ⟨⊥, 0⟩
  exact (h D 4 (by decide)).2.2 rfl
