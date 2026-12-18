import OMAStatements.S_mo_358657
import Mathlib
open OMA.S_mo_358657
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358657.main) := by
  intro h
  have I (c : ℝ) : Function.Injective fun i : Fin 3 => c + (i : ℕ) := fun i j e => Fin.ext (by simpa using e)
  let P (c : ℝ) : Polygon 3 := ⟨fun i => (c + (i : ℕ), 0), ⟨fun i j e => I c (congrArg Prod.fst e), fun i j h => by fin_cases i <;> fin_cases j <;> simp [NonAdjacent] at h⟩, I c⟩
  have := congrArg (fun w : Polygon 3 => (w.val 0).1) (h 3 le_rfl (a₁ := P 0) (a₂ := P 1) (by funext r i j; simp [P, rotationOrder, proj, mul_add]))
  simp [P] at this
