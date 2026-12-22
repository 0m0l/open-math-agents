import OMAStatements.S_mo_450746
import Mathlib

open OMA.S_mo_450746 FirstOrder

theorem OMA.solution : type_of% @OMA.S_mo_450746.main := by
  intro ι ops
  let _ := graphStructure ops
  have graph (n : ℕ) (r : ι n) (xs : Fin (n + 1) → Ordinal) (v : Fin 1 → Ordinal) :
      (graphFormula n r).Realize xs v ↔ ops n r xs = some (v 0) := by
    let ts : Fin (n + 2) → (graphLanguage ι).Term (Fin (n + 1) ⊕ Fin 1) :=
      Fin.lastCases (.var (.inr 0)) (fun i => .var (.inl i))
    let w := fun i => (ts i).realize (Sum.elim xs v)
    change ops n r (Fin.init w) = some (w (Fin.last (n + 1))) ↔ _
    simp [Fin.init_def, w, ts]
  -- Returning an input where the operation is undefined preserves every closed set.
  let f := fun n (r : ι n) (xs : Fin (n + 1) → Ordinal) => (ops n r xs).getD (xs 0)
  have closed (S : Set Ordinal) : OpClosed ops S ↔
      ∀ n r xs, (∀ i, xs i ∈ S) → f n r xs ∈ S := by
    constructor
    · intro h n r xs hx
      unfold f
      cases he : ops n r xs with
      | none => exact hx 0
      | some y => exact h n r xs y hx he
    · intro h n r xs y hx he
      simpa only [f, he, Option.getD_some] using h n r xs hx
  refine ⟨f, fun n r xs y => graph n r xs (fun _ => y), ?_, closed, ?_⟩
  · intro n r xs hex
    obtain ⟨y, hy⟩ := Language.BoundedFormula.realize_ex.mp hex
    have he : ops n r xs = some y := (graph n r xs _).mp hy
    apply (graph n r xs _).mpr
    simp [f, he]
  · intro A
    exact congrArg (fun c => hull c A) (funext fun S => propext (closed S))
