import OMAStatements.S_mo_332973
import Mathlib

/-!
Compute the point count, then propagate the scalar action from cups to lists.
-/

open OMA.S_mo_332973 in
theorem OMA.solution : type_of% @OMA.S_mo_332973.main := by
  have hp : points = 8 := by decide
  refine ⟨by decide, hp, ?_⟩
  intro V W F G av aw z o v w cup rh rw hf hv ha hc hg ho hadd hw hdist hgen h1 h2
  have hff (x) : F (F x) = v (-7) x := by
    rw [hf, hp]
    exact (congrArg (fun t => av t (v (-7) x)) (hv (F x))).trans (ha _)
  refine ⟨?_, by omega⟩
  intro x
  obtain ⟨l, rfl⟩ := hgen x
  induction l with
  | nil => exact ho.trans (hw _).symm
  | cons p l ih =>
    rw [List.foldr_cons, hadd, hg, hff, hff, hc, ih, hdist]
    rfl
