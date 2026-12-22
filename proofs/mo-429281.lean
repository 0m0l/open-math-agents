import OMAStatements.S_mo_429281
import Mathlib

open scoped Manifold ContDiff in
theorem OMA.solution : type_of% @OMA.S_mo_429281.main := by
  refine ⟨contMDiff_id, fun x _ => ?_, by simp, fun n => ⟨IsManifold.of_discreteTopology _, fun _ => 0,
    contMDiff_of_discreteTopology, fun x => fun a b _ => (show Subsingleton (Fin 0 → ℝ) from inferInstance).elim a b, ?_⟩, fun m n hmn => ?_⟩
  · rw [mfderiv_id]; exact Function.surjective_id
  · ext y; simp
  · rintro ⟨d⟩
    have := Fintype.card_congr d.toEquiv
    simp at this
    exact hmn this
