import OMAStatements.S_mo_443947
import Mathlib

/-!
Part 1: `f_* F` with the counit is a terminal object of the comma category of arrows
`f^* G ⟶ F` (`mkTerminalOfRightAdjoint`), so the diagram has a terminal object and its
colimit is the value there; the legs of that colimit cocone are the adjoint transposes.
Part 2: `f.op.ran.obj F` is a pointwise right Kan extension, since `Type u` has the
needed limits (`isPointwiseRightKanExtensionRanCounit`).
-/

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_443947.main := by
  intro I J _ _ f F
  refine ⟨?_, fun j => ⟨Functor.isPointwiseRightKanExtensionRanCounit f.op F j⟩⟩
  refine ⟨IsColimit.ofIsoColimit (colimitOfDiagramTerminal
    (mkTerminalOfRightAdjoint (h := f.op.ranAdjunction (Type _)) (A := F)) _)
    (Cocone.ext (Iso.refl _) ?_)⟩
  intro X
  exact (Category.comp_id _).trans rfl
