import OMAStatements.S_mo_252787
import Mathlib

open CategoryTheory
open CategoryTheory.MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_252787.main := by
  intro C _ _ _ _ M N L R adjMN adjLR proj F G
  let adj₁ : M ⋙ tensorLeft F ⋙ L ⊣ R ⋙ ihom F ⋙ N :=
    (adjMN.comp (MonoidalClosed.closed F).adj).comp adjLR
  let adj₂ : M ⋙ tensorLeft F ⋙ L ⊣ ihom (L.obj F) :=
    (MonoidalClosed.closed (L.obj F)).adj.ofNatIsoLeft (proj F).symm
  exact ⟨(Adjunction.rightAdjointUniq adj₁ adj₂).app G⟩
