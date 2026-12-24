import OMAStatements.S_wpc_langlands_functoriality
import Mathlib

-- Credit: @pankajarm
theorem OMA.llHelper : ¬ (∀ {F : Type} [Field F] [NumberField F]
    (D : OMA.S_wpc_langlands_functoriality.FunctorialityData F) (π : D.AutomorphicH),
      ∃ Pi : D.AutomorphicG, OMA.S_wpc_langlands_functoriality.IsTransfer D π Pi) := by
  intro h
  obtain ⟨Pi, _⟩ := @h ℚ _ _ ⟨Unit, Unit, Empty, Unit, Unit, fun _ => (), fun _ _ => True,
    fun _ _ => True, fun _ _ => (), fun _ _ => ()⟩ ()
  exact Pi.elim

theorem OMA.disproof : ¬ (type_of% @OMA.S_wpc_langlands_functoriality.main) := OMA.llHelper
