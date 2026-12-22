import OMAStatements.S_mo_485648
import Mathlib.Data.Fintype.Card

theorem OMA.solution : type_of% @OMA.S_mo_485648.main := by
  constructor
  · intro P _ C A hC hA
    exact inter_subsingleton_of_isChain_of_isAntichain hC hA
  · intro P _ k C hC cover A hA
    let f : P → Fin k := fun x => (cover x).choose
    have hf (x : P) : x ∈ C (f x) := (cover x).choose_spec
    have hinj : Set.InjOn f (A : Set P) := by
      intro x hx y hy hxy
      have h := inter_subsingleton_of_isChain_of_isAntichain (hC (f y)) hA
      exact h ⟨hxy ▸ hf x, hx⟩ ⟨hf y, hy⟩
    rw [← Finset.card_image_of_injOn hinj]
    exact card_finset_fin_le _
