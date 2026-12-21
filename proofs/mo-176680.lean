import OMAStatements.S_mo_176680
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_176680.main := by
  intro n x
  classical
  have h : (OMA.S_mo_176680.properCliqueColourings n x).card =
      Fintype.card (Fin n ↪ Fin x) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun c hc => ⟨c, fun i j hij => ?_⟩) ?_ ?_ ?_
    · simp only [OMA.S_mo_176680.properCliqueColourings, Finset.mem_filter] at hc
      by_contra hne
      exact hc.2 i j hne hij
    · intro _ _; exact Finset.mem_univ _
    · intro a _ b _ hab
      have := congrArg (fun e : Fin n ↪ Fin x => (e : Fin n → Fin x)) hab
      exact this
    · intro e _
      refine ⟨e, ?_, rfl⟩
      simp only [OMA.S_mo_176680.properCliqueColourings, Finset.mem_filter, Finset.mem_univ,
        true_and]
      intro i j hij h
      exact hij (e.injective h)
  rw [h, Fintype.card_embedding_eq]
  simp
