import OMAStatements.S_mo_448183
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_448183.main := by
  intro D A B M F hAB hBM hc hr
  have key : OMA.S_mo_448183.correctTwo F A B ↔
      ∀ R ∈ F, ¬ OMA.S_mo_448183.holdsTwo M R → ∀ u ∈ B, ∃ v ∈ B, ¬ R u v := by
    constructor
    · intro h R hR hM u hu
      by_contra hne
      apply hM
      refine (hc R hR).1 ((h R hR).2 ⟨u, hu, fun v hv => ?_⟩)
      by_contra hn
      exact hne ⟨v, hv, hn⟩
    · intro h R hR
      constructor
      · rintro ⟨u, hu, hv⟩
        refine ⟨u, hAB.1 hu, fun v hvB => ?_⟩
        by_contra hn
        obtain ⟨w, hw, hw'⟩ := hr R hR u hu ⟨v, hBM hvB, hn⟩
        exact hw' (hv w hw)
      · rintro ⟨u, hu, hv⟩
        by_contra hA
        have hM : ¬ OMA.S_mo_448183.holdsTwo M R := fun hm => hA ((hc R hR).2 hm)
        obtain ⟨v, hvB, hn⟩ := h R hR hM u hu
        exact hn (hv v hvB)
  refine ⟨key, fun hrB => key.2 fun R hR hM u hu => ?_⟩
  apply hrB R hR u hu
  by_contra hne
  apply hM
  refine ⟨u, hBM hu, fun v hv => ?_⟩
  by_contra hn
  exact hne ⟨v, hv, hn⟩
