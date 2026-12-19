import OMAStatements.S_mo_354936
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_354936.main := by
  intro p q n m hp hq hpq A hA P Q vanish
  constructor
  · rintro ⟨d, h1, h2⟩
    refine ⟨fun i => ((d (.inl i)).val : ZMod p), fun i => ((d (.inr i)).val : ZMod q), h1, h2, ?_⟩
    refine (Finset.all_card_le_biUnion_card_iff_exists_injective _).2 ⟨fun i => d i, d.injective, ?_⟩
    intro i
    classical
    rcases i with j | j <;>
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  · rintro ⟨u, v, h1, h2, hall⟩
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).1 hall
    have hbij : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨hf, ?_⟩
      simp [hA]
    let d := Equiv.ofBijective f hbij
    have hu : (fun i => ((d (.inl i)).val : ZMod p)) = u := by
      funext i
      classical
      have := hft (.inl i)
      exact (Finset.mem_filter.1 this).2
    have hv : (fun i => ((d (.inr i)).val : ZMod q)) = v := by
      funext i
      classical
      have := hft (.inr i)
      exact (Finset.mem_filter.1 this).2
    exact ⟨d, by rw [hu]; exact h1, by rw [hv]; exact h2⟩
