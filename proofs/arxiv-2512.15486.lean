import OMAStatements.S_arxiv_2512_15486

open OMA.S_arxiv_2512_15486 Finset in
set_option maxRecDepth 10000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2512_15486.main) := fun h ↦ by
  let E : Finset (Finset (Fin 6)) := {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}}
  have L : ∀ k (φ : Fin 6 → Fin k), IsPanchromatic E φ → k ≤ 4 := fun k φ hφ => by
    have := card_le_card (s := univ) (t := ({0, 1, 2, 3} : Finset (Fin 6)).image φ) fun c _ => by
      obtain ⟨v, hv, rfl⟩ := hφ {0, 1, 2, 3} (by simp [E]) c; exact mem_image_of_mem φ hv
    simpa using this.trans card_image_le
  have U : ∀ φ : Fin 6 → Fin 4, IsPanchromatic E φ → 3 ≤ numUnique φ := by unfold IsPanchromatic; decide +kernel
  have P0 : IsPanchromatic E ![(0 : Fin 4), 1, 2, 3, 3, 3] := by
    unfold IsPanchromatic; decide
  have P1 : IsPanchromatic E ![(0 : Fin 3), 1, 2, 0, 1, 2] := by
    unfold IsPanchromatic; decide
  refine absurd (h (Fin 6) E 4 3 3 ⟨⟨_, P0⟩, fun k ⟨φ, hφ⟩ => L k φ hφ⟩ ⟨⟨_, P0, by decide⟩, fun u ⟨φ, hφ, hu⟩ => hu ▸ U φ hφ⟩
    ⟨⟨_, P1, by decide⟩, fun k ⟨φ, hφ, h2⟩ => ?_⟩) ?_
  · by_contra hk
    obtain rfl : k = 4 := by have := L k φ hφ; omega
    have := U φ hφ
    have : numUnique φ = 0 := by simp [numUnique]; intro c; have := h2 c; omega
    omega
  · norm_num [Int.ceil_eq_iff]

