import OMAStatements.S_mo_221852

namespace OMA.S_mo_221852.Helpers

private lemma part1 {m n : ℕ} (S : Fin n → Finset (Fin m)) (C : Finset (Fin n))
    (hC : Cover S C) : ∃ p, Visits (groups S) p ∧ p.length - 1 = C.card := by
  refine ⟨none :: C.toList.map some, ⟨?_, ?_⟩, ?_⟩
  · rw [List.nodup_cons]
    refine ⟨?_, ?_⟩
    · simp
    · exact C.nodup_toList.map (Option.some_injective _)
  · intro g
    cases g with
    | none =>
      refine ⟨none, by simp, ?_⟩
      simp [groups]
    | some i =>
      obtain ⟨j, hjC, hij⟩ := hC i
      refine ⟨some j, ?_, ?_⟩
      · simp [hjC]
      · simp [groups, hij]
  · simp [Finset.length_toList]

private lemma part2 {m n : ℕ} (S : Fin n → Finset (Fin m)) (p : List (Option (Fin n)))
    (hp : Visits (groups S) p) : Cover S (decode p) ∧ (decode p).card ≤ p.length - 1 := by
  rcases hp with ⟨hnodup, hvisit⟩
  have hnone : none ∈ p := by
    obtain ⟨v, hv, hvg⟩ := hvisit none
    simp only [groups, Finset.mem_singleton] at hvg
    rwa [← hvg]
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨v, hv, hvg⟩ := hvisit (some i)
    simp only [groups, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hvg
    obtain ⟨j, hij, rfl⟩ := hvg
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hv⟩, hij⟩
  · have hsub : insert none ((decode p).image some) ⊆ p.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_image] at hx
      rw [List.mem_toFinset]
      rcases hx with rfl | ⟨j, hj, rfl⟩
      · exact hnone
      · exact (Finset.mem_filter.mp hj).2
    have hcard := Finset.card_le_card hsub
    have hnotmem : none ∉ (decode p).image some := by simp
    rw [Finset.card_insert_of_notMem hnotmem,
      Finset.card_image_of_injective _ (Option.some_injective _),
      List.toFinset_card_of_nodup hnodup] at hcard
    omega

end OMA.S_mo_221852.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_221852.main := by
  intro m n S
  refine ⟨OMA.S_mo_221852.Helpers.part1 S, OMA.S_mo_221852.Helpers.part2 S, ?_⟩
  intro r p hp hmin
  obtain ⟨hcov, hle⟩ := OMA.S_mo_221852.Helpers.part2 S p hp
  refine ⟨hcov, ?_⟩
  intro C hC
  obtain ⟨q, hq, hqlen⟩ := OMA.S_mo_221852.Helpers.part1 S C hC
  have := hmin q hq
  rw [hqlen] at this
  exact le_trans hle this
