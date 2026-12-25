import OMAStatements.S_mo_167947

open OMA.S_mo_167947

theorem OMA.solution : type_of% @OMA.S_mo_167947.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A M _ _ _ _ _ m1 m2
    simp
  · intro g d k d1 d2 hg h1 h2
    have hk : 2 * d2 + d = k := by omega
    exact ⟨hk, by omega, by omega, by omega⟩
  · intro g k hg
    let p : ℕ := (k % 2).toNat
    have hp : (p : ℤ) = k % 2 := by
      dsimp [p]
      exact Int.toNat_of_nonneg (by omega)
    have hp' : p < 2 := by omega
    have hset :
        (Finset.range (g - 1)).image (fun n => 2 * n + p) = ribbonIndices g k := by
      ext d
      simp only [Finset.mem_image, Finset.mem_range, ribbonIndices, Finset.mem_filter]
      constructor
      · rintro ⟨n, hn, rfl⟩
        exact ⟨by omega, by omega⟩
      · rintro ⟨hd, hm⟩
        exact ⟨d / 2, by omega, by omega⟩
    have hc : (ribbonIndices g k).card = g - 1 := by
      rw [← hset, Finset.card_image_of_injective, Finset.card_range]
      intro a b hab
      dsimp at hab
      omega
    exact ⟨hc, by omega⟩
  · intro g d hg hd
    exact ⟨by omega, by omega, by omega, by omega⟩
  · intro g
    exact ⟨by ring, by ring⟩
