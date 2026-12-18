import OMAReductions.R_Erdos20_erdos_20_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `Erdos20.erdos_20.R2.H2.R1.H1`

Handles the `m = 1` case directly by taking any `k`-element subset of `G` (distinct singletons are
pairwise disjoint, forming a `k`-sunflower with empty kernel), and for `m ≥ 2` transports `G`
along a bijection `e : (⋃ G) ≃ Fin n`, preserving uniformity, family cardinality, strict
`r`-spreadness, and sunflowers.
-/

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R2_H2_R1.H1 := by
  intro k r _ hkr hfin α _ m G hm hunif hcard hspr
  by_cases hm1 : m = 1
  · subst hm1
    have hkG : k ≤ G.card := by
      have : r < G.card := by simpa using hcard
      omega
    obtain ⟨S, hSG, hScard⟩ := Finset.exists_subset_card_eq hkG
    refine ⟨S, hSG, hScard, ∅, fun A hA B hB hAB => ?_⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hunif A (hSG hA))
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hunif B (hSG hB))
    have hab : a ≠ b := fun h => hAB (by rw [h])
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, rfl⟩
    exact hab rfl
  · have hm2 : 2 ≤ m := by omega
    let U : Finset α := G.biUnion id
    let n : ℕ := U.card
    let e : {x : α // x ∈ U} ≃ Fin n := Fintype.equivFinOfCardEq (Fintype.card_coe U)
    let f : Fin n → α := fun i => (e.symm i).1
    have hf_inj : Function.Injective f := Subtype.val_injective.comp e.symm.injective
    let φ : Finset α → Finset (Fin n) := fun B => Finset.univ.filter (fun i => f i ∈ B)
    let ψ : Finset (Fin n) → Finset α := fun T => T.image f
    have hBU : ∀ B ∈ G, B ⊆ U := fun B hB x hx =>
      Finset.mem_biUnion.mpr ⟨B, hB, hx⟩
    have hψφ : ∀ B, B ⊆ U → ψ (φ B) = B := by
      intro B hsub
      ext x
      simp only [ψ, φ, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        refine ⟨e ⟨x, hsub hx⟩, ?_, ?_⟩
        · dsimp [f]; simpa using hx
        · dsimp [f]; simp
    have hφψ : ∀ T : Finset (Fin n), φ (ψ T) = T := by
      intro T
      ext i
      simp only [φ, ψ, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨j, hj, hji⟩
        have : j = i := hf_inj hji
        rwa [← this]
      · intro hi
        exact ⟨i, hi, rfl⟩
    have hψ_inj : Function.Injective ψ := fun T₁ T₂ h => by
      rw [← hφψ T₁, ← hφψ T₂, h]
    have hφ_inj : Set.InjOn φ (G : Set (Finset α)) := fun B₁ hB₁ B₂ hB₂ h => by
      rw [← hψφ B₁ (hBU B₁ hB₁), ← hψφ B₂ (hBU B₂ hB₂), h]
    have hψ_card : ∀ T : Finset (Fin n), (ψ T).card = T.card := fun T =>
      Finset.card_image_of_injective T hf_inj
    have hφ_card : ∀ B, B ⊆ U → (φ B).card = B.card := fun B hsub => by
      conv_rhs => rw [← hψφ B hsub, hψ_card (φ B)]
    have hsub_iff : ∀ B, B ⊆ U → ∀ T : Finset (Fin n), T ⊆ φ B ↔ ψ T ⊆ B := by
      intro B hsub T
      constructor
      · intro h x hx
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
        exact (Finset.mem_filter.mp (h hi)).2
      · intro h i hi
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, h (Finset.mem_image_of_mem f hi)⟩
    let G' : Finset (Finset (Fin n)) := G.image φ
    have hG'_card : G'.card = G.card := Finset.card_image_of_injOn hφ_inj
    have hG'_unif : ∀ B' ∈ G', B'.card = m := by
      intro B' hB'
      obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp hB'
      rw [hφ_card B (hBU B hBG), hunif B hBG]
    have hG'_gt : r ^ m < G'.card := by rwa [hG'_card]
    have hG'_spr : ∀ T : Finset (Fin n), T.Nonempty →
        r ^ T.card * (G'.filter (fun B' => T ⊆ B')).card < G'.card := by
      intro T hT
      have hfilt : G'.filter (fun B' => T ⊆ B') = (G.filter (fun B => ψ T ⊆ B)).image φ := by
        ext B'
        simp only [G', Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨B, hBG, rfl⟩, hTB⟩
          exact ⟨B, ⟨hBG, (hsub_iff B (hBU B hBG) T).mp hTB⟩, rfl⟩
        · rintro ⟨B, ⟨hBG, hψB⟩, rfl⟩
          exact ⟨⟨B, hBG, rfl⟩, (hsub_iff B (hBU B hBG) T).mpr hψB⟩
      have hfilt_card : (G'.filter (fun B' => T ⊆ B')).card =
          (G.filter (fun B => ψ T ⊆ B)).card := by
        rw [hfilt]
        exact Finset.card_image_of_injOn
          (hφ_inj.mono fun B hB => (Finset.mem_filter.mp hB).1)
      rw [hfilt_card, hG'_card, ← hψ_card T]
      exact hspr (ψ T) (hT.image f)
    obtain ⟨S', hS'G', hS'card, K', hK'⟩ := hfin n m G' hm2 hG'_unif hG'_gt hG'_spr
    refine ⟨S'.image ψ, ?_, ?_, ψ K', ?_⟩
    · intro X hX
      obtain ⟨A', hA'S', rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨B, hBG, rfl⟩ := Finset.mem_image.mp (hS'G' hA'S')
      rwa [hψφ B (hBU B hBG)]
    · rw [Finset.card_image_of_injective S' hψ_inj, hS'card]
    · intro X hX Y hY hXY
      obtain ⟨A', hA'S', rfl⟩ := Finset.mem_image.mp hX
      obtain ⟨B', hB'S', rfl⟩ := Finset.mem_image.mp hY
      have hAB' : A' ≠ B' := fun h => hXY (by rw [h])
      rw [← Finset.image_inter A' B' hf_inj, hK' A' hA'S' B' hB'S' hAB']
