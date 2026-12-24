import OMAReductions.R_Erdos101_erdos_101_R7_H2_R3_H2_R2_H1_R1

open Finset SimpleGraph SzemerediRegularity

private noncomputable def badV {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (ε : ℝ) (s t : Finset α) : Finset α :=
  s.filter fun x => ((t.filter fun y => G.Adj x y).card : ℝ) <
    ((G.edgeDensity s t : ℝ) - ε) * (t.card : ℝ)

private lemma card_interedges_badV_le {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] {ε : ℝ} {s t : Finset α} :
    ((Rel.interedges G.Adj (badV G ε s t) t).card : ℝ) ≤
      ((badV G ε s t).card : ℝ) * (t.card : ℝ) * ((G.edgeDensity s t : ℝ) - ε) := by
  refine (Nat.cast_le.2 <| (card_le_card <| subset_of_eq (Rel.interedges_eq_biUnion _)).trans
    card_biUnion_le).trans ?_
  simp_rw [Nat.cast_sum, card_map, ← nsmul_eq_mul, smul_mul_assoc, mul_comm (t.card : ℝ)]
  exact sum_le_card_nsmul _ _ _ fun x hx => (mem_filter.1 hx).2.le

private lemma edgeDensity_badV_le {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] {ε : ℝ} {s t : Finset α} (hε : 0 ≤ ε)
    (dst : 2 * ε ≤ (G.edgeDensity s t : ℝ)) :
    (G.edgeDensity (badV G ε s t) t : ℝ) ≤ (G.edgeDensity s t : ℝ) - ε := by
  rw [edgeDensity_def]
  push_cast
  refine div_le_of_le_mul₀ (by positivity) (sub_nonneg_of_le <| by linarith) ?_
  rw [mul_comm]
  exact card_interedges_badV_le G

private lemma card_badV_le {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] {ε : ℝ} {s t : Finset α} (dst : 2 * ε ≤ (G.edgeDensity s t : ℝ))
    (hst : G.IsUniform ε s t) :
    ((badV G ε s t).card : ℝ) ≤ (s.card : ℝ) * ε := by
  have hε : ε ≤ 1 := (le_mul_of_one_le_left hst.pos.le (by simp)).trans
    (dst.trans <| mod_cast edgeDensity_le_one _ _ _)
  by_contra! h
  have hub : |(G.edgeDensity (badV G ε s t) t : ℝ) - (G.edgeDensity s t : ℝ)| < ε :=
    hst (filter_subset _ _) Subset.rfl h.le (mul_le_of_le_one_right (Nat.cast_nonneg _) hε)
  rw [abs_sub_lt_iff] at hub
  linarith [edgeDensity_badV_le G hst.pos.le dst]

private lemma isUniform_and_dense_subset {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] {ε η η' : ℝ} {U V U' V' : Finset α}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hη : η = ε ^ 2 / 128) (hη' : η' = ε / 16)
    (hU' : U' ⊆ U) (hV' : V' ⊆ V)
    (hUcard : (ε / 4 - η) * (U.card : ℝ) ≤ (U'.card : ℝ))
    (hVcard : (ε / 4 - η) * (V.card : ℝ) ≤ (V'.card : ℝ))
    (hUVu : G.IsUniform η U V) (hUVd : ε / 4 ≤ (G.edgeDensity U V : ℝ)) :
    G.IsUniform η' U' V' ∧ 2 * η' ≤ (G.edgeDensity U' V' : ℝ) := by
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hη_le : η ≤ ε / 128 := by rw [hη]; linarith
  have hη_gap : η ≤ ε / 4 - η := by linarith
  have hU_eta : (U.card : ℝ) * η ≤ (U'.card : ℝ) := by
    calc (U.card : ℝ) * η ≤ (ε / 4 - η) * (U.card : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) U.card]
      _ ≤ (U'.card : ℝ) := hUcard
  have hV_eta : (V.card : ℝ) * η ≤ (V'.card : ℝ) := by
    calc (V.card : ℝ) * η ≤ (ε / 4 - η) * (V.card : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) V.card]
      _ ≤ (V'.card : ℝ) := hVcard
  have hdens_diff : |(G.edgeDensity U' V' : ℝ) - (G.edgeDensity U V : ℝ)| < η :=
    hUVu hU' hV' hU_eta hV_eta
  have hdens_low : 2 * η' ≤ (G.edgeDensity U' V' : ℝ) := by
    rw [abs_sub_lt_iff] at hdens_diff
    rw [hη']
    linarith
  refine ⟨?_, hdens_low⟩
  intro S hS T hT hSc hTc
  have hη_prod : η ≤ η' * (ε / 4 - η) := by
    rw [hη, hη']
    have h1 : ε / 8 ≤ ε / 4 - ε ^ 2 / 128 := by linarith [show ε ^ 2 ≤ ε by nlinarith]
    nlinarith
  have hS_eta : (U.card : ℝ) * η ≤ (S.card : ℝ) := by
    calc (U.card : ℝ) * η ≤ ((ε / 4 - η) * (U.card : ℝ)) * η' := by
          have := mul_le_mul_of_nonneg_left hη_prod (Nat.cast_nonneg (α := ℝ) U.card)
          linarith
      _ ≤ (U'.card : ℝ) * η' := mul_le_mul_of_nonneg_right hUcard (by rw [hη']; positivity)
      _ ≤ (S.card : ℝ) := hSc
  have hT_eta : (V.card : ℝ) * η ≤ (T.card : ℝ) := by
    calc (V.card : ℝ) * η ≤ ((ε / 4 - η) * (V.card : ℝ)) * η' := by
          have := mul_le_mul_of_nonneg_left hη_prod (Nat.cast_nonneg (α := ℝ) V.card)
          linarith
      _ ≤ (V'.card : ℝ) * η' := mul_le_mul_of_nonneg_right hVcard (by rw [hη']; positivity)
      _ ≤ (T.card : ℝ) := hTc
  have hST_diff : |(G.edgeDensity S T : ℝ) - (G.edgeDensity U V : ℝ)| < η :=
    hUVu (hS.trans hU') (hT.trans hV') hS_eta hT_eta
  have h2η : 2 * η ≤ η' := by rw [hη, hη']; linarith
  have htri : |(G.edgeDensity S T : ℝ) - (G.edgeDensity U' V' : ℝ)| ≤
      |(G.edgeDensity S T : ℝ) - (G.edgeDensity U V : ℝ)| +
        |(G.edgeDensity U' V' : ℝ) - (G.edgeDensity U V : ℝ)| := by
    rw [abs_sub_comm (G.edgeDensity U' V' : ℝ) (G.edgeDensity U V : ℝ)]
    exact abs_sub_le _ _ _
  linarith

private lemma four_clique_counting {α : Type*} [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] {ε η η' : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hη : η = ε ^ 2 / 128) (hη' : η' = ε / 16) {P₁ P₂ P₃ P₄ : Finset α}
    (u12 : G.IsUniform η P₁ P₂) (d12 : ε / 4 ≤ (G.edgeDensity P₁ P₂ : ℝ))
    (u13 : G.IsUniform η P₁ P₃) (d13 : ε / 4 ≤ (G.edgeDensity P₁ P₃ : ℝ))
    (u14 : G.IsUniform η P₁ P₄) (d14 : ε / 4 ≤ (G.edgeDensity P₁ P₄ : ℝ))
    (u23 : G.IsUniform η P₂ P₃) (d23 : ε / 4 ≤ (G.edgeDensity P₂ P₃ : ℝ))
    (u24 : G.IsUniform η P₂ P₄) (d24 : ε / 4 ≤ (G.edgeDensity P₂ P₄ : ℝ))
    (u34 : G.IsUniform η P₃ P₄) (d34 : ε / 4 ≤ (G.edgeDensity P₃ P₄ : ℝ)) :
    (1 - 3 * η) * (1 - 2 * η') * η' ^ 3 * (ε / 4 - η) ^ 3 *
      (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) * (P₄.card : ℝ) ≤
      ((((P₁ ×ˢ P₂) ×ˢ (P₃ ×ˢ P₄)).filter fun t =>
        G.Adj t.1.1 t.1.2 ∧ G.Adj t.1.1 t.2.1 ∧ G.Adj t.1.1 t.2.2 ∧
        G.Adj t.1.2 t.2.1 ∧ G.Adj t.1.2 t.2.2 ∧ G.Adj t.2.1 t.2.2).card : ℝ) := by
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have hη_pos : 0 < η := by rw [hη]; positivity
  have hη'_pos : 0 < η' := by rw [hη']; positivity
  have h2η_le : 2 * η ≤ ε / 4 := by rw [hη]; linarith
  have hb12 : ((badV G η P₁ P₂).card : ℝ) ≤ (P₁.card : ℝ) * η :=
    card_badV_le G (h2η_le.trans d12) u12
  have hb13 : ((badV G η P₁ P₃).card : ℝ) ≤ (P₁.card : ℝ) * η :=
    card_badV_le G (h2η_le.trans d13) u13
  have hb14 : ((badV G η P₁ P₄).card : ℝ) ≤ (P₁.card : ℝ) * η :=
    card_badV_le G (h2η_le.trans d14) u14
  let B := badV G η P₁ P₂ ∪ badV G η P₁ P₃ ∪ badV G η P₁ P₄
  let X' := P₁ \ B
  have hBsub : B ⊆ P₁ := union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (filter_subset _ _)
  have hX'card : (1 - 3 * η) * (P₁.card : ℝ) ≤ (X'.card : ℝ) := by
    rw [sub_mul, one_mul, card_sdiff_of_subset hBsub, Nat.cast_sub (card_le_card hBsub),
      sub_le_sub_iff_left]
    have hBu : (B.card : ℝ) ≤ ((badV G η P₁ P₂).card : ℝ) +
        ((badV G η P₁ P₃).card : ℝ) + ((badV G η P₁ P₄).card : ℝ) := by
      exact_mod_cast (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    linarith
  let N2 : α → Finset α := fun x => P₂.filter (G.Adj x)
  let N3 : α → Finset α := fun x => P₃.filter (G.Adj x)
  let N4 : α → Finset α := fun x => P₄.filter (G.Adj x)
  let T : α → Finset (α × α × α) := fun x =>
    (N2 x ×ˢ N3 x ×ˢ N4 x).filter fun (y, z, w) => G.Adj y z ∧ G.Adj y w ∧ G.Adj z w
  let Q4 := ((P₁ ×ˢ P₂) ×ˢ (P₃ ×ˢ P₄)).filter fun t =>
    G.Adj t.1.1 t.1.2 ∧ G.Adj t.1.1 t.2.1 ∧ G.Adj t.1.1 t.2.2 ∧
    G.Adj t.1.2 t.2.1 ∧ G.Adj t.1.2 t.2.2 ∧ G.Adj t.2.1 t.2.2
  let embed : α → (α × α × α) → (α × α) × (α × α) := fun x (y, z, w) => ((x, y), (z, w))
  have hsubQ : X'.biUnion (fun x => (T x).image (embed x)) ⊆ Q4 := by
    rintro ⟨⟨x, y⟩, ⟨z, w⟩⟩ hmem
    simp only [mem_biUnion, mem_image, Prod.exists, embed] at hmem
    obtain ⟨x', hx', y', z', w', hT, heq⟩ := hmem
    rcases heq with ⟨⟨rfl, rfl⟩, rfl, rfl⟩
    have hxP1 : x ∈ P₁ := (mem_sdiff.1 hx').1
    simp only [T, mem_filter, mem_product, N2, N3, N4] at hT
    obtain ⟨⟨⟨hyP2, hxy⟩, ⟨hzP3, hxz⟩, ⟨hwP4, hxw⟩⟩, hyz, hyw, hzw⟩ := hT
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨hxP1, hyP2⟩, mem_product.2 ⟨hzP3, hwP4⟩⟩,
      hxy, hxz, hxw, hyz, hyw, hzw⟩
  have hdisj : (X' : Set α).PairwiseDisjoint (fun x => (T x).image (embed x)) := by
    intro x₁ _ x₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h1 h2
    simp only [mem_image, Prod.exists, embed] at h1 h2
    obtain ⟨y₁, z₁, w₁, _, heq1⟩ := h1
    obtain ⟨y₂, z₂, w₂, _, heq2⟩ := h2
    have hx : x₁ = x₂ := by
      have := congrArg (fun t => t.1.1) (heq1.trans heq2.symm)
      exact this
    exact hne hx
  have hper_x : ∀ x ∈ X', (1 - 2 * η') * η' ^ 3 * (ε / 4 - η) ^ 3 *
      (P₂.card : ℝ) * (P₃.card : ℝ) * (P₄.card : ℝ) ≤ ((T x).card : ℝ) := by
    intro x hx
    have hxP1 : x ∈ P₁ := (mem_sdiff.1 hx).1
    have hxB : x ∉ B := (mem_sdiff.1 hx).2
    have hn2 : x ∉ badV G η P₁ P₂ := fun h => hxB (mem_union_left _ (mem_union_left _ h))
    have hn3 : x ∉ badV G η P₁ P₃ := fun h => hxB (mem_union_left _ (mem_union_right _ h))
    have hn4 : x ∉ badV G η P₁ P₄ := fun h => hxB (mem_union_right _ h)
    have hN2c : (ε / 4 - η) * (P₂.card : ℝ) ≤ ((N2 x).card : ℝ) := by
      simp only [badV, mem_filter, not_and, not_lt] at hn2
      have := hn2 hxP1
      have : (ε / 4 - η) * (P₂.card : ℝ) ≤ ((G.edgeDensity P₁ P₂ : ℝ) - η) * (P₂.card : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      exact this.trans ‹_›
    have hN3c : (ε / 4 - η) * (P₃.card : ℝ) ≤ ((N3 x).card : ℝ) := by
      simp only [badV, mem_filter, not_and, not_lt] at hn3
      have := hn3 hxP1
      have : (ε / 4 - η) * (P₃.card : ℝ) ≤ ((G.edgeDensity P₁ P₃ : ℝ) - η) * (P₃.card : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      exact this.trans ‹_›
    have hN4c : (ε / 4 - η) * (P₄.card : ℝ) ≤ ((N4 x).card : ℝ) := by
      simp only [badV, mem_filter, not_and, not_lt] at hn4
      have := hn4 hxP1
      have : (ε / 4 - η) * (P₄.card : ℝ) ≤ ((G.edgeDensity P₁ P₄ : ℝ) - η) * (P₄.card : ℝ) :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      exact this.trans ‹_›
    obtain ⟨u23', d23'⟩ := isUniform_and_dense_subset G hε hε1 hη hη'
      (filter_subset _ _) (filter_subset _ _) hN2c hN3c u23 d23
    obtain ⟨u24', d24'⟩ := isUniform_and_dense_subset G hε hε1 hη hη'
      (filter_subset _ _) (filter_subset _ _) hN2c hN4c u24 d24
    obtain ⟨u34', d34'⟩ := isUniform_and_dense_subset G hε hε1 hη hη'
      (filter_subset _ _) (filter_subset _ _) hN3c hN4c u34 d34
    have htri := G.triangle_counting' d23' u23' d24' u24' d34' u34'
    have h12η' : 0 ≤ 1 - 2 * η' := by rw [hη']; linarith
    have h_pos1 : 0 ≤ (1 - 2 * η') * η' ^ 3 := by positivity
    have h_mul : (1 - 2 * η') * η' ^ 3 * (ε / 4 - η) ^ 3 *
        (P₂.card : ℝ) * (P₃.card : ℝ) * (P₄.card : ℝ) ≤
        (1 - 2 * η') * η' ^ 3 * ((N2 x).card : ℝ) * ((N3 x).card : ℝ) * ((N4 x).card : ℝ) := by
      calc (1 - 2 * η') * η' ^ 3 * (ε / 4 - η) ^ 3 * (P₂.card : ℝ) * (P₃.card : ℝ) * (P₄.card : ℝ)
          = (1 - 2 * η') * η' ^ 3 *
              (((ε / 4 - η) * (P₂.card : ℝ)) * ((ε / 4 - η) * (P₃.card : ℝ)) *
                ((ε / 4 - η) * (P₄.card : ℝ))) := by ring
        _ ≤ (1 - 2 * η') * η' ^ 3 *
              (((N2 x).card : ℝ) * ((N3 x).card : ℝ) * ((N4 x).card : ℝ)) := by
            gcongr
            · have : 0 ≤ ε / 4 - η := by rw [hη]; linarith
              positivity
            · have : 0 ≤ ε / 4 - η := by rw [hη]; linarith
              positivity
        _ = (1 - 2 * η') * η' ^ 3 * ((N2 x).card : ℝ) * ((N3 x).card : ℝ) * ((N4 x).card : ℝ) := by
            ring
    exact h_mul.trans htri
  have hinj_embed : ∀ x : α, Function.Injective (embed x) := by
    rintro x ⟨y₁, z₁, w₁⟩ ⟨y₂, z₂, w₂⟩ h
    simp only [embed, Prod.mk.injEq] at h
    rcases h with ⟨⟨_, rfl⟩, rfl, rfl⟩
    rfl
  calc
    (1 - 3 * η) * (1 - 2 * η') * η' ^ 3 * (ε / 4 - η) ^ 3 *
        (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) * (P₄.card : ℝ)
        = ((1 - 3 * η) * (P₁.card : ℝ)) *
            ((1 - 2 * η') * η' ^ 3 * (ε / 4 - η) ^ 3 *
              (P₂.card : ℝ) * (P₃.card : ℝ) * (P₄.card : ℝ)) := by ring
    _ ≤ (X'.card : ℝ) * ((1 - 2 * η') * η' ^ 3 * (ε / 4 - η) ^ 3 *
          (P₂.card : ℝ) * (P₃.card : ℝ) * (P₄.card : ℝ)) := by
        gcongr
        have : 0 ≤ ε / 4 - η := by rw [hη]; linarith
        have : 0 ≤ 1 - 2 * η' := by rw [hη']; linarith
        positivity
    _ ≤ ∑ x ∈ X', ((T x).card : ℝ) := by
        rw [← nsmul_eq_mul]
        exact card_nsmul_le_sum X' _ _ hper_x
    _ = ∑ x ∈ X', (((T x).image (embed x)).card : ℝ) := by
        refine sum_congr rfl fun x _ => ?_
        rw [card_image_of_injective _ (hinj_embed x)]
    _ = ((X'.biUnion (fun x => (T x).image (embed x))).card : ℝ) := by
        exact_mod_cast (card_biUnion hdisj).symm
    _ ≤ (Q4.card : ℝ) := by exact_mod_cast card_le_card hsubQ

private lemma unreduced_edges_subset_gen {α : Type*} [DecidableEq α] [Fintype α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (P : Finpartition (univ : Finset α)) {η ε : ℝ} :
    ((univ ×ˢ univ).filter fun (x, y) =>
        G.Adj x y ∧ ¬ (G.regularityReduced P η (ε / 4)).Adj x y) ⊆
      (P.nonUniforms G η).biUnion (fun (U, V) => U ×ˢ V) ∪ P.parts.biUnion offDiag ∪
        (P.sparsePairs G (ε / 4)).biUnion fun (U, V) => G.interedges U V := by
  rintro ⟨x, y⟩
  simp only [mem_filter, regularityReduced_adj, not_and, not_exists, not_le, mem_biUnion,
    mem_union, mem_product, Prod.exists, mem_offDiag, and_imp, or_assoc, and_assoc,
    P.mk_mem_nonUniforms, Finpartition.mk_mem_sparsePairs, mem_interedges_iff]
  intro hx hy h h'
  replace h' := h' h
  obtain ⟨U, hU, hx⟩ := P.exists_mem hx
  obtain ⟨V, hV, hy⟩ := P.exists_mem hy
  obtain rfl | hUV := eq_or_ne U V
  · exact Or.inr (Or.inl ⟨U, hU, hx, hy, G.ne_of_adj h⟩)
  by_cases h₂ : G.IsUniform η U V
  · exact Or.inr <| Or.inr ⟨U, V, hU, hV, hUV, h' _ hU _ hV hx hy hUV h₂, hx, hy, h⟩
  · exact Or.inl ⟨U, V, hU, hV, hUV, h₂, hx, hy⟩

private lemma reduced_edges_card_lt {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (P : Finpartition (univ : Finset α))
    {η ε : ℝ} (hη : 0 < η) (hηle : η ≤ ε / 8) (hε : 0 < ε)
    (hP : P.IsEquipartition) (hPη : P.IsUniform G η) (hP' : 4 / ε ≤ (P.parts.card : ℝ)) :
    (G.edgeFinset.card : ℝ) - ((G.regularityReduced P η (ε / 4)).edgeFinset.card : ℝ) <
      ε * (Fintype.card α : ℝ) ^ 2 := by
  let A := (P.nonUniforms G η).biUnion fun (U, V) => U ×ˢ V
  let B := P.parts.biUnion offDiag
  let C := (P.sparsePairs G (ε / 4)).biUnion fun (U, V) => G.interedges U V
  have h2 : 2 * ((G.edgeFinset.card : ℝ) -
      ((G.regularityReduced P η (ε / 4)).edgeFinset.card : ℝ)) <
      2 * ε * ((Fintype.card α ^ 2 : ℕ) : ℝ) := by
    calc
      2 * ((G.edgeFinset.card : ℝ) -
          ((G.regularityReduced P η (ε / 4)).edgeFinset.card : ℝ))
          = (((univ ×ˢ univ).filter fun (x, y) =>
              G.Adj x y ∧ ¬ (G.regularityReduced P η (ε / 4)).Adj x y).card : ℝ) := by
            rw [univ_product_univ, mul_sub, filter_and_not, cast_card_sdiff]
            · norm_cast
              rw [two_mul_card_edgeFinset, two_mul_card_edgeFinset]
            · gcongr with xy _
              exact fun hxy => regularityReduced_le hxy
      _ ≤ ((A ∪ B ∪ C).card : ℝ) := mod_cast card_le_card (unreduced_edges_subset_gen G P)
      _ ≤ ((A ∪ B).card : ℝ) + (C.card : ℝ) := mod_cast card_union_le _ _
      _ ≤ (A.card : ℝ) + (B.card : ℝ) + (C.card : ℝ) := by gcongr; exact mod_cast card_union_le _ _
      _ < 4 * η * (Fintype.card α : ℝ) ^ 2 + (B.card : ℝ) + (C.card : ℝ) := by
          gcongr
          exact hP.sum_nonUniforms_lt univ_nonempty hη hPη
      _ ≤ 4 * η * (Fintype.card α : ℝ) ^ 2 + ε / 2 * (Fintype.card α : ℝ) ^ 2 +
            4 * (ε / 4) * (Fintype.card α : ℝ) ^ 2 := by
          gcongr
          · exact hP.card_biUnion_offDiag_le hε hP'
          · exact hP.card_interedges_sparsePairs_le (G := G) (ε := ε / 4) (by positivity)
      _ ≤ 2 * ε * ((Fintype.card α ^ 2 : ℕ) : ℝ) := by
          push_cast
          have hsq : 0 ≤ (Fintype.card α : ℝ) ^ 2 := sq_nonneg _
          nlinarith
  have h2' : 2 * ((G.edgeFinset.card : ℝ) -
      ((G.regularityReduced P η (ε / 4)).edgeFinset.card : ℝ)) <
      2 * (ε * (Fintype.card α : ℝ) ^ 2) := by
    simpa [Nat.cast_pow, mul_assoc] using h2
  exact lt_of_mul_lt_mul_left h2' zero_le_two

private lemma card_part_ge {α : Type*} [DecidableEq α] [Fintype α]
    (P : Finpartition (univ : Finset α)) {η : ℝ} {l : ℕ}
    (hP₁ : P.IsEquipartition) (hP₃ : P.parts.card ≤ bound η l)
    {s : Finset α} (hs : s ∈ P.parts) :
    (Fintype.card α : ℝ) / (2 * (bound η l : ℝ)) ≤ (s.card : ℝ) := by
  cases isEmpty_or_nonempty α
  · simp [Fintype.card_eq_zero]
  have hpos : 0 < P.parts.card := (Finset.Nonempty.card_pos ⟨_, hs⟩)
  have haux : Fintype.card α < 2 * P.parts.card * (Fintype.card α / P.parts.card) := by
    rw [mul_assoc, two_mul, ← add_lt_add_iff_right (Fintype.card α % P.parts.card),
      add_right_comm, add_assoc, Nat.mod_add_div, add_comm, add_lt_add_iff_right]
    apply (Nat.mod_lt _ hpos).trans_le
    simpa using Nat.mul_le_mul_left P.parts.card ((Nat.one_le_div_iff hpos).2 P.card_parts_le_card)
  calc
    (Fintype.card α : ℝ) / (2 * (bound η l : ℝ))
        ≤ (Fintype.card α : ℝ) / (2 * (P.parts.card : ℝ)) := by gcongr
    _ ≤ ((Fintype.card α / P.parts.card : ℕ) : ℝ) :=
        (div_le_iff₀' (by positivity)).2 <| mod_cast haux.le
    _ ≤ (s.card : ℝ) := mod_cast hP₁.average_le_card_part hs

open Classical in
private lemma h1_core {c ε η η' M δ : ℝ} {l : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hεc : ε ≤ c)
    (hη_eq : η = ε ^ 2 / 128) (hη'_eq : η' = ε / 16)
    (hM_eq : M = (SzemerediRegularity.bound η l : ℝ)) (hM : 0 < M)
    (h4l : 4 / ε ≤ (l : ℝ)) (hl_pos : 1 ≤ l)
    (hδ_eq : δ = (1 - 3 * η) * (1 - 2 * η') * η' ^ 3 * (ε / 4 - η) ^ 3 / (2 * M) ^ 4)
    {V E : Type} (W : Finset V) (A : Finset E) (I : V → E → Prop)
    (hKW : l ≤ W.card)
    (hfour : ∀ L ∈ A, (W.filter (fun z => I z L)).card = 4)
    (hunique : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ∀ L ∈ A, ∀ M ∈ A,
      I x L → I y L → I x M → I y M → L = M)
    (hdense : c * (W.card : ℝ) ^ 2 ≤ A.card) :
    δ * (W.card : ℝ) ^ 4 ≤
      (((W ×ˢ W) ×ˢ (W ×ˢ W)).filter (fun t =>
        (t.1.1 ≠ t.1.2 ∧ ∃ L ∈ A, I t.1.1 L ∧ I t.1.2 L) ∧
        (t.1.1 ≠ t.2.1 ∧ ∃ L ∈ A, I t.1.1 L ∧ I t.2.1 L) ∧
        (t.1.1 ≠ t.2.2 ∧ ∃ L ∈ A, I t.1.1 L ∧ I t.2.2 L) ∧
        (t.1.2 ≠ t.2.1 ∧ ∃ L ∈ A, I t.1.2 L ∧ I t.2.1 L) ∧
        (t.1.2 ≠ t.2.2 ∧ ∃ L ∈ A, I t.1.2 L ∧ I t.2.2 L) ∧
        (t.2.1 ≠ t.2.2 ∧ ∃ L ∈ A, I t.2.1 L ∧ I t.2.2 L))).card := by
  classical
  have hη : 0 < η := by rw [hη_eq]; positivity
  have hη' : 0 < η' := by rw [hη'_eq]; positivity
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have h13η : 0 ≤ 1 - 3 * η := by rw [hη_eq]; linarith
  have h12η' : 0 ≤ 1 - 2 * η' := by rw [hη'_eq]; linarith
  have hgap : 0 ≤ ε / 4 - η := by rw [hη_eq]; linarith
  let α := {x : V // x ∈ W}
  have hcard_α : Fintype.card α = W.card := Fintype.card_coe W
  have hne_α : Nonempty α := by
    rw [← Fintype.card_pos_iff, hcard_α]
    omega
  let G : SimpleGraph α :=
    { Adj := fun u v => u ≠ v ∧ ∃ L ∈ A, I u.1 L ∧ I v.1 L
      symm := ⟨fun _ _ ⟨hne, L, hL, hu, hv⟩ => ⟨hne.symm, L, hL, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  have hl' : l ≤ Fintype.card α := by rw [hcard_α]; exact hKW
  obtain ⟨P, hP₁, hP₂, hP₃, hP₄⟩ := szemeredi_regularity G hη hl'
  have hP' : 4 / ε ≤ (P.parts.card : ℝ) := h4l.trans (Nat.cast_le.2 hP₂)
  have hηle : η ≤ ε / 8 := by rw [hη_eq]; linarith
  have hdiff_lt := reduced_edges_card_lt G P hη hηle hε hP₁ hP₄ hP'
  let H := G.regularityReduced P η (ε / 4)
  have hdiff_A : (G.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ) < (A.card : ℝ) := by
    have hWsq : ε * (Fintype.card α : ℝ) ^ 2 ≤ c * (W.card : ℝ) ^ 2 := by
      rw [hcard_α]
      exact mul_le_mul_of_nonneg_right hεc (sq_nonneg _)
    linarith
  have hexL : ∃ L ∈ A, ∀ u v : α, u ≠ v → I u.1 L → I v.1 L → H.Adj u v := by
    by_contra! hno
    choose fu fv hfne hfu hfv hfnot using hno
    let f : {L // L ∈ A} → Sym2 α := fun L => s(fu L.1 L.2, fv L.1 L.2)
    have hfmem : ∀ L ∈ A.attach, f L ∈ G.edgeFinset \ H.edgeFinset := by
      rintro ⟨L, hL⟩ _
      rw [mem_sdiff, mem_edgeFinset, mem_edgeFinset, mem_edgeSet, mem_edgeSet]
      refine ⟨⟨hfne L hL, L, hL, hfu L hL, hfv L hL⟩, hfnot L hL⟩
    have hfinj : Set.InjOn f (A.attach : Set {L // L ∈ A}) := by
      rintro ⟨L₁, hL₁⟩ _ ⟨L₂, hL₂⟩ _ heq
      dsimp only [f] at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have heqL := hunique (fu L₁ hL₁).1 (fu L₁ hL₁).2 (fv L₁ hL₁).1 (fv L₁ hL₁).2
          (Subtype.coe_ne_coe.2 (hfne L₁ hL₁)) L₁ hL₁ L₂ hL₂ (hfu L₁ hL₁) (hfv L₁ hL₁)
          (h1 ▸ hfu L₂ hL₂) (h2 ▸ hfv L₂ hL₂)
        exact Subtype.ext heqL
      · have heqL := hunique (fu L₁ hL₁).1 (fu L₁ hL₁).2 (fv L₁ hL₁).1 (fv L₁ hL₁).2
          (Subtype.coe_ne_coe.2 (hfne L₁ hL₁)) L₁ hL₁ L₂ hL₂ (hfu L₁ hL₁) (hfv L₁ hL₁)
          (h1 ▸ hfv L₂ hL₂) (h2 ▸ hfu L₂ hL₂)
        exact Subtype.ext heqL
    have hle : A.card ≤ (G.edgeFinset \ H.edgeFinset).card := by
      calc A.card = A.attach.card := card_attach.symm
        _ ≤ (G.edgeFinset \ H.edgeFinset).card := card_le_card_of_injOn f hfmem hfinj
    rw [card_sdiff_of_subset (edgeFinset_mono regularityReduced_le)] at hle
    have hcast : (A.card : ℝ) ≤ (G.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ) := by
      rw [← Nat.cast_sub (card_le_card (edgeFinset_mono regularityReduced_le))]
      exact_mod_cast hle
    linarith
  obtain ⟨L, hLA, hL_adj⟩ := hexL
  let WL : Finset α := univ.filter (fun u => I u.1 L)
  have hWL_card : WL.card = 4 := by
    have hbij : (W.filter (fun z => I z L)).card = WL.card := by
      refine card_bij (fun z hz => ⟨z, (mem_filter.1 hz).1⟩) ?_ ?_ ?_
      · intro z hz
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hz).2⟩
      · intro z₁ _ z₂ _ h
        exact congrArg Subtype.val h
      · intro ⟨z, hzW⟩ hmem
        exact ⟨z, mem_filter.2 ⟨hzW, (mem_filter.1 hmem).2⟩, rfl⟩
    rw [← hbij]
    exact hfour L hLA
  obtain ⟨v₁, v₂, v₃, v₄, h12, h13, h14, h23, h24, h34, hWLeq⟩ := card_eq_four.1 hWL_card
  have hvI : ∀ v, v ∈ ({v₁, v₂, v₃, v₄} : Finset α) → I v.1 L := by
    intro v hv
    rw [← hWLeq] at hv
    exact (mem_filter.1 hv).2
  have hv₁I : I v₁.1 L := hvI v₁ (by simp)
  have hv₂I : I v₂.1 L := hvI v₂ (by simp)
  have hv₃I : I v₃.1 L := hvI v₃ (by simp)
  have hv₄I : I v₄.1 L := hvI v₄ (by simp)
  obtain ⟨P₁, hP₁m, hv₁P⟩ := P.exists_mem (mem_univ v₁)
  obtain ⟨P₂, hP₂m, hv₂P⟩ := P.exists_mem (mem_univ v₂)
  obtain ⟨P₃, hP₃m, hv₃P⟩ := P.exists_mem (mem_univ v₃)
  obtain ⟨P₄, hP₄m, hv₄P⟩ := P.exists_mem (mem_univ v₄)
  have hpair : ∀ {u v : α} {U V' : Finset α},
      u ≠ v → I u.1 L → I v.1 L →
      U ∈ P.parts → u ∈ U → V' ∈ P.parts → v ∈ V' →
      G.IsUniform η U V' ∧ ε / 4 ≤ (G.edgeDensity U V' : ℝ) := by
    intro u v U V' huv huI hvI hUm huU hVm hvV
    obtain ⟨_, A₁, hA₁, B₁, hB₁, huA, hvB, _, huni, hden⟩ := hL_adj u v huv huI hvI
    have hUA : U = A₁ := P.disjoint.elim hUm hA₁ (not_disjoint_iff.2 ⟨u, huU, huA⟩)
    have hVB : V' = B₁ := P.disjoint.elim hVm hB₁ (not_disjoint_iff.2 ⟨v, hvV, hvB⟩)
    subst hUA hVB
    exact ⟨huni, hden⟩
  obtain ⟨u12, d12⟩ := hpair h12 hv₁I hv₂I hP₁m hv₁P hP₂m hv₂P
  obtain ⟨u13, d13⟩ := hpair h13 hv₁I hv₃I hP₁m hv₁P hP₃m hv₃P
  obtain ⟨u14, d14⟩ := hpair h14 hv₁I hv₄I hP₁m hv₁P hP₄m hv₄P
  obtain ⟨u23, d23⟩ := hpair h23 hv₂I hv₃I hP₂m hv₂P hP₃m hv₃P
  obtain ⟨u24, d24⟩ := hpair h24 hv₂I hv₄I hP₂m hv₂P hP₄m hv₄P
  obtain ⟨u34, d34⟩ := hpair h34 hv₃I hv₄I hP₃m hv₃P hP₄m hv₄P
  have hcount := four_clique_counting G hε hε1 hη_eq hη'_eq
    u12 d12 u13 d13 u14 d14 u23 d23 u24 d24 u34 d34
  have hc1 : (Fintype.card α : ℝ) / (2 * M) ≤ (P₁.card : ℝ) := by
    rw [hM_eq]; exact card_part_ge P hP₁ hP₃ hP₁m
  have hc2 : (Fintype.card α : ℝ) / (2 * M) ≤ (P₂.card : ℝ) := by
    rw [hM_eq]; exact card_part_ge P hP₁ hP₃ hP₂m
  have hc3 : (Fintype.card α : ℝ) / (2 * M) ≤ (P₃.card : ℝ) := by
    rw [hM_eq]; exact card_part_ge P hP₁ hP₃ hP₃m
  have hc4 : (Fintype.card α : ℝ) / (2 * M) ≤ (P₄.card : ℝ) := by
    rw [hM_eq]; exact card_part_ge P hP₁ hP₃ hP₄m
  let Q := ((W ×ˢ W) ×ˢ (W ×ˢ W)).filter (fun t =>
    (t.1.1 ≠ t.1.2 ∧ ∃ L ∈ A, I t.1.1 L ∧ I t.1.2 L) ∧
    (t.1.1 ≠ t.2.1 ∧ ∃ L ∈ A, I t.1.1 L ∧ I t.2.1 L) ∧
    (t.1.1 ≠ t.2.2 ∧ ∃ L ∈ A, I t.1.1 L ∧ I t.2.2 L) ∧
    (t.1.2 ≠ t.2.1 ∧ ∃ L ∈ A, I t.1.2 L ∧ I t.2.1 L) ∧
    (t.1.2 ≠ t.2.2 ∧ ∃ L ∈ A, I t.1.2 L ∧ I t.2.2 L) ∧
    (t.2.1 ≠ t.2.2 ∧ ∃ L ∈ A, I t.2.1 L ∧ I t.2.2 L))
  let Q4 := ((P₁ ×ˢ P₂) ×ˢ (P₃ ×ˢ P₄)).filter fun t =>
    G.Adj t.1.1 t.1.2 ∧ G.Adj t.1.1 t.2.1 ∧ G.Adj t.1.1 t.2.2 ∧
    G.Adj t.1.2 t.2.1 ∧ G.Adj t.1.2 t.2.2 ∧ G.Adj t.2.1 t.2.2
  have hQ4_le_Q : Q4.card ≤ Q.card := by
    refine card_le_card_of_injOn (fun ((a, b), (c, d)) => ((a.1, b.1), (c.1, d.1))) ?_ ?_
    · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ hmem
      simp only [Q4, mem_coe, mem_filter] at hmem
      obtain ⟨_, h1, h2, h3, h4, h5, h6⟩ := hmem
      simp only [Q, mem_coe, mem_filter, mem_product]
      refine ⟨⟨⟨a.2, b.2⟩, ⟨c.2, d.2⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact ⟨Subtype.coe_ne_coe.2 h1.1, h1.2⟩
      · exact ⟨Subtype.coe_ne_coe.2 h2.1, h2.2⟩
      · exact ⟨Subtype.coe_ne_coe.2 h3.1, h3.2⟩
      · exact ⟨Subtype.coe_ne_coe.2 h4.1, h4.2⟩
      · exact ⟨Subtype.coe_ne_coe.2 h5.1, h5.2⟩
      · exact ⟨Subtype.coe_ne_coe.2 h6.1, h6.2⟩
    · rintro ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩ _ ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩
      ext <;> assumption
  have hconst_pos : 0 ≤ (1 - 3 * η) * (1 - 2 * η') * η' ^ 3 * (ε / 4 - η) ^ 3 := by positivity
  have hdiv_nonneg : 0 ≤ (Fintype.card α : ℝ) / (2 * M) := by positivity
  have h12 : ((Fintype.card α : ℝ) / (2 * M)) * ((Fintype.card α : ℝ) / (2 * M)) ≤
      (P₁.card : ℝ) * (P₂.card : ℝ) :=
    mul_le_mul hc1 hc2 hdiv_nonneg (Nat.cast_nonneg _)
  have h34 : ((Fintype.card α : ℝ) / (2 * M)) * ((Fintype.card α : ℝ) / (2 * M)) ≤
      (P₃.card : ℝ) * (P₄.card : ℝ) :=
    mul_le_mul hc3 hc4 hdiv_nonneg (Nat.cast_nonneg _)
  have hprod : ((Fintype.card α : ℝ) / (2 * M)) ^ 4 ≤
      (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) * (P₄.card : ℝ) := by
    have h1234 := mul_le_mul h12 h34 (mul_nonneg hdiv_nonneg hdiv_nonneg)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    linarith [show ((Fintype.card α : ℝ) / (2 * M)) ^ 4 =
      (((Fintype.card α : ℝ) / (2 * M)) * ((Fintype.card α : ℝ) / (2 * M))) *
      (((Fintype.card α : ℝ) / (2 * M)) * ((Fintype.card α : ℝ) / (2 * M))) by ring,
      show (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) * (P₄.card : ℝ) =
      ((P₁.card : ℝ) * (P₂.card : ℝ)) * ((P₃.card : ℝ) * (P₄.card : ℝ)) by ring]
  calc
    δ * (W.card : ℝ) ^ 4
        = ((1 - 3 * η) * (1 - 2 * η') * η' ^ 3 * (ε / 4 - η) ^ 3) *
            (((Fintype.card α : ℝ) / (2 * M)) ^ 4) := by
          rw [hcard_α, hδ_eq]
          ring
    _ ≤ ((1 - 3 * η) * (1 - 2 * η') * η' ^ 3 * (ε / 4 - η) ^ 3) *
          ((P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) * (P₄.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hprod hconst_pos
    _ = (1 - 3 * η) * (1 - 2 * η') * η' ^ 3 * (ε / 4 - η) ^ 3 *
          (P₁.card : ℝ) * (P₂.card : ℝ) * (P₃.card : ℝ) * (P₄.card : ℝ) := by ring
    _ ≤ (Q4.card : ℝ) := hcount
    _ ≤ (Q.card : ℝ) := by exact_mod_cast hQ4_le_Q

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R3_H2_R2_H1_R1.H1 := by
  intro c hc
  let ε : ℝ := min c 1
  have hε : 0 < ε := lt_min hc zero_lt_one
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hεc : ε ≤ c := min_le_left _ _
  let η : ℝ := ε ^ 2 / 128
  let η' : ℝ := ε / 16
  let l : ℕ := ⌈4 / ε⌉₊
  let M : ℝ := (SzemerediRegularity.bound η l : ℝ)
  have hη : 0 < η := by positivity
  have hη' : 0 < η' := by positivity
  have hM : 0 < M := Nat.cast_pos.2 (SzemerediRegularity.bound_pos _ _)
  have hε2 : ε ^ 2 ≤ ε := by nlinarith
  have h13η : 0 < 1 - 3 * η := by dsimp [η]; linarith
  have h12η' : 0 < 1 - 2 * η' := by dsimp [η']; linarith
  have hgap : 0 < ε / 4 - η := by dsimp [η]; linarith
  let δ : ℝ := (1 - 3 * η) * (1 - 2 * η') * η' ^ 3 * (ε / 4 - η) ^ 3 / (2 * M) ^ 4
  have hδ : 0 < δ := by positivity
  have h4l : 4 / ε ≤ (l : ℝ) := Nat.le_ceil (4 / ε)
  have hl_pos : 1 ≤ l := by
    exact_mod_cast (show (1 : ℝ) ≤ (l : ℝ) by
      have h4 : (4 : ℝ) ≤ 4 / ε := (le_div_iff₀ hε).2 (by linarith)
      linarith)
  refine ⟨δ, hδ, l, ?_⟩
  intro V E W A I hKW hfour hunique hdense
  exact h1_core hε hε1 hεc rfl rfl rfl hM h4l hl_pos rfl W A I hKW hfour hunique hdense
