import FormalConjectures.ErdosProblems.«156»

/-! Simplified greedy Sidon lower bound via a single inductive invariant and two-set cover. -/

open Finset Filter

private lemma sidonInv (k : ℕ) :
    let P := (greedySidon.aux k).1.1
    let g := (greedySidon.aux k).2
    1 ∈ P ∧ g ∈ P ∧ (∀ y ∈ P, y ≤ g) ∧ k + 1 ≤ g ∧
      (∀ x, 1 ≤ x → x ≤ g → x ∉ P → ¬ IsSidon (↑(P.filter (· ≤ x)) ∪ {x} : Set ℕ)) := by
  induction k with
  | zero =>
    refine ⟨by simp [greedySidon.aux], by simp [greedySidon.aux], ?_, le_rfl, ?_⟩
    · intro y hy; simp [greedySidon.aux] at hy ⊢; omega
    · intro x hx1 hxg hxP; dsimp only [greedySidon.aux] at hxP hxg; simp at hxP; omega
  | succ k ih =>
    obtain ⟨h1, hg, hle, hk, hskip⟩ := ih
    set A := (greedySidon.aux k).1
    set g := (greedySidon.aux k).2
    have hne : A.1.Nonempty := ⟨1, h1⟩
    have hmax : A.1.max' hne = g := le_antisymm (max'_le _ _ _ hle) (le_max' _ _ hg)
    dsimp only [greedySidon.aux]
    rw [dif_pos hne]
    set s' := greedySidon.go A.1 A.2 (A.1.max' hne + 1)
    have hs1 : g + 1 ≤ s'.1 := by simpa [hmax] using s'.2.1
    refine ⟨mem_union_left _ h1, mem_union_right _ (mem_singleton_self _), ?_, by omega, ?_⟩
    · intro y hy
      rcases mem_union.mp hy with hy | hy
      · exact (hle y hy).trans (by omega)
      · rw [mem_singleton.mp hy]
    · intro x hx1 hxs hxU hs
      rw [mem_union, mem_singleton, not_or] at hxU
      by_cases hxg : x ≤ g
      · refine hskip x hx1 hxg hxU.1 (Set.IsSidon.subset hs (Set.union_subset_union ?_ Set.Subset.rfl))
        intro y hy
        simp only [mem_coe, mem_filter] at hy ⊢
        exact ⟨mem_union_left _ hy.1, hy.2⟩
      · have hlt : x < s'.1 := lt_of_le_of_ne hxs hxU.2
        have hfind : ¬ IsSidon (↑(A.1 ∪ {x}) : Set ℕ) := by
          dsimp only [s', greedySidon.go] at hlt ⊢
          rw [dif_pos hne] at hlt
          intro hsid
          exact Nat.find_min _ hlt ⟨by omega, hxU.1, hsid⟩
        refine hfind (Set.IsSidon.subset hs ?_)
        rw [coe_union, coe_singleton]
        refine Set.union_subset_union (fun y hy => ?_) Set.Subset.rfl
        simp only [mem_coe, mem_filter] at hy ⊢
        exact ⟨mem_union_left _ hy, (hle y hy).trans (by omega)⟩

theorem OMA.solution : type_of% @Erdos156.erdos_156.variants.greedy_lower_bound := by
  refine Asymptotics.isBigO_iff.mpr ⟨2, (eventually_ge_atTop 1).mono fun N hN => ?_⟩
  obtain ⟨h1, _, _, hNle, hskip⟩ := sidonInv N
  let A := greedySidonBelow N
  have hm : 1 ≤ A.card := card_pos.2 ⟨1, mem_filter.2 ⟨h1, hN⟩⟩
  have hcover : Icc 1 N ⊆
      (A ×ˢ A).image (fun z => (z.1 + z.2) / 2) ∪
      (A ×ˢ (A ×ˢ A)).image (fun z => z.2.1 + z.2.2 - z.1) := by
    intro x hx
    obtain ⟨hx1, hxN⟩ := mem_Icc.mp hx
    by_cases hxA : x ∈ A
    · exact mem_union_left _ (mem_image.2 ⟨(x, x), mem_product.2 ⟨hxA, hxA⟩, by dsimp; omega⟩)
    · have hxP : x ∉ (greedySidon.aux N).1.1 := fun h => hxA (mem_filter.2 ⟨h, hxN⟩)
      by_contra hnot
      simp only [mem_union, mem_image, mem_product, not_or, not_exists, not_and] at hnot
      refine hskip x hx1 (by omega) hxP (Set.IsSidon.subset
        ((Set.IsSidon.insert (Erdos156.greedySidonSet_isSidon N)).2 (Or.inr fun a ha b hb =>
          ⟨fun hab => hnot.1 (a, b) ⟨ha, hb⟩ (by change x + x = a + b at hab; dsimp; rw [← hab]; omega),
           fun c hc hab => hnot.2 (a, b, c) ⟨ha, hb, hc⟩ (by change x + a = b + c at hab; dsimp; rw [← hab]; omega)⟩))
        fun y hy => ?_)
      rcases hy with hy | rfl
      · simp only [mem_coe, mem_filter] at hy
        exact Or.inl (mem_filter.2 ⟨hy.1, hy.2.trans hxN⟩)
      · exact Or.inr rfl
  have hcard : N ≤ A.card * A.card + A.card * (A.card * A.card) := by
    calc N = (Icc 1 N).card := by simp [Nat.card_Icc]
      _ ≤ ((A ×ˢ A).image (fun z => (z.1 + z.2) / 2) ∪
            (A ×ˢ (A ×ˢ A)).image (fun z => z.2.1 + z.2.2 - z.1)).card := card_le_card hcover
      _ ≤ _ := (card_union_le _ _).trans (Nat.add_le_add
            (card_image_le.trans_eq (card_product _ _))
            (card_image_le.trans_eq (by rw [card_product, card_product])))
  have hpow : (N : ℝ) ≤ (2 * (A.card : ℝ)) ^ 3 := by
    exact_mod_cast (show N ≤ (2 * A.card) ^ 3 by nlinarith)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (N : ℝ) ^ (1 / 3 : ℝ)
      ≤ ((2 * (A.card : ℝ)) ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    _ = 2 * (A.card : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
