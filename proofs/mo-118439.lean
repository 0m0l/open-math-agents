import OMAStatements.S_mo_118439
import Mathlib

theorem Hcl {α β : Type} [Finite α] [Finite β] {G : SimpleGraph α} {H : SimpleGraph β}
    (f : G →g H) : G.cliqueNum ≤ H.cliqueNum := by
  classical
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have hinj : Set.InjOn f s := by
    intro x hx y hy hxy
    by_contra hne
    have := f.map_adj (hs.isClique hx hy hne)
    rw [hxy] at this
    exact H.irrefl this
  have hc : H.IsClique ((s.image f : Finset β) : Set β) := by
    intro x hx y hy hne
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hab : a ≠ b := by rintro rfl; exact hne rfl
    exact f.map_adj (hs.isClique ha hb hab)
  have := hc.card_le_cliqueNum
  rw [Finset.card_image_of_injOn hinj, hs.card_eq] at this
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_118439.main := by
  classical
  let P : {V : Type} → [Fintype V] → SimpleGraph V → Prop := fun {V} _ G =>
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W),
      Nonempty (G ≃g H.comap (Prod.fst : W × Bool → W))
  refine ⟨fun {V} _ G => if P G then 1 + (G.cliqueNum : ℚ) else 0, ?_, ?_, ?_⟩
  · intro V W _ _ G H e
    beta_reduce
    have h1 : G.cliqueNum = H.cliqueNum :=
      le_antisymm (Hcl e.toHom) (Hcl e.symm.toHom)
    have h2 : P G ↔ P H := by
      constructor
      · rintro ⟨W', i, H', ⟨e'⟩⟩; exact ⟨W', i, H', ⟨e.symm.trans e'⟩⟩
      · rintro ⟨W', i, H', ⟨e'⟩⟩; exact ⟨W', i, H', ⟨e.trans e'⟩⟩
    by_cases hp : P G
    · rw [if_pos hp, if_pos (h2.mp hp), h1]
    · rw [if_neg hp, if_neg (mt h2.mpr hp)]
  · intro V _ G
    have hp : P (G.comap (Prod.fst : V × Bool → V)) := ⟨V, inferInstance, G, ⟨SimpleGraph.Iso.refl⟩⟩
    show (if P (G.comap (Prod.fst : V × Bool → V)) then
      1 + ((G.comap (Prod.fst : V × Bool → V)).cliqueNum : ℚ) else 0) = 1 + (G.cliqueNum : ℚ)
    rw [if_pos hp]
    have f1 : G.comap (Prod.fst : V × Bool → V) →g G := ⟨Prod.fst, fun h => h⟩
    have f2 : G →g G.comap (Prod.fst : V × Bool → V) := ⟨fun v => (v, false), fun h => h⟩
    rw [le_antisymm (Hcl f1) (Hcl f2)]
  · intro V _ _ G ⟨u, v, huv⟩
    have hnn : ∀ (U : Type) [Fintype U] (K : SimpleGraph U),
        0 ≤ (if P K then 1 + (K.cliqueNum : ℚ) else 0) := by
      intro U _ K
      split_ifs <;> positivity
    have hsum : (∑ w : V, (if P (G.induce {x | x ≠ w}) then
        1 + ((G.induce {x | x ≠ w}).cliqueNum : ℚ) else 0)) ≠ 0 := by
      apply ne_of_gt
      apply Finset.sum_pos' (fun i _ => hnn _ _)
      rcases (hnn _ (G.induce {x | x ≠ u})).lt_or_eq with hu | hu
      · exact ⟨u, Finset.mem_univ _, hu⟩
      rcases (hnn _ (G.induce {x | x ≠ v})).lt_or_eq with hv | hv
      · exact ⟨v, Finset.mem_univ _, hv⟩
      exact absurd (hu.symm.trans hv) huv
    refine ⟨hsum, ?_⟩
    by_cases hp : P G
    · exfalso
      obtain ⟨W, i, H, ⟨e⟩⟩ := hp
      have hc : Fintype.card V = 2 * Fintype.card W := by
        rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, Fintype.card_bool]; ring
      have hz : ∀ w : V, ¬ P (G.induce {x | x ≠ w}) := by
        rintro w ⟨W', i', H', ⟨e'⟩⟩
        have h1 := Fintype.card_congr e'.toEquiv
        rw [Fintype.card_prod, Fintype.card_bool] at h1
        have h2 : Fintype.card ({x | x ≠ w} : Set V) + 1 = Fintype.card V := by
          rw [← Set.toFinset_card]
          simp only [Set.toFinset_setOf, Finset.filter_ne', Finset.mem_univ, Finset.card_erase_of_mem,
            Finset.card_univ]
          have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨w⟩
          omega
        omega
      apply huv
      show (if P (G.induce {x | x ≠ u}) then _ else _) = (if P (G.induce {x | x ≠ v}) then _ else _)
      rw [if_neg (hz u), if_neg (hz v)]
    · show (if P G then _ else _) / _ = _
      rw [if_neg hp, zero_div]
