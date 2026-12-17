import OMAReductions.R_Erdos644_erdos_644_parts_i_R1_H2_R1

/-! A seven-edge obstruction for the local-to-global transversal bound.
Credit: @acse-bq23. -/

open Finset

private lemma pair_cover {V : Type*} [DecidableEq V] {F : Finset (Finset V)}
    (hne : F.Nonempty) (h : (F : Set (Finset V)).HasFiniteTransversal 2) :
    ∃ x y : V, ∀ e ∈ F, x ∈ e ∨ y ∈ e := by
  obtain ⟨S, hS, hits⟩ := h
  obtain ⟨e, he⟩ := hne
  obtain ⟨x, hx, _⟩ := hits e he
  let : Nonempty V := ⟨x⟩
  have hs : (S.erase x).card ≤ 1 := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := card_le_one_iff_subset_singleton.mp hs
  refine ⟨x, y, fun f hf => ?_⟩
  obtain ⟨z, hz, hzf⟩ := hits f hf
  by_cases hzx : z = x
  · exact Or.inl (hzx ▸ hzf)
  · have hzy := mem_singleton.mp (hy (mem_erase.mpr ⟨hzx, hz⟩))
    exact Or.inr (hzy ▸ hzf)

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R1.H2 := by
  classical
  intro V _ G q d seven neighborhoods
  by_contra bad
  have miss (S : Finset V) (small : S.card ≤ 3*(q+d)) :
      ∃ e ∈ G, ∀ x ∈ S, x ∉ e := by
    by_contra! h
    exact bad ⟨S, small, fun e he => h e he⟩
  have localCover (e : Finset V) (he : e ∈ G) :
      ∃ S : Finset V, S.card ≤ d ∧ ∀ f ∈ G, (∀ x ∈ S, x ∉ f) → (e ∩ f).card ≤ q := by
    obtain ⟨S, hs, hits⟩ := neighborhoods e he
    refine ⟨S, hs, fun f hf away => ?_⟩
    by_contra! large
    obtain ⟨x, hx, hxf⟩ := hits f ⟨hf, large⟩
    exact away x hx hxf
  obtain ⟨A, ha, _⟩ := miss ∅ (by simp)
  obtain ⟨SA, hsa, coverA⟩ := localCover A ha
  obtain ⟨B, hb, bmiss⟩ := miss SA (by omega)
  have ab := coverA B hb bmiss
  obtain ⟨SB, hsb, coverB⟩ := localCover B hb
  obtain ⟨C, hc, cmiss⟩ := miss ((SA ∪ SB) ∪ (A ∩ B)) (by
    have := card_union_le SA SB
    have := card_union_le (SA ∪ SB) (A ∩ B)
    omega)
  have ac := coverA C hc (fun x hx => cmiss x (by simp [hx]))
  have bc := coverB C hc (fun x hx => cmiss x (by simp [hx]))
  obtain ⟨SC, hsc, coverC⟩ := localCover C hc
  let zones := ((A ∩ B) ∪ (A ∩ C)) ∪ (B ∩ C)
  obtain ⟨D, hd, dmiss⟩ := miss (((SA ∪ SB) ∪ SC) ∪ zones) (by
    have := card_union_le SA SB
    have := card_union_le (SA ∪ SB) SC
    have := card_union_le (A ∩ B) (A ∩ C)
    have := card_union_le ((A ∩ B) ∪ (A ∩ C)) (B ∩ C)
    have := card_union_le ((SA ∪ SB) ∪ SC) zones
    dsimp [zones] at *
    omega)
  have ad := coverA D hd (fun x hx => dmiss x (by simp [hx]))
  have bd := coverB D hd (fun x hx => dmiss x (by simp [hx]))
  have cd := coverC D hd (fun x hx => dmiss x (by simp [hx]))
  -- A two-point cover of the first four edges must realize one of three pairings.
  obtain ⟨E, he, em⟩ := miss ((A ∩ B) ∪ (C ∩ D)) (by
    have := card_union_le (A ∩ B) (C ∩ D); omega)
  obtain ⟨F, hf, fm⟩ := miss ((A ∩ C) ∪ (B ∩ D)) (by
    have := card_union_le (A ∩ C) (B ∩ D); omega)
  obtain ⟨J, hj, jm⟩ := miss ((A ∩ D) ∪ (B ∩ C)) (by
    have := card_union_le (A ∩ D) (B ∩ C); omega)
  let family : Finset (Finset V) := {A, B, C, D, E, F, J}
  have sub : family ⊆ G := by
    intro e he'
    simp only [family, mem_insert, mem_singleton] at he'
    rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have size : family.card ≤ 7 := by
    dsimp [family]
    grw [card_insert_le, card_insert_le, card_insert_le, card_insert_le, card_insert_le,
      card_insert_le, card_singleton]
  obtain ⟨x, y, hits⟩ := pair_cover (show family.Nonempty from ⟨A, by simp [family]⟩)
    (seven family sub size)
  have forbidden (z : V) :
      (¬ (z ∈ A ∧ z ∈ B ∧ z ∈ C)) ∧
      (¬ (((z ∈ A ∧ z ∈ B) ∨ (z ∈ A ∧ z ∈ C) ∨ (z ∈ B ∧ z ∈ C)) ∧ z ∈ D)) ∧
      (¬ (((z ∈ A ∧ z ∈ B) ∨ (z ∈ C ∧ z ∈ D)) ∧ z ∈ E)) ∧
      (¬ (((z ∈ A ∧ z ∈ C) ∨ (z ∈ B ∧ z ∈ D)) ∧ z ∈ F)) ∧
      (¬ (((z ∈ A ∧ z ∈ D) ∨ (z ∈ B ∧ z ∈ C)) ∧ z ∈ J)) := by
    specialize cmiss z
    specialize dmiss z
    specialize em z
    specialize fm z
    specialize jm z
    simp only [zones, mem_union, mem_inter] at cmiss dmiss em fm jm
    clear * - cmiss dmiss em fm jm
    grind only
  have hx := forbidden x
  have hy := forbidden y
  have allhits : (x ∈ A ∨ y ∈ A) ∧ (x ∈ B ∨ y ∈ B) ∧ (x ∈ C ∨ y ∈ C) ∧
      (x ∈ D ∨ y ∈ D) ∧ (x ∈ E ∨ y ∈ E) ∧ (x ∈ F ∨ y ∈ F) ∧ (x ∈ J ∨ y ∈ J) := by
    repeat' apply And.intro
    all_goals apply hits <;> simp [family]
  clear * - hx hy allhits
  grind only
