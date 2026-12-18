import OMAStatements.S_mo_179005
import Mathlib

theorem wd179005 {G H : Type*} [Group G] [Group H] (A : OMA.S_mo_179005.Alphabet G) (SB : Set H)
    (x y : G) :
    OMA.S_mo_179005.wd ((fun g : G => (g, (1:H))) '' A.letters ∪ (fun h : H => ((1:G), h)) '' SB)
      (x, 1) (y, 1) = OMA.S_mo_179005.wd A.letters x y := by
  unfold OMA.S_mo_179005.wd
  have hq : ((x, (1:H))⁻¹ * (y, 1) : G × H) = (x⁻¹ * y, 1) := by ext <;> simp
  rw [hq]
  have neA : {n | ∃ w : List G, (∀ a ∈ w, a ∈ A.letters) ∧ w.prod = x⁻¹ * y ∧ w.length = n}.Nonempty := by
    obtain ⟨w, hw, hp⟩ := A.generates (x⁻¹ * y)
    exact ⟨_, w, hw, hp, rfl⟩
  have mapw : ∀ w : List G, (∀ a ∈ w, a ∈ A.letters) → w.prod = x⁻¹ * y →
      ∃ w' : List (G × H), (∀ a ∈ w', a ∈ (fun g : G => (g, (1:H))) '' A.letters ∪
        (fun h : H => ((1:G), h)) '' SB) ∧ w'.prod = (x⁻¹ * y, 1) ∧ w'.length = w.length := by
    intro w hw hp
    refine ⟨w.map (MonoidHom.inl G H), ?_, ?_, by simp⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      exact Or.inl ⟨b, hw b hb, rfl⟩
    · rw [← map_list_prod, hp]; rfl
  apply le_antisymm
  · obtain ⟨w, hw, hp, hl⟩ := Nat.sInf_mem neA
    obtain ⟨w', h1, h2, h3⟩ := mapw w hw hp
    exact Nat.sInf_le ⟨w', h1, h2, h3.trans hl⟩
  · obtain ⟨n, w, hw, hp, hl⟩ := neA
    obtain ⟨w', h1, h2, h3⟩ := mapw w hw hp
    obtain ⟨v, hv, hvp, hvl⟩ := Nat.sInf_mem (⟨_, w', h1, h2, rfl⟩ :
      {n | ∃ w : List (G × H), (∀ a ∈ w, a ∈ (fun g : G => (g, (1:H))) '' A.letters ∪
        (fun h : H => ((1:G), h)) '' SB) ∧ w.prod = (x⁻¹ * y, 1) ∧ w.length = n}.Nonempty)
    rw [← hvl]
    apply Nat.sInf_le
    refine ⟨v.map (MonoidHom.fst G H), ?_, ?_, by simp⟩
    · intro a ha
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
      rcases hv b hb with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
      · exact hc
      · exact A.unit
    · rw [← map_list_prod, hvp]; rfl

theorem OMA.solution : type_of% @OMA.S_mo_179005.main := by
  intro G H _ _ A B hA
  refine ⟨{ letters := (fun g : G => (g, (1:H))) '' A.letters ∪ (fun h : H => ((1:G), h)) '' B.letters
            finite := (A.finite.image _).union (B.finite.image _)
            unit := Or.inl ⟨1, A.unit, rfl⟩
            inverse := ?_
            generates := ?_ }, rfl, ?_⟩
  · rintro _ (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a⁻¹, A.inverse a ha, by simp⟩
    · exact Or.inr ⟨b⁻¹, B.inverse b hb, by simp⟩
  · rintro ⟨g, h⟩
    obtain ⟨wa, hwa, hpa⟩ := A.generates g
    obtain ⟨wb, hwb, hpb⟩ := B.generates h
    refine ⟨wa.map (MonoidHom.inl G H) ++ wb.map (MonoidHom.inr G H), ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact Or.inl ⟨b, hwa b hb, rfl⟩
      · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
        exact Or.inr ⟨b, hwb b hb, rfl⟩
    · rw [List.prod_append, ← map_list_prod, ← map_list_prod, hpa, hpb]
      ext <;> simp
  · rintro ⟨f, C, hC, hf⟩
    apply hA
    refine ⟨fun g => f (g, 1), C, hC, fun x y => ?_⟩
    have := hf (x, 1) (y, 1)
    simp only at this
    rw [wd179005] at this
    exact this
