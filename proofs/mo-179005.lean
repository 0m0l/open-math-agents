import OMAStatements.S_mo_179005

-- Problem: Finitely generated groups non-embeddable into $L_1(0,1)$
-- Upstream: formal-conjectures statements/mo-179005.lean:0 (declaration OMA.S_mo_179005.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.S_mo_179005

lemma wd_le {G : Type*} [Group G] (S : Set G) (x y : G) (w : List G) (hw : ∀ a ∈ w, a ∈ S)
    (hp : w.prod = x⁻¹ * y) : wd S x y ≤ w.length :=
  Nat.sInf_le ⟨w, hw, hp, rfl⟩

lemma wd_spec {G : Type*} [Group G] (A : Alphabet G) (x y : G) :
    ∃ w : List G, (∀ a ∈ w, a ∈ A.letters) ∧ w.prod = x⁻¹ * y ∧ w.length = wd A.letters x y := by
  have hne : {n | ∃ w : List G, (∀ a ∈ w, a ∈ A.letters) ∧ w.prod = x⁻¹ * y ∧ w.length = n}.Nonempty := by
    obtain ⟨w, hw, hp⟩ := A.generates (x⁻¹ * y)
    exact ⟨w.length, w, hw, hp, rfl⟩
  exact Nat.sInf_mem hne

theorem solution_aux : type_of% @OMA.S_mo_179005.main := by
  intro G H _ _ A B hA
  let L : Set (G × H) := (fun g : G => (g,(1:H))) '' A.letters ∪ (fun h : H => ((1:G),h)) '' B.letters
  have hfin : L.Finite := (A.finite.image _).union (B.finite.image _)
  have hunit : (1 : G × H) ∈ L := Or.inl ⟨1, A.unit, rfl⟩
  have hinv : ∀ g ∈ L, g⁻¹ ∈ L := by
    rintro g (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩)
    · exact Or.inl ⟨a⁻¹, A.inverse a ha, by simp⟩
    · exact Or.inr ⟨b⁻¹, B.inverse b hb, by simp⟩
  have hgen : ∀ g : G × H, ∃ w : List (G × H), (∀ a ∈ w, a ∈ L) ∧ w.prod = g := by
    rintro ⟨g, h⟩
    obtain ⟨u, hu, hpu⟩ := A.generates g
    obtain ⟨v, hv, hpv⟩ := B.generates h
    refine ⟨u.map (MonoidHom.inl G H) ++ v.map (MonoidHom.inr G H), ?_, ?_⟩
    · intro a ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
        exact Or.inl ⟨c, hu c hc, rfl⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
        exact Or.inr ⟨c, hv c hc, rfl⟩
    · rw [List.prod_append, ← map_list_prod, ← map_list_prod, hpu, hpv]
      simp
  let P : Alphabet (G × H) := ⟨L, hfin, hunit, hinv, hgen⟩
  refine ⟨P, rfl, ?_⟩
  rintro ⟨f, C, hC, hf⟩
  apply hA
  have key : ∀ x y : G, wd P.letters (x, 1) (y, 1) = wd A.letters x y := by
    intro x y
    apply le_antisymm
    · obtain ⟨w, hw, hp, hl⟩ := wd_spec A x y
      rw [← hl]
      have := wd_le P.letters (x, 1) (y, 1) (w.map (MonoidHom.inl G H)) ?_ ?_
      · simpa using this
      · intro a ha
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
        exact Or.inl ⟨c, hw c hc, rfl⟩
      · rw [← map_list_prod, hp]
        simp
    · obtain ⟨w, hw, hp, hl⟩ := wd_spec P (x, 1) (y, 1)
      rw [← hl]
      have := wd_le A.letters x y (w.map (MonoidHom.fst G H)) ?_ ?_
      · simpa using this
      · intro a ha
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
        rcases hw c hc with ⟨g, hg, rfl⟩ | ⟨h, hh, rfl⟩
        · exact hg
        · exact A.unit
      · rw [← map_list_prod, hp]
        simp
  refine ⟨fun g => f (g, 1), C, hC, fun x y => ?_⟩
  have := hf (x, 1) (y, 1)
  rw [key] at this
  exact this

end OMA.S_mo_179005

theorem OMA.solution : type_of% @OMA.S_mo_179005.main := by
  exact OMA.S_mo_179005.solution_aux
