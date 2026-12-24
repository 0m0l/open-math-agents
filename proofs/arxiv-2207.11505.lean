import OMAStatements.S_arxiv_2207_11505

open OMA.S_arxiv_2207_11505

private def q1 (p q : ℝ × ℝ) : Prop := p.1 < q.1 ∧ p.2 < q.2

theorem OMA.solution : type_of% @OMA.S_arxiv_2207_11505.main := by
  classical
  intro P k z2
  constructor
  · rintro ⟨z9, z4⟩ S hSP hinc
    let z5 (p : S) := z9 ⟨p.val, hSP p.property⟩
    have z10 : Function.Injective z5 := by
      intro p q he
      by_contra hne
      have z12 : p.val ≠ q.val := fun h => hne (Subtype.ext h)
      have hx := (z2 p (hSP p.property) q (hSP q.property) z12).1
      rcases lt_or_gt_of_ne hx with h | h
      · exact (hinc p p.property q q.property h).not_gt (z4 _ _ he h)
      · exact (hinc q q.property p p.property h).not_gt (z4 _ _ he.symm h)
    simpa using Fintype.card_le_of_injective z5 z10
  · intro z8
    let Sizes (p : ℝ × ℝ) : Set ℕ :=
      {s | ∃ S : Finset (ℝ × ℝ), S ⊆ P ∧ Increasing S ∧ (∀ q ∈ S, q1 q p) ∧ S.card = s}
    let z0 (p : ℝ × ℝ) := sSup (Sizes p)
    have z1 (p : ℝ × ℝ) : BddAbove (Sizes p) := by
      refine ⟨P.card, ?_⟩
      rintro s ⟨S, hSP, _, _, rfl⟩
      exact Finset.card_le_card hSP
    have z11 (p : ℝ × ℝ) : z0 p ∈ Sizes p := by
      exact Nat.sSup_mem ⟨0, ∅, by simp, by simp [Increasing], by simp, rfl⟩ (z1 p)
    have z3 (p : ℝ × ℝ) (hp : p ∈ P) :
        ∃ S : Finset (ℝ × ℝ), S ⊆ P ∧ Increasing S ∧
          (∀ q ∈ S, q = p ∨ q1 q p) ∧ S.card = z0 p + 1 := by
      obtain ⟨S, hSP, hinc, hbelow, hcard⟩ := z11 p
      have z13 : p ∉ S := fun h => (hbelow p h).1.false
      refine ⟨insert p S, Finset.insert_subset hp hSP, ?_, ?_, ?_⟩
      · intro a ha b hb z7
        obtain ha | ha := Finset.mem_insert.mp ha
        · subst a
          obtain hb | hb := Finset.mem_insert.mp hb
          · subst b
            exact (lt_irrefl _ z7).elim
          · exact ((hbelow b hb).1.asymm z7).elim
        · obtain hb | hb := Finset.mem_insert.mp hb
          · subst b
            exact (hbelow a ha).2
          · exact hinc a ha b hb z7
      · intro q hq
        exact (Finset.mem_insert.mp hq).imp id (hbelow q)
      · rw [Finset.card_insert_of_notMem z13, hcard]
    have z6 (p : P) : z0 p.val < k := by
      obtain ⟨S, hSP, hinc, _, hcard⟩ := z3 p.val p.property
      have h := z8 S hSP hinc
      omega
    have z14 (p q : P) (h : q1 p.val q.val) : z0 p.val < z0 q.val := by
      obtain ⟨S, hSP, hinc, hs, hcard⟩ := z3 p.val p.property
      have z16 : z0 p.val + 1 ∈ Sizes q.val := by
        refine ⟨S, hSP, hinc, ?_, hcard⟩
        intro a ha
        rcases hs a ha with rfl | ha
        · exact h
        · exact ⟨ha.1.trans h.1, ha.2.trans h.2⟩
      have z15 := le_csSup (z1 q.val) z16
      exact z15
    refine ⟨fun p => ⟨z0 p.val, z6 p⟩, ?_⟩
    intro p q he hx
    have hn : p.val ≠ q.val := fun h => (lt_irrefl _ (h ▸ hx))
    have hy := (z2 _ p.property _ q.property hn).2
    rcases lt_or_gt_of_ne hy with h | h
    · exact ((z14 p q ⟨hx, h⟩).ne (congrArg Fin.val he)).elim
    · exact h
