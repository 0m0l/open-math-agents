import OMAReductions.R_Green2_green_2_R2

-- Step Green2.green_2.R2.H1: hypothesis H1 of reduction Green2.green_2.R2
-- Credit: @Cameron-Lyons
-- Reduction Green2.green_2.R2 is by @yuka30240.
-- Idea: for b = max X the set of a in X with a = b or a + b in Y injects into Y in [b, 2b),
-- which has at most as many points as Y has doubling exits (telescoping along doublings).
-- Remove b together with these points and induct.

open Finset

lemma OMA.key (Y : Finset ℤ) (n : ℕ) : ∀ b : ℤ, 0 < b → (∀ y ∈ Y, y < b + n) →
    (Y.filter (fun y => b ≤ y ∧ y < 2 * b)).card ≤
      (Y.filter (fun z => z + z ∉ Y ∧ b ≤ z)).card := by
  induction n with
  | zero =>
    intro b _ h
    have : Y.filter (fun y => b ≤ y ∧ y < 2 * b) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro y hy
      have := h y hy
      simp only [Nat.cast_zero] at this
      omega
    rw [this]
    simp
  | succ n ih =>
    intro b hb h
    have h2 := ih (2 * b) (by omega) (fun y hy => by
      have := h y hy
      push_cast at this
      omega)
    set W := Y.filter (fun y => b ≤ y ∧ y < 2 * b) with hW
    have hsplit := card_filter_add_card_filter_not (s := W) (fun z => z + z ∉ Y)
    have h1 : (W.filter (fun z => ¬ (z + z ∉ Y))).card ≤
        (Y.filter (fun y => 2 * b ≤ y ∧ y < 2 * (2 * b))).card := by
      apply card_le_card_of_injOn (fun z => z + z)
      · intro z hz
        simp only [hW, coe_filter, mem_filter, Set.mem_ofPred_eq, not_not] at hz ⊢
        refine ⟨hz.2, ?_, ?_⟩ <;> omega
      · intro x _ y _ hxy
        simp only at hxy
        omega
    have h3 : (W.filter (fun z => z + z ∉ Y)).card +
        (Y.filter (fun z => z + z ∉ Y ∧ 2 * b ≤ z)).card ≤
        (Y.filter (fun z => z + z ∉ Y ∧ b ≤ z)).card := by
      rw [← card_union_of_disjoint]
      · apply card_le_card
        intro z hz
        simp only [hW, mem_union, mem_filter] at hz ⊢
        rcases hz with hz | hz
        · exact ⟨hz.1.1, hz.2, hz.1.2.1⟩
        · exact ⟨hz.1, hz.2.1, by omega⟩
      · rw [disjoint_left]
        intro z hz hz'
        simp only [hW, mem_filter] at hz hz'
        omega
    omega

theorem OMA.solution : OMA.R_Green2_green_2_R2.H1 := by
  intro X Y
  induction X using Finset.strongInduction with
  | H X ih =>
    intro hXY hpos
    by_cases hX : X.Nonempty
    · set b := X.max' hX with hb
      have hbX : b ∈ X := X.max'_mem hX
      have hb0 : 0 < b := hpos b (hXY hbX)
      set N := X.filter (fun a => a = b ∨ a + b ∈ Y) with hN
      set X' := X.filter (fun a => ¬ (a = b ∨ a + b ∈ Y)) with hX'
      have hsub : X' ⊂ X := by
        apply filter_ssubset.mpr
        exact ⟨b, hbX, by simp⟩
      obtain ⟨S', hS', hind, hcard⟩ := ih X' hsub ((filter_subset _ _).trans hXY) hpos
      have hsplit : N.card + X'.card = X.card :=
        card_filter_add_card_filter_not (s := X) (fun a => a = b ∨ a + b ∈ Y)
      have hNcard : N.card ≤ (Y.filter (fun z => z + z ∉ Y)).card := by
        have h1 : N.card ≤ (Y.filter (fun y => b ≤ y ∧ y < 2 * b)).card := by
          apply card_le_card_of_injOn (fun a => if a = b then b else a + b)
          · intro a ha
            simp only [hN, coe_filter, Set.mem_ofPred_eq] at ha ⊢
            have hab : a ≤ b := X.le_max' a ha.1
            have ha0 := hpos a (hXY ha.1)
            split_ifs with h
            · exact ⟨hXY hbX, le_refl _, by omega⟩
            · rcases ha.2 with h' | h'
              · exact absurd h' h
              · exact ⟨h', by omega, by omega⟩
          · intro a1 ha1 a2 ha2 h
            simp only [hN, coe_filter, Set.mem_ofPred_eq] at ha1 ha2
            have h10 := hpos a1 (hXY ha1.1)
            have h20 := hpos a2 (hXY ha2.1)
            simp only at h
            split_ifs at h <;> omega
        have h2 := OMA.key Y (Y.sup (fun y => y.toNat)) b hb0 (fun y hy => by
          have : y.toNat ≤ Y.sup (fun y => y.toNat) := le_sup (f := fun y : ℤ => y.toNat) hy
          have := hpos y hy
          omega)
        have h3 : (Y.filter (fun z => z + z ∉ Y ∧ b ≤ z)).card ≤
            (Y.filter (fun z => z + z ∉ Y)).card := by
          apply card_le_card
          intro z hz
          simp only [mem_filter] at hz ⊢
          exact ⟨hz.1, hz.2.1⟩
        omega
      have hbS : b ∉ S' := fun h => by
        have := hS' h
        simp [hX'] at this
      refine ⟨insert b S', ?_, ?_, ?_⟩
      · intro a ha
        rcases mem_insert.mp ha with rfl | ha
        · exact hbX
        · exact (filter_subset _ _) (hS' ha)
      · intro a ha c hc hne
        rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hc with rfl | hc
        · exact absurd rfl hne
        · have := hS' hc
          simp only [hX', mem_filter, not_or] at this
          rw [add_comm]
          exact this.2.2
        · have := hS' ha
          simp only [hX', mem_filter, not_or] at this
          exact this.2.2
        · exact hind a ha c hc hne
      · rw [card_insert_of_notMem hbS, Nat.succ_mul]
        omega
    · rw [not_nonempty_iff_eq_empty] at hX
      subst hX
      exact ⟨∅, Subset.rfl, by simp, by simp⟩
