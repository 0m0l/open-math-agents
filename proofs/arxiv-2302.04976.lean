import OMAStatements.S_arxiv_2302_04976

open OMA.S_arxiv_2302_04976

theorem rank_lt_aux {n : ℕ} (s : Fin n → Fin n → Prop) [IsLinearOrder (Fin n) s] [DecidableRel s]
    {i j : Fin n} (hij : s i j) (hne : i ≠ j) :
    (Finset.univ.filter (fun k => s k i ∧ k ≠ i)).card <
      (Finset.univ.filter (fun k => s k j ∧ k ≠ j)).card := by
  classical
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i, ?_, ?_⟩
    · simp [hij, hne]
    · simp
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    refine ⟨_root_.trans hk.1 hij, ?_⟩
    rintro rfl
    exact hne (antisymm hij hk.1)

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976.main := by
  classical
  intro n R P hR hP hRa hPt hRP
  -- strict order Q
  let Q : Fin n → Fin n → Prop := fun i j => (P i j ∧ ¬ P j i) ∨ R i j
  have hQP : ∀ {i j}, Q i j → P i j := by
    rintro i j (h | h)
    · exact h.1
    · exact hRP h
  have hQirr : ∀ i, ¬ Q i i := by
    rintro i (h | h)
    · exact hP.1 i h.1
    · exact hR.1 i h
  have hQtrans : ∀ {i j k}, Q i j → Q j k → Q i k := by
    intro i j k h1 h2
    have hik : i ≠ k := by
      rintro rfl
      rcases h1 with h1 | h1
      · exact h1.2 (hQP h2)
      rcases h2 with h2 | h2
      · exact h2.2 (hRP h1)
      · exact hRa h1 h2
    have hij : i ≠ j := by rintro rfl; exact hQirr _ h1
    have hjk : j ≠ k := by rintro rfl; exact hQirr _ h2
    have Pik : P i k := hP.2 hik (hQP h1) (hQP h2)
    by_cases hki : P k i
    · right
      have r1 : R i j := by
        rcases h1 with h1 | h1
        · exact absurd (hP.2 hij.symm (hQP h2) hki) h1.2
        · exact h1
      have r2 : R j k := by
        rcases h2 with h2 | h2
        · exact absurd (hP.2 hjk.symm hki (hQP h1)) h2.2
        · exact h2
      exact hR.2 hik r1 r2
    · exact Or.inl ⟨Pik, hki⟩
  let r : Fin n → Fin n → Prop := fun i j => i = j ∨ Q i j
  have : IsPartialOrder (Fin n) r :=
    { refl := fun a => Or.inl rfl
      trans := by
        rintro a b c (rfl | h1) (rfl | h2)
        · exact Or.inl rfl
        · exact Or.inr h2
        · exact Or.inr h1
        · exact Or.inr (hQtrans h1 h2)
      antisymm := by
        rintro a b (rfl | h1) (h2 | h2)
        · rfl
        · rfl
        · exact h2.symm
        · exact absurd (hQtrans h1 h2) (hQirr a) }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  let f : Fin n → Fin n := fun i =>
    ⟨(Finset.univ.filter (fun k => s k i ∧ k ≠ i)).card, by
      calc _ < (Finset.univ : Finset (Fin n)).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
            exact ⟨i, Finset.mem_univ _, by simp⟩
        _ = n := by simp⟩
  have hf : ∀ {i j}, s i j → i ≠ j → f i < f j := fun {i j} hij hne => by
    show (Finset.univ.filter (fun k => s k i ∧ k ≠ i)).card <
      (Finset.univ.filter (fun k => s k _ ∧ k ≠ _)).card
    exact rank_lt_aux s hij hne
  have hfinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases total_of s i j with h | h
    · exact absurd hij (hf h hne).ne
    · exact absurd hij (hf h (Ne.symm hne)).ne'
  have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  refine ⟨Equiv.ofBijective f hfbij, ?_, ?_⟩
  · intro i j h
    have hne : i ≠ j := by rintro rfl; exact hR.1 i h
    exact hf (hrs i j (Or.inr (Or.inr h))) hne
  · intro i j h
    simp only [Equiv.ofBijective_apply] at h
    by_contra hPij
    have hne : i ≠ j := by rintro rfl; exact lt_irrefl _ h
    have hPji : P j i := (hPt hne).resolve_left hPij
    have hs' : s j i := hrs j i (Or.inr (Or.inl ⟨hPji, hPij⟩))
    exact lt_asymm h (hf hs' hne.symm)
