import OMAStatements.S_arxiv_2302_04976
import Mathlib

open OMA.S_arxiv_2302_04976 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976.main := by
  classical
  intro n R P hR hP hRas hPtot hRP
  obtain ⟨hRirr, hRtr⟩ := hR
  obtain ⟨hPirr, hPtr⟩ := hP
  let Q : Fin n → Fin n → Prop := fun i j => (P i j ∧ ¬ P j i) ∨ R i j
  have hQirr : ∀ i, ¬ Q i i := by
    rintro i (⟨h, -⟩ | h)
    · exact hPirr i h
    · exact hRirr i h
  have hQtr : ∀ i j k, Q i j → Q j k → Q i k := by
    intro i j k hij hjk
    by_cases hik : i = k
    · subst hik
      exfalso
      rcases hij with ⟨h1, h2⟩ | h1 <;> rcases hjk with ⟨h3, h4⟩ | h3
      · exact h2 h3
      · exact h2 (hRP h3)
      · exact h4 (hRP h1)
      · exact hRas h1 h3
    · rcases hij with ⟨h1, h2⟩ | h1 <;> rcases hjk with ⟨h3, h4⟩ | h3
      · left
        refine ⟨hPtr hik h1 h3, fun hki => ?_⟩
        have hkj : k ≠ j := fun h => hPirr j (h ▸ h3)
        exact h4 (hPtr hkj hki h1)
      · left
        have h3' := hRP h3
        refine ⟨hPtr hik h1 h3', fun hki => ?_⟩
        have hji : j ≠ i := fun h => hPirr i (h ▸ h1)
        exact h2 (hPtr hji h3' hki)
      · left
        have h1' := hRP h1
        refine ⟨hPtr hik h1' h3, fun hki => ?_⟩
        have hkj : k ≠ j := fun h => hPirr j (h ▸ h3)
        exact h4 (hPtr hkj hki h1')
      · right
        exact hRtr hik h1 h3
  let r : Fin n → Fin n → Prop := fun i j => i = j ∨ Q i j
  have hpo : IsPartialOrder (Fin n) r :=
    { refl := fun i => Or.inl rfl
      trans := by
        rintro i j k (rfl | hij) (rfl | hjk)
        · exact Or.inl rfl
        · exact Or.inr hjk
        · exact Or.inr hij
        · exact Or.inr (hQtr _ _ _ hij hjk)
      antisymm := by
        rintro i j (rfl | hij) (h | hji)
        · rfl
        · rfl
        · exact h.symm
        · exact absurd (hQtr _ _ _ hij hji) (hQirr i) }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  let lt : Fin n → Fin n → Prop := fun i j => s i j ∧ i ≠ j
  have hQlt : ∀ i j, Q i j → lt i j := fun i j h =>
    ⟨hrs i j (Or.inr h), fun he => hQirr i (he ▸ h)⟩
  have hlt_tr : ∀ i j k, lt i j → lt j k → lt i k := by
    intro i j k hij hjk
    refine ⟨hs.trans _ _ _ hij.1 hjk.1, fun he => ?_⟩
    subst he
    exact hij.2 (hs.antisymm _ _ hij.1 hjk.1)
  have hlt_irr : ∀ i, ¬ lt i i := fun i h => h.2 rfl
  have hlt_tot : ∀ i j, i ≠ j → lt i j ∨ lt j i := by
    intro i j hij
    rcases hs.total i j with h | h
    · exact Or.inl ⟨h, hij⟩
    · exact Or.inr ⟨h, fun he => hij he.symm⟩
  let w : Fin n → ℕ := fun i => (Finset.univ.filter (fun j => lt j i)).card
  have hwlt : ∀ i, w i < n := by
    intro i
    have hsub : Finset.univ.filter (fun j => lt j i) ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_erase.mpr ⟨hj.2, Finset.mem_univ _⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at this
    have hn : 0 < n := Fin.pos i
    simp only [w]
    omega
  have hwmono : ∀ i j, lt i j → w i < w j := by
    intro i j hij
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hij
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt_irr i
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hlt_tr _ _ _ hk hij
  let wf : Fin n → Fin n := fun i => ⟨w i, hwlt i⟩
  have hinj : Function.Injective wf := by
    intro i j hij
    by_contra hne
    have hij' : w i = w j := congrArg Fin.val hij
    rcases hlt_tot i j hne with h | h
    · exact absurd hij' (hwmono i j h).ne
    · exact absurd hij' (hwmono j i h).ne'
  refine ⟨Equiv.ofBijective wf (Finite.injective_iff_bijective.mp hinj), ?_, ?_⟩
  · intro i j hij
    show wf i < wf j
    rw [Fin.lt_def]
    exact hwmono i j (hQlt i j (Or.inr hij))
  · intro i j hij
    change wf i < wf j at hij
    rw [Fin.lt_def] at hij
    by_contra hPij
    have hne : i ≠ j := by
      rintro rfl
      exact lt_irrefl _ hij
    have hPji : P j i := (hPtot hne).resolve_left hPij
    have := hwmono j i (hQlt j i (Or.inl ⟨hPji, hPij⟩))
    exact absurd hij (not_lt.mpr this.le)
