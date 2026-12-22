import OMAStatements.S_mo_515454

open OMA.S_mo_515454

private lemma symmDiff_mem_J2 {x a : Finset (Fin 8)} (hx : x ∈ J2) (ha : a ∈ J2) :
    symmDiff x a ∈ J2 := by
  simp only [J2, Finset.mem_filter, Finset.mem_univ, true_and] at hx ha ⊢
  constructor
  · have hsd : symmDiff x a = (x \ a) ∪ (a \ x) := rfl
    have hdisj : Disjoint (x \ a) (a \ x) := disjoint_sdiff_sdiff
    rw [hsd, Finset.card_union_of_disjoint hdisj]
    obtain ⟨kx, hkx⟩ := hx.1
    obtain ⟨ka, hka⟩ := ha.1
    have h1 : (x \ a).card + (x ∩ a).card = x.card := Finset.card_sdiff_add_card_inter x a
    have h2 : (a \ x).card + (a ∩ x).card = a.card := Finset.card_sdiff_add_card_inter a x
    rw [Finset.inter_comm] at h2
    refine ⟨kx + ka - (x ∩ a).card, ?_⟩
    omega
  · simp [symmDiff, hx.2, ha.2]

private lemma card_translate_eq (a : Finset (Fin 8)) (ha : a ∈ J2) :
    (J2.filter (fun x => inTheta (symmDiff x a))).card = (J2.filter inTheta).card := by
  refine Finset.card_bij (fun x _ => symmDiff x a) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨symmDiff_mem_J2 hx.1 ha, hx.2⟩
  · intro x₁ _ x₂ _ h
    have h' := congrArg (fun s => symmDiff s a) h
    simpa [symmDiff_assoc] using h'
  · intro y hy
    simp only [Finset.mem_filter] at hy
    refine ⟨symmDiff y a, ?_, by simp⟩
    simp only [Finset.mem_filter]
    exact ⟨symmDiff_mem_J2 hy.1 ha, by simpa [symmDiff_assoc] using hy.2⟩

private lemma card_theta : (J2.filter inTheta).card = 29 := by
  decide

theorem OMA.solution : type_of% @OMA.S_mo_515454.main := by
  constructor
  · intro a ha
    have hsub : J2.filter (fun x => x ≠ ∅ ∧ inTheta (symmDiff x a)) ⊆
        J2.filter (fun x => inTheta (symmDiff x a)) := by
      intro x hx
      simp only [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.2⟩
    calc (J2.filter (fun x => x ≠ ∅ ∧ inTheta (symmDiff x a))).card
        ≤ (J2.filter (fun x => inTheta (symmDiff x a))).card := Finset.card_le_card hsub
      _ = (J2.filter inTheta).card := card_translate_eq a ha
      _ = 29 := card_theta
  · let a : Finset (Fin 8) := {1, 2, 3, 4}
    have ha : a ∈ J2 := by decide
    refine ⟨a, ha, ?_⟩
    have heq : J2.filter (fun x => x ≠ ∅ ∧ inTheta (symmDiff x a)) =
        J2.filter (fun x => inTheta (symmDiff x a)) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · intro h
        refine ⟨h.1, ?_, h.2⟩
        intro hx0
        subst hx0
        have hnot : ¬ inTheta (symmDiff ∅ a) := by decide
        exact hnot h.2
    rw [heq, card_translate_eq a ha, card_theta]
