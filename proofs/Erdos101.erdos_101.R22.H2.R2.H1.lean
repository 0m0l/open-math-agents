import OMAReductions.R_Erdos101_erdos_101_R22_H2_R2

private lemma peel_core {α : Type*} [DecidableEq α] (t : ℝ) (ht : 0 ≤ t) :
    ∀ (n : ℕ) (W : Finset α) (Q : Finset (Finset α)),
      W.card = n →
      (∀ e ∈ Q, e ⊆ W) →
      ∃ (W' : Finset α) (Q' : Finset (Finset α)),
        W' ⊆ W ∧ Q' ⊆ Q ∧ (∀ e ∈ Q', e ⊆ W') ∧
        (Q.card : ℝ) - (Q'.card : ℝ) ≤ (W.card : ℝ) * t ∧
        ∀ p ∈ W', t ≤ ((Q'.filter (fun e => p ∈ e)).card : ℝ) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W Q hWcard hQW
    by_cases hdeg : ∀ p ∈ W, t ≤ ((Q.filter (fun e => p ∈ e)).card : ℝ)
    · refine ⟨W, Q, Finset.Subset.rfl, Finset.Subset.rfl, hQW, ?_, hdeg⟩
      have h0 : (0 : ℝ) ≤ (W.card : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) ht
      linarith
    · push Not at hdeg
      obtain ⟨p, hpW, hplt⟩ := hdeg
      let W₁ := W.erase p
      let Q₁ := Q.filter (fun e => p ∉ e)
      have hW1_card : W₁.card < n := by
        rw [← hWcard]
        exact Finset.card_erase_lt_of_mem hpW
      have hQ1W1 : ∀ e ∈ Q₁, e ⊆ W₁ := by
        intro e he
        have he' := Finset.mem_filter.mp he
        exact Finset.subset_erase.mpr ⟨hQW e he'.1, he'.2⟩
      obtain ⟨W', Q', hW'sub, hQ'sub, hQ'W', hdiff, hdeg'⟩ :=
        ih W₁.card hW1_card W₁ Q₁ rfl hQ1W1
      refine ⟨W', Q', hW'sub.trans (Finset.erase_subset _ _),
        hQ'sub.trans (Finset.filter_subset _ _), hQ'W', ?_, hdeg'⟩
      have hQsplit : (Q.filter (fun e => p ∈ e)).card + Q₁.card = Q.card := by
        simpa [Q₁] using Finset.card_filter_add_card_filter_not (s := Q) (p := fun e => p ∈ e)
      have hQdiff1 : (Q.card : ℝ) - (Q₁.card : ℝ) ≤ t := by
        have hcast : ((Q.filter (fun e => p ∈ e)).card : ℝ) + (Q₁.card : ℝ) = (Q.card : ℝ) := by
          exact_mod_cast hQsplit
        linarith
      have hWsplit : W₁.card + 1 = W.card := Finset.card_erase_add_one hpW
      have hWcast : (W₁.card : ℝ) + 1 = (W.card : ℝ) := by exact_mod_cast hWsplit
      nlinarith

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R2.H1 := by
  classical
  intro ε hε S F hFS hFcard
  let t : ℝ := (ε / 2) * (S.card : ℝ)
  have ht : 0 ≤ t := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have hFS_sub : ∀ e ∈ F, e ⊆ S := fun e he => (Finset.mem_powersetCard.mp (hFS he)).1
  obtain ⟨W, Q, hWS, hQF, hQW, hdiff, hdeg⟩ :=
    peel_core t ht S.card S F rfl hFS_sub
  refine ⟨W, Q, hWS, hQF, hQW, ?_, hdeg⟩
  have hsq : (S.card : ℝ) * t = (ε / 2) * (S.card : ℝ) ^ 2 := by
    dsimp [t]
    ring
  linarith
