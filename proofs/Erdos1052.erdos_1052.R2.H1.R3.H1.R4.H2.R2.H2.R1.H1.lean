import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H2_R1

-- Credit: @longvvy

/-!
# Proof of `Erdos1052.erdos_1052.R2.H1.R3.H1.R4.H2.R2.H2.R1.H1`

Greedy independent set in a conflict graph of maximum degree at most 2:
given `X : Finset ℕ` and `f : ℕ → ℕ` injective on `X`, each `p ∈ X` conflicts with
at most 3 elements of `X` (`p`, `f p`, and at most one `q ∈ X` with `f q = p`),
so removing the conflict neighborhood and inducting on `X.card` yields `Y ⊆ X`
with `X.card ≤ 3 * Y.card` and pairwise disjoint pairs `{p, f p}`.
-/

private lemma extract_disjoint_pairs_aux :
    ∀ (n : ℕ) (X : Finset ℕ) (f : ℕ → ℕ), X.card = n → Set.InjOn f (X : Set ℕ) →
      ∃ Y ⊆ X, X.card ≤ 3 * Y.card ∧
        ∀ p ∈ Y, ∀ q ∈ Y, p ≠ q → Disjoint ({p, f p} : Finset ℕ) {q, f q} := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro X f hcard hinj
    classical
    rcases X.eq_empty_or_nonempty with rfl | ⟨p, hpX⟩
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    · let bad := X.filter (fun q => q = p ∨ q = f p ∨ f q = p ∨ f q = f p)
      have hp_bad : p ∈ bad := Finset.mem_filter.mpr ⟨hpX, Or.inl rfl⟩
      have hbad_sub : bad ⊆ ({p, f p} : Finset ℕ) ∪ X.filter (fun q => f q = p) := by
        intro q hq
        obtain ⟨hqX, hcond⟩ := Finset.mem_filter.mp hq
        rcases hcond with rfl | h1 | h2 | h3
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_left _ (by simp [h1])
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hqX, h2⟩)
        · have hqp : q = p := hinj hqX hpX h3
          exact Finset.mem_union_left _ (by simp [hqp])
      have hpre_card : (X.filter (fun q => f q = p)).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro a ha b hb
        exact hinj (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
          ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
      have hpair_card : ({p, f p} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      have hbad_card : bad.card ≤ 3 := by
        have := (Finset.card_le_card hbad_sub).trans (Finset.card_union_le _ _)
        omega
      let X' := X \ bad
      have hX'_ssub : X' ⊂ X := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun heq => (Finset.mem_sdiff.mp (heq ▸ hpX)).2 hp_bad⟩
      have hX'_lt : X'.card < n := hcard ▸ Finset.card_lt_card hX'_ssub
      have hX'_card_sum : X.card ≤ X'.card + 3 := by
        have h1 := Finset.card_sdiff_add_card_inter X bad
        have h2 : (X ∩ bad).card ≤ bad.card := Finset.card_le_card Finset.inter_subset_right
        change X'.card + (X ∩ bad).card = X.card at h1
        omega
      obtain ⟨Y', hY'X', hY'card, hY'disj⟩ :=
        ih X'.card hX'_lt X' f rfl (hinj.mono Finset.sdiff_subset)
      have hp_not_Y' : p ∉ Y' := fun h => (Finset.mem_sdiff.mp (hY'X' h)).2 hp_bad
      refine ⟨insert p Y', Finset.insert_subset_iff.mpr ⟨hpX, hY'X'.trans Finset.sdiff_subset⟩, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hp_not_Y']
        omega
      · intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · have hb_not_bad : b ∉ bad := (Finset.mem_sdiff.mp (hY'X' hb')).2
          have hbX : b ∈ X := Finset.sdiff_subset (hY'X' hb')
          have hnb : ¬ (b = a ∨ b = f a ∨ f b = a ∨ f b = f a) :=
            fun h => hb_not_bad (Finset.mem_filter.mpr ⟨hbX, h⟩)
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> exact hnb (by tauto)
        · have ha_not_bad : a ∉ bad := (Finset.mem_sdiff.mp (hY'X' ha')).2
          have haX : a ∈ X := Finset.sdiff_subset (hY'X' ha')
          have hna : ¬ (a = b ∨ a = f b ∨ f a = b ∨ f a = f b) :=
            fun h => ha_not_bad (Finset.mem_filter.mpr ⟨haX, h⟩)
          rw [Finset.disjoint_left]
          intro z hz1 hz2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
          rcases hz1 with rfl | rfl <;> rcases hz2 with h | h <;> exact hna (by tauto)
        · exact hY'disj a ha' b hb' hab

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R4_H2_R2_H2_R1.H1 := by
  intro X f hinj
  exact extract_disjoint_pairs_aux X.card X f rfl hinj
