import OMAReductions.R_Erdos101_erdos_101_R12_H2_R2_H2_R2

/-!
# Proof of Erdos101.erdos_101.R12.H2.R2.H2.R2.H1

Iterative bipartite minimum-degree quadruple core peeling: repeatedly delete
any vertex `p ∈ A' ∪ B'` with degree `< (1/32) * η * (|A| + |B|)` along with
its incident quadruples. At most `|A| + |B|` deletions occur, removing strictly
less than `(1/32) * η * (|A| + |B|)^2` quadruples in total.
-/

open EuclideanGeometry Finset
open scoped BigOperators Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R2_H2_R2.H1 := by
  intro η hη _ A B Q hdisj hQmem hQdense
  let M : ℕ := A.card + B.card
  let θ : ℝ := (1 / 32 : ℝ) * η * (M : ℝ)
  have hθ_nonneg : 0 ≤ θ := by positivity
  -- Prove by strong induction on k = A'.card + B'.card.
  have hpeel : ∀ (k : ℕ) (A' B' : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      A'.card + B'.card = k →
      A' ⊆ A → B' ⊆ B → Q' ⊆ Q →
      (∀ q ∈ Q', q.1 ∈ A' ∧ q.2.2.2 ∈ A' ∧ q.2.1 ∈ B' ∧ q.2.2.1 ∈ B') →
      (1 / 16 : ℝ) * η * (M : ℝ) ^ 2 ≤ (Q'.card : ℝ) + ((M - k : ℕ) : ℝ) * θ →
      ∃ (A'' B'' : Finset ℝ²) (Q'' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
        A'' ⊆ A ∧ B'' ⊆ B ∧ Q'' ⊆ Q ∧
        (∀ q ∈ Q'', q.1 ∈ A'' ∧ q.2.2.2 ∈ A'' ∧ q.2.1 ∈ B'' ∧ q.2.2.1 ∈ B'') ∧
        (1 / 32 : ℝ) * η * (M : ℝ) ^ 2 ≤ (Q''.card : ℝ) ∧
        ∀ p ∈ A'' ∪ B'', θ ≤
          ((Q''.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card : ℝ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro A' B' Q' hk hA' hB' hQ' hQ'mem hinv
      by_cases hgood : ∀ p ∈ A' ∪ B',
          θ ≤ ((Q'.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)).card : ℝ)
      · refine ⟨A', B', Q', hA', hB', hQ', hQ'mem, ?_, hgood⟩
        have hsub_le : ((M - k : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M k
        have hmul : ((M - k : ℕ) : ℝ) * θ ≤ (1 / 32 : ℝ) * η * (M : ℝ) ^ 2 := by
          have : (M : ℝ) * θ = (1 / 32 : ℝ) * η * (M : ℝ) ^ 2 := by dsimp only [θ]; ring
          nlinarith
        linarith
      · push Not at hgood
        obtain ⟨p, hpU, hpdeg⟩ := hgood
        let Q_hit := Q'.filter (fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2)
        let Q1 := Q' \ Q_hit
        have hQ1_sub : Q1 ⊆ Q' := Finset.sdiff_subset
        have hQ1_card : (Q'.card : ℝ) = (Q1.card : ℝ) + (Q_hit.card : ℝ) := by
          have hsub : Q_hit ⊆ Q' := Finset.filter_subset _ _
          have h1 : Q1.card = Q'.card - Q_hit.card := Finset.card_sdiff_of_subset hsub
          have h2 : Q_hit.card ≤ Q'.card := Finset.card_le_card hsub
          have h3 : Q'.card = Q1.card + Q_hit.card := by omega
          exact_mod_cast h3
        have hk_le_M : k ≤ M := by
          have h1 := Finset.card_le_card hA'
          have h2 := Finset.card_le_card hB'
          omega
        rcases Finset.mem_union.mp hpU with hpA' | hpB'
        · let A1 := A'.erase p
          have hA1_card : A1.card + B'.card = k - 1 := by
            have h1 : A1.card = A'.card - 1 := Finset.card_erase_of_mem hpA'
            have hpos : 1 ≤ A'.card := Finset.card_pos.mpr ⟨p, hpA'⟩
            omega
          have hk_pos : 1 ≤ k := by
            have : 1 ≤ A'.card := Finset.card_pos.mpr ⟨p, hpA'⟩
            omega
          have hM_step : ((M - (k - 1) : ℕ) : ℝ) = ((M - k : ℕ) : ℝ) + 1 := by
            have : M - (k - 1) = (M - k) + 1 := by omega
            exact_mod_cast this
          have hinv1 : (1 / 16 : ℝ) * η * (M : ℝ) ^ 2 ≤ (Q1.card : ℝ) + ((M - (k - 1) : ℕ) : ℝ) * θ := by
            rw [hM_step]
            linarith
          have hQ1_mem : ∀ q ∈ Q1, q.1 ∈ A1 ∧ q.2.2.2 ∈ A1 ∧ q.2.1 ∈ B' ∧ q.2.2.1 ∈ B' := by
            intro q hq
            have hqQ' : q ∈ Q' := (Finset.mem_sdiff.mp hq).1
            have hnot : q ∉ Q_hit := (Finset.mem_sdiff.mp hq).2
            have hm := hQ'mem q hqQ'
            have hne : p ≠ q.1 ∧ p ≠ q.2.1 ∧ p ≠ q.2.2.1 ∧ p ≠ q.2.2.2 := by
              simp only [Q_hit, Finset.mem_filter, hqQ', true_and, not_or] at hnot
              exact hnot
            exact ⟨Finset.mem_erase.mpr ⟨hne.1.symm, hm.1⟩,
              Finset.mem_erase.mpr ⟨hne.2.2.2.symm, hm.2.1⟩, hm.2.2.1, hm.2.2.2⟩
          exact ih (k - 1) (by omega) A1 B' Q1 hA1_card
            ((Finset.erase_subset p A').trans hA') hB' (hQ1_sub.trans hQ') hQ1_mem hinv1
        · let B1 := B'.erase p
          have hB1_card : A'.card + B1.card = k - 1 := by
            have h1 : B1.card = B'.card - 1 := Finset.card_erase_of_mem hpB'
            have hpos : 1 ≤ B'.card := Finset.card_pos.mpr ⟨p, hpB'⟩
            omega
          have hk_pos : 1 ≤ k := by
            have : 1 ≤ B'.card := Finset.card_pos.mpr ⟨p, hpB'⟩
            omega
          have hM_step : ((M - (k - 1) : ℕ) : ℝ) = ((M - k : ℕ) : ℝ) + 1 := by
            have : M - (k - 1) = (M - k) + 1 := by omega
            exact_mod_cast this
          have hinv1 : (1 / 16 : ℝ) * η * (M : ℝ) ^ 2 ≤ (Q1.card : ℝ) + ((M - (k - 1) : ℕ) : ℝ) * θ := by
            rw [hM_step]
            linarith
          have hQ1_mem : ∀ q ∈ Q1, q.1 ∈ A' ∧ q.2.2.2 ∈ A' ∧ q.2.1 ∈ B1 ∧ q.2.2.1 ∈ B1 := by
            intro q hq
            have hqQ' : q ∈ Q' := (Finset.mem_sdiff.mp hq).1
            have hnot : q ∉ Q_hit := (Finset.mem_sdiff.mp hq).2
            have hm := hQ'mem q hqQ'
            have hne : p ≠ q.1 ∧ p ≠ q.2.1 ∧ p ≠ q.2.2.1 ∧ p ≠ q.2.2.2 := by
              simp only [Q_hit, Finset.mem_filter, hqQ', true_and, not_or] at hnot
              exact hnot
            exact ⟨hm.1, hm.2.1,
              Finset.mem_erase.mpr ⟨hne.2.1.symm, hm.2.2.1⟩,
              Finset.mem_erase.mpr ⟨hne.2.2.1.symm, hm.2.2.2⟩⟩
          exact ih (k - 1) (by omega) A' B1 Q1 hB1_card
            hA' ((Finset.erase_subset p B').trans hB') (hQ1_sub.trans hQ') hQ1_mem hinv1
  exact hpeel M A B Q rfl Finset.Subset.rfl Finset.Subset.rfl Finset.Subset.rfl hQmem
    (by rw [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]; exact hQdense)
