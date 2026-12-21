import OMAReductions.R_Erdos30_erdos_30_R1_H2_R2_H2_R2

-- Step Erdos30.erdos_30.R1.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos30.erdos_30.R1.H2.R2.H2.R2
-- Credit: @survexman
-- H1 := ∀ (A : Finset ℕ) (P t : ℕ),     (∃ B ⊆ A, A.card ≤ B.card + 4*t ∧       ∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a < b → c < d → a ≠ c → b ≠ d → b-a + (d-c) ≠ P) ∨     ∃ F : Finset (Finset ℕ), t < F.card ∧       (∀ S ∈ F, S ⊆ A ∧ ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,         a < b ∧ c < d ∧ a ≠ c ∧ b ≠ d ∧ b-a + (d-c) = P) ∧       ∀ S ∈ F, ∀ T ∈ F, S ≠ T → Disjoint S T

theorem OMA.solution : OMA.R_Erdos30_erdos_30_R1_H2_R2_H2_R2.H1 := by
  intro A P t
  induction t generalizing A with
  | zero =>
    by_cases h : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
        a < b ∧ c < d ∧ a ≠ c ∧ b ≠ d ∧ b-a + (d-c) = P
    · obtain ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4, h5⟩ := h
      right
      refine ⟨{({a, b, c, d} : Finset ℕ)}, by simp, ?_, ?_⟩
      · intro S hS
        rw [Finset.mem_singleton] at hS
        subst hS
        refine ⟨?_, a, by simp, b, by simp, c, by simp, d, by simp, h1, h2, h3, h4, h5⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      · intro S hS T hT hST
        rw [Finset.mem_singleton] at hS hT
        exact absurd (hS.trans hT.symm) hST
    · left
      refine ⟨A, le_rfl, by omega, ?_⟩
      intro a ha b hb c hc d hd h1 h2 h3 h4 h5
      exact h ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4, h5⟩
  | succ k ih =>
    by_cases h : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ d ∈ A,
        a < b ∧ c < d ∧ a ≠ c ∧ b ≠ d ∧ b-a + (d-c) = P
    · obtain ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4, h5⟩ := h
      set S : Finset ℕ := {a, b, c, d} with hSdef
      have hSA : S ⊆ A := by
        intro x hx
        simp only [hSdef, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption
      have hScard : S.card ≤ 4 := by
        rw [hSdef]
        refine (Finset.card_insert_le _ _).trans ?_
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        refine Nat.succ_le_succ ((Finset.card_insert_le _ _).trans ?_)
        simp
      have haS : a ∈ S := by simp [hSdef]
      rcases ih (A \ S) with ⟨B, hB, hcard, hno⟩ | ⟨F, hF, hFS, hFd⟩
      · left
        refine ⟨B, hB.trans Finset.sdiff_subset, ?_, hno⟩
        have := Finset.card_sdiff_add_card_eq_card hSA
        omega
      · right
        have hdisj : ∀ T ∈ F, Disjoint S T := by
          intro T hT
          exact Finset.disjoint_of_subset_right (hFS T hT).1 Finset.disjoint_sdiff
        have hnot : S ∉ F := by
          intro hm
          have := hdisj S hm
          exact Finset.disjoint_left.mp this haS haS
        refine ⟨insert S F, ?_, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hnot]; omega
        · intro T hT
          rw [Finset.mem_insert] at hT
          rcases hT with rfl | hT
          · exact ⟨hSA, a, by simp [hSdef], b, by simp [hSdef], c, by simp [hSdef], d, by simp [hSdef], h1, h2, h3, h4, h5⟩
          · obtain ⟨h6, h7⟩ := hFS T hT
            exact ⟨h6.trans Finset.sdiff_subset, h7⟩
        · intro U hU V hV hUV
          rw [Finset.mem_insert] at hU hV
          rcases hU with rfl | hU <;> rcases hV with rfl | hV
          · exact absurd rfl hUV
          · exact hdisj V hV
          · exact (hdisj U hU).symm
          · exact hFd U hU V hV hUV
    · left
      refine ⟨A, le_rfl, by omega, ?_⟩
      intro a ha b hb c hc d hd h1 h2 h3 h4 h5
      exact h ⟨a, ha, b, hb, c, hc, d, hd, h1, h2, h3, h4, h5⟩
