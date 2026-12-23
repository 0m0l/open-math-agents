import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

private lemma forall2_append {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β}
    (h₁ : List.Forall₂ R l₁ m₁) (h₂ : List.Forall₂ R l₂ m₂) :
    List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hab _ ih => exact .cons hab ih

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro ⟨h0, h1, h2, h3, h4, h5, h6⟩ xs ys ⟨hfa, hfold, hlen⟩ hpw n hlt hweird hprim
  cases ys with
  | nil => simp at hlen
  | cons y ys =>
    simp only [List.foldr_cons] at hfold
    obtain ⟨hge, hgt2, hprime, hodd, hpos, hrest⟩ := hfold
    by_cases hbig : 25 ≤ y.1
    · exact h0 xs (y :: ys) ⟨hfa, ⟨hbig, hgt2, hprime, hodd, hpos, hrest⟩, hlen⟩ hpw hlt hweird hprim
    · have hlt_cut : y.1 < 25 := by omega
      have h_eq : y.1 = 23 := by
        have hne : ∀ k ∈ Finset.Ico 21 25, k.Prime → k = 23 := by decide
        exact hne y.1 (Finset.mem_Ico.mpr ⟨hge, hlt_cut⟩) hprime
      have hmem : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) => x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) [(23, 1, false)] [y] :=
        .cons ⟨hprime, h_eq.symm, hpos, by simp⟩ .nil
      exact h6 (xs ++ [y]) ys ⟨forall2_append hfa hmem, (by rw [show 25 = y.1 + 2 by omega]; exact hrest), by simp at hlen; omega⟩ (by simpa [List.append_assoc] using hpw) (by simpa [n, List.append_assoc] using hlt) (by simpa [n, List.append_assoc] using hweird) (by simpa [n, List.append_assoc] using hprim)
