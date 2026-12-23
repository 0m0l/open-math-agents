import OMAStatements.S_arxiv_2510_05640

namespace OMA.S_arxiv_2510_05640

lemma lt_level {n : ℕ} {crown : ℕ → Bool} {x y : Point n} (h : sectionLT crown x y) :
    x.1.val + 1 ≤ y.1.val := by
  rcases h with h | ⟨h, _⟩ <;> omega

lemma covers_of_succ {n : ℕ} {crown : ℕ → Bool} {x y : Point n} (h : sectionLT crown x y)
    (hl : x.1.val + 1 = y.1.val) : Covers crown x y :=
  ⟨h, fun ⟨_, h1, h2⟩ => by have := lt_level h1; have := lt_level h2; omega⟩

lemma not_unique_two {α : Type} {P : α → Prop} (y1 y2 : α) (h : y1 ≠ y2) (h1 : P y1) (h2 : P y2) :
    ¬ ∃! y, P y := by
  rintro ⟨y, _, hy⟩
  exact h ((hy y1 h1).trans (hy y2 h2).symm)

lemma two_ne (a : Fin 3) : ∃ b c : Fin 3, b ≠ a ∧ c ≠ a ∧ b ≠ c := by
  fin_cases a <;> decide

lemma one_ne (a : Fin 3) : ∃ b : Fin 3, a ≠ b := by
  fin_cases a <;> decide

lemma upper {n : ℕ} (crown : ℕ → Bool) (hn : crown (n - 1) = true) (x : Point n) :
    ¬ ∃! y, Covers crown x y := by
  obtain ⟨⟨i, hi⟩, a⟩ := x
  by_cases hin : i = n
  · rintro ⟨y, ⟨h, _⟩, _⟩
    have := lt_level h
    simp at this
    omega
  by_cases hc : crown i = true
  · obtain ⟨b, c, hb, hc', hbc⟩ := two_ne a
    refine not_unique_two ((⟨i+1, by omega⟩ : Fin (n+1)), b) ((⟨i+1, by omega⟩ : Fin (n+1)), c)
      (by simp [hbc]) (covers_of_succ (Or.inr ⟨rfl, by simp [hc]; exact fun e => hb e.symm⟩) rfl)
      (covers_of_succ (Or.inr ⟨rfl, by simp [hc]; exact fun e => hc' e.symm⟩) rfl)
  · have hc2 : crown i = false := by simpa using hc
    have hin2 : i + 1 ≠ n := by
      intro e; subst e; simp at hn; rw [hn] at hc2; exact absurd hc2 (by simp)
    obtain ⟨c, hcc⟩ : ∃ c : Fin 3, ¬ (if crown (i+1) then a ≠ c else a = c) := by
      cases h : crown (i+1)
      · obtain ⟨b, hb⟩ := one_ne a; exact ⟨b, by simp [hb]⟩
      · exact ⟨a, by simp⟩
    refine not_unique_two ((⟨i+1, by omega⟩ : Fin (n+1)), a) ((⟨i+2, by omega⟩ : Fin (n+1)), c)
      (by simp) (covers_of_succ (Or.inr ⟨rfl, by simp [hc2]⟩) rfl)
      ⟨Or.inl (by simp), ?_⟩
    rintro ⟨⟨⟨zl, hzl⟩, zb⟩, h1, h2⟩
    have l1 := lt_level h1
    have l2 := lt_level h2
    simp at l1 l2
    have hz : zl = i + 1 := by omega
    subst hz
    rcases h1 with h1 | ⟨_, h1⟩
    · simp at h1
    rcases h2 with h2 | ⟨_, h2⟩
    · simp at h2
    simp [hc2] at h1
    subst h1
    all_goals exact hcc h2

lemma lower {n : ℕ} (crown : ℕ → Bool) (h0 : crown 0 = true) (x : Point n) :
    ¬ ∃! y, Covers crown y x := by
  obtain ⟨⟨i, hi⟩, a⟩ := x
  rcases i with _ | k
  · rintro ⟨y, ⟨h, _⟩, _⟩
    have := lt_level h
    simp at this
  by_cases hc : crown k = true
  · obtain ⟨b, c, hb, hc', hbc⟩ := two_ne a
    refine not_unique_two ((⟨k, by omega⟩ : Fin (n+1)), b) ((⟨k, by omega⟩ : Fin (n+1)), c)
      (by simp [hbc]) (covers_of_succ (Or.inr ⟨rfl, by simp [hc]; exact hb⟩) rfl)
      (covers_of_succ (Or.inr ⟨rfl, by simp [hc]; exact hc'⟩) rfl)
  · have hc2 : crown k = false := by simpa using hc
    rcases k with _ | j
    · rw [h0] at hc2; exact absurd hc2 (by simp)
    obtain ⟨c, hcc⟩ : ∃ c : Fin 3, ¬ (if crown j then c ≠ a else c = a) := by
      cases h : crown j
      · obtain ⟨b, hb⟩ := one_ne a; exact ⟨b, by simp [Ne.symm hb]⟩
      · exact ⟨a, by simp⟩
    refine not_unique_two ((⟨j+1, by omega⟩ : Fin (n+1)), a) ((⟨j, by omega⟩ : Fin (n+1)), c)
      (by simp) (covers_of_succ (Or.inr ⟨rfl, by simp [hc2]⟩) rfl)
      ⟨Or.inl (by simp), ?_⟩
    rintro ⟨⟨⟨zl, hzl⟩, zb⟩, h1, h2⟩
    have l1 := lt_level h1
    have l2 := lt_level h2
    simp at l1 l2
    have hz : zl = j + 1 := by omega
    subst hz
    rcases h2 with h2 | ⟨_, h2⟩
    · simp at h2
    rcases h1 with h1 | ⟨_, h1⟩
    · simp at h1
    simp [hc2] at h2
    subst h2
    all_goals exact hcc h1

end OMA.S_arxiv_2510_05640

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05640.main := by
  intro n crown _ h0 hn
  exact ⟨OMA.S_arxiv_2510_05640.upper crown hn, OMA.S_arxiv_2510_05640.lower crown h0⟩
