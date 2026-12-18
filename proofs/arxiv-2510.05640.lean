import OMAStatements.S_arxiv_2510_05640
import Mathlib

namespace OMA.P_arxiv_2510_05640

open OMA.S_arxiv_2510_05640

theorem lt_level {n : ℕ} {c : ℕ → Bool} {x y : Point n} (h : sectionLT c x y) :
    x.1.val + 1 ≤ y.1.val := by
  unfold sectionLT at h
  rcases h with h | ⟨h, -⟩ <;> omega

theorem cover_adj {n : ℕ} {c : ℕ → Bool} {x y : Point n} (h : sectionLT c x y)
    (hl : x.1.val + 1 = y.1.val) : Covers c x y := by
  refine ⟨h, ?_⟩
  rintro ⟨z, h1, h2⟩
  have := lt_level h1
  have := lt_level h2
  omega

theorem not_unique {α : Type} {P : α → Prop} (a b : α) (hab : a ≠ b) (ha : P a) (hb : P b) :
    ¬ ∃! y, P y := by
  rintro ⟨y, -, hu⟩
  exact hab ((hu a ha).trans (hu b hb).symm)

theorem fin3_key : ∀ a : Fin 3, a ≠ a + 1 ∧ a ≠ a + 2 ∧ a + 1 ≠ a + 2 := by decide

theorem upper (n : ℕ) (c : ℕ → Bool) (hn : c (n - 1) = true) (x : Point n) :
    ¬ ∃! y, Covers c x y := by
  by_cases htop : x.1.val = n
  · rintro ⟨y, ⟨hy, -⟩, -⟩
    have := lt_level hy
    have := y.1.isLt
    omega
  have hlt : x.1.val + 1 < n + 1 := by have := x.1.isLt; omega
  by_cases hc : c x.1.val = true
  · apply not_unique ((⟨x.1.val + 1, hlt⟩ : Fin (n + 1)), x.2 + 1)
      ((⟨x.1.val + 1, hlt⟩ : Fin (n + 1)), x.2 + 2)
    · intro h
      have := congrArg Prod.snd h
      exact (fin3_key x.2).2.2 this
    · refine cover_adj (Or.inr ⟨rfl, ?_⟩) rfl
      rw [if_pos hc]
      exact (fin3_key x.2).1
    · refine cover_adj (Or.inr ⟨rfl, ?_⟩) rfl
      rw [if_pos hc]
      exact (fin3_key x.2).2.1
  · have hne : x.1.val ≠ n - 1 := by
      intro h; rw [h] at hc; exact hc hn
    have hlt2 : x.1.val + 2 < n + 1 := by have := x.1.isLt; omega
    apply not_unique ((⟨x.1.val + 1, hlt⟩ : Fin (n + 1)), x.2)
      ((⟨x.1.val + 2, hlt2⟩ : Fin (n + 1)),
        if c (x.1.val + 1) = true then x.2 else x.2 + 1)
    · intro h
      have := congrArg (fun p : Point n => p.1.val) h
      simp at this
    · refine cover_adj (Or.inr ⟨rfl, ?_⟩) rfl
      rw [if_neg hc]
    · refine ⟨Or.inl (by simp), ?_⟩
      rintro ⟨w, h1, h2⟩
      have l1 := lt_level h1
      have l2 := lt_level h2
      simp only at l1 l2
      have hw : w.1.val = x.1.val + 1 := by omega
      rcases h1 with h1 | ⟨-, h1⟩
      · omega
      rw [if_neg hc] at h1
      rcases h2 with h2 | ⟨-, h2⟩
      · simp only at h2; omega
      rw [hw] at h2
      by_cases hc2 : c (x.1.val + 1) = true
      · rw [if_pos hc2, if_pos hc2] at h2
        exact h2 h1.symm
      · rw [if_neg hc2, if_neg hc2] at h2
        exact (fin3_key x.2).1 (h1.trans h2)

theorem lower (n : ℕ) (c : ℕ → Bool) (h0 : c 0 = true) (x : Point n) :
    ¬ ∃! y, Covers c y x := by
  by_cases hbot : x.1.val = 0
  · rintro ⟨y, ⟨hy, -⟩, -⟩
    have := lt_level hy
    omega
  obtain ⟨k, hk⟩ : ∃ k, x.1.val = k + 1 := ⟨x.1.val - 1, by omega⟩
  have hkl : k < n + 1 := by have := x.1.isLt; omega
  by_cases hc : c k = true
  · apply not_unique ((⟨k, hkl⟩ : Fin (n + 1)), x.2 + 1)
      ((⟨k, hkl⟩ : Fin (n + 1)), x.2 + 2)
    · intro h
      have := congrArg Prod.snd h
      exact (fin3_key x.2).2.2 this
    · refine cover_adj (Or.inr ⟨hk.symm, ?_⟩) hk.symm
      show (if c k = true then _ else _)
      rw [if_pos hc]
      exact fun h => (fin3_key x.2).1 h.symm
    · refine cover_adj (Or.inr ⟨hk.symm, ?_⟩) hk.symm
      show (if c k = true then _ else _)
      rw [if_pos hc]
      exact fun h => (fin3_key x.2).2.1 h.symm
  · have hk0 : k ≠ 0 := by
      intro h; rw [h] at hc; exact hc h0
    obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hml : m < n + 1 := by omega
    apply not_unique ((⟨k, hkl⟩ : Fin (n + 1)), x.2)
      ((⟨m, hml⟩ : Fin (n + 1)), if c m = true then x.2 else x.2 + 1)
    · intro h
      have := congrArg (fun p : Point n => p.1.val) h
      simp at this
      omega
    · refine cover_adj (Or.inr ⟨hk.symm, ?_⟩) hk.symm
      show (if c k = true then _ else _)
      rw [if_neg hc]
    · refine ⟨Or.inl (by simp only; omega), ?_⟩
      rintro ⟨w, h1, h2⟩
      have l1 := lt_level h1
      have l2 := lt_level h2
      simp only at l1 l2
      have hw : w.1.val = k := by omega
      rcases h2 with h2 | ⟨-, h2⟩
      · omega
      rw [hw, if_neg hc] at h2
      rcases h1 with h1 | ⟨-, h1⟩
      · simp only at h1; omega
      simp only at h1
      by_cases hc2 : c m = true
      · rw [if_pos hc2, if_pos hc2] at h1
        exact h1 h2.symm
      · rw [if_neg hc2, if_neg hc2] at h1
        exact (fin3_key x.2).1 (h1.trans h2).symm

theorem solution_main : type_of% @OMA.S_arxiv_2510_05640.main := by
  intro n crown _ h0 hn
  exact ⟨upper n crown hn, lower n crown h0⟩

end OMA.P_arxiv_2510_05640

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05640.main :=
  OMA.P_arxiv_2510_05640.solution_main
