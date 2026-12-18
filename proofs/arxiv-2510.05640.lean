import OMAStatements.S_arxiv_2510_05640
import Mathlib

namespace OMA.P2510
open OMA.S_arxiv_2510_05640

lemma adj {n : ℕ} (c : ℕ → Bool) (x y : Point n) (h : x.1.val + 1 = y.1.val)
    (r : if c x.1.val then x.2 ≠ y.2 else x.2 = y.2) : Covers c x y := by
  refine ⟨Or.inr ⟨h, r⟩, ?_⟩
  rintro ⟨z, h1, h2⟩
  have a : x.1.val + 1 ≤ z.1.val := by rcases h1 with h1 | h1 <;> omega
  have b : z.1.val + 1 ≤ y.1.val := by rcases h2 with h2 | h2 <;> omega
  omega

lemma two {n : ℕ} (c : ℕ → Bool) (x y : Point n) (h : x.1.val + 2 = y.1.val)
    (r : ∀ k : Fin 3, (if c x.1.val then x.2 ≠ k else x.2 = k) →
      ¬ (if c (x.1.val+1) then k ≠ y.2 else k = y.2)) : Covers c x y := by
  refine ⟨Or.inl (by omega), ?_⟩
  rintro ⟨z, h1, h2⟩
  have a : x.1.val + 1 ≤ z.1.val := by rcases h1 with h1 | h1 <;> omega
  have b : z.1.val + 1 ≤ y.1.val := by rcases h2 with h2 | h2 <;> omega
  rcases h1 with h1 | ⟨_, h1⟩
  · omega
  rcases h2 with h2 | ⟨_, h2⟩
  · omega
  have e : z.1.val = x.1.val + 1 := by omega
  rw [e] at h2
  exact r z.2 h1 h2

lemma others (a : Fin 3) : ∃ b d : Fin 3, b ≠ d ∧ a ≠ b ∧ a ≠ d := by
  revert a; decide

lemma up {n : ℕ} (c : ℕ → Bool) (hl : c (n-1) = true) (x w : Point n) (hw : Covers c x w) :
    ∃ y z : Point n, y ≠ z ∧ Covers c x y ∧ Covers c x z := by
  have hx : x.1.val < n := by
    have := w.1.isLt
    rcases hw.1 with h | h <;> omega
  by_cases hc : c x.1.val = true
  · obtain ⟨b, d, bd, ab, ad⟩ := others x.2
    refine ⟨(⟨x.1.val+1, by omega⟩, b), (⟨x.1.val+1, by omega⟩, d),
      fun h => bd (congrArg Prod.snd h), adj c _ _ rfl ?_, adj c _ _ rfl ?_⟩
    · simpa [hc] using ab
    · simpa [hc] using ad
  · have hn : x.1.val ≠ n - 1 := fun h => hc (h ▸ hl)
    have h2 : x.1.val + 2 < n + 1 := by omega
    have h1 : x.1.val + 1 < n + 1 := by omega
    have : ∃ k : Fin 3, ¬ (if c (x.1.val+1) then x.2 ≠ k else x.2 = k) := by
      split
      · exact ⟨x.2, by simp⟩
      · obtain ⟨b, _, _, ab, _⟩ := others x.2
        exact ⟨b, ab⟩
    obtain ⟨k, hk⟩ := this
    refine ⟨(⟨x.1.val+1, h1⟩, x.2), (⟨x.1.val+2, h2⟩, k), ?_, adj c _ _ rfl ?_, two c _ _ rfl ?_⟩
    · intro h
      have := congrArg (fun p : Point n => p.1.val) h
      simp at this
    · simp [hc]
    · intro j hj
      simp [hc] at hj
      subst hj
      exact hk

lemma down {n : ℕ} (c : ℕ → Bool) (h0 : c 0 = true) (x w : Point n) (hw : Covers c w x) :
    ∃ y z : Point n, y ≠ z ∧ Covers c y x ∧ Covers c z x := by
  have hx : 0 < x.1.val := by
    rcases hw.1 with h | h <;> omega
  have := x.1.isLt
  have h1 : x.1.val - 1 < n + 1 := by omega
  by_cases hc : c (x.1.val - 1) = true
  · obtain ⟨b, d, bd, ab, ad⟩ := others x.2
    refine ⟨(⟨x.1.val-1, h1⟩, b), (⟨x.1.val-1, h1⟩, d),
      fun h => bd (congrArg Prod.snd h), adj c _ _ (by simp; omega) ?_, adj c _ _ (by simp; omega) ?_⟩
    · simpa [hc] using ab.symm
    · simpa [hc] using ad.symm
  · have hn : x.1.val - 1 ≠ 0 := fun h => hc (h ▸ h0)
    have h2 : x.1.val - 2 < n + 1 := by omega
    have e : x.1.val - 2 + 1 = x.1.val - 1 := by omega
    have : ∃ k : Fin 3, ¬ (if c (x.1.val-2) then k ≠ x.2 else k = x.2) := by
      split
      · exact ⟨x.2, by simp⟩
      · obtain ⟨b, _, _, ab, _⟩ := others x.2
        exact ⟨b, ab.symm⟩
    obtain ⟨k, hk⟩ := this
    refine ⟨(⟨x.1.val-1, h1⟩, x.2), (⟨x.1.val-2, h2⟩, k), ?_,
      adj c _ _ (by simp; omega) ?_, two c _ _ (by simp; omega) ?_⟩
    · intro h
      have := congrArg (fun p : Point n => p.1.val) h
      simp at this
      omega
    · simp [hc]
    · intro j hj hj'
      simp only [e] at hj'
      simp [hc] at hj'
      subst hj'
      exact hk hj

theorem main' : type_of% @OMA.S_arxiv_2510_05640.main := by
  intro n c _ h0 hl
  constructor
  · rintro x ⟨w, hw, u⟩
    obtain ⟨y, z, ne, hy, hz⟩ := up c hl x w hw
    exact ne ((u y hy).trans (u z hz).symm)
  · rintro x ⟨w, hw, u⟩
    obtain ⟨y, z, ne, hy, hz⟩ := down c h0 x w hw
    exact ne ((u y hy).trans (u z hz).symm)

end OMA.P2510

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_05640.main := OMA.P2510.main'
