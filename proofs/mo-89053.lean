import OMAStatements.S_mo_89053
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_89053

theorem Move_lt {s t : ℕ × ℕ} (h : Move s t) : t.1 + t.2 < s.1 + s.2 := by
  rcases h with h|h|⟨k,hk,h|h|h⟩ <;> omega

theorem isP_iff (s : ℕ × ℕ) : IsP s ↔ ∀ t, Move s t → ¬ IsP t := by
  unfold IsP
  rw [WellFounded.fix_eq]
  constructor
  · intro h t hm; exact h t (Move_lt hm) hm
  · intro h t _ hm; exact h t hm

theorem move_symm {a b : ℕ} {t : ℕ × ℕ} (h : Move (b,a) t) : Move (a,b) (t.2,t.1) := by
  obtain ⟨t1,t2⟩ := t
  simp only [Move] at h ⊢
  rcases h with h|h|⟨k,hk,h|h|h⟩
  · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr (Or.inr ⟨k,hk,Or.inl ⟨h.2,h.1⟩⟩)
  · exact Or.inr (Or.inr ⟨k,hk,Or.inr (Or.inr ⟨h.2,h.1⟩)⟩)
  · exact Or.inr (Or.inr ⟨k,hk,Or.inr (Or.inl ⟨h.2,h.1⟩)⟩)

theorem isP_symm_aux : ∀ n a b, a + b = n → IsP (a,b) → IsP (b,a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab h
    rw [isP_iff] at h ⊢
    intro t hm ht
    apply h (t.2,t.1) (move_symm hm)
    have := Move_lt hm
    exact ih (t.1+t.2) (by simp at this; omega) t.1 t.2 rfl ht

theorem isP_unique {a b c : ℕ} (hb : IsP (a,b)) (hc : IsP (a,c)) : b = c := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h|h
  · rw [isP_iff] at hc; exact hc (a,b) (Or.inr (Or.inl ⟨rfl,h⟩)) hb
  · rw [isP_iff] at hb; exact hb (a,c) (Or.inr (Or.inl ⟨rfl,h⟩)) hc

theorem isP_zero : IsP (0,0) := by
  rw [isP_iff]
  intro t hm
  exact absurd (Move_lt hm) (by simp)

theorem not_diag {n : ℕ} (hn : 0 < n) : ¬ IsP (n,n) := by
  intro h
  rw [isP_iff] at h
  exact h (0,0) (Or.inr (Or.inr ⟨n,hn,Or.inl ⟨by simp,by simp⟩⟩)) isP_zero

theorem exists_row : ∀ a, ∃ b, IsP (a,b) := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_contra hno
    push_neg at hno
    have ih' : ∀ a', ∃ b, a' < a → IsP (a',b) := fun a' => by
      by_cases h : a' < a
      · obtain ⟨b,hb⟩ := ih a' h; exact ⟨b, fun _ => hb⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose g hg using ih'
    obtain ⟨B, hB⟩ : ∃ B, B = ∑ a' ∈ Finset.range a, g a' + 2*a + 1 := ⟨_, rfl⟩
    have hnot : ¬ IsP (a,B) := hno B
    rw [isP_iff] at hnot
    push_neg at hnot
    obtain ⟨⟨t1,t2⟩, hm, ht⟩ := hnot
    by_cases h1 : t1 = a
    · subst h1; exact hno t2 ht
    · simp only [Move] at hm
      have hlt : t1 < a := by
        rcases hm with h|h|⟨k,hk,h|h|h⟩ <;> omega
      have e := isP_unique ht (hg t1 hlt)
      have hle : g t1 ≤ ∑ a' ∈ Finset.range a, g a' :=
        Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hlt)
      rcases hm with h|h|⟨k,hk,h|h|h⟩ <;> omega

end OMA_Helpers

open OMA_Helpers OMA.S_mo_89053 in
theorem OMA.solution : type_of% @OMA.S_mo_89053.main := by
  intro n hn
  obtain ⟨b, hb⟩ := exists_row n
  have hne : b ≠ n := fun h => not_diag hn (h ▸ hb)
  rcases lt_or_gt_of_ne hne with h|h
  · refine ⟨(b,n), ⟨h, isP_symm_aux _ _ _ rfl hb, Or.inr rfl⟩, ?_⟩
    rintro ⟨u1,u2⟩ ⟨hu, hp, hn'⟩
    simp only at hu hn'
    rcases hn' with rfl|rfl
    · have := isP_unique hb hp
      omega
    · have := isP_unique hb (isP_symm_aux _ _ _ rfl hp)
      subst this; rfl
  · refine ⟨(n,b), ⟨h, hb, Or.inl rfl⟩, ?_⟩
    rintro ⟨u1,u2⟩ ⟨hu, hp, hn'⟩
    simp only at hu hn'
    rcases hn' with rfl|rfl
    · have := isP_unique hb hp
      subst this; rfl
    · have := isP_unique hb (isP_symm_aux _ _ _ rfl hp)
      omega
