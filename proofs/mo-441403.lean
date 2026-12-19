import OMAStatements.S_mo_441403
import Mathlib

open OMA.S_mo_441403 in
theorem OMA.solution : type_of% @OMA.S_mo_441403.main := by
  intro α surf a z tree hv p
  have sub : ∀ t : OMA.S_mo_441403.Tree α, ∀ s ∈ visit a z t, s ∈ ids t := by
    intro t
    induction t with
    | leaf s => simp [visit, ids]
    | node b l r ihl ihr =>
      intro s hs
      simp only [visit] at hs
      split_ifs at hs with h
      · simp only [ids, List.mem_append] at hs ⊢
        rcases hs with hs | hs
        · exact Or.inl (ihl s hs)
        · exact Or.inr (ihr s hs)
      · simp at hs
  have sup : ∀ t : OMA.S_mo_441403.Tree α, Valid surf t → ∀ s ∈ ids t, p ∈ surf s → along a z p → s ∈ visit a z t := by
    intro t
    induction t with
    | leaf s => intro _ s' hs _ _; simpa [visit, ids] using hs
    | node b l r ihl ihr =>
      intro hv s hs hp hal
      simp only [Valid] at hv
      obtain ⟨hb, hvl, hvr⟩ := hv
      have hov : overlaps a z b := by
        obtain ⟨t, ht0, ht1, hpt⟩ := hal
        intro i
        obtain ⟨h1, h2⟩ := hb s (by simpa [ids] using hs) p hp i
        rw [hpt i] at h1 h2
        constructor
        · rcases le_total (a i) (z i) with h | h
          · rw [min_eq_left h]; nlinarith
          · rw [min_eq_right h]; nlinarith
        · rcases le_total (a i) (z i) with h | h
          · rw [max_eq_right h]; nlinarith
          · rw [max_eq_left h]; nlinarith
      simp only [visit, if_pos hov, List.mem_append]
      simp only [ids, List.mem_append] at hs
      rcases hs with hs | hs
      · exact Or.inl (ihl hvl s hs hp hal)
      · exact Or.inr (ihr hvr s hs hp hal)
  constructor
  · rintro ⟨s, hs, h1, h2⟩
    exact ⟨s, sub tree s hs, h1, h2⟩
  · rintro ⟨s, hs, h1, h2⟩
    exact ⟨s, sup tree hv s hs h1 h2, h1, h2⟩
