import OMAStatements.S_mo_81674
import Mathlib

theorem Y81674_det (n : ℕ) : ∀ (k : ℕ) (r : Finset (OMA.S_mo_81674.Square n)), r.card = k →
    ∀ p : OMA.S_mo_81674.Line,
      OMA.S_mo_81674.Forces true r p ∨ OMA.S_mo_81674.Forces false r p := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro r hr p
    by_cases h : OMA.S_mo_81674.Forces true r p
    · exact Or.inl h
    · right
      apply OMA.S_mo_81674.Forces.reply
      intro s hs hcut next hleg
      have hlt : (r.erase s).card < k := by
        rw [Finset.card_erase_of_mem hs, ← hr]
        exact Nat.sub_lt (Finset.card_pos.2 ⟨s, hs⟩) Nat.one_pos
      rcases ih _ hlt (r.erase s) rfl next with h1 | h1
      · exact h1
      · exact absurd (OMA.S_mo_81674.Forces.move hs hcut hleg h1) h

theorem OMA.solution : type_of% @OMA.S_mo_81674.main := by
  intro n
  dsimp only
  by_cases h : ∃ first : OMA.S_mo_81674.Line, OMA.S_mo_81674.Legal first (Finset.univ : Finset (OMA.S_mo_81674.Square n)) ∧
      OMA.S_mo_81674.Forces false (Finset.univ : Finset (OMA.S_mo_81674.Square n)) first
  · exact Or.inl h
  · right
    intro first hleg
    rcases Y81674_det n _ Finset.univ rfl first with h1 | h1
    · exact h1
    · exact absurd ⟨first, hleg, h1⟩ h
