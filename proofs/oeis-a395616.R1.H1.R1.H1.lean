import OMAReductions.R_oeis_a395616_R1_H1_R1

open OMA.S_oeis_a395616

def sig : Equiv.Perm (ZMod (2 ^ 1)) := Equiv.swap 0 1

theorem OMA.solution : OMA.R_oeis_a395616_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  have hall : ∀ x : ZMod (2^1), x = 0 ∨ x = 1 := by decide
  have hgood : Good 1 sig := by
    refine ⟨Equiv.Perm.isCycle_swap (by decide), ?_, ?_⟩
    · ext x
      simp only [Finset.mem_univ, iff_true, Equiv.Perm.mem_support]
      rcases hall x with rfl | rfl <;> decide
    · intro i
      rcases hall i with rfl | rfl
      · left; decide
      · right; decide
  unfold a
  rw [Nat.card_pos_iff]
  exact ⟨⟨⟨sig, hgood⟩⟩, inferInstance⟩
