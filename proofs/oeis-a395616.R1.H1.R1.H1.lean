import OMAReductions.R_oeis_a395616_R1_H1_R1
import Mathlib

-- Credit: @jeonbik

open OMA.S_oeis_a395616

theorem OMA.solution : OMA.R_oeis_a395616_R1_H1_R1.H1 := by
  intro n _ hn
  subst hn
  have hgood : Good 1 (Equiv.swap (0 : ZMod (2 ^ 1)) 1) := by
    refine ⟨Equiv.Perm.isCycle_swap (by decide), ?_, ?_⟩
    · rw [Equiv.Perm.support_swap (by decide)]
      decide
    · decide
  have : Nonempty {σ : Equiv.Perm (ZMod (2 ^ 1)) // Good 1 σ} := ⟨⟨_, hgood⟩⟩
  exact Nat.card_pos
