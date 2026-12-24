import OMAReductions.R_oeis_a319476_R1_H2_R1
import Mathlib

-- Step oeis-a319476.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a319476.R1.H2.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.AuxStep

open OMA.S_oeis_a319476

def dd (x u y v : Fin 9) : ℤ :=
  ((x.val : ℤ)-u.val)^2 + ((y.val : ℤ)-v.val)^2

def samples (a b c d e : Fin 9) : Finset ℤ :=
  {dd 0 1 a b, dd 0 2 a c, dd 0 4 a d, dd 0 8 a e,
   dd 1 2 b c, dd 1 4 b d, dd 1 8 b e,
   dd 2 4 c d, dd 2 8 c e, dd 4 8 d e}

abbrev distinct5 (a b c d e : Fin 9) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e

theorem sample_lower : ∀ a b c d e : Fin 9, distinct5 a b c d e → 5 ≤ (samples a b c d e).card := by
  decide +kernel

theorem dd_mem (σ : Equiv.Perm (Fin 9)) (i j : Fin 9) (h : i ≠ j) :
    dd i j (σ i) (σ j) ∈ dists 9 σ :=
  Finset.mem_image.2 ⟨(i, j), by simpa, rfl⟩

theorem perm_lower (σ : Equiv.Perm (Fin 9)) : 5 ≤ (dists 9 σ).card :=
  (sample_lower (σ 0) (σ 1) (σ 2) (σ 4) (σ 8) (by simp [distinct5])).trans
    (Finset.card_le_card (by simp [samples, Finset.insert_subset_iff, dd_mem]))

end OMA.AuxStep

theorem OMA.solution : OMA.R_oeis_a319476_R1_H2_R1.H1 := by
  exact Finset.le_min' _ _ _ (by simp [OMA.AuxStep.perm_lower])
