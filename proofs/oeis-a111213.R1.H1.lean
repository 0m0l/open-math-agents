import OMAReductions.R_oeis_a111213_R1
import Mathlib.NumberTheory.PrimesCongruentOne

-- Step oeis-a111213.R1.H1
-- Credit: @KOTATOYADA

theorem OMA.solution : OMA.R_oeis_a111213_R1.H1 := by
  unfold OMA.R_oeis_a111213_R1.H1
  rw [Set.infinite_iff_exists_gt]
  intro B
  obtain ⟨p, hp, hlarge, hmod⟩ :=
    Nat.exists_prime_gt_modEq_one (2 * B + 1) (by decide : 4 ≠ 0)
  change p % 4 = 1 at hmod
  refine ⟨2 * (p / 4), ?_, by omega⟩
  change Even (2 * (p / 4)) ∧ Nat.Prime (2 * (2 * (p / 4)) + 1)
  refine ⟨⟨p / 4, by omega⟩, ?_⟩
  rw [show 2 * (2 * (p / 4)) + 1 = p by omega]
  exact hp
