import OMAReductions.R_oeis_a394227_R2

-- The 66-digit example from OEIS A394227 (Dmitriy Shultsev, 3 Dec 2026),
-- in the least-significant-first order used by Nat.ofDigits.
private def ds : List ℕ :=
  [6, 3, 3, 2, 2, 2, 6, 2, 3, 3, 2, 3, 2, 6, 2, 2, 2, 2, 6, 3, 2, 2,
   3, 2, 6, 2, 2, 6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 3, 6, 2, 6, 2, 3,
   2, 2, 6, 2, 2, 2, 2, 3, 3, 2, 3, 6, 2, 2, 2, 2, 2, 3, 3, 3, 2, 2]

theorem OMA.solution : OMA.R_oeis_a394227_R2.H1 := by
  intro m hm
  refine ⟨Nat.ofDigits 10 ds, lt_of_le_of_lt hm (by decide +kernel), ?_⟩
  unfold OMA.S_oeis_a394227.T
  rw [Nat.digits_ofDigits 10 (by decide) ds (by decide) (fun _ => Nat.succ_ne_zero 1)]
  decide +kernel
