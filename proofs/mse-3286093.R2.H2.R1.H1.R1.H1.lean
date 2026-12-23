import OMAReductions.R_mse_3286093_R2_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_mse_3286093_R2_H2_R1_H1_R1.H1 := by
  intro m n b hm hlt hmn h5 _ _ h2m h2n _ _
  have sep : ∀ i : Fin 12, ∀ j : Fin 60, 2 < 2*i.val → 2*i.val ≤ 2*j.val →
      2*j.val < 5*(2*i.val) →
      let x := OMA.S_mse_3286093.L (2*i.val) (2*j.val)
      let k := Nat.log 2 (x-1)
      OMA.S_mse_3286093.L 2 k < x ∧ x < OMA.S_mse_3286093.L 2 (k+1) := by
    decide +kernel
  have bound := sep ⟨m/2, by omega⟩ ⟨n/2, by omega⟩
  dsimp only at bound
  rw [show 2*(m/2) = m by omega, show 2*(n/2) = n by omega] at bound
  obtain ⟨lo,hi⟩ := bound hm hmn h5
  have mono : Monotone (OMA.S_mse_3286093.L 2) := by
    intro x y hxy
    exact Nat.add_le_add (Nat.pow_le_pow_right (by decide : 0 < 2) hxy)
      (Nat.pow_le_pow_left hxy 2)
  rcases Nat.lt_or_ge (Nat.log 2 (OMA.S_mse_3286093.L m n - 1)) b with h|h
  · exact ne_of_gt (hi.trans_le (mono h))
  · exact ne_of_lt ((mono h).trans_lt lo)
