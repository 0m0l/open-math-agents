import OMAStatements.S_mo_401217
import Mathlib

-- The fourth vertex is isolated. The half-integer gap between the first
-- two coordinates keeps its score strictly below the maximum at every step.
open OMA.S_mo_401217 Matrix Filter Topology
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401217.main) := by
  intro h
  let A : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, -1, 0; -1, 0, 1, 0; 1, -1, 0, 0; 0, 0, 0, 0]
  let Y : ℕ → Fin 4 → ℝ := Nat.rec ![1 / 2, 0, 0, 0] (fun _ v => v + θ (A.mulVec v))
  have hy (k : ℕ) : (∃ z : ℤ, Y k 0 - Y k 1 = (z : ℝ) + 1 / 2) ∧ Y k 3 = 0 := by
    induction k with
    | zero => exact ⟨⟨0, by norm_num [Y]⟩, rfl⟩
    | succ k ih =>
      obtain ⟨⟨z, hz⟩, h3⟩ := ih
      constructor
      · change ∃ t : ℤ, Y k 0 + θ _ 0 - (Y k 1 + θ _ 1) = t + 1 / 2
        unfold θ
        split <;> split
        · exact ⟨z, by linarith⟩
        · exact ⟨z + 1, by push_cast; linarith⟩
        · exact ⟨z - 1, by push_cast; linarith⟩
        · exact ⟨z, by linarith⟩
      · change Y k 3 + θ (A.mulVec (Y k)) 3 = 0
        rw [h3, zero_add]
        unfold θ
        split
        · rename_i hm
          have : 2 * z = -1 := by
            have := hm 0
            have := hm 1
            have := hm 2
            norm_num [A, mulVec, dotProduct, Fin.sum_univ_four, cons_val_two, cons_val_three] at *
            exact_mod_cast (show (2 : ℝ) * z = -1 by linarith)
          omega
        · rfl
  have hs : A.transpose = -A := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [A]
  have hr : A.mulVec (fun _ => 1) = 0 := by
    funext i
    fin_cases i <;> norm_num [A, mulVec, dotProduct, Fin.sum_univ_four, cons_val_two, cons_val_three]
  have ht := tendsto_pi_nhds.mp (h 4 (by decide) A hs hr Y (fun _ => rfl)) (3 : Fin 4)
  norm_num [Pi.smul_apply, (hy _).2, norm2, Fin.sum_univ_four] at ht
