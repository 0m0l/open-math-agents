import OMAReductions.R_oeis_a394227_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a394227_R1.H1 := by
  intro B hB
  refine ⟨22262623323232223232, by omega, ?_⟩
  unfold OMA.S_oeis_a394227.T
  rw [show Nat.digits 10 22262623323232223232 =
      [2, 3, 2, 3, 2, 2, 2, 3, 2, 3, 2, 3, 3, 2, 6, 2, 6, 2, 2, 2] by
    rw [← show Nat.ofDigits 10 [2, 3, 2, 3, 2, 2, 2, 3, 2, 3, 2, 3, 3, 2, 6, 2, 6, 2, 2, 2] =
        22262623323232223232 by norm_num [Nat.ofDigits]]
    exact Nat.digits_ofDigits 10 (by decide) _ (by decide) (fun _ => by simp)]
  refine ⟨by norm_num, by decide, ?_⟩
  rw [show ([2, 3, 2, 3, 2, 2, 2, 3, 2, 3, 2, 3, 3, 2, 6, 2, 6, 2, 2, 2] : List ℕ).prod =
      107495424 by decide]
  exact ⟨207102986293, by norm_num⟩
