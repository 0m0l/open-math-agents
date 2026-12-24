import OMAReductions.R_Erdos1029_erdos_1029_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H2_R2.H1 := by
  intro f ε K S hstep hsum k m hk hkm
  have key : ∀ m, k ≤ m → f k ≤ Real.exp (∑ j ∈ Finset.Ico k m, ε j) * f m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      obtain ⟨-, -, hle⟩ := hstep m (by omega)
      rw [Finset.sum_Ico_succ_top hm, Real.exp_add, mul_assoc]
      exact ih.trans (by gcongr)
  have hfm : 0 ≤ f m := (hstep m (by omega)).1
  exact (key m hkm).trans (by
    gcongr
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hk)
      fun j hj _ => (hstep j (Finset.mem_Ico.mp hj).1).2.1).trans (hsum m (by omega)))
