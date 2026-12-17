import OMAReductions.R_Erdos828_erdos_828_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos828_erdos_828_R2_H2_R1.H1 := by
  intro h a ha hneg
  obtain ⟨k, hk⟩ : ∃ k : ℕ, a = -(k : ℤ) := ⟨a.natAbs, by omega⟩
  subst hk
  have hkodd : Odd k := (Int.odd_coe_nat k).mp (odd_neg.mp ha)
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hN, hkn, hodd, hdvd⟩ := h k hkodd (N + 1)
  refine ⟨n, ⟨hodd, ?_⟩, by omega⟩
  have heq : (n : ℤ) + -(k : ℤ) = ((n - k : ℕ) : ℤ) := by omega
  rw [heq]
  exact Int.natCast_dvd_natCast.mpr hdvd
