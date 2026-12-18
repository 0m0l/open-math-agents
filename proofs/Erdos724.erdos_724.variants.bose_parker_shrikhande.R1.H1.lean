import OMAReductions.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1
open Fin.CommRing in
theorem OMA.solution : OMA.R_Erdos724_erdos_724_variants_bose_parker_shrikhande_R1.H1 := by
  rintro n ⟨k, rfl⟩ h3
  have u : ((k : Fin (2 * k + 1)) + 1) * 2 = 1 := by
    simpa using (by rw [show (k + 1) * 2 = 2 * k + 1 + 1 by ring]; simp : (((k + 1) * 2 : ℕ) : Fin (2 * k + 1)) = 1)
  refine ⟨⟨fun i j => i + j, fun i a b h => add_left_cancel h, fun j a b (h : a + j = b + j) => add_right_cancel h⟩,
    ⟨fun i j => i + 2 * j, fun i a b h => by simpa [← mul_assoc, u] using congrArg (((k : Fin _) + 1) * ·) (add_left_cancel h), fun j a b (h : a + 2 * j = b + 2 * j) => add_right_cancel h⟩, fun h => ?_, fun ⟨i, j⟩ ⟨a, b⟩ h => ?_⟩
  · have := congrArg (fun L => L.mat 0 1) h
    simp [Fin.ext_iff] at this
    rw [Nat.mod_eq_of_lt, Nat.mod_eq_of_lt] at this <;> omega
  · simp at h
    have : j = b := by linear_combination h.2 - h.1
    subst this
    simpa using h.1
