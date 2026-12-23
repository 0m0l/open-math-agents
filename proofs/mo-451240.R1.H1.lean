import OMAReductions.R_mo_451240_R1

/- Credit: @bigdegenenergy. -/

theorem OMA.solution : OMA.R_mo_451240_R1.H1 := by
  unfold OMA.R_mo_451240_R1.H1
  intro H _ _ _ M U
  dsimp only
  intro hsq hM
  let A := H →L[ℂ] H
  let u : A := U.toLinearIsometry.toContinuousLinearMap
  change u * u = 1 at hsq
  change ∀ a : A, a ∈ M ↔ a * u = u * a at hM
  let P : A →L[ℂ] A := (2 : ℂ)⁻¹ •
    (ContinuousLinearMap.id ℂ A + ContinuousLinearMap.mulLeftRight ℂ A u u)
  have hP (a : A) : P a = (2 : ℂ)⁻¹ • (a + u * a * u) := by
    simp [P, ContinuousLinearMap.mulLeftRight_apply]
  have hu : ‖u‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖U x‖ ≤ 1 * ‖x‖
    rw [U.norm_map, one_mul]
  refine ⟨P, ?_, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro a
    have hconj : ‖u * a * u‖ ≤ ‖a‖ := by
      have hleft : ‖u * a‖ ≤ ‖a‖ := (norm_mul_le u a).trans
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hu (norm_nonneg a))
      exact (norm_mul_le (u * a) u).trans (by
        calc
          ‖u * a‖ * ‖u‖ ≤ ‖u * a‖ * 1 := mul_le_mul_of_nonneg_left hu (norm_nonneg _)
          _ ≤ ‖a‖ := by simpa only [mul_one] using hleft)
    rw [hP, norm_smul]
    have ht := (norm_add_le a (u * a * u)).trans (add_le_add_right hconj ‖a‖)
    simp only [norm_inv, Complex.norm_ofNat, one_mul]
    linarith
  · intro a
    apply (hM _).2
    rw [hP, smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
    congr 1
    calc
      a * u + (u * a * u) * u = a * u + u * a := by
        rw [mul_assoc (u * a), hsq, mul_one]
      _ = u * a + u * (u * a * u) := by
        rw [← mul_assoc u (u * a) u, ← mul_assoc u u a, hsq, one_mul, add_comm]
  · intro a ha
    have hc := (hM a).1 ha
    rw [hP, ← hc, mul_assoc a, hsq, mul_one, ← two_smul ℂ a, smul_smul]
    norm_num
