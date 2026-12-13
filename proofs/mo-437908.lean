import OMAStatements.S_mo_437908

open Matrix Complex Set OMA.S_mo_437908
open scoped Matrix.Norms.Operator

private theorem max_row_norm (A : Mat) :
    ‖A‖ = max (‖A 0 0‖ + ‖A 0 1‖) (‖A 1 0‖ + ‖A 1 1‖) := by
  rw [linfty_opNorm_def]
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  simp [hu, NNReal.coe_max]

private theorem off_diagonal_forces_trace_zero {a b c d e f g h : ℂ}
    (ha : ‖a‖ + ‖b‖ ≤ 1) (hc : ‖c‖ + ‖d‖ ≤ 1)
    (he : ‖e‖ + ‖f‖ ≤ 1) (hg : ‖g‖ + ‖h‖ ≤ 1)
    (hfirst : a * e + b * g = 1) (hsecond : c * f + d * h = 1)
    (hcross : g * a + h * c = 0) (hb : b ≠ 0) :
    a + d = 0 := by
  have heb : ‖e‖ ≤ 1 := by linarith [norm_nonneg f]
  have hgb : ‖g‖ ≤ 1 := by linarith [norm_nonneg h]
  have hnorm := norm_add_le (a * e) (b * g)
  rw [hfirst, norm_one, norm_mul, norm_mul] at hnorm
  have hpart : ‖a‖ * ‖e‖ ≤ ‖a‖ := by
    simpa using mul_le_mul_of_nonneg_left heb (norm_nonneg a)
  have hgap : ‖b‖ * (1 - ‖g‖) = 0 := by
    apply le_antisymm
    · linarith
    · exact mul_nonneg (norm_nonneg b) (sub_nonneg.mpr hgb)
  have hgnorm : ‖g‖ = 1 := by
    rcases mul_eq_zero.mp hgap with hz | hz
    · exact (hb (norm_eq_zero.mp hz)).elim
    · linarith
  have hzero : h = 0 := norm_eq_zero.mp (by linarith [norm_nonneg h])
  have hg0 : g ≠ 0 := by
    intro hgz
    rw [hgz, norm_zero] at hgnorm
    norm_num at hgnorm
  have haz : a = 0 := by
    simp only [hzero, zero_mul, add_zero] at hcross
    exact (mul_eq_zero.mp hcross).resolve_left hg0
  have hcf : ‖c‖ * ‖f‖ = 1 := by
    simpa [hzero, norm_mul] using congrArg norm hsecond
  have hfb : ‖f‖ ≤ 1 := by linarith [norm_nonneg e]
  have hc1 : 1 ≤ ‖c‖ := by
    calc
      1 = ‖c‖ * ‖f‖ := hcf.symm
      _ ≤ ‖c‖ := by simpa using mul_le_mul_of_nonneg_left hfb (norm_nonneg c)
  have hdz : d = 0 := norm_eq_zero.mp (by linarith [norm_nonneg d])
  simp [haz, hdz]

private theorem diagonal_of_contract_inverse {A B : Mat}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) (hAB : A * B = 1) (hBA : B * A = 1)
    (htr : A.trace ≠ 0) : A 0 1 = 0 ∧ A 1 0 = 0 := by
  rw [max_row_norm, max_le_iff] at hA hB
  rw [trace_fin_two] at htr
  have h00 : A 0 0 * B 0 0 + A 0 1 * B 1 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAB 0) 0
  have h11 : A 1 0 * B 0 1 + A 1 1 * B 1 1 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hAB 1) 1
  have h10 : B 1 0 * A 0 0 + B 1 1 * A 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hBA 1) 0
  have h01 : B 0 0 * A 0 1 + B 0 1 * A 1 1 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hBA 0) 1
  constructor
  · by_contra hz
    exact htr (off_diagonal_forces_trace_zero hA.1 hA.2 hB.1 hB.2 h00 h11 h10 hz)
  · by_contra hz
    have hz' := off_diagonal_forces_trace_zero
      (a := A 1 1) (b := A 1 0) (c := A 0 1) (d := A 0 0)
      (e := B 1 1) (f := B 1 0) (g := B 0 1) (h := B 0 0)
      (by simpa only [add_comm] using hA.2) (by simpa only [add_comm] using hA.1)
      (by simpa only [add_comm] using hB.2) (by simpa only [add_comm] using hB.1)
      (by simpa only [add_comm] using h11) (by simpa only [add_comm] using h00)
      (by simpa only [add_comm] using h01) hz
    exact htr (by simpa only [add_comm] using hz')

private noncomputable def probe : Mat := !![1, 0; 0, I]

private noncomputable def probeInv : Mat := !![1, 0; 0, -I]

private noncomputable def conjugate (u : Matˣ) (A : Mat) : Mat :=
  ((u⁻¹ : Matˣ) : Mat) * A * (u : Mat)

private theorem conjugate_mul (u : Matˣ) (A B : Mat) :
    conjugate u A * conjugate u B = conjugate u (A * B) := by
  simp only [conjugate]
  calc
    ((↑(u⁻¹ : Matˣ) : Mat) * A * ↑u) * ((↑(u⁻¹ : Matˣ) : Mat) * B * ↑u) =
        (↑(u⁻¹ : Matˣ) : Mat) * A * ((u : Mat) * (↑(u⁻¹ : Matˣ) : Mat)) * B * ↑u := by
      simp only [mul_assoc]
    _ = _ := by simp [mul_assoc]

private theorem conj_trace (u : Matˣ) (A : Mat) : (conjugate u A).trace = A.trace := by
  have h : (u : Mat) * (↑(u⁻¹ : Matˣ) : Mat) = 1 := u.val_inv
  rw [conjugate, trace_mul_comm, ← mul_assoc, h, one_mul]

private theorem conj_det (u : Matˣ) (A : Mat) : (conjugate u A).det = A.det := by
  have h : (u : Mat) * (↑(u⁻¹ : Matˣ) : Mat) = 1 := u.val_inv
  have hd := congrArg Matrix.det h
  rw [det_mul, det_one] at hd
  simp only [conjugate, det_mul]
  calc
    _ = ((u : Mat).det * ((↑(u⁻¹ : Matˣ) : Mat)).det) * A.det := by ring
    _ = _ := by rw [hd, one_mul]

private noncomputable def invariant (u : Matˣ) : ℝ :=
  ((conjugate u probe) 0 0).re

private theorem invariant_discrete {u : Matˣ} (hu : quasi u) :
    invariant u = 1 ∨ invariant u = 0 := by
  let A := conjugate u probe
  let B := conjugate u probeInv
  have hA : ‖A‖ ≤ 1 := by
    change ‖conjugate u probe‖ ≤ 1
    rw [show ‖conjugate u probe‖ = ‖probe‖ from hu probe, max_row_norm]
    simp [probe]
  have hB : ‖B‖ ≤ 1 := by
    change ‖conjugate u probeInv‖ ≤ 1
    rw [show ‖conjugate u probeInv‖ = ‖probeInv‖ from hu probeInv, max_row_norm]
    simp [probeInv]
  have hAB : A * B = 1 := by
    change conjugate u probe * conjugate u probeInv = 1
    rw [conjugate_mul, show probe * probeInv = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [probe, probeInv, Matrix.mul_apply, Fin.sum_univ_two]]
    change (↑(u⁻¹ : Matˣ) : Mat) * 1 * ↑u = 1
    simp
  have hBA : B * A = 1 := by
    change conjugate u probeInv * conjugate u probe = 1
    rw [conjugate_mul, show probeInv * probe = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [probe, probeInv, Matrix.mul_apply, Fin.sum_univ_two]]
    change (↑(u⁻¹ : Matˣ) : Mat) * 1 * ↑u = 1
    simp
  have ht : A.trace = 1 + I := by rw [show A = conjugate u probe from rfl, conj_trace]; simp [probe]
  have hd : A.det = I := by rw [show A = conjugate u probe from rfl, conj_det]; simp [probe]
  have htrace : A.trace ≠ 0 := by
    rw [ht]
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
  obtain ⟨h01, h10⟩ := diagonal_of_contract_inverse hA hB hAB hBA htrace
  rw [trace_fin_two] at ht
  rw [det_fin_two, h01, zero_mul, sub_zero] at hd
  have hf : (A 0 0 - 1) * (A 0 0 - I) = 0 := by
    linear_combination A 0 0 * ht - hd
  rcases mul_eq_zero.mp hf with he | he
  · left
    change (A 0 0).re = 1
    rw [sub_eq_zero.mp he, one_re]
  · right
    change (A 0 0).re = 0
    rw [sub_eq_zero.mp he, I_re]

private noncomputable def rotationMatrix (t : ℝ) : Mat :=
  !![(Real.cos t : ℂ), -(Real.sin t : ℂ); (Real.sin t : ℂ), (Real.cos t : ℂ)]

private theorem rotationMatrix_mul_transpose (t : ℝ) : rotationMatrix t * (rotationMatrix t)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotationMatrix, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two] <;> ring

private noncomputable def rotationMatrixUnit (t : ℝ) : Matˣ :=
  ⟨rotationMatrix t, (rotationMatrix t)ᵀ, rotationMatrix_mul_transpose t,
    mul_eq_one_comm.mp (rotationMatrix_mul_transpose t)⟩

private theorem continuous_rotationMatrixUnit : Continuous rotationMatrixUnit := by
  have hr : Continuous rotationMatrix := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [rotationMatrix] <;> fun_prop
  exact Units.continuous_iff.mpr ⟨hr, hr.matrix_transpose⟩

private theorem rotationMatrixUnit_zero : rotationMatrixUnit 0 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotationMatrixUnit, rotationMatrix]

private theorem turn_val : (rotationMatrixUnit (Real.pi / 2) : Mat) = !![0, -1; 1, 0] := by
  simp [rotationMatrixUnit, rotationMatrix]

private theorem turn_inv : ((rotationMatrixUnit (Real.pi / 2))⁻¹ : Matˣ).val = !![0, 1; -1, 0] := by
  change (rotationMatrix (Real.pi / 2))ᵀ = _
  rw [show rotationMatrix (Real.pi / 2) = !![0, -1; 1, 0] from turn_val]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem turn_conjugate (A : Mat) :
    conjugate (rotationMatrixUnit (Real.pi / 2)) A = !![A 1 1, -A 1 0; -A 0 1, A 0 0] := by
  rw [conjugate, turn_val, turn_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

private theorem turn_quasi : quasi (rotationMatrixUnit (Real.pi / 2)) := by
  intro A
  change ‖conjugate (rotationMatrixUnit (Real.pi / 2)) A‖ = ‖A‖
  rw [turn_conjugate, max_row_norm, max_row_norm]
  simp [max_comm, add_comm]

private theorem invariant_continuous : Continuous invariant := by
  apply Complex.continuous_re.comp
  have hc : Continuous fun u : Matˣ => conjugate u probe :=
    (Units.continuous_coe_inv.matrix_mul continuous_const).matrix_mul Units.continuous_val
  exact hc.matrix_elem 0 0

theorem OMA.solution : type_of% @OMA.S_mo_437908.main := by
  rintro ⟨H, hc, _, hQ, hfix⟩
  let R : Matˣ → Matˣ := fun u => H (1, u)
  let v : ℝ → ℝ := fun t => invariant (R (rotationMatrixUnit t))
  have hv : Continuous v :=
    invariant_continuous.comp ((hc.comp (continuous_const.prodMk continuous_id)).comp
      continuous_rotationMatrixUnit)
  have hq1 : quasi (1 : Matˣ) := by intro A; simp
  have hv0 : v 0 = 1 := by
    dsimp only [v, R]
    rw [rotationMatrixUnit_zero, hfix 1 1 hq1]
    simp [invariant, conjugate, probe]
  have hv1 : v (Real.pi / 2) = 0 := by
    dsimp only [v, R]
    rw [hfix 1 _ turn_quasi]
    simp [invariant, turn_conjugate, probe]
  have hmid : (1 / 2 : ℝ) ∈ Icc (v (Real.pi / 2)) (v 0) := by
    rw [hv0, hv1]
    norm_num
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (by positivity : 0 ≤ Real.pi / 2)
    hv.continuousOn hmid
  rcases invariant_discrete (hQ (rotationMatrixUnit t)) with h | h
  · change v t = 1 at h
    linarith
  · change v t = 0 at h
    linarith
