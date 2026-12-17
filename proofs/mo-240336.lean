import OMAStatements.S_mo_240336
import Mathlib
-- Credit: @pankajarm

open Matrix

theorem OMA.x207w6_pow5 (a b c e : ℂ) :
    (!![a, b; c, e] : Matrix (Fin 2) (Fin 2) ℂ) ^ 5 =
      !![(a+e)^4 - 3*(a+e)^2*(a*e-b*c) + (a*e-b*c)^2, 0; 0,
          (a+e)^4 - 3*(a+e)^2*(a*e-b*c) + (a*e-b*c)^2] * !![a, b; c, e] +
      !![-(a*e-b*c)*((a+e)^3 - 2*(a+e)*(a*e-b*c)), 0; 0,
          -(a*e-b*c)*((a+e)^3 - 2*(a+e)*(a*e-b*c))] := by
  simp only [pow_succ, pow_zero, one_mul, Matrix.mul_fin_two, Matrix.one_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem OMA.x207w6_key (M N Ninv : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ)
    (hNN' : Ninv * N = 1) (hd : M.det ≠ 0)
    (hns : M ∉ Set.range (scalar (Fin 2)))
    (h5 : M ^ 5 ∈ Set.range (scalar (Fin 2)))
    (hc : N * M * Ninv * scalar (Fin 2) z = M ^ 2) : False := by
  have hs : scalar (Fin 2) z = z • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hs, Matrix.mul_smul, Matrix.mul_one] at hc
  have htr : Matrix.trace (N * M * Ninv) = Matrix.trace M := by
    rw [Matrix.trace_mul_cycle, hNN', Matrix.one_mul]
  have hdet : Matrix.det (N * M * Ninv) = Matrix.det M := by
    have h1 := congrArg Matrix.det hNN'
    rw [Matrix.det_mul, Matrix.det_one] at h1
    rw [Matrix.det_mul, Matrix.det_mul]
    linear_combination (Matrix.det M) * h1
  have htr2 := congrArg Matrix.trace hc
  have hdet2 := congrArg Matrix.det hc
  rw [Matrix.trace_smul, htr, smul_eq_mul] at htr2
  rw [Matrix.det_smul, hdet] at hdet2
  obtain ⟨w, hw⟩ := h5
  rw [Matrix.eta_fin_two M] at hd hns hw htr2 hdet2
  set a := M 0 0
  set b := M 0 1
  set c := M 1 0
  set e := M 1 1
  rw [OMA.x207w6_pow5] at hw
  set t := a + e with ht
  set d := a * e - b * c with hdd
  have hdet' : Matrix.det !![a, b; c, e] = d := by rw [Matrix.det_fin_two_of]
  have htr' : Matrix.trace !![a, b; c, e] = t := by
    rw [Matrix.trace_fin_two_of]
  rw [hdet'] at hd hdet2
  rw [htr'] at htr2
  have hsq : (!![a, b; c, e] : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = !![a*a+b*c, a*b+b*e; c*a+e*c, c*b+e*e] := by
    rw [pow_two, Matrix.mul_fin_two]
  rw [hsq, Matrix.trace_fin_two_of] at htr2
  rw [hsq, Matrix.det_fin_two_of] at hdet2
  simp only [Fintype.card_fin] at hdet2
  -- htr2 : z * t = trace of square ; hdet2 : z^2 * d = det of square
  have hB1 : z * t = t ^ 2 - 2 * d := by rw [htr2, ht, hdd]; ring
  have hB2 : z ^ 2 * d = d ^ 2 := by rw [hdet2, hdd]; ring
  have hz : z ^ 2 = d := by
    have : d * (z ^ 2 - d) = 0 := by linear_combination hB2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hd
    · linear_combination h
  have hB : t ^ 2 * d = (t ^ 2 - 2 * d) ^ 2 := by
    rw [← hB1]; linear_combination (-t ^ 2) * hz
  -- p5 = 0
  set p := t ^ 4 - 3 * t ^ 2 * d + d ^ 2 with hp
  have hA : p = 0 := by
    have e01 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 1) hw
    have e10 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 1 0) hw
    have e00 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 0 0) hw
    have e11 := congrArg (fun X : Matrix (Fin 2) (Fin 2) ℂ => X 1 1) hw
    simp at e01 e10 e00 e11
    by_contra hp0
    apply hns
    refine ⟨a, ?_⟩
    have hb : b = 0 := e01.resolve_left hp0
    have hc0 : c = 0 := e10.resolve_left hp0
    have hae : e = a := by
      have : p * (e - a) = 0 := by linear_combination e00 - e11
      exact (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hp0))
    rw [hb, hc0, hae]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have h2 : d * (2 * t ^ 2 - 3 * d) = 0 := by linear_combination hA + hB
  have h3 : 2 * t ^ 2 = 3 * d := by
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hd
    · linear_combination h
  have h4 : d ^ 2 = 0 := by linear_combination (-4/5 : ℂ) * hA + (1/5 : ℂ) * (2 * t ^ 2 - 3 * d) * h3
  exact hd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h4)

/-- Multiplication by 2 on `Fin 5`. -/
def OMA.x207w6_h : Equiv.Perm (Fin 5) where
  toFun i := 2 * i
  invFun i := 3 * i
  left_inv := by decide
  right_inv := by decide

theorem OMA.x207w6_rel :
    OMA.x207w6_h * finRotate 5 * OMA.x207w6_h⁻¹ = finRotate 5 ^ 2 := by decide

theorem OMA.x207w6_pow : finRotate 5 ^ 5 = 1 := by decide

theorem OMA.x207w6_ne : finRotate 5 ≠ 1 := by decide

theorem OMA.x207w6_det_ne (G : Matrix.GeneralLinearGroup (Fin 2) ℂ) : G.val.det ≠ 0 := by
  have h1 := congrArg Matrix.det G.mul_inv
  rw [Matrix.det_mul, Matrix.det_one] at h1
  exact left_ne_zero_of_mul_eq_one h1

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_240336.main) := by
  rintro ⟨φ, hφ⟩
  obtain ⟨G, hG⟩ := QuotientGroup.mk_surjective (φ (finRotate 5))
  obtain ⟨K, hK⟩ := QuotientGroup.mk_surjective (φ OMA.x207w6_h)
  have h5 : G ^ 5 ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, hG, ← map_pow, OMA.x207w6_pow,
      map_one]
  have hns : G ∉ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
    intro hc
    have h1 : φ (finRotate 5) = φ 1 := by
      rw [← hG, map_one]; exact (QuotientGroup.eq_one_iff G).mpr hc
    exact OMA.x207w6_ne (hφ h1)
  have hconj : (K * G * K⁻¹)⁻¹ * G ^ 2 ∈ Subgroup.center (Matrix.GeneralLinearGroup (Fin 2) ℂ) := by
    rw [← QuotientGroup.eq]
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_pow,
      hG, hK, ← map_inv, ← map_mul, ← map_mul, ← map_pow, OMA.x207w6_rel]
  rw [Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at h5 hns hconj
  obtain ⟨z, hz⟩ := hconj
  have hc : K.val * G.val * (K⁻¹).val * scalar (Fin 2) z = G.val ^ 2 := by
    rw [hz]
    have : K * G * K⁻¹ * ((K * G * K⁻¹)⁻¹ * G ^ 2) = G ^ 2 := by group
    have := congrArg Units.val this
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using this
  have hKK : (K⁻¹).val * K.val = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  exact OMA.x207w6_key G.val K.val (K⁻¹).val z hKK (OMA.x207w6_det_ne G)
    (by simpa using hns) (by simpa [Units.val_pow_eq_pow_val] using h5) hc
