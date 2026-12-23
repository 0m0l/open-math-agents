import OMAStatements.S_mo_441855
import Mathlib
open OMA.S_mo_441855
private noncomputable def F (p : V × V) : V := ‖p.2‖⁻¹ • p.2
private theorem good : Sol F := by
  constructor
  · apply ContDiffOn.smul (f := fun p : V × V => ‖p.2‖⁻¹) _ contDiff_snd.contDiffOn
    apply ContDiffOn.inv (f := fun p : V × V => ‖p.2‖)
    · exact contDiff_snd.contDiffOn.norm ℝ (fun x hx => hx)
    · exact fun x hx => norm_ne_zero_iff.mpr hx
  · intro c d hd
    simp [F, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hd]
theorem OMA.solution : type_of% @OMA.S_mo_441855.main := by
  refine ⟨F, fun p => -F p, good, ⟨good.1.neg, ?_⟩, ?_⟩
  · intro c d hd
    obtain ⟨a,b,e⟩ := good.2 c d hd
    exact ⟨by simpa using a, by simp [b], fun R hr => by simp [e R hr]⟩
  · rintro ⟨h,hh⟩
    let d : V := EuclideanSpace.single 2 1
    have hd : ‖d‖ = 1 := by simp [d]
    have dn : d ≠ 0 := by intro he; simp [he] at hd
    obtain ⟨hc,he⟩ := hh 0 d dn
    let k : M := !![Complex.I,0;0,-Complex.I]
    have hk : k ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      constructor
      · apply Matrix.mem_unitaryGroup_iff.mpr
        ext i j; fin_cases i <;> fin_cases j <;> simp [k, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
      · simp [k, Matrix.det_fin_two]
    have hc' := congrArg (fun m : M => m 0 1) (hc ⟨k,hk⟩).eq
    have he' := congrArg (fun m : M => m 0 0) he
    simp [k, Matrix.mul_apply, Fin.sum_univ_two] at hc'
    simp [F, hd, pauli, d, EuclideanSpace.single_apply, Matrix.mul_apply, Fin.sum_univ_two] at he'
    let u := h (0,d)
    have hz : (u : M) 0 1 = 0 := by
      change -((u : M) 0 1 * Complex.I) = Complex.I * (u : M) 0 1 at hc'
      apply (mul_eq_zero.mp (show (u : M) 0 1 * Complex.I = 0 by linear_combination -hc' / 2)).resolve_right Complex.I_ne_zero
    have hz' : (u : M) 0 0 = 0 := by linear_combination he' / 2
    have hu := congrArg (fun m : M => m 0 0) (Unitary.coe_mul_star_self u)
    simp [Matrix.mul_apply, Fin.sum_univ_two, hz, hz'] at hu
