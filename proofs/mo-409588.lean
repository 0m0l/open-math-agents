import OMAStatements.S_mo_409588
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

namespace OMA.IrrFlowProof

open OMA.S_mo_409588

private theorem exp_period {t : ℝ} (h : Complex.exp (Complex.I * (t : ℂ)) = 1) :
    ∃ n : ℤ, t = (n : ℝ) * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  refine ⟨n, ?_⟩
  have he := congrArg Complex.im hn
  simpa [Complex.mul_im, Complex.mul_re] using he

private theorem outside :
    ((1 : ℂ), (-1 : ℂ)) ∉ Set.range (fun t : ℝ => irrFlow t (1, 1)) := by
  rintro ⟨t, ht⟩
  have h₁ : Complex.exp (Complex.I * (t : ℂ)) = 1 := by
    simpa [irrFlow] using congrArg Prod.fst ht
  have h₂ : Complex.exp (Complex.I * ((Real.sqrt 2 * t : ℝ) : ℂ)) = -1 := by
    simpa [irrFlow] using congrArg Prod.snd ht
  have hs : Complex.exp (Complex.I * ((2 * (Real.sqrt 2 * t) : ℝ) : ℂ)) = 1 := by
    rw [two_mul, Complex.ofReal_add, mul_add, Complex.exp_add, h₂]
    norm_num
  obtain ⟨n, hn⟩ := exp_period h₁
  obtain ⟨m, hm⟩ := exp_period hs
  have hn₀ : n ≠ 0 := by
    intro hz
    have ht₀ : t = 0 := by simpa [hz] using hn
    norm_num [ht₀] at h₂
  have hb : (2 * n : ℤ) ≠ 0 := mul_ne_zero (by decide) hn₀
  apply (irrational_iff_ne_rational _).mp irrational_sqrt_two m (2 * n) hb
  apply (eq_div_iff (by exact_mod_cast hb)).mpr
  push_cast
  apply mul_right_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
  calc
    Real.sqrt 2 * (2 * (n : ℝ)) * (2 * Real.pi)
        = 2 * (Real.sqrt 2 * ((n : ℝ) * (2 * Real.pi))) := by ring
    _ = m * (2 * Real.pi) := by rw [← hn, hm]

private theorem inOrbitClosure :
    ((1 : ℂ), (-1 : ℂ)) ∈ closure (Set.range (fun t : ℝ => irrFlow t (1, 1))) := by
  let a : ℝ := Real.sqrt 2 * (2 * Real.pi)
  have hp : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hd : DenseRange (fun n : ℤ => n • (a : AddCircle (2 * Real.pi))) := by
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    simpa [a, hp] using irrational_sqrt_two
  let f : AddCircle (2 * Real.pi) → ℂ × ℂ :=
    fun θ => (1, (Real.Angle.toCircle θ : ℂ))
  have hf : Continuous f := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous (fun t : ℝ => ((1 : ℂ), (Circle.exp t : ℂ)))
    exact continuous_const.prodMk (continuous_subtype_val.comp Circle.exp.continuous)
  have hval (x : ℝ) : f (x : AddCircle (2 * Real.pi)) = (1, Complex.exp ((x : ℂ) * Complex.I)) := rfl
  have hπ : f (Real.pi : AddCircle (2 * Real.pi)) = (1, -1) := by
    rw [hval, Complex.exp_pi_mul_I]
  rw [← hπ]
  refine closure_mono ?_ (image_closure_subset_closure_image hf
    ⟨(Real.pi : AddCircle (2 * Real.pi)), hd (Real.pi : AddCircle (2 * Real.pi)), rfl⟩)
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  refine ⟨(n : ℝ) * (2 * Real.pi), ?_⟩
  change irrFlow ((n : ℝ) * (2 * Real.pi)) (1, 1) =
    f (n • (a : AddCircle (2 * Real.pi)))
  rw [← AddCircle.coe_zsmul (p := 2 * Real.pi) (n := n) (x := a), hval]
  simp only [irrFlow, mul_one]
  have hfirst :
      Complex.I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
  have hsecond : Real.sqrt 2 * ((n : ℝ) * (2 * Real.pi)) = n • a := by
    rw [zsmul_eq_mul]
    dsimp [a]
    ring
  rw [hfirst, Complex.exp_int_mul_two_pi_mul_I, hsecond, mul_comm Complex.I]

end OMA.IrrFlowProof

theorem OMA.solution : type_of% @OMA.S_mo_409588.main := by
  open OMA.S_mo_409588 in
  refine ⟨?_, ?_, OMA.IrrFlowProof.outside, OMA.IrrFlowProof.inOrbitClosure, ?_⟩
  · intro p
    simp [irrFlow]
  · intro s t p
    simp [irrFlow, mul_add, Complex.exp_add, mul_assoc]
  · intro h
    exact OMA.IrrFlowProof.outside (h.closure_eq ▸ OMA.IrrFlowProof.inOrbitClosure)
