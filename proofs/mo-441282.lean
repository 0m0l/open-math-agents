import OMAStatements.S_mo_441282

namespace OMA.P_mo_441282

open OMA.S_mo_441282 MeasureTheory

private lemma deriv_donaldson_eq_integral
    {S E : Type} [MeasurableSpace S] (μ : Measure S)
    [AddCommGroup E] [Module ℝ E]
    (ω : E → E → E → ℝ) (f a b c : S → E)
    (hdom : DomDiffParam μ ω f a b c) :
    Integrable (fun s => dirDerivForm ω (f s) (a s) (b s) (c s)) μ ∧
    deriv (fun t : ℝ => donaldsonForm μ ω (fun s => f s + t • a s) b c) 0 =
      ∫ s, dirDerivForm ω (f s) (a s) (b s) (c s) ∂μ := by
  rcases hdom with ⟨nhd, F', bound, hnhd, hF_meas, hF_int, hF'_meas, h_bound, hbound_int, h_diff⟩
  have hF0_int : Integrable (fun s => ω (f s + (0 : ℝ) • a s) (b s) (c s)) μ := by
    simpa [zero_smul, add_zero] using hF_int
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t s => ω (f s + t • a s) (b s) (c s))
    (F' := F') (bound := bound) (x₀ := (0 : ℝ))
    hnhd hF_meas hF0_int hF'_meas h_bound hbound_int h_diff
  have h0_mem : (0 : ℝ) ∈ nhd := mem_of_mem_nhds hnhd
  have hae : F' 0 =ᵐ[μ] fun s => dirDerivForm ω (f s) (a s) (b s) (c s) := by
    filter_upwards [h_diff] with s hs
    exact (hs 0 h0_mem).deriv.symm
  refine ⟨hres.1.congr hae, ?_⟩
  simp only [donaldsonForm]
  have hderiv : deriv (fun t : ℝ => ∫ s, ω (f s + t • a s) (b s) (c s) ∂μ) 0 = ∫ s, F' 0 s ∂μ :=
    hres.2.deriv
  rw [hderiv]
  exact integral_congr_ae hae

end OMA.P_mo_441282

theorem OMA.solution : type_of% @OMA.S_mo_441282.main := by
  intro S E _ μ _ _ ω f u v w hu hv hw
  have h1 := OMA.P_mo_441282.deriv_donaldson_eq_integral μ ω f u v w hu
  have h2 := OMA.P_mo_441282.deriv_donaldson_eq_integral μ ω f v u w hv
  have h3 := OMA.P_mo_441282.deriv_donaldson_eq_integral μ ω f w u v hw
  have hEq : OMA.S_mo_441282.extDerivDonaldson μ ω f u v w =
      ∫ s, OMA.S_mo_441282.extDerivForm ω (f s) (u s) (v s) (w s) ∂μ := by
    unfold OMA.S_mo_441282.extDerivDonaldson OMA.S_mo_441282.extDerivForm
    rw [h1.2, h2.2, h3.2]
    rw [← MeasureTheory.integral_sub h1.1 h2.1]
    exact (MeasureTheory.integral_add (h1.1.sub h2.1) h3.1).symm
  refine ⟨hEq, fun hclosed => ?_⟩
  rw [hEq]
  simp [hclosed]
