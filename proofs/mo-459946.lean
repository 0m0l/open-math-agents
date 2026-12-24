import OMAStatements.S_mo_459946

open OMA.S_mo_459946
open scoped Manifold ContDiff Quaternion
open Metric Set

noncomputable section

namespace OMA.Aux

theorem smooth_lift {E' H' W V : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] [TopologicalSpace H']
    [TopologicalSpace W] [ChartedSpace H' W] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V]
    (I : ModelWithCorners ℝ E' H') [IsManifold I ∞ W]
    (J : W → V) (hJ : ContMDiff I 𝓘(ℝ, V) ∞ J)
    (hinj : ∀ w, Function.Injective (mfderiv I 𝓘(ℝ, V) J w))
    (F : W → V) (hF : ContMDiff I 𝓘(ℝ, V) ∞ F) (X : ∀ w : W, TangentSpace I w)
    (hX : ∀ w, mfderiv I 𝓘(ℝ, V) J w (X w) = F w) :
    ContMDiff I I.tangent ∞ (fun w => (⟨w, X w⟩ : TangentBundle I W)) := by
  intro x₀
  refine (Bundle.contMDiffAt_section x₀).2 ?_
  let A : W → E' →L[ℝ] V := inTangentCoordinates I 𝓘(ℝ, V) id J (mfderiv I 𝓘(ℝ, V) J) x₀
  have hA : ContMDiffAt I 𝓘(ℝ, E' →L[ℝ] V) ∞ A x₀ := (hJ x₀).mfderiv_const (by simp)
  let T : W → E' := fun x => (trivializationAt E' (TangentSpace I) x₀ ⟨x, X x⟩).2
  have hsrc : ∀ᶠ x in nhds x₀, x ∈ (chartAt H' x₀).source := chart_source_mem_nhds H' x₀
  have hT : ∀ x ∈ (chartAt H' x₀).source, T x = mfderiv I 𝓘(ℝ, E') (extChartAt I x₀) x (X x) := by
    intro x hx
    have hb : x ∈ (trivializationAt E' (TangentSpace I) x₀).baseSet := by simpa using hx
    have h1 := congrArg (fun L => L (X x))
      (TangentBundle.continuousLinearMapAt_trivializationAt (I := I) hx)
    refine Eq.trans ?_ h1
    exact (congrFun (Bundle.Trivialization.coe_linearMapAt_of_mem (R := ℝ) _ hb) (X x)).symm
  have hAe : ∀ x ∈ (chartAt H' x₀).source, A x = (mfderiv I 𝓘(ℝ, V) J x) ∘L
      (mfderivWithin 𝓘(ℝ, E') I (extChartAt I x₀).symm (range I) (extChartAt I x₀ x)) := by
    intro x hx
    have := inTangentCoordinates_eq_mfderiv_comp (I := I) (I' := 𝓘(ℝ, V)) (f := (id : W → W))
      (g := J) (ϕ := mfderiv I 𝓘(ℝ, V) J) (x₀ := x₀) (x := x) hx (by rw [chartAt_self_eq]; trivial)
    refine this.trans ?_
    have h2 : mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) (J x₀)) (J x)
        = ContinuousLinearMap.id ℝ V := by
      have h3 : (extChartAt 𝓘(ℝ, V) (J x₀) : V → V) = id := by
        rw [extChartAt_model_space_eq_id]; rfl
      have h4 : ∀ f : V → V, f = id → (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) f (J x) : V →L[ℝ] V)
          = ContinuousLinearMap.id ℝ V := by
        rintro _ rfl; exact mfderiv_id
      exact h4 _ h3
    rw [h2]
    rfl
  have hAT : ∀ x ∈ (chartAt H' x₀).source, A x (T x) = F x := by
    intro x hx
    rw [hAe x hx, hT x hx, ← hX x]
    have := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) (x := x₀) (y := x)
      (by simpa using hx)
    exact congrArg (mfderiv I 𝓘(ℝ, V) J x) (congrArg (fun L => L (X x)) this)
  have hA0 : Function.Injective (A x₀) := by
    rw [hAe x₀ (mem_chart_source H' x₀), mfderivWithin_range_extChartAt_symm]
    exact hinj x₀
  obtain ⟨P, hP⟩ := (A x₀).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hA0)
  let P' : V →L[ℝ] E' := LinearMap.toContinuousLinearMap P
  let B : W → E' →L[ℝ] E' := fun x => P' ∘L A x
  have hB : ContMDiffAt I 𝓘(ℝ, E' →L[ℝ] E') ∞ B x₀ :=
    (contMDiffAt_const (c := P')).clm_comp hA
  have hB0 : B x₀ = ((ContinuousLinearEquiv.refl ℝ E' : E' ≃L[ℝ] E') : E' →L[ℝ] E') := by
    ext v
    exact LinearMap.congr_fun hP v
  have hinvsm : ContMDiffAt I 𝓘(ℝ, E' →L[ℝ] E') ∞
      (fun x => ContinuousLinearMap.inverse (B x)) x₀ := by
    have h1 : ContDiffAt ℝ ∞ (ContinuousLinearMap.inverse : (E' →L[ℝ] E') → _) (B x₀) := by
      rw [hB0]; exact contDiffAt_map_inverse _
    exact h1.contMDiffAt.comp x₀ hB
  have hPF : ContMDiffAt I 𝓘(ℝ, E') ∞ (fun x => P' (F x)) x₀ :=
    P'.contDiff.contMDiff.contMDiffAt.comp x₀ (hF x₀)
  refine (hinvsm.clm_apply hPF).congr_of_eventuallyEq ?_
  have hev : ∀ᶠ x in nhds x₀, B x ∈ range ((↑) : (E' ≃L[ℝ] E') → E' →L[ℝ] E') := by
    refine hB.continuousAt.eventually ?_
    rw [hB0]
    exact ContinuousLinearEquiv.nhds _
  filter_upwards [hsrc, hev] with x hx ⟨e, he⟩
  change T x = ContinuousLinearMap.inverse (B x) (P' (F x))
  have h5 : P' (F x) = e (T x) := by
    rw [← hAT x hx]
    exact (congrArg (fun L : E' →L[ℝ] E' => L (T x)) he).symm
  rw [h5, ← he, ContinuousLinearMap.inverse_equiv]
  simp

/-! ### The disc -/

def L2 : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.toContinuousLinearMap

theorem L2_apply (w : ℂ) : L2 w = !₂[w.re, w.im] := by
  change Complex.orthonormalBasisOneI.repr w = _
  ext i; simp

def incl (z : Disc) : ℂ := z

theorem chart_disc (z : Disc) : ∃ (p : ℂ) (hp : ‖p‖ = 1), (z : ℂ) ≠ p ∧
    chartAt (EuclideanHalfSpace 2) z = discChart p hp := by
  by_cases h : (z : ℂ) = 1
  · exact ⟨-1, by simp, by rw [h]; norm_num, if_pos h⟩
  · exact ⟨1, by simp, h, if_neg h⟩

theorem extChart_disc (z : Disc) : ∃ (p : ℂ), ‖p‖ = 1 ∧ (z : ℂ) ≠ p ∧
    ∀ w : Disc, extChartAt (𝓡∂ 2) z w = L2 ((p + w) / (p - w)) := by
  obtain ⟨p, hp, hz, h⟩ := chart_disc z
  refine ⟨p, hp, hz, fun w => ?_⟩
  rw [L2_apply]
  change (chartAt (EuclideanHalfSpace 2) z w).1 = _
  rw [h]; rfl

theorem incl_smooth : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ incl := by
  rw [contMDiff_iff]
  refine ⟨continuous_subtype_val, fun z y => ?_⟩
  obtain ⟨p, hp, hz, h⟩ := chart_disc z
  let c : EuclideanSpace ℝ (Fin 2) → ℂ := fun x => (x 0 : ℂ) + (x 1 : ℂ) * Complex.I
  have hc : ContDiff ℝ ∞ c := by
    have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => ((x 0 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (by fun_prop)
    have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => ((x 1 : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (by fun_prop)
    exact h0.add (h1.mul contDiff_const)
  have hne : ∀ x ∈ range (𝓡∂ 2), c x + 1 ≠ 0 := by
    rintro _ ⟨x, rfl⟩ h
    have hx : 0 ≤ x.1 0 := x.2
    have h2 : (c x.1 + 1).re = x.1 0 + 1 := by simp [c]
    have h3 : (c x.1 + 1).re = 0 := by
      change c x.1 + 1 = 0 at h
      rw [h]; rfl
    linarith
  have hg : ContDiffOn ℝ ∞ (fun x => p * (c x - 1) / (c x + 1)) (range (𝓡∂ 2)) :=
    (contDiff_const.mul (hc.sub contDiff_const)).contDiffOn.mul
      ((hc.add contDiff_const).contDiffOn.inv hne)
  refine (hg.congr (f₁ := incl ∘ (extChartAt (𝓡∂ 2) z).symm) ?_).mono ?_
  · rintro _ ⟨x, rfl⟩
    change (((chartAt (EuclideanHalfSpace 2) z).symm ((𝓡∂ 2).symm ((𝓡∂ 2) x)) : Disc) : ℂ) = _
    rw [h, ModelWithCorners.left_inv]
    change p * ((⟨x.1 0, x.1 1⟩ : ℂ) - 1) / ((⟨x.1 0, x.1 1⟩ : ℂ) + 1) = _
    have e : (⟨x.1 0, x.1 1⟩ : ℂ) = c x.1 := by apply Complex.ext <;> simp [c]
    rw [e]; rfl
  · intro x hx
    exact extChartAt_target_subset_range z hx.1

/-- The derivative of the inclusion of the disc, with values in `ℂ`. -/
def dincl (z : Disc) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) incl z

theorem incl_deriv (z : Disc) : ∃ p : ℂ, ‖p‖ = 1 ∧ (z : ℂ) ≠ p ∧
    ∀ v : EuclideanSpace ℝ (Fin 2), v = L2 (2 * p / (p - z) ^ 2 * dincl z v) := by
  obtain ⟨p, hp, hz, h⟩ := extChart_disc z
  refine ⟨p, hp, hz, fun v => ?_⟩
  have h1 : p - z ≠ 0 := sub_ne_zero.2 hz.symm
  have hd : HasDerivAt (fun w : ℂ => (p + w) / (p - w)) (2 * p / (p - z) ^ 2) (z : ℂ) := by
    refine (((hasDerivAt_id (z : ℂ)).const_add p).div
      ((hasDerivAt_id (z : ℂ)).const_sub p) h1).congr_deriv ?_
    simp only [id_eq]; ring
  have hd2 := L2.hasFDerivAt.comp (z : ℂ) (hd.hasFDerivAt.restrictScalars ℝ)
  have hi : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) incl z :=
    incl_smooth.mdifferentiableAt (by simp)
  have hcomp := HasMFDerivAt.comp z (I' := 𝓘(ℝ, ℂ)) (f := incl) hd2.hasMFDerivAt hi.hasMFDerivAt
  have hE : (extChartAt (𝓡∂ 2) z : Disc → _) =
      (L2 ∘ fun w : ℂ => (p + w) / (p - w)) ∘ incl := funext h
  have hs := mfderiv_extChartAt_self (I := 𝓡∂ 2) (x := z)
  have h3 : ∀ f : Disc → EuclideanSpace ℝ (Fin 2), f = extChartAt (𝓡∂ 2) z →
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f z v : EuclideanSpace ℝ (Fin 2)) = v := by
    rintro _ rfl
    exact congrArg (fun L => L v) hs
  have h4 := h3 _ hE.symm
  have h5 := congrArg (fun L => L v) hcomp.mfderiv
  refine h4.symm.trans (h5.trans ?_)
  change L2 (dincl z v * (2 * p / (p - z) ^ 2)) = _
  rw [mul_comm]

theorem incl_injective (z : Disc) : Function.Injective (dincl z) := by
  obtain ⟨p, -, -, h⟩ := incl_deriv z
  intro v w hvw
  have h1 := h v
  rw [hvw] at h1
  exact h1.trans (h w).symm

theorem disc_boundary (z : Disc) : z ∈ (𝓡∂ 2).boundary Disc ↔ ‖(z : ℂ)‖ = 1 := by
  obtain ⟨p, hp, hz, h⟩ := extChart_disc z
  change extChartAt (𝓡∂ 2) z z ∈ frontier (range (𝓡∂ 2)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace, h, L2_apply]
  change 0 = ((p + z) / (p - z)).re ↔ _
  have h0 : Complex.normSq (p - z) ≠ 0 := by
    simpa [Complex.normSq_eq_zero] using sub_ne_zero.2 hz.symm
  have h1 : Complex.normSq p = 1 := by rw [Complex.normSq_eq_norm_sq, hp]; norm_num
  have h2 : ((p + z) / (p - z)).re = (Complex.normSq p - Complex.normSq z) /
      Complex.normSq (p - z) := by
    rw [Complex.div_re, ← add_div]
    congr 1
    simp only [Complex.normSq_apply, Complex.add_re, Complex.sub_re, Complex.add_im,
      Complex.sub_im]
    ring
  rw [h2, h1, eq_comm, div_eq_zero_iff, or_iff_left h0, Complex.normSq_eq_norm_sq, sub_eq_zero,
    eq_comm, pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]

/-- Along the boundary circle, the radial vector has negative first coordinate in the chart. -/
theorem disc_outward (z : Disc) (hz1 : ‖(z : ℂ)‖ = 1) (v : EuclideanSpace ℝ (Fin 2))
    (hv : dincl z v = z) : v 0 < 0 := by
  obtain ⟨p, hp, hz, h⟩ := incl_deriv z
  rw [h v, hv, L2_apply]
  change (2 * p / (p - z) ^ 2 * z).re < 0
  have h1 : p - z ≠ 0 := sub_ne_zero.2 hz.symm
  have e1 : p * (starRingEnd ℂ) p = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]; norm_num
  have e2 : (z : ℂ) * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz1]; norm_num
  have h2 : (starRingEnd ℂ) (p - z) ≠ 0 := (map_ne_zero _).2 h1
  have key : 2 * p / (p - z) ^ 2 * z = -(2 / ((Complex.normSq (p - z) : ℝ) : ℂ)) := by
    rw [← Complex.mul_conj]
    field_simp
    simp only [map_sub]
    linear_combination (z : ℂ) * e1 + (-p) * e2
  have hpos : 0 < Complex.normSq (p - z) := Complex.normSq_pos.2 h1
  rw [key]
  have : -(2 / ((Complex.normSq (p - z) : ℝ) : ℂ)) = ((-(2 / Complex.normSq (p - z)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re]
  have := div_pos (two_pos : (0 : ℝ) < 2) hpos
  linarith

/-! ### Embedded derivatives of the sphere, the group and the null-bordism -/

local instance : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'

def dS (y : S3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((↑) : S3 → ℍ[ℝ]) y

theorem dS_injective (y : S3) : Function.Injective (dS y) :=
  injective_mvfderiv_subtypeVal_sphere y

theorem dS_range (y : S3) (u : ℍ[ℝ]) : (∃ v, dS y v = u) ↔ inner ℝ (y : ℍ[ℝ]) u = 0 := by
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ),
    ← range_mvfderiv_subtypeVal (n := 3) y]
  rfl

def coeC (u : Circle) : ℂ := u

theorem coeC_smooth : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ coeC :=
  contMDiff_coe_sphere (E := ℂ) (n := 1)

def dC (u : Circle) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ :=
  mfderiv (𝓡 1) 𝓘(ℝ, ℂ) coeC u

theorem dC_injective (y : Circle) : Function.Injective (dC y) :=
  injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) y

theorem dC_range (y : Circle) (u : ℂ) : (∃ v, dC y v = u) ↔ inner ℝ (y : ℂ) u = 0 := by
  rw [← Submodule.mem_orthogonal_singleton_iff_inner_right (𝕜 := ℝ)]
  have := range_mvfderiv_subtypeVal (E := ℂ) (n := 1) y
  exact (Submodule.ext_iff.1 this u)

theorem ambW_smooth : ContMDiff IW 𝓘(ℝ, ℂ × ℍ[ℝ]) ∞ ambW :=
  (incl_smooth.comp contMDiff_fst).prodMk_space
    ((contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3)).comp contMDiff_snd)

theorem ambG_smooth : ContMDiff JG 𝓘(ℝ, ℂ × ℍ[ℝ]) ∞ ambG :=
  (coeC_smooth.comp contMDiff_fst).prodMk_space
    ((contMDiff_coe_sphere (E := ℍ[ℝ]) (n := 3)).comp contMDiff_snd)

abbrev EW := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 3)
abbrev EG := EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)

def dW (w : W) : EW →L[ℝ] ℂ × ℍ[ℝ] := mfderiv IW 𝓘(ℝ, ℂ × ℍ[ℝ]) ambW w
def dG (g : G) : EG →L[ℝ] ℂ × ℍ[ℝ] := mfderiv JG 𝓘(ℝ, ℂ × ℍ[ℝ]) ambG g

theorem dW_apply (w : W) (v : EW) : dW w v = (dincl w.1 v.1, dS w.2 v.2) := by
  have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) incl w.1 (dincl w.1) :=
    (incl_smooth.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((↑) : S3 → ℍ[ℝ]) w.2 (dS w.2) :=
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := (HasMFDerivAt.comp w h1 (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓡 3) w))
  have h5 := (HasMFDerivAt.comp w h2 (hasMFDerivAt_snd (I := 𝓡∂ 2) (I' := 𝓡 3) w))
  have h3 : HasMFDerivAt IW 𝓘(ℝ, ℂ × ℍ[ℝ]) ambW w _ :=
    ⟨h4.1.prodMk h5.1, h4.2.prodMk h5.2⟩
  exact congrArg (fun L : EW →L[ℝ] ℂ × ℍ[ℝ] => L v) h3.mfderiv

theorem dG_apply (w : G) (v : EG) : dG w v = (dC w.1 v.1, dS w.2 v.2) := by
  have h1 : HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) coeC w.1 (dC w.1) :=
    (coeC_smooth.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ((↑) : S3 → ℍ[ℝ]) w.2 (dS w.2) :=
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h4 := (HasMFDerivAt.comp w h1 (hasMFDerivAt_fst (I := 𝓡 1) (I' := 𝓡 3) w))
  have h5 := (HasMFDerivAt.comp w h2 (hasMFDerivAt_snd (I := 𝓡 1) (I' := 𝓡 3) w))
  have h3 : HasMFDerivAt JG 𝓘(ℝ, ℂ × ℍ[ℝ]) ambG w _ :=
    ⟨h4.1.prodMk h5.1, h4.2.prodMk h5.2⟩
  exact congrArg (fun L : EG →L[ℝ] ℂ × ℍ[ℝ] => L v) h3.mfderiv

theorem dW_injective (w : W) : Function.Injective (dW w) := by
  intro a b h
  rw [dW_apply, dW_apply, Prod.mk.injEq] at h
  exact Prod.ext (incl_injective _ h.1) (dS_injective _ h.2)

theorem dG_injective (w : G) : Function.Injective (dG w) := by
  intro a b h
  rw [dG_apply, dG_apply, Prod.mk.injEq] at h
  exact Prod.ext (dC_injective _ h.1) (dS_injective _ h.2)

theorem dincl_surjective (z : Disc) : Function.Surjective (dincl z) := by
  have h : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = Module.finrank ℝ ℂ := by simp
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (dincl z).toLinearMap) h).1 (incl_injective z)

theorem dW_range (w : W) (u : ℂ × ℍ[ℝ]) (h : inner ℝ (w.2 : ℍ[ℝ]) u.2 = 0) :
    ∃ v, dW w v = u := by
  obtain ⟨a, ha⟩ := dincl_surjective w.1 u.1
  obtain ⟨b, hb⟩ := (dS_range w.2 u.2).2 h
  exact ⟨(a, b), by rw [dW_apply, ha, hb]⟩

theorem inner_quat (a b : ℍ[ℝ]) : inner ℝ a b =
    a.re * b.re + a.imI * b.imI + a.imJ * b.imJ + a.imK * b.imK := by
  rw [Quaternion.inner_def]
  simp [Quaternion.re_mul]

/-- Tangent vectors at the identity are purely imaginary. -/
theorem dG_one (v : EG) : (dG 1 v).1.re = 0 ∧ (dG 1 v).2.re = 0 := by
  rw [dG_apply]
  constructor
  · have := (dC_range (1 : G).1 _).1 ⟨v.1, rfl⟩
    simpa [Complex.inner] using this
  · have := (dS_range (1 : G).2 _).1 ⟨v.2, rfl⟩
    rw [inner_quat] at this
    simpa using this

theorem dG_one_range (u : ℂ × ℍ[ℝ]) (h1 : u.1.re = 0) (h2 : u.2.re = 0) :
    ∃ v, dG 1 v = u := by
  obtain ⟨a, ha⟩ := (dC_range (1 : G).1 u.1).2 (by simpa [Complex.inner] using h1)
  obtain ⟨b, hb⟩ := (dS_range (1 : G).2 u.2).2 (by rw [inner_quat]; simpa using h2)
  exact ⟨(a, b), by rw [dG_apply, ha, hb]⟩

/-! ### Smooth maps into the group and into the null-bordism -/

section smooth_into

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M]

theorem smooth_S3 (f : M → S3) (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x => (f x : ℍ[ℝ]))) :
    ContMDiff I (𝓡 3) ∞ f :=
  ContMDiff.codRestrict_sphere (n := 3) hf (fun x => (f x).2)

theorem smooth_Circle (f : M → Circle) (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (f x : ℂ))) :
    ContMDiff I (𝓡 1) ∞ f :=
  ContMDiff.codRestrict_sphere (E := ℂ) (n := 1) hf (fun x => (f x).2)

theorem smooth_Disc (f : M → Disc) (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun x => (f x : ℂ))) :
    ContMDiff I (𝓡∂ 2) ∞ f := by
  rw [contMDiff_iff_target]
  refine ⟨continuous_induced_rng.2 hf.continuous, fun z => ?_⟩
  obtain ⟨p, hp, hz, h⟩ := chart_disc z
  have hE : (extChartAt (𝓡∂ 2) z : Disc → _) ∘ f =
      L2 ∘ (fun w : ℂ => (p + w) * (p - w)⁻¹) ∘ (fun x => (f x : ℂ)) := by
    funext x
    change (chartAt (EuclideanHalfSpace 2) z (f x)).1 = L2 _
    rw [h, L2_apply]; rfl
  rw [hE]
  intro x hx
  have hx' : f x ∈ (chartAt (EuclideanHalfSpace 2) z).source := by simpa using hx
  rw [h] at hx'
  have hx2 : (f x : ℂ) ≠ p := hx'
  have h1 : ContDiffAt ℝ ∞ (fun w : ℂ => (p + w) * (p - w)⁻¹) (f x : ℂ) :=
    (contDiffAt_const.add contDiffAt_id).mul
      ((contDiffAt_const.sub contDiffAt_id).inv (sub_ne_zero.2 hx2.symm))
  exact ((L2.contDiff.contDiffAt.comp (f x : ℂ) h1).contMDiffAt.comp x
    (hf x)).contMDiffWithinAt

theorem smooth_G (f : M → G) (hf : ContMDiff I 𝓘(ℝ, ℂ × ℍ[ℝ]) ∞ (ambG ∘ f)) :
    ContMDiff I JG ∞ f :=
  (smooth_Circle _ (contDiff_fst.contMDiff.comp hf)).prodMk
    (smooth_S3 _ (contDiff_snd.contMDiff.comp hf))

theorem smooth_W (f : M → W) (hf : ContMDiff I 𝓘(ℝ, ℂ × ℍ[ℝ]) ∞ (ambW ∘ f)) :
    ContMDiff I IW ∞ f :=
  (smooth_Disc _ (contDiff_fst.contMDiff.comp hf)).prodMk
    (smooth_S3 _ (contDiff_snd.contMDiff.comp hf))

end smooth_into

/-- Chain rule in the ambient space for a self-map of the group. -/
theorem dG_chain (f : G → G) (F : ℂ × ℍ[ℝ] → ℂ × ℍ[ℝ]) (hF : ContDiff ℝ ∞ F)
    (h : ∀ g, ambG (f g) = F (ambG g)) (g : G) (v : EG) :
    dG (f g) (mfderiv JG JG f g v) = fderiv ℝ F (ambG g) (dG g v) := by
  have hfs : ContMDiff JG JG ∞ f := smooth_G f (by
    have : ambG ∘ f = F ∘ ambG := funext h
    rw [this]; exact hF.contMDiff.comp ambG_smooth)
  have h1 := HasMFDerivAt.comp g (ambG_smooth.mdifferentiableAt (x := f g) (by simp)).hasMFDerivAt
    (hfs.mdifferentiableAt (x := g) (by simp)).hasMFDerivAt
  have h2 := HasMFDerivAt.comp g (hF.differentiable (by simp) (ambG g)).hasFDerivAt.hasMFDerivAt
    (ambG_smooth.mdifferentiableAt (x := g) (by simp)).hasMFDerivAt
  have h3 : ambG ∘ f = F ∘ ambG := funext h
  rw [h3] at h1
  exact congrArg (fun L : EG →L[ℝ] ℂ × ℍ[ℝ] => L v) (hasMFDerivAt_unique h1 h2)

/-- Chain rule in the ambient space for a map from the group to the null-bordism. -/
theorem dW_chain (f : G → W) (F : ℂ × ℍ[ℝ] → ℂ × ℍ[ℝ]) (hF : ContDiff ℝ ∞ F)
    (h : ∀ g, ambW (f g) = F (ambG g)) (g : G) (v : EG) :
    ContMDiff JG IW ∞ f ∧
    dW (f g) (mfderiv JG IW f g v) = fderiv ℝ F (ambG g) (dG g v) := by
  have h3 : ambW ∘ f = F ∘ ambG := funext h
  have hfs : ContMDiff JG IW ∞ f := smooth_W f (by
    rw [h3]; exact hF.contMDiff.comp ambG_smooth)
  refine ⟨hfs, ?_⟩
  have h1 := HasMFDerivAt.comp g (ambW_smooth.mdifferentiableAt (x := f g) (by simp)).hasMFDerivAt
    (hfs.mdifferentiableAt (x := g) (by simp)).hasMFDerivAt
  have h2 := HasMFDerivAt.comp g (hF.differentiable (by simp) (ambG g)).hasFDerivAt.hasMFDerivAt
    (ambG_smooth.mdifferentiableAt (x := g) (by simp)).hasMFDerivAt
  rw [h3] at h1
  exact congrArg (fun L : EG →L[ℝ] ℂ × ℍ[ℝ] => L v) (hasMFDerivAt_unique h1 h2)

/-! ### Ambient polynomial maps -/

/-- The quaternion with given components. -/
def qmk (a b c d : ℝ) : ℍ[ℝ] := ⟨a, b, c, d⟩

@[simp] theorem qmk_re (a b c d : ℝ) : (qmk a b c d).re = a := rfl
@[simp] theorem qmk_imI (a b c d : ℝ) : (qmk a b c d).imI = b := rfl
@[simp] theorem qmk_imJ (a b c d : ℝ) : (qmk a b c d).imJ = c := rfl
@[simp] theorem qmk_imK (a b c d : ℝ) : (qmk a b c d).imK = d := rfl

@[simp] theorem twist_re (u : ℂ) (x : ℍ[ℝ]) : (twist u x).re = x.re := rfl
@[simp] theorem twist_imI (u : ℂ) (x : ℍ[ℝ]) : (twist u x).imI = x.imI := rfl
@[simp] theorem twist_imJ (u : ℂ) (x : ℍ[ℝ]) :
    (twist u x).imJ = u.re * x.imJ - u.im * x.imK := rfl
@[simp] theorem twist_imK (u : ℂ) (x : ℍ[ℝ]) :
    (twist u x).imK = u.re * x.imK + u.im * x.imJ := rfl

theorem cd_mk {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b c d : V → ℝ}
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (fun v => (qmk (a v) (b v) (c v) (d v))) := by
  have h : (fun v => (qmk (a v) (b v) (c v) (d v))) = fun v =>
      a v • (qmk 1 0 0 0) + b v • (qmk 0 1 0 0) + c v • (qmk 0 0 1 0)
        + d v • (qmk 0 0 0 1) := by
    funext v; ext <;> simp
  rw [h]
  exact (((ha.smul contDiff_const).add (hb.smul contDiff_const)).add
    (hc.smul contDiff_const)).add (hd.smul contDiff_const)

def kap : ℂ →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
  { toFun := fun u => qmk u.re u.im 0 0
    map_add' := by intro a b; ext <;> simp
    map_smul' := by intro a b; ext <;> simp }

def PP : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
  { toFun := fun u => qmk u.re u.imI 0 0
    map_add' := by intro a b; ext <;> simp
    map_smul' := by intro a b; ext <;> simp }

def QQ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
  { toFun := fun u => qmk 0 0 u.imJ u.imK
    map_add' := by intro a b; ext <;> simp
    map_smul' := by intro a b; ext <;> simp }

theorem kap_apply (u : ℂ) : kap u = qmk u.re u.im 0 0 := rfl
theorem PP_apply (u : ℍ[ℝ]) : PP u = qmk u.re u.imI 0 0 := rfl
theorem QQ_apply (u : ℍ[ℝ]) : QQ u = qmk 0 0 u.imJ u.imK := rfl

theorem twist_eq (u : ℂ) (x : ℍ[ℝ]) : twist u x = PP x + kap u * QQ x := by
  rw [kap_apply, PP_apply, QQ_apply]
  ext <;> simp [twist]

def Gam (p : ℂ × ℍ[ℝ]) : ℂ × ℍ[ℝ] := (p.1, PP p.2 + kap p.1 * QQ p.2)

theorem Gam_smooth : ContDiff ℝ ∞ Gam :=
  contDiff_fst.prodMk ((PP.contDiff.comp contDiff_snd).add
    ((kap.contDiff.comp contDiff_fst).mul (QQ.contDiff.comp contDiff_snd)))

theorem Gam_fderiv (p v : ℂ × ℍ[ℝ]) :
    fderiv ℝ Gam p v = (v.1, PP v.2 + (kap p.1 * QQ v.2 + kap v.1 * QQ p.2)) := by
  have h1 : HasFDerivAt (fun p : ℂ × ℍ[ℝ] => p.1) (ContinuousLinearMap.fst ℝ ℂ ℍ[ℝ]) p :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun p : ℂ × ℍ[ℝ] => p.2) (ContinuousLinearMap.snd ℝ ℂ ℍ[ℝ]) p :=
    hasFDerivAt_snd
  have h := h1.prodMk ((PP.hasFDerivAt.comp p h2).add
    ((kap.hasFDerivAt.comp p h1).mul' (QQ.hasFDerivAt.comp p h2)))
  have h3 : fderiv ℝ Gam p = _ := h.fderiv
  rw [h3]
  rfl

theorem ambW_glue (g : G) : ambW (glue g) = Gam (ambG g) :=
  Prod.ext rfl (twist_eq _ _)

theorem circle_sq (u : Circle) : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe u
  rw [Complex.normSq_apply] at this
  linarith

theorem S3_sq (y : S3) : (y : ℍ[ℝ]).re ^ 2 + (y : ℍ[ℝ]).imI ^ 2 + (y : ℍ[ℝ]).imJ ^ 2
    + (y : ℍ[ℝ]).imK ^ 2 = 1 := by
  have h1 : Quaternion.normSq (y : ℍ[ℝ]) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self]; simp
  rwa [Quaternion.normSq_def'] at h1

theorem twist_inv (u : ℂ) (hu : u.re ^ 2 + u.im ^ 2 = 1) (x : ℍ[ℝ]) :
    twist (starRingEnd ℂ u) (twist u x) = x := by
  ext
  · rfl
  · rfl
  · simp only [twist, Complex.conj_re, Complex.conj_im]
    linear_combination x.imJ * hu
  · simp only [twist, Complex.conj_re, Complex.conj_im]
    linear_combination x.imK * hu

theorem glue_injective : Function.Injective glue := by
  intro g h hgh
  have h1 : (g.1 : ℂ) = h.1 := congrArg (fun w : W => (w.1 : ℂ)) hgh
  have h2 : twist g.1 g.2 = twist h.1 h.2 := congrArg (fun w : W => (w.2 : ℍ[ℝ])) hgh
  refine Prod.ext (Circle.ext h1) (Subtype.ext ?_)
  rw [← twist_inv g.1 (circle_sq g.1) g.2, h2, h1, twist_inv h.1 (circle_sq h.1) h.2]

theorem glue_range : range glue = IW.boundary W := by
  have h := ModelWithCorners.boundary_of_boundaryless_right (I := 𝓡∂ 2) (J := 𝓡 3)
    (M := Disc) (N := S3)
  rw [h]
  ext w
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨(disc_boundary _).2 (Circle.norm_coe g.1), mem_univ _⟩
  · rintro ⟨h1, -⟩
    have h2 := (disc_boundary _).1 h1
    let u : Circle := ⟨(w.1 : ℂ), mem_sphere_zero_iff_norm.2 h2⟩
    have hu : (u : ℂ) = w.1 := rfl
    refine ⟨(u, (glue (u⁻¹, w.2)).2), Prod.ext (Subtype.ext rfl) (Subtype.ext ?_)⟩
    change twist (u : ℂ) (twist ((u⁻¹ : Circle) : ℂ) w.2) = w.2
    rw [Circle.coe_inv_eq_conj]
    have h3 := twist_inv (starRingEnd ℂ (u : ℂ)) (by
      simpa using circle_sq u) w.2
    rwa [Complex.conj_conj] at h3

theorem glue_smooth : ContMDiff JG IW ∞ glue := (dW_chain glue Gam Gam_smooth ambW_glue 1 0).1

theorem glue_deriv (g : G) (v : EG) :
    dW (glue g) (mfderiv JG IW glue g v) = fderiv ℝ Gam (ambG g) (dG g v) :=
  (dW_chain glue Gam Gam_smooth ambW_glue g v).2

theorem glue_immersion (g : G) : Function.Injective (mfderiv JG IW glue g) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 := glue_deriv g v
  rw [hv] at h1
  have h2 : dW (glue g) (0 : EW) = 0 := map_zero _
  have h3 := h2.symm.trans h1
  rw [Gam_fderiv] at h3
  have h4 : (dG g v).1 = 0 := (congrArg Prod.fst h3).symm
  have h5 := (congrArg Prod.snd h3).symm
  simp only [h4, map_zero, zero_mul, add_zero, Prod.snd_zero] at h5
  have h6 : twist g.1 (dG g v).2 = 0 := (twist_eq _ _).trans h5
  have h7 : (dG g v).2 = 0 := by
    rw [← twist_inv g.1 (circle_sq g.1) (dG g v).2, h6]
    ext <;> simp [twist]
  have h8 : dG g v = dG g 0 := by rw [map_zero]; exact Prod.ext h4 h7
  exact dG_injective g h8

/-! ### The framing in the ambient space -/

/-- The fields of the framing, combined linearly. -/
def Psi (z : ℂ) (y : ℍ[ℝ]) (n : ℝ) (v : ℂ × ℍ[ℝ]) : ℂ × ℍ[ℝ] :=
  n • frameFormula z y none + v.1.im • frameFormula z y (some 0)
    + v.2.imI • frameFormula z y (some 1) + v.2.imJ • frameFormula z y (some 2)
    + v.2.imK • frameFormula z y (some 3)

theorem frame_none (z : ℂ) (y : ℍ[ℝ]) :
    frameFormula z y none = (z, y * qmk 0 0 (1 - Complex.normSq z) 0) := rfl
theorem frame_0 (z : ℂ) (y : ℍ[ℝ]) : frameFormula z y (some 0) =
    (Complex.I * z, Complex.normSq z • qmk 0 0 (-y.imK) y.imJ
      - y * qmk 0 0 0 (1 - Complex.normSq z)) := rfl
theorem frame_1 (z : ℂ) (y : ℍ[ℝ]) :
    frameFormula z y (some 1) = (0, y * qmk 0 1 0 0) := rfl
theorem frame_2 (z : ℂ) (y : ℍ[ℝ]) : frameFormula z y (some 2) =
    (-((1 - Complex.normSq z : ℝ) : ℂ), y * qmk 0 0 z.re z.im
      + ((1 - Complex.normSq z) * z.im) • qmk 0 0 (-y.imK) y.imJ) := rfl
theorem frame_3 (z : ℂ) (y : ℍ[ℝ]) : frameFormula z y (some 3) =
    (((1 - Complex.normSq z : ℝ) : ℂ) * Complex.I, y * qmk 0 0 (-z.im) z.re
      + ((1 - Complex.normSq z) * z.re) • qmk 0 0 (-y.imK) y.imJ) := rfl

theorem frame_smooth (i : Option (Fin 4)) :
    ContDiff ℝ ∞ (fun p : ℂ × ℍ[ℝ] => frameFormula p.1 p.2 i) := by
  have a1 : ContDiff ℝ ∞ (fun p : ℂ × ℍ[ℝ] => p.1.re) := Complex.reCLM.contDiff.comp contDiff_fst
  have a2 : ContDiff ℝ ∞ (fun p : ℂ × ℍ[ℝ] => p.1.im) := Complex.imCLM.contDiff.comp contDiff_fst
  have b3 : ContDiff ℝ ∞ (fun p : ℂ × ℍ[ℝ] => p.2.imJ) :=
    (LinearMap.toContinuousLinearMap (E := ℍ[ℝ])
      { toFun := fun q => q.imJ, map_add' := by simp, map_smul' := by simp }).contDiff.comp
      contDiff_snd
  have b4 : ContDiff ℝ ∞ (fun p : ℂ × ℍ[ℝ] => p.2.imK) :=
    (LinearMap.toContinuousLinearMap (E := ℍ[ℝ])
      { toFun := fun q => q.imK, map_add' := by simp, map_smul' := by simp }).contDiff.comp
      contDiff_snd
  have hN : ContDiff ℝ ∞ (fun p : ℂ × ℍ[ℝ] => Complex.normSq p.1) := by
    simp only [Complex.normSq_apply]
    exact (a1.mul a1).add (a2.mul a2)
  have hs : ContDiff ℝ ∞ (fun p : ℂ × ℍ[ℝ] => 1 - Complex.normSq p.1) := contDiff_const.sub hN
  have hsc : ContDiff ℝ ∞ (fun p : ℂ × ℍ[ℝ] => ((1 - Complex.normSq p.1 : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hs
  have hr : ContDiff ℝ ∞ (fun p : ℂ × ℍ[ℝ] => (qmk 0 0 (-p.2.imK) p.2.imJ)) :=
    cd_mk contDiff_const contDiff_const b4.neg b3
  have z0 : ContDiff ℝ ∞ (fun _ : ℂ × ℍ[ℝ] => (0 : ℝ)) := contDiff_const
  have hy : ContDiff ℝ ∞ (fun p : ℂ × ℍ[ℝ] => p.2) := contDiff_snd
  have hz : ContDiff ℝ ∞ (fun p : ℂ × ℍ[ℝ] => p.1) := contDiff_fst
  match i with
  | none => exact hz.prodMk (hy.mul (cd_mk z0 z0 hs z0))
  | some 0 =>
    exact (contDiff_const.mul hz).prodMk ((hN.smul hr).sub (hy.mul (cd_mk z0 z0 z0 hs)))
  | some 1 => exact contDiff_const.prodMk (hy.mul contDiff_const)
  | some 2 => exact hsc.neg.prodMk ((hy.mul (cd_mk z0 z0 a1 a2)).add ((hs.mul a2).smul hr))
  | some 3 =>
    exact (hsc.mul contDiff_const).prodMk
      ((hy.mul (cd_mk z0 z0 a2.neg a1)).add ((hs.mul a1).smul hr))

theorem Psi_smooth (n : ℝ) (v : ℂ × ℍ[ℝ]) :
    ContDiff ℝ ∞ (fun p : ℂ × ℍ[ℝ] => Psi p.1 p.2 n v) := by
  have h : ∀ (c : ℝ) (i : Option (Fin 4)),
      ContDiff ℝ ∞ (fun p : ℂ × ℍ[ℝ] => c • frameFormula p.1 p.2 i) :=
    fun c i => (frame_smooth i).const_smul c
  simp only [Psi]
  exact (((h _ _).add (h _ _)).add (h _ _)).add (h _ _) |>.add (h _ _)

theorem Psi_fst_re (z : ℂ) (y : ℍ[ℝ]) (n : ℝ) (v : ℂ × ℍ[ℝ]) : (Psi z y n v).1.re =
    n * z.re - v.1.im * z.im - v.2.imJ * (1 - Complex.normSq z) := by
  simp [Psi, frame_none, frame_0, frame_1, frame_2, frame_3]; ring

theorem Psi_fst_im (z : ℂ) (y : ℍ[ℝ]) (n : ℝ) (v : ℂ × ℍ[ℝ]) : (Psi z y n v).1.im =
    n * z.im + v.1.im * z.re + v.2.imK * (1 - Complex.normSq z) := by
  simp [Psi, frame_none, frame_0, frame_1, frame_2, frame_3]

theorem Psi_snd (z : ℂ) (y : ℍ[ℝ]) (n : ℝ) (v : ℂ × ℍ[ℝ]) : (Psi z y n v).2 =
    y * (qmk 0 v.2.imI (n * (1 - Complex.normSq z) + v.2.imJ * z.re - v.2.imK * z.im) (-v.1.im * (1 - Complex.normSq z) + v.2.imJ * z.im + v.2.imK * z.re))
    + (v.1.im * Complex.normSq z + v.2.imJ * ((1 - Complex.normSq z) * z.im)
      + v.2.imK * ((1 - Complex.normSq z) * z.re)) • (qmk 0 0 (-y.imK) y.imJ) := by
  ext <;> simp [Psi, frame_none, frame_0, frame_1, frame_2, frame_3] <;> ring

theorem Psi_tangent (z : ℂ) (y : ℍ[ℝ]) (n : ℝ) (v : ℂ × ℍ[ℝ]) :
    inner ℝ y (Psi z y n v).2 = 0 := by
  rw [Psi_snd, inner_quat]
  simp; ring

theorem Psi_injective (z : ℂ) (y : ℍ[ℝ]) (hy : y ≠ 0) (n : ℝ) (v : ℂ × ℍ[ℝ])
    (h1 : v.1.re = 0) (h2 : v.2.re = 0) (h : Psi z y n v = 0) : n = 0 ∧ v = 0 := by
  have e1 := Psi_fst_re z y n v
  have e2 := Psi_fst_im z y n v
  have e3 := Psi_snd z y n v
  rw [h] at e1 e2 e3
  simp only [Prod.fst_zero, Prod.snd_zero, Complex.zero_re, Complex.zero_im] at e1 e2 e3
  have hN : Complex.normSq z = z.re * z.re + z.im * z.im := Complex.normSq_apply z
  have hc : v.1.im * Complex.normSq z + v.2.imJ * ((1 - Complex.normSq z) * z.im)
      + v.2.imK * ((1 - Complex.normSq z) * z.re) = 0 := by
    linear_combination (-z.re) * e2 + z.im * e1 + v.1.im * hN
  rw [hc, zero_smul, add_zero] at e3
  have e4 := (mul_eq_zero.1 e3.symm).resolve_left hy
  have c1 : v.2.imI = 0 := congrArg (fun q : ℍ[ℝ] => q.imI) e4
  have c2 : n * (1 - Complex.normSq z) + v.2.imJ * z.re - v.2.imK * z.im = 0 :=
    congrArg (fun q : ℍ[ℝ] => q.imJ) e4
  have c3 : -v.1.im * (1 - Complex.normSq z) + v.2.imJ * z.im + v.2.imK * z.re = 0 :=
    congrArg (fun q : ℍ[ℝ] => q.imK) e4
  set s := 1 - Complex.normSq z with hs
  have hD : z.re * z.re + z.im * z.im + s * s ≠ 0 := by
    intro h0
    have : z.re * z.re + z.im * z.im = 1 - s := by rw [hs, hN]; ring
    nlinarith [sq_nonneg (s - 1 / 2)]
  have d1 : n * (z.re * z.re + z.im * z.im + s * s) = 0 := by
    linear_combination (-z.re) * e1 - z.im * e2 + s * c2
  have d2 : v.1.im * (z.re * z.re + z.im * z.im + s * s) = 0 := by
    linear_combination z.im * e1 - z.re * e2 - s * c3
  have d3 : v.2.imJ * (z.re * z.re + z.im * z.im + s * s) = 0 := by
    linear_combination s * e1 + z.re * c2 + z.im * c3
  have d4 : v.2.imK * (z.re * z.re + z.im * z.im + s * s) = 0 := by
    linear_combination (-s) * e2 - z.im * c2 + z.re * c3
  refine ⟨(mul_eq_zero.1 d1).resolve_right hD, Prod.ext (Complex.ext h1 ?_) ?_⟩
  · exact (mul_eq_zero.1 d2).resolve_right hD
  · ext
    · exact h2
    · exact c1
    · exact (mul_eq_zero.1 d3).resolve_right hD
    · exact (mul_eq_zero.1 d4).resolve_right hD

/-- Along the boundary the fields are the image of the Lie framing. -/
theorem Psi_boundary (u : ℂ) (hu : u.re ^ 2 + u.im ^ 2 = 1) (x : ℍ[ℝ]) (v : ℂ × ℍ[ℝ])
    (h1 : v.1.re = 0) (h2 : v.2.re = 0) :
    Psi u (twist u x) 0 v = fderiv ℝ Gam (u, x) ((u, x) * v) := by
  have hN : Complex.normSq u = 1 := by rw [Complex.normSq_apply]; linarith
  rw [Gam_fderiv]
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · rw [Psi_fst_re, hN]; simp [h1]; ring
  · rw [Psi_fst_im, hN]; simp [h1]; ring
  · rw [Psi_snd, hN, kap_apply, kap_apply, PP_apply, QQ_apply, QQ_apply]
    ext
    · simp [h2]
      linear_combination (-(v.2.imJ * x.imJ + v.2.imK * x.imK)) * hu
    · simp [h2]
      linear_combination (x.imJ * v.2.imK - x.imK * v.2.imJ) * hu
    · simp [h1, h2]; ring
    · simp [h1, h2]; ring

/-! ### Assembling the null-bordism -/

theorem leftFrame_amb {ι : Type*} (b : ι → EG) (i : ι) (g : G) :
    dG g (leftFrame JG b i g) = ambG g * dG 1 (b i) := by
  have h1 := dG_chain (fun x : G => g * x) (ContinuousLinearMap.mul ℝ (ℂ × ℍ[ℝ]) (ambG g))
    (ContinuousLinearMap.contDiff _) (fun x => rfl) 1 (b i)
  rw [ContinuousLinearMap.fderiv] at h1
  have h2 : ∀ (h : G) (v : EG), h = g * 1 → dG (g * 1) v = dG h v := by
    rintro _ v rfl; rfl
  exact (h2 g _ (mul_one g).symm).symm.trans h1

theorem rightFrame_amb {ι : Type*} (b : ι → EG) (i : ι) (g : G) :
    dG g (rightFrame JG b i g) = dG 1 (b i) * ambG g := by
  have h1 := dG_chain (fun x : G => x * g)
    ((ContinuousLinearMap.mul ℝ (ℂ × ℍ[ℝ])).flip (ambG g))
    (ContinuousLinearMap.contDiff _) (fun x => rfl) 1 (b i)
  rw [ContinuousLinearMap.fderiv] at h1
  have h2 : ∀ (h : G) (v : EG), h = 1 * g → dG (1 * g) v = dG h v := by
    rintro _ v rfl; rfl
  exact (h2 g _ (one_mul g).symm).symm.trans h1

theorem prod_outward (z : Disc) (y : S3) (hz : ‖(z : ℂ)‖ = 1) (v : EW)
    (hv : dincl z v.1 = z) : PointsOutward IW ((z, y) : W) v := by
  have h1 := disc_outward z hz v.1 hv
  have h0 : 0 ≤ (extChartAt (𝓡∂ 2) z z) 0 := (chartAt (EuclideanHalfSpace 2) z z).2
  refine Filter.eventually_of_mem self_mem_nhdsWithin fun t ht => ?_
  have ht' : 0 < t := ht
  have hr : range IW = range (𝓡∂ 2) ×ˢ (univ : Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [modelWithCorners_prod_coe, range_prodMap, ModelWithCorners.range_eq_univ (𝓡 3)]
  rw [hr, interior_prod_eq, interior_univ, interior_range_modelWithCornersEuclideanHalfSpace]
  refine ⟨?_, mem_univ _⟩
  change 0 < (extChartAt (𝓡∂ 2) z z) 0 - t * v.1 0
  nlinarith

/-- The fields attached to a basis of the Lie algebra, in the ambient space. -/
def Fb (b : Fin 4 → EG) (w : W) : Option (Fin 4) → ℂ × ℍ[ℝ]
  | none => Psi w.1 w.2 1 0
  | some i => Psi w.1 w.2 0 (dG 1 (b i))

theorem Fb_sum (b : Fin 4 → EG) (w : W) (c : Option (Fin 4) → ℝ) :
    ∑ i, c i • Fb b w i = Psi w.1 w.2 (c none) (dG 1 (∑ i, c (some i) • b i)) := by
  rw [Fintype.sum_option]
  simp only [Fb, Psi, map_add, map_smul, Fin.sum_univ_four, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, Complex.add_im, Complex.smul_im, Quaternion.imI_add,
    Quaternion.imJ_add, Quaternion.imK_add, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, smul_eq_mul, Prod.fst_zero, Prod.snd_zero, Complex.zero_im,
    Quaternion.imI_zero, Quaternion.imJ_zero, Quaternion.imK_zero]
  module

theorem S3_ne (y : S3) : (y : ℍ[ℝ]) ≠ 0 := by
  intro h
  have := S3_sq y
  rw [h] at this
  simp at this

theorem Fb_smooth (b : Fin 4 → EG) (i : Option (Fin 4)) :
    ContMDiff IW 𝓘(ℝ, ℂ × ℍ[ℝ]) ∞ (fun w => Fb b w i) := by
  have h : ∀ (n : ℝ) (v : ℂ × ℍ[ℝ]), ContMDiff IW 𝓘(ℝ, ℂ × ℍ[ℝ]) ∞
      ((fun p : ℂ × ℍ[ℝ] => Psi p.1 p.2 n v) ∘ ambW) :=
    fun n v => (Psi_smooth n v).contMDiff.comp ambW_smooth
  rcases i with _ | i
  · exact h 1 0
  · exact h 0 (dG 1 (b i))

theorem core_li (b : Module.Basis (Fin 4) ℝ EG) (X : Option (Fin 4) → W → EW)
    (hX : ∀ i w, dW w (X i w) = Fb b w i) (w : W) :
    LinearIndependent ℝ (fun i => X i w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : dW w (∑ i, c i • X i w) = 0 := by rw [hc, map_zero]
  rw [map_sum] at h1
  simp only [map_smul, hX] at h1
  rw [Fb_sum] at h1
  have h2 := dG_one (∑ i, c (some i) • b i)
  obtain ⟨h3, h4⟩ := Psi_injective _ _ (S3_ne w.2) _ _ h2.1 h2.2 h1
  have h5 : ∑ i, c (some i) • b i = 0 := dG_injective 1 (by rw [h4, map_zero])
  have h6 := (Fintype.linearIndependent_iff.1 b.linearIndependent) (fun i => c (some i)) h5
  rintro (_ | i)
  · exact h3
  · exact h6 i

theorem core_outward (b : Fin 4 → EG) (X : Option (Fin 4) → W → EW)
    (hX : ∀ i w, dW w (X i w) = Fb b w i) (g : G) :
    PointsOutward IW (glue g) (X none (glue g)) := by
  refine prod_outward (glue g).1 (glue g).2 (Circle.norm_coe g.1) _ ?_
  have h1 := hX none (glue g)
  rw [dW_apply] at h1
  have h2 : (Psi (g.1 : ℂ) (twist g.1 g.2) 1 0).1 = (g.1 : ℂ) := by
    apply Complex.ext
    · rw [Psi_fst_re]; simp
    · rw [Psi_fst_im]; simp
  exact (congrArg Prod.fst h1).trans h2

theorem core_restrict (b : Fin 4 → EG) (X : Option (Fin 4) → W → EW)
    (hX : ∀ i w, dW w (X i w) = Fb b w i) (i : Fin 4) (g : G) :
    X (some i) (glue g) = (mfderiv JG IW glue g (leftFrame JG b i g) : EW) := by
  refine dW_injective (glue g) ?_
  refine (hX (some i) (glue g)).trans ?_
  refine Eq.trans ?_ (glue_deriv g (leftFrame JG b i g)).symm
  rw [leftFrame_amb]
  have h2 := dG_one (b i)
  exact Psi_boundary (g.1 : ℂ) (circle_sq g.1) (g.2 : ℍ[ℝ]) (dG 1 (b i)) h2.1 h2.2

theorem core (b : Module.Basis (Fin 4) ℝ EG) (X : Option (Fin 4) → W → EW)
    (hX : ∀ i w, dW w (X i w) = Fb b w i) :
    IsFramedNullBordism JG IW (leftFrame JG b) glue X where
  compact := inferInstance
  hausdorff := inferInstance
  smooth_f := glue_smooth
  injective_f := glue_injective
  immersion_f := glue_immersion
  range_f := glue_range
  smooth_X i := smooth_lift IW ambW ambW_smooth dW_injective (fun w => Fb b w i)
    (Fb_smooth b i) (X i) (hX i)
  linearIndependent_X := core_li b X hX
  span_X w := by
    refine (core_li b X hX w).span_eq_top_of_card_eq_finrank' ?_
    change _ = Module.finrank ℝ EW
    simp
  outward := core_outward b X hX
  restrict := core_restrict b X hX

theorem exists_X (b : Fin 4 → EG) : ∃ X : Option (Fin 4) → W → EW,
    ∀ i w, dW w (X i w) = Fb b w i := by
  have h : ∀ i w, ∃ v, dW w v = Fb b w i := by
    intro i w
    refine dW_range w _ ?_
    cases i with
    | none => exact Psi_tangent _ _ _ _
    | some i => exact Psi_tangent _ _ _ _
  choose X hX using h
  exact ⟨X, hX⟩

/-! ### Inversion and right-invariant framings -/

def sig : ℂ × ℍ[ℝ] →L[ℝ] ℂ × ℍ[ℝ] := LinearMap.toContinuousLinearMap
  { toFun := fun p => (star p.1, star p.2)
    map_add' := by intro a b; simp
    map_smul' := by intro a b; ext <;> simp }

theorem sig_apply (p : ℂ × ℍ[ℝ]) : sig p = (star p.1, star p.2) := rfl

theorem ambG_inv (g : G) : ambG g⁻¹ = sig (ambG g) := by
  rw [sig_apply]
  refine Prod.ext (Circle.coe_inv_eq_conj g.1) ?_
  change ((g.2⁻¹ : S3) : ℍ[ℝ]) = star (g.2 : ℍ[ℝ])
  rw [Metric.unitSphere.coe_inv]
  refine inv_eq_of_mul_eq_one_right ?_
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self]
  simp

theorem inv_deriv (g : G) (v : EG) :
    dG g⁻¹ (mfderiv JG JG (fun x : G => x⁻¹) g v) = sig (dG g v) := by
  have h := dG_chain (fun x : G => x⁻¹) sig sig.contDiff ambG_inv g v
  rwa [ContinuousLinearMap.fderiv] at h

theorem inv_smooth : ContMDiff JG JG ∞ (fun x : G => x⁻¹) :=
  smooth_G _ (by
    have : ambG ∘ (fun x : G => x⁻¹) = sig ∘ ambG := funext ambG_inv
    rw [this]; exact sig.contDiff.contMDiff.comp ambG_smooth)

theorem sig_injective : Function.Injective sig := by
  intro a b h
  rw [sig_apply, sig_apply, Prod.mk.injEq] at h
  exact Prod.ext (star_injective h.1) (star_injective h.2)

theorem comp_deriv (g : G) (v : EG) :
    (mfderiv JG IW (fun x : G => glue x⁻¹) g v : EW) =
      mfderiv JG IW glue g⁻¹ (mfderiv JG JG (fun x : G => x⁻¹) g v) := by
  have h := mfderiv_comp g (I' := JG) (g := glue) (f := fun x : G => x⁻¹)
    (glue_smooth.mdifferentiableAt (by simp)) (inv_smooth.mdifferentiableAt (by simp))
  exact congrArg (fun L : EG →L[ℝ] EW => L v) h

theorem right_of_left (b b' : Fin 4 → EG) (hb : ∀ i, b' i = -b i)
    (X : Option (Fin 4) → W → EW) (h : IsFramedNullBordism JG IW (leftFrame JG b') glue X) :
    IsFramedNullBordism JG IW (rightFrame JG b) (fun g => glue g⁻¹) X where
  compact := h.compact
  hausdorff := h.hausdorff
  smooth_f := glue_smooth.comp inv_smooth
  injective_f := glue_injective.comp inv_injective
  immersion_f g := by
    intro v w hvw
    have h1 := (comp_deriv g v).symm.trans (hvw.trans (comp_deriv g w))
    have h2 := glue_immersion g⁻¹ h1
    have h3 := (inv_deriv g v).symm.trans ((congrArg (dG g⁻¹) h2).trans (inv_deriv g w))
    exact dG_injective g (sig_injective h3)
  range_f := by
    rw [← glue_range]
    exact inv_surjective.range_comp glue
  smooth_X := h.smooth_X
  linearIndependent_X := h.linearIndependent_X
  span_X := h.span_X
  outward g := h.outward g⁻¹
  restrict i g := by
    refine (h.restrict i g⁻¹).trans ?_
    refine Eq.trans ?_ (comp_deriv g (rightFrame JG b i g)).symm
    refine congrArg (mfderiv JG IW glue g⁻¹) ?_
    refine dG_injective g⁻¹ ?_
    refine (leftFrame_amb b' i g⁻¹).trans ?_
    refine Eq.trans ?_ (inv_deriv g (rightFrame JG b i g)).symm
    rw [rightFrame_amb, ambG_inv, hb, map_neg]
    have h2 := dG_one (b i)
    have h3 : sig (dG 1 (b i)) = -dG 1 (b i) := by
      rw [sig_apply]
      refine Prod.ext (Complex.ext ?_ ?_) (Quaternion.ext _ _ ?_ ?_ ?_ ?_) <;> simp [h2.1, h2.2]
    rw [← h3]
    simp only [sig_apply]
    refine Prod.ext ?_ ?_
    · change star _ * star _ = star (_ * _)
      rw [star_mul]
    · change star _ * star _ = star (_ * _)
      rw [star_mul]

/-! ### The standard basis -/

theorem lieBasis_re (i : Fin 4) : (lieBasis i).1.re = 0 ∧ (lieBasis i).2.re = 0 := by
  fin_cases i <;> exact ⟨by simp [lieBasis], rfl⟩

theorem lieBasis_li : LinearIndependent ℝ lieBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_four] at hc
  have e0 : lieBasis 0 = (Complex.I, 0) := rfl
  have e1 : lieBasis 1 = (0, qmk 0 1 0 0) := rfl
  have e2 : lieBasis 2 = (0, qmk 0 0 1 0) := rfl
  have e3 : lieBasis 3 = (0, qmk 0 0 0 1) := rfl
  rw [e0, e1, e2, e3] at hc
  have h0 := congrArg (fun p : ℂ × ℍ[ℝ] => p.1.im) hc
  have h1 := congrArg (fun p : ℂ × ℍ[ℝ] => p.2.imI) hc
  have h2 := congrArg (fun p : ℂ × ℍ[ℝ] => p.2.imJ) hc
  have h3 := congrArg (fun p : ℂ × ℍ[ℝ] => p.2.imK) hc
  simp at h0 h1 h2 h3
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem std_basis : ∃ b : Module.Basis (Fin 4) ℝ EG, ∀ i, dG 1 (b i) = lieBasis i := by
  choose v hv using fun i => dG_one_range (lieBasis i) (lieBasis_re i).1 (lieBasis_re i).2
  have hli : LinearIndependent ℝ v := by
    refine LinearIndependent.of_comp (dG 1).toLinearMap ?_
    have : (dG 1).toLinearMap ∘ v = lieBasis := funext hv
    rw [this]; exact lieBasis_li
  refine ⟨basisOfLinearIndependentOfCardEqFinrank hli (by simp), fun i => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank, hv]

theorem Fb_std (b : Fin 4 → EG) (hb : ∀ i, dG 1 (b i) = lieBasis i) (w : W)
    (i : Option (Fin 4)) : Fb b w i = frameFormula w.1 w.2 i := by
  have e0 : lieBasis 0 = (Complex.I, 0) := rfl
  have e1 : lieBasis 1 = (0, qmk 0 1 0 0) := rfl
  have e2 : lieBasis 2 = (0, qmk 0 0 1 0) := rfl
  have e3 : lieBasis 3 = (0, qmk 0 0 0 1) := rfl
  rcases i with _ | i
  · simp [Fb, Psi]
  · change Psi w.1 w.2 0 (dG 1 (b i)) = _
    rw [hb]
    fin_cases i
    · change Psi w.1 w.2 0 (lieBasis 0) = frameFormula w.1 w.2 (some 0)
      rw [e0]; simp [Psi]
    · change Psi w.1 w.2 0 (lieBasis 1) = frameFormula w.1 w.2 (some 1)
      rw [e1]; simp [Psi]
    · change Psi w.1 w.2 0 (lieBasis 2) = frameFormula w.1 w.2 (some 2)
      rw [e2]; simp [Psi]
    · change Psi w.1 w.2 0 (lieBasis 3) = frameFormula w.1 w.2 (some 3)
      rw [e3]; simp [Psi]

/-! ### Unit quaternions are `SU(2)` -/

theorem su_mem (q : S3) : suMatrix q ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  have h := S3_sq q
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [suMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
      first | ring1 | linear_combination h
  · rw [Matrix.det_fin_two]
    apply Complex.ext <;> simp [suMatrix] <;> first | ring1 | linear_combination h

theorem su_mul (p q : ℍ[ℝ]) : suMatrix (p * q) = suMatrix p * suMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [suMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem su_inv (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    A 1 0 = -star (A 0 1) ∧ A 1 1 = star (A 0 0) := by
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff'] at hA
  have h1 : star A = A.adjugate := by
    calc star A = star A * (A * A.adjugate) := by rw [Matrix.mul_adjugate, hA.2]; simp
      _ = A.adjugate := by rw [← mul_assoc, hA.1, one_mul]
  rw [Matrix.adjugate_fin_two] at h1
  have h2 := congrFun (congrFun h1 0) 0
  have h3 := congrFun (congrFun h1 1) 0
  simp [Matrix.star_apply] at h2 h3
  constructor
  · have := congrArg Neg.neg h3
    simpa using this.symm
  · exact h2.symm

def suEquiv : S3 ≃* Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toFun q := ⟨suMatrix q, su_mem q⟩
  invFun A := ⟨qmk (A.1 0 0).re (A.1 0 0).im (A.1 0 1).re (A.1 0 1).im, by
    obtain ⟨h1, h2⟩ := su_inv A.1 A.2
    have h3 := (Matrix.mem_specialUnitaryGroup_iff.1 A.2).2
    rw [Matrix.det_fin_two, h1, h2] at h3
    have h4 := congrArg Complex.re h3
    simp at h4
    have h5 : ‖qmk (A.1 0 0).re (A.1 0 0).im (A.1 0 1).re (A.1 0 1).im‖ *
        ‖qmk (A.1 0 0).re (A.1 0 0).im (A.1 0 1).re (A.1 0 1).im‖ = 1 := by
      rw [← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
      simp only [qmk_re, qmk_imI, qmk_imJ, qmk_imK]
      linear_combination h4
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (qmk (A.1 0 0).re (A.1 0 0).im (A.1 0 1).re (A.1 0 1).im)]⟩
  left_inv q := Subtype.ext rfl
  right_inv A := by
    obtain ⟨h1, h2⟩ := su_inv A.1 A.2
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · rfl
    · refine Eq.trans ?_ h1.symm
      apply Complex.ext <;> simp [suMatrix]
    · refine Eq.trans ?_ h2.symm
      apply Complex.ext <;> simp [suMatrix]
  map_mul' p q := Subtype.ext (su_mul p q)

theorem suEquiv_continuous : Continuous suEquiv := by
  refine Continuous.subtype_mk ?_ _
  have hv : Continuous fun q : S3 => (q : ℍ[ℝ]) := continuous_subtype_val
  have h0 := Quaternion.continuous_re.comp hv
  have h1 := Quaternion.continuous_imI.comp hv
  have h2 := Quaternion.continuous_imJ.comp hv
  have h3 := Quaternion.continuous_imK.comp hv
  have hc : ∀ a b : S3 → ℝ, Continuous a → Continuous b →
      Continuous fun q => (⟨a q, b q⟩ : ℂ) := by
    intro a b ha hb
    exact Complex.equivRealProdCLM.symm.continuous.comp (ha.prodMk hb)
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j
  · exact hc (fun q => (q : ℍ[ℝ]).re) (fun q => (q : ℍ[ℝ]).imI) h0 h1
  · exact hc (fun q => (q : ℍ[ℝ]).imJ) (fun q => (q : ℍ[ℝ]).imK) h2 h3
  · exact hc (fun q => -(q : ℍ[ℝ]).imJ) (fun q => (q : ℍ[ℝ]).imK) h2.neg h3
  · exact hc (fun q => (q : ℍ[ℝ]).re) (fun q => -(q : ℍ[ℝ]).imI) h0 h1.neg

theorem suEquiv_symm_continuous : Continuous suEquiv.symm := by
  refine Continuous.subtype_mk ?_ _
  have h : ∀ i j, Continuous fun A : Matrix.specialUnitaryGroup (Fin 2) ℂ => A.1 i j :=
    fun i j => (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  have h' : Continuous fun v : (ℝ × ℝ) × (ℝ × ℝ) => qmk v.1.1 v.1.2 v.2.1 v.2.2 :=
    (cd_mk (contDiff_fst.comp contDiff_fst) (contDiff_snd.comp contDiff_fst)
      (contDiff_fst.comp contDiff_snd) (contDiff_snd.comp contDiff_snd)).continuous
  exact h'.comp
    (((Complex.continuous_re.comp (h 0 0)).prodMk (Complex.continuous_im.comp (h 0 0))).prodMk
      ((Complex.continuous_re.comp (h 0 1)).prodMk (Complex.continuous_im.comp (h 0 1))))

theorem final_left (b : Module.Basis (Fin 4) ℝ EG) :
    ∃ X : Option (Fin 4) → W → EW, IsFramedNullBordism JG IW (leftFrame JG b) glue X := by
  obtain ⟨X, hX⟩ := exists_X b
  exact ⟨X, core b X hX⟩

theorem final_right (b : Module.Basis (Fin 4) ℝ EG) :
    ∃ X : Option (Fin 4) → W → EW,
      IsFramedNullBordism JG IW (rightFrame JG b) (fun g => glue g⁻¹) X := by
  obtain ⟨X, hX⟩ := final_left (b.map (LinearEquiv.neg ℝ))
  exact ⟨X, right_of_left b _ (fun i => by simp) X hX⟩

end OMA.Aux

open OMA.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_459946.main := by
  refine ⟨⟨suEquiv, suEquiv_continuous, suEquiv_symm_continuous, fun q => rfl⟩,
    ⟨ambW_smooth, dW_injective⟩, ?_, fun b => ⟨final_left b, final_right b⟩⟩
  obtain ⟨b, hb⟩ := std_basis
  obtain ⟨X, hX⟩ := exists_X b
  exact ⟨b, X, hb, fun i w => (hX i w).trans (Fb_std b hb w i), core b X hX⟩
