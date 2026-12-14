import OMAStatements.S_mo_253989
import Mathlib

open Filter Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_253989.main := by
  intro 𝕜 _ E _ _ _ A U b x₀ _ hU hb hx₀ _ hInv
  obtain ⟨B, hB⟩ := hInv
  let db : E →L[𝕜] E := fderiv 𝕜 b x₀
  let I : E ≃L[𝕜] E := ContinuousLinearEquiv.refl 𝕜 E
  let L : E →L[𝕜] E := (I : E →L[𝕜] E) - db.comp B
  let shift : E → E := fun z => (x₀ : E) + B z
  let F : E → E := fun z => A x₀ + L z + b (shift z)
  have hShift : shift 0 = (x₀ : E) := by simp [shift]
  have hb₀ : AnalyticAt 𝕜 b (x₀ : E) := hb _ hx₀
  have haShift (z : E) : AnalyticAt 𝕜 shift z := by
    exact analyticAt_const.add (B.analyticAt z)
  have haPart : AnalyticAt 𝕜 (fun z => b (shift z)) 0 :=
    hb₀.fun_comp_of_eq (haShift 0) hShift
  have haBase : AnalyticAt 𝕜 (fun z => A x₀ + L z) 0 :=
    analyticAt_const.add (L.analyticAt 0)
  have haF : AnalyticAt 𝕜 F 0 := haBase.add haPart
  have hdShift : HasStrictFDerivAt shift B (0 : E) :=
    (B.hasStrictFDerivAt (x := 0)).const_add (x₀ : E)
  have hdB : HasStrictFDerivAt b db (shift 0) := hShift.symm ▸ hb₀.hasStrictFDerivAt
  have hdPart : HasStrictFDerivAt (fun z => b (shift z)) (db.comp B) (0 : E) :=
    hdB.comp 0 hdShift
  have hdBase : HasStrictFDerivAt (fun z => A x₀ + L z) L (0 : E) :=
    (L.hasStrictFDerivAt (x := 0)).const_add (A x₀)
  have hL : L + db.comp B = (I : E →L[𝕜] E) := sub_add_cancel _ _
  have hdF : HasStrictFDerivAt F (I : E →L[𝕜] E) (0 : E) := by
    have hsum : ((fun z : E => A x₀ + L z) + fun z => b (shift z)) = F := by
      funext z
      simp only [Pi.add_apply, F]
    simpa only [hsum, hL] using hdBase.add hdPart
  let e : OpenPartialHomeomorph E E := hdF.toOpenPartialHomeomorph F
  have he₀ : (0 : E) ∈ e.source := hdF.mem_toOpenPartialHomeomorph_source
  have hTarget : F 0 ∈ e.target := hdF.image_mem_toOpenPartialHomeomorph_target
  have heSymm : e.symm (F 0) = 0 := e.left_inv he₀
  have haInv : AnalyticAt 𝕜 e.symm (F 0) :=
    e.analyticAt_symm' (i := I) he₀ haF hdF.hasFDerivAt.fderiv
  let ψ : E → E := fun y => shift (e.symm y)
  have haψ : AnalyticAt 𝕜 ψ (F 0) := (haShift _).fun_comp haInv
  have hψ₀ : ψ (F 0) = (x₀ : E) := by
    change shift (e.symm (F 0)) = (x₀ : E)
    rw [heSymm, hShift]
  have hInU : ∀ᶠ y in 𝓝 (F 0), ψ y ∈ U :=
    haψ.continuousAt (hU.mem_nhds (hψ₀.symm ▸ hx₀))
  have hInTarget : ∀ᶠ y in 𝓝 (F 0), y ∈ e.target :=
    e.open_target.mem_nhds hTarget
  have hgood : {y | AnalyticAt 𝕜 ψ y ∧ ψ y ∈ U ∧ y ∈ e.target} ∈ 𝓝 (F 0) :=
    haψ.eventually_analyticAt.and (hInU.and hInTarget)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hgood
  have hF₀ : F 0 = A x₀ + b x₀ := by simp [F, hShift]
  refine ⟨Metric.ball (F 0) r, ψ, Metric.isOpen_ball, ?_, ?_, ?_⟩
  · rw [← hF₀]
    exact Metric.mem_ball_self hr
  · intro y hy
    exact (hball hy).1
  · intro y hy
    obtain ⟨_, hyU, hyT⟩ := hball hy
    let z := e.symm y
    obtain ⟨hz, hAz⟩ := hB z
    have hyD : ψ y ∈ A.domain := A.domain.add_mem x₀.property hz
    have hAL : A ⟨B z, hz⟩ = L z := by
      change A ⟨B z, hz⟩ = z - db (B z)
      exact eq_sub_iff_add_eq.mpr hAz
    refine ⟨hyD, hyU, ?_⟩
    change A (x₀ + (⟨B z, hz⟩ : A.domain)) + b (shift z) = y
    rw [A.map_add, hAL]
    exact e.right_inv hyT
