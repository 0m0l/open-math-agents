import OMAStatements.S_mo_58227

open MeasureTheory Set
open OMA.S_mo_58227

namespace OMA.Mo58227

private lemma force_zero {Ω : Set Space} {T : ℝ} {f : SpaceTime → Space}
    (hf : SmoothCompactIn (cylinder Ω T) f) : f = 0 := by
  let z : SpaceTime := (0, 0)
  have hz : z ∉ tsupport f := by
    intro hz
    exact (hf.2.2 hz).2.1.false
  have he : f =ᶠ[nhds z] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hz] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  have ha : AnalyticOnNhd ℝ f univ := hf.1.analyticOnNhd
  have h := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (mem_univ z) he
  exact funext fun x => h (mem_univ x)

end OMA.Mo58227

theorem OMA.solution : type_of% @OMA.S_mo_58227.main := by
  intro Ω hΩ hboundary T hT r s r₁ s₁ p hr hs hr₁ hs₁ hp hpFinite
    haExp hbExp a b f ha hb hf
  have hf0 := OMA.Mo58227.force_zero hf
  subst f
  let v : LpVelocity Ω T p :=
    { u := 0
      dt := 0
      dx := 0
      dxx := 0
      u_mem := by simp
      dt_mem := by simp
      dx_mem := fun _ => by simp
      dxx_mem := fun _ _ => by simp
      weak_dt := fun _ => by simp [HasWeakDerivative]
      weak_dx := fun _ _ => by simp [HasWeakDerivative]
      weak_dxx := fun _ _ _ => by simp [HasWeakDerivative] }
  refine ⟨v, 0, 0, ?_⟩
  refine ⟨locallyIntegrableOn_zero, locallyIntegrableOn_zero, ?_, ?_⟩
  · intro i
    simp [HasWeakDerivative]
  · exact Filter.Eventually.of_forall fun z => by simp [v]
