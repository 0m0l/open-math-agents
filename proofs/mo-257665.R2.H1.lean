import OMAReductions.R_mo_257665_R2

-- Credit: @bigdegenenergy.
open OMA.S_mo_257665 (Sphere WhiteheadProductsVanish)
open scoped Quaternion

private noncomputable def sphereHomeomorph : Metric.sphere (0 : ℍ) 1 ≃ₜ Sphere 3 :=
  Quaternion.linearIsometryEquivTuple.toHomeomorph.subtype (fun x => by
    change x ∈ Metric.sphere (0 : ℍ) 1 ↔
      Quaternion.linearIsometryEquivTuple x ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
    simp only [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map])

theorem OMA.solution : OMA.R_mo_257665_R2.H1 := by
  change WhiteheadProductsVanish (Sphere 3)
  intro p q a b f g heq
  let e := sphereHomeomorph
  let F := fun u => e.symm (f u)
  let G := fun v => e.symm (g v)
  have hF : Continuous F := e.symm.continuous.comp f.continuous
  have hG : Continuous G := e.symm.continuous.comp g.continuous
  have hbase : F a = G b := congrArg e.symm heq
  refine ⟨⟨fun z => e (F z.1 * (G b)⁻¹ * G z.2),
    e.continuous.comp ((hF.comp continuous_fst).mul continuous_const |>.mul
      (hG.comp continuous_snd))⟩, ?_, ?_⟩
  · intro u
    change e (F u * (G b)⁻¹ * G b) = f u
    rw [mul_assoc, inv_mul_cancel, mul_one]
    exact e.apply_symm_apply (f u)
  · intro v
    change e (F a * (G b)⁻¹ * G v) = g v
    rw [hbase, mul_inv_cancel, one_mul]
    exact e.apply_symm_apply (g v)
