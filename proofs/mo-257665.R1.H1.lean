import OMAReductions.R_mo_257665_R1

-- Credit: @vavo

open OMA.S_mo_257665
open scoped Quaternion

theorem OMA.solution : OMA.R_mo_257665_R1.H1 := by
  intro p q a b f g h
  let e := Quaternion.linearIsometryEquivTuple
  let u : Sphere 3 → ℍ := fun x => e.symm x.val
  have cu : Continuous u := e.symm.continuous.comp continuous_subtype_val
  have unit (x : Sphere 3) : ‖u x‖ = 1 := by
    rw [show u x = e.symm x.val from rfl, e.symm.norm_map]
    exact mem_sphere_zero_iff_norm.mp x.property
  have nz : u (f a) ≠ 0 := by
    intro z
    have := unit (f a)
    rw [z, norm_zero] at this
    exact zero_ne_one this
  let F := fun z : Sphere (p+1) × Sphere (q+1) =>
    e (u (f z.1) * (u (f a))⁻¹ * u (g z.2))
  have cont : Continuous F :=
    e.continuous.comp (((cu.comp (f.continuous.comp continuous_fst)).mul continuous_const).mul
      (cu.comp (g.continuous.comp continuous_snd)))
  have onSphere (z) : F z ∈ Metric.sphere 0 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    unfold F
    rw [e.norm_map, norm_mul, norm_mul, norm_inv, unit, unit, unit, inv_one, one_mul, one_mul]
  refine ⟨⟨fun z => ⟨F z, onSphere z⟩, cont.subtype_mk _⟩, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    change e (u (f x) * (u (f a))⁻¹ * u (g b)) = (f x).val
    rw [← h, mul_assoc, inv_mul_cancel₀ nz, mul_one]
    exact e.apply_symm_apply _
  · intro y
    apply Subtype.ext
    change e (u (f a) * (u (f a))⁻¹ * u (g y)) = (g y).val
    rw [mul_inv_cancel₀ nz, one_mul]
    exact e.apply_symm_apply _
