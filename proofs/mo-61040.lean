import OMAStatements.S_mo_61040

open OMA.S_mo_61040

theorem OMA.solution : type_of% @OMA.S_mo_61040.main := by
  intro g _ ρ θ hθ
  let f : Gen g → Multiplicative ℝ := fun a =>
    Multiplicative.ofAdd (Classical.choose (Circle.exp_surjective (ρ (PresentedGroup.of a))))
  have hf : ∀ a, Circle.exp (Multiplicative.toAdd (f a)) = ρ (PresentedGroup.of a) := fun a =>
    Classical.choose_spec (Circle.exp_surjective (ρ (PresentedGroup.of a)))
  have hrel : ∀ r ∈ ({rel g} : Set (FreeGroup (Gen g))), FreeGroup.lift f r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst hr
    rw [rel, map_list_prod, List.map_map]
    apply List.prod_eq_one
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨i, _, rfl⟩ := hx
    simp only [Function.comp_apply, map_mul, map_inv, FreeGroup.lift_apply_of]
    rw [mul_comm (f (i, false)) (f (i, true)), mul_assoc, mul_assoc, mul_inv_cancel_left,
      mul_inv_cancel]
  let φ : Surface g →* Multiplicative ℝ := PresentedGroup.toGroup hrel
  let E : Multiplicative ℝ →* Circle :=
    { toFun := fun t => Circle.exp (Multiplicative.toAdd t)
      map_one' := by simp
      map_mul' := fun a b => Circle.exp_add _ _ }
  have hE : E.comp φ = ρ := by
    apply PresentedGroup.ext
    intro a
    simp only [MonoidHom.comp_apply, E, φ, PresentedGroup.toGroup.of, MonoidHom.coe_mk,
      OneHom.coe_mk]
    exact hf a
  have hm : ∀ x, ∃ m : ℤ, θ x = Multiplicative.toAdd (φ x) + m * (2 * Real.pi) := by
    intro x
    apply Circle.exp_eq_exp.mp
    rw [hθ x, ← hE]
    rfl
  choose m hm using hm
  refine ⟨m, fun x y => ?_⟩
  rw [hm x, hm y, hm (x * y), map_mul, toAdd_mul]
  push_cast
  ring
