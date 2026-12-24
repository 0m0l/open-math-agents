import OMAStatements.S_mo_462121
import Mathlib

/-!
Use the additive complex plane with the character exp(i Re z).
Its orbit at one is bounded and nonconstant, contradicting Liouville.
The auxiliary compact manifold can be empty.
-/

open Complex OMA.S_mo_462121 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462121.main) := by
  intro h
  let _ : TopologicalSpace Empty := ⊥
  let _ := ChartedSpace.empty ℂ Empty
  let f : ℂ → ℂ := fun z => exp (z.re * I)
  have hd : Differentiable ℂ f := by
    let d : @RepData ℂ (inferInstanceAs (Group (Multiplicative ℂ))) (fun _ => ℂ) _ _ :=
      @RepData.mk ℂ (inferInstanceAs (Group (Multiplicative ℂ))) (fun _ => ℂ) _ _
        (fun z _ => f z • LinearMap.id)
    have H := @h ℂ (inferInstanceAs (Group (Multiplicative ℂ))) _ _ _ Empty Unit _ _ _ _ (fun _ => ℂ) _ _ d
      (by
        intro i v
        change f 0 * v = v
        simp [f])
      (by
        intro z w i v
        change f (z + w) * v = f z * (f w * v)
        simp [f, add_mul, exp_add, mul_assoc]) 0 1
    change MDifferentiable (modelWithCornersSelf ℂ ℂ) (modelWithCornersSelf ℂ ℂ)
      (fun z => f z * 1) at H
    simpa using mdifferentiable_iff_differentiable.mp H
  have hb : Bornology.IsBounded (Set.range f) := by
    apply isBounded_iff_forall_norm_le.mpr
    refine ⟨1, ?_⟩
    rintro _ ⟨z, rfl⟩
    simp [f, norm_exp]
  have he := hd.apply_eq_apply_of_bounded hb 0 (Real.pi : ℂ)
  norm_num [f, exp_pi_mul_I] at he
