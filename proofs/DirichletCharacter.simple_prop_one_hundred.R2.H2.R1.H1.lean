import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `DirichletCharacter.simple_prop_one_hundred.R2.H2.R1.H1`

We prove:
1. Every Dirichlet character modulo `2` equals `1`, hence has conductor `1 ≠ 2` and cannot be
   primitive.
2. For modulus `1`, `χ.LFunction = riemannZeta` by `DirichletCharacter.LFunction_modOne_eq`.
3. For any primitive Dirichlet character `χ` of modulus `M ≥ 3`, `χ ≠ 1` (since `conductor 1 = 1
   < 3 ≤ M = conductor χ`), and therefore `χ.LFunction` is entire by
   `DirichletCharacter.differentiable_LFunction`.
-/

private lemma q (χ : DirichletCharacter ℂ 2) : χ = 1 := MulChar.ext fun a => by
  rw [show (a : ZMod 2) = 1 from (by decide : ∀ x y : ZMod 2, x * y = 1 → x = 1) _ _ a.mul_inv, map_one, map_one]
theorem OMA.solution : OMA.R_DirichletCharacter_simple_prop_one_hundred_R2_H2_R1.H1 := by
  refine ⟨fun χ hχ => ?_, fun χ => DirichletCharacter.LFunction_modOne_eq, fun M _ hM3 χ hχ => ?_⟩
  · rw [DirichletCharacter.isPrimitive_def, q χ, DirichletCharacter.conductor_one] at hχ
    omega
  · have hne1 : χ ≠ 1 := fun h1 => by
      rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hχ
      omega
    exact ⟨hne1, DirichletCharacter.differentiable_LFunction hne1⟩
