import OMAStatements.S_mo_48219

/-!
Proof for David Richter's MathOverflow question 48219.
We use the coproduct property twice, then check the derivation equation on
generators. The example is the classical special Jordan product, here with
the Lie algebra acting by commutators on endomorphisms in every degree.
For the classical product see R. D. Schafer, An Introduction to Nonassociative
Algebras, formula (10′). We scale that product by two.
-/

-- Credit: @fallen-blossom

open scoped DirectSum
open DirectSum

theorem OMA.solution : type_of% @OMA.S_mo_48219.main := by
  intro L _ _ _ Γ _ _ _
  constructor
  · intro V _ _ _ _ φ
    have act (a : Γ) (z : L) (x : V a) :
        ⁅z, lof ℂ Γ V a x⁆ = lof ℂ Γ V a ⁅z, x⁆ :=
      ((lieModuleOf ℂ Γ L V a).map_lie z x).symm
    constructor
    · intro hφ
      let μ : (⨁ a, V a) →ₗ[ℂ] (⨁ a, V a) →ₗ[ℂ] (⨁ a, V a) :=
        toModule ℂ Γ _ fun a =>
          (toModule ℂ Γ _ fun b =>
            ((φ a b).compr₂ (lof ℂ Γ V (a + b))).flip).flip
      have gen (a b : Γ) (x : V a) (y : V b) :
          μ (lof ℂ Γ V a x) (lof ℂ Γ V b y) = lof ℂ Γ V (a + b) (φ a b x y) := by
        simp only [μ, toModule_lof, LinearMap.flip_apply]
        rfl
      refine ⟨μ, ⟨gen, ?_⟩, ?_⟩
      · intro z u v
        induction u using DirectSum.induction_on with
        | zero => simp
        | add u w hu hw =>
          simp only [lie_add, map_add, LinearMap.add_apply, hu, hw]
          exact add_add_add_comm _ _ _ _
        | of a x =>
          induction v using DirectSum.induction_on with
          | zero => simp
          | add v w hv hw =>
            simp only [lie_add, map_add, hv, hw]
            exact add_add_add_comm _ _ _ _
          | of b y =>
            change ⁅z, μ (lof ℂ Γ V a x) (lof ℂ Γ V b y)⁆ =
              μ ⁅z, lof ℂ Γ V a x⁆ (lof ℂ Γ V b y) +
              μ (lof ℂ Γ V a x) ⁅z, lof ℂ Γ V b y⁆
            rw [gen, act, hφ a b z x y, map_add, act, act, gen, gen]
      · rintro ν ⟨hν, _⟩
        apply DirectSum.linearMap_ext ℂ
        intro a
        apply LinearMap.ext
        intro x
        apply DirectSum.linearMap_ext ℂ
        intro b
        apply LinearMap.ext
        intro y
        exact (hν a b x y).trans (gen a b x y).symm
    · rintro ⟨μ, ⟨gen, deriv⟩, _⟩ a b z x y
      have h := deriv z (lof ℂ Γ V a x) (lof ℂ Γ V b y)
      rw [gen, act, act, act, gen, gen, ← map_add] at h
      simpa only [component.lof_self] using congrArg (component ℂ Γ V (a + b)) h
  · intro W _ _ _ _ _
    let m := LinearMap.mul ℂ (Module.End ℂ W)
    let J := m + m.flip
    have hj (x y : Module.End ℂ W) : J x y = x * y + y * x := rfl
    refine ⟨J, hj, ?_, ?_, ?_, ?_⟩
    · intro a b z x y
      have rule (p q : Module.End ℂ W) : ⁅z, p * q⁆ = ⁅z, p⁆ * q + p * ⁅z, q⁆ := by
        apply LinearMap.ext
        intro v
        simp only [LieHom.lie_apply, Module.End.mul_apply, LinearMap.add_apply, map_sub]
        rw [← add_sub_assoc, sub_add_cancel]
      rw [hj, lie_add, rule, rule, hj, hj]
      ac_rfl
    · intro x y
      rw [hj, hj, add_comm]
    · intro x y
      simp only [hj, add_mul, mul_add, mul_assoc, add_assoc, add_left_comm, add_comm]
    · rw [hj, one_mul, ← two_smul ℂ]
      exact smul_ne_zero two_ne_zero one_ne_zero
