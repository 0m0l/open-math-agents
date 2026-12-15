import OMAStatements.S_mo_74897

open OMA.S_mo_74897
open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace OMA.P_mo_74897

lemma sq_gen {R : Type} [CommRing R] (x y : R) :
    x ⊗ₜ[R] y = (x * y) • ((1 : R) ⊗ₜ[R] (1 : R)) := by
  calc
    x ⊗ₜ[R] y = (x • (1 : R)) ⊗ₜ[R] (y • (1 : R)) := by simp
    _ = _ := TensorProduct.smul_tmul_smul _ _ _ _

lemma sq_ext {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    {f g : R ⊗[R] R →ₗ[R] M}
    (h : f (1 ⊗ₜ 1) = g (1 ⊗ₜ 1)) : f = g := by
  apply TensorProduct.ext'
  intro x y
  rw [sq_gen, map_smul, map_smul, h]

lemma cube_ext {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    {f g : (R ⊗[R] R) ⊗[R] R →ₗ[R] M}
    (h : f ((1 ⊗ₜ 1) ⊗ₜ 1) = g ((1 ⊗ₜ 1) ⊗ₜ 1)) : f = g := by
  apply TensorProduct.ext_threefold
  intro x y z
  have hg : (x ⊗ₜ[R] y) ⊗ₜ[R] z =
      (x * y * z) • (((1 : R) ⊗ₜ[R] 1) ⊗ₜ[R] 1) := by
    calc
      (x ⊗ₜ[R] y) ⊗ₜ[R] z =
          ((x * y) • ((1 : R) ⊗ₜ[R] (1 : R))) ⊗ₜ[R] (z • (1 : R)) := by
        rw [sq_gen x y]
        simp
      _ = _ := TensorProduct.smul_tmul_smul _ _ _ _
  rw [hg, map_smul, map_smul, h]

set_option maxHeartbeats 800000 in
noncomputable def model (R : Type) [CommRing R] (a b : R) (hab : a * b = 1) :
    FrobeniusObject (FGModuleCat R) where
  X := 𝟙_ (FGModuleCat R)
  mul := (λ_ (𝟙_ (FGModuleCat R))).hom
  unit := 𝟙 _
  comul := FGModuleCat.ofHom ((TensorProduct.lid R R).symm.toLinearMap.comp (LinearMap.mulLeft R b))
  counit := FGModuleCat.ofHom (LinearMap.mulLeft R a)
  mul_assoc := by
    apply FGModuleCat.hom_ext
    apply cube_ext
    change ((1 : R) * 1) * 1 = 1 * (1 * 1)
    simp
  unit_mul := by
    apply FGModuleCat.hom_ext
    apply sq_ext
    rfl
  mul_unit := by
    apply FGModuleCat.hom_ext
    apply sq_ext
    rfl
  mul_comm := by
    apply FGModuleCat.hom_ext
    apply sq_ext
    rfl
  comul_assoc := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (1 : R) ⊗ₜ[R] ((b * 1) ⊗ₜ[R] (b * 1)) =
      (1 : R) ⊗ₜ[R] ((1 : R) ⊗ₜ[R] (b * (b * 1)))
    simp only [mul_one]
    rw [sq_gen b b, sq_gen 1 (b*b), one_mul]
  counit_comul := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (a * 1) ⊗ₜ[R] (b * 1) = (1 : R) ⊗ₜ[R] (1 : R)
    rw [mul_one, mul_one, sq_gen, hab, one_smul]
  comul_counit := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (1 : R) ⊗ₜ[R] (a * (b * 1)) = (1 : R) ⊗ₜ[R] (1 : R)
    rw [mul_one, hab]
  comul_comm := by
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    change (b * 1) ⊗ₜ[R] (1 : R) = (1 : R) ⊗ₜ[R] (b * 1)
    rw [mul_one, sq_gen b 1, sq_gen 1 b, mul_one, one_mul]
  frobenius_left := by
    apply FGModuleCat.hom_ext
    apply sq_ext
    change ((1 : R) * 1) ⊗ₜ[R] (b * 1) = (1 : R) ⊗ₜ[R] (b * (1 * 1))
    simp
  frobenius_right := by
    apply FGModuleCat.hom_ext
    apply sq_ext
    change (1 : R) ⊗ₜ[R] ((b * 1) * 1) = (1 : R) ⊗ₜ[R] (b * (1 * 1))
    simp

end OMA.P_mo_74897

open OMA.P_mo_74897

theorem OMA.solution : type_of% @OMA.S_mo_74897.main := by
  constructor
  · intro h
    have he := Quotient.exact h
    have hf := (show Diagram.Equivalent Diagram.sphere Diagram.twoSpheres from he)
      (FGModuleCat ℚ) (model ℚ 2 (1/2) (by norm_num))
    have hs := congrArg (fun f => f.hom.hom (1 : ℚ)) hf
    change (2 : ℚ) * 1 = 2 * (2 * 1) at hs
    norm_num at hs
  constructor
  · intro A
    change A.unit ≫ A.counit = (A.unit ≫ A.counit) ≫ (A.unit ≫ A.counit)
    let f : (ZMod 2) →ₗ[ZMod 2] (ZMod 2) := (A.unit ≫ A.counit).hom.hom
    apply FGModuleCat.hom_ext
    change f = f.comp f
    apply LinearMap.ext_ring
    change f 1 = f (f 1)
    have h : f (f 1) = (f 1) * (f 1) := by
      conv_lhs => rw [← mul_one (f 1), ← smul_eq_mul, map_smul]
      rfl
    rw [h]
    generalize f 1 = x
    fin_cases x <;> rfl
  · exact ⟨model (ZMod 2) 1 1 (by simp)⟩
