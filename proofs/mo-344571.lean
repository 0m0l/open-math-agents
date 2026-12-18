import OMAStatements.S_mo_344571
import Mathlib

namespace OMADisproof344571
open CategoryTheory MonoidalCategory Limits

theorem key (𝒜 : Type 1) [Category.{0} 𝒜] [Preadditive 𝒜]
    [Linear ℚ 𝒜] [MonoidalCategory 𝒜]
    (F : 𝒜 ⥤ ModuleCat.{0} ℚ) [F.Faithful] [F.Additive] [F.Linear ℚ] [F.Monoidal]
    (hF : ∀ X : 𝒜, Module.Finite ℚ (F.obj X))
    [HasColimitsOfShape (Discrete ℕ) 𝒜] : False := by
  let U : 𝒜 := 𝟙_ 𝒜
  let C : 𝒜 := ∐ (fun _ : ℕ => U)
  -- U is not zero
  have hU : (𝟙 U : U ⟶ U) ≠ 0 := by
    intro h0
    have h1 : 𝟙 (F.obj U) = 0 := by
      rw [← F.map_id, h0, ← zero_smul ℚ (0 : U ⟶ U), Functor.map_smul, zero_smul]
    let e := Functor.Monoidal.εIso F
    have h2 : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) = 0 := by
      rw [← e.hom_inv_id, ← Category.id_comp e.inv, ← Category.assoc, Category.assoc e.hom, h1]
      simp
    have h3 := congrArg (fun f => f.hom (1 : ℚ)) h2
    simp at h3
    first | exact one_ne_zero h3 | exact absurd h3 (by norm_num) | exact (one_ne_zero (α := ℚ) h3)
  let pr : ℕ → (C ⟶ U) := fun n => Sigma.desc (fun m => (if m = n then 𝟙 U else 0 : U ⟶ U))
  have hpr : ∀ m n, (Sigma.ι (fun _ : ℕ => U) m ≫ pr n : U ⟶ U) = (if m = n then 𝟙 U else 0 : U ⟶ U) := by
    intro m n; simp [pr]
  let v : ℕ → (U ⟶ C) := fun n => Sigma.ι (fun _ : ℕ => U) n
  have hli : LinearIndependent ℚ v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have := congrArg (fun f => f ≫ pr i) hg
    simp only [Preadditive.sum_comp, Linear.smul_comp, v, hpr, Limits.zero_comp] at this
    rw [Finset.sum_eq_single i] at this
    · simp only [if_pos rfl] at this
      by_contra hne
      apply hU
      have := congrArg (fun f => (g i)⁻¹ • f) this
      simpa [smul_smul, inv_mul_cancel₀ hne] using this
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hi h
  let L : (U ⟶ C) →ₗ[ℚ] (F.obj U →ₗ[ℚ] F.obj C) :=
    (ModuleCat.homLinearEquiv (S := ℚ)).toLinearMap ∘ₗ F.mapLinearMap ℚ
  have hL : Function.Injective L := by
    intro a b hab
    apply F.map_injective
    exact ModuleCat.hom_ext (by simpa [L] using hab)
  haveI := hF U
  haveI := hF C
  haveI : Module.Finite ℚ (U ⟶ C) := Module.Finite.of_injective L hL
  have := hli.finite
  exact not_finite ℕ

end OMADisproof344571

open CategoryTheory in
noncomputable instance OMADisproof344571.rigidFG : RigidCategory (FGModuleCat.{0} ℚ) :=
  BraidedCategory.rigidCategoryOfRightRigidCategory

open CategoryTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344571.main) := by
  intro h
  obtain ⟨B, _, _, _, e, _⟩ := h ℚ (FGModuleCat.{0} ℚ) (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))
    (fun X => ⟨X.2, inferInstance⟩)
  haveI : Limits.HasColimitsOfShape (Discrete ℕ) (FGModuleCat.{0} ℚ) :=
    Adjunction.hasColimitsOfShape_of_equivalence e.functor
  exact OMADisproof344571.key (FGModuleCat.{0} ℚ) (forget₂ (FGModuleCat.{0} ℚ) (ModuleCat.{0} ℚ))
    (fun X => X.2)
