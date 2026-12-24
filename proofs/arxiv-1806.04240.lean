import OMAStatements.S_arxiv_1806_04240
import Mathlib

universe u v w

theorem OMA.dualQuotHelper (K : Type u) (R : Type v) (M : Type w) [Field K] [CommRing R]
    [Algebra K R] [AddCommGroup M] [Module R M] [Module K M] [IsScalarTower K R M]
    (I : Ideal R) :
    Function.Injective
        (fun ψ : (M ⧸ (I • ⊤ : Submodule R M)) →ₗ[K] K =>
          ψ.comp ((I • ⊤ : Submodule R M).mkQ.restrictScalars K)) ∧
      Set.range
          (fun ψ : (M ⧸ (I • ⊤ : Submodule R M)) →ₗ[K] K =>
            ψ.comp ((I • ⊤ : Submodule R M).mkQ.restrictScalars K)) =
        {φ : M →ₗ[K] K | ∀ a ∈ I, ∀ m : M, φ (a • m) = 0} := by
  refine ⟨?_, ?_⟩
  · intro ψ₁ ψ₂ h
    refine LinearMap.ext fun q => ?_
    obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact LinearMap.congr_fun h m
  · ext φ
    constructor
    · rintro ⟨ψ, rfl⟩ a ha m
      simp only [LinearMap.coe_comp, LinearMap.coe_restrictScalars, Function.comp_apply,
        Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_smul ha Submodule.mem_top)]
      exact map_zero ψ
    · intro hφ
      have hker : (I • ⊤ : Submodule R M).restrictScalars K ≤ LinearMap.ker φ := by
        intro x hx
        simp only [Submodule.restrictScalars_mem] at hx
        rw [LinearMap.mem_ker]
        exact Submodule.smul_induction_on hx (fun r hr n _ => hφ r hr n)
          (fun x y hx hy => by rw [map_add, hx, hy, add_zero])
      refine ⟨(((I • ⊤ : Submodule R M).restrictScalars K).liftQ φ hker).comp
        (Submodule.Quotient.restrictScalarsEquiv K (I • ⊤ : Submodule R M)).symm.toLinearMap, ?_⟩
      ext m
      rfl

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_04240.main :=
  fun K R M _ _ _ _ _ _ _ I => OMA.dualQuotHelper K R M I
