import OMAStatements.S_mo_23448

open OMA.S_mo_23448 CategoryTheory HomologicalComplex TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_23448.main := by
  intro k _ _
  refine ⟨?_, ?_⟩
  · intro S T h h' φ n
    have hnat : connection h n ≫ homologyMap φ.τ₁ (n + 1) =
        homologyMap φ.τ₃ n ≫ connection h' n :=
      HomologicalComplex.HomologySequence.δ_naturality φ h h' n (n + 1) rfl
    refine ⟨hnat, ?_⟩
    intro x y hx hzx
    have h1 := congrArg (fun f => f x) hnat
    dsimp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h1
    rw [hzx, map_zero, hx] at h1
    exact h1.symm
  · intro A L _ _ _ _ _ _ _ _
    haveI : Algebra.FormallyEtale A L :=
      Algebra.FormallyEtale.of_isLocalization (Rₘ := L) (nonZeroDivisors A)
    refine ⟨KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k A L, ?_⟩
    intro a
    simp [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_apply,
      KaehlerDifferential.mapBaseChange_tmul]
