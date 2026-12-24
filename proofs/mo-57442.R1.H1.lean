import OMAReductions.R_mo_57442_R1

/- Credit: @bigdegenenergy -/

open OMA.S_mo_57442 AlgebraicTopology CategoryTheory

private theorem even_finrank_of_square (V : Type) [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V] (T : V →ₗ[ℚ] V)
    (hT : T.comp T = -(LinearMap.id : V →ₗ[ℚ] V)) : Even (Module.finrank ℚ V) := by
  by_contra hn
  have ho := Nat.not_even_iff_odd.mp hn
  have hd := congrArg LinearMap.det hT
  rw [LinearMap.det_comp, ← neg_one_smul ℚ (LinearMap.id : V →ₗ[ℚ] V),
    LinearMap.det_smul, LinearMap.det_id, mul_one, ho.neg_one_pow] at hd
  nlinarith [mul_self_nonneg (LinearMap.det T)]

theorem OMA.solution : OMA.R_mo_57442_R1.H1 := by
  intro M _ h k hk
  letI : Module.Finite ℚ (BettiSpace M k) := h.1 k hk
  obtain ⟨e, he⟩ := h.2
  let F := (singularHomologyFunctor (ModuleCat.{0} ℚ) k).obj (ModuleCat.of ℚ ℚ)
  let f := TopCat.ofHom (⟨e, e.continuous⟩ : C(M, M))
  have hs : (F.map (f ≫ f)).hom = -(LinearMap.id : BettiSpace M k →ₗ[ℚ] BettiSpace M k) := he k hk
  rw [F.map_comp] at hs
  change (F.map f).hom.comp (F.map f).hom = _ at hs
  obtain ⟨r, hr⟩ := even_finrank_of_square (BettiSpace M k) (F.map f).hom hs
  have hr' : Module.finrank ℚ (BettiSpace M k) = 2 * r := by omega
  exact ⟨r, ⟨(Module.finBasisOfFinrankEq ℚ (BettiSpace M k) hr').equivFun⟩⟩
