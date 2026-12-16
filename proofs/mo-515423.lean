import OMAStatements.S_mo_515423

-- Problem: Separable commutative C(X, ℂ) is residually finite dimensional (MathOverflow 515423)
-- Upstream: statements/mo-515423.lean (declaration OMA.S_mo_515423.main)
-- Credit: @yhay81

open OMA.S_mo_515423 in
theorem OMA.solution : type_of% @OMA.S_mo_515423.main := by
  intro X _ _ _
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq X
  let Φ : C(X, ℂ) →⋆ₐ[ℂ] (ℕ → ℂ) :=
    { toFun := fun f n => f (x n)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl
      map_star' := fun _ => rfl }
  refine ⟨Φ, fun f g hfg => ?_⟩
  ext y
  have heq : (f : X → ℂ) = (g : X → ℂ) :=
    hx.equalizer f.continuous g.continuous (funext fun n => congrFun hfg n)
  exact congrFun heq y
