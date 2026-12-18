import OMAStatements.S_arxiv_1809_08921
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08921.main := by
  intro G H V W _ _ _ _ _ _ _ _ _ _ _ _ ρ τ _ _ _ _
  constructor
  · rintro ⟨f, k, a, b, hf, hk, ha, hb, eqn, _⟩
    let e : G ≃ₜ* H := { toFun := b, invFun := a, left_inv := ha, right_inv := hb, map_mul' := b.map_mul, continuous_toFun := b.continuous, continuous_invFun := a.continuous }
    let i : V ≃ₗᵢ[ℝ] W := { toFun := f, invFun := k, left_inv := hf, right_inv := hk, map_add' := f.map_add, map_smul' := f.map_smul, norm_map' := f.norm_map }
    refine ⟨e, i, fun g v => ?_⟩
    change f (ρ g v) = τ (b g) (f v)
    simpa only [ha g]  using eqn (b g) v
  · rintro ⟨e, i, he⟩
    refine ⟨i.toLinearIsometry, i.symm.toLinearIsometry, (ContinuousMonoidHom.toContinuousMonoidHom e.symm), (ContinuousMonoidHom.toContinuousMonoidHom e), i.left_inv, i.right_inv, e.left_inv, e.right_inv, ?_, ?_⟩
    · intro h v
      simpa using he (e.symm h) v
    · intro g w
      apply i.injective
      simpa using (he g (i.symm w)).symm
