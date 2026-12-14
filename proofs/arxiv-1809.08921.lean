import OMAStatements.S_arxiv_1809_08921
import Mathlib
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_08921.main := by
  intro G H V W _ _ _ _ _ _ _ _ _ _ _ _ ρ τ _ _ _ _
  constructor
  · rintro ⟨f, f', u, u', h1, h2, h3, h4, h5, _⟩
    let U : G ≃ₜ* H :=
      { toFun := u'
        invFun := u
        left_inv := h3
        right_inv := h4
        map_mul' := map_mul u'
        continuous_toFun := u'.continuous
        continuous_invFun := u.continuous }
    let Fe : V ≃ₗᵢ[ℝ] W :=
      { toLinearEquiv := LinearEquiv.mk f.toLinearMap f' h1 h2
        norm_map' := f.norm_map }
    refine ⟨U, Fe, fun g v => ?_⟩
    have := h5 (u' g) v
    rw [h3 g] at this
    exact this
  · rintro ⟨u, f, hf⟩
    let a : H →ₜ* G :=
      { toMonoidHom := u.symm.toMulEquiv.toMonoidHom
        continuous_toFun := u.symm.continuous }
    let b : G →ₜ* H :=
      { toMonoidHom := u.toMulEquiv.toMonoidHom
        continuous_toFun := u.continuous }
    refine ⟨f.toLinearIsometry, f.symm.toLinearIsometry, a, b, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; simp
    · intro w; simp
    · intro g; exact u.symm_apply_apply g
    · intro h; exact u.apply_symm_apply h
    · intro h v
      have := hf (u.symm h) v
      rw [u.apply_symm_apply] at this
      exact this
    · intro g w
      have := hf g (f.symm w)
      rw [LinearIsometryEquiv.apply_symm_apply] at this
      show f.symm (τ (u g) w) = ρ g (f.symm w)
      rw [← this]
      simp
