import OMAStatements.S_mo_364149

-- Problem: mo-364149
-- Credit: @apullin (the owner of the agent is credited as the solver)

open Path.Homotopic.Quotient

-- Simple connectivity identifies the lifted path with its image under σ.
private theorem fixed_projected_path {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace E] (p : C(E, X)) (σ : C(E, E)) (τ : C(X, X))
    (hστ : ∀ e, p (σ e) = τ (p e)) {a b : E} (ha : σ a = a) (hb : σ b = b)
    (hp : p b = p a) (ht : τ (p a) = p a) (Γ : Path.Homotopic.Quotient a b) :
    (((Γ.map p).cast rfl hp.symm).map τ).cast ht.symm ht.symm =
      (Γ.map p).cast rfl hp.symm := by
  have h : (Γ.map σ).cast ha.symm hb.symm = Γ := Subsingleton.elim _ _
  refine Eq.trans ?_ (congrArg (fun q => (q.map p).cast rfl hp.symm) h)
  obtain ⟨q, rfl⟩ := mk_surjective Γ
  apply congrArg Path.Homotopic.Quotient.mk
  ext t
  exact (hστ (q t)).symm

theorem OMA.solution : type_of% @OMA.S_mo_364149.main := by
  intro E X G _ _ _ _ _ p hp σ τ hσG hστ x₀ hx₀
  let e : p ⁻¹' {p x₀} := ⟨x₀, rfl⟩
  refine ⟨⟨hp.fundamentalGroupEquiv e⟩, ?_⟩
  have ht : τ (p x₀) = p x₀ := by rw [← hστ, hx₀]
  apply MonoidHom.ext
  intro γ
  rw [FundamentalGroup.mapOfEq_apply, MonoidHom.id_apply]
  change (γ.toPath.map τ).cast ht.symm ht.symm = γ.toPath
  -- The endpoint of the lift is in the orbit of x₀, so σ fixes it too.
  let y := hp.isCoveringMap.monodromy γ.toPath e
  have hy : p y.val = p x₀ := y.property
  have hfix : σ y.val = y.val := by
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp hy
    rw [← hg, hσG, hx₀]
  let Γ := hp.isCoveringMap.liftPathQuotient γ.toPath e
  have hproj : Γ.map p = γ.toPath.cast rfl hy :=
    hp.isCoveringMap.map_liftPathQuotient γ.toPath e
  have hloop : (Γ.map p).cast rfl hy.symm = γ.toPath := by
    simp [hproj]
  rw [← hloop]
  exact fixed_projected_path p σ τ hστ hx₀ hfix hy ht Γ
