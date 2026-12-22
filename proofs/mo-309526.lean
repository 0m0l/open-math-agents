import OMAStatements.S_mo_309526

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_309526.main) := by
  intro h
  let : TopologicalSpace ℤˣ := ⊥
  have : DiscreteTopology ℤˣ := ⟨rfl⟩
  have h1 := h ℤˣ ℂ (Representation.trivial ℂ ℤˣ ℂ)
    (fun v => isOpen_discrete _)
    inferInstance
    (fun W _ => by
      by_cases hW : W = ⊥
      · left; exact hW
      · right
        rw [Submodule.eq_top_iff']
        obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
        intro y
        have : y = (y * x⁻¹) • x := by
          simp [smul_eq_mul, mul_assoc, inv_mul_cancel₀ hx0]
        rw [this]
        exact W.smul_mem (y * x⁻¹) hxW)
    ⊤
    ((Units.map (Int.castRingHom ℂ).toMonoidHom).comp (Subgroup.subtype ⊤))
    continuous_of_discreteTopology
  rcases h1 with ⟨hNontriv, _⟩
  obtain ⟨q, hq⟩ := exists_ne (0 : ℂ ⧸ Submodule.span ℂ
    {w : ℂ | ∃ (v : ℂ) (n : (⊤ : Subgroup ℤˣ)),
      w = (Representation.trivial ℂ ℤˣ ℂ) n.1 v -
        (((Units.map (Int.castRingHom ℂ).toMonoidHom).comp (Subgroup.subtype ⊤)) n : ℂ) • v})
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  apply hq
  rw [Submodule.Quotient.mk_eq_zero]
  have hmem : (2 : ℂ) • v ∈ Submodule.span ℂ
      {w : ℂ | ∃ (v : ℂ) (n : (⊤ : Subgroup ℤˣ)),
        w = (Representation.trivial ℂ ℤˣ ℂ) n.1 v -
          (((Units.map (Int.castRingHom ℂ).toMonoidHom).comp (Subgroup.subtype ⊤)) n : ℂ) • v} := by
    apply Submodule.subset_span
    refine ⟨v, ⟨-1, trivial⟩, ?_⟩
    simp [Representation.trivial]
    ring
  have hv : v = (2⁻¹ : ℂ) • ((2 : ℂ) • v) := by
    simp
  rw [hv]
  exact Submodule.smul_mem _ _ hmem
