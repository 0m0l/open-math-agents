import OMAStatements.S_mo_288092

open OMA.S_mo_288092 Module

theorem OMA.solution : type_of% @OMA.S_mo_288092.main := by
  intro X _ hx
  constructor
  · intro p q r s t
    unfold number
    constructor
    · intro eq
      refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
      simp only [finrank_prod]
      omega
    · rintro ⟨e⟩
      have eq := e.finrank_eq
      simp only [finrank_prod] at eq
      omega
  · intro z
    obtain ⟨x⟩ := hx
    have realize : ∀ n : ℕ, ∃ p : Proj X, finrank ℂ p.space = n := by
      intro n
      let f : (Fin n → ℂ) →ₗ[ℂ] (Fin n × X → ℂ) :=
        { toFun := fun v i => v i.1
          map_add' := by intros; rfl
          map_smul' := by intros; rfl }
      have inj : Function.Injective f := by
        intro a b h
        funext i
        exact congrFun h (i, x)
      refine ⟨⟨n, LinearMap.range f⟩, ?_⟩
      change finrank ℂ (LinearMap.range f) = n
      rw [LinearMap.finrank_range_of_inj inj, finrank_pi, Fintype.card_fin]
    obtain ⟨p, hp⟩ := realize z.toNat
    obtain ⟨q, hq⟩ := realize (-z).toNat
    refine ⟨p, q, ?_⟩
    unfold number
    rw [hp, hq]
    omega
