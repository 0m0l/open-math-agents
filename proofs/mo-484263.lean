import OMAStatements.S_mo_484263

-- Problem: Quotient of an abelian group by n-th powers (MathOverflow 484263)
-- Upstream: statements/mo-484263.lean (declaration OMA.S_mo_484263.main)
-- Credit: @yhay81

open OMA.S_mo_484263 in
theorem OMA.solution : type_of% @OMA.S_mo_484263.main := by
  intro G _ n
  let P : Subgroup G := (powMonoidHom n : G →* G).range
  refine ⟨?_, ?_, ?_⟩
  · intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    change ((g ^ n : G) : G ⧸ P) = 1
    rw [QuotientGroup.eq_one_iff]
    exact ⟨g, rfl⟩
  · intro H _ φ hH
    have hker : ∀ x ∈ P, φ x = 1 := by
      rintro _ ⟨g, rfl⟩
      change φ (g ^ n) = 1
      rw [map_pow]
      exact hH (φ g)
    refine ⟨QuotientGroup.lift P φ hker, fun g => rfl, fun ψ hψ => ?_⟩
    ext g
    exact hψ g
  · intro K _ N
    let Q : Subgroup K := (powMonoidHom n : K →* K).range
    let compHom : G →* K ⧸ Q := (QuotientGroup.mk' Q).comp N
    have hker : ∀ x ∈ P, compHom x = 1 := by
      rintro _ ⟨g, rfl⟩
      change ((N (g ^ n) : K) : K ⧸ Q) = 1
      rw [map_pow, QuotientGroup.eq_one_iff]
      exact ⟨N g, rfl⟩
    exact ⟨QuotientGroup.lift P compHom hker, fun g => rfl⟩
