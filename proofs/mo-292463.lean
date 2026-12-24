import OMAStatements.S_mo_292463

/-!
Source: https://mathoverflow.net/questions/292463
Credit: @Kay0k1

Rank-one period criterion in coordinates: for a character with a nonzero inverse eigenperiod in a field, all invariant periods form exactly one line over the fixed field, with unique fixed scalar. Does not construct the period from a shtuka.
-/

theorem OMA.solution : type_of% @OMA.S_mo_292463.main := by
  intro G K _ σ χ u hu he v
  constructor
  · intro hv
    refine ⟨v/u, ⟨?_, (div_mul_cancel₀ v hu).symm⟩, ?_⟩
    · intro g
      apply mul_right_cancel₀ hu
      calc
        σ g (v/u) * u = σ g (v/u) * (σ g u * χ g) := by rw [he]
        _ = σ g (v/u*u) * χ g := by rw [map_mul, mul_assoc]
        _ = v/u*u := by rw [div_mul_cancel₀ v hu, hv]
    · intro c hc
      exact (eq_div_iff hu).mpr hc.2.symm
  · rintro ⟨c,⟨hc,rfl⟩,_⟩ g
    rw [map_mul, hc, mul_assoc, he]
