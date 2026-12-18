import OMAStatements.S_mo_235835

open OMA.S_mo_235835

theorem OMA.solution : type_of% @OMA.S_mo_235835.main := by
  intro G _ n f x
  by_cases hn : n = 0
  · subst hn
    have htop : augIdeal G ^ 0 = ⊤ := by simp
    have hsub : Subsingleton (MonoidAlgebra ℚ G ⧸ augIdeal G ^ 0) := by
      rw [htop]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    have hfx : f x = 0 := Subsingleton.elim _ _
    have hx : x = 0 := Subsingleton.elim _ _
    rw [hfx, hx]
  · have hchar : ∀ y : MonoidAlgebra ℚ G ⧸ augIdeal G ^ n,
        y ∈ (augIdeal G).map (Ideal.Quotient.mk (augIdeal G ^ n)) ↔ y ^ n = 0 := by
      intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      constructor
      · intro hy
        rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at hy
        obtain ⟨b, hb, hba⟩ := hy
        rw [← hba, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.pow_mem_pow hb n
      · intro hpow
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hpow
        have hle : augIdeal G ^ n ≤ augIdeal G :=
          Ideal.pow_le_self hn
        have ha_pow : a ^ n ∈ augIdeal G := hle hpow
        have haug : MonoidAlgebra.lift ℚ ℚ G (1 : G →* ℚ) a ^ n = 0 := by
          rw [← map_pow]
          exact ha_pow
        have ha : a ∈ augIdeal G := eq_zero_of_pow_eq_zero haug
        exact Ideal.mem_map_of_mem _ ha
    rw [hchar (f x), hchar x, ← map_pow]
    exact map_eq_zero_iff f f.injective
