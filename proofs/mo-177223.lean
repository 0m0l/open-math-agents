import OMAStatements.S_mo_177223

open OMA.S_mo_177223

theorem OMA.solution : type_of% @OMA.S_mo_177223.main := by
  intro K 𝕜 _ _ _ _ F hF ε hε
  letI : MeasurableSpace (Ball K 𝕜) := borel _
  letI : BorelSpace (Ball K 𝕜) := ⟨rfl⟩
  have h (U : Set K) : Measurable (fun L : Ball K 𝕜 => openVariation L U) := by
    apply LowerSemicontinuous.measurable
    unfold openVariation
    apply lowerSemicontinuous_ciSup
    · intro L
      use 1
      rintro _ ⟨g, rfl⟩
      exact (RCLike.re_le_norm _).trans ((L.property g.val).trans g.property.1)
    · intro g
      exact (RCLike.continuous_re.comp ((WeakDual.eval_continuous g.val).comp continuous_subtype_val)).lowerSemicontinuous
  exact measurableSet_lt ((h Set.univ).sub (h Fᶜ)) measurable_const
