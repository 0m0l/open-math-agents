import OMAStatements.S_mo_315185

open OMA.S_mo_315185

theorem OMA.solution : type_of% @OMA.S_mo_315185.main := by
  letI : Fact (0 < Real.sqrt 2) := ⟨by positivity⟩
  refine ⟨Multiplicative ℚ, inferInstance, ?_, ?_, Multiplicative (AddCircle (Real.sqrt 2)),
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  · exact inferInstanceAs (Countable ℚ)
  · intro h
    have he := (Group.residuallyFinite_iff_forall_finiteIndex.mp h)
      (Multiplicative.ofAdd (1 : ℚ))
    have hz := he (by
      intro H hH
      have hn : (H.index : ℚ) ≠ 0 := by
        exact_mod_cast hH.index_ne_zero
      have hp := H.pow_index_mem (Multiplicative.ofAdd ((1 : ℚ) / H.index))
      have eq : (Multiplicative.ofAdd ((1 : ℚ) / H.index)) ^ H.index =
          Multiplicative.ofAdd (1 : ℚ) := by
        change H.index • ((1 : ℚ) / H.index) = 1
        rw [nsmul_eq_mul, mul_div_cancel₀ _ hn]
      rwa [eq] at hp)
    change (1 : ℚ) = 0 at hz
    norm_num at hz
  · let f : ℚ →+ AddCircle (Real.sqrt 2) :=
      { toFun := fun q => ((q : ℝ) : AddCircle (Real.sqrt 2))
        map_zero' := by simp
        map_add' := by intro a b; push_cast; exact AddCircle.coe_add _ _ _ }
    refine ⟨f.toMultiplicative, ?_, ?_⟩
    · apply (injective_iff_map_eq_one f.toMultiplicative).mpr
      intro q hq
      change ((q.toAdd : ℝ) : AddCircle (Real.sqrt 2)) = 0 at hq
      obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff _).mp hq
      by_cases h : n = 0
      · subst n
        change q.toAdd = 0
        exact_mod_cast (by simpa using hn.symm : (q.toAdd : ℝ) = 0)
      · exfalso
        have hi := irrational_sqrt_two.intCast_mul h
        rw [zsmul_eq_mul] at hn
        exact hi.ne_rat q.toAdd hn
    · change DenseRange (fun q : ℚ => ((q : ℝ) : AddCircle (Real.sqrt 2)))
      have hd : DenseRange (fun x : ℝ => (x : AddCircle (Real.sqrt 2))) :=
        QuotientAddGroup.mk_surjective.denseRange
      exact hd.comp Rat.denseRange_cast (AddCircle.continuous_mk' _)
