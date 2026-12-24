import OMAStatements.S_mo_334079

-- Problem: Lefschetz theorem for the fundamental group of quasi-projective varieties over C
-- Upstream: statements/mo-334079.lean (declaration OMA.S_mo_334079.main)
-- Credit: @TeranUpchurch

open OMA.S_mo_334079

theorem OMA.solution : type_of% @OMA.S_mo_334079.main := by
  constructor
  · intro a ha0
    refine ⟨⟨(-(a 1 + a 2) / a 0, ⟨1, one_ne_zero⟩), ?_⟩, ?_⟩
    · simp only [hyperplaneSection, Set.mem_setOf_eq]
      field_simp [ha0]
      ring
    · intro x
      let r : C(XSpace, hyperplaneSection a) :=
        ⟨fun p => ⟨(-(a 1 * p.2.1 + a 2) / a 0, p.2), by
            simp only [hyperplaneSection, Set.mem_setOf_eq]
            field_simp [ha0]
            ring⟩,
          by
            refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_snd) _
            exact (((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).add
              continuous_const).neg).div_const (a 0)⟩
      have hretract : ∀ y : hyperplaneSection a, r (sectionIncl a y) = y := by
        intro y
        apply Subtype.ext
        apply Prod.ext
        · change -(a 1 * y.1.2.1 + a 2) / a 0 = y.1.1
          have hy : a 0 * y.1.1 + a 1 * y.1.2.1 + a 2 = 0 := y.2
          field_simp [ha0]
          linear_combination -hy
        · rfl
      have hsec_eq : ∀ y : hyperplaneSection a, -(a 1 * y.1.2.1 + a 2) / a 0 = y.1.1 := by
        intro y
        have hy : a 0 * y.1.1 + a 1 * y.1.2.1 + a 2 = 0 := y.2
        field_simp [ha0]
        linear_combination -hy
      constructor
      · intro p q hpq
        refine Quotient.inductionOn₂ p q (fun γ₁ γ₂ h => ?_) hpq
        have h' : Path.Homotopic (γ₁.map (sectionIncl a).continuous)
            (γ₂.map (sectionIncl a).continuous) := Quotient.exact h
        rcases h' with ⟨H⟩
        apply Quotient.sound
        refine ⟨{
          toFun := fun st => r (H st)
          continuous_toFun := r.continuous.comp H.continuous
          map_zero_left := fun t => by
            have h0 := H.apply_zero t
            change r (H (0, t)) = γ₁ t
            rw [h0]
            exact hretract (γ₁ t)
          map_one_left := fun t => by
            have h1 := H.apply_one t
            change r (H (1, t)) = γ₂ t
            rw [h1]
            exact hretract (γ₂ t)
          prop' := fun s t ht => by
            rcases ht with rfl | rfl
            · simpa using hretract x
            · simpa using hretract x }⟩
      · intro q
        refine Quotient.inductionOn q fun γ => ?_
        let γ' : Path x x :=
          { toFun := fun t => r (γ t)
            continuous_toFun := r.continuous.comp γ.continuous
            source' := by simpa using hretract x
            target' := by simpa using hretract x }
        refine ⟨Quotient.mk _ γ', ?_⟩
        apply Quotient.sound
        refine ⟨{
          toFun := fun st =>
            (((1 - (st.1 : ℝ) : ℝ) : ℂ) * (-(a 1 * (γ st.2).2.1 + a 2) / a 0) +
              ((st.1 : ℝ) : ℂ) * (γ st.2).1, (γ st.2).2)
          continuous_toFun := by
            have h1 : Continuous fun st : unitInterval × unitInterval =>
                (((1 - (st.1 : ℝ) : ℝ) : ℂ) * (-(a 1 * (γ st.2).2.1 + a 2) / a 0) +
                  ((st.1 : ℝ) : ℂ) * (γ st.2).1) := by
              have hc1 : Continuous fun st : unitInterval × unitInterval =>
                  ((1 - (st.1 : ℝ) : ℝ) : ℂ) :=
                Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
              have hc2 : Continuous fun st : unitInterval × unitInterval =>
                  -(a 1 * (γ st.2).2.1 + a 2) / a 0 :=
                (((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_snd)))).add
                  continuous_const).neg).div_const (a 0)
              have hc3 : Continuous fun st : unitInterval × unitInterval =>
                  ((st.1 : ℝ) : ℂ) :=
                Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
              have hc4 : Continuous fun st : unitInterval × unitInterval => (γ st.2).1 :=
                continuous_fst.comp (γ.continuous.comp continuous_snd)
              exact (hc1.mul hc2).add (hc3.mul hc4)
            exact h1.prodMk (continuous_snd.comp (γ.continuous.comp continuous_snd))
          map_zero_left := fun t => by
            apply Prod.ext
            · change ((1 - (0 : ℝ) : ℝ) : ℂ) * (-(a 1 * (γ t).2.1 + a 2) / a 0) +
                  ((0 : ℝ) : ℂ) * (γ t).1 = -(a 1 * (γ t).2.1 + a 2) / a 0
              simp
            · rfl
          map_one_left := fun t => by
            apply Prod.ext
            · simp
            · rfl
          prop' := fun s t ht => by
            rcases ht with rfl | rfl
            · apply Prod.ext
              · change ((1 - (s : ℝ) : ℝ) : ℂ) * (-(a 1 * (γ 0).2.1 + a 2) / a 0) +
                    ((s : ℝ) : ℂ) * (γ 0).1 = -(a 1 * (γ 0).2.1 + a 2) / a 0
                rw [γ.source]
                change ((1 - (s : ℝ) : ℝ) : ℂ) * (-(a 1 * x.1.2.1 + a 2) / a 0) +
                    ((s : ℝ) : ℂ) * x.1.1 = -(a 1 * x.1.2.1 + a 2) / a 0
                rw [hsec_eq x]
                push_cast
                ring
              · rfl
            · apply Prod.ext
              · change ((1 - (s : ℝ) : ℝ) : ℂ) * (-(a 1 * (γ 1).2.1 + a 2) / a 0) +
                    ((s : ℝ) : ℂ) * (γ 1).1 = -(a 1 * (γ 1).2.1 + a 2) / a 0
                rw [γ.target]
                change ((1 - (s : ℝ) : ℝ) : ℂ) * (-(a 1 * x.1.2.1 + a 2) / a 0) +
                    ((s : ℝ) : ℂ) * x.1.1 = -(a 1 * x.1.2.1 + a 2) / a 0
                rw [hsec_eq x]
                push_cast
                ring
              · rfl }⟩
  · intro a ha0 ha1 ha2
    have hval : -a 2 / a 1 ≠ 0 := div_ne_zero (neg_ne_zero.mpr ha2) ha1
    refine ⟨⟨(0, ⟨-a 2 / a 1, hval⟩), ?_⟩, ?_⟩
    · simp only [hyperplaneSection, Set.mem_setOf_eq, ha0, zero_mul, zero_add]
      field_simp [ha1]
      ring
    · intro x hsurj
      have hsnd_eq : ∀ y : hyperplaneSection a, y.1.2 = x.1.2 := by
        intro y
        apply Subtype.ext
        have hy : a 1 * y.1.2.1 + a 2 = 0 := by simpa [hyperplaneSection, ha0] using y.2
        have hx : a 1 * x.1.2.1 + a 2 = 0 := by simpa [hyperplaneSection, ha0] using x.2
        have hmul : a 1 * (y.1.2.1 - x.1.2.1) = 0 := by linear_combination hy - hx
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha1)
      have htriv : ∀ p : FundamentalGroup (hyperplaneSection a) x, p = 1 := by
        intro p
        refine Quotient.inductionOn p fun γ => ?_
        apply Quotient.sound
        refine ⟨{
          toFun := fun st =>
            ⟨(((1 - (st.1 : ℝ) : ℝ) : ℂ) * (γ st.2).1.1 +
                ((st.1 : ℝ) : ℂ) * x.1.1, x.1.2), by
              simpa [hyperplaneSection, ha0] using x.2⟩
          continuous_toFun := by
            refine Continuous.subtype_mk (Continuous.prodMk ?_ continuous_const) _
            have hc1 : Continuous fun st : unitInterval × unitInterval =>
                ((1 - (st.1 : ℝ) : ℝ) : ℂ) :=
              Complex.continuous_ofReal.comp (continuous_const.sub (continuous_subtype_val.comp continuous_fst))
            have hc2 : Continuous fun st : unitInterval × unitInterval => (γ st.2).1.1 :=
              continuous_fst.comp (continuous_subtype_val.comp (γ.continuous.comp continuous_snd))
            have hc3 : Continuous fun st : unitInterval × unitInterval =>
                ((st.1 : ℝ) : ℂ) :=
              Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
            exact (hc1.mul hc2).add (hc3.mul continuous_const)
          map_zero_left := fun t => by
            apply Subtype.ext
            apply Prod.ext
            · simp
            · exact (hsnd_eq (γ t)).symm
          map_one_left := fun t => by
            apply Subtype.ext
            apply Prod.ext
            · simp
            · rfl
          prop' := fun s t ht => by
            rcases ht with rfl | rfl
            · apply Subtype.ext
              apply Prod.ext
              · change ((1 - (s : ℝ) : ℝ) : ℂ) * (γ 0).1.1 + ((s : ℝ) : ℂ) * x.1.1 = (γ 0).1.1
                rw [γ.source]
                push_cast
                ring
              · change x.1.2 = (γ 0).1.2
                rw [γ.source]
            · apply Subtype.ext
              apply Prod.ext
              · change ((1 - (s : ℝ) : ℝ) : ℂ) * (γ 1).1.1 + ((s : ℝ) : ℂ) * x.1.1 = (γ 1).1.1
                rw [γ.target]
                push_cast
                ring
              · change x.1.2 = (γ 1).1.2
                rw [γ.target] }⟩
      let f₀ : C(unitInterval, ℂ) :=
        ⟨fun t => Complex.log x.1.2.1 + 2 * Real.pi * Complex.I * ((t : ℝ) : ℂ),
          continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp continuous_subtype_val))⟩
      let f₁ : C(unitInterval, ℂ) := ContinuousMap.const unitInterval (Complex.log x.1.2.1)
      let expMap : C(ℂ, {v : ℂ // v ≠ 0}) :=
        ⟨fun z => ⟨Complex.exp z, Complex.exp_ne_zero z⟩, Complex.isCoveringMap_exp.continuous⟩
      let ω : Path x.1 x.1 :=
        { toFun := fun t => (x.1.1, expMap (f₀ t))
          continuous_toFun := continuous_const.prodMk (expMap.continuous.comp f₀.continuous)
          source' := by
            apply Prod.ext
            · rfl
            · apply Subtype.ext
              simp [expMap, f₀, Complex.exp_log x.1.2.2]
          target' := by
            apply Prod.ext
            · rfl
            · apply Subtype.ext
              simp [expMap, f₀, Complex.exp_add, Complex.exp_two_pi_mul_I, Complex.exp_log x.1.2.2] }
      obtain ⟨p, hp⟩ := hsurj (Quotient.mk _ ω)
      rw [htriv p, map_one] at hp
      have hhom : Path.Homotopic (Path.refl x.1) ω := Quotient.exact hp
      rcases hhom with ⟨H⟩
      have hcomp : (expMap.comp f₁).HomotopicRel (expMap.comp f₀) {0, 1} := by
        refine ⟨{
          toFun := fun st => (H st).2
          continuous_toFun := continuous_snd.comp H.continuous
          map_zero_left := fun t => by
            apply Subtype.ext
            have h0 := congrArg Prod.snd (H.map_zero_left t)
            simpa [expMap, f₁, Complex.exp_log x.1.2.2] using congrArg Subtype.val h0
          map_one_left := fun t => by
            have h1 := congrArg Prod.snd (H.map_one_left t)
            simpa [ω] using h1
          prop' := fun s t ht => by
            have hp' := congrArg Prod.snd (H.prop' s t ht)
            rcases ht with rfl | rfl
            · apply Subtype.ext
              simpa [expMap, f₁, Complex.exp_log x.1.2.2] using congrArg Subtype.val hp'
            · apply Subtype.ext
              simpa [expMap, f₁, Complex.exp_log x.1.2.2] using congrArg Subtype.val hp' }⟩
      have he : ∃ t ∈ ({0, 1} : Set unitInterval), f₁ t = f₀ t := ⟨0, by simp, by simp [f₀, f₁]⟩
      have hlift : f₁.HomotopicRel f₀ {0, 1} :=
        (Complex.isCoveringMap_exp.homotopicRel_iff_comp he).mpr hcomp
      rcases hlift with ⟨H'⟩
      have heq1 : f₁ 1 = f₀ 1 := by
        have h1 := H'.apply_one 1
        have hrel := H'.prop' 1 1 (by simp)
        exact hrel.symm.trans h1
      simp only [f₀, f₁, ContinuousMap.const_apply, ContinuousMap.coe_mk, Set.Icc.coe_one,
        Complex.ofReal_one, mul_one] at heq1
      have hzero : (2 * Real.pi * Complex.I : ℂ) = 0 := by
        linear_combination -heq1
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero hzero
