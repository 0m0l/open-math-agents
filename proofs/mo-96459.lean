import OMAStatements.S_mo_96459

open OMA.S_mo_96459

open LinearMap.FiniteRangeSetoid

private theorem small {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ E]
    (u : E × Z →ₗ[ℝ] E × Z) (h : ∀ p, (u p).2 = p.2) :
    u ≈ LinearMap.id := by
  apply equiv_iff_hasFiniteRange.mpr
  have eq : u - LinearMap.id = (LinearMap.inl ℝ E Z).comp
      ((LinearMap.fst ℝ E Z).comp (u - LinearMap.id)) := by
    apply LinearMap.ext
    intro x
    apply Prod.ext
    · rfl
    · change (u x).2 - x.2 = 0
      rw [h,sub_self]
  rw [eq]
  exact LinearMap.HasFiniteRange.of_finite_dom.comp_right _

theorem OMA.solution : type_of% @OMA.S_mo_96459.main := by
  intro E F Z _ _ _ _ _ _ _ _ _ A f hf
  constructor
  · rintro ⟨H,_,_,d,_,fix,avoid⟩
    refine ⟨fun x => H 1 (x,0),(d 1).comp (differentiable_id.prodMk
      (differentiable_const _)),fix 1,?_⟩
    intro x hx
    exact avoid (x,0) (Prod.ext hx rfl)
  · rintro ⟨g,dg,fix,avoid⟩
    let H (t : ℝ) (p : E × Z) := f p + t • (g p.1 - f p)
    have dh (t : ℝ) : Differentiable ℝ (H t) :=
      hf.add (((dg.comp differentiable_fst).sub hf).const_smul t)
    refine ⟨H,?_,?_,dh,?_,?_,?_⟩
    · exact (hf.continuous.comp continuous_snd).add (continuous_fst.smul
        ((dg.continuous.comp (continuous_fst.comp continuous_snd)).sub
          (hf.continuous.comp continuous_snd)))
    · funext p
      simp [H]
    · intro t p
      unfold sectionMap
      rw [(dh t p).fderiv_prodMk differentiableAt_snd, fderiv_snd]
      apply ContinuousLinearMap.IsFredholm.of_isQuasiInverse
        (v := (0 : F × Z →L[ℝ] E).prod (ContinuousLinearMap.snd ℝ F Z))
      exact ⟨small _ (fun _ => rfl),small _ (fun _ => rfl)⟩
    · intro t x hx
      simp [H,fix x hx]
    · intro p hp
      apply avoid p.1
      have eq := congrArg Prod.fst hp
      simpa [sectionMap,H] using eq
