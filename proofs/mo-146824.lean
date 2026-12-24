import OMAStatements.S_mo_146824

/-- Nonnegativity makes the projection to the positive summand injective.
The rank condition makes it an equivalence, and the negative projection of
its inverse is the required contraction. -/
theorem OMA.solution : type_of% @OMA.S_mo_146824.main := by
  intro E F _ _ _ _ _ _ P hdim N hbar hdesc
  constructor
  · intro hpos
    have hnorm (p : P) : ‖(p : E × F).2‖ ≤ ‖(p : E × F).1‖ := by
      have hp := hpos (N.mkQ p)
      rw [hdesc] at hp
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_nonneg.mp hp)
    let pr := (LinearMap.fst ℂ E F).comp P.subtype
    have hinj : Function.Injective pr := by
      rw [← LinearMap.ker_eq_bot]
      apply le_antisymm _ bot_le
      intro p hp
      have hx : (p : E × F).1 = 0 := LinearMap.mem_ker.mp hp
      have hy := hnorm p
      rw [hx, norm_zero] at hy
      rw [Submodule.mem_bot]
      exact Subtype.ext (Prod.ext hx (norm_le_zero_iff.mp hy))
    let e := pr.linearEquivOfInjective hinj hdim
    let A := (LinearMap.snd ℂ E F).comp (P.subtype.comp e.symm.toLinearMap)
    have hfst (x : E) : (e.symm x : E × F).1 = x := e.apply_symm_apply x
    refine ⟨A, fun x => ?_, fun x y => ?_⟩
    · change ‖(e.symm x : E × F).2‖ ≤ ‖x‖
      simpa only [hfst] using hnorm (e.symm x)
    · constructor
      · intro hp
        let p : P := ⟨(x,y), hp⟩
        have he : e p = x := rfl
        change y = (e.symm x : E × F).2
        rw [← he, e.symm_apply_apply]
      · rintro rfl
        have hpair : (x, A x) = (e.symm x : E × F) := Prod.ext (hfst x).symm rfl
        rw [hpair]
        exact (e.symm x).property
  · rintro ⟨A, hA, hgraph⟩ z
    obtain ⟨p, rfl⟩ := N.mkQ_surjective z
    rw [hdesc]
    have hp := (hgraph (p : E × F).1 (p : E × F).2).mp p.property
    rw [hp]
    exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hA _))
