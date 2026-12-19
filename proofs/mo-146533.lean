import OMAStatements.S_mo_146533

open Set OMA.S_mo_146533

/-- The quadratic shear has trivial linear stabilizer action, although its
common fixed set has a missing transverse coordinate. -/
theorem OMA.solution : type_of% @OMA.S_mo_146533.main := by
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · unfold act shear
    fun_prop
  · intro p
    apply Prod.ext
    · simp [act]
    · apply Prod.ext <;> simp [act, shear]
  · intro g h p
    apply Prod.ext
    · simp [act, add_assoc]
    · apply Prod.ext
      · rfl
      · simp [act, shear, add_mul]
        ring
  · intro g
    constructor
    · intro h
      simpa [act] using congrArg Prod.fst h
    · intro h
      apply Prod.ext
      · simp [act, h]
      · apply Prod.ext <;> simp [act, shear]
  · intro g hg p hp
    change p.1 = 0 at hp
    change g.1 + p.1 = 0
    simp [hg, hp]
  · rintro g ⟨_, ⟨⟨x, hx, rfl⟩, hy⟩⟩
    change x.1 = 0 at hx
    change g.1 + x.1 = 0 at hy
    simpa [hx] using hy
  · refine ⟨Homeomorph.refl _, fun t p => ?_, contDiff_id, contDiff_id⟩
    simp [act, shear]
  · intro b
    let A := ContinuousLinearMap.fst ℝ ℝ ℝ
    let B := ContinuousLinearMap.snd ℝ ℝ ℝ
    have hA := A.hasFDerivAt (x := (0 : N))
    have hB := B.hasFDerivAt (x := (0 : N))
    have h := (hA.prodMk (hB.add ((hA.pow 2).const_mul b))).fderiv
    change fderiv ℝ (fun x : ℝ × ℝ => (x.1, x.2 + b * x.1 ^ 2)) 0 =
      ContinuousLinearMap.id ℝ (ℝ × ℝ)
    simpa [A, B, ContinuousLinearMap.fst_prod_snd] using h
  · rintro ⟨W, hW, h0, hcover⟩
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hW.mem_nhds h0)
    let p : M := (0,(ε / 2,0))
    have hp : p ∈ W := hball (by
      have hlt : ε / 2 < ε := by linarith
      simp [p, Metric.mem_ball, hε, abs_of_pos hε, hlt])
    obtain ⟨t, v, hv, heq⟩ := hcover p hp
    have hquad : v.2.1 ^ 2 = 0 := by
      have hpoint := congrArg (fun q : M => q.2.2) (hv 1)
      simpa [act, shear] using hpoint
    have hvzero : v.2.1 = 0 := by
      by_contra hn
      exact pow_ne_zero 2 hn hquad
    have hcoord := congrArg (fun q : M => q.2.1) heq
    simp [p, act, shear, hvzero] at hcoord
    linarith
