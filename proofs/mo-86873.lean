import OMAStatements.S_mo_86873

open OMA.S_mo_86873
open Filter Set
open scoped NNReal Topology ZeroAtInfty ContDiff

namespace OMA.P_mo_86873

noncomputable def orb (f : C₀(ℝ, ℝ)) (t : ℝ≥0) : C₀(ℝ, ℝ) :=
  f.comp (Homeomorph.addRight (t : ℝ)).toCocompactMap

lemma orb_apply (f : C₀(ℝ, ℝ)) (t : ℝ≥0) (x : ℝ) : orb f t x = f (x + t) := rfl

lemma orb_cont (f : C₀(ℝ, ℝ)) : Continuous (orb f) := by
  have hu := ZeroAtInftyContinuousMap.uniformContinuous f
  rw [Metric.uniformContinuous_iff] at hu
  rw [Metric.continuous_iff]
  intro b ε hε
  obtain ⟨δ, hδ, hd⟩ := hu (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun a ha => ?_⟩
  rw [← ZeroAtInftyContinuousMap.dist_toBCF_eq_dist]
  have : dist (orb f a).toBCF (orb f b).toBCF ≤ ε / 2 := by
    rw [BoundedContinuousFunction.dist_le (by linarith)]
    intro x
    show dist (orb f a x) (orb f b x) ≤ ε / 2
    rw [orb_apply, orb_apply]
    refine le_of_lt (hd ?_)
    rw [Real.dist_eq]
    have h2 : dist a b = |(a : ℝ) - b| := rfl
    rw [h2] at ha
    calc |x + (a : ℝ) - (x + b)| = |(a : ℝ) - b| := by ring_nf
      _ < δ := ha
  linarith

noncomputable def bump : C₀(ℝ, ℝ) where
  toFun x := (1 + x ^ 2)⁻¹
  continuous_toFun := by
    have h : ∀ x : ℝ, 1 + x ^ 2 ≠ 0 := fun x => by positivity
    exact Continuous.inv₀ (by fun_prop) h
  zero_at_infty' := by
    rw [cocompact_eq_atBot_atTop]
    apply Tendsto.sup
    · apply tendsto_inv_atTop_zero.comp
      apply tendsto_atTop_add_const_left
      exact tendsto_pow_atTop (n := 2) (by norm_num) |>.comp tendsto_abs_atBot_atTop |>.congr
        (fun x => by simp [sq_abs])
    · apply tendsto_inv_atTop_zero.comp
      apply tendsto_atTop_add_const_left
      exact tendsto_pow_atTop (by norm_num)

end OMA.P_mo_86873

open OMA.P_mo_86873 in
theorem OMA.solution : type_of% @OMA.S_mo_86873.main := by
  refine ⟨fun t x => x + t, fun p => Real.log (Real.exp p.2 + p.1) - p.2, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨fun x => by simp, fun s t x => by push_cast; ring⟩, fun f => ⟨orb f, orb_cont f, ?_⟩⟩
    intro t x
    rfl
  · apply ContDiffOn.sub _ contDiffOn_snd
    apply ContDiffOn.log
    · exact (Real.contDiff_exp.comp_contDiffOn contDiffOn_snd).add contDiffOn_fst
    · rintro ⟨t, x⟩ ⟨ht, -⟩
      simp only [mem_Ici] at ht
      have := Real.exp_pos x
      simp only
      linarith
  · intro x
    refine ⟨by simp, ?_, ?_⟩
    · intro a b hab
      simp only
      have hab' : (a : ℝ) < b := hab
      have := Real.exp_pos x
      have ha : (0 : ℝ) ≤ a := a.2
      have := Real.log_lt_log (by linarith) (show Real.exp x + a < Real.exp x + b by linarith)
      linarith
    · have h : Tendsto (fun t : ℝ≥0 => Real.log (Real.exp x + t)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _
          (NNReal.tendsto_coe_atTop.mpr tendsto_id))
      exact (tendsto_atTop_add_const_right _ (-x) h).congr (fun t => by simp only; ring)
  · refine ⟨fun t x => Real.log (Real.exp x + t), ?_, ?_, ?_, ?_⟩
    · intro t x
      have hpos : 0 < Real.exp x + t := by have := Real.exp_pos x; have := t.2; linarith
      have hnn : 0 ≤ Real.log (Real.exp x + t) - x := by
        have := Real.log_le_log (Real.exp_pos x) (show Real.exp x ≤ Real.exp x + t by
          have := t.2; linarith)
        rw [Real.log_exp] at this
        linarith
      exact ⟨⟨_, hnn⟩, rfl, by show _ = x + (Real.log (Real.exp x + t) - x); ring⟩
    · refine ⟨fun x => by simp, fun s t x => ?_⟩
      have hpos : 0 < Real.exp x + s := by have := Real.exp_pos x; have := s.2; linarith
      simp only
      rw [Real.exp_log hpos]
      push_cast
      ring_nf
    · intro t
      apply Continuous.log (Real.continuous_exp.add continuous_const)
      intro x
      show Real.exp x + (t : ℝ) ≠ 0
      positivity
    · rintro ⟨-, hF⟩
      obtain ⟨orbit, -, horb⟩ := hF bump
      have h0 := (orbit 1).zero_at_infty'
      rw [cocompact_eq_atBot_atTop] at h0
      have h1 : Tendsto (fun x : ℝ => (orbit 1) x) atBot (𝓝 0) :=
        h0.mono_left le_sup_left
      have hL : Tendsto (fun x : ℝ => Real.log (Real.exp x + ((1 : ℝ≥0) : ℝ))) atBot (𝓝 0) := by
        have : Tendsto (fun x : ℝ => Real.exp x + ((1 : ℝ≥0) : ℝ)) atBot (𝓝 1) := by
          simpa using Real.tendsto_exp_atBot.add_const ((1 : ℝ≥0) : ℝ)
        have h := (Real.continuousAt_log one_ne_zero).tendsto.comp this
        rw [Real.log_one] at h
        exact h
      have h2 : Tendsto (fun x : ℝ => (orbit 1) x) atBot (𝓝 (bump 0)) := by
        have := (bump.continuous.tendsto 0).comp hL
        refine this.congr (fun x => ?_)
        rw [horb]
        rfl
      have h3 := tendsto_nhds_unique h2 h1
      have h4 : bump 0 = 1 := by
        show (1 + (0 : ℝ) ^ 2)⁻¹ = 1
        norm_num
      rw [h4] at h3
      norm_num at h3
