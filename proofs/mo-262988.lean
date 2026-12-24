import OMAStatements.S_mo_262988

open OMA.S_mo_262988 ProbabilityTheory
open scoped Matrix.Norms.Frobenius

private theorem recover {n : ℕ} (p : Params n) (hp : p.2.PosSemidef) :
    moments (law p) = p := by
  apply Prod.ext
  · exact integral_id_multivariateGaussian
  · apply Matrix.ext
    intro i j
    exact covariance_eval_multivariateGaussian (μ := p.1) hp i j

theorem OMA.solution : type_of% @OMA.S_mo_262988.main := by
  intro n p q hp hq
  have valid (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      (interpolate p q t).2.PosSemidef :=
    (hp.smul (sub_nonneg.mpr ht.2)).add (hq.smul ht.1)
  have start : interpolate p q 0 = p := by simp [interpolate]
  have finish : interpolate p q 1 = q := by simp [interpolate]
  have speed (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
      (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      d (law (interpolate p q s)) (law (interpolate p q t)) =
        |s - t| * d (law p) (law q) := by
    unfold d
    rw [recover _ (valid s hs), recover _ (valid t ht), recover p hp, recover q hq]
    simpa only [AffineMap.lineMap_apply_module, Real.dist_eq, interpolate,
      WithLp.toLp_add, WithLp.toLp_smul] using
      dist_lineMap_lineMap (WithLp.toLp 2 p) (WithLp.toLp 2 q) s t
  refine ⟨dist_nonneg, ?_, dist_comm _ _, fun _ _ => dist_triangle _ _ _, ?_,
    congrArg law start, congrArg law finish, speed, ?_, ?_⟩
  · constructor
    · intro h
      unfold d at h
      rw [recover p hp, recover q hq, dist_eq_zero] at h
      exact congrArg law (congrArg WithLp.ofLp h)
    · intro h
      rw [h]
      exact dist_self _
  · intro t ht
    refine ⟨valid t ht, ?_⟩
    intro hp' hq'
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, start]
      exact hp'
    · exact Matrix.PosDef.posSemidef_add (hp.smul (sub_nonneg.mpr ht.2)) (hq'.smul h)
  · have h := speed 0 (by norm_num) (1/2) (by norm_num)
    rw [start] at h
    norm_num at h
    linarith
  · have h := speed (1/2) (by norm_num) 1 (by norm_num)
    rw [finish] at h
    norm_num at h
    linarith
