import OMAStatements.S_mo_36108

namespace OMA.P_mo_36108
open OMA.S_mo_36108

noncomputable def circ (a : ℝ) : Euc 1 := !₂[Real.cos a, Real.sin a]

lemma norm_circ (a : ℝ) : ‖circ a‖ = 1 := by
  simp [circ, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

lemma contDiff_circ : ContDiff ℝ 1 circ := by
  apply contDiff_piLp'
  intro i
  fin_cases i
  · simpa [circ] using Real.contDiff_cos
  · simpa [circ] using Real.contDiff_sin

noncomputable def P (a : ℝ) : Sphere 1 := ⟨circ a, by simp [norm_circ]⟩

lemma continuous_P : Continuous P :=
  contDiff_circ.continuous.subtype_mk _

noncomputable def F (x : Euc 2) : Euc 1 := circ (x 0)

lemma contDiff_F : ContDiff ℝ 1 F :=
  contDiff_circ.comp (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := 0))

lemma continuous_coord : Continuous (fun x : Euc 2 => x 0) :=
  (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (n := 1) (i := 0)).continuous

noncomputable def f : SphereMap 2 1 :=
  ⟨fun x => P ((x : Euc 2) 0), continuous_P.comp (continuous_coord.comp continuous_subtype_val)⟩

noncomputable def hom : ContinuousMap.Homotopy (ContinuousMap.const (Sphere 2) (P 0)) f where
  toFun q := P ((q.1 : ℝ) * ((q.2 : Euc 2) 0))
  continuous_toFun := continuous_P.comp
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_coord.comp (continuous_subtype_val.comp continuous_snd)))
  map_zero_left x := by simp
  map_one_left x := by simp [f]

lemma bound_const : SphereBound (ContinuousMap.const (Sphere 2) (P 0)) 0 :=
  ⟨le_rfl, fun _ => (P 0 : Euc 1), fun _ => rfl, contDiffOn_const,
    fun _ => ⟨0, hasFDerivWithinAt_const _ _ _, fun v _ => by simp⟩⟩

lemma bound_f : ∃ L, SphereBound f L := by
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : Euc 2) 1).exists_bound_of_continuousOn
    (contDiff_F.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max C 0, le_max_right _ _, F, fun _ => rfl, contDiff_F.contDiffOn, fun x => ?_⟩
  refine ⟨fderiv ℝ F x,
    (contDiff_F.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt, fun v _ => ?_⟩
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right ((hC x x.2).trans (le_max_left _ _)) (norm_nonneg _))

lemma classStretch_f : classStretch f = 0 := by
  apply IsLeast.csInf_eq
  refine ⟨⟨ContinuousMap.const _ (P 0), ⟨hom.symm⟩, bound_const⟩, ?_⟩
  rintro L ⟨g, _, hL, _⟩
  exact hL

noncomputable def p0 : Sphere 2 := ⟨EuclideanSpace.single 0 1, by simp⟩
noncomputable def p1 : Sphere 2 := ⟨EuclideanSpace.single 1 1, by simp⟩

end OMA.P_mo_36108

open OMA.P_mo_36108 in
/-- Take k = 1 and f = g = the null-homotopic map x ↦ (cos x₀, sin x₀) from S² to S¹: its class stretch is 0, but a disk extension with zero derivative is constant, while g is not. -/
theorem OMA.solution : type_of% @OMA.S_mo_36108.main := by
  refine ⟨2, 1, 1, by norm_num, by norm_num, ?_⟩
  refine ⟨f, f, bound_f, ⟨p0, rfl, fun q _ _ hq => (pow_one (M := HomotopyGroup.Pi 2 (OMA.S_mo_36108.Sphere 1) (f p0)) _).symm⟩,
    ⟨F, contDiff_F.contDiffOn, fun x _ => by simp [F, norm_circ], fun x => rfl⟩, ?_⟩
  rintro H ⟨hH1, -, hH3⟩ hB
  rw [classStretch_f, mul_zero] at hB
  have hz : ∀ x ∈ OMA.S_mo_36108.disk 2,
      fderivWithin ℝ H (OMA.S_mo_36108.disk 2) x = 0 :=
    fun x hx => norm_le_zero_iff.mp (hB x hx)
  have hmem : ∀ p : OMA.S_mo_36108.Sphere 2, (p : OMA.S_mo_36108.Euc 2) ∈ OMA.S_mo_36108.disk 2 :=
    fun p => Metric.sphere_subset_closedBall p.2
  have heq := Convex.is_const_of_fderivWithin_eq_zero (convex_closedBall 0 1)
    (hH1.differentiableOn one_ne_zero) hz (hmem p0) (hmem p1)
  rw [hH3, hH3] at heq
  have h1 := congrArg (fun v : OMA.S_mo_36108.Euc 1 => v 1) heq
  simp [f, P, circ, p0, p1] at h1
  have := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  linarith
