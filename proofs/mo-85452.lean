import OMAStatements.S_mo_85452

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_85452

private theorem compactRhs_dense (d : ℕ) : Dense (RightHandSides d) := by
  intro g
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hr : ENNReal.ofReal (ε / 2) ≠ 0 := by positivity
  obtain ⟨f, hfSupport, hfClose, hfContinuous, hfLp⟩ :=
    (Lp.memLp g).exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) hr
  refine ⟨hfLp.toLp f, ⟨f, hfSupport, hfContinuous, hfLp.coeFn_toLp⟩, ?_⟩
  have hdist : edist g (hfLp.toLp f) = eLpNorm (⇑g - f) 2 volume := by
    rw [Lp.edist_def]
    exact eLpNorm_congr_ae (Filter.EventuallyEq.rfl.sub hfLp.coeFn_toLp)
  have hlt : edist g (hfLp.toLp f) < ENNReal.ofReal ε := by
    rw [hdist]
    exact hfClose.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hε).2 (by linarith))
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hlt
  exact hlt

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def graphShift (A : H →ₗ.[ℂ] H) : A.graph →ₗ[ℂ] H :=
  (LinearMap.snd ℂ H H - Complex.I • LinearMap.fst ℂ H H).comp A.graph.subtype

private theorem graphShift_norm (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) (w : A.graph) :
    ‖w‖ ≤ ‖graphShift A w‖ := by
  obtain ⟨⟨u, v⟩, huv⟩ := w
  have hGraph : A.graph.adjoint = A.graph := by
    rw [← A.adjoint_graph_eq_graph_adjoint hA.dense_domain, LinearPMap.isSelfAdjoint_def.mp hA]
  have hsym : inner ℂ v u = inner ℂ u v := by
    have hw : (u, v) ∈ A.graph.adjoint := hGraph.symm ▸ huv
    exact sub_eq_zero.mp ((Submodule.mem_adjoint_iff _ _).mp hw u v huv)
  have hstar : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
  have hinner :
      inner ℂ (v - Complex.I • u) (v - Complex.I • u) = inner ℂ v v + inner ℂ u u := by
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hsym, hstar]
    linear_combination -inner ℂ u u * Complex.I_mul_I
  have hsquare : ‖v - Complex.I • u‖ ^ 2 = ‖v‖ ^ 2 + ‖u‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hinner]
    change (inner ℂ v v + inner ℂ u u).re = _
    rw [Complex.add_re]
    exact congrArg₂ (· + ·) (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
      (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  change max ‖u‖ ‖v‖ ≤ ‖v - Complex.I • u‖
  exact max_le
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖v‖]))
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ‖u‖]))

private theorem graphShift_antilipschitz (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    AntilipschitzWith 1 (graphShift A) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, map_sub] using graphShift_norm A hA (x - y)

private theorem graphShift_surjective (A : H →ₗ.[ℂ] H) (hA : IsSelfAdjoint A) :
    Function.Surjective (graphShift A) := by
  let : CompleteSpace A.graph := hA.isClosed.completeSpace_coe
  have huc : UniformContinuous (graphShift A) := by
    change UniformContinuous (fun w : A.graph => w.val.2 - Complex.I • w.val.1)
    exact (uniformContinuous_snd.comp uniformContinuous_subtype_val).sub
      ((uniformContinuous_const_smul Complex.I).comp
        (uniformContinuous_fst.comp uniformContinuous_subtype_val))
  have hclosed : IsClosed ((graphShift A).range : Set H) :=
    (graphShift_antilipschitz A hA).isClosed_range huc
  have horthogonal : (graphShift A).rangeᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro z hz
    have hGraph : A.graph.adjoint = A.graph := by
      rw [← A.adjoint_graph_eq_graph_adjoint hA.dense_domain, LinearPMap.isSelfAdjoint_def.mp hA]
    have hzGraph : (z, -Complex.I • z) ∈ A.graph := by
      rw [← hGraph, Submodule.mem_adjoint_iff]
      intro x y hxy
      have hzxy := (Submodule.mem_orthogonal _ _).mp hz
        (graphShift A ⟨(x, y), hxy⟩) ⟨⟨(x, y), hxy⟩, rfl⟩
      change inner ℂ (y - Complex.I • x) z = 0 at hzxy
      have hstar : starRingEnd ℂ Complex.I = -Complex.I := Complex.conj_I
      simpa only [inner_sub_left, inner_smul_left, inner_smul_right, hstar] using hzxy
    have hz0 := (Submodule.mem_orthogonal _ _).mp hz
      (graphShift A ⟨(z, -Complex.I • z), hzGraph⟩) ⟨⟨(z, -Complex.I • z), hzGraph⟩, rfl⟩
    change inner ℂ (-Complex.I • z - Complex.I • z) z = 0 at hz0
    have hcoef : star (-Complex.I - Complex.I) ≠ 0 := by simp
    rw [← sub_smul, inner_smul_left, starRingEnd_apply, mul_eq_zero, or_iff_not_imp_left] at hz0
    exact (inner_self_eq_zero.mp (hz0 hcoef))
  have htop : (graphShift A).range = ⊤ := by
    calc
      _ = (graphShift A).range.topologicalClosure :=
        hclosed.submodule_topologicalClosure_eq.symm
      _ = (graphShift A).rangeᗮᗮ := (Submodule.orthogonal_orthogonal_eq_closure _).symm
      _ = ⊤ := by rw [horthogonal, Submodule.bot_orthogonal_eq_top]
  exact LinearMap.range_eq_top.mp htop

end Hilbert

end OMA.S_mo_85452

open OMA.S_mo_85452

theorem OMA.solution : type_of% @OMA.S_mo_85452.main := by
  intro d a L _ _ _ hL
  have hsurj := graphShift_surjective L hL
  have hanti := graphShift_antilipschitz L hL
  constructor
  · intro x
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.mp (compactRhs_dense d (graphShift L x)) ε hε
    obtain ⟨y, hy⟩ := hsurj g
    have hyd : shiftedGraph L y = g := hy
    refine ⟨y, ?_, ?_⟩
    · change shiftedGraph L y ∈ RightHandSides d
      rwa [hyd]
    · apply lt_of_le_of_lt (b := dist (graphShift L x) (graphShift L y))
      · simpa only [NNReal.coe_one, one_mul] using hanti.le_mul_dist x y
      · rwa [hy]
  · intro g _
    obtain ⟨x, hx⟩ := hsurj g
    exact ⟨x, hx, fun y hy => hanti.injective (hy.trans hx.symm)⟩
