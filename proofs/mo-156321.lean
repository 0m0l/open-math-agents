import OMAStatements.S_mo_156321

-- Credit: @GooDgRaF
-- Adapted from @ivillar's example and separability argument:
-- https://github.com/lefttosolve2/open-math-agents/pull/33521
-- Baire category replaces the partial sums and subsequence calculation.

open Filter Topology TopologicalSpace

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156321.main) := by
  intro h
  let E := lp (fun _ : ℕ => ℝ) 2
  have : SeparableSpace E := by
    let b := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ E)
    have hs : IsSeparable ((Submodule.span ℝ (Set.range b) : Submodule ℝ E) : Set E) :=
      (Set.countable_range b).isSeparable.span
    have hd := hs.closure
    rwa [← Submodule.topologicalClosure_coe, b.dense_span, Submodule.top_coe,
      isSeparable_univ_iff] at hd
  let u : ℕ → E := fun n => (1 / ((n : ℝ) + 1)) • lp.single 2 n (1 : ℝ)
  have hu : Tendsto u atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hn (n : ℕ) : ‖u n‖ = 1 / ((n : ℝ) + 1) := by
      simp only [u, norm_smul, lp.norm_single (by norm_num : (0 : ENNReal) < 2),
        norm_one, mul_one, Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ 1 / ((n:ℝ)+1))]
    simp_rw [hn]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let A := insert (0 : E) (Set.range u)
  let K := convexHull ℝ A
  have hK : CompactSpace K := isCompact_iff_compactSpace.mp (h E A hu.isCompact_insert_range)
  have huK (i : ℕ) : u i ∈ K := subset_convexHull ℝ A (Or.inr ⟨i, rfl⟩)
  have : Nonempty K := ⟨⟨u 0, huK 0⟩⟩
  let U := fun i : ℕ => {x : K | x.val i ≠ 0}
  have ho (i : ℕ) : IsOpen (U i) :=
    isOpen_ne_fun ((lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 i).continuous.comp continuous_subtype_val)
      continuous_const
  have hd (i : ℕ) : Dense (U i) := by
    intro x
    by_cases hx : x.val i = 0
    · apply closure_subtype.mpr
      refine closure_mono ?_ (segment_subset_closure_openSegment
        (left_mem_segment ℝ x.val (u i)))
      rintro _ ⟨a,b,ha,hb,hab,rfl⟩
      refine ⟨⟨_, (convex_convexHull ℝ A) x.property (huK i) ha.le hb.le hab⟩, ?_, rfl⟩
      change a * x.val i + b * (1 / ((i:ℝ)+1) * (lp.single 2 i (1:ℝ) : E) i) ≠ 0
      rw [hx, mul_zero, zero_add, lp.single_apply_self]
      positivity
    · exact subset_closure (show x ∈ U i from hx)
  obtain ⟨x,hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  let S : Set E := {v | ∀ᶠ i in atTop, v i = 0}
  have hS : Convex ℝ S := by
    intro v hv w hw a b _ _ _
    exact (Filter.Eventually.and hv hw).mono fun i hi => by
      change a * v i + b * w i = 0
      rw [hi.1, hi.2, mul_zero, mul_zero, zero_add]
  have ha : A ⊆ S := by
    rintro _ (rfl | ⟨m,rfl⟩)
    · exact Eventually.of_forall fun _ => rfl
    · exact (eventually_gt_atTop m).mono fun i hi => by
        dsimp only [u]
        rw [lp.coeFn_smul, Pi.smul_apply,
          lp.single_apply_ne (E := fun _ : ℕ => ℝ) 2 m (1 : ℝ) hi.ne', smul_zero]
  obtain ⟨i,hi⟩ := (show ∀ᶠ i in atTop, x.val i = 0 from convexHull_min ha hS x.property).exists
  exact (Set.mem_iInter.mp hx i) hi
