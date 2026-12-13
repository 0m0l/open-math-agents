import OMAStatements.S_mo_261373

/-!
# Proof for MO 261373

Proves the three inclusions relating the mean parameter space `M = meanSpace ν` and the
convex support `K = convexSupport ν = closure (convexHull ℝ ν.support)` of a
`σ`-finite Borel measure `ν` on `EuclideanSpace ℝ (Fin d)`:
1. `M ⊆ K`: every `P ≪ ν` is supported on `ν.support ⊆ K`, so `Convex.integral_mem`
   gives `∫ x, x ∂P ∈ K`.
2. `K ⊆ closure M`: `M` is convex, and every `x₀ ∈ ν.support` is approximated by the
   mean of `(ν T)⁻¹ • ν.restrict T` for a positive-finite-measure subset `T ⊆ ball x₀ (ε / 2)`.
3. `interior K ⊆ M`: from `K = closure M`, whenever `interior K` is nonempty we get
   `affineSpan ℝ M = ⊤`, hence `(interior M).Nonempty`, and therefore
   `interior K = interior (closure M) = interior M ⊆ M`.
-/

open MeasureTheory

private lemma meanSpace_subset_convexSupport {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    OMA.S_mo_261373.meanSpace ν ⊆ OMA.S_mo_261373.convexSupport ν := by
  rintro _ ⟨P, hP_prob, hP_ac, hP_int, rfl⟩
  have hsupp : ∀ᵐ x ∂P, x ∈ ν.support :=
    Filter.eventually_of_mem P.support_mem_ae fun _ hx => hP_ac.support_mono hx
  have hmem : ∀ᵐ x ∂P, x ∈ OMA.S_mo_261373.convexSupport ν :=
    hsupp.mono fun _ hx => subset_closure (subset_convexHull ℝ ν.support hx)
  exact (convex_convexHull ℝ ν.support).closure.integral_mem isClosed_closure hmem hP_int

private lemma meanSpace_convex {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (OMA.S_mo_261373.meanSpace ν) := by
  rintro _ ⟨P₁, hP₁_prob, hP₁_ac, hP₁_int, rfl⟩ _ ⟨P₂, hP₂_prob, hP₂_ac, hP₂_int, rfl⟩
    a b ha hb hab
  let P : Measure (EuclideanSpace ℝ (Fin d)) :=
    ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp [P, Measure.add_apply, Measure.smul_apply, smul_eq_mul,
      hP₁_prob.measure_univ, hP₂_prob.measure_univ, ← ENNReal.ofReal_add ha hb, hab]
  have hP_ac : P ≪ ν :=
    (hP₁_ac.smul_left _).add_left (hP₂_ac.smul_left _)
  have hP₁_smul : Integrable (fun x => x) (ENNReal.ofReal a • P₁) :=
    hP₁_int.smul_measure ENNReal.ofReal_lt_top.ne
  have hP₂_smul : Integrable (fun x => x) (ENNReal.ofReal b • P₂) :=
    hP₂_int.smul_measure ENNReal.ofReal_lt_top.ne
  have hP_int : Integrable id P := hP₁_smul.add_measure hP₂_smul
  have hint : ∫ x, x ∂P = a • (∫ x, x ∂P₁) + b • (∫ x, x ∂P₂) := by
    dsimp [P]
    rw [integral_add_measure hP₁_smul hP₂_smul, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  exact ⟨P, hP_prob, hP_ac, hP_int, hint⟩

private lemma support_subset_closure_meanSpace {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ν] :
    ν.support ⊆ closure (OMA.S_mo_261373.meanSpace ν) := by
  intro x₀ hx₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hball_pos : 0 < ν (Metric.ball x₀ (ε / 2)) := by
    rw [Measure.support_eq_forall_isOpen] at hx₀
    exact hx₀ _ (Metric.mem_ball_self (half_pos hε)) Metric.isOpen_ball
  obtain ⟨T, hT_meas, hT_sub, hT_pos, hT_lt⟩ :=
    ν.exists_subset_measure_lt_top Metric.isOpen_ball.measurableSet hball_pos
  let P : Measure (EuclideanSpace ℝ (Fin d)) := (ν T)⁻¹ • ν.restrict T
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
      ENNReal.inv_mul_cancel hT_pos.ne' hT_lt.ne]
  have hP_ac : P ≪ ν := by
    intro s hs
    have hle : ν.restrict T s ≤ ν s := Measure.restrict_le_self s
    have h0 : ν.restrict T s = 0 := nonpos_iff_eq_zero.mp (hle.trans hs.le)
    simp [P, Measure.smul_apply, h0]
  have hP_compl : P Tᶜ = 0 := by
    rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hT_meas.compl,
      Set.compl_inter_self, measure_empty, mul_zero]
  have hP_ae_ball : ∀ᵐ x ∂P, x ∈ Metric.ball x₀ (ε / 2) :=
    (Filter.eventually_of_mem (mem_ae_iff.mpr hP_compl) fun _ hx => hx).mono
      fun _ hx => hT_sub hx
  have hP_int : Integrable (fun x => x) P := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable (‖x₀‖ + ε / 2) ?_
    filter_upwards [hP_ae_ball] with x hx
    have hx' : ‖x - x₀‖ < ε / 2 := by
      simpa [Metric.mem_ball, dist_eq_norm] using hx
    calc
      ‖x‖ = ‖x₀ + (x - x₀)‖ := by abel_nf
      _ ≤ ‖x₀‖ + ‖x - x₀‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + ε / 2 := by linarith
  refine ⟨∫ x, x ∂P, ⟨P, hP_prob, hP_ac, hP_int, rfl⟩, ?_⟩
  have hsub_int : Integrable (fun x => x - x₀) P := hP_int.sub (integrable_const x₀)
  have hdiff_eq : ∫ x, (x - x₀) ∂P = (∫ x, x ∂P) - x₀ := by
    rw [integral_sub hP_int (integrable_const x₀), integral_const, probReal_univ, one_smul]
  have hnorm_le : ‖∫ x, (x - x₀) ∂P‖ ≤ ε / 2 := by
    calc
      ‖∫ x, (x - x₀) ∂P‖ ≤ ∫ x, ‖x - x₀‖ ∂P := norm_integral_le_integral_norm _
      _ ≤ ∫ _, (ε / 2) ∂P := by
          refine integral_mono_ae hsub_int.norm (integrable_const _) ?_
          filter_upwards [hP_ae_ball] with x hx
          exact (by simpa [Metric.mem_ball, dist_eq_norm] using hx : ‖x - x₀‖ < ε / 2).le
      _ = ε / 2 := by simp
  rw [dist_eq_norm, norm_sub_rev, ← hdiff_eq]
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_261373.main := by
  intro d ν _
  have h1 : OMA.S_mo_261373.meanSpace ν ⊆ OMA.S_mo_261373.convexSupport ν :=
    meanSpace_subset_convexSupport ν
  have h2 : OMA.S_mo_261373.convexSupport ν ⊆ closure (OMA.S_mo_261373.meanSpace ν) := by
    have hcl_conv : Convex ℝ (closure (OMA.S_mo_261373.meanSpace ν)) :=
      (meanSpace_convex ν).closure
    exact closure_minimal
      (convexHull_min (support_subset_closure_meanSpace ν) hcl_conv) isClosed_closure
  refine ⟨h1, h2, ?_⟩
  intro x hx
  have hK_eq : OMA.S_mo_261373.convexSupport ν = closure (OMA.S_mo_261373.meanSpace ν) :=
    subset_antisymm h2 (closure_minimal h1 isClosed_closure)
  have h_int_cl_ne : (interior (closure (OMA.S_mo_261373.meanSpace ν))).Nonempty :=
    ⟨x, hK_eq ▸ hx⟩
  have hspan_cl : affineSpan ℝ (closure (OMA.S_mo_261373.meanSpace ν)) = ⊤ :=
    ((meanSpace_convex ν).closure.interior_nonempty_iff_affineSpan_eq_top).mp h_int_cl_ne
  have hcl_sub_span : closure (OMA.S_mo_261373.meanSpace ν) ⊆
      (affineSpan ℝ (OMA.S_mo_261373.meanSpace ν) : Set (EuclideanSpace ℝ (Fin d))) :=
    closure_minimal (subset_affineSpan ℝ _)
      (affineSpan ℝ (OMA.S_mo_261373.meanSpace ν)).closed_of_finiteDimensional
  have hspan_M : affineSpan ℝ (OMA.S_mo_261373.meanSpace ν) = ⊤ := by
    refine top_unique ?_
    calc
      (⊤ : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)))
          = affineSpan ℝ (closure (OMA.S_mo_261373.meanSpace ν)) := hspan_cl.symm
      _ ≤ affineSpan ℝ
            (affineSpan ℝ (OMA.S_mo_261373.meanSpace ν) : Set (EuclideanSpace ℝ (Fin d))) :=
          affineSpan_mono ℝ hcl_sub_span
      _ = affineSpan ℝ (OMA.S_mo_261373.meanSpace ν) := by simp
  have h_int_M_ne : (interior (OMA.S_mo_261373.meanSpace ν)).Nonempty :=
    (meanSpace_convex ν).interior_nonempty_iff_affineSpan_eq_top.mpr hspan_M
  have hint_eq : interior (closure (OMA.S_mo_261373.meanSpace ν)) =
      interior (OMA.S_mo_261373.meanSpace ν) :=
    (meanSpace_convex ν).interior_closure_eq_interior_of_nonempty_interior h_int_M_ne
  have hx_int : x ∈ interior (OMA.S_mo_261373.meanSpace ν) := by
    rw [← hint_eq, ← hK_eq]
    exact hx
  exact interior_subset hx_int
