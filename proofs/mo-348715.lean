import OMAStatements.S_mo_348715

/-!
# Proof of `OMA.S_mo_348715.main`: A weak-topology-metrizing Hilbert metric on `ProbabilityMeasure E`

For any Polish space `E`:
1. If `E` is empty, `ProbabilityMeasure E` is empty and the result holds vacuously.
2. Otherwise, pick a compatible metric on `E` and a dense sequence `x : ℕ → E`, and embed `E`
   into the compact metrizable Hilbert cube `K := ℕ → Set.Icc (0 : ℝ) 1` via
   `ι e m = min 1 (dist e (x m))`.
3. Enumerate the countable family of coordinate monomials `monom α : C(K, ℝ)` (`α : ℕ →₀ ℕ`).
   Their `ℝ`-linear span is a point-separating subalgebra of `C(K, ℝ)`, hence uniformly dense
   by Stone–Weierstrass.
4. Define the affine map `Φ : ProbabilityMeasure E → lp (fun _ : ℕ => ℝ) 2` by
   `(Φ μ) k = (1 / 2) ^ k * ∫ e, monom (enum k) (ι e) ∂μ`, and set `d μ ν := ‖Φ μ - Φ ν‖`.
5. `Φ` is continuous from the weak topology to `ℓ²`; conversely, via Stone–Weierstrass,
   monotone approximation `min 1 (m · infDist · Vᶜ) ↑ 1_V`, and the Portmanteau theorem,
   `Φ (μ_n) → Φ μ` implies `μ_n → μ` weakly. Hence `Φ` is injective and `d` metrizes weak
   convergence.
6. For any nonempty compact convex `Q ⊆ ProbabilityMeasure E`, `Φ '' Q` is nonempty, compact
   (hence complete), and convex in the Hilbert space `ℓ²`. The Hilbert projection theorem yields
   a unique minimizer satisfying the exact Pythagorean inequality.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace OMA.P_mo_348715

open OMA.S_mo_348715

/-- The Hilbert cube `[0, 1]^ℕ`. -/
private abbrev HCube := ℕ → Set.Icc (0 : ℝ) 1

/-- Coordinate monomials on the Hilbert cube, indexed by finitely supported multi-indices. -/
private noncomputable def monom (α : ℕ →₀ ℕ) : C(HCube, ℝ) :=
  ⟨fun z => ∏ m ∈ α.support, ((z m : ℝ) ^ (α m)),
    continuous_finsetProd _ fun m _ =>
      (continuous_subtype_val.comp (continuous_apply m)).pow _⟩

private lemma monom_nonneg (α : ℕ →₀ ℕ) (z : HCube) : 0 ≤ monom α z :=
  Finset.prod_nonneg fun m _ => pow_nonneg (z m).2.1 _

private lemma monom_le_one (α : ℕ →₀ ℕ) (z : HCube) : monom α z ≤ 1 :=
  Finset.prod_le_one (fun m _ => pow_nonneg (z m).2.1 _)
    (fun m _ => pow_le_one₀ (z m).2.1 (z m).2.2)

private lemma monom_zero : monom 0 = 1 := by
  ext z; simp [monom]

private lemma monom_mul (α β : ℕ →₀ ℕ) : monom α * monom β = monom (α + β) := by
  ext z
  simp only [ContinuousMap.mul_apply, monom, ContinuousMap.coe_mk]
  have h1 : ∏ m ∈ α.support, (z m : ℝ) ^ (α m) =
      ∏ m ∈ α.support ∪ β.support, (z m : ℝ) ^ (α m) :=
    Finset.prod_subset Finset.subset_union_left fun m _ hm => by
      simp [Finsupp.notMem_support_iff.mp hm]
  have h2 : ∏ m ∈ β.support, (z m : ℝ) ^ (β m) =
      ∏ m ∈ α.support ∪ β.support, (z m : ℝ) ^ (β m) :=
    Finset.prod_subset Finset.subset_union_right fun m _ hm => by
      simp [Finsupp.notMem_support_iff.mp hm]
  have h3 : ∏ m ∈ (α + β).support, (z m : ℝ) ^ ((α + β) m) =
      ∏ m ∈ α.support ∪ β.support, (z m : ℝ) ^ ((α + β) m) :=
    Finset.prod_subset Finsupp.support_add fun m _ hm => by
      simp [Finsupp.notMem_support_iff.mp hm]
  rw [h1, h2, h3, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [Finsupp.add_apply, pow_add]

/-- The subalgebra of polynomial functions on the Hilbert cube, equal to the `ℝ`-linear span of
all coordinate monomials. -/
private noncomputable def monomSubalgebra : Subalgebra ℝ C(HCube, ℝ) where
  carrier := (Submodule.span ℝ (Set.range monom) : Set C(HCube, ℝ))
  mul_mem' := by
    intro f g hf hg
    change f ∈ Submodule.span ℝ (Set.range monom) at hf
    change g ∈ Submodule.span ℝ (Set.range monom) at hg
    change f * g ∈ Submodule.span ℝ (Set.range monom)
    refine Submodule.span_induction (p := fun f _ => f * g ∈ Submodule.span ℝ (Set.range monom))
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨α, rfl⟩
      refine Submodule.span_induction
        (p := fun g _ => monom α * g ∈ Submodule.span ℝ (Set.range monom)) ?_ ?_ ?_ ?_ hg
      · rintro _ ⟨β, rfl⟩
        rw [monom_mul]
        exact Submodule.subset_span ⟨α + β, rfl⟩
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro g1 g2 _ _ ih1 ih2
        rw [mul_add]; exact Submodule.add_mem _ ih1 ih2
      · intro c g1 _ ih
        rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro f1 f2 _ _ ih1 ih2
      rw [add_mul]; exact Submodule.add_mem _ ih1 ih2
    · intro c f1 _ ih
      rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih
  one_mem' := by
    change (1 : C(HCube, ℝ)) ∈ Submodule.span ℝ (Set.range monom)
    rw [← monom_zero]
    exact Submodule.subset_span ⟨0, rfl⟩
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by
    change algebraMap ℝ C(HCube, ℝ) c ∈ Submodule.span ℝ (Set.range monom)
    rw [Algebra.algebraMap_eq_smul_one, ← monom_zero]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)

private lemma monomSubalgebra_separatesPoints : monomSubalgebra.SeparatesPoints := by
  intro z1 z2 hne
  have hcoord : ∃ m : ℕ, z1 m ≠ z2 m := Function.ne_iff.mp hne
  obtain ⟨m, hm⟩ := hcoord
  refine ⟨⇑(monom (Finsupp.single m 1)),
    ⟨monom (Finsupp.single m 1),
      Submodule.subset_span (Set.mem_range.mpr ⟨Finsupp.single m 1, rfl⟩), rfl⟩, ?_⟩
  simp only [monom, ContinuousMap.coe_mk, Finsupp.support_single _ one_ne_zero,
    Finset.prod_singleton, Finsupp.single_eq_same, pow_one]
  exact Subtype.coe_injective.ne hm

private lemma monomSubalgebra_dense (g : C(HCube, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ h ∈ monomSubalgebra, ∀ z : HCube, |g z - h z| < ε := by
  have htop : monomSubalgebra.topologicalClosure = ⊤ :=
    ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints
      monomSubalgebra monomSubalgebra_separatesPoints
  have hmem : g ∈ closure (monomSubalgebra : Set C(HCube, ℝ)) := by
    have : g ∈ monomSubalgebra.topologicalClosure := by rw [htop]; trivial
    exact this
  obtain ⟨h, hh, hdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨h, hh, fun z => ?_⟩
  have hle : |g z - h z| ≤ dist g h := by
    simpa [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := g) (g := h) z
  exact lt_of_le_of_lt hle hdist

/-- Hilbert-space projection + Pythagorean inequality on a nonempty compact convex subset of `ℓ²`. -/
private lemma hilbert_projection_pythagorean
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {S : Set H} (hSne : S.Nonempty) (hScomp : IsCompact S) (hSconv : Convex ℝ S) (u : H) :
    (∃! y_star : H, y_star ∈ S ∧ ∀ y ∈ S, ‖y_star - u‖ ≤ ‖y - u‖) ∧
    (∀ y_star ∈ S, (∀ y ∈ S, ‖y_star - u‖ ≤ ‖y - u‖) →
      ∀ y ∈ S, ‖y_star - u‖ ^ 2 + ‖y - y_star‖ ^ 2 ≤ ‖y - u‖ ^ 2) := by
  have hpyth : ∀ y_star ∈ S, (∀ y ∈ S, ‖y_star - u‖ ≤ ‖y - u‖) →
      ∀ y ∈ S, ‖y_star - u‖ ^ 2 + ‖y - y_star‖ ^ 2 ≤ ‖y - u‖ ^ 2 := by
    intro y_star hy_star hmin y hy
    have hinf : ‖u - y_star‖ = ⨅ w : S, ‖u - w‖ := by
      have : Nonempty S := hSne.to_subtype
      apply le_antisymm
      · refine le_ciInf fun w => ?_
        rw [norm_sub_rev u y_star, norm_sub_rev u (w : H)]
        exact hmin w w.2
      · exact ciInf_le (f := fun w : S => ‖u - w‖)
          ⟨(0 : ℝ), by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨y_star, hy_star⟩
    have hinner : inner ℝ (u - y_star) (y - y_star) ≤ 0 :=
      (norm_eq_iInf_iff_real_inner_le_zero hSconv hy_star).mp hinf y hy
    have hexp : ‖y - u‖ ^ 2 =
        ‖y - y_star‖ ^ 2 - 2 * inner ℝ (y - y_star) (u - y_star) + ‖u - y_star‖ ^ 2 := by
      have hsub : y - u = (y - y_star) - (u - y_star) := by abel
      rw [hsub, norm_sub_sq_real]
    rw [real_inner_comm (u - y_star) (y - y_star), norm_sub_rev u y_star] at hexp
    linarith
  refine ⟨?_, hpyth⟩
  obtain ⟨y_star, hy_star, hinf⟩ :=
    exists_norm_eq_iInf_of_complete_convex hSne hScomp.isComplete hSconv u
  have hmin : ∀ y ∈ S, ‖y_star - u‖ ≤ ‖y - u‖ := by
    intro y hy
    rw [norm_sub_rev y_star u, hinf, norm_sub_rev y u]
    exact ciInf_le (f := fun w : S => ‖u - w‖)
      ⟨(0 : ℝ), by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ ⟨y, hy⟩
  refine ⟨y_star, ⟨hy_star, hmin⟩, ?_⟩
  intro y' ⟨hy', hmin'⟩
  have hp := hpyth y_star hy_star hmin y' hy'
  have hle : ‖y' - u‖ ≤ ‖y_star - u‖ := hmin' y_star hy_star
  have hsq : ‖y' - u‖ ^ 2 ≤ ‖y_star - u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hzero : ‖y' - y_star‖ = 0 := by
    have : ‖y' - y_star‖ ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Main construction for any nonempty Polish space `E`. -/
private lemma main_nonempty (E : Type*) [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [Nonempty E] :
    ∃ d : ProbabilityMeasure E → ProbabilityMeasure E → ℝ,
      IsMetric d ∧
      MetrizesTopology d ∧
      ∀ (Q : Set (ProbabilityMeasure E)),
        Q.Nonempty → IsCompact Q → IsConvexProbSet Q →
        ∀ θ : ProbabilityMeasure E,
          (∃! θ_star : ProbabilityMeasure E,
            θ_star ∈ Q ∧ ∀ μ ∈ Q, d θ_star θ ≤ d μ θ) ∧
          (∀ θ_star ∈ Q, (∀ μ ∈ Q, d θ_star θ ≤ d μ θ) →
            ∀ μ ∈ Q, d θ_star θ ^ 2 + d μ θ_star ^ 2 ≤ d μ θ ^ 2) := by
  let : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
  have : TopologicalSpace.MetrizableSpace HCube :=
    TopologicalSpace.metrizableSpace_of_t3_secondCountable HCube
  let : MetricSpace HCube := TopologicalSpace.metrizableSpaceMetric HCube
  obtain ⟨x, hx⟩ := TopologicalSpace.exists_dense_seq E
  -- Hilbert cube embedding ι : E → HCube
  set ι : E → HCube := fun e m =>
    ⟨min 1 (dist e (x m)), le_min zero_le_one dist_nonneg, min_le_left _ _⟩
  have hι_cont : Continuous ι :=
    continuous_pi fun m =>
      Continuous.subtype_mk (continuous_const.min (continuous_id.dist continuous_const)) _
  have hι_open : ∀ U : Set E, IsOpen U → ∃ V : Set HCube, IsOpen V ∧ ι ⁻¹' V = U := by
    intro U hUo
    have hex : ∀ e : U, ∃ m : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
        Metric.ball (e : E) δ ⊆ U ∧ dist (e : E) (x m) < δ / 3 := by
      intro e
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hUo e.1 e.2
      set δ := min 1 r
      have hδ : 0 < δ := lt_min zero_lt_one hr
      have hball' : Metric.ball e.1 δ ⊆ U :=
        (Metric.ball_subset_ball (min_le_right 1 r)).trans hball
      obtain ⟨m, hm⟩ := hx.exists_mem_open Metric.isOpen_ball ⟨e.1, Metric.mem_ball_self (by positivity : 0 < δ / 3)⟩
      rw [Metric.mem_ball, dist_comm] at hm
      exact ⟨m, δ, hδ, min_le_left 1 r, hball', hm⟩
    choose mf δf hδ_pos hδ_le hball_f hdist_f using hex
    set V : Set HCube := ⋃ e : U, {z : HCube | (z (mf e) : ℝ) < δf e / 2}
    refine ⟨V, isOpen_iUnion fun e =>
      isOpen_lt (continuous_subtype_val.comp (continuous_apply (mf e))) continuous_const, ?_⟩
    ext y
    simp only [mem_preimage, V, mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨e, he⟩
      have hlt_half : min 1 (dist y (x (mf e))) < δf e / 2 := he
      have hlt_one : min 1 (dist y (x (mf e))) < 1 := lt_of_lt_of_le hlt_half (by linarith [hδ_le e])
      have hdist_y : dist y (x (mf e)) < δf e / 2 := by
        rcases le_or_gt 1 (dist y (x (mf e))) with h1 | h1
        · rw [min_eq_left h1] at hlt_one; exact absurd hlt_one (lt_irrefl 1)
        · rwa [min_eq_right h1.le] at hlt_half
      have htri : dist y e.1 < δf e := by
        calc dist y e.1 ≤ dist y (x (mf e)) + dist (x (mf e)) e.1 := dist_triangle _ _ _
          _ = dist y (x (mf e)) + dist e.1 (x (mf e)) := by rw [dist_comm (x (mf e)) e.1]
          _ < δf e / 2 + δf e / 3 := add_lt_add hdist_y (hdist_f e)
          _ < δf e := by linarith [hδ_pos e]
      exact hball_f e (Metric.mem_ball.mpr htri)
    · intro hy
      refine ⟨⟨y, hy⟩, ?_⟩
      change min 1 (dist y (x (mf ⟨y, hy⟩))) < δf ⟨y, hy⟩ / 2
      exact lt_of_le_of_lt (min_le_right _ _)
        (lt_trans (hdist_f ⟨y, hy⟩) (by linarith [hδ_pos ⟨y, hy⟩]))
  -- Helper: any h ∈ C(HCube, ℝ) yields a bounded continuous function h ∘ ι on E
  have hbound_C : ∀ h : C(HCube, ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ z : HCube, |h z| ≤ C := by
    intro h
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
    exact ⟨max C 0, le_max_right _ _, fun z =>
      (Real.norm_eq_abs _ ▸ hC z (mem_univ z)).trans (le_max_left _ _)⟩
  have toBCF : ∀ h : C(HCube, ℝ), ∃ f : BoundedContinuousFunction E ℝ, ∀ e : E, f e = h (ι e) := by
    intro h
    obtain ⟨C, _hC, hbd⟩ := hbound_C h
    refine ⟨BoundedContinuousFunction.mkOfBound
      ⟨fun e => h (ι e), h.continuous.comp hι_cont⟩ (2 * C) (fun e1 e2 => ?_), fun _ => rfl⟩
    simp only [ContinuousMap.coe_mk, Real.dist_eq]
    exact (abs_sub _ _).trans (by linarith [hbd (ι e1), hbd (ι e2)])
  have hint_comp : ∀ (h : C(HCube, ℝ)) (μ : ProbabilityMeasure E),
      Integrable (fun e => h (ι e)) (μ : Measure E) := by
    intro h μ
    obtain ⟨C, _, hbd⟩ := hbound_C h
    refine Integrable.mono' (integrable_const C)
      (h.continuous.comp hι_cont).aestronglyMeasurable
      (Eventually.of_forall fun e => by rw [Real.norm_eq_abs]; exact hbd (ι e))
  -- Enumerate ℕ →₀ ℕ
  obtain ⟨enum, henum⟩ := exists_surjective_nat (ℕ →₀ ℕ)
  -- Define Φ : ProbabilityMeasure E → lp (fun _ : ℕ => ℝ) 2
  set Φ_raw : ProbabilityMeasure E → ℕ → ℝ :=
    fun μ k => (1 / 2 : ℝ) ^ k * ∫ e, monom (enum k) (ι e) ∂(μ : Measure E)
  have hΦ_coord_bd : ∀ μ k, |Φ_raw μ k| ≤ (1 / 2 : ℝ) ^ k := by
    intro μ k
    simp only [Φ_raw, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k)]
    have hint_le : |∫ e, monom (enum k) (ι e) ∂(μ : Measure E)| ≤ 1 := by
      have h1 := norm_integral_le_integral_norm (f := fun e => monom (enum k) (ι e)) (μ := (μ : Measure E))
      rw [Real.norm_eq_abs] at h1
      have h2 : ∫ e, ‖monom (enum k) (ι e)‖ ∂(μ : Measure E) ≤ ∫ _e, (1 : ℝ) ∂(μ : Measure E) :=
        integral_mono (hint_comp (monom (enum k)) μ).norm (integrable_const 1) fun e => by
          rw [Real.norm_eq_abs, abs_of_nonneg (monom_nonneg _ _)]
          exact monom_le_one _ _
      have h3 : ∫ _e, (1 : ℝ) ∂(μ : Measure E) = 1 := by
        simp [Measure.real_def]
      linarith
    calc (1 / 2 : ℝ) ^ k * |∫ e, monom (enum k) (ι e) ∂(μ : Measure E)|
        ≤ (1 / 2 : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (1 / 2 : ℝ) ^ k := mul_one _
  have hΦ_mem : ∀ μ : ProbabilityMeasure E, Memℓp (Φ_raw μ) 2 := by
    intro μ
    refine memℓp_gen ?_
    have hsumm : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hsumm
    have htoReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [htoReal, Real.norm_eq_abs, Real.rpow_two]
    have hsq : |Φ_raw μ k| ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hΦ_coord_bd μ k) 2
    have hpow : ((1 / 2 : ℝ) ^ k) ^ 2 = (1 / 4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    linarith
  set Φ : ProbabilityMeasure E → lp (fun _ : ℕ => ℝ) 2 := fun μ => ⟨Φ_raw μ, hΦ_mem μ⟩
  have hΦ_norm_sq : ∀ μ ν : ProbabilityMeasure E,
      ‖Φ μ - Φ ν‖ ^ 2 = ∑' k : ℕ, (Φ_raw μ k - Φ_raw ν k) ^ 2 := by
    intro μ ν
    have h1 := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) (Φ μ - Φ ν)
    have htoReal : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [htoReal] at h1
    rw [← Real.rpow_two, h1]
    congr 1; ext k
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rfl
  -- Continuity of Φ from weak topology to ℓ²
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]
    intro μ
    rw [Metric.continuousAt_iff']
    intro ε hε
    have hgeom_lim : Tendsto (fun M : ℕ => (16 / 3 : ℝ) * (1 / 4 : ℝ) ^ M) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num : (1 / 4 : ℝ) < 1)).const_mul (16 / 3 : ℝ)
    obtain ⟨M, hM⟩ := ((tendsto_order.mp hgeom_lim).2 (ε ^ 2 / 2) (by positivity)).exists
    have hcoord_cont : ∀ k : ℕ, Continuous (fun ν : ProbabilityMeasure E => Φ_raw ν k) := by
      intro k
      obtain ⟨fk, hfk⟩ := toBCF (monom (enum k))
      have hint_cont : Continuous (fun ν : ProbabilityMeasure E =>
          ∫ e, monom (enum k) (ι e) ∂(ν : Measure E)) := by
        rw [continuous_iff_continuousAt]
        intro ν0
        have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
          (tendsto_id : Tendsto id (𝓝 ν0) (𝓝 ν0))) fk
        change Tendsto _ (𝓝 ν0) (𝓝 _)
        simpa [hfk] using ht
      exact continuous_const.mul hint_cont
    have hfin_nhds : ∀ᶠ ν in 𝓝 μ,
        ∀ k ∈ Finset.range M, (Φ_raw ν k - Φ_raw μ k) ^ 2 < ε ^ 2 / (2 * (M + 1 : ℝ)) := by
      rw [eventually_all_finset]
      intro k _
      have hsq_cont : Continuous (fun ν => (Φ_raw ν k - Φ_raw μ k) ^ 2) :=
        ((hcoord_cont k).sub continuous_const).pow 2
      have h0 : (Φ_raw μ k - Φ_raw μ k) ^ 2 = 0 := by ring
      have ht : Tendsto (fun ν => (Φ_raw ν k - Φ_raw μ k) ^ 2) (𝓝 μ) (𝓝 0) := by
        rw [← h0]; exact hsq_cont.continuousAt
      exact (tendsto_order.mp ht).2 _ (by positivity)
    filter_upwards [hfin_nhds] with ν hν
    rw [dist_eq_norm]
    have hsumm_diff : Summable (fun k : ℕ => (Φ_raw ν k - Φ_raw μ k) ^ 2) := by
      have h1 : Summable (fun k : ℕ => 4 * (1 / 4 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 4
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) h1
      have hbd : |Φ_raw ν k - Φ_raw μ k| ≤ 2 * (1 / 2 : ℝ) ^ k :=
        (abs_sub _ _).trans (by linarith [hΦ_coord_bd ν k, hΦ_coord_bd μ k])
      rw [← sq_abs]
      calc |Φ_raw ν k - Φ_raw μ k| ^ 2 ≤ (2 * (1 / 2 : ℝ) ^ k) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hbd 2
        _ = 4 * (1 / 4 : ℝ) ^ k := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have hsplit := (hsumm_diff.sum_add_tsum_nat_add M).symm
    have hhead : ∑ k ∈ Finset.range M, (Φ_raw ν k - Φ_raw μ k) ^ 2 ≤ ε ^ 2 / 2 := by
      calc ∑ k ∈ Finset.range M, (Φ_raw ν k - Φ_raw μ k) ^ 2
          ≤ ∑ _k ∈ Finset.range M, (ε ^ 2 / (2 * (M + 1 : ℝ))) :=
            Finset.sum_le_sum fun k hk => (hν k hk).le
        _ = (M : ℝ) * (ε ^ 2 / (2 * (M + 1 : ℝ))) := by simp
        _ ≤ (M + 1 : ℝ) * (ε ^ 2 / (2 * (M + 1 : ℝ))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = ε ^ 2 / 2 := by field_simp
    have htail : ∑' k : ℕ, (Φ_raw ν (k + M) - Φ_raw μ (k + M)) ^ 2 < ε ^ 2 / 2 := by
      have hsumm_tail : Summable (fun k : ℕ => 4 * (1 / 4 : ℝ) ^ (k + M)) := by
        have : (fun k : ℕ => 4 * (1 / 4 : ℝ) ^ (k + M)) =
            fun k => (4 * (1 / 4 : ℝ) ^ M) * (1 / 4 : ℝ) ^ k := by
          ext k; rw [pow_add]; ring
        rw [this]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hle_tail : ∑' k : ℕ, (Φ_raw ν (k + M) - Φ_raw μ (k + M)) ^ 2 ≤
          ∑' k : ℕ, 4 * (1 / 4 : ℝ) ^ (k + M) := by
        refine Summable.tsum_le_tsum (fun k => ?_) (hsumm_diff.comp_injective (add_left_injective M)) hsumm_tail
        have hbd : |Φ_raw ν (k + M) - Φ_raw μ (k + M)| ≤ 2 * (1 / 2 : ℝ) ^ (k + M) :=
          (abs_sub _ _).trans (by linarith [hΦ_coord_bd ν (k + M), hΦ_coord_bd μ (k + M)])
        rw [← sq_abs]
        calc |Φ_raw ν (k + M) - Φ_raw μ (k + M)| ^ 2 ≤ (2 * (1 / 2 : ℝ) ^ (k + M)) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hbd 2
          _ = 4 * (1 / 4 : ℝ) ^ (k + M) := by
              rw [mul_pow, ← pow_mul, mul_comm (k + M) 2, pow_mul]; norm_num
      have hgeom_eq : ∑' k : ℕ, 4 * (1 / 4 : ℝ) ^ (k + M) = (16 / 3 : ℝ) * (1 / 4 : ℝ) ^ M := by
        have : (fun k : ℕ => 4 * (1 / 4 : ℝ) ^ (k + M)) =
            fun k => (4 * (1 / 4 : ℝ) ^ M) * (1 / 4 : ℝ) ^ k := by
          ext k; rw [pow_add]; ring
        rw [this, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        ring
      linarith
    have hsq_lt : ‖Φ ν - Φ μ‖ ^ 2 < ε ^ 2 := by
      rw [hΦ_norm_sq, hsplit]; linarith
    nlinarith [norm_nonneg (Φ ν - Φ μ)]
  -- Sequential converse via Stone–Weierstrass + monotone approximation + Portmanteau
  have hΦ_seq_conv : ∀ (μs : ℕ → ProbabilityMeasure E) (μ : ProbabilityMeasure E),
      Tendsto (fun n => Φ (μs n)) atTop (𝓝 (Φ μ)) → Tendsto μs atTop (𝓝 μ) := by
    intro μs μ hlim
    -- Step 1: Convergence on every monomial monom α
    have hmonom_lim : ∀ α : ℕ →₀ ℕ,
        Tendsto (fun n => ∫ e, monom α (ι e) ∂(μs n : Measure E)) atTop
          (𝓝 (∫ e, monom α (ι e) ∂(μ : Measure E))) := by
      intro α
      obtain ⟨k, rfl⟩ := henum α
      have hnorm_lim : Tendsto (fun n => ‖Φ (μs n) - Φ μ‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hlim
      have hcoord_lim : Tendsto (fun n => Φ_raw (μs n) k - Φ_raw μ k) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n => ‖Φ (μs n) - Φ μ‖) (fun n => ?_) hnorm_lim
        exact lp.norm_apply_le_norm (by norm_num) (Φ (μs n) - Φ μ) k
      have hscaled : Tendsto (fun n => (2 : ℝ) ^ k * (Φ_raw (μs n) k - Φ_raw μ k)) atTop (𝓝 0) := by
        simpa using hcoord_lim.const_mul ((2 : ℝ) ^ k)
      have heq : (fun n => (2 : ℝ) ^ k * (Φ_raw (μs n) k - Φ_raw μ k)) =
          fun n => (∫ e, monom (enum k) (ι e) ∂(μs n : Measure E)) -
            (∫ e, monom (enum k) (ι e) ∂(μ : Measure E)) := by
        ext n
        simp only [Φ_raw]
        have hpow : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ k * ((1 / 2 : ℝ) ^ k * ∫ e, monom (enum k) (ι e) ∂(μs n : Measure E) -
              (1 / 2 : ℝ) ^ k * ∫ e, monom (enum k) (ι e) ∂(μ : Measure E))
            = ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) *
              ((∫ e, monom (enum k) (ι e) ∂(μs n : Measure E)) -
               (∫ e, monom (enum k) (ι e) ∂(μ : Measure E))) := by ring
          _ = _ := by rw [hpow, one_mul]
      rw [heq] at hscaled
      simpa using hscaled.add (tendsto_const_nhds (x := ∫ e, monom (enum k) (ι e) ∂(μ : Measure E)))
    -- Step 2: Convergence on all h ∈ monomSubalgebra
    have halg_lim : ∀ h ∈ monomSubalgebra,
        Tendsto (fun n => ∫ e, h (ι e) ∂(μs n : Measure E)) atTop
          (𝓝 (∫ e, h (ι e) ∂(μ : Measure E))) := by
      intro h hh
      change h ∈ Submodule.span ℝ (Set.range monom) at hh
      refine Submodule.span_induction
        (p := fun h _ => Tendsto (fun n => ∫ e, h (ι e) ∂(μs n : Measure E)) atTop
          (𝓝 (∫ e, h (ι e) ∂(μ : Measure E)))) ?_ ?_ ?_ ?_ hh
      · rintro _ ⟨α, rfl⟩; exact hmonom_lim α
      · simp
      · intro f1 f2 hf1 hf2 ih1 ih2
        have heq_n : ∀ n, ∫ e, (f1 + f2) (ι e) ∂(μs n : Measure E) =
            (∫ e, f1 (ι e) ∂(μs n : Measure E)) + (∫ e, f2 (ι e) ∂(μs n : Measure E)) :=
          fun n => integral_add (hint_comp f1 (μs n)) (hint_comp f2 (μs n))
        have heq_μ : ∫ e, (f1 + f2) (ι e) ∂(μ : Measure E) =
            (∫ e, f1 (ι e) ∂(μ : Measure E)) + (∫ e, f2 (ι e) ∂(μ : Measure E)) :=
          integral_add (hint_comp f1 μ) (hint_comp f2 μ)
        simp_rw [heq_n]; rw [heq_μ]
        exact ih1.add ih2
      · intro c f1 _ ih
        have heq_n : ∀ n, ∫ e, (c • f1) (ι e) ∂(μs n : Measure E) =
            c * ∫ e, f1 (ι e) ∂(μs n : Measure E) :=
          fun n => integral_const_mul c (fun e => f1 (ι e))
        have heq_μ : ∫ e, (c • f1) (ι e) ∂(μ : Measure E) =
            c * ∫ e, f1 (ι e) ∂(μ : Measure E) :=
          integral_const_mul c (fun e => f1 (ι e))
        simp_rw [heq_n]; rw [heq_μ]
        exact ih.const_mul c
    -- Step 3: Convergence on EVERY g ∈ C(HCube, ℝ) by Stone–Weierstrass
    have hall_C_lim : ∀ g : C(HCube, ℝ),
        Tendsto (fun n => ∫ e, g (ι e) ∂(μs n : Measure E)) atTop
          (𝓝 (∫ e, g (ι e) ∂(μ : Measure E))) := by
      intro g
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨h, hh, happrox⟩ := monomSubalgebra_dense g (ε := ε / 3) (by linarith)
      obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp (halg_lim h hh) (ε / 3) (by linarith)
      refine ⟨N0, fun n hn => ?_⟩
      rw [Real.dist_eq]
      have hdiff_bd : ∀ ν : ProbabilityMeasure E,
          |∫ e, g (ι e) ∂(ν : Measure E) - ∫ e, h (ι e) ∂(ν : Measure E)| ≤ ε / 3 := by
        intro ν
        rw [← integral_sub (hint_comp g ν) (hint_comp h ν)]
        have h1 := norm_integral_le_integral_norm
          (f := fun e => g (ι e) - h (ι e)) (μ := (ν : Measure E))
        rw [Real.norm_eq_abs] at h1
        have h2 : ∫ e, ‖g (ι e) - h (ι e)‖ ∂(ν : Measure E) ≤ ∫ _e, (ε / 3) ∂(ν : Measure E) :=
          integral_mono ((hint_comp g ν).sub (hint_comp h ν)).norm (integrable_const _) fun e => by
            rw [Real.norm_eq_abs]; exact (happrox (ι e)).le
        have h3 : ∫ _e, (ε / 3) ∂(ν : Measure E) = ε / 3 := by
          simp [Measure.real_def]
        linarith
      have h1 := hdiff_bd (μs n)
      have h2 : |∫ e, h (ι e) ∂(μs n : Measure E) - ∫ e, h (ι e) ∂(μ : Measure E)| < ε / 3 := by
        simpa [Real.dist_eq] using hN0 n hn
      have h3 := hdiff_bd μ
      have htri : |(∫ e, g (ι e) ∂(μs n : Measure E)) - (∫ e, g (ι e) ∂(μ : Measure E))| ≤
          |(∫ e, g (ι e) ∂(μs n : Measure E)) - (∫ e, h (ι e) ∂(μs n : Measure E))| +
          |(∫ e, h (ι e) ∂(μs n : Measure E)) - (∫ e, h (ι e) ∂(μ : Measure E))| +
          |(∫ e, g (ι e) ∂(μ : Measure E)) - (∫ e, h (ι e) ∂(μ : Measure E))| := by
        have ha := abs_add_le
          ((∫ e, g (ι e) ∂(μs n : Measure E)) - (∫ e, h (ι e) ∂(μs n : Measure E)))
          ((∫ e, h (ι e) ∂(μs n : Measure E)) - (∫ e, g (ι e) ∂(μ : Measure E)))
        have hb := abs_add_le
          ((∫ e, h (ι e) ∂(μs n : Measure E)) - (∫ e, h (ι e) ∂(μ : Measure E)))
          ((∫ e, h (ι e) ∂(μ : Measure E)) - (∫ e, g (ι e) ∂(μ : Measure E)))
        rw [show ((∫ e, g (ι e) ∂(μs n : Measure E)) - (∫ e, h (ι e) ∂(μs n : Measure E))) +
            ((∫ e, h (ι e) ∂(μs n : Measure E)) - (∫ e, g (ι e) ∂(μ : Measure E))) =
            (∫ e, g (ι e) ∂(μs n : Measure E)) - (∫ e, g (ι e) ∂(μ : Measure E)) by ring] at ha
        rw [show ((∫ e, h (ι e) ∂(μs n : Measure E)) - (∫ e, h (ι e) ∂(μ : Measure E))) +
            ((∫ e, h (ι e) ∂(μ : Measure E)) - (∫ e, g (ι e) ∂(μ : Measure E))) =
            (∫ e, h (ι e) ∂(μs n : Measure E)) - (∫ e, g (ι e) ∂(μ : Measure E)) by ring,
          abs_sub_comm (∫ e, h (ι e) ∂(μ : Measure E)) (∫ e, g (ι e) ∂(μ : Measure E))] at hb
        linarith
      linarith
    -- Step 4: Portmanteau open-set liminf inequality
    refine MeasureTheory.tendsto_of_forall_isOpen_le_liminf_nat' fun U hUo => ?_
    obtain ⟨V, hVo, hVU⟩ := hι_open U hUo
    by_cases hVc : Vᶜ.Nonempty
    · set gm : ℕ → C(HCube, ℝ) := fun m =>
        ⟨fun z => min 1 ((m : ℝ) * Metric.infDist z Vᶜ),
          continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Vᶜ))⟩
      have hgm_nn : ∀ m z, 0 ≤ gm m z := fun m z =>
        le_min zero_le_one (mul_nonneg (Nat.cast_nonneg m) Metric.infDist_nonneg)
      have hgm_le_ind : ∀ m e, ENNReal.ofReal (gm m (ι e)) ≤ U.indicator (1 : E → ℝ≥0∞) e := by
        intro m e
        by_cases he : e ∈ U
        · rw [Set.indicator_of_mem he]
          exact ENNReal.ofReal_le_one.mpr (min_le_left _ _)
        · rw [Set.indicator_of_notMem he]
          have hιe : ι e ∈ Vᶜ := by rwa [← hVU] at he
          have hd0 : Metric.infDist (ι e) Vᶜ = 0 := Metric.infDist_zero_of_mem hιe
          simp [gm, hd0]
      have hgm_mono : Monotone (fun m e => ENNReal.ofReal (gm m (ι e))) := by
        intro m1 m2 hle e
        refine ENNReal.ofReal_le_ofReal (min_le_min le_rfl ?_)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) Metric.infDist_nonneg
      have hgm_iSup : ∀ e : E, ⨆ m : ℕ, ENNReal.ofReal (gm m (ι e)) =
          U.indicator (1 : E → ℝ≥0∞) e := by
        intro e
        refine le_antisymm (iSup_le fun m => hgm_le_ind m e) ?_
        by_cases he : e ∈ U
        · rw [Set.indicator_of_mem he, Pi.one_apply]
          have hιe : ι e ∈ V := by rwa [← hVU] at he
          have hd_pos : 0 < Metric.infDist (ι e) Vᶜ := by
            rw [← Metric.infDist_pos_iff_notMem_closure hVc, hVo.isClosed_compl.closure_eq]
            exact fun h => h hιe
          obtain ⟨m, hm⟩ := exists_nat_gt (1 / Metric.infDist (ι e) Vᶜ)
          have hge1 : 1 ≤ (m : ℝ) * Metric.infDist (ι e) Vᶜ := by
            have := (div_lt_iff₀ hd_pos).mp hm
            linarith
          have heq1 : ENNReal.ofReal (gm m (ι e)) = 1 := by
            simp [gm, min_eq_left hge1]
          exact heq1 ▸ le_iSup (fun m : ℕ => ENNReal.ofReal (gm m (ι e))) m
        · rw [Set.indicator_of_notMem he]; exact bot_le
      have hle_m : ∀ m : ℕ,
          ∫⁻ e, ENNReal.ofReal (gm m (ι e)) ∂(μ : Measure E) ≤
            liminf (fun n => (μs n : Measure E) U) atTop := by
        intro m
        have hlim_enn : Tendsto (fun n => ENNReal.ofReal (∫ e, gm m (ι e) ∂(μs n : Measure E)))
            atTop (𝓝 (ENNReal.ofReal (∫ e, gm m (ι e) ∂(μ : Measure E)))) :=
          (ENNReal.continuous_ofReal.tendsto _).comp (hall_C_lim (gm m))
        have hpt_le : ∀ n, ENNReal.ofReal (∫ e, gm m (ι e) ∂(μs n : Measure E)) ≤
            (μs n : Measure E) U := by
          intro n
          rw [ofReal_integral_eq_lintegral_ofReal (hint_comp (gm m) (μs n))
            (Eventually.of_forall fun e => hgm_nn m (ι e))]
          calc ∫⁻ e, ENNReal.ofReal (gm m (ι e)) ∂(μs n : Measure E)
              ≤ ∫⁻ e, U.indicator (1 : E → ℝ≥0∞) e ∂(μs n : Measure E) :=
                lintegral_mono (hgm_le_ind m)
            _ = (μs n : Measure E) U := by rw [lintegral_indicator_one hUo.measurableSet]
        rw [← ofReal_integral_eq_lintegral_ofReal (hint_comp (gm m) μ)
          (Eventually.of_forall fun e => hgm_nn m (ι e))]
        rw [← hlim_enn.liminf_eq]
        exact liminf_le_liminf (Eventually.of_forall hpt_le)
      calc (μ : Measure E) U
          = ∫⁻ e, U.indicator (1 : E → ℝ≥0∞) e ∂(μ : Measure E) :=
            (lintegral_indicator_one hUo.measurableSet).symm
        _ = ∫⁻ e, ⨆ m : ℕ, ENNReal.ofReal (gm m (ι e)) ∂(μ : Measure E) := by
            congr 1; ext e; exact (hgm_iSup e).symm
        _ = ⨆ m : ℕ, ∫⁻ e, ENNReal.ofReal (gm m (ι e)) ∂(μ : Measure E) :=
            lintegral_iSup (fun m =>
              ((gm m).continuous.comp hι_cont).measurable.ennreal_ofReal) hgm_mono
        _ ≤ liminf (fun n => (μs n : Measure E) U) atTop := iSup_le hle_m
    · have hVuniv : V = Set.univ := by
        ext z; simp only [mem_univ, iff_true]
        by_contra hz; exact hVc ⟨z, hz⟩
      have hUuniv : U = Set.univ := by rw [← hVU, hVuniv, preimage_univ]
      rw [hUuniv]
      simp
  -- Injectivity of Φ
  have hΦ_inj : Function.Injective Φ := by
    intro μ ν hEq
    have hlim : Tendsto (fun _ : ℕ => μ) atTop (𝓝 ν) :=
      hΦ_seq_conv (fun _ => μ) ν (by simp [hEq])
    exact tendsto_nhds_unique tendsto_const_nhds hlim
  -- Define d μ ν := ‖Φ μ - Φ ν‖
  set d : ProbabilityMeasure E → ProbabilityMeasure E → ℝ := fun μ ν => ‖Φ μ - Φ ν‖
  have hd_metric : IsMetric d := by
    refine ⟨fun _ _ => norm_nonneg _, fun μ ν => ?_, fun μ ν => norm_sub_rev _ _,
      fun μ ν ρ => ?_⟩
    · simp only [d, norm_eq_zero, sub_eq_zero]
      exact hΦ_inj.eq_iff
    · simpa [d] using norm_sub_le_norm_sub_add_norm_sub (Φ μ) (Φ ν) (Φ ρ)
  have hd_metrizes : MetrizesTopology d := by
    intro s
    constructor
    · intro hs μ hμ
      by_contra hno
      push Not at hno
      have hex : ∀ n : ℕ, ∃ ν : ProbabilityMeasure E, d μ ν < 1 / (n + 1 : ℝ) ∧ ν ∉ s :=
        fun n => hno (1 / (n + 1 : ℝ)) (by positivity)
      choose νs hν_dist hν_not using hex
      have hΦ_lim : Tendsto (fun n => Φ (νs n)) atTop (𝓝 (Φ μ)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
          tendsto_one_div_add_atTop_nhds_zero_nat
        rw [norm_sub_rev]; exact (hν_dist n).le
      have hν_lim : Tendsto νs atTop (𝓝 μ) := hΦ_seq_conv νs μ hΦ_lim
      have hev : ∀ᶠ n in atTop, νs n ∈ s := hν_lim.eventually (hs.mem_nhds hμ)
      obtain ⟨n, hn⟩ := hev.exists
      exact hν_not n hn
    · intro hball
      rw [isOpen_iff_mem_nhds]
      intro μ hμ
      obtain ⟨r, hr, hsub⟩ := hball μ hμ
      have hpre : Φ ⁻¹' Metric.ball (Φ μ) r ⊆ s := by
        intro ν hν
        rw [mem_preimage, Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hν
        exact hsub ν hν
      exact Filter.mem_of_superset
        ((Metric.isOpen_ball.preimage hΦ_cont).mem_nhds (Metric.mem_ball_self hr)) hpre
  -- Affinity of Φ on convex combinations of probability measures
  have hΦ_affine : ∀ (μ ν ρ : ProbabilityMeasure E) (a b : ℝ≥0), a + b = 1 →
      (ρ : Measure E) = (a : ℝ≥0∞) • (μ : Measure E) + (b : ℝ≥0∞) • (ν : Measure E) →
      Φ ρ = (a : ℝ) • Φ μ + (b : ℝ) • Φ ν := by
    intro μ ν ρ a b _ hρ
    ext k
    change Φ_raw ρ k = (a : ℝ) * Φ_raw μ k + (b : ℝ) * Φ_raw ν k
    simp only [Φ_raw, hρ]
    have h1 := hint_comp (monom (enum k)) μ
    have h2 := hint_comp (monom (enum k)) ν
    have ha_int : Integrable (fun e => monom (enum k) (ι e)) ((a : ℝ≥0∞) • (μ : Measure E)) :=
      h1.smul_measure ENNReal.coe_ne_top
    have hb_int : Integrable (fun e => monom (enum k) (ι e)) ((b : ℝ≥0∞) • (ν : Measure E)) :=
      h2.smul_measure ENNReal.coe_ne_top
    rw [integral_add_measure ha_int hb_int, integral_smul_measure, integral_smul_measure,
      ENNReal.coe_toReal, ENNReal.coe_toReal, smul_eq_mul, smul_eq_mul]
    ring
  -- Conclude projection + Pythagorean theorem via Hilbert space projection on Φ '' Q
  refine ⟨d, hd_metric, hd_metrizes, fun Q hQne hQcomp hQconv θ => ?_⟩
  set S : Set (lp (fun _ : ℕ => ℝ) 2) := Φ '' Q
  have hSne : S.Nonempty := hQne.image Φ
  have hScomp : IsCompact S := hQcomp.image hΦ_cont
  have hSconv : Convex ℝ S := by
    rintro _ ⟨μ, hμ, rfl⟩ _ ⟨ν, hν, rfl⟩ a b ha hb hab
    set a' : ℝ≥0 := ⟨a, ha⟩
    set b' : ℝ≥0 := ⟨b, hb⟩
    have hab' : a' + b' = 1 := NNReal.eq hab
    obtain ⟨ρ, hρQ, hρeq⟩ := hQconv μ hμ ν hν a' b' hab'
    exact ⟨ρ, hρQ, hΦ_affine μ ν ρ a' b' hab' hρeq⟩
  obtain ⟨⟨y_star, ⟨hy_star, hmin_y⟩, huniq_y⟩, hpyth_y⟩ :=
    hilbert_projection_pythagorean hSne hScomp hSconv (Φ θ)
  obtain ⟨θ_star, hθ_star, rfl⟩ := hy_star
  refine ⟨⟨θ_star, ⟨hθ_star, fun μ hμ => hmin_y (Φ μ) ⟨μ, hμ, rfl⟩⟩, ?_⟩, ?_⟩
  · intro θ' ⟨hθ', hmin'⟩
    have heq : Φ θ' = Φ θ_star :=
      huniq_y (Φ θ') ⟨⟨θ', hθ', rfl⟩, by
        rintro _ ⟨μ, hμ, rfl⟩; exact hmin' μ hμ⟩
    exact hΦ_inj heq
  · intro θ' hθ' hmin' μ hμ
    exact hpyth_y (Φ θ') ⟨θ', hθ', rfl⟩ (by rintro _ ⟨ν, hν, rfl⟩; exact hmin' ν hν)
      (Φ μ) ⟨μ, hμ, rfl⟩

private lemma main_proof :
    ∀ (E : Type*) [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E],
      ∃ d : ProbabilityMeasure E → ProbabilityMeasure E → ℝ,
        IsMetric d ∧
        MetrizesTopology d ∧
        ∀ (Q : Set (ProbabilityMeasure E)),
          Q.Nonempty → IsCompact Q → IsConvexProbSet Q →
          ∀ θ : ProbabilityMeasure E,
            (∃! θ_star : ProbabilityMeasure E,
              θ_star ∈ Q ∧ ∀ μ ∈ Q, d θ_star θ ≤ d μ θ) ∧
            (∀ θ_star ∈ Q, (∀ μ ∈ Q, d θ_star θ ≤ d μ θ) →
              ∀ μ ∈ Q, d θ_star θ ^ 2 + d μ θ_star ^ 2 ≤ d μ θ ^ 2) := by
  intro E _ _ _ _
  by_cases hE : IsEmpty E
  · have hP : IsEmpty (ProbabilityMeasure E) := ⟨fun μ => by
      have h1 : (μ : Measure E) Set.univ = 1 := measure_univ
      have h2 : (Set.univ : Set E) = ∅ := Set.univ_eq_empty_iff.mpr hE
      rw [h2, measure_empty] at h1
      exact zero_ne_one h1⟩
    refine ⟨fun μ _ => (hP.false μ).elim,
      ⟨fun μ => (hP.false μ).elim, fun μ => (hP.false μ).elim,
       fun μ => (hP.false μ).elim, fun μ => (hP.false μ).elim⟩,
      fun s => ⟨fun _ μ => (hP.false μ).elim, fun _ => by
        have : s = ∅ := Set.eq_empty_of_isEmpty s
        rw [this]; exact isOpen_empty⟩,
      fun _ ⟨μ, _⟩ => (hP.false μ).elim⟩
  · have : Nonempty E := not_isEmpty_iff.mp hE
    exact main_nonempty E

end OMA.P_mo_348715

theorem OMA.solution : type_of% @OMA.S_mo_348715.main :=
  OMA.P_mo_348715.main_proof
