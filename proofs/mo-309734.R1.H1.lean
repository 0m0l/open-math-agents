import OMAReductions.R_mo_309734_R1
import Mathlib

/-!
A closed submanifold of `ℝ^N` is a smooth retract of an open neighbourhood. The retraction is a nearest-point map `r`
(chosen for every point; the submanifold is closed, so one exists). Near a point of the submanifold, `r y` solves the
critical point equations of the squared distance in a chart; their linearization there is invertible (Gram matrix), so
by the inverse function theorem the solution is unique and smooth in `y`. No normal bundle is needed.
-/

-- Credit: @nlhoahiep

open scoped Manifold ContDiff Topology
open Set Function

/-- The critical point equations of the squared distance to a parametrized submanifold have
invertible linearization at a point of the submanifold (Gram matrix). -/
theorem gram_injective {n N : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (u₀ : EuclideanSpace ℝ (Fin n)) (hψ : ContDiffAt ℝ ∞ ψ u₀)
    (hinj : Injective (fderiv ℝ ψ u₀))
    (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N) →L[ℝ]
      (Fin n → ℝ) × EuclideanSpace ℝ (Fin N))
    (hL : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N) =>
      ((fun k : Fin n => (inner ℝ (fderiv ℝ ψ p.1 (EuclideanSpace.single k 1))
        (ψ p.1 - p.2) : ℝ)), p.2)) L (u₀, ψ u₀)) :
    Injective L := by
  have hψd : HasFDerivAt ψ (fderiv ℝ ψ u₀) u₀ := (hψ.differentiableAt (by simp)).hasFDerivAt
  have hE : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N) =>
      ψ p.1 - p.2) ((fderiv ℝ ψ u₀).comp (ContinuousLinearMap.fst ℝ _ _)
        - ContinuousLinearMap.snd ℝ _ _) (u₀, ψ u₀) :=
    (HasFDerivAt.comp (u₀, ψ u₀) (f := Prod.fst) hψd hasFDerivAt_fst).sub hasFDerivAt_snd
  have hcomp : ∀ k v, (L v).1 k = inner ℝ (fderiv ℝ ψ u₀ (EuclideanSpace.single k 1))
      (fderiv ℝ ψ u₀ v.1 - v.2) := by
    intro k v
    have h0 : DifferentiableAt ℝ (fun u => fderiv ℝ ψ u (EuclideanSpace.single k 1)) u₀ :=
      ((hψ.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
    have hD : DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N) =>
        fderiv ℝ ψ p.1 (EuclideanSpace.single k 1)) (u₀, ψ u₀) :=
      DifferentiableAt.comp (u₀, ψ u₀) (f := Prod.fst) h0 differentiableAt_fst
    have h1 := hD.hasFDerivAt.inner ℝ hE
    have h2 := hasFDerivAt_pi'.1 hL.fst k
    have h3 := congrArg (fun T => T v) (h2.unique h1)
    simpa [fderivInnerCLM_apply] using h3
  have hsnd : ∀ v, (L v).2 = v.2 := fun v =>
    congrArg (fun T => T v) (hL.snd.unique hasFDerivAt_snd)
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv2 : v.2 = 0 := by rw [← hsnd v, hv]; rfl
  have hk : ∀ k, inner ℝ (fderiv ℝ ψ u₀ (EuclideanSpace.single k 1)) (fderiv ℝ ψ u₀ v.1) = 0 := by
    intro k
    have := hcomp k v
    rw [hv, hv2, sub_zero] at this
    exact this.symm
  have hsum : v.1 = ∑ k, v.1 k • (EuclideanSpace.single k 1 : EuclideanSpace ℝ (Fin n)) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hself : inner ℝ (fderiv ℝ ψ u₀ v.1) (fderiv ℝ ψ u₀ v.1) = 0 := by
    have h1 : fderiv ℝ ψ u₀ v.1
        = ∑ k, v.1 k • fderiv ℝ ψ u₀ (EuclideanSpace.single k 1) := by
      conv_lhs => rw [hsum]
      simp only [map_sum, map_smul]
    refine (congrArg (fun z => inner ℝ z (fderiv ℝ ψ u₀ v.1)) h1).trans ?_
    beta_reduce
    rw [sum_inner]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [inner_smul_left, hk, mul_zero]
  exact Prod.ext (hinj ((inner_self_eq_zero.1 hself).trans (map_zero _).symm)) hv2

/-- Near a point of an immersed parametrized submanifold, the critical point equations of the
squared distance have a unique solution, depending smoothly on the ambient point. -/
theorem crit_solution {n N : ℕ} (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N))
    (T : Set (EuclideanSpace ℝ (Fin n))) (hT : IsOpen T) (hψs : ContDiffOn ℝ ∞ ψ T)
    (u₀ : EuclideanSpace ℝ (Fin n)) (hu₀ : u₀ ∈ T) (hinj : Injective (fderiv ℝ ψ u₀)) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N)))
      (s : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin n)), IsOpen S ∧ (u₀, ψ u₀) ∈ S ∧
      ∀ u y, (u, y) ∈ S →
        (∀ k, inner ℝ (fderiv ℝ ψ u (EuclideanSpace.single k 1)) (ψ u - y) = (0 : ℝ)) →
        s y = u ∧ ContDiffAt ℝ ∞ s y := by
  have hψa : ∀ u ∈ T, ContDiffAt ℝ ∞ ψ u := fun u hu => hψs.contDiffAt (hT.mem_nhds hu)
  obtain ⟨H, hH⟩ : ∃ H : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N) →
      (Fin n → ℝ) × EuclideanSpace ℝ (Fin N), H = fun p =>
      ((fun k : Fin n => (inner ℝ (fderiv ℝ ψ p.1 (EuclideanSpace.single k 1))
        (ψ p.1 - p.2) : ℝ)), p.2) := ⟨_, rfl⟩
  have hΩ : IsOpen (Prod.fst ⁻¹' T : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N))) :=
    hT.preimage continuous_fst
  have hHa : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N), p.1 ∈ T →
      ContDiffAt ℝ ∞ H p := by
    intro p hp
    rw [hH]
    refine ContDiffAt.prodMk (contDiffAt_pi.2 fun k => ?_) contDiffAt_snd
    have h1 : ContDiffAt ℝ ∞ (fun u => fderiv ℝ ψ u (EuclideanSpace.single k 1)) p.1 :=
      ((hψa p.1 hp).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact (ContDiffAt.comp p (f := Prod.fst) h1 contDiffAt_fst).inner ℝ
      ((ContDiffAt.comp p (f := Prod.fst) (hψa p.1 hp) contDiffAt_fst).sub contDiffAt_snd)
  have hHs : ContDiffOn ℝ ∞ H (Prod.fst ⁻¹' T) := fun p hp => (hHa p hp).contDiffWithinAt
  have hd : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N), p.1 ∈ T →
      HasFDerivAt H (fderiv ℝ H p) p := fun p hp =>
    ((hHa p hp).differentiableAt (by simp)).hasFDerivAt
  have hker : Injective (fderiv ℝ H (u₀, ψ u₀)) := by
    refine gram_injective ψ u₀ (hψa u₀ hu₀) hinj _ ?_
    have := hd (u₀, ψ u₀) hu₀
    rwa [hH] at this ⊢
  obtain ⟨R, hRo, hR⟩ : ∃ R : Set ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N)) →L[ℝ]
      ((Fin n → ℝ) × EuclideanSpace ℝ (Fin N))), IsOpen R ∧
      ∀ L, L ∈ R ↔ ∃ B : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N)) ≃L[ℝ]
        ((Fin n → ℝ) × EuclideanSpace ℝ (Fin N)), (B : _ →L[ℝ] _) = L :=
    ⟨_, ContinuousLinearEquiv.isOpen, fun L => Iff.rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N)) ≃L[ℝ]
      ((Fin n → ℝ) × EuclideanSpace ℝ (Fin N)), (A : _ →L[ℝ] _) = fderiv ℝ H (u₀, ψ u₀) :=
    ⟨(LinearEquiv.ofInjectiveOfFinrankEq (fderiv ℝ H (u₀, ψ u₀) : _ →ₗ[ℝ] _) hker
      (by simp [Module.finrank_prod])).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun v => rfl⟩
  have hHd : HasFDerivAt H (A : _ →L[ℝ] _) (u₀, ψ u₀) := by rw [hA]; exact hd _ hu₀
  obtain ⟨P, hPH, hP₀⟩ : ∃ P : OpenPartialHomeomorph
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin N))
      ((Fin n → ℝ) × EuclideanSpace ℝ (Fin N)), (∀ p, P p = H p) ∧ (u₀, ψ u₀) ∈ P.source :=
    ⟨(hHa (u₀, ψ u₀) hu₀).toOpenPartialHomeomorph H hHd (by simp), fun p => rfl,
      (hHa (u₀, ψ u₀) hu₀).mem_toOpenPartialHomeomorph_source hHd (by simp)⟩
  refine ⟨P.source ∩ (Prod.fst ⁻¹' T ∩ fderiv ℝ H ⁻¹' R),
    fun y => (P.symm (0, y)).1, P.open_source.inter
      ((hHs.continuousOn_fderiv_of_isOpen hΩ (by simp)).isOpen_inter_preimage hΩ hRo),
    ⟨hP₀, hu₀, (hR _).2 ⟨A, hA⟩⟩, ?_⟩
  rintro u y ⟨hP, hu, hB'⟩ hcrit
  obtain ⟨B, hB⟩ := (hR _).1 hB'
  have hHu : P (u, y) = (0, y) := by
    rw [hPH, hH]
    exact Prod.ext (funext hcrit) rfl
  have hsol : P.symm (0, y) = (u, y) := by rw [← hHu, P.left_inv hP]
  refine ⟨congrArg Prod.fst hsol, ?_⟩
  have hPs : ContDiffAt ℝ ∞ P.symm ((0 : Fin n → ℝ), y) := by
    refine P.contDiffAt_symm (f₀' := B) (by rw [← hHu]; exact P.map_source hP) ?_ ?_
    · rw [hsol, hB]
      exact (hd (u, y) hu).congr_of_eventuallyEq (Filter.Eventually.of_forall hPH)
    · rw [hsol]
      exact (hHa (u, y) hu).congr_of_eventuallyEq (Filter.Eventually.of_forall hPH)
  exact (ContDiffAt.comp y (g := P.symm) (f := fun z => ((0 : Fin n → ℝ), z)) hPs
    (contDiffAt_const.prodMk contDiffAt_id)).fst

/-- Near a point of a closed submanifold of `ℝ^N`, a nearest-point map is smooth. -/
theorem nearest_smooth {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (i : M → EuclideanSpace ℝ (Fin N)) (hi : ContMDiff (𝓡 n) (𝓡 N) ∞ i)
    (hic : Topology.IsClosedEmbedding i)
    (hid : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) i x))
    (r : EuclideanSpace ℝ (Fin N) → M) (hr : ∀ y x, dist (i (r y)) y ≤ dist (i x) y) (x₀ : M) :
    ∃ O : Set (EuclideanSpace ℝ (Fin N)), IsOpen O ∧ i x₀ ∈ O ∧
      ContMDiffOn (𝓡 N) (𝓡 n) ∞ r O := by
  classical
  set c := chartAt (EuclideanSpace ℝ (Fin n)) x₀ with hc
  have hx₀ : x₀ ∈ c.source := mem_chart_source _ _
  have hu₀ : c x₀ ∈ c.target := c.map_source hx₀
  have hct : ContMDiffOn (𝓡 n) (𝓡 n) ∞ c.symm c.target := contMDiffOn_chart_symm
  -- the local parametrization
  set ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin N) := fun u => i (c.symm u) with hψ
  have hψs : ContDiffOn ℝ ∞ ψ c.target :=
    contMDiffOn_iff_contDiffOn.1 (hi.comp_contMDiffOn hct)
  have hψa : ∀ u ∈ c.target, ContDiffAt ℝ ∞ ψ u := fun u hu =>
    hψs.contDiffAt (c.open_target.mem_nhds hu)
  have hψx : ∀ x ∈ c.source, ψ (c x) = i x := fun x hx => congrArg i (c.left_inv hx)
  have hψinj : Injective (fderiv ℝ ψ (c x₀)) := by
    have h1 : MDifferentiableAt (𝓡 n) (𝓡 n) c.symm (c x₀) :=
      (hct.contMDiffAt (c.open_target.mem_nhds hu₀)).mdifferentiableAt (by simp)
    have h2 : MDifferentiableAt (𝓡 n) (𝓡 N) i (c.symm (c x₀)) :=
      hi.mdifferentiableAt (by simp)
    have h3 : mfderiv (𝓡 n) (𝓡 N) ψ (c x₀)
        = (mfderiv (𝓡 n) (𝓡 N) i (c.symm (c x₀))).comp (mfderiv (𝓡 n) (𝓡 n) c.symm (c x₀)) :=
      mfderiv_comp (c x₀) h2 h1
    rw [← mfderiv_eq_fderiv, h3]
    exact (hid _).comp ((mdifferentiable_chart x₀).symm.mfderiv_injective hu₀)
  obtain ⟨S, s, hSo, hS₀, hS⟩ := crit_solution ψ c.target c.open_target hψs (c x₀) hu₀ hψinj
  rw [hψx x₀ hx₀] at hS₀
  -- the nearest point map is continuous at the base point
  have hrx : r (i x₀) = x₀ := by
    have := hr (i x₀) x₀
    rw [dist_self] at this
    exact hic.injective (dist_le_zero.1 this)
  have hrc : ContinuousAt r (i x₀) := by
    have h1 : Filter.Tendsto (fun y => i (r y)) (𝓝 (i x₀)) (𝓝 (i x₀)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      have h2 : Filter.Tendsto (fun y => 2 * dist y (i x₀)) (𝓝 (i x₀)) (𝓝 0) := by
        have : Continuous fun y : EuclideanSpace ℝ (Fin N) => 2 * dist y (i x₀) := by fun_prop
        simpa using this.tendsto (i x₀)
      refine squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) h2
      have h3 := dist_triangle (i (r y)) y (i x₀)
      have h4 := hr y x₀
      rw [dist_comm (i x₀) y] at h4
      linarith
    rw [ContinuousAt, hrx]
    exact hic.isEmbedding.tendsto_nhds_iff.2 h1
  -- it solves the critical point equations
  have hcrit : ∀ y, r y ∈ c.source → ∀ k : Fin n,
      inner ℝ (fderiv ℝ ψ (c (r y)) (EuclideanSpace.single k 1)) (ψ (c (r y)) - y) = (0 : ℝ) := by
    intro y hy k
    have hmin : IsLocalMin (fun u => ‖ψ u - y‖ ^ 2) (c (r y)) := by
      refine Filter.Eventually.of_forall fun u => ?_
      have h1 := hr y (c.symm u)
      rw [dist_eq_norm, dist_eq_norm] at h1
      show ‖ψ (c (r y)) - y‖ ^ 2 ≤ ‖ψ u - y‖ ^ 2
      rw [hψx _ hy]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hd : HasFDerivAt (fun u => ψ u - y) (fderiv ℝ ψ (c (r y))) (c (r y)) :=
      (((hψa _ (c.map_source hy)).differentiableAt (by simp)).hasFDerivAt).sub_const y
    have h1 := congrArg (fun L => L (EuclideanSpace.single k 1))
      (hmin.hasFDerivAt_eq_zero hd.norm_sq)
    rw [real_inner_comm]
    simpa [inner_sub_left] using h1
  have hev : ∀ᶠ y in 𝓝 (i x₀), r y ∈ c.source ∧ (c (r y), y) ∈ S := by
    have h1 : ∀ᶠ y in 𝓝 (i x₀), r y ∈ c.source :=
      hrc.eventually (by rw [hrx]; exact c.open_source.mem_nhds hx₀)
    have h2 : ContinuousAt (fun y => (c (r y), y)) (i x₀) := by
      refine ContinuousAt.prodMk ?_ continuousAt_id
      exact ContinuousAt.comp (g := c) (by rw [hrx]; exact c.continuousAt hx₀) hrc
    refine h1.and (h2.eventually (hSo.mem_nhds ?_))
    show (c (r (i x₀)), i x₀) ∈ S
    rw [hrx]; exact hS₀
  obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 hev
  refine ⟨O, hOo, hxO, fun y hy => ContMDiffAt.contMDiffWithinAt ?_⟩
  have hsol : ∀ z ∈ O, s z = c (r z) ∧ ContDiffAt ℝ ∞ s z := fun z hz =>
    hS _ z (hO z hz).2 (hcrit z (hO z hz).1)
  have hct' : ContMDiffAt (𝓡 n) (𝓡 n) ∞ c.symm (s y) := by
    refine hct.contMDiffAt (c.open_target.mem_nhds ?_)
    rw [(hsol y hy).1]; exact c.map_source (hO y hy).1
  refine (ContMDiffAt.comp y hct' (hsol y hy).2.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hOo.mem_nhds hy] with z hz
  show r z = c.symm (s z)
  rw [(hsol z hz).1]; exact (c.left_inv (hO z hz).1).symm

theorem exists_retraction {n N : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [Nonempty M]
    (i : M → EuclideanSpace ℝ (Fin N)) (hi : ContMDiff (𝓡 n) (𝓡 N) ∞ i)
    (hic : Topology.IsClosedEmbedding i)
    (hid : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 N) i x)) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin N))) (r : EuclideanSpace ℝ (Fin N) → M),
      IsOpen U ∧ Set.range i ⊆ U ∧ ContMDiffOn (𝓡 N) (𝓡 n) ∞ r U ∧ ∀ x, r (i x) = x := by
  have hnear : ∀ y, ∃ x, ∀ x', dist (i x) y ≤ dist (i x') y := by
    intro y
    obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hic.isClosed_range.exists_infDist_eq_dist (range_nonempty i) y
    refine ⟨x, fun x' => ?_⟩
    rw [dist_comm, ← hx, dist_comm]
    exact Metric.infDist_le_dist_of_mem (mem_range_self x')
  choose r hr using hnear
  choose O hO hxO hrO using nearest_smooth i hi hic hid r hr
  refine ⟨⋃ x, O x, r, isOpen_iUnion hO, ?_, ?_, fun x => ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact mem_iUnion.2 ⟨x, hxO x⟩
  · intro y hy
    obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    exact ((hrO x).contMDiffAt ((hO x).mem_nhds hx)).contMDiffWithinAt
  · have := hr (i x) x
    rw [dist_self] at this
    exact hic.injective (dist_le_zero.1 this)

theorem OMA.solution : OMA.R_mo_309734_R1.H1 := by
  intro n N M _ _ _ _ _ _ i hi hic hid
  exact exists_retraction i hi hic hid
