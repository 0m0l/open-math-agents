import OMAStatements.S_mo_149138

/-!
Credit: @bigdegenenergy

For a Hausdorff C¹ one-manifold without boundary, only the tangent line bundle
needs a metric. Its path extended distance induces the original topology, with
no second-countability or connectedness assumption. We use `Fin 1 → ℝ` as the
coordinate line so that the tangent bundle has the model fiber of the statement.
-/

namespace OMA.R_mo_149138_R1

open Bundle
open scoped Topology

/-- A continuous inner product on the tangent line bundle suffices. -/
def H1 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin 1 → ℝ) X]
    [IsManifold (modelWithCornersSelf ℝ (Fin 1 → ℝ)) 1 X],
    OMA.S_mo_149138.HasContinuousInnerProduct 1
      (fun x : X => TangentSpace (modelWithCornersSelf ℝ (Fin 1 → ℝ)) x) →
        ParacompactSpace X

section TangentMetric

private theorem coord_smul_one (v : Fin 1 → ℝ) : v 0 • (1 : Fin 1 → ℝ) = v := by
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp

private theorem bilinear_coord
    (b : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) →ₗ[ℝ] ℝ) (v w : Fin 1 → ℝ) :
    b v w = b 1 1 * v 0 * w 0 := by
  calc
    b v w = b (v 0 • 1) (w 0 • 1) := by rw [coord_smul_one, coord_smul_one]
    _ = _ := by simp [mul_comm, mul_left_comm]

private theorem clm_coord
    (b : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ) →L[ℝ] ℝ) (v w : Fin 1 → ℝ) :
    b v w = b 1 1 * v 0 * w 0 :=
  bilinear_coord b.toLinearMap₁₂ v w

private theorem continuous_metric_on_tangent (X : Type) [TopologicalSpace X]
    [ChartedSpace (Fin 1 → ℝ) X] [IsManifold (modelWithCornersSelf ℝ (Fin 1 → ℝ)) 1 X]
    (hg : OMA.S_mo_149138.HasContinuousInnerProduct 1
      (fun x : X => TangentSpace (modelWithCornersSelf ℝ (Fin 1 → ℝ)) x)) :
    Nonempty (ContinuousRiemannianMetric (Fin 1 → ℝ)
      (fun x : X => TangentSpace (modelWithCornersSelf ℝ (Fin 1 → ℝ)) x)) := by
  let L := Fin 1 → ℝ
  let E := fun x : X => TangentSpace (modelWithCornersSelf ℝ (Fin 1 → ℝ)) x
  obtain ⟨g, hsymm, hpos, hq⟩ := hg
  letI : ∀ x : X, FiniteDimensional ℝ (E x) :=
    fun _ => (inferInstance : FiniteDimensional ℝ (Fin 1 → ℝ))
  letI : ∀ x : X, T2Space (E x) := fun _ => (inferInstance : T2Space (Fin 1 → ℝ))
  let b (x : X) : E x →L[ℝ] E x →L[ℝ] ℝ :=
    LinearMap.toContinuousBilinearMap (g x)
  have hb (x : X) (v w : E x) : b x v w = g x v w :=
    LinearMap.toContinuousBilinearMap_apply (g x) v w
  refine ⟨{ inner := b, symm := ?_, pos := ?_, isVonNBounded := ?_, continuous := ?_ }⟩
  · intro x v w
    simpa only [hb] using hsymm x v w
  · intro x v hv
    simpa only [hb] using hpos x v hv
  · intro x
    change Bornology.IsVonNBounded ℝ {v : L | b x v v < 1}
    let c := g x (1 : L) (1 : L)
    have hone : (1 : L) ≠ (0 : L) := one_ne_zero
    have hc : 0 < c := hpos x (1 : L) hone
    apply (NormedSpace.isVonNBounded_iff' ℝ).2
    refine ⟨Real.sqrt (1 / c) * ‖(1 : L)‖, ?_⟩
    intro v hv
    have hv' : c * v 0 * v 0 < 1 := calc
      c * v 0 * v 0 = g x v v := (bilinear_coord (g x) v v).symm
      _ = b x v v := (hb x v v).symm
      _ < 1 := hv
    have hv'' : (v 0) ^ 2 ≤ 1 / c := (le_div_iff₀ hc).2 (by nlinarith [hv'.le])
    calc
      ‖v‖ = ‖v 0 • (1 : L)‖ := congrArg norm (coord_smul_one v).symm
      _ = |v 0| * ‖(1 : L)‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.abs_le_sqrt hv'') (norm_nonneg _)
  · apply continuous_iff_continuousAt.2
    intro x
    let e := trivializationAt L E x
    have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt L E x
    let s (y : X) : E y := e.symm y (1 : L)
    have hs : ContinuousAt (fun y => TotalSpace.mk' L y (s y)) x := by
      apply (e.continuousOn_symm.comp
        (continuous_id.prodMk continuous_const).continuousOn ?_).continuousAt
        (e.open_baseSet.mem_nhds hx)
      intro y hy
      exact ⟨hy, Set.mem_univ _⟩
    have hcoeff : ContinuousAt (fun y => g y (s y) (s y)) x := hq.continuousAt.comp hs
    let p : L →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let m : L →L[ℝ] L →L[ℝ] ℝ := p.smulRight p
    apply (continuousAt_hom_bundle (RingHom.id ℝ) _).2
    have hm : ContinuousAt (fun y => g y (s y) (s y) • m) x :=
      hcoeff.smul continuousAt_const
    refine ⟨continuousAt_id, hm.congr ?_⟩
    filter_upwards [e.open_baseSet.mem_nhds hx] with y hy
    let A := ContinuousLinearMap.inCoordinates L E (L →L[ℝ] ℝ)
      (fun z => E z →L[ℝ] Bundle.Trivial X ℝ z) x y x y (b y)
    change (g y (s y) (s y)) • m = A
    have htr : y ∈ (trivializationAt ℝ (Bundle.Trivial X ℝ) x).baseSet := Set.mem_univ _
    have hA : A 1 1 = g y (s y) (s y) := by
      rw [show A 1 1 = (trivializationAt ℝ (Bundle.Trivial X ℝ) x).linearMapAt ℝ y
          (b y (s y) (s y)) from inCoordinates_apply_eq₂ hy hy htr]
      change (Bundle.Trivial.trivialization X ℝ).linearMapAt ℝ y (b y (s y) (s y)) = _
      rw [Bundle.Trivial.linearMapAt_trivialization, LinearMap.id_apply, hb]
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    rw [clm_coord A, hA]
    change g y (s y) (s y) * (v 0 * w 0) = _
    exact (mul_assoc _ _ _).symm

/-- The extended pseudometric induces the original topology; its paracompactness
    instance therefore applies to the original manifold. -/
theorem tangent_metric_paracompact : H1 := by
  intro X _ _ _ _ hg
  obtain ⟨g⟩ := continuous_metric_on_tangent X hg
  haveI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (Fin 1 → ℝ) X
  letI : RiemannianBundle (fun x : X => TangentSpace (modelWithCornersSelf ℝ (Fin 1 → ℝ)) x) :=
    ⟨g.toRiemannianMetric⟩
  haveI : IsContinuousRiemannianBundle (Fin 1 → ℝ)
      (fun x : X => TangentSpace (modelWithCornersSelf ℝ (Fin 1 → ℝ)) x) :=
    Bundle.instIsContinuousRiemannianBundle g
  letI : PseudoEMetricSpace X := PseudoEMetricSpace.ofRiemannianMetric
    (modelWithCornersSelf ℝ (Fin 1 → ℝ)) X
  exact Metric.instParacompactSpace

end TangentMetric

/-- The remaining case: no compatible C¹ atlas modeled on the coordinate line. -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X],
    (¬ ∃ c : ChartedSpace (Fin 1 → ℝ) X,
      letI := c; IsManifold (modelWithCornersSelf ℝ (Fin 1 → ℝ)) 1 X) →
    OMA.S_mo_149138.EveryVectorBundleHasContinuousInnerProduct X → ParacompactSpace X

theorem main : H1 → H2 → type_of% @OMA.S_mo_149138.main := by
  classical
  intro h1 h2 X _ _ metrics
  by_cases hc : ∃ c : ChartedSpace (Fin 1 → ℝ) X,
      letI := c; IsManifold (modelWithCornersSelf ℝ (Fin 1 → ℝ)) 1 X
  · obtain ⟨c, hs⟩ := hc
    letI : ChartedSpace (Fin 1 → ℝ) X := c
    haveI : IsManifold (modelWithCornersSelf ℝ (Fin 1 → ℝ)) 1 X := hs
    exact h1 X (metrics 1 (fun x : X => TangentSpace (modelWithCornersSelf ℝ (Fin 1 → ℝ)) x))
  · exact h2 X hc metrics

end OMA.R_mo_149138_R1
