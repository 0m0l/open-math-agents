import OMAStatements.S_mo_323537

/-!
# A reduction to an invariant proper metric and a uniformly controlled section

* H1 replaces a locally compact metric with a bi-uniformly equivalent proper metric
  to which the small-displacement orbit hypothesis still applies.
* H2 produces a Euclidean coordinate, a compact origin fiber, and a family of
  isometries transporting that fiber. The relative isometries must approach the
  identity on the fiber uniformly when their Euclidean parameters approach one another.

The reconstruction below uses the equivariance to identify each fiber and the
relative-displacement estimate to prove uniform continuity in both directions.
-/

namespace OMA.R_mo_323537_R1

private theorem reconstruct (X : Type) [MetricSpace X] (h : ∃ (n : ℕ) (q : X → EuclideanSpace ℝ (Fin n))
    (s : EuclideanSpace ℝ (Fin n) → X ≃ᵢ X),
    UniformContinuous q ∧ IsCompact {x | q x = 0} ∧
      (∀ v x, q (s v x) = v + q x) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ v w, dist v w < δ →
        ∀ x, q x = 0 → dist x ((s v).symm (s w x)) < ε) :
    ∃ (n : ℕ) (K : Type) (_ : MetricSpace K) (_ : CompactSpace K),
      Nonempty (X ≃ᵤ EuclideanSpace ℝ (Fin n) × K) := by
  obtain ⟨n, q, s, hq, hK, heq, hmove⟩ := h
  let E := EuclideanSpace ℝ (Fin n)
  let K := {x : X // q x = 0}
  let compactK : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : E × K → X := fun p => s p.1 p.2
  have hF (p : E × K) : q (F p) = p.1 := by
    exact (heq p.1 p.2).trans (by rw [p.2.property, add_zero])
  have hzero (x : X) : q ((s (q x)).symm x) = 0 := by
    have hx := heq (q x) ((s (q x)).symm x)
    rw [IsometryEquiv.apply_symm_apply] at hx
    exact add_left_cancel (hx.symm.trans (add_zero (q x)).symm)
  let G : X → E × K := fun x => (q x, ⟨(s (q x)).symm x, hzero x⟩)
  let e : E × K ≃ X :=
    { toFun := F
      invFun := G
      left_inv := by
        intro p
        apply Prod.ext
        · exact hF p
        · apply Subtype.ext
          change (s (q (F p))).symm (F p) = p.2.val
          rw [hF p]
          exact (s p.1).symm_apply_apply p.2.val
      right_inv := fun x => (s (q x)).apply_symm_apply x }
  have hd (p r : E × K) :
      dist (F p) (F r) = dist p.2.val ((s p.1).symm (s r.1 r.2.val)) := by
    have hx := (s p.1).symm.isometry.dist_eq (F p) (F r)
    simpa only [F, IsometryEquiv.symm_apply_apply] using hx.symm
  have hFu : UniformContinuous F := by
    refine Metric.uniformContinuous_iff.mpr ?_
    intro ε hε
    obtain ⟨δ, hδ, hδmove⟩ := hmove (ε / 2) (by positivity)
    refine ⟨min δ (ε / 2), lt_min hδ (by positivity), ?_⟩
    intro p r hpr
    rw [Prod.dist_eq, max_lt_iff] at hpr
    have hv := hpr.1.trans_le (min_le_left _ _)
    have hz : dist p.2.val r.2.val < ε / 2 := hpr.2.trans_le (min_le_right _ _)
    have hm := hδmove p.1 r.1 hv r.2.val r.2.property
    rw [hd p r]
    linarith [dist_triangle p.2.val r.2.val ((s p.1).symm (s r.1 r.2.val))]
  have hGu : UniformContinuous G := by
    refine Metric.uniformContinuous_iff.mpr ?_
    intro ε hε
    obtain ⟨δ, hδ, hδmove⟩ := hmove (ε / 2) (by positivity)
    obtain ⟨η, hη, hηq⟩ := Metric.uniformContinuous_iff.mp hq
      (min δ ε) (lt_min hδ hε)
    refine ⟨min η (ε / 2), lt_min hη (by positivity), ?_⟩
    intro x y hxy
    have hv := hηq (hxy.trans_le (min_le_left _ _))
    have hm := hδmove (G x).1 (G y).1 (hv.trans_le (min_le_left _ _))
      (G y).2.val (G y).2.property
    have hxy' : dist (F (G x)) (F (G y)) < ε / 2 := by
      change dist (e (e.symm x)) (e (e.symm y)) < ε / 2
      simpa only [Equiv.apply_symm_apply] using hxy.trans_le (min_le_right _ _)
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨hv.trans_le (min_le_right _ _), ?_⟩
    change dist (G x).2.val (G y).2.val < ε
    rw [hd] at hxy'
    linarith [dist_triangle_right (G x).2.val (G y).2.val
      ((s (G x).1).symm (s (G y).1 (G y).2.val))]
  let ue : E × K ≃ᵤ X :=
    { toEquiv := e, uniformContinuous_toFun := hFu, uniformContinuous_invFun := hGu }
  exact ⟨n, K, inferInstance, inferInstance, ⟨ue.symm⟩⟩

/-- Properization preserving the uniformity and small-displacement orbits. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] [LocallyCompactSpace X],
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ x y : X,
      ∃ f ∈ Subgroup.closure {f : X ≃ᵢ X | ∀ z, dist z (f z) < ε}, dist (f x) y < δ) →
    ∃ (Y : Type) (_ : MetricSpace Y), ProperSpace Y ∧
      (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ x y : Y,
        ∃ f ∈ Subgroup.closure {f : Y ≃ᵢ Y | ∀ z, dist z (f z) < ε}, dist (f x) y < δ) ∧
      Nonempty (X ≃ᵤ Y)

/-- Uniform sections for proper isometry actions with arbitrarily small dense-orbit
generators. -/
def H2 : Prop :=
  ∀ (X : Type) [MetricSpace X] [ProperSpace X],
    (∀ ε δ : ℝ, 0 < ε → 0 < δ → ∀ x y : X,
      ∃ f ∈ Subgroup.closure {f : X ≃ᵢ X | ∀ z, dist z (f z) < ε}, dist (f x) y < δ) →
    ∃ (n : ℕ) (q : X → EuclideanSpace ℝ (Fin n))
      (s : EuclideanSpace ℝ (Fin n) → X ≃ᵢ X),
      UniformContinuous q ∧ IsCompact {x | q x = 0} ∧
        (∀ v x, q (s v x) = v + q x) ∧
        ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ v w, dist v w < δ →
          ∀ x, q x = 0 → dist x ((s v).symm (s w x)) < ε

theorem main : H1 → H2 → type_of% @OMA.S_mo_323537.main := by
  intro h1 h2 X _ _ h
  obtain ⟨Y, metric, proper, hy, ⟨e⟩⟩ := h1 X h
  let metricY : MetricSpace Y := metric
  let properY : ProperSpace Y := proper
  obtain ⟨n, K, metricK, compactK, ⟨f⟩⟩ := reconstruct Y (h2 Y hy)
  exact ⟨n, K, metricK, compactK, ⟨e.trans f⟩⟩

end OMA.R_mo_323537_R1