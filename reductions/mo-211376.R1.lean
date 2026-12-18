import OMAStatements.S_mo_211376
import Mathlib

open OMA.S_mo_211376 Affine NormedSpace
open scoped RealInnerProductSpace

namespace OMA.R_mo_211376_R1

variable {n : ℕ} [NeZero n]

theorem closed_iff (s : Simplex ℝ (Space n) n) (x : Space n) :
    x ∈ s.closedInterior ↔ ∀ i, 0 ≤ s.signedInfDist i x := by
  have hx : x ∈ affineSpan ℝ (Set.range s.points) := by
    rw [s.span_eq_top (by simp [Space])]
    trivial
  obtain ⟨w, hw, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx
  rw [Simplex.affineCombination_mem_closedInterior_iff hw]
  simp_rw [s.signedInfDist_affineCombination _ hw]
  have hpos (i) : 0 < ‖s.points i -ᵥ (s.faceOpposite i).orthogonalProjectionSpan (s.points i)‖ := by
    simpa only [Simplex.height, Simplex.altitudeFoot, dist_eq_norm_vsub] using s.height_pos i
  constructor
  · intro h i
    exact mul_nonneg (h i).1 (hpos i).le
  · intro h
    have hw0 (i) := nonneg_of_mul_nonneg_left (h i) (hpos i)
    intro i
    exact ⟨hw0 i, hw ▸ Finset.single_le_sum (fun j _ ↦ hw0 j) (Finset.mem_univ i)⟩

open MeasureTheory Set Metric
open scoped ENNReal

/-- Every centered simplex is cut out by unit facet normals at its inradius. -/
private theorem facets (s : Simplex ℝ (Space n) n) (hc : s.incenter = 0) :
    ∃ u : Fin (n+1) → Space n, (∀ i, ‖u i‖ = 1) ∧
      ({x | ∃ i, s.inradius < inner ℝ (u i) x} : Set (Space n))ᶜ = s.closedInterior := by
  let u (i : Fin (n+1)) : Space n := -normalize (s.points i -ᵥ EuclideanGeometry.orthogonalProjection
    (affineSpan ℝ (s.points '' {i}ᶜ)) (s.points i))
  refine ⟨u, ?_, ?_⟩
  · intro i
    dsimp only [u]
    rw [norm_neg, norm_normalize_eq_one_iff]
    have hh := s.signedInfDist_apply_self i
    have hp := s.height_pos i
    rw [Simplex.height, Simplex.altitudeFoot, dist_eq_norm_vsub] at hp
    intro hz
    simp only [Simplex.signedInfDist, AffineSubspace.signedInfDist_def, signedDist_apply_apply,
      hz, NormedSpace.normalize_zero_eq_zero, inner_zero_left] at hh
    linarith
  · ext x
    rw [closed_iff]
    have offset (i) : s.signedInfDist i x = s.inradius - inner ℝ (u i) x := by
      have hh := s.signedInfDist_incenter i
      rw [hc] at hh
      rw [← hh]
      have diff : s.signedInfDist i x - s.signedInfDist i 0 = -inner ℝ (u i) x := by
        simp only [Simplex.signedInfDist, AffineSubspace.signedInfDist_def, signedDist_apply_apply,
          vsub_eq_sub, u, inner_neg_left, neg_neg, inner_sub_right, inner_zero_right]
        ring
      linarith
    change (¬ ∃ i, s.inradius < inner ℝ (u i) x) ↔ _
    simp [offset]

private theorem restrict_invariant (μ : Measure (Space n)) (hi : RotationInvariant μ) (R : ℝ) :
    RotationInvariant (μ.restrict (closedBall 0 R)) := by
  intro U hu
  have pre : U ⁻¹' closedBall 0 R = closedBall 0 R := by
    ext x
    simp only [mem_preimage, mem_closedBall, dist_zero_right, U.norm_map]
  have h := Measure.restrict_map (μ := μ) U.continuous.measurable
    (isClosed_closedBall (x := (0 : Space n)) (ε := R)).measurableSet
  rwa [pre, hi U hu, eq_comm] at h

/-- Finite invariant measures assign maximal mass to the union of congruent
open caps in the equiangular configuration. The offset is common to all caps. -/
def H1 : Prop := ∀ (d : ℕ) [NeZero d] (μ : Measure (Space d)) [IsFiniteMeasure μ],
  RotationInvariant μ → ∀ (a b : Fin (d+1) → Space d) (r : ℝ), 0 < r →
  (∀ i, ‖a i‖ = 1) → (∀ i j, i ≠ j → inner ℝ (a i) (a j) = -(1 / (d : ℝ))) →
  (∀ i, ‖b i‖ = 1) → μ {x | ∃ i, r < inner ℝ (b i) x} ≤ μ {x | ∃ i, r < inner ℝ (a i) x}

/-- A centered regular simplex admits the equiangular configuration of unit facet normals. -/
def H2 : Prop := ∀ (d : ℕ) [NeZero d] (s : Simplex ℝ (Space d) d), s.Equilateral →
  s.incenter = 0 → ∃ a : Fin (d+1) → Space d, (∀ i, ‖a i‖ = 1) ∧
    (∀ i j, i ≠ j → inner ℝ (a i) (a j) = -(1 / (d : ℝ))) ∧
    ({x | ∃ i, s.inradius < inner ℝ (a i) x} : Set (Space d))ᶜ = s.closedInterior

/-- Either one rotated copy suffices, or finitely many rotated copies of the
comparison simplex cover a centered ball enclosing the regular simplex. -/
def H3 : Prop := ∀ (d : ℕ) [NeZero d] (s t : Simplex ℝ (Space d) d),
  s.Equilateral → s.incenter = 0 → t.incenter = 0 → s.inradius = t.inradius →
  (∃ U : (Space d ≃ₗᵢ[ℝ] Space d), LinearMap.det U.toLinearEquiv.toLinearMap = 1 ∧ s.closedInterior ⊆ U ⁻¹' t.closedInterior) ∨
  ∃ (R : ℝ) (k : ℕ) (U : Fin k → (Space d ≃ₗᵢ[ℝ] Space d)), (∀ j, LinearMap.det (U j).toLinearEquiv.toLinearMap = 1) ∧
    s.closedInterior ⊆ closedBall 0 R ∧ closedBall 0 R ⊆ ⋃ j, U j ⁻¹' t.closedInterior

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_211376.main := by
  intro extremal normals cover d _ μ s t inv reg hs ht hr
  have mass (U : (Space d ≃ₗᵢ[ℝ] Space d)) (hu : LinearMap.det U.toLinearEquiv.toLinearMap = 1) :
      μ (U ⁻¹' t.closedInterior) = μ t.closedInterior := by
    rw [← Measure.map_apply U.continuous.measurable t.isClosed_closedInterior.measurableSet,
      inv U hu]
  rcases cover d s t reg hs ht hr with ⟨U, hu, sub⟩ | ⟨R, k, U, hu, hsR, coverR⟩
  · exact (measure_mono sub).trans_eq (mass U hu)
  by_cases hinf : μ t.closedInterior = ⊤
  · simp [hinf]
  have hR : μ (closedBall 0 R) < ⊤ := by
    apply lt_of_le_of_lt ((measure_mono coverR).trans (measure_iUnion_fintype_le μ _))
    exact ENNReal.sum_lt_top.mpr fun j _ ↦ (mass _ (hu j)) ▸ lt_top_iff_ne_top.mpr hinf
  let ν := μ.restrict (closedBall 0 R)
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hR⟩
  obtain ⟨a, ua, eq, ca⟩ := normals d s reg hs
  obtain ⟨b, ub, cb⟩ := facets t ht
  have ce := extremal d ν (restrict_invariant μ inv R) a b s.inradius s.inradius_pos ua eq ub
  rw [← hr] at cb
  have ma : MeasurableSet {x | ∃ i, s.inradius < inner ℝ (a i) x} := by
    rw [← MeasurableSet.compl_iff, ca]
    exact s.isClosed_closedInterior.measurableSet
  have mb : MeasurableSet {x | ∃ i, s.inradius < inner ℝ (b i) x} := by
    rw [← MeasurableSet.compl_iff, cb]
    exact t.isClosed_closedInterior.measurableSet
  have le : ν s.closedInterior ≤ ν t.closedInterior := by
    rw [← ca, ← cb, measure_compl ma (measure_ne_top _ _), measure_compl mb (measure_ne_top _ _)]
    exact tsub_le_tsub_left ce _
  change μ.restrict _ _ ≤ μ.restrict _ _ at le
  rw [Measure.restrict_apply s.isClosed_closedInterior.measurableSet,
    inter_eq_left.mpr hsR, Measure.restrict_apply t.isClosed_closedInterior.measurableSet] at le
  exact le.trans (measure_mono inter_subset_left)

end OMA.R_mo_211376_R1
