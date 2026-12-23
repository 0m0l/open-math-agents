import OMAReductions.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R1
import Mathlib

/-!
# Two-Cap Score Reduction for `MovingSofa.ambidextrousSofaConstant_eq_romiksSofa_area.R1.H1`

Reduces the single remaining open frontier leaf `R1.H1` (every compact ambidextrous sofa has area
at most `1 + 4 * RomiksSofa.Y ^ 2 + Real.arctan RomiksSofa.Y`) to two pure static convex-cap
score bounds stated directly over Mathlib and `MovingSofa.RomiksSofa.Y`:

* `H1` (full quarter-turn `α = π/2`): every compact convex downward cap `U ⊆ ℝ × [0, 1]`
  satisfies exterior roof integral minus middle-half swept-niche integral `≤ M / 2`.
* `H2` (partial turn `α ∈ (π/4, π/2)`): every compact convex downward cap `U ⊆ ℝ × [0, 1]`
  and proper terminal angle `α ∈ (π/4, π/2)` satisfies exterior roof integral minus
  middle-half partial-barrier integral `≤ M / 2`.

This eliminates all motion topology (`E(2)` angle lift, reflection symmetry, compactness,
rigid normalization), wrong-way `-π/4` and small-turn `≤ π/4` exclusions (`area ≤ √2 < M`),
effective-angle extraction, hull-cap construction, four-wall envelope containment, and
Fubini/Lebesgue measure-theoretic area reduction — with **zero** dependency on Jineon Baek's
ordinary moving sofa theorem (`MovingSofaOptimality`) or the 405-file variational analysis.

-- Source: Adapted from https://github.com/vltanh/lean4-ambidextrous-sofa (commit 5e90d029cab30151441a5794db31423bc277aad8)
-- Author: The-Anh Vu-Le (vltanh), Apache License 2.0 (Palomar PALOMAR-2026-10-13-000003).
-- Flattened modules (22): Geometry.{Plane,Motions,RigidMotion,Caps,CapGeometry,Support,
--   HullCompact,Reflection,Hallway,Barriers,AngularDomain,BarrierAnalysis,MotionReduction},
--   Measure.{RigidInvariance,Fibers,StripBounds,Partition,CapScore,CapAssembly},
--   Algebra.Deficit, Topology.RegularClosed, ExactConstant, plus the upper-bound coordinate
--   bridge and angle lift from FormalConjectures/Bridge.lean (excluding boundedness, which
--   R1.H1 already supplies via `IsCompact S`, and excluding Romik's sofa lower bound, already
--   proved in R1.H2).
-- Minor adjustments: namespace scoped under `OMA.R_...`, internal helper defs/lemmas marked
--   `private` so `H1`/`H2` are pure Mathlib + `MovingSofa.RomiksSofa.Y`, `sqrt_two_lt_M` proved
--   directly via `Real.hasDerivAt_arctan`.
-/

namespace OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R1_H1_R2

noncomputable section


-- === [1/22] AmbidextrousSofa.Geometry.Plane ===
section Mod0
/-
# Coordinate plane and the two unit corridors

The plane is represented by a pair of real coordinates, with its product
topology and product Lebesgue measure. The product norm is not the Euclidean
norm. Rotations are therefore defined by their coordinate formula.

The lower corridor is the union of the incoming horizontal arm and the
downward outgoing arm. The upper corridor is its reflection in `y = 1 / 2`.
-/


namespace AmbidextrousSofa

private abbrev Plane := ℝ × ℝ

/-- Counterclockwise rotation in Euclidean coordinates. -/
private def rotate (θ : ℝ) (p : Plane) : Plane :=
  (Real.cos θ * p.1 - Real.sin θ * p.2,
    Real.sin θ * p.1 + Real.cos θ * p.2)

/-- A proper rigid placement: rotate, then translate. -/
private def rigidMap (θ : ℝ) (v p : Plane) : Plane := rotate θ p + v

@[simp]
private theorem rotate_zero (p : Plane) : rotate 0 p = p := by simp [rotate]

@[simp]
private theorem rigidMap_zero_zero (p : Plane) : rigidMap 0 0 p = p := by simp [rigidMap]

/-- Reflection in the center line of the incoming strip. -/
private def reflect (p : Plane) : Plane := (p.1, 1 - p.2)

@[simp]
private theorem reflect_reflect (p : Plane) : reflect (reflect p) = p := by simp [reflect]

private def unitStrip : Set Plane := {p | 0 ≤ p.2 ∧ p.2 ≤ 1}

private def incomingArm : Set Plane := {p | p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}

private def lowerOutgoingArm : Set Plane := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 ≤ 1}

private def upperOutgoingArm : Set Plane := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2}

private def lowerHall : Set Plane := incomingArm ∪ lowerOutgoingArm

private def upperHall : Set Plane := incomingArm ∪ upperOutgoingArm

@[simp]
private theorem reflect_mem_unitStrip (p : Plane) : reflect p ∈ unitStrip ↔ p ∈ unitStrip := by
  simp [reflect, unitStrip, and_comm]

@[simp]
private theorem reflect_mem_incomingArm (p : Plane) : reflect p ∈ incomingArm ↔ p ∈ incomingArm := by
  simp [reflect, incomingArm, and_comm]

@[simp]
private theorem reflect_mem_lowerOutgoingArm (p : Plane) :
    reflect p ∈ lowerOutgoingArm ↔ p ∈ upperOutgoingArm := by
  simp [reflect, lowerOutgoingArm, upperOutgoingArm]

/-- The upper hall really is the reflection of the lower hall. -/
private theorem reflect_mem_lowerHall (p : Plane) : reflect p ∈ lowerHall ↔ p ∈ upperHall := by
  simp [lowerHall, upperHall]

/-- Sine and cosine are positive on `(0, π / 2)`. -/
private theorem sin_cos_pos_of_mem_quarter {t : ℝ} (ht : t ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < Real.sin t ∧ 0 < Real.cos t :=
  ⟨Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2, Real.pi_pos]),
    Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩⟩

end AmbidextrousSofa
end Mod0

-- === [2/22] AmbidextrousSofa.Geometry.Motions ===
section Mod1
/-
# The original two-passage domain

Paths use continuous real angle lifts and continuous translations on `[0, 1]`.
Their two translations and their terminal rotations are independent. There is
no monotonicity, contact-chart, symmetry, or full-turn assumption.

Common incoming orientation means equality of the initial rotation maps, so
angle lifts differing by a full period are permitted. Relating this coordinate
presentation to arbitrary continuous paths in the group of proper Euclidean
isometries is an explicit later obligation in the roadmap.
-/


namespace AmbidextrousSofa

/-- Time is only constrained on this compact interval. -/
private def motionInterval : Set ℝ := Set.Icc 0 1

/-- A continuous path of coordinate rigid placements. -/
private structure RigidMotionPath where
  angle : ℝ → ℝ
  shift : ℝ → Plane
  continuous_angle : ContinuousOn angle motionInterval
  continuous_shift : ContinuousOn shift motionInterval

private def RigidMotionPath.placement (path : RigidMotionPath) (t : ℝ) : Plane → Plane :=
  rigidMap (path.angle t) (path.shift t)

/-- A whole-body corridor passage, with incoming and outgoing endpoint conditions. -/
private structure Passage (S hall incoming outgoing : Set Plane) (path : RigidMotionPath) : Prop where
  inside : ∀ t ∈ motionInterval, path.placement t '' S ⊆ hall
  start : path.placement 0 '' S ⊆ incoming
  finish : path.placement 1 '' S ⊆ outgoing

/-- Equality of rotations, without requiring identical real angle lifts. -/
private def SameInitialOrientation (lower upper : RigidMotionPath) : Prop :=
  rotate (lower.angle 0) = rotate (upper.angle 0)

/-- The original compact connected two-motion domain in coordinate form. -/
private structure IsAmbidextrous (S : Set Plane) : Prop where
  nonempty : S.Nonempty
  isCompact : IsCompact S
  isConnected : IsConnected S
  passages : ∃ lower upper : RigidMotionPath,
    SameInitialOrientation lower upper ∧
      Passage S lowerHall incomingArm lowerOutgoingArm lower ∧
      Passage S upperHall incomingArm upperOutgoingArm upper

end AmbidextrousSofa
end Mod1

-- === [3/22] AmbidextrousSofa.Geometry.RigidMotion ===
section Mod2
/-
# Rigid changes of body coordinates

The coordinate plane has the product norm, so the rotations below are handled
as explicit linear homeomorphisms. No assertion that they are isometries for
that norm is used. Rebasing a motion subtracts its initial real angle lift;
the common incoming orientation is needed only as equality of rotation maps.
-/


open Set

namespace AmbidextrousSofa

private theorem rotate_rotate (θ φ : ℝ) (p : Plane) : rotate θ (rotate φ p) = rotate (θ + φ) p := by
  apply Prod.ext <;> simp only [rotate, Real.cos_add, Real.sin_add] <;> ring

private theorem rotate_add_vector (θ : ℝ) (p q : Plane) :
    rotate θ (p + q) = rotate θ p + rotate θ q := by
  apply Prod.ext <;> simp only [rotate, Prod.fst_add, Prod.snd_add] <;> ring

private theorem rotate_sub_vector (θ : ℝ) (p q : Plane) :
    rotate θ (p - q) = rotate θ p - rotate θ q := by
  apply Prod.ext <;> simp only [rotate, Prod.fst_sub, Prod.snd_sub] <;> ring

private theorem continuous_rigidMap (θ : ℝ) (v : Plane) : Continuous (rigidMap θ v) := by
  unfold rigidMap rotate; fun_prop

/-- A coordinate rotation as a linear map, with a fixed two-vector basis. -/
private def rotationLinearMap (θ : ℝ) : Plane →ₗ[ℝ] Plane :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
    !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

@[simp]
private theorem coe_rotationLinearMap (θ : ℝ) : (rotationLinearMap θ : Plane → Plane) = rotate θ :=
  funext fun p => by simp [rotationLinearMap, Matrix.toLin_finTwoProd_apply, rotate, sub_eq_add_neg]

/-- The determinant calculation does not depend on the product norm. -/
@[simp]
private theorem det_rotationLinearMap (θ : ℝ) : LinearMap.det (rotationLinearMap θ) = 1 := by
  simp [rotationLinearMap, Matrix.det_fin_two_of, ← sq]

/-- Express an old path in body coordinates obtained by a fixed rigid map. -/
private def RigidMotionPath.rebase (path : RigidMotionPath) (β : ℝ) (v : Plane) :
    RigidMotionPath where
  angle := fun t => path.angle t - β
  shift := fun t => path.shift t - rotate (path.angle t - β) v
  continuous_angle := path.continuous_angle.sub continuousOn_const
  continuous_shift := by
    have ha := path.continuous_angle
    have hs := path.continuous_shift
    unfold rotate
    fun_prop

@[simp]
private theorem RigidMotionPath.rebase_angle_zero (path : RigidMotionPath) (v : Plane) :
    (path.rebase (path.angle 0) v).angle 0 = 0 := by
  simp [RigidMotionPath.rebase]

/-- The rebased path places the transformed body at the same physical points. -/
private theorem RigidMotionPath.rebase_placement (path : RigidMotionPath)
    (β : ℝ) (v : Plane) (t : ℝ) (p : Plane) :
    (path.rebase β v).placement t (rigidMap β v p) = path.placement t p := by
  simp only [RigidMotionPath.rebase, RigidMotionPath.placement, rigidMap,
    rotate_add_vector, rotate_rotate, sub_add_cancel]
  abel

private theorem Passage.rebase {S hall incoming outgoing : Set Plane} {path : RigidMotionPath}
    (h : Passage S hall incoming outgoing path) (β : ℝ) (v : Plane) :
    Passage (rigidMap β v '' S) hall incoming outgoing (path.rebase β v) := by
  have e (t : ℝ) :
      (path.rebase β v).placement t '' (rigidMap β v '' S) = path.placement t '' S := by
    rw [Set.image_image]
    exact Set.image_congr fun p _ => path.rebase_placement β v t p
  exact ⟨fun t ht => by rw [e t]; exact h.inside t ht, by rw [e 0]; exact h.start, by rw [e 1]; exact h.finish⟩

/-- A shared incoming placement puts the actual body in the unit strip.
The two original translations remain independent after the change of body
coordinates, and both new real angle lifts start at zero. -/
private theorem IsAmbidextrous.exists_normalized_passages {S : Set Plane}
    (hS : IsAmbidextrous S) :
    ∃ (θ : ℝ) (v : Plane) (lower upper : RigidMotionPath),
      let T := rigidMap θ v '' S
      IsAmbidextrous T ∧ T ⊆ unitStrip ∧
        lower.angle 0 = 0 ∧ upper.angle 0 = 0 ∧
        Passage T lowerHall incomingArm lowerOutgoingArm lower ∧
        Passage T upperHall incomingArm upperOutgoingArm upper := by
  obtain ⟨lower, upper, horient, hlower, hupper⟩ := hS.passages
  have hrot : rigidMap (lower.angle 0) = rigidMap (upper.angle 0) := by
    unfold rigidMap; rw [horient]
  have hl := hlower.rebase (lower.angle 0) (lower.shift 0)
  have hu := hupper.rebase (upper.angle 0) (lower.shift 0)
  rw [← hrot] at hu
  refine ⟨lower.angle 0, lower.shift 0, _, _, ⟨hS.nonempty.image _,
    hS.isCompact.image (continuous_rigidMap _ _),
    hS.isConnected.image _ (continuous_rigidMap _ _).continuousOn, _, _, ?_, hl, hu⟩,
    fun _ hp => (hlower.start hp).2, lower.rebase_angle_zero _, upper.rebase_angle_zero _, hl, hu⟩
  simp [SameInitialOrientation]

end AmbidextrousSofa
end Mod2

-- === [4/22] AmbidextrousSofa.Geometry.Caps ===
section Mod3
/-
# Actual convex hulls and downward caps

`IsDownwardCap` describes the broad scalar domain: nonempty compact convex
sets in the unit strip, closed downward to the baseline. It permits subunit
height, zero width, asymmetry, and nonsmooth boundary.

`upperCap` fills vertically down from a set. The lemmas below establish its
elementary containment, projection, and fixed-point properties. Compactness,
convexity, support functions, and integral scores for hull-derived caps remain
separate formalization tasks.
-/

namespace AmbidextrousSofa

/-- The actual convex hull of the original physical set. -/
private def actualHull (S : Set Plane) : Set Plane := convexHull ℝ S

/-- Horizontal projection as a set, without assuming a nondegenerate interval. -/
private def horizontalProjection (S : Set Plane) : Set ℝ := Prod.fst '' S

/-- Downward closure to the baseline. Points below the baseline are discarded. -/
private def upperCap (K : Set Plane) : Set Plane :=
  {p | 0 ≤ p.2 ∧ ∃ y : ℝ, p.2 ≤ y ∧ (p.1, y) ∈ K}

/-- The intrinsic cap domain, with height at most one rather than exactly one. -/
private structure IsDownwardCap (U : Set Plane) : Prop where
  nonempty : U.Nonempty
  isCompact : IsCompact U
  convex : Convex ℝ U
  inStrip : U ⊆ unitStrip
  downward : ∀ p ∈ U, ∀ y : ℝ, 0 ≤ y → y ≤ p.2 → (p.1, y) ∈ U

private theorem subset_actualHull (S : Set Plane) : S ⊆ actualHull S := subset_convexHull ℝ S

private theorem convex_actualHull (S : Set Plane) : Convex ℝ (actualHull S) := convex_convexHull ℝ S

/-- Every upper cap is closed downward within the nonnegative half-plane. -/
private theorem upperCap_downward {K : Set Plane} {p : Plane} (hp : p ∈ upperCap K)
    {y : ℝ} (hy0 : 0 ≤ y) (hyp : y ≤ p.2) : (p.1, y) ∈ upperCap K :=
  ⟨hy0, hp.2.imp fun _ h => ⟨hyp.trans h.1, h.2⟩⟩

/-- A set above the baseline is contained in its own upper cap. -/
private theorem subset_upperCap {K : Set Plane} (hK : ∀ p ∈ K, 0 ≤ p.2) : K ⊆ upperCap K :=
  fun p hp => ⟨hK p hp, p.2, le_rfl, hp⟩

/-- Vertical downward filling preserves the exact horizontal projection. -/
private theorem horizontalProjection_upperCap {K : Set Plane} (hK : ∀ p ∈ K, 0 ≤ p.2) :
    horizontalProjection (upperCap K) = horizontalProjection K :=
  Set.Subset.antisymm (fun _ ⟨_, ⟨_, _, _, hy⟩, hpx⟩ => ⟨_, hy, hpx⟩)
    (Set.image_mono (subset_upperCap hK))

/-- The baseline point under any cap point remains in the cap. -/
private theorem IsDownwardCap.baseline_mem {U : Set Plane} (hU : IsDownwardCap U)
    {p : Plane} (hp : p ∈ U) : (p.1, 0) ∈ U :=
  hU.downward p hp 0 le_rfl (hU.inStrip hp).1

end AmbidextrousSofa
end Mod3

-- === [5/22] AmbidextrousSofa.Geometry.CapGeometry ===
section Mod4
/-
# Compact caps, exact vertical fibers, and roofs

The cap construction is carried out on actual sets. Compactness of downward
filling follows from a continuous image of the original compact set times
`[0, 1]`. No smoothness, positive width, or height-one hypothesis is used.

The roof is extended by zero outside its exact horizontal projection. This
extension is upper semicontinuous for a compact set above the baseline. For
an intrinsic downward cap, its fibers are exactly the intervals from zero to
the roof, and convexity makes the roof concave on its projection.
-/


open Set

namespace AmbidextrousSofa

private theorem actualHull_subset_unitStrip {S : Set Plane} (hS : S ⊆ unitStrip) :
    actualHull S ⊆ unitStrip :=
  convexHull_min hS ((convex_Icc (0 : ℝ) 1).linear_preimage (LinearMap.snd ℝ ℝ ℝ))

private theorem actualHull_nonempty {S : Set Plane} (hS : S.Nonempty) :
    (actualHull S).Nonempty :=
  hS.mono (subset_actualHull S)

/-- Compactness is proved for the actual downward-filled set. -/
private theorem isCompact_upperCap {K : Set Plane} (hK : IsCompact K)
    (hK0 : ∀ p ∈ K, 0 ≤ p.2) : IsCompact (upperCap K) := by
  -- downward filling is parametrized by vertical contraction to the baseline
  have h : upperCap K = (fun z : Plane × ℝ => (z.1.1, z.2 * z.1.2)) '' (K ×ˢ Icc (0 : ℝ) 1) := by
    refine Subset.antisymm ?_ ?_
    · rintro p ⟨hp0, y, hpy, hy⟩
      exact ⟨((p.1, y), p.2 / y), ⟨hy, div_nonneg hp0 (hp0.trans hpy),
        div_le_one_of_le₀ hpy (hp0.trans hpy)⟩,
        Prod.ext rfl (div_mul_cancel_of_imp fun h => le_antisymm (h ▸ hpy) hp0)⟩
    · rintro _ ⟨⟨q, t⟩, ⟨hq, ht⟩, rfl⟩
      exact ⟨mul_nonneg ht.1 (hK0 q hq), q.2, mul_le_of_le_one_left (hK0 q hq) ht.2, hq⟩
  rw [h]
  exact (hK.prod isCompact_Icc).image (by fun_prop)

/-- Every nonempty compact convex hull in the strip produces an intrinsic cap. -/
private theorem isDownwardCap_upperCap {K : Set Plane} (hne : K.Nonempty)
    (hcompact : IsCompact K) (hconvex : Convex ℝ K) (hstrip : K ⊆ unitStrip) :
    IsDownwardCap (upperCap K) where
  nonempty := hne.mono (subset_upperCap (fun _ hp => (hstrip hp).1))
  isCompact := isCompact_upperCap hcompact (fun _ hp => (hstrip hp).1)
  convex := by
    rintro p ⟨hp0, yp, hpyp, hyp⟩ q ⟨hq0, yq, hqyq, hyq⟩ a b ha hb hab
    exact ⟨add_nonneg (mul_nonneg ha hp0) (mul_nonneg hb hq0), a * yp + b * yq,
      add_le_add (mul_le_mul_of_nonneg_left hpyp ha) (mul_le_mul_of_nonneg_left hqyq hb),
      by simpa [smul_eq_mul] using hconvex hyp hyq ha hb hab⟩
  inStrip := fun _ ⟨hp0, _, hpy, hy⟩ => ⟨hp0, hpy.trans (hstrip hy).2⟩
  downward := fun _ hp _ hy0 hyp => upperCap_downward hp hy0 hyp

private theorem isCompact_horizontalProjection {K : Set Plane} (hK : IsCompact K) :
    IsCompact (horizontalProjection K) :=
  hK.image continuous_fst

private theorem convex_horizontalProjection {K : Set Plane} (hK : Convex ℝ K) :
    Convex ℝ (horizontalProjection K) := by
  rintro x ⟨p, hp, rfl⟩ y ⟨q, hq, rfl⟩ a b ha hb hab
  exact ⟨a • p + b • q, hK hp hq ha hb hab, rfl⟩

private def horizontalLeft (K : Set Plane) : ℝ := sInf (horizontalProjection K)

private def horizontalRight (K : Set Plane) : ℝ := sSup (horizontalProjection K)

/-- A compact connected set has its exact horizontal projection interval. -/
private theorem horizontalProjection_eq_Icc_of_isConnected {S : Set Plane}
    (hcompact : IsCompact S) (hconnected : IsConnected S) :
    horizontalProjection S = Icc (horizontalLeft S) (horizontalRight S) :=
  eq_Icc_of_connected_compact (hconnected.image Prod.fst continuous_fst.continuousOn)
    (isCompact_horizontalProjection hcompact)

/-- A cap has its exact horizontal projection interval. -/
private theorem IsDownwardCap.horizontalProjection_eq_Icc {U : Set Plane} (hU : IsDownwardCap U) :
    horizontalProjection U = Icc (horizontalLeft U) (horizontalRight U) :=
  horizontalProjection_eq_Icc_of_isConnected hU.isCompact (hU.convex.isConnected hU.nonempty)

private theorem horizontalLeft_mem {K : Set Plane} (hne : K.Nonempty) (hK : IsCompact K) :
    horizontalLeft K ∈ horizontalProjection K :=
  (isCompact_horizontalProjection hK).sInf_mem (hne.image Prod.fst)

private theorem horizontalRight_mem {K : Set Plane} (hne : K.Nonempty) (hK : IsCompact K) :
    horizontalRight K ∈ horizontalProjection K :=
  (isCompact_horizontalProjection hK).sSup_mem (hne.image Prod.fst)

private theorem horizontalLeft_le_horizontalRight {K : Set Plane} (hne : K.Nonempty)
    (hK : IsCompact K) : horizontalLeft K ≤ horizontalRight K :=
  le_csSup (isCompact_horizontalProjection hK).bddAbove (horizontalLeft_mem hne hK)

/-- The exact vertical fiber, including any endpoint points. -/
private def verticalFiber (K : Set Plane) (x : ℝ) : Set ℝ := {y | (x, y) ∈ K}

private theorem verticalFiber_nonempty_iff {K : Set Plane} {x : ℝ} :
    (verticalFiber K x).Nonempty ↔ x ∈ horizontalProjection K :=
  ⟨fun ⟨y, hy⟩ => ⟨(x, y), hy, rfl⟩, by rintro ⟨p, hp, rfl⟩; exact ⟨p.2, hp⟩⟩

private theorem isCompact_verticalFiber {K : Set Plane} (hK : IsCompact K) (x : ℝ) :
    IsCompact (verticalFiber K x) := by
  convert (hK.inter_right (isClosed_eq continuous_fst continuous_const)).image continuous_snd
  ext y
  exact ⟨fun hy => ⟨(x, y), ⟨hy, rfl⟩, rfl⟩, by rintro ⟨p, ⟨hp, rfl⟩, rfl⟩; exact hp⟩

/-- The attained fiber maximum, extended by zero off the horizontal projection. -/
private def capRoof (K : Set Plane) (x : ℝ) : ℝ := by
  classical
  exact if x ∈ horizontalProjection K then sSup (verticalFiber K x) else 0

private theorem capRoof_eq_zero_of_not_mem {K : Set Plane} {x : ℝ}
    (hx : x ∉ horizontalProjection K) : capRoof K x = 0 := by
  simp only [capRoof, hx, ↓reduceIte]

/-- Two sets with the same vertical fiber over two abscissas have the same roof there. -/
private theorem capRoof_eq_of_verticalFiber_eq {K L : Set Plane} {x y : ℝ}
    (h : verticalFiber K x = verticalFiber L y) : capRoof K x = capRoof L y := by
  rw [capRoof, capRoof, ← verticalFiber_nonempty_iff, ← verticalFiber_nonempty_iff, h]

/-- The roof is a point of the original compact fiber, rather than a limiting proxy. -/
private theorem capRoof_mem {K : Set Plane} (hK : IsCompact K) {x : ℝ}
    (hx : x ∈ horizontalProjection K) : (x, capRoof K x) ∈ K := by
  simpa only [capRoof, hx, ↓reduceIte, verticalFiber, Set.mem_ofPred_eq] using
    (isCompact_verticalFiber hK x).sSup_mem (verticalFiber_nonempty_iff.mpr hx)

private theorem le_capRoof {K : Set Plane} (hK : IsCompact K) {x y : ℝ}
    (hxy : (x, y) ∈ K) : y ≤ capRoof K x := by
  simpa only [capRoof, show x ∈ horizontalProjection K from ⟨(x, y), hxy, rfl⟩, ↓reduceIte] using
    le_csSup (isCompact_verticalFiber hK x).bddAbove hxy

private theorem capRoof_nonneg {K : Set Plane} (hK : IsCompact K)
    (hK0 : ∀ p ∈ K, 0 ≤ p.2) (x : ℝ) : 0 ≤ capRoof K x := by
  by_cases hx : x ∈ horizontalProjection K
  exacts [hK0 _ (capRoof_mem hK hx), (capRoof_eq_zero_of_not_mem hx).ge]

private theorem capRoof_le_one {K : Set Plane} (hK : IsCompact K) (hstrip : K ⊆ unitStrip)
    (x : ℝ) : capRoof K x ≤ 1 := by
  by_cases hx : x ∈ horizontalProjection K
  exacts [(hstrip (capRoof_mem hK hx)).2, (capRoof_eq_zero_of_not_mem hx).trans_le zero_le_one]

/-- The original vertical fibers of a cap are exactly the closed roof intervals. -/
private theorem IsDownwardCap.verticalFiber_eq_Icc {U : Set Plane} (hU : IsDownwardCap U)
    {x : ℝ} (hx : x ∈ horizontalProjection U) :
    verticalFiber U x = Icc 0 (capRoof U x) :=
  Set.ext fun y => ⟨fun hy => ⟨(hU.inStrip hy).1, le_capRoof hU.isCompact hy⟩,
    fun ⟨hy0, hyroof⟩ => hU.downward _ (capRoof_mem hU.isCompact hx) y hy0 hyroof⟩

/-- Convexity of the actual cap gives concavity of its attained roof. -/
private theorem IsDownwardCap.concaveOn_capRoof {U : Set Plane} (hU : IsDownwardCap U) :
    ConcaveOn ℝ (horizontalProjection U) (capRoof U) := by
  refine ⟨convex_horizontalProjection hU.convex, fun x hx y hy a b ha hb hab =>
    le_capRoof hU.isCompact ?_⟩
  simpa [smul_eq_mul] using hU.convex (capRoof_mem hU.isCompact hx) (capRoof_mem hU.isCompact hy)
    ha hb hab

/-- Both the projection and the roof are needed when zero-height fibers occur. -/
private theorem IsDownwardCap.mem_iff_projection_and_roof {U : Set Plane}
    (hU : IsDownwardCap U) (p : Plane) :
    p ∈ U ↔ p.1 ∈ horizontalProjection U ∧ 0 ≤ p.2 ∧ p.2 ≤ capRoof U p.1 :=
  ⟨fun hp => ⟨⟨p, hp, rfl⟩, (hU.inStrip hp).1, le_capRoof hU.isCompact hp⟩,
    fun ⟨hx, hy0, hyroof⟩ => hU.downward _ (capRoof_mem hU.isCompact hx) p.2 hy0 hyroof⟩

/-- This set equality retains all baseline and boundary points. -/
private theorem IsDownwardCap.eq_of_projection_eq_of_capRoof_eq {U V : Set Plane}
    (hU : IsDownwardCap U) (hV : IsDownwardCap V)
    (hprojection : horizontalProjection U = horizontalProjection V)
    (hroof : capRoof U = capRoof V) : U = V := by
  ext p
  rw [hU.mem_iff_projection_and_roof, hV.mem_iff_projection_and_roof, hprojection, hroof]

/-- Downward filling preserves the actual attained roof at every abscissa. -/
private theorem capRoof_upperCap {K : Set Plane} (hK : IsCompact K)
    (hK0 : ∀ p ∈ K, 0 ≤ p.2) (x : ℝ) : capRoof (upperCap K) x = capRoof K x := by
  have hcompact := isCompact_upperCap hK hK0
  by_cases hx : x ∈ horizontalProjection K
  · obtain ⟨_, y, hroofy, hy⟩ :=
      capRoof_mem hcompact (by rwa [horizontalProjection_upperCap hK0] : x ∈ _)
    exact le_antisymm (hroofy.trans (le_capRoof hK hy))
      (le_capRoof hcompact (subset_upperCap hK0 (capRoof_mem hK hx)))
  · rw [capRoof_eq_zero_of_not_mem hx,
      capRoof_eq_zero_of_not_mem (by rwa [horizontalProjection_upperCap hK0])]

/-- Zero extension is upper semicontinuous even at projection endpoints. -/
private theorem upperSemicontinuous_capRoof {K : Set Plane} (hK : IsCompact K)
    (hK0 : ∀ p ∈ K, 0 ≤ p.2) : UpperSemicontinuous (capRoof K) := by
  refine upperSemicontinuous_iff_isClosed_preimage.mpr fun c => ?_
  by_cases hc : c ≤ 0
  · convert isClosed_univ
    exact eq_univ_of_forall fun x => hc.trans (capRoof_nonneg hK hK0 x)
  -- positive superlevels of the roof are projections of actual closed cap slices
  convert (isCompact_horizontalProjection
    (hK.inter_right (isClosed_le continuous_const continuous_snd))).isClosed
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have hxK : x ∈ horizontalProjection K := by
      by_contra h
      exact hc (capRoof_eq_zero_of_not_mem h ▸ hx)
    exact ⟨_, ⟨capRoof_mem hK hxK, hx⟩, rfl⟩
  · rintro _ ⟨p, ⟨hp, hcp⟩, rfl⟩
    exact hcp.trans (le_capRoof hK hp)

private theorem measurable_capRoof {K : Set Plane} (hK : IsCompact K)
    (hK0 : ∀ p ∈ K, 0 ≤ p.2) : Measurable (capRoof K) :=
  (upperSemicontinuous_capRoof hK hK0).measurable

private theorem IsDownwardCap.upperSemicontinuous_capRoof {U : Set Plane}
    (hU : IsDownwardCap U) : UpperSemicontinuous (capRoof U) :=
  AmbidextrousSofa.upperSemicontinuous_capRoof hU.isCompact (fun _ hp => (hU.inStrip hp).1)

private theorem IsDownwardCap.measurable_capRoof {U : Set Plane} (hU : IsDownwardCap U) :
    Measurable (capRoof U) :=
  hU.upperSemicontinuous_capRoof.measurable

end AmbidextrousSofa
end Mod4

-- === [6/22] AmbidextrousSofa.Geometry.Support ===
section Mod5
/-
# Support functions of actual planar sets

The support is defined directly from the coordinate dot product and a real
supremum. Compactness supplies boundedness and attainment; none of those facts
is stored as an extra certificate. Convex-hull invariance is proved from the
minimality of the actual convex hull. Upward support is preserved by downward
filling, which is the support identity needed by the scalar cap reduction.
-/


open Set

namespace AmbidextrousSofa

/-- Euclidean coordinate pairing, independent of the product norm. -/
private def coordDot (p v : Plane) : ℝ := p.1 * v.1 + p.2 * v.2

private theorem coordDot_add_left (p q v : Plane) : coordDot (p + q) v = coordDot p v + coordDot q v := by
  simp only [coordDot, Prod.fst_add, Prod.snd_add]; ring

private theorem coordDot_smul_left (a : ℝ) (p v : Plane) : coordDot (a • p) v = a * coordDot p v := by
  simp only [coordDot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private theorem coordDot_smul_right (a : ℝ) (p v : Plane) : coordDot p (a • v) = a * coordDot p v := by
  simp only [coordDot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

private theorem continuous_coordDot_right (v : Plane) : Continuous (fun p => coordDot p v) := by
  unfold coordDot; fun_prop

private theorem continuous_coordDot_left (p : Plane) : Continuous (coordDot p) := by
  unfold coordDot; fun_prop

/-- Support in an arbitrary vector direction; meaningful on every compact nonempty set. -/
private def support (K : Set Plane) (v : Plane) : ℝ := sSup ((fun p => coordDot p v) '' K)

private def unitNormal (θ : ℝ) : Plane := (Real.cos θ, Real.sin θ)

/-- The support function in the direction of the angle `θ`. -/
private def angleSupport (K : Set Plane) (θ : ℝ) : ℝ := support K (unitNormal θ)

private theorem support_bddAbove {K : Set Plane} (hK : IsCompact K) (v : Plane) :
    BddAbove ((fun p => coordDot p v) '' K) :=
  hK.bddAbove_image (continuous_coordDot_right v).continuousOn

private theorem coordDot_le_support {K : Set Plane} (hK : IsCompact K) {p : Plane}
    (hp : p ∈ K) (v : Plane) : coordDot p v ≤ support K v :=
  le_csSup (support_bddAbove hK v) (mem_image_of_mem _ hp)

/-- Every support maximum of a nonempty compact set is attained by an actual point. -/
private theorem exists_coordDot_eq_support {K : Set Plane} (hK : IsCompact K)
    (hne : K.Nonempty) (v : Plane) : ∃ p ∈ K, coordDot p v = support K v :=
  (hK.image (continuous_coordDot_right v)).sSup_mem (hne.image _)

private theorem support_le_of_forall {K : Set Plane} (hne : K.Nonempty) {v : Plane} {c : ℝ}
    (h : ∀ p ∈ K, coordDot p v ≤ c) : support K v ≤ c :=
  csSup_le (hne.image _) (forall_mem_image.2 h)

private theorem support_mono {K L : Set Plane} (hKL : K ⊆ L) (hne : K.Nonempty)
    (hL : IsCompact L) (v : Plane) : support K v ≤ support L v :=
  csSup_le_csSup (support_bddAbove hL v) (hne.image _) (image_mono hKL)

private theorem support_eq_of_mem {K : Set Plane} (hK : IsCompact K) {v : Plane} {c : ℝ}
    (hle : ∀ p ∈ K, coordDot p v ≤ c) {q : Plane} (hq : q ∈ K)
    (hqc : coordDot q v = c) : support K v = c :=
  (support_le_of_forall ⟨q, hq⟩ hle).antisymm (hqc ▸ coordDot_le_support hK hq v)

private theorem continuous_support {K : Set Plane} (hK : IsCompact K) : Continuous (support K) :=
  hK.continuous_sSup (f := fun v p => coordDot p v) (by unfold coordDot; fun_prop)

private theorem continuous_unitNormal : Continuous unitNormal := by unfold unitNormal; fun_prop

private theorem continuous_angleSupport {K : Set Plane} (hK : IsCompact K) : Continuous (angleSupport K) :=
  (continuous_support hK).comp continuous_unitNormal

private theorem convex_coordDot_halfspace (v : Plane) (c : ℝ) :
    Convex ℝ {p : Plane | coordDot p v ≤ c} :=
  convex_halfSpace_le ⟨fun p q => coordDot_add_left p q v, fun a p => coordDot_smul_left a p v⟩ c

/-- Actual convexification preserves every support value. -/
private theorem support_actualHull {S : Set Plane} (hS : IsCompact S) (hne : S.Nonempty)
    (v : Plane) : support (actualHull S) v = support S v := by
  have hbound : ∀ p ∈ actualHull S, coordDot p v ≤ support S v :=
    convexHull_min (fun p hp => coordDot_le_support hS hp v) (convex_coordDot_halfspace v _)
  obtain ⟨p, hp, hpeq⟩ := exists_coordDot_eq_support hS hne v
  exact (support_le_of_forall (actualHull_nonempty hne) hbound).antisymm (hpeq ▸
    le_csSup ⟨_, forall_mem_image.2 hbound⟩ (mem_image_of_mem _ (subset_actualHull S hp)))

/-- Every actual compact convex body is the intersection of its supporting halfspaces. -/
private theorem mem_iff_forall_coordDot_le_support {K : Set Plane} (hK : IsCompact K)
    (hne : K.Nonempty) (hconvex : Convex ℝ K) (p : Plane) :
    p ∈ K ↔ ∀ v : Plane, coordDot p v ≤ support K v := by
  refine ⟨fun hp v => coordDot_le_support hK hp v, fun hp => ?_⟩
  by_contra hpnot
  obtain ⟨f, u, hfK, hfp⟩ := geometric_hahn_banach_closed_point hconvex hK.isClosed hpnot
  let n : Plane := (f (1, 0), f (0, 1))
  have hf (x : Plane) : f x = coordDot x n := by
    have hx : x = x.1 • ((1 : ℝ), (0 : ℝ)) + x.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hx]
    rw [map_add, map_smul, map_smul]
    simp only [coordDot, n, smul_eq_mul]
  obtain ⟨q, hq, hqmax⟩ := exists_coordDot_eq_support hK hne n
  linarith [hfK q hq, hp n, hf p, hf q]

/-- Equality of support data determines the compact convex sets, including their boundaries. -/
private theorem eq_of_support_eq {K L : Set Plane} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKconvex : Convex ℝ K) (hL : IsCompact L) (hLne : L.Nonempty)
    (hLconvex : Convex ℝ L) (hsupport : ∀ v : Plane, support K v = support L v) :
    K = L := by
  ext p
  simp only [mem_iff_forall_coordDot_le_support hK hKne hKconvex,
    mem_iff_forall_coordDot_le_support hL hLne hLconvex, hsupport]

/-- Raising a point to an available roof point cannot lower an upward support. -/
private theorem support_upperCap {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (hK0 : ∀ p ∈ K, 0 ≤ p.2) {v : Plane} (hv : 0 ≤ v.2) :
    support (upperCap K) v = support K v := by
  refine le_antisymm (support_le_of_forall (hne.mono (subset_upperCap hK0)) ?_)
    (support_mono (subset_upperCap hK0) hne (isCompact_upperCap hK hK0) v)
  rintro p ⟨-, y, hpy, hy⟩
  exact (show coordDot p v ≤ coordDot (p.1, y) v from
    add_le_add_right (mul_le_mul_of_nonneg_right hpy hv) _).trans (coordDot_le_support hK hy v)

private theorem angleSupport_upperCap {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (hK0 : ∀ p ∈ K, 0 ≤ p.2) {θ : ℝ} (hθ : 0 ≤ Real.sin θ) :
    angleSupport (upperCap K) θ = angleSupport K θ :=
  support_upperCap hK hne hK0 hθ

/-- Translation is recorded in the support as the exact linear correction. -/
private theorem support_translate {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (a v : Plane) : support ((fun p => p + a) '' K) v = support K v + coordDot a v := by
  obtain ⟨p, hp, hpv⟩ := exists_coordDot_eq_support hK hne v
  refine support_eq_of_mem (hK.image (by fun_prop)) ?_ (mem_image_of_mem _ hp)
    (by rw [coordDot_add_left, hpv])
  rintro _ ⟨q, hq, rfl⟩
  rw [coordDot_add_left]
  exact add_le_add_left (coordDot_le_support hK hq v) _

private theorem support_smul_direction {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (v : Plane) {a : ℝ} (ha : 0 ≤ a) : support K (a • v) = a * support K v := by
  obtain ⟨p, hp, hpv⟩ := exists_coordDot_eq_support hK hne v
  refine support_eq_of_mem hK (fun q hq => ?_) hp (by rw [coordDot_smul_right, hpv])
  rw [coordDot_smul_right]
  exact mul_le_mul_of_nonneg_left (coordDot_le_support hK hq v) ha

private theorem coordDot_rotate (θ : ℝ) (p v : Plane) :
    coordDot (rotate θ p) v = coordDot p (rotate (-θ) v) := by
  simp only [coordDot, rotate, Real.cos_neg, Real.sin_neg]; ring

private theorem rotate_unitNormal (θ φ : ℝ) : rotate θ (unitNormal φ) = unitNormal (θ + φ) := by
  simp only [rotate, unitNormal, Real.cos_add, Real.sin_add]

/-- A support face consists of actual points attaining the support maximum. -/
private def supportFace (K : Set Plane) (v : Plane) : Set Plane := K ∩ {p | coordDot p v = support K v}

private theorem support_horizontal_right (K : Set Plane) : support K (1, 0) = horizontalRight K := by
  simp only [support, coordDot, mul_one, mul_zero, add_zero, horizontalRight, horizontalProjection]

private theorem support_horizontal_left {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty) :
    support K (-1, 0) = -horizontalLeft K := by
  obtain ⟨p, hp, hpLeft⟩ := horizontalLeft_mem hne hK
  refine support_eq_of_mem hK (fun q hq => ?_) hp
    (by simp only [coordDot, mul_neg, mul_one, mul_zero, add_zero, hpLeft])
  simp only [coordDot, mul_neg, mul_one, mul_zero, add_zero, neg_le_neg_iff]
  exact csInf_le (isCompact_horizontalProjection hK).bddBelow (mem_image_of_mem Prod.fst hq)

private theorem IsDownwardCap.support_upward_le_one {U : Set Plane} (hU : IsDownwardCap U) :
    support U (0, 1) ≤ 1 :=
  support_le_of_forall hU.nonempty fun p hp => by
    simpa only [coordDot, mul_zero, zero_add, mul_one] using (hU.inStrip hp).2

end AmbidextrousSofa
end Mod5

-- === [7/22] AmbidextrousSofa.Geometry.HullCompact ===
section Mod6
/-
# Compactness of the actual planar convex hull

Carathéodory's theorem gives at most three points in a planar convex
combination. We express the actual convex hull as a finite union of images
of compact simplices times finite powers of the original compact set.
This proves compactness of `actualHull S`; closedness is not assumed.
-/


open Set

namespace AmbidextrousSofa

/-- A convex combination of `n` actual points of `S`. -/
private def hullSimplexMap (S : Set Plane) (n : ℕ)
    (q : stdSimplex ℝ (Fin n) × (Fin n → S)) : Plane :=
  ∑ i, q.1.1 i • (q.2 i).1

/-- A finite compact parametrization of the actual convex hull: by planar Carathéodory, every
point of the hull is a convex combination of at most three points of `S`. -/
private theorem actualHull_eq_iUnion_simplexRanges (S : Set Plane) :
    actualHull S = ⋃ n : Fin 4, range (hullSimplexMap S n.1) := by
  refine Subset.antisymm (fun x hx => ?_) (iUnion_subset fun n => ?_)
  · obtain ⟨ι, _, z, w, hzS, hzi, hw, hsum, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hx
    have h : Fintype.card ι ≤ Module.finrank ℝ Plane + 1 :=
      hzi.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
    simp only [Plane, Module.finrank_prod, Module.finrank_self] at h
    let e := (Fintype.equivFin ι).symm
    refine mem_iUnion.2 ⟨⟨Fintype.card ι, by omega⟩,
      (⟨fun i => w (e i), fun i => (hw _).le, by simpa only [e.sum_comp w] using hsum⟩,
       fun i => ⟨z (e i), hzS (mem_range_self _)⟩), ?_⟩
    exact e.sum_comp fun i => w i • z i
  · rintro _ ⟨q, rfl⟩
    exact (convex_actualHull S).sum_mem (fun i _ => q.1.2.1 i) q.1.2.2
      (fun i _ => subset_actualHull S (q.2 i).2)

/-- The actual convex hull of a compact planar set is compact, including the empty case. -/
private theorem isCompact_actualHull {S : Set Plane} (hS : IsCompact S) :
    IsCompact (actualHull S) := by
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS
  rw [actualHull_eq_iUnion_simplexRanges]
  refine isCompact_iUnion fun n => ?_
  have : CompactSpace (stdSimplex ℝ (Fin n.1)) :=
    isCompact_iff_compactSpace.mp (isCompact_stdSimplex ℝ (Fin n.1))
  refine isCompact_range ?_
  unfold hullSimplexMap
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))

/-- A compact physical set in the unit strip has a genuine intrinsic upper hull cap. -/
private theorem isDownwardCap_upper_actualHull {S : Set Plane} (hne : S.Nonempty)
    (hS : IsCompact S) (hstrip : S ⊆ unitStrip) :
    IsDownwardCap (upperCap (actualHull S)) :=
  isDownwardCap_upperCap (actualHull_nonempty hne) (isCompact_actualHull hS)
    (convex_actualHull S) (actualHull_subset_unitStrip hstrip)

end AmbidextrousSofa
end Mod6

-- === [8/22] AmbidextrousSofa.Geometry.Reflection ===
section Mod7
/-
# Reflection, physical projection, and the two actual hull caps

Reflection is the actual affine map `(x,y) ↦ (x,1-y)`. Its action on fibers,
supports, and convex hulls is proved directly. Connectedness ensures that the
original body's horizontal projection is already an interval, so convexifying
the body does not enlarge that projection.

The two hull caps are built from the actual hull and its actual reflection.
They retain their common projection, and their reflected intersection recovers
the hull as a literal set. No terminal-angle or sharp-area hypothesis is used.
-/


open Set

namespace AmbidextrousSofa

private theorem continuous_reflect : Continuous reflect := by unfold reflect; fun_prop

@[simp]
private theorem mem_image_reflect (K : Set Plane) (p : Plane) : p ∈ reflect '' K ↔ reflect p ∈ K :=
  mem_image_iff_of_inverse reflect_reflect reflect_reflect

private theorem image_reflect_eq_preimage (K : Set Plane) : reflect '' K = reflect ⁻¹' K :=
  ext (mem_image_reflect K)

private theorem isCompact_image_reflect {K : Set Plane} (hK : IsCompact K) : IsCompact (reflect '' K) :=
  hK.image continuous_reflect

/-- Reflection as an affine map. -/
private def reflectAffineMap : Plane →ᵃ[ℝ] Plane where
  toFun := reflect
  linear := LinearMap.prodMap LinearMap.id (-LinearMap.id)
  map_vadd' _ _ := Prod.ext rfl (by simp [reflect]; ring)

private theorem convex_preimage_reflect {K : Set Plane} (hK : Convex ℝ K) : Convex ℝ (reflect ⁻¹' K) :=
  hK.affine_preimage reflectAffineMap

private theorem image_reflect_subset_unitStrip {K : Set Plane} (hK : K ⊆ unitStrip) :
    reflect '' K ⊆ unitStrip :=
  image_subset_iff.2 fun q hq => (reflect_mem_unitStrip q).2 (hK hq)

/-- Affine reflection commutes with the actual convex hull. -/
private theorem actualHull_reflect (S : Set Plane) :
    actualHull (reflect '' S) = reflect '' actualHull S :=
  (reflectAffineMap.image_convexHull S).symm

/-- Convexifying an actual connected compact body does not invent new abscissas. -/
private theorem horizontalProjection_actualHull {S : Set Plane} (hcompact : IsCompact S)
    (hconnected : IsConnected S) :
    horizontalProjection (actualHull S) = horizontalProjection S :=
  have h : Convex ℝ (horizontalProjection S) :=
    horizontalProjection_eq_Icc_of_isConnected hcompact hconnected ▸ convex_Icc _ _
  ((LinearMap.fst ℝ ℝ ℝ).image_convexHull S).trans h.convexHull_eq

/- ## Exact reflected fibers and support values -/

private theorem convex_verticalFiber {K : Set Plane} (hK : Convex ℝ K) (x : ℝ) :
    Convex ℝ (verticalFiber K x) := fun y hy z hz a b ha hb hab => by
  simpa [verticalFiber, ← add_mul, hab] using hK hy hz ha hb hab

private theorem support_reflect {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (v : Plane) : support (reflect '' K) v = support K (v.1, -v.2) + v.2 := by
  have h (p : Plane) : coordDot (reflect p) v = coordDot p (v.1, -v.2) + v.2 := by
    unfold coordDot reflect; ring
  obtain ⟨p, hp, hpmax⟩ := exists_coordDot_eq_support hK hne (v.1, -v.2)
  exact support_eq_of_mem (isCompact_image_reflect hK)
    (forall_mem_image.2 fun q hq => by linarith [h q, coordDot_le_support hK hq (v.1, -v.2)])
    (mem_image_of_mem reflect hp) (by rw [h, hpmax])

/- ## The two caps retain the original hull and projection -/

private def upperHullCap (S : Set Plane) : Set Plane := upperCap (actualHull S)

private def reflectedHullCap (S : Set Plane) : Set Plane := upperCap (reflect '' actualHull S)

private theorem isDownwardCap_upperHullCap {S : Set Plane} (hne : S.Nonempty)
    (hS : IsCompact S) (hstrip : S ⊆ unitStrip) : IsDownwardCap (upperHullCap S) :=
  isDownwardCap_upper_actualHull hne hS hstrip

private theorem isDownwardCap_reflectedHullCap {S : Set Plane} (hne : S.Nonempty)
    (hS : IsCompact S) (hstrip : S ⊆ unitStrip) : IsDownwardCap (reflectedHullCap S) :=
  isDownwardCap_upperCap ((actualHull_nonempty hne).image reflect)
    (isCompact_image_reflect (isCompact_actualHull hS))
    ((convex_actualHull S).affine_image reflectAffineMap)
    (image_reflect_subset_unitStrip (actualHull_subset_unitStrip hstrip))

private theorem horizontalProjection_hullCaps {S : Set Plane} (hstrip : S ⊆ unitStrip) :
    horizontalProjection (upperHullCap S) = horizontalProjection (actualHull S) ∧
      horizontalProjection (reflectedHullCap S) = horizontalProjection (actualHull S) :=
  ⟨horizontalProjection_upperCap fun _ hp => (actualHull_subset_unitStrip hstrip hp).1,
    (horizontalProjection_upperCap fun _ hp =>
      (image_reflect_subset_unitStrip (actualHull_subset_unitStrip hstrip) hp).1).trans
      (image_image Prod.fst reflect _)⟩

private theorem hullCaps_same_horizontalProjection {S : Set Plane} (hstrip : S ⊆ unitStrip) :
    horizontalProjection (upperHullCap S) = horizontalProjection (reflectedHullCap S) :=
  (horizontalProjection_hullCaps hstrip).1.trans (horizontalProjection_hullCaps hstrip).2.symm

/-- Both scalar caps use the actual connected body's entire projection. -/
private theorem hullCaps_horizontalProjection_eq_original {S : Set Plane} (hS : IsCompact S)
    (hconnected : IsConnected S) (hstrip : S ⊆ unitStrip) :
    horizontalProjection (upperHullCap S) = horizontalProjection S ∧
      horizontalProjection (reflectedHullCap S) = horizontalProjection S := by
  rw [← horizontalProjection_actualHull hS hconnected]
  exact horizontalProjection_hullCaps hstrip

/-- A convex set in the strip is literally the overlap of its two downward caps. -/
private theorem eq_upperCap_inter_reflectedCap {K : Set Plane} (hconvex : Convex ℝ K)
    (hstrip : K ⊆ unitStrip) :
    K = upperCap K ∩ reflect '' upperCap (reflect '' K) := by
  refine Subset.antisymm (fun p hp => ⟨subset_upperCap (fun _ hq => (hstrip hq).1) hp,
    reflect p, subset_upperCap (fun _ hq => (image_reflect_subset_unitStrip hstrip hq).1)
      (mem_image_of_mem reflect hp), reflect_reflect p⟩) ?_
  rintro p ⟨⟨-, u, hpu, hu⟩, hlower⟩
  obtain ⟨-, l, hpl, hl⟩ := (mem_image_reflect _ p).1 hlower
  simp only [reflect, mem_image_reflect] at hpl hl
  exact (convex_verticalFiber hconvex p.1).ordConnected.out hl hu ⟨by linarith, hpu⟩

/-- The two cap constructions recover the actual hull, including every boundary point. -/
private theorem actualHull_eq_inter_hullCaps {S : Set Plane} (hstrip : S ⊆ unitStrip) :
    actualHull S = upperHullCap S ∩ reflect '' reflectedHullCap S :=
  eq_upperCap_inter_reflectedCap (convex_actualHull S) (actualHull_subset_unitStrip hstrip)

/-- The original point lies below the upper roof and above the reflected lower roof. -/
private theorem originalPoint_roof_bounds {S : Set Plane} (hS : IsCompact S)
    (hstrip : S ⊆ unitStrip) {p : Plane} (hp : p ∈ S) :
    1 - capRoof (reflectedHullCap S) p.1 ≤ p.2 ∧
      p.2 ≤ capRoof (upperHullCap S) p.1 := by
  have h := (actualHull_eq_inter_hullCaps hstrip).subset (subset_actualHull S hp)
  have hl := le_capRoof (isDownwardCap_reflectedHullCap ⟨p, hp⟩ hS hstrip).isCompact
    ((mem_image_reflect _ p).1 h.2)
  exact ⟨by linarith, le_capRoof (isDownwardCap_upperHullCap ⟨p, hp⟩ hS hstrip).isCompact h.1⟩

end AmbidextrousSofa
end Mod7

-- === [9/22] AmbidextrousSofa.Measure.RigidInvariance ===
section Mod8
/-
# Product Lebesgue area under rigid changes of coordinates

Rotation invariance follows from the determinant-one linear-map formula for
Haar measure. Translation and reflection are treated as actual coordinate
maps. These statements hold for all sets, and in particular do not require a
new measurability hypothesis on the original physical sofa.
-/


open Set MeasureTheory

namespace AmbidextrousSofa

private theorem volume_image_translate (v : Plane) (S : Set Plane) :
    volume ((fun p => p + v) '' S) = volume S := by
  rw [image_add_right, measure_preimage_add_right]

private theorem volumeReal_image_rigidMap (θ : ℝ) (v : Plane) (S : Set Plane) :
    volume.real (rigidMap θ v '' S) = volume.real S := by
  change volume.real (((· + v) ∘ rotate θ) '' S) = _
  rw [image_comp, Measure.real, volume_image_translate, ← coe_rotationLinearMap,
    Measure.addHaar_image_linearMap]
  simp [Measure.real]

private theorem volumeReal_image_reflect (S : Set Plane) :
    volume.real (reflect '' S) = volume.real S := by
  let F : Plane →ₗ[ℝ] Plane :=
    Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![1, 0; 0, -1]
  have hF : reflect = (· + (0, 1)) ∘ F := by
    funext p
    simp [F, reflect, Matrix.toLin_finTwoProd_apply, sub_eq_neg_add]
  rw [hF, image_comp, Measure.real, volume_image_translate, Measure.addHaar_image_linearMap]
  simp [F, LinearMap.det_toLin, Measure.real]

/-- Normalize the original motion domain without changing its actual area.
The chosen transform is one incoming placement of the lower passage. -/
private theorem IsAmbidextrous.exists_normalized {S : Set Plane} (hS : IsAmbidextrous S) :
    ∃ (θ : ℝ) (v : Plane) (lower upper : RigidMotionPath),
      let T := rigidMap θ v '' S
      IsAmbidextrous T ∧ T ⊆ unitStrip ∧ volume.real T = volume.real S ∧
        lower.angle 0 = 0 ∧ upper.angle 0 = 0 ∧
        Passage T lowerHall incomingArm lowerOutgoingArm lower ∧
        Passage T upperHall incomingArm upperOutgoingArm upper := by
  obtain ⟨θ, v, lower, upper, hT, hstrip, hl0, hu0, hl, hu⟩ := hS.exists_normalized_passages
  exact ⟨θ, v, lower, upper, hT, hstrip, volumeReal_image_rigidMap θ v S, hl0, hu0, hl, hu⟩

end AmbidextrousSofa
end Mod8

-- === [10/22] AmbidextrousSofa.Algebra.Deficit ===
section Mod9
/-
# Signed fibers and exact equality deficits

This module holds the pointwise algebra of the equality deficits: the signed
length of a vertical fiber cut by four walls, and the two partition defects.

The four real inputs `dU`, `dV`, `nU`, and `nV` are arbitrary. In the
geometric application, the first two are roof deficits and the last two
are niche barriers. In particular, a signed fiber length is not silently
replaced by its positive part. Nonemptiness is a separate conclusion.

These are arithmetic statements with explicit hypotheses. They do not assert sharp
cap bounds, identify an integral
with area, or classify a geometric maximizer.
-/

namespace AmbidextrousSofa

/- ## The exact four-wall fiber -/

/-- The signed length of the fiber between the four walls. It is allowed to be negative. -/
private noncomputable def signedFiberLength (dU dV nU nV : ℝ) : ℝ :=
  1 - max dV nU - max dU nV

/-- The points satisfying all four vertical wall inequalities. -/
private def fourWallFiber (dU dV nU nV : ℝ) : Set ℝ :=
  {y | dV ≤ y ∧ nU ≤ y ∧ y ≤ 1 - dU ∧ y ≤ 1 - nV}

/-- The four wall inequalities give a closed interval, possibly empty. -/
private theorem fourWallFiber_eq_Icc (dU dV nU nV : ℝ) :
    fourWallFiber dU dV nU nV =
      Set.Icc (max dV nU) (1 - max dU nV) := by
  ext y
  simp only [fourWallFiber, Set.mem_ofPred_eq, Set.mem_Icc, max_le_iff, le_sub_comm (a := y),
    and_assoc]

/-- A point in the four-wall fiber certifies nonnegative signed length. -/
private theorem signedFiberLength_nonneg_of_mem (dU dV nU nV y : ℝ)
    (hy : y ∈ fourWallFiber dU dV nU nV) :
    0 ≤ signedFiberLength dU dV nU nV := by
  rw [fourWallFiber_eq_Icc] at hy
  rw [signedFiberLength]; linarith [hy.1.trans hy.2]

/- ## Pointwise partition defects -/

/-- The positive-part identity used for both partition defects. -/
private theorem max_sub_eq (a b : ℝ) : max a b - b = max (a - b) 0 := by
  rw [← max_sub_sub_right, sub_self]

/-- The nonnegative defect charged on the middle interval. -/
private noncomputable def middlePartitionDefect (dU dV nU nV : ℝ) : ℝ :=
  max (dV - nU) 0 + max (dU - nV) 0

/-- The nonnegative defect charged outside the middle interval. -/
private noncomputable def exteriorPartitionDefect (dU dV nU nV : ℝ) : ℝ :=
  max (nU - dV) 0 + max (nV - dU) 0

/-- The middle comparison is an exact identity, even for negative signed fibers. -/
private theorem middle_partition_defect_identity (dU dV nU nV : ℝ) :
    (1 - nU - nV) - signedFiberLength dU dV nU nV =
      middlePartitionDefect dU dV nU nV := by
  rw [signedFiberLength, middlePartitionDefect, ← max_sub_eq, ← max_sub_eq]; ring

/-- The exterior comparison is an exact identity, even for negative signed fibers. -/
private theorem exterior_partition_defect_identity (dU dV nU nV : ℝ) :
    (1 - dU - dV) - signedFiberLength dU dV nU nV =
      exteriorPartitionDefect dU dV nU nV := by
  rw [signedFiberLength, exteriorPartitionDefect, ← max_sub_eq, ← max_sub_eq, max_comm nU,
    max_comm nV]
  ring

private theorem middlePartitionDefect_nonneg (dU dV nU nV : ℝ) :
    0 ≤ middlePartitionDefect dU dV nU nV := by
  unfold middlePartitionDefect; positivity

private theorem exteriorPartitionDefect_nonneg (dU dV nU nV : ℝ) :
    0 ≤ exteriorPartitionDefect dU dV nU nV := by
  unfold exteriorPartitionDefect; positivity

end AmbidextrousSofa
end Mod9

-- === [11/22] AmbidextrousSofa.Topology.RegularClosed ===
section Mod10
/-
# Recovery of a regular-closed set from equal measure

A closed set contains the closure of the interior of any set that it contains
up to a null difference, provided the measure is positive on nonempty open
sets. For a regular-closed larger set, finite equal measure therefore upgrades
containment to literal set equality.

The regular-closed property is stated explicitly as
`closure (interior F) = F`. No regularity of the smaller set beyond closedness
is needed.
-/

open Set MeasureTheory

namespace AmbidextrousSofa

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
variable (μ : Measure X) [μ.IsOpenPosMeasure]

/-- Compact regular-closed recovery for a measure positive on nonempty open
sets and finite on compact sets. In particular, this specializes to Lebesgue
measure on the plane. The smaller set is only required to be closed. -/
private theorem eq_of_subset_of_measure_eq_of_isCompact_regularClosed
    [OpensMeasurableSpace X] [IsFiniteMeasureOnCompacts μ]
    {S F : Set X} (hS : IsClosed S) (hF : IsCompact F)
    (hregular : closure (interior F) = F)
    (hSF : S ⊆ F) (hmeasure : μ S = μ F) : S = F := by
  have hzero : μ (F \ S) = 0 := by
    rw [measure_sdiff hSF hS.nullMeasurableSet (hmeasure ▸ hF.measure_ne_top), hmeasure, tsub_self]
  have hint : interior F \ S = ∅ := (isOpen_interior.sdiff hS).eq_empty_of_measure_zero
    (measure_mono_null (sdiff_subset_sdiff_left interior_subset) hzero)
  exact hSF.antisymm (hregular ▸ closure_minimal (sdiff_eq_empty.mp hint) hS)

end AmbidextrousSofa
end Mod10

-- === [12/22] AmbidextrousSofa.Measure.Fibers ===
section Mod11
/-
# Measurable envelopes and their exact vertical-fiber areas

The plane carries product Lebesgue measure. Tonelli's theorem first gives an
extended nonnegative integral, without a finiteness or nonempty-fiber
assumption. A four-wall fiber contributes the positive part of its signed
length. Replacing that positive part by the signed length is a separate step
requiring almost-everywhere nonnegativity.

The final containment lemmas explain how an actual body with the full
horizontal projection supplies pointwise nonempty fibers. No cap bound or
motion-reduction theorem is assumed by these definitions.
-/


open Set MeasureTheory

namespace AmbidextrousSofa

/- ## General measurable vertical intervals -/

/-- A family of closed vertical intervals above a horizontal set. The endpoints
may be in either order, in which case the corresponding interval may be empty. -/
private def verticalIntervalRegion (I : Set ℝ) (lower upper : ℝ → ℝ) : Set Plane :=
  {p | p.1 ∈ I ∧ p.2 ∈ Icc (lower p.1) (upper p.1)}

@[simp]
private theorem mem_verticalIntervalRegion (I : Set ℝ) (lower upper : ℝ → ℝ) (p : Plane) :
    p ∈ verticalIntervalRegion I lower upper ↔
      p.1 ∈ I ∧ lower p.1 ≤ p.2 ∧ p.2 ≤ upper p.1 :=
  Iff.rfl

/-- Cavalieri's formula for measurable, possibly empty vertical intervals.
No integrability assumption is needed for the extended nonnegative integral. -/
private theorem volume_verticalIntervalRegion_eq_lintegral
    {I : Set ℝ} {lower upper : ℝ → ℝ}
    (hI : MeasurableSet I) (hLower : Measurable lower) (hUpper : Measurable upper) :
    volume (verticalIntervalRegion I lower upper) =
      ∫⁻ x in I, ENNReal.ofReal (upper x - lower x) := by
  have hm : MeasurableSet (verticalIntervalRegion I lower upper) :=
    measurableSet_region_between_cc hLower hUpper hI
  rw [Measure.volume_eq_prod, Measure.prod_apply hm, ← lintegral_indicator hI]
  refine lintegral_congr fun x => ?_
  by_cases hx : x ∈ I <;> simp [verticalIntervalRegion, hx, Icc_def]

/- ## Four-wall envelopes -/

/-- The exact four-wall envelope over the actual horizontal projection. -/
private def fourWallEnvelope (I : Set ℝ) (dU dV nU nV : ℝ → ℝ) : Set Plane :=
  {p | p.1 ∈ I ∧ p.2 ∈ fourWallFiber (dU p.1) (dV p.1) (nU p.1) (nV p.1)}

/-- Integrable wall data on a finite-measure set give an integrable signed length. -/
private theorem integrableOn_signedFiberLength {I : Set ℝ} {dU dV nU nV : ℝ → ℝ}
    (hFinite : volume I ≠ ⊤)
    (hdU : IntegrableOn dU I) (hdV : IntegrableOn dV I)
    (hnU : IntegrableOn nU I) (hnV : IntegrableOn nV I) :
    IntegrableOn (fun x => signedFiberLength (dU x) (dV x) (nU x) (nV x)) I :=
  ((integrableOn_const hFinite).sub (Integrable.sup hdV hnU)).sub (Integrable.sup hdU hnV)

/-- The signed integral computes area only after nonnegative physical fibers
have been justified, here in the sufficient almost-everywhere form. -/
private theorem volume_fourWallEnvelope_eq_ofReal_signedIntegral
    {I : Set ℝ} {dU dV nU nV : ℝ → ℝ}
    (hI : MeasurableSet I) (hdU : Measurable dU) (hdV : Measurable dV)
    (hnU : Measurable nU) (hnV : Measurable nV)
    (hSigned : IntegrableOn (fun x => signedFiberLength (dU x) (dV x) (nU x) (nV x)) I)
    (hNonneg : ∀ᵐ x ∂volume.restrict I, 0 ≤ signedFiberLength (dU x) (dV x) (nU x) (nV x)) :
    volume (fourWallEnvelope I dU dV nU nV) =
      ENNReal.ofReal (∫ x in I, signedFiberLength (dU x) (dV x) (nU x) (nV x)) := by
  have h : fourWallEnvelope I dU dV nU nV = verticalIntervalRegion I
      (fun x => max (dV x) (nU x)) (fun x => 1 - max (dU x) (nV x)) :=
    ext fun p => and_congr_right fun _ => by rw [fourWallFiber_eq_Icc]
  rw [h, volume_verticalIntervalRegion_eq_lintegral (upper := fun x => 1 - max (dU x) (nV x)) hI
    (hdV.max hnU) (measurable_const.sub (hdU.max hnV)),
    ofReal_integral_eq_lintegral_ofReal hSigned hNonneg]
  exact lintegral_congr fun x => by rw [signedFiberLength, sub_right_comm]

private theorem volumeReal_fourWallEnvelope_eq_signedIntegral
    {I : Set ℝ} {dU dV nU nV : ℝ → ℝ}
    (hI : MeasurableSet I) (hdU : Measurable dU) (hdV : Measurable dV)
    (hnU : Measurable nU) (hnV : Measurable nV)
    (hSigned : IntegrableOn (fun x => signedFiberLength (dU x) (dV x) (nU x) (nV x)) I)
    (hNonneg : ∀ᵐ x ∂volume.restrict I, 0 ≤ signedFiberLength (dU x) (dV x) (nU x) (nV x)) :
    volume.real (fourWallEnvelope I dU dV nU nV) =
      ∫ x in I, signedFiberLength (dU x) (dV x) (nU x) (nV x) := by
  rw [measureReal_def,
    volume_fourWallEnvelope_eq_ofReal_signedIntegral hI hdU hdV hnU hnV hSigned hNonneg,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hNonneg)]

/- ## The actual body supplies physical fibers -/

/-- A nonempty body fiber forces nonnegative signed envelope length at the
same horizontal coordinate. This uses actual set containment. -/
private theorem signedFiberLength_nonneg_on_of_subset_projection
    {S : Set Plane} {I : Set ℝ} {dU dV nU nV : ℝ → ℝ}
    (hS : S ⊆ fourWallEnvelope I dU dV nU nV)
    (hProjection : I ⊆ Prod.fst '' S) :
    ∀ x ∈ I, 0 ≤ signedFiberLength (dU x) (dV x) (nU x) (nV x) := by
  intro x hx
  obtain ⟨p, hp, rfl⟩ := hProjection hx
  exact signedFiberLength_nonneg_of_mem _ _ _ _ _ (hS hp).2

/- ## The filling defect and literal recovery -/

/-- A measurable body's missing part of the finite envelope has exactly the
area difference used in the deficit identity. This is ordinary set difference, not a signed
or multiplicity-weighted area. -/
private theorem volumeReal_sdiff_fourWallEnvelope_eq_signedIntegral_sub
    {S : Set Plane} {I : Set ℝ} {dU dV nU nV : ℝ → ℝ}
    (hS : S ⊆ fourWallEnvelope I dU dV nU nV) (hMeasS : MeasurableSet S)
    (hI : MeasurableSet I) (hdU : Measurable dU) (hdV : Measurable dV)
    (hnU : Measurable nU) (hnV : Measurable nV)
    (hSigned : IntegrableOn (fun x => signedFiberLength (dU x) (dV x) (nU x) (nV x)) I)
    (hNonneg : ∀ᵐ x ∂volume.restrict I, 0 ≤ signedFiberLength (dU x) (dV x) (nU x) (nV x)) :
    volume.real (fourWallEnvelope I dU dV nU nV \ S) =
      (∫ x in I, signedFiberLength (dU x) (dV x) (nU x) (nV x)) - volume.real S := by
  rw [measureReal_sdiff hS hMeasS ((volume_fourWallEnvelope_eq_ofReal_signedIntegral
    hI hdU hdV hnU hnV hSigned hNonneg).trans_ne ENNReal.ofReal_ne_top),
    volumeReal_fourWallEnvelope_eq_signedIntegral hI hdU hdV hnU hnV hSigned hNonneg]

end AmbidextrousSofa
end Mod11

-- === [13/22] AmbidextrousSofa.Geometry.Hallway ===
section Mod12
/-
# Actual hallway constraints and support tightening

The inner corner is excluded by a disjunction, while both outer walls must
hold. Tightening the two support offsets preserves every original retained
point; it does not assert that the entire convex hull fits the hallway.
The actual outgoing strip is tightened separately and remains a whole-body
condition. These are the pointwise geometric steps GA.1--GA.2 and GA.5.
-/


namespace AmbidextrousSofa

private def companionNormal (θ : ℝ) : Plane := (-Real.sin θ, Real.cos θ)

private theorem continuous_companionNormal : Continuous companionNormal := by
  unfold companionNormal; fun_prop

private theorem companionNormal_eq_unitNormal (θ : ℝ) :
    companionNormal θ = unitNormal (θ + Real.pi / 2) := by
  apply Prod.ext <;> simp [companionNormal, unitNormal, Real.sin_add, Real.cos_add]

/-- The two quarter families of directions cover the upper half-plane. -/
private theorem exists_upper_polar {v : Plane} (hv : 0 ≤ v.2) :
    ∃ r : ℝ, 0 ≤ r ∧ ∃ t ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      v = r • unitNormal t ∨ v = r • companionNormal t := by
  have hz : v = ‖(⟨v.1, v.2⟩ : ℂ)‖ • unitNormal (Complex.arg ⟨v.1, v.2⟩) := by
    ext <;> simp [unitNormal, Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  have h0 : 0 ≤ Complex.arg ⟨v.1, v.2⟩ := Complex.arg_nonneg_iff.2 hv
  have hπ := Complex.arg_le_pi ⟨v.1, v.2⟩
  refine ⟨_, norm_nonneg (⟨v.1, v.2⟩ : ℂ), ?_⟩
  rcases le_total (Complex.arg ⟨v.1, v.2⟩) (Real.pi / 2) with h | h
  · exact ⟨_, ⟨h0, h⟩, Or.inl hz⟩
  · refine ⟨Complex.arg ⟨v.1, v.2⟩ - Real.pi / 2, ⟨by linarith, by linarith⟩,
      Or.inr ?_⟩
    rwa [companionNormal_eq_unitNormal, sub_add_cancel]

/-- A two-wall L-hallway in a prescribed frame. -/
private def frameHall (u v : Plane) (a b : ℝ) : Set Plane :=
  {p | coordDot p u ≤ a + 1 ∧ coordDot p v ≤ b + 1 ∧
    (a ≤ coordDot p u ∨ b ≤ coordDot p v)}

/-- The frame hallway with both outer walls at the actual support values. -/
private def canonicalHall (K : Set Plane) (u v : Plane) : Set Plane :=
  frameHall u v (support K u - 1) (support K v - 1)

private theorem mem_canonicalHall (K : Set Plane) (u v p : Plane) :
    p ∈ canonicalHall K u v ↔
      coordDot p u ≤ support K u ∧ coordDot p v ≤ support K v ∧
        (support K u - 1 ≤ coordDot p u ∨ support K v - 1 ≤ coordDot p v) := by
  simp only [canonicalHall, frameHall, Set.mem_ofPred_eq, sub_add_cancel]

/-- Tightening preserves S, without inferring feasibility of its convex hull: both original
offsets dominate their support-tightened values. -/
private theorem subset_hullCanonicalHall_of_subset_frameHall {S : Set Plane}
    (hS : IsCompact S) (hne : S.Nonempty) {u v : Plane} {a b : ℝ}
    (h : S ⊆ frameHall u v a b) : S ⊆ canonicalHall (actualHull S) u v := by
  have hu : support S u ≤ a + 1 := support_le_of_forall hne (fun _ hp => (h hp).1)
  have hv : support S v ≤ b + 1 := support_le_of_forall hne (fun _ hp => (h hp).2.1)
  intro p hp
  rw [mem_canonicalHall, support_actualHull hS hne, support_actualHull hS hne]
  exact ⟨coordDot_le_support hS hp u, coordDot_le_support hS hp v,
    (h hp).2.2.imp (fun _ => by linarith) (fun _ => by linarith)⟩

/-- The coordinate placement associated to support tightening. -/
private def canonicalPlacement (K : Set Plane) (θ : ℝ) (p : Plane) : Plane :=
  (coordDot p (unitNormal θ) + 1 - support K (unitNormal θ),
    coordDot p (companionNormal θ) + 1 - support K (companionNormal θ))

private theorem canonicalPlacement_eq_rigidMap (K : Set Plane) (θ : ℝ) (p : Plane) :
    canonicalPlacement K θ p =
      rigidMap (-θ) (1 - support K (unitNormal θ),
        1 - support K (companionNormal θ)) p := by
  apply Prod.ext <;>
    simp only [canonicalPlacement, rigidMap, rotate, coordDot, unitNormal,
      companionNormal, Prod.fst_add, Prod.snd_add, Real.cos_neg, Real.sin_neg] <;> ring

/-- A genuine translated rotation has exactly the frame-hall constraints. -/
private theorem rigidMap_mem_lowerHall_iff (θ : ℝ) (a p : Plane) :
    rigidMap (-θ) a p ∈ lowerHall ↔
      p ∈ frameHall (unitNormal θ) (companionNormal θ) (-a.1) (-a.2) := by
  simp only [lowerHall, incomingArm, lowerOutgoingArm, frameHall, Set.mem_union,
    Set.mem_ofPred_eq, rigidMap, rotate, coordDot, unitNormal, companionNormal, Prod.fst_add,
    Prod.snd_add, Real.cos_neg, Real.sin_neg]
  grind

private theorem canonicalPlacement_mem_lowerHall_iff (K : Set Plane) (θ : ℝ) (p : Plane) :
    canonicalPlacement K θ p ∈ lowerHall ↔
      p ∈ canonicalHall K (unitNormal θ) (companionNormal θ) := by
  rw [canonicalPlacement_eq_rigidMap, rigidMap_mem_lowerHall_iff, canonicalHall, neg_sub, neg_sub]

/-- Each frame visited by the original motion confines the body to the translated frame
hallway. -/
private theorem Passage.subset_frameHall_at {S : Set Plane} {path : RigidMotionPath}
    (h : Passage S lowerHall incomingArm lowerOutgoingArm path) {t : ℝ}
    (ht : t ∈ motionInterval) :
    S ⊆ frameHall (unitNormal (-path.angle t)) (companionNormal (-path.angle t))
      (-(path.shift t).1) (-(path.shift t).2) := fun p hp =>
  (rigidMap_mem_lowerHall_iff _ (path.shift t) p).mp <| by
    simpa only [neg_neg, RigidMotionPath.placement] using
      h.inside t ht (Set.mem_image_of_mem (path.placement t) hp)

/-- Each frame visited by the original motion supplies the corresponding hull constraint. -/
private theorem Passage.subset_canonicalHall_at {S : Set Plane} {path : RigidMotionPath}
    (h : Passage S lowerHall incomingArm lowerOutgoingArm path)
    (hS : IsCompact S) (hne : S.Nonempty) {t : ℝ} (ht : t ∈ motionInterval) :
    S ⊆ canonicalHall (actualHull S) (unitNormal (-path.angle t))
      (companionNormal (-path.angle t)) :=
  subset_hullCanonicalHall_of_subset_frameHall hS hne (h.subset_frameHall_at ht)

/-- The outgoing endpoint really supplies a whole-body unit strip. -/
private theorem Passage.terminal_frameStrip {S : Set Plane} {path : RigidMotionPath}
    (h : Passage S lowerHall incomingArm lowerOutgoingArm path) :
    ∀ p ∈ S, -(path.shift 1).1 ≤ coordDot p (unitNormal (-path.angle 1)) ∧
      coordDot p (unitNormal (-path.angle 1)) ≤ -(path.shift 1).1 + 1 := fun p hp => by
  obtain ⟨h0, h1, -⟩ := h.finish (Set.mem_image_of_mem _ hp)
  simp only [RigidMotionPath.placement, rigidMap, rotate, Prod.fst_add, coordDot, unitNormal,
    Real.cos_neg, Real.sin_neg] at h0 h1 ⊢
  constructor <;> linarith

/-- The real outgoing arm yields its own whole-body support strip. -/
private theorem Passage.terminal_support_lower {S : Set Plane} {path : RigidMotionPath}
    (h : Passage S lowerHall incomingArm lowerOutgoingArm path)
    (hne : S.Nonempty) {p : Plane} (hp : p ∈ S) :
    support S (unitNormal (-path.angle 1)) - 1 ≤
      coordDot p (unitNormal (-path.angle 1)) := by
  have key := h.terminal_frameStrip
  linarith [support_le_of_forall hne (fun q hq => (key q hq).2), (key p hp).1]

end AmbidextrousSofa
end Mod12

-- === [14/22] AmbidextrousSofa.Measure.StripBounds ===
section Mod13
/-
# Horizontal sections of strips and of the wrong-way hallway

These are direct area bounds for subsets of actual strips and hallways. At
the wrong-handed angle `-π/4`, every horizontal hallway section lies in an
interval of length `√2`, regardless of the two hallway offsets. The resulting area
obstruction uses only the incoming unit strip, not convexity or full height.
-/


open Set MeasureTheory

namespace AmbidextrousSofa

/-- A measurable family of horizontal sections of length at most `√2` in the incoming
unit strip bounds the area of every subset, including nonconvex subsets. -/
private theorem volumeReal_le_sqrt_two_of_horizontal_intervals {S : Set Plane} {left right : ℝ → ℝ}
    (hstrip : S ⊆ unitStrip) (hleft : Measurable left) (hright : Measurable right)
    (hwidth : ∀ y, right y - left y ≤ √2) (hS : ∀ p ∈ S, p.1 ∈ Icc (left p.2) (right p.2)) :
    volume.real S ≤ √2 := by
  refine ENNReal.toReal_le_of_le_ofReal (Real.sqrt_nonneg 2) ?_
  calc
    volume S ≤ volume (Prod.swap ⁻¹' verticalIntervalRegion (Icc 0 1) left right) :=
      measure_mono fun p hp => ⟨hstrip hp, hS p hp⟩
    _ = ∫⁻ y in Icc 0 1, ENNReal.ofReal (right y - left y) := by
      rw [Measure.volume_eq_prod, Measure.measurePreserving_swap.measure_preimage_emb
        MeasurableEquiv.prodComm.measurableEmbedding, ← Measure.volume_eq_prod,
        volume_verticalIntervalRegion_eq_lintegral measurableSet_Icc hleft hright]
    _ ≤ ∫⁻ _ in Icc 0 1, ENNReal.ofReal √2 :=
      lintegral_mono fun y => ENNReal.ofReal_le_ofReal (hwidth y)
    _ = ENNReal.ofReal √2 := by simp

private theorem volumeReal_le_sqrt_two_of_unitStrip_and_smallAngleStrip
    {S : Set Plane} {θ a : ℝ} (hstrip : S ⊆ unitStrip)
    (hθ : θ ∈ Icc (-(Real.pi / 4)) (Real.pi / 4))
    (hframe : ∀ p ∈ S, a ≤ coordDot p (unitNormal θ) ∧
      coordDot p (unitNormal θ) ≤ a + 1) :
    volume.real S ≤ Real.sqrt 2 := by
  have hcos : √2 / 2 ≤ Real.cos θ := by
    simpa only [Real.cos_abs, Real.cos_pi_div_four] using Real.cos_le_cos_of_nonneg_of_le_pi
      (abs_nonneg θ) (by linarith [Real.pi_pos]) (abs_le.2 hθ)
  have hc : 0 < Real.cos θ := lt_of_lt_of_le (by positivity) hcos
  refine volumeReal_le_sqrt_two_of_horizontal_intervals
    (left := fun y => (a - Real.sin θ * y) / Real.cos θ)
    (right := fun y => (a + 1 - Real.sin θ * y) / Real.cos θ)
    hstrip (by fun_prop) (by fun_prop) (fun y => ?_) fun p hp => ?_
  · rw [← sub_div, div_le_iff₀ hc]
    linarith [mul_le_mul_of_nonneg_left hcos (Real.sqrt_nonneg 2),
      Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  · obtain ⟨hlo, hhi⟩ := hframe p hp
    simp only [coordDot, unitNormal] at hlo hhi
    exact ⟨(div_le_iff₀ hc).2 (by linarith), (le_div_iff₀ hc).2 (by linarith)⟩

/-- Visiting the wrong-handed angle forces the actual body area below `√2`.
Both hallway offsets are arbitrary and the body need not be convex. -/
private theorem volumeReal_le_sqrt_two_of_wrongWay_frameHall {S : Set Plane}
    (hstrip : S ⊆ unitStrip) {a b : ℝ}
    (hhall : S ⊆ frameHall (unitNormal (-(Real.pi / 4)))
      (companionNormal (-(Real.pi / 4))) a b) :
    volume.real S ≤ Real.sqrt 2 := by
  refine volumeReal_le_sqrt_two_of_horizontal_intervals
    (left := fun y => min (√2 * a + y) (√2 * b - y))
    (right := fun y => min (√2 * a + y) (√2 * b - y) + √2)
    hstrip (by fun_prop) (by fun_prop) (fun y => (add_sub_cancel_left _ _).le) fun p hp => ?_
  have h2 := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs := Real.sqrt_nonneg 2
  have hU : √2 * coordDot p (unitNormal (-(Real.pi / 4))) = p.1 - p.2 := by
    simp only [coordDot, unitNormal, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    linear_combination (p.1 - p.2) / 2 * h2
  have hV : √2 * coordDot p (companionNormal (-(Real.pi / 4))) = p.1 + p.2 := by
    simp only [coordDot, companionNormal, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four, neg_neg]
    linear_combination (p.1 + p.2) / 2 * h2
  obtain ⟨hu, hv, hin⟩ := hhall hp
  have := mul_le_mul_of_nonneg_left hu hs
  have := mul_le_mul_of_nonneg_left hv hs
  refine ⟨min_le_iff.2 (hin.imp (fun h => ?_) fun h => ?_),
    (le_min (by linarith) (by linarith)).trans_eq (min_add_add_right _ _ _)⟩
  · linarith [mul_le_mul_of_nonneg_left h hs]
  · linarith [mul_le_mul_of_nonneg_left h hs]

end AmbidextrousSofa
end Mod13

-- === [15/22] AmbidextrousSofa.Geometry.Barriers ===
section Mod14
/-
# Whole-angle niches and the actual terminal wall

The definitions retain both attached inner rays and their full open angular
interval. The terminal first wall is included separately. At a full quarter
turn it is nonpositive for a cap in the unit strip and is therefore redundant.
No analogous omission is made at a proper terminal angle.
-/


namespace AmbidextrousSofa

private def firstWall (K : Set Plane) (θ x : ℝ) : ℝ :=
  (support K (unitNormal θ) - 1 - x * Real.cos θ) / Real.sin θ

private def secondWall (K : Set Plane) (θ x : ℝ) : ℝ :=
  (support K (companionNormal θ) - 1 + x * Real.sin θ) / Real.cos θ

private def cornerWall (K : Set Plane) (θ x : ℝ) : ℝ := min (firstWall K θ x) (secondWall K θ x)

/-- All visited interior angles, rather than a sampled or contact-only family. -/
private def sweptWallValues (K : Set Plane) (α x : ℝ) : Set ℝ :=
  (fun θ => cornerWall K θ x) '' Set.Ioo 0 α

private def sweptNiche (K : Set Plane) (α x : ℝ) : ℝ := max (sSup (sweptWallValues K α x)) 0

/-- The true partial barrier includes the entire outgoing first wall. -/
private def partialBarrier (K : Set Plane) (α x : ℝ) : ℝ :=
  max (sweptNiche K α x) (firstWall K α x)

private theorem sweptWallValues_nonempty (K : Set Plane) {α : ℝ} (hα : 0 < α) (x : ℝ) :
    (sweptWallValues K α x).Nonempty :=
  (Set.nonempty_Ioo.2 hα).image _

private theorem sweptNiche_nonneg (K : Set Plane) (α x : ℝ) : 0 ≤ sweptNiche K α x := le_max_right _ _

private theorem partialBarrier_nonneg (K : Set Plane) (α x : ℝ) : 0 ≤ partialBarrier K α x :=
  (sweptNiche_nonneg K α x).trans (le_max_left _ _)

private theorem firstWall_le_iff {K : Set Plane} {θ x y : ℝ} (hs : 0 < Real.sin θ) :
    firstWall K θ x ≤ y ↔ support K (unitNormal θ) - 1 ≤ coordDot (x, y) (unitNormal θ) := by
  rw [firstWall, div_le_iff₀ hs, sub_le_iff_le_add']; rfl

private theorem secondWall_le_iff {K : Set Plane} {θ x y : ℝ} (hc : 0 < Real.cos θ) :
    secondWall K θ x ≤ y ↔
      support K (companionNormal θ) - 1 ≤ coordDot (x, y) (companionNormal θ) := by
  rw [secondWall, div_le_iff₀ hc]
  simp only [coordDot, companionNormal]
  constructor <;> intro h <;> linarith

/-- The two alternatives of the inner corner are exactly a minimum of wall heights. -/
private theorem cornerWall_le_iff {K : Set Plane} {θ x y : ℝ}
    (hs : 0 < Real.sin θ) (hc : 0 < Real.cos θ) :
    cornerWall K θ x ≤ y ↔
      (support K (unitNormal θ) - 1 ≤ coordDot (x, y) (unitNormal θ) ∨
        support K (companionNormal θ) - 1 ≤ coordDot (x, y) (companionNormal θ)) := by
  rw [cornerWall, min_le_iff, firstWall_le_iff hs, secondWall_le_iff hc]

/-- A retained physical point bounds every swept value at its own abscissa. -/
private theorem sweptNiche_le_of_forall {K : Set Plane} {α x y : ℝ} (hα : 0 < α)
    (hy : 0 ≤ y) (h : ∀ θ ∈ Set.Ioo 0 α, cornerWall K θ x ≤ y) :
    sweptNiche K α x ≤ y :=
  max_le (csSup_le (sweptWallValues_nonempty K hα x) (Set.forall_mem_image.mpr h)) hy

private theorem cornerWall_le_sweptNiche {K : Set Plane} {α θ x : ℝ}
    (hbounded : BddAbove (sweptWallValues K α x)) (hθ : θ ∈ Set.Ioo 0 α) :
    cornerWall K θ x ≤ sweptNiche K α x :=
  (le_csSup hbounded (Set.mem_image_of_mem _ hθ)).trans (le_max_left _ _)

/-- The full-turn terminal first wall is the actual top-support excess. -/
private theorem firstWall_pi_div_two (K : Set Plane) (x : ℝ) :
    firstWall K (Real.pi / 2) x = support K (0, 1) - 1 := by
  simp [firstWall, unitNormal]

private theorem IsDownwardCap.partialBarrier_pi_div_two {U : Set Plane}
    (hU : IsDownwardCap U) (x : ℝ) :
    partialBarrier U (Real.pi / 2) x = sweptNiche U (Real.pi / 2) x :=
  max_eq_left <| by
    rw [firstWall_pi_div_two]
    linarith [hU.support_upward_le_one, sweptNiche_nonneg U (Real.pi / 2) x]

/-- Passage through every listed frame plus the true outgoing strip bounds the whole barrier. -/
private theorem partialBarrier_le_of_angular_constraints {K : Set Plane} {α : ℝ} {p : Plane}
    (hα : 0 < α) (hαL : α ≤ Real.pi / 2) (hp0 : 0 ≤ p.2)
    (hinside : ∀ θ ∈ Set.Ioo 0 α,
      p ∈ canonicalHall K (unitNormal θ) (companionNormal θ))
    (hterminal : support K (unitNormal α) - 1 ≤ coordDot p (unitNormal α)) :
    partialBarrier K α p.1 ≤ p.2 := by
  refine max_le (sweptNiche_le_of_forall hα hp0 fun θ hθ => ?_) ((firstWall_le_iff
    (Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos]))).2 hterminal)
  obtain ⟨hs, hc⟩ := sin_cos_pos_of_mem_quarter ⟨hθ.1, hθ.2.trans_le hαL⟩
  exact (cornerWall_le_iff hs hc).2 ((mem_canonicalHall K _ _ p).1 (hinside θ hθ)).2.2

/-- Upward support invariance identifies the cap walls with the actual hull walls. -/
private theorem firstWall_upperCap {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (hK0 : ∀ p ∈ K, 0 ≤ p.2) {θ : ℝ} (hs : 0 ≤ Real.sin θ) (x : ℝ) :
    firstWall (upperCap K) θ x = firstWall K θ x := by
  rw [firstWall, firstWall, support_upperCap hK hne hK0 hs]

private theorem secondWall_upperCap {K : Set Plane} (hK : IsCompact K) (hne : K.Nonempty)
    (hK0 : ∀ p ∈ K, 0 ≤ p.2) {θ : ℝ} (hc : 0 ≤ Real.cos θ) (x : ℝ) :
    secondWall (upperCap K) θ x = secondWall K θ x := by
  rw [secondWall, secondWall, support_upperCap hK hne hK0 hc]

end AmbidextrousSofa
end Mod14

-- === [16/22] AmbidextrousSofa.Geometry.AngularDomain ===
section Mod15
/-
# Continuous passages and their complete angular constraints

The intermediate value theorem, rather than monotonicity of a motion, supplies
every intervening angle. A genuine terminal angle in `(0, π/2]` retains its
outgoing whole-body support wall. A visited full quarter turn uses the incoming
unit strip for the endpoint wall. Reflection turns an independent upper passage
into a lower passage by an explicit continuous rigid motion.

These results do not claim that every original passage has one of the stated
angular reaches. The wrong-way exclusion and the reach dichotomy are separate
remaining steps of the original-domain reduction.
-/


open Set

namespace AmbidextrousSofa

/-- All actual frame constraints, together with the whole outgoing support wall. -/
private structure AngularConstraints (S K : Set Plane) (α : ℝ) : Prop where
  angle_pos : 0 < α
  angle_le : α ≤ Real.pi / 2
  inside : ∀ θ ∈ Ioo 0 α, S ⊆ canonicalHall K (unitNormal θ) (companionNormal θ)
  terminal : ∀ p ∈ S, support K (unitNormal α) - 1 ≤ coordDot p (unitNormal α)

/-- Each retained point satisfies the entire swept barrier, including its terminal wall. -/
private theorem AngularConstraints.partialBarrier_le {S K : Set Plane} {α : ℝ}
    (h : AngularConstraints S K α) (hstrip : S ⊆ unitStrip) {p : Plane} (hp : p ∈ S) :
    partialBarrier K α p.1 ≤ p.2 :=
  partialBarrier_le_of_angular_constraints h.angle_pos h.angle_le (hstrip hp).1
    (fun θ hθ => h.inside θ hθ hp) (h.terminal p hp)

/-- Downward filling changes none of the upward-facing walls used by a passage. -/
private theorem AngularConstraints.upperCap {S K : Set Plane} {α : ℝ}
    (h : AngularConstraints S K α) (hK : IsCompact K) (hne : K.Nonempty)
    (hK0 : ∀ p ∈ K, 0 ≤ p.2) : AngularConstraints S (AmbidextrousSofa.upperCap K) α := by
  have hsin {θ : ℝ} (h0 : 0 < θ) (hθ : θ ≤ α) : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0.le (by linarith [h.angle_le, Real.pi_pos])
  refine ⟨h.angle_pos, h.angle_le, fun θ hθ p hp => ?_, fun p hp => ?_⟩
  · have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, h.angle_le]⟩
    simpa only [canonicalHall, support_upperCap (v := unitNormal θ) hK hne hK0 (hsin hθ.1 hθ.2.le),
      support_upperCap (v := companionNormal θ) hK hne hK0 hc] using h.inside θ hθ hp
  · rw [support_upperCap hK hne hK0 (hsin h.angle_pos le_rfl)]; exact h.terminal p hp

/-- A continuous lifted angle visits every value between `0` and any value it reaches, in
either direction, even when the motion later reverses. -/
private theorem RigidMotionPath.exists_frameAngle_of_reaches {path : RigidMotionPath}
    (hstart : path.angle 0 = 0) {τ α θ : ℝ} (hτ : τ ∈ motionInterval)
    (hreach : -path.angle τ = α) (hθ : θ ∈ uIcc 0 α) :
    ∃ t ∈ motionInterval, -path.angle t = θ := by
  have hsub : Icc (0 : ℝ) τ ⊆ motionInterval := Icc_subset_Icc_right hτ.2
  obtain ⟨t, ht, heq⟩ := intermediate_value_uIcc (a := 0) (b := τ) (f := fun t => -path.angle t)
    (by rw [uIcc_of_le hτ.1]; exact path.continuous_angle.neg.mono hsub)
    (by simpa only [hstart, neg_zero, hreach] using hθ)
  exact ⟨t, hsub (by rwa [uIcc_of_le hτ.1] at ht), heq⟩

/-- A continuous lifted angle visits every value between its initial and terminal values. -/
private theorem RigidMotionPath.exists_frameAngle_of_terminal {path : RigidMotionPath}
    (hstart : path.angle 0 = 0) {α θ : ℝ} (hend : -path.angle 1 = α)
    (hθ : θ ∈ Icc 0 α) :
    ∃ t ∈ motionInterval, -path.angle t = θ :=
  exists_frameAngle_of_reaches hstart ⟨zero_le_one, le_rfl⟩ hend (Icc_subset_uIcc hθ)

/-- A normalized genuine proper-terminal passage supplies every angular constraint.
Backtracking of the original angle is unrestricted. -/
private theorem Passage.angularConstraints_of_terminal {S : Set Plane} {path : RigidMotionPath}
    (h : Passage S lowerHall incomingArm lowerOutgoingArm path)
    (hS : IsCompact S) (hne : S.Nonempty) (hstart : path.angle 0 = 0)
    {α : ℝ} (hend : -path.angle 1 = α) (hα0 : 0 < α) (hαL : α ≤ Real.pi / 2) :
    AngularConstraints S (actualHull S) α := by
  refine ⟨hα0, hαL, fun θ hθ => ?_, fun p hp => ?_⟩
  · obtain ⟨t, ht, hangle⟩ := RigidMotionPath.exists_frameAngle_of_terminal
      hstart hend ⟨hθ.1.le, hθ.2.le⟩
    simpa only [hangle] using h.subset_canonicalHall_at hS hne ht
  · simpa only [support_actualHull hS hne, hend] using h.terminal_support_lower hne hp

private theorem Passage.angularConstraints_of_reaches_pi_div_two
    {S : Set Plane} {path : RigidMotionPath}
    (h : Passage S lowerHall incomingArm lowerOutgoingArm path)
    (hS : IsCompact S) (hne : S.Nonempty) (hstrip : S ⊆ unitStrip)
    (hstart : path.angle 0 = 0) {τ : ℝ} (hτ : τ ∈ motionInterval)
    (hreach : -path.angle τ = Real.pi / 2) :
    AngularConstraints S (actualHull S) (Real.pi / 2) := by
  refine ⟨by positivity, le_rfl, fun θ hθ => ?_, fun p hp => ?_⟩
  · obtain ⟨t, ht, hangle⟩ := RigidMotionPath.exists_frameAngle_of_reaches
      hstart hτ hreach (Icc_subset_uIcc ⟨hθ.1.le, hθ.2.le⟩)
    simpa only [hangle] using h.subset_canonicalHall_at hS hne ht
  · -- at a full turn the top-support wall follows from the actual incoming strip
    have htop : support S (0, 1) ≤ 1 :=
      support_le_of_forall hne fun q hq => by simpa [coordDot] using (hstrip hq).2
    simp only [support_actualHull hS hne, unitNormal, Real.cos_pi_div_two, Real.sin_pi_div_two,
      coordDot, mul_zero, mul_one, zero_add]
    linarith [(hstrip hp).1]

/-- Reflect both the body and its placements across the strip center line. -/
private def RigidMotionPath.reflected (path : RigidMotionPath) : RigidMotionPath where
  angle := fun t => -path.angle t
  shift := fun t => ((path.shift t).1 - Real.sin (path.angle t),
    1 - Real.cos (path.angle t) - (path.shift t).2)
  continuous_angle := path.continuous_angle.neg
  continuous_shift :=
    (path.continuous_shift.fst.sub
        (Real.continuous_sin.comp_continuousOn path.continuous_angle)).prodMk
      ((continuousOn_const.sub (Real.continuous_cos.comp_continuousOn path.continuous_angle)).sub
        path.continuous_shift.snd)

private theorem RigidMotionPath.reflected_placement (path : RigidMotionPath) (t : ℝ) (p : Plane) :
    path.reflected.placement t (reflect p) = reflect (path.placement t p) := by
  apply Prod.ext <;>
    simp only [RigidMotionPath.reflected, RigidMotionPath.placement, rigidMap, rotate,
      reflect, Real.cos_neg, Real.sin_neg, Prod.fst_add, Prod.snd_add] <;> ring

/-- The independent upper passage becomes an ordinary lower passage of the reflected body. -/
private theorem Passage.reflected {S : Set Plane} {path : RigidMotionPath}
    (h : Passage S upperHall incomingArm upperOutgoingArm path) :
    Passage (reflect '' S) lowerHall incomingArm lowerOutgoingArm path.reflected := by
  refine ⟨fun t ht => ?_, ?_, ?_⟩ <;> rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩ <;>
    rw [RigidMotionPath.reflected_placement]
  exacts [(reflect_mem_lowerHall _).2 (h.inside t ht (mem_image_of_mem _ hp)),
    (reflect_mem_incomingArm _).2 (h.start (mem_image_of_mem _ hp)),
    (reflect_mem_lowerOutgoingArm _).2 (h.finish (mem_image_of_mem _ hp))]

end AmbidextrousSofa
end Mod15

-- === [17/22] AmbidextrousSofa.Geometry.BarrierAnalysis ===
section Mod16
/-
# Finite, measurable, and integrable whole-angle barriers

The two individual wall heights can have small denominators near an endpoint
of the angular interval. Their minimum nevertheless has a uniform upper
bound: on the first quadrant at least one of sine and cosine is at least
one half. That wall alone controls the minimum. Compactness of the actual
set supplies a common support bound on the closed quarter-turn.

Consequently the real supremum in `sweptNiche` is a genuine bounded supremum,
at every horizontal coordinate, including outside the body's projection.
It is lower semicontinuous as a supremum of continuous wall minima. The
terminal wall is retained in `partialBarrier`; both barriers are measurable
and integrable on every compact horizontal interval.
-/


open Set MeasureTheory

namespace AmbidextrousSofa

/- ## Continuous affine walls -/

/-- Each wall is continuous in the horizontal coordinate, even at angular
endpoints where Lean's total division convention gives a zero denominator. -/
private theorem continuous_firstWall (K : Set Plane) (θ : ℝ) : Continuous (firstWall K θ) := by
  unfold firstWall; fun_prop

/-- Compactness and angular support continuity give one finite upper bound
for both support directions over the entire closed quarter-turn. -/
private theorem exists_support_upper_bound_quarterTurn {K : Set Plane} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ Icc (0 : ℝ) (Real.pi / 2),
      support K (unitNormal θ) ≤ C ∧ support K (companionNormal θ) ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi / 2)).bddAbove_image
    (((continuous_support hK).comp continuous_unitNormal).max
      ((continuous_support hK).comp continuous_companionNormal)).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun θ hθ =>
    max_le_iff.1 ((hC (mem_image_of_mem _ hθ)).trans (le_max_left _ _))⟩

/- ## A denominator bounded away from zero controls the minimum -/

/-- At least one denominator is at least one half in the open first quadrant. -/
private theorem half_le_sin_or_half_le_cos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2)) :
    (1 / 2 : ℝ) ≤ Real.sin θ ∨ (1 / 2 : ℝ) ≤ Real.cos θ := by
  obtain ⟨hs, hc⟩ := sin_cos_pos_of_mem_quarter hθ
  by_contra! h
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- The minimum has a finite linear upper bound despite the two potentially
small angular denominators. No strip-height hypothesis is needed. -/
private theorem cornerWall_le_of_support_bounds {K : Set Plane} {θ C : ℝ}
    (hC : 0 ≤ C) (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 2))
    (hu : support K (unitNormal θ) ≤ C)
    (hv : support K (companionNormal θ) ≤ C) (x : ℝ) :
    cornerWall K θ x ≤ 2 * (C + 1 + |x|) := by
  have hN : 0 ≤ C + 1 + |x| := by positivity
  have hx : ∀ t, |t| ≤ 1 → -|x| ≤ x * t ∧ x * t ≤ |x| := fun t ht =>
    abs_le.1 ((abs_mul x t).trans_le (mul_le_of_le_one_right (abs_nonneg x) ht))
  rcases half_le_sin_or_half_le_cos hθ with hs | hc
  · refine (min_le_left _ _).trans ?_
    rw [firstWall, div_le_iff₀ (by linarith)]
    linarith [(hx _ (Real.abs_cos_le_one θ)).1, mul_nonneg hN (sub_nonneg.mpr hs)]
  · refine (min_le_right _ _).trans ?_
    rw [secondWall, div_le_iff₀ (by linarith)]
    linarith [(hx _ (Real.abs_sin_le_one θ)).2, mul_nonneg hN (sub_nonneg.mpr hc)]

/-- Every swept value is bounded above, including at abscissae outside the
compact body's horizontal projection. Positivity of `α` is unnecessary here:
an empty angular interval is bounded as well. -/
private theorem sweptWallValues_bddAbove {K : Set Plane} (hK : IsCompact K)
    {α : ℝ} (hα : α ≤ Real.pi / 2) (x : ℝ) :
    BddAbove (sweptWallValues K α x) := by
  obtain ⟨C, hC, hS⟩ := exists_support_upper_bound_quarterTurn hK
  refine ⟨2 * (C + 1 + |x|), forall_mem_image.2 fun θ hθ => ?_⟩
  have hθ' : θ ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨hθ.1, hθ.2.trans_le hα⟩
  obtain ⟨hu, hv⟩ := hS θ (Ioo_subset_Icc_self hθ')
  exact cornerWall_le_of_support_bounds hC hθ' hu hv x

/- ## Lower semicontinuity and measurability -/

private theorem measurable_sweptNiche {K : Set Plane} (hK : IsCompact K)
    {α : ℝ} (hα0 : 0 < α) (hα : α ≤ Real.pi / 2) :
    Measurable (sweptNiche K α) := by
  -- the positive swept supremum is lower semicontinuous: a wall above `c` stays above nearby
  refine LowerSemicontinuous.measurable fun x c hc => ?_
  rcases lt_max_iff.1 hc with hc | hc
  · obtain ⟨_, ⟨θ, hθ, rfl⟩, hcθ⟩ := exists_lt_of_lt_csSup (sweptWallValues_nonempty K hα0 x) hc
    exact (((continuous_firstWall K θ).min (by unfold secondWall; fun_prop)).continuousAt.eventually
      (lt_mem_nhds hcθ)).mono fun x' h =>
        h.trans_le (cornerWall_le_sweptNiche (sweptWallValues_bddAbove hK hα x') hθ)
  · exact .of_forall fun x' => hc.trans_le (sweptNiche_nonneg K α x')

private theorem measurable_partialBarrier {K : Set Plane} (hK : IsCompact K)
    {α : ℝ} (hα0 : 0 < α) (hα : α ≤ Real.pi / 2) :
    Measurable (partialBarrier K α) :=
  (measurable_sweptNiche hK hα0 hα).max (continuous_firstWall K α).measurable

/- ## Genuine bounds and integrability on compact horizontal intervals -/

private theorem abs_le_endpoint_sum_of_mem_Icc {l r x : ℝ} (hx : x ∈ Icc l r) :
    |x| ≤ |l| + |r| := by
  apply abs_le.mpr
  constructor <;> linarith [hx.1, hx.2, neg_abs_le l, le_abs_self r, abs_nonneg l, abs_nonneg r]

private theorem exists_sweptNiche_bound_Icc {K : Set Plane} (hK : IsCompact K)
    {α : ℝ} (hα0 : 0 < α) (hα : α ≤ Real.pi / 2) (l r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc l r, sweptNiche K α x ≤ C := by
  obtain ⟨C, hC, hS⟩ := exists_support_upper_bound_quarterTurn hK
  refine ⟨2 * (C + 1 + |l| + |r|), by positivity, fun x hx =>
    sweptNiche_le_of_forall hα0 (by positivity) fun θ hθ => ?_⟩
  have hθ' : θ ∈ Ioo (0 : ℝ) (Real.pi / 2) := ⟨hθ.1, hθ.2.trans_le hα⟩
  obtain ⟨hu, hv⟩ := hS θ (Ioo_subset_Icc_self hθ')
  linarith [cornerWall_le_of_support_bounds hC hθ' hu hv x, abs_le_endpoint_sum_of_mem_Icc hx]

private theorem integrableOn_sweptNiche_Icc {K : Set Plane} (hK : IsCompact K)
    {α : ℝ} (hα0 : 0 < α) (hα : α ≤ Real.pi / 2) (l r : ℝ) :
    IntegrableOn (sweptNiche K α) (Icc l r) := by
  obtain ⟨C, -, hC⟩ := exists_sweptNiche_bound_Icc hK hα0 hα l r
  refine .of_bound measure_Icc_lt_top (measurable_sweptNiche hK hα0 hα).aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sweptNiche_nonneg K α x)]
  exact hC x hx

private theorem integrableOn_partialBarrier_Icc {K : Set Plane} (hK : IsCompact K)
    {α : ℝ} (hα0 : 0 < α) (hα : α ≤ Real.pi / 2) (l r : ℝ) :
    IntegrableOn (partialBarrier K α) (Icc l r) :=
  (integrableOn_sweptNiche_Icc hK hα0 hα l r).sup (continuous_firstWall K α).integrableOn_Icc

/- ## The companion roof integrals -/

/-- The zero-extended cap roof is measurable and lies in `[0,1]` for every
compact set in the unit strip, so it is integrable on any finite interval. -/
private theorem integrableOn_capRoof_Icc {K : Set Plane} (hK : IsCompact K)
    (hStrip : K ⊆ unitStrip) (l r : ℝ) :
    IntegrableOn (capRoof K) (Icc l r) := by
  have hK0 : ∀ p ∈ K, 0 ≤ p.2 := fun p hp => (hStrip hp).1
  refine .of_bound measure_Icc_lt_top (measurable_capRoof hK hK0).aestronglyMeasurable 1
    (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (capRoof_nonneg hK hK0 x)]
  exact capRoof_le_one hK hStrip x

private theorem integrableOn_roofDeficit_Icc {K : Set Plane} (hK : IsCompact K)
    (hStrip : K ⊆ unitStrip) (l r : ℝ) :
    IntegrableOn (fun x => 1 - capRoof K x) (Icc l r) :=
  (integrableOn_const measure_Icc_lt_top.ne).sub (integrableOn_capRoof_Icc hK hStrip l r)

private theorem IsDownwardCap.integrableOn_capRoof_Icc {U : Set Plane}
    (hU : IsDownwardCap U) (l r : ℝ) : IntegrableOn (capRoof U) (Icc l r) :=
  AmbidextrousSofa.integrableOn_capRoof_Icc hU.isCompact hU.inStrip l r

private theorem IsDownwardCap.integrableOn_roofDeficit_Icc {U : Set Plane}
    (hU : IsDownwardCap U) (l r : ℝ) :
    IntegrableOn (fun x => 1 - capRoof U x) (Icc l r) :=
  AmbidextrousSofa.integrableOn_roofDeficit_Icc hU.isCompact hU.inStrip l r

end AmbidextrousSofa
end Mod16

-- === [18/22] AmbidextrousSofa.Measure.Partition ===
section Mod17
/-
# Integrated spatial partition and its equality conditions

This module passes from the pointwise identities to real Lebesgue integrals.
The horizontal projection is split into a measurable middle set and its
complement. Equal measure of those pieces cancels the constant terms. The
standard middle half of a closed interval is proved to have that property.

The resulting spatial scores are genuine integrals of roofs and barriers.
The exact identity holds even when some signed fibers are negative. Only
the final ordinary-area corollaries use nonnegative physical fibers and
measurable envelope containment. No universal sharp bound on a spatial
score is postulated or proved here.
-/


open Set MeasureTheory

namespace AmbidextrousSofa

/- ## The middle half has the required measure -/

/-- The middle half of the closed horizontal interval `[l,r]`. -/
private def middleHalfInterval (l r : ℝ) : Set ℝ :=
  Icc (l + (r - l) / 4) (r - (r - l) / 4)

private theorem measurableSet_middleHalfInterval (l r : ℝ) :
    MeasurableSet (middleHalfInterval l r) :=
  measurableSet_Icc

private theorem middleHalfInterval_subset {l r : ℝ} (hlr : l ≤ r) :
    middleHalfInterval l r ⊆ Icc l r :=
  Icc_subset_Icc (by linarith) (by linarith)

private theorem volumeReal_middleHalfInterval {l r : ℝ} (hlr : l ≤ r) :
    volume.real (middleHalfInterval l r) = (r - l) / 2 := by
  rw [middleHalfInterval, Real.volume_real_Icc_of_le (by linarith)]
  ring

private theorem volumeReal_exterior_middleHalfInterval {l r : ℝ} (hlr : l ≤ r) :
    volume.real (Icc l r \ middleHalfInterval l r) = (r - l) / 2 := by
  rw [measureReal_sdiff (middleHalfInterval_subset hlr) measurableSet_Icc measure_Icc_lt_top.ne,
    Real.volume_real_Icc_of_le hlr, volumeReal_middleHalfInterval hlr]
  ring

/-- The two exterior quarters together have the same measure as the middle half. -/
private theorem middleHalfInterval_measure_balance {l r : ℝ} (hlr : l ≤ r) :
    volume.real (middleHalfInterval l r) =
      volume.real (Icc l r \ middleHalfInterval l r) := by
  rw [volumeReal_middleHalfInterval hlr, volumeReal_exterior_middleHalfInterval hlr]

/- ## Scores, defects, and integrability -/

/-- The spatial score associated with a roof deficit `d` and a niche barrier `n`.
The actual roof is `1-d`; the middle barrier is charged separately. -/
private def spatialScore (I J : Set ℝ) (d n : ℝ → ℝ) : ℝ :=
  (∫ x in I \ J, 1 - d x) - ∫ x in J, n x

/-- The integrated relaxation defect, keeping the middle and exterior terms separate. -/
private def integratedPartitionDefect (I J : Set ℝ) (dU dV nU nV : ℝ → ℝ) : ℝ :=
  (∫ x in J, middlePartitionDefect (dU x) (dV x) (nU x) (nV x)) +
    ∫ x in I \ J, exteriorPartitionDefect (dU x) (dV x) (nU x) (nV x)

private theorem integratedPartitionDefect_nonneg
    (I J : Set ℝ) (dU dV nU nV : ℝ → ℝ) :
    0 ≤ integratedPartitionDefect I J dU dV nU nV :=
  add_nonneg (integral_nonneg fun x => middlePartitionDefect_nonneg (dU x) (dV x) (nU x) (nV x))
    (integral_nonneg fun x => exteriorPartitionDefect_nonneg (dU x) (dV x) (nU x) (nV x))

/- ## Integrating the exact pointwise identities -/

/-- The integrated partition defect identity, for any measurable equal-measure split.
Signed fibers need not be
nonnegative. All integral identifications are proved from the wall functions. -/
private theorem integrated_partition_defect_identity
    {I J : Set ℝ} {dU dV nU nV : ℝ → ℝ}
    (hJ : MeasurableSet J) (hJI : J ⊆ I) (hFinite : volume I ≠ ⊤)
    (hBalance : volume.real J = volume.real (I \ J))
    (hdU : IntegrableOn dU I) (hdV : IntegrableOn dV I)
    (hnU : IntegrableOn nU I) (hnV : IntegrableOn nV I) :
    spatialScore I J dU nU + spatialScore I J dV nV -
        (∫ x in I, signedFiberLength (dU x) (dV x) (nU x) (nV x)) =
      integratedPartitionDefect I J dU dV nU nV := by
  have h1 : IntegrableOn (fun _ : ℝ => (1 : ℝ)) I := integrableOn_const hFinite
  have hs := integrableOn_signedFiberLength hFinite hdU hdV hnU hnV
  have hE : I \ J ⊆ I := sdiff_subset
  unfold spatialScore integratedPartitionDefect
  simp only [← middle_partition_defect_identity, ← exterior_partition_defect_identity]
  rw [integral_sub (IntegrableOn.mono_set ((h1.sub' hnU).sub' hnV) hJI) (hs.mono_set hJI),
    integral_sub (IntegrableOn.mono_set ((h1.sub' hdU).sub' hdV) hE) (hs.mono_set hE),
    integral_sub (IntegrableOn.mono_set (h1.sub' hnU) hJI) (hnV.mono_set hJI),
    integral_sub (IntegrableOn.mono_set (h1.sub' hdU) hE) (hdV.mono_set hE),
    integral_sub (h1.mono_set hJI) (hnU.mono_set hJI),
    integral_sub (h1.mono_set hE) (hdU.mono_set hE), integral_sub (h1.mono_set hE) (hdV.mono_set hE),
    setIntegral_sdiff hJ hs hJI]
  simp only [setIntegral_const, smul_eq_mul, mul_one]
  linarith

/- ## Ordinary-area enclosure, with physical fibers -/

/- ## Exact actual-body decomposition -/

/-- The four-term deficit as an exact ordinary-area identity with explicitly constructed
integral scores and set-difference filling defect. It is valid for every real
comparison constant `C`. -/
private theorem actualBody_four_term_deficit_identity
    (C : ℝ) {S : Set Plane} {I J : Set ℝ} {dU dV nU nV : ℝ → ℝ}
    (hS : S ⊆ fourWallEnvelope I dU dV nU nV) (hMeasS : MeasurableSet S)
    (hI : MeasurableSet I) (hJ : MeasurableSet J) (hJI : J ⊆ I)
    (hFinite : volume I ≠ ⊤) (hBalance : volume.real J = volume.real (I \ J))
    (hdU : Measurable dU) (hdV : Measurable dV)
    (hnU : Measurable nU) (hnV : Measurable nV)
    (hidU : IntegrableOn dU I) (hidV : IntegrableOn dV I)
    (hinU : IntegrableOn nU I) (hinV : IntegrableOn nV I)
    (hNonneg : ∀ᵐ x ∂volume.restrict I,
      0 ≤ signedFiberLength (dU x) (dV x) (nU x) (nV x)) :
    C - volume.real S =
      (C / 2 - spatialScore I J dU nU) +
        (C / 2 - spatialScore I J dV nV) +
        integratedPartitionDefect I J dU dV nU nV +
        volume.real (fourWallEnvelope I dU dV nU nV \ S) := by
  have := integrated_partition_defect_identity hJ hJI hFinite hBalance hidU hidV hinU hinV
  have := volumeReal_sdiff_fourWallEnvelope_eq_signedIntegral_sub hS hMeasS hI hdU hdV hnU hnV
    (integrableOn_signedFiberLength hFinite hidU hidV hinU hinV) hNonneg
  linarith

end AmbidextrousSofa
end Mod17

-- === [19/22] AmbidextrousSofa.ExactConstant ===
section Mod18
/-
# The exact ambidextrous reference constant

The cubic `4Y³ + 3Y - 1` has a unique real root, which is positive and lies strictly between
`2 / 7` and `3 / 10`. The definitions of `Y`, `beta`, and `M` use that proved
existence result; no area or optimality statement is assumed here.
-/


namespace AmbidextrousSofa

/-- The cubic polynomial determining the reference parameter. -/
private def cubic (y : ℝ) : ℝ := 4 * y ^ 3 + 3 * y - 1

/-- The reference cubic is strictly increasing on the entire real line. -/
private theorem cubic_strictMono : StrictMono cubic := fun x y hxy => by
  unfold cubic; nlinarith [sq_nonneg (x + y), sq_nonneg (x - y)]

/-- The intermediate value theorem supplies a positive root. -/
private theorem exists_positive_root : ∃ y : ℝ, 0 < y ∧ cubic y = 0 := by
  obtain ⟨y, hy, heq⟩ := intermediate_value_Icc (by norm_num : (2 / 7 : ℝ) ≤ 3 / 10)
    (by unfold cubic; fun_prop : Continuous cubic).continuousOn
    (by norm_num [cubic] : (0 : ℝ) ∈ Set.Icc (cubic (2 / 7)) (cubic (3 / 10)))
  exact ⟨y, by linarith [hy.1], heq⟩

/-- The reference parameter, selected from the proved positive-root existence. -/
private def Y : ℝ := Classical.choose exists_positive_root

/-- The selected parameter is positive. -/
private theorem Y_pos : 0 < Y := (Classical.choose_spec exists_positive_root).1

/-- The selected parameter is a root of the cubic. -/
private theorem Y_cubic : cubic Y = 0 := (Classical.choose_spec exists_positive_root).2

/-- The defining equation of `Y`. -/
private theorem Y_equation : 4 * Y ^ 3 + 3 * Y = 1 := sub_eq_zero.mp Y_cubic

/-- Every real solution of the cubic is the selected parameter. -/
private theorem eq_Y_of_cubic_eq_zero {y : ℝ} (hy : cubic y = 0) : y = Y :=
  cubic_strictMono.injective (hy.trans Y_cubic.symm)

/-- The lower rational bound used in the geometric reference construction. -/
private theorem two_sevenths_lt_Y : (2 / 7 : ℝ) < Y :=
  cubic_strictMono.lt_iff_lt.mp (by rw [Y_cubic]; norm_num [cubic])

/-- The upper rational bound used in the geometric reference construction. -/
private theorem Y_lt_three_tenths : Y < (3 / 10 : ℝ) :=
  cubic_strictMono.lt_iff_lt.mp (by rw [Y_cubic]; norm_num [cubic])

/-- The parameter is nonzero, as needed for later reciprocal formulas. -/
private theorem Y_ne_zero : Y ≠ 0 := Y_pos.ne'

/-- The reference switching angle. -/
private def beta : ℝ := Real.arctan Y

/-- The reference switching angle is positive. -/
private theorem beta_pos : 0 < beta := Real.arctan_pos.mpr Y_pos

/-- The switching angle is strictly less than a quarter turn. -/
private theorem beta_lt_pi_div_two : beta < Real.pi / 2 := Real.arctan_lt_pi_div_two Y

/-- The reference switching angle lies before the midpoint of a quarter turn. -/
private theorem beta_lt_pi_div_four : beta < Real.pi / 4 := by
  rw [beta, ← Real.arctan_one]
  exact Real.arctan_strictMono (by linarith [Y_lt_three_tenths])

/-- The trigonometric parameter recovers the cubic root exactly. -/
private theorem tan_beta : Real.tan beta = Y := Real.tan_arctan Y

/-- The exact candidate area constant. This definition asserts no area bound. -/
private def M : ℝ := 1 + 4 * Y ^ 2 + beta

/-- A first elementary lower bound on the reference constant. -/
private theorem one_lt_M : 1 < M := by unfold M; linarith [sq_nonneg Y, beta_pos]

/-- A division-free form of the identity `M = 1 / Y - 2 + beta`. -/
private theorem M_sub_beta_add_two_mul_Y : (M - beta + 2) * Y = 1 := by
  unfold M; linear_combination Y_equation

end AmbidextrousSofa
end Mod18

-- === [20/22] AmbidextrousSofa.Measure.CapScore ===
section Mod19
/-
# Actual cap scores and the elementary width branch

The scalar score is now instantiated with the actual cap roof, its actual
horizontal projection endpoints, and the full partial barrier including the
terminal wall. All those functions have the measurability and integrability
properties established in the preceding modules.

This file proves the elementary bound `capScore U α ≤ capWidth U / 2`.
It uses only the cap's height at most one and the barrier's nonnegativity.
Consequently widths strictly below `M` are a strictly suboptimal scalar
branch. No universal bound for larger widths is assumed or claimed.
-/


open Set MeasureTheory

namespace AmbidextrousSofa

/-- The deficit of the zero-extended actual cap roof from the strip height. -/
private def roofDeficit (U : Set Plane) (x : ℝ) : ℝ := 1 - capRoof U x

/-- The width of the actual horizontal projection. -/
private def capWidth (U : Set Plane) : ℝ := horizontalRight U - horizontalLeft U

/-- The scalar spatial score, with the body's own projection window and
its entire partial barrier. -/
private def capScore (U : Set Plane) (α : ℝ) : ℝ :=
  spatialScore (Icc (horizontalLeft U) (horizontalRight U))
    (middleHalfInterval (horizontalLeft U) (horizontalRight U))
    (roofDeficit U) (partialBarrier U α)

private theorem IsDownwardCap.measurable_roofDeficit {U : Set Plane} (hU : IsDownwardCap U) :
    Measurable (roofDeficit U) :=
  measurable_const.sub hU.measurable_capRoof

private theorem IsDownwardCap.capWidth_nonneg {U : Set Plane} (hU : IsDownwardCap U) : 0 ≤ capWidth U :=
  sub_nonneg.mpr (horizontalLeft_le_horizontalRight hU.nonempty hU.isCompact)

/-- The quarter points and the middle half of a centered horizontal projection `[-2C, 2C]`. -/
private theorem centered_quarter_points {U : Set Plane} {C : ℝ} (hl : horizontalLeft U = -2 * C)
    (hr : horizontalRight U = 2 * C) :
    horizontalLeft U + (horizontalRight U - horizontalLeft U) / 4 = -C ∧
      horizontalRight U - (horizontalRight U - horizontalLeft U) / 4 = C ∧
      middleHalfInterval (horizontalLeft U) (horizontalRight U) = Icc (-C) C := by
  rw [middleHalfInterval, hl, hr]
  exact ⟨by ring, by ring, by congr 1 <;> ring⟩

/-- The score is an ordinary exterior roof integral minus a middle barrier integral. -/
private theorem capScore_eq_integrals (U : Set Plane) (α : ℝ) :
    capScore U α =
      (∫ x in Icc (horizontalLeft U) (horizontalRight U) \
          middleHalfInterval (horizontalLeft U) (horizontalRight U), capRoof U x) -
        ∫ x in middleHalfInterval (horizontalLeft U) (horizontalRight U), partialBarrier U α x := by
  simp only [capScore, spatialScore, roofDeficit, sub_sub_cancel]

/-- At a full quarter-turn the retained terminal wall has already been proved
redundant for a downward cap; the score therefore uses the whole swept niche. -/
private theorem IsDownwardCap.capScore_pi_div_two {U : Set Plane} (hU : IsDownwardCap U) :
    capScore U (Real.pi / 2) =
      (∫ x in Icc (horizontalLeft U) (horizontalRight U) \
          middleHalfInterval (horizontalLeft U) (horizontalRight U), capRoof U x) -
        ∫ x in middleHalfInterval (horizontalLeft U) (horizontalRight U),
          sweptNiche U (Real.pi / 2) x := by
  simp only [capScore_eq_integrals, hU.partialBarrier_pi_div_two]

/-- The elementary scalar branch. It holds for every real `α`: the roof is
at most one and the barrier is nonnegative. For meaningful passage angles,
the separate barrier analysis also guarantees both integrals are integrable. -/
private theorem IsDownwardCap.capScore_le_half_width {U : Set Plane}
    (hU : IsDownwardCap U) (α : ℝ) : capScore U α ≤ capWidth U / 2 := by
  rw [capScore_eq_integrals, sub_le_iff_le_add]
  calc _ ≤ ∫ _ in Icc (horizontalLeft U) (horizontalRight U) \
          middleHalfInterval (horizontalLeft U) (horizontalRight U), (1 : ℝ) :=
        setIntegral_mono_on ((hU.integrableOn_capRoof_Icc _ _).mono_set sdiff_subset)
          ((integrableOn_const measure_Icc_lt_top.ne).mono_set sdiff_subset)
          (measurableSet_Icc.diff (measurableSet_middleHalfInterval _ _))
          fun x _ => capRoof_le_one hU.isCompact hU.inStrip x
    _ = capWidth U / 2 := by
        rw [setIntegral_const, smul_eq_mul, mul_one, volumeReal_exterior_middleHalfInterval
          (horizontalLeft_le_horizontalRight hU.nonempty hU.isCompact), capWidth]
    _ ≤ _ := le_add_of_nonneg_right (integral_nonneg (partialBarrier_nonneg U α))

/-- A scalar competitor at the reference value must survive the width cutoff. -/
private theorem IsDownwardCap.width_ge_M_of_capScore_ge_half_M {U : Set Plane}
    (hU : IsDownwardCap U) {α : ℝ} (hScore : M / 2 ≤ capScore U α) : M ≤ capWidth U := by
  linarith [hU.capScore_le_half_width α]

end AmbidextrousSofa
end Mod19

-- === [21/22] AmbidextrousSofa.Measure.CapAssembly ===
section Mod20
/-
# The actual two-cap area inequality and exact deficit

Both caps are constructed from the original compact connected body. Its
connected projection gives a physical point in every horizontal fiber, which
justifies replacing positive-part fiber length by signed fiber length. Roof
and barrier measurability, integrability, and the common middle-half domain
are supplied by the preceding geometric results.

The main area inequality bounds the actual body by its two actual cap scores.
The exact deficit separates the two scalar score deficits, the partition
defect, and the area missing from the physical envelope. No sharp scalar cap
bound is assumed in either theorem. Establishing those bounds on the full cap
domain remains a later task.
-/


open Set MeasureTheory

namespace AmbidextrousSofa

/-- The interval is defined from the original body's own projection endpoints. -/
private def bodyProjectionInterval (S : Set Plane) : Set ℝ := Icc (horizontalLeft S) (horizontalRight S)

private def bodyMiddleInterval (S : Set Plane) : Set ℝ :=
  middleHalfInterval (horizontalLeft S) (horizontalRight S)

/-- The physical envelope defined by both actual hull caps and both whole-angle barriers. -/
private def actualCapEnvelope (S : Set Plane) (α γ : ℝ) : Set Plane :=
  fourWallEnvelope (bodyProjectionInterval S)
    (roofDeficit (upperHullCap S)) (roofDeficit (reflectedHullCap S))
    (partialBarrier (upperHullCap S) α) (partialBarrier (reflectedHullCap S) γ)

/-- The exact integrated partition loss for the actual pair of caps. -/
private def actualPartitionDefect (S : Set Plane) (α γ : ℝ) : ℝ :=
  integratedPartitionDefect (bodyProjectionInterval S) (bodyMiddleInterval S)
    (roofDeficit (upperHullCap S)) (roofDeficit (reflectedHullCap S))
    (partialBarrier (upperHullCap S) α) (partialBarrier (reflectedHullCap S) γ)

private theorem actualPartitionDefect_nonneg (S : Set Plane) (α γ : ℝ) : 0 ≤ actualPartitionDefect S α γ :=
  integratedPartitionDefect_nonneg _ _ _ _ _ _

private theorem bodyProjectionInterval_eq_projection {S : Set Plane} (hS : IsCompact S)
    (hconn : IsConnected S) : bodyProjectionInterval S = horizontalProjection S :=
  (horizontalProjection_eq_Icc_of_isConnected hS hconn).symm

/-- Geometric containment in the actual four-wall envelope. -/
private theorem subset_actualCapEnvelope {S : Set Plane} (hS : IsCompact S)
    (hconn : IsConnected S) (hstrip : S ⊆ unitStrip) {α γ : ℝ}
    (hU : AngularConstraints S (upperHullCap S) α)
    (hV : AngularConstraints (reflect '' S) (reflectedHullCap S) γ) :
    S ⊆ actualCapEnvelope S α γ := fun p hp => by
  have hroof := originalPoint_roof_bounds hS hstrip hp
  have hupper : partialBarrier (reflectedHullCap S) γ p.1 ≤ 1 - p.2 :=
    hV.partialBarrier_le (image_reflect_subset_unitStrip hstrip) (mem_image_of_mem reflect hp)
  exact ⟨bodyProjectionInterval_eq_projection hS hconn ▸ mem_image_of_mem Prod.fst hp, hroof.1,
    hU.partialBarrier_le hstrip hp, by unfold roofDeficit; linarith [hroof.2], by linarith⟩

/-- The four-term deficit identity for the hull caps, their barriers, and the missing area.
The identity is valid for every comparison constant; it does not claim scalar optimality. -/
private theorem actual_cap_four_term_deficit (C : ℝ) {S : Set Plane} (hS : IsCompact S)
    (hconn : IsConnected S) (hstrip : S ⊆ unitStrip) {α γ : ℝ}
    (hU : AngularConstraints S (upperHullCap S) α)
    (hV : AngularConstraints (reflect '' S) (reflectedHullCap S) γ) :
    C - volume.real S = (C / 2 - capScore (upperHullCap S) α) +
      (C / 2 - capScore (reflectedHullCap S) γ) + actualPartitionDefect S α γ +
        volume.real (actualCapEnvelope S α γ \ S) := by
  have hcapU := isDownwardCap_upperHullCap hconn.nonempty hS hstrip
  have hcapV := isDownwardCap_reflectedHullCap hconn.nonempty hS hstrip
  have hlr := horizontalLeft_le_horizontalRight hconn.nonempty hS
  have hsub := subset_actualCapEnvelope hS hconn hstrip hU hV
  have hidentity := actualBody_four_term_deficit_identity C hsub hS.measurableSet
    measurableSet_Icc (measurableSet_middleHalfInterval _ _) (middleHalfInterval_subset hlr)
    measure_Icc_lt_top.ne (middleHalfInterval_measure_balance hlr)
    hcapU.measurable_roofDeficit hcapV.measurable_roofDeficit
    (measurable_partialBarrier hcapU.isCompact hU.angle_pos hU.angle_le)
    (measurable_partialBarrier hcapV.isCompact hV.angle_pos hV.angle_le)
    (hcapU.integrableOn_roofDeficit_Icc _ _) (hcapV.integrableOn_roofDeficit_Icc _ _)
    (integrableOn_partialBarrier_Icc hcapU.isCompact hU.angle_pos hU.angle_le _ _)
    (integrableOn_partialBarrier_Icc hcapV.isCompact hV.angle_pos hV.angle_le _ _)
    -- Connectedness supplies an original point in every fiber, hence nonnegative length.
    ((ae_restrict_mem measurableSet_Icc).mono (signedFiberLength_nonneg_on_of_subset_projection
      hsub (bodyProjectionInterval_eq_projection hS hconn).subset))
  -- Both caps use exactly the original left and right endpoints.
  obtain ⟨hU', hV'⟩ := hullCaps_horizontalProjection_eq_original hS hconn hstrip
  simpa only [capScore, actualPartitionDefect, actualCapEnvelope, bodyProjectionInterval,
    bodyMiddleInterval, horizontalLeft, horizontalRight, hU', hV'] using hidentity

/-- The actual compact connected body is bounded by its two genuine cap scores.
All regularity and integration hypotheses are discharged here. -/
private theorem volumeReal_le_actual_capScore_sum {S : Set Plane} (hS : IsCompact S)
    (hconn : IsConnected S) (hstrip : S ⊆ unitStrip) {α γ : ℝ}
    (hU : AngularConstraints S (upperHullCap S) α)
    (hV : AngularConstraints (reflect '' S) (reflectedHullCap S) γ) :
    volume.real S ≤ capScore (upperHullCap S) α + capScore (reflectedHullCap S) γ := by
  have h := actual_cap_four_term_deficit 0 hS hconn hstrip hU hV
  have h0 := actualPartitionDefect_nonneg S α γ
  have h1 : 0 ≤ volume.real (actualCapEnvelope S α γ \ S) := measureReal_nonneg
  linarith

end AmbidextrousSofa
end Mod20

-- === [22/22] AmbidextrousSofa.Geometry.MotionReduction ===
section Mod21
/-
# Reduction of the original independent passages to the two actual caps

For area greater than `√2`, the wrong-handed frame is excluded by its exact
horizontal sections. The outgoing strip then forces the terminal frame past
`π/4`. A continuous angle lift either visits `π/2`, or has an actual terminal
angle strictly between `π/4` and `π/2`. This argument uses no monotonicity and
does not replace a proper terminal wall by an artificial quarter-turn wall.

The two passages are treated independently. Reflection converts the upper
passage to a lower one, while preserving the area of the actual body. Combined
with a common incoming rigid normalization, this supplies the actual two-cap
area bound from `IsAmbidextrous` itself. For two given passages,
`exists_normalized_angularConstraints_of_passages` also says which of the two
cases each angle is in, in terms of the original angles of the passages.
-/


open Set MeasureTheory

namespace AmbidextrousSofa

/-- A large sofa cannot even pass below the forbidden angle: continuity would
force it to visit that angle first. -/
private theorem Passage.frameAngle_gt_neg_pi_div_four
    {S : Set Plane} {path : RigidMotionPath}
    (h : Passage S lowerHall incomingArm lowerOutgoingArm path)
    (hstrip : S ⊆ unitStrip) (hstart : path.angle 0 = 0)
    (harea : Real.sqrt 2 < volume.real S) {t : ℝ} (ht : t ∈ motionInterval) :
    -(Real.pi / 4) < -path.angle t := by
  by_contra! hle
  obtain ⟨s, hs, hsangle⟩ := RigidMotionPath.exists_frameAngle_of_reaches hstart ht rfl
    (θ := -(Real.pi / 4)) (Icc_subset_uIcc' ⟨hle, by linarith [Real.pi_pos]⟩)
  -- the placement at time `s` confines the body to the translated wrong-way frame hallway
  refine harea.not_ge (volumeReal_le_sqrt_two_of_wrongWay_frameHall hstrip
    (a := -(path.shift s).1) (b := -(path.shift s).2) fun p hp => ?_)
  rw [← hsangle]
  exact h.subset_frameHall_at hs hp

/-- Every large normalized lower passage supplies either a visited quarter
turn or its genuine proper terminal angle, together with all intervening
frames and the correct endpoint support wall. -/
private theorem Passage.exists_effectiveAngle
    {S : Set Plane} {path : RigidMotionPath}
    (h : Passage S lowerHall incomingArm lowerOutgoingArm path)
    (hS : IsCompact S) (hne : S.Nonempty) (hstrip : S ⊆ unitStrip)
    (hstart : path.angle 0 = 0) (harea : Real.sqrt 2 < volume.real S) :
    ∃ α : ℝ, Real.pi / 4 < α ∧ α ≤ Real.pi / 2 ∧
      AngularConstraints S (actualHull S) α ∧
      ((α = Real.pi / 2 ∧ ∃ t ∈ motionInterval, -path.angle t = Real.pi / 2) ∨
        (α = -path.angle 1 ∧ α < Real.pi / 2)) := by
  by_cases hfull : ∃ t ∈ motionInterval, -path.angle t = Real.pi / 2
  · obtain ⟨t, ht, htangle⟩ := hfull
    exact ⟨Real.pi / 2, by linarith [Real.pi_pos], le_rfl,
      h.angularConstraints_of_reaches_pi_div_two hS hne hstrip hstart ht htangle,
      Or.inl ⟨rfl, t, ht, htangle⟩⟩
  -- the terminal strip rules out all remaining endpoint angles up to `π/4`
  have hend : Real.pi / 4 < -path.angle 1 := by
    by_contra! hhigh
    exact harea.not_ge (volumeReal_le_sqrt_two_of_unitStrip_and_smallAngleStrip hstrip
      ⟨(h.frameAngle_gt_neg_pi_div_four hstrip hstart harea ⟨zero_le_one, le_rfl⟩).le, hhigh⟩
      h.terminal_frameStrip)
  have hendL : -path.angle 1 < Real.pi / 2 := by
    by_contra! hnot
    exact hfull (RigidMotionPath.exists_frameAngle_of_terminal hstart rfl
      ⟨by linarith [Real.pi_pos], hnot⟩)
  exact ⟨-path.angle 1, hend, hendL.le, h.angularConstraints_of_terminal hS hne hstart rfl
    (by linarith [Real.pi_pos]) hendL.le, Or.inr ⟨rfl, hendL⟩⟩

/-- Both actual cap constraints are obtained from independent original paths.
The two selected endpoint angles may differ, and each selected proper angle
retains the outgoing wall of its own passage. Each angle is either the quarter
turn, which its passage reaches at some time, or the final angle of its passage,
below `π/2`: the lower passage turns clockwise, and the upper one, whose
reflection is a lower passage, counterclockwise. -/
private theorem hullCap_constraints_of_large_passages {S : Set Plane}
    (hS : IsCompact S) (hne : S.Nonempty) (hstrip : S ⊆ unitStrip)
    {lower upper : RigidMotionPath}
    (hlower : Passage S lowerHall incomingArm lowerOutgoingArm lower)
    (hupper : Passage S upperHall incomingArm upperOutgoingArm upper)
    (hlower0 : lower.angle 0 = 0) (hupper0 : upper.angle 0 = 0)
    (harea : Real.sqrt 2 < volume.real S) :
    ∃ α γ : ℝ, Real.pi / 4 < α ∧ Real.pi / 4 < γ ∧
      AngularConstraints S (upperHullCap S) α ∧
      AngularConstraints (reflect '' S) (reflectedHullCap S) γ ∧
      ((α = Real.pi / 2 ∧ ∃ t ∈ motionInterval, -lower.angle t = Real.pi / 2) ∨
        (α = -lower.angle 1 ∧ α < Real.pi / 2)) ∧
      ((γ = Real.pi / 2 ∧ ∃ t ∈ motionInterval, upper.angle t = Real.pi / 2) ∨
        (γ = upper.angle 1 ∧ γ < Real.pi / 2)) := by
  obtain ⟨α, hα, -, hU, hαr⟩ := hlower.exists_effectiveAngle hS hne hstrip hlower0 harea
  have hSh := isCompact_image_reflect hS
  have hSn := hne.image reflect
  have hSstrip := image_reflect_subset_unitStrip hstrip
  obtain ⟨γ, hγ, -, hV, hγr⟩ := hupper.reflected.exists_effectiveAngle hSh hSn hSstrip
    (by simp [RigidMotionPath.reflected, hupper0]) (by rwa [volumeReal_image_reflect])
  refine ⟨α, γ, hα, hγ, hU.upperCap (isCompact_actualHull hS) (actualHull_nonempty hne)
    (fun _ hp => (actualHull_subset_unitStrip hstrip hp).1), ?_, hαr, ?_⟩
  · simpa only [reflectedHullCap, actualHull_reflect] using
      hV.upperCap (isCompact_actualHull hSh) (actualHull_nonempty hSn)
        (fun _ hp => (actualHull_subset_unitStrip hSstrip hp).1)
  · simpa only [RigidMotionPath.reflected, neg_neg] using hγr

/-- The large-area original domain admits an area-preserving incoming
normalization and the complete two-cap angular data. These are conclusions,
not hidden premises in the definition of an ambidextrous sofa. -/
private theorem IsAmbidextrous.exists_normalized_angularConstraints
    {S : Set Plane} (hS : IsAmbidextrous S) (harea : Real.sqrt 2 < volume.real S) :
    ∃ (θ : ℝ) (v : Plane) (α γ : ℝ),
      let T := rigidMap θ v '' S
      IsAmbidextrous T ∧ T ⊆ unitStrip ∧ volume.real T = volume.real S ∧
        Real.pi / 4 < α ∧ Real.pi / 4 < γ ∧
        AngularConstraints T (upperHullCap T) α ∧
        AngularConstraints (reflect '' T) (reflectedHullCap T) γ := by
  obtain ⟨θ, v, lower, upper, hT, hstrip, hareaEq, hl0, hu0, hl, hu⟩ := hS.exists_normalized
  obtain ⟨α, γ, hα, hγ, hU, hV, -, -⟩ := hullCap_constraints_of_large_passages
    hT.isCompact hT.nonempty hstrip hl hu hl0 hu0 (hareaEq ▸ harea)
  exact ⟨θ, v, α, γ, hT, hstrip, hareaEq, hα, hγ, hU, hV⟩

/-- The two-cap angular data of `IsAmbidextrous.exists_normalized_angularConstraints`, for two
given passages that start with the same orientation, together with what each angle is. The
normalization undoes the starting placement of the lower passage. Each angle is either the full
quarter turn, which its passage reaches at some time, or the angle through which its passage has
turned at the end, less than `π/2`. The angles are measured from the common starting orientation,
clockwise for the passage through the lower hallway and counterclockwise for the upper one. -/
private theorem exists_normalized_angularConstraints_of_passages
    {S : Set Plane} (hS : IsCompact S) (hconn : IsConnected S)
    {lower upper : RigidMotionPath} (horient : SameInitialOrientation lower upper)
    (hlower : Passage S lowerHall incomingArm lowerOutgoingArm lower)
    (hupper : Passage S upperHall incomingArm upperOutgoingArm upper)
    (harea : Real.sqrt 2 < volume.real S) :
    ∃ (θ : ℝ) (v : Plane) (α γ : ℝ),
      let T := rigidMap θ v '' S
      IsAmbidextrous T ∧ T ⊆ unitStrip ∧ volume.real T = volume.real S ∧
        Real.pi / 4 < α ∧ Real.pi / 4 < γ ∧
        AngularConstraints T (upperHullCap T) α ∧
        AngularConstraints (reflect '' T) (reflectedHullCap T) γ ∧
        ((α = Real.pi / 2 ∧ ∃ t ∈ motionInterval, lower.angle t = lower.angle 0 - Real.pi / 2) ∨
          (α = lower.angle 0 - lower.angle 1 ∧ α < Real.pi / 2)) ∧
        ((γ = Real.pi / 2 ∧ ∃ t ∈ motionInterval, upper.angle t = upper.angle 0 + Real.pi / 2) ∨
          (γ = upper.angle 1 - upper.angle 0 ∧ γ < Real.pi / 2)) := by
  -- rebase both passages at the starting placement of the lower one, as in
  -- `IsAmbidextrous.exists_normalized_passages`
  have hrot : rigidMap (lower.angle 0) = rigidMap (upper.angle 0) := by
    unfold rigidMap; rw [horient]
  have hl := hlower.rebase (lower.angle 0) (lower.shift 0)
  have hu := hupper.rebase (upper.angle 0) (lower.shift 0)
  rw [← hrot] at hu
  have hstrip : rigidMap (lower.angle 0) (lower.shift 0) '' S ⊆ unitStrip :=
    fun _ hp => (hlower.start hp).2
  have hT : IsAmbidextrous (rigidMap (lower.angle 0) (lower.shift 0) '' S) :=
    ⟨hconn.nonempty.image _, hS.image (continuous_rigidMap _ _),
      hconn.image _ (continuous_rigidMap _ _).continuousOn, _, _,
      by simp [SameInitialOrientation], hl, hu⟩
  have hareaEq := volumeReal_image_rigidMap (lower.angle 0) (lower.shift 0) S
  obtain ⟨α, γ, hα, hγ, hU, hV, hαr, hγr⟩ := hullCap_constraints_of_large_passages
    hT.isCompact hT.nonempty hstrip hl hu (lower.rebase_angle_zero _) (upper.rebase_angle_zero _)
    (hareaEq ▸ harea)
  -- the rebased angles are measured from the starting angles
  simp only [RigidMotionPath.rebase] at hαr hγr
  refine ⟨lower.angle 0, lower.shift 0, α, γ, hT, hstrip, hareaEq, hα, hγ, hU, hV, ?_, ?_⟩
  · rcases hαr with ⟨hα2, t, ht, hreach⟩ | ⟨hα1, hαlt⟩
    exacts [Or.inl ⟨hα2, t, ht, by linarith⟩, Or.inr ⟨by linarith, hαlt⟩]
  · rcases hγr with ⟨hγ2, t, ht, hreach⟩ | ⟨hγ1, hγlt⟩
    exacts [Or.inl ⟨hγ2, t, ht, by linarith⟩, Or.inr ⟨by linarith, hγlt⟩]

/-- End-to-end original-domain score reduction. Small sofas are already
bounded by `√2`; every larger sofa is bounded by the sum of the two actual cap
scores after an area-preserving rigid normalization. -/
private theorem IsAmbidextrous.original_domain_score_reduction
    {S : Set Plane} (hS : IsAmbidextrous S) :
    volume.real S ≤ Real.sqrt 2 ∨
      ∃ (θ : ℝ) (v : Plane) (α γ : ℝ),
        let T := rigidMap θ v '' S
        IsAmbidextrous T ∧ T ⊆ unitStrip ∧ volume.real T = volume.real S ∧
          Real.pi / 4 < α ∧ Real.pi / 4 < γ ∧
          AngularConstraints T (upperHullCap T) α ∧
          AngularConstraints (reflect '' T) (reflectedHullCap T) γ ∧
          volume.real S ≤ capScore (upperHullCap T) α + capScore (reflectedHullCap T) γ := by
  refine (le_or_gt _ _).imp id fun harea => ?_
  obtain ⟨θ, v, α, γ, hT, hstrip, hareaEq, hα, hγ, hU, hV⟩ :=
    hS.exists_normalized_angularConstraints harea
  exact ⟨θ, v, α, γ, hT, hstrip, hareaEq, hα, hγ, hU, hV,
    hareaEq ▸ volumeReal_le_actual_capScore_sum hT.isCompact hT.isConnected hstrip hU hV⟩

end AmbidextrousSofa
end Mod21

-- === [23] FormalConjectures.Bridge (upper-bound coordinate & angle-lift half) ===
section ModBridge
open Set Real MeasureTheory
open scoped ENNReal unitInterval EuclideanGeometry

namespace AmbidextrousSofa.FCBridge

/- ## Coordinates -/

/-- The plane `ℝ²` of formal-conjectures. -/
private abbrev Point := EuclideanSpace ℝ (Fin 2)
/-- The group `E(2)` of affine isometries of `ℝ²`. -/
private abbrev Motion := Point ≃ᵃⁱ[ℝ] Point

/-- The coordinates `(p 0, p 1)` of a point of `ℝ²`. -/
private def coordinates (p : Point) : Plane := (p 0, p 1)

/-- The point of `ℝ²` with given coordinates. -/
private def point (p : Plane) : Point := !₂[p.1, p.2]

@[simp] private theorem coordinates_point (p : Plane) : coordinates (point p) = p := rfl

@[simp] private theorem point_coordinates (p : Point) : point (coordinates p) = p := by
  ext i
  fin_cases i <;> rfl

private theorem coordinates_injective : Function.Injective coordinates :=
  Function.LeftInverse.injective point_coordinates

private theorem coordinates_continuous : Continuous coordinates := by
  unfold coordinates
  fun_prop

private theorem point_continuous : Continuous point := by
  unfold point
  fun_prop

@[simp] private theorem coordinates_add (p q : Point) :
    coordinates (p + q) = coordinates p + coordinates q := rfl

/-- The coordinate map as a measurable equivalence. -/
private def coordinatesMeasurableEquiv : Point ≃ᵐ Plane :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private theorem coordinates_measurePreserving :
    MeasurePreserving coordinates (volume : Measure Point) volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

@[simp] private theorem point_coordinates_image (s : Set Point) : point '' (coordinates '' s) = s := by
  rw [image_image]
  simp only [point_coordinates, image_id']

@[simp] private theorem coordinates_point_image (s : Set Plane) : coordinates '' (point '' s) = s := by
  rw [image_image]
  simp only [coordinates_point, image_id']

/-- The coordinate map preserves volume. -/
private theorem volume_coordinates_image (s : Set Point) : volume (coordinates '' s) = volume s := by
  have h := coordinates_measurePreserving.measure_preimage_emb
    coordinatesMeasurableEquiv.measurableEmbedding (coordinates '' s)
  rw [preimage_image_eq s coordinates_injective] at h
  exact h.symm

private theorem volume_point_image (s : Set Plane) : volume (point '' s) = volume s := by
  rw [← volume_coordinates_image, coordinates_point_image]

private theorem coordinates_image_closed {s : Set Point} (hs : IsClosed s) :
    IsClosed (coordinates '' s) := by
  rw [image_eq_preimage_of_inverse point_coordinates coordinates_point]
  exact hs.preimage point_continuous

/-- The horizontal side of formal-conjectures is the incoming arm. -/
private theorem mem_horizontalHallway_iff (p : Point) :
    p ∈ _root_.MovingSofa.horizontalHallway ↔ coordinates p ∈ incomingArm := by
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    exact hxy
  · intro hp
    exact ⟨p 0, p 1, hp, by ext i; fin_cases i <;> rfl⟩

/-- The vertical side of formal-conjectures is the outgoing arm of the hallway that turns right. -/
private theorem mem_verticalHallway_iff (p : Point) :
    p ∈ _root_.MovingSofa.verticalHallway ↔ coordinates p ∈ lowerOutgoingArm := by
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    exact hxy
  · intro hp
    exact ⟨p 0, p 1, hp, by ext i; fin_cases i <;> rfl⟩

/-- The hallway of formal-conjectures is the hallway that turns right. -/
private theorem mem_hallway_iff (p : Point) : p ∈ _root_.MovingSofa.hallway ↔ coordinates p ∈ lowerHall := by
  simp only [_root_.MovingSofa.hallway, lowerHall, mem_union, mem_horizontalHallway_iff,
    mem_verticalHallway_iff]

/- ## The reflection in the line `y = 1/2` -/

/-- The reflection in `midline` is `(x, y) ↦ (x, 1 - y)`. -/
private theorem reflection_midline_apply (q : Point) :
    EuclideanGeometry.reflection _root_.MovingSofa.midline q = !₂[q 0, 1 - q 1] := by
  rw [EuclideanGeometry.reflection_apply_of_mem _root_.MovingSofa.midline q
      (AffineSubspace.self_mem_mk' _ _),
    _root_.MovingSofa.midline, AffineSubspace.direction_mk', Submodule.reflection_apply,
    Submodule.starProjection_singleton]
  ext i
  fin_cases i <;> simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.vecHead] <;> ring

/-- In coordinates, the reflection in `midline` is `reflect`. -/
private theorem coordinates_image_reflection (s : Set Point) :
    coordinates '' (EuclideanGeometry.reflection _root_.MovingSofa.midline '' s) =
      reflect '' (coordinates '' s) := by
  rw [image_image, image_image]
  congr 1
  funext p
  rw [reflection_midline_apply]
  rfl

private theorem reflection_image_point (S : Set Plane) :
    EuclideanGeometry.reflection _root_.MovingSofa.midline '' (point '' S) = point '' (reflect '' S) := by
  apply Set.image_injective.2 coordinates_injective
  rw [coordinates_image_reflection, coordinates_point_image, coordinates_point_image]

/-- The motion of the reflected body, reflected back, moves the body through the hallway that
turns left. -/
private theorem Passage.unreflected {S : Set Plane} {path : RigidMotionPath}
    (h : Passage (reflect '' S) lowerHall incomingArm lowerOutgoingArm path) :
    Passage S upperHall incomingArm upperOutgoingArm path.reflected := by
  have key (t : ℝ) (p : Plane) :
      path.reflected.placement t p = reflect (path.placement t (reflect p)) := by
    simpa only [reflect_reflect] using path.reflected_placement t (reflect p)
  refine ⟨fun t ht => ?_, ?_, ?_⟩ <;> rintro _ ⟨p, hp, rfl⟩ <;> rw [key]
  · exact (reflect_mem_lowerHall _).1 (by
      rw [reflect_reflect]; exact h.inside t ht (mem_image_of_mem _ (mem_image_of_mem _ hp)))
  · exact (reflect_mem_incomingArm _).2 (h.start (mem_image_of_mem _ (mem_image_of_mem _ hp)))
  · exact (reflect_mem_lowerOutgoingArm _).1 (by
      rw [reflect_reflect]; exact h.finish (mem_image_of_mem _ (mem_image_of_mem _ hp)))

/- ## Affine isometries preserve volume -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An affine isometry is its linear part followed by a translation. -/
private theorem affineIsometry_apply_eq (e : E ≃ᵃⁱ[ℝ] E) (x : E) :
    e x = e.linearIsometryEquiv x + e 0 := by
  simpa only [vadd_eq_add, add_zero] using e.map_vadd (0 : E) x


/- ## Rotations and translations as elements of `E(2)` -/

/-- The squared Euclidean norm in coordinates. -/
private theorem norm_sq_coordinates (p : Point) : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- The counterclockwise rotation of `ℝ²` by the angle `t`. -/
private def euclideanRotate (t : ℝ) (p : Point) : Point :=
  !₂[cos t * p 0 - sin t * p 1, sin t * p 0 + cos t * p 1]

@[simp] private theorem euclideanRotate_coordinates (t : ℝ) (p : Point) :
    coordinates (euclideanRotate t p) = rotate t (coordinates p) := rfl

private theorem euclideanRotate_norm (t : ℝ) (p : Point) : ‖euclideanRotate t p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_coordinates, norm_sq_coordinates]
  change (cos t * p 0 - sin t * p 1) ^ 2 + (sin t * p 0 + cos t * p 1) ^ 2 = (p 0) ^ 2 + (p 1) ^ 2
  linear_combination ((p 0) ^ 2 + (p 1) ^ 2) * sin_sq_add_cos_sq t


/- ## The rotation angle of a path from the identity -/

/-- The first vector of the standard basis of `ℝ²`. -/
private def basisX : Point := !₂[1, 0]
/-- The second vector of the standard basis of `ℝ²`. -/
private def basisY : Point := !₂[0, 1]
/-- The first column of the linear part of an element of `E(2)`. -/
private def leftColumn (e : Motion) : Point := e.linearIsometryEquiv basisX
/-- The second column of the linear part of an element of `E(2)`. -/
private def rightColumn (e : Motion) : Point := e.linearIsometryEquiv basisY

/-- The determinant of the linear part of an element of `E(2)`. -/
private def determinant (e : Motion) : ℝ :=
  leftColumn e 0 * rightColumn e 1 - leftColumn e 1 * rightColumn e 0

/-- Evaluation is continuous for the topology of `E(2)`. -/
private theorem continuous_motion_eval (p : Point) : Continuous (fun e : Motion => e p) := by
  let f (e : Motion) := e.toAffineIsometry.toContinuousAffineMap
  have hf : Continuous f := continuous_induced_dom
  have hd := (ContinuousAffineMap.decompLinearIsometryEquiv ℝ ℝ Point Point).continuous.comp hf
  have hlin := ((ContinuousLinearMap.apply ℝ Point p).continuous.comp hd.snd).add hd.fst
  exact hlin.congr fun e => (congrFun (f e).decomp p).symm

private theorem linear_apply_eq_sub (e : Motion) (p : Point) : e.linearIsometryEquiv p = e p - e 0 :=
  eq_sub_of_add_eq (affineIsometry_apply_eq e p).symm

/-- The linear part of the identity is the identity. -/
private theorem refl_linearIsometryEquiv_apply (p : Point) :
    (AffineIsometryEquiv.refl ℝ Point).linearIsometryEquiv p = p := rfl

private theorem continuous_linear_eval (p : Point) :
    Continuous (fun e : Motion => e.linearIsometryEquiv p) := by
  simp_rw [linear_apply_eq_sub]
  exact (continuous_motion_eval p).sub (continuous_motion_eval 0)

/-- The two columns are orthonormal. -/
private theorem column_laws (e : Motion) :
    (leftColumn e 0) ^ 2 + (leftColumn e 1) ^ 2 = 1 ∧
    (rightColumn e 0) ^ 2 + (rightColumn e 1) ^ 2 = 1 ∧
    leftColumn e 0 * rightColumn e 0 + leftColumn e 1 * rightColumn e 1 = 0 := by
  have hx : (leftColumn e 0) ^ 2 + (leftColumn e 1) ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ => r ^ 2) (e.linearIsometryEquiv.norm_map basisX)
    rw [norm_sq_coordinates, norm_sq_coordinates] at h
    simpa [leftColumn, basisX] using h
  have hy : (rightColumn e 0) ^ 2 + (rightColumn e 1) ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ => r ^ 2) (e.linearIsometryEquiv.norm_map basisY)
    rw [norm_sq_coordinates, norm_sq_coordinates] at h
    simpa [rightColumn, basisY] using h
  have hsum : (leftColumn e 0 + rightColumn e 0) ^ 2 +
      (leftColumn e 1 + rightColumn e 1) ^ 2 = 2 := by
    have h := congrArg (fun r : ℝ => r ^ 2) (e.linearIsometryEquiv.norm_map (basisX + basisY))
    rw [e.linearIsometryEquiv.map_add, norm_sq_coordinates, norm_sq_coordinates] at h
    simpa [leftColumn, rightColumn, basisX, basisY, one_add_one_eq_two] using h
  exact ⟨hx, hy, by nlinarith⟩

/-- The determinant of an element of `E(2)` is `±1`. -/
private theorem determinant_sq (e : Motion) : determinant e ^ 2 = 1 := by
  obtain ⟨hx, hy, hxy⟩ := column_laws e
  calc
    _ = ((leftColumn e 0) ^ 2 + (leftColumn e 1) ^ 2) *
        ((rightColumn e 0) ^ 2 + (rightColumn e 1) ^ 2) -
        (leftColumn e 0 * rightColumn e 0 + leftColumn e 1 * rightColumn e 1) ^ 2 := by
      unfold determinant
      ring
    _ = 1 := by rw [hx, hy, hxy]; norm_num

private theorem determinant_continuous : Continuous determinant := by
  have hx := continuous_linear_eval basisX
  have hy := continuous_linear_eval basisY
  unfold determinant leftColumn rightColumn
  fun_prop

/-- Along a continuous path from the identity, the determinant stays `1`. -/
private theorem determinant_eq_one_on_path (m : I → Motion) (hm : Continuous m)
    (hzero : m 0 = AffineIsometryEquiv.refl ℝ Point) (t : I) : determinant (m t) = 1 := by
  have hd0 : determinant (m 0) = 1 := by
    rw [hzero]
    norm_num [determinant, leftColumn, rightColumn, refl_linearIsometryEquiv_apply, basisX, basisY]
  have hc := determinant_continuous.comp hm
  have hpos : 0 < determinant (m t) := by
    by_contra h
    have hle : determinant (m t) ≤ 0 := le_of_not_gt h
    obtain ⟨u, hu⟩ := intermediate_value_univ t 0 hc
      (show (0 : ℝ) ∈ Icc (determinant (m t)) (determinant (m 0)) from
        ⟨hle, by rw [hd0]; norm_num⟩)
    have hs := determinant_sq (m u)
    rw [show determinant (m u) = 0 from hu] at hs
    norm_num at hs
  have hs := determinant_sq (m t)
  nlinarith

/-- For determinant `1`, the second column is the first rotated by a right angle. -/
private theorem rightColumn_of_determinant_one {e : Motion} (he : determinant e = 1) :
    rightColumn e 0 = -leftColumn e 1 ∧ rightColumn e 1 = leftColumn e 0 := by
  obtain ⟨hx, hy, _⟩ := column_laws e
  unfold determinant at he
  have hsum : (rightColumn e 0 + leftColumn e 1) ^ 2 +
      (rightColumn e 1 - leftColumn e 0) ^ 2 = 0 := by nlinarith
  obtain ⟨h0, h1⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp hsum
  have h0' := pow_eq_zero_iff two_ne_zero |>.mp h0
  have h1' := pow_eq_zero_iff two_ne_zero |>.mp h1
  constructor <;> linarith

/-- With determinant `1`, the first column determines the linear part. -/
private theorem linear_eq_euclideanRotate {e : Motion} {t : ℝ} (he : determinant e = 1)
    (hc : leftColumn e 0 = cos t) (hs : leftColumn e 1 = sin t) (p : Point) :
    e.linearIsometryEquiv p = euclideanRotate t p := by
  obtain ⟨h0, h1⟩ := rightColumn_of_determinant_one he
  have hp : p = (p 0) • basisX + (p 1) • basisY := by
    ext i
    fin_cases i <;> simp [basisX, basisY]
  have hl : e.linearIsometryEquiv p = (p 0) • leftColumn e + (p 1) • rightColumn e := by
    calc
      _ = e.linearIsometryEquiv ((p 0) • basisX + (p 1) • basisY) :=
        congrArg e.linearIsometryEquiv hp
      _ = _ := by simp only [map_add, map_smul, leftColumn, rightColumn]
  rw [hl]
  ext i
  fin_cases i <;> simp [euclideanRotate, h0, h1, hc, hs] <;> ring

/-- The first column of an element of `E(2)`, as a unit complex number. -/
private def firstDirection (e : Motion) : Circle :=
  ⟨⟨leftColumn e 0, leftColumn e 1⟩, by
    apply mem_sphere_zero_iff_norm.mpr
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
    rw [Complex.sq_norm]
    simpa [Complex.normSq_apply, pow_two] using (column_laws e).1⟩

private theorem firstDirection_continuous : Continuous firstDirection := by
  have hx := continuous_linear_eval basisX
  have h0 : Continuous (fun e : Motion => leftColumn e 0) := by
    unfold leftColumn
    fun_prop
  have h1 : Continuous (fun e : Motion => leftColumn e 1) := by
    unfold leftColumn
    fun_prop
  apply Continuous.subtype_mk
  exact Complex.equivRealProdCLM.symm.continuous.comp (h0.prodMk h1)

/-- A continuous path in `E(2)` from the identity is a rotation by a continuous angle, starting at
`0`, followed by a continuous translation, starting at `0`. The angle lifts the path of first
columns through the covering `ℝ → S¹`. -/
private theorem exists_angle_lift (m : I → Motion) (hm : Continuous m)
    (hzero : m 0 = AffineIsometryEquiv.refl ℝ Point) :
    ∃ (θ : I → ℝ) (c : I → Plane), Continuous θ ∧ Continuous c ∧ θ 0 = 0 ∧ c 0 = 0 ∧
      ∀ t p, coordinates (m t p) = rigidMap (θ t) (c t) (coordinates p) := by
  let γ : C(I, Circle) := ⟨fun t => firstDirection (m t), firstDirection_continuous.comp hm⟩
  have hγ0 : γ 0 = Circle.exp 0 := by
    change firstDirection (m 0) = Circle.exp 0
    rw [hzero, Circle.exp_zero]
    apply Circle.ext
    simp [firstDirection, leftColumn, basisX, refl_linearIsometryEquiv_apply, Complex.ext_iff]
  obtain ⟨θ, hθ, hθ0⟩ := Circle.isCoveringMap_exp.exists_path_lifts γ 0 hγ0
  refine ⟨θ, fun t => coordinates (m t 0), θ.continuous,
    coordinates_continuous.comp ((continuous_motion_eval 0).comp hm), hθ0, ?_, ?_⟩
  · change coordinates (m 0 0) = 0
    rw [hzero]
    rfl
  · intro t p
    have hexp : Circle.exp (θ t) = firstDirection (m t) := congrFun hθ t
    have hc : leftColumn (m t) 0 = cos (θ t) := by
      have h := congrArg (fun z : Circle => Complex.re (z : ℂ)) hexp
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at h
      exact h.symm
    have hs : leftColumn (m t) 1 = sin (θ t) := by
      have h := congrArg (fun z : Circle => Complex.im (z : ℂ)) hexp
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_im] at h
      exact h.symm
    rw [affineIsometry_apply_eq,
      linear_eq_euclideanRotate (determinant_eq_one_on_path m hm hzero t) hc hs p,
      coordinates_add, euclideanRotate_coordinates]
    rfl

/- ## Moving sofas of formal-conjectures and passages -/

/-- The clamp of `ℝ` onto `[0, 1]`. -/
private def clamp (t : ℝ) : I := projIcc 0 1 zero_le_one t

private theorem continuous_clamp : Continuous clamp := continuous_projIcc (h := zero_le_one)

private theorem clamp_zero : clamp 0 = 0 := Subtype.ext (by simp [clamp])

private theorem clamp_one : clamp 1 = 1 := Subtype.ext (by simp [clamp])

/-- The motion of a moving sofa of formal-conjectures, read in coordinates, is a passage through
the hallway that turns right, from the identity. -/
private theorem passage_of_isMovingSofa {s : Set Point} {m : I → Motion}
    (hm : _root_.MovingSofa.IsMovingSofa s m) :
    ∃ path : RigidMotionPath, path.angle 0 = 0 ∧ path.shift 0 = 0 ∧
      Passage (coordinates '' s) lowerHall incomingArm lowerOutgoingArm path := by
  obtain ⟨θ, c, hθ, hc, hθ0, hc0, hformula⟩ := exists_angle_lift m hm.continuous hm.zero
  refine ⟨⟨fun t => θ (clamp t), fun t => c (clamp t), (hθ.comp continuous_clamp).continuousOn,
    (hc.comp continuous_clamp).continuousOn⟩, by simp [clamp_zero, hθ0],
    by simp [clamp_zero, hc0], ?_, ?_, ?_⟩ <;>
    simp only [RigidMotionPath.placement]
  · rintro t - _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [← hformula]
    exact (mem_hallway_iff _).1 (hm.subset_hallway _ (mem_image_of_mem _ hp))
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [← hformula, clamp_zero, hm.zero]
    exact (mem_horizontalHallway_iff _).1 (hm.initial hp)
  · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    rw [← hformula, clamp_one]
    exact (mem_verticalHallway_iff _).1 (hm.final (mem_image_of_mem _ hp))


/-- Coordinates of a compact ambidextrous sofa of formal-conjectures form an `IsAmbidextrous`
body in `ℝ × ℝ`. Compactness is supplied directly by `R1.H1`. -/
private theorem isAmbidextrous_coordinates_of_isCompact {s : Set Point} (hcomp : IsCompact s)
    (hs : _root_.MovingSofa.IsAmbidextrousSofa s) :
    IsAmbidextrous (coordinates '' s) := by
  obtain ⟨⟨m₁, h₁⟩, ⟨m₂, h₂⟩⟩ := hs
  obtain ⟨lower, hl0, -, hl⟩ := passage_of_isMovingSofa h₁
  obtain ⟨reflected, hr0, -, hr⟩ := passage_of_isMovingSofa h₂
  rw [coordinates_image_reflection] at hr
  have hconn : IsConnected (coordinates '' s) :=
    h₁.isConnected.image _ coordinates_continuous.continuousOn
  have hcompact : IsCompact (coordinates '' s) :=
    hcomp.image coordinates_continuous
  exact ⟨hconn.nonempty, hcompact, hconn, lower, reflected.reflected,
    by simp [SameInitialOrientation, RigidMotionPath.reflected, hl0, hr0], hl, Passage.unreflected hr⟩

/-- Formal-conjectures' root `RomiksSofa.Y` equals `AmbidextrousSofa.Y`. -/
private theorem romiksSofa_Y_eq : _root_.MovingSofa.RomiksSofa.Y = Y :=
  _root_.MovingSofa.RomiksSofa.existsUnique_Y.unique
    _root_.MovingSofa.RomiksSofa.existsUnique_Y.exists.choose_spec
    (by linear_combination Y_equation)

end AmbidextrousSofa.FCBridge
end ModBridge

-- === [24] Elementary √2 < M bound and main reduction theorem ===
section MainReduction

open MeasureTheory Set
open scoped EuclideanGeometry

/-- Elementary bound `√2 < M`, avoiding any dependency on `Analysis/ExactEstimates.lean`. -/
private lemma sqrt_two_lt_M : Real.sqrt 2 < AmbidextrousSofa.M := by
  have hYpos : 0 < AmbidextrousSofa.Y := AmbidextrousSofa.Y_pos
  have hYlo : (2 / 7 : ℝ) < AmbidextrousSofa.Y := AmbidextrousSofa.two_sevenths_lt_Y
  have hYhi : AmbidextrousSofa.Y < (3 / 10 : ℝ) := AmbidextrousSofa.Y_lt_three_tenths
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.arctan
    (fun x : ℝ => 1 / (1 + x ^ 2)) hYpos
    (fun x _ => (Real.hasDerivAt_arctan x).continuousAt.continuousWithinAt)
    (fun x _ => Real.hasDerivAt_arctan x)
  rw [Real.arctan_zero, sub_zero, sub_zero] at hslope
  have hc1 : 0 < 1 + c ^ 2 := by positivity
  have hatan : Real.arctan AmbidextrousSofa.Y = AmbidextrousSofa.Y / (1 + c ^ 2) := by
    have hmul : 1 / (1 + c ^ 2) * AmbidextrousSofa.Y =
        Real.arctan AmbidextrousSofa.Y / AmbidextrousSofa.Y * AmbidextrousSofa.Y :=
      congrArg (· * AmbidextrousSofa.Y) hslope
    rw [div_mul_cancel₀ _ (ne_of_gt hYpos), one_div_mul_eq_div] at hmul
    exact hmul.symm
  have hc_lt : c < 3 / 10 := hc.2.trans hYhi
  have hc_sq : 1 + c ^ 2 < 109 / 100 := by nlinarith [hc.1, hc_lt]
  have hbeta_gt : (200 : ℝ) / 763 < AmbidextrousSofa.beta := by
    unfold AmbidextrousSofa.beta
    rw [hatan, lt_div_iff₀ hc1]
    nlinarith [hYlo, hc_sq]
  have hrt2 : Real.sqrt 2 ≤ 99 / 70 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hYsq : (4 : ℝ) / 49 < AmbidextrousSofa.Y ^ 2 := by nlinarith [hYlo]
  unfold AmbidextrousSofa.M
  linarith

private lemma capRoof_eq_sSup (U : Set (ℝ × ℝ)) (x : ℝ) :
    AmbidextrousSofa.capRoof U x = sSup {y : ℝ | (x, y) ∈ U} := by
  by_cases hx : x ∈ AmbidextrousSofa.horizontalProjection U
  · simp only [AmbidextrousSofa.capRoof, hx, ↓reduceIte, AmbidextrousSofa.verticalFiber]
  · have hemp : {y : ℝ | (x, y) ∈ U} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      intro hxy
      exact hx ⟨(x, y), hxy, rfl⟩
    simp only [AmbidextrousSofa.capRoof, hx, ↓reduceIte, hemp, Real.sSup_empty]

/-- Full quarter-turn cap score bound (`α = π/2`): for every compact convex downward cap
`U ⊆ ℝ × [0, 1]`, the exterior-quarters roof integral minus the middle-half swept-niche
integral is at most `M / 2`, where `M = 1 + 4 * RomiksSofa.Y ^ 2 + Real.arctan RomiksSofa.Y`. -/
def H1 : Prop :=
  ∀ U : Set (ℝ × ℝ),
    U.Nonempty → IsCompact U → Convex ℝ U →
    (∀ p ∈ U, 0 ≤ p.2 ∧ p.2 ≤ 1) →
    (∀ p ∈ U, ∀ y : ℝ, 0 ≤ y → y ≤ p.2 → (p.1, y) ∈ U) →
    let l := sInf (Prod.fst '' U)
    let r := sSup (Prod.fst '' U)
    let I := Set.Icc l r
    let J := Set.Icc (l + (r - l) / 4) (r - (r - l) / 4)
    let roof := fun x : ℝ => sSup {y : ℝ | (x, y) ∈ U}
    let w1 := fun θ x : ℝ =>
      (sSup ((fun p : ℝ × ℝ => p.1 * Real.cos θ + p.2 * Real.sin θ) '' U) - 1 - x * Real.cos θ) /
        Real.sin θ
    let w2 := fun θ x : ℝ =>
      (sSup ((fun p : ℝ × ℝ => p.1 * (-Real.sin θ) + p.2 * Real.cos θ) '' U) - 1 + x * Real.sin θ) /
        Real.cos θ
    let niche := fun x : ℝ =>
      max (sSup ((fun θ => min (w1 θ x) (w2 θ x)) '' Set.Ioo 0 (Real.pi / 2))) 0
    (∫ x in I \ J, roof x) - (∫ x in J, niche x) ≤
      (1 + 4 * _root_.MovingSofa.RomiksSofa.Y ^ 2 + Real.arctan _root_.MovingSofa.RomiksSofa.Y) / 2

/-- Partial-turn cap score bound (`α ∈ (π/4, π/2)`): for every compact convex downward cap
`U ⊆ ℝ × [0, 1]` and proper terminal turn angle `α ∈ (π/4, π/2)`, the exterior-quarters roof
integral minus the middle-half partial-barrier integral is at most `M / 2`, where
`M = 1 + 4 * RomiksSofa.Y ^ 2 + Real.arctan RomiksSofa.Y`. -/
def H2 : Prop :=
  ∀ U : Set (ℝ × ℝ),
    U.Nonempty → IsCompact U → Convex ℝ U →
    (∀ p ∈ U, 0 ≤ p.2 ∧ p.2 ≤ 1) →
    (∀ p ∈ U, ∀ y : ℝ, 0 ≤ y → y ≤ p.2 → (p.1, y) ∈ U) →
    ∀ α ∈ Set.Ioo (Real.pi / 4) (Real.pi / 2),
      let l := sInf (Prod.fst '' U)
      let r := sSup (Prod.fst '' U)
      let I := Set.Icc l r
      let J := Set.Icc (l + (r - l) / 4) (r - (r - l) / 4)
      let roof := fun x : ℝ => sSup {y : ℝ | (x, y) ∈ U}
      let w1 := fun θ x : ℝ =>
        (sSup ((fun p : ℝ × ℝ => p.1 * Real.cos θ + p.2 * Real.sin θ) '' U) - 1 - x * Real.cos θ) /
          Real.sin θ
      let w2 := fun θ x : ℝ =>
        (sSup ((fun p : ℝ × ℝ => p.1 * (-Real.sin θ) + p.2 * Real.cos θ) '' U) - 1 + x * Real.sin θ) /
          Real.cos θ
      let niche := fun x : ℝ =>
        max (sSup ((fun θ => min (w1 θ x) (w2 θ x)) '' Set.Ioo 0 α)) 0
      (∫ x in I \ J, roof x) - (∫ x in J, max (niche x) (w1 α x)) ≤
        (1 + 4 * _root_.MovingSofa.RomiksSofa.Y ^ 2 + Real.arctan _root_.MovingSofa.RomiksSofa.Y) / 2

/-- Main reduction: `H1` and `H2` imply `OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R1.H1`. -/
theorem main : H1 → H2 → OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R1.H1 := by
  intro h1 h2 S hcomp hS
  have hM : 1 + 4 * _root_.MovingSofa.RomiksSofa.Y ^ 2 +
      Real.arctan _root_.MovingSofa.RomiksSofa.Y = AmbidextrousSofa.M := by
    rw [AmbidextrousSofa.FCBridge.romiksSofa_Y_eq]
    rfl
  have hcap_le : ∀ {U : Set (ℝ × ℝ)}, AmbidextrousSofa.IsDownwardCap U →
      ∀ {α : ℝ}, α ∈ Set.Ioc (Real.pi / 4) (Real.pi / 2) →
      AmbidextrousSofa.capScore U α ≤ AmbidextrousSofa.M / 2 := by
    intro U hU α hα
    by_cases hαeq : α = Real.pi / 2
    · subst hαeq
      have h := h1 U hU.nonempty hU.isCompact hU.convex hU.inStrip hU.downward
      rw [hM] at h
      rw [hU.capScore_pi_div_two]
      simpa only [capRoof_eq_sSup, AmbidextrousSofa.horizontalLeft, AmbidextrousSofa.horizontalRight,
        AmbidextrousSofa.horizontalProjection, AmbidextrousSofa.middleHalfInterval,
        AmbidextrousSofa.sweptNiche, AmbidextrousSofa.sweptWallValues, AmbidextrousSofa.cornerWall,
        AmbidextrousSofa.firstWall, AmbidextrousSofa.secondWall, AmbidextrousSofa.support,
        AmbidextrousSofa.coordDot, AmbidextrousSofa.unitNormal, AmbidextrousSofa.companionNormal]
        using h
    · have hlt : α < Real.pi / 2 := lt_of_le_of_ne hα.2 hαeq
      have h := h2 U hU.nonempty hU.isCompact hU.convex hU.inStrip hU.downward α ⟨hα.1, hlt⟩
      rw [hM] at h
      rw [AmbidextrousSofa.capScore_eq_integrals]
      simpa only [capRoof_eq_sSup, AmbidextrousSofa.horizontalLeft, AmbidextrousSofa.horizontalRight,
        AmbidextrousSofa.horizontalProjection, AmbidextrousSofa.middleHalfInterval,
        AmbidextrousSofa.partialBarrier, AmbidextrousSofa.sweptNiche,
        AmbidextrousSofa.sweptWallValues, AmbidextrousSofa.cornerWall,
        AmbidextrousSofa.firstWall, AmbidextrousSofa.secondWall, AmbidextrousSofa.support,
        AmbidextrousSofa.coordDot, AmbidextrousSofa.unitNormal, AmbidextrousSofa.companionNormal]
        using h
  rw [hM]
  have hS' := AmbidextrousSofa.FCBridge.isAmbidextrous_coordinates_of_isCompact hcomp hS
  have hvol : volume.real (AmbidextrousSofa.FCBridge.coordinates '' S) = volume.real S := by
    simp only [Measure.real, AmbidextrousSofa.FCBridge.volume_coordinates_image]
  rw [← hvol]
  rcases hS'.original_domain_score_reduction with hsmall |
      ⟨θ, v, α, γ, hT, hstrip, -, hα, hγ, hU, hV, hbound⟩
  · exact hsmall.trans sqrt_two_lt_M.le
  · have hcapU := AmbidextrousSofa.isDownwardCap_upperHullCap hT.nonempty hT.isCompact hstrip
    have hcapV := AmbidextrousSofa.isDownwardCap_reflectedHullCap hT.nonempty hT.isCompact hstrip
    have hsU := hcap_le hcapU ⟨hα, hU.angle_le⟩
    have hsV := hcap_le hcapV ⟨hγ, hV.angle_le⟩
    linarith

end MainReduction

end

end OMA.R_MovingSofa_ambidextrousSofaConstant_eq_romiksSofa_area_R1_H1_R2
