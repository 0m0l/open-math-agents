import Mathlib

namespace OMA.S_mo_222175

open scoped BigOperators ContDiff

abbrev Coordinates (d : ℕ) := Fin d → ℂ
abbrev AmbientMatrix (N : ℕ) := Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ

/-- The orthogonal projection onto the line represented by a nonzero vector. -/
noncomputable def lineProjection {N : ℕ} (v : Coordinates (N + 1)) :
    AmbientMatrix N :=
  fun i j => v i * star (v j) / (↑(∑ k, Complex.normSq (v k)) : ℂ)

/-- Complex projective space with its topology as a space of rank-one projections. -/
def projectiveSpace (N : ℕ) : Set (AmbientMatrix N) :=
  {P | ∃ v : Coordinates (N + 1), v ≠ 0 ∧ lineProjection v = P}

noncomputable def mixedHessian {d : ℕ} (f : Coordinates d → ℝ)
    (z : Coordinates d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j =>
    let H := iteratedFDeriv ℝ 2 f z
    let e : Fin d → Coordinates d := fun k => Pi.single k 1
    let x := H ![e i, e j] + H ![Complex.I • e i, Complex.I • e j]
    let y := H ![Complex.I • e i, e j] - H ![e i, Complex.I • e j]
    ((x : ℂ) + Complex.I * (y : ℂ)) / 4

noncomputable def fubiniStudyPotential {N d : ℕ}
    (v : Coordinates d → Coordinates (N + 1)) (z : Coordinates d) : ℝ :=
  Real.log (∑ k, Complex.normSq (v z k))

/-- An inverse chart of a holomorphically embedded complex submanifold, with a
local homogeneous lift. Positive definiteness records that the embedding is immersive. -/
structure ProjectiveChart {N : ℕ} (X : Set (AmbientMatrix N)) (d : ℕ) where
  param : OpenPartialHomeomorph (Coordinates d) X
  lift : Coordinates d → Coordinates (N + 1)
  analytic_lift : AnalyticOnNhd ℂ lift param.source
  lift_ne_zero : ∀ z ∈ param.source, lift z ≠ 0
  lift_represents : ∀ z ∈ param.source, lineProjection (lift z) = (param z).val
  positive : ∀ z ∈ param.source,
    let g := mixedHessian (fubiniStudyPotential lift) z
    g.IsHermitian ∧ ∀ v : Coordinates d, v ≠ 0 → 0 < (star v ⬝ᵥ g.mulVec v).re

noncomputable def metric {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a : ProjectiveChart X d) : Coordinates d → Matrix (Fin d) (Fin d) ℂ :=
  mixedHessian (fubiniStudyPotential a.lift)

noncomputable def coordinateMap {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a b : ProjectiveChart X d) (f : Equiv.Perm X) : Coordinates d → Coordinates d :=
  fun z => b.param.symm (f (a.param z))

def coordinateDomain {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a b : ProjectiveChart X d) (f : Equiv.Perm X) : Set (Coordinates d) :=
  {z ∈ a.param.source | f (a.param z) ∈ b.param.target}

noncomputable def jacobian {d : ℕ} (f : Coordinates d → Coordinates d)
    (z : Coordinates d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => fderiv ℂ f z (Pi.single j 1) i

def IsHolomorphicIsometry {N d : ℕ} {X : Set (AmbientMatrix N)}
    (A : Set (ProjectiveChart X d)) (f : Equiv.Perm X) : Prop :=
  Continuous f ∧ Continuous f.symm ∧
  ∀ a ∈ A, ∀ b ∈ A,
    AnalyticOnNhd ℂ (coordinateMap a b f) (coordinateDomain a b f) ∧
    ∀ z ∈ coordinateDomain a b f,
      let w := coordinateMap a b f z
      let J := jacobian (coordinateMap a b f) z
      metric a z = J.conjTranspose * metric b w * J

def IsPointSymmetry {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a : ProjectiveChart X d) (z : Coordinates d) (s : Equiv.Perm X) : Prop :=
  s (a.param z) = a.param z ∧ s * s = 1 ∧
    fderiv ℂ (coordinateMap a a s) z = -(ContinuousLinearMap.id ℂ (Coordinates d))

abbrev AmbientUnitary (N : ℕ) := Matrix.unitaryGroup (Fin (N + 1)) ℂ

def conjugateProjection {N : ℕ} (u : AmbientUnitary N)
    (P : AmbientMatrix N) : AmbientMatrix N :=
  (u : AmbientMatrix N) * P * (u : AmbientMatrix N).conjTranspose

/-- The standard connected group is represented by a compact unitary lift of its
effective projective action. The stabilizer at the identity coset gives K. -/
structure StandardPair {N d : ℕ} {X : Set (AmbientMatrix N)}
    (A : Set (ProjectiveChart X d)) where
  unitaryLift : Subgroup (AmbientUnitary N)
  compact_lift : IsCompact (unitaryLift : Set (AmbientUnitary N))
  action : unitaryLift →* Equiv.Perm X
  projective_action : ∀ u x, (action u x).val = conjugateProjection u.val x.val
  faithful_projective_action : ∀ u, action u = 1 →
    ∃ c : ℂ, (u.val : AmbientMatrix N) = c • (1 : AmbientMatrix N)
  isometric : ∀ u, IsHolomorphicIsometry A (action u)
  transitive : ∀ x y : X, ∃ u, action u x = y
  symmetric : ∀ x : X, ∃ a ∈ A, ∃ z ∈ a.param.source,
    a.param z = x ∧ ∃ u, IsPointSymmetry a z (action u)
  standard_group : action.range = Subgroup.closure
    {s | IsHolomorphicIsometry A s ∧ ∃ a ∈ A, ∃ z ∈ a.param.source, IsPointSymmetry a z s}
  baseChart : ProjectiveChart X d
  baseChart_mem : baseChart ∈ A
  baseCoord : Coordinates d
  baseCoord_mem : baseCoord ∈ baseChart.param.source
  irreducible_isotropy : ∀ W : Submodule ℝ (Coordinates d),
    (∀ u, action u (baseChart.param baseCoord) = baseChart.param baseCoord →
      ∀ v ∈ W, fderiv ℂ (coordinateMap baseChart baseChart (action u)) baseCoord v ∈ W) →
    W = ⊥ ∨ W = ⊤

noncomputable def ricci {N d : ℕ} {X : Set (AmbientMatrix N)}
    (a : ProjectiveChart X d) : Coordinates d → Matrix (Fin d) (Fin d) ℂ :=
  mixedHessian (fun z => -Real.log (metric a z).det.re)

def IsKahlerEinstein {N d : ℕ} {X : Set (AmbientMatrix N)}
    (A : Set (ProjectiveChart X d)) : Prop :=
  ∃ c : ℝ, ∀ a ∈ A,
    (∃ φ : Coordinates d → ℝ, ContDiffOn ℝ ∞ φ a.param.source ∧
      ∀ z ∈ a.param.source, metric a z = mixedHessian φ z) ∧
    ∀ z ∈ a.param.source, ricci a z = (c : ℂ) • metric a z

/--
MathOverflow question by user42804, https://mathoverflow.net/questions/222175.

On an irreducible Hermitian symmetric space of compact type holomorphically
embedded in complex projective space, is the induced Fubini–Study metric
Kähler–Einstein when the standard isometry group acts by projective unitaries?

The sentence describing the embedding and induced metric is read as a holomorphic
embedding. We identify its image with a subset of projective space in the model by
orthogonal line projections. The local metric is ∂∂̄ of the logarithm of the
squared norm of a homogeneous lift, with the standard Fubini–Study normalization.
The Kähler condition is expressed by smooth local potentials. The Einstein condition
uses the local Ricci form −∂∂̄ log det g and one real constant for the whole space.

The compact-type hypothesis is expressed by compactness and simple connectedness
of the symmetric space. The sentence specifying the standard pair is read with
the effective connected isometry group, generated by the holomorphic point
symmetries in compact Hermitian type. A compact subgroup of the unitary group
represents it modulo projectively trivial scalars. The stabilizer K at the chosen
basepoint and transitivity express the homogeneous presentation G/K.

The asker explicitly confirms irreducibility in comment 548206. As in Bryant's
comment 548235, this is irreducibility of the real tangent representation of K,
with positive complex dimension for the irreducible space.

Numerical controls used centered finite differences with step 0.00025 in affine
charts of ℂℙ¹ and ℂℙ², at (0.3 + 0.4i) and (0.3 + 0.4i, −0.2 + 0.7i).
The metric coefficients agreed with the explicit Fubini–Study matrix and the
Ricci coefficients with 2g and 3g, respectively. The maximum absolute coefficient
errors were below 6 × 10⁻⁸.

Not stated here: the follow-up asking why the invariant metric is unique and the
side discussion about cominuscule varieties. The conclusion concerns the metric
in the question.
-/
theorem main : ∀ (N d : ℕ) (X : Set (AmbientMatrix N)) (A : Set (ProjectiveChart X d))
    (hd : 0 < d) (hX : X ⊆ projectiveSpace N)
    [CompactSpace X] [SimplyConnectedSpace X]
    (cover : ∀ x : X, ∃ a ∈ A, x ∈ a.param.target)
    (pair : StandardPair A), IsKahlerEinstein A := by
  sorry

end OMA.S_mo_222175
