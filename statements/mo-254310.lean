import Mathlib.Init

/-!
# Strict Canonical Singularity with No Crepant Resolution (`mo-254310`)

First-principles toric birational geometry formalization over the 4-dimensional
lattice `Z^4`. A normal Q-factorial affine 4-fold toric singularity `X_sigma`
is represented by a 4-dimensional simplicial rational polyhedral cone `sigma`
spanned by four primitive lattice rays `r0, r1, r2, r3` in `Z^4` with nonzero
determinant.

By Reid's criterion, the discrepancy of the toric divisor corresponding to a
nonzero lattice point `u` in `sigma` is `<m_sigma, u> - 1`, where `m_sigma` is
the unique rational linear functional taking value `1` on each ray generator.
Using exact integer Cramer coordinates `cramer_k`, `reidSum sigma u / coneDet sigma`
equals `<m_sigma, u>`.

The main theorem establishes:
1. Every singular Q-factorial toric 4-fold admitting a toric crepant resolution
   is canonical and not terminal.
2. Conversely, there exists a Q-factorial isolated toric 4-fold singularity
   (namely `C^4 / (1/5)(1, 1, 1, 2)`, having only one singular/canonical point)
   which is canonical and not terminal, has a unique interior crepant lattice
   point, admits no toric crepant resolution, and whose unique crepant star
   subdivision produces three smooth charts together with an isolated Q-factorial
   terminal singularity `C^4 / (1/2)(1, 1, 1, 1)`.
-/

namespace OMA.S_mo_254310

/-- An element of the 4-dimensional integer lattice `Z^4`. -/
structure Vec4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq

/-- The zero vector in `Z^4`. -/
def vecZero : Vec4 := ⟨0, 0, 0, 0⟩

/-- Vector addition in `Z^4`. -/
def vecAdd (u v : Vec4) : Vec4 :=
  ⟨u.x0 + v.x0, u.x1 + v.x1, u.x2 + v.x2, u.x3 + v.x3⟩

/-- Integer scalar multiplication in `Z^4`. -/
def vecSmul (k : Int) (u : Vec4) : Vec4 :=
  ⟨k * u.x0, k * u.x1, k * u.x2, k * u.x3⟩

/-- Determinant of a 2x2 integer matrix. -/
def det2 (a00 a01 a10 a11 : Int) : Int :=
  a00 * a11 - a01 * a10

/-- Determinant of a 3x3 integer matrix. -/
def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * det2 a11 a12 a21 a22
  - a01 * det2 a10 a12 a20 a22
  + a02 * det2 a10 a11 a20 a21

/-- Determinant of the 4x4 integer matrix with rows `a, b, c, d`. -/
def det4 (a b c d : Vec4) : Int :=
  a.x0 * det3 b.x1 b.x2 b.x3 c.x1 c.x2 c.x3 d.x1 d.x2 d.x3
  - a.x1 * det3 b.x0 b.x2 b.x3 c.x0 c.x2 c.x3 d.x0 d.x2 d.x3
  + a.x2 * det3 b.x0 b.x1 b.x3 c.x0 c.x1 c.x3 d.x0 d.x1 d.x3
  - a.x3 * det3 b.x0 b.x1 b.x2 c.x0 c.x1 c.x2 d.x0 d.x1 d.x2

/-- A lattice vector `v` in `Z^4` is primitive if it is nonzero and no integer `d > 1`
    divides all four of its coordinates. -/
def IsPrimitive (v : Vec4) : Prop :=
  v ≠ vecZero ∧ ∀ d : Int, d > 1 → ¬ (d ∣ v.x0 ∧ d ∣ v.x1 ∧ d ∣ v.x2 ∧ d ∣ v.x3)

/-- A 4-dimensional simplicial cone in `R^4` specified by four lattice ray generators. -/
structure SimpCone4 where
  r0 : Vec4
  r1 : Vec4
  r2 : Vec4
  r3 : Vec4

/-- The lattice determinant (index) of a 4-dimensional simplicial cone. -/
def coneDet (σ : SimpCone4) : Int :=
  det4 σ.r0 σ.r1 σ.r2 σ.r3

/-- A simplicial cone represents a normal Q-factorial affine 4-fold toric variety
    when its four rays are primitive and linearly independent (`det ≠ 0`). -/
def IsQFactorial (σ : SimpCone4) : Prop :=
  coneDet σ ≠ 0 ∧
  IsPrimitive σ.r0 ∧ IsPrimitive σ.r1 ∧ IsPrimitive σ.r2 ∧ IsPrimitive σ.r3

/-- A simplicial cone is smooth (unimodular) iff its rays form a Z-basis of `Z^4`. -/
def IsSmooth (σ : SimpCone4) : Prop :=
  coneDet σ = 1 ∨ coneDet σ = -1

/-- A 3-dimensional simplicial face spanned by `a, b, c` is smooth iff `{a, b, c}`
    extends to a Z-basis of `Z^4`. -/
def FaceSmooth (a b c : Vec4) : Prop :=
  ∃ w : Vec4, det4 a b c w = 1 ∨ det4 a b c w = -1

/-- A Q-factorial toric 4-fold has an isolated singularity (a single singular/canonical
    point) iff the top-dimensional cone is singular while all four 3-dimensional proper
    faces are smooth. -/
def IsIsolatedSingularity (σ : SimpCone4) : Prop :=
  ¬ IsSmooth σ ∧
  FaceSmooth σ.r1 σ.r2 σ.r3 ∧
  FaceSmooth σ.r0 σ.r2 σ.r3 ∧
  FaceSmooth σ.r0 σ.r1 σ.r3 ∧
  FaceSmooth σ.r0 σ.r1 σ.r2

/-- A lattice point `u` lies in the rational polyhedral cone `σ` iff some positive
    integer multiple `m • u` is a nonnegative integer combination of the four rays. -/
def InCone (σ : SimpCone4) (u : Vec4) : Prop :=
  ∃ m c0 c1 c2 c3 : Int,
    m > 0 ∧ c0 ≥ 0 ∧ c1 ≥ 0 ∧ c2 ≥ 0 ∧ c3 ≥ 0 ∧
    vecSmul m u =
      vecAdd (vecAdd (vecSmul c0 σ.r0) (vecSmul c1 σ.r1))
             (vecAdd (vecSmul c2 σ.r2) (vecSmul c3 σ.r3))

/-- Exact integer Cramer numerators for the barycentric coordinates of `u` in `σ`. -/
def cramer0 (σ : SimpCone4) (u : Vec4) : Int := det4 u σ.r1 σ.r2 σ.r3
def cramer1 (σ : SimpCone4) (u : Vec4) : Int := det4 σ.r0 u σ.r2 σ.r3
def cramer2 (σ : SimpCone4) (u : Vec4) : Int := det4 σ.r0 σ.r1 u σ.r3
def cramer3 (σ : SimpCone4) (u : Vec4) : Int := det4 σ.r0 σ.r1 σ.r2 u

/-- Exact integer numerator of Reid's discrepancy functional `<m_σ, u> = reidSum σ u / coneDet σ`. -/
def reidSum (σ : SimpCone4) (u : Vec4) : Int :=
  cramer0 σ u + cramer1 σ u + cramer2 σ u + cramer3 σ u

/-- Whether `u` is one of the four ray generators of `σ`. -/
def IsRayGenerator (σ : SimpCone4) (u : Vec4) : Prop :=
  u = σ.r0 ∨ u = σ.r1 ∨ u = σ.r2 ∨ u = σ.r3

/-- A lattice point `u` is a crepant point of `σ` (`u ∈ Δ_σ ∩ Z^4`) iff `u ∈ σ`
    and `<m_σ, u> = 1` (discrepancy `0`). -/
def IsCrepantPoint (σ : SimpCone4) (u : Vec4) : Prop :=
  InCone σ u ∧ reidSum σ u = coneDet σ

/-- Reid's criterion for canonical singularities: every nonzero lattice point `u ∈ σ`
    satisfies `<m_σ, u> ≥ 1` (i.e., discrepancy `≥ 0`). -/
def IsCanonical (σ : SimpCone4) : Prop :=
  coneDet σ ≠ 0 ∧
  ∀ u : Vec4, InCone σ u → u ≠ vecZero →
    reidSum σ u * coneDet σ ≥ coneDet σ * coneDet σ

/-- Reid's criterion for terminal singularities: every nonzero lattice point `u ∈ σ`
    other than the four ray generators satisfies `<m_σ, u> > 1` (i.e., discrepancy `> 0`). -/
def IsTerminal (σ : SimpCone4) : Prop :=
  coneDet σ ≠ 0 ∧
  ∀ u : Vec4, InCone σ u → u ≠ vecZero → ¬ IsRayGenerator σ u →
    reidSum σ u * coneDet σ > coneDet σ * coneDet σ

/-- A toric crepant resolution of `σ` is a finite collection `Σ` of smooth 4-dimensional
    simplicial cones whose rays are all crepant lattice points of `σ` and whose union
    covers `σ ∩ Z^4`. -/
def IsToricCrepantResolution (σ : SimpCone4) (fan : List SimpCone4) : Prop :=
  (∀ τ ∈ fan,
    IsSmooth τ ∧
    IsCrepantPoint σ τ.r0 ∧ IsCrepantPoint σ τ.r1 ∧
    IsCrepantPoint σ τ.r2 ∧ IsCrepantPoint σ τ.r3) ∧
  (∀ u : Vec4, InCone σ u → ∃ τ ∈ fan, InCone τ u)

theorem main :
    (∀ (σ : SimpCone4) (fan : List SimpCone4),
      IsQFactorial σ → ¬ IsSmooth σ → IsToricCrepantResolution σ fan →
      IsCanonical σ ∧ ¬ IsTerminal σ) ∧
    (∃ (σ : SimpCone4) (u : Vec4) (τ0 τ1 τ2 σ' : SimpCone4),
      IsQFactorial σ ∧
      IsIsolatedSingularity σ ∧
      IsCanonical σ ∧
      ¬ IsTerminal σ ∧
      IsCrepantPoint σ u ∧
      ¬ IsRayGenerator σ u ∧
      (∀ v : Vec4, IsCrepantPoint σ v → ¬ IsRayGenerator σ v → v = u) ∧
      (∀ fan : List SimpCone4, ¬ IsToricCrepantResolution σ fan) ∧
      IsSmooth τ0 ∧ IsSmooth τ1 ∧ IsSmooth τ2 ∧
      IsQFactorial σ' ∧ IsIsolatedSingularity σ' ∧ IsTerminal σ' ∧
      (∀ w : Vec4, InCone σ w →
        InCone τ0 w ∨ InCone τ1 w ∨ InCone τ2 w ∨ InCone σ' w)) := by
  sorry

end OMA.S_mo_254310
