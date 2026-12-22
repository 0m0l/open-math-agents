import Mathlib

/-!
# Cohomology of Homogeneous Complex Manifolds

Source: https://mathoverflow.net/questions/207546
Asked by Falertu Vatilski
Credit: @evnsnclr

The central question asks whether the Dolbeault cohomology of every compact
complex manifold homogeneous under a semisimple algebraic group lies on the
diagonal. The question about classes in `Ω^{(k,k)}` is read as the vanishing
of `H^{p,q}` for distinct `p,q`. The answer at
https://mathoverflow.net/a/237463 uses this reading by giving the Hodge number
`h^{0,1}` of the compact, non-Kähler example with group `SL(3, ℂ)`.
The bidegrees run from zero to the complex dimension, as in the question's
bound on `k`. Forms of either index larger than the complex dimension
vanish identically.

The phrase semisimple algebraic group uses the standard connected complex
algebraic group convention, with complex scalars as in the flag manifold
example and the answer. The group is presented as a closed algebraic
subgroup of a general linear group with its complex manifold structure.
Matrix entries and inverse matrix entries give affine coordinates on the
general linear group. Semisimplicity is expressed by the absence of
nontrivial connected closed solvable normal subgroups of the complex Lie
group, the equivalent Lie group criterion for a connected complex linear
algebraic group. The equivariant complex structure is expressed by a
holomorphic action, and homogeneity by a transitive action on a nonempty
manifold.

Dolbeault vanishing is written as exactness on smooth complex-valued forms.
The bidegree condition uses the eigenvalue of the sum of the complex
structure operators on the arguments of a form. The Dolbeault differential
is the component of the exterior derivative that raises the second index.
When the antiholomorphic degree is zero, exactness requires the closed form
itself to vanish.

Controls: In complex dimension two, a numerical check compared the
eigenvalue test with the expected bidegree for all 16 coordinate wedges of
the holomorphic and antiholomorphic coordinate one-forms. It tested the
identities on the real coordinate basis in each degree. Each wedge passed
exactly at its expected bidegree. The answer's example has complex dimension
four and a nonzero class in bidegree (0,1), within the stated ranges.

Not stated here: The validity of the proposed proof, the representation
theory step in that proof, and the postscript about a Schubert-style ring
presentation are separate from the central vanishing claim.
-/

namespace OMA.S_mo_207546

open scoped BigOperators ContDiff Manifold MatrixGroups

abbrev ComplexModel (n : ℕ) := Fin n → ℂ

abbrev MatrixCoordinates (m : ℕ) := Bool × Fin m × Fin m

def matrixAndInverse {m : ℕ} (a : GL (Fin m) ℂ) :
    MatrixCoordinates m → ℂ
  | (false, i, j) => a i j
  | (true, i, j) => (a⁻¹) i j

def IsSemisimpleAlgebraicGroup (d : ℕ) (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace (ComplexModel d) G] : Prop :=
  ConnectedSpace G ∧
    (∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) →
      IsConnected (N : Set G) → Group.IsSolvable N → N = ⊥) ∧
    ∃ (m : ℕ) (ρ : G →* GL (Fin m) ℂ),
      let f : G → MatrixCoordinates m → ℂ := fun g => matrixAndInverse (ρ g)
      Topology.IsEmbedding f ∧
        ContMDiff 𝓘(ℂ, ComplexModel d) 𝓘(ℂ, MatrixCoordinates m → ℂ) ω f ∧
        (∀ g, Function.Injective
          (mfderiv 𝓘(ℂ, ComplexModel d) 𝓘(ℂ, MatrixCoordinates m → ℂ) f g)) ∧
        ∃ equations : Set (MvPolynomial (MatrixCoordinates m) ℂ),
          Set.range f = {z | ∀ P ∈ equations, MvPolynomial.eval z P = 0}

abbrev AlternatingForm (n k : ℕ) :=
  ContinuousAlternatingMap ℝ (ComplexModel n) ℂ (Fin k)

/-- A degree-k form is specified at each point in the chart centered there. -/
abbrev Form (M : Type*) (n k : ℕ) := M → AlternatingForm n k

section Forms

variable {n k : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (ComplexModel n) M]

/-- Express a form in the chart at a by pulling it back along the coordinate change. -/
noncomputable def inChart (α : Form M n k) (a : M) (z : ComplexModel n) :
    AlternatingForm n k :=
  let inverseChart := (chartAt (ComplexModel n) a).symm
  let x := inverseChart z
  let transition : ComplexModel n → ComplexModel n :=
    (chartAt (ComplexModel n) x) ∘ inverseChart
  (α x).compContinuousLinearMap ((fderiv ℂ transition z).restrictScalars ℝ)

/-- In total degree k this tests for type (p, k − p), when p ≤ k. -/
def HasType (p : ℕ) (a : AlternatingForm n k) : Prop :=
  ∀ v : Fin k → ComplexModel n,
    (∑ i : Fin k, a (Function.update v i (Complex.I • v i))) =
      ((2 * (p : ℂ) - (k : ℂ)) * Complex.I) * a v

def IsSmoothOfType (p : ℕ) (α : Form M n k) : Prop :=
  (∀ x, HasType p (α x)) ∧
    ∀ a : M, ContDiffOn ℝ ∞ (inChart α a) (chartAt (ComplexModel n) a).target

/-- For α of type (p,q) and β of type (p,q+1), this says ∂̄α = β.
The difference of dα and β is required to have type (p+1,q). -/
def IsDBarOf (p : ℕ) (α : Form M n k) (β : Form M n (k + 1)) : Prop :=
  ∀ (a : M) (z : ComplexModel n), z ∈ (chartAt (ComplexModel n) a).target →
    HasType (p + 1)
      (extDerivWithin (inChart α a) (chartAt (ComplexModel n) a).target z - inChart β a z)

def DolbeaultVanishes (p q : ℕ) : Prop :=
  ∀ α : Form M n (p + q), IsSmoothOfType p α → IsDBarOf p α 0 →
    match q with
    | 0 => α = 0
    | r + 1 => ∃ β : Form M n (p + r), IsSmoothOfType p β ∧ IsDBarOf p β α

end Forms

theorem main :
    ∀ (d n : ℕ) (G M : Type*) [Group G] [TopologicalSpace G]
      [ChartedSpace (ComplexModel d) G]
      [LieGroup 𝓘(ℂ, ComplexModel d) ω G]
      [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
      [ChartedSpace (ComplexModel n) M] [IsManifold 𝓘(ℂ, ComplexModel n) ω M]
      [MulAction G M],
      IsSemisimpleAlgebraicGroup d G →
      ContMDiff (𝓘(ℂ, ComplexModel d).prod 𝓘(ℂ, ComplexModel n))
        𝓘(ℂ, ComplexModel n) ω (fun x : G × M => x.1 • x.2) →
      (∀ x y : M, ∃ g : G, g • x = y) →
      ∀ p q : ℕ, p ≤ n → q ≤ n → p ≠ q → DolbeaultVanishes (M := M) (n := n) p q := by
  sorry

end OMA.S_mo_207546
