import Mathlib

/-!
# When de Rham cohomology classes of real Grassmannian manifold are given by algebraic expressions?

Source: https://mathoverflow.net/questions/258179

Let `G(m, n)` be the real oriented Grassmannian of oriented `m`-planes in `ℝ^(m+n)` (`m, n ≥ 1`),
embedded via the unit Plücker embedding into `Λ^m ℝ^(m+n)`. Real de Rham cohomology classes of
`G(m, n)` are represented by `SO(m+n)`-invariant differential forms. We formalize the complete
classification of when these `SO(m+n)`-invariant differential forms are algebraic and when they
are rational (requiring no square root `√(∑ p_I²)` in the denominator) in homogeneous Plücker
coordinates on the Plücker cone:
1. Every `SO(m+n)`-invariant `k`-form on `G(m, n)` restricts from an `SO(m+n)`-invariant polynomial
   `k`-form on the unit Plücker sphere and pulls back to an algebraic `k`-form in homogeneous
   Plücker coordinates on the Plücker cone (with denominators `(∑ p_I²)^r` and `(∑ p_I²)^(r+1/2)`).
2. The homogeneous Plücker pullback is rational (no square root) if and only if the form is
   invariant under orientation reversal `τ(p) = -p`, in which case it has an explicit
   `SO(m+n)`-invariant homogeneous rational representation with denominator `(∑ p_I²)^r`.
3. Every `SO(m+n)`-invariant differential form (of every degree `k`) is rational in homogeneous
   Plücker coordinates if and only if both `m` and `n` are odd.
4. There exists a nonzero `SO(m+n)`-invariant volume form (`k = m * n`), and every nonzero
   `SO(m+n)`-invariant volume form is rational in homogeneous Plücker coordinates if and only if
   `m + n` is even (unifying both examples in the source: `S^(n'-1)` and `Gr(2, 4)`).
-/

namespace OMA.S_mo_258179

open Matrix

/-- Strictly increasing `m`-tuples in `Fin (m + n)`, indexing the Plücker coordinates. -/
abbrev PluckerIdx (m n : ℕ) :=
  { f : Fin m → Fin (m + n) // ∀ i j : Fin m, i < j → f i < f j }

/-- Ambient Plücker coordinate space `Λ^m ℝ^(m+n)` identified with `PluckerIdx m n → ℝ`. -/
abbrev PluckerSpace (m n : ℕ) := PluckerIdx m n → ℝ

/-- Sum of squares of the Plücker coordinates `∑_I p_I²`. -/
def pluckerNormSq {m n : ℕ} (p : PluckerSpace m n) : ℝ :=
  ∑ I : PluckerIdx m n, (p I) ^ 2

/-- Euclidean norm `√(∑_I p_I²)` on Plücker coordinate space. -/
noncomputable def pluckerNorm {m n : ℕ} (p : PluckerSpace m n) : ℝ :=
  Real.sqrt (pluckerNormSq p)

/-- The `m`-th compound matrix `Λ^m A` whose `(I, J)` entry is the `m × m` minor `det A_{I,J}`. -/
def compoundMatrix {m n : ℕ} (A : Matrix (Fin (m + n)) (Fin (m + n)) ℝ) :
    Matrix (PluckerIdx m n) (PluckerIdx m n) ℝ :=
  Matrix.of fun I J => Matrix.det (A.submatrix I.1 J.1)

/-- The orthogonal action of `SO(m + n)` on Plücker coordinate space via `Λ^m g`. -/
def soAct {m n : ℕ} (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ)
    (p : PluckerSpace m n) : PluckerSpace m n :=
  compoundMatrix g.1 *ᵥ p

/-- The standard Plücker index `(0, 1, ..., m - 1)`. -/
def stdIdx (m n : ℕ) : PluckerIdx m n :=
  ⟨Fin.castAdd n, fun _ _ h => h⟩

/-- The unit Plücker vector of the standard oriented `m`-plane `span(e_0, ..., e_{m-1})`. -/
def basePoint (m n : ℕ) : PluckerSpace m n :=
  Pi.single (stdIdx m n) 1

/-- The real oriented Grassmannian `G(m, n) = SO(m+n)/(SO(m)×SO(n))` embedded via the unit
Plücker embedding into the unit sphere of `Λ^m ℝ^(m+n)`. -/
def OrientedGrassmannian (m n : ℕ) : Set (PluckerSpace m n) :=
  { p | ∃ g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ, soAct g (basePoint m n) = p }

/-- The Plücker cone of nonzero homogeneous Plücker coordinate vectors of oriented `m`-planes. -/
def PluckerCone (m n : ℕ) : Set (PluckerSpace m n) :=
  { q | ∃ t : ℝ, 0 < t ∧ ∃ p ∈ OrientedGrassmannian m n, q = t • p }

/-- Geometric tangent space to `OrientedGrassmannian m n` at `p` (velocities of curves in `G`). -/
def TangentSpace (m n : ℕ) (p : PluckerSpace m n) : Set (PluckerSpace m n) :=
  { v | ∃ γ : ℝ → PluckerSpace m n,
      (∀ t, γ t ∈ OrientedGrassmannian m n) ∧ γ 0 = p ∧ HasDerivAt γ v 0 }

/-- Geometric tangent space to `PluckerCone m n` at `q` (velocities of curves in the cone). -/
def ConeTangentSpace (m n : ℕ) (q : PluckerSpace m n) : Set (PluckerSpace m n) :=
  { v | ∃ γ : ℝ → PluckerSpace m n,
      (∀ t, γ t ∈ PluckerCone m n) ∧ γ 0 = q ∧ HasDerivAt γ v 0 }

/-- Radial normalization `q ↦ q / √(∑_I q_I²)` from the Plücker cone to the unit Grassmannian. -/
noncomputable def radialProj {m n : ℕ} (q : PluckerSpace m n) : PluckerSpace m n :=
  (pluckerNorm q)⁻¹ • q

/-- Ambient differential `k`-form on Plücker coordinate space. -/
abbrev DiffForm (m n k : ℕ) :=
  PluckerSpace m n → AlternatingMap ℝ (PluckerSpace m n) ℝ (Fin k)

/-- `SO(m + n)`-invariance of a differential `k`-form along the oriented Grassmannian `G(m, n)`. -/
def IsSOInvariantForm {m n k : ℕ} (ω : DiffForm m n k) : Prop :=
  ∀ (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ) (p : PluckerSpace m n),
    p ∈ OrientedGrassmannian m n →
    ∀ v : Fin k → PluckerSpace m n, (∀ i, v i ∈ TangentSpace m n p) →
      ω (soAct g p) (fun i => soAct g (v i)) = ω p v

/-- Invariance of a `k`-form under orientation reversal `τ(p) = -p` on `G(m, n)`. -/
def IsAntipodalEven {m n k : ℕ} (ω : DiffForm m n k) : Prop :=
  ∀ p ∈ OrientedGrassmannian m n, ∀ v : Fin k → PluckerSpace m n,
    (∀ i, v i ∈ TangentSpace m n p) → ω (-p) (fun i => -(v i)) = ω p v

/-- Non-vanishing of a `k`-form on the tangent bundle of `G(m, n)`. -/
def IsNonzeroOnGrassmannian {m n k : ℕ} (ω : DiffForm m n k) : Prop :=
  ∃ p ∈ OrientedGrassmannian m n, ∃ v : Fin k → PluckerSpace m n,
    (∀ i, v i ∈ TangentSpace m n p) ∧ ω p v ≠ 0

/-- Homogeneous pullback `π^* ω` of a `k`-form on `G(m, n)` to the Plücker cone. -/
noncomputable def radialPullback {m n k : ℕ} (ω : DiffForm m n k)
    (q : PluckerSpace m n) (v : Fin k → PluckerSpace m n) : ℝ :=
  ω (radialProj q) (fun i => fderiv ℝ (radialProj (m := m) (n := n)) q (v i))

/-- Elementary wedge `dp_{K 0} ∧ ⋯ ∧ dp_{K (k-1)}` in Plücker coordinates. -/
def elemWedge {m n k : ℕ} (K : Fin k → PluckerIdx m n) :
    AlternatingMap ℝ (PluckerSpace m n) ℝ (Fin k) :=
  (Matrix.detRowAlternating (R := ℝ) (n := Fin k)).compLinearMap
    (LinearMap.pi (fun a => LinearMap.proj (K a)))

/-- A polynomial differential `k`-form in Plücker coordinates
`∑_K α_K(p) dp_{K 0} ∧ ⋯ ∧ dp_{K (k-1)}`. -/
abbrev PolyForm (m n k : ℕ) :=
  (Fin k → PluckerIdx m n) → MvPolynomial (PluckerIdx m n) ℝ

/-- Evaluation of a polynomial differential `k`-form at a Plücker vector `q`. -/
noncomputable def evalPolyForm {m n k : ℕ} (α : PolyForm m n k) (q : PluckerSpace m n) :
    AlternatingMap ℝ (PluckerSpace m n) ℝ (Fin k) :=
  ∑ K : Fin k → PluckerIdx m n, MvPolynomial.eval q (α K) • elemWedge K

/-- Global `SO(m + n)`-invariance of a polynomial `k`-form on Plücker coordinate space. -/
def IsSOInvariantPolyForm {m n k : ℕ} (α : PolyForm m n k) : Prop :=
  ∀ (g : Matrix.specialOrthogonalGroup (Fin (m + n)) ℝ) (q : PluckerSpace m n)
    (v : Fin k → PluckerSpace m n),
      evalPolyForm α (soAct g q) (fun i => soAct g (v i)) = evalPolyForm α q v

/-- Degree-`d` homogeneity of every polynomial coefficient of a polynomial `k`-form. -/
def IsHomogeneousPolyForm {m n k : ℕ} (d : ℕ) (α : PolyForm m n k) : Prop :=
  ∀ K, (α K).IsHomogeneous d

/-- `ω` restricts on `G(m, n)` from an `SO(m + n)`-invariant polynomial `k`-form in Plücker
coordinates. -/
def IsPolyOnGrassmannian {m n k : ℕ} (ω : DiffForm m n k) : Prop :=
  ∃ α : PolyForm m n k, IsSOInvariantPolyForm α ∧
    ∀ p ∈ OrientedGrassmannian m n, ∀ v : Fin k → PluckerSpace m n,
      (∀ i, v i ∈ TangentSpace m n p) → ω p v = evalPolyForm α p v

/-- The homogeneous pullback `π^* ω` on the Plücker cone is algebraic in Plücker coordinates,
expressed as a scale-invariant sum of an integer-power denominator `(∑ p_I²)^rp` term and a
half-integer-power denominator `(∑ p_I²)^(rm + 1/2)` term with `SO(m + n)`-invariant homogeneous
polynomial numerators. -/
def IsAlgebraicOnCone {m n k : ℕ} (ω : DiffForm m n k) : Prop :=
  ∃ (αp αm : PolyForm m n k) (dp dm rp rm : ℕ),
    IsSOInvariantPolyForm αp ∧ IsSOInvariantPolyForm αm ∧
    IsHomogeneousPolyForm dp αp ∧ IsHomogeneousPolyForm dm αm ∧
    dp + k = 2 * rp ∧ dm + k = 2 * rm + 1 ∧
    ∀ q ∈ PluckerCone m n, ∀ v : Fin k → PluckerSpace m n,
      (∀ i, v i ∈ ConeTangentSpace m n q) →
        radialPullback ω q v =
          (pluckerNormSq q) ^ (-(rp : ℤ)) * evalPolyForm αp q v +
          ((pluckerNormSq q) ^ (-(rm : ℤ)) / pluckerNorm q) * evalPolyForm αm q v

/-- The homogeneous pullback `π^* ω` on the Plücker cone is a rational differential `k`-form in
Plücker coordinates (no square roots), regular on the Plücker cone. -/
def IsRationalOnCone {m n k : ℕ} (ω : DiffForm m n k) : Prop :=
  ∃ (A B : PolyForm m n k),
    (∀ q ∈ PluckerCone m n, ∀ K, MvPolynomial.eval q (B K) ≠ 0) ∧
    ∀ q ∈ PluckerCone m n, ∀ v : Fin k → PluckerSpace m n,
      (∀ i, v i ∈ ConeTangentSpace m n q) →
        radialPullback ω q v =
          ∑ K : Fin k → PluckerIdx m n,
            (MvPolynomial.eval q (A K) / MvPolynomial.eval q (B K)) * elemWedge K v

/-- Explicit `SO(m + n)`-invariant homogeneous rational representation on the Plücker cone with
integer-power denominator `(∑ p_I²)^r`. -/
def IsExplicitRationalOnCone {m n k : ℕ} (ω : DiffForm m n k) : Prop :=
  ∃ (α : PolyForm m n k) (d r : ℕ),
    IsSOInvariantPolyForm α ∧ IsHomogeneousPolyForm d α ∧ d + k = 2 * r ∧
    ∀ q ∈ PluckerCone m n, ∀ v : Fin k → PluckerSpace m n,
      (∀ i, v i ∈ ConeTangentSpace m n q) →
        radialPullback ω q v = (pluckerNormSq q) ^ (-(r : ℤ)) * evalPolyForm α q v

theorem main :
    ∀ (m n : ℕ), 1 ≤ m → 1 ≤ n →
      (∀ (k : ℕ) (ω : DiffForm m n k), IsSOInvariantForm ω →
        IsPolyOnGrassmannian ω ∧ IsAlgebraicOnCone ω) ∧
      (∀ (k : ℕ) (ω : DiffForm m n k), IsSOInvariantForm ω →
        (IsRationalOnCone ω ↔ IsAntipodalEven ω) ∧
        (IsAntipodalEven ω → IsExplicitRationalOnCone ω)) ∧
      ((∀ (k : ℕ) (ω : DiffForm m n k), IsSOInvariantForm ω → IsRationalOnCone ω) ↔
        (Odd m ∧ Odd n)) ∧
      ((∃ ω : DiffForm m n (m * n), IsSOInvariantForm ω ∧ IsNonzeroOnGrassmannian ω) ∧
        ∀ ω : DiffForm m n (m * n), IsSOInvariantForm ω → IsNonzeroOnGrassmannian ω →
          (IsRationalOnCone ω ↔ Even (m + n))) := by
  sorry

end OMA.S_mo_258179
