import Mathlib

/-!
# A family of convex bodies in Banach-Mazur position

Source: https://mathoverflow.net/questions/219357
Credit: @bufoproover

In positive dimension `n`, let `K_i`, for `i = 1, 2, …`, be smooth,
origin-symmetric, strictly convex bodies in `ℝ^n` that converge in Hausdorff
distance to a smooth, strictly convex body `K = K_∞`. The source also allows
the stronger assumption that the boundary hypersurfaces converge smoothly.
A convex body here is compact and convex with nonempty interior. Smoothness
means that the boundary is locally the regular zero set of a `C^∞` function.
For smooth convergence, use radial parametrizations about the origin, which
is interior to the bodies and their limit. In terms of the Minkowski gauges,
this means uniform convergence on the unit sphere of the gauges and of their
ambient derivatives of every order. Lean index `i : ℕ` represents source
index `i + 1`; the limit has a separate name.

Let `B` be the closed Euclidean unit ball at the origin. The Banach-Mazur
distance `d(L,B)` of an origin-symmetric convex body `L` from `B` is the
minimum nonnegative dilation factor `r` for which some `Φ ∈ GL(n,ℝ)`
satisfies `B ⊆ Φ L ⊆ r B`. The code takes the infimum of those factors,
and the requested transformations must attain it.

Can one choose an invertible real linear transformation `A_i` for every
finite index and also for `i = ∞`, with `B ⊆ A_i K_i ⊆ d(K_i,B) B`
at every index, such that `A_i` converges to `A_∞` uniformly on `B`
(equivalently, in operator norm), or at least the signed determinants
`det A_i` converge to `det A_∞`? The source notes that either convergence
would imply convergence of the inradii of the images scaled by
`1 / det A_i` to the inradius of the correspondingly scaled limit image.
-/

namespace OMA.S_mo_219357

open Filter
open scoped ContDiff Pointwise Topology

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

abbrev InvertibleMatrix (n : ℕ) := Matrix.GeneralLinearGroup (Fin n) ℝ

noncomputable def matrixAction {n : ℕ} (A : InvertibleMatrix n) (x : E n) : E n :=
  WithLp.toLp 2 (Matrix.mulVec (A : Matrix (Fin n) (Fin n) ℝ) (WithLp.ofLp x))

noncomputable def unitBall (n : ℕ) : Set (E n) :=
  Metric.closedBall 0 1

def SmoothBoundary {n : ℕ} (L : Set (E n)) : Prop :=
  ∀ x ∈ frontier L, ∃ (U : Set (E n)) (f : E n → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f x ≠ 0 ∧
      (∀ y ∈ U, y ∈ frontier L ↔ f y = 0)

def SmoothStrictBody {n : ℕ} (L : ConvexBody (E n)) : Prop :=
  (interior L.carrier).Nonempty ∧ StrictConvex ℝ L.carrier ∧ SmoothBoundary L.carrier

def SmoothBoundaryTendsto {n : ℕ} (K : ℕ → ConvexBody (E n))
    (L : ConvexBody (E n)) : Prop :=
  0 ∈ interior L.carrier ∧
    ∀ m : ℕ,
      TendstoUniformlyOn
        (fun i => iteratedFDeriv ℝ m (gauge (K i).carrier))
        (iteratedFDeriv ℝ m (gauge L.carrier))
        atTop (Metric.sphere (0 : E n) 1)

def BallInclusions {n : ℕ} (L : ConvexBody (E n)) (A : InvertibleMatrix n)
    (r : ℝ) : Prop :=
  unitBall n ⊆ matrixAction A '' L.carrier ∧
    matrixAction A '' L.carrier ⊆ r • unitBall n

noncomputable def banachMazurToBall {n : ℕ} (L : ConvexBody (E n)) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ ∃ A : InvertibleMatrix n, BallInclusions L A r}

theorem main :
    ∀ (n : ℕ), 0 < n →
      ∀ (K : ℕ → ConvexBody (E n)) (Klim : ConvexBody (E n)),
        (∀ i, SmoothStrictBody (K i) ∧
          (∀ x ∈ (K i).carrier, -x ∈ (K i).carrier)) →
        SmoothStrictBody Klim →
        (Tendsto (fun i => Metric.hausdorffDist (K i).carrier Klim.carrier)
            atTop (𝓝 0) ∨ SmoothBoundaryTendsto K Klim) →
        ∃ (A : ℕ → InvertibleMatrix n) (Alim : InvertibleMatrix n),
          (∀ i, BallInclusions (K i) (A i) (banachMazurToBall (K i))) ∧
          BallInclusions Klim Alim (banachMazurToBall Klim) ∧
          (TendstoUniformlyOn (fun i => matrixAction (A i)) (matrixAction Alim)
              atTop (unitBall n) ∨
            Tendsto (fun i => Matrix.det (A i : Matrix (Fin n) (Fin n) ℝ))
              atTop (𝓝 (Matrix.det (Alim : Matrix (Fin n) (Fin n) ℝ)))) := by
  sorry

end OMA.S_mo_219357
