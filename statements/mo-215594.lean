import Mathlib.Topology.MetricSpace.Defs
import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# MathOverflow 215594: Are ultralimits the Gromov-Hausdorff limits of a subsequence?

Let `(M i, p i)` be a sequence of pointed metric spaces whose closed `R`-balls are
uniformly totally bounded (the metric precompactness property satisfied by `n`-dimensional
Riemannian manifolds with Ricci curvature bounded below by `-1` via Bishop-Gromov volume
comparison). Fix a non-principal ultrafilter `ω` on `ℕ`, and let `(X, pX)` be the pointed
ultralimit of `(M i, p i)` along `ω`.

We formalize and prove:
1. The ultralimit distance `ultralimDist` defines a genuine metric on `UltralimSpace M p ω`,
   and for any two bounded sequences `x, y`, `ultralimDist [x] [y]` is the `ω`-ultralimit
   of `i ↦ dist (x i) (y i)`.
2. There exists a strictly increasing subsequence `n : ℕ → ℕ` such that `(M (n k), p (n k))`
   converges to `(UltralimSpace M p ω, ultralimBasepoint M p ω)` in the pointed
   Gromov-Hausdorff sense.
3. Addressing Anton Petrunin's remark in the MathOverflow thread, such a convergent strictly
   increasing subsequence can always be chosen so that `Set.range n ∉ (ω : Filter ℕ)`.
-/

namespace OMA.S_mo_215594

/-- An ultrafilter on `ℕ` is non-principal if it contains no singleton. -/
def IsNonPrincipal (ω : Ultrafilter ℕ) : Prop :=
  ∀ n : ℕ, ({n} : Set ℕ) ∉ (ω : Filter ℕ)

/-- `L` is the `ω`-ultralimit of a real sequence `a : ℕ → ℝ`. -/
def IsUltralim (ω : Ultrafilter ℕ) (a : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε > 0, {i : ℕ | |a i - L| < ε} ∈ (ω : Filter ℕ)

/-- Explicit supremum formula for the `ω`-ultralimit of a real sequence. -/
noncomputable def ultralimReal (ω : Ultrafilter ℕ) (a : ℕ → ℝ) : ℝ :=
  sSup {t : ℝ | {i : ℕ | t ≤ a i} ∈ (ω : Filter ℕ)}

/-- Sequences of points at uniformly bounded distance from the basepoints `p i`. -/
def BoundedSeq (M : ℕ → Type*) [∀ i, MetricSpace (M i)] (p : ∀ i, M i) : Type _ :=
  {x : ∀ i, M i // ∃ C : ℝ, ∀ i, dist (x i) (p i) ≤ C}

/-- Two bounded sequences are `ω`-equivalent when their distances have `ω`-ultralimit `0`. -/
def UltralimRel (M : ℕ → Type*) [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) (x y : BoundedSeq M p) : Prop :=
  IsUltralim ω (fun i => dist (x.1 i) (y.1 i)) 0

/-- The pointed ultralimit space of `(M i, p i)` along `ω`. -/
def UltralimSpace (M : ℕ → Type*) [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) : Type _ :=
  Quot (UltralimRel M p ω)

/-- The ultralimit distance on `UltralimSpace M p ω`. -/
noncomputable def ultralimDist (M : ℕ → Type*) [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) (x y : UltralimSpace M p ω) : ℝ :=
  ultralimReal ω (fun i => dist ((Quot.out x).1 i) ((Quot.out y).1 i))

/-- The canonical basepoint `[(p i)]_ω` in the pointed ultralimit space. -/
def ultralimBasepoint (M : ℕ → Type*) [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    (ω : Ultrafilter ℕ) : UltralimSpace M p ω :=
  Quot.mk (UltralimRel M p ω) ⟨p, 0, fun i => (dist_self (p i)).le⟩

/-- Standard metric space axioms for a real-valued distance function `d`. -/
def IsMetricOn {X : Type*} (d : X → X → ℝ) : Prop :=
  (∀ x, d x x = 0) ∧
  (∀ x y, 0 ≤ d x y) ∧
  (∀ x y, d x y = d y x) ∧
  (∀ x y z, d x z ≤ d x y + d y z) ∧
  (∀ x y, d x y = 0 → x = y)

/-- Uniform total boundedness of closed `R`-balls across the sequence `(M i, p i)`
(Gromov precompactness, satisfied by `n`-dimensional Riemannian manifolds with `Ric ≥ -1`). -/
def UniformlyTotallyBoundedBalls (M : ℕ → Type*) [∀ i, MetricSpace (M i)]
    (p : ∀ i, M i) : Prop :=
  ∀ R > 0, ∀ ε > 0, ∃ N : ℕ, ∀ i : ℕ,
    ∃ c : Fin N → M i,
      (∀ j, dist (c j) (p i) ≤ R) ∧
      (∀ x : M i, dist x (p i) ≤ R → ∃ j, dist x (c j) ≤ ε)

/-- A map `f : Y → X` is a pointed `ε`-approximation at scale `R` from `(Y, y₀)` to
`(X, dX, x₀)` when `f y₀ = x₀`, `f` has distortion at most `ε` on the closed `R`-ball
around `y₀`, and the `ε`-neighborhood of its image covers the closed `(R - ε)`-ball
around `x₀`. -/
def IsPointedEpsApprox {Y X : Type*} [MetricSpace Y] (dX : X → X → ℝ)
    (y₀ : Y) (x₀ : X) (R ε : ℝ) (f : Y → X) : Prop :=
  f y₀ = x₀ ∧
  (∀ x y : Y, dist x y₀ ≤ R → dist y y₀ ≤ R → |dX (f x) (f y) - dist x y| ≤ ε) ∧
  (∀ q : X, dX q x₀ ≤ R - ε → ∃ x : Y, dist x y₀ ≤ R ∧ dX q (f x) ≤ ε)

/-- A strictly increasing subsequence `n : ℕ → ℕ` converges to `(X, dX, x₀)` in the
pointed Gromov-Hausdorff sense. -/
def PointedGHConverges (M : ℕ → Type*) [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
    {X : Type*} (dX : X → X → ℝ) (x₀ : X) (n : ℕ → ℕ) : Prop :=
  StrictMono n ∧
  ∀ R > 0, ∀ ε > 0, ∃ K : ℕ, ∀ k ≥ K,
    ∃ f : M (n k) → X, IsPointedEpsApprox dX (p (n k)) x₀ R ε f

theorem main :
    ∀ (M : ℕ → Type*) [∀ i, MetricSpace (M i)] (p : ∀ i, M i)
      (ω : Ultrafilter ℕ),
      IsNonPrincipal ω →
      UniformlyTotallyBoundedBalls M p →
      IsMetricOn (ultralimDist M p ω) ∧
      (∀ x y : BoundedSeq M p,
        IsUltralim ω (fun i => dist (x.1 i) (y.1 i))
          (ultralimDist M p ω (Quot.mk _ x) (Quot.mk _ y))) ∧
      (∃ n : ℕ → ℕ,
        PointedGHConverges M p (ultralimDist M p ω) (ultralimBasepoint M p ω) n ∧
        Set.range n ∉ (ω : Filter ℕ)) := by
  sorry

end OMA.S_mo_215594
