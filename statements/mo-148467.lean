import Mathlib.Topology.MetricSpace.Basic

/-!
# MathOverflow 148467: Fourier analysis for the discrete cube in CAT(0) spaces

Source: https://mathoverflow.net/questions/148467
Author: Manor Mendel (2013-11-10)

Universal weak Parseval lower bound and two-sided dimension-free discrete-Laplacian Walsh-Fourier
equivalence for maps `f : Cube n → X` from the discrete hypercube into nonempty complete `CAT(0)`
metric spaces.
-/

namespace OMA.S_mo_148467

/-- A metric space `(X, d)` is a `CAT(0)` space if every pair of points `x, y : X` is joined by a
curve `γ : [0, 1] → X` with `γ 0 = x`, `γ 1 = y`, and the Bruhat-Tits quadratic distance comparison
`d(z, γ t)² ≤ (1 - t) d(z, x)² + t d(z, y)² - t (1 - t) d(x, y)²` for all `z : X` and
`t ∈ [0, 1]`. -/
def IsCAT0 (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ 1 = y ∧
    ∀ (z : X) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      dist z (γ t) ^ 2 ≤
        (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2

/-- A point `p : X` is a Frechet barycenter of a finite family `g : ι → X` if it minimizes the
empirical sum of squared distances `q ↦ ∑ i, d(g i, q)²`. -/
def IsBarycenter {X ι : Type*} [MetricSpace X] [Fintype ι] (g : ι → X) (p : X) : Prop :=
  ∀ q : X, ∑ i : ι, dist (g i) p ^ 2 ≤ ∑ i : ι, dist (g i) q ^ 2

/-- The Frechet barycenter `b(g)` of a finite family `g : ι → X` in a nonempty metric space
(uniquely determined whenever `ι` is nonempty and `X` is a complete `CAT(0)` space). -/
noncomputable def barycenter {X ι : Type*} [MetricSpace X] [Nonempty X] [Fintype ι]
    (g : ι → X) : X :=
  @dite X (∃ p : X, IsBarycenter g p) (Classical.propDecidable _)
    (fun h => Classical.choose h) (fun _ => Classical.arbitrary X)

/-- The `n`-dimensional discrete hypercube `{-1, 1}^n`, encoded as `Fin n → Bool`. -/
abbrev Cube (n : ℕ) : Type := Fin n → Bool

/-- The Walsh character `W_A(x) = ∏_{i ∈ A} (-1)^{x_i} ∈ {-1, 1}` for `A ⊆ Fin n`. -/
def walshChar {n : ℕ} (A : Finset (Fin n)) (x : Cube n) : ℤ :=
  ∏ i ∈ A, if x i then (-1 : ℤ) else 1

/-- Positive Walsh half-cube `A_+ = {x ∈ Cube n : W_A(x) = 1}`. -/
def posHalf {n : ℕ} (A : Finset (Fin n)) : Finset (Cube n) :=
  Finset.univ.filter (fun x => walshChar A x = 1)

/-- Negative Walsh half-cube `A_- = {x ∈ Cube n : W_A(x) = -1}`. -/
def negHalf {n : ℕ} (A : Finset (Fin n)) : Finset (Cube n) :=
  Finset.univ.filter (fun x => walshChar A x = -1)

/-- Neighbor of `x : Cube n` obtained by flipping the `j`-th coordinate. -/
def flipCoord {n : ℕ} (x : Cube n) (j : Fin n) : Cube n :=
  Function.update x j (!x j)

/-- Empirical Frechet barycenter of `f` restricted to a subset `S ⊆ Cube n`. -/
noncomputable def subsetBarycenter {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) (S : Finset (Cube n)) : X :=
  barycenter (fun x : {y : Cube n // y ∈ S} => f x.1)

/-- Squared Walsh coefficient `‖f̂(A)‖² = (1 / 4) d_X(b(f|_{A_+}), b(f|_{A_-}))²`. -/
noncomputable def walshCoeffSq {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) (A : Finset (Fin n)) : ℝ :=
  (1 / 4 : ℝ) * dist (subsetBarycenter f (posHalf A)) (subsetBarycenter f (negHalf A)) ^ 2

/-- Metric variance `V(f) = 2^{-n} ∑_{x ∈ Cube n} d_X(f(x), b(f))²`. -/
noncomputable def cubeVariance {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * ∑ x : Cube n, dist (f x) (barycenter f) ^ 2

/-- Total Walsh-Fourier energy `P(f) = ∑_{∅ ≠ A ⊆ Fin n} ‖f̂(A)‖²`. -/
noncomputable def walshEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.Nonempty), walshCoeffSq f A

/-- Laplacian-weighted Walsh-Fourier energy `E_Four(f) = ∑_{∅ ≠ A ⊆ Fin n} |A|² ‖f̂(A)‖²`. -/
noncomputable def laplacianWalshEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => A.Nonempty),
    (A.card : ℝ) ^ 2 * walshCoeffSq f A

/-- Metric Laplacian energy `E_Δ(f) = 2^{-n} n² ∑_{x ∈ Cube n} d_X(f(x), b({f(x ⊕ e_j)}_j))²`. -/
noncomputable def laplacianEnergy {n : ℕ} {X : Type*} [MetricSpace X] [Nonempty X]
    (f : Cube n → X) : ℝ :=
  ((2 : ℝ) ^ n)⁻¹ * (n : ℝ) ^ 2 *
    ∑ x : Cube n, dist (f x) (barycenter (fun j : Fin n => f (flipCoord x j))) ^ 2

/-- MathOverflow 148467 (Manor Mendel, 2013): at least one of the three universal CAT(0)
hypercube Parseval / Laplacian-equivalence inequalities holds with a dimension-independent and
space-independent positive constant across all `n ≥ 1`, all nonempty complete `CAT(0)` spaces `X`,
and all `f : Cube n → X`: (i) `c · V(f) ≤ ∑_{A ≠ ∅} ‖f̂(A)‖²`, (ii) `c · E_Δ(f) ≤
∑_{A ≠ ∅} |A|² ‖f̂(A)‖²`, or (iii) `∑_{A ≠ ∅} |A|² ‖f̂(A)‖² ≤ C · E_Δ(f)`. -/
theorem main :
  (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n →
    ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X],
      IsCAT0 X → ∀ f : Cube n → X, c * cubeVariance f ≤ walshEnergy f) ∨
  (∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ), 1 ≤ n →
    ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X],
      IsCAT0 X → ∀ f : Cube n → X, c * laplacianEnergy f ≤ laplacianWalshEnergy f) ∨
  (∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 1 ≤ n →
    ∀ (X : Type) [MetricSpace X] [CompleteSpace X] [Nonempty X],
      IsCAT0 X → ∀ f : Cube n → X, laplacianWalshEnergy f ≤ C * laplacianEnergy f)
 := by
  sorry

end OMA.S_mo_148467
