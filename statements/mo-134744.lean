import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv

/-!
# Algorithms for Solving Quaternary Quadratic Forms over General Fields

This file formalizes the algebraic core of reducing and solving quaternary quadratic forms
over any field `K` of characteristic not equal to `2` (in particular, any number field or
global field of characteristic `≠ 2`), answering MathOverflow 134744:

1. **Diagonalization & Degeneracy**: Over any field `K` with `Invertible (2 : K)`, every
   degenerate quadratic form is isotropic, and every nondegenerate 4-dimensional quadratic form
   is isometric to a nondegenerate diagonal form `weightedSumSquares K w` (`w : Fin 4 → Kˣ`),
   preserving isotropy.
2. **Binary Base Case**: A nondegenerate diagonal binary form `⟨a₀, a₁⟩` is isotropic if and
   only if `-a₀ * a₁` is a square in `K`.
3. **Schicho–Pílniková Splitting into Two Ternary Forms (over any field `K`)**: A nondegenerate
   diagonal quaternary form `⟨a₀, a₁, a₂, a₃⟩` is isotropic if and only if either `⟨a₀, a₁⟩` or
   `⟨a₂, a₃⟩` is isotropic, or there exists `t ∈ Kˣ` such that both ternary forms
   `⟨a₀, a₁, -t⟩` and `⟨a₂, a₃, t⟩` are isotropic; moreover, `glueTernarySolutions` constructively
   assembles any pair of ternary solutions into a nontrivial quaternary solution.
4. **Square-Discriminant Reduction to a Single Ternary Form**: Whenever `∏ i, w i = c²` in `Kˣ`,
   the quaternary form `⟨a₀, a₁, a₂, a₃⟩` is isotropic if and only if the single ternary form
   `⟨a₀, a₁, a₂⟩` is isotropic.
5. **Secant Parameterization**: From any single nontrivial isotropic vector `v₀` of `Q`,
   `secantParam Q v₀ u` produces isotropic vectors for all `u` and recovers every isotropic
   vector not orthogonal to `v₀` up to a nonzero scalar.
-/

namespace OMA.S_mo_134744

/-- The left binary subform `⟨w 0, w 1⟩` of a diagonal quaternary form `w : Fin 4 → Kˣ`. -/
def binLeft {K : Type*} [CommRing K] (w : Fin 4 → Kˣ) : Fin 2 → Kˣ :=
  fun i => match i with
    | 0 => w 0
    | 1 => w 1

/-- The right binary subform `⟨w 2, w 3⟩` of a diagonal quaternary form `w : Fin 4 → Kˣ`. -/
def binRight {K : Type*} [CommRing K] (w : Fin 4 → Kˣ) : Fin 2 → Kˣ :=
  fun i => match i with
    | 0 => w 2
    | 1 => w 3

/-- The left ternary splitting form `⟨w 0, w 1, -t⟩` for parameter `t : Kˣ`. -/
def ternLeft {K : Type*} [CommRing K] (w : Fin 4 → Kˣ) (t : Kˣ) : Fin 3 → Kˣ :=
  fun i => match i with
    | 0 => w 0
    | 1 => w 1
    | 2 => -t

/-- The right ternary splitting form `⟨w 2, w 3, t⟩` for parameter `t : Kˣ`. -/
def ternRight {K : Type*} [CommRing K] (w : Fin 4 → Kˣ) (t : Kˣ) : Fin 3 → Kˣ :=
  fun i => match i with
    | 0 => w 2
    | 1 => w 3
    | 2 => t

/-- The ternary subform `⟨w 0, w 1, w 2⟩` obtained by dropping the fourth variable. -/
def ternDrop3 {K : Type*} [CommRing K] (w : Fin 4 → Kˣ) : Fin 3 → Kˣ :=
  fun i => match i with
    | 0 => w 0
    | 1 => w 1
    | 2 => w 2

/-- Constructively glues a nontrivial zero `x` of `⟨w 0, w 1, -t⟩` and a nontrivial zero `y` of
`⟨w 2, w 3, t⟩` into a nontrivial zero of `⟨w 0, w 1, w 2, w 3⟩`. -/
def glueTernarySolutions {K : Type*} [CommRing K] [DecidableEq K]
    (x y : Fin 3 → K) : Fin 4 → K :=
  if x 2 = 0 then
    fun i => match i with
      | 0 => x 0
      | 1 => x 1
      | 2 => 0
      | 3 => 0
  else if y 2 = 0 then
    fun i => match i with
      | 0 => 0
      | 1 => 0
      | 2 => y 0
      | 3 => y 1
  else
    fun i => match i with
      | 0 => y 2 * x 0
      | 1 => y 2 * x 1
      | 2 => x 2 * y 0
      | 3 => x 2 * y 1

/-- Stereographic / secant projection from a known isotropic vector `v₀` of `Q`. -/
def secantParam {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (Q : QuadraticForm K V) (v₀ u : V) : V :=
  Q u • v₀ - QuadraticMap.polar Q v₀ u • u

/-- Main theorem for `mo-134744`: over any field `K` with `Invertible (2 : K)` (including every
number field and every global field of characteristic `≠ 2`), solving quaternary quadratic forms
reduces rigorously and constructively to diagonalization, binary square tests, Schicho–Pílniková
splitting into two ternary forms, single-ternary reduction in the square-discriminant case, and
secant parameterization of all solutions. -/
theorem main :
    (∀ {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
        (Q : QuadraticForm K V),
      ¬ (QuadraticMap.associated (R := K) Q).SeparatingLeft → ¬ Q.Anisotropic) ∧
    (∀ {K V : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup V] [Module K V]
        [FiniteDimensional K V] (Q : QuadraticForm K V),
      Module.finrank K V = 4 →
      (QuadraticMap.associated (R := K) Q).SeparatingLeft →
      ∃ w : Fin 4 → Kˣ,
        Nonempty (Q.IsometryEquiv (QuadraticMap.weightedSumSquares K w)) ∧
        (¬ Q.Anisotropic ↔ ¬ (QuadraticMap.weightedSumSquares K w).Anisotropic)) ∧
    (∀ {K : Type*} [Field K] (w : Fin 2 → Kˣ),
      ¬ (QuadraticMap.weightedSumSquares K w).Anisotropic ↔
        ∃ c : K, c ^ 2 = -((w 0 : K) * (w 1 : K))) ∧
    (∀ {K : Type*} [Field K] (w : Fin 4 → Kˣ),
      ¬ (QuadraticMap.weightedSumSquares K w).Anisotropic ↔
        ¬ (QuadraticMap.weightedSumSquares K (binLeft w)).Anisotropic ∨
        ¬ (QuadraticMap.weightedSumSquares K (binRight w)).Anisotropic ∨
        ∃ t : Kˣ,
          ¬ (QuadraticMap.weightedSumSquares K (ternLeft w t)).Anisotropic ∧
          ¬ (QuadraticMap.weightedSumSquares K (ternRight w t)).Anisotropic) ∧
    (∀ {K : Type*} [Field K] [DecidableEq K] (w : Fin 4 → Kˣ) (t : Kˣ) (x y : Fin 3 → K),
      x ≠ 0 → QuadraticMap.weightedSumSquares K (ternLeft w t) x = 0 →
      y ≠ 0 → QuadraticMap.weightedSumSquares K (ternRight w t) y = 0 →
      glueTernarySolutions x y ≠ 0 ∧
      QuadraticMap.weightedSumSquares K w (glueTernarySolutions x y) = 0) ∧
    (∀ {K : Type*} [Field K] (w : Fin 4 → Kˣ) (c : Kˣ),
      (w 0 : K) * (w 1 : K) * (w 2 : K) * (w 3 : K) = (c : K) ^ 2 →
      (¬ (QuadraticMap.weightedSumSquares K w).Anisotropic ↔
        ¬ (QuadraticMap.weightedSumSquares K (ternDrop3 w)).Anisotropic)) ∧
    (∀ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
        (Q : QuadraticForm K V) (v₀ : V),
      Q v₀ = 0 →
      (∀ u : V, Q (secantParam Q v₀ u) = 0) ∧
      (∀ u : V, Q u = 0 → QuadraticMap.polar Q v₀ u ≠ 0 →
        ∃ c : K, c ≠ 0 ∧ secantParam Q v₀ u = c • u)) := by
  sorry

end OMA.S_mo_134744
