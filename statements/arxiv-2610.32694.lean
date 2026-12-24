import Mathlib

/-!
# Arithmetic of Planat's genus-two Xi spectral core

Source: https://arxiv.org/html/2610.32694v1
Credit: @kumagi

Conjecture 1.1 concerns periods of the Xi action differential on the local
spectral cover. Conjecture 3.36 concerns the Néron–Severi rank of the Jacobian
of the compact sextic model. Its holomorphic periods use the sextic itself.
-/

namespace OMA.S_arxiv_2610_32694

open Complex MeasureTheory

noncomputable section

/-- Section 2, Eq. (4). Here `completedRiemannZeta₀` is Mathlib's entire
regularization of the completed zeta function. If s = 1/2 + √T, then
s(s−1)Λ(s) = (T−1/4)Λ₀(s)+1, with the analytic value at s=0 or s=1. -/
def y (T : ℂ) : ℂ :=
  ((T - 1 / 4) * completedRiemannZeta₀ (1 / 2 + T ^ (1 / 2 : ℂ)) + 1) / 8

def n₂ (T : ℂ) : ℂ :=
  deriv (deriv y) T * y T - deriv y T ^ 2

def n₃ (T : ℂ) : ℂ :=
  deriv (deriv (deriv y)) T * y T ^ 2 -
    3 * deriv (deriv y) T * deriv y T * y T + 2 * deriv y T ^ 3

def eNumerator (T : ℂ) : ℂ :=
  2 * deriv y T * y T + 2 * T * n₂ T - (2 * deriv y 0 / y 0) * y T ^ 2

/-- Eq. (11), with its removable singularity evaluated at zero. -/
def e (T : ℂ) : ℂ :=
  if T = 0 then deriv eNumerator 0 else eNumerator T / T

/-- The regular numerator in Eq. (12). -/
def k (T : ℂ) : ℂ :=
  (4 * n₂ T * y T + 2 * T * n₃ T) ^ 2 -
    4 * e T ^ 2 * (2 * deriv y T * y T + 2 * (T - T ^ 2) * n₂ T)

def discriminant (T : ℂ) : ℂ := k T / y T ^ 6

def center₁ : ℂ :=
  -231.0846402275628298879620029048 + 59.4949465030781144742436618558 * I

def center₂ : ℂ :=
  -269.8852991848204115111948309919 + 150.2255429937459843575350632811 * I

/-- The four root representatives isolated in Theorems 3.1–3.3.
The two lower-half-plane roots are their conjugates. -/
def SelectedRoots (a b : ℝ) (c₁ c₂ : ℂ) : Prop :=
  a ∈ Set.Ioo (-65.85) (-65.70) ∧ b ∈ Set.Ioo 46.3829 46.3830 ∧
  c₁ ∈ Metric.ball center₁ (1 / 10 ^ 9) ∧ c₂ ∈ Metric.ball center₂ (1 / 10 ^ 9) ∧
  ∀ z ∈ ({(a : ℂ), (b : ℂ), c₁, c₂} : Set ℂ), k z = 0 ∧ deriv k z ≠ 0 ∧ y z ≠ 0

def along (a b : ℂ) (t : ℝ) : ℂ := a + (t : ℂ) * (b - a)

/-- Analytic continuation along a straight segment, represented by its
continuous square root. If the interior has no branch values, the two
choices differ by an overall sign. -/
def IsLift (f : ℂ → ℂ) (a b : ℂ) (w : ℝ → ℂ) : Prop :=
  ContinuousOn w (Set.Icc 0 1) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, w t ^ 2 = f (along a b t)) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, w t ≠ 0)

def integral (a b : ℂ) (f : ℝ → ℂ) : ℂ :=
  (b - a) * ∫ t in (0 : ℝ)..1, f t

/-- The calibrated four segments in Supplement period_heat/cert_period_heat_v10.py.
The signs match the author's normalization u₁,u₂,r₂ > 0 and d = r₁−r₂ < 0. -/
def actionNonresonance (a b c₁ c₂ : ℂ) : Prop :=
  ∃ w₀ w₁ wd w₂ : ℝ → ℂ,
    IsLift discriminant a b w₀ ∧ IsLift discriminant c₁ (star c₁) w₁ ∧
    IsLift discriminant 10 c₁ wd ∧ IsLift discriminant c₁ c₂ w₂ ∧
    let u₁ := 2 * |(integral a b w₀).re|
    let u₂ := 2 * |(integral c₁ (star c₁) w₁).re|
    let d := -2 * |(integral 10 c₁ wd).im|
    let r₂ := 2 * |(integral c₁ c₂ w₂).im|
    Irrational (u₁ / u₂) ∧ Irrational ((d + r₂) / r₂)

def sextic (a b c₁ c₂ z : ℂ) : ℂ :=
  (z - a) * (z - b) * (z - c₁) * (z - star c₁) * (z - c₂) * (z - star c₂)

def latticeEdges (a b c₁ c₂ : ℂ) : Fin 4 → ℂ × ℂ :=
  ![(a, b), (c₁, star c₁), (a, c₁), (c₁, c₂)]

/-- The two standard holomorphic differentials of the compact sextic, integrated
on a lifted cut or connector and its return on the opposite sheet. -/
def periodColumns (edges : Fin 4 → ℂ × ℂ) (w : Fin 4 → ℝ → ℂ) :
    Fin 4 → ℂ × ℂ := fun i =>
  let (a, b) := edges i
  (2 * integral a b (fun t => 1 / w i t),
   2 * integral a b (fun t => along a b t / w i t))

def periodMinors (p : Fin 4 → ℂ × ℂ) : {ij : Fin 4 × Fin 4 // ij.1 < ij.2} → ℂ :=
  fun ij => (p ij.val.1).1 * (p ij.val.2).2 - (p ij.val.2).1 * (p ij.val.1).2

/-- The five edges comprising the three branch cuts and two connectors form
a tree. Its lifted edge cycles generate the homology of the local double
cover. After compactifying, the relation from the boundary of a cut sheet
is the signed sum of the three branch-cut cycles, so the remaining four
cycles give a basis over ℚ. The omitted edge is c₂–conj(c₂).

The six minors are the integrals of the holomorphic two-form on the
exterior-square basis of the Jacobian lattice. Rational 2-cycles annihilated
by that form also annihilate its conjugate, and are exactly the rational
cycles of Hodge type (1,1). The Lefschetz (1,1) theorem and rank–nullity put
the minimal Picard rank condition at span dimension 5. This is the
basis-independent version of Eq. (83), hence of Conjecture 3.36. -/
def minimalPicardRank (a b c₁ c₂ : ℂ) : Prop :=
  let edges := latticeEdges a b c₁ c₂
  ∃ w : Fin 4 → ℝ → ℂ,
    (∀ i, IsLift (sextic a b c₁ c₂) (edges i).1 (edges i).2 (w i)) ∧
    Module.finrank ℚ (Submodule.span ℚ (Set.range (periodMinors (periodColumns edges w)))) = 5

/-- Conjectures 1.1 and 3.36 at the arithmetic fixed point. -/
theorem main :
    ∃ (a b : ℝ) (c₁ c₂ : ℂ), SelectedRoots a b c₁ c₂ ∧
      actionNonresonance a b c₁ c₂ ∧ minimalPicardRank a b c₁ c₂ := by
  sorry

end

end OMA.S_arxiv_2610_32694
