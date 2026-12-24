import Mathlib

/-!
# Certified bounds for the nearest Dirichlet eigenvalue of a radial linearization

Source: https://mathoverflow.net/questions/425958
Credit: @Cameron-Lyons

We take the N=3, p=3 case requested in the question, with Dirichlet
boundary conditions. The estimate works for every continuous radial
profile u, in particular for each of the sign-changing solutions.

We use the standard spherical harmonic description of the full spectrum.
For angular degree l write the radial part as r^l y(r). With V=3u²
the eigen-equation becomes (r^(2l+2) y')' = -r^(2l+2) (V+μ) y.
Regularity selects the bounded branch, normalized by y(0)=1, with flux
zero at zero. The outer boundary condition is y(1)=0. All degrees are
included. Multiplicities do not affect the distance to zero.
-/

namespace OMA.S_mo_425958

open Set MeasureTheory
open scoped BigOperators Real

noncomputable section

def unitSeg := Icc (0 : ℝ) 1
def order (l : ℕ) := 2*l+1

/-- The regular radial initial conditions and the differential system
for y and the flux p. The radial weight exponent d+1 equals 2l+2. -/
def regular (V : ℝ → ℝ) (d : ℕ) (μ : ℝ) (y p : ℝ → ℝ) : Prop :=
  ContinuousOn y unitSeg ∧ ContinuousOn p unitSeg ∧ y 0 = 1 ∧ p 0 = 0 ∧
    ∀ r ∈ Ioo (0:ℝ) 1,
      HasDerivAt y (p r / r^(d+1)) r ∧
      HasDerivAt p (-(r^(d+1) * (V r + μ) * y r)) r

def eigen (V : ℝ → ℝ) (μ : ℝ) : Prop :=
  ∃ (l : ℕ) (y p : ℝ → ℝ), regular V (order l) μ y p ∧ y 1 = 0

def gap (V : ℝ → ℝ) : ℝ := sInf {a | ∃ μ, eigen V μ ∧ |μ| = a}

/-- Volterra integration on a fixed interval. -/
def step (V : ℝ → ℝ) (d : ℕ) (μ : ℝ) (y : ℝ → ℝ) (r : ℝ) : ℝ :=
  -(r^2 * ∫ t in (0:ℝ)..1, (t * (1-t^d) / d) * ((V (r*t) + μ) * y (r*t)))

def term (V : ℝ → ℝ) (d : ℕ) (μ : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n+1 => step V d μ (term V d μ n)

/-- A polynomial in the trial energy, calculated by finitely many integrations. -/
def truncation (V : ℝ → ℝ) (d N : ℕ) (μ : ℝ) :=
  ∑ n ∈ Finset.range N, term V d μ n 1

def tailBound (B : ℝ) (N : ℕ) : ℝ :=
  Real.exp B - ∑ n ∈ Finset.range N, B^n / n.factorial

/-- Bound for |V+μ| throughout the search window |μ| ≤ M+49. -/
def budget (M : ℝ) := 2*M + 49

def exclude (V : ℝ → ℝ) (M R : ℝ) (N : ℕ) : Prop :=
  ∀ l : ℕ, l ≤ ⌈budget M⌉₊ → ∀ μ ∈ Icc (-R) R,
    tailBound (budget M) N < |truncation V (order l) N μ|

def bracket (V : ℝ → ℝ) (M R : ℝ) (N : ℕ) : Prop :=
  ∃ l : ℕ, l ≤ ⌈budget M⌉₊ ∧ ∃ a ∈ Ioo (-R) R, ∃ b ∈ Ioo (-R) R,
    truncation V (order l) N a < -tailBound (budget M) N ∧
    tailBound (budget M) N < truncation V (order l) N b

/-- Both strict inequalities have finite certificates. Thus one can
enclose the gap to arbitrary absolute accuracy, even at a zero mode.
There is no uniform-in-m spacing assumption. -/
theorem main : ∀ (u : ℝ → ℝ) (M : ℝ), Continuous u →
    (∀ r ∈ unitSeg, 3*(u r)^2 ≤ M) →
    let V := fun r => 3*(u r)^2
    (∃ μ, eigen V μ ∧ |μ| = gap V ∧ gap V ≤ M+48) ∧
    ∀ R : ℝ, 0 ≤ R → R ≤ M+49 →
      (R < gap V ↔ ∃ N, exclude V M R N) ∧
      (gap V < R ↔ ∃ N, bracket V M R N) := by
  sorry

end

end OMA.S_mo_425958
