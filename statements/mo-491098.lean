import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Extinction-point stability for planar curve shortening
Left to Solve: https://lefttosolve.com/p/mo-491098
Primary source: https://mathoverflow.net/questions/491098/does-curve-shortening-flow-turn-closeness-in-flat-norm-to-closeness-in-c-infty

We state both the fixed-time C-infinity question and the explicitly
weaker extinction-point question.
-/

open Set
open scoped Interval ContDiff

namespace OMA.S_mo_491098

abbrev Plane := ℝ × ℝ
abbrev Curve := ℝ → Plane
abbrev Evolution := ℝ → Curve

def dot (x y : Plane) : ℝ := x.1*y.1+x.2*y.2

noncomputable def euclideanLength (x : Plane) : ℝ := Real.sqrt (dot x x)

def IsJordan (c : Curve) : Prop :=
  ContDiff ℝ ∞ c ∧ Function.Periodic c 1 ∧
  InjOn c (Ico 0 1) ∧ ∀ s, deriv c s ≠ 0

/-- The classical Euclidean curvature vector. -/
noncomputable def curvature (c : Curve) (s : ℝ) : Plane :=
  let v := deriv c s
  let a := deriv (deriv c) s
  let vv := dot v v
  (1/vv) • a - (dot v a/vv^2) • v

/-- Velocity may differ from the curvature vector by a tangent vector,
allowing different smooth parametrizations of the same geometric flow. -/
def IsShortening (F : Evolution) (τ : ℝ) : Prop :=
  0 < τ ∧
  ContinuousOn (fun p : Plane => F p.1 p.2) (Ico 0 τ ×ˢ univ) ∧
  ContDiffOn ℝ ∞ (fun p : Plane => F p.1 p.2) (Ioo 0 τ ×ˢ univ) ∧
  (∀ t ∈ Ico 0 τ, IsJordan (F t)) ∧
  ∀ t ∈ Ioo 0 τ, ∀ s, ∃ tangentialSpeed : ℝ,
    deriv (fun u => F u s) t =
      curvature (F t) s + tangentialSpeed • deriv (F t) s

def ExtinguishesAt (F : Evolution) (τ : ℝ) (p : Plane) : Prop :=
  ∀ ε > 0, ∃ a ∈ Ioo 0 τ, ∀ t ∈ Ioo a τ, ∀ s,
    euclideanLength (F t s - p) < ε

/-- A smooth compactly supported one-form A dx + B dy with comass
at most 1, whose exterior derivative has comass at most 1. -/
def FlatTest (A B : Plane → ℝ) : Prop :=
  ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
  HasCompactSupport A ∧ HasCompactSupport B ∧
  ∀ p : Plane,
    euclideanLength (A p, B p) ≤ 1 ∧
    |fderiv ℝ B p (1, 0) - fderiv ℝ A p (0, 1)| ≤ 1

noncomputable def integrateForm (c : Curve) (A B : Plane → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    A (c s) * (deriv c s).1 + B (c s) * (deriv c s).2

/-- Strict flat-distance bound for the difference of the two oriented
current cycles, written in dual form. The common margin b implements
a strict bound on the supremum over all the tests. -/
def FlatClose (c d : Curve) (ε : ℝ) : Prop :=
  ∃ b : ℝ, b < ε ∧
    ∀ A B, FlatTest A B →
      |integrateForm c A B - integrateForm d A B| ≤ b

/-- Continuity of the extinction point as the initial current varies
in the flat norm. The classical smooth flows are assumed given. -/
def ExtinctionStability : Prop :=
  ∀ (F : Evolution) (τ : ℝ) (p : Plane),
    IsShortening F τ → ExtinguishesAt F τ p →
    ∀ ε > 0, ∃ δ > 0,
      ∀ (G : Evolution) (σ : ℝ) (q : Plane),
        IsShortening G σ → ExtinguishesAt G σ q →
        FlatClose (F 0) (G 0) δ → euclideanLength (q - p) < ε

/-- A smooth strictly increasing lift of a circle reparametrization. -/
def CircleReparametrization (ψ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ (∀ s, ψ (s+1) = ψ s + 1) ∧ ∀ s, 0 < deriv ψ s

/-- The k-th neighborhood tests in the smooth topology, up to an
orientation-preserving circle reparametrization. -/
def SmoothCloseAtOrder (c d : Curve) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ ψ : ℝ → ℝ, CircleReparametrization ψ ∧
    ∀ j ≤ k, ∀ s ∈ Icc (0 : ℝ) 1,
      euclideanLength (iteratedDeriv j c s - iteratedDeriv j (d ∘ ψ) s) < ε

def FixedTimeStability : Prop :=
  ∀ (F : Evolution) (τ : ℝ) (p : Plane),
    IsShortening F τ → ExtinguishesAt F τ p →
    ∀ T ∈ Ioo 0 τ, ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ δ > 0,
      ∀ (G : Evolution) (σ : ℝ) (q : Plane),
        IsShortening G σ → ExtinguishesAt G σ q →
        FlatClose (F 0) (G 0) δ →
        T < σ ∧ SmoothCloseAtOrder (F T) (G T) k ε

/-- Statement only; no proof is claimed. -/
theorem main : FixedTimeStability ∧ ExtinctionStability := by
  sorry

end OMA.S_mo_491098

