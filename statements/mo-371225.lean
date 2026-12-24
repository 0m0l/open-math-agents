import Mathlib

/-!
# Positive lower bound for a Robin Green function

Source: https://mathoverflow.net/questions/371225/greens-function-for-robin-boundary-condition

Let Ω be a bounded open subset of ℝⁿ with smooth boundary, where n ≥ 3.
Let A be symmetric and uniformly elliptic, with entries in W²ᵖ(Ω), let
f ∈ Lᵖ(Ω) with p > n/2, and let g ∈ Lᑫ(∂Ω) with q > n−1.
Suppose that the Robin energy for −div(A∇u) + fu with boundary condition
(A∇u) · ν + gu = 0 is coercive on H¹(Ω). Does the associated Green
function have a uniform positive lower bound up to the boundary?
The question assumes a Green representation for right-hand sides in Lʳ(Ω),
1 < r < ∞. In the variational formulation this representation is an
almost-everywhere identity for the weak solution whenever it is in H¹.
The lower bound is on the closure, away from the diagonal. The question
says bounded subset and does not require connectedness.

On a smooth bounded open set, the Sobolev graphs used below are the closures
of the graphs of smooth ambient functions. The H¹ graph includes the trace,
which is continuous from H¹ to L² of the boundary. In particular the trace is
in L², as follows from its approximation by the traces of smooth functions.
Coercivity is unchanged
by omitting the factor of 1/2 in the source's energy.
-/

namespace OMA.S_mo_371225

open Set Filter MeasureTheory
open scoped ENNReal ContDiff Topology Gradient InnerProductSpace

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Coeff (n : ℕ) := E n →L[ℝ] E n

noncomputable def dx {n : ℕ} (Ω : Set (E n)) : Measure (E n) :=
  volume.restrict Ω

noncomputable def ds {n : ℕ} (Ω : Set (E n)) : Measure (E n) :=
  (MeasureTheory.Measure.hausdorffMeasure ((n : ℝ) - 1)).restrict (frontier Ω)

/-- A smooth boundary has a regular local defining function with the open
set on its negative side. -/
def SmoothBoundary {n : ℕ} (Ω : Set (E n)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ (U : Set (E n)) (ρ : E n → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ ρ U ∧ ρ x = 0 ∧ fderiv ℝ ρ x ≠ 0 ∧
      ∀ y ∈ U, y ∈ Ω ↔ ρ y < 0

/-- The W²ᵖ graph, expressed using convergence of all derivatives through order two. -/
def SobolevTwo {n : ℕ} (Ω : Set (E n)) (p : ℝ≥0∞) (A : E n → Coeff n) : Prop :=
  ∃ (D : E n → (E n →L[ℝ] Coeff n))
    (H : E n → ContinuousMultilinearMap ℝ (fun _ : Fin 2 => E n) (Coeff n)),
    MemLp A p (dx Ω) ∧ MemLp D p (dx Ω) ∧ MemLp H p (dx Ω) ∧
      ∀ ε : ℝ≥0∞, 0 < ε → ∃ B : E n → Coeff n, ContDiff ℝ ∞ B ∧
        eLpNorm (B - A) p (dx Ω) < ε ∧ eLpNorm (fderiv ℝ B - D) p (dx Ω) < ε ∧
        eLpNorm (iteratedFDeriv ℝ 2 B - H) p (dx Ω) < ε

structure State (n : ℕ) where
  val : E n → ℝ
  grad : E n → E n
  trace : E n → ℝ

def HOne {n : ℕ} (Ω : Set (E n)) (u : State n) : Prop :=
  MemLp u.val 2 (dx Ω) ∧ MemLp u.grad 2 (dx Ω) ∧
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ v : E n → ℝ, ContDiff ℝ ∞ v ∧
      eLpNorm (v - u.val) 2 (dx Ω) < ε ∧ eLpNorm (∇ v - u.grad) 2 (dx Ω) < ε ∧
      eLpNorm (v - u.trace) 2 (ds Ω) < ε

noncomputable def energy {n : ℕ} (Ω : Set (E n)) (A : E n → Coeff n)
    (f g : E n → ℝ) (u v : State n) : ℝ :=
  (∫ x, (⟪A x (u.grad x), v.grad x⟫_ℝ + f x * u.val x * v.val x) ∂dx Ω) +
    ∫ x, g x * u.trace x * v.trace x ∂ds Ω

def Coercive {n : ℕ} (Ω : Set (E n)) (A : E n → Coeff n) (f g : E n → ℝ) : Prop :=
  ∃ κ : ℝ, 0 < κ ∧ ∀ u : State n, HOne Ω u →
    κ * (∫ x, (‖u.grad x‖ ^ 2 + u.val x ^ 2) ∂dx Ω) ≤ energy Ω A f g u u

def WeakSolution {n : ℕ} (Ω : Set (E n)) (A : E n → Coeff n)
    (f g h : E n → ℝ) (u : State n) : Prop :=
  HOne Ω u ∧ ∀ v : State n, HOne Ω v →
    Integrable (fun x => h x * v.val x) (dx Ω) ∧
      energy Ω A f g u v = ∫ x, h x * v.val x ∂dx Ω

def Represents {n : ℕ} (Ω : Set (E n)) (A : E n → Coeff n)
    (f g : E n → ℝ) (G : E n → E n → ℝ) : Prop :=
  ∀ (r : ℝ) (h : E n → ℝ) (u : State n), 1 < r →
    MemLp h (ENNReal.ofReal r) (dx Ω) → WeakSolution Ω A f g h u →
      ∀ᵐ x ∂dx Ω, Integrable (fun y => G x y * h y) (dx Ω) ∧
        u.val x = ∫ y, G x y * h y ∂dx Ω

theorem main :
    ∀ (n : ℕ) (Ω : Set (E n)) (p q : ℝ) (A : E n → Coeff n) (f g : E n → ℝ),
      3 ≤ n → IsOpen Ω → Bornology.IsBounded Ω → SmoothBoundary Ω →
      (n : ℝ) / 2 < p → (n : ℝ) - 1 < q →
      SobolevTwo Ω (ENNReal.ofReal p) A → MemLp f (ENNReal.ofReal p) (dx Ω) →
      MemLp g (ENNReal.ofReal q) (ds Ω) →
      (∀ x ∈ Ω, ∀ v w : E n, ⟪A x v, w⟫_ℝ = ⟪v, A x w⟫_ℝ) →
      (∃ lambdaMin lambdaMax : ℝ, 0 < lambdaMin ∧ ∀ x ∈ Ω, ∀ v : E n,
        lambdaMin * ‖v‖ ^ 2 ≤ ⟪A x v, v⟫_ℝ ∧ ⟪A x v, v⟫_ℝ ≤ lambdaMax * ‖v‖ ^ 2) →
      Coercive Ω A f g →
      ∃ G : E n → E n → ℝ, Represents Ω A f g G ∧
        ∃ c : ℝ, 0 < c ∧ ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, x ≠ y → c ≤ G x y := by
  sorry

end OMA.S_mo_371225
