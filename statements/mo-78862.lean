import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Monodromy under right composition by the Euler derivative

Source: https://mathoverflow.net/questions/78862

Use initial Euler jets as coordinates on solution germs at an ordinary base
point in the common nonsingular locus, with q nonzero. Along a smooth loop q,
the chain rule multiplies Euler differentiation by q'/q. If v is the
companion jet of the Euler derivative of u, the factor equation transports v,
and integration of its first coordinate transports u. The identification of
companion transport with analytic continuation uses uniqueness of the
ordinary initial-value problem on each local solution chart. The composite
fixes constants and induces the factor monodromy on the quotient. Its
remaining matrix entry is the period functional on the transported jets.

The two factors are ∂ and ∂ − 1, where ∂ is the Euler derivative. The
common ordinary domain is the punctured plane, so continuation around the
winding-one circle determines each representation. Both factors act by
identity. Right composition by ∂ gives a nonidentity unipotent monodromy
in the first case and identity in the second.
-/

namespace OMA.S_mo_78862

noncomputable section

open Complex Filter MeasureTheory
open scoped Topology

def euler (f : ℂ → ℂ) (q : ℂ) : ℂ := q * deriv f q

/-- Euler companion matrix for an arbitrary monic homogeneous scalar equation.
The last row gives the coefficients of the lower Euler derivatives. -/
def companion {n : ℕ} (coeff : ℝ → Fin (n + 1) → ℂ) (t : ℝ)
    (v : Fin (n + 1) → ℂ) : Fin (n + 1) → ℂ :=
  Fin.lastCases (∑ i, coeff t i * v i) (fun i : Fin n => v i.succ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Solves (A : ℝ → E → E) (v : ℝ → E) : Prop :=
  ∀ t, HasDerivAt v (A t (v t)) t

def eulerIter : ℕ → (ℂ → ℂ) → ℂ → ℂ
  | 0, f => f
  | k + 1, f => euler (eulerIter k f)

/-- A local representative may change with the point on the continuation path. -/
def LocalEulerJets {n : ℕ} (q : ℝ → ℂ) (coeff : ℝ → Fin (n + 1) → ℂ)
    (v : ℝ → Fin (n + 1) → ℂ) : Prop :=
  ∀ t, ∃ f : ℂ → ℂ,
    (∀ i : Fin (n + 1), DifferentiableAt ℂ (eulerIter i.val f) (q t)) ∧
    (∀ i : Fin (n + 1), (fun s => v s i) =ᶠ[𝓝 t] fun s => eulerIter i.val f (q s)) ∧
    eulerIter (n + 1) f (q t) = ∑ i, coeff t i * v t i

/-- Endpoint graph of continuation in initial-jet coordinates. -/
def Transport (A : ℝ → E → E) (x y : E) : Prop :=
  ∃ v, Solves A v ∧ v 0 = x ∧ v 1 = y

/-- Endpoint graph after adjoining the unknown whose Euler derivative is
the scalar solution read from the companion jet. -/
def LiftedTransport (α : ℝ → ℂ) (read : E → ℂ) (A : ℝ → E → E)
    (x y : ℂ × E) : Prop :=
  ∃ (u : ℝ → ℂ) (v : ℝ → E),
    (∀ t, HasDerivAt u (α t * read (v t)) t) ∧ Solves A v ∧
    (u 0, v 0) = x ∧ (u 1, v 1) = y

/-- The winding-one circle is parameterized by the exponential of period times t. -/
def period : ℂ := 2 * (Real.pi : ℂ) * I

def expPath (a : ℂ) (t : ℝ) : ℂ := exp (a * (t : ℂ))

def scalar (a : ℂ) : ℝ → ℂ → ℂ := fun _ v => a * v

def eulerFactor (a : ℂ) (f : ℂ → ℂ) (q : ℂ) : ℂ :=
  euler f q - a * f q

theorem main :
    (∀ (n : ℕ) (α : ℝ → ℂ), Continuous α →
      ∀ (coeff : ℝ → Fin (n + 1) → ℂ)
        (x y : ℂ × (Fin (n + 1) → ℂ)),
        LiftedTransport α (fun v => v 0)
          (fun t v => α t • companion coeff t v) x y ↔
          ∃ v, Solves (fun t v => α t • companion coeff t v) v ∧
            v 0 = x.2 ∧ v 1 = y.2 ∧
            y.1 = x.1 + ∫ t in (0 : ℝ)..1, α t * v t 0) ∧
    (∀ x y : ℂ, Transport (scalar 0) x y ↔ Transport (scalar period) x y) ∧
    (∀ x y : ℂ × ℂ, LiftedTransport (fun _ => period) id (scalar 0) x y ↔
      y = (x.1 + period * x.2, x.2)) ∧
    (∀ x y : ℂ × ℂ, LiftedTransport (fun _ => period) id (scalar period) x y ↔ y = x) ∧
    (∃ x y : ℂ × ℂ, LiftedTransport (fun _ => period) id (scalar 0) x y ∧
      ¬ LiftedTransport (fun _ => period) id (scalar period) x y) := by
  sorry

end

end OMA.S_mo_78862
