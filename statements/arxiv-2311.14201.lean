import Mathlib

/-!
# Counterexample to the mesh-decay conjecture for the embedded controller

Source: https://arxiv.org/pdf/2311.14201v5#page=7
Scope: Remark 1.13 about the particular controller in Definition 1.11, using
Heun with embedded Euler exactly as in Definition 1.9. This counterexample has
nonzero additive Brownian noise and a smooth nonconstant bounded drift. The
statement is pathwise for all continuous drivers, so applies to Brownian paths.
Credit: @kent234535
-/

namespace OMA.S_arxiv_2311_14201

open MeasureTheory
noncomputable section

abbrev State := WithLp 2 (ℝ × ℝ)
abbrev Drift := State → State

def delta (W : ℝ → ℝ) (a b : ℝ) : ℝ := W b - W a

def sample (f : Drift) (σ : State) (W : ℝ → ℝ) (a b : ℝ) (y : State) : State :=
  (b - a) • f y + delta W a b • σ

def euler (f : Drift) (σ : State) (W : ℝ → ℝ) (a b : ℝ) (y : State) : State :=
  y + sample f σ W a b y

def heun (f : Drift) (σ : State) (W : ℝ → ℝ) (a b : ℝ) (y : State) : State :=
  y + (1 / 2 : ℝ) • (sample f σ W a b y + sample f σ W a b (euler f σ W a b y))

def accepts (f : Drift) (σ : State) (W : ℝ → ℝ) (C a b : ℝ) (y : State) : Prop :=
  ‖heun f σ W a b y - euler f σ W a b y‖ ≤ C * Real.sqrt (b - a)

/-- Successful runs of the midpoint controller. The output list consists of
the accepted right endpoints, ordered as in a depth-first traversal. -/
inductive Run (f : Drift) (σ : State) (W : ℝ → ℝ) (C : ℝ) :
    ℝ → ℝ → State → List ℝ → State → Prop
  | accept {a b : ℝ} {y : State} :
      a < b → accepts f σ W C a b y →
      Run f σ W C a b y [b] (heun f σ W a b y)
  | split {a b : ℝ} {y middle out : State} {left right : List ℝ} :
      a < b → ¬ accepts f σ W C a b y →
      Run f σ W C a ((a + b) / 2) y left middle →
      Run f σ W C ((a + b) / 2) b middle right out →
      Run f σ W C a b y (left ++ right) out

def mesh : ℝ → List ℝ → ℝ
  | _, [] => 0
  | a, b :: rest => max (b - a) (mesh b rest)

def endpoint : ℝ → List ℝ → ℝ
  | a, [] => a
  | _, b :: rest => endpoint b rest

/-- With a constant diffusion vector the tagged Stratonovich sums use the same
integrand at every evaluation point. -/
def constantSums (σ : State) (W : ℝ → ℝ) : ℝ → List ℝ → State
  | _, [] => 0
  | a, b :: rest => delta W a b • σ + constantSums σ W b rest

/-- Stratonovich integral equation for constant diffusion and zero initial state. -/
def Solves (f : Drift) (σ : State) (W : ℝ → ℝ) (y : ℝ → State) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    y t = (∫ s in 0..t, f (y s)) + delta W 0 t • σ

def Counterexample : Prop :=
  ∃ (f : Drift) (σ : State),
    ContDiff ℝ ⊤ f ∧ (∃ K : ℝ, ∀ y, ‖f y‖ ≤ K ∧ ‖fderiv ℝ f y‖ ≤ K) ∧
    σ ≠ 0 ∧ (∃ x y, f x ≠ f y) ∧
    (∀ W a ts, constantSums σ W a ts = delta W a (endpoint a ts) • σ) ∧
    ∀ W : ℝ → ℝ, Continuous W →
      ∃ y : ℝ → State, Continuous y ∧ Solves f σ W y ∧
        ∀ C > 0,
          Run f σ W C 0 1 0 [1] (euler f σ W 0 1 0) ∧
          (∀ ts z, Run f σ W C 0 1 0 ts z → mesh 0 ts = 1 ∧ ‖z - y 1‖ = 1)

theorem main : Counterexample := by
  sorry

end
end OMA.S_arxiv_2311_14201
