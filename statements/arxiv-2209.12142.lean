import Mathlib

/-!
# The strategy equivalence partition criterion for game controllability

Junhao Guo, Zhijian Ji, and Yungang Liu,
*The topology in the game controllability of multiagent systems*,
https://arxiv.org/abs/2209.12142, Section IV, conjectured converse of Theorem 2.

The regulator is vertex zero. As in the topology analysis of Section IV,
the drift is the identity, the regulator is a neighbor of every agent,
and the agent input columns are the closed-neighborhood indicators.
The own-control weights are set to one as in the strategy matrix calculation.
-/

namespace OMA.S_arxiv_2209_12142

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Operator

abbrev Vertex (n : ℕ) := Fin (n + 1)
abbrev State (n : ℕ) := Vertex n → ℝ
abbrev AugmentedIndex (n : ℕ) := Vertex n × Vertex n

structure Game (n : ℕ) where
  graph : SimpleGraph (Vertex n)
  regulatorAdjacent : ∀ i : Fin n, graph.Adj 0 i.succ
  input : State n
  running : Fin n → Matrix (Vertex n) (Vertex n) ℝ
  terminal : Fin n → Matrix (Fin n) (Fin n) ℝ
  runningSymm : ∀ i, (running i).IsSymm
  terminalSymm : ∀ i, (terminal i).IsSymm
  horizon : ℝ
  horizonPos : 0 < horizon

noncomputable def Game.agentInput {n : ℕ} (g : Game n) (i : Fin n) (v : Vertex n) : ℝ :=
  by
    classical
    exact if i.succ = v ∨ g.graph.Adj i.succ v then 1 else 0

noncomputable def Game.strategy {n : ℕ} (g : Game n) :
    Matrix (Vertex n) (Vertex n) ℝ :=
  fun v w => ∑ i : Fin n, g.agentInput i v * g.agentInput i w

def Game.terminalExtended {n : ℕ} (g : Game n) (i : Fin n) :
    Matrix (Vertex n) (Vertex n) ℝ :=
  fun v w => Fin.cases 0 (fun j => Fin.cases 0 (g.terminal i j) w) v

noncomputable def Game.augmented {n : ℕ} (g : Game n) :
    Matrix (AugmentedIndex n) (AugmentedIndex n) ℝ :=
  fun v w =>
    Fin.cases
      (Fin.cases ((1 : Matrix (Vertex n) (Vertex n) ℝ) v.2 w.2)
        (fun i => g.agentInput i v.2 * g.agentInput i w.2) w.1)
      (fun i => Fin.cases (g.running i v.2 w.2)
        (fun j => if i = j then -(1 : Matrix (Vertex n) (Vertex n) ℝ) v.2 w.2 else 0)
        w.1)
      v.1

noncomputable def Game.boundary {n : ℕ} (g : Game n) :
    Matrix (Vertex n) (Fin n) ℝ :=
  fun v j => (NormedSpace.exp ((-g.horizon) • g.augmented) *
    (Matrix.of fun (k : AugmentedIndex n) (p : Fin n) =>
      (Fin.cases ((1 : Matrix (Vertex n) (Vertex n) ℝ) k.2 p.succ)
        (fun i => -g.terminalExtended i k.2 p.succ) k.1 : ℝ))) (0, v) j

noncomputable def Game.obstruction {n : ℕ} (g : Game n) : Prop := by
  classical
  exact ∃ p : Setoid (Vertex n),
    (∀ v w, p.r v w → ∀ q : Quotient p,
      (∑ j, if Quotient.mk p j = q then g.strategy v j else 0) =
      ∑ j, if Quotient.mk p j = q then g.strategy w j else 0) ∧
    ∃ v w, v ≠ w ∧ p.r v w ∧ g.boundary v = g.boundary w

def Game.dynamics {n : ℕ} (g : Game n) (u : ℝ → ℝ)
    (a : ℝ → Fin n → ℝ) (x : ℝ → State n) : Prop :=
  ∀ t ∈ Icc 0 g.horizon, ∀ v,
    HasDerivWithinAt (fun s => x s v)
      (x t v + (∑ i : Fin n, g.agentInput i v * a t i) + g.input v * u t)
      (Icc 0 g.horizon) t

noncomputable def Game.cost {n : ℕ} (g : Game n) (i : Fin n)
    (a : ℝ → Fin n → ℝ) (x : ℝ → State n) : ℝ :=
  ((∫ t in 0..g.horizon, x t ⬝ᵥ (g.running i *ᵥ x t) + (a t i)^2) +
    x g.horizon ⬝ᵥ (g.terminalExtended i *ᵥ x g.horizon)) / 2

def Game.nash {n : ℕ} (g : Game n) (u : ℝ → ℝ)
    (a : ℝ → Fin n → ℝ) (x : ℝ → State n) : Prop :=
  (∀ i, ContinuousOn (fun t => a t i) (Icc 0 g.horizon)) ∧ g.dynamics u a x ∧
  ∀ (i : Fin n) (b : ℝ → Fin n → ℝ) (y : ℝ → State n),
    (∀ j, ContinuousOn (fun t => b t j) (Icc 0 g.horizon)) →
    (∀ t j, j ≠ i → b t j = a t j) → y 0 = x 0 → g.dynamics u b y →
    g.cost i a x ≤ g.cost i b y

def Game.riccati {n : ℕ} (g : Game n) : Prop :=
  ∀ i : Fin n, ∃ K : ℝ → Matrix (Vertex n) (Vertex n) ℝ,
    K g.horizon = g.terminalExtended i ∧
    ∀ t ∈ Icc 0 g.horizon, (K t).IsSymm ∧ ∀ v w,
      HasDerivWithinAt (fun s => K s v w)
        ((-(K t) - K t + K t * Matrix.vecMulVec (g.agentInput i) (g.agentInput i) *
          K t - g.running i) v w)
        (Icc 0 g.horizon) t

def Game.assumptionOne {n : ℕ} (g : Game n) : Prop :=
  g.riccati ∧ ∀ (initial : State n) (u : ℝ → ℝ),
    ContinuousOn u (Icc 0 g.horizon) →
    ∃ (a : ℝ → Fin n → ℝ) (x : ℝ → State n), x 0 = initial ∧ g.nash u a x

def Game.controllable {n : ℕ} (g : Game n) : Prop :=
  ∀ initial target : State n, ∃ (u : ℝ → ℝ) (a : ℝ → Fin n → ℝ) (x : ℝ → State n),
    ContinuousOn u (Icc 0 g.horizon) ∧ x 0 = initial ∧ x g.horizon = target ∧ g.nash u a x

/-- The converse conjectured in Section IV: uncontrollability implies the
strategy partition obstruction of Theorem 2. -/
theorem main : ∀ (n : ℕ) (g : Game n), g.assumptionOne →
    ¬ g.controllable → g.obstruction := by
  sorry

end OMA.S_arxiv_2209_12142
