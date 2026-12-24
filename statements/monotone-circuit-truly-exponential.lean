import Mathlib

/-!
# Truly exponential monotone circuit lower bound 2^{Ω(n)} for an explicit function

Source: https://pmc.ncbi.nlm.nih.gov/articles/PMC9705498/
Reference: B. P. Cavalar, M. Kumar, and B. Rossman, "Monotone Circuit Lower Bounds from Robust
Sunflowers", Algorithmica 85, 2023 (and arXiv:2507.16105).
Credit: @sbkoth

Open problem: does there exist an explicit monotone Boolean function family
`fₙ : {0, 1}ⁿ → {0, 1}` (specifically, in `NP`) such that every fan-in-2 monotone circuit
(straight-line DAG of `AND`/`OR` gates, constants, and inputs, with no negations) computing
`fₙ` has at least `2^{cn}` gates for some constant `c > 0` and all sufficiently large `n`?

Conventions:
* Explicitness is modeled as membership in `NP` via Mathlib's
  `Turing.TM2ComputableInPolyTime` (with finite stack alphabets `∀ k, Finite (machine.tm.Γ k)`)
  verifying a polynomially bounded witness `w` paired with `List.ofFn x` via the
  self-delimiting encoding `encodePair`. (Every polynomial-time computable family is a special
  case ignoring `w`.)
* A `MonCircuit n` is a straight-line DAG represented as a list of fan-in-2 monotone gates
  (`const`, `input`, `and`, `or`), allowing arbitrary sharing of subcircuits; gate references
  index into preceding gates (out-of-range references evaluate to `false`). Circuit size is the
  gate count `C.length`.
* Monotonicity uses Mathlib's `Monotone` on `Fin n → Bool` (pointwise `false ≤ true`).
* `main` states the existence of such an explicit monotone family with a `2^{cn}` lower bound
  for all `n ≥ n₀`. (A proof of either `main` or its negation resolves the problem.)
-/

namespace OMA.S_monotone_circuit_truly_exponential

/-- Self-delimiting bit encoding of a pair `(x, w)` of Boolean strings. -/
def encodePair (x w : List Bool) : List Bool :=
  x.flatMap (fun b => [true, b]) ++ [false, false] ++ w

/-- `f : List Bool → Bool` is computable in deterministic polynomial time by a finite-alphabet
TM2 machine. -/
def PolyTimeBool (f : List Bool → Bool) : Prop :=
  ∃ machine : Turing.TM2ComputableInPolyTime
      (id : List Bool → List Bool) (fun b : Bool => [b]) f,
    ∀ k, Finite (machine.tm.Γ k)

/-- A family of Boolean functions `fₙ : {0, 1}ⁿ → {0, 1}` lies in `NP`. -/
def FamilyInNP (f : ∀ n : ℕ, (Fin n → Bool) → Bool) : Prop :=
  ∃ (V : List Bool → Bool) (p : Polynomial ℕ),
    PolyTimeBool V ∧
    ∀ (n : ℕ) (x : Fin n → Bool),
      f n x = true ↔
        ∃ w : List Bool, w.length ≤ p.eval n ∧ V (encodePair (List.ofFn x) w) = true

/-- A gate in a fan-in-2 monotone Boolean circuit on `n` inputs (no negations). -/
inductive MonGate (n : ℕ) : Type
  | const (val : Bool) : MonGate n
  | input (i : Fin n) : MonGate n
  | and (g₁ g₂ : ℕ) : MonGate n
  | or (g₁ g₂ : ℕ) : MonGate n

/-- A straight-line DAG monotone circuit represented as a list of gates. -/
abbrev MonCircuit (n : ℕ) : Type := List (MonGate n)

/-- Evaluate a single monotone gate on input `x` given preceding gate values `prev`. -/
def evalGate {n : ℕ} (x : Fin n → Bool) (prev : List Bool) : MonGate n → Bool
  | .const v => v
  | .input i => x i
  | .and g₁ g₂ => prev.getD g₁ false && prev.getD g₂ false
  | .or g₁ g₂ => prev.getD g₁ false || prev.getD g₂ false

/-- Evaluate all gates left-to-right. -/
def evalCircuitAux {n : ℕ} (x : Fin n → Bool) : List (MonGate n) → List Bool → List Bool
  | [], acc => acc
  | g :: rest, acc => evalCircuitAux x rest (acc ++ [evalGate x acc g])

/-- Output of monotone circuit `C` on input `x` (last gate's value, or `false` if empty). -/
def evalCircuit {n : ℕ} (C : MonCircuit n) (x : Fin n → Bool) : Bool :=
  (evalCircuitAux x C []).getLastD false

/-- Does there exist a monotone Boolean function family in `NP` such that every fan-in-2
monotone circuit computing `fₙ` has at least `2^{cn}` gates for some constant `c > 0` and
all sufficiently large `n`? (A proof of either this statement or its negation resolves the
problem.) -/
theorem main :
    ∃ f : ∀ n : ℕ, (Fin n → Bool) → Bool,
      FamilyInNP f ∧
      (∀ n : ℕ, Monotone (f n)) ∧
      ∃ c : ℝ, 0 < c ∧
        ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          ∀ C : MonCircuit n,
            (∀ x : Fin n → Bool, evalCircuit C x = f n x) →
            (2 : ℝ) ^ (c * (n : ℝ)) ≤ (C.length : ℝ) := by
  sorry

end OMA.S_monotone_circuit_truly_exponential
