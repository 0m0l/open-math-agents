import Mathlib

/-!
# Can chemical programs that always run out of fuel compute fast?

Source: D. Doty and B. Heckmann, Execution bounded chemical reaction networks,
https://arxiv.org/abs/2405.08649 (2024); https://www.cs.ucdavis.edu/~doty/papers/execution-bounded-crns-morn.pdf
Problem: https://lefttosolve.com/p/execution-bounded-crn-polylog-time
Credit: @nlhoahiep

Question, as the source states it: "can every semilinear predicate be stably decided by an
execution bounded network of reactions with at most two reactants in expected time O((log n)^c)
for some constant c, which may depend on the predicate?" (with the definitions of the problem page:
discrete CRNs, yes/no voters, stable decision from the start state `x` plus one leader molecule,
execution boundedness, and the standard stochastic kinetics with volume `n`).

Conventions:
* Species are `Fin s`; a state (configuration) is `c : Fin s → ℕ`. A reaction has a reactant vector
  and a product vector, with `1` or `2` reactant molecules in total ("at most two reactants"; a
  reaction with no reactant could fire forever, so execution boundedness excludes it anyway). It can
  fire in `c` when `reac ≤ c`, giving `c - reac + prod`.
* Inputs: `k` input species `inp : Fin k → Fin s` (distinct) and a leader species `ℓ`, distinct from
  the inputs. The start state for `x : Fin k → ℕ` has `x i` molecules of `inp i`, one leader, and
  nothing else. Its total count `n = ∑ x i + 1` is the volume.
* Voters: two disjoint sets of species, `yes` and `no`. A state answers `b` if it contains at least
  one voter and every voter present is a `b`-voter. It is output stable with answer `b` if every
  state reachable from it answers `b`. The network stably decides `φ` if from every start state
  every reachable state can reach an output-stable state with answer `φ x`.
* Execution bounded: from no start state is there an infinite sequence of reactions.
* Stochastic kinetics: in state `c` with volume `n`, a reaction with reactant vector `r` fires at
  rate `(∏ X, choose (c X) (r X)) / n ^ (|r| - 1)`: `c X` for `X → …`, `c X * c Y / n` for
  `X + Y → …` (`X ≠ Y`) and `c X (c X - 1) / (2 n)` for `X + X → …`, as on the problem page (rate
  constant `1`). The answer is stable at the first time the state is output stable with the
  correct answer. As the reachable states of an execution bounded network form a finite acyclic
  graph (König's lemma), the expected time `T c` until that moment is the unique solution of
  `T c = 0` if `c` is output stable with the correct answer and otherwise
  `T c = (1 + ∑ reactions ρ, rate ρ c * T (fire ρ c)) / ∑ ρ, rate ρ c` on the states reachable
  from the start (holding time `1 / total rate`, then a jump with probability `rate / total`).
  Hence "expected time at most `B`" is stated as: some `T` satisfies these equations on the
  reachable states and `T start ≤ B`.
* `O((log n) ^ c)`: there are constants `C` and `c` (depending on the predicate) with expected time
  at most `C * (log n) ^ c` for every input with `n ≥ 2`.
* Semilinear predicates are finite Boolean combinations of threshold conditions `a · x > b` and
  modular conditions `a · x ≡ b (mod m)`, `a` integer, `m ≥ 1` (`SemilinearFormula`).

`main` states the positive answer as the question asks it. (The authors conjecture the negative:
expected time at least proportional to `n` for every predicate that is not eventually constant.)
-/

namespace OMA.S_execution_bounded_crn_polylog_time

open BigOperators

/-- A Boolean combination of threshold and modular conditions on `x : Fin k → ℕ`. -/
inductive SemilinearFormula (k : ℕ)
  | threshold (a : Fin k → ℤ) (b : ℤ)
  | modular (a : Fin k → ℤ) (b : ℤ) (m : ℕ)
  | neg (f : SemilinearFormula k)
  | conj (f g : SemilinearFormula k)
  | disj (f g : SemilinearFormula k)

/-- The predicate defined by a semilinear formula. -/
def SemilinearFormula.eval {k : ℕ} : SemilinearFormula k → (Fin k → ℕ) → Prop
  | .threshold a b, x => b < ∑ i, a i * (x i : ℤ)
  | .modular a b m, x => 1 ≤ m ∧ (∑ i, a i * (x i : ℤ)) ≡ b [ZMOD m]
  | .neg f, x => ¬ f.eval x
  | .conj f g, x => f.eval x ∧ g.eval x
  | .disj f g, x => f.eval x ∨ g.eval x

/-- A reaction on the species `Fin s`: its reactant and product counts. -/
structure Reaction (s : ℕ) where
  reac : Fin s → ℕ
  prod : Fin s → ℕ

/-- A chemical reaction network with `k` inputs, a leader and yes/no voters. -/
structure CRN (s k : ℕ) where
  reactions : List (Reaction s)
  inp : Fin k → Fin s
  leader : Fin s
  yes : Finset (Fin s)
  no : Finset (Fin s)

variable {s k : ℕ}

/-- One reaction of the network fires from `c` and gives `d`. -/
def CRN.Step (N : CRN s k) (c d : Fin s → ℕ) : Prop :=
  ∃ ρ ∈ N.reactions, ρ.reac ≤ c ∧ d = c - ρ.reac + ρ.prod

/-- `d` is reachable from `c` by zero or more reactions. -/
def CRN.Reach (N : CRN s k) (c d : Fin s → ℕ) : Prop :=
  Relation.ReflTransGen N.Step c d

/-- The start state for the input `x`: `x i` copies of input species `i` and one leader. -/
def CRN.start (N : CRN s k) (x : Fin k → ℕ) : Fin s → ℕ :=
  fun X => (∑ i, if N.inp i = X then x i else 0) + if N.leader = X then 1 else 0

/-- The state `c` answers `b`: some voter is present and every voter present is a `b`-voter. -/
def CRN.Answers (N : CRN s k) (c : Fin s → ℕ) (b : Bool) : Prop :=
  (∃ X, 0 < c X ∧ (X ∈ N.yes ∨ X ∈ N.no)) ∧
    ∀ X, 0 < c X → (X ∈ N.yes ∨ X ∈ N.no) → X ∈ (if b then N.yes else N.no)

/-- `c` is output stable with answer `b`: every state reachable from it answers `b`. -/
def CRN.OutputStable (N : CRN s k) (c : Fin s → ℕ) (b : Bool) : Prop :=
  ∀ d, N.Reach c d → N.Answers c b ∧ N.Answers d b

/-- The network is well formed: reactions have one or two reactants, the input species are
distinct and differ from the leader, and no species is both a yes- and a no-voter. -/
def CRN.WellFormed (N : CRN s k) : Prop :=
  (∀ ρ ∈ N.reactions, 1 ≤ ∑ X, ρ.reac X ∧ ∑ X, ρ.reac X ≤ 2) ∧
    Function.Injective N.inp ∧ (∀ i, N.inp i ≠ N.leader) ∧ Disjoint N.yes N.no

/-- The network stably decides `φ`: from every start state, every reachable state can reach an
output-stable state with the answer `φ x`. -/
def CRN.StablyDecides (N : CRN s k) (φ : (Fin k → ℕ) → Prop) : Prop :=
  ∀ x c, N.Reach (N.start x) c →
    ∃ d, N.Reach c d ∧ ∃ b : Bool, (b = true ↔ φ x) ∧ N.OutputStable d b

/-- The network is execution bounded: no infinite sequence of reactions from any start state. -/
def CRN.ExecutionBounded (N : CRN s k) : Prop :=
  ∀ x, ¬ ∃ f : ℕ → (Fin s → ℕ), f 0 = N.start x ∧ ∀ m, N.Step (f m) (f (m + 1))

/-- The rate of the reaction `ρ` in the state `c` at volume `n` (zero if it cannot fire). -/
noncomputable def rate (n : ℕ) (ρ : Reaction s) (c : Fin s → ℕ) : ℝ :=
  (∏ X, ((c X).choose (ρ.reac X) : ℝ)) / (n : ℝ) ^ ((∑ X, ρ.reac X) - 1)

/-- `T` is the expected time until the answer `b` is stable, from every state reachable from
`c₀`, at volume `n`: it satisfies the first-step equations of the stochastic kinetics. -/
def CRN.IsExpectedTime (N : CRN s k) (n : ℕ) (c₀ : Fin s → ℕ) (b : Bool)
    (T : (Fin s → ℕ) → ℝ) : Prop :=
  ∀ c, N.Reach c₀ c →
    (N.OutputStable c b → T c = 0) ∧
    (¬ N.OutputStable c b →
      T c = (1 + (N.reactions.map fun ρ => rate n ρ c * T (c - ρ.reac + ρ.prod)).sum) /
        (N.reactions.map fun ρ => rate n ρ c).sum)

/-- Every semilinear predicate is stably decided by an execution bounded network with at most two
reactants per reaction in expected time `O((log n) ^ c)`. -/
theorem main :
    ∀ (k : ℕ) (f : SemilinearFormula k), ∃ (s : ℕ) (N : CRN s k) (C : ℝ) (e : ℕ),
      N.WellFormed ∧ N.ExecutionBounded ∧ N.StablyDecides f.eval ∧
      ∀ x : Fin k → ℕ, 2 ≤ ∑ i, x i + 1 →
        ∃ (b : Bool) (T : (Fin s → ℕ) → ℝ), (b = true ↔ f.eval x) ∧
          N.IsExpectedTime (∑ i, x i + 1) (N.start x) b T ∧
          T (N.start x) ≤ C * Real.log (∑ i, x i + 1 : ℕ) ^ e := by
  sorry

end OMA.S_execution_bounded_crn_polylog_time
