import Mathlib.Data.Nat.Lattice
import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# MathOverflow 421630: Minimal-step Frege proofs with two axiom lines

Reference: https://mathoverflow.net/questions/421630
Asked by Sprotte, May 2, 2022.

Fix Mendelson's three-axiom propositional Frege system `F` over negation and implication (as
specified in the linked post https://mathoverflow.net/questions/420510), whose axiom schemas are
* `B ⇒ (C ⇒ B)`,
* `(B ⇒ (C ⇒ D)) ⇒ ((B ⇒ C) ⇒ (B ⇒ D))`,
* `((¬C) ⇒ (¬B)) ⇒ (((¬C) ⇒ B) ⇒ C)`,
and whose sole deduction rule is modus ponens. Given a tautology `τ`, let `s(τ)` denote the minimal
number of steps needed to prove `τ` in `F`, and for a proof `π`, let `a(π)` denote the number of
axiom lines in `π` (with the remaining lines derived by modus ponens).

We formalize the final question of the post: is there a sequence of tautologies `{τ_n}` with
`s(τ_n) → ∞` such that each `τ_n` has a minimal-step proof `π_n` in `F` satisfying `a(π_n) = 2`?
-/

namespace OMA.S_mo_421630

/-- Propositional formulas over countably many variables `ℕ` with primitive connectives `¬` and
`⇒`. -/
inductive Formula : Type
  | var : ℕ → Formula
  | neg : Formula → Formula
  | imp : Formula → Formula → Formula

/-- Classical truth evaluation of a propositional formula under a valuation `v : ℕ → Bool`. -/
def Formula.eval (v : ℕ → Bool) : Formula → Bool
  | .var x => v x
  | .neg φ => !(φ.eval v)
  | .imp φ ψ => !(φ.eval v) || ψ.eval v

/-- A propositional formula is a tautology if it evaluates to `true` under every Boolean
valuation. -/
def IsTautology (φ : Formula) : Prop :=
  ∀ v : ℕ → Bool, φ.eval v = true

/-- Axiom instances of Mendelson's three-axiom propositional Frege system `F`. -/
inductive IsAxiom : Formula → Prop
  | ax1 (B C : Formula) : IsAxiom (.imp B (.imp C B))
  | ax2 (B C D : Formula) :
      IsAxiom (.imp (.imp B (.imp C D)) (.imp (.imp B C) (.imp B D)))
  | ax3 (B C : Formula) :
      IsAxiom (.imp (.imp (.neg C) (.neg B)) (.imp (.imp (.neg C) B) C))

/-- A line in a proof of `F`: either an axiom instance or a modus ponens inference referencing two
earlier line indices. -/
inductive ProofStep : Type
  | ax : Formula → ProofStep
  | mp : Formula → ℕ → ℕ → ProofStep

/-- The formula asserted on a proof line. -/
def ProofStep.formula : ProofStep → Formula
  | .ax φ => φ
  | .mp φ _ _ => φ

/-- Boolean predicate identifying axiom lines. -/
def ProofStep.isAxiom : ProofStep → Bool
  | .ax _ => true
  | .mp _ _ _ => false

/-- Validity of the `i`-th line of a proof `π` in `F`: an axiom line asserts an instance of
`IsAxiom`, and a modus ponens line `mp φ u v` derives `φ` from earlier lines `u, v < i` asserting
`ψ` and `ψ ⇒ φ`. -/
def IsValidStep (π : List ProofStep) (i : ℕ) : ProofStep → Prop
  | .ax φ => IsAxiom φ
  | .mp φ u v =>
      u < i ∧ v < i ∧
        ∃ s₁ s₂ : ProofStep,
          π[u]? = some s₁ ∧ π[v]? = some s₂ ∧ s₂.formula = .imp s₁.formula φ

/-- A finite list of lines `π` is a valid proof of `τ` in `F` if every line is valid and the last
line asserts `τ` (in particular, `π` is nonempty). -/
def IsValidProof (π : List ProofStep) (τ : Formula) : Prop :=
  (∀ (i : ℕ) (s : ProofStep), π[i]? = some s → IsValidStep π i s) ∧
    ∃ s : ProofStep, π.getLast? = some s ∧ s.formula = τ

/-- The minimal number of steps `s(τ)` needed to prove `τ` in `F`. -/
noncomputable def minSteps (τ : Formula) : ℕ :=
  sInf {k : ℕ | ∃ π : List ProofStep, IsValidProof π τ ∧ π.length = k}

/-- A proof `π` of `τ` in `F` is a minimal-step proof if it is valid and has length at most that of
every valid proof of `τ` in `F`. -/
def IsMinimalProof (π : List ProofStep) (τ : Formula) : Prop :=
  IsValidProof π τ ∧ ∀ π' : List ProofStep, IsValidProof π' τ → π.length ≤ π'.length

/-- The number `a(π)` of axiom lines in a proof `π`. -/
def axiomCount (π : List ProofStep) : ℕ :=
  π.countP ProofStep.isAxiom

/-- Does there exist a sequence of tautologies `{τ_n}` with `s(τ_n) → ∞` and `a(π_n) = 2` for some
minimal-step proof `π_n` of each `τ_n` in `F`? -/
theorem main :
    ∃ τ : ℕ → Formula,
      (∀ n : ℕ, IsTautology (τ n)) ∧
      Filter.Tendsto (fun n : ℕ => minSteps (τ n)) Filter.atTop Filter.atTop ∧
      ∀ n : ℕ, ∃ π : List ProofStep, IsMinimalProof π (τ n) ∧ axiomCount π = 2 := by
  sorry

end OMA.S_mo_421630
