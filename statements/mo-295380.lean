import Mathlib.Computability.Partrec
import Mathlib.Logic.Relation

/-!
# Strongly normalizing representations of total computable functions

The terms belong to the pure untyped lambda calculus. A representation of
a computable function must evaluate to the ordinary Church numeral for
its value on every input. Every beta-reduction sequence from the applied
term must terminate.

Source: https://mathoverflow.net/questions/295380
The discussion at https://mathoverflow.net/a/515896 points to Barendregt's
results on the lambda-I calculus, including the choice of a numeral for zero.
Formalized by Codex for Alienchisel.
-/

namespace OMA.S_mo_295380

/-- Untyped terms with de Bruijn indices. Index zero denotes the nearest binder. -/
inductive Term where
  | var : ℕ → Term
  | app : Term → Term → Term
  | lam : Term → Term

namespace Term

/-- Increase indices at or above the cutoff. Each binder raises the cutoff. -/
def shift (amount cutoff : ℕ) : Term → Term
  | var i => var (if cutoff ≤ i then i + amount else i)
  | app f a => app (shift amount cutoff f) (shift amount cutoff a)
  | lam body => lam (shift amount (cutoff + 1) body)

/-- Substitute for a binder and remove its slot. Lifting the replacement
through enclosing binders prevents capture of its free variables. -/
def substitute (index : ℕ) (replacement : Term) : Term → Term
  | var i =>
      if i < index then var i
      else if i = index then shift index 0 replacement
      else var (i - 1)
  | app f a => app (substitute index replacement f) (substitute index replacement a)
  | lam body => lam (substitute (index + 1) replacement body)

end Term

/-- One beta contraction anywhere in a term. -/
inductive BetaStep : Term → Term → Prop where
  | contract (body argument : Term) :
      BetaStep (.app (.lam body) argument) (Term.substitute 0 argument body)
  | appFunction {f f' argument : Term} :
      BetaStep f f' → BetaStep (.app f argument) (.app f' argument)
  | appArgument {f a a' : Term} :
      BetaStep a a' → BetaStep (.app f a) (.app f a')
  | abstraction {body body' : Term} :
      BetaStep body body' → BetaStep (.lam body) (.lam body')

/-- The body sⁿ(z), using index one for s and index zero for z. -/
def numeralBody : ℕ → Term
  | 0 => .var 0
  | n + 1 => .app (.var 1) (numeralBody n)

/-- The ordinary Church numeral λs z. sⁿ(z). -/
def churchNumeral (n : ℕ) : Term :=
  .lam (.lam (numeralBody n))

/-- Accessibility in the reverse of beta reduction. -/
def StronglyNormalizable (term : Term) : Prop :=
  Acc (fun next current => BetaStep current next) term

theorem main :
    ∀ f : ℕ → ℕ, Computable f →
      ∃ program : Term, ∀ n : ℕ,
        let application := Term.app program (churchNumeral n)
        StronglyNormalizable application ∧
          Relation.ReflTransGen BetaStep application (churchNumeral (f n)) := by
  sorry

end OMA.S_mo_295380
