import Mathlib.Logic.Equiv.Defs

/-!
# The λI-Calculus (Well-Formed Formulas) vs the λK-Calculus (Properly Formed Formulas)
Source: https://mathoverflow.net/questions/90934/difference-between-lambda-calculus-with-well-formed-formulas-vs-properly-formed
Formalization of Kleene's distinction between well-formed formulas (the λI-calculus, where every
bound variable occurs free in its body) and properly formed formulas (the λK-calculus, allowing
vacuous abstractions), answering MathOverflow #90934:
1. **Strict Separation (Concrete Witnesses)**: `I := λx. x` and all shifted Church numerals
   `posChurch n := λf. λx. f^{n+1} x` are λI-terms, whereas `K := λx. λy. x` and the standard
   Church zero `churchZero := λf. λx. x` are λK-terms that fail the λI condition.
2. **Conservation & Non-Erasure in λI vs Erasure in λK**: The λI-fragment is closed under
   β-reduction, and no λI-redex `(λx. t) s` can erase a non-strongly-normalizing argument `s`
   (`¬ SN s → ¬ SN (subst 0 s t)`). In contrast, the λK-term `K x Ω` is weakly normalizing
   (reduces to the normal form `x`) yet not strongly normalizing.
3. **Arithmetic Definability in λI Without Erasure**: Using shifted Church numerals `posChurch n`,
   even constant functions (which naively require `K`) are λI-definable via Rosser's non-erasing
   encoding `constI c := λn. n I (posChurch c)`, alongside explicit λI-terms `succI` and `addI`.
-/

namespace OMA.S_mo_90934
/-- Untyped λ-calculus terms (Kleene's properly formed formulas / λK-terms) in de Bruijn form. -/
inductive Term : Type where
  | var : Nat → Term
  | app : Term → Term → Term
  | lam : Term → Term
  deriving DecidableEq
/-- Checks whether de Bruijn index `k` occurs free in a term. -/
def hasFree (k : Nat) : Term → Bool
  | .var n => n == k
  | .app t u => hasFree k t || hasFree k u
  | .lam t => hasFree (k + 1) t
/-- Kleene's well-formed formulas (λI-terms): every abstraction binds a variable occurring free. -/
def IsLambdaI : Term → Prop
  | .var _ => True
  | .app t u => IsLambdaI t ∧ IsLambdaI u
  | .lam t => hasFree 0 t = true ∧ IsLambdaI t
/-- De Bruijn lifting `shift d c t` increments free variables `≥ c` by `d`. -/
def shift (d c : Nat) : Term → Term
  | .var n => if n < c then .var n else .var (n + d)
  | .app t u => .app (shift d c t) (shift d c u)
  | .lam t => .lam (shift d (c + 1) t)
/-- De Bruijn β-substitution `subst j s t` replaces index `j` by `s` and lowers indices `> j`. -/
def subst (j : Nat) (s : Term) : Term → Term
  | .var n => if n = j then s else if j < n then .var (n - 1) else .var n
  | .app t u => .app (subst j s t) (subst j s u)
  | .lam t => .lam (subst (j + 1) (shift 1 0 s) t)
/-- Single-step β-reduction. -/
inductive BetaStep : Term → Term → Prop where
  | beta (t s : Term) : BetaStep (.app (.lam t) s) (subst 0 s t)
  | appL {t t' u : Term} : BetaStep t t' → BetaStep (.app t u) (.app t' u)
  | appR {t u u' : Term} : BetaStep u u' → BetaStep (.app t u) (.app t u')
  | lam {t t' : Term} : BetaStep t t' → BetaStep (.lam t) (.lam t')
/-- Multi-step β-reduction (reflexive-transitive closure of `BetaStep`). -/
inductive BetaStar : Term → Term → Prop where
  | refl (t : Term) : BetaStar t t
  | step {t u v : Term} : BetaStep t u → BetaStar u v → BetaStar t v
/-- A term is in β-normal form if no β-reduction step applies to it. -/
def IsNF (t : Term) : Prop := ∀ u, ¬ BetaStep t u
/-- Weak normalization: `t` β-reduces to some β-normal form. -/
def WN (t : Term) : Prop := ∃ u, BetaStar t u ∧ IsNF u
/-- Strong normalization: every β-reduction sequence from `t` terminates. -/
inductive SN : Term → Prop where
  | intro {t : Term} : (∀ u, BetaStep t u → SN u) → SN t
/-- Standard combinators and diverging term `Ω := (λx. x x)(λx. x x)`. -/
def I_term : Term := .lam (.var 0)
def K_term : Term := .lam (.lam (.var 1))
def churchZero : Term := .lam (.lam (.var 0))
def omega : Term := .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))
def erasingTerm : Term := .app (.app K_term (.var 0)) omega
/-- Iterated application `f^{n+1} x`. -/
def iterApp : Nat → Term → Term → Term
  | 0, f, x => .app f x
  | n + 1, f, x => .app f (iterApp n f x)
/-- Shifted Church numeral `posChurch n := λf. λx. f^{n+1} x` (always a λI-term). -/
def posChurch (n : Nat) : Term := .lam (.lam (iterApp n (.var 1) (.var 0)))
/-- Non-erasing λI constant function `λn. n I (posChurch c)`, successor, and addition. -/
def constI (c : Nat) : Term := .lam (.app (.app (.var 0) I_term) (posChurch c))
def succI : Term := .lam (.lam (.lam (.app (.var 1) (.app (.app (.var 2) (.var 1)) (.var 0)))))
def addI : Term :=
  .lam (.lam (.lam (.lam (.app (.app (.var 3) (.var 1)) (.app (.app (.var 2) (.var 1)) (.var 0))))))

theorem main :
    (IsLambdaI I_term ∧ ¬ IsLambdaI K_term ∧ ¬ IsLambdaI churchZero ∧
      ∀ n, IsLambdaI (posChurch n)) ∧
    (∀ t u, IsLambdaI t → BetaStar t u → IsLambdaI u) ∧
    ((∀ t s, IsLambdaI (.lam t) → ¬ SN s → ¬ SN (subst 0 s t)) ∧
      (WN erasingTerm ∧ ¬ SN erasingTerm)) ∧
    ((∀ c, IsLambdaI (constI c)) ∧
      (∀ c n, BetaStar (.app (constI c) (posChurch n)) (posChurch c)) ∧
      IsLambdaI succI ∧
      (∀ n, BetaStar (.app succI (posChurch n)) (posChurch (n + 1))) ∧
      IsLambdaI addI ∧
      (∀ m n, BetaStar (.app (.app addI (posChurch m)) (posChurch n)) (posChurch (m + n + 1)))) := by
  sorry

end OMA.S_mo_90934
