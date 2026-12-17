import Mathlib.Logic.Relation
import Mathlib.Data.Nat.Basic

namespace OMA.S_mo_353514

/-- Untyped λ-calculus terms in 0-based de Bruijn index notation. -/
inductive Term : Type where
  | var : ℕ → Term
  | lam : Term → Term
  | app : Term → Term → Term

/-- Binary Lambda Calculus (BLC) bit-length encoding:
`00` for `lam` (2 bits), `01` for `app` (2 bits), and `1^{n+1} 0` for `var n` (`n + 2` bits). -/
def size : Term → ℕ
  | .var n => n + 2
  | .lam t => 2 + size t
  | .app t u => 2 + size t + size u

/-- `ClosedAt k t` holds when every free de Bruijn variable of `t` is `< k`. -/
def ClosedAt : ℕ → Term → Prop
  | k, .var n => n < k
  | k, .lam t => ClosedAt (k + 1) t
  | k, .app t u => ClosedAt k t ∧ ClosedAt k u

/-- Shift all free variables `≥ c` by `d`. -/
def shift (d c : ℕ) : Term → Term
  | .var n => if n < c then .var n else .var (n + d)
  | .lam t => .lam (shift d (c + 1) t)
  | .app t u => .app (shift d c t) (shift d c u)

/-- Capture-avoiding de Bruijn substitution `t[k := s]` (decrementing variables `> k`). -/
def subst (k : ℕ) (s : Term) : Term → Term
  | .var n =>
      if n < k then .var n
      else if n = k then s
      else .var (n - 1)
  | .lam t => .lam (subst (k + 1) (shift 1 0 s) t)
  | .app t u => .app (subst k s t) (subst k s u)

/-- Single-step β-reduction. -/
inductive Step : Term → Term → Prop where
  | beta (t s : Term) : Step (.app (.lam t) s) (subst 0 s t)
  | lam {t t' : Term} : Step t t' → Step (.lam t) (.lam t')
  | appL {t t' u : Term} : Step t t' → Step (.app t u) (.app t' u)
  | appR {t u u' : Term} : Step u u' → Step (.app t u) (.app t u')

/-- A term is in β-normal form if it admits no β-reduction step. -/
def IsNormal (t : Term) : Prop :=
  ∀ u : Term, ¬ Step t u

/-- The self-application non-terminating term `Ω = (λ x. x x) (λ x. x x)`. -/
def omegaTerm : Term :=
  .app (.lam (.app (.var 0) (.var 0))) (.lam (.app (.var 0) (.var 0)))

/--
Small Binary Lambda Calculus (BLC) terms and Busy Beaver values (MathOverflow 353514):
1. No closed BLC term has size `< 4` or size `= 5`.
2. The unique closed BLC terms of sizes `4`, `6`, and `7` are `λ 1` (`lam (var 0)`),
   `λ λ 1` (`lam (lam (var 0))`), and `λ λ 2` (`lam (lam (var 1))`), respectively, and all
   three are in β-normal form (giving `BB_λ(4) = 4`, `BB_λ(6) = 6`, `BB_λ(7) = 7`).
3. `Ω = (λ 1 1)(λ 1 1)` is a closed BLC term of size `18` that reduces only to itself and
   therefore has no β-normal form.
-/
theorem main :
    (∀ t : Term, ClosedAt 0 t → size t ≠ 0 ∧ size t ≠ 1 ∧ size t ≠ 2 ∧ size t ≠ 3 ∧ size t ≠ 5) ∧
    (∀ t : Term, ClosedAt 0 t ∧ size t = 4 ↔ t = .lam (.var 0)) ∧
    IsNormal (.lam (.var 0)) ∧
    (∀ t : Term, ClosedAt 0 t ∧ size t = 6 ↔ t = .lam (.lam (.var 0))) ∧
    IsNormal (.lam (.lam (.var 0))) ∧
    (∀ t : Term, ClosedAt 0 t ∧ size t = 7 ↔ t = .lam (.lam (.var 1))) ∧
    IsNormal (.lam (.lam (.var 1))) ∧
    (ClosedAt 0 omegaTerm ∧ size omegaTerm = 18 ∧
      (∀ u : Term, Relation.ReflTransGen Step omegaTerm u → u = omegaTerm) ∧
      ¬ ∃ u : Term, Relation.ReflTransGen Step omegaTerm u ∧ IsNormal u) := by
  sorry

end OMA.S_mo_353514
