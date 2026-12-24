import Mathlib

/-!
# A 74-bit lambda term nobody can normalise

Source: bbchallenge community, Busy Beaver for lambda calculus (BBλ),
https://wiki.bbchallenge.org/wiki/Busy_Beaver_for_lambda_calculus;
J. Tromp, Functional Bits: Lambda Calculus based Algorithmic Information Theory (2023).
Problem: https://lefttosolve.com/cs/p/lambda-74-bits
Credit: @nlhoahiep

In the untyped lambda calculus with de Bruijn indices starting at `1` (application associates to
the left), let `A = λ (1 1 1 1 (λ 1) 1 (λ 2))` and `B = λ λ λ (1 (3 2 2 2 2 2))`. Does the term
`A B` have a beta-normal form? It is expected to have none.

Conventions:
* Terms use de Bruijn indices; internally index `k` is stored as `var (k - 1)` (index `1` refers
  to the nearest enclosing `λ`), and `ix k` writes the source's index `k`.
* Beta reduction is the usual capture-avoiding one: `(λ t) u` reduces to `t` with the variable of
  the `λ` replaced by `u` (free indices of `u` lifted under binders, those of `t` above it
  lowered by one). One step may reduce any redex (full beta reduction); a term is normal when it
  contains no redex `(λ t) u`. A term has a normal form when some finite sequence of steps
  reaches a normal term (this does not depend on the strategy, by confluence).
* `main` states that `A B` has no beta-normal form. Its negation (a normal form exists) answers
  the question too.
-/

namespace OMA.S_lambda_74_bits

/-- Untyped lambda terms with (0-based, internal) de Bruijn indices. -/
inductive Term
  | var (k : ℕ)
  | lam (t : Term)
  | app (f a : Term)
  deriving DecidableEq

/-- The source's 1-based de Bruijn index `k`. -/
def ix (k : ℕ) : Term := .var (k - 1)

/-- Add `d` to every free index `≥ c`. -/
def lift (d : ℕ) : ℕ → Term → Term
  | c, .var k => if k < c then .var k else .var (k + d)
  | c, .lam t => .lam (lift d (c + 1) t)
  | c, .app f a => .app (lift d c f) (lift d c a)

/-- Replace index `c` by `u` (lifted by `c`) and lower the free indices above `c` by one. -/
def inst (u : Term) : ℕ → Term → Term
  | c, .var k => if k < c then .var k else if k = c then lift c 0 u else .var (k - 1)
  | c, .lam t => .lam (inst u (c + 1) t)
  | c, .app f a => .app (inst u c f) (inst u c a)

/-- One step of full beta reduction. -/
inductive Step : Term → Term → Prop
  | beta (t u : Term) : Step (.app (.lam t) u) (inst u 0 t)
  | appL {f f' : Term} (a : Term) : Step f f' → Step (.app f a) (.app f' a)
  | appR (f : Term) {a a' : Term} : Step a a' → Step (.app f a) (.app f a')
  | lam {t t' : Term} : Step t t' → Step (.lam t) (.lam t')

/-- No beta redex anywhere. -/
def Term.IsNormal : Term → Prop
  | .var _ => True
  | .lam t => t.IsNormal
  | .app (.lam _) _ => False
  | .app f a => f.IsNormal ∧ a.IsNormal

/-- `t` has a beta-normal form. -/
def HasNormalForm (t : Term) : Prop :=
  ∃ n, Relation.ReflTransGen Step t n ∧ n.IsNormal

/-- `A = λ (1 1 1 1 (λ 1) 1 (λ 2))`. -/
def A : Term :=
  .lam (.app (.app (.app (.app (.app (.app (ix 1) (ix 1)) (ix 1)) (ix 1)) (.lam (ix 1))) (ix 1))
    (.lam (ix 2)))

/-- `B = λ λ λ (1 (3 2 2 2 2 2))`. -/
def B : Term :=
  .lam (.lam (.lam (.app (ix 1)
    (.app (.app (.app (.app (.app (ix 3) (ix 2)) (ix 2)) (ix 2)) (ix 2)) (ix 2)))))

/-- The term `A B` has no beta-normal form. (A proof of the negation answers the question
too.) -/
theorem main : ¬ HasNormalForm (.app A B) := by
  sorry

end OMA.S_lambda_74_bits
