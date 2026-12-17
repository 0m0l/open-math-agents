import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Fin.Tuple.Basic

/-!
# End extensions from bounded arithmetic to bounded arithmetic with Ω₁

Source: https://mathoverflow.net/questions/226580
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

The question asks whether every model of IΔ₀ has an end extension satisfying IΔ₀ + Ω₁.
We use the language of discrete ordered semirings and bounded induction with parameters.

The graph of partial exponentiation is specified by a bounded formula with the base
and successor equations valid in every IΔ₀ model. The bounded definition of exponentiation
satisfies these equations (Bennett and Paris–Dimitracopoulos). For a positive base, bounded
induction on the exponent below any given value bound shows that such graphs agree.
Ω₁ asserts totality of x raised to floor(log₂ y) for positive x and y, as in Buss,
"First-Order Proof Theory of Arithmetic", §1.2.7. Using the binary length instead gives an
equivalent totality axiom.
-/

namespace OMA.S_mo_226580

/-- Arithmetic terms with a finite context of variables. -/
inductive Term (n : ℕ) where
  | var (i : Fin n)
  | zero
  | one
  | add (s t : Term n)
  | mul (s t : Term n)

/-- Interpret an arithmetic term under an assignment. -/
def Term.eval {M : Type*} [CommSemiring M] {n : ℕ} (a : Fin n → M) : Term n → M
  | .var i => a i
  | .zero => 0
  | .one => 1
  | .add s t => s.eval a + t.eval a
  | .mul s t => s.eval a * t.eval a

/-- Bounded arithmetic formulas, using negation and bounded universal quantification. -/
inductive BoundedFormula : ℕ → Type where
  | eq {n : ℕ} (s t : Term n) : BoundedFormula n
  | le {n : ℕ} (s t : Term n) : BoundedFormula n
  | neg {n : ℕ} (p : BoundedFormula n) : BoundedFormula n
  | and {n : ℕ} (p q : BoundedFormula n) : BoundedFormula n
  | allLe {n : ℕ} (bound : Term n) (p : BoundedFormula (n + 1)) : BoundedFormula n

/-- The semantics of bounded formulas in a linearly ordered arithmetic structure. -/
def BoundedFormula.holds {M : Type*} [CommSemiring M] [LinearOrder M] :
    {n : ℕ} → BoundedFormula n → (Fin n → M) → Prop
  | _, .eq s t, a => s.eval a = t.eval a
  | _, .le s t, a => s.eval a ≤ t.eval a
  | _, .neg p, a => ¬p.holds a
  | _, .and p q, a => p.holds a ∧ q.holds a
  | _, .allLe bound p, a => ∀ x ≤ bound.eval a, p.holds (Fin.snoc a x)

/-- A discrete ordered semiring with the induction scheme for bounded formulas. -/
def IsIDeltaZero (M : Type*) [CommSemiring M] [LinearOrder M] : Prop :=
  (0 : M) < 1 ∧ (∀ x : M, 0 ≤ x) ∧
  (∀ x y : M, x < y ↔ ∃ z : M, x + z + 1 = y) ∧
    ∀ (n : ℕ) (p : BoundedFormula (n + 1)) (a : Fin n → M),
      p.holds (Fin.snoc a 0) →
      (∀ x : M, p.holds (Fin.snoc a x) → p.holds (Fin.snoc a (x + 1))) →
      ∀ x : M, p.holds (Fin.snoc a x)

/-- Interpret a formula of three variables as the graph of a binary partial function. -/
def Graph {M : Type*} [CommSemiring M] [LinearOrder M]
    (p : BoundedFormula 3) (x y z : M) : Prop :=
  p.holds (Fin.cons x (Fin.cons y (Fin.cons z Fin.elim0)))

universe u

/-- The same formula obeys the recursion for powers in all models of bounded induction. -/
def IsPowerFormula (p : BoundedFormula 3) : Prop :=
  ∀ (M : Type u) [CommSemiring M] [LinearOrder M], IsIDeltaZero M →
    (∀ x z : M, Graph p x 0 z ↔ z = 1) ∧
      ∀ x y z : M, Graph p x (y + 1) z ↔ ∃ w : M, Graph p x y w ∧ z = w * x

/-- The Ω₁ totality axiom, with the exponent computed using powers of two. -/
def HasOmegaOne (M : Type*) [CommSemiring M] [LinearOrder M]
    (p : BoundedFormula 3) : Prop :=
  ∀ x y : M, 0 < x → 0 < y →
    ∃ e b z : M, Graph p 2 e b ∧ b ≤ y ∧ y < 2 * b ∧ Graph p x e z

/-- An arithmetic embedding whose image is an initial segment of the larger order. -/
def HasEndEmbedding (M N : Type*) [CommSemiring M] [LinearOrder M]
    [CommSemiring N] [LinearOrder N] : Prop :=
  ∃ f : M →+* N, (∀ x y : M, f x < f y ↔ x < y) ∧
    ∀ (x : M) (y : N), y < f x → ∃ z : M, f z = y

theorem main :
    ∀ p : BoundedFormula 3, IsPowerFormula.{u} p →
      ∀ (M : Type u) [CommSemiring M] [LinearOrder M], IsIDeltaZero M →
        ∃ (N : Type u) (s : CommSemiring N) (o : LinearOrder N),
          @IsIDeltaZero N s o ∧ @HasOmegaOne N s o p ∧ @HasEndEmbedding M N _ _ s o := by
  sorry

end OMA.S_mo_226580
