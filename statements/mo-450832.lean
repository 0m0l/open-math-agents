import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Differentiation in the Green–Griffiths jet presentation

Source: https://mathoverflow.net/questions/450832

The statement treats the full Hasse–Schmidt algebra in the displayed local
presentation. The symbol dₙ is the coefficient of tⁿ, so an arc represents it
by the n-th derivative divided by n!. The coefficient of tⁿ after differentiating
is (n+1)dₙ₊₁; this also includes the derivative of degree-zero coefficients.
-/

open scoped PowerSeries
open PowerSeries

noncomputable section
namespace OMA.S_mo_450832

variable (A : Type*) [CommRing A]

abbrev P := MvPolynomial (ℕ × A) ℤ
def var (n : ℕ) (a : A) : P A := MvPolynomial.X (n,a)
inductive Rel : P A → Prop
  | add (n : ℕ) (a b : A) : Rel (var A n (a+b) - (var A n a + var A n b))
  | mul (n : ℕ) (a b : A) : Rel (var A n (a*b) -
      ∑ p ∈ Finset.antidiagonal n, var A p.1 a * var A p.2 b)
  | one (n : ℕ) : Rel (var A n 1 - if n = 0 then 1 else 0)

def I := Ideal.span (Set.ofPred (Rel A))
abbrev HS := P A ⧸ I A
def d (n : ℕ) (a : A) : HS A := Ideal.Quotient.mk (I A) (var A n a)

/-- The order-at-most-k, weight-m part of the Hasse–Schmidt presentation. -/
inductive JetPiece (k : ℕ) : ℕ → HS A → Prop
  | zero (m : ℕ) : JetPiece k m 0
  | scalar (z : ℤ) : JetPiece k 0 (z : HS A)
  | generator (n : ℕ) (a : A) (hn : n ≤ k) : JetPiece k n (d A n a)
  | add {m : ℕ} {x y : HS A} :
      JetPiece k m x → JetPiece k m y → JetPiece k m (x+y)
  | neg {m : ℕ} {x : HS A} : JetPiece k m x → JetPiece k m (-x)
  | mul {m l : ℕ} {x y : HS A} :
      JetPiece k m x → JetPiece k l y → JetPiece k (m+l) (x*y)

/-- The jet derivative descends to the presented algebra, extends the formal source
derivative on its divided jet symbols, and raises order and weight by one. -/
theorem main : ∃ D : HS A →+ HS A,
    (∀ x y : HS A, D (x*y) = x * D y + D x * y) ∧
    (∀ (n : ℕ) (a : A), D (d A n a) = d A (n+1) a * (n+1)) ∧
    (∀ (k m : ℕ) (x : HS A), JetPiece A k m x → JetPiece A (k+1) (m+1) (D x)) := by
  sorry

end OMA.S_mo_450832
