import Mathlib.Init

/-!
MO 296894, explicit question (1) in the final paragraph: can the bound
2ℓ/3 for the degrees of a basis in the D = 4ℓ case be improved?

Use the usual binary degree form of a CM Hom lattice: in a basis its
coefficients are A = deg(f), C = deg(g), B = deg(f+g) - A - C.
In the nonprincipal primitive case of discriminant -4ℓ the answer is yes:
both basis vectors can be taken of degree at most (ℓ+1)/3. The theorem
constructs the change of basis from the unreduced form. It applies to all
positive definite primitive forms of this discriminant not representing 1.
It does not assert that this improved bound alone proves Lemma 2.
-/

namespace OMA.S_mo_296894

/-- Integral binary quadratic form `Q(x, y) = A x² + B x y + C y²`. -/
structure BinQuadForm where
  A : Int
  B : Int
  C : Int
  deriving DecidableEq

/-- Value `A x² + B x y + C y²`. -/
def BinQuadForm.eval (Q : BinQuadForm) (x y : Int) : Int :=
  Q.A * x * x + Q.B * x * y + Q.C * y * y

/-- Discriminant `Δ(Q) = B² - 4AC`. -/
def BinQuadForm.disc (Q : BinQuadForm) : Int :=
  Q.B * Q.B - 4 * Q.A * Q.C

/-- Positive definiteness (`A > 0` and `Δ(Q) < 0`). -/
def BinQuadForm.IsPosDef (Q : BinQuadForm) : Prop :=
  0 < Q.A ∧ Q.disc < 0

/-- Primitivity (`gcd(A, B, C) = 1`). -/
def BinQuadForm.IsPrimitive (Q : BinQuadForm) : Prop :=
  ∀ d : Int, d ∣ Q.A → d ∣ Q.B → d ∣ Q.C → d = 1 ∨ d = -1

/-- Gauss reduction condition (`|B| ≤ A ≤ C` with positive definiteness). -/
def BinQuadForm.IsReduced (Q : BinQuadForm) : Prop :=
  Q.IsPosDef ∧ -Q.A ≤ Q.B ∧ Q.B ≤ Q.A ∧ Q.A ≤ Q.C

/-- Representation of an integer `n` by `Q`. -/
def BinQuadForm.Represents (Q : BinQuadForm) (n : Int) : Prop :=
  ∃ x y : Int, Q.eval x y = n


theorem main : ∀ (l : Int), l % 4 = 3 → 0 < l → ∀ Q : BinQuadForm,
    Q.IsPosDef → Q.IsPrimitive → ¬ Q.Represents 1 → Q.disc = -4 * l →
    ∃ p q r s : Int, p * s - q * r = 1 ∧
      3 ≤ Q.eval p r ∧ Q.eval p r ≤ Q.eval q s ∧ 3 * Q.eval q s ≤ l + 1 := by
  sorry

end OMA.S_mo_296894
