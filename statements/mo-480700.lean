import Mathlib

/-!
# Ordering of norms and the Shapovalov form on highest weight modules

Source: https://mathoverflow.net/questions/480700

The adjoint representation of \(\mathfrak{sl}_3(\mathbb C)\) gives a strict
reversal for two comparable positive roots with equally normalized vectors.
For \(X=E_{12}\), \(Y=E_{13}\), and \(v=\operatorname{diag}(2,-3,1)\), the
squared action norms are \(25\) and \(1\), respectively.
For any fixed nonzero representatives of the same roots, a weight-zero vector
gives a strict reversal with both action norms positive.

The compact real form is the fixed locus of \(X \mapsto -X^*\). Its action is
skew-adjoint. The Hermitian adjoint on Lie generators is \(X \mapsto X^*\).
Conjugate-linearly reversing products extends it to the enveloping algebra:
the relation \(XY-YX-[X,Y]\) is sent to
\(Y^*X^*-X^*Y^*-[Y^*,X^*]\). The adjoint identity for generators then gives
the identity for all products and sums. The Lie span of the highest weight
vector is its cyclic enveloping-algebra submodule.
Pulling the Hermitian form back along the Verma module map gives the
contravariant form normalized by the unit highest weight vector \(E_{13}\).
-/

namespace OMA.S_mo_480700

noncomputable section

open Matrix
open LieAlgebra.SpecialLinear

abbrev Index := Fin 3
abbrev G := sl Index ℂ

def diagonal (H : G) : Prop :=
  ∀ i j : Index, i ≠ j → H.val i j = 0

def diagonalCartan : LieSubalgebra ℂ G where
  carrier := {H | diagonal H}
  zero_mem' := by
    intro i j _
    rfl
  add_mem' := by
    intro A B hA hB i j hij
    change A.val i j + B.val i j = 0
    rw [hA i j hij, hB i j hij, add_zero]
  smul_mem' := by
    intro a A hA i j hij
    change a * A.val i j = 0
    rw [hA i j hij, mul_zero]
  lie_mem' := by
    intro A B hA hB i j hij
    change (A.val * B.val - B.val * A.val) i j = 0
    rw [Matrix.sub_apply, sub_eq_zero, Matrix.mul_apply, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hik : i = k
    · subst k
      rw [hB i j hij, hA i j hij, mul_zero, mul_zero]
    · rw [hA i k hik, hB i k hik, zero_mul, zero_mul]

def matrixUnit (i j : Index) (h : i ≠ j) : G :=
  single i j h 1

def compactAdjoint (X : G) : G :=
  ⟨X.valᴴ, by
    change trace X.valᴴ = 0
    have h : trace X.val = 0 := X.property
    rw [trace_conjTranspose, h, star_zero]⟩

def compactConjugation (X : G) : G := -compactAdjoint X

def hermitian (V W : G) : ℂ := trace (V.val * W.valᴴ)

noncomputable def squaredNorm (V : G) : ℝ := (hermitian V V).re

abbrev PositiveRoot := {ij : Index × Index // ij.1 < ij.2}

/-- A positive root of type A2 is the sum of the simple roots along
the half-open interval from its first index to its second index. -/
def rootLe (α β : PositiveRoot) : Prop :=
  β.val.1 ≤ α.val.1 ∧ α.val.2 ≤ β.val.2

def rootValue (α : PositiveRoot) (H : G) : ℂ :=
  H.val α.val.1 α.val.1 - H.val α.val.2 α.val.2

def rootVector (α : PositiveRoot) (X : G) : Prop :=
  X ≠ 0 ∧ ∀ H : G, diagonal H → ⁅H, X⁆ = rootValue α H • X

def highestWeight (v : G) : Prop :=
  v ≠ 0 ∧
  LieSubmodule.lieSpan ℂ G ({v} : Set G) = ⊤ ∧
  (∀ i j : Index, ∀ h : i < j, ⁅matrixUnit i j h.ne, v⁆ = 0) ∧
  (∀ H : G, diagonal H → ⁅H, v⁆ = (H.val 0 0 - H.val 2 2) • v)

def reversesOrder (X Y v : G) : Prop :=
  diagonal v ∧ 0 < squaredNorm ⁅Y, v⁆ ∧ squaredNorm ⁅Y, v⁆ < squaredNorm ⁅X, v⁆

theorem main :
    LieAlgebra.IsSimple ℂ G ∧
    diagonalCartan.IsCartanSubalgebra ∧
    Function.Involutive compactConjugation ∧
    (∀ X Y : G, compactConjugation (X + Y) = compactConjugation X + compactConjugation Y) ∧
    (∀ (a : ℂ) (X : G), compactConjugation (a • X) = star a • compactConjugation X) ∧
    (∀ X Y : G, compactConjugation ⁅X, Y⁆ = ⁅compactConjugation X, compactConjugation Y⁆) ∧
    (∀ (a : ℂ) (U V W : G),
      hermitian (a • U + V) W = a * hermitian U W + hermitian V W) ∧
    (∀ V W : G, star (hermitian V W) = hermitian W V) ∧
    (∀ V : G, V ≠ 0 → 0 < squaredNorm V) ∧
    (∀ X V W : G, hermitian ⁅X, V⁆ W = hermitian V ⁅compactAdjoint X, W⁆) ∧
    (∀ X V W : G, compactConjugation X = X → hermitian ⁅X, V⁆ W = -hermitian V ⁅X, W⁆) ∧
    (∃ v : G, highestWeight v) ∧
    ∃ (α β : PositiveRoot) (X Y v : G),
      rootLe α β ∧ ¬ rootLe β α ∧ rootVector α X ∧ rootVector β Y ∧
      (∃ (γ : PositiveRoot) (Z : G), rootVector γ Z ∧
        ∀ H : G, rootValue β H = rootValue α H + rootValue γ H) ∧
      squaredNorm X = 1 ∧ squaredNorm Y = 1 ∧ reversesOrder X Y v ∧
      (∀ X' Y' : G, rootVector α X' → rootVector β Y' → ∃ v' : G, reversesOrder X' Y' v') := by
  sorry

end

end OMA.S_mo_480700
