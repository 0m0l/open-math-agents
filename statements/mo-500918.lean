import Mathlib
/-! # Embedding plane quintics in the weighted plane
https://mathoverflow.net/questions/500918
-/
namespace OMA.S_mo_500918
open Polynomial
-- On z=1 the quintic is A(t)x² + t B(t)x + t² C(t), t=y/z.
-- The ordinary triple point has squarefree binary tangent cubic A;
-- distinct branch roots off infinity specify the general locus.
def plane {K : Type*} [Field K] (A B C : K[X]) (t x : K) :=
  A.eval t*x^2+t*B.eval t*x+t^2*C.eval t
-- Weight-six equation W² = k ∏ (H² + dᵢ U), weights (1,2,3).
def sext {K : Type*} [Field K] (k a b c H U W : K) :=
  W^2-k*(H^2+a*U)*(H^2+b*U)*(H^2+c*U)
def du {K : Type*} [Field K] (k a b c H U : K) :=
  -k*(a*(H^2+b*U)*(H^2+c*U)+b*(H^2+a*U)*(H^2+c*U)+c*(H^2+a*U)*(H^2+b*U))
-- c i j multiplies x^i y^j z^(5-i-j) in the full homogeneous equation.
def quint {K : Type*} [Field K] (c : ℕ → ℕ → K) (x y z : K) :=
  ∑ i ∈ Finset.range 6, ∑ j ∈ Finset.range (6-i), c i j*x^i*y^j*z^(5-i-j)
theorem main : ∀ (K : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    (d : ℕ → ℕ → K),
    (∀ i j, i+j ≤ 5 → (2 < i ∨ 3 < j ∨ i+j < 2) → d i j = 0) →
    let A : K[X] := ∑ j ∈ Finset.range 4, Polynomial.C (d 2 j)*X^j
    let B : K[X] := ∑ j ∈ Finset.range 3, Polynomial.C (d 1 (j+1))*X^j
    let C : K[X] := Polynomial.C (d 0 2)+Polynomial.C (d 0 3)*X
    let D := B^2-4*A*C
    -- Squarefree tangent cones at the three specified points (general chart).
    A.natDegree = 3 → Squarefree A →
    d 1 3^2-4*d 2 3*d 0 3 ≠ 0 → d 1 1^2-4*d 2 0*d 0 2 ≠ 0 →
    -- Open general-position conditions for the branch divisor of projection.
    D.natDegree = 4 → D.Separable →
    ∃ k r s p q : K, k ≠ 0 ∧ r ≠ s ∧ r ≠ p ∧ r ≠ q ∧ s ≠ p ∧ s ≠ q ∧ p ≠ q ∧
    (∀ t x, quint d x t 1 = plane A B C t x) ∧
    let a := r-s; let b := r-p; let c := r-q
    let u := fun t : K => 1/(t-r)
    let w := fun t x : K => (2*A.eval t*x/t+B.eval t)*(u t)^2
    let T := fun U : K => r+1/U
    let V := fun U W : K => T U*(W/U^2-B.eval (T U))/(2*A.eval (T U))
    (∀ t x, t ≠ 0 → t ≠ r → A.eval t ≠ 0 → plane A B C t x = 0 →
      sext k a b c 1 (u t) (w t x) = 0 ∧ T (u t) = t ∧ V (u t) (w t x) = x) ∧
    (∀ U W, U ≠ 0 → T U ≠ 0 → A.eval (T U) ≠ 0 → sext k a b c 1 U W = 0 →
      plane A B C (T U) (V U W) = 0 ∧ u (T U) = U ∧ w (T U) (V U W) = W) ∧
    (∀ H U W, (H ≠ 0 ∨ U ≠ 0 ∨ W ≠ 0) → sext k a b c H U W = 0 →
      W ≠ 0 ∨ du k a b c H U ≠ 0) := by sorry
end OMA.S_mo_500918
