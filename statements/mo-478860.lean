import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Vector bundle Sobolev embedding from the scalar estimates
Source: https://mathoverflow.net/questions/478860
Use the scalar first-order inequalities as in Aubin and Hebey cited there.

For integer k = l+m with 2m > n, apply the scalar estimate successively
to the lengths of the covariant derivatives. Write r for reciprocal p
(0 means infinity). S is the scalar class of compactly supported Lipschitz
functions, N its Lᵖ norm and dN the Lᵖ norm of the weak differential.
Use the subcritical scalar theorem including the supercritical-to-sup
case. The only differential input about the bundle is Kato's inequality
for a metric connection, applied also to the induced tensor bundles:
|d|v|| ≤ |∇v|, by differentiating the regularized length and passing to
the limit. No uniform connection coefficient estimates are needed.

E is the smooth compactly supported core normed by the covariant H^k
norm, X its completion, Y bounded C^l sections with the max of the
covariant sup norms. mag i u = |∇^i u|. The maps U,V test by compactly
supported smooth dual sections and agree on the core. Separation on X
uses its usual realization by weak covariant derivatives (closability
by integration by parts). We extend the actual inclusion and prove
injectivity. This concerns the completion definition in the question.
-/

namespace OMA.S_mo_478860

theorem main : ∀ {E X Y S ι : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (n l m : ℕ) (N dN : ℝ → S → ℝ) (mag : ℕ → E → S)
    (e : E →L[ℝ] X) (j : E →ₗ[ℝ] Y) (U : ι → X →L[ℝ] ℝ) (V : ι → Y →L[ℝ] ℝ),
    n < 2 * m →
    (∀ r q : ℝ, 0 ≤ q → q < r → r ≤ 1/2 → (r-q)*n < 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ v, N q v ≤ C * (N r v + dN r v)) →
    (∀ r, 0 ≤ r → r ≤ (1/2 : ℝ) → ∀ i u, dN r (mag i u) ≤ N r (mag (i+1) u)) →
    (∀ i ≤ l+m, ∀ u, N (1/2) (mag i u) ≤ ‖u‖) →
    (∀ u b, (∀ i ≤ l, N 0 (mag i u) ≤ b) → ‖j u‖ ≤ b) →
    DenseRange e → Isometry e →
    (∀ i u, U i (e u) = V i (j u)) → (∀ x, (∀ i, U i x = 0) → x = 0) →
    ∃ J : X →L[ℝ] Y, Function.Injective J ∧ ∀ u, J (e u) = j u := by
  sorry

end OMA.S_mo_478860
