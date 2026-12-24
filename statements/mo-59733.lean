import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
Source: https://mathoverflow.net/questions/59733
Credit: @Kay0k1

Normal Chern number obstruction for closed symplectic four-manifolds
with numerically trivial first Chern class. Write h for the integral
hyperplane restriction, d for its square, e for the Euler number, a
for c1(TM) paired with h, b for c1(TM) paired with c1(normal), and
u,v for c1(normal) paired with h and c2(normal) evaluated on M.
We take the evaluated Whitney identities and self-intersection formula
as input. In CP3 the normal line has c1 = d h and c2 = 0; in CP4 its
top Chern number is d². The ambient Chern coefficients are those of
(1+h)^(N+1).

For a = b = 0 and nonnegative e divisible by 12 we classify all
numerically possible (d,e). In particular a symplectically parallelizable
four-manifold such as Kodaira-Thurston cannot occur in CP3, and in CP4
it must have degree 10, ruling out every nontrivially scaled integral
class. This is a necessary numerical test, not existence or a proof
of the geometric Chern identities.
-/

namespace OMA.S_mo_59733

def NormalData (N d e a b u v : ℤ) : Prop :=
  a + u = (N + 1) * d ∧
  2 * (e + b + v) = (N + 1) * N * d ∧
  ((N = 3 ∧ u = d ^ 2 ∧ v = 0) ∨ (N = 4 ∧ v = d ^ 2))

theorem main :
    ∀ N d e : ℤ, 0 < d → 0 ≤ e → 12 ∣ e →
      ((∃ u v, NormalData N d e 0 0 u v) ↔
        (N = 3 ∧ d = 4 ∧ e = 24) ∨
        (N = 4 ∧ ((d = 4 ∧ e = 24) ∨ (d = 6 ∧ e = 24) ∨ (d = 10 ∧ e = 0)))) ∧
      (∀ u v, NormalData N d e 0 0 u v → e = 0 →
        ∀ k m : ℤ, 0 < k → d = k ^ 2 * m → k = 1) := by
  sorry

end OMA.S_mo_59733
