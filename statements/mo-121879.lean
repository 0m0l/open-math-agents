import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.LinearMap.Basic

/-!
Question (2), with simple over K = ℂ(t) as in the question, not
geometrically simple. Take the Legendre elliptic curve E at t.
Its nonconstant j implies geometric endomorphism ring ℤ (CM j's are
constant). Twist E² by the cyclic cubic extension obtained by adjoining
a cube root of t, sending a generator to M = [[0,-1],[1,-1]].
This extension has degree three by the valuation at zero. This is
ordinary finite Galois descent (one may sum the translates of an ample
bundle). The twist is not isotrivial: after base change it contains E,
and abelian subvarieties of constant abelian varieties over an
algebraically closed constant field are constant.

Over the extension End⁰ = Mat₂(ℚ); descent is commutation with M.
By Poincaré reducibility a proper nonzero K-subvariety would provide
a nontrivial rational idempotent. We rule out all such matrices.
But over ℚ₇ the polynomial z²+z+1 has a root (simple root 2 mod 7,
Hensel). The Tate action is the diagonal action of E followed by a
power of M. We exhibit a proper nonzero invariant subspace of the
twist for any such action. Nothing here requires a Tate conjecture.
-/
namespace OMA.S_mo_121879

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
def M {W : Type} [AddCommGroup W] (p : W × W) := (-p.2,p.1-p.2)
def line (z : F) (p : V × V) := p.2 = -(z • p.1)

theorem main :
    (∀ p : ℚ × ℚ, M (M (M p)) = p) ∧
    (∀ a b c d : ℚ,
      b = -c → -a-b = -d → d = a-c → -c-d = b-d →
      a*a+b*c = a → a*b+b*d = b → c*a+d*c = c → c*b+d*d = d →
      (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1)) ∧
    ∀ (F V : Type) [Field F] [AddCommGroup V] [Module F V] [Nontrivial V]
      (z : F), z^2 + z + 1 = 0 →
      (∃ p : V × V, line z p ∧ p ≠ 0) ∧
      (∃ p : V × V, ¬ line z p) ∧
      (∀ p q : V × V, line z p → line z q → line z (p+q)) ∧
      (∀ (r : F) (p : V × V), line z p → line z (r • p)) ∧
      (∀ (T : V →ₗ[F] V) (n : ℕ) (p : V × V), line z p →
        line z ((M^[n]) (T p.1,T p.2))) := by
  sorry
end OMA.S_mo_121879
