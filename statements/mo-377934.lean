import Mathlib

/-!
# The Cartan model versus the kernel of the square of the Cartan differential
Source: https://mathoverflow.net/questions/377934

Setting: a compact connected Lie group G with Lie algebra g (real, finite dimensional, with a
basis e_1,...,e_n), acting on a manifold M. The Cartan differential on
Omega(M) tensor S(g^*[-2]) squares to d_G^2 = sum_alpha u^alpha e_alpha, where e_alpha acts on
the polynomial generators u^beta through the coadjoint action and on forms by the Lie derivative.
The asker wonders whether the Cartan model (the G-invariants, the common kernel of the e_alpha)
coincides with ker(d_G^2).

We treat M = a point (a smooth manifold with trivial G-action), where Omega(M) = R and the
contractions i_alpha vanish, so everything lives on S(g^*) = MvPolynomial (Fin n) R in the
generators u^1..u^n.  The coadjoint action of e_alpha is the derivation `coadDer` with
(e_alpha . u^gamma)(e_beta) = - u^gamma([e_alpha, e_beta]), i.e.
e_alpha . u^gamma = - sum_beta c_{alpha beta}^gamma u^beta  (c = structure constants).

Claim (answer to: are they the same complex?):
(1) the operator u^alpha e_alpha is identically zero on S(g^*), so ker(d_G^2) is all of S(g^*), and
(2) the Cartan model (common kernel of all e_alpha, = Ad-invariant polynomials for connected G)
    equals the whole of S(g^*) if and only if g is abelian.
Hence for every nonabelian g the Cartan model is a proper subcomplex of ker(d_G^2).
-/

namespace OMA.S_mo_377934

open MvPolynomial

/-- Structure constants: the gamma-th coordinate of the bracket of the basis vectors. -/
noncomputable def sc {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin n) ℝ L) (α β γ : Fin n) : ℝ :=
  b.repr ⁅b α, b β⁆ γ

/-- The coadjoint action of the basis vector e_alpha on S(g^*) as a derivation:
`e_alpha . u^gamma = - sum_beta c_{alpha beta}^gamma u^beta`. -/
noncomputable def coadDer {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin n) ℝ L) (α : Fin n) :
    Derivation ℝ (MvPolynomial (Fin n) ℝ) (MvPolynomial (Fin n) ℝ) :=
  mkDerivation ℝ (fun γ => -∑ β, C (sc b α β γ) * X β)

theorem main : ∀ (n : ℕ) (L : Type) [LieRing L] [LieAlgebra ℝ L]
    (b : Module.Basis (Fin n) ℝ L),
    (∀ f : MvPolynomial (Fin n) ℝ, ∑ α, X α * coadDer b α f = 0) ∧
    ((∀ (f : MvPolynomial (Fin n) ℝ) (α : Fin n), coadDer b α f = 0) ↔
      ∀ x y : L, ⁅x, y⁆ = 0) := by
  sorry

end OMA.S_mo_377934
