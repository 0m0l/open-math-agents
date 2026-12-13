import Mathlib

/-!
# Equivariant sheaves for a C^*-action versus sheaves on the quotient (counterexample to an equivalence)
Source: https://mathoverflow.net/questions/508133

Kollar (Quotient spaces modulo algebraic groups, 3.12 and 3.14.5) is read as saying that, for a reductive group `G`
acting properly with finite stabilizers, freely at a general point, on an affine variety `X` with affine quotient `Y`,
taking `G`-invariant sections is an equivalence from `G`-equivariant coherent sheaves on `X` to coherent sheaves on `Y`.
The asker (who needs `G = C^*`) fears that extra stacky structure on `Y` is needed.

We confirm the fear with an explicit example. Take `G = C^*` acting on `X = Spec A`, `A = C[x^{+-1}, y]`, by
`t.(x, y) = (t^2 x, t y)`: proper, stabilizers trivial where `y != 0` and `mu_2` along `y = 0`, free at a general point,
quotient `Y = Spec A_0 = Spec C[y^2/x]`, an affine line.  A `C^*`-equivariant quasi-coherent sheaf on `Spec A` is the same
as a `Z`-graded `A`-module (`A` is graded by the weight `2i + j` of `x^i y^j`), and the sheaf of invariant sections is the
degree-0 part, an `A_0`-module.  Let `A(m)` be the free equivariant line bundle of rank 1 whose degree-`e` part is `A_{e+m}`
(these are reflexive).  Its invariants are `A_m`.

Claim, for every integer `m`:
* the invariants `A_m` are isomorphic to `A_0` as `A_0`-modules (an additive bijection `gr 0 -> gr m` commuting with
  multiplication by `A_0`), so the functor sends `A(m)` to a free module of rank 1 for every `m`;
* but `A` and `A(m)` are isomorphic as graded `A`-modules (an `A`-linear automorphism `phi` of `A` with
  `a in A_e <-> phi a in A_{e+m}`) if and only if `m` is even.

So `A(0)` and `A(1)` are non-isomorphic equivariant reflexive sheaves with isomorphic invariants: the invariants functor is
not an equivalence, and the stabilizer characters (stacky structure along `y = 0`) are lost.
-/

namespace OMA.S_mo_508133

/-- The coordinate ring `C[x^{+-1}, y]` of `X = C^* x C`, with `x^i y^j` written as the basis element `(i, j)`. -/
abbrev A : Type := AddMonoidAlgebra ℂ (ℤ × ℕ)

/-- The weight of `x^i y^j` under the action `t.(x, y) = (t^2 x, t y)`. -/
def wt : ℤ × ℕ →+ ℤ where
  toFun p := 2 * p.1 + (p.2 : ℤ)
  map_zero' := by simp
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, Nat.cast_add]; ring

/-- The degree-`d` part of `A`. -/
abbrev gr (d : ℤ) : Submodule ℂ A := AddMonoidAlgebra.gradeBy ℂ wt d

theorem main : ∀ m : ℤ,
    (∃ ψ : A → A, Set.BijOn ψ (gr 0 : Set A) (gr m : Set A) ∧
      (∀ a ∈ gr 0, ∀ b ∈ gr 0, ψ (a + b) = ψ a + ψ b) ∧
      (∀ r ∈ gr 0, ∀ a ∈ gr 0, ψ (r * a) = r * ψ a)) ∧
    ((∃ φ : A ≃ₗ[A] A, ∀ (e : ℤ) (a : A), a ∈ gr e ↔ φ a ∈ gr (e + m)) ↔ Even m) := by
  sorry

end OMA.S_mo_508133
