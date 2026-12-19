import Mathlib

/-!
# Sheaf Ext/Hom of quasi-coherent sheaves on an affine scheme versus Ext/Hom of modules
Source: https://mathoverflow.net/questions/146719

For `M N` modules over a commutative ring `A`, the asker wants to know whether
`Ext^n_{Spec A}(M~, N~) = Ext^n_A(M, N)` and whether the sheaf `Ext^n(M~, N~)` is
`Ext^n_A(M, N)~`, and whether there is a counterexample without noetherian and finite
generation hypotheses.

The second isomorphism already fails in degree `n = 0`: the sheaf `Hom(M~, N~)` has sections
`Hom(M~|_U, N~|_U)` over an open `U`, while `Hom_A(M, N)~` has sections `Hom_A(M, N)_f` over
`U = D(f)`.  The natural map `Hom_A(M, N)_f -> Hom(M~|_{D(f)}, N~|_{D(f)})` sends `phi / f^k`
to the restriction of `phi~` times `f^{-k}`.  Its kernel contains every class `phi / 1` for
which the restricted map `phi~|_{D(f)}` is zero.  So an element `phi` of `Hom_A(M, N)` with
`phi~|_{D(f)} = 0` but `f^k phi != 0` for every `k` (that is, `phi / 1 != 0` in `Hom_A(M, N)_f`)
shows that this natural map is not injective, hence `Hom(M~, N~)` is not `Hom_A(M, N)~`.

Claim: there are a commutative ring `A` (the integers), `A`-modules `M N` (both the direct sum
over `n` of `Z/2^(n+1)`, so not finitely generated), `f` in `A` and an `A`-linear map
`phi : M -> N` such that the restriction of `phi~ : M~ -> N~` (Mathlib's `tilde`) to the
principal open `D(f)` of `Spec A`, as a morphism of `O`-modules, is zero, while `f^k . phi != 0`
for all `k`.
-/

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_146719

theorem main : ∃ (A : CommRingCat.{0}) (M N : ModuleCat.{0} A) (f : A) (φ : M ⟶ N),
    (Scheme.Modules.restrictFunctor
      (Scheme.Opens.ι (PrimeSpectrum.basicOpen f : (Spec A).Opens))).map (tilde.map φ) = 0 ∧
    ∀ k : ℕ, (f ^ k) • φ ≠ 0 := by
  sorry

end OMA.S_mo_146719
