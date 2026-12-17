import Mathlib

/-! # Very stable vector bundles
Source: https://mathoverflow.net/questions/235107 -/

namespace OMA.S_mo_235107

/-- Stalk formulation of the rank-one sufficient condition, valid more generally
for locally free sheaves on reduced ringed spaces. `P` indexes the stalks,
`R p` is the local ring, and `M p` is the bundle stalk. After choosing a
generator of the canonical line at each stalk, a Higgs morphism and all of its
successive twists are represented there by the same endomorphism. The map
`germ` sends global morphisms to these representatives; it is injective by
stalkwise detection of sheaf morphisms. The rank-one condition on the bundle
is expressed by the linear equivalences `line`. We allow nilpotence of any
positive exponent, in particular the exponent in the question. -/
theorem main : ∀ {P : Type*} (R M : P → Type*)
    [∀ p, CommRing (R p)] [∀ p, IsReduced (R p)]
    [∀ p, AddCommGroup (M p)] [∀ p, Module (R p) (M p)]
    (line : ∀ p, M p ≃ₗ[R p] R p)
    {H : Type*} [Zero H]
    (germ : H → ∀ p, Module.End (R p) (M p)),
    Function.Injective germ → germ 0 = 0 →
    ∀ (u : H) (n : ℕ), 0 < n →
      (∀ p, germ u p ^ n = 0) → u = 0 := by sorry

end OMA.S_mo_235107
