import Mathlib

/-!
# Duality composition for a rational similitude

Lie Fu, Robert Laterveer, and Charles Vial, *Multiplicative Chow-Künneth
decompositions and varieties of cohomological K3 type*, equation (14) in
the proof of Corollary 5.9.
https://arxiv.org/abs/1911.06580

A similitude between rational quadratic spaces scales their pairings by
a nonzero factor λ. The composition of the similitude, the second pairing
isomorphism, the transpose of the similitude, and the inverse first
pairing isomorphism is multiplication by λ.
-/

namespace OMA.S_arxiv_1911_06580

theorem main : ∀ {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (pairV : V ≃ₗ[ℚ] Module.Dual ℚ V) (pairW : W ≃ₗ[ℚ] Module.Dual ℚ W)
    (_symmV : ∀ x y, pairV x y = pairV y x)
    (_symmW : ∀ x y, pairW x y = pairW y x)
    (φ : V ≃ₗ[ℚ] W) (scale : ℚ) (_nonzero : scale ≠ 0)
    (_hφ : ∀ x y, pairW (φ x) (φ y) = scale * pairV x y),
    (φ.trans (pairW.trans (φ.dualMap.trans pairV.symm)) : V →ₗ[ℚ] V) =
      scale • LinearMap.id := by
  sorry

end OMA.S_arxiv_1911_06580
