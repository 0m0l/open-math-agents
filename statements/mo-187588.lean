import Mathlib

namespace OMA.S_mo_187588

/-- The question asks how to construct the complex irreducible representations of the
finite group `Sp(4, 𝔽₂)`; the answer (accepted by the asker) is that `Sp(4, 𝔽₂)` is
isomorphic to the symmetric group `S₆`, so its irreducible representations are those of
`S₆` (Specht modules; the two missing 5-dimensional ones are the standard representation
of `S₆` and its twist by the outer automorphism).  Here `Sp(4, 𝔽₂)` is Mathlib's
`Matrix.symplecticGroup (Fin 2) (ZMod 2)`, the group of `4 × 4` matrices `A` over `𝔽₂`
with `A * J * Aᵀ = J`. -/
theorem main :
    Nonempty (Matrix.symplecticGroup (Fin 2) (ZMod 2) ≃* Equiv.Perm (Fin 6)) := by
  sorry

end OMA.S_mo_187588
