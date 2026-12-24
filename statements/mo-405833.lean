import Mathlib

namespace OMA.S_mo_405833

/-- Quillen-Suslin on the affine line A^1_k: every finitely generated projective
    module over k[X] (algebraic vector bundle on A^1_k) is free. -/
theorem main :
    ∀ (k : Type) [Field k] (M : Type) [AddCommGroup M] [Module (Polynomial k) M]
      [Module.Finite (Polynomial k) M] [Module.Projective (Polynomial k) M],
      Module.Free (Polynomial k) M := by
  sorry

end OMA.S_mo_405833
