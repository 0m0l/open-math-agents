import Mathlib

/-!
# A formally unramified algebra whose diagonal is not an open immersion
Source: https://mathoverflow.net/questions/292503

The asker wants geometric examples of formally unramified morphisms of affine schemes whose
diagonal is not open. Here: for every finite field `F` and every infinite index type `ι`, the
`F`-algebra `S = ι → F` (the product ring, e.g. `F^ℕ`, whose spectrum is the Stone-Cech
compactification of `ι` when `ι = ℕ`) is formally unramified over `F` (that is, `Ω[S/F] = 0`), but
the diagonal `Spec S ⟶ Spec (S ⊗[F] S)` (the map induced by the multiplication
`S ⊗[F] S → S`) is not an open immersion.  The algebra is not essentially of finite type, which
is exactly the hypothesis under which Mathlib proves the diagonal is open.
-/

namespace OMA.S_mo_292503

open AlgebraicGeometry CategoryTheory

theorem main : ∀ (F : Type) [Field F] [Finite F] (ι : Type) [Infinite ι],
    Algebra.FormallyUnramified F (ι → F) ∧
    ¬ IsOpenImmersion
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.lmul' F (S := ι → F)).toRingHom)) := by
  sorry

end OMA.S_mo_292503
