import Mathlib

/-!
# Flat base change commutes with homology of chain complexes

Source: https://mathoverflow.net/questions/380540 (comment on the question, score 1).

Formalizes the homological-algebra core of the comment remark:
> "If you replace `B` with any `B'` such that `C → B'` is flat on the underlying graded algebras,
> the derived tensor product in `cdga^{≤ 0}` is just `A ⊗_C B'`."

Why? Because tensoring with a flat `C`-module `F` is exact and therefore commutes with
homology (and preserves quasi-isomorphisms!). Specifically, for every commutative ring `C`,
every flat `C`-module `F` (`Module.Flat C F`), and every 3-term complex of `C`-modules
`M —f→ N —g→ P` with `g ∘ₗ f = 0`:
1. The induced sequence `(M ⊗_C F) —(f ⊗ id)→ (N ⊗_C F) —(g ⊗ id)→ (P ⊗_C F)` is again a
   complex (`(g ⊗ id) ∘ₗ (f ⊗ id) = 0`).
2. There is a canonical `C`-linear isomorphism between the homology after tensoring with `F`
   and the tensor product of the homology with `F`:
     `(ker (g ⊗ id)) ⧸ (range (f ⊗ id) pulled back to ker) ≃ₗ[C] ((ker g) ⧸ (range f pulled back)) ⊗_C F`,
   sending `[x ⊗ y]` (for `x ∈ ker g`, `y ∈ F`) to `[x] ⊗ y`.
3. In particular, if `M → N → P` is exact at `N` (`ker g = range f`), then `(M ⊗_C F) → (N ⊗_C F) → (P ⊗_C F)`
   is exact at `N ⊗_C F` (`ker (g ⊗ id) = range (f ⊗ id)`).

Notes on conventions:
- Stated for arbitrary commutative rings `C` and flat `C`-modules `F` using Mathlib's
  `Module.Flat`, `TensorProduct`, `LinearMap.rTensor`, `LinearMap.ker`, and `LinearMap.range`.
- This formalizes the flatness/homology-commutation core behind comment `[1]` on `mo-380540`;
  it does not formalize the projective model structure on `cdga^{≤ 0}_k`.

Credit: @yhay81
-/

namespace OMA.S_mo_380540

open scoped TensorProduct

theorem main :
    ∀ (C : Type) [CommRing C]
      (M N P F : Type)
      [AddCommGroup M] [Module C M]
      [AddCommGroup N] [Module C N]
      [AddCommGroup P] [Module C P]
      [AddCommGroup F] [Module C F] [Module.Flat C F]
      (f : M →ₗ[C] N) (g : N →ₗ[C] P),
      g.comp f = 0 →
      (g.rTensor F).comp (f.rTensor F) = 0 ∧
      (LinearMap.ker g = LinearMap.range f →
        LinearMap.ker (g.rTensor F) = LinearMap.range (f.rTensor F)) ∧
      Nonempty
        ((LinearMap.ker (g.rTensor F) ⧸
            (LinearMap.range (f.rTensor F)).comap (LinearMap.ker (g.rTensor F)).subtype) ≃ₗ[C]
          (LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ⊗[C] F) := by
  sorry

end OMA.S_mo_380540
