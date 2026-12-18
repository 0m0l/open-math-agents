import Mathlib

/-!
# von Neumann regular ring homomorphisms: flatness of the restriction says nothing about `M`

Source: https://mathoverflow.net/questions/312542, the third comment on the question:
flatness of `f^*M` does not tell you anything about `M` in general, as can be seen by taking `R`
to be absolutely flat (e.g., a field).
Credit: @yhay81

The question calls a ring homomorphism `f : R → S` von Neumann regular when, for every left
`S`-module `M`, the left `R`-module `f^*M` (restriction of scalars along `f`) is flat. A comment
asks whether flatness of `f^*M` implies anything about flatness of `M`; the comment above answers
with the case where `R` is a field.

This statement makes that example concrete with `R = K` a field and `S = K[X]` (`Polynomial K`),
`f` the inclusion of constants:
* (a) for every `K[X]`-module `M`, the `K`-module obtained by restriction of scalars is flat. The
  restriction is encoded by a `K`-module structure on `M` with `IsScalarTower K K[X] M`, i.e. `c • m`
  equals `(C c) • m`; so `K → K[X]` is von Neumann regular in the question's sense (for modules
  in `Type`);
* (b) nevertheless the `K[X]`-module `K[X] ⧸ (X)` is not flat over `K[X]`.

Not stated: the question's request for references on the notion.
-/

namespace OMA.S_mo_312542

/-- For a field `K` and `f : K → K[X]`: every restriction `f^*M` is flat over `K`, but the
`K[X]`-module `K[X] ⧸ (X)` is not flat. -/
theorem main : ∀ (K : Type) [Field K],
    (∀ (M : Type) [AddCommGroup M] [Module (Polynomial K) M] [Module K M]
        [IsScalarTower K (Polynomial K) M], Module.Flat K M) ∧
    ¬ Module.Flat (Polynomial K) (Polynomial K ⧸ Ideal.span {(Polynomial.X : Polynomial K)}) := by
  sorry

end OMA.S_mo_312542
