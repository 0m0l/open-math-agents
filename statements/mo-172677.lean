import Mathlib

/-!
# extension problem for the Atiyah-Hirzebruch spectral sequence

Source: https://mathoverflow.net/questions/172677
Credit: @yhay81

The question asks when the extension problem for the Atiyah-Hirzebruch spectral
sequence is trivial, i.e. when `gr h_n(E) ≅ h_n(E)` as `h_0`-modules for a
filtration on `h_n(E)`. A comment on the question observes that whenever the
associated graded module `gr h_n(E)` is a free `h_0`-module, it must be the
case that `gr h_n(E) ≅ h_n(E)`, because extensions split when the quotient is
free (more generally, projective).

This statement formalizes that algebraic fact for any finite ascending
filtration `0 = F 0 ≤ F 1 ≤ ... ≤ F n = M` of a module `M` over a ring `R`:
writing `gr F i = F (i + 1) / F i` (via the comap of `F i` into `F (i + 1)`)
and `∀ i : Fin n, gr F i` for the finite direct sum (equal to the finite
product) of the graded pieces, if `∀ i : Fin n, gr F i` is a free `R`-module
then `M` is `R`-linearly equivalent to `∀ i : Fin n, gr F i`.

Not stated here: infinite filtrations, the construction of the
Atiyah-Hirzebruch spectral sequence, or the non-splitting `K`-theory example
in the second comment.
-/

namespace OMA.S_mo_172677

/-- The `i`-th associated graded piece `F (i + 1) / F i` of a finite filtration
`F : Fin (n + 1) → Submodule R M`. -/
abbrev gr {R : Type} [Ring R] {M : Type} [AddCommGroup M] [Module R M]
    {n : ℕ} (F : Fin (n + 1) → Submodule R M) (i : Fin n) : Type :=
  ↥(F i.succ) ⧸ (F i.castSucc).comap (F i.succ).subtype

theorem main :
    ∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M]
      (n : ℕ) (F : Fin (n + 1) → Submodule R M),
      F 0 = ⊥ →
      F (Fin.last n) = ⊤ →
      Monotone F →
      Module.Free R (∀ i : Fin n, gr F i) →
      Nonempty (M ≃ₗ[R] (∀ i : Fin n, gr F i)) := by
  sorry

end OMA.S_mo_172677
