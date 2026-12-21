import Mathlib

/-!
# Every irreducible complex representation of the symmetric group is real

Source: https://mathoverflow.net/questions/507444
Credit: @Andyi955

MathOverflow #507444 asks for a proof that every finite-dimensional irreducible complex
representation `V` of the symmetric group `S_n` is real, i.e., admits an `S_n`-invariant
symmetric nondegenerate `ℂ`-bilinear form.

## Encoding

* The symmetric group `S_n` is `Equiv.Perm (Fin n)` for `n : ℕ`.
* A finite-dimensional irreducible complex representation of `S_n` is a
  `ρ : Representation ℂ (Equiv.Perm (Fin n)) V` with `[FiniteDimensional ℂ V]` and
  `ρ.IsIrreducible` on a `ℂ`-vector space `V : Type` (which covers every finite-dimensional
  complex representation up to isomorphism since `V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ)`).
* An `S_n`-invariant symmetric nondegenerate `ℂ`-bilinear form on `V` is a
  `B : LinearMap.BilinForm ℂ V` satisfying `B.IsSymm`, `B.Nondegenerate`, and
  `∀ g u v, B (ρ g u) (ρ g v) = B u v`.
-/

namespace OMA.S_mo_507444

/-- **MathOverflow #507444**: Every finite-dimensional irreducible complex representation of the
symmetric group `S_n` admits an `S_n`-invariant symmetric nondegenerate `ℂ`-bilinear form. -/
theorem main :
    ∀ (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ (Equiv.Perm (Fin n)) V),
      ρ.IsIrreducible →
      ∃ B : LinearMap.BilinForm ℂ V,
        B.IsSymm ∧ B.Nondegenerate ∧
        ∀ (g : Equiv.Perm (Fin n)) (u v : V), B (ρ g u) (ρ g v) = B u v := by
  sorry

end OMA.S_mo_507444
