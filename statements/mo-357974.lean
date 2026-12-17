import Mathlib

/-!
# A commutative ring R with R ≅ R ⊕ R as R-modules is the zero ring

Source: https://mathoverflow.net/questions/357974 ("Criteria for a map of rings to induce an
equivalence on K-theory?"). A comment on the question takes a nonzero ring R with R ≃ R ⊕ R as
R-modules (then K(R) ≃ *); the reply comment by K.J. Moi says that "the only commutative example
is the zero ring" (invariant basis number).

Stated here: for every commutative ring `R`, if there is an `R`-linear equivalence
`R ≃ₗ[R] R × R` then `R` is the zero ring (`Subsingleton R`).

Credit: @yhay81

Not stated: the question itself (criteria for a map of rings to induce an equivalence on
K-theory), the K-theory claims of the comments, and the noncommutative examples (column-finite
matrices). The statement is about module isomorphisms; for ring isomorphisms R ≅ R × R the
analogous claim is false.
-/

namespace OMA.S_mo_357974

theorem main :
    ∀ (R : Type) [CommRing R], Nonempty (R ≃ₗ[R] R × R) → Subsingleton R := by
  sorry

end OMA.S_mo_357974
