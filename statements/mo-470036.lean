import Mathlib

/-!
Source: https://mathoverflow.net/questions/470036
Credit: @Kay0k1

Linear algebra obstruction over a separably closed field: any two middle modules equipped with standard symplectic coordinates have isometric cup pairings. Does not establish geometric realization or Torelli.
-/

namespace OMA.S_mo_470036

theorem main :
  ∀ (R : Type) [CommRing R] (M N : Type) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] (Fin 5 → R) × (Fin 5 → R))
    (f : N ≃ₗ[R] (Fin 5 → R) × (Fin 5 → R)),
    let B := fun x y : (Fin 5 → R) × (Fin 5 → R) =>
      ∑ i, (x.1 i * y.2 i - x.2 i * y.1 i)
    ∃ g : M ≃ₗ[R] N, (∀ x y, B (f (g x)) (f (g y)) = B (e x) (e y)) ∧
      (∀ x, B (e x) (e x) = 0) := by
  sorry

end OMA.S_mo_470036
