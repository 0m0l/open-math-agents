import Mathlib

/-!
# SL(2, 5) is quasisimple: perfect central extension of A_5 by Z/2

Source: https://mathoverflow.net/questions/469182 (comments on the answer by @SteveD and reply:
`SL(2,5) is the spin double cover of A_5 = PSL(2,5). It is quasisimple (=perfect central extension
of simple), although not simple`)
Credit: @yhay81

Claim: The finite group `SL(2, 5)` (`Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)`) has order `120`
and is quasisimple:
1. It is perfect (`commutator SL(2, 5) = ⊤`).
2. It is not simple (`¬ IsSimpleGroup SL(2, 5)`), because its center is `{1, -1}` of order `2`.
3. The quotient by its center is isomorphic to the alternating group `A_5`
   (`alternatingGroup (Fin 5)`), which is simple.

Conventions:
- `SL25 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)`.
- `commutator SL25` is Mathlib's commutator subgroup `⁅⊤, ⊤⁆`.
- `Subgroup.center SL25` is the center of `SL25`.
- `-1 : SL25` denotes the matrix `diag(-1, -1)` (which has determinant `(-1)^2 = 1`).

Not stated here: superperfectness (vanishing of the Schur multiplier `H_2(SL(2, 5), ℤ)`),
balanced presentations, uniqueness of `SL(2, 5)` among finite perfect Frobenius complements,
and the spherical space form / 4-manifold topology discussion from the question and answer.
-/

namespace OMA.S_mo_469182

/-- The special linear group `SL(2, 5)`. -/
abbrev SL25 : Type := Matrix.SpecialLinearGroup (Fin 2) (ZMod 5)

theorem main :
    Nat.card SL25 = 120 ∧
    commutator SL25 = ⊤ ∧
    ¬ IsSimpleGroup SL25 ∧
    (∀ g : SL25, g ∈ Subgroup.center SL25 ↔ g = 1 ∨ g = -1) ∧
    Nat.card (Subgroup.center SL25) = 2 ∧
    Nonempty ((SL25 ⧸ Subgroup.center SL25) ≃* alternatingGroup (Fin 5)) ∧
    IsSimpleGroup (SL25 ⧸ Subgroup.center SL25) := by
  sorry

end OMA.S_mo_469182
