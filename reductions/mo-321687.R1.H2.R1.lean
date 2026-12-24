import OMAReductions.R_mo_321687_R1

/-!
Split the higher-dimensional branch `mo-321687.R1.H2` (`2 ≤ n`) into:
- `H1`: complex surface case (`n = 2`).
- `H2`: higher ambient dimension (`3 ≤ n`).
-/

namespace OMA.R_mo_321687_R1_H2_R1

open OMA.S_mo_321687 Filter Topology MvPolynomial
open scoped Classical

/-- The complex surface case (`n = 2`). -/
def H1 : Prop :=
  ∀ (U : Set (Coord 2)), IsOpen U →
    ∀ (r m : ℕ) (A : Fin r → Fin m → MvPolynomial (Fin 2) (Hol U)),
      (∀ x : U, (overRelations (stalkRows A x)).IsWF) →
      (∀ (x : U) (j : Fin m), ∃ p : Symbols x.val, p ≠ 0 ∧
        Pi.single j p ∈ sInf (overRelations (stalkRows A x))) →
      ∀ x : U, Holonomic (stalkRows A x)

/-- The ambient dimension at least three case (`3 ≤ n`). -/
def H2 : Prop :=
  ∀ (n : ℕ) (U : Set (Coord n)), 3 ≤ n → IsOpen U →
    ∀ (r m : ℕ) (A : Fin r → Fin m → MvPolynomial (Fin n) (Hol U)),
      (∀ x : U, (overRelations (stalkRows A x)).IsWF) →
      (∀ (x : U) (j : Fin m), ∃ p : Symbols x.val, p ≠ 0 ∧
        Pi.single j p ∈ sInf (overRelations (stalkRows A x))) →
      ∀ x : U, Holonomic (stalkRows A x)

theorem main : H1 → H2 → OMA.R_mo_321687_R1.H2 := by
  intro h1 h2 n U hn hU r m A hw hscalar x
  by_cases hn2 : n = 2
  · subst n
    exact h1 U hU r m A hw hscalar x
  · exact h2 n U (by omega) hU r m A hw hscalar x

end OMA.R_mo_321687_R1_H2_R1
