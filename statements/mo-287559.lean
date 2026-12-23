import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Index
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Brauer-Fowler theorem on centralizers of involutions in finite simple groups (MathOverflow 287559)

We formalize the foundational Brauer-Fowler theorem (1955) cited in MathOverflow 287559:
given an involution `t` in a finite group `G` with centralizer order `n = |C_G(t)|`:

1. **Brauer-Fowler centralizer index bound**: If `2 * n ≤ |G|`, then there exists a
   non-identity element `x ∈ G` whose centralizer `C_G(x)` has index strictly less
   than `2 * n ^ 2` in `G`.
2. **Brauer-Fowler order bound for finite simple groups**: If `G` is a finite simple
   group containing an involution `t`, then `|G| ≤ (2 * n ^ 2)!`, showing that only
   finitely many finite simple groups (up to isomorphism) can realize a given finite
   group `H` as the centralizer of an involution.
-/

namespace OMA.S_mo_287559

/-- **Main Theorem (MO 287559 — Brauer-Fowler Theorem)**:
For any finite group `G` and involution `t ∈ G` (`t * t = 1`, `t ≠ 1`) with
`n = Nat.card (Subgroup.centralizer ({t} : Set G))`:
1. If `2 * n ≤ Nat.card G`, there exists `x : G` with `x ≠ 1` and
   `(Subgroup.centralizer ({x} : Set G)).index < 2 * n ^ 2`.
2. If `[IsSimpleGroup G]`, then `Nat.card G ≤ (2 * n ^ 2).factorial`. -/
theorem main :
    (∀ (G : Type) [Group G] [Finite G] (t : G),
      t * t = 1 → t ≠ 1 →
      let n := Nat.card (Subgroup.centralizer ({t} : Set G))
      2 * n ≤ Nat.card G →
      ∃ x : G, x ≠ 1 ∧ (Subgroup.centralizer ({x} : Set G)).index < 2 * n ^ 2) ∧
    (∀ (G : Type) [Group G] [Finite G] [IsSimpleGroup G] (t : G),
      t * t = 1 → t ≠ 1 →
      let n := Nat.card (Subgroup.centralizer ({t} : Set G))
      Nat.card G ≤ (2 * n ^ 2).factorial) := by
  sorry

end OMA.S_mo_287559
