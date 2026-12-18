import Mathlib

/-!
# Squaring a braid obtained from a pseudoline wiring diagram

Source: https://mathoverflow.net/questions/297275

The post asserts that when a pseudoline arrangement is viewed as a braid `σ`, its square
is the identity. The arrangement condition is that each pair of strands crosses exactly once.

A wiring diagram is a finite word of adjacent crossings. To view it as a braid, each
crossing must have an over/under choice. We allow either sign at each crossing, including
the convention in the comment that makes every crossing positive. The claim is that the
braid given by any such signed word in which each pair crosses exactly once squares to
the identity in the Artin braid group.

The parameter `n` gives `n + 1` strands. Strands and crossing positions are indexed
from zero. The starting order assigns each strand its own index.
-/

namespace OMA.S_mo_297275

/-- The standard Artin relators for the braid group on `n + 1` strands. -/
inductive BraidRel (n : ℕ) : FreeGroup (Fin n) → Prop
  | commute (i j : Fin n) (h : i.val + 1 < j.val) :
      BraidRel n ((FreeGroup.of i * FreeGroup.of j) *
        (FreeGroup.of j * FreeGroup.of i)⁻¹)
  | adjacent (i j : Fin n) (h : i.val + 1 = j.val) :
      BraidRel n ((FreeGroup.of i * FreeGroup.of j * FreeGroup.of i) *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹)

abbrev Braid (n : ℕ) := PresentedGroup {r | BraidRel n r}

/-- A crossing position and its sign, with `true` for a positive crossing. -/
abbrev Crossing (n : ℕ) := Fin n × Bool

/-- Interpret a signed crossing word as an element of the braid group. -/
def braidOf {n : ℕ} : List (Crossing n) → Braid n
  | [] => 1
  | (i, positive) :: rest =>
      let g : Braid n := PresentedGroup.of i
      (if positive then g else g⁻¹) * braidOf rest

/-- Record each pair of crossing strand labels. The permutation maps positions to labels. -/
def crossedPairs {n : ℕ} (labels : Equiv.Perm (Fin (n + 1))) :
    List (Crossing n) → List (Fin (n + 1) × Fin (n + 1))
  | [] => []
  | (i, _) :: rest =>
      (labels i.castSucc, labels i.succ) ::
        crossedPairs (labels * Equiv.swap i.castSucc i.succ) rest

/-- Every unordered pair of distinct strands appears at exactly one crossing. -/
def CrossesOnce {n : ℕ} (w : List (Crossing n)) : Prop :=
  ∀ a b : Fin (n + 1), a < b →
    ((crossedPairs 1 w).filter (fun p => p == (a, b) || p == (b, a))).length = 1

theorem main : ∀ (n : ℕ) (w : List (Crossing n)), CrossesOnce w → braidOf w ^ 2 = 1 := by
  sorry

end OMA.S_mo_297275
