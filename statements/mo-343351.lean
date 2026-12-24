import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Data.Nat.Prime.Defs

/-!
# Class 3 of the list of groups of cyclicality index 2, as printed, contains cyclic groups

Source: https://mathoverflow.net/questions/343351, question body. The cyclicality index is
`CI(G) = 1` for cyclic `G`, and `CI(G) = max_{H < G} CI(H) + 1` otherwise. The body states that
the finite groups with `CI(G) = 2` (in particular non-cyclic) are of three classes, the third
being `⟨a, b | a^p = b^{q^m} = 1, b⁻¹ab = a^r⟩`, "where `p` and `q` are distinct primes and
`r ≡ 1 (mod p)`, `r^q ≡ 1 (mod p)`".

Conventions: the group of class 3 is the `PresentedGroup` on `a = FreeGroup.of 0`,
`b = FreeGroup.of 1` with relators `a^p`, `b^{q^m}` and `b⁻¹ a b (a^r)⁻¹`; `m ≥ 1`; "has
`CI = 2`" is weakened to "is not cyclic" (every group with `CI = 2` is non-cyclic).

Stated here: the claim as printed: for all distinct primes `p, q`, every `m ≥ 1` and every `r`
with `r ≡ 1` and `r^q ≡ 1 (mod p)`, the presented group is not cyclic. It is false: with
`r ≡ 1 (mod p)` the relation makes `a` and `b` commute, and e.g. `p = 2, q = 3, m = 1, r = 1`
gives the cyclic group `C₂ × C₃` (the intended condition is presumably `r ≢ 1 (mod p)`).

Credit: @yhay81

Not stated here: the corrected classification (Miller–Moreno), classes 1 and 2, and the
question's main ask (the groups with `CI(G) = 3`).
-/

namespace OMA.S_mo_343351

/-- The relators `a^p`, `b^{q^m}`, `b⁻¹ a b (a^r)⁻¹`. -/
def rels (p q m r : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ p, FreeGroup.of 1 ^ (q ^ m),
    (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0 ^ r)⁻¹}

theorem main : ∀ p q m r : ℕ, p.Prime → q.Prime → p ≠ q → 1 ≤ m → r % p = 1 →
    r ^ q % p = 1 → ¬ IsCyclic (PresentedGroup (rels p q m r)) := by
  sorry

end OMA.S_mo_343351
