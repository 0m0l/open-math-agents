import Mathlib

/-!
# CM-Type Multiplicity Tuples `(r_ν, s_ν)` and Reflex-Field Stabilizers

Source: https://mathoverflow.net/questions/55176 (question body fixing a
CM-field `K` of degree `2g`, `n = g * m`, and a representation
`Φ = ⨁_{ν=1}^g (r_ν τ_ν ⊕ s_ν ρ τ_ν)` with `r_ν + s_ν = m = n / g`, asking for
the minimal field of definition of the moduli space — the reflex field!).

This statement formalizes four exact algebraic/combinatorial pillars directly
from the question:

1. **Exact dimension and multiplicity sum (`∑ r_ν + ∑ s_ν = n`):**
   for any `g, m : ℕ` and `r, s : Fin g → ℕ` with `∀ ν, r ν + s ν = m`,
   `(∑ ν, r ν) + (∑ ν, s ν) = g * m`.
2. **Self-dual (conjugation-invariant) CM-type parity criterion:**
   under complex conjugation `(r, s) ↦ (s, r)`, the tuple `(r, s)` is fixed
   (`∀ ν, r ν = s ν`) **iff** `∀ ν, 2 * r ν = m` — which requires **`Even m`**
   (i.e., `2 * g ∣ g * m`) whenever `1 ≤ g`! (In particular, for `m = 1`, no
   classical CM-type of an abelian `g`-fold is fixed by complex conjugation!)
3. **Reflex-field stabilizer subgroup:**
   for any group `G` (modeling `Gal(L/ℚ)`) acting on CM-type tuples `T`
   (`[MulAction G T]`) and any `Φ : T`, the stabilizer `MulAction.stabilizer G Φ`
   is a subgroup of `G` whose fixed field is the reflex field `E(K, Φ)`, and
   for the orbit-stabilizer theorem on finite `G`:
   `Nat.card (MulAction.orbit G Φ) * Nat.card (MulAction.stabilizer G Φ) = Nat.card G`
   (giving `[E(K, Φ) : ℚ] = |orbit G Φ|`!).
4. **Classical CM-type count `2^g` (`m = 1`):**
   the set of pairs `(r, s) : (Fin g → ℕ) × (Fin g → ℕ)` with `∀ ν, r ν + s ν = 1`
   has exact cardinality **`2 ^ g`**!

What is not formalized: Shimura-Taniyama reciprocity, Deligne's *Travaux de
Shimura*, or coarse/fine moduli schemes of PEL type.

Credit: @yhay81
-/

namespace OMA.S_mo_55176

theorem main :
    (∀ (g m : ℕ) (r s : Fin g → ℕ),
      (∀ ν : Fin g, r ν + s ν = m) →
      (∑ ν : Fin g, r ν) + (∑ ν : Fin g, s ν) = g * m) ∧
    (∀ (g m : ℕ) (r s : Fin g → ℕ),
      (∀ ν : Fin g, r ν + s ν = m) →
      ((∀ ν : Fin g, r ν = s ν) ↔ (∀ ν : Fin g, 2 * r ν = m)) ∧
      (1 ≤ g → (∀ ν : Fin g, r ν = s ν) → Even m) ∧
      (1 ≤ g → m = 1 → ¬ ∀ ν : Fin g, r ν = s ν)) ∧
    (∀ (G T : Type) [Group G] [Finite G] [MulAction G T] (Φ : T),
      Nat.card (MulAction.orbit G Φ) * Nat.card (MulAction.stabilizer G Φ) = Nat.card G) ∧
    (∀ g : ℕ,
      Nat.card {p : (Fin g → ℕ) × (Fin g → ℕ) // ∀ ν : Fin g, p.1 ν + p.2 ν = 1} = 2 ^ g) := by
  sorry

end OMA.S_mo_55176
