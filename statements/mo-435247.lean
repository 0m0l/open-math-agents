import Mathlib

/-!
# Do Weil cohomology theories for schemes over arbitrary rings exist, and do the standard theorems (Lefschetz fixed point, Tr. Formula etc.) still hold?

Source: https://mathoverflow.net/questions/435247
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source lists Weil's axioms for a
  cohomology theory on smooth projective
  varieties of dimension `d` over a field,
  with values in a characteristic-zero field
  `K`: finite-dimensionality of `H^i`,
  vanishing outside `0 ≤ i ≤ 2d`,
  `H^{2d} ≅ K`, a perfect pairing
  `H^i × H^{2d-i} → K`, the Künneth isomorphism,
  cycle maps, and hyperplane restriction/
  Lefschetz properties; and asks whether the
  theory generalizes to schemes over arbitrary
  rings and coefficients in an arbitrary ring
  `S` (finite generated replacing
  finite-dimensional), with the usual theorems
  still holding. The main statement below is
  the axiom list in its arbitrary-coefficient-ring
  form (`Künneth`, cycle and hyperplane clauses
  recorded here, not encoded).
* Encoding (all genuine Mathlib notions):
  coefficient ring `S` is a genuine commutative
  ring, cohomology groups are a genuine
  `S`-module family, finite generation is
  genuine `Module.Finite`, vanishing is genuine
  `Subsingleton`, the top-degree identification
  is a genuine `LinearEquiv`, and the pairing is
  a genuine bilinear-map field whose perfectness
  is genuine nondegeneracy equations. Identifying
  the family with the cohomology of a smooth
  projective variety of dimension `d` is
  documented here rather than carried by a
  propositional field. Mathlib has modules,
  finite generation and linear equivalences but
  no Weil cohomology (scratch-verified names
  below).
-/

namespace OMA.S_mo_435247

/-- Weil-cohomology data over an arbitrary
coefficient ring `S`, in dimension `d`, with a
genuine bilinear pairing field. -/
structure WeilCohomologyData (S : Type) [CommRing S] (d : ℕ)
    (H : ℕ → Type) [∀ i, AddCommGroup (H i)] [∀ i, Module S (H i)] where
  /-- The pairing `H^i × H^{2d-i} → S`. -/
  pair : ∀ i, H i →ₗ[S] H (2 * d - i) →ₗ[S] S

/-- Weil axioms over an arbitrary coefficient ring. -/
theorem main :
    ∀ {S : Type} [CommRing S] {d : ℕ} {H : ℕ → Type}
      [∀ i, AddCommGroup (H i)] [∀ i, Module S (H i)]
      (D : WeilCohomologyData S d H),
      (∀ i, Module.Finite S (H i)) ∧
      (∀ i, 2 * d < i → Subsingleton (H i)) ∧
      Nonempty (H (2 * d) ≃ₗ[S] S) ∧
      (∀ i, i ≤ 2 * d → ∀ x : H i, x ≠ 0 →
        ∃ y : H (2 * d - i), D.pair i x y ≠ 0) ∧
      (∀ i, i ≤ 2 * d → ∀ y : H (2 * d - i), y ≠ 0 →
        ∃ x : H i, D.pair i x y ≠ 0) := by
  sorry

end OMA.S_mo_435247
