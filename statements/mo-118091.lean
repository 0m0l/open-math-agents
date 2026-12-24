import Mathlib

namespace OMA.S_mo_118091

open IsLocalRing RingTheory.Sequence CategoryTheory Abelian

namespace DepthPowers

variable {R : Type} [CommRing R] [IsLocalRing R]

/-- Depth of the cyclic module, measured by regular sequences in the maximal ideal.
The zero module has infinite depth. -/
noncomputable def depth (I : Ideal R) : ℕ∞ :=
  if I = ⊤ then ⊤ else
    ⨆ (n : ℕ) (_ : ∃ xs : List R, xs.length = n ∧
      (∀ x ∈ xs, x ∈ maximalIdeal R) ∧ RingTheory.Sequence.IsRegular (R ⧸ I) xs), (n : ℕ∞)

/-- The question uses the stable value, allowing exceptional intermediate powers. -/
def returns (I : Ideal R) : Prop :=
  ∃ b : ℕ, ∀ n ≥ b, depth (I ^ n) = depth I

/-- Test Ext against all finite modules supported at the closed point. -/
def vanishes (I : Ideal R) (d : ℕ) : Prop :=
  ∀ N : ModuleCat.{0} R, Nontrivial N → Module.Finite R N →
    Module.support R N ⊆ PrimeSpectrum.zeroLocus (maximalIdeal R) →
    ∀ i < d, Subsingleton (Ext N (ModuleCat.of R (R ⧸ I)) i)

end DepthPowers

open DepthPowers

/-- A homological criterion, the case of a ring with nonzero socle,
and the family of all maximal-primary ideals.
The stronger property called constant depth-function in Nam and Varbaro,
"When does depth stabilize early on?", applies to both example families. -/
theorem main : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (I : Ideal R),
    (returns I ↔ ∃ b : ℕ, ∀ n ≥ b, ∀ d : ℕ, vanishes (I ^ n) d ↔ vanishes I d) ∧
    ((∃ s : R, s ≠ 0 ∧ ∀ x ∈ maximalIdeal R, x * s = 0) →
      (I ≠ ⊤ → (returns I ↔ depth I = 0)) ∧
      (∃ k : ℕ, ∀ J : Ideal R, J ≤ maximalIdeal R ^ k →
        returns J ∧ ∀ n : ℕ, 0 < n → depth (J ^ n) = 0)) ∧
    (I.radical = maximalIdeal R →
      returns I ∧ ∀ n : ℕ, 0 < n → depth (I ^ n) = 0) := by sorry

end OMA.S_mo_118091
