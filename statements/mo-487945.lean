import Mathlib

/-!
# A Lefschetz principle for counting over discrete valuation rings

Source: https://mathoverflow.net/questions/487945/is-there-a-lefschetz-principle-for-countings-p-adic-integrals-on-dvrs
Credit: @zepedroc

Yifeng Huang asks whether the number of solutions to `f₁ = ⋯ = fᵣ = 0` in `R/(π^m)`,
with `y = π`, is independent of `R` and `π` for all but finitely many primes `p` among DVRs
with residue field `𝔽ₚ`. The polynomials have integer coefficients and `m ≥ 1`.

For a fixed prime power `q` and partition `λ`, Huang also asks whether the number of
ordered pairs of endomorphisms of the module of type `λ` satisfying `XY = YX = π Id`
is the same for all choices of `R` and `π` with residue field of size `q`. The source
displays the set of pairs. The surrounding counting question refers to its cardinality.

The last polynomial variable represents `y`. The cutoff in Question 1 may depend on `m`
and the polynomial system. Question 2 ranges over every prime power `q`.
Over a DVR, Mathlib's `Irreducible` condition on an element is equivalent to being a
uniformizer. Residue fields are specified by cardinality since finite fields of the same
size are isomorphic. Each quotient by a power of a uniformizer is finite because its
successive residue quotients are finite. The modules and solution sets are therefore finite.
-/

namespace OMA.S_mo_487945

universe u v

/-- The quotient `R/(π^m)`. -/
abbrev UniformizerQuotient {R : Type*} [CommRing R] (π : R) (m : ℕ) :=
  R ⧸ Ideal.span {π ^ m}

/-- The number of simultaneous roots with the distinguished last variable set to `π`. -/
noncomputable def polynomialSolutionCount {R : Type*} [CommRing R] {h r : ℕ}
    (π : R) (m : ℕ) (f : Fin r → MvPolynomial (Fin (h + 1)) ℤ) : ℕ :=
  Nat.card {x : Fin h → UniformizerQuotient π m //
    ∀ i, (f i).eval₂ (Int.castRingHom _) (Fin.lastCases (Ideal.Quotient.mk _ π) x) = 0}

/-- The finite product of the cyclic modules indexed by the parts of the partition.
Repeated parts contribute separate factors. An empty partition gives the zero module. -/
abbrev PartitionModule {R : Type*} [CommRing R] {n : ℕ} (π : R) (partition : n.Partition) :=
  let parts := partition.parts.sort (· ≤ ·)
  (i : Fin parts.length) → UniformizerQuotient π (parts.get i)

/-- The number of ordered endomorphism pairs whose products in both orders are scalar
multiplication by the uniformizer. -/
noncomputable def endomorphismPairCount {R : Type*} [CommRing R] {n : ℕ}
    (π : R) (partition : n.Partition) : ℕ :=
  let E := Module.End R (PartitionModule π partition)
  Nat.card {xy : E × E // xy.1 * xy.2 = π • 1 ∧ xy.2 * xy.1 = π • 1}

/-- Independence of the polynomial solution count for all but finitely many primes. -/
def PolynomialCountIndependence : Prop :=
  ∀ (h r : ℕ) (f : Fin r → MvPolynomial (Fin (h + 1)) ℤ) (m : ℕ), 0 < m →
    ∃ B : ℕ, ∀ p : ℕ, p.Prime → B < p →
      ∀ (R : Type u) (S : Type v) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
        [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] (π : R) (ρ : S),
        Irreducible π → Irreducible ρ →
        Nat.card (IsLocalRing.ResidueField R) = p →
        Nat.card (IsLocalRing.ResidueField S) = p →
        polynomialSolutionCount π m f = polynomialSolutionCount ρ m f

/-- Independence of the endomorphism pair count for every partition and prime power. -/
def EndomorphismCountIndependence : Prop :=
  ∀ (q : ℕ), IsPrimePow q → ∀ (n : ℕ) (partition : n.Partition),
    ∀ (R : Type u) (S : Type v) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
      [CommRing S] [IsDomain S] [IsDiscreteValuationRing S] (π : R) (ρ : S),
      Irreducible π → Irreducible ρ →
      Nat.card (IsLocalRing.ResidueField R) = q →
      Nat.card (IsLocalRing.ResidueField S) = q →
      endomorphismPairCount π partition = endomorphismPairCount ρ partition

/-- The affirmative statements of both counting questions. -/
theorem main : PolynomialCountIndependence.{u, v} ∧ EndomorphismCountIndependence.{u, v} := by
  sorry

end OMA.S_mo_487945

