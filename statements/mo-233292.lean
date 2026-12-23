import Mathlib

namespace OMA.S_mo_233292

/--
Subramani, Factorization problem in Cyclic cubic field.
https://mathoverflow.net/questions/233292

In a Galois cubic number field of class number one, fix a rational prime
that does not divide the field discriminant and a prime ideal above it.
Is there a unit of the ring of integers whose difference from one is
divisible by that prime ideal and indivisible by its square?

The sentence beginning 'Let p be a rational prime' fixes an arbitrary
positive prime p. The final clause about π specifies a prime above that p.
Here P denotes the ideal (π), which has a generator by class number one.
Lying above p means that P contracts to (p) in ℤ. The discriminant condition
on p supplies unramifiedness. Ideal divisibility uses ideal multiplication.

Not stated here: The alternate reading in which the prime itself is an
existential witness. The separate choice of p precedes the question about
existence of the unit.

PARI/GP control for the cross-post answer at
https://math.stackexchange.com/a/1693715:
For the field of x³ − 321x² + 119x + 1, PARI/GP gave Galois group A₃,
discriminant 39601, and certified class number one. Both 2 and 3 were
inert and unramified. At 3 the two fundamental units raised to 26 each
had difference from one of prime ideal valuation two. The torsion unit
−1 also has 26th power equal to one. The residue multiplicative group
has order 26, and taking the 26th power preserves valuation one for
units congruent to one modulo the prime over 3. At 2 the unit −1 has
difference from one of valuation one.
-/
theorem main :
    ∀ (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K],
    Module.finrank ℚ K = 3 → NumberField.classNumber K = 1 →
    ∀ (p : ℕ), p.Prime → (¬ (p : ℤ) ∣ NumberField.discr K) →
    ∀ (P : Ideal (NumberField.RingOfIntegers K)),
    P.IsPrime → P.LiesOver (Ideal.span ({(p : ℤ)} : Set ℤ)) →
    ∃ ε : (NumberField.RingOfIntegers K)ˣ,
      P ∣ Ideal.span { (ε : NumberField.RingOfIntegers K) - 1 } ∧
      ¬ P ^ 2 ∣ Ideal.span { (ε : NumberField.RingOfIntegers K) - 1 } := by
  sorry

end OMA.S_mo_233292
