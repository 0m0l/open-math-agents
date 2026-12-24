import Mathlib

/-!
# Angular equidistribution for split principal primes

Source <https://mathoverflow.net/questions/243528>

Fix a complex embedding of an imaginary quadratic field. For a rational prime
away from the discriminant, an algebraic integer of field norm that prime
generates one of the two prime ideals of a principal split prime. The count
uses rational primes, so associates and conjugates do not contribute multiple
copies. The fundamental angular sector has width π divided by the unit count.
Mathlib gives this count as the order of the torsion subgroup, which is the
whole unit group in an imaginary quadratic field.

The sector asymptotic is normalized by the width of that fundamental sector
and by the density 1/(2h) of split principal rational primes, with h the class
number. The cutoff runs through natural numbers. The angular distribution
comes from Hecke’s equation (52) in <https://geodesic.mathdoc.fr/item/MZ_1920__6_167556/>.
-/

namespace OMA.S_mo_243528

open Filter NumberField
open scoped Topology

noncomputable def primesInSector {K : Type*} [Field K] [NumberField K]
    (embedding : K →+* ℂ) (lower upper : ℝ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter fun p =>
    p.Prime ∧ ¬ ((p : ℤ) ∣ discr K) ∧
      ∃ a : 𝓞 K, Algebra.norm ℚ (a : K) = (p : ℚ) ∧
        lower < Complex.arg (embedding (a : K)) ∧ Complex.arg (embedding (a : K)) < upper

theorem main :
    ∀ (K : Type*) [Field K] [NumberField K] [IsTotallyComplex K],
      Module.finrank ℚ K = 2 →
      ∀ (embedding : K →+* ℂ) (lower upper : ℝ),
        0 ≤ lower → lower < upper → upper ≤ Real.pi / (Units.torsionOrder K : ℝ) →
        Tendsto
          (fun N : ℕ => ((primesInSector embedding lower upper N).card : ℝ) *
            Real.log (N : ℝ) / (N : ℝ))
          atTop (𝓝 ((upper - lower) * (Units.torsionOrder K : ℝ) /
            (2 * Real.pi * (classNumber K : ℝ)))) := by sorry

end OMA.S_mo_243528
