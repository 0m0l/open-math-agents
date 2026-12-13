import Mathlib.NumberTheory.PrimeCounting
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# A prime ideal theorem with base exp(1/2)

Source: https://mathoverflow.net/questions/162858

We answer the explicit question asking for a base different from Euler's number
and the integer primes. Retain the primes with even index in the increasing
zero-based list of rational primes. Localize Z by inverting every integer not
divisible by any retained prime. Exactly the retained primes have finite-norm
prime ideals in this domain, each with residue cardinality equal to that prime.

The first conclusion gives the exact counting function at integer arguments.
The second uses the ordinary prime number theorem, as stated in the question,
to establish the requested asymptotic for the resulting domain. The ordinary
prime number theorem is supplied as a hypothesis with its sequence formulation.
The logarithm of the new base is one half. Counting at real arguments gives
the same asymptotic by replacing the argument in the count with its floor.
-/

open Set Ideal Filter
open scoped Topology

namespace OMA.S_mo_162858

noncomputable def retained (i : ℕ) : ℕ := Nat.nth Nat.Prime (2 * i)

def intIdeal (p : ℕ) : Ideal ℤ := Ideal.span {(p : ℤ)}

instance retainedPrimeIdeal (i : ℕ) : (intIdeal (retained i)).IsPrime :=
  Ideal.isPrime_int_iff.mpr (Or.inr ⟨_, Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _, rfl⟩)

noncomputable def denominators : Submonoid ℤ :=
  ⨅ i : ℕ, (intIdeal (retained i)).primeCompl

abbrev D := Localization denominators

noncomputable def norm (P : PrimeSpectrum D) : ℕ := Nat.card (D ⧸ P.asIdeal)

noncomputable def count (x : ℕ) : ℕ :=
  Nat.card {P : PrimeSpectrum D // 0 < norm P ∧ norm P ≤ x}

theorem main :
    Nonempty (IsDomain D) ∧
    (∀ x : ℕ, count x = (Nat.primeCounting x + 1) / 2) ∧
    (∃ b : ℝ, 1 < b ∧ b < 2 ∧ b ≠ Real.exp 1 ∧
      (Tendsto (fun n : ℕ => (Nat.primeCounting n : ℝ) / ((n : ℝ) / Real.log n))
          atTop (𝓝 1) →
       Tendsto (fun n : ℕ => (count n : ℝ) /
          ((n : ℝ) / (Real.log n / Real.log b))) atTop (𝓝 1))) := by
  sorry

end OMA.S_mo_162858
