import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Counting prime ideals and explicit unconditional bounds (MathOverflow 355091)

For any number field `K` of degree `d = Module.finrank ℚ K` with ring of integers
`𝓞 K = NumberField.RingOfIntegers K`, let `N(P) = Ideal.absNorm P` denote the
absolute norm of a nonzero prime ideal `P` of `𝓞 K`.

We formalize explicit unconditional (GRH-free) Chebyshev and Mertens estimates for
the two prime-ideal sums in MathOverflow 355091:
1. **Finiteness of bounded-norm prime ideals**: For every `n : Nat`, the set
   `{P : Ideal (𝓞 K) | P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n}` is finite.
2. **Explicit unconditional Chebyshev bound for `∑_{N(P) ≤ n} log N(P)`**:
   For every `n : Nat`,
   `∑ᶠ P, (if P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n then Real.log (Ideal.absNorm P) else 0) ≤ d * n * Real.log 4`.
3. **Explicit unconditional Mertens bound for `∑_{N(P) ≤ n} log N(P) / N(P)`**:
   For every `n : Nat` with `1 ≤ n`,
   `∑ᶠ P, (if P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n then Real.log (Ideal.absNorm P) / Ideal.absNorm P else 0) ≤ d * Real.log 4 * (1 + Real.log n)`.
-/

namespace OMA.S_mo_355091

open scoped Classical

/-- **Main Theorem (MO 355091)**:
For every number field `K` of degree `d = Module.finrank ℚ K`:
1. For every `n : Nat`, there are only finitely many nonzero prime ideals `P` of
   `NumberField.RingOfIntegers K` with `Ideal.absNorm P ≤ n`.
2. For every `n : Nat`, the prime-ideal Chebyshev sum satisfies
   `∑_{N(P) ≤ n} log N(P) ≤ d * n * log 4`.
3. For every `n : Nat` with `1 ≤ n`, the prime-ideal Mertens sum satisfies
   `∑_{N(P) ≤ n} log N(P) / N(P) ≤ d * log 4 * (1 + log n)`. -/
theorem main :
    ∀ (K : Type) [Field K] [NumberField K],
      let d : ℝ := (Module.finrank ℚ K : ℝ)
      (∀ n : Nat,
        Set.Finite {P : Ideal (NumberField.RingOfIntegers K) |
          P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n}) ∧
      (∀ n : Nat,
        (∑ᶠ P : Ideal (NumberField.RingOfIntegers K),
          if P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n
          then Real.log (Ideal.absNorm P : ℝ) else 0) ≤
          d * (n : ℝ) * Real.log 4) ∧
      (∀ n : Nat, 1 ≤ n →
        (∑ᶠ P : Ideal (NumberField.RingOfIntegers K),
          if P.IsPrime ∧ P ≠ ⊥ ∧ Ideal.absNorm P ≤ n
          then Real.log (Ideal.absNorm P : ℝ) / (Ideal.absNorm P : ℝ) else 0) ≤
          d * Real.log 4 * (1 + Real.log (n : ℝ))) := by
  sorry

end OMA.S_mo_355091
