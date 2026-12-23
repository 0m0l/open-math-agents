import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.Tactic.LinearCombination

/-!
# OEIS A260481

Let $x_0=1$ and $x_{n+1}=(x_n+\sqrt{x_n^2+4})/2$. The entry gives the field
discriminants of $\mathbb Q(x_n)$ and conjectures that for every $n\ge 1$,
the square of the $n$th discriminant divides the next one.

https://oeis.org/A260481
-/

namespace OMA.S_oeis_a260481

noncomputable def x : ℕ → ℝ
  | 0 => 1
  | n + 1 => (x n + Real.sqrt ((x n)^2 + 4)) / 2

noncomputable def K (n : ℕ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {x n}

noncomputable instance (n : ℕ) : NumberField (K n) where
  to_finiteDimensional := by
    apply IntermediateField.adjoin.finiteDimensional
    induction n with
    | zero => exact isIntegral_one
    | succ n ih =>
      have hs : IsIntegral ℚ (Real.sqrt ((x n)^2 + 4)) := by
        apply IsIntegral.of_pow (n := 2) (by decide)
        rw [Real.sq_sqrt (by positivity)]
        exact (ih.pow 2).add (isIntegral_natCast 4)
      rw [x, div_eq_mul_inv]
      apply (ih.add hs).mul
      simpa only [map_inv₀, map_ofNat] using
        (isIntegral_algebraMap (R := ℚ) (A := ℝ) (x := (2 : ℚ)⁻¹))

theorem main : ∀ n : ℕ, 1 ≤ n →
    NumberField.discr (K n) ^ 2 ∣ NumberField.discr (K (n + 1)) := by
  sorry

end OMA.S_oeis_a260481
