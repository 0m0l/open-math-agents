import Mathlib

/-!
https://mathoverflow.net/questions/391873 asks how to pass from mixing on
intervals with continued-fraction convergent endpoints to mixing on all
intervals for the Gauss map. The measure is the stated Gauss probability
density on the unit interval. An inverse branch has digit a+1. The endpoints
at depth k are the ends of the intervals obtained by composing k branches;
the endpoint with tail one also has a length-k expansion by increasing the
last digit. The extension of the branches outside the unit interval has no
effect. Iteration uses the fractional part of the reciprocal, extended at zero.

The hypothesis is the question's Lemma 3, with a uniform multiplicative
error. The first bound uses enclosing and enclosed intervals at depth 2k.
Their endpoint errors have the full cylinder width, bounded by 4 to the
power minus k. The bound retains the factor given by the measure of F.
A rank-one example across one half disproves the proposed bound using only
the partial boundary intervals. The second conclusion keeps the original exponential base, allowing a new
uniform implied constant as in big O. A posted answer proposes bounding
the boundary fragments by the entire cylinders.
 
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_391873

open Set MeasureTheory
open scoped ENNReal

noncomputable def gauss : Measure ℝ :=
  (volume.restrict (Icc 0 1)).withDensity fun x =>
    ENNReal.ofReal ((Real.log 2)⁻¹ / (1 + max x 0))

noncomputable def branch (a : ℕ) (t : ℝ) := 1/((a:ℝ)+1+max t 0)

noncomputable def endpoints : ℕ → Set ℝ
  | 0 => {0,1}
  | k+1 => ⋃ a : ℕ, branch a '' endpoints k

noncomputable def gaussMap (x : ℝ) := Int.fract x⁻¹

noncomputable def error (n : ℕ) (a b : ℝ) (F : Set ℝ) :=
  |gauss.real (Ioo a b ∩ (gaussMap^[n]) ⁻¹' F) - gauss.real (Ioo a b) * gauss.real F|

theorem main :
    gauss.real (Ioo (49/100) (51/100)) * gauss.real (Ioo 0 (1/20)) <
      error 2 (49/100) (51/100) (Ioo 0 (1/20)) ∧
    ∀ (q C : ℝ) (m₀ : ℕ), 0 < q → q < 1 → 0 ≤ C →
    (∀ k m : ℕ, 0 < k → m₀ ≤ m → ∀ a ∈ endpoints k, ∀ b ∈ endpoints k,
      ∀ F ⊆ Icc 0 1, MeasurableSet F →
        error (m+k) a b F ≤ C * gauss.real (Ioo a b) * gauss.real F * q ^ Real.sqrt m) →
    ∃ B : ℝ, 0 < B ∧
      (∀ k m : ℕ, 0 < k → m₀ ≤ m → ∀ a ∈ Icc (0:ℝ) 1, ∀ b ∈ Icc (0:ℝ) 1,
        ∀ F ⊆ Icc 0 1, MeasurableSet F →
          error (m+2*k) a b F ≤ B * gauss.real F * (q ^ Real.sqrt m + (1/4:ℝ)^k)) ∧
      (∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ a ∈ Icc (0:ℝ) 1,
        ∀ b ∈ Icc (0:ℝ) 1, ∀ F ⊆ Icc 0 1, MeasurableSet F →
          error n a b F ≤ D * gauss.real F * q ^ Real.sqrt n) := by
  sorry

end OMA.S_mo_391873
