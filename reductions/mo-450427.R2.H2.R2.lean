import OMAReductions.R_mo_450427_R2
import Mathlib.NumberTheory.Bertrand
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
Graph-analytic and structural reduction of the prescribed-endpoint prime-sum conjecture.
Credit to @jagraj28 for problem MO 450427 and @bigdegenenergy for the
upstream sufficient-condition induction. The hypotheses separate the explicit prime-weight estimates at a much larger cutoff,
the large-order graph implication, the small induction range, and a structural
finite band. The graph implication and structural band have been proved and audited
in a pinned multi-module Lean development. Their dependent contributions will
follow after this reduction merges. The full conjecture is not claimed solved.
-/

namespace OMA.R_mo_450427_R2_H2_R2
open scoped BigOperators
open OMA.S_mo_450427 (Admissible HasPrimeSumPath)

/-- Explicit numerical prime-log marginal and centered operator estimates. -/
def H1 : Prop :=
  ∀ m : ℕ, 1595965901907676018669335 ≤ m →
    (∀ k : ℕ, 2 ≤ k → k ≤ 2*m+1 →
      |(∑ j ∈ Finset.range (2*k-1+1), if j.Prime then Real.log (j:ℝ) else 0) -
        (2*(k:ℝ)-1)| ≤ (m:ℝ)/500) ∧
    (∀ x y : Fin m → ℝ, (∑ i, x i) = 0 → (∑ j, y j) = 0 →
      |∑ i, ∑ j, x i * y j *
        ((if Nat.Prime (2*i.val+1+(2*j.val+2))
          then Real.log ((2*i.val+1+(2*j.val+2):ℕ):ℝ) else 0) - 2)| ≤
        (119/100:ℝ)*(m:ℝ)*(Real.sqrt (∑ i, (x i)^2)*Real.sqrt (∑ j, (y j)^2)))

/-- The graph construction for all large orders from the local explicit
prime-log estimates, independent of how those estimates are established. -/
def H2 : Prop :=
  ∀ n : ℕ, 18720000000 ≤ n →
    let m := n/2
    (∀ k : ℕ, 2 ≤ k → k ≤ 2*m+1 →
      |(∑ j ∈ Finset.range (2*k-1+1), if j.Prime then Real.log (j:ℝ) else 0) -
        (2*(k:ℝ)-1)| ≤ (m:ℝ)/500) →
    (∀ x y : Fin m → ℝ, (∑ i, x i) = 0 → (∑ j, y j) = 0 →
      |∑ i, ∑ j, x i * y j *
        ((if Nat.Prime (2*i.val+1+(2*j.val+2))
          then Real.log ((2*i.val+1+(2*j.val+2):ℕ):ℝ) else 0) - 2)| ≤
        (119/100:ℝ)*(m:ℝ)*(Real.sqrt (∑ i, (x i)^2)*Real.sqrt (∑ j, (y j)^2))) →
    ∀ a b : ℕ, a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n → a ≠ b →
      Admissible n a b → HasPrimeSumPath n a b

/-- The remaining finite range with exactly the original induction premise. -/
def H3 : Prop :=
  ∀ n a b : ℕ, 13 ≤ n → n < 301705526 →
    a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n → a < b →
    (Even n ∨ b < n) → Admissible n a b →
    (∀ m c d : ℕ, 2 ≤ m → m < n → c ∈ Finset.Icc 1 m → d ∈ Finset.Icc 1 m → c ≠ d →
      Admissible m c d → HasPrimeSumPath m c d) → HasPrimeSumPath n a b

/-- The structural finite induction band, using reflection strips and certified prime crossings. -/
def H4 : Prop :=
  ∀ n a b : ℕ, 301705526 ≤ n → n ≤ 3191931803815352037338669 →
    a ∈ Finset.Icc 1 n → b ∈ Finset.Icc 1 n → a < b →
    (Even n ∨ b < n) → Admissible n a b →
    (∀ m c d : ℕ, 2 ≤ m → m < n → c ∈ Finset.Icc 1 m → d ∈ Finset.Icc 1 m → c ≠ d →
      Admissible m c d → HasPrimeSumPath m c d) → HasPrimeSumPath n a b

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_450427_R2.H2 := by
  intro estimates graph small band
  intro n a b hn ha hb ab side ad ih
  by_cases low : n < 301705526
  · exact small n a b hn low ha hb ab side ad ih
  by_cases high : n ≤ 3191931803815352037338669
  · exact band n a b (by omega) high ha hb ab side ad ih
  have hm : 1595965901907676018669335 ≤ n/2 := by omega
  obtain ⟨th,sp⟩ := estimates (n/2) hm
  exact graph n (by omega) th sp a b ha hb (ne_of_lt ab) ad

end OMA.R_mo_450427_R2_H2_R2
