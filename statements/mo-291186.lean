import Mathlib

/-!
Source: https://mathoverflow.net/questions/291186

Q2 asks whether a negative F(x) can have positive V(x). Here
F(x) = li(√x)/(li(x) - π(x)), with π counting primes at most x and li the
principal-value logarithmic integral. We use the exact real expression
for V from equation (10a) of Stoll and Demichel, DOI 10.1090/S0025-5718-2011-02477-4,
rather than the truncated numerical estimates in their tables. The
logarithmic integral is anchored at its standard convergent series at 2.
Both ratios must be defined. Q1 gives no definition of an extreme dip.
-/

namespace OMA.S_mo_291186

open MeasureTheory Set
open scoped BigOperators Interval

noncomputable def liTerm (n : ℕ) : ℝ :=
  Real.log 2 ^ (n + 1) / ((n + 1 : ℕ) * (n + 1).factorial : ℕ)

noncomputable def li (x : ℝ) : ℝ :=
  Real.eulerMascheroniConstant + Real.log (Real.log 2) + (∑' n, liTerm n) +
    ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹

noncomputable def piCount (x : ℝ) : ℝ := Nat.primeCounting ⌊x⌋₊

noncomputable def cutoff (x : ℝ) : ℕ := ⌊Real.log x / Real.log 2⌋₊

noncomputable def root (x : ℝ) (n : ℕ) : ℝ := x ^ (n : ℝ)⁻¹

noncomputable def muWeight (n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n : ℝ) / n

noncomputable def tail (t : ℝ) : ℝ :=
  (t * (t ^ 2 - 1) * Real.log t)⁻¹

noncomputable def trivialTerm (x : ℝ) : ℝ :=
  (∫ t in Ioi x, tail t) - Real.log 2

noncomputable def primePowerTerm (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico 2 (cutoff x + 1), -muWeight n * li (root x n)

noncomputable def correction (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Ico 1 (cutoff x + 1), muWeight n * trivialTerm (root x n)

noncomputable def F (x : ℝ) : ℝ := li (Real.sqrt x) / (li x - piCount x)

noncomputable def V (x : ℝ) : ℝ :=
  (li x - piCount x + correction x) / primePowerTerm x - 1

theorem main :
    ∃ x : ℝ, 1 < x ∧ li x - piCount x ≠ 0 ∧ primePowerTerm x ≠ 0 ∧
      F x < 0 ∧ 0 < V x := by
  sorry

end OMA.S_mo_291186
