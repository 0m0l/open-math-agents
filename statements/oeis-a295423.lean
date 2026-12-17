import Mathlib

/-!
# Even sizes of middle parts in the symmetric representation of sigma

Hartmut F. W. Höft posed the occurrence question in A295423 in 2018.
Theorem 2 and the Corollary describe the self-conjugate central divisor block,
and Theorem 3 gives the component-area formula, in Höft,
*Theorems Relating to Conjectures by Omar E. Pol* (2026-03-21).
The ordered factor-2-dense divisor aggregation was tabulated by Peter Munn,
and the symmetric representation of sigma was introduced by Omar E. Pol.
https://oeis.org/A295423 and https://oeis.org/A237270/a237270_4.pdf
-/

namespace OMA.S_oeis_a295423

/-- In the symmetric representation of sigma, a component corresponds to a maximal
factor-2-dense block of divisors. The central block has endpoints interchanged by
the involution d ↦ n/d, so an endpoint pair l,h determines the integer n=l*h.
The three divisor conditions express the two exterior gaps and interior connectivity. -/
def CentralBlock (l h : ℕ) : Prop :=
  0 < l ∧ l ≤ h ∧
  (∀ d ∈ (l*h).divisors, d < l → 2*d < l) ∧
  (∀ d ∈ (l*h).divisors, h < d → 2*h < d) ∧
  (∀ d ∈ (l*h).divisors, l ≤ d → d < h →
    ∃ e ∈ (l*h).divisors, d < e ∧ e ≤ 2*d ∧ e ≤ h)

/-- The reflected block coincides with the central block, hence its geometric area
is the sum of its divisors, by the symmetric-representation component formula. -/
def blockArea (l h : ℕ) : ℕ :=
  ∑ d ∈ (l*h).divisors.filter (fun d => l ≤ d ∧ d ≤ h), d

def Occurs (s : ℕ) : Prop :=
  ∃ l h : ℕ, CentralBlock l h ∧ blockArea l h = s

/-- Höft's conjectured classification of all positive even middle component sizes. -/
theorem main : ∀ s : ℕ, 0 < s → Even s →
    (Occurs s ↔ s ∉ ([2, 4, 6, 10, 14] : List ℕ)) := by
  sorry

end OMA.S_oeis_a295423
