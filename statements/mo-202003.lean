import Mathlib
/-! # Frequency of fields for which the p-adic regulator vanishes (mod p)
https://mathoverflow.net/questions/202003

Obstruction to Conjecture 3, independent of the values of the regulator: for any
assignment of residues at the odd primes (in particular those for a fixed field),
the proposed weighted prime sum cannot have the asserted asymptotic.
-/
namespace OMA.S_mo_202003
open Filter Topology
noncomputable def weight (R : (p : ℕ) → ZMod p) (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p ∧ R p = 0 then p else 0
noncomputable def total (R : (p : ℕ) → ZMod p) (B : ℕ) : ℝ :=
  ∑ p ∈ Finset.range B, weight R p

theorem main : ∀ R : (p : ℕ) → ZMod p,
    ¬ Tendsto (fun B : ℕ => total R B / ((B : ℝ) / Real.log B)) atTop (𝓝 1) := by sorry
end OMA.S_mo_202003
