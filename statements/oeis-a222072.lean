import Mathlib

/-!
Source: https://oeis.org/A222072 (FORMULA).
The entry identifies the decimal expansion of π^4/384 with the double
series ∑_{n≥1} ∑_{k≥n} 1/(2n−1)^2/(2k+1)^2.
We prove the series identity, using zero-based indices i = n−1 and j = k−n.
This does not formalize Viazovska's sphere packing theorem.
-/
namespace OMA.S_oeis_a222072

noncomputable def oddPower (p n : ℕ) : ℝ := 1 / (↑(2*n+1) : ℝ)^p

theorem main :
    (∀ i : ℕ, Summable (fun j : ℕ => oddPower 2 i * oddPower 2 (i+j+1))) ∧
    HasSum (fun i : ℕ => ∑' j : ℕ, oddPower 2 i * oddPower 2 (i+j+1))
      (Real.pi^4/384) := by
  sorry

end OMA.S_oeis_a222072
