import Mathlib

/-! # Is something known about the third term in Weyl law?
https://mathoverflow.net/questions/378132

For the Dirichlet square of side π the separated modes indexed by positive
integers i,j have eigenvalue i²+j². No constant third term with o(1)
remainder is possible. -/
namespace OMA.S_mo_378132
noncomputable def count (x : ℝ) : ℕ :=
  (((Finset.Icc 1 (⌊Real.sqrt x⌋₊)).product (Finset.Icc 1 (⌊Real.sqrt x⌋₊))).filter (fun p => (p.1 : ℝ)^2 + (p.2 : ℝ)^2 ≤ x)).card

theorem main : ∀ c : ℝ, ¬ Filter.Tendsto (fun x : ℝ => (count x : ℝ) - (Real.pi / 4 * x - Real.sqrt x + c)) Filter.atTop (nhds 0) := by sorry
end OMA.S_mo_378132
