import Mathlib

/-! # Johnson-Lindenstrauss over torus?
Source: https://mathoverflow.net/questions/429876
The direct torus analogue uses flat product geodesic distance and unit period in
both source and target, with dimension bounded independently of the ambient dimension.
The usual JL dimension bound is interpreted as an upper bound. -/
namespace OMA.S_mo_429876

abbrev Tor (d : ℕ) := Fin d → AddCircle (1 : ℝ)

noncomputable def rho {d : ℕ} (x y : Tor d) : ℝ :=
  Real.sqrt (∑ j, (dist (x j) (y j)) ^ 2)

/-- A universal JL dimension bound for unit flat tori. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ (m N : ℕ), 2 ≤ m → ∀ ε : ℝ, 0 < ε → ε < 1 →
    ∀ x : Fin m → Tor N, ∃ n : ℕ, n ≤ ⌈C * Real.log m / ε^2⌉₊ ∧
    ∃ f : Tor N → Tor n, ∀ i j,
      (1-ε) * rho (x i) (x j) ≤ rho (f (x i)) (f (x j)) ∧
      rho (f (x i)) (f (x j)) ≤ (1+ε) * rho (x i) (x j) := by sorry

end OMA.S_mo_429876
