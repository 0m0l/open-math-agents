import Mathlib

/-!
# Is hexagonal close packing the ground state of Lennard-Jones atoms in space?

Sources: https://arxiv.org/abs/1504.01153, https://arxiv.org/abs/2611.19696, https://arxiv.org/abs/2107.14020
Problem page: https://lefttosolve.com/chemistry/p/lennard-jones-space-ground-state-hcp
Credit: @nlhoahiep

For `N ≥ 2` distinct points `x_1, …, x_N ∈ ℝ³` let `E_N(x) = ∑_{i<j} (|x_i - x_j|^(-12) - 2 |x_i - x_j|^(-6))`, let
`E_N^min` be its infimum and `e_∞ = lim E_N^min / N`. For `γ > 0` let `H_γ` be the union of
`L_γ = {a (1,0,0) + b (1/2, √3/2, 0) + c (0, 0, γ)}` and `L_γ + (1/2, 1/(2√3), γ/2)`, and
`Z_s(γ) = ∑_{p ∈ H_γ ∖ {0}} |p|^(-s)`. Question: is `e_∞ = -sup_{γ > 0} Z_6(γ)² / (2 Z_12(γ))`, that is, does no
arrangement have a lower energy per atom than the best hexagonal close packing?

Formalisation: the upper bound for `e_∞` is known (hcp itself). `E_N^min` is subadditive, so by Fekete's lemma
`e_∞ = inf_N E_N^min / N`, and the open lower bound says exactly that `E_N(x) ≥ c N` for all `N ≥ 2` and distinct
`x_1, …, x_N`, with `c = -sup_γ Z_6(γ)²/(2 Z_12(γ))`; this is `main`. The supremum is finite (Lennard-Jones is stable).
A point of `H_γ` is written once as a point of `L_γ` plus `0` or the shift, so `Z_s` is a sum over `ℤ³ × Bool`.
-/

namespace OMA.S_lennard_jones_space_ground_state_hcp

/-- `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The Lennard-Jones energy `∑_{i<j} (r^(-12) - 2 r^(-6))`, `r = |x_i - x_j|`. -/
noncomputable def energy {N : ℕ} (x : Fin N → E3) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, (((dist (x i) (x j)) ^ 12)⁻¹ - 2 * ((dist (x i) (x j)) ^ 6)⁻¹)

/-- The point `a (1,0,0) + b (1/2, √3/2, 0) + c (0,0,γ)`, plus `(1/2, 1/(2√3), γ/2)` when `t` is true. -/
noncomputable def hcpPoint (γ : ℝ) (abc : ℤ × ℤ × ℤ) (t : Bool) : E3 :=
  !₂[(abc.1 : ℝ) + (abc.2.1 : ℝ) / 2 + (if t then 1 / 2 else 0),
    (abc.2.1 : ℝ) * Real.sqrt 3 / 2 + (if t then 1 / (2 * Real.sqrt 3) else 0),
    (abc.2.2 : ℝ) * γ + (if t then γ / 2 else 0)]

/-- `Z_s(γ) = ∑_{p ∈ H_γ ∖ {0}} |p|^(-s)`. -/
noncomputable def latticeSum (s γ : ℝ) : ℝ :=
  ∑' q : (ℤ × ℤ × ℤ) × Bool, if q = ((0, 0, 0), false) then 0 else ‖hcpPoint γ q.1 q.2‖ ^ (-s)

/-- The best hcp energy per atom, `-sup_{γ > 0} Z_6(γ)² / (2 Z_12(γ))`. -/
noncomputable def hcpEnergy : ℝ :=
  -sSup {v | ∃ γ : ℝ, 0 < γ ∧ v = latticeSum 6 γ ^ 2 / (2 * latticeSum 12 γ)}

/-- No arrangement of Lennard-Jones atoms has energy per atom below the best hexagonal close packing. -/
theorem main : ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → E3, Function.Injective x →
    hcpEnergy * N ≤ energy x := by
  sorry

end OMA.S_lennard_jones_space_ground_state_hcp
