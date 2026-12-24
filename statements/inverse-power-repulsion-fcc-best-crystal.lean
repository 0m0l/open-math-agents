import Mathlib

/-!
# Do atoms repelling by an inverse power law always prefer the fcc crystal?

Sources: https://arxiv.org/abs/1504.01153, https://arxiv.org/abs/2609.17356, https://arxiv.org/abs/2107.14020
Problem page: https://lefttosolve.com/chemistry/p/inverse-power-repulsion-fcc-best-crystal
Credit: @nlhoahiep

Fix `s > 3`. A periodic configuration in `ℝ³` is `X = ⋃_{i=1}^m (x_i + Λ)` with `Λ = g ℤ³` for an invertible matrix
`g`, `m ≥ 1`, and `x_1, …, x_m` distinct modulo `Λ`. Its density is `m / |det g|` and its energy per particle is
`E_s(X) = (1/m) ∑_i ∑_{y ∈ X ∖ {x_i}} |x_i - y|^(-s)`. Let `F = {2^(-1/3) (a, b, c) : a + b + c even}`, the fcc lattice
of density 1. Question: is `E_s(X) ≥ E_s(F)` for every `s > 3` and every periodic `X` of density 1?

Formalisation: points are in `Fin 3 → ℝ` with the Euclidean length `√(∑ u_k²)`. A point of `X` is `x_j + g v`,
`v ∈ ℤ³`, uniquely since the `x_j` are distinct modulo `Λ`, so the inner sum is a sum over `(j, v)` with
`x_j + g v ≠ x_i`. `E_s(F)` is the sum of `|p|^(-s)` over the nonzero points `p` of `F`. The sums converge for `s > 3`.
-/

namespace OMA.S_inverse_power_repulsion_fcc_best_crystal

/-- The Euclidean length of a vector of `ℝ³`. -/
noncomputable def len (u : Fin 3 → ℝ) : ℝ := Real.sqrt (∑ k, u k ^ 2)

/-- The point `g v` of `Λ = g ℤ³`. -/
noncomputable def latticePoint (g : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℤ) : Fin 3 → ℝ :=
  g.mulVec fun k => (v k : ℝ)

/-- `E_s(X)` for `X = ⋃_i (x_i + g ℤ³)`. -/
noncomputable def energy {m : ℕ} (s : ℝ) (g : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin m → Fin 3 → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i, ∑' q : Fin m × (Fin 3 → ℤ),
    if x q.1 + latticePoint g q.2 = x i then 0 else len (x i - (x q.1 + latticePoint g q.2)) ^ (-s)

/-- `E_s(F)` for the fcc lattice of density 1. -/
noncomputable def fccEnergy (s : ℝ) : ℝ :=
  ∑' v : Fin 3 → ℤ, if v = 0 ∨ Odd (v 0 + v 1 + v 2) then 0
    else len (fun k => (2 : ℝ) ^ (-(1 / 3 : ℝ)) * (v k : ℝ)) ^ (-s)

/-- Every periodic configuration of density 1 has inverse-power energy at least that of fcc. -/
theorem main : ∀ s : ℝ, 3 < s → ∀ (m : ℕ) (g : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin m → Fin 3 → ℝ),
    1 ≤ m → g.det ≠ 0 →
    (∀ i j, i ≠ j → ∀ v : Fin 3 → ℤ, x i ≠ x j + latticePoint g v) →
    (m : ℝ) / |g.det| = 1 →
    fccEnergy s ≤ energy s g x := by
  sorry

end OMA.S_inverse_power_repulsion_fcc_best_crystal
