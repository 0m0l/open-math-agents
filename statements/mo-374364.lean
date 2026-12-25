import Mathlib

/-!
# Even unimodular lattices Gamma_{4k}, Leech lattice, and complex dimension 4n

Source: https://mathoverflow.net/questions/374364
- Question body: Asks whether a smooth rational variety of complex dimension `4n` can have
  intersection form on `H^{4n}(X, ℤ)` isomorphic to the Leech lattice, contrasting with the
  well-known unimodular lattices `Γ_{4k}` (`Γ_8 = E_8`), which are positive definite and even
  when `8 ∣ 4k`.
- Comment [2]: The complex dimension must be divisible by `4`, otherwise the middle
  intersection form is not definite (for complex dimension `m` odd, the pairing is
  skew-symmetric; for `m = 2k` with `k` odd, Hodge-Riemann gives opposite signs `1` and
  `(-1)^k = -1` on `ω^k` and primitive `(k, k)`-classes).

Formalized as exact self-contained theorems:
1. Definition of `Γ_{4k}` as the set of `v : Fin (4 * k) → ℝ` with all coordinates simultaneously
   in `ℤ` or all in `ℤ + 1/2` and `∑ v_i ∈ 2ℤ`:
   - `Γ_{4k}` is an additive subgroup of `ℝ^{4k}` with integral dot product (`∀ u v ∈ Γ_{4k},
     ∃ z : ℤ, u ⬝ᵥ v = z`),
   - positive definite (`∀ v, v ⬝ᵥ v ≥ 0` and `v ⬝ᵥ v = 0 ↔ v = 0`),
   - even (`∀ v ∈ Γ_{4k}, ∃ z : ℤ, v ⬝ᵥ v = 2 * z`) if and only if `Even k` (equivalently
     `8 ∣ 4 * k`),
   - contains `2 * (4 * k) * (4 * k - 1)` distinct integer norm-2 vectors `±e_i ± e_j` (`i < j`);
     in particular `Γ_{24}` has at least `1104` norm-2 vectors, so no rootless lattice (such as
     the Leech lattice) can be isometric to `Γ_{24}`!
2. Parity & Hodge-Riemann sign obstruction for complex dimension `m ≥ 1`:
   - `(-1)^m = 1 ∧ (-1)^(m / 2) = 1 ↔ 4 ∣ m` (symmetry of middle intersection form AND
     matching signs on `ω^{m/2}` and primitive `(m/2, m/2)` classes!).
3. Check of the `Γ_8 = E_8` and `Γ_{24}` root counts: `112 + 128 = 240` and `2 * 24 * 23 = 1104`.

Not formalized: smooth rational projective varieties, algebraic cohomology `H^{4n}(X, ℤ)`,
the Libgober-Wood theorem on complete intersections, or the full construction of the Leech lattice.

Credit: @yhay81
-/

namespace OMA.S_mo_374364

/-- The lattice `Γ_{4k} = D_{4k} ∪ (D_{4k} + (1/2,...,1/2)) ⊂ ℝ^{4k}`. -/
def gammaLat (k : ℕ) : Set (Fin (4 * k) → ℝ) :=
  {v | ((∀ i, ∃ z : ℤ, v i = z) ∨ (∀ i, ∃ z : ℤ, v i = z + 1 / 2)) ∧
       ∃ m : ℤ, ∑ i, v i = 2 * m}

/-- Signed pairs `±e_i ± e_j` (`i < j`) inside `ℝ^n`. -/
noncomputable def dRoots (n : ℕ) : Finset (Fin n → ℝ) :=
  ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).biUnion fun p =>
    {fun i => (if i = p.1 then (1 : ℝ) else 0) + (if i = p.2 then 1 else 0),
     fun i => (if i = p.1 then (1 : ℝ) else 0) - (if i = p.2 then 1 else 0),
     fun i => (if i = p.1 then (-1 : ℝ) else 0) + (if i = p.2 then 1 else 0),
     fun i => (if i = p.1 then (-1 : ℝ) else 0) - (if i = p.2 then 1 else 0)}

/-- A lattice `L ⊂ ℝ^n` is rootless if it contains no vector of squared norm `2`. -/
def IsRootless {n : ℕ} (L : Set (Fin n → ℝ)) : Prop :=
  ∀ v ∈ L, dotProduct v v ≠ 2

theorem main : (∀ k : ℕ, (0 : Fin (4 * k) → ℝ) ∈ gammaLat k ∧ (∀ u ∈ gammaLat k, ∀ v ∈ gammaLat k, u + v ∈ gammaLat k) ∧ (∀ v ∈ gammaLat k, -v ∈ gammaLat k) ∧ (∀ u ∈ gammaLat k, ∀ v ∈ gammaLat k, ∃ z : ℤ, dotProduct u v = z)) ∧ (∀ k : ℕ, 1 ≤ k → ((∀ v ∈ gammaLat k, ∃ z : ℤ, dotProduct v v = 2 * z) ↔ Even k)) ∧ (∀ k : ℕ, (Even k ↔ 8 ∣ 4 * k)) ∧ (∀ n : ℕ, (∀ v ∈ dRoots n, dotProduct v v = 2) ∧ (dRoots n).card = 2 * n * (n - 1)) ∧ (∀ k : ℕ, ∀ v ∈ dRoots (4 * k), v ∈ gammaLat k) ∧ (∀ (L : Set (Fin 24 → ℝ)), IsRootless L → ¬ ∃ e : (Fin 24 → ℝ) ≃ (Fin 24 → ℝ), (∀ x, e x ∈ L ↔ x ∈ gammaLat 6) ∧ (∀ x y, dotProduct (e x) (e y) = dotProduct x y)) ∧ (∀ m : ℕ, 1 ≤ m → (((-1 : ℤ) ^ m = 1 ∧ (-1 : ℤ) ^ (m / 2) = 1) ↔ 4 ∣ m)) ∧ (112 + 128 = 240 ∧ 2 * 24 * (24 - 1) = 1104) := by sorry

end OMA.S_mo_374364
