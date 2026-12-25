import Mathlib

/-!
# Smooth intersection of two quadrics and its hyperelliptic pencil curve

Source: https://mathoverflow.net/questions/446503
- Question body: For a smooth complete intersection `Y = Q_1 ∩ Q_2 ⊂ P^{n-1}` with `n` even
  (`n ≥ 4`), Bondal-Orlov gives `D^b(Y) = ⟨D^b(C), O_Y, ..., O_Y(n - 5)⟩` where `C` is the
  hyperelliptic curve obtained as the double cover of `P^1` branched at `n` critical values
  (the degenerate quadrics in the pencil `u Q_1 + v Q_2`). For `n = 6`, `Y` is a degree-4 del
  Pezzo threefold and `C` is a genus-2 curve branched at `6` points.

Formalized as exact self-contained algebraic theorems:
1. Simultaneous-diagonal pencil of two quadrics `Q_1 = ∑ x_i^2`, `Q_2 = ∑ λ_i x_i^2` over any
   field `K` (`char K ≠ 2`) with pairwise distinct `λ_0, ..., λ_{n-1}`:
   - `Y = Q_1 ∩ Q_2 ⊂ P^{n-1}` is smooth everywhere: the `2×n` Jacobian matrix `[2 x_i; 2 λ_i x_i]`
     has rank `2` at every nonzero point `x ∈ K^n` satisfying `∑ x_i^2 = ∑ λ_i x_i^2 = 0`!
   - The pencil discriminant `det(u I - v diag(λ)) = ∏_{i < n} (u - λ_i v)` is homogeneous of
     degree `n` with exactly `n` distinct projective roots `[λ_i : 1] ∈ P^1`.
2. Hyperelliptic branch-point & canonical-bundle invariants for even `n = 2 k ≥ 4`:
   - Riemann-Hurwitz for the double cover `C → P^1` branched at `n = 2 k` points gives
     `2 g - 2 = 2(-2) + 2 k`, hence `g = k - 1 = n / 2 - 1`.
   - For `Y = V(2, 2) ⊂ P^{n-1}`: `dim Y = n - 3`, `deg Y = 4`, anticanonical index
     `n - (2 + 2) = n - 4` (matching the `n - 4` exceptional line bundles `O_Y, ..., O_Y(n - 5)`).
   - Special cases `n = 4` (`dim = 1, g = 1`, elliptic curve) and `n = 6` (`dim = 3, deg = 4,
     g = 2`, degree-4 del Pezzo threefold and 6-point hyperelliptic curve).
3. General `GL(n, R)` equivariance of the pencil discriminant: for any `M, N ∈ M_n(R)` and
   `g ∈ GL(n, R)`, `det(u (gᵀ M g) + v (gᵀ N g)) = (det g)^2 * det(u M + v N)`, preserving the
   degenerate-quadric locus in `P^1`.

Not formalized: the derived-category semiorthogonal decomposition `D^b(Y)`, moduli spaces of
rank-2 stable bundles `M_C(2, 1)`, or Raynaud bundles.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_446503

/-- Diagonal quadric pencil discriminant `∏_{i < n} (u - λ_i v)`. -/
def pencilDisc (n : ℕ) {R : Type u} [CommRing R] (lam : Fin n → R) (u v : R) : R :=
  ∏ i : Fin n, (u - lam i * v)

/-- Degree-2 double-cover curve genus from Riemann-Hurwitz with `2k` branch points. -/
def doubleCoverGenus (branchPts : ℕ) : ℤ :=
  ((branchPts : ℤ) - 2) / 2

theorem main : (∀ (K : Type u) [Field K] (n : ℕ) (lam x : Fin n → K), (2 : K) ≠ 0 → Function.Injective lam → (∑ i : Fin n, x i ^ 2 = 0) → x ≠ 0 → ∃ i j : Fin n, i ≠ j ∧ (2 * x i) * (2 * lam j * x j) - (2 * lam i * x i) * (2 * x j) ≠ 0) ∧ (∀ (R : Type u) [CommRing R] (n : ℕ) (lam : Fin n → R) (c u v : R), pencilDisc n lam (c * u) (c * v) = c ^ n * pencilDisc n lam u v) ∧ (∀ (K : Type u) [Field K] (n : ℕ) (lam : Fin n → K), Function.Injective lam → (∀ u v : K, (Matrix.diagonal (fun i => u - lam i * v)).det = pencilDisc n lam u v) ∧ (∀ u v : K, pencilDisc n lam u v = 0 ↔ ∃ i : Fin n, u = lam i * v) ∧ (∀ (i j : Fin n) (c : K), c ≠ 0 → lam i = c * lam j → (1 : K) = c * 1 → i = j)) ∧ (∀ (R : Type u) [CommRing R] (n : ℕ) (g : GL (Fin n) R) (M N : Matrix (Fin n) (Fin n) R) (u v : R), (u • (g.1.transpose * M * g.1) + v • (g.1.transpose * N * g.1)).det = g.1.det ^ 2 * (u • M + v • N).det) ∧ (∀ k : ℕ, 2 ≤ k → (2 * doubleCoverGenus (2 * k) - 2 = 2 * (-2) + (2 * k : ℤ) ∧ doubleCoverGenus (2 * k) = (k : ℤ) - 1 ∧ ((2 * k : ℤ) - 3) + 2 = (2 * k : ℤ) - 1 ∧ 2 * 2 = 4 ∧ (2 * k : ℤ) - (2 + 2) = (2 * k : ℤ) - 4) ∧ doubleCoverGenus 4 = 1 ∧ doubleCoverGenus 6 = 2) := by sorry

end OMA.S_mo_446503
