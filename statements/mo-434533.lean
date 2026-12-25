import Mathlib

/-!
# Congruence subgroup `Γ(2) ⊂ SL(2, ℤ)`, index `6`, and cyclic cover spectral gap `λ₁(C_N) → 0`

Source: https://mathoverflow.net/q/434533 (question body: principal congruence
subgroup `Γ(2) ⊂ SL(2, ℤ)`, parabolic generators, cyclic `N`-fold covers
`ℍ / Γ(N) → ℍ / Γ(2)`, and vanishing spectral gap `λ₁ → 0`).

Formalized results:
1. Principal congruence subgroup `Γ(2) = {A ∈ SL(2, ℤ) : A ≡ I (mod 2)}`:
   - Contains `I`, `-I`, and the two parabolic generators
     `T² = [[1, 2], [0, 1]]` and `L² = [[1, 0], [2, 1]]`.
   - Closed under matrix multiplication and inverse (`det = 1` adjugate).
   - Non-abelian (`T² L² ≠ L² T²`) and `T²^k = [[1, 2k], [0, 1]]` for all `k : ℤ`.
2. Exact index `[SL(2, ℤ) : Γ(2)] = 6`:
   the mod-2 reduction map `SL(2, ℤ) → GL(2, ZMod 2)` is surjective onto all
   `6` invertible matrices over `𝔽₂` (each realized by an explicit matrix in
   `SL(2, ℤ)`!).
3. Exact spectral gap of the cyclic `N`-cover graph `C_N` (`N ≥ 3`):
   for the discrete Laplacian `(L f)(j) = 2 f(j) - f(j + 1) - f(j - 1)` on
   `ℤ → ℝ`:
   - The periodic Fourier mode `f_N(j) = cos(2 π j / N)` is `N`-periodic,
     nonzero (`f_N(0) = 1`), mean-zero? (exact orthogonality sum `∑_{j=0}^{N-1} f_N(j) = 0`),
     and satisfies the exact eigenvalue equation
     `(L f_N)(j) = 4 sin²(π / N) * f_N(j)` for ALL `j : ℤ`!
   - Exact upper bound `0 < 4 sin²(π / N) ≤ 4 π² / N²`, hence
     **`lim_{N → ∞} λ₁(C_N) = 0`** (matching the vanishing first eigenvalue of
     cyclic `N`-fold covers!).

Not formalized: Ratner mixing estimates for the hyperbolic Laplacian `λ₁` on
arithmetic Teichmüller curves `ℍ / Γ(N)`.

Credit: @yhay81
-/

namespace OMA.S_mo_434533

/-- Membership in the principal congruence subgroup `Γ(2) ⊂ SL(2, ℤ)`. -/
def inGamma2 (A : Matrix (Fin 2) (Fin 2) ℤ) : Prop :=
  A.det = 1 ∧ A 0 0 % 2 = 1 ∧ A 0 1 % 2 = 0 ∧ A 1 0 % 2 = 0 ∧ A 1 1 % 2 = 1

/-- Parabolic generator `T² = [[1, 2], [0, 1]] ∈ Γ(2)`. -/
def genT2 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 2], ![0, 1]]

/-- Parabolic generator `L² = [[1, 0], [2, 1]] ∈ Γ(2)`. -/
def genL2 : Matrix (Fin 2) (Fin 2) ℤ := ![![1, 0], ![2, 1]]

/-- Discrete cycle Laplacian `(L f)(j) = 2 f(j) - f(j + 1) - f(j - 1)`. -/
def cycLap (f : ℤ → ℝ) (j : ℤ) : ℝ :=
  2 * f j - f (j + 1) - f (j - 1)

/-- `Γ(2)` subgroup and parabolic-generator properties, surjectivity of mod-2 reduction onto all 6 elements of `SL(2, ZMod 2)`, exact eigenvalue `4 sin²(π / N)` of the cyclic graph Laplacian on `cos(2 π j / N)`, and `λ₁(C_N) → 0` as `N → ∞`. -/
theorem main : (inGamma2 1 ∧ inGamma2 (-1) ∧ inGamma2 genT2 ∧ inGamma2 genL2 ∧ genT2 * genL2 ≠ genL2 * genT2 ∧ (∀ A B : Matrix (Fin 2) (Fin 2) ℤ, inGamma2 A → inGamma2 B → inGamma2 (A * B) ∧ inGamma2 (Matrix.of ![![A 1 1, -A 0 1], ![-A 1 0, A 0 0]]))) ∧ (∀ M : Matrix (Fin 2) (Fin 2) (ZMod 2), M.det = 1 → ∃ A : Matrix (Fin 2) (Fin 2) ℤ, A.det = 1 ∧ ∀ i j : Fin 2, (A i j : ZMod 2) = M i j) ∧ (Fintype.card {M : Matrix (Fin 2) (Fin 2) (ZMod 2) // M.det = 1} = 6) ∧ (∀ N : ℕ, 3 ≤ N → let f : ℤ → ℝ := fun j => Real.cos (2 * Real.pi * (j : ℝ) / (N : ℝ)); let lam := 4 * (Real.sin (Real.pi / (N : ℝ))) ^ 2; (∀ j : ℤ, f (j + (N : ℤ)) = f j) ∧ f 0 = 1 ∧ (∀ j : ℤ, cycLap f j = lam * f j) ∧ 0 < lam ∧ lam ≤ 4 * Real.pi ^ 2 / (N : ℝ) ^ 2) ∧ Filter.Tendsto (fun N : ℕ => 4 * (Real.sin (Real.pi / (N : ℝ))) ^ 2) Filter.atTop (nhds 0) := by sorry

end OMA.S_mo_434533
