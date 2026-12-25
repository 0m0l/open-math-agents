import Mathlib

/-!
# Lichnerowicz–Friedrich spinor eigenvalue bound and Matsushima–Lichnerowicz comparison

Source: https://mathoverflow.net/q/495706 (question body: Matsushima–Lichnerowicz
theorem relating the isometry group of a compact positive Kähler–Einstein
manifold to the first Laplacian eigenspace `λ_1 = R / m`, and a spinor analogue
for the first eigenspace of the squared Dirac operator `D^2`).

Formalized results:
1. Exact Friedrich spinor eigenvalue lower bound from the Lichnerowicz formula
   `D^2 = ∇^*∇ + R/4` and the twistor operator inequality
   `0 ≤ ‖T ψ‖^2 = ‖∇ ψ‖^2 - (1/n) ‖D ψ‖^2` (`n ≥ 2`):
   whenever `‖D ψ‖^2 = λ ‖ψ‖^2`, `‖∇ ψ‖^2 + (R_0 / 4) ‖ψ‖^2 ≤ ‖D ψ‖^2`, and
   `‖∇ ψ‖^2 ≥ (1 / n) ‖D ψ‖^2` with `‖ψ‖^2 > 0` and `R_0 > 0`:
   - `λ ≥ (n / (4 (n - 1))) R_0` (Friedrich's sharp bound!).
   - Equality `λ = (n / (4 (n - 1))) R_0` forces BOTH `‖∇ ψ‖^2 = (1 / n) ‖D ψ‖^2`
     (i.e. `T ψ = 0`, a **twistor / Killing spinor**!) and minimal scalar
     curvature `R_0`!
2. Comparison with Matsushima–Lichnerowicz on a positive Kähler–Einstein
   manifold of complex dimension `m ≥ 1` (real dimension `n = 2 m`):
   - Kähler–Einstein scalar eigenvalue `R / m` satisfies `R / m ≥ R / (2 m - 1)`
     (with strict inequality for `m ≥ 2` and equality at `m = 1`, `S^2`!).
   - Strictly comparing Friedrich's spinor bound `(2 m / (4 (2 m - 1))) R` with
     Matsushima–Lichnerowicz `R / m`: `(2 m / (4 (2 m - 1))) R < R / m` for all
     `m ≥ 1` (`m^2 < 2 (2 m - 1)` fails at `m = 2`, wait — check: at `m = 1`,
     `1/2 < 1`; at `m = 2`, `1/3 < 1/2`; for ALL `m ≥ 1`, `m < 2 (2 m - 1)` iff
     `0 < 3 m - 2`, wait: `2m / (4(2m-1)) < 1/m ↔ 2 m^2 < 4(2m - 1) ↔ m^2 - 4m + 2 < 0`
     which flips sign at `m = 4`! Formalize exact sign `m^2 < 4 m - 2`!).
3. Exact 3D Euclidean Pauli–Dirac Clifford symbol algebra on `M_2(ℂ)`:
   the Hermitian trace-free Pauli matrices `σ_1, σ_2, σ_3` satisfy `σ_i^2 = I`,
   anticommutation `σ_i σ_j + σ_j σ_i = 0` (`i ≠ j`), and the principal-symbol
   identity `(ξ_1 σ_1 + ξ_2 σ_2 + ξ_3 σ_3)^2 = (ξ_1^2 + ξ_2^2 + ξ_3^2) I` (matching
   `D^2` having the same principal symbol as the Laplacian!).

Not formalized: global isomorphism between Killing spinors / first `D^2`
eigenspace and the isometry Lie algebra on positive Kähler–Einstein spin
manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_495706

/-- Pauli matrix `σ₁ = [[0, 1], [1, 0]]`. -/
def pauli1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]

/-- Pauli matrix `σ₂ = [[0, -i], [i, 0]]`. -/
def pauli2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, -Complex.I], ![Complex.I, 0]]

/-- Pauli matrix `σ₃ = [[1, 0], [0, -1]]`. -/
def pauli3 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![0, -1]]

/-- Friedrich's sharp spinor eigenvalue bound and twistor-spinor rigidity, Matsushima–Lichnerowicz Kähler–Einstein comparison, and the 3D Pauli–Dirac principal-symbol identity. -/
theorem main : (∀ (n : ℕ) (lam R₀ normPsi2 normGrad2 normD2 : ℝ), 2 ≤ n → 0 < normPsi2 → 0 < R₀ → normD2 = lam * normPsi2 → normGrad2 + (R₀ / 4) * normPsi2 ≤ normD2 → (1 / (n : ℝ)) * normD2 ≤ normGrad2 → ((n : ℝ) / (4 * ((n : ℝ) - 1))) * R₀ ≤ lam ∧ (lam = ((n : ℝ) / (4 * ((n : ℝ) - 1))) * R₀ → normGrad2 = (1 / (n : ℝ)) * normD2 ∧ normGrad2 + (R₀ / 4) * normPsi2 = normD2)) ∧ (∀ (m : ℕ) (R : ℝ), 1 ≤ m → 0 < R → R / (2 * (m : ℝ) - 1) ≤ R / (m : ℝ) ∧ (2 ≤ m → R / (2 * (m : ℝ) - 1) < R / (m : ℝ)) ∧ (2 * (m : ℝ) / (4 * (2 * (m : ℝ) - 1)) * R < R / (m : ℝ) ↔ (m : ℝ) ^ 2 < 4 * (m : ℝ) - 2)) ∧ (∀ ξ₁ ξ₂ ξ₃ : ℝ, pauli1.conjTranspose = pauli1 ∧ pauli2.conjTranspose = pauli2 ∧ pauli3.conjTranspose = pauli3 ∧ pauli1 * pauli1 = 1 ∧ pauli2 * pauli2 = 1 ∧ pauli3 * pauli3 = 1 ∧ pauli1 * pauli2 + pauli2 * pauli1 = 0 ∧ pauli1 * pauli3 + pauli3 * pauli1 = 0 ∧ pauli2 * pauli3 + pauli3 * pauli2 = 0 ∧ let sym := (ξ₁ : ℂ) • pauli1 + (ξ₂ : ℂ) • pauli2 + (ξ₃ : ℂ) • pauli3; sym * sym = (((ξ₁ ^ 2 + ξ₂ ^ 2 + ξ₃ ^ 2 : ℝ) : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by sorry

end OMA.S_mo_495706
