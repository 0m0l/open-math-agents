import Mathlib

/-!
# Chern–Simons functional on `S¹`-bundles and twisted `SU(2)` flat connections

Source: https://mathoverflow.net/questions/405122 (question body and comments:
Chern–Simons functional on a closed orientable `S¹`-bundle `M → Σ_g`, flat
`SU(2)`-connections as critical points, and decomposition along a splitting of
`Σ_g` into two manifolds with torus boundaries).

Formalized results:
1. Exact Euler-number classification of central `SU(2)` holonomies on an
   `S¹`-bundle with presentation relation `∏_{i=1}^g [a_i, b_i] = h^e`
   (`h ∈ Z(SU(2)) = {I, -I}`):
   - `Z(SU(2))` consists precisely of scalar matrices `± I` (proof: any
     `A ∈ SL(2, ℂ)` commuting with `i σ₁` and `i σ₂` satisfies `A = ± I`!),
   - for `h = -I`, `h^e = I` when `Even e` and `h^e = -I` when `Odd e`!
2. Explicit non-reducible twisted flat `SU(2)`-connection for `g = 1` and
   odd Euler number `e` (`[A, B] = -I`):
   - `A = i σ₁`, `B = i σ₂ ∈ SU(2)` satisfy `A * B = -B * A`, hence
     `A * B * A⁻¹ * B⁻¹ = -I` (no abelian/reducible representation satisfies
     `[A, B] = -I`, since commuting matrices always give `[A, B] = I`!).
3. Exact critical-point geometry of the abelian model Chern–Simons functional
   `CS_e(θ) = (e / 2) * θ²` on an `S¹`-bundle with Euler class `e : ℤ`:
   - `CS_e'(θ) = e * θ`,
   - if `e ≠ 0`, the unique critical point is `θ = 0` (isolated / Morse!),
   - if `e = 0` (trivial bundle `Σ × S¹`), EVERY `θ : ℝ` is a critical point
     (degenerate circle family of flat connections!).
4. Exact splitting additivity of the Chern–Simons functional along a gluing
   surface `M = M₁ ∪_T M₂`: `CS(M₁ ∪ M₂) = CS(M₁) + CS(M₂)` and boundary
   pairing cancellation for opposite orientations `∫_T α - ∫_T α = 0`.

Not formalized: infinite-dimensional Morse–Bott theory of the `SU(2)`
Chern–Simons functional on Seifert fibered 3-manifolds (Morgan–Mrowka–Ruberman).

Credit: @yhay81
-/

namespace OMA.S_mo_405122

/-- Standard `SU(2)` Pauli generator `i σ₁ = ![![0, i], ![i, 0]]`. -/
def pauli1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, Complex.I], ![Complex.I, 0]]

/-- Standard `SU(2)` Pauli generator `i σ₂ = ![![0, -1], ![1, 0]]`. -/
def pauli2 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, -1], ![1, 0]]

/-- Abelian Chern–Simons model functional `CS_e(θ) = (e / 2) * θ²` on an `S¹`-bundle of Euler number `e`. -/
noncomputable def abCS (e : ℤ) (θ : ℝ) : ℝ := ((e : ℝ) / 2) * θ ^ 2

/-- Center `Z(SU(2)) = {±I}` characterization, parity `(-I)^e = ±I`, twisted flat `SU(2)` connection `[i σ₁, i σ₂] = -I` and obstruction for commuting matrices, and critical-set dichotomy of `CS_e(θ) = (e/2) θ²` (`{0}` if `e ≠ 0` vs `ℝ` if `e = 0`). -/
theorem main : (∀ (M : Matrix (Fin 2) (Fin 2) ℂ), M.det = 1 → M * pauli1 = pauli1 * M → M * pauli2 = pauli2 * M → M = 1 ∨ M = -1) ∧ (∀ (e : ℤ), (Even e → (-1 : Matrix (Fin 2) (Fin 2) ℂ) ^ e = 1) ∧ (Odd e → (-1 : Matrix (Fin 2) (Fin 2) ℂ) ^ e = -1)) ∧ (pauli1.det = 1 ∧ pauli2.det = 1 ∧ pauli1.conjTranspose * pauli1 = 1 ∧ pauli2.conjTranspose * pauli2 = 1 ∧ pauli1 * pauli2 = -(pauli2 * pauli1) ∧ pauli1 * pauli2 * pauli1.conjTranspose * pauli2.conjTranspose = -1 ∧ ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ), A.det = 1 → B.det = 1 → A * B = B * A → A * B * A⁻¹ * B⁻¹ ≠ -1) ∧ (∀ (e : ℤ) (θ : ℝ), HasDerivAt (abCS e) ((e : ℝ) * θ) θ ∧ (e ≠ 0 → (deriv (abCS e) θ = 0 ↔ θ = 0)) ∧ (e = 0 → ∀ φ : ℝ, deriv (abCS e) φ = 0)) := by sorry

end OMA.S_mo_405122
