import Mathlib

/-!
# `SU(2)` flat-connection trace functions and Fricke–Vogt character identities

Source: https://mathoverflow.net/questions/489255 (question body: moduli
space `C_flat(P; SU(n))` of flat connections on a compact Riemann surface,
and comment `[1]`: functions derived from characteristic polynomials / traces
of holonomies of simple loops).

Formalized results (exact `SU(2)` and `SL(2, ℂ)` trace-variety geometry):
1. Characterization of `SU(2)` matrices `A(α, β) = ![![α, -β̄], ![β, ᾱ]]`
   with `|α|² + |β|² = 1`:
   - `det A = 1`, `Aᴴ * A = 1` (unitary!),
   - real trace `tr(A) = 2 Re(α) ∈ [-2, 2]` (bounded character coordinate!).
2. Conjugation invariance of the character function:
   `tr(g * A * g⁻¹) = tr(A)` for all `A, g ∈ Matrix (Fin 2) (Fin 2) ℂ` with
   `IsUnit g.det`.
3. Exact `SL(2, ℂ)` Fricke–Vogt trace identity (the defining relation of
   the character variety of a punctured torus / surface!):
   for ALL `A, B ∈ Matrix (Fin 2) (Fin 2) ℂ` with `det A = det B = 1`:
   - `tr(A * B) + tr(A * B⁻¹) = tr(A) * tr(B)` (using the adjugate inverse
     `adj2 B = ![![B 1 1, -B 0 1], ![-B 1 0, B 0 0]]`),
   - exact commutator trace formula:
     `tr(A * B * adj2 A * adj2 B) = tr(A)² + tr(B)² + tr(A * B)² - tr(A) * tr(B) * tr(A * B) - 2`!
4. Reducible-vs-irreducible criterion on the character variety:
   if `A * B = B * A` (`det A = det B = 1`), then `tr([A, B]) = 2`, whereas
   for Pauli matrices `A = i σ₁, B = i σ₂ ∈ SU(2)`, `tr([A, B]) = -2`!

Not formalized: general real algebraic Whitney stratifications and `SU(n)`
character varieties for `n ≥ 3`.

Credit: @yhay81
-/

namespace OMA.S_mo_489255

/-- Standard `SU(2)` matrix `![![α, -star β], ![β, star α]]`. -/
def su2Mat (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![α, -star β], ![β, star α]]

/-- 2×2 adjugate matrix `![![d, -b], ![-c, a]]` (equals `M⁻¹` when `det M = 1`). -/
def adj2 (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]]

/-- `SU(2)` unitarity and real trace bound `tr ∈ [-2, 2]`, conjugation invariance, `SL(2, ℂ)` Fricke–Vogt and commutator trace identities, and reducible (`tr[A,B]=2`) vs Pauli (`tr[A,B]=-2`) contrast. -/
theorem main : (∀ (α β : ℂ), Complex.normSq α + Complex.normSq β = 1 → let A := su2Mat α β; A.det = 1 ∧ A.conjTranspose * A = 1 ∧ A.trace = ((2 * α.re : ℝ) : ℂ) ∧ -2 ≤ 2 * α.re ∧ 2 * α.re ≤ 2) ∧ (∀ (A B : Matrix (Fin 2) (Fin 2) ℂ), A.det = 1 → B.det = 1 → (A * B).trace + (A * adj2 B).trace = A.trace * B.trace ∧ (A * B * adj2 A * adj2 B).trace = A.trace ^ 2 + B.trace ^ 2 + (A * B).trace ^ 2 - A.trace * B.trace * (A * B).trace - 2 ∧ (A * B = B * A → (A * B * adj2 A * adj2 B).trace = 2)) ∧ (let A := su2Mat 0 Complex.I; let B := su2Mat 0 1; A.det = 1 ∧ B.det = 1 ∧ A.conjTranspose * A = 1 ∧ B.conjTranspose * B = 1 ∧ (A * B * adj2 A * adj2 B).trace = -2) ∧ (∀ (A g h : Matrix (Fin 2) (Fin 2) ℂ), g * h = 1 → h * g = 1 → (g * A * h).trace = A.trace) := by sorry

end OMA.S_mo_489255
