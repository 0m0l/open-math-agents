import Mathlib

/-!
# Bogomolov–Miyaoka–Yau / Kobayashi–Lübke discriminant and Chern characters

Source: https://mathoverflow.net/questions/287257 (question body: why the BMY
and Kobayashi–Lübke inequalities involve only the first two Chern classes
`c₁, c₂`, and comments noting that for line bundles higher Chern classes
vanish while higher Chern character classes `ch_k(L) = c₁^k / k!` do not).

Formalized results (exact algebraic identities for rank-`r` bundles and
Hermitian endomorphisms):
1. Bogomolov discriminant `Δ(r, c₁, c₂) = 2 r c₂ - (r - 1) c₁²`:
   exact invariance under twisting `E ↦ E ⊗ L` by any line bundle with first
   Chern class `ℓ`:
   `c₁' = c₁ + r ℓ`, `c₂' = c₂ + (r - 1) c₁ ℓ + r(r - 1)/2 * ℓ²` ⇒
   `Δ(r, c₁', c₂') = Δ(r, c₁, c₂)`!
2. Direct sum of `r` line bundles `E = ⨁_{i=1}^r L_i` with `c₁(L_i) = a_i`:
   with `c₁(E) = ∑_i a_i` and `2 c₂(E) = (∑_i a_i)² - ∑_i a_i²`,
   `Δ(r, c₁(E), c₂(E)) = -∑_{i, j} (a_i - a_j)² / 2 ≤ 0`
   (equality iff all slopes `a_i` agree — matching polystability!).
3. Line bundles (`r = 1`) and Chern character `ch_k(c) = c^k / k!`:
   - `Δ(1, c, 0) = 0` (the Bogomolov discriminant vanishes identically),
   - for `c ≠ 0` and every `k : ℕ`, `ch_k(c) ≠ 0`,
   - exact multiplicativity of the Chern character for tensor products of line
     bundles: `∑_{j=0}^k ch_j(c₁) * ch_{k-j}(c₂) = ch_k(c₁ + c₂)` for ALL `k : ℕ`!
4. Exact matrix Kobayashi–Lübke / BMY Cauchy–Schwarz inequality for any
   `r × r` Hermitian matrix `A` (`r ≥ 1`):
   `(tr A.re)² ≤ r * tr(A * A).re`, with equality iff `A = (tr A.re / r) • I`.

Not formalized: holomorphic vector bundle stability, Donaldson–Uhlenbeck–Yau
theorem, deformed Hermitian–Yang–Mills PDE, and Hodge–Riemann relations.

Credit: @yhay81
-/

namespace OMA.S_mo_287257

/-- Bogomolov discriminant `Δ(r, c₁, c₂) = 2 r c₂ - (r - 1) c₁²`. -/
def bogomolovDisc (r c₁ c₂ : ℝ) : ℝ := 2 * r * c₂ - (r - 1) * c₁ ^ 2

/-- Degree-`k` Chern character component `ch_k(L) = c^k / k!` of a line bundle with `c₁(L) = c`. -/
noncomputable def chernCharLine (k : ℕ) (c : ℝ) : ℝ := c ^ k / (Nat.factorial k : ℝ)

/-- Twist invariance of the Bogomolov discriminant, split-bundle slope identity `Δ = -(1/2) ∑ (a_i - a_j)² ≤ 0`, nonvanishing and multiplicativity of line-bundle Chern characters, and Hermitian matrix trace inequality `(tr A)² ≤ r tr(A²)` with rigidity. -/
theorem main : (∀ (r c₁ c₂ l : ℝ), bogomolovDisc r (c₁ + r * l) (c₂ + (r - 1) * c₁ * l + r * (r - 1) / 2 * l ^ 2) = bogomolovDisc r c₁ c₂) ∧ (∀ (r : ℕ) (a : Fin r → ℝ), let c₁ := ∑ i : Fin r, a i; let c₂ := ((∑ i : Fin r, a i) ^ 2 - ∑ i : Fin r, (a i) ^ 2) / 2; bogomolovDisc (r : ℝ) c₁ c₂ = -(∑ i : Fin r, ∑ j : Fin r, (a i - a j) ^ 2) / 2 ∧ bogomolovDisc (r : ℝ) c₁ c₂ ≤ 0 ∧ (bogomolovDisc (r : ℝ) c₁ c₂ = 0 ↔ ∀ i j : Fin r, a i = a j)) ∧ (∀ (c c₁ c₂ : ℝ) (k : ℕ), bogomolovDisc 1 c 0 = 0 ∧ (c ≠ 0 → chernCharLine k c ≠ 0) ∧ (∑ j ∈ Finset.range (k + 1), chernCharLine j c₁ * chernCharLine (k - j) c₂) = chernCharLine k (c₁ + c₂)) ∧ (∀ (r : ℕ) (A : Matrix (Fin r) (Fin r) ℂ), 0 < r → A.IsHermitian → A.trace.re ^ 2 ≤ (r : ℝ) * (A * A).trace.re ∧ (A.trace.re ^ 2 = (r : ℝ) * (A * A).trace.re ↔ A = ((A.trace.re / (r : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))) := by sorry

end OMA.S_mo_287257
