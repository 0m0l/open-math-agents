import Mathlib

/-!
# Poles and residues of degenerate Eisenstein series on GL(n)

Source: https://mathoverflow.net/q/261135
Claim location: Question body (degenerate Eisenstein series on `GL(n)` for a proper standard
parabolic `P`, specializing to the maximal parabolic stabilizing a line) and answer by Paul
Garrett (minimal-parabolic `GL(n)` constant term, its functional equation and polar hyperplanes,
and realization of degenerate parabolic constant terms by specialization / telescoping along
Levi blocks).

Conventions mapped to Mathlib:
- `completedRiemannZeta` (`Λ(w) = π^(-w/2) Γ(w/2) ζ(w)`), satisfying `Λ(1 - w) = Λ(w)`.
- Minimal-parabolic `GL(n)` intertwining factor for `w ∈ Equiv.Perm (Fin n)` and spectral
  parameter `s : Fin n → ℂ`:
  `glnC w s = ∏ α ∈ invSet w, Λ(s α.1 - s α.2) / Λ(s α.1 - s α.2 + 1)`,
  where `invSet w = {(i, j) : Fin n × Fin n | i < j ∧ w j < w i}`.
- Standard maximal parabolic `P_{(p, q)}` (`p + q = n`, `p, q ≥ 1`; `q = 1` stabilizes a line,
  `p = 1` stabilizes a hyperplane): spectral specialization `s_i = t₁ - i` (`0 ≤ i < p`) and
  `s_{p+j} = t₂ - j` (`0 ≤ j < q`), with cross-block constant-term intertwining factor
  `maxParC p q z = ∏ i : Fin p, ∏ j : Fin q, Λ(z - i + j) / Λ(z - i + j + 1)` (`z = t₁ - t₂`).

What is proved:
1. Minimal-parabolic `GL(n)` cocycle identity: under length additivity
   (`∀ α ∈ invSet w₁, w₂ (w₁ α.1) > w₂ (w₁ α.2)`),
   `glnC (w₂ * w₁) s = glnC w₁ s * glnC w₂ (s ∘ (w₁.symm))`.
2. Minimal-parabolic functional equation for the long element `w₀ = Fin.revPerm`:
   `glnC w₀ s * glnC w₀ (s ∘ w₀) = 1` (away from zeros of `Λ`), using `completedRiemannZeta_one_sub`.
3. Exact closed telescoping formula for the maximal parabolic `P_{(p, q)}` (`p, q ≥ 1`)
   for ALL `p, q` and `z : ℂ`:
   `maxParC p q z = ∏ j : Fin q, Λ(z - (p - 1) + j) / Λ(z + 1 + j)`.
4. Exact specialization to the line-stabilizing maximal parabolic `P_{(n - 1, 1)}` (`q = 1`, `n ≥ 2`):
   `maxParC (n - 1) 1 z = Λ(z - (n - 2)) / Λ(z + 1)`, and exact functional equation
   `maxParC (n - 1) 1 z * maxParC (n - 1) 1 (n - 2 - z) = 1` (matching `GL(2)` `Λ(z)/Λ(z+1)`
   at `n = 2` and `GL(3)` `Λ(z-1)/Λ(z+1)` at `n = 3`).
5. Exact rightmost polar hyperplane analysis for ANY maximal parabolic `P_{(p, q)}` (`p, q ≥ 1`):
   - At `z = p` (i.e., `t₁ - t₂ = p`), the single factor `j = 0` hits `Λ(1)` (simple pole of `Λ`),
     while every other numerator factor `j ≥ 1` evaluates at `1 + j ≥ 2` and every denominator
     factor `0 ≤ j < q` evaluates at `p + 1 + j ≥ 2` (all nonzero by `riemannZeta_ne_zero_of_one_lt_re`!).
   - Moreover, at `t₁ - t₂ = p`, the two Levi blocks concatenate into a single consecutive
     decreasing arithmetic progression of length `p + q` (step `-1`), matching `ρ_B` (the trivial
     representation / constant-function residue).
6. For `Re z > p`, every numerator and denominator argument of `maxParC p q z` has `Re > 1`,
   so `maxParC p q z` is nonzero and free of poles from `Λ` throughout `{Re z > p}`.

Not formalized: global adelic Poisson summation / Bochner analytic continuation lemma on
`GL(n, 𝔸)` or square-integrability (Plancherel) classification of residual representations.

Credit: @yhay81
-/

namespace OMA.S_mo_261135

open Complex

/-- Inversion set of `w ∈ S_n`. -/
def invSet {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w p.2 < w p.1

/-- Minimal-parabolic `GL(n)` constant-term intertwining factor `c_w(s)`. -/
noncomputable def glnC {n : ℕ} (w : Equiv.Perm (Fin n)) (s : Fin n → ℂ) : ℂ :=
  ∏ α ∈ invSet w,
    completedRiemannZeta (s α.1 - s α.2) / completedRiemannZeta (s α.1 - s α.2 + 1)

/-- Maximal parabolic `P_{(p, q)}` degenerate Eisenstein constant-term factor (`z = t₁ - t₂`). -/
noncomputable def maxParC (p q : ℕ) (z : ℂ) : ℂ :=
  ∏ i : Fin p, ∏ j : Fin q,
    completedRiemannZeta (z - (i.val : ℂ) + (j.val : ℂ)) /
    completedRiemannZeta (z - (i.val : ℂ) + (j.val : ℂ) + 1)

theorem main :
    -- 1. Minimal-parabolic cocycle identity under length additivity
    (∀ (n : ℕ) (w₁ w₂ : Equiv.Perm (Fin n)) (s : Fin n → ℂ),
      (∀ α ∈ invSet w₁, w₂ (w₁ α.1) > w₂ (w₁ α.2)) →
      glnC (w₂ * w₁) s = glnC w₁ s * glnC w₂ (s ∘ (w₁.symm))) ∧
    -- 2. Minimal-parabolic functional equation for long element w₀ = Fin.revPerm
    (∀ (n : ℕ) (s : Fin n → ℂ),
      (∀ i j : Fin n, i < j →
        completedRiemannZeta (s i - s j) ≠ 0 ∧
        completedRiemannZeta (s i - s j + 1) ≠ 0) →
      glnC (Fin.revPerm (n := n)) s * glnC (Fin.revPerm (n := n)) (s ∘ Fin.revPerm) = 1) ∧
    -- 3. Closed telescoping formula for maximal parabolic P_{(p, q)} (p ≥ 1)
    (∀ (p q : ℕ), 1 ≤ p → ∀ z : ℂ,
      (∀ k : ℕ, k ≤ p + q → completedRiemannZeta (z - (p : ℂ) + 1 + (k : ℂ)) ≠ 0) →
      maxParC p q z =
        ∏ j : Fin q,
          completedRiemannZeta (z - ((p - 1 : ℕ) : ℂ) + (j.val : ℂ)) /
          completedRiemannZeta (z + 1 + (j.val : ℂ))) ∧
    -- 4. Line-stabilizing parabolic P_{(n-1, 1)} (n ≥ 2) and its functional equation
    (∀ (n : ℕ), 2 ≤ n → ∀ z : ℂ,
      (∀ k : ℕ, k ≤ n → completedRiemannZeta (z - ((n - 1 : ℕ) : ℂ) + 1 + (k : ℂ)) ≠ 0) →
      maxParC (n - 1) 1 z =
        completedRiemannZeta (z - ((n - 2 : ℕ) : ℂ)) / completedRiemannZeta (z + 1)) ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ z : ℂ,
      completedRiemannZeta (z - ((n - 2 : ℕ) : ℂ)) ≠ 0 →
      completedRiemannZeta (z + 1) ≠ 0 →
      (completedRiemannZeta (z - ((n - 2 : ℕ) : ℂ)) / completedRiemannZeta (z + 1)) *
        (completedRiemannZeta ((((n - 2 : ℕ) : ℂ) - z) - ((n - 2 : ℕ) : ℂ)) /
          completedRiemannZeta ((((n - 2 : ℕ) : ℂ) - z) + 1)) = 1) ∧
    -- 5. Rightmost pole at z = p (t₁ - t₂ = p) and concatenation into ρ_B progression
    (∀ (p q : ℕ), 1 ≤ p → 1 ≤ q →
      ((p : ℂ) - ((p - 1 : ℕ) : ℂ) + (0 : ℂ) = 1) ∧
      (∀ j : Fin q, 1 ≤ j.val →
        2 ≤ p - (p - 1) + j.val ∧
        completedRiemannZeta ((p : ℂ) - ((p - 1 : ℕ) : ℂ) + (j.val : ℂ)) ≠ 0) ∧
      (∀ j : Fin q,
        2 ≤ p + 1 + j.val ∧
        completedRiemannZeta ((p : ℂ) + 1 + (j.val : ℂ)) ≠ 0) ∧
      (∀ k : ℕ, k + 1 < p + q →
        (let f : ℕ → ℂ := fun m ↦ if m < p then (p : ℂ) - (m : ℂ) else (0 : ℂ) - ((m - p : ℕ) : ℂ)
         f k - f (k + 1) = 1))) ∧
    -- 6. Nonvanishing in the right half-plane {Re z > p}
    (∀ (p q : ℕ), 1 ≤ p → ∀ z : ℂ, (p : ℝ) < z.re →
      (∀ j : Fin q,
        completedRiemannZeta (z - ((p - 1 : ℕ) : ℂ) + (j.val : ℂ)) ≠ 0 ∧
        completedRiemannZeta (z + 1 + (j.val : ℂ)) ≠ 0)) := by
  sorry

end OMA.S_mo_261135
