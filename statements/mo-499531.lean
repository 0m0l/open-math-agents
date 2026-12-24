import Mathlib

/-!
# Tate's canonical height telescoping limit and uniqueness (MathOverflow 499531)

Source: https://mathoverflow.net/questions/499531 (question body, displayed definition of the
canonical / Néron-Tate height:
"$\widehat{h}(P) = \frac{1}{3} \lim_{n \rightarrow \infty} 4^{-n} h(2^n P)$.").

Conventions mapped to Mathlib:
- `A : Type` is an additive commutative group (`[AddCommGroup A]`), modeling `E(ℚ)`.
- `h : A → ℝ` is a height-like function satisfying the duplication quasi-homogeneity bound
  `∀ P : A, |h (2 • P) - 4 * h P| ≤ C` for some `C : ℝ` with `0 ≤ C`.
- Note that the factor `1/3` corresponds to the naive height `h([x, y, z]) = log max(|x|, |y|, |z|)`
  being three times the `x`-coordinate height; the telescoping construction applies identically
  with the factor `1/3`.
- We assert the existence of `hHat : A → ℝ` satisfying:
  1. `∀ P : A, Filter.Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n * h ((2 ^ n) • P)) Filter.atTop (nhds (hHat P))`.
  2. `∀ P : A, |hHat P - (1 / 3 : ℝ) * h P| ≤ C / 9`.
  3. `∀ P : A, hHat (2 • P) = 4 * hHat P`.
  4. For every torsion element `P : A` (`∃ m : ℕ, 0 < m ∧ m • P = 0`), `hHat P = 0`
     (assuming `h` is bounded on every finite set — automatic since any orbit of a torsion
     element is finite).
  5. Uniqueness: any `f : A → ℝ` with `∀ P, f (2 • P) = 4 * f P` and
     `∃ M : ℝ, ∀ P, |f P - (1 / 3 : ℝ) * h P| ≤ M` equals `hHat`.

What is not formalized: the specific elliptic-curve bound `|h(2P) - 4 h(P)| ≤ C` for short
Weierstrass curves, the parallelogram law / quadratic-form property of `hHat`, positive
definiteness on `E(ℚ) / torsion`, or the question about properties of the resulting quadratic
form.

Credit: @yhay81
-/

namespace OMA.S_mo_499531

theorem main :
    ∀ (A : Type) [AddCommGroup A] (h : A → ℝ) (C : ℝ), 0 ≤ C →
      (∀ P : A, |h (2 • P) - 4 * h P| ≤ C) →
      ∃ hHat : A → ℝ,
        (∀ P : A, Filter.Tendsto
          (fun n : ℕ ↦ (1 / 3 : ℝ) * (4 : ℝ)⁻¹ ^ n * h ((2 ^ n) • P))
          Filter.atTop (nhds (hHat P))) ∧
        (∀ P : A, |hHat P - (1 / 3 : ℝ) * h P| ≤ C / 9) ∧
        (∀ P : A, hHat (2 • P) = 4 * hHat P) ∧
        (∀ P : A, (∃ m : ℕ, 0 < m ∧ m • P = 0) → hHat P = 0) ∧
        (∀ f : A → ℝ, (∀ P : A, f (2 • P) = 4 * f P) →
          (∃ M : ℝ, ∀ P : A, |f P - (1 / 3 : ℝ) * h P| ≤ M) → f = hHat) := by
  sorry

end OMA.S_mo_499531
