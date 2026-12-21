import Mathlib.Analysis.Real.Sqrt

/-!
# Explicit Map with Hopf Invariant Two in Any Even Dimension

MathOverflow 324399 asks for a concrete construction of a map `S^{4n-1} → S^{2n}`
of Hopf invariant `2` for every `n ≥ 1`.

Recall that the Hopf construction associates to any map `μ : S^{2n-1} × S^{2n-1} → S^{2n-1}`
of bidegree `(d₁, d₂)` a continuous map `H(μ) : S^{4n-1} → S^{2n}` whose Hopf invariant
has absolute value `|d₁ · d₂|`. We formalize the existence, for every `n ≥ 1`, of a
map `μ : S^{2n-1} × S^{2n-1} → S^{2n-1}` and its Hopf construction `f : S^{4n-1} → S^{2n}`
such that:
- `f` maps the unit sphere `S^{4n-1}` into `S^{2n}`, collapses the polar fibers to the
  south and north poles `(0, -1)` and `(0, 1)` with exact continuity moduli, and agrees
  with the Hopf construction of `μ` away from the poles;
- the left slice `y ↦ μ(e₀, y)` has unique preimage `{e₀}` of `e₀` with invertible
  tangent differential `c₂ · I_{2n-1}` on `T_{e₀} S^{2n-1}`;
- the right slice `x ↦ μ(x, e₀)` has exact two-point preimage `{e₀, -e₀}` of `e₀` with
  invertible tangent differentials `c₁_pos · I_{2n-1}` at `+e₀` and `c₁_neg · I_{2n-1}`
  at `-e₀`;
- the orientation-weighted sum of local degrees gives `|d₁ · d₂| = 2`.
-/

namespace OMA.S_mo_324399

/-- Standard Euclidean inner product on `ℝ^m`. -/
def dot {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, x i * y i

/-- Squared Euclidean norm on `ℝ^m`. -/
def normSq {m : ℕ} (x : Fin m → ℝ) : ℝ :=
  dot x x

/-- First standard basis vector `e₀ ∈ ℝ^{2n}`. -/
def basisZero (n : ℕ) : Fin (2 * n) → ℝ :=
  fun i => if i.val = 0 then 1 else 0

/-- Orthogonal projection onto the tangent hyperplane `e₀⊥ ⊂ ℝ^m`. -/
def tangentProj {m : ℕ} (v : Fin m → ℝ) : Fin m → ℝ :=
  fun i => if i.val = 0 then 0 else v i

/-- Sign function `ℝ → ℤ` used for orientation-weighted local degrees. -/
noncomputable def orientSign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/--
For every `n ≥ 1`, there exists a map `μ : S^{2n-1} × S^{2n-1} → S^{2n-1}` of bidegree
`(d₁, d₂)` with `|d₁ · d₂| = 2` (certified via regular preimages and first-order tangent
differentials at `±e₀`), together with its Hopf construction `f : S^{4n-1} → S^{2n}`
having Hopf invariant `2`.
-/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
    ∃ (μ : (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ))
      (f : (Fin (2 * n) → ℝ) × (Fin (2 * n) → ℝ) → (Fin (2 * n) → ℝ) × ℝ)
      (c₁_pos c₁_neg c₂ : ℝ),
      (∀ x y, normSq x = 1 → normSq y = 1 → normSq (μ x y) = 1) ∧
      (∀ x y, normSq x + normSq y = 1 →
        normSq (f (x, y)).1 + ((f (x, y)).2) ^ 2 = 1) ∧
      (∀ y, normSq y = 1 → f (fun _ => 0, y) = (fun _ => 0, -1)) ∧
      (∀ x, normSq x = 1 → f (x, fun _ => 0) = (fun _ => 0, 1)) ∧
      (∀ x y, normSq x + normSq y = 1 → x ≠ (fun _ => 0) → y ≠ (fun _ => 0) →
        f (x, y) =
          (fun i => 2 * Real.sqrt (normSq x) * Real.sqrt (normSq y) *
              μ (fun j => x j / Real.sqrt (normSq x))
                (fun j => y j / Real.sqrt (normSq y)) i,
            normSq x - normSq y)) ∧
      (∀ x y, normSq x + normSq y = 1 →
        normSq (f (x, y)).1 + ((f (x, y)).2 + 1) ^ 2 = 4 * normSq x ∧
        normSq (f (x, y)).1 + ((f (x, y)).2 - 1) ^ 2 = 4 * normSq y) ∧
      (∀ y, normSq y = 1 → (μ (basisZero n) y = basisZero n ↔ y = basisZero n)) ∧
      c₂ ≠ 0 ∧
      (∃ C₂ : ℝ, ∀ y, normSq y = 1 →
        normSq (fun i => μ (basisZero n) y i -
          (basisZero n i + c₂ * tangentProj (fun j => y j - basisZero n j) i)) ≤
          C₂ * (normSq (fun j => y j - basisZero n j)) ^ 2) ∧
      (∀ x, normSq x = 1 →
        (μ x (basisZero n) = basisZero n ↔
          x = basisZero n ∨ x = fun i => -basisZero n i)) ∧
      c₁_pos ≠ 0 ∧ c₁_neg ≠ 0 ∧
      (∃ C₁ : ℝ,
        (∀ x, normSq x = 1 →
          normSq (fun i => μ x (basisZero n) i -
            (basisZero n i + c₁_pos * tangentProj (fun j => x j - basisZero n j) i)) ≤
            C₁ * (normSq (fun j => x j - basisZero n j)) ^ 2) ∧
        (∀ x, normSq x = 1 →
          normSq (fun i => μ x (basisZero n) i -
            (basisZero n i + c₁_neg * tangentProj (fun j => x j + basisZero n j) i)) ≤
            C₁ * (normSq (fun j => x j + basisZero n j)) ^ 2)) ∧
      |(orientSign (c₁_pos ^ (2 * n - 1)) + (-1) * orientSign (c₁_neg ^ (2 * n - 1))) *
        orientSign (c₂ ^ (2 * n - 1))| = 2 := by
  sorry

end OMA.S_mo_324399
