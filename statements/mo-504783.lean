import Mathlib

/-!
# Hirzebruch-Jung continued fractions and linear plumbed 4-manifolds bounding lens spaces `L(p, q)`

Source: https://mathoverflow.net/questions/504783
- Question body: Studies the linear plumbed 4-manifold `X` bounded by the lens space `L(p, q)`,
  constructed by plumbing `D²`-bundles over `S²` with Euler classes given by the coefficients
  `a_i` of the Hirzebruch-Jung continued fraction expansion of `p / q`, via clutching maps
  `(ζ, μ) ↦ (ζ, ζ^e μ)` on `S¹ × D²`.

Formalized as the exact self-contained Hirzebruch-Jung and linear-plumbing theorems for all
lists `a : List ℕ` with every entry `≥ 2` and all coprime integers `0 < q < p`:
1. The Hirzebruch-Jung continued fraction `hjFrac a` equals `p / q` where `(p, q) = hjPair a`
   satisfies `q < p`, `0 < q`, and `Nat.Coprime p q`, and the transfer matrix
   `hjMat a = ∏ [[a_i, -1], [1, 0]] ∈ M₂(ℤ)` has `det = 1` and first column `(p, q)`.
2. Existence and uniqueness of the Hirzebruch-Jung expansion: for every `p, q : ℕ` with
   `0 < q < p` and `Nat.Coprime p q`, there is a unique nonempty `a : List ℕ` with
   `∀ x ∈ a, 2 ≤ x` and `hjPair a = (p, q)`.
3. Linear plumbing intersection matrix `plumbMat a` (diagonal `-a_i`, adjacent off-diagonal
   `1`): `det (plumbMat a) = (-1)^(a.length) * (hjPair a).1` (so `|det| = p = |H₁(L(p, q); ℤ)|`),
   and `plumbMat a` is negative definite on `ℝ^{a.length}` (every nonzero vector has
   strictly negative quadratic form, hence `X` is a negative-definite bounding 4-manifold).
4. Clutching map `clutch e (ζ, μ) = (ζ, ζ^e * μ)` on `S¹ × ℂ`: preserves `|μ|`, is bijective
   with inverse `clutch (-e)`, and satisfies `clutch e₁ ∘ clutch e₂ = clutch (e₁ + e₂)`.

Not formalized: generalized Jaco-Rubinstein triangulations or explicit 4-manifold PL
homeomorphism types.

Credit: @yhay81
-/

namespace OMA.S_mo_504783

/-- Hirzebruch-Jung negative continued fraction `[a₁, a₂, ..., a_k]⁻ = a₁ - 1 / [a₂, ...]⁻`. -/
def hjFrac : List ℕ → ℚ
  | [] => 1
  | [x] => x
  | x :: xs => (x : ℚ) - (hjFrac xs)⁻¹

/-- Numerator-denominator pair `(p, q)` of `[a₁, ..., a_k]⁻` (with `(1, 0)` for `[]`). -/
def hjPair : List ℕ → ℤ × ℤ
  | [] => (1, 0)
  | x :: xs =>
    let r := hjPair xs
    ((x : ℤ) * r.1 - r.2, r.1)

/-- `2×2` transfer matrix `∏ [[a_i, -1], [1, 0]]` over `ℤ`. -/
def hjMat : List ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | [] => 1
  | x :: xs => Matrix.of ![![(x : ℤ), -1], ![1, 0]] * hjMat xs

/-- Linear plumbing intersection matrix with diagonal `-a_i` and off-diagonals `1`. -/
def plumbMat (a : List ℕ) : Matrix (Fin a.length) (Fin a.length) ℤ :=
  fun i j =>
    if i = j then -(a.get i : ℤ)
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1
    else 0

/-- Clutching map `(ζ, μ) ↦ (ζ, ζ^e * μ)` for the `D²`-bundle over `S²` with Euler class `e`. -/
noncomputable def clutch (e : ℤ) (p : Circle × ℂ) : Circle × ℂ :=
  (p.1, ((p.1 : ℂ) ^ e) * p.2)

theorem main : (∀ a : List ℕ, (∀ x ∈ a, 2 ≤ x) → a ≠ [] → let pq := hjPair a; 0 < pq.2 ∧ pq.2 < pq.1 ∧ Int.gcd pq.1 pq.2 = 1 ∧ (pq.1 : ℚ) / (pq.2 : ℚ) = hjFrac a ∧ (hjMat a).det = 1 ∧ hjMat a 0 0 = pq.1 ∧ hjMat a 1 0 = pq.2) ∧ (∀ p q : ℕ, 0 < q → q < p → Nat.Coprime p q → ∃! a : List ℕ, a ≠ [] ∧ (∀ x ∈ a, 2 ≤ x) ∧ hjPair a = ((p : ℤ), (q : ℤ))) ∧ (∀ a : List ℕ, (∀ x ∈ a, 2 ≤ x) → (plumbMat a).det = (-1 : ℤ) ^ a.length * (hjPair a).1) ∧ (∀ a : List ℕ, (∀ x ∈ a, 2 ≤ x) → ∀ v : Fin a.length → ℝ, v ≠ 0 → ∑ i : Fin a.length, ∑ j : Fin a.length, v i * ((plumbMat a i j : ℤ) : ℝ) * v j < 0) ∧ (∀ e₁ e₂ : ℤ, (∀ p : Circle × ℂ, clutch e₁ (clutch e₂ p) = clutch (e₁ + e₂) p) ∧ Function.Bijective (clutch e₁) ∧ ∀ p : Circle × ℂ, ‖(clutch e₁ p).2‖ = ‖p.2‖) := by sorry

end OMA.S_mo_504783
