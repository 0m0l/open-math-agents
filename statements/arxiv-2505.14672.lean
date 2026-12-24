import Mathlib

/-!
# Complete Quasimaps to Blow-ups of Projective Space: Dimension, Twisting, and Surface Lattice Bounds

Source: https://arxiv.org/abs/2505.14672
(Alessio Cela and Carl Lian, "Complete quasimaps to Bl_{P^s}(P^r)": Section 2.1 Example
`eg:bad_components`, Section 2.3 expected-dimension computation, Proposition `prop:G_expdim`,
Corollary `cor:maps_expdim`, Definition `def:twisting`, Example `eg:excess`, Lemmas `lem:x2_deg3`
and `lem:x'1_deg3`, and Lemma `intersections_match`.)

Conventions mapped to Mathlib:
- Expected dimensions of mapping spaces and incident linear series (ILS) spaces are integer
  functions of `(r, s, d, k, g : ℤ)`.
- The Neron-Severi intersection pairings on `X₂ = Bl_{q₁, q₂}(P²)` and the infinitely near
  blow-up `X'₁` are modeled as bilinear forms `pairX2` and `pairX1'` on `ℤ × ℤ × ℤ`.
- Note on the remark after `eg:excess`: the source claims `dim(G^{2,0}_{d,k}) ≥ n - 1 ↔ n ≥ 5`,
  whereas for `r = 2, s = 1` our exact formula gives `expdimG 2 1 d k g = 3d - 2g - 4 = 2n + k - 6`,
  which is `≥ n - 1` iff `n + k ≥ 5` (so at `k = 1` it is `n ≥ 4`, and for `k = 0` it is `n ≥ 5`).

Not stated:
- Scheme-theoretic construction of `Q⁺`, `Q̃`, Farkas's Brill-Noether theorem, purity/smoothness
  of moduli spaces, transversality (`main_transversality`), and the main enumerative equality
  `thm:main_intro`. In Lemmas `lem:x2_deg3` and `lem:x'1_deg3`, the curve-intersection inequalities
  (non-negativity of intersections with exceptional divisors and Bezout multiplicity bounds) are
  explicit hypotheses.

Credit: @yhay81
-/

namespace OMA.S_arxiv_2505_14672

def expdimM (r s d k g : ℤ) : ℤ :=
  (r + 1) * d - (r - s - 1) * k - r * (g - 1)

def expdimG (r s d k g : ℤ) : ℤ :=
  g - (r + 1) * (g - d + r) + k + (r - s) * (s + 1) - k * (r - s)

def stratumDim (r s d k g ℓ : ℤ) : ℤ :=
  (r - s) * (s + 1 - ℓ) + expdimG r (ℓ - 1) d k g

def twistT1 (p : ℤ × ℤ) : ℤ × ℤ := (p.1, p.2 + 1)

def twistT2 (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - 1, p.2 - 1)

def pairX2 (u v : ℤ × ℤ × ℤ) : ℤ :=
  u.1 * v.1 - u.2.1 * v.2.1 - u.2.2 * v.2.2

def pairX1' (u v : ℤ × ℤ × ℤ) : ℤ :=
  u.1 * v.1 - 2 * u.2.1 * v.2.1 + u.2.1 * v.2.2 + u.2.2 * v.2.1 - u.2.2 * v.2.2

def MainClaim : Prop :=
  (∀ r s d k g : ℤ,
    expdimG r s d k g = expdimM r s d k g - ((r - s) ^ 2 + (s + 1) * (r + 1) - 1) ∧
    1 + (r - s) ^ 2 + (s + 1) * (r + 1) - 2 = expdimM r s d k g - expdimG r s d k g) ∧
  (∀ r d k g ℓ : ℤ,
    0 ≤ ℓ → ℓ < min k (r + 1) →
    expdimG r ℓ d k g - expdimG r (ℓ - 1) d k g = (r - ℓ) + (k - ℓ) ∧
    expdimG r (ℓ - 1) d k g < expdimG r ℓ d k g) ∧
  (∀ r s d k g ℓ : ℤ,
    0 ≤ ℓ → ℓ ≤ min k (s + 1) →
    expdimG r s d k g - stratumDim r s d k g ℓ = (s + 1 - ℓ) * (k - ℓ) ∧
    stratumDim r s d k g ℓ ≤ expdimG r s d k g ∧
    (stratumDim r s d k g ℓ = expdimG r s d k g ↔ ℓ = min k (s + 1))) ∧
  (∀ d k g : ℤ,
    expdimM 2 0 d k g = 3 * d - k - 2 * g + 2 ∧
    expdimM 3 1 d k g = 4 * d - k - 3 * g + 3 ∧
    (expdimM 2 0 d k g > expdimM 3 1 d k g ↔ d < g - 1)) ∧
  (∀ n d k g : ℤ,
    2 * n = 3 * d - k - 2 * g + 2 →
    (d - k ≥ n ↔ d + k ≤ 2 * g - 2) ∧
    (n > d → d - k > 2 * g - 1)) ∧
  (∀ p : ℤ × ℤ,
    (twistT1 p).1 = p.1 ∧ (twistT1 p).2 = p.2 + 1 ∧
    (twistT2 p).1 = p.1 - 1 ∧ (twistT2 p).2 = p.2 - 1 ∧
    (twistT2 p).1 - (twistT2 p).2 = p.1 - p.2 ∧
    twistT2 (twistT1 p) = (p.1 - 1, p.2) ∧
    2 * (twistT1 p).1 - (twistT1 p).2 = (2 * p.1 - p.2) - 1 ∧
    2 * (twistT2 p).1 - (twistT2 p).2 = (2 * p.1 - p.2) - 1) ∧
  (∀ d k₁ k₂ : ℤ,
    let β : ℤ × ℤ × ℤ := (d, -k₁, -k₂)
    let Kanti : ℤ × ℤ × ℤ := (3, -1, -1)
    pairX2 β (1, 0, 0) = d ∧
    pairX2 β (0, 1, 0) = k₁ ∧
    pairX2 β (0, 0, 1) = k₂ ∧
    pairX2 β Kanti = 3 * d - k₁ - k₂ ∧
    (d = 0 → ((k₁ = 0 ∧ k₂ = -1) ∨ (k₁ = -1 ∧ k₂ = 0)) → pairX2 β Kanti = 1) ∧
    (d = 1 → 0 ≤ k₁ → 0 ≤ k₂ → pairX2 β Kanti ≤ 3) ∧
    (2 ≤ d → k₁ + k₂ ≤ d → 4 ≤ pairX2 β Kanti)) ∧
  (∀ d k kbar : ℤ,
    let β : ℤ × ℤ × ℤ := (d, -(k + kbar), -(2 * k + kbar))
    let Kanti : ℤ × ℤ × ℤ := (3, -1, -2)
    pairX1' β (1, 0, 0) = d ∧
    pairX1' β (0, 1, 0) = kbar ∧
    pairX1' β (0, 0, 1) = k ∧
    pairX1' β Kanti = 3 * d - kbar - 2 * k ∧
    pairX1' (0, 1, 0) Kanti = 0 ∧
    pairX1' (0, 0, 1) Kanti = 1 ∧
    (d = 1 → 0 ≤ k → 0 ≤ kbar → pairX1' β Kanti ≤ 3) ∧
    (2 ≤ d → 2 * k + kbar ≤ d → 4 ≤ pairX1' β Kanti))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_2505_14672
