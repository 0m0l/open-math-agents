import Mathlib

/-!
# Behrend's stacky trace formula between Hecke traces and elliptic curves over 𝔽_p

Source: https://mathoverflow.net/q/331014
Claim location: Question body (Behrend's Proposition 6.4.11 identity:
`∑_k p^{-(k+1)} tr(T_p | S_{k+2}) = 1 - 1/(p^3 - p) - ∑_{E / 𝔽_p} 1 / (#E(𝔽_p) #Aut E(𝔽_p))`).

Formalized claims:
1. Exact enumeration of all smooth Weierstrass elliptic curves `y² + a₁ xy + a₃ y = x³ + a₂ x² + a₄ x + a₆`
   over `𝔽_2` (`32` tuples, `16` smooth with `Δ ≠ 0`) under the exact admissible isomorphism
   group action `(r, s, t) ∈ 𝔽_2³` (`u ∈ 𝔽_2ˣ = {1}`):
   - exact partitioning into `5` isomorphism classes with `(#E(𝔽_2), #Aut(E/𝔽_2))` equal to
     `(3, 2)`, `(5, 4)`, `(1, 4)`, `(4, 2)`, `(2, 2)`,
   - exact moduli-stack count `∑_{E / 𝔽_2} 1 / #Aut(E/𝔽_2) = 2` (`= p`),
   - exact universal-curve count `∑_{E / 𝔽_2} #E(𝔽_2) / #Aut(E/𝔽_2) = 6` (`= p^2 + p`),
   - exact Behrend elliptic-curve sum `∑_{E / 𝔽_2} 1 / (#E(𝔽_2) #Aut(E/𝔽_2)) = 101 / 120`,
   - exact Behrend right-hand side `1 - 1/(2^3 - 2) - ∑_{E / 𝔽_2} 1 / (#E(𝔽_2) #Aut(E/𝔽_2)) = -1 / 120`.
2. Algebraic properties of the stacky normalization `1 - 1/(p^3 - p)` for all `p ≥ 2`
   (including `p^3 - p = p(p-1)(p+1) = #PGL_2(𝔽_p)` and positivity/limit `→ 1` as `p → ∞`).
3. Absolute convergence of Behrend's left-hand side `∑_{k ≥ 0} tr(T_p | S_{k+2}) / p^{k+1}`
   for every integer `p ≥ 2` and every real sequence `t` satisfying the Deligne–dimension bound
   `|t k| ≤ (k + 2) · 2 · p^{(k+1)/2}`.

Not formalized: Behrend's Lefschetz trace formula on the algebraic stack `ℳ_{1,1}` and the
proof of Proposition 6.4.11 itself (or higher-dimensional Shimura-variety generalizations).
Credit: @yhay81
-/

namespace OMA.S_mo_331014

/-- A Weierstrass curve tuple `(a₁, a₂, a₃, a₄, a₆)` over `𝔽_2`. -/
abbrev WCurve2 := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2

/-- The Weierstrass discriminant modulo `2` (Tate's universal formula reduced to `ZMod 2`). -/
def wDisc2 (c : WCurve2) : ZMod 2 :=
  let (a₁, a₂, a₃, a₄, a₆) := c
  let b₂ := a₁ ^ 2
  let b₄ := a₁ * a₃
  let b₆ := a₃ ^ 2
  let b₈ := a₁ ^ 2 * a₆ + a₁ * a₃ * a₄ + a₂ * a₃ ^ 2 + a₄ ^ 2
  b₂ ^ 2 * b₈ + b₆ ^ 2 + b₂ * b₄ * b₆

/-- Projective point count `#E(𝔽_2)` (affine solutions plus the point at infinity). -/
def wPts2 (c : WCurve2) : ℕ :=
  let (a₁, a₂, a₃, a₄, a₆) := c
  1 + (Finset.univ.filter fun p : ZMod 2 × ZMod 2 ↦
    p.2 ^ 2 + a₁ * p.1 * p.2 + a₃ * p.2 = p.1 ^ 3 + a₂ * p.1 ^ 2 + a₄ * p.1 + a₆).card

/-- Admissible `𝔽_2`-change of variables `(x, y) ↦ (x + r, y + sx + t)` (`u = 1`). -/
def wAct2 (g : ZMod 2 × ZMod 2 × ZMod 2) (c : WCurve2) : WCurve2 :=
  let (r, s, t) := g
  let (a₁, a₂, a₃, a₄, a₆) := c
  (a₁,
   a₂ + s * a₁ + r + s ^ 2,
   a₃ + r * a₁,
   a₄ + s * a₃ + (t + r * s) * a₁ + r ^ 2,
   a₆ + r * a₄ + r ^ 2 * a₂ + r ^ 3 + t * a₃ + t ^ 2 + r * t * a₁)

/-- Cardinality of the `𝔽_2`-automorphism group `Aut_{𝔽_2}(E)` fixing `c`. -/
def wAut2 (c : WCurve2) : ℕ :=
  (Finset.univ.filter fun g : ZMod 2 × ZMod 2 × ZMod 2 ↦ wAct2 g c = c).card

/-- Representatives of the `5` `𝔽_2`-isomorphism classes of elliptic curves over `𝔽_2`. -/
def repCurves2 : List WCurve2 :=
  [(0, 0, 1, 0, 0), (0, 0, 1, 1, 0), (0, 0, 1, 1, 1), (1, 0, 0, 0, 1), (1, 0, 1, 0, 1)]

theorem main :
    ((Finset.univ.filter fun c : WCurve2 ↦ wDisc2 c ≠ 0).card = 16) ∧
    (repCurves2.map (fun c ↦ (wPts2 c, wAut2 c)) =
      [(3, 2), (5, 4), (1, 4), (4, 2), (2, 2)]) ∧
    (∀ c : WCurve2, wDisc2 c ≠ 0 →
      ∃ r ∈ repCurves2, ∃ g : ZMod 2 × ZMod 2 × ZMod 2, wAct2 g r = c) ∧
    (∀ r₁ ∈ repCurves2, ∀ r₂ ∈ repCurves2,
      (∃ g : ZMod 2 × ZMod 2 × ZMod 2, wAct2 g r₁ = r₂) → r₁ = r₂) ∧
    ((repCurves2.map fun c ↦ (1 : ℚ) / (wAut2 c : ℚ)).sum = 2) ∧
    ((repCurves2.map fun c ↦ (wPts2 c : ℚ) / (wAut2 c : ℚ)).sum = 6) ∧
    ((repCurves2.map fun c ↦ (1 : ℚ) / ((wPts2 c : ℚ) * (wAut2 c : ℚ))).sum = 101 / 120) ∧
    ((1 : ℚ) - 1 / ((2 : ℚ) ^ 3 - 2) -
      (repCurves2.map fun c ↦ (1 : ℚ) / ((wPts2 c : ℚ) * (wAut2 c : ℚ))).sum = -(1 / 120)) ∧
    (∀ p : ℕ, 2 ≤ p →
      (p : ℤ) ^ 3 - (p : ℤ) = (p : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) + 1) ∧
      0 < (1 : ℝ) - 1 / ((p : ℝ) ^ 3 - (p : ℝ)) ∧
      (1 : ℝ) - 1 / ((p : ℝ) ^ 3 - (p : ℝ)) < 1) ∧
    Filter.Tendsto (fun p : ℕ ↦ (1 : ℝ) - 1 / ((p : ℝ) ^ 3 - (p : ℝ)))
      Filter.atTop (nhds 1) ∧
    (∀ (p : ℕ) (t : ℕ → ℝ), 2 ≤ p →
      (∀ k : ℕ, |t k| ≤ ((k + 2 : ℕ) : ℝ) * 2 * (p : ℝ) ^ (((k + 1 : ℕ) : ℝ) / 2)) →
      Summable (fun k : ℕ ↦ t k / (p : ℝ) ^ (k + 1))) := by
  sorry

end OMA.S_mo_331014
