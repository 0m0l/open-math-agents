import Mathlib

/-!
# GSp₄ Weight-Space Difference for Verma Modules and L(λ₂)

Source: `arxiv-2601.11271`, `improvement.tex`, Lemma `euler-char-computation`,
part (1), claim (2) (lines 1683–1800, eq. (11), cases (a)–(d)).
URL: https://arxiv.org/abs/2601.11271

This formalizes the exact combinatorial and representation-theoretic weight-space
computation proving `w_{λ₀} L(λ₂) - w_{λ₀+α} L(λ₂) = 1` for every weight
`λ₀ = (a, b)` in the lowest `ρ`-shifted alcove `C₀` of `GSp₄` (`C₂`), with prime
parameter `p` (`p ≥ 4` is forced by `C₀ ≠ ∅`).

Conventions matching the paper:
- Weights lie in `ℤ × ℤ`, simple roots `α = (1, -1)` (short, Levi `M`) and
  `β = (0, 2)` (long), positive roots `α, β, α + β = (1, 1), 2α + β = (2, 0)`,
  half-sum `ρ = (2, 1)`.
- Coroots pair as `⟨(x, y), α^∨⟩ = x - y`, `⟨(x, y), β^∨⟩ = y`,
  `⟨(x, y), (α+β)^∨⟩ = x + y`, `⟨(x, y), (2α+β)^∨⟩ = x`.
- Lowest alcove `C₀`: `0 < ⟨λ₀ + ρ, γ^∨⟩ < p` for all `γ ∈ Φ⁺`, equivalently
  `0 ≤ b`, `b ≤ a`, and `a + b ≤ p - 4`.
- Affine Weyl reflections (`s_{γ, n} · λ = s_{γ, n}(λ + ρ) - ρ`):
  `λ₁ = s_{α+β, 1} · λ₀ = (p - b - 3, p - a - 3)`,
  `λ₂ = s_{2α+β, 1} · λ₁ = (p + b - 1, p - a - 3)`,
  `λ'₁ = s_{α, 0} · λ₁ = (p - a - 4, p - b - 2)`,
  `λ'₂ = s_{α, 0} · λ₂ = (p - a - 4, p + b)`,
  `μ₂ = s_{β, 0} · λ₂ = s_{α, 1} · λ₀ = (p + b - 1, a - p + 1)`.
- PBW weight multiplicity of `μ` in the parabolic Verma module `Ver_P W(λ)`
  (for `λ - μ = N α + M β`):
  `wGSp4 N M = |{(x, y) ∈ ℕ² : x + 2y ≤ N, x + y ≤ M}|` (and `0` if `N < 0 ∨ M < 0`).
  Equivalently, `Ver_P W(λ)` has basis monomials in `x_{-α-β}, x_{-2α-β}` applied
  to the `SL₂`-Weyl module `W(λ)` (whose weights are `λ, λ - α, ..., s_α(λ)`).
- Part (a) proves the closed floor-sum formula for `wGSp4 N M` in both regimes
  `N ≥ M ≥ 0` and `M ≥ N ≥ 0`.
- Parts (a)–(d) compute `w_{λ₀}(λ) - w_{λ₀+α}(λ)` for `λ ∈ {λ₂, λ₁, λ'₁, λ'₂}`,
  covering all three subregions of `C₀`: `C'₀` (`2a < p - 4`), the wall
  `2a = p - 4`, and `C''₀` (`2a > p - 4`).
- Plugging these into the paper's Borel-BGG identity (eq. (11), noting that
  `w_{λ₀}(μ₂) = 1` and `w_{λ₀+α}(μ₂) = 1` in `Ver_P W(μ₂)` while the `SL₂`-simple
  quotient `L_M(μ₂)` satisfies `w_{λ₀}(L_M(μ₂)) = 0` and `w_{λ₀+α}(L_M(μ₂)) = 1`,
  yielding the `-1` contribution at `μ = λ₀ + α` and `0` at `μ = λ₀`) gives
  `w_{λ₀} L(λ₂) - w_{λ₀+α} L(λ₂) = 1`.

Not formalized: the characteristic-`p` coherent cohomology, the full BGG complex
construction, or parts (2)–(3) of Lemma `euler-char-computation`.
Note on source text: line 1705 prints `w_{λ_i+α}` (typo for `w_{λ_0+α}`), and
`w_{λ_0}(μ_2) = 1` at line 1717 refers to the extra `-1` contribution of
`Ver_P L_M(μ_2)` at `μ = λ_0 + α` in eq. (11).

Credit: @yhay81
-/

namespace OMA.S_arxiv_2601_11271

abbrev Wt : Type := ℤ × ℤ

def alpha : Wt := (1, -1)
def beta : Wt := (0, 2)
def rho : Wt := (2, 1)

def pairAlpha (w : Wt) : ℤ := w.1 - w.2
def pairBeta (w : Wt) : ℤ := w.2
def pairAlphaBeta (w : Wt) : ℤ := w.1 + w.2
def pairTwoAlphaBeta (w : Wt) : ℤ := w.1

def affRefl (root : Wt) (pair : Wt → ℤ) (n p : ℤ) (lam : Wt) : Wt :=
  let s := lam + rho
  let k := n * p - pair s
  (s.1 + k * root.1 - rho.1, s.2 + k * root.2 - rho.2)

def inC0 (p : ℤ) (lam0 : Wt) : Prop :=
  let s := lam0 + rho
  (0 < pairAlpha s ∧ pairAlpha s < p) ∧
  (0 < pairBeta s ∧ pairBeta s < p) ∧
  (0 < pairAlphaBeta s ∧ pairAlphaBeta s < p) ∧
  (0 < pairTwoAlphaBeta s ∧ pairTwoAlphaBeta s < p)

def lam1 (p : ℤ) (lam0 : Wt) : Wt := affRefl (1, 1) pairAlphaBeta 1 p lam0
def lam2 (p : ℤ) (lam0 : Wt) : Wt := affRefl (2, 0) pairTwoAlphaBeta 1 p (lam1 p lam0)
def lam1' (p : ℤ) (lam0 : Wt) : Wt := affRefl alpha pairAlpha 0 p (lam1 p lam0)
def lam2' (p : ℤ) (lam0 : Wt) : Wt := affRefl alpha pairAlpha 0 p (lam2 p lam0)
def mu2 (p : ℤ) (lam0 : Wt) : Wt := affRefl beta pairBeta 0 p (lam2 p lam0)

/-- Coordinates `(N, M)` expressing `lam - mu = N * alpha + M * beta` when `2 ∣ (d1 + d2)`. -/
def coeffN (lam mu : Wt) : ℤ := lam.1 - mu.1
def coeffM (lam mu : Wt) : ℤ := ((lam.1 - mu.1) + (lam.2 - mu.2)) / 2

/-- PBW weight multiplicity `|{ (x, y) ∈ ℕ² : x + 2y ≤ N, x + y ≤ M }|`, `0` if `N < 0 ∨ M < 0`. -/
def wGSp4 (N M : ℤ) : ℕ :=
  if N < 0 ∨ M < 0 then 0
  else
    ((Finset.range (M.toNat + 1)).product (Finset.range (N.toNat + 1))).filter
      (fun xy => (xy.1 : ℤ) + 2 * (xy.2 : ℤ) ≤ N ∧ (xy.1 : ℤ) + (xy.2 : ℤ) ≤ M) |>.card

/-- Weight multiplicity `w_mu(Ver_P W(lam))` for `lam - mu` in the root lattice. -/
def wVer (lam mu : Wt) : ℤ :=
  if (lam.1 - mu.1 + lam.2 - mu.2) % 2 = 0 then
    (wGSp4 (coeffN lam mu) (coeffM lam mu) : ℤ)
  else 0

/-- Paper's eq. (11) expression for `w_mu L(lam2)` at `mu = lam0` and `mu = lam0 + alpha`. -/
def wL2Lam0 (p : ℤ) (lam0 : Wt) : ℤ :=
  wVer (lam2 p lam0) lam0 - wVer (lam2' p lam0) lam0 -
  wVer (lam1 p lam0) lam0 + wVer (lam1' p lam0) lam0

def wL2Lam0Alpha (p : ℤ) (lam0 : Wt) : ℤ :=
  wVer (lam2 p lam0) (lam0 + alpha) - wVer (lam2' p lam0) (lam0 + alpha) -
  wVer (lam1 p lam0) (lam0 + alpha) + wVer (lam1' p lam0) (lam0 + alpha) - 1

/-- Explicit `GSp4` Verma weight difference lemma (arXiv:2601.11271, Lemma `euler-char-computation`). -/
theorem main :
    (∀ (p a b : ℤ),
      inC0 p (a, b) ↔ 0 ≤ b ∧ b ≤ a ∧ a + b ≤ p - 4) ∧
    (∀ (p a b : ℤ),
      lam1 p (a, b) = (p - b - 3, p - a - 3) ∧
      lam2 p (a, b) = (p + b - 1, p - a - 3) ∧
      lam1' p (a, b) = (p - a - 4, p - b - 2) ∧
      lam2' p (a, b) = (p - a - 4, p + b) ∧
      mu2 p (a, b) = (p + b - 1, a - p + 1) ∧
      mu2 p (a, b) = affRefl alpha pairAlpha 1 p (a, b)) ∧
    -- Part (a): closed floor-sum formulas for wGSp4 N M
    (∀ (N M : ℤ), 0 ≤ M → M ≤ N →
      (wGSp4 N M : ℤ) =
        ∑ i ∈ Finset.range (M.toNat + 1), (min ((N - i) / 2) (M - i) + 1)) ∧
    (∀ (N M : ℤ), 0 ≤ N → N ≤ M →
      (wGSp4 N M : ℤ) =
        ∑ i ∈ Finset.range (N.toNat + 1), ((N - i) / 2 + 1)) ∧
    -- Exact difference w(N, M) - w(N - 1, M)
    (∀ (N M : ℤ), 0 ≤ M → M < N → N ≤ 2 * M + 2 →
      (wGSp4 N M : ℤ) - (wGSp4 (N - 1) M : ℤ) = N / 2 - (N - M - 1)) ∧
    (∀ (N M : ℤ), 0 ≤ N → N ≤ M →
      (wGSp4 N M : ℤ) - (wGSp4 (N - 1) M : ℤ) = N / 2 + 1) ∧
    -- Cases (a), (b), (c), (d) and final cancellation on all of C0
    (∀ (p a b : ℤ), inC0 p (a, b) →
      (wVer (lam2 p (a, b)) (a, b) - wVer (lam2 p (a, b)) ((a, b) + alpha) =
        (p + b - a - 1) / 2 - b) ∧
      (wVer (lam1 p (a, b)) (a, b) - wVer (lam1 p (a, b)) ((a, b) + alpha) =
        (p - a - b - 3) / 2 + 1) ∧
      (wVer (lam1' p (a, b)) (a, b) - wVer (lam1' p (a, b)) ((a, b) + alpha) =
        if 2 * a ≤ p - 4 then (p - 2 * a - 4) / 2 + 1 else 0) ∧
      (wVer (lam2' p (a, b)) (a, b) - wVer (lam2' p (a, b)) ((a, b) + alpha) =
        if 2 * a ≤ p - 4 then (p - 2 * a - 4) / 2 + 1 else 0) ∧
      (wVer (lam2' p (a, b)) (a, b) - wVer (lam2' p (a, b)) ((a, b) + alpha) =
        wVer (lam1' p (a, b)) (a, b) - wVer (lam1' p (a, b)) ((a, b) + alpha)) ∧
      (wVer (mu2 p (a, b)) (a, b) = 1 ∧ wVer (mu2 p (a, b)) ((a, b) + alpha) = 1) ∧
      (wL2Lam0 p (a, b) - wL2Lam0Alpha p (a, b) = 1)) := by
  sorry

end OMA.S_arxiv_2601_11271
