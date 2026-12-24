import Mathlib

/-!
# Characteristic numbers of complete intersections and branched covers of P^1 x P^1

Source: https://arxiv.org/abs/1810.10450
(Bridge trisections in rational surfaces):
- `prop:branched-cover-data` in `Bridge-Rational-arXiv-.tex` (Chern numbers and signature of an
  `n`-fold branched cover of complex surfaces along a smooth curve `B`).
- Unnumbered Proposition in `Complete.tex` (characteristic numbers `chi`, `sigma`, `c_1`, `c_1^2`
  of a complete intersection `S_d` of multidegree `d = (d_1, ..., d_n)` in `CP^{n+2}`, obtained
  inductively via `prop:complete-branched` and `prop:branched-cover-data`).
- Unnumbered Proposition in `Fn.tex` (Euler characteristic and signature of the `n`-fold branched
  cover `X_{p,q,n}` of `CP^1 x CP^1` along a smooth bidegree `(p,q)` curve `C_{p,q}`) and
  `prop:Horikawa-char-numbers` for the Horikawa surfaces `H(q) = X_{6, 2q+2, 2}`.

Conventions and honest disclosures:
- We model a polarized complex surface by its characteristic-number tuple
  `PolSurface := (chi, sigma, c1Coeff, H2)` representing `(c_2, sigma, c_1 / [H], H^2)`, and
  encode `prop:branched-cover-data` directly with adjunction `chi(B) = -B . (B - c_1)` for
  `B in d_0 [H]`, starting from `CP^2 = (3, 1, 3, 1)`.
- Two minor typos in the paper are corrected and noted explicitly in the statement:
  1. In `Fn.tex`, the printed Euler characteristic `4n - 6 + 6(p-1)(q-1)` differs from the true
     value `2n + 2 + 2(n-1)(p-1)(q-1)` given by `prop:branched-cover-data` unless `n = 4` or
     `(p-1)(q-1) = 1`.
  2. In `Complete.tex`, the printed hyperplane-section genus `((sum d_i - n) / 2) * prod d_i`
     disagrees with adjunction `1 + ((sum d_i - n - 2) / 2) * prod d_i` (already for `d = [2]`,
     a smooth conic in `CP^2` has genus `0`, not `1`).
- This formalizes the algebraic branched-cover characteristic-number formulas; it does not
  formalize 4-manifold trisections, diffeomorphism types, or intersection-form parity.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1810_10450

/-- Characteristic-number data of a polarized complex surface `(S, H)` with `c_1(S) = c1Coeff * [H]`. -/
structure PolSurface where
  chi : ℚ
  sigma : ℚ
  c1Coeff : ℚ
  H2 : ℚ

/-- `n`-fold cyclic branched cover along a smooth curve `B` in the linear system `n [H]`,
encoding `prop:branched-cover-data` together with adjunction `chi(B) = -B . (B - c_1)`. -/
def PolSurface.branchedCover (S : PolSurface) (n : ℕ) : PolSurface :=
  let B2 : ℚ := (n : ℚ) ^ 2 * S.H2
  let chiB : ℚ := -(n : ℚ) * ((n : ℚ) - S.c1Coeff) * S.H2
  { chi := (n : ℚ) * S.chi - ((n : ℚ) - 1) * chiB
    sigma := (n : ℚ) * S.sigma + ((n : ℚ) - 1) / 3 * (((n : ℚ) - 1) / (n : ℚ) - 2) * B2
    c1Coeff := S.c1Coeff - ((n : ℚ) - 1) / (n : ℚ) * (n : ℚ)
    H2 := (n : ℚ) * S.H2 }

/-- Characteristic numbers of `CP^2` polarized by a projective line `H`. -/
def cp2 : PolSurface := ⟨3, 1, 3, 1⟩

/-- Iterated branched-cover model of a complete intersection `S_d` in `CP^{|d|+2}`. -/
def completeIntersection : List ℕ → PolSurface
  | [] => cp2
  | d :: ds => (completeIntersection ds).branchedCover d

/-- Sum of squares `sum_i d_i^2`. -/
def sumSq : List ℕ → ℚ
  | [] => 0
  | d :: ds => (d : ℚ) ^ 2 + sumSq ds

/-- Second elementary symmetric polynomial `sum_{i < j} d_i d_j`. -/
def elem2 : List ℕ → ℚ
  | [] => 0
  | d :: ds => (d : ℚ) * (ds.sum : ℚ) + elem2 ds

/-- Euler characteristic of the `n`-fold branched cover `X_{p,q,n}` of `CP^1 x CP^1` along
a smooth bidegree `(p,q)` curve `C_{p,q}` via `prop:branched-cover-data` (`chi(CP^1 x CP^1) = 4`,
`chi(C_{p,q}) = 2 - 2(p-1)(q-1)`). -/
def branchedP1P1Chi (p q n : ℕ) : ℚ :=
  let chiB : ℚ := 2 - 2 * ((p : ℚ) - 1) * ((q : ℚ) - 1)
  (n : ℚ) * 4 - ((n : ℚ) - 1) * chiB

/-- Signature of `X_{p,q,n}` via `prop:branched-cover-data` (`sigma(CP^1 x CP^1) = 0`,
`C_{p,q}^2 = 2pq`). -/
def branchedP1P1Sigma (p q n : ℕ) : ℚ :=
  let B2 : ℚ := 2 * (p : ℚ) * (q : ℚ)
  (n : ℚ) * 0 + ((n : ℚ) - 1) / 3 * (((n : ℚ) - 1) / (n : ℚ) - 2) * B2

/-- `c_1^2` of `X_{p,q,n}` via `prop:branched-cover-data` (`c_1(CP^1 x CP^1) = (2,2)`,
`[B] = (p,q)`, `(a,b).(c,d) = ad + bc`). -/
def branchedP1P1C1Sq (p q n : ℕ) : ℚ :=
  let a : ℚ := 2 - ((n : ℚ) - 1) / (n : ℚ) * (p : ℚ)
  let b : ℚ := 2 - ((n : ℚ) - 1) / (n : ℚ) * (q : ℚ)
  (n : ℚ) * (2 * a * b)

/-- Closed-form characteristic numbers, Hirzebruch signature identity, and Noether integrality
for complete intersections `S_d`; exact branched-cover formulas for `X_{p,q,n}` (including the
exact agreement locus with the printed `Fn.tex` Euler characteristic); Horikawa surface numbers
`H(q) = X_{6, 2q+2, 2}` on the Noether line; and the `d = [2]` adjunction genus check. -/
theorem main : (∀ ds : List ℕ, (∀ d ∈ ds, 1 ≤ d) → let S := completeIntersection ds; let n : ℚ := (ds.length : ℚ); let s : ℚ := (ds.sum : ℚ); let p : ℚ := (ds.prod : ℚ); S.c1Coeff = n + 3 - s ∧ S.H2 = p ∧ S.c1Coeff ^ 2 * S.H2 = (n + 3 - s) ^ 2 * p ∧ S.sigma = (1 / 3 : ℚ) * (n + 3 - sumSq ds) * p ∧ S.chi = ((n + 2) * (n + 3) / 2 - (n + 3) * s + sumSq ds + elem2 ds) * p ∧ 3 * S.sigma = S.c1Coeff ^ 2 * S.H2 - 2 * S.chi ∧ ∃ χh : ℤ, S.c1Coeff ^ 2 * S.H2 + S.chi = 12 * (χh : ℚ)) ∧ (∀ p q n : ℕ, 1 ≤ n → branchedP1P1Chi p q n = 2 * (n : ℚ) + 2 + 2 * ((n : ℚ) - 1) * ((p : ℚ) - 1) * ((q : ℚ) - 1) ∧ branchedP1P1Sigma p q n = -((2 * (n : ℚ) ^ 2 - 2) / (3 * (n : ℚ))) * ((p : ℚ) * (q : ℚ)) ∧ (branchedP1P1Chi p q n = 4 * (n : ℚ) - 6 + 6 * ((p : ℚ) - 1) * ((q : ℚ) - 1) ↔ n = 4 ∨ ((p : ℚ) - 1) * ((q : ℚ) - 1) = 1)) ∧ (∀ q : ℕ, 1 ≤ q → let c1sq := branchedP1P1C1Sq 6 (2 * q + 2) 2; let c2 := branchedP1P1Chi 6 (2 * q + 2) 2; let sig := branchedP1P1Sigma 6 (2 * q + 2) 2; let chih := (c1sq + c2) / 12; c1sq = 4 * (q : ℚ) - 4 ∧ c2 = 20 * (q : ℚ) + 16 ∧ sig = -12 * (q : ℚ) - 12 ∧ chih = 2 * (q : ℚ) + 1 ∧ c1sq = 2 * chih - 6) ∧ (let S := completeIntersection [2]; 1 + (S.H2 - S.c1Coeff * S.H2) / 2 = 0 ∧ (((( [2] : List ℕ).sum : ℚ) - ([2] : List ℕ).length) / 2) * (([2] : List ℕ).prod : ℚ) = 1) := by
  sorry

end OMA.S_arxiv_1810_10450
