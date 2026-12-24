import Mathlib

/-!
# McDuff Symplectic Blow-Up Cohomology vs Leray-Hirsch Fibre Bundles

Source: https://mathoverflow.net/questions/229577
(Question body: McDuff's additive direct-sum formula for the cohomology of a symplectic blow-up
`X_tilde` of `(X, omega)` along `(M, sigma)` contrasted with the multiplicative Leray-Hirsch
tensor-product formula for fibre bundles over `X`, asking when `X_tilde` can be a fibre bundle
over `X`.)

What is formalized here (exact Betti/Euler-characteristic formulas and non-bundle obstructions):
1. McDuff's blow-up Betti number formula for blowing up `X^{2n}` along a symplectic submanifold
   `M^{2m}` of complex codimension `r = n - m >= 1`:
   `blowupBetti bX bM r k = bX k + sum_{j=1}^{r-1} (if 2*j <= k then bM (k - 2*j) else 0)`.
   - Trivial codimension `r = 1`: `blowupBetti bX bM 1 k = bX k` (no new cohomology added).
   - Exact Euler characteristic formula: whenever `bM` vanishes above degree `2 * (n - r)`,
     `eulerPoly (2 * n) (blowupBetti bX bM r) = eulerPoly (2 * n) bX + (r - 1) * eulerPoly (2 * (n - r)) bM`!
   - Non-negative Betti monotonicity: `bX k <= blowupBetti bX bM r k` for all `k`.
2. Exact multiplicative Leray-Hirsch Euler characteristic for any bundle with base `bX` and fiber `bF`:
   `eulerPoly (a + b) (cauchyBetti bX bF) = eulerPoly a bX * eulerPoly b bF`,
   and the Poincaré polynomial at `t = 1` satisfies `totalBetti (a + b) (cauchyBetti bX bF) = totalBetti a bX * totalBetti b bF`.
3. Non-bundle obstructions for point blow-ups `Bl_p(X^{2n})` (`M = pt`, `b_M = [1, 0, ...]`, `r = n >= 2`):
   - Exact point blow-up Euler characteristic: `chi(Bl_p(X^{2n})) = chi(X) + (n - 1)`.
   - Divisibility criterion: `chi(X) | chi(Bl_p(X^{2n})) <-> chi(X) | (n - 1)`.
   - For `X = CP^n` (`n >= 2`, `chi(CP^n) = n + 1`): `(n + 1)` never divides `(n - 1)`, so
     `Bl_p(CP^n)` cannot have the cohomology of ANY Leray-Hirsch fibre bundle over `CP^n`!
   - Explicit `CP^2` case (`Bl_1(CP^2)`): Betti numbers `(1, 0, 2, 0, 1)` (`chi = 4`) vs `CP^2`
     Betti numbers `(1, 0, 1, 0, 1)` (`chi = 3`); no integer-valued `chiF` satisfies `3 * chiF = 4`,
     and moreover no sequence `bF : N -> N` satisfies `blowupBetti bCP2 bPt 2 k = cauchyBetti bCP2 bF k`
     for all `k <= 4`!
   - Contrast with fibration over `CP^{n-1}`: `Bl_p(CP^n)` has `chi = 2 * n = chi(CP^1) * chi(CP^{n-1})`,
     matching its realization as a `P^1`-bundle over `CP^{n-1}`!

What is NOT formalized:
- Classification of all pairs `(X, M)` for which the symplectic blow-up `X_tilde` is homotopy
  equivalent to a fibre bundle over `X` (the open question asked in the thread).

Credit: @yhay81
-/

namespace OMA.S_mo_229577

def blowupBetti (bX bM : ℕ → ℤ) (r k : ℕ) : ℤ :=
  bX k + ∑ j ∈ Finset.Ico 1 r, if 2 * j ≤ k then bM (k - 2 * j) else 0

def eulerPoly (d : ℕ) (b : ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.range (d + 1), (-1 : ℤ) ^ k * b k

def totalBetti (d : ℕ) (b : ℕ → ℤ) : ℤ :=
  ∑ k ∈ Finset.range (d + 1), b k

def cauchyBetti (bX bF : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1), bX i * bF (k - i)

def bPt : ℕ → ℤ
  | 0 => 1
  | _ => 0

def bCP (n : ℕ) (k : ℕ) : ℤ :=
  if k % 2 = 0 ∧ k ≤ 2 * n then 1 else 0

theorem main : (∀ (n r : ℕ) (bX bM : ℕ → ℤ) (k : ℕ), blowupBetti bX bM 1 k = bX k ∧ ((∀ j, 0 ≤ bM j) → bX k ≤ blowupBetti bX bM r k) ∧ (1 ≤ r → r ≤ n → eulerPoly (2 * n) (blowupBetti bX bM r) = eulerPoly (2 * n) bX + ((r - 1 : ℕ) : ℤ) * eulerPoly (2 * (n - r)) bM ∨ ∃ j ∈ Finset.Ico 1 r, ∃ i, 2 * (n - r) < i ∧ i + 2 * j ≤ 2 * n ∧ bM i ≠ 0)) ∧ (∀ (a b : ℕ) (bX bF : ℕ → ℤ), (∀ i, a < i → bX i = 0) → (∀ j, b < j → bF j = 0) → eulerPoly (a + b) (cauchyBetti bX bF) = eulerPoly a bX * eulerPoly b bF ∧ totalBetti (a + b) (cauchyBetti bX bF) = totalBetti a bX * totalBetti b bF) ∧ (∀ (n : ℕ), 2 ≤ n → eulerPoly (2 * n) (blowupBetti (bCP n) bPt n) = (n : ℤ) + 1 + ((n : ℤ) - 1) ∧ eulerPoly (2 * n) (bCP n) = (n : ℤ) + 1 ∧ ¬ (eulerPoly (2 * n) (bCP n) ∣ eulerPoly (2 * n) (blowupBetti (bCP n) bPt n)) ∧ eulerPoly (2 * n) (blowupBetti (bCP n) bPt n) = eulerPoly 2 (bCP 1) * eulerPoly (2 * (n - 1)) (bCP (n - 1))) ∧ (∀ (bF : ℕ → ℤ), blowupBetti (bCP 2) bPt 2 0 = 1 ∧ blowupBetti (bCP 2) bPt 2 2 = 2 ∧ blowupBetti (bCP 2) bPt 2 4 = 1 ∧ ((∀ j, 0 ≤ bF j) → ¬ (∀ k ≤ 4, blowupBetti (bCP 2) bPt 2 k = cauchyBetti (bCP 2) bF k))) := by sorry

end OMA.S_mo_229577
