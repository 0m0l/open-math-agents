import Mathlib

/-!
# Moduli Theory, Stability of Fibrations, and Optimal Symplectic Connections: Asymptotic Expansion of the Donaldson-Futaki Invariant

Source: https://arxiv.org/abs/1911.12701
(Ruadhaí Dervan and Lars Martin Sektnan, "Moduli theory, stability of fibrations and optimal
symplectic connections": Lemma `weight-degree`, the exact `j^n` and `j^{n-1}` expansion formulas
for `W₀(X, H)` and `W₁(X, H) = C(n+m, n-1) * (C₁ + C₂ + C₃ + C₄)` in Section 3.1, Lemma
`W0term`, and the Fano/K-stable consequence in Corollary `cor:noautstable`.)

Conventions mapped to Mathlib:
- Intersection numbers on `X`, `X`, `B`, and the generic fiber `X_b` are represented as rational
  variables satisfying `L^{n+1} = 0` (since `dim B = n`); the resulting Hilbert/weight polynomials
  in the adiabatic parameter `j` are represented explicitly in `Polynomial ℚ`.
- The asymptotic expansion `DF(j) = j^n W₀ + j^{n-1} W₁ + O(j^{n-2})` is stated algebraically
  as the exact vanishing of the `j^{2n}` and `j^{2n-1}` coefficients of the cleared-denominator
  polynomial `DF_num(j) - (W₀ * j^n + W₁ * j^{n-1}) * a₀(j)`.

Not stated:
- Projective varieties, Chow rings, flatness/flattening stratification, Riemann-Roch for schemes,
  optimal symplectic connections, moment maps, GIT weights, and the `L¹`/`L∞`-norm bounds
  (Theorem `l1-bound` and Lemmas `lemma:norm-bound`, `lemma:c0expansion`).

Credit: @yhay81
-/

namespace OMA.S_arxiv_1911_12701

noncomputable def a0Poly (n m : ℕ) (LH : ℕ → ℚ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (n + 1),
    Polynomial.C (((n + m).choose i : ℚ) * LH i) * Polynomial.X ^ i

noncomputable def dfNumPoly (n m : ℕ) (LH KXH KHt HtK : ℕ → ℚ) : Polynomial ℚ :=
  let num1 : Polynomial ℚ :=
    ∑ i ∈ Finset.range (n + 1),
      Polynomial.C (((n + m - 1).choose i : ℚ) * KXH i) * Polynomial.X ^ i
  let mul1 : Polynomial ℚ :=
    ∑ i ∈ Finset.range (n + 1),
      Polynomial.C (((n + m + 1).choose i : ℚ) * KHt i) * Polynomial.X ^ i
  let term2 : Polynomial ℚ :=
    ∑ i ∈ Finset.range (n + 1),
      Polynomial.C (((n + m).choose i : ℚ) * HtK i) * Polynomial.X ^ i
  Polynomial.C (((n : ℚ) + (m : ℚ)) / ((n : ℚ) + (m : ℚ) + 1)) * num1 * mul1 +
    term2 * a0Poly n m LH

noncomputable def W0 (n m : ℕ) (LHn KXHn KHtn HtKn : ℚ) : ℚ :=
  ((n + m).choose n : ℚ) *
    (((m : ℚ) / ((m : ℚ) + 1)) * (KXHn / LHn * KHtn) + HtKn)

noncomputable def W1 (n m : ℕ) (LHn LHn1 KXHn KXHn1 KHtn KHtn1 HtKn1 : ℚ) : ℚ :=
  ((n + m).choose (n - 1) : ℚ) *
    (((m : ℚ) / ((m : ℚ) + 2)) * (KXHn / LHn) * KHtn1 -
      ((m : ℚ) / ((m : ℚ) + 1)) * ((KXHn * LHn1) / LHn ^ 2) * KHtn +
      (KXHn1 / LHn) * KHtn +
      HtKn1)

noncomputable def dfFiber (m : ℕ) (Hbm KXbHbm1 Htbm1 HtmKb : ℚ) : ℚ :=
  ((m : ℚ) / ((m : ℚ) + 1)) * ((KXbHbm1 / Hbm) * Htbm1) + HtmKb

def MainClaim : Prop :=
  (∀ (n m : ℕ) (LH : ℕ → ℚ),
    1 ≤ n → 1 ≤ m →
    (a0Poly n m LH).natDegree ≤ n ∧
    (LH n ≠ 0 → (a0Poly n m LH).natDegree = n)) ∧
  (∀ (n m : ℕ) (LH KXH KHt HtK : ℕ → ℚ),
    1 ≤ n → 1 ≤ m → LH n ≠ 0 →
    let P := dfNumPoly n m LH KXH KHt HtK -
      (Polynomial.C (W0 n m (LH n) (KXH n) (KHt n) (HtK n)) * Polynomial.X ^ n +
        Polynomial.C (W1 n m (LH n) (LH (n - 1)) (KXH n) (KXH (n - 1))
          (KHt n) (KHt (n - 1)) (HtK (n - 1))) * Polynomial.X ^ (n - 1)) * a0Poly n m LH
    P.coeff (2 * n) = 0 ∧ P.coeff (2 * n - 1) = 0) ∧
  (∀ (n m : ℕ) (Ln Hbm KXbHbm1 Htbm1 HtmKb : ℚ),
    Ln ≠ 0 →
    W0 n m (Ln * Hbm) (Ln * KXbHbm1) (Ln * Htbm1) (Ln * HtmKb) =
      ((n + m).choose n : ℚ) * Ln * dfFiber m Hbm KXbHbm1 Htbm1 HtmKb) ∧
  (∀ (n m : ℕ) (Ln Hbm KXbHbm1 Htbm1 HtmKb : ℚ),
    0 < Ln →
    0 < dfFiber m Hbm KXbHbm1 Htbm1 HtmKb →
    0 < W0 n m (Ln * Hbm) (Ln * KXbHbm1) (Ln * Htbm1) (Ln * HtmKb)) ∧
  (∀ (n m : ℕ) (Ln Hbm Htbm1 HtmKb : ℚ),
    Ln ≠ 0 → Hbm ≠ 0 →
    W0 n m (Ln * Hbm) (Ln * Hbm) (Ln * Htbm1) (Ln * HtmKb) =
      ((n + m).choose n : ℚ) * Ln * (((m : ℚ) / ((m : ℚ) + 1)) * Htbm1 + HtmKb))

theorem main : MainClaim := by sorry

end OMA.S_arxiv_1911_12701
