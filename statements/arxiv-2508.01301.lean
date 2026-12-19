import Mathlib

/-!
# A sign identity and the closed form of the exponent Φ in a Garvan-type determinant formula

Source: https://arxiv.org/abs/2508.01301, proof of the proposition labelled prop:genus1multi in
the LaTeX source and the Remark after it (D. Levin, H.-G. Shin and A. Zuevsky, "Determinant Representations for
Garvan Formula").

The paper states two elementary facts that it uses to match sign conventions:

* (Remark after the proposition) for every natural number n,
  (-1)^(n(n+1)/2) i^n = (-1)^(n(n-1)/2) i^(-n) "identically" in the complex numbers;
* (end of the proof of the proposition) for nonnegative integers m_1, ..., m_r and
  n_1, ..., n_s with N = Σ m_i = Σ n_j, the exponent
  Φ = Σ_{i,j} m_i n_j - Σ_{i<k} m_i m_k - Σ_{j<l} n_j n_l
  has the closed form Φ = (Σ m_i^2 + Σ n_j^2) / 2.

Conventions: n(n+1)/2 and n(n-1)/2 are natural-number divisions (both exact), i^(-n) is the
integer power `Complex.I ^ (-(n : ℤ))`; the vectors are `Fin r → ℕ` and `Fin s → ℕ`, Φ is
computed in ℤ, and the closed form is stated as 2Φ = Σ m_i^2 + Σ n_j^2.

Credit: @yhay81

Not stated: the theta-function identities of the paper (the propositions on genus one and genus two) and the
abstract's question about genus-two modular forms.
-/

namespace OMA.S_arxiv_2508_01301

/-- The exponent Φ of the paper for multiplicity vectors `m` and `n`. -/
def phi {r s : ℕ} (m : Fin r → ℕ) (n : Fin s → ℕ) : ℤ :=
  (∑ i, ∑ j, (m i : ℤ) * n j) - (∑ i, ∑ k, if i < k then (m i : ℤ) * m k else 0) -
    (∑ j, ∑ l, if j < l then (n j : ℤ) * n l else 0)

theorem main :
    (∀ n : ℕ, (-1 : ℂ) ^ (n * (n + 1) / 2) * Complex.I ^ n =
        (-1 : ℂ) ^ (n * (n - 1) / 2) * Complex.I ^ (-(n : ℤ))) ∧
    (∀ (r s : ℕ) (m : Fin r → ℕ) (n : Fin s → ℕ), ∑ i, m i = ∑ j, n j →
        2 * phi m n = (∑ i, (m i : ℤ) ^ 2) + ∑ j, (n j : ℤ) ^ 2) := by
  sorry

end OMA.S_arxiv_2508_01301
