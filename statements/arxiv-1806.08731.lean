import Mathlib

/-!
# The weight-shifting monomial bijection

Valentina Beorchia, Paolo Lella, and Enrico Schlesinger,
*The maximum genus problem for locally Cohen-Macaulay space curves*, Section 5.
https://arxiv.org/abs/1806.08731

The map ψ identifies the monomial basis of R with that of M using the
explicit exponents in the paper. With weights 1, 2, and 3 it shifts the
weight of every basis element up by 3m, and its inverse has the stated exponents.
-/

namespace OMA.S_arxiv_1806_08731

def Source (l : ℕ) := {p : ℕ × ℕ × ℕ // p.1 + p.2.1 < l}

def Target (l : ℕ) :=
  {p : ℕ × ℕ × ℕ // p.1 + p.2.1 < l ∧ l ≤ p.1 + p.2.1 + p.2.2}

def weight (p : ℕ × ℕ × ℕ) : ℕ := p.1 + 2 * p.2.1 + 3 * p.2.2

theorem main : ∀ (m : ℕ) (_ : 2 ≤ m),
    let l := 3 * m - 2
    ∃ e : Source l ≃ Target l,
      (∀ p : Source l, (e p).val = (l - p.val.1 - p.val.2.1 - 1,
        p.val.1, 1 + p.val.2.1 + p.val.2.2)) ∧
      (∀ p : Target l, (e.symm p).val = (p.val.2.1,
        l - 1 - p.val.1 - p.val.2.1, p.val.1 + p.val.2.1 + p.val.2.2 - l)) ∧
      (∀ p : Source l, weight (e p).val = weight p.val + 3 * m) := by
  sorry

end OMA.S_arxiv_1806_08731
