import Mathlib

/-! The eventual-existence reading of the first question, suggested in its
comments. Washington, Introduction to Cyclotomic Fields, Prop. 8.18,
Cor. 8.19 and Thm. 9.5 require one size-bounded prime working at all
irregular indices of the given prime exponent. This is a question about the
historical certificate, stronger than the conclusion of Fermat’s theorem.
The finite product uses the corrected half-exponents of Hart–Harvey–Ong §7.
Source: https://mathoverflow.net/questions/500405
References: https://arxiv.org/abs/0912.2121 and https://arxiv.org/abs/1605.02398
Credit: @ihor-sokoliuk -/
namespace OMA.S_mo_500405

def irregularIndex (p k : ℕ) : Prop :=
  2 ≤ k ∧ k ≤ p - 3 ∧ Even k ∧ p ∣ (bernoulli k).num.natAbs

/-- The half exponent is computed modulo the odd prime p, i.e. in the
exponents of a p-th root of unity, and the outer weight is reduced modulo p. -/
def residueProduct (p q k : ℕ) (z : ZMod q) : ZMod q :=
  ∏ c ∈ Finset.Icc 1 ((p - 1) / 2),
    let h := c * ((p + 1) / 2) % p
    (z ^ h - z ^ (p - h)) ^ (c ^ (p - 1 - k) % p)

def certificate (p : ℕ) : Prop := ∃ q : ℕ,
  q.Prime ∧ q % p = 1 ∧ q < p^2 - p ∧ ∃ z : ZMod q,
  z ^ p = 1 ∧ z ≠ 1 ∧ ∀ k, irregularIndex p k →
    (residueProduct p q k z)^((q - 1) / p) ≠ 1

theorem main : ∃ N : ℕ, ∀ p : ℕ, N < p → p.Prime →
    (∃ k, irregularIndex p k) → certificate p := by
  sorry
end OMA.S_mo_500405
