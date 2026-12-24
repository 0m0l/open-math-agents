import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Source: https://mathoverflow.net/questions/489507
Credit: @Kay0k1

Combinatorial Schubert positivity for k = 2, arbitrary two-row partition
(b+q,b), and every dominant permutation, with arbitrarily long Lehmer code.
We use zero-based variables. The dominant code starts with r,s and continues
with c 0,...,c (m-1). Its Schubert polynomial is the code monomial.
The two-variable Schur polynomial is (xy)^b times the complete homogeneous
polynomial row q, enumerating the possible counts of the second letter.

Positive is a certificate using only addition and two Schubert rules:
dominant monomials, and the first divided difference of a dominant
monomial with first exponent strictly larger than the second. The latter
is checked by the polynomial identity after multiplying by x-y. In both
rules the unchanged tail T starts at an exponent at most t.
We prove positivity for every twist p, including zero and the proposed
twist. This covers last descents beyond k but not general permutations.
-/

namespace OMA.S_mo_489507

noncomputable section

abbrev Poly := MvPolynomial ℕ ℤ
def x : Poly := MvPolynomial.X 0
def y : Poly := MvPolynomial.X 1

def row : ℕ → Poly
  | 0 => 1
  | q+1 => x^(q+1) + y * row q

def tailMon (m : ℕ) (c : ℕ → ℕ) : Poly :=
  ∏ i ∈ Finset.range m, MvPolynomial.X (i+2) ^ c i

inductive Positive (t : ℕ) (T : Poly) : Poly → Prop
  | dom (a b : ℕ) : b ≤ a → t ≤ b → Positive t T (x^a * y^b * T)
  | diff (a b : ℕ) (F : Poly) : b < a → t ≤ b →
      (x-y)*F = (x^a*y^b - y^a*x^b)*T → Positive t T F
  | add {F G : Poly} : Positive t T F → Positive t T G → Positive t T (F+G)

theorem main :
    ∀ (m : ℕ) (c : ℕ → ℕ) (r s b q p : ℕ), Antitone c → c 0 ≤ s → s ≤ r →
      Positive (c 0) (tailMon m c)
        ((x*y)^p * ((x*y)^b * row q) * (x^r*y^s*tailMon m c)) := by
  sorry

end
end OMA.S_mo_489507
