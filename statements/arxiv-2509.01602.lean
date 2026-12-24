import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace OMA.S_arxiv_2509_01602

def symTwo {R : Type*} [CommRing R] (a b : R) : R := a ^ 2 + a * b + b ^ 2

def symFour {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 4 + a ^ 3 * b + a ^ 2 * b ^ 2 + a * b ^ 3 + b ^ 4

-- arXiv:2509.01602, Lemma 3.5. The pairs are determinant-one Satake parameters.
-- The symmetric-power traces are explicit and tensor-product traces multiply.
theorem main : ∀ {R : Type*} [CommRing R] (a b c d e f : R)
    (hab : a * b = 1) (hcd : c * d = 1) (hef : e * f = 1),
    ((a + b) ^ 2 + (c + d) * (e + f)) ^ 2 =
        3 + symFour a b + 3 * symTwo a b + symTwo c d * symTwo e f +
          symTwo c d + symTwo e f + 2 * symTwo a b * (c + d) * (e + f) +
          2 * (c + d) * (e + f) ∧
      ((a + b) ^ 2 + (c + d) ^ 2) ^ 2 =
        6 + symFour a b + 5 * symTwo a b + 2 * symTwo a b * symTwo c d +
          symFour c d + 5 * symTwo c d := by
  sorry

end OMA.S_arxiv_2509_01602
