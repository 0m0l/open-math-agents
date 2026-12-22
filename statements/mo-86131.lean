import Mathlib

/-!
# is exponential diophantine over Qp

Source: https://mathoverflow.net/questions/86131
Credit: @bufoproover

The source contrasts the Diophantine definability of exponentiation over the
integers with its failure over the rationals, and asks whether the exponential,
where defined, is Diophantine over the p-adics.

For each prime p, take the usual p-adic exponential: the sum of x^k / k! over
the natural numbers k starting at zero. Its domain is p times the p-adic
integers for odd p and 4 times the 2-adic integers for p = 2. The graph is
viewed inside Q_p × Q_p and contains no pairs whose first coordinate is
outside that domain.

A Diophantine definition would be a single polynomial with coefficients in
Q_p whose zero set projects exactly onto this graph. The first two variables,
indexed by 0 and 1, stand for the input and output; the auxiliary variables
are indexed by `Fin n` for some natural number n, possibly zero, and range
over all of Q_p. The answer stated here is that no such polynomial exists
for any prime p.
-/

namespace OMA.S_mo_86131

def expDomain (p : ℕ) [Fact (Nat.Prime p)] : Set (Padic p) :=
  {x | ∃ t : PadicInt p,
    x = (if p = 2 then (4 : Padic p) else (p : Padic p)) * (t : Padic p)}

theorem main : ∀ (p : ℕ) [Fact (Nat.Prime p)],
    ¬ ∃ (n : ℕ) (P : MvPolynomial (Fin 2 ⊕ Fin n) (Padic p)),
      ∀ x y : Padic p,
        (x ∈ expDomain p ∧
          HasSum (fun k : ℕ => x ^ k / (Nat.factorial k : Padic p)) y) ↔
        (∃ z : Fin n → Padic p,
          MvPolynomial.eval (Sum.elim (fun i : Fin 2 => if i = 0 then x else y) z) P = 0) := by
  sorry

end OMA.S_mo_86131
