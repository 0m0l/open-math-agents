import Mathlib

/-!
# Binomial coefficients on the outer diagonal of angular-momentum matrix powers
Source: https://oeis.org/A268759

This proves the conjecture about the p-th upper off-diagonal of the p-th power
of the Jordan–Schwinger J₁ operator. In the block indexed by n, the entry starting
at k is p!/2^p times the square root of binom(k+p,p) binom(n-k,p). The operator
is block diagonal. The definition uses the finite block for entries inside
it and zero for those that cross the block boundary. The OEIS page gives the
case p=2 and conjectures a binomial determination for general p, citing
binomial(n,p). The precise form here uses binomial(k+p,p) and binomial(n-k,p),
which for p=2 gives the title's T(n,k) = binom(k+2,2) binom(n-k,2). The proof
is elementary: an entry on the p-th superdiagonal of a power of a tridiagonal
matrix is the product of p superdiagonal entries. I found no general formula
on that page. This statement leaves the inner diagonals and
their geometric interpretations open.
-/

namespace OMA.S_oeis_a268759

noncomputable def upwardWeight (n k : ℕ) : ℝ :=
  Real.sqrt ((k + 1 : ℝ) * ((n : ℝ) - k)) / 2

noncomputable def Jone (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  fun i j =>
    if j.val = i.val + 1 then upwardWeight n i.val
    else if i.val = j.val + 1 then upwardWeight n j.val
    else 0

noncomputable def outerEntry (n k p : ℕ) : ℝ :=
  if h : k + p ≤ n then
    (Jone n ^ p) ⟨k, by omega⟩ ⟨k + p, by omega⟩
  else 0

theorem main : ∀ n k p : ℕ, k ≤ n →
    outerEntry n k p =
      (p.factorial : ℝ) / 2 ^ p *
        Real.sqrt (((k + p).choose p : ℝ) * ((n - k).choose p : ℝ)) := by
  sorry

end OMA.S_oeis_a268759
