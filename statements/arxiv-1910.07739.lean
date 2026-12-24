import Mathlib

/-!
# Lambda-invariants of p-power order characters over Q: the paper's three examples

Rob de Jeu and Xavier-Francois Roblot, *Conjectures, consequences, and numerical experiments
for p-adic Artin L-functions*, Section 7 (Numerical study of lambda-invariants),
Corollary lambdappowercase and the three Examples that follow Corollary regcor
(conductors 3247, 2917, 3855).
https://arxiv.org/abs/1910.07739

For k = Q (so e = 0) and an even character chi of p-power order and conductor f, the
Corollary (deduced from Sinnott's Riemann-Hurwitz formula, using mu = 0 from
Ferrero-Washington) gives
  lambda(chi) = lambda(1_Q) + sum over primes l | f with l = 1 mod p of p^(a_l),
  a_l = v_p((<l> - 1) / q),
where q = p for p odd and q = 4 for p = 2, and <x> is the projection of Z_p^* onto
1 + qZ_p. Remark compl1 gives lambda(1_Q) = -1. For a prime l = 1 mod p with p odd,
<l> = l; for p = 2, <l> = l if l = 1 mod 4 and <l> = -l if l = 3 mod 4.

What is stated: this right-hand side (encoded as lambdaFormula below) equals
- 19 = 2^2 + 2^4 - 1 for p = 2 and f = 3247 = 17 * 191 (Example firstexample),
- 242 = 3^5 - 1 for p = 3 and f = 2917 (Example largeexample),
- 65 = 2^0 + 2^0 + 2^6 - 1 for p = 2 and f = 3855 = 3 * 5 * 257,
which are the lambda-invariants the paper derives (and confirms numerically) for every
character of those conductors and p-power orders.

Credit: @pankajarm
-/

namespace OMA.S_arxiv_1910_07739

/-- The projection `x ↦ <x>` onto `1 + q Z_p`, for an integer `x = 1 mod p`. -/
def angle (p : ℕ) (x : ℤ) : ℤ := if p = 2 ∧ x % 4 ≠ 1 then -x else x

/-- `q = p` for odd `p`, `q = 4` for `p = 2`. -/
def qOf (p : ℕ) : ℤ := if p = 2 then 4 else p

/-- The exponent `a_l = v_p((<l> - 1) / q)`. -/
def aExp (p l : ℕ) : ℕ := padicValInt p ((angle p l - 1) / qOf p)

/-- Right-hand side of the Corollary for `k = Q`, with `lambda(1_Q) = -1`. -/
def lambdaFormula (p f : ℕ) : ℤ :=
  -1 + ∑ l ∈ f.primeFactors.filter (fun l => l % p = 1), (p : ℤ) ^ aExp p l

theorem main :
    lambdaFormula 2 3247 = 19 ∧ lambdaFormula 3 2917 = 242 ∧ lambdaFormula 2 3855 = 65 := by
  sorry

end OMA.S_arxiv_1910_07739
