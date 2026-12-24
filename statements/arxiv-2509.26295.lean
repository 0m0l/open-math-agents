import Mathlib

/-!
# P-adic Gamma classes: order-by-order solvability for Frobenius structures

Shaoyun Bai, Dan Pomerleano and Paul Seidel, *P-adic Gamma classes and overconvergent Frobenius structures
for quantum connections*, Section 3 (Background on differential equations), proof of the lemma
labelled th:make-frobenius (Lemma 3.4 in the section numbering), parts (i) and (ii).
https://arxiv.org/abs/2509.26295

Credit: @pankajarm

For a connection t d/dt + A(t) with A(0) = A0 nilpotent, a Frobenius structure
Phi(t) = sum Phi_m t^m is determined order by order by the equations
m Phi_m + A0 Phi_m - p Phi_m A0 = (right side), see equation (order-by-order-2).
The paper shows these have a unique solution for every m >= 1 (part (i)) and that the
homogeneous equation for m < 0 forces Phi_m = 0 (part (ii)), because the map
Phi -> A0 Phi - p Phi A0 is nilpotent. We state this: over a field K of characteristic
zero (the paper uses a p-adic cyclotomic field), for a nilpotent r x r matrix A0, any
scalar p (the paper takes p prime) and any nonzero integer m, for every right side R the
equation m X + A0 X - p X A0 = R has exactly one matrix solution X.
-/

namespace OMA.S_arxiv_2509_26295

theorem main : ∀ (K : Type*) [Field K] [CharZero K] (r : ℕ) (A₀ : Matrix (Fin r) (Fin r) K),
    IsNilpotent A₀ → ∀ (p : K) (m : ℤ), m ≠ 0 →
    ∀ R : Matrix (Fin r) (Fin r) K, ∃! X : Matrix (Fin r) (Fin r) K,
      (m : K) • X + A₀ * X - p • (X * A₀) = R := by
  sorry

end OMA.S_arxiv_2509_26295
