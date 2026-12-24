import Mathlib

/-!
# Trace compatibility of the p-stabilised weight-one forms

Source: arXiv 2506.09139, *Towards the p-adic derived Hecke algebra for weight one forms*,
Theorem thm:V (Section Non-vanishing and uniqueness), the computation in its proof showing that
the elements f-hat_n = α^(1-n) f*_n - α^(-n) ω(p) f*_(n-1) form a compatible system under the
trace maps Tr_(n+1) from level n+1 to level n.
https://arxiv.org/abs/2506.09139
Credit: @pankajarm

What is stated: let R be a commutative ring (the paper: the completion O_v), M and N modules
(the paper: V_(f*,n+1) and V_(f*,n)), T : M → N linear (the trace map Tr_(n+1)), f_i in M and
e_i in N (the forms f*_i = f*(p^i z) viewed at level n+1 and at level n), p, a, w in R (the
prime p, a_p and ω(p)), and α a unit of R with α^2 - a α + w p = 0 (the unit root of
X^2 - a_p X + ω(p) p). If n ≥ 1, T(f_i) = p e_i for all i ≤ n, and
T(f_(n+1)) = a e_n - w e_(n-1), then
T(α^(1-(n+1)) f_(n+1) - α^(-(n+1)) w f_n) = α^(1-n) e_n - α^(-n) w e_(n-1),
i.e. Tr_(n+1)(f-hat_(n+1)) = f-hat_n.
Reading choices: the two trace formulas are the paper's Lemma lem:trace-fn+1, which the proof
of Theorem thm:V uses as its input; they are taken here as hypotheses on T. Powers of α are
integer powers in the unit group.
Asks left out: the vanishing of the projective limit in the non-ordinary case and its
one-dimensionality are not stated.
How it is settled: proved by the algebra of the paper's displayed computation.
-/

namespace OMA.S_arxiv_2506_09139

theorem main :
    ∀ (R : Type) [CommRing R] (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N]
      [Module R N] (T : M →ₗ[R] N) (f : ℕ → M) (e : ℕ → N) (p a w : R) (α : Rˣ) (n : ℕ),
      1 ≤ n → (∀ i ≤ n, T (f i) = p • e i) → T (f (n + 1)) = a • e n - w • e (n - 1) →
      (α : R) ^ 2 - a * α + w * p = 0 →
      T (((α ^ (1 - ((n + 1 : ℕ) : ℤ)) : Rˣ) : R) • f (n + 1) -
          ((α ^ (-((n + 1 : ℕ) : ℤ)) : Rˣ) : R) • (w • f n)) =
        ((α ^ (1 - (n : ℤ)) : Rˣ) : R) • e n - ((α ^ (-(n : ℤ)) : Rˣ) : R) • (w • e (n - 1)) := by
  sorry

end OMA.S_arxiv_2506_09139
