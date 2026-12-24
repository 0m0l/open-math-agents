import Mathlib

/-!
# An explicit upper bound for primes of degree at most n over a finite field

Source: https://mathoverflow.net/questions/408535
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The post asks for a completely explicit bound on the number of irreducible
P in F_q[T] of degree at most n that split totally in a finite Galois extension
K of F_q(T).

Scope: Galois extensions of function fields and the Chebotarev density theorem
with the Weil bound are beyond Mathlib. main proves the explicit bound that
holds for every extension K at once: any finite set S of monic irreducible
polynomials of degree at most n over a finite field with q elements (in
particular the set of those splitting totally in K) has at most
sum_{m=1}^{n} floor(q^m / m) elements. This is the exact first main term of the
trivial extension K = F_q(T), where every prime splits totally. The dependence
on the degree d of K (the factor 1/d) and the second main term are not
formalized.
-/

namespace OMA.S_mo_408535

open Polynomial

theorem main :
    ∀ (k : Type) [Field k] [Finite k] (n : ℕ) (S : Finset k[X]),
      (∀ P ∈ S, P.Monic ∧ Irreducible P ∧ P.natDegree ≤ n) →
      S.card ≤ ∑ m ∈ Finset.Icc 1 n, (Nat.card k) ^ m / m := by
  sorry

end OMA.S_mo_408535
