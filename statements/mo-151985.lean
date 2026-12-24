import Mathlib

/-!
# On the peculiar Lagrange resolvent of the septic
Source: https://mathoverflow.net/questions/151985

For every odd prime degree, can an irreducible solvable rational equation have half of its
nontrivial Lagrange resolvents zero and the remaining half conjugate of half degree?
Yes. A cyclotomic Kummer construction produces the equation uniformly and gives an example
in degree eleven. Over the pth cyclotomic field, pick a prime q ≡ 1 mod p and an integer b
such that b − ζ has valuation one at exactly one prime above q. Form the Kummer radicand
u = ∏_c (b − ζ^c)^{e(c)}, with e(c) the least positive residue of c⁻² mod p. A real pth root
of u, summed over the orbit of a complement to the Kummer group, gives a root x₀. The
nonzero resolvents are (2p)^p times the (p−1)/2 conjugates of u. For p = 11 one may take
q = 23 and b = 2: Φ₁₁(2) = 23·89, and 2 has order 11 modulo 23. With
s_j = (2 − ζ^j)(2 − ζ^{−j}) the radicands are u_a = s_a s_{2a}^3 s_{3a}^5 s_{4a}^9 s_{5a}^4.
The degree-eleven polynomial from these choices is ∏_{t=0}^{10} (X − x_t), where
x_t = 2 ∑_{a=1}^{5} ζ^{t a²} u_a^{1/11} and each u_a^{1/11} is the positive real root.
The polynomial identity below specifies the entire multiset of nontrivial
resolvents, with the irreducibility and degree of its nonzero factor. The post gives examples
in smaller degrees, and there are no answers on the page.
-/

namespace OMA.S_mo_151985

open Polynomial
open scoped BigOperators

/-- The resolvent uses the additive indexing of the cyclic ordering of the roots. -/
noncomputable def resolvent {p : ℕ} [NeZero p] (ζ : ℂ) (x : ZMod p → ℂ) (n : (ZMod p)ˣ) : ℂ :=
  (∑ t : ZMod p, x t * ζ ^ (t * (n : ZMod p)).val) ^ p

theorem main :
    ∀ (p : ℕ) (hp : p.Prime), 2 < p →
      letI : NeZero p := ⟨hp.ne_zero⟩
      ∃ (P Q : ℚ[X]) (ζ : ℂ) (x : ZMod p → ℂ),
        P.Monic ∧ Irreducible P ∧ P.natDegree = p ∧ Group.IsSolvable P.Gal ∧
        IsPrimitiveRoot ζ p ∧ Function.Injective x ∧ (∀ t, aeval (x t) P = 0) ∧
        Q.Monic ∧ Irreducible Q ∧ Q.natDegree = (p - 1) / 2 ∧ Q.eval 0 ≠ 0 ∧
        (∏ n : (ZMod p)ˣ, (X - C (resolvent ζ x n))) =
          X ^ ((p - 1) / 2) * Q.map (algebraMap ℚ ℂ) := by
  sorry

end OMA.S_mo_151985
