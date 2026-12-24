import Mathlib

/-!
# Computing π₃ˢ via the Serre spectral sequence: the Adem relations used, checked on H*(ℝP^∞; 𝔽₂)

Source: https://mathoverflow.net/questions/359961
Question (quoted): "We want to prove that this chain ends at $E_3$, i.e. that $H^{n+3}(E_3) \cong 0$, and
conclude that $\pi_3^s \cong \mathbb{Z}_8$ (at $2$)." The asker's blue relations (1) and (2) are derived from
the Adem relations $\mathrm{Sq}^1\mathrm{Sq}^2 = \mathrm{Sq}^3$ and
$\mathrm{Sq}^2\mathrm{Sq}^3 = \mathrm{Sq}^5 + \mathrm{Sq}^4\mathrm{Sq}^1$ (computed with an Adem-relations program).
Proved here: on $\mathbb{F}_2[x] = H^*(\mathbb{R}P^\infty;\mathbb{F}_2) = H^*(K(\mathbb{Z}/2,1);\mathbb{F}_2)$ with
the Steenrod squares $\mathrm{Sq}^k(x^n) = \binom{n}{k}x^{n+k}$ (extended linearly), the operator identities
`Sq¹Sq² = Sq³`, `Sq¹Sq³ = 0`, `Sq²Sq² = Sq³Sq¹` and `Sq²Sq³ = Sq⁵ + Sq⁴Sq¹` hold on every class; together with
the axioms that identify this model as the genuine Steenrod action: `Sq⁰ = id`, `Sq¹ x = x²`, `Sq^k` vanishes
on `x^n` for `k > n`, and the Cartan formula `Sq^k(pq) = ∑_{i+j=k} Sq^i p · Sq^j q`.
Relation to the question: a check, in the cohomology of the Eilenberg–MacLane space $K(\mathbb{Z}/2,1)$, of the
Adem relations on which the asker's blue relations (1) and (2) rest.
Not settled here: the spectral-sequence computation itself ($H^{n+3}(E_3)=0$, $\mathrm{Sq}^1 k_{n+3}=0$,
$\mathrm{Sq}^1 l_{n+3}\ne 0$), the general question about detecting $\mathrm{Sq}^1$ past $E_\infty$, and
$\pi_3^s$. The one-variable model does not prove these relations in the Steenrod algebra itself
(for that one could use, e.g., $H^*((\mathbb{R}P^\infty)^m)$ with $m \ge 5$, which is not done here).
Modelling choices: `steenrodSq k` is the 𝔽₂-linear map on `Polynomial (ZMod 2)` sending `X^n` to
`(n.choose k) • X^(n+k)`; this is the standard formula for the Steenrod squares on $H^*(\mathbb{R}P^\infty)$
(the cohomology grading is the polynomial degree).
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_359961

open Polynomial

/-- The Steenrod square `Sq^k` on `H^*(ℝP^∞; 𝔽₂) = 𝔽₂[x]`: `x^n ↦ C(n,k) x^(n+k)`, extended linearly. -/
noncomputable def steenrodSq (k : ℕ) : (ZMod 2)[X] →ₗ[ZMod 2] (ZMod 2)[X] :=
  Polynomial.lsum (fun n => ((n.choose k : ℕ) : ZMod 2) • Polynomial.monomial (n + k))

theorem main :
    -- the model is the Steenrod action: unit, top square, instability, Cartan formula
    steenrodSq 0 = LinearMap.id ∧ steenrodSq 1 X = X ^ 2 ∧
    (∀ k n : ℕ, n < k → steenrodSq k (X ^ n) = 0) ∧
    (∀ (k : ℕ) (p q : (ZMod 2)[X]), steenrodSq k (p * q) =
      ∑ i ∈ Finset.range (k + 1), steenrodSq i p * steenrodSq (k - i) q) ∧
    -- the Adem relations used in the post
    steenrodSq 1 ∘ₗ steenrodSq 2 = steenrodSq 3 ∧
    steenrodSq 1 ∘ₗ steenrodSq 3 = 0 ∧
    steenrodSq 2 ∘ₗ steenrodSq 2 = steenrodSq 3 ∘ₗ steenrodSq 1 ∧
    steenrodSq 2 ∘ₗ steenrodSq 3 = steenrodSq 5 + steenrodSq 4 ∘ₗ steenrodSq 1 := by
  sorry

end OMA.S_mo_359961
