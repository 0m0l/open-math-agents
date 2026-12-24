import Mathlib

/-!
# Stably birational implies birational?: the field of constants is a stable birational invariant

Source: https://mathoverflow.net/questions/238254
Question (quoted): "We say that two (irreducible) algebraic varieties $X$ and $Y$ are stably birational if
$X \times \mathbb{P}^n$ is birational to $Y\times \mathbb{P}^n$ for some $n\ge 0$. The natural question is then
the following: if $X$ and $Y$ are stably birational, then are they birational?"
Proved here: let `k` be a field and `K`, `L` field extensions of `k` (the function fields of `X` and `Y`). If the
rational function fields `K(t₁,…,tₙ)` and `L(t₁,…,tₙ)` (the function fields of `X × ℙⁿ` and `Y × ℙⁿ`) are
isomorphic as `k`-algebras, then (1) the algebraic closures of `k` in `K` and in `L` (the fields of constants of
`X` and `Y`) are isomorphic as `k`-algebras, and (2) if `K` and `L` are algebraic over `k`, then `K ≃ₐ[k] L`.
Relation to the question: (2) is the zero-dimensional case of the natural question (answer: yes, stably birational
zero-dimensional irreducible varieties are birational), and (1) is a stable birational invariant valid in every
dimension (a necessary condition for stable birationality), proved field-theoretically.
Not settled here: the cases of curves and surfaces, the higher-dimensional counterexamples
(Beauville–Colliot-Thélène–Sansuc–Swinnerton-Dyer), and the request for recent results/examples.
Modelling choices: a variety is represented by its function field `K` over `k` (birational = `k`-isomorphic
function fields); the function field of `X × ℙⁿ` is `K(t₁,…,tₙ)`, here `FractionRing (MvPolynomial (Fin n) K)`;
the field of constants is `integralClosure k K`. No finiteness of `K` over `k` is assumed, so the result is
slightly more general than for function fields of varieties.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_238254

theorem main : ∀ (k K L : Type) [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] (n : ℕ),
    (FractionRing (MvPolynomial (Fin n) K) ≃ₐ[k] FractionRing (MvPolynomial (Fin n) L)) →
    Nonempty (integralClosure k K ≃ₐ[k] integralClosure k L) ∧
      (Algebra.IsAlgebraic k K → Algebra.IsAlgebraic k L → Nonempty (K ≃ₐ[k] L)) := by
  sorry

end OMA.S_mo_238254
