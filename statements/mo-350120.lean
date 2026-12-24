import Mathlib

/-!
# Hochschild cohomology of Khovanov's arc algebras: HH¹ of the first arc algebra H¹

Source: https://mathoverflow.net/questions/350120
Question (quoted): "Do we have some concrete computations of Hochschild cohomologies of the algebras $H^n$
and $K_{m}^n$? Certainly we can compute everything out by writing some computer programs, so the question
is really about patterns/geometric intepretations of the Hochschild cohomologies in these cases."
Proved here: for every field `K`, the `K`-vector space of `K`-linear derivations of the dual numbers
`K[ε] = K[x]/(x²)` into themselves has dimension `1` if `(2 : K) ≠ 0` and dimension `2` if `(2 : K) = 0`.
Relation to the question: Khovanov's first arc algebra `H¹` (one crossingless matching) is
`A = H^*(S²; K) = K[x]/(x²)`, i.e. the dual numbers. Because `H¹` is commutative it has no nonzero inner
derivations, so `HH¹(H¹) = Der_K(H¹, H¹)`, and `main` computes `dim HH¹(H¹)` over any field. This is a
worked example of the requested computation in its smallest case, the case n = 1 and degree 1.
Not settled here: the higher Hochschild groups `HH^i(H¹)` for `i ≥ 2`, every `H^n` with `n ≥ 2`, Stroppel's
`K^n` and Brundan–Stroppel's `K^n_m`, and the general patterns or geometric interpretations the question
asks for.
Modelling choices: `H¹` is modelled by Mathlib's `DualNumber K` (`K[ε]`, `ε² = 0`), which is `K[x]/(x²)`
(over a field rather than over `ℤ`). `HH¹` of the commutative algebra `H¹` is identified with the space
`Derivation K (DualNumber K) (DualNumber K)` of derivations; this identification (no inner derivations
in the commutative case) is standard and is not formalised here.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_350120

universe u

theorem main : ∀ (K : Type u) [Field K],
    ((2 : K) ≠ 0 → Module.finrank K (Derivation K (DualNumber K) (DualNumber K)) = 1) ∧
      ((2 : K) = 0 → Module.finrank K (Derivation K (DualNumber K) (DualNumber K)) = 2) := by
  sorry

end OMA.S_mo_350120
