import Mathlib

/-!
# Étale cohomology with supports, functoriality of the excision sequence: the Kummer-side computation
# behind the asker's example `x ↦ x^n`

Source: https://mathoverflow.net/questions/164980
Question (quoted): "Milne also says that the sequence is functorial in the pair $(X,X \setminus Z)$. My question
is: What does this mean? In other words, what notion of morphism of pairs makes this statement true?" The asker
tests this on $X = \mathbb{A}^1$, $Z = \{0\}$, $U = \mathbb{G}_m$, $f(x) = x^n$, asserting that the sequence
"gives an isomorphism $H^1(U,\mu_n) \to H^0(Z,\mathbb{Z}/n) = \mathbb{Z}/n$" and that $f$ "seems to induce the
zero map on $H^1(U,\mu_n)$".
Proved here: let `k` be an algebraically closed field, `n ≥ 1`, `R = k[T,T⁻¹]` the coordinate ring of
`U = 𝔾_m`, and `φ : R → R` the `k`-algebra map `T ↦ T^n` (the comorphism of `f`, defined via `eval₂`).
Then (1) the group `Rˣ / (Rˣ)^n` of units modulo `n`-th powers has exactly `n` elements, and (2) `φ` maps every
unit into `(Rˣ)^n`, i.e. `f` induces the zero map on `Rˣ / (Rˣ)^n`.
Relation to the question: by the Kummer sequence (with `n` invertible in `k`, e.g. characteristic zero as in
the post) and `Pic(𝔾_m) = 0`, `H^1(U, μ_n) ≅ O(U)ˣ / O(U)ˣⁿ` functorially; so this is the algebraic computation
behind the asker's two claims "H^1(U, μ_n) ≅ ℤ/n" (order `n`) and "f acts by zero on H^1(U, μ_n)". It
confirms that part of the example; consistent with the comments, the resolution of the apparent paradox is
that `f` also acts by zero (multiplication by `n`) on `H^2_Z(X, μ_n)`. The Kummer identification itself is
not formalized here.
Not settled here: the actual question (which notion of morphism of pairs makes the long exact sequence
functorial); all étale cohomology, including the Kummer isomorphism and purity, is outside this file.
Modelling choices: `H^1(U, μ_n)` is replaced by its Kummer-theoretic description `Rˣ ⧸ (Rˣ)^n` with
`(Rˣ)^n` the range of the `n`-th power homomorphism; `f^*` is `LaurentPolynomial.eval₂ C (T^n)`. No
characteristic assumption is needed for this algebraic statement.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_164980

open LaurentPolynomial

/-- The `k`-algebra endomorphism `T ↦ T^n` of `k[T,T⁻¹]`, i.e. the pull-back along `x ↦ x^n` on `𝔾_m`. -/
noncomputable def powMap (k : Type*) [Field k] (n : ℕ) : k[T;T⁻¹] →+* k[T;T⁻¹] :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C : k →+* k[T;T⁻¹]) (isUnit_T (n : ℤ)).unit

/-- The subgroup of `n`-th powers of units of `k[T,T⁻¹]`. -/
noncomputable def nthPowers (k : Type*) [Field k] (n : ℕ) : Subgroup (k[T;T⁻¹])ˣ :=
  (powMonoidHom n : (k[T;T⁻¹])ˣ →* (k[T;T⁻¹])ˣ).range

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ), 0 < n →
    Nat.card ((k[T;T⁻¹])ˣ ⧸ nthPowers k n) = n ∧
      ∀ u : (k[T;T⁻¹])ˣ, Units.map (powMap k n).toMonoidHom u ∈ nthPowers k n := by
  sorry

end OMA.S_mo_164980
