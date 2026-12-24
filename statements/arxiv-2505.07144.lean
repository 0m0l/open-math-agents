import Mathlib

/-!
# Projectivity and freeness criterion for modules over k[x]/(x^p)

Source: https://arxiv.org/abs/2505.07144, Lemma `lemma proj crit kx/xp`
Credit: @yhay81

Claim: A module M (of any dimension) over k[x]/(x^p) is projective (equivalently free) if and only
if for all v in M with x v = 0, there exists w in M such that x^(p - 1) w = v.

Conventions:
- `k` is an arbitrary field (`[Field k]`), and `p : ℕ` satisfies `0 < p` (more general than prime
  `p`; the proof does not depend on `char k` or primality of `p`).
- `k[x]/(x^p)` is `Polynomial k ⧸ Ideal.span {Polynomial.X ^ p}`, with `x` represented by
  `Ideal.Quotient.mk (Ideal.span {Polynomial.X ^ p}) Polynomial.X`.
- `M` is an arbitrary module (no finite-dimensionality assumption) over `k[x]/(x^p)`.
- Both projectivity (`Module.Projective`) and freeness (`Module.Free`) are stated equivalent to
  the condition `∀ v : M, x • v = 0 → ∃ w : M, x ^ (p - 1) • w = v`.

Not stated here: the representation-theoretic applications to tilting modules, Verlinde categories,
and regular subgroup centralizers in the rest of the paper.
-/

namespace OMA.S_arxiv_2505_07144

/-- Lemma `lemma proj crit kx/xp`: over `k[x]/(x^p)` (`k` a field, `p ≥ 1`), an arbitrary module
`M` is projective iff it is free iff `ker(x) ⊆ im(x^(p-1))`. -/
theorem main :
    ∀ {k : Type*} [Field k] (p : ℕ), 0 < p →
      ∀ {M : Type*} [AddCommGroup M]
        [Module (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ p}) M],
        let x : Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ p} :=
          Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ p}) Polynomial.X
        (Module.Projective (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ p}) M ↔
            Module.Free (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ p}) M) ∧
          (Module.Projective (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ p}) M ↔
            ∀ v : M, x • v = 0 → ∃ w : M, x ^ (p - 1) • w = v) := by
  sorry

end OMA.S_arxiv_2505_07144
