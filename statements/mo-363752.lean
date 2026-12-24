import Mathlib

/-!
# Prismatic cohomology of projective space, "no torsion": vanishing mod π in odd degrees kills torsion

Source: https://mathoverflow.net/questions/363752
Question (quoted): "To make things concrete, let me ask a more specific question. How to compute the mod
$p$ prismatic cohomology of $\mathbb{P}^n_k$ (I would expect the answer to be
$\mathbb{F}_p[[T]][h]/h^{n+1}$)? Etale comparison gives us the torsion-free part, but how to show that
there is no torsion?"

Proved here: let `R` be a local ring, `π` an element of its maximal ideal, and `C` a cochain complex
(indexed by ℕ, differentials `d n : C n → C (n+1)`, `d ∘ d = 0`) of Noetherian `R`-modules on which
multiplication by `π` is injective. Suppose the reduction `C/π` is acyclic in every odd degree, i.e. a
cochain of odd degree whose coboundary is divisible by `π` is, up to a multiple of `π`, a coboundary.
Then (a) the cohomology of `C` vanishes in every odd degree, and (b) the cohomology of `C` in every
positive even degree has no `π`-torsion (a cocycle `x` with `π • x` a coboundary is itself a coboundary).
(In degree 0 the cohomology is a submodule of `C 0`, hence `π`-torsion-free automatically.)

Relation to the question: this is one standard algebraic step toward "how to show that there is no
torsion" (a lemma, not an answer). The intended use, which is not formalized: for `ℙⁿ` over a prism whose
ring `A/p` is Noetherian local (e.g. a Breuil–Kisin prism, `A/p = k[[u]]`), represent mod `p` prismatic
cohomology by a complex of finite free `A/p`-modules and take `π` the image of a generator of the prism's
ideal `I`; the reduction mod `π` then computes mod `p` Hodge–Tate cohomology, whose conjugate filtration has
graded pieces `H^{i-j}(ℙⁿ, Ω^j)`, nonzero only for `i = 2j`; so the reduction is acyclic in odd degrees and
the theorem would give that the cohomology is concentrated in even degrees with no `π`-torsion. Only this
homological step is formalized.

Not settled here: prismatic cohomology itself is not formalized, nor the Hodge–Tate comparison, the
Hodge cohomology of `ℙⁿ`, the local-to-global dévissage (the first part of the post), the ring
structure, or the identification with `𝔽_p[[T]][h]/(h^{n+1})`; those enter only as the hypotheses.

Modelling choices: the complex is a family `C : ℕ → Type` of modules with linear maps `d`; "reduction mod
`π` acyclic in odd degrees" is stated elementwise on `C` (no quotient complex is built); "cohomology
vanishes" and "no `π`-torsion" are stated elementwise with cocycles and coboundaries. Noetherian
modules model "finitely generated over a Noetherian base" (e.g. `𝔽_p[[T]]` or `ℤ_p`), needed for
Nakayama in (a).
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_363752

theorem main :
    ∀ {R : Type} [CommRing R] [IsLocalRing R] (π : R), π ∈ IsLocalRing.maximalIdeal R →
    ∀ (C : ℕ → Type) [∀ n, AddCommGroup (C n)] [∀ n, Module R (C n)] [∀ n, IsNoetherian R (C n)]
    (d : ∀ n, C n →ₗ[R] C (n + 1)),
    (∀ n (x : C n), d (n + 1) (d n x) = 0) →
    (∀ n (x : C n), π • x = 0 → x = 0) →
    (∀ k (x : C (2 * k + 1)) (z : C (2 * k + 1 + 1)), d (2 * k + 1) x = π • z →
      ∃ (y : C (2 * k + 1)) (w : C (2 * k)), x = π • y + d (2 * k) w) →
    (∀ k (x : C (2 * k + 1)), d (2 * k + 1) x = 0 → ∃ w : C (2 * k), d (2 * k) w = x) ∧
    (∀ k (x : C (2 * k + 1 + 1)), d (2 * k + 1 + 1) x = 0 →
      (∃ y : C (2 * k + 1), d (2 * k + 1) y = π • x) → ∃ y : C (2 * k + 1), d (2 * k + 1) y = x) := by
  sorry

end OMA.S_mo_363752
