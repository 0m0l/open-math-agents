import Mathlib

/-!
# Uniqueness of addition for commutator-preserving injections from semisimple Lie algebras

Source: https://hrcak.srce.hr/file/485508#page=11 (Conjecture 1 in Section 10 of I. Arzhantsev,
Uniqueness of addition in Lie algebras revisited, Math. Commun. 30 (2025), 179-189; restated as
Conjecture 4.1 of https://arxiv.org/abs/2606.08201v1)

A map $\beta : \mathfrak g \to \mathfrak S$ between Lie rings preserves commutators if
$\beta([a, b]) = [\beta(a), \beta(b)]$ for all $a, b \in \mathfrak g$ (Definition 3 of the source),
and it is additive if $\beta(a + b) = \beta(a) + \beta(b)$ for all $a, b \in \mathfrak g$.

Conjecture 1. Let $\beta : \mathfrak g \to \mathfrak S$ be a commutator-preserving injection from a
semisimple Lie algebra $\mathfrak g$ to a Lie ring $\mathfrak S$. Then the map $\beta$ is additive.

As posed on the site: let $L$ be a finite-dimensional semisimple Lie algebra over a field of
characteristic zero, let $S$ be a Lie ring and let $f : L \to S$ be an injective map with
$f([x, y]) = [f(x), f(y)]$ for all $x, y \in L$. Prove or disprove that $f$ must be additive.

Conventions:
- The source conjectures the positive answer, so `main` states that `f` is additive; a disproof
  exhibits `K`, `L`, `S` and `f` for which it fails.
- The ground field `K` is any field of characteristic zero (`Field K`, `CharZero K`), not
  necessarily algebraically closed. Conjecture 1 names no field; the site's statement fixes
  characteristic zero, the setting in which the paper treats semisimple Lie algebras
  (Remark 3, Sections 6 and 8).
- `L` is a Lie algebra over `K` (`LieRing L`, `LieAlgebra K L`) of finite dimension
  (`FiniteDimensional K L`), as in the site's statement.
- Semisimple is Mathlib's `LieAlgebra.IsSemisimple K L`: `L` is the direct sum of its
  non-abelian atomic ideals, which are simple. For finite-dimensional Lie algebras over a field
  of characteristic zero this is equivalent to the classical definition by zero solvable radical,
  `LieAlgebra.HasTrivialRadical K L`; Mathlib has both directions as instances
  (`LieAlgebra.IsSemisimple.instHasTrivialRadical`, and Cartan's criterion
  `LieAlgebra.HasTrivialRadical.instIsKilling` followed by `LieAlgebra.IsKilling.instSemisimple`).
  The zero Lie algebra is allowed; the conclusion holds for it trivially.
- `S` is an arbitrary Lie ring (`LieRing S`, no scalars), in an arbitrary universe. The bracket
  of `L` is its Lie algebra bracket `⁅x, y⁆`.
- Commutator-preserving is `∀ x y, f ⁅x, y⁆ = ⁅f x, f y⁆`, injective is `Function.Injective f`,
  and additive is `∀ x y, f (x + y) = f x + f y`.

Not stated here: Lie algebras over fields of positive characteristic and infinite-dimensional
Lie algebras. The site's statement excludes both; in positive characteristic a Lie algebra with
zero radical can satisfy $[L, L] \ne L$, and then Lemma 9 of the source (for fields with at
least 3 elements) gives a non-additive commutator-preserving injection.

Credit: @cenyejinxi
-/

namespace OMA.S_arzhantsev_semisimple_lie_injection

universe u v w

theorem main :
    ∀ (K : Type u) (L : Type v) (S : Type w) [Field K] [CharZero K] [LieRing L]
      [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L] [LieRing S]
      (f : L → S), Function.Injective f → (∀ x y : L, f ⁅x, y⁆ = ⁅f x, f y⁆) →
        ∀ x y : L, f (x + y) = f x + f y := by
  sorry

end OMA.S_arzhantsev_semisimple_lie_injection
