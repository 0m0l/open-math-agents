import Mathlib

/-!
# Non-separated finite type morphism with affine and irreducible fibres?

Source: https://mathoverflow.net/questions/504729 (Calculus101, 7 December 2025)
Credit: @sobrien032

Question. In particular, let $f: X \rightarrow S$ be a finite-type morphism of noetherian schemes, and suppose that $S$ is affine. Suppose further that $f$ has affine and irreducible fibres. Would this then imply that $X$ is separated?

`main` states the affirmative answer.

Conventions:
* `X` and `S` are arbitrary Mathlib schemes in a common universe. `IsNoetherian`
  includes local Noetherianity and quasi-compactness. `IsAffine S` means that
  the base is an affine scheme.
* A finite-type morphism is locally of finite type and quasi-compact.
* The quantifier ranges over every point `s` of the base. `f.fiber s` is the
  scheme-theoretic fibre, obtained by base change along the spectrum of the
  residue field at `s`. `IrreducibleSpace` means its underlying space is
  nonempty and irreducible.
* `X.IsSeparated` is absolute separatedness over the terminal scheme.
* The introduction motivates the question with examples of non-separated
  schemes. The precise claim is the implication in the quoted paragraph.
-/

namespace OMA.S_mo_504729

open AlgebraicGeometry CategoryTheory

universe u

theorem main : ∀ (X S : Scheme.{u}) (f : X ⟶ S),
    IsNoetherian X → IsNoetherian S → IsAffine S →
    LocallyOfFiniteType f → QuasiCompact f →
    (∀ s : S, IsAffine (f.fiber s) ∧ IrreducibleSpace (f.fiber s)) →
    X.IsSeparated := by
  sorry

end OMA.S_mo_504729
