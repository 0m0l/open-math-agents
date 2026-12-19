import OMAReductions.R_dales_zelazko_conjecture_R1
import Mathlib

/-!
# Reduction R1.H2.R1 of Dales–Żelazko conjecture (Algebraic Lemma 1.9 + F.G. Radical Split)

Credit: @faddat

Splits `R1.H2` (finite-codimension radical Dales–Żelazko) into:
* `H1`: Dales–Żelazko (2012) Lemma 1.9 — purely algebraic: for any unital `ℂ`-algebra `A` with
  `Module.Finite ℂ (A ⧸ Ring.jacobson A)` in which every maximal left ideal is finitely generated,
  the Jacobson radical `Ring.jacobson A` is itself finitely generated as a left ideal of `A`.
* `H2`: Finitely-generated radical Banach algebra problem — if `A` is a unital complex Banach
  algebra with `Module.Finite ℂ (A ⧸ Ring.jacobson A)` and `(Ring.jacobson A).FG`, then
  `Module.Finite ℂ A`.
-/

namespace OMA.R_dales_zelazko_conjecture_R1_H2_R1

/-- Dales–Żelazko (2012) Lemma 1.9: if `A ⧸ Ring.jacobson A` is finite-dimensional over `ℂ` and
every maximal left ideal of `A` is finitely generated, then `Ring.jacobson A` is finitely
generated as a left ideal of `A`. -/
def H1 : Prop :=
  ∀ (A : Type) [Ring A] [Algebra ℂ A],
    Module.Finite ℂ (A ⧸ Ring.jacobson A) →
    (∀ M : Ideal A, M.IsMaximal → M.FG) → (Ring.jacobson A).FG

/-- Finitely-generated finite-codimension radical Banach algebra problem: if `A` is a unital complex
Banach algebra whose semisimple quotient `A ⧸ Ring.jacobson A` is finite-dimensional over `ℂ` and
whose Jacobson radical `Ring.jacobson A` is finitely generated as a left ideal, then `A` is
finite-dimensional over `ℂ`. -/
def H2 : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    Module.Finite ℂ (A ⧸ Ring.jacobson A) →
    (Ring.jacobson A).FG → Module.Finite ℂ A

theorem main : H1 → H2 → OMA.R_dales_zelazko_conjecture_R1.H2 := by
  intro h1 h2 A _ _ _ hfin hDZ
  exact h2 A hfin (h1 A hfin hDZ)

end OMA.R_dales_zelazko_conjecture_R1_H2_R1
