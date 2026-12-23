import OMAReductions.R_dales_zelazko_conjecture_R1_H2_R1
import Mathlib

/-!
# Reduction R1.H2.R1.H2.R1 of Dales–Żelazko conjecture (Finitely-Quasinilpotent / Shulman–Turovskii Split)

Credit: @faddat

Splits `R1.H2.R1.H2` (finitely-generated finite-codimension radical Banach algebra problem) into:
* `H1`: Finitely-quasinilpotent case — if `A` is a unital complex Banach algebra with
  `Module.Finite ℂ (A ⧸ Ring.jacobson A)`, `(Ring.jacobson A).FG`, and every finite subset
  `S ⊆ Ring.jacobson A` has joint spectral radius `0`, then `Module.Finite ℂ A`.
  (Provable unconditionally via Banach Open Mapping Theorem + Riesz's Lemma!)
* `H2`: Shulman–Turovskii finite-quasinilpotency property for a finitely-generated finite-codimension
  Jacobson radical `Ring.jacobson A` — every finite subset `S ⊆ Ring.jacobson A` has joint
  spectral radius `0`.
-/

namespace OMA.R_dales_zelazko_conjecture_R1_H2_R1_H2_R1

/-- Finitely-quasinilpotent radical case: if `A ⧸ Ring.jacobson A` is finite-dimensional,
`Ring.jacobson A` is finitely generated as a left ideal, and every finite subset of
`Ring.jacobson A` has joint spectral radius `0`, then `A` is finite-dimensional over `ℂ`. -/
def H1 : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    Module.Finite ℂ (A ⧸ Ring.jacobson A) →
    (Ring.jacobson A).FG →
    (∀ (S : Finset A), (S : Set A) ⊆ (Ring.jacobson A : Set A) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
        ∀ (l : List A), (∀ x ∈ l, x ∈ S) → l.length = N → ‖l.prod‖ ≤ ε ^ N) →
    Module.Finite ℂ A

/-- Finite-quasinilpotency of a finitely-generated finite-codimension Jacobson radical
(Shulman–Turovskii–Müller property): every finite subset of `Ring.jacobson A` has joint
spectral radius `0`. -/
def H2 : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    Module.Finite ℂ (A ⧸ Ring.jacobson A) →
    (Ring.jacobson A).FG →
    ∀ (S : Finset A), (S : Set A) ⊆ (Ring.jacobson A : Set A) →
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 0 < N ∧
        ∀ (l : List A), (∀ x ∈ l, x ∈ S) → l.length = N → ‖l.prod‖ ≤ ε ^ N

theorem main : H1 → H2 → OMA.R_dales_zelazko_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 A _ _ _ hfin hfg
  exact h1 A hfin hfg (h2 A hfin hfg)

end OMA.R_dales_zelazko_conjecture_R1_H2_R1_H2_R1
