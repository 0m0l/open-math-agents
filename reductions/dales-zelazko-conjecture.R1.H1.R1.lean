import OMAReductions.R_dales_zelazko_conjecture_R1
import Mathlib

/-!
# Reduction R1.H1.R1 of Dales–Żelazko conjecture (Commutative vs Non-Commutative Semisimple Split)

Credit: @faddat

Splits `R1.H1` (semisimple Dales–Żelazko conjecture) into:
* `H1`: Commutative semisimple Dales–Żelazko theorem (Ferreira–Tomassini 1978 / Dales–Żelazko 2012
  Theorem 3.2) — provable unconditionally via Sinclair–Tullo Lemma 1, Dales–Żelazko Theorem 2.3,
  spectral topological zero divisors, and Akizuki–Hopkins–Levitzki.
* `H2`: Non-commutative semisimple Dales–Żelazko conjecture (`∃ a b : A, a * b ≠ b * a`).
-/

namespace OMA.R_dales_zelazko_conjecture_R1_H1_R1

/-- Commutative semisimple Dales–Żelazko theorem: every commutative semisimple unital complex
Banach algebra in which every maximal ideal is algebraically finitely generated is
finite-dimensional over `ℂ`. -/
def H1 : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    Ring.jacobson A = ⊥ →
    (∀ M : Ideal A, M.IsMaximal → M.FG) → Module.Finite ℂ A

/-- Non-commutative semisimple Dales–Żelazko conjecture: every non-commutative semisimple unital
complex Banach algebra in which every maximal left ideal is algebraically finitely generated is
finite-dimensional over `ℂ`. -/
def H2 : Prop :=
  ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
    Ring.jacobson A = ⊥ →
    (∃ a b : A, a * b ≠ b * a) →
    (∀ M : Ideal A, M.IsMaximal → M.FG) → Module.Finite ℂ A

theorem main : H1 → H2 → OMA.R_dales_zelazko_conjecture_R1.H1 := by
  intro h1 h2 A _ _ _ hss hDZ
  by_cases hcomm : ∀ a b : A, a * b = b * a
  · let _ : NormedCommRing A :=
      { (inferInstance : NormedRing A) with mul_comm := hcomm }
    exact h1 A hss hDZ
  · push_neg at hcomm
    exact h2 A hss hcomm hDZ

end OMA.R_dales_zelazko_conjecture_R1_H1_R1
