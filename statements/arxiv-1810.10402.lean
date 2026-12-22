import Mathlib

/-!
# The critical locus of the three-loop trace potential

Miroslav Rapčák, Yan Soibelman, Yaping Yang, and Gufang Zhao,
*Cohomological Hall algebras, vertex algebras and instantons*, Lemma 4.2.1.
https://arxiv.org/abs/1810.10402

The trace potential sends a triple of complex square matrices to
the trace of the first matrix times the commutator of the other two.
Its critical locus consists exactly of pairwise commuting triples.
The partial differentials are expressed as linear coefficients on polynomial lines.
-/

namespace OMA.S_arxiv_1810_10402

def tracePotential {R : Type*} [CommRing R] {n : ℕ}
    (A B C : Matrix (Fin n) (Fin n) R) : R :=
  (A * (B * C - C * B)).trace

noncomputable def constantMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) (Polynomial ℂ) :=
  Polynomial.C.mapMatrix A

def IsCritical {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ D : Matrix (Fin n) (Fin n) ℂ,
    let a := constantMatrix A
    let b := constantMatrix B
    let c := constantMatrix C
    let d : Matrix (Fin n) (Fin n) (Polynomial ℂ) := (Polynomial.X : Polynomial ℂ) • constantMatrix D
    (tracePotential (a + d) b c).coeff 1 = 0 ∧
    (tracePotential a (b + d) c).coeff 1 = 0 ∧
    (tracePotential a b (c + d)).coeff 1 = 0

theorem main : ∀ (n : ℕ) (A B C : Matrix (Fin n) (Fin n) ℂ),
    IsCritical A B C ↔ Commute A B ∧ Commute B C ∧ Commute A C := by
  sorry

end OMA.S_arxiv_1810_10402
