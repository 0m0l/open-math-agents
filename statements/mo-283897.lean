import Mathlib

/-!
# Classification of quadratic submodules in ℂ[[t]]

Source: https://mathoverflow.net/questions/283897

Let M be a finite rank free module over ℂ[[t]], equipped with a regular quadratic form Q.
The question asks for its submodule orbits under SO(Q), allowing the hypothesis that M/N is
torsion free and allowing the form on N/tN to be degenerate.

In coordinates, a regular quadratic form is represented by a symmetric matrix Q with unit
determinant. For each basis adapted to N, record the subset of basis vectors spanning N,
the Gram matrix on those vectors over ℂ[[t]], the ambient Gram matrix at t = 0, and the
determinant of the basis matrix at t = 0. The set of records is nonempty for every N with
torsion-free quotient. Two such submodules have equal sets of records exactly when they
belong to the same SO(Q) orbit.
-/

namespace OMA.S_mo_283897

abbrev R := PowerSeries ℂ
abbrev Mat (n : ℕ) (A : Type) := Matrix (Fin n) (Fin n) A

def Saturated {n : ℕ} (N : Submodule R (Fin n → R)) : Prop :=
  ∀ (a : R), a ≠ 0 → ∀ x : Fin n → R, a • x ∈ N → x ∈ N

noncomputable def markedSpan {n : ℕ} (B : Mat n R) (S : Set (Fin n)) : Submodule R (Fin n → R) :=
  Submodule.span R ((fun j => fun i => B i j) '' S)

noncomputable def gram {n : ℕ} (Q B : Mat n R) : Mat n R := B.transpose * Q * B

def OrbitEq {n : ℕ} (Q : Mat n R) (N P : Submodule R (Fin n → R)) : Prop :=
  ∃ U : Mat n R, U.det = 1 ∧ gram Q U = Q ∧ N.map U.mulVecLin = P

structure Record (n : ℕ) where
  marked : Set (Fin n)
  restrictedGram : Matrix marked marked R
  residueGram : Mat n ℂ
  residueVolume : ℂ

def records {n : ℕ} (Q : Mat n R) (N : Submodule R (Fin n → R)) : Set (Record n) :=
  {d | ∃ B : Mat n R, IsUnit B.det ∧ markedSpan B d.marked = N ∧
    (∀ i j : d.marked, gram Q B i j = d.restrictedGram i j) ∧
    PowerSeries.constantCoeff.mapMatrix (gram Q B) = d.residueGram ∧
    PowerSeries.constantCoeff B.det = d.residueVolume}

theorem main :
    ∀ (n : ℕ) (Q : Mat n R), Q.transpose = Q → IsUnit Q.det →
      ∀ N P : Submodule R (Fin n → R), Saturated N → Saturated P →
        (records Q N).Nonempty ∧ (OrbitEq Q N P ↔ records Q N = records Q P) := by
  sorry

end OMA.S_mo_283897
