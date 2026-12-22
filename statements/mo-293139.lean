import Mathlib

/-!
# Averaging the successive-minima bound for the cubic kernel lattices

Source: https://mathoverflow.net/questions/293139

The question asks for a bound on the sum of the successive-minima error majorants
and, in particular, on the frequency of lattices with a small first minimum.
The result gives both bounds in terms of an arbitrary cutoff.
-/

namespace OMA.S_mo_293139

open scoped BigOperators

abbrev Vec (s : ℕ) := Fin s → ℤ
abbrev Box (s R : ℕ) := Fin s → Fin (2 * R + 1)

def decode {s R : ℕ} (z : Box s R) : Vec s :=
  fun i => ((z i).val : ℤ) - (R : ℤ)

def cubicForm {s : ℕ} (y : Vec s) : Vec s →+ ℤ where
  toFun x := ∑ i, x i * (y i)^3
  map_zero' := by simp
  map_add' x z := by simp [add_mul, Finset.sum_add_distrib]

def cubicLattice {s : ℕ} (y : Vec s) : AddSubgroup (Vec s) :=
  (cubicForm y).ker

def primitive {s : ℕ} (y : Vec s) : Prop :=
  ∀ a : ℕ, (∀ i, a ∣ (y i).natAbs) → a = 1

noncomputable def primitiveBox (s Y : ℕ) : Finset (Box s Y) := by
  classical
  exact Finset.univ.filter (fun y => primitive (decode y))

def hasShortVector {s : ℕ} (T : ℕ) (y : Vec s) : Prop :=
  ∃ x : Box s T, decode x ≠ 0 ∧ decode x ∈ cubicLattice y

noncomputable def shortLattices (s Y T : ℕ) : Finset (Box s Y) := by
  classical
  exact (primitiveBox s Y).filter (fun y => hasShortVector T (decode y))

/-- Squared Euclidean length in the original coordinates of the lattice. -/
def squaredLength {s : ℕ} (x : Vec s) : ℝ := ∑ i, (x i : ℝ)^2

def admissibleRadii {s : ℕ} (y : Vec s) (k : ℕ) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ v : Fin k → Vec s,
    LinearIndependent ℝ (fun j i => (v j i : ℝ)) ∧
      ∀ j, v j ∈ cubicLattice y ∧ squaredLength (v j) ≤ r^2}

noncomputable def successiveMinimum {s : ℕ} (y : Vec s) (k : ℕ) : ℝ :=
  sInf (admissibleRadii y k)

noncomputable def minimumProduct {d : ℕ} (y : Vec (d + 2)) : ℝ :=
  ∏ j : Fin d, successiveMinimum y (j.val + 1)

def BoxBound (s Y : ℕ) : ℕ := (2 * Y + 1)^s

/-- The dimension is d+2, so the error majorant has d successive minima. -/
theorem main :
    (∀ (s Y : ℕ) (y : Vec s),
      (∃ z : Box s Y, decode z = y) ↔ ∀ i, |y i| ≤ (Y : ℤ)) ∧
    ∀ (d Y T : ℕ), 1 ≤ T →
      (shortLattices (d + 2) Y T).card ≤ BoxBound (d + 2) T * BoxBound (d + 1) Y ∧
      (∀ y ∈ primitiveBox (d + 2) Y,
        successiveMinimum (decode y) 1 ≤ (T : ℝ) →
        y ∈ shortLattices (d + 2) Y T) ∧
      ∀ X : ℝ, 0 ≤ X →
        (∑ y ∈ primitiveBox (d + 2) Y,
          (1 + X^d / minimumProduct (decode y))) ≤
        (BoxBound (d + 2) Y : ℝ) * (1 + X^d / (T : ℝ)^d) +
          (BoxBound (d + 2) T * BoxBound (d + 1) Y : ℕ) * X^d := by
  sorry

end OMA.S_mo_293139
