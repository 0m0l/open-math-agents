import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Ring

/-!
# Skew zonal polynomials from ordinary power-sum expansions

A row of degree n lists the coefficients of the power sums indexed by
partitions of n. The raw skew uses the coefficients of ordinary multiplication
in the chosen basis, as in MathOverflow question 391823.
-/

namespace OMA.S_mo_391823

open Finset
noncomputable section

abbrev Profile (n : ℕ) := Nat.Partition n → ℚ

def productProfile {m d : ℕ} (f : Profile m) (g : Profile d) : Profile (m+d) :=
  fun q => ∑ a : Nat.Partition m, ∑ b : Nat.Partition d,
    if a.parts + b.parts = q.parts then f a * g b else 0

def evaluation {d : ℕ} (v w : Profile d) : ℚ := ∑ t, v t * w t

def skew {m d : ℕ} (Z : Module.Basis (Nat.Partition (m+d)) ℚ (Profile (m+d)))
    (f : Profile m) (V : Nat.Partition d → Profile d) (l : Nat.Partition (m+d)) : Profile d :=
  fun t => ∑ j, Z.repr (productProfile f (V j)) l * V j t

def rows {n : ℕ} (Z : Module.Basis (Nat.Partition n) ℚ (Profile n)) :
    Matrix (Nat.Partition n) (Nat.Partition n) ℚ := fun i j => Z i j

def replacement {m d : ℕ} (f : Profile m) (V : Nat.Partition d → Profile d)
    (w : Profile d) : Profile (m+d) := ∑ j, evaluation (V j) w • productProfile f (V j)

def ones {d : ℕ} (N : ℕ) : Profile d := fun t => (N : ℚ) ^ t.parts.card

def unitWeight {d : ℕ} (t : Nat.Partition d) : Profile d := fun u => if t = u then 1 else 0

theorem main : ∀ {m d : ℕ} (Z : Module.Basis (Nat.Partition (m+d)) ℚ (Profile (m+d)))
    (f : Profile m) (V : Nat.Partition d → Profile d) (l : Nat.Partition (m+d)),
    (rows Z).det ≠ 0 ∧
    (∀ w : Profile d, evaluation (skew Z f V l) w =
      ((rows Z).updateRow l (replacement f V w)).det / (rows Z).det) ∧
    (∀ t : Nat.Partition d, skew Z f V l t =
      ((rows Z).updateRow l (replacement f V (unitWeight t))).det / (rows Z).det) ∧
    (∀ N : ℕ, evaluation (skew Z f V l) (ones N) =
      ((rows Z).updateRow l (replacement f V (ones N))).det / (rows Z).det) := by
  sorry

end
end OMA.S_mo_391823
