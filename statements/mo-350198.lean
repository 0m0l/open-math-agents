import Mathlib

/-!
# Counting submodules of a finite exterior algebra

Source: https://mathoverflow.net/questions/350198

Index the exterior basis by subsets of the ordered set of generators.
Put N = 2^n. For each d from 0 to N, enumerate the d-by-N matrices P
over the field. Keep P if it has rank d and, for each generator i,
stacking P over P L_i still gives rank d. Here L_i is the matrix of
left multiplication by generator i. Its column indexed by S is zero
if S contains i. Otherwise it is the unit column indexed by S with i
inserted, with sign determined by the number of elements of S below i.

Divide the count in dimension d by the number of invertible d-by-d
matrices, then sum. Both counts involve only finite
matrices and rank tests. The same formula applies in even and odd
characteristic, and the dimension-zero term is one.
-/

namespace OMA.S_mo_350198

open scoped BigOperators

abbrev V (K : Type*) (d : ℕ) := Fin d → K
abbrev A (K : Type*) [Field K] (n : ℕ) := ExteriorAlgebra K (V K n)

noncomputable def exteriorBasis (K : Type*) [Field K] (n : ℕ) :
    Module.Basis (Finset (Fin n)) K (A K n) :=
  (Pi.basisFun K (Fin n)).ExteriorAlgebra

noncomputable def generatorMul (K : Type*) [Field K] {n : ℕ} (i : Fin n) :
    A K n →ₗ[K] A K n :=
  LinearMap.mul K (A K n) (ExteriorAlgebra.ι K (Pi.basisFun K (Fin n) i))

noncomputable def imageRank {K U W : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup W] [Module K W]
    (P : U →ₗ[K] W) : ℕ :=
  Module.finrank K (LinearMap.range P)

def passes {K : Type*} [Field K] {n d : ℕ} (P : A K n →ₗ[K] V K d) : Prop :=
  imageRank P = d ∧ ∀ i : Fin n, imageRank (P.prod (P.comp (generatorMul K i))) = d

noncomputable def goodMatrixCount (K : Type*) [Field K] (n d : ℕ) : ℕ :=
  Nat.card {C : Finset (Fin n) → V K d // passes ((exteriorBasis K n).constr K C)}

noncomputable def invertibleMatrixCount (K : Type*) [Field K] (d : ℕ) : ℕ :=
  Nat.card {C : Fin d → V K d // imageRank ((Pi.basisFun K (Fin d)).constr K C) = d}

theorem main : ∀ (K : Type) [Field K] [Finite K] (n : ℕ),
    Nat.card (Submodule (A K n) (A K n)) =
      ∑ d : Fin (2 ^ n + 1), goodMatrixCount K n d / invertibleMatrixCount K d := by
  sorry

end OMA.S_mo_350198
