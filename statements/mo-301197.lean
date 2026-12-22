import Mathlib

open scoped TensorProduct

namespace OMA.S_mo_301197

local instance (n : ℕ) : LieRing (Matrix (Fin n) (Fin n) ℂ) :=
  LieRing.ofAssociativeRing

local instance (n : ℕ) : LieAlgebra ℂ (Matrix (Fin n) (Fin n) ℂ) :=
  LieAlgebra.ofAssociativeAlgebra

def IsAntiDominantWeight (n : ℕ) (lam : Fin n → ℂ) : Prop :=
  ∃ k : Fin n → ℕ, ∀ j : Fin n,
    lam j = - ∑ i : Fin n, if j.1 < i.1 then (k i : ℂ) else 0

def IsIrreducibleRep (n : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V]
    [LieRingModule (Matrix (Fin n) (Fin n) ℂ) V]
    [LieModule ℂ (Matrix (Fin n) (Fin n) ℂ) V] : Prop :=
  Nontrivial V ∧
    ∀ M : LieSubmodule ℂ (Matrix (Fin n) (Fin n) ℂ) V, M = ⊥ ∨ M = ⊤

def IsHighestWeightVector (n : ℕ) (V : Type)
    [AddCommGroup V] [Module ℂ V]
    [LieRingModule (Matrix (Fin n) (Fin n) ℂ) V]
    [LieModule ℂ (Matrix (Fin n) (Fin n) ℂ) V]
    (lam : Fin n → ℂ) (v₀ : V) : Prop :=
  v₀ ≠ 0 ∧
  (∀ i : Fin n, ⁅Matrix.single i i (1 : ℂ), v₀⁆ = lam i • v₀) ∧
  (∀ i j : Fin n, i < j → ⁅Matrix.single i j (1 : ℂ), v₀⁆ = 0) ∧
  LieSubmodule.lieSpan ℂ (Matrix (Fin n) (Fin n) ℂ) ({v₀} : Set V) = ⊤

def IsSemisimpleRep (n : ℕ) (M : Type)
    [AddCommGroup M] [Module ℂ M]
    [LieRingModule (Matrix (Fin n) (Fin n) ℂ) M]
    [LieModule ℂ (Matrix (Fin n) (Fin n) ℂ) M] : Prop :=
  ∀ N : LieSubmodule ℂ (Matrix (Fin n) (Fin n) ℂ) M,
    ∃ K : LieSubmodule ℂ (Matrix (Fin n) (Fin n) ℂ) M, N ⊔ K = ⊤ ∧ N ⊓ K = ⊥

def IsIrreducibleSubrep (n : ℕ) (M : Type)
    [AddCommGroup M] [Module ℂ M]
    [LieRingModule (Matrix (Fin n) (Fin n) ℂ) M]
    [LieModule ℂ (Matrix (Fin n) (Fin n) ℂ) M]
    (U : LieSubmodule ℂ (Matrix (Fin n) (Fin n) ℂ) M) : Prop :=
  U ≠ ⊥ ∧
    ∀ N : LieSubmodule ℂ (Matrix (Fin n) (Fin n) ℂ) M, N ≤ U → N = ⊥ ∨ N = U

theorem main :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (V W : Type)
      [AddCommGroup V] [Module ℂ V]
      [LieRingModule (Matrix (Fin n) (Fin n) ℂ) V]
      [LieModule ℂ (Matrix (Fin n) (Fin n) ℂ) V]
      [AddCommGroup W] [Module ℂ W]
      [LieRingModule (Matrix (Fin n) (Fin n) ℂ) W]
      [LieModule ℂ (Matrix (Fin n) (Fin n) ℂ) W]
      (lamV lamW : Fin n → ℂ) (v₀ : V) (w₀ : W),
      IsAntiDominantWeight n lamV →
      IsAntiDominantWeight n lamW →
      IsIrreducibleRep n V →
      IsIrreducibleRep n W →
      IsHighestWeightVector n V lamV v₀ →
      IsHighestWeightVector n W lamW w₀ →
      (IsSemisimpleRep n (V ⊗[ℂ] W) ∨
        IsIrreducibleSubrep n (V ⊗[ℂ] W)
          (LieSubmodule.lieSpan ℂ (Matrix (Fin n) (Fin n) ℂ)
            ({v₀ ⊗ₜ[ℂ] w₀} : Set (V ⊗[ℂ] W)))) := by
  sorry

end OMA.S_mo_301197
