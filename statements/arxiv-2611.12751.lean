import Mathlib

/-!
# Compatible lattice splittings for independent sets in cluster quivers

Josephine Hlavinka, *Functorial Homological Mirror Symmetry for Acyclic
Cluster Varieties*, Lemma 3.15.
https://arxiv.org/abs/2611.12751

In the vertex coordinates on the character lattice, the exchange columns
of an independent set vanish in that set of coordinates. The chosen dual
system gives a complementary lattice to their span, and the decompositions
are compatible on passage to smaller sets.
-/

namespace OMA.S_arxiv_2611_12751

def B {V : Type*} (dual : V → (V → ℤ) →ₗ[ℤ] ℤ) (I J : Finset V) :
    Submodule ℤ (V → ℤ) where
  carrier := {x | (∀ i ∈ I, x i = 0) ∧ (∀ j ∈ J, dual j x = 0)}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' := fun hx hy => ⟨fun i hi => by simp [hx.1 i hi, hy.1 i hi],
    fun j hj => by simp [hx.2 j hj, hy.2 j hj]⟩
  smul_mem' := fun a x hx => ⟨fun i hi => by simp [hx.1 i hi],
    fun j hj => by
      change dual j (a • x) = 0
      rw [map_smul, hx.2 j hj, smul_zero]⟩

def C {V : Type*} (c : V → V → ℤ) (J : Finset V) : Submodule ℤ (V → ℤ) :=
  Submodule.span ℤ (c '' (J : Set V))

theorem main : ∀ {V : Type*} [Fintype V] [DecidableEq V]
    (mutable : Finset V) (c : V → V → ℤ) (dual : V → (V → ℤ) →ₗ[ℤ] ℤ)
    (I J I' J' : Finset V), I ⊆ mutable → J ⊆ I → I' ⊆ I → J' ⊆ J →
    (∀ i ∈ mutable, ∀ j ∈ mutable, c j i = -c i j) →
    (∀ i ∈ I, ∀ j ∈ I, c j i = 0) →
    (∀ i ∈ mutable, ∀ j ∈ mutable, dual i (c j) = if i = j then 1 else 0) →
    C c J ≤ B dual I ∅ ∧
    C c J ⊔ B dual I J = B dual I ∅ ∧ Disjoint (C c J) (B dual I J) ∧
    B dual I J ≤ B dual I' J' ∧
    C c (J \ J') ⊔ B dual I J = B dual I J' ∧
    Disjoint (C c (J \ J')) (B dual I J) ∧
    B dual I' J' ⊓ B dual I ∅ = B dual I J' := by
  sorry

end OMA.S_arxiv_2611_12751
