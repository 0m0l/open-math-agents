import Mathlib

namespace OMA.S_mo_353013

structure UniformHypergraph3 (V E : Type*) [Fintype V] [DecidableEq V] [Fintype E] where
  edges : E → Finset V
  uniform : ∀ e : E, (edges e).card = 3

def incidenceMatrix {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (H : UniformHypergraph3 V E) : Matrix V E (ZMod 2) :=
  fun v e => if v ∈ H.edges e then 1 else 0

def circuitSpace {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (H : UniformHypergraph3 V E) : Submodule (ZMod 2) (E → ZMod 2) :=
  LinearMap.ker (Matrix.mulVecLin (incidenceMatrix H))

def circuitWeight {E : Type*} [Fintype E] (x : E → ZMod 2) : ℕ :=
  (Finset.univ.filter (fun e => x e ≠ 0)).card

noncomputable def basisWeight {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {H : UniformHypergraph3 V E} {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (circuitSpace H)) : ℕ :=
  ∑ i : Fin k, circuitWeight (b i).1

def IsGreedyBasis {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {H : UniformHypergraph3 V E} {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (circuitSpace H)) : Prop :=
  Monotone (fun i : Fin k => circuitWeight (b i).1) ∧
  ∀ (i : Fin k) (x : circuitSpace H),
    x ∉ Submodule.span (ZMod 2) (Set.range (fun j : {j : Fin k // j < i} => b j.1)) →
    circuitWeight (b i).1 ≤ circuitWeight x.1

def IsMinWeightBasis {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    {H : UniformHypergraph3 V E} {k : ℕ}
    (b : Module.Basis (Fin k) (ZMod 2) (circuitSpace H)) : Prop :=
  ∀ (c : Module.Basis (Fin k) (ZMod 2) (circuitSpace H)),
    basisWeight b ≤ basisWeight c

theorem main :
    ∀ {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
      (H : UniformHypergraph3 V E)
      (k : ℕ)
      (b : Module.Basis (Fin k) (ZMod 2) (circuitSpace H)),
      (∀ x ∈ circuitSpace H, Even (circuitWeight x)) ∧
      (Monotone (fun i : Fin k => circuitWeight (b i).1) →
        (IsMinWeightBasis b ↔ IsGreedyBasis b)) := by
  sorry

end OMA.S_mo_353013
