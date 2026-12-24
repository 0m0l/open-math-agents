import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Complex.Basic

/-!
Source: https://mathoverflow.net/questions/109386
Credit: @Kay0k1

Extraction of the GL(n-2) multiplicity module from the oscillator
description in the question. Take the central twisted quotient and
ordinary coinvariants for one maximal isotropic direction Y together.
The resulting quotient of V is W, equivariantly for the middle block.

We use the given Schroedinger model in the form of a linear map P from
V onto the locally constant compactly supported W-valued functions on X,
with kernel the central relations. For X = F^(n-2), the multipliers are
m(y,x) = ψ(y·x); only local constancy and separation from the origin are
needed. The middle block L acts by change of variables fixing zero and
the prescribed action on W. Any scalar normalization is included there.

This gives a second Jacquet quotient computing W without choosing any
basis or oscillator vectors. It does not classify the resulting modules
by irreducible parameters or prove the input oscillator decomposition.
-/

namespace OMA.S_mo_109386

def relations {V T : Type} [AddCommGroup V] [Module ℂ V]
    (a : T → Module.End ℂ V) (χ : T → ℂ) : Submodule ℂ V :=
  Submodule.span ℂ {u | ∃ t v, u = a t v - χ t • v}

theorem main :
    ∀ (V W X Y Z L : Type) [AddCommGroup V] [Module ℂ V]
      [AddCommGroup W] [Module ℂ W] [TopologicalSpace X] [Zero X] [Group L]
      (z : Z → Module.End ℂ V) (ψ : Z → ℂ) (a : Y → Module.End ℂ V)
      (m : Y → X → ℂ) (P : V →ₗ[ℂ] (X → W))
      (ρ : L →* Module.End ℂ V) (σ : L →* Module.End ℂ W) (b : L → X → X),
      (∃ B : Set X, IsCompact B ∧ IsClopen B ∧ 0 ∈ B) →
      (∀ y, IsLocallyConstant (m y) ∧ m y 0 = 1) →
      (∀ x : X, x ≠ 0 → ∃ y, m y x ≠ 1) →
      LinearMap.ker P = relations z ψ →
      (∀ f : X → W, (∃ v, P v = f) ↔ IsLocallyConstant f ∧ IsCompact (Function.support f)) →
      (∀ y v x, P (a y v) x = m y x • P v x) →
      (∀ g, b g 0 = 0) →
      (∀ g v x, P (ρ g v) x = σ g (P v (b g x))) →
      let N := relations z ψ ⊔ relations a (fun _ => 1)
      ∃ e : (V ⧸ N) ≃ₗ[ℂ] W, (∀ v, e (N.mkQ v) = P v 0) ∧
        ∀ g v, e (N.mkQ (ρ g v)) = σ g (e (N.mkQ v)) := by
  sorry

end OMA.S_mo_109386
