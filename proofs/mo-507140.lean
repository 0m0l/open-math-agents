import OMAStatements.S_mo_507140
import Mathlib

-- Adapted from the Apache-2.0 open batch PR #187817 by xor2k.

namespace OMA.Sol507140
open OMA.S_mo_507140
open scoped ContDiff Manifold
open Manifold

abbrev G0 : Type := Multiplicative (ZMod 2)

def M0 : Type := G0

instance : TopologicalSpace M0 := ⊥
instance : DiscreteTopology M0 := ⟨rfl⟩
instance : Finite M0 := inferInstanceAs (Finite G0)
instance : MulAction G0 M0 := inferInstanceAs (MulAction G0 G0)

instance : Unique (E 0) := by
  haveI : Subsingleton (E 0) := inferInstance
  exact Unique.mk' _

instance : ChartedSpace (E 0) M0 := ChartedSpace.ofDiscreteTopology

instance : IsManifold 𝓘(ℝ, E 0) ∞ M0 := by
  have := IsManifold.of_discreteTopology (𝕜 := ℝ) (E := E 0) (M := M0) ∞
  exact this

instance tsub {M : Type*} [TopologicalSpace M] [ChartedSpace (E 0) M] (x : M) :
    Subsingleton (TangentSpace 𝓘(ℝ, E 0) x) := inferInstanceAs (Subsingleton (E 0))

noncomputable def ee {M : Type*} [TopologicalSpace M] [ChartedSpace (E 0) M] (x : M) :
    (TangentSpace 𝓘(ℝ, E 0) x × E 0) ≃L[ℝ] E 0 :=
  (LinearEquiv.ofSubsingleton (R := ℝ) (TangentSpace 𝓘(ℝ, E 0) x × E 0) (E 0)).toContinuousLinearEquiv

def x0 : M0 := (1 : G0)

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_507140.main) := by
  intro H
  have hs : SmoothAction G0 0 M0 := fun g => contMDiff_of_discreteTopology
  let fr : EquivStableFraming G0 0 M0 (E 0) (E 0) (Representation.trivial ℝ G0 (E 0))
      (Representation.trivial ℝ G0 (E 0)) :=
    { e := fun x => ee x
      smooth := by
        have : (fun p : TangentBundle 𝓘(ℝ, E 0) M0 × E 0 =>
            ee p.1.proj (p.1.snd, p.2)) = fun _ => 0 := by
          funext p; exact Subsingleton.elim _ _
        rw [this]
        exact contMDiff_const
      equivariant := fun g x v w => Subsingleton.elim _ _ }
  obtain ⟨n, f, hf, hfe⟩ := H G0 0 M0 hs (E 0) (E 0) (Representation.trivial ℝ G0 (E 0))
    (Representation.trivial ℝ G0 (E 0)) ⟨fr⟩
  have h1 : f ((Multiplicative.ofAdd (1 : ZMod 2)) • x0) = f x0 := by
    rw [hfe]
    refine Prod.ext (Subsingleton.elim _ _) rfl
  have h2 := hf.isEmbedding.injective h1
  have h3 : (Multiplicative.ofAdd (1 : ZMod 2)) = (1 : G0) := by
    have : (Multiplicative.ofAdd (1 : ZMod 2)) * (1 : G0) = (1 : G0) := h2
    simpa using this
  have h4 : (1 : ZMod 2) = 0 := h3
  exact absurd h4 (by decide)

end OMA.Sol507140

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507140.main) := OMA.Sol507140.disproof_aux
