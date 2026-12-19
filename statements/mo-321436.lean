import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.Constructions.SumProd

/-!
# Cutting and gluing complex surfaces

Source: https://mathoverflow.net/questions/321436 (Kim)
Credit: @samuelkahessay

The explicit existence question asks for a pair of complex two-manifolds
which can be cut along real three-manifolds and glued to form a new complex
two-manifold. We give witnesses in complex coordinates. Connected open
domains in ℂ² carry their standard complex structures. In real linear
coordinates the common cut is an open part of {0} × ℝ × ℂ inside both
domains. Retain opposite closed sides and identify just the common cut.

The quotient topology must agree with the topology of the output domain.
The inclusions in these coordinates are holomorphic on both interiors and
extend across the cut by the identity. To witness novelty we require the
result to be biholomorphic to neither input.
-/

namespace OMA.S_mo_321436

open Set Topology

abbrev SurfaceModel := ℂ × ℂ

def Biholomorphic (S T : Set SurfaceModel) : Prop :=
  ∃ f g : SurfaceModel → SurfaceModel,
    MapsTo f S T ∧ MapsTo g T S ∧ InvOn g f S T ∧
    DifferentiableOn ℂ f S ∧ DifferentiableOn ℂ g T

def GluesTo (A B W : Set SurfaceModel) : Prop :=
  ∃ (ha : A ⊆ W) (hb : B ⊆ W),
    IsQuotientMap (Sum.elim (inclusion ha) (inclusion hb))

theorem main :
    ∃ (U V W : Set SurfaceModel) (e : SurfaceModel ≃L[ℝ] (ℝ × ℝ) × ℂ),
      IsOpen U ∧ IsConnected U ∧ IsOpen V ∧ IsConnected V ∧
      IsOpen W ∧ IsConnected W ∧
      (U ∩ {z | (e z).1.1 = 0}).Nonempty ∧
      U ∩ {z | (e z).1.1 = 0} = V ∩ {z | (e z).1.1 = 0} ∧
      GluesTo (U ∩ {z | (e z).1.1 ≤ 0}) (V ∩ {z | 0 ≤ (e z).1.1}) W ∧
      ¬ Biholomorphic W U ∧ ¬ Biholomorphic W V := by
  sorry

end OMA.S_mo_321436
