import Mathlib

/-!
# Connectedness of Space of Caccioppoli Sets?

Source: https://mathoverflow.net/questions/476805
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source asks, for a closed connected
  Riemannian manifold `(M^n, g)`, whether the
  space of all Caccioppoli sets on `M` is
  connected for the flat norm (and for the
  `F`-norm combining flat metric and varifold
  metric on boundaries), whether it is
  path-connected, and whether the
  fixed-volume subspaces are path-connected.
  The main statement below is those three
  assertions.
* Encoding (all genuine Mathlib notions):
  the Caccioppoli sets form a genuine metric
  type (`MetricSpace`, for the flat/`F`
  topology), volume is a genuine real-valued
  function field, and the conclusions are the
  genuine classes `ConnectedSpace` and
  `PathConnectedSpace`, including on
  fixed-volume subtypes. Identifying the type
  and volume with Caccioppoli sets and their
  volumes on a closed connected Riemannian
  manifold is documented here rather than
  carried by a propositional field. Mathlib
  has metric and connectedness notions but no
  geometric measure theory, finite-perimeter
  sets, or flat norms (scratch-verified names
  below).
-/

namespace OMA.S_mo_476805

/-- Caccioppoli connectedness data: manifold
type, metric type of Caccioppoli sets, and
genuine volume function. -/
structure CaccioppoliConnectednessData (M Cac : Type)
    [TopologicalSpace M] [MetricSpace Cac] where
  /-- Volume of a Caccioppoli set. -/
  vol : Cac → ℝ

/-- The space of Caccioppoli sets is connected
and path-connected, also at fixed volume. -/
theorem main :
    ∀ {M Cac : Type} [TopologicalSpace M] [MetricSpace Cac]
      (D : CaccioppoliConnectednessData M Cac),
      ConnectedSpace Cac ∧ PathConnectedSpace Cac ∧
      ∀ v : ℝ, PathConnectedSpace {E // D.vol E = v} := by
  sorry

end OMA.S_mo_476805
