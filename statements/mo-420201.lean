import Mathlib

/-!
# Lipschitz maps: the defining bound and composition

Source: https://mathoverflow.net/questions/420201
Credit: @vince-gonzalez

The post asks which bounded subsets of the Lipschitz-free space $\mathcal{F}(X)$, the predual of the
Lipschitz functions vanishing at a base point, are relatively weakly compact.

Formalized here are the properties of the maps that space is built from: a map Lipschitz with
constant $k$ satisfies the distance bound that defines the condition, and a composite of two
Lipschitz maps is Lipschitz with the product of the constants. Those are what make
$\mathrm{Lip}_0(X)$ a normed space and its predual well defined.

NOT captured: the base point, the free space itself, the weak topology on it, and the
characterization of relatively weakly compact sets the post asks for.
-/

namespace OMA.S_mo_420201

theorem main : ∀ (X Y Z : Type) [MetricSpace X] [MetricSpace Y] [MetricSpace Z]
    (f : X → Y) (g : Y → Z) (kf kg : NNReal),
    LipschitzWith kf f → LipschitzWith kg g →
      LipschitzWith (kg * kf) (g ∘ f) ∧ ∀ x y : X, dist (f x) (f y) ≤ kf * dist x y := by
  sorry

end OMA.S_mo_420201
