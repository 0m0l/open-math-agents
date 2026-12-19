import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Flatly compactifiable morphisms: boundary-fiber obstruction

Source: https://mathoverflow.net/questions/41809

We formalize the topological obstruction to flat compactifications highlighted
in Brian Conrad's comment: given a proper map `fbar : X → S` into a connected
space `S` and a closed boundary `Z ⊆ X` whose restriction `Z.domRestrict fbar`
is an open map (the topological counterpart of flat and locally of finite
presentation), `fbar '' Z` is clopen, so either `Z = ∅` or `Z` meets every
fiber of `fbar`. Consequently, if `X` is Hausdorff, `Zᶜ.domRestrict fbar` is
not proper, and some fiber `Zᶜ ∩ fbar ⁻¹' {s₀}` is compact and dense in
`fbar ⁻¹' {s₀}`, no such open-boundary compactification can exist.
-/

open Set

namespace OMA.S_mo_41809

theorem main :
    ∀ (X S : Type) [TopologicalSpace X] [TopologicalSpace S] [ConnectedSpace S]
      (fbar : X → S) (_ : IsProperMap fbar)
      (Z : Set X) (_ : IsClosed Z) (_ : IsOpenMap (Z.domRestrict fbar)),
      (Z = ∅ ∨ fbar '' Z = univ) ∧
      (∀ [T2Space X], ¬ IsProperMap (Zᶜ.domRestrict fbar) →
        ∀ s₀ : S, IsCompact (Zᶜ ∩ fbar ⁻¹' {s₀}) →
          fbar ⁻¹' {s₀} ⊆ closure (Zᶜ ∩ fbar ⁻¹' {s₀}) → False) := by
  sorry

end OMA.S_mo_41809
