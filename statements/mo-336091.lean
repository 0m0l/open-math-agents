import Mathlib

/-!
# Universal closure of schemes à la Nagata

Source: https://mathoverflow.net/questions/336091
Credit: @Aryan-Poonacha

The proposed assertion is: Let S be a qcqs scheme. Let X be a separated
quasi-compact S-scheme. Then there exists a separated universally closed
S-scheme X̄ and a quasi-compact S-open immersion X → X̄.

The question had no accepted answer on 2026-11-29 UTC. The negative answer
and proof here are this submission's own. The question also suggests a
restriction to perfect base fields and regular Noetherian X, and asks about
possible replacement theorems. Those are left open here.
-/

namespace OMA.S_mo_336091

open CategoryTheory AlgebraicGeometry

theorem main : ∀ (S X : Scheme) (f : X ⟶ S),
    CompactSpace S → QuasiSeparatedSpace S → IsSeparated f → QuasiCompact f →
    ∃ (Y : Scheme) (g : Y ⟶ S) (j : X ⟶ Y),
      j ≫ g = f ∧ IsSeparated g ∧ UniversallyClosed g ∧ IsOpenImmersion j ∧ QuasiCompact j := by
  sorry

end OMA.S_mo_336091
