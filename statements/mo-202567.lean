import Mathlib

/-!
Source: https://mathoverflow.net/questions/202567
Credit: @Kay0k1

Conditional infinitude criterion at order seven: infinitely many values of a four-entry phase invariant force infinitely many amenable subfactor classes if the invariant sets are constant on each such class. No claim that the Petrescu family satisfies amenability or this rigidity hypothesis.
-/

namespace OMA.S_mo_202567

noncomputable def phase (A : Fin 7 → Fin 7 → ℂ) (p : Fin 7 × Fin 7 × Fin 7 × Fin 7) : ℂ :=
  A p.1 p.2.2.1 * A p.2.1 p.2.2.2 * star (A p.1 p.2.2.2 * A p.2.1 p.2.2.1)

def phases (A : Fin 7 → Fin 7 → ℂ) := Set.range (phase A)

theorem main :
  ∀ (T K : Type) (H : T → Fin 7 → Fin 7 → ℂ) (cls : T → K) (amenable : K → Prop)
    (s : Set T), (∀ t ∈ s, amenable (cls t)) →
    (∀ t ∈ s, ∀ u ∈ s, cls t = cls u → phases (H t) = phases (H u)) →
    (⋃ t ∈ s, phases (H t)).Infinite → (cls '' s).Infinite ∧ cls '' s ⊆ {k | amenable k} := by
  sorry

end OMA.S_mo_202567
