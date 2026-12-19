import OMAStatements.S_mo_422019
import Mathlib

/-!
Take the intersection of all homotopical classes containing W₁ and W₂. Identities lie in each,
and the two-out-of-six clause holds in each, hence in the intersection. Minimality is by
definition.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_422019.main := by
  intro C _ W₁ W₂ _ _ _ _
  refine ⟨fun X Y f => ∀ V : MorphismProperty C, OMA.S_mo_422019.IsHomotopical V →
    W₁ ≤ V → W₂ ≤ V → V f, ⟨fun X V hV _ _ => hV.1 X, ?_⟩,
    fun X Y f hf V _ h1 _ => h1 f hf, fun X Y f hf V _ _ h2 => h2 f hf,
    fun V hV h1 h2 X Y f hf => hf V hV h1 h2⟩
  intro X₀ X₁ X₂ X₃ f g h hfg hgh
  exact ⟨fun V hV h1 h2 => (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).1,
    fun V hV h1 h2 => (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).2.1,
    fun V hV h1 h2 => (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).2.2.1,
    fun V hV h1 h2 => (hV.2 f g h (hfg V hV h1 h2) (hgh V hV h1 h2)).2.2.2⟩
