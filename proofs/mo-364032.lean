import OMAStatements.S_mo_364032
import Mathlib

namespace OMA.S_mo_364032.Aux
open OMA.S_mo_364032

universe u

/-- A copy of a type carrying the discrete (equality) order. -/
def Eqo (α : Type u) : Type u := α

instance (α : Type u) [TopologicalSpace α] : TopologicalSpace (Eqo α) :=
  inferInstanceAs (TopologicalSpace α)

instance (α : Type u) : PartialOrder (Eqo α) where
  le a b := a = b
  le_refl _ := rfl
  le_trans _ _ _ h1 h2 := h1.trans h2
  le_antisymm _ _ h _ := h

instance (α : Type u) [TopologicalSpace α] [CompactSpace α] : CompactSpace (Eqo α) :=
  inferInstanceAs (CompactSpace α)

instance (α : Type u) [TopologicalSpace α] [T2Space α] : T2Space (Eqo α) :=
  inferInstanceAs (T2Space α)

instance (α : Type u) [TopologicalSpace α] [T2Space α] : OrderClosedTopology (Eqo α) where
  isClosed_le' := by
    have : {p : Eqo α × Eqo α | p.1 ≤ p.2} = {p : α × α | p.1 = p.2} := rfl
    rw [this]
    have h2 : IsClosed {p : α × α | p.1 = p.2} := isClosed_eq continuous_fst continuous_snd
    exact h2

lemma eqo_le {α : Type u} {a b : Eqo α} : a ≤ b ↔ a = b := Iff.rfl

end OMA.S_mo_364032.Aux

open OMA.S_mo_364032 OMA.S_mo_364032.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_364032.main := by
  intro X _ _ _ _
  constructor
  · intro hP
    have hord : ∀ x y : X, x ≤ y → x = y := by
      obtain ⟨h, hc, hm, hg⟩ := @hP (Eqo X) X inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (id : X → X) (id : Eqo X → X)
        continuous_id monotone_id (continuous_id' ) (fun a b hab => by
          have : a = b := hab
          subst this; exact le_rfl) (fun x => ⟨x, rfl⟩)
      intro x y hxy
      have := hm hxy
      have e : ∀ z, h z = z := fun z => congrFun hg z
      have := e x ▸ e y ▸ this
      exact this
    refine ⟨?_, hord⟩
    have : CompactT2.Projective X := by
      intro Y Z _ _ _ _ _ _ f g hf hg hs
      obtain ⟨h, hc, hm, hgh⟩ := @hP (Eqo Y) (Eqo Z) inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance (f : X → Eqo Z) (g : Eqo Y → Eqo Z)
        hf (fun a b hab => by
          have := hord a b hab
          subst this; exact le_rfl) hg (fun a b hab => by
          have : a = b := hab
          subst this; exact le_rfl) hs
      exact ⟨h, hc, hgh⟩
    exact this.extremallyDisconnected
  · rintro ⟨hED, hord⟩
    intro Y Z _ _ _ _ _ _ _ _ f g hf _ hg _ hs
    obtain ⟨h, hc, hgh⟩ := CompactT2.ExtremallyDisconnected.projective (A := X) hf hg hs
    refine ⟨h, hc, fun x y hxy => ?_, hgh⟩
    have := hord x y hxy
    subst this; exact le_rfl
