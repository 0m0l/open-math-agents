import OMAStatements.S_mo_364032
import Mathlib

universe u

namespace OMA.P364032

def EqOrd (Y : Type u) : Type u := Y

instance instTop (Y : Type u) [t : TopologicalSpace Y] : TopologicalSpace (EqOrd Y) := t

instance instPO (Y : Type u) : PartialOrder (EqOrd Y) where
  le a b := a = b
  le_refl a := rfl
  le_trans a b c h1 h2 := h1.trans h2
  le_antisymm a b h1 _ := h1

instance instCompact (Y : Type u) [TopologicalSpace Y] [h : CompactSpace Y] :
    CompactSpace (EqOrd Y) := h

instance instOCT (Y : Type u) [TopologicalSpace Y] [T2Space Y] :
    OrderClosedTopology (EqOrd Y) := ⟨isClosed_diagonal (X := Y)⟩

end OMA.P364032

open OMA.P364032 in
theorem OMA.solution : type_of% @OMA.S_mo_364032.main := by
  intro X _ _ _ _
  constructor
  · intro hP
    have hdisc : ∀ x y : X, x ≤ y → x = y := by
      obtain ⟨h, _, hmono, hgh⟩ := hP (EqOrd X) X (id : X → X) (id : EqOrd X → X)
        continuous_id monotone_id continuous_id
        (fun a b hab => le_of_eq (show a = b from hab)) Function.surjective_id
      intro x y hxy
      have h1 : h x = h y := hmono hxy
      have h2 : ∀ z, h z = z := fun z => congrFun hgh z
      rw [← h2 x, ← h2 y]
      exact h1
    refine ⟨?_, hdisc⟩
    apply CompactT2.Projective.extremallyDisconnected
    intro Y Z _ _ _ _ _ _ f g hf hg hsurj
    obtain ⟨h, hc, _, hgh⟩ := hP (EqOrd Y) (EqOrd Z) (f : X → EqOrd Z) (g : EqOrd Y → EqOrd Z)
      hf (fun a b hab => show f a = f b by rw [hdisc a b hab]) hg
      (fun a b hab => show g a = g b from congrArg g hab) hsurj
    exact ⟨h, hc, hgh⟩
  · rintro ⟨hED, hdisc⟩
    intro Y Z _ _ _ _ _ _ _ _ f g hf _ hg _ hsurj
    have hproj : CompactT2.Projective X := CompactT2.ExtremallyDisconnected.projective
    obtain ⟨h, hc, hgh⟩ := hproj hf hg hsurj
    exact ⟨h, hc, fun a b hab => by rw [hdisc a b hab], hgh⟩
