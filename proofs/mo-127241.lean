import OMAStatements.S_mo_127241
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_127241.main := by
  intro F P arr bot box hmp hK hS hbot hnec hdist h4 ⟨g, hg1, hg2⟩
  have comp : ∀ a b c, P (arr a b) → P (arr b c) → P (arr a c) := fun a b c hab hbc =>
    hmp _ _ (hmp _ _ (hS a b c) (hmp _ _ (hK (arr b c) a) hbc)) hab
  constructor
  · intro hc
    have n1 : P (box (arr g (arr (box g) bot))) := hnec _ hg1
    have n2 : P (arr (box g) (box (arr (box g) bot))) := hmp _ _ (hdist _ _) n1
    have n3 : P (arr (box (arr (box g) bot)) (arr (box (box g)) (box bot))) := hdist _ _
    have n4 : P (arr (box g) (arr (box (box g)) (box bot))) := comp _ _ _ n2 n3
    have n5 : P (arr (box g) (box bot)) := hmp _ _ (hmp _ _ (hS _ _ _) n4) (h4 g)
    have n6 : P (arr (box g) bot) := comp _ _ _ n5 hc
    have n7 : P g := hmp _ _ hg2 n6
    exact hmp _ _ n6 (hnec _ n7)
  · intro h
    exact hmp _ _ (hbot _) h
