import OMAStatements.S_mo_150945
import Mathlib

namespace OMA.S_mo_150945

open Classical

private theorem oep : OrderExtensionPrinciple := by
  intro α r hr
  have hpre : IsPreorderRel r := hr.1
  letI : PartialOrder α :=
    { le := r
      lt := fun x y => r x y ∧ ¬ r y x
      le_refl := hpre.1
      le_trans := hpre.2
      lt_iff_le_not_ge := fun x y => Iff.rfl
      le_antisymm := hr.2 }
  obtain ⟨s, hs, hle⟩ := extend_partialOrder (α := α) (· ≤ ·)
  refine ⟨s, ?_, ?_⟩
  · exact ⟨⟨⟨hs.refl, hs.trans⟩, fun x y hxy hyx => hs.antisymm x y hxy hyx⟩, hs.total⟩
  · intro x y hxy
    exact hle x y hxy

private theorem pep : PreorderExtensionPrinciple := by
  intro α r hpre
  letI : Preorder α :=
    { le := r
      lt := fun x y => r x y ∧ ¬ r y x
      le_refl := hpre.1
      le_trans := hpre.2
      lt_iff_le_not_ge := fun x y => Iff.rfl }
  let A := Antisymmetrization α (· ≤ ·)
  let toA : α → A := toAntisymmetrization (· ≤ ·)
  obtain ⟨s, hs, hle⟩ := extend_partialOrder (α := A) (· ≤ ·)
  refine ⟨fun x y => s (toA x) (toA y), ?_, ?_⟩
  · exact ⟨⟨fun x => hs.refl _, fun x y z => hs.trans _ _ _⟩, fun x y => hs.total _ _⟩
  · constructor
    · intro x y hxy
      exact hle (toA x) (toA y) (show toA x ≤ toA y from hxy)
    · intro x y hxy
      refine ⟨hle (toA x) (toA y) (show toA x ≤ toA y from hxy.1), ?_⟩
      intro hyx
      have hEq : toA y = toA x :=
        hs.antisymm (toA y) (toA x) hyx (hle (toA x) (toA y) (show toA x ≤ toA y from hxy.1))
      have hrxy : r y x := (Quotient.exact hEq).1
      exact hxy.2 hrxy

theorem key_main :
    (OrderExtensionPrinciple → PreorderExtensionPrinciple) ∧
    (PreorderExtensionPrinciple → OrderingPrinciple → OrderExtensionPrinciple) ∧
    (PreorderExtensionPrinciple ↔ PreorderExtensionOnPartialOrders) ∧
    (∀ (α : Type) (r s t : α → α → Prop),
      IsPartialOrderRel r →
      IsTotalPreorderRel s →
      ExtendsStrict r s →
      (∀ x, t x x) →
      (∀ x y z, s x y → s y z → s z x → t x y → t y z → t x z) →
      (∀ x y, s x y → s y x → t x y → t y x → x = y) →
      (∀ x y, s x y → s y x → t x y ∨ t y x) →
      ∃ L : α → α → Prop, IsLinearOrderRel L ∧ ∀ x y, r x y → L x y) := by
  refine ⟨fun _ => pep, ?_, ?_, ?_⟩
  · intro _ _; exact oep
  · constructor
    · intro _ α r hr; exact pep α r hr.1
    · intro _; exact pep
  · intro α r s t hr hs hst _ _ _ _
    exact oep α r hr

end OMA.S_mo_150945

theorem OMA.solution : type_of% @OMA.S_mo_150945.main := OMA.S_mo_150945.key_main
