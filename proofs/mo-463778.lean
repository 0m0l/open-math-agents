import OMAStatements.S_mo_463778
import Mathlib

open OMA.S_mo_463778
open Relation

theorem OMA.solution : type_of% @OMA.S_mo_463778.main := by
  classical
  intro V r κ ac rep size ex compare
  obtain ⟨y, hy⟩ := ex
  have hycard := hy y ReflTransGen.refl
  have htwo : 2 ≤ Cardinal.mk {w : V // r w y} := by rwa [hycard]
  obtain ⟨a, b, hab⟩ := Cardinal.two_le_iff.mp htwo
  have neq {v : V} (hv : r v y) : v ≠ y := by
    rintro rfl
    tauto
  have step {x : V} (hc : ∀ z, r z x → r z y ∨ z = y) {z : V}
      (hz : TransGen r z x) : ReflTransGen r z y := by
    induction hz using TransGen.head_induction_on with
    | single h => grind
    | head h _ ih => exact (ReflTransGen.single h).trans ih
  have build (a : {w : V // r w y}) :
      ∃ x, hereditary r κ x ∧ ∀ z, r z x ↔ (r z y ∧ z ≠ a.val) ∨ z = y := by
    obtain ⟨x, hx⟩ := rep y a.val y
    have e : {w : V // r w y} ≃ {w : V // r w x} := by
      refine Equiv.ofBijective (fun w => ⟨if w.val = a.val then y else w.val, ?_⟩) ⟨?_, ?_⟩
      · grind
      · intro v w he
        by_cases hv : v.val = a.val <;> by_cases hw : w.val = a.val
        · grind
        · grind
        · grind
        · grind
      · intro w
        rcases (hx w.val).mp w.property with h | h
        · aesop
        · grind
    refine ⟨x, ?_, hx⟩
    intro z hz
    cases hz with
    | refl => exact (Cardinal.mk_congr e).symm.trans hycard
    | tail h h' =>
      apply hy _ (step _ (TransGen.tail' h h'))
      grind
  obtain ⟨x, hx, hxmem⟩ := build a
  obtain ⟨t, ht, htmem⟩ := build b
  have sep : x ≠ t := by grind
  have noPath (s t : V) (hs : r y s)
      (ht : ∀ z, r z t → r z y ∨ z = y) : ¬ below r s t := by
    intro h
    exact ac y ((TransGen.single hs).trans_left (step ht h))
  rcases compare x t hx ht sep with h | h
  · grind
  · grind
