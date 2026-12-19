import OMAStatements.S_mo_288499
import Mathlib
open OMA.S_mo_288499

theorem OMA.solution : type_of% @OMA.S_mo_288499.main := by
  rintro ⟨P, ht, hr⟩
  have e : ofTop Prop = ofRel (fun x y => y ≤ x) fun _ => le_rfl := by
    unfold ofTop ofRel; congr; ext s; rw [Topology.IsUpperSet.closure_eq_lowerClosure]; simp
  have := (hr _ _ _ False True).1 (e ▸ (ht Prop inferInstance False True).2 ⟨⟨⟨fun t => t ≠ 0, continuous_Prop.2 isOpen_ne⟩, by simp, by simp⟩⟩)
  exact (this.trans_induction_on (motive := fun {a b} _ => b ≤ a) (fun _ => le_rfl) id fun _ _ h k => le_trans k h) trivial
