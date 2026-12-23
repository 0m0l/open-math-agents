import OMAStatements.S_mo_442452
import Mathlib
open CategoryTheory OMA.S_mo_442452
theorem OMA.solution : type_of% @OMA.S_mo_442452.main := by
  intro C _
  refine ⟨fun P Q => ⟨⟨fun s => ⟨s.1.1, ?_⟩, fun t => ⟨(t.1, P.b.inv ≫ t.1 ≫ Q.b.hom), by simpa [loop] using congrArg (· ≫ Q.b.hom) t.2, by simp⟩, fun s => Subtype.ext (Prod.ext rfl (by simp [← s.2.2])), fun t => rfl⟩, fun _ => rfl⟩, fun x u => by ext; simp [loop, normal], fun D _ F P => by ext; simp [loop, restrict]⟩
  simp [loop, Iso.trans_hom, Category.assoc, ← reassoc_of% s.2.1, cancel_epi, Iso.inv_comp_eq, reassoc_of% s.2.2, Iso.hom_inv_id]
