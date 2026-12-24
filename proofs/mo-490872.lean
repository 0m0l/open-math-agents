import OMAStatements.S_mo_490872
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_490872.main := by
  intro H _ G L
  have hrel : ∀ a b : G, QuotientGroup.leftRel (L.subgroupOf G) a b ↔
      QuotientGroup.leftRel L (a : H) b := by
    intro a b
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf]
    simp
  let ι : G ⧸ L.subgroupOf G → H ⧸ L :=
    Quotient.map' (fun g : G => (g : H)) (fun a b hab => (hrel a b).1 hab)
  refine ⟨ι, ⟨fun g => rfl, ?_, ?_⟩, ?_⟩
  · intro g q
    induction q using QuotientGroup.induction_on with
    | H x => rfl
  · intro p q hpq
    induction p using QuotientGroup.induction_on with
    | H x =>
    induction q using QuotientGroup.induction_on with
    | H y =>
    apply Quotient.sound'
    exact (hrel x y).2 (Quotient.exact' hpq)
  · rintro f ⟨hf, -, -⟩
    funext q
    induction q using QuotientGroup.induction_on with
    | H x => exact (hf x).trans rfl
