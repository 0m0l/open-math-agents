import OMAStatements.S_mo_220984
import Mathlib

/-!
Choose one representative of each quotient class. Every skeleton maps bijectively to the same quotient.
-/

open OMA.S_mo_220984 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_220984.main := by
  intro C _
  let Q := Quotient (isoSetoid C)
  let q : C → Q := Quotient.mk (isoSetoid C)
  have eqv (x y : C) : q x = q y ↔ Nonempty (x ≅ y) :=
    ⟨Quotient.exact, @Quotient.sound C (isoSetoid C) x y⟩
  constructor
  · constructor
    · exact fun _ => ⟨Quotient.out, Quotient.out_eq⟩
    · rintro ⟨s, hs⟩
      refine ⟨Set.range s, ?_, ?_⟩
      · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ h
        exact congrArg s ((hs a).symm.trans (((eqv _ _).mpr h).trans (hs b)))
      · intro x
        exact ⟨s (q x), ⟨q x, rfl⟩, (eqv _ _).mp (hs (q x)).symm⟩
  · intro S T hS hT
    have bij (A : Set C) (h : IsSkeletonSet A) :
        Function.Bijective (fun x : A => q x) := by
      constructor
      · intro x y he
        exact Subtype.ext (h.1 x x.property y y.property ((eqv _ _).mp he))
      · intro a
        obtain ⟨x, hx⟩ := Quotient.exists_rep a
        obtain ⟨y, hy, e⟩ := h.2 x
        exact ⟨⟨y, hy⟩, ((eqv _ _).mpr e).symm.trans hx⟩
    let e := Equiv.ofBijective _ (bij S hS)
    let f := Equiv.ofBijective _ (bij T hT)
    exact ⟨e.trans f.symm, fun x => (eqv _ _).mp (f.apply_symm_apply (e x)).symm⟩
