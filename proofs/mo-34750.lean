import OMAStatements.S_mo_34750
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_34750.main := by
  intro T _ J _ X label _
  refine ⟨fun c hc hglb => ?_, fun c hc hlub => ?_⟩
  · choose t ht using hglb
    have fac : ∀ (s : Cone X) j x, c.π.app j (hc.lift s x) = s.π.app j x := fun s j x => by
      rw [← ConcreteCategory.comp_apply, hc.fac]
    refine ⟨t, fun j x => (ht x).1 ⟨j, rfl⟩, fun s ls hls => ?_⟩
    refine ⟨fun x => hc.lift s x, ⟨fun j x => fac s j x, fun x => ?_⟩, fun f hf => ?_⟩
    · apply (ht _).2
      rintro _ ⟨j, rfl⟩
      simp only
      rw [fac]
      exact hls j x
    · have hu := hc.uniq s (TypeCat.ofHom f) (fun j => by
        ext x
        simpa using hf.1 j x)
      funext x
      have := ConcreteCategory.congr_hom hu x
      simpa using this
  · choose t ht using hlub
    have fac : ∀ (s : Cocone X) j y, hc.desc s (c.ι.app j y) = s.ι.app j y := fun s j y => by
      rw [← ConcreteCategory.comp_apply, hc.fac]
    refine ⟨t, fun j y => (ht _).1 ⟨j, y, rfl, rfl⟩, fun s ls hls => ?_⟩
    refine ⟨fun x => hc.desc s x, ⟨fun j y => fac s j y, fun x => ?_⟩, fun f hf => ?_⟩
    · apply (ht x).2
      rintro _ ⟨j, y, rfl, rfl⟩
      show label j y ≤ ls (hc.desc s (c.ι.app j y))
      rw [fac]
      exact hls j y
    · have hu := hc.uniq s (TypeCat.ofHom f) (fun j => by
        ext y
        simpa using hf.1 j y)
      funext x
      have := ConcreteCategory.congr_hom hu x
      simpa using this
