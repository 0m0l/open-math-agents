import OMAStatements.S_mo_264723
import Mathlib
open CategoryTheory AlgebraicGeometry
open OMA.S_mo_264723
theorem OMA.solution : type_of% @OMA.S_mo_264723.main := by
  intro G _ _ X Y F a q i _ hfix hq
  obtain ⟨hs, ho, ht, hr⟩ := hq
  have he : ∀ g : G, i ≫ (a g).hom = i := (hfix F i).mp ⟨𝟙 _, by simp⟩
  have hp : q ⁻¹' (q '' Set.range i) = Set.range i := by
    ext x
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, hx⟩
      obtain ⟨g, hg⟩ := (ho (i z) x (by simp)).mp hx
      exact ⟨z, (congrArg (fun f : F ⟶ X => f z) (he g)).symm.trans hg⟩
    · intro hx
      exact ⟨x, hx, rfl⟩
  have hc : IsClosed (Set.range i) := i.isClosedEmbedding.isClosed_range
  have hv : IsOpen (q '' Set.range i)ᶜ := (ht _ (by simp)).mpr (by rw [Set.preimage_compl, hp]; exact hc.isOpen_compl)
  refine ⟨⟨_, hv⟩, rfl, ?_, ?_⟩
  · change q ⁻¹' (q '' Set.range i)ᶜ = _
    rw [Set.preimage_compl, hp]
  · exact ⟨fun y _ => hs y (by simp), fun x x' _ => ho x x' (by simp), fun S _ => ht S (by simp), fun W _ => hr W le_top⟩
