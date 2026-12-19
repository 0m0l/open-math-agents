import OMAStatements.S_mo_41809
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff

open Set

theorem OMA.solution : type_of% @OMA.S_mo_41809.main := by
  intro X S _ _ _ f hf Z hZ ho
  have hopen : IsOpen (f '' Z) := by
    rw [← range_domRestrict, ← image_univ]
    exact ho _ isOpen_univ
  have hcl : IsClopen (f '' Z) := ⟨hf.isClosedMap Z hZ, hopen⟩
  have hd : Z = ∅ ∨ f '' Z = univ := by
    simpa only [Set.image_eq_empty] using isClopen_iff.mp hcl
  refine ⟨hd, ?_⟩
  intro _ hn s hc hs
  rcases hd with hz | hu
  · apply hn
    exact hf.restrict (C := Zᶜ) (by simp [hz])
  · obtain ⟨x, hx, hfx⟩ := show s ∈ f '' Z by rw [hu]; exact mem_univ s
    rw [hc.isClosed.closure_eq] at hs
    exact (hs (show x ∈ f ⁻¹' {s} from hfx)).1 hx
