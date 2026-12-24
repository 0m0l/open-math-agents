import OMAStatements.S_mo_210531
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_210531.main := by
  intro X I old small large hmono hun hrefl hdense hsat g hg
  have h := fun i => hdense (g i) (hg i)
  choose f hfo hfs hfl using h
  obtain ⟨i, j, hij, hs⟩ := hsat f hfo hfs
  refine ⟨i, j, hij, fun hl => ?_⟩
  have h1 : ¬ large (f i ∩ f j) := fun h => hs (hrefl _ _ (hfo i) (hfo j) h)
  apply h1
  refine hmono _ _ ?_ (hun _ _ (hun _ _ (hfl i) (hfl j)) hl)
  intro x hx
  by_cases a : x ∈ g i
  · by_cases b : x ∈ g j
    · exact Or.inr ⟨a, b⟩
    · exact Or.inl (Or.inr ⟨hx.2, b⟩)
  · exact Or.inl (Or.inl ⟨hx.1, a⟩)
