import OMAStatements.S_mo_212543
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212543.main := by
  intro E T h m hs hc
  constructor
  · rintro ⟨t, ht, -⟩ x y z hxy
    rw [← ht x z, ← ht y z, hxy]
  · intro H
    obtain ⟨g, hg⟩ := hs.hasRightInverse
    refine ⟨fun a b => h (m (g a) (g b)), ?_, ?_⟩
    · intro x y
      show h (m (g (h x)) (g (h y))) = h (m x y)
      rw [H _ x _ (hg (h x)), hc x, H _ y _ (hg (h y)), hc y]
    · intro t' ht'
      funext a b
      have := ht' (g a) (g b)
      rwa [hg a, hg b] at this
