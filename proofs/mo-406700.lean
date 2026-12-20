import OMAStatements.S_mo_406700
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_406700.main := by
  intro A B _ _ _ i g f
  constructor
  intro a hfa
  by_contra ha
  have hr : g (f a) ≠ 0 := (hfa.map g).ne_zero
  have hiu : IsUnit (i (g (f a))) := (Ne.isUnit hr).map i
  have hsub : IsUnit (a - i (g (f a))) := by
    by_contra hs
    have := IsLocalRing.nonunits_add ha (show -(a - i (g (f a))) ∈ nonunits A from fun h => hs (by simpa using h.neg))
    simp at this
    exact hr this
  have hid : (g.comp (f.comp i)) = RingHom.id ℝ := Subsingleton.elim _ _
  have hcomp : g (f (i (g (f a)))) = g (f a) := by
    exact RingHom.congr_fun hid _
  have := (hsub.map (g.comp f))
  simp [hcomp] at this
