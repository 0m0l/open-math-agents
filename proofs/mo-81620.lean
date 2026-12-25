import OMAStatements.S_mo_81620
import Mathlib

open OMA.S_mo_81620

theorem OMA.solution : type_of% @OMA.S_mo_81620.main := by
  intro I A C _ _ E B _ _ j p k r hp hker hr
  let f : E →+ ((∀ i, A i) × B) :=
    { toFun := Coordinates p k r
      map_zero' := by simp [Coordinates, funext_iff]
      map_add' := by
        intro x y
        ext <;> simp [Coordinates] }
  have hj (a : ∀ i, A i) : f (j a) = (a, 0) := by
    change Coordinates p k r (j a) = _
    exact Prod.ext (funext fun i => by simp [Coordinates, hr])
      ((hker (j a)).mpr ⟨a, rfl⟩)
  have hi : Function.Injective f := by
    intro x y h
    have hz : f (x - y) = 0 := by rw [map_sub, h, sub_self]
    obtain ⟨a, ha⟩ := (hker (x - y)).mp (congrArg Prod.snd hz)
    rw [← ha, hj] at hz
    have ha0 : a = 0 := congrArg Prod.fst hz
    rw [ha0, map_zero] at ha
    exact sub_eq_zero.mp ha.symm
  have hs : Function.Surjective f := by
    rintro ⟨a, b⟩
    obtain ⟨x, hx⟩ := hp b
    refine ⟨j (a - (f x).1) + x, ?_⟩
    rw [map_add, hj]
    exact Prod.ext (sub_add_cancel _ _) ((zero_add (p x)).trans hx)
  exact ⟨AddEquiv.ofBijective f ⟨hi, hs⟩, fun _ => rfl⟩
