import OMAReductions.R_mo_195276_R1

-- Credit: @bigdegenenergy

open OMA.S_mo_195276

/-- Interchange the two objects of the walking isomorphism. -/
private def swapEnds {n : Nat} (t : walkingIso.obj n) : walkingIso.obj n where
  obj := fun j => !(t.obj j)
  hom := fun _ => PUnit.unit
  hom_id := fun _ => rfl
  hom_comp := fun _ _ => rfl

private theorem reverseHomotopy {A B : SSet} {f g : SSetHom A B}
    (h : JoyalHomotopic f g) : JoyalHomotopic g f := by
  obtain ⟨K, h₀, h₁⟩ := h
  refine ⟨{ toFun := fun p => K.toFun (p.1, swapEnds p.2)
            naturality := ?_ }, ?_, ?_⟩
  · intro m n α p
    exact K.naturality α (p.1, swapEnds p.2)
  · intro n x
    exact h₁ x
  · intro n x
    exact h₀ x

private theorem postcomposeHomotopy {A B C : SSet} {f g : SSetHom A B}
    (v : SSetHom B C) (h : JoyalHomotopic f g) :
    JoyalHomotopic (v.comp f) (v.comp g) := by
  obtain ⟨K, h₀, h₁⟩ := h
  refine ⟨v.comp K, ?_, ?_⟩
  · intro n x
    exact congrArg (fun y : B.obj n => v.toFun y) (h₀ x)
  · intro n x
    exact congrArg (fun y : B.obj n => v.toFun y) (h₁ x)

private theorem precomposeHomotopy {A B C : SSet} {f g : SSetHom B C}
    (u : SSetHom A B) (h : JoyalHomotopic f g) :
    JoyalHomotopic (f.comp u) (g.comp u) := by
  obtain ⟨K, h₀, h₁⟩ := h
  refine ⟨{ toFun := fun p => K.toFun (u.toFun p.1, p.2)
            naturality := ?_ }, fun x => h₀ (u.toFun x), fun x => h₁ (u.toFun x)⟩
  intro m n α p
  change K.toFun (u.toFun (A.map α p.1), walkingIso.map α p.2) =
    C.map α (K.toFun (u.toFun p.1, p.2))
  rw [u.naturality]
  exact K.naturality α (u.toFun p.1, p.2)

/-- Precompose each step of a chain, appending it to a given initial chain. -/
private theorem appendPrecomposed {A B C : SSet} (u : SSetHom A B)
    {s : SSetHom A C} {f g : SSetHom B C}
    (h : JoyalEquivRel f g) (hs : JoyalEquivRel s (f.comp u)) :
    JoyalEquivRel s (g.comp u) := by
  induction h with
  | refl => exact hs
  | step _ hstep ih => exact .step ih (precomposeHomotopy u hstep)

theorem OMA.solution : OMA.R_mo_195276_R1.H1 := by
  intro X Y i hi Q _
  obtain ⟨r, hx, hy⟩ := hi
  constructor
  · -- Extend up to homotopy by composing with the inverse.
    intro g
    refine ⟨g.comp r, JoyalEquivRel.step (.refl _) ?_⟩
    exact postcomposeHomotopy g hx
  · -- Transport the chain along the inverse, joining it to the original endpoints.
    intro f g h
    have hstart : JoyalHomotopic f ((f.comp i).comp r) :=
      reverseHomotopy (postcomposeHomotopy f hy)
    have hend : JoyalHomotopic ((g.comp i).comp r) g := postcomposeHomotopy g hy
    exact .step (appendPrecomposed r h (.step (.refl f) hstart)) hend
