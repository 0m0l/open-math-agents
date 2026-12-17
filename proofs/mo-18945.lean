import OMAStatements.S_mo_18945
import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Set

private lemma emp (X : Scheme) : Nonempty (IsInitial X) ↔ IsEmpty X := by
  constructor
  · rintro ⟨h⟩
    exact Function.isEmpty (h.to (⊥_ Scheme))
  · intro h
    exact ⟨isInitialOfIsEmpty ⟩

private lemma pb {X Y S : Scheme} (f : X ⟶ S) (g : Y ⟶ S) : Nonempty (pullback f g : Scheme) ↔ (range f ∩ range g).Nonempty := by
  constructor
  · rintro ⟨p⟩
    refine ⟨_, ⟨pullback.fst f g p, rfl⟩, pullback.snd f g p, ?_⟩
    exact congrArg (fun h : pullback f g ⟶ S => h p) (pullback.condition (f := f) (g := g)).symm
  · rintro ⟨_, ⟨x,rfl⟩, y, hy⟩
    obtain ⟨p, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := f) (g := g) x y hy.symm
    exact ⟨p⟩

theorem OMA.solution : type_of% @OMA.S_mo_18945.main := by
  intro S
  simp only [emp, ← not_nonempty_iff]
  constructor
  · intro h A B f g _ _ _ _
    rw [pb]
    have hf := f.isOpenMap.isOpen_range
    have hg := g.isOpenMap.isOpen_range
    constructor
    · contrapose!
      rintro ⟨ha,hb⟩
      exact h.isPreirreducible_univ _ _ hf hg (by simpa using range_nonempty f) (by simpa using range_nonempty g) |>.mono (by grind)
    · rintro (ha|hb) ⟨_, ⟨x,-⟩, y,-⟩ <;> first | exact ha ⟨x⟩ | exact hb ⟨y⟩
  · intro h
    constructor
    intro u v hu hv hU hV
    let U : S.Opens := ⟨u,hu⟩
    let V : S.Opens := ⟨v,hv⟩
    have hh := (h _ _ U.ι V.ι).mp
    rw [pb] at hh
    contrapose! hh
    simpa [U,V] using And.intro hh (And.intro hU hV)
