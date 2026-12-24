import OMAStatements.S_mo_451977

open OMA.S_mo_451977

theorem OMA.solution : type_of% @OMA.S_mo_451977.main := by
  intro V C D pairs units tensors
  let F := fun X Y => Classical.choose ((pairs X Y).2 (D.pre (D.gen X Y)))
  have nat (X Y : C) : D.post (F X Y) = D.pre (D.gen X Y) :=
    Classical.choose_spec ((pairs X Y).2 (D.pre (D.gen X Y)))
  have lift {A : V} {X Y : C} (a : D.arr A (D.H X Y)) :
      D.post (D.sub a (F X Y)) = D.pre a := by
    rw [D.postSub, nat, ← D.preSub, D.genSub]
  refine ⟨F, ⟨nat, ?_, ?_⟩, ?_⟩
  · intro X
    apply units X
    rw [lift, D.preUnit, D.postUnit]
  · intro X Y Z
    apply tensors X Y Z
    rw [lift, D.right, nat, D.middle, nat, D.left]
  · intro G h
    funext X Y
    apply (pairs X Y).1
    exact (h.1 X Y).trans (nat X Y).symm
