import OMAStatements.S_mo_459324
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_459324.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M C W commit verify hv
    refine ⟨⟨Σ (m : M) (c : C), {w : W // verify m w c = true}, fun p => p.1, fun p => p.2.1,
      fun m => ⟨m, (commit m).2, ⟨(commit m).1, hv m⟩⟩, fun m => rfl⟩, fun m => rfl, fun m c => ⟨?_⟩⟩
    exact {
      toFun := fun p => ⟨p.1.2.2.1, by
        obtain ⟨⟨m', c', w, hw⟩, h1, h2⟩ := p
        simp only at h1 h2
        subst h1 h2
        exact hw⟩
      invFun := fun w => ⟨⟨m, c, w.1, w.2⟩, rfl, rfl⟩
      left_inv := by
        rintro ⟨⟨m', c', w, hw⟩, h1, h2⟩
        simp only at h1 h2
        subst h1 h2
        rfl
      right_inv := fun w => rfl }
  · intro A B C S T
    refine ⟨⟨{x : S.P × T.P // S.dst x.1 = T.msg x.2}, fun x => S.msg x.1.1, fun x => T.dst x.1.2,
      fun a => ⟨(S.honest a, T.honest (S.dst (S.honest a))), (T.correct _).symm⟩,
      fun a => S.correct a⟩, fun a => rfl, fun a c => ⟨?_⟩, ?_⟩
    · exact {
        toFun := fun x => ⟨S.dst x.1.1.1, ⟨x.1.1.1, x.2.1, rfl⟩, ⟨x.1.1.2, x.1.2.symm, x.2.2⟩⟩
        invFun := fun y => ⟨⟨(y.2.1.1, y.2.2.1), y.2.1.2.2.trans y.2.2.2.1.symm⟩, y.2.1.2.1, y.2.2.2.2⟩
        left_inv := by
          rintro ⟨⟨⟨p, q⟩, h⟩, h1, h2⟩
          rfl
        right_inv := by
          rintro ⟨b, ⟨p, hp1, hp2⟩, ⟨q, hq1, hq2⟩⟩
          subst hp2
          rfl }
    · intro hS hT x y hxy
      have h1 : T.msg x.1.2 = T.msg y.1.2 := hT _ _ hxy
      have h2 : S.dst x.1.1 = S.dst y.1.1 := by rw [x.2, y.2, h1]
      exact hS _ _ h2
  · intro A B C D S T
    refine ⟨⟨S.P × T.P, fun x => (S.msg x.1, T.msg x.2), fun x => (S.dst x.1, T.dst x.2),
      fun x => (S.honest x.1, T.honest x.2), fun x => by simp [S.correct x.1, T.correct x.2]⟩,
      fun x => rfl, fun x y => ⟨?_⟩, ?_⟩
    · exact {
        toFun := fun p => (⟨p.1.1, (Prod.ext_iff.mp p.2.1).1, (Prod.ext_iff.mp p.2.2).1⟩,
          ⟨p.1.2, (Prod.ext_iff.mp p.2.1).2, (Prod.ext_iff.mp p.2.2).2⟩)
        invFun := fun q => ⟨(q.1.1, q.2.1), Prod.ext q.1.2.1 q.2.2.1, Prod.ext q.1.2.2 q.2.2.2⟩
        left_inv := fun p => rfl
        right_inv := fun q => rfl }
    · intro hS hT x y hxy
      have := Prod.ext_iff.mp hxy
      exact Prod.ext (hS _ _ this.1) (hT _ _ this.2)
