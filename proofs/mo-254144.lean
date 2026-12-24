import OMAStatements.S_mo_254144

open OMA.S_mo_254144

theorem OMA.solution : type_of% @OMA.S_mo_254144.main := by
  intro p hp
  have ev (x : Cycle p 1) : x.a = 0 ∧ x.b = 0 ∧ x.hi = 0 := by
    have h := x.fixed
    simp only [one_mul, neg_one_mul] at h
    have z := (mul_eq_zero.mp x.closed.1).resolve_left hp.ne'
    omega
  have od (x : Cycle p (-1)) : x.lo = 0 ∧ x.b = -x.a ∧ x.hi = 0 := by
    have h := x.fixed
    simp only [neg_one_mul, neg_neg, one_mul] at h
    have z := (mul_eq_zero.mp x.closed.2).resolve_left hp.ne'
    omega
  refine ⟨⟨ev, fun r => ⟨⟨r, 0, 0, 0, by simp, by simp⟩, rfl⟩, ?_⟩,
    od, fun r => ⟨⟨0, r, -r, 0, by simp, by simp⟩, rfl⟩, ?_⟩
  · intro x y
    constructor
    · rintro ⟨a,b,c,h,_,_,z,_⟩
      refine ⟨b, ?_⟩
      rw [z, ← h]
      ring
    · rintro ⟨k,h⟩
      obtain ⟨xa,xb,xc⟩ := ev x
      obtain ⟨ya,yb,yc⟩ := ev y
      refine ⟨k,k,0,by simp,by simp,by simp,?_,by simp [xa,ya],by simp [xb,yb],by simp [xc,yc]⟩
      rw [h]
      ring
  · intro x y
    constructor
    · rintro ⟨a,b,c,_,_,_,_,h,_⟩
      exact ⟨-c, by rw [h, mul_neg]⟩
    · rintro ⟨k,h⟩
      obtain ⟨xl,xb,xc⟩ := od x
      obtain ⟨yl,yb,yc⟩ := od y
      refine ⟨0,0,-k,by simp,by simp,by simp,by simp [xl,yl],by simp [h],?_,by simp [xc,yc]⟩
      rw [xb, yb, mul_neg, ← h]
      ring
