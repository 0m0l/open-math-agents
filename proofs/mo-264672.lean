import OMAStatements.S_mo_264672

open OMA.S_mo_264672

theorem OMA.solution : type_of% @OMA.S_mo_264672.main := by
  intro R S _ _ q a b sur ker reg₁ reg₂ d₂ d₁
  have inj : Function.Injective d₂ := by
    intro x y e
    have h : a*x = a*y := congrArg Prod.snd e
    apply sub_eq_zero.mp
    apply reg₁
    rw [mul_sub, h, sub_self]
  refine ⟨inj, ?_, ?_, sur⟩
  · rintro ⟨u,v⟩
    change a*u + b*v = 0 ↔ _
    constructor
    · intro h
      obtain ⟨t, rfl⟩ := reg₂ v (-u) (by
        rw [mul_neg, ← add_eq_zero_iff_eq_neg, add_comm]
        exact h)
      have hu : -b*t = u := by
        apply sub_eq_zero.mp
        apply reg₁
        calc
          _ = -(a*u + b*(a*t)) := by ring
          _ = 0 := by rw [h, neg_zero]
      have eq : d₂ t = (u,a*t) := Prod.ext hu rfl
      exact ⟨t, eq, fun _ e => inj (e.trans eq.symm)⟩
    · rintro ⟨t,e,_⟩
      have h : d₁ (d₂ t) = 0 := by dsimp [d₁,d₂]; ring
      rw [e] at h
      exact h
  · intro x
    rw [ker]
    exact ⟨fun ⟨u,v,e⟩ => ⟨(u,v),e.symm⟩, fun ⟨p,e⟩ => ⟨p.1,p.2,e.symm⟩⟩
