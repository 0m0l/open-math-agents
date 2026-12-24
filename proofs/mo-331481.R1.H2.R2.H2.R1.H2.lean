import OMAReductions.R_mo_331481_R1_H2_R2_H2_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_mo_331481_R1_H2_R2_H2_R1.H2 := by
  intro A _ B _ π n onto div
  let N := (n • AddMonoidHom.id B).range
  let f := (QuotientAddGroup.mk' N).comp π
  have surj : Function.Surjective f := (QuotientAddGroup.mk'_surjective N).comp onto
  have ker : f.ker = (n • AddMonoidHom.id A).range := by
    ext x
    change (π x : B ⧸ N) = 0 ↔ ∃ y : A, n • y = x
    rw [QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨b,hb⟩
      change n • b = π x at hb
      obtain ⟨a,rfl⟩ := onto b
      obtain ⟨z,_,hz⟩ := div (x - n • a) (by rw [map_sub, map_nsmul, hb, sub_self])
      exact ⟨z+a, by
        have h : n • (z+a) = n • z + n • a := (n • AddMonoidHom.id A).map_add z a
        rw [h,hz,sub_add_cancel]⟩
    · rintro ⟨y,rfl⟩
      exact ⟨π y,(map_nsmul π n y).symm⟩
  rw [← ker]
  exact Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f surj).toEquiv
