import OMAReductions.R_oeis_a301891_R1_H2_R1

-- Credit: @pankajarm
-- Shorter proof by KoaOkano.
private theorem decodePair (a u : ℤ)
    (h : 0 ≤ a+3*u ∧ u ≤ 3*a ∧ 10 ∣ 3*a-u) :
    ∃ x y : ℕ, a = (x:ℤ)+3*y ∧ u = 3*(x:ℤ)-y := by
  obtain ⟨h₁,h₂,y,hy⟩ := h
  exact ⟨(a-3*y).toNat,y.toNat,by omega,by omega⟩

theorem OMA.solution : OMA.R_oeis_a301891_R1_H2_R1.H1 := by
  intro n k
  constructor
  · rintro ⟨x,y,z,w,hn,hk⟩
    zify at hn hk
    refine ⟨(x:ℤ)+3*y,(z:ℤ)+3*w,3*(x:ℤ)-y,3*(z:ℤ)-w,by linarith,
      ⟨by omega,by omega,⟨y,by ring⟩⟩,⟨by omega,by omega,⟨w,by ring⟩⟩,?_⟩
    linear_combination -10 * hn
  · rintro ⟨a,b,u,v,he,ha,hb,hq⟩
    obtain ⟨x,y,rfl,rfl⟩ := decodePair a u ha
    obtain ⟨z,w,rfl,rfl⟩ := decodePair b v hb
    refine ⟨x,y,z,w,?_,?_⟩
    · zify
      linarith
    · zify
      linarith
