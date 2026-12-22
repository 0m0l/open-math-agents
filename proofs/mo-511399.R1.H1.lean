import OMAReductions.R_mo_511399_R1

/-!
Vieta's identities produce an integral square root that is linear in each
middle abscissa. The other three square roots factor over the integers.
Source: https://mathoverflow.net/questions/511399 (Sadowski's family).
Formalization: @manolosake.
-/

private theorem middle_square (t x y : ℕ) (hs : x+y=21*t+13)
    (hp : x*y=36*t^2+33*t+4) :
    IsSquare ((x+1)*((12*t+7)*x+1)*((12*t^2+19*t+8)*x+1)) := by
  apply Int.isSquare_natCast_iff.mp
  zify at hs hp
  let T : ℤ := t
  let X : ℤ := x
  have hq : X^2-(21*T+13)*X+(36*T^2+33*T+4)=0 := by
    dsimp [X,T]
    linear_combination (x:ℤ)*hs-hp
  refine ⟨(60*T^2+83*T+29)*X-(144*T^3+240*T^2+115*T+13), ?_⟩
  push_cast
  change (X+1)*((12*T+7)*X+1)*((12*T^2+19*T+8)*X+1) = _
  linear_combination ((144*T^3+312*T^2+229*T+56)*X-
    (576*T^4+1392*T^3+1180*T^2+401*T+42))*hq

theorem OMA.solution : OMA.R_mo_511399_R1.H1 := by
  intro t u v hs hp x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  rcases hx with hx | hx | hx | hx | hx <;> subst x
  · exact ⟨(t+1)*(3*t+1)*(4*t+1), by ring⟩
  · exact middle_square t u v hs hp
  · exact ⟨4*(2*t+1)*(3*t+1)*(4*t+3), by ring⟩
  · exact middle_square t v u (by simpa [add_comm] using hs)
      (by simpa [mul_comm] using hp)
  · exact ⟨(t+1)*(3*t+1)*(4*t+1)*(48*t^2+52*t+11)*(48*t^2+76*t+29)*(48*t^2+76*t+31),
      by ring⟩
