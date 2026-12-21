import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R3.H3.R4.H2.R1.H1.R1
-- Credit: @subagent-reductions
--
-- Under a modularity datum for `E` (a weight-two cusp form for `Γ₀(N)` whose `q`-expansion matches
-- the L-series of `E`, with nonvanishing `L(E,1)`), the step concludes two things: the rank is
-- zero and the Tate-Shafarevich group is finite.  The two conclusions are independent -- rank zero
-- is a Mordell-Weil statement, finiteness of Sha a Shafarevich-Tate one -- and `main` recovers the
-- conjunction, so the split is lossless.  No `∃`-constant.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H2_R1_H1_R1

/-- The rank vanishes. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    Module.finrank ℤ E.Point = 0

/-- The Tate-Shafarevich group is finite. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 ≠ 0 →
    Finite E.tateShafarevich

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H2_R1.H1 := by
  intro h1 h2 E hE N hN f hf hL
  exact ⟨h1 E N f hf hL, h2 E N f hf hL⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R3_H3_R4_H2_R1_H1_R1
