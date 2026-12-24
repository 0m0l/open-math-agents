import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R1

-- Reduction …weakBSD.R1.H3.R1.H3.R4.H2.R1.H3.R1.H2.R1.H1.R1 of step …H2.R1.H1
-- Credit: @subagent-reductions
--
-- Two finiteness statements about an elliptic curve over `ℚ`: the Mordell-Weil group is a finite
-- `ℤ`-module (a rank statement), and the `2`-torsion of the kernel of `2` on the
-- Tate-Shafarevich group is finite (a Sha statement).  The two are independent -- one is about
-- `E(ℚ)`, the other about `Sha(E)` -- and `main` recovers the conjunction, so the split is
-- lossless.  No `∃`-constant.

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R1_H1_R1

/-- The Mordell-Weil group is finitely generated. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

/-- The two-torsion of the kernel of multiplication by `2` on Sha is finite. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite ((nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 E
  exact ⟨h1 E, h2 E⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R1_H3_R1_H2_R1_H1_R1
