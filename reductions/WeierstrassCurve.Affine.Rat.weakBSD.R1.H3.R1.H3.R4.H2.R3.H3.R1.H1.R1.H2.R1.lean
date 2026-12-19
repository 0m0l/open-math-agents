-- Credit: @MBimrose
-- Builds on proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R1.H3.R1.H2.lean (lefttosolve main).
import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R1
import Mathlib

open scoped Classical

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R1_H2_R1

-- existence of the quadratic restriction map with kernel killed by two
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (K : Type) [Field K] [NumberField K],
    Module.finrank ℚ K = 2 →
    ∃ r : E.tateShafarevich →+ (E.baseChange K).toAffine.tateShafarevich,
      ∀ x, r x = 0 → (2 : ℕ) • x = 0

-- finiteness of the two-torsion of the Tate-Shafarevich group over Q
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R1.H2 := by
  intro hres htors E _ K _ _ hdeg hfin
  obtain ⟨r, hr⟩ := hres E K hdeg
  haveI : Finite (E.baseChange K).toAffine.tateShafarevich := hfin
  have hker : Finite r.ker := by
    haveI : Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0} := htors E
    let f : r.ker → {x : E.tateShafarevich // (2 : ℕ) • x = 0} :=
      fun x => ⟨x.1, hr x.1 x.2⟩
    have hf : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      exact congrArg (fun y => y.1) hab
    exact Finite.of_injective f hf
  have hrange : Finite r.range := inferInstance
  exact (AddMonoidHom.finite_iff_finite_ker_range r).mpr ⟨hker, hrange⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R4_H2_R3_H3_R1_H1_R1_H2_R1
