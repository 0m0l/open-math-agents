import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2_H1_R1

open Polynomial IntermediateField WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

def H1 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 1 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
      (w : AlgebraicClosure ℚ), w^2 = algebraMap ℚ (AlgebraicClosure ℚ) E.Δ →
    ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L],
      L = K ⊔ ℚ⟮w⟯ →
      ∀ r s t : L, (E.baseChange L).twoTorsionPolynomial.roots = {r,s,t} →
        let W : WeierstrassCurve.Affine L := ⟨0,2*r-s-t,0,(s-r)*(t-r),0⟩
        {y : W.tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • y = 0}.Finite

def H2 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    Module.finrank ℚ K = 3 →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
      (w : AlgebraicClosure ℚ), w^2 = algebraMap ℚ (AlgebraicClosure ℚ) E.Δ →
    ∀ (L : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField L],
      L = K ⊔ ℚ⟮w⟯ →
      ∀ r s t : L, (E.baseChange L).twoTorsionPolynomial.roots = {r,s,t} →
        let W : WeierstrassCurve.Affine L := ⟨0,2*r-s-t,0,(s-r)*(t-r),0⟩
        {y : W.tateShafarevich | ∃ n : ℕ, (2^n : ℕ) • y = 0}.Finite

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2.H1 := by
  intro h1 h2 K _ hdeg E _ w hw L _ hL r s t hroots
  rcases hdeg with h1d | h3d
  · exact h1 K h1d E w hw L hL r s t hroots
  · exact h2 K h3d E w hw L hL r s t hroots

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H1_R2_H1_R1
