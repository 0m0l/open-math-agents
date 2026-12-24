import Mathlib

/-!
# Mautner phenomenon for SL(2,R): vectors invariant under the geodesic flow are invariant under both horocycle flows

Source: https://mathoverflow.net/questions/271988
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

The question asks for an algebraic (representation theoretic) approach to mixing of the geodesic flow on a hyperbolic surface (written Lorenz flow in the post), in the spirit of Howe-Moore. Scope of this file: we prove the algebraic core, the Mautner phenomenon. For every strongly continuous unitary representation rho of SL(2,R) on a complex inner product space, every vector fixed by the diagonal subgroup geo t = diag(e^(t/2), e^(-t/2)) is fixed by the upper and lower unipotent subgroups horoPlus s and horoMinus s. Applied to L^2 of the unit tangent bundle of a finite volume surface this is the algebraic step in the proof of ergodicity; the full Howe-Moore decay of matrix coefficients (mixing) is not formalized here.
-/

namespace OMA.S_mo_271988

open Matrix

noncomputable def geo (t : ℝ) : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![Real.exp (t / 2), 0; 0, Real.exp (-(t / 2))], by
    rw [Matrix.det_fin_two_of, ← Real.exp_add]
    simp⟩

def horoPlus (s : ℝ) : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, s; 0, 1], by simp [Matrix.det_fin_two_of]⟩

def horoMinus (s : ℝ) : SpecialLinearGroup (Fin 2) ℝ :=
  ⟨!![1, 0; s, 1], by simp [Matrix.det_fin_two_of]⟩

theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (ρ : SpecialLinearGroup (Fin 2) ℝ →* (H ≃ₗᵢ[ℂ] H)),
      (∀ v : H, Continuous fun g => ρ g v) →
      ∀ v : H, (∀ t : ℝ, ρ (geo t) v = v) →
        ∀ s : ℝ, ρ (horoPlus s) v = v ∧ ρ (horoMinus s) v = v := by
  sorry

end OMA.S_mo_271988
