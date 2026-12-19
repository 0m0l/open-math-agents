import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! The Coulomb potential on a pole-free line is a sum of inverse square roots of quadratics. -/

open scoped BigOperators RealInnerProductSpace

namespace OMA.MaxwellRankedLineProfile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The parameter of the orthogonal projection of a site to the line. -/
noncomputable def axial (x e a : E) : ℝ := ⟪a - x, e⟫

/-- The squared transverse distance of a site to a unit-direction line. -/
noncomputable def transverseSq (x e a : E) : ℝ :=
  ‖a - x‖ ^ 2 - axial x e a ^ 2

theorem line_dist_sq (x e a : E) (he : ‖e‖ = 1) (s : ℝ) :
    ‖x + s • e - a‖ ^ 2 = (s - axial x e a) ^ 2 + transverseSq x e a := by
  have hvec : x + s • e - a = -(a - x - s • e) := by abel
  rw [hvec, norm_neg, norm_sub_sq_real, norm_smul, he, mul_one, Real.norm_eq_abs,
    sq_abs, real_inner_smul_right]
  simp only [transverseSq, axial]
  ring

theorem transverseSq_pos (x e a : E) (he : ‖e‖ = 1)
    (ha : ∀ s : ℝ, x + s • e ≠ a) : 0 < transverseSq x e a := by
  have h : 0 < ‖x + axial x e a • e - a‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (ha _))) _
  rwa [line_dist_sq x e a he, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add] at h

variable {ι : Type*} [Fintype ι]

theorem potential_line (q : ι → ℝ) (a : ι → E) (x e : E) (he : ‖e‖ = 1) (s : ℝ) :
    (∑ j, q j / ‖x + s • e - a j‖) =
      ∑ j, q j / Real.sqrt ((s - axial x e (a j)) ^ 2 + transverseSq x e (a j)) := by
  apply Finset.sum_congr rfl
  intro j _
  rw [← line_dist_sq x e (a j) he, Real.sqrt_sq (norm_nonneg _)]

private theorem hasDerivAt_profile (q t b s : ℝ) (hb : 0 < b) :
    HasDerivAt (fun u : ℝ => q / Real.sqrt ((u - t) ^ 2 + b))
      (-q * (s - t) / (Real.sqrt ((s - t) ^ 2 + b)) ^ 3) s := by
  have hz : 0 < (s - t) ^ 2 + b := add_pos_of_nonneg_of_pos (sq_nonneg _) hb
  have hsqrt : Real.sqrt ((s - t) ^ 2 + b) ≠ 0 := (Real.sqrt_pos.2 hz).ne'
  have hp : HasDerivAt (fun u : ℝ => (u - t) ^ 2 + b) (2 * (s - t)) s := by
    simpa using (((hasDerivAt_id s).sub_const t).pow 2).add_const b
  have h := (hasDerivAt_const s q).div ((Real.hasDerivAt_sqrt hz.ne').comp s hp) hsqrt
  convert h using 1
  all_goals first
    | rfl
    | (simp only [Function.comp_apply]; field_simp [hsqrt]; ring)

/-- The derivative of the physical line potential at a point on a pole-free line. -/
theorem hasDerivAt_potential_line (q : ι → ℝ) (a : ι → E) (x e : E) (he : ‖e‖ = 1)
    (ha : ∀ (j : ι) (s : ℝ), x + s • e ≠ a j) (s : ℝ) :
    HasDerivAt (fun u : ℝ => ∑ j, q j / ‖x + u • e - a j‖)
      (∑ j, -q j * (s - axial x e (a j)) /
        (Real.sqrt ((s - axial x e (a j)) ^ 2 + transverseSq x e (a j))) ^ 3) s := by
  simp_rw [potential_line q a x e he]
  exact HasDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => hasDerivAt_profile (q j) (axial x e (a j)) (transverseSq x e (a j)) s
      (transverseSq_pos x e (a j) he (ha j)))

end OMA.MaxwellRankedLineProfile

open OMA.MaxwellRankedLineProfile in
theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1_H2_R1.H1 := by
  intro n q a x e he ha
  refine ⟨fun j => -q j, fun j => axial x e (a j), fun j => transverseSq x e (a j),
    fun j => transverseSq_pos x e (a j) he (fun s h => ha s ⟨j, h.symm⟩), ?_⟩
  intro s
  simpa only [Arxiv.«2607.27197».potential, dist_eq_norm] using
    (hasDerivAt_potential_line q a x e he (fun j t h => ha t ⟨j, h.symm⟩) s).deriv
