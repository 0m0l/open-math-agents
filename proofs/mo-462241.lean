import OMAStatements.S_mo_462241
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open OMA.S_mo_462241

namespace OMA.P_mo_462241

private lemma eucNormSq_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ eucNormSq u := by
  unfold eucNormSq eucInner
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)

private lemma regNorm_pos {d : ℕ} {ε : ℝ} (hε : 0 < ε) (z : Fin d → ℝ) :
    0 < regNorm ε z := by
  apply Real.sqrt_pos.mpr
  have hz : 0 ≤ eucNormSq z := eucNormSq_nonneg z
  nlinarith

private lemma eucInner_grad {d : ℕ} (ε : ℝ) (z v : Fin d → ℝ) :
    eucInner (gradRegNorm ε z) v = eucInner z v / regNorm ε z := by
  simp only [eucInner, gradRegNorm, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma eucNormSq_add_smul {d : ℕ} (z v : Fin d → ℝ) (t : ℝ) :
    eucNormSq (fun i => z i + t * v i) =
      eucNormSq z + 2 * t * eucInner z v + t ^ 2 * eucNormSq v := by
  simp only [eucNormSq, eucInner, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma eucInner_add_smul {d : ℕ} (z v : Fin d → ℝ) (t : ℝ) :
    eucInner (fun i => z i + t * v i) v = eucInner z v + t * eucNormSq v := by
  simp only [eucNormSq, eucInner, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma hasDerivAt_quad_line {d : ℕ} (ε : ℝ) (z v : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => eucNormSq (fun i => z i + t * v i) + ε ^ 2)
      (2 * eucInner z v) 0 := by
  have hfun : (fun t : ℝ => eucNormSq (fun i => z i + t * v i) + ε ^ 2) =
      fun t : ℝ => eucNormSq z + 2 * t * eucInner z v + t ^ 2 * eucNormSq v + ε ^ 2 := by
    funext t
    rw [eucNormSq_add_smul]
  rw [hfun]
  have h1 : HasDerivAt (fun t : ℝ => 2 * t * eucInner z v) (2 * eucInner z v) 0 := by
    have h1' : HasDerivAt (fun t : ℝ => (2 * t) * eucInner z v) ((2 * 1) * eucInner z v) 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (eucInner z v)
    convert h1' using 1
    ring
  have h2 : HasDerivAt (fun t : ℝ => t ^ 2 * eucNormSq v) 0 0 := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2 * eucNormSq v) ((2 * (0 : ℝ) ^ (2 - 1)) * eucNormSq v) 0 :=
      (hasDerivAt_pow 2 0).mul_const (eucNormSq v)
    convert hp using 1
    ring
  have h4 : HasDerivAt
      (fun t : ℝ => eucNormSq z + 2 * t * eucInner z v + t ^ 2 * eucNormSq v + ε ^ 2)
      (((0 + 2 * eucInner z v) + 0) + 0) 0 :=
    (((hasDerivAt_const (0 : ℝ) (eucNormSq z)).add h1).add h2).add (hasDerivAt_const (0 : ℝ) (ε ^ 2))
  convert h4 using 1
  ring

private lemma hasDerivAt_regNorm_line {d : ℕ} {ε : ℝ} (hε : 0 < ε) (z v : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => regNorm ε (fun i => z i + t * v i))
      (eucInner (gradRegNorm ε z) v) 0 := by
  have h0 : (fun i => z i + (0 : ℝ) * v i) = z := by funext i; ring
  have hne : eucNormSq (fun i => z i + (0 : ℝ) * v i) + ε ^ 2 ≠ 0 := by
    have hz : 0 ≤ eucNormSq z := eucNormSq_nonneg z
    rw [h0]
    nlinarith
  have hsqrt : HasDerivAt (fun t : ℝ => regNorm ε (fun i => z i + t * v i))
      (2 * eucInner z v / (2 * regNorm ε (fun i => z i + (0 : ℝ) * v i))) 0 :=
    (hasDerivAt_quad_line ε z v).sqrt hne
  have hpos : regNorm ε z ≠ 0 := ne_of_gt (regNorm_pos hε z)
  rw [eucInner_grad]
  convert hsqrt using 1
  rw [h0]
  field_simp [hpos]

private lemma hasDerivAt_grad_line {d : ℕ} {ε : ℝ} (hε : 0 < ε) (z v : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => eucInner (gradRegNorm ε (fun i => z i + t * v i)) v)
      (hessRegNorm ε z v) 0 := by
  have hfun : (fun t : ℝ => eucInner (gradRegNorm ε (fun i => z i + t * v i)) v) =
      fun t : ℝ => (eucInner z v + t * eucNormSq v) / regNorm ε (fun i => z i + t * v i) := by
    funext t
    rw [eucInner_grad, eucInner_add_smul]
  rw [hfun]
  have hnum : HasDerivAt (fun t : ℝ => eucInner z v + t * eucNormSq v) (eucNormSq v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => eucInner z v + t * eucNormSq v) (0 + 1 * eucNormSq v) 0 :=
      (hasDerivAt_const (0 : ℝ) (eucInner z v)).add ((hasDerivAt_id (0 : ℝ)).mul_const (eucNormSq v))
    convert h1 using 1
    ring
  have hden := hasDerivAt_regNorm_line hε z v
  have h0 : (fun i => z i + (0 : ℝ) * v i) = z := by funext i; ring
  have hden0 : regNorm ε (fun i => z i + (0 : ℝ) * v i) ≠ 0 := by
    rw [h0]
    exact ne_of_gt (regNorm_pos hε z)
  have hdiv : HasDerivAt
      (fun t : ℝ => (eucInner z v + t * eucNormSq v) / regNorm ε (fun i => z i + t * v i))
      ((eucNormSq v * regNorm ε (fun i => z i + (0 : ℝ) * v i) -
        (eucInner z v + (0 : ℝ) * eucNormSq v) * eucInner (gradRegNorm ε z) v) /
        (regNorm ε (fun i => z i + (0 : ℝ) * v i)) ^ 2) 0 :=
    hnum.div hden hden0
  convert hdiv using 1
  rw [h0, eucInner_grad]
  have hpos : regNorm ε z ≠ 0 := ne_of_gt (regNorm_pos hε z)
  simp only [hessRegNorm]
  field_simp [hpos]
  ring

private lemma hessRegNorm_le {d : ℕ} {ε : ℝ} (hε : 0 < ε) (z v : Fin d → ℝ) :
    hessRegNorm ε z v ≤ eucNormSq v / regNorm ε z := by
  have hpos : 0 < regNorm ε z := regNorm_pos hε z
  have hpos3 : 0 < (regNorm ε z) ^ 3 := pow_pos hpos 3
  have hsq : 0 ≤ (eucInner z v) ^ 2 := sq_nonneg _
  have hle : eucNormSq v * (regNorm ε z) ^ 2 - (eucInner z v) ^ 2 ≤
      eucNormSq v * (regNorm ε z) ^ 2 := by linarith
  calc hessRegNorm ε z v
      = (eucNormSq v * (regNorm ε z) ^ 2 - (eucInner z v) ^ 2) / (regNorm ε z) ^ 3 := rfl
    _ ≤ (eucNormSq v * (regNorm ε z) ^ 2) / (regNorm ε z) ^ 3 :=
        div_le_div_of_nonneg_right hle (le_of_lt hpos3)
    _ = eucNormSq v / regNorm ε z := by
        have hne : regNorm ε z ≠ 0 := ne_of_gt hpos
        field_simp [hne]

end OMA.P_mo_462241

theorem OMA.solution : type_of% @OMA.S_mo_462241.main := by
  intro d ε hε z
  have hz_nn : 0 ≤ eucNormSq z := OMA.P_mo_462241.eucNormSq_nonneg z
  have hF_pos : 0 < regNorm ε z := OMA.P_mo_462241.regNorm_pos hε z
  have hF_ge : Real.sqrt (eucNormSq z) ≤ regNorm ε z := by
    apply Real.sqrt_le_sqrt
    nlinarith
  have hF_le : regNorm ε z ≤ Real.sqrt (eucNormSq z) + ε := by
    have hnn : 0 ≤ Real.sqrt (eucNormSq z) + ε := by
      have := Real.sqrt_nonneg (eucNormSq z)
      linarith
    rw [regNorm, Real.sqrt_le_iff]
    refine ⟨hnn, ?_⟩
    have hsq : (Real.sqrt (eucNormSq z)) ^ 2 = eucNormSq z := Real.sq_sqrt hz_nn
    have hsnn : 0 ≤ Real.sqrt (eucNormSq z) := Real.sqrt_nonneg _
    nlinarith
  refine ⟨hF_ge, hF_le, ?_, ?_⟩
  · intro v
    exact ⟨OMA.P_mo_462241.hasDerivAt_regNorm_line hε z v,
      OMA.P_mo_462241.hasDerivAt_grad_line hε z v,
      OMA.P_mo_462241.hessRegNorm_le hε z v⟩
  · intro Δb Δσ ρ hρ_nn hcond
    have hsum_le : ∑ j : Fin d, hessRegNorm ε z (Δσ j) ≤
        (∑ j : Fin d, eucNormSq (Δσ j)) / regNorm ε z := by
      rw [div_eq_mul_inv, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => by
        rw [← div_eq_mul_inv]
        exact OMA.P_mo_462241.hessRegNorm_le hε z (Δσ j)
    have hstep1 : eucInner (gradRegNorm ε z) Δb + (1 / 2 : ℝ) * ∑ j : Fin d, hessRegNorm ε z (Δσ j) ≤
        (2 * eucInner z Δb + ∑ j : Fin d, eucNormSq (Δσ j)) / (2 * regNorm ε z) := by
      rw [OMA.P_mo_462241.eucInner_grad]
      have h1 : (1 / 2 : ℝ) * ∑ j : Fin d, hessRegNorm ε z (Δσ j) ≤
          (1 / 2 : ℝ) * ((∑ j : Fin d, eucNormSq (Δσ j)) / regNorm ε z) := by linarith
      have heq : eucInner z Δb / regNorm ε z +
          (1 / 2 : ℝ) * ((∑ j : Fin d, eucNormSq (Δσ j)) / regNorm ε z) =
          (2 * eucInner z Δb + ∑ j : Fin d, eucNormSq (Δσ j)) / (2 * regNorm ε z) := by
        have hne : regNorm ε z ≠ 0 := ne_of_gt hF_pos
        field_simp [hne]
      linarith
    have hstep2 : (2 * eucInner z Δb + ∑ j : Fin d, eucNormSq (Δσ j)) / (2 * regNorm ε z) ≤
        (Real.sqrt (eucNormSq z) * ρ (Real.sqrt (eucNormSq z))) / (2 * regNorm ε z) :=
      div_le_div_of_nonneg_right hcond (by linarith)
    have hstep3 : (Real.sqrt (eucNormSq z) * ρ (Real.sqrt (eucNormSq z))) / (2 * regNorm ε z) ≤
        (1 / 2 : ℝ) * ρ (Real.sqrt (eucNormSq z)) := by
      rw [div_le_iff₀ (by linarith : 0 < 2 * regNorm ε z)]
      nlinarith
    linarith
