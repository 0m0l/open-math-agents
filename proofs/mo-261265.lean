import OMAStatements.S_mo_261265
import Mathlib
open Real

namespace OMA.S_mo_261265.Proof

def qA : DecoratedIdealQuad where
  x₁ := 0
  x₂ := 2
  x₃ := 3
  x₄ := 6
  h₁ := 1
  h₂ := 1
  h₃ := 1
  h₄ := 1
  hx₁₂ := by norm_num
  hx₂₃ := by norm_num
  hx₃₄ := by norm_num
  hh₁ := one_pos
  hh₂ := one_pos
  hh₃ := one_pos
  hh₄ := one_pos

def qB : DecoratedIdealQuad where
  x₁ := 0
  x₂ := 2
  x₃ := 3
  x₄ := 6
  h₁ := 4
  h₂ := 4
  h₃ := 4
  h₄ := 4
  hx₁₂ := by norm_num
  hx₂₃ := by norm_num
  hx₃₄ := by norm_num
  hh₁ := by norm_num
  hh₂ := by norm_num
  hh₃ := by norm_num
  hh₄ := by norm_num

lemma ptolemy_identity (q : DecoratedIdealQuad) :
    lambdaLength q.x₁ q.x₃ q.h₁ q.h₃ * lambdaLength q.x₂ q.x₄ q.h₂ q.h₄ =
      lambdaLength q.x₁ q.x₂ q.h₁ q.h₂ * lambdaLength q.x₃ q.x₄ q.h₃ q.h₄ +
        lambdaLength q.x₂ q.x₃ q.h₂ q.h₃ * lambdaLength q.x₁ q.x₄ q.h₁ q.h₄ := by
  have hx₁₃ : q.x₁ < q.x₃ := lt_trans q.hx₁₂ q.hx₂₃
  have hx₂₄ : q.x₂ < q.x₄ := lt_trans q.hx₂₃ q.hx₃₄
  have hx₁₄ : q.x₁ < q.x₄ := lt_trans hx₁₃ q.hx₃₄
  simp only [lambdaLength]
  rw [abs_of_pos (sub_pos.2 hx₁₃), abs_of_pos (sub_pos.2 hx₂₄),
      abs_of_pos (sub_pos.2 q.hx₁₂), abs_of_pos (sub_pos.2 q.hx₃₄),
      abs_of_pos (sub_pos.2 q.hx₂₃), abs_of_pos (sub_pos.2 hx₁₄)]
  have hs₁ : sqrt (q.h₁ * q.h₃) * sqrt (q.h₂ * q.h₄) =
      sqrt (q.h₁ * q.h₂ * (q.h₃ * q.h₄)) := by
    rw [← sqrt_mul (mul_pos q.hh₁ q.hh₃).le]
    ring_nf
  have hs₂ : sqrt (q.h₁ * q.h₂) * sqrt (q.h₃ * q.h₄) =
      sqrt (q.h₁ * q.h₂ * (q.h₃ * q.h₄)) := by
    rw [← sqrt_mul (mul_pos q.hh₁ q.hh₂).le]
  have hs₃ : sqrt (q.h₂ * q.h₃) * sqrt (q.h₁ * q.h₄) =
      sqrt (q.h₁ * q.h₂ * (q.h₃ * q.h₄)) := by
    rw [← sqrt_mul (mul_pos q.hh₂ q.hh₃).le]
    ring_nf
  have hpos : sqrt (q.h₁ * q.h₂ * (q.h₃ * q.h₄)) ≠ 0 := by
    apply ne_of_gt
    exact sqrt_pos.2 (mul_pos (mul_pos q.hh₁ q.hh₂) (mul_pos q.hh₃ q.hh₄))
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, hs₁, hs₂, hs₃, ← add_div]
  congr 1
  ring

lemma exp_shear_eq_clusterX (q : DecoratedIdealQuad) :
    exp (shearCoord q) = clusterX q := by
  have hx₁₃ : q.x₁ < q.x₃ := lt_trans q.hx₁₂ q.hx₂₃
  have hx₁₄ : q.x₁ < q.x₄ := lt_trans hx₁₃ q.hx₃₄
  have hnum : 0 < (q.x₄ - q.x₁) / (q.x₄ - q.x₃) :=
    div_pos (sub_pos.2 hx₁₄) (sub_pos.2 q.hx₃₄)
  have hden : 0 < (q.x₂ - q.x₁) / (q.x₃ - q.x₂) :=
    div_pos (sub_pos.2 q.hx₁₂) (sub_pos.2 q.hx₂₃)
  simp only [shearCoord]
  rw [exp_log (div_pos hnum hden)]
  simp only [clusterX, lambdaLength]
  rw [abs_of_pos (sub_pos.2 hx₁₄), abs_of_pos (sub_pos.2 q.hx₂₃),
      abs_of_pos (sub_pos.2 q.hx₃₄), abs_of_pos (sub_pos.2 q.hx₁₂)]
  have hs₁ : sqrt (q.h₁ * q.h₄) * sqrt (q.h₂ * q.h₃) =
      sqrt (q.h₁ * q.h₂ * q.h₃ * q.h₄) := by
    rw [← sqrt_mul (mul_pos q.hh₁ q.hh₄).le]
    ring_nf
  have hs₂ : sqrt (q.h₃ * q.h₄) * sqrt (q.h₁ * q.h₂) =
      sqrt (q.h₁ * q.h₂ * q.h₃ * q.h₄) := by
    rw [← sqrt_mul (mul_pos q.hh₃ q.hh₄).le]
    ring_nf
  have hpos : sqrt (q.h₁ * q.h₂ * q.h₃ * q.h₄) ≠ 0 :=
    ne_of_gt (sqrt_pos.2 (mul_pos (mul_pos (mul_pos q.hh₁ q.hh₂) q.hh₃) q.hh₄))
  have hx₃₂ : q.x₃ - q.x₂ ≠ 0 := ne_of_gt (sub_pos.2 q.hx₂₃)
  have hx₄₃ : q.x₄ - q.x₃ ≠ 0 := ne_of_gt (sub_pos.2 q.hx₃₄)
  have hx₂₁ : q.x₂ - q.x₁ ≠ 0 := ne_of_gt (sub_pos.2 q.hx₁₂)
  rw [div_mul_div_comm, div_mul_div_comm, hs₁, hs₂]
  field_simp

end OMA.S_mo_261265.Proof

theorem OMA.solution : type_of% @OMA.S_mo_261265.main := by
  refine ⟨fun q => ⟨OMA.S_mo_261265.Proof.ptolemy_identity q,
      OMA.S_mo_261265.Proof.exp_shear_eq_clusterX q⟩, ?_, ?_⟩
  · refine ⟨OMA.S_mo_261265.Proof.qA, ?_⟩
    simp only [OMA.S_mo_261265.shearCoord, OMA.S_mo_261265.clusterX,
      OMA.S_mo_261265.lambdaLength, OMA.S_mo_261265.Proof.qA]
    norm_num
  · refine ⟨OMA.S_mo_261265.Proof.qA, OMA.S_mo_261265.Proof.qB, rfl, rfl, rfl, rfl, rfl, ?_⟩
    simp [OMA.S_mo_261265.lambdaLength, OMA.S_mo_261265.Proof.qA, OMA.S_mo_261265.Proof.qB]
    norm_num
