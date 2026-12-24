import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Golf: scaling of the height variable, written with a scaled Lebesgue measure.

open Real renaming sin→za,cos→zb
open ENNReal renaming ofReal_ne_top→zc,ofReal→zd,ofReal_le_ofReal→ze,ofReal_mul→zf,mul_lt_mul_right→zg
open Set MeasureTheory
open scoped ENNReal
noncomputable def T (α β f g θ h:ℝ):ℝ:=g^2*za (5*θ+α)^2*za (2*θ+α+β)^2+4/27*f^3*za (5*θ+α)*za (3*θ+α)^3+2*h*f*g*za (2*θ)*za (5*θ+α)*za (2*θ+α+β)+h^2*f^2*(za (2*θ)^2-4/3*za (3*θ+α)^2)+4*h^3*g*zb (5*θ+α)*za (2*θ+α+β)+4*h^4*f*zb (2*θ)-4*h^6
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H2:=by
  intro H α _ β _ f f0
  obtain ⟨s,s0,rfl⟩:∃s,0< s∧s^2=f:=⟨√f,by positivity,Real.sq_sqrt (by linarith)⟩
  have e (θ):(∫⁻h:ℝ,if 0< T α β (s^2) 1 θ h then (1:ℝ≥0∞) else 0)=zd s*∫⁻h:ℝ,if 0< T α β 1 (s⁻¹^3) θ h then 1 else 0:=by
    have k (h):T α β (s^2) 1 θ (s*h)=s^6*T α β 1 (s⁻¹^3) θ h:=by
      unfold T
      field_simp
    conv_lhs=>rw [←Real.smul_map_volume_mul_left s0.ne',lintegral_smul_measure,(measurableEmbedding_mulLeft₀ s0.ne').lintegral_map,abs_of_pos s0]
    simp only [k,mul_pos_iff_of_pos_left (pow_pos s0 6),smul_eq_mul]
  refine ((ze (q:=s*(17623/10000)) (by nlinarith)).trans_lt ?_).trans_eq (lintegral_congr e).symm
  rw [lintegral_const_mul' _ _ zc,zf s0.le]
  exact zg (by simpa) zc (H α β (s⁻¹^3) (by positivity))
