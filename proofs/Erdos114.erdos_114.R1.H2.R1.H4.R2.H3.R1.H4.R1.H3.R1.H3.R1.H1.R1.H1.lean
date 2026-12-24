import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
import Mathlib

-- Step Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H3.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H4.R1.H3.R1.H3.R1.H1.R1
-- Credit: @para1lel
/-! Phase normalization for the septic case of Zhang, arXiv:2611.12830.
Scaling the roots by a seventh root of unity rotates every inverse image.
The fifth coefficient acquires the square of the same root of unity. -/
-- Golf: new short proof with scaleRoots by a unit complex number. Notes above describe the earlier proof.

open Real renaming pi→za
open Complex renaming ofReal→zb
open Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1:=by
  intro F M d c
  obtain ⟨k,⟨k0,k1⟩,-⟩:=existsUnique_add_zsmul_mem_Ico (show 0<2*za/7 by positivity) (F.coeff 5).arg 0
  let s:=Circle.exp (k*za/7)
  refine ⟨F.scaleRoots s,(monic_scaleRoots_iff _).2 M,by simpa,by simp [c],?_,by simp [s.norm_coe],_,⟨k0,by simpa using k1.le⟩,?_⟩
  · congr! 4 with R
    have n {x:ℂ} (h:-x∈zb '' Icc (-(R^7)) (R^7)):x∈zb '' Icc (-(R^7)) (R^7):=by
      obtain ⟨y,h,e⟩:=h
      exact ⟨-y,⟨neg_le_neg h.2,neg_le.1 h.1⟩,by simp [e]⟩
    rw [←(rotation s).toIsometryEquiv.hausdorffMeasure_preimage]
    congr 1 with z
    have t:=scaleRoots_eval₂_mul (p:=F) (.id ℂ) z (s:ℂ)
    simp only [eval₂_id,d,RingHom.id_apply] at t
    have e:((s:ℂ)^7)^2=1:=by
      rw [Circle.coe_exp,←exp_nat_mul,←exp_nat_mul,exp_eq_one_iff]
      exact ⟨k,by push_cast;ring⟩
    simp only [mem_preimage,LinearIsometryEquiv.coe_toIsometryEquiv,rotation_apply,t]
    rcases sq_eq_one_iff.1 e with e|e
    · rw [e,one_mul]
    · rw [e,neg_one_mul]
      exact ⟨n,fun h=>n (by rwa [neg_neg])⟩
  · rw [coeff_scaleRoots,d,norm_mul,norm_pow,s.norm_coe,one_pow,mul_one,Circle.coe_exp]
    nth_rw 1 [←norm_mul_exp_arg_mul_I (F.coeff 5)]
    rw [←exp_nat_mul,mul_assoc,←exp_add,zsmul_eq_mul]
    push_cast
    ring_nf
