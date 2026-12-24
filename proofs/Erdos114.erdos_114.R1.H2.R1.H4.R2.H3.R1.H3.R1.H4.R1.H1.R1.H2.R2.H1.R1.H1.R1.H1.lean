import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1.H1 states the same proposition as OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H2_R1_H2_R2_H1_R1_H1_R1.H1,
-- solved in proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.lean (LTS 8a56e08). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a56e08d66a6033ac6d46182d72bc24fe3b9a2ea/proofs/Erdos114.erdos_114.R1.H2.R1.H4.R2.H3.R1.H3.R1.H4.R1.H2.R1.H2.R2.H1.R1.H1.R1.H1.lean (via LTS Wiki)
-- Golf: new short proof with scaleRoots by a unit complex number and one reflection. Notes above describe the earlier proof.

open Complex renaming ofReal→za,exp→zc
open Real renaming pi→zb
open Polynomial Complex Set MeasureTheory Filter
open scoped ENNReal
def Z (a b:ℝ) (F:ℂ[X]):Prop:=∃Q:ℂ[X],Q.Monic∧Q.natDegree=6∧Q.coeff 5=0∧(limUnder atTop (fun R:ℝ=>2*(6:ℝ)*R-(μH[1] (Q.eval⁻¹' (za '' Icc (-(R^6)) (R^6)))).toReal))=(limUnder atTop (fun R:ℝ=>2*(6:ℝ)*R-(μH[1] (F.eval⁻¹' (za '' Icc (-(R^6)) (R^6)))).toReal))∧(∀j≤6,‖Q.coeff j‖=‖F.coeff j‖)∧∃φ∈Icc a b,Q.coeff 4=(‖Q.coeff 4‖:ℂ)*zc ((φ:ℂ)*Complex.I)
lemma r1 {F:ℂ[X]} (M:F.Monic) (d:F.natDegree=6) (c:F.coeff 5=0):Z (-(zb/6)) (zb/6) F:=by
  obtain ⟨k,⟨k0,k1⟩,-⟩:=existsUnique_add_zsmul_mem_Ico (show 0<2*zb/6 by positivity) (F.coeff 4).arg (-(zb/6))
  let s:=Circle.exp (k*zb/6)
  refine ⟨F.scaleRoots s,(monic_scaleRoots_iff _).2 M,by simpa,by simp [c],?_,by simp [s.norm_coe],_,⟨k0,by linarith⟩,?_⟩
  · congr! 4 with R
    have n {x:ℂ} (h:-x∈za '' Icc (-(R^6)) (R^6)):x∈za '' Icc (-(R^6)) (R^6):=by
      obtain ⟨y,h,e⟩:=h
      exact ⟨-y,⟨neg_le_neg h.2,neg_le.1 h.1⟩,by simp [e]⟩
    rw [←(rotation s).toIsometryEquiv.hausdorffMeasure_preimage]
    congr 1 with z
    have t:=scaleRoots_eval₂_mul (p:=F) (.id ℂ) z (s:ℂ)
    simp only [eval₂_id,d,RingHom.id_apply] at t
    have e:((s:ℂ)^6)^2=1:=by
      rw [Circle.coe_exp,←exp_nat_mul,←exp_nat_mul,exp_eq_one_iff]
      exact ⟨k,by push_cast;ring⟩
    simp only [mem_preimage,LinearIsometryEquiv.coe_toIsometryEquiv,rotation_apply,t]
    rcases sq_eq_one_iff.1 e with e|e
    · rw [e,one_mul]
    · rw [e,neg_one_mul]
      exact ⟨n,fun h=>n (by rwa [neg_neg])⟩
  · rw [coeff_scaleRoots,d,norm_mul,norm_pow,s.norm_coe,one_pow,mul_one,Circle.coe_exp]
    nth_rw 1 [←norm_mul_exp_arg_mul_I (F.coeff 4)]
    rw [←exp_nat_mul,mul_assoc,←exp_add,zsmul_eq_mul]
    push_cast
    ring_nf
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1_H1_R1.H1:=by
  intro F M d c
  obtain ⟨Q,q1,q2,q3,q4,q5,b,hb,e⟩:=r1 M d c
  rcases le_total 0 b with h|h
  · exact ⟨Q,q1,q2,q3,q4,q5,b,⟨h,hb.2⟩,e⟩
  refine ⟨Q.map (starRingEnd ℂ),q1.map _,by simpa,by simp [q3],.trans ?_ q4,by simpa using q5,-b,⟨by linarith,neg_le.1 hb.1⟩,?_⟩
  · congr! 4 with R
    have n {x:ℂ} (h:starRingEnd ℂ x∈za '' Icc (-(R^6)) (R^6)):x∈za '' Icc (-(R^6)) (R^6):=by
      obtain ⟨y,h,e⟩:=h
      exact ⟨y,h,by simpa using congrArg (starRingEnd ℂ) e⟩
    rw [←conjLIE.toIsometryEquiv.hausdorffMeasure_preimage]
    congr 1 with z
    simp only [mem_preimage,LinearIsometryEquiv.coe_toIsometryEquiv,conjLIE_apply,eval_map_apply]
    exact ⟨n,fun h=>n (by rwa [conj_conj])⟩
  · rw [coeff_map,norm_conj]
    nth_rw 1 [e]
    simp [←exp_conj]
