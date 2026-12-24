import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- ===== EHP.RealSlices =====
-- Golf: new short proof. Scaling of both integrals with one change of variables.

open ENNReal renaming ofReal→za,ofReal_mul→zb,ofReal_ne_top→zc,ofReal_one→zh
open Complex renaming exp→zd,norm_real→ze,ofReal_mul→zg,real_smul→zi,finrank_real_complex→zj,ofReal_inv→zk,ofReal_pow→zl,im_ofReal_mul→zm
open Real renaming norm_of_nonneg→zf
open MeasureTheory Set Polynomial
open scoped ENNReal
lemma sl {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [MeasureSpace V] [BorelSpace V] [(volume:Measure V).IsAddHaarMeasure] (f:V→ℝ≥0∞) {r:ℝ} (r0:0< r):∫⁻z,f z=za (r^Module.finrank ℝ V)*∫⁻z,f (r•z):=by
  have H:=(Homeomorph.smulOfNeZero r r0.ne').toMeasurableEquiv.measurableEmbedding.lintegral_map (μ:=(volume:Measure V)) f
  change ∫⁻z,f z∂Measure.map (r•·) volume=∫⁻z,f (r•z) at H
  rw [←H,Measure.map_addHaar_smul volume r0.ne',lintegral_smul_measure,smul_eq_mul,←mul_assoc,←zb (by positivity),abs_of_pos (by positivity),mul_inv_cancel₀ (by positivity),zh,one_mul]
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1:=by
  intro m k a b _ _ H G M d c ξ e R R0 h ψ
  subst d
  rcases R0.eq_or_lt with t|R1
  · subst t
    simp [show ξ=0 from funext fun i=>norm_le_zero_iff.1 (h i)]
  have R2:(R:ℂ)≠0:=by exact_mod_cast R1.ne'
  have:=mul_le_mul_right (H (G.scaleRoots (R:ℂ)⁻¹) ((monic_scaleRoots_iff _).2 M) (natDegree_scaleRoots _ _) (by rw [coeff_scaleRoots,c,zero_mul]) (fun i=>(R:ℂ)⁻¹*ξ i) (by rw [roots_scaleRoots _ (by simpa using R2),←e];simp [List.map_ofFn];rfl) (fun i=>by
    rw [norm_mul,norm_inv,ze,zf R0]
    exact inv_mul_le_one_of_le₀ (h i) R0) ψ) (za R)
  dsimp only at *
  convert this using 1
  · rw [mul_left_comm (za R),mul_left_comm (za R)]
    congr 2
    have k (z:ℂ) (j):1/(R•z-ξ j)=(R:ℂ)⁻¹*(1/(z-(R:ℂ)⁻¹*ξ j)):=by
      rw [zi,one_div,one_div,←mul_inv,mul_sub,mul_inv_cancel_left₀ R2]
    rw [sl _ R1,zj,←lintegral_const_mul' _ _ zc,←lintegral_const_mul' _ _ zc]
    congr with z
    simp only [k,←Finset.mul_sum,norm_mul,←mul_sub]
    rw [←zb (by positivity),←zb R0,norm_inv,ze,zf R0]
    congr 1
    field_simp
  · rw [mul_add,zb R0,mul_left_comm _ 2⁻¹,←lintegral_const_mul' _ _ zc]
    congr! 5 with θ
    rw [sl _ R1,Module.finrank_self,pow_one]
    congr! 4 with x
    refine congrArg _ ((encard_preimage_of_bijective (mulLeft_bijective₀ R R1.ne') _).symm.trans (congrArg _ (ext fun y=>?_)))
    have t:=scaleRoots_eval₂_mul (p:=G) (.id ℂ) (zd (θ*Complex.I)*((R*y:ℝ)+(R*x:ℝ)*Complex.I)) (R:ℂ)⁻¹
    simp only [eval₂_id,RingHom.id_apply,zg] at t
    rw [show (R:ℂ)⁻¹*(zd (θ*Complex.I)*(R*y+R*x*Complex.I))=zd (θ*Complex.I)*(y+x*Complex.I) by field_simp] at t
    simp only [mem_preimage,mem_ofPred_eq,smul_eq_mul,zg]
    rw [t,mul_left_comm,←zk,←zl,zm,mul_eq_zero,or_iff_right (by positivity)]
