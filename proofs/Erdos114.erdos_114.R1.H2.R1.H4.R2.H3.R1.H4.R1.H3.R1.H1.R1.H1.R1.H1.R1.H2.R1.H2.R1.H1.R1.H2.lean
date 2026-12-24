import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Golf: new short proof. Bathtub bound for the integral of 1/|z-a| over a disc, then monotone convergence.

open ENNReal renaming ofReal→za,ofReal_mul→zd,ofReal_add→zf,ofReal_toReal→zg,ofReal_sum_of_nonneg→zl,ofReal_natCast→zm,add_ne_top→zn,ofReal_le_ofReal_iff→zo,ofReal_le_ofReal→zp,toReal_nonneg→zq,inv_mul_le_iff→zr,continuous_ofReal→zs
open Metric renaming closedBall→zb,isClosed_closedBall→ze
open Real renaming pi→zc
open Complex renaming lintegral_comp_polarCoord_symm→zh,polarCoord→zi,norm_polarCoord_symm→zj
open Function renaming comp_apply→zk
open MeasureTheory Set Filter
namespace A
open Polynomial
noncomputable section
def F (q:ℂ[X]) (k:ℕ) (ψ:ℝ) (z:ℂ):ℝ:=‖q.derivative.eval z/q.eval z‖*((∑j∈Finset.range k,|Real.sin ((ψ-(q.eval z).arg+k*(q.derivative.eval z/q.eval z).arg+j*zc)/k)|)/k)
lemma i0 {T:ℝ} (T0:0<T):∫⁻z in zb (0:ℂ) T,za ‖z‖⁻¹=za (2*zc*T):=by
  rw [←lintegral_indicator ze.measurableSet,←zh]
  have e:∀p∈polarCoord.target,za p.1•(zb (0:ℂ) T).indicator (fun z=>za ‖z‖⁻¹) (zi.symm p)=(Iic T ×ˢ univ).indicator 1 p:=fun p h=>by
    have p1:0<p.1:=h.1
    by_cases a:p.1≤T
    · rw [indicator_of_mem (by simpa [abs_of_pos p1] using a),indicator_of_mem (show p∈Iic T ×ˢ univ from ⟨a,trivial⟩),zj,abs_of_pos p1,smul_eq_mul,←zd p1.le,mul_inv_cancel₀ p1.ne']
      simp
    · rw [indicator_of_notMem (by simpa [abs_of_pos p1] using a),indicator_of_notMem fun k=>a k.1,smul_zero]
  rw [setLIntegral_congr_fun polarCoord.open_target.measurableSet e,lintegral_indicator_one (measurableSet_Iic.prod .univ),Measure.restrict_apply (measurableSet_Iic.prod .univ),polarCoord_target,prod_inter_prod,univ_inter,Iic_inter_Ioi,Measure.volume_eq_prod,Measure.prod_prod,Real.volume_Ioc,Real.volume_Ioo,←zd (by linarith)]
  ring_nf
lemma iv (ξ:ℂ) {T:ℝ} (T0:0<T):∫⁻z in zb 0 T,za ‖z-ξ‖⁻¹≤za (2*zc*T):=by
  set A:=zb (0:ℂ) T
  set B:=zb ξ T
  have a:MeasurableSet A:=ze.measurableSet
  have b:MeasurableSet B:=ze.measurableSet
  have v:volume (A\B)=volume (B\A):=measure_sdiff_symm a.nullMeasurableSet b.nullMeasurableSet (by simp [A,B]) (measure_inter_lt_top_of_left_ne_top (isCompact_closedBall _ _).measure_lt_top.ne).ne
  calc _=(∫⁻z in A∩B,za ‖z-ξ‖⁻¹)+∫⁻z in A\B,za ‖z-ξ‖⁻¹:=(lintegral_inter_add_sdiff _ A b).symm
    _≤(∫⁻z in B∩A,za ‖z-ξ‖⁻¹)+∫⁻z in B\A,za ‖z-ξ‖⁻¹:=by
      rw [inter_comm]
      gcongr 1
      refine (setLIntegral_mono' (g:=fun _=>za T⁻¹) (a.diff b) fun z h=>?_).trans ?_
      · have:T<‖z-ξ‖:=by simpa [B,dist_eq_norm] using h.2
        gcongr
      · rw [setLIntegral_const,v,←setLIntegral_const]
        refine lintegral_mono_ae ((ae_restrict_iff' (b.diff a)).2 (((countable_singleton ξ).ae_notMem _).mono fun z k h=>?_))
        have:‖z-ξ‖≤T:=by simpa [B,dist_eq_norm] using h.1
        have:=norm_pos_iff.2 (sub_ne_zero.2 k)
        gcongr
    _=∫⁻z in B,za ‖z-ξ‖⁻¹:=lintegral_inter_add_sdiff _ B a
    _=_:=by
      rw [←i0 T0,←lintegral_indicator b,←lintegral_indicator a,←lintegral_add_right_eq_self _ ξ]
      congr 1 with z
      simp [indicator,A,B]
lemma ld {q:ℂ[X]} {m:ℕ} {ξ:Fin m→ℂ} (h:(List.ofFn ξ:Multiset ℂ)=q.roots) {z:ℂ} (hz:q.eval z≠0):q.derivative.eval z/q.eval z=∑j,1/(z-ξ j):=by
  rw [(IsAlgClosed.splits q).eval_derivative_div_eval_of_ne_zero hz,←h]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.sum_coe,List.sum_ofFn,zk]
theorem im' {q:ℂ[X]} (n0:q.natDegree≠0) {m:ℕ} (d:q.natDegree=m) {ξ:Fin m→ℂ} (h:(List.ofFn ξ:Multiset ℂ)=q.roots) {k:ℕ} {ψ D K:ℝ} (t:Tendsto (fun T:ℝ=>2*(q.natDegree:ℝ)*T-1/2*∫z in zb 0 T,F q k ψ z) atTop (nhds D)) (H:∀T:ℝ,2≤T→1/2*∫z in zb 0 T,(F q k ψ z-‖q.derivative.eval z/q.eval z‖*(2/zc))≤K):(za zc)⁻¹*∫⁻z:ℂ,za ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖)≤za (D+K)∧0≤D+K:=by
  have p0:=Real.pi_pos
  have A {T:ℝ} (hT:2≤T):∫⁻z in zb 0 T,za ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖)≤za (zc*(2*(q.natDegree:ℝ)*T-1/2*(∫z in zb 0 T,F q k ψ z)+K))∧0≤2*(q.natDegree:ℝ)*T-1/2*(∫z in zb 0 T,F q k ψ z)+K:=by
    have T0:0<T:=by linarith
    have e:(∫⁻z in zb 0 T,za ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖))+(∫⁻z in zb 0 T,za ‖q.derivative.eval z/q.eval z‖)≤za (2*zc*m*T):=by
      rw [←lintegral_add_left (by fun_prop)]
      calc _=∫⁻z in zb 0 T,∑j,za ‖z-ξ j‖⁻¹:=by
            refine lintegral_congr_ae (ae_restrict_of_ae ((q.rootSet_finite ℂ).countable.ae_notMem _ |>.mono fun z k=>?_))
            have:q.eval z≠0:=fun o=>k (mem_rootSet.2 ⟨fun e=>n0 (by simp [e]),by simpa using o⟩)
            dsimp only
            rw [ld h this,←zf (sub_nonneg.2 (norm_sum_le _ _)) (norm_nonneg _),sub_add_cancel,zl fun _ _=>norm_nonneg _]
            simp
        _≤∑j:Fin m,za (2*zc*T):=by
            rw [lintegral_finsetSum _ fun j _=>by fun_prop]
            exact Finset.sum_le_sum fun j _=>iv _ T0
        _=_:=by
            rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←zm,←zd (by simp)]
            ring_nf
    obtain ⟨u,v⟩:=zn.1 (ne_top_of_le_ne_top (by finiteness) e)
    have M:=q.continuous.measurable
    have M':=q.derivative.continuous.measurable
    have I:IntegrableOn (fun z=>‖q.derivative.eval z/q.eval z‖) (zb 0 T):=(lintegral_ofReal_ne_top_iff_integrable (M'.div M).norm.aestronglyMeasurable (.of_forall fun _=>norm_nonneg _)).1 v
    have J:IntegrableOn (F q k ψ) (zb 0 T):=I.mono' (by unfold F;fun_prop:Measurable (F q k ψ)).aestronglyMeasurable (.of_forall fun z=>by
      rw [F,Real.norm_of_nonneg (by positivity)]
      refine mul_le_of_le_one_right (norm_nonneg _) (div_le_one_of_le₀ ?_ (by simp))
      exact (Finset.sum_le_card_nsmul _ _ 1 fun _ _=>Real.abs_sin_le_one _).trans (by simp))
    have b:=H T hT
    rw [integral_sub J (I.mul_const _),integral_mul_const] at b
    rw [←ofReal_integral_eq_lintegral_ofReal I (.of_forall fun _=>norm_nonneg _),←zg u,←zf (by positivity) (integral_nonneg fun _=>norm_nonneg _),zo (by positivity)] at e
    rw [←zg u]
    set X:=∫z in zb 0 T,F q k ψ z
    set W:=∫z in zb 0 T,‖q.derivative.eval z/q.eval z‖
    have k:(∫⁻z in zb 0 T,za ((∑j,‖1/(z-ξ j)‖)-‖∑j,1/(z-ξ j)‖)).toReal≤zc*(2*(q.natDegree:ℝ)*T-1/2*X+K):=by
      have:zc*(1/2*(X-W*(2/zc)))=zc*X/2-W:=by field_simp
      have:=mul_le_mul_of_nonneg_left b p0.le
      rw [d]
      linarith
    exact ⟨zp k,nonneg_of_mul_nonneg_right (zq.trans k) p0⟩
  have t:=t.add_const K
  refine ⟨?_,ge_of_tendsto t ((eventually_ge_atTop 2).mono fun T h=>(A h).2)⟩
  rw [zr (by simpa) (by simp),←zd p0.le]
  exact le_of_tendsto_of_tendsto ((aecover_closedBall (x:=0) tendsto_id).lintegral_tendsto_of_countably_generated (by fun_prop)) ((zs.tendsto _).comp (t.const_mul zc)) ((eventually_ge_atTop 2).mono fun T h=>(A h).1)
end
end A
open A Polynomial
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2:=fun t m k hm hk q hq d hc ξ h u ψ K H=>im' (by omega) d h (t m k hm hk q hq d hc ξ h u ψ) fun T hT=>by simpa only [F,mul_sub] using H T hT
