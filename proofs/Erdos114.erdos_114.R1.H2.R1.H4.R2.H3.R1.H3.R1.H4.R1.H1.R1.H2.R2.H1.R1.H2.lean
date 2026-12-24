import OMAReductions.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1
import Mathlib

/-! Crofton area estimate for disjoint nonsplit angular rectangles. -/
-- ===== EHP.Definitions =====
/-!
# The geometric statement of the EHP conjecture

Length is one-dimensional Hausdorff measure in the ordinary Euclidean
metric on `ℂ`. It is kept in `ℝ≥0∞`, so infinite length is never silently
converted to zero. The finiteness obligation is recorded explicitly.
-/
-- Short argument: slot sums bound the integral, and the count is measurable via projections of compact sets.

open Finset MeasureTheory
namespace A
lemma li {F:ℝ→ENNReal} {c:ℕ→ENNReal} {w:ℝ} (hw:0≤w) (n:ℕ) (h:∀j<n,∀x∈Set.Ioo (j*w) ((j+1:ℕ)*w),c j≤F x):(∑ j∈range n,c j)*ENNReal.ofReal w≤∫⁻x in Set.Ioc 0 (n*w),F x:=by
  induction n with
  | zero=>simp
  | succ n i=>
    have l:n*w≤(n+1:ℕ)*w:=by gcongr;simp
    rw [←Set.Ioc_union_Ioc_eq_Ioc (by positivity) l,lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl),sum_range_succ,add_mul]
    refine add_le_add (i fun j k=>h j (by omega)) ?_
    rw [←setLIntegral_congr Ioo_ae_eq_Ioc]
    refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioo (h n (by omega)))
    rw [setLIntegral_const,Real.volume_Ioo,show (n+1:ℕ)*w-n*w=w by push_cast;ring]
lemma mz {f g:ℂ→ℝ} (hf:Continuous f) (hg:Continuous g) (k:ℕ):MeasurableSet {h:ℝ|((k+1:ℕ):ℕ∞)≤{z|f z=0∧g z=h}.encard}:=by
  have e:{h:ℝ|((k+1:ℕ):ℕ∞)≤{z|f z=0∧g z=h}.encard}=⋃n:ℕ,(fun x:Fin (k+1)→ℂ=>g (x 0)) '' (Metric.closedBall 0 n∩{x|(∀i,f (x i)=0∧g (x i)=g (x 0))∧∀i j,i≠j→1/((n:ℝ)+1)≤dist (x i) (x j)}):=by
    ext h
    rw [Set.mem_iUnion]
    constructor
    · intro l
      obtain ⟨t,s,c⟩:=Set.exists_subset_encard_eq l
      obtain ⟨m,x,X,rfl⟩:=(Set.finite_of_encard_eq_coe c).fin_param
      rw [←Set.image_univ,X.injOn.encard_image,Set.encard_univ,ENat.card_eq_coe_fintype_card,Fintype.card_fin,Nat.cast_inj] at c
      subst c
      have s i:=s ⟨i,rfl⟩
      have:∀ᶠn:ℕ in Filter.atTop,∀i j,i≠j→1/((n:ℝ)+1)≤dist (x i) (x j):=Filter.eventually_all.2 fun i=>Filter.eventually_all.2 fun j=>by
        by_cases o:i=j
        · simp [o]
        · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const (dist_pos.2 (X.ne o))] with n p _ using p
      obtain ⟨n,p,q⟩:=(this.and (tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖)).exists
      exact ⟨n,x,⟨by simpa using q,fun i=>⟨(s i).1,(s i).2.trans (s 0).2.symm⟩,p⟩,(s 0).2⟩
    · rintro ⟨n,x,⟨-,a,b⟩,rfl⟩
      have X:Function.Injective x:=fun i j e=>by
        by_contra o
        have:=b i j o
        rw [e,dist_self] at this
        linarith [Nat.one_div_pos_of_nat (α:=ℝ) (n:=n)]
      refine le_of_eq_of_le ?_ (Set.encard_le_encard (Set.range_subset_iff.2 a))
      rw [←Set.image_univ,X.injOn.encard_image,Set.encard_univ,ENat.card_eq_coe_fintype_card,Fintype.card_fin]
  rw [e]
  refine .iUnion fun n=>IsCompact.measurableSet (.image (.inter_right (isCompact_closedBall _ _) ?_) (by fun_prop))
  simp only [Set.ofPred_and,Set.ofPred_forall]
  exact .inter (isClosed_iInter fun i=>.inter (isClosed_eq (by fun_prop) continuous_const) (isClosed_eq (by fun_prop) (by fun_prop))) (isClosed_iInter fun i=>isClosed_iInter fun j=>isClosed_iInter fun _=>isClosed_le (by fun_prop) (by fun_prop))
lemma fn {Q:Polynomial ℂ} {m:ℕ→ℕ} (H:30457≤∑ i∈range 512,m i) (k:∀i:ℕ,i<512→∀θ∈Set.Ioo ((i:ℝ)*(Real.pi/512)) (((i+1:ℕ):ℝ)*(Real.pi/512)),∃c:ℕ→ℕ,m i≤∑ j∈range 128,c j∧∀j:ℕ,j<128→∀h∈Set.Ioo ((j:ℝ)*(1/256)) (((j+1:ℕ):ℝ)*(1/256)),(c j:ENNReal)≤(if ({z:ℂ|(Q.eval z).im=0∧(Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard:ENNReal)≤4 then 1 else 0)+(if ({z:ℂ|(Q.eval z).im=0∧(Complex.exp (-(θ:ℂ)*Complex.I)*z).im= -h}.encard:ENNReal)≤4 then 1 else 0)):ENNReal.ofReal (Real.pi/512*(30457/256))≤∫⁻θ in Set.Icc 0 Real.pi,∫⁻h:ℝ,if ({z:ℂ|(Q.eval z).im=0∧(Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard:ENNReal)≤4 then (1:ENNReal) else 0:=by
  have p:=Real.pi_pos
  have a:=li (F:=fun θ=>∫⁻h:ℝ,if ({z:ℂ|(Q.eval z).im=0∧(Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard:ENNReal)≤4 then (1:ENNReal) else 0) (w:=Real.pi/512) (by positivity) 512 (c:=fun i=>(m i:ENNReal)*ENNReal.ofReal (1/256)) fun i l θ t=>by
    obtain ⟨c,x,y⟩:=k i l θ t
    refine (mul_le_mul_left (Nat.cast_le.2 x) _).trans ?_
    rw [Nat.cast_sum]
    refine (li (by norm_num) 128 y).trans ?_
    set g:ℝ→ENNReal:=fun h=>if ({z:ℂ|(Q.eval z).im=0∧(Complex.exp (-(θ:ℂ)*Complex.I)*z).im=h}.encard:ENNReal)≤4 then 1 else 0
    have G:Measurable g:=by
      refine .ite ?_ measurable_const measurable_const
      convert (mz (f:=fun z=>(Q.eval z).im) (g:=fun z=>(Complex.exp (-(θ:ℂ)*Complex.I)*z).im) (by fun_prop) (by fun_prop) 4).compl using 1
      ext h
      simp only [Set.mem_compl_iff,Set.mem_ofPred_eq,not_le]
      rw [show ((4+1:ℕ):ℕ∞)=4+1 by norm_num,ENat.lt_add_one_iff (by simp)]
      exact_mod_cast Iff.rfl
    have e:=(Measure.measurePreserving_neg (volume:Measure ℝ)).setLIntegral_comp_preimage (s:=Set.Ico (-((128:ℕ)*(1/256):ℝ)) 0) measurableSet_Ico G
    rw [Set.neg_preimage,Set.neg_Ico,neg_neg,neg_zero] at e
    rw [lintegral_add_left G,e,←lintegral_union measurableSet_Ico (Set.disjoint_left.2 fun x a b=>a.1.not_gt b.2)]
    exact setLIntegral_le_lintegral _ _
  rw [show ((512:ℕ):ℝ)*(Real.pi/512)=Real.pi by push_cast;ring] at a
  refine le_trans ?_ (a.trans (lintegral_mono_set Set.Ioc_subset_Icc_self))
  rw [←sum_mul,←Nat.cast_sum]
  generalize ∑ i∈range 512,m i=M at *
  rw [←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul M.cast_nonneg,←ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have H:(30457:ℝ)≤M:=by exact_mod_cast H
  rw [show Real.pi/512*(30457/256)=30457*(1/256)*(Real.pi/512) by ring]
  gcongr
end A
theorem OMA.solution:OMA.R_Erdos114_erdos_114_R1_H2_R1_H4_R2_H3_R1_H3_R1_H4_R1_H1_R1_H2_R2_H1_R1.H2:=fun _ _ _ _ _ H k=>A.fn H k
