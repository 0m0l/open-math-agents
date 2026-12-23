import OMAReductions.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
-- Copyright 2025 The Formal Conjectures Authors.
-- SPDX-License-Identifier: Apache-2.0
namespace OAI.RVM
noncomputable section
open Set Filter Metric MeasureTheory ODE
open scoped ENNReal Topology ContDiff NNReal RealInnerProductSpace Pointwise
lemma ite_eq_left {α:Sort*} {P:Prop} [Decidable P] (h:P) {a b:α}:(if P then a else b)=a:=if_pos h
lemma ite_eq_right {α:Sort*} {P:Prop} [Decidable P] (h:¬P) {a b:α}:(if P then a else b)=b:=if_neg h
lemma dite_eq_left {α:Sort*} {P:Prop} [Decidable P] (h:P) {a:P → α} {b:¬P → α}:(if hp:P then a hp else b hp)=a h:=dif_pos h
lemma dite_eq_right {α:Sort*} {P:Prop} [Decidable P] (h:¬P) {a:P → α} {b:¬P → α}:(if hp:P then a hp else b hp)=b h:=dif_neg h
abbrev Vec:=EuclideanSpace ℝ (Fin 3)
abbrev Phase:=Vec × Vec
abbrev Particle:=ℝ × Phase → ℝ
abbrev Field:=ℝ × Vec → Vec
def q (v:Vec):ℝ:=Real.sqrt (1+‖v‖ ^ 2)
def velocity (v:Vec):Vec:=(q v)⁻¹ • v
def basis (i:Fin 3):Vec:=WithLp.toLp 2 (Pi.single i (1:ℝ))
def dot (a b:Vec):ℝ:=∑ i:Fin 3,a i*b i
def cross (a b:Vec):Vec:=WithLp.toLp 2
 ![a 1*b 2 - a 2*b 1,a 2*b 0 - a 0*b 2,
  a 0*b 1 - a 1*b 0]
def spatialPartial (g:Vec → ℝ) (x:Vec) (i:Fin 3):ℝ :=
 fderiv ℝ g x (basis i)
def divergence (F:Vec → Vec) (x:Vec):ℝ :=
 ∑ i:Fin 3,spatialPartial (fun y=>F y i) x i
structure Datum where
 f₀:Phase → ℝ
 E_cap:ℝ
def Admissible (d:Datum):Prop :=
 ContDiff ℝ ∞ d.f₀ ∧ HasCompactSupport d.f₀ ∧ (∀ z,0 ≤ d.f₀ z) ∧ 0 ≤ d.E_cap
structure Solution where
 f:Particle
 E:Field
 B:Field
 E_cap:ℝ
lemma density_second_moment {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {N : α → ℝ≥0∞} {D M V:ℝ≥0∞}
    (hN:AEMeasurable N μ) (hD:∀ᵐ z ∂μ,N z≤D) (hM:(∫⁻ z,N z ∂μ)≤M) (hV : μ univ≤V):(∫⁻ z,(N z)^2 ∂μ)≤ min (D^2*V) (D*M):=by
  apply le_min
  · calc
      _ ≤ ∫⁻ _z,D^2 ∂μ:=lintegral_mono_ae (hD.mono (fun z hz=>pow_le_pow_left₀ (zero_le:(0:ℝ≥0∞)≤N z) hz 2))
      _ = D^2*μ univ:=lintegral_const _
      _ ≤ _:=mul_le_mul' le_rfl hV
  · calc
      _ ≤ ∫⁻ z,D*N z ∂μ:=lintegral_mono_ae (hD.mono (fun z hz=>by
        rw [pow_two]; exact mul_le_mul' hz le_rfl))
      _ = D * ∫⁻ z,N z ∂μ:=lintegral_const_mul'' _ hN
      _ ≤ _:=mul_le_mul' le_rfl hM
lemma lintegral_product_bound_two {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {F N : α → ℝ≥0∞} (hF:AEMeasurable F μ) (hN:AEMeasurable N μ)
    {G D M V:ℝ≥0∞} (hG:(∫⁻ z,F z^2 ∂μ)≤G)
    (hD:∀ᵐ z ∂μ,N z≤D) (hM:(∫⁻ z,N z ∂μ)≤M) (hV : μ univ≤V):(∫⁻ z,F z*N z ∂μ) ≤ G^(1/2:ℝ)*(min (D^2*V) (D*M))^(1/2:ℝ):=by
  have hh:=ENNReal.lintegral_mul_le_Lp_mul_Lq μ (Real.HolderConjugate.two_two) hF hN
  norm_num only [Pi.mul_apply,ENNReal.rpow_two] at hh
  exact hh.trans (mul_le_mul' (ENNReal.rpow_le_rpow hG (by norm_num))
    (ENNReal.rpow_le_rpow (density_second_moment μ hN hD hM hV) (by norm_num)))
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
lemma taylor_bound_lipschitz_derivative {f:E → E} {s:Set E} {L:ℝ≥0} (hs:Convex ℝ s) (hf:∀ x ∈ s,DifferentiableAt ℝ f x) (hL:LipschitzOnWith L (fderiv ℝ f) s) {x y:E} (hx:x ∈ s) (hy:y ∈ s):‖f y-f x-fderiv ℝ f x (y-x)‖ ≤ L*‖y-x‖^2:=by
 have hsub:segment ℝ x y ⊆ s:=hs.segment_subset hx hy
 have hseg (z:E) (hz:z ∈ segment ℝ x y):‖z-x‖ ≤ ‖y-x‖:=by
  simpa only [Metric.mem_closedBall,dist_eq_norm] using ((convex_closedBall x ‖y-x‖).segment_subset (by simp:x ∈ Metric.closedBall x ‖y-x‖)
   (by simp [dist_eq_norm]:y ∈ Metric.closedBall x ‖y-x‖)) hz
 have h:=(convex_segment x y).norm_image_sub_le_of_norm_fderiv_le'
  (fun z hz=>hf z (hsub hz))
  (fun z hz=>(hL.norm_sub_le (hsub hz) hx).trans
   (mul_le_mul_of_nonneg_left (hseg z hz) L.2))
  (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)
 simpa [pow_two,mul_assoc] using h
lemma variational_remainder_bound {f:ℝ → E → E} {x y:ℝ → E} {A D:ℝ → E →L[ℝ] E} {a b K ε:ℝ} {v:E} (hx:ContinuousOn x (Icc a b)) (hy:ContinuousOn y (Icc a b)) (hA:ContinuousOn A (Icc a b)) (hxd:∀ t ∈ Ico a b,HasDerivWithinAt x (f t (x t)) (Ici t) t) (hyd:∀ t ∈ Ico a b,HasDerivWithinAt y (f t (y t)) (Ici t) t) (hAd:∀ t ∈ Ico a b,HasDerivWithinAt A ((D t).comp (A t)) (Ici t) t) (hinit:y a-x a=A a v) (hK:∀ t ∈ Ico a b,‖D t‖ ≤ K) (hε:∀ t ∈ Ico a b,‖f t (y t)-f t (x t)-D t (y t-x t)‖ ≤ ε):∀ t ∈ Icc a b,‖y t-x t-A t v‖ ≤ gronwallBound 0 K ε (t-a):=by
  have hd:∀ t ∈ Ico a b,HasDerivWithinAt
      (fun s=>y s-x s-A s v)
      (f t (y t)-f t (x t)-D t (A t v)) (Ici t) t:=by
    intro t ht
    convert! ((hyd t ht).sub (hxd t ht)).sub ((hAd t ht).clm_apply (hasDerivWithinAt_const t (Ici t) v)) using 1; simp
  apply norm_le_gronwallBound_of_norm_deriv_right_le (δ:=0)
    ((hy.sub hx).sub (hA.clm_apply continuousOn_const)) hd
  · change ‖y a-x a-A a v‖ ≤ 0
    rw [hinit,sub_self,norm_zero]
  · intro t ht
    have heq:f t (y t)-f t (x t)-D t (A t v) =
        D t (y t-x t-A t v)+(f t (y t)-f t (x t)-D t (y t-x t)):=by
      simp only [map_sub]
      abel
    rw [heq]
    calc
      _ ≤ ‖D t (y t-x t-A t v)‖+‖f t (y t)-f t (x t)-D t (y t-x t)‖:=norm_add_le _ _
      _ ≤ K*‖y t-x t-A t v‖+ε:=add_le_add
        (((D t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hK t ht) (norm_nonneg _)))
        (hε t ht)
lemma hasFDerivAt_of_quadratic_bound {g:E → E} {x:E} {A:E →L[ℝ] E} {C:ℝ} (_hC:0 ≤ C) (h:∀ᶠ y in 𝓝 x,‖g y-g x-A (y-x)‖ ≤ C*‖y-x‖^2):HasFDerivAt g A x:=by
  rw [hasFDerivAt_iff_tendsto]
  apply squeeze_zero' (g:=fun y=>C*‖y-x‖) (Eventually.of_forall (fun y=>mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
    (norm_nonneg _))) ?_ ?_
  · filter_upwards [h] with y hy
    calc
      ‖y-x‖⁻¹*‖g y-g x-A (y-x)‖ ≤ ‖y-x‖⁻¹*(C*‖y-x‖^2) :=
        mul_le_mul_of_nonneg_left hy (inv_nonneg.mpr (norm_nonneg _))
      _ ≤ C*‖y-x‖:=by
        by_cases heq:y=x
        · simp [heq]
        · have hh:‖y-x‖ ≠ 0:=norm_ne_zero_iff.mpr (sub_ne_zero.mpr heq)
          exact le_of_eq (by field_simp)
  · have ht:Tendsto (fun y:E=>C*‖y-x‖) (𝓝 x) (𝓝 (C*‖x-x‖)):=by
      exact (continuous_const.mul (continuous_id.sub continuous_const).norm).tendsto x
    simpa using ht
end
lemma picard_flow_with_range {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f:ℝ → E → E} {tmin tmax:ℝ} {t₀:Icc tmin tmax} {x₀:E} {a r L K:ℝ≥0} (hf:IsPicardLindelof f t₀ x₀ a r L K):∃ α:E → ℝ → E,(∀ x ∈ closedBall x₀ r,α x t₀=x ∧ (∀ t ∈ Icc tmin tmax,HasDerivWithinAt (α x) (f t (α x t)) (Icc tmin tmax) t) ∧ ∀ t,α x t ∈ closedBall x₀ a) ∧ ∃ L':ℝ≥0,∀ t ∈ Icc tmin tmax,LipschitzOnWith L' (α · t) (closedBall x₀ r):=by
  classical
  have (x) (hx:x ∈ closedBall x₀ r):=FunSpace.exists_isFixedPt_next hf hx
  choose α hα using this
  set α':=fun (x:E) ↦ if hx:x ∈ closedBall x₀ r then
    α x hx |>.compProj else 0 with hα'
  refine ⟨α',fun x hx ↦ ⟨?_,fun t ht ↦ ?_,fun t=>?_⟩,?_⟩
  · rw [hα']
    beta_reduce
    rw [dite_eq_left hx,FunSpace.compProj_val,← hα,FunSpace.next_apply₀]
  · rw [hα']
    beta_reduce
    rw [dite_eq_left hx,FunSpace.compProj_apply]
    apply hasDerivWithinAt_picard_Icc t₀.2 hf.continuousOn_uncurry
      (α x hx |>.continuous_compProj.continuousOn)
      (fun _ ht' ↦ α x hx |>.compProj_mem_closedBall hf.mul_max_le)
      x ht |>.congr_of_mem _ ht
    intro t' ht'
    nth_rw 1 [← hα]
    rw [FunSpace.compProj_of_mem ht',FunSpace.next_apply]
  · simp only [hα',dite_eq_left hx]
    exact (α x hx).compProj_mem_closedBall hf.mul_max_le
  · obtain ⟨L',h⟩:=FunSpace.exists_forall_closedBall_funSpace_dist_le_mul hf
    refine ⟨L',fun t ht ↦ LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    simp_rw [hα']
    rw [dite_eq_left hx,dite_eq_left hy,FunSpace.compProj_apply,FunSpace.compProj_apply,
      ← FunSpace.toContinuousMap_apply_eq_apply,← FunSpace.toContinuousMap_apply_eq_apply]
    have:Nonempty (Icc tmin tmax):=⟨t₀⟩
    apply ContinuousMap.dist_le_iff_of_nonempty.mp
    exact h x y hx hy (α x hx) (α y hy) (hα x hx) (hα y hy)
def dyadicCut (x:ℝ):ℝ:=1-Real.smoothTransition (x-1)
def dyadicBump (x:ℝ):ℝ:=dyadicCut x-dyadicCut (2*x)
def dyadicFactor (n:ℕ) (x:ℝ):ℝ:=dyadicBump ((2:ℝ)^n*x)
lemma contDiff_dyadicCut:ContDiff ℝ ∞ dyadicCut :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
lemma contDiff_dyadicBump:ContDiff ℝ ∞ dyadicBump :=
  contDiff_dyadicCut.sub (contDiff_dyadicCut.comp (contDiff_const.mul contDiff_id))
lemma contDiff_dyadicFactor (n:ℕ):ContDiff ℝ ∞ (dyadicFactor n) :=
  contDiff_dyadicBump.comp (contDiff_const.mul contDiff_id)
lemma dyadicCut_one {x:ℝ} (hx:x≤1):dyadicCut x=1:=by
 simp only [dyadicCut,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx),sub_zero]
lemma dyadicCut_zero {x:ℝ} (hx:2≤x):dyadicCut x=0:=by
 rw [dyadicCut,Real.smoothTransition.one_of_one_le (by linarith),sub_self]
lemma dyadicCut_antitone:Antitone dyadicCut:=by
 intro x y hxy
 exact sub_le_sub_left (Real.smoothTransition.monotone (sub_le_sub_right hxy 1)) 1
lemma dyadicCut_nonneg (x:ℝ):0≤ dyadicCut x:=sub_nonneg.mpr (Real.smoothTransition.le_one _)
lemma dyadicCut_le_one (x:ℝ):dyadicCut x≤1:=sub_le_self _ (Real.smoothTransition.nonneg _)
lemma dyadicBump_zero_left {x:ℝ} (hx:x≤1/2):dyadicBump x=0:=by
 rw [dyadicBump,dyadicCut_one (by linarith),dyadicCut_one (by linarith),sub_self]
lemma dyadicBump_zero_right {x:ℝ} (hx:2≤x):dyadicBump x=0:=by
 rw [dyadicBump,dyadicCut_zero hx,dyadicCut_zero (by linarith),sub_self]
lemma dyadicBump_nonneg (x:ℝ):0≤dyadicBump x:=by
  by_cases hx:x≤1/2
  · rw [dyadicBump_zero_left hx]
  · exact sub_nonneg.mpr (dyadicCut_antitone (by linarith:x≤2*x))
lemma dyadicBump_le_one (x:ℝ):dyadicBump x≤1 :=
  (sub_le_self _ (dyadicCut_nonneg _)).trans (dyadicCut_le_one _)
lemma dyadicBump_support:tsupport dyadicBump ⊆ Icc (1/2) 2:=by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  constructor
  · by_contra hn
    exact hx (dyadicBump_zero_left (le_of_lt (lt_of_not_ge hn)))
  · by_contra hn
    exact hx (dyadicBump_zero_right (le_of_lt (lt_of_not_ge hn)))
lemma dyadicFactor_nonneg (n:ℕ) (x:ℝ):0≤dyadicFactor n x:=dyadicBump_nonneg _
lemma dyadicFactor_le_one (n:ℕ) (x:ℝ):dyadicFactor n x≤1:=dyadicBump_le_one _
lemma dyadicFactor_eq (n:ℕ) (x:ℝ):dyadicFactor n x=dyadicCut ((2:ℝ)^n*x)-dyadicCut ((2:ℝ)^(n+1)*x):=by
 simp only [dyadicFactor,dyadicBump,pow_succ]
 congr 2
 ring
lemma sum_dyadicFactor (N:ℕ) (x:ℝ):∑ n ∈ Finset.range N,dyadicFactor n x=dyadicCut x-dyadicCut ((2:ℝ)^N*x):=by
  induction N with
  | zero=>simp
  | succ N ih=>rw [Finset.sum_range_succ,ih,dyadicFactor_eq]; ring
lemma dyadicFactor_zero_large {x:ℝ} {n:ℕ} (hn:2≤(2:ℝ)^n*x):dyadicFactor n x=0:=dyadicBump_zero_right hn
lemma hasDerivAt_dyadicFactor (n:ℕ) (x:ℝ):HasDerivAt (dyadicFactor n) ((2:ℝ)^n*deriv dyadicBump ((2:ℝ)^n*x)) x:=by
  have hh:=((contDiff_dyadicBump.differentiable (by simp)) _).hasDerivAt.comp x
    ((hasDerivAt_id x).const_mul ((2:ℝ)^n))
  change HasDerivAt (fun y=>dyadicBump ((2:ℝ)^n*y)) _ x
  simpa only [Function.comp_def,id_eq,mul_one,one_mul,mul_comm] using hh
lemma dyadicFactor_log_derivative_bound:∃ C:ℝ,0≤ C ∧
    ∀ n:ℕ,∀ x:ℝ,|x*deriv (dyadicFactor n) x|≤ C:=by
  have hd:Continuous (deriv dyadicBump):=contDiff_dyadicBump.continuous_deriv (by simp)
  have hcon:Continuous (fun x:ℝ=>x*deriv dyadicBump x):=continuous_id.mul hd
  obtain ⟨C,hC⟩:=(isCompact_Icc.image hcon).isBounded.exists_norm_le
  refine ⟨max 0 C,le_max_left _ _,fun n x=>?_⟩
  rw [(hasDerivAt_dyadicFactor n x).deriv]
  have he:x*((2:ℝ)^n*deriv dyadicBump ((2:ℝ)^n*x)) =
      ((2:ℝ)^n*x)*deriv dyadicBump ((2:ℝ)^n*x):=by ring
  rw [he]
  by_cases hx:(2:ℝ)^n*x ∈ Icc (1/2:ℝ) 2
  · exact (hC _ ⟨(2:ℝ)^n*x,hx,rfl⟩).trans (le_max_right _ _)
  · rw [deriv_of_notMem_tsupport (fun h=>hx (dyadicBump_support h)),mul_zero,abs_zero]
    exact le_max_left _ _
def DyadicBand (n:ℕ) (x:ℝ):Prop:=1/2≤(2:ℝ)^n*x ∧ (2:ℝ)^n*x≤2
lemma dyadicFactor_tsupport {n:ℕ} {x:ℝ} (hx:x ∈ tsupport (dyadicFactor n)):DyadicBand n x:=by
  have hcl:IsClosed {x:ℝ | DyadicBand n x} :=
    (isClosed_le continuous_const (continuous_const.mul continuous_id)).inter
      (isClosed_le (continuous_const.mul continuous_id) continuous_const)
  apply (closure_minimal (s:=(Function.support (dyadicFactor n))) ?_ hcl) hx
  intro y hy
  constructor
  · by_contra hn
    exact hy (dyadicBump_zero_left (le_of_lt (lt_of_not_ge hn)))
  · by_contra hn
    exact hy (dyadicBump_zero_right (le_of_lt (lt_of_not_ge hn)))
lemma dyadicBand_index_le {n m:ℕ} {x:ℝ} (hn:DyadicBand n x) (hm:DyadicBand m x):m≤ n+2:=by
  by_contra hmn
  have hnm:n+3 ≤ m:=by omega
  have hx:0≤ x:=by
    have hp:0<(2:ℝ)^n:=by positivity
    by_contra hh
    have he:=mul_neg_of_pos_of_neg hp (lt_of_not_ge hh)
    linarith [hn.1]
  have he:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) hnm) hx
  rw [pow_add] at he
  norm_num at he
  nlinarith [hn.1,hm.2]
lemma dyadicBand_card_le (S:Finset ℕ) {x:ℝ} (hS:∀ n ∈ S,DyadicBand n x):S.card≤5:=by
  classical
  by_cases hs:S.Nonempty
  · obtain ⟨n,hn⟩:=hs
    have hsub:S ⊆ Finset.Icc (n-2) (n+2):=by
      intro m hm
      have hlo:=dyadicBand_index_le (hS m hm) (hS n hn)
      have hhi:=dyadicBand_index_le (hS n hn) (hS m hm)
      exact Finset.mem_Icc.mpr ⟨by omega,hhi⟩
    have hcard:=Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp
def dyadicMultiFactor {ι:Type*} [Fintype ι] (n:ι → ℕ) (x:ι → ℝ):ℝ :=
 ∏ i,dyadicFactor (n i) (x i)
def dyadicBox (ι : Type*) [Fintype ι] (N:ℕ):Finset (ι → ℕ) :=
  by classical exact Fintype.piFinset (fun _ : ι=>Finset.range N)
lemma dyadicMultiFactor_nonneg {ι:Type*} [Fintype ι] (n:ι→ℕ) (x:ι→ℝ):0≤dyadicMultiFactor n x:=Finset.prod_nonneg (fun _i _=>dyadicFactor_nonneg _ _)
lemma sum_dyadicMultiFactor {ι : Type*} [Fintype ι] (N:ℕ) (x : ι→ℝ):∑ n∈dyadicBox ι N,dyadicMultiFactor n x =
      ∏ i,(dyadicCut (x i)-dyadicCut ((2:ℝ)^N*x i)):=by
  classical
  unfold dyadicBox dyadicMultiFactor
  convert Finset.sum_prod_piFinset (Finset.range N) (fun i n=>dyadicFactor n (x i)) using 1
  simp only [sum_dyadicFactor]
lemma sum_dyadicMultiFactor_eq_one {ι : Type*} [Fintype ι] (N:ℕ) (x : ι→ℝ)
    (hx:∀ i,x i≤1) (hN:∀ i,2≤(2:ℝ)^N*x i):∑ n∈dyadicBox ι N,dyadicMultiFactor n x=1:=by
  rw [sum_dyadicMultiFactor]
  simp only [dyadicCut_one (hx _),dyadicCut_zero (hN _),sub_zero,Finset.prod_const_one]
lemma differentiableAt_dyadicMultiFactor_curve {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {t:ℝ} (hg:∀ i,DifferentiableAt ℝ (g i) t) (n : ι→ℕ):DifferentiableAt ℝ (fun r=>dyadicMultiFactor n (fun i=>g i r)) t:=by
  classical
  exact DifferentiableAt.fun_finsetProd (fun i _ =>
    (contDiff_dyadicFactor (n i)).differentiable (by simp) (g i t) |>.comp t (hg i))
lemma dyadicMultiFactor_positive_bands {ι:Type*} [Fintype ι] {n:ι→ℕ} {x:ι→ℝ} (h:0<dyadicMultiFactor n x):∀ i,DyadicBand (n i) (x i):=by
 classical
 intro i
 apply dyadicFactor_tsupport
 apply subset_tsupport
 intro he
 have hz:dyadicMultiFactor n x=0:=Finset.prod_eq_zero (Finset.mem_univ i) he
 linarith
section
universe u v
variable {α : Type v} {E:Type u} [TopologicalSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {W:Type u} [NormedAddCommGroup W] [NormedSpace ℝ W]
def SmoothCompactFamily (F : α → E → W):Prop :=
  (∀ a,ContDiff ℝ ∞ (F a)) ∧ ∀ n:ℕ,
    Continuous (fun p:E × α=>iteratedFDeriv ℝ n (F p.2) p.1)
lemma SmoothCompactFamily.continuous {F : α → E → W} (hF:SmoothCompactFamily F):Continuous (fun p:E × α=>F p.2 p.1):=by
  have h:=(continuousMultilinearCurryFin0 ℝ E W).continuous.comp (hF.2 0)
  simpa only [iteratedFDeriv_zero_eq_comp,Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using h
end
lemma q_pos (v:Vec):0 < q v:=by
 exact Real.sqrt_pos.2 (by positivity)
lemma q_sq (v:Vec):q v ^ 2=1+‖v‖ ^ 2:=by
 exact Real.sq_sqrt (by positivity)
lemma norm_lt_q (v:Vec):‖v‖ < q v:=by
 have hp:=q_pos v
 have hs:=q_sq v
 nlinarith [sq_nonneg ‖v‖,norm_nonneg v]
lemma norm_velocity_lt_one (v:Vec):‖velocity v‖ < 1:=by
 rw [velocity,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.2 (q_pos v))]
 rw [← div_eq_inv_mul]
 exact (div_lt_one (q_pos v)).2 (norm_lt_q v)
lemma dot_comm (a b:Vec):dot a b=dot b a:=by
 simp only [dot,mul_comm]
lemma dot_add_left (a b c:Vec):dot (a+b) c=dot a c+dot b c:=by
 simp [dot,add_mul,Finset.sum_add_distrib]
lemma dot_sub_left (a b c:Vec):dot (a - b) c=dot a c - dot b c:=by
 simp [dot,sub_mul,Finset.sum_sub_distrib]
lemma dot_smul_left (r:ℝ) (a b:Vec):dot (r • a) b=r*dot a b:=by
 simp [dot,mul_assoc,Finset.mul_sum]
lemma dot_add_right (a b c:Vec):dot a (b+c)=dot a b+dot a c:=by
 rw [dot_comm,dot_add_left,dot_comm b a,dot_comm c a]
lemma dot_sub_right (a b c:Vec):dot a (b - c)=dot a b - dot a c:=by
 rw [dot_comm,dot_sub_left,dot_comm b a,dot_comm c a]
lemma dot_smul_right (r:ℝ) (a b:Vec):dot a (r • b)=r*dot a b:=by
 rw [dot_comm,dot_smul_left,dot_comm b a]
lemma dot_eq_inner (a b:Vec):dot a b=inner ℝ a b:=by
 simp [dot,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
lemma dot_self (a:Vec):dot a a=‖a‖ ^ 2:=by
 rw [dot_eq_inner,real_inner_self_eq_norm_sq]
lemma dot_le_norm (a b:Vec):dot a b ≤ ‖a‖*‖b‖:=by
 rw [dot_eq_inner]
 exact real_inner_le_norm a b
lemma cone_denom_pos (v n:Vec) (hn:‖n‖=1):0 < 1 - dot n (velocity v):=by
 have h:=dot_le_norm n (velocity v)
 rw [hn,one_mul] at h
 linarith [norm_velocity_lt_one v]
lemma velocity_self (v:Vec):dot (velocity v) (velocity v)=1 - (q v)⁻¹ ^ 2:=by
 rw [velocity,dot_smul_left,dot_smul_right,dot_self]
 have hq:=q_sq v
 have hn:=ne_of_gt (q_pos v)
 field_simp
 nlinarith
lemma cone_angle_identity (v n:Vec) (hn:‖n‖=1):2*(1 - dot n (velocity v))=‖n - velocity v‖ ^ 2+(q v)⁻¹ ^ 2:=by
 rw [norm_sub_sq_real,← dot_eq_inner,hn,← dot_self (velocity v),velocity_self]
 ring
lemma hasDerivAt_dot {f g:ℝ → Vec} {f' g':Vec} {s:ℝ} (hf:HasDerivAt f f' s) (hg:HasDerivAt g g' s):HasDerivAt (fun t=>dot (f t) (g t)) (dot (f s) g'+dot f' (g s)) s:=by
 simpa only [dot_eq_inner] using hf.inner ℝ hg
def signedPrimitive (a u n:Vec):Vec :=
  u - ((1 - dot a u) / (1 - dot n a)) • n
lemma hit_duration_bound {F:Set ℝ} {g:ℝ → ℝ} {c R:ℝ} (hc:0 < c) (hgrowth:∀ x ∈ F,∀ y ∈ F,x ≤ y → c*(y-x) ≤ g y-g x) (hrange:∀ x ∈ F,|g x| ≤ R):volume F ≤ ENNReal.ofReal (2*R/c):=by
  apply (Real.volume_le_diam F).trans
  apply Metric.ediam_le_of_forall_dist_le
  intro x hx y hy
  have hxg:=abs_le.mp (hrange x hx)
  have hyg:=abs_le.mp (hrange y hy)
  rcases le_total x y with hxy | hyx
  · rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.2 hxy)]
    have h:=hgrowth x hx y hy hxy
    apply (le_div_iff₀ hc).2
    nlinarith
  · rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hyx)]
    have h:=hgrowth y hy x hx hyx
    apply (le_div_iff₀ hc).2
    nlinarith
lemma projected_hit_duration {X Y:ℝ → Vec} {a u:ℝ → Vec} {D F:Set ℝ} {e:Vec} {c R:ℝ} (hD:Convex ℝ D) (hFD:F ⊆ D) (hc:0 < c) (hXc:ContinuousOn X D) (hYc:ContinuousOn Y D) (hX:∀ s ∈ interior D,HasDerivAt X (a s) s) (hY:∀ s ∈ interior D,HasDerivAt Y (u s) s) (hvel:∀ s ∈ interior D,c ≤ dot e (u s-a s)) (hsep:∀ s ∈ F,|dot e (Y s-X s)| ≤ R):volume F ≤ ENNReal.ofReal (2*R/c):=by
 apply hit_duration_bound hc _ hsep
 have hd:∀ s ∈ interior D,HasDerivAt (fun t=>dot e (Y t-X t))
   (dot e (u s-a s)) s:=by
  intro s hs
  simpa [dot] using hasDerivAt_dot (hasDerivAt_const s e) ((hY s hs).sub (hX s hs))
 have hcont:ContinuousOn (fun t=>dot e (Y t-X t)) D:=by
  simp only [dot_eq_inner]
  exact continuousOn_const.inner (hYc.sub hXc)
 intro x hx y hy hxy
 apply hD.mul_sub_le_image_sub_of_le_deriv hcont
  (fun s hs=>(hd s hs).differentiableAt.differentiableWithinAt)
  (fun s hs=>by rw [(hd s hs).deriv]; exact hvel s hs) x (hFD hx) y (hFD hy) hxy
def determinantMultilinear (ι:Type*) [Fintype ι] [DecidableEq ι]:ContinuousMultilinearMap ℝ (fun _:ι=>ι → ℝ) ℝ where
 toMultilinearMap:=Matrix.detRowAlternating.toMultilinearMap
 cont:=continuous_id.matrix_det
lemma determinant_derivative {ι:Type*} [Fintype ι] [DecidableEq ι] {A:ℝ → Matrix ι ι ℝ} {A':Matrix ι ι ℝ} {t:ℝ} (hA:HasDerivAt A A' t):HasDerivAt (fun s=>(A s).det) (∑ i,((A t).updateRow i (A' i)).det) t:=by
 have h:=((determinantMultilinear ι).hasFDerivAt (A t)).comp_hasDerivAt t hA
 have hd:((determinantMultilinear ι).linearDeriv (A t)) A' =
   ∑ i,((A t).updateRow i (A' i)).det:=by
  erw [ContinuousMultilinearMap.linearDeriv_apply]
  rfl
 rw [hd] at h
 exact h
lemma determinant_row_mul_derivative {ι:Type*} [Fintype ι] [DecidableEq ι] (A C:Matrix ι ι ℝ):(∑ i,(A.updateRow i ((C*A) i)).det)=C.trace*A.det:=by
 have hrow (i:ι):(C*A) i=∑ j,C i j • A j:=by
  ext k
  simp [Matrix.mul_apply,Finset.sum_apply]
 simp_rw [hrow,Matrix.det_updateRow_sum,smul_eq_mul]
 rw [← Finset.sum_mul]
 rfl
lemma determinant_variational_derivative {ι:Type*} [Fintype ι] [DecidableEq ι] {A:ℝ → Matrix ι ι ℝ} {C:Matrix ι ι ℝ} {t:ℝ} (hA:HasDerivAt A (C*A t) t):HasDerivAt (fun s=>(A s).det) (C.trace*(A t).det) t:=by
 simpa only [determinant_row_mul_derivative] using determinant_derivative hA
lemma determinant_eq_one_of_trace_zero {ι:Type*} [Fintype ι] [DecidableEq ι] {A C:ℝ → Matrix ι ι ℝ} {a b:ℝ} (hab:a ≤ b) (hA:ContinuousOn A (Icc a b)) (hinit:A a=1) (hder:∀ t ∈ Ioo a b,HasDerivAt A (C t*A t) t) (htrace:∀ t ∈ Ioo a b,(C t).trace=0):∀ t ∈ Icc a b,(A t).det=1:=by
  have hcont:ContinuousOn (fun t=>(A t).det) (Icc a b) :=
    continuous_id.matrix_det.comp_continuousOn hA
  have hz:∀ t ∈ Ioo a b,HasDerivAt (fun s=>(A s).det) 0 t:=by
    intro t ht
    simpa [htrace t ht] using determinant_variational_derivative (hder t ht)
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    intro t ht
    have:t=a:=le_antisymm ht.2 ht.1
    simp [this,hinit]
  obtain ⟨c,hc⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo a b).isPreconnected
    (fun x hx=>(hz x hx).differentiableAt.differentiableWithinAt)
    (fun x hx=>(hz x hx).deriv)
  have heq:EqOn (fun t=>(A t).det) (fun _=>c) (Icc a b):=by
    rw [← closure_Ioo hlt.ne] at hcont ⊢
    exact Set.EqOn.of_subset_closure hc hcont continuousOn_const subset_closure Subset.rfl
  have ha:=heq (left_mem_Icc.mpr hab)
  have hc1:c=1:=by simpa [hinit] using ha.symm
  intro t ht
  exact (heq ht).trans hc1
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
def endomorphismMatrix {ι:Type*} [Fintype ι] [DecidableEq ι] (b:Module.Basis ι ℝ E):(E →L[ℝ] E) →L[ℝ] Matrix ι ι ℝ :=
 ((LinearMap.toMatrix b b).toLinearMap.comp (ContinuousLinearMap.coeLM ℝ)).toContinuousLinearMap
lemma endomorphismMatrix_apply {ι:Type*} [Fintype ι] [DecidableEq ι] (b:Module.Basis ι ℝ E) (A:E →L[ℝ] E):endomorphismMatrix b A=LinearMap.toMatrix b b A.toLinearMap:=rfl
lemma endomorphismMatrix_comp {ι:Type*} [Fintype ι] [DecidableEq ι] (b:Module.Basis ι ℝ E) (A C:E →L[ℝ] E):endomorphismMatrix b (C.comp A)=endomorphismMatrix b C*endomorphismMatrix b A:=by
 exact LinearMap.toMatrix_comp b b b _ _
lemma hasDerivAt_endomorphismMatrix {ι:Type*} [Fintype ι] [DecidableEq ι] (b:Module.Basis ι ℝ E) {A:ℝ → E →L[ℝ] E} {D:E →L[ℝ] E} {t:ℝ} (hA:HasDerivAt A D t):HasDerivAt (fun s=>endomorphismMatrix b (A s)) (endomorphismMatrix b D) t:=by
 apply hasDerivAt_pi.mpr
 intro i
 apply hasDerivAt_pi.mpr
 intro j
 have hd:HasDerivAt (fun s=>A s (b j)) (D (b j)) t:=by
  simpa using hA.clm_apply (hasDerivAt_const t (b j))
 have hh:=(b.coord i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
 simpa only [Function.comp_def,endomorphismMatrix_apply,LinearMap.toMatrix_apply,
  LinearMap.coe_toContinuousLinearMap',Module.Basis.coord_apply,ContinuousLinearMap.coe_coe] using hh
lemma determinant_clm_eq_one_of_trace_zero {A C:ℝ → E →L[ℝ] E} {a b:ℝ} (hab:a ≤ b) (hA:ContinuousOn A (Icc a b)) (hinit:A a=ContinuousLinearMap.id ℝ E) (hder:∀ t ∈ Ioo a b,HasDerivAt A ((C t).comp (A t)) t) (htrace:∀ t ∈ Ioo a b,LinearMap.trace ℝ E (C t).toLinearMap=0):∀ t ∈ Icc a b,(A t).det=1:=by
 let e:=Module.finBasis ℝ E
 have h:=determinant_eq_one_of_trace_zero hab
  ((endomorphismMatrix e).continuous.comp_continuousOn hA)
  (show endomorphismMatrix e (A a)=1 by
   rw [hinit,endomorphismMatrix_apply]
   exact LinearMap.toMatrix_id _)
  (A:=fun t=>endomorphismMatrix e (A t))
  (C:=fun t=>endomorphismMatrix e (C t))
  (fun t ht=>by
   have hh:=hasDerivAt_endomorphismMatrix e (hder t ht)
   simpa only [endomorphismMatrix_comp] using hh)
  (fun t ht=>by
   rw [endomorphismMatrix_apply,← LinearMap.trace_eq_matrix_trace ℝ e]
   exact htrace t ht)
 simpa only [endomorphismMatrix_apply,LinearMap.det_toMatrix] using h
end
lemma hasDerivAt_particle_energy {V:ℝ → Vec} {K:Vec} {s:ℝ} (hV:HasDerivAt V K s):HasDerivAt (fun t=>q (V t)) (dot (velocity (V s)) K) s:=by
 have hp:1+‖V s‖^2 ≠ 0:=ne_of_gt (by positivity)
 have h:=((hV.norm_sq).const_add 1).sqrt hp
 convert h using 1 <;> try rfl
 rw [velocity,dot_smul_left,dot_eq_inner]
 dsimp [q]
 have hq:Real.sqrt (1+‖V s‖^2) ≠ 0:=ne_of_gt (q_pos (V s))
 field_simp
lemma hasDerivAt_particle_velocity {V:ℝ → Vec} {K:Vec} {s:ℝ} (hV:HasDerivAt V K s):HasDerivAt (fun t=>velocity (V t)) ((q (V s))⁻¹ • (K-dot (velocity (V s)) K • velocity (V s))) s:=by
 have hq:=hasDerivAt_particle_energy hV
 have h:=(hq.inv (ne_of_gt (q_pos (V s)))).smul hV
 convert h using 1 <;> try rfl
 ext i
 simp only [Pi.inv_apply,velocity,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
 ring
lemma dot_cross_self_left (a b:Vec):dot a (cross a b)=0:=by
 simp [dot,cross,Fin.sum_univ_succ]
 ring
lemma hasDerivAt_lorentz_energy {V:ℝ → Vec} {E B:Vec} {s:ℝ}
    (hV:HasDerivAt V (E+cross (velocity (V s)) B) s):HasDerivAt (fun t=>q (V t)) (dot (velocity (V s)) E) s:=by
  simpa only [dot_add_right,dot_cross_self_left,add_zero] using hasDerivAt_particle_energy hV
lemma contDiff_q {k:ℕ∞ω}:ContDiff ℝ k q:=by
 exact ((contDiff_const:ContDiff ℝ k (fun _:Vec=>(1:ℝ))).add
  (contDiff_id.norm_sq ℝ)).sqrt (fun v=>by positivity)
lemma contDiff_velocity {k:ℕ∞ω}:ContDiff ℝ k velocity:=by
 exact (contDiff_q.inv (fun v=>ne_of_gt (q_pos v))).smul contDiff_id
lemma contDiff_cross {k:ℕ∞ω}:ContDiff ℝ k (fun z:Vec × Vec=>cross z.1 z.2):=by
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · change ContDiff ℝ k (fun z:Vec × Vec=>z.1 1*z.2 2 - z.1 2*z.2 1)
    fun_prop
  · change ContDiff ℝ k (fun z:Vec × Vec=>z.1 2*z.2 0 - z.1 0*z.2 2)
    fun_prop
  · change ContDiff ℝ k (fun z:Vec × Vec=>z.1 0*z.2 1 - z.1 1*z.2 0)
    fun_prop
lemma sum_basis (v:Vec):∑ i:Fin 3,v i • basis i=v:=by
 ext j
 simp [basis,Pi.single_apply]
lemma clm_sum_basis (L:Vec →L[ℝ] ℝ) (v:Vec):L v=∑ i:Fin 3,v i*L (basis i):=by
 conv_lhs=>rw [← sum_basis v]
 simp only [map_sum,map_smul,smul_eq_mul]
lemma full_directional_derivative {f:Particle} {t:ℝ} {x v u K:Vec} (hf:DifferentiableAt ℝ f (t,x,v)):fderiv ℝ f (t,x,v) (1,u,K)=deriv (fun t'=>f (t',x,v)) t+(∑ i:Fin 3,u i*spatialPartial (fun y=>f (t,y,v)) x i)+(∑ i:Fin 3,K i*spatialPartial (fun v'=>f (t,x,v')) v i):=by
 let L:=fderiv ℝ f (t,x,v)
 have hT:=hf.hasFDerivAt.comp_hasDerivAt t
  ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x,v)))
 have hιX:HasFDerivAt (fun y:Vec=>(t,y,v))
   ((0:Vec →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ Vec).prod 0)) x:=by
  exact (hasFDerivAt_const t x).prodMk
   ((hasFDerivAt_id x).prodMk (hasFDerivAt_const v x))
 have hιV:HasFDerivAt (fun y:Vec=>(t,x,y))
   ((0:Vec →L[ℝ] ℝ).prod ((0:Vec →L[ℝ] Vec).prod (ContinuousLinearMap.id ℝ Vec))) v:=by
  exact (hasFDerivAt_const t v).prodMk
   ((hasFDerivAt_const x v).prodMk (hasFDerivAt_id v))
 have hX:=hf.hasFDerivAt.comp x hιX
 have hV:=hf.hasFDerivAt.comp v hιV
 have ht:deriv (fun t'=>f (t',x,v)) t=L (1,0,0):=hT.deriv
 have hx:fderiv ℝ (fun y=>f (t,y,v)) x u=L (0,u,0):=by
  have h:=congrArg (fun F:Vec →L[ℝ] ℝ=>F u) hX.fderiv
  convert h using 1 <;> rfl
 have hv:fderiv ℝ (fun v'=>f (t,x,v')) v K=L (0,0,K):=by
  have h:=congrArg (fun F:Vec →L[ℝ] ℝ=>F K) hV.fderiv
  convert h using 1 <;> rfl
 change L (1,u,K)=deriv (fun t'=>f (t',x,v)) t +
  (∑ i:Fin 3,u i*fderiv ℝ (fun y=>f (t,y,v)) x (basis i)) +
  (∑ i:Fin 3,K i*fderiv ℝ (fun v'=>f (t,x,v')) v (basis i))
 rw [← clm_sum_basis,← clm_sum_basis,ht,hx,hv]
 rw [← map_add,← map_add]
 congr 1
 ext <;> simp
lemma hasDerivAt_particle_along_curve {f:Particle} {X V:ℝ → Vec} {t:ℝ} {u K:Vec} (hf:DifferentiableAt ℝ f (t,X t,V t)) (hX:HasDerivAt X u t) (hV:HasDerivAt V K t):HasDerivAt (fun s=>f (s,X s,V s)) (deriv (fun s=>f (s,X t,V t)) t+(∑ i:Fin 3,u i*spatialPartial (fun y=>f (t,y,V t)) (X t) i)+(∑ i:Fin 3,K i*spatialPartial (fun v'=>f (t,X t,v')) (V t) i)) t:=by
 have h:=hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hX.prodMk hV))
 rw [full_directional_derivative hf] at h
 exact h
lemma cross_dot_square (a b:Vec):dot (cross a b) (cross a b)=dot a a*dot b b - (dot a b)^2:=by
 simp [dot,cross,Fin.sum_univ_succ]
 ring
lemma norm_cross_le (a b:Vec):‖cross a b‖ ≤ ‖a‖*‖b‖:=by
 have h:=cross_dot_square a b
 simp only [dot_self] at h
 nlinarith [norm_nonneg (cross a b),norm_nonneg a,norm_nonneg b,
  mul_nonneg (norm_nonneg a) (norm_nonneg b),sq_nonneg (dot a b)]
lemma fderiv_velocity_apply (v h:Vec):fderiv ℝ velocity v h=(q v)⁻¹ • (h-dot (velocity v) h • velocity v):=by
 have hc:HasDerivAt (fun r:ℝ=>v+r • h) h 0:=by
  have hh:=(hasDerivAt_const (0:ℝ) v).add
   ((hasDerivAt_id (0:ℝ)).smul_const h)
  change HasDerivAt (fun r:ℝ=>v+r • h) (0+(1:ℝ) • h) 0 at hh
  simpa only [zero_add,one_smul] using hh
 have hv:HasFDerivAt velocity (fderiv ℝ velocity v) (v+(0:ℝ) • h):=by
  simpa only [zero_smul,add_zero] using
   (contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) v).hasFDerivAt
 have h₁:=hv.comp_hasDerivAt 0 hc
 have h₂:=hasDerivAt_particle_velocity hc
 have he:=h₁.unique h₂
 simpa using he
lemma spatialPartial_velocity (v:Vec) (i j:Fin 3):spatialPartial (fun w=>velocity w j) v i=(q v)⁻¹*((if i=j then 1 else 0)-velocity v i*velocity v j):=by
 classical
 have hv:DifferentiableAt ℝ velocity v:=contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) v
 have hj:=(PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).hasFDerivAt.comp v hv.hasFDerivAt
 have hp:=congrArg (fun L:Vec →L[ℝ] ℝ=>L (basis i)) hj.fderiv
 have h:spatialPartial (fun w=>velocity w j) v i =
   (fderiv ℝ velocity v (basis i)) j:=by
  convert hp using 1 <;> rfl
 rw [h,fderiv_velocity_apply]
 simp [basis,dot,eq_comm]
lemma spatialPartial_mul {f g:Vec → ℝ} {x:Vec} (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (i:Fin 3):spatialPartial (fun y=>f y*g y) x i=f x*spatialPartial g x i+g x*spatialPartial f x i:=by
 change fderiv ℝ (f*g) x (basis i)=_
 rw [fderiv_mul hf hg]
 rfl
lemma spatialPartial_sub {f g:Vec → ℝ} {x:Vec} (hf:DifferentiableAt ℝ f x) (hg:DifferentiableAt ℝ g x) (i:Fin 3):spatialPartial (fun y=>f y-g y) x i=spatialPartial f x i-spatialPartial g x i:=by
 change fderiv ℝ (f-g) x (basis i)=_
 rw [fderiv_sub hf hg]
 rfl
lemma divergence_magnetic_force (v B:Vec):divergence (fun w=>cross (velocity w) B) v=0:=by
 have hd (j:Fin 3):DifferentiableAt ℝ (fun w:Vec=>velocity w j) v :=
  (PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) j).differentiableAt.comp v
   (contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) v)
 simp only [divergence,Fin.sum_univ_succ]
 change spatialPartial (fun w=>velocity w 1*B 2 - velocity w 2*B 1) v 0 +
  (spatialPartial (fun w=>velocity w 2*B 0 - velocity w 0*B 2) v 1 +
  (spatialPartial (fun w=>velocity w 0*B 1 - velocity w 1*B 0) v 2+0))=0
 simp only [spatialPartial_sub ((hd _).mul_const _) ((hd _).mul_const _),
  spatialPartial_mul (hd _) (differentiableAt_const _),spatialPartial_velocity]
 simp [spatialPartial]
 ring
def stabilityRate (P C₁ M A p w φ:ℝ):ℝ :=
 C₁*(P/min p w)*(M/φ+Real.sqrt (A*Real.log (2+P)/φ))
def stabilityLength (P C₁ M A p w φ:ℝ):ℝ :=
 (stabilityRate P C₁ M A p w φ)⁻¹ ^ 2
lemma div_stabilityLength (P C₁ M A p w φ t:ℝ):t/stabilityLength P C₁ M A p w φ=t*(stabilityRate P C₁ M A p w φ)^2:=by
 simp [stabilityLength,div_eq_mul_inv,inv_pow]
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma exists_bounded_picard_flow {f:ℝ × E → E} {T L:ℝ} (hT:0 ≤ T) (hL:0 ≤ L) (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set E))) (hb:∀ t ∈ Icc 0 T,∀ z,‖f (t,z)‖ ≤ L) (x₀:E):∃ α:E → ℝ → E,∃ K:ℝ≥0,(∀ x ∈ closedBall x₀ (1/2:ℝ),α x 0=x ∧ ∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ ∀ t ∈ Icc 0 T,LipschitzOnWith K (α · t) (closedBall x₀ (1/2:ℝ)):=by
  let R:ℝ≥0:=⟨L*T+1/2,by positivity⟩
  have hsub:Icc 0 T ×ˢ closedBall x₀ (R:ℝ) ⊆ Icc 0 T ×ˢ (univ:Set E) :=
    prod_mono_right (subset_univ _)
  obtain ⟨K,hK⟩:=(hf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 T).prod (convex_closedBall x₀ (R:ℝ)))
    (isCompact_Icc.prod (isCompact_closedBall x₀ (R:ℝ)))
  have hpic:IsPicardLindelof (fun t z=>f (t,z)) ⟨0,⟨le_rfl,hT⟩⟩
      x₀ R (1/2) ⟨L,hL⟩ K:=by
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      simpa using hK.dist_le_mul (t,z) (show (t,z) ∈ Icc 0 T ×ˢ closedBall x₀ (R:ℝ) from ⟨ht,hz⟩)
        (t,w) (show (t,w) ∈ Icc 0 T ×ˢ closedBall x₀ (R:ℝ) from ⟨ht,hw⟩)
    · intro z _
      exact hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht=>⟨ht,mem_univ z⟩)
    · intro t ht z _
      exact hb t ht z
    · change L*max (T-0) (0-0) ≤ (R:ℝ)-(1/2:ℝ≥0)
      simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat,sub_zero,max_eq_left hT]
      change L*T ≤ L*T+1/2-1/2
      linarith
  obtain ⟨α,hα,K',hK'⟩:=picard_flow_with_range hpic
  refine ⟨α,K',?_,?_⟩
  · intro x hx
    exact ⟨(hα x (by simpa using hx)).1,(hα x (by simpa using hx)).2.1⟩
  · simpa using hK'
end
lemma fderiv_q_apply (v h:Vec):fderiv ℝ q v h=dot (velocity v) h:=by
 have hc:HasDerivAt (fun r:ℝ=>v+r • h) h 0:=by
  have hh:=(hasDerivAt_const (0:ℝ) v).add
   ((hasDerivAt_id (0:ℝ)).smul_const h)
  change HasDerivAt (fun r:ℝ=>v+r • h) (0+(1:ℝ) • h) 0 at hh
  simpa only [zero_add,one_smul] using hh
 have hv:HasFDerivAt q (fderiv ℝ q v) (v+(0:ℝ) • h):=by
  simpa only [zero_smul,add_zero] using
   (contDiff_q.differentiable (by simp:(1:ℕ∞ω) ≠ 0) v).hasFDerivAt
 have h₁:=hv.comp_hasDerivAt 0 hc
 have h₂:=hasDerivAt_particle_energy hc
 have he:=h₁.unique h₂
 simpa using he
lemma contDiff_lorentz (E B:Vec) {k:ℕ∞ω}:ContDiff ℝ k (fun v=>E+cross (velocity v) B):=by
 exact contDiff_const.add (contDiff_cross.comp (contDiff_velocity.prodMk contDiff_const))
lemma divergence_lorentz (v E B:Vec):divergence (fun w=>E+cross (velocity w) B) v=0:=by
 have hh (i:Fin 3):spatialPartial (fun w=>(E+cross (velocity w) B) i) v i =
   spatialPartial (fun w=>cross (velocity w) B i) v i:=by
  simp only [PiLp.add_apply,spatialPartial]
  rw [fderiv_const_add]
 simpa only [divergence,hh] using divergence_magnetic_force v B
lemma norm_fderiv_q_le (v:Vec):‖fderiv ℝ q v‖ ≤ 1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro h
  rw [fderiv_q_apply,Real.norm_eq_abs,one_mul]
  calc
    _ ≤ ‖velocity v‖*‖h‖:=by simpa only [dot_eq_inner] using abs_real_inner_le_norm (velocity v) h
    _ ≤ ‖h‖:=mul_le_of_le_one_left (norm_nonneg h) (norm_velocity_lt_one v).le
lemma q_lipschitz (v w:Vec):|q w-q v| ≤ ‖w-v‖:=by
 have h:=(convex_univ:Convex ℝ (univ:Set Vec)).norm_image_sub_le_of_norm_fderiv_le
  (fun x _=>contDiff_q.differentiable (by simp:(1:ℕ∞ω) ≠ 0) x)
  (fun x _=>norm_fderiv_q_le x) (mem_univ v) (mem_univ w)
 simpa only [Real.norm_eq_abs,one_mul] using h
lemma norm_relativistic_projection_le (u h:Vec) (hu:‖u‖ ≤ 1):‖h-dot u h • u‖ ≤ ‖h‖:=by
 have hsq:‖h-dot u h • u‖^2=‖h‖^2-2*(dot u h)^2+(dot u h)^2*‖u‖^2:=by
  rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,← dot_eq_inner,
   dot_smul_right,dot_comm h u]
  ring
 have hu2:‖u‖^2 ≤ 1:=by nlinarith [norm_nonneg u]
 have hh:=mul_le_mul_of_nonneg_left hu2 (sq_nonneg (dot u h))
 nlinarith [norm_nonneg (h-dot u h • u),norm_nonneg h,sq_nonneg (dot u h)]
lemma norm_fderiv_velocity_le (v:Vec):‖fderiv ℝ velocity v‖ ≤ (q v)⁻¹:=by
 apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (q_pos v).le)
 intro h
 rw [fderiv_velocity_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (q_pos v))]
 exact mul_le_mul_of_nonneg_left
  (norm_relativistic_projection_le _ _ (norm_velocity_lt_one v).le)
  (inv_nonneg.mpr (q_pos v).le)
lemma velocity_local_lipschitz (v w:Vec) (hvw:‖w-v‖ ≤ q v/2):‖velocity w-velocity v‖ ≤ (2/q v)*‖w-v‖:=by
  apply (convex_closedBall v (q v/2)).norm_image_sub_le_of_norm_fderiv_le
    (fun x _=>contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) x)
    (fun x hx=>?_) (mem_closedBall_self (div_nonneg (q_pos v).le (by norm_num)))
    (by simpa only [mem_closedBall,dist_eq_norm] using hvw)
  have hb:q v/2 ≤ q x:=by
    have h:=q_lipschitz x v
    rw [norm_sub_rev] at h
    have hx':‖x-v‖ ≤ q v/2:=hx
    have hh:=(le_abs_self (q v-q x)).trans h
    linarith
  calc
    _ ≤ (q x)⁻¹:=norm_fderiv_velocity_le x
    _ ≤ (q v/2)⁻¹:=inv_anti₀ (half_pos (q_pos v)) hb
    _ = 2/q v:=by field_simp
lemma continuous_barrier {f:ℝ → ℝ} {a b R C:ℝ} (_hab:a ≤ b) (hf:ContinuousOn f (Icc a b)) (ha:f a < R) (hCR:C < R) (hstop:∀ t ∈ Icc a b,(∀ u ∈ Icc a t,f u ≤ R) → f t ≤ C):∀ t ∈ Icc a b,f t ≤ C:=by
 have hlt:∀ t ∈ Icc a b,f t < R:=by
  intro t ht
  by_contra ht'
  have hRt:R ≤ f t:=le_of_not_gt ht'
  obtain ⟨x,hx,hfx⟩:=intermediate_value_Icc ht.1 (hf.mono (Icc_subset_Icc_right ht.2)) ⟨ha.le,hRt⟩
  let S:Set ℝ:=Icc a b ∩ f ⁻¹' {R}
  have hS:IsCompact S:=isCompact_Icc.of_isClosed_subset
   (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨m,hm,hmin⟩:=hS.exists_isMinOn ⟨x,⟨⟨hx.1,hx.2.trans ht.2⟩,hfx⟩⟩ continuousOn_id
  have hall:∀ u ∈ Icc a m,f u ≤ R:=by
   intro u hu
   by_contra hu'
   have hRu:R < f u:=lt_of_not_ge hu'
   obtain ⟨y,hy,hey⟩:=intermediate_value_Icc hu.1
    (hf.mono (Icc_subset_Icc_right (hu.2.trans hm.1.2))) ⟨ha.le,hRu.le⟩
   have hyS:y ∈ S:=⟨⟨hy.1,hy.2.trans (hu.2.trans hm.1.2)⟩,hey⟩
   have hmu:m ≤ u:=(hmin hyS).trans hy.2
   have he:u=m:=le_antisymm hu.2 hmu
   have hfm:f m=R:=hm.2
   rw [he,hfm] at hRu
   exact (lt_irrefl _ hRu)
  have hb:=hstop m hm.1 hall
  have hfm:f m=R:=hm.2
  rw [hfm] at hb
  exact (not_le_of_gt hCR) hb
 intro t ht
 exact hstop t ht (fun u hu=>(hlt u ⟨hu.1,hu.2.trans ht.2⟩).le)
lemma momentum_stopping {V:ℝ → Vec} {a b ε:ℝ} (hab:a ≤ b) (hV:ContinuousOn V (Icc a b)) (hε:ε < q (V a)/2) (hb:∀ t ∈ Icc a b,(∀ u ∈ Icc a t,q (V a)/2 ≤ q (V u) ∧ q (V u) ≤ 2*q (V a)) → ‖V t-V a‖ ≤ ε):∀ t ∈ Icc a b,‖V t-V a‖ ≤ ε ∧ q (V a)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V a):=by
 have hband (u:ℝ) (hu:‖V u-V a‖ ≤ q (V a)/2):q (V a)/2 ≤ q (V u) ∧ q (V u) ≤ 2*q (V a):=by
  have h:=(q_lipschitz (V a) (V u)).trans hu
  rw [abs_le] at h
  constructor <;> linarith [q_pos (V a)]
 have hbound:=continuous_barrier hab ((hV.sub continuousOn_const).norm)
  (by simpa only [Pi.sub_apply,sub_self,norm_zero] using (half_pos (q_pos (V a)))) hε
  (fun t ht hu=>hb t ht (fun u hu'=>hband u (hu u hu')))
 intro t ht
 exact ⟨hbound t ht,hband t ((hbound t ht).trans hε.le)⟩
lemma one_le_q (v:Vec):1 ≤ q v:=by
 have:=q_sq v
 have:=q_pos v
 nlinarith [sq_nonneg ‖v‖]
def IncrementBootstrap (V:ℝ → Vec) (T M A P L:ℝ):Prop :=
 ∀ (n:ℕ) (a b:ℝ),0 ≤ a → a ≤ b → b ≤ T →
  (∀ t ∈ Icc a b,(2:ℝ)^n/8 ≤ q (V t) ∧ q (V t) ≤ 8*(2:ℝ)^n) →
  ‖V b-V a‖ ≤ M*P*Real.sqrt (b-a)+A*(b-a)*(P^2*L/(2:ℝ)^n)
lemma IncrementBootstrap.stopped_forward {V:ℝ → Vec} {T M A P L a b ε:ℝ} (H:IncrementBootstrap V T M A P L) (ha:0 ≤ a) (hab:a ≤ b) (hb:b ≤ T) (hV:ContinuousOn V (Icc a b)) (hM:0 ≤ M) (hA:0 ≤ A) (hP:0 ≤ P) (hL:0 ≤ L) (hε:ε < q (V a)/2) (hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V a) ≤ ε):∀ t ∈ Icc a b,‖V t-V a‖ ≤ ε ∧ q (V a)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V a):=by
  obtain ⟨n,hnlo,hnhi⟩:=exists_nat_pow_near (one_le_q (V a)) (by norm_num:(1:ℝ)<2)
  have hn:0 < (2:ℝ)^n:=by positivity
  have hq:q (V a) ≤ 2*(2:ℝ)^n:=by
    rw [pow_succ] at hnhi
    nlinarith
  apply momentum_stopping hab hV hε
  intro t ht htband
  have hta:=ht.1
  have htb:=ht.2
  have hqa:=q_pos (V a)
  have hband:∀ u ∈ Icc a t,(2:ℝ)^n/8 ≤ q (V u) ∧ q (V u) ≤ 8*(2:ℝ)^n:=by
    intro u hu
    have hu':=htband u hu
    constructor <;> nlinarith
  have Ht:=H n a t ha ht.1 (ht.2.trans hb) hband
  have hrat:1/(2:ℝ)^n ≤ 2/q (V a):=by
    apply (div_le_div_iff₀ hn (q_pos (V a))).mpr
    nlinarith
  have hfirst:M*P*Real.sqrt (t-a) ≤ M*P*Real.sqrt (b-a) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (mul_nonneg hM hP)
  have hsecond:A*(t-a)*(P^2*L/(2:ℝ)^n) ≤ 2*A*(b-a)*P^2*L/q (V a):=by
    calc
      _ = (A*(t-a)*P^2*L)*(1/(2:ℝ)^n):=by ring
      _ ≤ (A*(t-a)*P^2*L)*(2/q (V a)) :=
        mul_le_mul_of_nonneg_left hrat (by positivity)
      _ ≤ (A*(b-a)*P^2*L)*(2/q (V a)):=by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hA) (sq_nonneg P)) hL
      _ = _:=by ring
  exact (Ht.trans (add_le_add hfirst hsecond)).trans hstep
lemma IncrementBootstrap.velocity_stopped_forward {V:ℝ → Vec} {T M A P L a b ε:ℝ} (H:IncrementBootstrap V T M A P L) (ha:0 ≤ a) (hab:a ≤ b) (hb:b ≤ T) (hV:ContinuousOn V (Icc a b)) (hM:0 ≤ M) (hA:0 ≤ A) (hP:0 ≤ P) (hL:0 ≤ L) (hε:ε < q (V a)/2) (hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V a) ≤ ε):∀ t ∈ Icc a b,‖V t-V a‖ ≤ ε ∧ ‖velocity (V t)-velocity (V a)‖ ≤ 2*ε/q (V a) ∧ q (V a)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V a):=by
  intro t ht
  have hqa:=q_pos (V a)
  have hs:=H.stopped_forward ha hab hb hV hM hA hP hL hε hstep t ht
  refine ⟨hs.1,?_,hs.2⟩
  calc
    _ ≤ (2/q (V a))*‖V t-V a‖:=velocity_local_lipschitz _ _ (hs.1.trans hε.le)
    _ ≤ (2/q (V a))*ε:=mul_le_mul_of_nonneg_left hs.1 (by positivity)
    _ = _:=by ring
lemma trace_prod_diagonal {E F:Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (L:(E × F) →ₗ[ℝ] E × F):LinearMap.trace ℝ (E × F) L=LinearMap.trace ℝ E ((LinearMap.fst ℝ E F).comp (L.comp (LinearMap.inl ℝ E F)))+LinearMap.trace ℝ F ((LinearMap.snd ℝ E F).comp (L.comp (LinearMap.inr ℝ E F))):=by
  have heq:L=(LinearMap.inl ℝ E F).comp ((LinearMap.fst ℝ E F).comp L) +
      (LinearMap.inr ℝ E F).comp ((LinearMap.snd ℝ E F).comp L):=by
    ext z <;> simp
  calc
    _ = LinearMap.trace ℝ (E × F) ((LinearMap.inl ℝ E F).comp ((LinearMap.fst ℝ E F).comp L)) +
        LinearMap.trace ℝ (E × F) ((LinearMap.inr ℝ E F).comp ((LinearMap.snd ℝ E F).comp L)):=by
      conv_lhs=>rw [heq,map_add]
    _ = _:=congrArg₂ (·+·)
      (LinearMap.trace_comp_comm' (LinearMap.inl ℝ E F) ((LinearMap.fst ℝ E F).comp L)).symm
      (LinearMap.trace_comp_comm' (LinearMap.inr ℝ E F) ((LinearMap.snd ℝ E F).comp L)).symm
lemma trace_fderiv_eq_divergence {F:Vec → Vec} {x:Vec} (hF:DifferentiableAt ℝ F x):LinearMap.trace ℝ Vec (fderiv ℝ F x).toLinearMap=divergence F x:=by
 rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
 unfold Matrix.trace divergence spatialPartial
 apply Finset.sum_congr rfl
 intro i _
 have hd:=(PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).hasFDerivAt.comp x hF.hasFDerivAt
 have hd':fderiv ℝ (fun y=>F y i) x=(PiLp.proj 2 (𝕜:=ℝ) (fun _:Fin 3=>ℝ) i).comp (fderiv ℝ F x):=hd.fderiv
 rw [hd']
 simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,
  OrthonormalBasis.coe_toBasis_repr_apply,OrthonormalBasis.coe_toBasis,
  EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
  ContinuousLinearMap.comp_apply,ContinuousLinearMap.coe_coe,PiLp.proj_apply]
 rfl
def lorentzPhase (E B:Vec → Vec) (z:Phase):Phase :=
 (velocity z.2,E z.1+cross (velocity z.2) (B z.1))
lemma trace_lorentzPhase {E B:Vec → Vec} (hE:Differentiable ℝ E) (hB:Differentiable ℝ B) (z:Phase):LinearMap.trace ℝ Phase (fderiv ℝ (lorentzPhase E B) z).toLinearMap=0:=by
 have hF:DifferentiableAt ℝ (lorentzPhase E B) z:=by
  exact (contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) z.2 |>.comp z differentiableAt_snd).prodMk
   (((hE z.1).comp z differentiableAt_fst).add
    ((contDiff_cross.differentiable (by simp:(1:ℕ∞ω) ≠ 0) _).comp z
     ((contDiff_velocity.differentiable (by simp:(1:ℕ∞ω) ≠ 0) z.2 |>.comp z differentiableAt_snd).prodMk
      ((hB z.1).comp z differentiableAt_fst))))
 let D:=fderiv ℝ (lorentzPhase E B) z
 have hleft:(LinearMap.fst ℝ Vec Vec).comp (D.toLinearMap.comp (LinearMap.inl ℝ Vec Vec))=0:=by
  have hd:=hF.hasFDerivAt.fst.comp (f:=fun x:Vec=>(x,z.2)) z.1
   ((hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1))
  have hc:HasFDerivAt (fun _:Vec=>velocity z.2) (0:Vec →L[ℝ] Vec) z.1:=hasFDerivAt_const _ _
  have hh:=hd.unique hc
  exact congrArg ContinuousLinearMap.toLinearMap hh
 have hright:(LinearMap.snd ℝ Vec Vec).comp (D.toLinearMap.comp (LinearMap.inr ℝ Vec Vec)) =
   (fderiv ℝ (fun v=>E z.1+cross (velocity v) (B z.1)) z.2).toLinearMap:=by
  have hd:=hF.hasFDerivAt.snd.comp (f:=fun v:Vec=>(z.1,v)) z.2
   ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  exact congrArg ContinuousLinearMap.toLinearMap hd.fderiv.symm
 rw [trace_prod_diagonal,hleft,hright,map_zero,zero_add,
  trace_fderiv_eq_divergence ((contDiff_lorentz (E z.1) (B z.1)).differentiable
   (by simp:(1:ℕ∞ω) ≠ 0) z.2)]
 exact divergence_lorentz z.2 (E z.1) (B z.1)
lemma exists_bounded_ode_on_Icc {H:Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H] {f:ℝ × H → H} {a b t₀ L:ℝ} (hab:a ≤ b) (ht₀:t₀ ∈ Icc a b) (hL:0 ≤ L) (hf:ContDiffOn ℝ 1 f (Icc a b ×ˢ (univ:Set H))) (hb:∀ t ∈ Icc a b,∀ z,‖f (t,z)‖ ≤ L) (z₀:H):∃ α:ℝ → H,α t₀=z₀ ∧ ∀ t ∈ Icc a b,HasDerivWithinAt α (f (t,α t)) (Icc a b) t:=by
  let R:ℝ≥0:=⟨L*(b-a),mul_nonneg hL (sub_nonneg.mpr hab)⟩
  have hsub:Icc a b ×ˢ closedBall z₀ (R:ℝ) ⊆ Icc a b ×ˢ (univ:Set H) :=
    prod_mono_right (subset_univ _)
  obtain ⟨K,hK⟩:=(hf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc a b).prod (convex_closedBall z₀ (R:ℝ)))
    (isCompact_Icc.prod (isCompact_closedBall z₀ (R:ℝ)))
  have hpic:IsPicardLindelof (fun t z=>f (t,z)) ⟨t₀,ht₀⟩ z₀ R 0 ⟨L,hL⟩ K:=by
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht
      apply LipschitzOnWith.of_dist_le_mul
      intro z hz w hw
      simpa using hK.dist_le_mul (t,z) (show (t,z) ∈ Icc a b ×ˢ closedBall z₀ (R:ℝ) from ⟨ht,hz⟩)
        (t,w) (show (t,w) ∈ Icc a b ×ˢ closedBall z₀ (R:ℝ) from ⟨ht,hw⟩)
    · intro z _
      exact hf.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
        (fun t ht=>⟨ht,mem_univ z⟩)
    · intro t ht z _
      exact hb t ht z
    · change L*max (b-t₀) (t₀-a) ≤ (R:ℝ)-0
      simp only [sub_zero]
      exact mul_le_mul_of_nonneg_left (max_le (by linarith [ht₀.1]) (by linarith [ht₀.2])) hL
  exact hpic.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
def cutLorentz (E B:Field) (χ:Vec → ℝ) (p:ℝ × Phase):Phase :=
 (velocity p.2.2,χ p.2.1 • (E (p.1,p.2.1)+cross (velocity p.2.2) (B (p.1,p.2.1))))
def physicalElectricKernel (r:ℝ) (n u b:Vec):Vec :=
  ((1-dot u u)/(r^2*(1-dot n u)^3)) • (n-u) +
    (r*(1-dot n u)^3)⁻¹ • ((dot n b) • (n-u)-(1-dot n u) • b)
lemma IncrementBootstrap.reflect {V:ℝ → Vec} {T M A P L:ℝ} (H:IncrementBootstrap V T M A P L):IncrementBootstrap (fun t=>V (T-t)) T M A P L:=by
 intro n a b ha hab hb hband
 have h:=H n (T-b) (T-a) (by linarith) (by linarith) (by linarith)
  (by
   intro t ht
   have hh:=hband (T-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
   simpa only [sub_sub_cancel] using hh)
 have he:T-(T-a)=a:=by ring
 have he':T-(T-b)=b:=by ring
 have hd:(T-a)-(T-b)=b-a:=by ring
 simpa only [he,he',hd,norm_sub_rev] using h
lemma IncrementBootstrap.velocity_stopped_backward {V:ℝ → Vec} {T M A P L a b ε:ℝ} (H:IncrementBootstrap V T M A P L) (ha:0 ≤ a) (hab:a ≤ b) (hb:b ≤ T) (hV:ContinuousOn V (Icc a b)) (hM:0 ≤ M) (hA:0 ≤ A) (hP:0 ≤ P) (hL:0 ≤ L) (hε:ε < q (V b)/2) (hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V b) ≤ ε):∀ t ∈ Icc a b,‖V t-V b‖ ≤ ε ∧ ‖velocity (V t)-velocity (V b)‖ ≤ 2*ε/q (V b) ∧ q (V b)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V b):=by
 have he:T-(T-b)=b:=by ring
 have hd:(T-a)-(T-b)=b-a:=by ring
 have hcont:ContinuousOn (fun t=>V (T-t)) (Icc (T-b) (T-a)) :=
  hV.comp (continuous_const.sub continuous_id).continuousOn
   (fun t ht=>⟨by linarith [ht.2],by linarith [ht.1]⟩)
 have hh:=H.reflect.velocity_stopped_forward (a:=T-b) (b:=T-a)
  (by linarith) (by linarith) (by linarith) hcont hM hA hP hL
  (by simpa only [he] using hε) (by simpa only [he,hd] using hstep)
 intro t ht
 have hht:=hh (T-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
 have het:T-(T-t)=t:=by ring
 simpa only [he,het] using hht
lemma stopping_modulus_mono {M A P L q l l':ℝ} (hM:0≤M) (hA:0≤A) (hP:0≤P) (hL:0≤L) (hq:0≤q) (hll:l≤l'):M*P*Real.sqrt l+2*A*l*P^2*L/q ≤ M*P*Real.sqrt l'+2*A*l'*P^2*L/q:=by
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hll) (mul_nonneg hM hP)
  · apply div_le_div_of_nonneg_right _ hq
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hll (by positivity))
        (sq_nonneg P)) hL
lemma IncrementBootstrap.velocity_stopped_about {V:ℝ → Vec} {T M A P L a b r ε:ℝ} (H:IncrementBootstrap V T M A P L) (ha:0 ≤ a) (hb:b ≤ T) (hr:r ∈ Icc a b) (hV:ContinuousOn V (Icc a b)) (hM:0 ≤ M) (hA:0 ≤ A) (hP:0 ≤ P) (hL:0 ≤ L) (hε:ε < q (V r)/2) (hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V r) ≤ ε):∀ t ∈ Icc a b,‖V t-V r‖ ≤ ε ∧ ‖velocity (V t)-velocity (V r)‖ ≤ 2*ε/q (V r) ∧ q (V r)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V r):=by
  intro t ht
  by_cases htr:r≤t
  · apply H.velocity_stopped_forward (ha.trans hr.1) hr.2 hb
      (hV.mono (Icc_subset_Icc hr.1 le_rfl)) hM hA hP hL hε
      ((stopping_modulus_mono hM hA hP hL (q_pos (V r)).le (by linarith [hr.1])).trans hstep)
      t ⟨htr,ht.2⟩
  · apply H.velocity_stopped_backward ha hr.1 (hr.2.trans hb)
      (hV.mono (Icc_subset_Icc le_rfl hr.2)) hM hA hP hL hε
      ((stopping_modulus_mono hM hA hP hL (q_pos (V r)).le (by linarith [hr.2])).trans hstep)
      t ⟨ht.1,le_of_not_ge htr⟩
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma det_time_triangular (L:(ℝ × E) →ₗ[ℝ] (ℝ × E)) (hL:(LinearMap.fst ℝ ℝ E).comp L=LinearMap.fst ℝ ℝ E):L.det=((LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inr ℝ ℝ E))).det:=by
  classical
  let b:=Module.Basis.singleton Unit ℝ
  let c:=Module.finBasis ℝ E
  let C:=(LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inl ℝ ℝ E))
  let D:=(LinearMap.snd ℝ ℝ E).comp (L.comp (LinearMap.inr ℝ ℝ E))
  have hf (z:ℝ × E):(L z).1=z.1:=LinearMap.congr_fun hL z
  have hm:LinearMap.toMatrix (b.prod c) (b.prod c) L =
      Matrix.fromBlocks 1 0 (LinearMap.toMatrix b c C) (LinearMap.toMatrix c c D):=by
    ext (i | i) (j | j)
    · simp [LinearMap.toMatrix,b,hf]
    · simp [LinearMap.toMatrix,b,hf]
    · simp [LinearMap.toMatrix,C]
    · simp [LinearMap.toMatrix,D]
  rw [← LinearMap.det_toMatrix (b.prod c),hm,Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_one,one_mul,LinearMap.det_toMatrix]
end
def lorentzField (E B:Field) (z:ℝ × Phase):Phase :=
 lorentzPhase (fun x=>E (z.1,x)) (fun x=>B (z.1,x)) z.2
abbrev Sphere:=sphere (0:Vec) 1
abbrev sphereMeasure:Measure Sphere:=(volume:Measure Vec).toSphere
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
def spaceDerivative (f:ℝ × E → E) (z:ℝ × E):E →L[ℝ] E :=
 fderiv ℝ (fun x=>f (z.1,x)) z.2
lemma hasFDerivAt_time_slice {f:ℝ × E → E} {T:ℝ} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set E))) {t:ℝ} (ht:t ∈ Icc 0 T) (x:E):HasFDerivAt (fun y=>f (t,y)) ((fderivWithin ℝ f (Icc 0 T ×ˢ (univ:Set E)) (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ E)) x:=by
 have hh:=(hf.differentiableOn (by norm_num) (t,x) ⟨ht,mem_univ x⟩).hasFDerivWithinAt
 exact hh.comp_hasFDerivAt x ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
  (Filter.Eventually.of_forall (fun _=>⟨ht,mem_univ _⟩))
lemma contDiffOn_spaceDerivative {f:ℝ × E → E} {T:ℝ} (hT:0 < T) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))):ContDiffOn ℝ 1 (spaceDerivative f) (Icc 0 T ×ˢ (univ:Set E)):=by
 have hu:UniqueDiffOn ℝ (Icc 0 T ×ˢ (univ:Set E)) :=
  (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
 have hh:=(hf.fderivWithin hu (m:=1) (by norm_num)).clm_comp
  (contDiffOn_const (c:=ContinuousLinearMap.inr ℝ ℝ E))
 apply hh.congr
 intro z hz
 exact (hasFDerivAt_time_slice (hf.of_le (by norm_num)) hz.1 z.2).fderiv
def withinVariationalField (f:ℝ × E → E) (χ:(E →L[ℝ] E) → ℝ) (z:ℝ × (E × (E →L[ℝ] E))):E × (E →L[ℝ] E) :=
 (f (z.1,z.2.1),χ z.2.2 • (spaceDerivative f (z.1,z.2.1)).comp z.2.2)
lemma contDiffOn_withinVariationalField {f:ℝ × E → E} {χ:(E →L[ℝ] E) → ℝ} {T:ℝ} (hT:0 < T) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) (hχ:ContDiff ℝ 1 χ):ContDiffOn ℝ 1 (withinVariationalField f χ) (Icc 0 T ×ˢ (univ:Set (E × (E →L[ℝ] E)))):=by
 have hp:ContDiff ℝ 1 (fun z:ℝ × (E × (E →L[ℝ] E))=>(z.1,z.2.1)) :=
  contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
 have hm:MapsTo (fun z:ℝ × (E × (E →L[ℝ] E))=>(z.1,z.2.1))
   (Icc 0 T ×ˢ (univ:Set (E × (E →L[ℝ] E)))) (Icc 0 T ×ˢ (univ:Set E)) :=
  fun _ h=>⟨h.1,mem_univ _⟩
 exact ((hf.of_le (by norm_num)).comp hp.contDiffOn hm).prodMk
  (((hχ.comp (contDiff_snd.comp contDiff_snd)).contDiffOn).smul
   (((contDiffOn_spaceDerivative hT hf).comp hp.contDiffOn hm).clm_comp
    (contDiff_snd.comp contDiff_snd).contDiffOn))
omit [NormedSpace ℝ E] in
lemma continuousOn_time_label_of_lipschitz {F:Type*} [PseudoMetricSpace F] {α:E → ℝ → F} {J:Set ℝ} {S:Set E} {L:ℝ≥0} (hc:∀ x ∈ S,ContinuousOn (α x) J) (hl:∀ t ∈ J,LipschitzOnWith L (α · t) S):ContinuousOn (fun z:ℝ × E=>α z.2 z.1) (J ×ˢ S):=by
  intro z hz
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,htime⟩:=Metric.continuousWithinAt_iff.mp (hc z.2 hz.2 z.1 hz.1) (ε/2) (by positivity)
  refine ⟨min δ (ε/(2*((L:ℝ)+1))),lt_min hδ (by positivity),?_⟩
  intro y hy hdist
  have hd₁:dist y.1 z.1 < δ :=
    (le_max_left _ _).trans_lt ((show max (dist y.1 z.1) (dist y.2 z.2) < _ from hdist).trans_le (min_le_left _ _))
  have hd₂:dist y.2 z.2 < ε/(2*((L:ℝ)+1)) :=
    (le_max_right _ _).trans_lt ((show max (dist y.1 z.1) (dist y.2 z.2) < _ from hdist).trans_le (min_le_right _ _))
  have hx:(L:ℝ)*dist y.2 z.2 < ε/2:=by
    have hh:=(lt_div_iff₀ (show 0 < 2*((L:ℝ)+1) by positivity)).mp hd₂
    nlinarith [dist_nonneg (x:=y.2) (y:=z.2)]
  exact (dist_triangle _ (α z.2 y.1) _).trans_lt
    (add_lt_add_of_le_of_lt ((hl y.1 hy.1).dist_le_mul y.2 hy.2 z.2 hz.2)
      (htime hy.1 hd₁) |>.trans_le (by linarith))
lemma hasStrictFDerivAt_time_flow {f:ℝ × E → E} {α:E → ℝ → E} {A:E → ℝ → (E →L[ℝ] E)} {T r:ℝ} {x₀ x:E} {t:ℝ} (hf:ContinuousOn f (Icc 0 T ×ˢ (univ:Set E))) (hαc:ContinuousOn (fun z:ℝ × E=>α z.2 z.1) (Icc 0 T ×ˢ ball x₀ r)) (hAc:ContinuousOn (fun z:ℝ × E=>A z.2 z.1) (Icc 0 T ×ˢ ball x₀ r)) (hαd:∀ y ∈ ball x₀ r,∀ s ∈ Icc 0 T,HasDerivWithinAt (α y) (f (s,α y s)) (Icc 0 T) s) (hAd:∀ s ∈ Icc 0 T,∀ y ∈ ball x₀ r,HasFDerivAt (α · s) (A y s) y) (ht:t ∈ Ioo 0 T) (hx:x ∈ ball x₀ r):HasStrictFDerivAt (fun z:ℝ × E=>α z.2 z.1) ((ContinuousLinearMap.toSpanSingleton ℝ (f (t,α x t))).coprod (A x t)) (t,x):=by
  have hn:Icc 0 T ×ˢ ball x₀ r ∈ 𝓝 (t,x) :=
    prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) (isOpen_ball.mem_nhds hx)
  have hni:Ioo 0 T ×ˢ ball x₀ r ∈ 𝓝 (t,x) :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht,hx⟩
  have hfc:ContinuousAt (fun z:ℝ × E=>f (z.1,α z.2 z.1)) (t,x):=by
    apply (hf.comp (continuousOn_fst.prodMk hαc) (fun z hz=>⟨hz.1,mem_univ _⟩)).continuousAt hn
  apply hasStrictFDerivAt_uncurry_coprod (f:=fun s y=>α y s) (u:=(t,x))
    (f₁:=fun s y=>ContinuousLinearMap.toSpanSingleton ℝ (f (s,α y s)))
    (f₂:=fun s y=>A y s)
  · filter_upwards [hni] with z hz
    exact ((hαd z.2 hz.2 z.1 (Ioo_subset_Icc_self hz.1)).hasDerivAt
      (Icc_mem_nhds hz.1.1 hz.1.2)).hasFDerivAt
  · filter_upwards [hn] with z hz
    exact hAd z.1 hz.1 z.2 hz.2
  · exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜:=ℝ) (E:=E)).continuous.continuousAt.comp hfc
  · exact hAc.continuousAt hn
end
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
lemma withinVariationalField_bounded {f:ℝ × E → E} {T L K:ℝ} (hL:0 ≤ L) (hK:0 ≤ K) (hb:∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) (hd:∀ t ∈ Icc 0 T,∀ x,‖spaceDerivative f (t,x)‖ ≤ K) (χ:ContDiffBump (0:E →L[ℝ] E)) {t:ℝ} (ht:t ∈ Icc 0 T) (z:E × (E →L[ℝ] E)):‖withinVariationalField f χ (t,z)‖ ≤ max L (K*χ.rOut):=by
  change max ‖f (t,z.1)‖ ‖χ z.2 • (spaceDerivative f (t,z.1)).comp z.2‖ ≤ _
  refine max_le ((hb t ht _).trans (le_max_left _ _)) ?_
  by_cases hz:χ z.2=0
  · simp only [hz,zero_smul,norm_zero]
    exact hL.trans (le_max_left _ _)
  have hnorm:‖z.2‖ ≤ χ.rOut:=by
    have hh:z.2 ∈ Metric.ball 0 χ.rOut:=by rwa [← χ.support_eq]
    exact (show ‖z.2‖ < χ.rOut by simpa only [Metric.mem_ball,dist_zero_right] using hh).le
  calc
    _ = χ z.2*‖(spaceDerivative f (t,z.1)).comp z.2‖:=by rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    _ ≤ ‖(spaceDerivative f (t,z.1)).comp z.2‖:=mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    _ ≤ ‖spaceDerivative f (t,z.1)‖*‖z.2‖:=ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K*χ.rOut:=mul_le_mul (hd t ht _) hnorm (norm_nonneg _) hK
    _ ≤ _:=le_max_right _ _
lemma exists_within_variational_flow {f:ℝ × E → E} {T L K:ℝ} (hT:0 < T) (hL:0 ≤ L) (hK:0 ≤ K) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) (hb:∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) (hd:∀ t ∈ Icc 0 T,∀ x,‖spaceDerivative f (t,x)‖ ≤ K) (x₀:E):∃ α:E → ℝ → E,∃ A:E → ℝ → (E →L[ℝ] E),∃ L':ℝ≥0,(∀ x ∈ closedBall x₀ (1/2:ℝ),α x 0=x ∧ A x 0=ContinuousLinearMap.id ℝ E ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (A x) ((spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧ ∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ (L*T+1/2)) ∧ ∀ t ∈ Icc 0 T,LipschitzOnWith L' (α · t) (closedBall x₀ (1/2:ℝ)) ∧ LipschitzOnWith L' (A · t) (closedBall x₀ (1/2:ℝ)):=by
  let χ:ContDiffBump (0:E →L[ℝ] E) :=
    ⟨Real.exp (K*T)+1,Real.exp (K*T)+2,by positivity,by linarith⟩
  let M:=max L (K*χ.rOut)
  let z₀:E × (E →L[ℝ] E):=(x₀,ContinuousLinearMap.id ℝ E)
  obtain ⟨β,L',hβ,hLip⟩:=exists_bounded_picard_flow hT.le
    (hL.trans (le_max_left L (K*χ.rOut)))
    (contDiffOn_withinVariationalField hT hf χ.contDiff)
    (fun _ ht z=>withinVariationalField_bounded hL hK hb hd χ ht z) z₀
  let α:E → ℝ → E:=fun x t=>(β (x,ContinuousLinearMap.id ℝ E) t).1
  let A:E → ℝ → (E →L[ℝ] E):=fun x t=>(β (x,ContinuousLinearMap.id ℝ E) t).2
  have hmem {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)):(x,ContinuousLinearMap.id ℝ E) ∈ closedBall z₀ (1/2:ℝ):=by
    simpa only [z₀,Metric.mem_closedBall,Prod.dist_eq,dist_self,max_eq_left (dist_nonneg:0 ≤ dist x x₀)] using hx
  have hα₀ {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)):α x 0=x :=
    congrArg Prod.fst (hβ _ (hmem hx)).1
  have hA₀ {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)):A x 0=ContinuousLinearMap.id ℝ E :=
    congrArg Prod.snd (hβ _ (hmem hx)).1
  have hαd {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T):HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t :=
    ((hβ _ (hmem hx)).2 t ht).fst
  have hAd {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T):HasDerivWithinAt (A x) (χ (A x t) • (spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t :=
    ((hβ _ (hmem hx)).2 t ht).snd
  have hAbound {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
      ‖A x t‖ ≤ Real.exp (K*T):=by
    have hh:=norm_le_gronwallBound_of_norm_deriv_right_le
      (HasDerivWithinAt.continuousOn (fun t ht=>hAd hx ht))
      (fun t ht=>(hAd hx (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (δ:=1) (K:=K) (ε:=0)
      (by rw [hA₀ hx]; exact ContinuousLinearMap.norm_id_le)
      (fun t ht=>by
        rw [norm_smul,Real.norm_of_nonneg χ.nonneg,add_zero]
        calc
          _ ≤ ‖(spaceDerivative f (t,α x t)).comp (A x t)‖:=mul_le_of_le_one_left (norm_nonneg _) χ.le_one
          _ ≤ ‖spaceDerivative f (t,α x t)‖*‖A x t‖:=ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ K*‖A x t‖:=mul_le_mul_of_nonneg_right (hd t (Ico_subset_Icc_self ht) _) (norm_nonneg _)) t ht
    rw [gronwallBound_ε0,one_mul,sub_zero] at hh
    exact hh.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hK))
  have hone {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
      χ (A x t)=1:=by
    apply χ.one_of_mem_closedBall
    simp only [Metric.mem_closedBall,dist_zero_right]
    exact (hAbound hx ht).trans (by dsimp [χ]; linarith)
  refine ⟨α,A,L',?_,?_⟩
  · intro x hx
    refine ⟨hα₀ hx,hA₀ hx,(fun _ ht=>hαd hx ht),?_,?_⟩
    · intro t ht
      simpa only [hone hx ht,one_smul] using hAd hx ht
    · intro t ht
      have hl:LipschitzOnWith ⟨L,hL⟩ (α x) (Icc 0 T) :=
        (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
          (fun s hs=>hαd hx hs) (fun s _=>by exact_mod_cast hb s (by assumption) (α x s))
      have hh:=hl.dist_le_mul t ht 0 (show 0 ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
      rw [hα₀ hx,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh
      change dist (α x t) x₀ ≤ L*T+1/2
      exact (dist_triangle _ x _).trans (add_le_add
        (hh.trans (mul_le_mul_of_nonneg_left ht.2 hL)) hx)
  · intro t ht
    constructor
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact (le_max_left _ _).trans (by
        simpa [Prod.dist_eq] using (hLip t ht).dist_le_mul _ (hmem hx) _ (hmem hy))
    · apply LipschitzOnWith.of_dist_le_mul
      intro x hx y hy
      exact (le_max_right _ _).trans (by
        simpa [Prod.dist_eq] using (hLip t ht).dist_le_mul _ (hmem hx) _ (hmem hy))
lemma hasFDerivAt_within_variational_flow {f:ℝ × E → E} {x₀:E} {r R T:ℝ} (hT:0 < T) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) {α:E → ℝ → E} {A:E → ℝ → (E →L[ℝ] E)} {L:ℝ≥0} (hsol:∀ x ∈ closedBall x₀ r,α x 0=x ∧ A x 0=ContinuousLinearMap.id ℝ E ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (A x) ((spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧ ∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ R) (hLip:∀ t ∈ Icc 0 T,LipschitzOnWith L (α · t) (closedBall x₀ r)) {x:E} (hx:x ∈ ball x₀ r) {t:ℝ} (ht:t ∈ Icc 0 T):HasFDerivAt (fun y=>α y t) (A x t) x:=by
  have hx':=ball_subset_closedBall hx
  have hdf:=contDiffOn_spaceDerivative hT hf
  have hsub:Icc 0 T ×ˢ closedBall x₀ R ⊆ Icc 0 T ×ˢ (univ:Set E) :=
    prod_mono Subset.rfl (subset_univ _)
  obtain ⟨LD,hLD⟩:=(hdf.mono hsub).exists_lipschitzOnWith (by norm_num)
    ((convex_Icc 0 T).prod (convex_closedBall x₀ R)) (isCompact_Icc.prod (isCompact_closedBall x₀ R))
  obtain ⟨M,hM⟩:=(isCompact_Icc.prod (isCompact_closedBall x₀ R)).bddAbove_image
    (hdf.continuousOn.mono hsub).norm
  have hLDslice (s:ℝ) (hs:s ∈ Icc 0 T):LipschitzOnWith LD (spaceDerivative f ∘ (fun x=>(s,x))) (closedBall x₀ R):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Function.comp_apply,Prod.dist_eq,dist_self,max_eq_right (dist_nonneg:0 ≤ dist x y)]
      using hLD.dist_le_mul (s,x) ⟨hs,hx⟩ (s,y) ⟨hs,hy⟩
  let K:=max 1 M
  have hK:0 < K:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C:ℝ:=((LD:ℝ)*(L:ℝ)^2)/K*(Real.exp (K*t)-1)
  have hC:0 ≤ C:=by
    dsimp [C]
    exact mul_nonneg (div_nonneg (mul_nonneg LD.2 (sq_nonneg _)) hK.le)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hK.le ht.1)))
  apply hasFDerivAt_of_quadratic_bound hC
  filter_upwards [closedBall_mem_nhds_of_mem hx] with y hy
  have hxs:=hsol x hx'
  have hys:=hsol y hy
  have hdα (z:E) (hz:z ∈ closedBall x₀ r) (s:ℝ) (hs:s ∈ Ico 0 T):HasDerivWithinAt (α z) (f (s,α z s)) (Ici s) s :=
    ((hsol z hz).2.2.1 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hdA (s:ℝ) (hs:s ∈ Ico 0 T):HasDerivWithinAt (A x) ((spaceDerivative f (s,α x s)).comp (A x s)) (Ici s) s :=
    (hxs.2.2.2.1 s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin
      (Icc_mem_nhdsGE_of_mem hs)
  have hb:=variational_remainder_bound (f:=fun t x=>f (t,x))
    (D:=fun s=>spaceDerivative f (s,α x s))
    (HasDerivWithinAt.continuousOn hxs.2.2.1)
    (HasDerivWithinAt.continuousOn hys.2.2.1)
    (HasDerivWithinAt.continuousOn hxs.2.2.2.1)
    (hdα x hx') (hdα y hy) hdA
    (v:=y-x) (K:=K) (ε:=(LD:ℝ)*(L:ℝ)^2*‖y-x‖^2)
    (by simp [hxs.1,hys.1,hxs.2.1])
    (fun s hs=>(hM ⟨(s,α x s),⟨Ico_subset_Icc_self hs,hxs.2.2.2.2 s (Ico_subset_Icc_self hs)⟩,rfl⟩).trans (le_max_right _ _))
    (fun s hs=>?_)
  · have hb':=hb t ht
    apply hb'.trans_eq
    rw [gronwallBound_of_K_ne_0 hK.ne']
    dsimp [C]
    ring_nf
  · have hTaylor:=taylor_bound_lipschitz_derivative
      (convex_closedBall x₀ R)
      (fun z _=>(hasFDerivAt_time_slice (hf.of_le (by norm_num)) (Ico_subset_Icc_self hs) z).differentiableAt)
      (hLDslice s (Ico_subset_Icc_self hs)) (hxs.2.2.2.2 s (Ico_subset_Icc_self hs)) (hys.2.2.2.2 s (Ico_subset_Icc_self hs))
    apply hTaylor.trans
    have hn:=(hLip s (Ico_subset_Icc_self hs)).norm_sub_le hy hx'
    have hsq:‖α y s-α x s‖^2 ≤ ((L:ℝ)*‖y-x‖)^2 :=
      sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.2 (norm_nonneg _)) |>.mpr hn
    calc
      _ ≤ (LD:ℝ)*((L:ℝ)*‖y-x‖)^2:=mul_le_mul_of_nonneg_left hsq LD.2
      _ = _:=by ring
lemma flow_injOn_of_within_ode {f:ℝ × E → E} {x₀:E} {r R T:ℝ} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set E))) {α:E → ℝ → E} (hinit:∀ x ∈ closedBall x₀ r,α x 0=x) (hder:∀ x ∈ closedBall x₀ r,∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) (hrange:∀ x ∈ closedBall x₀ r,∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ R) {t:ℝ} (ht:t ∈ Icc 0 T):Set.InjOn (fun x=>α x t) (closedBall x₀ r):=by
 obtain ⟨K,hK⟩:=(hf.mono (prod_mono Subset.rfl (subset_univ (closedBall x₀ R)))).exists_lipschitzOnWith
  (by norm_num) ((convex_Icc 0 T).prod (convex_closedBall x₀ R))
  (isCompact_Icc.prod (isCompact_closedBall x₀ R))
 have hKslice (s:ℝ) (hs:s ∈ Icc 0 T):LipschitzOnWith K (fun x=>f (s,x)) (closedBall x₀ R):=by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg:0 ≤ dist x y)]
   using hK.dist_le_mul (s,x) ⟨hs,hx⟩ (s,y) ⟨hs,hy⟩
 have hsub:Icc 0 t ⊆ Icc 0 T:=Icc_subset_Icc le_rfl ht.2
 have hd (x:E) (hx:x ∈ closedBall x₀ r) (s:ℝ) (hs:s ∈ Ioc 0 t):HasDerivWithinAt (α x) (f (s,α x s)) (Iic s) s :=
  ((hder x hx s (hsub (Ioc_subset_Icc_self hs))).mono hsub).mono_of_mem_nhdsWithin
   (Icc_mem_nhdsLE_of_mem hs)
 intro x hx y hy heq
 have hu:=ODE_solution_unique_of_mem_Icc_left
  (v:=fun s x=>f (s,x)) (s:=fun _=>closedBall x₀ R)
  (fun s hs=>hKslice s (hsub (Ioc_subset_Icc_self hs)))
  ((HasDerivWithinAt.continuousOn (hder x hx)).mono hsub) (hd x hx)
  (fun s hs=>hrange x hx s (hsub (Ioc_subset_Icc_self hs)))
  ((HasDerivWithinAt.continuousOn (hder y hy)).mono hsub) (hd y hy)
  (fun s hs=>hrange y hy s (hsub (Ioc_subset_Icc_self hs))) heq (show 0 ∈ Icc 0 t from ⟨le_rfl,ht.1⟩)
 simpa [hinit x hx,hinit y hy] using hu
lemma exists_bounded_within_variational_flow {f:ℝ × E → E} {T L:ℝ} (hT:0 < T) (hL:0 ≤ L) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) (hb:∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) (x₀:E):∃ α:E → ℝ → E,∃ A:E → ℝ → (E →L[ℝ] E),∃ L':ℝ≥0,(∀ x ∈ closedBall x₀ (1/2:ℝ),α x 0=x ∧ A x 0=ContinuousLinearMap.id ℝ E ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (A x) ((spaceDerivative f (t,α x t)).comp (A x t)) (Icc 0 T) t) ∧ ∀ t ∈ Icc 0 T,α x t ∈ closedBall x₀ (L*T+1/2)) ∧ ∀ t ∈ Icc 0 T,LipschitzOnWith L' (α · t) (closedBall x₀ (1/2:ℝ)) ∧ LipschitzOnWith L' (A · t) (closedBall x₀ (1/2:ℝ)):=by
  let χ:ContDiffBump x₀:=⟨L*T+1,L*T+2,by positivity,by linarith⟩
  let g:ℝ × E → E:=fun z=>χ z.2 • f z
  have hg:ContDiffOn ℝ 2 g (Icc 0 T ×ˢ (univ:Set E)) :=
    (χ.contDiff.comp contDiff_snd).contDiffOn.smul hf
  have hgb (t:ℝ) (ht:t ∈ Icc 0 T) (x:E):‖g (t,x)‖ ≤ L:=by
    change ‖χ x • f (t,x)‖ ≤ L
    rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hb t ht x)
  obtain ⟨K,hK⟩:=(isCompact_Icc.prod (isCompact_closedBall x₀ χ.rOut)).bddAbove_image
    ((contDiffOn_spaceDerivative hT hg).continuousOn.mono
      (prod_mono Subset.rfl (subset_univ _))).norm
  have hd (t:ℝ) (ht:t ∈ Icc 0 T) (x:E):‖spaceDerivative g (t,x)‖ ≤ max 0 K:=by
    by_cases hx:x ∈ closedBall x₀ χ.rOut
    · exact (hK ⟨(t,x),⟨ht,hx⟩,rfl⟩).trans (le_max_right _ _)
    have he:(fun y=>g (t,y)) =ᶠ[𝓝 x] 0:=by
      have hn:x ∉ tsupport (χ:E → ℝ):=by rwa [χ.tsupport_eq]
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hn] with y hy
      change χ y • f (t,y)=0
      simp only [hy,Pi.zero_apply,zero_smul]
    have hzero:spaceDerivative g (t,x)=0:=by
      change fderiv ℝ (fun y=>g (t,y)) x=0
      rw [he.fderiv_eq]
      simp
    rw [hzero,norm_zero]
    exact le_max_left _ _
  obtain ⟨α,A,L',hsol,hLip⟩:=exists_within_variational_flow hT hL
    (le_max_left 0 K) hg hgb hd x₀
  have hlocal {x:E} (hx:x ∈ closedBall x₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T):(fun y=>g (t,y)) =ᶠ[𝓝 (α x t)] (fun y=>f (t,y)):=by
    have hm:α x t ∈ ball x₀ χ.rIn:=by
      have hh:=(hsol x hx).2.2.2.2 t ht
      change dist (α x t) x₀ < L*T+1
      change dist (α x t) x₀ ≤ L*T+1/2 at hh
      linarith
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hm] with y hy
    change χ y • f (t,y)=f (t,y)
    rw [hy]
    exact one_smul ℝ (f (t,y))
  refine ⟨α,A,L',?_,hLip⟩
  intro x hx
  have hh:=hsol x hx
  refine ⟨hh.1,hh.2.1,?_,?_,hh.2.2.2.2⟩
  · intro t ht
    simpa only [(hlocal hx ht).eq_of_nhds] using hh.2.2.1 t ht
  · intro t ht
    have he:spaceDerivative g (t,α x t)=spaceDerivative f (t,α x t) :=
      (hlocal hx ht).fderiv_eq
    simpa only [he] using hh.2.2.2.1 t ht
lemma exists_bounded_within_volume_flow_joint {f:ℝ × E → E} {T L:ℝ} (hT:0 < T) (hL:0 ≤ L) (hf:ContDiffOn ℝ 2 f (Icc 0 T ×ˢ (univ:Set E))) (hb:∀ t ∈ Icc 0 T,∀ x,‖f (t,x)‖ ≤ L) (hdiv:∀ t ∈ Icc 0 T,∀ x,LinearMap.trace ℝ E (spaceDerivative f (t,x)).toLinearMap=0) (x₀:E):∃ α:E → ℝ → E,∃ A:E → ℝ → (E →L[ℝ] E),(∀ x ∈ ball x₀ (1/2:ℝ),α x 0=x ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α x) (f (t,α x t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasFDerivAt (fun y=>α y t) (A x t) x) ∧ (∀ t ∈ Icc 0 T,(A x t).det=1) ∧ ∀ t ∈ Ioo 0 T,HasStrictFDerivAt (fun z:ℝ × E=>α z.2 z.1) ((ContinuousLinearMap.toSpanSingleton ℝ (f (t,α x t))).coprod (A x t)) (t,x)) ∧ ∀ t ∈ Icc 0 T,Set.InjOn (fun x=>α x t) (ball x₀ (1/2:ℝ)):=by
  obtain ⟨α,A,L',hsol,hLip⟩:=exists_bounded_within_variational_flow hT hL hf hb x₀
  have hαc:=continuousOn_time_label_of_lipschitz (fun x hx =>
    HasDerivWithinAt.continuousOn (hsol x hx).2.2.1) (fun t ht=>(hLip t ht).1)
  have hAc:=continuousOn_time_label_of_lipschitz (fun x hx =>
    HasDerivWithinAt.continuousOn (hsol x hx).2.2.2.1) (fun t ht=>(hLip t ht).2)
  have hAd:∀ t ∈ Icc 0 T,∀ x ∈ ball x₀ (1/2:ℝ),HasFDerivAt (α · t) (A x t) x :=
    fun _ ht _ hx=>hasFDerivAt_within_variational_flow hT hf hsol (fun t ht=>(hLip t ht).1) hx ht
  refine ⟨α,A,?_,?_⟩
  · intro x hx
    have hh:=hsol x (ball_subset_closedBall hx)
    refine ⟨hh.1,hh.2.2.1,(fun t ht=>hAd t ht x hx),?_,?_⟩
    · exact determinant_clm_eq_one_of_trace_zero hT.le
        (HasDerivWithinAt.continuousOn hh.2.2.2.1) hh.2.1
        (fun t ht=>(hh.2.2.2.1 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
        (fun t ht=>hdiv t (Ioo_subset_Icc_self ht) _)
    · intro t ht
      exact hasStrictFDerivAt_time_flow hf.continuousOn
        (hαc.mono (Set.prod_mono Subset.rfl ball_subset_closedBall))
        (hAc.mono (Set.prod_mono Subset.rfl ball_subset_closedBall))
        (fun y hy=>(hsol y (ball_subset_closedBall hy)).2.2.1) hAd ht hx
  · intro t ht
    exact (flow_injOn_of_within_ode (hf.of_le (by norm_num))
      (fun x hx=>(hsol x hx).1) (fun x hx=>(hsol x hx).2.2.1)
      (fun x hx=>(hsol x hx).2.2.2.2) ht).mono ball_subset_closedBall
end
lemma cutLorentz_regular_slab {E B:Field} {χ:Vec → ℝ} {T:ℝ} (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))) (hχ:ContDiff ℝ 2 χ):ContDiffOn ℝ 2 (cutLorentz E B χ) (Icc 0 T ×ˢ (univ:Set Phase)):=by
 have hx:ContDiff ℝ 2 (fun p:ℝ × Phase=>(p.1,p.2.1)) :=
  contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
 have hm:MapsTo (fun p:ℝ × Phase=>(p.1,p.2.1))
   (Icc 0 T ×ˢ (univ:Set Phase)) (Icc 0 T ×ˢ (univ:Set Vec)):=fun _ hp=>⟨hp.1,mem_univ _⟩
 have hu:ContDiff ℝ 2 (fun p:ℝ × Phase=>velocity p.2.2) :=
  contDiff_velocity.comp (contDiff_snd.comp contDiff_snd)
 exact hu.contDiffOn.prodMk
  ((hχ.comp (contDiff_fst.comp contDiff_snd)).contDiffOn.smul
   ((hE.comp hx.contDiffOn hm).add
    (contDiff_cross.contDiffOn.comp (hu.contDiffOn.prodMk (hB.comp hx.contDiffOn hm))
     (mapsTo_univ _ _))))
lemma cutLorentz_bounded_slab {E B:Field} {T:ℝ} (_hT:0 ≤ T) {x₀:Vec} (hE:ContinuousOn E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContinuousOn B (Icc 0 T ×ˢ (univ:Set Vec))) (χ:ContDiffBump x₀):∃ L:ℝ,0 ≤ L ∧ ∀ t ∈ Icc 0 T,∀ z,‖cutLorentz E B χ (t,z)‖ ≤ L:=by
  have hsub:Icc 0 T ×ˢ closedBall x₀ χ.rOut ⊆ (Icc 0 T ×ˢ (univ:Set Vec)):=fun _ hp=>⟨hp.1,mem_univ _⟩
  obtain ⟨M,hM⟩:=(isCompact_Icc.prod (isCompact_closedBall x₀ χ.rOut)).bddAbove_image
    ((hE.norm.add hB.norm).mono hsub)
  refine ⟨max 1 M,(zero_le_one.trans (le_max_left _ _)),?_⟩
  intro t ht z
  rw [Prod.norm_def]
  apply max_le
  · exact (norm_velocity_lt_one z.2).le.trans (le_max_left _ _)
  change ‖χ z.1 • (E (t,z.1)+cross (velocity z.2) (B (t,z.1)))‖ ≤ max 1 M
  by_cases hχ:χ z.1=0
  · simp only [hχ,zero_smul,norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  have hz:z.1 ∈ closedBall x₀ χ.rOut:=ball_subset_closedBall (by
    rw [← χ.support_eq]
    exact hχ)
  calc
    _ = χ z.1*‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))‖:=by
      rw [norm_smul,Real.norm_of_nonneg χ.nonneg]
    _ ≤ ‖E (t,z.1)+cross (velocity z.2) (B (t,z.1))‖ :=
      mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    _ ≤ ‖E (t,z.1)‖+‖B (t,z.1)‖:=by
      have hc:‖cross (velocity z.2) (B (t,z.1))‖ ≤ ‖B (t,z.1)‖ :=
        (norm_cross_le (velocity z.2) (B (t,z.1))).trans
          (mul_le_of_le_one_left (norm_nonneg (B (t,z.1))) (norm_velocity_lt_one z.2).le)
      exact (norm_add_le (E (t,z.1)) (cross (velocity z.2) (B (t,z.1)))).trans
        (add_le_add le_rfl hc)
    _ ≤ M:=hM ⟨(t,z.1),⟨ht,hz⟩,rfl⟩
    _ ≤ _:=le_max_right _ _
lemma cross_smul_right (a b:Vec) (c:ℝ):cross a (c • b)=c • cross a b:=by
 ext i
 fin_cases i <;> simp [cross] <;> ring_nf
lemma cutLorentz_eq_lorentzPhase (E B:Field) (χ:Vec → ℝ) (t:ℝ):(fun z=>cutLorentz E B χ (t,z))=lorentzPhase (fun x=>χ x • E (t,x)) (fun x=>χ x • B (t,x)):=by
 ext z:1
 simp only [cutLorentz,lorentzPhase,cross_smul_right,smul_add]
lemma trace_cutLorentz_slab {E B:Field} {χ:Vec → ℝ} {T:ℝ} (hE:ContDiffOn ℝ 1 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 1 B (Icc 0 T ×ˢ (univ:Set Vec))) (hχ:ContDiff ℝ 1 χ) {t:ℝ} (ht:t ∈ Icc 0 T) (z:Phase):LinearMap.trace ℝ Phase (spaceDerivative (cutLorentz E B χ) (t,z)).toLinearMap=0:=by
 rw [spaceDerivative,cutLorentz_eq_lorentzPhase]
 exact trace_lorentzPhase
  ((hχ.differentiable (by norm_num)).smul (fun x=>(hasFDerivAt_time_slice hE ht x).differentiableAt))
  ((hχ.differentiable (by norm_num)).smul (fun x=>(hasFDerivAt_time_slice hB ht x).differentiableAt)) z
lemma exists_finite_lorentz_within_volume_flow {E B:Field} {T:ℝ} (hT:0 < T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))) (z₀:Phase):∃ α:Phase → ℝ → Phase,∃ A:Phase → ℝ → (Phase →L[ℝ] Phase),(∀ z ∈ ball z₀ (1/2:ℝ),α z 0=z ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α z) (lorentzField E B (t,α z t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasFDerivAt (fun y=>α y t) (A z t) z) ∧ (∀ t ∈ Icc 0 T,(A z t).det=1) ∧ ∀ t ∈ Ioo 0 T,HasStrictFDerivAt (fun p:ℝ × Phase=>α p.2 p.1) ((ContinuousLinearMap.toSpanSingleton ℝ (lorentzField E B (t,α z t))).coprod (A z t)) (t,z)) ∧ ∀ t ∈ Icc 0 T,Set.InjOn (fun z=>α z t) (ball z₀ (1/2:ℝ)):=by
  let χ:ContDiffBump z₀.1:=⟨T+1,T+2,by linarith,by linarith⟩
  obtain ⟨L,hL,hbound⟩:=cutLorentz_bounded_slab hT.le hE.continuousOn hB.continuousOn χ
  obtain ⟨α,A,hsol,hinj⟩:=exists_bounded_within_volume_flow_joint hT hL
    (cutLorentz_regular_slab hE hB χ.contDiff) hbound
    (fun _ ht z=>trace_cutLorentz_slab (hE.of_le (by norm_num)) (hB.of_le (by norm_num)) χ.contDiff ht z) z₀
  have hX {z:Phase} (hz:z ∈ ball z₀ (1/2:ℝ)):LipschitzOnWith 1 (fun t=>(α z t).1) (Icc 0 T):=by
    apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun t ht=>((hsol z hz).2.1 t ht).fst)
    intro t _
    exact_mod_cast (norm_velocity_lt_one (α z t).2).le
  have hone {z:Phase} (hz:z ∈ ball z₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T) :
      χ (α z t).1=1:=by
    apply χ.one_of_mem_closedBall
    have hh:=(hX hz).dist_le_mul t ht 0 (show 0 ∈ Icc 0 T from ⟨le_rfl,hT.le⟩)
    simp only [(hsol z hz).1,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh
    have hz':dist z.1 z₀.1 < (1/2:ℝ):=(le_max_left _ _).trans_lt hz
    change dist (α z t).1 z₀.1 ≤ T+1
    exact (dist_triangle _ z.1 _).trans (add_le_add hh hz'.le) |>.trans (by linarith [ht.2])
  have heq {z:Phase} (hz:z ∈ ball z₀ (1/2:ℝ)) {t:ℝ} (ht:t ∈ Icc 0 T):cutLorentz E B χ (t,α z t)=lorentzField E B (t,α z t):=by
    simp only [cutLorentz,lorentzField,lorentzPhase,hone hz ht,one_smul]
  refine ⟨α,A,?_,hinj⟩
  intro z hz
  refine ⟨(hsol z hz).1,?_,(hsol z hz).2.2.1,(hsol z hz).2.2.2.1,?_⟩
  · intro t ht
    simpa only [heq hz ht] using (hsol z hz).2.1 t ht
  · intro t ht
    simpa only [heq hz (Ioo_subset_Icc_self ht)] using (hsol z hz).2.2.2.2 t ht
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
lemma eqOn_of_within_ode {f:ℝ × E → E} {α β:ℝ → E} {T t₀:ℝ} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set E))) (hα:∀ t ∈ Icc 0 T,HasDerivWithinAt α (f (t,α t)) (Icc 0 T) t) (hβ:∀ t ∈ Icc 0 T,HasDerivWithinAt β (f (t,β t)) (Icc 0 T) t) (ht₀:t₀ ∈ Icc 0 T) (hinit:α t₀=β t₀):EqOn α β (Icc 0 T):=by
  have hαc:=HasDerivWithinAt.continuousOn hα
  have hβc:=HasDerivWithinAt.continuousOn hβ
  obtain ⟨R,hR⟩:=isCompact_Icc.bddAbove_image (hαc.norm.add hβc.norm)
  have hαR (t:ℝ) (ht:t ∈ Icc 0 T):α t ∈ closedBall (0:E) R:=by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (le_add_of_nonneg_right (norm_nonneg (β t))).trans (hR ⟨t,ht,rfl⟩)
  have hβR (t:ℝ) (ht:t ∈ Icc 0 T):β t ∈ closedBall (0:E) R:=by
    simpa only [Metric.mem_closedBall,dist_zero_right] using (le_add_of_nonneg_left (norm_nonneg (α t))).trans (hR ⟨t,ht,rfl⟩)
  obtain ⟨K,hK⟩:=(hf.mono (prod_mono Subset.rfl (subset_univ (closedBall (0:E) R)))).exists_lipschitzOnWith
    (by norm_num) ((convex_Icc 0 T).prod (convex_closedBall (0:E) R))
    (isCompact_Icc.prod (isCompact_closedBall (0:E) R))
  have hKslice (t:ℝ) (ht:t ∈ Icc 0 T):LipschitzOnWith K (fun x=>f (t,x)) (closedBall (0:E) R):=by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [Prod.dist_eq,dist_self,max_eq_right (dist_nonneg:0 ≤ dist x y)]
      using hK.dist_le_mul (t,x) ⟨ht,hx⟩ (t,y) ⟨ht,hy⟩
  have hl:Icc 0 t₀ ⊆ Icc 0 T:=Icc_subset_Icc le_rfl ht₀.2
  have hr:Icc t₀ T ⊆ Icc 0 T:=Icc_subset_Icc ht₀.1 le_rfl
  have hleft:EqOn α β (Icc 0 t₀) :=
    ODE_solution_unique_of_mem_Icc_left (v:=fun t x=>f (t,x)) (s:=fun _=>closedBall (0:E) R)
      (fun t ht=>hKslice t (hl (Ioc_subset_Icc_self ht))) (hαc.mono hl)
      (fun t ht=>((hα t (hl (Ioc_subset_Icc_self ht))).mono hl).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht))
      (fun t ht=>hαR t (hl (Ioc_subset_Icc_self ht))) (hβc.mono hl)
      (fun t ht=>((hβ t (hl (Ioc_subset_Icc_self ht))).mono hl).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE_of_mem ht))
      (fun t ht=>hβR t (hl (Ioc_subset_Icc_self ht))) hinit
  have hright:EqOn α β (Icc t₀ T) :=
    ODE_solution_unique_of_mem_Icc_right (v:=fun t x=>f (t,x)) (s:=fun _=>closedBall (0:E) R)
      (fun t ht=>hKslice t (hr (Ico_subset_Icc_self ht))) (hαc.mono hr)
      (fun t ht=>((hα t (hr (Ico_subset_Icc_self ht))).mono hr).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht=>hαR t (hr (Ico_subset_Icc_self ht))) (hβc.mono hr)
      (fun t ht=>((hβ t (hr (Ico_subset_Icc_self ht))).mono hr).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht=>hβR t (hr (Ico_subset_Icc_self ht))) hinit
  intro t ht
  rcases le_total t t₀ with h | h
  · exact hleft ⟨ht.1,h⟩
  · exact hright ⟨h,ht.2⟩
end
lemma contDiffOn_lorentzField_slab {E B:Field} {T:ℝ} {k:ℕ∞ω} (hE:ContDiffOn ℝ k E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ k B (Icc 0 T ×ˢ (univ:Set Vec))):ContDiffOn ℝ k (lorentzField E B) (Icc 0 T ×ˢ (univ:Set Phase)):=by
 have hx:ContDiff ℝ k (fun z:ℝ × Phase=>(z.1,z.2.1)) :=
  contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
 have hm:MapsTo (fun z:ℝ × Phase=>(z.1,z.2.1))
   (Icc 0 T ×ˢ (univ:Set Phase)) (Icc 0 T ×ˢ (univ:Set Vec)):=fun _ h=>⟨h.1,mem_univ _⟩
 have hu:ContDiff ℝ k (fun z:ℝ × Phase=>velocity z.2.2) :=
  contDiff_velocity.comp (contDiff_snd.comp contDiff_snd)
 exact hu.contDiffOn.prodMk ((hE.comp hx.contDiffOn hm).add
  (contDiff_cross.contDiffOn.comp (hu.contDiffOn.prodMk (hB.comp hx.contDiffOn hm)) (mapsTo_univ _ _)))
lemma exists_lorentz_ode_on_slab {E B:Field} {T t₀:ℝ} (hT:0 ≤ T) (ht₀:t₀ ∈ Icc 0 T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))) (z₀:Phase):∃ α:ℝ → Phase,α t₀=z₀ ∧ ∀ t ∈ Icc 0 T,HasDerivWithinAt α (lorentzField E B (t,α t)) (Icc 0 T) t:=by
 let χ:ContDiffBump z₀.1:=⟨T+1,T+2,by linarith,by linarith⟩
 obtain ⟨L,hL,hbound⟩:=cutLorentz_bounded_slab hT hE.continuousOn hB.continuousOn χ
 obtain ⟨α,hα₀,hα⟩:=exists_bounded_ode_on_Icc hT ht₀ hL
  ((cutLorentz_regular_slab hE hB χ.contDiff).of_le (by norm_num)) hbound z₀
 have hX:∀ t ∈ Icc 0 T,HasDerivWithinAt (fun r=>(α r).1)
   (velocity (α t).2) (Icc 0 T) t:=fun t ht=>(hα t ht).fst
 have hLip:LipschitzOnWith 1 (fun r=>(α r).1) (Icc 0 T) :=
  (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hX
   (fun t _=>by exact_mod_cast (norm_velocity_lt_one (α t).2).le)
 have hone:∀ t ∈ Icc 0 T,χ (α t).1=1:=by
  intro t ht
  apply χ.one_of_mem_closedBall
  have hdist:=hLip.dist_le_mul t ht t₀ ht₀
  simp only [hα₀,NNReal.coe_one,one_mul] at hdist
  change dist (α t).1 z₀.1 ≤ T+1
  have hd:dist t t₀ ≤ T:=by
   rw [Real.dist_eq,abs_le]
   constructor <;> linarith [ht.1,ht.2,ht₀.1,ht₀.2]
  linarith
 refine ⟨α,hα₀,?_⟩
 intro t ht
 simpa only [cutLorentz,lorentzField,lorentzPhase,hone t ht,one_smul] using hα t ht
lemma exists_global_lorentz_flow_on_slab {E B:Field} {T:ℝ} (hT:0 < T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))):∃ α:Phase → ℝ → Phase,∃ A:Phase → ℝ → (Phase →L[ℝ] Phase),(∀ z,α z 0=z ∧ (∀ t ∈ Icc 0 T,HasDerivWithinAt (α z) (lorentzField E B (t,α z t)) (Icc 0 T) t) ∧ (∀ t ∈ Icc 0 T,HasFDerivAt (α · t) (A z t) z) ∧ (∀ t ∈ Icc 0 T,(A z t).det=1) ∧ ∀ t ∈ Ioo 0 T,HasStrictFDerivAt (fun p:ℝ × Phase=>α p.2 p.1) ((ContinuousLinearMap.toSpanSingleton ℝ (lorentzField E B (t,α z t))).coprod (A z t)) (t,z)) ∧ ∀ t ∈ Icc 0 T,Function.Bijective (α · t):=by
  choose β D hβ _ using fun z₀=>exists_finite_lorentz_within_volume_flow hT hE hB z₀
  let α:Phase → ℝ → Phase:=fun z=>β z z
  let A:Phase → ℝ → (Phase →L[ℝ] Phase):=fun z=>D z z
  have hmem (z:Phase):z ∈ ball z (1/2:ℝ):=mem_ball_self (by norm_num)
  have hinit (z:Phase):α z 0=z:=(hβ z z (hmem z)).1
  have hder (z:Phase):∀ t ∈ Icc 0 T,
      HasDerivWithinAt (α z) (lorentzField E B (t,α z t)) (Icc 0 T) t:=(hβ z z (hmem z)).2.1
  have hf:ContDiffOn ℝ 1 (lorentzField E B) (Icc 0 T ×ˢ (univ:Set Phase)) :=
    contDiffOn_lorentzField_slab (hE.of_le (by norm_num)) (hB.of_le (by norm_num))
  have heq (x y:Phase) (hy:y ∈ ball x (1/2:ℝ)):EqOn (α y) (β x y) (Icc 0 T) :=
    eqOn_of_within_ode hf (hder y) (hβ x y hy).2.1 ⟨le_rfl,hT.le⟩
      ((hinit y).trans (hβ x y hy).1.symm)
  refine ⟨α,A,?_,?_⟩
  · intro z
    refine ⟨hinit z,hder z,?_,(hβ z z (hmem z)).2.2.2.1,?_⟩
    · intro t ht
      apply ((hβ z z (hmem z)).2.2.1 t ht).congr_of_eventuallyEq
      filter_upwards [isOpen_ball.mem_nhds (hmem z)] with y hy
      exact heq z y hy ht
    · intro t ht
      have hh:=(hβ z z (hmem z)).2.2.2.2 t ht
      change HasStrictFDerivAt (fun p:ℝ × Phase=>α p.2 p.1) _ (t,z)
      apply hh.congr_of_eventuallyEq
      filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht,hmem z⟩] with p hp
      exact (heq z p.2 hp.2 (Ioo_subset_Icc_self hp.1)).symm
  · intro t ht
    constructor
    · intro x y he
      have hh:=eqOn_of_within_ode hf (hder x) (hder y) ht he ⟨le_rfl,hT.le⟩
      simpa only [hinit] using hh
    · intro y
      obtain ⟨γ,hγ₀,hγ⟩:=exists_lorentz_ode_on_slab hT.le ht hE hB y
      refine ⟨γ 0,?_⟩
      exact (eqOn_of_within_ode hf (hder (γ 0)) hγ ⟨le_rfl,hT.le⟩ (hinit (γ 0)) ht).trans hγ₀
section
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
def timeFlowDerivative (v:E) (A:E →L[ℝ] E):(ℝ × E) →L[ℝ] (ℝ × E) :=
 (ContinuousLinearMap.fst ℝ ℝ E).prod
  ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod A)
lemma timeFlowDerivative_det (v:E) (A:E →L[ℝ] E):(timeFlowDerivative v A).det=A.det:=by
 have hh:=det_time_triangular (timeFlowDerivative v A).toLinearMap (by apply LinearMap.ext; intro p; rfl)
 have he:(LinearMap.snd ℝ ℝ E).comp ((timeFlowDerivative v A).toLinearMap.comp (LinearMap.inr ℝ ℝ E))=A.toLinearMap:=by
  ext x
  simp [timeFlowDerivative]
 rwa [he] at hh
lemma inverse_timeFlowDerivative {v:E} {A:E →L[ℝ] E} (hA:A.det=1):∃ e:(ℝ × E) ≃L[ℝ] (ℝ × E),∃ D:E →L[ℝ] E,(e:(ℝ × E) →L[ℝ] (ℝ × E))=timeFlowDerivative v A ∧ D.det=1 ∧ (ContinuousLinearMap.snd ℝ ℝ E).comp (e.symm:(ℝ × E) →L[ℝ] (ℝ × E))=(ContinuousLinearMap.toSpanSingleton ℝ (-D v)).coprod D:=by
  have hdet:(timeFlowDerivative v A).toLinearMap.det=1:=(timeFlowDerivative_det v A).trans hA
  have hunit:IsUnit (timeFlowDerivative v A).toLinearMap.det:=hdet.symm ▸ isUnit_one
  let e:(ℝ × E) ≃L[ℝ] (ℝ × E):=(LinearMap.equivOfIsUnitDet hunit).toContinuousLinearEquiv
  have he:(e:(ℝ × E) →L[ℝ] (ℝ × E))=timeFlowDerivative v A:=by
    apply ContinuousLinearMap.ext
    intro z
    exact LinearMap.congr_fun (LinearMap.coe_equivOfIsUnitDet hunit) z
  have happ (z:ℝ × E):e z=(z.1,z.1 • v+A z.2):=by
    rw [← ContinuousLinearEquiv.coe_coe,he]
    rfl
  have hfst (z:ℝ × E):(e.symm z).1=z.1:=by
    have hh:=congrArg Prod.fst (e.apply_symm_apply z)
    simpa only [happ] using hh
  let D:E →L[ℝ] E:=(ContinuousLinearMap.snd ℝ ℝ E).comp
    ((e.symm:(ℝ × E) →L[ℝ] (ℝ × E)).comp (ContinuousLinearMap.inr ℝ ℝ E))
  have hD:D.det=1:=by
    have hh:=det_time_triangular (e.symm:(ℝ × E) →L[ℝ] (ℝ × E)).toLinearMap (by apply LinearMap.ext; intro z; exact hfst z)
    change (e.symm:(ℝ × E) →L[ℝ] (ℝ × E)).det=D.det at hh
    rw [ContinuousLinearEquiv.det_coe_symm,he,timeFlowDerivative_det,hA,inv_one] at hh
    exact hh.symm
  have hi:e.symm (1,v)=(1,0):=by
    apply e.injective
    simp only [e.apply_symm_apply,happ,one_smul,map_zero,add_zero]
  refine ⟨e,D,he,hD,?_⟩
  apply ContinuousLinearMap.ext
  intro p
  change (e.symm p).2=p.1 • (-D v)+D p.2
  have hp:p=p.1 • (1,v)+(0,p.2-p.1 • v):=by
    ext <;> simp
  calc
    (e.symm p).2=(e.symm (p.1 • (1,v)+(0,p.2-p.1 • v))).2:=congrArg (fun z=>(e.symm z).2) hp
    _ = D (p.2-p.1 • v):=by
      rw [map_add,map_smul,hi]
      change p.1 • (0:E)+(e.symm (0,p.2-p.1 • v)).2=D (p.2-p.1 • v)
      rw [smul_zero,zero_add]
      rfl
    _ = p.1 • (-D v)+D p.2:=by simp only [map_sub,map_smul,smul_neg]; abel
omit [FiniteDimensional ℝ E] in
def inversePhase (α:E → ℝ → E) (z:ℝ × E):E:=Function.invFun (α · z.1) z.2
lemma hasStrictFDerivAt_inversePhase {α:E → ℝ → E} {v x:E} {A:E →L[ℝ] E} {T t:ℝ} (hbij:∀ s ∈ Ioo 0 T,Function.Bijective (α · s)) (ht:t ∈ Ioo 0 T) (hA:A.det=1) (hα:HasStrictFDerivAt (fun z:ℝ × E=>α z.2 z.1) ((ContinuousLinearMap.toSpanSingleton ℝ v).coprod A) (t,x)):∃ D:E →L[ℝ] E,D.det=1 ∧ HasStrictFDerivAt (inversePhase α) ((ContinuousLinearMap.toSpanSingleton ℝ (-D v)).coprod D) (t,α x t):=by
  obtain ⟨e,D,he,hD,hder⟩:=inverse_timeFlowDerivative hA
  let Φ:ℝ × E → ℝ × E:=fun z=>(z.1,α z.2 z.1)
  have hΦ:HasStrictFDerivAt Φ (e:(ℝ × E) →L[ℝ] (ℝ × E)) (t,x):=by
    rw [he]
    exact hasStrictFDerivAt_fst.prodMk hα
  let Z:=hΦ.localInverse Φ e (t,x)
  have hZ:HasStrictFDerivAt Z (e.symm:(ℝ × E) →L[ℝ] (ℝ × E)) (t,α x t):=hΦ.to_localInverse
  have hEq:(fun z=>(Z z).2) =ᶠ[𝓝 (t,α x t)] inversePhase α:=by
    have htime:∀ᶠ z:ℝ × E in 𝓝 (t,α x t),z.1 ∈ Ioo 0 T :=
      continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
    filter_upwards [hΦ.eventually_right_inverse,htime] with z hz hzt
    have hf:(Z z).1=z.1:=by
      have hh:=congrArg Prod.fst hz
      exact hh
    have hy:α (Z z).2 z.1=z.2:=by
      have hh:=congrArg Prod.snd hz
      change α (Z z).2 (Z z).1=z.2 at hh
      rwa [hf] at hh
    apply (hbij z.1 hzt).1
    exact hy.trans (Function.invFun_eq ((hbij z.1 hzt).2 z.2)).symm
  refine ⟨D,hD,?_⟩
  rw [← hder]
  exact hZ.snd.congr_of_eventuallyEq hEq
lemma determinant_retarded_graph {D:E →L[ℝ] E} (hD:D.det=1) (v:E) (ℓ:E →L[ℝ] ℝ):(D.comp ((ContinuousLinearMap.id ℝ E) - (ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ)).det=1 - ℓ v:=by
 have he:(((ContinuousLinearMap.id ℝ E) - (ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ):E →L[ℝ] E).toLinearMap =
   LinearMap.transvection ℓ.toLinearMap (-v):=by
  ext x
  simp [LinearMap.transvection,sub_eq_add_neg]
 change LinearMap.det (D.toLinearMap.comp _)=_
 rw [LinearMap.det_comp,he]
 change D.det*_ = _
 rw [hD,one_mul,LinearMap.transvection.det,map_neg]
 rfl
end
lemma hasStrictFDerivAt_norm_nonzero {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {x:F} (hx:x ≠ 0):HasStrictFDerivAt (fun y:F=>‖y‖) (innerSL ℝ (‖x‖⁻¹ • x)) x:=by
 have hn:‖x‖ ≠ 0:=norm_ne_zero_iff.mpr hx
 have hh:=(Real.hasStrictDerivAt_sqrt (pow_ne_zero 2 hn)).comp_hasStrictFDerivAt x
  (hasStrictFDerivAt_norm_sq x)
 have hf:(Real.sqrt ∘ fun y:F=>‖y‖^2)=fun y:F=>‖y‖:=by
  funext y
  exact Real.sqrt_sq (norm_nonneg y)
 rw [hf,Real.sqrt_sq (norm_nonneg x)] at hh
 convert! hh using 1
 apply ContinuousLinearMap.ext
 intro y
 simp only [smul_apply,innerSL_apply_apply,inner_smul_left,
  starRingEnd_apply,star_trivial,smul_eq_mul,two_smul,add_apply]
 ring
lemma norm_coneDirection {x y:Vec} (hxy:x ≠ y):‖‖x-y‖⁻¹ • (x-y)‖=1:=by
 rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (norm_nonneg _),inv_mul_cancel₀]
 exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr hxy)
lemma cone_deficit_positive {x y:Vec} (hxy:x ≠ y) (v:Vec):0 < 1 - dot (‖x-y‖⁻¹ • (x-y)) (velocity v):=by
 have hh:=real_inner_le_norm (‖x-y‖⁻¹ • (x-y)) (velocity v)
 rw [norm_coneDirection hxy,one_mul,← dot_eq_inner] at hh
 linarith [norm_velocity_lt_one v]
structure PhaseFlowOn (E B:Field) (T:ℝ) where
  flow:Phase → ℝ → Phase
  differential:Phase → ℝ → (Phase →L[ℝ] Phase)
  initial:∀ z,flow z 0=z
  ode:∀ z t,t ∈ Icc 0 T →
    HasDerivWithinAt (flow z) (lorentzField E B (t,flow z t)) (Icc 0 T) t
  label:∀ z t,t ∈ Icc 0 T → HasFDerivAt (flow · t) (differential z t) z
  det_one:∀ z t,t ∈ Icc 0 T → (differential z t).det=1
  joint:∀ z t,t ∈ Ioo 0 T → HasStrictFDerivAt (fun p:ℝ × Phase=>flow p.2 p.1)
      ((ContinuousLinearMap.toSpanSingleton ℝ (lorentzField E B (t,flow z t))).coprod
        (differential z t)) (t,z)
  bijective:∀ t,t ∈ Icc 0 T → Function.Bijective (flow · t)
lemma exists_phaseFlowOn {E B:Field} {T:ℝ} (hT:0 < T) (hE:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ (univ:Set Vec))):Nonempty (PhaseFlowOn E B T):=by
 obtain ⟨α,A,hα,hbij⟩:=exists_global_lorentz_flow_on_slab hT hE hB
 exact ⟨⟨α,A,fun z=>(hα z).1,fun z=>(hα z).2.1,fun z=>(hα z).2.2.1,
  fun z=>(hα z).2.2.2.1,fun z=>(hα z).2.2.2.2,hbij⟩⟩
instance phaseVolume_isAddHaarMeasure:(volume:Measure Phase).IsAddHaarMeasure:=by
 change (volume.prod volume:Measure Phase).IsAddHaarMeasure
 infer_instance
lemma PhaseFlowOn.continuousOn_time {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (z:Phase):ContinuousOn (F.flow z) (Icc 0 T) :=
 fun t ht=>(F.ode z t ht).continuousWithinAt
structure ReceiverCurve (T:ℝ) where
 atTime:ℝ → Phase
 ode:∀ t ∈ Icc 0 T,HasDerivWithinAt (fun r=>(atTime r).1) (velocity (atTime t).2) (Icc 0 T) t
 cont:ContinuousOn atTime (Icc 0 T)
 force:ℝ → Vec
 ode_snd:∀ t ∈ Icc 0 T,HasDerivWithinAt (fun r=>(atTime r).2) (force t) (Icc 0 T) t
 force_cont:ContinuousOn force (Icc 0 T)
instance {T:ℝ}:CoeFun (ReceiverCurve T) (fun _=>ℝ → Phase):=⟨ReceiverCurve.atTime⟩
def receiverAcceleration {T:ℝ} (z:ReceiverCurve T) (t:ℝ):Vec :=
 fderiv ℝ velocity (z t).2 (z.force t)
lemma ReceiverCurve.velocity_hasDerivAt {T t:ℝ} (z:ReceiverCurve T) (ht:t ∈ Ioo 0 T):
 HasDerivAt (fun r=>velocity (z r).2) (receiverAcceleration z t) t:=by
 have hd:=(z.ode_snd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
 exact ((contDiff_velocity (k:=1)).differentiable one_ne_zero (z t).2).hasFDerivAt.comp_hasDerivAt t hd
lemma ReceiverCurve.timelike {T:ℝ} (z:ReceiverCurve T) (hT:0 ≤ T):∃ c:ℝ≥0,(c:ℝ) < 1 ∧ LipschitzOnWith c (fun t=>(z t).1) (Icc 0 T):=by
 have hc:ContinuousOn (fun t=>‖velocity (z t).2‖) (Icc 0 T) :=
  ((contDiff_velocity (k:=1)).continuous.comp_continuousOn z.cont.snd).norm
 obtain ⟨t₀,ht₀,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc
 refine ⟨⟨‖velocity (z t₀).2‖,norm_nonneg _⟩,norm_velocity_lt_one _,?_⟩
 apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (fun t ht=>z.ode t ht)
 intro t ht
 exact_mod_cast hmax ht
lemma PhaseFlowOn.timelike {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (hT:0 ≤ T) (z:Phase):∃ c:ℝ≥0,(c:ℝ) < 1 ∧ LipschitzOnWith c (fun t=>(F.flow z t).1) (Icc 0 T):=by
 have hc:ContinuousOn (fun t=>‖velocity (F.flow z t).2‖) (Icc 0 T) :=
  ((contDiff_velocity (k:=1)).continuous.comp_continuousOn (F.continuousOn_time z).snd).norm
 obtain ⟨t₀,ht₀,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc
 refine ⟨⟨‖velocity (F.flow z t₀).2‖,norm_nonneg _⟩,norm_velocity_lt_one _,?_⟩
 apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
  (fun t ht=>(F.ode z t ht).fst)
 intro t ht
 exact_mod_cast hmax ht
lemma ReceiverCurve.position_contDiffOn {T:ℝ} (z:ReceiverCurve T):ContDiffOn ℝ 1 (fun t=>(z t).1) (Ioo 0 T):=by
 have hd (t:ℝ) (ht:t ∈ Ioo 0 T):HasDerivWithinAt (fun t=>(z t).1) (velocity (z t).2) (Ioo 0 T) t :=
  (z.ode t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
 apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
 refine ⟨fun t ht=>(hd t ht).differentiableWithinAt,?_⟩
 have hc:ContinuousOn (fun t=>velocity (z t).2) (Ioo 0 T) :=
  (contDiff_velocity (k:=1)).continuous.comp_continuousOn (z.cont.snd.mono Ioo_subset_Icc_self)
 exact hc.congr (fun t ht=>(hd t ht).derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht))
lemma ReceiverCurve.position_hasStrictDerivAt {T t:ℝ} (z:ReceiverCurve T) (ht:t ∈ Ioo 0 T):HasStrictDerivAt (fun r=>(z r).1) (velocity (z t).2) t:=by
 have hc:=(z.position_contDiffOn.contDiffAt (isOpen_Ioo.mem_nhds ht)).hasStrictDerivAt (by simp)
 have hd:=((z.ode t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
 rwa [hd] at hc
lemma PhaseFlowOn.position_contDiffOn {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T)
    (z:Phase):ContDiffOn ℝ 1 (fun t=>(F.flow z t).1) (Ioo 0 T):=by
  have hd (t:ℝ) (ht:t ∈ Ioo 0 T):HasDerivWithinAt (fun t=>(F.flow z t).1) (velocity (F.flow z t).2) (Ioo 0 T) t :=
    by
      have hx:HasDerivWithinAt (fun t=>(F.flow z t).1)
          (velocity (F.flow z t).2) (Icc 0 T) t:=(F.ode z t (Ioo_subset_Icc_self ht)).fst
      exact hx.mono Ioo_subset_Icc_self
  apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
  constructor
  · exact fun t ht=>(hd t ht).differentiableWithinAt
  · have hc:ContinuousOn (fun t=>velocity (F.flow z t).2) (Ioo 0 T) :=
      ((contDiff_velocity (k:=1)).continuous).comp_continuousOn
        ((F.continuousOn_time z).snd.mono Ioo_subset_Icc_self)
    apply hc.congr
    intro t ht
    exact ((hd t ht).derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht))
lemma ReceiverCurve.momentum_contDiffOn {T:ℝ} (z:ReceiverCurve T):ContDiffOn ℝ 1 (fun t=>(z t).2) (Ioo 0 T):=by
 have hd (t:ℝ) (ht:t ∈ Ioo 0 T):HasDerivWithinAt (fun t=>(z t).2) (z.force t) (Ioo 0 T) t :=
  (z.ode_snd t (Ioo_subset_Icc_self ht)).mono Ioo_subset_Icc_self
 apply (contDiffOn_one_iff_derivWithin isOpen_Ioo.uniqueDiffOn).mpr
 refine ⟨fun t ht=>(hd t ht).differentiableWithinAt,?_⟩
 exact (z.force_cont.mono Ioo_subset_Icc_self).congr (fun t ht=>(hd t ht).derivWithin (isOpen_Ioo.uniqueDiffWithinAt ht))
lemma ReceiverCurve.curve_contDiffOn {T:ℝ} (z:ReceiverCurve T):ContDiffOn ℝ 1 z (Ioo 0 T) :=
 z.position_contDiffOn.prodMk z.momentum_contDiffOn
lemma ReceiverCurve.acceleration_continuousOn_closed {T:ℝ} (z:ReceiverCurve T):ContinuousOn (receiverAcceleration z) (Icc 0 T) :=
 (((contDiff_velocity (k:=1)).continuous_fderiv one_ne_zero).comp_continuousOn z.cont.snd).clm_apply z.force_cont
lemma PhaseFlowOn.flow_inversePhase {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (hs:s ∈ Icc 0 T) (z:Phase):F.flow (inversePhase F.flow (s,z)) s=z :=
 Function.invFun_eq ((F.bijective s hs).2 z)
lemma PhaseFlowOn.inverse_differential {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (hs:s ∈ Ioo 0 T) (z:Phase):∃ D:Phase →L[ℝ] Phase,D.det=1 ∧ HasStrictFDerivAt (inversePhase F.flow) ((ContinuousLinearMap.toSpanSingleton ℝ (-D (lorentzField E B (s,z)))).coprod D) (s,z):=by
  let y:=Function.invFun (F.flow · s) z
  have hy:F.flow y s=z:=Function.invFun_eq ((F.bijective s (Ioo_subset_Icc_self hs)).2 z)
  have hh:=hasStrictFDerivAt_inversePhase
    (fun r hr=>F.bijective r (Ioo_subset_Icc_self hr)) hs
    (F.det_one y s (Ioo_subset_Icc_self hs)) (F.joint y s hs)
  simpa only [hy] using hh
lemma sphere_norm (n:Sphere):‖n.1‖=1:=by
 simpa only [mem_sphere,dist_zero_right] using n.2
lemma ReceiverCurve.arrival_strictMono {T:ℝ} (z:ReceiverCurve T) (hT:0 ≤ T) (y:Vec):StrictMonoOn (fun t=>t-‖(z t).1-y‖) (Icc 0 T):=by
  obtain ⟨c,hc,hLip⟩:=z.timelike hT
  intro a ha b hb hab
  have hbound:=hLip.dist_le_mul a ha b hb
  rw [dist_eq_norm,Real.dist_eq,abs_of_neg (sub_neg.mpr hab)] at hbound
  have hn:‖(z b).1-y‖ ≤ ‖(z a).1-(z b).1‖+‖(z a).1-y‖:=by
    calc
      _ = ‖((z b).1-(z a).1)+((z a).1-y)‖:=by congr 1; abel
      _ ≤ ‖(z b).1-(z a).1‖+‖(z a).1-y‖:=norm_add_le _ _
      _ = _:=by rw [norm_sub_rev]
  have hp:=mul_pos (sub_pos.mpr hc) (sub_pos.mpr hab)
  nlinarith
def receiverRadialDomain (s T:ℝ):Set Vec:={w | 0 < ‖w‖ ∧ s+‖w‖ < T}
def receiverRadial (z:ℝ → Phase) (s:ℝ) (w:Vec):Vec:=(z (s+‖w‖)).1-w
lemma isOpen_receiverRadialDomain (s T:ℝ):IsOpen (receiverRadialDomain s T) :=
 (isOpen_lt continuous_const continuous_norm).inter
  (isOpen_lt (continuous_const.add continuous_norm) continuous_const)
lemma receiver_time_mem {s T:ℝ} (hs:0 ≤ s) {w:Vec} (hw:w ∈ receiverRadialDomain s T):s+‖w‖ ∈ Ioo 0 T:=by
 constructor <;> linarith [hw.1,hw.2]
lemma ReceiverCurve.receiver_injective {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T):InjOn (receiverRadial z s) (receiverRadialDomain s T):=by
 intro a ha b hb hab
 have hta:=Ioo_subset_Icc_self (receiver_time_mem hs.1 ha)
 have htb:=Ioo_subset_Icc_self (receiver_time_mem hs.1 hb)
 let y:=receiverRadial z s a
 have hya:(z (s+‖a‖)).1-y=a:=by dsimp [y,receiverRadial]; abel
 have hyb:(z (s+‖b‖)).1-y=b:=by
  change (z (s+‖b‖)).1-receiverRadial z s a=b
  rw [hab]; unfold receiverRadial; abel
 have he:s+‖a‖=s+‖b‖:=by
  apply (z.arrival_strictMono (hs.1.trans hs.2) y).injOn hta htb
  dsimp only; rw [hya,hyb]; ring
 rw [← hya,← hyb,he]
lemma ReceiverCurve.exists_arrival {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T) {y:Vec} (hy:‖(z T).1-y‖ < T-s):∃! t:ℝ,t ∈ Icc s T ∧ t-‖(z t).1-y‖=s:=by
 have hsub:Icc s T ⊆ Icc 0 T:=fun _ ht=>⟨hs.1.trans ht.1,ht.2⟩
 have hc:ContinuousOn (fun t=>t-‖(z t).1-y‖) (Icc s T) :=
  continuousOn_id.sub (((z.cont.mono hsub).fst.sub continuousOn_const).norm)
 have hstart:s-‖(z s).1-y‖ ≤ s:=sub_le_self _ (norm_nonneg _)
 have hend:s ≤ T-‖(z T).1-y‖:=by linarith
 obtain ⟨t,ht,he⟩:=intermediate_value_Icc hs.2 hc ⟨hstart,hend⟩
 refine ⟨t,⟨ht,he⟩,?_⟩
 intro r hr
 apply (z.arrival_strictMono (hs.1.trans hs.2) y).injOn (hsub hr.1) (hsub ht)
 exact hr.2.trans he.symm
lemma ReceiverCurve.receiver_image {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T):receiverRadial z s '' receiverRadialDomain s T=ball (z T).1 (T-s) \ {(z s).1}:=by
  ext y
  constructor
  · rintro ⟨w,hw,rfl⟩
    let t:=s+‖w‖
    let y:=receiverRadial z s w
    have ht:t ∈ Ioo 0 T:=receiver_time_mem hs.1 hw
    have hst:s < t:=by dsimp [t]; linarith [hw.1]
    have he:t-‖(z t).1-y‖=s:=by
      have hh:(z t).1-y=w:=by dsimp [y,receiverRadial,t]; abel
      rw [hh]; dsimp [t]; ring
    have hm:=z.arrival_strictMono (hs.1.trans hs.2) y
    constructor
    · have hh:=hm (Ioo_subset_Icc_self ht) ⟨hs.1.trans hs.2,le_rfl⟩ ht.2
      dsimp only at hh; rw [he] at hh; rw [mem_ball,dist_eq_norm,norm_sub_rev]; linarith
    · intro hh
      change y=(z s).1 at hh
      have hh':=hm hs (Ioo_subset_Icc_self ht) hst
      dsimp only at hh'; rw [he,hh,sub_self,norm_zero,sub_zero] at hh'
      exact (lt_irrefl s) hh'
  · rintro ⟨hy,hn⟩
    have hy':‖(z T).1-y‖ < T-s:=by simpa only [mem_ball,dist_eq_norm,norm_sub_rev] using hy
    obtain ⟨t,⟨ht,he⟩,_⟩:=z.exists_arrival hs hy'
    have hst:s < t:=by
      by_contra h
      have ht':t=s:=le_antisymm (le_of_not_gt h) ht.1
      rw [ht'] at he
      have hh:‖(z s).1-y‖=0:=by linarith
      exact hn (sub_eq_zero.mp (norm_eq_zero.mp hh)).symm
    have htT:t < T:=by
      by_contra h
      have ht':t=T:=le_antisymm ht.2 (le_of_not_gt h)
      rw [ht'] at he; linarith
    let w:=(z t).1-y
    have hw:s+‖w‖=t:=by dsimp [w]; linarith
    refine ⟨w,⟨by dsimp [w]; linarith,by rw [hw]; exact htT⟩,?_⟩
    unfold receiverRadial; rw [hw]; dsimp [w]; abel
lemma ReceiverCurve.receiver_differential {T s:ℝ} (z:ReceiverCurve T) (hs:0 ≤ s) {w:Vec} (hw:w ∈ receiverRadialDomain s T):HasFDerivAt (receiverRadial z s) ((ContinuousLinearMap.toSpanSingleton ℝ (velocity (z (s+‖w‖)).2)).comp (innerSL ℝ (‖w‖⁻¹ • w)) - ContinuousLinearMap.id ℝ Vec) w:=by
 have ht:=receiver_time_mem hs hw
 have hX:HasDerivAt (fun t=>(z t).1) (velocity (z (s+‖w‖)).2) (s+‖w‖) :=
  (z.ode _ (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
 have hn:=(hasStrictFDerivAt_norm_nonzero (norm_ne_zero_iff.mp (ne_of_gt hw.1))).hasFDerivAt
 convert! (hX.hasFDerivAt.comp w (hn.const_add s)).sub (hasFDerivAt_id w) using 1
lemma ReceiverCurve.receiver_jacobian {T s:ℝ} (z:ReceiverCurve T) (hs:0 ≤ s) {w:Vec} (hw:w ∈ receiverRadialDomain s T):|(fderiv ℝ (receiverRadial z s) w).det|=1-dot (‖w‖⁻¹ • w) (velocity (z (s+‖w‖)).2):=by
 rw [(z.receiver_differential hs hw).fderiv]
 let v:=velocity (z (s+‖w‖)).2
 let ℓ:=innerSL ℝ (‖w‖⁻¹ • w)
 have hd:=determinant_retarded_graph (D:=ContinuousLinearMap.id ℝ Vec) (by exact LinearMap.det_id) v ℓ
 simp only [ContinuousLinearMap.id_comp] at hd
 have he:(ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ - ContinuousLinearMap.id ℝ Vec =
   -((ContinuousLinearMap.id ℝ Vec) - (ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ):=by abel
 have hneg (A:Vec →L[ℝ] Vec):|(-A).det|=|A.det|:=by
  change |LinearMap.det (-A.toLinearMap)|=|LinearMap.det A.toLinearMap|
  rw [← neg_one_smul ℝ A.toLinearMap,LinearMap.det_smul,abs_mul,abs_pow]; norm_num
 change |((ContinuousLinearMap.toSpanSingleton ℝ v).comp ℓ - ContinuousLinearMap.id ℝ Vec).det|=_
 rw [he,hneg,hd]
 change |1 - inner ℝ (‖w‖⁻¹ • w) v|=_
 rw [← dot_eq_inner,abs_of_pos]
 apply cone_denom_pos
 simpa only [sub_zero] using norm_coneDirection (x:=w) (y:=0) (norm_ne_zero_iff.mp (ne_of_gt hw.1))
def VlasovOn (f:Particle) (E B:Field) (T:ℝ):Prop :=
 ∀ t ∈ Ioo 0 T,∀ x v,
  deriv (fun r=>f (r,x,v)) t +
   (∑ i:Fin 3,velocity v i*spatialPartial (fun y=>f (t,y,v)) x i) +
   (∑ i:Fin 3,(E (t,x)+cross (velocity v) (B (t,x))) i *
    spatialPartial (fun w=>f (t,x,w)) v i)=0
structure TransportPrefix (s:Solution) (T:ℝ):Prop where
 f_smooth:ContDiffOn ℝ 1 s.f (Icc 0 T ×ˢ (univ:Set Phase))
 E_smooth:ContDiffOn ℝ 1 s.E (Icc 0 T ×ˢ (univ:Set Vec))
 B_smooth:ContDiffOn ℝ 1 s.B (Icc 0 T ×ˢ (univ:Set Vec))
 nonnegative:∀ t ∈ Icc 0 T,∀ z,0 ≤ s.f (t,z)
 compact:∃ K:Set Phase,IsCompact K ∧ ∀ t ∈ Icc 0 T,tsupport (fun z=>s.f (t,z)) ⊆ K
 vlasov:VlasovOn s.f s.E s.B T
def goodField (E B:Vec) (n:Vec):ℝ:=‖E+cross n B‖+|dot n B|
def goodFieldConeMass (s:Solution) (t:ℝ) (x:Vec):ENNReal :=
 ∫⁻ r in Icc 0 t,∫⁻ n:Sphere,ENNReal.ofReal ((t-r)^2*goodField (s.E (r,x-(t-r) • n.1)) (s.B (r,x-(t-r) • n.1)) n.1^2) ∂sphereMeasure
structure EnergyPrefix (s:Solution) (T:ℝ):Prop extends TransportPrefix s T where
 energy_nonneg:0 ≤ s.E_cap
 phase_energy_bound:∀ {t:ℝ},t ∈ Icc 0 T → (∫⁻ z:Phase,ENNReal.ofReal (q z.2*s.f (t,z))) ≤ ENNReal.ofReal s.E_cap
 goodFieldConeMass_bound:∀ {t:ℝ},t ∈ Icc 0 T → ∀ x:Vec,goodFieldConeMass s t x ≤ ENNReal.ofReal (4*s.E_cap)
 magnetic_lintegral_bound:∀ {t:ℝ},t ∈ Icc 0 T → (∫⁻ x:Vec,ENNReal.ofReal (‖s.B (t,x)‖^2)) ≤ ENNReal.ofReal (2*s.E_cap)
lemma PhaseFlowOn.transport {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {t:ℝ} (ht:t ∈ Icc 0 T) (z:Phase):f (t,F.flow z t)=f (0,z):=by
  rcases ht.1.eq_or_lt with h | h
  · simp only [← h,F.initial]
  have hsub:Icc 0 t ⊆ Icc 0 T:=fun _ hs=>⟨hs.1,hs.2.trans ht.2⟩
  have hc:ContinuousOn (fun s=>f (s,F.flow z s)) (Icc 0 t) :=
    hf.continuousOn.comp (continuousOn_id.prodMk ((F.continuousOn_time z).mono hsub))
      (fun _ hs=>⟨hsub hs,mem_univ _⟩)
  have hd:∀ s ∈ Ioo 0 t,HasDerivAt (fun r=>f (r,F.flow z r)) (0:ℝ) s:=by
    intro s hs
    have hsT:s ∈ Ioo 0 T:=⟨hs.1,hs.2.trans_le ht.2⟩
    have hdiff:DifferentiableAt ℝ f (s,F.flow z s) :=
      ((hf (s,F.flow z s) ⟨Ioo_subset_Icc_self hsT,mem_univ _⟩).contDiffAt
        (prod_mem_nhds (Icc_mem_nhds hsT.1 hsT.2) univ_mem)).differentiableAt (by simp)
    have hode:=(F.ode z s (Ioo_subset_Icc_self hsT)).hasDerivAt (Icc_mem_nhds hsT.1 hsT.2)
    have hh:=hasDerivAt_particle_along_curve (X:=fun r=>(F.flow z r).1)
      (V:=fun r=>(F.flow z r).2) hdiff hode.fst hode.snd
    simpa only [lorentzField,lorentzPhase,heq s hsT] using hh
  obtain ⟨r,_,he⟩:=exists_hasDerivAt_eq_slope (fun s=>f (s,F.flow z s)) (fun _=>0) h hc hd
  have hnum:f (t,F.flow z t)-f (0,F.flow z 0)=0 :=
    (div_eq_zero_iff.mp he.symm).resolve_right (sub_ne_zero.mpr (ne_of_gt h))
  simpa only [F.initial] using sub_eq_zero.mp hnum
lemma PhaseFlowOn.transport_inverse {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {t:ℝ} (ht:t ∈ Icc 0 T) (z:Phase):f (t,z)=f (0,inversePhase F.flow (t,z)):=by
 have hh:=F.transport hf heq ht (inversePhase F.flow (t,z))
 simpa only [F.flow_inversePhase ht] using hh
lemma continuous_dot:Continuous (fun p:Vec × Vec=>dot p.1 p.2):=by
 simp only [dot_eq_inner]
 exact continuous_fst.inner continuous_snd
def velocityProjection (u b:Vec):Vec:=b - dot u b • u
lemma velocityProjection_add (u b c:Vec):velocityProjection u (b+c) = velocityProjection u b + velocityProjection u c:=by
  simp only [velocityProjection,dot_add_right,add_smul]
  module
lemma velocityProjection_norm (u b:Vec) (hu:‖u‖ ≤ 1):‖velocityProjection u b‖ ≤ ‖b‖:=by
 have hsq:‖u‖^2 ≤ 1:=by nlinarith [norm_nonneg u]
 have he:‖velocityProjection u b‖^2 =
   ‖b‖^2 - 2*(dot u b)^2+(dot u b)^2*‖u‖^2:=by
  rw [velocityProjection,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
   mul_pow,sq_abs,inner_smul_right,← dot_eq_inner,dot_comm b u]
  ring
 have hh:=mul_le_mul_of_nonneg_left hsq (sq_nonneg (dot u b))
 nlinarith [norm_nonneg (velocityProjection u b),norm_nonneg b]
lemma velocityProjection_dot_symm (u b n:Vec):dot n (velocityProjection u b) = dot (velocityProjection u n) b:=by
  simp only [velocityProjection,dot_sub_right,dot_sub_left,dot_smul_left,dot_smul_right]
  rw [dot_comm n u]
  ring
lemma norm_velocityProjection_normal (u n:Vec) (hu : ‖u‖ ≤ 1) (hn : ‖n‖=1) :
    ‖velocityProjection u n‖ ≤ Real.sqrt (2*(1-dot n u)):=by
  have hs : ‖u‖^2 ≤ 1:=by nlinarith [norm_nonneg u]
  have hdot:=dot_le_norm n u
  rw [hn,one_mul] at hdot
  have hd:0 ≤ 2*(1-dot n u):=by linarith
  have he : ‖velocityProjection u n‖^2 =
      1-2*(dot n u)^2+(dot n u)^2*‖u‖^2:=by
    rw [velocityProjection,norm_sub_sq_real,norm_smul,Real.norm_eq_abs,
      mul_pow,sq_abs,inner_smul_right,← dot_eq_inner,dot_comm u n,hn]
    ring
  have hh:=mul_le_mul_of_nonneg_left hs (sq_nonneg (dot n u))
  have hsq:=Real.sq_sqrt hd
  nlinarith [Real.sqrt_nonneg (2*(1-dot n u)),sq_nonneg (1-dot n u)]
lemma cross_sub_left (a b c:Vec):cross (a-b) c = cross a c-cross b c:=by
  ext i
  fin_cases i <;> simp [cross] <;> ring
lemma cross_normal_decomposition (u n B:Vec):dot n n • cross u B = dot n u • cross n B +
      dot n (cross u B) • n + dot n B • cross u n:=by
  ext i
  fin_cases i <;> simp [cross,dot,Fin.sum_univ_succ] <;> ring
lemma magnetic_projection_identity (u n B:Vec) (hn : ‖n‖=1):velocityProjection u (cross (u-n) B) =
      -(1-dot n u) • cross n B - dot n (cross (u-n) B) • (u-n) +
        dot n B • cross u n:=by
  have hn' : dot n n=1:=by rw [dot_self,hn]; norm_num
  have hd:=cross_normal_decomposition u n B
  rw [hn',one_smul] at hd
  have hc:dot u (cross (u-n) B) = dot n (cross (u-n) B):=by
    have hh:=dot_cross_self_left (u-n) B
    rw [dot_sub_left] at hh
    linarith
  unfold velocityProjection
  rw [hc,cross_sub_left]
  have he:dot n (cross u B-cross n B) = dot n (cross u B):=by
    rw [dot_sub_right,dot_cross_self_left,sub_zero]
  rw [he]
  ext i
  have hi:=congrArg (fun w:Vec=>w i) hd
  simp only [PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hi ⊢
  linear_combination hi
lemma magnetic_projection_normal_identity (u n B:Vec):dot n (velocityProjection u (cross (u-n) B)) =
      (1-dot n u)*dot n (cross (u-n) B):=by
  have hc:dot u (cross (u-n) B) = dot n (cross (u-n) B):=by
    have hh:=dot_cross_self_left (u-n) B
    rw [dot_sub_left] at hh
    linarith
  simp only [velocityProjection,dot_sub_right,dot_smul_right,hc]
  ring
lemma abs_dot_le (a b:Vec):|dot a b| ≤ ‖a‖*‖b‖:=by
 rw [dot_eq_inner]
 exact abs_real_inner_le_norm a b
lemma velocity_normal_distance_bound (v n:Vec) (hn:‖n‖=1):‖velocity v-n‖ ≤ Real.sqrt (2*(1-dot n (velocity v))):=by
 have hi:=cone_angle_identity v n hn
 rw [norm_sub_rev] at hi
 have hd:=(cone_denom_pos v n hn).le
 have hh:=Real.sq_sqrt (mul_nonneg (by norm_num:(0:ℝ) ≤ 2) hd)
 nlinarith [sq_nonneg ((q v)⁻¹),Real.sqrt_nonneg (2*(1-dot n (velocity v))),
  norm_nonneg (velocity v-n)]
lemma source_energy_rate_bound (v E B n:Vec) (hn : ‖n‖=1) :
    |dot (velocity v) E| ≤ goodField E B n +
      Real.sqrt (2*(1-dot n (velocity v)))*‖B‖:=by
  let u:=velocity v
  have he:dot u E = dot u (E+cross n B)-dot (u-n) (cross n B):=by
    rw [dot_add_right,dot_sub_left,dot_cross_self_left]
    ring
  have hh:=(abs_sub _ _).trans (add_le_add (abs_dot_le u (E+cross n B))
    (abs_dot_le (u-n) (cross n B)))
  rw [← he] at hh
  have hu : ‖u‖ ≤ 1:=(norm_velocity_lt_one v).le
  have hcross : ‖cross n B‖ ≤ ‖B‖:=by simpa only [hn,one_mul] using norm_cross_le n B
  have hb:=mul_le_mul (velocity_normal_distance_bound v n hn) hcross
    (norm_nonneg _) (Real.sqrt_nonneg _)
  have hg:=mul_le_mul_of_nonneg_right hu (norm_nonneg (E+cross n B))
  dsimp [goodField]
  dsimp only [u] at hh hg
  linarith [abs_nonneg (dot n B)]
lemma magnetic_projection_bound (v n B:Vec) (hn : ‖n‖=1) :
    ‖velocityProjection (velocity v) (cross (velocity v-n) B)‖ ≤
      3*(1-dot n (velocity v))*‖B‖+|dot n B|:=by
  let u:=velocity v
  let d:=1-dot n u
  let θ:=Real.sqrt (2*d)
  have hd:0 ≤ d:=(cone_denom_pos v n hn).le
  have ht:0 ≤ θ:=Real.sqrt_nonneg _
  have ht2 : θ^2=2*d:=Real.sq_sqrt (by positivity)
  have hk : ‖u-n‖ ≤ θ:=velocity_normal_distance_bound v n hn
  have hb : ‖cross n B‖ ≤ ‖B‖:=by simpa only [hn,one_mul] using norm_cross_le n B
  have hcn : ‖cross u n‖ ≤ 1:=by
    have hh:=norm_cross_le u n
    rw [hn,mul_one] at hh
    exact hh.trans (norm_velocity_lt_one v).le
  have hc : |dot n (cross (u-n) B)| ≤ θ*‖B‖:=by
    have hh:=abs_dot_le n (cross (u-n) B)
    rw [hn,one_mul] at hh
    exact hh.trans ((norm_cross_le (u-n) B).trans
      (mul_le_mul_of_nonneg_right hk (norm_nonneg B)))
  have hmul:=mul_le_mul hc hk (norm_nonneg _) (mul_nonneg ht (norm_nonneg B))
  have hmul' : |dot n (cross (u-n) B)| *‖u-n‖ ≤ 2*d*‖B‖:=by
    calc
      _ ≤ θ*‖B‖*θ:=hmul
      _ = θ^2*‖B‖:=by ring
      _ = 2*d*‖B‖:=by rw [ht2]
  have htri:=norm_add_le (-(1-dot n u) • cross n B -
      dot n (cross (u-n) B) • (u-n)) (dot n B • cross u n)
  rw [magnetic_projection_identity _ _ _ hn]
  have hsub:=norm_sub_le (-(1-dot n u) • cross n B)
    (dot n (cross (u-n) B) • (u-n))
  simp only [norm_smul,Real.norm_eq_abs,abs_neg] at htri hsub
  rw [abs_of_nonneg hd] at hsub
  have hh₁:=mul_le_mul_of_nonneg_left hb hd
  have hh₂:=mul_le_mul_of_nonneg_left hcn (abs_nonneg (dot n B))
  dsimp only [u,d] at *
  linarith
lemma lorentz_source_acceleration_bound (v E B n:Vec) (hn : ‖n‖=1) :
    ‖fderiv ℝ velocity v (E+cross (velocity v) B)‖ ≤
      (q v)⁻¹*(goodField E B n+3*(1-dot n (velocity v))*‖B‖):=by
  rw [fderiv_velocity_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (q_pos v))]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (q_pos v).le)
  have he:E+cross (velocity v) B =
      (E+cross n B)+cross (velocity v-n) B:=by
    rw [cross_sub_left]
    module
  change ‖velocityProjection (velocity v) (E+cross (velocity v) B)‖ ≤ _
  rw [he,velocityProjection_add]
  have ht:=norm_add_le (velocityProjection (velocity v) (E+cross n B))
      (velocityProjection (velocity v) (cross (velocity v-n) B))
  have hg:=velocityProjection_norm (velocity v) (E+cross n B) (norm_velocity_lt_one v).le
  have hb:=magnetic_projection_bound v n B hn
  dsimp only [goodField]
  linarith
lemma lorentz_source_normal_acceleration_bound (v E B n:Vec) (hn : ‖n‖=1) :
    |dot n (fderiv ℝ velocity v (E+cross (velocity v) B))| ≤
      (q v)⁻¹*Real.sqrt (2*(1-dot n (velocity v)))*
        (goodField E B n+(1-dot n (velocity v))*‖B‖):=by
  let u:=velocity v
  let d:=1-dot n u
  let θ:=Real.sqrt (2*d)
  have hd:0 ≤ d:=(cone_denom_pos v n hn).le
  have ht:0 ≤ θ:=Real.sqrt_nonneg _
  have he:E+cross u B = (E+cross n B)+cross (u-n) B:=by
    rw [cross_sub_left]
    module
  have hg : |dot n (velocityProjection u (E+cross n B))| ≤ θ*‖E+cross n B‖:=by
    rw [velocityProjection_dot_symm]
    exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right
      (norm_velocityProjection_normal u n (norm_velocity_lt_one v).le hn) (norm_nonneg _))
  have hb : |dot n (velocityProjection u (cross (u-n) B))| ≤ d*θ*‖B‖:=by
    rw [magnetic_projection_normal_identity,abs_mul,abs_of_nonneg hd]
    have hc : |dot n (cross (u-n) B)| ≤ θ*‖B‖:=by
      have hh:=abs_dot_le n (cross (u-n) B)
      rw [hn,one_mul] at hh
      exact hh.trans ((norm_cross_le _ _).trans (mul_le_mul_of_nonneg_right
        (velocity_normal_distance_bound v n hn) (norm_nonneg _)))
    nlinarith [mul_le_mul_of_nonneg_left hc hd]
  have hsum : |dot n (velocityProjection u (E+cross u B))| ≤
      θ*(goodField E B n+d*‖B‖):=by
    rw [he,velocityProjection_add,dot_add_right]
    have hh:=abs_add_le (dot n (velocityProjection u (E+cross n B)))
      (dot n (velocityProjection u (cross (u-n) B)))
    dsimp only [goodField]
    nlinarith [mul_nonneg ht (abs_nonneg (dot n B))]
  rw [fderiv_velocity_apply,dot_smul_right,abs_mul,
    abs_of_pos (inv_pos.mpr (q_pos v))]
  have h:=mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (q_pos v).le)
  convert! h using 1; ring
def branchDomain (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (zY:Phase) (T:ℝ):Set ℝ :=
 {s | s ∈ Ioo 0 T ∧ s+‖(zX T).1-(α zY s).1‖ < T}
def branchTime (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (zY:Phase) (T s:ℝ):ℝ :=
 by
  classical
  exact if h:∃ t,t ∈ Icc s T ∧ t-s=‖(zX t).1-(α zY s).1‖ then h.choose else 0
lemma PhaseFlowOn.branch_spec {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase) (hs:s ∈ branchDomain F.flow zX zY T):branchTime F.flow zX zY T s ∈ Icc s T ∧ branchTime F.flow zX zY T s-s=‖(zX (branchTime F.flow zX zY T s)).1-(F.flow zY s).1‖:=by
 classical
 have hy:‖(zX T).1-(F.flow zY s).1‖ < T-s:=by linarith [hs.2]
 obtain ⟨t,⟨ht,he⟩,_⟩:=zX.exists_arrival (Ioo_subset_Icc_self hs.1) hy
 have hex:∃ t,t ∈ Icc s T ∧ t-s=‖(zX t).1-(F.flow zY s).1‖ :=
  ⟨t,ht,by linarith⟩
 simpa only [branchTime,dite_eq_left hex] using hex.choose_spec
lemma PhaseFlowOn.branch_unique {E B:Field} {T s t:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase) (hs:s ∈ branchDomain F.flow zX zY T) (ht:t ∈ Icc s T) (he:t-s=‖(zX t).1-(F.flow zY s).1‖):t=branchTime F.flow zX zY T s:=by
 obtain ⟨hσ,hcone⟩:=F.branch_spec zX zY hs
 apply (zX.arrival_strictMono (hs.1.1.le.trans hs.1.2.le) (F.flow zY s).1).injOn
  ⟨hs.1.1.le.trans ht.1,ht.2⟩ ⟨hs.1.1.le.trans hσ.1,hσ.2⟩
 dsimp only
 linarith
lemma PhaseFlowOn.branch_time_mem {E B:Field} {T s:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (zY:Phase) (hs:s ∈ branchDomain F.flow zX zY T) (hne:(zX s).1 ≠ (F.flow zY s).1):s < branchTime F.flow zX zY T s ∧ branchTime F.flow zX zY T s < T:=by
  obtain ⟨ht,he⟩:=F.branch_spec zX zY hs
  constructor
  · by_contra h
    have hts:=le_antisymm (le_of_not_gt h) ht.1
    rw [hts,sub_self] at he
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp he.symm))
  · by_contra h
    have htT:=le_antisymm ht.2 (le_of_not_gt h)
    rw [htT] at he
    linarith [hs.2]
lemma exists_continuous_scalar_root {W:Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] {H:ℝ × W → ℝ} {L:(ℝ × W) →L[ℝ] ℝ} {t:ℝ} {p:W} (hH:HasStrictFDerivAt H L (t,p)) (hzero:H (t,p)=0) (hk:L (1,0) ≠ 0):∃ τ:W → ℝ,τ p=t ∧ ContinuousAt τ p ∧ ∀ᶠ q in 𝓝 p,H (τ q,q)=0:=by
  have hL (x:ℝ × W):L x=x.1*L (1,0)+L (0,x.2):=by
    have he:x=x.1 • (1,(0:W))+(0,x.2):=by ext <;> simp
    conv_lhs=>rw [he]
    rw [map_add,map_smul,smul_eq_mul]
  let A:(ℝ × W) →L[ℝ] (ℝ × W):=L.prod (ContinuousLinearMap.snd ℝ ℝ W)
  have hi:Function.Injective A:=by
    intro x y h
    have hh:L x=L y:=congrArg Prod.fst h
    have he:x.2=y.2:=by
      have he:=congrArg Prod.snd h
      exact he
    rw [hL x,hL y,he] at hh
    have hf:x.1=y.1:=(mul_right_cancel₀ hk) (add_right_cancel hh)
    exact Prod.ext hf he
  have hs:Function.Surjective A:=by
    intro y
    refine ⟨((y.1-L (0,y.2))/L (1,0),y.2),?_⟩
    apply Prod.ext
    · change L ((y.1-L (0,y.2))/L (1,0),y.2)=y.1
      rw [hL]
      dsimp only
      field_simp
      ring
    · rfl
  let e:(ℝ × W) ≃L[ℝ] (ℝ × W):=ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  let Φ:ℝ × W → ℝ × W:=fun z=>(H z,z.2)
  have hΦ:HasStrictFDerivAt Φ (e:(ℝ × W) →L[ℝ] (ℝ × W)) (t,p) :=
    hH.prodMk hasStrictFDerivAt_snd
  let Z:=hΦ.localInverse Φ e (t,p)
  have hZ:HasStrictFDerivAt Z (e.symm:(ℝ × W) →L[ℝ] (ℝ × W)) (0,p):=by
    simpa only [Φ,hzero] using hΦ.to_localInverse
  have hZ₀:Z (0,p)=(t,p):=by
    simpa only [Φ,hzero] using hΦ.localInverse_apply_image
  let τ:W → ℝ:=fun q=>(Z (0,q)).1
  have hc:ContinuousAt (fun q:W=>((0:ℝ),q)) p:=continuousAt_const.prodMk continuousAt_id
  refine ⟨τ,congrArg Prod.fst hZ₀,hZ.continuousAt.fst.comp hc,?_⟩
  have hev:∀ᶠ z in 𝓝 (0,p),Φ (Z z)=z:=by
    simpa only [Φ,hzero] using hΦ.eventually_right_inverse
  filter_upwards [hc.eventually hev] with q hq
  have he:(Z (0,q)).2=q:=congrArg Prod.snd hq
  have hh:H (Z (0,q))=0:=congrArg Prod.fst hq
  have hz:Z (0,q)=(τ q,q):=Prod.ext rfl he
  rwa [hz] at hh
def jointBranchDomain (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):Set (ℝ × Phase) :=
 {p | p.1 ∈ branchDomain α zX p.2 T ∧ (zX p.1).1 ≠ (α p.2 p.1).1}
lemma PhaseFlowOn.joint_position_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {p:ℝ × Phase} (hp:p.1 ∈ Ioo 0 T):ContinuousAt (fun q:ℝ × Phase=>(F.flow q.2 q.1).1) p :=
 (F.joint p.2 p.1 hp).continuousAt.fst
lemma PhaseFlowOn.isOpen_jointBranchDomain {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T):IsOpen (jointBranchDomain F.flow zX T):=by
 apply isOpen_iff_mem_nhds.mpr
 intro p hp
 have hY:=F.joint_position_continuousAt hp.1.1
 have hX:ContinuousAt (fun q:ℝ × Phase=>(zX q.1).1) p :=
  ((zX.cont.fst.continuousAt (Icc_mem_nhds hp.1.1.1 hp.1.1.2)).comp
   continuousAt_fst)
 have hd:ContinuousAt (fun q:ℝ × Phase=>q.1+‖(zX T).1-(F.flow q.2 q.1).1‖) p :=
  continuousAt_fst.add ((continuousAt_const.sub hY).norm)
 have ht:∀ᶠ q:ℝ × Phase in 𝓝 p,q.1 ∈ Ioo 0 T :=
  continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hp.1.1)
 have hb:=hd.eventually (isOpen_Iio.mem_nhds hp.1.2)
 have hn:=(hX.sub hY).eventually (isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr hp.2))
 filter_upwards [ht,hb,hn] with q hq hqt hqn
 exact ⟨⟨hq,hqt⟩,sub_ne_zero.mp hqn⟩
lemma PhaseFlowOn.joint_branch_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Phase} (hp:p ∈ jointBranchDomain F.flow zX T):ContinuousAt (fun q:ℝ × Phase=>branchTime F.flow zX q.2 T q.1) p:=by
 let t:=branchTime F.flow zX p.2 T p.1
 have ht:=F.branch_time_mem zX p.2 hp.1 hp.2
 have hti:t ∈ Ioo 0 T:=⟨hp.1.1.1.trans ht.1,ht.2⟩
 have hspec:=(F.branch_spec zX p.2 hp.1).2
 have hxy:(zX t).1 ≠ (F.flow p.2 p.1).1:=by
  intro he; rw [he,sub_self,norm_zero] at hspec; linarith [ht.1]
 let H:ℝ × (ℝ × Phase) → ℝ:=fun q=>q.1-q.2.1-‖(zX q.1).1-(F.flow q.2.2 q.2.1).1‖
 have hparam:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>q.2)
   (ContinuousLinearMap.snd ℝ ℝ (ℝ × Phase)) (t,p):=hasStrictFDerivAt_snd
 have htproj:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>q.1)
   (ContinuousLinearMap.fst ℝ ℝ (ℝ × Phase)) (t,p):=hasStrictFDerivAt_fst
 have hX:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>(zX q.1).1)
   ((ContinuousLinearMap.toSpanSingleton ℝ (velocity (zX t).2)).comp (ContinuousLinearMap.fst ℝ ℝ (ℝ × Phase))) (t,p) :=
  (zX.position_hasStrictDerivAt hti).hasStrictFDerivAt.comp (t,p) htproj
 have hY:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>(F.flow q.2.2 q.2.1).1)
   _ (t,p):=((F.joint p.2 p.1 hp.1.1).comp (t,p) hparam).fst
 have hN:=(hasStrictFDerivAt_norm_nonzero (sub_ne_zero.mpr hxy)).comp (t,p) (hX.sub hY)
 have hsproj:HasStrictFDerivAt (fun q:ℝ × (ℝ × Phase)=>q.2.1)
   ((ContinuousLinearMap.fst ℝ ℝ Phase).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Phase))) (t,p) :=
  hasStrictFDerivAt_fst.comp (t,p) hparam
 have hH:=(htproj.sub hsproj).sub hN
 have hroot:∃ L:(ℝ × (ℝ × Phase)) →L[ℝ] ℝ,
   HasStrictFDerivAt H L (t,p) ∧ L (1,0) =
    1-dot (‖(zX t).1-(F.flow p.2 p.1).1‖⁻¹ • ((zX t).1-(F.flow p.2 p.1).1)) (velocity (zX t).2):=by
  refine ⟨_,hH,?_⟩
  change 1 - (0:ℝ) - inner ℝ (‖(zX t).1-(F.flow p.2 p.1).1‖⁻¹ • ((zX t).1-(F.flow p.2 p.1).1))
   ((1:ℝ) • velocity (zX t).2 - (((0:ℝ) • lorentzField E B (p.1,F.flow p.2 p.1)+F.differential p.2 p.1 0).1))=_
  simp only [map_zero,one_smul,zero_smul,add_zero,Prod.fst_zero,sub_zero,← dot_eq_inner]
 obtain ⟨L,hL,hk⟩:=hroot
 have hkne:L (1,0) ≠ 0:=by rw [hk]; exact ne_of_gt (cone_deficit_positive hxy (zX t).2)
 obtain ⟨τ,hτ,hτc,hev⟩:=exists_continuous_scalar_root hL (by dsimp [H]; linarith) hkne
 have hle:∀ᶠ q in 𝓝 p,q.1 < τ q ∧ τ q < T:=by
  have hpos:0 < τ p-p.1:=by rw [hτ]; exact sub_pos.mpr ht.1
  have h1:∀ᶠ q in 𝓝 p,0 < τ q-q.1:=(hτc.sub continuousAt_fst).eventually (isOpen_Ioi.mem_nhds hpos)
  have hend:τ p < T:=by rw [hτ]; exact ht.2
  have h2:=hτc.eventually (isOpen_Iio.mem_nhds hend)
  filter_upwards [h1,h2] with q hq hqT
  exact ⟨sub_pos.mp hq,hqT⟩
 apply hτc.congr_of_eventuallyEq
 filter_upwards [hev,hle,(F.isOpen_jointBranchDomain zX).mem_nhds hp] with q hq hqt hqd
 exact (F.branch_unique zX q.2 hqd.1 ⟨hqt.1.le,hqt.2.le⟩ (by change H (τ q,q)=0 at hq; dsimp [H] at hq; linarith)).symm
lemma PhaseFlowOn.measurable_joint_flow_zero {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T):Measurable ((Ioo 0 T ×ˢ (univ:Set Phase)).indicator (fun p:ℝ × Phase=>F.flow p.2 p.1)):=by
 classical
 have hc:ContinuousOn (fun p:ℝ × Phase=>F.flow p.2 p.1)
   (Ioo 0 T ×ˢ (univ:Set Phase)) :=
  fun p hp=>(F.joint p.2 p.1 hp.1).continuousAt.continuousWithinAt
 have hh:=hc.measurable_piecewise
  (continuousOn_const (c:=(0:Phase))) (measurableSet_Ioo.prod MeasurableSet.univ)
 convert hh using 1
 funext p
 by_cases hp:p ∈ Ioo 0 T ×ˢ (univ:Set Phase) <;>
  simp [Set.indicator,Set.piecewise,hp]
def physicalCutoffCoordinates (T r:ℝ) (n v w:Vec):Fin 4 → ℝ :=
 ![1/q v,Real.sqrt ((1-dot n (velocity v))/2),
  Real.sqrt ((1-dot n (velocity w))/2),r/max 1 T]
lemma physicalCutoffCoordinates_pos {T r:ℝ} {n v w:Vec} (hn:‖n‖=1) (hr:0<r):∀ i,0<physicalCutoffCoordinates T r n v w i:=by
  intro i
  fin_cases i <;> simp only [physicalCutoffCoordinates]
  · exact one_div_pos.mpr (q_pos v)
  · exact Real.sqrt_pos.mpr (div_pos (cone_denom_pos v n hn) (by norm_num))
  · exact Real.sqrt_pos.mpr (div_pos (cone_denom_pos w n hn) (by norm_num))
  · exact div_pos hr (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
lemma real_deficit_le_two {n:Vec} (hn:‖n‖=1) (v:Vec):1-dot n (velocity v) ≤ 2:=by
 have h:=(abs_dot_le n (velocity v)).trans (by simpa only [hn,one_mul] using (norm_velocity_lt_one v).le)
 linarith [neg_abs_le (dot n (velocity v))]
lemma physicalCutoffCoordinates_le_one {T r:ℝ} {n v w:Vec} (hn:‖n‖=1) (hr:r ≤ max 1 T):∀ i,physicalCutoffCoordinates T r n v w i≤1:=by
  intro i
  fin_cases i <;> simp only [physicalCutoffCoordinates]
  · apply (div_le_one (q_pos v)).mpr
    have hs:=q_sq v
    nlinarith [q_pos v,sq_nonneg ‖v‖]
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith [real_deficit_le_two hn v]
  · apply (Real.sqrt_le_iff).mpr
    constructor
    · norm_num
    · nlinarith [real_deficit_le_two hn w]
  · exact (div_le_one (lt_of_lt_of_le (by norm_num) (le_max_left _ _))).mpr hr
lemma angularCoordinate_log_deriv {d:ℝ→ℝ} {d' t:ℝ}
    (hd:HasDerivAt d d' t) (hp:0<d t):deriv (fun s=>Real.sqrt (d s/2)) t / Real.sqrt (d t/2) = d'/(2*d t):=by
  have hhalf:0<d t/2:=by positivity
  have hs:=((hd.div_const 2).sqrt hhalf.ne').deriv
  rw [hs]
  have hq:=Real.sq_sqrt hhalf.le
  have hn:=(Real.sqrt_pos.mpr hhalf).ne'
  field_simp
  rw [hq]
  ring
lemma dyadicMultiFactor_curve_locally_finite {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {t:ℝ} (hg:∀ i,ContinuousAt (g i) t) (hx:∀ i,0<g i t):∃ N:ℕ,(∀ i,2≤(2:ℝ)^N*g i t) ∧
      ∀ᶠ r in 𝓝 t,∀ n : ι→ℕ,n∉dyadicBox ι N → dyadicMultiFactor n (fun i=>g i r)=0:=by
  classical
  have hp (i : ι):=pow_unbounded_of_one_lt (4/g i t) (by norm_num:(1:ℝ)<2)
  choose Ns hNs using hp
  let N:=∑ i,Ns i
  have hN (i : ι):4<(2:ℝ)^N*g i t:=by
    have hNi:Ns i≤ N:=Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    exact ((div_lt_iff₀ (hx i)).mp (hNs i)).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hNi) (hx i).le)
  refine ⟨N,fun i=>by linarith [hN i],?_⟩
  have he:∀ᶠ r in 𝓝 t,∀ i,g i t/2<g i r:=by
    apply Filter.eventually_all.mpr
    intro i
    exact (hg i).eventually (Ioi_mem_nhds (by linarith [hx i]))
  filter_upwards [he] with r hr n hn
  have hb:∃ i,N≤ n i:=by
    by_contra hb
    push Not at hb
    apply hn
    simpa only [dyadicBox,Fintype.mem_piFinset,Finset.mem_range] using hb
  obtain ⟨i,hi⟩:=hb
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply dyadicFactor_zero_large
  have hpN:0<(2:ℝ)^N:=by positivity
  have hpni:(2:ℝ)^N≤(2:ℝ)^(n i):=pow_le_pow_right₀ (by norm_num) hi
  have hgr:0≤ g i r:=le_of_lt ((by linarith [hx i]:0<g i t/2).trans (hr i))
  have hh:=mul_le_mul_of_nonneg_right hpni hgr
  have hh':=mul_lt_mul_of_pos_left (hr i) hpN
  linarith [hN i]
noncomputable def selectedDyadicBox {ι : Type*} [Fintype ι] (N:ℕ) (S:Set (ι→ℕ)):Finset (ι→ℕ):=by
  classical
  exact (dyadicBox ι N).filter (fun n=>n∈S)
def selectedDyadicCutoff {ι : Type*} [Fintype ι] (S:Set (ι→ℕ)) (x : ι→ℝ):ℝ :=
  ∑' n : ι→ℕ,S.indicator (fun n=>dyadicMultiFactor n x) n
lemma selectedDyadicCutoff_curve_eventually {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {t:ℝ} (hg:∀ i,ContinuousAt (g i) t) (hx:∀ i,0<g i t)
    (S:Set (ι→ℕ)):∃ N:ℕ,(∀ i,2≤(2:ℝ)^N*g i t) ∧
      (fun r=>selectedDyadicCutoff S (fun i=>g i r)) =ᶠ[𝓝 t]
        (fun r=>∑ n∈selectedDyadicBox N S,dyadicMultiFactor n (fun i=>g i r)):=by
  classical
  obtain ⟨N,hN,he⟩:=dyadicMultiFactor_curve_locally_finite hg hx
  refine ⟨N,hN,?_⟩
  filter_upwards [he] with r hr
  unfold selectedDyadicCutoff
  rw [tsum_eq_sum (s:=dyadicBox ι N) (fun n hn=>?_)]
  · simpa only [selectedDyadicBox,id_eq] using (Finset.sum_indicator_eq_sum_filter (dyadicBox ι N) (fun _ n=>dyadicMultiFactor n (fun i=>g i r)) (fun _=>S) id)
  · by_cases hs:n∈S
    · rw [indicator_of_mem hs,hr n hn]
    · exact indicator_of_notMem hs _
def receiverQ (a n h:Vec):Vec:=(1-dot n a) • h+dot a h • n
lemma receiverQ_add (a n h k:Vec):receiverQ a n (h+k)=receiverQ a n h+receiverQ a n k:=by
 simp only [receiverQ,dot_add_right,smul_add,add_smul]
 module
lemma receiverQ_smul (a n h:Vec) (c:ℝ):receiverQ a n (c • h)=c • receiverQ a n h:=by
 simp only [receiverQ,dot_smul_right,smul_add,smul_smul]
 module
def sourceNumerator (n u b:Vec):Vec:=(dot n b) • (n-u)-(1-dot n u) • b
lemma sourceNumerator_tangent (n u b:Vec) (hn : ‖n‖=1):dot n (sourceNumerator n u b)=0:=by
  simp only [sourceNumerator,dot_sub_right,dot_smul_right,dot_self,hn,one_pow]
  ring
lemma sourceNumerator_bound (v E B n:Vec) (hn : ‖n‖=1) :
    ‖sourceNumerator n (velocity v) (fderiv ℝ velocity v (E+cross (velocity v) B))‖ ≤
      5*(1-dot n (velocity v))*(q v)⁻¹*(goodField E B n+(1-dot n (velocity v))*‖B‖):=by
  let d:=1-dot n (velocity v)
  let b:=fderiv ℝ velocity v (E+cross (velocity v) B)
  have hd:0≤ d:=(cone_denom_pos v n hn).le
  have hq:0≤(q v)⁻¹:=(inv_pos.mpr (q_pos v)).le
  have hG:0≤ goodField E B n:=add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hb:=lorentz_source_acceleration_bound v E B n hn
  have hnb:=lorentz_source_normal_acceleration_bound v E B n hn
  have hnu : ‖n-velocity v‖≤ Real.sqrt (2*d):=by
    rw [norm_sub_rev]
    exact velocity_normal_distance_bound v n hn
  have hprod : |dot n b| *‖n-velocity v‖ ≤
      (q v)⁻¹*(2*d)*(goodField E B n+d*‖B‖):=by
    calc
      _ ≤ ((q v)⁻¹*Real.sqrt (2*d)*(goodField E B n+d*‖B‖))*Real.sqrt (2*d) :=
        mul_le_mul hnb hnu (norm_nonneg _) (by positivity)
      _ = (q v)⁻¹*(Real.sqrt (2*d))^2*(goodField E B n+d*‖B‖):=by ring
      _ = _:=by rw [Real.sq_sqrt (mul_nonneg (by norm_num:(0:ℝ)≤2) hd)]
  have hdb:=mul_le_mul_of_nonneg_left hb hd
  calc
    _ ≤ |dot n b| *‖n-velocity v‖+d*‖b‖:=by
      exact (norm_sub_le _ _).trans (by rw [norm_smul,norm_smul,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg hd])
    _ ≤ _:=by nlinarith [mul_nonneg (mul_nonneg hd hq) hG]
def transverseProjection (w h:Vec):Vec:=velocityProjection (‖w‖⁻¹ • w) h
lemma transverseProjection_norm (w h:Vec) : ‖transverseProjection w h‖≤‖h‖:=by
  apply velocityProjection_norm
  by_cases hw:w=0
  · simp [hw]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
lemma velocityProjection_smul (u h:Vec) (c:ℝ):velocityProjection u (c • h)=c • velocityProjection u h:=by
  simp only [velocityProjection,dot_smul_right,smul_sub,smul_smul]
lemma transverseProjection_velocity (w:Vec):transverseProjection w (velocity w)=0:=by
  by_cases hw:w=0
  · simp [hw,transverseProjection,velocityProjection,velocity,dot]
  · have hn:=norm_ne_zero_iff.mpr hw
    have hq:=(q_pos w).ne'
    ext i
    simp only [transverseProjection,velocityProjection,velocity,dot_smul_left,dot_smul_right,
      dot_self,PiLp.sub_apply,PiLp.smul_apply,PiLp.zero_apply,smul_eq_mul]
    field_simp
    ring
lemma transverseProjection_normal_bound (w n:Vec) (hn : ‖n‖=1) :
    ‖transverseProjection w n‖≤ Real.sqrt (2*(1-dot n (velocity w))):=by
  have he:transverseProjection w n=transverseProjection w (n-velocity w):=by
    have h:=velocityProjection_add (‖w‖⁻¹ • w) (n-velocity w) (velocity w)
    rw [sub_add_cancel] at h
    change transverseProjection w n=transverseProjection w (n-velocity w)+transverseProjection w (velocity w) at h
    rwa [transverseProjection_velocity,add_zero] at h
  rw [he]
  exact (transverseProjection_norm _ _).trans (by simpa only [norm_sub_rev] using velocity_normal_distance_bound w n hn)
lemma transverse_receiverQ_tangent_bound (w n h:Vec) (hn : ‖n‖=1) (hh:dot n h=0) :
    ‖transverseProjection w (receiverQ (velocity w) n h)‖≤3*(1-dot n (velocity w))*‖h‖:=by
  let D:=1-dot n (velocity w)
  have hD:0≤ D:=(cone_denom_pos w n hn).le
  have ha : |dot (velocity w) h|≤ Real.sqrt (2*D)*‖h‖:=by
    rw [show dot (velocity w) h=dot (velocity w-n) h by rw [dot_sub_left,hh,sub_zero]]
    exact (abs_dot_le _ _).trans (mul_le_mul_of_nonneg_right
      (velocity_normal_distance_bound w n hn) (norm_nonneg h))
  have hp:=transverseProjection_normal_bound w n hn
  have he:transverseProjection w (receiverQ (velocity w) n h)=
      D • transverseProjection w h+dot (velocity w) h • transverseProjection w n:=by
    exact (velocityProjection_add _ _ _).trans
      (congrArg₂ (·+·) (velocityProjection_smul _ _ _) (velocityProjection_smul _ _ _))
  rw [he]
  calc
    _ ≤ ‖D • transverseProjection w h‖+‖dot (velocity w) h • transverseProjection w n‖:=norm_add_le _ _
    _ = D*‖transverseProjection w h‖+|dot (velocity w) h| *‖transverseProjection w n‖:=by
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hD]
    _ ≤ D*‖h‖+(Real.sqrt (2*D)*‖h‖)*Real.sqrt (2*D) :=
      add_le_add (mul_le_mul_of_nonneg_left (transverseProjection_norm _ _) hD)
        (mul_le_mul ha hp (norm_nonneg _) (by positivity))
    _ = D*‖h‖+(Real.sqrt (2*D))^2*‖h‖:=by ring
    _ = _:=by rw [Real.sq_sqrt (by positivity:0≤2*D)]; ring
lemma transverse_receiverQ_source_bound (w v E B n:Vec) (hn : ‖n‖=1) :
    ‖transverseProjection w (receiverQ (velocity w) n
        (sourceNumerator n (velocity v) (fderiv ℝ velocity v (E+cross (velocity v) B))))‖ ≤
      15*(1-dot n (velocity w))*(1-dot n (velocity v))*(q v)⁻¹*
        (goodField E B n+(1-dot n (velocity v))*‖B‖):=by
  apply (transverse_receiverQ_tangent_bound _ _ _ hn (sourceNumerator_tangent _ _ _ hn)).trans
  convert mul_le_mul_of_nonneg_left (sourceNumerator_bound v E B n hn)
    (show 0≤3*(1-dot n (velocity w)) by positivity [cone_denom_pos w n hn]) using 1
  ring
def labelOccupation (f₀:Phase → ℝ) (H:Phase → Set ℝ):ENNReal :=
 ∫⁻ z,ENNReal.ofReal (f₀ z)*volume (H z)
lemma lintegral_radial_measure {f:ℝ → ENNReal} (hf:Measurable f):(∫⁻ r:Ioi (0:ℝ),f r ∂Measure.volumeIoiPow 2)=∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (r^2)*f r:=by
  have hpow:Measurable (fun r:Ioi (0:ℝ)=>ENNReal.ofReal (r.1^2)) :=
    (measurable_subtype_coe.pow_const 2).ennreal_ofReal
  calc
    _ = ∫⁻ r:Ioi (0:ℝ),ENNReal.ofReal (r.1^2)*f r.1 ∂volume.comap Subtype.val :=
      lintegral_withDensity_eq_lintegral_mul _ hpow (hf.comp measurable_subtype_coe)
    _ = _:=lintegral_subtype_comap (μ:=volume) measurableSet_Ioi
      (fun r:ℝ=>ENNReal.ofReal (r^2)*f r)
lemma lintegral_polar {f:Vec → ENNReal} (hf:Measurable f):(∫⁻ y:Vec,f y)=∫⁻ n:Sphere,∫⁻ r in Ioi (0:ℝ),ENNReal.ofReal (r^2)*f (r • n.1) ∂volume ∂sphereMeasure:=by
  calc
    _ = ∫⁻ z:({0}ᶜ:Set Vec),f z.1 ∂volume.comap Subtype.val:=by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl f,restrict_compl_singleton]
    _ = ∫⁻ p:Sphere × Ioi (0:ℝ),f (p.2.1 • p.1.1)
        ∂sphereMeasure.prod (Measure.volumeIoiPow 2):=by
      have h:=(volume:Measure Vec).measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
        (Homeomorph.measurableEmbedding _)
        (fun p=>f (((homeomorphUnitSphereProd Vec).symm p).1))
      simpa only [Homeomorph.symm_apply_apply,homeomorphUnitSphereProd_symm_apply_coe,
        finrank_euclideanSpace_fin,Nat.reduceSub] using h
    _ = ∫⁻ n:Sphere,∫⁻ r:Ioi (0:ℝ),f (r.1 • n.1) ∂Measure.volumeIoiPow 2
        ∂sphereMeasure:=by
      apply lintegral_prod
      exact (hf.comp ((measurable_subtype_coe.comp measurable_snd).smul
        (measurable_subtype_coe.comp measurable_fst))).aemeasurable
    _ = _:=by
      apply lintegral_congr
      intro n
      exact lintegral_radial_measure (hf.comp (measurable_id.smul_const _))
lemma ReceiverCurve.receiver_lintegral {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T) (g:Vec → ENNReal):∫⁻ y in ball (z T).1 (T-s),g y=∫⁻ w in receiverRadialDomain s T,ENNReal.ofReal (1-dot (‖w‖⁻¹ • w) (velocity (z (s+‖w‖)).2))*g (receiverRadial z s w):=by
  have hd:∀ w ∈ receiverRadialDomain s T,
      HasFDerivWithinAt (receiverRadial z s)
        (fderiv ℝ (receiverRadial z s) w) (receiverRadialDomain s T) w :=
    fun w hw=>(z.receiver_differential hs.1 hw).differentiableAt.hasFDerivAt.hasFDerivWithinAt
  calc
    _ = ∫⁻ y in receiverRadial z s '' receiverRadialDomain s T,g y:=by
      apply setLIntegral_congr
      rw [z.receiver_image hs]
      exact (sdiff_null_ae_eq_self (measure_singleton (z s).1)).symm
    _ = ∫⁻ w in receiverRadialDomain s T,
        ENNReal.ofReal |(fderiv ℝ (receiverRadial z s) w).det| * g (receiverRadial z s w) :=
      lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (isOpen_receiverRadialDomain s T).measurableSet
        hd (z.receiver_injective hs) g
    _ = _:=by
      apply setLIntegral_congr_fun (isOpen_receiverRadialDomain s T).measurableSet
      intro w hw; dsimp only; rw [z.receiver_jacobian hs.1 hw]
lemma PhaseFlowOn.lintegral_comp {E B:Field} {T t:ℝ} (F:PhaseFlowOn E B T) (ht:t ∈ Icc 0 T) (g:Phase → ENNReal):∫⁻ z,g (F.flow z t)=∫⁻ z,g z:=by
 have hh:=lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
  (s:=univ) MeasurableSet.univ
  (fun z _=>(F.label z t ht).hasFDerivWithinAt) (F.bijective t ht).1.injOn g
 simpa only [Set.image_univ,(F.bijective t ht).2.range_eq,setLIntegral_univ,
  F.det_one _ _ ht,abs_one,ENNReal.ofReal_one,one_mul] using hh.symm
lemma label_hit_tonelli {f₀:Phase → ℝ} (hf₀:Measurable f₀) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):(∫⁻ s:ℝ,∫⁻ z:Phase,H.indicator (fun p:ℝ × Phase=>ENNReal.ofReal (f₀ p.2)) (s,z))=∫⁻ z:Phase,ENNReal.ofReal (f₀ z)*volume {s:ℝ | (s,z) ∈ H}:=by
  have hm:Measurable (H.indicator (fun p:ℝ × Phase=>ENNReal.ofReal (f₀ p.2))) :=
    ((hf₀.comp measurable_snd).ennreal_ofReal).indicator hH
  rw [lintegral_lintegral_swap (f:=fun s z=>H.indicator
    (fun p:ℝ × Phase=>ENNReal.ofReal (f₀ p.2)) (s,z)) hm.aemeasurable]
  apply lintegral_congr
  intro z
  have hs:MeasurableSet {s:ℝ | (s,z) ∈ H} :=
    hH.preimage (measurable_id.prodMk measurable_const)
  calc
    _ = ∫⁻ s:ℝ,ENNReal.ofReal (f₀ z)*{s:ℝ | (s,z) ∈ H}.indicator 1 s:=by
      apply lintegral_congr
      intro s
      by_cases h:(s,z) ∈ H <;> simp [Set.indicator,h]
    _ = _:=by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_indicator_one hs]
lemma PhaseFlowOn.transport_weight_lintegral {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {t:ℝ} (ht:t ∈ Icc 0 T) (g:Phase → ENNReal):(∫⁻ z,ENNReal.ofReal (f (t,z))*g z)=∫⁻ z,ENNReal.ofReal (f (0,z))*g (F.flow z t):=by
 rw [← F.lintegral_comp ht (fun z=>ENNReal.ofReal (f (t,z))*g z)]
 apply lintegral_congr
 intro z
 rw [F.transport hf heq ht]
def phaseHits (α:Phase → ℝ → Phase) (T:ℝ) (H:Set (ℝ × Phase)):Set (ℝ × Phase) :=
 {p | p.1 ∈ Ioo 0 T ∧ (p.1,α p.2 p.1) ∈ H}
lemma PhaseFlowOn.measurable_phaseHits {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):MeasurableSet (phaseHits F.flow T H):=by
  let α₀:=(Ioo 0 T ×ˢ (univ:Set Phase)).indicator (fun p:ℝ × Phase=>F.flow p.2 p.1)
  have hm:Measurable (fun p:ℝ × Phase=>(p.1,α₀ p)) :=
    measurable_fst.prodMk F.measurable_joint_flow_zero
  have he:phaseHits F.flow T H=(Ioo 0 T ×ˢ (univ:Set Phase)) ∩
      (fun p:ℝ × Phase=>(p.1,α₀ p)) ⁻¹' H:=by
    ext p
    by_cases hp:p.1 ∈ Ioo 0 T
    · simp only [phaseHits,mem_ofPred_eq,hp,true_and,mem_inter_iff,mem_prod,
        mem_univ,and_true,mem_preimage,α₀,Set.indicator_of_mem (show p ∈ Ioo 0 T ×ˢ (univ:Set Phase) from ⟨hp,mem_univ _⟩)]
    · simp only [phaseHits,mem_ofPred_eq,hp,false_and,mem_inter_iff,mem_prod,
        mem_univ,and_true]
  rw [he]
  exact (measurableSet_Ioo.prod MeasurableSet.univ).inter (hH.preimage hm)
lemma PhaseFlowOn.phase_occupation_identity {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (hT:0 ≤ T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):(∫⁻ t in Ioo 0 T,∫⁻ z:Phase,H.indicator (fun p=>ENNReal.ofReal (f p)) (t,z))=labelOccupation (fun z=>f (0,z)) (fun z=>{t | (t,z) ∈ phaseHits F.flow T H}):=by
  have hf₀:Measurable (fun z:Phase=>f (0,z)) :=
    (hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _=>⟨⟨le_rfl,hT⟩,mem_univ _⟩)).measurable
  have hfixed (t:ℝ) (ht:t ∈ Ioo 0 T):(∫⁻ z:Phase,H.indicator (fun p=>ENNReal.ofReal (f p)) (t,z)) =
        ∫⁻ z:Phase,(phaseHits F.flow T H).indicator
          (fun p:ℝ × Phase=>ENNReal.ofReal (f (0,p.2))) (t,z):=by
    calc
      _ = ∫⁻ z:Phase,ENNReal.ofReal (f (t,z))*H.indicator 1 (t,z):=by
        apply lintegral_congr
        intro z
        by_cases h:(t,z) ∈ H <;> simp [Set.indicator,h]
      _ = ∫⁻ z:Phase,ENNReal.ofReal (f (0,z))*H.indicator 1 (t,F.flow z t) :=
        F.transport_weight_lintegral hf heq (Ioo_subset_Icc_self ht) _
      _ = _:=by
        apply lintegral_congr
        intro z
        by_cases h:(t,F.flow z t) ∈ H
        · rw [Set.indicator_of_mem h,Set.indicator_of_mem
              (show (t,z) ∈ phaseHits F.flow T H from ⟨ht,h⟩)]
          simp
        · rw [Set.indicator_of_notMem h,Set.indicator_of_notMem
              (show (t,z) ∉ phaseHits F.flow T H from fun hh=>h hh.2)]
          simp
  calc
    _ = ∫⁻ t:ℝ,∫⁻ z:Phase,(phaseHits F.flow T H).indicator
        (fun p:ℝ × Phase=>ENNReal.ofReal (f (0,p.2))) (t,z):=by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro t
      by_cases ht:t ∈ Ioo 0 T
      · rw [Set.indicator_of_mem ht]
        exact hfixed t ht
      · rw [Set.indicator_of_notMem ht]
        symm
        calc
          _ = ∫⁻ _z:Phase,(0:ENNReal):=by
            apply lintegral_congr
            intro z
            exact Set.indicator_of_notMem (fun h=>ht h.1) _
          _ = _:=lintegral_zero
    _ = _:=label_hit_tonelli hf₀ (F.measurable_phaseHits hH)
lemma labelOccupation_le_duration_mass {f₀:Phase → ℝ} {H:Phase → Set ℝ} {Z:Set Phase} (hZ:MeasurableSet Z) {D:ℝ} (hD:∀ z,volume (H z)≤ENNReal.ofReal D) (hz:∀ z,(H z).Nonempty → z∈Z):labelOccupation f₀ H ≤ ENNReal.ofReal D*∫⁻ z in Z,ENNReal.ofReal (f₀ z):=by
  rw [← lintegral_indicator hZ,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases he:(H z).Nonempty
  · rw [indicator_of_mem (hz z he)]
    calc
      _ ≤ ENNReal.ofReal (f₀ z)*ENNReal.ofReal D:=by gcongr; exact hD z
      _ = _:=mul_comm _ _
  · simp only [not_nonempty_iff_eq_empty.mp he,measure_empty,mul_zero,zero_le]
lemma PhaseFlowOn.restricted_label_mass_bound {s:Solution} {T t p:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (ht:t∈Icc 0 T) {Z:Set Phase} (hZ:MeasurableSet Z) {G:Set (ℝ × Phase)} (hmom:∀ z∈Z,p≤q (F.flow z t).2) (hG:∀ z∈Z,(t,F.flow z t)∈G):ENNReal.ofReal p*(∫⁻ z in Z,ENNReal.ofReal (s.f (0,z))) ≤ ∫⁻ z:Phase,G.indicator (fun p=>ENNReal.ofReal (q p.2.2*s.f p)) (t,z):=by
  rw [← lintegral_indicator hZ,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← F.lintegral_comp ht (fun z=>G.indicator (fun p=>ENNReal.ofReal (q p.2.2*s.f p)) (t,z))]
  apply lintegral_mono
  intro z
  dsimp only
  by_cases hz:z∈Z
  · rw [indicator_of_mem hz,indicator_of_mem (hG z hz),F.transport hs.f_smooth hs.vlasov ht,
      ENNReal.ofReal_mul (q_pos _).le]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (hmom z hz)) le_rfl
  · rw [indicator_of_notMem hz,mul_zero]
    exact zero_le
lemma PhaseFlowOn.position_lipschitz {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (z:Phase):LipschitzOnWith 1 (fun t=>(F.flow z t).1) (Icc 0 T):=by
 apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
  (fun t ht=>(F.ode z t ht).fst)
 intro t _
 exact_mod_cast (norm_velocity_lt_one (F.flow z t).2).le
lemma PhaseFlowOn.continuousOn_joint {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (hT:0≤T) (hE:ContinuousOn E (Icc 0 T ×ˢ (univ:Set Vec))) (hB:ContinuousOn B (Icc 0 T ×ˢ (univ:Set Vec))):ContinuousOn (fun p:ℝ × Phase=>F.flow p.2 p.1) (Icc 0 T ×ˢ (univ:Set Phase)):=by
  intro p hp
  obtain ⟨M,hM⟩:=(isCompact_Icc.prod (isCompact_closedBall p.2.1 (T+1))).bddAbove_image
    ((hE.norm.add hB.norm).mono (prod_mono Subset.rfl (subset_univ _)))
  let L:ℝ≥0:=⟨max 1 M,zero_le_one.trans (le_max_left _ _)⟩
  have hpos (z:Phase) (hz:z ∈ ball p.2 (1/2:ℝ)) (t:ℝ) (ht:t ∈ Icc 0 T):(F.flow z t).1 ∈ closedBall p.2.1 (T+1):=by
    have hh:=(F.position_lipschitz z).dist_le_mul t ht 0 ⟨le_rfl,hT⟩
    simp only [F.initial,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] at hh
    have hz':dist z.1 p.2.1 < (1/2:ℝ):=(le_max_left _ _).trans_lt hz
    exact (dist_triangle _ z.1 _).trans (add_le_add hh hz'.le) |>.trans (by linarith [ht.2])
  have hLip (z:Phase) (hz:z ∈ ball p.2 (1/2:ℝ)):LipschitzOnWith L (F.flow z) (Icc 0 T):=by
    apply (convex_Icc 0 T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le (F.ode z)
    intro t ht
    apply NNReal.coe_le_coe.mp
    change ‖lorentzField E B (t,F.flow z t)‖ ≤ max 1 M
    rw [lorentzField,lorentzPhase,Prod.norm_def]
    apply max_le
    · exact (norm_velocity_lt_one _).le.trans (le_max_left _ _)
    · calc
        _ ≤ ‖E (t,(F.flow z t).1)‖+‖B (t,(F.flow z t).1)‖:=by
          exact (norm_add_le _ _).trans (add_le_add le_rfl
            ((norm_cross_le _ _).trans
              (mul_le_of_le_one_left (norm_nonneg _) (norm_velocity_lt_one _).le)))
        _ ≤ M:=hM ⟨(t,(F.flow z t).1),⟨ht,hpos z hz t ht⟩,rfl⟩
        _ ≤ _:=le_max_right _ _
  have hc:ContinuousAt (fun z=>F.flow z p.1) p.2:=(F.label p.2 p.1 hp.1).continuousAt
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hlabel⟩:=Metric.continuousAt_iff.mp hc (ε/2) (by positivity)
  refine ⟨min (1/2:ℝ) (min δ (ε/(2*((L:ℝ)+1)))),by positivity,?_⟩
  intro q hq hdist
  have hd₁:dist q.1 p.1 < ε/(2*((L:ℝ)+1)) :=
    (le_max_left _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hd₂:dist q.2 p.2 < δ :=
    (le_max_right _ _).trans_lt (hdist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have hqball:q.2 ∈ ball p.2 (1/2:ℝ) :=
    (le_max_right _ _).trans_lt (hdist.trans_le (min_le_left _ _))
  have hh:(L:ℝ)*dist q.1 p.1 < ε/2:=by
    have hh:=(lt_div_iff₀ (show 0<2*((L:ℝ)+1) by positivity)).mp hd₁
    nlinarith [dist_nonneg (x:=q.1) (y:=p.1)]
  exact (dist_triangle _ (F.flow q.2 p.1) _).trans_lt
    (add_lt_add_of_le_of_lt ((hLip q.2 hqball).dist_le_mul q.1 hq.1 p.1 hp.1)
      (hlabel hd₂) |>.trans_le (by linarith))
lemma compact_hit_labels {A:Type*} [TopologicalSpace A] [T2Space A] {S:Set A} {T:ℝ} (hS:IsCompact S) {H:Set (ℝ × ℝ × A)} (hH:IsClosed H):IsCompact {a | a ∈ S ∧ ∃ t ∈ Icc 0 T,∃ s ∈ Icc 0 T,(t,s,a) ∈ H}:=by
  have hc:IsCompact ((Icc 0 T ×ˢ (Icc 0 T ×ˢ S)) ∩ H) :=
    (isCompact_Icc.prod (isCompact_Icc.prod hS)).inter_right hH
  have heq:(fun p:ℝ × ℝ × A=>p.2.2) '' ((Icc 0 T ×ˢ (Icc 0 T ×ˢ S)) ∩ H) =
      {a | a ∈ S ∧ ∃ t ∈ Icc 0 T,∃ s ∈ Icc 0 T,(t,s,a) ∈ H}:=by
    ext a
    constructor
    · rintro ⟨⟨t,s,b⟩,⟨⟨ht,hs,hb⟩,hh⟩,rfl⟩
      exact ⟨hb,t,ht,s,hs,hh⟩
    · rintro ⟨ha,t,ht,s,hs,hh⟩
      exact ⟨(t,s,a),⟨⟨ht,hs,ha⟩,hh⟩,rfl⟩
  rw [← heq]
  exact hc.image (continuous_snd.comp continuous_snd)
lemma ReceiverCurve.receiver_polar_lintegral {T s:ℝ} (z:ReceiverCurve T) (hs:s ∈ Icc 0 T) {g:Vec → ENNReal} (hg:Measurable g):(∫⁻ y in ball (z T).1 (T-s),g y)=∫⁻ n:Sphere,∫⁻ r in Ioo (0:ℝ) (T-s),ENNReal.ofReal (r^2*(1-dot n.1 (velocity (z (s+r)).2)))*g ((z (s+r)).1-r • n.1) ∂volume ∂sphereMeasure:=by
  classical
  let S:=receiverRadialDomain s T
  have hS:MeasurableSet S:=(isOpen_receiverRadialDomain s T).measurableSet
  let Ψ:Vec → Phase:=S.indicator (fun w=>z (s+‖w‖))
  have hcΨ:ContinuousOn (fun w:Vec=>z (s+‖w‖)) S :=
    z.cont.comp (continuousOn_const.add continuousOn_id.norm) (fun w hw=>⟨by linarith [hw.1,hs.1],hw.2.le⟩)
  have hmΨ:Measurable Ψ:=by
    have h:=hcΨ.measurable_piecewise (continuousOn_const (c:=(0:Phase))) hS
    convert h using 1; funext w; by_cases hw:w ∈ S <;> simp [Ψ,Set.piecewise,hw]
  let R:Vec → Vec:=S.indicator (receiverRadial z s)
  have hcR:ContinuousOn (receiverRadial z s) S :=
    fun w hw=>(z.receiver_differential hs.1 hw).continuousAt.continuousWithinAt
  have hmR:Measurable R:=by
    have h:=hcR.measurable_piecewise (continuousOn_const (c:=(0:Vec))) hS
    convert h using 1; funext w; by_cases hw:w ∈ S <;> simp [R,Set.piecewise,hw]
  have hmK:Measurable (fun w:Vec=>ENNReal.ofReal
      (1-dot (‖w‖⁻¹ • w) (velocity (Ψ w).2))*g (R w)):=by
    simp only [dot_eq_inner]
    exact ((measurable_const.sub
      ((measurable_id.norm.inv.smul measurable_id).inner
        ((contDiff_velocity (k:=1)).continuous.measurable.comp hmΨ.snd))).ennreal_ofReal).mul (hg.comp hmR)
  let H:Vec → ENNReal:=S.indicator
    (fun w=>ENNReal.ofReal (1-dot (‖w‖⁻¹ • w) (velocity (z (s+‖w‖)).2))*g (receiverRadial z s w))
  have hH:Measurable H:=by
    convert hmK.indicator hS using 1; funext w; by_cases hw:w ∈ S <;> simp [H,Ψ,R,Set.indicator,hw]
  rw [z.receiver_lintegral hs g,← lintegral_indicator hS]
  change (∫⁻ w,H w)=_
  rw [lintegral_polar hH]
  apply lintegral_congr
  intro n
  let k:ℝ → ENNReal:=fun r=>ENNReal.ofReal
    (r^2*(1-dot n.1 (velocity (z (s+r)).2)))*g ((z (s+r)).1-r • n.1)
  have hn:‖n.1‖=1:=mem_sphere_zero_iff_norm.mp n.2
  have he:∀ r ∈ Ioi (0:ℝ),ENNReal.ofReal (r^2)*H (r • n.1)=(Iio (T-s)).indicator k r:=by
    intro r hr
    have hnorm:‖r • n.1‖=r:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hn,mul_one]
    have hd:r • n.1 ∈ S ↔ r < T-s:=by
      change 0 < ‖r • n.1‖ ∧ s+‖r • n.1‖ < T ↔ _
      rw [hnorm]; exact ⟨fun h=>by linarith [h.2],fun h=>⟨hr,by linarith⟩⟩
    by_cases h:r < T-s
    · rw [show H (r • n.1)=_ from Set.indicator_of_mem (hd.mpr h) _,
        Set.indicator_of_mem (show r ∈ Iio (T-s) from h)]
      dsimp only [k,receiverRadial]
      have hnsmul:r⁻¹ • (r • n.1)=n.1:=by rw [smul_smul,inv_mul_cancel₀ (ne_of_gt hr),one_smul]
      rw [hnorm,hnsmul,ENNReal.ofReal_mul (sq_nonneg r),mul_assoc]
    · rw [show H (r • n.1)=0 from Set.indicator_of_notMem (fun hh=>h (hd.mp hh)) _,mul_zero,
        Set.indicator_of_notMem (show r ∉ Iio (T-s) from h)]
  calc
    _ = ∫⁻ r in Ioi (0:ℝ),(Iio (T-s)).indicator k r:=setLIntegral_congr_fun measurableSet_Ioi he
    _ = ∫⁻ r in Ioi (0:ℝ) ∩ Iio (T-s),k r:=by
      simpa only [inter_comm] using (setLIntegral_indicator (μ:=(volume:Measure ℝ)) (t:=Ioi (0:ℝ)) measurableSet_Iio k)
    _ = _:=rfl
def spaceConeDomain (_α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):Set (ℝ × Phase) :=
 {p | p.1 ∈ Ioo 0 T ∧ p.2.1 ∈ ball (zX T).1 (T-p.1)}
def coneOccupation (_α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (f:Particle) (H:Set (ℝ × Phase)):ENNReal :=
 ∫⁻ s in Ioo (0:ℝ) T,∫⁻ n:Sphere,∫⁻ r in Ioo (0:ℝ) (T-s),
  ENNReal.ofReal (r^2*(1-dot n.1 (velocity (zX (s+r)).2))) *
   ∫⁻ v:Vec,H.indicator (fun p=>ENNReal.ofReal (f p))
    (s,((zX (s+r)).1-r • n.1,v)) ∂volume ∂volume ∂sphereMeasure
lemma PhaseFlowOn.cone_occupation_identity {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (hT:0 ≤ T) (zX:ReceiverCurve T) {f:Particle} (hf:ContDiffOn ℝ 1 f (Icc 0 T ×ˢ (univ:Set Phase))) (heq:VlasovOn f E B T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H) (hsub:H ⊆ spaceConeDomain F.flow zX T):coneOccupation F.flow zX T f H=labelOccupation (fun z=>f (0,z)) (fun z=>{t | (t,z) ∈ phaseHits F.flow T H}):=by
  rw [← F.phase_occupation_identity hT hf heq hH]
  unfold coneOccupation
  symm
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hfs:Continuous (fun z:Phase=>f (s,z)) :=
    hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _=>⟨Ioo_subset_Icc_self hs,mem_univ _⟩)
  have hm:Measurable (fun z:Phase=>H.indicator (fun p=>ENNReal.ofReal (f p)) (s,z)):=by
    exact hfs.measurable.ennreal_ofReal.indicator
      (hH.preimage (measurable_const.prodMk measurable_id))
  let g:Vec → ENNReal:=fun y=>∫⁻ v:Vec,
    H.indicator (fun p=>ENNReal.ofReal (f p)) (s,(y,v))
  have hgm:Measurable g:=hm.lintegral_prod_right'
  calc
    _ = ∫⁻ y:Vec,g y:=lintegral_prod _ hm.aemeasurable
    _ = ∫⁻ y in ball (zX T).1 (T-s),g y:=by
      rw [← lintegral_indicator measurableSet_ball]
      apply lintegral_congr
      intro y
      by_cases hy:y ∈ ball (zX T).1 (T-s)
      · exact (Set.indicator_of_mem hy g).symm
      · rw [Set.indicator_of_notMem hy]
        apply lintegral_eq_zero_of_ae_eq_zero
        apply ae_of_all
        intro v
        have hp:(s,(y,v)) ∉ H:=fun hp=>hy (hsub hp).2
        exact Set.indicator_of_notMem hp (fun p=>ENNReal.ofReal (f p))
    _ = _:=zX.receiver_polar_lintegral (Ioo_subset_Icc_self hs) hgm
lemma dot_zero_right_rvm (a:Vec):dot a 0=0:=by simp [dot]
lemma hasDerivAt_norm_nonzero {Y:ℝ → Vec} {u:Vec} {s:ℝ}
    (hY:HasDerivAt Y u s) (h0:Y s≠0):HasDerivAt (fun t=>‖Y t‖) (dot (Y s) u / ‖Y s‖) s:=by
  have hn:=(hY.differentiableAt.norm ℝ h0).hasDerivAt
  have he:=(hn.pow 2).unique hY.norm_sq
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,← dot_eq_inner] at he
  have hr : ‖Y s‖≠0:=norm_ne_zero_iff.mpr h0
  have he' : deriv (fun t=>‖Y t‖) s = dot (Y s) u / ‖Y s‖:=by
    apply (eq_div_iff hr).mpr
    linarith
  rwa [he'] at hn
lemma hasDerivAt_line_rvm (y u:Vec):HasDerivAt (fun s:ℝ=>y+s • u) u 0:=by
  have hh:=(hasDerivAt_const (0:ℝ) y).add ((hasDerivAt_id (0:ℝ)).smul_const u)
  change HasDerivAt (fun s:ℝ=>y+s • u) (0+(1:ℝ) • u) 0 at hh
  simpa only [zero_add,one_smul] using hh
lemma contDiff_dot_pair {k:ℕ∞ω}:ContDiff ℝ k (fun z:Vec × Vec=>dot z.1 z.2):=by
  unfold dot
  fun_prop
lemma PhaseFlowOn.cone_occupation_energy_bound {s:Solution} {T p a b:ℝ} (F:PhaseFlowOn s.E s.B T) (hT:0 ≤ T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H) (hsub:H ⊆ spaceConeDomain F.flow zX T) (hp:0 ≤ p) (htime:∀ t z,(t,z) ∈ H → t ∈ Icc a b) (hmom:∀ t z,(t,z) ∈ H → p ≤ q z.2):ENNReal.ofReal p*coneOccupation F.flow zX T s.f H ≤ ENNReal.ofReal (b-a)*ENNReal.ofReal (s.E_cap):=by
  rw [F.cone_occupation_identity hT zX hs.f_smooth hs.vlasov hH hsub,
    ← F.phase_occupation_identity hT hs.f_smooth hs.vlasov hH,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  let C:=ENNReal.ofReal (s.E_cap)
  have hpoint (t:ℝ) (ht:t ∈ Ioo 0 T):ENNReal.ofReal p*(∫⁻ z:Phase,H.indicator (fun x=>ENNReal.ofReal (s.f x)) (t,z)) ≤
        (Icc a b).indicator (fun _=>C) t:=by
    by_cases hti:t ∈ Icc a b
    · rw [Set.indicator_of_mem hti,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply le_trans (lintegral_mono (fun z=>?_)) (hs.phase_energy_bound (Ioo_subset_Icc_self ht))
      by_cases hz:(t,z) ∈ H
      · rw [Set.indicator_of_mem hz,← ENNReal.ofReal_mul hp]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (hmom t z hz) (hs.nonnegative t (Ioo_subset_Icc_self ht) z))
      · rw [Set.indicator_of_notMem hz,mul_zero]
        exact bot_le
    · rw [Set.indicator_of_notMem hti]
      have hz:(∫⁻ z:Phase,H.indicator (fun x=>ENNReal.ofReal (s.f x)) (t,z))=0:=by
        apply lintegral_eq_zero_of_ae_eq_zero
        apply ae_of_all
        intro z
        exact Set.indicator_of_notMem (fun he=>hti (htime t z he)) _
      rw [hz,mul_zero]
  calc
    _ ≤ ∫⁻ t in Ioo (0:ℝ) T,(Icc a b).indicator (fun _=>C) t :=
      lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hpoint)
    _ ≤ ∫⁻ t:ℝ,(Icc a b).indicator (fun _=>C) t:=lintegral_mono' Measure.restrict_le_self (fun _=>le_rfl)
    _ = _:=by rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]; exact mul_comm _ _
def arrivalDomain (_α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):Set (ℝ × Vec) :=
 {p | p.1 ∈ Ioo 0 T ∧ p.1+‖(zX T).1-p.2‖<T ∧ (zX p.1).1≠p.2}
def arrivalLabel (α:Phase → ℝ → Phase) (p:ℝ × Vec):ℝ × Phase :=
 (p.1,inversePhase α (p.1,(p.2,0)))
def arrivalTime (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (p:ℝ × Vec):ℝ :=
 branchTime α zX (arrivalLabel α p).2 T p.1
def arrivalRadius (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (p:ℝ × Vec):ℝ :=
 arrivalTime α zX T p-p.1
def arrivalDirection (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (p:ℝ × Vec):Vec :=
 (arrivalRadius α zX T p)⁻¹ • ((zX (arrivalTime α zX T p)).1-p.2)
def arrivalVelocity (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (p:ℝ × Vec):Vec :=
 velocity (zX (arrivalTime α zX T p)).2
lemma PhaseFlowOn.arrivalLabel_mem {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):arrivalLabel F.flow p ∈ jointBranchDomain F.flow zX T:=by
 have h:=F.flow_inversePhase (Ioo_subset_Icc_self hp.1) (p.2,0)
 change (p.1 ∈ Ioo 0 T ∧ p.1+‖(zX T).1-(F.flow _ p.1).1‖<T) ∧
  (zX p.1).1 ≠ (F.flow _ p.1).1
 change (p.1 ∈ Ioo 0 T ∧ p.1+‖(zX T).1-(F.flow (inversePhase F.flow (p.1,(p.2,0))) p.1).1‖<T) ∧
  (zX p.1).1 ≠ (F.flow (inversePhase F.flow (p.1,(p.2,0))) p.1).1
 rw [h]
 exact ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩
lemma PhaseFlowOn.arrivalLabel_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) {p:ℝ × Vec} (hp:p.1 ∈ Ioo 0 T):ContinuousAt (arrivalLabel F.flow) p:=by
 obtain ⟨D,_,hD⟩:=F.inverse_differential hp (p.2,0)
 exact continuousAt_fst.prodMk (hD.continuousAt.comp
  (f:=fun q:ℝ × Vec=>(q.1,(q.2,0)))
  (continuousAt_fst.prodMk (continuousAt_snd.prodMk continuousAt_const)))
lemma PhaseFlowOn.isOpen_arrivalDomain {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T):IsOpen (arrivalDomain F.flow zX T):=by
 apply isOpen_iff_mem_nhds.mpr
 intro p hp
 have hX:ContinuousAt (fun q:ℝ × Vec=>(zX q.1).1) p :=
  ((zX.cont.fst.continuousAt (Icc_mem_nhds hp.1.1 hp.1.2)).comp
   continuousAt_fst)
 have ht:∀ᶠ q:ℝ × Vec in 𝓝 p,q.1 ∈ Ioo 0 T :=
  continuousAt_fst.eventually (isOpen_Ioo.mem_nhds hp.1)
 have hd:ContinuousAt (fun q:ℝ × Vec=>q.1+‖(zX T).1-q.2‖) p :=
  continuousAt_fst.add (continuousAt_const.sub continuousAt_snd).norm
 have hb:=hd.eventually (isOpen_Iio.mem_nhds hp.2.1)
 have hn:=(hX.sub continuousAt_snd).eventually
  (isOpen_compl_singleton.mem_nhds (sub_ne_zero.mpr hp.2.2))
 filter_upwards [ht,hb,hn] with q hq hqt hqn
 exact ⟨hq,hqt,sub_ne_zero.mp hqn⟩
lemma PhaseFlowOn.arrival_time_spec {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):arrivalTime F.flow zX T p ∈ Ioo p.1 T ∧ arrivalTime F.flow zX T p-p.1=‖(zX (arrivalTime F.flow zX T p)).1-p.2‖:=by
 have h:=F.arrivalLabel_mem zX hp
 have ht:=F.branch_time_mem zX (arrivalLabel F.flow p).2 h.1 h.2
 have he:=(F.branch_spec zX (arrivalLabel F.flow p).2 h.1).2
 have hh:=F.flow_inversePhase (Ioo_subset_Icc_self hp.1) (p.2,0)
 change _-p.1=‖_- (F.flow (inversePhase F.flow (p.1,(p.2,0))) p.1).1‖ at he
 rw [hh] at he
 exact ⟨ht,he⟩
lemma PhaseFlowOn.arrivalTime_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (arrivalTime F.flow zX T) p :=
 (F.joint_branch_continuousAt zX (F.arrivalLabel_mem zX hp)).comp
  (f:=arrivalLabel F.flow) (F.arrivalLabel_continuousAt hp.1)
lemma PhaseFlowOn.arrivalRadius_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (arrivalRadius F.flow zX T) p :=
 (F.arrivalTime_continuousAt zX hp).sub continuousAt_fst
lemma PhaseFlowOn.arrivalFlow_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (fun q=>zX (arrivalTime F.flow zX T q)) p:=by
 have ht:=(F.arrival_time_spec zX hp).1
 have hti:arrivalTime F.flow zX T p ∈ Ioo 0 T:=⟨hp.1.1.trans ht.1,ht.2⟩
 exact (zX.cont.continuousAt (Icc_mem_nhds hti.1 hti.2)).comp (F.arrivalTime_continuousAt zX hp)
lemma PhaseFlowOn.arrivalDirection_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (arrivalDirection F.flow zX T) p:=by
 have hn:arrivalRadius F.flow zX T p ≠ 0:=ne_of_gt (sub_pos.mpr (F.arrival_time_spec zX hp).1.1)
 exact ((F.arrivalRadius_continuousAt zX hp).inv₀ hn).smul
  ((F.arrivalFlow_continuousAt zX hp).fst.sub continuousAt_snd)
lemma PhaseFlowOn.arrivalVelocity_continuousAt {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) {p:ℝ × Vec} (hp:p ∈ arrivalDomain F.flow zX T):ContinuousAt (arrivalVelocity F.flow zX T) p :=
 (contDiff_velocity (k:=1)).continuous.continuousAt.comp
  (f:=fun q=>(zX (arrivalTime F.flow zX T q)).2)
  (F.arrivalFlow_continuousAt zX hp).snd
lemma inverseCoordinate_log_deriv {d:ℝ→ℝ} {d' t:ℝ}
    (hd:HasDerivAt d d' t) (hp:0<d t):deriv (fun s=>1/d s) t / (1/d t) = -d'/d t:=by
  have hh:=((hasDerivAt_const t (1:ℝ)).div hd hp.ne').deriv
  change deriv ((fun _:ℝ=>(1:ℝ))/d) t / (1/d t) = -d'/d t
  rw [hh]
  field_simp
  ring
lemma source_cutoff_logarithmic_rates {V:ℝ→Vec} {E B n:Vec} {t:ℝ}
    (hV:HasDerivAt V (E+cross (velocity (V t)) B) t) (hn : ‖n‖=1):let θ:=Real.sqrt ((1-dot n (velocity (V t)))/2)
    |deriv (fun s=>1/q (V s)) t / (1/q (V t))| +
      |deriv (fun s=>Real.sqrt ((1-dot n (velocity (V s)))/2)) t / θ| ≤
      (3/q (V t))*(goodField E B n/θ+θ*‖B‖):=by
  let d:=1-dot n (velocity (V t))
  let θ:=Real.sqrt (d/2)
  let U:=fderiv ℝ velocity (V t) (E+cross (velocity (V t)) B)
  have hdpos:0<d:=cone_denom_pos (V t) n hn
  have hθ : 0<θ:=Real.sqrt_pos.mpr (by positivity)
  have hθsq : θ^2=d/2:=Real.sq_sqrt (by positivity)
  have hθ1 : θ≤1:=by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num,by nlinarith [real_deficit_le_two hn (V t)]⟩
  have htwo:Real.sqrt (2*d)=2*θ:=by
    have hs:=Real.sq_sqrt (show 0≤2*d by positivity)
    nlinarith [Real.sqrt_nonneg (2*d)]
  have hu:HasDerivAt (fun s=>velocity (V s)) U t :=
    ((contDiff_velocity (k:=1)).differentiable one_ne_zero (V t)).hasFDerivAt.comp_hasDerivAt t hV
  have hd:HasDerivAt (fun s=>1-dot n (velocity (V s))) (-dot n U) t:=by
    simpa only [dot_eq_inner,inner_zero_left,add_zero] using ((hasDerivAt_const t n).inner ℝ hu).const_sub (1:ℝ)
  have hq:=inverseCoordinate_log_deriv (hasDerivAt_lorentz_energy hV) (q_pos (V t))
  have ha:=angularCoordinate_log_deriv hd hdpos
  change |deriv (fun s=>1/q (V s)) t / (1/q (V t))|+
      |deriv (fun s=>Real.sqrt ((1-dot n (velocity (V s)))/2)) t/θ| ≤ _
  rw [hq]
  change |-dot (velocity (V t)) E/q (V t)|+
    |deriv (fun s=>Real.sqrt ((1-dot n (velocity (V s)))/2)) t/Real.sqrt ((1-dot n (velocity (V t)))/2)| ≤ _
  rw [ha,abs_div,abs_neg,abs_of_pos (q_pos (V t)),abs_div,abs_neg]
  change |dot (velocity (V t)) E|/q (V t)+|dot n U|/|2*d| ≤ _
  rw [abs_of_pos (by positivity:0<2*d)]
  have he : |dot (velocity (V t)) E|≤ goodField E B n+2*θ*‖B‖:=by
    simpa only [← htwo] using source_energy_rate_bound (V t) E B n hn
  have hu' : |dot n U|≤(q (V t))⁻¹*(2*θ)*(goodField E B n+d*‖B‖):=by
    simpa only [U,← htwo] using lorentz_source_normal_acceleration_bound (V t) E B n hn
  have hG:0≤ goodField E B n:=by unfold goodField; positivity
  calc
    _ ≤ (goodField E B n+2*θ*‖B‖)/q (V t)+
        ((q (V t))⁻¹*(2*θ)*(goodField E B n+d*‖B‖))/(2*d) :=
      add_le_add (div_le_div_of_nonneg_right he (q_pos _).le)
        (div_le_div_of_nonneg_right hu' (by positivity))
    _ = (q (V t))⁻¹*(goodField E B n+goodField E B n/(2*θ)+3*θ*‖B‖):=by
      have hdθ : d=2*θ^2:=by linarith
      rw [hdθ]
      field_simp
      ring
    _ ≤ (q (V t))⁻¹*(3*(goodField E B n/θ+θ*‖B‖)):=by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (q_pos _).le)
      apply (mul_le_mul_iff_right₀ hθ).mp
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hθ1 hG]
    _ = _:=by ring
def DyadicWindow (k n:ℕ) (x:ℝ):Prop :=
 1/(2:ℝ)^k ≤ (2:ℝ)^n*x ∧ (2:ℝ)^n*x ≤ (2:ℝ)^k
lemma dyadicWindow_index_le {k n m:ℕ} {x:ℝ} (hn:DyadicWindow k n x) (hm:DyadicWindow k m x):m≤n+2*k:=by
  have hpk:0<(2:ℝ)^k:=by positivity
  have hx:0≤x:=by
    by_contra hh
    have he:=mul_neg_of_pos_of_neg (by positivity:0<(2:ℝ)^n) (lt_of_not_ge hh)
    have hp:0<1/(2:ℝ)^k:=by positivity
    linarith [hn.1]
  by_contra hnm
  have hi:n+(2*k+1) ≤ m:=by omega
  have he:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) hi) hx
  have hlo:2*(2:ℝ)^k ≤ (2:ℝ)^(n+(2*k+1))*x:=by
    calc
      _ = (1/(2:ℝ)^k)*(2:ℝ)^(2*k+1):=by
        rw [pow_add,show 2*k=k*2 from Nat.mul_comm _ _,pow_mul]; norm_num; field_simp
      _ ≤ ((2:ℝ)^n*x)*(2:ℝ)^(2*k+1) :=
        mul_le_mul_of_nonneg_right hn.1 (by positivity)
      _ = _:=by rw [pow_add]; ring
  have hh:=hlo.trans (he.trans hm.2)
  linarith
lemma dyadicWindow_card_le (k:ℕ) (S:Finset ℕ) {x:ℝ} (hS:∀ n∈S,DyadicWindow k n x):S.card≤4*k+1:=by
  classical
  by_cases hs:S.Nonempty
  · obtain ⟨n,hn⟩:=hs
    have hsub:S⊆Finset.Icc (n-2*k) (n+2*k):=by
      intro m hm
      have hlo:=dyadicWindow_index_le (hS m hm) (hS n hn)
      have hhi:=dyadicWindow_index_le (hS n hn) (hS m hm)
      exact Finset.mem_Icc.mpr ⟨by omega,hhi⟩
    have hh:=Finset.card_le_card hsub
    rw [Nat.card_Icc] at hh
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]
lemma dyadicWindow_pair_card_le (k:ℕ) (S:Finset (ℕ × ℕ)) {x y:ℝ} (hS:∀ n∈S,DyadicWindow k n.1 x ∧ DyadicWindow k n.2 y):S.card≤(4*k+1)^2:=by
  classical
  let A:=S.image Prod.fst
  let B:=S.image Prod.snd
  have hA:A.card≤4*k+1:=by
    apply dyadicWindow_card_le
    intro n hn
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hn
    exact (hS m hm).1
  have hB:B.card≤4*k+1:=by
    apply dyadicWindow_card_le
    intro n hn
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hn
    exact (hS m hm).2
  have hsub:S⊆A×ˢ B:=by
    intro n hn
    exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨n,hn,rfl⟩,
      Finset.mem_image.mpr ⟨n,hn,rfl⟩⟩
  calc
    _ ≤ (A×ˢ B).card:=Finset.card_le_card hsub
    _ = A.card*B.card:=Finset.card_product _ _
    _ ≤ (4*k+1)*(4*k+1):=Nat.mul_le_mul hA hB
    _ = _:=(pow_two _).symm
lemma measurableSet_dyadicWindow (k n:ℕ):MeasurableSet {x:ℝ | DyadicWindow k n x} :=
 ((isClosed_le continuous_const (continuous_const.mul continuous_id)).inter
  (isClosed_le (continuous_const.mul continuous_id) continuous_const)).measurableSet
def sameTimeBudgetSet (_α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (k:ℕ) (n:ℕ × ℕ):Set (ℝ × Phase) :=
 {p | p.1∈Ioo 0 T ∧ DyadicWindow k n.1 (q p.2.2)⁻¹ ∧
  DyadicWindow k n.2 ‖velocity p.2.2-velocity (zX p.1).2‖}
def arrivalFinalDomain (_α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):Set (ℝ × Vec) :=
 {p | p.1∈Ioo 0 T ∧ p.1+‖(zX T).1-p.2‖=T}
def arrivalBudgetSet (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (k:ℕ) (n:ℕ × ℕ):Set (ℝ × Phase) :=
 {p | DyadicWindow k n.1 (q p.2.2)⁻¹ ∧
  (( (p.1,p.2.1)∈arrivalDomain α zX T ∧
   DyadicWindow k n.2 (Real.sqrt ((1-dot (arrivalDirection α zX T (p.1,p.2.1))
    (arrivalVelocity α zX T (p.1,p.2.1)))/2))) ∨
  ((p.1,p.2.1)∈arrivalFinalDomain α zX T ∧
   DyadicWindow k n.2 (Real.sqrt ((1-dot ((T-p.1)⁻¹ • ((zX T).1-p.2.1))
    (velocity (zX T).2))/2))))}
lemma PhaseFlowOn.measurable_sameTimeBudgetSet {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (k:ℕ) (n:ℕ × ℕ):MeasurableSet (sameTimeBudgetSet F.flow zX T k n):=by
  classical
  let U:Set (ℝ × Phase):={p | p.1∈Ioo 0 T}
  have hU:IsOpen U:=isOpen_Ioo.preimage continuous_fst
  have hc:ContinuousOn (fun p:ℝ × Phase=>‖velocity p.2.2-velocity (zX p.1).2‖) U:=by
    intro p hp
    have hX:=(zX.cont.snd.continuousAt (Icc_mem_nhds hp.1 hp.2)).comp continuousAt_fst
    exact (((contDiff_velocity (k:=1)).continuous.continuousAt.comp (continuousAt_snd.snd)).sub
      ((contDiff_velocity (k:=1)).continuous.continuousAt.comp hX)).norm.continuousWithinAt
  have hm:Measurable (U.piecewise
      (fun p:ℝ × Phase=>‖velocity p.2.2-velocity (zX p.1).2‖) (fun _=>0)) :=
    hc.measurable_piecewise continuousOn_const hU.measurableSet
  have hq:Measurable (fun p:ℝ × Phase=>(q p.2.2)⁻¹) :=
    ((contDiff_q (k:=1)).continuous.measurable.comp (measurable_snd.snd)).inv
  have hh:=hU.measurableSet.inter ((measurableSet_dyadicWindow k n.1).preimage hq |>.inter
    ((measurableSet_dyadicWindow k n.2).preimage hm))
  convert hh using 1
  ext p
  constructor
  · rintro ⟨hp,hq,hb⟩
    refine ⟨hp,hq,?_⟩
    change DyadicWindow k n.2 (U.piecewise
      (fun p:ℝ × Phase=>‖velocity p.2.2-velocity (zX p.1).2‖) (fun _=>(0:ℝ)) p)
    rw [piecewise_eq_of_mem U _ _ (show p∈U from hp)]
    exact hb
  · rintro ⟨hp,hq,hb⟩
    change DyadicWindow k n.2 (U.piecewise
      (fun p:ℝ × Phase=>‖velocity p.2.2-velocity (zX p.1).2‖) (fun _=>(0:ℝ)) p) at hb
    rw [piecewise_eq_of_mem U _ _ hp] at hb
    exact ⟨hp,hq,hb⟩
lemma PhaseFlowOn.measurable_arrivalBudgetSet {E B:Field} {T:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (k:ℕ) (n:ℕ × ℕ):MeasurableSet (arrivalBudgetSet F.flow zX T k n):=by
 classical
 let U:=arrivalDomain F.flow zX T
 let b:ℝ × Vec → ℝ:=fun p=>Real.sqrt ((1-dot
  (arrivalDirection F.flow zX T p) (arrivalVelocity F.flow zX T p))/2)
 have hb:ContinuousOn b U:=by
  intro p hp
  exact (((continuousAt_const.sub (continuous_dot.continuousAt.comp ((F.arrivalDirection_continuousAt zX hp).prodMk
   (F.arrivalVelocity_continuousAt zX hp)))).div_const 2).sqrt).continuousWithinAt
 have hm:Measurable (U.indicator b):=hb.measurable_piecewise continuousOn_const
  (F.isOpen_arrivalDomain zX).measurableSet
 have hopen:MeasurableSet {p | p∈U ∧ DyadicWindow k n.2 (b p)}:=by
  convert (F.isOpen_arrivalDomain zX).measurableSet.inter
   ((measurableSet_dyadicWindow k n.2).preimage hm) using 1
  ext p
  change (p∈U ∧ DyadicWindow k n.2 (b p)) ↔
   (p∈U ∧ DyadicWindow k n.2 (U.indicator b p))
  by_cases hp:p∈U <;> simp [hp]
 have hfinal:MeasurableSet (arrivalFinalDomain F.flow zX T) :=
  (measurable_fst (measurableSet_Ioo)).inter
   (measurableSet_eq_fun (measurable_fst.add (measurable_const.sub measurable_snd).norm) measurable_const)
 have hbfinal:Measurable (fun p:ℝ × Vec=>Real.sqrt ((1-dot
   ((T-p.1)⁻¹ • ((zX T).1-p.2)) (velocity (zX T).2))/2)):=by
  unfold dot
  fun_prop
 have hq:Measurable (fun p:ℝ × Phase=>(q p.2.2)⁻¹) :=
  ((contDiff_q (k:=1)).continuous.measurable.comp (measurable_snd.snd)).inv
 exact (measurableSet_dyadicWindow k n.1).preimage hq |>.inter
  ((hopen.union (hfinal.inter ((measurableSet_dyadicWindow k n.2).preimage hbfinal))).preimage
   (measurable_fst.prodMk measurable_snd.fst))
lemma dyadicWindow_sum_indicator {α:Type*} (k:ℕ) (S:Finset (ℕ × ℕ)) (G:ℕ × ℕ → Set α) (p:α) (e:ℝ≥0∞) {x y:ℝ} (hG:∀ n∈S,p∈G n → DyadicWindow k n.1 x ∧ DyadicWindow k n.2 y):(∑ n∈S,(G n).indicator (fun _=>e) p) ≤ ((4*k+1)^2:ℕ)*e:=by
 classical
 have hc:(S.filter (fun n=>p∈G n)).card≤(4*k+1)^2:=by
  apply dyadicWindow_pair_card_le
  intro n hn
  exact hG n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
 have heq:(∑ n∈S,(G n).indicator (fun _=>e) p)=
   (S.filter (fun n=>p∈G n)).card*e:=by
  simp only [Set.indicator]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
 rw [heq]
 exact mul_le_mul' (by exact_mod_cast hc) le_rfl
lemma jointBudget_pointwise (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (k:ℕ) (S:Finset (ℕ × ℕ)) (p:ℝ × Phase) (e:ℝ≥0∞):(∑ n∈S,((sameTimeBudgetSet α zX T k n).indicator (fun _=>e) p+ (arrivalBudgetSet α zX T k n).indicator (fun _=>e) p)) ≤ (3*(4*k+1)^2:ℕ)*e:=by
  classical
  let G₁:=sameTimeBudgetSet α zX T k
  let G₂:ℕ × ℕ → Set (ℝ × Phase):=fun n =>
    {r | DyadicWindow k n.1 (q r.2.2)⁻¹ ∧
      (r.1,r.2.1)∈arrivalDomain α zX T ∧
      DyadicWindow k n.2 (Real.sqrt ((1-dot (arrivalDirection α zX T (r.1,r.2.1))
        (arrivalVelocity α zX T (r.1,r.2.1)))/2))}
  let G₃:ℕ × ℕ → Set (ℝ × Phase):=fun n =>
    {r | DyadicWindow k n.1 (q r.2.2)⁻¹ ∧
      (r.1,r.2.1)∈arrivalFinalDomain α zX T ∧
      DyadicWindow k n.2 (Real.sqrt ((1-dot ((T-r.1)⁻¹ • ((zX T).1-r.2.1))
        (velocity (zX T).2))/2))}
  have h₁:=dyadicWindow_sum_indicator k S G₁ p e
    (fun n _ hn=>hn.2)
  have h₂:=dyadicWindow_sum_indicator k S G₂ p e
    (fun n _ hn=>⟨hn.1,hn.2.2⟩)
  have h₃:=dyadicWindow_sum_indicator k S G₃ p e
    (fun n _ hn=>⟨hn.1,hn.2.2⟩)
  have hpart (n:ℕ × ℕ):(arrivalBudgetSet α zX T k n).indicator (fun _=>e) p ≤
      (G₂ n).indicator (fun _=>e) p+(G₃ n).indicator (fun _=>e) p:=by
    by_cases hp:p∈arrivalBudgetSet α zX T k n
    · rw [indicator_of_mem hp]
      rcases hp.2 with h|h
      · have hh:p∈G₂ n:=⟨hp.1,h⟩
        rw [indicator_of_mem hh]
        exact le_add_right le_rfl
      · have hh:p∈G₃ n:=⟨hp.1,h⟩
        rw [indicator_of_mem hh]
        exact le_add_left le_rfl
    · rw [indicator_of_notMem hp]; exact zero_le
  calc
    _ ≤ ∑ n∈S,((G₁ n).indicator (fun _=>e) p+
        ((G₂ n).indicator (fun _=>e) p+(G₃ n).indicator (fun _=>e) p)) :=
      Finset.sum_le_sum (fun n _=>add_le_add le_rfl (hpart n))
    _ = (∑ n∈S,(G₁ n).indicator (fun _=>e) p)+
        ((∑ n∈S,(G₂ n).indicator (fun _=>e) p)+(∑ n∈S,(G₃ n).indicator (fun _=>e) p)):=by
      simp only [Finset.sum_add_distrib]
    _ ≤ ((4*k+1)^2:ℕ)*e+(((4*k+1)^2:ℕ)*e+((4*k+1)^2:ℕ)*e):=add_le_add h₁ (add_le_add h₂ h₃)
    _ = _:=by push_cast; ring
def prefixPhaseEnergy (s:Solution) (T:ℝ):ℝ × Phase → ℝ≥0∞ :=
 (Icc 0 T ×ˢ (univ:Set Phase)).indicator (fun p=>ENNReal.ofReal (q p.2.2*s.f p))
lemma EnergyPrefix.measurable_prefixPhaseEnergy {s:Solution} {T:ℝ} (hs:EnergyPrefix s T):Measurable (prefixPhaseEnergy s T):=by
  classical
  have hc:ContinuousOn (fun p:ℝ × Phase=>ENNReal.ofReal (q p.2.2*s.f p))
      (Icc 0 T ×ˢ (univ:Set Phase)) :=
    ENNReal.continuous_ofReal.comp_continuousOn
      ((((contDiff_q (k:=1)).continuous.comp (continuous_snd.snd)).continuousOn).mul hs.f_smooth.continuousOn)
  unfold prefixPhaseEnergy
  convert hc.measurable_piecewise (continuousOn_const (c:=(0:ℝ≥0∞)))
    (measurableSet_Icc.prod MeasurableSet.univ) using 1
  ext p
  by_cases hp:p∈Icc 0 T ×ˢ (univ:Set Phase)
  · rw [indicator_of_mem hp,piecewise_eq_of_mem _ _ _ hp]
  · rw [indicator_of_notMem hp,piecewise_eq_of_notMem _ _ _ hp]
def jointEnergyBudget (s:Solution) (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (k:ℕ) (a b I:ℝ) (n:ℕ × ℕ):ℝ≥0∞ :=
 (ENNReal.ofReal I)⁻¹*∫⁻ t in Icc a b,∫⁻ z:Phase,
  (sameTimeBudgetSet α zX T k n).indicator (prefixPhaseEnergy s T) (t,z)+
  (arrivalBudgetSet α zX T k n).indicator (prefixPhaseEnergy s T) (t,z)
lemma jointEnergyBudget_eq {s:Solution} {α:Phase → ℝ → Phase} {zX:ℝ → Phase} {T:ℝ} (k:ℕ) {a b I:ℝ} (hJ:Icc a b⊆Icc (0:ℝ) T) (n:ℕ × ℕ):jointEnergyBudget s α zX T k a b I n=(ENNReal.ofReal I)⁻¹*∫⁻ t in Icc a b,∫⁻ z:Phase,(sameTimeBudgetSet α zX T k n).indicator (fun p=>ENNReal.ofReal (q p.2.2*s.f p)) (t,z)+ (arrivalBudgetSet α zX T k n).indicator (fun p=>ENNReal.ofReal (q p.2.2*s.f p)) (t,z):=by
 unfold jointEnergyBudget
 congr 1
 apply setLIntegral_congr_fun measurableSet_Icc
 intro t ht
 apply lintegral_congr
 intro z
 have he:prefixPhaseEnergy s T (t,z)=ENNReal.ofReal (q z.2*s.f (t,z)) :=
  by simp only [prefixPhaseEnergy,indicator_of_mem (show (t,z)∈Icc 0 T ×ˢ (univ:Set Phase) from ⟨hJ ht,mem_univ _⟩)]
 by_cases h₁:(t,z)∈sameTimeBudgetSet α zX T k n <;>
  by_cases h₂:(t,z)∈arrivalBudgetSet α zX T k n <;> simp [h₁,h₂,he]
lemma PhaseFlowOn.jointEnergyBudget_sum_bound {s:Solution} {T:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) (k:ℕ) {a b I:ℝ} (hJ:Icc a b⊆Icc (0:ℝ) T) (S:Finset (ℕ × ℕ)):∑ n∈S,jointEnergyBudget s F.flow zX T k a b I n ≤ (ENNReal.ofReal I)⁻¹*(3*(4*k+1)^2:ℕ)*ENNReal.ofReal (b-a)*ENNReal.ofReal (s.E_cap):=by
  classical
  let g:ℕ × ℕ → ℝ × Phase → ℝ≥0∞:=fun n p =>
    (sameTimeBudgetSet F.flow zX T k n).indicator (prefixPhaseEnergy s T) p+
    (arrivalBudgetSet F.flow zX T k n).indicator (prefixPhaseEnergy s T) p
  have hg (n:ℕ × ℕ):Measurable (g n) :=
    ((hs.measurable_prefixPhaseEnergy).indicator (F.measurable_sameTimeBudgetSet zX k n)).add
      ((hs.measurable_prefixPhaseEnergy).indicator (F.measurable_arrivalBudgetSet zX k n))
  have hint (t:ℝ) (ht:t∈Icc a b):(∫⁻ z:Phase,∑ n∈S,g n (t,z)) ≤ (3*(4*k+1)^2:ℕ)*
        ENNReal.ofReal (s.E_cap):=by
    calc
      _ ≤ ∫⁻ z:Phase,(3*(4*k+1)^2:ℕ)*prefixPhaseEnergy s T (t,z) :=
        lintegral_mono (fun z=>jointBudget_pointwise F.flow zX T k S (t,z) (prefixPhaseEnergy s T (t,z)))
      _ = (3*(4*k+1)^2:ℕ)*(∫⁻ z:Phase,ENNReal.ofReal (q z.2*s.f (t,z))):=by
        rw [lintegral_const_mul' _ _ (by finiteness)]
        congr 1
        apply lintegral_congr
        intro z
        simp only [prefixPhaseEnergy,indicator_of_mem
          (show (t,z)∈Icc 0 T ×ˢ (univ:Set Phase) from ⟨hJ ht,mem_univ _⟩)]
      _ ≤ _:=mul_le_mul' le_rfl (hs.phase_energy_bound (hJ ht))
  have heq:(∑ n∈S,jointEnergyBudget s F.flow zX T k a b I n)=
      (ENNReal.ofReal I)⁻¹*(∫⁻ t in Icc a b,∫⁻ z:Phase,∑ n∈S,g n (t,z)):=by
    change (∑ n∈S,(ENNReal.ofReal I)⁻¹*(∫⁻ t in Icc a b,∫⁻ z:Phase,g n (t,z)))=_
    rw [← Finset.mul_sum]
    congr 1
    rw [← lintegral_finsetSum S (fun n _=>(hg n).lintegral_prod_right')]
    apply lintegral_congr
    intro t
    exact (lintegral_finsetSum S (fun n _=>(hg n).comp (measurable_const.prodMk measurable_id))).symm
  rw [heq]
  calc
    _ ≤ (ENNReal.ofReal I)⁻¹*(∫⁻ t in Icc a b,
        (3*(4*k+1)^2:ℕ)*ENNReal.ofReal (s.E_cap)) :=
      mul_le_mul' le_rfl (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hint))
    _ = _:=by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
      ac_rfl
lemma PhaseFlowOn.jointEnergyBudget_tsum_bound {s:Solution} {T:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) (k:ℕ) {a b I:ℝ} (hJ:Icc a b⊆Icc (0:ℝ) T):∑' n:ℕ × ℕ,jointEnergyBudget s F.flow zX T k a b I n ≤ (ENNReal.ofReal I)⁻¹*(3*(4*k+1)^2:ℕ)*ENNReal.ofReal (b-a)*ENNReal.ofReal (s.E_cap):=by
 rw [ENNReal.tsum_eq_iSup_sum]
 exact iSup_le (F.jointEnergyBudget_sum_bound hs zX k hJ)
lemma PhaseFlowOn.jointEnergyBudget_uniform {s:Solution} {T:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) (k:ℕ) {a b I C:ℝ} (hJ:Icc a b⊆Icc (0:ℝ) T) (hI:0<I) (hC:0≤C) (hlen:b-a≤C*I):∑' n:ℕ × ℕ,jointEnergyBudget s F.flow zX T k a b I n ≤ (3*(4*k+1)^2:ℕ)*ENNReal.ofReal C*ENNReal.ofReal (s.E_cap):=by
  have hnorm:(ENNReal.ofReal I)⁻¹*ENNReal.ofReal (b-a)≤ENNReal.ofReal C:=by
    calc
      _ ≤ (ENNReal.ofReal I)⁻¹*ENNReal.ofReal (C*I) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hlen)
      _ = ENNReal.ofReal C:=by
        rw [ENNReal.ofReal_mul hC,mul_left_comm,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hI).ne' ENNReal.ofReal_ne_top,mul_one]
  calc
    _ ≤ (ENNReal.ofReal I)⁻¹*(3*(4*k+1)^2:ℕ)*ENNReal.ofReal (b-a) *
        ENNReal.ofReal (s.E_cap) :=
      F.jointEnergyBudget_tsum_bound hs zX k hJ
    _ = (3*(4*k+1)^2:ℕ)*((ENNReal.ofReal I)⁻¹*ENNReal.ofReal (b-a)) *
        ENNReal.ofReal (s.E_cap):=by ac_rfl
    _ ≤ _:=mul_le_mul' (mul_le_mul' le_rfl hnorm) le_rfl
lemma PhaseFlowOn.arrival_polar_mem {E B:Field} {T s r:ℝ}
    (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (hs:s∈Ioo 0 T)
    (hr:r∈Ioo (0:ℝ) (T-s)) (n:Sphere):(s,(zX (s+r)).1-r • n.1)∈arrivalDomain F.flow zX T:=by
  have hn:=sphere_norm n
  have hw:r • n.1∈receiverRadialDomain s T:=by
    change 0<‖r • n.1‖ ∧ s+‖r • n.1‖<T
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,hn,mul_one]
    exact ⟨hr.1,by linarith [hr.2]⟩
  have him:=zX.receiver_image (Ioo_subset_Icc_self hs)
  have hy:receiverRadial zX s (r • n.1) ∈
      ball (zX T).1 (T-s)\{(zX s).1}:=by
    rw [←him]
    exact mem_image_of_mem _ hw
  have he:receiverRadial zX s (r • n.1)=
      (zX (s+r)).1-r • n.1:=by
    simp only [receiverRadial,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,hn,mul_one]
  rw [he] at hy
  refine ⟨hs,?_,?_⟩
  · have hh:=hy.1
    rw [mem_ball,dist_eq_norm,norm_sub_rev] at hh
    linarith
  · exact fun hh=>hy.2 (mem_singleton_iff.mpr hh.symm)
lemma PhaseFlowOn.arrival_polar_time {E B:Field} {T s r:ℝ}
    (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (hs:s∈Ioo 0 T)
    (hr:r∈Ioo (0:ℝ) (T-s)) (n:Sphere):arrivalTime F.flow zX T (s,(zX (s+r)).1-r • n.1)=s+r:=by
  have hd:=F.arrival_polar_mem zX hs hr n
  have hl:=F.arrivalLabel_mem zX hd
  have hh:F.flow (arrivalLabel F.flow (s,(zX (s+r)).1-r • n.1)).2 s =
      ((zX (s+r)).1-r • n.1,0) :=
    F.flow_inversePhase (Ioo_subset_Icc_self hs) _
  symm
  apply F.branch_unique (s:=s) zX _ hl.1 ⟨by linarith [hr.1],by linarith [hr.2]⟩
  rw [hh]
  simp only [sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,
    sphere_norm,mul_one]
  ring
lemma PhaseFlowOn.arrival_polar_radius {E B:Field} {T s r:ℝ}
    (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (hs:s∈Ioo 0 T)
    (hr:r∈Ioo (0:ℝ) (T-s)) (n:Sphere):arrivalRadius F.flow zX T (s,(zX (s+r)).1-r • n.1)=r:=by
  rw [arrivalRadius,F.arrival_polar_time zX hs hr n]
  ring
lemma PhaseFlowOn.arrival_polar_direction {E B:Field} {T s r:ℝ}
    (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (hs:s∈Ioo 0 T)
    (hr:r∈Ioo (0:ℝ) (T-s)) (n:Sphere):arrivalDirection F.flow zX T (s,(zX (s+r)).1-r • n.1)=n.1:=by
  rw [arrivalDirection,F.arrival_polar_radius zX hs hr n,F.arrival_polar_time zX hs hr n]
  simp only [sub_sub_cancel,smul_smul,inv_mul_cancel₀ (ne_of_gt hr.1),one_smul]
lemma stable_positive_projection {v w:Vec} {c:ℝ} (hc:0<c) (hv:c≤‖v‖) (hw:‖w-v‖≤c/2):c/2 ≤ dot (‖v‖⁻¹ • v) w:=by
 have hv0:0<‖v‖:=hc.trans_le hv
 have he:‖‖v‖⁻¹ • v‖=1:=by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hv0),inv_mul_cancel₀ hv0.ne']
 have hdot:dot (‖v‖⁻¹ • v) v=‖v‖:=by
  rw [dot_smul_left,dot_self]
  field_simp
 have hh:=dot_le_norm (‖v‖⁻¹ • v) (v-w)
 rw [he,one_mul,norm_sub_rev,dot_sub_right,hdot] at hh
 linarith
lemma PhaseFlowOn.label_energy_bound {s:Solution} {T t:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (ht:t ∈ Icc 0 T):(∫⁻ z:Phase,ENNReal.ofReal (q (F.flow z t).2)*ENNReal.ofReal (s.f (0,z))) ≤ ENNReal.ofReal (s.E_cap):=by
  calc
    _ = ∫⁻ z:Phase,ENNReal.ofReal (q (F.flow z t).2*s.f (t,F.flow z t)):=by
      apply lintegral_congr
      intro z
      rw [F.transport hs.f_smooth hs.vlasov ht,ENNReal.ofReal_mul (q_pos _).le]
    _ = ∫⁻ z:Phase,ENNReal.ofReal (q z.2*s.f (t,z)):=by
      exact F.lintegral_comp ht (fun z=>ENNReal.ofReal (q z.2*s.f (t,z)))
    _ ≤ _:=hs.phase_energy_bound ht
lemma PhaseFlowOn.label_occupation_cell_bound {s:Solution} {T t p D:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (ht:t ∈ Icc 0 T) {H:Phase → Set ℝ} (hduration:∀ z,volume (H z) ≤ ENNReal.ofReal D) (hmom:∀ z,(H z).Nonempty → p≤q (F.flow z t).2):ENNReal.ofReal p*labelOccupation (fun z=>s.f (0,z)) H ≤ ENNReal.ofReal D*ENNReal.ofReal (s.E_cap):=by
  unfold labelOccupation
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ z:Phase,ENNReal.ofReal D *
        (ENNReal.ofReal (q (F.flow z t).2)*ENNReal.ofReal (s.f (0,z))):=by
      apply lintegral_mono
      intro z
      by_cases hh:(H z).Nonempty
      · have hd:=mul_le_mul' (ENNReal.ofReal_le_ofReal (hmom z hh)) (hduration z)
        have hh:=mul_le_mul_right hd (ENNReal.ofReal (s.f (0,z)))
        simpa only [mul_assoc,mul_left_comm,mul_comm] using hh
      · have hz:H z=∅:=not_nonempty_iff_eq_empty.mp hh
        simp only [hz,measure_empty,mul_zero,zero_le]
    _ = ENNReal.ofReal D*∫⁻ z:Phase,
        ENNReal.ofReal (q (F.flow z t).2)*ENNReal.ofReal (s.f (0,z)) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _:=mul_le_mul_right (F.label_energy_bound hs ht) _
lemma stable_cell_duration {X Y a u:ℝ → Vec} {C H:Set ℝ} {v:Vec} {c R:ℝ} (hC:Convex ℝ C) (hHC:H ⊆ C) (hc:0<c) (hv:c≤‖v‖) (hXc:ContinuousOn X C) (hYc:ContinuousOn Y C) (hX:∀ r ∈ interior C,HasDerivAt X (a r) r) (hY:∀ r ∈ interior C,HasDerivAt Y (u r) r) (hvel:∀ r ∈ interior C,‖u r-a r-v‖≤c/2) (hsep:∀ r ∈ H,‖Y r-X r‖≤R):volume H ≤ ENNReal.ofReal (4*R/c):=by
 have he:‖‖v‖⁻¹ • v‖=1:=by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hc.trans_le hv)),
   inv_mul_cancel₀ (hc.trans_le hv).ne']
 have hh:=projected_hit_duration (e:=‖v‖⁻¹ • v) hC hHC (half_pos hc)
  hXc hYc hX hY (fun r hr=>stable_positive_projection hc hv (hvel r hr))
  (fun r hr=>by
   rw [dot_eq_inner]
   exact (abs_real_inner_le_norm (‖v‖⁻¹ • v) (Y r-X r)).trans (by
    simpa only [he,one_mul] using hsep r hr))
 have hid:2*R/(c/2)=4*R/c:=by ring
 simpa only [hid] using hh
def normalisedElectricKernel (r:ℝ) (n u b:Vec):Vec :=
  ((1-dot u u)/(1-dot n u)^3) • (n-u) +
    (r/(1-dot n u)^3) • ((dot n b) • (n-u)-(1-dot n u) • b)
lemma normalisedElectricKernel_eq {r:ℝ} (hr:r≠0) (n u b:Vec):normalisedElectricKernel r n u b=r^2 • physicalElectricKernel r n u b:=by
  ext i
  simp only [normalisedElectricKernel,physicalElectricKernel,PiLp.add_apply,PiLp.smul_apply,
    PiLp.sub_apply,smul_eq_mul]
  field_simp
lemma continuousOn_normalisedElectricKernel {H:Type*} [TopologicalSpace H]
    {r:H → ℝ} {n u b:H → Vec} {S:Set H}
    (hr:ContinuousOn r S) (hn:ContinuousOn n S) (hu:ContinuousOn u S)
    (hb:ContinuousOn b S) (hd:∀ z ∈ S,1-dot (n z) (u z)≠0):ContinuousOn (fun z=>normalisedElectricKernel (r z) (n z) (u z) (b z)) S:=by
  have hdot (f g:H → Vec) (hf:ContinuousOn f S) (hg:ContinuousOn g S):ContinuousOn (fun z=>dot (f z) (g z)) S :=
    (contDiff_dot_pair (k:=1)).continuous.comp_continuousOn (hf.prodMk hg)
  have hD:ContinuousOn (fun z=>1-dot (n z) (u z)) S :=
    continuousOn_const.sub (hdot n u hn hu)
  have hp:∀ z ∈ S,(1-dot (n z) (u z))^3≠0:=fun z hz=>pow_ne_zero 3 (hd z hz)
  exact (((continuousOn_const.sub (hdot u u hu hu)).div (hD.pow 3) hp).smul (hn.sub hu)).add
    ((hr.div (hD.pow 3) hp).smul (((hdot n b hn hb).smul (hn.sub hu)).sub (hD.smul hb)))
def prefixClamp (T t:ℝ):ℝ:=max 0 (min T t)
lemma prefixClamp_mem {T:ℝ} (hT:0≤T) (t:ℝ):prefixClamp T t∈Icc 0 T :=
 ⟨le_max_left _ _,max_le hT (min_le_left _ _)⟩
lemma prefixClamp_eq {T t:ℝ} (ht:t∈Icc 0 T):prefixClamp T t=t:=by
 simp [prefixClamp,min_eq_right ht.2,max_eq_right ht.1]
def prefixFlow (α:Phase → ℝ → Phase) (T:ℝ) (z:Phase) (t:ℝ):Phase :=
 α z (prefixClamp T t)
def prefixCurve (T:ℝ) (zX:ℝ → Phase) (t:ℝ):Phase :=
 zX (prefixClamp T t)
lemma ReceiverCurve.continuous_prefixCurve {T:ℝ} (zX:ReceiverCurve T) (hT:0 ≤ T):Continuous (prefixCurve T zX) :=
 zX.cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) (prefixClamp_mem hT)
lemma PhaseFlowOn.continuous_prefixFlow {s:Solution} {T:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T):Continuous (fun p:ℝ × Phase=>prefixFlow F.flow T p.2 p.1):=by
 apply (F.continuousOn_joint hT hs.E_smooth.continuousOn hs.B_smooth.continuousOn).comp_continuous
  ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
 intro p
 exact ⟨prefixClamp_mem hT p.1,mem_univ _⟩
structure ClosedConeBin where
 (rmin rmax qmin qmax wmin wmax dmin dmax Dmin Dmax emin emax:ℝ)
def InClosedConeBin (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (B:ClosedConeBin) (t r:ℝ) (z:Phase):Prop :=
 let R:=t-r
 let Δ:=(zX t).1-(α z r).1
 let u:=velocity (α z r).2
 let a:=velocity (zX t).2
 R=‖Δ‖ ∧ R∈Icc B.rmin B.rmax ∧ q (α z r).2∈Icc B.qmin B.qmax ∧
  q (zX t).2∈Icc B.wmin B.wmax ∧
  R-dot Δ u∈Icc (R*B.dmin) (R*B.dmax) ∧
  R-dot Δ a∈Icc (R*B.Dmin) (R*B.Dmax) ∧
  1-dot a u∈Icc B.emin B.emax
lemma inClosedConeBin_iff {α:Phase → ℝ → Phase} {zX:ℝ → Phase} {z:Phase} {B:ClosedConeBin} {t r:ℝ} (hR:0<t-r):InClosedConeBin α zX B t r z ↔ t-r=‖(zX t).1-(α z r).1‖ ∧ t-r∈Icc B.rmin B.rmax ∧ q (α z r).2∈Icc B.qmin B.qmax ∧ q (zX t).2∈Icc B.wmin B.wmax ∧ 1-dot ((t-r)⁻¹ • ((zX t).1-(α z r).1)) (velocity (α z r).2)∈Icc B.dmin B.dmax ∧ 1-dot ((t-r)⁻¹ • ((zX t).1-(α z r).1)) (velocity (zX t).2)∈Icc B.Dmin B.Dmax ∧ 1-dot (velocity (zX t).2) (velocity (α z r).2)∈Icc B.emin B.emax:=by
 have he (v:Vec):1-dot ((t-r)⁻¹ • ((zX t).1-(α z r).1)) v=
    ((t-r)-dot ((zX t).1-(α z r).1) v)/(t-r):=by
  rw [dot_smul_left]
  field_simp
 simp only [InClosedConeBin,he,mem_Icc]
 rw [le_div_iff₀ hR,div_le_iff₀ hR,le_div_iff₀ hR,div_le_iff₀ hR]
 simp only [mul_comm]
lemma isClosed_inClosedConeBin {α:Phase → ℝ → Phase} (hα:Continuous (fun p:ℝ × Phase=>α p.2 p.1)) {zX:ℝ → Phase} (hzX:Continuous zX) (B:ClosedConeBin):IsClosed {p:ℝ × ℝ × Phase | InClosedConeBin α zX B p.1 p.2.1 p.2.2}:=by
 have hX:Continuous (fun p:ℝ × ℝ × Phase=>zX p.1):=hzX.comp continuous_fst
 have hY:=hα.comp (continuous_snd.fst.prodMk continuous_snd.snd:Continuous (fun p:ℝ × ℝ × Phase=>(p.2.1,p.2.2)))
 have hR:Continuous (fun p:ℝ × ℝ × Phase=>p.1-p.2.1):=continuous_fst.sub continuous_snd.fst
 have hΔ:=hX.fst.sub hY.fst
 have hu:=(contDiff_velocity (k:=1)).continuous.comp hY.snd
 have ha:=(contDiff_velocity (k:=1)).continuous.comp hX.snd
 have hd:=hR.sub (continuous_dot.comp (hΔ.prodMk hu))
 have hD:=hR.sub (continuous_dot.comp (hΔ.prodMk ha))
 have he:=continuous_const.sub (continuous_dot.comp (ha.prodMk hu)) (f:=fun _=>(1:ℝ))
 have hq:=(contDiff_q (k:=1)).continuous.comp hY.snd
 have hw:=(contDiff_q (k:=1)).continuous.comp hX.snd
 exact (isClosed_eq hR hΔ.norm).inter
  ((isClosed_Icc.preimage hR).inter ((isClosed_Icc.preimage hq).inter
   ((isClosed_Icc.preimage hw).inter
    (((isClosed_le (hR.mul continuous_const) hd).inter (isClosed_le hd (hR.mul continuous_const))).inter
     (((isClosed_le (hR.mul continuous_const) hD).inter (isClosed_le hD (hR.mul continuous_const))).inter
      (isClosed_Icc.preimage he))))))
lemma PhaseFlowOn.compact_closed_bin_hit_labels {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S):IsCompact {z | z∈S ∧ ∃ t∈Icc 0 T,∃ r∈Icc 0 T,t∈Icc a b ∧ r∈Icc c d ∧ InClosedConeBin F.flow zX B t r z}:=by
  let H:Set (ℝ × ℝ × Phase):={p | p.1∈Icc a b ∧ p.2.1∈Icc c d ∧
    InClosedConeBin (prefixFlow F.flow T) (prefixCurve T zX) B p.1 p.2.1 p.2.2}
  have hH:IsClosed H:=(isClosed_Icc.preimage continuous_fst).inter
    ((isClosed_Icc.preimage continuous_snd.fst).inter
      (isClosed_inClosedConeBin (F.continuous_prefixFlow hs hT) (zX.continuous_prefixCurve hT) B))
  convert compact_hit_labels hS hH using 1
  ext z
  constructor
  · rintro ⟨hz,t,ht,r,hr,htJ,hrC,hbin⟩
    refine ⟨hz,t,ht,r,hr,htJ,hrC,?_⟩
    simpa only [InClosedConeBin,prefixFlow,prefixCurve,prefixClamp_eq ht,prefixClamp_eq hr] using hbin
  · rintro ⟨hz,t,ht,r,hr,htJ,hrC,hbin⟩
    refine ⟨hz,t,ht,r,hr,htJ,hrC,?_⟩
    simpa only [InClosedConeBin,prefixFlow,prefixCurve,prefixClamp_eq ht,prefixClamp_eq hr] using hbin
lemma sum_cell_lintegral_le {ι:Type*} (S:Finset ι) (a b:ι → ℝ) (g:ℝ → ℝ≥0∞) {J:Set ℝ} (hdisj:Set.PairwiseDisjoint (↑S) (fun i=>Ioc (a i) (b i))) (hsub:∀ i∈S,Ioc (a i) (b i)⊆J):(∑ i∈S,∫⁻ t in Icc (a i) (b i),g t)≤∫⁻ t in J,g t:=by
 have he (i:ι):(∫⁻ t in Icc (a i) (b i),g t)=(∫⁻ t in Ioc (a i) (b i),g t):=by
  rw [Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=volume) (a:=a i) (b:=b i))]
 simp_rw [he]
 rw [← lintegral_biUnion_finset hdisj (fun _ _=>measurableSet_Ioc)]
 exact lintegral_mono_set (iUnion₂_subset fun i hi=>hsub i hi)
lemma actual_small_sector_velocity {v w n:Vec} {φ:ℝ} (hn:‖n‖=1) (hφ:0 ≤ φ) (hw:(q w)⁻¹ ≤ φ/4) (hsource:‖n-velocity v‖ ≤ φ/4) (hlo:φ^2/2 ≤ 1-dot n (velocity w)) (hhi:1-dot n (velocity w) ≤ 8*φ^2):φ/2 ≤ ‖velocity v-velocity w‖ ∧ ‖velocity v-velocity w‖ ≤ 5*φ:=by
  have hid:=cone_angle_identity w n hn
  have hi0:0 ≤ (q w)⁻¹:=inv_nonneg.mpr (q_pos w).le
  have hi2:=mul_self_le_mul_self hi0 hw
  have hna0:=norm_nonneg (n-velocity w)
  have hnalow:3*φ/4 ≤ ‖n-velocity w‖:=by nlinarith
  have hnahi:‖n-velocity w‖ ≤ 4*φ:=by nlinarith [sq_nonneg ((q w)⁻¹)]
  have hlo':‖n-velocity w‖ ≤ ‖n-velocity v‖+‖velocity v-velocity w‖:=by
    calc
      _ = ‖(n-velocity v)+(velocity v-velocity w)‖:=by congr 1; abel
      _ ≤ _:=norm_add_le _ _
  have hhi':‖velocity v-velocity w‖ ≤ ‖n-velocity v‖+‖n-velocity w‖:=by
    calc
      _ = ‖(velocity v-n)+(n-velocity w)‖:=by congr 1; abel
      _ ≤ ‖velocity v-n‖+‖n-velocity w‖:=norm_add_le _ _
      _ = _:=by rw [norm_sub_rev (velocity v) n]
  exact ⟨by linarith,by linarith⟩
lemma stopping_modulus_on_stability_scale {M A P L massScale ang C ℓ Q:ℝ} (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hom:0 < ang) (hC:0 < C) (hℓ:0 ≤ ℓ) (hQ:0 < Q) (hlen:ℓ ≤ (C*(P/massScale)*(M/ang+Real.sqrt (A*L/ang)))⁻¹^2):M*P*Real.sqrt ℓ+2*A*ℓ*P^2*L/Q ≤ massScale*ang/C+2*massScale^2*ang/(C^2*Q):=by
  let R:=C*(P/massScale)*(M/ang+Real.sqrt (A*L/ang))
  have hR:0 < R:=mul_pos (mul_pos hC (div_pos hP hm))
    (add_pos_of_pos_of_nonneg (div_pos hM hom) (Real.sqrt_nonneg _))
  have hsqrt:Real.sqrt ℓ ≤ R⁻¹:=by
    calc
      _ ≤ Real.sqrt (R⁻¹^2):=Real.sqrt_le_sqrt hlen
      _ = _:=Real.sqrt_sq (inv_nonneg.mpr hR.le)
  have hfirst:M*P*R⁻¹ ≤ massScale*ang/C:=by
    rw [← div_eq_mul_inv,div_le_div_iff₀ hR hC]
    have he:massScale*ang*R=M*P*C+massScale*ang*(C*(P/massScale))*Real.sqrt (A*L/ang):=by
      dsimp [R]
      field_simp
    rw [he]
    exact le_add_of_nonneg_right (by positivity)
  have hs0:0 ≤ A*L/ang:=by positivity
  have hs:C*(P/massScale)*Real.sqrt (A*L/ang) ≤ R:=by
    dsimp [R]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (div_nonneg hM.le hom.le)) (by positivity)
  have hs2:=(sq_le_sq₀ (by positivity:0 ≤ C*(P/massScale)*Real.sqrt (A*L/ang)) hR.le).mpr hs
  rw [mul_pow,Real.sq_sqrt hs0] at hs2
  have hlen':ℓ*R^2 ≤ 1:=by
    change ℓ ≤ R⁻¹^2 at hlen
    have hh:=mul_le_mul_of_nonneg_right hlen (sq_nonneg R)
    simpa only [← mul_pow,inv_mul_cancel₀ hR.ne',one_pow] using hh
  have hproduct:ℓ*(C*(P/massScale))^2*(A*L/ang) ≤ 1:=by
    calc
      _ = ℓ*((C*(P/massScale))^2*(A*L/ang)):=by ring
      _ ≤ ℓ*R^2:=mul_le_mul_of_nonneg_left hs2 hℓ
      _ ≤ 1:=hlen'
  have hbase:A*ℓ*P^2*L ≤ massScale^2*ang/C^2:=by
    rw [le_div_iff₀ (sq_pos_of_pos hC)]
    have hh:=mul_le_mul_of_nonneg_right hproduct (by positivity:0 ≤ massScale^2*ang)
    have he:(ℓ*(C*(P/massScale))^2*(A*L/ang))*(massScale^2*ang)=(A*ℓ*P^2*L)*C^2:=by
      field_simp
    simpa only [he,one_mul] using hh
  apply add_le_add ((mul_le_mul_of_nonneg_left hsqrt (mul_nonneg hM.le hP.le)).trans hfirst)
  have hh:=mul_le_mul_of_nonneg_left hbase (show 0 ≤ 2/Q by positivity)
  convert hh using 1 <;> ring
lemma IncrementBootstrap.velocity_stability_scale {V:ℝ → Vec} {T M A P L a b r massScale ang C:ℝ} (H:IncrementBootstrap V T M A P L) (ha:0 ≤ a) (hb:b ≤ T) (hr:r∈Icc a b) (hV:ContinuousOn V (Icc a b)) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hom:0 < ang) (hom1:ang ≤ 1) (hC:128 ≤ C) (hmq:massScale ≤ q (V r)) (hlen:b-a ≤ (C*(P/massScale)*(M/ang+Real.sqrt (A*L/ang)))⁻¹^2):∀ t∈Icc a b,‖V t-V r‖ ≤ massScale*ang/64 ∧ ‖velocity (V t)-velocity (V r)‖ ≤ ang/32 ∧ q (V r)/2 ≤ q (V t) ∧ q (V t) ≤ 2*q (V r):=by
 have hC0:0 < C:=by linarith
 have hε:massScale*ang/64 < q (V r)/2:=by
  have hh:=mul_le_mul_of_nonneg_left hom1 hm.le
  nlinarith [q_pos (V r)]
 have hst:=stopping_modulus_on_stability_scale hM hA hP hL hm hom hC0
  (sub_nonneg.mpr (hr.1.trans hr.2)) (q_pos (V r)) hlen
 have he₁:massScale*ang/C ≤ massScale*ang/128:=div_le_div_of_nonneg_left (by positivity) (by norm_num) hC
 have he₂:2*massScale^2*ang/(C^2*q (V r)) ≤ massScale*ang/128:=by
  rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hC0) (q_pos _)) (by norm_num:(0:ℝ) < 128)]
  have hC2:(256:ℝ) ≤ C^2:=by nlinarith
  have hh:=mul_le_mul_of_nonneg_left hmq (sq_nonneg C)
  have hh':256*massScale ≤ C^2*q (V r) :=
   (mul_le_mul_of_nonneg_right hC2 hm.le).trans hh
  have hfinal:=mul_le_mul_of_nonneg_left hh' (by positivity:0 ≤ massScale*ang)
  nlinarith
 have hstep:M*P*Real.sqrt (b-a)+2*A*(b-a)*P^2*L/q (V r) ≤ massScale*ang/64:=by
  linarith
 intro t ht
 obtain ⟨hg,hu,hq⟩:=H.velocity_stopped_about ha hb hr hV hM.le hA hP.le hL hε hstep t ht
 refine ⟨hg,hu.trans ?_,hq⟩
 rw [div_le_iff₀ (q_pos _)]
 have hh:=mul_le_mul_of_nonneg_right hmq (show 0 ≤ ang/32 by positivity)
 nlinarith
def sourceCellLast (T len:ℝ):ℕ:=⌊T/len⌋₊
def sourceCellLo (len:ℝ) (i:ℕ):ℝ:=i*len
def sourceCellHi (T len:ℝ) (i:ℕ):ℝ:=min T ((i+1:ℕ)*len)
def selectedSourceCells (T len a b r:ℝ):Finset ℕ:=by
 classical
 exact (Finset.range (sourceCellLast T len+1)).filter fun i =>
  sourceCellLo len i ≤ b ∧ a-r ≤ sourceCellHi T len i
lemma sourceCellLast_le {T len:ℝ} (hT:0 ≤ T) (hlen:0 < len):(sourceCellLast T len:ℝ)*len ≤ T:=by
 exact (le_div_iff₀ hlen).mp (Nat.floor_le (div_nonneg hT hlen.le))
lemma sourceCell_mem_prefix {T len:ℝ} (hT:0 ≤ T) (hlen:0 < len) {i:ℕ} (hi:i ≤ sourceCellLast T len):0 ≤ sourceCellLo len i ∧ sourceCellLo len i ≤ sourceCellHi T len i ∧ sourceCellHi T len i ≤ T ∧ sourceCellHi T len i-sourceCellLo len i ≤ len:=by
 have hil:(i:ℝ)*len ≤ T:=(mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hlen.le).trans
  (sourceCellLast_le hT hlen)
 have his:(i:ℝ) ≤ (i+1:ℕ):=by exact_mod_cast Nat.le_succ i
 have hull:(i:ℝ)*len ≤ (i+1:ℕ)*len:=mul_le_mul_of_nonneg_right his hlen.le
 refine ⟨by dsimp [sourceCellLo]; positivity,le_min hil hull,min_le_left _ _,?_⟩
 have hh:sourceCellHi T len i ≤ (i:ℝ)*len+len:=by
  unfold sourceCellHi
  simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul] using (min_le_right T ((i+1:ℕ)*len))
 dsimp [sourceCellLo]
 linarith
lemma sourceCell_full {T len:ℝ} (hT:0 ≤ T) (hlen:0 < len) {i:ℕ} (hi:i < sourceCellLast T len):sourceCellHi T len i-sourceCellLo len i=len:=by
 have hh:((i+1:ℕ):ℝ)*len ≤ T :=
  (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) hlen.le).trans
   (sourceCellLast_le hT hlen)
 unfold sourceCellHi sourceCellLo
 rw [min_eq_right hh]
 push_cast
 ring
lemma sourceCell_cover {T len t:ℝ} (hlen:0 < len) (ht:t ∈ Icc 0 T):∃ i ≤ sourceCellLast T len,t ∈ Icc (sourceCellLo len i) (sourceCellHi T len i):=by
  let i:=⌊t/len⌋₊
  have hi:i ≤ sourceCellLast T len:=Nat.floor_mono ((div_le_div_iff_of_pos_right hlen).mpr ht.2)
  refine ⟨i,hi,?_,le_min ht.2 ?_⟩
  · exact (le_div_iff₀ hlen).mp (Nat.floor_le (div_nonneg ht.1 hlen.le))
  · have hh:=Nat.lt_floor_add_one (t/len)
    apply le_of_lt
    have hf:=(div_lt_iff₀ hlen).mp hh
    simpa only [Nat.cast_add,Nat.cast_one] using hf
lemma selectedSourceCells_cover {T len a b r:ℝ} (hlen:0 < len):Icc (max 0 (a-r)) (min T b) ⊆ ⋃ i ∈ selectedSourceCells T len a b r,Icc (sourceCellLo len i) (sourceCellHi T len i):=by
 intro t ht
 obtain ⟨i,hi,htC⟩:=sourceCell_cover hlen ⟨(le_max_left _ _).trans ht.1,ht.2.trans (min_le_left _ _)⟩
 refine mem_iUnion₂.mpr ⟨i,?_,htC⟩
 classical
 exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
  htC.1.trans (ht.2.trans (min_le_right _ _)),
  (le_max_right _ _).trans (ht.1.trans htC.2)⟩
lemma selectedSourceCells_subset_prefix {T len a b r:ℝ} (hT:0 ≤ T) (hlen:0 < len) {i:ℕ} (hi:i ∈ selectedSourceCells T len a b r):0 ≤ sourceCellLo len i ∧ sourceCellLo len i ≤ sourceCellHi T len i ∧ sourceCellHi T len i ≤ T ∧ sourceCellHi T len i-sourceCellLo len i ≤ len:=by
 classical
 exact sourceCell_mem_prefix hT hlen (by
  have hh:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  omega)
lemma selectedSourceCells_enlargement {T len a b r:ℝ} (hT:0 ≤ T) (hlen:0 < len) {i:ℕ} (hi:i ∈ selectedSourceCells T len a b r):Icc (sourceCellLo len i) (sourceCellHi T len i) ⊆ Icc (max 0 (a-r-len)) (min T (b+len)):=by
 have hc:=selectedSourceCells_subset_prefix hT hlen hi
 have hh:=(Finset.mem_filter.mp hi).2
 intro t ht
 refine ⟨max_le (hc.1.trans ht.1) ?_,le_min (ht.2.trans hc.2.2.1) ?_⟩ <;> linarith [hc.2.2.2,hh.1,hh.2,ht.1,ht.2]
lemma sourceCells_pairwise_disjoint {T len:ℝ} (hlen:0 < len):Pairwise fun i j:ℕ=>Disjoint (Ioc (sourceCellLo len i) (sourceCellHi T len i)) (Ioc (sourceCellLo len j) (sourceCellHi T len j)):=by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro t hi hj
  have hd (k:ℕ):sourceCellHi T len k ≤ ((k+1:ℕ):ℝ)*len:=min_le_right _ _
  rcases lt_or_gt_of_ne hij with hh | hh
  · have hle:((i+1:ℕ):ℝ)*len ≤ (j:ℝ)*len :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hh) hlen.le
    exact (not_lt_of_ge ((hi.2.trans (hd i)).trans hle)) hj.1
  · have hle:((j+1:ℕ):ℝ)*len ≤ (i:ℝ)*len :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hh) hlen.le
    exact (not_lt_of_ge ((hj.2.trans (hd j)).trans hle)) hi.1
lemma dyadicWindow_single_sum_indicator {α : Type*} (k:ℕ) (S:Finset ℕ)
    (G:ℕ → Set α) (p : α) (e:ℝ≥0∞) {x:ℝ}
    (hG:∀ n∈S,p∈G n → DyadicWindow k n x):(∑ n∈S,(G n).indicator (fun _=>e) p) ≤ (4*k+1:ℕ)*e:=by
  classical
  have hc:(S.filter (fun n=>p∈G n)).card≤4*k+1:=by
    apply dyadicWindow_card_le
    intro n hn
    exact hG n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2
  have heq:(∑ n∈S,(G n).indicator (fun _=>e) p)=
      (S.filter (fun n=>p∈G n)).card*e:=by
    simp only [Set.indicator]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul]
  rw [heq]
  exact mul_le_mul' (by exact_mod_cast hc) le_rfl
lemma finset_sum_lintegral_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (S:Finset ι) (f : ι → α → ℝ≥0∞):(∑ i∈S,∫⁻ x,f i x ∂μ) ≤ ∫⁻ x,∑ i∈S,f i x ∂μ:=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
def receiverAngularSet (a:ℝ → Vec) (k j:ℕ) (t:ℝ):Set Sphere :=
  {n | DyadicWindow k j (Real.sqrt ((1-dot n.1 (a t))/2))}
def goodFieldBinConeMass (s:Solution) (X a:ℝ → Vec) (k j:ℕ) (t:ℝ):ℝ≥0∞ :=
  ∫⁻ r in Icc 0 t,∫⁻ n:Sphere,
    (receiverAngularSet a k j t).indicator (fun n =>
      ENNReal.ofReal ((t-r)^2 * goodField (s.E (r,X t-(t-r) • n.1))
        (s.B (r,X t-(t-r) • n.1)) n.1^2)) n ∂sphereMeasure
def goodFieldBudget (s:Solution) (X a:ℝ → Vec) (k:ℕ) (lo hi I:ℝ) (j:ℕ):ℝ≥0∞ :=
  (ENNReal.ofReal I)⁻¹ * ∫⁻ t in Icc lo hi,goodFieldBinConeMass s X a k j t
lemma goodFieldBinConeMass_sum_le (s:Solution) (X a:ℝ → Vec)
    (k:ℕ) (S:Finset ℕ) (t:ℝ):(∑ j∈S,goodFieldBinConeMass s X a k j t) ≤
      (4*k+1:ℕ)*goodFieldConeMass s t (X t):=by
  classical
  unfold goodFieldBinConeMass
  calc
    _ ≤ ∫⁻ r in Icc 0 t,∑ j∈S,∫⁻ n:Sphere,
        (receiverAngularSet a k j t).indicator (fun n =>
          ENNReal.ofReal ((t-r)^2 * goodField (s.E (r,X t-(t-r) • n.1))
            (s.B (r,X t-(t-r) • n.1)) n.1^2)) n ∂sphereMeasure :=
      finset_sum_lintegral_le _ _ _
    _ ≤ ∫⁻ r in Icc 0 t,∫⁻ n:Sphere,
        (4*k+1:ℕ)*ENNReal.ofReal ((t-r)^2 * goodField (s.E (r,X t-(t-r) • n.1))
          (s.B (r,X t-(t-r) • n.1)) n.1^2) ∂sphereMeasure:=by
      apply lintegral_mono
      intro r
      refine (finset_sum_lintegral_le _ _ _).trans (lintegral_mono (fun n=>?_))
      exact dyadicWindow_single_sum_indicator k S (receiverAngularSet a k · t) n _
        (fun j _ hj=>hj)
    _ = _:=by
      simp only [goodFieldConeMass,lintegral_const_mul' _ _ (by finiteness:((4*k+1:ℕ):ℝ≥0∞)≠⊤)]
lemma EnergyPrefix.goodFieldBudget_sum_bound {s:Solution} {T lo hi I:ℝ}
    (hs:EnergyPrefix s T) (X a:ℝ → Vec) (k:ℕ)
    (hJ:Icc lo hi⊆Icc (0:ℝ) T) (S:Finset ℕ):(∑ j∈S,goodFieldBudget s X a k lo hi I j) ≤
      (ENNReal.ofReal I)⁻¹ * (4*k+1:ℕ) * ENNReal.ofReal (hi-lo) *
        ENNReal.ofReal (4*s.E_cap):=by
  unfold goodFieldBudget
  rw [← Finset.mul_sum]
  calc
    _ ≤ (ENNReal.ofReal I)⁻¹ * ∫⁻ t in Icc lo hi,
        (4*k+1:ℕ)*ENNReal.ofReal (4*s.E_cap):=by
      apply mul_le_mul' le_rfl
      refine (finset_sum_lintegral_le _ _ _).trans ?_
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      exact (goodFieldBinConeMass_sum_le s X a k S t).trans
        (mul_le_mul' le_rfl (hs.goodFieldConeMass_bound (hJ ht) (X t)))
    _ = _:=by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
      ac_rfl
lemma EnergyPrefix.goodFieldBudget_tsum_bound {s:Solution} {T lo hi I:ℝ}
    (hs:EnergyPrefix s T) (X a:ℝ → Vec) (k:ℕ)
    (hJ:Icc lo hi⊆Icc (0:ℝ) T):(∑' j:ℕ,goodFieldBudget s X a k lo hi I j) ≤
      (ENNReal.ofReal I)⁻¹ * (4*k+1:ℕ) * ENNReal.ofReal (hi-lo) *
        ENNReal.ofReal (4*s.E_cap):=by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le (hs.goodFieldBudget_sum_bound X a k hJ)
lemma EnergyPrefix.goodFieldBudget_uniform {s:Solution} {T lo hi I:ℝ}
    (hs:EnergyPrefix s T) (X a:ℝ → Vec) (k:ℕ)
    (hJ:Icc lo hi⊆Icc (0:ℝ) T) (hI:0<I) (hlen:hi-lo≤I):(∑' j:ℕ,goodFieldBudget s X a k lo hi I j) ≤
      (4*k+1:ℕ)*ENNReal.ofReal (4*s.E_cap):=by
  have hnorm:(ENNReal.ofReal I)⁻¹*ENNReal.ofReal (hi-lo)≤1:=by
    calc
      _ ≤ (ENNReal.ofReal I)⁻¹*ENNReal.ofReal I :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hlen)
      _ = 1:=ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hI).ne' ENNReal.ofReal_ne_top
  calc
    _ ≤ (ENNReal.ofReal I)⁻¹ * (4*k+1:ℕ) * ENNReal.ofReal (hi-lo) *
        ENNReal.ofReal (4*s.E_cap) :=
      hs.goodFieldBudget_tsum_bound X a k hJ
    _ = (4*k+1:ℕ)*((ENNReal.ofReal I)⁻¹*ENNReal.ofReal (hi-lo))*
        ENNReal.ofReal (4*s.E_cap):=by ac_rfl
    _ ≤ _:=by
      simpa only [mul_one] using mul_le_mul' (mul_le_mul' le_rfl hnorm)
        (le_refl (ENNReal.ofReal (4*s.E_cap)))
def arrivalAngularSet (α : Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ)
    (k j:ℕ):Set (ℝ × Vec) :=
  {p | (p∈arrivalDomain α zX T ∧
      DyadicWindow k j (Real.sqrt ((1-dot (arrivalDirection α zX T p)
        (arrivalVelocity α zX T p))/2))) ∨
    (p∈arrivalFinalDomain α zX T ∧
      DyadicWindow k j (Real.sqrt ((1-dot ((T-p.1)⁻¹ • ((zX T).1-p.2))
        (velocity (zX T).2))/2)))}
lemma PhaseFlowOn.measurable_arrivalAngularSet {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (k j:ℕ):MeasurableSet (arrivalAngularSet F.flow zX T k j):=by
  classical
  let U:=arrivalDomain F.flow zX T
  let b:ℝ × Vec → ℝ:=fun p=>Real.sqrt ((1-dot
    (arrivalDirection F.flow zX T p) (arrivalVelocity F.flow zX T p))/2)
  have hb:ContinuousOn b U:=by
    intro p hp
    exact (((continuousAt_const.sub (continuous_dot.continuousAt.comp ((F.arrivalDirection_continuousAt zX hp).prodMk
      (F.arrivalVelocity_continuousAt zX hp)))).div_const 2).sqrt).continuousWithinAt
  have hm:Measurable (U.indicator b):=hb.measurable_piecewise continuousOn_const
    (F.isOpen_arrivalDomain zX).measurableSet
  have hopen:MeasurableSet {p | p∈U ∧ DyadicWindow k j (b p)}:=by
    convert (F.isOpen_arrivalDomain zX).measurableSet.inter
      ((measurableSet_dyadicWindow k j).preimage hm) using 1
    ext p
    change (p∈U ∧ DyadicWindow k j (b p)) ↔
      (p∈U ∧ DyadicWindow k j (U.indicator b p))
    by_cases hp:p∈U <;> simp [hp]
  have hfinal:MeasurableSet (arrivalFinalDomain F.flow zX T) :=
    (measurable_fst (measurableSet_Ioo)).inter
      (measurableSet_eq_fun (measurable_fst.add (measurable_const.sub measurable_snd).norm) measurable_const)
  have hbfinal:Measurable (fun p:ℝ × Vec=>Real.sqrt ((1-dot
      ((T-p.1)⁻¹ • ((zX T).1-p.2)) (velocity (zX T).2))/2)):=by
    unfold dot
    fun_prop
  exact hopen.union (hfinal.inter ((measurableSet_dyadicWindow k j).preimage hbfinal))
lemma arrivalAngularSet_sum_indicator (α : Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ)
    (k:ℕ) (S:Finset ℕ) (p:ℝ × Vec) (e:ℝ≥0∞):(∑ j∈S,(arrivalAngularSet α zX T k j).indicator (fun _=>e) p) ≤
      (2*(4*k+1):ℕ)*e:=by
  classical
  let G₁ : ℕ → Set (ℝ × Vec):=fun j =>
    {r | r∈arrivalDomain α zX T ∧ DyadicWindow k j (Real.sqrt ((1-dot
      (arrivalDirection α zX T r) (arrivalVelocity α zX T r))/2))}
  let G₂ : ℕ → Set (ℝ × Vec):=fun j =>
    {r | r∈arrivalFinalDomain α zX T ∧ DyadicWindow k j (Real.sqrt ((1-dot
      ((T-r.1)⁻¹ • ((zX T).1-r.2)) (velocity (zX T).2))/2))}
  have h₁:=dyadicWindow_single_sum_indicator k S G₁ p e (fun _ _ h=>h.2)
  have h₂:=dyadicWindow_single_sum_indicator k S G₂ p e (fun _ _ h=>h.2)
  have hpart (j:ℕ):(arrivalAngularSet α zX T k j).indicator (fun _=>e) p ≤
      (G₁ j).indicator (fun _=>e) p+(G₂ j).indicator (fun _=>e) p:=by
    by_cases hp:p∈arrivalAngularSet α zX T k j
    · rw [indicator_of_mem hp]
      rcases hp with h|h
      · rw [indicator_of_mem (show p∈G₁ j from h)]
        exact le_add_right le_rfl
      · rw [indicator_of_mem (show p∈G₂ j from h)]
        exact le_add_left le_rfl
    · rw [indicator_of_notMem hp]; exact zero_le
  calc
    _ ≤ ∑ j∈S,((G₁ j).indicator (fun _=>e) p+(G₂ j).indicator (fun _=>e) p) :=
      Finset.sum_le_sum (fun j _=>hpart j)
    _ ≤ (4*k+1:ℕ)*e+(4*k+1:ℕ)*e:=by
      rw [Finset.sum_add_distrib]
      exact add_le_add h₁ h₂
    _ = _:=by push_cast; ring
def magneticFieldBudget (s:Solution) (α : Phase → ℝ → Phase) (zX:ℝ → Phase)
    (T:ℝ) (k:ℕ) (lo hi I:ℝ) (j:ℕ):ℝ≥0∞ :=
  (ENNReal.ofReal I)⁻¹ * ∫⁻ t in Icc lo hi,∫⁻ x:Vec,
    (arrivalAngularSet α zX T k j).indicator (fun p=>ENNReal.ofReal (‖s.B p‖^2)) (t,x)
lemma EnergyPrefix.magneticFieldBudget_sum_bound {s:Solution} {T lo hi I:ℝ}
    (hs:EnergyPrefix s T) (α : Phase → ℝ → Phase) (zX:ℝ → Phase) (k:ℕ)
    (hJ:Icc lo hi⊆Icc (0:ℝ) T) (S:Finset ℕ):(∑ j∈S,magneticFieldBudget s α zX T k lo hi I j) ≤
      (ENNReal.ofReal I)⁻¹*(2*(4*k+1):ℕ)*ENNReal.ofReal (hi-lo)*
        ENNReal.ofReal (2*s.E_cap):=by
  unfold magneticFieldBudget
  rw [← Finset.mul_sum]
  calc
    _ ≤ (ENNReal.ofReal I)⁻¹ * ∫⁻ t in Icc lo hi,∫⁻ x:Vec,
        (2*(4*k+1):ℕ)*ENNReal.ofReal (‖s.B (t,x)‖^2):=by
      apply mul_le_mul' le_rfl
      refine (finset_sum_lintegral_le _ _ _).trans ?_
      apply lintegral_mono
      intro t
      exact (finset_sum_lintegral_le _ _ _).trans
        (lintegral_mono (fun x=>arrivalAngularSet_sum_indicator α zX T k S (t,x) _))
    _ ≤ (ENNReal.ofReal I)⁻¹ * ∫⁻ _t in Icc lo hi,
        (2*(4*k+1):ℕ)*ENNReal.ofReal (2*s.E_cap):=by
      apply mul_le_mul' le_rfl
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      rw [lintegral_const_mul' _ _ (by finiteness:((2*(4*k+1):ℕ):ℝ≥0∞)≠⊤)]
      exact mul_le_mul' le_rfl (hs.magnetic_lintegral_bound (hJ ht))
    _ = _:=by
      rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
      ac_rfl
lemma EnergyPrefix.magneticFieldBudget_tsum_bound {s:Solution} {T lo hi I:ℝ}
    (hs:EnergyPrefix s T) (α : Phase → ℝ → Phase) (zX:ℝ → Phase) (k:ℕ)
    (hJ:Icc lo hi⊆Icc (0:ℝ) T):(∑' j:ℕ,magneticFieldBudget s α zX T k lo hi I j) ≤
      (ENNReal.ofReal I)⁻¹*(2*(4*k+1):ℕ)*ENNReal.ofReal (hi-lo)*
        ENNReal.ofReal (2*s.E_cap):=by
  rw [ENNReal.tsum_eq_iSup_sum]
  exact iSup_le (hs.magneticFieldBudget_sum_bound α zX k hJ)
lemma EnergyPrefix.magneticFieldBudget_uniform {s:Solution} {T lo hi I C:ℝ}
    (hs:EnergyPrefix s T) (α : Phase → ℝ → Phase) (zX:ℝ → Phase) (k:ℕ)
    (hJ:Icc lo hi⊆Icc (0:ℝ) T) (hI:0<I) (hC:0≤C) (hlen:hi-lo≤C*I):(∑' j:ℕ,magneticFieldBudget s α zX T k lo hi I j) ≤
      (2*(4*k+1):ℕ)*ENNReal.ofReal C*ENNReal.ofReal (2*s.E_cap):=by
  have hnorm:(ENNReal.ofReal I)⁻¹*ENNReal.ofReal (hi-lo)≤ENNReal.ofReal C:=by
    calc
      _ ≤ (ENNReal.ofReal I)⁻¹*ENNReal.ofReal (C*I) :=
        mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hlen)
      _ = _:=by
        rw [ENNReal.ofReal_mul hC,mul_left_comm,
          ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hI).ne' ENNReal.ofReal_ne_top,mul_one]
  calc
    _ ≤ (ENNReal.ofReal I)⁻¹*(2*(4*k+1):ℕ)*ENNReal.ofReal (hi-lo)*
        ENNReal.ofReal (2*s.E_cap) :=
      hs.magneticFieldBudget_tsum_bound α zX k hJ
    _ = (2*(4*k+1):ℕ)*((ENNReal.ofReal I)⁻¹*ENNReal.ofReal (hi-lo))*
        ENNReal.ofReal (2*s.E_cap):=by ac_rfl
    _ ≤ _:=mul_le_mul' (mul_le_mul' le_rfl hnorm) le_rfl
lemma retarded_same_time_separation {X a:ℝ → Vec} {s t C:ℝ} {y n:Vec} (hst:s≤t) (hX:∀ r ∈ Icc s t,HasDerivWithinAt X (a r) (Icc s t) r) (hvel:∀ r ∈ Icc s t,‖a r-n‖≤C) (hgeom:X t-y=(t-s) • n):‖y-X s‖≤C*(t-s):=by
 have hd (r:ℝ) (hr:r ∈ Icc s t):HasDerivWithinAt (fun r=>X r-r • n) (a r-n) (Icc s t) r:=by
  have hn:HasDerivWithinAt (fun r:ℝ=>r • n) n (Icc s t) r:=by
   convert ((hasDerivAt_id r).smul_const n).hasDerivWithinAt using 1 <;> try rfl
   exact (one_smul ℝ n).symm
  exact (hX r hr).sub hn
 have hh:=(convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le
  hd hvel (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst)
 have hid:X t-t • n-(X s-s • n)=y-X s:=by
  have he:X t=y+(t-s) • n:=by rw [← hgeom]; abel
  rw [he,sub_smul]
  module
 simpa only [hid,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hst)] using hh
lemma velocity_ref_triangle {v a A n:Vec} {η φ:ℝ} (hv:‖v-A‖≤η) (ha:‖a-A‖≤η) (han:‖a-n‖≤φ):‖v-n‖≤φ+2*η:=by
 have he:v-n=(v-A)-(a-A)+(a-n):=by abel
 rw [he]
 have hh:=(norm_add_le ((v-A)-(a-A)) (a-n)).trans
  (add_le_add ((norm_sub_le _ _).trans (add_le_add hv ha)) han)
 linarith
lemma relative_ref_triangle {u a U A:Vec} {η:ℝ} (hu:‖u-U‖≤η) (ha:‖a-A‖≤η):‖u-a-(U-A)‖≤2*η:=by
 have he:u-a-(U-A)=(u-U)-(a-A):=by abel
 rw [he]
 exact (norm_sub_le _ _).trans (by linarith)
lemma exists_axis_basis (a:Vec):∃ b:OrthonormalBasis (Fin 3) ℝ Vec,∀ i,i≠0 → dot (b i) a=0:=by
  classical
  by_cases ha:a=0
  · exact ⟨EuclideanSpace.basisFun (Fin 3) ℝ,fun i _=>by simp [ha,dot]⟩
  have hpos:0<‖a‖:=norm_pos_iff.mpr ha
  let n:Vec:=‖a‖⁻¹ • a
  have hn:‖n‖=1:=by simp [n,norm_smul,hpos.ne']
  have horth:Orthonormal ℝ (({0}:Set (Fin 3)).domRestrict (fun _=>n)):=by
    rw [orthonormal_subsingleton_iff]
    exact fun _=>hn
  obtain ⟨b,hb⟩:=horth.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ Vec=Fintype.card (Fin 3) by simp)
  refine ⟨b,fun i hi=>?_⟩
  have hzero:=b.orthonormal.inner_eq_zero hi
  rw [hb 0 (mem_singleton _)] at hzero
  have he:a=‖a‖ • n:=by simp [n,smul_smul,hpos.ne']
  rw [dot_eq_inner,he,inner_smul_right,hzero,mul_zero]
lemma volume_axis_box (b:OrthonormalBasis (Fin 3) ℝ Vec) {R S:ℝ} (hR:0≤R) (hS:0≤S):volume {v:Vec | |dot (b 0) v|≤R ∧ |dot (b 1) v|≤S ∧ |dot (b 2) v|≤S}=ENNReal.ofReal (8*R*S^2):=by
 let F:Vec → Fin 3 → ℝ:=fun v=>WithLp.ofLp (b.repr v)
 have hp:MeasurePreserving F volume volume :=
  (PiLp.volume_preserving_ofLp (Fin 3)).comp b.measurePreserving_repr
 let A:Set (Fin 3 → ℝ):=Icc ![-R,-S,-S] ![R,S,S]
 have he:{v:Vec | |dot (b 0) v|≤R ∧ |dot (b 1) v|≤S ∧ |dot (b 2) v|≤S}=F ⁻¹' A:=by
  ext v
  simp only [mem_ofPred_eq,mem_preimage,A,mem_Icc,Pi.le_def,F,OrthonormalBasis.repr_apply_apply,
   ← dot_eq_inner,Fin.forall_fin_succ,Matrix.cons_val_zero,
   Matrix.cons_val_succ,Fin.forall_fin_zero,and_true]
  simp only [abs_le]
  tauto
 rw [he,hp.measure_preimage measurableSet_Icc.nullMeasurableSet,Real.volume_Icc_pi]
 simp only [Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.prod_univ_succ,Fin.prod_univ_zero,
  mul_one,sub_neg_eq_add]
 rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
 congr 1
 ring
lemma volume_velocity_cap {P δ:ℝ} (hP:0≤P) (hδ:0≤δ) (a:Vec):volume {v:Vec | q v≤P ∧ ‖velocity v-a‖≤δ} ≤ ENNReal.ofReal (8*P^3*δ^2):=by
 obtain ⟨b,hb⟩:=exists_axis_basis a
 have hsub:{v:Vec | q v≤P ∧ ‖velocity v-a‖≤δ} ⊆
   {v:Vec | |dot (b 0) v|≤P ∧ |dot (b 1) v|≤P*δ ∧ |dot (b 2) v|≤P*δ}:=by
  intro v hv
  have hn:‖v‖≤P:=(norm_lt_q v).le.trans hv.1
  have hall (i:Fin 3):|dot (b i) v|≤P:=by
   rw [dot_eq_inner]
   exact (abs_real_inner_le_norm _ _).trans (by simpa only [b.orthonormal.norm_eq_one,one_mul] using hn)
  have hsmall (i:Fin 3) (hi:i≠0):|dot (b i) v|≤P*δ:=by
   have hd:|dot (b i) (velocity v-a)|≤δ:=by
    rw [dot_eq_inner]
    exact (abs_real_inner_le_norm _ _).trans (by simpa only [b.orthonormal.norm_eq_one,one_mul] using hv.2)
   rw [dot_sub_right,hb i hi,sub_zero,velocity,dot_smul_right,abs_mul,
    abs_of_pos (inv_pos.mpr (q_pos v))] at hd
   have hh:=(mul_le_mul_of_nonneg_left hd (q_pos v).le)
   rw [← mul_assoc,mul_inv_cancel₀ (q_pos v).ne',one_mul] at hh
   exact hh.trans (mul_le_mul_of_nonneg_right hv.1 hδ)
  exact ⟨hall 0,hsmall 1 (by decide),hsmall 2 (by decide)⟩
 have hh:=(measure_mono hsub).trans_eq (volume_axis_box b hP (mul_nonneg hP hδ))
 convert hh using 1
 congr 1
 ring
lemma lintegral_velocity_cap_density {P δ C:ℝ} (hP:0≤P) (hδ:0≤δ) (hC:0≤C) (a:Vec) {g:Vec → ℝ} (hg:∀ v,g v≤C) {H:Set Vec} (hH:H⊆{v:Vec | q v≤P ∧ ‖velocity v-a‖≤δ}):(∫⁻ v in H,ENNReal.ofReal (g v))≤ENNReal.ofReal (8*C*P^3*δ^2):=by
  calc
    _ ≤ ∫⁻ _v in H,ENNReal.ofReal C:=lintegral_mono (fun v=>ENNReal.ofReal_le_ofReal (hg v))
    _ = ENNReal.ofReal C*volume H:=by rw [lintegral_const,Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal C*ENNReal.ofReal (8*P^3*δ^2):=by
      gcongr
      exact (measure_mono hH).trans (volume_velocity_cap hP hδ a)
    _ = _:=by rw [← ENNReal.ofReal_mul hC]; congr 1; ring
lemma sphere_cap_area {δ:ℝ} (hδ:0≤δ) (a:Vec):sphereMeasure {n:Sphere | ‖n.1-a‖≤δ}≤ENNReal.ofReal (24*δ^2):=by
  classical
  let A:Set Sphere:={n | ‖n.1-a‖≤δ}
  have hA:MeasurableSet A:=isClosed_le
    ((continuous_subtype_val.sub continuous_const).norm) continuous_const |>.measurableSet
  obtain ⟨b,hb⟩:=exists_axis_basis a
  let B:Set Vec:={v | |dot (b 0) v|≤1 ∧ |dot (b 1) v|≤δ ∧ |dot (b 2) v|≤δ}
  have hsub:Set.image2 (fun (r:ℝ) (n:Vec)=>r • n) (Ioo 0 1) (Subtype.val '' A)⊆B:=by
    rintro v ⟨r,hr,n,⟨N,hN,rfl⟩,rfl⟩
    have hh (i:Fin 3):|dot (b i) N.1|≤1:=by
      rw [dot_eq_inner]
      exact (abs_real_inner_le_norm _ _).trans_eq (by rw [b.orthonormal.norm_eq_one,sphere_norm,one_mul])
    have ht (i:Fin 3) (hi:i≠0):|dot (b i) N.1|≤δ:=by
      have hd:=abs_real_inner_le_norm (b i) (N.1-a)
      rw [← dot_eq_inner,dot_sub_right,hb i hi,sub_zero,b.orthonormal.norm_eq_one,one_mul] at hd
      exact hd.trans hN
    have hm (i:Fin 3) (D:ℝ) (hD:0≤D) (hi:|dot (b i) N.1|≤D) :
        |dot (b i) (r • N.1)|≤D:=by
      rw [dot_smul_right,abs_mul,abs_of_pos hr.1]
      exact (mul_le_mul_of_nonneg_left hi hr.1.le).trans (by nlinarith [hr.2])
    exact ⟨hm 0 1 zero_le_one (hh 0),hm 1 δ hδ (ht 1 (by decide)),hm 2 δ hδ (ht 2 (by decide))⟩
  rw [show {n:Sphere | ‖n.1-a‖≤δ}=A from rfl,(volume:Measure Vec).toSphere_apply' hA]
  have hdim:Module.finrank ℝ Vec=3:=by simp
  rw [hdim]
  change (3:ENNReal)*volume (Set.image2 (fun (r:ℝ) (n:Vec)=>r • n) (Ioo 0 1) (Subtype.val '' A))≤_
  calc
    _ ≤ 3*volume B:=by gcongr
    _ = 3*ENNReal.ofReal (8*1*δ^2):=by rw [volume_axis_box b zero_le_one hδ]
    _ = _:=by rw [show (3:ENNReal)=ENNReal.ofReal 3 by norm_num,← ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
lemma norm_sub_le_of_deficit {u a:Vec} {δ:ℝ} (hu:‖u‖≤1) (ha:‖a‖≤1) (hδ:0≤δ) (hd:1-dot u a≤δ^2/2):‖u-a‖≤δ:=by
 have he:‖u-a‖^2=‖u‖^2+‖a‖^2-2*dot u a:=by rw [norm_sub_sq_real,dot_eq_inner]; ring
 have hu2:‖u‖^2≤1:=by nlinarith [norm_nonneg u]
 have ha2:‖a‖^2≤1:=by nlinarith [norm_nonneg a]
 nlinarith [norm_nonneg (u-a)]
def coneBinMomentumSet (B:ClosedConeBin) (n a:Vec):Set Vec :=
 {v | q v ∈ Icc B.qmin B.qmax ∧ 1-dot n (velocity v) ∈ Icc B.dmin B.dmax ∧
  1-dot a (velocity v) ∈ Icc B.emin B.emax}
lemma measurableSet_coneBinMomentumSet (B:ClosedConeBin) (n a:Vec):MeasurableSet (coneBinMomentumSet B n a):=by
 exact ((measurableSet_Icc.preimage (contDiff_q (k:=0)).continuous.measurable).inter
  ((measurableSet_Icc.preimage (continuous_const.sub (continuous_dot.comp
   (continuous_const.prodMk (contDiff_velocity (k:=0)).continuous))).measurable).inter
   (measurableSet_Icc.preimage (continuous_const.sub (continuous_dot.comp
   (continuous_const.prodMk (contDiff_velocity (k:=0)).continuous))).measurable)))
lemma coneBinMomentumSet_subset_cap {B:ClosedConeBin} {n a:Vec} {P θ σ:ℝ} (hn:‖n‖ ≤ 1) (ha:‖a‖ ≤ 1) (hθ:0 ≤ θ) (hσ:0 ≤ σ) (hq:B.qmax ≤ P) (hd:B.dmax ≤ 8*θ^2) (he:B.emax ≤ 8*σ^2):(coneBinMomentumSet B n a⊆{v | q v ≤ P ∧ ‖velocity v-n‖ ≤ 4*θ}) ∧ (coneBinMomentumSet B n a⊆{v | q v ≤ P ∧ ‖velocity v-a‖ ≤ 4*σ}):=by
  have hcap (v b:Vec) (hb:‖b‖ ≤ 1) (δ:ℝ) (hδ:0 ≤ δ)
      (hv:1-dot b (velocity v) ≤ 8*δ^2):‖velocity v-b‖ ≤ 4*δ:=by
    apply norm_sub_le_of_deficit (norm_velocity_lt_one v).le hb (by positivity)
    rw [dot_comm]
    nlinarith
  constructor
  · intro v hv
    exact ⟨hv.1.2.trans hq,hcap v n hn θ hθ (hv.2.1.2.trans hd)⟩
  · intro v hv
    exact ⟨hv.1.2.trans hq,hcap v a ha σ hσ (hv.2.2.2.trans he)⟩
lemma coneBin_density_bound {B:ClosedConeBin} {n a:Vec} {P θ σ C:ℝ} (hn:‖n‖ ≤ 1) (ha:‖a‖ ≤ 1) (hP:0 ≤ P) (hθ:0 ≤ θ) (hσ:0 ≤ σ) (hC:0 ≤ C) (hq:B.qmax ≤ P) (hd:B.dmax ≤ 8*θ^2) (he:B.emax ≤ 8*σ^2) {g:Vec → ℝ} (hg:∀ v,g v ≤ C):(∫⁻ v in coneBinMomentumSet B n a,ENNReal.ofReal (g v)) ≤ ENNReal.ofReal (128*C*P^3*(min θ σ)^2):=by
  have hh:=coneBinMomentumSet_subset_cap hn ha hθ hσ hq hd he
  rcases le_total θ σ with h|h
  · rw [min_eq_left h]
    convert lintegral_velocity_cap_density hP (by positivity:0 ≤ 4*θ) hC n hg hh.1 using 1
    congr 1
    ring
  · rw [min_eq_right h]
    convert lintegral_velocity_cap_density hP (by positivity:0 ≤ 4*σ) hC a hg hh.2 using 1
    congr 1
    ring
def physicalBinDensity (s:Solution) (X V:ℝ → Vec) (B:ClosedConeBin) (t r:ℝ) (n:Sphere):ℝ≥0∞ :=
 ∫⁻ v in coneBinMomentumSet B n.1 (velocity (V t)),
  ENNReal.ofReal (s.f (r,(X t-(t-r) • n.1,v)))
abbrev ConeCoordinate:=ℝ × ℝ × Sphere
def physicalBinBase (V:ℝ → Vec) (B:ClosedConeBin) (J:Set ℝ):Set ConeCoordinate :=
 {z | z.1 ∈ J ∧ z.2.1 ∈ Icc 0 z.1 ∧ z.1-z.2.1 ∈ Icc B.rmin B.rmax ∧
  q (V z.1) ∈ Icc B.wmin B.wmax ∧
  1-dot z.2.2.1 (velocity (V z.1)) ∈ Icc B.Dmin B.Dmax}
def physicalBinMeasure (V:ℝ → Vec) (B:ClosedConeBin) (J:Set ℝ):Measure ConeCoordinate :=
 (volume.prod (volume.prod sphereMeasure)).restrict (physicalBinBase V B J)
lemma measurableSet_physicalBinBase {V:ℝ → Vec} (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J):MeasurableSet (physicalBinBase V B J):=by
 have htime:MeasurableSet {z:ConeCoordinate | z.2.1 ∈ Icc 0 z.1} :=
  (measurableSet_le measurable_const (measurable_fst.comp measurable_snd)).inter
   (measurableSet_le (measurable_fst.comp measurable_snd) measurable_fst)
 exact (hJ.preimage measurable_fst).inter (htime.inter
  ((measurableSet_Icc.preimage (measurable_fst.sub (measurable_fst.comp measurable_snd))).inter
   ((measurableSet_Icc.preimage ((contDiff_q (k:=0)).continuous.measurable.comp
    (hV.comp measurable_fst))).inter
   (measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp
    ((measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).prodMk
     ((contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst)))))))))
lemma physicalBinMeasure_volume {V:ℝ → Vec} (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) {φ:ℝ} (hφ:0 ≤ φ) (hD:B.Dmax ≤ 8*φ^2):physicalBinMeasure V B J univ ≤ volume J*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2):=by
  let A:Set ConeCoordinate:={z | z.1 ∈ J ∧
    z.2.1 ∈ Icc (z.1-B.rmax) (z.1-B.rmin) ∧
    ‖z.2.2.1-velocity (V z.1)‖ ≤ 4*φ}
  have hA:MeasurableSet A:=by
    exact (hJ.preimage measurable_fst).inter
      (((measurableSet_le (measurable_fst.sub_const _) (measurable_fst.comp measurable_snd)).inter
        (measurableSet_le (measurable_fst.comp measurable_snd) (measurable_fst.sub_const _))).inter
      (measurableSet_le (((measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).sub
        ((contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst))).norm) measurable_const))
  have hsub:physicalBinBase V B J ⊆ A:=by
    intro z hz
    refine ⟨hz.1,⟨by linarith [hz.2.2.1.2],by linarith [hz.2.2.1.1]⟩,?_⟩
    apply norm_sub_le_of_deficit (sphere_norm z.2.2).le (norm_velocity_lt_one _).le (by positivity)
    nlinarith [hz.2.2.2.2.2]
  have hmass:(volume.prod (volume.prod sphereMeasure)) A=∫⁻ t in J,
      ENNReal.ofReal (B.rmax-B.rmin)*sphereMeasure {n:Sphere | ‖n.1-velocity (V t)‖ ≤ 4*φ}:=by
    rw [← lintegral_indicator_one hA,lintegral_prod _ (measurable_one.indicator hA).aemeasurable]
    rw [← lintegral_indicator hJ]
    apply lintegral_congr
    intro t
    by_cases ht:t ∈ J
    · rw [indicator_of_mem ht]
      have he:(fun p:ℝ × Sphere=>A.indicator (fun _=>(1:ℝ≥0∞)) (t,p)) =
          ((Icc (t-B.rmax) (t-B.rmin)) ×ˢ {n:Sphere | ‖n.1-velocity (V t)‖ ≤ 4*φ}).indicator (fun _=>1):=by
        funext p
        simp [A,ht,indicator]
      change (∫⁻ p:ℝ × Sphere,A.indicator (fun _=>(1:ℝ≥0∞)) (t,p) ∂(volume.prod sphereMeasure))=_
      rw [he]
      have hS:MeasurableSet ((Icc (t-B.rmax) (t-B.rmin)) ×ˢ
          {n:Sphere | ‖n.1-velocity (V t)‖ ≤ 4*φ}) :=
        measurableSet_Icc.prod (measurableSet_le
          ((continuous_subtype_val.sub continuous_const).norm.measurable) measurable_const)
      have hsi:=lintegral_indicator_one (μ:=volume.prod sphereMeasure) hS
      calc
        _ = (volume.prod sphereMeasure) ((Icc (t-B.rmax) (t-B.rmin)) ×ˢ
            {n:Sphere | ‖n.1-velocity (V t)‖ ≤ 4*φ}):=hsi
        _ = _:=by
          rw [Measure.prod_prod,Real.volume_Icc]
          congr 2
          ring
    · rw [indicator_of_notMem ht]
      have he:(fun p:ℝ × Sphere=>A.indicator (fun _=>(1:ℝ≥0∞)) (t,p))=0:=by
        funext p
        simp [A,ht,indicator]
      change (∫⁻ p:ℝ × Sphere,A.indicator (fun _=>(1:ℝ≥0∞)) (t,p) ∂(volume.prod sphereMeasure))=_
      rw [he]
      change (∫⁻ _:ℝ × Sphere,(0:ℝ≥0∞) ∂(volume.prod sphereMeasure))=0
      exact lintegral_zero
  unfold physicalBinMeasure
  rw [Measure.restrict_apply_univ]
  calc
    _ ≤ (volume.prod (volume.prod sphereMeasure)) A:=measure_mono hsub
    _ = _:=hmass
    _ ≤ ∫⁻ _t in J,ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2):=by
      apply lintegral_mono
      intro t
      apply mul_le_mul' le_rfl
      convert sphere_cap_area (by positivity:0 ≤ 4*φ) (velocity (V t)) using 1
      congr 1
      ring
    _ = _:=by rw [lintegral_const,Measure.restrict_apply_univ]; ac_rfl
lemma PhaseFlowOn.physical_hit_arrival {E B:Field} {T r t:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (y:Vec) (hr:r∈Ioo 0 T) (ht:t∈Icc 0 T) (hrt:r<t) (he:t-r=‖(zX t).1-y‖) (htT:t<T):(r,y)∈arrivalDomain F.flow zX T ∧ arrivalTime F.flow zX T (r,y)=t:=by
 have hT:0≤T:=hr.1.le.trans hr.2.le
 have hmono:=zX.arrival_strictMono hT y
 have htip:(zX r).1≠y:=by
  intro h
  have hm:=hmono (Ioo_subset_Icc_self hr) ht hrt
  dsimp only at hm
  rw [h,sub_self,norm_zero] at hm
  linarith
 have hlast:r+‖(zX T).1-y‖<T:=by
  have hm:=hmono ht ⟨hT,le_rfl⟩ htT
  dsimp only at hm
  linarith
 have hp:(r,y)∈arrivalDomain F.flow zX T:=⟨hr,hlast,htip⟩
 refine ⟨hp,?_⟩
 obtain ⟨hτ,hτe⟩:=F.arrival_time_spec zX hp
 apply hmono.injOn ⟨hr.1.le.trans hτ.1.le,hτ.2.le⟩ ht
 dsimp only
 linarith
lemma dyadicWindow_one_sqrt {D:ℝ} (j:ℕ) (hlo:((2:ℝ)^j)⁻¹^2/2≤D) (hhi:D≤8*((2:ℝ)^j)⁻¹^2):DyadicWindow 1 j (Real.sqrt (D/2)):=by
  have hp:0<(2:ℝ)^j:=by positivity
  have hi:0<((2:ℝ)^j)⁻¹:=inv_pos.mpr hp
  have hD0:0≤D:=(by positivity:0≤((2:ℝ)^j)⁻¹^2/2).trans hlo
  have hD:0≤D/2:=by positivity
  have hsq:=Real.sq_sqrt hD
  have hlo':((2:ℝ)^j)⁻¹/2≤Real.sqrt (D/2):=by
    nlinarith [Real.sqrt_nonneg (D/2)]
  have hhi':Real.sqrt (D/2)≤2*((2:ℝ)^j)⁻¹:=by
    nlinarith [Real.sqrt_nonneg (D/2)]
  constructor
  · have hh:=mul_le_mul_of_nonneg_left hlo' hp.le
    simpa only [pow_one,← mul_div_assoc,mul_inv_cancel₀ hp.ne'] using hh
  · have hh:=mul_le_mul_of_nonneg_left hhi' hp.le
    simpa only [pow_one,mul_left_comm,mul_inv_cancel₀ hp.ne',mul_one] using hh
def prefixParticle (s:Solution) (T:ℝ) (p:ℝ × Phase):ℝ :=
 s.f (prefixClamp T p.1,p.2)
def prefixField (E:Field) (T:ℝ) (p:ℝ × Vec):Vec :=
  E (prefixClamp T p.1,p.2)
lemma EnergyPrefix.continuous_prefixParticle {s:Solution} {T:ℝ} (hs:EnergyPrefix s T) (hT:0 ≤ T):Continuous (prefixParticle s T) :=
 hs.f_smooth.continuousOn.comp_continuous
  ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
  (fun p=>⟨prefixClamp_mem hT p.1,mem_univ _⟩)
lemma continuous_prefixField {E:Field} {T:ℝ}
    (hE:ContinuousOn E (Icc 0 T ×ˢ (univ:Set Vec))) (hT:0 ≤ T):Continuous (prefixField E T) :=
  hE.comp_continuous
    ((continuous_const.max (continuous_const.min continuous_fst)).prodMk continuous_snd)
    (fun p=>⟨prefixClamp_mem hT p.1,mem_univ _⟩)
lemma measurable_coneBinDensity {g:Particle} (hg:Measurable g) {X V:ℝ → Vec} (hX:Measurable X) (hV:Measurable V) (B:ClosedConeBin):Measurable (fun z:ConeCoordinate=>∫⁻ v in coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),ENNReal.ofReal (g (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v)))):=by
 let H:Set (ConeCoordinate × Vec) :=
  {p | p.2∈coneBinMomentumSet B p.1.2.2.1 (velocity (V p.1.1))}
 have hn:Measurable (fun p:ConeCoordinate × Vec=>p.1.2.2.1) :=
  measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
 have hv:Measurable (fun p:ConeCoordinate × Vec=>velocity p.2) :=
  (contDiff_velocity (k:=0)).continuous.measurable.comp measurable_snd
 have ha:Measurable (fun p:ConeCoordinate × Vec=>velocity (V p.1.1)) :=
  (contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp (measurable_fst.comp measurable_fst))
 have hH:MeasurableSet H:=by
  exact (measurableSet_Icc.preimage ((contDiff_q (k:=0)).continuous.measurable.comp measurable_snd)).inter
   ((measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp (hn.prodMk hv)))).inter
    (measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp (ha.prodMk hv)))))
 have hf:Measurable (fun p:ConeCoordinate × Vec =>
   ENNReal.ofReal (g (p.1.2.1,(X p.1.1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)))):=by
  exact (hg.comp ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
   (((hX.comp (measurable_fst.comp measurable_fst)).sub
    (((measurable_fst.comp measurable_fst).sub (measurable_fst.comp (measurable_snd.comp measurable_fst))).smul hn)).prodMk
    measurable_snd))).ennreal_ofReal
 have hm:Measurable (fun z:ConeCoordinate =>
   ∫⁻ v:Vec,H.indicator (fun p=>ENNReal.ofReal (g (p.1.2.1,
    (X p.1.1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)))) (z,v)) :=
  (hf.indicator hH).lintegral_prod_right'
 convert hm using 1
 ext z
 rw [← lintegral_indicator (measurableSet_coneBinMomentumSet B _ _)]
 apply lintegral_congr
 intro v
 rfl
lemma physicalBinDensity_aemeasurable {s:Solution} {T:ℝ} (hs:EnergyPrefix s T)
    (hT:0 ≤ T) {X V:ℝ → Vec} (hX:Measurable X) (hV:Measurable V)
    (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) (hJT:J⊆Icc 0 T):AEMeasurable (fun z:ConeCoordinate=>physicalBinDensity s X V B z.1 z.2.1 z.2.2)
      (physicalBinMeasure V B J):=by
  have hm:=(measurable_coneBinDensity (hs.continuous_prefixParticle hT).measurable hX hV B).aemeasurable
    (μ:=physicalBinMeasure V B J)
  apply hm.congr
  apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV B hJ)
  intro z hz
  unfold physicalBinDensity
  apply lintegral_congr
  intro v
  rw [prefixParticle,prefixClamp_eq (show z.2.1∈Icc 0 T from ⟨hz.2.1.1,hz.2.1.2.trans (hJT hz.1).2⟩)]
lemma physicalBin_integral_le_budget {V:ℝ → Vec} (hV:Measurable V)
    (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) (k j:ℕ)
    (hangle:∀ D∈Icc B.Dmin B.Dmax,DyadicWindow k j (Real.sqrt (D/2)))
    {g:ConeCoordinate → ℝ≥0∞} (hg:Measurable g):(∫⁻ z,g z ∂physicalBinMeasure V B J) ≤
      ∫⁻ t in J,∫⁻ r in Icc 0 t,∫⁻ n:Sphere,
        (receiverAngularSet (fun t=>velocity (V t)) k j t).indicator
          (fun n=>g (t,r,n)) n ∂sphereMeasure:=by
  classical
  have hbase:=measurableSet_physicalBinBase hV B hJ
  unfold physicalBinMeasure
  rw [← lintegral_indicator hbase,lintegral_prod _ (hg.indicator hbase).aemeasurable]
  rw [← lintegral_indicator hJ]
  apply lintegral_mono
  intro t
  by_cases ht:t∈J
  · rw [indicator_of_mem ht]
    have hm:Measurable (fun p:ℝ × Sphere=>(physicalBinBase V B J).indicator g (t,p)) :=
      (hg.indicator hbase).comp (measurable_const.prodMk measurable_id)
    dsimp only
    rw [lintegral_prod _ hm.aemeasurable,← lintegral_indicator measurableSet_Icc]
    apply lintegral_mono
    intro r
    by_cases hr:r∈Icc 0 t
    · rw [indicator_of_mem hr]
      apply lintegral_mono
      intro n
      dsimp only
      by_cases hz:(t,r,n)∈physicalBinBase V B J
      · rw [indicator_of_mem hz,indicator_of_mem (show n∈receiverAngularSet
          (fun t=>velocity (V t)) k j t from hangle _ hz.2.2.2.2)]
      · rw [indicator_of_notMem hz]
        exact bot_le
    · rw [indicator_of_notMem hr]
      apply le_of_eq
      apply lintegral_eq_zero_of_ae_eq_zero
      apply ae_of_all
      intro n
      exact indicator_of_notMem (fun hz=>hr hz.2.1) _
  · rw [indicator_of_notMem ht]
    apply le_of_eq
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all
    intro p
    exact indicator_of_notMem (fun hz=>ht hz.1) _
def prefixConeGood (s:Solution) (T:ℝ) (X:ℝ → Vec) (z:ConeCoordinate):ℝ :=
  goodField (prefixField s.E T (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1))
    (prefixField s.B T (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1
lemma EnergyPrefix.measurable_prefixConeGood {s:Solution} {T:ℝ}
    (hs:EnergyPrefix s T) (hT:0 ≤ T) {X:ℝ → Vec} (hX:Measurable X):Measurable (prefixConeGood s T X):=by
  have hn:Measurable (fun z:ConeCoordinate=>z.2.2.1) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
  have hy:Measurable (fun z:ConeCoordinate =>
      (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) :=
    (measurable_fst.comp measurable_snd).prodMk
      ((hX.comp measurable_fst).sub ((measurable_fst.sub (measurable_fst.comp measurable_snd)).smul hn))
  have hE:=(continuous_prefixField hs.E_smooth.continuousOn hT).measurable.comp hy
  have hB:=(continuous_prefixField hs.B_smooth.continuousOn hT).measurable.comp hy
  exact (hE.add ((contDiff_cross (k:=0)).continuous.measurable.comp (hn.prodMk hB))).norm.add
    (continuous_dot.measurable.comp (hn.prodMk hB)).abs
lemma EnergyPrefix.physicalBin_goodField {s:Solution} {T lo hi I:ℝ}
    (hs:EnergyPrefix s T) (hT:0 ≤ T) {X V:ℝ → Vec}
    (hX:Measurable X) (hV:Measurable V) (B:ClosedConeBin) (k j:ℕ)
    (hJ:Icc lo hi⊆Icc 0 T) (hI:0<I)
    (hangle:∀ D∈Icc B.Dmin B.Dmax,DyadicWindow k j (Real.sqrt (D/2))):(∫⁻ z:ConeCoordinate,ENNReal.ofReal ((z.1-z.2.1)^2 * prefixConeGood s T X z^2)
      ∂physicalBinMeasure V B (Icc lo hi)) ≤
      ENNReal.ofReal I * goodFieldBudget s X (fun t=>velocity (V t)) k lo hi I j:=by
  classical
  have hg:Measurable (fun z:ConeCoordinate =>
      ENNReal.ofReal ((z.1-z.2.1)^2 * prefixConeGood s T X z^2)) :=
    ((measurable_fst.sub (measurable_fst.comp measurable_snd)).pow_const 2 |>.mul
      ((hs.measurable_prefixConeGood hT hX).pow_const 2)).ennreal_ofReal
  have hbound:=physicalBin_integral_le_budget hV B (J:=Icc lo hi) measurableSet_Icc k j hangle hg
  have heq:(∫⁻ t in Icc lo hi,∫⁻ r in Icc 0 t,∫⁻ n:Sphere,
      (receiverAngularSet (fun t=>velocity (V t)) k j t).indicator
        (fun n=>ENNReal.ofReal ((t-r)^2 * prefixConeGood s T X (t,r,n)^2)) n ∂sphereMeasure) =
      ∫⁻ t in Icc lo hi,goodFieldBinConeMass s X (fun t=>velocity (V t)) k j t:=by
    apply setLIntegral_congr_fun measurableSet_Icc
    intro t ht
    apply setLIntegral_congr_fun measurableSet_Icc
    intro r hr
    apply lintegral_congr
    intro n
    have hrT:r∈Icc 0 T:=⟨hr.1,hr.2.trans (hJ ht).2⟩
    simp only [prefixConeGood,prefixField,prefixClamp_eq hrT]
  rw [heq] at hbound
  unfold goodFieldBudget
  rw [← mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hI).ne' ENNReal.ofReal_ne_top,one_mul]
  exact hbound
def closedBinHits (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (B:ClosedConeBin) (S:Set Phase) (a b c d:ℝ) (z:Phase):Set ℝ :=
 {r | z∈S ∧ r∈Icc c d ∧ ∃ t∈Icc a b,InClosedConeBin α zX B t r z}
lemma PhaseFlowOn.compact_closedBinHits_labels {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b ⊆ Icc 0 T) (hC:Icc c d ⊆ Icc 0 T):IsCompact {z | (closedBinHits F.flow zX B S a b c d z).Nonempty}:=by
  convert F.compact_closed_bin_hit_labels (a:=a) (b:=b) (c:=c) (d:=d) hs hT zX B hS using 1
  ext z
  constructor
  · rintro ⟨r,hz,hr,t,ht,hbin⟩
    exact ⟨hz,t,hJ ht,r,hC hr,ht,hr,hbin⟩
  · rintro ⟨hz,t,_,r,_,ht,hr,hbin⟩
    exact ⟨r,hz,hr,t,ht,hbin⟩
lemma PhaseFlowOn.averaged_cell_occupation_interior {s:Solution} {T a b p D:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hCT:Icc a b ⊆ Icc (0:ℝ) T) {H:Phase → Set ℝ} {Z:Set Phase} (hZ:MeasurableSet Z) {G:Set (ℝ × Phase)} (hD:∀ z,volume (H z) ≤ ENNReal.ofReal D) (hz:∀ z,(H z).Nonempty → z∈Z) (hmom:∀ t∈Ioo a b,∀ z∈Z,p ≤ q (F.flow z t).2) (hG:∀ t∈Ioo a b,∀ z∈Z,(t,F.flow z t)∈G):ENNReal.ofReal (b-a)*ENNReal.ofReal p*labelOccupation (fun z=>s.f (0,z)) H ≤ ENNReal.ofReal D*∫⁻ t in Icc a b,∫⁻ z:Phase,G.indicator (fun q=>ENNReal.ofReal (RVM.q q.2.2*s.f q)) (t,z):=by
  have hbnd:=lintegral_mono_ae (μ:=volume.restrict (Ioo a b))
    (ae_restrict_of_forall_mem measurableSet_Ioo (fun t ht =>
      F.restricted_label_mass_bound hs (hCT (Ioo_subset_Icc_self ht)) hZ (hmom t ht) (hG t ht)))
  rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo] at hbnd
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ:=volume) (a:=a) (b:=b))] at hbnd
  have hocc:=labelOccupation_le_duration_mass hZ hD hz (f₀:=fun z=>s.f (0,z))
  calc
    _ ≤ ENNReal.ofReal (b-a)*ENNReal.ofReal p*(ENNReal.ofReal D*
        ∫⁻ z in Z,ENNReal.ofReal (s.f (0,z))):=mul_le_mul' le_rfl hocc
    _ = ENNReal.ofReal D*((ENNReal.ofReal p*∫⁻ z in Z,ENNReal.ofReal (s.f (0,z))) *
        ENNReal.ofReal (b-a)):=by ac_rfl
    _ ≤ _:=by gcongr
lemma dyadicWindow_momentum_enlarged {Q:ℝ} {n:ℕ} (hQ:0 < Q) (hlo:(2:ℝ)^n/4 ≤ Q) (hhi:Q ≤ 4*(2:ℝ)^n):DyadicWindow 4 n Q⁻¹:=by
 norm_num [DyadicWindow]
 rw [← div_eq_mul_inv,le_div_iff₀ hQ,div_le_iff₀ hQ]
 constructor <;> nlinarith [pow_pos (show (0:ℝ)<2 by norm_num) n]
lemma dyadicWindow_angle_enlarged {r:ℝ} {n:ℕ} (hlo:(2:ℝ)⁻¹^n/4 ≤ r) (hhi:r ≤ 6*(2:ℝ)⁻¹^n):DyadicWindow 4 n r:=by
 have he:(2:ℝ)^n*(2:ℝ)⁻¹^n=1:=by
  rw [← mul_pow]; norm_num
 have hl:=mul_le_mul_of_nonneg_left hlo (show 0 ≤ (2:ℝ)^n by positivity)
 have hh:=mul_le_mul_of_nonneg_left hhi (show 0 ≤ (2:ℝ)^n by positivity)
 norm_num [DyadicWindow]
 constructor <;> nlinarith
lemma small_closed_bin_hit_geometry {α:Phase → ℝ → Phase} {zX:ℝ → Phase} {z:Phase} {B:ClosedConeBin} {t r φ:ℝ} (hbin:InClosedConeBin α zX B t r z) (hr:0 < B.rmin) (hφ:0 < φ) (hd:B.dmax ≤ φ^2/32) (hDlo:φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin):∃ n:Vec,‖n‖=1 ∧ (zX t).1-(α z r).1=(t-r) • n ∧ ‖velocity (zX t).2-n‖ ≤ 4*φ ∧ φ/2 ≤ ‖velocity (α z r).2-velocity (zX t).2‖ ∧ ‖velocity (α z r).2-velocity (zX t).2‖ ≤ 5*φ:=by
 have hR:0 < t-r:=hr.trans_le hbin.2.1.1
 have hb:=(inClosedConeBin_iff hR).mp hbin
 let n:Vec:=(t-r)⁻¹ • ((zX t).1-(α z r).1)
 have hn:‖n‖=1:=by
  dsimp only [n]
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),← hb.1,
   inv_mul_cancel₀ hR.ne']
 have hgeom:(zX t).1-(α z r).1=(t-r) • n:=by
  dsimp only [n]
  rw [smul_smul,mul_inv_cancel₀ hR.ne',one_smul]
 have hsrc:‖n-velocity (α z r).2‖ ≤ φ/4:=by
  have hid:=cone_angle_identity (α z r).2 n hn
  have hbound:=hb.2.2.2.2.1.2.trans hd
  nlinarith [sq_nonneg ((q (α z r).2)⁻¹),norm_nonneg (n-velocity (α z r).2)]
 have hlo:φ^2/2 ≤ 1-dot n (velocity (zX t).2) :=
  hDlo.trans hb.2.2.2.2.2.1.1
 have hhi:1-dot n (velocity (zX t).2) ≤ 8*φ^2 :=
  hb.2.2.2.2.2.1.2.trans hDhi
 have hinv:(q (zX t).2)⁻¹ ≤ φ/4:=by
  rw [inv_le_iff_one_le_mul₀ (q_pos _)]
  have hh:=mul_le_mul_of_nonneg_left hb.2.2.2.1.1 hφ.le
  nlinarith
 have hrec:‖velocity (zX t).2-n‖ ≤ 4*φ:=by
  rw [norm_sub_rev]
  have hid:=cone_angle_identity (zX t).2 n hn
  nlinarith [sq_nonneg ((q (zX t).2)⁻¹),norm_nonneg (n-velocity (zX t).2)]
 exact ⟨n,hn,hgeom,hrec,actual_small_sector_velocity hn hφ.le hinv hsrc hlo hhi⟩
lemma PhaseFlowOn.small_closed_bin_cell_data {s:Solution} {T M A P L lo hi a b c d massScale φ C p:ℝ} (F:PhaseFlowOn s.E s.B T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hlo0:0 ≤ lo) (hhiT:hi ≤ T) (hJ:Icc a b ⊆ Icc lo hi) (hC:Icc c d ⊆ Icc lo hi) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hφ:0 < φ) (hφ1:φ ≤ 1) (hconst:128 ≤ C) (hlen:hi-lo ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2) (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32) (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin) (hr:0 < B.rmin) (hd:B.dmax ≤ φ^2/32) (hDlo:φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin) (HX:IncrementBootstrap (fun t=>(zX t).2) T M A P L) (HZ:∀ z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L):∀ z,(closedBinHits F.flow zX B S a b c d z).Nonempty → volume (closedBinHits F.flow zX B S a b c d z) ≤ ENNReal.ofReal (40*B.rmax) ∧ ∀ t∈Icc c d,p/256 ≤ q (F.flow z t).2 ∧ q (F.flow z t).2 ≤ p/16 ∧ φ/4 ≤ ‖velocity (F.flow z t).2-velocity (zX t).2‖ ∧ ‖velocity (F.flow z t).2-velocity (zX t).2‖ ≤ 6*φ:=by
  let U:=Icc lo hi
  have hUT:U ⊆ Icc 0 T:=Icc_subset_Icc hlo0 hhiT
  have hCT:Icc c d ⊆ Icc 0 T:=hC.trans hUT
  have hstable (z:Phase) (H:IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L)
      (r:ℝ) (hr:r∈U) (hqm:massScale ≤ q (F.flow z r).2) :=
    H.velocity_stability_scale hlo0 hhiT hr ((F.continuousOn_time z).snd.mono hUT)
      hM hA hP hL hm hφ hφ1 hconst hqm hlen
  intro z hz
  obtain ⟨r₀,hzS,hr₀,t₀,ht₀,hbin₀⟩:=hz
  have hsource:=hstable z (HZ z hzS) r₀ (hC hr₀) (hmq.trans hbin₀.2.2.1.1)
  have hreceiver:=HX.velocity_stability_scale hlo0 hhiT (hJ ht₀) (zX.cont.snd.mono hUT) hM hA hP hL hm hφ hφ1 hconst (hmw.trans hbin₀.2.2.2.1.1) hlen
  obtain ⟨n₀,_,_,_,hsep₀,hupper₀⟩:=small_closed_bin_hit_geometry hbin₀ hr hφ hd hDlo hDhi hw
  have href (t:ℝ) (ht:t∈U) :
      ‖velocity (F.flow z t).2-velocity (zX t).2-
        (velocity (F.flow z r₀).2-velocity (zX t₀).2)‖ ≤ φ/16:=by
    have hh:=relative_ref_triangle (hsource t ht).2.1 (hreceiver t ht).2.1
    linarith
  constructor
  · have hsep (r:ℝ) (hrH:r∈closedBinHits F.flow zX B S a b c d z) :
        ‖(F.flow z r).1-(zX r).1‖ ≤ 5*B.rmax*φ:=by
      obtain ⟨_,hrC,t,htJ,hbin⟩:=hrH
      obtain ⟨n,_,hgeom,hangle,_,_⟩:=small_closed_bin_hit_geometry hbin hr hφ hd hDlo hDhi hw
      have hrt:r ≤ t:=by linarith [hbin.2.1.1]
      have hsub:Icc r t ⊆ U:=Icc_subset_Icc (hC hrC).1 (hJ htJ).2
      have hh:=retarded_same_time_separation hrt
        (fun u hu=>((zX.ode u (hUT (hsub hu))).mono (hsub.trans hUT)))
        (fun u hu=>velocity_ref_triangle (hreceiver u (hsub hu)).2.1
          (hreceiver t (hJ htJ)).2.1 hangle) hgeom
      have hrad:0 ≤ B.rmax:=(sub_nonneg.mpr hrt).trans hbin.2.1.2
      calc
        _ ≤ (4*φ+2*(φ/32))*(t-r):=hh
        _ ≤ (5*φ)*B.rmax:=mul_le_mul (by linarith) hbin.2.1.2
          (sub_nonneg.mpr hrt) (by positivity)
        _ = _:=by ring
    have hh:=stable_cell_duration (convex_Icc c d)
      (show closedBinHits F.flow zX B S a b c d z ⊆ Icc c d from fun _ h=>h.2.1)
      (half_pos hφ) hsep₀ (zX.cont.fst.mono hCT)
      ((F.continuousOn_time z).fst.mono hCT)
      (fun r hr=>((zX.ode r (hCT (interior_subset hr))).mono hCT).hasDerivAt (mem_interior_iff_mem_nhds.mp hr))
      (fun r hr=>((F.ode z r (hCT (interior_subset hr))).mono hCT).hasDerivAt
        (mem_interior_iff_mem_nhds.mp hr) |>.fst)
      (fun r hr=>(href r (hC (interior_subset hr))).trans (by linarith)) hsep
    convert hh using 1
    congr 1
    field_simp; ring
  · intro t ht
    have hq:=(hsource t (hC ht)).2.2
    have hqlo:=hqmin.trans hbin₀.2.2.1.1
    have hqhi:=hbin₀.2.2.1.2.trans hqmax
    refine ⟨by linarith,by linarith,?_,?_⟩
    · have hn:=norm_sub_norm_le
        (velocity (F.flow z r₀).2-velocity (zX t₀).2)
        (velocity (F.flow z t).2-velocity (zX t).2)
      have hh:‖(velocity (F.flow z r₀).2-velocity (zX t₀).2)-
          (velocity (F.flow z t).2-velocity (zX t).2)‖ ≤ φ/16:=by
        rw [norm_sub_rev]
        exact href t (hC ht)
      linarith
    · have hn:=norm_sub_norm_le
        (velocity (F.flow z t).2-velocity (zX t).2)
        (velocity (F.flow z r₀).2-velocity (zX t₀).2)
      linarith [href t (hC ht)]
lemma PhaseFlowOn.small_closed_bin_cell_payment {s:Solution} {T M A P L lo hi a b c d massScale φ C p:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (np nf:ℕ) (hp:p=64*(2:ℝ)^np) (hφeq:φ=(2:ℝ)⁻¹^nf) (hlo0:0 ≤ lo) (hhiT:hi ≤ T) (hJ:Icc a b ⊆ Icc lo hi) (hC:Icc c d ⊆ Icc lo hi) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hφ:0 < φ) (hφ1:φ ≤ 1) (hconst:128 ≤ C) (hlen:hi-lo ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2) (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32) (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin) (hr:0 < B.rmin) (hd:B.dmax ≤ φ^2/32) (hDlo:φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin) (HX:IncrementBootstrap (fun t=>(zX t).2) T M A P L) (HZ:∀ z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L):ENNReal.ofReal (d-c)*ENNReal.ofReal (p/256)*labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b c d) ≤ ENNReal.ofReal (40*B.rmax)*∫⁻ t in Icc c d,∫⁻ z:Phase,(sameTimeBudgetSet F.flow zX T 4 (np,nf)).indicator (fun q=>ENNReal.ofReal (RVM.q q.2.2*s.f q)) (t,z):=by
  have hUT:Icc lo hi ⊆ Icc 0 T:=Icc_subset_Icc hlo0 hhiT
  have hCT:=hC.trans hUT
  have hdata:=F.small_closed_bin_cell_data zX B hlo0 hhiT hJ hC hM hA hP hL
    hm hφ hφ1 hconst hlen hqmin hqmax hmq hmw hr hd hDlo hDhi hw HX HZ
  have hlabels:=F.compact_closedBinHits_labels hs hT zX B hS (hJ.trans hUT) hCT
  apply F.averaged_cell_occupation_interior hs hCT hlabels.measurableSet
  · intro z
    by_cases hz:(closedBinHits F.flow zX B S a b c d z).Nonempty
    · exact (hdata z hz).1
    · simp only [not_nonempty_iff_eq_empty.mp hz,measure_empty,zero_le]
  · exact fun _ hz=>hz
  · exact fun t ht z hz=>((hdata z hz).2 t (Ioo_subset_Icc_self ht)).1
  · intro t ht z hz
    obtain ⟨hqlo,hqhi,hvlo,hvhi⟩:=(hdata z hz).2 t (Ioo_subset_Icc_self ht)
    refine ⟨⟨?_,?_⟩,dyadicWindow_momentum_enlarged (q_pos _) ?_ ?_,
      dyadicWindow_angle_enlarged ?_ ?_⟩
    · have hct:0 ≤ c:=(hCT (left_mem_Icc.mpr (le_of_lt (ht.1.trans ht.2)))).1
      exact hct.trans_lt ht.1
    · have hdt:d ≤ T:=(hCT (right_mem_Icc.mpr (le_of_lt (ht.1.trans ht.2)))).2
      exact ht.2.trans_le hdt
    · rw [hp] at hqlo
      linarith
    · rw [hp] at hqhi
      linarith
    · simpa only [← hφeq] using hvlo
    · simpa only [← hφeq] using hvhi
lemma sameTimeBudget_energy_le_joint {s:Solution} {α:Phase → ℝ → Phase} {zX:ℝ → Phase} {T a b I:ℝ} {k:ℕ} {n:ℕ × ℕ} (hJ:Icc a b ⊆ Icc (0:ℝ) T) (hI:0 < I):(∫⁻ t in Icc a b,∫⁻ z:Phase,(sameTimeBudgetSet α zX T k n).indicator (fun q=>ENNReal.ofReal (RVM.q q.2.2*s.f q)) (t,z)) ≤ ENNReal.ofReal I*jointEnergyBudget s α zX T k a b I n:=by
 rw [jointEnergyBudget_eq k hJ n,← mul_assoc,
  ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr hI) ENNReal.ofReal_ne_top,one_mul]
 exact lintegral_mono fun t=>lintegral_mono fun z=>le_add_right le_rfl
lemma closedBinHits_clip_receiver (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (B:ClosedConeBin) (S:Set Phase) (a b c d:ℝ):closedBinHits α zX B S a b c d=closedBinHits α zX B S (max a c) (min b (d+B.rmax)) c d:=by
  funext z
  ext r
  constructor
  · rintro ⟨hz,hr,t,ht,hbin⟩
    have hrt:r ≤ t:=by
      have hh:=hbin.1
      linarith [norm_nonneg ((zX t).1-(α z r).1)]
    exact ⟨hz,hr,t,⟨max_le ht.1 (hr.1.trans hrt),le_min ht.2 (by
      have hh:=hbin.2.1.2
      linarith [hr.2])⟩,hbin⟩
  · rintro ⟨hz,hr,t,ht,hbin⟩
    exact ⟨hz,hr,t,⟨(le_max_left a c).trans ht.1,ht.2.trans (min_le_left _ _)⟩,hbin⟩
lemma PhaseFlowOn.compact_closedBinHits_joint {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b ⊆ Icc 0 T) (hC:Icc c d ⊆ Icc 0 T):IsCompact {p:ℝ × Phase | p.1∈closedBinHits F.flow zX B S a b c d p.2}:=by
  let K:Set (ℝ × ℝ × Phase):=(Icc a b ×ˢ (Icc c d ×ˢ S)) ∩
    {p | InClosedConeBin (prefixFlow F.flow T) (prefixCurve T zX) B p.1 p.2.1 p.2.2}
  have hK:IsCompact K:=(isCompact_Icc.prod (isCompact_Icc.prod hS)).inter_right
    (isClosed_inClosedConeBin (F.continuous_prefixFlow hs hT) (zX.continuous_prefixCurve hT) B)
  convert hK.image continuous_snd using 1
  ext p
  constructor
  · rintro ⟨hz,hr,t,ht,hbin⟩
    refine ⟨(t,p),⟨⟨ht,hr,hz⟩,?_⟩,rfl⟩
    change InClosedConeBin (prefixFlow F.flow T) (prefixCurve T zX) B t p.1 p.2
    simpa only [InClosedConeBin,prefixFlow,prefixCurve,prefixClamp_eq (hJ ht),
      prefixClamp_eq (hC hr)] using hbin
  · rintro ⟨⟨t,r,z⟩,⟨⟨ht,hr,hz⟩,hbin⟩,rfl⟩
    refine ⟨hz,hr,t,ht,?_⟩
    change InClosedConeBin (prefixFlow F.flow T) (prefixCurve T zX) B t r z at hbin
    simpa only [InClosedConeBin,prefixFlow,prefixCurve,prefixClamp_eq (hJ ht),
      prefixClamp_eq (hC hr)] using hbin
lemma PhaseFlowOn.measurable_closedBinHits_duration {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b ⊆ Icc 0 T) (hC:Icc c d ⊆ Icc 0 T):Measurable fun z=>volume (closedBinHits F.flow zX B S a b c d z) :=
 measurable_measure_prodMk_right (F.compact_closedBinHits_joint hs hT zX B hS hJ hC).measurableSet
lemma PhaseFlowOn.closedBinHits_occupation_le_sum {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) {ι:Type*} (N:Finset ι) (l u:ι → ℝ) (hJ:Icc a b ⊆ Icc 0 T) (hC:∀ i∈N,Icc (l i) (u i) ⊆ Icc 0 T) (hcover:Icc c d ⊆ ⋃ i∈N,Icc (l i) (u i)):labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b c d) ≤ ∑ i∈N,labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b (l i) (u i)):=by
  have hfm:Measurable (fun z:Phase=>ENNReal.ofReal (s.f (0,z))) :=
    (hs.f_smooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _=>⟨⟨le_rfl,hT⟩,mem_univ _⟩)).measurable.ennreal_ofReal
  have hsub (z:Phase):closedBinHits F.flow zX B S a b c d z ⊆
      ⋃ i∈N,closedBinHits F.flow zX B S a b (l i) (u i) z:=by
    rintro r ⟨hz,hr,t,ht,hbin⟩
    obtain ⟨i,hi,hrC⟩:=mem_iUnion₂.mp (hcover hr)
    exact mem_iUnion₂.mpr ⟨i,hi,hz,hrC,t,ht,hbin⟩
  unfold labelOccupation
  rw [← lintegral_finsetSum (f:=fun i z=>ENNReal.ofReal (s.f (0,z)) *
    volume (closedBinHits F.flow zX B S a b (l i) (u i) z)) N (fun i hi=>hfm.mul
    (F.measurable_closedBinHits_duration hs hT zX B hS hJ (hC i hi)))]
  apply lintegral_mono
  intro z
  calc
    _ ≤ ENNReal.ofReal (s.f (0,z))*∑ i∈N,
        volume (closedBinHits F.flow zX B S a b (l i) (u i) z) :=
      mul_le_mul' le_rfl ((measure_mono (hsub z)).trans (measure_biUnion_finset_le _ _))
    _ = _:=Finset.mul_sum _ _ _
lemma PhaseFlowOn.small_closed_bin_cells_payment {s:Solution} {T M A P L a b massScale φ C p len aStar bStar I:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) {ι:Type*} (N:Finset ι) (l u lo hi:ι → ℝ) (np nf:ℕ) (hp:p=64*(2:ℝ)^np) (hφeq:φ=(2:ℝ)⁻¹^nf) (hlo0:∀ i∈N,0 ≤ lo i) (hhiT:∀ i∈N,hi i ≤ T) (hJ:∀ i∈N,Icc (max a (l i)) (min b (u i+B.rmax)) ⊆ Icc (lo i) (hi i)) (hC:∀ i∈N,Icc (l i) (u i) ⊆ Icc (lo i) (hi i)) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hφ:0 < φ) (hφ1:φ ≤ 1) (hconst:128 ≤ C) (hstable:∀ i∈N,hi i-lo i ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2) (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32) (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin) (hr:0 < B.rmin) (hd:B.dmax ≤ φ^2/32) (hDlo:φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin) (HX:IncrementBootstrap (fun t=>(zX t).2) T M A P L) (HZ:∀ z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L) (hlen:∀ i∈N,u i-l i=len) (hdisj:Set.PairwiseDisjoint (↑N) (fun i=>Ioc (l i) (u i))) (hsub:∀ i∈N,Ioc (l i) (u i)⊆Icc aStar bStar) (hStar:Icc aStar bStar ⊆ Icc 0 T) (hI:0 < I):ENNReal.ofReal len*ENNReal.ofReal (p/256)*(∑ i∈N,labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b (l i) (u i))) ≤ ENNReal.ofReal (40*B.rmax)*ENNReal.ofReal I*jointEnergyBudget s F.flow zX T 4 aStar bStar I (np,nf):=by
  let g:ℝ → ℝ≥0∞:=fun t=>∫⁻ z:Phase,
    (sameTimeBudgetSet F.flow zX T 4 (np,nf)).indicator
      (fun q=>ENNReal.ofReal (RVM.q q.2.2*s.f q)) (t,z)
  calc
    _ = ∑ i∈N,ENNReal.ofReal len*ENNReal.ofReal (p/256) *
        labelOccupation (fun z=>s.f (0,z))
          (closedBinHits F.flow zX B S a b (l i) (u i)):=Finset.mul_sum _ _ _
    _ ≤ ∑ i∈N,ENNReal.ofReal (40*B.rmax)*∫⁻ t in Icc (l i) (u i),g t:=by
      apply Finset.sum_le_sum
      intro i hiN
      rw [closedBinHits_clip_receiver]
      exact hlen i hiN ▸ F.small_closed_bin_cell_payment hs hT zX B hS np nf hp hφeq
        (hlo0 i hiN) (hhiT i hiN) (hJ i hiN) (hC i hiN) hM hA hP hL hm hφ hφ1
        hconst (hstable i hiN) hqmin hqmax hmq hmw hr hd hDlo hDhi hw HX HZ
    _ = ENNReal.ofReal (40*B.rmax)*(∑ i∈N,∫⁻ t in Icc (l i) (u i),g t) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (40*B.rmax)*∫⁻ t in Icc aStar bStar,g t :=
      mul_le_mul' le_rfl (sum_cell_lintegral_le N l u g hdisj hsub)
    _ ≤ _:=by
      rw [mul_assoc]
      exact mul_le_mul' le_rfl (sameTimeBudget_energy_le_joint hStar hI)
lemma PhaseFlowOn.small_closed_bin_cell_crude {s:Solution} {T M A P L lo hi a b c d massScale φ C p:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (t₀:ℝ) (ht₀:t₀∈Icc c d) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hlo0:0 ≤ lo) (hhiT:hi ≤ T) (hJ:Icc a b ⊆ Icc lo hi) (hC:Icc c d ⊆ Icc lo hi) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hφ:0 < φ) (hφ1:φ ≤ 1) (hconst:128 ≤ C) (hlen:hi-lo ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2) (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32) (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin) (hr:0 < B.rmin) (hd:B.dmax ≤ φ^2/32) (hDlo:φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin) (HX:IncrementBootstrap (fun t=>(zX t).2) T M A P L) (HZ:∀ z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L):ENNReal.ofReal (p/256)*labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b c d) ≤ ENNReal.ofReal (40*B.rmax)*ENNReal.ofReal (s.E_cap):=by
  have hdata:=F.small_closed_bin_cell_data zX B hlo0 hhiT hJ hC hM hA hP hL
    hm hφ hφ1 hconst hlen hqmin hqmax hmq hmw hr hd hDlo hDhi hw HX HZ
  apply F.label_occupation_cell_bound hs ((hC.trans (Icc_subset_Icc hlo0 hhiT)) ht₀)
  · intro z
    by_cases hz:(closedBinHits F.flow zX B S a b c d z).Nonempty
    · exact (hdata z hz).1
    · simp only [not_nonempty_iff_eq_empty.mp hz,measure_empty,zero_le]
  · exact fun z hz=>((hdata z hz).2 t₀ ht₀).1
lemma closedBinHits_clip_source (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (B:ClosedConeBin) (S:Set Phase) (a b T:ℝ):closedBinHits α zX B S a b 0 T=closedBinHits α zX B S a b (max 0 (a-B.rmax)) (min T b):=by
  funext z
  ext r
  constructor
  · rintro ⟨hz,hr,t,ht,hbin⟩
    have hrt:r ≤ t:=by
      have hh:=hbin.1
      linarith [norm_nonneg ((zX t).1-(α z r).1)]
    refine ⟨hz,⟨max_le hr.1 ?_,le_min hr.2 (hrt.trans ht.2)⟩,t,ht,hbin⟩
    linarith [hbin.2.1.2,ht.1]
  · rintro ⟨hz,hr,t,ht,hbin⟩
    exact ⟨hz,⟨(le_max_left _ _).trans hr.1,hr.2.trans (min_le_left _ _)⟩,t,ht,hbin⟩
lemma ennreal_sum_le_erase_add {ι:Type*} [DecidableEq ι] (S:Finset ι) (i:ι) (f:ι → ℝ≥0∞):∑ j∈S,f j ≤ (∑ j∈S.erase i,f j)+f i:=by
  classical
  by_cases hi:i∈S
  · exact le_of_eq (Finset.sum_erase_add _ _ hi).symm
  · rw [Finset.erase_eq_self.mpr hi]
    exact le_add_right le_rfl
lemma PhaseFlowOn.small_closed_bin_refined_stable {s:Solution} {T M A P L a b massScale φ C p len I:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (np nf:ℕ) (hp:p=64*(2:ℝ)^np) (hφeq:φ=(2:ℝ)⁻¹^nf) (ha:0 ≤ a) (hb:b ≤ T) (hlen:0 < len) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hφ:0 < φ) (hφ1:φ ≤ 1) (hconst:128 ≤ C) (hstable:2*len ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2) (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32) (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin) (hr:0 < B.rmin) (hrmax:0 ≤ B.rmax) (hrad:B.rmax ≤ len) (hd:B.dmax ≤ φ^2/32) (hDlo:φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin) (HX:IncrementBootstrap (fun t=>(zX t).2) T M A P L) (HZ:∀ z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L) (hI:0 < I):ENNReal.ofReal len*ENNReal.ofReal (p/256)*labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b 0 T) ≤ ENNReal.ofReal (40*B.rmax)*(ENNReal.ofReal len*ENNReal.ofReal (s.E_cap)+ENNReal.ofReal I*jointEnergyBudget s F.flow zX T 4 (max 0 (a-B.rmax-len)) (min T (b+len)) I (np,nf)):=by
  classical
  let l:=sourceCellLo len
  let u:=sourceCellHi T len
  let w:=fun i=>min T (u i+B.rmax)
  let N:=selectedSourceCells T len a b B.rmax
  let last:=sourceCellLast T len
  let full:=N.erase last
  let O:ℕ → ℝ≥0∞:=fun i=>labelOccupation (fun z=>s.f (0,z))
    (closedBinHits F.flow zX B S a b (l i) (u i))
  have hgrid (i:ℕ) (hi:i ≤ last):0 ≤ l i ∧ l i ≤ u i ∧ u i ≤ T ∧ u i-l i ≤ len :=
    sourceCell_mem_prefix hT hlen hi
  have hN (i:ℕ) (hi:i∈N):i ≤ last:=by
    have hh:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    omega
  have hfullN (i:ℕ) (hi:i∈full):i∈N:=Finset.mem_of_mem_erase hi
  have hJC (i:ℕ):Icc (max a (l i)) (min b (u i+B.rmax)) ⊆ Icc (l i) (w i):=by
    intro t ht
    exact ⟨(le_max_right _ _).trans ht.1,
      le_min ((ht.2.trans (min_le_left _ _)).trans hb) (ht.2.trans (min_le_right _ _))⟩
  have hCC (i:ℕ) (hi:i ≤ last):Icc (l i) (u i) ⊆ Icc (l i) (w i):=by
    intro t ht
    exact ⟨ht.1,le_min (ht.2.trans (hgrid i hi).2.2.1) (by linarith [ht.2])⟩
  have hST (i:ℕ) (hi:i ≤ last):w i-l i ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2:=by
    have hg:=(hgrid i hi).2.2.2
    have hw:w i ≤ u i+B.rmax:=min_le_right _ _
    linarith
  have hsum:labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b 0 T) ≤
      (∑ i∈full,O i)+O last:=by
    refine le_trans ?_ (ennreal_sum_le_erase_add N last O)
    rw [closedBinHits_clip_source]
    apply F.closedBinHits_occupation_le_sum hs hT zX B hS N l u (Icc_subset_Icc ha hb)
    · intro i hi
      exact Icc_subset_Icc (hgrid i (hN i hi)).1 (hgrid i (hN i hi)).2.2.1
    · exact selectedSourceCells_cover hlen
  have hpay:ENNReal.ofReal len*ENNReal.ofReal (p/256)*(∑ i∈full,O i) ≤
      ENNReal.ofReal (40*B.rmax)*ENNReal.ofReal I*jointEnergyBudget s F.flow zX T 4
        (max 0 (a-B.rmax-len)) (min T (b+len)) I (np,nf):=by
    apply F.small_closed_bin_cells_payment hs hT zX B hS full l u l w np nf hp hφeq
      (fun i hi=>(hgrid i (hN i (hfullN i hi))).1) (fun _ _=>min_le_left _ _)
      (fun i _=>hJC i) (fun i hi=>hCC i (hN i (hfullN i hi)))
      hM hA hP hL hm hφ hφ1 hconst (fun i hi=>hST i (hN i (hfullN i hi)))
      hqmin hqmax hmq hmw hr hd hDlo hDhi hw HX HZ
    · intro i hi
      apply sourceCell_full hT hlen
      have hn:=hN i (hfullN i hi)
      have hne:=(Finset.mem_erase.mp hi).1
      omega
    · exact fun i _ j _ hij=>sourceCells_pairwise_disjoint hlen hij
    · intro i hi
      exact Ioc_subset_Icc_self.trans (selectedSourceCells_enlargement hT hlen (hfullN i hi))
    · exact Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    · exact hI
  have hclip:ENNReal.ofReal (p/256)*O last ≤
      ENNReal.ofReal (40*B.rmax)*ENNReal.ofReal (s.E_cap):=by
    dsimp only [O]
    rw [closedBinHits_clip_receiver]
    exact F.small_closed_bin_cell_crude hs (l last) (left_mem_Icc.mpr (hgrid last le_rfl).2.1)
      zX B (hgrid last le_rfl).1 (min_le_left _ _) (hJC last) (hCC last le_rfl)
      hM hA hP hL hm hφ hφ1 hconst (hST last le_rfl)
      hqmin hqmax hmq hmw hr hd hDlo hDhi hw HX HZ
  calc
    _ ≤ ENNReal.ofReal len*ENNReal.ofReal (p/256)*((∑ i∈full,O i)+O last) :=
      mul_le_mul' le_rfl hsum
    _ = ENNReal.ofReal len*ENNReal.ofReal (p/256)*(∑ i∈full,O i)+
        ENNReal.ofReal len*(ENNReal.ofReal (p/256)*O last):=by ring
    _ ≤ ENNReal.ofReal (40*B.rmax)*ENNReal.ofReal I*jointEnergyBudget s F.flow zX T 4
        (max 0 (a-B.rmax-len)) (min T (b+len)) I (np,nf) +
        ENNReal.ofReal len*(ENNReal.ofReal (40*B.rmax)*ENNReal.ofReal (s.E_cap)) :=
      add_le_add hpay (mul_le_mul' le_rfl hclip)
    _ = _:=by ring
lemma jointEnergyBudget_mono_interval (s:Solution) (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (k:ℕ) {a b c d I:ℝ} (n:ℕ × ℕ) (hsub:Icc a b ⊆ Icc c d):jointEnergyBudget s α zX T k a b I n ≤ jointEnergyBudget s α zX T k c d I n:=by
 unfold jointEnergyBudget
 exact mul_le_mul' le_rfl (lintegral_mono_set hsub)
lemma stable_source_enlargement {a b T r len I:ℝ} (hr:r ≤ len) (hlen:len ≤ I):Icc (max 0 (a-r-len)) (min T (b+len)) ⊆ Icc (max 0 (a-2*I)) (min T (b+I)):=by
  apply Icc_subset_Icc
  · apply max_le_max le_rfl
    linarith
  · exact min_le_min le_rfl (by linarith)
lemma stable_source_enlargement_length {a b T I:ℝ} (hab:b-a ≤ I):min T (b+I)-max 0 (a-2*I) ≤ 4*I:=by
 linarith [min_le_right T (b+I),le_max_right 0 (a-2*I)]
lemma PhaseFlowOn.stable_small_jointBudget_uniform {s:Solution} {T a b I:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) (hI:0 < I) (hab:b-a ≤ I):(∑' n:ℕ × ℕ,jointEnergyBudget s F.flow zX T 4 (max 0 (a-2*I)) (min T (b+I)) I n) ≤ (3*(4*4+1)^2:ℕ)*ENNReal.ofReal 4*ENNReal.ofReal (s.E_cap):=by
 exact F.jointEnergyBudget_uniform hs zX 4
  (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)) hI (by norm_num)
  (stable_source_enlargement_length hab)
lemma occupation_divide_cell {p len r I O E B:ℝ≥0∞} (hp:p ≠ 0) (hpfin:p ≠ ⊤) (hl:len ≠ 0) (hlfin:len ≠ ⊤) (h:len*p*O ≤ r*(len*E+I*B)):O ≤ r/p*(E+I/len*B):=by
  have hh:=mul_le_mul' (le_refl ((len*p)⁻¹)) h
  have hprod:len*p ≠ 0:=mul_ne_zero hl hp
  have hprodfin:len*p ≠ ⊤:=ENNReal.mul_ne_top hlfin hpfin
  rw [← mul_assoc,ENNReal.inv_mul_cancel hprod hprodfin,one_mul] at hh
  calc
    O ≤ (len*p)⁻¹*(r*(len*E+I*B)):=hh
    _ = r/p*(E+I/len*B):=by
      rw [ENNReal.mul_inv (Or.inl hl) (Or.inl hlfin),mul_add,div_eq_mul_inv,div_eq_mul_inv,mul_add]
      have he:len⁻¹*(p⁻¹*(r*(len*E)))=r*p⁻¹*E:=by
        calc
          _ = r*p⁻¹*(len⁻¹*len)*E:=by ac_rfl
          _ = _:=by rw [ENNReal.inv_mul_cancel hl hlfin,mul_one]
      rw [mul_assoc _ _ (r*(len*E)),he]
      ring
lemma signedPrimitive_decomposition (a u n:Vec) (hD:1-dot n a ≠ 0):signedPrimitive a u n = (u-n)+
      ((1-dot n a-(1-dot a u))/(1-dot n a)) • n:=by
  ext i
  simp only [signedPrimitive,PiLp.sub_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  field_simp
  ring
lemma small_deficit_difference {a u n:Vec} {θ φ : ℝ}
    (hn : ‖n‖=1) (hθ : 0 ≤ θ) (hφ : 0 ≤ φ) (hsmall : θ ≤ φ)
    (hd0:0 ≤ 1-dot n u) (hd:1-dot n u ≤ 8*θ^2)
    (hun : ‖u-n‖ ≤ 4*θ) (han : ‖a-n‖ ≤ 4*φ) :
    |(1-dot a u)-(1-dot n a)| ≤ 24*φ*θ:=by
  have he:(1-dot a u)-(1-dot n a)=(1-dot n u)+dot (a-n) (n-u):=by
    simp only [dot_sub_left,dot_sub_right,dot_self,hn,one_pow,dot_comm a n]
    ring
  rw [he]
  calc
    _ ≤ |1-dot n u|+|dot (a-n) (n-u)|:=abs_add_le _ _
    _ ≤ 8*θ^2+‖a-n‖*‖n-u‖:=by
      gcongr
      · rwa [abs_of_nonneg hd0]
      · rw [dot_eq_inner]
        exact abs_real_inner_le_norm _ _
    _ ≤ 8*θ^2+(4*φ)*(4*θ):=by
      gcongr
      rwa [norm_sub_rev]
    _ ≤ _:=by nlinarith [mul_le_mul_of_nonneg_right hsmall hθ]
lemma transverseProjection_add (w h k:Vec):transverseProjection w (h+k)=transverseProjection w h+transverseProjection w k :=
  velocityProjection_add _ _ _
lemma transverseProjection_smul (w h:Vec) (c:ℝ):transverseProjection w (c • h)=c • transverseProjection w h:=velocityProjection_smul _ _ _
lemma transverseProjection_normal_dist (w n:Vec) :
    ‖transverseProjection w n‖ ≤ ‖n-velocity w‖:=by
  have he:transverseProjection w n=transverseProjection w (n-velocity w):=by
    have hh:=transverseProjection_add w (n-velocity w) (velocity w)
    rw [sub_add_cancel,transverseProjection_velocity,add_zero] at hh
    exact hh
  rw [he]
  exact transverseProjection_norm _ _
lemma small_primitive_transverse {w u n:Vec} {θ φ : ℝ}
    (hθ : 0 ≤ θ) (hφ : 0 < φ)
    (hD : φ^2/2 ≤ 1-dot n (velocity w))
    (hun : ‖u-n‖ ≤ 4*θ) (han : ‖velocity w-n‖ ≤ 4*φ)
    (he : |(1-dot (velocity w) u)-(1-dot n (velocity w))| ≤ 24*φ*θ) :
    ‖transverseProjection w (signedPrimitive (velocity w) u n)‖ ≤ 196*θ:=by
  have hDpos:0 < 1-dot n (velocity w):=lt_of_lt_of_le (by positivity) hD
  have hratio : |(1-dot n (velocity w)-(1-dot (velocity w) u))/(1-dot n (velocity w))| ≤ 48*θ/φ:=by
    rw [abs_div,abs_of_pos hDpos,abs_sub_comm]
    apply (div_le_iff₀ hDpos).mpr
    have hm:=mul_le_mul_of_nonneg_left hD (by positivity:0 ≤ 48*θ/φ)
    have hh:48*θ/φ*(φ^2/2)=24*φ*θ:=by field_simp; ring
    rw [hh] at hm
    exact he.trans hm
  have hpn : ‖transverseProjection w n‖ ≤ 4*φ :=
    (transverseProjection_normal_dist w n).trans (by rwa [norm_sub_rev])
  rw [signedPrimitive_decomposition _ _ _ hDpos.ne',transverseProjection_add,transverseProjection_smul]
  calc
    _ ≤ ‖transverseProjection w (u-n)‖+
        ‖((1-dot n (velocity w)-(1-dot (velocity w) u))/(1-dot n (velocity w))) • transverseProjection w n‖:=norm_add_le _ _
    _ ≤ 4*θ+(48*θ/φ)*(4*φ):=by
      rw [norm_smul,Real.norm_eq_abs]
      exact add_le_add ((transverseProjection_norm _ _).trans hun) (mul_le_mul hratio hpn (norm_nonneg _) (by positivity))
    _ = _:=by field_simp; ring
def closedBinEulerian (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ) (B:ClosedConeBin) (S:Set Phase) (a b c d:ℝ):Set (ℝ × Phase) :=
 (fun p:ℝ × Phase=>(p.1,prefixFlow α T p.2 p.1)) ''
  {p:ℝ × Phase | p.1∈closedBinHits α zX B S a b c d p.2}
   ∩ spaceConeDomain α zX T
lemma measurableSet_spaceConeDomain (α:Phase → ℝ → Phase) (zX:ℝ → Phase) (T:ℝ):MeasurableSet (spaceConeDomain α zX T):=by
 exact (measurable_fst measurableSet_Ioo).inter
  (measurableSet_lt (measurable_snd.fst.sub measurable_const).norm
   (measurable_const.sub measurable_fst))
lemma PhaseFlowOn.measurable_closedBinEulerian {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b⊆Icc 0 T) (hC:Icc c d⊆Icc 0 T):MeasurableSet (closedBinEulerian F.flow zX T B S a b c d) :=
 ((F.compact_closedBinHits_joint hs hT zX B hS hJ hC).image
  (continuous_fst.prodMk (F.continuous_prefixFlow hs hT))).measurableSet.inter
   (measurableSet_spaceConeDomain _ _ _)
lemma PhaseFlowOn.mem_closedBinEulerian_iff {E B:Field} {T a b c d r:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (z:Phase) (C:ClosedConeBin) (S:Set Phase) (hC:Icc c d⊆Icc 0 T):(r,F.flow z r)∈closedBinEulerian F.flow zX T C S a b c d ↔ r∈closedBinHits F.flow zX C S a b c d z ∧ (r,F.flow z r)∈spaceConeDomain F.flow zX T:=by
  constructor
  · rintro ⟨⟨⟨r',z'⟩,hh,he⟩,hd⟩
    have hr:r'=r:=congrArg Prod.fst he
    subst r'
    have heq:F.flow z' r=F.flow z r:=by
      have h:=congrArg Prod.snd he
      simpa only [prefixFlow,prefixClamp_eq (hC hh.2.1)] using h
    have hz:z'=z:=(F.bijective r (hC hh.2.1)).1 heq
    subst z'
    exact ⟨hh,hd⟩
  · rintro ⟨hh,hd⟩
    refine ⟨⟨(r,z),hh,?_⟩,hd⟩
    simp only [prefixFlow,prefixClamp_eq (hC hh.2.1)]
lemma PhaseFlowOn.closedBinEulerian_occupation_le {s:Solution} {T a b c d:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b⊆Icc 0 T) (hC:Icc c d⊆Icc 0 T):coneOccupation F.flow zX T s.f (closedBinEulerian F.flow zX T B S a b c d) ≤ labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b c d):=by
 rw [F.cone_occupation_identity hT zX hs.f_smooth hs.vlasov
  (F.measurable_closedBinEulerian hs hT zX B hS hJ hC) inter_subset_right]
 unfold labelOccupation
 apply lintegral_mono
 intro z
 apply mul_le_mul' le_rfl
 apply measure_mono
 intro r hr
 exact ((F.mem_closedBinEulerian_iff zX z B S hC).mp hr.2).1
lemma PhaseFlowOn.closedBinEulerian_properties {E B:Field} {T a b c d:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (C:ClosedConeBin) (S:Set Phase) (hC:Icc c d ⊆ Icc 0 T):∀ p ∈ closedBinEulerian F.flow zX T C S a b c d,p.1 ∈ Icc c d ∧ C.qmin ≤ q p.2.2 ∧ ∃ z,p.2=F.flow z p.1 ∧ ∃ t∈Icc a b,InClosedConeBin F.flow zX C t p.1 z:=by
 rintro p ⟨⟨⟨r,z⟩,⟨_,hr,t,ht,hbin⟩,he⟩,_⟩
 dsimp only at he
 have heq:(r,F.flow z r)=p:=by
  simpa only [prefixFlow,prefixClamp_eq (hC hr)] using he
 clear he
 subst p
 exact ⟨hr,hbin.2.2.1.1,z,rfl,t,ht,hbin⟩
lemma lintegral_add_left_Ioo (s T:ℝ) (f:ℝ → ℝ≥0∞):(∫⁻ r in Ioo (0:ℝ) (T-s),f (s+r))=∫⁻ t in Ioo s T,f t:=by
  rw [← lintegral_indicator measurableSet_Ioo,← lintegral_indicator measurableSet_Ioo]
  calc
    _ = ∫⁻ r:ℝ,(Ioo s T).indicator f (s+r):=by
      apply lintegral_congr
      intro r
      have he:r∈Ioo 0 (T-s) ↔ s+r∈Ioo s T:=by
        simp only [mem_Ioo]
        constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
      by_cases hr:r∈Ioo 0 (T-s)
      · rw [indicator_of_mem hr,indicator_of_mem (he.mp hr)]
      · rw [indicator_of_notMem hr,indicator_of_notMem (mt he.mpr hr)]
    _ = _:=lintegral_add_left_eq_self _ _
lemma lintegral_retarded_triangle (T:ℝ) {f:ℝ × ℝ → ℝ≥0∞} (hf:Measurable f):(∫⁻ s in Ioo (0:ℝ) T,∫⁻ r in Ioo (0:ℝ) (T-s),f (s+r,s))=∫⁻ t in Ioo (0:ℝ) T,∫⁻ s in Ioo (0:ℝ) t,f (t,s):=by
  let H:Set (ℝ × ℝ):={p | 0<p.1 ∧ p.1<p.2 ∧ p.2<T}
  let g:ℝ × ℝ → ℝ≥0∞:=H.indicator (fun p=>f (p.2,p.1))
  have hH:MeasurableSet H :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_const))
  have hg:Measurable g:=(hf.comp (measurable_snd.prodMk measurable_fst)).indicator hH
  calc
    _ = ∫⁻ s:ℝ,∫⁻ t:ℝ,g (s,t):=by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro s
      by_cases hs:s∈Ioo 0 T
      · rw [indicator_of_mem hs,lintegral_add_left_Ioo s T (fun t=>f (t,s)),← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro t
        have he:(s,t)∈H ↔ t∈Ioo s T:=by simp only [H,mem_ofPred_eq,mem_Ioo,hs.1,true_and]
        by_cases ht:t∈Ioo s T
        · simp only [g,indicator_of_mem ht,indicator_of_mem (he.mpr ht)]
        · simp only [g,indicator_of_notMem ht,indicator_of_notMem (mt he.mp ht)]
      · rw [indicator_of_notMem hs]
        symm
        apply lintegral_eq_zero_of_ae_eq_zero
        apply ae_of_all
        intro t
        exact indicator_of_notMem (fun hh=>hs ⟨hh.1,hh.2.1.trans hh.2.2⟩) _
    _ = ∫⁻ t:ℝ,∫⁻ s:ℝ,g (s,t):=lintegral_lintegral_swap hg.aemeasurable
    _ = _:=by
      rw [← lintegral_indicator measurableSet_Ioo]
      apply lintegral_congr
      intro t
      by_cases ht:t∈Ioo 0 T
      · rw [indicator_of_mem ht,← lintegral_indicator measurableSet_Ioo]
        apply lintegral_congr
        intro s
        have he:(s,t)∈H ↔ s∈Ioo 0 t:=by simp only [H,mem_ofPred_eq,mem_Ioo,ht.2,and_true]
        by_cases hs:s∈Ioo 0 t
        · simp only [g,indicator_of_mem hs,indicator_of_mem (he.mpr hs)]
        · simp only [g,indicator_of_notMem hs,indicator_of_notMem (mt he.mp hs)]
      · rw [indicator_of_notMem ht]
        apply lintegral_eq_zero_of_ae_eq_zero
        apply ae_of_all
        intro s
        exact indicator_of_notMem (fun hh=>ht ⟨hh.1.trans hh.2.1,hh.2.2⟩) _
lemma lintegral_retarded_triangle_parameter {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SFinite μ] (T:ℝ) {f:ℝ × ℝ × Ω → ℝ≥0∞} (hf:Measurable f):(∫⁻ s in Ioo (0:ℝ) T,∫⁻ n:Ω,∫⁻ r in Ioo (0:ℝ) (T-s),f (s+r,s,n) ∂volume ∂μ)=∫⁻ t in Ioo (0:ℝ) T,∫⁻ s in Ioo (0:ℝ) t,∫⁻ n:Ω,f (t,s,n) ∂μ:=by
  have hm:Measurable (fun p:(ℝ × ℝ) × Ω=>f (p.1.1,p.1.2,p.2)) :=
    hf.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  calc
    _ = ∫⁻ s in Ioo (0:ℝ) T,∫⁻ r in Ioo (0:ℝ) (T-s),∫⁻ n:Ω,f (s+r,s,n) ∂μ:=by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro s _
      have hg:Measurable (fun p:Ω × ℝ=>f (s+p.2,s,p.1)) :=
        hf.comp ((measurable_const.add measurable_snd).prodMk
          (measurable_const.prodMk measurable_fst))
      exact lintegral_lintegral_swap hg.aemeasurable
    _ = _:=lintegral_retarded_triangle T hm.lintegral_prod_right'
lemma physicalBin_integral_eq_triangle {V:ℝ → Vec} (hV:Measurable V) (C:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) {T:ℝ} (hJT:J⊆Icc 0 T) {g:ConeCoordinate → ℝ≥0∞} (hg:Measurable g):(∫⁻ z,g z ∂physicalBinMeasure V C J)=∫⁻ t in Ioo (0:ℝ) T,∫⁻ r in Ioo (0:ℝ) t,∫⁻ n:Sphere,(physicalBinBase V C J).indicator g (t,r,n) ∂sphereMeasure:=by
  have hbase:=measurableSet_physicalBinBase hV C hJ
  unfold physicalBinMeasure
  rw [← lintegral_indicator hbase,lintegral_prod _ (hg.indicator hbase).aemeasurable]
  simp_rw [restrict_Ioo_eq_restrict_Icc]
  rw [← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro t
  have hm:Measurable (fun p:ℝ × Sphere=>(physicalBinBase V C J).indicator g (t,p)) :=
    (hg.indicator hbase).comp (measurable_const.prodMk measurable_id)
  by_cases ht:t∈Icc 0 T
  · rw [indicator_of_mem ht,lintegral_prod _ hm.aemeasurable,← lintegral_indicator measurableSet_Icc]
    apply lintegral_congr
    intro r
    by_cases hr:r∈Icc 0 t
    · rw [indicator_of_mem hr]
    · rw [indicator_of_notMem hr]
      apply lintegral_eq_zero_of_ae_eq_zero
      apply ae_of_all
      intro n
      exact indicator_of_notMem (fun hz=>hr hz.2.1) _
  · rw [indicator_of_notMem ht]
    apply lintegral_eq_zero_of_ae_eq_zero
    apply ae_of_all
    intro p
    exact indicator_of_notMem (fun hz=>ht (hJT hz.1)) _
def coneEulerianIntegrand (s:Solution) (T:ℝ) (X V:ℝ → Vec) (H:Set (ℝ × Phase)) (z:ConeCoordinate):ℝ≥0∞ :=
 ENNReal.ofReal ((z.1-z.2.1)^2*(1-dot z.2.2.1 (velocity (V z.1)))) *
  ∫⁻ v:Vec,H.indicator (fun p=>ENNReal.ofReal (prefixParticle s T p))
   (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))
lemma measurable_coneEulerianIntegrand {s:Solution} {T:ℝ} (hs:EnergyPrefix s T) (hT:0≤T) {X V:ℝ → Vec} (hX:Measurable X) (hV:Measurable V) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):Measurable (coneEulerianIntegrand s T X V H):=by
 have hn:Measurable (fun z:ConeCoordinate=>z.2.2.1) :=
  measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
 have hW:Measurable (fun z:ConeCoordinate =>
   ENNReal.ofReal ((z.1-z.2.1)^2*(1-dot z.2.2.1 (velocity (V z.1))))) :=
  (((measurable_fst.sub (measurable_fst.comp measurable_snd)).pow_const 2).mul
   (measurable_const.sub (continuous_dot.measurable.comp
    (hn.prodMk ((contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst)))))).ennreal_ofReal
 have hk:Measurable (fun p:ConeCoordinate × Vec =>
   H.indicator (fun p=>ENNReal.ofReal (prefixParticle s T p))
    (p.1.2.1,(X p.1.1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2))):=by
  apply ((hs.continuous_prefixParticle hT).measurable.ennreal_ofReal.indicator hH).comp
  exact (measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk
   (((hX.comp (measurable_fst.comp measurable_fst)).sub
    (((measurable_fst.comp measurable_fst).sub
     (measurable_fst.comp (measurable_snd.comp measurable_fst))).smul (hn.comp measurable_fst))).prodMk measurable_snd)
 exact hW.mul hk.lintegral_prod_right'
lemma PhaseFlowOn.cone_occupation_eq_receiver_coordinates {s:Solution} {T:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) {H:Set (ℝ × Phase)} (hH:MeasurableSet H):coneOccupation F.flow zX T s.f H=∫⁻ t in Ioo (0:ℝ) T,∫⁻ r in Ioo (0:ℝ) t,∫⁻ n:Sphere,coneEulerianIntegrand s T (fun t=>(prefixCurve T zX t).1) (fun t=>(prefixCurve T zX t).2) H (t,r,n) ∂sphereMeasure:=by
  have hα:Continuous (fun t=>prefixCurve T zX t) :=
    (zX.continuous_prefixCurve hT)
  have hg:=measurable_coneEulerianIntegrand hs hT hα.fst.measurable hα.snd.measurable hH
  rw [← lintegral_retarded_triangle_parameter sphereMeasure T hg]
  unfold coneOccupation
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro r hr
  apply lintegral_congr
  intro n
  apply setLIntegral_congr_fun measurableSet_Ioo
  intro R hR
  have ht:r+R∈Icc 0 T:=⟨by linarith [hr.1,hR.1],by linarith [hR.2]⟩
  simp only [coneEulerianIntegrand,prefixCurve,prefixClamp_eq ht,add_sub_cancel_left]
  congr 1
  apply lintegral_congr
  intro v
  by_cases hp:(r,((zX (r+R)).1-R • n.1,v))∈H
  · rw [indicator_of_mem hp,indicator_of_mem hp,prefixParticle,prefixClamp_eq (Ioo_subset_Icc_self hr)]
  · rw [indicator_of_notMem hp,indicator_of_notMem hp]
lemma PhaseFlowOn.physical_bin_point_mem {E B:Field} {T a b c d t r:ℝ} (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (C:ClosedConeBin) (S:Set Phase) (n:Sphere) (v:Vec) (hJ:Icc a b⊆Icc 0 T) (hC:Icc c d⊆Icc 0 T) (hr:r∈Ioo 0 T) (hrC:r∈Icc c d) (hrt:r<t) (htT:t<T) (hb:(t,r,n)∈physicalBinBase (fun t=>(zX t).2) C (Icc a b)) (hv:v∈coneBinMomentumSet C n.1 (velocity (zX t).2)) (hz:inversePhase F.flow (r,((zX t).1-(t-r) • n.1,v))∈S):(r,((zX t).1-(t-r) • n.1,v))∈closedBinEulerian F.flow zX T C S a b c d:=by
 let z:=inversePhase F.flow (r,((zX t).1-(t-r) • n.1,v))
 have hflow:F.flow z r=((zX t).1-(t-r) • n.1,v) :=
  F.flow_inversePhase (Ioo_subset_Icc_self hr) _
 have hR:0<t-r:=sub_pos.mpr hrt
 have hΔ:(zX t).1-(F.flow z r).1=(t-r) • n.1:=by
  rw [hflow]
  dsimp only
  abel
 have hnorm:t-r=‖(zX t).1-(F.flow z r).1‖:=by
  rw [hΔ,norm_smul,Real.norm_eq_abs,abs_of_pos hR,sphere_norm,mul_one]
 have hn:(t-r)⁻¹ • ((zX t).1-(F.flow z r).1)=n.1:=by
  rw [hΔ,smul_smul,inv_mul_cancel₀ hR.ne',one_smul]
 have hbin:InClosedConeBin F.flow zX C t r z:=by
  apply (inClosedConeBin_iff hR).mpr
  rw [hn,hflow]
  refine ⟨?_,hb.2.2.1,hv.1,hb.2.2.2.1,hv.2.1,hb.2.2.2.2,hv.2.2⟩
  simpa only [hflow] using hnorm
 have hh:r∈closedBinHits F.flow zX C S a b c d z:=⟨hz,hrC,t,hb.1,hbin⟩
 have ha:=F.physical_hit_arrival zX ((F.flow z r).1) hr (hJ hb.1) hrt hnorm htT
 have hd:(r,F.flow z r)∈spaceConeDomain F.flow zX T:=by
  refine ⟨hr,?_⟩
  rw [mem_ball,dist_eq_norm']
  linarith [ha.1.2.1]
 have he:=(F.mem_closedBinEulerian_iff zX z C S hC).mpr ⟨hh,hd⟩
 simpa only [hflow] using he
lemma PhaseFlowOn.physicalBinDensity_le_Eulerian {s:Solution} {T a b c d t r:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) (C:ClosedConeBin) {S:Set Phase} (hS:tsupport (fun z=>s.f (0,z))⊆S) (n:Sphere) (hJ:Icc a b⊆Icc 0 T) (hC:Icc c d⊆Icc 0 T) (hr:r∈Ioo 0 T) (hrC:r∈Icc c d) (hrt:r<t) (htT:t<T) (hb:(t,r,n)∈physicalBinBase (fun t=>(zX t).2) C (Icc a b)):physicalBinDensity s (fun t=>(zX t).1) (fun t=>(zX t).2) C t r n ≤ ∫⁻ v:Vec,(closedBinEulerian F.flow zX T C S a b c d).indicator (fun p=>ENNReal.ofReal (s.f p)) (r,((zX t).1-(t-r) • n.1,v)):=by
  unfold physicalBinDensity
  rw [← lintegral_indicator (measurableSet_coneBinMomentumSet C _ _)]
  apply lintegral_mono
  intro v
  dsimp only
  by_cases hv:v∈coneBinMomentumSet C n.1 (velocity (zX t).2)
  · rw [indicator_of_mem hv]
    by_cases hf:s.f (r,((zX t).1-(t-r) • n.1,v))=0
    · rw [hf,ENNReal.ofReal_zero]
      exact bot_le
    · have hf0:s.f (0,inversePhase F.flow (r,((zX t).1-(t-r) • n.1,v)))≠0:=by
        rwa [← F.transport_inverse hs.f_smooth hs.vlasov (Ioo_subset_Icc_self hr)]
      have hz:=hS (subset_tsupport _ hf0)
      rw [indicator_of_mem (F.physical_bin_point_mem zX C S n v hJ hC hr hrC hrt htT hb hv hz)]
  · rw [indicator_of_notMem hv]
    exact bot_le
def forceTransportKernel (r:ℝ) (n a v:Vec):Vec :=
 (r^2*(q v)^2*(1-dot n (velocity v))^2)⁻¹ • receiverQ a n (n-velocity v)
def forceSourceKernel (r:ℝ) (n a v b:Vec):Vec :=
  (r*(1-dot n (velocity v))^2)⁻¹ • receiverQ a n (sourceNumerator n (velocity v) b)
lemma physical_force_kernel (r:ℝ) (n a v b:Vec) (hr:r≠0) (hn : ‖n‖=1):(1-dot n (velocity v)) • receiverQ a n (physicalElectricKernel r n (velocity v) b) =
      forceTransportKernel r n a v+forceSourceKernel r n a v b:=by
  have hd:=(cone_denom_pos v n hn).ne'
  have hq:=(q_pos v).ne'
  have h1:(1-dot n (velocity v))*((1-dot (velocity v) (velocity v))/(r^2*(1-dot n (velocity v))^3)) =
      (r^2*(q v)^2*(1-dot n (velocity v))^2)⁻¹:=by
    rw [velocity_self]
    field_simp
    ring
  have h2:(1-dot n (velocity v))*(r*(1-dot n (velocity v))^3)⁻¹ =
      (r*(1-dot n (velocity v))^2)⁻¹:=by
    field_simp
  simp only [physicalElectricKernel,receiverQ_add,receiverQ_smul,smul_add,smul_smul,h1,h2,
    forceTransportKernel,forceSourceKernel,sourceNumerator]
lemma transverse_forceSourceKernel_bound (r:ℝ) (n w v E B:Vec) (hr:0<r) (hn : ‖n‖=1) :
    ‖transverseProjection w (forceSourceKernel r n (velocity w) v
      (fderiv ℝ velocity v (E+cross (velocity v) B)))‖ ≤
      (15*(1-dot n (velocity w)))/(r*q v*(1-dot n (velocity v)))*
        (goodField E B n+(1-dot n (velocity v))*‖B‖):=by
  have hd:=cone_denom_pos v n hn
  have hq:=q_pos v
  unfold forceSourceKernel
  rw [show transverseProjection w (_ • _) = _ • transverseProjection w _ from
    velocityProjection_smul _ _ _,norm_smul,Real.norm_of_nonneg (by positivity)]
  apply (mul_le_mul_of_nonneg_left (transverse_receiverQ_source_bound w v E B n hn)
    (by positivity)).trans_eq
  field_simp
lemma dyadicFactor_curve_log_bound {C:ℝ}
    (hC:∀ n:ℕ,∀ x:ℝ,|x*deriv (dyadicFactor n) x|≤ C)
    {g:ℝ → ℝ} {t:ℝ} (hg:DifferentiableAt ℝ g t) (hx:0<g t) (n:ℕ) :
    |deriv (fun r=>dyadicFactor n (g r)) t|≤ C*|deriv g t/g t|:=by
  change |deriv (dyadicFactor n ∘ g) t| ≤ _
  rw [deriv_comp t ((contDiff_dyadicFactor n).differentiable (by simp) (g t)) hg]
  calc
    _ = |(g t*deriv (dyadicFactor n) (g t))*(deriv g t/g t)|:=by
      congr 1
      field_simp [hx.ne']
    _ = |g t*deriv (dyadicFactor n) (g t)| * |deriv g t/g t|:=abs_mul _ _
    _ ≤ _:=mul_le_mul_of_nonneg_right (hC n (g t)) (abs_nonneg _)
lemma dyadicMultiFactor_curve_zero_derivative {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {t:ℝ} (n : ι→ℕ)
    (hz:dyadicMultiFactor n (fun i=>g i t)=0):deriv (fun r=>dyadicMultiFactor n (fun i=>g i r)) t=0:=by
  apply IsLocalMin.deriv_eq_zero
  exact Filter.Eventually.of_forall (fun r=>by
    dsimp only
    rw [hz]
    exact dyadicMultiFactor_nonneg _ _)
lemma dyadicMultiFactor_curve_log_bound {C:ℝ}
    (hC:∀ n:ℕ,∀ x:ℝ,|x*deriv (dyadicFactor n) x|≤ C)
    {ι : Type*} [Fintype ι] {g : ι → ℝ → ℝ} {t:ℝ}
    (hg:∀ i,DifferentiableAt ℝ (g i) t) (hx:∀ i,0<g i t) (n : ι→ℕ) :
    |deriv (fun r=>dyadicMultiFactor n (fun i=>g i r)) t| ≤
      C * ∑ i,|deriv (g i) t/g i t|:=by
  classical
  have hd (i : ι):DifferentiableAt ℝ (fun r=>dyadicFactor (n i) (g i r)) t :=
    ((contDiff_dyadicFactor (n i)).differentiable (by simp) (g i t)).comp t (hg i)
  unfold dyadicMultiFactor
  dsimp only
  rw [deriv_fun_finsetProd (u:=Finset.univ) (fun i _=>hd i)]
  simp only [smul_eq_mul]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hp0:0≤∏ j∈Finset.univ.erase i,dyadicFactor (n j) (g j t) :=
    Finset.prod_nonneg (fun j _=>dyadicFactor_nonneg _ _)
  have hp1:(∏ j∈Finset.univ.erase i,dyadicFactor (n j) (g j t))≤1 :=
    Finset.prod_le_one (fun j _=>dyadicFactor_nonneg _ _) (fun j _=>dyadicFactor_le_one _ _)
  rw [abs_mul,abs_of_nonneg hp0]
  exact (mul_le_of_le_one_left (abs_nonneg _) hp1).trans
    (dyadicFactor_curve_log_bound hC (hg i) (hx i) (n i))
def momentumDirection (v:Vec):Vec:=‖v‖⁻¹ • v
lemma hasDerivAt_momentumDirection {V:ℝ → Vec} {K:Vec} {t:ℝ}
    (hV:HasDerivAt V K t) (hv:V t ≠ 0):HasDerivAt (momentumDirection ∘ V)
      (‖V t‖⁻¹ • transverseProjection (V t) K) t:=by
  have hn:=hasDerivAt_norm_nonzero hV hv
  have hh:=(hn.inv (norm_ne_zero_iff.mpr hv)).smul hV
  convert hh using 1 <;> try rfl
  ext i
  simp only [Pi.inv_apply,transverseProjection,velocityProjection,dot_smul_left,
      PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
  field_simp
  ring
def angularMultiplier (w:ℝ) (v h:Vec):Vec :=
  (w/‖v‖) • transverseProjection v h
lemma hasDerivAt_angularMultiplier {V:ℝ → Vec} {K:Vec} {t:ℝ}
    (hV:HasDerivAt V K t) (hv:V t ≠ 0) (w:ℝ) (h:Vec):HasDerivAt (fun r=>angularMultiplier w (V r) h)
      ((-w/‖V t‖^2) •
        (dot (momentumDirection (V t)) K • transverseProjection (V t) h +
         dot (momentumDirection (V t)) h • transverseProjection (V t) K +
         dot (transverseProjection (V t) K) h • momentumDirection (V t))) t:=by
  have hn:=hasDerivAt_norm_nonzero hV hv
  have hξ:=hasDerivAt_momentumDirection hV hv
  have hP:=(hasDerivAt_const t h).sub
    ((hasDerivAt_dot hξ (hasDerivAt_const t h)).smul hξ)
  have hh:=((hasDerivAt_const t w).div hn (norm_ne_zero_iff.mpr hv)).smul hP
  convert hh using 1 <;> try rfl
  ext i
  simp only [Pi.div_apply,Pi.sub_apply,Pi.smul_apply',momentumDirection,transverseProjection,velocityProjection,dot_smul_left,
      dot_sub_left,dot_zero_right_rvm,Function.comp_apply,zero_add,zero_sub,
      PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,PiLp.neg_apply,smul_eq_mul,
      zero_mul]
  field_simp
  ring
lemma dyadicBand_multi_card_le {ι : Type*} [Fintype ι] (S:Finset (ι→ℕ)) {x : ι→ℝ}
    (hS:∀ n∈S,∀ i,DyadicBand (n i) (x i)):S.card≤5^Fintype.card ι:=by
  classical
  let A : ι→Finset ℕ:=fun i=>S.image (fun n=>n i)
  have hA:∀ i,(A i).card≤5:=by
    intro i
    apply dyadicBand_card_le
    intro n hn
    obtain ⟨m,hm,rfl⟩:=Finset.mem_image.mp hn
    exact hS m hm i
  calc
    S.card ≤ (Fintype.piFinset A).card:=Finset.card_le_card (by
      intro n hn
      exact Fintype.mem_piFinset.mpr (fun i=>Finset.mem_image.mpr ⟨n,hn,rfl⟩))
    _ = ∏ i,(A i).card:=Fintype.card_piFinset A
    _ ≤ ∏ _i : ι,5:=Finset.prod_le_prod' (fun i _=>hA i)
    _ = _:=by simp
lemma selectedDyadicCutoff_uniform_log_bound {C:ℝ}
    (hC0:0≤ C) (hC:∀ n:ℕ,∀ x:ℝ,|x*deriv (dyadicFactor n) x|≤ C)
    {ι : Type*} [Fintype ι] {g : ι→ℝ→ℝ} {t:ℝ}
    (hg:∀ i,DifferentiableAt ℝ (g i) t) (hp:∀ i,0<g i t) (S:Set (ι→ℕ)) :
    |deriv (fun r=>selectedDyadicCutoff S (fun i=>g i r)) t| ≤
      (5:ℝ)^Fintype.card ι*C*∑ i,|deriv (g i) t/g i t|:=by
  classical
  obtain ⟨N,_hN,he⟩:=selectedDyadicCutoff_curve_eventually (fun i=>(hg i).continuousAt) hp S
  rw [he.deriv_eq,deriv_fun_sum (fun n _=>differentiableAt_dyadicMultiFactor_curve hg n)]
  let A:=(selectedDyadicBox N S).filter (fun n=>∀ i,DyadicBand (n i) (g i t))
  have hac:A.card≤5^Fintype.card ι:=dyadicBand_multi_card_le A
    (fun n hn=>(Finset.mem_filter.mp hn).2)
  have hz (n : ι→ℕ) (hnb : ¬∀ i,DyadicBand (n i) (g i t)):deriv (fun r=>dyadicMultiFactor n (fun i=>g i r)) t=0:=by
    apply dyadicMultiFactor_curve_zero_derivative
    by_contra h
    exact hnb (dyadicMultiFactor_positive_bands
      (lt_of_le_of_ne (dyadicMultiFactor_nonneg _ _) (Ne.symm h)))
  have heq:(∑ n∈selectedDyadicBox N S,deriv (fun r=>dyadicMultiFactor n (fun i=>g i r)) t)=
      ∑ n∈A,deriv (fun r=>dyadicMultiFactor n (fun i=>g i r)) t:=by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hna
    exact hz n (by simpa only [A,Finset.mem_filter,hn,true_and] using hna)
  rw [heq]
  calc
    _ ≤ ∑ n∈A,|deriv (fun r=>dyadicMultiFactor n (fun i=>g i r)) t|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n∈A,C*∑ i,|deriv (g i) t/g i t| :=
      Finset.sum_le_sum (fun n _=>dyadicMultiFactor_curve_log_bound hC hg hp n)
    _ = (A.card:ℝ)*(C*∑ i,|deriv (g i) t/g i t|):=by simp
    _ ≤ (5:ℝ)^Fintype.card ι*(C*∑ i,|deriv (g i) t/g i t|):=by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast hac
    _ = _:=by ring
lemma selectedDyadicCutoff_mem_unit {ι : Type*} [Fintype ι] {x : ι→ℝ}
    (hp:∀ i,0<x i) (h1:∀ i,x i≤1) (S:Set (ι→ℕ)):selectedDyadicCutoff S x∈Icc (0:ℝ) 1:=by
  classical
  obtain ⟨N,hN,he⟩:=selectedDyadicCutoff_curve_eventually
    (t:=0) (g:=fun i (_r:ℝ)=>x i) (fun _=>continuousAt_const) hp S
  have hh:=he.eq_of_nhds
  change selectedDyadicCutoff S x = ∑ n∈selectedDyadicBox N S,dyadicMultiFactor n x at hh
  rw [hh]
  refine ⟨Finset.sum_nonneg (fun n _=>dyadicMultiFactor_nonneg n x),?_⟩
  calc
    _ ≤ ∑ n∈dyadicBox ι N,dyadicMultiFactor n x:=Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun n _ _=>dyadicMultiFactor_nonneg n x)
    _ = 1:=sum_dyadicMultiFactor_eq_one N x h1 hN
def sourceRepresentative (n:ℕ):ℝ:=64*(2:ℝ)^n
def cappedRepresentative (n:ℕ):ℝ:=(2:ℝ)⁻¹^n
lemma dyadicBand_capped_range {n:ℕ} {x:ℝ} (h:DyadicBand n x):cappedRepresentative n/2≤x ∧ x≤2*cappedRepresentative n:=by
  have hp:0<(2:ℝ)^n:=by positivity
  have he:cappedRepresentative n=((2:ℝ)^n)⁻¹:=by simp [cappedRepresentative,inv_pow]
  rw [he]
  constructor
  · rw [inv_eq_one_div,div_div]
    exact (div_le_iff₀ (mul_pos hp (by norm_num))).mpr (by nlinarith [h.1])
  · rw [inv_eq_one_div,mul_one_div]
    exact (le_div_iff₀ hp).mpr (by nlinarith [h.2])
lemma dyadicBand_source_range {n:ℕ} {v:Vec} (h:DyadicBand n (1/q v)):sourceRepresentative n/128≤q v ∧ q v≤ sourceRepresentative n/32:=by
 have hlo:=h.1
 have hhi:=h.2
 rw [mul_one_div] at hlo hhi
 have ha:=(le_div_iff₀ (q_pos v)).mp hlo
 have hb:=(div_le_iff₀ (q_pos v)).mp hhi
 dsimp [sourceRepresentative]
 constructor <;> linarith
lemma dyadicBand_angular_range {n:ℕ} {d:ℝ} (hd:0≤d) (h:DyadicBand n (Real.sqrt (d/2))):(cappedRepresentative n)^2/2≤d ∧ d≤8*(cappedRepresentative n)^2:=by
 have hh:=dyadicBand_capped_range h
 have hp:0<cappedRepresentative n:=by dsimp [cappedRepresentative]; positivity
 have hs:=Real.sq_sqrt (by positivity:0≤d/2)
 have hn:=Real.sqrt_nonneg (d/2)
 have hlo:=mul_self_le_mul_self (by positivity:0≤cappedRepresentative n/2) hh.1
 have hhi:=mul_self_le_mul_self hn hh.2
 constructor <;> nlinarith
lemma dyadicBand_radius_range {n:ℕ} {T r:ℝ} (h:DyadicBand n (r/max 1 T)):max 1 T*cappedRepresentative n/2≤r ∧ r≤2*max 1 T*cappedRepresentative n:=by
 have hm:0 < max (1:ℝ) T:=lt_of_lt_of_le (by norm_num) (le_max_left _ _)
 have hh:=dyadicBand_capped_range h
 have ha:=(le_div_iff₀ hm).mp hh.1
 have hb:=(div_le_iff₀ hm).mp hh.2
 constructor <;> nlinarith
def transverseCLM (v:Vec):Vec→L[ℝ]Vec :=
  ContinuousLinearMap.id ℝ Vec -
    ((InnerProductSpace.toDual ℝ Vec) (momentumDirection v)).smulRight (momentumDirection v)
lemma transverseCLM_apply (v h:Vec):transverseCLM v h=transverseProjection v h:=by
  simp only [transverseCLM,sub_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,InnerProductSpace.toDual_apply_apply,← dot_eq_inner]
  rfl
def angularMultiplierCLM (w:ℝ) (v:Vec):Vec→L[ℝ]Vec:=(w/‖v‖) • transverseCLM v
lemma angularMultiplierCLM_apply (w:ℝ) (v h:Vec):angularMultiplierCLM w v h=angularMultiplier w v h:=by
  simp only [angularMultiplierCLM,smul_apply,transverseCLM_apply,angularMultiplier]
lemma contDiffAt_transverseCLM {v:Vec} (hv:v≠0) {k:ℕ∞ω}
    (hk:k≤((⊤ : ℕ∞):ℕ∞ω)):ContDiffAt ℝ k transverseCLM v:=by
  have hξ : ContDiffAt ℝ k momentumDirection v :=
    ((contDiffAt_id.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul contDiffAt_id
  exact contDiffAt_const.sub (((InnerProductSpace.toDual ℝ Vec).contDiff.of_le hk).contDiffAt.comp v hξ |>.smulRight hξ)
lemma contDiffAt_angularMultiplierCLM (w:ℝ) {v:Vec} (hv:v≠0) {k:ℕ∞ω}
    (hk:k≤((⊤ : ℕ∞):ℕ∞ω)):ContDiffAt ℝ k (angularMultiplierCLM w) v:=by
  exact (contDiffAt_const.div (contDiffAt_id.norm ℝ hv) (norm_ne_zero_iff.mpr hv)).smul
    (contDiffAt_transverseCLM hv hk)
def angularDerivativeCLM (w:ℝ) (v K:Vec):Vec→L[ℝ] Vec :=
  (-w/‖v‖^2) •
    (dot (momentumDirection v) K • transverseCLM v +
     ((InnerProductSpace.toDual ℝ Vec) (momentumDirection v)).smulRight (transverseProjection v K) +
     ((InnerProductSpace.toDual ℝ Vec) (transverseProjection v K)).smulRight (momentumDirection v))
lemma angularDerivativeCLM_apply (w:ℝ) (v K h:Vec):angularDerivativeCLM w v K h = (-w/‖v‖^2) •
      (dot (momentumDirection v) K • transverseProjection v h +
       dot (momentumDirection v) h • transverseProjection v K +
       dot (transverseProjection v K) h • momentumDirection v):=by
  simp only [angularDerivativeCLM,smul_apply,add_apply,
    transverseCLM_apply,ContinuousLinearMap.smulRight_apply,InnerProductSpace.toDual_apply_apply,← dot_eq_inner]
lemma hasDerivAt_angularMultiplierCLM {V:ℝ→Vec} {K:Vec} {t:ℝ}
    (hV:HasDerivAt V K t) (hv:V t≠0) (w:ℝ):HasDerivAt (fun r=>angularMultiplierCLM w (V r)) (angularDerivativeCLM w (V t) K) t:=by
  have hd:=((contDiffAt_angularMultiplierCLM w hv (k:=1) (by simp)).differentiableAt one_ne_zero).comp t hV.differentiableAt
  have he:deriv (fun r=>angularMultiplierCLM w (V r)) t=angularDerivativeCLM w (V t) K:=by
    apply ContinuousLinearMap.ext
    intro h
    have hh:=hd.hasDerivAt.clm_apply (hasDerivAt_const t h)
    simp only [ContinuousLinearMap.map_zero,add_zero,Function.comp_apply,angularMultiplierCLM_apply] at hh
    exact hh.unique (by simpa only [angularDerivativeCLM_apply] using hasDerivAt_angularMultiplier hV hv w h)
  rw [←he]
  exact hd.hasDerivAt
lemma physicalBinBase_prefix {T:ℝ} (zX:ℝ → Phase) (C:ClosedConeBin) {J:Set ℝ} (hJ:J⊆Icc 0 T):physicalBinBase (fun t=>(prefixCurve T zX t).2) C J=physicalBinBase (fun t=>(zX t).2) C J:=by
  ext z
  by_cases hz:z.1∈J
  · simp only [physicalBinBase,mem_ofPred_eq,prefixCurve,prefixClamp_eq (hJ hz)]
  · simp only [physicalBinBase,mem_ofPred_eq,hz,false_and]
lemma PhaseFlowOn.physicalBin_weighted_occupation {s:Solution} {T a b:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (C:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hS0:tsupport (fun z=>s.f (0,z))⊆S) (hJ:Icc a b⊆Icc 0 T) (hR:0≤C.rmin) (hD:0≤C.Dmin):ENNReal.ofReal (C.rmin^2*C.Dmin)*(∫⁻ z:ConeCoordinate,physicalBinDensity s (fun t=>(zX t).1) (fun t=>(zX t).2) C z.1 z.2.1 z.2.2 ∂physicalBinMeasure (fun t=>(zX t).2) C (Icc a b)) ≤ coneOccupation F.flow zX T s.f (closedBinEulerian F.flow zX T C S a b (max 0 (a-C.rmax)) (min T (b-C.rmin))):=by
  let c:=max 0 (a-C.rmax)
  let d:=min T (b-C.rmin)
  let H:=closedBinEulerian F.flow zX T C S a b c d
  let X:ℝ → Vec:=fun t=>(prefixCurve T zX t).1
  let V:ℝ → Vec:=fun t=>(prefixCurve T zX t).2
  let g:ConeCoordinate → ℝ≥0∞:=fun z =>
    physicalBinDensity {s with f:=prefixParticle s T} X V C z.1 z.2.1 z.2.2
  have hC:Icc c d⊆Icc 0 T:=fun _ hr =>
    ⟨(le_max_left _ _).trans hr.1,hr.2.trans (min_le_left _ _)⟩
  have hH:MeasurableSet H:=F.measurable_closedBinEulerian hs hT zX C hS hJ hC
  have hα:Continuous (fun t=>prefixCurve T zX t) :=
    (zX.continuous_prefixCurve hT)
  have hX:Measurable X:=hα.fst.measurable
  have hV:Measurable V:=hα.snd.measurable
  have hg:Measurable g:=measurable_coneBinDensity
    (hs.continuous_prefixParticle hT).measurable hX hV C
  have hμ:physicalBinMeasure (fun t=>(zX t).2) C (Icc a b) =
      physicalBinMeasure V C (Icc a b):=by
    unfold physicalBinMeasure V
    rw [physicalBinBase_prefix zX C hJ]
  have hgactual (t r:ℝ) (n:Sphere) (ht:t∈Icc 0 T) (hr:r∈Icc 0 T):g (t,r,n)=physicalBinDensity s (fun t=>(zX t).1)
        (fun t=>(zX t).2) C t r n:=by
    simp only [g,physicalBinDensity,X,V,prefixCurve,prefixClamp_eq ht,
      prefixParticle,prefixClamp_eq hr]
  rw [hμ]
  have he:(∫⁻ z:ConeCoordinate,physicalBinDensity s (fun t=>(zX t).1)
        (fun t=>(zX t).2) C z.1 z.2.1 z.2.2 ∂physicalBinMeasure V C (Icc a b)) =
      ∫⁻ z,g z ∂physicalBinMeasure V C (Icc a b):=by
    apply lintegral_congr_ae
    apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc)
    intro z hz
    exact (hgactual z.1 z.2.1 z.2.2 (hJ hz.1)
      ⟨hz.2.1.1,hz.2.1.2.trans (hJ hz.1).2⟩).symm
  rw [he,physicalBin_integral_eq_triangle hV C measurableSet_Icc hJ hg,
    F.cone_occupation_eq_receiver_coordinates hs hT zX hH]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro t ht
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  apply ae_restrict_of_forall_mem measurableSet_Ioo
  intro r hr
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro n
  dsimp only
  have ht':=Ioo_subset_Icc_self ht
  have hr':r∈Ioo 0 T:=⟨hr.1,hr.2.trans ht.2⟩
  by_cases hz:(t,r,n)∈physicalBinBase V C (Icc a b)
  · rw [indicator_of_mem hz,hgactual t r n ht' (Ioo_subset_Icc_self hr')]
    have hz':(t,r,n)∈physicalBinBase (fun t=>(zX t).2) C (Icc a b):=by
      rwa [show V=(fun t=>(prefixCurve T zX t).2) from rfl,
        physicalBinBase_prefix zX C hJ] at hz
    have hrC:r∈Icc c d:=by
      constructor
      · exact max_le hr.1.le (by linarith [hz'.1.1,hz'.2.2.1.2])
      · exact le_min hr'.2.le (by linarith [hz'.1.2,hz'.2.2.1.1])
    have hden:=F.physicalBinDensity_le_Eulerian hs zX C hS0 n hJ hC hr' hrC hr.2 ht.2 hz'
    have hw:C.rmin^2*C.Dmin ≤ (t-r)^2*(1-dot n.1 (velocity (zX t).2)):=by
      exact mul_le_mul (sq_le_sq₀ hR (sub_pos.mpr hr.2).le |>.mpr hz'.2.2.1.1)
        hz'.2.2.2.2.1 hD (sq_nonneg _)
    change _ ≤ coneEulerianIntegrand s T X V H (t,r,n)
    have hprefix:coneEulerianIntegrand s T X V H (t,r,n) =
        ENNReal.ofReal ((t-r)^2*(1-dot n.1 (velocity (zX t).2))) *
          ∫⁻ v:Vec,H.indicator (fun p=>ENNReal.ofReal (s.f p))
            (r,((zX t).1-(t-r) • n.1,v)):=by
      simp only [coneEulerianIntegrand,X,V,prefixCurve,prefixClamp_eq ht']
      congr 1
      apply lintegral_congr
      intro v
      by_cases hp:(r,((zX t).1-(t-r) • n.1,v))∈H
      · simp only [indicator_of_mem hp,prefixParticle,prefixClamp_eq (Ioo_subset_Icc_self hr')]
      · simp only [indicator_of_notMem hp]
    rw [hprefix]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal hw) hden
  · rw [indicator_of_notMem hz,mul_zero]
    exact bot_le
lemma continuousOn_receiverQ {H:Type*} [TopologicalSpace H] {S:Set H}
    {a n h:H → Vec} (ha:ContinuousOn a S) (hn:ContinuousOn n S) (hh:ContinuousOn h S):ContinuousOn (fun p=>receiverQ (a p) (n p) (h p)) S:=by
  exact ((continuousOn_const.sub ((contDiff_dot_pair (k:=1)).continuous.comp_continuousOn
    (hn.prodMk ha))).smul hh).add
      (((contDiff_dot_pair (k:=1)).continuous.comp_continuousOn (ha.prodMk hh)).smul hn)
abbrev ConeKernelState:=(ℝ×ℝ)×(Vec×Phase)
def coneKernelDomain (T:ℝ):Set ConeKernelState :=
  (Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T) ×ˢ (sphere (0:Vec) 1 ×ˢ univ)
def normalisedSignedForce (r:ℝ) (a u n b:Vec):Vec :=
  ((1-dot n u)/(1-dot n a)) • receiverQ a n (normalisedElectricKernel r n u b)
lemma continuousOn_normalisedSignedForce {Q:Type*} [TopologicalSpace Q]
    {r:Q→ℝ} {a u n b:Q→Vec} {S:Set Q}
    (hr:ContinuousOn r S) (ha:ContinuousOn a S) (hu:ContinuousOn u S)
    (hn:ContinuousOn n S) (hb:ContinuousOn b S)
    (hd:∀p∈S,1-dot (n p) (u p)≠0) (hD:∀p∈S,1-dot (n p) (a p)≠0):ContinuousOn (fun p=>normalisedSignedForce (r p) (a p) (u p) (n p) (b p)) S:=by
  have hdot {f g:Q→Vec} (hf:ContinuousOn f S) (hg:ContinuousOn g S):ContinuousOn (fun p=>dot (f p) (g p)) S:=by
    simpa only [dot_eq_inner] using hf.inner hg
  exact ((continuousOn_const.sub (hdot hn hu)).div
    (continuousOn_const.sub (hdot hn ha)) hD).smul
      (continuousOn_receiverQ ha hn (continuousOn_normalisedElectricKernel hr hn hu hb hd))
def sourceAcceleration (s:Solution) (p:ℝ×Phase):Vec :=
  fderiv ℝ velocity p.2.2 (s.E (p.1,p.2.1)+cross (velocity p.2.2) (s.B (p.1,p.2.1)))
lemma EnergyPrefix.continuousOn_sourceAcceleration {s:Solution} {T:ℝ}
    (hs:EnergyPrefix s T):ContinuousOn (sourceAcceleration s) (Icc 0 T ×ˢ (univ:Set Phase)):=by
  have hp:Continuous (fun p:ℝ×Phase=>(p.1,p.2.1)):=continuous_fst.prodMk continuous_snd.fst
  have hE:ContinuousOn (fun p:ℝ×Phase=>s.E (p.1,p.2.1)) (Icc 0 T ×ˢ (univ:Set Phase)) :=
    hs.E_smooth.continuousOn.comp hp.continuousOn (fun _ hp=>⟨hp.1,mem_univ _⟩)
  have hB:ContinuousOn (fun p:ℝ×Phase=>s.B (p.1,p.2.1)) (Icc 0 T ×ˢ (univ:Set Phase)) :=
    hs.B_smooth.continuousOn.comp hp.continuousOn (fun _ hp=>⟨hp.1,mem_univ _⟩)
  have hu:=(contDiff_velocity (k:=1)).continuous.comp (continuous_snd.snd:Continuous (fun p:ℝ×Phase=>p.2.2))
  exact (((contDiff_velocity (k:=1)).continuous_fderiv (by simp)).comp_continuousOn
    continuous_snd.snd.continuousOn).clm_apply
      (hE.add ((contDiff_cross (k:=1)).continuous.comp_continuousOn (hu.continuousOn.prodMk hB)))
lemma PhaseFlowOn.normalised_source_force_continuousOn {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T):ContinuousOn (fun p:ConeKernelState=>normalisedSignedForce (p.1.1-p.1.2)
      (velocity (zX p.1.1).2) (velocity p.2.2.2) p.2.1
      (sourceAcceleration s (p.1.2,p.2.2))) (coneKernelDomain T):=by
  have ha:ContinuousOn (fun p:ConeKernelState=>velocity (zX p.1.1).2)
      (coneKernelDomain T):=(contDiff_velocity (k:=1)).continuous.comp_continuousOn
        (((zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1)).snd)
  have hu:Continuous (fun p:ConeKernelState=>velocity p.2.2.2) :=
    (contDiff_velocity (k:=1)).continuous.comp continuous_snd.snd.snd
  have hb:ContinuousOn (fun p:ConeKernelState=>sourceAcceleration s (p.1.2,p.2.2)) (coneKernelDomain T) :=
    (hs.continuousOn_sourceAcceleration).comp
    (continuous_fst.snd.prodMk continuous_snd.snd).continuousOn (fun _ hp=>⟨hp.1.2,mem_univ _⟩)
  refine continuousOn_normalisedSignedForce (continuous_fst.fst.sub continuous_fst.snd).continuousOn
    ha hu.continuousOn continuous_snd.fst.continuousOn hb ?_ ?_
  · intro p hp
    exact (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
  · intro p hp
    exact (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
lemma Admissible.uniform_particle_density_constant {d:Datum} (hd:Admissible d):∃ C:ℝ,0≤C ∧ ∀ (s:Solution) (T:ℝ) (_F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (t:ℝ),t ∈ Icc 0 T → ∀ (z:Phase),0 ≤ s.f (t,z) ∧ s.f (t,z) ≤ C:=by
 obtain ⟨C,hC⟩:=hd.1.continuous.bounded_above_of_compact_support hd.2.1
 refine ⟨max 0 C,le_max_left _ _,?_⟩
 intro s T F hs h0 t ht z
 refine ⟨hs.nonnegative t ht z,?_⟩
 rw [F.transport_inverse hs.f_smooth hs.vlasov ht,h0]
 exact (le_abs_self _).trans ((hC _).trans (le_max_right _ _))
lemma Admissible.uniform_physicalBinDensity_constant {d:Datum} (hd:Admissible d):∃ C:ℝ,0≤C ∧ ∀ (s:Solution) (T:ℝ) (_F:PhaseFlowOn s.E s.B T),EnergyPrefix s T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (X V:ℝ→Vec) (B:ClosedConeBin) (t r:ℝ) (n:Sphere) (P θ σ:ℝ),r∈Icc 0 T → 0≤P → 0≤θ → 0≤σ → B.qmax≤P → B.dmax≤8*θ^2 → B.emax≤8*σ^2 → physicalBinDensity s X V B t r n≤ENNReal.ofReal (128*C*P^3*(min θ σ)^2):=by
 obtain ⟨C,hC,hb⟩:=Admissible.uniform_particle_density_constant hd
 refine ⟨C,hC,?_⟩
 intro s T F hs h0 X V B t r n P θ σ hr hP hθ hσ hq hd he
 exact coneBin_density_bound (sphere_norm n).le (norm_velocity_lt_one _).le hP hθ hσ hC
  hq hd he (fun v=>(hb s T F hs h0 r hr _).2)
lemma Admissible.uniform_actual_bin_Cauchy {d:Datum} (hd₀ : Admissible d):∃ C₀ : ℝ,0≤C₀ ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (zX:ReceiverCurve T) (C:ClosedConeBin) (S:Set Phase)
      (a b I P θ φ σ : ℝ) (k j:ℕ),IsCompact S →
      tsupport (fun z=>s.f (0,z))⊆S → Icc a b⊆Icc 0 T →
      0<I → 0<P → 0≤θ → 0≤φ → 0≤σ → 0<C.rmin → 0<C.Dmin →
      C.qmax≤P → C.dmax≤8*θ^2 → C.Dmax≤8*φ^2 → C.emax≤8*σ^2 →
      (∀ D∈Icc C.Dmin C.Dmax,DyadicWindow k j (Real.sqrt (D/2))) →
      let X:ℝ → Vec:=fun t=>(prefixCurve T zX t).1
      let V:ℝ → Vec:=fun t=>(prefixCurve T zX t).2
      let N:ConeCoordinate → ℝ≥0∞:=fun z=>physicalBinDensity s X V C z.1 z.2.1 z.2.2
      let D:=ENNReal.ofReal (128*C₀*P^3*(min θ σ)^2)
      let M:=coneOccupation F.flow zX T s.f
        (closedBinEulerian F.flow zX T C S a b (max 0 (a-C.rmax)) (min T (b-C.rmin))) /
          ENNReal.ofReal (C.rmin^2*C.Dmin)
      (∫⁻ z:ConeCoordinate,ENNReal.ofReal (z.1-z.2.1) *
        ENNReal.ofReal (prefixConeGood s T X z) * N z ∂physicalBinMeasure V C (Icc a b)) ≤
      (ENNReal.ofReal I * goodFieldBudget s X (fun t=>velocity (V t)) k a b I j)^(1/2:ℝ) *
        (min (D^2*(volume (Icc a b)*ENNReal.ofReal (C.rmax-C.rmin)*ENNReal.ofReal (384*φ^2)))
          (D*M))^(1/2:ℝ):=by
  obtain ⟨C₀,hC₀,hbound⟩:=hd₀.uniform_physicalBinDensity_constant
  refine ⟨C₀,hC₀,?_⟩
  intro s T F hs hT h0 zX C S a b I P θ φ σ k j hS hS0 hJ hI hP hθ hφ hσ hR hD hq hd hDmax he hangle
  dsimp only
  let X:ℝ → Vec:=fun t=>(prefixCurve T zX t).1
  let V:ℝ → Vec:=fun t=>(prefixCurve T zX t).2
  let N:ConeCoordinate → ℝ≥0∞:=fun z=>physicalBinDensity s X V C z.1 z.2.1 z.2.2
  let μ:=physicalBinMeasure V C (Icc a b)
  have hα : Continuous (fun t=>prefixCurve T zX t) :=
    (zX.continuous_prefixCurve hT)
  have hX:Measurable X:=hα.fst.measurable
  have hV:Measurable V:=hα.snd.measurable
  have hN:AEMeasurable N μ :=
    physicalBinDensity_aemeasurable hs hT hX hV C measurableSet_Icc hJ
  have hG:=hs.measurable_prefixConeGood hT hX
  have hW:AEMeasurable (fun z:ConeCoordinate=>ENNReal.ofReal (z.1-z.2.1)*
      ENNReal.ofReal (prefixConeGood s T X z)) μ :=
    ((measurable_fst.sub (measurable_fst.comp measurable_snd)).ennreal_ofReal.mul hG.ennreal_ofReal).aemeasurable
  apply lintegral_product_bound_two μ hW hN
  · have hfield:=hs.physicalBin_goodField hT hX hV C k j hJ hI hangle
    apply le_trans _ hfield
    apply le_of_eq
    apply lintegral_congr_ae
    apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc)
    intro z hz
    have hr:0≤z.1-z.2.1:=sub_nonneg.mpr hz.2.1.2
    have hg:0≤prefixConeGood s T X z:=add_nonneg (norm_nonneg _) (abs_nonneg _)
    dsimp only
    rw [mul_pow,← ENNReal.ofReal_pow hr,← ENNReal.ofReal_pow hg,← ENNReal.ofReal_mul (sq_nonneg _)]
  · apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc)
    intro z hz
    exact hbound s T F hs h0 X V C z.1 z.2.1 z.2.2 P θ σ
      ⟨hz.2.1.1,hz.2.1.2.trans (hJ hz.1).2⟩ hP.le hθ hσ hq hd he
  · have hmass:=F.physicalBin_weighted_occupation hs hT zX C hS hS0 hJ hR.le hD.le
    have hμ : physicalBinMeasure (fun t=>(zX t).2) C (Icc a b) = μ:=by
      unfold μ physicalBinMeasure V
      rw [physicalBinBase_prefix zX C hJ]
    rw [hμ] at hmass
    have hne:ENNReal.ofReal (C.rmin^2*C.Dmin)≠0:=(ENNReal.ofReal_pos.mpr (by positivity)).ne'
    apply (ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm]
    convert hmass using 1
    congr 1
    apply lintegral_congr_ae
    apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc)
    intro z hz
    simp only [N,X,V,physicalBinDensity,prefixCurve,prefixClamp_eq (hJ hz.1)]
  · exact physicalBinMeasure_volume hV C measurableSet_Icc hφ hDmax
def angularZeroBump (w:ℝ) (hw:0<w):ContDiffBump (0:Vec) :=
  ⟨w/64,w/32,by positivity,by linarith⟩
def extendedAngularCLM (w:ℝ) (hw:0<w) (v:Vec):Vec→L[ℝ]Vec :=
  (1-angularZeroBump w hw v) • angularMultiplierCLM w v
lemma extendedAngularCLM_contDiff (w:ℝ) (hw:0<w):ContDiff ℝ ∞ (extendedAngularCLM w hw):=by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv:v=0
  · subst v
    apply (contDiffAt_const (c:=(0:Vec→L[ℝ]Vec))).congr_of_eventuallyEq
    have he:=(angularZeroBump w hw).eventuallyEq_one_of_mem_ball
      (show (0:Vec)∈ball 0 (angularZeroBump w hw).rIn by simpa only [mem_ball,dist_self,angularZeroBump] using div_pos hw (by norm_num:(0:ℝ)<64))
    filter_upwards [he] with v hv
    change (1-angularZeroBump w hw v) • angularMultiplierCLM w v=0
    simp only [hv,Pi.one_apply,sub_self]
    exact zero_smul ℝ (angularMultiplierCLM w v)
  · exact ((contDiffAt_const.sub (angularZeroBump w hw).contDiff.contDiffAt).smul
      (contDiffAt_angularMultiplierCLM w hv le_rfl))
lemma extendedAngularCLM_eq (w:ℝ) (hw:0<w) {v:Vec} (hv:w/32≤‖v‖):extendedAngularCLM w hw v=angularMultiplierCLM w v:=by
  have hz:=(angularZeroBump w hw).zero_of_le_dist (by simpa only [dist_zero_right,angularZeroBump] using hv)
  simp only [extendedAngularCLM,hz,sub_zero,one_smul]
lemma extendedAngularCLM_eventuallyEq (w:ℝ) (hw:0<w) {v:Vec} (hv:w/32<‖v‖):extendedAngularCLM w hw =ᶠ[𝓝 v] angularMultiplierCLM w:=by
  have he:∀ᶠ z:Vec in 𝓝 v,w/32<‖z‖:=continuous_norm.continuousAt.eventually (lt_mem_nhds hv)
  filter_upwards [he] with z hz
  exact extendedAngularCLM_eq w hw hz.le
lemma hasDerivAt_extendedAngularCLM {V:ℝ→Vec} {K:Vec} {t:ℝ}
    (hV:HasDerivAt V K t) (w:ℝ) (hw:0<w):HasDerivAt (fun r=>extendedAngularCLM w hw (V r))
      (fderiv ℝ (extendedAngularCLM w hw) (V t) K) t :=
  ((extendedAngularCLM_contDiff w hw).differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t hV
lemma extendedAngularCLM_fderiv (w:ℝ) (hw:0<w) {v:Vec} (hv:w/32<‖v‖) (K:Vec):fderiv ℝ (extendedAngularCLM w hw) v K=angularDerivativeCLM w v K:=by
  have hv0:v≠0:=norm_pos_iff.mp ((div_pos hw (by norm_num:(0:ℝ)<32)).trans hv)
  have hcurve:HasDerivAt (fun r:ℝ=>v+r • K) K 0:=by
    convert (hasDerivAt_const (0:ℝ) v).add ((hasDerivAt_id (0:ℝ)).smul_const K) using 1 <;> first | rfl | simp only [one_smul,zero_add]
  have ht:Tendsto (fun r:ℝ=>v+r • K) (𝓝 0) (𝓝 v):=by
    have hc:Tendsto (fun r:ℝ=>v+r • K) (𝓝 0) (𝓝 (v+(0:ℝ) • K)):=hcurve.continuousAt
    simpa only [zero_smul,add_zero] using hc
  have he:=(extendedAngularCLM_eventuallyEq w hw hv).comp_tendsto ht
  have ha:=(hasDerivAt_angularMultiplierCLM hcurve (by simpa using hv0) w).congr_of_eventuallyEq he
  have hb:=hasDerivAt_extendedAngularCLM hcurve w hw
  simpa only [zero_smul,add_zero] using hb.unique ha
def prefixMomentumForce (_s:Solution) (_α:Phase → ℝ → Phase) (T:ℝ) (z:ReceiverCurve T) (t:ℝ):Vec :=
 z.force (prefixClamp T t)
lemma PhaseFlowOn.continuous_prefixMomentumForce {s:Solution} {T:ℝ}
 (_F:PhaseFlowOn s.E s.B T) (_hs:EnergyPrefix s T) (hT:0 ≤ T) (z:ReceiverCurve T):
 Continuous (prefixMomentumForce s _F.flow T z) :=
 z.force_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) (prefixClamp_mem hT)
lemma PhaseFlowOn.prefixMomentum_hasDerivAt {E B:Field} {T t:ℝ}
 (_F:PhaseFlowOn E B T) (z:ReceiverCurve T) (ht:t ∈ Ioo 0 T):
 HasDerivAt (fun r=>(prefixCurve T z r).2) (z.force t) t:=by
 have hd:HasDerivAt (fun r=>(z r).2) (z.force t) t :=
  (z.ode_snd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
 apply hd.congr_of_eventuallyEq
 filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
 simp only [prefixCurve,prefixClamp_eq hr]
def prefixAngularMultiplier (_s:Solution) (_α:Phase → ℝ → Phase) (T w:ℝ)
 (hw:0 < w) (z:ReceiverCurve T) (t:ℝ):Vec →L[ℝ] Vec :=
 extendedAngularCLM w hw (prefixCurve T z t).2
def prefixAngularRate (s:Solution) (α:Phase → ℝ → Phase) (T w:ℝ)
 (hw:0 < w) (z:ReceiverCurve T) (t:ℝ):Vec →L[ℝ] Vec :=
 fderiv ℝ (extendedAngularCLM w hw) (prefixCurve T z t).2 (prefixMomentumForce s α T z t)
lemma PhaseFlowOn.prefixAngular_regular {s:Solution} {T w:ℝ}
 (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (hw:0 < w) (z:ReceiverCurve T):
 Continuous (prefixAngularMultiplier s F.flow T w hw z) ∧
 Continuous (prefixAngularRate s F.flow T w hw z) ∧
 ∀ t ∈ Ioo 0 T,HasDerivAt (prefixAngularMultiplier s F.flow T w hw z)
  (prefixAngularRate s F.flow T w hw z t) t:=by
 have hV:Continuous (fun t=>(prefixCurve T z t).2):=(z.continuous_prefixCurve hT).snd
 have hd:=extendedAngularCLM_contDiff w hw
 refine ⟨hd.continuous.comp hV,((hd.continuous_fderiv (by simp)).comp hV).clm_apply
  (F.continuous_prefixMomentumForce hs hT z),?_⟩
 intro t ht
 change HasDerivAt (fun r=>extendedAngularCLM w hw (prefixCurve T z r).2)
  (fderiv ℝ (extendedAngularCLM w hw) (prefixCurve T z t).2 (prefixMomentumForce s F.flow T z t)) t
 have he:prefixMomentumForce s F.flow T z t=z.force t:=by
  simp only [prefixMomentumForce,prefixClamp_eq (Ioo_subset_Icc_self ht)]
 rw [he]
 exact hasDerivAt_extendedAngularCLM (F.prefixMomentum_hasDerivAt z ht) w hw
lemma prefixAngular_highband {s:Solution} {α:Phase → ℝ → Phase} {T t w:ℝ}
 (hw:0 < w) (z:ReceiverCurve T) (ht:t ∈ Icc 0 T) (hv:w/16 ≤ ‖(z t).2‖):
 prefixAngularMultiplier s α T w hw z t=angularMultiplierCLM w (z t).2 ∧
 prefixAngularRate s α T w hw z t=angularDerivativeCLM w (z t).2 (z.force t):=by
 have hnorm:w/32 < ‖(z t).2‖:=by linarith
 simp only [prefixAngularMultiplier,prefixAngularRate,prefixMomentumForce,prefixCurve,prefixClamp_eq ht]
 exact ⟨extendedAngularCLM_eq w hw hnorm.le,extendedAngularCLM_fderiv w hw hnorm _⟩
lemma normalisedSignedForce_flux {r:ℝ} (n a v b:Vec)
    (hr:r≠0) (hn : ‖n‖=1) (hD:1-dot n a≠0):(1-dot n a) • normalisedSignedForce r a (velocity v) n b=
      r^2 • (forceTransportKernel r n a v+forceSourceKernel r n a v b):=by
  rw [normalisedSignedForce,smul_smul]
  have hc:(1-dot n a)*((1-dot n (velocity v))/(1-dot n a))=1-dot n (velocity v):=by
    field_simp
  rw [hc,normalisedElectricKernel_eq hr,receiverQ_smul,smul_comm,
    ←physical_force_kernel r n a v b hr hn]
def CurvatureBound {U W:Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (f:U → W) (C:ℝ):Prop :=
  ∀ x h,‖f (x+h)+f (x-h)-(2:ℝ) • f x‖≤ C*‖h‖^2
lemma CurvatureBound.prodMk {U V W:Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f:U → V} {g:U → W} {H:ℝ}
    (hf:CurvatureBound f H) (hg:CurvatureBound g H):CurvatureBound (fun x=>(f x,g x)) H:=by
  intro x v
  exact max_le (hf x v) (hg x v)
lemma selectedDyadicCutoff_eventually {ι : Type*} [Fintype ι]
    {x : ι→ℝ} (hx:∀ i,0<x i) (S:Set (ι→ℕ)):∃ N:ℕ,selectedDyadicCutoff S =ᶠ[𝓝 x]
      (fun y=>∑ n∈selectedDyadicBox N S,dyadicMultiFactor n y):=by
  classical
  have hp (i : ι):=pow_unbounded_of_one_lt (4/x i) (by norm_num:(1:ℝ)<2)
  choose Ns hNs using hp
  let N:=∑ i,Ns i
  have hN (i : ι):4<(2:ℝ)^N*x i:=by
    have hNi:Ns i≤ N:=Finset.single_le_sum (fun j _=>Nat.zero_le _) (Finset.mem_univ i)
    exact ((div_lt_iff₀ (hx i)).mp (hNs i)).trans_le
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hNi) (hx i).le)
  have he:∀ᶠ y in 𝓝 x,∀ i,x i/2<y i:=by
    apply Filter.eventually_all.mpr
    intro i
    exact (continuous_apply i).continuousAt.eventually (Ioi_mem_nhds (by linarith [hx i]))
  refine ⟨N,?_⟩
  filter_upwards [he] with y hy
  have hz:∀ n : ι→ℕ,n∉dyadicBox ι N → dyadicMultiFactor n y=0:=by
    intro n hn
    have hb:∃ i,N≤ n i:=by
      by_contra hb
      push Not at hb
      apply hn
      simpa only [dyadicBox,Fintype.mem_piFinset,Finset.mem_range] using hb
    obtain ⟨i,hi⟩:=hb
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply dyadicFactor_zero_large
    have hpN:0<(2:ℝ)^N:=by positivity
    have hpni:(2:ℝ)^N≤(2:ℝ)^(n i):=pow_le_pow_right₀ (by norm_num) hi
    have hyr:0≤ y i:=le_of_lt ((by linarith [hx i]:0<x i/2).trans (hy i))
    have hh:=mul_le_mul_of_nonneg_right hpni hyr
    have hh':=mul_lt_mul_of_pos_left (hy i) hpN
    linarith [hN i]
  unfold selectedDyadicCutoff
  rw [tsum_eq_sum (s:=dyadicBox ι N) (fun n hn=>?_)]
  · simpa only [selectedDyadicBox,id_eq] using
      (Finset.sum_indicator_eq_sum_filter (dyadicBox ι N)
        (fun _ n=>dyadicMultiFactor n y) (fun _=>S) id)
  · by_cases hs:n∈S
    · rw [indicator_of_mem hs,hz n hn]
    · exact indicator_of_notMem hs _
lemma contDiffAt_selectedDyadicCutoff {ι : Type*} [Fintype ι]
    {x : ι→ℝ} (hx:∀ i,0<x i) (S:Set (ι→ℕ)):ContDiffAt ℝ ∞ (selectedDyadicCutoff S) x:=by
  classical
  obtain ⟨N,he⟩:=selectedDyadicCutoff_eventually hx S
  apply (ContDiffAt.sum (s:=selectedDyadicBox N S) (fun n _=>?_)).congr_of_eventuallyEq he
  exact contDiffAt_prod (fun i _=>(contDiff_dyadicFactor (n i)).contDiffAt.comp x (contDiff_apply ℝ ℝ i).contDiffAt)
abbrev CutoffState:=ℝ × Vec × Vec × Vec
def stateCutoff (T:ℝ) (Q:Set (Fin 4→ℕ)) (z:CutoffState):ℝ :=
  selectedDyadicCutoff Q (physicalCutoffCoordinates T z.1 z.2.1 z.2.2.1 z.2.2.2)
lemma contDiffAt_stateCutoff (T:ℝ) (Q:Set (Fin 4→ℕ)) {z:CutoffState}
    (hr:0<z.1) (hn : ‖z.2.1‖=1):ContDiffAt ℝ ∞ (stateCutoff T Q) z:=by
  have hc:ContDiffAt ℝ ∞ (fun z:CutoffState =>
      physicalCutoffCoordinates T z.1 z.2.1 z.2.2.1 z.2.2.2) z:=by
    apply contDiffAt_pi.mpr
    intro i
    have hv:ContDiffAt ℝ ∞ (fun z:CutoffState=>velocity z.2.2.1) z :=
      (contDiff_velocity (k:=∞)).contDiffAt.comp z contDiffAt_id.snd.snd.fst
    have hw:ContDiffAt ℝ ∞ (fun z:CutoffState=>velocity z.2.2.2) z :=
      (contDiff_velocity (k:=∞)).contDiffAt.comp z contDiffAt_id.snd.snd.snd
    have hd:=(contDiffAt_const (c:=(1:ℝ))).sub
      ((contDiff_dot_pair (k:=∞)).contDiffAt.comp z (contDiffAt_id.snd.fst.prodMk hv))
    have hD:=(contDiffAt_const (c:=(1:ℝ))).sub
      ((contDiff_dot_pair (k:=∞)).contDiffAt.comp z (contDiffAt_id.snd.fst.prodMk hw))
    fin_cases i <;> simp only [physicalCutoffCoordinates]
    · exact contDiffAt_const.div ((contDiff_q (k:=∞)).contDiffAt.comp z contDiffAt_id.snd.snd.fst) (q_pos _).ne'
    · exact (hd.div_const 2).sqrt (div_pos (cone_denom_pos _ _ hn) (by norm_num)).ne'
    · exact (hD.div_const 2).sqrt (div_pos (cone_denom_pos _ _ hn) (by norm_num)).ne'
    · exact contDiffAt_id.fst.div_const _
  exact (contDiffAt_selectedDyadicCutoff (physicalCutoffCoordinates_pos hn hr) Q).comp z hc
def coneKernelInterior (T:ℝ):Set ConeKernelState :=
  coneKernelDomain T ∩ {p | p.1.2<p.1.1}
def coneCutoffState (α : Phase→ℝ→Phase) (zX:ℝ → Phase) (p:ConeKernelState):CutoffState :=
  (p.1.1-p.1.2,p.2.1,p.2.2.2,(zX p.1.1).2)
lemma PhaseFlowOn.coneCutoffState_continuousOn {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX:ReceiverCurve T):ContinuousOn (coneCutoffState F.flow zX) (coneKernelInterior T):=by
  exact (continuous_fst.fst.sub continuous_fst.snd).continuousOn.prodMk
    (continuous_snd.fst.continuousOn.prodMk (continuous_snd.snd.snd.continuousOn.prodMk
      (((zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1.1)).snd)))
lemma projected_time_weight_small_kernel {w f r θ φ : ℝ} {v u n:Vec}
    (hf:0≤ f) (hr:0<r) (hθ : 0≤θ) (hφ : 0<φ)
    (hD : φ^2/2≤1-dot n (velocity v)) (hun : ‖u-n‖≤4*θ)
    (han : ‖velocity v-n‖≤4*φ)
    (he : |(1-dot (velocity v) u)-(1-dot n (velocity v))|≤24*φ*θ) :
    ‖(f/r) • angularMultiplierCLM w v (signedPrimitive (velocity v) u n)‖ ≤
      196*f*|w| *θ/(r*‖v‖):=by
  rw [angularMultiplierCLM_apply,angularMultiplier,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hf hr.le),
    abs_div,abs_norm]
  calc
    _ ≤ (f/r)*(|w|/‖v‖*(196*θ)):=by
      gcongr
      exact small_primitive_transverse hθ hφ hD hun han he
    _ = _:=by ring
lemma projected_primitive_highband_kernel {w f r θ φ : ℝ} {v u n:Vec}
    (hw:0<w) (hv:w/16≤‖v‖) (hf:0≤ f) (hr:0<r)
    (hθ : 0≤θ) (hφ : 0<φ) (hD : φ^2/2≤1-dot n (velocity v))
    (hun : ‖u-n‖≤4*θ) (han : ‖velocity v-n‖≤4*φ)
    (he : |(1-dot (velocity v) u)-(1-dot n (velocity v))|≤24*φ*θ) :
    ‖(f/r) • angularMultiplierCLM w v (signedPrimitive (velocity v) u n)‖≤
      (3136*θ/r)*f:=by
  have hvp:0<‖v‖:=(div_pos hw (by norm_num:(0:ℝ)<16)).trans_le hv
  have hratio:w/‖v‖≤16:=(div_le_iff₀ hvp).mpr (by linarith)
  calc
    _ ≤ 196*f*|w| *θ/(r*‖v‖):=projected_time_weight_small_kernel hf hr hθ hφ hD hun han he
    _ = (f/r)*((w/‖v‖)*(196*θ)):=by rw [abs_of_pos hw]; ring
    _ ≤ (f/r)*(16*(196*θ)):=by gcongr
    _ = _:=by ring
lemma contDiffAt_physicalCutoffCoordinates {T:ℝ} {z:CutoffState}
    (_hr:0<z.1) (hn : ‖z.2.1‖=1):ContDiffAt ℝ ∞ (fun z:CutoffState =>
      physicalCutoffCoordinates T z.1 z.2.1 z.2.2.1 z.2.2.2) z:=by
  apply contDiffAt_pi.mpr
  intro i
  have hv:ContDiffAt ℝ ∞ (fun z:CutoffState=>velocity z.2.2.1) z :=
    (contDiff_velocity (k:=∞)).contDiffAt.comp z contDiffAt_id.snd.snd.fst
  have hw:ContDiffAt ℝ ∞ (fun z:CutoffState=>velocity z.2.2.2) z :=
    (contDiff_velocity (k:=∞)).contDiffAt.comp z contDiffAt_id.snd.snd.snd
  have hd:=(contDiffAt_const (c:=(1:ℝ))).sub
    ((contDiff_dot_pair (k:=∞)).contDiffAt.comp z (contDiffAt_id.snd.fst.prodMk hv))
  have hD:=(contDiffAt_const (c:=(1:ℝ))).sub
    ((contDiff_dot_pair (k:=∞)).contDiffAt.comp z (contDiffAt_id.snd.fst.prodMk hw))
  fin_cases i <;> simp only [physicalCutoffCoordinates]
  · exact contDiffAt_const.div ((contDiff_q (k:=∞)).contDiffAt.comp z contDiffAt_id.snd.snd.fst) (q_pos _).ne'
  · exact (hd.div_const 2).sqrt (div_pos (cone_denom_pos _ _ hn) (by norm_num)).ne'
  · exact (hD.div_const 2).sqrt (div_pos (cone_denom_pos _ _ hn) (by norm_num)).ne'
  · exact contDiffAt_id.fst.div_const _
def cutoffSourceTangent (K:Vec):CutoffState:=(0,0,K,0)
lemma stateCutoff_curve_log_bound {C T t:ℝ}
    (hC0:0≤ C) (hC:∀n:ℕ,∀x:ℝ,|x*deriv (dyadicFactor n) x|≤ C)
    {z:ℝ→CutoffState} {h:CutoffState}
    (hz:HasDerivAt z h t) (hr:0<(z t).1) (hn : ‖(z t).2.1‖=1)
    (Q:Set (Fin 4→ℕ)) :
    |fderiv ℝ (stateCutoff T Q) (z t) h| ≤
      625*C*∑i:Fin 4,|deriv (fun s=>physicalCutoffCoordinates T
        (z s).1 (z s).2.1 (z s).2.2.1 (z s).2.2.2 i) t /
        physicalCutoffCoordinates T (z t).1 (z t).2.1 (z t).2.2.1 (z t).2.2.2 i|:=by
  have hd:=((contDiffAt_stateCutoff T Q hr hn).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hz
  rw [←hd.deriv]
  change |deriv (fun s=>selectedDyadicCutoff Q (physicalCutoffCoordinates T
    (z s).1 (z s).2.1 (z s).2.2.1 (z s).2.2.2)) t| ≤ _
  have hc:=(contDiffAt_physicalCutoffCoordinates (T:=T) hr hn).differentiableAt (by simp)
  have hh:=selectedDyadicCutoff_uniform_log_bound hC0 hC
    (fun i=>differentiableAt_pi.mp (hc.comp t hz.differentiableAt) i)
    (physicalCutoffCoordinates_pos (T:=T) hn hr) Q
  simpa only [stateCutoff,Function.comp_apply,Fintype.card_fin,show (5:ℝ)^4=625 by norm_num] using hh
lemma stateCutoff_source_bound {C T r:ℝ} {n v w E B:Vec}
    (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (hr:0<r) (hn : ‖n‖=1) (Q:Set (Fin 4→ℕ)) :
    |fderiv ℝ (stateCutoff T Q) (r,n,v,w)
      (cutoffSourceTangent (E+cross (velocity v) B))| ≤
      625*C*((3/q v)*(goodField E B n/Real.sqrt ((1-dot n (velocity v))/2)+
        Real.sqrt ((1-dot n (velocity v))/2)*‖B‖)):=by
  let V:ℝ→Vec:=fun t=>v+t • (E+cross (velocity v) B)
  have hV:HasDerivAt V (E+cross (velocity v) B) 0:=hasDerivAt_line_rvm v _
  have hv0:V 0=v:=by simp [V]
  have hz:HasDerivAt (fun t:ℝ=>(r,n,V t,w))
      (cutoffSourceTangent (E+cross (velocity v) B)) 0 :=
    (hasDerivAt_const 0 r).prodMk ((hasDerivAt_const 0 n).prodMk (hV.prodMk (hasDerivAt_const 0 w)))
  have hb:=stateCutoff_curve_log_bound (T:=T) hC0 hC hz hr hn Q
  have hs:=source_cutoff_logarithmic_rates (hV.congr_deriv (by rw [hv0])) hn
  simp only [hv0] at hb hs
  apply hb.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Fin.sum_univ_succ,Fin.isValue,physicalCutoffCoordinates,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.sum_univ_zero,add_zero,
    deriv_const,zero_div,abs_zero] using hs
lemma projected_physical_small_primitive {v W n:Vec} {w:ℝ}
    (hn : ‖n‖=1) (hw:0<w) (hW:w/16≤‖W‖)
    (hsmall:1-dot n (velocity v)≤1-dot n (velocity W)) :
    ‖angularMultiplierCLM w W (signedPrimitive (velocity W) (velocity v) n)‖ ≤
      3136*Real.sqrt ((1-dot n (velocity v))/2):=by
  let θ:=Real.sqrt ((1-dot n (velocity v))/2)
  let φ:=Real.sqrt ((1-dot n (velocity W))/2)
  have hd:=cone_denom_pos v n hn
  have hD:=cone_denom_pos W n hn
  have hθ : 0<θ:=Real.sqrt_pos.mpr (by positivity)
  have hφ : 0<φ:=Real.sqrt_pos.mpr (by positivity)
  have hθsq : θ^2=(1-dot n (velocity v))/2:=Real.sq_sqrt (by positivity)
  have hφsq : φ^2=(1-dot n (velocity W))/2:=Real.sq_sqrt (by positivity)
  have hθφ : θ≤φ:=Real.sqrt_le_sqrt (by linarith)
  have hun : ‖velocity v-n‖≤4*θ:=by
    apply norm_sub_le_of_deficit (norm_velocity_lt_one _).le hn.le (by positivity)
    rw [dot_comm]
    nlinarith
  have han : ‖velocity W-n‖≤4*φ:=by
    apply norm_sub_le_of_deficit (norm_velocity_lt_one _).le hn.le (by positivity)
    rw [dot_comm]
    nlinarith
  have he:=small_deficit_difference hn hθ.le hφ.le hθφ hd.le (by nlinarith) hun han
  simpa only [one_div_one,one_smul,div_one,mul_one] using
    projected_primitive_highband_kernel (w:=w) (f:=1) (r:=1) hw hW (by norm_num) (by norm_num)
      hθ.le hφ (by nlinarith) hun han he
lemma projected_physical_cutoff_cost {v W n:Vec} {w r f c L:ℝ}
    (hn : ‖n‖=1) (hw:0<w) (hW:w/16≤‖W‖) (hr:0<r) (hf:0≤ f)
    (hsmall:1-dot n (velocity v)≤1-dot n (velocity W)) (hL : |L|≤ c):let θ:=Real.sqrt ((1-dot n (velocity v))/2)
    let φ:=Real.sqrt ((1-dot n (velocity W))/2)
    ‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*L) •
      angularMultiplierCLM w W (signedPrimitive (velocity W) (velocity v) n)‖ ≤
      3136*(f/r)*(φ^2/θ)*c:=by
  let d:=1-dot n (velocity v)
  let D:=1-dot n (velocity W)
  let θ:=Real.sqrt (d/2)
  let φ:=Real.sqrt (D/2)
  have hd:0<d:=cone_denom_pos v n hn
  have hD:0<D:=cone_denom_pos W n hn
  have hθ : 0<θ:=Real.sqrt_pos.mpr (by positivity)
  have hφ : 0<φ:=Real.sqrt_pos.mpr (by positivity)
  have hθsq : θ^2=d/2:=Real.sq_sqrt (by positivity)
  have hφsq : φ^2=D/2:=Real.sq_sqrt (by positivity)
  have hcb:0≤ c:=(abs_nonneg _).trans hL
  have hp:=projected_physical_small_primitive hn hw hW hsmall
  change ‖(f*D/(r*d)*L) • _‖≤3136*(f/r)*(φ^2/θ)*c
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity:0≤ f*D/(r*d))]
  calc
    _ ≤ (f*D/(r*d)*c)*(3136*θ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hL (by positivity)) hp (norm_nonneg _) (by positivity)
    _ = _:=by
      have he:d=2*θ^2:=by linarith
      have hE:D=2*φ^2:=by linarith
      rw [he,hE]
      field_simp
lemma projected_source_cutoff_cost {C T r f w:ℝ} {n v W E B:Vec}
    (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (hn : ‖n‖=1) (hw:0<w) (hW:w/16≤‖W‖) (hr:0<r) (hf:0≤ f)
    (hsmall:1-dot n (velocity v)≤1-dot n (velocity W)) (Q:Set (Fin 4→ℕ)):let θ:=Real.sqrt ((1-dot n (velocity v))/2)
    let φ:=Real.sqrt ((1-dot n (velocity W))/2)
    ‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*
      fderiv ℝ (stateCutoff T Q) (r,n,v,W)
        (cutoffSourceTangent (E+cross (velocity v) B))) •
      angularMultiplierCLM w W (signedPrimitive (velocity W) (velocity v) n)‖ ≤
      5880000*C*(f/r)*(φ^2/q v)*(goodField E B n/θ^2+‖B‖):=by
  have hd:=cone_denom_pos v n hn
  have hθ : 0<Real.sqrt ((1-dot n (velocity v))/2):=Real.sqrt_pos.mpr (by positivity)
  have hb:=projected_physical_cutoff_cost hn hw hW hr hf hsmall
    (stateCutoff_source_bound (T:=T) (v:=v) (w:=W) (E:=E) (B:=B) hC0 hC hr hn Q)
  exact hb.trans_eq (by field_simp; ring)
lemma PhaseFlowOn.closedEulerian_stable_budget {s:Solution} {T M A P L a b massScale φ C p len I:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (np nf:ℕ) (hp:p=64*(2:ℝ)^np) (hφeq:φ=(2:ℝ)⁻¹^nf) (ha:0 ≤ a) (hb:b ≤ T) (hlen:0 < len) (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L) (hm:0 < massScale) (hφ:0 < φ) (hφ1:φ ≤ 1) (hconst:128 ≤ C) (hstable:2*len ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2) (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32) (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin) (hr:0 < B.rmin) (hrmax:0 ≤ B.rmax) (hrad:B.rmax ≤ len) (hd:B.dmax ≤ φ^2/32) (hDlo:φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin) (HX:IncrementBootstrap (fun t=>(zX t).2) T M A P L) (HZ:∀ z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L) (hI:0 < I):coneOccupation F.flow zX T s.f (closedBinEulerian F.flow zX T B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin))) ≤ ENNReal.ofReal (40*B.rmax)/ENNReal.ofReal (p/256)* (ENNReal.ofReal (s.E_cap)+ ENNReal.ofReal I/ENNReal.ofReal len*jointEnergyBudget s F.flow zX T 4 (max 0 (a-B.rmax-len)) (min T (b+len)) I (np,nf)):=by
 have hp0:0 < p:=by rw [hp]; positivity
 have ho:=F.small_closed_bin_refined_stable hs hT zX B hS np nf hp hφeq
  ha hb hlen hM hA hP hL hm hφ hφ1 hconst hstable hqmin hqmax hmq hmw
  hr hrmax hrad hd hDlo hDhi hw HX HZ hI
 have hbnd:=occupation_divide_cell
  (p:=ENNReal.ofReal (p/256)) (len:=ENNReal.ofReal len)
  (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  (ENNReal.ofReal_pos.mpr hlen).ne' ENNReal.ofReal_ne_top ho
 have he:=F.closedBinEulerian_occupation_le (c:=max 0 (a-B.rmax)) (d:=min T (b-B.rmin))
  hs hT zX B hS (Icc_subset_Icc ha hb)
  (Icc_subset_Icc (le_max_left _ _) (min_le_left _ _))
 refine he.trans ((show labelOccupation (fun z=>s.f (0,z))
   (closedBinHits F.flow zX B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin))) ≤
   labelOccupation (fun z=>s.f (0,z)) (closedBinHits F.flow zX B S a b 0 T) from ?_).trans hbnd)
 unfold labelOccupation
 apply lintegral_mono
 intro z
 apply mul_le_mul' le_rfl
 apply measure_mono
 rintro u ⟨hz,hu,t,ht,hbin⟩
 exact ⟨hz,⟨(le_max_left _ _).trans hu.1,hu.2.trans (min_le_left _ _)⟩,t,ht,hbin⟩
def representativeClosedBin (T w:ℝ) (k:Fin 4→ℕ):ClosedConeBin where
 rmin:=max 1 T*cappedRepresentative (k 3)/2
 rmax:=2*max 1 T*cappedRepresentative (k 3)
 qmin:=sourceRepresentative (k 0)/128
 qmax:=sourceRepresentative (k 0)/32
 wmin:=w/8
 wmax:=8*w
 dmin:=cappedRepresentative (k 1)^2/2
 dmax:=8*cappedRepresentative (k 1)^2
 Dmin:=cappedRepresentative (k 2)^2/2
 Dmax:=8*cappedRepresentative (k 2)^2
 emin:=0
 emax:=2
lemma velocity_deficit_mem_unit2 (v w:Vec):1-dot (velocity w) (velocity v)∈Icc (0:ℝ) 2:=by
 have hd:=abs_real_inner_le_norm (velocity w) (velocity v)
 rw [←dot_eq_inner] at hd
 have hn:‖velocity w‖*‖velocity v‖≤1 :=
  (mul_le_of_le_one_left (norm_nonneg _) (norm_velocity_lt_one w).le).trans
   (norm_velocity_lt_one v).le
 have ha:=(abs_le.mp (hd.trans hn))
 constructor <;> linarith
lemma physicalCutoff_positive_closedBin {T w t σ:ℝ} {V:ℝ→Vec} {J:Set ℝ} (ht:t∈J) (hσ:σ∈Icc 0 t) (hband:q (V t)∈Icc (w/8) (8*w)) {k:Fin 4→ℕ} {n:Sphere} {v:Vec} (hk:0<dyadicMultiFactor k (physicalCutoffCoordinates T (t-σ) n.1 v (V t))):(t,σ,n)∈physicalBinBase V (representativeClosedBin T w k) J ∧ v∈coneBinMomentumSet (representativeClosedBin T w k) n.1 (velocity (V t)):=by
 have hh:=dyadicMultiFactor_positive_bands hk
 have hq:=dyadicBand_source_range (show DyadicBand (k 0) (1/q v) from hh 0)
 have hd:=dyadicBand_angular_range (cone_denom_pos v n.1 (sphere_norm n)).le
  (show DyadicBand (k 1) (Real.sqrt ((1-dot n.1 (velocity v))/2)) from hh 1)
 have hD:=dyadicBand_angular_range (cone_denom_pos (V t) n.1 (sphere_norm n)).le
  (show DyadicBand (k 2) (Real.sqrt ((1-dot n.1 (velocity (V t)))/2)) from hh 2)
 have hr:=dyadicBand_radius_range
  (show DyadicBand (k 3) ((t-σ)/max 1 T) from hh 3)
 exact ⟨⟨ht,hσ,hr,hband,hD⟩,⟨hq,hd,velocity_deficit_mem_unit2 v (V t)⟩⟩
abbrev TrianglePhase:=ConeCoordinate×Vec
def trianglePhaseDomain (T:ℝ):Set TrianglePhase :=
 {p | p.1.1∈Ioo 0 T ∧ p.1.2.1∈Ioo 0 p.1.1}
def trianglePhaseMeasure:Measure TrianglePhase :=
 ((volume:Measure ℝ).prod ((volume:Measure ℝ).prod sphereMeasure)).prod volume
def triangleKernelState (α : Phase→ℝ→Phase) (zX:ℝ → Phase) (p:TrianglePhase):ConeKernelState :=
  ((p.1.1,p.1.2.1),(p.1.2.2.1,((zX p.1.1).1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)))
def triangleConeKernel (s:Solution) (α : Phase→ℝ→Phase) (zX:ℝ → Phase) (T:ℝ)
    (A:ConeKernelState→Vec):TrianglePhase→Vec :=
  (trianglePhaseDomain T).indicator (fun p=>
    (1-dot p.1.2.2.1 (velocity (zX p.1.1).2)) •
      (s.f ((triangleKernelState α zX p).1.2,(triangleKernelState α zX p).2.2) •
        A (triangleKernelState α zX p)))
lemma measurableSet_trianglePhaseDomain (T:ℝ):MeasurableSet (trianglePhaseDomain T) :=
 ((measurable_fst.fst measurableSet_Ioo).inter
  ((measurableSet_lt measurable_const measurable_fst.snd.fst).inter
   (measurableSet_lt measurable_fst.snd.fst measurable_fst.fst)))
lemma PhaseFlowOn.triangleKernelState_continuousOn {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX:ReceiverCurve T):ContinuousOn (triangleKernelState F.flow zX) (trianglePhaseDomain T):=by
  have hX:ContinuousOn (fun p:TrianglePhase=>zX p.1.1) (trianglePhaseDomain T) :=
    (zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>Ioo_subset_Icc_self hp.1)
  exact (continuous_fst.fst.prodMk continuous_fst.snd.fst).continuousOn.prodMk
    (continuous_fst.snd.snd.subtype_val.continuousOn.prodMk
      ((hX.fst.sub ((continuous_fst.fst.sub continuous_fst.snd.fst).continuousOn.smul
        continuous_fst.snd.snd.subtype_val.continuousOn)).prodMk continuous_snd.continuousOn))
lemma triangleKernelState_mem (α : Phase→ℝ→Phase) (zX:ℝ → Phase) {T:ℝ} {p:TrianglePhase}
    (hp:p∈trianglePhaseDomain T):triangleKernelState α zX p∈coneKernelDomain T:=by
  exact ⟨⟨Ioo_subset_Icc_self hp.1,⟨hp.2.1.le,hp.2.2.le.trans hp.1.2.le⟩⟩,
    ⟨p.1.2.2.2,mem_univ _⟩⟩
lemma PhaseFlowOn.closedEulerian_crude_budget {s:Solution} {T a b I:ℝ} (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T) (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S) (hJ:Icc a b⊆Icc 0 T) (hI:b-a≤I) (hr:0≤B.rmin) (hq:0<B.qmin):coneOccupation F.flow zX T s.f (closedBinEulerian F.flow zX T B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin))) ≤ ENNReal.ofReal (I+B.rmax)/ENNReal.ofReal B.qmin* ENNReal.ofReal (s.E_cap):=by
 let c:=max 0 (a-B.rmax)
 let d:=min T (b-B.rmin)
 have hC:Icc c d⊆Icc 0 T:=Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
 have hb:=F.cone_occupation_energy_bound (p:=B.qmin) (a:=c) (b:=d) hT hs zX
  (F.measurable_closedBinEulerian hs hT zX B hS hJ hC) inter_subset_right hq.le
  (fun r z hz=>(F.closedBinEulerian_properties zX B S hC (r,z) hz).1)
  (fun r z hz=>(F.closedBinEulerian_properties zX B S hC (r,z) hz).2.1)
 have hw:d-c≤I+B.rmax:=by
  dsimp [c,d]
  linarith [min_le_right T (b-B.rmin),le_max_right 0 (a-B.rmax)]
 have hb':=hb.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hw) le_rfl)
 have hh:=mul_le_mul' (le_refl ((ENNReal.ofReal B.qmin)⁻¹)) hb'
 rw [←mul_assoc,ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top,one_mul] at hh
 exact hh.trans_eq (by rw [div_eq_mul_inv]; ac_rfl)
lemma PhaseFlowOn.stable_jointBudget_entry {s:Solution} {T a b I r len:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T)
    (hI:0<I) (hab:b-a≤ I) (hr:r≤ len) (hlen:len≤ I) (n:ℕ×ℕ):jointEnergyBudget s F.flow zX T 4 (max 0 (a-r-len)) (min T (b+len)) I n ≤
      ENNReal.ofReal (3468*s.E_cap):=by
  have hmono:=jointEnergyBudget_mono_interval (I:=I) s F.flow zX T 4 n
    (stable_source_enlargement (a:=a) (b:=b) (T:=T) hr hlen)
  refine hmono.trans ((ENNReal.le_tsum n).trans ?_)
  have hsum:=F.stable_small_jointBudget_uniform hs zX hI hab
  apply hsum.trans_eq
  rw [ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤3468)]
  norm_num
lemma PhaseFlowOn.closedEulerian_baseline_budget {s:Solution}
    {T M A P L a b massScale φ C p len I:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0 ≤ T)
    (zX:ReceiverCurve T) (B:ClosedConeBin) {S:Set Phase} (hS:IsCompact S)
    (np nf:ℕ) (hp:p=64*(2:ℝ)^np) (hφeq : φ=(2:ℝ)⁻¹^nf)
    (ha:0 ≤ a) (hb:b ≤ T) (hlen:0 < len) (hlenI:len≤ I) (hab:b-a≤ I)
    (hM:0 < M) (hA:0 ≤ A) (hP:0 < P) (hL:0 ≤ L)
    (hm:0 < massScale) (hφ : 0 < φ) (hφ1 : φ ≤ 1) (hconst:128 ≤ C)
    (hstable:2*len ≤ (C*(P/massScale)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2)
    (hqmin:p/128 ≤ B.qmin) (hqmax:B.qmax ≤ p/32)
    (hmq:massScale ≤ B.qmin) (hmw:massScale ≤ B.wmin)
    (hr:0 < B.rmin) (hrmax:0 ≤ B.rmax)
    (hd:B.dmax ≤ φ^2/32)
    (hDlo : φ^2/2 ≤ B.Dmin) (hDhi:B.Dmax ≤ 8*φ^2) (hw:4 ≤ φ*B.wmin)
    (HX:IncrementBootstrap (fun t=>(zX t).2) T M A P L)
    (HZ:∀ z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L):coneOccupation F.flow zX T s.f
      (closedBinEulerian F.flow zX T B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin))) ≤
      ENNReal.ofReal (35512320*B.rmax/p*(1+I/len))*
        ENNReal.ofReal s.E_cap:=by
  have hp0:0<p:=by rw [hp]; positivity
  have hI:0<I:=hlen.trans_le hlenI
  have hq0:0<B.qmin:=(div_pos hp0 (by norm_num)).trans_le hqmin
  by_cases hrad:B.rmax≤ len
  · have ho:=F.closedEulerian_stable_budget hs hT zX B hS np nf hp hφeq
      ha hb hlen hM hA hP hL hm hφ hφ1 hconst hstable hqmin hqmax hmq hmw
      hr hrmax hrad hd hDlo hDhi hw HX HZ hI
    have he:=F.stable_jointBudget_entry hs zX hI hab hrad hlenI (np,nf)
    have hbound:=ho.trans (mul_le_mul' le_rfl (add_le_add le_rfl
      (mul_le_mul' le_rfl he)))
    have heq:ENNReal.ofReal (40*B.rmax)/ENNReal.ofReal (p/256)*
        (ENNReal.ofReal s.E_cap+
          ENNReal.ofReal I/ENNReal.ofReal len*ENNReal.ofReal (3468*s.E_cap))=
        ENNReal.ofReal ((40*B.rmax)/(p/256)*(1+(I/len)*3468))*
          ENNReal.ofReal s.E_cap:=by
      rw [ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤3468)]
      rw [ENNReal.ofReal_mul (by positivity:0≤(40*B.rmax)/(p/256)),
        ENNReal.ofReal_div_of_pos (by positivity:0<p/256),
        ENNReal.ofReal_add (by norm_num) (by positivity),ENNReal.ofReal_one,
        ENNReal.ofReal_mul (by positivity:0≤ I/len),ENNReal.ofReal_div_of_pos hlen]
      ring
    rw [heq] at hbound
    apply hbound.trans
    apply mul_le_mul' _ le_rfl
    apply ENNReal.ofReal_le_ofReal
    have he:(40*B.rmax)/(p/256)*(1+I/len*3468)=
        10240*B.rmax/p*(1+I/len*3468):=by ring
    rw [he]
    have hh:1+I/len*3468≤3468*(1+I/len):=by linarith
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_eq (by ring)
  · have ho:=F.closedEulerian_crude_budget hs hT zX B hS (Icc_subset_Icc ha hb) hab hr.le hq0
    apply ho.trans
    apply mul_le_mul' _ le_rfl
    rw [←ENNReal.ofReal_div_of_pos hq0]
    apply ENNReal.ofReal_le_ofReal
    have hlenr:len≤ B.rmax:=(lt_of_not_ge hrad).le
    have hn:0≤ I+B.rmax:=by positivity
    calc
      (I+B.rmax)/B.qmin≤(I+B.rmax)/(p/128) :=
        div_le_div_of_nonneg_left hn (by positivity) hqmin
      _ ≤ (B.rmax*(1+I/len))/(p/128):=by
        apply div_le_div_of_nonneg_right _ (by positivity)
        have hi:I≤ B.rmax*(I/len):=by
          have hh:=mul_le_mul_of_nonneg_right hlenr (div_nonneg hI.le hlen.le)
          have he:len*(I/len)=I:=by field_simp
          rwa [he] at hh
        nlinarith
      _ ≤ 35512320*B.rmax/p*(1+I/len):=by
        have he:(B.rmax*(1+I/len))/(p/128)=128*B.rmax/p*(1+I/len):=by ring
        rw [he]
        gcongr
        norm_num
lemma angularMultiplierCLM_highband_transverse {w:ℝ} {W x:Vec}
    (hw:0<w) (hW:w/16 ≤ ‖W‖) :
    ‖angularMultiplierCLM w W x‖ ≤ 16*‖transverseProjection W x‖:=by
  have hρ : 0<‖W‖:=lt_of_lt_of_le (by positivity) hW
  rw [angularMultiplierCLM_apply,angularMultiplier,norm_smul,Real.norm_eq_abs,
    abs_of_pos (div_pos hw hρ)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hρ).mpr (by linarith)) (norm_nonneg _)
def coneReceiverJacobian (V:ℝ→Vec) (z:ConeCoordinate):ℝ :=
  (z.1-z.2.1)^2*(1-dot z.2.2.1 (velocity (V z.1)))
def coneFoot (X:ℝ→Vec) (z:ConeCoordinate):ℝ×Vec :=
  (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)
lemma measurable_coneFoot {X:ℝ→Vec} (hX:Measurable X):Measurable (coneFoot X):=by
  exact (measurable_fst.comp measurable_snd).prodMk
    ((hX.comp measurable_fst).sub ((measurable_fst.sub (measurable_fst.comp measurable_snd)).smul
      (measurable_subtype_coe.comp (measurable_snd.comp measurable_snd))))
lemma measurable_coneReceiverJacobian {V:ℝ→Vec} (hV:Measurable V):Measurable (coneReceiverJacobian V):=by
  exact ((measurable_fst.sub (measurable_fst.comp measurable_snd)).pow_const 2).mul
    (measurable_const.sub (continuous_dot.measurable.comp
      ((measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)).prodMk
        ((contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst)))))
lemma PhaseFlowOn.physicalBin_spatial_budget {s:Solution} {T a b:ℝ}
    (F:PhaseFlowOn s.E s.B T) (_hs:EnergyPrefix s T) (hT:0≤T)
    (zX:ReceiverCurve T) (C:ClosedConeBin) (k j:ℕ) (hJ:Icc a b⊆Icc 0 T)
    (hangle:∀D∈Icc C.Dmin C.Dmax,DyadicWindow k j (Real.sqrt (D/2)))
    {g:ℝ×Vec→ℝ≥0∞} (hg:Measurable g):let X:=fun t=>(prefixCurve T zX t).1
    let V:=fun t=>(prefixCurve T zX t).2
    (∫⁻ z:ConeCoordinate,ENNReal.ofReal (coneReceiverJacobian V z)*g (coneFoot X z)
      ∂physicalBinMeasure V C (Icc a b)) ≤
    ∫⁻ σ in Icc (max 0 (a-C.rmax)) (min T (b-C.rmin)),∫⁻ y:Vec,
      (arrivalAngularSet F.flow zX T k j).indicator g (σ,y):=by
  classical
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  let J':=Icc (max 0 (a-C.rmax)) (min T (b-C.rmin))
  let U:=arrivalAngularSet F.flow zX T k j
  let H:Set (ℝ×Vec):={p | p.1∈J'} ∩ U
  let G:=H.indicator g
  have hU:MeasurableSet U:=F.measurable_arrivalAngularSet zX k j
  have hH:MeasurableSet H:=(measurableSet_Icc.preimage measurable_fst).inter hU
  have hG:Measurable G:=hg.indicator hH
  have hα : Continuous (fun t=>prefixCurve T zX t) :=
    (zX.continuous_prefixCurve hT)
  have hX:Measurable X:=hα.fst.measurable
  have hV:Measurable V:=hα.snd.measurable
  let K:ConeCoordinate→ℝ≥0∞:=fun z=>ENNReal.ofReal (coneReceiverJacobian V z)*g (coneFoot X z)
  have hK:Measurable K:=(measurable_coneReceiverJacobian hV).ennreal_ofReal.mul
    (hg.comp (measurable_coneFoot hX))
  change (∫⁻z,K z ∂physicalBinMeasure V C (Icc a b))≤_
  rw [physicalBin_integral_eq_triangle hV C measurableSet_Icc hJ hK,
    ←lintegral_retarded_triangle_parameter sphereMeasure T
      (hK.indicator (measurableSet_physicalBinBase hV C measurableSet_Icc))]
  calc
    _ ≤ ∫⁻σ in Ioo (0:ℝ) T,∫⁻n:Sphere,∫⁻r in Ioo (0:ℝ) (T-σ),
        ENNReal.ofReal (r^2*(1-dot n.1 (velocity (zX (σ+r)).2)))*
          G (σ,(zX (σ+r)).1-r • n.1) ∂volume ∂sphereMeasure:=by
      apply setLIntegral_mono' measurableSet_Ioo
      intro σ hσ
      apply lintegral_mono
      intro n
      apply setLIntegral_mono' measurableSet_Ioo
      intro r hr
      have ht : σ+r∈Icc 0 T:=⟨by linarith [hσ.1,hr.1],by linarith [hr.2]⟩
      by_cases hz:(σ+r,σ,n)∈physicalBinBase V C (Icc a b)
      · rw [indicator_of_mem hz]
        have hσJ : σ∈J':=by
          refine ⟨max_le hσ.1.le ?_,le_min hσ.2.le ?_⟩
          · linarith [hz.1.1,hz.2.2.1.2]
          · linarith [hz.1.2,hz.2.2.1.1]
        have hdom:=F.arrival_polar_mem zX hσ hr n
        have htime:=F.arrival_polar_time zX hσ hr n
        have hdir:=F.arrival_polar_direction zX hσ hr n
        have hmem:(σ,(zX (σ+r)).1-r • n.1)∈U:=by
          apply Or.inl
          refine ⟨hdom,?_⟩
          rw [hdir,arrivalVelocity,htime]
          apply hangle
          simpa only [V,prefixCurve,prefixClamp_eq ht] using hz.2.2.2.2
        rw [show G (σ,(zX (σ+r)).1-r • n.1)=
          g (σ,(zX (σ+r)).1-r • n.1) from indicator_of_mem (show (σ,(zX (σ+r)).1-r • n.1)∈H from ⟨hσJ,hmem⟩) g]
        exact le_of_eq (by simp only [K,coneReceiverJacobian,coneFoot,X,V,prefixCurve,
          prefixClamp_eq ht,add_sub_cancel_left])
      · rw [indicator_of_notMem hz]
        exact zero_le
    _ = ∫⁻σ in Ioo (0:ℝ) T,∫⁻y in ball (zX T).1 (T-σ),G (σ,y):=by
      apply setLIntegral_congr_fun measurableSet_Ioo
      intro σ hσ
      exact (zX.receiver_polar_lintegral (Ioo_subset_Icc_self hσ)
        (hG.comp (measurable_const.prodMk measurable_id))).symm
    _ ≤ ∫⁻σ in Ioo (0:ℝ) T,∫⁻y:Vec,G (σ,y):=by
      apply lintegral_mono
      intro σ
      exact setLIntegral_le_lintegral _ _
    _ ≤ ∫⁻σ : ℝ,∫⁻y:Vec,G (σ,y):=setLIntegral_le_lintegral _ _
    _ = _:=by
      rw [←lintegral_indicator measurableSet_Icc]
      apply lintegral_congr
      intro σ
      by_cases hσ : σ∈J'
      · rw [indicator_of_mem hσ]
        apply lintegral_congr
        intro y
        change G (σ,y)=U.indicator g (σ,y)
        by_cases hy:(σ,y)∈U
        · simp only [G,indicator_of_mem (show (σ,y)∈H from ⟨hσ,hy⟩),indicator_of_mem hy]
        · simp only [G,indicator_of_notMem (show (σ,y)∉H from fun h=>hy h.2),indicator_of_notMem hy]
      · rw [indicator_of_notMem hσ]
        apply lintegral_eq_zero_of_ae_eq_zero
        apply ae_of_all
        intro y
        exact indicator_of_notMem (show (σ,y)∉H from fun h=>hσ h.1) g
def prefixConeMagnetic (s:Solution) (T:ℝ) (X:ℝ→Vec) (z:ConeCoordinate):ℝ :=
  ‖prefixField s.B T (coneFoot X z)‖
lemma EnergyPrefix.measurable_prefixConeMagnetic {s:Solution} {T:ℝ}
    (hs:EnergyPrefix s T) (hT:0≤T) {X:ℝ→Vec} (hX:Measurable X):Measurable (prefixConeMagnetic s T X) :=
  ((continuous_prefixField hs.B_smooth.continuousOn hT).measurable.comp
    (measurable_coneFoot hX)).norm
lemma PhaseFlowOn.physicalBin_magneticField {s:Solution} {T a b I φ : ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤T)
    (zX:ReceiverCurve T) (C:ClosedConeBin) (k j:ℕ) (hJ:Icc a b⊆Icc 0 T)
    (hI:0<I) (hD : φ^2/2≤C.Dmin)
    (hangle:∀D∈Icc C.Dmin C.Dmax,DyadicWindow k j (Real.sqrt (D/2))):let X:=fun t=>(prefixCurve T zX t).1
    let V:=fun t=>(prefixCurve T zX t).2
    (∫⁻z:ConeCoordinate,ENNReal.ofReal ((z.1-z.2.1)^2*φ^2*prefixConeMagnetic s T X z^2)
      ∂physicalBinMeasure V C (Icc a b)) ≤
    ENNReal.ofReal (2*I)*magneticFieldBudget s F.flow zX T k
      (max 0 (a-C.rmax)) (min T (b-C.rmin)) I j:=by
  classical
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  let J':=Icc (max 0 (a-C.rmax)) (min T (b-C.rmin))
  have hclip:J'⊆Icc 0 T:=fun _ h=>⟨(le_max_left _ _).trans h.1,h.2.trans (min_le_left _ _)⟩
  let g:ℝ×Vec→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖prefixField s.B T p‖^2)
  have hg:Measurable g:=((continuous_prefixField hs.B_smooth.continuousOn hT).measurable.norm.pow_const 2).ennreal_ofReal
  have ho:=F.physicalBin_spatial_budget hs hT zX C k j hJ hangle hg
  have hα : Continuous (fun t=>prefixCurve T zX t) :=
    (zX.continuous_prefixCurve hT)
  have hsp:(∫⁻σ in J',∫⁻y:Vec,(arrivalAngularSet F.flow zX T k j).indicator g (σ,y))=
      ENNReal.ofReal I*magneticFieldBudget s F.flow zX T k
        (max 0 (a-C.rmax)) (min T (b-C.rmin)) I j:=by
    rw [magneticFieldBudget,←mul_assoc,ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hI).ne'
      ENNReal.ofReal_ne_top,one_mul]
    apply setLIntegral_congr_fun measurableSet_Icc
    intro σ hσ
    apply lintegral_congr
    intro y
    by_cases hy:(σ,y)∈arrivalAngularSet F.flow zX T k j
    · simp only [indicator_of_mem hy,g,prefixField,prefixClamp_eq (hclip hσ)]
    · simp only [indicator_of_notMem hy]
  change (∫⁻z:ConeCoordinate,ENNReal.ofReal ((z.1-z.2.1)^2*φ^2*prefixConeMagnetic s T X z^2)
    ∂physicalBinMeasure V C (Icc a b))≤_
  calc
    _ ≤ ∫⁻z:ConeCoordinate,(2:ℝ≥0∞)*(ENNReal.ofReal (coneReceiverJacobian V z)*g (coneFoot X z))
        ∂physicalBinMeasure V C (Icc a b):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (measurableSet_physicalBinBase hα.snd.measurable C measurableSet_Icc)] with z hz
      have hDz : φ^2≤2*(1-dot z.2.2.1 (velocity (V z.1))):=by
        linarith [hD.trans hz.2.2.2.2.1]
      have hpos:0≤coneReceiverJacobian V z :=
        mul_nonneg (sq_nonneg _) (cone_denom_pos _ _ (sphere_norm _)).le
      rw [←ENNReal.ofReal_mul hpos]
      calc
        _ ≤ ENNReal.ofReal (2*(coneReceiverJacobian V z*‖prefixField s.B T (coneFoot X z)‖^2)):=by
          apply ENNReal.ofReal_le_ofReal
          change (z.1-z.2.1)^2*φ^2*prefixConeMagnetic s T X z^2≤
            2*((z.1-z.2.1)^2*(1-dot z.2.2.1 (velocity (V z.1)))*prefixConeMagnetic s T X z^2)
          nlinarith [mul_le_mul_of_nonneg_left hDz (mul_nonneg (sq_nonneg (z.1-z.2.1))
            (sq_nonneg (prefixConeMagnetic s T X z)))]
        _ = _:=by rw [ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤2)]; norm_num
    _ = (2:ℝ≥0∞)*(∫⁻z:ConeCoordinate,ENNReal.ofReal (coneReceiverJacobian V z)*g (coneFoot X z)
        ∂physicalBinMeasure V C (Icc a b)):=lintegral_const_mul' _ _ (by norm_num)
    _ ≤ (2:ℝ≥0∞)*(ENNReal.ofReal I*magneticFieldBudget s F.flow zX T k
        (max 0 (a-C.rmax)) (min T (b-C.rmin)) I j) :=
      mul_le_mul' le_rfl (ho.trans_eq hsp)
    _ = _:=by rw [ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤2)]; norm_num; ring
lemma Admissible.uniform_actual_magnetic_Cauchy {d:Datum} (hd₀ : Admissible d):∃ C₀ : ℝ,0≤C₀ ∧ ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤T → (∀ z,s.f (0,z)=d.f₀ z) → ∀ (zX:ReceiverCurve T) (C:ClosedConeBin) (S:Set Phase)
      (a b I P θ φ σ : ℝ) (k j:ℕ),IsCompact S →
      tsupport (fun z=>s.f (0,z))⊆S → Icc a b⊆Icc 0 T →
      0<I → 0<P → 0≤θ → 0≤φ → 0≤σ → 0<C.rmin → 0<C.Dmin → φ^2/2≤C.Dmin →
      C.qmax≤P → C.dmax≤8*θ^2 → C.Dmax≤8*φ^2 → C.emax≤8*σ^2 →
      (∀ D∈Icc C.Dmin C.Dmax,DyadicWindow k j (Real.sqrt (D/2))) →
      let X:ℝ → Vec:=fun t=>(prefixCurve T zX t).1
      let V:ℝ → Vec:=fun t=>(prefixCurve T zX t).2
      let N:ConeCoordinate → ℝ≥0∞:=fun z=>physicalBinDensity s X V C z.1 z.2.1 z.2.2
      let D:=ENNReal.ofReal (128*C₀*P^3*(min θ σ)^2)
      let M:=coneOccupation F.flow zX T s.f
        (closedBinEulerian F.flow zX T C S a b (max 0 (a-C.rmax)) (min T (b-C.rmin))) /
          ENNReal.ofReal (C.rmin^2*C.Dmin)
      (∫⁻ z:ConeCoordinate,ENNReal.ofReal (z.1-z.2.1) * ENNReal.ofReal φ *
        ENNReal.ofReal (prefixConeMagnetic s T X z) * N z ∂physicalBinMeasure V C (Icc a b)) ≤
      (ENNReal.ofReal (2*I) * magneticFieldBudget s F.flow zX T k
          (max 0 (a-C.rmax)) (min T (b-C.rmin)) I j)^(1/2:ℝ) *
        (min (D^2*(volume (Icc a b)*ENNReal.ofReal (C.rmax-C.rmin)*ENNReal.ofReal (384*φ^2)))
          (D*M))^(1/2:ℝ):=by
  obtain ⟨C₀,hC₀,hbound⟩:=hd₀.uniform_physicalBinDensity_constant
  refine ⟨C₀,hC₀,?_⟩
  intro s T F hs hT h0 zX C S a b I P θ φ σ k j hS hS0 hJ hI hP hθ hφ hσ hR hD hDlow hq hd hDmax he hangle
  dsimp only
  let X:ℝ → Vec:=fun t=>(prefixCurve T zX t).1
  let V:ℝ → Vec:=fun t=>(prefixCurve T zX t).2
  let N:ConeCoordinate → ℝ≥0∞:=fun z=>physicalBinDensity s X V C z.1 z.2.1 z.2.2
  let μ:=physicalBinMeasure V C (Icc a b)
  have hα : Continuous (fun t=>prefixCurve T zX t) :=
    (zX.continuous_prefixCurve hT)
  have hX:Measurable X:=hα.fst.measurable
  have hV:Measurable V:=hα.snd.measurable
  have hN:AEMeasurable N μ :=
    physicalBinDensity_aemeasurable hs hT hX hV C measurableSet_Icc hJ
  have hG:=hs.measurable_prefixConeMagnetic hT hX
  have hW:AEMeasurable (fun z:ConeCoordinate=>ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal φ*
      ENNReal.ofReal (prefixConeMagnetic s T X z)) μ :=
    ((measurable_fst.sub (measurable_fst.comp measurable_snd)).ennreal_ofReal.mul_const (ENNReal.ofReal φ) |>.mul hG.ennreal_ofReal).aemeasurable
  apply lintegral_product_bound_two μ hW hN
  · have hfield:=F.physicalBin_magneticField hs hT zX C k j hJ hI hDlow hangle
    apply le_trans _ hfield
    apply le_of_eq
    apply lintegral_congr_ae
    apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc)
    intro z hz
    have hr:0≤z.1-z.2.1:=sub_nonneg.mpr hz.2.1.2
    have hg:0≤prefixConeMagnetic s T X z:=norm_nonneg _
    dsimp only
    rw [mul_pow,mul_pow,←ENNReal.ofReal_pow hr,←ENNReal.ofReal_pow hφ,
      ←ENNReal.ofReal_pow hg,←ENNReal.ofReal_mul (sq_nonneg _),
      ←ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
  · apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc)
    intro z hz
    exact hbound s T F hs h0 X V C z.1 z.2.1 z.2.2 P θ σ
      ⟨hz.2.1.1,hz.2.1.2.trans (hJ hz.1).2⟩ hP.le hθ hσ hq hd he
  · have hmass:=F.physicalBin_weighted_occupation hs hT zX C hS hS0 hJ hR.le hD.le
    have hμ : physicalBinMeasure (fun t=>(zX t).2) C (Icc a b) = μ:=by
      unfold μ physicalBinMeasure V
      rw [physicalBinBase_prefix zX C hJ]
    rw [hμ] at hmass
    have hne:ENNReal.ofReal (C.rmin^2*C.Dmin)≠0:=(ENNReal.ofReal_pos.mpr (by positivity)).ne'
    apply (ENNReal.le_div_iff_mul_le (Or.inl hne) (Or.inl ENNReal.ofReal_ne_top)).mpr
    rw [mul_comm]
    convert hmass using 1
    congr 1
    apply lintegral_congr_ae
    apply ae_restrict_of_forall_mem (measurableSet_physicalBinBase hV C measurableSet_Icc)
    intro z hz
    simp only [N,X,V,physicalBinDensity,prefixCurve,prefixClamp_eq (hJ hz.1)]
  · exact physicalBinMeasure_volume hV C measurableSet_Icc hφ hDmax
lemma projected_source_direct_bin_bound {r w p θ φ : ℝ} (n W v E B:Vec)
    (hr:0<r) (hw:0<w) (hW:w/16≤‖W‖) (hn : ‖n‖=1)
    (hp:0<p) (hθ : 0<θ) (hq:p≤ q v)
    (hdlo : θ^2/2≤1-dot n (velocity v)) (hDhi:1-dot n (velocity W)≤8*φ^2) :
    ‖angularMultiplierCLM w W (forceSourceKernel r n (velocity W) v
      (fderiv ℝ velocity v (E+cross (velocity v) B)))‖≤
      (3840*φ^2/(r*p))*(goodField E B n/θ^2+‖B‖):=by
  let d:=1-dot n (velocity v)
  let D:=1-dot n (velocity W)
  have hd:0<d:=cone_denom_pos v n hn
  have hD:0<D:=cone_denom_pos W n hn
  have hG:0≤ goodField E B n:=add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hprim:=angularMultiplierCLM_highband_transverse
    (x:=forceSourceKernel r n (velocity W) v (fderiv ℝ velocity v (E+cross (velocity v) B))) hw hW
  have hsrc:=transverse_forceSourceKernel_bound r n W v E B hr hn
  change _ ≤ (15*D)/(r*q v*d)*(goodField E B n+d*‖B‖) at hsrc
  have hc:240*D/(r*q v)≤1920*φ^2/(r*p):=by
    calc
      240*D/(r*q v)≤240*(8*φ^2)/(r*p):=by gcongr
      _ = _:=by ring
  have hg:goodField E B n/d≤2*(goodField E B n/θ^2):=by
    calc
      goodField E B n/d≤ goodField E B n/(θ^2/2):=by gcongr
      _ = _:=by ring
  calc
    _ ≤ 16*((15*D)/(r*q v*d)*(goodField E B n+d*‖B‖)) :=
      hprim.trans (mul_le_mul_of_nonneg_left hsrc (by norm_num))
    _ = (240*D/(r*q v))*(goodField E B n/d+‖B‖):=by field_simp; ring
    _ ≤ (1920*φ^2/(r*p))*(2*(goodField E B n/θ^2+‖B‖)):=by
      apply mul_le_mul hc _ (by positivity) (by positivity)
      linarith [norm_nonneg B]
    _ = _:=by ring
lemma projected_source_cutoff_bin_bound {C T r f w p θ φ : ℝ} {n v W E B:Vec}
    (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (hn : ‖n‖=1) (hw:0<w) (hW:w/16≤‖W‖) (hr:0<r) (hf:0≤ f)
    (hp:0<p) (hθ : 0<θ) (hq:p≤ q v)
    (hdlo : θ^2/2≤1-dot n (velocity v)) (hDhi:1-dot n (velocity W)≤8*φ^2)
    (hsmall:1-dot n (velocity v)≤1-dot n (velocity W)) (Q:Set (Fin 4→ℕ)) :
    ‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*
      fderiv ℝ (stateCutoff T Q) (r,n,v,W)
        (cutoffSourceTangent (E+cross (velocity v) B))) •
      angularMultiplierCLM w W (signedPrimitive (velocity W) (velocity v) n)‖ ≤
      (94080000*C*φ^2/(r*p))*(goodField E B n/θ^2+‖B‖)*f:=by
  let d:=1-dot n (velocity v)
  let D:=1-dot n (velocity W)
  have hd:0<d:=cone_denom_pos v n hn
  have hD:0<D:=cone_denom_pos W n hn
  have hG:0≤ goodField E B n:=add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hb:=projected_source_cutoff_cost (T:=T) (E:=E) (B:=B) hC0 hC hn hw hW hr hf hsmall Q
  change _≤5880000*C*(f/r)*((Real.sqrt (D/2))^2/q v)*
    (goodField E B n/(Real.sqrt (d/2))^2+‖B‖) at hb
  rw [Real.sq_sqrt (by positivity:0≤ D/2),Real.sq_sqrt (by positivity:0≤ d/2)] at hb
  have hc:(D/2)/q v≤4*φ^2/p:=by
    calc
      (D/2)/q v≤((8*φ^2)/2)/p:=by gcongr
      _ = _:=by ring
  have hg:goodField E B n/(d/2)≤4*(goodField E B n/θ^2):=by
    calc
      goodField E B n/(d/2)≤ goodField E B n/((θ^2/2)/2):=by gcongr
      _ = _:=by ring
  calc
    _ ≤ 5880000*C*(f/r)*((D/2)/q v)*(goodField E B n/(d/2)+‖B‖):=hb
    _ ≤ 5880000*C*(f/r)*(4*φ^2/p)*(4*(goodField E B n/θ^2+‖B‖)):=by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hc (by positivity)) _ (by positivity) (by positivity)
      linarith [norm_nonneg B]
    _ = _:=by ring
lemma projected_source_combined_bin_bound {C T r f w p θ φ : ℝ} {n v W E B:Vec}
    (hC0:0≤ C) (hC:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ C)
    (hn : ‖n‖=1) (hw:0<w) (hW:w/16≤‖W‖) (hr:0<r) (hf:0≤ f)
    (hp:0<p) (hθ : 0<θ) (hq:p≤ q v)
    (hdlo : θ^2/2≤1-dot n (velocity v)) (hDhi:1-dot n (velocity W)≤8*φ^2)
    (hsmall:1-dot n (velocity v)≤1-dot n (velocity W)) (Q:Set (Fin 4→ℕ)) :
    ‖f • angularMultiplierCLM w W (forceSourceKernel r n (velocity W) v
      (fderiv ℝ velocity v (E+cross (velocity v) B)))‖+
    ‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*
      fderiv ℝ (stateCutoff T Q) (r,n,v,W)
        (cutoffSourceTangent (E+cross (velocity v) B))) •
      angularMultiplierCLM w W (signedPrimitive (velocity W) (velocity v) n)‖ ≤
      ((3840+94080000*C)*φ^2/(r*p))*(goodField E B n/θ^2+‖B‖)*f:=by
  have hdir:=projected_source_direct_bin_bound n W v E B hr hw hW hn hp hθ hq hdlo hDhi
  have hcut:=projected_source_cutoff_bin_bound (T:=T) (E:=E) (B:=B) hC0 hC hn hw hW hr hf hp hθ hq hdlo hDhi hsmall Q
  rw [norm_smul,Real.norm_of_nonneg hf]
  exact (add_le_add (mul_le_mul_of_nonneg_left hdir hf) hcut).trans_eq (by ring)
def physicalProjectedSourceDensity (s:Solution) (X V:ℝ→Vec)
    (C:ClosedConeBin) (T w:ℝ) (Q:Set (Fin 4→ℕ)) (z:ConeCoordinate):ℝ≥0∞ :=
  ENNReal.ofReal ((z.1-z.2.1)^2) *
    ∫⁻v in coneBinMomentumSet C z.2.2.1 (velocity (V z.1)),
      let r:=z.1-z.2.1
      let n:=z.2.2.1
      let W:=V z.1
      let y:=X z.1-r • n
      let f:=s.f (z.2.1,(y,v))
      let K:=s.E (z.2.1,y)+cross (velocity v) (s.B (z.2.1,y))
      ENNReal.ofReal (‖f • angularMultiplierCLM w W
        (forceSourceKernel r n (velocity W) v (fderiv ℝ velocity v K))‖+
        ‖(f*(1-dot n (velocity W))/(r*(1-dot n (velocity v)))*
          fderiv ℝ (stateCutoff T Q) (r,n,v,W) (cutoffSourceTangent K)) •
          angularMultiplierCLM w W (signedPrimitive (velocity W) (velocity v) n)‖)
lemma physicalProjectedSourceDensity_bound {s:Solution} {X V:ℝ→Vec}
    {C:ClosedConeBin} {T w p θ φ c:ℝ} {z:ConeCoordinate} (Q:Set (Fin 4→ℕ))
    (hc:0≤ c) (hcut:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ c)
    (hw:0<w) (hW:w/16≤‖V z.1‖) (hr:0<z.1-z.2.1) (hp:0<p) (hθ : 0<θ)
    (hq:p≤ C.qmin) (hd : θ^2/2≤ C.dmin)
    (hD:1-dot z.2.2.1 (velocity (V z.1))≤8*φ^2)
    (hsmall:C.dmax≤1-dot z.2.2.1 (velocity (V z.1)))
    (hf:∀v,0 ≤ s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))):physicalProjectedSourceDensity s X V C T w Q z ≤
      ENNReal.ofReal (((3840+94080000*c)*φ^2/p)*(z.1-z.2.1)*
        (goodField (s.E (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1))
          (s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1/θ^2+
          ‖s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)‖))*
        physicalBinDensity s X V C z.1 z.2.1 z.2.2:=by
  let G:=goodField (s.E (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1))
    (s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1
  let b:=‖s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)‖
  have hG:0≤ G:=add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hb:0≤ b:=norm_nonneg _
  unfold physicalProjectedSourceDensity
  calc
    _ ≤ ENNReal.ofReal ((z.1-z.2.1)^2) *
        ∫⁻v in coneBinMomentumSet C z.2.2.1 (velocity (V z.1)),
          ENNReal.ofReal (((3840+94080000*c)*φ^2/((z.1-z.2.1)*p))*(G/θ^2+b))*
            ENNReal.ofReal (s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))):=by
      apply mul_le_mul' le_rfl
      apply setLIntegral_mono' (measurableSet_coneBinMomentumSet _ _ _)
      intro v hv
      rw [←ENNReal.ofReal_mul (by positivity:0≤((3840+94080000*c)*φ^2/((z.1-z.2.1)*p))*(G/θ^2+b))]
      exact ENNReal.ofReal_le_ofReal (projected_source_combined_bin_bound hc hcut (sphere_norm _)
        hw hW hr (hf v) hp hθ (hq.trans hv.1.1) (hd.trans hv.2.1.1) hD
        (hv.2.1.2.trans hsmall) Q)
    _ = _:=by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,←mul_assoc,
        ←ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1
      congr 1
      field_simp [hr.ne']
      rfl
lemma physicalProjectedSource_integral_bound {s:Solution} {T:ℝ}
    (hs:EnergyPrefix s T) (hT:0≤ T) {X V:ℝ→Vec}
    (hX:Measurable X) (hV:Measurable V) (B:ClosedConeBin)
    {J:Set ℝ} (hJ:MeasurableSet J) (hJT:J⊆Icc 0 T) {w p θ φ c:ℝ}
    (Q:Set (Fin 4→ℕ)) (hc:0≤ c)
    (hcut:∀k:ℕ,∀x:ℝ,|x*deriv (dyadicFactor k) x|≤ c)
    (hw:0<w) (hp:0<p) (hθ : 0<θ) (hφ : 0<φ)
    (hr:0<B.rmin) (hq:p≤ B.qmin) (hdlo : θ^2/2≤ B.dmin)
    (hDhi:B.Dmax≤8*φ^2) (hsmall:B.dmax≤ B.Dmin)
    (hband:∀t∈J,w/16≤‖V t‖):(∫⁻z:ConeCoordinate,physicalProjectedSourceDensity s X V B T w Q z ∂physicalBinMeasure V B J)≤
      ENNReal.ofReal ((3840+94080000*c)*φ^2/(p*θ^2))*(∫⁻z:ConeCoordinate,
        ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal (prefixConeGood s T X z)*
          physicalBinDensity s X V B z.1 z.2.1 z.2.2 ∂physicalBinMeasure V B J)+
      ENNReal.ofReal ((3840+94080000*c)*φ/p)*(∫⁻z:ConeCoordinate,
        ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal φ*ENNReal.ofReal (prefixConeMagnetic s T X z)*
          physicalBinDensity s X V B z.1 z.2.1 z.2.2 ∂physicalBinMeasure V B J):=by
  have hN:=physicalBinDensity_aemeasurable hs hT hX hV B hJ hJT
  have hG:=hs.measurable_prefixConeGood hT hX
  have hR:Measurable (fun z:ConeCoordinate=>ENNReal.ofReal (z.1-z.2.1)) :=
    (measurable_fst.sub (measurable_fst.comp measurable_snd)).ennreal_ofReal
  have hb:(∫⁻z:ConeCoordinate,physicalProjectedSourceDensity s X V B T w Q z ∂physicalBinMeasure V B J)≤
      ∫⁻z:ConeCoordinate,
        ENNReal.ofReal ((3840+94080000*c)*φ^2/(p*θ^2))*(ENNReal.ofReal (z.1-z.2.1)*
          ENNReal.ofReal (prefixConeGood s T X z)*physicalBinDensity s X V B z.1 z.2.1 z.2.2)+
        ENNReal.ofReal ((3840+94080000*c)*φ/p)*(ENNReal.ofReal (z.1-z.2.1)*ENNReal.ofReal φ*
          ENNReal.ofReal (prefixConeMagnetic s T X z)*physicalBinDensity s X V B z.1 z.2.1 z.2.2)
          ∂physicalBinMeasure V B J:=by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (measurableSet_physicalBinBase hV B hJ)] with z hz
    have hzT:z.2.1∈Icc 0 T:=⟨hz.2.1.1,hz.2.1.2.trans (hJT hz.1).2⟩
    have hrz:0<z.1-z.2.1:=hr.trans_le hz.2.2.1.1
    have hb:=physicalProjectedSourceDensity_bound (X:=X) (T:=T) Q hc hcut hw (hband z.1 hz.1)
      hrz hp hθ hq hdlo (hz.2.2.2.2.2.trans hDhi) (hsmall.trans hz.2.2.2.2.1)
      (fun v=>hs.nonnegative _ hzT _)
    apply hb.trans_eq
    let G:=prefixConeGood s T X z
    let b:=prefixConeMagnetic s T X z
    have hG0:0≤ G:=add_nonneg (norm_nonneg _) (abs_nonneg _)
    have hb0:0≤ b:=norm_nonneg _
    have heG:goodField (s.E (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1))
        (s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)) z.2.2.1=G:=by
      simp [G,prefixConeGood,prefixField,prefixClamp_eq hzT]
    have heb : ‖s.B (z.2.1,X z.1-(z.1-z.2.1) • z.2.2.1)‖=b:=by
      simp [b,prefixConeMagnetic,coneFoot,prefixField,prefixClamp_eq hzT]
    rw [heG,heb]
    have he:((3840+94080000*c)*φ^2/p)*(z.1-z.2.1)*(G/θ^2+b)=
        ((3840+94080000*c)*φ^2/(p*θ^2))*((z.1-z.2.1)*G)+
          ((3840+94080000*c)*φ/p)*((z.1-z.2.1)*φ*b):=by ring
    rw [he,ENNReal.ofReal_add (by positivity) (by positivity),add_mul]
    simp only [ENNReal.ofReal_mul (by positivity:0≤(3840+94080000*c)*φ^2/(p*θ^2)),
      ENNReal.ofReal_mul (by positivity:0≤(3840+94080000*c)*φ/p),
      ENNReal.ofReal_mul (mul_nonneg hrz.le hφ.le),ENNReal.ofReal_mul hrz.le]
    dsimp only [G,b]
    ac_rfl
  refine hb.trans_eq ?_
  have hMG:AEMeasurable (fun z:ConeCoordinate=>
      ENNReal.ofReal ((3840+94080000*c)*φ^2/(p*θ^2))*(ENNReal.ofReal (z.1-z.2.1)*
          ENNReal.ofReal (prefixConeGood s T X z)*physicalBinDensity s X V B z.1 z.2.1 z.2.2))
      (physicalBinMeasure V B J):=by
    simpa only [Pi.mul_apply] using (((hR.mul hG.ennreal_ofReal).aemeasurable.mul hN).const_mul
      (ENNReal.ofReal ((3840+94080000*c)*φ^2/(p*θ^2))))
  rw [lintegral_add_left' hMG,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
lemma Admissible.projected_source_two_budget_bound {d:Datum} (hd₀ : Admissible d):∃ Cg Cb c:ℝ,0≤ Cg ∧ 0≤ Cb ∧ 0≤ c ∧
    ∀ (s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤ T → (∀z,s.f (0,z)=d.f₀ z) →
    ∀ (zX:ReceiverCurve T) (B:ClosedConeBin) (S:Set Phase) (Q:Set (Fin 4→ℕ))
      (a b I w p P θ φ σ : ℝ) (k j:ℕ),IsCompact S →
      tsupport (fun z=>s.f (0,z))⊆S → Icc a b⊆Icc 0 T →
      0<I → 0<w → 0<p → 0<P → 0<θ → 0<φ → 0≤σ → 0<B.rmin → 0<B.Dmin →
      p≤ B.qmin → B.qmax≤ P → θ^2/2≤ B.dmin → B.dmax≤8*θ^2 →
      φ^2/2≤ B.Dmin → B.Dmax≤8*φ^2 → B.emax≤8*σ^2 → B.dmax≤ B.Dmin →
      (∀D∈Icc B.Dmin B.Dmax,DyadicWindow k j (Real.sqrt (D/2))) →
      (∀t∈Icc a b,w/16≤‖(prefixCurve T zX t).2‖) →
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let M:=coneOccupation F.flow zX T s.f
        (closedBinEulerian F.flow zX T B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin))) /
          ENNReal.ofReal (B.rmin^2*B.Dmin)
      let H:=volume (Icc a b)*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2)
      let Dg:=ENNReal.ofReal (128*Cg*P^3*(min θ σ)^2)
      let Db:=ENNReal.ofReal (128*Cb*P^3*(min θ σ)^2)
      (∫⁻z:ConeCoordinate,physicalProjectedSourceDensity s X V B T w Q z ∂physicalBinMeasure V B (Icc a b))≤
        ENNReal.ofReal ((3840+94080000*c)*φ^2/(p*θ^2))*
          ((ENNReal.ofReal I*goodFieldBudget s X (fun t=>velocity (V t)) k a b I j)^(1/2:ℝ)*
            (min (Dg^2*H) (Dg*M))^(1/2:ℝ))+
        ENNReal.ofReal ((3840+94080000*c)*φ/p)*
          ((ENNReal.ofReal (2*I)*magneticFieldBudget s F.flow zX T k
            (max 0 (a-B.rmax)) (min T (b-B.rmin)) I j)^(1/2:ℝ)*
            (min (Db^2*H) (Db*M))^(1/2:ℝ)):=by
  obtain ⟨Cg,hCg,hgood⟩:=hd₀.uniform_actual_bin_Cauchy
  obtain ⟨Cb,hCb,hmag⟩:=hd₀.uniform_actual_magnetic_Cauchy
  obtain ⟨c,hc,hcut⟩:=dyadicFactor_log_derivative_bound
  refine ⟨Cg,Cb,c,hCg,hCb,hc,?_⟩
  intro s T F hs hT h0 zX B S Q a b I w p P θ φ σ k j hS hS0 hJ hI hw hp hP hθ hφ hσ
    hR hD hqlo hqhi hdlo hdhi hDlo hDhi he hsmall hangle hband
  dsimp only
  have hα : Continuous (fun t=>prefixCurve T zX t) :=
    (zX.continuous_prefixCurve hT)
  have hb:=physicalProjectedSource_integral_bound hs hT hα.fst.measurable hα.snd.measurable B
    measurableSet_Icc hJ Q hc hcut hw hp hθ hφ hR hqlo hdlo hDhi hsmall hband
  exact hb.trans (add_le_add
    (mul_le_mul' le_rfl (hgood s T F hs hT h0 zX B S a b I P θ φ σ k j hS hS0 hJ
      hI hP hθ.le hφ.le hσ hR hD hqhi hdhi hDhi he hangle))
    (mul_le_mul' le_rfl (hmag s T F hs hT h0 zX B S a b I P θ φ σ k j hS hS0 hJ
      hI hP hθ.le hφ.le hσ hR hD hDlo hqhi hdhi hDhi he hangle)))
lemma source_angle_coordinate_lower (v n:Vec) (hn:‖n‖=1):1/2≤q v*Real.sqrt ((1-dot n (velocity v))/2):=by
 have hq:=q_pos v
 have hv:=norm_velocity_lt_one v
 have hdot:=dot_le_norm n (velocity v)
 rw [hn,one_mul] at hdot
 have hs:=velocity_self v
 rw [dot_self] at hs
 have hinv:(q v)^2*((q v)⁻¹)^2=1:=by field_simp
 have hd:((q v)⁻¹)^2≤2*(1-dot n (velocity v)):=by
  nlinarith [sq_nonneg (1-‖velocity v‖)]
 have hdq:=mul_le_mul_of_nonneg_left hd (sq_nonneg (q v))
 rw [hinv] at hdq
 have hroot:=Real.sq_sqrt (div_nonneg (cone_denom_pos v n hn).le (by norm_num:(0:ℝ)≤2))
 have hp:0≤q v*Real.sqrt ((1-dot n (velocity v))/2):=by positivity
 have hsq:1≤4*(q v*Real.sqrt ((1-dot n (velocity v))/2))^2:=by
  nlinarith [sq_nonneg (q v)]
 nlinarith
def sourceForceConeKernel (s:Solution) (α : Phase→ℝ→Phase) (zX:ℝ → Phase)
    (p:ConeKernelState):Vec :=
  normalisedSignedForce (p.1.1-p.1.2) (velocity (zX p.1.1).2)
    (velocity p.2.2.2) p.2.1 (sourceAcceleration s (p.1.2,p.2.2))
lemma product_le_min_scale {P p w:ℝ} (hp:0≤p) (hw:0≤w) (hpP:p≤P) (hwP:w≤P):w*p≤P*min p w:=by
  rcases le_total p w with h|h
  · rw [min_eq_left h]
    exact mul_le_mul_of_nonneg_right hwP hp
  · rw [min_eq_right h]
    calc w*p≤w*P:=mul_le_mul_of_nonneg_left hpP hw
         _ = P*w:=by ring
lemma sqrt_div_stabilityLength {P C M A p w φ I:ℝ} (hP:0≤P) (hC:0≤C) (hM:0≤M) (hp:0≤p) (hw:0≤w) (hφ:0≤φ) (hI:0≤I):Real.sqrt (I/stabilityLength P C M A p w φ)= Real.sqrt I*stabilityRate P C M A p w φ:=by
 rw [div_stabilityLength,Real.sqrt_mul hI,Real.sqrt_sq]
 unfold stabilityRate
 positivity
lemma measurableSet_coneMomentumFiber {V:ℝ→Vec} (hV:Measurable V) (B:ClosedConeBin):MeasurableSet {p:ConeCoordinate×Vec | p.2∈coneBinMomentumSet B p.1.2.2.1 (velocity (V p.1.1))}:=by
 have hn:Measurable (fun p:ConeCoordinate×Vec=>p.1.2.2.1) :=
  measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
 have hv:Measurable (fun p:ConeCoordinate×Vec=>velocity p.2) :=
  (contDiff_velocity (k:=0)).continuous.measurable.comp measurable_snd
 have ha:Measurable (fun p:ConeCoordinate×Vec=>velocity (V p.1.1)) :=
  (contDiff_velocity (k:=0)).continuous.measurable.comp (hV.comp measurable_fst.fst)
 exact (measurableSet_Icc.preimage ((contDiff_q (k:=0)).continuous.measurable.comp measurable_snd)).inter
  ((measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp (hn.prodMk hv)))).inter
   (measurableSet_Icc.preimage (measurable_const.sub (continuous_dot.measurable.comp (ha.prodMk hv)))))
def physicalBinPhaseSet (V:ℝ→Vec) (B:ClosedConeBin) (J:Set ℝ):Set TrianglePhase :=
 {p | p.1∈physicalBinBase V B J ∧ p.2∈coneBinMomentumSet B p.1.2.2.1 (velocity (V p.1.1))}
lemma measurableSet_physicalBinPhaseSet {V:ℝ→Vec} (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J):MeasurableSet (physicalBinPhaseSet V B J) :=
 ((measurableSet_physicalBinBase hV B hJ).preimage measurable_fst).inter
  (measurableSet_coneMomentumFiber hV B)
lemma physicalBinPhase_integral {V:ℝ→Vec} (hV:Measurable V) (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J) {g:TrianglePhase→ℝ≥0∞} (hg:Measurable g):(∫⁻p in physicalBinPhaseSet V B J,g p ∂trianglePhaseMeasure)= ∫⁻z:ConeCoordinate,∫⁻v in coneBinMomentumSet B z.2.2.1 (velocity (V z.1)),g (z,v) ∂volume ∂physicalBinMeasure V B J:=by
  classical
  rw [←lintegral_indicator (measurableSet_physicalBinPhaseSet hV B hJ)]
  rw [trianglePhaseMeasure,lintegral_prod _ (hg.indicator (measurableSet_physicalBinPhaseSet hV B hJ)).aemeasurable]
  rw [physicalBinMeasure,←lintegral_indicator (measurableSet_physicalBinBase hV B hJ)]
  apply lintegral_congr
  intro z
  by_cases hz:z∈physicalBinBase V B J
  · rw [indicator_of_mem hz,←lintegral_indicator (measurableSet_coneBinMomentumSet B _ _)]
    apply lintegral_congr
    intro v
    by_cases hv:v∈coneBinMomentumSet B z.2.2.1 (velocity (V z.1))
    · rw [indicator_of_mem (show (z,v)∈physicalBinPhaseSet V B J from ⟨hz,hv⟩),indicator_of_mem hv]
    · rw [indicator_of_notMem (show (z,v)∉physicalBinPhaseSet V B J from fun h=>hv h.2),indicator_of_notMem hv]
  · rw [indicator_of_notMem hz]
    apply lintegral_eq_zero_of_ae_eq_zero
    exact ae_of_all _ (fun v=>indicator_of_notMem (show (z,v)∉physicalBinPhaseSet V B J from fun h=>hz h.1) _)
lemma physicalBinPhase_cover_lintegral {V:ℝ→Vec} (hV:Measurable V)
    {J:Set ℝ} (hJ:MeasurableSet J) (T w:ℝ) (R:Set (Fin 4→ℕ))
    {g:TrianglePhase→ℝ≥0∞} (hg:Measurable g)
    (hcover:∀p,g p≠0→∃k∈R,p∈physicalBinPhaseSet V (representativeClosedBin T w k) J):(∫⁻p,g p ∂trianglePhaseMeasure)≤
      ∑'k:Fin 4→ℕ,R.indicator (fun k=>
        ∫⁻z:ConeCoordinate,∫⁻v in coneBinMomentumSet (representativeClosedBin T w k)
          z.2.2.1 (velocity (V z.1)),g (z,v) ∂volume
          ∂physicalBinMeasure V (representativeClosedBin T w k) J) k:=by
  classical
  let f:(Fin 4→ℕ)→TrianglePhase→ℝ≥0∞:=fun k=>
    if k∈R then (physicalBinPhaseSet V (representativeClosedBin T w k) J).indicator g else 0
  have hm (k:Fin 4→ℕ):Measurable (f k):=by
    dsimp only [f]
    split_ifs
    · exact hg.indicator (measurableSet_physicalBinPhaseSet hV _ hJ)
    · exact measurable_const
  calc
    _ ≤ ∫⁻p,∑'k:Fin 4→ℕ,f k p ∂trianglePhaseMeasure:=by
      apply lintegral_mono
      intro p
      by_cases hp:g p=0
      · rw [hp]; exact bot_le
      · obtain ⟨k,hk,hpk⟩:=hcover p hp
        calc
          _ = f k p:=by simp only [f,ite_eq_left hk,indicator_of_mem hpk]
          _ ≤ _:=ENNReal.le_tsum (f:=fun index=>f index p) k
    _ = ∑'k:Fin 4→ℕ,∫⁻p,f k p ∂trianglePhaseMeasure:=lintegral_tsum (fun k=>(hm k).aemeasurable)
    _ = _:=by
      apply tsum_congr
      intro k
      by_cases hk:k∈R
      · simp only [f,ite_eq_left hk,indicator_of_mem hk]
        rw [lintegral_indicator (measurableSet_physicalBinPhaseSet hV _ hJ),physicalBinPhase_integral hV _ hJ hg]
      · simp only [f,ite_eq_right hk,Pi.zero_apply,lintegral_zero,indicator_of_notMem hk]
lemma PhaseFlowOn.triangleConeKernel_measurable_interior {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T)
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelInterior T)):Measurable (triangleConeKernel s F.flow zX T A):=by
  classical
  have hS:=F.triangleKernelState_continuousOn zX
  have hSA:=hA.comp hS (fun _ hp=>⟨triangleKernelState_mem _ _ hp,hp.2.2⟩)
  have hSf:=hs.f_smooth.continuousOn.comp (hS.fst.snd.prodMk hS.snd.snd)
    (fun _ hp=>⟨(triangleKernelState_mem F.flow zX hp).1.2,mem_univ _⟩)
  have hV:ContinuousOn (fun p:TrianglePhase=>(zX p.1.1).2) (trianglePhaseDomain T) :=
    ((zX.cont).comp continuous_fst.fst.continuousOn
      (fun _ hp=>Ioo_subset_Icc_self hp.1)).snd
  have hD:ContinuousOn (fun p:TrianglePhase=>1-dot p.1.2.2.1 (velocity (zX p.1.1).2))
      (trianglePhaseDomain T):=by
    simp only [dot_eq_inner]
    exact continuousOn_const.sub (continuous_fst.snd.snd.subtype_val.continuousOn.inner
      ((contDiff_velocity (k:=1)).continuous.comp_continuousOn hV))
  exact (hD.smul (hSf.smul hSA)).measurable_piecewise continuousOn_const
    (measurableSet_trianglePhaseDomain T)
lemma sqrt_baseline_clipped_length {I lam:ℝ} (hI:0 < I) (hlam:0 < lam):Real.sqrt (1+I/min I (lam/2))  ≤  2*(1+Real.sqrt (I/lam)):=by
 have hlen:0 < min I (lam/2):=lt_min hI (by positivity)
 have hq:0 ≤ I/lam:=by positivity
 have hR:0 ≤ Real.sqrt (I/lam):=Real.sqrt_nonneg _;have hRsq:=Real.sq_sqrt hq
 have hdiv:I/min I (lam/2)  ≤  1+2*(I/lam):=by
  rcases le_total I (lam/2) with h|h
  ·rw [min_eq_left h,div_self hI.ne']
   linarith
  ·rw [min_eq_right h]
   have he:I/(lam/2)=2*(I/lam):=by ring
   rw [he];linarith
 apply Real.sqrt_le_iff.mpr
 refine ⟨by positivity,?_⟩
 nlinarith
lemma stabilityLength_pos {P C M A p w φ:ℝ} (hP:0 < P) (hC:0 < C) (hM:0 < M) (hp:0 < p) (hw:0 < w) (hφ:0 < φ):0 < stabilityLength P C M A p w φ:=by
 unfold stabilityLength stabilityRate
 have hm:0 < min p w:=lt_min hp hw
 have hr:0 < M/φ+Real.sqrt (A*Real.log (2+P)/φ) :=
  add_pos_of_pos_of_nonneg (div_pos hM hφ) (Real.sqrt_nonneg _)
 positivity
lemma stability_massScale_identity (P C M A p w φ:ℝ):(C*(P/(min p w/128))*(M/φ+Real.sqrt (A*Real.log (2+P)/φ)))⁻¹^2=stabilityLength P (128*C) M A p w φ:=by
 unfold stabilityLength stabilityRate;congr 2;ring
lemma direction_baseline_R_bound128 {P C M A p w φ : ℝ}
    (hP:0<P) (hC:0≤ C) (hM:0≤ M) (hA:0≤ A)
    (hp:0<p) (hw:0<w) (hφ : 0<φ) (hφ1 : φ≤1)
    (hpP:p≤128*P) (hwP:w≤ P):Real.sqrt ((w/P)^2)*(1+Real.sqrt (((w/P)^2)/stabilityLength P C M A p w φ))*p*φ≤
      128*w*(1+C*(M+Real.sqrt (A*Real.log (2+P)))):=by
  have hL:0≤ Real.log (2+P):=Real.log_nonneg (by linarith)
  have hm:0 < min p w:=lt_min hp hw
  have hwP' : w≤128*P:=hwP.trans (by linarith only [hP])
  have hwp:=product_le_min_scale hp.le hw.le hpP hwP'
  have hmain:w^2*p/(P*min p w)≤128*w:=by
    apply (div_le_iff₀ (mul_pos hP hm)).mpr
    nlinarith
  have hfirst:w*p*φ/P≤128*w:=by
    apply (div_le_iff₀ hP).mpr
    have hh:p*φ≤128*P:=(mul_le_of_le_one_right hp.le hφ1).trans hpP
    nlinarith
  have hroot : φ*Real.sqrt (A*Real.log (2+P)/φ)=
      Real.sqrt (A*Real.log (2+P)*φ):=by
    calc
      _ = Real.sqrt (φ^2)*Real.sqrt (A*Real.log (2+P)/φ):=by rw [Real.sqrt_sq hφ.le]
      _ = Real.sqrt (A*Real.log (2+P)*φ):=by
        rw [←Real.sqrt_mul (sq_nonneg φ)]
        congr 1
        field_simp
  have hsqrt:Real.sqrt (A*Real.log (2+P)*φ)≤ Real.sqrt (A*Real.log (2+P)) :=
    Real.sqrt_le_sqrt (mul_le_of_le_one_right (mul_nonneg hA hL) hφ1)
  rw [Real.sqrt_sq (div_nonneg hw.le hP.le),
    sqrt_div_stabilityLength hP.le hC hM hp.le hw.le hφ.le (sq_nonneg _),
    Real.sqrt_sq (div_nonneg hw.le hP.le)]
  have he:(w/P)*(1+(w/P)*stabilityRate P C M A p w φ)*p*φ=
      w*p*φ/P+C*(w^2*p/(P*min p w))*(M+φ*Real.sqrt (A*Real.log (2+P)/φ)):=by
    unfold stabilityRate
    field_simp
  rw [he,hroot]
  calc
    _ ≤ 128*w+C*(128*w)*(M+Real.sqrt (A*Real.log (2+P))):=by gcongr
    _ = _:=by ring
lemma direction_baseline_R_log_bound128 {P C M A p w φ : ℝ}
    (hP:0<P) (hL:1≤ Real.log (2+P)) (hC:0≤ C) (hM:0≤ M) (hA:0≤ A)
    (hp:0<p) (hw:0<w) (hφ : 0<φ) (hφ1 : φ≤1)
    (hpP:p≤128*P) (hwP:w≤ P):Real.sqrt ((w/P)^2)*(1+Real.sqrt (((w/P)^2)/stabilityLength P C M A p w φ))*p*φ≤
      128*(1+C*(M+Real.sqrt A))*w*Real.sqrt (Real.log (2+P)):=by
  apply (direction_baseline_R_bound128 hP hC hM hA hp hw hφ hφ1 hpP hwP).trans
  rw [Real.sqrt_mul hA]
  have hroot:1≤ Real.sqrt (Real.log (2+P)):=by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  have h0:0≤1+C*M:=by positivity
  nlinarith [mul_le_mul_of_nonneg_left hroot (mul_nonneg (show 0≤128*w by positivity) h0)]
lemma direction_clipped_baseline_R_log_bound128 {P C M A p w φ : ℝ}
    (hP:0 < P) (hL:1 ≤ Real.log (2+P)) (hC:0 < C) (hM:0 < M) (hA:0 ≤ A)
    (hp:0 < p) (hw:0 < w) (hφ : 0 < φ) (hφ1 : φ ≤ 1) (hpP:p ≤ 128*P) (hwP:w ≤ P):let I:=(w/P)^2
    let lam:=stabilityLength P C M A p w φ
    Real.sqrt I*Real.sqrt (1+I/min I (lam/2))*p*φ  ≤
      256*(1+C*(M+Real.sqrt A))*w*Real.sqrt (Real.log (2+P)):=by
  dsimp only
  have hI:0 < (w/P)^2:=sq_pos_of_pos (div_pos hw hP)
  have hlam:=stabilityLength_pos hP hC hM hp hw hφ (A:=A)
  have hroot:=sqrt_baseline_clipped_length hI hlam
  have hbound:=direction_baseline_R_log_bound128 hP hL hC.le hM.le hA hp hw hφ hφ1 hpP hwP
  calc
    _  ≤  Real.sqrt ((w/P)^2)*(2*(1+Real.sqrt (((w/P)^2)/stabilityLength P C M A p w φ)))*p*φ:=by gcongr
    _ = 2*(Real.sqrt ((w/P)^2)*(1+Real.sqrt (((w/P)^2)/stabilityLength P C M A p w φ))*p*φ):=by ring
    _  ≤  2*(128*(1+C*(M+Real.sqrt A))*w*Real.sqrt (Real.log (2+P))):=by gcongr
    _ = _:=by ring
lemma direction_clipped_source_angle_bound {P C M A p w θ φ : ℝ}
    (hP:0 < P) (hL:1 ≤ Real.log (2+P)) (hC:0 < C) (hM:0 < M) (hA:0 ≤ A)
    (hp:1 ≤ p) (hw:1 ≤ w) (hθ : 0 ≤ θ) (hφ : 0 < φ) (hφ1 : φ ≤ 1) (hθφ : θ ≤ φ):let I:=(w/P)^2
    let lam:=stabilityLength P C M A p w φ
    Real.sqrt (1+I/min I (lam/2))*θ ≤
      2*(1+C*(M+Real.sqrt A))*w*Real.sqrt (Real.log (2+P)):=by
  dsimp only
  have hp0:0 < p:=zero_lt_one.trans_le hp
  have hw0:0 < w:=zero_lt_one.trans_le hw
  have hm:1 ≤ min p w:=le_min hp hw
  have hm0:0 < min p w:=zero_lt_one.trans_le hm
  have hI:0 < (w/P)^2:=sq_pos_of_pos (div_pos hw0 hP)
  have hlam:=stabilityLength_pos hP hC hM hp0 hw0 hφ (A:=A)
  have hroot:=sqrt_baseline_clipped_length hI hlam
  have hlog:0 ≤ Real.log (2+P):=le_trans (by norm_num) hL
  have hθ1 : θ ≤ 1:=hθφ.trans hφ1
  have hquot : θ/φ ≤ 1:=(div_le_one hφ).mpr hθφ
  have hwm:w/min p w ≤ w:=div_le_self hw0.le hm
  have hsqrt : θ*Real.sqrt (A*Real.log (2+P)/φ) ≤ Real.sqrt (A*Real.log (2+P)):=by
    calc
      _ ≤ φ*Real.sqrt (A*Real.log (2+P)/φ):=mul_le_mul_of_nonneg_right hθφ (Real.sqrt_nonneg _)
      _ = Real.sqrt (φ^2)*Real.sqrt (A*Real.log (2+P)/φ):=by rw [Real.sqrt_sq hφ.le]
      _ = Real.sqrt (A*Real.log (2+P)*φ):=by
        rw [←Real.sqrt_mul (sq_nonneg φ)]
        congr 1
        field_simp
      _ ≤ _:=Real.sqrt_le_sqrt (mul_le_of_le_one_right (mul_nonneg hA hlog) hφ1)
  have hr:1 ≤ Real.sqrt (Real.log (2+P)):=by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hL
  have he:2*(1+(w/P)*stabilityRate P C M A p w φ)*θ=
      2*θ+2*C*(w/min p w)*(M*(θ/φ)+θ*Real.sqrt (A*Real.log (2+P)/φ)):=by
    unfold stabilityRate
    field_simp
  have hMQ:M*(θ/φ)≤ M:=mul_le_of_le_one_right hM.le hquot
  have hθw : θ≤ w:=hθ1.trans hw
  rw [sqrt_div_stabilityLength hP.le hC.le hM.le hp0.le hw0.le hφ.le hI.le,
    Real.sqrt_sq (div_nonneg hw0.le hP.le)] at hroot
  calc
    _ ≤ 2*(1+(w/P)*stabilityRate P C M A p w φ)*θ:=mul_le_mul_of_nonneg_right hroot hθ
    _ = _:=he
    _ ≤ 2*w+2*C*w*(M+Real.sqrt (A*Real.log (2+P))):=by gcongr
    _ ≤ _:=by
      rw [Real.sqrt_mul hA]
      have h0:0≤1+C*M:=by positivity
      nlinarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hw0.le h0)]
lemma direction_source_far_scale {P C M A p w θ r φ : ℝ}
    (hP:0 < P) (hL:1 ≤ Real.log (2+P)) (hC:0 < C) (hM:0 < M) (hA:0 ≤ A)
    (hp:1 ≤ p) (hw:1 ≤ w) (hθ : 0 < θ) (hr:0 < r) (hφ : 0 < φ)
    (hφ1 : φ ≤ 1) (hθφ : θ ≤ φ) (hpP:p ≤ 128*P) (hwP:w ≤ P)
    (hfar:1/32 ≤ p*θ*Real.sqrt r):let I:=(w/P)^2
    let lam:=stabilityLength P C M A p w φ
    let R:=Real.sqrt (1+I/min I (lam/2))
    Real.sqrt I*R*φ/(θ*Real.sqrt r)+2*R*θ ≤
      8196*(1+C*(M+Real.sqrt A))*w*Real.sqrt (Real.log (2+P)):=by
  dsimp only
  have hp0:0 < p:=zero_lt_one.trans_le hp
  have hw0:0 < w:=zero_lt_one.trans_le hw
  have hB:=direction_clipped_baseline_R_log_bound128 hP hL hC hM hA hp0 hw0 hφ hφ1 hpP hwP
  have hR:=direction_clipped_source_angle_bound hP hL hC hM hA hp hw hθ.le hφ hφ1 hθφ
  have hfirst:Real.sqrt ((w/P)^2)*Real.sqrt (1+(w/P)^2/min ((w/P)^2)
      (stabilityLength P C M A p w φ/2))*φ/(θ*Real.sqrt r) ≤
      8192*(1+C*(M+Real.sqrt A))*w*Real.sqrt (Real.log (2+P)):=by
    let B:=(1+C*(M+Real.sqrt A))*w*Real.sqrt (Real.log (2+P))
    have h0:0≤ B:=by dsimp [B]; positivity
    apply (div_le_iff₀ (mul_pos hθ (Real.sqrt_pos.mpr hr))).mpr
    have hh:=mul_le_mul_of_nonneg_left hfar (show 0≤8192*B by positivity)
    have hB' : Real.sqrt ((w/P)^2)*Real.sqrt (1+(w/P)^2/min ((w/P)^2)
        (stabilityLength P C M A p w φ/2))*p*φ ≤ 256*B:=by simpa only [B,mul_assoc] using hB
    apply (mul_le_mul_iff_right₀ hp0).mp
    dsimp [B] at *
    nlinarith only [hh,hB']
  nlinarith only [hfirst,hR]
lemma selectedDyadicCutoff_active {ι : Type*} [Fintype ι] {Q:Set (ι→ℕ)} {x : ι→ℝ}
    (h:selectedDyadicCutoff Q x≠0):∃k∈Q,0<dyadicMultiFactor k x:=by
  classical
  by_contra hh
  push Not at hh
  apply h
  suffices hz:∀k,Q.indicator (fun k=>dyadicMultiFactor k x) k=0 by
    simp only [selectedDyadicCutoff,hz,tsum_zero]
  intro k
  by_cases hk:k∈Q
  · rw [Set.indicator_of_mem hk]
    exact le_antisymm (hh k hk) (dyadicMultiFactor_nonneg _ _)
  · exact Set.indicator_of_notMem hk _
lemma stateCutoff_physical_cover {T w t σ : ℝ} {V:ℝ→Vec}
    {J:Set ℝ} (ht:t∈J) (hσ : σ∈Icc 0 t)
    (hband:q (V t)∈Icc (w/8) (8*w)) {n:Sphere} {v:Vec}
    (Q:Set (Fin 4→ℕ)) (hd:stateCutoff T Q (t-σ,n.1,v,V t)≠0):∃k∈Q,((t,σ,n),v)∈physicalBinPhaseSet V (representativeClosedBin T w k) J:=by
  obtain ⟨k,hk,hpos⟩:=selectedDyadicCutoff_active hd
  exact ⟨k,hk,physicalCutoff_positive_closedBin ht hσ hband hpos⟩
def selectedConeKernel (α : Phase→ℝ→Phase) (zX:ℝ → Phase) (T:ℝ)
    (Q:Set (Fin 4→ℕ)) (A:ConeKernelState→Vec) (p:ConeKernelState):Vec :=
  stateCutoff T Q (coneCutoffState α zX p) • A p
def selectedConeTriangle (s:Solution) (α : Phase→ℝ→Phase) (zX:ℝ → Phase) (T:ℝ)
    (Q:Set (Fin 4→ℕ)) (A:ConeKernelState→Vec) (W:ℝ→Vec→L[ℝ]Vec)
    (J:Set ℝ) (p:TrianglePhase):Vec :=
  J.indicator W p.1.1 (triangleConeKernel s α zX T (selectedConeKernel α zX T Q A) p)
lemma PhaseFlowOn.selectedConeKernel_continuousOn {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX:ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelInterior T)):ContinuousOn (selectedConeKernel F.flow zX T Q A) (coneKernelInterior T):=by
  have hcut:ContinuousOn (fun p=>stateCutoff T Q (coneCutoffState F.flow zX p))
      (coneKernelInterior T):=by
    intro p hp
    exact ((contDiffAt_stateCutoff T Q (sub_pos.mpr hp.2)
      (by simpa only [coneCutoffState,mem_sphere,dist_zero_right] using hp.1.2.1)).continuousAt).comp_continuousWithinAt
        (F.coneCutoffState_continuousOn zX p hp)
  exact hcut.smul hA
lemma PhaseFlowOn.selectedConeTriangle_measurable {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    {A:ConeKernelState→Vec} (hA:ContinuousOn A (coneKernelInterior T))
    {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W) {J:Set ℝ} (hJ:MeasurableSet J):Measurable (selectedConeTriangle s F.flow zX T Q A W J) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp
    (((hW.indicator hJ).comp measurable_fst.fst).prodMk
      (F.triangleConeKernel_measurable_interior hs zX (F.selectedConeKernel_continuousOn zX Q hA)))
lemma PhaseFlowOn.selectedConeTriangle_support {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (zX:ReceiverCurve T) (Q:Set (Fin 4→ℕ))
    (A:ConeKernelState→Vec) (W:ℝ→Vec→L[ℝ]Vec)
    {J:Set ℝ} (hJT:J⊆Icc 0 T) (hband:∀t∈J,q (zX t).2∈Icc (w/8) (8*w))
    (p:TrianglePhase) (hp:selectedConeTriangle s F.flow zX T Q A W J p≠0):∃k∈Q,p∈physicalBinPhaseSet (fun t=>(prefixCurve T zX t).2)
      (representativeClosedBin T w k) J:=by
  classical
  have ht:p.1.1∈J:=by
    by_contra hh
    exact hp (by simp only [selectedConeTriangle,Set.indicator_of_notMem hh,zero_apply])
  have hd:p∈trianglePhaseDomain T:=by
    by_contra hh
    exact hp (by simp only [selectedConeTriangle,triangleConeKernel,Set.indicator_of_notMem hh,map_zero])
  have hc:stateCutoff T Q (p.1.1-p.1.2.1,p.1.2.2.1,p.2,(zX p.1.1).2)≠0:=by
    intro hh
    apply hp
    simp only [selectedConeTriangle,triangleConeKernel,Set.indicator_of_mem hd,selectedConeKernel,
      coneCutoffState,triangleKernelState,hh,zero_smul,smul_zero,map_zero]
  have hpre:(prefixCurve T zX p.1.1).2=(zX p.1.1).2:=by
    simp only [prefixCurve,prefixClamp_eq (hJT ht)]
  apply stateCutoff_physical_cover ht ⟨hd.2.1.le,hd.2.2.le⟩
    (V:=fun t=>(prefixCurve T zX t).2) (by rw [hpre]; exact hband _ ht) Q
  simpa only [hpre] using hc
lemma PhaseFlowOn.selectedConeTriangle_physical_sum {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (hT:0≤ T)
    (zX:ReceiverCurve T) (Q:Set (Fin 4→ℕ)) {A:ConeKernelState→Vec}
    (hA:ContinuousOn A (coneKernelInterior T)) {W:ℝ→Vec→L[ℝ]Vec} (hW:Measurable W)
    {J:Set ℝ} (hJ:MeasurableSet J) (hJT:J⊆Icc 0 T)
    (hband:∀t∈J,q (zX t).2∈Icc (w/8) (8*w)):(∫⁻p,ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T Q A W J p‖ ∂trianglePhaseMeasure)≤
      ∑'k:Fin 4→ℕ,Q.indicator (fun k=>∫⁻z:ConeCoordinate,
        ∫⁻v in coneBinMomentumSet (representativeClosedBin T w k) z.2.2.1 (velocity (prefixCurve T zX z.1).2),
          ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T Q A W J (z,v)‖ ∂volume
            ∂physicalBinMeasure (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) J) k:=by
  have hV:Measurable (fun t=>(prefixCurve T zX t).2) :=
    ((zX.continuous_prefixCurve hT)).snd.measurable
  apply physicalBinPhase_cover_lintegral hV hJ T w Q
    (F.selectedConeTriangle_measurable hs zX Q hA hW hJ).norm.ennreal_ofReal
  intro p hp
  apply F.selectedConeTriangle_support zX Q A W hJT hband p
  intro hh
  exact hp (by rw [hh,norm_zero,ENNReal.ofReal_zero])
lemma cappedRepresentative_pos (n:ℕ):0 < cappedRepresentative n:=by
 dsimp [cappedRepresentative]
 positivity
lemma cappedRepresentative_le_one (n:ℕ):cappedRepresentative n ≤ 1:=by
 exact pow_le_one₀ (by norm_num) (by norm_num)
lemma source_far_sqrt_mass {b p θ R r φ:ℝ} (hb:0≤b) (hp:0<p) (hθ:0<θ) (hR:0≤R) (hr:0<r) (hφ:0<φ):Real.sqrt (b*p^2*θ^2*R^2/(r*φ^2))=Real.sqrt b*p*θ*R/(Real.sqrt r*φ):=by
  rw [Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity:0≤b*p^2*θ^2),
    Real.sqrt_mul (by positivity:0≤b*p^2),Real.sqrt_mul hb,
    Real.sqrt_mul hr.le,Real.sqrt_sq hp.le,Real.sqrt_sq hθ.le,
    Real.sqrt_sq hR,Real.sqrt_sq hφ.le]
lemma source_far_good_scalar {a b I p θ R r φ : ℝ}
    (ha:0≤ a) (hb:0≤ b) (hp:0<p) (hθ : 0<θ)
    (hR:0≤ R) (hr:0<r) (hφ : 0<φ) :
    φ^2/(p*θ^2)*Real.sqrt (a*I)*Real.sqrt (b*p^2*θ^2*R^2/(r*φ^2)) =
      Real.sqrt (a*b)*Real.sqrt I*R*φ/(θ*Real.sqrt r):=by
  rw [source_far_sqrt_mass hb hp hθ hR hr hφ,Real.sqrt_mul ha,Real.sqrt_mul ha]
  field_simp [hp.ne',hθ.ne',hφ.ne',(Real.sqrt_pos.mpr hr).ne']
lemma source_far_magnetic_scalar {a b I p θ R r φ : ℝ}
    (ha:0≤ a) (hb:0≤ b) (hI:0≤ I) (hp:0<p) (hθ : 0<θ)
    (hR:0≤ R) (hr:0<r) (hφ : 0<φ) :
    φ/p*Real.sqrt (a*(I+2*r))*Real.sqrt (b*p^2*θ^2*R^2/(r*φ^2)) =
      Real.sqrt (a*b)*R*θ*Real.sqrt (I/r+2):=by
  have hs:Real.sqrt (I/r+2)=Real.sqrt (I+2*r)/Real.sqrt r:=by
    rw [show I/r+2=(I+2*r)/r by field_simp,Real.sqrt_div (by positivity)]
  rw [hs,source_far_sqrt_mass hb hp hθ hR hr hφ,Real.sqrt_mul ha,Real.sqrt_mul ha]
  field_simp [hp.ne',hφ.ne',(Real.sqrt_pos.mpr hr).ne']
lemma source_far_magnetic_le {I θ R r φ : ℝ}
    (hI:0≤ I) (hθ : 0<θ) (hR:0≤ R) (hr:0<r) (hθφ : θ^2≤φ):R*θ*Real.sqrt (I/r+2) ≤ Real.sqrt I*R*φ/(θ*Real.sqrt r)+2*R*θ:=by
  have hs:Real.sqrt (I/r+2) ≤ Real.sqrt I/Real.sqrt r+2:=by
    calc
      _ ≤ Real.sqrt (I/r)+Real.sqrt 2:=by
        apply (Real.sqrt_le_left (by positivity)).mpr
        nlinarith only [Real.sq_sqrt (show 0≤ I/r by positivity),
          Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),
          mul_nonneg (Real.sqrt_nonneg (I/r)) (Real.sqrt_nonneg 2)]
      _ ≤ _:=by rw [Real.sqrt_div hI]; gcongr; norm_num
  have hθ' : θ≤φ/θ:=(le_div_iff₀ hθ).mpr (by simpa only [sq] using hθφ)
  calc
    _ ≤ R*θ*(Real.sqrt I/Real.sqrt r+2):=mul_le_mul_of_nonneg_left hs (by positivity)
    _ = Real.sqrt I*R*θ/Real.sqrt r+2*R*θ:=by ring
    _ ≤ Real.sqrt I*R*(φ/θ)/Real.sqrt r+2*R*θ:=by gcongr
    _ = _:=by ring
lemma ennreal_half_ofReal {x:ℝ} (hx:0≤x):(ENNReal.ofReal x)^(1/2:ℝ)=ENNReal.ofReal (Real.sqrt x):=by
  rw [Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]
lemma sqrt_energy_pair {a b E:ℝ} (ha:0≤ a) (hb:0≤ b) (hE:0≤ E):Real.sqrt ((a*E)*(b*E))=Real.sqrt (a*b)*E:=by
  rw [show (a*E)*(b*E)=(a*b)*E^2 by ring,Real.sqrt_mul (mul_nonneg ha hb),Real.sqrt_sq hE]
lemma source_far_energy_scalar {K b g E I p θ R r φ : ℝ}
    (hK:0≤ K) (hb:0≤ b) (hg:0≤ g) (hE:0≤ E) (hI:0≤ I)
    (hp:0<p) (hθ : 0<θ) (hR:0≤ R) (hr:0<r) (hφ : 0<φ) (hθφ : θ^2≤φ):K*(φ^2/(p*θ^2)*Real.sqrt ((20*E)*I)*Real.sqrt ((b*E)*p^2*θ^2*R^2/(r*φ^2)))+
    K*(φ/p*Real.sqrt ((40*E)*(I+2*r))*Real.sqrt ((g*E)*p^2*θ^2*R^2/(r*φ^2))) ≤
    K*(Real.sqrt (20*b)+Real.sqrt (40*g))*E*(Real.sqrt I*R*φ/(θ*Real.sqrt r)+2*R*θ):=by
  rw [source_far_good_scalar (by positivity) (mul_nonneg hb hE) hp hθ hR hr hφ,
    source_far_magnetic_scalar (by positivity) (mul_nonneg hg hE) hI hp hθ hR hr hφ,
    sqrt_energy_pair (by norm_num) hb hE,sqrt_energy_pair (by norm_num) hg hE]
  have hm:=source_far_magnetic_le hI hθ hR hr hθφ
  calc
    _ = K*(Real.sqrt (20*b)*E*(Real.sqrt I*R*φ/(θ*Real.sqrt r)))+
        K*(Real.sqrt (40*g)*E*(R*θ*Real.sqrt (I/r+2))):=by ring
    _ ≤ K*(Real.sqrt (20*b)*E*(Real.sqrt I*R*φ/(θ*Real.sqrt r)+2*R*θ))+
        K*(Real.sqrt (40*g)*E*(Real.sqrt I*R*φ/(θ*Real.sqrt r)+2*R*θ)):=by
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    _ = _:=by ring
lemma source_far_ennreal_scalar {K Cg Cb E I p θ r φ len:ℝ}
    (hK:0≤ K) (hCg:0≤ Cg) (hCb:0≤ Cb) (hE:0≤ E) (hI:0<I)
    (hp:0<p) (hθ : 0<θ) (hr:0<r) (hφ : 0<φ) (hlen:0<len) (hθφ : θ^2≤φ):let R:=Real.sqrt (1+I/len)
    let mass:=ENNReal.ofReal (568197120*E*(1+I/len)/(p*r*φ^2))
    ENNReal.ofReal (K*φ^2/(p*θ^2))*
      ((ENNReal.ofReal (20*I*E))^(1/2:ℝ)*
        (ENNReal.ofReal (128*Cg*p^3*θ^2)*mass)^(1/2:ℝ))+
    ENNReal.ofReal (K*φ/p)*
      ((ENNReal.ofReal (40*(I+2*r)*E))^(1/2:ℝ)*
        (ENNReal.ofReal (128*Cb*p^3*θ^2)*mass)^(1/2:ℝ)) ≤
    ENNReal.ofReal (K*(Real.sqrt (20*(128*568197120*Cg))+Real.sqrt (40*(128*568197120*Cb)))*E*
      (Real.sqrt I*R*φ/(θ*Real.sqrt r)+2*R*θ)):=by
  dsimp only
  let R:=Real.sqrt (1+I/len)
  have hR:0≤ R:=Real.sqrt_nonneg _
  have hRsq:R^2=1+I/len:=Real.sq_sqrt (by positivity)
  have he (C:ℝ):(128*C*p^3*θ^2)*(568197120*E*(1+I/len)/(p*r*φ^2))=
      ((128*568197120*C)*E)*p^2*θ^2*R^2/(r*φ^2):=by
    rw [hRsq]
    field_simp [hp.ne',hr.ne',hφ.ne']
  rw [←ENNReal.ofReal_mul (by positivity:0≤128*Cg*p^3*θ^2),
    ←ENNReal.ofReal_mul (by positivity:0≤128*Cb*p^3*θ^2),he Cg,he Cb]
  rw [ennreal_half_ofReal (by positivity),ennreal_half_ofReal (by positivity),
    ennreal_half_ofReal (by positivity),ennreal_half_ofReal (by positivity)]
  rw [←ENNReal.ofReal_mul (Real.sqrt_nonneg _),←ENNReal.ofReal_mul (by positivity:0≤ K*φ^2/(p*θ^2)),
    ←ENNReal.ofReal_mul (Real.sqrt_nonneg _),←ENNReal.ofReal_mul (by positivity:0≤ K*φ/p),
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h:=source_far_energy_scalar hK (show 0≤128*568197120*Cg by positivity)
    (show 0≤128*568197120*Cb by positivity) hE hI.le hp hθ hR hr hφ hθφ
  convert h using 1; congr 1 <;> ring_nf
lemma Admissible.projected_source_baseline_far {d:Datum} (hd₀ : Admissible d):∃ Cg Cb c:ℝ,0 ≤ Cg ∧ 0 ≤ Cb ∧ 0 ≤ c ∧
    ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0 ≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX:ReceiverCurve T) (S:Set Phase) (Q:Set (Fin 4→ℕ)) (k:Fin 4→ℕ)
        (a b I len w M A P L massScale Cs:ℝ),
      IsCompact S → tsupport (fun z=>s.f (0,z))⊆S →
      0 ≤ a → b ≤ T → 0 < len → len ≤ I → b-a ≤ I →
      0 < M → 0 ≤ A → 0 < P → 0 ≤ L → 0 < massScale → 0 < w → 128 ≤ Cs →
      massScale ≤ sourceRepresentative (k 0)/128 → massScale ≤ w/8 →
      cappedRepresentative (k 1) ≤ cappedRepresentative (k 2)/16 →
      32 ≤ cappedRepresentative (k 2)*w →
      2*len ≤ (Cs*(P/massScale)*(M/cappedRepresentative (k 2)+
        Real.sqrt (A*L/cappedRepresentative (k 2))))⁻¹^2 →
      (∀t∈Icc a b,w/16 ≤ ‖(zX t).2‖) →
      IncrementBootstrap (fun t=>(zX t).2) T M A P L →
      (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L) →
      let p:=sourceRepresentative (k 0)
      let θ:=cappedRepresentative (k 1)
      let φ:=cappedRepresentative (k 2)
      let r:=max 1 T*cappedRepresentative (k 3)
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=representativeClosedBin T w k
      let E:=s.E_cap
      let mass:=ENNReal.ofReal (568197120*E*(1+I/len)/(p*r*φ^2))
      (∫⁻z:ConeCoordinate,physicalProjectedSourceDensity s X V B T w Q z
        ∂physicalBinMeasure V B (Icc a b))  ≤
      ENNReal.ofReal (128*(3840+94080000*c)*φ^2/(p*θ^2))*
        ((ENNReal.ofReal (20*I*E))^(1/2:ℝ)*
          (ENNReal.ofReal (128*Cg*p^3*θ^2)*mass)^(1/2:ℝ))+
      ENNReal.ofReal (128*(3840+94080000*c)*φ/p)*
        ((ENNReal.ofReal (40*(I+2*r)*E))^(1/2:ℝ)*
          (ENNReal.ofReal (128*Cb*p^3*θ^2)*mass)^(1/2:ℝ)):=by
  obtain ⟨Cg,Cb,c,hCg,hCb,hc,hsource⟩:=hd₀.projected_source_two_budget_bound
  refine ⟨Cg,Cb,c,hCg,hCb,hc,?_⟩
  intro s T F hs hT h0 zX S Q k a b I len w M A P L massScale Cs hS hS0 ha hb hlen hlenI hab
    hM hA hP hL hm hw hCs hmq hmw hsmall hwφ hstable hband HX HZ
  dsimp only
  let p:=sourceRepresentative (k 0)
  let θ:=cappedRepresentative (k 1)
  let φ:=cappedRepresentative (k 2)
  let r:=max 1 T*cappedRepresentative (k 3)
  let B:=representativeClosedBin T w k
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  let E:=s.E_cap
  have hp:0 < p:=by dsimp [p,sourceRepresentative]; positivity
  have hθ : 0 < θ:=cappedRepresentative_pos _
  have hφ : 0 < φ:=cappedRepresentative_pos _
  have hr:0 < r:=mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (cappedRepresentative_pos _)
  have hBmax:B.rmax=2*r:=by dsimp [B,representativeClosedBin,r]; ring
  have hBmin:B.rmin=r/2:=rfl
  have hBDmin:B.Dmin=φ^2/2:=rfl
  have hI:0 < I:=hlen.trans_le hlenI
  have hE:0 ≤ E:=hs.energy_nonneg
  have hJ:Icc a b⊆Icc 0 T:=Icc_subset_Icc ha hb
  have hdsmall:B.dmax ≤ φ^2/32:=by
    change 8*θ^2 ≤ φ^2/32
    have ht : θ ≤ φ/16:=hsmall
    nlinarith only [sq_le_sq₀ hθ.le (by positivity:0 ≤ φ/16) |>.mpr ht]
  have hbudget:=F.closedEulerian_baseline_budget hs hT zX B hS (k 0) (k 2)
    (by rfl:p=64*(2:ℝ)^(k 0)) (by rfl : φ=(2:ℝ)⁻¹^(k 2)) ha hb hlen hlenI hab
    hM hA hP hL hm hφ (cappedRepresentative_le_one _) hCs hstable le_rfl le_rfl hmq hmw
    (by change 0 < r/2; positivity) (by rw [hBmax]; positivity) hdsmall le_rfl le_rfl
    (by change 4 ≤ φ*(w/8); dsimp [φ] at *; nlinarith only [hwφ]) HX HZ
  have hmass:coneOccupation F.flow zX T s.f
      (closedBinEulerian F.flow zX T B S a b (max 0 (a-B.rmax)) (min T (b-B.rmin))) /
      ENNReal.ofReal (B.rmin^2*B.Dmin)  ≤
      ENNReal.ofReal (568197120*E*(1+I/len)/(p*r*φ^2)):=by
    calc
      _  ≤  (ENNReal.ofReal (35512320*B.rmax/p*(1+I/len))*ENNReal.ofReal E)/
          ENNReal.ofReal (B.rmin^2*B.Dmin):=by gcongr
      _ = _:=by
        rw [hBmax,hBmin,hBDmin,←ENNReal.ofReal_mul (by positivity:0 ≤ 35512320*(2*r)/p*(1+I/len)),
          ←ENNReal.ofReal_div_of_pos (by positivity:0 < (r/2)^2*(φ^2/2))]
        congr 1
        field_simp [hp.ne',hr.ne',hφ.ne',hlen.ne']
        ring
  have hgood:ENNReal.ofReal I*goodFieldBudget s X (fun t=>velocity (V t)) 1 a b I (k 2)  ≤
      ENNReal.ofReal (20*I*E):=by
    have hh:=(ENNReal.le_tsum (k 2)).trans
      (hs.goodFieldBudget_uniform X (fun t=>velocity (V t)) 1 hJ hI hab)
    calc
      _  ≤  ENNReal.ofReal I*((4*1+1:ℕ)*ENNReal.ofReal (4*E)):=mul_le_mul' le_rfl hh
      _ = _:=by
        change ENNReal.ofReal I*(5*ENNReal.ofReal (4*E))=_
        rw [←ENNReal.ofReal_ofNat (n:=5),←ENNReal.ofReal_mul (by norm_num:(0:ℝ) ≤ 5),
          ←ENNReal.ofReal_mul hI.le]
        congr 1
        ring
  have hmag:ENNReal.ofReal (2*I)*magneticFieldBudget s F.flow zX T 1
      (max 0 (a-B.rmax)) (min T (b-B.rmin)) I (k 2)  ≤
      ENNReal.ofReal (40*(I+2*r)*E):=by
    have hsub:Icc (max 0 (a-B.rmax)) (min T (b-B.rmin))⊆Icc 0 T :=
      Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hh:min T (b-B.rmin)-max 0 (a-B.rmax)  ≤  (1+2*r/I)*I:=by
      have hb':=min_le_right T (b-B.rmin)
      have ha':=le_max_right 0 (a-B.rmax)
      rw [hBmax] at ha'
      rw [hBmin] at hb'
      have he:(1+2*r/I)*I=I+2*r:=by field_simp
      rw [hBmin,hBmax,he]
      linarith only [hab,hb',ha',hr]
    have hh:=(ENNReal.le_tsum (k 2)).trans
      (hs.magneticFieldBudget_uniform F.flow zX 1 hsub hI (by positivity:0 ≤ 1+2*r/I) hh)
    calc
      _  ≤  ENNReal.ofReal (2*I)*((2*(4*1+1):ℕ)*ENNReal.ofReal (1+2*r/I)*ENNReal.ofReal (2*E)) :=
        mul_le_mul' le_rfl hh
      _ = _:=by
        change ENNReal.ofReal (2*I)*(10*ENNReal.ofReal (1+2*r/I)*ENNReal.ofReal (2*E))=_
        rw [←ENNReal.ofReal_ofNat (n:=10),←ENNReal.ofReal_mul (by norm_num:(0:ℝ) ≤ 10),
          ←ENNReal.ofReal_mul (by positivity:0 ≤ 10*(1+2*r/I)),
          ←ENNReal.ofReal_mul (by positivity:0 ≤ 2*I)]
        congr 1
        field_simp [hI.ne']
        ring
  have hband' (t:ℝ) (ht:t∈Icc a b):w/16 ≤ ‖V t‖:=by
    simpa only [V,prefixCurve,prefixClamp_eq (hJ ht)] using hband t ht
  have hangle (D:ℝ) (hD:D∈Icc B.Dmin B.Dmax):DyadicWindow 1 (k 2) (Real.sqrt (D/2)) :=
    dyadicWindow_one_sqrt (k 2)
      (by simpa only [B,representativeClosedBin,cappedRepresentative,inv_pow] using hD.1)
      (by simpa only [B,representativeClosedBin,cappedRepresentative,inv_pow] using hD.2)
  have hn:=hsource s T F hs hT h0 zX B S Q a b I w (p/128) p θ φ 1 1 (k 2)
    hS hS0 hJ hI hw (by positivity) hp hθ hφ (by norm_num)
    (by change 0 < r/2; positivity) (by change 0 < φ^2/2; positivity)
    le_rfl (by change p/32 ≤ p; linarith only [hp]) le_rfl le_rfl le_rfl le_rfl
    (by norm_num [B,representativeClosedBin]) (hdsmall.trans (by change φ^2/32 ≤ φ^2/2; nlinarith only [sq_nonneg φ]))
    hangle hband'
  dsimp only at hn
  have hθ1 : θ ≤ 1:=cappedRepresentative_le_one _
  simp only [min_eq_left hθ1] at hn
  have heqG:(3840+94080000*c)*φ^2/(p/128*θ^2)=128*(3840+94080000*c)*φ^2/(p*θ^2):=by ring
  have heqB:(3840+94080000*c)*φ/(p/128)=128*(3840+94080000*c)*φ/p:=by ring
  rw [heqG,heqB] at hn
  apply hn.trans
  apply add_le_add
  · apply mul_le_mul' le_rfl
    apply mul_le_mul' (ENNReal.rpow_le_rpow hgood (by norm_num))
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact (min_le_right _ _).trans (mul_le_mul' le_rfl hmass)
  · apply mul_le_mul' le_rfl
    apply mul_le_mul' (ENNReal.rpow_le_rpow hmag (by norm_num))
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact (min_le_right _ _).trans (mul_le_mul' le_rfl hmass)
lemma Admissible.projected_source_baseline_radius_bound {d:Datum} (hd₀ : Admissible d):∃C:ℝ,0≤ C ∧
    ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0 ≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX:ReceiverCurve T) (S:Set Phase) (Q:Set (Fin 4→ℕ)) (k:Fin 4→ℕ)
        (a b I len w M A P L massScale Cs:ℝ),
      IsCompact S → tsupport (fun z=>s.f (0,z))⊆S →
      0 ≤ a → b ≤ T → 0 < len → len ≤ I → b-a ≤ I →
      0 < M → 0 ≤ A → 0 < P → 0 ≤ L → 0 < massScale → 0 < w → 128 ≤ Cs →
      massScale ≤ sourceRepresentative (k 0)/128 → massScale ≤ w/8 →
      cappedRepresentative (k 1) ≤ cappedRepresentative (k 2)/16 →
      32 ≤ cappedRepresentative (k 2)*w →
      2*len ≤ (Cs*(P/massScale)*(M/cappedRepresentative (k 2)+
        Real.sqrt (A*L/cappedRepresentative (k 2))))⁻¹^2 →
      (∀t∈Icc a b,w/16 ≤ ‖(zX t).2‖) →
      IncrementBootstrap (fun t=>(zX t).2) T M A P L →
      (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P L) →
      let θ:=cappedRepresentative (k 1)
      let φ:=cappedRepresentative (k 2)
      let r:=max 1 T*cappedRepresentative (k 3)
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=representativeClosedBin T w k
      let E:=s.E_cap
      (∫⁻z:ConeCoordinate,physicalProjectedSourceDensity s X V B T w Q z
        ∂physicalBinMeasure V B (Icc a b)) ≤
      ENNReal.ofReal (C*E*(Real.sqrt I*Real.sqrt (1+I/len)*φ/(θ*Real.sqrt r)+
        2*Real.sqrt (1+I/len)*θ)):=by
  obtain ⟨Cg,Cb,c,hCg,hCb,hc,hsource⟩:=hd₀.projected_source_baseline_far
  let K:=128*(3840+94080000*c)
  let C:=K*(Real.sqrt (20*(128*568197120*Cg))+Real.sqrt (40*(128*568197120*Cb)))
  have hK:0≤ K:=by dsimp [K]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro s T F hs hT h0 zX S Q k a b I len w M A P L massScale Cs hS hS0 ha hb hlen hlenI hab
    hM hA hP hL hm hw hCs hmq hmw hsmall hwφ hstable hband HX HZ
  dsimp only
  let p:=sourceRepresentative (k 0)
  let θ:=cappedRepresentative (k 1)
  let φ:=cappedRepresentative (k 2)
  let r:=max 1 T*cappedRepresentative (k 3)
  let E:=s.E_cap
  have hp:0<p:=by dsimp [p,sourceRepresentative]; positivity
  have hθ : 0<θ:=cappedRepresentative_pos _
  have hφ : 0<φ:=cappedRepresentative_pos _
  have hr:0<r:=mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (cappedRepresentative_pos _)
  have hE:0≤ E:=hs.energy_nonneg
  have hI:0<I:=hlen.trans_le hlenI
  have hθφ : θ^2≤φ:=by
    have hh : θ≤φ:=by have h:=hsmall; change θ≤φ/16 at h; linarith only [h,hφ]
    have h1 : θ≤1:=cappedRepresentative_le_one _
    simpa only [sq,mul_one] using mul_le_mul hh h1 hθ.le hφ.le
  have hbound:=hsource s T F hs hT h0 zX S Q k a b I len w M A P L massScale Cs
    hS hS0 ha hb hlen hlenI hab hM hA hP hL hm hw hCs hmq hmw hsmall hwφ hstable hband HX HZ
  exact hbound.trans (source_far_ennreal_scalar hK hCg hCb hE hI hp hθ hr hφ hlen hθφ)
lemma index_lt_of_two_pow_le {n N:ℕ} {B:ℝ} (hn:(2:ℝ)^n ≤ B) (hN:B < (2:ℝ)^N):n<N:=by
 by_contra hc
 have he:=pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (Nat.le_of_not_gt hc)
 exact (not_lt_of_ge (he.trans hn)) hN
lemma cappedRepresentative_mul_pow (n:ℕ):cappedRepresentative n*(2:ℝ)^n=1:=by
 simp [cappedRepresentative,inv_pow]
lemma direction_far_indices {P T:ℝ} {N:ℕ} {k:Fin 4→ℕ}
    (hP:0 < P) (hp:sourceRepresentative (k 0) ≤ 128*P)
    (hθφ : cappedRepresentative (k 1) ≤ cappedRepresentative (k 2))
    (hfar:1/32 ≤ sourceRepresentative (k 0)*cappedRepresentative (k 1)*
      Real.sqrt (max 1 T*cappedRepresentative (k 3)))
    (hN₀ : 2*P < (2:ℝ)^N)
    (hN₁ : 4096*P*Real.sqrt (max 1 T) < (2:ℝ)^N)
    (hN₃ : (4096*P)^2*max 1 T < (2:ℝ)^N):∀i,k i<N:=by
  let θ:=cappedRepresentative (k 1)
  let φ:=cappedRepresentative (k 2)
  let H:=max 1 T
  let r:=H*cappedRepresentative (k 3)
  have hθ : 0 ≤ θ:=(cappedRepresentative_pos _).le
  have hθ1 : θ ≤ 1:=cappedRepresentative_le_one _
  have hH:0 ≤ H:=(show (0:ℝ)≤1 by norm_num).trans (le_max_left _ _)
  have hr:0 ≤ r:=mul_nonneg hH (cappedRepresentative_pos _).le
  have hrH:r ≤ H:=mul_le_of_le_one_right hH (cappedRepresentative_le_one _)
  have hsqrt:Real.sqrt r ≤ Real.sqrt H:=Real.sqrt_le_sqrt hrH
  have hfp:1/32 ≤ 128*P*θ*Real.sqrt r:=hfar.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp hθ) (Real.sqrt_nonneg _))
  have hfθ : 1/32 ≤ 128*P*θ*Real.sqrt H:=hfp.trans
    (mul_le_mul_of_nonneg_left hsqrt (by positivity))
  have hfφ : 1/32 ≤ 128*P*φ*Real.sqrt H:=hfθ.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθφ (by positivity)) (Real.sqrt_nonneg _))
  have hrfirst:1/32 ≤ 128*P*Real.sqrt r:=hfp.trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hθ1) (Real.sqrt_nonneg _))
  have hrbound:1 ≤ (4096*P)^2*r:=by
    have hsq:=mul_self_le_mul_self (show (0:ℝ)≤1/32 by norm_num) hrfirst
    have hsq' : (1/32:ℝ)^2 ≤ (128*P*Real.sqrt r)^2:=by simpa only [pow_two] using hsq
    rw [mul_pow,Real.sq_sqrt hr] at hsq'
    nlinarith only [hsq']
  have hn0:(2:ℝ)^(k 0) ≤ 2*P:=by
    dsimp [sourceRepresentative] at hp
    linarith only [hp]
  have hn1:(2:ℝ)^(k 1) ≤ 4096*P*Real.sqrt H:=by
    have hh:=mul_le_mul_of_nonneg_right hfθ (show (0:ℝ)≤2^(k 1) by positivity)
    have he : θ*(2:ℝ)^(k 1)=1:=cappedRepresentative_mul_pow _
    have hprod:128*P*θ*Real.sqrt H*(2:ℝ)^(k 1)=128*P*Real.sqrt H:=by
      calc
        _ = 128*P*Real.sqrt H*(θ*(2:ℝ)^(k 1)):=by ring
        _ = _:=by rw [he,mul_one]
    rw [hprod] at hh
    linarith only [hh]
  have hn2:(2:ℝ)^(k 2) ≤ 4096*P*Real.sqrt H:=by
    have hh:=mul_le_mul_of_nonneg_right hfφ (show (0:ℝ)≤2^(k 2) by positivity)
    have he : φ*(2:ℝ)^(k 2)=1:=cappedRepresentative_mul_pow _
    have hprod:128*P*φ*Real.sqrt H*(2:ℝ)^(k 2)=128*P*Real.sqrt H:=by
      calc
        _ = 128*P*Real.sqrt H*(φ*(2:ℝ)^(k 2)):=by ring
        _ = _:=by rw [he,mul_one]
    rw [hprod] at hh
    linarith only [hh]
  have hn3:(2:ℝ)^(k 3) ≤ (4096*P)^2*H:=by
    have hh:=mul_le_mul_of_nonneg_right hrbound (show (0:ℝ)≤2^(k 3) by positivity)
    have he:r*(2:ℝ)^(k 3)=H:=by
      dsimp [r]
      rw [mul_assoc,cappedRepresentative_mul_pow,mul_one]
    rw [one_mul,mul_assoc,he] at hh
    exact hh
  intro i
  fin_cases i
  · exact index_lt_of_two_pow_le hn0 hN₀
  · exact index_lt_of_two_pow_le hn1 hN₁
  · exact index_lt_of_two_pow_le hn2 hN₁
  · exact index_lt_of_two_pow_le hn3 hN₃
lemma exists_dyadic_count_log {B:ℝ} (hB:1 ≤ B):∃N:ℕ,B < (2:ℝ)^N ∧ (N:ℝ) ≤ 2+Real.log B/Real.log 2:=by
  have h2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have h0:0 ≤ Real.log B/Real.log 2:=div_nonneg (Real.log_nonneg hB) h2.le
  let n:=⌈Real.log B/Real.log 2⌉₊
  refine ⟨n+1,?_,?_⟩
  · apply (Real.log_lt_log_iff (zero_lt_one.trans_le hB) (by positivity)).mp
    rw [Real.log_pow,Nat.cast_add,Nat.cast_one]
    have hc:Real.log B/Real.log 2 < (n:ℝ)+1:=by
      have hh:=Nat.le_ceil (Real.log B/Real.log 2)
      dsimp [n]
      linarith only [hh]
    exact (div_lt_iff₀ h2).mp hc
  · have hh:(n:ℝ) < Real.log B/Real.log 2+1:=Nat.ceil_lt_add_one h0
    push_cast
    linarith only [hh]
lemma exists_far_dyadic_count (T:ℝ):∃C:ℝ,0 ≤ C ∧ ∀P:ℝ,0 < P → 1 ≤ Real.log (2+P) → ∃N:ℕ,2*P < (2:ℝ)^N ∧ 4096*P*Real.sqrt (max 1 T) < (2:ℝ)^N ∧ (4096*P)^2*max 1 T < (2:ℝ)^N ∧ (N:ℝ) ≤ C*Real.log (2+P):=by
  let H:=max 1 T
  let D:=16777216*H
  let C:=2+Real.log D/Real.log 2+2/Real.log 2
  have hH1:1 ≤ H:=le_max_left _ _
  have hH:0 < H:=zero_lt_one.trans_le hH1
  have hD1:1 ≤ D:=by dsimp [D]; linarith only [hH1]
  have hD:0 < D:=zero_lt_one.trans_le hD1
  have h2:0 < Real.log 2:=Real.log_pos (by norm_num)
  have hlogD:0 ≤ Real.log D:=Real.log_nonneg hD1
  have hC:0 ≤ C:=by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro P hP hL
  let B:=D*(2+P)^2
  have hB1:1 ≤ B:=by
    have hs:1 ≤ (2+P)^2:=by nlinarith only [hP,sq_nonneg P]
    simpa only [one_mul] using (mul_le_mul hD1 hs (by norm_num) hD.le:(1:ℝ)*1 ≤ D*(2+P)^2)
  obtain ⟨N,hN,hNc⟩:=exists_dyadic_count_log hB1
  refine ⟨N,?_,?_,?_,?_⟩
  · have hh:2*P < D*(2+P)^2:=by
      have hd:(2:ℝ) ≤ D:=by dsimp [D]; linarith only [hH1]
      have hx:2*(2+P)^2 ≤ D*(2+P)^2:=mul_le_mul_of_nonneg_right hd (sq_nonneg _)
      nlinarith only [hx,hP,sq_nonneg P]
    exact hh.trans hN
  · have hsH:1 ≤ Real.sqrt H:=by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hH1
    have hsqH:(Real.sqrt H)^2=H:=Real.sq_sqrt hH.le
    have hterm:4096*P*Real.sqrt H < D*(2+P)^2:=by
      have hx:0 ≤ P*(Real.sqrt H)*(Real.sqrt H-1):=mul_nonneg (mul_nonneg hP.le (Real.sqrt_nonneg _)) (sub_nonneg.mpr hsH)
      have hy:0 ≤ H*P^2:=mul_nonneg hH.le (sq_nonneg _)
      dsimp [D]
      nlinarith only [hx,hy,hsqH,hH1,hP,mul_pos hP hH]
    exact hterm.trans hN
  · have hterm:(4096*P)^2*H < D*(2+P)^2:=by
      have hh:P^2 < (2+P)^2:=by nlinarith only [hP]
      have hm:=mul_lt_mul_of_pos_left hh (show 0 < 16777216*H by positivity)
      dsimp [D]
      nlinarith only [hm]
    exact hterm.trans hN
  · have hlog:Real.log B=Real.log D+2*Real.log (2+P):=by
      dsimp [B]
      rw [Real.log_mul (ne_of_gt hD) (ne_of_gt (sq_pos_of_pos (by linarith only [hP]))),Real.log_pow]
      norm_num
    rw [hlog] at hNc
    apply hNc.trans
    have hcoeff:0 ≤ 2+Real.log D/Real.log 2:=by positivity
    have hh:=mul_le_mul_of_nonneg_left hL hcoeff
    dsimp [C]
    calc
      _ = (2+Real.log D/Real.log 2)+(2/Real.log 2)*Real.log (2+P):=by ring
      _ ≤ (2+Real.log D/Real.log 2)*Real.log (2+P)+(2/Real.log 2)*Real.log (2+P):=by linarith only [hh]
      _ = _:=by ring
def quadIndexEquiv:(Fin 4→ℕ) ≃ ℕ×ℕ×ℕ×ℕ where
 toFun k:=(k 0,k 1,k 2,k 3)
 invFun k:=![k.1,k.2.1,k.2.2.1,k.2.2.2]
 left_inv k:=by funext i; fin_cases i <;> rfl
 right_inv k:=by rcases k with ⟨a,b,c,d⟩; rfl
lemma tsum_quad_index (f:(Fin 4→ℕ)→ℝ≥0∞):(∑'k,f k)=∑'np,∑'nt,∑'nf,∑'nr,f ![np,nt,nf,nr]:=by
 have h:=quadIndexEquiv.symm.tsum_eq f
 rw [←h]
 simp only [ENNReal.tsum_prod']
 rfl
lemma ennreal_capped_half_sum:(∑'n:ℕ,ENNReal.ofReal ((2:ℝ)⁻¹^n))=2:=by
 have hsum:Summable (fun n:ℕ=>(2:ℝ)⁻¹^n):=summable_geometric_of_lt_one (by norm_num) (by norm_num)
 rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) hsum]
 rw [tsum_geometric_of_lt_one (by norm_num:(0:ℝ)≤2⁻¹) (by norm_num:(2:ℝ)⁻¹<1)]
 norm_num
lemma ennreal_tsum_indicator_lt (N:ℕ) (c:ℝ≥0∞):(∑'n:ℕ,if n<N then c else 0)=(N:ℝ≥0∞)*c:=by
  classical
  calc
    _ = ∑n∈Finset.range N,if n<N then c else 0:=by
      apply tsum_eq_sum
      intro n hn
      exact ite_eq_right (fun h=>hn (Finset.mem_range.mpr h))
    _ = _:=by
      rw [Finset.sum_ite_of_true (fun n hn=>Finset.mem_range.mp hn)]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
lemma tsum_quad_of_radial_bound (f:(Fin 4→ℕ)→ℝ≥0∞) (N:ℕ) (c:ℝ≥0∞)
    (h:∀np nt nf,(∑'nr,f ![np,nt,nf,nr]) ≤
      (if np<N ∧ nt<N then c*ENNReal.ofReal ((2:ℝ)⁻¹^nf) else 0)):(∑'k,f k) ≤ c*(2*(N:ℝ≥0∞)^2):=by
  classical
  rw [tsum_quad_index]
  calc
    _ ≤ ∑'np,∑'nt,∑'nf,if np<N ∧ nt<N then c*ENNReal.ofReal ((2:ℝ)⁻¹^nf) else 0:=by
      apply ENNReal.tsum_le_tsum
      intro np
      apply ENNReal.tsum_le_tsum
      intro nt
      exact ENNReal.tsum_le_tsum (h np nt)
    _ = ∑'np,∑'nt,if np<N ∧ nt<N then c*2 else 0:=by
      apply tsum_congr
      intro np
      apply tsum_congr
      intro nt
      by_cases hb:np<N ∧ nt<N
      · simp only [ite_eq_left hb,ENNReal.tsum_mul_left,ennreal_capped_half_sum]
      · simp only [ite_eq_right hb,tsum_zero]
    _ = ∑'np,if np<N then ∑'nt,if nt<N then c*2 else 0 else 0:=by
      apply tsum_congr
      intro np
      by_cases hp:np<N <;> simp [hp]
    _ = c*(2*(N:ℝ≥0∞)^2):=by
      rw [ennreal_tsum_indicator_lt]
      simp only [ennreal_tsum_indicator_lt]
      ring
lemma Admissible.projected_source_stable_far_bound {d:Datum} (hd₀ : Admissible d):∃C:ℝ,0 ≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0 ≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX:ReceiverCurve T) (S:Set Phase) (Q:Set (Fin 4→ℕ)) (k:Fin 4→ℕ)
        (a b w M A P:ℝ),
      IsCompact S → tsupport (fun z=>s.f (0,z))⊆S →
      0 ≤ a → b ≤ T → b-a ≤ (w/P)^2 →
      0 < M → 0 ≤ A → 0 < P → 1 ≤ Real.log (2+P) → 1 ≤ w → w ≤ P →
      sourceRepresentative (k 0) ≤ 128*P →
      cappedRepresentative (k 1) ≤ cappedRepresentative (k 2)/16 →
      32 ≤ cappedRepresentative (k 2)*w →
      1/32 ≤ sourceRepresentative (k 0)*cappedRepresentative (k 1)*
        Real.sqrt (max 1 T*cappedRepresentative (k 3)) →
      (∀t∈Icc a b,w/16 ≤ ‖(zX t).2‖) →
      IncrementBootstrap (fun t=>(zX t).2) T M A P (Real.log (2+P)) →
      (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P (Real.log (2+P))) →
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=representativeClosedBin T w k
      let E:=s.E_cap
      (∫⁻z:ConeCoordinate,physicalProjectedSourceDensity s X V B T w Q z
        ∂physicalBinMeasure V B (Icc a b)) ≤
      ENNReal.ofReal (C*E*(1+16384*(M+Real.sqrt A))*w*Real.sqrt (Real.log (2+P))):=by
  obtain ⟨C,hC,hbound⟩:=hd₀.projected_source_baseline_radius_bound
  refine ⟨8196*C,by positivity,?_⟩
  intro s T F hs hT h0 zX S Q k a b w M A P hS hS0 ha hb hab hM hA hP hL hw hwP
    hpP hsmall hwφ hfar hband HX HZ
  dsimp only
  let p:=sourceRepresentative (k 0)
  let θ:=cappedRepresentative (k 1)
  let φ:=cappedRepresentative (k 2)
  let r:=max 1 T*cappedRepresentative (k 3)
  let L:=Real.log (2+P)
  let I:=(w/P)^2
  let lam:=stabilityLength P 16384 M A p w φ
  let len:=min I (lam/2)
  let m:=min p w/128
  let E:=s.E_cap
  have hp1:1 ≤ p:=by
    have hh:(1:ℝ) ≤ 2^(k 0):=one_le_pow₀ (by norm_num)
    dsimp [p,sourceRepresentative]
    linarith only [hh]
  have hp:0 < p:=zero_lt_one.trans_le hp1
  have hw0:0 < w:=zero_lt_one.trans_le hw
  have hθ : 0 < θ:=cappedRepresentative_pos _
  have hφ : 0 < φ:=cappedRepresentative_pos _
  have hr:0 < r:=mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (cappedRepresentative_pos _)
  have hθφ : θ ≤ φ:=by change θ≤φ/16 at hsmall; linarith only [hsmall,hφ]
  have hI:0 < I:=sq_pos_of_pos (div_pos hw0 hP)
  have hlam:0 < lam:=stabilityLength_pos hP (by norm_num) hM hp hw0 hφ
  have hlen:0 < len:=lt_min hI (by positivity)
  have hlenI:len ≤ I:=min_le_left _ _
  have hlenlam:2*len ≤ lam:=by
    have hh:len ≤ lam/2:=min_le_right _ _
    linarith only [hh]
  have hm:0 < m:=div_pos (lt_min hp hw0) (by norm_num)
  have hmq:m ≤ p/128:=div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hmw:m ≤ w/8:=by
    have hh:min p w ≤ w:=min_le_right _ _
    dsimp [m]
    linarith only [hh,hw0]
  have hstable:2*len ≤ (128*(P/m)*(M/φ+Real.sqrt (A*L/φ)))⁻¹^2:=by
    dsimp only [m,L]
    rw [stability_massScale_identity]
    convert hlenlam using 1; norm_num [lam]
  have hbnd:=hbound s T F hs hT h0 zX S Q k a b I len w M A P L m 128
    hS hS0 ha hb hlen hlenI hab hM hA hP (by dsimp [L]; linarith only [hL]) hm hw0 (by norm_num)
    hmq hmw hsmall hwφ hstable hband HX HZ
  have hscale:=direction_source_far_scale hP hL (show (0:ℝ) < 16384 by norm_num)
    hM hA hp1 hw hθ hr hφ (cappedRepresentative_le_one _) hθφ hpP hwP hfar
  have hE:0 ≤ E:=hs.energy_nonneg
  apply hbnd.trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ C*E*(8196*(1+16384*(M+Real.sqrt A))*w*Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hscale (mul_nonneg hC hE)
    _ = _:=by dsimp [E,L]; ring
lemma tsum_quad_cutoff_bound (f:(Fin 4→ℕ)→ℝ≥0∞) (N:ℕ) (c:ℝ≥0∞)
    (h:∀k,f k ≤ if ∀i,k i<N then c else 0):(∑'k,f k) ≤ c*(N:ℝ≥0∞)^4:=by
  classical
  have he (np nt nf nr:ℕ):(∀i:Fin 4,(![np,nt,nf,nr]:Fin 4→ℕ) i<N) ↔
      np<N ∧ nt<N ∧ nf<N ∧ nr<N:=by simp [Fin.forall_fin_succ]
  calc
    _ ≤ ∑'k,if ∀i,k i<N then c else 0:=ENNReal.tsum_le_tsum h
    _ = ∑'np,∑'nt,∑'nf,∑'nr,if np<N ∧ nt<N ∧ nf<N ∧ nr<N then c else 0:=by
      rw [tsum_quad_index]
      simp_rw [he]
    _ = ∑'np,if np<N then ∑'nt,if nt<N then ∑'nf,if nf<N then ∑'nr,if nr<N then c else 0 else 0 else 0 else 0:=by
      apply tsum_congr
      intro np
      by_cases hp:np<N
      · simp only [hp,true_and,ite_true]
        apply tsum_congr
        intro nt
        by_cases ht:nt<N
        · simp only [ht,true_and,ite_true]
          apply tsum_congr
          intro nf
          by_cases hf:nf<N <;> simp [hf]
        · simp [ht]
      · simp [hp]
    _ = c*(N:ℝ≥0∞)^4:=by simp only [ennreal_tsum_indicator_lt]; ring
lemma Admissible.projected_source_stable_far_sum {d:Datum} (hd₀ : Admissible d):∃C:ℝ,0 ≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0 ≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX:ReceiverCurve T) (S:Set Phase) (Q:Set (Fin 4→ℕ)) (N:ℕ)
        (a b w M A P:ℝ),
      IsCompact S → tsupport (fun z=>s.f (0,z))⊆S →
      0 ≤ a → b ≤ T → b-a ≤ (w/P)^2 →
      0 < M → 0 ≤ A → 0 < P → 1 ≤ Real.log (2+P) → 1 ≤ w → w ≤ P →
      (∀t∈Icc a b,w/16 ≤ ‖(zX t).2‖) →
      IncrementBootstrap (fun t=>(zX t).2) T M A P (Real.log (2+P)) →
      (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P (Real.log (2+P))) →
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let sector:Set (Fin 4→ℕ):={k | (∀i,k i<N) ∧ sourceRepresentative (k 0) ≤ 128*P ∧
        cappedRepresentative (k 1) ≤ cappedRepresentative (k 2)/16 ∧
        32 ≤ cappedRepresentative (k 2)*w ∧
        1/32 ≤ sourceRepresentative (k 0)*cappedRepresentative (k 1)*
          Real.sqrt (max 1 T*cappedRepresentative (k 3))}
      let E:=s.E_cap
      (∑'k:Fin 4→ℕ,sector.indicator (fun k=>∫⁻z:ConeCoordinate,
        physicalProjectedSourceDensity s X V (representativeClosedBin T w k) T w Q z
          ∂physicalBinMeasure V (representativeClosedBin T w k) (Icc a b)) k) ≤
      ENNReal.ofReal (C*E*(1+16384*(M+Real.sqrt A))*w*
        Real.sqrt (Real.log (2+P))*(N:ℝ)^4):=by
  classical
  obtain ⟨C,hC,hbound⟩:=hd₀.projected_source_stable_far_bound
  refine ⟨C,hC,?_⟩
  intro s T F hs hT h0 zX S Q N a b w M A P hS hS0 ha hb hab hM hA hP hL hw hwP hband HX HZ
  dsimp only
  let E:=s.E_cap
  let c:=C*E*(1+16384*(M+Real.sqrt A))*w*Real.sqrt (Real.log (2+P))
  let sector:Set (Fin 4→ℕ):={k | (∀i,k i<N) ∧ sourceRepresentative (k 0) ≤ 128*P ∧
    cappedRepresentative (k 1) ≤ cappedRepresentative (k 2)/16 ∧
    32 ≤ cappedRepresentative (k 2)*w ∧
    1/32 ≤ sourceRepresentative (k 0)*cappedRepresentative (k 1)*
      Real.sqrt (max 1 T*cappedRepresentative (k 3))}
  let f:=sector.indicator (fun k=>∫⁻z:ConeCoordinate,
    physicalProjectedSourceDensity s (fun t=>(prefixCurve T zX t).1)
      (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) T w Q z
        ∂physicalBinMeasure (fun t=>(prefixCurve T zX t).2)
          (representativeClosedBin T w k) (Icc a b))
  have hE:0 ≤ E:=hs.energy_nonneg
  have hc:0 ≤ c:=by dsimp [c]; positivity
  have hbin (k:Fin 4→ℕ):f k ≤ if ∀i,k i<N then ENNReal.ofReal c else 0:=by
    by_cases hk:k∈sector
    · have he:f k = ∫⁻z:ConeCoordinate,
          physicalProjectedSourceDensity s (fun t=>(prefixCurve T zX t).1)
            (fun t=>(prefixCurve T zX t).2) (representativeClosedBin T w k) T w Q z
            ∂physicalBinMeasure (fun t=>(prefixCurve T zX t).2)
              (representativeClosedBin T w k) (Icc a b):=indicator_of_mem hk _
      rw [he,ite_eq_left hk.1]
      exact hbound s T F hs hT h0 zX S Q k a b w M A P hS hS0 ha hb hab hM hA hP hL hw hwP
        hk.2.1 hk.2.2.1 hk.2.2.2.1 hk.2.2.2.2 hband HX HZ
    · have he:f k=0:=indicator_of_notMem hk _
      rw [he]
      exact bot_le
  have hsum:=tsum_quad_cutoff_bound f N (ENNReal.ofReal c) hbin
  apply hsum.trans_eq
  rw [show (N:ℝ≥0∞)^4=ENNReal.ofReal ((N:ℝ)^4) by
    rw [ENNReal.ofReal_pow (Nat.cast_nonneg N),ENNReal.ofReal_natCast],←ENNReal.ofReal_mul hc]
lemma Admissible.projected_source_stable_far_log_sum {d:Datum} (hd₀ : Admissible d)
    (T₀ : ℝ):∃C:ℝ,0 ≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0 ≤ T → T ≤ T₀ → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX:ReceiverCurve T) (S:Set Phase) (Q:Set (Fin 4→ℕ))
        (a b w M A P:ℝ),
      IsCompact S → tsupport (fun z=>s.f (0,z))⊆S →
      0 ≤ a → b ≤ T → b-a ≤ (w/P)^2 →
      0 < M → 0 ≤ A → 0 < P → 1 ≤ Real.log (2+P) → 1 ≤ w → w ≤ P →
      (∀t∈Icc a b,w/16 ≤ ‖(zX t).2‖) →
      IncrementBootstrap (fun t=>(zX t).2) T M A P (Real.log (2+P)) →
      (∀z∈S,IncrementBootstrap (fun t=>(F.flow z t).2) T M A P (Real.log (2+P))) →
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let sector:Set (Fin 4→ℕ):={k | sourceRepresentative (k 0) ≤ 128*P ∧
        cappedRepresentative (k 1) ≤ cappedRepresentative (k 2)/16 ∧
        32 ≤ cappedRepresentative (k 2)*w ∧
        1/32 ≤ sourceRepresentative (k 0)*cappedRepresentative (k 1)*
          Real.sqrt (max 1 T*cappedRepresentative (k 3))}
      let E:=s.E_cap
      (∑'k:Fin 4→ℕ,sector.indicator (fun k=>∫⁻z:ConeCoordinate,
        physicalProjectedSourceDensity s X V (representativeClosedBin T w k) T w Q z
          ∂physicalBinMeasure V (representativeClosedBin T w k) (Icc a b)) k) ≤
      ENNReal.ofReal (C*E*(1+16384*(M+Real.sqrt A))*w*(Real.log (2+P))^5):=by
  classical
  obtain ⟨Cs,hCs,hsum⟩:=hd₀.projected_source_stable_far_sum
  obtain ⟨Cn,hCn,hcount⟩:=exists_far_dyadic_count T₀
  refine ⟨Cs*Cn^4,by positivity,?_⟩
  intro s T F hs hT hTT h0 zX S Q a b w M A P hS hS0 ha hb hab hM hA hP hL hw hwP
    hband HX HZ
  dsimp only
  let E:=s.E_cap
  let sector:Set (Fin 4→ℕ):={k | sourceRepresentative (k 0) ≤ 128*P ∧
    cappedRepresentative (k 1) ≤ cappedRepresentative (k 2)/16 ∧
    32 ≤ cappedRepresentative (k 2)*w ∧
    1/32 ≤ sourceRepresentative (k 0)*cappedRepresentative (k 1)*
      Real.sqrt (max 1 T*cappedRepresentative (k 3))}
  obtain ⟨N,hN0,hN1,hN3,hNc⟩:=hcount P hP hL
  have hH:max (1:ℝ) T ≤ max 1 T₀:=max_le_max_left 1 hTT
  have hN1' : 4096*P*Real.sqrt (max 1 T) < (2:ℝ)^N :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)).trans_lt hN1
  have hN3' : (4096*P)^2*max 1 T < (2:ℝ)^N :=
    (mul_le_mul_of_nonneg_left hH (sq_nonneg _)).trans_lt hN3
  have hidx (k:Fin 4→ℕ) (hk:k∈sector):∀i,k i<N:=by
    have hφ : 0 < cappedRepresentative (k 2):=cappedRepresentative_pos _
    have hθφ : cappedRepresentative (k 1) ≤ cappedRepresentative (k 2):=by
      have hh:=hk.2.1
      linarith only [hh,hφ]
    exact direction_far_indices hP hk.1 hθφ hk.2.2.2 hN0 hN1' hN3'
  have heq:{k:Fin 4→ℕ | (∀i,k i<N) ∧ sourceRepresentative (k 0) ≤ 128*P ∧
      cappedRepresentative (k 1) ≤ cappedRepresentative (k 2)/16 ∧
      32 ≤ cappedRepresentative (k 2)*w ∧
      1/32 ≤ sourceRepresentative (k 0)*cappedRepresentative (k 1)*
        Real.sqrt (max 1 T*cappedRepresentative (k 3))} = sector:=by
    ext k
    exact ⟨fun hk=>hk.2,fun hk=>⟨hidx k hk,hk⟩⟩
  have hbnd:=hsum s T F hs hT h0 zX S Q N a b w M A P hS hS0 ha hb hab hM hA hP hL hw hwP
    hband HX HZ
  dsimp only at hbnd
  rw [heq] at hbnd
  have hE:0 ≤ E:=hs.energy_nonneg
  have hL0:0 ≤ Real.log (2+P):=zero_le_one.trans hL
  have hroot:Real.sqrt (Real.log (2+P)) ≤ Real.log (2+P):=Real.sqrt_le_self_iff.mpr (Or.inr hL)
  have hpower:(N:ℝ)^4 ≤ (Cn*Real.log (2+P))^4:=pow_le_pow_left₀ (Nat.cast_nonneg N) hNc _
  have hscalar:Real.sqrt (Real.log (2+P))*(N:ℝ)^4 ≤ Cn^4*(Real.log (2+P))^5:=by
    calc
      _ ≤ Real.log (2+P)*(Cn*Real.log (2+P))^4:=mul_le_mul hroot hpower (by positivity) hL0
      _ = _:=by ring
  apply hbnd.trans
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (Cs*E*(1+16384*(M+Real.sqrt A))*w)*(Real.sqrt (Real.log (2+P))*(N:ℝ)^4):=by ring
    _ ≤ (Cs*E*(1+16384*(M+Real.sqrt A))*w)*(Cn^4*(Real.log (2+P))^5) :=
      mul_le_mul_of_nonneg_left hscalar (by positivity)
    _ = _:=by dsimp [E]; ring
lemma representativeClosedBin_source_indices {T w:ℝ} {k:Fin 4→ℕ} {N:ℕ}
    {v n a:Vec} (hn : ‖n‖=1)
    (hv:v∈coneBinMomentumSet (representativeClosedBin T w k) n a)
    (hP:1024*q v≤(2:ℝ)^N):k 0<N ∧ k 1<N:=by
  have hq:=q_pos v
  have hθ:=cappedRepresentative_pos (k 1)
  have heq:=cappedRepresentative_mul_pow (k 1)
  have he:=source_angle_coordinate_lower v n hn
  have hlo:sourceRepresentative (k 0)/128≤ q v:=hv.1.1
  have hhi:1-dot n (velocity v)≤8*(cappedRepresentative (k 1))^2:=hv.2.1.2
  have hroot:Real.sqrt ((1-dot n (velocity v))/2)≤2*cappedRepresentative (k 1):=by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith only [hhi]
  have hqθ : 1/2≤2*q v*cappedRepresentative (k 1) :=
    he.trans (by nlinarith only [mul_le_mul_of_nonneg_left hroot hq.le])
  constructor
  · by_contra hc
    have hp:(2:ℝ)^N≤(2:ℝ)^(k 0):=pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_gt hc)
    dsimp [sourceRepresentative] at hlo
    nlinarith only [hP,hp,hlo,hq]
  · by_contra hc
    have hp:(2:ℝ)^N≤(2:ℝ)^(k 1):=pow_le_pow_right₀ (by norm_num) (Nat.le_of_not_gt hc)
    have hh:=mul_le_mul_of_nonneg_right (hP.trans hp) hθ.le
    nlinarith only [hh,heq,hqθ]
lemma PhaseFlowOn.eulerian_supported_momentum {s:Solution} {T P:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T)
    (hP:∀z,s.f (0,z)≠0→∀r∈Icc 0 T,q (F.flow z r).2≤ P)
    {r:ℝ} (hr:r∈Icc 0 T) (x v:Vec) (hf:s.f (r,(x,v))≠0):q v≤ P:=by
  have hf0:s.f (0,inversePhase F.flow (r,(x,v)))≠0:=by
    rwa [←F.transport_inverse hs.f_smooth hs.vlasov hr]
  have hh:=hP (inversePhase F.flow (r,(x,v))) hf0 r hr
  simpa only [F.flow_inversePhase hr] using hh
lemma exists_source_dyadic_count:∃C:ℝ,0≤ C ∧ ∀P:ℝ,
    0<P → 1≤ Real.log (2+P) → ∃N:ℕ,1024*P≤(2:ℝ)^N ∧ (N:ℝ)≤ C*Real.log (2+P):=by
  obtain ⟨C,hC,hcount⟩:=exists_far_dyadic_count 0
  refine ⟨C,hC,?_⟩
  intro P hP hL
  obtain ⟨N,_hN0,hN1,_hN3,hNc⟩:=hcount P hP hL
  refine ⟨N,?_,hNc⟩
  norm_num at hN1
  linarith only [hN1,hP]
lemma Admissible.projected_source_near_bin {d:Datum} (hd₀ : Admissible d):∃ Cg Cb c:ℝ,0≤ Cg ∧ 0≤ Cb ∧ 0≤ c ∧
    ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX:ReceiverCurve T) (S:Set Phase) (Q:Set (Fin 4→ℕ)) (k:Fin 4→ℕ)
        (a b I w:ℝ),
      IsCompact S → tsupport (fun z=>s.f (0,z))⊆S →
      0≤ a → b≤ T → 0<I → b-a≤ I → 0<w →
      cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/16 →
      (∀t∈Icc a b,w/16≤‖(zX t).2‖) →
      let p:=sourceRepresentative (k 0)
      let θ:=cappedRepresentative (k 1)
      let φ:=cappedRepresentative (k 2)
      let r:=max 1 T*cappedRepresentative (k 3)
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=representativeClosedBin T w k
      let E:=s.E_cap
      (∫⁻z:ConeCoordinate,physicalProjectedSourceDensity s X V B T w Q z
        ∂physicalBinMeasure V B (Icc a b))≤
      ENNReal.ofReal (128*(3840+94080000*c)*φ^2/(p*θ^2))*
        ((ENNReal.ofReal (20*I*E))^(1/2:ℝ)*
          ((ENNReal.ofReal (128*Cg*p^3*θ^2))^2*ENNReal.ofReal (768*I*r*φ^2))^(1/2:ℝ))+
      ENNReal.ofReal (128*(3840+94080000*c)*φ/p)*
        ((ENNReal.ofReal (40*(I+2*r)*E))^(1/2:ℝ)*
          ((ENNReal.ofReal (128*Cb*p^3*θ^2))^2*ENNReal.ofReal (768*I*r*φ^2))^(1/2:ℝ)):=by
  obtain ⟨Cg,Cb,c,hCg,hCb,hc,hsource⟩:=hd₀.projected_source_two_budget_bound
  refine ⟨Cg,Cb,c,hCg,hCb,hc,?_⟩
  intro s T F hs hT h0 zX S Q k a b I w hS hS0 ha hb hI hab hw hsmall hband
  dsimp only
  let p:=sourceRepresentative (k 0)
  let θ:=cappedRepresentative (k 1)
  let φ:=cappedRepresentative (k 2)
  let r:=max 1 T*cappedRepresentative (k 3)
  let B:=representativeClosedBin T w k
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  let E:=s.E_cap
  have hp:0 < p:=by dsimp [p,sourceRepresentative]; positivity
  have hθ : 0 < θ:=cappedRepresentative_pos _
  have hφ : 0 < φ:=cappedRepresentative_pos _
  have hr:0 < r:=mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (cappedRepresentative_pos _)
  have hBmax:B.rmax=2*r:=by dsimp [B,representativeClosedBin,r]; ring
  have hBmin:B.rmin=r/2:=rfl
  have hE:0 ≤ E:=hs.energy_nonneg
  have hJ:Icc a b⊆Icc 0 T:=Icc_subset_Icc ha hb
  have hdsmall:B.dmax ≤ φ^2/32:=by
    change 8*θ^2 ≤ φ^2/32
    have ht : θ ≤ φ/16:=hsmall
    nlinarith only [sq_le_sq₀ hθ.le (by positivity:0 ≤ φ/16) |>.mpr ht]
  have hvol:volume (Icc a b)≤ ENNReal.ofReal I:=by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_le_ofReal hab
  have hmeasure:volume (Icc a b)*ENNReal.ofReal (B.rmax-B.rmin)*ENNReal.ofReal (384*φ^2)≤
      ENNReal.ofReal (768*I*r*φ^2):=by
    calc
      _ ≤ ENNReal.ofReal I*ENNReal.ofReal (2*r)*ENNReal.ofReal (384*φ^2):=by
        apply mul_le_mul' (mul_le_mul' hvol _) le_rfl
        apply ENNReal.ofReal_le_ofReal
        rw [hBmax,hBmin]
        linarith only [hr]
      _ = _:=by
        rw [←ENNReal.ofReal_mul hI.le,←ENNReal.ofReal_mul (by positivity:0≤ I*(2*r))]
        congr 1
        ring
  have hgood:ENNReal.ofReal I*goodFieldBudget s X (fun t=>velocity (V t)) 1 a b I (k 2)  ≤
      ENNReal.ofReal (20*I*E):=by
    have hh:=(ENNReal.le_tsum (k 2)).trans
      (hs.goodFieldBudget_uniform X (fun t=>velocity (V t)) 1 hJ hI hab)
    calc
      _  ≤  ENNReal.ofReal I*((4*1+1:ℕ)*ENNReal.ofReal (4*E)):=mul_le_mul' le_rfl hh
      _ = _:=by
        change ENNReal.ofReal I*(5*ENNReal.ofReal (4*E))=_
        rw [←ENNReal.ofReal_ofNat (n:=5),←ENNReal.ofReal_mul (by norm_num:(0:ℝ) ≤ 5),
          ←ENNReal.ofReal_mul hI.le]
        congr 1
        ring
  have hmag:ENNReal.ofReal (2*I)*magneticFieldBudget s F.flow zX T 1
      (max 0 (a-B.rmax)) (min T (b-B.rmin)) I (k 2)  ≤
      ENNReal.ofReal (40*(I+2*r)*E):=by
    have hsub:Icc (max 0 (a-B.rmax)) (min T (b-B.rmin))⊆Icc 0 T :=
      Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
    have hh:min T (b-B.rmin)-max 0 (a-B.rmax)  ≤  (1+2*r/I)*I:=by
      have hb':=min_le_right T (b-B.rmin)
      have ha':=le_max_right 0 (a-B.rmax)
      rw [hBmax] at ha'
      rw [hBmin] at hb'
      have he:(1+2*r/I)*I=I+2*r:=by field_simp
      rw [hBmin,hBmax,he]
      linarith only [hab,hb',ha',hr]
    have hh:=(ENNReal.le_tsum (k 2)).trans
      (hs.magneticFieldBudget_uniform F.flow zX 1 hsub hI (by positivity:0 ≤ 1+2*r/I) hh)
    calc
      _  ≤  ENNReal.ofReal (2*I)*((2*(4*1+1):ℕ)*ENNReal.ofReal (1+2*r/I)*ENNReal.ofReal (2*E)) :=
        mul_le_mul' le_rfl hh
      _ = _:=by
        change ENNReal.ofReal (2*I)*(10*ENNReal.ofReal (1+2*r/I)*ENNReal.ofReal (2*E))=_
        rw [←ENNReal.ofReal_ofNat (n:=10),←ENNReal.ofReal_mul (by norm_num:(0:ℝ) ≤ 10),
          ←ENNReal.ofReal_mul (by positivity:0 ≤ 10*(1+2*r/I)),
          ←ENNReal.ofReal_mul (by positivity:0 ≤ 2*I)]
        congr 1
        field_simp [hI.ne']
        ring
  have hband' (t:ℝ) (ht:t∈Icc a b):w/16 ≤ ‖V t‖:=by
    simpa only [V,prefixCurve,prefixClamp_eq (hJ ht)] using hband t ht
  have hangle (D:ℝ) (hD:D∈Icc B.Dmin B.Dmax):DyadicWindow 1 (k 2) (Real.sqrt (D/2)) :=
    dyadicWindow_one_sqrt (k 2)
      (by simpa only [B,representativeClosedBin,cappedRepresentative,inv_pow] using hD.1)
      (by simpa only [B,representativeClosedBin,cappedRepresentative,inv_pow] using hD.2)
  have hn:=hsource s T F hs hT h0 zX B S Q a b I w (p/128) p θ φ 1 1 (k 2)
    hS hS0 hJ hI hw (by positivity) hp hθ hφ (by norm_num)
    (by change 0 < r/2; positivity) (by change 0 < φ^2/2; positivity)
    le_rfl (by change p/32 ≤ p; linarith only [hp]) le_rfl le_rfl le_rfl le_rfl
    (by norm_num [B,representativeClosedBin]) (hdsmall.trans (by change φ^2/32 ≤ φ^2/2; nlinarith only [sq_nonneg φ]))
    hangle hband'
  dsimp only at hn
  have hθ1 : θ ≤ 1:=cappedRepresentative_le_one _
  simp only [min_eq_left hθ1] at hn
  have heqG:(3840+94080000*c)*φ^2/(p/128*θ^2)=128*(3840+94080000*c)*φ^2/(p*θ^2):=by ring
  have heqB:(3840+94080000*c)*φ/(p/128)=128*(3840+94080000*c)*φ/p:=by ring
  rw [heqG,heqB] at hn
  apply hn.trans
  apply add_le_add
  · apply mul_le_mul' le_rfl
    apply mul_le_mul' (ENNReal.rpow_le_rpow hgood (by norm_num))
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact (min_le_left _ _).trans (mul_le_mul' le_rfl hmeasure)
  · apply mul_le_mul' le_rfl
    apply mul_le_mul' (ENNReal.rpow_le_rpow hmag (by norm_num))
    apply ENNReal.rpow_le_rpow _ (by norm_num)
    exact (min_le_left _ _).trans (mul_le_mul' le_rfl hmeasure)
lemma sqrt_near_product {a b I E r φ D:ℝ} (ha:0≤a) (hb:0≤b)
    (hI:0≤I) (hE:0≤E) (hr:0≤r) (hφ : 0≤φ) (hD:0≤D):Real.sqrt (a*E)*Real.sqrt (D^2*(b*I*r*φ^2))=
      D*φ*Real.sqrt (a*I)*Real.sqrt (b*E)*Real.sqrt r:=by
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hD]
  calc
    _ = D*Real.sqrt ((a*E)*(b*I*r*φ^2)):=by
      rw [Real.sqrt_mul (mul_nonneg ha hE)]
      ring
    _ = D*Real.sqrt ((a*I)*(b*E)*r*φ^2):=by congr 2; ring
    _ = _:=by
      rw [Real.sqrt_mul (by positivity:0≤(a*I)*(b*E)*r),
        Real.sqrt_sq hφ,Real.sqrt_mul (by positivity:0≤(a*I)*(b*E)),
        Real.sqrt_mul (mul_nonneg ha hI)]
      ring
lemma source_near_good_scalar {K C I E r φ p θ : ℝ}
    (hC:0≤ C) (hI:0≤ I) (hE:0≤ E) (hr:0≤ r) (hφ : 0≤φ)
    (hp:0<p) (hθ : 0<θ):(K*φ^2/(p*θ^2))*(Real.sqrt (20*I*E)*
      Real.sqrt ((128*C*p^3*θ^2)^2*(768*I*r*φ^2)))=
    (128*K*C*Real.sqrt 15360)*Real.sqrt E*I*p^2*φ^3*Real.sqrt r:=by
  rw [sqrt_near_product (by positivity:0≤20*I) (by norm_num:(0:ℝ)≤768)
    hI hE hr hφ (by positivity)]
  rw [show (20:ℝ)*I*I=20*(I:ℝ)^2 from by ring,Real.sqrt_mul (by norm_num:(0:ℝ)≤20),Real.sqrt_sq hI,
    Real.sqrt_mul (by norm_num:(0:ℝ)≤768)]
  have he:Real.sqrt (20:ℝ)*Real.sqrt 768=Real.sqrt 15360:=by
    rw [←Real.sqrt_mul (by norm_num:(0:ℝ)≤20)]
    norm_num
  calc
    _ = (128*K*C*(Real.sqrt 20*Real.sqrt 768))*Real.sqrt E*I*p^2*φ^3*Real.sqrt r:=by
      field_simp
    _ = _:=by rw [he]
lemma source_near_magnetic_scalar {K C I E r φ p θ : ℝ}
    (hC:0≤ C) (hI:0≤ I) (hE:0≤ E) (hr:0≤ r) (hφ : 0≤φ)
    (hp:0<p):(K*φ/p)*(Real.sqrt (40*(I+2*r)*E)*
      Real.sqrt ((128*C*p^3*θ^2)^2*(768*I*r*φ^2)))=
    (128*K*C*Real.sqrt 30720)*Real.sqrt E*Real.sqrt I*Real.sqrt (I+2*r)*
      p^2*θ^2*φ^2*Real.sqrt r:=by
  rw [sqrt_near_product (by positivity:0≤40*(I+2*r)) (by norm_num:(0:ℝ)≤768)
    hI hE hr hφ (by positivity)]
  rw [Real.sqrt_mul (by positivity:0≤40*(I+2*r)),
    Real.sqrt_mul (by norm_num:(0:ℝ)≤40),Real.sqrt_mul (by norm_num:(0:ℝ)≤768)]
  have he:Real.sqrt (40:ℝ)*Real.sqrt 768=Real.sqrt 30720:=by
    rw [←Real.sqrt_mul (by norm_num:(0:ℝ)≤40)]
    norm_num
  calc
    _ = (128*K*C*(Real.sqrt 40*Real.sqrt 768))*Real.sqrt E*Real.sqrt I*Real.sqrt (I+2*r)*
        p^2*θ^2*φ^2*Real.sqrt r:=by
      field_simp
    _ = _:=by rw [he]
lemma source_near_ennreal_scalar {K Cg Cb I E r φ p θ : ℝ}
    (hK:0≤ K) (hCg:0≤ Cg) (hCb:0≤ Cb) (hI:0≤ I) (hE:0≤ E)
    (hr:0≤ r) (hφ : 0≤φ) (hp:0<p) (hθ : 0<θ):ENNReal.ofReal (K*φ^2/(p*θ^2))*
        ((ENNReal.ofReal (20*I*E))^(1/2:ℝ)*
          ((ENNReal.ofReal (128*Cg*p^3*θ^2))^2*ENNReal.ofReal (768*I*r*φ^2))^(1/2:ℝ))+
      ENNReal.ofReal (K*φ/p)*
        ((ENNReal.ofReal (40*(I+2*r)*E))^(1/2:ℝ)*
          ((ENNReal.ofReal (128*Cb*p^3*θ^2))^2*ENNReal.ofReal (768*I*r*φ^2))^(1/2:ℝ)) =
    ENNReal.ofReal ((128*K*Cg*Real.sqrt 15360)*Real.sqrt E*I*p^2*φ^3*Real.sqrt r+
      (128*K*Cb*Real.sqrt 30720)*Real.sqrt E*Real.sqrt I*Real.sqrt (I+2*r)*
        p^2*θ^2*φ^2*Real.sqrt r):=by
  rw [←ENNReal.ofReal_pow (by positivity:0≤128*Cg*p^3*θ^2),
    ←ENNReal.ofReal_pow (by positivity:0≤128*Cb*p^3*θ^2),
    ←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (sq_nonneg _)]
  rw [ennreal_half_ofReal (by positivity),ennreal_half_ofReal (by positivity),
    ennreal_half_ofReal (by positivity),ennreal_half_ofReal (by positivity)]
  rw [←ENNReal.ofReal_mul (Real.sqrt_nonneg _),←ENNReal.ofReal_mul (by positivity:0≤ K*φ^2/(p*θ^2)),
    ←ENNReal.ofReal_mul (Real.sqrt_nonneg _),←ENNReal.ofReal_mul (by positivity:0≤ K*φ/p),
    source_near_good_scalar hCg hI hE hr hφ hp hθ,
    source_near_magnetic_scalar hCb hI hE hr hφ hp,
    ←ENNReal.ofReal_add (by positivity) (by positivity)]
lemma Admissible.projected_source_near_real_bin {d:Datum} (hd₀ : Admissible d):∃ Cg Cb:ℝ,0≤ Cg ∧ 0≤ Cb ∧
    ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX:ReceiverCurve T) (S:Set Phase) (Q:Set (Fin 4→ℕ)) (k:Fin 4→ℕ)
        (a b I w:ℝ),
      IsCompact S → tsupport (fun z=>s.f (0,z))⊆S →
      0≤ a → b≤ T → 0<I → b-a≤ I → 0<w →
      cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/16 →
      (∀t∈Icc a b,w/16≤‖(zX t).2‖) →
      let p:=sourceRepresentative (k 0)
      let θ:=cappedRepresentative (k 1)
      let φ:=cappedRepresentative (k 2)
      let r:=max 1 T*cappedRepresentative (k 3)
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let B:=representativeClosedBin T w k
      let E:=s.E_cap
      (∫⁻z:ConeCoordinate,physicalProjectedSourceDensity s X V B T w Q z
        ∂physicalBinMeasure V B (Icc a b))≤
      ENNReal.ofReal (Cg*Real.sqrt E*I*p^2*φ^3*Real.sqrt r+
        Cb*Real.sqrt E*Real.sqrt I*Real.sqrt (I+2*r)*p^2*θ^2*φ^2*Real.sqrt r):=by
  obtain ⟨Cg,Cb,c,hCg,hCb,hc,hnear⟩:=hd₀.projected_source_near_bin
  let K:=128*(3840+94080000*c)
  have hK:0≤ K:=by dsimp [K]; positivity
  refine ⟨128*K*Cg*Real.sqrt 15360,128*K*Cb*Real.sqrt 30720,by positivity,by positivity,?_⟩
  intro s T F hs hT h0 zX S Q k a b I w hS hS0 ha hb hI hab hw hsmall hband
  have hh:=hnear s T F hs hT h0 zX S Q k a b I w hS hS0 ha hb hI hab hw hsmall hband
  apply hh.trans_eq
  apply source_near_ennreal_scalar hK hCg hCb hI.le
    (hs.energy_nonneg)
    (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (cappedRepresentative_pos _).le)
    (cappedRepresentative_pos _).le
    (by dsimp [sourceRepresentative]; positivity) (cappedRepresentative_pos _)
lemma capped_radius_sqrt_sum {H:ℝ} (hH:1≤ H):(∑'n:ℕ,ENNReal.ofReal (Real.sqrt (H*cappedRepresentative n)))≤ ENNReal.ofReal (4*H):=by
  have hH0:0≤ H:=zero_le_one.trans hH
  have hs:Real.sqrt H≤ H:=(Real.sqrt_le_iff.mpr ⟨hH0,by nlinarith only [hH]⟩)
  have hhalf:Real.sqrt ((2:ℝ)⁻¹)≤3/4:=(Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hpow (n:ℕ):Real.sqrt (cappedRepresentative n)≤(3/4:ℝ)^n:=by
    induction n with
    | zero=>norm_num [cappedRepresentative]
    | succ n ih =>
      rw [cappedRepresentative,pow_succ,Real.sqrt_mul (by positivity)]
      rw [pow_succ]
      exact mul_le_mul ih hhalf (Real.sqrt_nonneg _) (by positivity)
  have hpoint (n:ℕ):ENNReal.ofReal (Real.sqrt (H*cappedRepresentative n))≤
      ENNReal.ofReal H*ENNReal.ofReal ((3/4:ℝ)^n):=by
    rw [←ENNReal.ofReal_mul hH0,Real.sqrt_mul hH0]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul hs (hpow n) (Real.sqrt_nonneg _) hH0)
  have hge:(∑'n:ℕ,ENNReal.ofReal ((3/4:ℝ)^n))=4:=by
    have hsum:Summable (fun n:ℕ=>(3/4:ℝ)^n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [←ENNReal.ofReal_tsum_of_nonneg (fun n=>by positivity) hsum,
      tsum_geometric_of_lt_one (by norm_num:(0:ℝ)≤3/4) (by norm_num:(3/4:ℝ)<1)]
    norm_num
  calc
    _ ≤ ∑'n:ℕ,ENNReal.ofReal H*ENNReal.ofReal ((3/4:ℝ)^n):=ENNReal.tsum_le_tsum hpoint
    _ = _:=by
      rw [ENNReal.tsum_mul_left,hge,←ENNReal.ofReal_ofNat (n:=4),←ENNReal.ofReal_mul hH0]
      congr 1
      ring
lemma source_low_receiver_scalar {Cg Cb E H p θ φ r w P:ℝ}
    (hCg:0≤ Cg) (hCb:0≤ Cb) (hE:0≤ E) (hH:1≤ H) (hp:0≤ p)
    (hθ : 0≤θ) (hφ : 0<φ) (hr:0≤ r) (hw:0<w) (hP:0<P)
    (hple:p≤128*P) (hθφ : θ≤φ) (hφw : φ*w≤32) (hrH:r≤ H)
    (hwP:w≤ P) (hPw:P≤ w^2):Cg*Real.sqrt E*(w/P)^2*p^2*φ^3*Real.sqrt r+
      Cb*Real.sqrt E*Real.sqrt ((w/P)^2)*Real.sqrt ((w/P)^2+2*r)*p^2*θ^2*φ^2*Real.sqrt r≤
    (128^2*32^2*Cg+2*128^2*32^3*Cb)*(1+E)*H*φ*Real.sqrt r:=by
  have hH0:0≤ H:=zero_le_one.trans hH
  have hwp:0≤ w/P:=div_nonneg hw.le hP.le
  have hI:(w/P)^2≤1:=by
    have hh:w/P≤1:=(div_le_one hP).mpr hwP
    nlinarith only [hh,hwp]
  have hsE:Real.sqrt E≤1+E:=Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hE]⟩
  have hsH:Real.sqrt ((w/P)^2+2*r)≤2*H :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith only [hI,hrH,hH]⟩
  have hφle : φ≤32/w:=(le_div_iff₀ hw).mpr hφw
  have hφ3 : φ^3≤(32/w)^2*φ:=by
    calc
      _ = φ^2*φ:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hφ.le hφle _) hφ.le
  have htφ4 : θ^2*φ^2≤(32/w)^3*φ:=by
    calc
      _ ≤ φ^2*φ^2:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hθ hθφ _) (sq_nonneg φ)
      _ = φ^3*φ:=by ring
      _ ≤ _:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hφ.le hφle _) hφ.le
  have hrat:P/w^2≤1:=(div_le_one (sq_pos_of_pos hw)).mpr hPw
  have hg:Cg*Real.sqrt E*(w/P)^2*p^2*φ^3*Real.sqrt r≤
      (128^2*32^2*Cg)*(1+E)*H*φ*Real.sqrt r:=by
    calc
      _ ≤ Cg*(1+E)*(w/P)^2*(128*P)^2*((32/w)^2*φ)*Real.sqrt r:=by gcongr
      _ = (128^2*32^2*Cg)*(1+E)*1*φ*Real.sqrt r:=by field_simp
      _ ≤ _:=by gcongr
  have hb:Cb*Real.sqrt E*Real.sqrt ((w/P)^2)*Real.sqrt ((w/P)^2+2*r)*p^2*θ^2*φ^2*Real.sqrt r≤
      (2*128^2*32^3*Cb)*(1+E)*H*φ*Real.sqrt r:=by
    rw [Real.sqrt_sq hwp]
    calc
      _ = Cb*Real.sqrt E*(w/P)*Real.sqrt ((w/P)^2+2*r)*p^2*(θ^2*φ^2)*Real.sqrt r:=by ring
      _ ≤ Cb*(1+E)*(w/P)*(2*H)*(128*P)^2*((32/w)^3*φ)*Real.sqrt r:=by gcongr
      _ = ((2*128^2*32^3*Cb)*(1+E)*H*φ*Real.sqrt r)*(P/w^2):=by field_simp
      _ ≤ _:=mul_le_of_le_one_right (by positivity) hrat
  calc
    _ ≤ (128^2*32^2*Cg)*(1+E)*H*φ*Real.sqrt r+
        (2*128^2*32^3*Cb)*(1+E)*H*φ*Real.sqrt r:=add_le_add hg hb
    _ = _:=by ring
lemma PhaseFlowOn.physicalProjectedSource_source_truncate {s:Solution} {T P:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T)
    (hP:∀z,s.f (0,z)≠0→∀r∈Icc 0 T,q (F.flow z r).2≤ P)
    (N:ℕ) (hN:1024*P≤(2:ℝ)^N) (X V:ℝ→Vec) (Q:Set (Fin 4→ℕ))
    {z:ConeCoordinate} {w:ℝ} (hr:z.2.1∈Icc 0 T) (k:Fin 4→ℕ)
    (hk : ¬(k 0<N ∧ k 1<N ∧ sourceRepresentative (k 0)≤128*P)):physicalProjectedSourceDensity s X V (representativeClosedBin T w k) T w Q z=0:=by
  unfold physicalProjectedSourceDensity
  apply mul_eq_zero_of_right
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (measurableSet_coneBinMomentumSet _ _ _)] with v hv
  have hf:s.f (z.2.1,(X z.1-(z.1-z.2.1) • z.2.2.1,v))=0:=by
    by_contra hc
    have hq:=F.eulerian_supported_momentum hs hP hr _ v hc
    have hidx:=representativeClosedBin_source_indices (sphere_norm z.2.2) hv
      ((mul_le_mul_of_nonneg_left hq (by norm_num:(0:ℝ)≤1024)).trans hN)
    have hp:sourceRepresentative (k 0)≤128*P:=by
      have hh:sourceRepresentative (k 0)/128≤ q v:=hv.1.1
      linarith only [hh,hq]
    exact hk ⟨hidx.1,hidx.2,hp⟩
  simp only [hf,zero_mul,zero_div,zero_smul,norm_zero,add_zero,ENNReal.ofReal_zero,Pi.zero_apply]
lemma PhaseFlowOn.physicalProjectedSource_integral_source_truncate {s:Solution} {T P:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T)
    (hP:∀z,s.f (0,z)≠0→∀r∈Icc 0 T,q (F.flow z r).2≤ P)
    (N:ℕ) (hN:1024*P≤(2:ℝ)^N) (X V:ℝ→Vec) (Q:Set (Fin 4→ℕ)) (hV:Measurable V)
    {J:Set ℝ} (hJ:MeasurableSet J) (hJT:J⊆Icc 0 T) (w:ℝ) (k:Fin 4→ℕ)
    (hk : ¬(k 0<N ∧ k 1<N ∧ sourceRepresentative (k 0)≤128*P)):(∫⁻z:ConeCoordinate,physicalProjectedSourceDensity s X V (representativeClosedBin T w k) T w Q z
      ∂physicalBinMeasure V (representativeClosedBin T w k) J)=0:=by
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards [ae_restrict_mem (measurableSet_physicalBinBase hV _ hJ)] with z hz
  exact F.physicalProjectedSource_source_truncate hs hP N hN X V Q
    ⟨hz.2.1.1,hz.2.1.2.trans (hJT hz.1).2⟩ k hk
lemma Admissible.projected_source_low_receiver_log_sum {d:Datum} (hd₀ : Admissible d):∃C:ℝ,0≤ C ∧ ∀(s:Solution) (T:ℝ) (F:PhaseFlowOn s.E s.B T),
      EnergyPrefix s T → 0≤ T → (∀z,s.f (0,z)=d.f₀ z) →
      ∀(zX:ReceiverCurve T) (S:Set Phase) (Q:Set (Fin 4→ℕ)) (a b w P:ℝ),
      IsCompact S → tsupport (fun z=>s.f (0,z))⊆S →
      0≤ a → b≤ T → b-a≤(w/P)^2 → 0<w → w≤ P → P≤ w^2 → 0<P →
      1≤ Real.log (2+P) →
      (∀z,s.f (0,z)≠0→∀r∈Icc 0 T,q (F.flow z r).2≤ P) →
      (∀t∈Icc a b,w/16≤‖(zX t).2‖) →
      let X:=fun t=>(prefixCurve T zX t).1
      let V:=fun t=>(prefixCurve T zX t).2
      let E:=s.E_cap
      let sector:Set (Fin 4→ℕ):={k |
        cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/16 ∧
        cappedRepresentative (k 2)*w≤32}
      (∑'k:Fin 4→ℕ,sector.indicator (fun k=>∫⁻z:ConeCoordinate,
        physicalProjectedSourceDensity s X V (representativeClosedBin T w k) T w Q z
          ∂physicalBinMeasure V (representativeClosedBin T w k) (Icc a b)) k)≤
      ENNReal.ofReal (C*(1+E)*(max 1 T)^2*(Real.log (2+P))^2):=by
  classical
  obtain ⟨Cg,Cb,hCg,hCb,hnear⟩:=hd₀.projected_source_near_real_bin
  obtain ⟨Cn,hCn,hcount⟩:=exists_source_dyadic_count
  let B:=128^2*32^2*Cg+2*128^2*32^3*Cb
  have hB:0≤ B:=by dsimp [B]; positivity
  refine ⟨8*B*Cn^2,by positivity,?_⟩
  intro s T F hs hT h0 zX S Q a b w P hS hS0 ha hb hab hw hwP hPw hP hL hsource hband
  dsimp only
  let X:=fun t=>(prefixCurve T zX t).1
  let V:=fun t=>(prefixCurve T zX t).2
  let E:=s.E_cap
  let I:=(w/P)^2
  let H:=max 1 T
  let sector:Set (Fin 4→ℕ):={k |
    cappedRepresentative (k 1)≤ cappedRepresentative (k 2)/16 ∧
    cappedRepresentative (k 2)*w≤32}
  let rfun:=fun k:Fin 4→ℕ=>∫⁻z:ConeCoordinate,
    physicalProjectedSourceDensity s X V (representativeClosedBin T w k) T w Q z
      ∂physicalBinMeasure V (representativeClosedBin T w k) (Icc a b)
  have hE:0≤ E:=hs.energy_nonneg
  have hH:1≤ H:=le_max_left _ _
  have hH0:0≤ H:=zero_le_one.trans hH
  obtain ⟨N,hN,hNc⟩:=hcount P hP hL
  let source:Set (Fin 4→ℕ):={k | k 0<N ∧ k 1<N ∧ sourceRepresentative (k 0)≤128*P}
  let f:=(source∩sector).indicator rfun
  let c:=4*B*(1+E)*H^2
  have hc:0≤ c:=by dsimp [c]; positivity
  have hJ:Icc a b⊆Icc 0 T:=Icc_subset_Icc ha hb
  have hα : Continuous (fun t=>prefixCurve T zX t) :=
    (zX.continuous_prefixCurve hT)
  have heq:sector.indicator rfun=f:=by
    funext k
    by_cases hk:k∈sector
    · by_cases hsrc:k∈source
      · rw [indicator_of_mem hk,show f k=rfun k from indicator_of_mem (show k∈source∩sector from ⟨hsrc,hk⟩) rfun]
      · rw [indicator_of_mem hk,show f k=0 from indicator_of_notMem (fun h=>hsrc h.1) rfun]
        exact F.physicalProjectedSource_integral_source_truncate hs hsource N hN X V Q
          hα.snd.measurable measurableSet_Icc hJ w k hsrc
    · rw [indicator_of_notMem hk,show f k=0 from indicator_of_notMem (fun h=>hk h.2) rfun]
  have hrad (np nt nf:ℕ):(∑'nr,f ![np,nt,nf,nr])≤
      (if np<N ∧ nt<N then ENNReal.ofReal c*ENNReal.ofReal ((2:ℝ)⁻¹^nf) else 0):=by
    by_cases hidx:np<N ∧ nt<N
    · rw [ite_eq_left hidx]
      let φ:=cappedRepresentative nf
      have hφ : 0<φ:=cappedRepresentative_pos _
      let coeff:=B*(1+E)*H*φ
      have hcoeff:0≤ coeff:=by dsimp [coeff]; positivity
      have hpoint (nr:ℕ):f ![np,nt,nf,nr]≤
          ENNReal.ofReal coeff*ENNReal.ofReal (Real.sqrt (H*cappedRepresentative nr)):=by
        let k:Fin 4→ℕ:=![np,nt,nf,nr]
        by_cases hk:k∈source∩sector
        · change (source∩sector).indicator rfun k≤_
          rw [indicator_of_mem hk]
          have hh:=hnear s T F hs hT h0 zX S Q k a b I w hS hS0 ha hb
            (by dsimp [I]; positivity) hab hw hk.2.1 hband
          apply hh.trans
          rw [←ENNReal.ofReal_mul hcoeff]
          apply ENNReal.ofReal_le_ofReal
          have hp:0 ≤ sourceRepresentative np:=by dsimp [sourceRepresentative]; positivity
          have hθ : 0≤ cappedRepresentative nt:=(cappedRepresentative_pos _).le
          have hθφ : cappedRepresentative nt≤φ:=by
            have ht:cappedRepresentative nt≤φ/16:=hk.2.1
            linarith only [ht,hφ]
          have hrH:H*cappedRepresentative nr≤ H:=mul_le_of_le_one_right hH0 (cappedRepresentative_le_one nr)
          exact source_low_receiver_scalar hCg hCb hE hH hp hθ hφ
            (mul_nonneg hH0 (cappedRepresentative_pos _).le) hw hP hk.1.2.2 hθφ hk.2.2 hrH hwP hPw
        · change (source∩sector).indicator rfun k≤_
          rw [indicator_of_notMem hk]
          exact bot_le
      have hh:=ENNReal.tsum_le_tsum hpoint
      rw [ENNReal.tsum_mul_left] at hh
      apply (hh.trans (mul_le_mul' le_rfl (capped_radius_sqrt_sum hH))).trans_eq
      rw [←ENNReal.ofReal_mul hcoeff,←ENNReal.ofReal_mul hc]
      congr 1
      dsimp [coeff,c,φ,cappedRepresentative]
      ring
    · have hz (nr:ℕ):f ![np,nt,nf,nr]=0:=by
        apply indicator_of_notMem
        intro hk
        exact hidx ⟨hk.1.1,hk.1.2.1⟩
      simp only [hz,tsum_zero,ite_eq_right hidx,le_refl]
  change (∑'k:Fin 4→ℕ,sector.indicator rfun k)≤_
  rw [heq]
  apply (tsum_quad_of_radial_bound f N (ENNReal.ofReal c) hrad).trans
  have heN:(2:ℝ≥0∞)*(N:ℝ≥0∞)^2=ENNReal.ofReal (2*(N:ℝ)^2):=by
    rw [ENNReal.ofReal_mul (by norm_num:(0:ℝ)≤2),
      ENNReal.ofReal_pow (Nat.cast_nonneg N),ENNReal.ofReal_natCast,ENNReal.ofReal_ofNat]
  rw [heN,←ENNReal.ofReal_mul hc]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ c*(2*(Cn*Real.log (2+P))^2):=by gcongr
    _ = _:=by dsimp [c,H,E]; ring
def directionSelection (T:ℝ):Set (Fin 4→ℕ) :=
  {k | cappedRepresentative (k 1)≤(1/1024)*cappedRepresentative (k 2) ∧
    sourceRepresentative (k 0)*cappedRepresentative (k 1)*
      Real.sqrt (max 1 T*cappedRepresentative (k 3))≤1}
lemma selectedConeTriangle_norm_le {s:Solution} {α : Phase→ℝ→Phase} {zX:ℝ → Phase} {T:ℝ}
    (Q:Set (Fin 4→ℕ)) (A:ConeKernelState→Vec) (W:ℝ→Vec→L[ℝ]Vec) (J:Set ℝ)
    (p:TrianglePhase) :
    ‖selectedConeTriangle s α zX T Q A W J p‖≤
      ‖J.indicator W p.1.1 (triangleConeKernel s α zX T A p)‖:=by
  classical
  by_cases hp:p∈trianglePhaseDomain T
  · have hr:0<p.1.1-p.1.2.1:=sub_pos.mpr hp.2.2
    have hrT:p.1.1-p.1.2.1≤ max 1 T:=by
      linarith only [hp.1.2,hp.2.1,le_max_right (1:ℝ) T]
    have hu:=selectedDyadicCutoff_mem_unit
      (physicalCutoffCoordinates_pos (T:=T) (v:=p.2) (w:=(zX p.1.1).2) (sphere_norm p.1.2.2) hr)
      (physicalCutoffCoordinates_le_one (T:=T) (sphere_norm p.1.2.2) hrT) Q
    have he:selectedConeTriangle s α zX T Q A W J p=
        stateCutoff T Q (p.1.1-p.1.2.1,p.1.2.2.1,p.2,(zX p.1.1).2) •
          J.indicator W p.1.1 (triangleConeKernel s α zX T A p):=by
      simp only [selectedConeTriangle,triangleConeKernel,Set.indicator_of_mem hp,
        selectedConeKernel,coneCutoffState,triangleKernelState,map_smul]
      module
    rw [he,norm_smul,Real.norm_eq_abs]
    change |selectedDyadicCutoff Q _| * _ ≤ _
    rw [abs_of_nonneg hu.1]
    exact (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)).trans_eq (one_mul _)
  · simp only [selectedConeTriangle,triangleConeKernel,Set.indicator_of_notMem hp,map_zero]
    exact le_rfl
def transportOnlyConeKernel (α : Phase→ℝ→Phase) (zX:ℝ → Phase) (p:ConeKernelState):Vec :=
  normalisedSignedForce (p.1.1-p.1.2) (velocity (zX p.1.1).2)
    (velocity p.2.2.2) p.2.1 0
def sourceOnlyConeKernel (s:Solution) (α : Phase→ℝ→Phase) (zX:ℝ → Phase) (p:ConeKernelState):Vec :=
  sourceForceConeKernel s α zX p-transportOnlyConeKernel α zX p
lemma forceSourceKernel_zero (r:ℝ) (n a v:Vec):forceSourceKernel r n a v 0=0:=by
  simp [forceSourceKernel,sourceNumerator,dot,receiverQ]
lemma normalised_transport_flux {r:ℝ} (n W v:Vec) (hr:r≠0) (hn : ‖n‖=1):(1-dot n (velocity W)) • normalisedSignedForce r (velocity W) (velocity v) n 0=
      r^2 • forceTransportKernel r n (velocity W) v:=by
  rw [normalisedSignedForce_flux _ _ _ _ hr hn (cone_denom_pos W n hn).ne',
    forceSourceKernel_zero,add_zero]
lemma normalised_source_flux {r:ℝ} (n W v b:Vec) (hr:r≠0) (hn : ‖n‖=1):(1-dot n (velocity W)) •
      (normalisedSignedForce r (velocity W) (velocity v) n b-
       normalisedSignedForce r (velocity W) (velocity v) n 0)=
      r^2 • forceSourceKernel r n (velocity W) v b:=by
  rw [smul_sub,normalisedSignedForce_flux _ _ _ _ hr hn (cone_denom_pos W n hn).ne',
    normalised_transport_flux n W v hr hn,smul_add,add_sub_cancel_left]
lemma PhaseFlowOn.transportOnlyConeKernel_continuousOn {E B:Field} {T:ℝ}
    (F:PhaseFlowOn E B T) (zX:ReceiverCurve T):ContinuousOn (transportOnlyConeKernel F.flow zX) (coneKernelDomain T):=by
  have ha:ContinuousOn (fun p:ConeKernelState=>velocity (zX p.1.1).2)
      (coneKernelDomain T):=(contDiff_velocity (k:=1)).continuous.comp_continuousOn
        (((zX.cont).comp continuous_fst.fst.continuousOn (fun _ hp=>hp.1.1)).snd)
  have hu:Continuous (fun p:ConeKernelState=>velocity p.2.2.2) :=
    (contDiff_velocity (k:=1)).continuous.comp continuous_snd.snd.snd
  refine continuousOn_normalisedSignedForce (continuous_fst.fst.sub continuous_fst.snd).continuousOn
    ha hu.continuousOn continuous_snd.fst.continuousOn continuousOn_const ?_ ?_
  · intro p hp
    exact (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
  · intro p hp
    exact (cone_denom_pos _ _ (by simpa only [mem_sphere,dist_zero_right] using hp.2.1)).ne'
lemma PhaseFlowOn.sourceOnlyConeKernel_continuousOn {s:Solution} {T:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hs:EnergyPrefix s T) (zX:ReceiverCurve T):ContinuousOn (sourceOnlyConeKernel s F.flow zX) (coneKernelDomain T) :=
  (F.normalised_source_force_continuousOn hs zX).sub (F.transportOnlyConeKernel_continuousOn zX)
lemma triangleConeKernel_source {s:Solution} {α : Phase→ℝ→Phase} {zX:ℝ → Phase} {T:ℝ}
    {p:TrianglePhase} (hp:p∈trianglePhaseDomain T):triangleConeKernel s α zX T (sourceOnlyConeKernel s α zX) p=
      (p.1.1-p.1.2.1)^2 • (s.f (p.1.2.1,((zX p.1.1).1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)) •
        forceSourceKernel (p.1.1-p.1.2.1) p.1.2.2.1 (velocity (zX p.1.1).2) p.2
          (sourceAcceleration s (p.1.2.1,((zX p.1.1).1-(p.1.1-p.1.2.1) • p.1.2.2.1,p.2)))):=by
  simp only [triangleConeKernel,Set.indicator_of_mem hp,sourceOnlyConeKernel,sourceForceConeKernel,
    transportOnlyConeKernel,triangleKernelState]
  rw [smul_comm,normalised_source_flux _ _ _ _ (sub_pos.mpr hp.2.2).ne' (sphere_norm _),smul_comm]
lemma PhaseFlowOn.selectedSourceTriangle_density_le {s:Solution} {T w:ℝ}
    (F:PhaseFlowOn s.E s.B T) (hw:0<w) (zX:ReceiverCurve T) (Q R:Set (Fin 4→ℕ))
    {J:Set ℝ} (hJT:J⊆Icc 0 T) (hband:∀t∈J,w/16≤‖(zX t).2‖)
    (B:ClosedConeBin) {z:ConeCoordinate}
    (hz:z∈physicalBinBase (fun t=>(prefixCurve T zX t).2) B J):(∫⁻v in coneBinMomentumSet B z.2.2.1 (velocity (prefixCurve T zX z.1).2),
      ENNReal.ofReal ‖selectedConeTriangle s F.flow zX T Q (sourceOnlyConeKernel s F.flow zX)
        (prefixAngularMultiplier s F.flow T w hw zX) J (z,v)‖)≤
      physicalProjectedSourceDensity s (fun t=>(prefixCurve T zX t).1)
        (fun t=>(prefixCurve T zX t).2) B T w R z:=by
  classical
  unfold physicalProjectedSourceDensity
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro v
  apply (ENNReal.ofReal_le_ofReal (selectedConeTriangle_norm_le Q _ _ J (z,v))).trans
  rw [Set.indicator_of_mem hz.1]
  by_cases hp:(z,v)∈trianglePhaseDomain T
  · have ht:=hJT hz.1
    rw [(prefixAngular_highband hw zX ht (hband _ hz.1)).1,triangleConeKernel_source hp,map_smul]
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (z.1-z.2.1)),
      ENNReal.ofReal_mul (sq_nonneg (z.1-z.2.1))]
    apply mul_le_mul' le_rfl
    apply ENNReal.ofReal_le_ofReal
    simp only [prefixCurve,prefixClamp_eq ht,sourceAcceleration,map_smul,norm_smul,Real.norm_eq_abs]
    exact le_add_of_nonneg_right (by positivity)
  · simp only [triangleConeKernel,Set.indicator_of_notMem hp,map_zero,norm_zero,ENNReal.ofReal_zero]
    exact bot_le
lemma physicalBin_integral_le_cone {V:ℝ→Vec} (hV:Measurable V)
    (B:ClosedConeBin) {J:Set ℝ} (hJ:MeasurableSet J)
    {g:ConeCoordinate→ℝ≥0∞} (hg:Measurable g):(∫⁻z,g z ∂physicalBinMeasure V B J)≤
      ∫⁻t in J,∫⁻σ in Icc 0 t,∫⁻n:Sphere,g (t,σ,n) ∂sphereMeasure:=by
  have hbase:=measurableSet_physicalBinBase hV B hJ
  unfold physicalBinMeasure
  rw [←lintegral_indicator hbase,lintegral_prod _ (hg.indicator hbase).aemeasurable]
  rw [←lintegral_indicator hJ]
  apply lintegral_mono
  intro t
  by_cases ht:t∈J
  · rw [indicator_of_mem ht]
    have hm:Measurable (fun p:ℝ×Sphere=>(physicalBinBase V B J).indicator g (t,p)) :=
      (hg.indicator hbase).comp (measurable_const.prodMk measurable_id)
    dsimp only
    rw [lintegral_prod _ hm.aemeasurable,←lintegral_indicator measurableSet_Icc]
    apply lintegral_mono
    intro σ
    by_cases hσ : σ∈Icc 0 t
    · rw [indicator_of_mem hσ]
      exact lintegral_mono (fun n=>indicator_le_self _ _ (t,σ,n))
    · rw [indicator_of_notMem hσ]
      apply le_of_eq
      apply lintegral_eq_zero_of_ae_eq_zero
      exact ae_of_all _ (fun n=>indicator_of_notMem (fun hz=>hσ hz.2.1) _)
  · rw [indicator_of_notMem ht]
    apply le_of_eq
    apply lintegral_eq_zero_of_ae_eq_zero
    exact ae_of_all _ (fun p=>indicator_of_notMem (fun hz=>ht hz.1) _)
end
end OAI.RVM

namespace OMA.Leaf_H3
noncomputable section
open OMA.S_wp_regularity_of_solutions_of_vlasov_maxwell_equations MeasureTheory Set Filter Function
open scoped ContDiff RealInnerProductSpace ENNReal Topology

lemma hL1_of_hP {P:ℝ} (hP:1 ≤ P):1 ≤ Real.log (2 + P):=by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma am_eq_clm (w:ℝ) (p h:Vec):(w / ‖p‖) • (h - (⟪p,h⟫ / ‖p‖ ^ 2) • p) = OAI.RVM.angularMultiplierCLM w p h:=by
  simp only [OAI.RVM.angularMultiplierCLM_apply,OAI.RVM.angularMultiplier,
    OAI.RVM.transverseProjection,OAI.RVM.velocityProjection,OAI.RVM.dot_eq_inner]
  rw [inner_smul_left,RCLike.conj_to_real,smul_smul]
  congr 3
  ring

lemma split_contDiff_fEB {f:Density} {E B:Field} {T:ℝ}
    (hfEB:ContDiffOn ℝ ∞ (fun x:ℝ × Phase=>(f x,E (x.1,x.2.1),B (x.1,x.2.1))) (Icc 0 T ×ˢ univ)):ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ E (Icc 0 T ×ˢ univ) ∧
    ContDiffOn ℝ ∞ B (Icc 0 T ×ˢ univ):=by
  have hemb:ContDiff ℝ ∞ (fun p:ℝ × Vec=>(p.1,(p.2,(0:Vec)))) :=
    contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
  have hcomp:=hfEB.comp hemb.contDiffOn (fun p (hp:p ∈ Icc 0 T ×ˢ univ)=>⟨hp.1,trivial⟩)
  exact ⟨contDiff_fst.comp_contDiffOn hfEB,
    (contDiff_fst.comp contDiff_snd).comp_contDiffOn hcomp,
    (contDiff_snd.comp contDiff_snd).comp_contDiffOn hcomp⟩

lemma mk_flow_eqOn {E B:Field} {T:ℝ} (hT:0 ≤ T)
    (hE2:ContDiffOn ℝ 2 E (Icc 0 T ×ˢ univ))
    (hB2:ContDiffOn ℝ 2 B (Icc 0 T ×ˢ univ))
    (F:OAI.RVM.PhaseFlowOn E B T) (G:Phase → ℝ → Phase)
    (hG0:∀ y,G y 0 = y)
    (hGode:∀ y,∀ t ∈ Icc 0 T,HasDerivWithinAt (G y)
      (OAI.RVM.velocity (G y t).2,E (t,(G y t).1) + cross (OAI.RVM.velocity (G y t).2) (B (t,(G y t).1)))
      (Icc 0 T) t):∀ y:Phase,EqOn (F.flow y) (G y) (Icc 0 T):=by
  intro y
  exact OAI.RVM.eqOn_of_within_ode
    (OAI.RVM.contDiffOn_lorentzField_slab (hE2.of_le (by decide)) (hB2.of_le (by decide)))
    (F.ode y) (hGode y) ⟨le_rfl,hT⟩ ((F.initial y).trans (hG0 y).symm)

lemma mk_transportPrefix {g:Phase → ℝ} (hg_cp:HasCompactSupport g) (hg_nn:0 ≤ g)
    {f:Density} {E B:Field} {T V:ℝ} (hT:0 ≤ T)
    (hf_sm:ContDiffOn ℝ ∞ f (Icc 0 T ×ˢ univ))
    (hE_sm:ContDiffOn ℝ ∞ E (Icc 0 T ×ˢ univ))
    (hB_sm:ContDiffOn ℝ ∞ B (Icc 0 T ×ˢ univ))
    (F:OAI.RVM.PhaseFlowOn E B T) (G:Phase → ℝ → Phase)
    (hFG:∀ y,EqOn (F.flow y) (G y) (Icc 0 T))
    (hGtr:∀ y,∀ t ∈ Icc 0 T,f (t,G y t) = g y)
    (hGode:∀ y,∀ t ∈ Icc 0 T,HasDerivWithinAt (G y)
      (OAI.RVM.velocity (G y t).2,E (t,(G y t).1) + cross (OAI.RVM.velocity (G y t).2) (B (t,(G y t).1)))
      (Icc 0 T) t)
    (hsur:∀ t ∈ Icc 0 T,Surjective (G · t)):OAI.RVM.TransportPrefix ⟨f,E,B,V⟩ T:=by
  refine ⟨hf_sm.of_le (by simp),hE_sm.of_le (by simp),hB_sm.of_le (by simp),?_,?_,?_⟩
  · intro t ht z
    obtain ⟨y,rfl⟩:=hsur t ht z
    change 0 ≤ f (t,G y t)
    rw [hGtr y t ht]
    exact hg_nn y
  · let K_cp:Set Phase:=(fun q:ℝ × Phase=>F.flow q.2 q.1) '' (Icc 0 T ×ˢ tsupport g)
    have hK_cp:IsCompact K_cp :=
      (isCompact_Icc.prod hg_cp).image_of_continuousOn
        ((F.continuousOn_joint hT hE_sm.continuousOn hB_sm.continuousOn).mono
          (prod_mono_right (subset_univ _)))
    refine ⟨K_cp,hK_cp,fun t ht=>?_⟩
    refine closure_minimal ?_ hK_cp.isClosed
    intro z hz
    rw [Function.mem_support] at hz
    obtain ⟨y,rfl⟩:=hsur t ht z
    have hy:y ∈ tsupport g:=subset_tsupport _ (by
      rw [Function.mem_support,← hGtr y t ht]; exact hz)
    refine ⟨(t,y),⟨ht,hy⟩,?_⟩
    exact hFG y ht
  · intro t ht x p
    have htJ:t ∈ Icc 0 T:=Ioo_subset_Icc_self ht
    obtain ⟨y,hy⟩:=hsur t htJ (x,p)
    have hyx:(G y t).1 = x:=congrArg Prod.fst hy
    have hyp:(G y t).2 = p:=congrArg Prod.snd hy
    have hev:(fun r=>f (r,(G y r).1,(G y r).2)) =ᶠ[𝓝 t] fun _=>g y:=by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
      exact hGtr y r hr
    have hconst:HasDerivAt (fun r=>f (r,(G y r).1,(G y r).2)) 0 t :=
      (hasDerivAt_const t (g y)).congr_of_eventuallyEq hev
    have hf_diff:DifferentiableAt ℝ f (t,(G y t).1,(G y t).2):=by
      have hmem:Icc 0 T ×ˢ (univ:Set Phase) ∈ 𝓝 (t,(G y t).1,(G y t).2) :=
        prod_mem_nhds (Icc_mem_nhds ht.1 ht.2) univ_mem
      exact (hf_sm.contDiffAt hmem).differentiableAt (by simp)
    have hGd:=(hGode y t htJ).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    have hchain:=OAI.RVM.hasDerivAt_particle_along_curve
      (X:=fun r=>(G y r).1) (V:=fun r=>(G y r).2) hf_diff hGd.fst hGd.snd
    have hu:=hchain.unique hconst
    rw [hyx,hyp] at hu
    exact hu

lemma dyadicFactor_eq_st (m:ℕ) (x:ℝ):Real.smoothTransition (2 ^ (m + 1) * x - 1) - Real.smoothTransition (2 ^ m * x - 1) =
      OAI.RVM.dyadicFactor m x:=by
  simp only [OAI.RVM.dyadicFactor,OAI.RVM.dyadicBump,OAI.RVM.dyadicCut]
  rw [pow_succ',mul_assoc]
  ring

lemma mem_directionSelection_iff (T:ℝ) (k:Fin 4 → ℕ):(k 2 + 10 ≤ k 1 ∧ max 1 T * 4 ^ (k 0 + 6) ≤ 4 ^ k 1 * 2 ^ k 3) ↔
      k ∈ OAI.RVM.directionSelection T:=by
  dsimp only [OAI.RVM.directionSelection,Set.mem_setOf_eq,
    OAI.RVM.cappedRepresentative,OAI.RVM.sourceRepresentative]
  have h10:(1 / 1024:ℝ) * (2⁻¹ : ℝ) ^ k 2 = (2⁻¹ : ℝ) ^ (k 2 + 10):=by
    rw [pow_add]; ring
  have hpos:0 < (4:ℝ) ^ k 1 * 2 ^ k 3:=by positivity
  have hB:0 ≤ max 1 T * (2⁻¹ : ℝ) ^ k 3 :=
    mul_nonneg (zero_le_one.trans (le_max_left 1 T)) (by positivity)
  have heq:(64 * (2:ℝ) ^ k 0 * (2⁻¹ : ℝ) ^ k 1) ^ 2 * (max 1 T * (2⁻¹ : ℝ) ^ k 3) =
      (max 1 T * 4 ^ (k 0 + 6)) / (4 ^ k 1 * 2 ^ k 3):=by
    rw [pow_add]
    have h40:(4:ℝ) ^ k 0 = ((2:ℝ) ^ k 0) ^ 2:=by
      rw [show (4:ℝ) = 2 * 2 by norm_num,mul_pow]; ring
    have h41:(4:ℝ) ^ k 1 = ((2:ℝ) ^ k 1) ^ 2:=by
      rw [show (4:ℝ) = 2 * 2 by norm_num,mul_pow]; ring
    rw [h40,h41,inv_pow,inv_pow]
    field_simp
    ring
  constructor
  · rintro ⟨hk12,hk03⟩
    refine ⟨?_,?_⟩
    · rw [h10]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk12
    · refine (sq_le_sq₀ (by positivity) zero_le_one).mp ?_
      rw [mul_pow,Real.sq_sqrt hB,one_pow,heq]
      exact (div_le_one hpos).mpr hk03
  · rintro ⟨hk12,hk03⟩
    refine ⟨?_,?_⟩
    · rw [h10] at hk12
      exact (pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)).mp hk12
    · have hsq:=(sq_le_sq₀ (by positivity) zero_le_one).mpr hk03
      rw [mul_pow,Real.sq_sqrt hB,one_pow,heq] at hsq
      exact (div_le_one hpos).mp hsq

lemma sc_eq_stateCutoff (T:ℝ):(fun (z:ℝ × Vec × Vec × Vec) =>
      ∑' k:Fin 4 → ℕ,
        if k 2 + 10 ≤ k 1 ∧ max 1 T * 4 ^ (k 0 + 6) ≤ 4 ^ k 1 * 2 ^ k 3 then
          ∏ i:Fin 4,
            let x:=![(OAI.RVM.q z.2.2.1)⁻¹,
              Real.sqrt ((1 - ⟪z.2.1,OAI.RVM.velocity z.2.2.1⟫) / 2),
              Real.sqrt ((1 - ⟪z.2.1,OAI.RVM.velocity z.2.2.2⟫) / 2),
              z.1 / max 1 T] i
            Real.smoothTransition (2 ^ (k i + 1) * x - 1) - Real.smoothTransition (2 ^ (k i) * x - 1)
        else 0) = OAI.RVM.stateCutoff T (OAI.RVM.directionSelection T):=by
  funext ⟨r,n,p,u⟩
  dsimp only [OAI.RVM.stateCutoff,OAI.RVM.selectedDyadicCutoff,
    OAI.RVM.dyadicMultiFactor,OAI.RVM.physicalCutoffCoordinates]
  congr 1; ext k
  by_cases hk:k 2 + 10 ≤ k 1 ∧ max 1 T * 4 ^ (k 0 + 6) ≤ 4 ^ k 1 * 2 ^ k 3
  · have hkm:k ∈ OAI.RVM.directionSelection T:=(mem_directionSelection_iff T k).mp hk
    simp only [hk.1,hk.2,and_self,↓reduceIte,Set.indicator_of_mem hkm]
    refine Finset.prod_congr rfl fun i _=>?_
    rw [dyadicFactor_eq_st]
    fin_cases i <;> simp [OAI.RVM.dot_eq_inner,one_div]
  · have hkm:k ∉ OAI.RVM.directionSelection T:=fun h=>hk ((mem_directionSelection_iff T k).mpr h)
    simp only [hk,↓reduceIte,Set.indicator_of_notMem hkm]

lemma sc_set_eq_stateCutoff (T:ℝ) (S:Set (Fin 4 → ℕ)):(fun (z:ℝ × Vec × Vec × Vec) =>
      ∑' k:Fin 4 → ℕ,S.indicator (fun k =>
        ∏ i:Fin 4,
          let x:=![(OAI.RVM.q z.2.2.1)⁻¹,
            Real.sqrt ((1 - ⟪z.2.1,OAI.RVM.velocity z.2.2.1⟫) / 2),
            Real.sqrt ((1 - ⟪z.2.1,OAI.RVM.velocity z.2.2.2⟫) / 2),
            z.1 / max 1 T] i
          Real.smoothTransition (2 ^ (k i + 1) * x - 1) - Real.smoothTransition (2 ^ (k i) * x - 1)) k) =
      OAI.RVM.stateCutoff T S:=by
  funext ⟨r,n,p,u⟩
  dsimp only [OAI.RVM.stateCutoff,OAI.RVM.selectedDyadicCutoff,
    OAI.RVM.dyadicMultiFactor,OAI.RVM.physicalCutoffCoordinates]
  congr 1; ext k
  by_cases hk:k ∈ S
  · simp only [Set.indicator_of_mem hk]
    refine Finset.prod_congr rfl fun i _=>?_
    rw [dyadicFactor_eq_st]
    fin_cases i <;> simp [OAI.RVM.dot_eq_inner,one_div]
  · simp only [Set.indicator_of_notMem hk]

lemma mk_energyPrefix_nopcm {f:Density} {E B:Field} {T V:ℝ}
    (htp:OAI.RVM.TransportPrefix ⟨f,E,B,V⟩ T) (hV:0 ≤ V)
    (hen:∀ t ∈ Icc 0 T,∀ x:Vec,
      (∫⁻ z:Phase,ENNReal.ofReal (f (t,z) * OAI.RVM.q z.2)) +
      (∫⁻ y:Vec,ENNReal.ofReal (‖B (t,y)‖ ^ 2)) +
      (∫⁻ u in Icc 0 t,∫⁻ n:OAI.RVM.Sphere,
        ENNReal.ofReal ((t - u) ^ 2 *
          (‖E (u,x - (t - u) • n.1) + cross n.1 (B (u,x - (t - u) • n.1))‖ +
            |⟪n.1,B (u,x - (t - u) • n.1)⟫|) ^ 2) ∂OAI.RVM.sphereMeasure) ≤
      ENNReal.ofReal V):OAI.RVM.EnergyPrefix ⟨f,E,B,V⟩ T:=by
  refine ⟨htp,hV,?_,?_,?_⟩
  · intro t ht
    have h1:(∫⁻ z:Phase,ENNReal.ofReal (OAI.RVM.q z.2 * f (t,z))) =
        ∫⁻ z:Phase,ENNReal.ofReal (f (t,z) * OAI.RVM.q z.2) :=
      lintegral_congr fun z=>by rw [mul_comm]
    rw [h1]
    exact le_self_add.trans (le_self_add.trans (hen t ht 0))
  · intro t ht x
    have h1:OAI.RVM.goodFieldConeMass ⟨f,E,B,V⟩ t x =
        ∫⁻ u in Icc 0 t,∫⁻ n:OAI.RVM.Sphere,
          ENNReal.ofReal ((t - u) ^ 2 *
            (‖E (u,x - (t - u) • n.1) + cross n.1 (B (u,x - (t - u) • n.1))‖ +
              |⟪n.1,B (u,x - (t - u) • n.1)⟫|) ^ 2) ∂OAI.RVM.sphereMeasure:=by
      dsimp only [OAI.RVM.goodFieldConeMass,OAI.RVM.goodField]
      simp only [OAI.RVM.dot_eq_inner,show OAI.RVM.cross = cross from rfl]
    rw [h1]
    exact (le_add_self.trans (hen t ht x)).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · intro t ht
    exact (le_add_self.trans (le_self_add.trans (hen t ht 0))).trans
      (ENNReal.ofReal_le_ofReal (by linarith))

lemma measurable_coneBin_lintegral {V:ℝ → Vec} (hV:Measurable V)
    (B:OAI.RVM.ClosedConeBin) {g:OAI.RVM.ConeCoordinate × Vec → ℝ≥0∞} (hg:Measurable g):Measurable (fun z:OAI.RVM.ConeCoordinate =>
      ∫⁻ p in OAI.RVM.coneBinMomentumSet B z.2.2.1 (OAI.RVM.velocity (V z.1)),g (z,p)):=by
  let H:Set (OAI.RVM.ConeCoordinate × Vec) :=
    {p | p.2 ∈ OAI.RVM.coneBinMomentumSet B p.1.2.2.1 (OAI.RVM.velocity (V p.1.1))}
  have hn:Measurable (fun p:OAI.RVM.ConeCoordinate × Vec=>p.1.2.2.1) :=
    measurable_subtype_coe.comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hv:Measurable (fun p:OAI.RVM.ConeCoordinate × Vec=>OAI.RVM.velocity p.2) :=
    (OAI.RVM.contDiff_velocity (k:=0)).continuous.measurable.comp measurable_snd
  have ha:Measurable (fun p:OAI.RVM.ConeCoordinate × Vec=>OAI.RVM.velocity (V p.1.1)) :=
    (OAI.RVM.contDiff_velocity (k:=0)).continuous.measurable.comp
      (hV.comp (measurable_fst.comp measurable_fst))
  have hH:MeasurableSet H :=
    (measurableSet_Icc.preimage ((OAI.RVM.contDiff_q (k:=0)).continuous.measurable.comp measurable_snd)).inter
      ((measurableSet_Icc.preimage (measurable_const.sub (OAI.RVM.continuous_dot.measurable.comp (hn.prodMk hv)))).inter
        (measurableSet_Icc.preimage (measurable_const.sub (OAI.RVM.continuous_dot.measurable.comp (ha.prodMk hv)))))
  have hm:Measurable (fun z:OAI.RVM.ConeCoordinate=>∫⁻ p:Vec,H.indicator g (z,p)) :=
    (hg.indicator hH).lintegral_prod_right'
  convert hm using 1
  ext z
  rw [← lintegral_indicator (OAI.RVM.measurableSet_coneBinMomentumSet B _ _)]
  rfl

lemma coneBinMomentumSet_rep_eq (T w:ℝ) (k:Fin 4 → ℕ) (n w_vec:Vec):{p:Vec | OAI.RVM.q p ∈ Icc ((2:ℝ) ^ k 0 / 2) (2 * (2:ℝ) ^ k 0) ∧
      1 - ⟪n,OAI.RVM.velocity p⟫ ∈ Icc (OAI.RVM.cappedRepresentative (k 1) ^ 2 / 2)
        (8 * OAI.RVM.cappedRepresentative (k 1) ^ 2)} =
    OAI.RVM.coneBinMomentumSet (OAI.RVM.representativeClosedBin T w k) n
      (OAI.RVM.velocity w_vec):=by
  ext p
  simp only [OAI.RVM.coneBinMomentumSet,OAI.RVM.representativeClosedBin,
    OAI.RVM.sourceRepresentative,Set.mem_setOf_eq]
  rw [OAI.RVM.dot_eq_inner]
  have hq1:(64:ℝ) * 2 ^ k 0 / 128 = 2 ^ k 0 / 2:=by ring
  have hq2:(64:ℝ) * 2 ^ k 0 / 32 = 2 * 2 ^ k 0:=by ring
  rw [hq1,hq2]
  have he:1 - OAI.RVM.dot (OAI.RVM.velocity w_vec) (OAI.RVM.velocity p) ∈ Icc (0:ℝ) 2:=by
    have h1 : |OAI.RVM.dot (OAI.RVM.velocity w_vec) (OAI.RVM.velocity p)| ≤ 1:=by
      rw [OAI.RVM.dot_eq_inner]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_one₀ (OAI.RVM.norm_velocity_lt_one _).le (norm_nonneg _)
          (OAI.RVM.norm_velocity_lt_one _).le)
    rw [abs_le] at h1
    exact ⟨by linarith,by linarith⟩
  exact ⟨fun ⟨h1,h2⟩=>⟨h1,h2,he⟩,fun ⟨h1,h2,_⟩=>⟨h1,h2⟩⟩

lemma fsk_eq_mul_inv (r:ℝ) (n l p b:Vec):let u':=OAI.RVM.velocity p
    let k0:=1 - ⟪n,u'⟫
    let h0:=(r * k0 ^ 2)⁻¹ • (⟪n,b⟫ • (n - u') - k0 • b)
    OAI.RVM.forceSourceKernel r n l p b = (1 - ⟪n,l⟫) • h0 + ⟪l,h0⟫ • n:=by
  intro u' k0 h0
  dsimp only [OAI.RVM.forceSourceKernel,OAI.RVM.receiverQ,OAI.RVM.sourceNumerator,h0,k0,u']
  simp only [OAI.RVM.dot_eq_inner,smul_add,inner_smul_right,smul_smul]
  congr 2
  rw [mul_comm]

lemma A_ang_eq_rep (n:ℕ):Icc ((4⁻¹ : ℝ) ^ n / 2) (8 * (4⁻¹ : ℝ) ^ n) =
      Icc (OAI.RVM.cappedRepresentative n ^ 2 / 2) (8 * OAI.RVM.cappedRepresentative n ^ 2):=by
  dsimp only [OAI.RVM.cappedRepresentative]
  have h4:(4⁻¹ : ℝ) ^ n = ((2⁻¹ : ℝ) ^ n) ^ 2:=by
    rw [show (4⁻¹ : ℝ) = 2⁻¹ * 2⁻¹ by norm_num,mul_pow]; ring
  rw [h4]

lemma rad_range_eq_rep (T:ℝ) (n:ℕ):Icc (max 1 T / (2:ℝ) ^ (n + 1)) (2 * max 1 T / (2:ℝ) ^ n) =
      Icc (max 1 T * OAI.RVM.cappedRepresentative n / 2)
        (2 * max 1 T * OAI.RVM.cappedRepresentative n):=by
  dsimp only [OAI.RVM.cappedRepresentative]
  rw [pow_succ,inv_pow]
  congr 1 <;> ring

lemma cRep_le_div16_of_add4 {a b:ℕ} (h:a + 4 ≤ b):OAI.RVM.cappedRepresentative b ≤ OAI.RVM.cappedRepresentative a / 16:=by
  dsimp only [OAI.RVM.cappedRepresentative]
  have h1:(2⁻¹ : ℝ) ^ b ≤ (2⁻¹ : ℝ) ^ (a + 4) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have h2:(2⁻¹ : ℝ) ^ (a + 4) = (2⁻¹ : ℝ) ^ a / 16:=by rw [pow_add]; ring
  linarith

lemma cRep_le_div1024_of_add10 {a b:ℕ} (h:a + 10 ≤ b):OAI.RVM.cappedRepresentative b ≤ (1 / 1024) * OAI.RVM.cappedRepresentative a:=by
  dsimp only [OAI.RVM.cappedRepresentative]
  have h1:(2⁻¹ : ℝ) ^ b ≤ (2⁻¹ : ℝ) ^ (a + 10) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  have h2:(2⁻¹ : ℝ) ^ (a + 10) = (1 / 1024) * (2⁻¹ : ℝ) ^ a:=by rw [pow_add]; ring
  linarith

set_option maxHeartbeats 1200000 in
theorem leaf_main:OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3:=by
  classical
  intro g V H hg_sm hg_cp hg_nn hV s q v d e μ c_fn A_ang h_st
  let dat:OAI.RVM.Datum:=⟨g,V⟩
  have hd:OAI.RVM.Admissible dat:=⟨hg_sm,hg_cp,hg_nn,hV⟩
  obtain ⟨C_far,hC_far,hfar⟩:=hd.projected_source_stable_far_log_sum H
  obtain ⟨C_low,hC_low,hlow⟩:=hd.projected_source_low_receiver_log_sum
  obtain ⟨_,_,hcount⟩:=OAI.RVM.exists_source_dyadic_count
  let C:ℝ:=(C_far * 16384 + C_low * max 1 H ^ 2) * (1 + V)
  have hC_nn:0 ≤ C:=by dsimp [C]; positivity
  refine ⟨C,hC_nn,?_⟩
  intro M hM A₀ hA₀ P hP L f E B T G Z K hTH J o F_lf R_dr ib hG hfEB hen hKc hibZ hibG
    a b w ha0 hab hbT hba hw1 hwP hPw2 hZbw W Q_loc χ U_fn I_fn
  have hw0:0 < w:=zero_lt_one.trans_le hw1
  have hP0:0 < P:=zero_lt_one.trans_le hP
  rcases eq_or_lt_of_le hTH.1 with rfl | hTpos
  · have hemp:Ioo (0:ℝ) 0 ∩ c_fn a b = ∅:=by simp [Ioo_self]
    dsimp only [I_fn]
    simp [hemp]
  · obtain ⟨hf_sm,hE_sm,hB_sm⟩:=split_contDiff_fEB hfEB
    let sol:OAI.RVM.Solution:=⟨f,E,B,V⟩
    obtain ⟨F⟩:=OAI.RVM.exists_phaseFlowOn (E:=sol.E) (B:=sol.B) hTpos
      (hE_sm.of_le (by decide)) (hB_sm.of_le (by decide))
    have hFG:∀ y,EqOn (F.flow y) (G y) (Icc 0 T) :=
      mk_flow_eqOn hTpos.le (hE_sm.of_le (by decide)) (hB_sm.of_le (by decide)) F G
        (fun y=>(hG y).1) (fun y t ht=>((hG y).2 t ht).2)
    have htp:OAI.RVM.TransportPrefix sol T :=
      mk_transportPrefix hg_cp hg_nn hTpos.le hf_sm hE_sm hB_sm F G hFG
        (fun y t ht=>((hG y).2 t ht).1) (fun y t ht=>((hG y).2 t ht).2)
        (fun t ht=>(hen t ht).1)
    have hs:OAI.RVM.EnergyPrefix sol T :=
      mk_energyPrefix_nopcm htp hV (fun t ht x=>(hen t ht).2.2.2 x)
    let zX:OAI.RVM.ReceiverCurve T :=
      { atTime:=Z
        ode:=fun t ht=>((hen t ht).2.2.1).fst
        cont:=fun t ht=>((hen t ht).2.2.1).continuousWithinAt
        force:=K
        ode_snd:=fun t ht=>((hen t ht).2.2.1).snd
        force_cont:=hKc }
    have hf0:∀ y₀ : Phase,sol.f (0,y₀) = dat.f₀ y₀:=by
      intro y₀; dsimp only [sol,dat]
      have h0:=((hG y₀).2 0 ⟨le_rfl,hTpos.le⟩).1
      rwa [(hG y₀).1] at h0
    have hsupp_eq:tsupport (fun z=>sol.f (0,z)) ⊆ tsupport g:=by
      have hfn:(fun z=>sol.f (0,z)) = g:=funext hf0
      rw [hfn]
    have hsource:∀ z,sol.f (0,z) ≠ 0 → ∀ σ ∈ Icc 0 T,OAI.RVM.q (F.flow z σ).2 ≤ P:=by
      intro z hz σ hσ
      have hgz:g z ≠ 0:=by rwa [hf0 z] at hz
      have hfz:f (σ,F.flow z σ) ≠ 0:=by
        rw [hFG z hσ,((hG z).2 σ hσ).1]; exact hgz
      have h1024:=(hen σ hσ).2.1 (F.flow z σ) hfz
      have hq0:=(OAI.RVM.q_pos (F.flow z σ).2).le
      change OAI.RVM.q (F.flow z σ).2 ≤ P
      dsimp only [OAI.RVM.q,q,s] at h1024 hq0 ⊢
      linarith
    have hIB_Z:OAI.RVM.IncrementBootstrap (fun t=>(zX t).2) T M A₀ P L :=
      fun n x y hx hxy hy hbd=>hibZ n x y hx hxy hy hbd
    have hIB_G:∀ z ∈ tsupport g,OAI.RVM.IncrementBootstrap (fun t=>(F.flow z t).2) T M A₀ P L:=by
      intro z hz n x y hx hxy hy hbd
      have hxc:x ∈ Icc 0 T:=⟨hx,hxy.trans hy⟩
      have hyc:y ∈ Icc 0 T:=⟨hx.trans hxy,hy⟩
      dsimp only at hbd ⊢
      rw [hFG z hyc,hFG z hxc]
      exact hibG z hz n x y hx hxy hy fun t ht=>by
        rw [← hFG z ⟨hx.trans ht.1,ht.2.trans hy⟩]; exact hbd t ht
    let Q:Set (Fin 4 → ℕ):=OAI.RVM.directionSelection T
    have hQ_eq:Q_loc = Q:=Set.ext (mem_directionSelection_iff T)
    have hχ_set:∀ S:Set (Fin 4 → ℕ),χ S = OAI.RVM.stateCutoff T S:=sc_set_eq_stateCutoff T
    have hJ:Icc a b ⊆ Icc 0 T:=Icc_subset_Icc ha0 hbT
    have hq_band:∀ t ∈ Icc a b,OAI.RVM.q (zX t).2 ∈ Icc (w / 8) (8 * w) :=
      fun t ht=>(hZbw t ht).1
    have hnorm_band:∀ t ∈ Icc a b,w / 16 ≤ ‖(zX t).2‖ :=
      fun t ht=>by have:=(hZbw t ht).2; dsimp only [zX]; linarith
    have hL1:1 ≤ L:=hL1_of_hP hP
    obtain ⟨N_src,hN_src,_⟩:=hcount P hP0 hL1
    let X_fn:=fun t=>(OAI.RVM.prefixCurve T zX t).1
    let V_fn:=fun t=>(OAI.RVM.prefixCurve T zX t).2
    have hV_meas:Measurable V_fn:=(zX.continuous_prefixCurve hTpos.le).snd.measurable
    let W_ext:=OAI.RVM.prefixAngularMultiplier sol F.flow T w hw0 zX
    have hW_meas:Measurable W_ext:=(F.prefixAngular_regular hs hTpos.le hw0 zX).1.measurable
    have hA_cont:ContinuousOn (OAI.RVM.sourceOnlyConeKernel sol F.flow zX)
        (OAI.RVM.coneKernelInterior T) :=
      (F.sourceOnlyConeKernel_continuousOn hs zX).mono inter_subset_left
    let J_open:Set ℝ:=Ioo 0 T ∩ Icc a b
    have hJo:MeasurableSet J_open:=measurableSet_Ioo.inter measurableSet_Icc
    have hJo_T:J_open ⊆ Icc 0 T:=fun _ ht=>Ioo_subset_Icc_self ht.1
    let g_tri:OAI.RVM.TrianglePhase → ℝ≥0∞:=fun p =>
      ENNReal.ofReal ‖OAI.RVM.selectedConeTriangle sol F.flow zX T Qᶜ
        (OAI.RVM.sourceOnlyConeKernel sol F.flow zX) W_ext J_open p‖
    have hg_tri:Measurable g_tri :=
      (F.selectedConeTriangle_measurable hs zX Qᶜ hA_cont hW_meas hJo).norm.ennreal_ofReal
    have hpt_eq:∀ t ∈ J_open,∀ u ∈ Ioo 0 t,∀ (n:OAI.RVM.Sphere) (p:Vec),
        e ((t - u) ^ 2) * U_fn t u n.1 p = g_tri ((t,u,n),p):=by
      intro t ht u hu n p
      have hp_dom:((t,u,n),p) ∈ OAI.RVM.trianglePhaseDomain T:=⟨ht.1,hu⟩
      have hker_pull:OAI.RVM.triangleConeKernel sol F.flow zX T
          (OAI.RVM.selectedConeKernel F.flow zX T Qᶜ
            (OAI.RVM.sourceOnlyConeKernel sol F.flow zX)) ((t,u,n),p) =
          OAI.RVM.stateCutoff T Qᶜ (t - u,n.1,p,(Z t).2) •
            OAI.RVM.triangleConeKernel sol F.flow zX T
              (OAI.RVM.sourceOnlyConeKernel sol F.flow zX) ((t,u,n),p):=by
        dsimp only [OAI.RVM.triangleConeKernel,OAI.RVM.selectedConeKernel,
          OAI.RVM.coneCutoffState,OAI.RVM.triangleKernelState,zX]
        rw [Set.indicator_of_mem hp_dom,Set.indicator_of_mem hp_dom,
          smul_comm (sol.f _),smul_comm (1 - _)]
      dsimp only [g_tri,OAI.RVM.selectedConeTriangle,W_ext]
      rw [Set.indicator_of_mem ht,hker_pull,OAI.RVM.triangleConeKernel_source hp_dom,
        (OAI.RVM.prefixAngular_highband hw0 zX (hJ ht.2) (hnorm_band t ht.2)).1]
      dsimp only [zX,sol,OAI.RVM.sourceAcceleration,OAI.RVM.lorentzField,OAI.RVM.lorentzPhase]
      rw [smul_comm _ ((t - u) ^ 2),map_smul,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (sq_nonneg (t - u)),ENNReal.ofReal_mul (sq_nonneg (t - u))]
      congr 1
      dsimp only [U_fn,e,W,F_lf,d]
      rw [am_eq_clm,hQ_eq,hχ_set Qᶜ,fsk_eq_mul_inv (t - u) n.1 (OAI.RVM.velocity (Z t).2) p,
        map_smul,map_smul,
        mul_smul (OAI.RVM.stateCutoff T Qᶜ (t - u,n.1,p,(Z t).2)) (f (u,(Z t).1 - (t - u) • n.1,p)),
        show OAI.RVM.velocity = v from rfl,show OAI.RVM.cross = cross from rfl]
    -- 1) Rewrite LHS to trianglePhaseMeasure integral
    have hlhs_le:I_fn (fun t u n=>e ((t - u) ^ 2) * ∫⁻ p,U_fn t u n p) ≤
        ∫⁻ p,g_tri p ∂OAI.RVM.trianglePhaseMeasure:=by
      let G1:OAI.RVM.ConeCoordinate → ℝ≥0∞:=fun z=>∫⁻ p:Vec,g_tri (z,p)
      have hG1_meas:Measurable G1:=hg_tri.lintegral_prod_right'
      rw [OAI.RVM.trianglePhaseMeasure,lintegral_prod _ hg_tri.aemeasurable,
        lintegral_prod _ hG1_meas.aemeasurable]
      dsimp only [I_fn,c_fn,μ]
      refine (setLIntegral_mono' hJo fun t ht=>?_).trans (setLIntegral_le_lintegral _ _)
      have hG1_t:Measurable (fun un:ℝ × OAI.RVM.Sphere=>G1 (t,un)) :=
        hG1_meas.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hG1_t.aemeasurable]
      refine (setLIntegral_mono' measurableSet_Ioo fun u hu=>?_).trans
        (setLIntegral_le_lintegral _ _)
      dsimp only [OAI.RVM.sphereMeasure]
      refine lintegral_mono fun n=>?_
      dsimp only [G1]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono fun p=>le_of_eq (hpt_eq t ht u hu n p)
    -- 2) Apply selectedConeTriangle_physical_sum
    have hcov:=F.selectedConeTriangle_physical_sum hs hTpos.le zX Qᶜ hA_cont hW_meas
      hJo hJo_T (fun t ht=>hq_band t ht.2)
    change (∫⁻ p,g_tri p ∂OAI.RVM.trianglePhaseMeasure) ≤ _ at hcov
    let Bk:=fun k:Fin 4 → ℕ=>OAI.RVM.representativeClosedBin T w k
    let rfun:=fun k:Fin 4 → ℕ =>
      ∫⁻ z:OAI.RVM.ConeCoordinate,
        OAI.RVM.physicalProjectedSourceDensity sol X_fn V_fn (Bk k) T w Q z
          ∂OAI.RVM.physicalBinMeasure V_fn (Bk k) (Icc a b)
    let rem1:=fun k:Fin 4 → ℕ =>
      {k ∈ Q_locᶜ | k 1 ≤ k 2 + 14}.indicator (fun k =>
        I_fn fun t u n =>
          let r:=t - u
          if r ∈ c_fn (o / 2 ^ (k 3 + 1)) (2 * o / 2 ^ k 3) ∧ d n (v (Z t).2) ∈ A_ang (k 2) then
            e (r ^ 2) * ∫⁻ p in {p | q p ∈ c_fn (2 ^ k 0 / 2) (2 * 2 ^ k 0) ∧ d n (v p) ∈ A_ang (k 1)},
              U_fn t u n p
          else 0) k
    let sec_far:Set (Fin 4 → ℕ) :=
      {k | OAI.RVM.sourceRepresentative (k 0) ≤ 128 * P ∧
        OAI.RVM.cappedRepresentative (k 1) ≤ OAI.RVM.cappedRepresentative (k 2) / 16 ∧
        32 ≤ OAI.RVM.cappedRepresentative (k 2) * w ∧
        1 / 32 ≤ OAI.RVM.sourceRepresentative (k 0) * OAI.RVM.cappedRepresentative (k 1) *
          Real.sqrt (max 1 T * OAI.RVM.cappedRepresentative (k 3))}
    let sec_low:Set (Fin 4 → ℕ) :=
      {k | OAI.RVM.cappedRepresentative (k 1) ≤ OAI.RVM.cappedRepresentative (k 2) / 16 ∧
        OAI.RVM.cappedRepresentative (k 2) * w ≤ 32}
    -- 3) Pointwise k routing
    have hk_route:∀ k:Fin 4 → ℕ,
        Qᶜ.indicator (fun k =>
          ∫⁻ z:OAI.RVM.ConeCoordinate,
            ∫⁻ p in OAI.RVM.coneBinMomentumSet (Bk k) z.2.2.1 (OAI.RVM.velocity (V_fn z.1)),
              g_tri (z,p) ∂volume
            ∂OAI.RVM.physicalBinMeasure V_fn (Bk k) J_open) k ≤
        rem1 k + sec_far.indicator rfun k + sec_low.indicator rfun k:=by
      intro k
      by_cases hkQ:k ∈ Qᶜ
      · rw [Set.indicator_of_mem hkQ]
        by_cases hk14:k 1 ≤ k 2 + 14
        · refine le_trans ?_ (le_self_add.trans le_self_add)
          have hkm:k ∈ {k ∈ Q_locᶜ | k 1 ≤ k 2 + 14}:=⟨by rwa [hQ_eq],hk14⟩
          dsimp only [rem1]
          rw [Set.indicator_of_mem hkm]
          let base_k:=OAI.RVM.physicalBinBase V_fn (Bk k) J_open
          have hbase_k:MeasurableSet base_k :=
            OAI.RVM.measurableSet_physicalBinBase hV_meas (Bk k) hJo
          let g_sel:OAI.RVM.ConeCoordinate → ℝ≥0∞:=fun z =>
            ∫⁻ p in OAI.RVM.coneBinMomentumSet (Bk k) z.2.2.1 (OAI.RVM.velocity (V_fn z.1)),g_tri (z,p)
          have hg_ind:Measurable (base_k.indicator g_sel) :=
            (measurable_coneBin_lintegral hV_meas (Bk k) hg_tri).indicator hbase_k
          have h1:(∫⁻ z,g_sel z ∂OAI.RVM.physicalBinMeasure V_fn (Bk k) J_open) =
              ∫⁻ z,base_k.indicator g_sel z ∂OAI.RVM.physicalBinMeasure V_fn (Bk k) J_open :=
            (setLIntegral_congr_fun hbase_k fun z hz=>(Set.indicator_of_mem hz _).symm)
          rw [h1]
          refine (OAI.RVM.physicalBin_integral_le_cone hV_meas (Bk k) hJo hg_ind).trans ?_
          dsimp only [I_fn,c_fn,μ,OAI.RVM.sphereMeasure]
          refine setLIntegral_mono' hJo fun t ht=>?_
          have hu_eq:(∫⁻ u in Icc 0 t,∫⁻ n:OAI.RVM.Sphere,
              base_k.indicator g_sel (t,u,n) ∂volume.toSphere) =
              ∫⁻ u in Ioo 0 t,∫⁻ n:OAI.RVM.Sphere,
                base_k.indicator g_sel (t,u,n) ∂volume.toSphere:=by
            rw [← lintegral_indicator measurableSet_Icc,← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun u=>?_
            by_cases hu:u ∈ Ioo 0 t
            · rw [Set.indicator_of_mem (Ioo_subset_Icc_self hu),Set.indicator_of_mem hu]
            · rw [Set.indicator_of_notMem hu]
              by_cases huc:u ∈ Icc 0 t
              · rw [Set.indicator_of_mem huc]
                refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun n=>?_)
                dsimp only
                by_cases hzb:(t,u,n) ∈ base_k
                · rw [Set.indicator_of_mem hzb]
                  dsimp only [g_sel]
                  refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun p=>?_)
                  dsimp only
                  have hnot:((t,u,n),p) ∉ OAI.RVM.trianglePhaseDomain T:=fun h=>hu h.2
                  simp only [g_tri,OAI.RVM.selectedConeTriangle,OAI.RVM.triangleConeKernel,
                    Set.indicator_of_notMem hnot,map_zero,norm_zero,ENNReal.ofReal_zero,
                    Pi.zero_apply]
                · exact Set.indicator_of_notMem hzb _
              · exact Set.indicator_of_notMem huc _
          rw [hu_eq]
          refine setLIntegral_mono' measurableSet_Ioo fun u hu=>lintegral_mono fun n=>?_
          by_cases hzb:(t,u,n) ∈ base_k
          · rw [Set.indicator_of_mem hzb]
            have hVt:V_fn t = (Z t).2:=by
              simp only [V_fn,OAI.RVM.prefixCurve,OAI.RVM.prefixClamp_eq (hJ ht.2),zX]
            have hrd:t - u ∈ Icc (o / 2 ^ (k 3 + 1)) (2 * o / 2 ^ k 3) ∧
                d n.1 (v (Z t).2) ∈ A_ang (k 2):=by
              refine ⟨?_,?_⟩
              · simpa only [Bk,OAI.RVM.representativeClosedBin,o,rad_range_eq_rep] using hzb.2.2.1
              · have hD:=hzb.2.2.2.2
                rw [hVt,OAI.RVM.dot_eq_inner,show OAI.RVM.velocity = v from rfl] at hD
                dsimp only [Bk,OAI.RVM.representativeClosedBin] at hD
                dsimp only [A_ang,c_fn,d]
                rw [A_ang_eq_rep]
                exact hD
            rw [if_pos hrd]
            dsimp only [g_sel]
            have hpset:OAI.RVM.coneBinMomentumSet (Bk k) n.1 (OAI.RVM.velocity (V_fn t)) =
                {p | q p ∈ Icc (2 ^ k 0 / 2) (2 * 2 ^ k 0) ∧ d n.1 (v p) ∈ A_ang (k 1)}:=by
              rw [← coneBinMomentumSet_rep_eq T w k n.1 (V_fn t)]
              dsimp only [A_ang,c_fn]
              rw [A_ang_eq_rep]
              rfl
            rw [hpset,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            exact lintegral_mono fun p=>le_of_eq (hpt_eq t ht u hu n p).symm
          · rw [Set.indicator_of_notMem hzb]; exact bot_le
        · -- Case k 2 + 15 <= k 1
          have hk15:k 2 + 15 ≤ k 1:=by omega
          have hdiv16:OAI.RVM.cappedRepresentative (k 1) ≤ OAI.RVM.cappedRepresentative (k 2) / 16 :=
            cRep_le_div16_of_add4 (by omega)
          have hdiv1024:OAI.RVM.cappedRepresentative (k 1) ≤
              (1 / 1024) * OAI.RVM.cappedRepresentative (k 2) :=
            cRep_le_div1024_of_add10 (by omega)
          have hprod32:1 / 32 ≤ OAI.RVM.sourceRepresentative (k 0) *
              OAI.RVM.cappedRepresentative (k 1) *
              Real.sqrt (max 1 T * OAI.RVM.cappedRepresentative (k 3)):=by
            have hnot : ¬ (OAI.RVM.sourceRepresentative (k 0) *
                OAI.RVM.cappedRepresentative (k 1) *
                Real.sqrt (max 1 T * OAI.RVM.cappedRepresentative (k 3)) ≤ 1) :=
              fun h=>hkQ ⟨hdiv1024,h⟩
            linarith
          have h_to_rfun:(∫⁻ z:OAI.RVM.ConeCoordinate,
              ∫⁻ p in OAI.RVM.coneBinMomentumSet (Bk k) z.2.2.1 (OAI.RVM.velocity (V_fn z.1)),
                g_tri (z,p) ∂volume
              ∂OAI.RVM.physicalBinMeasure V_fn (Bk k) J_open) ≤ rfun k:=by
            have hsub_base:OAI.RVM.physicalBinBase V_fn (Bk k) J_open ⊆
                OAI.RVM.physicalBinBase V_fn (Bk k) (Icc a b) :=
              fun z hz=>⟨hz.1.2,hz.2⟩
            refine (lintegral_mono_set hsub_base).trans ?_
            refine setLIntegral_mono'
              (OAI.RVM.measurableSet_physicalBinBase hV_meas (Bk k) measurableSet_Icc) fun z hz=>?_
            refine (lintegral_mono fun p=>?_).trans
              (F.selectedSourceTriangle_density_le hw0 zX Qᶜ Q hJ hnorm_band (Bk k) hz)
            dsimp only [g_tri,OAI.RVM.selectedConeTriangle]
            by_cases hjo:z.1 ∈ J_open
            · rw [Set.indicator_of_mem hjo,Set.indicator_of_mem hjo.2]
            · simp only [Set.indicator_of_notMem hjo,ContinuousLinearMap.zero_apply,
                norm_zero,ENNReal.ofReal_zero]; exact bot_le
          by_cases hlow_cond:OAI.RVM.cappedRepresentative (k 2) * w ≤ 32
          · have hkl:k ∈ sec_low:=⟨hdiv16,hlow_cond⟩
            refine h_to_rfun.trans ?_
            rw [← Set.indicator_of_mem hkl rfun]
            exact le_add_self
          · have hfar_w:32 ≤ OAI.RVM.cappedRepresentative (k 2) * w:=le_of_not_ge hlow_cond
            by_cases hsrc_P:OAI.RVM.sourceRepresentative (k 0) ≤ 128 * P
            · have hkf:k ∈ sec_far:=⟨hsrc_P,hdiv16,hfar_w,hprod32⟩
              refine h_to_rfun.trans ?_
              rw [← Set.indicator_of_mem hkf rfun]
              exact le_add_self.trans le_self_add
            · have htrunc:rfun k = 0 :=
                F.physicalProjectedSource_integral_source_truncate hs hsource N_src hN_src
                  X_fn V_fn Q hV_meas measurableSet_Icc hJ w k (fun h=>hsrc_P h.2.2)
              exact (h_to_rfun.trans_eq htrunc).trans bot_le
      · rw [Set.indicator_of_notMem hkQ]; exact bot_le
    refine (hlhs_le.trans (hcov.trans (ENNReal.tsum_le_tsum hk_route))).trans ?_
    rw [ENNReal.tsum_add,ENNReal.tsum_add,add_assoc]
    refine add_le_add le_rfl ?_
    have hfar_bnd:=hfar sol T F hs hTpos.le hTH.2 hf0 zX (tsupport g) Q a b w M A₀ P
      hg_cp hsupp_eq ha0 hbT hba (zero_lt_one.trans_le hM) (zero_le_one.trans hA₀)
      hP0 hL1 hw1 hwP hnorm_band hIB_Z hIB_G
    have hlow_bnd:=hlow sol T F hs hTpos.le hf0 zX (tsupport g) Q a b w P
      hg_cp hsupp_eq ha0 hbT hba hw0 hwP hPw2 hP0 hL1 hsource hnorm_band
    dsimp only at hfar_bnd hlow_bnd
    refine (add_le_add hfar_bnd hlow_bnd).trans ?_
    dsimp only [e,sol,s,L,C]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hT_le:max 1 T ^ 2 ≤ max 1 H ^ 2 :=
      pow_le_pow_left₀ (by positivity) (max_le_max_left 1 hTH.2) 2
    have hL25:Real.log (2 + P) ^ 2 ≤ Real.log (2 + P) ^ 5 :=
      pow_le_pow_right₀ hL1 (by omega)
    have h1w:1 ≤ (1 + M + Real.sqrt A₀) * w :=
      one_le_mul_of_one_le_of_one_le (by linarith [Real.sqrt_nonneg A₀]) hw1
    have hM_le:1 + 16384 * (M + Real.sqrt A₀) ≤ 16384 * (1 + M + Real.sqrt A₀):=by
      linarith [Real.sqrt_nonneg A₀]
    have hp1:C_far * V * (1 + 16384 * (M + Real.sqrt A₀)) * w * Real.log (2 + P) ^ 5 ≤
        (C_far * 16384 * (1 + V)) * (1 + M + Real.sqrt A₀) * w * Real.log (2 + P) ^ 5:=by
      have hV1:V ≤ 1 + V:=by linarith
      have hc1:C_far * V * (1 + 16384 * (M + Real.sqrt A₀)) ≤
          C_far * (1 + V) * (16384 * (1 + M + Real.sqrt A₀)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hV1 hC_far) hM_le (by positivity) (by positivity)
      calc C_far * V * (1 + 16384 * (M + Real.sqrt A₀)) * w * Real.log (2 + P) ^ 5
        _ ≤ (C_far * (1 + V) * (16384 * (1 + M + Real.sqrt A₀))) * w * Real.log (2 + P) ^ 5 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hw0.le) (by positivity)
        _ = _:=by ring
    have hp2:C_low * (1 + V) * max 1 T ^ 2 * Real.log (2 + P) ^ 2 ≤
        (C_low * max 1 H ^ 2 * (1 + V)) * (1 + M + Real.sqrt A₀) * w * Real.log (2 + P) ^ 5:=by
      have hc2:C_low * (1 + V) * max 1 T ^ 2 * Real.log (2 + P) ^ 2 ≤
          C_low * (1 + V) * max 1 H ^ 2 * Real.log (2 + P) ^ 5 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hT_le (by positivity)) hL25
          (by positivity) (by positivity)
      calc C_low * (1 + V) * max 1 T ^ 2 * Real.log (2 + P) ^ 2
        _ ≤ (C_low * max 1 H ^ 2 * (1 + V)) * 1 * Real.log (2 + P) ^ 5:=by linarith
        _ ≤ (C_low * max 1 H ^ 2 * (1 + V)) * ((1 + M + Real.sqrt A₀) * w) * Real.log (2 + P) ^ 5 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h1w (by positivity)) (by positivity)
        _ = _:=by ring
    linarith

end
end OMA.Leaf_H3

theorem OMA.solution : OMA.R_wp_regularity_of_solutions_of_vlasov_maxwell_equations_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := OMA.Leaf_H3.leaf_main
