-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_480687
import Mathlib
open Function renaming update_of_ne->xUn,update_self->xUs,update->xUp,comp_def->xCd,mem_support->xMs
open Finset renaming mem_univ->xFu,univ->xUv,range->xRg,sum_congr->xSc,prod_congr->xPc,mem_filter->xMf,mul_prod_erase->xMp,ne_of_mem_erase->xNe,analyticAt_fun_sum->xAs,analyticAt_fun_prod->xAp,sum_add_distrib->xSa,prod_mul_distrib->xPm,single_le_sum->xSl,sum_eq_zero->xSz,prod_eq_one->xPo,prod_eq_single->xPs,add_sum_erase->xAe,mem_insert_of_mem->xMi,prod_pos->xPp,prod_nonneg->xPn,sum_le_sum->xSs,prod_le_prod->xPl,filter_subset->xFs,sum_subset->xSb,mem_range->xMr,mem_Icc->xIc,mem_erase->xMe
open Fin renaming succ->xSu,cons->xCn,cases->xCs,cons_zero->xCz,cons_succ->xCk,insertNth_apply_succAbove->xIa,insertNth_apply_same->xIs,succ_ne_zero->xSn,sum_univ_succ->xSv,prod_univ_succ->xPv
open Real renaming norm_eq_abs->xRa,smoothTransition->xSt
open Metric renaming mem_ball->xMb,isOpen_ball->xOb,mem_ball_self->xBs,ball_subset_ball->xBb,ball_subset_closedBall->xBc,isOpen_iff->xOi,eventually_nhds_iff->xEn,mem_closedBall->xMc
open List renaming mem_map->xLm,mem_flatMap->xLf,mem_cons_of_mem->xLc,mem_cons_self->xLs,map_cons->xLq,sum_cons->xLu,map_append->xLa,sum_append->xLp,flatMap_cons->xLx
open ContinuousLinearMap renaming proj->xCp
open Pi renaming single->xPi,single_eq_of_ne->xPn0,single_eq_same->xPs0,add_apply->xPa,sub_apply->xPb
open MeasureTheory renaming setIntegral_congr_fun->xSi,integral_image_eq_integral_abs_det_fderiv_smul->xIj
open _root_ renaming dist_eq_norm->xDn,pi_norm_lt_iff->xPlt,pi_norm_le_iff_of_nonneg->xPle,image_eq_zero_of_notMem_tsupport->xNt,analyticAt_const->xAc,analyticAt_id->xAi,continuous_apply->xCa,continuous_const->xCc,min_le_left->xMl,min_le_right->xMr0,le_max_left->xXl,le_max_right->xXr,abs_of_pos->xA0,AnalyticOnNhd->XAo,AnalyticAt->XAa,HasCompactSupport->XHc,ContinuousOn->XCo,ContDiffOn->XCdo,ContDiff->XCd,tsupport->xTs,sub_zero->xS0,meromorphicOrderAt->xMo
private lemma mB0 {n:ℕ} {E:Type*} [SeminormedAddCommGroup E] {x:Fin n->E} {r:ℝ} (h:0<r) : x∈Metric.ball 0 r<->∀ i,‖x i‖<r := by rw[Metric.mem_ball,xDn,xS0,xPlt h]
open scoped Topology BigOperators ComplexConjugate
open Set Filter Metric MeasureTheory Complex
namespace N0
noncomputable def q0 {n:ℕ} (x:Fin n->ℝ):Fin n->ℂ:=fun i=>(x i:ℂ)
lemma q0b {n:ℕ} (x:Fin n->ℝ) (i:Fin n):q0 x i=(x i:ℂ):=rfl
lemma qx {n:ℕ} (x:Fin n->ℝ):‖q0 x‖ = ‖x‖ := by
 simp only[Pi.norm_def,q0,Complex.nnnorm_real]
lemma zS {n:ℕ} (x y:Fin n->ℝ):dist (q0 x) (q0 y)=dist x y:=by
 rw[xDn,xDn]
 have h:q0 x-q0 y=q0 (x-y):=by ext i;simp[q0]
 rw[h,qx]
lemma qM {n:ℕ}:Continuous (@q0 n) :=
 continuous_pi fun i=>Complex.continuous_ofReal.comp (xCa i)
lemma q0m {n:ℕ}:XCd ℝ (⊤ : ℕ∞) (@q0 n) :=
 contDiff_pi.mpr fun i =>
  ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ i)
def Q5 {n:ℕ} (F:(Fin n->ℂ)->ℂ) (U:Set (Fin n->ℝ)):Prop :=
 ∀ x∈U,(F (q0 x)).im=0
def q8 (n k:ℕ):Finset (Fin k->Fin n) :=
 xUv.filter Monotone
lemma zn (k r:ℕ) (hr:r ≤ k) :
  (xUv.filter fun t:Fin k=>t.1 < r).card=r:=by
 let f:Fin r ↪ Fin k :=
  ⟨fun i=>⟨i.1,by omega⟩,fun i j hij=>Fin.ext (by simpa using congrArg Fin.val hij)⟩
 have h0:(xUv.filter fun t:Fin k=>t.1 < r)=xUv.map f:=by
  ext t;simp only[xMf,xFu,true_and,Finset.mem_map,f];exact ⟨fun ht=>⟨⟨t.1,ht⟩,rfl⟩,fun ⟨i,hi⟩=>hi ▸ i.2⟩
 rw[h0,Finset.card_map,Finset.card_fin]
lemma q0J (k:ℕ) :
  (q8 0 k).card=if k=0 then 1 else 0:=by
 cases k with
 | zero =>
  have:q8 0 0=xUv:=by
   ext σ;simp[q8,Monotone]
  simp[this]
 | succ k =>
  have:q8 0 (k+1) = ∅ := by
   ext σ;simp only[q8,xMf,xFu,true_and,Finset.notMem_empty,iff_false];exact Fin.elim0 (σ 0)
  simp[this]
lemma zp {n k r:ℕ} {σ:Fin k->Fin (n+1)}
  (h2:Monotone σ) (h1:(xUv.filter fun t:Fin k=>σ t=0).card=r)
  (t:Fin k):σ t=0<->t.1 < r:=by
 constructor
 {intro h4;by_contra hge
  have h3:(xUv.filter fun s:Fin k=>s.1 < t.1+1) ⊆
    (xUv.filter fun s:Fin k=>σ s=0):=by
   intro s hs;simp only[xMf,xFu,true_and] at hs ⊢;have h0:σ s ≤ σ t:=h2 (show s ≤ t by exact Nat.le_of_lt_succ hs);rw[h4] at h0;exact le_antisymm h0 (Fin.zero_le _)
  have h0:=Finset.card_le_card h3;rw[h1,zn k (t.1+1) (by omega)] at h0;omega}
 {intro h5;by_contra hne
  have h3:(xUv.filter fun s:Fin k=>σ s=0) ⊆
    (xUv.filter fun s:Fin k=>s.1 < t.1):=by
   intro s hs;simp only[xMf,xFu,true_and] at hs ⊢;by_contra hge;have h0:σ t ≤ σ s:=h2 (show t ≤ s by omega);rw[hs] at h0;exact hne (le_antisymm h0 (Fin.zero_le _))
  have h0:=Finset.card_le_card h3;rw[h1,zn k t.1 (by omega)] at h0;omega}
lemma q01 {n k:ℕ} (a:Fin (n+1)->ℂ) :
  ∑ σ∈q8 (n+1) k,∏ t:Fin k,a (σ t) =
   ∑ r∈xRg (k+1),
    a 0^r * ∑ τ∈q8 n (k-r),∏ t:Fin (k-r),a (τ t).succ:=by
 have h2:∀ σ∈q8 (n+1) k,
   (xUv.filter fun t:Fin k=>σ t=0).card∈xRg (k+1):=by
  intro σ _;rw[xMr];exact Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))
 rw[← Finset.sum_fiberwise_of_maps_to h2];refine xSc rfl fun r hr => ?_
 rw[xMr,Nat.lt_succ_iff] at hr
 let e:(Fin (k-r)->Fin n)->(Fin k->Fin (n+1)):=fun τ t =>
  if h:t.1 < r then 0 else (τ ⟨t.1-r,by omega⟩).succ
 rw[Finset.mul_sum]
 refine Finset.sum_bij' (fun σ h0=>fun t=>(σ ⟨t.1+r,by omega⟩).pred (by
   simp only[xMf,q8,xFu,true_and] at h0;intro h4;have he:=(zp h0.1 h0.2 ⟨t.1+r,by omega⟩).mp h4;change t.1+r < r at he
   omega))
  (fun τ _=>e τ) ?_ ?_ ?_ ?_ ?_
 {intro σ h0;simp only[xMf,q8,xFu,true_and] at h0 ⊢;intro i j h9
  have hc:σ ⟨i.1+r,by omega⟩ ≤ σ ⟨j.1+r,by omega⟩ :=
   h0.1 (show (⟨i.1+r,by omega⟩:Fin k) ≤ ⟨j.1+r,by omega⟩ by
    change i.1+r ≤ j.1+r;omega)
  exact Fin.pred_le_pred_iff.mpr hc}
 {intro τ h8;simp only[xMf,q8,xFu,true_and] at h8 ⊢;refine ⟨?_,?_⟩
  {intro i j h9;simp only[e]
   split_ifs with hi hj hj
   {exact le_rfl}
   {exact Fin.zero_le _}
   {exfalso;exact hi (lt_of_le_of_lt h9 hj)}
   {exact Fin.succ_le_succ_iff.mpr (h8 (show (⟨i.1-r,_⟩:Fin (k-r)) ≤ ⟨j.1-r,_⟩ by
     change i.1-r ≤ j.1-r;omega))}}
  {have h1:(xUv.filter fun t:Fin k=>e τ t=0) =
     (xUv.filter fun t:Fin k=>t.1 < r):=by
    ext t;simp only[xMf,xFu,true_and,e]
    split_ifs with ht
    {simp[ht]}
    {simp[ht,xSn]}
   rw[h1,zn k r hr]}}
 {intro σ h0
  funext t
  simp only[xMf,q8,xFu,true_and] at h0;simp only[e]
  split_ifs with ht
  {exact ((zp h0.1 h0.2 t).mpr ht).symm}
  {simp only[Fin.succ_pred];congr 1;apply Fin.ext;exact Nat.sub_add_cancel (by omega)}}
 {intro τ _
  funext t
  simp only[e]
  have h7:¬ t.1+r < r:=by omega
  simp only[h7,↓reduceDIte,Fin.pred_succ];congr 1;apply Fin.ext;exact Nat.add_sub_cancel t.1 r}
 {intro σ h0;simp only[xMf,q8,xFu,true_and] at h0;rw[← Finset.prod_filter_mul_prod_filter_not xUv (fun t:Fin k=>t.1 < r)];congr 1
  {trans ∏ _t∈xUv.filter (fun t:Fin k=>t.1 < r),a 0
   {refine xPc rfl fun t ht => ?_
    simp only[xMf,xFu,true_and] at ht;rw[(zp h0.1 h0.2 t).mpr ht]}
   {rw[Finset.prod_const,zn k r hr]}}
  {refine Finset.prod_bij (fun t ht=>⟨t.1-r,by
    simp only[xMf,xFu,true_and] at ht;omega⟩) ?_ ?_ ?_ ?_
   {intro _ _;exact xFu _}
   {intro hd h3 ha h5 hb;simp only[xMf,xFu,true_and] at h3 h5;apply Fin.ext;have h6:=congrArg Fin.val hb;dsimp at h6;omega}
   {intro b _;refine ⟨⟨b.1+r,by omega⟩,?_,?_⟩
    {simp}
    {apply Fin.ext;exact Nat.add_sub_cancel b.1 r}}
   {intro t ht;simp only[xMf,xFu,true_and] at ht;simp only[Fin.succ_pred];congr 2;apply Fin.ext;exact (Nat.sub_add_cancel (by omega)).symm}}}
lemma zG (n k:ℕ):(q8 n k).card ≤ (k+1)^n:=by
 induction n generalizing k with
 | zero =>
  rw[q0J]
  split_ifs <;> simp
 | succ n ih =>
  have h1:=q01 (n:=n) (k:=k) (fun _=>(1:ℂ));simp only[one_pow,Finset.prod_const_one,Finset.sum_const,nsmul_eq_mul,mul_one,one_mul] at h1
  have h2:(q8 (n+1) k).card = ∑ r∈xRg (k+1),(q8 n (k-r)).card:=by
   exact_mod_cast h1
  rw[h2,pow_succ']
  calc ∑ r∈xRg (k+1),(q8 n (k-r)).card
      ≤ ∑ _r∈xRg (k+1),(k+1)^n:=by
        refine xSs fun r _=>(ih (k-r)).trans ?_
        exact Nat.pow_le_pow_left (by omega) n
    _=(k+1)*(k+1)^n:=by simp
lemma zv (n:ℕ) {ρ:ℝ} (h8:0 ≤ ρ) (ha:ρ < 1) :
  Summable (fun k:ℕ=>((k+1:ℝ)^n)*ρ^k):=by
 rcases eq_or_lt_of_le h8 with rfl | hρpos
 {refine summable_of_ne_finset_zero (s:={0}) fun k hk => ?_
  simp only[Finset.mem_singleton] at hk;rw[zero_pow hk,mul_zero]}
 {set r:ℝ:=(1+ρ)/2 with hr_def
  have h5:r < 1:=by linarith
  have h3:ρ < r:=by linarith
  have h0:0 < r:=by linarith
  have h4:1 < (ρ/r)⁻¹ := by
   rw[one_lt_inv₀ (by positivity)];exact (div_lt_one h0).mpr h3
  have h6:Tendsto (fun k:ℕ=>((k+1:ℝ)^n)*(ρ/r)^k) atTop (𝓝 0):=by
   have hd:Tendsto (fun k:ℕ=>((k:ℝ)^n)/((ρ/r)⁻¹)^k) atTop (𝓝 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt n h4
   have he:Tendsto (fun k:ℕ=>((k:ℝ)^n)*(ρ/r)^k) atTop (𝓝 0):=by
    refine hd.congr fun k => ?_
    rw[div_eq_mul_inv,inv_pow,inv_inv]
   have hc:=he.comp (tendsto_add_atTop_nat 1)
   have hb:(fun k:ℕ=>((k+1:ℝ)^n)*(ρ/r)^k) =
     fun k=>(ρ/r)⁻¹ * (((k+1:ℕ):ℝ)^n*(ρ/r)^(k+1)):=by
    ext k;push_cast;rw[pow_succ'];have h9:ρ/r≠0:=ne_of_gt (div_pos hρpos h0);field_simp[h9]
   rw[hb];simpa using hc.const_mul (ρ/r)⁻¹
  obtain ⟨C,hC⟩:=h6.bddAbove_range
  refine Summable.of_nonneg_of_le (fun k=>by positivity) (fun k => ?_)
   ((summable_geometric_of_lt_one h0.le h5).mul_left C)
  have h7:ρ^k=(ρ/r)^k*r^k:=by
   rw[div_pow,div_mul_cancel₀ _ (pow_ne_zero k (ne_of_gt h0))]
  rw[h7,← mul_assoc];exact mul_le_mul_of_nonneg_right (hC ⟨k,rfl⟩) (by positivity)}
lemma zI {n:ℕ} {a:Fin n->ℂ} (ha:∀ i,‖a i‖ < 1) :
  HasSum (fun k => ∑ σ∈q8 n k,∏ t:Fin k,a (σ t))
   (∏ i:Fin n,(1-a i)⁻¹):=by
 induction n with
 | zero =>
  simp only[Finset.univ_eq_empty,Finset.prod_empty]
  have hd:(fun k => ∑ σ∈q8 0 k,∏ t:Fin k,a (σ t)) =
    fun k=>if k=0 then (1:ℂ) else 0:=by
   ext k
   cases k with
   | zero =>
    have:q8 0 0=xUv:=by ext σ;simp[q8,Monotone]
    simp[this]
   | succ k =>
    have:q8 0 (k+1) = ∅ := by
     ext σ;simp only[q8,xMf,xFu,true_and,Finset.notMem_empty,iff_false];exact Fin.elim0 (σ 0)
    simp[this]
  rw[hd];exact hasSum_ite_eq 0 (1:ℂ)
 | succ n ih =>
  have h0:HasSum (fun r:ℕ=>a 0^r) (1-a 0)⁻¹ :=
   hasSum_geometric_of_norm_lt_one (ha 0)
  have h3:Summable (fun r:ℕ=>‖a 0^r‖):=by
   simp_rw [norm_pow]
   exact summable_geometric_of_lt_one (norm_nonneg _) (ha 0)
  let b:Fin n->ℂ:=fun i=>a i.succ
  have hb:∀ i,‖b i‖ < 1:=fun i=>ha i.succ
  have h1:=ih hb
  have h4:Summable (fun k:ℕ=>‖∑ τ∈q8 n k,∏ t:Fin k,b (τ t)‖):=by
   let ρ:ℝ:=if hn:n=0 then 0 else xUv.sup'
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)))
    (fun i:Fin n=>‖b i‖)
   have h2:0 ≤ ρ:=by
    dsimp[ρ];split_ifs with hn
    {exact le_rfl}
    {exact le_trans (norm_nonneg _) (Finset.le_sup' (fun i:Fin n=>‖b i‖) (xFu ⟨0,Nat.pos_of_ne_zero hn⟩))}
   have h8:ρ < 1:=by
    dsimp[ρ];split_ifs with hn
    {norm_num}
    {exact (Finset.sup'_lt_iff _).mpr fun i _=>hb i}
   have h7:∀ k,‖∑ τ∈q8 n k,∏ t:Fin k,b (τ t)‖ ≤
     ((k+1:ℝ)^n)*ρ^k:=by
    intro k
    calc ‖∑ τ∈q8 n k,∏ t:Fin k,b (τ t)‖
        ≤ ∑ τ∈q8 n k,‖∏ t:Fin k,b (τ t)‖ := norm_sum_le _ _
      _ ≤ ∑ _τ∈q8 n k,ρ^k:=by
          refine xSs fun τ _ => ?_
          rw[norm_prod]
          calc ∏ t:Fin k,‖b (τ t)‖ ≤ ∏ _t:Fin k,ρ:=by
                refine xPl (fun t _=>norm_nonneg _) fun t _ => ?_
                dsimp[ρ]
                split_ifs with hn
                { exact Fin.elim0 (hn ▸ τ t)}
                { exact Finset.le_sup' (fun i:Fin n=>‖b i‖) (xFu _)}
            _=ρ^k:=by simp
      _=(q8 n k).card*ρ^k:=by simp
      _ ≤ ((k+1:ℝ)^n)*ρ^k:=by
          gcongr
          exact_mod_cast zG n k
   exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) h7
    (zv n h2 h8)
  let hc:ℕ->ℂ:=fun r=>a 0^r
  let h9:ℕ->ℂ:=fun k => ∑ τ∈q8 n k,∏ t:Fin k,b (τ t)
  have h5:=summable_sum_mul_antidiagonal_of_summable_mul
   (summable_mul_of_summable_norm (f:=hc) (g:=h9) h3 h4)
  have h6:=tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f:=hc) (g:=h9) h3 h4;rw[h0.tsum_eq,h1.tsum_eq] at h6;rw[xPv,h6];refine h5.hasSum.congr_fun fun k => ?_
  rw[q01 a];exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun r m=>hc r*h9 m) k).symm
lemma zs {n:ℕ} (ζ:ℂ) :
  Differentiable ℂ (fun y:Fin n->ℂ=>(xCn ζ y:Fin (n+1)->ℂ)):=by
 refine differentiable_pi.mpr fun i => ?_
 refine xCs ?_ ?_ i
 {simp[differentiable_const]}
 {intro j;simpa using differentiable_apply j}
lemma qO {n:ℕ} (y:Fin n->ℂ) :
  Differentiable ℂ (fun ζ:ℂ=>(xCn ζ y:Fin (n+1)->ℂ)):=by
 refine differentiable_pi.mpr fun i => ?_
 refine xCs ?_ ?_ i
 {simp}
 {intro j;simp[differentiable_const]}
lemma q0K {n:ℕ} {f:(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℂ)}
  {c w:Fin n->ℂ} {R:ℝ}
  (hR:0 < R) (hU:IsOpen U) (hc:closedBall c R⊆U) (hw:w∈ball c R)
  (h1:DifferentiableOn ℂ f U) :
  ((2*Real.pi*I)^n)⁻¹ *
   torusIntegral (fun z=>(∏ i:Fin n,(z i-w i)⁻¹)*f z) c (fun _=>R)=f w:=by
 induction n with
 | zero =>
  rw[torusIntegral_dim0];simp[Subsingleton.elim c w]
 | succ n ih =>
  have h0:∀ i:Fin (n+1),w i∈ball (c i) R:=by
   intro i;rw[xMb,xDn] at hw ⊢;exact (norm_le_pi_norm (w-c) i).trans_lt hw
  have ha:XCo f (closedBall c R):=h1.continuousOn.mono hc
  have hi:TorusIntegrable (fun z=>(∏ i:Fin (n+1),(z i-w i)⁻¹)*f z) c (fun _=>R):=by
   refine XCo.integrableOn_Icc ?_
   have he:Continuous (torusMap c (fun _:Fin (n+1)=>R)):=by
    refine continuous_pi fun i => ?_
    unfold torusMap;fun_prop
   have q19:MapsTo (torusMap c (fun _:Fin (n+1)=>R)) (Icc 0 (fun _=>2*Real.pi))
     (closedBall c R):=by
    intro θ _;rw[xMc,xDn,xPle hR.le];intro i;simp[torusMap,xA0 hR]
   refine XCo.mul ?_ (ha.comp he.continuousOn q19);refine continuousOn_finsetProd _ fun i _=>XCo.inv₀ ?_ ?_
   {exact ((xCa i).comp he).continuousOn.sub continuousOn_const}
   {intro θ _
    have hb:‖torusMap c (fun _=>R) θ i-c i‖ = R:=by
     simp[torusMap,xA0 hR]
    have hk:‖w i-c i‖ < R:=by simpa[xMb,xDn] using h0 i
    intro hj;have:torusMap c (fun _=>R) θ i=w i:=sub_eq_zero.mp hj;rw[this] at hb;linarith}
  rw[torusIntegral_succ hi]
  have h8:∀ ζ∈sphere (c 0) R,
    torusIntegral (fun y=>(∏ i:Fin (n+1),((xCn ζ y:Fin (n+1)->ℂ) i-w i)⁻¹)*f (xCn ζ y)) (c∘xSu) ((fun _=>R)∘xSu) =
     (2*Real.pi*I)^n*((ζ-w 0)⁻¹ * f (xCn ζ (w∘xSu))):=by
   intro ζ h9
   have h4:dist ζ (c 0) ≤ R:=by simpa[mem_sphere] using h9.le
   have h6:(fun y:Fin n->ℂ=>(∏ i:Fin (n+1),((xCn ζ y:Fin (n+1)->ℂ) i-w i)⁻¹)*f (xCn ζ y)) =
     fun y=>(ζ-w 0)⁻¹ * ((∏ i:Fin n,(y i-w i.succ)⁻¹)*f (xCn ζ y)):=by
    ext y;rw[xPv];simp[mul_assoc]
   rw[h6,torusIntegral_const_mul];let U':Set (Fin n->ℂ):=(fun y=>xCn ζ y) ⁻¹' U;have hl:IsOpen U':=hU.preimage (zs ζ).continuous
   have hm:closedBall (c∘xSu) R⊆U':=by
    intro y hy;apply hc;rw[xMc,xDn,xPle hR.le];intro i;refine xCs ?_ ?_ i
    {simpa[xDn] using h4}
    {intro j;rw[xMc,xDn,xPle hR.le] at hy;simpa using hy j}
   have ho:(w∘xSu)∈ball (c∘xSu) R:=by
    rw[xMb,xDn,xPlt hR];intro j;simpa[xMb,xDn] using h0 j.succ
   have hn:DifferentiableOn ℂ (fun y=>f (xCn ζ y)) U' :=
    h1.comp (zs ζ).differentiableOn (fun _ hy=>hy)
   have hg:=ih hl hm ho hn
   have h2:(2*Real.pi*I:ℂ)^n≠0:=by
    exact pow_ne_zero n (by simp[Real.pi_ne_zero,I_ne_zero])
   have hf:torusIntegral (fun y=>(∏ i:Fin n,(y i-w i.succ)⁻¹)*f (xCn ζ y))
     (c∘xSu) (fun _=>R)=(2*Real.pi*I)^n*f (xCn ζ (w∘xSu)):=by
    have:=congrArg ((2*Real.pi*I:ℂ)^n * ·) hg;rwa[← mul_assoc,mul_inv_cancel₀ h2,one_mul] at this
   change (ζ-w 0)⁻¹ * torusIntegral (fun y=>(∏ i:Fin n,(y i-w i.succ)⁻¹)*f (xCn ζ y))
     (c∘xSu) (fun _=>R)=_
   rw[hf];ring
  have h5 : ∮ ζ in C(c 0,R),
    torusIntegral (fun y=>(∏ i:Fin (n+1),((xCn ζ y:Fin (n+1)->ℂ) i-w i)⁻¹)*f (xCn ζ y)) (c∘xSu) ((fun _=>R)∘xSu) =
    ∮ ζ in C(c 0,R),(2*Real.pi*I)^n *
     ((ζ-w 0)⁻¹ * f (xCn ζ (w∘xSu))):=by
   refine circleIntegral.integral_congr hR.le fun ζ h9=>h8 ζ h9
  rw[h5,circleIntegral.integral_const_mul]
  have hh:(∮ ζ in C(c 0,R),(ζ-w 0)⁻¹ * f (xCn ζ (w∘xSu))) =
    (2*Real.pi*I)*f w:=by
   have q19:MapsTo (fun ζ=>xCn ζ (w∘xSu)) (closedBall (c 0) R) U:=by
    intro ζ h9;apply hc;rw[xMc,xDn,xPle hR.le];intro i;refine xCs ?_ ?_ i
    {simpa[xMc,xDn] using h9}
    {intro j;have:=h0 j.succ;rw[xMb,xDn] at this;simpa using this.le}
   have h7:DifferentiableOn ℂ (fun ζ=>f (xCn ζ (w∘xSu))) (closedBall (c 0) R) :=
    h1.comp (qO (w∘xSu)).differentiableOn q19
   have h3:=Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (s := ∅) countable_empty (h0 0) h7.continuousOn (fun ζ h9=>(h1.differentiableAt (hU.mem_nhds (q19 (xBc h9.1)))).comp ζ ((qO (w∘xSu)) ζ))
   have hd:xCn (w 0) (w∘xSu)=w:=by
    ext i;refine xCs ?_ ?_ i <;> simp
   simpa[smul_eq_mul,hd] using h3
  rw[hh]
  have h2:(2*Real.pi*I:ℂ)≠0:=by
   simp[Real.pi_ne_zero,I_ne_zero]
  rw[pow_succ'];field_simp[h2]
noncomputable def q0k {n k:ℕ} (σ:Fin k->Fin n) :
  ContinuousMultilinearMap ℂ (fun _:Fin k=>Fin n->ℂ) ℂ :=
 MultilinearMap.mkContinuous
  {toFun:=fun v => ∏ t:Fin k,v t (σ t)
   map_update_add':=fun v t x y=>by
    classical
    simp_rw [← xMp xUv _ (xFu t)]
    have h1:∀ s∈xUv.erase t,xUp v t (x+y) s (σ s)=v s (σ s):=by
     intro s hs;rw[xUn (xNe hs)]
    have h2:∀ s∈xUv.erase t,xUp v t x s (σ s)=v s (σ s):=by
     intro s hs;rw[xUn (xNe hs)]
    have h3:∀ s∈xUv.erase t,xUp v t y s (σ s)=v s (σ s):=by
     intro s hs;rw[xUn (xNe hs)]
    rw[xPc rfl h1,xPc rfl h2,xPc rfl h3];simp[add_mul]
   map_update_smul':=fun v t c x=>by
    classical
    simp_rw [← xMp xUv _ (xFu t)]
    have h1:∀ s∈xUv.erase t,xUp v t (c•x) s (σ s)=v s (σ s):=by
     intro s hs;rw[xUn (xNe hs)]
    have h2:∀ s∈xUv.erase t,xUp v t x s (σ s)=v s (σ s):=by
     intro s hs;rw[xUn (xNe hs)]
    rw[xPc rfl h1,xPc rfl h2];simp[mul_assoc] }
  1
  (fun v=>by
   change ‖∏ t:Fin k,v t (σ t)‖ ≤ 1 * ∏ i:Fin k,‖v i‖;rw[one_mul,norm_prod]
   exact xPl (fun t _=>norm_nonneg _) (fun t _=>norm_le_pi_norm (v t) (σ t)))
lemma q10 {n k:ℕ} (σ:Fin k->Fin n) (v:Fin k->Fin n->ℂ) :
  q0k σ v = ∏ t:Fin k,v t (σ t):=rfl
lemma q0Z {n k:ℕ} (σ:Fin k->Fin n):‖q0k σ‖ ≤ 1 :=
 MultilinearMap.mkContinuous_norm_le _ zero_le_one _
lemma q0f (n:ℕ):‖(2*Real.pi*I:ℂ)^n‖ = (2*Real.pi)^n:=by
 rw[norm_pow,norm_mul,norm_mul,Complex.norm_I,mul_one,
  Complex.norm_of_nonneg (by positivity:(0:ℝ) ≤ Real.pi)]
 norm_num
theorem zc {n:ℕ} {f:(Fin n->ℂ)->ℂ} {Ω:Set (Fin n->ℂ)}
  (hf:DifferentiableOn ℂ f Ω) (hF:IsOpen Ω):XAo ℂ f Ω:=by
 intro c hc;obtain ⟨R,hR,hx⟩:=xOi.mp hF c hc
 set r:ℝ:=R/2 with hr_def
 have hr:0 < r:=half_pos hR;have hG:closedBall c r⊆Ω:=(closedBall_subset_ball (by linarith)).trans hx;have hj:XCo f (closedBall c r):=hf.continuousOn.mono hG;obtain ⟨M,hM⟩:=(isCompact_closedBall c r).exists_bound_of_continuousOn hj;set M':ℝ:=max M 0;have hH:0 ≤ M':=xXr M 0;have hO:∀ z∈closedBall c r,‖f z‖ ≤ M':=fun z hz=>(hM z hz).trans (xXl M 0)
 let coeff:∀ k,(Fin k->Fin n)->ℂ:=fun k σ =>
  ((2*Real.pi*I)^n)⁻¹ *
   torusIntegral (fun z=>(∏ i:Fin n,(z i-c i)⁻¹)*(∏ t:Fin k,(z (σ t)-c (σ t))⁻¹)*f z) c (fun _=>r)
 let p:FormalMultilinearSeries ℂ (Fin n->ℂ) ℂ:=fun k =>
  ∑ σ∈q8 n k,coeff k σ•q0k σ
 have h5:∀ θ:Fin n->ℝ,torusMap c (fun _=>r) θ∈closedBall c r:=by
  intro θ;rw[xMc,xDn,xPle hr.le];intro i;simp[torusMap,xA0 hr]
 have h7:∀ k (σ:Fin k->Fin n),‖coeff k σ‖ ≤ M'*(r⁻¹)^k:=by
  intro k σ;dsimp[coeff];rw[norm_mul,norm_inv,q0f]
  have hh:‖torusIntegral (fun z=>(∏ i:Fin n,(z i-c i)⁻¹)*(∏ t:Fin k,(z (σ t)-c (σ t))⁻¹)*f z) c (fun _=>r)‖ ≤
    ((2*Real.pi)^n * ∏ _i:Fin n,|r|)*((r⁻¹)^n*(r⁻¹)^k*M'):=by
   refine norm_torusIntegral_le_of_norm_le_const fun θ => ?_
   rw[norm_mul,norm_mul,norm_prod,norm_prod]
   have h1 : ∏ i:Fin n,‖(torusMap c (fun _=>r) θ i-c i)⁻¹‖ = (r⁻¹)^n:=by
    simp[torusMap,xA0 hr]
   have h2 : ∏ t:Fin k,‖(torusMap c (fun _=>r) θ (σ t)-c (σ t))⁻¹‖ = (r⁻¹)^k:=by
    simp[torusMap,xA0 hr]
   rw[h1,h2];exact mul_le_mul_of_nonneg_left (hO _ (h5 θ)) (by positivity)
  calc ((2*Real.pi)^n)⁻¹ * ‖torusIntegral _ c (fun _=>r)‖
      ≤ ((2*Real.pi)^n)⁻¹ *
          (((2*Real.pi)^n * ∏ _i:Fin n,|r|)*((r⁻¹)^n*(r⁻¹)^k*M')):=by
        exact mul_le_mul_of_nonneg_left hh (by positivity)
    _=M'*(r⁻¹)^k:=by
        simp only[Finset.prod_const,Finset.card_univ,Fintype.card_fin,xA0 hr]
        have hC:(2*Real.pi)^n≠0:=pow_ne_zero n (by positivity)
        have hI:r^n*(r⁻¹)^n=1:=by
          rw[← mul_pow,mul_inv_cancel₀ hr.ne',one_pow]
        calc ((2*Real.pi)^n)⁻¹ * (((2*Real.pi)^n*r^n)*(r⁻¹ ^ n*r⁻¹ ^ k*M'))
            = (((2*Real.pi)^n)⁻¹ * (2*Real.pi)^n)*(r^n*r⁻¹ ^ n)*(M'*r⁻¹ ^ k):=by ring
          _=M'*r⁻¹ ^ k:=by rw[inv_mul_cancel₀ hC,hI,one_mul,one_mul]
 have hq:∀ k,‖p k‖ ≤ M'*((k+1:ℝ)^n)*(r⁻¹)^k:=by
  intro k
  calc ‖p k‖ ≤ ∑ σ∈q8 n k,‖coeff k σ•q0k σ‖ := norm_sum_le _ _
    _ ≤ ∑ _σ∈q8 n k,M'*(r⁻¹)^k:=by
        refine xSs fun σ _ => ?_
        rw[norm_smul]
        calc ‖coeff k σ‖ * ‖q0k σ‖ ≤ ‖coeff k σ‖ * 1 :=
              mul_le_mul_of_nonneg_left (q0Z σ) (norm_nonneg _)
          _ ≤ M'*(r⁻¹)^k:=by rw[mul_one];exact h7 k σ
    _=(q8 n k).card*(M'*(r⁻¹)^k):=by simp
    _ ≤ ((k+1:ℝ)^n)*(M'*(r⁻¹)^k):=by
        gcongr;exact_mod_cast zG n k
    _=M'*((k+1:ℝ)^n)*(r⁻¹)^k:=by ring
 set ho:NNReal:=⟨r/2,by positivity⟩
 have hb:(0:ENNReal) < (ho:ENNReal):=ENNReal.coe_pos.mpr (by change 0 < r/2;positivity)
 have hp:(ho:ENNReal) ≤ p.radius:=by
  refine FormalMultilinearSeries.le_radius_of_summable_nnnorm p ?_;rw[← NNReal.summable_coe]
  have hB:∀ k,((‖p k‖₊ * ho^k:NNReal):ℝ) ≤ M'*(((k+1:ℝ)^n)*(1/2:ℝ)^k):=by
   intro k;push_cast;have:(ho:ℝ)=r/2:=rfl;rw[this]
   calc ‖p k‖ * (r/2)^k
       ≤ (M'*((k+1:ℝ)^n)*(r⁻¹)^k)*(r/2)^k :=
         mul_le_mul_of_nonneg_right (hq k) (by positivity)
     _=M'*(((k+1:ℝ)^n)*(1/2:ℝ)^k):=by
         have hE:r⁻¹ * (r/2)=1/2:=by field_simp[hr.ne']
         rw[mul_assoc,mul_assoc,← mul_pow,hE]
  exact Summable.of_nonneg_of_le (fun _=>NNReal.coe_nonneg _) hB
   ((zv n (by norm_num) (by norm_num)).mul_left M')
 refine ⟨p,(ho:ENNReal),hp,hb,?_⟩;intro y hy
 have ht:‖y‖ < r/2:=by
  rw[Metric.mem_eball,edist_zero_right,enorm_lt_coe] at hy;exact hy
 have h9:‖y‖ < r:=by linarith
 have hi:c+y∈ball c r:=by
  rw[xMb,xDn,add_sub_cancel_left];exact h9
 have hu:=q0K hr hF hG hi hf;rw[← hu];let Ibox:Set (Fin n->ℝ):=Icc (0:Fin n->ℝ) (fun _=>2*Real.pi)
 let g:ℕ->(Fin n->ℝ)->ℂ:=fun k θ =>
  ((2*Real.pi*I)^n)⁻¹ *
   ((∏ i:Fin n,(r:ℂ)*Complex.exp (θ i*I)*I)*((∏ i:Fin n,(torusMap c (fun _=>r) θ i-c i)⁻¹)*(∑ σ∈q8 n k,∏ t:Fin k,y (σ t)*(torusMap c (fun _=>r) θ (σ t)-c (σ t))⁻¹)*f (torusMap c (fun _=>r) θ)))
 have h0:Continuous (torusMap c (fun _:Fin n=>r)) :=
  continuous_pi fun i=>by unfold torusMap;fun_prop
 have h6:∀ i θ,torusMap c (fun _=>r) θ i-c i≠0:=by
  intro i θ
  have:‖torusMap c (fun _=>r) θ i-c i‖ = r:=by simp[torusMap,xA0 hr]
  intro h;rw[h,norm_zero] at this;linarith
 have hw:∀ k,p k (fun _=>y) = ∫ θ in Ibox,g k θ:=by
  intro k
  have hs:p k (fun _=>y) = ∑ σ∈q8 n k,coeff k σ * ∏ t:Fin k,y (σ t):=by
   change (∑ σ∈q8 n k,coeff k σ•q0k σ) (fun _=>y)=_;simp[q10]
  rw[hs]
  have hl:∀ σ∈q8 n k,
    coeff k σ * ∏ t:Fin k,y (σ t) =
    ∫ θ in Ibox,((2*Real.pi*I)^n)⁻¹ *
     ((∏ i:Fin n,(r:ℂ)*Complex.exp (θ i*I)*I)*((∏ i:Fin n,(torusMap c (fun _=>r) θ i-c i)⁻¹)*(∏ t:Fin k,y (σ t)*(torusMap c (fun _=>r) θ (σ t)-c (σ t))⁻¹) *
        f (torusMap c (fun _=>r) θ))):=by
   intro σ _;dsimp[coeff];unfold torusIntegral;rw[← integral_const_mul,← integral_mul_const];refine xSi measurableSet_Icc fun θ _ => ?_
   simp only[smul_eq_mul,xPm];ring
  rw[xSc rfl hl];rw[← integral_finsetSum]
  {refine xSi measurableSet_Icc fun θ _ => ?_
   dsimp[g];rw[Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]}
  {intro σ _;refine XCo.integrableOn_Icc ?_;refine XCo.mul continuousOn_const (XCo.mul ?_ (XCo.mul ?_ (hj.comp h0.continuousOn fun θ _=>h5 θ)))
   {exact (continuous_finsetProd _ fun i _=>by fun_prop).continuousOn}
   {refine XCo.mul ?_ ?_
    {exact (continuous_finsetProd _ fun i _=>Continuous.inv₀ (f:=fun θ=>torusMap c (fun _=>r) θ i-c i) (((xCa i).comp h0).sub xCc) (h6 i)).continuousOn}
    {exact (continuous_finsetProd _ fun t _=>xCc.mul (Continuous.inv₀ (f:=fun θ=>torusMap c (fun _=>r) θ (σ t)-c (σ t)) (((xCa (σ t)).comp h0).sub xCc) (h6 (σ t)))).continuousOn}}}
 simp_rw [hw]
 have h8:∀ θ∈Ibox,
   HasSum (fun k=>g k θ)
    (((2*Real.pi*I)^n)⁻¹ * ((∏ i:Fin n,(r:ℂ)*Complex.exp (θ i*I)*I)*((∏ i:Fin n,(torusMap c (fun _=>r) θ i-(c+y) i)⁻¹) *
       f (torusMap c (fun _=>r) θ)))):=by
  intro θ _;let a:Fin n->ℂ:=fun i=>y i*(torusMap c (fun _=>r) θ i-c i)⁻¹
  have ha:∀ i,‖a i‖ < 1:=by
   intro i;dsimp[a];rw[norm_mul,norm_inv]
   have h1:‖torusMap c (fun _=>r) θ i-c i‖ = r:=by simp[torusMap,xA0 hr]
   rw[h1,← div_eq_mul_inv,div_lt_one hr];exact (norm_le_pi_norm y i).trans_lt h9
  have hD:=zI ha
  have hk:(∏ i:Fin n,(torusMap c (fun _=>r) θ i-c i)⁻¹) *
    (∏ i:Fin n,(1-a i)⁻¹) =
    ∏ i:Fin n,(torusMap c (fun _=>r) θ i-(c+y) i)⁻¹ := by
   rw[← xPm];refine xPc rfl fun i _ => ?_
   dsimp[a];have hL:=h6 i θ;rw[← mul_inv];congr 1
   change (torusMap c (fun _=>r) θ i-c i) *
     (1-y i*(torusMap c (fun _=>r) θ i-c i)⁻¹) =
    torusMap c (fun _=>r) θ i-(c i+y i)
   field_simp[hL];ring
  have hA:=(hD.mul_left (∏ i:Fin n,(torusMap c (fun _=>r) θ i-c i)⁻¹)).mul_right
   (f (torusMap c (fun _=>r) θ))
  have hv:=(hA.mul_left (∏ i:Fin n,(r:ℂ)*Complex.exp (θ i*I)*I)).mul_left
   (((2*Real.pi*I)^n)⁻¹)
  rw[hk] at hv;exact hv
 have hm:∀ k,IntegrableOn (g k) Ibox volume:=by
  intro k;refine XCo.integrableOn_Icc ?_;refine XCo.mul continuousOn_const (XCo.mul ?_ (XCo.mul ?_ (hj.comp h0.continuousOn fun θ _=>h5 θ)))
  {exact (continuous_finsetProd _ fun i _=>by fun_prop).continuousOn}
  {refine XCo.mul ?_ ?_
   {exact (continuous_finsetProd _ fun i _=>Continuous.inv₀ (f:=fun θ=>torusMap c (fun _=>r) θ i-c i)
      (by fun_prop) (h6 i)).continuousOn}
   {exact (continuous_finsetSum _ fun σ _=>continuous_finsetProd _ fun t _=>xCc.mul (Continuous.inv₀ (f:=fun θ=>torusMap c (fun _=>r) θ (σ t)-c (σ t))
        (by fun_prop) (h6 (σ t)))).continuousOn}}
 have hd:volume.real Ibox=(2*Real.pi)^n:=by
  rw[Measure.real];change (volume (Icc (0:Fin n->ℝ) (fun _=>2*Real.pi))).toReal=(2*Real.pi)^n;rw[Pi.zero_def,Real.volume_Icc_pi_toReal (fun _=>Real.two_pi_pos.le)];simp
 have hn:Summable (fun k => ∫ θ in Ibox,‖g k θ‖):=by
  have hB:∀ k,∫ θ in Ibox,‖g k θ‖ ≤ M'*(((k+1:ℝ)^n)*(1/2:ℝ)^k):=by
   intro k
   have hK:∀ θ∈Ibox,‖g k θ‖ ≤
     ((2*Real.pi)^n)⁻¹ * (M'*(((k+1:ℝ)^n)*(1/2:ℝ)^k)):=by
    intro θ _;dsimp[g];rw[norm_mul,norm_mul,norm_mul,norm_mul,norm_inv,q0f]
    have h1:‖∏ i:Fin n,(r:ℂ)*Complex.exp (θ i*I)*I‖ = r^n:=by
     rw[norm_prod];simp[xA0 hr]
    have h2:‖∏ i:Fin n,(torusMap c (fun _=>r) θ i-c i)⁻¹‖ = (r⁻¹)^n:=by
     rw[norm_prod];simp[torusMap,xA0 hr]
    have h3:‖∑ σ∈q8 n k,∏ t:Fin k,y (σ t) *
      (torusMap c (fun _=>r) θ (σ t)-c (σ t))⁻¹‖ ≤
      ((k+1:ℝ)^n)*(1/2:ℝ)^k:=by
     calc ‖∑ σ∈q8 n k,∏ t:Fin k,y (σ t) *
             (torusMap c (fun _=>r) θ (σ t)-c (σ t))⁻¹‖
         ≤ ∑ σ∈q8 n k,‖∏ t:Fin k,y (σ t) *
             (torusMap c (fun _=>r) θ (σ t)-c (σ t))⁻¹‖ := norm_sum_le _ _
       _ ≤ ∑ _σ∈q8 n k,(1/2:ℝ)^k:=by
           refine xSs fun σ _ => ?_
           rw[norm_prod]
           calc ∏ t:Fin k,‖y (σ t)*(torusMap c (fun _=>r) θ (σ t)-c (σ t))⁻¹‖
               ≤ ∏ _t:Fin k,(1/2:ℝ):=by
                 refine xPl (fun _ _=>norm_nonneg _) fun t _ => ?_
                 rw[norm_mul,norm_inv]
                 have hJ:‖torusMap c (fun _=>r) θ (σ t)-c (σ t)‖ = r:=by
                   simp[torusMap,xA0 hr]
                 rw[hJ,← div_eq_mul_inv,div_le_iff₀ hr]
                 have hN:=(norm_le_pi_norm y (σ t)).trans_lt ht
                 linarith
             _=(1/2:ℝ)^k:=by simp
       _=(q8 n k).card*(1/2:ℝ)^k:=by simp
       _ ≤ ((k+1:ℝ)^n)*(1/2:ℝ)^k:=by
           gcongr;exact_mod_cast zG n k
    rw[h1,h2]
    have he:r^n*(r⁻¹)^n=1:=by
     rw[← mul_pow,mul_inv_cancel₀ hr.ne',one_pow]
    have h4:‖f (torusMap c (fun _=>r) θ)‖ ≤ M':=hO _ (h5 θ)
    calc ((2*Real.pi)^n)⁻¹ * (r^n*((r⁻¹)^n*‖∑ σ∈q8 n k,∏ t:Fin k,y (σ t)*(torusMap c (fun _=>r) θ (σ t)-c (σ t))⁻¹‖ * ‖f (torusMap c (fun _=>r) θ)‖))
        = ((2*Real.pi)^n)⁻¹ *
          (‖∑ σ∈q8 n k,∏ t:Fin k,y (σ t)*(torusMap c (fun _=>r) θ (σ t)-c (σ t))⁻¹‖ *
          ‖f (torusMap c (fun _=>r) θ)‖):=by
          rw[← mul_assoc (r^n),← mul_assoc (r^n),he,one_mul]
      _ ≤ ((2*Real.pi)^n)⁻¹ * ((((k+1:ℝ)^n)*(1/2:ℝ)^k)*M'):=by
          gcongr
      _=((2*Real.pi)^n)⁻¹ * (M'*(((k+1:ℝ)^n)*(1/2:ℝ)^k)):=by ring
   calc ∫ θ in Ibox,‖g k θ‖
       ≤ ∫ _θ in Ibox,((2*Real.pi)^n)⁻¹ * (M'*(((k+1:ℝ)^n)*(1/2:ℝ)^k)):=by
         refine setIntegral_mono_on (hm k).norm
           (integrableOn_const (measure_Icc_lt_top.ne)) measurableSet_Icc hK
     _=volume.real Ibox*(((2*Real.pi)^n)⁻¹ * (M'*(((k+1:ℝ)^n)*(1/2:ℝ)^k))):=by
         rw[setIntegral_const,smul_eq_mul]
     _=M'*(((k+1:ℝ)^n)*(1/2:ℝ)^k):=by
         rw[hd,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero n (by positivity)),one_mul]
  exact Summable.of_nonneg_of_le
   (fun k=>setIntegral_nonneg measurableSet_Icc fun _ _=>norm_nonneg _) hB
   ((zv n (by norm_num) (by norm_num)).mul_left M')
 have hg:=MeasureTheory.hasSum_integral_of_summable_integral_norm hm hn
 have heq_target : ∫ θ in Ibox,∑' k,g k θ =
   ((2*Real.pi*I)^n)⁻¹ *
    torusIntegral (fun z=>(∏ i:Fin n,(z i-(c+y) i)⁻¹)*f z) c (fun _=>r):=by
  unfold torusIntegral;rw[← integral_const_mul];refine xSi measurableSet_Icc fun θ hθ => ?_
  rw[(h8 θ hθ).tsum_eq];simp only[smul_eq_mul]
 rwa[heq_target] at hg
theorem z1 {n:ℕ} {H:(Fin n->ℂ)->ℂ->ℂ}
  {U:Set (Fin n->ℂ)} {V:Set ℂ} {c₀:ℂ} {R:ℝ}
  (hU:IsOpen U) (hV:IsOpen V) (hR:0 < R) (hS:sphere c₀ R⊆V)
  (hH:XAo ℂ (fun p:(Fin n->ℂ) × ℂ=>H p.1 p.2) (U ×ˢ V)) :
  XAo ℂ (fun z => ∮ ζ in C(c₀,R),H z ζ) U:=by
 refine zc (fun z₀ hz₀ => ?_) hU;obtain ⟨δ,hg,h8⟩:=xOi.mp hU z₀ hz₀
 set r:ℝ:=δ/2 with hr_def
 have hr:0 < r:=half_pos hg;have he:closedBall z₀ r⊆U:=(closedBall_subset_ball (by linarith)).trans h8;let F:(Fin n->ℂ) × ℂ->ℂ:=fun p=>H p.1 p.2
 have hb:XCdo ℂ 1 F (U ×ˢ V) :=
  hH.contDiffOn (hU.prod hV).uniqueDiffOn
 have h0:XCo (fderiv ℂ F) (U ×ˢ V) :=
  hb.continuousOn_fderiv_of_isOpen (hU.prod hV) le_rfl
 have h7:closedBall z₀ r ×ˢ sphere c₀ R⊆U ×ˢ V:=Set.prod_mono he hS
 have h6:IsCompact (closedBall z₀ r ×ˢ sphere c₀ R) :=
  (isCompact_closedBall z₀ r).prod (isCompact_sphere c₀ R)
 obtain ⟨C,hC⟩:=h6.exists_bound_of_continuousOn (h0.mono h7);set C':ℝ:=max C 0;have hf:0 ≤ C':=xXr C 0;let inlCLM:(Fin n->ℂ) →L[ℂ] (Fin n->ℂ) × ℂ:=ContinuousLinearMap.inl ℂ (Fin n->ℂ) ℂ
 have h3:‖inlCLM‖ ≤ 1:=by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  simp[inlCLM,Prod.norm_def]
 let G:(Fin n->ℂ)->ℝ->ℂ:=fun z θ =>
  (circleMap 0 R θ*I)*H z (circleMap c₀ R θ)
 let G':(Fin n->ℂ)->ℝ->(Fin n->ℂ) →L[ℂ] ℂ:=fun z θ =>
  (circleMap 0 R θ*I)•((fderiv ℂ F (z,circleMap c₀ R θ)).comp inlCLM)
 have hd:(fun z => ∮ ζ in C(c₀,R),H z ζ) =
   fun z => ∫ θ in Ioc 0 (2*Real.pi),G z θ:=by
  ext z;rw[circleIntegral,intervalIntegral.integral_of_le Real.two_pi_pos.le];refine xSi measurableSet_Ioc fun θ _ => ?_
  simp[G,deriv_circleMap]
 rw[hd]
 have h4:HasFDerivAt (fun z => ∫ θ in Ioc 0 (2*Real.pi),G z θ)
   (∫ θ in Ioc 0 (2*Real.pi),G' z₀ θ) z₀:=by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
   (s:=ball z₀ r) (bound:=fun _=>R*C')
   (ball_mem_nhds z₀ hr) ?_ ?_ ?_ ?_ ?_ ?_
  {filter_upwards [ball_mem_nhds z₀ hr] with z hz
   have h2:XCo (G z) (Icc 0 (2*Real.pi)):=by
    refine XCo.mul (by fun_prop) ?_
    have q19:MapsTo (fun θ=>(z,circleMap c₀ R θ)) (Icc 0 (2*Real.pi)) (U ×ˢ V):=by
     intro θ _;refine ⟨he (xBc hz),hS ?_⟩;simp[circleMap,xA0 hR]
    exact hH.continuousOn.comp (continuousOn_const.prodMk (by fun_prop)) q19
   exact (h2.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc}
  {have h2:XCo (G z₀) (Icc 0 (2*Real.pi)):=by
    refine XCo.mul (by fun_prop) ?_
    have q19:MapsTo (fun θ=>(z₀,circleMap c₀ R θ)) (Icc 0 (2*Real.pi)) (U ×ˢ V):=by
     intro θ _;refine ⟨hz₀,hS ?_⟩;simp[circleMap,xA0 hR]
    exact hH.continuousOn.comp (continuousOn_const.prodMk (by fun_prop)) q19
   exact (h2.integrableOn_Icc).mono_set Ioc_subset_Icc_self}
  {have h2:XCo (G' z₀) (Icc 0 (2*Real.pi)):=by
    refine XCo.smul
     (show XCo (fun θ:ℝ=>circleMap 0 R θ*I) (Icc 0 (2*Real.pi)) by
      fun_prop) ?_
    have q19:MapsTo (fun θ=>(z₀,circleMap c₀ R θ)) (Icc 0 (2*Real.pi)) (U ×ˢ V):=by
     intro θ _;refine ⟨hz₀,hS ?_⟩;simp[circleMap,xA0 hR]
    have h1:=h0.comp (continuousOn_const.prodMk (by fun_prop)) q19;exact ((ContinuousLinearMap.compL ℂ (Fin n->ℂ) ((Fin n->ℂ) × ℂ) ℂ).flip inlCLM).continuous.comp_continuousOn h1
   exact (h2.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc}
  {refine ae_of_all _ fun θ z hz => ?_
   dsimp[G'];rw[norm_smul,norm_mul,Complex.norm_I,mul_one,norm_circleMap_zero,xA0 hR]
   have h9:(z,circleMap c₀ R θ)∈closedBall z₀ r ×ˢ sphere c₀ R :=
    ⟨xBc hz,by simp[circleMap,xA0 hR]⟩
   have h1:‖(fderiv ℂ F (z,circleMap c₀ R θ)).comp inlCLM‖ ≤ C' :=
    ((fderiv ℂ F (z,circleMap c₀ R θ)).opNorm_comp_le inlCLM).trans <|
     (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)).trans <| by
      rw[mul_one];exact (hC _ h9).trans (xXl C 0)
   exact mul_le_mul_of_nonneg_left h1 hR.le}
  {exact integrableOn_const measure_Ioc_lt_top.ne}
  {refine ae_of_all _ fun θ z hz => ?_
   have h9:(z,circleMap c₀ R θ)∈U ×ˢ V :=
    ⟨he (xBc hz),hS (by simp[circleMap,xA0 hR])⟩
   have h5:HasFDerivAt F (fderiv ℂ F (z,circleMap c₀ R θ)) (z,circleMap c₀ R θ) :=
    (hH _ h9).differentiableAt.hasFDerivAt
   have ha:HasFDerivAt (fun w:Fin n->ℂ=>(w,circleMap c₀ R θ)) inlCLM z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const _ z)
   have hc:=h5.comp z ha;exact hc.const_mul (circleMap 0 R θ*I)}
 exact h4.differentiableAt.differentiableWithinAt
noncomputable def qR {n:ℕ} (i:Fin n) (F:(Fin n->ℂ)->ℂ) (z:Fin n->ℂ):ℂ :=
 fderiv ℂ F z (xPi i 1)
lemma zw {n:ℕ} {F:(Fin n->ℂ)->ℂ} {z:Fin n->ℂ} (i:Fin n)
  (hF:DifferentiableAt ℂ F z) :
  qR i F z=deriv (fun w:ℂ=>F (xUp z i w)) (z i):=by
 classical
 have h1:HasDerivAt (fun w:ℂ=>xUp z i w) (xPi i 1) (z i):=by
  rw[hasDerivAt_pi];intro j
  by_cases hj:j=i
  {subst hj;simpa using hasDerivAt_id' (z j)}
  {simpa[xUn hj,xPn0 hj] using hasDerivAt_const (z i) (z j)}
 have h2:HasFDerivAt F (fderiv ℂ F z) (xUp z i (z i)):=by
  simpa[Function.update_eq_self] using hF.hasFDerivAt
 have h0:=h2.comp_hasDerivAt (z i) h1;simpa[qR,xCd] using h0.deriv.symm
lemma q0c {n:ℕ} {F:(Fin n->ℂ)->ℂ} {Ω:Set (Fin n->ℂ)}
  (i:Fin n) (hF:XAo ℂ F Ω) :
  XAo ℂ (qR i F) Ω:=by
 intro z hz;have hf:=(hF z hz).fderiv;exact (ContinuousLinearMap.apply ℂ ℂ (xPi i (1:ℂ))).analyticAt _ |>.comp hf
lemma qW {n:ℕ} {F:(Fin n->ℂ)->ℂ} {R:ℝ}
  (hR:0 < R) (hF:XAo ℂ F (ball 0 R)) (i:Fin n)
  (hG:∀ z∈ball 0 R,z i=0->F z=0) :
  ∃ G:(Fin n->ℂ)->ℂ,XAo ℂ G (ball 0 R) ∧
   (∀ z∈ball 0 R,F z=z i*G z) ∧
   (Q5 F (ball 0 R)->Q5 G (ball 0 R)):=by
 classical
 let G:(Fin n->ℂ)->ℂ:=fun z =>
  if z i=0 then qR i F z else F z/z i
 have hZ:∀ z∈ball 0 R,F z=z i*G z:=by
  intro z hz;dsimp[G]
  split_ifs with hzi
  {rw[hzi,zero_mul];exact hG z hz hzi}
  {exact (mul_div_cancel₀ _ hzi).symm}
 have hl:XAo ℂ G (ball 0 R):=by
  intro hD hU
  have hV:‖hD‖ < R:=by simpa[xMb,xDn] using hU
  set h6:ℝ:=(‖hD‖ + R)/2 with hr₁_def
  have h7:‖hD‖ < h6:=by linarith
  have h4:h6 < R:=by linarith
  have hP:0 < h6:=lt_of_le_of_lt (norm_nonneg _) h7
  set hb:ℝ:=(h6+R)/2 with hr₂_def
  have h9:h6 < hb:=by linarith
  have h8:hb < R:=by linarith
  let H:(Fin n->ℂ)->ℂ->ℂ:=fun z ζ =>
   (2*Real.pi*I)⁻¹ * (F (xUp z i ζ)/(ζ*(ζ-z i)))
  have hM:XAo ℂ (fun p:(Fin n->ℂ) × ℂ=>H p.1 p.2)
    (ball 0 h6 ×ˢ (ball 0 R \ closedBall 0 h6)):=by
   intro p hp
   rcases hp with ⟨hp1,hp2_in,hp2_out⟩
   have hk:‖p.1‖ < h6:=by simpa[xMb,xDn] using hp1
   have hK:‖p.2‖ < R:=by simpa[xMb,xDn] using hp2_in
   have hN:h6 < ‖p.2‖ := by simpa[xMc,xDn] using hp2_out
   have ha:xUp p.1 i p.2∈ball 0 R:=by
    rw[mB0 hR];intro j
    by_cases hj:j=i
    {subst hj;simpa using hK}
    {rw[xUn hj];exact ((norm_le_pi_norm p.1 j).trans_lt hk).trans h4}
   let updCLM:((Fin n->ℂ) × ℂ) →L[ℂ] (Fin n->ℂ) :=
    ContinuousLinearMap.pi fun j =>
     if j=i then ContinuousLinearMap.snd ℂ (Fin n->ℂ) ℂ
     else (xCp (R:=ℂ) (φ:=fun _:Fin n=>ℂ) j).comp
      (ContinuousLinearMap.fst ℂ (Fin n->ℂ) ℂ)
   have hf:(fun q:(Fin n->ℂ) × ℂ=>xUp q.1 i q.2)=updCLM:=by
    ext q j
    by_cases hj:j=i
    {subst hj;simp[updCLM]}
    {simp[updCLM,hj]}
   have hJ:XAa ℂ (fun q:(Fin n->ℂ) × ℂ=>F (xUp q.1 i q.2)) p:=by
    change XAa ℂ (F∘fun q:(Fin n->ℂ) × ℂ=>xUp q.1 i q.2) p;rw[hf];exact (hF (updCLM p) (by rwa[← hf])).comp (updCLM.analyticAt p)
   have hy:p.2*(p.2-p.1 i)≠0:=by
    refine mul_ne_zero ?_ ?_
    {intro h0;rw[h0,norm_zero] at hN;linarith}
    {intro h0;have j0:p.2=p.1 i:=sub_eq_zero.mp h0;have j4:=(norm_le_pi_norm p.1 i).trans_lt hk;rw[← j0] at j4;linarith}
   let projI:((Fin n->ℂ) × ℂ) →L[ℂ] ℂ :=
    (xCp (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i).comp
     (ContinuousLinearMap.fst ℂ (Fin n->ℂ) ℂ)
   have hn:XAa ℂ (fun q:(Fin n->ℂ) × ℂ=>q.2*(q.2-q.1 i)) p :=
    analyticAt_snd.mul (analyticAt_snd.sub (projI.analyticAt p))
   exact xAc.mul (hJ.div hn hy)
  have hS:sphere (0:ℂ) hb⊆ball 0 R \ closedBall 0 h6:=by
   intro ζ hW
   have ho:‖ζ‖ = hb:=by simpa[mem_sphere,xDn] using hW
   refine ⟨?_,?_⟩
   {simpa[xMb,xDn,ho] using h8}
   {simpa[xMc,xDn,ho] using h9}
  have hi:XAo ℂ (fun z => ∮ ζ in C(0,hb),H z ζ) (ball 0 h6) :=
   z1 xOb (xOb.sdiff isClosed_closedBall)
    (by linarith) hS hM
  have heq_on:Set.EqOn G (fun z => ∮ ζ in C(0,hb),H z ζ) (ball 0 h6):=by
   intro z hz
   have he:‖z‖ < h6:=by simpa[xMb,xDn] using hz
   have hm:z i∈ball (0:ℂ) hb:=by
    rw[xMb,xDn,xS0];exact ((norm_le_pi_norm z i).trans_lt he).trans h9
   let φ:ℂ->ℂ:=fun w=>F (xUp z i w)
   have hv:DifferentiableOn ℂ φ (ball 0 R):=by
    intro w hw
    have hu:xUp z i w∈ball 0 R:=by
     rw[mB0 hR];intro j
     by_cases hj:j=i
     {subst hj;simpa[xMb,xDn] using hw}
     {rw[xUn hj];exact ((norm_le_pi_norm z j).trans_lt he).trans h4}
    have hh:DifferentiableAt ℂ (fun u:ℂ=>xUp z i u) w:=by
     rw[differentiableAt_pi];intro j
     by_cases hj:j=i
     {subst hj;simp}
     {simp[xUn hj,differentiableAt_const]}
    exact ((hF _ hu).differentiableAt.comp w hh).differentiableWithinAt
   have hQ:φ 0=0:=by
    refine hG (xUp z i 0) ?_ (by simp);rw[mB0 hR];intro j
    by_cases hj:j=i
    {subst hj;simpa using hR}
    {rw[xUn hj];exact ((norm_le_pi_norm z j).trans_lt he).trans h4}
   have h5:DifferentiableOn ℂ (dslope φ 0) (ball 0 R) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds 0 hR)).mpr hv
   have hB:=Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (s := ∅) countable_empty hm
    (h5.continuousOn.mono (closedBall_subset_ball h8))
    (fun w hw=>(h5.differentiableAt (xOb.mem_nhds (xBb h8.le hw.1))))
   have j5:G z=dslope φ 0 (z i):=by
    dsimp[G]
    split_ifs with hzi
    {rw[hzi,dslope_same];have hu:z∈ball 0 R:=xBb h4.le hz;have j3:=zw i (hF z hu).differentiableAt;rwa[hzi] at j3}
    {rw[dslope_of_ne _ hzi,slope_def_field,hQ,xS0,xS0];simp[φ,Function.update_eq_self]}
   rw[j5]
   have hA:(2*Real.pi*I:ℂ)≠0:=by
    simp[Real.pi_ne_zero,I_ne_zero]
   have hs:dslope φ 0 (z i) =
     (2*Real.pi*I)⁻¹ * ∮ ζ in C(0,hb),(ζ-z i)⁻¹ * dslope φ 0 ζ:=by
    have:=congrArg ((2*Real.pi*I:ℂ)⁻¹ * ·) hB;simpa[smul_eq_mul,← mul_assoc,inv_mul_cancel₀ hA] using this.symm
   rw[hs,← circleIntegral.integral_const_mul];refine circleIntegral.integral_congr (by linarith) fun ζ hW => ?_
   have hq:ζ≠0:=by
    intro h0;rw[mem_sphere,xDn,h0,xS0,norm_zero] at hW;linarith
   have hd:ζ-z i≠0:=by
    intro h0;have j0:ζ=z i:=sub_eq_zero.mp h0;rw[mem_sphere,xDn,xS0,j0] at hW;have j6:=((norm_le_pi_norm z i).trans_lt he).trans h9;linarith
   rw[dslope_of_ne _ hq,slope_def_field,hQ,xS0,xS0];dsimp[H,φ];field_simp[hq,hd]
  exact (hi hD (by simpa[xMb,xDn] using h7)).congr
   (Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball 0 h6,xOb.mem_nhds
    (by simpa[xMb,xDn] using h7),heq_on.symm⟩)
 refine ⟨G,hl,hZ,fun hreal x hx => ?_⟩
 by_cases hY:x i=0
 {have hE:‖x‖ < R:=by simpa[xMb,xDn] using hx
  have hC:ContinuousAt (fun t:ℝ=>(G (q0 (xUp x i t))).im) 0:=by
   have hu:q0 x∈ball 0 R:=by
    rw[xMb,xDn,xS0,qx];exact hE
   have h1:ContinuousAt G (q0 x):=(hl _ hu).continuousAt
   have j1:Continuous (fun t:ℝ=>xUp x i t):=by
    refine continuous_pi fun j => ?_
    by_cases hj:j=i
    {subst hj;simp[continuous_id']}
    {simp[xUn hj,xCc]}
   have hH:xUp x i 0=x:=by
    ext j;by_cases hj:j=i
    {subst hj;simp[hY]}
    {simp[xUn hj]}
   have h2:ContinuousAt (fun t:ℝ=>q0 (xUp x i t)) 0 :=
    (qM.comp j1).continuousAt
   have h3:ContinuousAt (fun t:ℝ=>G (q0 (xUp x i t))) 0 :=
    ContinuousAt.comp (f:=fun t:ℝ=>q0 (xUp x i t)) (g:=G)
     (by simpa[hH] using h1) h2
   exact Complex.continuous_im.continuousAt.comp h3
  have j2:∀ᶠ t:ℝ in 𝓝[≠] 0,(G (q0 (xUp x i t))).im=0:=by
   have hg:Ioo (-R) R ∈ 𝓝 (0:ℝ):=Ioo_mem_nhds (by linarith) hR
   filter_upwards [nhdsWithin_le_nhds hg,self_mem_nhdsWithin] with t ht hne
   have ha:xUp x i t∈ball 0 R:=by
    rw[mB0 hR];intro j
    by_cases hj:j=i
    {subst hj;simp only[xUs,xRa];exact abs_lt.mpr ht}
    {rw[xUn hj];exact (norm_le_pi_norm x j).trans_lt hE}
   have hX:(q0 (xUp x i t)) i≠0:=by
    simpa[q0] using hne
   dsimp[G];rw[if_neg hX];have hO:=hreal _ ha
   have hc:F (q0 (xUp x i t))=((F (q0 (xUp x i t))).re:ℂ) :=
    Complex.ext rfl (by simp[hO])
   rw[hc,q0b,xUs,← ofReal_div];exact ofReal_im _
  have hL:Tendsto (fun t:ℝ=>(G (q0 (xUp x i t))).im) (𝓝[≠] 0)
    (𝓝 (G (q0 x)).im):=by
   have hH:xUp x i 0=x:=by
    ext j;by_cases hj:j=i
    {subst hj;simp[hY]}
    {simp[xUn hj]}
   simpa[hH] using hC.tendsto.mono_left nhdsWithin_le_nhds
  have hI:Tendsto (fun t:ℝ=>(G (q0 (xUp x i t))).im) (𝓝[≠] 0) (𝓝 0) :=
   tendsto_const_nhds.congr' (j2.mono fun _ ht=>ht.symm)
  exact tendsto_nhds_unique hL hI}
 {have hT:q0 x i≠0:=by simpa[q0] using hY
  dsimp[G];rw[if_neg hT];have hO:=hreal x hx;have hc:F (q0 x)=((F (q0 x)).re:ℂ):=Complex.ext rfl (by simp[hO]);rw[hc,q0b,← ofReal_div];exact ofReal_im _}
lemma qD {n:ℕ} {F:(Fin n->ℂ)->ℂ} {c:Fin n->ℝ} {R r:ℝ}
  (hR:0 < R) (hr:0 < r) (hn:r ≤ R)
  (hF:XAo ℂ F (ball (q0 c) R))
  (he:∀ x∈ball c r,F (q0 x)=0) :
  ∀ z∈ball (q0 c) R,F z=0:=by
 have hb:∀ {m:ℕ} {G:(Fin m->ℂ)->ℂ} {c₀:Fin m->ℝ} {ρ:ℝ},
   0 < ρ->XAo ℂ G (ball (q0 c₀) ρ) →
   (∀ x∈ball c₀ ρ,G (q0 x)=0) →
   ∀ z∈ball (q0 c₀) ρ,G z=0:=by
  intro m
  induction m with
  | zero =>
   intro G c₀ ρ h3 _ h0 z _;have hz:z=q0 c₀:=Subsingleton.elim _ _;rw[hz];exact h0 c₀ (xBs h3)
  | succ m ih =>
   intro G c₀ ρ h3 hG h0 z hz
   have hk:z 0∈ball (c₀ 0:ℂ) ρ:=by
    rw[xMb,xDn] at hz ⊢;exact (norm_le_pi_norm (z-q0 c₀) 0).trans_lt hz
   have h1:∀ x'∈ball (c₀∘xSu) ρ,G (xCn (z 0) (q0 x'))=0:=by
    intro x' hu;let φ:ℂ->ℂ:=fun w=>G (xCn w (q0 x'))
    have ha:XAo ℂ φ (ball (c₀ 0:ℂ) ρ):=by
     intro w hw
     have hc:xCn w (q0 x')∈ball (q0 c₀) ρ:=by
      rw[xMb,xDn,xPlt h3];intro i;refine xCs ?_ ?_ i
      {simpa[xMb,xDn,q0] using hw}
      {intro j;rw[xMb,xDn,xPlt h3] at hu;have hj:=hu j;simp only[xPb,xRa,xCk,q0] at hj ⊢;rw[← ofReal_sub,Complex.norm_real,xRa];exact hj}
     have ho:XAa ℂ (fun u:ℂ=>(xCn u (q0 x'):Fin (m+1)->ℂ)) w :=
      (qO (q0 x')).differentiableOn.analyticOnNhd
       isOpen_univ w trivial
     exact XAa.comp (g:=G) (f:=fun u:ℂ=>(xCn u (q0 x'):Fin (m+1)->ℂ))
      (hG _ hc) ho
    have hg:∃ᶠ w in 𝓝[≠] (c₀ 0:ℂ),φ w=0:=by
     rw[Filter.frequently_iff];intro U hU;rw[mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU;obtain ⟨V,hV,hp⟩:=hU;obtain ⟨ε,hl,hf⟩:=Metric.mem_nhds_iff.mp hV;set t:ℝ:=min (ε/2) (ρ/2);have h8:0 < t:=lt_min (half_pos hl) (half_pos h3);have h6:t < ε:=lt_of_le_of_lt (xMl _ _) (half_lt_self hl);have h7:t < ρ:=lt_of_le_of_lt (xMr0 _ _) (half_lt_self h3);refine ⟨((c₀ 0+t:ℝ):ℂ),hp ⟨hf ?_,?_⟩,?_⟩
     {rw[xMb,xDn]
      have:(((c₀ 0+t:ℝ):ℂ)-(c₀ 0:ℂ))=(t:ℂ):=by push_cast;ring
      rw[this,Complex.norm_of_nonneg h8.le];exact h6}
     {intro hh;have:c₀ 0+t=c₀ 0:=Complex.ofReal_injective hh;linarith}
     {have h4:xCn (c₀ 0+t) x'∈ball c₀ ρ:=by
       rw[xMb,xDn,xPlt h3];intro i;refine xCs ?_ ?_ i
       {simpa[xA0 h8] using h7}
       {intro j;rw[xMb,xDn,xPlt h3] at hu;simpa using hu j}
      have h5:xCn ((c₀ 0+t:ℝ):ℂ) (q0 x') =
        q0 (xCn (c₀ 0+t) x'):=by
       ext i;refine xCs ?_ ?_ i <;> simp[q0]
      dsimp[φ];rw[h5];exact h0 _ h4}
    have h9:=ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
     (convex_ball _ _).isPreconnected (xBs h3) hg
    exact h9 hk
   have hs:XAo ℂ (fun y:Fin m->ℂ=>G (xCn (z 0) y))
     (ball (q0 (c₀∘xSu)) ρ):=by
    intro y hy
    have hc:xCn (z 0) y∈ball (q0 c₀) ρ:=by
     rw[xMb,xDn,xPlt h3];intro i;refine xCs ?_ ?_ i
     {simpa[xMb,xDn,q0] using hk}
     {intro j;rw[xMb,xDn,xPlt h3] at hy;simpa[q0] using hy j}
    have hq:XAa ℂ (fun y:Fin m->ℂ=>(xCn (z 0) y:Fin (m+1)->ℂ)) y:=by
     let L:(Fin m->ℂ) →L[ℂ] (Fin (m+1)->ℂ) :=
      ContinuousLinearMap.pi fun i =>
       xCs (0:(Fin m->ℂ) →L[ℂ] ℂ)
        (fun j=>xCp (R:=ℂ) (φ:=fun _:Fin m=>ℂ) j) i
     have hh:(fun y:Fin m->ℂ=>(xCn (z 0) y:Fin (m+1)->ℂ)) =
       fun y=>L y+(xCn (z 0) (0:Fin m->ℂ):Fin (m+1)->ℂ):=by
      ext y i;refine xCs ?_ ?_ i <;> simp[L]
     rw[hh];exact (L.analyticAt y).add xAc
    exact XAa.comp (g:=G) (f:=fun y:Fin m->ℂ=>(xCn (z 0) y:Fin (m+1)->ℂ))
     (hG _ hc) hq
   have ht:(z∘xSu)∈ball (q0 (c₀∘xSu)) ρ:=by
    rw[xMb,xDn,xPlt h3];intro j;rw[xMb,xDn,xPlt h3] at hz;simpa[q0] using hz j.succ
   have hi:=ih h3 hs h1 (z∘xSu) ht
   have hd:xCn (z 0) (z∘xSu)=z:=by
    ext i;refine xCs ?_ ?_ i <;> simp
   rwa[hd] at hi
 have h2:∀ z∈ball (q0 c) r,F z=0 :=
  hb hr (hF.mono (xBb hn)) he
 have hm:F =ᶠ[𝓝 (q0 c)] 0 :=
  Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (q0 c) r,ball_mem_nhds _ hr,h2⟩
 exact fun z hz=>hF.eqOn_zero_of_preconnected_of_eventuallyEq_zero
  (convex_ball _ _).isPreconnected (xBs hR) hm hz
noncomputable def q14 {n:ℕ} (γ:Fin n->ℕ) (z:Fin n->ℂ):ℂ :=
 ∏ i:Fin n,z i^γ i
lemma ze {n:ℕ} (γ:Fin n->ℕ) (U:Set (Fin n->ℂ)) :
  XAo ℂ (q14 γ) U:=by
 intro z _;unfold q14;refine xAp (xUv:Finset (Fin n)) fun i _ => ?_
 exact ((xCp (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i).analyticAt z).pow (γ i)
lemma q0W {n:ℕ} (γ:Fin n->ℕ) (U:Set (Fin n->ℝ)) :
  Q5 (q14 γ) U:=by
 intro x _
 have h:q14 γ (q0 x)=((∏ i:Fin n,x i^γ i:ℝ):ℂ):=by
  simp[q14,q0]
 rw[h];exact ofReal_im _
lemma q0D {n:ℕ} {h3 h4 U:(Fin n->ℂ)->ℂ} {R:ℝ} {γ:Fin n->ℕ}
  (hR:0 < R)
  (ha:XAo ℂ h3 (ball 0 R)) (hb:XAo ℂ h4 (ball 0 R))
  (hU:XAo ℂ U (ball 0 R))
  (hX:∀ z∈ball 0 R,U z≠0)
  (hk:∀ z∈ball 0 R,h3 z*h4 z=q14 γ z*U z)
  (h6:Q5 h3 (ball 0 R)) (h9:Q5 h4 (ball 0 R)) :
  ∃ (h5 h8:Fin n->ℕ) (he hg:(Fin n->ℂ)->ℂ),
   h5+h8=γ ∧
   XAo ℂ he (ball 0 R)/\XAo ℂ hg (ball 0 R) ∧
   (∀ z∈ball 0 R,he z≠0)/\(∀ z∈ball 0 R,hg z≠0) ∧
   (∀ z∈ball 0 R,h3 z=q14 h5 z*he z) ∧
   (∀ z∈ball 0 R,h4 z=q14 h8 z*hg z) ∧
   Q5 he (ball 0 R)/\Q5 hg (ball 0 R):=by
 suffices h:∀ d:ℕ,∀ {h3 h4:(Fin n->ℂ)->ℂ} {γ:Fin n->ℕ},
   ∑ i,γ i=d →
   XAo ℂ h3 (ball 0 R)->XAo ℂ h4 (ball 0 R) →
   (∀ z∈ball 0 R,h3 z*h4 z=q14 γ z*U z) →
   Q5 h3 (ball 0 R)->Q5 h4 (ball 0 R) →
   ∃ (h5 h8:Fin n->ℕ) (he hg:(Fin n->ℂ)->ℂ),
    h5+h8=γ ∧
    XAo ℂ he (ball 0 R)/\XAo ℂ hg (ball 0 R) ∧
    (∀ z∈ball 0 R,he z≠0)/\(∀ z∈ball 0 R,hg z≠0) ∧
    (∀ z∈ball 0 R,h3 z=q14 h5 z*he z) ∧
    (∀ z∈ball 0 R,h4 z=q14 h8 z*hg z) ∧
    Q5 he (ball 0 R)/\Q5 hg (ball 0 R) from
  h (∑ i,γ i) rfl ha hb hk h6 h9
 intro d
 induction d with
 | zero =>
  intro h3 h4 γ hd ha hb hk h6 h9
  have j2:γ=0:=by
   ext i;have:=Finset.sum_eq_zero_iff.mp hd i (xFu i);exact this
  subst j2;refine ⟨0,0,h3,h4,by simp,ha,hb,?_,?_,?_,?_,h6,h9⟩
  {intro z hz h0;have:=hk z hz;rw[h0,zero_mul] at this;simp only[q14,Pi.zero_apply,pow_zero,Finset.prod_const_one,one_mul] at this;exact hX z hz this.symm}
  {intro z hz h0;have:=hk z hz;rw[h0,mul_zero] at this;simp only[q14,Pi.zero_apply,pow_zero,Finset.prod_const_one,one_mul] at this;exact hX z hz this.symm}
  {intro z _;simp[q14]}
  {intro z _;simp[q14]}
 | succ d ih =>
  intro h3 h4 γ hd ha hb hk h6 h9
  classical
  have j3:∃ i:Fin n,0 < γ i:=by
   by_contra hall;push Not at hall;have h0 : ∑ i:Fin n,γ i=0:=xSz fun i _=>Nat.eq_zero_of_le_zero (hall i)
   omega
  obtain ⟨i,hi⟩:=j3
  have hW:(∀ z∈ball 0 R,z i=0->h3 z=0)\/(∀ z∈ball 0 R,z i=0->h4 z=0):=by
   by_contra hboth;push Not at hboth;obtain ⟨⟨z₁,hz₁,hz₁i,hF₁ne⟩,⟨z₂,hz₂,hz₂i,hF₂ne⟩⟩:=hboth;let upd0:(Fin n->ℂ)->(Fin n->ℂ):=fun z=>xUp z i 0
   have hf:∀ z∈ball 0 R,upd0 z∈ball 0 R:=by
    intro z hz;rw[mB0 hR] at hz ⊢;intro j
    by_cases hj:j=i
    {subst hj;simpa[upd0] using hR}
    {simpa[upd0,xUn hj] using hz j}
   let upd0CLM:(Fin n->ℂ) →L[ℂ] (Fin n->ℂ) :=
    ContinuousLinearMap.pi fun j =>
     if j=i then (0:(Fin n->ℂ) →L[ℂ] ℂ)
     else xCp (R:=ℂ) (φ:=fun _:Fin n=>ℂ) j
   have hN:upd0=upd0CLM:=by
    ext z j;by_cases hj:j=i
    {subst hj;simp[upd0,upd0CLM]}
    {simp[upd0,upd0CLM,hj]}
   have hs:XAo ℂ upd0 (ball 0 R):=by
    rw[hN];exact fun z _=>upd0CLM.analyticAt z
   have hZ:XAo ℂ (h3∘upd0) (ball 0 R) :=
    fun z hz=>(ha _ (hf z hz)).comp (hs z hz)
   have j0:XAo ℂ (h4∘upd0) (ball 0 R) :=
    fun z hz=>(hb _ (hf z hz)).comp (hs z hz)
   have hS:(h3∘upd0) z₁≠0:=by
    have:upd0 z₁=z₁:=by
     ext j;by_cases hj:j=i
     {subst hj;simp[upd0,hz₁i]}
     {simp[upd0,xUn hj]}
    simpa[this] using hF₁ne
   have hA:∀ᶠ z in 𝓝 z₁,(h3∘upd0) z≠0 :=
    (hZ z₁ hz₁).continuousAt.eventually_ne hS
   have hp:(h4∘upd0) =ᶠ[𝓝 z₁] 0:=by
    filter_upwards [xOb.mem_nhds hz₁,hA] with z hz hne
    have hY:(h3∘upd0) z*(h4∘upd0) z=0:=by
     change h3 (upd0 z)*h4 (upd0 z)=0;rw[hk (upd0 z) (hf z hz)]
     have j1:q14 γ (upd0 z)=0:=by
      unfold q14;exact Finset.prod_eq_zero (xFu i) (by simp[upd0,zero_pow hi.ne'])
     rw[j1,zero_mul]
    exact (mul_eq_zero.mp hY).resolve_left hne
   have hF:(h4∘upd0) z₂=0 :=
    j0.eqOn_zero_of_preconnected_of_eventuallyEq_zero
     (convex_ball 0 R).isPreconnected hz₁ hp hz₂
   have hI:upd0 z₂=z₂:=by
    ext j;by_cases hj:j=i
    {subst hj;simp[upd0,hz₂i]}
    {simp[upd0,xUn hj]}
   exact hF₂ne (by simpa[hI] using hF)
  let j6:Fin n->ℕ:=xUp γ i (γ i-1)
  have hw : ∑ j,j6 j=d:=by
   have h1 : ∑ j,j6 j+1 = ∑ j,γ j:=by
    rw[← xAe xUv j6 (xFu i),← xAe xUv γ (xFu i)]
    have hc : ∑ j∈xUv.erase i,j6 j = ∑ j∈xUv.erase i,γ j :=
     xSc rfl fun j hj=>xUn (xNe hj) _ _
    rw[hc];have hK:j6 i=γ i-1:=xUs i (γ i-1) γ;rw[hK];omega
   omega
  have hJ:∀ z:Fin n->ℂ,q14 γ z=z i*q14 j6 z:=by
   intro z;unfold q14;rw[← xMp xUv _ (xFu i),← xMp xUv _ (xFu i)]
   have hc : ∏ j∈xUv.erase i,z j^j6 j = ∏ j∈xUv.erase i,z j^γ j :=
    xPc rfl fun j hj=>by
     dsimp[j6];rw[xUn (xNe hj)]
   have hK:j6 i=γ i-1:=xUs i (γ i-1) γ;rw[hc,hK,← mul_assoc,← pow_succ',Nat.sub_add_cancel hi]
  have hH:j6+xPi i 1=γ:=by
   ext j;by_cases hj:j=i
   {subst hj;simp[j6];omega}
   {simp[j6,xUn hj,xPn0 hj]}
  rcases hW with h1 | h2
  {obtain ⟨hV,hq,hy,hB⟩:=qW hR ha i h1
   have hG:∀ z∈ball 0 R,hV z*h4 z=q14 j6 z*U z:=by
    let D:(Fin n->ℂ)->ℂ:=fun z=>hV z*h4 z-q14 j6 z*U z
    have hC:XAo ℂ D (ball 0 R) :=
     (hq.mul hb).sub ((ze j6 _).mul hU)
    let hh:Fin n->ℂ:=xPi i ((R/2:ℝ):ℂ)
    have h7:hh∈ball 0 R:=by
     rw[mB0 hR];intro j
     by_cases hj:j=i
     {subst hj;simp[hh,xA0 hR];linarith}
     {simp[hh,xPn0 hj,hR]}
    have hm:hh i≠0:=by
     simp[hh];linarith
    have hO:D =ᶠ[𝓝 hh] 0:=by
     have ho:IsOpen {z:Fin n->ℂ | z i≠0} :=
      isOpen_ne.preimage (xCa i)
     filter_upwards [xOb.mem_nhds h7,ho.mem_nhds hm] with z hz hzi
     change hV z*h4 z-q14 j6 z*U z=0;apply sub_eq_zero.mpr;apply mul_left_cancel₀ hzi
     calc z i*(hV z*h4 z)=(z i*hV z)*h4 z:=by ring
       _=h3 z*h4 z:=by rw[← hy z hz]
       _=q14 γ z*U z:=hk z hz
       _=z i*(q14 j6 z*U z):=by rw[hJ z];ring
    intro z hz;exact sub_eq_zero.mp (hC.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 R).isPreconnected h7 hO hz)
   obtain ⟨h5,h8,he,hg,hu,hT,hL,hl,hn,j4,j5,hM,hP⟩ :=
    ih hw hq hb hG (hB h6) h9
   refine ⟨h5+xPi i 1,h8,he,hg,?_,hT,hL,hl,hn,?_,j5,hM,hP⟩
   {rw[add_right_comm,hu,hH]}
   {intro z hz;rw[hy z hz,j4 z hz]
    have hv:q14 (h5+xPi i (1:ℕ)) z=q14 h5 z*z i:=by
     unfold q14;rw[← xMp xUv _ (xFu i),← xMp xUv _ (xFu i)]
     have hc : ∏ j∈xUv.erase i,z j^((h5+xPi i (1:ℕ):Fin n->ℕ) j) =
       ∏ j∈xUv.erase i,z j^h5 j :=
      xPc rfl fun j hj=>by
       simp[xPa,xPn0 (xNe hj)]
     rw[hc];simp[pow_succ];ring
    rw[hv];ring}}
  {obtain ⟨hQ,ht,hx,hE⟩:=qW hR hb i h2
   have hD:∀ z∈ball 0 R,h3 z*hQ z=q14 j6 z*U z:=by
    let D:(Fin n->ℂ)->ℂ:=fun z=>h3 z*hQ z-q14 j6 z*U z
    have hC:XAo ℂ D (ball 0 R) :=
     (ha.mul ht).sub ((ze j6 _).mul hU)
    let hh:Fin n->ℂ:=xPi i ((R/2:ℝ):ℂ)
    have h7:hh∈ball 0 R:=by
     rw[mB0 hR];intro j
     by_cases hj:j=i
     {subst hj;simp[hh,xA0 hR];linarith}
     {simp[hh,xPn0 hj,hR]}
    have hm:hh i≠0:=by
     simp[hh];linarith
    have hO:D =ᶠ[𝓝 hh] 0:=by
     have ho:IsOpen {z:Fin n->ℂ | z i≠0} :=
      isOpen_ne.preimage (xCa i)
     filter_upwards [xOb.mem_nhds h7,ho.mem_nhds hm] with z hz hzi
     change h3 z*hQ z-q14 j6 z*U z=0;apply sub_eq_zero.mpr;apply mul_left_cancel₀ hzi
     calc z i*(h3 z*hQ z)=h3 z*(z i*hQ z):=by ring
       _=h3 z*h4 z:=by rw[← hx z hz]
       _=q14 γ z*U z:=hk z hz
       _=z i*(q14 j6 z*U z):=by rw[hJ z];ring
    intro z hz;exact sub_eq_zero.mp (hC.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball 0 R).isPreconnected h7 hO hz)
   obtain ⟨h5,h8,he,hg,hu,hT,hL,hl,hn,j4,j5,hM,hP⟩ :=
    ih hw ha ht hD h6 (hE h9)
   refine ⟨h5,h8+xPi i 1,he,hg,?_,hT,hL,hl,hn,j4,?_,hM,hP⟩
   {rw[← add_assoc,hu,hH]}
   {intro z hz;rw[hx z hz,j5 z hz]
    have hv:q14 (h8+xPi i (1:ℕ)) z=q14 h8 z*z i:=by
     unfold q14;rw[← xMp xUv _ (xFu i),← xMp xUv _ (xFu i)]
     have hc : ∏ j∈xUv.erase i,z j^((h8+xPi i (1:ℕ):Fin n->ℕ) j) =
       ∏ j∈xUv.erase i,z j^h8 j :=
      xPc rfl fun j hj=>by
       simp[xPa,xPn0 (xNe hj)]
     rw[hc];simp[pow_succ];ring
    rw[hv];ring}}
end N0
open scoped Topology BigOperators ComplexConjugate
open Set Filter Metric MeasureTheory Complex
namespace N1
noncomputable def q6 (ps:ℕ->ℂ):ℕ->ℂ
 | 0=>1
 | k+1 => -(((k+1:ℂ))⁻¹) *
   ∑ j∈xRg (k+1),q6 ps (k-j)*ps (j+1)
lemma qL (ps:ℕ->ℂ):q6 ps 0=1:=by
 rw[q6]
lemma zj (ps:ℕ->ℂ) (k:ℕ) :
  ((k+1:ℂ))*q6 ps (k+1) +
   ∑ j∈xRg (k+1),q6 ps (k-j)*ps (j+1)=0:=by
 rw[q6]
 have h0:(k+1:ℂ)≠0:=by exact_mod_cast Nat.succ_ne_zero k
 field_simp[h0];ring
lemma q06 {ps a:ℕ->ℂ} (h0:a 0=1)
  (h5:∀ k:ℕ,((k+1:ℂ))*a (k+1) + ∑ j∈xRg (k+1),a (k-j)*ps (j+1)=0) :
  ∀ k:ℕ,a k=q6 ps k:=by
 intro k
 induction k using Nat.strong_induction_on with
 | h k ih =>
  cases k with
  | zero=>rw[qL];exact h0
  | succ k =>
   have h1:=h5 k;have h2:=zj ps k
   have h3 : ∑ j∈xRg (k+1),a (k-j)*ps (j+1) =
     ∑ j∈xRg (k+1),q6 ps (k-j)*ps (j+1):=by
    refine xSc rfl fun j hj => ?_
    rw[ih (k-j) (by omega)]
   have h4:((k+1:ℂ))*a (k+1)=((k+1:ℂ))*q6 ps (k+1):=by
    linear_combination h1-h2-h3
   exact mul_left_cancel₀ (by exact_mod_cast Nat.succ_ne_zero k) h4
lemma zx {ps:ℕ->ℂ} (h1:∀ j,1 ≤ j->ps j=0) :
  ∀ k:ℕ,1 ≤ k->q6 ps k=0:=by
 intro k hk
 cases k with
 | zero=>omega
 | succ k =>
  rw[q6]
  have h0 : ∑ j∈xRg (k+1),q6 ps (k-j)*ps (j+1)=0 :=
   xSz fun j _=>by rw[h1 (j+1) (by omega),mul_zero]
  rw[h0,mul_zero]
lemma q0H (M:Multiset ℂ) :
  let ps:ℕ->ℂ:=fun j=>(M.map (fun u=>u^j)).sum
  (∀ k > M.card,q6 ps k=0) ∧
  (∀ w:ℂ,(M.map (fun u=>w-u)).prod =
   ∑ k∈xRg (M.card+1),q6 ps k*w^(M.card-k)):=by
 induction M using Multiset.induction_on with
 | empty =>
  dsimp
  refine ⟨fun k hk=>zx (fun j _=>by simp) k (by omega),
   fun w=>by simp[q6]⟩
 | @cons α M ih =>
  dsimp at ih ⊢;set ps:ℕ->ℂ:=fun j=>(M.map (fun u=>u^j)).sum
  set hm:ℕ->ℂ:=fun j=>((α ::ₘ M).map (fun u=>u^j)).sum
  have hp:∀ j,hm j=α^j+ps j:=fun j=>by simp[hm,ps]
  obtain ⟨h0,h8⟩:=ih;let a:ℕ->ℂ:=q6 ps
  let b:ℕ->ℂ:=fun k =>
   match k with
   | 0=>1
   | k+1=>a (k+1)-α*a k
  have hi:b 0=1:=rfl
  have hd:∀ k:ℕ,((k+1:ℂ))*b (k+1) +
    ∑ j∈xRg (k+1),b (k-j)*hm (j+1)=0:=by
   intro k
   have hc : ∑ j∈xRg (k+1),b (k-j)*hm (j+1) =
     (∑ j∈xRg (k+1),b (k-j)*α^(j+1)) +
     (∑ j∈xRg (k+1),b (k-j)*ps (j+1)):=by
    rw[← xSa]
    refine xSc rfl fun j _=>by rw[hp,mul_add]
   rw[hc]
   have hh : ∑ j∈xRg (k+1),b (k-j)*α^(j+1) =
     α*a k:=by
    cases k with
    | zero=>simp[b,a,qL]
    | succ k =>
     rw[Finset.sum_range_succ]
     have h5:b (k+1-(k+1))*α^(k+1+1)=α^(k+2):=by
      simp[b]
     rw[h5]
     have hb : ∑ j∈xRg (k+1),b (k+1-j)*α^(j+1) =
       (∑ j∈xRg (k+1),a (k+1-j)*α^(j+1)) -
       (∑ j∈xRg (k+1),a (k-j)*α^(j+2)):=by
      rw[← Finset.sum_sub_distrib];refine xSc rfl fun j hj => ?_
      have ho:j ≤ k:=Nat.lt_succ_iff.mp (xMr.mp hj)
      have h4:k+1-j=(k-j)+1:=by omega
      rw[h4];dsimp[b];rw[pow_succ'];ring
     rw[hb];rw[Finset.sum_range_succ' (fun j=>a (k+1-j)*α^(j+1)) k];rw[Finset.sum_range_succ (fun j=>a (k-j)*α^(j+2)) k];simp only[Nat.sub_zero,zero_add,pow_one,Nat.sub_self,a,qL,one_mul]
     have h9 : ∑ m∈xRg k,q6 ps (k+1-(m+1))*α^(m+1+1) =
       ∑ m∈xRg k,q6 ps (k-m)*α^(m+2):=by
      refine xSc rfl fun m _ => ?_
      have:k+1-(m+1)=k-m:=by omega
      rw[this]
     rw[h9];ring
   have h7 : ∑ j∈xRg (k+1),b (k-j)*ps (j+1) =
     (∑ j∈xRg (k+1),a (k-j)*ps (j+1)) -
     α*(∑ j∈xRg k,a (k-1-j)*ps (j+1)):=by
    rw[Finset.sum_range_succ (fun j=>b (k-j)*ps (j+1)) k,Finset.sum_range_succ (fun j=>a (k-j)*ps (j+1)) k];simp only[Nat.sub_self,b,a,qL];rw[Finset.mul_sum]
    have he : ∑ j∈xRg k,b (k-j)*ps (j+1) =
      (∑ j∈xRg k,a (k-j)*ps (j+1)) -
      ∑ j∈xRg k,α*(a (k-1-j)*ps (j+1)):=by
     rw[← Finset.sum_sub_distrib];refine xSc rfl fun j hj => ?_
     have ho:j < k:=xMr.mp hj
     have h4:k-j=(k-1-j)+1:=by omega
     rw[h4];dsimp[b];ring
    rw[he];ring
   rw[hh,h7]
   have h1:((k+1:ℂ))*a (k+1) +
     ∑ j∈xRg (k+1),a (k-j)*ps (j+1)=0:=zj ps k
   cases k with
   | zero =>
    simp only[b,Nat.cast_zero,zero_add,one_mul,Finset.range_zero,Finset.sum_empty,mul_zero,xS0] at h1 ⊢
    linear_combination h1
   | succ k =>
    have h3:((k+1:ℂ))*a (k+1) +
      ∑ j∈xRg (k+1),a (k-j)*ps (j+1)=0:=zj ps k
    have h6 : ∑ j∈xRg (k+1),a (k+1-1-j)*ps (j+1) =
      ∑ j∈xRg (k+1),a (k-j)*ps (j+1):=by
     refine xSc rfl fun j _=>by simp
    rw[h6];dsimp[b];push_cast at h1 h3 ⊢
    linear_combination h1-α*h3
  have ha:∀ k,b k=q6 hm k:=q06 hi hd;refine ⟨?_,?_⟩
  {intro k hk;rw[← ha k];simp only[Multiset.card_cons] at hk
   cases k with
   | zero=>omega
   | succ k =>
    dsimp[b,a];rw[h0 (k+1) (by omega),h0 k (by omega)];ring}
  {intro w;simp only[Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons];rw[h8 w];set d:=M.card
   have hf:(w-α) * ∑ k∈xRg (d+1),a k*w^(d-k) =
     (∑ k∈xRg (d+1),a k*w^(d+1-k)) -
     (∑ k∈xRg (d+1),(α*a k)*w^(d-k)):=by
    rw[sub_mul,Finset.mul_sum,Finset.mul_sum];congr 1
    {refine xSc rfl fun k hk => ?_
     have hn:k ≤ d:=Nat.lt_succ_iff.mp (xMr.mp hk)
     have hb:d+1-k=(d-k)+1:=by omega
     rw[hb,pow_succ'];ring}
    {refine xSc rfl fun k _=>by ring}
   rw[hf]
   simp_rw [← ha]
   rw[Finset.sum_range_succ' (fun k=>b k*w^(d+1-k)) (d+1)];rw[Finset.sum_range_succ' (fun k=>a k*w^(d+1-k)) d];rw[Finset.sum_range_succ (fun k=>(α*a k)*w^(d-k)) d];have hl:a (d+1)=0:=h0 (d+1) (by omega);simp only[b,a,Nat.sub_zero,qL,one_mul,Nat.sub_self,pow_zero,mul_one]
   have hg : ∑ k∈xRg (d+1),
     (q6 ps (k+1)-α*q6 ps k)*w^(d+1-(k+1)) =
     (∑ k∈xRg d,q6 ps (k+1)*w^(d+1-(k+1))) -
     (∑ k∈xRg d,α*q6 ps k*w^(d-k)) -
     α*q6 ps d:=by
    rw[Finset.sum_range_succ]
    have h5:(q6 ps (d+1)-α*q6 ps d)*w^(d+1-(d+1)) =
      -(α*q6 ps d):=by
     rw[h0 (d+1) (by omega)];simp
    rw[h5]
    simp_rw [sub_mul]
    rw[Finset.sum_sub_distrib]
    have h4:∀ k∈xRg d,d+1-(k+1)=d-k:=fun k _=>by omega
    have h2 : ∑ k∈xRg d,α*q6 ps k*w^(d+1-(k+1)) =
      ∑ k∈xRg d,α*q6 ps k*w^(d-k) :=
     xSc rfl fun k hk=>by rw[h4 k hk]
    rw[h2];ring
   rw[hg];ring}
lemma q0s {f:ℂ->ℂ} {r₁ R:ℝ} (h7:0 < r₁) (hH:r₁ < R)
  (hf:XAo ℂ f (ball 0 R))
  (hS:∀ w∈sphere (0:ℂ) r₁,f w≠0) :
  ∃ (M:Multiset ℂ) (g:ℂ->ℂ),
   (∀ u∈M,u∈ball (0:ℂ) r₁) ∧
   XAo ℂ g (closedBall 0 r₁) ∧
   (∀ w∈closedBall (0:ℂ) r₁,g w≠0) ∧
   (∀ w∈closedBall (0:ℂ) r₁,f w=(M.map (fun u=>w-u)).prod*g w) ∧
   (∀ k:ℕ,(2*Real.pi*I)⁻¹ *
    ∮ w in C(0,r₁),w^k*(deriv f w/f w)=(M.map (fun u=>u^k)).sum):=by
 classical
 have hJ:IsOpen {w:ℂ | w∈ball 0 R/\f w≠0}:=by
  rw[isOpen_iff_mem_nhds];intro w ⟨hw,hfw⟩;exact Filter.inter_mem (xOb.mem_nhds hw) ((hf w hw).continuousAt.eventually_ne hfw)
 have j9:sphere (0:ℂ) r₁⊆{w:ℂ | w∈ball 0 R/\f w≠0}:=fun w hw =>
  ⟨by
   rw[mem_sphere,xDn,xS0] at hw
   rw[xMb,xDn,xS0,hw];exact hH,hS w hw⟩
 have hK:∃ h5:ℝ,r₁ < h5/\h5 < R/\∀ w∈closedBall (0:ℂ) h5,r₁ ≤ ‖w‖ -> f w≠0:=by
  have jn:∀ w∈sphere (0:ℂ) r₁,∃ ε > 0,ball w ε⊆{z:ℂ | z∈ball 0 R/\f z≠0} :=
   fun w hw=>xOi.mp hJ w (j9 hw)
  choose ε hε hεsub using jn
  obtain ⟨t,ht⟩:=(isCompact_sphere (0:ℂ) r₁).elim_finite_subcover
   (fun w:sphere (0:ℂ) r₁=>ball w.1 (ε w.1 w.2/2))
   (fun _=>xOb)
   (fun w hw=>mem_iUnion.mpr ⟨⟨w,hw⟩,xBs (half_pos (hε w hw))⟩)
  set δ:ℝ:=if hne:t.Nonempty then
    min ((R-r₁)/2) (t.inf' hne fun w=>ε w.1 w.2/2)
   else (R-r₁)/2
  have jl:0 < δ:=by
   dsimp[δ];split_ifs with hne
   {refine lt_min (half_pos (by linarith)) ((Finset.lt_inf'_iff hne).mpr fun w _=>half_pos (hε w.1 w.2))}
   {exact half_pos (by linarith)}
  have jo:δ ≤ (R-r₁)/2:=by
   dsimp[δ];split_ifs;exact xMl _ _;exact le_rfl
  refine ⟨r₁+δ,by linarith,by linarith,fun w hw hwn => ?_⟩
  have jw:‖w‖ ≤ r₁+δ:=by simpa[xMc,xDn] using hw
  have hI:w≠0:=by intro h0;rw[h0,norm_zero] at hwn;linarith
  let hC:ℂ:=((r₁/‖w‖ : ℝ):ℂ)*w
  have hX:hC∈sphere (0:ℂ) r₁:=by
   rw[mem_sphere,xDn,xS0,norm_mul,Complex.norm_of_nonneg (by positivity)];field_simp[norm_ne_zero_iff.mpr hI]
  obtain ⟨u,jy,j3⟩:=mem_iUnion₂.mp (ht hX)
  have jm:dist w hC ≤ δ:=by
   rw[xDn]
   have jf:w-hC=((1-r₁/‖w‖ : ℝ):ℂ)*w:=by
    dsimp[hC];push_cast;ring
   rw[jf,norm_mul,Complex.norm_real,xRa];have hM:0 ≤ 1-r₁/‖w‖ := sub_nonneg.mpr ((div_le_one (by positivity)).mpr hwn);rw[abs_of_nonneg hM,sub_mul,one_mul,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hI)];linarith
  have je:δ ≤ ε u.1 u.2/2:=by
   dsimp[δ];rw[dif_pos ⟨u,jy⟩];exact (xMr0 _ _).trans (Finset.inf'_le (fun v:sphere (0:ℂ) r₁=>ε v.1 v.2/2) jy)
  have hO:w∈ball u.1 (ε u.1 u.2):=by
   have jA:=dist_triangle w hC u.1;have jE:dist hC u.1 < ε u.1 u.2/2:=j3;rw[xMb];linarith
  exact (hεsub u.1 u.2 hO).2
 obtain ⟨h5,h3,hi,hN⟩:=hK;have h4:XAo ℂ f (ball 0 h5):=hf.mono (xBb hi.le);have hl:XAo ℂ f (closedBall 0 h5):=hf.mono (closedBall_subset_ball hi)
 have hy:∀ u:ball (0:ℂ) h5,xMo f u ≠ ⊤ := by
  intro ⟨u,hu⟩ htop
  have hD:analyticOrderAt f u = ⊤ := by
   rw[(h4 u hu).meromorphicOrderAt_eq] at htop;simpa using htop
  have jr:f =ᶠ[𝓝 u] 0:=analyticOrderAt_eq_top.mp hD
  have hk:=hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
   (convex_ball 0 R).isPreconnected (xBb hi.le hu) jr
  have hx:(r₁:ℂ)∈ball (0:ℂ) R:=by
   rw[xMb,xDn,xS0,Complex.norm_of_nonneg h7.le];exact hH
  have hY:(r₁:ℂ)∈sphere (0:ℂ) r₁:=by
   rw[mem_sphere,xDn,xS0,Complex.norm_of_nonneg h7.le]
  exact hS (r₁:ℂ) hY (hk hx)
 have hb:(MeromorphicOn.divisor f (ball 0 h5)).support.Finite :=
  hl.meromorphicOn.divisor_ball_support_finite
 obtain ⟨g,h6,ho,hR⟩ :=
  h4.meromorphicOn.extract_zeros_poles hy hb
 set D:=MeromorphicOn.divisor f (ball 0 h5)
 have hc:∀ u,0 ≤ D u:=by
  intro u
  by_cases hu:u∈ball (0:ℂ) h5
  {rw[h4.meromorphicOn.divisor_apply hu,(h4 u hu).meromorphicOrderAt_eq]
   cases analyticOrderAt f u with
   | top=>simp
   | coe k=>simp}
  {simp[D,hu]}
 have h2:∀ u∈D.support,u∈ball (0:ℂ) r₁:=by
  intro u hu;have h8:u∈ball (0:ℂ) h5:=D.supportWithinDomain hu
  have ju:f u=0:=by
   by_contra hne;have h0:analyticOrderAt f u=0:=(h4 u h8).analyticOrderAt_eq_zero.mpr hne
   have jB:D u=0:=by
    rw[h4.meromorphicOn.divisor_apply h8,(h4 u h8).meromorphicOrderAt_eq,h0];rfl
   exact hu jB
  by_contra hnot;rw[xMb,xDn,xS0,not_lt] at hnot;exact hN u (xBc h8) hnot ju
 let Z:Finset ℂ:=hb.toFinset;let M:Multiset ℂ:=Z.val.bind fun u=>Multiset.replicate (D u).toNat u
 have jb:∀ u∈M,u∈ball (0:ℂ) r₁:=by
  intro u hu;rw[Multiset.mem_bind] at hu;obtain ⟨v,hv,jD⟩:=hu;have j8:u=v:=Multiset.eq_of_mem_replicate jD;subst j8;exact h2 u (hb.mem_toFinset.mp hv)
 have hd:∀ w:ℂ,(M.map (fun u=>w-u)).prod = ∏ u∈Z,(w-u)^(D u).toNat:=by
  intro w;change ((Z.val.bind fun u=>Multiset.replicate (D u).toNat u).map (fun u=>w-u)).prod=_;rw[Multiset.map_bind,Multiset.prod_bind];simp only[Multiset.map_replicate,Multiset.prod_replicate];rw[Finset.prod_eq_multiset_prod]
 have j7:∀ k:ℕ,(M.map (fun u=>u^k)).sum = ∑ u∈Z,((D u).toNat:ℂ)*u^k:=by
  intro k;change ((Z.val.bind fun u=>Multiset.replicate (D u).toNat u).map (fun u=>u^k)).sum=_;rw[Multiset.map_bind,Multiset.sum_bind];simp only[Multiset.map_replicate,Multiset.sum_replicate,nsmul_eq_mul];rw[Finset.sum_eq_multiset_sum]
 have he:∀ w∈ball (0:ℂ) h5,f w=(M.map (fun u=>w-u)).prod*g w:=by
  let P:ℂ->ℂ:=fun w=>(∏ u∈Z,(w-u)^(D u).toNat)*g w
  have j4:XAo ℂ P (ball 0 h5):=fun w hw =>
   (xAp Z fun u _=>((xAi.sub xAc).pow (D u).toNat)).mul (h6 w hw)
  have hB:XAo ℂ (fun w=>f w-P w) (ball 0 h5):=h4.sub j4
  have hP:∀ w:ℂ,(∏ᶠ u,((· - u)^D u)) w = ∏ u∈Z,(w-u)^(D u).toNat:=by
   intro w;rw[Function.FactorizedRational.finprod_eq_fun hb];dsimp only
   rw[finprod_eq_prod_of_mulSupport_subset _ (s:=Z) (by
    intro u hu;rw[Finset.mem_coe,hb.mem_toFinset];intro h0
    simp[h0] at hu)]
   refine xPc rfl fun u _ => ?_
   have jx:=hc u
   lift D u to ℕ using jx with m hm
   simp[zpow_natCast]
  have hq:∀ᶠ w in codiscreteWithin (ball (0:ℂ) h5),f w-P w=0:=by
   filter_upwards [hR] with w hw
   simp only[Pi.smul_apply',smul_eq_mul] at hw;rw[hP w] at hw;exact sub_eq_zero.mpr hw
  have jj:∃ᶠ w in 𝓝[≠] (0:ℂ),f w-P w=0:=by
   rw[Filter.Eventually,mem_codiscreteWithin] at hq
   have h0:∀ᶠ w in 𝓝[≠] (0:ℂ),w ∉ ball (0:ℂ) h5 \ {x:ℂ | f x-P x=0} :=
    disjoint_principal_right.mp (hq 0 (xBs (by linarith)))
   have jk:∀ᶠ w in 𝓝[≠] (0:ℂ),w∈ball (0:ℂ) h5 :=
    nhdsWithin_le_nhds (xOb.mem_nhds (xBs (by linarith)))
   have jz:∀ᶠ w in 𝓝[≠] (0:ℂ),f w-P w=0:=by
    filter_upwards [h0,jk] with w hw0 hwm
    by_contra hne;exact hw0 ⟨hwm,hne⟩
   exact jz.frequently
  have hk:=hB.eqOn_zero_of_preconnected_of_frequently_eq_zero
   (convex_ball 0 h5).isPreconnected (xBs (by linarith)) jj
  intro w hw;rw[hd w];exact sub_eq_zero.mp (hk hw)
 refine ⟨M,g,jb,h6.mono (closedBall_subset_ball h3),fun w hw=>ho ⟨w,closedBall_subset_ball h3 hw⟩,fun w hw=>he w (closedBall_subset_ball h3 hw),?_⟩;intro k
 have hA:∀ w∈sphere (0:ℂ) r₁,
   w^k*(deriv f w/f w) =
    (∑ u∈Z,((D u).toNat:ℂ)*(w^k*(w-u)⁻¹))+w^k*(deriv g w/g w):=by
  intro w hw;have h9:w∈ball (0:ℂ) h5:=closedBall_subset_ball h3 (sphere_subset_closedBall hw);have jp:f w≠0:=hS w hw;have j1:g w≠0:=ho ⟨w,h9⟩
  have hh:∀ u∈Z,w-u≠0:=by
   intro u hu h0;have j8:w=u:=sub_eq_zero.mp h0
   have hZ:‖u‖ < r₁:=by simpa[xMb,xDn] using h2 u (hb.mem_toFinset.mp hu)
   have hg:‖w‖ = r₁:=by simpa[mem_sphere,xDn] using hw
   rw[j8] at hg;linarith
  have ji:f =ᶠ[𝓝 w] fun z=>(∏ u∈Z,(z-u)^(D u).toNat)*g z:=by
   filter_upwards [xOb.mem_nhds h9] with z hz
   rw[he z hz,hd z]
  have hE:deriv f w =
    deriv (fun z=>(∏ u∈Z,(z-u)^(D u).toNat)*g z) w:=ji.deriv_eq
  have hL:HasDerivAt (fun z:ℂ => ∏ u∈Z,(z-u)^(D u).toNat)
    (∑ u∈Z,(∏ v∈Z.erase u,(w-v)^(D v).toNat) *
     (((D u).toNat:ℂ)*(w-u)^((D u).toNat-1))) w:=by
   have hp:=HasDerivAt.finsetProd (u:=Z)
    (f:=fun u z=>(z-u)^(D u).toNat)
    (f':=fun u=>((D u).toNat:ℂ)*(w-u)^((D u).toNat-1))
    (x:=w) fun u _=>by
     have h1:=((hasDerivAt_id w).sub_const u).fun_pow (D u).toNat;simpa using h1
   simp only[smul_eq_mul] at hp
   have jC:(∏ u∈Z,fun z:ℂ=>(z-u)^(D u).toNat)=fun z => ∏ u∈Z,(z-u)^(D u).toNat:=by
    ext z;simp
   rwa[jC] at hp
  have hj:=hL.fun_mul (h6 w h9).differentiableAt.hasDerivAt;rw[hE,hj.deriv]
  have ja:f w=(∏ u∈Z,(w-u)^(D u).toNat)*g w:=by rw[he w h9,hd w]
  have jd : ∏ u∈Z,(w-u)^(D u).toNat≠0 :=
   Finset.prod_ne_zero_iff.mpr fun u hu=>pow_ne_zero _ (hh u hu)
  rw[ja]
  have hF:(∑ u∈Z,(∏ v∈Z.erase u,(w-v)^(D v).toNat)*(((D u).toNat:ℂ)*(w-u)^((D u).toNat-1))) /
    (∏ u∈Z,(w-u)^(D u).toNat) =
    ∑ u∈Z,((D u).toNat:ℂ)*(w-u)⁻¹ := by
   rw[Finset.sum_div];refine xSc rfl fun u hu => ?_
   have j2:0 < (D u).toNat:=by
    have jk:D u≠0:=hb.mem_toFinset.mp hu;have jx:=hc u;omega
   rw[← xMp Z _ hu]
   have j6 : ∏ v∈Z.erase u,(w-v)^(D v).toNat≠0 :=
    Finset.prod_ne_zero_iff.mpr fun v hv=>pow_ne_zero _ (hh v (Finset.mem_of_mem_erase hv))
   have js:(w-u)^(D u).toNat=(w-u)*(w-u)^((D u).toNat-1):=by
    rw[← pow_succ',Nat.sub_add_cancel j2]
   rw[js];have jc:w-u≠0:=hh u hu;have jt:(w-u)^((D u).toNat-1)≠0:=pow_ne_zero _ jc;field_simp[j6,jc,jt]
  have jg:((∑ u∈Z,(∏ v∈Z.erase u,(w-v)^(D v).toNat)*(((D u).toNat:ℂ)*(w-u)^((D u).toNat-1)))*g w+(∏ u∈Z,(w-u)^(D u).toNat)*deriv g w) /
    ((∏ u∈Z,(w-u)^(D u).toNat)*g w) =
    (∑ u∈Z,((D u).toNat:ℂ)*(w-u)⁻¹)+deriv g w/g w:=by
   rw[add_div,mul_div_mul_right _ _ j1,mul_div_mul_left _ _ jd,hF]
  rw[jg,mul_add,Finset.mul_sum];congr 1
  refine xSc rfl fun u _=>by ring
 rw[circleIntegral.integral_congr h7.le hA]
 have hG:CircleIntegrable (fun w => ∑ u∈Z,((D u).toNat:ℂ)*(w^k*(w-u)⁻¹)) 0 r₁:=by
  refine XCo.circleIntegrable h7.le ?_;refine continuousOn_finsetSum _ fun u hu=>continuousOn_const.mul ((continuousOn_pow k).mul ?_)
  refine XCo.inv₀ (continuousOn_id.sub continuousOn_const) fun w hw h0 => ?_
  have j8:w=u:=sub_eq_zero.mp h0
  have hZ:‖u‖ < r₁:=by simpa[xMb,xDn] using h2 u (hb.mem_toFinset.mp hu)
  have hg:‖w‖ = r₁:=by simpa[mem_sphere,xDn] using hw
  rw[j8] at hg;linarith
 have j5:CircleIntegrable (fun w=>w^k*(deriv g w/g w)) 0 r₁:=by
  refine XCo.circleIntegrable h7.le ?_
  have jq:XAo ℂ (fun w=>w^k*(deriv g w/g w)) (ball 0 h5) :=
   (analyticOnNhd_id.pow k).mul (h6.deriv.div h6 fun w hw=>ho ⟨w,hw⟩)
  exact jq.continuousOn.mono (sphere_subset_closedBall.trans (closedBall_subset_ball h3))
 rw[circleIntegral.integral_add hG j5]
 have hQ:(∮ w in C(0,r₁),w^k*(deriv g w/g w))=0:=by
  have hn:DifferentiableOn ℂ (fun w=>w^k*(deriv g w/g w)) (ball 0 h5) :=
   ((analyticOnNhd_id.pow k).mul (h6.deriv.div h6 fun w hw=>ho ⟨w,hw⟩)).differentiableOn
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable h7.le countable_empty
   (hn.continuousOn.mono (closedBall_subset_ball h3))
   (fun w hw=>hn.differentiableAt (xOb.mem_nhds (xBb h3.le hw.1)))
 rw[hQ,add_zero]
 have hs:∀ u∈Z,CircleIntegrable (fun w=>((D u).toNat:ℂ)*(w^k*(w-u)⁻¹)) 0 r₁:=by
  intro u hu;refine XCo.circleIntegrable h7.le ?_;refine continuousOn_const.mul ((continuousOn_pow k).mul ?_);refine XCo.inv₀ (continuousOn_id.sub continuousOn_const) fun w hw h0 => ?_
  have j8:w=u:=sub_eq_zero.mp h0
  have hZ:‖u‖ < r₁:=by simpa[xMb,xDn] using h2 u (hb.mem_toFinset.mp hu)
  have hg:‖w‖ = r₁:=by simpa[mem_sphere,xDn] using hw
  rw[j8] at hg;linarith
 have hV:∀ (S:Finset ℂ),
   (∀ u∈S,CircleIntegrable (fun w=>((D u).toNat:ℂ)*(w^k*(w-u)⁻¹)) 0 r₁) →
   CircleIntegrable (fun w => ∑ u∈S,((D u).toNat:ℂ)*(w^k*(w-u)⁻¹)) 0 r₁ ∧
   (∮ w in C(0,r₁),∑ u∈S,((D u).toNat:ℂ)*(w^k*(w-u)⁻¹)) =
    ∑ u∈S,∮ w in C(0,r₁),((D u).toNat:ℂ)*(w^k*(w-u)⁻¹):=by
  intro S;refine Finset.induction_on S ?_ ?_
  {intro _;exact ⟨continuousOn_const.circleIntegrable h7.le,by simp[circleIntegral]⟩}
  {intro a S ha ih jv;have ⟨hS_ci,hS_eq⟩:=ih fun u hu=>jv u (xMi hu)
   have j0:=jv a (Finset.mem_insert_self a S);simp only[Finset.sum_insert ha];exact ⟨j0.add hS_ci,by rw[circleIntegral.integral_add j0 hS_ci,hS_eq]⟩}
 have jh:(∮ w in C(0,r₁),∑ u∈Z,((D u).toNat:ℂ)*(w^k*(w-u)⁻¹)) =
   ∑ u∈Z,((D u).toNat:ℂ)*(∮ w in C(0,r₁),(w-u)⁻¹ • w^k):=by
  rw[(hV Z hs).2];refine xSc rfl fun u _ => ?_
  rw[circleIntegral.integral_const_mul];congr 1
  refine circleIntegral.integral_congr h7.le fun w _=>by simp[smul_eq_mul,mul_comm]
 rw[jh,j7 k,Finset.mul_sum];refine xSc rfl fun u hu => ?_
 have hU:u∈ball (0:ℂ) r₁:=h2 u (hb.mem_toFinset.mp hu)
 have hW:=Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
  (f:=fun w:ℂ=>w^k) (s := ∅) countable_empty hU
  (continuousOn_pow k) (fun w _=>(differentiableAt_id.pow k))
 rw[hW]
 have hT:(2*Real.pi*I:ℂ)≠0:=by simp[Real.pi_ne_zero,I_ne_zero]
 simp only[smul_eq_mul];field_simp[hT]
end N1
open scoped Topology BigOperators ComplexConjugate
open Set Filter Metric MeasureTheory Complex
open N0 N1
namespace N2
lemma zR {f:ℂ->ℂ} {w₀ d:ℂ}
  (hf:HasDerivAt f d (star w₀)) :
  HasDerivAt (fun w:ℂ=>star (f (star w))) (star d) w₀:=by
 rw[hasDerivAt_iff_tendsto] at hf ⊢;have h4:Continuous (fun w:ℂ=>star w):=continuous_star;have h3:Tendsto (fun w:ℂ=>star w) (𝓝 w₀) (𝓝 (star w₀)):=h4.continuousAt;have h0:=hf.comp h3;refine h0.congr fun w => ?_
 dsimp only[xCd]
 have h1:‖star w-star w₀‖ = ‖w-w₀‖ := by
  rw[← star_sub,norm_star]
 have h2:‖f (star w)-f (star w₀)-(star w-star w₀)*d‖ =
   ‖star (f (star w))-star (f (star w₀))-(w-w₀)*star d‖ := by
  rw[← norm_star];congr 1;simp[star_sub,star_mul,mul_comm]
 simp only[smul_eq_mul,h1,h2]
lemma q0B {f:ℂ->ℂ} {R:ℝ} (hR:0 < R)
  (hf:XAo ℂ f (ball 0 R))
  (h5:∀ t:ℝ,|t| < R->(f (t:ℂ)).im=0) :
  (∀ w∈ball (0:ℂ) R,star (f (star w))=f w) ∧
  (∀ w∈ball (0:ℂ) R,star (deriv f (star w))=deriv f w):=by
 let g:ℂ->ℂ:=fun w=>star (f (star w))
 have h3:DifferentiableOn ℂ g (ball 0 R):=by
  intro w hw
  have hk:star w∈ball (0:ℂ) R:=by
   simpa[xMb,xDn,norm_star] using hw
  exact (zR (hf (star w) hk).differentiableAt.hasDerivAt).differentiableAt.differentiableWithinAt
 have h4:XAo ℂ g (ball 0 R):=h3.analyticOnNhd xOb;have h1:XAo ℂ (fun w=>g w-f w) (ball 0 R):=h4.sub hf
 have ha:∃ᶠ w in 𝓝[≠] (0:ℂ),g w-f w=0:=by
  rw[Filter.frequently_iff];intro U hU;rw[mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU;obtain ⟨V,hV,hg⟩:=hU;obtain ⟨ε,hc,h9⟩:=Metric.mem_nhds_iff.mp hV;set t:ℝ:=min (ε/2) (R/2);have h0:0 < t:=lt_min (half_pos hc) (half_pos hR);have h2:t < ε:=lt_of_le_of_lt (xMl _ _) (half_lt_self hc);have h8:t < R:=lt_of_le_of_lt (xMr0 _ _) (half_lt_self hR);refine ⟨(t:ℂ),hg ⟨h9 ?_,ofReal_ne_zero.mpr h0.ne'⟩,?_⟩
  {rw[xMb,xDn,xS0,Complex.norm_of_nonneg h0.le];exact h2}
  {have hh:(f (t:ℂ)).im=0:=h5 t (by rwa[xA0 h0])
   have h6:star (f (t:ℂ))=f (t:ℂ):=by
    simpa[Complex.star_def] using Complex.conj_eq_iff_im.mpr hh
   have hi:star (t:ℂ)=(t:ℂ):=by simp
   change star (f (star (t:ℂ)))-f (t:ℂ)=0;rw[hi,h6,sub_self]}
 have h7:=h1.eqOn_zero_of_preconnected_of_frequently_eq_zero
  (convex_ball 0 R).isPreconnected (xBs hR) ha
 have hb:∀ w∈ball (0:ℂ) R,star (f (star w))=f w:=fun w hw=>sub_eq_zero.mp (h7 hw)
 refine ⟨hb,fun w hw => ?_⟩
 have hk:star w∈ball (0:ℂ) R:=by simpa[xMb,xDn,norm_star] using hw
 have he:=zR (hf (star w) hk).differentiableAt.hasDerivAt
 have hd:(fun z=>star (f (star z))) =ᶠ[𝓝 w] f:=by
  filter_upwards [xOb.mem_nhds hw] with z hz
  exact hb z hz
 have hj:HasDerivAt f (star (deriv f (star w))) w:=he.congr_of_eventuallyEq hd.symm;exact hj.deriv.symm
lemma q07 {f:ℂ->ℂ} {r₁ R:ℝ} (h3:0 < r₁) (h2:r₁ < R)
  (hf:XAo ℂ f (ball 0 R))
  (hg:∀ t:ℝ,|t| < R->(f (t:ℂ)).im=0)
  (hS:∀ w∈sphere (0:ℂ) r₁,f w≠0) (k:ℕ) :
  ((2*Real.pi*I)⁻¹ * ∮ w in C(0,r₁),w^k*(deriv f w/f w)).im=0:=by
 obtain ⟨hk,hd⟩:=q0B (h3.trans h2) hf hg;rw[← Complex.conj_eq_iff_im];change star ((2*Real.pi*I)⁻¹ * ∮ w in C(0,r₁),w^k*(deriv f w/f w))=_;rw[star_mul']
 have hn:star ((2*Real.pi*I:ℂ)⁻¹) = -((2*Real.pi*I:ℂ)⁻¹):=by
  simp
 rw[circleIntegral]
 let G:ℝ->ℂ:=fun θ=>deriv (circleMap 0 r₁) θ •
  (circleMap 0 r₁ θ^k*(deriv f (circleMap 0 r₁ θ)/f (circleMap 0 r₁ θ)))
 change star ((2*Real.pi*I:ℂ)⁻¹)*star (∫ θ in (0:ℝ)..(2*Real.pi),G θ) =
  (2*Real.pi*I:ℂ)⁻¹ * ∫ θ in (0:ℝ)..(2*Real.pi),G θ
 have h5:star (∫ θ in (0:ℝ)..(2*Real.pi),G θ) =
   ∫ θ in (0:ℝ)..(2*Real.pi),star (G θ):=by
  have h9:Continuous G:=by
   have hi:Continuous (fun θ:ℝ=>circleMap 0 r₁ θ):=continuous_circleMap 0 r₁
   have hc:∀ θ:ℝ,circleMap 0 r₁ θ∈ball (0:ℂ) R:=fun θ=>by
    rw[xMb,xDn,xS0,norm_circleMap_zero,xA0 h3];exact h2
   have hl:∀ θ:ℝ,circleMap 0 r₁ θ∈sphere (0:ℂ) r₁:=fun θ=>by
    rw[mem_sphere,xDn,xS0,norm_circleMap_zero,xA0 h3]
   have h4:Continuous (fun θ:ℝ=>deriv (circleMap 0 r₁) θ):=by
    simp_rw [deriv_circleMap];exact hi.mul xCc
   refine h4.smul ((hi.pow k).mul ?_)
   have hb:Continuous (fun θ:ℝ=>f (circleMap 0 r₁ θ)) :=
    hf.continuousOn.comp_continuous hi hc
   have h7:Continuous (fun θ:ℝ=>deriv f (circleMap 0 r₁ θ)) :=
    hf.deriv.continuousOn.comp_continuous hi hc
   exact h7.div hb fun θ=>hS _ (hl θ)
  have he:=Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
   (h9.intervalIntegrable (μ:=volume) 0 (2*Real.pi))
  simpa[Complex.star_def] using he.symm
 rw[h5,hn]
 have hm:∀ θ:ℝ,star (G θ) = - G (2*Real.pi-θ):=by
  intro θ
  have h1:star (circleMap 0 r₁ θ)=circleMap 0 r₁ (2*Real.pi-θ):=by
   simp only[circleMap,zero_add,Complex.star_def,map_mul,conj_ofReal,← Complex.exp_conj];congr 1;rw[Complex.conj_I]
   have hj:Complex.exp ((2*Real.pi:ℝ)*I)=1:=by
    simp[Complex.exp_two_pi_mul_I]
   have h8:((2*Real.pi-θ:ℝ):ℂ)*I =
     ((2*Real.pi:ℝ):ℂ)*I+(-(θ:ℂ)*I):=by push_cast;ring
   rw[h8,exp_add,hj,one_mul]
   ring_nf
  have hh:circleMap 0 r₁ (2*Real.pi-θ)∈ball (0:ℂ) R:=by
   rw[xMb,xDn,xS0,norm_circleMap_zero,xA0 h3];exact h2
  have h0:star (circleMap 0 r₁ (2*Real.pi-θ))=circleMap 0 r₁ θ:=by
   rw[← h1,star_star]
  have ha:star (f (circleMap 0 r₁ θ))=f (circleMap 0 r₁ (2*Real.pi-θ)):=by
   rw[← h0];exact hk _ hh
  have h6:star (deriv f (circleMap 0 r₁ θ))=deriv f (circleMap 0 r₁ (2*Real.pi-θ)):=by
   rw[← h0];exact hd _ hh
  dsimp[G];simp only[deriv_circleMap,map_mul,map_div₀,map_pow,Complex.conj_I]
  change (star (circleMap 0 r₁ θ) * -I) *
    (star (circleMap 0 r₁ θ)^k*(star (deriv f (circleMap 0 r₁ θ))/star (f (circleMap 0 r₁ θ))))=_
  rw[h1,ha,h6];ring
 simp_rw [hm,intervalIntegral.integral_neg]
 have h8:=intervalIntegral.integral_comp_sub_left G (2*Real.pi) (a:=(0:ℝ)) (b:=2*Real.pi);simp only[sub_self,xS0] at h8;rw[h8];ring
lemma q0i {n:ℕ} {ps:ℕ->(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℂ)}
  (h4:∀ j,XAo ℂ (ps j) U) (k:ℕ) :
  XAo ℂ (fun z=>q6 (fun j=>ps j z) k) U:=by
 induction k using Nat.strongRecOn with
 | ind k ih =>
  cases k with
  | zero =>
   simp only[qL];exact analyticOnNhd_const
  | succ m =>
   have h2:(fun z=>q6 (fun j=>ps j z) (m+1)) =
     fun z => -(((m+1:ℂ))⁻¹ *
      ∑ j∈xRg (m+1),q6 (fun j=>ps j z) (m-j)*ps (j+1) z):=by
    ext z;have h0:=zj (fun j=>ps j z) m
    have h3:((m:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero m
    have h1:((m:ℂ)+1)*q6 (fun j=>ps j z) (m+1) =
      -(∑ j∈xRg (m+1),q6 (fun j=>ps j z) (m-j)*ps (j+1) z):=by
     linear_combination h0
    calc q6 (fun j=>ps j z) (m+1)
        = ((m:ℂ)+1)⁻¹ * (((m:ℂ)+1)*q6 (fun j=>ps j z) (m+1)):=by
          rw[inv_mul_cancel_left₀ h3]
      _ = -(((m:ℂ)+1)⁻¹ *
          ∑ j∈xRg (m+1),q6 (fun j=>ps j z) (m-j)*ps (j+1) z):=by
          rw[h1,mul_neg]
   rw[h2];refine (analyticOnNhd_const.mul ?_).neg;intro z hz;refine xAs (xRg (m+1)) fun j hj => ?_
   have h5:m-j < m+1:=by omega
   exact (ih (m-j) h5 z hz).mul (h4 (j+1) z hz)
lemma q0C {n:ℕ} {ps:ℕ->(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℝ)}
  (h5:∀ j,Q5 (ps j) U) (k:ℕ) :
  Q5 (fun z=>q6 (fun j=>ps j z) k) U:=by
 induction k using Nat.strongRecOn with
 | ind k ih =>
  cases k with
  | zero =>
   intro x _;simp[qL]
  | succ m =>
   intro x hx;dsimp only;have h4:=zj (fun j=>ps j (q0 x)) m
   have h6:((m:ℂ)+1)≠0:=by exact_mod_cast Nat.succ_ne_zero m
   have h3:q6 (fun j=>ps j (q0 x)) (m+1) =
     -(((m:ℂ)+1)⁻¹ *
      ∑ j∈xRg (m+1),q6 (fun j=>ps j (q0 x)) (m-j)*ps (j+1) (q0 x)):=by
    have h1:((m:ℂ)+1)*q6 (fun j=>ps j (q0 x)) (m+1) =
      -(∑ j∈xRg (m+1),q6 (fun j=>ps j (q0 x)) (m-j)*ps (j+1) (q0 x)):=by
     linear_combination h4
    calc q6 (fun j=>ps j (q0 x)) (m+1)
        = ((m:ℂ)+1)⁻¹ * (((m:ℂ)+1)*q6 (fun j=>ps j (q0 x)) (m+1)):=by
          rw[inv_mul_cancel_left₀ h6]
      _ = -(((m:ℂ)+1)⁻¹ *
          ∑ j∈xRg (m+1),q6 (fun j=>ps j (q0 x)) (m-j)*ps (j+1) (q0 x)):=by
          rw[h1,mul_neg]
   rw[h3,neg_im,mul_im]
   have h2:(((m+1:ℂ))⁻¹).im=0:=by
    have h:((m+1:ℂ))⁻¹ = (((((m+1:ℕ):ℝ)⁻¹ : ℝ)):ℂ):=by push_cast;rfl
    rw[h];exact ofReal_im _
   have h0:(∑ j∈xRg (m+1),
     q6 (fun j=>ps j (q0 x)) (m-j)*ps (j+1) (q0 x)).im=0:=by
    rw[show (∑ j∈xRg (m+1),q6 (fun j=>ps j (q0 x)) (m-j)*ps (j+1) (q0 x)).im = ∑ j∈xRg (m+1),(q6 (fun j=>ps j (q0 x)) (m-j)*ps (j+1) (q0 x)).im from map_sum Complex.imAddGroupHom _ _];refine xSz fun j hj => ?_
    have h7:m-j < m+1:=by omega
    rw[mul_im,ih (m-j) h7 x hx,h5 (j+1) x hx];ring
   rw[h2,h0];ring
theorem q0U {n:ℕ} {F:(Fin (n+1)->ℂ)->ℂ} {R:ℝ} (hR:0 < R)
  (hF:XAo ℂ F (ball 0 R))
  (j5:Q5 F (ball 0 R))
  {d:ℕ} (hd:1 ≤ d)
  (jJ:analyticOrderAt (fun w:ℂ=>F (xCn w 0)) 0=d) :
  ∃ (r:ℝ) (_:0 < r) (_:r ≤ R)
   (a:Fin d->(Fin n->ℂ)->ℂ) (U:(Fin (n+1)->ℂ)->ℂ),
   (∀ k:Fin d,XAo ℂ (a k) (ball 0 r)) ∧
   (∀ k:Fin d,Q5 (a k) (ball 0 r)) ∧
   (∀ k:Fin d,a k 0=0) ∧
   XAo ℂ U (ball 0 r) ∧
   Q5 U (ball 0 r) ∧
   (∀ z∈ball (0:Fin (n+1)->ℂ) r,U z≠0) ∧
   (∀ z∈ball (0:Fin (n+1)->ℂ) r,
    F z=(z 0^d + ∑ k:Fin d,a k (z∘xSu)*z 0^(d-1-k.1))*U z):=by
 classical
 have h9:∀ {ρ:ℝ},0 < ρ->∀ {w:ℂ} {z':Fin n->ℂ},
   w∈ball (0:ℂ) ρ->z'∈ball (0:Fin n->ℂ) ρ →
   xCn w z'∈ball (0:Fin (n+1)->ℂ) ρ:=by
  intro ρ v9 w z' hw vs;rw[mB0 v9];intro i;refine xCs ?_ ?_ i
  {simpa[xMb,xDn,xS0] using hw}
  {intro j;rw[mB0 v9] at vs;simpa using vs j}
 have he:∀ (z':Fin n->ℂ) (w:ℂ),
   XAa ℂ (fun p:(Fin n->ℂ) × ℂ=>(xCn p.2 p.1:Fin (n+1)->ℂ)) (z',w):=by
  intro z' w
  let L:(Fin n->ℂ) × ℂ →L[ℂ] (Fin (n+1)->ℂ) :=
   ContinuousLinearMap.pi fun i =>
    xCs (ContinuousLinearMap.snd ℂ (Fin n->ℂ) ℂ)
     (fun j=>(xCp (R:=ℂ) (φ:=fun _:Fin n=>ℂ) j).comp (ContinuousLinearMap.fst ℂ (Fin n->ℂ) ℂ)) i
  have jD:(fun p:(Fin n->ℂ) × ℂ=>(xCn p.2 p.1:Fin (n+1)->ℂ))=L:=by
   ext ⟨u,v⟩ i;refine xCs ?_ ?_ i <;> simp[L]
  rw[jD];exact L.analyticAt (z',w)
 have hn:∀ z'∈ball (0:Fin n->ℂ) R,
   XAo ℂ (fun w:ℂ=>F (xCn w z')) (ball 0 R):=by
  intro z' vs w hw
  have vn:XAa ℂ (fun u:ℂ=>(xCn u z':Fin (n+1)->ℂ)) w :=
   (qO z').differentiableOn.analyticOnNhd isOpen_univ w trivial
  exact XAa.comp (g:=F) (f:=fun u:ℂ=>(xCn u z':Fin (n+1)->ℂ))
   (hF _ (h9 hR hw vs)) vn
 let ja:ℂ->ℂ:=fun w=>F (xCn w 0)
 have hI:XAo ℂ ja (ball 0 R):=hn 0 (xBs hR);obtain ⟨kk,jc,jB,jC⟩:=(hI 0 (xBs hR)).analyticOrderAt_eq_natCast.mp jJ;obtain ⟨kb,jA,j7⟩:=xEn.mp jC;obtain ⟨k3,jf,j6⟩:=xEn.mp (jc.continuousAt.eventually_ne jB)
 set h3:ℝ:=min (R/2) (min (kb/2) (k3/2)) with hr₁_def
 have ha:0 < h3:=lt_min (half_pos hR) (lt_min (half_pos jA) (half_pos jf));have hE:h3 < R:=lt_of_le_of_lt (xMl _ _) (half_lt_self hR)
 have hf:∀ w∈closedBall (0:ℂ) h3,w≠0->ja w≠0:=by
  intro w hw vf
  have k7:‖w‖ ≤ h3:=by simpa[xMc,xDn] using hw
  have kw:dist w 0 < kb:=by
   rw[xDn,xS0];exact lt_of_le_of_lt k7 (lt_of_le_of_lt ((xMr0 _ _).trans (xMl _ _)) (half_lt_self jA))
  have kM:dist w 0 < k3:=by
   rw[xDn,xS0];exact lt_of_le_of_lt k7 (lt_of_le_of_lt ((xMr0 _ _).trans (xMr0 _ _)) (half_lt_self jf))
  rw[j7 kw];simp only[xS0,smul_eq_mul];exact mul_ne_zero (pow_ne_zero d vf) (j6 kM)
 have kC:∀ w∈sphere (0:ℂ) h3,ja w≠0:=fun w hw =>
  hf w (sphere_subset_closedBall hw) (by
   intro h0;rw[mem_sphere,h0,dist_zero_left,norm_zero] at hw;linarith)
 have j9:IsOpen {z:Fin (n+1)->ℂ | z∈ball 0 R/\F z≠0}:=by
  rw[isOpen_iff_mem_nhds];intro z ⟨hz,hFz⟩;exact Filter.inter_mem (xOb.mem_nhds hz) ((hF z hz).continuousAt.eventually_ne hFz)
 have jI:∀ w∈sphere (0:ℂ) h3,
   ∃ ε > 0,ball (xCn w (0:Fin n->ℂ)) ε⊆{z | z∈ball 0 R/\F z≠0}:=by
  intro w hw
  have jP:w∈ball (0:ℂ) R:=by
   rw[mem_sphere,xDn,xS0] at hw;rw[xMb,xDn,xS0,hw];exact hE
  exact xOi.mp j9 (xCn w 0)
   ⟨h9 hR jP (xBs hR),kC w hw⟩
 choose ε ke hεsub using jI
 obtain ⟨tS,vc⟩:=(isCompact_sphere (0:ℂ) h3).elim_finite_subcover
  (fun w:sphere (0:ℂ) h3=>ball w.1 (ε w.1 w.2/2))
  (fun _=>xOb)
  (fun w hw=>mem_iUnion.mpr ⟨⟨w,hw⟩,xBs (half_pos (ke w hw))⟩)
 set δ:ℝ:=if hne:tS.Nonempty then
   min (min (h3/4) ((R-h3)/2)) (tS.inf' hne fun w=>ε w.1 w.2/2)
  else min (h3/4) ((R-h3)/2) with hδ_def
 have jF:0 < δ:=by
  dsimp[δ];split_ifs with hne
  {refine lt_min (lt_min (by linarith) (by linarith))
    ((Finset.lt_inf'_iff hne).mpr fun w _=>half_pos (ke w.1 w.2))}
  {exact lt_min (by linarith) (by linarith)}
 have k4:δ ≤ h3/4:=by
  dsimp[δ];split_ifs
  {exact (xMl _ _).trans (xMl _ _)}
  {exact xMl _ _}
 have kz:δ ≤ (R-h3)/2:=by
  dsimp[δ];split_ifs
  {exact (xMl _ _).trans (xMr0 _ _)}
  {exact xMr0 _ _}
 let V:Set ℂ:={w:ℂ | h3-δ < ‖w‖ /\ ‖w‖ < h3+δ}
 have jM:IsOpen V :=
  (isOpen_lt xCc continuous_norm).inter (isOpen_lt continuous_norm xCc)
 have h6:sphere (0:ℂ) h3⊆V:=fun w hw=>by
  rw[mem_sphere,xDn,xS0] at hw;exact ⟨by linarith,by linarith⟩
 have hD:V⊆ball (0:ℂ) R:=fun w ⟨_,h2⟩=>by
  rw[xMb,xDn,xS0];linarith
 set h5:ℝ:=δ with hr₂_def
 have hb:0 < h5:=jF
 have hH:h5 < h3:=by linarith
 have h8:h5 < R:=hH.trans hE
 have hl:∀ z'∈ball (0:Fin n->ℂ) h5,∀ w∈V,F (xCn w z')≠0:=by
  intro z' vs w ⟨kw,kM⟩
  have jv:w≠0:=by intro h0;rw[h0,norm_zero] at kw;linarith
  let hT:ℂ:=((h3/‖w‖ : ℝ):ℂ)*w
  have k0:hT∈sphere (0:ℂ) h3:=by
   rw[mem_sphere,xDn,xS0,norm_mul,Complex.norm_of_nonneg (by positivity)];field_simp[norm_ne_zero_iff.mpr jv]
  obtain ⟨u,va,kg⟩:=mem_iUnion₂.mp (vc k0)
  have kx:δ ≤ ε u.1 u.2/2:=by
   dsimp[δ];rw[dif_pos ⟨u,va⟩];exact (xMr0 _ _).trans (Finset.inf'_le (fun v:sphere (0:ℂ) h3=>ε v.1 v.2/2) va)
  have ka:‖w-hT‖ < δ:=by
   have ky:w-hT=((1-h3/‖w‖ : ℝ):ℂ)*w:=by dsimp[hT];push_cast;ring
   rw[ky,norm_mul,Complex.norm_real,xRa]
   have h1 : |1-h3/‖w‖| * ‖w‖ = |‖w‖ - h3| := by
    have jz:0 < ‖w‖ := norm_pos_iff.mpr jv
    calc |1-h3/‖w‖| * ‖w‖ = |1-h3/‖w‖| * |‖w‖| := by rw[xA0 jz]
      _ = |(1-h3/‖w‖)*‖w‖| := (abs_mul _ _).symm
      _ = |‖w‖ - h3| := by rw[sub_mul,one_mul,div_mul_cancel₀ _ jz.ne']
   rw[h1,abs_lt];exact ⟨by linarith,by linarith⟩
  have jy:‖w-u.1‖ < ε u.1 u.2:=by
   have vk:‖w-u.1‖ ≤ ‖w-hT‖ + ‖hT-u.1‖ := by
    simpa[xDn] using dist_triangle w hT u.1
   have kt:‖hT-u.1‖ < ε u.1 u.2/2:=by simpa[xMb,xDn] using kg
   linarith
  have jh:‖z'‖ < ε u.1 u.2:=by
   have kt:‖z'‖ < δ:=by simpa[xMb,xDn,h5] using vs
   linarith
  have kp:(xCn w z':Fin (n+1)->ℂ)∈ball (xCn u.1 (0:Fin n->ℂ)) (ε u.1 u.2):=by
   rw[xMb,xDn,xPlt (ke u.1 u.2)];intro i;refine xCs ?_ ?_ i
   {simpa using jy}
   {intro j;have hj:‖z' j‖ ≤ ‖z'‖ := norm_le_pi_norm z' j;simpa using lt_of_le_of_lt hj jh}
  exact (hεsub u.1 u.2 kp).2
 let ps:ℕ->(Fin n->ℂ)->ℂ:=fun k z' =>
  (2*Real.pi*I)⁻¹ *
   ∮ w in C(0,h3),w^k*(qR 0 F (xCn w z')/F (xCn w z'))
 have hN:∀ k:ℕ,XAo ℂ (ps k) (ball 0 h5):=by
  intro k
  have kU:=z1 (n:=n)
   (H:=fun z' w=>w^k*(qR 0 F (xCn w z')/F (xCn w z')))
   (U:=ball 0 h5) (V:=V) (c₀:=0) (R:=h3)
   xOb jM ha h6 ?_
  {exact analyticOnNhd_const.mul kU}
  {intro ⟨z',w⟩ ⟨vs,hw⟩
   have k2:xCn w z'∈ball (0:Fin (n+1)->ℂ) R :=
    h9 hR (hD hw) (xBb h8.le vs)
   have jH:XAa ℂ (fun p:(Fin n->ℂ) × ℂ=>F (xCn p.2 p.1)) (z',w) :=
    XAa.comp (g:=F) (f:=fun p:(Fin n->ℂ) × ℂ=>(xCn p.2 p.1:Fin (n+1)->ℂ))
     (hF _ k2) (he z' w)
   have ju:XAa ℂ (fun p:(Fin n->ℂ) × ℂ=>qR 0 F (xCn p.2 p.1)) (z',w) :=
    XAa.comp (g:=qR 0 F)
     (f:=fun p:(Fin n->ℂ) × ℂ=>(xCn p.2 p.1:Fin (n+1)->ℂ))
     (q0c 0 hF _ k2) (he z' w)
   have kj:XAa ℂ (fun p:(Fin n->ℂ) × ℂ=>p.2^k) (z',w) :=
    ((ContinuousLinearMap.snd ℂ (Fin n->ℂ) ℂ).analyticAt (z',w)).pow k
   exact kj.mul (ju.div jH (hl z' vs w hw))}
 have ho:∀ z'∈ball (0:Fin n->ℂ) R,∀ w∈ball (0:ℂ) R,
   qR 0 F (xCn w z')=deriv (fun u:ℂ=>F (xCn u z')) w:=by
  intro z' vs w hw;have k2:xCn w z'∈ball (0:Fin (n+1)->ℂ) R:=h9 hR hw vs;rw[zw 0 (hF _ k2).differentiableAt]
  have v4:(fun u:ℂ=>F (xUp (xCn w z') 0 u))=fun u=>F (xCn u z'):=by
   ext u;congr 1;ext i;refine xCs ?_ ?_ i <;> simp
  rw[v4,xCz]
 have jL:∀ z'∈ball (0:Fin n->ℂ) h5,
   ∃ (M:Multiset ℂ) (g:ℂ->ℂ),
    (∀ u∈M,u∈ball (0:ℂ) h3) ∧
    XAo ℂ g (closedBall 0 h3) ∧
    (∀ w∈closedBall (0:ℂ) h3,g w≠0) ∧
    (∀ w∈closedBall (0:ℂ) h3,F (xCn w z')=(M.map (fun u=>w-u)).prod*g w) ∧
    (∀ k:ℕ,ps k z'=(M.map (fun u=>u^k)).sum):=by
  intro z' vs;have kF:z'∈ball (0:Fin n->ℂ) R:=xBb h8.le vs
  obtain ⟨M,g,hM,hK,jr,jE,hi⟩ :=
   q0s ha hE (hn z' kF)
    (fun w hw=>hl z' vs w (h6 hw))
  refine ⟨M,g,hM,hK,jr,jE,fun k => ?_⟩;rw[← hi k];dsimp[ps];congr 1;refine circleIntegral.integral_congr ha.le fun w hw => ?_
  have vg:w∈ball (0:ℂ) R:=hD (h6 hw);rw[ho z' kF w vg]
 have hs:ps 0 0=(d:ℂ)/\∀ k:ℕ,1 ≤ k->ps k 0=0:=by
  obtain ⟨hL,vr,k5,hY,je,j2,jq⟩:=jL 0 (xBs hb)
  have hG:∀ u∈hL,u=0:=by
   intro u hu;by_contra v0;have vb:=j2 u (xBc (k5 u hu))
   have kr:(hL.map (fun v=>u-v)).prod=0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨u,hu,sub_self u⟩)
   rw[kr,zero_mul] at vb;exact hf u (xBc (k5 u hu)) v0 vb
  have jp:∀ w∈closedBall (0:ℂ) h3,ja w=(w-0)^hL.card•vr w:=by
   intro w hw;dsimp only[ja];rw[j2 w hw]
   have vl:hL.map (fun u=>w-u)=Multiset.replicate hL.card w:=by
    refine Multiset.eq_replicate.mpr ⟨by simp,fun v hv => ?_⟩;obtain ⟨u,hu,rfl⟩:=Multiset.mem_map.mp hv;rw[hG u hu,xS0]
   rw[vl,Multiset.prod_replicate];simp[smul_eq_mul]
  have jl:hL.card=d:=by
   have vq:analyticOrderAt ja 0=hL.card:=by
    rw[(hI 0 (xBs hR)).analyticOrderAt_eq_natCast];refine ⟨vr,hY 0 (mem_closedBall_self ha.le),je 0 (mem_closedBall_self ha.le),?_⟩
    filter_upwards [closedBall_mem_nhds 0 ha] with w hw
    exact jp w hw
   have jD:(hL.card:ℕ∞)=(d:ℕ∞):=vq.symm.trans jJ;exact Nat.cast_injective jD
  refine ⟨?_,fun k hk => ?_⟩
  {rw[jq 0];simp[jl]}
  {rw[jq k]
   have h0:∀ v∈hL.map (fun u=>u^k),v=0:=by
    intro v hv;obtain ⟨u,hu,rfl⟩:=Multiset.mem_map.mp hv;rw[hG u hu,zero_pow (by omega)]
   rw[Multiset.sum_eq_zero h0]}
 have hX:∀ z'∈ball (0:Fin n->ℂ) h5,ps 0 z'=(d:ℂ):=by
  have jj:∀ z'∈ball (0:Fin n->ℂ) h5,∃ m:ℕ,ps 0 z'=(m:ℂ):=by
   intro z' vs;obtain ⟨M,_,_,_,_,_,hi⟩:=jL z' vs;exact ⟨M.card,by simpa using hi 0⟩
  have ki:IsOpen {z':Fin n->ℂ | z'∈ball 0 h5/\ps 0 z'=(d:ℂ)}:=by
   rw[isOpen_iff_mem_nhds];intro z' ⟨vs,jD⟩;have jg:ContinuousAt (ps 0) z':=(hN 0 z' vs).continuousAt
   have kP:∀ᶠ w in 𝓝 z',‖ps 0 w-ps 0 z'‖ < 1:=by
    simpa[xDn] using Metric.tendsto_nhds.mp jg.tendsto 1 zero_lt_one
   filter_upwards [xOb.mem_nhds vs,kP] with w hw kt
   refine ⟨hw,?_⟩;obtain ⟨m,hm⟩:=jj w hw;rw[hm,jD] at kt
   have vi : |(m:ℝ)-(d:ℝ)| < 1:=by
    simpa[← ofReal_natCast,← ofReal_sub,Complex.norm_real] using kt
   have vh:m=d:=by
    by_contra hne
    have:(1:ℝ) ≤ |(m:ℝ)-(d:ℝ)| := by
     rcases lt_or_gt_of_ne hne with h1 | h2
     {have:(m:ℝ)+1 ≤ (d:ℝ):=by exact_mod_cast h1
      rw[abs_of_neg (by linarith)];linarith}
     {have:(d:ℝ)+1 ≤ (m:ℝ):=by exact_mod_cast h2
      rw[xA0 (by linarith)];linarith}
    linarith
   rw[hm,vh]
  have km:IsOpen {z':Fin n->ℂ | z'∈ball 0 h5/\ps 0 z'≠(d:ℂ)}:=by
   rw[isOpen_iff_mem_nhds];intro z' ⟨vs,hne⟩
   exact Filter.inter_mem (xOb.mem_nhds vs)
    ((hN 0 z' vs).continuousAt.eventually_ne hne)
  have kG:=(convex_ball (0:Fin n->ℂ) h5).isPreconnected;intro z' vs;by_contra hne
  have kS:ball (0:Fin n->ℂ) h5 ⊆
    {w | w∈ball 0 h5/\ps 0 w=(d:ℂ)}∪{w | w∈ball 0 h5/\ps 0 w≠(d:ℂ)} :=
   fun w hw=>by by_cases h:ps 0 w=d;exact Or.inl ⟨hw,h⟩;exact Or.inr ⟨hw,h⟩
  have kV:(ball (0:Fin n->ℂ) h5∩{w | w∈ball 0 h5/\ps 0 w=(d:ℂ)}).Nonempty :=
   ⟨0,xBs hb,xBs hb,hs.1⟩
  have v6:(ball (0:Fin n->ℂ) h5∩{w | w∈ball 0 h5/\ps 0 w≠(d:ℂ)}).Nonempty :=
   ⟨z',vs,vs,hne⟩
  obtain ⟨w,_,kw,kM⟩:=kG _ _ ki km kS kV v6;exact kM.2 kw.2
 have jo:∀ k:ℕ,Q5 (ps k) (ball 0 h5):=by
  intro k x' vt
  have kB:q0 x'∈ball (0:Fin n->ℂ) R:=by
   rw[xMb,xDn,xS0,qx];exact lt_trans (by simpa[xMb,xDn] using vt) h8
  have jN:q0 x'∈ball (0:Fin n->ℂ) h5:=by
   simpa[xMb,xDn,qx] using vt
  have hS:∀ t:ℝ,|t| < R->(F (xCn (t:ℂ) (q0 x'))).im=0:=by
   intro t ht
   have jd:xCn (t:ℂ) (q0 x')=q0 (xCn t x'):=by
    ext i;refine xCs ?_ ?_ i <;> simp[q0]
   rw[jd];refine j5 (xCn t x') ?_;rw[mB0 hR];intro i;refine xCs ?_ ?_ i
   {simpa using ht}
   {intro j;have kL:‖x'‖ < R:=lt_trans (by simpa[xMb,xDn] using vt) h8;exact lt_of_le_of_lt (norm_le_pi_norm x' j) kL}
  have kc:ps k (q0 x') =
    (2*Real.pi*I)⁻¹ *
     ∮ w in C(0,h3),w^k *
      (deriv (fun u:ℂ=>F (xCn u (q0 x'))) w/F (xCn w (q0 x'))):=by
   dsimp[ps];congr 1;refine circleIntegral.integral_congr ha.le fun w hw => ?_
   rw[ho (q0 x') kB w (hD (h6 hw))]
  rw[kc]
  exact q07 ha hE (hn (q0 x') kB) hS
   (fun w hw=>hl (q0 x') jN w (h6 hw)) k
 let a:Fin d->(Fin n->ℂ)->ℂ:=fun k z'=>q6 (fun j=>ps j z') (k.1+1)
 have hV:∀ k:Fin d,XAo ℂ (a k) (ball 0 h5):=fun k =>
  q0i hN (k.1+1)
 have j1:∀ k:Fin d,Q5 (a k) (ball 0 h5):=fun k =>
  q0C jo (k.1+1)
 have j3:∀ k:Fin d,a k 0=0:=fun k =>
  zx hs.2 (k.1+1) (by omega)
 let W:(Fin n->ℂ)->ℂ->ℂ:=fun z' w =>
  w^d + ∑ k:Fin d,a k z'*w^(d-1-k.1)
 have hA:∀ z'∈ball (0:Fin n->ℂ) h5,∀ M:Multiset ℂ,
   (∀ k:ℕ,ps k z'=(M.map (fun u=>u^k)).sum) →
   ∀ w:ℂ,W z' w=(M.map (fun u=>w-u)).prod:=by
  intro z' vs M kv w
  have kA:M.card=d:=by
   have h0:=kv 0;rw[hX z' vs] at h0;simp only[pow_zero,Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,mul_one] at h0;exact Nat.cast_injective h0.symm
  have jx:=(q0H M).2 w;rw[kA] at jx
  have jG:(fun j=>(M.map (fun u=>u^j)).sum)=fun j=>ps j z' :=
   funext fun j=>(kv j).symm
  rw[jG] at jx;rw[jx,Finset.sum_range_succ'];simp only[qL,one_mul,Nat.sub_zero];rw[add_comm];dsimp only[W,a];congr 1;rw[← Fin.sum_univ_eq_sum_range (fun k=>q6 (fun j=>ps j z') (k+1)*w^(d-(k+1))) d];refine xSc rfl fun k _ => ?_
  have:d-(k.1+1)=d-1-k.1:=by omega
  rw[this]
 set hc:ℝ:=min (3*h3/2) R with hRhi_def
 have jR:h3 < hc:=lt_min (by linarith) hE;let V':Set ℂ:={ζ:ℂ | 3*h3/4 < ‖ζ‖ /\ ‖ζ‖ < hc}
 have ji:IsOpen V' :=
  (isOpen_lt xCc continuous_norm).inter (isOpen_lt continuous_norm xCc)
 have vp:sphere (0:ℂ) h3⊆V':=fun ζ jX=>by
  rw[mem_sphere,xDn,xS0] at jX;exact ⟨by linarith,by linarith⟩
 have jb:V'⊆ball (0:ℂ) R:=fun ζ ⟨_,h2⟩=>by
  rw[xMb,xDn,xS0];exact lt_of_lt_of_le h2 (xMr0 _ _)
 set kn:ℝ:=(h3/2)^d/((d:ℝ)*(max 1 hc)^d+1) with hBa_def
 have j0:0 < kn:=by
  have h1:0 < (h3/2)^d:=pow_pos (half_pos ha) d
  have h2:0 < (d:ℝ)*(max 1 hc)^d+1:=by positivity
  exact div_pos h1 h2
 have jn:∀ k:Fin d,∃ kd > 0,∀ z'∈ball (0:Fin n->ℂ) kd,‖a k z'‖ < kn:=by
  intro k;have jg:=(hV k 0 (xBs hb)).continuousAt;have kP:=Metric.tendsto_nhds.mp jg.tendsto kn j0;obtain ⟨kd,v5,js⟩:=xEn.mp kP;refine ⟨kd,v5,fun z' vs => ?_⟩;have:=js (by simpa[xMb] using vs);simpa[xDn,j3 k] using this
 choose ρ_a hρ_a hρ_a_bnd using jn
 have hh:(xUv:Finset (Fin d)).Nonempty :=
  ⟨⟨0,by omega⟩,xFu _⟩
 set r:ℝ:=min (min (h3/2) h5) ((xUv:Finset (Fin d)).inf' hh ρ_a) with hr_def
 have hr:0 < r:=lt_min (lt_min (half_pos ha) hb)
  ((Finset.lt_inf'_iff hh).mpr fun k _=>hρ_a k)
 have hU:r ≤ h3/2:=(xMl _ _).trans (xMl _ _);have h4:r ≤ h5:=(xMl _ _).trans (xMr0 _ _);have hJ:r ≤ R:=h4.trans h8.le
 have vo:∀ z'∈ball (0:Fin n->ℂ) r,∀ ζ∈V',W z' ζ≠0:=by
  intro z' vs ζ ⟨hζ1,hζ2⟩
  have kO:‖∑ k:Fin d,a k z'*ζ^(d-1-k.1)‖ < (h3/2)^d:=by
   calc ‖∑ k:Fin d,a k z'*ζ^(d-1-k.1)‖
       ≤ ∑ k:Fin d,‖a k z'*ζ^(d-1-k.1)‖ := norm_sum_le _ _
     _ ≤ ∑ _k:Fin d,kn*(max 1 hc)^d:=by
         refine xSs fun k _ => ?_
         rw[norm_mul,norm_pow]
         have v7:r ≤ ρ_a k:=(xMr0 _ _).trans (Finset.inf'_le ρ_a (xFu k))
         have kJ:‖a k z'‖ ≤ kn:=(hρ_a_bnd k z' (xBb v7 vs)).le
         have kh:‖ζ‖ ^ (d-1-k.1) ≤ (max 1 hc)^d:=by
           calc ‖ζ‖ ^ (d-1-k.1)
               ≤ (max 1 hc)^(d-1-k.1) :=
                 pow_le_pow_left₀ (norm_nonneg _) (hζ2.le.trans (xXr 1 hc)) _
             _ ≤ (max 1 hc)^d:=pow_le_pow_right₀ (xXl 1 hc) (by omega)
         exact mul_le_mul kJ kh (pow_nonneg (norm_nonneg _) _) j0.le
     _=(d:ℝ)*(kn*(max 1 hc)^d):=by simp
     _ < (h3/2)^d:=by
         have kQ:0 < (d:ℝ)*(max 1 hc)^d+1:=by positivity
         have vm:0 < (h3/2)^d:=pow_pos (half_pos ha) d;dsimp[kn]
         rw[show (d:ℝ)*((h3/2)^d/((d:ℝ)*(max 1 hc)^d+1)*(max 1 hc)^d) =
           (h3/2)^d*(((d:ℝ)*(max 1 hc)^d)/((d:ℝ)*(max 1 hc)^d+1)) by ring]
         have v8:((d:ℝ)*(max 1 hc)^d)/((d:ℝ)*(max 1 hc)^d+1) < 1:=by
           rw[div_lt_one kQ];linarith
         nlinarith
  have kN:(h3/2)^d < ‖ζ^d‖ := by
   rw[norm_pow];exact pow_lt_pow_left₀ (by linarith) (half_pos ha).le (by omega)
  intro h0;have kX:ζ^d = -(∑ k:Fin d,a k z'*ζ^(d-1-k.1)):=eq_neg_of_add_eq_zero_left h0
  have kK:‖ζ^d‖ = ‖∑ k:Fin d,a k z'*ζ^(d-1-k.1)‖ := by
   rw[kX,norm_neg]
  linarith
 let U:(Fin (n+1)->ℂ)->ℂ:=fun z =>
  (2*Real.pi*I)⁻¹ *
   ∮ ζ in C(0,h3),F (xCn ζ (z∘xSu))/(W (z∘xSu) ζ*(ζ-z 0))
 have jm:XAo ℂ U (ball 0 r):=by
  have kU:=z1 (n:=n+1)
   (H:=fun z ζ=>F (xCn ζ (z∘xSu))/(W (z∘xSu) ζ*(ζ-z 0)))
   (U:=ball 0 r) (V:=V') (c₀:=0) (R:=h3)
   xOb ji ha vp ?_
  {exact analyticOnNhd_const.mul kU}
  {intro ⟨z,ζ⟩ ⟨hz,jX⟩
   have hg:z∘xSu∈ball (0:Fin n->ℂ) r:=by
    rw[mB0 hr] at hz ⊢;intro j;exact hz j.succ
   have h7:z∘xSu∈ball (0:Fin n->ℂ) h5:=xBb h4 hg
   have kW:‖z 0‖ < r:=by
    rw[mB0 hr] at hz;exact hz 0
   have kf:xCn ζ (z∘xSu)∈ball (0:Fin (n+1)->ℂ) R :=
    h9 hR (jb jX) (xBb hJ hg)
   let projSucc:(Fin (n+1)->ℂ) × ℂ →L[ℂ] (Fin n->ℂ) :=
    ContinuousLinearMap.pi fun j =>
     (xCp (R:=ℂ) (φ:=fun _:Fin (n+1)=>ℂ) j.succ).comp
      (ContinuousLinearMap.fst ℂ (Fin (n+1)->ℂ) ℂ)
   let projZero:(Fin (n+1)->ℂ) × ℂ →L[ℂ] ℂ :=
    (xCp (R:=ℂ) (φ:=fun _:Fin (n+1)=>ℂ) 0).comp
     (ContinuousLinearMap.fst ℂ (Fin (n+1)->ℂ) ℂ)
   let consMap:(Fin (n+1)->ℂ) × ℂ →L[ℂ] (Fin (n+1)->ℂ) :=
    ContinuousLinearMap.pi fun i =>
     xCs (ContinuousLinearMap.snd ℂ (Fin (n+1)->ℂ) ℂ)
      (fun j=>(xCp (R:=ℂ) (φ:=fun _:Fin (n+1)=>ℂ) j.succ).comp (ContinuousLinearMap.fst ℂ (Fin (n+1)->ℂ) ℂ)) i
   have hQ:∀ p:(Fin (n+1)->ℂ) × ℂ,xCn p.2 (p.1∘xSu)=consMap p:=by
    intro ⟨u,v⟩;ext i;refine xCs ?_ ?_ i <;> simp[consMap]
   have kZ:XAa ℂ (fun p:(Fin (n+1)->ℂ) × ℂ=>F (xCn p.2 (p.1∘xSu))) (z,ζ):=by
    simp_rw [hQ]
    exact (hF _ (by rw[← hQ (z,ζ)];exact kf)).comp (consMap.analyticAt (z,ζ))
   have kY:XAa ℂ (fun p:(Fin (n+1)->ℂ) × ℂ=>W (p.1∘xSu) p.2) (z,ζ):=by
    have h1:XAa ℂ (fun p:(Fin (n+1)->ℂ) × ℂ=>p.2^d) (z,ζ) :=
     ((ContinuousLinearMap.snd ℂ (Fin (n+1)->ℂ) ℂ).analyticAt (z,ζ)).pow d
    have h2:XAa ℂ (fun p:(Fin (n+1)->ℂ) × ℂ =>
      ∑ k:Fin d,a k (p.1∘xSu)*p.2^(d-1-k.1)) (z,ζ):=by
     refine xAs xUv fun k _ => ?_
     have ve:XAa ℂ (fun p:(Fin (n+1)->ℂ) × ℂ=>a k (p.1∘xSu)) (z,ζ):=by
      have jD:∀ p:(Fin (n+1)->ℂ) × ℂ,p.1∘xSu=projSucc p:=by
       intro ⟨u,v⟩;ext j;simp[projSucc]
      simp_rw [jD]
      exact (hV k _ (by rw[← jD (z,ζ)];exact h7)).comp (projSucc.analyticAt (z,ζ))
     exact ve.mul (((ContinuousLinearMap.snd ℂ (Fin (n+1)->ℂ) ℂ).analyticAt (z,ζ)).pow _)
    exact h1.add h2
   have ko:XAa ℂ (fun p:(Fin (n+1)->ℂ) × ℂ=>p.2-p.1 0) (z,ζ) :=
    ((ContinuousLinearMap.snd ℂ (Fin (n+1)->ℂ) ℂ).analyticAt (z,ζ)).sub (projZero.analyticAt (z,ζ))
   have jK:ζ-z 0≠0:=by
    intro h0;have jD:ζ=z 0:=sub_eq_zero.mp h0;rw[jD] at jX;linarith [jX.1]
   exact kZ.div (kY.mul ko) (mul_ne_zero (vo _ hg ζ jX) jK)}
 have hC:∀ z∈ball (0:Fin (n+1)->ℂ) r,
   U z≠0/\F z=W (z∘xSu) (z 0)*U z:=by
  intro z hz
  have hg:z∘xSu∈ball (0:Fin n->ℂ) r:=by
   rw[mB0 hr] at hz ⊢;intro j;exact hz j.succ
  have h7:z∘xSu∈ball (0:Fin n->ℂ) h5:=xBb h4 hg
  have hB:z 0∈ball (0:ℂ) h3:=by
   rw[mB0 hr] at hz;rw[xMb,xDn,xS0];exact lt_of_lt_of_le (hz 0) (hU.trans (by linarith))
  obtain ⟨M,g,hM,hK,jr,jE,hi⟩:=jL (z∘xSu) h7
  have k8:∀ w:ℂ,W (z∘xSu) w=(M.map (fun u=>w-u)).prod :=
   hA (z∘xSu) h7 M hi
  have jO:U z=g (z 0):=by
   dsimp[U]
   have kq:∀ ζ∈sphere (0:ℂ) h3,
     F (xCn ζ (z∘xSu))/(W (z∘xSu) ζ*(ζ-z 0)) =
      (ζ-z 0)⁻¹ • g ζ:=by
    intro ζ jX;rw[jE ζ (sphere_subset_closedBall jX),← k8 ζ];have v3:W (z∘xSu) ζ≠0:=vo _ hg ζ (vp jX);simp only[smul_eq_mul];field_simp[v3]
   rw[circleIntegral.integral_congr ha.le kq]
   have jU:=Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    (f:=g) (s := ∅) countable_empty hB
    hK.continuousOn
    (fun w hw=>(hK w (xBc hw.1)).differentiableAt)
   rw[jU]
   have jS:(2*Real.pi*I:ℂ)≠0:=by simp[Real.pi_ne_zero,I_ne_zero]
   simp only[smul_eq_mul];field_simp[jS]
  rw[jO]
  have k6:xCn (z 0) (z∘xSu)=z:=by
   ext i;refine xCs ?_ ?_ i <;> simp
  refine ⟨jr (z 0) (xBc hB),?_⟩;rw[← k6,jE (z 0) (xBc hB),← k8 (z 0),k6]
 have k1:Q5 U (ball 0 r):=by
  intro x hx
  have jW:q0 x∈ball (0:Fin (n+1)->ℂ) r:=by
   simpa[xMb,xDn,qx] using hx
  have hy:x∘xSu∈ball (0:Fin n->ℝ) r:=by
   rw[mB0 hr] at hx ⊢;intro j;exact hx j.succ
  have hq:q0 (x∘xSu)∈ball (0:Fin n->ℂ) h5:=by
   rw[xMb,xDn,xS0,qx];exact lt_of_lt_of_le (by simpa[xMb,xDn] using hy) h4
  obtain ⟨M,_,_,_,_,_,hi⟩:=jL (q0 (x∘xSu)) hq
  have j8:∀ ε > 0,∃ t:ℝ,|t-x 0| < ε /\ |t| < r ∧
    (U (q0 (xCn t (x∘xSu)))).im=0:=by
   intro ε ke
   have v2 : |x 0| < r:=by
    rw[mB0 hr] at hx;simpa using hx 0
   set jY:ℝ:=min ε (r - |x 0|);have kD:0 < jY:=lt_min ke (by linarith);have kR:(Ioo (x 0-jY) (x 0+jY)).Infinite:=Set.Ioo_infinite (by linarith)
   have hZ:(Complex.ofReal ⁻¹' (M.toFinset:Set ℂ)).Finite :=
    (M.toFinset.finite_toSet).preimage (Complex.ofReal_injective.injOn)
   obtain ⟨t,jk,ks⟩:=(kR.sdiff hZ).nonempty;have hO : |t-x 0| < jY:=abs_lt.mpr ⟨by linarith [jk.1],by linarith [jk.2]⟩
   have j4 : |t| < r:=by
    have h1 : |t| ≤ |t-x 0| + |x 0| := by simpa using abs_add_le (t-x 0) (x 0)
    linarith [xMr0 ε (r - |x 0|)]
   refine ⟨t,lt_of_lt_of_le hO (xMl _ _),j4,?_⟩;let y:Fin (n+1)->ℝ:=xCn t (x∘xSu)
   have kH:y∈ball (0:Fin (n+1)->ℝ) r:=by
    rw[mB0 hr];intro i;refine xCs ?_ ?_ i
    {simpa[y] using j4}
    {intro j;rw[mB0 hr] at hy;simpa[y] using hy j}
   have kT:q0 y∈ball (0:Fin (n+1)->ℂ) r:=by
    simpa[xMb,xDn,qx] using kH
   have hW:=(hC (q0 y) kT).2
   have jT:q0 y∘xSu=q0 (x∘xSu):=by
    ext j;simp[y,q0]
   rw[jT] at hW
   have ku:W (q0 (x∘xSu)) (t:ℂ)≠0:=by
    rw[hA _ hq M hi (t:ℂ)];intro h0;obtain ⟨u,vd,v0⟩:=Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp h0);have:(t:ℂ)=u:=sub_eq_zero.mp v0;exact ks (by simp only[mem_preimage,Finset.mem_coe,Multiset.mem_toFinset,this];exact vd)
   have k9:(W (q0 (x∘xSu)) (t:ℂ)).im=0:=by
    dsimp only[W];rw[add_im,show (∑ k:Fin d,a k (q0 (x∘xSu))*(t:ℂ)^(d-1-k.1)).im = ∑ k:Fin d,(a k (q0 (x∘xSu))*(t:ℂ)^(d-1-k.1)).im from map_sum Complex.imAddGroupHom _ _]
    have h1:(((t:ℂ)^d)).im=0:=by rw[← ofReal_pow];exact ofReal_im _
    have h2 : ∑ k:Fin d,(a k (q0 (x∘xSu))*(t:ℂ)^(d-1-k.1)).im=0:=by
     refine xSz fun k _ => ?_
     rw[mul_im,j1 k (x∘xSu) (xBb h4 hy)]
     have hp:(((t:ℂ)^(d-1-k.1))).im=0:=by
      rw[← ofReal_pow];exact ofReal_im _
     rw[hp];ring
    rw[h1,h2,add_zero]
   have kI:(F (q0 y)).im=0:=j5 y (xBb hJ kH)
   have v1:q0 y 0=(t:ℂ):=by simp[y,q0]
   rw[v1] at hW
   have jw:(W (q0 (x∘xSu)) (t:ℂ)).re≠0:=by
    intro vj;exact ku (Complex.ext vj k9)
   have jt:=congrArg Complex.im hW;rw[kI,mul_im,k9,zero_mul,add_zero] at jt;exact (mul_eq_zero.mp jt.symm).resolve_left jw
  have jV:ContinuousAt (fun t:ℝ=>(U (q0 (xCn t (x∘xSu)))).im) (x 0):=by
   have h1:ContinuousAt (fun t:ℝ=>q0 (xCn t (x∘xSu))) (x 0):=by
    refine qM.continuousAt.comp ?_;refine (continuous_pi fun i => ?_).continuousAt;refine xCs ?_ ?_ i
    {simp only[xCz];exact continuous_id}
    {intro j;simp only[xCk];exact xCc}
   have hP:xCn (x 0) (x∘xSu)=x:=by
    ext i;refine xCs ?_ ?_ i <;> simp
   have kE:ContinuousAt U (q0 (xCn (x 0) (x∘xSu))):=by
    rw[hP];exact (jm (q0 x) jW).continuousAt
   exact Complex.continuous_im.continuousAt.comp
    (ContinuousAt.comp (g:=U) (f:=fun t:ℝ=>q0 (xCn t (x∘xSu))) kE h1)
  have hP:xCn (x 0) (x∘xSu)=x:=by
   ext i;refine xCs ?_ ?_ i <;> simp
  by_contra hne;have q17:0 < |(U (q0 x)).im| := abs_pos.mpr hne;obtain ⟨ε,ke,jQ⟩:=Metric.continuousAt_iff.mp jV _ q17;obtain ⟨t,hO,_,jZ⟩:=j8 ε ke;have kt:=jQ (by simpa[Real.dist_eq] using hO);rw[jZ,hP,Real.dist_eq,zero_sub,abs_neg] at kt;exact lt_irrefl _ kt
 refine ⟨r,hr,hJ,a,U,fun k=>(hV k).mono (xBb h4),fun k x hx=>j1 k x (xBb h4 hx),j3,jm,k1,fun z hz=>(hC z hz).1,fun z hz=>(hC z hz).2⟩
end N2
open scoped Topology BigOperators Manifold
open Set Filter Metric MeasureTheory
namespace N3
noncomputable def qo (t:ℝ):ℝ :=
 if t ≤ 0 then 1
 else xSt (2-t) /
  (xSt (2-t)+xSt (2-t⁻¹))
lemma zq {t:ℝ} (_ht:0 < t) :
  0 < xSt (2-t)+xSt (2-t⁻¹):=by
 by_cases h0:t ≤ 1
 {have h1:xSt (2-t)=1:=xSt.one_of_one_le (by linarith);have h2:0 ≤ xSt (2-t⁻¹):=xSt.nonneg _;linarith}
 {push Not at h0;have h3:t⁻¹ < 1:=inv_lt_one_of_one_lt₀ h0;have h1:0 ≤ xSt (2-t):=xSt.nonneg _;have h2:xSt (2-t⁻¹)=1:=xSt.one_of_one_le (by linarith);linarith}
lemma q0h {t:ℝ} (ht:t ≤ 1/2):qo t=1:=by
 unfold qo
 split_ifs with h0
 {rfl}
 {push Not at h0
  have h3:2 ≤ t⁻¹ := by
   rw[le_inv_comm₀ zero_lt_two h0];linarith
  have h1:xSt (2-t)=1:=xSt.one_of_one_le (by linarith);have h2:xSt (2-t⁻¹)=0:=xSt.zero_of_nonpos (by linarith);simp[h1,h2]}
lemma q0d {t:ℝ} (ht:2 ≤ t):qo t=0:=by
 unfold qo
 have h0:¬ t ≤ 0:=by linarith
 rw[if_neg h0];have h1:xSt (2-t)=0:=xSt.zero_of_nonpos (by linarith);simp[h1]
lemma q0I {t:ℝ} (ht:0 < t) :
  qo t+qo t⁻¹ = 1:=by
 have h2:¬ t ≤ 0:=not_le.mpr ht;have h0:0 < t⁻¹ := inv_pos.mpr ht;have h1:¬ t⁻¹ ≤ 0:=not_le.mpr h0;unfold qo;rw[if_neg h2,if_neg h1,inv_inv];have h3:=(zq ht).ne';rw[add_comm (xSt (2-t⁻¹)),← add_div,div_self h3]
lemma zu:XCd ℝ (⊤ : ℕ∞) qo:=by
 rw[contDiff_iff_contDiffAt];intro t
 by_cases ht:t < 1/2
 {have h3:qo =ᶠ[𝓝 t] fun _=>(1:ℝ):=by
   filter_upwards [isOpen_Iio.mem_nhds ht] with x hx
   exact q0h (le_of_lt hx)
  exact (contDiffAt_const (c:=(1:ℝ))).congr_of_eventuallyEq h3}
 {push Not at ht
  have h0:0 < t:=by linarith
  have h3:qo =ᶠ[𝓝 t] fun x =>
    xSt (2-x) /
     (xSt (2-x)+xSt (2-x⁻¹)):=by
   filter_upwards [isOpen_Ioi.mem_nhds h0] with x hx
   unfold qo;rw[if_neg (not_le.mpr hx)]
  refine ContDiffAt.congr_of_eventuallyEq ?_ h3
  have h1:ContDiffAt ℝ (⊤ : ℕ∞) (fun x:ℝ=>xSt (2-x)) t :=
   xSt.contDiff.contDiffAt.comp t (contDiffAt_const.sub contDiffAt_id)
  have h2:ContDiffAt ℝ (⊤ : ℕ∞) (fun x:ℝ=>xSt (2-x⁻¹)) t :=
   xSt.contDiff.contDiffAt.comp t
    (contDiffAt_const.sub (contDiffAt_id.inv h0.ne'))
  exact h1.div (h1.add h2) (zq h0).ne'}
noncomputable def qy (t:ℝ):ℝ :=
 qo t*xSt (t+1)
lemma q02:XCd ℝ (⊤ : ℕ∞) qy :=
 zu.mul (xSt.contDiff.comp (contDiff_id.add contDiff_const))
lemma q0u {t:ℝ} (ht:0 ≤ t):qy t=qo t:=by
 unfold qy;rw[xSt.one_of_one_le (by linarith),mul_one]
lemma q03:xTs qy⊆Ioo (-2:ℝ) 3:=by
 have h0:Function.support qy⊆Icc (-1:ℝ) 2:=by
  intro t ht;simp only[xMs,qy,ne_eq,mul_eq_zero,not_or] at ht;refine ⟨?_,?_⟩
  {by_contra hlt;push Not at hlt;exact ht.2 (xSt.zero_of_nonpos (by linarith))}
  {by_contra hgt;push Not at hgt;exact ht.1 (q0d hgt.le)}
 exact (closure_minimal h0 isClosed_Icc).trans fun t ⟨h1,h2⟩=>⟨by linarith,by linarith⟩
noncomputable def zf (a b t:ℝ):ℝ :=
 xSt ((t-a)/((b-a)/4)) *
 xSt ((b-t)/((b-a)/4))
lemma zE (a b:ℝ):XCd ℝ (⊤ : ℕ∞) (zf a b):=by
 unfold zf
 refine (xSt.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
  (xSt.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
lemma zM {a b t:ℝ} (h1:a < b) (h2:a+(b-a)/4 ≤ t) (h0:t ≤ b-(b-a)/4) :
  zf a b t=1:=by
 unfold zf
 have q17:0 < (b-a)/4:=by linarith
 rw[xSt.one_of_one_le ((one_le_div q17).mpr (by linarith)),
  xSt.one_of_one_le ((one_le_div q17).mpr (by linarith)),mul_one]
lemma zH {a b:ℝ} (h0:a < b):xTs (zf a b)⊆Icc a b:=by
 refine closure_minimal (fun t ht => ?_) isClosed_Icc;simp only[xMs,zf,ne_eq,mul_eq_zero,not_or] at ht
 have q17:0 < (b-a)/4:=by linarith
 refine ⟨?_,?_⟩
 {by_contra hlt;push Not at hlt;exact ht.1 (xSt.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) q17.le))}
 {by_contra hgt;push Not at hgt;exact ht.2 (xSt.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) q17.le))}
lemma zo {n:ℕ} {K:Set (Fin n->ℝ)} (hK:IsCompact K)
  {ι:Type*} (U:ι->Set (Fin n->ℝ)) (h3:∀ i,IsOpen (U i))
  (h7:K ⊆ ⋃ i,U i) :
  ∃ (s:Finset ι) (ρ:ι->(Fin n->ℝ)->ℝ),
   (∀ i,XCd ℝ (⊤ : ℕ∞) (ρ i)) ∧
   (∀ i,xTs (ρ i)⊆U i) ∧
   (∀ i,XHc (ρ i)) ∧
   (∀ x∈K,∑ i∈s,ρ i x=1):=by
 classical
 have h8:∀ x:K,∃ i:ι,∃ r:ℝ,0 < r/\closedBall x.1 r⊆U i:=by
  intro x;obtain ⟨i,hi⟩:=mem_iUnion.mp (h7 x.2);obtain ⟨R,hR,hd⟩:=xOi.mp (h3 i) x.1 hi;exact ⟨i,R/2,half_pos hR,(closedBall_subset_ball (half_lt_self hR)).trans hd⟩
 choose idx rad hrad hcl using h8
 have h1:K ⊆ ⋃ x:K,ball x.1 (rad x):=by
  intro y hy;exact mem_iUnion.mpr ⟨⟨y,hy⟩,xBs (hrad ⟨y,hy⟩)⟩
 obtain ⟨t,ht⟩:=hK.elim_finite_subcover (fun x:K=>ball x.1 (rad x))
  (fun _=>xOb) h1
 have h6:K ⊆ ⋃ x:t,ball x.1.1 (rad x.1):=by
  intro y hy;obtain ⟨x,hc,he⟩:=mem_iUnion₂.mp (ht hy);exact mem_iUnion.mpr ⟨⟨x,hc⟩,he⟩
 obtain ⟨f,h2⟩:=SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,Fin n->ℝ))
  hK.isClosed (fun x:t=>ball x.1.1 (rad x.1)) (fun _=>xOb) h6
 let s:Finset ι:=t.image idx
 let ρ:ι->(Fin n->ℝ)->ℝ:=fun i y =>
  ∑ x:t,if idx x.1=i then f x y else 0
 refine ⟨s,ρ,?_,?_,?_,?_⟩
 {intro i;refine XCd.sum fun x _ => ?_
  split_ifs
  {exact contMDiff_iff_contDiff.mp (f x).contMDiff}
  {exact contDiff_const}}
 {intro i
  have h5:Function.support (ρ i) ⊆ ⋃ x:t,if idx x.1=i then xTs (f x) else ∅ := by
   intro y hy;simp only[xMs,ρ] at hy;obtain ⟨x,_,h0⟩:=Finset.exists_ne_zero_of_sum_ne_zero hy;refine mem_iUnion.mpr ⟨x,?_⟩
   split_ifs at h0 with hxi
   {rw[if_pos hxi];exact subset_closure h0}
   {exact absurd rfl h0}
  have h9:IsClosed (⋃ x:t,if idx x.1=i then xTs (f x) else ∅) :=
   isClosed_iUnion_of_finite fun x=>by split_ifs;exact isClosed_closure;exact isClosed_empty
  refine (closure_minimal h5 h9).trans (iUnion_subset fun x => ?_)
  split_ifs with hx
  {rw[← hx];exact (h2 x).trans (xBc.trans (hcl x.1))}
  {exact empty_subset _}}
 {intro i
  have h5:Function.support (ρ i) ⊆ ⋃ x:t,closedBall x.1.1 (rad x.1):=by
   intro y hy;simp only[xMs,ρ] at hy;obtain ⟨x,_,h0⟩:=Finset.exists_ne_zero_of_sum_ne_zero hy;refine mem_iUnion.mpr ⟨x,?_⟩
   split_ifs at h0 with hxi
   {exact xBc ((h2 x) (subset_closure h0))}
   {exact absurd rfl h0}
  exact XHc.of_support_subset_isCompact
   (isCompact_iUnion fun x:t=>isCompact_closedBall x.1.1 (rad x.1)) h5}
 {intro y hy
  have ha : ∑ x:t,f x y=1:=by
   have hb:=f.sum_eq_one hy;rwa[finsum_eq_sum_of_fintype] at hb
  rw[← ha];dsimp[ρ];rw[Finset.sum_comm];refine xSc rfl fun x _ => ?_
  rw[Finset.sum_ite_eq];have h4:idx x.1∈s:=Finset.mem_image.mpr ⟨x.1,x.2,rfl⟩;simp[h4]}
lemma zX {n:ℕ} {q:Fin n->ℕ} (hq:∀ i,1 ≤ q i)
  (g:(Fin n->ℝ)->ℂ) :
  ∫ y in {y:Fin n->ℝ | ∀ i,0 < y i},g y =
   ∫ w in {w:Fin n->ℝ | ∀ i,0 < w i},
    ((∏ i:Fin n,(q i:ℝ)*w i^(q i-1)):ℝ)•g (fun i=>w i^q i):=by
 let P:Set (Fin n->ℝ):={w:Fin n->ℝ | ∀ i,0 < w i}
 let ψ:(Fin n->ℝ)->(Fin n->ℝ):=fun w i=>w i^q i
 have h0:MeasurableSet P:=by
  have ha:P=Set.univ.pi fun _:Fin n=>Ioi (0:ℝ):=by ext y;simp[P]
  rw[ha];exact MeasurableSet.univ_pi fun _=>measurableSet_Ioi
 have h5:ψ '' P=P:=by
  ext y;constructor
  {rintro ⟨w,hw,rfl⟩ i;exact pow_pos (hw i) (q i)}
  {intro hy;refine ⟨fun i=>(y i)^((q i:ℝ)⁻¹),fun i=>Real.rpow_pos_of_pos (hy i) _,?_⟩;ext i;dsimp[ψ]
   rw[← Real.rpow_natCast,← Real.rpow_mul (hy i).le,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by have:=hq i;omega)),Real.rpow_one]}
 have h6:Set.InjOn ψ P:=by
  intro h7 h8 h9 hc hh;ext i;have hi:h7 i^q i=h9 i^q i:=congrFun hh i;have hg:(q i:ℝ)≠0:=Nat.cast_ne_zero.mpr (by have:=hq i;omega);have h1:=congrArg (fun x:ℝ=>x^((q i:ℝ)⁻¹)) hi;change (h7 i^q i)^((q i:ℝ)⁻¹)=(h9 i^q i)^((q i:ℝ)⁻¹) at h1;rw[← Real.rpow_natCast,← Real.rpow_natCast,← Real.rpow_mul (h8 i).le,← Real.rpow_mul (hc i).le,mul_inv_cancel₀ hg,Real.rpow_one,Real.rpow_one] at h1;exact h1
 let hj:(Fin n->ℝ)->(Fin n->ℝ) →L[ℝ] (Fin n->ℝ):=fun w =>
  ContinuousLinearMap.pi fun i =>
   ((q i:ℝ)*w i^(q i-1))•xCp (R:=ℝ) (φ:=fun _:Fin n=>ℝ) i
 have h3:∀ w∈P,HasFDerivWithinAt ψ (hj w) P w:=by
  intro w _;refine (hasFDerivAt_pi.mpr fun i => ?_).hasFDerivWithinAt
  have h1:HasDerivAt (fun x:ℝ=>x^q i) ((q i:ℝ)*w i^(q i-1)) (w i) :=
   hasDerivAt_pow (q i) (w i)
  have h2:=h1.comp_hasFDerivAt w (xCp (R:=ℝ) (φ:=fun _:Fin n=>ℝ) i).hasFDerivAt;exact h2
 have h4:∀ w∈P,|(hj w).det| = ∏ i:Fin n,(q i:ℝ)*w i^(q i-1):=by
  intro w hw
  have hf:LinearMap.toMatrix' (hj w).toLinearMap =
    Matrix.diagonal (fun i:Fin n=>(q i:ℝ)*w i^(q i-1)):=by
   ext i j;rw[LinearMap.toMatrix'_apply]
   by_cases he:i=j
   {subst he;simp[hj]}
   {simp[hj,Matrix.diagonal_apply_ne _ he,xPn0 he]}
  have hd:(hj w).det = ∏ i:Fin n,(q i:ℝ)*w i^(q i-1):=by
   rw[ContinuousLinearMap.det,← LinearMap.det_toMatrix' (hj w).toLinearMap,hf,Matrix.det_diagonal]
  rw[hd,abs_of_nonneg (xPn fun i _=>mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (hw i).le _))]
 have hb:=xIj volume h0 h3 h6 g;rw[h5] at hb;rw[hb];refine xSi h0 fun w hw => ?_
 rw[h4 w hw]
lemma zy {n:ℕ} {r s:Fin n} (hD:r≠s)
  (g:(Fin n->ℝ)->ℂ)
  (hg:IntegrableOn g {y:Fin n->ℝ | ∀ i,0 < y i} volume) :
  ∫ y in {y:Fin n->ℝ | ∀ i,0 < y i},g y =
   (∫ z in {z:Fin n->ℝ | ∀ i,0 < z i},(z r:ℝ)•((qy (z s):ℝ)•g (xUp z s (z r*z s)))) +
   (∫ z in {z:Fin n->ℝ | ∀ i,0 < z i},
    (z s:ℝ)•((qy (z r):ℝ)•g (xUp z r (z s*z r)))):=by
 let P:Set (Fin n->ℝ):={y:Fin n->ℝ | ∀ i,0 < y i}
 have h3:MeasurableSet P:=by
  have hs:P=Set.univ.pi fun _:Fin n=>Ioi (0:ℝ):=by ext y;simp[P]
  rw[hs];exact MeasurableSet.univ_pi fun _=>measurableSet_Ioi
 let gA:(Fin n->ℝ)->ℂ:=fun y=>(qo (y s/y r):ℝ)•g y
 let gB:(Fin n->ℝ)->ℂ:=fun y=>(qo (y r/y s):ℝ)•g y
 have h4:∀ t:ℝ,|qo t| ≤ 1:=by
  intro t;unfold qo
  split_ifs with h0
  {norm_num}
  {push Not at h0;have h1:0 ≤ xSt (2-t):=xSt.nonneg _;have h2:0 ≤ xSt (2-t⁻¹):=xSt.nonneg _;have ho:=zq h0;rw[abs_of_nonneg (div_nonneg h1 ho.le),div_le_one ho];linarith}
 have he:IntegrableOn gA P volume:=by
  refine hg.norm.mono' ?_ ?_
  {have h1:AEStronglyMeasurable (fun y:Fin n->ℝ=>qo (y s/y r)) (volume.restrict P) :=
    (zu.continuous.continuousOn.comp ((xCa s).continuousOn.div (xCa r).continuousOn fun y hy=>(hy r).ne') (mapsTo_univ _ _)).aestronglyMeasurable h3
   exact h1.smul hg.aestronglyMeasurable}
  {filter_upwards [ae_restrict_mem h3] with y _
   dsimp[gA];rw[norm_mul,Complex.norm_real,xRa];exact mul_le_of_le_one_left (norm_nonneg _) (h4 _)}
 have hf:IntegrableOn gB P volume:=by
  refine hg.norm.mono' ?_ ?_
  {have h1:AEStronglyMeasurable (fun y:Fin n->ℝ=>qo (y r/y s)) (volume.restrict P) :=
    (zu.continuous.continuousOn.comp ((xCa r).continuousOn.div (xCa s).continuousOn fun y hy=>(hy s).ne') (mapsTo_univ _ _)).aestronglyMeasurable h3
   exact h1.smul hg.aestronglyMeasurable}
  {filter_upwards [ae_restrict_mem h3] with y _
   dsimp[gB];rw[norm_mul,Complex.norm_real,xRa];exact mul_le_of_le_one_left (norm_nonneg _) (h4 _)}
 have hk : ∫ y in P,g y=(∫ y in P,gA y) + ∫ y in P,gB y:=by
  rw[← integral_add he hf];refine xSi h3 fun y hy => ?_
  dsimp[gA,gB];rw[← add_mul,← ofReal_add];have q17:0 < y s/y r:=div_pos (hy s) (hy r);have hB:(y s/y r)⁻¹ = y r/y s:=inv_div _ _;rw[← hB,q0I q17,ofReal_one,one_mul]
 rw[hk]
 have h8:∀ {a b:Fin n} (hh:a≠b) (h:(Fin n->ℝ)->ℂ),
   ∫ y in P,(qo (y b/y a):ℝ)•h y =
    ∫ z in P,(z a:ℝ)•((qy (z b):ℝ)•h (xUp z b (z a*z b))):=by
  intro a b hh h
  classical
  let Φ:(Fin n->ℝ)->(Fin n->ℝ):=fun z=>xUp z b (z a*z b)
  have hc:Φ '' P=P:=by
   ext y;constructor
   {rintro ⟨z,hz,rfl⟩ j
    by_cases h5:j=b
    {subst h5;simp[Φ,mul_pos (hz a) (hz j)]}
    {simp[Φ,xUn h5,hz j]}}
   {intro hy;refine ⟨xUp y b (y b/y a),fun j => ?_,?_⟩
    {by_cases h5:j=b
     {subst h5;simp[div_pos (hy j) (hy a)]}
     {simp[xUn h5,hy j]}}
    {ext j
     by_cases h5:j=b
     {subst h5;simp[Φ,xUn hh,mul_div_cancel₀ _ (hy a).ne']}
     {simp[Φ,xUn h5]}}}
  have hd:Set.InjOn Φ P:=by
   intro hl hC hi hn hu;ext j
   by_cases h5:j=b
   {subst h5
    have ha:hl a=hi a:=by
     have:=congrFun hu a;simpa[Φ,xUn hh] using this
    have hb:hl j*hl a=hi j*hi a:=by
     have:=congrFun hu j;simpa[Φ,mul_comm] using this
    rw[ha] at hb;exact mul_right_cancel₀ (hn a).ne' hb}
   {have:=congrFun hu j;simpa[Φ,xUn h5] using this}
  let hG:(Fin n->ℝ)->(Fin n->ℝ) →L[ℝ] (Fin n->ℝ):=fun z =>
   ContinuousLinearMap.pi fun j =>
    if j=b then
     (z b)•xCp (R:=ℝ) (φ:=fun _:Fin n=>ℝ) a +
     (z a)•xCp (R:=ℝ) (φ:=fun _:Fin n=>ℝ) b
    else xCp (R:=ℝ) (φ:=fun _:Fin n=>ℝ) j
  have h6:∀ z∈P,HasFDerivWithinAt Φ (hG z) P z:=by
   intro z _;refine (hasFDerivAt_pi.mpr fun j => ?_).hasFDerivWithinAt
   by_cases h5:j=b
   {subst h5;simp only[↓reduceIte,xUs];have hF:=(xCp (R:=ℝ) (φ:=fun _:Fin n=>ℝ) a).hasFDerivAt (x:=z);have hE:=(xCp (R:=ℝ) (φ:=fun _:Fin n=>ℝ) j).hasFDerivAt (x:=z);have hp:=hF.mul hE;rw[add_comm] at hp;exact hp}
   {simp only[h5,↓reduceIte,xUn h5];exact (xCp (R:=ℝ) (φ:=fun _:Fin n=>ℝ) j).hasFDerivAt}
  have h7:∀ z∈P,|(hG z).det| = z a:=by
   intro z hz;let M:Matrix (Fin n) (Fin n) ℝ:=LinearMap.toMatrix' (hG z).toLinearMap
   have h9:∀ j,M j=if j=b then z b•xPi a 1+z a•xPi b 1 else xPi j 1:=by
    intro j;ext k;simp only[M,LinearMap.toMatrix'_apply]
    by_cases h5:j=b
    {subst h5;simp only[hG,ContinuousLinearMap.coe_coe,ContinuousLinearMap.pi_apply,↓reduceIte,add_apply,smul_apply,ContinuousLinearMap.proj_apply,xPa,Pi.smul_apply,smul_eq_mul]
     by_cases hv:k=a <;> by_cases hw:k=j <;>
      simp[hv,hw,Ne.symm,Pi.single_apply,eq_comm]}
    {simp only[hG,ContinuousLinearMap.coe_coe,ContinuousLinearMap.pi_apply,h5,↓reduceIte,ContinuousLinearMap.proj_apply];simp[Pi.single_apply,eq_comm]}
   let D:Matrix (Fin n) (Fin n) ℝ:=Matrix.diagonal (xUp (fun _=>(1:ℝ)) b (z a))
   have hq:M=D.updateRow b (D b+z b•D a):=by
    ext j k
    by_cases h5:j=b
    {subst h5;rw[h9 j,if_pos rfl,Matrix.updateRow_self];simp only[D,xPa,Pi.smul_apply,smul_eq_mul,Matrix.diagonal_apply,xUs,xUn hh]
     by_cases hv:k=a <;> by_cases hw:k=j <;>
      simp[hv,hw,Ne.symm,hh,hh.symm,add_comm]}
    {rw[h9 j,if_neg h5,Matrix.updateRow_ne h5];simp only[D,Matrix.diagonal_apply,xUn h5,Pi.single_apply,eq_comm]}
   have hx:(hG z).det=z a:=by
    rw[ContinuousLinearMap.det,← LinearMap.det_toMatrix' (hG z).toLinearMap];change M.det=z a;rw[hq,Matrix.det_updateRow_add_smul_self D hh.symm,Matrix.det_diagonal];rw[← xMp xUv _ (xFu b)]
    have hm : ∏ j∈xUv.erase b,xUp (fun _:Fin n=>(1:ℝ)) b (z a) j=1 :=
     xPo fun j hj=>xUn (xNe hj) _ _
    rw[hm,xUs,mul_one]
   rw[hx,xA0 (hz a)]
  have ht:=xIj volume h3 h6 hd
   (fun y=>(qo (y b/y a):ℝ)•h y)
  rw[hc] at ht;rw[ht];refine xSi h3 fun z hz => ?_
  rw[h7 z hz]
  have hA:Φ z b/Φ z a=z b:=by
   simp[Φ,xUn hh,mul_div_cancel_left₀ _ (hz a).ne']
  rw[hA,q0u (hz b).le]
 rw[h8 hD g,h8 hD.symm g]
end N3
open scoped Topology BigOperators
open Set Filter Metric MeasureTheory Complex
open N0 N3
namespace N4
def Q0 {n:ℕ} (F:(Fin n->ℂ)->ℂ) (U:Set (Fin n->ℝ)):Prop :=
 (∀ x∈U,XAa ℂ F (q0 x))/\Q5 F U
noncomputable def q1 {n m:ℕ} (π:(Fin n->ℂ)->(Fin m->ℂ)) (x:Fin n->ℝ):Fin m->ℝ :=
 fun i=>(π (q0 x) i).re
def Q1 {n m:ℕ} (π:(Fin n->ℂ)->(Fin m->ℂ))
  (U:Set (Fin n->ℝ)) (V:Set (Fin m->ℝ)):Prop :=
 (∀ x∈U,XAa ℂ π (q0 x)) ∧
 (∀ x∈U,∀ i:Fin m,(π (q0 x) i).im=0) ∧
 (∀ x∈U,q1 π x∈V)
lemma Q1.eq_realEmb {n m:ℕ} {π:(Fin n->ℂ)->(Fin m->ℂ)}
  {U:Set (Fin n->ℝ)} {V:Set (Fin m->ℝ)} (h0:Q1 π U V)
  {x:Fin n->ℝ} (hx:x∈U) :
  π (q0 x)=q0 (q1 π x):=by
 ext i;exact Complex.ext rfl (h0.2.1 x hx i)
lemma Q0.mono {n:ℕ} {F:(Fin n->ℂ)->ℂ} {U V:Set (Fin n->ℝ)}
  (hF:Q0 F U) (hVU:V⊆U):Q0 F V :=
 ⟨fun x hx=>hF.1 x (hVU hx),fun x hx=>hF.2 x (hVU hx)⟩
lemma Q0.q15 {n:ℕ} (c:ℝ) (U:Set (Fin n->ℝ)) :
  Q0 (fun _:Fin n->ℂ=>(c:ℂ)) U :=
 ⟨fun _ _=>xAc,fun _ _=>ofReal_im c⟩
lemma Q0.q16 {n:ℕ} (i:Fin n) (U:Set (Fin n->ℝ)) :
  Q0 (fun z:Fin n->ℂ=>z i) U :=
 ⟨fun x _=>(xCp (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i).analyticAt (q0 x),fun x _=>ofReal_im (x i)⟩
lemma Q0.add {n:ℕ} {F G:(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℝ)}
  (hF:Q0 F U) (hG:Q0 G U) :
  Q0 (fun z=>F z+G z) U :=
 ⟨fun x hx=>(hF.1 x hx).add (hG.1 x hx),
  fun x hx=>by rw[Complex.add_im,hF.2 x hx,hG.2 x hx,add_zero]⟩
lemma Q0.sub {n:ℕ} {F G:(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℝ)}
  (hF:Q0 F U) (hG:Q0 G U) :
  Q0 (fun z=>F z-G z) U :=
 ⟨fun x hx=>(hF.1 x hx).sub (hG.1 x hx),
  fun x hx=>by rw[Complex.sub_im,hF.2 x hx,hG.2 x hx,xS0]⟩
lemma Q0.neg {n:ℕ} {F:(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℝ)}
  (hF:Q0 F U) :
  Q0 (fun z => -F z) U :=
 ⟨fun x hx=>(hF.1 x hx).neg,
  fun x hx=>by rw[Complex.neg_im,hF.2 x hx,neg_zero]⟩
lemma Q0.mul {n:ℕ} {F G:(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℝ)}
  (hF:Q0 F U) (hG:Q0 G U) :
  Q0 (fun z=>F z*G z) U :=
 ⟨fun x hx=>(hF.1 x hx).mul (hG.1 x hx),
  fun x hx=>by rw[Complex.mul_im,hF.2 x hx,hG.2 x hx];ring⟩
lemma Q0.pow {n:ℕ} {F:(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℝ)}
  (hF:Q0 F U) (k:ℕ) :
  Q0 (fun z=>F z^k) U:=by
 induction k with
 | zero=>simpa using Q0.q15 1 U
 | succ k ih=>simpa[pow_succ] using ih.mul hF
lemma Q0.finsetProd {n:ℕ} {ι:Type*} (s:Finset ι)
  {F:ι->(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℝ)}
  (hF:∀ i∈s,Q0 (F i) U) :
  Q0 (fun z => ∏ i∈s,F i z) U:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using Q0.q15 1 U
 | @insert a s ha ih =>
  have h1:Q0 (F a) U:=hF a (Finset.mem_insert_self a s)
  have h2:Q0 (fun z => ∏ i∈s,F i z) U :=
   ih fun i hi=>hF i (xMi hi)
  have h0:=h1.mul h2
  have h3:(fun z => ∏ i∈insert a s,F i z)=fun z=>F a z * ∏ i∈s,F i z:=by
   ext z;exact Finset.prod_insert ha
  rwa[h3]
lemma Q0.finsetSum {n:ℕ} {ι:Type*} (s:Finset ι)
  {F:ι->(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℝ)}
  (hF:∀ i∈s,Q0 (F i) U) :
  Q0 (fun z => ∑ i∈s,F i z) U:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simpa using Q0.q15 0 U
 | @insert a s ha ih =>
  have h1:Q0 (F a) U:=hF a (Finset.mem_insert_self a s)
  have h2:Q0 (fun z => ∑ i∈s,F i z) U :=
   ih fun i hi=>hF i (xMi hi)
  have h3:=h1.add h2
  have h0:(fun z => ∑ i∈insert a s,F i z)=fun z=>F a z + ∑ i∈s,F i z:=by
   ext z;exact Finset.sum_insert ha
  rwa[h0]
lemma Q0.inv {n:ℕ} {F:(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℝ)}
  (hF:Q0 F U) (hne:∀ x∈U,F (q0 x)≠0) :
  Q0 (fun z=>(F z)⁻¹) U :=
 ⟨fun x hx=>(hF.1 x hx).inv (hne x hx),
  fun x hx=>by
   dsimp only;have him:=hF.2 x hx;have hre:F (q0 x)=((F (q0 x)).re:ℂ):=Complex.ext rfl (by simp[him]);rw[hre,← ofReal_inv]
   exact ofReal_im _⟩
lemma Q0.div {n:ℕ} {F G:(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℝ)}
  (hF:Q0 F U) (hG:Q0 G U)
  (h0:∀ x∈U,G (q0 x)≠0) :
  Q0 (fun z=>F z/G z) U:=by
 simpa[div_eq_mul_inv] using hF.mul (hG.inv h0)
lemma Q0.comp {n m:ℕ} {F:(Fin m->ℂ)->ℂ} {π:(Fin n->ℂ)->(Fin m->ℂ)}
  {U:Set (Fin n->ℝ)} {V:Set (Fin m->ℝ)}
  (hF:Q0 F V) (h0:Q1 π U V) :
  Q0 (F∘π) U:=by
 refine ⟨fun x hx => ?_,fun x hx => ?_⟩
 {have h1:=h0.eq_realEmb hx;exact (by rw[h1];exact hF.1 _ (h0.2.2 x hx):XAa ℂ F (π (q0 x))).comp (h0.1 x hx)}
 {simp only[xCd,h0.eq_realEmb hx];exact hF.2 _ (h0.2.2 x hx)}
lemma Q1.mono {n m:ℕ} {π:(Fin n->ℂ)->(Fin m->ℂ)}
  {U U':Set (Fin n->ℝ)} {V V':Set (Fin m->ℝ)}
  (hπ:Q1 π U V) (hU:U'⊆U) (hV:V⊆V') :
  Q1 π U' V' :=
 ⟨fun x hx=>hπ.1 x (hU hx),fun x hx=>hπ.2.1 x (hU hx),fun x hx=>hV (hπ.2.2 x (hU hx))⟩
lemma Q1.comp {n m k:ℕ} {h1:(Fin m->ℂ)->(Fin k->ℂ)}
  {h2:(Fin n->ℂ)->(Fin m->ℂ)}
  {U:Set (Fin n->ℝ)} {V:Set (Fin m->ℝ)} {W:Set (Fin k->ℝ)}
  (h3:Q1 h1 V W) (h0:Q1 h2 U V) :
  Q1 (h1∘h2) U W:=by
 refine ⟨fun x hx => ?_,fun x hx i => ?_,fun x hx => ?_⟩
 {have h5:=h0.eq_realEmb hx;exact (by rw[h5];exact h3.1 _ (h0.2.2 x hx):XAa ℂ h1 (h2 (q0 x))).comp (h0.1 x hx)}
 {simp only[xCd,h0.eq_realEmb hx];exact h3.2.1 _ (h0.2.2 x hx) i}
 {have h4:q1 (h1∘h2) x=q1 h1 (q1 h2 x):=by
   ext i;simp[q1,h0.eq_realEmb hx]
  rw[h4];exact h3.2.2 _ (h0.2.2 x hx)}
lemma qp {n m k:ℕ} {h1:(Fin m->ℂ)->(Fin k->ℂ)}
  {h0:(Fin n->ℂ)->(Fin m->ℂ)} {U:Set (Fin n->ℝ)} {V:Set (Fin m->ℝ)}
  (h2:Q1 h0 U V) {x:Fin n->ℝ} (hx:x∈U) :
  q1 (h1∘h0) x=q1 h1 (q1 h0 x):=by
 ext i;simp[q1,h2.eq_realEmb hx]
lemma Q1.pi {n m:ℕ} {f:Fin m->(Fin n->ℂ)->ℂ}
  {U:Set (Fin n->ℝ)} {V:Set (Fin m->ℝ)}
  (hf:∀ i,Q0 (f i) U)
  (h1:∀ x∈U,(fun i=>(f i (q0 x)).re)∈V) :
  Q1 (fun z i=>f i z) U V:=by
 classical
 refine ⟨fun x hx => ?_,fun x hx i=>(hf i).2 x hx,h1⟩
 have h0:(fun z:Fin n->ℂ=>fun i:Fin m=>f i z) =
   fun z => ∑ i:Fin m,ContinuousLinearMap.single (R:=ℂ) (φ:=fun _:Fin m=>ℂ) i (f i z):=by
  ext z j;simp[Finset.sum_apply,Pi.single_apply]
 rw[h0];refine xAs xUv fun i _ => ?_
 exact ((ContinuousLinearMap.single (R:=ℂ) (φ:=fun _:Fin m=>ℂ) i).analyticAt (f i (q0 x))).comp
  ((hf i).1 x hx)
lemma Q0.q1b {n:ℕ} {F:(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℝ)}
  (hF:Q0 F U) :
  XCdo ℝ (⊤ : ℕ∞) (fun x=>(F (q0 x)).re) U:=by
 intro x hx
 have h1:ContDiffAt ℝ (⊤ : ℕ∞) F (q0 x) :=
  ((hF.1 x hx).restrictScalars:XAa ℝ F (q0 x)).contDiffAt
 have h2:ContDiffAt ℝ (⊤ : ℕ∞) (fun y:Fin n->ℝ=>F (q0 y)) x :=
  h1.comp x q0m.contDiffAt
 exact (reCLM.contDiff.contDiffAt.comp x h2).contDiffWithinAt
lemma Q0.q1a {n:ℕ} {F:(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℝ)}
  (hF:Q0 F U) :
  XCo (fun x=>F (q0 x)) U:=fun x hx =>
 ((hF.1 x hx).continuousAt.comp qM.continuousAt).continuousWithinAt
lemma Q1.q18 {n m:ℕ} {π:(Fin n->ℂ)->(Fin m->ℂ)}
  {U:Set (Fin n->ℝ)} {V:Set (Fin m->ℝ)} (h0:Q1 π U V) :
  XCo (q1 π) U:=by
 refine continuousOn_pi.mpr fun i x hx => ?_
 have h1:ContinuousAt (fun y:Fin n->ℝ=>π (q0 y)) x :=
  (h0.1 x hx).continuousAt.comp qM.continuousAt
 exact (continuous_re.continuousAt.comp ((xCa (A:=fun _:Fin m=>ℂ) i).continuousAt.comp h1)).continuousWithinAt
lemma Q0.exists_complex_ball {n:ℕ} {F:(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℝ)}
  (hU:IsOpen U) {p:Fin n->ℝ} (hp:p∈U) (hF:Q0 F U) :
  ∃ δ > 0,ball p δ⊆U/\XAo ℂ F (ball (q0 p) δ):=by
 obtain ⟨h5,h3,h1⟩:=xOi.mp hU p hp;obtain ⟨h4,h2,h0⟩:=xEn.mp (hF.1 p hp).eventually_analyticAt;refine ⟨min h5 h4,lt_min h3 h2,(xBb (xMl _ _)).trans h1,fun z hz => ?_⟩;exact h0 (lt_of_lt_of_le (by simpa[xMb] using hz) (xMr0 _ _))
lemma Q0.q1e {n:ℕ} {F:(Fin n->ℂ)->ℂ} {U:Set (Fin n->ℝ)}
  (h2:IsOpen U) (he:IsPreconnected U) (hF:Q0 F U)
  {q:Fin n->ℝ} {ε:ℝ} (hB:0 < ε) (hq:ball q ε⊆U)
  (hk:∀ x∈ball q ε,F (q0 x)=0) :
  ∀ x∈U,F (q0 x)=0:=by
 let S:Set (Fin n->ℝ):={x∈U | F =ᶠ[𝓝 (q0 x)] 0}
 have h9:IsOpen S:=by
  rw[isOpen_iff_mem_nhds];intro x ⟨hxU,hFx⟩;obtain ⟨ho,hh,hf⟩:=xOi.mp h2 x hxU;obtain ⟨h7,hg,hc⟩:=xEn.mp hFx;refine Metric.mem_nhds_iff.mpr ⟨min ho h7,lt_min hh hg,fun y hy => ?_⟩;refine ⟨hf (xBb (xMl _ _) hy),?_⟩
  have hv:dist (q0 y) (q0 x) < h7:=by
   rw[zS];exact lt_of_lt_of_le (by simpa[xMb] using hy) (xMr0 _ _)
  refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (q0 x) h7,xOb.mem_nhds hv,fun z hz => ?_⟩;exact hc (by simpa[xMb] using hz)
 have h8:IsOpen (U \ S):=by
  rw[isOpen_iff_mem_nhds];intro x ⟨hxU,h3⟩;obtain ⟨δ,hi,hp,h1⟩:=hF.exists_complex_ball h2 hxU;refine Metric.mem_nhds_iff.mpr ⟨δ,hi,fun y hy=>⟨hp hy,fun hyS => ?_⟩⟩;obtain ⟨ρ,hn,hu⟩:=xEn.mp hyS.2
  have hJ:∃ hI > 0,ball y hI⊆ball x δ/\∀ w∈ball y hI,F (q0 w)=0:=by
   obtain ⟨hA,hl,h6⟩:=xOi.mp xOb y hy;refine ⟨min hA ρ,lt_min hl hn,(xBb (xMl _ _)).trans h6,fun w hw => ?_⟩
   have hK:dist (q0 w) (q0 y) < ρ:=by
    rw[zS];exact lt_of_lt_of_le (by simpa[xMb] using hw) (xMr0 _ _)
   exact hu hK
  obtain ⟨hI,hJ,_,hm⟩:=hJ;have h0:0 < min hI (δ-dist y x):=lt_min hJ (sub_pos.mpr hy);set hd:=min hI (δ-dist y x)
  have h4:ball (q0 y) hd⊆ball (q0 x) δ:=fun z hz=>by
   rw[xMb] at hz ⊢;have hs:=dist_triangle z (q0 y) (q0 x);rw[zS] at hs;have hH:hd ≤ δ-dist y x:=xMr0 _ _;linarith
  have ha:∀ z∈ball (q0 y) hd,F z=0 :=
   qD h0 h0 le_rfl (h1.mono h4)
    (fun w hw=>hm w (xBb (xMl _ _) hw))
  have h5:∀ z∈ball (q0 x) δ,F z=0:=by
   have hj:F =ᶠ[𝓝 (q0 y)] 0 :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (q0 y) hd,ball_mem_nhds _ h0,ha⟩
   have hC:q0 y∈ball (q0 x) δ:=by rw[xMb,zS];exact hy
   exact fun z hz=>h1.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball _ _).isPreconnected hC hj hz
  exact h3 ⟨hxU,Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (q0 x) δ,ball_mem_nhds _ hi,h5⟩⟩
 have hG:q∈S:=by
  have hD:q∈U:=hq (xBs hB);obtain ⟨δ,hi,_,h1⟩:=hF.exists_complex_ball h2 hD;set r:=min δ ε;have hr:0 < r:=lt_min hi hB
  have hb:∀ z∈ball (q0 q) δ,F z=0 :=
   qD hi hr (xMl _ _) h1
    (fun x hx=>hk x (xBb (xMr0 _ _) hx))
  exact ⟨hD,Filter.eventuallyEq_iff_exists_mem.mpr ⟨ball (q0 q) δ,ball_mem_nhds _ hi,hb⟩⟩
 intro x hx;by_contra hne;have h3:x∈U \ S:=⟨hx,fun hxS=>hne (Filter.EventuallyEq.eq_of_nhds hxS.2)⟩
 have ht:U⊆S∪(U \ S):=fun y hy=>by
  by_cases h:y∈S;exact Or.inl h;exact Or.inr ⟨hy,h⟩
 obtain ⟨y,_,hE,hv⟩:=he S (U \ S) h9 h8 ht
  ⟨q,hq (xBs hB),hG⟩ ⟨x,hx,h3⟩
 exact hv.2 hE
lemma Q0.q1l {n:ℕ} {F₁ F₂:(Fin n->ℂ)->ℂ} {p:Fin n->ℝ} {r:ℝ}
  (_hr:0 < r) (h7:Q0 F₁ (ball p r)) (h9:Q0 F₂ (ball p r))
  (hc:∀ x∈ball p r,F₁ (q0 x)*F₂ (q0 x)=0) :
  (∀ x∈ball p r,F₁ (q0 x)=0)\/(∀ x∈ball p r,F₂ (q0 x)=0):=by
 by_cases h1:∀ x∈ball p r,F₁ (q0 x)=0
 {exact Or.inl h1}
 {right;push Not at h1;obtain ⟨q,hq,hd⟩:=h1
  have h6:ContinuousAt (fun x=>F₁ (q0 x)) q :=
   h7.q1a.continuousAt (xOb.mem_nhds hq)
  obtain ⟨h8,h3,h0⟩:=xOi.mp xOb q hq;obtain ⟨ha,h4,h2⟩:=xEn.mp (h6.eventually_ne hd);set ε:=min h8 ha;have he:0 < ε:=lt_min h3 h4;have h5:ball q ε⊆ball p r:=(xBb (xMl _ _)).trans h0;refine h9.q1e xOb (convex_ball p r).isPreconnected he h5 fun x hx => ?_
  have hb:F₁ (q0 x)≠0:=by
   have hf:dist x q < ε:=by simpa[xMb] using hx
   exact h2 (lt_of_lt_of_le hf (xMr0 _ _))
  exact (mul_eq_zero.mp (hc x (h5 hx))).resolve_left hb}
def Q2 {n:ℕ} (F:(Fin n->ℂ)->ℂ) (r:ℝ):Prop :=
 ∃ (α:Fin n->ℕ) (U:(Fin n->ℂ)->ℂ),
  Q0 U (ball 0 r) ∧
  (∀ x∈ball (0:Fin n->ℝ) r,U (q0 x)≠0) ∧
  (∀ x∈ball (0:Fin n->ℝ) r,F (q0 x)=q14 α (q0 x)*U (q0 x))
lemma Q0.q14 {n:ℕ} (α:Fin n->ℕ) (U:Set (Fin n->ℝ)) :
  Q0 (q14 α) U :=
 ⟨fun x _=>ze α univ (q0 x) trivial,q0W α U⟩
lemma Q2.mono {n:ℕ} {F:(Fin n->ℂ)->ℂ} {r r':ℝ}
  (hF:Q2 F r) (h1:r' ≤ r):Q2 F r':=by
 obtain ⟨α,U,hU,h0,h2⟩:=hF;exact ⟨α,U,hU.mono (xBb h1),fun x hx=>h0 x (xBb h1 hx),fun x hx=>h2 x (xBb h1 hx)⟩
lemma Q2.of_ne_zero {n:ℕ} {F:(Fin n->ℂ)->ℂ} {r:ℝ}
  (hF:Q0 F (ball 0 r)) (hne:∀ x∈ball (0:Fin n->ℝ) r,F (q0 x)≠0) :
  Q2 F r :=
 ⟨0,F,hF,hne,fun x _=>by simp[q14]⟩
lemma Q2.q16 {n:ℕ} (i:Fin n) (r:ℝ) :
  Q2 (fun z:Fin n->ℂ=>z i) r:=by
 classical
 refine ⟨xPi i 1,fun _=>1,Q0.q15 1 _,fun _ _=>one_ne_zero,fun x _ => ?_⟩;simp only[q14,mul_one,q0];rw[← xMp xUv _ (xFu i)]
 have h0 : ∏ j∈xUv.erase i,(x j:ℂ)^(xPi i 1:Fin n->ℕ) j=1 :=
  xPo fun j hj=>by simp[xPn0 (xNe hj)]
 rw[h0,xPs0,pow_one,mul_one]
lemma Q2.mul {n:ℕ} {F₁ F₂:(Fin n->ℂ)->ℂ} {r:ℝ}
  (h8:Q2 F₁ r) (h9:Q2 F₂ r) :
  Q2 (fun z=>F₁ z*F₂ z) r:=by
 obtain ⟨h1,ha,h6,h2,h5⟩:=h8;obtain ⟨h0,hb,h7,h3,h4⟩:=h9;refine ⟨h1+h0,fun z=>ha z*hb z,h6.mul h7,fun x hx=>mul_ne_zero (h2 x hx) (h3 x hx),fun x hx => ?_⟩;dsimp only;rw[h5 x hx,h4 x hx]
 have hc:q14 (h1+h0) (q0 x)=q14 h1 (q0 x)*q14 h0 (q0 x):=by
  simp only[q14,xPa,pow_add,xPm]
 rw[hc];ring
lemma Q2.pow {n:ℕ} {F:(Fin n->ℂ)->ℂ} {r:ℝ}
  (hF:Q2 F r) (k:ℕ) :
  Q2 (fun z=>F z^k) r:=by
 induction k with
 | zero =>
  simpa using Q2.of_ne_zero (Q0.q15 1 (ball 0 r))
   (fun _ _=>one_ne_zero)
 | succ k ih=>simpa[pow_succ] using ih.mul hF
lemma Q2.finsetProd {n:ℕ} {ι:Type*} (s:Finset ι)
  {F:ι->(Fin n->ℂ)->ℂ} {r:ℝ}
  (hF:∀ i∈s,Q2 (F i) r) :
  Q2 (fun z => ∏ i∈s,F i z) r:=by
 classical
 induction s using Finset.induction_on with
 | empty =>
  simpa using Q2.of_ne_zero (Q0.q15 1 (ball 0 r))
   (fun _ _=>one_ne_zero)
 | @insert a s ha ih =>
  have h1:=hF a (Finset.mem_insert_self a s);have h2:=ih fun i hi=>hF i (xMi hi)
  have h0:(fun z => ∏ i∈insert a s,F i z)=fun z=>F a z * ∏ i∈s,F i z:=by
   ext z;exact Finset.prod_insert ha
  rw[h0];exact h1.mul h2
lemma Q2.const_sign {n:ℕ} {F:(Fin n->ℂ)->ℂ} {r:ℝ} (hr:0 < r)
  (hF:Q2 F r) :
  (∀ x∈{y:Fin n->ℝ | ∀ i,0 < y i}∩ball 0 r,0 < (F (q0 x)).re) ∨
  (∀ x∈{y:Fin n->ℝ | ∀ i,0 < y i}∩ball 0 r,(F (q0 x)).re < 0):=by
 obtain ⟨α,U,hU,h9,hd⟩:=hF
 have h2:XCo (fun x=>(U (q0 x)).re) (ball 0 r) :=
  continuous_re.comp_continuousOn hU.q1a
 have h1:∀ x∈ball (0:Fin n->ℝ) r,(U (q0 x)).re≠0:=fun x hx h0 =>
  h9 x hx (Complex.ext h0 (hU.2 x hx))
 have h6:=(convex_ball (0:Fin n->ℝ) r).isPreconnected
 have h5:(∀ x∈ball (0:Fin n->ℝ) r,0 < (U (q0 x)).re) ∨
   (∀ x∈ball (0:Fin n->ℝ) r,(U (q0 x)).re < 0):=by
  by_cases h0:0 < (U (q0 0)).re
  {left;intro x hx;by_contra hle;push Not at hle;have hf:(U (q0 x)).re < 0:=lt_of_le_of_ne hle (h1 x hx)
   have h3:IsOpen {y∈ball (0:Fin n->ℝ) r | 0 < (U (q0 y)).re}:=by
    rw[isOpen_iff_mem_nhds];intro y ⟨hy,hypos⟩
    exact Filter.inter_mem (xOb.mem_nhds hy)
     ((h2.continuousAt (xOb.mem_nhds hy)).eventually (isOpen_Ioi.mem_nhds hypos))
   have h4:IsOpen {y∈ball (0:Fin n->ℝ) r | (U (q0 y)).re < 0}:=by
    rw[isOpen_iff_mem_nhds];intro y ⟨hy,hyneg⟩
    exact Filter.inter_mem (xOb.mem_nhds hy)
     ((h2.continuousAt (xOb.mem_nhds hy)).eventually (isOpen_Iio.mem_nhds hyneg))
   have h8:ball (0:Fin n->ℝ) r ⊆
     {y∈ball 0 r | 0 < (U (q0 y)).re}∪{y∈ball 0 r | (U (q0 y)).re < 0}:=by
    intro y hy
    rcases lt_or_gt_of_ne (h1 y hy) with h | h
    {exact Or.inr ⟨hy,h⟩}
    {exact Or.inl ⟨hy,h⟩}
   obtain ⟨y,_,ha,hb⟩:=h6 _ _ h3 h4 h8
    ⟨0,xBs hr,xBs hr,h0⟩ ⟨x,hx,hx,hf⟩
   linarith [ha.2,hb.2]}
  {right;push Not at h0;have hg:(U (q0 0)).re < 0:=lt_of_le_of_ne h0 (h1 0 (xBs hr));intro x hx;by_contra hge;push Not at hge;have he:0 < (U (q0 x)).re:=lt_of_le_of_ne hge (h1 x hx).symm
   have h3:IsOpen {y∈ball (0:Fin n->ℝ) r | 0 < (U (q0 y)).re}:=by
    rw[isOpen_iff_mem_nhds];intro y ⟨hy,hypos⟩
    exact Filter.inter_mem (xOb.mem_nhds hy)
     ((h2.continuousAt (xOb.mem_nhds hy)).eventually (isOpen_Ioi.mem_nhds hypos))
   have h4:IsOpen {y∈ball (0:Fin n->ℝ) r | (U (q0 y)).re < 0}:=by
    rw[isOpen_iff_mem_nhds];intro y ⟨hy,hyneg⟩
    exact Filter.inter_mem (xOb.mem_nhds hy)
     ((h2.continuousAt (xOb.mem_nhds hy)).eventually (isOpen_Iio.mem_nhds hyneg))
   have h8:ball (0:Fin n->ℝ) r ⊆
     {y∈ball 0 r | 0 < (U (q0 y)).re}∪{y∈ball 0 r | (U (q0 y)).re < 0}:=by
    intro y hy
    rcases lt_or_gt_of_ne (h1 y hy) with h | h
    {exact Or.inr ⟨hy,h⟩}
    {exact Or.inl ⟨hy,h⟩}
   obtain ⟨y,_,ha,hb⟩:=h6 _ _ h3 h4 h8
    ⟨x,hx,hx,he⟩ ⟨0,xBs hr,xBs hr,hg⟩
   linarith [ha.2,hb.2]}
 have h7:∀ x∈ball (0:Fin n->ℝ) r,
   (F (q0 x)).re=(∏ i:Fin n,x i^α i)*(U (q0 x)).re:=by
  intro x hx;rw[hd x hx]
  have hc:q14 α (q0 x)=((∏ i:Fin n,x i^α i:ℝ):ℂ):=by
   simp[q14,q0]
  rw[hc,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,xS0]
 rcases h5 with q17 | hneg
 {left;intro x ⟨hxpos,hxball⟩;rw[h7 x hxball];exact mul_pos (xPp fun i _=>pow_pos (hxpos i) _) (q17 x hxball)}
 {right;intro x ⟨hxpos,hxball⟩;rw[h7 x hxball];exact mul_neg_of_pos_of_neg (xPp fun i _=>pow_pos (hxpos i) _) (hneg x hxball)}
lemma q0a {n:ℕ} {G:(Fin n->ℂ)->ℂ} {r ρ:ℝ}
  (hr:0 < r) (j7:0 < ρ) (j3:ρ ≤ r)
  (hG:Q0 G (ball 0 r)) (i:Fin n)
  (h7:∀ x∈ball (0:Fin n->ℝ) ρ,x i=0->G (q0 x)=0) :
  ∃ H:(Fin n->ℂ)->ℂ,Q0 H (ball 0 r) ∧
   ∀ x∈ball (0:Fin n->ℝ) r,G (q0 x)=(x i:ℂ)*H (q0 x):=by
 classical
 have h0:∀ x∈ball (0:Fin n->ℝ) r,x i=0->G (q0 x)=0:=by
  cases n with
  | zero=>exact Fin.elim0 i
  | succ m =>
   let insR:(Fin m->ℝ)->(Fin (m+1)->ℝ):=fun y=>i.insertNth (α:=fun _=>ℝ) 0 y
   let insC:(Fin m->ℂ)->(Fin (m+1)->ℂ):=fun z=>i.insertNth (α:=fun _=>ℂ) 0 z
   have hm:Q1 insC (ball 0 r) (ball 0 r):=by
    refine Q1.pi (fun j => ?_) (fun y hy => ?_)
    {by_cases hj:j=i
     {subst hj;simpa[insC,xIs] using Q0.q15 0 (ball 0 r)}
     {obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj;simpa[insC,xIa] using Q0.q16 k (ball 0 r)}}
    {rw[mB0 hr] at hy ⊢;intro j
     by_cases hj:j=i
     {subst hj;simpa[insC,xIs] using hr}
     {obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj;simpa[insC,xIa,q0] using hy k}}
   have hq:Q0 (G∘insC) (ball 0 r):=hG.comp hm
   have hi:∀ y∈ball (0:Fin m->ℝ) ρ,(G∘insC) (q0 y)=0:=by
    intro y hy
    have je:insC (q0 y)=q0 (insR y):=by
     ext j
     by_cases hj:j=i
     {subst hj;simp[insC,insR,xIs,q0]}
     {obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj;simp[insC,insR,xIa,q0]}
    simp only[xCd,je];refine h7 (insR y) ?_ (by simp[insR,xIs]);rw[mB0 j7] at hy ⊢;intro j
    by_cases hj:j=i
    {subst hj;simpa[insR,xIs] using j7}
    {obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj;simpa[insR,xIa] using hy k}
   have j5:=hq.q1e xOb (convex_ball 0 r).isPreconnected
    j7 (xBb j3) hi
   intro x hx h9;let y:Fin m->ℝ:=fun k=>x (i.succAbove k)
   have hH:y∈ball (0:Fin m->ℝ) r:=by
    rw[mB0 hr] at hx ⊢;intro k;exact hx (i.succAbove k)
   have h4:insC (q0 y)=q0 x:=by
    ext j
    by_cases hj:j=i
    {subst hj;simp[insC,xIs,q0,h9]}
    {obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj;simp[insC,xIa,q0,y]}
   have:=j5 y hH;simpa[xCd,h4] using this
 let H:(Fin n->ℂ)->ℂ:=fun z=>if z i=0 then qR i G z else G z/z i
 have hc:∀ x∈ball (0:Fin n->ℝ) r,G (q0 x)=(x i:ℂ)*H (q0 x):=by
  intro x hx
  by_cases h9:x i=0
  {simp[H,q0,h9,h0 x hx h9]}
  {have j4:(x i:ℂ)≠0:=ofReal_ne_zero.mpr h9;simp[H,q0,h9,mul_div_cancel₀ _ j4]}
 have hs:∀ x∈ball (0:Fin n->ℝ) r,XAa ℂ H (q0 x):=by
  intro x hx
  by_cases h9:x i=0
  {obtain ⟨δ,h8,j6,hf⟩:=hG.exists_complex_ball xOb hx;let Gx:(Fin n->ℂ)->ℂ:=fun w=>G (q0 x+w)
   have he:XAo ℂ Gx (ball 0 δ):=by
    intro w hw
    have j9:q0 x+w∈ball (q0 x) δ:=by
     simpa[xMb,xDn] using hw
    exact (hf _ j9).comp (xAc.add xAi)
   have hv:∀ w∈ball (0:Fin n->ℂ) δ,w i=0->Gx w=0:=by
    cases n with
    | zero=>exact Fin.elim0 i
    | succ m =>
     let insC:(Fin m->ℂ)->(Fin (m+1)->ℂ):=fun u=>i.insertNth (α:=fun _=>ℂ) 0 u
     let Lins:(Fin m->ℂ) →L[ℂ] (Fin (m+1)->ℂ) :=
      ContinuousLinearMap.pi fun j =>
       if hj:j=i then 0
       else xCp (R:=ℂ) (φ:=fun _:Fin m=>ℂ)
        (Fin.exists_succAbove_eq hj).choose
     have h4:∀ u:Fin m->ℂ,insC u=Lins u:=by
      intro u;ext j
      by_cases hj:j=i
      {subst hj;simp[insC,Lins,xIs]}
      {simp only[Lins,ContinuousLinearMap.pi_apply,hj,↓reduceDIte,ContinuousLinearMap.proj_apply];have hk:=(Fin.exists_succAbove_eq hj).choose_spec
       conv_lhs=>rw[← hk]
       simp[insC,xIa]}
     have hn:q0 (0:Fin m->ℝ)=0:=by ext k;simp[q0]
     have hd:XAo ℂ (fun u:Fin m->ℂ=>Gx (insC u)) (ball (q0 0) δ):=by
      intro u hu;rw[hn] at hu
      have jf:insC u∈ball (0:Fin (m+1)->ℂ) δ:=by
       rw[mB0 h8] at hu ⊢;intro j
       by_cases hj:j=i
       {subst hj;simpa[insC,xIs] using h8}
       {obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj;simpa[insC,xIa] using hu k}
      have hM:XAa ℂ insC u:=by
       have:insC=Lins:=funext h4;rw[this];exact Lins.analyticAt u
      exact (he _ jf).comp hM
     have h2:∀ u∈ball (0:Fin m->ℝ) δ,Gx (insC (q0 u))=0:=by
      intro u hu;let v:Fin (m+1)->ℝ:=x+i.insertNth (α:=fun _=>ℝ) 0 u
      have hK:q0 x+insC (q0 u)=q0 v:=by
       ext j
       by_cases hj:j=i
       {subst hj;simp[insC,v,xIs,q0]}
       {obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj;simp[insC,v,xIa,q0]}
      have hC:v∈ball x δ:=by
       rw[xMb,xDn]
       have hW:v-x=i.insertNth (α:=fun _=>ℝ) 0 u:=by ext j;simp[v]
       rw[hW,xPlt h8];intro j
       by_cases hj:j=i
       {subst hj;simpa[xIs] using h8}
       {obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj;rw[mB0 h8] at hu;simpa[xIa] using hu k}
      dsimp[Gx];rw[hK];exact h0 v (j6 hC) (by simp[v,xIs,h9])
     have hQ:=qD h8 h8 le_rfl hd h2;intro w hw jc;let u:Fin m->ℂ:=fun k=>w (i.succAbove k)
     have hF:u∈ball (q0 (0:Fin m->ℝ)) δ:=by
      rw[hn,mB0 h8];rw[mB0 h8] at hw;intro k;exact hw (i.succAbove k)
     have hY:insC u=w:=by
      ext j
      by_cases hj:j=i
      {subst hj;simp[insC,xIs,jc]}
      {obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj;simp[insC,xIa,u]}
     rw[← hY];exact hQ u hF
   obtain ⟨Hx,hg,hA,_⟩:=qW h8 he i hv
   have hS:H =ᶠ[𝓝 (q0 x)] fun z=>Hx (z-q0 x):=by
    filter_upwards [ball_mem_nhds (q0 x) h8] with z hz
    have hw:z-q0 x∈ball (0:Fin n->ℂ) δ:=by simpa[xMb,xDn] using hz
    have ha:(z-q0 x) i=z i:=by simp[q0,h9]
    have hV:G z=z i*Hx (z-q0 x):=by
     have:=hA (z-q0 x) hw;simpa[Gx,ha] using this
    dsimp[H]
    split_ifs with hzi
    ·
     have j8:∀ t:ℂ,xUp z i t-q0 x=xUp (z-q0 x) i t:=by
      intro t;ext j
      by_cases hj:j=i
      {subst hj;simp[q0,h9]}
      {simp[xUn hj]}
     have hN:(fun t:ℂ=>G (xUp z i t)) =ᶠ[𝓝 (0:ℂ)]
       fun t=>t*Hx (xUp (z-q0 x) i t):=by
      have h6:ContinuousAt (fun t:ℂ=>xUp z i t) 0:=by
       refine (continuous_pi fun j => ?_).continuousAt
       by_cases hj:j=i
       {subst hj;simp only[xUs];exact continuous_id}
       {simp only[xUn hj];exact xCc}
      have hP:xUp z i 0∈ball (q0 x) δ:=by
       have:xUp z i 0=z:=by rw[← hzi,Function.update_eq_self]
       rw[this];exact hz
      filter_upwards [h6.preimage_mem_nhds (xOb.mem_nhds hP)] with t ht
      have jd:xUp z i t-q0 x∈ball (0:Fin n->ℂ) δ:=by
       simpa[xMb,xDn] using ht
      have:=hA (xUp z i t-q0 x) jd;simp only[Gx,add_sub_cancel] at this;rw[j8 t,xUs] at this;exact this
     rw[zw i (hf z hz).differentiableAt,hzi,hN.deriv_eq]
     have hl:DifferentiableAt ℂ (fun t:ℂ=>Hx (xUp (z-q0 x) i t)) 0:=by
      have hh:DifferentiableAt ℂ (fun t:ℂ=>xUp (z-q0 x) i t) 0:=by
       refine differentiableAt_pi.mpr fun j => ?_
       by_cases hj:j=i
       {subst hj;simp only[xUs];exact differentiableAt_id}
       {simp[xUn hj]}
      have h3:xUp (z-q0 x) i 0=z-q0 x:=by
       rw[← hzi,← ha,Function.update_eq_self]
      exact ((hg _ (by rwa[h3])).differentiableAt).comp 0 hh
     have hL:=(hasDerivAt_id (0:ℂ)).fun_mul hl.hasDerivAt
     have h3:xUp (z-q0 x) i 0=z-q0 x:=by
      rw[← hzi,← ha,Function.update_eq_self]
     simpa[h3] using hL.deriv
    {rw[hV,mul_div_cancel_left₀ _ hzi]}
   have hB:XAa ℂ (fun z:Fin n->ℂ=>z-q0 x) (q0 x) :=
    (xAi (z:=q0 x)).sub xAc
   have hJ:q0 x-q0 x=(0:Fin n->ℂ):=sub_self _
   have hT:XAa ℂ (fun z=>Hx (z-q0 x)) (q0 x) :=
    XAa.comp (g:=Hx) (f:=fun z:Fin n->ℂ=>z-q0 x)
     (by rw[hJ];exact hg 0 (xBs h8)) hB
   exact hT.congr hS.symm}
  {have ho:q0 x i≠0:=ofReal_ne_zero.mpr h9
   have jb:H =ᶠ[𝓝 (q0 x)] fun z=>G z/z i:=by
    have h6:ContinuousAt (fun z:Fin n->ℂ=>z i) (q0 x) :=
     (xCa (A:=fun _:Fin n=>ℂ) i).continuousAt
    filter_upwards [h6.eventually_ne ho] with z hz
    simp[H,hz]
   exact ((hG.1 x hx).div ((xCp (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i).analyticAt (q0 x)) ho).congr jb.symm}
 have hD:Q5 H (ball 0 r):=by
  intro x hx
  by_cases h9:x i=0
  {have h6:ContinuousAt (fun t:ℝ=>(H (q0 (xUp x i t))).im) 0:=by
    have h1:ContinuousAt (fun t:ℝ=>q0 (xUp x i t)) 0:=by
     refine qM.continuousAt.comp (continuous_pi fun j => ?_).continuousAt
     by_cases hj:j=i
     {subst hj;simp only[xUs];exact continuous_id}
     {simp only[xUn hj];exact xCc}
    have h3:xUp x i 0=x:=by rw[← h9,Function.update_eq_self]
    have hU:ContinuousAt H (q0 (xUp x i 0)):=by
     rw[h3];exact (hs x hx).continuousAt
    exact Complex.continuous_im.continuousAt.comp
     (ContinuousAt.comp (g:=H) (f:=fun t:ℝ=>q0 (xUp x i t)) hU h1)
   have h3:xUp x i 0=x:=by rw[← h9,Function.update_eq_self]
   have j1:∀ ε > 0,∃ t:ℝ,|t| < ε/\(H (q0 (xUp x i t))).im=0:=by
    intro ε j2;obtain ⟨δ,h8,hO⟩:=xOi.mp xOb x hx;set t:ℝ:=min (ε/2) (δ/2);have hb:0 < t:=lt_min (half_pos j2) (half_pos h8);have hX:t < ε:=lt_of_le_of_lt (xMl _ _) (half_lt_self j2);have hp:t < δ:=lt_of_le_of_lt (xMr0 _ _) (half_lt_self h8)
    have h5:xUp x i t∈ball (0:Fin n->ℝ) r:=by
     refine hO ?_;rw[xMb,xDn,xPlt h8];intro j
     by_cases hj:j=i
     {subst hj;simpa[h9,xA0 hb] using hp}
     {simpa[xUn hj] using h8}
    refine ⟨t,by rwa[xA0 hb],?_⟩;have hE:=hc (xUp x i t) h5;simp only[xUs] at hE;have hZ:=congrArg Complex.im hE;rw[hG.2 _ h5,Complex.mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] at hZ;exact (mul_eq_zero.mp hZ.symm).resolve_left hb.ne'
   by_contra j4;have q17:0 < |(H (q0 x)).im| := abs_pos.mpr j4;obtain ⟨ε,j2,hR⟩:=Metric.continuousAt_iff.mp h6 _ q17;obtain ⟨t,j0,hI⟩:=j1 ε j2;have ja:=hR (by simpa[Real.dist_eq] using j0);rw[hI,h3,Real.dist_eq,zero_sub,abs_neg] at ja;exact lt_irrefl _ ja}
  {have hE:=hc x hx;have hZ:=congrArg Complex.im hE;rw[hG.2 x hx,Complex.mul_im,ofReal_re,ofReal_im,zero_mul,add_zero] at hZ;exact (mul_eq_zero.mp hZ.symm).resolve_left h9}
 exact ⟨H,⟨hs,hD⟩,hc⟩
lemma zt {n:ℕ} {G:(Fin n->ℂ)->ℂ} {r ρ:ℝ}
  (hr:0 < r) (hz:0 < ρ) (hc:ρ ≤ r)
  (hG:Q0 G (ball 0 r)) (α:Fin n->ℕ)
  (he:∃ U₀:(Fin n->ℂ)->ℂ,Q0 U₀ (ball 0 ρ)/\∀ x∈ball (0:Fin n->ℝ) ρ,G (q0 x)=q14 α (q0 x)*U₀ (q0 x)) :
  ∃ U:(Fin n->ℂ)->ℂ,Q0 U (ball 0 r) ∧
   ∀ x∈ball (0:Fin n->ℝ) r,G (q0 x)=q14 α (q0 x)*U (q0 x):=by
 suffices h:∀ d:ℕ,∀ {G:(Fin n->ℂ)->ℂ} {α:Fin n->ℕ},
   ∑ i,α i=d->Q0 G (ball 0 r) →
   (∃ U₀:(Fin n->ℂ)->ℂ,Q0 U₀ (ball 0 ρ)/\∀ x∈ball (0:Fin n->ℝ) ρ,G (q0 x)=q14 α (q0 x)*U₀ (q0 x)) →
   ∃ U:(Fin n->ℂ)->ℂ,Q0 U (ball 0 r) ∧
    ∀ x∈ball (0:Fin n->ℝ) r,G (q0 x)=q14 α (q0 x)*U (q0 x) from
  h (∑ i,α i) rfl hG he
 intro d
 induction d with
 | zero =>
  intro G α hd hG _
  have hq:∀ i,α i=0:=fun i =>
   Nat.eq_zero_of_le_zero ((xSl (fun _ _=>Nat.zero_le _) (xFu i)).trans hd.le)
  refine ⟨G,hG,fun x _ => ?_⟩;simp[q14,hq]
 | succ d ih =>
  intro G α hd hG ⟨U₀,hU₀,hG_loc⟩
  have ha:∃ i:Fin n,0 < α i:=by
   by_contra hall;push Not at hall;have : ∑ i:Fin n,α i=0:=xSz fun i _=>Nat.eq_zero_of_le_zero (hall i)
   omega
  obtain ⟨i,hi⟩:=ha
  have h5:∀ x∈ball (0:Fin n->ℝ) ρ,x i=0->G (q0 x)=0:=by
   intro x hx hb;rw[hG_loc x hx]
   have hn:q14 α (q0 x)=0:=by
    unfold q14;exact Finset.prod_eq_zero (xFu i) (by simp[q0,hb,zero_pow hi.ne'])
   rw[hn,zero_mul]
  obtain ⟨H,hH,hu⟩:=q0a hr hz hc hG i h5
  classical
  let hA:Fin n->ℕ:=xUp α i (α i-1)
  have h9 : ∑ j,hA j=d:=by
   rw[← xAe xUv α (xFu i)] at hd;rw[← xAe xUv hA (xFu i)]
   have h3 : ∑ j∈xUv.erase i,hA j = ∑ j∈xUv.erase i,α j :=
    xSc rfl fun j hj=>xUn (xNe hj) _ _
   rw[h3];dsimp only[hA];rw[xUs];omega
  have h0:∀ x:Fin n->ℝ,q14 α (q0 x)=(x i:ℂ)*q14 hA (q0 x):=by
   intro x;unfold q14;rw[← xMp xUv _ (xFu i),← xMp xUv (fun j=>(q0 x j)^hA j) (xFu i)]
   have h3 : ∏ j∈xUv.erase i,(q0 x j)^hA j =
     ∏ j∈xUv.erase i,(q0 x j)^α j :=
    xPc rfl fun j hj=>by
     dsimp only[hA];rw[xUn (xNe hj)]
   rw[h3,q0b];dsimp only[hA];rw[xUs]
   have hp:(x i:ℂ)^α i=(x i:ℂ)*(x i:ℂ)^(α i-1):=by
    rw[← pow_succ',Nat.sub_add_cancel hi]
   rw[hp,mul_assoc]
  have hh:∀ x∈ball (0:Fin n->ℝ) ρ,H (q0 x)=q14 hA (q0 x)*U₀ (q0 x):=by
   have h6:∀ x∈ball (0:Fin n->ℝ) ρ,x i≠0 →
     H (q0 x)=q14 hA (q0 x)*U₀ (q0 x):=by
    intro x hx hb;have h1:=hu x (xBb hc hx);rw[hG_loc x hx,h0 x,mul_assoc] at h1;exact (mul_left_cancel₀ (ofReal_ne_zero.mpr hb) h1).symm
   intro x hx
   by_cases hb:x i=0
   {have hl:ContinuousAt (fun t:ℝ=>H (q0 (xUp x i t)) -
       q14 hA (q0 (xUp x i t))*U₀ (q0 (xUp x i t))) 0:=by
     have h1:ContinuousAt (fun t:ℝ=>xUp x i t) 0:=by
      refine (continuous_pi fun j => ?_).continuousAt
      by_cases hj:j=i
      {subst hj;simp only[xUs];exact continuous_id}
      {simp only[xUn hj];exact xCc}
     have h4:xUp x i 0=x:=by rw[← hb,Function.update_eq_self]
     have ho:ContinuousAt (fun y=>H (q0 y)) (xUp x i 0):=by
      rw[h4];exact hH.q1a.continuousAt (xOb.mem_nhds (xBb hc hx))
     have hs:ContinuousAt (fun y=>q14 hA (q0 y)*U₀ (q0 y)) (xUp x i 0):=by
      rw[h4]
      exact ((Q0.q14 hA (ball 0 ρ)).mul hU₀).q1a.continuousAt
       (xOb.mem_nhds hx)
     exact (ho.comp h1).sub (hs.comp h1)
    have h4:xUp x i 0=x:=by rw[← hb,Function.update_eq_self]
    by_contra hne
    have q17:0 < ‖H (q0 x)-q14 hA (q0 x)*U₀ (q0 x)‖ :=
     norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨ε,hv,hg⟩:=Metric.continuousAt_iff.mp hl _ q17;obtain ⟨δ,hm,hf⟩:=xOi.mp xOb x hx;set t:ℝ:=min (ε/2) (δ/2);have h2:0 < t:=lt_min (half_pos hv) (half_pos hm);have h7:t < ε:=lt_of_le_of_lt (xMl _ _) (half_lt_self hv);have h8:t < δ:=lt_of_le_of_lt (xMr0 _ _) (half_lt_self hm)
    have ht:xUp x i t∈ball (0:Fin n->ℝ) ρ:=by
     refine hf ?_;rw[xMb,xDn,xPlt hm];intro j;by_cases hj:j=i
     {subst hj;simpa[hb,xA0 h2] using h8}
     {simpa[xUn hj] using hm}
    have hk:=h6 (xUp x i t) ht (by simpa using h2.ne');have hw:=hg (by rw[Real.dist_eq,xS0,xA0 h2];exact h7);rw[hk,sub_self,h4,dist_zero_left] at hw;exact lt_irrefl _ hw}
   {exact h6 x hx hb}
  obtain ⟨U,hU,hy⟩:=ih h9 hH ⟨U₀,hU₀,hh⟩;refine ⟨U,hU,fun x hx => ?_⟩;rw[hu x hx,hy x hx,h0 x,mul_assoc]
theorem Q2.q1f {n:ℕ} {F₁ F₂:(Fin n->ℂ)->ℂ} {r:ℝ} (hr:0 < r)
  (ho:Q0 F₁ (ball 0 r)) (hq:Q0 F₂ (ball 0 r))
  (hY:Q2 (fun z=>F₁ z*F₂ z) r) :
  Q2 F₁ r/\Q2 F₂ r:=by
 obtain ⟨α,U,hU,hG,hF⟩:=hY;obtain ⟨hO,hK,hT,hv⟩:=ho.exists_complex_ball xOb (xBs hr);obtain ⟨hP,hI,hW,hw⟩:=hq.exists_complex_ball xOb (xBs hr);obtain ⟨hQ,hM,hV,hZ⟩:=hU.exists_complex_ball xOb (xBs hr)
 obtain ⟨hR,hH,hl⟩:=xEn.mp
  ((hU.1 0 (xBs hr)).continuousAt.eventually_ne (hG 0 (xBs hr)))
 set ρ:ℝ:=min (min hO hP) (min hQ (min hR r));have hS:0 < ρ:=lt_min (lt_min hK hI) (lt_min hM (lt_min hH hr));have h3:ρ ≤ r:=(xMr0 _ _).trans ((xMr0 _ _).trans (xMr0 _ _))
 have ha:XAo ℂ F₁ (ball 0 ρ):=by
  have:q0 (0:Fin n->ℝ)=0:=by ext i;simp[q0]
  rw[← this];exact hv.mono (xBb ((xMl _ _).trans (xMl _ _)))
 have hc:XAo ℂ F₂ (ball 0 ρ):=by
  have:q0 (0:Fin n->ℝ)=0:=by ext i;simp[q0]
  rw[← this];exact hw.mono (xBb ((xMl _ _).trans (xMr0 _ _)))
 have hD:XAo ℂ U (ball 0 ρ):=by
  have:q0 (0:Fin n->ℝ)=0:=by ext i;simp[q0]
  rw[← this];exact hZ.mono (xBb ((xMr0 _ _).trans (xMl _ _)))
 have hp:∀ z∈ball (0:Fin n->ℂ) ρ,U z≠0:=fun z hz=>by
  have h0:q0 (0:Fin n->ℝ)=0:=by ext i;simp[q0]
  have j0:dist z (q0 0) < ρ:=by rw[h0];exact hz
  exact hl (lt_of_lt_of_le j0 ((xMr0 _ _).trans ((xMr0 _ _).trans (xMl _ _))))
 have hA:∀ z∈ball (0:Fin n->ℂ) ρ,F₁ z*F₂ z=q14 α z*U z:=by
  have ht:XAo ℂ (fun z=>F₁ z*F₂ z-q14 α z*U z) (ball (q0 0) ρ):=by
   have:q0 (0:Fin n->ℝ)=0:=by ext i;simp[q0]
   rw[this];exact (ha.mul hc).sub ((ze α _).mul hD)
  have hX:=qD hS hS le_rfl ht fun x hx =>
   sub_eq_zero.mpr (hF x (xBb h3 hx))
  intro z hz
  have:q0 (0:Fin n->ℝ)=0:=by ext i;simp[q0]
  exact sub_eq_zero.mp (hX z (by rwa[this]))
 obtain ⟨hh,hg,hj,hk,hy,h8,h9,_,_,hn,hm,h7,h6⟩ :=
  q0D hS ha hc hD hp hA
   (fun x hx=>ho.2 x (xBb h3 hx))
   (fun x hx=>hq.2 x (xBb h3 hx))
 have hd:Q0 hj (ball 0 ρ) :=
  ⟨fun x hx=>h8 (q0 x) (by simpa[xMb,xDn,qx] using hx),h7⟩
 have hb:Q0 hk (ball 0 ρ) :=
  ⟨fun x hx=>h9 (q0 x) (by simpa[xMb,xDn,qx] using hx),h6⟩
 obtain ⟨he,hE,h4⟩:=zt hr hS h3 ho hh
  ⟨hj,hd,fun x hx=>hn (q0 x) (by simpa[xMb,xDn,qx] using hx)⟩
 obtain ⟨hf,hB,h5⟩:=zt hr hS h3 hq hg
  ⟨hk,hb,fun x hx=>hm (q0 x) (by simpa[xMb,xDn,qx] using hx)⟩
 have hC:∀ x∈ball (0:Fin n->ℝ) r,he (q0 x)*hf (q0 x)=U (q0 x):=by
  have ht:Q0 (fun z=>he z*hf z-U z) (ball 0 r):=(hE.mul hB).sub hU;let q:Fin n->ℝ:=fun _=>r/2
  have hs:ball q (r/4)⊆ball (0:Fin n->ℝ) r:=by
   intro x hx;rw[xMb,xDn,xPlt (by linarith)] at hx;rw[mB0 hr];intro i;have hi:=hx i;simp only[xPb,xRa,q] at hi ⊢;rw[abs_lt] at hi ⊢;exact ⟨by linarith,by linarith⟩
  have hN:∀ x∈ball q (r/4),(he (q0 x)*hf (q0 x)-U (q0 x))=0:=by
   intro x hx;have hL:x∈ball (0:Fin n->ℝ) r:=hs hx
   have hJ:q14 α (q0 x)≠0:=by
    unfold q14;rw[Finset.prod_ne_zero_iff];intro i _;refine pow_ne_zero _ (ofReal_ne_zero.mpr ?_);rw[xMb,xDn,xPlt (by linarith)] at hx;have hi:=hx i;simp only[xPb,xRa,q,abs_lt] at hi;linarith
   have h1:=hF x hL;dsimp only at h1;rw[h4 x hL,h5 x hL] at h1
   have hu:q14 hh (q0 x)*q14 hg (q0 x)=q14 α (q0 x):=by
    rw[← hy];simp only[q14,xPa,pow_add,xPm]
   have h2:q14 α (q0 x)*(he (q0 x)*hf (q0 x))=q14 α (q0 x)*U (q0 x):=by
    calc q14 α (q0 x)*(he (q0 x)*hf (q0 x))
        = (q14 hh (q0 x)*he (q0 x))*(q14 hg (q0 x)*hf (q0 x)):=by
          rw[← hu];ring
      _=q14 α (q0 x)*U (q0 x):=h1
   exact sub_eq_zero.mpr (mul_left_cancel₀ hJ h2)
  intro x hx
  exact sub_eq_zero.mp (ht.q1e xOb (convex_ball 0 r).isPreconnected
   (by linarith) hs hN x hx)
 refine ⟨⟨hh,he,hE,fun x hx h0 => ?_,h4⟩,⟨hg,hf,hB,fun x hx h0 => ?_,h5⟩⟩
 {have:=hC x hx;rw[h0,zero_mul] at this;exact hG x hx this.symm}
 {have:=hC x hx;rw[h0,mul_zero] at this;exact hG x hx this.symm}
lemma Q2.q1c {n:ℕ} {ι:Type*} (s:Finset ι)
  {F:ι->(Fin n->ℂ)->ℂ} {r:ℝ} (hr:0 < r)
  (hF:∀ i∈s,Q0 (F i) (ball 0 r))
  (h0:Q2 (fun z => ∏ i∈s,F i z) r) :
  ∀ i∈s,Q2 (F i) r:=by
 classical
 intro i hi
 have h1:(fun z => ∏ j∈s,F j z)=fun z=>F i z * ∏ j∈s.erase i,F j z:=by
  ext z;exact (xMp s (fun j=>F j z) hi).symm
 rw[h1] at h0;exact (h0.q1f hr (hF i hi) (Q0.finsetProd (s.erase i) fun j hj=>hF j (Finset.mem_of_mem_erase hj))).1
lemma Q2.q1k {n:ℕ} {r:ℝ} (hr:0 < r)
  {α₁ α₂:Fin n->ℕ} {U₁ U₂:(Fin n->ℂ)->ℂ}
  (hc:Q0 U₁ (ball 0 r)) (hb:Q0 U₂ (ball 0 r))
  (h4:∀ x∈ball (0:Fin n->ℝ) r,U₁ (q0 x)≠0)
  (ha:∀ x∈ball (0:Fin n->ℝ) r,U₂ (q0 x)≠0)
  (hn:∀ x∈ball (0:Fin n->ℝ) r,q14 α₁ (q0 x)*U₁ (q0 x)=q14 α₂ (q0 x)*U₂ (q0 x)) :
  α₁=α₂:=by
 classical
 ext i;by_contra hne
 wlog hlt:α₁ i < α₂ i generalizing α₁ α₂ U₁ U₂
 {exact this hb hc ha h4 (fun x hx=>(hn x hx).symm) (Ne.symm hne) (by omega)}
 let base:Fin n->ℝ:=xUp (fun _=>r/2) i 0
 have h0:base∈ball (0:Fin n->ℝ) r:=by
  rw[mB0 hr];intro j;by_cases hj:j=i
  {subst hj;simpa[base] using hr}
  {simp[base,xUn hj,xA0 hr];linarith}
 have h9:ContinuousAt (fun t:ℝ=>xUp base i t) 0:=by
  refine (continuous_pi fun j => ?_).continuousAt
  by_cases hj:j=i
  {subst hj;simp only[xUs];exact continuous_id}
  {simp only[xUn hj];exact xCc}
 have h5:xUp base i 0=base:=by simp[base]
 have he:ContinuousAt (fun t:ℝ =>
   (∏ j∈xUv.erase i,((r/2:ℝ):ℂ)^α₁ j)*U₁ (q0 (xUp base i t))) 0:=by
  have h7:ContinuousAt (fun y=>U₁ (q0 y)) (xUp base i 0):=by
   rw[h5];exact hc.q1a.continuousAt (xOb.mem_nhds h0)
  exact continuousAt_const.mul
   (ContinuousAt.comp (g:=fun y=>U₁ (q0 y)) (f:=fun t=>xUp base i t) h7 h9)
 have hd:ContinuousAt (fun t:ℝ=>(t:ℂ)^(α₂ i-α₁ i) *
    ((∏ j∈xUv.erase i,((r/2:ℝ):ℂ)^α₂ j)*U₂ (q0 (xUp base i t)))) 0:=by
  have h8:ContinuousAt (fun y=>U₂ (q0 y)) (xUp base i 0):=by
   rw[h5];exact hb.q1a.continuousAt (xOb.mem_nhds h0)
  exact (Complex.continuous_ofReal.continuousAt.pow _).mul
   (continuousAt_const.mul (ContinuousAt.comp (g:=fun y=>U₂ (q0 y)) (f:=fun t=>xUp base i t) h8 h9))
 have ho:(fun t:ℝ=>(∏ j∈xUv.erase i,((r/2:ℝ):ℂ)^α₁ j)*U₁ (q0 (xUp base i t))) =ᶠ[𝓝[>] (0:ℝ)]
   fun t:ℝ =>
   (t:ℂ)^(α₂ i-α₁ i) *
    ((∏ j∈xUv.erase i,((r/2:ℝ):ℂ)^α₂ j)*U₂ (q0 (xUp base i t))):=by
  have hl:Ioo 0 (r/2) ∈ 𝓝[>] (0:ℝ):=by
   rw[mem_nhdsWithin];exact ⟨Iio (r/2),isOpen_Iio,half_pos hr,fun t ⟨h1,h2⟩=>⟨h2,h1⟩⟩
  filter_upwards [hl] with t ⟨ht0,htr⟩
  have hm:xUp base i t∈ball (0:Fin n->ℝ) r:=by
   rw[mB0 hr];intro j;by_cases hj:j=i
   {subst hj;simp[xA0 ht0];linarith}
   {simp[base,xUn hj,xA0 hr];linarith}
  have h6:∀ α:Fin n->ℕ,q14 α (q0 (xUp base i t)) =
    (t:ℂ)^α i * ∏ j∈xUv.erase i,((r/2:ℝ):ℂ)^α j:=by
   intro α;unfold q14;rw[← xMp xUv _ (xFu i)];simp only[q0,xUs];congr 1;refine xPc rfl fun j hj => ?_
   simp[base,xUn (xNe hj)]
  have hf:=hn (xUp base i t) hm;rw[h6 α₁,h6 α₂] at hf
  have hk:(t:ℂ)^α₂ i=(t:ℂ)^α₁ i*(t:ℂ)^(α₂ i-α₁ i):=by
   rw[← pow_add,Nat.add_sub_of_le hlt.le]
  rw[hk] at hf;have hh:(t:ℂ)^α₁ i≠0:=pow_ne_zero _ (ofReal_ne_zero.mpr ht0.ne');exact mul_left_cancel₀ hh (by linear_combination hf)
 have h3:=tendsto_nhds_unique
  (he.tendsto.mono_left nhdsWithin_le_nhds)
  ((hd.tendsto.mono_left nhdsWithin_le_nhds).congr' ho.symm)
 have hg:xUp base i 0=base:=by simp[base]
 rw[hg,ofReal_zero,zero_pow (by omega),zero_mul] at h3
 have hi:(∏ j∈xUv.erase i,((r/2:ℝ):ℂ)^α₁ j)*U₁ (q0 base)≠0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _=>pow_ne_zero _ (ofReal_ne_zero.mpr (half_pos hr).ne')) (h4 base h0)
 exact hi h3
end N4
open scoped Topology BigOperators
open Set Filter Metric MeasureTheory Complex
namespace N9
def Q6 {n:ℕ} (R:ℝ) (ψ:(Fin n->ℝ)->ℂ) (A:ℂ->(Fin n->ℝ)->ℂ):Prop :=
 ∃ (d:ℕ) (c:Fin d->(Fin n->ℝ)->ℂ),
  (∀ k,XCd ℝ (⊤ : ℕ∞) (c k)) ∧
  (∀ k,xTs (c k)⊆ball (0:Fin n->ℝ) R) ∧
  (∀ s y,A s y=Complex.exp (s*ψ y) * ∑ k:Fin d,s^k.1*c k y)
lemma Q6.eq_zero_of_not_mem_ball {n:ℕ} {R:ℝ} {ψ:(Fin n->ℝ)->ℂ}
  {A:ℂ->(Fin n->ℝ)->ℂ} (hA:Q6 R ψ A) {s:ℂ} {y:Fin n->ℝ}
  (hy:y ∉ ball (0:Fin n->ℝ) R):A s y=0:=by
 obtain ⟨d,c,_,h0,h3⟩:=hA;rw[h3]
 have h2 : ∑ k:Fin d,s^k.1*c k y=0:=by
  refine xSz fun k _ => ?_
  have h1:y ∉ xTs (c k):=fun h=>hy (h0 k h)
  rw[xNt h1,mul_zero]
 rw[h2,mul_zero]
lemma Q6.contDiff_y {n:ℕ} {R:ℝ} {ψ:(Fin n->ℝ)->ℂ}
  {A:ℂ->(Fin n->ℝ)->ℂ} (h2:XCd ℝ (⊤ : ℕ∞) ψ) (hA:Q6 R ψ A) (s:ℂ) :
  XCd ℝ (⊤ : ℕ∞) (A s):=by
 obtain ⟨d,c,hc,_,h1⟩:=hA
 have h0:A s=fun y=>Complex.exp (s*ψ y) * ∑ k:Fin d,s^k.1*c k y :=
  funext (h1 s)
 rw[h0];refine (Complex.contDiff_exp.comp (contDiff_const.mul h2)).mul ?_;exact XCd.sum fun k _=>contDiff_const.mul (hc k)
lemma q04 {n:ℕ} {f:(Fin n->ℝ)->ℂ} (v:Fin n->ℝ) :
  xTs (fun y=>fderiv ℝ f y v)⊆xTs f:=by
 refine closure_minimal ?_ isClosed_closure;intro y hy;by_contra hnot;have h1:IsOpen (xTs f)ᶜ := isClosed_closure.isOpen_compl
 have h2:f =ᶠ[𝓝 y] 0:=by
  filter_upwards [h1.mem_nhds hnot] with x hx
  exact xNt hx
 have h0:fderiv ℝ f y=0:=by
  rw[h2.fderiv_eq];simp
 simp[xMs,h0] at hy
lemma Q6.neg_partialDeriv {n:ℕ} {R:ℝ} {ψ:(Fin n->ℝ)->ℂ}
  {A:ℂ->(Fin n->ℝ)->ℂ} (hh:XCd ℝ (⊤ : ℕ∞) ψ) (hA:Q6 R ψ A) (i:Fin n) :
  Q6 R ψ (fun s y => -(fderiv ℝ (A s) y (xPi i 1))):=by
 obtain ⟨d,c,hc,h0,hi⟩:=hA;let v:Fin n->ℝ:=xPi i 1;let h8:(Fin n->ℝ)->ℂ:=fun y=>fderiv ℝ ψ y v
 have he:XCd ℝ (⊤ : ℕ∞) h8 :=
  (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp (hh.fderiv_right (by simp))
 let dc:Fin d->(Fin n->ℝ)->ℂ:=fun k y=>fderiv ℝ (c k) y v
 have hj:∀ k,XCd ℝ (⊤ : ℕ∞) (dc k):=fun k =>
  (ContinuousLinearMap.apply ℝ ℂ v).contDiff.comp ((hc k).fderiv_right (by simp))
 let c':Fin (d+1)->(Fin n->ℝ)->ℂ:=fun j y =>
  (if h1:j.1 < d then -(dc ⟨j.1,h1⟩ y) else 0) +
  (if h2:0 < j.1 then -(h8 y*c ⟨j.1-1,by omega⟩ y) else 0)
 refine ⟨d+1,c',?_,?_,?_⟩
 {intro j;refine XCd.add ?_ ?_
  {split_ifs with h1
   {exact (hj ⟨j.1,h1⟩).neg}
   {exact contDiff_const}}
  {split_ifs with h2
   {exact (he.mul (hc ⟨j.1-1,by omega⟩)).neg}
   {exact contDiff_const}}}
 {intro j;refine (tsupport_add _ _).trans (Set.union_subset ?_ ?_)
  {split_ifs with h1
   {refine (tsupport_neg _).subset.trans ((q04 v).trans (h0 _))}
   {simp}}
  {split_ifs with h2
   {refine (tsupport_neg _).subset.trans ?_
    have ha:xTs (fun y=>h8 y*c ⟨j.1-1,by omega⟩ y) ⊆
      xTs (c ⟨j.1-1,by omega⟩) :=
     tsupport_mul_subset_right
    exact ha.trans (h0 _)}
   {simp}}}
 {intro s y;change -(fderiv ℝ (A s) y (xPi i 1))=_
  have hg:A s=fun x=>Complex.exp (s*ψ x) * ∑ k:Fin d,s^k.1*c k x :=
   funext (hi s)
  rw[hg]
  have h1:HasFDerivAt (fun x=>Complex.exp (s*ψ x))
    ((Complex.exp (s*ψ y)*s)•fderiv ℝ ψ y) y:=by
   have hf:HasFDerivAt ψ (fderiv ℝ ψ y) y:=(hh.differentiable (by simp) y).hasFDerivAt;have hd:HasFDerivAt (fun x=>s*ψ x) (s•fderiv ℝ ψ y) y:=hf.const_mul s
   have hb:HasFDerivAt Complex.exp
     (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (s*ψ y))) (s*ψ y) :=
    (Complex.hasDerivAt_exp (s*ψ y)).hasFDerivAt
   have h4:=(hb.restrictScalars ℝ).comp y hd
   have h9:(Complex.exp (s*ψ y)*s)•fderiv ℝ ψ y =
     (ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (s*ψ y))).restrictScalars ℝ ∘L
      (s•fderiv ℝ ψ y):=by
    ext w;simp only[ContinuousLinearMap.comp_apply,smul_apply,smul_eq_mul]
    change Complex.exp (s*ψ y)*s*fderiv ℝ ψ y w =
     ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (s*ψ y)) (s*fderiv ℝ ψ y w)
    simp only[ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul];ring
   rw[h9];exact h4
  have h2:HasFDerivAt (fun x => ∑ k:Fin d,s^k.1*c k x)
    (∑ k:Fin d,s^k.1•fderiv ℝ (c k) y) y:=by
   refine HasFDerivAt.fun_sum fun k _ => ?_
   exact ((hc k).differentiable (by simp) y).hasFDerivAt.const_mul (s^k.1)
  have h6:HasFDerivAt (fun x=>Complex.exp (s*ψ x) * ∑ k:Fin d,s^k.1*c k x)
    (Complex.exp (s*ψ y)•(∑ k:Fin d,s^k.1•fderiv ℝ (c k) y)+(∑ k:Fin d,s^k.1*c k y)•((Complex.exp (s*ψ y)*s)•fderiv ℝ ψ y)) y :=
   h1.mul h2
  rw[h6.fderiv];simp only[add_apply,smul_apply,sum_apply,smul_eq_mul];dsimp only[c',h8,dc,v]
  have h5 : ∑ j:Fin (d+1),s^j.1*(if h1:j.1 < d then -(fderiv ℝ (c ⟨j.1,h1⟩) y (xPi i 1)) else 0) =
    ∑ k:Fin d,s^k.1 * -(fderiv ℝ (c k) y (xPi i 1)):=by
   rw[Fin.sum_univ_castSucc]
   have h7:¬ (Fin.last d:Fin (d+1)).1 < d:=by simp
   simp only[h7,↓reduceDIte,mul_zero,add_zero];refine xSc rfl fun k _ => ?_
   simp[k.2]
  have h3 : ∑ j:Fin (d+1),s^j.1*(if h2:0 < j.1 then -(fderiv ℝ ψ y (xPi i 1)*c ⟨j.1-1,by omega⟩ y) else 0) =
    ∑ k:Fin d,s^(k.1+1) * -(fderiv ℝ ψ y (xPi i 1)*c k y):=by
   rw[xSv];simp only[Fin.val_zero,lt_self_iff_false,↓reduceDIte,mul_zero,zero_add];refine xSc rfl fun k _ => ?_
   simp
  simp_rw [mul_add]
  rw[xSa,h5,h3,mul_add,neg_add,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,← Finset.sum_neg_distrib,← Finset.sum_neg_distrib];congr 1
  {refine xSc rfl fun k _=>by ring}
  {refine xSc rfl fun k _=>by rw[pow_succ'];ring}}
lemma q12 {R:ℝ} (hR:0 < R) {α:ℂ} (hI:0 ≤ α.re)
  {u:ℝ->ℂ} (hu:XCd ℝ (⊤ : ℕ∞) u) (hK:u R=0) :
  (α+1) * ∫ t in Ioo 0 R,(t:ℂ)^α*u t =
   ∫ t in Ioo 0 R,(t:ℂ)^(α+1)*(-(deriv u t)):=by
 have hD:1 ≤ (α+1).re:=by simp;linarith
 have hE:α+1≠0:=by
  intro h0;have:=congrArg Complex.re h0;simp at this;linarith
 have hl : ∫ t in Ioo 0 R,(t:ℂ)^α*u t = ∫ t in (0:ℝ)..R,(t:ℂ)^α*u t:=by
  rw[intervalIntegral.integral_of_le hR.le,MeasureTheory.integral_Ioc_eq_integral_Ioo]
 have hn : ∫ t in Ioo 0 R,(t:ℂ)^(α+1)*(-(deriv u t)) =
   ∫ t in (0:ℝ)..R,(t:ℂ)^(α+1)*(-(deriv u t)):=by
  rw[intervalIntegral.integral_of_le hR.le,MeasureTheory.integral_Ioc_eq_integral_Ioo]
 rw[hl,hn];have h5:Continuous u:=hu.continuous
 have h4:Continuous (deriv u):=by
  have hF:deriv u=fun t=>fderiv ℝ u t 1:=by
   ext t;rw[(hu.differentiable (by simp) t).hasDerivAt.hasFDerivAt.fderiv];simp
  rw[hF];exact (ContinuousLinearMap.apply ℝ ℂ (1:ℝ)).continuous.comp (hu.continuous_fderiv (by simp))
 obtain ⟨hm,hz⟩:=isCompact_Icc.exists_bound_of_continuousOn (h5.continuousOn (s:=Icc 0 R));obtain ⟨ho,hC⟩:=isCompact_Icc.exists_bound_of_continuousOn (h4.continuousOn (s:=Icc 0 R))
 have h3:∀ {t:ℝ} (ht:0 < t) {β:ℂ},0 ≤ β.re →
   ‖(t:ℂ)^β‖ = t^β.re:=by
  intro t ht β _;rw[norm_cpow_eq_rpow_re_of_pos ht]
 have he:IntervalIntegrable (fun t:ℝ=>(t:ℂ)^α*u t) volume 0 R:=by
  rw[intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le];refine Integrable.mono' (integrableOn_const (C:=(max 1 R)^α.re*max hm 0) (hs:=measure_Ioo_lt_top.ne)) ?_ ?_
  {refine XCo.aestronglyMeasurable ?_ measurableSet_Ioo;refine XCo.mul ?_ h5.continuousOn;intro t ht;exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.1.ne')).continuousWithinAt}
  {filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
   rw[norm_mul,h3 ht.1 hI]
   have hi:t^α.re ≤ (max 1 R)^α.re :=
    Real.rpow_le_rpow ht.1.le (ht.2.le.trans (xXr 1 R)) hI
   have hA:‖u t‖ ≤ max hm 0:=(hz t ⟨ht.1.le,ht.2.le⟩).trans (xXl hm 0);exact mul_le_mul hi hA (norm_nonneg _) (Real.rpow_nonneg (le_trans zero_le_one (xXl 1 R)) _)}
 have hd:IntervalIntegrable (fun t:ℝ=>(t:ℂ)^(α+1)*(-(deriv u t))) volume 0 R:=by
  rw[intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le];refine Integrable.mono' (integrableOn_const (C:=(max 1 R)^(α+1).re*max ho 0) (hs:=measure_Ioo_lt_top.ne)) ?_ ?_
  {refine XCo.aestronglyMeasurable ?_ measurableSet_Ioo;refine XCo.mul ?_ h4.neg.continuousOn;intro t ht;exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr ht.1.ne')).continuousWithinAt}
  {filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
   rw[norm_mul,norm_neg,h3 ht.1 (by linarith)]
   have hi:t^(α+1).re ≤ (max 1 R)^(α+1).re :=
    Real.rpow_le_rpow ht.1.le (ht.2.le.trans (xXr 1 R)) (by linarith)
   have hp:‖deriv u t‖ ≤ max ho 0:=(hC t ⟨ht.1.le,ht.2.le⟩).trans (xXl ho 0);exact mul_le_mul hi hp (norm_nonneg _) (Real.rpow_nonneg (le_trans zero_le_one (xXl 1 R)) _)}
 have hg:∀ ε∈Ioo 0 R,
   (α+1) * ∫ t in ε..R,(t:ℂ)^α*u t =
    -((ε:ℂ)^(α+1)*u ε) + ∫ t in ε..R,(t:ℂ)^(α+1)*(-(deriv u t)):=by
  intro ε hb
  have h8:∀ t∈uIcc ε R,
    HasDerivAt (fun x:ℝ=>(x:ℂ)^(α+1)) ((α+1)*(t:ℂ)^α) t:=by
   intro t ht;rw[uIcc_of_le hb.2.le] at ht;have h7:0 < t:=lt_of_lt_of_le hb.1 ht.1
   have h1:HasDerivAt (fun z:ℂ=>z^(α+1)) ((α+1)*(t:ℂ)^(α+1-1)*1) (t:ℂ) :=
    HasDerivAt.cpow_const (hasDerivAt_id' (t:ℂ)) (Or.inl (by simpa using h7))
   have h2:=h1.comp_ofReal;simpa[mul_one] using h2
  have hh:∀ t∈uIcc ε R,HasDerivAt u (deriv u t) t:=fun t _ =>
   (hu.differentiable (by simp) t).hasDerivAt
  have h9:IntervalIntegrable (fun t:ℝ=>(α+1)*(t:ℂ)^α) volume ε R:=by
   refine XCo.intervalIntegrable ?_;rw[uIcc_of_le hb.2.le];intro t ht;have h7:0 < t:=lt_of_lt_of_le hb.1 ht.1;exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr h7.ne'))).continuousWithinAt
  have ha:IntervalIntegrable (deriv u) volume ε R :=
   h4.intervalIntegrable ε R
  have hk:=intervalIntegral.integral_mul_deriv_eq_deriv_mul hh h8
   ha h9
  rw[hK,zero_mul,zero_sub] at hk
  have hL : ∫ t in ε..R,u t*((α+1)*(t:ℂ)^α) =
    (α+1) * ∫ t in ε..R,(t:ℂ)^α*u t:=by
   rw[← intervalIntegral.integral_const_mul]
   refine intervalIntegral.integral_congr fun t _=>by ring
  have hM : ∫ t in ε..R,deriv u t*(t:ℂ)^(α+1) =
    -∫ t in ε..R,(t:ℂ)^(α+1) * -(deriv u t):=by
   rw[← intervalIntegral.integral_neg]
   refine intervalIntegral.integral_congr fun t _=>by ring
  rw[hL,hM] at hk
  linear_combination hk
 have hq:Tendsto (fun ε:ℝ=>(α+1) * ∫ t in ε..R,(t:ℂ)^α*u t)
   (𝓝[>] 0) (𝓝 ((α+1) * ∫ t in (0:ℝ)..R,(t:ℂ)^α*u t)):=by
  have hc:=intervalIntegral.continuousOn_primitive_interval' (a:=(0:ℝ)) he left_mem_uIcc
  have hf:ContinuousWithinAt (fun ε => ∫ t in ε..R,(t:ℂ)^α*u t) (Icc 0 R) 0:=by
   have hj:∀ ε∈Icc 0 R,∫ t in ε..R,(t:ℂ)^α*u t =
     (∫ t in (0:ℝ)..R,(t:ℂ)^α*u t) - ∫ t in (0:ℝ)..ε,(t:ℂ)^α*u t:=by
    intro ε hb
    have h6:ε∈uIcc 0 R:=by rw[uIcc_of_le hR.le];exact hb
    have:=intervalIntegral.integral_add_adjacent_intervals
     (he.mono_set (uIcc_subset_uIcc_left h6))
     (he.mono_set (uIcc_subset_uIcc_right h6))
    linear_combination this
   have h0:ContinuousWithinAt (fun ε => ∫ t in (0:ℝ)..ε,(t:ℂ)^α*u t) (Icc 0 R) 0:=by
    simpa[uIcc_of_le hR.le] using hc 0 left_mem_uIcc
   refine (continuousWithinAt_const.sub h0).congr hj (by simp)
  have hx:Tendsto (fun ε => ∫ t in ε..R,(t:ℂ)^α*u t) (𝓝[>] 0)
    (𝓝 (∫ t in (0:ℝ)..R,(t:ℂ)^α*u t)):=by
   refine hf.tendsto.mono_left ?_;rw[nhdsWithin_le_iff,mem_nhdsWithin];exact ⟨Iio R,isOpen_Iio,hR,fun x ⟨hx1,hx2⟩=>⟨hx2.le,hx1.le⟩⟩
  exact hx.const_mul (α+1)
 have hw:Tendsto (fun ε:ℝ => -((ε:ℂ)^(α+1)*u ε) + ∫ t in ε..R,(t:ℂ)^(α+1)*(-(deriv u t)))
   (𝓝[>] 0) (𝓝 (0 + ∫ t in (0:ℝ)..R,(t:ℂ)^(α+1)*(-(deriv u t)))):=by
  refine Tendsto.add ?_ ?_
  {have hy:Tendsto (fun ε:ℝ=>(ε:ℂ)^(α+1)) (𝓝[>] 0) (𝓝 0):=by
    rw[tendsto_zero_iff_norm_tendsto_zero]
    have hF:(fun ε:ℝ=>‖(ε:ℂ)^(α+1)‖) =ᶠ[𝓝[>] 0] fun ε=>ε^(α+1).re:=by
     filter_upwards [self_mem_nhdsWithin] with ε hb
     exact h3 hb (by linarith)
    refine Tendsto.congr' hF.symm ?_
    have hB:=((Real.continuous_rpow_const (by linarith:(0:ℝ) ≤ (α+1).re)).continuousAt (x:=(0:ℝ))).tendsto.mono_left
     (nhdsWithin_le_nhds (s:=Ioi 0))
    rw[Real.zero_rpow (by linarith:(α+1).re≠0)] at hB;exact hB
   have hJ:Tendsto u (𝓝[>] 0) (𝓝 (u 0)):=h5.continuousAt.tendsto.mono_left nhdsWithin_le_nhds;simpa using (hy.mul hJ).neg}
  {have hc:=intervalIntegral.continuousOn_primitive_interval' (a:=(0:ℝ)) hd left_mem_uIcc
   have hf:ContinuousWithinAt (fun ε => ∫ t in ε..R,(t:ℂ)^(α+1)*(-(deriv u t)))
     (Icc 0 R) 0:=by
    have hj:∀ ε∈Icc 0 R,∫ t in ε..R,(t:ℂ)^(α+1)*(-(deriv u t)) =
      (∫ t in (0:ℝ)..R,(t:ℂ)^(α+1)*(-(deriv u t))) -
       ∫ t in (0:ℝ)..ε,(t:ℂ)^(α+1)*(-(deriv u t)):=by
     intro ε hb
     have h6:ε∈uIcc 0 R:=by rw[uIcc_of_le hR.le];exact hb
     have:=intervalIntegral.integral_add_adjacent_intervals
      (hd.mono_set (uIcc_subset_uIcc_left h6))
      (hd.mono_set (uIcc_subset_uIcc_right h6))
     linear_combination this
    have h0:ContinuousWithinAt (fun ε => ∫ t in (0:ℝ)..ε,(t:ℂ)^(α+1)*(-(deriv u t)))
      (Icc 0 R) 0:=by
     simpa[uIcc_of_le hR.le] using hc 0 left_mem_uIcc
    refine (continuousWithinAt_const.sub h0).congr hj (by simp)
   refine hf.tendsto.mono_left ?_;rw[nhdsWithin_le_iff,mem_nhdsWithin];exact ⟨Iio R,isOpen_Iio,hR,fun x ⟨hx1,hx2⟩=>⟨hx2.le,hx1.le⟩⟩}
 have hv:(fun ε:ℝ=>(α+1) * ∫ t in ε..R,(t:ℂ)^α*u t) =ᶠ[𝓝[>] 0]
   fun ε:ℝ => -((ε:ℂ)^(α+1)*u ε) +
    ∫ t in ε..R,(t:ℂ)^(α+1)*(-(deriv u t)):=by
  have hG:Ioo 0 R ∈ 𝓝[>] (0:ℝ):=by
   rw[mem_nhdsWithin];exact ⟨Iio R,isOpen_Iio,hR,fun x ⟨hx1,hx2⟩=>⟨hx2,hx1⟩⟩
  filter_upwards [hG] with ε hb
  exact hg ε hb
 have hH:=tendsto_nhds_unique (hq.congr' hv) hw;simpa using hH
def q2 {n:ℕ} (R:ℝ):Set (Fin n->ℝ) :=
 Set.univ.pi fun _=>Ioo 0 R
lemma q7 {n:ℕ} (R:ℝ):MeasurableSet (q2 (n:=n) R) :=
 MeasurableSet.univ_pi fun _=>measurableSet_Ioo
lemma qU {n:ℕ} {R:ℝ} :
  volume (q2 (n:=n) R) < ⊤ := by
 have h0:q2 (n:=n) R⊆Icc (0:Fin n->ℝ) (fun _=>R):=by
  intro y hy;refine ⟨fun i=>(hy i trivial).1.le,fun i=>(hy i trivial).2.le⟩
 exact lt_of_le_of_lt (measure_mono h0) measure_Icc_lt_top
lemma Q6.bound_on_closedBox {n:ℕ} {R:ℝ} (_hR:0 < R) {ψ:(Fin n->ℝ)->ℂ}
  {A:ℂ->(Fin n->ℝ)->ℂ} (hl:XCd ℝ (⊤ : ℕ∞) ψ) (hA:Q6 R ψ A)
  {h7:ℝ} (hk:0 ≤ h7) :
  ∃ C:ℝ,0 ≤ C/\∀ s:ℂ,‖s‖ ≤ h7->∀ y∈Icc (0:Fin n->ℝ) (fun _=>R),
   ‖A s y‖ ≤ C/\‖deriv (fun z=>A z y) s‖ ≤ C:=by
 obtain ⟨d,c,hc,_,hi⟩:=hA;have hK:IsCompact (Icc (0:Fin n->ℝ) (fun _=>R)):=isCompact_Icc;obtain ⟨h8,h6⟩:=hK.exists_bound_of_continuousOn hl.continuous.continuousOn;set ho:ℝ:=max h8 0
 have hn:∀ y∈Icc (0:Fin n->ℝ) (fun _=>R),‖ψ y‖ ≤ ho :=
  fun y hy=>(h6 y hy).trans (xXl _ _)
 have hb:∀ k:Fin d,∃ B:ℝ,0 ≤ B/\∀ y∈Icc (0:Fin n->ℝ) (fun _=>R),‖c k y‖ ≤ B:=by
  intro k;obtain ⟨B,hB⟩:=hK.exists_bound_of_continuousOn (hc k).continuous.continuousOn;exact ⟨max B 0,xXr _ _,fun y hy=>(hB y hy).trans (xXl _ _)⟩
 choose Bc hBc0 hBc using hb
 set h1:ℝ := ∑ k:Fin d,(max 1 h7)^k.1*Bc k;set h3:ℝ := ∑ k:Fin d,(k.1:ℝ)*(max 1 h7)^(k.1-1)*Bc k;set E:ℝ:=Real.exp (h7*ho);set C:ℝ:=max (E*h1) (E*(ho*h1+h3));have ha:0 ≤ h1:=Finset.sum_nonneg fun k _=>mul_nonneg (pow_nonneg (le_trans zero_le_one (xXl _ _)) _) (hBc0 k)
 have hg:0 ≤ h3:=Finset.sum_nonneg fun k _=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_trans zero_le_one (xXl _ _)) _)) (hBc0 k)
 refine ⟨C,le_trans (mul_nonneg (Real.exp_pos _).le ha) (xXl _ _),fun s hs y hy => ?_⟩;have hd:‖s‖ ≤ max 1 h7:=hs.trans (xXr 1 h7)
 have h2:‖Complex.exp (s*ψ y)‖ ≤ E:=by
  rw[norm_exp];apply Real.exp_le_exp.mpr
  calc (s*ψ y).re ≤ ‖s*ψ y‖ := re_le_norm _
    _=‖s‖ * ‖ψ y‖ := norm_mul _ _
    _ ≤ h7*ho:=mul_le_mul hs (hn y hy) (norm_nonneg _) hk
 have h0:‖∑ k:Fin d,s^k.1*c k y‖ ≤ h1:=by
  calc ‖∑ k:Fin d,s^k.1*c k y‖
      ≤ ∑ k:Fin d,‖s^k.1*c k y‖ := norm_sum_le _ _
    _ ≤ h1:=by
        refine xSs fun k _ => ?_
        rw[norm_mul,norm_pow]
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hd _) (hBc k y hy) (norm_nonneg _)
          (pow_nonneg (le_trans zero_le_one (xXl _ _)) _)
 refine ⟨?_,?_⟩
 {rw[hi,norm_mul];exact (mul_le_mul h2 h0 (norm_nonneg _) (Real.exp_pos _).le).trans (xXl _ _)}
 {have h5:HasDerivAt (fun z:ℂ=>A z y)
    (Complex.exp (s*ψ y)*(ψ y * ∑ k:Fin d,s^k.1*c k y +
     ∑ k:Fin d,(k.1:ℂ)*s^(k.1-1)*c k y)) s:=by
   have hh:(fun z:ℂ=>A z y)=fun z=>Complex.exp (z*ψ y) * ∑ k:Fin d,z^k.1*c k y :=
    funext fun z=>hi z y
   rw[hh]
   have hj:HasDerivAt (fun z:ℂ=>Complex.exp (z*ψ y))
     (Complex.exp (s*ψ y)*ψ y) s:=by
    have he:HasDerivAt (fun z:ℂ=>Complex.exp (z*ψ y)) (Complex.exp (s*ψ y)*ψ y) s:=by
     have:=(Complex.hasDerivAt_exp (s*ψ y)).comp s ((hasDerivAt_id s).mul_const (ψ y));simpa[xCd,mul_comm] using this
    exact he
   have hm:HasDerivAt (fun z:ℂ => ∑ k:Fin d,z^k.1*c k y)
     (∑ k:Fin d,(k.1:ℂ)*s^(k.1-1)*c k y) s:=by
    refine HasDerivAt.fun_sum fun k _ => ?_
    exact (hasDerivAt_pow k.1 s).mul_const (c k y)
   have hf:HasDerivAt (fun z:ℂ=>Complex.exp (z*ψ y) * ∑ k:Fin d,z^k.1*c k y)
     ((Complex.exp (s*ψ y)*ψ y)*(∑ k:Fin d,s^k.1*c k y)+Complex.exp (s*ψ y)*(∑ k:Fin d,(k.1:ℂ)*s^(k.1-1)*c k y)) s :=
    hj.mul hm
   convert hf using 1
   ring
  rw[h5.deriv,norm_mul]
  have h4:‖∑ k:Fin d,(k.1:ℂ)*s^(k.1-1)*c k y‖ ≤ h3:=by
   calc ‖∑ k:Fin d,(k.1:ℂ)*s^(k.1-1)*c k y‖
       ≤ ∑ k:Fin d,‖(k.1:ℂ)*s^(k.1-1)*c k y‖ := norm_sum_le _ _
     _ ≤ h3:=by
         refine xSs fun k _ => ?_
         rw[norm_mul,norm_mul,norm_pow,Complex.norm_natCast]
         exact mul_le_mul
           (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd _) (Nat.cast_nonneg _))
           (hBc k y hy) (norm_nonneg _)
           (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (le_trans zero_le_one (xXl _ _)) _))
  have h9:‖ψ y * ∑ k:Fin d,s^k.1*c k y +
    ∑ k:Fin d,(k.1:ℂ)*s^(k.1-1)*c k y‖ ≤ ho*h1+h3:=by
   calc _ ≤ ‖ψ y * ∑ k:Fin d,s^k.1*c k y‖ + ‖∑ k:Fin d,(k.1:ℂ)*s^(k.1-1)*c k y‖ :=
         norm_add_le _ _
     _ ≤ ho*h1+h3:=by
         rw[norm_mul]
         exact add_le_add (mul_le_mul (hn y hy) h0 (norm_nonneg _) (xXr _ _)) h4
  exact (mul_le_mul h2 h9 (norm_nonneg _) (Real.exp_pos _).le).trans (xXr _ _)}
lemma Q6.hasDerivAt_s {n:ℕ} {R:ℝ} {ψ:(Fin n->ℝ)->ℂ}
  {A:ℂ->(Fin n->ℝ)->ℂ} (hA:Q6 R ψ A) (s:ℂ) (y:Fin n->ℝ) :
  DifferentiableAt ℂ (fun z=>A z y) s:=by
 obtain ⟨d,c,_,_,h1⟩:=hA
 have h0:(fun z=>A z y)=fun z=>Complex.exp (z*ψ y) * ∑ k:Fin d,z^k.1*c k y :=
  funext fun z=>h1 z y
 rw[h0]
 fun_prop
lemma q0S {n:ℕ} {R:ℝ} (hR:0 < R) (γ ν:Fin n->ℕ)
  {ψ:(Fin n->ℝ)->ℂ} {A:ℂ->(Fin n->ℝ)->ℂ}
  (hc:XCd ℝ (⊤ : ℕ∞) ψ) (hA:Q6 R ψ A)
  (i:Fin n) {s:ℂ} (hs:0 ≤ s.re) :
  ((γ i:ℂ)*s+(ν i:ℂ)+1) *
   ∫ y in q2 R,(∏ j:Fin n,(y j:ℂ)^((γ j:ℂ)*s+(ν j:ℂ)))*A s y =
   ∫ y in q2 R,
    (∏ j:Fin n,(y j:ℂ)^((γ j:ℂ)*s+(xUp ν i (ν i+1) j:ℂ))) *
     (-(fderiv ℝ (A s) y (xPi i 1))):=by
 cases n with
 | zero=>exact Fin.elim0 i
 | succ m =>
  let e:ℝ × (Fin m->ℝ) ≃ᵐ (Fin (m+1)->ℝ) :=
   (MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) i).symm
  have hh:MeasurePreserving e volume volume :=
   (volume_preserving_piFinSuccAbove (fun _:Fin (m+1)=>ℝ) i).symm _
  have hd:e ⁻¹' q2 R=Ioo 0 R ×ˢ q2 R:=by
   ext ⟨t,y'⟩;simp only[mem_preimage,q2,mem_univ_pi,mem_prod,mem_Ioo,e,MeasurableEquiv.piFinSuccAbove_symm_apply];constructor
   {intro h;exact ⟨by simpa using h i,fun k=>by simpa using h (i.succAbove k)⟩}
   {rintro ⟨ht,hy'⟩ j;change 0 < (i.insertNth (α:=fun _=>ℝ) t y') j/\(i.insertNth (α:=fun _=>ℝ) t y') j < R
    by_cases hj:j=i
    {subst hj;simpa[xIs] using ht}
    {obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj;simpa[xIa] using hy' k}}
  have h0:∀ (hq:Fin (m+1)->ℕ) (B:ℂ->(Fin (m+1)->ℝ)->ℂ),
    Q6 R ψ B →
    IntegrableOn (fun y=>(∏ j:Fin (m+1),(y j:ℂ)^((γ j:ℂ)*s+(hq j:ℂ)))*B s y)
     (q2 R) volume:=by
   intro hq B hB;obtain ⟨C,ho,hC⟩:=hB.bound_on_closedBox hR hc (norm_nonneg s);set Mprod:ℝ := ∏ j:Fin (m+1),(max 1 R)^((γ j:ℝ)*s.re+(hq j:ℝ));refine Integrable.mono' (integrableOn_const (C:=Mprod*C) (hs:=(qU).ne)) ?_ ?_
   {refine XCo.aestronglyMeasurable ?_ (q7 R);refine XCo.mul ?_ (hB.contDiff_y hc s).continuous.continuousOn;refine continuousOn_finsetProd _ fun j _ y hy => ?_
    have hj:0 < y j:=(hy j trivial).1
    have h1:ContinuousAt (fun x:ℝ=>(x:ℂ)^((γ j:ℂ)*s+(hq j:ℂ))) (y j) :=
     Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hj.ne')
    exact (ContinuousAt.comp (g:=fun x:ℝ=>(x:ℂ)^((γ j:ℂ)*s+(hq j:ℂ))) (f:=fun y:Fin (m+1)->ℝ=>y j) h1 (xCa j).continuousAt).continuousWithinAt}
   {filter_upwards [ae_restrict_mem (q7 R)] with y hy
    rw[norm_mul,norm_prod]
    have h1 : ∏ j:Fin (m+1),‖(y j:ℂ)^((γ j:ℂ)*s+(hq j:ℂ))‖ ≤ Mprod:=by
     refine xPl (fun j _=>norm_nonneg _) fun j _ => ?_
     have hj:=hy j trivial;rw[norm_cpow_eq_rpow_re_of_pos hj.1]
     have hi:((γ j:ℂ)*s+(hq j:ℂ)).re=(γ j:ℝ)*s.re+(hq j:ℝ):=by simp
     rw[hi];exact Real.rpow_le_rpow hj.1.le (hj.2.le.trans (xXr 1 R)) (by positivity)
    have h2:‖B s y‖ ≤ C:=(hC s le_rfl y ⟨fun j=>(hy j trivial).1.le,fun j=>(hy j trivial).2.le⟩).1
    exact mul_le_mul h1 h2 (norm_nonneg _)
     (xPn fun j _=>Real.rpow_nonneg (le_trans zero_le_one (xXl 1 R)) _)}
  have hp:Q6 R ψ (fun z y => -(fderiv ℝ (A z) y (xPi i 1))) :=
   hA.neg_partialDeriv hc i
  have h9:=h0 ν A hA
  have h8:=h0 (xUp ν i (ν i+1))
   (fun z y => -(fderiv ℝ (A z) y (xPi i 1))) hp
  have hg:∀ (f:(Fin (m+1)->ℝ)->ℂ),IntegrableOn f (q2 R) volume →
    ∫ y in q2 R,f y = ∫ y' in q2 R,∫ t in Ioo 0 R,f (i.insertNth t y'):=by
   intro f hf;rw[← hh.map_eq,setIntegral_map_equiv,hd,Measure.volume_eq_prod]
   have h3:IntegrableOn (fun p:ℝ × (Fin m->ℝ)=>f (e p))
     (Ioo 0 R ×ˢ q2 R) (volume.prod volume):=by
    have:=(hh.integrableOn_comp_preimage e.measurableEmbedding).mpr hf;rwa[hd,Measure.volume_eq_prod] at this
   rw[MeasureTheory.setIntegral_prod _ h3]
   have hb:Integrable (fun p:ℝ × (Fin m->ℝ)=>f (e p))
     ((volume.restrict (Ioo 0 R)).prod (volume.restrict (q2 R))):=by
    rw[Measure.prod_restrict];exact h3
   exact MeasureTheory.integral_integral_swap hb
  rw[hg _ h9,hg _ h8,← integral_const_mul];refine xSi (q7 R) fun y' hy' => ?_
  have h7:∀ t:ℝ,
    (∏ j:Fin (m+1),((i.insertNth t y':Fin (m+1)->ℝ) j:ℂ)^((γ j:ℂ)*s+(ν j:ℂ)))*A s (i.insertNth t y') =
     (∏ k:Fin m,(y' k:ℂ)^((γ (i.succAbove k):ℂ)*s+(ν (i.succAbove k):ℂ))) *
      ((t:ℂ)^((γ i:ℂ)*s+(ν i:ℂ))*A s (i.insertNth t y')):=by
   intro t;rw[Fin.prod_univ_succAbove _ i];simp only[xIs,xIa];ring
  have h6:∀ t:ℝ,
    (∏ j:Fin (m+1),((i.insertNth t y':Fin (m+1)->ℝ) j:ℂ)^((γ j:ℂ)*s+(xUp ν i (ν i+1) j:ℂ))) *
     (-(fderiv ℝ (A s) (i.insertNth t y') (xPi i 1))) =
     (∏ k:Fin m,(y' k:ℂ)^((γ (i.succAbove k):ℂ)*s+(ν (i.succAbove k):ℂ))) *
      ((t:ℂ)^((γ i:ℂ)*s+(ν i:ℂ)+1) *
       (-(fderiv ℝ (A s) (i.insertNth t y') (xPi i 1)))):=by
   intro t;rw[Fin.prod_univ_succAbove _ i];simp only[xIs,xIa,xUs,xUn (Fin.succAbove_ne i _),Nat.cast_add,Nat.cast_one];ring
  simp_rw [h7,h6,integral_const_mul]
  have ha:((γ i:ℂ)*s+(ν i:ℂ)+1) *
    ((∏ k:Fin m,(y' k:ℂ)^((γ (i.succAbove k):ℂ)*s+(ν (i.succAbove k):ℂ))) * ∫ t in Ioo 0 R,(t:ℂ)^((γ i:ℂ)*s+(ν i:ℂ))*A s (i.insertNth t y')) =
    (∏ k:Fin m,(y' k:ℂ)^((γ (i.succAbove k):ℂ)*s+(ν (i.succAbove k):ℂ))) *
     (((γ i:ℂ)*s+(ν i:ℂ)+1) *
      ∫ t in Ioo 0 R,(t:ℂ)^((γ i:ℂ)*s+(ν i:ℂ))*A s (i.insertNth t y')):=by ring
  rw[ha];congr 1;let u:ℝ->ℂ:=fun t=>A s (i.insertNth (α:=fun _=>ℝ) t y')
  have h5:XCd ℝ (⊤ : ℕ∞) (fun t:ℝ=>i.insertNth (α:=fun _=>ℝ) t y'):=by
   refine contDiff_pi.mpr fun j => ?_
   by_cases hj:j=i
   {subst hj
    have hk:(fun t:ℝ=>(j.insertNth (α:=fun _=>ℝ) t y') j)=id:=by
     ext t;simp
    rw[hk];exact contDiff_id}
   {obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj;simpa[xIa] using contDiff_const}
  have hu:XCd ℝ (⊤ : ℕ∞) u:=(hA.contDiff_y hc s).comp h5
  have hl:u R=0:=by
   refine hA.eq_zero_of_not_mem_ball ?_;intro he;rw[mB0 hR] at he;have hn:=he i;simp[xA0 hR] at hn
  have h4:∀ t:ℝ,deriv u t=fderiv ℝ (A s) (i.insertNth t y') (xPi i 1):=by
   intro t
   have h1:HasDerivAt (fun x:ℝ=>(i.insertNth (α:=fun _=>ℝ) x y')) (xPi i 1) t:=by
    rw[hasDerivAt_pi];intro j
    by_cases hj:j=i
    {subst hj;simpa[xIs] using hasDerivAt_id' t}
    {obtain ⟨k,rfl⟩:=Fin.exists_succAbove_eq hj
     simpa[xIa,xPn0 (Fin.succAbove_ne i k)] using
      hasDerivAt_const t (y' k)}
   have h2:=((hA.contDiff_y hc s).differentiable (by simp) (i.insertNth t y')).hasFDerivAt.comp_hasDerivAt t h1;exact h2.deriv
  have hm:0 ≤ ((γ i:ℂ)*s+(ν i:ℂ)).re:=by simp;positivity
  simpa[u,h4] using q12 hR hm hu hl
noncomputable def qq {n:ℕ} (γ ν:Fin n->ℕ) (N:ℕ) (s:ℂ):ℂ :=
 ∏ i∈xUv.filter (fun i:Fin n=>0 < γ i),
  ∏ j∈xRg N,((γ i:ℂ)*s+(ν i:ℂ)+(j+1:ℂ))
lemma q11 {n:ℕ} {R:ℝ} (hR:0 < R) (γ ν:Fin n->ℕ)
  {ψ:(Fin n->ℝ)->ℂ} {A:ℂ->(Fin n->ℝ)->ℂ}
  (h8:XCd ℝ (⊤ : ℕ∞) ψ) (hA:Q6 R ψ A) (N:ℕ) :
  ∃ A_N:ℂ->(Fin n->ℝ)->ℂ,Q6 R ψ A_N ∧
   ∀ s:ℂ,0 ≤ s.re →
    qq γ ν N s *
     ∫ y in q2 R,(∏ j:Fin n,(y j:ℂ)^((γ j:ℂ)*s+(ν j:ℂ)))*A s y =
    ∫ y in q2 R,
     (∏ j:Fin n,(y j:ℂ)^((γ j:ℂ)*s+(ν j+(if 0 < γ j then N else 0):ℕ))) *
      A_N s y:=by
 suffices hS:∀ (S:Finset (Fin n)),(∀ i∈S,0 < γ i) →
   ∃ B:ℂ->(Fin n->ℝ)->ℂ,Q6 R ψ B ∧
    ∀ s:ℂ,0 ≤ s.re →
     (∏ i∈S,∏ j∈xRg N,((γ i:ℂ)*s+(ν i:ℂ)+(j+1:ℂ))) *
      ∫ y in q2 R,(∏ j:Fin n,(y j:ℂ)^((γ j:ℂ)*s+(ν j:ℂ)))*A s y =
     ∫ y in q2 R,
      (∏ j:Fin n,(y j:ℂ)^((γ j:ℂ)*s+(ν j+(if j∈S then N else 0):ℕ))) *
       B s y by
  obtain ⟨B,hB,h9⟩:=hS (xUv.filter (fun i:Fin n=>0 < γ i))
   (fun i hi=>(xMf.mp hi).2)
  refine ⟨B,hB,fun s hs => ?_⟩;simpa[qq] using h9 s hs
 intro S
 induction S using Finset.induction_on with
 | empty =>
  intro _;exact ⟨A,hA,fun s _=>by simp⟩
 | @insert a S ha ih =>
  intro q17;obtain ⟨B,hB,h6⟩:=ih (fun i hi=>q17 i (xMi hi));let h0:Fin n->ℕ:=fun j=>ν j+(if j∈S then N else 0)
  have h5:∀ k:ℕ,∃ C:ℂ->(Fin n->ℝ)->ℂ,Q6 R ψ C ∧
    ∀ s:ℂ,0 ≤ s.re →
     (∏ j∈xRg k,((γ a:ℂ)*s+(h0 a:ℂ)+(j+1:ℂ))) *
      ∫ y in q2 R,(∏ j:Fin n,(y j:ℂ)^((γ j:ℂ)*s+(h0 j:ℂ)))*B s y =
     ∫ y in q2 R,
      (∏ j:Fin n,(y j:ℂ)^((γ j:ℂ)*s+(xUp h0 a (h0 a+k) j:ℂ))) *
       C s y:=by
   intro k
   induction k with
   | zero =>
    exact ⟨B,hB,fun s _=>by simp⟩
   | succ k ihk =>
    obtain ⟨C,hC,h2⟩:=ihk;let C':ℂ->(Fin n->ℝ)->ℂ:=fun s y => -(fderiv ℝ (C s) y (xPi a 1))
    refine ⟨C',hC.neg_partialDeriv h8 a,fun s hs => ?_⟩;rw[Finset.prod_range_succ,mul_comm _ ((γ a:ℂ)*s+(h0 a:ℂ)+(k+1:ℂ)),mul_assoc,h2 s hs];have h4:=q0S hR γ (xUp h0 a (h0 a+k)) h8 hC a hs;simp only[xUs,Nat.cast_add,Function.update_idem] at h4
    have h1:(γ a:ℂ)*s+((h0 a:ℂ)+(k:ℂ))+1 =
      (γ a:ℂ)*s+(h0 a:ℂ)+((k:ℂ)+1):=by ring
    rw[h1] at h4;simpa only[C',Nat.add_assoc] using h4
  obtain ⟨C,hC,h2⟩:=h5 N;refine ⟨C,hC,fun s hs => ?_⟩;rw[Finset.prod_insert ha,mul_assoc,h6 s hs]
  have h3:h0 a=ν a:=by simp[h0,ha]
  have hb:=h2 s hs;rw[h3] at hb;rw[hb];refine xSi (q7 R) fun y _ => ?_
  congr 1;refine xPc rfl fun j _ => ?_
  congr 1
  by_cases h7:j=a
  {subst h7;simp[h0,ha]}
  {simp[h0,h7]}
lemma zU {n:ℕ} {R:ℝ} (hR:0 < R)
  (γ μ:Fin n->ℕ) {ψ:(Fin n->ℝ)->ℂ} {A:ℂ->(Fin n->ℝ)->ℂ}
  (j0:XCd ℝ (⊤ : ℕ∞) ψ) (hA:Q6 R ψ A)
  (U:Set ℂ) (hU:IsOpen U)
  (q17:∀ s∈U,∀ i:Fin n,0 < γ i->0 < (γ i:ℝ)*s.re+(μ i:ℝ)) :
  XAo ℂ
   (fun s:ℂ => ∫ y in q2 R,
    (∏ j:Fin n,(y j:ℂ)^((γ j:ℂ)*s+(μ j:ℂ)))*A s y) U:=by
 refine DifferentiableOn.analyticOnNhd (fun s₀ hs₀ => ?_) hU;obtain ⟨hW,hl,hz⟩:=xOi.mp hU s₀ hs₀
 have hJ:∃ ε > 0,∃ δ > 0,closedBall s₀ ε⊆U ∧
   ∀ s∈closedBall s₀ ε,∀ i:Fin n,0 < γ i->δ ≤ (γ i:ℝ)*s.re+(μ i:ℝ):=by
  by_cases h4:(xUv.filter (fun i:Fin n=>0 < γ i)).Nonempty
  {set ha:ℝ:=(xUv.filter (fun i:Fin n=>0 < γ i)).inf' h4
    (fun i=>(γ i:ℝ)*s₀.re+(μ i:ℝ))
   have hE:0 < ha:=(Finset.lt_inf'_iff h4).mpr fun i hi =>
    q17 s₀ hs₀ i (xMf.mp hi).2
   set hN:ℝ:=(xUv.filter (fun i:Fin n=>0 < γ i)).sup' h4 (fun i=>(γ i:ℝ))
   have hH:0 < hN:=by
    obtain ⟨i,hi⟩:=h4
    exact lt_of_lt_of_le (Nat.cast_pos.mpr (xMf.mp hi).2)
     (Finset.le_sup' (fun j=>(γ j:ℝ)) hi)
   set ε:ℝ:=min (hW/2) (ha/(2*hN));have j1:0 < ε:=lt_min (half_pos hl) (div_pos hE (by positivity));refine ⟨ε,j1,ha/2,half_pos hE,(closedBall_subset_ball (lt_of_le_of_lt (xMl _ _) (half_lt_self hl))).trans hz,fun s hs i hi => ?_⟩;have hp:i∈xUv.filter (fun i:Fin n=>0 < γ i):=xMf.mpr ⟨xFu _,hi⟩
   have hx : |s.re-s₀.re| ≤ ε:=by
    calc |s.re-s₀.re| = |(s-s₀).re| := by simp
      _ ≤ ‖s-s₀‖ := Complex.abs_re_le_norm _
      _ ≤ ε:=by simpa[xMc,xDn] using hs
   have hG:(γ i:ℝ) ≤ hN:=Finset.le_sup' (fun i=>(γ i:ℝ)) hp;have hV:ha ≤ (γ i:ℝ)*s₀.re+(μ i:ℝ):=Finset.inf'_le _ hp
   have hQ:(γ i:ℝ)*(s₀.re-s.re) ≤ ha/2:=by
    calc (γ i:ℝ)*(s₀.re-s.re) ≤ (γ i:ℝ) * |s.re-s₀.re| := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw[abs_sub_comm];exact le_abs_self _
      _ ≤ hN*ε:=mul_le_mul hG hx (abs_nonneg _) hH.le
      _ ≤ hN*(ha/(2*hN)):=mul_le_mul_of_nonneg_left (xMr0 _ _) hH.le
      _=ha/2:=by field_simp[hH.ne']
   linarith}
  {refine ⟨hW/2,half_pos hl,1,zero_lt_one,(closedBall_subset_ball (half_lt_self hl)).trans hz,fun _ _ i hi => ?_⟩;exfalso;exact h4 ⟨i,xMf.mpr ⟨xFu _,hi⟩⟩}
 obtain ⟨ε,j1,δ,jb,ja,hX⟩:=hJ;obtain ⟨CA,jh,jd⟩:=hA.bound_on_closedBox hR j0 (show 0 ≤ ‖s₀‖ + ε by positivity)
 have he:∃ L:ℝ,0 ≤ L/\∀ t∈Ioo 0 R,∀ α:ℝ,δ ≤ α->α ≤ (∑ j:Fin n,γ j:ℝ)*(‖s₀‖ + ε)+(∑ j:Fin n,μ j:ℝ)+1 →
   t^α * |Real.log t| ≤ L:=by
  set h5:ℝ:=(∑ j:Fin n,γ j:ℝ)*(‖s₀‖ + ε)+(∑ j:Fin n,μ j:ℝ)+1;set L:ℝ:=max (1/δ) ((max 1 R)^(max 0 h5) * |Real.log (max 1 R)|);refine ⟨L,le_trans (by positivity:(0:ℝ) ≤ 1/δ) (xXl _ _),fun t ht α hα_lo hα_hi => ?_⟩
  by_cases hY:t ≤ 1
  {have hn:Real.log t ≤ 0:=Real.log_nonpos ht.1.le hY;rw[abs_of_nonpos hn];have h1:t^α ≤ t^δ:=Real.rpow_le_rpow_of_exponent_ge ht.1 hY hα_lo
   have h2:t^δ*(-Real.log t) ≤ 1/δ:=by
    have j3:0 ≤ -(δ*Real.log t):=by nlinarith
    have je:=Real.add_one_le_exp (-(δ*Real.log t))
    have hO:t^δ=(Real.exp (-(δ*Real.log t)))⁻¹ := by
     rw[Real.rpow_def_of_pos ht.1,← Real.exp_neg];congr 1;ring
    rw[hO,inv_mul_le_iff₀ (Real.exp_pos _)]
    calc -Real.log t=(1/δ)*(-(δ*Real.log t)):=by field_simp[jb.ne']
      _ ≤ (1/δ)*Real.exp (-(δ*Real.log t)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _=Real.exp (-(δ*Real.log t))*(1/δ):=mul_comm _ _
   exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans (h2.trans (xXl _ _))}
  {push Not at hY;have h9:0 ≤ Real.log t:=Real.log_nonneg hY.le;rw[abs_of_nonneg h9]
   have h1:t^α ≤ (max 1 R)^(max 0 h5):=by
    calc t^α ≤ t^(max 0 h5) :=
          Real.rpow_le_rpow_of_exponent_le hY.le (hα_hi.trans (xXr _ _))
      _ ≤ (max 1 R)^(max 0 h5) :=
          Real.rpow_le_rpow ht.1.le (ht.2.le.trans (xXr 1 R)) (xXl _ _)
   have h2:Real.log t ≤ |Real.log (max 1 R)| := by
    exact (Real.log_le_log ht.1 (ht.2.le.trans (xXr 1 R))).trans (le_abs_self _)
   exact (mul_le_mul h1 h2 h9 (by positivity)).trans (xXr _ _)}
 obtain ⟨L,jm,hL⟩:=he
 let P:ℂ->(Fin n->ℝ)->ℂ:=fun s y =>
  ∏ j:Fin n,(y j:ℂ)^((γ j:ℂ)*s+(μ j:ℂ))
 let P':ℂ->(Fin n->ℝ)->ℂ:=fun s y =>
  ∑ i:Fin n,((γ i:ℂ)*Complex.log (y i:ℂ))*P s y
 let F:ℂ->(Fin n->ℝ)->ℂ:=fun s y=>P s y*A s y
 let F':ℂ->(Fin n->ℝ)->ℂ:=fun s y=>P' s y*A s y+P s y*deriv (fun z=>A z y) s
 have hm:∀ y∈q2 R,∀ s∈ball s₀ ε,HasDerivAt (fun z=>F z y) (F' s y) s:=by
  intro y hy s _
  have hP:HasDerivAt (fun z=>P z y) (P' s y) s:=by
   have ho:=HasDerivAt.finsetProd (u:=xUv)
    (f:=fun j z=>(y j:ℂ)^((γ j:ℂ)*z+(μ j:ℂ)))
    (f':=fun j=>(y j:ℂ)^((γ j:ℂ)*s+(μ j:ℂ))*((γ j:ℂ)*Complex.log (y j:ℂ)))
    (x:=s) fun j _=>by
     have hj:(y j:ℂ)≠0:=ofReal_ne_zero.mpr (hy j trivial).1.ne'
     have j8:HasDerivAt (fun z:ℂ=>(γ j:ℂ)*z+(μ j:ℂ)) (γ j:ℂ) s:=by
      simpa using ((hasDerivAt_id s).const_mul (γ j:ℂ)).add_const (μ j:ℂ)
     have hc:=j8.const_cpow (Or.inl hj)
     have j4:(y j:ℂ)^((γ j:ℂ)*s+(μ j:ℂ))*((γ j:ℂ)*Complex.log (y j:ℂ)) =
       (y j:ℂ)^((γ j:ℂ)*s+(μ j:ℂ))*Complex.log (y j:ℂ)*(γ j:ℂ):=by ring
     rw[j4];exact hc
   have j5:(∑ i:Fin n,(∏ j∈xUv.erase i,(y j:ℂ)^((γ j:ℂ)*s+(μ j:ℂ))) *
      ((y i:ℂ)^((γ i:ℂ)*s+(μ i:ℂ))*((γ i:ℂ)*Complex.log (y i:ℂ))))=P' s y:=by
    dsimp[P',P];refine xSc rfl fun j _ => ?_
    rw[← xMp xUv _ (xFu j)];ring
   simp only[smul_eq_mul] at ho;rw[j5] at ho
   have jl:(∏ i:Fin n,fun z:ℂ=>(y i:ℂ)^((γ i:ℂ)*z+(μ i:ℂ)))=fun z=>P z y:=by
    ext z;simp[P]
   rwa[jl] at ho
  exact hP.mul (hA.hasDerivAt_s s y).hasDerivAt
 set h5:ℝ:=(∑ j:Fin n,γ j:ℝ)*(‖s₀‖ + ε)+(∑ j:Fin n,μ j:ℝ)+1
 have hq:∀ s∈closedBall s₀ ε,∀ j:Fin n,
   (γ j:ℝ)*s.re+(μ j:ℝ) ≤ h5:=by
  intro s hs j
  have h7:‖s‖ ≤ ‖s₀‖ + ε:=by
   have jk:‖s-s₀‖ ≤ ε:=by simpa[xMc,xDn] using hs
   calc ‖s‖ = ‖(s-s₀)+s₀‖ := by rw[sub_add_cancel]
     _ ≤ ‖s-s₀‖ + ‖s₀‖ := norm_add_le _ _
     _ ≤ ε+‖s₀‖ := by linarith
     _=‖s₀‖ + ε:=add_comm _ _
  have j6:s.re ≤ ‖s₀‖ + ε:=(re_le_norm s).trans h7
  have j7:(γ j:ℝ) ≤ ∑ k:Fin n,(γ k:ℝ) :=
   xSl (fun k _=>Nat.cast_nonneg _) (xFu j)
  have jj:(μ j:ℝ) ≤ ∑ k:Fin n,(μ k:ℝ) :=
   xSl (fun k _=>Nat.cast_nonneg _) (xFu j)
  have h1:(γ j:ℝ)*s.re ≤ (∑ k:Fin n,(γ k:ℝ))*(‖s₀‖ + ε):=by
   calc (γ j:ℝ)*s.re ≤ (γ j:ℝ)*(‖s₀‖ + ε) :=
         mul_le_mul_of_nonneg_left j6 (Nat.cast_nonneg _)
     _ ≤ (∑ k:Fin n,(γ k:ℝ))*(‖s₀‖ + ε) :=
         mul_le_mul_of_nonneg_right j7 (by positivity)
  linarith
 set h3:ℝ:=(max 1 R)^(max 0 h5);have hb:1 ≤ h3:=Real.one_le_rpow (xXl 1 R) (xXl 0 h5)
 have hg:∀ s∈closedBall s₀ ε,∀ y∈q2 R,∀ j:Fin n,
   ‖(y j:ℂ)^((γ j:ℂ)*s+(μ j:ℂ))‖ ≤ h3:=by
  intro s hs y hy j;have hj:=hy j trivial;rw[norm_cpow_eq_rpow_re_of_pos hj.1]
  have j2:((γ j:ℂ)*s+(μ j:ℂ)).re=(γ j:ℝ)*s.re+(μ j:ℝ):=by simp
  rw[j2]
  have hf:0 ≤ (γ j:ℝ)*s.re+(μ j:ℝ):=by
   by_cases jc:0 < γ j
   {exact jb.le.trans (hX s hs j jc)}
   {have h0:γ j=0:=Nat.eq_zero_of_not_pos jc;simp[h0]}
  have hI:=hq s hs j
  calc y j^((γ j:ℝ)*s.re+(μ j:ℝ))
      ≤ (max 1 R)^((γ j:ℝ)*s.re+(μ j:ℝ)) :=
        Real.rpow_le_rpow hj.1.le (hj.2.le.trans (xXr 1 R)) hf
    _ ≤ h3:=Real.rpow_le_rpow_of_exponent_le (xXl 1 R) (hI.trans (xXr 0 h5))
 have hD:∀ s∈closedBall s₀ ε,∀ y∈q2 R,‖P s y‖ ≤ h3^n:=by
  intro s hs y hy;rw[norm_prod]
  calc ∏ j:Fin n,‖(y j:ℂ)^((γ j:ℂ)*s+(μ j:ℂ))‖
      ≤ ∏ _j:Fin n,h3:=xPl (fun _ _=>norm_nonneg _) (fun j _=>hg s hs y hy j)
    _=h3^n:=by simp
 set hk:ℝ:=(∑ j:Fin n,(γ j:ℝ))*(L*h3^n)*CA+h3^n*CA
 have hF:∀ y∈q2 R,∀ s∈ball s₀ ε,‖F' s y‖ ≤ hk:=by
  intro y hy s hs;have h8:s∈closedBall s₀ ε:=xBc hs
  have h7:‖s‖ ≤ ‖s₀‖ + ε:=by
   have jk:‖s-s₀‖ ≤ ε:=by simpa[xMc,xDn] using h8
   calc ‖s‖ = ‖(s-s₀)+s₀‖ := by rw[sub_add_cancel]
     _ ≤ ‖s-s₀‖ + ‖s₀‖ := norm_add_le _ _
     _ ≤ ε+‖s₀‖ := by linarith
     _=‖s₀‖ + ε:=add_comm _ _
  have hu:y∈Icc (0:Fin n->ℝ) (fun _=>R) :=
   ⟨fun j=>(hy j trivial).1.le,fun j=>(hy j trivial).2.le⟩
  have hv:=jd s h7 y hu
  have hM:‖P' s y‖ ≤ (∑ j:Fin n,(γ j:ℝ))*(L*h3^n):=by
   calc ‖P' s y‖ ≤ ∑ i:Fin n,‖((γ i:ℂ)*Complex.log (y i:ℂ))*P s y‖ := norm_sum_le _ _
     _ ≤ ∑ i:Fin n,(γ i:ℝ)*(L*h3^n):=by
         refine xSs fun i _ => ?_
         by_cases hS:0 < γ i
         { dsimp[P]
           rw[← xMp xUv _ (xFu i)]
           have hK:((γ i:ℂ)*Complex.log (y i:ℂ)) *
               ((y i:ℂ)^((γ i:ℂ)*s+(μ i:ℂ)) * ∏ j∈xUv.erase i,(y j:ℂ)^((γ j:ℂ)*s+(μ j:ℂ))) =
               (γ i:ℂ)*((y i:ℂ)^((γ i:ℂ)*s+(μ i:ℂ))*Complex.log (y i:ℂ)) *
                 ∏ j∈xUv.erase i,(y j:ℂ)^((γ j:ℂ)*s+(μ j:ℂ)):=by ring
           rw[hK,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,norm_cpow_eq_rpow_re_of_pos (hy i trivial).1]
           have hC:‖Complex.log (y i:ℂ)‖ = |Real.log (y i)| := by
             rw[← ofReal_log (hy i trivial).1.le,Complex.norm_real,xRa]
           rw[hC]
           have j2:((γ i:ℂ)*s+(μ i:ℂ)).re=(γ i:ℝ)*s.re+(μ i:ℝ):=by simp
           rw[j2]
           have h1:y i^((γ i:ℝ)*s.re+(μ i:ℝ)) * |Real.log (y i)| ≤ L :=
             hL (y i) (hy i trivial) _ (hX s h8 i hS) (hq s h8 i)
           have h2:‖∏ j∈xUv.erase i,(y j:ℂ)^((γ j:ℂ)*s+(μ j:ℂ))‖ ≤ h3^n:=by
             rw[norm_prod]
             calc ∏ j∈xUv.erase i,‖(y j:ℂ)^((γ j:ℂ)*s+(μ j:ℂ))‖
                 ≤ ∏ _j∈xUv.erase i,h3 :=
                   xPl (fun _ _=>norm_nonneg _) (fun j _=>hg s h8 y hy j)
               _=h3^(xUv.erase i).card:=by simp
               _ ≤ h3^n:=pow_le_pow_right₀ hb (by simp)
           rw[mul_assoc];exact mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) jm) (Nat.cast_nonneg _)}
         { have h0:γ i=0:=Nat.eq_zero_of_not_pos hS
           simp[h0]}
     _=(∑ j:Fin n,(γ j:ℝ))*(L*h3^n):=by rw[← Finset.sum_mul]
  calc ‖F' s y‖ ≤ ‖P' s y*A s y‖ + ‖P s y*deriv (fun z=>A z y) s‖ := norm_add_le _ _
    _=‖P' s y‖ * ‖A s y‖ + ‖P s y‖ * ‖deriv (fun z=>A z y) s‖ := by rw[norm_mul,norm_mul]
    _ ≤ hk:=add_le_add
        (mul_le_mul hM hv.1 (norm_nonneg _) (by positivity))
        (mul_le_mul (hD s h8 y hy) hv.2 (norm_nonneg _) (by positivity))
 have hh:∀ s:ℂ,AEStronglyMeasurable (P s) (volume.restrict (q2 R)):=by
  intro s;refine XCo.aestronglyMeasurable ?_ (q7 R);refine continuousOn_finsetProd _ fun j _ y hy => ?_
  exact (ContinuousAt.comp (g:=fun x:ℝ=>(x:ℂ)^((γ j:ℂ)*s+(μ j:ℂ))) (f:=fun y:Fin n->ℝ=>y j) (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (hy j trivial).1.ne')) (xCa j).continuousAt).continuousWithinAt
 have h6:∀ s:ℂ,AEStronglyMeasurable (F s) (volume.restrict (q2 R)):=fun s =>
  (hh s).mul (hA.contDiff_y j0 s).continuous.aestronglyMeasurable
 have jn:AEStronglyMeasurable (F' s₀) (volume.restrict (q2 R)):=by
  have hZ:AEStronglyMeasurable (P' s₀) (volume.restrict (q2 R)):=by
   refine Finset.aestronglyMeasurable_fun_sum xUv fun i _ => ?_
   refine XCo.aestronglyMeasurable ?_ (q7 R);refine XCo.mul (continuousOn_const.mul ?_) ?_
   {intro y hy;have hj:(y i:ℂ)∈slitPlane:=Or.inl (by simpa using (hy i trivial).1);exact (ContinuousAt.comp (g:=Complex.log) (f:=fun y:Fin n->ℝ=>(y i:ℂ)) (Complex.differentiableAt_log hj).continuousAt (Complex.continuous_ofReal.comp (xCa (A:=fun _:Fin n=>ℝ) i)).continuousAt).continuousWithinAt}
   {refine continuousOn_finsetProd _ fun j _ y hy => ?_
    exact (ContinuousAt.comp (g:=fun x:ℝ=>(x:ℂ)^((γ j:ℂ)*s₀+(μ j:ℂ))) (f:=fun y:Fin n->ℝ=>y j) (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (hy j trivial).1.ne')) (xCa j).continuousAt).continuousWithinAt}
  have hw:Continuous (fun y=>deriv (fun z=>A z y) s₀):=by
   obtain ⟨d,c,hc,_,ji⟩:=hA
   have heq_d:(fun y=>deriv (fun z=>A z y) s₀)=fun y =>
     Complex.exp (s₀*ψ y)*(ψ y * ∑ k:Fin d,s₀^k.1*c k y +
      ∑ k:Fin d,(k.1:ℂ)*s₀^(k.1-1)*c k y):=by
    ext y
    have j9:(fun z=>A z y)=fun z=>Complex.exp (z*ψ y) * ∑ k:Fin d,z^k.1*c k y :=
     funext fun z=>ji z y
    rw[j9]
    have jf:HasDerivAt (fun z:ℂ=>Complex.exp (z*ψ y)) (Complex.exp (s₀*ψ y)*ψ y) s₀:=by
     have:=(Complex.hasDerivAt_exp (s₀*ψ y)).comp s₀ ((hasDerivAt_id s₀).mul_const (ψ y));simpa[xCd,mul_comm] using this
    have jg:HasDerivAt (fun z:ℂ => ∑ k:Fin d,z^k.1*c k y)
      (∑ k:Fin d,(k.1:ℂ)*s₀^(k.1-1)*c k y) s₀ :=
     HasDerivAt.fun_sum fun k _=>(hasDerivAt_pow k.1 s₀).mul_const (c k y)
    have hd:HasDerivAt (fun z:ℂ=>Complex.exp (z*ψ y) * ∑ k:Fin d,z^k.1*c k y)
      ((Complex.exp (s₀*ψ y)*ψ y)*(∑ k:Fin d,s₀^k.1*c k y)+Complex.exp (s₀*ψ y)*(∑ k:Fin d,(k.1:ℂ)*s₀^(k.1-1)*c k y)) s₀ :=
     jf.mul jg
    rw[hd.deriv];ring
   rw[heq_d];refine (Complex.continuous_exp.comp (xCc.mul j0.continuous)).mul ?_;refine (j0.continuous.mul (continuous_finsetSum _ fun k _=>xCc.mul (hc k).continuous)).add ?_;exact continuous_finsetSum _ fun k _=>xCc.mul (hc k).continuous
  exact (hZ.mul (hA.contDiff_y j0 s₀).continuous.aestronglyMeasurable).add
   ((hh s₀).mul hw.aestronglyMeasurable)
 have hB:Integrable (F s₀) (volume.restrict (q2 R)):=by
  refine Integrable.mono' (integrableOn_const (C:=h3^n*CA) (hs:=qU.ne))
   (h6 s₀) ?_
  filter_upwards [ae_restrict_mem (q7 R)] with y hy
  rw[norm_mul]
  have hu:y∈Icc (0:Fin n->ℝ) (fun _=>R) :=
   ⟨fun j=>(hy j trivial).1.le,fun j=>(hy j trivial).2.le⟩
  exact mul_le_mul (hD s₀ (mem_closedBall_self j1.le) y hy)
   (jd s₀ (by linarith) y hu).1 (norm_nonneg _) (by positivity)
 have hT:=(hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s₀ j1) (Eventually.of_forall h6) hB jn
  (by filter_upwards [ae_restrict_mem (q7 R)] with y hy s hs;exact hF y hy s hs)
  (integrableOn_const (hs:=qU.ne))
  (by filter_upwards [ae_restrict_mem (q7 R)] with y hy s hs;exact hm y hy s hs)).2
 exact hT.differentiableAt.differentiableWithinAt
lemma z0 {n:ℕ} (γ ν:Fin n->ℕ) (N:ℕ) (h0:ℂ) :
  XAa ℂ (qq γ ν N) h0:=by
 unfold qq
 refine xAp _ fun i _=>xAp _ fun j _=>by fun_prop
lemma zV {n:ℕ} (γ ν:Fin n->ℕ) (N:ℕ) (h1:ℂ) :
  xMo (qq γ ν N) h1 ≤ (n : ℤ):=by
 have h2:∀ (a b:ℂ),XAa ℂ (fun s:ℂ=>a*s+b) h1:=fun a b=>by fun_prop
 have h4:∀ (a b:ℂ),a≠0 →
   xMo (fun s:ℂ=>a*s+b) h1 =
    if a*h1+b=0 then ((1 : ℤ):WithTop ℤ) else ((0 : ℤ):WithTop ℤ):=by
  intro a b ha
  split_ifs with h0
  {have h9:(fun s:ℂ=>a*s+b)=fun s=>(s-h1)^(1 : ℤ)*a:=by
    ext s;simp only[zpow_one];linear_combination h0
   rw[h9,meromorphicOrderAt_eq_int_iff (by fun_prop)];exact ⟨fun _=>a,xAc,ha,Eventually.of_forall fun s=>by simp[mul_comm]⟩}
  {rw[(h2 a b).meromorphicOrderAt_eq,(h2 a b).analyticOrderAt_eq_zero.mpr h0];rfl}
 unfold qq
 have h6:xMo
   (fun s => ∏ i∈xUv.filter (fun i:Fin n=>0 < γ i),∏ j∈xRg N,((γ i:ℂ)*s+(ν i:ℂ)+(j+1:ℂ))) h1 =
   ∑ i∈xUv.filter (fun i:Fin n=>0 < γ i),
    xMo (fun s => ∏ j∈xRg N,((γ i:ℂ)*s+(ν i:ℂ)+(j+1:ℂ))) h1:=by
  have hg:(fun s => ∏ i∈xUv.filter (fun i:Fin n=>0 < γ i),∏ j∈xRg N,((γ i:ℂ)*s+(ν i:ℂ)+(j+1:ℂ))) =
    ∏ i∈xUv.filter (fun i:Fin n=>0 < γ i),
     fun s => ∏ j∈xRg N,((γ i:ℂ)*s+(ν i:ℂ)+(j+1:ℂ)):=by
   ext s;simp
  rw[hg]
  exact meromorphicOrderAt_prod fun i _ =>
   (xAp (xRg N) fun j _=>by fun_prop).meromorphicAt
 rw[h6]
 have h3:∀ i∈xUv.filter (fun i:Fin n=>0 < γ i),
   xMo (fun s => ∏ j∈xRg N,((γ i:ℂ)*s+(ν i:ℂ)+(j+1:ℂ))) h1 ≤ (1 : ℤ):=by
  intro i hi;have he:(γ i:ℂ)≠0:=Nat.cast_ne_zero.mpr (xMf.mp hi).2.ne'
  have h7:xMo
    (fun s => ∏ j∈xRg N,((γ i:ℂ)*s+(ν i:ℂ)+(j+1:ℂ))) h1 =
    ∑ j∈xRg N,xMo (fun s=>(γ i:ℂ)*s+((ν i:ℂ)+(j+1:ℂ))) h1:=by
   have h9:(fun s => ∏ j∈xRg N,((γ i:ℂ)*s+(ν i:ℂ)+(j+1:ℂ))) =
     ∏ j∈xRg N,fun s=>(γ i:ℂ)*s+((ν i:ℂ)+(j+1:ℂ)):=by
    ext s;simp only[Finset.prod_apply];refine xPc rfl fun j _=>by ring
   rw[h9];exact meromorphicOrderAt_prod fun j _=>(h2 _ _).meromorphicAt
  rw[h7]
  have hc:∀ j∈xRg N,
    xMo (fun s=>(γ i:ℂ)*s+((ν i:ℂ)+(j+1:ℂ))) h1 =
     if (γ i:ℂ)*h1+((ν i:ℂ)+(j+1:ℂ))=0 then ((1 : ℤ):WithTop ℤ) else ((0 : ℤ):WithTop ℤ) :=
   fun j _=>h4 _ _ he
  rw[xSc rfl hc]
  by_cases hf:∃ j∈xRg N,(γ i:ℂ)*h1+((ν i:ℂ)+(j+1:ℂ))=0
  {obtain ⟨h5,h8,h0⟩:=hf
   have hb:∀ j∈xRg N,(γ i:ℂ)*h1+((ν i:ℂ)+(j+1:ℂ))=0->j=h5:=by
    intro j _ hh
    have h9:(j:ℂ)=(h5:ℂ):=by linear_combination hh-h0
    exact Nat.cast_injective h9
   rw[Finset.sum_eq_single h5]
   {simp[h0]}
   {intro j hj hk
    have hd:(γ i:ℂ)*h1+((ν i:ℂ)+(j+1:ℂ))≠0 :=
     fun h=>hk (hb j hj h)
    simp[hd]}
   {intro hnot;exact absurd h8 hnot}}
  {push Not at hf
   have h0 : ∑ j∈xRg N,
     (if (γ i:ℂ)*h1+((ν i:ℂ)+(j+1:ℂ))=0 then ((1 : ℤ):WithTop ℤ) else ((0 : ℤ):WithTop ℤ))=0 :=
    xSz fun j hj=>by simp[hf j hj]
   rw[h0]
   exact_mod_cast (zero_le_one:(0 : ℤ) ≤ 1)}
 calc ∑ i∈xUv.filter (fun i:Fin n=>0 < γ i),
       xMo (fun s => ∏ j∈xRg N,((γ i:ℂ)*s+(ν i:ℂ)+(j+1:ℂ))) h1
     ≤ ∑ _i∈xUv.filter (fun i:Fin n=>0 < γ i),((1 : ℤ):WithTop ℤ) :=
       xSs h3
   _=(((xUv.filter (fun i:Fin n=>0 < γ i)).card : ℤ):WithTop ℤ):=by
       rw[Finset.sum_const,← WithTop.coe_nsmul,nsmul_eq_mul,mul_one]
   _ ≤ ((n : ℤ):WithTop ℤ):=by
       exact_mod_cast (Finset.card_le_univ _).trans (by simp)
theorem zZ {n:ℕ} {R:ℝ} (hR:0 < R)
  (γ ν:Fin n->ℕ) {ψ Φ:(Fin n->ℝ)->ℂ}
  (j3:XCd ℝ (⊤ : ℕ∞) ψ) (j4:XCd ℝ (⊤ : ℕ∞) Φ)
  (hk:xTs Φ⊆ball (0:Fin n->ℝ) R) :
  ∃ F:ℂ->ℂ,Meromorphic F ∧
   (∀ s:ℂ,0 ≤ s.re->F s = ∫ y in {y:Fin n->ℝ | ∀ i,0 < y i},((∏ i:Fin n,(y i:ℂ)^((γ i:ℂ)*s+(ν i:ℂ)))*Complex.exp (s*ψ y))*Φ y) ∧
   ∀ h5:ℂ,((-(n : ℤ) : ℤ):WithTop ℤ) ≤ xMo F h5:=by
 let hJ:ℂ->(Fin n->ℝ)->ℂ:=fun s y=>Complex.exp (s*ψ y)*Φ y
 have hM:Q6 R ψ hJ:=⟨1,fun _=>Φ,fun _=>j4,fun _=>hk,fun s y=>by simp[hJ]⟩
 choose A_seq hA_nice hA_ibp using fun N:ℕ=>q11 hR γ ν j3 hM N
 let G:ℕ->ℂ->ℂ:=fun N s =>
  ∫ y in q2 R,
   (∏ j:Fin n,(y j:ℂ)^((γ j:ℂ)*s+(ν j+(if 0 < γ j then N else 0):ℕ))) *
    A_seq N s y
 let M:ℕ := ∑ i:Fin n,γ i+1;have hg:0 < M:=Nat.succ_pos _;let U:ℕ->Set ℂ:=fun N=>{s:ℂ | -((N:ℝ)/(M:ℝ)) < s.re}
 have hD:∀ N,IsOpen (U N):=fun N=>isOpen_lt xCc continuous_re
 have hC:∀ N,IsPreconnected (U N):=fun N =>
  (convex_halfSpace_re_gt _).isPreconnected
 have he:∀ N,XAo ℂ (G N) (U N):=by
  intro N
  refine zU hR γ (fun j=>ν j+if 0 < γ j then N else 0)
   j3 (hA_nice N) (U N) (hD N) fun s hs i hi => ?_
  have jb : -((N:ℝ)/(M:ℝ)) < s.re:=hs
  have hv:(γ i:ℝ) < (M:ℝ):=by
   have h1:γ i ≤ ∑ j:Fin n,γ j:=xSl (fun _ _=>Nat.zero_le _) (xFu i)
   exact_mod_cast Nat.lt_succ_of_le h1
  simp only[hi,↓reduceIte,Nat.cast_add]
  have h1 : -((N:ℝ)) < (γ i:ℝ)*s.re:=by
   by_cases hT:0 ≤ s.re
   {by_cases hN:N=0
    {subst hN;simp only[Nat.cast_zero,zero_div,neg_zero] at jb ⊢;exact mul_pos (Nat.cast_pos.mpr hi) jb}
    {have h0:0 ≤ (γ i:ℝ)*s.re:=by positivity
     linarith [show (0:ℝ) < (N:ℝ) from Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)]}}
   {push Not at hT
    have h2:(γ i:ℝ)*s.re > (M:ℝ)*s.re :=
     mul_lt_mul_of_neg_right hv hT
    have h3:(M:ℝ)*(-((N:ℝ)/(M:ℝ))) < (M:ℝ)*s.re :=
     mul_lt_mul_of_pos_left jb (Nat.cast_pos.mpr hg)
    have h4:(M:ℝ)*(-((N:ℝ)/(M:ℝ))) = -(N:ℝ):=by
     field_simp[ne_of_gt (Nat.cast_pos.mpr hg:(0:ℝ) < M)]
    linarith}
  linarith [Nat.cast_nonneg (α:=ℝ) (ν i)]
 have hn:∀ {h8 h7},h8 ≤ h7->U h8⊆U h7:=by
  intro h8 h7 hI s hs
  have jc:(h8:ℝ)/(M:ℝ) ≤ (h7:ℝ)/(M:ℝ) :=
   div_le_div_of_nonneg_right (Nat.cast_le.mpr hI) (Nat.cast_nonneg _)
  change -((h7:ℝ)/(M:ℝ)) < s.re;have jb : -((h8:ℝ)/(M:ℝ)) < s.re:=hs;linarith
 have hd:∀ N (s:ℂ),0 ≤ s.re->qq γ ν N s≠0:=by
  intro N s hs;unfold qq;rw[Finset.prod_ne_zero_iff];intro i hi;rw[Finset.prod_ne_zero_iff];intro j _ h0;have hT:=congrArg Complex.re h0;simp only[add_re,mul_re,natCast_re,natCast_im,zero_mul,xS0,one_re,zero_re] at hT;have:0 ≤ (γ i:ℝ)*s.re:=mul_nonneg (Nat.cast_nonneg _) hs;have:0 ≤ (ν i:ℝ):=Nat.cast_nonneg _;have:0 ≤ (j:ℝ):=Nat.cast_nonneg _;linarith
 have hH:∀ h8 h7 (s:ℂ),s∈U (min h8 h7) →
   qq γ ν h7 s*G h8 s=qq γ ν h8 s*G h7 s:=by
  intro h8 h7 s hs;let Diff:ℂ->ℂ:=fun z=>qq γ ν h7 z*G h8 z-qq γ ν h8 z*G h7 z
  have hf:∀ N,XAo ℂ (qq γ ν N) Set.univ:=fun N z _ =>
   z0 γ ν N z
  have hp:XAo ℂ Diff (U (min h8 h7)):=by
   refine ((hf h7).mono (subset_univ _) |>.mul ((he h8).mono (hn (xMl _ _)))).sub ?_;exact (hf h8).mono (subset_univ _) |>.mul ((he h7).mono (hn (xMr0 _ _)))
  have hK:(1:ℂ)∈U (min h8 h7):=by
   change -(((min h8 h7:ℕ):ℝ)/(M:ℝ)) < (1:ℂ).re
   have ja:0 ≤ ((min h8 h7:ℕ):ℝ)/(M:ℝ):=by positivity
   rw[Complex.one_re];linarith
  have hw:Diff =ᶠ[𝓝 (1:ℂ)] 0:=by
   have hq:IsOpen {z:ℂ | 0 < z.re}:=isOpen_lt xCc continuous_re
   filter_upwards [hq.mem_nhds (show (0:ℝ) < (1:ℂ).re by simp)] with z hz
   change qq γ ν h7 z*G h8 z-qq γ ν h8 z*G h7 z=0;dsimp only[G];rw[← hA_ibp h8 z hz.le,← hA_ibp h7 z hz.le];ring
  exact sub_eq_zero.mp (hp.eqOn_zero_of_preconnected_of_eventuallyEq_zero (hC (min h8 h7)) hK hw hs)
 let Nof:ℂ->ℕ:=fun s=>M*(Nat.ceil (max 0 (-s.re))+1)
 have hy:∀ s:ℂ,s∈U (Nof s):=by
  intro s;change -((Nof s:ℝ)/(M:ℝ)) < s.re
  have hF:(Nof s:ℝ)/(M:ℝ)=(Nat.ceil (max 0 (-s.re)):ℝ)+1:=by
   dsimp[Nof];push_cast;field_simp[ne_of_gt (Nat.cast_pos.mpr hg:(0:ℝ) < M)]
  rw[hF]
  have hI : -s.re ≤ (Nat.ceil (max 0 (-s.re)):ℝ) :=
   (xXr 0 (-s.re)).trans (Nat.le_ceil _)
  linarith
 let F:ℂ->ℂ:=fun s=>G (Nof s) s/qq γ ν (Nof s) s
 have hA:∀ h5:ℂ,∃ h6:ℕ,h5∈U h6 ∧
   F =ᶠ[𝓝[≠] h5] fun s=>G h6 s/qq γ ν h6 s:=by
  intro h5;let h6:ℕ:=M*(Nat.ceil (max 0 (-h5.re+2))+2)
  have h9:h5∈U h6:=by
   change -((h6:ℝ)/(M:ℝ)) < h5.re
   have hF:(h6:ℝ)/(M:ℝ)=(Nat.ceil (max 0 (-h5.re+2)):ℝ)+2:=by
    dsimp[h6];push_cast;field_simp[ne_of_gt (Nat.cast_pos.mpr hg:(0:ℝ) < M)]
   rw[hF]
   have hI : -h5.re+2 ≤ (Nat.ceil (max 0 (-h5.re+2)):ℝ) :=
    (xXr 0 _).trans (Nat.le_ceil _)
   linarith
  refine ⟨h6,h9,?_⟩;have hf:XAa ℂ (qq γ ν h6) h5:=z0 γ ν h6 h5
  have hx:∀ᶠ s in 𝓝[≠] h5,qq γ ν h6 s≠0:=by
   rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | hO
   {exfalso
    have hu:XAo ℂ (qq γ ν h6) Set.univ:=fun z _ =>
     z0 γ ν h6 z
    have j6:=hu.eqOn_zero_of_preconnected_of_eventuallyEq_zero
     isPreconnected_univ (mem_univ h5) h0 (mem_univ (1:ℂ))
    exact hd h6 1 (by simp) j6}
   {exact hO}
  have hG:∀ {h8 h7} (hI:h8 ≤ h7) (s:ℂ),qq γ ν h7 s≠0->qq γ ν h8 s≠0:=by
   intro h8 h7 hI s hO;unfold qq at hO ⊢;rw[Finset.prod_ne_zero_iff] at hO ⊢;intro i hi;rw[Finset.prod_ne_zero_iff];intro j hj;have jd:j∈xRg h7:=xMr.mpr (lt_of_lt_of_le (xMr.mp hj) hI);exact (Finset.prod_ne_zero_iff.mp (hO i hi)) j jd
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds h5 zero_lt_one),hx] with s hs hD0
  have ho:Nof s ≤ h6:=by
   dsimp[Nof,h6];refine Nat.mul_le_mul_left M ?_
   have hP : -s.re ≤ -h5.re+2:=by
    have h1 : |s.re-h5.re| < 1:=by
     calc |s.re-h5.re| = |(s-h5).re| := by simp
       _ ≤ ‖s-h5‖ := Complex.abs_re_le_norm _
       _ < 1:=by simpa[xMb,xDn] using hs
    linarith [(abs_lt.mp h1).1]
   have j2:Nat.ceil (max 0 (-s.re)) ≤ Nat.ceil (max 0 (-h5.re+2)) :=
    Nat.ceil_mono (max_le_max_left 0 hP)
   omega
  have j5:qq γ ν (Nof s) s≠0:=hG ho s hD0;have j8:=hH (Nof s) h6 s (by rw[min_eq_left ho];exact hy s);dsimp[F];rw[div_eq_div_iff j5 hD0]
  linear_combination j8
 refine ⟨F,?_,?_,?_⟩
 {intro h5;obtain ⟨h6,h9,hU⟩:=hA h5;have hW:MeromorphicAt (G h6) h5:=(he h6 h5 h9).meromorphicAt;have hX:MeromorphicAt (qq γ ν h6) h5:=(z0 γ ν h6 h5).meromorphicAt;exact (hW.div hX).congr hU.symm}
 {intro s hs;have j0:=hd (Nof s) s hs;have hY:=hA_ibp (Nof s) s hs;dsimp[F];rw[div_eq_iff j0];dsimp only[G];rw[← hY,mul_comm];congr 1
  have hB:MeasurableSet {y:Fin n->ℝ | ∀ i,0 < y i}:=by
   have j7:{y:Fin n->ℝ | ∀ i,0 < y i}=Set.univ.pi fun _:Fin n=>Ioi (0:ℝ):=by
    ext y;simp
   rw[j7];exact MeasurableSet.univ_pi fun _=>measurableSet_Ioi
  rw[← integral_indicator hB,← integral_indicator (q7 R)];refine integral_congr_ae (ae_of_all _ fun y => ?_)
  by_cases hc:∀ i:Fin n,0 < y i
  {by_cases hl:y∈q2 (n:=n) R
   {simp[hc,hl,hJ,mul_assoc]}
   {have hh:y ∉ ball (0:Fin n->ℝ) R:=by
     intro hS;apply hl;intro i _;rw[mB0 hR] at hS;have hi:=hS i;rw[xRa,xA0 (hc i)] at hi;exact ⟨hc i,hi⟩
    have hV:Φ y=0:=xNt (fun h=>hh (hk h));simp[hc,hl,hV]}}
  {have hm:y ∉ q2 (n:=n) R:=fun h=>hc fun i=>(h i trivial).1
   simp[hc,hm]}}
 {intro h5;obtain ⟨h6,h9,hU⟩:=hA h5;have hL:XAa ℂ (G h6) h5:=he h6 h5 h9;have hZ:XAa ℂ (qq γ ν h6) h5:=z0 γ ν h6 h5;rw[meromorphicOrderAt_congr hU];change ((-(n : ℤ) : ℤ):WithTop ℤ) ≤ xMo (G h6/qq γ ν h6) h5;rw[meromorphicOrderAt_div hL.meromorphicAt hZ.meromorphicAt];have hQ:((0 : ℤ):WithTop ℤ) ≤ xMo (G h6) h5:=hL.meromorphicOrderAt_nonneg
  have hE:xMo (qq γ ν h6) h5 ≤ ((n : ℤ):WithTop ℤ) :=
   zV γ ν h6 h5
  have ht:xMo (qq γ ν h6) h5 ≠ ⊤ :=
   ne_top_of_le_ne_top (WithTop.coe_ne_top) hE
  lift xMo (qq γ ν h6) h5 to ℤ using ht with b hb
  have j1:b ≤ (n : ℤ):=WithTop.coe_le_coe.mp hE
  cases ha:xMo (G h6) h5 with
  | top=>simp
  | coe a =>
   have j9:0 ≤ a:=WithTop.coe_le_coe.mp (ha ▸ hQ);change ((-(n : ℤ) : ℤ):WithTop ℤ) ≤ ((a-b : ℤ):WithTop ℤ);exact WithTop.coe_le_coe.mpr (by omega)}
end N9
open scoped Topology BigOperators Classical
open Set Filter Metric MeasureTheory Complex
open N0 N3 N4 N9
namespace N5
def q5 (n:ℕ):Set (Fin n->ℝ):={y:Fin n->ℝ | ∀ i,0 < y i}
def qk (n:ℕ):Set (Fin n->ℝ):={y:Fin n->ℝ | ∀ i,0 ≤ y i}
lemma qh (n:ℕ):MeasurableSet (q5 n):=by
 have h0:q5 n=Set.univ.pi fun _:Fin n=>Ioi (0:ℝ):=by ext y;simp[q5]
 rw[h0];exact MeasurableSet.univ_pi fun _=>measurableSet_Ioi
lemma qK {n:ℕ} (r:ℝ):q2 (n:=n) r⊆q5 n :=
 fun _ hy i=>(hy i trivial).1
lemma q9 {n:ℕ} {r:ℝ} (hr:0 < r):q2 (n:=n) r⊆ball 0 r:=by
 intro y hy;rw[mB0 hr];intro i;have hi:=hy i trivial;rw[xRa,xA0 hi.1];exact hi.2
lemma qu {n:ℕ} {r:ℝ} (hr:0 < r) :
  q2 (n:=n) r=q5 n∩ball 0 r:=by
 ext y;constructor
 {intro hy;exact ⟨qK r hy,q9 hr hy⟩}
 {rintro ⟨q17,hball⟩ i _;rw[mB0 hr] at hball;have hi:=hball i;rw[xRa,xA0 (q17 i)] at hi;exact ⟨q17 i,hi⟩}
lemma zr {n:ℕ} {U:Set (Fin n->ℝ)} (hU:IsOpen U)
  {f φ:(Fin n->ℝ)->ℝ} (hf:XCdo ℝ (⊤ : ℕ∞) f U)
  (h6:XCd ℝ (⊤ : ℕ∞) φ) (q1n:xTs φ⊆U) :
  XCd ℝ (⊤ : ℕ∞) (fun y=>if y∈U then f y*φ y else 0) ∧
  xTs (fun y=>if y∈U then f y*φ y else 0)⊆xTs φ:=by
 classical
 let g:(Fin n->ℝ)->ℝ:=fun y=>if y∈U then f y*φ y else 0
 have h1:Function.support g⊆Function.support φ:=by
  intro y hy;simp only[xMs,g] at hy ⊢
  split_ifs at hy with h
  {exact fun h0=>hy (by simp[h0])}
  {exact absurd rfl hy}
 refine ⟨?_,closure_minimal (h1.trans subset_closure) isClosed_closure⟩;rw[contDiff_iff_contDiffAt];intro y
 by_cases hy:y∈U
 {have h4:g =ᶠ[𝓝 y] fun z=>f z*φ z:=by
   filter_upwards [hU.mem_nhds hy] with z hz
   simp[g,hz]
  exact ((hf.contDiffAt (hU.mem_nhds hy)).mul h6.contDiffAt).congr_of_eventuallyEq h4}
 {have h3:y ∉ xTs φ:=fun h=>hy (q1n h)
  have h2:IsOpen (xTs φ)ᶜ := isClosed_closure.isOpen_compl
  have h4:g =ᶠ[𝓝 y] fun _=>(0:ℝ):=by
   filter_upwards [h2.mem_nhds h3] with z hz
   have h5:φ z=0:=xNt hz;simp[g,h5]
  exact contDiffAt_const.congr_of_eventuallyEq h4}
lemma q0q {α:Type*} [TopologicalSpace α] (f g:α->ℝ) :
  xTs (fun x=>f x*g x)⊆xTs f :=
 closure_minimal (fun x hx=>subset_closure fun h0=>hx (by simp[h0])) isClosed_closure
lemma tsupport_mul_subset_right {α:Type*} [TopologicalSpace α] (f g:α->ℝ) :
  xTs (fun x=>f x*g x)⊆xTs g :=
 closure_minimal (fun x hx=>subset_closure fun h0=>hx (by simp[h0])) isClosed_closure
lemma q3 {n:ℕ} {φ:(Fin n->ℝ)->ℝ} {p:Fin n->ℝ} {r:ℝ}
  (h:xTs φ⊆ball p r):XHc φ:=by
 rw[XHc];exact (isCompact_closedBall p r).of_isClosed_subset isClosed_closure (h.trans xBc)
lemma qH {n:ℕ} {φ:(Fin n->ℝ)->ℝ} {r:ℝ} (hr:0 < r)
  (h:xTs φ⊆ball 0 r) :
  ∃ h0:ℝ,0 < h0/\h0 < r/\xTs φ⊆closedBall 0 h0:=by
 by_cases h5:(xTs φ).Nonempty
 {have h2:IsCompact (xTs φ):=q3 h;obtain ⟨x₀,h3,h4⟩:=h2.exists_isMaxOn h5 continuous_norm.continuousOn
  have h1:‖x₀‖ < r:=by simpa[xMb,xDn] using h h3
  set h0:ℝ:=max (r/2) ‖x₀‖;refine ⟨h0,lt_of_lt_of_le (half_pos hr) (xXl _ _),max_lt (half_lt_self hr) h1,fun x hx => ?_⟩;rw[xMc,xDn,xS0];exact (h4 hx).trans (xXr _ _)}
 {rw[Set.not_nonempty_iff_eq_empty] at h5;refine ⟨r/2,half_pos hr,half_lt_self hr,by simp[h5]⟩}
lemma zm {n m:ℕ} {U:Set (Fin n->ℝ)} (hU:IsOpen U)
  {Φ:(Fin n->ℝ)->(Fin m->ℝ)} (h4:XCo Φ U)
  {g:(Fin m->ℝ)->ℂ} (hg:Measurable g) :
  Measurable (fun x:Fin n->ℝ=>if x∈U then g (Φ x) else 0):=by
 classical
 have h1:Measurable (fun x:U=>Φ x.1):=(continuousOn_iff_continuous_domRestrict.mp h4).measurable;have h2:Measurable (fun x:U=>g (Φ x.1)):=hg.comp h1;intro s hs
 have h3:(fun x:Fin n->ℝ=>if x∈U then g (Φ x) else 0) ⁻¹' s =
   (Subtype.val '' ((fun x:U=>g (Φ x.1)) ⁻¹' s))∪(if (0:ℂ)∈s then Uᶜ else ∅):=by
  ext x;simp only[mem_preimage,mem_union,mem_image,Subtype.exists]
  by_cases hx:x∈U
  {simp only[hx,↓reduceIte];constructor
   {intro h;left;exact ⟨x,hx,h,rfl⟩}
   {rintro (⟨y,_,hy,rfl⟩ | h)
    {exact hy}
    {split_ifs at h with h0
     {exact absurd hx h}
     {exact absurd h (Set.notMem_empty x)}}}}
  {simp only[hx,↓reduceIte];constructor
   {intro h;right;simp[h,hx]}
   {rintro (⟨y,hy,_,rfl⟩ | h)
    {exact absurd hy hx}
    {split_ifs at h with h0
     {exact h0}
     {exact absurd h (Set.notMem_empty x)}}}}
 rw[h3];refine MeasurableSet.union ?_ ?_
 {exact (MeasurableEmbedding.subtype_coe hU.measurableSet).measurableSet_image.mpr (h2 hs)}
 {split_ifs;exact hU.measurableSet.compl;exact MeasurableSet.empty}
noncomputable def qb {n:ℕ} (p:Fin n->ℝ) (r:ℝ) (x:Fin n->ℝ):ℝ :=
 ∏ i:Fin n,zf (p i-3*r/4) (p i+3*r/4) (x i)
lemma q0M {n:ℕ} {ι:Type*} (s:Finset ι)
  {f:ι->(Fin n->ℝ)->ℝ} (hf:∀ i∈s,XCd ℝ (⊤ : ℕ∞) (f i)) :
  XCd ℝ (⊤ : ℕ∞) (fun x => ∏ i∈s,f i x):=by
 induction s using Finset.induction_on with
 | empty=>simpa using contDiff_const
 | @insert a s ha ih =>
  have h0:(fun x => ∏ i∈insert a s,f i x)=fun x=>f a x * ∏ i∈s,f i x:=by
   ext x;exact Finset.prod_insert ha
  rw[h0];exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi=>hf i (xMi hi))
lemma zP {n:ℕ} {ι:Type*} (s:Finset ι) {U:Set (Fin n->ℝ)}
  {f:ι->(Fin n->ℝ)->ℝ} (hf:∀ i∈s,XCdo ℝ (⊤ : ℕ∞) (f i) U) :
  XCdo ℝ (⊤ : ℕ∞) (fun x => ∏ i∈s,f i x) U:=by
 induction s using Finset.induction_on with
 | empty=>simpa using contDiffOn_const
 | @insert a s ha ih =>
  have h0:(fun x => ∏ i∈insert a s,f i x)=fun x=>f a x * ∏ i∈s,f i x:=by
   ext x;exact Finset.prod_insert ha
  rw[h0];exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi=>hf i (xMi hi))
lemma q0G {n:ℕ} {ι:Type*} (s:Finset ι) {U:Set (Fin n->ℝ)}
  {f:ι->(Fin n->ℝ)->ℝ} (hf:∀ i∈s,XCdo ℝ (⊤ : ℕ∞) (f i) U) :
  XCdo ℝ (⊤ : ℕ∞) (fun x => ∑ i∈s,f i x) U:=by
 induction s using Finset.induction_on with
 | empty=>simpa using contDiffOn_const
 | @insert a s ha ih =>
  have h0:(fun x => ∑ i∈insert a s,f i x)=fun x=>f a x + ∑ i∈s,f i x:=by
   ext x;exact Finset.sum_insert ha
  rw[h0];exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi=>hf i (xMi hi))
lemma qm {n:ℕ} (p:Fin n->ℝ) (r:ℝ) :
  XCd ℝ (⊤ : ℕ∞) (qb p r):=by
 unfold qb;exact q0M xUv fun i _=>(zE _ _).comp (contDiff_apply ℝ ℝ i)
lemma qj {n:ℕ} {p x:Fin n->ℝ} {r:ℝ} (hr:0 < r)
  (hx:x∈closedBall p (r/4)):qb p r x=1:=by
 unfold qb;refine xPo fun i _ => ?_
 rw[xMc,xDn,xPle (by positivity)] at hx;have hi:=hx i;simp only[xPb,xRa,abs_le] at hi;exact zM (by linarith) (by linarith) (by linarith)
lemma qf {n:ℕ} {p:Fin n->ℝ} {r:ℝ} (hr:0 < r) :
  xTs (qb p r)⊆ball p r:=by
 have h2:Function.support (qb p r)⊆closedBall p (3*r/4):=by
  intro x hx;rw[xMc,xDn,xPle (by positivity)];intro i;simp only[xMs,qb,ne_eq] at hx
  have hi:zf (p i-3*r/4) (p i+3*r/4) (x i)≠0:=fun h0 =>
   hx (Finset.prod_eq_zero (xFu i) h0)
  have h1:=zH (a:=p i-3*r/4) (b:=p i+3*r/4) (by linarith)
   (subset_closure hi)
  simp only[xPb,xRa,abs_le];exact ⟨by linarith [h1.1],by linarith [h1.2]⟩
 exact (closure_minimal h2 isClosed_closedBall).trans (closedBall_subset_ball (by linarith))
structure Q4 (n:ℕ) where
 r:ℝ
 hr:0 < r
 π:(Fin n->ℂ)->(Fin n->ℂ)
 ν:Fin n->ℕ
 φ:(Fin n->ℝ)->ℝ
 q1o:XCd ℝ (⊤ : ℕ∞) φ
 q1n:xTs φ⊆ball 0 r
lemma qn {n:ℕ} (c:Q4 n) (h:(Fin n->ℝ)->ℂ) :
  ∫ y in q2 c.r,(((∏ i:Fin n,y i^c.ν i)*c.φ y:ℝ):ℂ)*h y =
   ∫ y in q5 n,(((∏ i:Fin n,y i^c.ν i)*c.φ y:ℝ):ℂ)*h y:=by
 rw[← integral_indicator (q7 c.r),← integral_indicator (qh n)];congr 1;ext y
 by_cases h1:y∈q2 c.r <;> by_cases h2:y∈q5 n <;> simp only[Set.indicator,h1,h2,↓reduceIte]
 {exact absurd (qK c.r h1) h2}
 {have h0:y ∉ ball (0:Fin n->ℝ) c.r:=fun hb =>
   h1 (by rw[qu c.hr];exact ⟨h2,hb⟩)
  have h3:y ∉ xTs c.φ:=fun hs=>h0 (c.q1n hs)
  rw[xNt h3];simp}
lemma qZ {n:ℕ} {U:Set (Fin n->ℝ)} (c:Q4 n)
  (ha:Q1 c.π (ball 0 c.r) U)
  {g:(Fin n->ℝ)->ℂ} (hg:Measurable g) {M:ℝ} (hM:∀ x,‖g x‖ ≤ M) :
  IntegrableOn (fun y:Fin n->ℝ=>(((∏ i:Fin n,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y))
   (q5 n) volume:=by
 let f:(Fin n->ℝ)->ℂ:=fun y =>
  (((∏ i:Fin n,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y)
 have h4:Measurable (fun y:Fin n->ℝ=>if y∈ball 0 c.r then g (q1 c.π y) else 0) :=
  zm xOb ha.q18 hg
 have h3:Continuous (fun y:Fin n->ℝ=>(((∏ i:Fin n,y i^c.ν i)*c.φ y:ℝ):ℂ)) :=
  Complex.continuous_ofReal.comp ((continuous_finsetProd _ fun i _=>(xCa i).pow _).mul c.q1o.continuous)
 have h9:f=fun y=>(((∏ i:Fin n,y i^c.ν i)*c.φ y:ℝ):ℂ) *
   (if y∈ball 0 c.r then g (q1 c.π y) else 0):=by
  ext y;dsimp[f]
  split_ifs with hb
  {rfl}
  {have h0:c.φ y=0:=xNt fun hs=>hb (c.q1n hs)
   simp[h0]}
 have h6:Measurable f:=by
  rw[h9];exact h3.measurable.mul h4
 obtain ⟨C,hC⟩:=(isCompact_closedBall (0:Fin n->ℝ) c.r).exists_bound_of_continuousOn
  h3.continuousOn
 have h7:∀ y∈q2 c.r,‖f y‖ ≤ max C 0*max M 0:=by
  intro y hy;have h8:y∈closedBall (0:Fin n->ℝ) c.r:=xBc (q9 c.hr hy);dsimp[f];rw[norm_mul]
  exact mul_le_mul ((hC y h8).trans (xXl C 0))
   ((hM _).trans (xXl M 0)) (norm_nonneg _) (xXr C 0)
 have h5:IntegrableOn f (q2 c.r) volume:=by
  refine Integrable.mono' (integrableOn_const (C:=max C 0*max M 0) (hs:=qU.ne))
   h6.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (q7 c.r)] with y hy
  exact h7 y hy
 change IntegrableOn f (q5 n) volume;rw[← integrable_indicator_iff (qh n)];rw[← integrable_indicator_iff (q7 c.r)] at h5
 have hc:(q5 n).indicator f=(q2 c.r).indicator f:=by
  ext y
  by_cases h1:y∈q5 n <;> by_cases h2:y∈q2 c.r <;> simp only[Set.indicator,h1,h2,↓reduceIte]
  {have hd:y ∉ ball (0:Fin n->ℝ) c.r:=fun hb =>
    h2 (by rw[qu c.hr];exact ⟨h1,hb⟩)
   have h0:c.φ y=0:=xNt fun hs=>hd (c.q1n hs)
   simp[f,h0]}
  {exact absurd (qK c.r h2) h1}
 rwa[hc]
lemma qT {n:ℕ} {S:Set (Fin n->ℝ)} {ρ:(Fin n->ℝ)->ℝ}
  (h0:Continuous ρ) (q1p:XHc ρ)
  {g:(Fin n->ℝ)->ℂ} (hg:Measurable g) {M:ℝ} (hM:∀ x,‖g x‖ ≤ M) :
  IntegrableOn (fun x:Fin n->ℝ=>(ρ x:ℝ)•g x) S volume:=by
 have hK:IsCompact (xTs ρ):=q1p;obtain ⟨C,hC⟩:=hK.exists_bound_of_continuousOn h0.continuousOn;have h2:volume (xTs ρ) < ⊤ := hK.measure_lt_top
 have h3:IntegrableOn (fun x:Fin n->ℝ=>(xTs ρ).indicator (fun _=>max C 0*max M 0) x) S volume:=by
  have h1:Integrable (fun x:Fin n->ℝ=>(xTs ρ).indicator (fun _=>max C 0*max M 0) x) volume :=
   (integrable_indicator_iff isClosed_closure.measurableSet).mpr
    (integrableOn_const (C:=max C 0*max M 0) (hs:=h2.ne))
  exact h1.integrableOn
 refine Integrable.mono' h3 (h0.measurable.smul hg).aestronglyMeasurable (ae_of_all _ fun x => ?_)
 by_cases hx:x∈xTs ρ
 {rw[Set.indicator_of_mem hx,norm_smul]
  exact mul_le_mul ((hC x hx).trans (xXl C 0)) ((hM x).trans (xXl M 0))
   (norm_nonneg _) (xXr C 0)}
 {rw[Set.indicator_of_notMem hx,xNt hx,zero_smul,norm_zero]}
structure Q3 {n:ℕ} (U:Set (Fin n->ℝ)) (S:Set (Fin n->ℝ))
  (ρ:(Fin n->ℝ)->ℝ) (cs:List (Q4 n)):Prop where
 q1m:XCd ℝ (⊤ : ℕ∞) ρ
 q1q:xTs ρ⊆U
 q1p:XHc ρ
 q19:∀ c∈cs,Q1 c.π (ball 0 c.r) U
 q17:∀ c∈cs,∀ y∈q2 c.r,q1 c.π y∈S
 q1d:∀ g:(Fin n->ℝ)->ℂ,Measurable g->(∃ M:ℝ,∀ x,‖g x‖ ≤ M) →
  ∫ x in S,(ρ x:ℝ)•g x =
   (cs.map fun c => ∫ y in q2 c.r,(((∏ i:Fin n,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y)).sum
lemma Q3.q1i {n:ℕ} {U U' S:Set (Fin n->ℝ)} {ρ:(Fin n->ℝ)->ℝ} {cs:List (Q4 n)}
  (h:Q3 U S ρ cs) (hUU':U⊆U'):Q3 U' S ρ cs :=
 ⟨h.q1m,h.q1q.trans hUU',h.q1p,fun c hc=>(h.q19 c hc).mono Subset.rfl hUU',h.q17,h.q1d⟩
lemma Q3.q1g {n:ℕ} {U S:Set (Fin n->ℝ)} {ρ₁ ρ₂:(Fin n->ℝ)->ℝ} {cs:List (Q4 n)}
  (h:Q3 U S ρ₁ cs) (h1:∀ x,ρ₁ x=ρ₂ x):Q3 U S ρ₂ cs:=by
 have h0:ρ₁=ρ₂:=funext h1;rwa[← h0]
lemma Q3.zero {n:ℕ} (U S:Set (Fin n->ℝ)) :
  Q3 U S (fun _=>0) [] :=
 ⟨contDiff_const,by simp,XHc.zero,fun _ h=>by simp at h,
  fun _ h=>by simp at h,fun _ _ _=>by simp⟩
lemma Q3.add {n:ℕ} {U S:Set (Fin n->ℝ)} {ρ₁ ρ₂:(Fin n->ℝ)->ℝ}
  {cs₁ cs₂:List (Q4 n)}
  (h0:Q3 U S ρ₁ cs₁) (h1:Q3 U S ρ₂ cs₂) :
  Q3 U S (fun x=>ρ₁ x+ρ₂ x) (cs₁ ++ cs₂):=by
 refine ⟨h0.q1m.add h1.q1m,(tsupport_add (f:=ρ₁) (g:=ρ₂)).trans (union_subset h0.q1q h1.q1q),h0.q1p.add h1.q1p,?_,?_,?_⟩
 {intro c hc
  rcases List.mem_append.mp hc with h | h
  {exact h0.q19 c h}
  {exact h1.q19 c h}}
 {intro c hc
  rcases List.mem_append.mp hc with h | h
  {exact h0.q17 c h}
  {exact h1.q17 c h}}
 {intro g hg ⟨M,hM⟩;have h4:=qT (S:=S) h0.q1m.continuous h0.q1p hg hM;have h3:=qT (S:=S) h1.q1m.continuous h1.q1p hg hM
  have h2:(fun x=>(ρ₁ x+ρ₂ x:ℝ)•g x)=fun x=>(ρ₁ x:ℝ)•g x+(ρ₂ x:ℝ)•g x:=by
   ext x;exact add_smul _ _ _
  rw[h2,integral_add h4 h3,h0.q1d g hg ⟨M,hM⟩,h1.q1d g hg ⟨M,hM⟩,xLa,xLp]}
lemma Q3.sum_finset {n:ℕ} {ι:Type*} (s:Finset ι) {U S:Set (Fin n->ℝ)}
  {ρ:ι->(Fin n->ℝ)->ℝ} {cs:ι->List (Q4 n)}
  (h:∀ i∈s,Q3 U S (ρ i) (cs i)) :
  ∃ cs_all:List (Q4 n),
   Q3 U S (fun x => ∑ i∈s,ρ i x) cs_all ∧
   (∀ c∈cs_all,∃ i∈s,c∈cs i):=by
 classical
 induction s using Finset.induction_on with
 | empty =>
  exact ⟨[],by simpa using Q3.zero U S,fun _ hc=>by simp at hc⟩
 | @insert a s ha ih =>
  obtain ⟨h3,h5,h0⟩:=ih fun i hi=>h i (xMi hi)
  have h4:=h a (Finset.mem_insert_self a s);refine ⟨cs a ++ h3,?_,?_⟩
  {refine (h4.add h5).q1g fun x => ?_
   simp[Finset.sum_insert ha]}
  {intro c hc
   rcases List.mem_append.mp hc with h1 | h2
   {exact ⟨a,Finset.mem_insert_self a s,h1⟩}
   {obtain ⟨i,hi,h6⟩:=h0 c h2;exact ⟨i,xMi hi,h6⟩}}
lemma Q3.q1j {n:ℕ} {U S:Set (Fin n->ℝ)} {ρ θ:(Fin n->ℝ)->ℝ}
  {cs:List (Q4 n)} (h:Q3 U S ρ cs) (hq:XCd ℝ (⊤ : ℕ∞) θ) :
  ∃ cs':List (Q4 n),
   Q3 U S (fun x=>θ x*ρ x) cs' ∧
   (∀ c'∈cs',∃ c∈cs,c'.r=c.r/\c'.π=c.π/\c'.ν=c.ν):=by
 classical
 have h2:∀ c∈cs,∃ c':Q4 n,c'.r=c.r/\c'.π=c.π/\c'.ν=c.ν ∧
   ∀ y∈q2 c.r,c'.φ y=θ (q1 c.π y)*c.φ y:=by
  intro c hc;have hi:=h.q19 c hc
  have h7:XCdo ℝ (⊤ : ℕ∞) (fun y=>θ (q1 c.π y)) (ball 0 c.r):=by
   have hh:XCdo ℝ (⊤ : ℕ∞) (q1 c.π) (ball 0 c.r) :=
    contDiffOn_pi.mpr fun i =>
     Q0.q1b ⟨fun x hx=>((xCp (R:=ℂ) (φ:=fun _:Fin n=>ℂ) i).analyticAt _).comp (hi.1 x hx),fun x hx=>hi.2.1 x hx i⟩
   exact hq.contDiffOn.comp hh (mapsTo_univ _ _)
  obtain ⟨hb,h5⟩:=zr xOb h7 c.q1o c.q1n
  refine ⟨Q4.mk c.r c.hr c.π c.ν (fun y=>if y∈ball 0 c.r then θ (q1 c.π y)*c.φ y else 0) hb (h5.trans c.q1n),
   rfl,rfl,rfl,fun y hy=>by simp[q9 c.hr hy]⟩
 let mkChart:Q4 n->Q4 n:=fun c =>
  if hc:c∈cs then (h2 c hc).choose else c
 refine ⟨cs.map mkChart,?_,?_⟩
 {refine ⟨hq.mul h.q1m,(tsupport_mul_subset_right θ ρ).trans h.q1q,h.q1p.mul_left,?_,?_,?_⟩
  {intro c' hw;obtain ⟨c,hc,rfl⟩:=xLm.mp hw;have h0:=(h2 c hc).choose_spec;simp only[mkChart,hc,↓reduceDIte];rw[h0.1,h0.2.1];exact h.q19 c hc}
  {intro c' hw y hy;obtain ⟨c,hc,rfl⟩:=xLm.mp hw;have h0:=(h2 c hc).choose_spec;simp only[mkChart,hc,↓reduceDIte] at hy ⊢;rw[h0.1] at hy;rw[h0.2.1];exact h.q17 c hc y hy}
  {intro g hg ⟨M,hM⟩
   have hf:IsCompact (xTs ρ ∪ ⋃ c∈cs,q1 c.π '' xTs c.φ):=by
    refine h.q1p.union ?_
    have hm:∀ l:List (Q4 n),(∀ c∈l,Q1 c.π (ball 0 c.r) U) →
      IsCompact (⋃ c∈l,q1 c.π '' xTs c.φ):=by
     intro l
     induction l with
     | nil=>intro _;simp
     | cons c l ih =>
      intro hl
      have hu:(⋃ d∈c :: l,q1 d.π '' xTs d.φ) =
        (q1 c.π '' xTs c.φ) ∪ ⋃ d∈l,q1 d.π '' xTs d.φ:=by
       ext x;simp
      rw[hu]
      refine ((q3 c.q1n).image_of_continuousOn ((hl c (xLs ..)).q18.mono c.q1n)).union
       (ih fun d hd=>hl d (xLc c hd))
    exact hm cs h.q19
   obtain ⟨R,ht⟩:=hf.isBounded.subset_ball (0:Fin n->ℝ);set ha:ℝ:=max R 1;have hs:0 < ha:=lt_of_lt_of_le zero_lt_one (xXr R 1)
   have he:xTs ρ ∪ ⋃ c∈cs,q1 c.π '' xTs c.φ⊆ball 0 ha :=
    ht.trans (xBb (xXl R 1))
   let χ:(Fin n->ℝ)->ℝ:=qb 0 (4*ha)
   have h3:∀ x∈xTs ρ ∪ ⋃ c∈cs,q1 c.π '' xTs c.φ,χ x=1:=fun x hx =>
    qj (by linarith) (by
     rw[xMc,xDn,xS0]
     have hv:‖x‖ < ha:=by simpa[xMb,xDn] using he hx
     linarith)
   let h8:(Fin n->ℝ)->ℝ:=fun x=>θ x*χ x
   have h1:Continuous h8:=hq.continuous.mul (qm _ _).continuous
   have h4:XHc h8 :=
    (q3 (qf (by linarith))).mul_left
   obtain ⟨hp,ho⟩:=h4.exists_bound_of_continuous h1;let g':(Fin n->ℝ)->ℂ:=fun x=>(h8 x:ℝ)•g x
   have h6:Measurable g':=h1.measurable.smul hg
   have h9:∃ M':ℝ,∀ x,‖g' x‖ ≤ M':=⟨max hp 0*max M 0,fun x=>by
    dsimp[g'];rw[norm_mul,Complex.norm_real]
    exact mul_le_mul ((ho x).trans (xXl hp 0)) ((hM x).trans (xXl M 0))
     (norm_nonneg _) (xXr hp 0)⟩
   have hk : ∫ x in S,(θ x*ρ x:ℝ)•g x = ∫ x in S,(ρ x:ℝ)•g' x:=by
    congr 1;ext x;dsimp[g',h8]
    by_cases hx:x∈xTs ρ
    {rw[h3 x (Or.inl hx),mul_one];push_cast;ring}
    {rw[xNt hx];simp}
   rw[hk,h.q1d g' h6 h9,List.map_map];congr 1;refine List.map_congr_left fun c hc => ?_
   have h0:=(h2 c hc).choose_spec;simp only[xCd,mkChart,hc,↓reduceDIte];rw[h0.1,h0.2.1,h0.2.2.1];refine xSi (q7 c.r) fun y hy => ?_
   rw[h0.2.2.2 y hy];dsimp only[g',h8]
   by_cases hj:y∈xTs c.φ
   {have hn:q1 c.π y∈xTs ρ ∪ ⋃ d∈cs,q1 d.π '' xTs d.φ :=
     Or.inr (mem_iUnion₂.mpr ⟨c,hc,y,hj,rfl⟩)
    rw[h3 _ hn,mul_one,real_smul];push_cast;ring}
   {rw[xNt hj];simp}}}
 {intro c' hw;obtain ⟨c,hc,rfl⟩:=xLm.mp hw;have h0:=(h2 c hc).choose_spec;exact ⟨c,hc,by simp[mkChart,hc,h0.1],by simp[mkChart,hc,h0.2.1],by simp[mkChart,hc,h0.2.2.1]⟩}
def qi {n:ℕ} (σ:Fin n->Bool) (i:Fin n):ℝ:=if σ i then 1 else -1
noncomputable def qa {n:ℕ} (p:Fin n->ℝ) (σ:Fin n->Bool) (z:Fin n->ℂ):Fin n->ℂ :=
 fun i=>(p i:ℂ)+(qi σ i:ℂ)*z i
def zh {n:ℕ} (p:Fin n->ℝ) (σ:Fin n->Bool):Set (Fin n->ℝ) :=
 {x:Fin n->ℝ | ∀ i,if σ i then p i < x i else x i < p i}
lemma ql {n:ℕ} (p:Fin n->ℝ) (σ:Fin n->Bool) (y:Fin n->ℝ) :
  q1 (qa p σ) y=fun i=>p i+qi σ i*y i:=by
 ext i;simp[q1,qa,q0]
lemma qt {n:ℕ} {U:Set (Fin n->ℝ)} {p:Fin n->ℝ} {r:ℝ}
  (hr:0 < r) (h0:ball p r⊆U) (σ:Fin n->Bool) :
  Q1 (qa p σ) (ball 0 r) U:=by
 refine Q1.pi (fun i => ?_) (fun y hy => ?_)
 {exact (Q0.q15 (p i) _).add
   ((Q0.q15 (qi σ i) _).mul (Q0.q16 i _))}
 {refine h0 ?_;rw[xMb,xDn,xPlt hr];rw[mB0 hr] at hy;intro i;have hi:=hy i;simp only[qa,xPb,xRa,q0,Complex.add_re,ofReal_re,Complex.mul_re,ofReal_im,mul_zero,xS0,add_sub_cancel_left];rw[abs_mul]
  have h1 : |qi σ i| = 1:=by unfold qi;split_ifs <;> norm_num
  simpa[h1] using hi}
lemma zT {n:ℕ} (p:Fin n->ℝ) (σ:Fin n->Bool)
  (h:(Fin n->ℝ)->ℂ) :
  ∫ x in zh p σ,h x =
   ∫ y in q5 n,h (q1 (qa p σ) y):=by
 let Φ:(Fin n->ℝ)->(Fin n->ℝ):=q1 (qa p σ)
 have h0:∀ y i,Φ y i=p i+qi σ i*y i:=fun y i =>
  congrFun (ql p σ y) i
 have h3:Φ '' q5 n=zh p σ:=by
  ext x;constructor
  {rintro ⟨y,hy,rfl⟩ i;rw[h0 y i];unfold qi
   split_ifs <;> linarith [hy i]}
  {intro hx;refine ⟨fun i=>qi σ i*(x i-p i),fun i => ?_,?_⟩
   {have hi:=hx i;dsimp only[qi] at hi ⊢
    split_ifs at hi ⊢ <;> linarith}
   {ext i;rw[h0];unfold qi
    split_ifs <;> ring}}
 have h4:InjOn Φ (q5 n):=by
  intro ha _ hc _ hb;ext i;have hi:=congrFun hb i;rw[h0,h0] at hi;unfold qi at hi
  split_ifs at hi <;> linarith
 let L:(Fin n->ℝ) →L[ℝ] (Fin n->ℝ) :=
  ContinuousLinearMap.pi fun i =>
   (qi σ i)•xCp (R:=ℝ) (φ:=fun _:Fin n=>ℝ) i
 have h2:∀ y∈q5 n,HasFDerivWithinAt Φ L (q5 n) y:=by
  intro y _;refine (hasFDerivAt_pi.mpr fun i => ?_).hasFDerivWithinAt
  have h8:(fun w:Fin n->ℝ=>Φ w i)=fun w=>p i+qi σ i*w i:=by
   ext w;exact h0 w i
  rw[h8];have h1:=(xCp (R:=ℝ) (φ:=fun _:Fin n=>ℝ) i).hasFDerivAt (x:=y);simpa[L] using (hasFDerivAt_const (p i) y).fun_add (h1.const_mul (qi σ i))
 have h5 : |L.det| = 1:=by
  have h9:LinearMap.toMatrix' L.toLinearMap=Matrix.diagonal (qi σ):=by
   ext i j;rw[LinearMap.toMatrix'_apply]
   by_cases h7:i=j
   {subst h7;simp[L]}
   {simp[L,Matrix.diagonal_apply_ne _ h7,xPn0 h7]}
  rw[ContinuousLinearMap.det,← LinearMap.det_toMatrix' L.toLinearMap,h9,Matrix.det_diagonal,Finset.abs_prod];refine xPo fun i _ => ?_
  unfold qi;split_ifs <;> norm_num
 have h6:=xIj volume
  (qh n) h2 h4 h
 rw[h3] at h6;rw[h6]
 refine xSi (qh n) fun y _=>by
  rw[h5,one_smul]
lemma q09 {n:ℕ} (p:Fin n->ℝ) :
  volume ((⋃ σ:Fin n->Bool,zh p σ)ᶜ)=0:=by
 have h2:(⋃ σ:Fin n->Bool,zh p σ)ᶜ ⊆ ⋃ i:Fin n,{x:Fin n->ℝ | x i=p i}:=by
  intro x hx;by_contra hnot;simp only[mem_iUnion,mem_ofPred_eq,not_exists] at hnot;refine hx (mem_iUnion.mpr ⟨fun i=>decide (p i < x i),fun i => ?_⟩)
  by_cases h:p i < x i
  {simp[h]}
  {simp only[h,decide_false,Bool.false_eq_true,↓reduceIte];exact lt_of_le_of_ne (not_lt.mp h) (hnot i)}
 refine measure_mono_null h2 (measure_iUnion_null fun i => ?_);let S:Submodule ℝ (Fin n->ℝ):=LinearMap.ker (LinearMap.proj i)
 have h1:S ≠ ⊤ := by
  intro h3;have h4:(xPi i (1:ℝ):Fin n->ℝ)∈S:=h3 ▸ Submodule.mem_top;simp[S] at h4
 have h0:{x:Fin n->ℝ | x i=p i}=(fun x=>x+(-p)) ⁻¹' (S:Set (Fin n->ℝ)):=by
  ext x;simp only[mem_ofPred_eq,mem_preimage,SetLike.mem_coe,LinearMap.mem_ker,LinearMap.proj_apply,xPa,Pi.neg_apply,S];constructor <;> intro h <;> linarith
 rw[h0,measure_preimage_add_right,MeasureTheory.Measure.addHaar_submodule volume S h1]
lemma z4 {n:ℕ} {U:Set (Fin n->ℝ)} {p:Fin n->ℝ} {r:ℝ}
  (hr:0 < r) (h7:ball p r⊆U) {ρ:(Fin n->ℝ)->ℝ}
  (q1m:XCd ℝ (⊤ : ℕ∞) ρ) (q1q:xTs ρ⊆ball p r) :
  let mkC:(Fin n->Bool)->Q4 n:=fun σ =>
   {r:=r,hr:=hr,π:=qa p σ,ν:=0,
    φ:=fun y=>ρ (q1 (qa p σ) y),
    q1o:=q1m.comp (by
     rw[show q1 (qa p σ)=fun y i=>p i+qi σ i*y i from funext (ql p σ)]
     exact contDiff_pi.mpr fun i=>contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ i))),
    q1n:=by
     have h9:Continuous (q1 (qa p σ)):=by
      rw[show q1 (qa p σ)=fun y i=>p i+qi σ i*y i from funext (ql p σ)];exact continuous_pi fun i=>xCc.add (xCc.mul (xCa i))
     refine (closure_minimal (fun y hy=>by
       change q1 (qa p σ) y∈xTs ρ
       exact subset_closure (by simpa[xMs] using hy))
      (isClosed_closure (s:=Function.support ρ) |>.preimage h9)).trans fun y hy => ?_
     have he:=q1q hy;rw[xMb,xDn,xPlt hr] at he;rw[mB0 hr];intro i;have hi:=he i;rw[ql] at hi;simp only[xPb,xRa,add_sub_cancel_left,abs_mul] at hi ⊢
     have hh : |qi σ i| = 1:=by unfold qi;split_ifs <;> norm_num
     simpa[hh] using hi }
  Q3 U univ ρ ((xUv:Finset (Fin n->Bool)).toList.map mkC):=by
 intro mkC;refine ⟨q1m,q1q.trans h7,q3 q1q,?_,fun _ _ _ _=>trivial,?_⟩
 {intro c hc;obtain ⟨σ,_,rfl⟩:=xLm.mp hc;exact qt hr h7 σ}
 {intro g hg ⟨M,hM⟩
  have q1d:Integrable (fun x=>(ρ x:ℝ)•g x) volume:=by
   simpa using qT (S:=univ) q1m.continuous
    (q3 q1q) hg hM
  have h0:∀ σ:Fin n->Bool,MeasurableSet (zh p σ):=fun σ=>by
   have hj:zh p σ = ⋂ i:Fin n,{x:Fin n->ℝ | if σ i then p i < x i else x i < p i}:=by
    ext x;simp[zh]
   rw[hj];refine MeasurableSet.iInter fun i => ?_
   by_cases h:σ i
   {simp only[h,↓reduceIte];exact (isOpen_lt xCc (xCa i)).measurableSet}
   {simp only[h,Bool.false_eq_true,↓reduceIte];exact (isOpen_lt (xCa i) xCc).measurableSet}
  have hd:Pairwise (Function.onFun Disjoint (zh p)):=by
   intro h3 h5 hf;change Disjoint (zh p h3) (zh p h5);rw[Set.disjoint_left];intro x ha hb;apply hf;ext i;have h1:=ha i;have h2:=hb i
   cases hσ1:h3 i <;> cases hσ2:h5 i <;> simp[hσ1,hσ2] at h1 h2 ⊢ <;> linarith
  have h8:(⋃ σ:Fin n->Bool,zh p σ) =ᵐ[volume] (univ:Set (Fin n->ℝ)):=by
   rw[ae_eq_univ];exact q09 p
  rw[← setIntegral_congr_set h8]
  have h4:(⋃ σ:Fin n->Bool,zh p σ) = ⋃ σ∈(xUv:Finset (Fin n->Bool)),zh p σ:=by
   simp
  rw[h4,MeasureTheory.integral_biUnion_finset xUv (fun σ _=>h0 σ) (fun h3 _ h5 _ hf=>hd hf) (fun σ _=>q1d.integrableOn)]
  have h6:∀ (s:Finset (Fin n->Bool)) (F:(Fin n->Bool)->ℂ),
    (s.toList.map F).sum = ∑ σ∈s,F σ:=by
   intro s F;rw[← Multiset.sum_coe,← Multiset.map_coe,Finset.coe_toList];rfl
  rw[List.map_map,h6];refine xSc rfl fun σ _ => ?_
  rw[zT p σ]
  change ∫ y in q5 n,(ρ (q1 (qa p σ) y):ℝ)•g (q1 (qa p σ) y) =
   ∫ y in q2 (mkC σ).r,
    (((∏ i:Fin n,y i^(mkC σ).ν i)*(mkC σ).φ y:ℝ):ℂ)*g (q1 (mkC σ).π y)
  rw[qn (mkC σ)];refine xSi (qh n) fun y _ => ?_
  simp[mkC,real_smul]}
lemma qN {n:ℕ} {U:Set (Fin n->ℝ)} {p:Fin n->ℝ}
  (hp:p∈qk n) {r:ℝ} (hr:0 < r) (h7:ball p r⊆U)
  (h6:∀ i:Fin n,0 < p i->r ≤ p i)
  {ρ:(Fin n->ℝ)->ℝ} (q1m:XCd ℝ (⊤ : ℕ∞) ρ) (q1q:xTs ρ⊆ball p r) :
  let kept:Finset (Fin n->Bool):=xUv.filter fun σ=>∀ i:Fin n,p i=0->σ i=true
  let mkC:(Fin n->Bool)->Q4 n:=fun σ =>
   {r:=r,hr:=hr,π:=qa p σ,ν:=0,
    φ:=fun y=>ρ (q1 (qa p σ) y),
    q1o:=q1m.comp (by
     rw[show q1 (qa p σ)=fun y i=>p i+qi σ i*y i from funext (ql p σ)]
     exact contDiff_pi.mpr fun i=>contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ i))),
    q1n:=by
     have hd:Continuous (q1 (qa p σ)):=by
      rw[show q1 (qa p σ)=fun y i=>p i+qi σ i*y i from funext (ql p σ)];exact continuous_pi fun i=>xCc.add (xCc.mul (xCa i))
     refine (closure_minimal (fun y hy=>by
       change q1 (qa p σ) y∈xTs ρ
       exact subset_closure (by simpa[xMs] using hy))
      (isClosed_closure (s:=Function.support ρ) |>.preimage hd)).trans fun y hy => ?_
     have h4:=q1q hy;rw[xMb,xDn,xPlt hr] at h4;rw[mB0 hr];intro i;have hi:=h4 i;rw[ql] at hi;simp only[xPb,xRa,add_sub_cancel_left,abs_mul] at hi ⊢
     have hk : |qi σ i| = 1:=by unfold qi;split_ifs <;> norm_num
     simpa[hk] using hi }
  Q3 U (q5 n) ρ (kept.toList.map mkC):=by
 classical
 intro kept mkC;have h3:=z4 hr h7 q1m q1q;refine ⟨q1m,q1q.trans h7,q3 q1q,?_,?_,?_⟩
 {intro c hc;obtain ⟨σ,_,rfl⟩:=xLm.mp hc;exact qt hr h7 σ}
 {intro c hc y hy;obtain ⟨σ,hh,rfl⟩:=xLm.mp hc;have h0:∀ i:Fin n,p i=0->σ i=true:=(xMf.mp (Finset.mem_toList.mp hh)).2;intro i;change 0 < (q1 (qa p σ) y) i;rw[ql];have hb:=hy i trivial
  by_cases ha:p i=0
  {simp[ha,qi,h0 i ha,hb.1]}
  {have h9:0 < p i:=lt_of_le_of_ne (hp i) (Ne.symm ha);have hn:r ≤ p i:=h6 i h9;dsimp only[qi];split_ifs <;> linarith [hb.1,hb.2]}}
 {intro g hg ⟨M,hM⟩;let g':(Fin n->ℝ)->ℂ:=(q5 n).indicator g;have h5:Measurable g':=hg.indicator (qh n)
  have h8:∃ M':ℝ,∀ x,‖g' x‖ ≤ M':=⟨max M 0,fun x=>by
   dsimp[g'];simp only[Set.indicator];split_ifs
   {exact (hM x).trans (xXl M 0)}
   {rw[norm_zero];exact xXr M 0}⟩
  have he : ∫ x in q5 n,(ρ x:ℝ)•g x = ∫ x in univ,(ρ x:ℝ)•g' x:=by
   rw[setIntegral_univ,← integral_indicator (qh n)];congr 1;ext x;simp only[g',Set.indicator];split_ifs <;> simp
  rw[he,h3.q1d g' h5 h8]
  have h1:∀ (s:Finset (Fin n->Bool)) (F:(Fin n->Bool)->ℂ),
    (s.toList.map F).sum = ∑ σ∈s,F σ:=by
   intro s F;rw[← Multiset.sum_coe,← Multiset.map_coe,Finset.coe_toList];rfl
  rw[List.map_map,List.map_map,h1,h1];rw[← xSb (xFs (fun σ=>∀ i:Fin n,p i=0->σ i=true) xUv)]
  {refine xSc rfl fun σ hh => ?_
   have h0:∀ i:Fin n,p i=0->σ i=true:=(xMf.mp hh).2;refine xSi (q7 r) fun y hy => ?_
   have h4:q1 (qa p σ) y∈q5 n:=by
    intro i;rw[ql];have hb:=hy i trivial
    by_cases ha:p i=0
    {simp[ha,qi,h0 i ha,hb.1]}
    {have hn:=h6 i (lt_of_le_of_ne (hp i) (Ne.symm ha));dsimp only[qi];split_ifs <;> linarith [hb.1,hb.2]}
   simp[mkC,g',h4]}
  {intro σ _ h2;simp only[xMf,xFu,true_and,not_forall] at h2;obtain ⟨i,hm,hj⟩:=h2;have hf:σ i=false:=Bool.eq_false_iff.mpr hj;refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
   have hl:q1 (qa p σ) y ∉ q5 n:=by
    intro h4;have hi:=h4 i;rw[ql] at hi;simp only[hm,qi,hf,Bool.false_eq_true,↓reduceIte,zero_add,neg_mul,one_mul] at hi;linarith [(hy i trivial).1]
   simp[g',hl]}}
lemma Q3.glue {n:ℕ} {U S:Set (Fin n->ℝ)} {ψ:(Fin n->ℝ)->ℝ}
  (h0:XCd ℝ (⊤ : ℕ∞) ψ) (_hψ_supp:xTs ψ⊆U) (h5:XHc ψ)
  (P:Q4 n->Prop)
  (h8:∀ c₁ c₂:Q4 n,c₁.r=c₂.r->c₁.π=c₂.π->c₁.ν=c₂.ν->P c₁->P c₂)
  (hf:∀ p∈xTs ψ,∃ (V:Set (Fin n->ℝ)) (η:(Fin n->ℝ)->ℝ) (cs:List (Q4 n)),IsOpen V/\p∈V/\(∀ x∈V,η x=1)/\Q3 U S η cs/\∀ c∈cs,P c) :
  ∃ cs:List (Q4 n),Q3 U S ψ cs/\∀ c∈cs,P c:=by
 classical
 choose V η cs hV_open hpV hη_one hcov hcsP using hf
 have hb:xTs ψ ⊆ ⋃ p:xTs ψ,V p.1 p.2:=fun x hx =>
  mem_iUnion.mpr ⟨⟨x,hx⟩,hpV x hx⟩
 obtain ⟨s,ρ,q1m,q1q,_,h6⟩ :=
  zo h5 (fun p:xTs ψ=>V p.1 p.2)
   (fun p=>hV_open p.1 p.2) hb
 have h9:∀ p:xTs ψ,∃ h3:List (Q4 n),
   Q3 U S (fun x=>ρ p x*ψ x) h3/\∀ c∈h3,P c:=by
  intro p;obtain ⟨h3,h1,ha⟩:=(hcov p.1 p.2).q1j ((q1m p).mul h0);refine ⟨h3,h1.q1g fun x => ?_,fun c hc => ?_⟩
  {by_cases hx:x∈V p.1 p.2
   {rw[hη_one p.1 p.2 x hx,mul_one]}
   {have he:x ∉ xTs (ρ p):=fun h=>hx (q1q p h)
    rw[xNt he];simp}}
  {obtain ⟨c₀,hd,hr,hg,hh⟩:=ha c hc;exact h8 c₀ c hr.symm hg.symm hh.symm (hcsP p.1 p.2 c₀ hd)}
 choose h3 h1 hP_p using h9
 obtain ⟨h7,h2,h4⟩:=Q3.sum_finset s (fun p _=>h1 p);refine ⟨h7,h2.q1g fun x => ?_,fun c hc => ?_⟩
 {by_cases hx:x∈xTs ψ
  {rw[← Finset.sum_mul,h6 x hx,one_mul]}
  {rw[xNt hx];simp}}
 {obtain ⟨p,_,hi⟩:=h4 c hc;exact hP_p p c hi}
lemma Q3.q1h {n:ℕ} {U:Set (Fin n->ℝ)} (hU:IsOpen U)
  {ρ:(Fin n->ℝ)->ℝ} {cs:List (Q4 n)} (h:Q3 U univ ρ cs)
  (Gs:List ((Fin n->ℂ)->ℂ))
  (hp:∀ G∈Gs,Q0 G U)
  (hh:∀ c∈cs,∀ G∈Gs,Q2 (G∘c.π) c.r) :
  let S:Set (Fin n->ℝ):={x∈U | ∀ G∈Gs,0 < (G (q0 x)).re}
  ∃ cs':List (Q4 n),
   (∀ c∈cs',c∈cs) ∧
   Q3 U S ρ cs':=by
 classical
 intro S
 have h4:IsOpen S:=by
  rw[isOpen_iff_mem_nhds];intro x ⟨hxU,hxG⟩
  have hf:∀ l:List ((Fin n->ℂ)->ℂ),(∀ G∈l,Q0 G U) →
    (∀ G∈l,0 < (G (q0 x)).re) →
    {y∈U | ∀ G∈l,0 < (G (q0 y)).re} ∈ 𝓝 x:=by
   intro l
   induction l with
   | nil =>
    intro _ _;simpa using hU.mem_nhds hxU
   | cons G l ih =>
    intro hl q17
    have hq:ContinuousAt (fun y=>(G (q0 y)).re) x :=
     continuous_re.continuousAt.comp
      ((hl G (xLs ..)).q1a.continuousAt (hU.mem_nhds hxU))
    have h1:{y | 0 < (G (q0 y)).re} ∈ 𝓝 x :=
     hq.eventually (isOpen_Ioi.mem_nhds (q17 G (xLs ..)))
    have h2:=ih (fun G' hG'=>hl G' (xLc G hG'))
     (fun G' hG'=>q17 G' (xLc G hG'))
    filter_upwards [h1,h2] with y hy1 ⟨hyU,hyl⟩
    refine ⟨hyU,fun G' hG' => ?_⟩
    rcases List.mem_cons.mp hG' with rfl | hG'
    {exact hy1}
    {exact hyl G' hG'}
  exact hf Gs hp hxG
 let keep:Q4 n->Bool:=fun c =>
  decide (∀ G∈Gs,∀ y∈q2 c.r,0 < (G (c.π (q0 y))).re)
 have ha:∀ c∈cs,
   (∀ y∈q2 c.r,q1 c.π y∈S) ∨
   (∀ y∈q2 c.r,q1 c.π y ∉ S):=by
  intro c hc
  by_cases hk:∀ G∈Gs,∀ y∈q2 c.r,0 < (G (c.π (q0 y))).re
  {left;intro y hy;have h3:=q9 c.hr hy;have hm:=h.q19 c hc;refine ⟨hm.2.2 y h3,fun G hG => ?_⟩;rw[← hm.eq_realEmb h3];exact hk G hG y hy}
  {right;push Not at hk;obtain ⟨G,hG,hj,h9,hw⟩:=hk;have hn:=(hh c hc G hG).const_sign c.hr
   have hi:∀ y∈q2 c.r,(G (c.π (q0 y))).re < 0:=by
    rcases hn with q17 | hi
    {exfalso
     have hx:hj∈{y:Fin n->ℝ | ∀ i,0 < y i}∩ball 0 c.r:=by
      change hj∈q5 n∩ball 0 c.r;rw[← qu c.hr];exact h9
     have hv:=q17 hj hx;dsimp only[xCd] at hv;linarith}
    {exact fun y hy=>hi y (by
      change y∈q5 n∩ball 0 c.r
      rw[← qu c.hr];exact hy)}
   intro y hy ht;have h3:=q9 c.hr hy;have q17:=ht.2 G hG;rw[← (h.q19 c hc).eq_realEmb h3] at q17;linarith [hi y hy]}
 refine ⟨cs.filter keep,fun c hc=>(List.mem_filter.mp hc).1,h.q1m,h.q1q,h.q1p,fun c hc=>h.q19 c (List.mem_filter.mp hc).1,?_,?_⟩
 {intro c hc y hy;have he:=(List.mem_filter.mp hc).1
  have h7:∀ G∈Gs,∀ y∈q2 c.r,0 < (G (c.π (q0 y))).re :=
   of_decide_eq_true (List.mem_filter.mp hc).2
  have h3:=q9 c.hr hy;refine ⟨(h.q19 c he).2.2 y h3,fun G hG => ?_⟩;rw[← (h.q19 c he).eq_realEmb h3];exact h7 G hG y hy}
 {intro g hg ⟨M,hM⟩;let g':(Fin n->ℝ)->ℂ:=S.indicator g;have h8:Measurable g':=hg.indicator h4.measurableSet
  have hb:∃ M':ℝ,∀ x,‖g' x‖ ≤ M':=⟨max M 0,fun x=>by
   dsimp[g'];simp only[Set.indicator];split_ifs
   {exact (hM x).trans (xXl M 0)}
   {rw[norm_zero];exact xXr M 0}⟩
  have hs : ∫ x in S,(ρ x:ℝ)•g x = ∫ x in univ,(ρ x:ℝ)•g' x:=by
   rw[setIntegral_univ,← integral_indicator h4.measurableSet];congr 1;ext x;simp only[g',Set.indicator];split_ifs <;> simp
  rw[hs,h.q1d g' h8 hb]
  have h6:∀ l:List (Q4 n),
    (∀ c∈l,(keep c=true->∀ y∈q2 c.r,q1 c.π y∈S)/\(keep c=false->∀ y∈q2 c.r,q1 c.π y ∉ S)) →
    (l.map fun c => ∫ y in q2 c.r,(((∏ i,y i^c.ν i)*c.φ y:ℝ):ℂ)*g' (q1 c.π y)).sum =
    ((l.filter keep).map fun c => ∫ y in q2 c.r,
     (((∏ i,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y)).sum:=by
   intro l
   induction l with
   | nil=>intro _;simp
   | cons c l ih =>
    intro hl;have h5:=hl c (xLs ..);have hu:=ih fun d hd=>hl d (xLc c hd)
    cases hk:keep c with
    | true =>
     simp only[List.filter_cons_of_pos hk,xLq,xLu,hu];congr 1;refine xSi (q7 c.r) fun y hy => ?_
     simp[g',h5.1 hk y hy]
    | false =>
     rw[List.filter_cons_of_neg (by simp[hk])];simp only[xLq,xLu,hu]
     have h0 : ∫ y in q2 c.r,(((∏ i,y i^c.ν i)*c.φ y:ℝ):ℂ)*g' (q1 c.π y)=0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun y hy=>by
       rw[show g' (q1 c.π y)=0 from Set.indicator_of_notMem (h5.2 hk y hy) g,mul_zero]
     rw[h0,zero_add]
  refine h6 cs fun c hc=>⟨fun hk y hy => ?_,fun hk y hy => ?_⟩
  {have h7:=of_decide_eq_true hk;have h3:=q9 c.hr hy;refine ⟨(h.q19 c hc).2.2 y h3,fun G hG => ?_⟩;rw[← (h.q19 c hc).eq_realEmb h3];exact h7 G hG y hy}
  {rcases ha c hc with hf | hnone
   {exfalso
    have ho:keep c=true:=decide_eq_true fun G hG y hy=>by
     have:=(hf y hy).2 G hG;rwa[← (h.q19 c hc).eq_realEmb (q9 c.hr hy)] at this
    rw[ho] at hk;exact Bool.noConfusion hk}
   {exact hnone y hy}}}
lemma zL {n m:ℕ} {π:(Fin n->ℂ)->(Fin m->ℂ)}
  {U:Set (Fin n->ℝ)} {V:Set (Fin m->ℝ)} (hπ:Q1 π U V) :
  XCdo ℝ (⊤ : ℕ∞) (q1 π) U :=
 contDiffOn_pi.mpr fun i =>
  Q0.q1b ⟨fun x hx=>((xCp (R:=ℂ) (φ:=fun _:Fin m=>ℂ) i).analyticAt _).comp (hπ.1 x hx),fun x hx=>hπ.2.1 x hx i⟩
lemma q0g {n:ℕ} {V:Set (Fin n->ℝ)} (hV:IsOpen V)
  {Φ:(Fin n->ℝ)->(Fin n->ℝ)} (h8:XCdo ℝ (⊤ : ℕ∞) Φ V)
  (h6:∀ y∈V,(fderiv ℝ Φ y).det≠0) :
  XCdo ℝ (⊤ : ℕ∞) (fun y => |(fderiv ℝ Φ y).det|) V:=by
 have h7:XCdo ℝ (⊤ : ℕ∞) (fderiv ℝ Φ) V :=
  h8.fderiv_of_isOpen hV (by simp)
 have h2:XCdo ℝ (⊤ : ℕ∞) (fun y=>(fderiv ℝ Φ y).det) V:=by
  have ha:(fun y=>(fderiv ℝ Φ y).det)=fun y=>Matrix.det (LinearMap.toMatrix' (fderiv ℝ Φ y).toLinearMap):=by
   ext y;rw[ContinuousLinearMap.det,← LinearMap.det_toMatrix']
  rw[ha]
  have h3:∀ i j:Fin n,XCdo ℝ (⊤ : ℕ∞)
    (fun y=>LinearMap.toMatrix' (fderiv ℝ Φ y).toLinearMap i j) V:=by
   intro i j
   have h4:(fun y=>LinearMap.toMatrix' (fderiv ℝ Φ y).toLinearMap i j) =
     fun y=>(fderiv ℝ Φ y (xPi j 1)) i:=by
    ext y;simp[LinearMap.toMatrix'_apply]
   rw[h4]
   have h1:XCdo ℝ (⊤ : ℕ∞) ((ContinuousLinearMap.apply ℝ (Fin n->ℝ) (xPi j (1:ℝ)))∘fderiv ℝ Φ) V :=
    (ContinuousLinearMap.apply ℝ (Fin n->ℝ) (xPi j (1:ℝ))).contDiff.comp_contDiffOn h7
   exact (contDiff_apply ℝ ℝ i).comp_contDiffOn h1
  simp_rw [Matrix.det_apply]
  refine q0G xUv fun σ _ => ?_
  have h9:(fun y=>Equiv.Perm.sign σ • ∏ i:Fin n,LinearMap.toMatrix' (fderiv ℝ Φ y).toLinearMap (σ i) i) =
    fun y=>(((Equiv.Perm.sign σ : ℤ):ℝ)) * ∏ i:Fin n,LinearMap.toMatrix' (fderiv ℝ Φ y).toLinearMap (σ i) i:=by
   ext y;simp[Units.smul_def,zsmul_eq_mul]
  rw[h9];exact contDiffOn_const.mul (zP xUv fun i _=>h3 (σ i) i)
 intro y hy;have hb:=h6 y hy
 have h0:ContDiffAt ℝ (⊤ : ℕ∞) (fun z=>(fderiv ℝ Φ z).det) y :=
  h2.contDiffAt (hV.mem_nhds hy)
 rcases lt_or_gt_of_ne hb with hneg | q17
 {have h5:(fun z => |(fderiv ℝ Φ z).det|) =ᶠ[𝓝 y] fun z => -((fderiv ℝ Φ z).det):=by
   filter_upwards [h0.continuousAt.eventually (isOpen_Iio.mem_nhds hneg)] with z hz
   exact abs_of_neg hz
  exact h0.neg.congr_of_eventuallyEq h5 |>.contDiffWithinAt}
 {have h5:(fun z => |(fderiv ℝ Φ z).det|) =ᶠ[𝓝 y] fun z=>(fderiv ℝ Φ z).det:=by
   filter_upwards [h0.continuousAt.eventually (isOpen_Ioi.mem_nhds q17)] with z hz
   exact xA0 hz
  exact h0.congr_of_eventuallyEq h5 |>.contDiffWithinAt}
lemma Q3.comp_diffeo {n:ℕ} {V U:Set (Fin n->ℝ)} (hV:IsOpen V) (hU:IsOpen U)
  {Φ Ψ:(Fin n->ℂ)->(Fin n->ℂ)}
  (ht:Q1 Φ V U) (hC:Q1 Ψ U V)
  (h7:∀ y∈V,q1 Ψ (q1 Φ y)=y)
  (hp:∀ x∈U,q1 Φ (q1 Ψ x)=x)
  {ρ:(Fin n->ℝ)->ℝ} (q1m:XCd ℝ (⊤ : ℕ∞) ρ)
  (q1q:xTs ρ⊆U) (q1p:XHc ρ) :
  let h2:(Fin n->ℝ)->ℝ:=fun y =>
   if y∈V then |(fderiv ℝ (q1 Φ) y).det| * ρ (q1 Φ y) else 0
  XCd ℝ (⊤ : ℕ∞) h2/\xTs h2⊆V/\XHc h2 ∧
  ∀ {cs:List (Q4 n)},Q3 V univ h2 cs →
   Q3 U univ ρ (cs.map fun c =>
    {r:=c.r,hr:=c.hr,π:=Φ∘c.π,ν:=c.ν,φ:=c.φ,
     q1o:=c.q1o,q1n:=c.q1n }):=by
 classical
 intro h2;have h5:XCdo ℝ (⊤ : ℕ∞) (q1 Φ) V:=zL ht;have hs:XCdo ℝ (⊤ : ℕ∞) (q1 Ψ) U:=zL hC
 have hl:InjOn (q1 Φ) V:=fun y₁ hy₁ y₂ hy₂ heq=>by
  rw[← h7 y₁ hy₁,← h7 y₂ hy₂,heq]
 have hj:q1 Φ '' V=U:=by
  ext x;constructor
  {rintro ⟨y,hy,rfl⟩;exact ht.2.2 y hy}
  {intro hx;exact ⟨q1 Ψ x,hC.2.2 x hx,hp x hx⟩}
 have hm:∀ y∈V,(fderiv ℝ (q1 Φ) y).det≠0:=by
  intro y hy
  have hE:HasFDerivAt (q1 Φ) (fderiv ℝ (q1 Φ) y) y :=
   (h5.differentiableOn (by simp) y hy).differentiableAt (hV.mem_nhds hy) |>.hasFDerivAt
  have hI:HasFDerivAt (q1 Ψ) (fderiv ℝ (q1 Ψ) (q1 Φ y)) (q1 Φ y) :=
   (hs.differentiableOn (by simp) _ (ht.2.2 y hy)).differentiableAt (hU.mem_nhds (ht.2.2 y hy)) |>.hasFDerivAt
  have hB:=hI.comp y hE
  have hu:(q1 Ψ∘q1 Φ) =ᶠ[𝓝 y] id:=by
   filter_upwards [hV.mem_nhds hy] with z hz
   exact h7 z hz
  have hJ:=hB.congr_of_eventuallyEq hu.symm
  have h1:(fderiv ℝ (q1 Ψ) (q1 Φ y)).comp (fderiv ℝ (q1 Φ) y) =
    ContinuousLinearMap.id ℝ (Fin n->ℝ):=hJ.unique (hasFDerivAt_id y)
  intro h0
  have hw:((fderiv ℝ (q1 Ψ) (q1 Φ y)).comp (fderiv ℝ (q1 Φ) y)).det=1:=by
   rw[h1,ContinuousLinearMap.det];exact LinearMap.det_id
  have he:((fderiv ℝ (q1 Ψ) (q1 Φ y)).comp (fderiv ℝ (q1 Φ) y)).det =
    (fderiv ℝ (q1 Ψ) (q1 Φ y)).det*(fderiv ℝ (q1 Φ) y).det :=
   LinearMap.det_comp _ _
  rw[he,h0,mul_zero] at hw;exact zero_ne_one hw
 have hq:IsCompact (q1 Ψ '' xTs ρ) :=
  q1p.image_of_continuousOn (hC.q18.mono q1q)
 have h6:q1 Ψ '' xTs ρ⊆V:=by
  rintro y ⟨x,hx,rfl⟩;exact hC.2.2 x (q1q hx)
 have h4:Function.support h2⊆q1 Ψ '' xTs ρ:=by
  intro y hy;simp only[xMs,h2] at hy
  split_ifs at hy with hF
  {have hA:ρ (q1 Φ y)≠0:=fun h0=>hy (by simp[h0])
   exact ⟨q1 Φ y,subset_closure hA,h7 y hF⟩}
  {exact absurd rfl hy}
 have h3:xTs h2⊆q1 Ψ '' xTs ρ :=
  closure_minimal h4 hq.isClosed
 have ha:xTs h2⊆V:=h3.trans h6
 have h9:XHc h2 :=
  hq.of_isClosed_subset isClosed_closure h3
 have hk:XCd ℝ (⊤ : ℕ∞) h2:=by
  have hi:=q0g hV h5 hm
  have hf:XCdo ℝ (⊤ : ℕ∞) (fun y => |(fderiv ℝ (q1 Φ) y).det| * ρ (q1 Φ y)) V :=
   hi.mul (q1m.contDiffOn.comp h5 (mapsTo_univ _ _))
  rw[contDiff_iff_contDiffAt];intro y
  by_cases hy:y∈V
  {have hu:h2 =ᶠ[𝓝 y] fun z => |(fderiv ℝ (q1 Φ) z).det| * ρ (q1 Φ z):=by
    filter_upwards [hV.mem_nhds hy] with z hz
    simp[h2,hz]
   exact (hf.contDiffAt (hV.mem_nhds hy)).congr_of_eventuallyEq hu}
  {have hG:y ∉ q1 Ψ '' xTs ρ:=fun h=>hy (h6 h)
   have hu:h2 =ᶠ[𝓝 y] fun _=>(0:ℝ):=by
    filter_upwards [hq.isClosed.isOpen_compl.mem_nhds hG] with z hz
    by_contra hne;exact hz (h4 hne)
   exact contDiffAt_const.congr_of_eventuallyEq hu}
 refine ⟨hk,ha,h9,fun {cs} hcov_V => ?_⟩;refine ⟨q1m,q1q,q1p,?_,fun _ _ _ _=>trivial,?_⟩
 {intro c' hK;obtain ⟨c,hc,rfl⟩:=xLm.mp hK;exact ht.comp (hcov_V.q19 c hc)}
 {intro g hg ⟨M,hM⟩;let hh:(Fin n->ℝ)->ℂ:=fun y=>if y∈V then g (q1 Φ y) else 0
  have hd:Measurable hh:=zm hV ht.q18 hg
  have hn:∃ M':ℝ,∀ y,‖hh y‖ ≤ M':=⟨max M 0,fun y=>by
   dsimp[hh];split_ifs
   {exact (hM _).trans (xXl M 0)}
   {rw[norm_zero];exact xXr M 0}⟩
  have hb : ∫ x in univ,(ρ x:ℝ)•g x = ∫ y in univ,(h2 y:ℝ)•hh y:=by
   have hD : ∫ x in univ,(ρ x:ℝ)•g x = ∫ x in U,(ρ x:ℝ)•g x:=by
    rw[setIntegral_univ,← integral_indicator hU.measurableSet]
    congr 1;ext x;simp only[Set.indicator];split_ifs with hx
    {rfl}
    {rw[xNt (fun h=>hx (q1q h)),zero_smul]}
   have hH : ∫ y in univ,(h2 y:ℝ)•hh y = ∫ y in V,(h2 y:ℝ)•hh y:=by
    rw[setIntegral_univ,← integral_indicator hV.measurableSet]
    congr 1;ext y;simp only[Set.indicator];split_ifs with hy
    {rfl}
    {simp[h2,hy]}
   rw[hD,hH,← hj]
   have ho:∀ y∈V,HasFDerivWithinAt (q1 Φ) (fderiv ℝ (q1 Φ) y) V y:=fun y hy =>
    ((h5.differentiableOn (by simp) y hy).differentiableAt (hV.mem_nhds hy)).hasFDerivAt.hasFDerivWithinAt
   rw[xIj volume hV.measurableSet ho hl (fun x=>(ρ x:ℝ)•g x)];refine xSi hV.measurableSet fun y hy => ?_
   simp[h2,hh,hy,mul_smul]
  rw[hb,hcov_V.q1d hh hd hn,List.map_map];congr 1;refine List.map_congr_left fun c hc => ?_
  simp only[xCd];refine xSi (q7 c.r) fun y hy => ?_
  have h8:=q9 c.hr hy;have hv:=hcov_V.q19 c hc;have hF:q1 c.π y∈V:=hv.2.2 y h8
  change (((∏ i:Fin n,y i^c.ν i)*c.φ y:ℝ):ℂ)*hh (q1 c.π y) =
   (((∏ i:Fin n,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 (Φ∘c.π) y)
  rw[qp hv h8];simp[hh,hF]}
lemma qS {n:ℕ} {Ω U S:Set (Fin n->ℝ)} (hH:IsOpen Ω)
  {Φ:(Fin n->ℂ)->(Fin n->ℂ)} (hB:Q1 Φ Ω U)
  (hk:∀ z∈Ω∩q5 n,q1 Φ z∈S)
  (h0:Fin n->ℕ)
  {h4:(Fin n->ℝ)->ℝ} {ds:List (Q4 n)}
  (hh:Q3 Ω (q5 n) h4 ds)
  (hi:∀ d∈ds,∀ i:Fin n,Q2 (fun z=>d.π z i) d.r) :
  ∃ cs':List (Q4 n),
   (∀ c'∈cs',∃ d∈ds,c'.r=d.r/\c'.π=Φ∘d.π) ∧
   (∀ c'∈cs',Q1 c'.π (ball 0 c'.r) U) ∧
   (∀ c'∈cs',∀ w∈q2 c'.r,q1 c'.π w∈S) ∧
   (∀ g:(Fin n->ℝ)->ℂ,Measurable g->(∃ M:ℝ,∀ x,‖g x‖ ≤ M) -> ∫ z in q5 n,(((∏ i:Fin n,z i^h0 i)*h4 z:ℝ):ℂ)*g (q1 Φ z)=(cs'.map fun c' => ∫ w in q2 c'.r,
       (((∏ j:Fin n,w j^c'.ν j)*c'.φ w:ℝ):ℂ)*g (q1 c'.π w)).sum):=by
 have ht:∀ d∈ds,∃ c':Q4 n,
   c'.r=d.r/\c'.π=Φ∘d.π ∧
   ∀ w∈q2 d.r,
    (((∏ j:Fin n,w j^c'.ν j)*c'.φ w:ℝ):ℂ) =
    (((∏ j:Fin n,w j^d.ν j)*d.φ w:ℝ):ℂ) *
     ((∏ i:Fin n,(q1 d.π w i)^h0 i:ℝ):ℂ):=by
  intro d hd;have hp:=hi d hd
  choose e u hu_ra hu_ne hu_eq using hp
  let unitProd:(Fin n->ℝ)->ℝ:=fun w => ∏ i:Fin n,((u i (q0 w)).re)^h0 i
  have ha:XCdo ℝ (⊤ : ℕ∞) unitProd (ball 0 d.r) :=
   zP xUv fun i _=>((hu_ra i).q1b).pow (h0 i)
  obtain ⟨hm,h8⟩:=zr xOb ha d.q1o d.q1n;let hJ:Fin n->ℕ:=fun j=>d.ν j + ∑ i:Fin n,h0 i*e i j
  refine ⟨Q4.mk d.r d.hr (Φ∘d.π) hJ (fun w=>if w∈ball 0 d.r then unitProd w*d.φ w else 0) hm (h8.trans d.q1n),rfl,rfl,fun w hw => ?_⟩;have h3:=q9 d.hr hw;simp only[h3,↓reduceIte]
  have ho:∀ i:Fin n,q1 d.π w i=(∏ j:Fin n,w j^e i j)*(u i (q0 w)).re:=by
   intro i;have h1:=congrArg Complex.re (hu_eq i w h3)
   have hE:q14 (e i) (q0 w)=((∏ j:Fin n,w j^e i j:ℝ):ℂ):=by
    simp[q14,q0]
   rw[hE,Complex.mul_re,ofReal_re,ofReal_im,zero_mul,xS0] at h1;exact h1
  have hf : ∏ i:Fin n,(q1 d.π w i)^h0 i =
    (∏ j:Fin n,w j^(∑ i:Fin n,h0 i*e i j))*unitProd w:=by
   calc ∏ i:Fin n,(q1 d.π w i)^h0 i
       = ∏ i:Fin n,((∏ j:Fin n,w j^e i j)^h0 i*((u i (q0 w)).re)^h0 i) :=
         xPc rfl fun i _=>by rw[ho i,mul_pow]
     _=(∏ i:Fin n,(∏ j:Fin n,w j^e i j)^h0 i)*unitProd w :=
         xPm
     _=(∏ j:Fin n,w j^(∑ i:Fin n,h0 i*e i j))*unitProd w:=by
         congr 1
         simp_rw [← Finset.prod_pow,← pow_mul,mul_comm (e _ _) (h0 _)]
         rw[Finset.prod_comm]
         refine xPc rfl fun j _ => ?_
         rw[Finset.prod_pow_eq_pow_sum]
  rw[hf]
  have h9 : ∏ j:Fin n,w j^hJ j =
    (∏ j:Fin n,w j^d.ν j) * ∏ j:Fin n,w j^(∑ i:Fin n,h0 i*e i j):=by
   simp only[hJ,pow_add,xPm]
  rw[h9];push_cast;ring
 let mkC:Q4 n->Q4 n:=fun d=>if hd:d∈ds then (ht d hd).choose else d
 refine ⟨ds.map mkC,?_,?_,?_,?_⟩
 {intro c' hI;obtain ⟨d,hd,rfl⟩:=xLm.mp hI;have h2:=(ht d hd).choose_spec
  exact ⟨d,hd,by simp only[mkC,hd,↓reduceDIte];exact h2.1,
   by simp only[mkC,hd,↓reduceDIte];exact h2.2.1⟩}
 {intro c' hI;obtain ⟨d,hd,rfl⟩:=xLm.mp hI;have h2:=(ht d hd).choose_spec;simp only[mkC,hd,↓reduceDIte];rw[h2.1,h2.2.1];exact hB.comp (hh.q19 d hd)}
 {intro c' hI w hw;obtain ⟨d,hd,rfl⟩:=xLm.mp hI;have h2:=(ht d hd).choose_spec;simp only[mkC,hd,↓reduceDIte] at hw ⊢;rw[h2.1] at hw;rw[h2.2.1,qp (hh.q19 d hd) (q9 d.hr hw)];exact hk _ ⟨(hh.q19 d hd).2.2 w (q9 d.hr hw),hh.q17 d hd w hw⟩}
 {intro g hg ⟨M,hM⟩
  have hq:IsCompact (xTs h4 ∪ ⋃ d∈ds,q1 d.π '' xTs d.φ):=by
   refine hh.q1p.union ?_
   have hx:∀ l:List (Q4 n),(∀ d∈l,Q1 d.π (ball 0 d.r) Ω) →
     IsCompact (⋃ d∈l,q1 d.π '' xTs d.φ):=by
    intro l;induction l with
    | nil=>intro _;simp
    | cons d l ih =>
     intro hl
     have hF:(⋃ e∈d :: l,q1 e.π '' xTs e.φ) =
       (q1 d.π '' xTs d.φ) ∪ ⋃ e∈l,q1 e.π '' xTs e.φ:=by
      ext x;simp
     rw[hF]
     exact ((q3 d.q1n).image_of_continuousOn ((hl d (xLs ..)).q18.mono d.q1n)).union
      (ih fun e he=>hl e (xLc d he))
   exact hx ds hh.q19
  obtain ⟨R,hD⟩:=hq.isBounded.subset_ball (0:Fin n->ℝ);set hn:ℝ:=max R 1;have hC:0 < hn:=lt_of_lt_of_le zero_lt_one (xXr R 1);let χ:(Fin n->ℝ)->ℝ:=qb 0 (4*hn)
  have h6:∀ z∈xTs h4 ∪ ⋃ d∈ds,q1 d.π '' xTs d.φ,χ z=1:=fun z hz =>
   qj (by linarith) (by
    rw[xMc,xDn,xS0];have hA:z∈ball (0:Fin n->ℝ) hn:=(hD.trans (xBb (xXl R 1))) hz;rw[xMb,xDn,xS0] at hA
    linarith)
  let hs:(Fin n->ℝ)->ℝ:=fun z=>(∏ i:Fin n,z i^h0 i)*χ z
  have h5:Continuous hs :=
   (continuous_finsetProd _ fun i _=>(xCa i).pow _).mul (qm _ _).continuous
  have h7:XHc hs :=
   (q3 (qf (by linarith))).mul_left
  obtain ⟨Cm,hG⟩:=h7.exists_bound_of_continuous h5
  let g':(Fin n->ℝ)->ℂ:=fun z =>
   (hs z:ℝ)•(if z∈Ω then g (q1 Φ z) else 0)
  have hb:Measurable g' :=
   h5.measurable.smul (zm hH hB.q18 hg)
  have hj:∃ M':ℝ,∀ z,‖g' z‖ ≤ M':=⟨max Cm 0*max M 0,fun z=>by
   dsimp[g'];rw[norm_mul,Complex.norm_real];refine mul_le_mul ((hG z).trans (xXl Cm 0)) ?_ (norm_nonneg _) (xXr Cm 0)
   split_ifs
   {exact (hM _).trans (xXl M 0)}
   {rw[norm_zero];exact xXr M 0}⟩
  have hv : ∫ z in q5 n,(((∏ i:Fin n,z i^h0 i)*h4 z:ℝ):ℂ)*g (q1 Φ z) =
    ∫ z in q5 n,(h4 z:ℝ)•g' z:=by
   congr 1;ext z;dsimp[g',hs]
   by_cases hz:z∈xTs h4
   {rw[h6 z (Or.inl hz),mul_one,if_pos (hh.q1q hz)];push_cast;ring}
   {rw[xNt hz];simp}
  rw[hv,hh.q1d g' hb hj,List.map_map];congr 1;refine List.map_congr_left fun d hd => ?_
  have h2:=(ht d hd).choose_spec;simp only[xCd,mkC,hd,↓reduceDIte];rw[h2.1,h2.2.1];refine xSi (q7 d.r) fun w hw => ?_
  have h3:=q9 d.hr hw;have hd_map:=hh.q19 d hd;rw[qp hd_map h3,h2.2.2 w hw];dsimp[g',hs]
  by_cases hu:w∈xTs d.φ
  {have hy:q1 d.π w∈xTs h4 ∪ ⋃ e∈ds,q1 e.π '' xTs e.φ :=
    Or.inr (mem_iUnion₂.mpr ⟨d,hd,w,hu,rfl⟩)
   rw[h6 _ hy,mul_one,if_pos (hd_map.2.2 w h3)];ring}
  {rw[xNt hu];simp}}
noncomputable def qC {n:ℕ} (r:ℝ) (q:Fin n->ℕ) (z:Fin n->ℂ):Fin n->ℂ :=
 fun i=>(r:ℂ)*z i^q i
lemma zO {n:ℕ} (r:ℝ) (q:Fin n->ℕ) (u:Fin n->ℝ) :
  q1 (qC r q) u=fun i=>r*u i^q i:=by
 ext i;simp[q1,qC,q0,← ofReal_pow,← ofReal_mul]
lemma q0Y {n:ℕ} {U S:Set (Fin n->ℝ)} (c:Q4 n)
  (hK:Q1 c.π (ball 0 c.r) U)
  (q17:∀ y∈q2 c.r,q1 c.π y∈S)
  {q:Fin n->ℕ} (hq:∀ i,1 ≤ q i) :
  ∃ c':Q4 n,
   c'.r=1 ∧
   c'.π=c.π∘qC c.r q ∧
   Q1 c'.π (ball 0 c'.r) U ∧
   (∀ u∈q2 c'.r,q1 c'.π u∈S) ∧
   (∀ g:(Fin n->ℝ)->ℂ,Measurable g->(∃ M:ℝ,∀ x,‖g x‖ ≤ M) -> ∫ y in q2 c.r,(((∏ i,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y) =
     ∫ u in q2 c'.r,(((∏ i,u i^c'.ν i)*c'.φ u:ℝ):ℂ)*g (q1 c'.π u)):=by
 obtain ⟨h7,hx,hh,hc⟩:=qH c.hr c.q1n;let powR:(Fin n->ℝ)->(Fin n->ℝ):=fun u i=>c.r*u i^q i
 have h5:Q1 (qC c.r q) (ball 0 1) (ball 0 c.r):=by
  refine Q1.pi (fun i=>(Q0.q15 c.r _).mul ((Q0.q16 i _).pow (q i))) fun u hu => ?_
  rw[mB0 zero_lt_one] at hu;rw[mB0 c.hr];intro i
  have hG : |u i| < 1:=by simpa using hu i
  have hH : |u i| ^ q i < 1:=pow_lt_one₀ (abs_nonneg _) hG (by have:=hq i;omega)
  have hO:(qC c.r q (q0 u) i).re=c.r*u i^q i:=by
   simp[qC,q0,← ofReal_pow,← ofReal_mul]
  rw[hO,xRa,abs_mul,xA0 c.hr,abs_pow];nlinarith [c.hr]
 let constFac:ℝ := ∏ i:Fin n,c.r^(c.ν i+1)*(q i:ℝ);let hQ:(Fin n->ℝ)->ℝ:=fun u=>constFac*c.φ (powR u)
 have hn:XCd ℝ (⊤ : ℕ∞) hQ :=
  contDiff_const.mul (c.q1o.comp (contDiff_pi.mpr fun i=>contDiff_const.mul ((contDiff_apply ℝ ℝ i).pow (q i))))
 have h6:xTs hQ⊆ball 0 1:=by
  set hz:ℝ:=max (1/2) ((h7/c.r)^(((xUv:Finset (Fin n)).sup q+1:ℝ)⁻¹));have ha:0 < h7/c.r:=div_pos hx c.hr;have h9:h7/c.r < 1:=(div_lt_one c.hr).mpr hh;have hb:hz < 1:=max_lt (by norm_num) (Real.rpow_lt_one ha.le h9 (by positivity))
  have hJ:Function.support hQ⊆closedBall 0 hz:=by
   intro u hu;have hB:c.φ (powR u)≠0:=fun h0=>hu (by simp[hQ,h0])
   have h8:powR u∈closedBall (0:Fin n->ℝ) h7:=hc (subset_closure hB);rw[xMc,xDn,xS0,xPle hx.le] at h8;rw[xMc,xDn,xS0,xPle (by positivity)];intro i;have hi:=h8 i;simp only[powR,xRa,abs_mul,xA0 c.hr,abs_pow] at hi ⊢;have hm : |u i| ^ q i ≤ h7/c.r:=(le_div_iff₀' c.hr).mpr hi
   have hE:(q i:ℝ) ≤ ((xUv:Finset (Fin n)).sup q+1:ℝ):=by
    have h1:q i ≤ (xUv:Finset (Fin n)).sup q:=Finset.le_sup (xFu i)
    exact_mod_cast (by omega:q i ≤ (xUv:Finset (Fin n)).sup q+1)
   have hC : |u i| ≤ (h7/c.r)^((q i:ℝ)⁻¹):=by
    have hp:(0:ℝ) < (q i:ℝ):=by exact_mod_cast (by have:=hq i;omega:0 < q i)
    calc |u i| = (|u i| ^ (q i:ℝ))^((q i:ℝ)⁻¹):=by
          rw[← Real.rpow_mul (abs_nonneg _),mul_inv_cancel₀ hp.ne',Real.rpow_one]
      _ ≤ (h7/c.r)^((q i:ℝ)⁻¹):=by
          rw[Real.rpow_natCast]
          exact Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hm (by positivity)
   have hl:(((xUv:Finset (Fin n)).sup q+1:ℝ)⁻¹) ≤ (q i:ℝ)⁻¹ :=
    inv_anti₀ (by exact_mod_cast (by have:=hq i;omega:0 < q i)) hE
   have hf:(h7/c.r)^((q i:ℝ)⁻¹) ≤
     (h7/c.r)^(((xUv:Finset (Fin n)).sup q+1:ℝ)⁻¹) :=
    Real.rpow_le_rpow_of_exponent_ge ha h9.le hl
   exact hC.trans (hf.trans (xXr _ _))
  exact (closure_minimal hJ isClosed_closedBall).trans (closedBall_subset_ball hb)
 let c':Q4 n :=
  {r:=1,hr:=zero_lt_one,π:=c.π∘qC c.r q,
   ν:=fun i=>c.ν i*q i+(q i-1),φ:=hQ,q1o:=hn,q1n:=h6 }
 refine ⟨c',rfl,rfl,hK.comp h5,fun u hu => ?_,fun g hg ⟨M,hM⟩ => ?_⟩
 {have h4:=q9 zero_lt_one hu;rw[qp h5 h4];refine q17 _ ?_;rw[zO];intro i _;have hG:=hu i trivial;refine ⟨mul_pos c.hr (pow_pos hG.1 _),?_⟩;have hP:u i^q i < 1:=pow_lt_one₀ hG.1.le hG.2 (by have:=hq i;omega);nlinarith [c.hr]}
 {rw[qn c,qn c'];let sc:(Fin n->ℝ)->(Fin n->ℝ):=fun w i=>c.r*w i
  have ht:sc '' q5 n=q5 n:=by
   ext y;constructor
   {rintro ⟨w,hw,rfl⟩ i;exact mul_pos c.hr (hw i)}
   {intro hy;refine ⟨fun i=>y i/c.r,fun i=>div_pos (hy i) c.hr,by
     ext i;simp[sc,mul_div_cancel₀ _ c.hr.ne']⟩}
  have hv:InjOn sc (q5 n):=fun w₁ _ w₂ _ heq=>by
   ext i;exact mul_left_cancel₀ c.hr.ne' (congrFun heq i)
  let Lsc:(Fin n->ℝ) →L[ℝ] (Fin n->ℝ):=c.r•ContinuousLinearMap.id ℝ (Fin n->ℝ)
  have he:∀ w∈q5 n,HasFDerivWithinAt sc Lsc (q5 n) w:=fun w _ =>
   ((hasFDerivAt_id w).const_smul c.r).hasFDerivWithinAt
  have ho : |Lsc.det| = c.r^n:=by
   have hI:LinearMap.toMatrix' Lsc.toLinearMap=Matrix.diagonal (fun _:Fin n=>c.r):=by
    ext i j;rw[LinearMap.toMatrix'_apply];by_cases hN:i=j
    {subst hN;simp[Lsc]}
    {simp[Lsc,Matrix.diagonal_apply_ne _ hN,xPn0 hN]}
   rw[ContinuousLinearMap.det,← LinearMap.det_toMatrix' Lsc.toLinearMap,hI,Matrix.det_diagonal];simp[xA0 c.hr]
  have h1:=xIj volume
   (qh n) he hv
   (fun y=>(((∏ i:Fin n,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y))
  rw[ht] at h1;rw[h1]
  have h2:=zX hq (fun w =>
   |Lsc.det| • ((((∏ i:Fin n,(sc w i)^c.ν i)*c.φ (sc w):ℝ):ℂ)*g (q1 c.π (sc w))))
  change ∫ w in q5 n,_=_ at h2
  rw[h2];refine xSi (qh n) fun u hu => ?_
  rw[ho]
  have hd:sc (fun i=>u i^q i)=powR u:=by ext i;simp[sc,powR]
  by_cases h4:u∈ball (0:Fin n->ℝ) 1
  {have hA:q1 c'.π u=q1 c.π (powR u):=by
    change q1 (c.π∘qC c.r q) u=_;rw[qp h5 h4,zO]
   rw[hd,hA];simp only[c',hQ,constFac,real_smul]
   have hk :
     (∏ i:Fin n,(q i:ℝ)*u i^(q i-1))*c.r^n *
      (∏ i:Fin n,(c.r*u i^q i)^c.ν i) =
     (∏ i:Fin n,u i^(c.ν i*q i+(q i-1))) *
      ∏ i:Fin n,c.r^(c.ν i+1)*(q i:ℝ):=by
    have hL:c.r^n = ∏ _i:Fin n,c.r:=by simp
    rw[hL,← xPm,← xPm,← xPm];refine xPc rfl fun i _ => ?_
    rw[mul_pow,← pow_mul,pow_add,pow_add,pow_one,mul_comm (q i) (c.ν i)];ring
   have h3:=congrArg (fun x:ℝ=>(x:ℂ)) hk;dsimp only[powR] at h3 ⊢;push_cast at h3 ⊢
   linear_combination (c.φ (fun i=>c.r*u i^q i):ℂ)*g (q1 c.π (fun i=>c.r*u i^q i))*h3}
  {have hj:hQ u=0:=xNt fun hs=>h4 (h6 hs)
   have hD:constFac≠0:=Finset.prod_ne_zero_iff.mpr fun i _ =>
    mul_ne_zero (pow_ne_zero _ c.hr.ne') (Nat.cast_ne_zero.mpr (by have:=hq i;omega))
   have hF:c.φ (powR u)=0:=(mul_eq_zero.mp hj).resolve_left hD;rw[hd,hF];simp[c',hj]}}
lemma q00 {n:ℕ} {jn:Set (Fin n->ℝ)} {h5:ℝ} (hX:0 < h5)
  {h7:ℝ->ℝ} (h8:XCd ℝ (⊤ : ℕ∞) h7)
  (h6:xTs h7⊆Ioo (-h5) h5)
  {hF:(Fin n->ℝ)->ℝ} {hk:List (Q4 n)}
  (ha:Q3 jn univ hF hk) :
  let U:Set (Fin (n+1)->ℝ):={x | |x 0| < h5/\x∘xSu∈jn}
  let ρ:(Fin (n+1)->ℝ)->ℝ:=fun x=>h7 (x 0)*hF (x∘xSu)
  let mkC:Bool->Q4 n->Q4 (n+1):=fun b c =>
   let h4:ℝ:=if b then 1 else -1
   let lam:ℝ:=h5/c.r
   {r:=c.r,hr:=c.hr,
    π:=fun z=>xCn (((h4*lam:ℝ):ℂ)*z 0) (c.π (z∘xSu)),
    ν:=xCn 0 c.ν,
    φ:=fun y=>lam*h7 (h4*lam*y 0)*c.φ (y∘xSu),
    q1o:=(contDiff_const.mul (h8.comp (contDiff_const.mul (contDiff_apply ℝ ℝ 0)))).mul
     (c.q1o.comp (contDiff_pi.mpr fun j=>contDiff_apply ℝ ℝ j.succ)),
    q1n:=by
     have hi:IsCompact (xTs h7) :=
      isCompact_Icc.of_isClosed_subset isClosed_closure (h6.trans Ioo_subset_Icc_self)
     obtain ⟨rz0,hrz0_pos,hrz0_lt,hrz0_sub⟩:∃ rz0:ℝ,0 < rz0/\rz0 < h5 ∧
       xTs h7⊆Icc (-rz0) rz0:=by
      by_cases ji:(xTs h7).Nonempty
      {obtain ⟨jm,jh,jv⟩:=hi.exists_isMaxOn ji continuous_abs.continuousOn;have hN : |jm| < h5:=abs_lt.mpr (h6 jh);set rz0:ℝ:=max (h5/2) |jm|
       refine ⟨rz0,lt_of_lt_of_le (half_pos hX) (xXl _ _),max_lt (half_lt_self hX) hN,fun t ht => ?_⟩;exact abs_le.mp ((jv ht).trans (xXr _ _))}
      {rw[Set.not_nonempty_iff_eq_empty] at ji;exact ⟨h5/2,half_pos hX,half_lt_self hX,by simp[ji]⟩}
     obtain ⟨rw0,hP,j4,hU⟩:=qH c.hr c.q1n;set rad:ℝ:=max (rz0/lam) rw0;have h3:0 < lam:=div_pos hX c.hr
     have j1:rad < c.r:=max_lt ((div_lt_iff₀ h3).mpr (by
      dsimp[lam];rw[mul_div_cancel₀ _ c.hr.ne'];exact hrz0_lt)) j4
     have ju:Function.support (fun y:Fin (n+1)->ℝ =>
       lam*h7 (h4*lam*y 0)*c.φ (y∘xSu))⊆closedBall 0 rad:=by
      intro y hy;simp only[xMs,ne_eq,mul_eq_zero,not_or] at hy;rw[xMc,xDn,xS0,xPle (by positivity)];intro i;refine xCs ?_ ?_ i
      {have j8:=hrz0_sub (subset_closure hy.1.2);have jg : |h4*lam*y 0| ≤ rz0:=abs_le.mpr j8
       have j9 : |h4| = 1:=by dsimp[h4];split_ifs <;> norm_num
       rw[abs_mul,abs_mul,j9,one_mul,xA0 h3] at jg;have jj : |y 0| ≤ rz0/lam:=(le_div_iff₀' h3).mpr jg;have hY : |y 0| ≤ rad:=jj.trans (xXl _ _);simpa using hY}
      {intro j;have hV:=hU (subset_closure hy.2);rw[xMc,xDn,xS0,xPle hP.le] at hV;exact (hV j).trans (xXr _ _)}
     exact (closure_minimal ju isClosed_closedBall).trans (closedBall_subset_ball j1) }
  Q3 U univ ρ (hk.flatMap fun c=>[mkC true c,mkC false c]):=by
 intro U ρ mkC
 have q1m:XCd ℝ (⊤ : ℕ∞) ρ :=
  (h8.comp (contDiff_apply ℝ ℝ 0)).mul
   (ha.q1m.comp (contDiff_pi.mpr fun j=>contDiff_apply ℝ ℝ j.succ))
 have q1q:xTs ρ⊆U:=by
  have h1:xTs ρ⊆{x:Fin (n+1)->ℝ | x 0∈xTs h7} :=
   (q0q _ _).trans
    (closure_minimal (fun x hx=>subset_closure (by simpa using hx))
     (isClosed_closure.preimage (xCa 0)))
  have h2:xTs ρ⊆{x:Fin (n+1)->ℝ | x∘xSu∈xTs hF} :=
   (tsupport_mul_subset_right _ _).trans
    (closure_minimal (fun x hx=>subset_closure (by simpa using hx))
     (isClosed_closure.preimage (continuous_pi fun j=>xCa j.succ)))
  intro x hx;exact ⟨abs_lt.mpr (h6 (h1 hx)),ha.q1q (h2 hx)⟩
 have q1p:XHc ρ:=by
  have jr:IsCompact (Icc (-h5) h5):=isCompact_Icc;have jq:IsCompact (xTs hF):=ha.q1p
  have hz:IsCompact ((fun p:ℝ × (Fin n->ℝ)=>(xCn p.1 p.2:Fin (n+1)->ℝ)) ''
    (Icc (-h5) h5 ×ˢ xTs hF)):=by
   have jf:Continuous (fun p:ℝ × (Fin n->ℝ)=>(xCn p.1 p.2:Fin (n+1)->ℝ)) :=
    continuous_pi fun i=>xCs continuous_fst (fun j=>(xCa j).comp continuous_snd) i
   exact (jr.prod jq).image jf
  refine hz.of_isClosed_subset isClosed_closure ?_;refine closure_minimal (fun x hx => ?_) hz.isClosed;simp only[xMs,ρ,ne_eq,mul_eq_zero,not_or] at hx;refine ⟨(x 0,x∘xSu),⟨Ioo_subset_Icc_self (h6 (subset_closure hx.1)),subset_closure hx.2⟩,?_⟩;ext i;refine xCs ?_ ?_ i <;> simp
 refine ⟨q1m,q1q,q1p,?_,fun _ _ _ _=>trivial,?_⟩
 {intro c' jD;obtain ⟨c,hc,hB⟩:=xLf.mp jD
  have hb:∃ b:Bool,c'=mkC b c:=by
   simp only[List.mem_cons,List.not_mem_nil,or_false] at hB
   rcases hB with rfl | rfl
   {exact ⟨true,rfl⟩}
   {exact ⟨false,rfl⟩}
  obtain ⟨b,rfl⟩:=hb;have h9:=ha.q19 c hc;let h4:ℝ:=if b then 1 else -1
  let lam:ℝ:=h5/c.r;refine Q1.pi (fun i => ?_) (fun y hy => ?_)
  {refine xCs ?_ ?_ i
   {simp only[mkC,xCz];exact (Q0.q15 (h4*lam) _).mul (Q0.q16 0 _)}
   {intro j;simp only[mkC,xCk]
    have hO:Q1 (fun z:Fin (n+1)->ℂ=>z∘xSu) (ball 0 c.r) (ball 0 c.r) :=
     Q1.pi (fun k=>Q0.q16 k.succ _) fun y hy=>by
      rw[mB0 c.hr] at hy ⊢;intro k;simpa[q0] using hy k.succ
    have ho:=(h9.comp hO)
    exact ⟨fun y hy=>((xCp (R:=ℂ) (φ:=fun _:Fin n=>ℂ) j).analyticAt _).comp (ho.1 y hy),fun y hy=>ho.2.1 y hy j⟩}}
  {rw[mB0 c.hr] at hy;refine ⟨?_,?_⟩
   {simp only[mkC,xCz,q0,Complex.mul_re,ofReal_re,ofReal_im,mul_zero,xS0]
    have j9 : |h4| = 1:=by dsimp[h4];split_ifs <;> norm_num
    have h3:0 < lam:=div_pos hX c.hr;rw[abs_mul,abs_mul,j9,one_mul,xA0 h3]
    have jj : |y 0| < c.r:=by simpa using hy 0
    calc lam * |y 0| < lam*c.r:=mul_lt_mul_of_pos_left jj h3
      _=h5:=div_mul_cancel₀ _ c.hr.ne'}
   {have hn:y∘xSu∈ball (0:Fin n->ℝ) c.r:=by
     rw[mB0 c.hr];intro j;exact hy j.succ
    have hj:(fun j:Fin n=>((mkC b c).π (q0 y) j.succ).re) =
      q1 c.π (y∘xSu):=by
     ext j
     have hR:q0 y∘xSu=q0 (y∘xSu):=by ext k;simp[q0]
     simp[mkC,q1,hR]
    change (fun j:Fin n=>((mkC b c).π (q0 y) j.succ).re)∈jn;rw[hj];exact h9.2.2 (y∘xSu) hn}}}
 {intro g hg ⟨M,hM⟩
  let e:ℝ × (Fin n->ℝ) ≃ᵐ (Fin (n+1)->ℝ) :=
   (MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) (0:Fin (n+1))).symm
  have jo:MeasurePreserving e volume volume :=
   (volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>ℝ) 0).symm _
  have hq:∀ (t:ℝ) (w:Fin n->ℝ),e (t,w)=xCn t w:=by
   intro t w;ext i;refine xCs ?_ ?_ i <;> simp[e]
  have hQ:Integrable (fun x:Fin (n+1)->ℝ=>(ρ x:ℝ)•g x) volume:=by
   simpa using qT (S:=univ) q1m.continuous q1p hg hM
  conv_lhs=>rw[setIntegral_univ,← jo.map_eq,integral_map_equiv,Measure.volume_eq_prod]
  have hI:Integrable (fun p:ℝ × (Fin n->ℝ)=>(ρ (e p):ℝ)•g (e p))
    (volume.prod volume):=by
   have:=(jo.integrable_comp_emb e.measurableEmbedding).mpr hQ;rwa[Measure.volume_eq_prod] at this
  rw[MeasureTheory.integral_prod _ hI]
  have hE:∀ (a:ℝ) (l:List ℂ),a•l.sum=(l.map (fun x=>a•x)).sum:=by
   intro a l;induction l with
   | nil=>simp
   | cons x l ihl=>simp[ihl,smul_add]
  have je:∀ t:ℝ,
    ∫ w:Fin n->ℝ,(ρ (e (t,w)):ℝ)•g (e (t,w)) =
     (hk.map fun c=>(h7 t:ℝ) • ∫ w' in q2 c.r,
       (((∏ j:Fin n,w' j^c.ν j)*c.φ w':ℝ):ℂ)*g (xCn t (q1 c.π w'))).sum:=by
   intro t
   have hH:Measurable (fun w:Fin n->ℝ=>g (xCn t w)) :=
    hg.comp (continuous_pi fun i=>xCs xCc (fun j=>xCa j) i).measurable
   have h1 : ∫ w:Fin n->ℝ,(ρ (e (t,w)):ℝ)•g (e (t,w)) =
     (h7 t:ℝ) • ∫ w in univ,(hF w:ℝ)•g (xCn t w):=by
    rw[setIntegral_univ,← integral_smul];congr 1;ext w;rw[hq t w];simp[ρ,mul_smul]
   rw[h1,ha.q1d (fun w=>g (xCn t w)) hH ⟨M,fun w=>hM _⟩,hE,List.map_map];rfl
  simp_rw [je]
  have hS:∀ c∈hk,Integrable (fun t:ℝ=>(h7 t:ℝ) • ∫ w' in q2 c.r,
     (((∏ j:Fin n,w' j^c.ν j)*c.φ w':ℝ):ℂ)*g (xCn t (q1 c.π w'))) volume:=by
   intro c hc;have h9:=ha.q19 c hc
   have hi:XHc h7 :=
    isCompact_Icc.of_isClosed_subset isClosed_closure (h6.trans Ioo_subset_Icc_self)
   obtain ⟨Cz,jB⟩:=hi.exists_bound_of_continuous h8.continuous
   have hh:Continuous (fun w':Fin n->ℝ=>(((∏ j:Fin n,w' j^c.ν j)*c.φ w':ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_finsetProd _ fun j _=>(xCa j).pow _).mul c.q1o.continuous)
   obtain ⟨Cc,jC⟩:=(isCompact_closedBall (0:Fin n->ℝ) c.r).exists_bound_of_continuousOn
    hh.continuousOn
   have hK:StronglyMeasurable (fun t:ℝ => ∫ w' in q2 c.r,
     (((∏ j:Fin n,w' j^c.ν j)*c.φ w':ℝ):ℂ)*g (xCn t (q1 c.π w'))):=by
    have ja:Measurable (fun p:ℝ × (Fin n->ℝ)=>(((∏ j:Fin n,p.2 j^c.ν j)*c.φ p.2:ℝ):ℂ) *
       (if p.2∈ball 0 c.r then g (xCn p.1 (q1 c.π p.2)) else 0)):=by
     have h1:Measurable (fun p:ℝ × (Fin n->ℝ)=>(((∏ j:Fin n,p.2 j^c.ν j)*c.φ p.2:ℝ):ℂ)) :=
      hh.measurable.comp measurable_snd
     have h2:Measurable (fun p:ℝ × (Fin n->ℝ) =>
       if p.2∈ball 0 c.r then g (xCn p.1 (q1 c.π p.2)) else 0):=by
      have j6:IsOpen ((univ:Set ℝ) ×ˢ ball (0:Fin n->ℝ) c.r):=isOpen_univ.prod xOb
      have hZ:XCo (fun p:ℝ × (Fin n->ℝ)=>(xCn p.1 (q1 c.π p.2):Fin (n+1)->ℝ))
        ((univ:Set ℝ) ×ˢ ball 0 c.r):=by
       refine continuousOn_pi.mpr fun i => ?_
       refine xCs ?_ (fun j => ?_) i
       {simp only[xCz];exact continuousOn_fst}
       {simp only[xCk]
        exact (xCa j).comp_continuousOn
         (h9.q18.comp continuousOn_snd (fun p (hp:p∈(univ:Set ℝ) ×ˢ ball (0:Fin n->ℝ) c.r)=>hp.2))}
      intro s hs
      have hC:Measurable (fun p:((univ:Set ℝ) ×ˢ ball (0:Fin n->ℝ) c.r)=>g (xCn p.1.1 (q1 c.π p.1.2))) :=
       hg.comp (continuousOn_iff_continuous_domRestrict.mp hZ).measurable
      have jt:(fun p:ℝ × (Fin n->ℝ)=>if p.2∈ball 0 c.r then g (xCn p.1 (q1 c.π p.2)) else 0) ⁻¹' s =
        (Subtype.val '' ((fun p:((univ:Set ℝ) ×ˢ ball (0:Fin n->ℝ) c.r)=>g (xCn p.1.1 (q1 c.π p.1.2))) ⁻¹' s)) ∪
         (if (0:ℂ)∈s then ((univ:Set ℝ) ×ˢ ball (0:Fin n->ℝ) c.r)ᶜ else ∅):=by
       ext ⟨t,w⟩;simp only[mem_preimage,mem_union,mem_image,Subtype.exists,mem_prod,mem_univ,true_and]
       by_cases hw:w∈ball (0:Fin n->ℝ) c.r
       {simp only[hw,↓reduceIte];constructor
        {intro h;left;exact ⟨(t,w),hw,h,rfl⟩}
        {rintro (⟨⟨t',w'⟩,_,h,hR⟩ | h)
         {cases hR;exact h}
         {split_ifs at h
          {exact absurd (show (t,w)∈(univ:Set ℝ) ×ˢ ball 0 c.r from ⟨trivial,hw⟩) h}
          {exact absurd h (Set.notMem_empty _)}}}}
       {simp only[hw,↓reduceIte];constructor
        {intro h;right;rw[if_pos h];exact fun hm=>hw hm.2}
        {rintro (⟨⟨t',w'⟩,hw',_,hR⟩ | h)
         {cases hR;exact absurd hw' hw}
         {split_ifs at h with h0;exact h0;exact absurd h (Set.notMem_empty _)}}}
      rw[jt]
      have jz:MeasurableEmbedding (Subtype.val:(univ ×ˢ ball (0:Fin n->ℝ) c.r:Set (ℝ × (Fin n->ℝ)))->ℝ × (Fin n->ℝ)) :=
       MeasurableEmbedding.subtype_coe j6.measurableSet
      refine MeasurableSet.union (jz.measurableSet_image.mpr (hC hs)) ?_
      split_ifs;exact j6.measurableSet.compl;exact MeasurableSet.empty
     exact h1.mul h2
    have heq_f:(fun t:ℝ => ∫ w' in q2 c.r,(((∏ j:Fin n,w' j^c.ν j)*c.φ w':ℝ):ℂ)*g (xCn t (q1 c.π w'))) =
      fun t:ℝ => ∫ w' in q2 c.r,
       (((∏ j:Fin n,w' j^c.ν j)*c.φ w':ℝ):ℂ) *
        (if w'∈ball 0 c.r then g (xCn t (q1 c.π w')) else 0):=by
     ext t;refine xSi (q7 c.r) fun w' hw' => ?_
     simp[q9 c.hr hw']
    rw[heq_f];exact ja.stronglyMeasurable.integral_prod_right'
   have jA:(volume (q2 (n:=n) c.r)).toReal ≥ 0:=ENNReal.toReal_nonneg;set B:ℝ:=max Cz 0*(max Cc 0*max M 0*(volume (q2 (n:=n) c.r)).toReal)
   have js:Integrable ((xTs h7).indicator fun _:ℝ=>B) volume :=
    (integrable_indicator_iff isClosed_closure.measurableSet).mpr
     (integrableOn_const (C:=B) (hs:=hi.measure_lt_top.ne))
   refine Integrable.mono' js (h8.continuous.stronglyMeasurable.smul hK).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
   by_cases ht:t∈xTs h7
   {rw[Set.indicator_of_mem ht,norm_smul];refine mul_le_mul ((jB t).trans (xXl Cz 0)) ?_ (norm_nonneg _) (xXr Cz 0)
    calc ‖∫ w' in q2 c.r,(((∏ j,w' j^c.ν j)*c.φ w':ℝ):ℂ)*g (xCn t (q1 c.π w'))‖
        ≤ ∫ w' in q2 c.r,‖(((∏ j,w' j^c.ν j)*c.φ w':ℝ):ℂ)*g (xCn t (q1 c.π w'))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _w' in q2 c.r,(max Cc 0*max M 0):=by
          refine setIntegral_mono_on ?_ (integrableOn_const (C:=max Cc 0*max M 0) (hs:=qU.ne))
            (q7 c.r) fun w' hw' => ?_
          { exact (qZ c h9 (hg.comp (continuous_pi fun i=>xCs xCc (fun j=>xCa j) i).measurable) (fun _=>hM _)).mono_set (qK c.r) |>.norm}
          { rw[norm_mul]
            exact mul_le_mul ((jC w' (xBc (q9 c.hr hw'))).trans (xXl Cc 0))
              ((hM _).trans (xXl M 0)) (norm_nonneg _) (xXr Cc 0)}
      _=max Cc 0*max M 0*(volume (q2 (n:=n) c.r)).toReal:=by
          rw[setIntegral_const,smul_eq_mul,Measure.real,mul_comm]}
   {rw[Set.indicator_of_notMem ht,xNt ht,zero_smul,norm_zero]}
  have hG:∀ l:List (Q4 n),(∀ c∈l,Integrable (fun t:ℝ=>(h7 t:ℝ) • ∫ w' in q2 c.r,(((∏ j:Fin n,w' j^c.ν j)*c.φ w':ℝ):ℂ)*g (xCn t (q1 c.π w'))) volume) →
    ∫ t:ℝ,(l.map fun c=>(h7 t:ℝ) • ∫ w' in q2 c.r,(((∏ j:Fin n,w' j^c.ν j)*c.φ w':ℝ):ℂ)*g (xCn t (q1 c.π w'))).sum =
    (l.map fun c => ∫ t:ℝ,(h7 t:ℝ) • ∫ w' in q2 c.r,
     (((∏ j:Fin n,w' j^c.ν j)*c.φ w':ℝ):ℂ)*g (xCn t (q1 c.π w'))).sum:=by
   intro l
   induction l with
   | nil=>intro _;simp
   | cons c l ih =>
    intro hl;have jl:=hl c (xLs ..)
    have jp:Integrable (fun t:ℝ=>(l.map fun d=>(h7 t:ℝ) • ∫ w' in q2 d.r,
      (((∏ j:Fin n,w' j^d.ν j)*d.φ w':ℝ):ℂ)*g (xCn t (q1 d.π w'))).sum) volume:=by
     clear ih jl
     induction l with
     | nil=>simp
     | cons d l' ih' =>
      simp only[xLq,xLu]
      exact (hl d (xLc c (xLs ..))).add
       (ih' fun e he=>hl e (by
        rcases List.mem_cons.mp he with rfl | he'
        {exact xLs ..}
        {exact xLc c (xLc d he')}))
    simp only[xLq,xLu];rw[integral_add jl jp,ih fun d hd=>hl d (xLc c hd)]
  rw[hG hk hS]
  have jk :
    (hk.map fun c => ∫ t:ℝ,(h7 t:ℝ) • ∫ w' in q2 c.r,(((∏ j:Fin n,w' j^c.ν j)*c.φ w':ℝ):ℂ)*g (xCn t (q1 c.π w'))).sum =
    ((hk.flatMap fun c=>[mkC true c,mkC false c]).map fun c' =>
     ∫ y in q2 c'.r,(((∏ i:Fin (n+1),y i^c'.ν i)*c'.φ y:ℝ):ℂ)*g (q1 c'.π y)).sum:=by
   have j5:∀ c∈hk,
     ∫ t:ℝ,(h7 t:ℝ) • ∫ w' in q2 c.r,
      (((∏ j:Fin n,w' j^c.ν j)*c.φ w':ℝ):ℂ)*g (xCn t (q1 c.π w')) =
     (∫ y in q2 (mkC true c).r,(((∏ i,y i^(mkC true c).ν i)*(mkC true c).φ y:ℝ):ℂ)*g (q1 (mkC true c).π y)) +
     (∫ y in q2 (mkC false c).r,
      (((∏ i,y i^(mkC false c).ν i)*(mkC false c).φ y:ℝ):ℂ)*g (q1 (mkC false c).π y)):=by
    intro c hc;have h9:=ha.q19 c hc
    let hL:ℝ->ℂ:=fun t=>(h7 t:ℝ) • ∫ w' in q2 c.r,
     (((∏ j:Fin n,w' j^c.ν j)*c.φ w':ℝ):ℂ)*g (xCn t (q1 c.π w'))
    have hA:Integrable hL volume:=hS c hc
    have hJ : ∫ t:ℝ,hL t=(∫ t in Ioo 0 h5,hL t) + ∫ t in Ioo (-h5) 0,hL t:=by
     have jy:(Ioo (-h5) 0∪Ioo 0 h5:Set ℝ) =ᵐ[volume] (Ioo (-h5) h5:Set ℝ):=by
      rw[MeasureTheory.ae_eq_set]
      have h1:(Ioo (-h5) 0∪Ioo 0 h5) \ Ioo (-h5) h5 = ∅ := by
       ext t;simp only[Set.mem_sdiff,Set.mem_union,Set.mem_Ioo,Set.mem_empty_iff_false,iff_false];rintro ⟨(⟨h1,h2⟩ | ⟨h1,h2⟩),hnot⟩
       {exact hnot ⟨by linarith,by linarith⟩}
       {exact hnot ⟨by linarith,by linarith⟩}
      have h2:Ioo (-h5) h5 \ (Ioo (-h5) 0∪Ioo 0 h5)={0}:=by
       ext t;simp only[Set.mem_sdiff,Set.mem_Ioo,Set.mem_union,Set.mem_singleton_iff];constructor
       {rintro ⟨⟨h1,h2⟩,hnot⟩;by_contra ht0
        rcases lt_or_gt_of_ne ht0 with jx | hgt
        {exact hnot (Or.inl ⟨h1,jx⟩)}
        {exact hnot (Or.inr ⟨hgt,h2⟩)}}
       {rintro rfl;exact ⟨⟨by linarith,hX⟩,by simp⟩}
      rw[h1,h2];exact ⟨measure_empty,measure_singleton 0⟩
     have jw : ∫ t:ℝ,hL t = ∫ t in Ioo (-h5) h5,hL t:=by
      rw[← integral_indicator measurableSet_Ioo]
      congr 1;ext t;simp only[Set.indicator];split_ifs with ht
      {rfl}
      {simp[hL,xNt (fun h=>ht (h6 h))]}
     rw[jw,← setIntegral_congr_set jy,
      setIntegral_union (disjoint_left.mpr fun t h1 h2=>by linarith [h1.2,h2.1])
       measurableSet_Ioo hA.integrableOn hA.integrableOn,add_comm]
    rw[hJ]
    have hv:∀ b:Bool,
      let h4:ℝ:=if b then 1 else -1
      let lam:ℝ:=h5/c.r
      (∫ t in (if b then Ioo 0 h5 else Ioo (-h5) 0),hL t) =
      ∫ y in q2 (mkC b c).r,
       (((∏ i,y i^(mkC b c).ν i)*(mkC b c).φ y:ℝ):ℂ)*g (q1 (mkC b c).π y):=by
     intro b h4 lam;have h3:0 < lam:=div_pos hX c.hr
     have jb : ∫ t in (if b then Ioo 0 h5 else Ioo (-h5) 0),hL t =
       ∫ y₀ in Ioo 0 c.r,lam•hL (h4*lam*y₀):=by
      let f1:ℝ->ℝ:=fun y₀=>h4*lam*y₀
      have j0:f1 '' Ioo 0 c.r=if b then Ioo 0 h5 else Ioo (-h5) 0:=by
       cases b <;> ext t <;> simp only[f1,h4,lam,↓reduceIte,Bool.false_eq_true,mem_image,mem_Ioo]
       {constructor
        {rintro ⟨y₀,⟨h1,h2⟩,rfl⟩
         have jx:h5/c.r*y₀ < h5:=by
          calc h5/c.r*y₀ < h5/c.r*c.r:=mul_lt_mul_of_pos_left h2 h3
            _=h5:=div_mul_cancel₀ _ c.hr.ne'
         exact ⟨by linarith,by nlinarith [h3]⟩}
        {rintro ⟨h1,h2⟩
         refine ⟨-t/(h5/c.r),⟨div_pos (by linarith) h3,(div_lt_iff₀ h3).mpr (by
          rw[mul_div_cancel₀ _ c.hr.ne'];linarith)⟩,?_⟩
         field_simp[hX.ne',c.hr.ne']}}
       {constructor
        {rintro ⟨y₀,⟨h1,h2⟩,rfl⟩
         have jx:h5/c.r*y₀ < h5:=by
          calc h5/c.r*y₀ < h5/c.r*c.r:=mul_lt_mul_of_pos_left h2 h3
            _=h5:=div_mul_cancel₀ _ c.hr.ne'
         exact ⟨by nlinarith [h3],by linarith⟩}
        {rintro ⟨h1,h2⟩
         refine ⟨t/(h5/c.r),⟨div_pos h1 h3,(div_lt_iff₀ h3).mpr (by
          rw[mul_div_cancel₀ _ c.hr.ne'];exact h2)⟩,?_⟩
         field_simp[hX.ne',c.hr.ne']}}
      have j3:InjOn f1 (Ioo 0 c.r):=fun x₁ _ x₂ _ hR=>by
       have ji:h4*lam≠0:=mul_ne_zero (by dsimp[h4];split_ifs <;> norm_num) h3.ne';exact mul_left_cancel₀ ji hR
      have hD:∀ y₀∈Ioo 0 c.r,HasDerivWithinAt f1 (h4*lam) (Ioo 0 c.r) y₀:=fun y₀ _=>by
       simpa[f1] using ((hasDerivAt_id y₀).const_mul (h4*lam)).hasDerivWithinAt
      rw[← j0,MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hD j3 hL];refine xSi measurableSet_Ioo fun y₀ _ => ?_
      have j9 : |h4| = 1:=by dsimp[h4];split_ifs <;> norm_num
      rw[abs_mul,j9,one_mul,xA0 h3]
     rw[jb]
     have hu:e ⁻¹' q2 c.r=Ioo 0 c.r ×ˢ q2 c.r:=by
      ext ⟨y₀,w'⟩;simp only[mem_preimage,q2,mem_univ_pi,mem_prod,mem_Ioo,e,MeasurableEquiv.piFinSuccAbove_symm_apply];constructor
      {intro h;exact ⟨by simpa using h 0,fun j=>by simpa using h j.succ⟩}
      {rintro ⟨h0,hw'⟩ i;refine xCs ?_ ?_ i
       {simpa using h0}
       {intro j;simpa using hw' j}}
     have jd:Q1 (mkC b c).π (ball 0 c.r) U:=by
      refine Q1.pi (fun i => ?_) (fun y hy => ?_)
      {refine xCs ?_ ?_ i
       {simp only[mkC,xCz];exact (Q0.q15 (h4*lam) _).mul (Q0.q16 0 _)}
       {intro j;simp only[mkC,xCk]
        have hO:Q1 (fun z:Fin (n+1)->ℂ=>z∘xSu) (ball 0 c.r) (ball 0 c.r) :=
         Q1.pi (fun k=>Q0.q16 k.succ _) fun y hy=>by
          rw[mB0 c.hr] at hy ⊢;intro k;simpa[q0] using hy k.succ
        have ho:=h9.comp hO;exact ⟨fun y hy=>((xCp (R:=ℂ) (φ:=fun _:Fin n=>ℂ) j).analyticAt _).comp (ho.1 y hy),fun y hy=>ho.2.1 y hy j⟩}}
      {rw[mB0 c.hr] at hy;refine ⟨?_,?_⟩
       {simp only[mkC,xCz,q0,Complex.mul_re,ofReal_re,ofReal_im,mul_zero,xS0]
        have j9 : |h4| = 1:=by dsimp[h4];split_ifs <;> norm_num
        rw[abs_mul,abs_mul,j9,one_mul,xA0 h3]
        have jj : |y 0| < c.r:=by simpa using hy 0
        calc lam * |y 0| < lam*c.r:=mul_lt_mul_of_pos_left jj h3
          _=h5:=div_mul_cancel₀ _ c.hr.ne'}
       {have hn:y∘xSu∈ball (0:Fin n->ℝ) c.r:=by
         rw[mB0 c.hr];intro j;exact hy j.succ
        have hj:(fun j:Fin n=>((mkC b c).π (q0 y) j.succ).re) =
          q1 c.π (y∘xSu):=by
         ext j
         have hR:q0 y∘xSu=q0 (y∘xSu):=by ext k;simp[q0]
         simp[mkC,q1,hR]
        change (fun j:Fin n=>((mkC b c).π (q0 y) j.succ).re)∈jn;rw[hj];exact h9.2.2 (y∘xSu) hn}}
     have j7:=(qZ (mkC b c) jd hg hM).mono_set
      (qK (mkC b c).r)
     have hT : ∫ y in q2 (mkC b c).r,
       (((∏ i,y i^(mkC b c).ν i)*(mkC b c).φ y:ℝ):ℂ)*g (q1 (mkC b c).π y) =
       ∫ y₀ in Ioo 0 c.r,∫ w' in q2 c.r,
        (((∏ i,(xCn y₀ w':Fin (n+1)->ℝ) i^(mkC b c).ν i)*(mkC b c).φ (xCn y₀ w'):ℝ):ℂ) *
         g (q1 (mkC b c).π (xCn y₀ w')):=by
      change ∫ y in q2 c.r,_=_
      rw[← jo.map_eq,setIntegral_map_equiv,hu,Measure.volume_eq_prod]
      have j2:IntegrableOn (fun p:ℝ × (Fin n->ℝ)=>(((∏ i,(e p) i^(mkC b c).ν i)*(mkC b c).φ (e p):ℝ):ℂ)*g (q1 (mkC b c).π (e p)))
        (Ioo 0 c.r ×ˢ q2 c.r) (volume.prod volume):=by
       have:=(jo.integrableOn_comp_preimage e.measurableEmbedding).mpr j7;rwa[hu,Measure.volume_eq_prod] at this
      rw[MeasureTheory.setIntegral_prod _ j2]
      refine xSi measurableSet_Ioo fun y₀ _ =>
       xSi (q7 c.r) fun w' _=>by rw[hq y₀ w']
     rw[hT];refine xSi measurableSet_Ioo fun y₀ _ => ?_
     dsimp only[hL];rw[← integral_smul,← integral_smul];refine xSi (q7 c.r) fun w' _ => ?_
     have jc:q1 (mkC b c).π (xCn y₀ w')=xCn (h4*lam*y₀) (q1 c.π w'):=by
      ext i;refine xCs ?_ ?_ i
      {simp[mkC,q1,q0,h4,lam]}
      {intro j
       have hR:q0 (xCn y₀ w')∘xSu=q0 w':=by ext k;simp[q0]
       simp[mkC,q1,hR]}
     rw[jc];simp only[mkC,xPv,xCz,xCk,pow_zero,one_mul,real_smul,h4,lam]
     have hW:(xCn y₀ w':Fin (n+1)->ℝ)∘xSu=w':=by ext j;simp
     rw[hW];push_cast;ring
    have ht:=hv true;have hf:=hv false;simp only[↓reduceIte,Bool.false_eq_true] at ht hf;rw[ht,hf]
   suffices ∀ l:List (Q4 n),(∀ c∈l,c∈hk) →
     (l.map fun c => ∫ t:ℝ,(h7 t:ℝ) • ∫ w' in q2 c.r,(((∏ j:Fin n,w' j^c.ν j)*c.φ w':ℝ):ℂ)*g (xCn t (q1 c.π w'))).sum =
     ((l.flatMap fun c=>[mkC true c,mkC false c]).map fun c' => ∫ y in q2 c'.r,(((∏ i:Fin (n+1),y i^c'.ν i)*c'.φ y:ℝ):ℂ)*g (q1 c'.π y)).sum from
    this hk (fun _ h=>h)
   intro l
   induction l with
   | nil=>intro _;simp
   | cons c l ih =>
    intro hl;simp only[xLq,xLu,xLx,List.cons_append,List.nil_append];rw[j5 c (hl c (xLs ..)),ih fun d hd=>hl d (xLc c hd)];ring
  exact jk}
end N5
open scoped Topology BigOperators
open Set Filter Metric MeasureTheory Complex
open N0 N3 N4 N5 N9
namespace N6
noncomputable def q4 {n:ℕ} (a b:Fin n) (z:Fin n->ℂ):Fin n->ℂ :=
 xUp z b (z a*z b)
lemma qd {n:ℕ} (a b:Fin n) (z:Fin n->ℝ) :
  q1 (q4 a b) z=xUp z b (z a*z b):=by
 classical
 ext i
 by_cases hi:i=b
 {subst hi;simp[q1,q4,q0]}
 {simp[q1,q4,xUn hi,q0]}
lemma qs {n:ℕ} (a b:Fin n) :
  Continuous (q1 (q4 a b)):=by
 classical
 rw[show q1 (q4 a b)=fun z=>xUp z b (z a*z b) from funext (qd a b)];refine continuous_pi fun i => ?_
 by_cases hi:i=b
 {subst hi;simp only[xUs];exact (xCa a).mul (xCa i)}
 {simp only[xUn hi];exact xCa i}
lemma qv {n:ℕ} {a b:Fin n} {r:ℝ} :
  Q1 (q4 a b) (q1 (q4 a b) ⁻¹' ball 0 r) (ball 0 r):=by
 classical
 refine Q1.pi (fun i => ?_) (fun z hz => ?_)
 {by_cases hi:i=b
  {subst hi;simpa[q4] using (Q0.q16 a _).mul (Q0.q16 i _)}
  {simpa[q4,xUn hi] using Q0.q16 i _}}
 {exact hz}
lemma za {n:ℕ} {p:Fin n->ℝ} (hp:p∈qk n)
  {r:ℝ} (hr:0 < r) (h2:∀ i:Fin n,0 < p i->r ≤ p i)
  {σ:Fin n->Bool} (h5:∀ i:Fin n,p i=0->σ i=true) (i:Fin n) :
  Q2 (fun z=>qa p σ z i) r:=by
 by_cases h4:p i=0
 {have h7:(fun z:Fin n->ℂ=>qa p σ z i)=fun z=>z i:=by
   ext z;simp[qa,h4,qi,h5 i h4]
  rw[h7];exact Q2.q16 i r}
 {have h1:0 < p i:=lt_of_le_of_ne (hp i) (Ne.symm h4);refine Q2.of_ne_zero ?_ ?_
  {exact (Q0.q15 (p i) _).add
    ((Q0.q15 (qi σ i) _).mul (Q0.q16 i _))}
  {intro x hx h0;have h6:=congrArg Complex.re h0;simp only[qa,q0,Complex.add_re,ofReal_re,Complex.mul_re,ofReal_im,mul_zero,xS0,Complex.zero_re] at h6;rw[mB0 hr] at hx
   have h9 : |x i| < r:=by simpa using hx i
   have ha:r ≤ p i:=h2 i h1
   have h3 : |qi σ i| = 1:=by unfold qi;split_ifs <;> norm_num
   have h8 : |qi σ i*x i| < p i:=by rw[abs_mul,h3,one_mul];linarith
   rw[abs_lt] at h8;linarith}}
lemma qz {n:ℕ} {a b:Fin n} (hg:a≠b)
  {r:ℝ} {F:(Fin n->ℂ)->ℂ} {α:Fin n->ℕ} {U:(Fin n->ℂ)->ℂ}
  (hU:Q0 U (ball 0 r))
  (hh:∀ y∈ball (0:Fin n->ℝ) r,U (q0 y)≠0)
  (hj:∀ y∈ball (0:Fin n->ℝ) r,F (q0 y)=q14 α (q0 y)*U (q0 y))
  {p:Fin n->ℝ} (hp:p∈qk n) {h2:ℝ} (hl:0 < h2)
  (hf:ball p h2⊆q1 (q4 a b) ⁻¹' ball 0 r)
  (hb:∀ i:Fin n,0 < p i->h2 ≤ p i)
  {σ:Fin n->Bool} (hn:∀ i:Fin n,p i=0->σ i=true) :
  let hx:Fin n->ℕ:=fun i=>if p i=0 then (if i=a then α a+α b else α i) else 0
  ∃ U':(Fin n->ℂ)->ℂ,
   Q0 U' (ball 0 h2) ∧
   (∀ w∈ball (0:Fin n->ℝ) h2,U' (q0 w)≠0) ∧
   (∀ w∈ball (0:Fin n->ℝ) h2,
    F (q4 a b (qa p σ (q0 w)))=q14 hx (q0 w)*U' (q0 w)):=by
 classical
 intro hx
 have h4:Q1 (qa p σ) (ball 0 h2) (q1 (q4 a b) ⁻¹' ball 0 r) :=
  qt hl hf σ
 have h1:Q1 (q4 a b∘qa p σ) (ball 0 h2) (ball 0 r) :=
  qv.comp h4
 let expPre:Fin n->ℕ:=fun i=>if i=a then α a+α b else α i
 let unitFac:(Fin n->ℂ)->ℂ:=fun z =>
  (∏ i:Fin n,if p i=0 then (1:ℂ) else (qa p σ z i)^expPre i) *
   U (q4 a b (qa p σ z))
 have h3:∀ i:Fin n,Q0 (fun z=>qa p σ z i) (ball 0 h2):=fun i =>
  (Q0.q15 (p i) _).add
   ((Q0.q15 (qi σ i) _).mul (Q0.q16 i _))
 have h6:∀ i:Fin n,p i≠0->∀ w∈ball (0:Fin n->ℝ) h2,
   qa p σ (q0 w) i≠0:=by
  intro i h5 w hw h0;have hm:=congrArg Complex.re h0;simp only[qa,q0,Complex.add_re,ofReal_re,Complex.mul_re,ofReal_im,mul_zero,xS0,Complex.zero_re] at hm;rw[mB0 hl] at hw
  have hv : |w i| < h2:=by simpa using hw i
  have ha:0 < p i:=lt_of_le_of_ne (hp i) (Ne.symm h5);have hu:h2 ≤ p i:=hb i ha
  have hk : |qi σ i| = 1:=by unfold qi;split_ifs <;> norm_num
  have ht : |qi σ i*w i| < p i:=by rw[abs_mul,hk,one_mul];linarith
  rw[abs_lt] at ht;linarith
 have h7:Q0 unitFac (ball 0 h2):=by
  refine (Q0.finsetProd xUv fun i _ => ?_).mul (hU.comp h1)
  by_cases h5:p i=0
  {simp only[h5,↓reduceIte];exact Q0.q15 1 _}
  {simp only[h5,↓reduceIte];exact (h3 i).pow (expPre i)}
 have h9:∀ w∈ball (0:Fin n->ℝ) h2,unitFac (q0 w)≠0:=by
  intro w hw;refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) ?_
  {by_cases h5:p i=0
   {simp[h5]}
   {simp only[h5,↓reduceIte];exact pow_ne_zero _ (h6 i h5 w hw)}}
  {have he:=h1.eq_realEmb hw;simp only[xCd] at he;rw[he];exact hh _ (h1.2.2 w hw)}
 refine ⟨unitFac,h7,h9,fun w hw => ?_⟩;have he:=h1.eq_realEmb hw;change F ((q4 a b∘qa p σ) (q0 w))=_;rw[he,hj _ (h1.2.2 w hw),← he];simp only[xCd];set z:Fin n->ℂ:=qa p σ (q0 w)
 have h8:q14 α (q4 a b z) = ∏ i:Fin n,z i^expPre i:=by
  unfold q14 q4;rw[← xMp xUv (fun i=>(xUp z b (z a*z b) i)^α i) (xFu b)];rw[← xMp (xUv.erase b) (fun i=>(xUp z b (z a*z b) i)^α i) (xMe.mpr ⟨hg,xFu a⟩)];rw[← xMp xUv (fun i=>z i^expPre i) (xFu b)];rw[← xMp (xUv.erase b) (fun i=>z i^expPre i) (xMe.mpr ⟨hg,xFu a⟩)]
  have hd : ∏ i∈(xUv.erase b).erase a,(xUp z b (z a*z b) i)^α i =
    ∏ i∈(xUv.erase b).erase a,z i^expPre i:=by
   refine xPc rfl fun i hi => ?_
   have ho:i≠a:=(xMe.mp hi).1;have hq:i≠b:=(xMe.mp (xMe.mp hi).2).1;simp[xUn hq,expPre,ho]
  rw[hd,xUs,xUn hg,mul_pow];simp only[expPre,↓reduceIte,hg.symm,pow_add];ring
 have hc : ∏ i:Fin n,z i^expPre i =
   q14 hx (q0 w) * ∏ i:Fin n,if p i=0 then (1:ℂ) else z i^expPre i:=by
  unfold q14;rw[← xPm];refine xPc rfl fun i _ => ?_
  by_cases h5:p i=0
  {have hs:z i=q0 w i:=by simp[z,qa,h5,qi,hn i h5,q0]
   simp[hx,expPre,h5,hs]}
  {simp[hx,h5]}
 dsimp only[unitFac];rw[h8,hc,mul_assoc]
lemma q0A {n:ℕ} {U S:Set (Fin n->ℝ)} (c:Q4 n)
  (j5:Q1 c.π (ball 0 c.r) U)
  (q17:∀ y∈q2 c.r,q1 c.π y∈S)
  {a b:Fin n} (hm:a≠b) :
  ∃ cs':List (Q4 n),
   (∀ c'∈cs',∃ (isA:Bool) (p:Fin n->ℝ) (σ:Fin n->Bool),p∈qk n/\(∀ i,0 < p i->c'.r ≤ p i)/\(∀ i,p i=0->σ i=true)/\ball p c'.r⊆q1 (if isA then q4 a b else q4 b a) ⁻¹' ball 0 c.r/\c'.π=c.π∘(if isA then q4 a b else q4 b a)∘qa p σ) ∧
   (∀ c'∈cs',Q1 c'.π (ball 0 c'.r) U) ∧
   (∀ c'∈cs',∀ w∈q2 c'.r,q1 c'.π w∈S) ∧
   (∀ g:(Fin n->ℝ)->ℂ,Measurable g->(∃ M:ℝ,∀ x,‖g x‖ ≤ M) -> ∫ y in q2 c.r,(((∏ i,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y)=(cs'.map fun c' => ∫ w in q2 c'.r,
       (((∏ i,w i^c'.ν i)*c'.φ w:ℝ):ℂ)*g (q1 c'.π w)).sum):=by
 classical
 have hh:∀ (a' b':Fin n) (jn:a'≠b'),
   let Ω:=q1 (q4 a' b') ⁻¹' ball 0 c.r;let h9:(Fin n->ℝ)->ℝ:=fun z=>qy (z b')*c.φ (q1 (q4 a' b') z)
   let j1:Fin n->ℕ:=xUp c.ν a' (c.ν a'+c.ν b'+1)
   ∃ hv:List (Q4 n),
    (∀ c'∈hv,∃ (p:Fin n->ℝ) (σ:Fin n->Bool),p∈qk n/\(∀ i,0 < p i->c'.r ≤ p i)/\(∀ i,p i=0->σ i=true)/\ball p c'.r⊆Ω/\c'.π=c.π∘q4 a' b'∘qa p σ) ∧
    (∀ c'∈hv,Q1 c'.π (ball 0 c'.r) U) ∧
    (∀ c'∈hv,∀ w∈q2 c'.r,q1 c'.π w∈S) ∧
    (∀ g:(Fin n->ℝ)->ℂ,Measurable g->(∃ M:ℝ,∀ x,‖g x‖ ≤ M) -> ∫ z in q5 n,(((∏ i,z i^j1 i)*h9 z:ℝ):ℂ)*g (q1 (c.π∘q4 a' b') z)=(hv.map fun c' => ∫ w in q2 c'.r,
        (((∏ i,w i^c'.ν i)*c'.φ w:ℝ):ℂ)*g (q1 c'.π w)).sum):=by
  intro a' b' jn Ω h9 j1;have ha:IsOpen Ω:=xOb.preimage (qs a' b')
  have hU:XCd ℝ (⊤ : ℕ∞) (q1 (q4 a' b')):=by
   rw[show q1 (q4 a' b')=fun z=>xUp z b' (z a'*z b') from funext (qd a' b')];refine contDiff_pi.mpr fun i => ?_
   by_cases hi:i=b'
   {subst hi;simp only[xUs];exact (contDiff_apply ℝ ℝ a').mul (contDiff_apply ℝ ℝ i)}
   {simp only[xUn hi];exact contDiff_apply ℝ ℝ i}
  have hb:XCd ℝ (⊤ : ℕ∞) h9 :=
   (q02.comp (contDiff_apply ℝ ℝ b')).mul (c.q1o.comp hU)
  have h7:xTs h9⊆Ω:=by
   have h1:xTs h9⊆q1 (q4 a' b') ⁻¹' xTs c.φ :=
    (N5.tsupport_mul_subset_right _ _).trans
     (closure_minimal (fun z hz=>subset_closure (by simpa using hz))
      (isClosed_closure.preimage (qs a' b')))
   exact h1.trans fun z hz=>c.q1n hz
  have hu:XHc h9:=by
   have jf:Function.support h9⊆closedBall (0:Fin n->ℝ) (max c.r 3):=by
    intro z hz;simp only[xMs,h9,ne_eq,mul_eq_zero,not_or] at hz;have jg:z b'∈Ioo (-2:ℝ) 3:=q03 (subset_closure hz.1)
    have j7:q1 (q4 a' b') z∈ball (0:Fin n->ℝ) c.r :=
     c.q1n (subset_closure hz.2)
    rw[mB0 c.hr] at j7;rw[xMc,xDn,xS0,xPle (by positivity)];intro i
    by_cases hi:i=b'
    {subst hi;have ja : |z i| ≤ 3:=abs_le.mpr ⟨by linarith [jg.1],jg.2.le⟩;exact (by simpa using ja:‖z i‖ ≤ 3).trans (xXr c.r 3)}
    {have jo:=j7 i;rw[qd,xUn hi] at jo;exact jo.le.trans (xXl c.r 3)}
   exact (isCompact_closedBall (0:Fin n->ℝ) (max c.r 3)).of_isClosed_subset isClosed_closure
    (closure_minimal jf isClosed_closedBall)
  let P:Q4 n->Prop:=fun d =>
   ∃ (p:Fin n->ℝ) (σ:Fin n->Bool),
    p∈qk n ∧
    (∀ i,0 < p i->d.r ≤ p i) ∧
    (∀ i,p i=0->σ i=true) ∧
    ball p d.r⊆Ω ∧
    d.π=qa p σ
  have j2:∀ c₁ c₂:Q4 n,c₁.r=c₂.r->c₁.π=c₂.π->c₁.ν=c₂.ν->P c₁->P c₂:=by
   rintro c₁ c₂ hr hπ _ ⟨p,σ,hp,h5,hV,hF,heq⟩;exact ⟨p,σ,hp,by rw[← hr];exact h5,hV,by rw[← hr];exact hF,hπ.symm.trans heq⟩
  obtain ⟨ds,hK,hR⟩:=Q3.glue hb h7 hu P j2 fun p hp=>by
   have je:p∈Ω:=h7 hp;obtain ⟨hj,hf,h8⟩:=xOi.mp ha p je
   by_cases hl:p∈qk n
   ·
    let posSet:Finset (Fin n):=xUv.filter fun i=>0 < p i
    set δ:ℝ:=if hne:posSet.Nonempty then min hj (posSet.inf' hne p) else hj
    have h0:0 < δ:=by
     dsimp[δ];split_ifs with hne
     {exact lt_min hf ((Finset.lt_inf'_iff hne).mpr fun i hi=>(xMf.mp hi).2)}
     {exact hf}
    have hn:δ ≤ hj:=by dsimp[δ];split_ifs;exact xMl _ _;exact le_rfl
    have h6:∀ i:Fin n,0 < p i->δ ≤ p i:=by
     intro i hi;have j8:i∈posSet:=xMf.mpr ⟨xFu i,hi⟩;dsimp[δ];rw[dif_pos ⟨i,j8⟩];exact (xMr0 _ _).trans (Finset.inf'_le p j8)
    have hk:ball p δ⊆Ω:=(xBb hn).trans h8;let η:(Fin n->ℝ)->ℝ:=qb p δ
    have hT:=qN hl h0 hk h6
     (qm p δ) (qf h0)
    refine ⟨ball p (δ/4),η,_,xOb,xBs (by linarith),
     fun x hx=>qj h0 (xBc hx),hT,?_⟩
    intro d hd;obtain ⟨σ,hV,rfl⟩:=xLm.mp hd;have hy:∀ i:Fin n,p i=0->σ i=true:=(xMf.mp (Finset.mem_toList.mp hV)).2;exact ⟨p,σ,hl,h6,hy,hk,rfl⟩
   ·
    simp only[qk,mem_ofPred_eq,not_forall,not_le] at hl;obtain ⟨hP,jh⟩:=hl;set δ:ℝ:=min hj (-p hP/2);have h0:0 < δ:=lt_min hf (by linarith);have hk:ball p δ⊆Ω:=(xBb (xMl _ _)).trans h8;let η:(Fin n->ℝ)->ℝ:=qb p δ
    have he:Q3 Ω (q5 n) η []:=by
     refine ⟨qm p δ,(qf h0).trans hk,q3 (qf h0),
      fun _ h=>by simp at h,fun _ h=>by simp at h,fun g _ _ => ?_⟩
     simp only[List.map_nil,List.sum_nil];refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
     have ho:x ∉ ball p δ:=by
      intro jj;rw[xMb,xDn,xPlt h0] at jj;have hi:=jj hP;simp only[xPb,xRa,abs_lt] at hi;have jm:δ ≤ -p hP/2:=xMr0 _ _;linarith [hx hP]
     dsimp only[η];rw[xNt fun hs=>ho (qf h0 hs),zero_smul]
    exact ⟨ball p (δ/4),η,[],xOb,xBs (by linarith),
     fun x hx=>qj h0 (xBc hx),he,
     fun _ h=>by simp at h⟩
  have hJ:Q1 (c.π∘q4 a' b') Ω U :=
   j5.comp qv
  have hI:∀ z∈Ω∩q5 n,q1 (c.π∘q4 a' b') z∈S:=by
   intro z ⟨hG,hzpos⟩;rw[qp qv hG];refine q17 _ ?_;rw[qu c.hr];refine ⟨fun i => ?_,hG⟩;rw[qd]
   by_cases hi:i=b'
   {subst hi;simp[mul_pos (hzpos a') (hzpos i)]}
   {simp[xUn hi,hzpos i]}
  have hH:∀ d∈ds,∀ i:Fin n,Q2 (fun z=>d.π z i) d.r:=by
   intro d hd i;obtain ⟨p,σ,hp,h5,hV,_,j6⟩:=hR d hd;rw[j6];exact za hp d.hr h5 hV i
  obtain ⟨hv,hE,hD,hN,hQ⟩ :=
   qS ha hJ hI j1 hK hH
  refine ⟨hv,fun c' jp => ?_,hD,hN,hQ⟩;obtain ⟨d,hd,hS,hW⟩:=hE c' jp;obtain ⟨p,σ,hp,h5,hV,hF,hd_π⟩:=hR d hd;refine ⟨p,σ,hp,by rw[hS];exact h5,hV,by rw[hS];exact hF,?_⟩;rw[hW,hd_π];rfl
 obtain ⟨jb,ht,hO,j4,hX⟩:=hh a b hm;obtain ⟨jc,hq,hL,j0,hY⟩:=hh b a hm.symm;refine ⟨jb ++ jc,?_,?_,?_,?_⟩
 {intro c' jp
  rcases List.mem_append.mp jp with hA | hB
  {obtain ⟨p,σ,hp,h1,h2,h3,h4⟩:=ht c' hA;exact ⟨true,p,σ,hp,h1,h2,h3,h4⟩}
  {obtain ⟨p,σ,hp,h1,h2,h3,h4⟩:=hq c' hB;exact ⟨false,p,σ,hp,h1,h2,h3,h4⟩}}
 {intro c' jp
  rcases List.mem_append.mp jp with hA | hB
  {exact hO c' hA}
  {exact hL c' hB}}
 {intro c' jp
  rcases List.mem_append.mp jp with hA | hB
  {exact j4 c' hA}
  {exact j0 c' hB}}
 {intro g hg ⟨M,hM⟩;rw[qn c];have hZ:=qZ c j5 hg hM
  have ji:=zy hm
   (fun y=>(((∏ i:Fin n,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y)) hZ
  change ∫ y in q5 n,_=_ at ji
  rw[ji,xLa,xLp,← hX g hg ⟨M,hM⟩,← hY g hg ⟨M,hM⟩]
  have hw:∀ (a' b':Fin n) (jn:a'≠b'),
    ∫ z in q5 n,(z a':ℝ)•((qy (z b'):ℝ)•((((∏ i:Fin n,(xUp z b' (z a'*z b') i)^c.ν i)*c.φ (xUp z b' (z a'*z b')):ℝ):ℂ)*g (q1 c.π (xUp z b' (z a'*z b'))))) =
    ∫ z in q5 n,
     (((∏ i:Fin n,z i^xUp c.ν a' (c.ν a'+c.ν b'+1) i)*(qy (z b')*c.φ (q1 (q4 a' b') z)):ℝ):ℂ) *
      g (q1 (c.π∘q4 a' b') z):=by
   intro a' b' jn;refine xSi (qh n) fun z _ => ?_
   rw[qd]
   by_cases hz:xUp z b' (z a'*z b')∈ball (0:Fin n->ℝ) c.r
   {have hG:z∈q1 (q4 a' b') ⁻¹' ball 0 c.r:=by
     simpa[mem_preimage,qd] using hz
    rw[qp qv hG,qd];simp only[real_smul]
    have jd:z a' * ∏ i:Fin n,(xUp z b' (z a'*z b') i)^c.ν i =
      ∏ i:Fin n,z i^xUp c.ν a' (c.ν a'+c.ν b'+1) i:=by
     rw[← xMp xUv (fun i=>(xUp z b' (z a'*z b') i)^c.ν i) (xFu b')];rw[← xMp (xUv.erase b') (fun i=>(xUp z b' (z a'*z b') i)^c.ν i) (xMe.mpr ⟨jn,xFu a'⟩)];rw[← xMp xUv (fun i=>z i^xUp c.ν a' (c.ν a'+c.ν b'+1) i) (xFu b')];rw[← xMp (xUv.erase b') (fun i=>z i^xUp c.ν a' (c.ν a'+c.ν b'+1) i) (xMe.mpr ⟨jn,xFu a'⟩)]
     have j3 : ∏ i∈(xUv.erase b').erase a',(xUp z b' (z a'*z b') i)^c.ν i =
       ∏ i∈(xUv.erase b').erase a',z i^xUp c.ν a' (c.ν a'+c.ν b'+1) i:=by
      refine xPc rfl fun i hi => ?_
      have jk:=(xMe.mp hi).1;have jl:=(xMe.mp (xMe.mp hi).2).1;rw[xUn jl,xUn jk]
     rw[j3,xUs,xUn jn,xUn jn.symm,xUs,mul_pow,pow_add,pow_add,pow_one];ring
    have hC:=congrArg (fun x:ℝ=>(x:ℂ)) jd;push_cast at hC ⊢
    linear_combination (qy (z b'):ℂ)*(c.φ (xUp z b' (z a'*z b')):ℂ) *
     g (q1 c.π (xUp z b' (z a'*z b')))*hC}
   {have j9:c.φ (xUp z b' (z a'*z b'))=0 :=
     xNt fun hs=>hz (c.q1n hs)
    simp[j9]}
  exact congrArg₂ (· + ·) (hw a b hm) (hw b a hm.symm)}
def qc {n:ℕ} (d:Fin n -> ℤ):ℕ :=
 (xUv:Finset (Fin n)).sup fun i=>(d i).natAbs
def qA {n:ℕ} (d:Fin n -> ℤ):ℕ :=
 (xUv.filter fun i:Fin n=>(d i).natAbs=qc d).card
def qE {n:ℕ} (d:Fin n -> ℤ):ℕ :=
 if ∃ i:Fin n,d i=(qc d : ℤ) then
  (xUv.filter fun i:Fin n=>d i < 0).card
 else
  (xUv.filter fun i:Fin n=>0 < d i).card
def qg {n:ℕ} (d:Fin n -> ℤ):ℕ :=
 qc d*((n+1)*(n+1))+qA d*(n+1)+qE d
lemma q0V {n:ℕ} (d:Fin n -> ℤ):qA d ≤ n:=by
 calc qA d ≤ (xUv:Finset (Fin n)).card:=Finset.card_filter_le _ _
   _=n:=Fintype.card_fin n
lemma q0o {n:ℕ} (d:Fin n -> ℤ):qE d ≤ n:=by
 unfold qE
 split_ifs
 {calc (xUv.filter fun i:Fin n=>d i < 0).card ≤ (xUv:Finset (Fin n)).card :=
      Finset.card_filter_le _ _
    _=n:=Fintype.card_fin n}
 {calc (xUv.filter fun i:Fin n=>0 < d i).card ≤ (xUv:Finset (Fin n)).card :=
      Finset.card_filter_le _ _
    _=n:=Fintype.card_fin n}
lemma zd {n:ℕ} {d₁ d₂:Fin n -> ℤ}
  (h:qc d₁ < qc d₂):qg d₁ < qg d₂:=by
 unfold qg;have hc:=q0V d₁;have ho:=q0o d₁;nlinarith
lemma qP {n:ℕ} {d₁ d₂:Fin n -> ℤ}
  (hm:qc d₁=qc d₂) (hc:qA d₁ < qA d₂) :
  qg d₁ < qg d₂:=by
 unfold qg;have ho:=q0o d₁;rw[hm];nlinarith
lemma q0n {n:ℕ} (d:Fin n -> ℤ) (P:Fin n->Prop) [DecidablePred P] :
  qg (fun i=>if P i then d i else 0) ≤ qg d:=by
 let d':Fin n -> ℤ := fun i=>if P i then d i else 0
 have h8:∀ i:Fin n,(d' i).natAbs ≤ (d i).natAbs:=fun i=>by
  dsimp[d'];split_ifs;exact le_rfl;exact Nat.zero_le _
 have h4:qc d' ≤ qc d :=
  Finset.sup_le fun i _=>(h8 i).trans (Finset.le_sup (f:=fun j=>(d j).natAbs) (xFu i))
 rcases lt_or_eq_of_le h4 with hlt | hmeq
 {exact (zd hlt).le}
 {by_cases hb:qc d=0
  {have hc:∀ i,d i=0:=fun i=>by
    have h1:(d i).natAbs ≤ 0:=hb ▸ Finset.le_sup (f:=fun j=>(d j).natAbs) (xFu i);exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero h1)
   have hd:d'=d:=by ext i;dsimp[d'];split_ifs <;> simp[hc i]
   change qg d' ≤ qg d;rw[hd]}
  {have ha:0 < qc d:=Nat.pos_of_ne_zero hb
   have h7:xUv.filter (fun i:Fin n=>(d' i).natAbs=qc d') ⊆
     xUv.filter (fun i:Fin n=>(d i).natAbs=qc d):=by
    intro i hi;simp only[xMf,xFu,true_and,hmeq] at hi ⊢
    have h5:P i:=by
     by_contra hnot;have:d' i=0:=if_neg hnot;rw[this,Int.natAbs_zero] at hi;omega
    simpa[d',h5] using hi
   have h3:qA d' ≤ qA d:=Finset.card_le_card h7
   rcases lt_or_eq_of_le h3 with hclt | hceq
   {exact (qP hmeq hclt).le}
   {have h2:=Finset.eq_of_subset_of_card_le h7 hceq.ge
    have h0:(∃ i:Fin n,d' i=(qc d' : ℤ))<->(∃ i:Fin n,d i=(qc d : ℤ)):=by
     rw[hmeq];constructor
     {rintro ⟨i,hi⟩
      have h5:P i:=by
       by_contra hnot;have:d' i=0:=if_neg hnot;rw[this] at hi;omega
      exact ⟨i,by simpa[d',h5] using hi⟩}
     {rintro ⟨i,hi⟩
      have h6:i∈xUv.filter (fun j:Fin n=>(d j).natAbs=qc d):=by
       simp[hi]
      rw[← h2] at h6;simp only[xMf,xFu,true_and,hmeq] at h6
      have h5:P i:=by
       by_contra hnot;have:d' i=0:=if_neg hnot;rw[this,Int.natAbs_zero] at h6;omega
      exact ⟨i,by simpa[d',h5] using hi⟩}
    have h9:qE d' ≤ qE d:=by
     unfold qE
     by_cases h1:∃ i:Fin n,d' i=(qc d' : ℤ)
     {rw[if_pos h1,if_pos (h0.mp h1)];refine Finset.card_le_card fun i hi => ?_
      simp only[xMf,xFu,true_and,d'] at hi ⊢
      split_ifs at hi with h5;exact hi;omega}
     {rw[if_neg h1,if_neg (mt h0.mpr h1)];refine Finset.card_le_card fun i hi => ?_
      simp only[xMf,xFu,true_and,d'] at hi ⊢
      split_ifs at hi with h5;exact hi;omega}
    change qg d' ≤ qg d;unfold qg;rw[hmeq,hceq];omega}}}
lemma q0x {n:ℕ} {d:Fin n -> ℤ}
  (q17:∃ r:Fin n,0 < d r) (hF:∃ s:Fin n,d s < 0) :
  ∃ a b:Fin n,a≠b ∧
   qg (xUp d a (d a+d b)) < qg d ∧
   qg (xUp d b (d b+d a)) < qg d:=by
 classical
 obtain ⟨h2,hy⟩:=q17;obtain ⟨h3,hB⟩:=hF
 have hE:1 ≤ qc d:=by
  have h1:1 ≤ (d h2).natAbs:=by omega
  exact h1.trans (Finset.le_sup (f:=fun i=>(d i).natAbs) (xFu h2))
 have h4:∀ i:Fin n,(d i).natAbs ≤ qc d:=fun i =>
  Finset.le_sup (f:=fun j=>(d j).natAbs) (xFu i)
 by_cases hc:∃ a:Fin n,d a=(qc d : ℤ)
 {obtain ⟨a,ha⟩:=hc
  have hv:a≠h3:=by intro h;subst h;omega
  refine ⟨a,h3,hv,?_,?_⟩
  ·
   let dA:=xUp d a (d a+d h3);change qg dA < qg d;have ho:=h4 h3
   have hg:(dA a).natAbs < qc d:=by
    simp only[dA,xUs];omega
   have hb:qc dA ≤ qc d:=Finset.sup_le fun i _=>by
    by_cases hi:i=a
    {subst hi;exact hg.le}
    {simp only[dA,xUn hi];exact h4 i}
   rcases lt_or_eq_of_le hb with hlt | hmeq
   {exact zd hlt}
   {refine qP hmeq ?_;refine Finset.card_lt_card ⟨fun i hi => ?_,fun hsub => ?_⟩
    {simp only[xMf,xFu,true_and,hmeq] at hi ⊢
     by_cases hG:i=a
     {subst hG;omega}
     {simpa[dA,xUn hG] using hi}}
    {have hp:a∈xUv.filter (fun i:Fin n=>(d i).natAbs=qc d):=by
      simp[ha]
     have:=hsub hp;simp only[xMf,xFu,true_and,hmeq] at this;omega}}
  ·
   let dB:=xUp d h3 (d h3+d a);change qg dB < qg d;have ho:=h4 h3
   have h6:(dB h3).natAbs < qc d:=by
    simp only[dB,xUs];omega
   have hm:dB a=(qc d : ℤ):=by
    simp[dB,xUn hv,ha]
   have h0:qc dB=qc d:=by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    {by_cases hi:i=h3
     {subst hi;exact h6.le}
     {simp only[dB,xUn hi];exact h4 i}}
    {have hJ:(dB a).natAbs ≤ qc dB :=
      Finset.le_sup (f:=fun i=>(dB i).natAbs) (xFu a)
     have heq_a:(dB a).natAbs=qc d:=by rw[hm];simp
     omega}
   by_cases hl:(d h3).natAbs=qc d
   {refine qP h0 ?_;refine Finset.card_lt_card ⟨fun i hi => ?_,fun hsub => ?_⟩
    {simp only[xMf,xFu,true_and,h0] at hi ⊢
     by_cases hn:i=h3
     {subst hn;omega}
     {simpa[dB,xUn hn] using hi}}
    {have h8:h3∈xUv.filter (fun i:Fin n=>(d i).natAbs=qc d):=by
      simp[hl]
     have:=hsub h8;simp only[xMf,xFu,true_and,h0] at this;omega}}
   {have h9:qA dB=qA d:=by
     unfold qA;congr 1;ext i;simp only[xMf,xFu,true_and,h0]
     by_cases hn:i=h3
     {subst hn;simp[hl,h6.ne]}
     {simp[dB,xUn hn]}
    have hz:qE dB < qE d:=by
     unfold qE;rw[if_pos ⟨a,by rw[h0];exact hm⟩,if_pos ⟨a,ha⟩];refine Finset.card_lt_card ⟨fun i hi => ?_,fun hsub => ?_⟩
     {simp only[xMf,xFu,true_and] at hi ⊢
      by_cases hn:i=h3
      {subst hn;simp only[dB,xUs] at hi;omega}
      {simpa[dB,xUn hn] using hi}}
     {have h8:h3∈xUv.filter (fun i:Fin n=>d i < 0):=by simp[hB]
      have:=hsub h8;simp only[xMf,xFu,true_and,dB,xUs] at this;omega}
    unfold qg;rw[h0,h9];omega}}
 ·
  have hd:(xUv:Finset (Fin n)).Nonempty:=⟨h2,xFu h2⟩
  obtain ⟨b,_,hs⟩:=Finset.exists_mem_eq_sup xUv hd (fun i=>(d i).natAbs)
  have hj:d b = -(qc d : ℤ):=by
   have hD:d b≠(qc d : ℤ):=fun h=>hc ⟨b,h⟩
   change qc d=(d b).natAbs at hs;omega
  have hv:h2≠b:=by intro h;subst h;omega
  have ht:d h2 < (qc d : ℤ):=by
   have hK:=h4 h2;have hL:d h2≠(qc d : ℤ):=fun h=>hc ⟨h2,h⟩
   omega
  refine ⟨h2,b,hv,?_,?_⟩
  ·
   let dA:=xUp d h2 (d h2+d b);change qg dA < qg d
   have h7:(dA h2).natAbs < qc d:=by
    simp only[dA,xUs];omega
   have hA:dA b = -(qc d : ℤ):=by
    simp[dA,xUn hv.symm,hj]
   have h5:qc dA=qc d:=by
    refine le_antisymm (Finset.sup_le fun i _ => ?_) ?_
    {by_cases hi:i=h2
     {subst hi;exact h7.le}
     {simp only[dA,xUn hi];exact h4 i}}
    {have hI:(dA b).natAbs ≤ qc dA :=
      Finset.le_sup (f:=fun i=>(dA i).natAbs) (xFu b)
     have heq_b:(dA b).natAbs=qc d:=by rw[hA];simp
     omega}
   have he:qA dA=qA d:=by
    unfold qA;congr 1;ext i;simp only[xMf,xFu,true_and,h5]
    by_cases hi:i=h2
    {subst hi
     have hw:(d i).natAbs≠qc d:=by omega
     simp[hw,h7.ne]}
    {simp[dA,xUn hi]}
   have hk:¬ ∃ i:Fin n,dA i=(qc dA : ℤ):=by
    rintro ⟨i,hi⟩;rw[h5] at hi
    by_cases hx:i=h2
    {subst hx;simp only[dA,xUs] at hi;omega}
    {simp only[dA,xUn hx] at hi;exact hc ⟨i,hi⟩}
   have hC:qE dA < qE d:=by
    unfold qE;rw[if_neg hk,if_neg hc];refine Finset.card_lt_card ⟨fun i hi => ?_,fun hsub => ?_⟩
    {simp only[xMf,xFu,true_and] at hi ⊢
     by_cases hx:i=h2
     {subst hx;simp only[dA,xUs] at hi;omega}
     {simpa[dA,xUn hx] using hi}}
    {have hu:h2∈xUv.filter (fun i:Fin n=>0 < d i):=by simp[hy]
     have:=hsub hu;simp only[xMf,xFu,true_and,dA,xUs] at this;omega}
   unfold qg;rw[h5,he];omega
  ·
   let dB:=xUp d b (d b+d h2);change qg dB < qg d
   have hf:(dB b).natAbs < qc d:=by
    simp only[dB,xUs];omega
   have hh:qc dB ≤ qc d:=Finset.sup_le fun i _=>by
    by_cases hi:i=b
    {subst hi;exact hf.le}
    {simp only[dB,xUn hi];exact h4 i}
   rcases lt_or_eq_of_le hh with hlt | hmeq
   {exact zd hlt}
   {refine qP hmeq ?_;refine Finset.card_lt_card ⟨fun i hi => ?_,fun hsub => ?_⟩
    {simp only[xMf,xFu,true_and,hmeq] at hi ⊢
     by_cases hH:i=b
     {subst hH;omega}
     {simpa[dB,xUn hH] using hi}}
    {have hq:b∈xUv.filter (fun i:Fin n=>(d i).natAbs=qc d):=by
      simp[hj]
     have:=hsub hq;simp only[xMf,xFu,true_and,hmeq] at this;omega}}
def Q9 {n:ℕ} (F₁ F₂:(Fin n->ℂ)->ℂ) (r:ℝ):Prop :=
 ∃ (α₁ α₂:Fin n->ℕ) (U₁ U₂:(Fin n->ℂ)->ℂ),
  Q0 U₁ (ball 0 r)/\Q0 U₂ (ball 0 r) ∧
  (∀ x∈ball (0:Fin n->ℝ) r,U₁ (q0 x)≠0) ∧
  (∀ x∈ball (0:Fin n->ℝ) r,U₂ (q0 x)≠0) ∧
  (∀ x∈ball (0:Fin n->ℝ) r,F₁ (q0 x)=q14 α₁ (q0 x)*U₁ (q0 x)) ∧
  (∀ x∈ball (0:Fin n->ℝ) r,F₂ (q0 x)=q14 α₂ (q0 x)*U₂ (q0 x)) ∧
  ∀ i:Fin n,α₁ i ≤ α₂ i
lemma Q9.trans {n:ℕ} {F₁ F₂ F₃:(Fin n->ℂ)->ℂ} {r:ℝ} (hr:0 < r)
  (hk:Q9 F₁ F₂ r) (hj:Q9 F₂ F₃ r):Q9 F₁ F₃ r:=by
 obtain ⟨h8,h0,hf,hg,hd,h1,h4,h5,ha,h3,hb⟩:=hk;obtain ⟨hm,he,hn,hh,ho,hc,h2,h6,hl,h7,h9⟩:=hj
 have hi:h0=hm:=Q2.q1k hr h1 ho h5 h2 fun x hx=>by
  rw[← h3 x hx,← hl x hx]
 subst hi;exact ⟨h8,he,hf,hh,hd,hc,h4,h6,ha,h7,fun i=>(hb i).trans (h9 i)⟩
def Q8 {n:ℕ} (F₁ F₂:(Fin n->ℂ)->ℂ) (r:ℝ):Prop :=
 Q9 F₁ F₂ r\/Q9 F₂ F₁ r
lemma zz {n:ℕ} {U S:Set (Fin n->ℝ)}
  (F₁ F₂:(Fin n->ℂ)->ℂ) (Es:List ((Fin n->ℂ)->ℂ))
  (Ls:List (((Fin n->ℂ)->ℂ) × ((Fin n->ℂ)->ℂ))) :
  ∀ (c:Q4 n),
   Q1 c.π (ball 0 c.r) U →
   (∀ y∈q2 c.r,q1 c.π y∈S) →
   Q2 (F₁∘c.π) c.r →
   Q2 (F₂∘c.π) c.r →
   (∀ E∈Es,Q2 (E∘c.π) c.r) →
   (∀ p∈Ls,Q9 (p.1∘c.π) (p.2∘c.π) c.r) →
   ∃ cs':List (Q4 n),
    (∀ c'∈cs',Q1 c'.π (ball 0 c'.r) U) ∧
    (∀ c'∈cs',∀ w∈q2 c'.r,q1 c'.π w∈S) ∧
    (∀ c'∈cs',Q8 (F₁∘c'.π) (F₂∘c'.π) c'.r) ∧
    (∀ c'∈cs',∀ E∈Es,Q2 (E∘c'.π) c'.r) ∧
    (∀ c'∈cs',∀ p∈Ls,Q9 (p.1∘c'.π) (p.2∘c'.π) c'.r) ∧
    (∀ g:(Fin n->ℝ)->ℂ,Measurable g->(∃ M:ℝ,∀ x,‖g x‖ ≤ M) -> ∫ y in q2 c.r,(((∏ i,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y)=(cs'.map fun c' => ∫ w in q2 c'.r,
        (((∏ i,w i^c'.ν i)*c'.φ w:ℝ):ℂ)*g (q1 c'.π w)).sum):=by
 classical
 suffices h:∀ k:ℕ,∀ (c:Q4 n) (h2 h1:Fin n->ℕ) (hf he:(Fin n->ℂ)->ℂ),
   qg (fun i=>(h2 i : ℤ)-(h1 i : ℤ))=k →
   Q1 c.π (ball 0 c.r) U →
   (∀ y∈q2 c.r,q1 c.π y∈S) →
   Q0 hf (ball 0 c.r)->Q0 he (ball 0 c.r) →
   (∀ y∈ball (0:Fin n->ℝ) c.r,hf (q0 y)≠0) →
   (∀ y∈ball (0:Fin n->ℝ) c.r,he (q0 y)≠0) →
   (∀ y∈ball (0:Fin n->ℝ) c.r,(F₁∘c.π) (q0 y)=q14 h2 (q0 y)*hf (q0 y)) →
   (∀ y∈ball (0:Fin n->ℝ) c.r,(F₂∘c.π) (q0 y)=q14 h1 (q0 y)*he (q0 y)) →
   (∀ E∈Es,Q2 (E∘c.π) c.r) →
   (∀ p∈Ls,Q9 (p.1∘c.π) (p.2∘c.π) c.r) →
   ∃ cs':List (Q4 n),
    (∀ c'∈cs',Q1 c'.π (ball 0 c'.r) U) ∧
    (∀ c'∈cs',∀ w∈q2 c'.r,q1 c'.π w∈S) ∧
    (∀ c'∈cs',Q8 (F₁∘c'.π) (F₂∘c'.π) c'.r) ∧
    (∀ c'∈cs',∀ E∈Es,Q2 (E∘c'.π) c'.r) ∧
    (∀ c'∈cs',∀ p∈Ls,Q9 (p.1∘c'.π) (p.2∘c'.π) c'.r) ∧
    (∀ g:(Fin n->ℝ)->ℂ,Measurable g->(∃ M:ℝ,∀ x,‖g x‖ ≤ M) -> ∫ y in q2 c.r,(((∏ i,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y)=(cs'.map fun c' => ∫ w in q2 c'.r,
        (((∏ i,w i^c'.ν i)*c'.φ w:ℝ):ℂ)*g (q1 c'.π w)).sum) by
  intro c hD q17 ⟨h2,hf,h9,h3,ha⟩ ⟨h1,he,h8,h4,hb⟩ hN hO;exact h _ c h2 h1 hf he rfl hD q17 h9 h8 h3 h4 ha hb hN hO
 intro k
 induction k using Nat.strongRecOn with
 | ind k ih =>
  intro c h2 h1 hf he hk hD q17 h9 h8 h3 h4 ha hb hN hO
  by_cases hn:(∀ i,h2 i ≤ h1 i)\/(∀ i,h1 i ≤ h2 i)
  {refine ⟨[c],by simpa using hD,by simpa using q17,
    fun c' jr => ?_,
    fun c' jr=>by simp only[List.mem_singleton] at jr;subst jr;exact hN,
    fun c' jr=>by simp only[List.mem_singleton] at jr;subst jr;exact hO,
    fun g _ _=>by simp⟩
   simp only[List.mem_singleton] at jr;subst jr
   rcases hn with hle | hle
   {exact Or.inl ⟨h2,h1,hf,he,h9,h8,h3,h4,ha,hb,hle⟩}
   {exact Or.inr ⟨h1,h2,he,hf,h8,h9,h4,h3,hb,ha,hle⟩}}
  {push Not at hn;obtain ⟨⟨r,hr⟩,⟨s,hs⟩⟩:=hn;let d:Fin n -> ℤ := fun i=>(h2 i : ℤ)-(h1 i : ℤ)
   obtain ⟨a,b,hC,hT,hV⟩:=q0x (d:=d)
    ⟨r,by dsimp[d];omega⟩ ⟨s,by dsimp[d];omega⟩
   obtain ⟨hh,hj,hG,hM,hL⟩:=q0A c hD q17 hC
   have hi:∀ c'∈hh,∃ cs_sub:List (Q4 n),
     (∀ j6∈cs_sub,Q1 j6.π (ball 0 j6.r) U) ∧
     (∀ j6∈cs_sub,∀ w∈q2 j6.r,q1 j6.π w∈S) ∧
     (∀ j6∈cs_sub,Q8 (F₁∘j6.π) (F₂∘j6.π) j6.r) ∧
     (∀ j6∈cs_sub,∀ E∈Es,Q2 (E∘j6.π) j6.r) ∧
     (∀ j6∈cs_sub,∀ p∈Ls,Q9 (p.1∘j6.π) (p.2∘j6.π) j6.r) ∧
     (∀ g:(Fin n->ℝ)->ℂ,Measurable g->(∃ M:ℝ,∀ x,‖g x‖ ≤ M) -> ∫ y in q2 c'.r,(((∏ i,y i^c'.ν i)*c'.φ y:ℝ):ℂ)*g (q1 c'.π y)=(cs_sub.map fun j6 => ∫ w in q2 j6.r,
         (((∏ i,w i^j6.ν i)*j6.φ w:ℝ):ℂ)*g (q1 j6.π w)).sum):=by
    intro c' jr;obtain ⟨isA,p,σ,hp,h7,hR,h6,h5⟩:=hj c' jr
    have hI:∀ (a' b':Fin n) (ja:a'≠b'),
      ball p c'.r⊆q1 (q4 a' b') ⁻¹' ball 0 c.r →
      c'.π=c.π∘q4 a' b'∘qa p σ →
      qg (xUp d a' (d a'+d b')) < qg d →
      ∃ cs_sub:List (Q4 n),
       (∀ j6∈cs_sub,Q1 j6.π (ball 0 j6.r) U) ∧
       (∀ j6∈cs_sub,∀ w∈q2 j6.r,q1 j6.π w∈S) ∧
       (∀ j6∈cs_sub,Q8 (F₁∘j6.π) (F₂∘j6.π) j6.r) ∧
       (∀ j6∈cs_sub,∀ E∈Es,Q2 (E∘j6.π) j6.r) ∧
       (∀ j6∈cs_sub,∀ p∈Ls,Q9 (p.1∘j6.π) (p.2∘j6.π) j6.r) ∧
       (∀ g:(Fin n->ℝ)->ℂ,Measurable g->(∃ M:ℝ,∀ x,‖g x‖ ≤ M) -> ∫ y in q2 c'.r,(((∏ i,y i^c'.ν i)*c'.φ y:ℝ):ℂ)*g (q1 c'.π y)=(cs_sub.map fun j6 => ∫ w in q2 j6.r,
           (((∏ i,w i^j6.ν i)*j6.φ w:ℝ):ℂ)*g (q1 j6.π w)).sum):=by
     intro a' b' ja j4 js jq;let jn:Fin n->ℕ:=fun i=>if p i=0 then (if i=a' then h2 a'+h2 b' else h2 i) else 0
     let jc:Fin n->ℕ:=fun i=>if p i=0 then (if i=a' then h1 a'+h1 b' else h1 i) else 0
     obtain ⟨jm,jp,ho,jo⟩ :=
      qz ja h9 h3 ha hp c'.hr j4 h7 hR
     obtain ⟨jd,jl,hz,jh⟩ :=
      qz ja h8 h4 hb hp c'.hr j4 h7 hR
     have hJ:(fun i=>(jn i : ℤ)-(jc i : ℤ)) =
       fun i=>if p i=0 then xUp d a' (d a'+d b') i else 0:=by
      ext i;dsimp[jn,jc,d]
      by_cases hU:p i=0
      {by_cases hZ:i=a'
       {subst hZ;simp[hU];ring}
       {simp[hU,hZ]}}
      {simp[hU]}
     have hA:qg (fun i=>(jn i : ℤ)-(jc i : ℤ)) < k:=by
      rw[hJ,← hk];exact (q0n _ _).trans_lt jq
     have jb:∀ E∈Es,Q2 (E∘c'.π) c'.r:=by
      intro E hE;obtain ⟨j2,UE,hX,hP,hW⟩:=hN E hE
      obtain ⟨j7,j3,hK,ji⟩ :=
       qz ja hX hP hW hp c'.hr j4 h7 hR
      exact ⟨_,j7,j3,hK,fun w hw=>by rw[js];exact ji w hw⟩
     have je:∀ q∈Ls,Q9 (q.1∘c'.π) (q.2∘c'.π) c'.r:=by
      intro q hq;obtain ⟨j0,j1,hS,hQ,hu,hB,hF,hH,hm,hy,hv⟩:=hO q hq
      obtain ⟨jk,j8,ht,j5⟩ :=
       qz ja hu hF hm hp c'.hr j4 h7 hR
      obtain ⟨j9,jg,hx,jf⟩ :=
       qz ja hB hH hy hp c'.hr j4 h7 hR
      refine ⟨_,_,jk,j9,j8,jg,ht,hx,
       fun w hw=>by rw[js];exact j5 w hw,
       fun w hw=>by rw[js];exact jf w hw,fun i => ?_⟩
      split_ifs
      {exact Nat.add_le_add (hv a') (hv b')}
      {exact hv i}
      {exact le_rfl}
     exact ih _ hA c' jn jc jm jd rfl (hG c' jr) (hM c' jr)
      jp jl ho hz
      (fun w hw=>by rw[js];exact jo w hw)
      (fun w hw=>by rw[js];exact jh w hw) jb je
    cases isA with
    | true=>exact hI a b hC (by simpa using h6) (by simpa using h5) hT
    | false=>exact hI b a hC.symm (by simpa using h6) (by simpa using h5) hV
   let sub:Q4 n->List (Q4 n):=fun c'=>if jr:c'∈hh then (hi c' jr).choose else []
   refine ⟨hh.flatMap sub,?_,?_,?_,?_,?_,?_⟩
   {intro j6 jj;obtain ⟨c',jr,h0⟩:=xLf.mp jj;simp only[sub,jr,↓reduceDIte] at h0;exact (hi c' jr).choose_spec.1 j6 h0}
   {intro j6 jj;obtain ⟨c',jr,h0⟩:=xLf.mp jj;simp only[sub,jr,↓reduceDIte] at h0;exact (hi c' jr).choose_spec.2.1 j6 h0}
   {intro j6 jj;obtain ⟨c',jr,h0⟩:=xLf.mp jj;simp only[sub,jr,↓reduceDIte] at h0;exact (hi c' jr).choose_spec.2.2.1 j6 h0}
   {intro j6 jj;obtain ⟨c',jr,h0⟩:=xLf.mp jj;simp only[sub,jr,↓reduceDIte] at h0;exact (hi c' jr).choose_spec.2.2.2.1 j6 h0}
   {intro j6 jj;obtain ⟨c',jr,h0⟩:=xLf.mp jj;simp only[sub,jr,↓reduceDIte] at h0;exact (hi c' jr).choose_spec.2.2.2.2.1 j6 h0}
   {intro g hg hY;rw[hL g hg hY]
    suffices ∀ l:List (Q4 n),(∀ c'∈l,c'∈hh) →
      (l.map fun c' => ∫ y in q2 c'.r,(((∏ i,y i^c'.ν i)*c'.φ y:ℝ):ℂ)*g (q1 c'.π y)).sum =
      ((l.flatMap sub).map fun j6 => ∫ w in q2 j6.r,(((∏ i,w i^j6.ν i)*j6.φ w:ℝ):ℂ)*g (q1 j6.π w)).sum from
     this hh (fun _ h=>h)
    intro l
    induction l with
    | nil=>intro _;simp
    | cons c' l ihl =>
     intro hl;have jr:=hl c' (xLs ..);simp only[xLq,xLu,xLx,xLa,xLp];rw[(hi c' jr).choose_spec.2.2.2.2.2 g hg hY,ihl fun d hd=>hl d (xLc c' hd)];simp[sub,jr]}}
lemma zQ {n:ℕ} {U S:Set (Fin n->ℝ)} {ρ:(Fin n->ℝ)->ℝ}
  {cs:List (Q4 n)} (h8:Q3 U S ρ cs)
  (F₁ F₂:(Fin n->ℂ)->ℂ) (Es:List ((Fin n->ℂ)->ℂ))
  (h9:∀ c∈cs,Q2 (F₁∘c.π) c.r)
  (ha:∀ c∈cs,Q2 (F₂∘c.π) c.r)
  (he:∀ c∈cs,∀ E∈Es,Q2 (E∘c.π) c.r) :
  ∃ cs':List (Q4 n),
   Q3 U S ρ cs' ∧
   (∀ c'∈cs',Q8 (F₁∘c'.π) (F₂∘c'.π) c'.r) ∧
   (∀ c'∈cs',∀ E∈Es,Q2 (E∘c'.π) c'.r):=by
 classical
 have h7:∀ c∈cs,∃ h6:List (Q4 n),
   (∀ c'∈h6,Q1 c'.π (ball 0 c'.r) U) ∧
   (∀ c'∈h6,∀ w∈q2 c'.r,q1 c'.π w∈S) ∧
   (∀ c'∈h6,Q8 (F₁∘c'.π) (F₂∘c'.π) c'.r) ∧
   (∀ c'∈h6,∀ E∈Es,Q2 (E∘c'.π) c'.r) ∧
   (∀ g:(Fin n->ℝ)->ℂ,Measurable g->(∃ M:ℝ,∀ x,‖g x‖ ≤ M) -> ∫ y in q2 c.r,(((∏ i,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y)=(h6.map fun c' => ∫ w in q2 c'.r,
       (((∏ i,w i^c'.ν i)*c'.φ w:ℝ):ℂ)*g (q1 c'.π w)).sum):=by
  intro c hc
  obtain ⟨h6,h1,h2,h3,h4,_,h5⟩:=zz F₁ F₂ Es [] c
   (h8.q19 c hc) (h8.q17 c hc) (h9 c hc) (ha c hc) (he c hc) (fun _ h=>by simp at h)
  exact ⟨h6,h1,h2,h3,h4,h5⟩
 let sub:Q4 n->List (Q4 n):=fun c=>if hc:c∈cs then (h7 c hc).choose else []
 refine ⟨cs.flatMap sub,⟨h8.q1m,h8.q1q,h8.q1p,?_,?_,?_⟩,?_,?_⟩
 {intro c' hf;obtain ⟨c,hc,h0⟩:=xLf.mp hf;simp only[sub,hc,↓reduceDIte] at h0;exact (h7 c hc).choose_spec.1 c' h0}
 {intro c' hf;obtain ⟨c,hc,h0⟩:=xLf.mp hf;simp only[sub,hc,↓reduceDIte] at h0;exact (h7 c hc).choose_spec.2.1 c' h0}
 {intro g hg hb;rw[h8.q1d g hg hb]
  suffices ∀ l:List (Q4 n),(∀ c∈l,c∈cs) →
    (l.map fun c => ∫ y in q2 c.r,(((∏ i,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y)).sum =
    ((l.flatMap sub).map fun c' => ∫ w in q2 c'.r,(((∏ i,w i^c'.ν i)*c'.φ w:ℝ):ℂ)*g (q1 c'.π w)).sum from
   this cs (fun _ h=>h)
  intro l
  induction l with
  | nil=>intro _;simp
  | cons c l ih =>
   intro hl;have hc:=hl c (xLs ..);simp only[xLq,xLu,xLx,xLa,xLp];rw[(h7 c hc).choose_spec.2.2.2.2 g hg hb,ih fun d hd=>hl d (xLc c hd)];simp[sub,hc]}
 {intro c' hf;obtain ⟨c,hc,h0⟩:=xLf.mp hf;simp only[sub,hc,↓reduceDIte] at h0;exact (h7 c hc).choose_spec.2.2.1 c' h0}
 {intro c' hf;obtain ⟨c,hc,h0⟩:=xLf.mp hf;simp only[sub,hc,↓reduceDIte] at h0;exact (h7 c hc).choose_spec.2.2.2.1 c' h0}
def Qb {n:ℕ} (Fs:List ((Fin n->ℂ)->ℂ)) (π:(Fin n->ℂ)->(Fin n->ℂ)) (r:ℝ):Prop :=
 ∃ F₀∈Fs,∀ F∈Fs,Q9 (F₀∘π) (F∘π) r
lemma q0p {n:ℕ} {U S:Set (Fin n->ℝ)} {ρ:(Fin n->ℝ)->ℝ} :
  ∀ (Fs:List ((Fin n->ℂ)->ℂ)) (_hFs_ne:Fs≠[])
   (Es:List ((Fin n->ℂ)->ℂ)) {cs:List (Q4 n)},
   Q3 U S ρ cs →
   (∀ c∈cs,∀ F∈Fs,Q2 (F∘c.π) c.r) →
   (∀ c∈cs,∀ E∈Es,Q2 (E∘c.π) c.r) →
   ∃ cs':List (Q4 n),
    Q3 U S ρ cs' ∧
    (∀ c'∈cs',Qb Fs c'.π c'.r) ∧
    (∀ c'∈cs',∀ E∈Es,Q2 (E∘c'.π) c'.r):=by
 classical
 intro Fs
 induction Fs with
 | nil=>intro h;exact absurd rfl h
 | cons F₁ Fs ih =>
  intro _ Es cs hw hz hB
  cases Fs with
  | nil =>
   refine ⟨cs,hw,fun c hc => ?_,hB⟩;obtain ⟨h7,hj,h9,h4,hp⟩:=hz c hc F₁ (xLs ..);refine ⟨F₁,xLs ..,fun F hF => ?_⟩;simp only[List.mem_singleton] at hF;subst hF;exact ⟨h7,h7,hj,hj,h9,h9,h4,h4,hp,hp,fun _=>le_rfl⟩
  | cons F₂ rest =>
   obtain ⟨h8,h3,ho,hk⟩ :=
    ih (List.cons_ne_nil F₂ rest) (F₁ :: Es) hw
     (fun c hc F hF=>hz c hc F (xLc F₁ hF))
     (fun c hc E hE=>by
      rcases List.mem_cons.mp hE with hEq | hE'
      {rw[hEq];exact hz c hc F₁ (xLs ..)}
      {exact hB c hc E hE'})
   have hf:∀ c∈h8,∃ hb:List (Q4 n),
     (∀ c'∈hb,Q1 c'.π (ball 0 c'.r) U) ∧
     (∀ c'∈hb,∀ w∈q2 c'.r,q1 c'.π w∈S) ∧
     (∀ c'∈hb,Qb (F₁ :: F₂ :: rest) c'.π c'.r) ∧
     (∀ c'∈hb,∀ E∈Es,Q2 (E∘c'.π) c'.r) ∧
     (∀ g:(Fin n->ℝ)->ℂ,Measurable g->(∃ M:ℝ,∀ x,‖g x‖ ≤ M) -> ∫ y in q2 c.r,(((∏ i,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y)=(hb.map fun c' => ∫ w in q2 c'.r,
         (((∏ i,w i^c'.ν i)*c'.φ w:ℝ):ℂ)*g (q1 c'.π w)).sum):=by
    intro c hc;obtain ⟨ha,h6,h5⟩:=ho c hc
    have hi:Q2 (ha∘c.π) c.r:=by
     obtain ⟨hv,_,hA,_,hx,_,hm,_,hn,_,_⟩:=h5 ha h6;exact ⟨hv,hA,hx,hm,hn⟩
    have hh:Q2 (F₁∘c.π) c.r:=hk c hc F₁ (xLs ..);let Ls:List (((Fin n->ℂ)->ℂ) × ((Fin n->ℂ)->ℂ)):=(F₂ :: rest).map fun F=>(ha,F)
    obtain ⟨hb,h1,h2,hy,hu,hs,ht⟩ :=
     zz F₁ ha Es Ls c (h3.q19 c hc) (h3.q17 c hc)
      hh hi
      (fun E hE=>hk c hc E (xLc F₁ hE))
      (fun q hq=>by
       obtain ⟨F,hF,rfl⟩:=xLm.mp hq
       exact h5 F hF)
    refine ⟨hb,h1,h2,fun c' hD => ?_,hu,ht⟩
    rcases hy c' hD with h10 | h01
    {refine ⟨F₁,xLs ..,fun F hF => ?_⟩
     rcases List.mem_cons.mp hF with rfl | hF'
     {obtain ⟨h7,_,hj,_,h9,_,h4,_,he,_,_⟩:=h10;exact ⟨h7,h7,hj,hj,h9,h9,h4,h4,he,he,fun _=>le_rfl⟩}
     {exact h10.trans c'.hr (hs c' hD (ha,F) (xLm.mpr ⟨F,hF',rfl⟩))}}
    {refine ⟨ha,xLc F₁ h6,fun F hF => ?_⟩
     rcases List.mem_cons.mp hF with rfl | hF'
     {exact h01}
     {exact hs c' hD (ha,F) (xLm.mpr ⟨F,hF',rfl⟩)}}
   let sub:Q4 n->List (Q4 n):=fun c=>if hc:c∈h8 then (hf c hc).choose else []
   refine ⟨h8.flatMap sub,⟨h3.q1m,h3.q1q,h3.q1p,?_,?_,?_⟩,?_,?_⟩
   {intro c' hD;obtain ⟨c,hc,h0⟩:=xLf.mp hD;simp only[sub,hc,↓reduceDIte] at h0;exact (hf c hc).choose_spec.1 c' h0}
   {intro c' hD;obtain ⟨c,hc,h0⟩:=xLf.mp hD;simp only[sub,hc,↓reduceDIte] at h0;exact (hf c hc).choose_spec.2.1 c' h0}
   {intro g hg hC;rw[h3.q1d g hg hC]
    suffices ∀ l:List (Q4 n),(∀ c∈l,c∈h8) →
      (l.map fun c => ∫ y in q2 c.r,(((∏ i,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y)).sum =
      ((l.flatMap sub).map fun c' => ∫ w in q2 c'.r,(((∏ i,w i^c'.ν i)*c'.φ w:ℝ):ℂ)*g (q1 c'.π w)).sum from
     this h8 (fun _ h=>h)
    intro l
    induction l with
    | nil=>intro _;simp
    | cons c l ihl =>
     intro hl;have hc:=hl c (xLs ..);simp only[xLq,xLu,xLx,xLa,xLp];rw[(hf c hc).choose_spec.2.2.2.2 g hg hC,ihl fun d hd=>hl d (xLc c hd)];simp[sub,hc]}
   {intro c' hD;obtain ⟨c,hc,h0⟩:=xLf.mp hD;simp only[sub,hc,↓reduceDIte] at h0;exact (hf c hc).choose_spec.2.2.1 c' h0}
   {intro c' hD;obtain ⟨c,hc,h0⟩:=xLf.mp hD;simp only[sub,hc,↓reduceDIte] at h0;exact (hf c hc).choose_spec.2.2.2.1 c' h0}
end N6
open scoped Topology BigOperators Classical
open Set Filter Metric MeasureTheory Complex
open N0 N2 N4
namespace N7
lemma qw {f:ℂ->ℂ} {a:ℂ} {k:ℕ}
  (hf:XAa ℂ f a) (hk:(k:ℕ∞) < analyticOrderAt f a) :
  iteratedDeriv k f a=0:=by
 have ha:((k+1:ℕ):ℕ∞) ≤ analyticOrderAt f a:=by
  cases hord:analyticOrderAt f a with
  | top=>simp
  | coe m =>
   rw[hord] at hk;have h9:k < m:=Nat.cast_lt.mp hk
   exact_mod_cast (show k+1 ≤ m by omega)
 have h5:∃ g:ℂ->ℂ,XAa ℂ g a/\∀ᶠ z in 𝓝 a,f z=(z-a)^(k+1)*g z:=by
  cases hord:analyticOrderAt f a with
  | top =>
   refine ⟨fun _=>0,xAc,?_⟩
   filter_upwards [analyticOrderAt_eq_top.mp hord] with z hz
   simp[hz]
  | coe m =>
   obtain ⟨g,h0,_,h3⟩:=hf.analyticOrderAt_eq_natCast.mp hord;rw[hord] at ha;have h9:k+1 ≤ m:=Nat.cast_le.mp ha;refine ⟨fun z=>(z-a)^(m-(k+1))*g z,((xAi.sub xAc).pow _).mul h0,?_⟩
   filter_upwards [h3] with z hz
   rw[hz,smul_eq_mul,← mul_assoc,← pow_add,Nat.add_sub_of_le h9]
 obtain ⟨g,h0,h4⟩:=h5
 have h6:∀ (j m:ℕ) (h:ℂ->ℂ),j < m->XAa ℂ h a →
   iteratedDeriv j (fun z=>(z-a)^m*h z) a=0:=by
  intro j
  induction j with
  | zero =>
   intro m h hm _;simp[zero_pow (by omega:m≠0)]
  | succ j ih =>
   intro m h hc hh
   have hb:1 ≤ m:=by omega
   have h2:deriv (fun z=>(z-a)^m*h z) =ᶠ[𝓝 a]
     fun z=>(z-a)^(m-1)*((m:ℂ)*h z+(z-a)*deriv h z):=by
    filter_upwards [hh.eventually_analyticAt] with z hz
    have h1:HasDerivAt (fun w:ℂ=>(w-a)^m) ((m:ℂ)*(z-a)^(m-1)) z:=by
     simpa using ((hasDerivAt_id z).sub_const a).fun_pow m
    have h7:=h1.fun_mul hz.differentiableAt.hasDerivAt;rw[h7.deriv]
    have h8:(z-a)^m=(z-a)^(m-1)*(z-a):=by
     rw[← pow_succ,Nat.sub_add_cancel hb]
    rw[h8];ring
   rw[iteratedDeriv_succ',h2.iteratedDeriv_eq]
   have he:XAa ℂ (fun z=>(m:ℂ)*h z+(z-a)*deriv h z) a :=
    (xAc.mul hh).add ((xAi.sub xAc).mul hh.deriv)
   exact ih (m-1) _ (by omega) he
 have hd:f =ᶠ[𝓝 a] fun z=>(z-a)^(k+1)*g z:=h4
 rw[hd.iteratedDeriv_eq];exact h6 k (k+1) g (Nat.lt_succ_self k) h0
lemma qV {k m:ℕ} (h:m < k) (a:ℂ) :
  iteratedDeriv k (fun w:ℂ=>w^m) a=0:=by
 induction k generalizing m with
 | zero=>omega
 | succ k ih =>
  cases m with
  | zero =>
   have:deriv (fun _:ℂ=>(1:ℂ))=fun _=>0:=by ext z;simp
   rw[iteratedDeriv_succ'];simp[this]
  | succ m =>
   have h0:deriv (fun w:ℂ=>w^(m+1))=fun w=>((m+1:ℂ))*w^m:=by
    ext w
    have h1:HasDerivAt (fun z:ℂ=>z^(m+1)) (((m+1:ℂ))*w^m) w:=by
     simpa using (hasDerivAt_id w).fun_pow (m+1)
    exact h1.deriv
   rw[iteratedDeriv_succ',h0,iteratedDeriv_const_mul_field,ih (by omega),mul_zero]
lemma q0z (k:ℕ) (a:ℂ) :
  iteratedDeriv k (fun w:ℂ=>w^k) a=(Nat.factorial k:ℂ):=by
 induction k with
 | zero=>simp
 | succ k ih =>
  have h0:deriv (fun w:ℂ=>w^(k+1))=fun w=>((k+1:ℂ))*w^k:=by
   ext w
   have h1:HasDerivAt (fun z:ℂ=>z^(k+1)) (((k+1:ℂ))*w^k) w:=by
    simpa using (hasDerivAt_id w).fun_pow (k+1)
   exact h1.deriv
  rw[iteratedDeriv_succ',h0,iteratedDeriv_const_mul_field,ih,Nat.factorial_succ];push_cast;ring
lemma q0j (k:ℕ) (a:ℂ) :
  iteratedDeriv k (fun w:ℂ=>w^(k+1)) a=(Nat.factorial (k+1):ℂ)*a:=by
 induction k with
 | zero=>simp
 | succ k ih =>
  have h0:deriv (fun w:ℂ=>w^(k+2))=fun w=>((k+2:ℂ))*w^(k+1):=by
   ext w
   have h1:HasDerivAt (fun z:ℂ=>z^(k+2)) (((k+2:ℂ))*w^(k+1)) w:=by
    simpa using (hasDerivAt_id w).fun_pow (k+2)
   exact h1.deriv
  rw[iteratedDeriv_succ',h0,iteratedDeriv_const_mul_field,ih]
  have h2:(Nat.factorial (k+2):ℂ)=((k+2:ℂ))*(Nat.factorial (k+1):ℂ):=by
   rw[Nat.factorial_succ];push_cast;ring
  rw[h2];ring
lemma zC {k m:ℕ} (h:k≠m) :
  iteratedDeriv k (fun w:ℂ=>w^m) 0=0:=by
 rcases lt_or_gt_of_ne h with hlt | hgt
 ·
  have h0:XAa ℂ (fun w:ℂ=>w^m) 0:=xAi.pow m
  have h1:analyticOrderAt (fun w:ℂ=>w^m) 0=m:=by
   rw[h0.analyticOrderAt_eq_natCast];exact ⟨fun _=>1,xAc,one_ne_zero,Filter.Eventually.of_forall fun z=>by simp⟩
  exact qw h0 (by rw[h1];exact_mod_cast hlt)
 {exact qV hgt 0}
lemma zk {ι:Type*} (s:Finset ι) {f:ι->ℂ->ℂ} (k:ℕ) (a:ℂ)
  (hf:∀ i∈s,XAa ℂ (f i) a) :
  iteratedDeriv k (fun w => ∑ i∈s,f i w) a = ∑ i∈s,iteratedDeriv k (f i) a:=by
 classical
 induction s using Finset.induction_on with
 | empty=>simp
 | @insert x s hx ih =>
  have h1:=hf x (Finset.mem_insert_self x s)
  have h2:XAa ℂ (fun w => ∑ i∈s,f i w) a :=
   xAs s fun i hi=>hf i (xMi hi)
  have h3:(fun w => ∑ i∈insert x s,f i w)=fun w=>f x w + ∑ i∈s,f i w:=by
   ext w;exact Finset.sum_insert hx
  rw[h3,Finset.sum_insert hx]
  have h0:=iteratedDeriv_add (f:=f x) (g:=fun w => ∑ i∈s,f i w) (x:=a) (n:=k)
   ((h1.contDiffAt).of_le le_top) ((h2.contDiffAt).of_le le_top)
  rw[← ih fun i hi=>hf i (xMi hi)];exact h0
lemma z6 {d:ℕ} (hd:2 ≤ d)
  {J:Finset ℕ} (hJ:∀ j∈J,2 ≤ j/\j ≤ d) (c:ℕ->ℂ) {a:ℂ} (ha:a≠0) :
  analyticOrderAt (fun w:ℂ=>w^d + ∑ j∈J,c j*w^(d-j)) a < d:=by
 let P:ℂ->ℂ:=fun w=>w^d + ∑ j∈J,c j*w^(d-j)
 have h5:XAa ℂ P a :=
  (xAi.pow d).add (xAs J fun j _=>xAc.mul (xAi.pow (d-j)))
 by_contra hge;push Not at hge
 have h9:((d-1:ℕ):ℕ∞) < analyticOrderAt P a :=
  lt_of_lt_of_le (by exact_mod_cast (show d-1 < d by omega)) hge
 have h4:=qw h5 h9
 have h0:XAa ℂ (fun w:ℂ => ∑ j∈J,c j*w^(d-j)) a :=
  xAs J fun j _=>xAc.mul (xAi.pow (d-j))
 have h6:iteratedDeriv (d-1) P a=(Nat.factorial d:ℂ)*a:=by
  have h8:=iteratedDeriv_add (f:=fun w:ℂ=>w^d)
   (g:=fun w:ℂ => ∑ j∈J,c j*w^(d-j)) (x:=a) (n:=d-1)
   (((xAi.pow d).contDiffAt).of_le le_top) ((h0.contDiffAt).of_le le_top)
  change iteratedDeriv (d-1) ((fun w:ℂ=>w^d)+fun w:ℂ => ∑ j∈J,c j*w^(d-j)) a=_;rw[h8,zk (f:=fun j w=>c j*w^(d-j)) J (d-1) a fun j _=>xAc.mul (xAi.pow (d-j))]
  have h1:iteratedDeriv (d-1) (fun w:ℂ=>w^d) a=(Nat.factorial d:ℂ)*a:=by
   have h7:=q0j (d-1) a;rwa[Nat.sub_add_cancel (by omega)] at h7
  have h2 : ∑ j∈J,iteratedDeriv (d-1) (fun w:ℂ=>c j*w^(d-j)) a=0:=by
   refine xSz fun j hj => ?_
   rw[iteratedDeriv_const_mul_field,qV (by have:=hJ j hj;omega) a,mul_zero]
  rw[h1,h2,add_zero]
 rw[h6] at h4;have h3:(Nat.factorial d:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d);exact mul_ne_zero h3 ha h4
lemma zJ {d:ℕ} (_hd:2 ≤ d)
  {J:Finset ℕ} (hJ:∀ j∈J,2 ≤ j/\j ≤ d) (c:ℕ->ℂ)
  {h0:ℕ} (h4:h0∈J) (h8:c h0≠0) :
  analyticOrderAt (fun w:ℂ=>w*(w^d + ∑ j∈J,c j*w^(d-j))) 0 < d:=by
 let Q:ℂ->ℂ:=fun w=>w*(w^d + ∑ j∈J,c j*w^(d-j))
 have h6:Q=fun w=>w^(d+1) + ∑ j∈J,c j*w^(d+1-j):=by
  ext w;dsimp[Q];rw[mul_add,Finset.mul_sum,← pow_succ'];congr 1;refine xSc rfl fun j hj => ?_
  have hh:j ≤ d:=(hJ j hj).2
  have hc:d+1-j=(d-j)+1:=by omega
  rw[hc,pow_succ'];ring
 have h7:XAa ℂ Q 0:=by
  rw[h6];exact (xAi.pow (d+1)).add (xAs J fun j _=>xAc.mul (xAi.pow (d+1-j)))
 by_contra hge;push Not at hge
 have hb:d+1-h0 < d:=by have:=hJ h0 h4;omega
 have hg:((d+1-h0:ℕ):ℕ∞) < analyticOrderAt Q 0 :=
  lt_of_lt_of_le (by exact_mod_cast hb) hge
 have h3:=qw h7 hg;rw[h6] at h3
 have h5:XAa ℂ (fun w:ℂ => ∑ j∈J,c j*w^(d+1-j)) 0 :=
  xAs J fun j _=>xAc.mul (xAi.pow (d+1-j))
 have hd:=iteratedDeriv_add (f:=fun w:ℂ=>w^(d+1))
  (g:=fun w:ℂ => ∑ j∈J,c j*w^(d+1-j)) (x:=0) (n:=d+1-h0)
  (((xAi.pow (d+1)).contDiffAt).of_le le_top) ((h5.contDiffAt).of_le le_top)
 change iteratedDeriv (d+1-h0) ((fun w:ℂ=>w^(d+1))+fun w:ℂ => ∑ j∈J,c j*w^(d+1-j)) 0=0 at h3;rw[hd,zk (f:=fun j w=>c j*w^(d+1-j)) J (d+1-h0) 0 fun j _=>xAc.mul (xAi.pow (d+1-j))] at h3
 have h1:iteratedDeriv (d+1-h0) (fun w:ℂ=>w^(d+1)) 0=0 :=
  zC (by have:=hJ h0 h4;omega)
 have h2 : ∑ j∈J,iteratedDeriv (d+1-h0) (fun w:ℂ=>c j*w^(d+1-j)) 0 =
   c h0*(Nat.factorial (d+1-h0):ℂ):=by
  rw[← xAe J _ h4]
  have h9:iteratedDeriv (d+1-h0) (fun w:ℂ=>c h0*w^(d+1-h0)) 0 =
    c h0*(Nat.factorial (d+1-h0):ℂ):=by
   rw[iteratedDeriv_const_mul_field,q0z]
  have ha : ∑ j∈J.erase h0,iteratedDeriv (d+1-h0) (fun w:ℂ=>c j*w^(d+1-j)) 0=0:=by
   refine xSz fun j hj => ?_
   have hi:j≠h0:=xNe hj;have hf:=(hJ j (Finset.mem_of_mem_erase hj)).2;have he:=(hJ h0 h4).2;rw[iteratedDeriv_const_mul_field,zC (by omega),mul_zero]
  rw[h9,ha,add_zero]
 rw[h1,zero_add,h2] at h3;exact mul_ne_zero h8 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) h3
lemma q0R {d:ℕ} (b:ℕ->ℂ) (a w:ℂ) :
  (∑ m∈xRg (d+1),b m*w^m) =
   ∑ k∈xRg (d+1),
    (iteratedDeriv k (fun z:ℂ => ∑ m∈xRg (d+1),b m*z^m) a /
     (Nat.factorial k:ℂ))*(w-a)^k:=by
 have h0:∀ (k m:ℕ),iteratedDeriv k (fun z:ℂ=>z^m) a =
   if k ≤ m then ((Nat.descFactorial m k:ℕ):ℂ)*a^(m-k) else 0:=by
  intro k
  induction k with
  | zero=>intro m;simp
  | succ k ih =>
   intro m
   cases m with
   | zero =>
    rw[if_neg (by omega)];exact qV (Nat.succ_pos k) a
   | succ m =>
    have h7:deriv (fun z:ℂ=>z^(m+1))=fun z=>((m+1:ℂ))*z^m:=by
     ext z
     have h1:HasDerivAt (fun u:ℂ=>u^(m+1)) (((m+1:ℂ))*z^m) z:=by
      simpa using (hasDerivAt_id z).fun_pow (m+1)
     exact h1.deriv
    rw[iteratedDeriv_succ',h7,iteratedDeriv_const_mul_field,ih m]
    split_ifs with h1 h2
    {have h4:Nat.descFactorial (m+1) (k+1)=(m+1)*Nat.descFactorial m k :=
      Nat.succ_descFactorial_succ m k
     rw[h4,Nat.succ_sub_succ];push_cast;ring}
    {omega}
    {omega}
    {simp}
 have h8:∀ m ≤ d,w^m =
   ∑ k∈xRg (d+1),
    (iteratedDeriv k (fun z:ℂ=>z^m) a/(Nat.factorial k:ℂ))*(w-a)^k:=by
  intro m hb
  have h3 : ∑ k∈xRg (d+1),
    (iteratedDeriv k (fun z:ℂ=>z^m) a/(Nat.factorial k:ℂ))*(w-a)^k =
    ∑ k∈xRg (m+1),((Nat.choose m k:ℂ)*a^(m-k))*(w-a)^k:=by
   rw[← xSb (Finset.range_mono (Nat.succ_le_succ hb))]
   {refine xSc rfl fun k hk => ?_
    have hd:k ≤ m:=Nat.lt_succ_iff.mp (xMr.mp hk);rw[h0 k m,if_pos hd]
    have ha:(Nat.descFactorial m k:ℂ)=(Nat.choose m k:ℂ)*(Nat.factorial k:ℂ):=by
     exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose m k |>.trans (mul_comm _ _)
    rw[ha];have hc:(Nat.factorial k:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k);field_simp[hc]}
   {intro k _ hk
    have h6:¬ k ≤ m:=by rw[xMr] at hk;omega
    rw[h0 k m,if_neg h6,zero_div,zero_mul]}
  rw[h3];have h5:=add_pow (w-a) a m;rw[sub_add_cancel] at h5;rw[h5]
  refine xSc rfl fun k _=>by ring
 have h9:∀ k∈xRg (d+1),
   iteratedDeriv k (fun z:ℂ => ∑ m∈xRg (d+1),b m*z^m) a =
    ∑ m∈xRg (d+1),b m*iteratedDeriv k (fun z:ℂ=>z^m) a:=by
  intro k _;rw[zk (f:=fun m z=>b m*z^m) (xRg (d+1)) k a fun m _=>xAc.mul (xAi.pow m)];refine xSc rfl fun m _=>iteratedDeriv_const_mul_field _ _
 calc ∑ m∈xRg (d+1),b m*w^m
     = ∑ m∈xRg (d+1),b m *
         ∑ k∈xRg (d+1),
           (iteratedDeriv k (fun z:ℂ=>z^m) a/(Nat.factorial k:ℂ))*(w-a)^k :=
       xSc rfl fun m hm=>by rw[h8 m (Nat.lt_succ_iff.mp (xMr.mp hm))]
   _ = ∑ m∈xRg (d+1),∑ k∈xRg (d+1),
         b m*((iteratedDeriv k (fun z:ℂ=>z^m) a/(Nat.factorial k:ℂ))*(w-a)^k) :=
       xSc rfl fun m _=>Finset.mul_sum _ _ _
   _ = ∑ k∈xRg (d+1),∑ m∈xRg (d+1),
         b m*((iteratedDeriv k (fun z:ℂ=>z^m) a/(Nat.factorial k:ℂ))*(w-a)^k) :=
       Finset.sum_comm
   _ = ∑ k∈xRg (d+1),
         (iteratedDeriv k (fun z:ℂ => ∑ m∈xRg (d+1),b m*z^m) a /
           (Nat.factorial k:ℂ))*(w-a)^k:=by
       refine xSc rfl fun k hk => ?_
       rw[h9 k hk,Finset.sum_div,Finset.sum_mul]
       refine xSc rfl fun m _=>by ring
lemma zN {d:ℕ} (hd:2 ≤ d)
  {J:Finset ℕ} (hJ:∀ j∈J,2 ≤ j/\j ≤ d) (c:ℕ->ℂ) {a:ℂ} (ha:a≠0) :
  analyticOrderAt (fun w:ℂ=>1 + ∑ j∈J,c j*w^j) a < d:=by
 let b:ℕ->ℂ:=fun m=>if m=0 then 1 else if m∈J then c m else 0
 have h4:(fun w:ℂ=>1 + ∑ j∈J,c j*w^j)=fun w => ∑ m∈xRg (d+1),b m*w^m:=by
  ext w;rw[Finset.sum_range_succ'];simp only[b,↓reduceIte,pow_zero,mul_one,add_comm];congr 1;have he:J⊆xRg (d+1):=fun j hj=>xMr.mpr (by have:=hJ j hj;omega)
  have h1 : ∑ m∈xRg d,(if m+1=0 then 1 else if m+1∈J then c (m+1) else 0)*w^(m+1) =
    ∑ m∈xRg (d+1),(if m∈J then c m else 0)*w^m:=by
   rw[Finset.sum_range_succ']
   have hb:0 ∉ J:=fun h=>by have:=(hJ 0 h).1;omega
   simp[hb]
  rw[h1];rw[← xSb he]
  {refine xSc rfl fun j hj=>by simp[hj]}
  {intro m _ hm;simp[hm]}
 rw[h4];let P:ℂ->ℂ:=fun w => ∑ m∈xRg (d+1),b m*w^m
 have h6:XAa ℂ P a:=xAs _ fun m _ =>
  xAc.mul (xAi.pow m)
 by_contra hge;push Not at hge
 have h2:∀ k < d,iteratedDeriv k P a=0:=fun k hk =>
  qw h6
   (lt_of_lt_of_le (by exact_mod_cast hk) hge)
 set C:ℂ:=iteratedDeriv d P a/(Nat.factorial d:ℂ)
 have h3:∀ w:ℂ,P w=C*(w-a)^d:=by
  intro w;dsimp only[P];rw[q0R b a w,Finset.sum_range_succ]
  have h0 : ∑ k∈xRg d,(iteratedDeriv k P a/(Nat.factorial k:ℂ))*(w-a)^k=0 :=
   xSz fun k hk=>by rw[h2 k (xMr.mp hk),zero_div,zero_mul]
  rw[h0,zero_add]
 have hc:P 0=1:=by
  have:=congrFun h4.symm 0;dsimp only[P];rw[this]
  have h8 : ∑ j∈J,c j*(0:ℂ)^j=0 :=
   xSz fun j hj=>by rw[zero_pow (by have:=(hJ j hj).1;omega),mul_zero]
  rw[h8,add_zero]
 have h5:deriv P 0=0:=by
  have hg:deriv P 0=deriv (fun w:ℂ=>1 + ∑ j∈J,c j*w^j) 0:=by
   congr 1;exact h4.symm
  rw[hg]
  have h1:HasDerivAt (fun w:ℂ=>1 + ∑ j∈J,c j*w^j) 0 0:=by
   have hs:HasDerivAt (fun w:ℂ => ∑ j∈J,c j*w^j) (∑ j∈J,(0:ℂ)) 0:=by
    refine HasDerivAt.fun_sum fun j hj => ?_
    have hl:=(hJ j hj).1;have hf:=((hasDerivAt_id (0:ℂ)).fun_pow j).const_mul (c j);have hh:(0:ℂ)^(j-1)=0:=zero_pow (by omega);simpa[hh] using hf
   simpa using (hasDerivAt_const (0:ℂ) (1:ℂ)).fun_add hs
  exact h1.deriv
 have ho:=h3 0;rw[hc,zero_sub] at ho
 have hn:deriv P 0=C*((d:ℂ)*(-a)^(d-1)):=by
  have hi:P=fun w=>C*(w-a)^d:=funext h3
  rw[hi]
  have h1:HasDerivAt (fun w:ℂ=>C*(w-a)^d) (C*((d:ℂ)*(0-a)^(d-1))) 0:=by
   simpa using (((hasDerivAt_id (0:ℂ)).sub_const a).fun_pow d).const_mul C
  rw[h1.deriv,zero_sub]
 rw[h5] at hn
 have h9:C≠0:=by intro h0;rw[h0,zero_mul] at ho;exact one_ne_zero ho
 have hd_ne:(d:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega);have h7:(-a)^(d-1)≠0:=pow_ne_zero _ (neg_ne_zero.mpr ha);exact mul_ne_zero h9 (mul_ne_zero hd_ne h7) hn.symm
lemma q0Q {n d:ℕ} (hd:1 ≤ d) {r:ℝ} (hr:0 < r)
  {a:Fin d->(Fin n->ℂ)->ℂ}
  (hB:∀ k:Fin d,Q0 (a k) (ball 0 r))
  (hc:∀ k:Fin d,a k 0=0) :
  let shift:(Fin n->ℂ)->ℂ:=fun w=>a ⟨0,hd⟩ w/(d:ℂ)
  let h4:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun z=>xCn (z 0-shift (z∘xSu)) (z∘xSu)
  let h0:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun z=>xCn (z 0+shift (z∘xSu)) (z∘xSu)
  ∃ (r':ℝ) (_:0 < r') (_:r' ≤ r) (hq:Set (Fin (n+1)->ℝ))
   (b:ℕ->(Fin n->ℂ)->ℂ),
   IsOpen hq/\(0:Fin (n+1)->ℝ)∈hq/\hq⊆ball 0 r ∧
   Q1 h4 (ball 0 r') hq ∧
   Q1 h0 hq (ball 0 r') ∧
   (∀ z,h0 (h4 z)=z)/\(∀ z,h4 (h0 z)=z) ∧
   (∀ j∈Finset.Icc 2 d,Q0 (b j) (ball 0 r')/\b j 0=0) ∧
   (∀ (w:Fin n->ℂ) (u:ℂ),
    let y:=u-shift w
    y^d + ∑ k:Fin d,a k w*y^(d-1-k.1) =
     u^d + ∑ j∈Finset.Icc 2 d,b j w*u^(d-j)):=by
 intro shift h4 h0;have hd_ne:(d:ℂ)≠0:=Nat.cast_ne_zero.mpr (by omega)
 have h3:Q0 shift (ball 0 r) :=
  (hB ⟨0,hd⟩).div (Q0.q15 (d:ℝ) _) fun _ _=>by exact_mod_cast hd_ne
 have h6:shift 0=0:=by simp[shift,hc ⟨0,hd⟩]
 have hu:ContinuousAt (fun w:Fin n->ℝ=>(shift (q0 w)).re) 0 :=
  continuous_re.continuousAt.comp
   (h3.q1a.continuousAt (xOb.mem_nhds (xBs hr)))
 obtain ⟨hA,hF,hb⟩:=Metric.continuousAt_iff.mp hu (r/4) (by linarith);set r':ℝ:=min (r/2) hA;have jc:0 < r':=lt_min (half_pos hr) hF;have hf:r' ≤ r/2:=xMl _ _;have h8:r' ≤ r:=hf.trans (by linarith)
 have h9:∀ w∈ball (0:Fin n->ℝ) r',|(shift (q0 w)).re| < r/4:=by
  intro w hw;have ho:dist w 0 < hA:=lt_of_lt_of_le (xMb.mp hw) (xMr0 _ _);have hG:=hb ho
  have hy:(shift (q0 (0:Fin n->ℝ))).re=0:=by
   have:q0 (0:Fin n->ℝ)=0:=by ext i;simp[q0]
   rw[this,h6,Complex.zero_re]
  simpa[Real.dist_eq,hy] using hG
 have he:∀ z:Fin (n+1)->ℂ,h0 (h4 z)=z:=by
  intro z;ext i;refine xCs ?_ ?_ i
  {have hl:(h4 z)∘xSu=z∘xSu:=by ext j;simp[h4]
   simp[h0,h4,hl]}
  {intro j;simp[h0,h4]}
 have hn:∀ z:Fin (n+1)->ℂ,h4 (h0 z)=z:=by
  intro z;ext i;refine xCs ?_ ?_ i
  {have hl:(h0 z)∘xSu=z∘xSu:=by ext j;simp[h0]
   simp[h0,h4,hl]}
  {intro j;simp[h0,h4]}
 have ha:∀ ρ > 0,ρ ≤ r →
   Q1 (fun z:Fin (n+1)->ℂ=>z∘xSu) (ball 0 ρ) (ball 0 r):=by
  intro ρ j8 hP;refine Q1.pi (fun j=>Q0.q16 j.succ _) fun x hx => ?_
  rw[mB0 j8] at hx;rw[mB0 hr];intro j;exact lt_of_lt_of_le (by simpa[q0] using hx j.succ) hP
 have h7:Q1 h0 (ball 0 r) univ:=by
  refine Q1.pi (fun i => ?_) (fun _ _=>trivial);refine xCs ?_ ?_ i
  {simp only[xCz];exact (Q0.q16 0 _).add (h3.comp (ha r hr le_rfl))}
  {intro j;simp only[xCk];exact Q0.q16 j.succ _}
 let hq:Set (Fin (n+1)->ℝ):={x∈ball 0 r | q1 h0 x∈ball 0 r'}
 have hi:IsOpen hq:=by
  rw[isOpen_iff_mem_nhds];intro x ⟨hxr,hxΨ⟩
  exact Filter.inter_mem (xOb.mem_nhds hxr)
   ((h7.q18.continuousAt (xOb.mem_nhds hxr)).preimage_mem_nhds (xOb.mem_nhds hxΨ))
 have hN:(0:Fin (n+1)->ℝ)∈hq:=by
  refine ⟨xBs hr,?_⟩
  have hS:q1 h0 0=0:=by
   ext i
   have hy:q0 (0:Fin (n+1)->ℝ)=0:=by ext j;simp[q0]
   have hE:(0:Fin (n+1)->ℂ)∘xSu=0:=rfl;refine xCs ?_ ?_ i
   {simp[q1,h0,hy,hE,h6]}
   {intro j;simp[q1,h0,hy]}
  rw[hS];exact xBs jc
 have h5:Q1 h4 (ball 0 r') (ball 0 r):=by
  refine Q1.pi (fun i => ?_) (fun x hx => ?_)
  {refine xCs ?_ ?_ i
   {simp only[xCz];exact (Q0.q16 0 _).sub (h3.comp (ha r' jc h8))}
   {intro j;simp only[xCk];exact Q0.q16 j.succ _}}
  {rw[mB0 jc] at hx;rw[mB0 hr];intro i;refine xCs ?_ ?_ i
   {have ja : |x 0| < r':=by simpa using hx 0
    have hv:x∘xSu∈ball (0:Fin n->ℝ) r':=by
     rw[mB0 jc];intro j;exact hx j.succ
    have hs:=h9 (x∘xSu) hv
    have hg:q0 x∘xSu=q0 (x∘xSu):=by ext j;simp[q0]
    simp only[xCz,q0,hg,Complex.sub_re,ofReal_re,xRa];have j4:=abs_sub (x 0) (shift (q0 (x∘xSu))).re;linarith}
   {intro j;simp only[xCk,q0];exact lt_of_lt_of_le (hx j.succ) h8}}
 have hh:Q1 h4 (ball 0 r') hq:=by
  refine ⟨h5.1,h5.2.1,fun x hx=>⟨h5.2.2 x hx,?_⟩⟩
  have ht:q1 h0 (q1 h4 x)=x:=by
   rw[← qp h5 hx];ext i;simp[q1,he,q0]
  rwa[ht]
 have jb:Q1 h0 hq (ball 0 r') :=
  ⟨fun x hx=>h7.1 x hx.1,fun x hx=>h7.2.1 x hx.1,fun x hx=>hx.2⟩
 let A:ℕ->(Fin n->ℂ)->ℂ:=fun m w =>
  if hm:m < d then a ⟨d-1-m,by omega⟩ w else if m=d then 1 else 0
 let B:ℕ->(Fin n->ℂ)->ℂ:=fun r w =>
  ∑ m∈Finset.Icc r d,A m w*(Nat.choose m r:ℂ)*(-shift w)^(m-r)
 let b:ℕ->(Fin n->ℂ)->ℂ:=fun j w=>B (d-j) w
 have hH:∀ m ≤ d,Q0 (A m) (ball 0 r'):=by
  intro m hm;dsimp[A]
  split_ifs with h1 h2
  {exact (hB ⟨d-1-m,by omega⟩).mono (xBb h8)}
  {exact Q0.q15 1 _}
  {exact Q0.q15 0 _}
 have hp:∀ j∈Finset.Icc 2 d,Q0 (b j) (ball 0 r')/\b j 0=0:=by
  intro j hj;rw[xIc] at hj;refine ⟨?_,?_⟩
  {refine Q0.finsetSum (Finset.Icc (d-j) d) fun m hm => ?_
   rw[xIc] at hm
   exact ((hH m hm.2).mul (Q0.q15 (Nat.choose m (d-j):ℝ) _)).mul
    (((h3.mono (xBb h8)).neg).pow (m-(d-j)))}
  {refine xSz fun m hm => ?_
   rw[xIc] at hm
   by_cases hO:m < d
   {simp[A,hO,hc]}
   {have hW:m=d:=by omega
    subst hW
    have q17:m-(m-j)≠0:=by omega
    simp[h6,zero_pow q17]}}
 have hz:∀ (w:Fin n->ℂ) (u:ℂ),
   (u-shift w)^d + ∑ k:Fin d,a k w*(u-shift w)^(d-1-k.1) =
    u^d + ∑ j∈Finset.Icc 2 d,b j w*u^(d-j):=by
  intro w u
  have hL:(u-shift w)^d + ∑ k:Fin d,a k w*(u-shift w)^(d-1-k.1) =
    ∑ m∈xRg (d+1),A m w*(u-shift w)^m:=by
   rw[Finset.sum_range_succ,add_comm (∑ m∈xRg d,A m w*(u-shift w)^m)];congr 1
   {simp[A]}
   {have hT : ∑ k:Fin d,a k w*(u-shift w)^(d-1-k.1) =
      ∑ k∈xRg d,if hk:k < d then a ⟨k,hk⟩ w*(u-shift w)^(d-1-k) else 0:=by
     rw[← Fin.sum_univ_eq_sum_range]
     refine xSc rfl fun k _=>by simp[k.2]
    rw[hT,← Finset.sum_range_reflect (fun m=>A m w*(u-shift w)^m) d];refine xSc rfl fun k hk => ?_
    have hY:k < d:=xMr.mp hk
    have hG:d-1-k < d:=by omega
    have hR:d-1-(d-1-k)=k:=by omega
    simp only[A,hG,hY,↓reduceDIte];congr 2;exact Fin.ext hR.symm}
  have hQ : ∑ m∈xRg (d+1),A m w*(u-shift w)^m =
    ∑ r∈xRg (d+1),B r w*u^r:=by
   have h1:∀ m∈xRg (d+1),
     A m w*(u-shift w)^m =
      ∑ r∈xRg (d+1),
       (if r ≤ m then A m w*(Nat.choose m r:ℂ)*(-shift w)^(m-r)*u^r else 0):=by
    intro m hm;have hO:m ≤ d:=Nat.lt_succ_iff.mp (xMr.mp hm);rw[sub_eq_add_neg,add_pow u (-shift w) m,Finset.mul_sum];rw[← xSb (Finset.range_mono (Nat.succ_le_succ hO))]
    {refine xSc rfl fun r hr => ?_
     have hZ:r ≤ m:=Nat.lt_succ_iff.mp (xMr.mp hr);rw[if_pos hZ];ring}
    {intro r _ hr
     have hC:¬ r ≤ m:=by rw[xMr] at hr;omega
     exact if_neg hC}
   rw[xSc rfl h1,Finset.sum_comm];refine xSc rfl fun r hr => ?_
   rw[Finset.sum_mul]
   have hX:Finset.Icc r d⊆xRg (d+1):=fun m hm =>
    xMr.mpr (by rw[xIc] at hm;omega)
   rw[← xSb hX]
   {refine xSc rfl fun m hm => ?_
    rw[if_pos (xIc.mp hm).1]}
   {intro m hm hC
    have hG:¬ r ≤ m:=by
     rw[xMr] at hm;rw[xIc] at hC;omega
    exact if_neg hG}
  rw[hL,hQ]
  have j0:B d w=1:=by simp[B,A]
  have hV:B (d-1) w=0:=by
   have hU:Finset.Icc (d-1) d={d-1,d}:=by
    ext m;simp only[xIc,Finset.mem_insert,Finset.mem_singleton];omega
   rw[show B (d-1) w = ∑ m∈{d-1,d},A m w*(Nat.choose m (d-1):ℂ)*(-shift w)^(m-(d-1)) from by
    dsimp[B];rw[hU]]
   have j3:d-1≠d:=by omega
   rw[Finset.sum_pair j3]
   have hG:d-1 < d:=by omega
   have hK:d-1-(d-1)=0:=by omega
   have hJ:d-(d-1)=1:=by omega
   have j1:Nat.choose d (d-1)=d:=by
    have:=Nat.choose_symm (by omega:1 ≤ d);simpa[Nat.choose_one_right] using this
   have j6:A (d-1) w=a ⟨0,hd⟩ w:=by
    simp only[A,hG,↓reduceDIte];congr 1;exact Fin.ext (by omega)
   have j2:A d w=1:=by simp[A]
   rw[j6,j2,hK,hJ,Nat.choose_self,j1];simp only[Nat.cast_one,mul_one,pow_zero,one_mul,pow_one,shift];field_simp[hd_ne];ring
  rw[Finset.sum_range_succ,j0,one_mul,add_comm];congr 1
  have hD:xRg d=insert (d-1) (xRg (d-1)):=by
   ext m;simp only[xMr,Finset.mem_insert];omega
  rw[hD,Finset.sum_insert (by simp),hV,zero_mul,zero_add];refine Finset.sum_nbij (fun r=>d-r) ?_ ?_ ?_ ?_
  {intro r hr;rw[xMr] at hr;rw[xIc];omega}
  {intro j9 hM j7 hI j5;dsimp only at j5;simp only[Finset.mem_coe,xMr] at hM hI;omega}
  {intro j hj;simp only[Finset.mem_coe,xIc] at hj;exact ⟨d-j,Finset.mem_coe.mpr (xMr.mpr (by omega)),by dsimp only;omega⟩}
  {intro r hr;rw[xMr] at hr;dsimp only[b]
   have:d-(d-r)=r:=by omega
   rw[this]}
 exact ⟨r',jc,h8,hq,b,hi,hN,fun _ hx=>hx.1,hh,jb,he,hn,hp,hz⟩
lemma q0O {n:ℕ} {v:Fin (n+1)->ℝ} (hv:v≠0) {R:ℝ} (hR:0 < R) :
  ∃ (Φ Ψ:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ)) (r':ℝ) (_:0 < r')
   (h7:Set (Fin (n+1)->ℝ)),
   IsOpen h7/\(0:Fin (n+1)->ℝ)∈h7/\h7⊆ball 0 R ∧
   Q1 Φ (ball 0 r') h7 ∧
   Q1 Ψ h7 (ball 0 r') ∧
   (∀ z,Ψ (Φ z)=z)/\(∀ z,Φ (Ψ z)=z) ∧
   (∀ t:ℂ,Φ (xCn t 0)=t•q0 v):=by
 have hs:∃ h6:Fin (n+1),v h6≠0:=by
  by_contra hall;push Not at hall;exact hv (funext hall)
 obtain ⟨h6,hg⟩:=hs;let sw:Equiv.Perm (Fin (n+1)):=Equiv.swap 0 h6;let v':Fin (n+1)->ℝ:=v∘sw
 have hn:v' 0≠0:=by simpa[v',sw] using hg
 have h3:(v' 0:ℂ)≠0:=ofReal_ne_zero.mpr hn
 let h2:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun z i =>
  if i=0 then (v' 0:ℂ)*z 0 else z i+(v' i:ℂ)*z 0
 let h4:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun z i =>
  if i=0 then z 0/(v' 0:ℂ) else z i-((v' i/v' 0:ℝ):ℂ)*z 0
 let Φ:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun z i=>h2 z (sw i)
 let Ψ:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun z=>h4 (fun i=>z (sw i))
 have h9:∀ z,Ψ (Φ z)=z:=by
  intro z;ext i
  have ht:(fun j=>Φ z (sw j))=h2 z:=by ext j;simp[Φ,sw]
  dsimp only[Ψ];rw[ht];simp only[h4,h2]
  by_cases hi:i=0
  {subst hi;simp[mul_div_cancel_left₀ _ h3]}
  {simp only[hi,↓reduceIte];push_cast;field_simp[h3];ring}
 have hc:∀ z,Φ (Ψ z)=z:=by
  intro z;ext i;simp only[Φ,Ψ,h2,h4]
  by_cases h5:sw i=0
  {have hi:i=h6:=by
    have:=congrArg sw h5;simpa[sw] using this
   subst hi;simp[sw,mul_div_cancel₀ _ h3]}
  {simp only[h5,↓reduceIte];have hm:sw (sw i)=i:=Equiv.swap_apply_self 0 h6 i;rw[hm];push_cast;field_simp[h3];ring}
 have hh:∀ t:ℂ,Φ (xCn t 0)=t•q0 v:=by
  intro t;ext i;simp only[Φ,h2,Pi.smul_apply,smul_eq_mul,q0]
  by_cases h5:sw i=0
  {have hi:i=h6:=by have:=congrArg sw h5;simpa[sw] using this
   subst hi;simp[v',sw,mul_comm]}
  {simp only[h5,↓reduceIte,xCz];obtain ⟨j,hj⟩:=Fin.exists_succ_eq.mpr h5;rw[← hj];simp only[xCk,Pi.zero_apply,zero_add]
   have:v' (sw i)=v i:=by simp[v',sw]
   rw[hj,this,mul_comm]}
 set r':ℝ:=R/(‖v‖ + 2);have hw:0 < r':=div_pos hR (by positivity)
 have h0:Q1 Φ (ball 0 r') (ball 0 R):=by
  refine Q1.pi (fun i => ?_) (fun x hx => ?_)
  {simp only[h2]
   by_cases h5:sw i=0
   {simp only[h5,↓reduceIte];exact (Q0.q15 (v' 0) _).mul (Q0.q16 0 _)}
   {simp only[h5,↓reduceIte]
    exact (Q0.q16 (sw i) _).add
     ((Q0.q15 (v' (sw i)) _).mul (Q0.q16 0 _))}}
  {rw[mB0 hw] at hx;rw[mB0 hR];intro i
   have hp : |x 0| < r':=by simpa using hx 0
   have ha : |v' (sw i)| ≤ ‖v‖ := by
    have:v' (sw i)=v i:=by simp[v',sw]
    rw[this];exact norm_le_pi_norm v i
   simp only[h2,q0]
   by_cases h5:sw i=0
   {simp only[h5,↓reduceIte,Complex.mul_re,ofReal_re,ofReal_im,mul_zero,xS0,xRa,abs_mul]
    have hb : |v' 0| ≤ ‖v‖ := by simpa[h5] using ha
    calc |v' 0| * |x 0| ≤ ‖v‖ * r':=mul_le_mul hb hp.le (abs_nonneg _) (norm_nonneg _)
      _ < (‖v‖ + 2)*r':=by nlinarith
      _=R:=mul_div_cancel₀ R (by positivity)}
   {simp only[h5,↓reduceIte,Complex.add_re,Complex.mul_re,ofReal_re,ofReal_im,mul_zero,xS0,xRa]
    have hu : |x (sw i)| < r':=by simpa using hx (sw i)
    have hf:=abs_add_le (x (sw i)) (v' (sw i)*x 0);rw[abs_mul] at hf
    have hq : |v' (sw i)| * |x 0| ≤ ‖v‖ * r' :=
     mul_le_mul ha hp.le (abs_nonneg _) (norm_nonneg _)
    calc |x (sw i)+v' (sw i)*x 0| ≤ |x (sw i)| + |v' (sw i)| * |x 0| := hf
      _ < r'+‖v‖ * r':=by linarith
      _ < (‖v‖ + 2)*r':=by nlinarith
      _=R:=mul_div_cancel₀ R (by positivity)}}
 have h1:Q1 Ψ (ball 0 R) univ:=by
  refine Q1.pi (fun i => ?_) (fun _ _=>trivial);dsimp only[Ψ,h4]
  by_cases hi:i=0
  {simp only[hi,↓reduceIte]
   exact (Q0.q16 (sw 0) _).div (Q0.q15 (v' 0) _)
    (fun _ _=>h3)}
  {simp only[hi,↓reduceIte]
   exact (Q0.q16 (sw i) _).sub
    ((Q0.q15 (v' i/v' 0) _).mul (Q0.q16 (sw 0) _))}
 let h7:Set (Fin (n+1)->ℝ):={x∈ball 0 R | q1 Ψ x∈ball 0 r'}
 have h8:IsOpen h7:=by
  rw[isOpen_iff_mem_nhds];intro x ⟨hxR,hxΨ⟩
  exact Filter.inter_mem (xOb.mem_nhds hxR)
   ((h1.q18.continuousAt (xOb.mem_nhds hxR)).preimage_mem_nhds (xOb.mem_nhds hxΨ))
 have hk:(0:Fin (n+1)->ℝ)∈h7:=by
  refine ⟨xBs hR,?_⟩
  have ho:q1 Ψ 0=0:=by
   ext i;simp only[q1,Ψ,h4,q0];split_ifs <;> simp
  rw[ho];exact xBs hw
 have he:Q1 Φ (ball 0 r') h7:=by
  refine ⟨h0.1,h0.2.1,fun x hx=>⟨h0.2.2 x hx,?_⟩⟩
  have hl:q1 Ψ (q1 Φ x)=x:=by
   rw[← qp h0 hx];ext i;simp[q1,h9,q0]
  rwa[hl]
 have hd:Q1 Ψ h7 (ball 0 r') :=
  ⟨fun x hx=>h1.1 x hx.1,fun x hx=>h1.2.1 x hx.1,fun x hx=>hx.2⟩
 exact ⟨Φ,Ψ,r',hw,h7,h8,hk,fun _ hx=>hx.1,he,hd,h9,hc,hh⟩
def zg {n:ℕ} (i:Fin (n+1)) (z:Fin (n+1)->ℂ):Fin (n+1)->ℂ :=
 fun j=>z (Equiv.swap 0 i j)
end N7
open scoped Topology BigOperators Classical
open Set Filter Metric MeasureTheory Complex
open N0 N2 N3 N4 N5 N6 N7 N9
namespace N8
lemma q0y {n:ℕ} (z:Fin n->ℂ):q14 (0:Fin n->ℕ) z=1:=by
 simp[q14]
lemma q0X {n:ℕ} (α β:Fin n->ℕ) (z:Fin n->ℂ) :
  q14 (α+β) z=q14 α z*q14 β z:=by
 simp[q14,pow_add,xPm]
lemma q13 {n:ℕ} (α:Fin n->ℕ) (k:ℕ) (z:Fin n->ℂ) :
  q14 α z^k=q14 (k•α) z:=by
 unfold q14;rw[← Finset.prod_pow];refine xPc rfl fun i _ => ?_
 rw[← pow_mul,mul_comm];rfl
lemma zF {n:ℕ} {R:ℝ} (hR:0 < R) {F:(Fin n->ℂ)->ℂ}
  (hF:Q0 F (ball 0 R)) :
  ∃ ρ > 0,ρ ≤ R/\XAo ℂ F (ball (0:Fin n->ℂ) ρ):=by
 obtain ⟨δ,h2,_,h0⟩:=hF.exists_complex_ball xOb (xBs hR)
 have h1:q0 (0:Fin n->ℝ)=0:=by ext i;simp[q0]
 rw[h1] at h0;exact ⟨min δ R,lt_min h2 hR,xMr0 δ R,h0.mono (xBb (xMl δ R))⟩
lemma zD {n:ℕ} {F:(Fin n->ℂ)->ℂ} {p:Fin n->ℝ} {r:ℝ} (hr:0 < r)
  (hF:Q0 F (ball p r)) (h1:∀ᶠ x in 𝓝 p,F (q0 x)=0) :
  ∀ x∈ball p r,F (q0 x)=0:=by
 obtain ⟨ε,h2,h0⟩:=xEn.mp h1
 exact hF.q1e xOb (convex_ball p r).isPreconnected (lt_min h2 hr)
  (xBb (xMr0 ε r)) fun x hx =>
   h0 (lt_of_lt_of_le (xMb.mp hx) (xMl ε r))
lemma zb {n:ℕ} {F₁ F₂:(Fin n->ℂ)->ℂ} {p:Fin n->ℝ} {r:ℝ} (hr:0 < r)
  (h1:Q0 F₁ (ball p r)) (h2:Q0 F₂ (ball p r))
  (h5:¬ ∀ᶠ x in 𝓝 p,F₁ (q0 x)=0) (h3:¬ ∀ᶠ x in 𝓝 p,F₂ (q0 x)=0) :
  ¬ ∀ᶠ x in 𝓝 p,(F₁ (q0 x)*F₂ (q0 x))=0:=by
 intro h0;have h4:=zD hr (h1.mul h2) h0
 rcases Q0.q1l hr h1 h2 h4 with h10 | h20
 {exact h5 (Filter.eventually_of_mem (xOb.mem_nhds (xBs hr)) h10)}
 {exact h3 (Filter.eventually_of_mem (xOb.mem_nhds (xBs hr)) h20)}
lemma zA {n:ℕ} (p:Fin n->ℝ) {R:ℝ} (_hR:0 < R) :
  Q1 (fun z=>q0 p+z) (ball 0 R) (ball p R) ∧
  Q1 (fun z=>z-q0 p) (ball p R) (ball 0 R) ∧
  (∀ y∈ball 0 R,q1 (fun z=>z-q0 p) (q1 (fun z=>q0 p+z) y)=y) ∧
  (∀ x∈ball p R,q1 (fun z=>q0 p+z) (q1 (fun z=>z-q0 p) x)=x) ∧
  q1 (fun z=>z-q0 p) p=0:=by
 refine ⟨?_,?_,?_,?_,?_⟩
 {refine Q1.pi (fun i=>(Q0.q15 (p i) _).add (Q0.q16 i _)) fun x hx => ?_
  rw[xMb,xDn,xS0] at hx;rw[xMb,xDn]
  have h0:(fun i=>(q0 p i).re+(q0 x i).re)-p=x:=by ext i;simp[q0]
  simpa[h0] using hx}
 {refine Q1.pi (fun i=>(Q0.q16 i _).sub (Q0.q15 (p i) _)) fun x hx => ?_
  rw[xMb,xDn] at hx;rw[xMb,xDn,xS0]
  have h0:(fun i=>(q0 x i).re-(q0 p i).re)=x-p:=by ext i;simp[q0]
  simpa[h0] using hx}
 {intro y _;ext i;simp[q1,q0]}
 {intro x _;ext i;simp[q1,q0]}
 {ext i;simp[q1,q0]}
lemma zi {f:ℂ->ℂ} {a:ℂ} (hf:XAa ℂ f a) :
  analyticOrderAt (fun t:ℂ=>f (a+t)) 0=analyticOrderAt f a:=by
 have h3:XAa ℂ (fun t:ℂ=>a+t) 0:=xAc.add xAi
 have h6:XAa ℂ f ((fun t:ℂ=>a+t) 0):=by simpa using hf
 have h2:XAa ℂ (fun t:ℂ=>f (a+t)) 0:=h6.comp h3
 have h0:Tendsto (fun t:ℂ=>a+t) (𝓝 0) (𝓝 a):=by
  simpa using (tendsto_const_nhds (x:=a)).add (tendsto_id (x := 𝓝 (0:ℂ)))
 cases hord:analyticOrderAt f a with
 | top =>
  rw[analyticOrderAt_eq_top] at hord ⊢;exact h0.eventually hord
 | coe m =>
  obtain ⟨g,h1,h4,h5⟩:=hf.analyticOrderAt_eq_natCast.mp hord;rw[h2.analyticOrderAt_eq_natCast]
  have h7:XAa ℂ g ((fun t:ℂ=>a+t) 0):=by simpa using h1
  refine ⟨fun t=>g (a+t),h7.comp h3,by simpa using h4,?_⟩
  filter_upwards [h0.eventually h5] with t ht
  simpa[smul_eq_mul] using ht
lemma qG {f:ℂ->ℂ} {a:ℂ} {d:ℕ}
  (hf:XAa ℂ f a) (h3:f a=0) (h1:analyticOrderAt f a < d) :
  ∃ d':ℕ,1 ≤ d'/\d' < d/\analyticOrderAt f a=d':=by
 cases hord:analyticOrderAt f a with
 | top=>rw[hord] at h1;exact absurd h1 (not_lt_of_ge le_top)
 | coe m =>
  rw[hord] at h1;have h0:m < d:=Nat.cast_lt.mp h1
  have h2:m≠0:=by
   intro hm0;rw[hm0] at hord;exact (hf.analyticOrderAt_eq_zero.mp (by simpa using hord)) h3
  exact ⟨m,by omega,h0,rfl⟩
lemma qJ {n:ℕ} (q:Fin n->ℝ) :
  ¬ ∀ᶠ w in 𝓝 (0:Fin n->ℝ),(∏ r:Fin n,((q r:ℂ)+q0 w r))=0:=by
 intro h4;rw[xEn] at h4;obtain ⟨ε,h3,h1⟩:=h4;let w:Fin n->ℝ:=fun r=>if q r=0 then ε/2 else 0
 have hw:dist w 0 < ε:=by
  rw[xDn,xS0,xPlt h3];intro r;dsimp[w];split_ifs
  {rw[xA0 (half_pos h3)];linarith}
  {simpa using h3}
 have h0:=h1 hw;rw[Finset.prod_eq_zero_iff] at h0;obtain ⟨r,_,h5⟩:=h0;have h2:=congrArg Complex.re h5;simp only[add_re,q0,ofReal_re,zero_re,w] at h2
 by_cases hq:q r=0
 {simp[hq] at h2;linarith}
 {simp[hq] at h2}
lemma qB {n:ℕ} {V U:Set (Fin n->ℝ)} (hV:IsOpen V) (hU:IsOpen U)
  {Φ Ψ:(Fin n->ℂ)->(Fin n->ℂ)}
  (hA:Q1 Φ V U) (hC:Q1 Ψ U V)
  (he:∀ y∈V,q1 Ψ (q1 Φ y)=y)
  (hg:∀ x∈U,q1 Φ (q1 Ψ x)=x)
  {p:Fin n->ℝ} (hD:p∈U) (ht:q1 Ψ p=0)
  {r:ℝ} (hr:0 < r) {cs:List (Q4 n)}
  (hu:Q3 V univ (qb 0 r) cs) :
  ∃ (δ:ℝ) (_:0 < δ) (_:ball p (2*δ)⊆U) (cs':List (Q4 n)),
   Q3 U univ (qb p δ) cs' ∧
   ∀ c'∈cs',∃ c∈cs,c'.r=c.r/\c'.π=Φ∘c.π:=by
 have hd:ContinuousAt (q1 Ψ) p :=
  hC.q18.continuousAt (hU.mem_nhds hD)
 obtain ⟨h8,hv,hm⟩:=xOi.mp hU p hD;obtain ⟨h2,hq,hz⟩:=Metric.continuousAt_iff.mp hd (r/4) (by positivity);set δ:ℝ:=min (h8/3) (h2/3);have hp:0 < δ:=lt_min (by positivity) (by positivity)
 have h1:ball p (2*δ)⊆U :=
  (xBb (by dsimp[δ];linarith [xMl (h8/3) (h2/3)])).trans hm
 have h5:∀ x∈ball p (2*δ),q1 Ψ x∈ball 0 (r/4):=by
  intro x hx
  have hE:dist x p < h2 :=
   lt_of_lt_of_le (xMb.mp hx) (by dsimp[δ];linarith [xMr0 (h8/3) (h2/3)])
  have:=hz hE;rwa[ht] at this
 have h6:xTs (qb p δ)⊆U :=
  ((qf hp).trans (xBb (by linarith))).trans h1
 have h7:XHc (qb p δ) :=
  q3 (qf hp)
 obtain ⟨h9,h4,_,hh⟩ :=
  Q3.comp_diffeo hV hU hA hC he hg (qm p δ) h6 h7
 set hb:(Fin n->ℝ)->ℝ:=fun y =>
  if y∈V then |(fderiv ℝ (q1 Φ) y).det| * qb p δ (q1 Φ y) else 0
 obtain ⟨hl,h0,ha⟩:=hu.q1j h9
 have hF:Q3 V univ hb hl:=by
  refine h0.q1g fun y => ?_
  by_cases hy:y∈xTs hb
  {have hB:y∈V:=h4 hy
   have h3:q1 Φ y∈xTs (qb p δ):=by
    by_contra hnot
    have hk:IsOpen ((q1 Φ) ⁻¹' (xTs (qb p δ))ᶜ ∩ V):=by
     rw[isOpen_iff_mem_nhds];intro z ⟨hz1,hz2⟩
     exact Filter.inter_mem
      ((hA.q18.continuousAt (hV.mem_nhds hz2)).preimage_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hz1))
      (hV.mem_nhds hz2)
    have hj:Disjoint (Function.support hb) ((q1 Φ) ⁻¹' (xTs (qb p δ))ᶜ ∩ V):=by
     rw[Set.disjoint_left];intro z hz1 ⟨hz2,hzV⟩;simp only[xMs,hb,hzV,↓reduceIte,ne_eq,mul_eq_zero,not_or] at hz1;exact hz1.2 (xNt hz2)
    exact (mem_closure_iff.mp hy _ hk ⟨hnot,hB⟩).elim fun z ⟨hz1,hz2⟩ =>
     Set.disjoint_left.mp hj hz2 hz1
   have hs:y∈closedBall 0 (r/4):=by
    have ho:=h5 (q1 Φ y)
     (xBb (by linarith) (qf hp h3))
    rw[he y hB] at ho;exact xBc ho
   rw[qj hr hs];ring}
  {rw[xNt hy,zero_mul]}
 refine ⟨δ,hp,h1,_,hh hF,fun c' hc' => ?_⟩;obtain ⟨hw,hn,rfl⟩:=xLm.mp hc';obtain ⟨c,hc,hi,hf,_⟩:=ha hw hn;exact ⟨c,hc,hi,by simp[hf]⟩
lemma z3 {n:ℕ} {U:Set (Fin n->ℝ)} (hU:IsOpen U)
  {p:Fin n->ℝ} (hp:p∈qk n) (hl:p∈U)
  {Q:(Fin n->ℂ)->ℂ} (h9:Q0 Q U) (hq:Q (q0 p)≠0) :
  ∃ (δ:ℝ) (_:0 < δ) (_:ball p (2*δ)⊆U) (cs:List (Q4 n)),
   Q3 U (q5 n) (qb p δ) cs ∧
   ∀ c∈cs,Q2 (Q∘c.π) c.r/\∀ i:Fin n,Q2 (fun z=>c.π z i) c.r:=by
 obtain ⟨h7,ha,hg⟩:=xOi.mp hU p hl
 have h5:∀ᶠ x in 𝓝 p,Q (q0 x)≠0 :=
  (h9.q1a.continuousAt (hU.mem_nhds hl)).eventually_ne hq
 obtain ⟨h8,hb,hf⟩:=xEn.mp h5;let posCoords:Finset (Fin n):=xUv.filter fun i=>0 < p i
 set h3:ℝ:=if h:posCoords.Nonempty then posCoords.inf' h p else 1
 have hd:0 < h3:=by
  dsimp[h3];split_ifs with h
  {obtain ⟨i,hi,hn⟩:=Finset.exists_mem_eq_inf' h p;rw[hn];exact (xMf.mp hi).2}
  {exact zero_lt_one}
 set δ:ℝ:=min (min h7 h8) h3/3;have hk:0 < δ:=div_pos (lt_min (lt_min ha hb) hd) (by norm_num)
 have h1:2*δ ≤ h7:=by
  have:δ ≤ h7/3:=div_le_div_of_nonneg_right ((xMl _ _).trans (xMl _ _)) (by norm_num);linarith
 have h2:2*δ ≤ h8:=by
  have:δ ≤ h8/3:=div_le_div_of_nonneg_right ((xMl _ _).trans (xMr0 _ _)) (by norm_num);linarith
 have h0:∀ i:Fin n,0 < p i->2*δ ≤ p i:=by
  intro i hi;have hh:i∈posCoords:=xMf.mpr ⟨xFu i,hi⟩;have ho:posCoords.Nonempty:=⟨i,hh⟩
  have hs:h3 ≤ p i:=by simp only[h3,ho,↓reduceDIte];exact Finset.inf'_le p hh
  have:δ ≤ h3/3:=div_le_div_of_nonneg_right (xMr0 _ _) (by norm_num);linarith
 have h4:ball p (2*δ)⊆U:=(xBb h1).trans hg
 have hj:=qN hp (by linarith:0 < 2*δ) h4 h0
  (qm p δ) ((qf hk).trans (xBb (by linarith)))
 refine ⟨δ,hk,h4,_,hj,fun c hc => ?_⟩;obtain ⟨σ,hm,rfl⟩:=xLm.mp hc;have h6:∀ i:Fin n,p i=0->σ i=true:=(xMf.mp (Finset.mem_toList.mp hm)).2
 have he:Q1 (qa p σ) (ball 0 (2*δ)) U :=
  qt (by linarith) h4 σ
 refine ⟨Q2.of_ne_zero (h9.comp he) fun y hy => ?_,
  fun i=>za hp (by linarith) h0 h6 i⟩
 change Q (qa p σ (q0 y))≠0;rw[he.eq_realEmb hy];refine hf (lt_of_lt_of_le (xMb.mp ?_) h2);exact (qt (by linarith) Subset.rfl σ).2.2 y hy
lemma z5 {n:ℕ} {U:Set (Fin n->ℝ)} (hU:IsOpen U)
  {p:Fin n->ℝ} (ha:p∈U) (h1:p ∉ qk n) :
  ∃ (δ:ℝ) (_:0 < δ),Q3 U (q5 n) (qb p δ) []:=by
 simp only[qk,mem_ofPred_eq,not_forall,not_le] at h1;obtain ⟨i,hi⟩:=h1;obtain ⟨ε,h9,h4⟩:=xOi.mp hU p ha;set δ:ℝ:=min ε (-p i)/3;have h5:0 < δ:=div_pos (lt_min h9 (neg_pos.mpr hi)) (by norm_num)
 have h0:2*δ ≤ ε:=by dsimp[δ];linarith [xMl ε (-p i)]
 have h3:δ ≤ -p i:=by dsimp[δ];linarith [xMr0 ε (-p i)]
 have h2:ball p (2*δ)⊆U:=(xBb h0).trans h4
 refine ⟨δ,h5,qm p δ,
  ((qf h5).trans (xBb (by linarith))).trans h2,
  q3 (qf h5),
  fun _ h=>by simp at h,fun _ h=>by simp at h,fun g _ _ => ?_⟩
 simp only[List.map_nil,List.sum_nil];refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
 have h6:x ∉ xTs (qb p δ):=by
  intro hm;have h8:=xMb.mp (qf h5 hm);rw[xDn,xPlt h5] at h8;have h7:=h8 i;rw[xPb,xRa] at h7;have q17:0 < x i:=hx i;linarith [(abs_lt.mp h7).2]
 rw[xNt h6,zero_smul]
lemma zl {n m:ℕ} {F:(Fin m->ℂ)->ℂ} {R:ℝ}
  (hF:Q2 F R) {π:(Fin n->ℂ)->(Fin m->ℂ)} {r:ℝ}
  (h3:Q1 π (ball 0 r) (ball 0 R))
  (h1:∀ j:Fin m,Q2 (fun z=>π z j) r) :
  Q2 (F∘π) r:=by
 obtain ⟨α,U,h7,h4,h8⟩:=hF
 have h0:Q2 (fun z=>q14 α (π z)) r:=by
  have ha:(fun z=>q14 α (π z))=fun z => ∏ j:Fin m,(π z j)^α j:=rfl
  rw[ha];exact Q2.finsetProd xUv fun j _=>(h1 j).pow (α j)
 have h2:Q2 (U∘π) r :=
  Q2.of_ne_zero (h7.comp h3) fun y hy=>by
   change U (π (q0 y))≠0;rw[h3.eq_realEmb hy];exact h4 _ (h3.2.2 y hy)
 obtain ⟨β,V,h5,h6,h9⟩:=h0.mul h2;refine ⟨β,V,h5,h6,fun y hy => ?_⟩;change F (π (q0 y))=_;rw[h3.eq_realEmb hy,h8 _ (h3.2.2 y hy),← h3.eq_realEmb hy];exact h9 y hy
lemma qQ {n:ℕ} {U:Set (Fin n->ℝ)} (hU:IsOpen U)
  {ρ:(Fin n->ℝ)->ℝ} {cs:List (Q4 n)} (h1:Q3 U univ ρ cs)
  (h2:∀ c∈cs,∀ i:Fin n,Q2 (fun z=>c.π z i) c.r) :
  ∃ h6:List (Q4 n),
   (∀ c∈h6,c∈cs) ∧
   Q3 U (q5 n) ρ h6:=by
 let Gs:List ((Fin n->ℂ)->ℂ):=(List.finRange n).map fun i z=>z i
 obtain ⟨h6,h3,h8⟩:=h1.q1h hU Gs
  (fun G hG=>by
   obtain ⟨i,_,rfl⟩:=xLm.mp hG
   exact Q0.q16 i U)
  (fun c hc G hG=>by
   obtain ⟨i,_,rfl⟩:=xLm.mp hG
   exact h2 c hc i)
 refine ⟨h6,h3,h8.q1m,h8.q1q,h8.q1p,h8.q19,?_,?_⟩
 {intro c hc y hy i
  have:=(h8.q17 c hc y hy).2 (fun z=>z i)
   (xLm.mpr ⟨i,List.mem_finRange i,rfl⟩)
  simpa[q0] using this}
 {intro g hg hM
  have heq_set:{x∈U | ∀ G∈Gs,0 < (G (q0 x)).re}=U∩q5 n:=by
   ext x;simp only[mem_ofPred_eq,mem_inter_iff,q5,Gs,xLm,List.mem_finRange,true_and,forall_exists_index,forall_apply_eq_imp_iff,q0,ofReal_re]
  have h7:=h8.q1d g hg hM;rw[heq_set] at h7;rw[← h7,← integral_indicator (qh n),← integral_indicator (hU.measurableSet.inter (qh n))];congr 1;ext x
  by_cases h4:x∈U
  {by_cases h5:x∈q5 n
   {simp[h4,h5]}
   {simp[h5]}}
  {have h0:ρ x=0:=xNt fun h=>h4 (h1.q1q h)
   simp[h4,h0]}}
lemma zK {n:ℕ} {a b:Fin n} (_hab:a≠b) {R:ℝ} (hR:0 < R)
  {φ:(Fin n->ℝ)->ℝ} (q1o:XCd ℝ (⊤ : ℕ∞) φ) (q1n:xTs φ⊆ball 0 R) :
  let Ω:=q1 (q4 a b) ⁻¹' ball 0 R;let h0:(Fin n->ℝ)->ℝ:=fun z=>qy (z b)*φ (q1 (q4 a b) z)
  IsOpen Ω/\XCd ℝ (⊤ : ℕ∞) h0/\xTs h0⊆Ω/\XHc h0:=by
 intro Ω h0;have h7:IsOpen Ω:=xOb.preimage (qs a b)
 have h9:XCd ℝ (⊤ : ℕ∞) (q1 (q4 a b)):=by
  rw[show q1 (q4 a b)=fun z=>xUp z b (z a*z b) from funext (qd a b)];refine contDiff_pi.mpr fun i => ?_
  by_cases hi:i=b
  {subst hi;simp only[xUs];exact (contDiff_apply ℝ ℝ a).mul (contDiff_apply ℝ ℝ i)}
  {simp only[xUn hi];exact contDiff_apply ℝ ℝ i}
 have h2:XCd ℝ (⊤ : ℕ∞) h0 :=
  (q02.comp (contDiff_apply ℝ ℝ b)).mul (q1o.comp h9)
 obtain ⟨hb,hd,h6,h3⟩:=qH hR q1n
 have h5:xTs h0⊆Ω:=by
  have ha:Function.support h0⊆q1 (q4 a b) ⁻¹' closedBall 0 hb:=by
   intro z hz;simp only[xMs,h0,ne_eq,mul_eq_zero,not_or] at hz;exact h3 (subset_closure (xMs.mpr hz.2))
  exact (closure_minimal ha (isClosed_closedBall.preimage (qs a b))).trans
   (preimage_mono (closedBall_subset_ball h6))
 have h4:XHc h0:=by
  have hc:Function.support h0⊆closedBall (0:Fin n->ℝ) (max R 3):=by
   intro z hz;simp only[xMs,h0,ne_eq,mul_eq_zero,not_or] at hz;have hf:z b∈xTs qy:=subset_closure (xMs.mpr hz.1)
   have h8 : |z b| ≤ 3:=by
    have he:=q03 hf;rw[abs_le];exact ⟨by linarith [he.1],by linarith [he.2]⟩
   have h1:=q1n (subset_closure (xMs.mpr hz.2));rw[mB0 hR] at h1;rw[xMc,xDn,xS0,xPle (by positivity)];intro i
   by_cases hi:i=b
   {subst hi;rw[xRa];exact h8.trans (xXr R 3)}
   {have:=h1 i;rw[qd,xUn hi] at this;exact this.le.trans (xXl R 3)}
  exact (isCompact_closedBall (0:Fin n->ℝ) (max R 3)).of_isClosed_subset isClosed_closure
   (closure_minimal hc isClosed_closedBall)
 exact ⟨h7,h2,h5,h4⟩
def Qa (n:ℕ):Prop :=
 ∀ {R:ℝ} (_hR:0 < R) {F:(Fin n->ℂ)->ℂ}
  (_hF_ra:Q0 F (ball 0 R))
  (_hF_nz:¬ ∀ᶠ x in 𝓝 (0:Fin n->ℝ),F (q0 x)=0),
  ∃ (r:ℝ) (_:0 < r) (_:r ≤ R) (cs:List (Q4 n)),
   Q3 (ball 0 R) univ (qb 0 r) cs ∧
   ∀ c∈cs,Q2 (F∘c.π) c.r
def Q7 (n d:ℕ):Prop :=
 ∀ {R:ℝ} (_hR:0 < R) {F:(Fin (n+1)->ℂ)->ℂ} {B:(Fin n->ℂ)->ℂ}
  (_hF_ra:Q0 F (ball 0 R))
  (_hF_ord:analyticOrderAt (fun w:ℂ=>F (xCn w 0)) 0=d)
  (_hB_ra:Q0 B (ball 0 R))
  (_hB_nz:¬ ∀ᶠ w in 𝓝 (0:Fin n->ℝ),B (q0 w)=0),
  ∃ (r:ℝ) (_:0 < r) (_:r ≤ R) (cs:List (Q4 (n+1))),
   Q3 (ball 0 R) univ (qb 0 r) cs ∧
   ∀ c∈cs,Q2 (F∘c.π) c.r/\Q2 (fun z=>B (c.π z∘xSu)) c.r
lemma q0e {n d:ℕ} (hd:2 ≤ d)
  (hP:∀ d':ℕ,1 ≤ d'->d' < d->Q7 n d')
  {U:Set (Fin (n+1)->ℝ)} (hU:IsOpen U)
  {J:Finset ℕ} (hJ:∀ j∈J,2 ≤ j/\j ≤ d)
  {hb:ℕ->(Fin n->ℂ)->ℂ}
  (hD:∀ j∈J,Q0 (hb j) {w:Fin n->ℝ | ∃ t:ℝ,xCn t w∈U})
  {p:Fin (n+1)->ℝ} (hW:p∈U) (hR:0 < p 0)
  (hM:(p 0:ℂ)^d + ∑ j∈J,hb j (q0 (p∘xSu))*(p 0:ℂ)^(d-j)=0) :
  let Q:(Fin (n+1)->ℂ)->ℂ:=fun z=>z 0^d + ∑ j∈J,hb j (z∘xSu)*z 0^(d-j)
  ∃ (δ:ℝ) (_:0 < δ) (_:ball p (2*δ)⊆U) (cs:List (Q4 (n+1))),
   Q3 U (q5 (n+1)) (qb p δ) cs ∧
   ∀ c∈cs,Q2 (Q∘c.π) c.r/\∀ i:Fin (n+1),Q2 (fun z=>c.π z i) c.r:=by
 intro Q;obtain ⟨ε,hV,ht⟩:=xOi.mp hU p hW;set h7:ℝ:=min ε (p 0/2);have h6:0 < h7:=lt_min hV (half_pos hR);have h1:ball p h7⊆U:=(xBb (xMl _ _)).trans ht;let Φ:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun z=>q0 p+z
 let Ψ:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun z=>z-q0 p
 obtain ⟨hQ,hX,hA,hv,hN⟩:=zA p h6
 have hB:Q0 Q U:=by
  refine ((Q0.q16 0 U).pow d).add (Q0.finsetSum J fun j hj => ?_)
  have hG:Q1 (fun z:Fin (n+1)->ℂ=>z∘xSu) U
    {w:Fin n->ℝ | ∃ t:ℝ,xCn t w∈U} :=
   Q1.pi (fun r=>Q0.q16 r.succ U) fun x hx =>
    ⟨x 0,by convert hx using 1;ext i;refine xCs (by simp) (fun r=>by simp[q0]) i⟩
  exact ((hD j hj).comp hG).mul ((Q0.q16 0 U).pow (d-j))
 have hn:Q0 (Q∘Φ) (ball 0 h7):=(hB.mono h1).comp hQ
 have h4:(fun t:ℂ=>(Q∘Φ) (xCn t 0)) =
   fun t=>((p 0:ℂ)+t)^d + ∑ j∈J,hb j (q0 (p∘xSu))*((p 0:ℂ)+t)^(d-j):=by
  ext t
  have hC:(fun r=>Φ (xCn t 0) r.succ)=q0 (p∘xSu):=by
   ext r;simp[Φ,q0]
  simp only[xCd,Q];rw[hC];simp only[Φ,q0,xPa,xCz];rfl
 have hk:analyticOrderAt (fun t:ℂ=>(Q∘Φ) (xCn t 0)) 0 < d:=by
  rw[h4]
  have hO:XAa ℂ (fun w:ℂ=>w^d + ∑ j∈J,hb j (q0 (p∘xSu))*w^(d-j)) (p 0:ℂ) :=
   (xAi.pow d).add (xAs J fun j _=>xAc.mul (xAi.pow (d-j)))
  rw[zi hO];exact z6 hd hJ _ (ofReal_ne_zero.mpr hR.ne')
 have h5:XAa ℂ (fun t:ℂ=>(Q∘Φ) (xCn t 0)) 0:=by
  rw[h4];exact ((xAc.add xAi).pow d).add (xAs J fun j _=>xAc.mul ((xAc.add xAi).pow (d-j)))
 have h8:(Q∘Φ) (xCn 0 0)=0:=by
  rw[show (Q∘Φ) (xCn 0 0)=_ from congrFun h4 0];simpa using hM
 obtain ⟨d',hI,hE,hl⟩:=qG h5 h8 hk;let hK:(Fin n->ℂ)->ℂ:=fun w => ∏ r:Fin n,((p r.succ:ℂ)+w r)
 have hF:Q0 hK (ball 0 h7) :=
  Q0.finsetProd xUv fun r _ =>
   (Q0.q15 (p r.succ) _).add (Q0.q16 r _)
 obtain ⟨hS,hw,_,hH,hh,h3⟩ :=
  hP d' hI hE h6 hn hl hF (qJ (p∘xSu))
 obtain ⟨δ,hT,hm,hL,h9,hs⟩ :=
  qB xOb xOb hQ hX hA hv (xBs h6) hN hw hh
 have hf:∀ c∈hL,Q2 (Q∘c.π) c.r/\∀ i:Fin (n+1),Q2 (fun z=>c.π z i) c.r:=by
  intro c hc;obtain ⟨c₀,ho,hp,ha⟩:=hs c hc;have h2:=h9.q19 c hc
  refine ⟨by
   have:=(h3 c₀ ho).1
   rwa[hp,ha,← Function.comp_assoc],fun i => ?_⟩
  refine xCs ?_ ?_ i
  {refine Q2.of_ne_zero ((Q0.q16 0 (ball p h7)).comp h2) fun y hy => ?_
   rw[h2.eq_realEmb hy];have hq:=xMb.mp (h2.2.2 y hy);rw[xDn,xPlt h6] at hq;have h0:=hq 0;rw[xPb,xRa] at h0
   have q17:0 < q1 c.π y 0:=by linarith [(abs_lt.mp h0).1,xMr0 ε (p 0/2)]
   exact ofReal_ne_zero.mpr q17.ne'}
  {intro r
   have hz:Q2 (fun z => ∏ j:Fin n,c.π z j.succ) c.r:=by
    have hi:(fun z=>hK (c₀.π z∘xSu))=fun z => ∏ j:Fin n,c.π z j.succ:=by
     ext z;simp only[hK,ha];rfl
    have:=(h3 c₀ ho).2;rwa[hp,← hi]
   exact Q2.q1c xUv c.hr
    (fun j _=>(Q0.q16 j.succ (ball p h7)).comp h2) hz r (xFu r)}
 obtain ⟨hu,he,hg⟩ :=
  qQ xOb h9 fun c hc=>(hf c hc).2
 exact ⟨δ,hT,hm.trans h1,hu,hg.q1i h1,fun c hc=>hf c (he c hc)⟩
lemma q0L {n d:ℕ} (hd:2 ≤ d)
  (hU:∀ d':ℕ,1 ≤ d'->d' < d->Q7 n d')
  {R:ℝ} (hR:0 < R)
  {J:Finset ℕ} (hJ:∀ j∈J,2 ≤ j/\j ≤ d) {ho:ℕ} (hD:ho∈J)
  (δ:ℕ->Fin n->ℕ) (hG:δ ho=0)
  (v:ℕ->(Fin n->ℂ)->ℂ)
  (hE:∀ j∈J,Q0 (v j) (ball 0 R))
  (hV:∀ j∈J,∀ w∈ball (0:Fin n->ℝ) R,v j (q0 w)≠0)
  {φ:(Fin (n+1)->ℝ)->ℝ}
  (q1o:XCd ℝ (⊤ : ℕ∞) φ) (q1n:xTs φ⊆ball 0 R) :
  let Q:(Fin (n+1)->ℂ)->ℂ:=fun z =>
   z 0^d + ∑ j∈J,q14 (δ j) (z∘xSu)*v j (z∘xSu)*z 0^(d-j)
  ∃ ds:List (Q4 (n+1)),
   Q3 (ball 0 R) (q5 (n+1)) φ ds ∧
   ∀ c∈ds,Q2 (Q∘c.π) c.r/\∀ i:Fin (n+1),Q2 (fun z=>c.π z i) c.r:=by
 intro Q;have hb:XHc φ:=q3 q1n
 have hl:Q0 Q (ball 0 R):=by
  have hT:Q1 (fun z:Fin (n+1)->ℂ=>z∘xSu) (ball 0 R) (ball 0 R) :=
   Q1.pi (fun r=>Q0.q16 r.succ _) fun x hx=>by
    rw[mB0 hR] at hx ⊢;intro r;simpa[q0] using hx r.succ
  refine ((Q0.q16 0 _).pow d).add (Q0.finsetSum J fun j hj => ?_)
  exact (((Q0.q14 (δ j) _).mul (hE j hj)).comp hT).mul
   ((Q0.q16 0 _).pow (d-j))
 refine Q3.glue q1o q1n hb
  (fun c=>Q2 (Q∘c.π) c.r/\∀ i:Fin (n+1),Q2 (fun z=>c.π z i) c.r)
  (fun c₁ c₂ hr hπ _ h=>by rwa[← hr,← hπ]) ?_
 intro p hp;have hP:p∈ball (0:Fin (n+1)->ℝ) R:=q1n hp
 by_cases hv:p∈qk (n+1)
 {by_cases j8:Q (q0 p)=0
  {by_cases j9:0 < p 0
   {let hY:ℕ->(Fin n->ℂ)->ℂ:=fun j w=>q14 (δ j) w*v j w
    have hL:{w:Fin n->ℝ | ∃ t:ℝ,xCn t w∈ball (0:Fin (n+1)->ℝ) R}⊆ball 0 R:=by
     rintro w ⟨t,ht⟩;rw[mB0 hR] at ht ⊢;intro r;simpa using ht r.succ
    have j3:(p 0:ℂ)^d + ∑ j∈J,hY j (q0 (p∘xSu))*(p 0:ℂ)^(d-j)=0:=by
     have jb:q0 p∘xSu=q0 (p∘xSu):=by ext r;simp[q0]
     simpa[Q,hY,q0,jb] using j8
    obtain ⟨h4,h3,_,hM,h2,h8⟩ :=
     q0e hd hU xOb hJ
      (fun j hj=>((Q0.q14 _ _).mul (hE j hj)).mono hL)
      hP j9 j3
    exact ⟨ball p (h4/4),qb p h4,hM,xOb,xBs (by positivity),
     fun x hx=>qj h3 (xBc hx),h2,h8⟩}
   {have hi:p 0=0:=le_antisymm (not_lt.mp j9) (hv 0);obtain ⟨hy,hw,h1⟩:=xOi.mp xOb p hP;let Φ:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun z=>q0 p+z
    let Ψ:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun z=>z-q0 p
    obtain ⟨j7,jc,hX,hK,j4⟩:=zA p hw;let h5:(Fin (n+1)->ℂ)->ℂ:=fun z=>z 0*Q (Φ z)
    have hg:Q0 h5 (ball 0 hy) :=
     (Q0.q16 0 _).mul ((hl.mono h1).comp j7)
    have hu:(fun t:ℂ=>h5 (xCn t 0)) =
      fun t=>t*(t^d + ∑ j∈J,(q14 (δ j) (q0 (p∘xSu)) *
       v j (q0 (p∘xSu)))*t^(d-j)):=by
     ext t
     have hQ:(Φ (xCn t 0))∘xSu=q0 (p∘xSu):=by ext r;simp[Φ,q0]
     have h0:Φ (xCn t 0) 0=t:=by simp[Φ,q0,hi]
     simp only[h5,Q,xCz,hQ,h0]
    have hz:p∘xSu∈ball (0:Fin n->ℝ) R:=by
     rw[mB0 hR] at hP ⊢;intro r;exact hP r.succ
    have he:q14 (δ ho) (q0 (p∘xSu))*v ho (q0 (p∘xSu))≠0:=by
     rw[hG,q0y,one_mul];exact hV ho hD (p∘xSu) hz
    have hB:analyticOrderAt (fun t:ℂ=>h5 (xCn t 0)) 0 < d:=by
     rw[hu];exact zJ hd hJ _ hD he
    have h9:XAa ℂ (fun t:ℂ=>h5 (xCn t 0)) 0:=by
     rw[hu];exact xAi.mul ((xAi.pow d).add (xAs J fun j _=>xAc.mul (xAi.pow (d-j))))
    have hk:h5 (xCn 0 0)=0:=by simp[h5]
    obtain ⟨d',j6,hZ,hA⟩:=qG h9 hk hB;let j1:(Fin n->ℂ)->ℂ:=fun w => ∏ r:Fin n,((p r.succ:ℂ)+w r)
    have hW:Q0 j1 (ball 0 hy) :=
     Q0.finsetProd xUv fun r _ =>
      (Q0.q15 (p r.succ) _).add (Q0.q16 r _)
    obtain ⟨ja,hH,_,j0,hs,h6⟩ :=
     hU d' j6 hZ hw hg hA hW (qJ (p∘xSu))
    obtain ⟨h4,h3,_,j2,hf,hO⟩ :=
     qB xOb xOb j7 jc hX hK (xBs hw) j4 hH hs
    have hq:∀ c∈j2,Q2 (Q∘c.π) c.r/\∀ i:Fin (n+1),Q2 (fun z=>c.π z i) c.r:=by
     intro c hc;obtain ⟨c₀,hC,hF,hm⟩:=hO c hc;have h7:=hf.q19 c hc
     have ha:Q2 ((fun z=>c.π z 0)*(Q∘c.π)) c.r:=by
      have j5:h5∘c₀.π=(fun z=>c.π z 0)*(Q∘c.π):=by
       ext z;simp[h5,hm,Φ,q0,hi]
      have:=(h6 c₀ hC).1;rwa[hF,← j5]
     have hS:=Q2.q1f c.hr
      ((Q0.q16 0 (ball p hy)).comp h7) ((hl.mono h1).comp h7) ha
     refine ⟨hS.2,fun i=>xCs hS.1 (fun r => ?_) i⟩
     have hI:Q2 (fun z => ∏ j:Fin n,c.π z j.succ) c.r:=by
      have j5:(fun z=>j1 (c₀.π z∘xSu))=fun z => ∏ j:Fin n,c.π z j.succ:=by
       ext z;simp only[j1,hm];rfl
      have:=(h6 c₀ hC).2;rwa[hF,← j5]
     exact Q2.q1c xUv c.hr
      (fun j _=>(Q0.q16 j.succ (ball p hy)).comp h7) hI r (xFu r)
    obtain ⟨hN,hn,hh⟩ :=
     qQ xOb hf fun c hc=>(hq c hc).2
    exact ⟨ball p (h4/4),qb p h4,hN,xOb,xBs (by positivity),
     fun x hx=>qj h3 (xBc hx),
     hh.q1i h1,fun c hc=>hq c (hn c hc)⟩}}
  {obtain ⟨h4,h3,_,hM,h2,h8⟩:=z3 xOb hv hP hl j8
   exact ⟨ball p (h4/4),qb p h4,hM,xOb,xBs (by positivity),
    fun x hx=>qj h3 (xBc hx),h2,h8⟩}}
 {obtain ⟨h4,h3,h2⟩:=z5 xOb hP hv
  exact ⟨ball p (h4/4),qb p h4,[],xOb,xBs (by positivity),
   fun x hx=>qj h3 (xBc hx),h2,
   fun _ h=>by simp at h⟩}
def Qc (n d:ℕ) (m:ℕ):Prop :=
 ∀ {R:ℝ} (_hR:0 < R)
  {J:Finset ℕ} (_hJ:∀ j∈J,2 ≤ j/\j ≤ d) {j₀:ℕ} (_hj₀:j₀∈J)
  (β:Fin n->ℕ) (_hβ_sum : ∑ r:Fin n,β r=m)
  (δ:ℕ->Fin n->ℕ) (_hδ₀:δ j₀=0)
  (v:ℕ->(Fin n->ℂ)->ℂ)
  (_hv_ra:∀ j∈J,Q0 (v j) (ball 0 R))
  (_hv_ne:∀ j∈J,∀ w∈ball (0:Fin n->ℝ) R,v j (q0 w)≠0)
  {φ:(Fin (n+1)->ℝ)->ℝ}
  (_hφ_smooth:XCd ℝ (⊤ : ℕ∞) φ) (_hφ_supp:xTs φ⊆ball 0 R),
  let Q:(Fin (n+1)->ℂ)->ℂ:=fun z =>
   z 0^d + ∑ j∈J,q14 (j•β+δ j) (z∘xSu)*v j (z∘xSu)*z 0^(d-j)
  ∃ ds:List (Q4 (n+1)),
   Q3 (ball 0 R) (q5 (n+1)) φ ds ∧
   ∀ c∈ds,Q2 (Q∘c.π) c.r/\∀ i:Fin (n+1),Q2 (fun z=>c.π z i) c.r
lemma q0t {n d m':ℕ} (hd:2 ≤ d)
  (jC:∀ d':ℕ,1 ≤ d'->d' < d->Q7 n d')
  (jx:∀ k < m'+1,Qc n d k)
  {R:ℝ} (hR:0 < R)
  {J:Finset ℕ} (hJ:∀ j∈J,2 ≤ j/\j ≤ d) {jk:ℕ} (jq:jk∈J)
  (β:Fin n->ℕ) (jz : ∑ r:Fin n,β r=m'+1)
  (δ:ℕ->Fin n->ℕ) (je:δ jk=0)
  (v:ℕ->(Fin n->ℂ)->ℂ)
  (hS:∀ j∈J,Q0 (v j) (ball 0 R))
  (jr:∀ j∈J,∀ w∈ball (0:Fin n->ℝ) R,v j (q0 w)≠0)
  {φ:(Fin (n+1)->ℝ)->ℝ}
  (q1o:XCd ℝ (⊤ : ℕ∞) φ) (q1n:xTs φ⊆ball 0 R)
  {hn:Fin n} (jG:1 ≤ β hn) :
  let ja:=q4 hn.succ (0:Fin (n+1));let hh:=q1 ja ⁻¹' ball 0 R;let jv:(Fin (n+1)->ℝ)->ℝ:=fun z=>qy (z 0)*φ (q1 ja z)
  let jU:Fin n->ℕ:=xUp β hn (β hn-1)
  let j1:(Fin (n+1)->ℂ)->ℂ:=fun z =>
   z 0^d + ∑ j∈J,q14 (j•jU+δ j) (z∘xSu)*v j (z∘xSu)*z 0^(d-j)
  ∃ ds_A:List (Q4 (n+1)),
   Q3 hh (q5 (n+1)) jv ds_A ∧
   ∀ c∈ds_A,Q2 (j1∘c.π) c.r/\∀ i:Fin (n+1),Q2 (fun z=>c.π z i) c.r:=by
 intro ja hh jv jU j1;have jw:hn.succ≠(0:Fin (n+1)):=xSn hn;obtain ⟨hb,jc,hA,hM⟩:=zK jw hR q1o q1n
 have hT : ∑ r:Fin n,jU r=m':=by
  rw[← xAe _ _ (xFu hn)];have h1:jU hn=β hn-1:=xUs hn _ β
  have h2 : ∑ r∈xUv.erase hn,jU r = ∑ r∈xUv.erase hn,β r :=
   xSc rfl fun r hr=>xUn (xNe hr) _ β
  have h3:=xAe xUv β (xFu hn);omega
 have hm:∀ x∈hh,x∘xSu∈ball (0:Fin n->ℝ) R:=by
  intro x hx;have jV:q1 ja x∈ball 0 R:=hx;rw[mB0 hR] at jV ⊢;intro r;have:=jV r.succ;rwa[qd,xUn (xSn r)] at this
 have jh:Q0 j1 hh:=by
  have jp:Q1 (fun z:Fin (n+1)->ℂ=>z∘xSu) hh (ball 0 R) :=
   Q1.pi (fun r=>Q0.q16 r.succ hh) fun x hx=>by
    convert hm x hx using 1;ext r;simp[q0]
  refine ((Q0.q16 0 hh).pow d).add (Q0.finsetSum J fun j hj => ?_)
  exact (((Q0.q14 (j•jU+δ j) _).mul (hS j hj)).comp jp).mul
   ((Q0.q16 0 hh).pow (d-j))
 refine Q3.glue jc hA hM
  (fun c=>Q2 (j1∘c.π) c.r/\∀ i:Fin (n+1),Q2 (fun z=>c.π z i) c.r)
  (fun c₁ c₂ hr hπ _ h=>by rwa[← hr,← hπ]) ?_
 intro p hp;have j9:p∈hh:=hA hp
 by_cases hv:p∈qk (n+1)
 {by_cases jH:j1 (q0 p)=0
  {by_cases jL:0 < p 0
   {let jt:ℕ->(Fin n->ℂ)->ℂ:=fun j w=>q14 (j•jU+δ j) w*v j w
    have jf:{w:Fin n->ℝ | ∃ t:ℝ,xCn t w∈hh}⊆ball 0 R:=by
     rintro w ⟨t,ht⟩;simpa using hm _ ht
    have jD:(p 0:ℂ)^d + ∑ j∈J,jt j (q0 (p∘xSu))*(p 0:ℂ)^(d-j)=0:=by
     have ju:q0 p∘xSu=q0 (p∘xSu):=by ext r;simp[q0]
     simpa[j1,jt,q0,ju] using jH
    obtain ⟨h4,ha,_,ji,hs,hG⟩ :=
     q0e hd jC hb hJ
      (fun j hj=>((Q0.q14 _ _).mul (hS j hj)).mono jf)
      j9 jL jD
    exact ⟨ball p (h4/4),qb p h4,ji,xOb,xBs (by positivity),
     fun x hx=>qj ha (xBc hx),hs,hG⟩}
   {have hU:p 0=0:=le_antisymm (not_lt.mp jL) (hv 0);obtain ⟨hW,jj,jb⟩:=xOi.mp hb p j9;let posC:Finset (Fin (n+1)):=xUv.filter fun i=>0 < p i
    set hu:ℝ:=if h:posC.Nonempty then posC.inf' h p else 1
    have jl:0 < hu:=by
     dsimp[hu];split_ifs with h
     {obtain ⟨i,hi,ju⟩:=Finset.exists_mem_eq_inf' h p;rw[ju];exact (xMf.mp hi).2}
     {exact zero_lt_one}
    set h4:ℝ:=min hW (hu/2)/3;have ha:0 < h4:=div_pos (lt_min jj (half_pos jl)) (by norm_num)
    have hz:2*h4 ≤ hW:=by dsimp[h4];linarith [xMl hW (hu/2)]
    have h7:∀ i:Fin (n+1),0 < p i->2*h4 < p i:=by
     intro i hi;have hF:i∈posC:=xMf.mpr ⟨xFu i,hi⟩
     have jQ:hu ≤ p i:=by
      simp only[hu,show posC.Nonempty from ⟨i,hF⟩,↓reduceDIte];exact Finset.inf'_le p hF
     have:h4 ≤ (hu/2)/3:=div_le_div_of_nonneg_right (xMr0 _ _) (by norm_num);linarith
    have hq:ball p (2*h4)⊆hh:=(xBb hz).trans jb
    have hI:=qN hv (by linarith:0 < 2*h4)
     hq (fun i hi=>(h7 i hi).le) (qm p h4)
     ((qf ha).trans (xBb (by linarith)))
    obtain ⟨cs_orth,hcov_orth,hcs_orth_mem⟩:∃ cs_orth:List (Q4 (n+1)),
      Q3 hh (q5 (n+1)) (qb p h4) cs_orth ∧
      ∀ h5∈cs_orth,∃ σ:Fin (n+1)->Bool,(∀ i,p i=0->σ i=true) ∧
       h5.r=2*h4/\h5.π=qa p σ/\h5.ν=0 ∧
       h5.φ=fun y=>qb p h4 (q1 (qa p σ) y):=by
     refine ⟨_,hI,fun h5 h6 => ?_⟩;obtain ⟨σ,jM,rfl⟩:=xLm.mp h6;exact ⟨σ,(xMf.mp (Finset.mem_toList.mp jM)).2,rfl,rfl,rfl,rfl⟩
    let jS:Fin n->ℕ:=fun r=>if p r.succ=0 then jU r else 0
    let jW:ℕ->Fin n->ℕ:=fun j r=>if p r.succ=0 then δ j r else 0
    have hY : ∑ r:Fin n,jS r ≤ m':=by
     rw[← hT];exact xSs fun r _=>by dsimp[jS];split_ifs <;> omega
    have hQ:jW jk=0:=by ext r;simp[jW,je]
    have h9:∀ h5:Q4 (n+1),h5∈cs_orth->∃ ho:List (Q4 (n+1)),
      (∀ d'∈ho,Q1 d'.π (ball 0 d'.r) hh) ∧
      (∀ d'∈ho,∀ w∈q2 d'.r,q1 d'.π w∈q5 (n+1)) ∧
      (∀ d'∈ho,Q2 (j1∘d'.π) d'.r/\∀ i:Fin (n+1),Q2 (fun z=>d'.π z i) d'.r) ∧
      (∀ g:(Fin (n+1)->ℝ)->ℂ,Measurable g->(∃ M:ℝ,∀ x,‖g x‖ ≤ M) -> ∫ y in q2 h5.r,(((∏ i,y i^h5.ν i)*h5.φ y:ℝ):ℂ)*g (q1 h5.π y)=(ho.map fun d' => ∫ w in q2 d'.r,
         (((∏ i,w i^d'.ν i)*d'.φ w:ℝ):ℂ)*g (q1 d'.π w)).sum):=by
     intro h5 h6;obtain ⟨σ,hf,jE,j3,j2,j5⟩:=hcs_orth_mem h5 h6
     have hL:Q1 (qa p σ) (ball 0 (2*h4)) hh :=
      qt (by linarith) hq σ
     let orthW:(Fin n->ℂ)->(Fin n->ℂ):=fun w r =>
      (p r.succ:ℂ)+(qi σ r.succ:ℂ)*w r
     have he:Q1 orthW (ball 0 (2*h4)) (ball 0 R):=by
      refine Q1.pi (fun r=>(Q0.q15 (p r.succ) _).add ((Q0.q15 (qi σ r.succ) _).mul (Q0.q16 r _))) fun w hw => ?_
      have js:xCn (0:ℝ) w∈ball (0:Fin (n+1)->ℝ) (2*h4):=by
       rw[mB0 (by linarith:0 < 2*h4)] at hw ⊢;intro i;refine xCs (by simp;linarith) (fun r=>hw r) i
      have hF:=hm _ (hL.2.2 _ js)
      have ju:(fun r:Fin n=>(orthW (q0 w) r).re)=q1 (qa p σ) (xCn 0 w)∘xSu:=by
       ext r;simp[q1,orthW,qa,q0]
      rw[ju];exact hF
     let jT:ℕ->(Fin n->ℂ)->ℂ:=fun j w =>
      (∏ r∈xUv.filter (fun r:Fin n=>p r.succ≠0),(orthW w r)^((j•jU+δ j) r))*v j (orthW w)
     have j7:∀ j∈J,Q0 (jT j) (ball 0 (2*h4)):=fun j hj =>
      (Q0.finsetProd _ fun r _=>(((Q0.q15 (p r.succ) _).add ((Q0.q15 (qi σ r.succ) _).mul (Q0.q16 r _))).pow _)).mul
       ((hS j hj).comp he)
     have j8:∀ j∈J,∀ w∈ball (0:Fin n->ℝ) (2*h4),jT j (q0 w)≠0:=by
      intro j hj w hw;refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun r hr=>pow_ne_zero _ ?_) ?_
      {have jg:p r.succ≠0:=(xMf.mp hr).2;have j4:0 < p r.succ:=lt_of_le_of_ne (hv r.succ) (Ne.symm jg)
       have jF : |w r| < 2*h4:=by
        rw[mB0 (by linarith:0 < 2*h4)] at hw;simpa using hw r
       have jO:(orthW (q0 w) r).re=p r.succ+qi σ r.succ*w r:=by
        simp[orthW,q0]
       have q17:0 < (orthW (q0 w) r).re:=by
        rw[jO];have jP:=h7 r.succ j4;dsimp[qi];split_ifs <;> linarith [(abs_lt.mp jF).1,(abs_lt.mp jF).2]
       intro h0;rw[h0,zero_re] at q17;linarith}
      {rw[he.eq_realEmb hw];exact jr j hj _ (he.2.2 w hw)}
     let j0:(Fin (n+1)->ℝ)->ℝ:=fun y=>qb p h4 (q1 (qa p σ) y)
     have hZ:XCd ℝ (⊤ : ℕ∞) j0:=by
      have h1:q1 (qa p σ)=fun y i=>p i+qi σ i*y i :=
       funext (ql p σ)
      change XCd ℝ (⊤ : ℕ∞) (fun y=>qb p h4 (q1 (qa p σ) y));rw[h1];exact (qm p h4).comp (contDiff_pi.mpr fun i=>contDiff_const.add (contDiff_const.mul (contDiff_apply ℝ ℝ i)))
     have hH:xTs j0⊆ball 0 (2*h4):=by
      have jm:Continuous (q1 (qa p σ)):=by
       rw[show q1 (qa p σ)=fun y i=>p i+qi σ i*y i from funext (ql p σ)];exact continuous_pi fun i=>xCc.add (xCc.mul (xCa i))
      refine (closure_minimal (fun y hy=>by
        change q1 (qa p σ) y∈xTs (qb p h4)
        exact subset_closure (by simpa[xMs,j0] using hy))
       (isClosed_closure (s:=Function.support (qb p h4)) |>.preimage jm)).trans fun y hy => ?_
      have hF:=xBb (by linarith:h4 ≤ 2*h4) (qf ha hy);rw[xMb,xDn,xPlt (by linarith:0 < 2*h4)] at hF;rw[mB0 (by linarith:0 < 2*h4)];intro i;have hi:=hF i;rw[ql] at hi;simp only[xPb,xRa,add_sub_cancel_left,abs_mul] at hi ⊢
      have jB : |qi σ i| = 1:=by unfold qi;split_ifs <;> norm_num
      simpa[jB] using hi
     obtain ⟨jJ,hK,hC⟩ :=
      jx (∑ r:Fin n,jS r) (Nat.lt_succ_of_le hY) (by linarith:0 < 2*h4)
       hJ jq jS rfl jW hQ jT j7 j8 hZ hH
     have hE:∀ z:Fin (n+1)->ℂ,j1 (qa p σ z) =
       z 0^d + ∑ j∈J,q14 (j•jS+jW j) (z∘xSu)*jT j (z∘xSu)*z 0^(d-j):=by
      intro z
      have h0:qa p σ z 0=z 0:=by simp[qa,hU,qi,hf 0 hU]
      have jn:qa p σ z∘xSu=orthW (z∘xSu):=rfl;simp only[j1,h0,jn];congr 1;refine xSc rfl fun j _ => ?_
      congr 1;dsimp only[q14,jT];rw[← mul_assoc];congr 1;rw[← Finset.prod_filter_mul_prod_filter_not xUv (fun r:Fin n=>p r.succ=0)];congr 1;rw[← Finset.prod_filter_mul_prod_filter_not xUv (fun r:Fin n=>p r.succ=0)]
      have h1 : ∏ r∈xUv.filter (fun r:Fin n=>¬ p r.succ=0),
        (z∘xSu) r^((j•jS+jW j) r)=1 :=
       xPo fun r hr=>by
        have jN:p r.succ≠0:=(xMf.mp hr).2;simp[jS,jW,jN]
      rw[h1,mul_one];refine xPc rfl fun r hr => ?_
      have jI:p r.succ=0:=(xMf.mp hr).2;simp[orthW,jI,qi,hf r.succ jI,jS,jW]
     have j6:∀ z∈ball (0:Fin (n+1)->ℝ) (2*h4)∩q5 (n+1),
       q1 (qa p σ) z∈q5 (n+1):=by
      intro z ⟨hz_b,hz_p⟩ i;rw[ql];rw[mB0 (by linarith:0 < 2*h4)] at hz_b
      by_cases jA:p i=0
      {simp[jA,qi,hf i jA,hz_p i]}
      {have q17:=lt_of_le_of_ne (hv i) (Ne.symm jA);have jP:=h7 i q17
       have jK : |z i| < 2*h4:=by simpa using hz_b i
       dsimp[qi];split_ifs <;> linarith [(abs_lt.mp jK).1,(abs_lt.mp jK).2]}
     obtain ⟨ho,hP,hN,hX,hO⟩ :=
      qS xOb hL j6 0 hK fun d' jR=>(hC d' jR).2
     refine ⟨ho,hN,hX,fun c' hc' => ?_,fun g hg jy => ?_⟩
     {obtain ⟨d',jR,jd,hV⟩:=hP c' hc';refine ⟨?_,fun i => ?_⟩
      {have h1:=(hC d' jR).1
       have jo:j1∘c'.π=(fun z=>z 0^d + ∑ j∈J,
         q14 (j•jS+jW j) (z∘xSu)*jT j (z∘xSu)*z 0^(d-j))∘d'.π:=by
        ext z;simp only[xCd,hV];exact hE (d'.π z)
       rwa[jd,jo]}
      {have hD:Q2 (fun z=>qa p σ z i) (2*h4) :=
        za hv (by linarith) (fun k hk=>(h7 k hk).le) hf i
       have:=zl hD (hK.q19 d' jR) (hC d' jR).2;rwa[jd,hV]}}
     {rw[qn h5,j3,j2,j5];exact hO g hg jy}
    let hB:Q4 (n+1)->List (Q4 (n+1)):=fun h5 =>
     if h6:h5∈cs_orth then (h9 h5 h6).choose else []
    refine ⟨ball p (h4/4),qb p h4,cs_orth.flatMap hB,xOb,xBs (by positivity),
     fun x hx=>qj ha (xBc hx),
     ⟨qm p h4,
      ((qf ha).trans (xBb (by linarith))).trans hq,
      q3 (qf ha),?_,?_,?_⟩,?_⟩
    {intro d' jR;obtain ⟨h5,h6,h8⟩:=xLf.mp jR;simp only[hB,h6,↓reduceDIte] at h8;exact (h9 h5 h6).choose_spec.1 d' h8}
    {intro d' jR;obtain ⟨h5,h6,h8⟩:=xLf.mp jR;simp only[hB,h6,↓reduceDIte] at h8;exact (h9 h5 h6).choose_spec.2.1 d' h8}
    {intro g hg jy;rw[hcov_orth.q1d g hg jy]
     suffices ∀ l:List (Q4 (n+1)),(∀ h5∈l,h5∈cs_orth) →
       (l.map fun h5 => ∫ y in q2 h5.r,(((∏ i,y i^h5.ν i)*h5.φ y:ℝ):ℂ)*g (q1 h5.π y)).sum =
       ((l.flatMap hB).map fun d' => ∫ w in q2 d'.r,(((∏ i,w i^d'.ν i)*d'.φ w:ℝ):ℂ)*g (q1 d'.π w)).sum from
      this cs_orth (fun _ h=>h)
     intro l;induction l with
     | nil=>intro _;simp
     | cons h5 l ihl =>
      intro hl;have h6:=hl h5 (xLs ..);simp only[xLq,xLu,xLx,xLa,xLp];rw[(h9 h5 h6).choose_spec.2.2.2 g hg jy,ihl fun d hd=>hl d (xLc h5 hd)];simp[hB,h6]}
    {intro d' jR;obtain ⟨h5,h6,h8⟩:=xLf.mp jR;simp only[hB,h6,↓reduceDIte] at h8;exact (h9 h5 h6).choose_spec.2.2.1 d' h8}}}
  {obtain ⟨h4,ha,_,ji,hs,hG⟩:=z3 hb hv j9 jh jH
   exact ⟨ball p (h4/4),qb p h4,ji,xOb,xBs (by positivity),
    fun x hx=>qj ha (xBc hx),hs,hG⟩}}
 {obtain ⟨h4,ha,hs⟩:=z5 hb j9 hv
  exact ⟨ball p (h4/4),qb p h4,[],xOb,xBs (by positivity),
   fun x hx=>qj ha (xBc hx),hs,
   fun _ h=>by simp at h⟩}
lemma q0v {n d:ℕ} (hd:2 ≤ d)
  (k3:∀ d':ℕ,1 ≤ d'->d' < d->Q7 n d')
  {R:ℝ} (hR:0 < R)
  {J:Finset ℕ} (hJ:∀ j∈J,2 ≤ j/\j ≤ d)
  (β:Fin n->ℕ) (δ:ℕ->Fin n->ℕ)
  (v:ℕ->(Fin n->ℂ)->ℂ)
  (jF:∀ j∈J,Q0 (v j) (ball 0 R))
  {φ:(Fin (n+1)->ℝ)->ℝ}
  (q1o:XCd ℝ (⊤ : ℕ∞) φ) (q1n:xTs φ⊆ball 0 R)
  {h2:Fin n} (kw:1 ≤ β h2) :
  let h5:=q4 (0:Fin (n+1)) h2.succ;let hK:=q1 h5 ⁻¹' ball 0 R;let k0:(Fin (n+1)->ℝ)->ℝ:=fun z=>qy (z h2.succ)*φ (q1 h5 z)
  let hL:(Fin (n+1)->ℂ)->ℂ:=fun z =>
   1 + ∑ j∈J,
    z 0^(j*(β h2-1)+δ j h2)*z h2.succ^(j*β h2+δ j h2) *
     (∏ r∈xUv.erase h2,z r.succ^(j*β r+δ j r)) *
     v j (xUp (z∘xSu) h2 (z 0*z h2.succ))
  ∃ ds_B:List (Q4 (n+1)),
   Q3 hK (q5 (n+1)) k0 ds_B ∧
   ∀ c∈ds_B,Q2 (hL∘c.π) c.r/\∀ i:Fin (n+1),Q2 (fun z=>c.π z i) c.r:=by
 intro h5 hK k0 hL;have hM:h2.succ≠(0:Fin (n+1)):=xSn h2;obtain ⟨h8,jy,hN,jh⟩:=zK hM.symm hR q1o q1n
 let Q:(Fin (n+1)->ℂ)->ℂ:=fun z =>
  z 0^d + ∑ j∈J,q14 (j•β+δ j) (z∘xSu)*v j (z∘xSu)*z 0^(d-j)
 have k8:Q0 Q (ball 0 R):=by
  have k1:Q1 (fun z:Fin (n+1)->ℂ=>z∘xSu) (ball 0 R) (ball 0 R) :=
   Q1.pi (fun r=>Q0.q16 r.succ _) fun x hx=>by
    rw[mB0 hR] at hx ⊢;intro r;simpa[q0] using hx r.succ
  refine ((Q0.q16 0 _).pow d).add (Q0.finsetSum J fun j hj => ?_)
  exact (((Q0.q14 (j•β+δ j) _).mul (jF j hj)).comp k1).mul
   ((Q0.q16 0 _).pow (d-j))
 have je:∀ z:Fin (n+1)->ℂ,Q (h5 z)=z 0^d*hL z:=by
  intro z
  have h0:h5 z 0=z 0:=by simp[h5,q4,xUn hM.symm]
  have jk:h5 z∘xSu=xUp (z∘xSu) h2 (z 0*z h2.succ):=by
   ext r
   by_cases hr:r=h2
   {subst hr;simp[h5,q4]}
   {simp[h5,q4,xUn (fun h=>hr (Fin.succ_injective _ h)),xUn hr]}
  simp only[Q,hL,h0,jk,mul_add,mul_one,Finset.mul_sum];congr 1;refine xSc rfl fun j hj => ?_
  have kx:=(hJ j hj).2
  have kA:q14 (j•β+δ j) (xUp (z∘xSu) h2 (z 0*z h2.succ)) =
    z 0^(j*β h2+δ j h2)*z h2.succ^(j*β h2+δ j h2) *
     (∏ r∈xUv.erase h2,z r.succ^(j*β r+δ j r)):=by
   unfold q14;rw[← xMp _ _ (xFu h2),xUs,mul_pow];congr 1
   refine xPc rfl fun r hr=>by
    simp[xUn (xNe hr)]
  rw[kA]
  have kh:d+(j*(β h2-1)+δ j h2)=(j*β h2+δ j h2)+(d-j):=by
   have:=Nat.mul_sub_left_distrib j (β h2) 1;have:=Nat.le_mul_of_pos_right j (by omega:0 < β h2);omega
  calc z 0^(j*β h2+δ j h2)*z h2.succ^(j*β h2+δ j h2) *
        (∏ r∈xUv.erase h2,z r.succ^(j*β r+δ j r)) *
        v j (xUp (z∘xSu) h2 (z 0*z h2.succ))*z 0^(d-j)
      = (z 0^(j*β h2+δ j h2)*z 0^(d-j)) *
        (z h2.succ^(j*β h2+δ j h2)*(∏ r∈xUv.erase h2,z r.succ^(j*β r+δ j r)) *
          v j (xUp (z∘xSu) h2 (z 0*z h2.succ))):=by ring
    _=z 0^d*(z 0^(j*(β h2-1)+δ j h2)*z h2.succ^(j*β h2+δ j h2)*(∏ r∈xUv.erase h2,z r.succ^(j*β r+δ j r)) *
        v j (xUp (z∘xSu) h2 (z 0*z h2.succ))):=by
        rw[← pow_add,← kh,pow_add];ring
 have hH:Q1 h5 hK (ball 0 R):=qv
 have jv:Q0 hL hK:=by
  have jt:Q1 (fun z:Fin (n+1)->ℂ =>
    xUp (z∘xSu) h2 (z 0*z h2.succ)) hK (ball 0 R):=by
   refine Q1.pi (fun r => ?_) fun x hx => ?_
   {by_cases hr:r=h2
    {subst hr;simp only[xUs];exact (Q0.q16 0 _).mul (Q0.q16 r.succ _)}
    {simp only[xUn hr];exact Q0.q16 r.succ _}}
   {have kG:q1 h5 x∈ball 0 R:=hx;rw[mB0 hR] at kG ⊢;intro r;have:=kG r.succ
    by_cases hr:r=h2
    {subst hr;simpa[h5,q4,q1,q0] using this}
    {simpa[h5,q4,q1,q0,xUn (fun h=>hr (Fin.succ_injective _ h)),xUn hr] using this}}
  refine (Q0.q15 1 _).add (Q0.finsetSum J fun j hj => ?_)
  exact ((((Q0.q16 0 _).pow _).mul ((Q0.q16 h2.succ _).pow _)).mul (Q0.finsetProd _ fun r _=>(Q0.q16 r.succ _).pow _)).mul
   ((jF j hj).comp jt)
 refine Q3.glue jy hN jh
  (fun c=>Q2 (hL∘c.π) c.r/\∀ i:Fin (n+1),Q2 (fun z=>c.π z i) c.r)
  (fun c₁ c₂ hr hπ _ h=>by rwa[← hr,← hπ]) ?_
 intro p hp;have hY:p∈hK:=hN hp
 by_cases jg:p∈qk (n+1)
 {by_cases jU:hL (q0 p)=0
  {have hg:0 < p h2.succ:=by
    by_contra kx;have h0:p h2.succ=0:=le_antisymm (not_lt.mp kx) (jg h2.succ)
    have jp : ∑ j∈J,
      q0 p 0^(j*(β h2-1)+δ j h2)*q0 p h2.succ^(j*β h2+δ j h2) *
       (∏ r∈xUv.erase h2,q0 p r.succ^(j*β r+δ j r)) *
       v j (xUp (q0 p∘xSu) h2 (q0 p 0*q0 p h2.succ))=0 :=
     xSz fun j hj=>by
      have kD:=(hJ j hj).1
      have ja:j*β h2+δ j h2≠0:=by nlinarith
      simp[q0,h0,zero_pow ja]
    have h1:hL (q0 p)=1:=by simp[hL,jp]
    rw[h1] at jU;exact one_ne_zero jU
   by_cases jJ:0 < p 0
   ·
    let q':Fin (n+1)->ℝ:=q1 h5 p
    have hU:q' 0=p 0:=by simp[q',h5,qd,xUn hM.symm]
    have jb:q' h2.succ=p 0*p h2.succ:=by simp[q',h5,qd]
    have kk:q'∈ball (0:Fin (n+1)->ℝ) R:=hY
    have kF:Q (q0 q')=0:=by
     have h1:=je (q0 p);rw[hH.eq_realEmb hY] at h1;rw[h1,jU,mul_zero]
    let Γ:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun u =>
     xUp (q0 q'+u) h2.succ ((q0 q' h2.succ+u h2.succ)/(q0 q' 0+u 0))
    let h3:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun z=>h5 z-q0 q'
    obtain ⟨jH,jV,jO⟩:=xOi.mp xOb q' kk;obtain ⟨kb,jY,hT⟩:=xOi.mp h8 p hY
    have jC:ContinuousAt (q1 Γ) 0:=by
     have jx:Q1 Γ (ball 0 (p 0/2)) univ:=by
      refine Q1.pi (fun i => ?_) fun _ _=>trivial
      by_cases hi:i=h2.succ
      {subst hi;simp only[xUs]
       exact ((Q0.q15 (q' h2.succ) _).add (Q0.q16 h2.succ _)).div
        ((Q0.q15 (q' 0) _).add (Q0.q16 0 _)) fun x hx=>by
         rw[mB0 (half_pos jJ)] at hx
         have h0 : |x 0| < p 0/2:=by simpa using hx 0
         have q17:0 < q' 0+x 0:=by linarith [(abs_lt.mp h0).1,hU]
         simpa[q0] using ofReal_ne_zero.mpr q17.ne'}
      {simp only[xUn hi];exact (Q0.q15 (q' i) _).add (Q0.q16 i _)}
     exact jx.q18.continuousAt (xOb.mem_nhds (xBs (half_pos jJ)))
    have jD:q1 Γ 0=p:=by
     ext i
     by_cases hi:i=h2.succ
     {subst hi;simp[q1,Γ,q0,hU,jb,jJ.ne']}
     {simp[q1,Γ,q0,xUn hi,q',h5,qd]}
    obtain ⟨jw,jQ,ji⟩:=Metric.continuousAt_iff.mp jC kb jY
    have hX:0 < q' h2.succ:=by rw[jb];exact mul_pos jJ hg
    set h4:ℝ:=min (min jH jw) (min (p 0/2) (q' h2.succ/2));have h6:0 < h4:=lt_min (lt_min jV jQ) (lt_min (half_pos jJ) (half_pos hX));have jG:h4 ≤ p 0/2:=(xMr0 _ _).trans (xMl _ _);have ju:h4 ≤ q' h2.succ/2:=(xMr0 _ _).trans (xMr0 _ _);have hG:h4 ≤ jH:=(xMl _ _).trans (xMl _ _);have hE:h4 ≤ jw:=(xMl _ _).trans (xMr0 _ _)
    have hQ:Q1 Γ (ball 0 h4) hK:=by
     refine Q1.pi (fun i => ?_) fun x hx => ?_
     {by_cases hi:i=h2.succ
      {subst hi;simp only[xUs]
       exact ((Q0.q15 (q' h2.succ) _).add (Q0.q16 h2.succ _)).div
        ((Q0.q15 (q' 0) _).add (Q0.q16 0 _)) fun x hx=>by
         rw[mB0 h6] at hx
         have h0 : |x 0| < h4:=by simpa using hx 0
         have q17:0 < q' 0+x 0:=by linarith [(abs_lt.mp h0).1,hU]
         simpa[q0] using ofReal_ne_zero.mpr q17.ne'}
      {simp only[xUn hi];exact (Q0.q15 (q' i) _).add (Q0.q16 i _)}}
     {have ky:dist x 0 < jw:=lt_of_lt_of_le (xMb.mp hx) hE;exact hT (by have:=ji ky;rwa[jD] at this)}
    let jz:Set (Fin (n+1)->ℝ):={z∈hK | 0 < z 0/\q1 h3 z∈ball 0 h4}
    have h7:Q1 h3 hK univ :=
     Q1.pi (fun i=>((Q0.q16 i _).comp hH).sub (Q0.q15 (q' i) _)) fun _ _=>trivial
    have hV:IsOpen jz:=by
     rw[isOpen_iff_mem_nhds];intro z ⟨hzΩ,hz0,hzinv⟩;exact Filter.inter_mem (h8.mem_nhds hzΩ) (Filter.inter_mem ((isOpen_lt xCc (xCa 0)).mem_nhds hz0) ((h7.q18.continuousAt (h8.mem_nhds hzΩ)).preimage_mem_nhds (xOb.mem_nhds hzinv)))
    have hm:q1 h3 p=0:=by
     ext i;change (h5 (q0 p) i-q0 q' i).re=0;rw[hH.eq_realEmb hY];simp[q',q0]
    have k9:p∈jz:=⟨hY,jJ,by rw[hm];exact xBs h6⟩
    have jd:∀ u:Fin (n+1)->ℂ,q0 q' 0+u 0≠0->h5 (Γ u)=q0 q'+u:=by
     intro u ko;ext i
     by_cases hi:i=h2.succ
     {subst hi;simp only[h5,q4,xUs,Γ,xUn hM.symm];exact mul_div_cancel₀ _ ko}
     {simp[h5,q4,Γ,xUn hi]}
    have jc:∀ u∈ball (0:Fin (n+1)->ℝ) h4,q1 h3 (q1 Γ u)=u:=by
     intro u hu;rw[← qp hQ hu]
     have ko:q0 q' 0+q0 u 0≠0:=by
      rw[mB0 h6] at hu
      have h0 : |u 0| < h4:=by simpa using hu 0
      have q17:0 < q' 0+u 0:=by linarith [(abs_lt.mp h0).1,hU]
      simpa[q0] using ofReal_ne_zero.mpr q17.ne'
     ext i;simp[q1,h3,jd _ ko,q0]
    have j4:∀ z∈jz,q1 Γ (q1 h3 z)=z:=by
     intro z ⟨hzΩ,hz0,hzinv⟩;rw[← qp (h7.mono (fun _ (h:_∈jz)=>h.1) Subset.rfl) ⟨hzΩ,hz0,hzinv⟩];ext i
     have kr:q0 z 0≠0:=by simpa[q0] using ofReal_ne_zero.mpr hz0.ne'
     have ks:h5 (q0 z) 0=q0 z 0:=by
      simp[h5,q4,xUn hM.symm]
     by_cases hi:i=h2.succ
     {subst hi;simp only[q1,xCd,Γ,h3,xUs,xPb,add_sub_cancel,ks]
      have kj:h5 (q0 z) h2.succ=q0 z 0*q0 z h2.succ:=by
       simp[h5,q4]
      rw[kj,mul_div_cancel_left₀ _ kr];simp[q0]}
     {simp[q1,Γ,h3,xUn hi,h5,q4,q0]}
    have jK:Q1 Γ (ball 0 h4) jz:=by
     refine ⟨hQ.1,hQ.2.1,fun u hu=>⟨hQ.2.2 u hu,?_,?_⟩⟩
     {rw[mB0 h6] at hu
      have h0 : |u 0| < h4:=by simpa using hu 0
      simp only[q1,Γ,xUn hM.symm,xPa,q0,add_re,ofReal_re];linarith [(abs_lt.mp h0).1,hU]}
     {rwa[jc u hu]}
    have jj:Q1 h3 jz (ball 0 h4) :=
     ⟨fun z hz=>h7.1 z hz.1,fun z hz=>h7.2.1 z hz.1,fun _ hz=>hz.2.2⟩
    let h9:(Fin (n+1)->ℂ)->ℂ:=fun u=>Q (q0 q'+u)
    have j8:Q1 (fun u=>q0 q'+u) (ball 0 h4) (ball 0 R) :=
     (zA q' h6).1.mono Subset.rfl ((xBb hG).trans jO)
    have jW:Q0 h9 (ball 0 h4):=k8.comp j8
    have hC:(fun t:ℂ=>h9 (xCn t 0)) =
      fun t=>((q' 0:ℂ)+t)^d + ∑ j∈J,
       (q14 (j•β+δ j) (q0 (q'∘xSu))*v j (q0 (q'∘xSu)))*((q' 0:ℂ)+t)^(d-j):=by
     ext t
     have jk:(q0 q'+xCn t 0)∘xSu=q0 (q'∘xSu):=by ext r;simp[q0]
     simp only[h9,Q];rw[jk];simp[q0]
    have hS:analyticOrderAt (fun t:ℂ=>h9 (xCn t 0)) 0 < d:=by
     rw[hC]
     have jP:XAa ℂ (fun w:ℂ=>w^d + ∑ j∈J,(q14 (j•β+δ j) (q0 (q'∘xSu))*v j (q0 (q'∘xSu)))*w^(d-j)) (q' 0:ℂ) :=
      (xAi.pow d).add (xAs J fun j _=>xAc.mul (xAi.pow (d-j)))
     rw[zi jP]
     exact z6 hd hJ _
      (ofReal_ne_zero.mpr (by rw[hU];exact jJ.ne'))
    have hl:XAa ℂ (fun t:ℂ=>h9 (xCn t 0)) 0:=by
     rw[hC];exact ((xAc.add xAi).pow d).add (xAs J fun j _=>xAc.mul ((xAc.add xAi).pow (d-j)))
    have hw:h9 (xCn 0 0)=0:=by
     have:q0 q'+(xCn (0:ℂ) (0:Fin n->ℂ):Fin (n+1)->ℂ)=q0 q':=by
      ext i;refine xCs (by simp) (fun r=>by simp) i
     simp[h9,this,kF]
    obtain ⟨d',jX,jr,hP⟩:=qG hl hw hS;let ki:(Fin n->ℂ)->ℂ:=fun w => ∏ r:Fin n,((q' r.succ:ℂ)+w r)
    have jq:Q0 ki (ball 0 h4) :=
     Q0.finsetProd xUv fun r _ =>
      (Q0.q15 (q' r.succ) _).add (Q0.q16 r _)
    obtain ⟨kf,j2,_,jR,hf,hb⟩ :=
     k3 d' jX jr h6 jW hP jq (qJ (q'∘xSu))
    obtain ⟨hF,ht,_,jS,hq,j9⟩ :=
     qB xOb hV jK jj jc j4 k9 hm j2 hf
    have hB:∀ c∈jS,Q2 (hL∘c.π) c.r/\∀ i:Fin (n+1),Q2 (fun z=>c.π z i) c.r:=by
     intro c hc;obtain ⟨c₀,hs,hn,hk⟩:=j9 c hc;have he:=hq.q19 c hc;have ha:=hf.q19 c₀ hs
     have hO:∀ y∈ball (0:Fin (n+1)->ℝ) c.r,c.π (q0 y) 0≠0:=fun y hy=>by
      have j0:=he.2.2 y hy;have q17:0 < (c.π (q0 y) 0).re:=j0.2.1;intro h0;rw[h0,zero_re] at q17;linarith
     have jB:Q2 (fun z=>c.π z 0) c.r :=
      Q2.of_ne_zero ((Q0.q16 0 jz).comp he) hO
     have jA:Q2 (hL∘c.π) c.r:=by
      have kv:Q2 (h9∘c₀.π) c.r:=by rw[hn];exact (hb c₀ hs).1
      obtain ⟨α,kc,jo,jl,jm⟩:=kv
      have jn:Q0 (fun z=>c.π z 0^d) (ball 0 c.r) :=
       ((Q0.q16 0 jz).comp he).pow d
      refine ⟨α,fun z=>kc z/c.π z 0^d,jo.div jn fun y hy=>pow_ne_zero d (hO y hy),fun y hy=>div_ne_zero (jl y hy) (pow_ne_zero d (hO y hy)),fun y hy => ?_⟩;have jL:=je (c.π (q0 y))
      have hh:y∈ball 0 c₀.r:=by rwa[← hn]
      have jZ:q0 q' 0+c₀.π (q0 y) 0≠0:=by
       have j0:=ha.2.2 y hh;rw[mB0 h6] at j0
       have h0 : |q1 c₀.π y 0| < h4:=by simpa using j0 0
       have q17:0 < q' 0+q1 c₀.π y 0:=by linarith [(abs_lt.mp h0).1,hU]
       have ka:(q0 q' 0+c₀.π (q0 y) 0).re=q' 0+q1 c₀.π y 0:=by
        simp[q1,q0]
       intro h0';rw[h0',zero_re] at ka;linarith
      have jM:h5 (c.π (q0 y))=q0 q'+c₀.π (q0 y):=by
       rw[hk];exact jd _ jZ
      rw[jM] at jL
      have k6:Q (q0 q'+c₀.π (q0 y))=q14 α (q0 y)*kc (q0 y) :=
       jm y hy
      rw[k6] at jL;have kB:=pow_ne_zero d (hO y hy);dsimp only[xCd];rw[← mul_div_assoc];exact (eq_div_iff_mul_eq kB).mpr (by linear_combination jL.symm)
     refine ⟨jA,fun i => ?_⟩;refine xCs jB (fun r => ?_) i
     by_cases hr:r=h2
     {rw[hr];refine Q2.of_ne_zero ((Q0.q16 h2.succ jz).comp he) fun y hy => ?_
      have hh:y∈ball 0 c₀.r:=by rwa[← hn]
      have j0:=ha.2.2 y hh;rw[mB0 h6] at j0
      have h0 : |q1 c₀.π y 0| < h4:=by simpa using j0 0
      have kE : |q1 c₀.π y h2.succ| < h4:=by simpa using j0 h2.succ
      have kd:0 < q' 0+q1 c₀.π y 0:=by linarith [(abs_lt.mp h0).1,hU]
      have k5:0 < q' h2.succ+q1 c₀.π y h2.succ:=by linarith [(abs_lt.mp kE).1]
      change c.π (q0 y) h2.succ≠0;rw[hk,xCd];simp only[Γ,xUs];refine div_ne_zero ?_ ?_
      {intro h0';have km:=congrArg Complex.re h0';dsimp only[q1] at k5;simp[q0] at km;linarith}
      {intro h0';have km:=congrArg Complex.re h0';dsimp only[q1] at kd;simp[q0] at km;linarith}}
     {have j3:Q2 (fun z => ∏ j:Fin n,((q' j.succ:ℂ)+c₀.π z j.succ)) c.r:=by
       have:=(hb c₀ hs).2;rwa[hn]
      have kt:=Q2.q1c xUv c.hr
       (fun j _=>(Q0.q15 (q' j.succ) _).add
        ((Q0.q16 j.succ _).comp (ha.mono (by rw[hn]) Subset.rfl)))
       j3 r (xFu r)
      have heq_r:(fun z=>c.π z r.succ)=fun z=>(q' r.succ:ℂ)+c₀.π z r.succ:=by
       ext z;simp[hk,Γ,xUn (fun h=>hr (Fin.succ_injective _ h)),q0]
      rwa[heq_r]}
    obtain ⟨j7,hA,hv⟩ :=
     qQ hV hq fun c hc=>(hB c hc).2
    exact ⟨ball p (hF/4),qb p hF,j7,xOb,xBs (by positivity),
     fun x hx=>qj ht (xBc hx),
     hv.q1i (fun _ h=>h.1),fun c hc=>hB c (hA c hc)⟩
   ·
    have j6:p 0=0:=le_antisymm (not_lt.mp jJ) (jg 0)
    have ho:β h2=1:=by
     by_contra k4
     have kC:2 ≤ β h2:=by omega
     have jp : ∑ j∈J,
       q0 p 0^(j*(β h2-1)+δ j h2)*q0 p h2.succ^(j*β h2+δ j h2) *
        (∏ r∈xUv.erase h2,q0 p r.succ^(j*β r+δ j r)) *
        v j (xUp (q0 p∘xSu) h2 (q0 p 0*q0 p h2.succ))=0 :=
      xSz fun j hj=>by
       have kD:=(hJ j hj).1
       have ja:j*(β h2-1)+δ j h2≠0:=by
        have:1 ≤ β h2-1:=by omega
        nlinarith
       simp[q0,j6,zero_pow ja]
     have h1:hL (q0 p)=1:=by simp[hL,jp]
     rw[h1] at jU;exact one_ne_zero jU
    obtain ⟨ε,kz,hT⟩:=xOi.mp h8 p hY;set h4:ℝ:=min ε (p h2.succ/2);have h6:0 < h4:=lt_min kz (half_pos hg);have hD:ball p h4⊆hK:=(xBb (xMl _ _)).trans hT;let Γ:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun u=>q0 p+zg h2.succ u
    let h3:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun z=>zg h2.succ (z-q0 p)
    have jf:Q1 Γ (ball 0 h4) (ball p h4) :=
     Q1.pi (fun i=>(Q0.q15 (p i) _).add
      (Q0.q16 (Equiv.swap 0 h2.succ i) _)) fun u hu=>by
      rw[mB0 h6] at hu;rw[xMb,xDn,xPlt h6];intro i;simpa[zg,q0] using hu (Equiv.swap 0 h2.succ i)
    have j5:Q1 h3 (ball p h4) (ball 0 h4) :=
     Q1.pi (fun i=>(Q0.q16 (Equiv.swap 0 h2.succ i) _).sub
      (Q0.q15 (p (Equiv.swap 0 h2.succ i)) _)) fun z hz=>by
      rw[xMb,xDn,xPlt h6] at hz;rw[mB0 h6];intro i;simpa[zg,q0] using hz (Equiv.swap 0 h2.succ i)
    have jc:∀ u∈ball (0:Fin (n+1)->ℝ) h4,q1 h3 (q1 Γ u)=u:=fun u _=>by
     ext i;simp[q1,Γ,h3,zg,q0]
    have j4:∀ z∈ball p h4,q1 Γ (q1 h3 z)=z:=fun z _=>by
     ext i;simp[q1,Γ,h3,zg,q0]
    have hm:q1 h3 p=0:=by ext i;simp[q1,h3,zg,q0]
    have js:Q0 (hL∘Γ) (ball 0 h4):=(jv.mono hD).comp jf;let J':Finset ℕ:=J.filter fun j=>δ j h2=0
    let kg:ℕ->ℂ:=fun j =>
     (∏ r∈xUv.erase h2,(p r.succ:ℂ)^(j*β r+δ j r)) *
      v j (xUp (q0 (p∘xSu)) h2 0)
    have hC:(fun t:ℂ=>(hL∘Γ) (xCn t 0)) =
      fun t=>1 + ∑ j∈J',kg j*((p h2.succ:ℂ)+t)^j:=by
     ext t
     have jD:Γ (xCn t 0) 0=0:=by
      simp[Γ,zg,q0,j6,Equiv.swap_apply_left]
     have jE:Γ (xCn t 0) h2.succ=(p h2.succ:ℂ)+t:=by
      simp[Γ,zg,q0,Equiv.swap_apply_right]
     have hZ:∀ r:Fin n,r≠h2->Γ (xCn t 0) r.succ=(p r.succ:ℂ):=by
      intro r hr;have k4:r.succ≠(0:Fin (n+1)):=xSn r;have ku:r.succ≠h2.succ:=fun h=>hr (Fin.succ_injective _ h)
      simp[Γ,zg,q0,Equiv.swap_apply_of_ne_of_ne k4 ku]
     have kq:xUp (Γ (xCn t 0)∘xSu) h2
       (Γ (xCn t 0) 0*Γ (xCn t 0) h2.succ) =
       xUp (q0 (p∘xSu)) h2 0:=by
      ext r
      by_cases hr:r=h2
      {subst hr;simp[jD]}
      {simp[xUn hr,hZ r hr,q0]}
     rw[xCd];dsimp only[hL];rw[kq,jD,jE];congr 1;rw[← xSb (xFs (fun j=>δ j h2=0) J)]
     {refine xSc rfl fun j hj => ?_
      have kp:δ j h2=0:=(xMf.mp hj).2
      have k2 : ∏ r∈xUv.erase h2,Γ (xCn t 0) r.succ^(j*β r+δ j r) =
        ∏ r∈xUv.erase h2,(p r.succ:ℂ)^(j*β r+δ j r) :=
       xPc rfl fun r hr=>by rw[hZ r (xNe hr)]
      rw[k2,ho,kp];simp only[Nat.sub_self,mul_zero,mul_one,add_zero,pow_zero,one_mul,kg];ring}
     {intro j hj k7
      have ke:δ j h2≠0:=by
       simp only[xMf,hj,true_and] at k7;exact k7
      rw[ho,Nat.sub_self,mul_zero,zero_add,zero_pow ke];ring}
    have hS:analyticOrderAt (fun t:ℂ=>(hL∘Γ) (xCn t 0)) 0 < d:=by
     rw[hC]
     have jP:XAa ℂ (fun w:ℂ=>1 + ∑ j∈J',kg j*w^j) (p h2.succ:ℂ) :=
      xAc.add (xAs J' fun j _=>xAc.mul (xAi.pow j))
     rw[zi jP]
     exact zN hd (fun j hj=>hJ j (xMf.mp hj).1) kg
      (ofReal_ne_zero.mpr hg.ne')
    have hl:XAa ℂ (fun t:ℂ=>(hL∘Γ) (xCn t 0)) 0:=by
     rw[hC];exact xAc.add (xAs J' fun j _=>xAc.mul ((xAc.add xAi).pow j))
    have hw:(hL∘Γ) (xCn 0 0)=0:=by
     have jN:(xCn (0:ℂ) (0:Fin n->ℂ):Fin (n+1)->ℂ)=0:=by
      ext k;refine xCs rfl (fun _=>rfl) k
     have h0:Γ (xCn 0 0)=q0 p:=by
      ext i;simp[Γ,zg,jN]
     simp[h0,jU]
    obtain ⟨d',jX,jr,hP⟩:=qG hl hw hS;let hI:Fin n->ℝ:=xUp (p∘xSu) h2 0;let ki:(Fin n->ℂ)->ℂ:=fun w => ∏ r:Fin n,((hI r:ℂ)+w r)
    have jq:Q0 ki (ball 0 h4) :=
     Q0.finsetProd xUv fun r _ =>
      (Q0.q15 (hI r) _).add (Q0.q16 r _)
    obtain ⟨kf,j2,_,jR,hf,hb⟩ :=
     k3 d' jX jr h6 js hP jq (qJ hI)
    obtain ⟨hF,ht,_,jS,hq,j9⟩ :=
     qB xOb xOb jf j5 jc j4
      (xBs h6) hm j2 hf
    have hB:∀ c∈jS,Q2 (hL∘c.π) c.r/\∀ i:Fin (n+1),Q2 (fun z=>c.π z i) c.r:=by
     intro c hc;obtain ⟨c₀,hs,hn,hk⟩:=j9 c hc;have he:=hq.q19 c hc;have ha:=hf.q19 c₀ hs
     have j3:Q2 (fun z => ∏ r:Fin n,((hI r:ℂ)+c₀.π z r.succ)) c.r:=by
      have:=(hb c₀ hs).2;rwa[hn]
     have hW:∀ r:Fin n,Q2 (fun z=>(hI r:ℂ)+c₀.π z r.succ) c.r:=fun r =>
      Q2.q1c xUv c.hr
       (fun j _=>(Q0.q15 (hI j) _).add
        ((Q0.q16 j.succ _).comp (ha.mono (by rw[hn]) Subset.rfl)))
       j3 r (xFu r)
     refine ⟨by have:=(hb c₀ hs).1;rwa[hn,hk,← Function.comp_assoc],fun i => ?_⟩;refine xCs ?_ (fun r => ?_) i
     {have ka:(fun z=>c.π z 0)=fun z=>(hI h2:ℂ)+c₀.π z h2.succ:=by
       ext z;simp[hk,Γ,zg,hI,j6,q0,Equiv.swap_apply_left]
      rw[ka];exact hW h2}
     {by_cases hr:r=h2
      {rw[hr];refine Q2.of_ne_zero ((Q0.q16 h2.succ (ball p h4)).comp he) fun y hy => ?_
       have jI:=xMb.mp (he.2.2 y hy);rw[xDn,xPlt h6] at jI;have h0:=jI h2.succ;rw[xPb,xRa] at h0
       have q17:0 < q1 c.π y h2.succ:=by
        linarith [(abs_lt.mp h0).1,xMr0 ε (p h2.succ/2)]
       change c.π (q0 y) h2.succ≠0;rw[he.eq_realEmb hy];exact ofReal_ne_zero.mpr q17.ne'}
      {have hi:r.succ≠h2.succ:=fun h=>hr (Fin.succ_injective _ h)
       have ka:(fun z=>c.π z r.succ)=fun z=>(hI r:ℂ)+c₀.π z r.succ:=by
        ext z;simp[hk,Γ,zg,hI,xUn hr,q0,Equiv.swap_apply_of_ne_of_ne (xSn r) hi]
       rw[ka];exact hW r}}
    obtain ⟨j7,hA,hv⟩ :=
     qQ xOb hq fun c hc=>(hB c hc).2
    exact ⟨ball p (hF/4),qb p hF,j7,xOb,xBs (by positivity),
     fun x hx=>qj ht (xBc hx),
     hv.q1i hD,fun c hc=>hB c (hA c hc)⟩}
  {obtain ⟨hF,ht,_,kn,j1,jT⟩:=z3 h8 jg hY jv jU
   exact ⟨ball p (hF/4),qb p hF,kn,xOb,xBs (by positivity),
    fun x hx=>qj ht (xBc hx),j1,jT⟩}}
 {obtain ⟨hF,ht,j1⟩:=z5 h8 hY jg
  exact ⟨ball p (hF/4),qb p hF,[],xOb,xBs (by positivity),
   fun x hx=>qj ht (xBc hx),j1,
   fun _ h=>by simp at h⟩}
lemma q0w {n d:ℕ} (hd:2 ≤ d)
  (hF:∀ d':ℕ,1 ≤ d'->d' < d->Q7 n d') :
  ∀ m:ℕ,Qc n d m:=by
 intro m
 induction m using Nat.strongRecOn with
 | ind m ih_β =>
  intro R hR J hJ j7 hx β h9 δ he v hl hy φ q1o q1n Q
  cases m with
  | zero =>
   have j2:β=0:=funext fun r =>
    Nat.eq_zero_of_le_zero ((xSl (f:=β) (fun _ _=>Nat.zero_le _) (xFu r)).trans h9.le)
   subst j2;dsimp only[Q]
   simpa only[smul_zero,zero_add] using
    q0L hd hF hR hJ hx δ he v hl hy q1o q1n
  | succ m' =>
   have h6:XHc φ:=q3 q1n
   have hk:∃ h1:Fin n,1 ≤ β h1:=by
    by_contra hall;push Not at hall
    have h0 : ∑ r:Fin n,β r=0:=xSz fun r _=>by have:=hall r;omega
    omega
   obtain ⟨h1,hC⟩:=hk;have hD:h1.succ≠(0:Fin (n+1)):=xSn h1;let h4:=q4 h1.succ (0:Fin (n+1));let hG:=q1 h4 ⁻¹' ball 0 R;let j4:(Fin (n+1)->ℝ)->ℝ:=fun z=>qy (z 0)*φ (q1 h4 z)
   let ja:Fin n->ℕ:=xUp β h1 (β h1-1)
   let hW:(Fin (n+1)->ℂ)->ℂ:=fun z =>
    z 0^d + ∑ j∈J,q14 (j•ja+δ j) (z∘xSu)*v j (z∘xSu)*z 0^(d-j)
   have ha:IsOpen hG:=xOb.preimage (qs h1.succ 0)
   obtain ⟨j8,hP,h7⟩ :=
    q0t hd hF ih_β hR hJ hx β h9 δ he v hl hy q1o q1n hC
   have hw:∀ z:Fin (n+1)->ℂ,Q (h4 z)=z h1.succ^d*hW z:=by
    intro z
    have hf:h4 z∘xSu=z∘xSu:=by
     ext r;simp[h4,q4]
    have h0:h4 z 0=z h1.succ*z 0:=by simp[h4,q4]
    simp only[Q,hW,hf,h0,mul_add,Finset.mul_sum,mul_pow];congr 1;refine xSc rfl fun j hj => ?_
    have j5:=(hJ j hj).2
    have j1:q14 (j•β+δ j) (z∘xSu) =
      z h1.succ^j*q14 (j•ja+δ j) (z∘xSu):=by
     unfold q14;rw[← xMp _ _ (xFu h1),← xMp _ _ (xFu h1)]
     have hE : ∏ r∈xUv.erase h1,(z∘xSu) r^((j•β+δ j) r) =
       ∏ r∈xUv.erase h1,(z∘xSu) r^((j•ja+δ j) r) :=
      xPc rfl fun r hr=>by
       simp[ja,xUn (xNe hr)]
     rw[hE,← mul_assoc];congr 1;simp only[xPa,Pi.smul_apply,smul_eq_mul,Function.comp_apply,ja,xUs];rw[← pow_add];congr 1;have:=Nat.mul_sub_left_distrib j (β h1) 1;have:=Nat.le_mul_of_pos_right j (by omega:0 < β h1);omega
    rw[j1];have hd_add:j+(d-j)=d:=Nat.add_sub_of_le j5
    calc z h1.succ^j*q14 (j•ja+δ j) (z∘xSu)*v j (z∘xSu)*(z h1.succ^(d-j)*z 0^(d-j))
        = (z h1.succ^j*z h1.succ^(d-j))*(q14 (j•ja+δ j) (z∘xSu)*v j (z∘xSu)*z 0^(d-j)):=by ring
      _=z h1.succ^d*(q14 (j•ja+δ j) (z∘xSu)*v j (z∘xSu)*z 0^(d-j)):=by
          rw[← pow_add,hd_add]
   have hm:Q1 h4 hG (ball 0 R):=qv
   have ho:∀ z∈hG∩q5 (n+1),q1 h4 z∈q5 (n+1):=by
    intro z ⟨_,hz⟩ i;rw[qd]
    by_cases hi:i=0
    {subst hi;simp[mul_pos (hz h1.succ) (hz 0)]}
    {simp[xUn hi,hz i]}
   obtain ⟨hY,hQ,hv,hT,hI⟩ :=
    qS ha hm ho (xPi h1.succ 1) hP fun d' j9=>(h7 d' j9).2
   let h3:=q4 (0:Fin (n+1)) h1.succ;let hK:=q1 h3 ⁻¹' ball 0 R;let j0:(Fin (n+1)->ℝ)->ℝ:=fun z=>qy (z h1.succ)*φ (q1 h3 z)
   let hV:(Fin (n+1)->ℂ)->ℂ:=fun z =>
    1 + ∑ j∈J,
     z 0^(j*(β h1-1)+δ j h1)*z h1.succ^(j*β h1+δ j h1) *
      (∏ r∈xUv.erase h1,z r.succ^(j*β r+δ j r)) *
      v j (xUp (z∘xSu) h1 (z 0*z h1.succ))
   have hb:IsOpen hK:=xOb.preimage (qs 0 h1.succ)
   obtain ⟨j6,hH,h8⟩ :=
    q0v hd hF hR hJ β δ v hl q1o q1n hC
   have hu:∀ z:Fin (n+1)->ℂ,Q (h3 z)=z 0^d*hV z:=by
    intro z
    have h0:h3 z 0=z 0:=by simp[h3,q4,xUn hD.symm]
    have hf:h3 z∘xSu=xUp (z∘xSu) h1 (z 0*z h1.succ):=by
     ext r;by_cases hr:r=h1
     {subst hr;simp[h3,q4]}
     {simp[h3,q4,xUn (fun h=>hr (Fin.succ_injective _ h)),xUn hr]}
    simp only[Q,hV,h0,hf,mul_add,mul_one,Finset.mul_sum];congr 1;refine xSc rfl fun j hj => ?_
    have j5:=(hJ j hj).2
    have j1:q14 (j•β+δ j) (xUp (z∘xSu) h1 (z 0*z h1.succ)) =
      z 0^(j*β h1+δ j h1)*z h1.succ^(j*β h1+δ j h1) *
       (∏ r∈xUv.erase h1,z r.succ^(j*β r+δ j r)):=by
     unfold q14;rw[← xMp _ _ (xFu h1),xUs,mul_pow];congr 1
     refine xPc rfl fun r hr=>by simp[xUn (xNe hr)]
    rw[j1]
    have hX:d+(j*(β h1-1)+δ j h1)=(j*β h1+δ j h1)+(d-j):=by
     have:=Nat.mul_sub_left_distrib j (β h1) 1;have:=Nat.le_mul_of_pos_right j (by omega:0 < β h1);omega
    calc z 0^(j*β h1+δ j h1)*z h1.succ^(j*β h1+δ j h1) *
          (∏ r∈xUv.erase h1,z r.succ^(j*β r+δ j r)) *
          v j (xUp (z∘xSu) h1 (z 0*z h1.succ))*z 0^(d-j)
        = (z 0^(j*β h1+δ j h1)*z 0^(d-j)) *
          (z h1.succ^(j*β h1+δ j h1)*(∏ r∈xUv.erase h1,z r.succ^(j*β r+δ j r)) *
            v j (xUp (z∘xSu) h1 (z 0*z h1.succ))):=by ring
      _=z 0^d*(z 0^(j*(β h1-1)+δ j h1)*z h1.succ^(j*β h1+δ j h1)*(∏ r∈xUv.erase h1,z r.succ^(j*β r+δ j r)) *
          v j (xUp (z∘xSu) h1 (z 0*z h1.succ))):=by
          rw[← pow_add,← hX,pow_add];ring
   have hq:Q1 h3 hK (ball 0 R):=qv
   have hp:∀ z∈hK∩q5 (n+1),q1 h3 z∈q5 (n+1):=by
    intro z ⟨_,hz⟩ i;rw[qd]
    by_cases hi:i=h1.succ
    {subst hi;simp[mul_pos (hz 0) (hz h1.succ)]}
    {simp[xUn hi,hz i]}
   obtain ⟨hZ,hO,ht,hN,hL⟩ :=
    qS hb hq hp (xPi 0 1) hH fun d' j9=>(h8 d' j9).2
   refine ⟨hY ++ hZ,⟨q1o,q1n,h6,?_,?_,?_⟩,?_⟩
   {intro c hc;rcases List.mem_append.mp hc with hA | hB
    {exact hv c hA}
    {exact ht c hB}}
   {intro c hc;rcases List.mem_append.mp hc with hA | hB
    {exact hT c hA}
    {exact hN c hB}}
   {intro g hg ⟨M,hM⟩;let f:(Fin (n+1)->ℝ)->ℂ:=fun x=>(φ x:ℝ)•g x
    have hS:IntegrableOn f (q5 (n+1)) volume :=
     qT q1o.continuous h6 hg hM
    have hU:=zy hD f hS;rw[xLa,xLp,← hI g hg ⟨M,hM⟩,← hL g hg ⟨M,hM⟩];change ∫ x in {y:Fin (n+1)->ℝ | ∀ i,0 < y i},f x=_
    rw[hU];refine congrArg₂ (· + ·) ?_ ?_
    {refine xSi (qh (n+1)) fun z _ => ?_
     have hh : ∏ i:Fin (n+1),z i^(xPi h1.succ 1:Fin (n+1)->ℕ) i=z h1.succ:=by
      rw[xPs h1.succ (fun i _ hi=>by rw[xPn0 hi,pow_zero])
       (fun h=>absurd (xFu _) h),xPs0,pow_one]
     rw[hh,show q1 h4 z=xUp z 0 (z h1.succ*z 0) from qd h1.succ 0 z];dsimp[f,j4];push_cast;ring}
    {refine xSi (qh (n+1)) fun z _ => ?_
     have hh : ∏ i:Fin (n+1),z i^(xPi (0:Fin (n+1)) 1:Fin (n+1)->ℕ) i=z 0:=by
      rw[xPs (0:Fin (n+1)) (fun i _ hi=>by rw[xPn0 hi,pow_zero])
       (fun h=>absurd (xFu _) h),xPs0,pow_one]
     rw[hh,show q1 h3 z=xUp z h1.succ (z 0*z h1.succ) from qd 0 h1.succ z];dsimp[f,j0];push_cast;ring}}
   {intro c hc
    rcases List.mem_append.mp hc with hA | hB
    {obtain ⟨d',j9,h5,h2⟩:=hQ c hA;have j3:Q2 (hW∘d'.π) d'.r:=(h7 d' j9).1;have hs:∀ i,Q2 (fun z=>d'.π z i) d'.r:=(h7 d' j9).2;refine ⟨?_,fun i => ?_⟩
     {have hn:Q∘c.π=(fun z=>d'.π z h1.succ^d)*(hW∘d'.π):=by
       ext z;simp[h2,hw]
      rw[h5,hn];exact ((hs h1.succ).pow d).mul j3}
     {by_cases hi:i=0
      {subst hi
       have hn:(fun z=>c.π z 0)=(fun z=>d'.π z h1.succ)*(fun z=>d'.π z 0):=by
        ext z;simp[h2,h4,q4]
       rw[h5,hn];exact (hs h1.succ).mul (hs 0)}
      {have hn:(fun z=>c.π z i)=fun z=>d'.π z i:=by
        ext z;simp[h2,h4,q4,xUn hi]
       rw[h5,hn];exact hs i}}}
    {obtain ⟨d',j9,h5,h2⟩:=hO c hB;have j3:Q2 (hV∘d'.π) d'.r:=(h8 d' j9).1;have hs:∀ i,Q2 (fun z=>d'.π z i) d'.r:=(h8 d' j9).2;refine ⟨?_,fun i => ?_⟩
     {have hn:Q∘c.π=(fun z=>d'.π z 0^d)*(hV∘d'.π):=by
       ext z;simp[h2,hu]
      rw[h5,hn];exact ((hs 0).pow d).mul j3}
     {by_cases hi:i=h1.succ
      {subst hi
       have hn:(fun z=>c.π z h1.succ)=(fun z=>d'.π z 0)*(fun z=>d'.π z h1.succ):=by
        ext z;simp[h2,h3,q4]
       rw[h5,hn];exact (hs 0).mul (hs h1.succ)}
      {have hn:(fun z=>c.π z i)=fun z=>d'.π z i:=by
        ext z;simp[h2,h3,q4,xUn hi]
       rw[h5,hn];exact hs i}}}}
lemma q08 {n d:ℕ} (jB:Qa n)
  (k3:∀ d':ℕ,1 ≤ d'->d' < d->Q7 n d')
  {h9:ℝ} (he:0 < h9) {B:(Fin n->ℂ)->ℂ}
  (hA:Q0 B (ball 0 h9))
  (jO:¬ ∀ᶠ w in 𝓝 (0:Fin n->ℝ),B (q0 w)=0)
  {b:ℕ->(Fin n->ℂ)->ℂ} {J:Finset ℕ} (jV:J.Nonempty)
  (hh:∀ j∈J,2 ≤ j/\j ≤ d)
  (hC:∀ j∈J,Q0 (b j) (ball 0 h9))
  (jY:∀ j∈J,¬ ∀ᶠ w in 𝓝 (0:Fin n->ℝ),b j (q0 w)=0)
  {jb:(Fin (n+1)->ℂ)->ℂ}
  (hK:∀ z:Fin (n+1)->ℂ,z∘xSu∈(q0 '' ball (0:Fin n->ℝ) h9)->jb z=z 0^d + ∑ j∈J,b j (z∘xSu)*z 0^(d-j)) :
  ∃ (hf:ℝ) (_:0 < hf) (j1:List (Q4 (n+1))),
   Q3 (ball 0 h9) univ (qb 0 hf) j1 ∧
   ∀ c∈j1,Q2 (jb∘c.π) c.r/\Q2 (fun z=>B (c.π z∘xSu)) c.r:=by
 obtain ⟨jI,j9⟩:=jV;have j5:J ≠ ∅ := Finset.ne_empty_of_mem j9
 have ke:2 ≤ d:=by have:=hh jI j9;omega
 let jd:(Fin n->ℂ)->ℂ:=fun w=>B w * ∏ j∈J,b j w
 have jP:Q0 jd (ball 0 h9) :=
  hA.mul (Q0.finsetProd J fun j hj=>hC j hj)
 have kv:¬ ∀ᶠ w in 𝓝 (0:Fin n->ℝ),jd (q0 w)=0:=by
  have j7:∀ s:Finset ℕ,(∀ j∈s,Q0 (b j) (ball 0 h9)/\¬ ∀ᶠ w in 𝓝 (0:Fin n->ℝ),b j (q0 w)=0) →
    ¬ ∀ᶠ w in 𝓝 (0:Fin n->ℝ),(∏ j∈s,b j (q0 w))=0:=by
   intro s
   induction s using Finset.induction_on with
   | empty=>intro _ h0;have:=h0.self_of_nhds;simp at this
   | @insert j s hjs ih =>
    intro hs h0;have h1:=hs j (Finset.mem_insert_self j s)
    have h2:Q0 (fun w => ∏ k∈s,b k w) (ball 0 h9) :=
     Q0.finsetProd s fun k hk=>(hs k (xMi hk)).1
    have kx:∀ᶠ w in 𝓝 (0:Fin n->ℝ),b j (q0 w)*(∏ k∈s,b k (q0 w))=0:=by
     filter_upwards [h0] with w hw;simpa[Finset.prod_insert hjs] using hw
    exact zb he h1.1 h2 h1.2 (ih fun k hk=>hs k (xMi hk)) kx
  exact zb he hA (Q0.finsetProd J fun j hj=>hC j hj)
   jO (j7 J fun j hj=>⟨hC j hj,jY j hj⟩)
 obtain ⟨jC,k9,_,k5,j6,jH⟩:=jB he jP kv
 have ha:∀ c∈k5,Q2 (B∘c.π) c.r/\∀ j∈J,Q2 (b j∘c.π) c.r:=by
  intro c hc;have jw:=j6.q19 c hc
  have jJ:=Q2.q1f c.hr (hA.comp jw)
   ((Q0.finsetProd J fun j hj=>hC j hj).comp jw) (jH c hc)
  refine ⟨jJ.1,fun j hj=>Q2.q1c J c.hr (fun k hk=>(hC k hk).comp jw) jJ.2 j hj⟩
 let Fs:List ((Fin n->ℂ)->ℂ):=J.toList.map fun j w=>(b j w)^(Nat.factorial d/j)
 let Es:List ((Fin n->ℂ)->ℂ):=B :: J.toList.map b
 have jE:Fs≠[]:=by
  intro h;exact j5 (Finset.toList_eq_nil.mp (List.map_eq_nil_iff.mp h))
 obtain ⟨jk,h6,jy,jr⟩ :=
  q0p Fs jE Es j6
   (fun c hc F hF=>by
    obtain ⟨j,hj,rfl⟩:=xLm.mp hF
    exact ((ha c hc).2 j (Finset.mem_toList.mp hj)).pow _)
   (fun c hc E hE=>by
    rcases List.mem_cons.mp hE with rfl | hE'
    {exact (ha c hc).1}
    {obtain ⟨j,hj,rfl⟩:=xLm.mp hE'
     exact (ha c hc).2 j (Finset.mem_toList.mp hj)})
 have h7:∀ c∈jk,∃ (c':Q4 n) (h3:ℕ) (β:Fin n->ℕ) (δ:ℕ->Fin n->ℕ)
   (v:ℕ->(Fin n->ℂ)->ℂ),
   h3∈J/\δ h3=0/\c'.r=1 ∧
   Q1 c'.π (ball 0 1) (ball 0 h9) ∧
   Q2 (B∘c'.π) 1 ∧
   (∀ j∈J,Q0 (v j) (ball 0 1)/\(∀ w∈ball (0:Fin n->ℝ) 1,v j (q0 w)≠0)/\(∀ w∈ball (0:Fin n->ℝ) 1,b j (c'.π (q0 w))=q14 (j•β+δ j) (q0 w)*v j (q0 w))) ∧
   (∀ g:(Fin n->ℝ)->ℂ,Measurable g->(∃ M:ℝ,∀ x,‖g x‖ ≤ M) -> ∫ y in q2 c.r,(((∏ i,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y) =
     ∫ u in q2 c'.r,(((∏ i,u i^c'.ν i)*c'.φ u:ℝ):ℂ)*g (q1 c'.π u)):=by
  intro c hc;obtain ⟨kh,hX,hW⟩:=jy c hc;obtain ⟨h3,jn,rfl⟩:=xLm.mp hX;have h4:h3∈J:=Finset.mem_toList.mp jn;have jf:=hh h3 h4
  have je:∀ j∈J,Q2 (b j∘c.π) c.r:=fun j hj =>
   jr c hc (b j) (xLc B (xLm.mpr ⟨j,Finset.mem_toList.mpr hj,rfl⟩))
  choose α_c U_c hUc_ra hUc_ne hUc_eq using fun j (hj:j∈J)=>je j hj
  have jm:∀ j (hj:j∈J) (i:Fin n),j*α_c h3 h4 i ≤ h3*α_c j hj i:=by
   intro j hj i;have k6:=hh j hj
   have k8:=hW (fun w=>(b j w)^(Nat.factorial d/j))
    (xLm.mpr ⟨j,Finset.mem_toList.mpr hj,rfl⟩)
   obtain ⟨k2,ka,ki,kd,jN,jW,jg,jp,jK,jR,k4⟩:=k8
   have hU:∀ (k:ℕ) (hk:k∈J),
     ∀ y∈ball (0:Fin n->ℝ) c.r,
      (b k (c.π (q0 y)))^(Nat.factorial d/k) =
       q14 ((Nat.factorial d/k)•α_c k hk) (q0 y)*(U_c k hk (q0 y))^(Nat.factorial d/k):=by
    intro k hk y hy;have h1:b k (c.π (q0 y))=q14 (α_c k hk) (q0 y)*U_c k hk (q0 y):=hUc_eq k hk y hy;rw[h1,mul_pow,q13]
   have jX:k2=(Nat.factorial d/h3)•α_c h3 h4 :=
    Q2.q1k c.hr jN ((hUc_ra h3 h4).pow _) jg
     (fun y hy=>pow_ne_zero _ (hUc_ne h3 h4 y hy))
     (fun y hy=>(jK y hy).symm.trans (hU h3 h4 y hy))
   have jT:ka=(Nat.factorial d/j)•α_c j hj :=
    Q2.q1k c.hr jW ((hUc_ra j hj).pow _) jp
     (fun y hy=>pow_ne_zero _ (hUc_ne j hj y hy))
     (fun y hy=>(jR y hy).symm.trans (hU j hj y hy))
   have jc:=k4 i;rw[jX,jT] at jc;simp only[Pi.smul_apply,smul_eq_mul] at jc;have jq:h3 ∣ Nat.factorial d:=Nat.dvd_factorial (by omega) jf.2;have k1:j ∣ Nat.factorial d:=Nat.dvd_factorial (by omega) k6.2
   have jQ:j*(h3*(Nat.factorial d/h3*α_c h3 h4 i)) ≤ j*(h3*(Nat.factorial d/j*α_c j hj i)) :=
    Nat.mul_le_mul_left j (Nat.mul_le_mul_left h3 jc)
   have hL:j*(h3*(Nat.factorial d/h3*α_c h3 h4 i))=Nat.factorial d*(j*α_c h3 h4 i):=by
    calc j*(h3*(Nat.factorial d/h3*α_c h3 h4 i))
        = (h3*(Nat.factorial d/h3))*(j*α_c h3 h4 i):=by ring
      _=Nat.factorial d*(j*α_c h3 h4 i):=by rw[Nat.mul_div_cancel' jq]
   have hR:j*(h3*(Nat.factorial d/j*α_c j hj i))=Nat.factorial d*(h3*α_c j hj i):=by
    calc j*(h3*(Nat.factorial d/j*α_c j hj i))
        = (j*(Nat.factorial d/j))*(h3*α_c j hj i):=by ring
      _=Nat.factorial d*(h3*α_c j hj i):=by rw[Nat.mul_div_cancel' k1]
   rw[hL,hR] at jQ;exact Nat.le_of_mul_le_mul_left jQ (Nat.factorial_pos d)
  obtain ⟨c',hN,jt,hb,_,hQ⟩ :=
   q0Y c (h6.q19 c hc) (h6.q17 c hc) (q:=fun _=>h3) (fun _=>by omega)
  have h5:Q1 (qC c.r (fun _:Fin n=>h3)) (ball 0 1) (ball 0 c.r):=by
   refine Q1.pi (fun i=>(Q0.q15 c.r _).mul ((Q0.q16 i _).pow h3)) fun u hu => ?_
   rw[mB0 zero_lt_one] at hu;rw[mB0 c.hr];intro i
   have kj : |u i| < 1:=by simpa using hu i
   have kf : |u i| ^ h3 < 1:=pow_lt_one₀ (abs_nonneg _) kj (by omega)
   have kg:(qC c.r (fun _=>h3) (q0 u) i).re=c.r*u i^h3:=by
    simp[qC,q0,← ofReal_pow,← ofReal_mul]
   rw[kg,xRa,abs_mul,xA0 c.hr,abs_pow];nlinarith [c.hr]
  let β:Fin n->ℕ:=α_c h3 h4;let δ:ℕ->Fin n->ℕ:=fun j i=>if hj:j∈J then h3*α_c j hj i-j*β i else 0
  let v:ℕ->(Fin n->ℂ)->ℂ:=fun j w =>
   if hj:j∈J then ((∏ i:Fin n,c.r^(α_c j hj i):ℝ):ℂ)*U_c j hj (qC c.r (fun _=>h3) w) else 1
  have hH:δ h3=0:=by ext i;simp[δ,h4,β]
  have ko:Q2 (B∘c'.π) 1:=by
   rw[jt,← Function.comp_assoc];refine zl (jr c hc B (xLs ..)) h5 fun i => ?_
   exact ⟨xPi i h3,fun _=>(c.r:ℂ),Q0.q15 c.r _,
    fun _ _=>ofReal_ne_zero.mpr c.hr.ne',fun u _=>by
     simp only[qC,q14];rw[xPs i]
     {simp[mul_comm]}
     {intro k _ hk;simp[xPn0 hk]}
     {intro h;exact absurd (xFu i) h}⟩
  refine ⟨c',h3,β,δ,v,h4,hH,hN,by rwa[hN] at hb,ko,fun j hj => ?_,hQ⟩
  have jo:0 < ∏ i:Fin n,c.r^(α_c j hj i) :=
   xPp fun i _=>pow_pos c.hr _
  refine ⟨by simp only[v,hj,↓reduceDIte];exact (Q0.q15 _ _).mul ((hUc_ra j hj).comp h5),
   fun w hw=>by
    simp only[v,hj,↓reduceDIte];rw[h5.eq_realEmb hw];exact mul_ne_zero (ofReal_ne_zero.mpr jo.ne') (hUc_ne j hj _ (h5.2.2 w hw)),
   fun w hw => ?_⟩
  simp only[jt,xCd,v,hj,↓reduceDIte]
  have h1:b j (c.π (q0 (q1 (qC c.r fun _=>h3) w))) =
    q14 (α_c j hj) (q0 (q1 (qC c.r fun _=>h3) w)) *
    U_c j hj (q0 (q1 (qC c.r fun _=>h3) w)):=hUc_eq j hj _ (h5.2.2 w hw)
  rw[h5.eq_realEmb hw,h1,← h5.eq_realEmb hw]
  have ji:q14 (α_c j hj) (qC c.r (fun _=>h3) (q0 w)) =
    q14 (j•β+δ j) (q0 w)*((∏ i:Fin n,c.r^(α_c j hj i):ℝ):ℂ):=by
   unfold q14 qC;push_cast;rw[← xPm];refine xPc rfl fun i _ => ?_
   rw[mul_pow,← pow_mul]
   have k0:(j•β+δ j) i=h3*α_c j hj i:=by
    simp only[xPa,Pi.smul_apply,smul_eq_mul,δ,hj,↓reduceDIte];exact Nat.add_sub_of_le (jm j hj i)
   rw[k0,mul_comm]
  rw[ji,mul_assoc]
 let mkC1:Q4 n->Q4 n:=fun c=>if hc:c∈jk then (h7 c hc).choose else c
 have ku:Q3 (ball 0 h9) univ (qb 0 jC) (jk.map mkC1):=by
  refine ⟨h6.q1m,h6.q1q,h6.q1p,?_,fun _ _ _ _=>trivial,?_⟩
  {intro c' kB;obtain ⟨c,hc,rfl⟩:=xLm.mp kB;simp only[mkC1,hc,↓reduceDIte];obtain ⟨_,_,_,_,_,_,hN,hb,_,_,_⟩:=(h7 c hc).choose_spec;rw[hN];exact hb}
  {intro g hg jx;rw[h6.q1d g hg jx,List.map_map];congr 1;refine List.map_congr_left fun c hc => ?_
   simp only[xCd,mkC1,hc,↓reduceDIte];obtain ⟨_,_,_,_,_,_,_,_,_,_,hQ⟩:=(h7 c hc).choose_spec;exact hQ g hg jx}
 set ho:ℝ:=h9/2;have kc:0 < ho:=half_pos he
 have hI:=q00 kc (zE (-ho/2) (ho/2))
  ((zH (by linarith : -ho/2 < ho/2)).trans (fun t ⟨h1,h2⟩=>⟨by linarith,by linarith⟩))
  ku
 obtain ⟨cs_lift,hcov_lift,hcs_lift_mem⟩:∃ cs_lift:List (Q4 (n+1)),
   Q3 {x | |x 0| < ho/\x∘xSu∈ball 0 h9} univ
    (fun x=>zf (-ho/2) (ho/2) (x 0)*qb 0 jC (x∘xSu)) cs_lift ∧
   ∀ kp∈cs_lift,∃ c∈jk,∃ hZ:ℝ,hZ≠0/\kp.r=(mkC1 c).r ∧
    kp.π=fun z=>xCn (((hZ*(ho/(mkC1 c).r):ℝ):ℂ)*z 0) ((mkC1 c).π (z∘xSu)):=by
  refine ⟨_,hI,fun kp kw => ?_⟩;obtain ⟨kt,km,hD⟩:=xLf.mp kw;obtain ⟨c,hc,rfl⟩:=xLm.mp km;simp only[List.mem_cons,List.not_mem_nil,or_false] at hD
  rcases hD with rfl | rfl
  {exact ⟨c,hc,1,one_ne_zero,rfl,rfl⟩}
  {exact ⟨c,hc,-1,neg_ne_zero.mpr one_ne_zero,rfl,rfl⟩}
 have h8:∀ kp:Q4 (n+1),kp∈cs_lift->∃ hm:List (Q4 (n+1)),
   (∀ d'∈hm,Q1 d'.π (ball 0 d'.r) (ball 0 h9)) ∧
   (∀ d'∈hm,Q2 (jb∘d'.π) d'.r/\Q2 (fun z=>B (d'.π z∘xSu)) d'.r) ∧
   (∀ g:(Fin (n+1)->ℝ)->ℂ,Measurable g->(∃ M:ℝ,∀ x,‖g x‖ ≤ M) -> ∫ y in q2 kp.r,(((∏ i,y i^kp.ν i)*kp.φ y:ℝ):ℂ)*g (q1 kp.π y)=(hm.map fun d' => ∫ w in q2 d'.r,
      (((∏ i,w i^d'.ν i)*d'.φ w:ℝ):ℂ)*g (q1 d'.π w)).sum):=by
  intro kp hp;obtain ⟨c,hc,hZ,jS,j4,hS⟩:=hcs_lift_mem kp hp;simp only[mkC1,hc,↓reduceDIte] at j4 hS;let c':=(h7 c hc).choose;obtain ⟨h3,β,δ,v,h4,hH,hN,hb,ko,hn,_⟩:=(h7 c hc).choose_spec;have js:kp.r=1:=j4.trans hN
  have hM:kp.π=fun z=>xCn (((hZ*ho:ℝ):ℂ)*z 0) (c'.π (z∘xSu)):=by
   rw[hS,hN,div_one]
  let lam:ℝ:=hZ*ho;have hB:lam≠0:=mul_ne_zero jS kc.ne';let j8:ℕ->(Fin n->ℂ)->ℂ:=fun j w=>((((lam^j)⁻¹ : ℝ):ℂ))*v j w
  have jh:∀ j∈J,Q0 (j8 j) (ball 0 1):=fun j hj =>
   (Q0.q15 (lam^j)⁻¹ _).mul (hn j hj).1
  have jl:∀ j∈J,∀ w∈ball (0:Fin n->ℝ) 1,j8 j (q0 w)≠0:=fun j hj w hw =>
   mul_ne_zero (ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero j hB))) ((hn j hj).2.1 w hw)
  obtain ⟨ds,hV,hv⟩ :=
   q0w ke k3 (∑ r:Fin n,β r) zero_lt_one hh h4 β rfl δ hH
    j8 jh jl kp.q1o (by rw[← js];exact kp.q1n)
  have kq:Q1 kp.π (ball 0 1) (ball 0 h9):=by
   have h1:=hcov_lift.q19 kp hp;rw[js] at h1
   exact h1.mono Subset.rfl fun x ⟨hx0,hxw⟩=>by
    rw[mB0 he];intro i;refine xCs (by rw[xRa];dsimp[ho] at hx0;linarith) (fun j => ?_) i;rw[mB0 he] at hxw;exact hxw j
  obtain ⟨hm,j2,hY,_,j0⟩ :=
   qS (S:=univ) xOb kq (fun _ _=>trivial) kp.ν hV fun d' kk=>(hv d' kk).2
  refine ⟨hm,hY,fun c_out hc_out => ?_,fun g hg jx => ?_⟩
  {obtain ⟨d',kk,hq,hz⟩:=j2 c_out hc_out;have kA:=hV.q19 d' kk;refine ⟨?_,?_⟩
   {let jA:(Fin (n+1)->ℂ)->ℂ:=fun z =>
     z 0^d + ∑ j∈J,q14 (j•β+δ j) (z∘xSu)*j8 j (z∘xSu)*z 0^(d-j)
    obtain ⟨jZ,UQ,k7,jG,jz⟩:=(hv d' kk).1
    refine ⟨jZ,fun z=>(((lam^d:ℝ):ℂ))*UQ z,
     (Q0.q15 (lam^d) _).mul (by rwa[hq]),
     fun w hw=>mul_ne_zero (ofReal_ne_zero.mpr (pow_ne_zero d hB))
      (jG w (by rwa[← hq])),
     fun w hw => ?_⟩
    have kC:w∈ball 0 d'.r:=by rwa[← hq]
    have ju:q1 d'.π w∈ball (0:Fin (n+1)->ℝ) 1:=kA.2.2 w kC
    have ja:q1 d'.π w∘xSu∈ball (0:Fin n->ℝ) 1:=by
     rw[mB0 zero_lt_one] at ju ⊢;intro r;exact ju r.succ
    have hO:jb (kp.π (q0 (q1 d'.π w))) =
      (((lam^d:ℝ):ℂ))*jA (q0 (q1 d'.π w)):=by
     have jM:q0 (q1 d'.π w)∘xSu=q0 (q1 d'.π w∘xSu):=by
      ext r;simp[q0]
     have hi:kp.π (q0 (q1 d'.π w))∘xSu =
       c'.π (q0 (q1 d'.π w∘xSu)):=by
      rw[hM];change c'.π (q0 (q1 d'.π w)∘xSu)=_;rw[jM]
     have kr:kp.π (q0 (q1 d'.π w))∘xSu =
       q0 (q1 c'.π (q1 d'.π w∘xSu)):=by
      rw[hi,hb.eq_realEmb ja]
     rw[hK _ ⟨q1 c'.π (q1 d'.π w∘xSu),hb.2.2 _ ja,kr.symm⟩]
     have kz:kp.π (q0 (q1 d'.π w)) 0=(lam:ℂ)*q0 (q1 d'.π w) 0:=by
      rw[hM];simp[lam]
     rw[kz,hi];simp only[jA,mul_add,Finset.mul_sum,mul_pow,ofReal_pow];congr 1;refine xSc rfl fun j hj => ?_
     have k8:=(hh j hj).2;rw[(hn j hj).2.2 _ ja,jM];dsimp only[j8];push_cast;have jF:(lam:ℂ)≠0:=ofReal_ne_zero.mpr hB
     have jD:(lam:ℂ)^d*((lam:ℂ)^j)⁻¹ = (lam:ℂ)^(d-j):=by
      rw[mul_inv_eq_iff_eq_mul₀ (pow_ne_zero j jF),← pow_add,Nat.sub_add_cancel k8]
     rw[← jD];ring
    change jb (c_out.π (q0 w))=q14 jZ (q0 w)*(((lam^d:ℝ):ℂ)*UQ (q0 w));simp only[hz,Function.comp_apply];rw[kA.eq_realEmb kC,hO,← kA.eq_realEmb kC];have ks:jA (d'.π (q0 w))=q14 jZ (q0 w)*UQ (q0 w):=jz w kC;rw[ks];ring}
   {have jj:(fun z=>B (c_out.π z∘xSu)) =
      (B∘c'.π)∘(fun z=>d'.π z∘xSu):=by
     ext z;simp[hz,hM]
    have kn:Q1 (fun z:Fin (n+1)->ℂ=>d'.π z∘xSu) (ball 0 d'.r) (ball 0 1) :=
     Q1.pi (fun r=>(Q0.q16 r.succ _).comp kA) fun w hw=>by
      have h1:=kA.2.2 w hw;rw[mB0 zero_lt_one] at h1 ⊢;intro r;simpa[q1] using h1 r.succ
    rw[hq,jj];exact zl ko kn fun r=>(hv d' kk).2 r.succ}}
  {rw[qn kp];exact j0 g hg jx}
 let hG:Q4 (n+1)->List (Q4 (n+1)):=fun kp =>
  if kw:kp∈cs_lift then (h8 kp kw).choose else []
 have j3:Q3 (ball 0 h9) univ
   (fun x=>zf (-ho/2) (ho/2) (x 0)*qb 0 jC (x∘xSu))
   (cs_lift.flatMap hG):=by
  refine ⟨hcov_lift.q1m,hcov_lift.q1q.trans (fun x ⟨hx0,hxw⟩=>by
   rw[mB0 he];intro i;refine xCs (by rw[xRa];dsimp[ho] at hx0;linarith) (fun j => ?_) i
   rw[mB0 he] at hxw;exact hxw j),
   hcov_lift.q1p,?_,fun _ _ _ _=>trivial,?_⟩
  {intro d' kk;obtain ⟨kp,kw,hT⟩:=xLf.mp kk;simp only[hG,kw,↓reduceDIte] at hT;exact (h8 kp kw).choose_spec.1 d' hT}
  {intro g hg jx;rw[hcov_lift.q1d g hg jx]
   suffices ∀ l:List (Q4 (n+1)),(∀ kp∈l,kp∈cs_lift) →
     (l.map fun kp => ∫ y in q2 kp.r,(((∏ i,y i^kp.ν i)*kp.φ y:ℝ):ℂ)*g (q1 kp.π y)).sum =
     ((l.flatMap hG).map fun d' => ∫ w in q2 d'.r,(((∏ i,w i^d'.ν i)*d'.φ w:ℝ):ℂ)*g (q1 d'.π w)).sum from
    this cs_lift (fun _ h=>h)
   intro l;induction l with
   | nil=>intro _;simp
   | cons kp l ihl =>
    intro hl;have kw:=hl kp (xLs ..);simp only[xLq,xLu,xLx,xLa,xLp];rw[(h8 kp kw).choose_spec.2.2 g hg jx,ihl fun d hd=>hl d (xLc kp hd)];simp[hG,kw]}
 set hf:ℝ:=min (ho/4) (jC/4);have hP:0 < hf:=lt_min (by positivity) (by positivity);obtain ⟨jU,hJ,jv⟩:=j3.q1j (qm 0 hf)
 have ky:Q3 (ball 0 h9) univ (qb 0 hf) jU:=by
  refine hJ.q1g fun x => ?_
  by_cases hx:x∈xTs (qb 0 hf)
  {have kb:=xMb.mp (qf hP hx);rw[xDn,xS0,xPlt hP] at kb
   have h0 : |x 0| ≤ ho/4:=by
    have:=kb 0;rw[xRa] at this;exact this.le.trans (xMl (ho/4) (jC/4))
   have hw:x∘xSu∈closedBall (0:Fin n->ℝ) (jC/4):=by
    rw[xMc,xDn,xS0,xPle (by positivity)];intro j;exact (kb j.succ).le.trans (xMr0 (ho/4) (jC/4))
   rw[zM (by linarith : -ho/2 < ho/2) (by linarith [(abs_le.mp h0).1]) (by linarith [(abs_le.mp h0).2]),
    qj k9 hw];ring}
  {rw[xNt hx,zero_mul]}
 refine ⟨hf,hP,jU,ky,fun c hc => ?_⟩;obtain ⟨c₀,jL,hq,hz,_⟩:=jv c hc;obtain ⟨kp,kw,ht⟩:=xLf.mp jL;simp only[hG,kw,↓reduceDIte] at ht;have:=(h8 kp kw).choose_spec.2.1 c₀ ht;rwa[hq,hz]
lemma zY {n:ℕ} (hP:Qa n) :
  ∀ d:ℕ,1 ≤ d->Q7 n d:=by
 intro d
 induction d using Nat.strongRecOn with
 | ind d ih_d =>
  intro hd R hR F B j8 jg ju j6;obtain ⟨ρ,jT,ht,jb⟩:=zF hR j8
  obtain ⟨jp,jC,hm,a,jw,jf,j0,hD,j1,hV,jd,jr⟩ :=
   q0U jT jb (fun x hx=>j8.2 x (xBb ht hx)) hd jg
  have jA:∀ k:Fin d,Q0 (a k) (ball 0 jp):=fun k =>
   ⟨fun x hx=>jf k (q0 x) (by simpa[xMb,xDn,qx] using hx),j0 k⟩
  have jn:Q0 jw (ball 0 jp) :=
   ⟨fun x hx=>j1 (q0 x) (by simpa[xMb,xDn,qx] using hx),hV⟩
  obtain ⟨hu,hb,hH,jN,b,hI,jD,h6,j7,j5,j3,hO,hh,j2⟩ :=
   q0Q hd jC jA hD
  let shift:(Fin n->ℂ)->ℂ:=fun w=>a ⟨0,hd⟩ w/(d:ℂ)
  let ha:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun z=>xCn (z 0-shift (z∘xSu)) (z∘xSu)
  let hf:(Fin (n+1)->ℂ)->(Fin (n+1)->ℂ):=fun z=>xCn (z 0+shift (z∘xSu)) (z∘xSu)
  let hG:(Fin (n+1)->ℂ)->ℂ:=fun z=>z 0^d + ∑ j∈Finset.Icc 2 d,b j (z∘xSu)*z 0^(d-j)
  let J:Finset ℕ:=(Finset.Icc 2 d).filter fun j=>¬ ∀ᶠ w in 𝓝 (0:Fin n->ℝ),b j (q0 w)=0
  have je:∀ j∈J,2 ≤ j/\j ≤ d:=fun j hj=>xIc.mp (xMf.mp hj).1
  have h7:∀ z:Fin (n+1)->ℂ,z∘xSu∈(q0 '' ball (0:Fin n->ℝ) hu) →
    hG z=z 0^d + ∑ j∈J,b j (z∘xSu)*z 0^(d-j):=by
   intro z ⟨w,hw,hw_eq⟩;simp only[hG];congr 1;rw[← xSb (xFs (fun j=>¬ ∀ᶠ x in 𝓝 (0:Fin n->ℝ),b j (q0 x)=0) (Finset.Icc 2 d))];intro j hj jv
   have jP:∀ᶠ x in 𝓝 (0:Fin n->ℝ),b j (q0 x)=0:=by
    simp only[xMf,hj,true_and,not_not] at jv;exact jv
   have h0:=zD hb (hh j hj).1 jP w hw;rw[← hw_eq,h0,zero_mul]
  have jK:∃ (h3:ℝ) (_:0 < h3) (hn:List (Q4 (n+1))),
    Q3 (ball 0 hu) univ (qb 0 h3) hn ∧
    ∀ c∈hn,Q2 (hG∘c.π) c.r/\Q2 (fun z=>B (c.π z∘xSu)) c.r:=by
   have hs:hu ≤ R:=hH.trans (hm.trans ht);have hC:Q0 B (ball 0 hu):=ju.mono (xBb hs)
   by_cases hg:J = ∅
   {obtain ⟨jE,jI,_,jR,hS,jm⟩:=hP hb hC j6;set hE:ℝ:=hu/2;have jM:0 < hE:=half_pos hb
    have hF:=q00 jM (zE (-hE/2) (hE/2))
     ((zH (by linarith : -hE/2 < hE/2)).trans (fun t ⟨h1,h2⟩=>⟨by linarith,by linarith⟩))
     hS
    set h3:ℝ:=min (hE/4) (jE/4);have h9:0 < h3:=lt_min (by positivity) (by positivity);obtain ⟨jz,ho,jc⟩:=hF.q1j (qm 0 h3)
    have jU:Q3 (ball 0 hu) univ (qb 0 h3) jz:=by
     refine (ho.q1g fun x => ?_).q1i (fun x ⟨hx0,hxw⟩ => ?_)
     {by_cases hx:x∈xTs (qb 0 h3)
      {have ja:=xMb.mp (qf h9 hx);rw[xDn,xS0,xPlt h9] at ja
       have h0 : |x 0| ≤ hE/4:=by
        have:=ja 0;rw[xRa] at this;exact this.le.trans (xMl (hE/4) (jE/4))
       have hw:x∘xSu∈closedBall (0:Fin n->ℝ) (jE/4):=by
        rw[xMc,xDn,xS0,xPle (by positivity)];intro j;exact (ja j.succ).le.trans (xMr0 (hE/4) (jE/4))
       rw[zM (by linarith : -hE/2 < hE/2) (by linarith [(abs_le.mp h0).1]) (by linarith [(abs_le.mp h0).2]),
        qj jI hw];ring}
      {rw[xNt hx,zero_mul]}}
     {rw[mB0 hb];intro i;refine xCs (by rw[xRa];dsimp[hE] at hx0;linarith) (fun j => ?_) i;rw[mB0 hb] at hxw;exact hxw j}
    refine ⟨h3,h9,jz,jU,fun c hc => ?_⟩;obtain ⟨c₀,hv,h4,h5,_⟩:=jc c hc;obtain ⟨cw,jO,he⟩:=xLf.mp hv
    have hp:∃ hW:ℝ,hW≠0/\c₀.r=cw.r ∧
      c₀.π=fun z=>xCn (((hW*(hE/cw.r):ℝ):ℂ)*z 0) (cw.π (z∘xSu)):=by
     simp only[List.mem_cons,List.not_mem_nil,or_false] at he
     rcases he with rfl | rfl
     {exact ⟨1,one_ne_zero,rfl,rfl⟩}
     {exact ⟨-1,neg_ne_zero.mpr one_ne_zero,rfl,rfl⟩}
    obtain ⟨hW,jx,hz,hq⟩:=hp;have hB:=hS.q19 cw jO;refine ⟨?_,?_⟩
    {refine ⟨xPi 0 d,fun _=>(((hW*(hE/cw.r))^d:ℝ):ℂ),Q0.q15 _ _,fun _ _=>ofReal_ne_zero.mpr (pow_ne_zero d (mul_ne_zero jx (div_pos jM cw.hr).ne')),fun y hy => ?_⟩
     have hA:y∘xSu∈ball 0 cw.r:=by
      rw[h4,hz,mB0 cw.hr] at hy;rw[mB0 cw.hr];intro j;exact hy j.succ
     have hU:c.π (q0 y)∘xSu=q0 (q1 cw.π (y∘xSu)):=by
      rw[h5,hq]
      have hZ:q0 y∘xSu=q0 (y∘xSu):=by ext j;simp[q0]
      ext j;simp[xCk,hZ,hB.eq_realEmb hA]
     change hG (c.π (q0 y))=_;rw[h7 _ ⟨q1 cw.π (y∘xSu),hB.2.2 _ hA,hU.symm⟩,hg,Finset.sum_empty,add_zero,h5,hq];simp only[xCz,mul_pow,q14];rw[xPs (0:Fin (n+1))]
     {rw[xPs0];push_cast;ring}
     {intro i _ hi;simp[xPn0 hi]}
     {intro h;exact absurd (xFu 0) h}}
    {obtain ⟨jG,UB,ji,jk,jj⟩:=jm cw jO
     have j4:Q1 (fun z:Fin (n+1)->ℂ=>z∘xSu) (ball 0 c.r) (ball 0 cw.r) :=
      Q1.pi (fun j=>Q0.q16 j.succ _) fun y hy=>by
       rw[h4,hz,mB0 cw.hr] at hy;rw[mB0 cw.hr];intro j;simpa[q0] using hy j.succ
     refine ⟨xCn 0 jG,fun z=>UB (z∘xSu),ji.comp j4,fun y hy=>by
      change UB (q0 y∘xSu)≠0;rw[show q0 y∘xSu=q0 (y∘xSu) from by ext j;simp[q0]]
      exact jk _ (by
       rw[h4,hz,mB0 cw.hr] at hy
       rw[mB0 cw.hr];intro j;exact hy j.succ),
      fun y hy => ?_⟩
     have hA:y∘xSu∈ball 0 cw.r:=by
      rw[h4,hz,mB0 cw.hr] at hy;rw[mB0 cw.hr];intro j;exact hy j.succ
     have hZ:q0 y∘xSu=q0 (y∘xSu):=by ext j;simp[q0]
     have hL:c.π (q0 y)∘xSu=cw.π (q0 (y∘xSu)):=by
      rw[h5,hq];ext j;simp[hZ]
     change B (c.π (q0 y)∘xSu)=q14 (xCn 0 jG) (q0 y)*UB (q0 y∘xSu)
     have js:B (cw.π (q0 (y∘xSu)))=q14 jG (q0 (y∘xSu))*UB (q0 (y∘xSu)) :=
      jj _ hA
     rw[hL,js,hZ];congr 1;unfold q14;rw[xPv];simp[q0]}}
   {exact q08 hP (fun d' h1 ja=>ih_d d' ja h1) hb hC j6
     (Finset.nonempty_iff_ne_empty.mpr hg) je
     (fun j hj=>(hh j (xMf.mp hj).1).1)
     (fun j hj=>(xMf.mp hj).2) h7}
  obtain ⟨h3,h9,hn,hM,hl⟩:=jK
  have hX:∀ y∈ball (0:Fin (n+1)->ℝ) hu,q1 hf (q1 ha y)=y:=fun y hy=>by
   rw[← qp (j7.mono Subset.rfl (fun _ _=>trivial)) hy];ext i;change (hf (ha (q0 y)) i).re=y i;rw[show hf (ha (q0 y))=q0 y from j3 (q0 y)];simp[q0]
  have hJ:∀ x∈jN,q1 ha (q1 hf x)=x:=fun x hx=>by
   rw[← qp j5 hx];ext i;change (ha (hf (q0 x)) i).re=x i;rw[show ha (hf (q0 x))=q0 x from hO (q0 x)];simp[q0]
  have jy:q1 hf 0=0:=by
   have jt:q0 (0:Fin (n+1)->ℝ)=0:=by ext i;simp[q0]
   have jS:shift 0=0:=by simp[shift,hD]
   ext i;refine xCs ?_ ?_ i
   {simp[q1,hf,jt,show (0:Fin (n+1)->ℂ)∘xSu=0 from rfl,jS]}
   {intro j;simp[q1,hf,jt]}
  obtain ⟨δ,jQ,hT,jl,hk,hN⟩ :=
   qB xOb hI j7 j5 hX hJ jD jy h9 hM
  have j9:jN⊆ball 0 R:=h6.trans (xBb (hm.trans ht))
  have hQ:δ ≤ R:=by
   have jJ:ball (0:Fin (n+1)->ℝ) (2*δ)⊆ball 0 R:=hT.trans j9;by_contra hgt;push Not at hgt
   have jL:(fun _:Fin (n+1)=>R)∈ball (0:Fin (n+1)->ℝ) (2*δ):=by
    rw[mB0 (by linarith)];intro _;rw[xRa,xA0 hR];linarith
   have ja:=jJ jL;rw[mB0 hR] at ja;have:=ja 0;rw[xRa,xA0 hR] at this;linarith
  refine ⟨δ,jQ,hQ,jl,hk.q1i j9,fun c hc => ?_⟩;obtain ⟨c₀,hv,h4,h5⟩:=hN c hc;have h8:=hk.q19 c hc;refine ⟨?_,?_⟩
  {obtain ⟨jF,UQ,jH,jo,jh⟩:=(hl c₀ hv).1
   have jB:Q0 (jw∘c.π) (ball 0 c.r) :=
    jn.comp (h8.mono Subset.rfl h6)
   refine ⟨jF,fun z=>UQ z*jw (c.π z),
    (by rwa[h4]:Q0 UQ (ball 0 c.r)).mul jB,
    fun y hy=>mul_ne_zero (jo y (by rwa[← h4])) (by
     rw[h8.eq_realEmb hy]
     exact jd _ (by simpa[xMb,xDn,qx] using h6 (h8.2.2 y hy))),
    fun y hy => ?_⟩
   have hY:c.π (q0 y)∈ball (0:Fin (n+1)->ℂ) jp:=by
    rw[h8.eq_realEmb hy];simpa[xMb,xDn,qx] using h6 (h8.2.2 y hy)
   change F (c.π (q0 y))=_;rw[jr _ hY,h5,Function.comp_apply]
   have hK:ha (c₀.π (q0 y))∘xSu=c₀.π (q0 y)∘xSu:=by ext r;simp[ha]
   rw[hK];simp only[xCz];rw[j2 (c₀.π (q0 y)∘xSu) (c₀.π (q0 y) 0)]
   change hG (c₀.π (q0 y))*jw (ha (c₀.π (q0 y))) =
    q14 jF (q0 y)*(UQ (q0 y)*jw (ha (c₀.π (q0 y))))
   have jq:hG (c₀.π (q0 y))=q14 jF (q0 y)*UQ (q0 y) :=
    jh y (by rwa[← h4])
   rw[jq,mul_assoc]}
  {have heq_B:(fun z=>B (c.π z∘xSu))=fun z=>B (c₀.π z∘xSu):=by
    ext z;rw[h5];rfl
   rw[h4,heq_B];exact (hl c₀ hv).2}
lemma q0T (n:ℕ):Qa n:=by
 induction n with
 | zero =>
  intro R hR F h2 hk
  have hS:F (q0 0)≠0:=by
   intro h0;apply hk
   exact Filter.Eventually.of_forall fun x=>by rw[Subsingleton.elim x 0];exact h0
  set r:ℝ:=R/3;have hr:0 < r:=div_pos hR (by norm_num)
  have hB:2*r ≤ R:=by dsimp[r];linarith
  have hq:=z4 (n:=0) (p:=(0:Fin 0->ℝ))
   (by linarith:0 < 2*r) (xBb hB) (qm (0:Fin 0->ℝ) r)
   ((qf (p:=(0:Fin 0->ℝ)) hr).trans (xBb (by linarith)))
  refine ⟨r,hr,by dsimp[r];linarith,_,hq,fun c hc => ?_⟩;have ha:=hq.q19 c hc;refine Q2.of_ne_zero (h2.comp ha) fun y hy => ?_
  change F (c.π (q0 y))≠0;rw[ha.eq_realEmb hy,Subsingleton.elim (q1 c.π y) 0];exact hS
 | succ n ih_dim =>
  intro R hR F h2 hk
  by_cases hS:F (q0 0)=0
  {obtain ⟨ρ,hY,hX,hA⟩:=zF hR h2
   have hO:∃ v∈ball (0:Fin (n+1)->ℝ) (ρ/2),F (q0 v)≠0:=by
    by_contra hall;push Not at hall;apply hk
    filter_upwards [xOb.mem_nhds (xBs (half_pos hY))] with x hx
    exact hall x hx
   obtain ⟨v,hs,he⟩:=hO
   have hw:v≠0:=by intro hv0;subst hv0;exact he hS
   have h1:0 < ‖v‖ := norm_pos_iff.mpr hw
   have hE:‖v‖ < ρ/2:=by simpa[xMb,xDn] using hs
   obtain ⟨Φ,Ψ,r',ja,j8,hj,hM,h3,h5,hm,hv,hg,hz⟩ :=
    q0O hw hR
   let g:ℂ->ℂ:=fun t=>F (t•q0 v)
   have hh:XAo ℂ g (ball (0:ℂ) (ρ/‖v‖)):=by
    intro t ht
    have hP:‖t‖ < ρ/‖v‖ := by simpa[xMb,xDn] using ht
    have hL:t•q0 v∈ball (0:Fin (n+1)->ℂ) ρ:=by
     rw[xMb,xDn,xS0,norm_smul,qx];exact (lt_div_iff₀ h1).mp hP
    let L:ℂ →L[ℂ] (Fin (n+1)->ℂ):=ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ) (q0 v);exact XAa.comp (g:=F) (f:=L) (hA _ hL) (L.analyticAt t)
   have hI:(1:ℂ)∈ball (0:ℂ) (ρ/‖v‖):=by
    rw[xMb,xDn,xS0,norm_one,lt_div_iff₀ h1,one_mul];linarith
   have h7:analyticOrderAt g 0 ≠ ⊤ := by
    intro hT;have h0:=analyticOrderAt_eq_top.mp hT
    have j4:=hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero
     (convex_ball 0 (ρ/‖v‖)).isPreconnected (xBs (div_pos hY h1)) h0 hI
    exact he (by simpa[g] using j4)
   have h9:(fun t:ℂ=>(F∘Φ) (xCn t 0))=g:=funext fun t=>by
    simp[hz,g]
   have j6:g 0=0:=by
    have hF:q0 (0:Fin (n+1)->ℝ)=0:=by ext i;simp[q0]
    simpa[g,hF] using hS
   cases hord:analyticOrderAt g 0 with
   | top=>exact absurd hord h7
   | coe d =>
    have hd:1 ≤ d:=by
     by_contra h0
     have j7:d=0:=by omega
     rw[j7] at hord;exact ((hh 0 (xBs (div_pos hY h1))).analyticOrderAt_eq_zero.mp (by simpa using hord)) j6
    have hp:Q0 (F∘Φ) (ball 0 r'):=h2.comp (h5.mono Subset.rfl h3)
    have hn:analyticOrderAt (fun t:ℂ=>(F∘Φ) (xCn t 0)) 0=d:=by
     rw[h9,hord]
    obtain ⟨j9,hW,_,j5,hG,hJ⟩ :=
     zY ih_dim d hd ja hp hn
      (Q0.q15 1 _) (fun h=>by have:=h.self_of_nhds;simp at this)
    have h6:∀ y∈ball (0:Fin (n+1)->ℝ) r',q1 Ψ (q1 Φ y)=y:=fun y hy=>by
     rw[← qp h5 hy];ext i;simp[q1,hv,q0]
    have hb:∀ x∈j8,q1 Φ (q1 Ψ x)=x:=fun x hx=>by
     rw[← qp hm hx];ext i;simp[q1,hg,q0]
    have hV:q1 Ψ 0=0:=by
     have hU:q1 Φ 0=0:=by
      have h0:=hz 0
      have hC:(xCn (0:ℂ) (0:Fin n->ℂ):Fin (n+1)->ℂ)=0:=by
       ext i;refine xCs rfl (fun _=>rfl) i
      rw[hC,zero_smul] at h0
      have hF:q0 (0:Fin (n+1)->ℝ)=0:=by ext i;simp[q0]
      ext i;simp[q1,hF,h0]
     have hD:=h6 0 (xBs ja);rwa[hU] at hD
    obtain ⟨δ,j2,ho,hK,hl,hf⟩ :=
     qB xOb hj h5 hm h6 hb hM hV hW hG
    have hi:δ ≤ R:=by
     have hZ:ball (0:Fin (n+1)->ℝ) (2*δ)⊆ball 0 R:=ho.trans h3;by_contra hgt;push Not at hgt
     have hL:(fun _:Fin (n+1)=>R)∈ball (0:Fin (n+1)->ℝ) (2*δ):=by
      rw[mB0 (by linarith)];intro _;rw[xRa,xA0 hR];linarith
     have j0:=hZ hL;rw[mB0 hR] at j0;have:=j0 0;rw[xRa,xA0 hR] at this;linarith
    refine ⟨δ,j2,hi,hK,hl.q1i h3,fun c hc => ?_⟩;obtain ⟨c₀,hN,hQ,hH⟩:=hf c hc;have:=(hJ c₀ hN).1;rwa[hQ,hH,← Function.comp_assoc]}
  {have j1:∀ᶠ x in 𝓝 (0:Fin (n+1)->ℝ),F (q0 x)≠0 :=
    (h2.q1a.continuousAt (xOb.mem_nhds (xBs hR))).eventually_ne hS
   obtain ⟨ε,j3,hu⟩:=xEn.mp j1;set r:ℝ:=min R ε/3;have hr:0 < r:=div_pos (lt_min hR j3) (by norm_num)
   have h4:2*r ≤ R:=by dsimp[r];linarith [xMl R ε]
   have h8:2*r ≤ ε:=by dsimp[r];linarith [xMr0 R ε]
   have hq:=z4 (n:=n+1) (p:=(0:Fin (n+1)->ℝ))
    (by linarith:0 < 2*r)
    (xBb h4) (qm (0:Fin (n+1)->ℝ) r)
    ((qf (p:=(0:Fin (n+1)->ℝ)) hr).trans (xBb (by linarith)))
   refine ⟨r,hr,by linarith,_,hq,fun c hc => ?_⟩;obtain ⟨σ,_,rfl⟩:=xLm.mp hc
   have ha:=qt (p:=(0:Fin (n+1)->ℝ)) (U:=ball 0 R)
    (by linarith:0 < 2*r) (xBb h4) σ
   refine Q2.of_ne_zero (h2.comp ha) fun y hy => ?_
   change F (qa 0 σ (q0 y))≠0;rw[ha.eq_realEmb hy]
   exact hu (lt_of_lt_of_le (xMb.mp
    ((qt (by linarith:0 < 2*r) Subset.rfl σ).2.2 y hy)) h8)}
theorem q0P {n:ℕ} {U:Set (Fin n->ℝ)} (hU:IsOpen U)
  {F:(Fin n->ℂ)->ℂ} (hj:Q0 F U)
  (hh:∀ p∈U,¬ ∀ᶠ x in 𝓝 p,F (q0 x)=0)
  {ψ:(Fin n->ℝ)->ℝ} (h2:XCd ℝ (⊤ : ℕ∞) ψ)
  (h1:xTs ψ⊆U) (h5:XHc ψ) :
  ∃ cs:List (Q4 n),
   Q3 U univ ψ cs ∧
   ∀ c∈cs,Q2 (F∘c.π) c.r:=by
 refine Q3.glue h2 h1 h5
  (fun c=>Q2 (F∘c.π) c.r)
  (fun c₁ c₂ hr hπ _ h=>by rwa[← hr,← hπ]) ?_
 intro p hp;have hq:p∈U:=h1 hp;obtain ⟨R,hR,h3⟩:=xOi.mp hU p hq;let Φ:(Fin n->ℂ)->(Fin n->ℂ):=fun z=>q0 p+z
 let Ψ:(Fin n->ℂ)->(Fin n->ℂ):=fun z=>z-q0 p
 obtain ⟨hn,hu,he,h9,hm⟩:=zA p hR
 have h7:¬ ∀ᶠ y in 𝓝 (0:Fin n->ℝ),(F∘Φ) (q0 y)=0:=by
  intro h0;apply hh p hq
  have hg:Tendsto (fun x:Fin n->ℝ=>x-p) (𝓝 p) (𝓝 0):=by
   simpa using (tendsto_id (x := 𝓝 p)).sub (tendsto_const_nhds (x:=p))
  filter_upwards [hg.eventually h0] with x hx
  have hs:Φ (q0 (x-p))=q0 x:=by ext i;simp[Φ,q0]
  have hv:F (Φ (q0 (x-p)))=0:=hx;rwa[hs] at hv
 obtain ⟨ho,hb,_,hk,h6,h4⟩ :=
  q0T n hR ((hj.mono h3).comp hn) h7
 obtain ⟨δ,ht,_,hl,ha,hd⟩ :=
  qB xOb xOb hn hu he h9 (xBs hR) hm hb h6
 refine ⟨ball p (δ/4),qb p δ,hl,xOb,xBs (by positivity),
  fun x hx=>qj ht (xBc hx),
  ha.q1i h3,fun c hc => ?_⟩
 obtain ⟨c₀,hf,hi,h8⟩:=hd c hc;have:=h4 c₀ hf;rwa[hi,h8,← Function.comp_assoc]
end N8
open scoped Topology BigOperators ComplexConjugate
open Set Filter Metric MeasureTheory Complex
namespace Na
def stdSimplex (n:ℕ):Set (Fin n->ℝ) :=
 {x | (∀ i,0 ≤ x i) /\ ∑ i,x i ≤ 1}
def qe (n:ℕ):Set (Fin n->ℝ) :=
 {x | (∀ i,0 < x i) /\ ∑ i,x i < 1}
lemma zB (n:ℕ):IsCompact (stdSimplex n):=by
 have h2:stdSimplex n⊆Icc (0:Fin n->ℝ) (fun _=>1):=by
  intro x ⟨h0,h1⟩;refine ⟨h0,fun i => ?_⟩;exact (xSl (fun j _=>h0 j) (xFu i)).trans h1
 have h4:IsClosed (stdSimplex n):=by
  have h3:stdSimplex n=(⋂ i:Fin n,{x:Fin n->ℝ | 0 ≤ x i}) ∩
    {x:Fin n->ℝ | ∑ i:Fin n,x i ≤ 1}:=by
   ext x;simp[stdSimplex]
  rw[h3];refine (isClosed_iInter fun i=>isClosed_le xCc (xCa i)).inter ?_;exact isClosed_le (continuous_finsetSum _ fun i _=>xCa i) xCc
 exact isCompact_Icc.of_isClosed_subset h4 h2
lemma z8 (n:ℕ):IsOpen (qe n):=by
 have h0:qe n=(⋂ i:Fin n,{x:Fin n->ℝ | 0 < x i}) ∩
   {x:Fin n->ℝ | ∑ i:Fin n,x i < 1}:=by
  ext x;simp[qe]
 rw[h0];refine (isOpen_iInter_of_finite fun i=>isOpen_lt xCc (xCa i)).inter ?_;exact isOpen_lt (continuous_finsetSum _ fun i _=>xCa i) xCc
lemma q0r (n:ℕ):(qe n).Nonempty:=by
 refine ⟨fun _=>1/(n+1:ℝ),fun _=>by positivity,?_⟩;simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,one_div];rw[← div_eq_mul_inv,div_lt_one (by positivity)];linarith
lemma q0N (n:ℕ):interior (stdSimplex n)=qe n:=by
 refine Subset.antisymm ?_ (interior_maximal (fun x ⟨h1,h2⟩=>⟨fun i=>(h1 i).le,h2.le⟩) (z8 n));intro x hx;obtain ⟨ε,h4,h3⟩:=xOi.mp isOpen_interior x hx;have h0:ball x ε⊆stdSimplex n:=h3.trans interior_subset;refine ⟨fun i => ?_,?_⟩
 {let y:Fin n->ℝ:=xUp x i (x i-ε/2)
  have hy:y∈ball x ε:=by
   rw[xMb,xDn,xPlt h4];intro j
   by_cases hj:j=i
   {subst hj;simp[y,xA0 h4];linarith}
   {simp[y,xUn hj,h4]}
  have h6:=(h0 hy).1 i;simp[y] at h6;linarith}
 {cases n with
  | zero=>simp
  | succ m =>
   set δ:ℝ:=ε/2 with hδ_def
   have h7:0 < δ:=half_pos h4;let y:Fin (m+1)->ℝ:=fun i=>x i+δ
   have hy:y∈ball x ε:=by
    rw[xMb,xDn,xPlt h4];intro j;simp[y,xA0 h7];linarith [hδ_def]
   have h5:=(h0 hy).2;simp only[y,xSa,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h5
   have q17:0 < ((m+1:ℕ):ℝ)*δ:=by positivity
   linarith}
lemma q05 (n:ℕ) :
  volume (stdSimplex n \ qe n)=0:=by
 have h8:stdSimplex n \ qe n ⊆
   (⋃ i:Fin n,{x:Fin n->ℝ | x i=0})∪{x:Fin n->ℝ | ∑ i:Fin n,x i=1}:=by
  intro x ⟨⟨h0,h1⟩,hnot⟩
  by_cases h3:∀ i:Fin n,0 < x i
  {right
   have h9:1 ≤ ∑ i:Fin n,x i:=by
    by_contra hlt;push Not at hlt;exact hnot ⟨h3,hlt⟩
   exact le_antisymm h1 h9}
  {left;push Not at h3;obtain ⟨i,hi⟩:=h3;exact mem_iUnion.mpr ⟨i,le_antisymm hi (h0 i)⟩}
 refine measure_mono_null h8 (measure_union_null (measure_iUnion_null fun i => ?_) ?_)
 {let S:Submodule ℝ (Fin n->ℝ):=LinearMap.ker (LinearMap.proj i)
  have h2:S ≠ ⊤ := by
   intro h5;have h6:(xPi i (1:ℝ):Fin n->ℝ)∈S:=h5 ▸ Submodule.mem_top;simp[S] at h6
  have ha:{x:Fin n->ℝ | x i=0}=(S:Set (Fin n->ℝ)):=by ext x;simp[S]
  rw[ha];exact MeasureTheory.Measure.addHaar_submodule volume S h2}
 {cases n with
  | zero =>
   have:{x:Fin 0->ℝ | ∑ i:Fin 0,x i=1} = ∅ := by ext x;simp
   rw[this,measure_empty]
  | succ m =>
   let φ:(Fin (m+1)->ℝ) →ₗ[ℝ] ℝ :=
    {toFun:=fun x => ∑ i,x i
     map_add':=fun x y=>xSa
     map_smul':=fun c x=>by simp[Finset.mul_sum] }
   let S:Submodule ℝ (Fin (m+1)->ℝ):=LinearMap.ker φ
   have h2:S ≠ ⊤ := by
    intro h5;have h6:(xPi 0 (1:ℝ):Fin (m+1)->ℝ)∈S:=h5 ▸ Submodule.mem_top;simp[S,φ] at h6
   let e0:Fin (m+1)->ℝ:=xPi (0:Fin (m+1)) (1:ℝ)
   have h4:{x:Fin (m+1)->ℝ | ∑ i,x i=1} =
     (fun x=>x+(-e0)) ⁻¹' (S:Set (Fin (m+1)->ℝ)):=by
    ext x;simp only[mem_preimage,SetLike.mem_coe];change (∑ i,x i=1) <-> ∑ i,(x i+(-e0) i)=0;rw[xSa]
    have h7 : ∑ i:Fin (m+1),(-e0) i = -1:=by
     simp[e0,Finset.sum_neg_distrib]
    rw[h7];constructor <;> intro h <;> linarith
   rw[h4,measure_preimage_add_right,MeasureTheory.Measure.addHaar_submodule volume S h2]}
lemma zW {n:ℕ} (V:Affine.Simplex ℝ (Fin n->ℝ) n) :
  ∃ A:(Fin n->ℝ) ≃ᵃ[ℝ] (Fin n->ℝ),
   A '' stdSimplex n=V.closedInterior ∧
   A '' qe n=interior V.closedInterior ∧
   LinearMap.det A.linear.toLinearMap≠0:=by
 let h3:Fin n->ℝ:=V.points 0;let w:Fin n->(Fin n->ℝ):=fun i=>V.points i.succ-h3
 have hc:LinearIndependent ℝ w:=by
  have hb:=(affineIndependent_iff_linearIndependent_vsub ℝ V.points (0:Fin (n+1))).mp V.independent
  let e:Fin n ≃ {i:Fin (n+1) // i≠0} :=
   {toFun:=fun i=>⟨i.succ,xSn i⟩
    invFun:=fun i=>i.1.pred i.2
    left_inv:=fun i=>Fin.pred_succ i
    right_inv:=fun i=>Subtype.ext (Fin.succ_pred i.1 i.2) }
  have ha:w=(fun p:{i:Fin (n+1) // i≠0}=>V.points p.1 -ᵥ V.points 0)∘e:=by
   ext i j;simp[w,h3,e]
  rw[ha];exact hb.comp e e.injective
 let L:(Fin n->ℝ) →ₗ[ℝ] (Fin n->ℝ) :=
  {toFun:=fun x => ∑ i:Fin n,x i•w i
   map_add':=fun x y=>by simp[add_smul,xSa]
   map_smul':=fun c x=>by simp[Finset.smul_sum,mul_smul] }
 have h6:Function.Injective L:=by
  rw[← LinearMap.ker_eq_bot,Submodule.eq_bot_iff];intro x hx;rw[LinearMap.mem_ker] at hx;have h0:=Fintype.linearIndependent_iff.mp hc x hx;ext i;exact h0 i
 have h9:Function.Bijective L :=
  ⟨h6,LinearMap.injective_iff_surjective.mp h6⟩
 let Le:(Fin n->ℝ) ≃ₗ[ℝ] (Fin n->ℝ):=LinearEquiv.ofBijective L h9
 let A:(Fin n->ℝ) ≃ᵃ[ℝ] (Fin n->ℝ) :=
  Le.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ h3)
 have h5:∀ x:Fin n->ℝ,A x=h3 + ∑ i:Fin n,x i•w i:=by
  intro x;simp[A,Le,L,add_comm]
 have h2:∀ x:Fin n->ℝ,
   A x=xUv.affineCombination ℝ V.points (xCn (1 - ∑ i:Fin n,x i) x):=by
  intro x
  have h1 : ∑ j:Fin (n+1),xCn (1 - ∑ i:Fin n,x i) x j=1:=by
   rw[xSv];simp
  rw[Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ h1 h3];rw[Finset.weightedVSubOfPoint_apply,xSv];simp only[xCz,xCk,vsub_eq_sub,vadd_eq_add,h3,sub_self,smul_zero,zero_add];rw[h5,add_comm]
 have h4:A '' stdSimplex n=V.closedInterior:=by
  ext y;constructor
  {rintro ⟨x,⟨hx0,hx1⟩,rfl⟩;rw[h2]
   have h1 : ∑ j:Fin (n+1),xCn (1 - ∑ i:Fin n,x i) x j=1:=by
    rw[xSv];simp
   rw[V.affineCombination_mem_closedInterior_iff h1];intro j;refine xCs ?_ ?_ j
   {simp only[xCz,mem_Icc];exact ⟨by linarith,by linarith [Finset.sum_nonneg fun i (_:i∈xUv)=>hx0 i]⟩}
   {intro i;simp only[xCk,mem_Icc];exact ⟨hx0 i,(xSl (fun k _=>hx0 k) (xFu i)).trans hx1⟩}}
  {intro hy;refine ⟨A.symm y,?_,A.apply_symm_apply y⟩;set x:=A.symm y;have hd:A x=y:=A.apply_symm_apply y;rw[← hd,h2] at hy
   have h1 : ∑ j:Fin (n+1),xCn (1 - ∑ i:Fin n,x i) x j=1:=by
    rw[xSv];simp
   rw[V.affineCombination_mem_closedInterior_iff h1] at hy;refine ⟨fun i=>(hy i.succ).1,?_⟩;have h0:=(hy 0).1;simp only[xCz] at h0;linarith}
 have h8:A '' qe n=interior V.closedInterior:=by
  rw[← h4,← q0N];exact A.toContinuousAffineEquiv.toHomeomorph.image_interior (stdSimplex n)
 have h7:LinearMap.det A.linear.toLinearMap≠0:=by
  rw[← LinearEquiv.coe_det];exact Units.ne_zero _
 exact ⟨A,h4,h8,h7⟩
end Na
open scoped Topology BigOperators Classical ComplexConjugate
open Set Filter Metric MeasureTheory Complex
open N0 N3 N4 N5 N6 N8 N9 Na
namespace Nb
lemma z2 {n:ℕ} {K O:Set (Fin n->ℝ)}
  (hK:IsCompact K) (hO:IsOpen O) (h4:K⊆O) :
  ∃ χ:(Fin n->ℝ)->ℝ,XCd ℝ (⊤ : ℕ∞) χ/\xTs χ⊆O/\∀ x∈K,χ x=1:=by
 obtain ⟨s,ρ,h1,q1q,_,h0⟩ :=
  zo hK (fun _:Unit=>O) (fun _=>hO) (fun x hx=>mem_iUnion.mpr ⟨(),h4 hx⟩)
 refine ⟨fun x => ∑ u∈s,ρ u x,XCd.sum fun u _=>h1 u,?_,h0⟩
 have h2:Function.support (fun x => ∑ u∈s,ρ u x) ⊆ ⋃ u∈s,xTs (ρ u):=by
  intro x hx;simp only[xMs,ne_eq] at hx;by_contra hnot;apply hx
  refine xSz fun u hu=>xNt fun h =>
   hnot (mem_biUnion hu h)
 have h3:IsClosed (⋃ u∈s,xTs (ρ u)) :=
  s.finite_toSet.isClosed_biUnion fun u _=>isClosed_closure
 exact (closure_minimal h2 h3).trans (iUnion₂_subset fun u _=>q1q u)
lemma qF {n:ℕ} {O:Set (Fin n->ℝ)} (hO:IsOpen O)
  {f:(Fin n->ℝ)->ℂ} (hf:XCdo ℝ (⊤ : ℕ∞) f O)
  {χ:(Fin n->ℝ)->ℝ} (h3:XCd ℝ (⊤ : ℕ∞) χ) (h0:xTs χ⊆O) :
  XCd ℝ (⊤ : ℕ∞) (fun y=>if y∈O then (χ y:ℂ)*f y else 0):=by
 have h5:XCdo ℝ (⊤ : ℕ∞) (fun y=>(f y).re) O :=
  reCLM.contDiff.comp_contDiffOn hf
 have h4:XCdo ℝ (⊤ : ℕ∞) (fun y=>(f y).im) O :=
  imCLM.contDiff.comp_contDiffOn hf
 have h1:=(zr hO h5 h3 h0).1;have h2:=(zr hO h4 h3 h0).1
 have h6:(fun y=>if y∈O then (χ y:ℂ)*f y else 0) =
   fun y=>((if y∈O then (f y).re*χ y else 0:ℝ):ℂ) +
    I*((if y∈O then (f y).im*χ y else 0:ℝ):ℂ):=by
  ext y;split_ifs with hy
  {apply Complex.ext <;> simp[mul_comm]}
  {simp}
 rw[h6]
 exact (ofRealCLM.contDiff.comp h1).add
  (contDiff_const.mul (ofRealCLM.contDiff.comp h2))
lemma qY {r:ℝ} (hr:0 < r) {w:ℂ} (hw:w≠0) (s:ℂ) :
  ((r:ℂ)*w)^s=(r:ℂ)^s*Complex.exp (s*Complex.log w):=by
 have h0:(r:ℂ)≠0:=ofReal_ne_zero.mpr hr.ne';rw[cpow_def_of_ne_zero (mul_ne_zero h0 hw),cpow_def_of_ne_zero h0,log_ofReal_mul hr hw,ofReal_log hr.le,add_mul,exp_add,mul_comm (Complex.log w) s]
lemma z7 {n:ℕ} (γ:Fin n->ℕ) {y:Fin n->ℝ} (hy:∀ i,0 < y i) (s:ℂ) :
  (q14 γ (q0 y))^s = ∏ i:Fin n,(y i:ℂ)^((γ i:ℂ)*s):=by
 have q17:0 < ∏ i:Fin n,y i^γ i:=xPp fun i _=>pow_pos (hy i) _
 have h1:q14 γ (q0 y)=((∏ i:Fin n,y i^γ i:ℝ):ℂ):=by
  unfold q14;simp[q0,ofReal_prod,ofReal_pow]
 rw[h1,cpow_def_of_ne_zero (ofReal_ne_zero.mpr q17.ne')]
 have h0:Complex.log ((∏ i:Fin n,y i^γ i:ℝ):ℂ) =
   ∑ i:Fin n,(γ i:ℂ)*Complex.log (y i:ℂ):=by
  rw[← ofReal_log q17.le,Real.log_prod fun i _=>(pow_pos (hy i) _).ne'];push_cast;refine xSc rfl fun i _ => ?_
  rw[Real.log_pow,ofReal_mul,ofReal_natCast,ofReal_log (hy i).le]
 rw[h0,Finset.sum_mul,exp_sum];refine xPc rfl fun i _ => ?_
 rw[cpow_def_of_ne_zero (ofReal_ne_zero.mpr (hy i).ne'),mul_assoc,mul_comm (Complex.log (y i:ℂ)) s,← mul_assoc,mul_comm ((γ i:ℂ)*s)]
lemma q0l {w:ℂ} (hw:0 < w.im) :
  Complex.log w=Complex.log (-I*w)+((Real.pi/2:ℝ):ℂ)*I:=by
 have h6:w≠0:=fun h=>by rw[h,zero_im] at hw;linarith
 have h3 : -I*w≠0:=mul_ne_zero (neg_ne_zero.mpr I_ne_zero) h6
 have h4:0 < (-I*w).re:=by simpa using hw
 have h0 : |Complex.arg (-I*w)| < Real.pi/2 :=
  abs_arg_lt_pi_div_two_iff.mpr (Or.inl h4)
 have h5:Complex.exp (Complex.log (-I*w)+((Real.pi/2:ℝ):ℂ)*I)=w:=by
  rw[exp_add,exp_log h3,ofReal_div,ofReal_ofNat,exp_pi_div_two_mul_I]
  linear_combination -w*I_sq
 have h1 : -Real.pi < (Complex.log (-I*w)+((Real.pi/2:ℝ):ℂ)*I).im:=by
  simp only[add_im,log_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_one,mul_zero,add_zero];linarith [(abs_lt.mp h0).1,Real.pi_pos]
 have h2:(Complex.log (-I*w)+((Real.pi/2:ℝ):ℂ)*I).im ≤ Real.pi:=by
  simp only[add_im,log_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_one,mul_zero,add_zero];linarith [(abs_lt.mp h0).2]
 conv_lhs=>rw[← h5]
 rw[log_exp h1 h2]
lemma q0F {w:ℂ} (hw:w.im < 0) :
  Complex.log w=Complex.log (I*w)-((Real.pi/2:ℝ):ℂ)*I:=by
 have h6:w≠0:=fun h=>by rw[h,zero_im] at hw;linarith
 have h3:I*w≠0:=mul_ne_zero I_ne_zero h6
 have h4:0 < (I*w).re:=by simp;linarith
 have h0 : |Complex.arg (I*w)| < Real.pi/2 :=
  abs_arg_lt_pi_div_two_iff.mpr (Or.inl h4)
 have h5:Complex.exp (Complex.log (I*w)-((Real.pi/2:ℝ):ℂ)*I)=w:=by
  rw[sub_eq_add_neg,exp_add,exp_log h3,← neg_mul,
   show -((Real.pi/2:ℝ):ℂ)*I = -(((Real.pi/2:ℝ):ℂ)*I) by ring,
   exp_neg,ofReal_div,ofReal_ofNat,exp_pi_div_two_mul_I]
  field_simp[I_ne_zero]
 have h1 : -Real.pi < (Complex.log (I*w)-((Real.pi/2:ℝ):ℂ)*I).im:=by
  simp only[sub_im,log_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_one,mul_zero,add_zero];linarith [(abs_lt.mp h0).1]
 have h2:(Complex.log (I*w)-((Real.pi/2:ℝ):ℂ)*I).im ≤ Real.pi:=by
  simp only[sub_im,log_im,mul_im,ofReal_re,ofReal_im,I_re,I_im,mul_one,mul_zero,add_zero];linarith [(abs_lt.mp h0).2,Real.pi_pos]
 conv_lhs=>rw[← h5]
 rw[log_exp h1 h2]
lemma z9 {z:ℂ} (hz:z∈slitPlane) :
  ContDiffAt ℝ (⊤ : ℕ∞) Complex.log z:=by
 have hd:DifferentiableOn ℂ Complex.log slitPlane:=fun w hw =>
  (hasDerivAt_log hw).differentiableAt.differentiableWithinAt
 exact ((hd.analyticOnNhd isOpen_slitPlane z hz).contDiffAt.restrict_scalars ℝ).of_le le_top
lemma qI {n:ℕ} {H:(Fin n->ℂ)->ℂ}
  (h1:Q0 H univ) {x₀:Fin n->ℝ} (h2:H (q0 x₀)≠0) :
  ∀ p:Fin n->ℝ,¬ ∀ᶠ x in 𝓝 p,H (q0 x)=0:=by
 intro p h3;set R:ℝ:=‖x₀-p‖ + 1
 have hR:0 < R:=by positivity
 have h0:=zD hR (h1.mono (subset_univ _)) h3 x₀ (by rw[xMb,xDn];linarith);exact h2 h0
lemma qX {n:ℕ} {U:(Fin n->ℂ)->ℂ} {r:ℝ} (hr:0 < r)
  (h4:Q0 U (ball 0 r)) (h5:∀ y∈ball (0:Fin n->ℝ) r,U (q0 y)≠0) :
  (∀ y∈ball (0:Fin n->ℝ) r,0 < (U (q0 y)).re) ∨
  (∀ y∈ball (0:Fin n->ℝ) r,(U (q0 y)).re < 0):=by
 have h0:∀ y∈ball (0:Fin n->ℝ) r,(U (q0 y)).re≠0:=fun y hy hre =>
  h5 y hy (Complex.ext hre (h4.2 y hy))
 have h2:XCo (fun y=>(U (q0 y)).re) (ball 0 r) :=
  continuous_re.comp_continuousOn h4.q1a
 have h3:=(convex_ball (0:Fin n->ℝ) r).isPreconnected
 rcases lt_or_gt_of_ne (h0 0 (xBs hr)) with hneg0 | hpos0
 {right;intro y hy;by_contra hge;have q17:0 < (U (q0 y)).re:=lt_of_le_of_ne (not_lt.mp hge) (Ne.symm (h0 y hy))
  have h1:(0:ℝ)∈(fun z=>(U (q0 z)).re) '' ball 0 r :=
   h3.intermediate_value (xBs hr) hy h2 ⟨hneg0.le,q17.le⟩
  obtain ⟨z,hz,h7⟩:=h1;exact h0 z hz h7}
 {left;intro y hy;by_contra hle;have h6:(U (q0 y)).re < 0:=lt_of_le_of_ne (not_lt.mp hle) (h0 y hy)
  have h1:(0:ℝ)∈(fun z=>(U (q0 z)).re) '' ball 0 r :=
   h3.intermediate_value hy (xBs hr) h2 ⟨h6.le,hpos0.le⟩
  obtain ⟨z,hz,h7⟩:=h1;exact h0 z hz h7}
lemma q0E {α:Type*} (l:List α) (f:α->ℂ->ℂ)
  (hm:∀ a∈l,Meromorphic (f a))
  {h0:ℂ} {B : ℤ} (h3:∀ a∈l,(B:WithTop ℤ) ≤ xMo (f a) h0) :
  Meromorphic (fun s=>(l.map fun a=>f a s).sum) ∧
  (B:WithTop ℤ) ≤ xMo (fun s=>(l.map fun a=>f a s).sum) h0:=by
 induction l with
 | nil =>
  refine ⟨fun _=>MeromorphicAt.const 0 _,?_⟩;simp only[List.map_nil,List.sum_nil]
  have h7:xMo (fun _:ℂ=>(0:ℂ)) h0 = ⊤ :=
   meromorphicOrderAt_eq_top_iff.mpr (Filter.Eventually.of_forall fun _=>rfl)
  rw[h7];exact le_top
 | cons a l ih =>
  obtain ⟨h4,h1⟩:=ih (fun b hb=>hm b (xLc a hb))
   (fun b hb=>h3 b (xLc a hb))
  have h5:=hm a (xLs ..);have h2:=h3 a (xLs ..)
  have h6:(fun s=>((a :: l).map fun b=>f b s).sum)=f a+fun s=>(l.map fun b=>f b s).sum:=by
   ext s;simp
  rw[h6];refine ⟨fun s=>(h5 s).add (h4 s),?_⟩;exact (le_min h2 h1).trans (meromorphicOrderAt_add (h5 h0) (h4 h0))
theorem main_proof :
  ∀ (n m:ℕ) (V:Affine.Simplex ℝ (Fin n->ℝ) n)
   (a:Fin m->Fin n->ℂ) (b:Fin m->ℂ),
  (∀ x∈interior V.closedInterior,OMA.S_mo_480687.factorProduct a b x≠0) →
  ∀ E:(Fin n->ℂ)->ℂ,Differentiable ℂ E →
  ∃ F:ℂ->ℂ,Meromorphic F ∧
   (∀ s:ℂ,0 ≤ s.re->F s = ∫ x in V.closedInterior,(OMA.S_mo_480687.factorProduct a b x)^s*E (fun i=>(x i:ℂ))) ∧
   ∀ k:ℕ,0 < k →
    ((-(n : ℤ) : ℤ):WithTop ℤ) ≤ xMo F (-(k:ℂ)):=by
 intro n m V a b kt E k1
 rcases Nat.eq_zero_or_pos n with rfl | _
 {have jv:V.closedInterior=Set.univ:=by
   obtain ⟨A,j9,_,_⟩:=zW V;ext x;simp only[mem_univ,iff_true];rw[← j9];exact ⟨A.symm x,⟨fun i=>i.elim0,by simp⟩,A.apply_symm_apply x⟩
  have jN:OMA.S_mo_480687.factorProduct a b 0≠0:=by
   apply kt 0;rw[jv,interior_univ];trivial
  let c:ℂ:=OMA.S_mo_480687.factorProduct a b 0;let F:ℂ->ℂ:=fun s=>(volume.real V.closedInterior:ℝ)•(c^s*E 0)
  have jC:XAo ℂ F Set.univ:=by
   intro s _
   have kz:F=fun z=>((volume.real V.closedInterior:ℝ):ℂ)*(Complex.exp (Complex.log c*z)*E 0):=by
    ext z;dsimp only[F];rw[real_smul,cpow_def_of_ne_zero jN]
   rw[kz];exact xAc.mul ((xAc.mul xAi).cexp.mul xAc)
  refine ⟨F,fun s=>(jC s trivial).meromorphicAt,fun s _ => ?_,fun k _ => ?_⟩
  {have kq:∀ x∈V.closedInterior,
     (OMA.S_mo_480687.factorProduct a b x)^s*E (fun i=>(x i:ℂ))=c^s*E 0:=by
    intro x _;rw[Subsingleton.elim x 0,Subsingleton.elim (fun i:Fin 0=>((0:Fin 0->ℝ) i:ℂ)) 0]
   rw[xSi (by rw[jv];exact MeasurableSet.univ) kq,setIntegral_const]}
  {have h0:=(jC (-(k:ℂ)) trivial).meromorphicOrderAt_nonneg;simpa using h0}}
 ·
  obtain ⟨A,j9,jT,jS⟩:=zW V;have j8:0 < |LinearMap.det A.linear.toLinearMap| := abs_pos.mpr jS
  let j7:(Fin n->ℂ)->(Fin n->ℂ):=fun z k =>
   (A 0 k:ℂ) + ∑ i:Fin n,z i*((A.linear (xPi i 1) k:ℝ):ℂ)
  have hK:∀ x:Fin n->ℝ,j7 (q0 x)=q0 (A x):=by
   intro x;ext k
   have kR:A x=A 0 + ∑ i:Fin n,x i•A.linear (xPi i 1):=by
    have kf:x = ∑ i:Fin n,x i•xPi i (1:ℝ):=by
     ext j;simp[Finset.sum_apply,Pi.single_apply]
    have kL:A.linear x = ∑ i:Fin n,x i•A.linear (xPi i 1):=by
     conv_lhs=>rw[kf]
     rw[map_sum];refine xSc rfl fun i _=>map_smul A.linear (x i) _
    have kI:A x=A.linear x+A 0:=by
     have:=A.map_vadd (0:Fin n->ℝ) x;simpa[vadd_eq_add,add_comm] using this
    rw[kI,kL,add_comm]
   rw[kR];simp[j7,q0,Finset.sum_apply]
  have kE:Q1 j7 univ univ :=
   Q1.pi (fun k=>(Q0.q15 (A 0 k) _).add (Q0.finsetSum xUv fun i _=>(Q0.q16 i _).mul (Q0.q15 (A.linear (xPi i 1) k) _)))
    fun _ _=>trivial
  have hD:XAo ℂ j7 univ:=by
   let jO:(Fin n->ℂ) →ₗ[ℂ] (Fin n->ℂ) :=
    {toFun:=fun z k => ∑ i:Fin n,z i*((A.linear (xPi i 1) k:ℝ):ℂ)
     map_add':=fun x y=>by ext k;simp[add_mul,xSa]
     map_smul':=fun c x=>by ext k;simp[Finset.mul_sum,mul_assoc] }
   have kz:j7=fun z=>(fun k=>(A 0 k:ℂ))+jO.toContinuousLinearMap z:=by
    ext z k;simp[j7,jO]
   rw[kz];exact fun z _=>xAc.add (jO.toContinuousLinearMap.analyticAt z)
  let P:(Fin n->ℂ)->ℂ:=fun z => ∏ j:Fin m,(b j + ∑ k:Fin n,a j k*j7 z k)
  let j4:(Fin n->ℂ)->ℂ:=fun z =>
   ∏ j:Fin m,(conj (b j) + ∑ k:Fin n,conj (a j k)*j7 z k)
  let u:(Fin n->ℂ)->ℂ:=fun z=>(P z+j4 z)/2
  let v:(Fin n->ℂ)->ℂ:=fun z=>(P z-j4 z)/(2*I)
  have js:∀ x:Fin n->ℝ,P (q0 x)=OMA.S_mo_480687.factorProduct a b (A x):=by
   intro x;simp[P,OMA.S_mo_480687.factorProduct,hK,q0]
  have hE:∀ x:Fin n->ℝ,j4 (q0 x)=conj (P (q0 x)):=by
   intro x;simp only[P,j4,map_prod,map_add,map_sum,map_mul];refine xPc rfl fun j _ => ?_
   congr 1;refine xSc rfl fun k _ => ?_
   rw[hK,q0,conj_ofReal]
  have jx:∀ x:Fin n->ℝ,u (q0 x)=((P (q0 x)).re:ℂ):=by
   intro x;simp only[u,hE,add_conj];field_simp;push_cast;rfl
  have jo:∀ x:Fin n->ℝ,v (q0 x)=((P (q0 x)).im:ℂ):=by
   intro x;simp only[v,hE,sub_conj];have kU:(2*I:ℂ)≠0:=mul_ne_zero two_ne_zero I_ne_zero;field_simp[kU];push_cast;ring
  have he:∀ x:Fin n->ℝ,P (q0 x)=u (q0 x)+I*v (q0 x):=by
   intro x;rw[jx,jo];apply Complex.ext <;> simp
  have hF:∀ x∈qe n,P (q0 x)≠0:=by
   intro x hx;rw[js];exact kt (A x) (jT ▸ mem_image_of_mem A hx)
  have je:XAo ℂ P univ:=fun z _ =>
   xAp xUv fun j _ =>
    xAc.add (xAs xUv fun k _=>xAc.mul (((xCp (R:=ℂ) (φ:=fun _:Fin n=>ℂ) k).analyticAt _).comp (hD z trivial)))
  have hO:XAo ℂ j4 univ:=fun z _ =>
   xAp xUv fun j _ =>
    xAc.add (xAs xUv fun k _=>xAc.mul (((xCp (R:=ℂ) (φ:=fun _:Fin n=>ℂ) k).analyticAt _).comp (hD z trivial)))
  have k8:Q0 u univ :=
   ⟨fun x _=>((je _ trivial).add (hO _ trivial)).div xAc two_ne_zero,
    fun x _=>by rw[jx];exact ofReal_im _⟩
  have ka:Q0 v univ :=
   ⟨fun x _=>((je _ trivial).sub (hO _ trivial)).div xAc (mul_ne_zero two_ne_zero I_ne_zero),
    fun x _=>by rw[jo];exact ofReal_im _⟩
  let hR:(Fin n->ℂ)->ℂ:=if ∃ x∈qe n,u (q0 x)≠0 then u else fun _=>1
  let hX:(Fin n->ℂ)->ℂ:=if ∃ x∈qe n,v (q0 x)≠0 then v else fun _=>1
  have hp:Q0 hR univ:=by
   dsimp[hR];split_ifs;exact k8;exact Q0.q15 1 _
  have hu:Q0 hX univ:=by
   dsimp[hX];split_ifs;exact ka;exact Q0.q15 1 _
  have jY:∀ p:Fin n->ℝ,¬ ∀ᶠ x in 𝓝 p,hR (q0 x)=0:=by
   dsimp[hR];split_ifs with h
   {obtain ⟨x₀,_,hH⟩:=h;exact qI k8 hH}
   {intro p h0;have:=h0.self_of_nhds;simp at this}
  have k3:∀ p:Fin n->ℝ,¬ ∀ᶠ x in 𝓝 p,hX (q0 x)=0:=by
   dsimp[hX];split_ifs with h
   {obtain ⟨x₀,_,hH⟩:=h;exact qI ka hH}
   {intro p h0;have:=h0.self_of_nhds;simp at this}
  let hM:(Fin n->ℂ)->ℂ:=fun z=>1 - ∑ i:Fin n,z i
  have h8:Q0 hM univ :=
   (Q0.q15 1 _).sub (Q0.finsetSum xUv fun i _=>Q0.q16 i _)
  have jJ:∀ p:Fin n->ℝ,¬ ∀ᶠ x in 𝓝 p,hM (q0 x)=0 :=
   qI h8 (x₀:=0) (by simp[hM,q0])
  let hT:(Fin n->ℂ)->ℂ:=fun z => ∏ i:Fin n,z i
  have h7:Q0 hT univ :=
   Q0.finsetProd xUv fun i _=>Q0.q16 i _
  have jy:∀ p:Fin n->ℝ,¬ ∀ᶠ x in 𝓝 p,hT (q0 x)=0 :=
   qI h7 (x₀:=fun _=>1) (by simp[hT,q0])
  let kd:(Fin n->ℂ)->ℂ:=fun z=>(hR z*hX z)*(hM z*hT z)
  have jI:Q0 kd univ:=(hp.mul hu).mul (h8.mul h7)
  have hQ:∀ {F₁ F₂:(Fin n->ℂ)->ℂ},Q0 F₁ univ->Q0 F₂ univ →
    (∀ p,¬ ∀ᶠ x in 𝓝 p,F₁ (q0 x)=0)->(∀ p,¬ ∀ᶠ x in 𝓝 p,F₂ (q0 x)=0) →
    ∀ p,¬ ∀ᶠ x in 𝓝 p,(F₁ (q0 x)*F₂ (q0 x))=0:=fun h1 h2 h1nz h2nz p =>
   zb zero_lt_one (h1.mono (subset_univ _)) (h2.mono (subset_univ _)) (h1nz p) (h2nz p)
  have jL:∀ p:Fin n->ℝ,¬ ∀ᶠ x in 𝓝 p,kd (q0 x)=0 :=
   hQ (hp.mul hu) (h8.mul h7)
    (hQ hp hu jY k3)
    (hQ h8 h7 jJ jy)
  let ψ:(Fin n->ℝ)->ℝ:=qb 0 8
  obtain ⟨kx,jw,k2⟩:=q0P isOpen_univ jI (fun p _=>jL p)
   (qm 0 8) (subset_univ _)
   (q3 (qf (by norm_num:(0:ℝ) < 8)))
  have hd:∀ c∈kx,Q2 (hR∘c.π) c.r/\Q2 (hX∘c.π) c.r ∧
    Q2 (hM∘c.π) c.r/\∀ i:Fin n,Q2 (fun z=>c.π z i) c.r:=by
   intro c hc;have hg:=jw.q19 c hc
   have h1:=Q2.q1f c.hr ((hp.mul hu).comp hg)
    ((h8.mul h7).comp hg) (k2 c hc)
   have h2:=Q2.q1f c.hr (hp.comp hg) (hu.comp hg) h1.1;have h3:=Q2.q1f c.hr (h8.comp hg) (h7.comp hg) h1.2;exact ⟨h2.1,h2.2,h3.1,fun i=>Q2.q1c xUv c.hr (fun j _=>(Q0.q16 j univ).comp hg) h3.2 i (xFu i)⟩
  let Gs:List ((Fin n->ℂ)->ℂ):=hM :: (List.finRange n).map fun i z=>z i
  obtain ⟨kN,jp,jt⟩:=jw.q1h isOpen_univ Gs
   (fun G hG=>by
    rcases List.mem_cons.mp hG with rfl | hG'
    {exact h8}
    {obtain ⟨i,_,rfl⟩:=xLm.mp hG';exact Q0.q16 i univ})
   (fun c hc G hG=>by
    rcases List.mem_cons.mp hG with rfl | hG'
    {exact (hd c hc).2.2.1}
    {obtain ⟨i,_,rfl⟩:=xLm.mp hG';exact (hd c hc).2.2.2 i})
  have ky:{x∈(univ:Set (Fin n->ℝ)) | ∀ G∈Gs,0 < (G (q0 x)).re}=qe n:=by
   ext x;simp only[mem_ofPred_eq,mem_univ,true_and,Gs,List.forall_mem_cons,xLm,List.mem_finRange,true_and,forall_exists_index,forall_apply_eq_imp_iff,hM,q0,sub_re,one_re,ofReal_re,qe]
   have jW:(∑ i:Fin n,(x i:ℂ)).re = ∑ i:Fin n,x i:=by
    rw[← ofReal_sum,ofReal_re]
   rw[jW];constructor
   {rintro ⟨h1,h2⟩;exact ⟨h2,by linarith⟩}
   {rintro ⟨h1,h2⟩;exact ⟨by linarith,h1⟩}
  rw[ky] at jt
  obtain ⟨cs,hZ,jF,_⟩:=zQ jt hR hX []
   (fun c hc=>(hd c (jp c hc)).1)
   (fun c hc=>(hd c (jp c hc)).2.1)
   (fun _ _ _ h=>by simp at h)
  have jP:XAo ℂ E univ :=
   zc k1.differentiableOn isOpen_univ
  have ha:∀ c∈cs,∃ jk:ℂ->ℂ,Meromorphic jk ∧
    (∀ s:ℂ,0 ≤ s.re->jk s = ∫ y in q2 c.r,(((∏ i:Fin n,y i^c.ν i)*c.φ y:ℝ):ℂ)*((P (c.π (q0 y)))^s*E (j7 (c.π (q0 y))))) ∧
    (∀ hP:ℂ,((-(n : ℤ) : ℤ):WithTop ℤ) ≤ xMo jk hP):=by
   intro c hc;have hg:=hZ.q19 c hc
   have jh:XCdo ℝ (⊤ : ℕ∞) (fun y:Fin n->ℝ=>E (j7 (c.π (q0 y)))) (ball 0 c.r):=by
    intro y hy
    have kC:XAa ℂ (fun z=>E (j7 (c.π z))) (q0 y) :=
     (jP _ trivial).comp ((hD _ trivial).comp (hg.1 y hy))
    exact ((kC.contDiffAt.restrict_scalars ℝ).of_le le_top).comp y
     q0m.contDiffAt |>.contDiffWithinAt
   let Φ:(Fin n->ℝ)->ℂ:=fun y=>if y∈ball 0 c.r then (c.φ y:ℂ)*E (j7 (c.π (q0 y))) else 0
   have kg:XCd ℝ (⊤ : ℕ∞) Φ:=qF xOb jh c.q1o c.q1n
   have jM:xTs Φ⊆ball 0 c.r:=by
    refine (closure_minimal (fun y hy => ?_) isClosed_closure).trans c.q1n;simp only[xMs,Φ,ne_eq] at hy
    split_ifs at hy with hb
    {exact subset_closure (xMs.mpr fun h0=>hy (by simp[h0]))}
    {exact absurd rfl hy}
   have kk:∃ (γ:Fin n->ℕ) (kr:(Fin n->ℝ)->ℂ),
     XCd ℝ (⊤ : ℕ∞) kr ∧
     ∀ y∈q2 c.r,y∈xTs c.φ->∀ s:ℂ,
      (P (c.π (q0 y)))^s =
       (∏ i:Fin n,(y i:ℂ)^((γ i:ℂ)*s))*Complex.exp (s*kr y):=by
    have ju:IsCompact (xTs c.φ):=q3 c.q1n
    obtain ⟨hB,hC,hn,hw⟩ :=
     z2 ju xOb c.q1n
    by_cases jG:∃ x∈qe n,v (q0 x)≠0
    {by_cases jq:∃ x∈qe n,u (q0 x)≠0
     ·
      have h9:=jF c hc;simp only[hR,hX,jq,jG,↓reduceIte] at h9
      have jE:∃ (α_u α_v:Fin n->ℕ) (U V:(Fin n->ℂ)->ℂ),
        Q0 U (ball 0 c.r)/\Q0 V (ball 0 c.r) ∧
        (∀ y∈ball (0:Fin n->ℝ) c.r,U (q0 y)≠0) ∧
        (∀ y∈ball (0:Fin n->ℝ) c.r,V (q0 y)≠0) ∧
        (∀ y∈ball (0:Fin n->ℝ) c.r,u (c.π (q0 y))=q14 α_u (q0 y)*U (q0 y)) ∧
        (∀ y∈ball (0:Fin n->ℝ) c.r,v (c.π (q0 y))=q14 α_v (q0 y)*V (q0 y)) ∧
        ((∀ i,α_u i ≤ α_v i)\/(∀ i,α_v i ≤ α_u i)):=by
       rcases h9 with ⟨jB,j3,U,V,hU,hV,hUne,hVne,hi,hh,hle⟩ |
         ⟨j3,jB,V,U,hV,hU,hVne,hUne,hh,hi,hle⟩
       {exact ⟨jB,j3,U,V,hU,hV,hUne,hVne,hi,hh,Or.inl hle⟩}
       {exact ⟨jB,j3,U,V,hU,hV,hUne,hVne,hi,hh,Or.inr hle⟩}
      obtain ⟨jB,j3,U,V,hA,ht,j0,hN,hi,hh,ki⟩:=jE;let γ:Fin n->ℕ:=fun i=>min (jB i) (j3 i)
      let kA:(Fin n->ℂ)->ℂ:=fun z=>q14 (fun i=>jB i-γ i) z*U z
      let j5:(Fin n->ℂ)->ℂ:=fun z=>q14 (fun i=>j3 i-γ i) z*V z
      let W:(Fin n->ℝ)->ℂ:=fun y=>kA (q0 y)+I*j5 (q0 y)
      have hj:Q0 kA (ball 0 c.r):=(Q0.q14 _ _).mul hA;have hm:Q0 j5 (ball 0 c.r):=(Q0.q14 _ _).mul ht
      have kb:XCdo ℝ (⊤ : ℕ∞) W (ball 0 c.r):=by
       have h1:XCdo ℝ (⊤ : ℕ∞) (fun y=>kA (q0 y)) (ball 0 c.r):=by
        intro y hy;have kH:=(ofRealCLM.contDiff.comp_contDiffOn hj.q1b) y hy;refine kH.congr (fun z hz => ?_) (by apply Complex.ext <;> simp[hj.2 y hy]);apply Complex.ext <;> simp[hj.2 z hz]
       have h2:XCdo ℝ (⊤ : ℕ∞) (fun y=>j5 (q0 y)) (ball 0 c.r):=by
        intro y hy;have kH:=(ofRealCLM.contDiff.comp_contDiffOn hm.q1b) y hy;refine kH.congr (fun z hz => ?_) (by apply Complex.ext <;> simp[hm.2 y hy]);apply Complex.ext <;> simp[hm.2 z hz]
       exact h1.add (contDiffOn_const.mul h2)
      have jm:∀ y∈ball (0:Fin n->ℝ) c.r,W y≠0:=by
       intro y hy h0;have j2:=congrArg Complex.re h0;have jz:=congrArg Complex.im h0;simp only[W,add_re,mul_re,I_re,zero_mul,I_im,one_mul,hm.2 y hy,xS0,add_im,mul_im,hj.2 y hy,zero_add,zero_re,zero_im] at j2 jz
       rcases ki with hle | hle
       {have jQ:(fun i=>jB i-γ i)=0:=by ext i;simp[γ,min_eq_left (hle i)]
        have kT:U (q0 y)=0:=by
         apply Complex.ext
         {simpa[kA,jQ,q0y] using j2}
         {exact hA.2 y hy}
        exact j0 y hy kT}
       {have jQ:(fun i=>j3 i-γ i)=0:=by ext i;simp[γ,min_eq_right (hle i)]
        have kY:V (q0 y)=0:=by
         apply Complex.ext
         {simpa[j5,jQ,q0y] using jz}
         {exact ht.2 y hy}
        exact hN y hy kY}
      have kB:∀ y∈ball (0:Fin n->ℝ) c.r,P (c.π (q0 y))=q14 γ (q0 y)*W y:=by
       intro y hy;rw[hg.eq_realEmb hy,he,← hg.eq_realEmb hy,hi y hy,hh y hy]
       have kZ:q14 jB (q0 y)=q14 γ (q0 y)*q14 (fun i=>jB i-γ i) (q0 y):=by
        rw[← q0X];congr 1;ext i;exact (Nat.add_sub_of_le (xMl _ _)).symm
       have kV:q14 j3 (q0 y)=q14 γ (q0 y)*q14 (fun i=>j3 i-γ i) (q0 y):=by
        rw[← q0X];congr 1;ext i;exact (Nat.add_sub_of_le (xMr0 _ _)).symm
       rw[kZ,kV];dsimp[W,kA,j5];ring
      have k7:IsCompact (xTs c.φ∩qk n):=by
       have kX:IsClosed (qk n):=by
        have kz:qk n = ⋂ i:Fin n,{y:Fin n->ℝ | 0 ≤ y i}:=by
         ext y;simp[qk]
        rw[kz];exact isClosed_iInter fun i=>isClosed_le xCc (xCa i)
       exact ju.inter_right kX
      rcases qX c.hr ht hN with hVpos | hVneg
      ·
       let Z:(Fin n->ℝ)->ℂ:=fun y => -I*W y
       let O:Set (Fin n->ℝ):={y∈ball 0 c.r | Z y∈slitPlane}
       have hY:XCdo ℝ (⊤ : ℕ∞) Z (ball 0 c.r):=contDiffOn_const.mul kb
       have hq:IsOpen O:=by
        rw[isOpen_iff_mem_nhds];intro y ⟨h5,hyz⟩
        exact Filter.inter_mem (xOb.mem_nhds h5)
         ((hY.continuousOn.continuousAt (xOb.mem_nhds h5)).preimage_mem_nhds (isOpen_slitPlane.mem_nhds hyz))
       have v0:xTs c.φ∩qk n⊆O:=by
        intro y ⟨hf,hynn⟩;have h5:=c.q1n hf;refine ⟨h5,?_⟩;have ko:Z y≠0:=mul_ne_zero (neg_ne_zero.mpr I_ne_zero) (jm y h5)
        have ks:0 ≤ (Z y).re:=by
         have jc:(Z y).re=(j5 (q0 y)).re:=by
          simp[Z,W,hj.2 y h5,hm.2 y h5]
         rw[jc]
         have ho:j5 (q0 y)=((∏ i,y i^(j3 i-γ i):ℝ):ℂ)*V (q0 y):=by
          simp[j5,q14,q0,ofReal_prod,ofReal_pow]
         rw[ho,mul_re,ofReal_re,ofReal_im,zero_mul,xS0];exact mul_nonneg (xPn fun i _=>pow_nonneg (hynn i) _) (hVpos y h5).le
        by_cases j2:(Z y).re=0
        {right;intro jz;exact ko (Complex.ext j2 jz)}
        {left;exact lt_of_le_of_ne ks (Ne.symm j2)}
       obtain ⟨χ,jb,hL,hW⟩:=z2 k7 hq v0
       have hv:XCdo ℝ (⊤ : ℕ∞) (fun y=>Complex.log (Z y)) O:=fun y hy =>
        (z9 hy.2).comp_contDiffWithinAt y
         ((hY.mono (fun _ h=>h.1)) y hy)
       have hk:XCdo ℝ (⊤ : ℕ∞) (fun y=>Complex.log (Z y)+((Real.pi/2:ℝ):ℂ)*I) O :=
        hv.add contDiffOn_const
       have jl:=qF hq hk jb hL;refine ⟨γ,_,jl,fun y hy hf s => ?_⟩;have h5:=q9 c.hr hy;have j6:y∈qk n:=fun i=>(hy i trivial).1.le
       have kF:y∈O:=v0 ⟨hf,j6⟩;rw[if_pos kF,hW y ⟨hf,j6⟩,ofReal_one,one_mul]
       have kn:0 < (W y).im:=by
        have ji:(W y).im=(j5 (q0 y)).re:=by simp[W,hj.2 y h5,hm.2 y h5]
        rw[ji]
        have ho:j5 (q0 y)=((∏ i,y i^(j3 i-γ i):ℝ):ℂ)*V (q0 y):=by
         simp[j5,q14,q0,ofReal_prod,ofReal_pow]
        rw[ho,mul_re,ofReal_re,ofReal_im,zero_mul,xS0];exact mul_pos (xPp fun i _=>pow_pos (hy i trivial).1 _) (hVpos y h5)
       have h6:0 < ∏ i:Fin n,y i^γ i:=xPp fun i _=>pow_pos (hy i trivial).1 _
       have h4:q14 γ (q0 y)=((∏ i:Fin n,y i^γ i:ℝ):ℂ):=by
        simp[q14,q0,ofReal_prod,ofReal_pow]
       rw[kB y h5,← q0l kn,h4,qY h6 (jm y h5) s,← h4,z7 γ (fun i=>(hy i trivial).1) s]
      ·
       let Z:(Fin n->ℝ)->ℂ:=fun y=>I*W y
       let O:Set (Fin n->ℝ):={y∈ball 0 c.r | Z y∈slitPlane}
       have hY:XCdo ℝ (⊤ : ℕ∞) Z (ball 0 c.r):=contDiffOn_const.mul kb
       have hq:IsOpen O:=by
        rw[isOpen_iff_mem_nhds];intro y ⟨h5,hyz⟩
        exact Filter.inter_mem (xOb.mem_nhds h5)
         ((hY.continuousOn.continuousAt (xOb.mem_nhds h5)).preimage_mem_nhds (isOpen_slitPlane.mem_nhds hyz))
       have v0:xTs c.φ∩qk n⊆O:=by
        intro y ⟨hf,hynn⟩;have h5:=c.q1n hf;refine ⟨h5,?_⟩;have ko:Z y≠0:=mul_ne_zero I_ne_zero (jm y h5)
        have ks:0 ≤ (Z y).re:=by
         have jc:(Z y).re = -(j5 (q0 y)).re:=by
          simp[Z,W,hj.2 y h5,hm.2 y h5]
         rw[jc]
         have ho:j5 (q0 y)=((∏ i,y i^(j3 i-γ i):ℝ):ℂ)*V (q0 y):=by
          simp[j5,q14,q0,ofReal_prod,ofReal_pow]
         rw[ho,mul_re,ofReal_re,ofReal_im,zero_mul,xS0];exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (xPn fun i _=>pow_nonneg (hynn i) _) (hVneg y h5).le)
        by_cases j2:(Z y).re=0
        {right;intro jz;exact ko (Complex.ext j2 jz)}
        {left;exact lt_of_le_of_ne ks (Ne.symm j2)}
       obtain ⟨χ,jb,hL,hW⟩:=z2 k7 hq v0
       have hv:XCdo ℝ (⊤ : ℕ∞) (fun y=>Complex.log (Z y)) O:=fun y hy =>
        (z9 hy.2).comp_contDiffWithinAt y
         ((hY.mono (fun _ h=>h.1)) y hy)
       have hk:XCdo ℝ (⊤ : ℕ∞) (fun y=>Complex.log (Z y)-((Real.pi/2:ℝ):ℂ)*I) O :=
        hv.sub contDiffOn_const
       have jl:=qF hq hk jb hL;refine ⟨γ,_,jl,fun y hy hf s => ?_⟩;have h5:=q9 c.hr hy;have j6:y∈qk n:=fun i=>(hy i trivial).1.le
       have kF:y∈O:=v0 ⟨hf,j6⟩;rw[if_pos kF,hW y ⟨hf,j6⟩,ofReal_one,one_mul]
       have kn:(W y).im < 0:=by
        have ji:(W y).im=(j5 (q0 y)).re:=by simp[W,hj.2 y h5,hm.2 y h5]
        rw[ji]
        have ho:j5 (q0 y)=((∏ i,y i^(j3 i-γ i):ℝ):ℂ)*V (q0 y):=by
         simp[j5,q14,q0,ofReal_prod,ofReal_pow]
        rw[ho,mul_re,ofReal_re,ofReal_im,zero_mul,xS0];exact mul_neg_of_pos_of_neg (xPp fun i _=>pow_pos (hy i trivial).1 _) (hVneg y h5)
       have h6:0 < ∏ i:Fin n,y i^γ i:=xPp fun i _=>pow_pos (hy i trivial).1 _
       have h4:q14 γ (q0 y)=((∏ i:Fin n,y i^γ i:ℝ):ℂ):=by
        simp[q14,q0,ofReal_prod,ofReal_pow]
       rw[kB y h5,← q0F kn,h4,qY h6 (jm y h5) s,← h4,z7 γ (fun i=>(hy i trivial).1) s]
     ·
      have j1:∀ x∈qe n,u (q0 x)=0:=by
       intro x hx;by_contra hne';exact jq ⟨x,hx,hne'⟩
      have kj:Q2 (v∘c.π) c.r:=by
       have h9:=jF c hc;simp only[hX,jG,↓reduceIte] at h9
       rcases h9 with ⟨_,j3,_,V,_,hV,_,hVne,_,hh,_⟩ |
         ⟨j3,_,V,_,hV,_,hVne,_,hh,_,_⟩
       {exact ⟨j3,V,hV,hVne,hh⟩}
       {exact ⟨j3,V,hV,hVne,hh⟩}
      obtain ⟨γ,V,ht,hN,hh⟩:=kj
      rcases qX c.hr ht hN with hVpos | hVneg
      {have hk:XCdo ℝ (⊤ : ℕ∞) (fun y=>((Real.log (V (q0 y)).re:ℝ):ℂ)+((Real.pi/2:ℝ):ℂ)*I) (ball 0 c.r) :=
        (ofRealCLM.contDiff.comp_contDiffOn (fun y hy=>(Real.contDiffAt_log.mpr (hVpos y hy).ne').comp_contDiffWithinAt y (ht.q1b y hy))).add
         contDiffOn_const
       refine ⟨γ,fun y=>if y∈ball 0 c.r then (hB y:ℂ)*(((Real.log (V (q0 y)).re:ℝ):ℂ)+((Real.pi/2:ℝ):ℂ)*I) else 0,qF xOb hk hC hn,fun y hy hf s => ?_⟩;have h5:=q9 c.hr hy;dsimp only;rw[if_pos h5,hw y hf,ofReal_one,one_mul]
       have jf:P (c.π (q0 y))=q14 γ (q0 y)*(I*V (q0 y)):=by
        have kD:v (c.π (q0 y))=q14 γ (q0 y)*V (q0 y):=hh y h5;rw[hg.eq_realEmb h5,he,j1 _ (hZ.q17 c hc y hy),zero_add,← hg.eq_realEmb h5,kD];ring
       have h6:0 < ∏ i:Fin n,y i^γ i:=xPp fun i _=>pow_pos (hy i trivial).1 _
       have h4:q14 γ (q0 y)=((∏ i:Fin n,y i^γ i:ℝ):ℂ):=by
        simp[q14,q0,ofReal_prod,ofReal_pow]
       have hS:Complex.log (I*V (q0 y)) =
         ((Real.log (V (q0 y)).re:ℝ):ℂ)+((Real.pi/2:ℝ):ℂ)*I:=by
        have jD:V (q0 y)=((V (q0 y)).re:ℂ):=Complex.ext rfl (ht.2 y h5)
        conv_lhs=>rw[jD]
        rw[mul_comm,log_ofReal_mul (hVpos y h5) I_ne_zero,ofReal_log (hVpos y h5).le,log_I];push_cast;ring
       rw[jf,h4,qY h6 (mul_ne_zero I_ne_zero (hN y h5)) s,hS,← h4,z7 γ (fun i=>(hy i trivial).1) s]}
      {have hk:XCdo ℝ (⊤ : ℕ∞) (fun y=>((Real.log (-(V (q0 y)).re):ℝ):ℂ)-((Real.pi/2:ℝ):ℂ)*I) (ball 0 c.r) :=
        (ofRealCLM.contDiff.comp_contDiffOn (fun y hy=>(Real.contDiffAt_log.mpr (neg_pos.mpr (hVneg y hy)).ne').comp_contDiffWithinAt y (ht.q1b.neg y hy))).sub contDiffOn_const
       refine ⟨γ,fun y=>if y∈ball 0 c.r then (hB y:ℂ)*(((Real.log (-(V (q0 y)).re):ℝ):ℂ)-((Real.pi/2:ℝ):ℂ)*I) else 0,qF xOb hk hC hn,fun y hy hf s => ?_⟩;have h5:=q9 c.hr hy;dsimp only;rw[if_pos h5,hw y hf,ofReal_one,one_mul]
       have jf:P (c.π (q0 y))=q14 γ (q0 y)*(I*V (q0 y)):=by
        have kD:v (c.π (q0 y))=q14 γ (q0 y)*V (q0 y):=hh y h5;rw[hg.eq_realEmb h5,he,j1 _ (hZ.q17 c hc y hy),zero_add,← hg.eq_realEmb h5,kD];ring
       have h6:0 < ∏ i:Fin n,y i^γ i:=xPp fun i _=>pow_pos (hy i trivial).1 _
       have h4:q14 γ (q0 y)=((∏ i:Fin n,y i^γ i:ℝ):ℂ):=by
        simp[q14,q0,ofReal_prod,ofReal_pow]
       have hS:Complex.log (I*V (q0 y)) =
         ((Real.log (-(V (q0 y)).re):ℝ):ℂ)-((Real.pi/2:ℝ):ℂ)*I:=by
        have jD:I*V (q0 y)=((-(V (q0 y)).re:ℝ):ℂ)*(-I):=by
         have h1:V (q0 y)=((V (q0 y)).re:ℂ):=Complex.ext rfl (ht.2 y h5)
         conv_lhs=>rw[h1]
         push_cast;ring
        conv_lhs=>rw[jD]
        rw[log_ofReal_mul (neg_pos.mpr (hVneg y h5)) (neg_ne_zero.mpr I_ne_zero),ofReal_log (neg_pos.mpr (hVneg y h5)).le,log_neg_I];push_cast;ring
       rw[jf,h4,qY h6 (mul_ne_zero I_ne_zero (hN y h5)) s,hS,← h4,z7 γ (fun i=>(hy i trivial).1) s]}}
    ·
     have hJ:∀ x∈qe n,v (q0 x)=0:=by
      intro x hx;by_contra hne';exact jG ⟨x,hx,hne'⟩
     have jq:∃ x∈qe n,u (q0 x)≠0:=by
      obtain ⟨x₀,hH⟩:=q0r n;refine ⟨x₀,hH,fun h0=>hF x₀ hH ?_⟩;rw[he,h0,hJ x₀ hH];simp
     have kp:Q2 (u∘c.π) c.r:=by
      have h9:=jF c hc;simp only[hR,jq,↓reduceIte] at h9
      rcases h9 with ⟨jB,_,U,_,hU,_,hUne,_,hi,_,_⟩ |
        ⟨_,jB,_,U,_,hU,_,hUne,_,hi,_⟩
      {exact ⟨jB,U,hU,hUne,hi⟩}
      {exact ⟨jB,U,hU,hUne,hi⟩}
     obtain ⟨γ,U,hA,j0,hi⟩:=kp
     rcases qX c.hr hA j0 with hUpos | hUneg
     {have hv:XCdo ℝ (⊤ : ℕ∞) (fun y=>Real.log (U (q0 y)).re) (ball 0 c.r):=by
       intro y hy;have hl:ContDiffAt ℝ (⊤ : ℕ∞) Real.log (U (q0 y)).re:=Real.contDiffAt_log.mpr (hUpos y hy).ne';exact hl.comp_contDiffWithinAt y (hA.q1b y hy)
      have hk:XCdo ℝ (⊤ : ℕ∞) (fun y=>((Real.log (U (q0 y)).re:ℝ):ℂ)) (ball 0 c.r) :=
       ofRealCLM.contDiff.comp_contDiffOn hv
      refine ⟨γ,fun y=>if y∈ball 0 c.r then (hB y:ℂ)*((Real.log (U (q0 y)).re:ℝ):ℂ) else 0,qF xOb hk hC hn,fun y hy hf s => ?_⟩;have h5:=q9 c.hr hy;dsimp only;rw[if_pos h5,hw y hf,ofReal_one,one_mul]
      have jf:P (c.π (q0 y))=q14 γ (q0 y)*U (q0 y):=by
       have kJ:u (c.π (q0 y))=q14 γ (q0 y)*U (q0 y):=hi y h5;rw[hg.eq_realEmb h5,he,hJ _ (hZ.q17 c hc y hy),mul_zero,add_zero,← hg.eq_realEmb h5,kJ]
      have h6:0 < ∏ i:Fin n,y i^γ i:=xPp fun i _=>pow_pos (hy i trivial).1 _
      have h4:q14 γ (q0 y)=((∏ i:Fin n,y i^γ i:ℝ):ℂ):=by
       simp[q14,q0,ofReal_prod,ofReal_pow]
      have jj:Complex.log (U (q0 y))=((Real.log (U (q0 y)).re:ℝ):ℂ):=by
       have jK:U (q0 y)=((U (q0 y)).re:ℂ):=Complex.ext rfl (hA.2 y h5)
       conv_lhs=>rw[jK]
       rw[ofReal_log (hUpos y h5).le]
      rw[jf,h4,qY h6 (j0 y h5) s,jj,← h4,z7 γ (fun i=>(hy i trivial).1) s]}
     {have hk:XCdo ℝ (⊤ : ℕ∞) (fun y=>((Real.log (-(U (q0 y)).re):ℝ):ℂ)+(Real.pi:ℂ)*I) (ball 0 c.r) :=
       (ofRealCLM.contDiff.comp_contDiffOn fun y hy=>(Real.contDiffAt_log.mpr (neg_pos.mpr (hUneg y hy)).ne').comp_contDiffWithinAt y (hA.q1b.neg y hy)).add contDiffOn_const
      refine ⟨γ,fun y=>if y∈ball 0 c.r then (hB y:ℂ)*(((Real.log (-(U (q0 y)).re):ℝ):ℂ)+(Real.pi:ℂ)*I) else 0,qF xOb hk hC hn,fun y hy hf s => ?_⟩;have h5:=q9 c.hr hy;dsimp only;rw[if_pos h5,hw y hf,ofReal_one,one_mul]
      have jf:P (c.π (q0 y))=q14 γ (q0 y)*U (q0 y):=by
       have kJ:u (c.π (q0 y))=q14 γ (q0 y)*U (q0 y):=hi y h5;rw[hg.eq_realEmb h5,he,hJ _ (hZ.q17 c hc y hy),mul_zero,add_zero,← hg.eq_realEmb h5,kJ]
      have h6:0 < ∏ i:Fin n,y i^γ i:=xPp fun i _=>pow_pos (hy i trivial).1 _
      have h4:q14 γ (q0 y)=((∏ i:Fin n,y i^γ i:ℝ):ℂ):=by
       simp[q14,q0,ofReal_prod,ofReal_pow]
      have jj:Complex.log (U (q0 y))=((Real.log (-(U (q0 y)).re):ℝ):ℂ)+(Real.pi:ℂ)*I:=by
       have jK:U (q0 y)=((-(U (q0 y)).re:ℝ):ℂ)*(-1):=by
        have h1:U (q0 y)=((U (q0 y)).re:ℂ):=Complex.ext rfl (hA.2 y h5)
        conv_lhs=>rw[h1]
        push_cast;ring
       conv_lhs=>rw[jK]
       rw[log_ofReal_mul (neg_pos.mpr (hUneg y h5)) (neg_ne_zero.mpr one_ne_zero),ofReal_log (neg_pos.mpr (hUneg y h5)).le,log_neg_one]
      rw[jf,h4,qY h6 (j0 y h5) s,jj,← h4,z7 γ (fun i=>(hy i trivial).1) s]}
   obtain ⟨γ,kr,jZ,k5⟩:=kk
   obtain ⟨jk,ku,ke,k4⟩ :=
    zZ c.hr γ c.ν jZ kg jM
   refine ⟨jk,ku,fun s hs => ?_,k4⟩;rw[ke s hs,qn c];refine xSi (qh n) fun y hy_pos => ?_
   by_cases h5:y∈ball (0:Fin n->ℝ) c.r
   {have hy:y∈q2 c.r:=by rw[qu c.hr];exact ⟨hy_pos,h5⟩
    by_cases hf:y∈xTs c.φ
    {rw[k5 y hy hf s]
     have ja:(∏ i:Fin n,(y i:ℂ)^((γ i:ℂ)*s+(c.ν i:ℂ))) =
       (∏ i:Fin n,(y i:ℂ)^((γ i:ℂ)*s))*((∏ i:Fin n,y i^c.ν i:ℝ):ℂ):=by
      rw[ofReal_prod,← xPm];refine xPc rfl fun i _ => ?_
      rw[cpow_add _ _ (ofReal_ne_zero.mpr (hy i trivial).1.ne'),cpow_natCast,ofReal_pow]
     rw[ja];dsimp only[Φ];rw[if_pos h5];push_cast;ring}
    {have h0:c.φ y=0:=xNt hf;simp[Φ,h0]}}
   {have h0:c.φ y=0:=xNt fun h=>h5 (c.q1n h)
    simp[Φ,h0]}
  let jk:Q4 n->ℂ->ℂ:=fun c=>if hc:c∈cs then (ha c hc).choose else fun _=>0
  let F:ℂ->ℂ:=fun s=>((|LinearMap.det A.linear.toLinearMap| : ℝ):ℂ)*(cs.map fun c=>jk c s).sum
  have hI:∀ hP:ℂ,Meromorphic (fun s=>(cs.map fun c=>jk c s).sum) ∧
    ((-(n : ℤ) : ℤ):WithTop ℤ) ≤ xMo (fun s=>(cs.map fun c=>jk c s).sum) hP:=by
   intro hP;refine q0E cs jk (fun c hc => ?_) (fun c hc => ?_)
   {simp only[jk,hc,↓reduceDIte];exact (ha c hc).choose_spec.1}
   {simp only[jk,hc,↓reduceDIte];exact (ha c hc).choose_spec.2.2 hP}
  refine ⟨F,fun hP=>(MeromorphicAt.const _ hP).mul ((hI hP).1 hP),fun s hs => ?_,fun k _ => ?_⟩
  ·
   let g:(Fin n->ℝ)->ℂ:=fun x =>
    if x∈qe n then (P (q0 x))^s*E (j7 (q0 x)) else 0
   have jr:Continuous (fun x:Fin n->ℝ=>P (q0 x)) :=
    continuousOn_univ.mp (je.continuousOn.comp qM.continuousOn (fun _ _=>trivial))
   have jn:Continuous (fun x:Fin n->ℝ=>E (j7 (q0 x))) :=
    continuousOn_univ.mp
     ((jP.continuousOn.comp hD.continuousOn (fun _ _=>trivial)).comp qM.continuousOn (fun _ _=>trivial))
   have jU:Measurable g:=by
    have jd:Measurable (fun x:Fin n->ℝ=>(P (q0 x))^s) :=
     jr.measurable.pow_const s
    exact (jd.mul jn.measurable).ite (z8 n).measurableSet measurable_const
   have km:∃ M:ℝ,∀ x:Fin n->ℝ,‖g x‖ ≤ M:=by
    obtain ⟨MP,kS⟩:=(zB n).exists_bound_of_continuousOn jr.continuousOn;obtain ⟨ME,kP⟩:=(zB n).exists_bound_of_continuousOn jn.continuousOn;refine ⟨(max MP 1)^s.re*Real.exp (Real.pi * |s.im|)*max ME 0,fun x => ?_⟩
    dsimp[g];split_ifs with hx
    {have kc:x∈stdSimplex n:=⟨fun i=>(hx.1 i).le,hx.2.le⟩
     have k9:=hF x hx
     have jR:‖(P (q0 x))^s‖ ≤ (max MP 1)^s.re*Real.exp (Real.pi * |s.im|):=by
      rw[cpow_def_of_ne_zero k9,norm_exp]
      have kW:(Complex.log (P (q0 x))*s).re =
        Real.log ‖P (q0 x)‖ * s.re-Complex.arg (P (q0 x))*s.im:=by
       simp[mul_re,log_re,log_im]
      rw[kW,sub_eq_add_neg,Real.exp_add]
      have h1:Real.exp (Real.log ‖P (q0 x)‖ * s.re)=‖P (q0 x)‖ ^ s.re:=by
       rw[Real.rpow_def_of_pos (norm_pos_iff.mpr k9)]
      rw[h1]
      refine mul_le_mul (Real.rpow_le_rpow (norm_nonneg _) ((kS x kc).trans (xXl MP 1)) hs)
       (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity)
      have kG:=abs_arg_le_pi (P (q0 x));have h2:=neg_le_abs (Complex.arg (P (q0 x))*s.im);rw[abs_mul] at h2
      calc -(Complex.arg (P (q0 x))*s.im)
          ≤ |Complex.arg (P (q0 x))| * |s.im| := h2
        _ ≤ Real.pi * |s.im| := mul_le_mul_of_nonneg_right kG (abs_nonneg _)
     rw[norm_mul];exact mul_le_mul jR ((kP x kc).trans (xXl ME 0)) (norm_nonneg _) (by positivity)}
    {rw[norm_zero];positivity}
   have jV:=hZ.q1d g jU km
   have k0:∀ x∈qe n,ψ x=1:=fun x hx=>by
    refine qj (by norm_num:(0:ℝ) < 8) ?_;rw[xMc,xDn,xS0,xPle (by norm_num)];intro i;rw[xRa,xA0 (hx.1 i)];exact ((xSl (fun j _=>(hx.1 j).le) (xFu i)).trans hx.2.le).trans (by norm_num)
   have jA : ∫ x in qe n,(ψ x:ℝ)•g x =
     ∫ x in qe n,(P (q0 x))^s*E (j7 (q0 x)) :=
    xSi (z8 n).measurableSet fun x hx=>by
     simp[k0 x hx,g,hx]
   have jg:(cs.map fun c=>jk c s).sum =
     (cs.map fun c => ∫ y in q2 c.r,
      (((∏ i,y i^c.ν i)*c.φ y:ℝ):ℂ)*g (q1 c.π y)).sum:=by
    congr 1;refine List.map_congr_left fun c hc => ?_
    simp only[jk,hc,↓reduceDIte];rw[(ha c hc).choose_spec.2.1 s hs];refine xSi (q7 c.r) fun y hy => ?_
    have h5:=q9 c.hr hy;have kM:=hZ.q17 c hc y hy;simp only[g,kM,↓reduceIte,← (hZ.q19 c hc).eq_realEmb h5]
   have jX : ∫ x in V.closedInterior,
     (OMA.S_mo_480687.factorProduct a b x)^s*E (fun i=>(x i:ℂ)) =
     ((|LinearMap.det A.linear.toLinearMap| : ℝ):ℂ) *
      ∫ x in qe n,(P (q0 x))^s*E (j7 (q0 x)):=by
    rw[← j9]
    have kv:(fun y:Fin n->ℝ=>A y)=fun y=>A.linear.toContinuousLinearMap y+A 0 :=
     funext fun y=>by simpa[vadd_eq_add] using A.map_vadd (0:Fin n->ℝ) y
    have kQ:∀ x∈Na.stdSimplex n,
      HasFDerivWithinAt (fun y=>A y) A.linear.toContinuousLinearMap (Na.stdSimplex n) x :=
     fun x _=>by rw[kv];exact (A.linear.toContinuousLinearMap.hasFDerivAt.add_const (A 0)).hasFDerivWithinAt
    rw[xIj volume (zB n).measurableSet kQ A.injective.injOn]
    have kO:Na.stdSimplex n =ᵐ[volume] qe n:=by
     rw[MeasureTheory.ae_eq_set]
     exact ⟨q05 n,by
      have kK:qe n \ Na.stdSimplex n = ∅ := by
       ext x;simp[qe,Na.stdSimplex];intro h1 h2;exact ⟨fun i=>(h1 i).le,h2.le⟩
      rw[kK,measure_empty]⟩
    rw[setIntegral_congr_set kO];have k6:A.linear.toContinuousLinearMap.det=LinearMap.det A.linear.toLinearMap:=rfl
    simp_rw [k6,real_smul,integral_const_mul]
    congr 1;refine xSi (z8 n).measurableSet fun x _ => ?_
    rw[js x,hK x];rfl
   dsimp only[F];rw[jX,jg,← jV,jA]
  ·
   have jN:((|LinearMap.det A.linear.toLinearMap| : ℝ):ℂ)≠0 :=
    ofReal_ne_zero.mpr j8.ne'
   have kw:F=(fun _=>((|LinearMap.det A.linear.toLinearMap| : ℝ):ℂ)) *
     (fun s=>(cs.map fun c=>jk c s).sum):=rfl
   rw[kw,meromorphicOrderAt_mul (MeromorphicAt.const _ _) ((hI (-(k:ℂ))).1 (-(k:ℂ)))]
   have jH:XAa ℂ (fun _:ℂ=>((|LinearMap.det A.linear.toLinearMap| : ℝ):ℂ)) (-(k:ℂ)) :=
    xAc
   have kh:xMo (fun _:ℂ=>((|LinearMap.det A.linear.toLinearMap| : ℝ):ℂ)) (-(k:ℂ))=0:=by
    rw[jH.meromorphicOrderAt_eq,jH.analyticOrderAt_eq_zero.mpr jN];rfl
   rw[kh,zero_add];exact (hI (-(k:ℂ))).2
end Nb
theorem OMA.solution : type_of% @OMA.S_mo_480687.main := Nb.main_proof
