import OMAStatements.S_mo_50137
import Mathlib
open ENNReal (ofReal_prod_of_nonneg inv_mul_cancel add_ne_top tsum_eq_iSup_nat one_ne_top mul_ne_top summable continuous_ofReal tsum_le_tsum ofReal ofReal_mul ofReal_add ofReal_pow ofReal_le_ofReal ofReal_le_ofReal_iff ofReal_ofNat ofReal_one ofReal_zero ofReal_ne_top ofReal_toReal ofReal_sum_of_nonneg ofReal_natCast ofReal_div_of_pos ofReal_eq_zero ofReal_le_one tsum_prod' tsum_sigma' toReal_mono toReal_add toReal_ofReal toReal_le_toReal toReal_nonneg ofReal_tsum_of_nonneg ofReal_pos toReal_mul toReal_pos ofReal_inv_of_pos tsum_eq_zero inv_ne_top)
open Real (exp_zero log_one log_exp exp_log norm_eq_abs add_one_le_exp continuous_exp exp log sqrt pi exp_add exp_neg exp_pos exp_le_exp exp_nat_mul log_pos log_nonneg log_pow log_mul log_div log_le_log sqrt_sq sq_sqrt sqrt_pos sqrt_nonneg sqrt_le_sqrt exp_nonneg)
open Finset (sum_boole card_filter sum_range_succ sum_ite_eq sum_ite_eq' prod_pos univ_nonempty_iff exists_mem_eq_sup' sum_subset mul_prod_erase abs_sum_le_sum_abs univ_nonempty add_sum_erase prod_congr le_sup' mem_univ sum_congr sum_le_sum sum_nonneg single_le_sum sum_const card_univ sum_add_distrib sum_sub_distrib mul_sum sum_mul sum_eq_single sum_comm sum_eq_zero sum_neg_distrib prod_mul_distrib prod_nonneg sum_pos card_pos sum_filter mem_filter mem_range card_eq_zero filter_eq_empty_iff mem_erase range)
open List (length_map getElem_append_left getElem_append_right isChain_cons_cons prod_ofFn sum_cons dropLast_cons_of_ne_nil isChain_append count_eq_countP replicate_succ flatten_cons mem_append_left getLast map_ofFn ofFn map_cons prod_cons length_cons cons_append nil_append append_assoc mem_cons mem_append mem_map cons_ne_nil count_cons length_ofFn ofFn_succ map_nil prod_nil getLastD_cons length_append map_append prod_append count_append dropLast_append_getLast dropLast_append_of_ne_nil)
open Matrix (diagonal_apply diagonal_mul mul_diagonal posDef_iff_dotProduct_mulVec add_mulVec conjTranspose_apply mul_nonsing_inv one_apply_ne sub_mulVec mulVec_diagonal nonsing_inv_mul mulVec mulVec_mulVec dotProduct_mulVec mulVec_transpose mul_apply one_apply diagonal one_mulVec transpose_apply)
open Set (indicator_of_mem indicator_of_notMem Ioo Icc mem_ofPred_eq Ici Ioi Iio mem_preimage mem_Ici mem_Ioi mem_Iio)
open Nat (cast_sub add_sub_cancel ceil floor cast_nonneg cast_pos cast_add cast_one cast_le floor_le le_ceil)
open Filter (tendsto_id Tendsto atTop Eventually eventually_ge_atTop)
open Fin (cons last elim0 snoc)
open Fintype (sum_prod_type card_fin)
open SimpleGraph (mem_neighborFinset neighborFinset)
open Equiv (coe_fn_symm_mk sum_comp)
open Option (map_some)
open Function (Injective comp_apply)
open Subtype (ext)
open intervalIntegral (integral_eq_sub_of_hasDerivAt)
open MeasureTheory.Measure (sum_apply prod_prod map_apply isProbabilityMeasure_map map_map)
open MeasureTheory (measurePreserving_eval lintegral_mono lintegral_mono_ae lintegral_add_left lintegral_const_mul lintegral_finset_sum lintegral_tsum measure_mono measure_union_le measure_biUnion_finset_le prob_compl_eq_one_sub integral_mono integral_add integral_const_mul integral_finset_sum)

private abbrev E0:=ENNReal
section
open scoped BigOperators Matrix Classical
namespace M0
open OMA.S_mo_50137
lemma vc {n:ℕ} (hn:2≤ n) (v:Fin n):∃ u:Fin n,u≠v:=by
 by_cases hv:v.val=0
 ·refine⟨⟨1,by omega⟩,fun h=>?_⟩
  have uf:(1:ℕ)=v.val:=congrArg Fin.val h;omega
 ·refine⟨⟨0,by omega⟩,fun h=>?_⟩
  have uf:(0:ℕ)=v.val:=congrArg Fin.val h;omega
lemma zD {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (hn:2≤ n) (vz:G.Connected) (v:Fin n):0<G.degree v:=by
 obtain⟨u,huv⟩:=vc hn v;obtain⟨p⟩:=vz v u
 cases p with
 | nil=>exact absurd rfl huv
 | @cons _ w _ um _ =>
  rw[SimpleGraph.degree,card_pos];exact⟨w,(mem_neighborFinset G v w).mpr um⟩
lemma zv {n t:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (v₀:Fin n) (w:Fin (t+1)→Fin n):0≤ walkProb G v₀ w:=by
 unfold walkProb;split_ifs
 ·exact prod_nonneg fun _ _=>inv_nonneg.mpr (cast_nonneg _)
 ·exact le_rfl
lemma zG {n t:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (v₀:Fin n) (w:Fin (t+1)→Fin n) (h:w 0≠v₀):walkProb G v₀ w=0:=by
 unfold walkProb IsValidWalk;rw[if_neg];intro hv;exact h hv.1
lemma ya {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) :
   ∀(t:ℕ) (v₀:Fin n),∑ w:Fin (t+1)→Fin n,walkProb G v₀ w=1:=by
 intro t
 induction t with
 | zero =>
   intro v₀;rw[sum_eq_single (fun _=>v₀)]
   · unfold walkProb IsValidWalk;rw[if_pos]
     · simp
     · exact⟨rfl,fun i=>elim0 i⟩
   · intro w _ hw;refine zG G v₀ w ?_;intro h0;apply hw;funext i;rw[Fin.eq_zero i,h0]
   · intro h;exact absurd (mem_univ _) h
 | succ t ih =>
   intro v₀
   let e:(Fin (t+2)→Fin n) ≃ Fin n × (Fin (t+1)→Fin n):=
     { toFun:=fun w=>(w 0,fun i=>w i.succ)
       invFun:=fun p=>cons (α:=fun _=>Fin n) p.1 p.2
       left_inv:=fun w=>by funext i;refine Fin.cases ?_ ?_ i <;> simp
       right_inv:=fun⟨a,f⟩=>by simp }
   rw[←sum_comp e.symm,sum_prod_type];rw[sum_eq_single v₀]
   · have vD:∀ f:Fin (t+1)→Fin n,
         walkProb G v₀ (cons (α:=fun _=>Fin n) v₀ f) =
           (if G.Adj v₀ (f 0) then ((G.degree v₀:ℝ)⁻¹) else 0)*walkProb G (f 0) f:=by
       intro f;set cf:Fin (t+2)→Fin n:=cons (α:=fun _=>Fin n) v₀ f;unfold walkProb IsValidWalk
       by_cases um:G.Adj v₀ (f 0)
       · rw[if_pos um]
         by_cases hf:f 0=f 0∧∀ i:Fin t,G.Adj (f i.castSucc) (f i.succ)
         · have q43:cf 0=v₀∧∀ i:Fin (t+1),G.Adj (cf i.castSucc) (cf i.succ):=by
             refine⟨rfl,fun i=>Fin.cases ?_ ?_ i⟩
             · simpa[cf] using um
             · intro j;simpa[cf] using hf.2 j
           rw[if_pos q43,if_pos hf,Fin.prod_univ_succ];simp only[cf,Fin.castSucc_succ];rfl
         · have hnc:¬ (cf 0=v₀∧∀ i:Fin (t+1),G.Adj (cf i.castSucc) (cf i.succ)):=by
             intro h;apply hf;refine⟨rfl,fun j=>?_⟩;simpa[cf] using h.2 j.succ
           rw[if_neg hnc,if_neg hf,mul_zero]
       · rw[if_neg um,zero_mul,if_neg];intro h;have h0:=h.2 0;simp[cf] at h0;exact um h0
     simp only[e,coe_fn_symm_mk];simp_rw[vD]
     rw[←Finset.sum_fiberwise_of_maps_to (g:=fun f:Fin (t+1)→Fin n=>f 0)
           (t:=Finset.univ) (fun _ _=>mem_univ _)]
     have hfib:∀ u:Fin n,∑ f∈Finset.univ.filter (fun f:Fin (t+1)→Fin n=>f 0=u),(if G.Adj v₀ (f 0) then (G.degree v₀:ℝ)⁻¹ else 0)*walkProb G (f 0) f=(if G.Adj v₀ u then (G.degree v₀:ℝ)⁻¹ else 0) *
           ∑ f:Fin (t+1)→Fin n,walkProb G u f:=by
       intro u;rw[mul_sum]
       symm
       rw[←sum_subset (Finset.filter_subset (fun f:Fin (t+1)→Fin n=>f 0=u) Finset.univ)]
       · refine sum_congr rfl fun f hf=>?_;have hfu:f 0=u:=(mem_filter.mp hf).2;rw[hfu]
       · intro f _ hf;have hfu:f 0≠u:=fun h=>hf (mem_filter.mpr ⟨mem_univ _,h⟩);rw[zG G u f hfu,mul_zero]
     simp_rw[hfib,ih,mul_one]
     have uq:(0:ℝ)<(G.degree v₀:ℝ):=by
       exact_mod_cast zD G hn vz v₀
     rw[←sum_filter,sum_const,nsmul_eq_mul]
     have q8:(Finset.univ.filter fun u:Fin n=>G.Adj v₀ u).card=G.degree v₀:=by
       rw[SimpleGraph.degree];congr 1;ext u;simp[mem_neighborFinset]
     rw[q8,mul_inv_cancel₀ uq.ne']
   · intro u _ vA;refine sum_eq_zero fun f _=>?_;simp only[e,coe_fn_symm_mk]
     exact zG G v₀ (cons (α:=fun _=>Fin n) u f) (by simpa using vA)
   · intro h;exact absurd (mem_univ _) h
def ze (n t₁ t₂:ℕ):(Fin (t₁+t₂+1)→Fin n) ≃ (Fin (t₁+1)→Fin n) × (Fin t₂→Fin n) where
 toFun w:=(fun i=>w ⟨i.val,by omega⟩,fun j=>w ⟨t₁+j.val+1,by omega⟩)
 invFun p i:=if h:i.val≤ t₁ then p.1 ⟨i.val,by omega⟩
   else p.2 ⟨i.val - t₁ - 1,by omega⟩
 left_inv w:=by
   funext i;dsimp only
   split_ifs with h
   · rfl
   · congr 1;ext;dsimp;omega
 right_inv p:=by
   rcases p with ⟨w₁,w₂⟩
   refine Prod.ext (funext fun i=>?_) (funext fun j=>?_)
   · dsimp only;rw[dif_pos (Nat.lt_succ_iff.mp i.isLt)]
   · dsimp only
     rw[dif_neg (by omega)]
     congr 1;ext;dsimp;omega
lemma zE {n t₁ t₂:ℕ} (w₁:Fin (t₁+1)→Fin n) (w₂:Fin t₂→Fin n) (i:Fin (t₁+1)) :
  (ze n t₁ t₂).symm (w₁,w₂) ⟨i.val,by omega⟩=w₁ i:=by
 dsimp[ze];rw[dif_pos (Nat.lt_succ_iff.mp i.isLt)]
lemma zw {n t₁ t₂:ℕ} (w₁:Fin (t₁+1)→Fin n) (w₂:Fin t₂→Fin n) (j:Fin (t₂+1)):(ze n t₁ t₂).symm (w₁,w₂) ⟨t₁+j.val,by omega⟩ =
   cons (α:=fun _=>Fin n) (w₁ (last t₁)) w₂ j:=by
 refine Fin.cases ?_ ?_ j
 ·dsimp[ze]
  rw[dif_pos (by omega)]
  rfl
 ·intro k;dsimp[ze]
  rw[dif_neg (by omega)]
  congr 1;ext;dsimp;omega
lemma kf {n t₁ t₂:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (v₀:Fin n) (w₁:Fin (t₁+1)→Fin n) (w₂:Fin t₂→Fin n):walkProb G v₀ ((ze n t₁ t₂).symm (w₁,w₂))=walkProb G v₀ w₁ *
    walkProb G (w₁ (last t₁)) (cons (α:=fun _=>Fin n) (w₁ (last t₁)) w₂):=by
 set w:=(ze n t₁ t₂).symm (w₁,w₂);set w₂':Fin (t₂+1)→Fin n:=cons (α:=fun _=>Fin n) (w₁ (last t₁)) w₂
 have q161:IsValidWalk G v₀ w ↔
   IsValidWalk G v₀ w₁∧IsValidWalk G (w₁ (last t₁)) w₂':=by
  constructor
  ·intro ⟨h0,um⟩;refine⟨⟨?_,?_⟩,⟨rfl,?_⟩⟩
   ·simpa[w,ze] using h0
   ·intro i
    have hi:=um ⟨i.val,by omega⟩
    have h1:w ⟨i.val,by omega⟩=w₁ i.castSucc:=zE w₁ w₂ i.castSucc
    have h2:w ⟨i.val+1,by omega⟩=w₁ i.succ:=zE w₁ w₂ i.succ
    simpa[h1,h2] using hi
   ·intro j
    have hj:=um ⟨t₁+j.val,by omega⟩
    have h1:w ⟨t₁+j.val,by omega⟩=w₂' j.castSucc:=zw w₁ w₂ j.castSucc
    have h2:w ⟨t₁+j.val+1,by omega⟩=w₂' j.succ:=zw w₁ w₂ j.succ
    simpa[h1,h2] using hj
  ·rintro⟨⟨h0,h1⟩,⟨_,h2⟩⟩;refine⟨?_,?_⟩
   ·simpa[w,ze] using h0
   ·intro i
    by_cases hi:i.val< t₁
    ·have hA:w i.castSucc=w₁ ⟨i.val,by omega⟩:=zE w₁ w₂ ⟨i.val,by omega⟩
     have hB:w i.succ=w₁ ⟨i.val+1,by omega⟩:=zE w₁ w₂ ⟨i.val+1,by omega⟩
     rw[hA,hB];exact h1 ⟨i.val,hi⟩
    ·have hA:w i.castSucc=w₂' ⟨i.val - t₁,by omega⟩:=by
      have:=zw w₁ w₂ ⟨i.val - t₁,by omega⟩
      have heq:(⟨t₁+(i.val - t₁),by omega⟩:Fin (t₁+t₂+1))=i.castSucc:=by
       ext;dsimp;omega
      rw[←heq];exact this
     have hB:w i.succ=w₂' ⟨i.val - t₁+1,by omega⟩:=by
      have:=zw w₁ w₂ ⟨i.val - t₁+1,by omega⟩
      have heq:(⟨t₁+(i.val - t₁+1),by omega⟩:Fin (t₁+t₂+1))=i.succ:=by
       ext;dsimp;omega
      rw[←heq];exact this
     rw[hA,hB]
     exact h2 ⟨i.val - t₁,by omega⟩
 unfold walkProb
 by_cases h1:IsValidWalk G v₀ w₁
 ·by_cases h2:IsValidWalk G (w₁ (last t₁)) w₂'
  ·rw[if_pos (q161.mpr ⟨h1,h2⟩),if_pos h1,if_pos h2];rw[Fin.prod_univ_add];congr 1
   ·refine prod_congr rfl fun i _=>?_;have hA:w (Fin.castAdd t₂ i).castSucc=w₁ i.castSucc:=zE w₁ w₂ i.castSucc;rw[hA]
   ·refine prod_congr rfl fun j _=>?_;have hB:w (Fin.natAdd t₁ j).castSucc=w₂' j.castSucc:=zw w₁ w₂ j.castSucc;rw[hB]
  ·rw[if_neg (fun h=>h2 (q161.mp h).2),if_pos h1,if_neg h2,mul_zero]
 ·rw[if_neg (fun h=>h1 (q161.mp h).1),if_neg h1,zero_mul]
lemma yF {n t₁ t₂:ℕ} (w₁:Fin (t₁+1)→Fin n) (w₂:Fin t₂→Fin n) (v:Fin n) :
  visitCount w₁ v≤ visitCount ((ze n t₁ t₂).symm (w₁,w₂)) v:=by
 unfold visitCount
 refine Finset.card_le_card_of_injOn (fun i:Fin (t₁+1)=>(⟨i.val,by omega⟩:Fin (t₁+t₂+1))) ?_ ?_
 ·intro i hi;simp only[Finset.mem_coe,mem_filter,mem_univ,true_and] at hi ⊢;rw[zE w₁ w₂ i,hi]
 ·intro a _ b _ pH
  have uf:a.val=b.val:=by
   have:=congrArg (fun x:Fin (t₁+t₂+1)=>x.val) pH;simpa using this
  exact Fin.ext uf
lemma jT {n t₁ t₂:ℕ} (w₁:Fin (t₁+1)→Fin n) (w₂:Fin t₂→Fin n) (v:Fin n) :
  visitCount (cons (α:=fun _=>Fin n) (w₁ (last t₁)) w₂) v ≤
   visitCount ((ze n t₁ t₂).symm (w₁,w₂)) v:=by
 unfold visitCount
 refine Finset.card_le_card_of_injOn (fun j:Fin (t₂+1)=>(⟨t₁+j.val,by omega⟩:Fin (t₁+t₂+1))) ?_ ?_
 ·intro j hj;simp only[Finset.mem_coe,mem_filter,mem_univ,true_and] at hj ⊢;rw[zw w₁ w₂ j,hj]
 ·intro a _ b _ pH;have uf:t₁+a.val=t₁+b.val:=congrArg Fin.val pH
  exact Fin.ext (by omega)
noncomputable def qy {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (v₀:Fin n) (r:Fin n→ℝ) (t:ℕ):ℝ:=
 ∑ w:Fin (t+1)→Fin n,if ∃ v:Fin n,(visitCount w v:ℝ)< r v then walkProb G v₀ w else 0
lemma wt {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (v₀:Fin n) (r:Fin n→ℝ) (t:ℕ):0≤ qy G v₀ r t:=by
 refine sum_nonneg fun w _=>?_;split_ifs
 ·exact zv G v₀ w
 ·exact le_rfl
lemma jU {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (v₀:Fin n) (r:Fin n→ℝ) (t:ℕ) :
   qy G v₀ r t≤1:=by
 calc qy G v₀ r t
     ≤ ∑ w:Fin (t+1)→Fin n,walkProb G v₀ w:=by
       refine sum_le_sum fun w _=>?_;split_ifs
       · exact le_rfl
       · exact zv G v₀ w
   _=1:=ya G hn vz t v₀
lemma js {n t:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (u:Fin n) :
   ∑ w₂:Fin t→Fin n,walkProb G u (cons (α:=fun _=>Fin n) u w₂)=1:=by
 let e:(Fin (t+1)→Fin n) ≃ Fin n × (Fin t→Fin n):=
   { toFun:=fun w=>(w 0,fun i=>w i.succ)
     invFun:=fun p=>cons (α:=fun _=>Fin n) p.1 p.2
     left_inv:=fun w=>by funext i;refine Fin.cases ?_ ?_ i <;> simp
     right_inv:=fun⟨a,f⟩=>by simp }
 have h1:=ya G hn vz t u;rw[←sum_comp e.symm,sum_prod_type] at h1;rw[sum_eq_single u] at h1
 · exact h1
 · intro v _ hvu;refine sum_eq_zero fun f _=>?_
   exact zG G u (cons (α:=fun _=>Fin n) v f) (by simpa using hvu)
 · intro h;exact absurd (mem_univ _) h
lemma jG {n t:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (u:Fin n) (r:Fin n→ℝ):(∑ w₂:Fin t→Fin n,
     if ∃ v:Fin n,(visitCount (cons (α:=fun _=>Fin n) u w₂) v:ℝ)< r v
     then walkProb G u (cons (α:=fun _=>Fin n) u w₂) else 0)=qy G u r t:=by
 let e:(Fin (t+1)→Fin n) ≃ Fin n × (Fin t→Fin n):=
   { toFun:=fun w=>(w 0,fun i=>w i.succ)
     invFun:=fun p=>cons (α:=fun _=>Fin n) p.1 p.2
     left_inv:=fun w=>by funext i;refine Fin.cases ?_ ?_ i <;> simp
     right_inv:=fun⟨a,f⟩=>by simp }
 unfold qy;rw[←sum_comp e.symm,sum_prod_type]
 symm
 rw[sum_eq_single u]
 · rfl
 · intro v _ hvu;refine sum_eq_zero fun f _=>?_;split_ifs
   · exact zG G u (cons (α:=fun _=>Fin n) v f) (by simpa using hvu)
   · rfl
 · intro h;exact absurd (mem_univ _) h
lemma kk {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (v₀:Fin n) (r:Fin n→ℝ) :
   Antitone (qy G v₀ r):=by
 intro t₁ t₂ uR;obtain⟨d,rfl⟩:=Nat.exists_eq_add_of_le uR;unfold qy;rw[←sum_comp (ze n t₁ d).symm,sum_prod_type];refine sum_le_sum fun w₁ _=>?_
 calc ∑ w₂:Fin d→Fin n,
       (if ∃ v,(visitCount ((ze n t₁ d).symm (w₁,w₂)) v:ℝ)< r v
        then walkProb G v₀ ((ze n t₁ d).symm (w₁,w₂)) else 0)
     ≤ ∑ w₂:Fin d→Fin n,(if ∃ v,(visitCount w₁ v:ℝ)< r v
        then walkProb G v₀ w₁ *
          walkProb G (w₁ (last t₁)) (cons (α:=fun _=>Fin n) (w₁ (last t₁)) w₂)
        else 0):=by
       refine sum_le_sum fun w₂ _=>?_;rw[kf]
       by_cases q48:∃ v,(visitCount ((ze n t₁ d).symm (w₁,w₂)) v:ℝ)< r v
       · have q64:∃ v,(visitCount w₁ v:ℝ)< r v:=by
           obtain⟨v,hv⟩:=q48;refine⟨v,lt_of_le_of_lt ?_ hv⟩;exact_mod_cast yF w₁ w₂ v
         rw[if_pos q48,if_pos q64]
       · rw[if_neg q48];split_ifs
         · exact mul_nonneg (zv G v₀ w₁) (zv G _ _)
         · exact le_rfl
   _=if ∃ v,(visitCount w₁ v:ℝ)< r v then walkProb G v₀ w₁ else 0:=by
       by_cases q64:∃ v,(visitCount w₁ v:ℝ)< r v
       · simp only[if_pos q64,←mul_sum,js G hn vz (w₁ (last t₁)),mul_one]
       · simp[if_neg q64]
lemma jV {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (r:Fin n→ℝ) (t₁ t₂:ℕ) (q:ℝ) (hq:∀ u:Fin n,qy G u r t₂≤ q) (v₀:Fin n) :
   qy G v₀ r (t₁+t₂)≤ qy G v₀ r t₁*q:=by
 unfold qy;rw[←sum_comp (ze n t₁ t₂).symm,sum_prod_type];rw[sum_mul];refine sum_le_sum fun w₁ _=>?_
 calc ∑ w₂:Fin t₂→Fin n,
       (if ∃ v,(visitCount ((ze n t₁ t₂).symm (w₁,w₂)) v:ℝ)< r v
        then walkProb G v₀ ((ze n t₁ t₂).symm (w₁,w₂)) else 0)
     ≤ ∑ w₂:Fin t₂→Fin n,(if ∃ v,(visitCount w₁ v:ℝ)< r v then walkProb G v₀ w₁ else 0) *
       (if ∃ v,(visitCount (cons (α:=fun _=>Fin n) (w₁ (last t₁)) w₂) v:ℝ)< r v
        then walkProb G (w₁ (last t₁)) (cons (α:=fun _=>Fin n) (w₁ (last t₁)) w₂)
        else 0):=by
       refine sum_le_sum fun w₂ _=>?_;rw[kf]
       by_cases q48:∃ v,(visitCount ((ze n t₁ t₂).symm (w₁,w₂)) v:ℝ)< r v
       · obtain⟨v,hv⟩:=q48
         have hf1:∃ v,(visitCount w₁ v:ℝ)< r v:=⟨v,lt_of_le_of_lt (by exact_mod_cast yF w₁ w₂ v) hv⟩
         have hf2:∃ v,(visitCount (cons (α:=fun _=>Fin n) (w₁ (last t₁)) w₂) v:ℝ)< r v:=⟨v,lt_of_le_of_lt (by exact_mod_cast jT w₁ w₂ v) hv⟩
         rw[if_pos ⟨v,hv⟩,if_pos hf1,if_pos hf2]
       · rw[if_neg q48];refine mul_nonneg ?_ ?_
         · split_ifs
           · exact zv G v₀ w₁
           · exact le_rfl
         · split_ifs
           · exact zv G _ _
           · exact le_rfl
   _=(if ∃ v,(visitCount w₁ v:ℝ)< r v then walkProb G v₀ w₁ else 0) *
       qy G (w₁ (last t₁)) r t₂:=by
       rw[←mul_sum,jG]
   _≤(if ∃ v,(visitCount w₁ v:ℝ)< r v then walkProb G v₀ w₁ else 0)*q:=by
       refine mul_le_mul_of_nonneg_left (hq _) ?_;split_ifs
       · exact zv G v₀ w₁
       · exact le_rfl
lemma jW {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (r:Fin n→ℝ) (T:ℕ) (q:ℝ) (pI:0≤ q) (hq:∀ u:Fin n,qy G u r T≤ q) :
   ∀(k:ℕ) (v₀:Fin n),qy G v₀ r (k*T)≤ q^k:=by
 intro k
 induction k with
 | zero =>
   intro v₀;simpa using jU G hn vz v₀ r 0
 | succ k ih =>
   intro v₀;rw[Nat.succ_mul,pow_succ]
   calc qy G v₀ r (k*T+T)
       ≤ qy G v₀ r (k*T)*q:=jV G r (k*T) T q hq v₀
     _≤ q^k*q:=mul_le_mul_of_nonneg_right (ih v₀) pI
lemma yE {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (r:Fin n→ℝ) (T:ℕ) (hT:1≤T) (q:ℝ) (pI:0≤ q) (hq1:q<1) (hq:∀ u:Fin n,qy G u r T≤ q) (v₀:Fin n):Summable (qy G v₀ r) ∧
     (∑' t:ℕ,qy G v₀ r t)≤(T:ℝ)/(1 - q):=by
 have q166:0<T:=by omega
 let e:ℕ ≃ ℕ × Fin T:=
   { toFun:=fun t=>(t/T,⟨t % T,Nat.mod_lt t q166⟩)
     invFun:=fun p=>T*p.1+p.2.val
     left_inv:=fun t=>by dsimp;exact Nat.div_add_mod t T
     right_inv:=fun⟨k,j⟩=>by
       refine Prod.ext ?_ (Fin.ext ?_)
       · dsimp;rw[Nat.mul_add_div q166,Nat.div_eq_of_lt j.isLt,add_zero]
       · dsimp;rw[Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt] }
 have vR:∀ p:ℕ × Fin T,qy G v₀ r (e.symm p)≤ q^p.1:=by
   rintro⟨k,j⟩
   calc qy G v₀ r (T*k+j.val)
       ≤ qy G v₀ r (k*T):=by
         rw[mul_comm T k];exact kk G hn vz v₀ r (Nat.le_add_right _ _)
     _≤ q^k:=jW G hn vz r T q pI hq k v₀
 have pa:Summable (fun p:ℕ × Fin T=>q^p.1):=by
   have h1:Summable (fun k:ℕ=>q^k):=summable_geometric_of_lt_one pI hq1;rw[summable_prod_of_nonneg (fun p=>pow_nonneg pI p.1)];refine⟨fun _=>(hasSum_fintype _).summable,?_⟩;simpa[sum_const,nsmul_eq_mul] using h1.mul_left (T:ℝ)
 have q55:Summable (fun p:ℕ × Fin T=>qy G v₀ r (e.symm p)):=Summable.of_nonneg_of_le (fun p=>wt G v₀ r _) vR pa;have ua:Summable (qy G v₀ r):=(e.symm.summable_iff).mp q55;refine⟨ua,?_⟩
 calc ∑' t:ℕ,qy G v₀ r t
     = ∑' p:ℕ × Fin T,qy G v₀ r (e.symm p):=(e.symm.tsum_eq _).symm
   _≤∑' p:ℕ × Fin T,q^p.1:=q55.tsum_le_tsum vR pa
   _=∑' k:ℕ,∑' _j:Fin T,q^k:=pa.tsum_prod' (fun _=>(hasSum_fintype _).summable)
   _=∑' k:ℕ,(T:ℝ)*q^k:=by simp[tsum_fintype,sum_const,nsmul_eq_mul]
   _=(T:ℝ)*∑' k:ℕ,q^k:=tsum_mul_left
   _=(T:ℝ)/(1 - q):=by rw[tsum_geometric_of_lt_one pI hq1,div_eq_mul_inv]
lemma wQ {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (v₀:Fin n) (C:ℝ):expectedProportionalVisitTime G v₀ C =
   ∑' t:ℕ,qy G v₀ (fun v=>stationaryDist G v*C) t:=rfl
lemma yi {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (v₀:Fin n) (t:ℕ):(∑ w:Fin (t+1)→Fin n,if ∃ v:Fin n,visitCount w v=0 then walkProb G v₀ w else 0) =
  qy G v₀ (fun _=>1) t:=by
 unfold qy;refine sum_congr rfl fun w _=>?_
 have vS:(∃ v:Fin n,visitCount w v=0)↔∃ v:Fin n,(visitCount w v:ℝ)<1:=by
  constructor <;> rintro⟨v,hv⟩
  ·exact⟨v,by rw[hv];norm_num⟩
  ·exact⟨v,by
    have:visitCount w v<1:=by exact_mod_cast hv
    omega⟩
 simp[vS]
lemma wj {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (v₀:Fin n) :
  coverTimeFrom G v₀=∑' t:ℕ,qy G v₀ (fun _=>1) t:=by
 unfold coverTimeFrom;simp_rw[yi]
lemma wc {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (v₀:Fin n) :
   Summable (qy G v₀ (fun _=>1)):=by
 have q249:∀ u:Fin n,∃(L:ℕ) (w:Fin (L+1)→Fin n),
     IsValidWalk G u w∧∀ v:Fin n,0< visitCount w v:=by
   intro u
   have q155:∀ k:ℕ,k≤ n→∃(L:ℕ) (w:Fin (L+1)→Fin n),
         IsValidWalk G u w∧∀ v:Fin n,v.val< k→0< visitCount w v:=by
     intro k
     induction k with
     | zero =>
       intro _
       exact⟨0,fun _=>u,⟨rfl,fun i=>elim0 i⟩,fun _ h=>by omega⟩
     | succ k ih =>
       intro hkn
       obtain⟨L₁,w₁,hw₁,q98₁⟩:=ih (by omega)
       let target:Fin n:=⟨k,hkn⟩;obtain⟨p⟩:=vz (w₁ (last L₁)) target;let L₂:=p.length;let w₂:Fin L₂→Fin n:=fun j=>p.getVert (j.val+1);let w:=(ze n L₁ L₂).symm (w₁,w₂)
       have hw₂_valid:IsValidWalk G (w₁ (last L₁))
           (cons (α:=fun _=>Fin n) (w₁ (last L₁)) w₂):=by
         refine⟨rfl,fun j=>?_⟩;have um:=p.adj_getVert_succ j.isLt
         by_cases hj:j.val=0
         · have hj0:j.castSucc=0:=Fin.ext hj
           have hjs:j.succ=Fin.succ ⟨0,by omega⟩:=Fin.ext (by simp[hj])
           rw[hj0,hjs,Fin.cons_zero,Fin.cons_succ];simpa[w₂,hj] using um
         · have hjc:j.castSucc=Fin.succ ⟨j.val - 1,by omega⟩:=Fin.ext (by simp;omega)
           rw[hjc,Fin.cons_succ,Fin.cons_succ];simpa[w₂,Nat.sub_add_cancel (Nat.pos_of_ne_zero hj)] using um
       have q31:IsValidWalk G u w:=by
         have vJ:=kf G u w₁ w₂
         have q51:0< walkProb G u w₁:=by
           unfold walkProb;rw[if_pos hw₁]
           exact prod_pos fun i _=>inv_pos.mpr (by exact_mod_cast zD G hn vz _)
         have q21:0< walkProb G (w₁ (last L₁))
             (cons (α:=fun _=>Fin n) (w₁ (last L₁)) w₂):=by
           unfold walkProb;rw[if_pos hw₂_valid]
           exact prod_pos fun i _=>inv_pos.mpr (by exact_mod_cast zD G hn vz _)
         have vI:0< walkProb G u w:=by rw[vJ];exact mul_pos q51 q21
         by_contra hnv
         unfold walkProb at vI;rw[if_neg hnv] at vI;exact lt_irrefl 0 vI
       refine⟨L₁+L₂,w,q31,fun v hv=>?_⟩
       by_cases hvk:v.val< k
       · exact lt_of_lt_of_le (q98₁ v hvk) (yF w₁ w₂ v)
       · have hveq:v=target:=by ext;dsimp[target];omega
         rw[hveq];unfold visitCount;rw[card_pos];refine⟨last (L₁+L₂),mem_filter.mpr ⟨mem_univ _,?_⟩⟩;have hsuf:=zw w₁ w₂ (last L₂)
         have vO:(⟨L₁+(last L₂).val,by omega⟩:Fin (L₁+L₂+1))=last (L₁+L₂):=by
           ext;simp
         rw[←vO];dsimp only[w];rw[hsuf]
         have q218:∀ {a b:Fin n} (q:G.Walk a b),
             cons (α:=fun _=>Fin n) a (fun j:Fin q.length=>q.getVert (j.val+1))
               (last q.length)=b:=by
           intro a b q
           cases q with
           | nil=>rfl
           | @cons a₁ b₁ c₁ vD q' =>
             have q370:(last (q'.length+1):Fin (q'.length+2))=Fin.succ (last q'.length):=by
               ext;simp
             rw[SimpleGraph.Walk.length_cons,q370,Fin.cons_succ];simp
         exact q218 p
   obtain⟨L,w,uf,q98⟩:=q155 n le_rfl;exact⟨L,w,uf,fun v=>q98 v v.isLt⟩
 choose L_fun w_fun q31 hw_cov using q249
 let T:ℕ:=(Finset.univ.sup L_fun)+1
 have hT1:1≤T:=by omega
 have q358:∀ u:Fin n,∃ w:Fin (T+1)→Fin n,
     IsValidWalk G u w∧∀ v:Fin n,0< visitCount w v:=by
   intro u
   have hLT:L_fun u≤T:=by
     have:L_fun u≤Finset.univ.sup L_fun:=Finset.le_sup (mem_univ u);omega
   let d:ℕ:=T - L_fun u
   have hd:L_fun u+d=T:=by omega
   let a:=w_fun u (last (L_fun u));have up:=zD G hn vz a;rw[SimpleGraph.degree,card_pos] at up;obtain⟨b,hb⟩:=up;have pH:G.Adj a b:=(mem_neighborFinset G a b).mp hb;let bounce:Fin d→Fin n:=fun j=>if j.val % 2=0 then b else a;let w':Fin (L_fun u+d+1)→Fin n:=(ze n (L_fun u) d).symm (w_fun u,bounce)
   have q32:IsValidWalk G a (cons (α:=fun _=>Fin n) a bounce):=by
     refine⟨rfl,fun j=>?_⟩
     by_cases hj:j.val=0
     · have hj0:j.castSucc=0:=Fin.ext hj
       have hjs:j.succ=Fin.succ ⟨0,by omega⟩:=Fin.ext (by simp[hj])
       rw[hj0,hjs,Fin.cons_zero,Fin.cons_succ];simpa[bounce] using pH
     · have hjc:j.castSucc=Fin.succ ⟨j.val - 1,by omega⟩:=Fin.ext (by simp;omega)
       rw[hjc,Fin.cons_succ,Fin.cons_succ];simp only[bounce]
       by_cases hp:(j.val - 1) % 2=0
       · have hp':j.val % 2=1:=by omega
         rw[if_pos hp,if_neg (by omega)]
         exact pH.symm
       · have hp':j.val % 2=0:=by omega
         rw[if_neg hp,if_pos hp'];exact pH
   have hw'_valid:IsValidWalk G u w':=by
     have vJ:=kf G u (w_fun u) bounce
     have q51:0< walkProb G u (w_fun u):=by
       unfold walkProb;rw[if_pos (q31 u)]
       exact prod_pos fun i _=>inv_pos.mpr (by exact_mod_cast zD G hn vz _)
     have q21:0< walkProb G a (cons (α:=fun _=>Fin n) a bounce):=by
       unfold walkProb;rw[if_pos q32]
       exact prod_pos fun i _=>inv_pos.mpr (by exact_mod_cast zD G hn vz _)
     have vI:0< walkProb G u w':=by rw[vJ];exact mul_pos q51 q21
     by_contra hnv
     unfold walkProb at vI;rw[if_neg hnv] at vI;exact lt_irrefl 0 vI
   have hw'_cov:∀ v:Fin n,0< visitCount w' v:=fun v=>lt_of_lt_of_le (hw_cov u v) (yF (w_fun u) bounce v)
   let wT:Fin (T+1)→Fin n:=fun i=>w' ⟨i.val,by omega⟩
   refine⟨wT,⟨?_,?_⟩,?_⟩
   · simpa[wT] using hw'_valid.1
   · intro i
     exact hw'_valid.2 ⟨i.val,by omega⟩
   · intro v
     have q8:visitCount w' v=visitCount wT v:=by
       unfold visitCount
       refine Finset.card_bij (fun i _=>(⟨i.val,by omega⟩:Fin (T+1))) ?_ ?_ ?_
       · intro i hi;simp only[mem_filter,mem_univ,true_and] at hi ⊢;simpa[wT] using hi
       · intro a _ b _ pH
         have uf:a.val=b.val:=by
           have:=congrArg (fun x:Fin (T+1)=>x.val) pH;simpa using this
         exact Fin.ext uf
       · intro j hj;simp only[mem_filter,mem_univ,true_and] at hj
         exact⟨⟨j.val,by omega⟩,mem_filter.mpr ⟨mem_univ _,hj⟩,Fin.ext rfl⟩
     rw[←q8];exact hw'_cov v
 let eps:ℝ:=((n:ℝ)⁻¹)^T
 have q554:0< eps:=pow_pos (inv_pos.mpr (by positivity)) T
 have q617:eps≤1:=by
   have hn1:(1:ℝ)≤(n:ℝ):=by exact_mod_cast (by omega:1≤ n)
   exact pow_le_one₀ (inv_nonneg.mpr (by positivity)) (inv_le_one_of_one_le₀ hn1)
 have q294:∀ u:Fin n,qy G u (fun _=>1) T≤1 - eps:=by
   intro u;obtain⟨w₀,hw₀_val,hw₀_cov⟩:=q358 u
   have hw₀_prob:eps≤ walkProb G u w₀:=by
     unfold walkProb;rw[if_pos hw₀_val]
     calc eps=∏ _i:Fin T,((n:ℝ)⁻¹):=by simp[eps]
       _≤∏ i:Fin T,((G.degree (w₀ i.castSucc):ℝ)⁻¹):=by
         refine Finset.prod_le_prod (fun _ _=>inv_nonneg.mpr (by positivity)) fun i _=>?_
         have q350:(G.degree (w₀ i.castSucc):ℝ)≤(n:ℝ):=by
           have h1:G.degree (w₀ i.castSucc)≤Fintype.card (Fin n):=Finset.card_le_univ _;simpa using (cast_le (α:=ℝ)).mpr h1
         have uq:(0:ℝ)<(G.degree (w₀ i.castSucc):ℝ):=by
           exact_mod_cast zD G hn vz _
         exact inv_anti₀ uq q350
   have pE:=ya G hn vz T u
   have q285:¬ ∃ v:Fin n,(visitCount w₀ v:ℝ)<1:=by
     rintro⟨v,hv⟩
     have h1:(1:ℝ)≤(visitCount w₀ v:ℝ):=by exact_mod_cast hw₀_cov v
     linarith
   have uR:qy G u (fun _=>1) T+walkProb G u w₀ ≤
       ∑ w:Fin (T+1)→Fin n,walkProb G u w:=by
     unfold qy;rw[←add_sum_erase _ _ (mem_univ w₀),←add_sum_erase _ (fun w=>walkProb G u w) (mem_univ w₀)];rw[if_neg q285,zero_add,add_comm];refine add_le_add le_rfl (sum_le_sum fun w _=>?_);split_ifs
     · exact le_rfl
     · exact zv G u w
   linarith
 exact (yE G hn vz (fun _=>1) T hT1 (1 - eps)
   (by linarith) (by linarith) q294 v₀).1
lemma kA {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (hn:2≤ n) (vz:G.Connected) (v₀:Fin n):1≤ coverTimeFrom G v₀:=by
 rw[wj];have ua:=wc G hn vz v₀
 have h0:qy G v₀ (fun _=>1) 0=1:=by
  have h1:=ya G hn vz 0 v₀
  have h2:qy G v₀ (fun _=>1) 0=∑ w:Fin (0+1)→Fin n,walkProb G v₀ w:=by
   unfold qy;refine sum_congr rfl fun w _=>?_;obtain⟨v,hv⟩:=vc hn (w 0)
   have hvc:visitCount w v=0:=by
    unfold visitCount;rw[card_eq_zero,filter_eq_empty_iff];intro i _;rw[Fin.eq_zero i];exact hv.symm
   have uz:(visitCount w v:ℝ)<1:=by rw[hvc];norm_num
   rw[if_pos ⟨v,uz⟩]
  rw[h2,h1]
 have uR:qy G v₀ (fun _=>1) 0≤∑' t:ℕ,qy G v₀ (fun _=>1) t:=ua.le_tsum 0 (fun t _=>wt G v₀ _ t);linarith
lemma yb {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (v₀:Fin n):coverTimeFrom G v₀≤ coverTime G:=by
 unfold coverTime;exact le_ciSup (Set.finite_range _).bddAbove v₀
lemma jt {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
  (hn:2≤ n) (vz:G.Connected):1≤ coverTime G:=by
 let v₀:Fin n:=⟨0,by omega⟩
 exact le_trans (kA G hn vz v₀) (yb G v₀)
lemma kL {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (v₀:Fin n) (m:ℕ) :
   ((m+1:ℕ):ℝ)*qy G v₀ (fun _=>1) m≤ coverTimeFrom G v₀:=by
 rw[wj];have ua:=wc G hn vz v₀
 calc ((m+1:ℕ):ℝ)*qy G v₀ (fun _=>1) m
     = ∑ _i∈range (m+1),qy G v₀ (fun _=>1) m:=by
       simp[sum_const,nsmul_eq_mul]
   _≤∑ i∈range (m+1),qy G v₀ (fun _=>1) i:=by
       refine sum_le_sum fun i hi=>?_;exact kk G hn vz v₀ _ (Nat.lt_succ_iff.mp (mem_range.mp hi))
   _≤∑' t:ℕ,qy G v₀ (fun _=>1) t:=
       ua.sum_le_tsum (range (m+1)) (fun t _=>wt G v₀ _ t)
structure EN (V:Type*) [Fintype V] [DecidableEq V] where
 qa:V→V→ℝ
 qb:∀ x y,0≤ qa x y
 qc:∀ x y,qa x y=qa y x
 qd:∀ x,qa x x=0
 qf:∀ x y,Relation.ReflTransGen (fun u v=>0< qa u v) x y
 qe:2≤Fintype.card V
namespace EN
variable {V:Type*} [Fintype V] [DecidableEq V]
lemma zM (v₀:V) (h:V→ℝ) :
  (∑ x:{x:V // x≠v₀},h x.1)=(∑ u:V,h u) - h v₀:=by
 have h1:(∑ x:{x:V // x≠v₀},h x.1)=∑ u∈Finset.univ.erase v₀,h u:=by
  refine Finset.sum_bij (fun x _=>x.1) ?_ ?_ ?_ ?_
  ·intro x _;exact mem_erase.mpr ⟨x.2,mem_univ _⟩
  ·intro a _ b _ pH;exact ext pH
  ·intro u hu;exact⟨⟨u,(mem_erase.mp hu).1⟩,mem_univ _,rfl⟩
  ·intro _ _;rfl
 rw[h1];linarith [add_sum_erase Finset.univ h (mem_univ v₀)]
lemma zI (v₀:V) (h:V→ℝ) (hv:h v₀=0) :
  (∑ x:{x:V // x≠v₀},h x.1)=∑ u:V,h u:=by
 rw[zM,hv,sub_zero]
def qg (N:EN V) (x:V):ℝ:=∑ y:V,N.qa x y
def qm (N:EN V):ℝ:=∑ x:V,N.qg x
noncomputable def qA (N:EN V) (x y:V):ℝ:=N.qa x y/N.qg x
lemma zj (N:EN V) (x:V):∃ y:V,y≠x:=by
 have h1:1<Fintype.card V:=by linarith [N.qe]
 obtain⟨a,b,pH⟩:=Fintype.exists_pair_of_one_lt_card h1
 by_cases hax:a=x
 ·exact⟨b,fun hbx=>pH (hax.trans hbx.symm)⟩
 ·exact⟨a,hax⟩
lemma qI (N:EN V) (x:V):0<N.qg x:=by
 obtain⟨y,hyx⟩:=N.zj x;have vz:=N.qf x y
 cases vz using Relation.ReflTransGen.head_induction_on with
 | refl=>exact absurd rfl hyx
 | head vD _ =>
  rename_i u _ _;unfold qg
  exact lt_of_lt_of_le vD
   (single_le_sum (fun z _=>N.qb x z) (mem_univ u))
lemma zx (N:EN V):0<N.qm:=by
 have vA:Nonempty V:=Fintype.card_pos_iff.mp (by linarith [N.qe])
 obtain⟨x⟩:=vA;unfold qm
 exact lt_of_lt_of_le (N.qI x)
  (single_le_sum (fun z _=>(N.qI z).le) (mem_univ x))
lemma qK (N:EN V) (x y:V):0≤N.qA x y:=div_nonneg (N.qb x y) (N.qI x).le
lemma zo (N:EN V) (x:V):∑ y:V,N.qA x y=1:=by
 unfold qA;rw[←Finset.sum_div];exact div_self (N.qI x).ne'
def qB (N:EN V) (v₀:V):Matrix {x:V // x≠v₀} {x:V // x≠v₀} ℝ:=fun x y=>if x=y then N.qg x.1 else -N.qa x.1 y.1
def qo (v₀:V) (f:{x:V // x≠v₀}→ℝ) (x:V):ℝ:=if h:x=v₀ then 0 else f ⟨x,h⟩
omit [Fintype V] in
@[simp] lemma extZero_self (v₀:V) (f:{x:V // x≠v₀}→ℝ):qo v₀ f v₀=0:=by
 simp[qo]
omit [Fintype V] in
@[simp] lemma extZero_coe (v₀:V) (f:{x:V // x≠v₀}→ℝ) (x:{x:V // x≠v₀}) :
  qo v₀ f x.1=f x:=by
 simp[qo,x.2]
lemma wk (N:EN V) (v₀:V):(N.qB v₀).IsHermitian:=by
 ext x y;simp only[conjTranspose_apply,star_trivial,qB]
 by_cases h:x=y
 ·subst h;simp
 ·rw[if_neg h,if_neg (Ne.symm h),N.qc]
lemma zh (N:EN V) (v₀:V) (f:{x:V // x≠v₀}→ℝ) (y:{x:V // x≠v₀}):(N.qB v₀).mulVec f y =
   ∑ z:V,N.qa y.1 z*(qo v₀ f y.1 - qo v₀ f z):=by
 simp only[mulVec,dotProduct]
 have h1:∑ z:{z:V // z≠v₀},N.qB v₀ y z*f z =
   N.qg y.1*f y - ∑ z:{z:V // z≠v₀},N.qa y.1 z.1*f z:=by
  rw[←add_sum_erase _ _ (mem_univ y),←add_sum_erase _ (fun z:{z:V // z≠v₀}=>N.qa y.1 z.1*f z)
     (mem_univ y)]
  simp only[qB,↓reduceIte,N.qd,zero_mul,zero_add]
  have hoff:∑ z∈Finset.univ.erase y,(if y=z then N.qg y.1 else -N.qa y.1 z.1)*f z =
    -(∑ z∈Finset.univ.erase y,N.qa y.1 z.1*f z):=by
   rw[←sum_neg_distrib];refine sum_congr rfl fun z hz=>?_;rw[if_neg (mem_erase.mp hz).1.symm];ring
  rw[hoff];ring
 rw[h1]
 have vK:(∑ z:{z:V // z≠v₀},N.qa y.1 z.1*f z) =
   ∑ z:V,N.qa y.1 z*qo v₀ f z:=by
  have h0:∑ z:{z:V // z≠v₀},N.qa y.1 z.1*f z =
    ∑ z:{z:V // z≠v₀},N.qa y.1 z.1*qo v₀ f z.1:=
   sum_congr rfl fun z _=>by rw[extZero_coe]
  rw[h0]
  exact zI v₀ (fun z=>N.qa y.1 z*qo v₀ f z) (by simp)
 rw[vK,extZero_coe];simp only[qg,sum_mul,←sum_sub_distrib]
 refine sum_congr rfl fun z _=>by ring
lemma wR (N:EN V) (v₀:V) (f:{x:V // x≠v₀}→ℝ):dotProduct f ((N.qB v₀).mulVec f) =
   (1/2:ℝ)*∑ u:V,∑ v:V,N.qa u v*(qo v₀ f u - qo v₀ f v)^2:=by
 set g:=qo v₀ f
 have h1:∑ u:V,∑ v:V,N.qa u v*(g u - g v)^2 =
   2*∑ u:V,g u*∑ v:V,N.qa u v*(g u - g v):=by
  have q78:∑ u:V,∑ v:V,N.qa u v*(g v)*(g v - g u) =
    ∑ u:V,∑ v:V,N.qa u v*(g u)*(g u - g v):=by
   rw[sum_comm];refine sum_congr rfl fun u _=>sum_congr rfl fun v _=>?_;rw[N.qc]
  have pJ:∑ u:V,∑ v:V,N.qa u v*(g u - g v)^2=(∑ u:V,∑ v:V,N.qa u v*g u*(g u - g v)) +
    (∑ u:V,∑ v:V,N.qa u v*g v*(g v - g u)):=by
   simp_rw[←sum_add_distrib]
   refine sum_congr rfl fun u _=>sum_congr rfl fun v _=>by ring
  rw[pJ,q78,←two_mul];congr 1;refine sum_congr rfl fun u _=>?_;rw[mul_sum]
  refine sum_congr rfl fun v _=>by ring
 rw[h1]
 have q62:(1/2:ℝ)*(2*∑ u:V,g u*∑ v:V,N.qa u v*(g u - g v)) =
   ∑ u:V,g u*∑ v:V,N.qa u v*(g u - g v):=by ring
 rw[q62];simp only[dotProduct]
 have hlhs:(∑ x:{x:V // x≠v₀},f x*(N.qB v₀).mulVec f x) =
   ∑ x:{x:V // x≠v₀},g x.1*∑ v:V,N.qa x.1 v*(g x.1 - g v):=by
  refine sum_congr rfl fun x _=>?_;rw[N.zh v₀ f x];simp only[g,extZero_coe]
 rw[hlhs]
 exact zI v₀ (fun u=>g u*∑ v:V,N.qa u v*(g u - g v))
  (by simp[g])
lemma yP (N:EN V) (v₀:V):(N.qB v₀).PosDef:=by
 rw[posDef_iff_dotProduct_mulVec];refine⟨N.wk v₀,fun {f} hf=>?_⟩;simp only[star_trivial];rw[N.wR v₀ f];have hnn:0≤∑ u:V,∑ v:V,N.qa u v*(qo v₀ f u - qo v₀ f v)^2:=sum_nonneg fun u _=>sum_nonneg fun v _=>mul_nonneg (N.qb u v) (sq_nonneg _)
 have vA:∑ u:V,∑ v:V,N.qa u v*(qo v₀ f u - qo v₀ f v)^2≠0:=by
  intro uU
  have q50:∀ u v:V,0<N.qa u v→ qo v₀ f u=qo v₀ f v:=by
   intro u v huv;have hu0:∑ v':V,N.qa u v'*(qo v₀ f u - qo v₀ f v')^2=0:=(Finset.sum_eq_zero_iff_of_nonneg (fun u' _=>sum_nonneg fun v' _=>mul_nonneg (N.qb u' v') (sq_nonneg _))).mp uU u (mem_univ u);have huv0:N.qa u v*(qo v₀ f u - qo v₀ f v)^2=0:=(Finset.sum_eq_zero_iff_of_nonneg (fun v' _=>mul_nonneg (N.qb u v') (sq_nonneg _))).mp hu0 v (mem_univ v);have pv:(qo v₀ f u - qo v₀ f v)^2=0:=(mul_eq_zero.mp huv0).resolve_left huv.ne';linarith [sq_eq_zero_iff.mp pv]
  have uW:∀ u:V,qo v₀ f u=0:=by
   intro u;have hc:=N.qf v₀ u
   induction hc with
   | refl=>exact extZero_self v₀ f
   | tail _ vD ih=>exact (q50 _ _ vD).symm.trans ih
  apply hf;funext x;simpa[qo,x.2] using uW x.1
 linarith [lt_of_le_of_ne hnn (Ne.symm vA)]
lemma zH (N:EN V) (v₀:V) (lam:{x:V // x≠v₀}→ℝ)
  (vM:∀ x,0≤ lam x):(N.qB v₀+diagonal lam).PosDef:=by
 rw[posDef_iff_dotProduct_mulVec];have hL:=posDef_iff_dotProduct_mulVec.mp (N.yP v₀);refine⟨?_,fun {f} hf=>?_⟩
 ·ext x y;simp only[conjTranspose_apply,Matrix.add_apply,diagonal_apply,star_trivial];have hLxy:=congrFun (congrFun hL.1 x) y;simp only[conjTranspose_apply,star_trivial] at hLxy;rw[hLxy]
  by_cases h:x=y
  ·subst h;simp
  ·simp[h,Ne.symm h]
 ·simp only[star_trivial,add_mulVec,dotProduct_add]
  have h1:0< dotProduct f ((N.qB v₀).mulVec f):=by
   simpa[star_trivial] using hL.2 hf
  have h2:0≤ dotProduct f ((diagonal lam).mulVec f):=by
   simp only[dotProduct,mulVec_diagonal]
   exact sum_nonneg fun x _=>by
    have:f x*(lam x*f x)=lam x*(f x)^2:=by ring
    rw[this];exact mul_nonneg (vM x) (sq_nonneg _)
  linarith
noncomputable def qD (N:EN V) (v₀:V) :
  Matrix {x:V // x≠v₀} {x:V // x≠v₀} ℝ:=
 (N.qB v₀)⁻¹
lemma yw (N:EN V) (v₀:V):(N.qD v₀).PosDef:=(N.yP v₀).inv
lemma vh (N:EN V) (v₀:V):(N.qD v₀).IsHermitian:=(N.yw v₀).isHermitian
lemma wu (N:EN V) (v₀:V) (x y:{x:V // x≠v₀}) :
  N.qD v₀ x y=N.qD v₀ y x:=by
 have h:=congrFun (congrFun (N.vh v₀) y) x;simpa[conjTranspose_apply,star_trivial] using h
lemma yr (N:EN V) (v₀:V) :
  N.qB v₀*N.qD v₀=1:=
 mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (N.yP v₀).det_pos.ne')
lemma wE (N:EN V) (v₀:V) :
  N.qD v₀*N.qB v₀=1:=
 nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (N.yP v₀).det_pos.ne')
noncomputable def qs (N:EN V) (v₀:V) :
  Matrix {x:V // x≠v₀} {x:V // x≠v₀} ℝ:=
 fun x y=>N.qA x.1 y.1
lemma kp (N:EN V) (v₀:V) (x y:{x:V // x≠v₀}) :
  0≤N.qs v₀ x y:=
 N.qK x.1 y.1
lemma za (N:EN V) (v₀:V) :
  ∀(k:ℕ) (x y:{x:V // x≠v₀}),0≤(N.qs v₀^k) x y:=by
 intro k
 induction k with
 | zero =>
  intro x y;simp only[pow_zero,one_apply];split_ifs <;> norm_num
 | succ k ih =>
  intro x y;rw[pow_succ,mul_apply];exact sum_nonneg fun z _=>mul_nonneg (ih x z) (N.kp v₀ z y)
lemma yU (N:EN V) (v₀:V) (x:{x:V // x≠v₀}) :
  ∑ y:{y:V // y≠v₀},N.qs v₀ x y≤1:=by
 dsimp only[qs];rw[zM v₀ (fun y=>N.qA x.1 y),N.zo x.1];linarith [N.qK x.1 v₀]
lemma kX (N:EN V) (v₀:V) :
   ∀(k:ℕ) (x:{x:V // x≠v₀}),∑ y,(N.qs v₀^k) x y≤1:=by
 intro k
 induction k with
 | zero =>
   intro x;simp[one_apply]
 | succ k ih =>
   intro x
   calc ∑ y,(N.qs v₀^(k+1)) x y
       = ∑ y,∑ z,(N.qs v₀^k) x z*N.qs v₀ z y:=by
         simp_rw[pow_succ,mul_apply]
     _=∑ z,(N.qs v₀^k) x z*∑ y,N.qs v₀ z y:=by
         rw[sum_comm];simp_rw[mul_sum]
     _≤∑ z,(N.qs v₀^k) x z*1:=
         sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (N.yU v₀ z)
             (N.za v₀ k x z)
     _≤1:=by simpa using ih x
lemma zz (N:EN V) (v₀:V) (x:{x:V // x≠v₀}) :
   Antitone (fun k=>∑ y,(N.qs v₀^k) x y):=by
 refine antitone_nat_of_succ_le fun k=>?_
 calc ∑ y,(N.qs v₀^(k+1)) x y
     = ∑ z,(N.qs v₀^k) x z*∑ y,N.qs v₀ z y:=by
       simp_rw[pow_succ,mul_apply];rw[sum_comm];simp_rw[mul_sum]
   _≤∑ z,(N.qs v₀^k) x z*1:=
       sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (N.yU v₀ z)
           (N.za v₀ k x z)
   _=∑ z,(N.qs v₀^k) x z:=by simp
lemma kR (N:EN V) (v₀:V):∃(M:ℕ) (ρ:ℝ),1≤M∧0≤ρ∧ρ<1 ∧
     ∀ x:{x:V // x≠v₀},∑ y,(N.qs v₀^M) x y≤ρ:=by
 have q152:∀ a:V,Relation.ReflTransGen (fun u v=>0<N.qa u v) a v₀ →
     ∀ ha:a≠v₀,∃ m:ℕ,∑ y,(N.qs v₀^m) ⟨a,ha⟩ y<1:=by
   intro a hc
   induction hc using Relation.ReflTransGen.head_induction_on with
   | refl=>intro h;exact absurd rfl h
   | @head a b vD _ ih =>
     intro ha
     by_cases hb:b=v₀
     · rw[hb] at vD;refine⟨1,?_⟩;rw[pow_one];dsimp only[qs];rw[zM v₀ (fun y=>N.qA a y),N.zo a];have hp:0<N.qA a v₀:=div_pos vD (N.qI a);linarith
     · obtain⟨m,hm⟩:=ih hb;refine⟨m+1,?_⟩
       have pu:∑ y,(N.qs v₀^(m+1)) ⟨a,ha⟩ y =
           ∑ z,N.qs v₀ ⟨a,ha⟩ z*∑ y,(N.qs v₀^m) z y:=by
         simp_rw[pow_succ',mul_apply];rw[sum_comm];simp_rw[mul_sum]
       rw[pu]
       have q396:∑ z,N.qs v₀ ⟨a,ha⟩ z*∑ y,(N.qs v₀^m) z y <
           ∑ z,N.qs v₀ ⟨a,ha⟩ z*1:=by
         refine Finset.sum_lt_sum ?_ ⟨⟨b,hb⟩,mem_univ _,?_⟩
         · intro z _
           exact mul_le_mul_of_nonneg_left (N.kX v₀ m z)
             (N.kp v₀ ⟨a,ha⟩ z)
         · have hpb:0<N.qs v₀ ⟨a,ha⟩ ⟨b,hb⟩:=div_pos vD (N.qI a);exact mul_lt_mul_of_pos_left hm hpb
       calc ∑ z,N.qs v₀ ⟨a,ha⟩ z*∑ y,(N.qs v₀^m) z y
           < ∑ z,N.qs v₀ ⟨a,ha⟩ z*1:=q396
         _=∑ z,N.qs v₀ ⟨a,ha⟩ z:=by simp
         _≤1:=N.yU v₀ ⟨a,ha⟩
 have q486:∀ x:{x:V // x≠v₀},∃ m:ℕ,∑ y,(N.qs v₀^m) x y<1:=fun x=>q152 x.1 (N.qf x.1 v₀) x.2
 choose m_fun hm_fun using q486
 let M:ℕ:=(Finset.univ.sup m_fun)+1
 have hM1:1≤M:=by omega
 have hlt1:∀ x:{x:V // x≠v₀},∑ y,(N.qs v₀^M) x y<1:=by
   intro x
   have uR:m_fun x≤M:=by
     have:m_fun x≤Finset.univ.sup m_fun:=Finset.le_sup (mem_univ x);omega
   exact lt_of_le_of_lt (N.zz v₀ x uR) (hm_fun x)
 have vA:Nonempty {x:V // x≠v₀}:=by
   obtain⟨y,hy⟩:=N.zj v₀;exact⟨⟨y,hy⟩⟩
 let ρ:ℝ:=Finset.univ.sup' univ_nonempty (fun x=>∑ y,(N.qs v₀^M) x y)
 have hρ0:0≤ρ:=by
   obtain⟨x⟩:=vA
   exact le_trans (sum_nonneg fun y _=>N.za v₀ M x y)
     (le_sup' (f:=fun x=>∑ y,(N.qs v₀^M) x y) (mem_univ x))
 have hρ1:ρ<1:=(Finset.sup'_lt_iff _).mpr fun x _=>hlt1 x
 exact⟨M,ρ,hM1,hρ0,hρ1,fun x =>
   le_sup' (f:=fun x=>∑ y,(N.qs v₀^M) x y) (mem_univ x)⟩
lemma jo (N:EN V) (v₀:V):∃(M:ℕ) (ρ:ℝ),1≤M∧0≤ρ∧ρ<1∧∀(k:ℕ) (x:{x:V // x≠v₀}),
       ∑ y,(N.qs v₀^(k*M)) x y≤ρ^k:=by
 obtain⟨M,ρ,hM1,hρ0,hρ1,hM⟩:=N.kR v₀;refine⟨M,ρ,hM1,hρ0,hρ1,fun k=>?_⟩
 induction k with
 | zero=>intro x;simp[one_apply]
 | succ k ih =>
   intro x;rw[Nat.succ_mul,pow_add,pow_succ]
   calc ∑ y,(N.qs v₀^(k*M)*N.qs v₀^M) x y
       = ∑ z,(N.qs v₀^(k*M)) x z*∑ y,(N.qs v₀^M) z y:=by
         simp_rw[mul_apply];rw[sum_comm];simp_rw[mul_sum]
     _≤∑ z,(N.qs v₀^(k*M)) x z*ρ:=
         sum_le_sum fun z _=>mul_le_mul_of_nonneg_left (hM z) (N.za v₀ (k*M) x z)
     _=(∑ z,(N.qs v₀^(k*M)) x z)*ρ:=(sum_mul _ _ _).symm
     _≤ρ^k*ρ:=mul_le_mul_of_nonneg_right (ih x) hρ0
lemma zk (N:EN V) (v₀:V) (x y:{x:V // x≠v₀}) :
   Summable (fun k:ℕ=>(N.qs v₀^k) x y):=by
 obtain⟨M,ρ,hM1,hρ0,hρ1,pa⟩:=N.jo v₀
 have vG:0<M:=by omega
 let e:ℕ ≃ ℕ × Fin M:=
   { toFun:=fun k=>(k/M,⟨k % M,Nat.mod_lt k vG⟩)
     invFun:=fun p=>M*p.1+p.2.val
     left_inv:=fun k=>by dsimp;exact Nat.div_add_mod k M
     right_inv:=fun⟨q,r⟩=>by
       refine Prod.ext ?_ (Fin.ext ?_)
       · dsimp;rw[Nat.mul_add_div vG,Nat.div_eq_of_lt r.isLt,add_zero]
       · dsimp;rw[Nat.mul_add_mod,Nat.mod_eq_of_lt r.isLt] }
 have uR:∀ p:ℕ × Fin M,(N.qs v₀^(e.symm p)) x y≤ρ^p.1:=by
   rintro⟨q,r⟩
   calc (N.qs v₀^(M*q+r.val)) x y
       ≤ ∑ y',(N.qs v₀^(M*q+r.val)) x y':=single_le_sum (fun y' _=>N.za v₀ _ x y') (mem_univ y)
     _≤∑ y',(N.qs v₀^(q*M)) x y':=by
         rw[mul_comm M q];exact N.zz v₀ x (Nat.le_add_right _ _)
     _≤ρ^q:=pa q x
 have q312:Summable (fun p:ℕ × Fin M=>ρ^p.1):=by
   rw[summable_prod_of_nonneg (fun p=>pow_nonneg hρ0 p.1)];refine⟨fun _=>(hasSum_fintype _).summable,?_⟩
   simpa[sum_const,nsmul_eq_mul] using
     (summable_geometric_of_lt_one hρ0 hρ1).mul_left (M:ℝ)
 exact (e.symm.summable_iff).mp
   (Summable.of_nonneg_of_le (fun p=>N.za v₀ _ x y) uR q312)
lemma wA (N:EN V) (v₀:V) :
  N.qB v₀=diagonal (fun x:{x:V // x≠v₀}=>N.qg x.1)*(1 - N.qs v₀):=by
 ext x y;simp only[qB,diagonal_mul,Matrix.sub_apply,one_apply,qs,qA]
 by_cases h:x=y
 ·subst h;simp[N.qd]
 ·rw[if_neg h,if_neg h,zero_sub,mul_neg,mul_div_cancel₀ _ (N.qI x.1).ne']
lemma zV (N:EN V) (v₀:V) (x y:{x:V // x≠v₀}) :
   (∑' k:ℕ,(N.qs v₀^k) x y)=N.qD v₀ x y*N.qg y.1:=by
 let S:Matrix {x:V // x≠v₀} {x:V // x≠v₀} ℝ:=fun a b=>∑' k:ℕ,(N.qs v₀^k) a b
 have vJ:(1 - N.qs v₀)*S=1:=by
   ext a b
   have vD:((1 - N.qs v₀)*S) a b =
       (∑' k:ℕ,(N.qs v₀^k) a b) - (∑' k:ℕ,(N.qs v₀^(k+1)) a b):=by
     rw[Matrix.sub_mul,Matrix.one_mul,Matrix.sub_apply];congr 1;rw[mul_apply]
     have q546:∑ z,N.qs v₀ a z*S z b =
         ∑' k:ℕ,∑ z,N.qs v₀ a z*(N.qs v₀^k) z b:=by
       dsimp only[S];simp_rw[←tsum_mul_left];exact (Summable.tsum_finsetSum fun z _=>(N.zk v₀ z b).mul_left _).symm
     rw[q546];congr 1;funext k;rw[pow_succ',mul_apply]
   rw[vD];have vE:=(N.zk v₀ a b).tsum_eq_zero_add;rw[vE]
   have h0:(N.qs v₀^0) a b=(1:Matrix _ _ ℝ) a b:=by
     rw[pow_zero]
   rw[h0];ring
 have hLS:N.qB v₀*S=diagonal (fun z:{x:V // x≠v₀}=>N.qg z.1):=by
   rw[N.wA,Matrix.mul_assoc,vJ,Matrix.mul_one]
 have hS:S=N.qD v₀*diagonal (fun z:{x:V // x≠v₀}=>N.qg z.1):=by
   calc S=1*S:=(Matrix.one_mul S).symm
     _=(N.qD v₀*N.qB v₀)*S:=by rw[N.wE]
     _=N.qD v₀*(N.qB v₀*S):=Matrix.mul_assoc _ _ _
     _=N.qD v₀*diagonal (fun z:{x:V // x≠v₀}=>N.qg z.1):=by rw[hLS]
 have uo:=congrFun (congrFun hS x) y;simpa[S,mul_diagonal] using uo
lemma ju (N:EN V) (v₀:V) (x y:{x:V // x≠v₀}) :
  0≤N.qD v₀ x y:=by
 have h:=N.zV v₀ x y;have hnn:0≤∑' k:ℕ,(N.qs v₀^k) x y:=tsum_nonneg fun k=>N.za v₀ k x y;rw[h] at hnn;exact nonneg_of_mul_nonneg_left hnn (N.qI y.1)
lemma jN (N:EN V) (v₀:V) (x:{x:V // x≠v₀}) :
  0<N.qD v₀ x x:=by
 have hpd:=(posDef_iff_dotProduct_mulVec.mp (N.yw v₀)).2
  (x:=Pi.single x (1:ℝ)) (by
   intro h;have:=congrFun h x
   simp at this)
 simpa[star_trivial,dotProduct,mulVec,Pi.single_apply] using hpd
lemma yf (N:EN V) (v₀:V) (y:{x:V // x≠v₀}) :
   ∑ x:{x:V // x≠v₀},N.qa v₀ x.1*N.qD v₀ x y=1:=by
 have hL1:∀ x:{x:V // x≠v₀},
     ∑ z:{x:V // x≠v₀},N.qB v₀ z x=N.qa v₀ x.1:=by
   intro x
   have ua:∑ z:{x:V // x≠v₀},N.qB v₀ z x =
       N.qg x.1 - ∑ z:{x:V // x≠v₀},N.qa z.1 x.1:=by
     rw[←add_sum_erase _ _ (mem_univ x),←add_sum_erase _ (fun z:{z:V // z≠v₀}=>N.qa z.1 x.1) (mem_univ x)];simp only[qB,↓reduceIte,N.qd,zero_add]
     have hoff:∑ z∈Finset.univ.erase x,(if z=x then N.qg z.1 else -N.qa z.1 x.1) =
         -(∑ z∈Finset.univ.erase x,N.qa z.1 x.1):=by
       rw[←sum_neg_distrib];refine sum_congr rfl fun z hz=>?_;rw[if_neg (mem_erase.mp hz).1]
     rw[hoff];ring
   rw[ua,zM v₀ (fun z=>N.qa z x.1)]
   have q78:∑ u:V,N.qa u x.1=N.qg x.1:=by
     unfold qg;exact sum_congr rfl fun u _=>N.qc u x.1
   rw[q78];ring
 calc ∑ x:{x:V // x≠v₀},N.qa v₀ x.1*N.qD v₀ x y
     = ∑ x:{x:V // x≠v₀},(∑ z:{x:V // x≠v₀},N.qB v₀ z x)*N.qD v₀ x y:=by
       simp_rw[hL1]
   _=∑ z:{x:V // x≠v₀},∑ x:{x:V // x≠v₀},N.qB v₀ z x*N.qD v₀ x y:=by
       simp_rw[sum_mul];rw[sum_comm]
   _=∑ z:{x:V // x≠v₀},(N.qB v₀*N.qD v₀) z y:=by
       simp_rw[mul_apply]
   _=∑ z:{x:V // x≠v₀},(1:Matrix _ _ ℝ) z y:=by
       rw[N.yr]
   _=1:=by simp[one_apply]
noncomputable def zt (N:EN V) (x v₀:V):ℝ:=if h:x=v₀ then 0 else ∑ y:{y:V // y≠v₀},N.qD v₀ ⟨x,h⟩ y*N.qg y.1
lemma wI (N:EN V) (v₀:V) (x:{x:V // x≠v₀}) :
  N.zt x.1 v₀=∑' k:ℕ,∑ y:{y:V // y≠v₀},(N.qs v₀^k) x y:=by
 simp only[zt,dif_neg x.2];simp_rw[←N.zV v₀ x];exact (Summable.tsum_finsetSum fun y _=>N.zk v₀ x y).symm
lemma vs (N:EN V) (v₀ x:V) (ul:x≠v₀):∀ y:{y:V // y≠x},N.qD x y ⟨v₀,ul.symm⟩=N.qD v₀ ⟨x,ul⟩ ⟨x,ul⟩ -
         qo v₀ (fun z=>N.qD v₀ ⟨x,ul⟩ z) y.1:=by
 let gx:{z:V // z≠v₀}→ℝ:=fun z=>N.qD v₀ ⟨x,ul⟩ z;let u:{y:V // y≠x}→ℝ:=fun y=>N.qD v₀ ⟨x,ul⟩ ⟨x,ul⟩ - qo v₀ gx y.1
 have pq:∀ z:V,qo x u z=N.qD v₀ ⟨x,ul⟩ ⟨x,ul⟩ - qo v₀ gx z:=by
   intro z
   by_cases hzx:z=x
   · subst hzx;simp[qo,ul,gx]
   · simp[qo,hzx,u]
 have hLu:(N.qB x).mulVec u=Pi.single ⟨v₀,ul.symm⟩ (1:ℝ):=by
   ext y;rw[N.zh x u y]
   have q14:∀ z:V,qo x u y.1 - qo x u z=qo v₀ gx z - qo v₀ gx y.1:=by
     intro z;rw[pq y.1,pq z];ring
   simp_rw[q14]
   by_cases hyv:y.1=v₀
   · have q328:y=⟨v₀,ul.symm⟩:=ext hyv;rw[q328,Pi.single_eq_same];simp only[extZero_self,sub_zero]
     rw[←zI v₀ (fun z=>N.qa v₀ z*qo v₀ gx z) (by simp)]
     have q135:(∑ z:{z:V // z≠v₀},N.qa v₀ z.1*qo v₀ gx z.1) =
         ∑ z:{z:V // z≠v₀},N.qa v₀ z.1*N.qD v₀ z ⟨x,ul⟩:=
       sum_congr rfl fun z _=>by rw[extZero_coe];simp[gx,N.wu]
     rw[q135];exact N.yf v₀ ⟨x,ul⟩
   · have q329:y≠⟨v₀,ul.symm⟩:=fun h=>hyv (congrArg Subtype.val h);rw[Pi.single_eq_of_ne q329];have hL:=N.zh v₀ gx ⟨y.1,hyv⟩
     have hneg:∑ z:V,N.qa y.1 z*(qo v₀ gx z - qo v₀ gx y.1) =
         -(N.qB v₀).mulVec gx ⟨y.1,hyv⟩:=by
       rw[hL,←sum_neg_distrib]
       exact sum_congr rfl fun z _=>by ring
     rw[hneg]
     have hLG:(N.qB v₀).mulVec gx ⟨y.1,hyv⟩ =
         (N.qB v₀*N.qD v₀) ⟨y.1,hyv⟩ ⟨x,ul⟩:=by
       simp only[mulVec,dotProduct,mul_apply,gx]
       exact sum_congr rfl fun z _=>by rw[N.wu]
     rw[hLG,N.yr];have q402:(⟨y.1,hyv⟩:{z:V // z≠v₀})≠⟨x,ul⟩:=fun h=>y.2 (congrArg Subtype.val h);rw[one_apply_ne q402,neg_zero]
 have hcol:u=(N.qD x).mulVec (Pi.single ⟨v₀,ul.symm⟩ (1:ℝ)):=by
   calc u=(1:Matrix _ _ ℝ).mulVec u:=(one_mulVec u).symm
     _=(N.qD x*N.qB x).mulVec u:=by rw[N.wE]
     _=(N.qD x).mulVec ((N.qB x).mulVec u):=(mulVec_mulVec _ _ _).symm
     _=(N.qD x).mulVec (Pi.single ⟨v₀,ul.symm⟩ (1:ℝ)):=by rw[hLu]
 intro y;have hy:=congrFun hcol y
 have hrhs:(N.qD x).mulVec (Pi.single ⟨v₀,ul.symm⟩ (1:ℝ)) y =
     N.qD x y ⟨v₀,ul.symm⟩:=by
   simp[mulVec,dotProduct,Pi.single_apply]
 rw[hrhs] at hy;exact hy.symm
lemma kq (N:EN V) (v₀ x:V) (ul:x≠v₀) :
  N.zt x v₀+N.zt v₀ x=N.qm*N.qD v₀ ⟨x,ul⟩ ⟨x,ul⟩:=by
 have h1:N.zt v₀ x =
   ∑ y:{y:V // y≠x},N.qD x y ⟨v₀,ul.symm⟩*N.qg y.1:=by
  simp only[zt,dif_neg ul.symm]
  exact sum_congr rfl fun y _=>by rw[N.wu]
 rw[h1];simp_rw[N.vs v₀ x ul];simp_rw[sub_mul,sum_sub_distrib,←mul_sum];have q310:(∑ y:{y:V // y≠x},N.qg y.1)=N.qm - N.qg x:=zM x N.qg
 have q157:(∑ y:{y:V // y≠x},qo v₀ (fun z=>N.qD v₀ ⟨x,ul⟩ z) y.1*N.qg y.1) =
   N.zt x v₀ - N.qD v₀ ⟨x,ul⟩ ⟨x,ul⟩*N.qg x:=by
  rw[zM x (fun y=>qo v₀ (fun z=>N.qD v₀ ⟨x,ul⟩ z) y*N.qg y)]
  have uW:(∑ y:V,qo v₀ (fun z=>N.qD v₀ ⟨x,ul⟩ z) y*N.qg y) =
    N.zt x v₀:=by
   simp only[zt,dif_neg ul]
   rw[←zI v₀
      (fun y=>qo v₀ (fun z=>N.qD v₀ ⟨x,ul⟩ z) y*N.qg y) (by simp)]
   exact sum_congr rfl fun y _=>by rw[extZero_coe]
  rw[uW,extZero_coe v₀ _ ⟨x,ul⟩]
 rw[q310,q157];ring
lemma vt (N:EN V) (v₀:V) (u w:{x:V // x≠v₀}) (huw:u.1≠w.1):N.qD u.1 ⟨w.1,huw.symm⟩ ⟨w.1,huw.symm⟩ =
     N.qD v₀ u u+N.qD v₀ w w - 2*N.qD v₀ u w:=by
 let gu:{z:V // z≠v₀}→ℝ:=fun z=>N.qD v₀ u z;let gw:{z:V // z≠v₀}→ℝ:=fun z=>N.qD v₀ w z;let h:{y:V // y≠u.1}→ℝ:=fun y=>qo v₀ gw y.1 - qo v₀ gu y.1+N.qD v₀ u u - N.qD v₀ w u
 have q412:∀ z:V,qo u.1 h z =
     qo v₀ gw z - qo v₀ gu z+N.qD v₀ u u - N.qD v₀ w u:=by
   intro z
   by_cases hzu:z=u.1
   · subst hzu;simp only[extZero_self,extZero_coe v₀ gw u,extZero_coe v₀ gu u,gu,gw];ring
   · simp[qo,hzu,h]
 have hLh:(N.qB u.1).mulVec h=Pi.single ⟨w.1,huw.symm⟩ (1:ℝ):=by
   ext y;rw[N.zh u.1 h y]
   have q14:∀ z:V,N.qa y.1 z*(qo u.1 h y.1 - qo u.1 h z)=N.qa y.1 z*(qo v₀ gw y.1 - qo v₀ gw z) -
       N.qa y.1 z*(qo v₀ gu y.1 - qo v₀ gu z):=by
     intro z;rw[q412 y.1,q412 z];ring
   simp_rw[q14,sum_sub_distrib]
   by_cases hyv:y.1=v₀
   · have q329:y≠⟨w.1,huw.symm⟩:=fun heq=>w.2 (hyv.symm.trans (congrArg Subtype.val heq)).symm;rw[Pi.single_eq_of_ne q329]
     have uf:∀ a:{x:V // x≠v₀},∑ z:V,N.qa y.1 z*(qo v₀ (fun t=>N.qD v₀ a t) y.1 -
           qo v₀ (fun t=>N.qD v₀ a t) z)=-1:=by
       intro a;rw[hyv];simp only[extZero_self,zero_sub,mul_neg,sum_neg_distrib]
       rw[←zI v₀
             (fun z=>N.qa v₀ z*qo v₀ (fun t=>N.qD v₀ a t) z) (by simp)]
       have q135:(∑ z:{z:V // z≠v₀},N.qa v₀ z.1*qo v₀ (fun t=>N.qD v₀ a t) z.1) =
           ∑ z:{z:V // z≠v₀},N.qa v₀ z.1*N.qD v₀ z a:=
         sum_congr rfl fun z _=>by rw[extZero_coe,N.wu]
       rw[q135,N.yf v₀ a]
     rw[uf w,uf u];ring
   · have uf:∀ a:{x:V // x≠v₀},∑ z:V,N.qa y.1 z*(qo v₀ (fun t=>N.qD v₀ a t) y.1 -
           qo v₀ (fun t=>N.qD v₀ a t) z) =
         (N.qB v₀*N.qD v₀) ⟨y.1,hyv⟩ a:=by
       intro a;rw[←N.zh v₀ (fun t=>N.qD v₀ a t) ⟨y.1,hyv⟩];simp only[mulVec,dotProduct,mul_apply]
       exact sum_congr rfl fun z _=>by rw[N.wu]
     rw[uf w,uf u,N.yr];have hyu:(⟨y.1,hyv⟩:{x:V // x≠v₀})≠u:=fun heq=>y.2 (congrArg Subtype.val heq);rw[one_apply_ne hyu,sub_zero]
     by_cases hyw:y=⟨w.1,huw.symm⟩
     · subst hyw;have:(⟨w.1,hyv⟩:{x:V // x≠v₀})=w:=ext rfl;rw[this,Matrix.one_apply_eq,Pi.single_eq_same]
     · have hyw':(⟨y.1,hyv⟩:{x:V // x≠v₀})≠w:=fun heq=>hyw (ext (congrArg (fun z:{x:V // x≠v₀}=>z.1) heq));rw[one_apply_ne hyw',Pi.single_eq_of_ne hyw]
 have hcol:h=(N.qD u.1).mulVec (Pi.single ⟨w.1,huw.symm⟩ (1:ℝ)):=by
   calc h=(1:Matrix _ _ ℝ).mulVec h:=(one_mulVec h).symm
     _=(N.qD u.1*N.qB u.1).mulVec h:=by rw[N.wE]
     _=(N.qD u.1).mulVec ((N.qB u.1).mulVec h):=(mulVec_mulVec _ _ _).symm
     _=(N.qD u.1).mulVec (Pi.single ⟨w.1,huw.symm⟩ (1:ℝ)):=by rw[hLh]
 have hw:=congrFun hcol ⟨w.1,huw.symm⟩
 have hrhs:(N.qD u.1).mulVec (Pi.single ⟨w.1,huw.symm⟩ (1:ℝ)) ⟨w.1,huw.symm⟩ =
     N.qD u.1 ⟨w.1,huw.symm⟩ ⟨w.1,huw.symm⟩:=by
   simp[mulVec,dotProduct,Pi.single_apply]
 rw[hrhs] at hw;rw[←hw];simp only[h,extZero_coe v₀ gw w,extZero_coe v₀ gu w,gw,gu,N.wu v₀ w u];ring
lemma wd (N:EN V) (x y:V) (uo:0<N.qa x y):N.qD x ⟨y,fun h=>by rw[h] at uo;linarith [N.qd x]⟩
   ⟨y,fun h=>by rw[h] at uo;linarith [N.qd x]⟩≤(N.qa x y)⁻¹:=by
 have vA:y≠x:=fun h=>by rw[h] at uo;linarith [N.qd x]
 let f:{z:V // z≠x}→ℝ:=fun z=>N.qD x z ⟨y,vA⟩;have q587:=N.wR x f
 have hLf:dotProduct f ((N.qB x).mulVec f)=N.qD x ⟨y,vA⟩ ⟨y,vA⟩:=by
  have vJ:(N.qB x).mulVec f=Pi.single ⟨y,vA⟩ (1:ℝ):=by
   ext z;have:=congrFun (congrFun (N.yr x) z) ⟨y,vA⟩;simpa[mulVec,dotProduct,mul_apply,f,one_apply,Pi.single_apply,eq_comm] using this
  rw[vJ];simp[dotProduct,Pi.single_apply,f]
 have q50:N.qa x y*(N.qD x ⟨y,vA⟩ ⟨y,vA⟩)^2 ≤
   dotProduct f ((N.qB x).mulVec f):=by
  rw[q587]
  have q79:N.qa x y*(qo x f x - qo x f y)^2 =
    N.qa x y*(N.qD x ⟨y,vA⟩ ⟨y,vA⟩)^2:=by
   simp[qo,vA,f]
  have pR:N.qa y x*(qo x f y - qo x f x)^2 =
    N.qa x y*(N.qD x ⟨y,vA⟩ ⟨y,vA⟩)^2:=by
   simp[qo,vA,f,N.qc]
  have q183:N.qa x y*(qo x f x - qo x f y)^2+N.qa y x*(qo x f y - qo x f x)^2 ≤
    ∑ u:V,∑ v:V,N.qa u v*(qo x f u - qo x f v)^2:=by
   have h1:N.qa x y*(qo x f x - qo x f y)^2 ≤
     ∑ v:V,N.qa x v*(qo x f x - qo x f v)^2:=
    single_le_sum (f:=fun v=>N.qa x v*(qo x f x - qo x f v)^2)
     (fun v _=>mul_nonneg (N.qb x v) (sq_nonneg _)) (mem_univ y)
   have h2:N.qa y x*(qo x f y - qo x f x)^2 ≤
     ∑ v:V,N.qa y v*(qo x f y - qo x f v)^2:=
    single_le_sum (f:=fun v=>N.qa y v*(qo x f y - qo x f v)^2)
     (fun v _=>mul_nonneg (N.qb y v) (sq_nonneg _)) (mem_univ x)
   have h3:(∑ v:V,N.qa x v*(qo x f x - qo x f v)^2)+(∑ v:V,N.qa y v*(qo x f y - qo x f v)^2) ≤
     ∑ u:V,∑ v:V,N.qa u v*(qo x f u - qo x f v)^2:=by
    rw[←Finset.sum_pair (f:=fun u=>∑ v:V,N.qa u v*(qo x f u - qo x f v)^2) vA.symm];exact Finset.sum_le_univ_sum_of_nonneg fun u=>sum_nonneg fun v _=>mul_nonneg (N.qb u v) (sq_nonneg _)
   linarith
  linarith
 rw[hLf] at q50;have vI:=N.jN x ⟨y,vA⟩
 have h1:N.qa x y*N.qD x ⟨y,vA⟩ ⟨y,vA⟩≤1:=by nlinarith
 rw[←one_div,le_div_iff₀ uo];linarith
noncomputable def qV (N:EN V) (v₀:V):ℝ:=Finset.univ.sup' (by
  obtain⟨y,hy⟩:=N.zj v₀
  exact⟨⟨y,hy⟩,mem_univ _⟩) (fun x:{x:V // x≠v₀}=>N.qD v₀ x x)
lemma zR (N:EN V) (v₀:V) (x:{x:V // x≠v₀}) :
  N.qD v₀ x x≤N.qV v₀:=
 le_sup' (f:=fun x:{x:V // x≠v₀}=>N.qD v₀ x x) (mem_univ x)
lemma yx (N:EN V) (v₀:V):0<N.qV v₀:=by
 obtain⟨y,hy⟩:=N.zj v₀;exact lt_of_lt_of_le (N.jN v₀ ⟨y,hy⟩) (N.zR v₀ ⟨y,hy⟩)
lemma yj (N:EN V) (v₀:V) (x:{x:V // x≠v₀}) :
  1≤N.zt x.1 v₀:=by
 rw[N.wI v₀ x];have ua:Summable (fun k:ℕ=>∑ y:{y:V // y≠v₀},(N.qs v₀^k) x y):=summable_sum fun y _=>N.zk v₀ x y
 have h0:∑ y:{y:V // y≠v₀},(N.qs v₀^0) x y=1:=by
  simp[one_apply]
 rw[←h0];exact ua.le_tsum 0 (fun k _=>sum_nonneg fun y _=>N.za v₀ k x y)
lemma kM (N:EN V) (v₀:V) :
  2≤N.qm*N.qV v₀:=by
 obtain⟨y,hy⟩:=N.zj v₀;have h1:=N.yj v₀ ⟨y,hy⟩;have h2:=N.yj y ⟨v₀,hy.symm⟩;have hc:=N.kq v₀ y hy;have uR:=N.zR v₀ ⟨y,hy⟩;nlinarith [N.zx]
end EN
def zb {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected):EN (Fin n) where
 qa x y:=if G.Adj x y then 1 else 0
 qb x y:=by split_ifs <;> norm_num
 qc x y:=by
  by_cases h:G.Adj x y
  ·rw[if_pos h,if_pos h.symm]
  ·rw[if_neg h,if_neg (fun h'=>h h'.symm)]
 qd x:=by simp
 qf x y:=by
  obtain⟨p⟩:=vz x y
  induction p with
  | nil=>exact Relation.ReflTransGen.refl
  | @cons a b c um _ ih =>
   exact Relation.ReflTransGen.head (by simp[um]) ih
 qe:=by simpa using hn
lemma kS {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (x:Fin n) :
  (zb G hn vz).qg x=(G.degree x:ℝ):=by
 unfold EN.qg zb;simp only[sum_boole];congr 1;rw[SimpleGraph.degree];congr 1;ext y;simp[mem_neighborFinset]
lemma jX {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) :
  (zb G hn vz).qm=∑ u:Fin n,(G.degree u:ℝ):=by
 unfold EN.qm;simp_rw[kS]
lemma yG {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (v:Fin n) :
  stationaryDist G v=(zb G hn vz).qg v/(zb G hn vz).qm:=by
 unfold stationaryDist;rw[kS,jX]
lemma kB {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (x y:Fin n):(zb G hn vz).qA x y =
   if G.Adj x y then (G.degree x:ℝ)⁻¹ else 0:=by
 unfold EN.qA;rw[kS];simp only[zb];split_ifs
 ·rw[one_div]
 ·rw[zero_div]
lemma wF {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (v₀:Fin n):∀(k:ℕ) (x y:{z:Fin n // z≠v₀}),((zb G hn vz).qs v₀^k) x y=∑ w:Fin (k+1)→Fin n,
         if visitCount w v₀=0∧w (last k)=y.1 then walkProb G x.1 w else 0:=by
 intro k
 induction k with
 | zero =>
   intro x y;rw[pow_zero,one_apply];rw[sum_eq_single (fun _=>x.1)]
   · have hvc:visitCount (fun _:Fin 1=>x.1) v₀=0:=by
       unfold visitCount;rw[card_eq_zero,filter_eq_empty_iff];intro i _;exact x.2
     have hwp:walkProb G x.1 (fun _:Fin 1=>x.1)=1:=by
       unfold walkProb IsValidWalk;rw[if_pos ⟨rfl,fun i=>elim0 i⟩];simp
     by_cases uo:x=y
     · subst uo;simp[hvc,hwp]
     · have hxy':x.1≠y.1:=fun h=>uo (ext h);simp[uo,hxy']
   · intro w _ hw;split_ifs
     · refine zG G x.1 w ?_;intro h0;apply hw;funext i;rw[Fin.eq_zero i,h0]
     · rfl
   · intro h;exact absurd (mem_univ _) h
 | succ k ih =>
   intro x y;rw[pow_succ,mul_apply]
   let e:(Fin (k+2)→Fin n) ≃ (Fin (k+1)→Fin n) × Fin n:=
     { toFun:=fun w=>(fun i=>w i.castSucc,w (last (k+1)))
       invFun:=fun p=>snoc (α:=fun _=>Fin n) p.1 p.2
       left_inv:=fun w=>by funext i;refine Fin.lastCases ?_ ?_ i <;> simp
       right_inv:=fun⟨f,a⟩=>by ext <;> simp }
   rw[←sum_comp e.symm,sum_prod_type,sum_comm];rw[sum_eq_single y.1]
   · simp only[e,coe_fn_symm_mk,Fin.snoc_last,and_true]
     have q592:∀ f:Fin (k+1)→Fin n,
         (if visitCount (snoc (α:=fun _=>Fin n) f y.1) v₀=0
          then walkProb G x.1 (snoc (α:=fun _=>Fin n) f y.1) else 0) =
         (if visitCount f v₀=0 then walkProb G x.1 f else 0) *
           (zb G hn vz).qA (f (last k)) y.1:=by
       intro f;set sf:Fin (k+2)→Fin n:=snoc (α:=fun _=>Fin n) f y.1
       have uh:∀ i:Fin (k+1),sf i.castSucc=f i:=fun i =>
         Fin.snoc_castSucc (α:=fun _=>Fin n) y.1 f i
       have q184:visitCount sf v₀=0↔visitCount f v₀=0:=by
         simp only[visitCount,card_eq_zero,filter_eq_empty_iff];constructor
         · intro h i _;have hi:=h (mem_univ i.castSucc);rwa [uh i] at hi
         · intro h i _;refine Fin.lastCases ?_ ?_ i
           · simpa[sf] using y.2
           · intro j;have hj:=h (mem_univ j);rwa [uh j]
       have hwp:walkProb G x.1 sf =
           walkProb G x.1 f*(zb G hn vz).qA (f (last k)) y.1:=by
         rw[kB];unfold walkProb IsValidWalk
         by_cases hf:f 0=x.1∧∀ i:Fin k,G.Adj (f i.castSucc) (f i.succ)
         · by_cases um:G.Adj (f (last k)) y.1
           · have q213:sf 0=x.1 ∧
                 ∀ i:Fin (k+1),G.Adj (sf i.castSucc) (sf i.succ):=by
               refine⟨by simpa[sf] using hf.1,fun i=>Fin.lastCases ?_ ?_ i⟩
               · simpa[sf] using um
               · intro j;have vV:j.castSucc.succ=j.succ.castSucc:=Fin.ext rfl;rw[uh j.castSucc,vV,uh j.succ];exact hf.2 j
             rw[if_pos q213,if_pos hf,if_pos um,Fin.prod_univ_castSucc];rw[uh (last k)];congr 1;refine prod_congr rfl fun i _=>?_;rw[uh i.castSucc]
           · have hns:¬ (sf 0=x.1∧∀ i:Fin (k+1),G.Adj (sf i.castSucc) (sf i.succ)):=by
               intro h;have vO:=h.2 (last k);simp[sf] at vO;exact um vO
             rw[if_neg hns,if_pos hf,if_neg um,mul_zero]
         · have hns:¬ (sf 0=x.1∧∀ i:Fin (k+1),G.Adj (sf i.castSucc) (sf i.succ)):=by
             intro h;apply hf
             refine⟨by simpa[sf] using h.1,fun j=>?_⟩
             have hj:=h.2 j.castSucc;have vV:j.castSucc.succ=j.succ.castSucc:=Fin.ext rfl;rw[uh j.castSucc,vV,uh j.succ] at hj;exact hj
           rw[if_neg hns,if_neg hf,zero_mul]
       by_cases hvc:visitCount f v₀=0
       · rw[if_pos (q184.mpr hvc),if_pos hvc,hwp]
       · rw[if_neg (fun h=>hvc (q184.mp h)),if_neg hvc,zero_mul]
     have q216 :
         (∑ f:Fin (k+1)→Fin n,
           if visitCount (snoc (α:=fun _=>Fin n) f y.1) v₀=0
           then walkProb G x.1 (snoc (α:=fun _=>Fin n) f y.1) else 0) =
         ∑ f:Fin (k+1)→Fin n,(if visitCount f v₀=0 then walkProb G x.1 f else 0) *
             (zb G hn vz).qA (f (last k)) y.1:=
       sum_congr rfl fun f _=>q592 f
     rw[q216]
     rw[←Finset.sum_fiberwise_of_maps_to (g:=fun f:Fin (k+1)→Fin n=>f (last k))
           (t:=Finset.univ) (fun _ _=>mem_univ _)]
     have q319:∑ f∈Finset.univ.filter (fun f:Fin (k+1)→Fin n=>f (last k)=v₀),(if visitCount f v₀=0 then walkProb G x.1 f else 0) *
           (zb G hn vz).qA (f (last k)) y.1=0:=by
       refine sum_eq_zero fun f hf=>?_;have hfl:f (last k)=v₀:=(mem_filter.mp hf).2
       have hne0:visitCount f v₀≠0:=by
         unfold visitCount;rw[ne_eq,card_eq_zero,filter_eq_empty_iff];push Not;exact⟨last k,mem_univ _,hfl⟩
       rw[if_neg hne0,zero_mul]
     rw[←EN.zI v₀
           (fun u=>∑ f∈Finset.univ.filter (fun f:Fin (k+1)→Fin n=>f (last k)=u),(if visitCount f v₀=0 then walkProb G x.1 f else 0)*(zb G hn vz).qA (f (last k)) y.1) q319]
     refine sum_congr rfl fun z _=>?_;rw[ih x z];dsimp only[EN.qs];rw[sum_mul];rw[←sum_subset (Finset.filter_subset (fun f:Fin (k+1)→Fin n=>f (last k)=z.1) Finset.univ)]
     · refine sum_congr rfl fun f hf=>?_;have hfz:f (last k)=z.1:=(mem_filter.mp hf).2;rw[hfz]
       by_cases hvc:visitCount f v₀=0
       · simp[hvc]
       · simp[hvc]
     · intro f _ hf;have hfz:f (last k)≠z.1:=fun h=>hf (mem_filter.mpr ⟨mem_univ _,h⟩);simp[hfz]
   · intro u _ huy;refine sum_eq_zero fun f _=>?_;simp[e,huy]
   · intro h;exact absurd (mem_univ _) h
lemma wS {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (x v₀:Fin n) :
  (zb G hn vz).zt x v₀≤ coverTimeFrom G x:=by
 by_cases ul:x=v₀
 ·simp only[EN.zt,dif_pos ul];linarith [kA G hn vz x]
 ·rw[(zb G hn vz).wI v₀ ⟨x,ul⟩,wj]
  have ub:∀ k:ℕ,∑ y:{y:Fin n // y≠v₀},((zb G hn vz).qs v₀^k) ⟨x,ul⟩ y ≤
     qy G x (fun _=>1) k:=by
   intro k;rw[←yi];simp_rw[wF G hn vz v₀ k ⟨x,ul⟩];rw[sum_comm];refine sum_le_sum fun w _=>?_
   by_cases hvc:visitCount w v₀=0
   ·rw[if_pos ⟨v₀,hvc⟩]
    have q265:w (last k)≠v₀:=by
     unfold visitCount at hvc;rw[card_eq_zero,filter_eq_empty_iff] at hvc;exact hvc (mem_univ (last k))
    rw[sum_eq_single ⟨w (last k),q265⟩]
    ·simp[hvc]
    ·intro y _ hy;have hy':w (last k)≠y.1:=fun h=>hy (ext h.symm);simp[hy']
    ·intro h;exact absurd (mem_univ _) h
   ·simp only[hvc,false_and,↓reduceIte,Finset.sum_const_zero];split_ifs
    ·exact zv G x w
    ·exact le_rfl
  have pE:Summable (fun k:ℕ =>
    ∑ y:{y:Fin n // y≠v₀},((zb G hn vz).qs v₀^k) ⟨x,ul⟩ y):=
   summable_sum fun y _=>(zb G hn vz).zk v₀ ⟨x,ul⟩ y
  exact pE.tsum_le_tsum ub (wc G hn vz x)
lemma zP {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (v₀:Fin n) :
  (zb G hn vz).qm*(zb G hn vz).qV v₀≤2*coverTime G:=by
 set N:=zb G hn vz
 have uR:∀ x:{x:Fin n // x≠v₀},N.qm*N.qD v₀ x x≤2*coverTime G:=by
  intro x;rw[←N.kq v₀ x.1 x.2];have h1:=le_trans (wS G hn vz x.1 v₀) (yb G x.1);have h2:=le_trans (wS G hn vz v₀ x.1) (yb G v₀);linarith
 have hsup:N.qV v₀≤(2*coverTime G)/N.qm:=by
  unfold EN.qV;rw[Finset.sup'_le_iff];intro x _
  exact (le_div_iff₀ N.zx).mpr (by rw[mul_comm];exact uR x)
 have vJ:N.qV v₀*N.qm≤2*coverTime G:=(le_div_iff₀ N.zx).mp hsup;linarith
end M0
end

section
open scoped BigOperators Matrix Classical ENNReal
namespace M0
open OMA.S_mo_50137
namespace EN
variable {V:Type*} [Fintype V] [DecidableEq V]
def zf (α:Type*):List α ≃ Σ k:ℕ,Fin k→α where
 toFun l:=⟨l.length,fun i=>l.get i⟩
 invFun p:=ofFn p.2
 left_inv l:=List.ofFn_get l
 right_inv p:=by
   rcases p with ⟨k,f⟩
   dsimp only;refine Sigma.ext (length_ofFn (f:=f)) ?_;refine Function.hfunext (congrArg Fin length_ofFn) fun i j hij=>?_
   have hsig:(⟨(ofFn f).length,i⟩:Σ n:ℕ,Fin n)=⟨k,j⟩:=
     Sigma.ext (length_ofFn (f:=f)) hij
   have uf:i.val=j.val:=congrArg (fun q:Σ n:ℕ,Fin n=>q.2.val) hsig
   exact heq_of_eq (by simp only[List.get_eq_getElem,List.getElem_ofFn];congr 1;exact Fin.ext uf)
lemma yt {α:Type*} (f:Option α→E0) :
  (∑' o:Option α,f o)=f none+∑' a:α,f (some a):=by
 rw[ENNReal.tsum_eq_add_tsum_ite none];congr 1
 symm
 have h:=(Option.some_injective α).tsum_eq (f:=fun o=>if o=none then 0 else f o) (by
  intro o ho
  cases o with
  | none=>exact absurd (by simp) ho
  | some a=>exact⟨a,rfl⟩)
 refine h.trans ?_;congr 1;funext o
 by_cases ho:o=none <;> simp[ho]
lemma yg (f:ℕ→E0) :
  (∑' k:ℕ,f k)=f 0+∑' k:ℕ,f (k+1):=by
 rw[ENNReal.tsum_eq_add_tsum_ite 0];congr 1
 symm
 have h:=Nat.succ_injective.tsum_eq (f:=fun k=>if k=0 then 0 else f k) (by
  intro k hk
  cases k with
  | zero=>exact absurd (by simp) hk
  | succ m=>exact⟨m,rfl⟩)
 refine h.trans ?_;congr 1;funext k
 by_cases hk:k=0 <;> simp[hk]
def zU (α:Type*):List α ≃ Option (α × List α) where
 toFun
   | []=>none
   | a :: l=>some (a,l)
 invFun
   | none=>[]
   | some (a,l)=>a :: l
 left_inv
   | []=>rfl
   | _ :: _=>rfl
 right_inv
   | none=>rfl
   | some (_,_)=>rfl
noncomputable def qx (N:EN V) (x y:V):E0:=ofReal (N.qA x y)
noncomputable def qn (N:EN V):V→List V→E0
 | _,[]=>1
 | u,x :: xs=>N.qx u x*N.qn x xs
lemma zT (N:EN V):∀(u:V) (xs ys:List V),N.qn u (xs++ys)=N.qn u xs*N.qn (xs.getLastD u) ys
 | u,[],ys=>by simp[qn]
 | u,x :: xs,ys=>by
  simp only[cons_append,qn,getLastD_cons,mul_assoc];rw[N.zT x xs ys]
lemma jO (N:EN V) :
   ∀(m:ℕ) (u:V),∑ f:Fin m→V,N.qn u (ofFn f)=1:=by
 intro m
 induction m with
 | zero =>
   intro u;rw[sum_eq_single elim0]
   · simp[qn]
   · intro f _ hf;exact absurd (Subsingleton.elim f elim0) hf
   · intro h;exact absurd (mem_univ _) h
 | succ m ih =>
   intro u
   let e:(Fin (m+1)→V) ≃ V × (Fin m→V):=
     { toFun:=fun f=>(f 0,fun i=>f i.succ)
       invFun:=fun p=>cons p.1 p.2
       left_inv:=fun f=>by funext i;refine Fin.cases ?_ ?_ i <;> simp
       right_inv:=fun⟨a,g⟩=>by simp }
   rw[←sum_comp e.symm,sum_prod_type]
   have vD:∀(a:V) (g:Fin m→V),N.qn u (ofFn (e.symm (a,g))) =
         N.qx u a*N.qn a (ofFn g):=fun a g=>by
     simp[e,ofFn_succ,qn]
   simp_rw[vD,←mul_sum,ih,mul_one,qx];rw[←ofReal_sum_of_nonneg (fun a _=>N.qK u a),N.zo u,ofReal_one]
noncomputable def zc (N:EN V) (v₀:V) :
  {x:V // x≠v₀}→List {x:V // x≠v₀}→E0
 | x,[]=>N.qx x.1 v₀
 | x,y :: ys=>N.qx x.1 y.1*N.zc v₀ y ys
noncomputable def qq (N:EN V) (v₀:V):List {x:V // x≠v₀}→E0
 | []=>0
 | x :: xs=>N.qx v₀ x.1*N.zc v₀ x xs
lemma yQ (N:EN V) (v₀:V):∀(x:{x:V // x≠v₀}) (xs:List {x:V // x≠v₀}),N.zc v₀ x xs=N.qn x.1 (xs.map Subtype.val++[v₀])
 | x,[]=>by simp[zc,qn]
 | x,y :: ys=>by simp[zc,qn,N.yQ v₀ y ys]
lemma zn (N:EN V) (v₀:V):∀(e:List {x:V // x≠v₀}),e≠[]→N.qq v₀ e=N.qn v₀ (e.map Subtype.val++[v₀])
 | [],h=>absurd rfl h
 | x :: xs,_=>by simp[qq,qn,N.yQ v₀ x xs]
lemma jj (N:EN V) (v₀:V):∀(k:ℕ) (x:{x:V // x≠v₀}),∑ f:Fin k→{x:V // x≠v₀},N.zc v₀ x (ofFn f)=ofReal ((∑ y:{y:V // y≠v₀},(N.qs v₀^k) x y) -
         (∑ y:{y:V // y≠v₀},(N.qs v₀^(k+1)) x y)):=by
 intro k
 induction k with
 | zero =>
   intro x
   have h1:∑ f:Fin 0→{x:V // x≠v₀},N.zc v₀ x (ofFn f)=N.qx x.1 v₀:=by
     rw[sum_eq_single elim0]
     · simp[zc]
     · intro f _ hf;exact absurd (Subsingleton.elim f elim0) hf
     · intro h;exact absurd (mem_univ _) h
   rw[h1,qx];congr 1
   have h0:∑ y:{y:V // y≠v₀},(N.qs v₀^0) x y=1:=by
     simp[one_apply]
   have q579:∑ y:{y:V // y≠v₀},(N.qs v₀^1) x y=1 - N.qA x.1 v₀:=by
     simp only[pow_one,qs];rw[zM v₀ (fun y=>N.qA x.1 y),N.zo x.1]
   rw[h0,q579];ring
 | succ k ih =>
   intro x
   let e:(Fin (k+1)→{x:V // x≠v₀}) ≃ {x:V // x≠v₀} × (Fin k→{x:V // x≠v₀}):=
     { toFun:=fun f=>(f 0,fun i=>f i.succ)
       invFun:=fun p=>cons p.1 p.2
       left_inv:=fun f=>by funext i;refine Fin.cases ?_ ?_ i <;> simp
       right_inv:=fun⟨a,g⟩=>by simp }
   rw[←sum_comp e.symm,sum_prod_type]
   have vD:∀(a:{x:V // x≠v₀}) (g:Fin k→{x:V // x≠v₀}),N.zc v₀ x (ofFn (e.symm (a,g))) =
         N.qx x.1 a.1*N.zc v₀ a (ofFn g):=fun a g=>by
     simp[e,ofFn_succ,zc]
   simp_rw[vD,←mul_sum,ih,qx]
   have q15:∀ a:{x:V // x≠v₀},
       0≤(∑ y,(N.qs v₀^k) a y) - (∑ y,(N.qs v₀^(k+1)) a y):=fun a =>
     sub_nonneg.mpr (N.zz v₀ a (Nat.le_succ k))
   have vJ:∀ a:{x:V // x≠v₀},ofReal (N.qA x.1 a.1)*ofReal ((∑ y,(N.qs v₀^k) a y) - (∑ y,(N.qs v₀^(k+1)) a y))=ofReal (N.qs v₀ x a *
         ((∑ y,(N.qs v₀^k) a y) - (∑ y,(N.qs v₀^(k+1)) a y))):=fun a =>
     (ofReal_mul (N.qK x.1 a.1)).symm
   simp_rw[vJ];rw[←ofReal_sum_of_nonneg fun a _=>mul_nonneg (N.kp v₀ x a) (q15 a)];congr 1;simp_rw[mul_sub,sum_sub_distrib]
   congr 1 <;> {
     simp_rw[pow_succ',mul_apply];rw[sum_comm];simp_rw[mul_sum]
   }
lemma wv (N:EN V) (v₀:V) (x:{x:V // x≠v₀}) :
  ∑' xs:List {x:V // x≠v₀},N.zc v₀ x xs=1:=by
 rw[←(zf _).symm.tsum_eq,tsum_sigma']
 have pu:∀ k:ℕ,(∑' f:Fin k→{x:V // x≠v₀},N.zc v₀ x (ofFn f)) =
   ofReal ((∑ y,(N.qs v₀^k) x y) - (∑ y,(N.qs v₀^(k+1)) x y)):=fun k=>by
  rw[tsum_fintype];exact N.jj v₀ k x
 simp_rw[zf,coe_fn_symm_mk,pu];rw[tsum_eq_iSup_nat]
 have q288:∀ n:ℕ,(∑ k∈range n,ofReal ((∑ y,(N.qs v₀^k) x y) - (∑ y,(N.qs v₀^(k+1)) x y))) =
   ofReal (1 - ∑ y,(N.qs v₀^n) x y):=by
  intro n;rw[←ofReal_sum_of_nonneg fun k _=>sub_nonneg.mpr (N.zz v₀ x (Nat.le_succ k))];congr 1
  induction n with
  | zero=>simp[one_apply]
  | succ n ih=>rw[sum_range_succ,ih];ring
 simp_rw[q288];apply le_antisymm
 ·exact iSup_le fun n=>ofReal_le_one.mpr (by
   have hnn:0≤∑ y,(N.qs v₀^n) x y:=sum_nonneg fun y _=>N.za v₀ n x y
   linarith)
 ·have uS:Tendsto (fun n:ℕ=>ofReal (1 - ∑ y,(N.qs v₀^n) x y))
    atTop (nhds (ofReal (1 - 0))):=by
   have h0:Tendsto (fun n:ℕ=>∑ y:{y:V // y≠v₀},(N.qs v₀^n) x y)
     atTop (nhds 0):=
    (summable_sum fun y _=>N.zk v₀ x y).tendsto_atTop_zero
   exact continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub h0)
  rw[sub_zero,ofReal_one] at uS;exact le_of_tendsto_of_tendsto' uS tendsto_const_nhds fun n=>le_iSup (fun n=>ofReal (1 - ∑ y,(N.qs v₀^n) x y)) n
lemma zO (N:EN V) (v₀:V) :
  ∑' e:List {x:V // x≠v₀},N.qq v₀ e=1:=by
 rw[←(zU _).symm.tsum_eq,yt];simp only[zU,coe_fn_symm_mk,qq,zero_add];rw[tsum_prod',tsum_fintype];simp_rw[ENNReal.tsum_mul_left,N.wv v₀,mul_one,qx];rw[←ofReal_sum_of_nonneg fun x _=>N.qK v₀ x.1];rw[zM v₀ (fun x=>N.qA v₀ x),N.zo v₀];simp[qA,N.qd]
noncomputable def zJ (N:EN V) (v₀:V) (lam:{x:V // x≠v₀}→ℝ)
  (xs:List {x:V // x≠v₀}):E0:=
 (xs.map (fun x=>ofReal (N.qg x.1/(N.qg x.1+lam x)))).prod
lemma jk (N:EN V) (v₀:V) (lam:{x:V // x≠v₀}→ℝ) (vM:∀ x,0≤ lam x):∀ xs:List {x:V // x≠v₀},N.zJ v₀ lam xs≤1
 | []=>by simp[zJ]
 | x :: xs=>by
  simp only[zJ,map_cons,prod_cons]
  have h1:ofReal (N.qg x.1/(N.qg x.1+lam x))≤1:=ofReal_le_one.mpr (div_le_one_of_le₀ (by linarith [vM x]) (by linarith [N.qI x.1,vM x]))
  exact mul_le_one' h1 (N.jk v₀ lam vM xs)
lemma kx (N:EN V) (v₀:V) (lam:{x:V // x≠v₀}→ℝ) (vM:∀ x,0≤ lam x):(∑' e:List {x:V // x≠v₀},N.qq v₀ e*N.zJ v₀ lam e)=ofReal ((N.qg v₀)⁻¹*dotProduct (fun x:{x:V // x≠v₀}=>N.qa v₀ x.1)
         ((N.qB v₀+diagonal lam)⁻¹.mulVec (fun x:{x:V // x≠v₀}=>N.qa x.1 v₀))):=by
 let uE:{x:V // x≠v₀}→E0:=fun x=>∑' xs:List {x:V // x≠v₀},N.zc v₀ x xs*N.zJ v₀ lam (x :: xs)
 have q499:∀ x,uE x≤1:=fun x=>by
   calc uE x≤∑' xs,N.zc v₀ x xs*1:=
         tsum_le_tsum fun xs=>by gcongr;exact N.jk v₀ lam vM _
     _=1:=by simpa using N.wv v₀ x
 have q160:∀ x,uE x≠⊤:=fun x=>ne_top_of_le_ne_top one_ne_top (q499 x);let u:{x:V // x≠v₀}→ℝ:=fun x=>(uE x).toReal
 have q498:∀ x,uE x=ofReal (N.qg x.1/(N.qg x.1+lam x)) *
     (N.qx x.1 v₀+∑ y:{y:V // y≠v₀},N.qx x.1 y.1*uE y):=by
   intro x
   conv_lhs=>dsimp only[uE]
   rw[←(zU _).symm.tsum_eq,yt];simp only[zU,coe_fn_symm_mk,zc,zJ,map_cons,prod_cons,map_nil,prod_nil,mul_one];rw[tsum_prod',tsum_fintype]
   have ue:∀ y:{y:V // y≠v₀},(∑' ys:List {x:V // x≠v₀},N.qx x.1 y.1*N.zc v₀ y ys*(ofReal (N.qg x.1/(N.qg x.1+lam x))*(ofReal (N.qg y.1/(N.qg y.1+lam y))*(List.map (fun z:{x:V // x≠v₀}=>ofReal (N.qg z.1/(N.qg z.1+lam z))) ys).prod))) =
       ofReal (N.qg x.1/(N.qg x.1+lam x))*(N.qx x.1 y.1*uE y):=by
     intro y
     have vH:∀ ys:List {x:V // x≠v₀},N.qx x.1 y.1*N.zc v₀ y ys*(ofReal (N.qg x.1/(N.qg x.1+lam x))*(ofReal (N.qg y.1/(N.qg y.1+lam y))*(List.map (fun z:{x:V // x≠v₀}=>ofReal (N.qg z.1/(N.qg z.1+lam z))) ys).prod))=(ofReal (N.qg x.1/(N.qg x.1+lam x))*N.qx x.1 y.1) *
           (N.zc v₀ y ys*N.zJ v₀ lam (y :: ys)):=fun ys=>by
       simp only[zJ,map_cons,prod_cons];ring
     simp_rw[vH,ENNReal.tsum_mul_left];dsimp only[uE];ring
   simp_rw[ue,←mul_sum];ring
 have pq:∀ x,u x=(N.qg x.1/(N.qg x.1+lam x)) *
     (N.qA x.1 v₀+∑ y:{y:V // y≠v₀},N.qA x.1 y.1*u y):=by
   intro x;have h:=congrArg ENNReal.toReal (q498 x)
   have q550:0≤N.qg x.1/(N.qg x.1+lam x):=div_nonneg (N.qI x.1).le (by linarith [N.qI x.1,vM x])
   have q397:(∑ y:{y:V // y≠v₀},N.qx x.1 y.1*uE y)≠⊤:=ENNReal.sum_ne_top.mpr fun y _=>mul_ne_top ofReal_ne_top (q160 y);rw[toReal_mul,toReal_ofReal q550,qx,toReal_add ofReal_ne_top q397,toReal_ofReal (N.qK x.1 v₀)] at h
   have ug:(∑ y:{y:V // y≠v₀},N.qx x.1 y.1*uE y).toReal =
       ∑ y:{y:V // y≠v₀},N.qA x.1 y.1*u y:=by
     have vA:∀ y∈(Finset.univ:Finset {y:V // y≠v₀}),N.qx x.1 y.1*uE y≠⊤:=fun y _=>mul_ne_top ofReal_ne_top (q160 y);rw[ENNReal.toReal_sum vA];refine sum_congr rfl fun y _=>?_;rw[toReal_mul,qx,toReal_ofReal (N.qK x.1 y.1)]
   rwa [ug] at h
 have hLu:(N.qB v₀+diagonal lam).mulVec u =
     fun x:{x:V // x≠v₀}=>N.qa x.1 v₀:=by
   ext x
   have q243:0<N.qg x.1+lam x:=by linarith [N.qI x.1,vM x]
   have hx2:(N.qg x.1+lam x)*u x =
       N.qa x.1 v₀+∑ y:{y:V // y≠v₀},N.qa x.1 y.1*u y:=by
     have vJ:=congrArg (fun r=>(N.qg x.1+lam x)*r) (pq x);rw[←mul_assoc,mul_div_cancel₀ _ q243.ne'] at vJ;rw[vJ,mul_add,mul_sum];congr 1
     · unfold qA;exact mul_div_cancel₀ _ (N.qI x.1).ne'
     · refine sum_congr rfl fun y _=>?_;unfold qA;rw[←mul_assoc,mul_div_cancel₀ _ (N.qI x.1).ne']
   rw[add_mulVec,Pi.add_apply,mulVec_diagonal]
   have q527:(N.qB v₀).mulVec u x =
       N.qg x.1*u x - ∑ y:{y:V // y≠v₀},N.qa x.1 y.1*u y:=by
     rw[N.zh v₀ u x];simp only[extZero_coe,mul_sub,sum_sub_distrib,←sum_mul];congr 1
     rw[←zI v₀ (fun z=>N.qa x.1 z*qo v₀ u z) (by simp)]
     exact sum_congr rfl fun z _=>by rw[extZero_coe]
   rw[q527];linarith
 have q17:(N.qB v₀+diagonal lam)⁻¹*(N.qB v₀+diagonal lam)=1:=nonsing_inv_mul _
     (isUnit_iff_ne_zero.mpr (N.zH v₀ lam vM).det_pos.ne')
 have q502:u=(N.qB v₀+diagonal lam)⁻¹.mulVec
     (fun x:{x:V // x≠v₀}=>N.qa x.1 v₀):=by
   calc u=(1:Matrix _ _ ℝ).mulVec u:=(one_mulVec u).symm
     _=((N.qB v₀+diagonal lam)⁻¹*(N.qB v₀+diagonal lam)).mulVec u:=by
         rw[q17]
     _=(N.qB v₀+diagonal lam)⁻¹.mulVec
           ((N.qB v₀+diagonal lam).mulVec u):=(mulVec_mulVec _ _ _).symm
     _=_:=by rw[hLu]
 rw[←(zU _).symm.tsum_eq,yt];simp only[zU,coe_fn_symm_mk,qq,zero_mul,zero_add];rw[tsum_prod',tsum_fintype]
 have ub:∀ x:{x:V // x≠v₀},(∑' xs:List {x:V // x≠v₀},N.qx v₀ x.1*N.zc v₀ x xs*N.zJ v₀ lam (x :: xs)) =
     ofReal (N.qA v₀ x.1*u x):=fun x=>by
   simp_rw[mul_assoc,ENNReal.tsum_mul_left];change N.qx v₀ x.1*uE x=_;rw[qx,←ofReal_toReal (q160 x),ofReal_mul (N.qK v₀ x.1)]
 simp_rw[ub];rw[←ofReal_sum_of_nonneg fun x _=>mul_nonneg (N.qK v₀ x.1) toReal_nonneg];congr 1;change ∑ x:{x:V // x≠v₀},N.qA v₀ x.1*u x=_;rw[q502,dotProduct,mul_sum];refine sum_congr rfl fun x _=>?_;unfold qA;ring
noncomputable def qM (N:EN V) (v₀:V) (k:ℕ):ℝ:=∑ x:{x:V // x≠v₀},N.qA v₀ x.1*∑ y:{y:V // y≠v₀},(N.qs v₀^k) x y
lemma kY (N:EN V) (v₀:V) (k:ℕ):0≤N.qM v₀ k:=sum_nonneg fun x _=>mul_nonneg (N.qK v₀ x.1) (sum_nonneg fun y _=>N.za v₀ k x y)
lemma vk (N:EN V) (v₀:V):N.qM v₀ 0=1:=by
 unfold qM;simp only[pow_zero,one_apply,sum_ite_eq,mem_univ,↓reduceIte,mul_one];rw[zM v₀ (fun x=>N.qA v₀ x),N.zo v₀];simp[qA,N.qd]
lemma jY (N:EN V) (v₀:V):Antitone (N.qM v₀):=fun _ _ uR=>sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (N.zz v₀ x uR) (N.qK v₀ x.1)
lemma jv (N:EN V) (v₀:V) :
  ∑' k:ℕ,ofReal (N.qM v₀ k)=ofReal (N.qm/N.qg v₀ - 1):=by
 have ua:Summable (N.qM v₀):=summable_sum fun x _=>(summable_sum fun y _=>N.zk v₀ x y).mul_left _;rw[←ofReal_tsum_of_nonneg (N.kY v₀) ua];congr 1;unfold qM;rw[Summable.tsum_finsetSum (fun x _=>(summable_sum fun y _=>N.zk v₀ x y).mul_left _)];simp_rw[tsum_mul_left,←N.wI v₀]
 have h1:∑ x:{x:V // x≠v₀},N.qA v₀ x.1*N.zt x.1 v₀=(N.qg v₀)⁻¹*∑ y:{y:V // y≠v₀},
    (∑ x:{x:V // x≠v₀},N.qa v₀ x.1*N.qD v₀ x y)*N.qg y.1:=by
  simp_rw[sum_mul];rw[sum_comm,mul_sum];refine sum_congr rfl fun x _=>?_;simp only[zt,dif_neg x.2,qA,mul_sum]
  exact sum_congr rfl fun y _=>by ring
 rw[h1];simp_rw[N.yf v₀,one_mul];rw[zM v₀ N.qg];have q81:(∑ u:V,N.qg u)=N.qm:=rfl;rw[q81];have vI:=(N.qI v₀).ne';field_simp[vI]
lemma kC (N:EN V) (v₀:V) (x:{x:V // x≠v₀}):(∑' k:ℕ,((k+1:ℕ):E0)*ofReal (∑ y:{y:V // y≠v₀},(N.qs v₀^k) x y)) =
     ofReal (∑ z:{z:V // z≠v₀},(N.qD v₀ x z*N.qg z.1)*N.zt z.1 v₀):=by
 let d:(Σ k:ℕ,Fin (k+1)) ≃ ℕ × ℕ:=
   { toFun:=fun p=>(p.2.val,p.1 - p.2.val)
     invFun:=fun q=>⟨q.1+q.2,⟨q.1,by omega⟩⟩
     left_inv:=fun⟨k,j⟩=>by
       dsimp only
       have hk:j.val+(k - j.val)=k:=by omega
       exact Sigma.ext hk ((Fin.heq_ext_iff (congrArg (·+1) hk)).mpr rfl)
     right_inv:=fun⟨a,b⟩=>by
       refine Prod.ext rfl (by dsimp;omega) }
 have hlhs:(∑' k:ℕ,((k+1:ℕ):E0)*ofReal (∑ y:{y:V // y≠v₀},(N.qs v₀^k) x y)) =
     ∑' p:ℕ × ℕ,ofReal (∑ y:{y:V // y≠v₀},(N.qs v₀^(p.1+p.2)) x y):=by
   rw[←d.tsum_eq,tsum_sigma'];congr 1;funext k;rw[tsum_fintype]
   have q9:∀ j:Fin (k+1),(d ⟨k,j⟩).1+(d ⟨k,j⟩).2=k:=fun j=>by
     dsimp[d];omega
   simp_rw[q9,sum_const,card_univ,card_fin,nsmul_eq_mul]
 rw[hlhs,tsum_prod']
 have ue:∀ i:ℕ,(∑' j:ℕ,ofReal (∑ y,(N.qs v₀^(i+j)) x y)) =
     ∑ z:{z:V // z≠v₀},ofReal ((N.qs v₀^i) x z)*ofReal (N.zt z.1 v₀):=by
   intro i
   have vD:∀ j:ℕ,ofReal (∑ y,(N.qs v₀^(i+j)) x y)=∑ z:{z:V // z≠v₀},ofReal ((N.qs v₀^i) x z) *
         ofReal (∑ y,(N.qs v₀^j) z y):=fun j=>by
     have h1:(∑ y,(N.qs v₀^(i+j)) x y) =
         ∑ z,(N.qs v₀^i) x z*∑ y,(N.qs v₀^j) z y:=by
       simp_rw[pow_add,mul_apply];rw[sum_comm];simp_rw[mul_sum]
     rw[h1,ofReal_sum_of_nonneg fun z _=>mul_nonneg (N.za v₀ i x z)
       (sum_nonneg fun y _=>N.za v₀ j z y)]
     exact sum_congr rfl fun z _=>ofReal_mul (N.za v₀ i x z)
   simp_rw[vD];rw[Summable.tsum_finsetSum fun _ _=>summable];refine sum_congr rfl fun z _=>?_;rw[ENNReal.tsum_mul_left];congr 1
   rw[N.wI v₀ z,ofReal_tsum_of_nonneg
     (fun j=>sum_nonneg fun y _=>N.za v₀ j z y)
     (summable_sum fun y _=>N.zk v₀ z y)]
 simp_rw[ue];rw[Summable.tsum_finsetSum fun _ _=>summable]
 have q475:∀ z:{z:V // z≠v₀},(∑' i:ℕ,ofReal ((N.qs v₀^i) x z)*ofReal (N.zt z.1 v₀)) =
     ofReal ((N.qD v₀ x z*N.qg z.1)*N.zt z.1 v₀):=fun z=>by
   rw[ENNReal.tsum_mul_right,←ofReal_tsum_of_nonneg (fun i=>N.za v₀ i x z) (N.zk v₀ x z),N.zV v₀ x z,ofReal_mul (mul_nonneg (N.ju v₀ x z) (N.qI z.1).le)]
 simp_rw[q475]
 rw[←ofReal_sum_of_nonneg fun z _=>mul_nonneg (mul_nonneg (N.ju v₀ x z) (N.qI z.1).le) (by linarith [N.yj v₀ z])]
lemma jp (N:EN V) (v₀:V):(∑' e:List {x:V // x≠v₀},N.qq v₀ e*((e.length+1:ℕ):E0))=ofReal (N.qm/N.qg v₀)∧(∑' e:List {x:V // x≠v₀},N.qq v₀ e*(((e.length+1:ℕ):E0)^2)) ≤
     ofReal (3*(N.qm)^2*N.qV v₀/N.qg v₀):=by
 have q271:∀ k:ℕ,∑ f:Fin (k+1)→{x:V // x≠v₀},N.qq v₀ (ofFn f) =
       ofReal (N.qM v₀ k - N.qM v₀ (k+1)):=by
   intro k
   let e:(Fin (k+1)→{x:V // x≠v₀}) ≃ {x:V // x≠v₀} × (Fin k→{x:V // x≠v₀}):=
     { toFun:=fun f=>(f 0,fun i=>f i.succ)
       invFun:=fun p=>cons p.1 p.2
       left_inv:=fun f=>by funext i;refine Fin.cases ?_ ?_ i <;> simp
       right_inv:=fun⟨a,g⟩=>by simp }
   rw[←sum_comp e.symm,sum_prod_type]
   have vD:∀(x:{x:V // x≠v₀}) (g:Fin k→{x:V // x≠v₀}),N.qq v₀ (ofFn (e.symm (x,g))) =
         N.qx v₀ x.1*N.zc v₀ x (ofFn g):=fun x g=>by
     simp[e,ofFn_succ,qq]
   simp_rw[vD,←mul_sum,N.jj v₀ k,qx]
   have q15:∀ x:{x:V // x≠v₀},
       0≤(∑ y,(N.qs v₀^k) x y) - (∑ y,(N.qs v₀^(k+1)) x y):=fun x =>
     sub_nonneg.mpr (N.zz v₀ x (Nat.le_succ k))
   simp_rw[←ofReal_mul (N.qK v₀ _)];rw[←ofReal_sum_of_nonneg fun x _=>mul_nonneg (N.qK v₀ x.1) (q15 x)];congr 1;simp_rw[mul_sub,sum_sub_distrib];rfl
 have q119:∀ φ:ℕ→E0,(∑' e:List {x:V // x≠v₀},N.qq v₀ e*φ (e.length+1)) =
     ∑' k:ℕ,φ (k+2)*ofReal (N.qM v₀ k - N.qM v₀ (k+1)):=by
   intro φ;rw[←(zf _).symm.tsum_eq,tsum_sigma'];rw[yg]
   have h0:(∑' f:Fin 0→{x:V // x≠v₀},
       N.qq v₀ (ofFn f)*φ ((ofFn f).length+1))=0:=by
     rw[tsum_fintype]
     exact sum_eq_zero fun f _=>by simp[qq]
   simp only[zf,coe_fn_symm_mk];rw[h0,zero_add];congr 1;funext k;rw[tsum_fintype];simp_rw[length_ofFn,←sum_mul,q271 k,mul_comm]
 have q121:∀(c:E0) (Δ:ℕ→E0),(∑' k:ℕ,(c+∑ j∈range (k+1),Δ j)*ofReal (N.qM v₀ k - N.qM v₀ (k+1))) =
     c+∑' j:ℕ,Δ j*ofReal (N.qM v₀ j):=by
   intro c Δ
   have ui:∀ j:ℕ,(∑' k:ℕ,ofReal (N.qM v₀ (j+k) - N.qM v₀ (j+k+1))) =
       ofReal (N.qM v₀ j):=by
     intro j;rw[tsum_eq_iSup_nat]
     have q288:∀ n:ℕ,(∑ k∈range n,ofReal (N.qM v₀ (j+k) - N.qM v₀ (j+k+1))) =
         ofReal (N.qM v₀ j - N.qM v₀ (j+n)):=by
       intro n;rw[←ofReal_sum_of_nonneg fun k _=>sub_nonneg.mpr (N.jY v₀ (Nat.le_succ _))];congr 1
       induction n with
       | zero=>simp
       | succ n ih =>
         rw[sum_range_succ,ih]
         have heq:j+(n+1)=j+n+1:=by omega
         rw[heq];ring
     simp_rw[q288];apply le_antisymm
     · exact iSup_le fun n=>ofReal_le_ofReal (by linarith [N.kY v₀ (j+n)])
     · have h0:Tendsto (fun n:ℕ=>N.qM v₀ (j+n)) atTop (nhds 0):=by
         have hs:Summable (N.qM v₀):=summable_sum fun x _=>(summable_sum fun y _=>N.zk v₀ x y).mul_left _
         have hadd:Tendsto (fun n:ℕ=>j+n) atTop atTop:=by
           simpa[add_comm] using Filter.tendsto_add_atTop_nat j
         exact hs.tendsto_atTop_zero.comp hadd
       have uS:Tendsto (fun n:ℕ=>ofReal (N.qM v₀ j - N.qM v₀ (j+n)))
           atTop (nhds (ofReal (N.qM v₀ j - 0))):=
         continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub h0)
       rw[sub_zero] at uS;exact le_of_tendsto_of_tendsto' uS tendsto_const_nhds fun n=>le_iSup (fun n=>ofReal (N.qM v₀ j - N.qM v₀ (j+n))) n
   simp_rw[add_mul,ENNReal.tsum_add,ENNReal.tsum_mul_left]
   have h0:∑' k:ℕ,ofReal (N.qM v₀ k - N.qM v₀ (k+1))=1:=by
     simpa[N.vk] using ui 0
   rw[h0,mul_one];congr 1
   have q313:(∑' k:ℕ,(∑ j∈range (k+1),Δ j)*ofReal (N.qM v₀ k - N.qM v₀ (k+1)))=∑' k:ℕ,∑' j:ℕ,if j≤ k then
         Δ j*ofReal (N.qM v₀ k - N.qM v₀ (k+1)) else 0:=by
     congr 1;funext k;rw[sum_mul,tsum_eq_sum (s:=range (k+1))]
     · refine sum_congr rfl fun j hj=>?_;rw[if_pos (Nat.lt_succ_iff.mp (mem_range.mp hj))]
     · intro j hj;rw[if_neg (by simp only[mem_range] at hj;omega)]
   rw[q313,ENNReal.tsum_comm];congr 1;funext j
   have q26:(∑' k:ℕ,if j≤ k then
         Δ j*ofReal (N.qM v₀ k - N.qM v₀ (k+1)) else 0) =
       ∑' d:ℕ,Δ j*ofReal (N.qM v₀ (j+d) - N.qM v₀ (j+d+1)):=by
     rw[←(add_right_injective j).tsum_eq (f:=fun k=>if j≤ k then
       Δ j*ofReal (N.qM v₀ k - N.qM v₀ (k+1)) else 0)]
     · congr 1;funext d;simp
     · intro k hk
       by_contra q19
       apply hk;dsimp only;rw[if_neg];intro hjk
       exact q19 ⟨k - j,by dsimp;omega⟩
   rw[q26,ENNReal.tsum_mul_left,ui j]
 have h1:(∑' e:List {x:V // x≠v₀},N.qq v₀ e*((e.length+1:ℕ):E0)) =
     ofReal (N.qm/N.qg v₀):=by
   rw[q119 (fun m=>(m:E0))]
   have vH:∀ k:ℕ,((k+2:ℕ):E0)=(1:E0)+∑ _j∈range (k+1),(1:E0):=by
     intro k;simp[sum_const];ring
   simp_rw[vH];rw[q121 1 (fun _=>1)];simp_rw[one_mul,N.jv v₀]
   rw[←ofReal_one,←ofReal_add zero_le_one (by
     have h1:N.qg v₀≤N.qm:=single_le_sum (fun x _=>(N.qI x).le) (mem_univ v₀);have h2:1≤N.qm/N.qg v₀:=(one_le_div (N.qI v₀)).mpr h1
     linarith)]
   congr 1;ring
 have h2:(∑' e:List {x:V // x≠v₀},N.qq v₀ e*(((e.length+1:ℕ):E0)^2)) ≤
     ofReal (3*(N.qm)^2*N.qV v₀/N.qg v₀):=by
   rw[q119 (fun m=>((m:E0)^2))]
   have vH:∀ k:ℕ,((k+2:ℕ):E0)^2 =
       (1:E0)+∑ j∈range (k+1),((1:E0)+2*((j+1:ℕ):E0)):=by
     intro k
     induction k with
     | zero=>simp;norm_num
     | succ k ih =>
       rw[sum_range_succ,←add_assoc,←ih];push_cast;ring
   simp_rw[vH];rw[q121 1 (fun j=>1+2*((j+1:ℕ):E0))];simp_rw[add_mul,one_mul,mul_assoc,ENNReal.tsum_add,ENNReal.tsum_mul_left,←add_assoc]
   have q476:(1:E0)+∑' j:ℕ,ofReal (N.qM v₀ j) =
       ofReal (N.qm/N.qg v₀):=by
     rw[N.jv v₀,←ofReal_one,←ofReal_add zero_le_one (by
       have h1:N.qg v₀≤N.qm:=single_le_sum (fun x _=>(N.qI x).le) (mem_univ v₀);have h2:1≤N.qm/N.qg v₀:=(one_le_div (N.qI v₀)).mpr h1
       linarith)]
     congr 1;ring
   rw[q476]
   have q699:(∑' j:ℕ,((j+1:ℕ):E0)*ofReal (N.qM v₀ j)) ≤
       ofReal ((N.qm*N.qV v₀)*(N.qm/N.qg v₀)):=by
     have q488:∀ j:ℕ,((j+1:ℕ):E0)*ofReal (N.qM v₀ j)=∑ x:{x:V // x≠v₀},N.qx v₀ x.1 *
           (((j+1:ℕ):E0)*ofReal (∑ y,(N.qs v₀^j) x y)):=by
       intro j;unfold qM
       rw[ofReal_sum_of_nonneg fun x _=>mul_nonneg (N.qK v₀ x.1)
         (sum_nonneg fun y _=>N.za v₀ j x y),mul_sum]
       refine sum_congr rfl fun x _=>?_;rw[ofReal_mul (N.qK v₀ x.1),qx];ring
     simp_rw[q488];rw[Summable.tsum_finsetSum fun _ _=>summable];simp_rw[ENNReal.tsum_mul_left,N.kC v₀,qx]
     have q364:∀ z:{z:V // z≠v₀},N.zt z.1 v₀≤N.qm*N.qV v₀:=by
       intro z;have hc:=N.kq v₀ z.1 z.2;have h2':=N.yj z.1 ⟨v₀,z.2.symm⟩;have uR:=N.zR v₀ z;nlinarith [N.zx]
     have q314:∀ x:{x:V // x≠v₀},ofReal (N.qA v₀ x.1)*ofReal (∑ z,(N.qD v₀ x z*N.qg z.1)*N.zt z.1 v₀) ≤
         ofReal ((N.qm*N.qV v₀)*(N.qA v₀ x.1*N.zt x.1 v₀)):=by
       intro x;rw[←ofReal_mul (N.qK v₀ x.1)];refine ofReal_le_ofReal ?_
       have q629:(∑ z:{z:V // z≠v₀},(N.qD v₀ x z*N.qg z.1)*N.zt z.1 v₀) ≤
           (N.qm*N.qV v₀)*N.zt x.1 v₀:=by
         simp only[zt,dif_neg x.2,mul_sum];refine sum_le_sum fun z _=>?_;rw[mul_comm (N.qm*N.qV v₀)]
         exact mul_le_mul_of_nonneg_left (q364 z)
           (mul_nonneg (N.ju v₀ x z) (N.qI z.1).le)
       nlinarith [N.qK v₀ x.1]
     calc ∑ x:{x:V // x≠v₀},ofReal (N.qA v₀ x.1) *
           ofReal (∑ z,(N.qD v₀ x z*N.qg z.1)*N.zt z.1 v₀)
         ≤ ∑ x:{x:V // x≠v₀},
           ofReal ((N.qm*N.qV v₀)*(N.qA v₀ x.1*N.zt x.1 v₀)):=
           sum_le_sum fun x _=>q314 x
       _=ofReal ((N.qm*N.qV v₀) *
           ∑ x:{x:V // x≠v₀},N.qA v₀ x.1*N.zt x.1 v₀):=by
           rw[←ofReal_sum_of_nonneg fun x _=>mul_nonneg
             (mul_nonneg N.zx.le (N.yx v₀).le)
             (mul_nonneg (N.qK v₀ x.1) (by linarith [N.yj v₀ x])),
             mul_sum]
       _≤ ofReal ((N.qm*N.qV v₀)*(N.qm/N.qg v₀)):=by
           refine ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
             (mul_nonneg N.zx.le (N.yx v₀).le))
           have q559:∑ x:{x:V // x≠v₀},N.qA v₀ x.1*N.zt x.1 v₀ =
               N.qm/N.qg v₀ - 1:=by
             have h1':∑ x:{x:V // x≠v₀},N.qA v₀ x.1*N.zt x.1 v₀=(N.qg v₀)⁻¹*∑ y:{y:V // y≠v₀},
                   (∑ x:{x:V // x≠v₀},N.qa v₀ x.1*N.qD v₀ x y)*N.qg y.1:=by
               simp_rw[sum_mul];rw[sum_comm,mul_sum];refine sum_congr rfl fun x _=>?_;simp only[zt,dif_neg x.2,qA,mul_sum]
               exact sum_congr rfl fun y _=>by ring
             rw[h1'];simp_rw[N.yf v₀,one_mul];rw[zM v₀ N.qg];have q81:(∑ u:V,N.qg u)=N.qm:=rfl;rw[q81];have vI:=(N.qI v₀).ne';field_simp[vI]
           linarith
   have hCR2:=N.kM v₀;have q337:0<N.qm/N.qg v₀:=div_pos N.zx (N.qI v₀)
   calc ofReal (N.qm/N.qg v₀) +
         2*∑' j:ℕ,((j+1:ℕ):E0)*ofReal (N.qM v₀ j)
       ≤ ofReal (N.qm/N.qg v₀) +
         2*ofReal ((N.qm*N.qV v₀)*(N.qm/N.qg v₀)):=by
         gcongr
     _=ofReal (N.qm/N.qg v₀ +
         2*((N.qm*N.qV v₀)*(N.qm/N.qg v₀))):=by
         have h2eq:(2:E0)=ofReal 2:=by norm_num
         have hC0:=N.zx.le;have hR0:=(N.yx v₀).le
         rw[h2eq,←ofReal_mul (by norm_num),←ofReal_add q337.le (by positivity)]
     _≤ ofReal (3*(N.qm^2*N.qV v₀)/N.qg v₀):=by
         refine ofReal_le_ofReal ?_
         have hle1:N.qm/N.qg v₀≤(N.qm*N.qV v₀)*(N.qm/N.qg v₀):=by
           nlinarith
         have hrhs:3*((N.qm*N.qV v₀)*(N.qm/N.qg v₀)) =
             3*(N.qm^2*N.qV v₀)/N.qg v₀:=by ring
         linarith
 have h2':(∑' e:List {x:V // x≠v₀},N.qq v₀ e*(((e.length+1:ℕ):E0)^2)) ≤
     ofReal (3*(N.qm)^2*N.qV v₀/N.qg v₀):=h2
 exact⟨h1,h2'⟩
noncomputable def qR (r:ℝ) (k:ℕ):E0:=ofReal (exp (-r)*r^k/(k.factorial:ℝ))
lemma kD (r:ℝ) :
  HasSum (fun k:ℕ=>exp (-r)*r^k/(k.factorial:ℝ)) 1:=by
 have pJ:HasSum (fun k:ℕ=>r^k/(k.factorial:ℝ)) (exp r):=Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp r;have vJ:=pJ.mul_left (exp (-r))
 have h1:exp (-r)*exp r=1:=by rw[←exp_add,neg_add_cancel,exp_zero]
 rw[h1] at vJ
 exact vJ.congr_fun fun k=>by ring
lemma yX {r:ℝ} (hr:0≤ r):∑' k:ℕ,qR r k=1:=by
 unfold qR
 rw[←ofReal_tsum_of_nonneg
  (fun k=>div_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg hr k)) (cast_nonneg _))
  (kD r).summable,(kD r).tsum_eq,ofReal_one]
lemma wl {r:ℝ} (hr:0≤ r) :
  ∑' k:ℕ,qR r k*(k:E0)=ofReal r:=by
 rw[yg];simp only[Nat.cast_zero,mul_zero,zero_add]
 have q26:∀ k:ℕ,qR r (k+1)*((k+1:ℕ):E0)=ofReal r*qR r k:=by
  intro k;unfold qR;rw[←ofReal_natCast,←ofReal_mul (div_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg hr _)) (cast_nonneg _)),←ofReal_mul hr];congr 1;rw[pow_succ,Nat.factorial_succ,Nat.cast_mul]
  have hk:((k+1:ℕ):ℝ)≠0:=by positivity
  field_simp[hk]
 simp_rw[q26,ENNReal.tsum_mul_left,yX hr,mul_one]
lemma wJ {r:ℝ} (hr:0≤ r) :
  ∑' k:ℕ,qR r k*((k*(k - 1):ℕ):E0)=ofReal (r^2):=by
 rw[yg,yg];simp only[zero_mul,Nat.cast_zero,mul_zero,zero_add,Nat.sub_self,mul_zero]
 have q26:∀ k:ℕ,qR r (k+2)*(((k+2)*(k+1):ℕ):E0) =
   ofReal (r^2)*qR r k:=by
  intro k;unfold qR;rw[←ofReal_natCast,←ofReal_mul (div_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg hr _)) (cast_nonneg _)),←ofReal_mul (sq_nonneg r)];congr 1
  have hfac:((k+2).factorial:ℝ)=((k+2:ℕ):ℝ)*((k+1:ℕ):ℝ)*(k.factorial:ℝ):=by
   rw[Nat.factorial_succ,Nat.factorial_succ];push_cast;ring
  have pl:r^(k+2)=r^2*r^k:=by ring
  rw[hfac,pl]
  have h1:((k+2:ℕ):ℝ)≠0:=by positivity
  have h2:((k+1:ℕ):ℝ)≠0:=by positivity
  push_cast;field_simp[h1,h2]
 have q391:∀ k:ℕ,qR r (k+1+1)*(((k+1+1)*(k+1+1 - 1):ℕ):E0) =
   ofReal (r^2)*qR r k:=fun k=>by
  have h1:k+1+1=k+2:=rfl;have h2:k+1+1 - 1=k+1:=add_sub_cancel (k+1) 1;rw[h2,h1];exact q26 k
 simp_rw[q391,ENNReal.tsum_mul_left,yX hr,mul_one]
lemma vn {r a:ℝ} (hr:0≤ r) (har:a< r) :
  (∑' k:ℕ,if(k:ℝ)< a then qR r k else 0)≤ ofReal (r/(r - a)^2):=by
 have q38:∑' k:ℕ,qR r k*ofReal (((k:ℝ) - r)^2)=ofReal r:=by
  have h1:=wl hr;have h2:=wJ hr
  have pv:∑' k:ℕ,qR r k*((k^2:ℕ):E0)=ofReal (r^2+r):=by
   have hnat:∀ k:ℕ,((k^2:ℕ):E0)=((k*(k - 1):ℕ):E0)+(k:E0):=by
    intro k
    cases k with
    | zero=>simp
    | succ m =>
     have vK:m+1 - 1=m:=add_sub_cancel m 1;rw[vK];norm_cast;ring
   simp_rw[hnat,mul_add,ENNReal.tsum_add,h2,h1,ofReal_add (sq_nonneg r) hr]
  have q289:(∑' k:ℕ,qR r k*ofReal (((k:ℝ) - r)^2)) +
    ofReal (2*r^2)=ofReal r+ofReal (2*r^2):=by
   have h2r:0≤2*r:=by linarith
   have h2rk:ofReal (2*r^2) =
     ∑' k:ℕ,qR r k*ofReal (2*r*(k:ℝ)):=by
    have vH:∀ k:ℕ,qR r k*ofReal (2*r*(k:ℝ)) =
      ofReal (2*r)*(qR r k*(k:E0)):=fun k=>by
     rw[ofReal_mul h2r,ofReal_natCast];ring
    simp_rw[vH,ENNReal.tsum_mul_left,h1,←ofReal_mul h2r];congr 1;ring
   conv_lhs=>rw[h2rk]
   rw[←ENNReal.tsum_add]
   have uX:∀ k:ℕ,qR r k*ofReal (((k:ℝ) - r)^2)+qR r k*ofReal (2*r*(k:ℝ)) =
     qR r k*((k^2:ℕ):E0)+qR r k*ofReal (r^2):=by
    intro k;rw[←mul_add,←mul_add,←ofReal_add (sq_nonneg _) (mul_nonneg h2r (cast_nonneg k)),←ofReal_natCast,←ofReal_add (cast_nonneg _) (sq_nonneg r)];congr 2;push_cast;ring
   simp_rw[uX,ENNReal.tsum_add,pv,ENNReal.tsum_mul_right,yX hr,one_mul]
   rw[←ofReal_add (by positivity) (sq_nonneg r),←ofReal_add hr (by positivity)]
   congr 1;ring
  exact (ENNReal.add_right_inj ofReal_ne_top).mp
   (by rw[add_comm,add_comm (ofReal (2*r^2))];exact q289)
 have vI:0<(r - a)^2:=sq_pos_of_pos (by linarith)
 have q377:(∑' k:ℕ,if(k:ℝ)< a then qR r k else 0)*ofReal ((r - a)^2) ≤
   ofReal r:=by
  rw[←ENNReal.tsum_mul_right,←q38];refine tsum_le_tsum fun k=>?_
  split_ifs with hk
  ·have q143:(r - a)^2≤((k:ℝ) - r)^2:=by
    have h1:r - a≤ r - (k:ℝ):=by linarith
    have h2:=pow_le_pow_left₀ (by linarith) h1 2
    linarith
   exact mul_le_mul_of_nonneg_left (ofReal_le_ofReal q143) bot_le
  ·simp
 rw[ofReal_div_of_pos vI,ENNReal.le_div_iff_mul_le (Or.inl (ofReal_pos.mpr vI).ne')
  (Or.inl ofReal_ne_top)]
 exact q377
noncomputable def qk (N:EN V) (v₀:V) (t:ℝ)
  (es:List (List {x:V // x≠v₀})):E0:=
 qR (N.qg v₀*t) es.length*(es.map (N.qq v₀)).prod
def qE {α:Type*} (es:List (List α)):ℕ:=(es.map (fun e=>e.length+1)).sum
def qj {α:Type*} [BEq α] (es:List (List α)) (x:α):ℕ:=(es.map (fun e=>e.count x)).sum
lemma zK {α:Type*} (g:α→E0) :
   ∀ k:ℕ,(∑' f:Fin k→α,∏ i:Fin k,g (f i))=(∑' a:α,g a)^k:=by
 intro k
 induction k with
 | zero =>
   rw[pow_zero,tsum_fintype,sum_eq_single elim0]
   · simp
   · intro f _ hf;exact absurd (Subsingleton.elim f elim0) hf
   · intro h;exact absurd (mem_univ _) h
 | succ k ih =>
   let e:(Fin (k+1)→α) ≃ α × (Fin k→α):=
     { toFun:=fun f=>(f 0,fun i=>f i.succ)
       invFun:=fun p=>cons p.1 p.2
       left_inv:=fun f=>by funext i;refine Fin.cases ?_ ?_ i <;> simp
       right_inv:=fun⟨a,h⟩=>by simp }
   rw[←e.symm.tsum_eq,tsum_prod',pow_succ']
   have vJ:∀(a:α) (h:Fin k→α),
       (∏ i:Fin (k+1),g (e.symm (a,h) i))=g a*∏ i:Fin k,g (h i):=fun a h=>by
     simp[e,Fin.prod_univ_succ]
   simp_rw[vJ,ENNReal.tsum_mul_left,ih,ENNReal.tsum_mul_right]
lemma kE (N:EN V) (v₀:V) {t:ℝ} (ht:0≤ t) (φ:List {x:V // x≠v₀}→E0) {S:ℝ} (hS0:0≤S) (hS:∑' e:List {x:V // x≠v₀},N.qq v₀ e*φ e=ofReal S):(∑' es:List (List {x:V // x≠v₀}),N.qk v₀ t es*(es.map φ).prod) =
   ofReal (exp (N.qg v₀*t*(S - 1))):=by
 rw[←(zf _).symm.tsum_eq,tsum_sigma']
 have ub:∀(k:ℕ) (f:Fin k→List {x:V // x≠v₀}),N.qk v₀ t (ofFn f)*((ofFn f).map φ).prod =
    qR (N.qg v₀*t) k*∏ i:Fin k,(N.qq v₀ (f i)*φ (f i)):=fun k f=>by
  unfold qk;rw[length_ofFn,map_ofFn,map_ofFn,prod_ofFn,prod_ofFn,mul_assoc,←prod_mul_distrib];rfl
 simp_rw[zf,coe_fn_symm_mk,ub,ENNReal.tsum_mul_left,zK (fun e=>N.qq v₀ e*φ e),hS];have hr:0≤N.qg v₀*t:=mul_nonneg (N.qI v₀).le ht
 have pl:∀ k:ℕ,qR (N.qg v₀*t) k*(ofReal S)^k =
   ofReal (exp (-(N.qg v₀*t))*((N.qg v₀*t*S)^k/(k.factorial:ℝ))):=fun k=>by
  unfold qR;rw[←ofReal_pow hS0,←ofReal_mul (div_nonneg (mul_nonneg (exp_pos _).le (pow_nonneg hr k)) (cast_nonneg _))];congr 1;rw[mul_pow];ring
 simp_rw[pl]
 have pJ:HasSum (fun k:ℕ=>exp (-(N.qg v₀*t))*((N.qg v₀*t*S)^k/(k.factorial:ℝ)))
   (exp (N.qg v₀*t*(S - 1))):=by
  have h1:=(Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (N.qg v₀*t*S)).mul_left
   (exp (-(N.qg v₀*t)))
  have heq:exp (-(N.qg v₀*t))*exp (N.qg v₀*t*S) =
    exp (N.qg v₀*t*(S - 1)):=by
   rw[←exp_add];congr 1;ring
  rwa [heq] at h1
 rw[←ofReal_tsum_of_nonneg
  (fun k=>mul_nonneg (exp_pos _).le (div_nonneg (pow_nonneg (mul_nonneg hr hS0) k) (cast_nonneg _)))
  pJ.summable,pJ.tsum_eq]
lemma yd (N:EN V) (v₀:V) {t:ℝ} (ht:0≤ t) :
  ∑' es:List (List {x:V // x≠v₀}),N.qk v₀ t es=1:=by
 have h:=N.kE v₀ ht (fun _=>1) zero_le_one (by
  simpa[ofReal_one] using N.zO v₀)
 have hone:∀ es:List (List {x:V // x≠v₀}),(es.map (fun _=>(1:E0))).prod=1:=by
  intro es;induction es with
  | nil=>rfl
  | cons _ _ _=>simp
 simp_rw[hone,mul_one] at h;rw[h];norm_num
lemma ky (N:EN V) (v₀:V) {t:ℝ} (ht:0≤ t) (lam:{x:V // x≠v₀}→ℝ) (vM:∀ x,0≤ lam x):(∑' es:List (List {x:V // x≠v₀}),N.qk v₀ t es*(es.map (N.zJ v₀ lam)).prod)=ofReal (exp (-(t*(N.qg v₀ - dotProduct (fun x:{x:V // x≠v₀}=>N.qa v₀ x.1)
    ((N.qB v₀+diagonal lam)⁻¹.mulVec (fun x:{x:V // x≠v₀}=>N.qa x.1 v₀)))))):=by
 have hS:=N.kx v₀ lam vM
 have q532:0≤(N.qg v₀)⁻¹*dotProduct (fun x:{x:V // x≠v₀}=>N.qa v₀ x.1)
    ((N.qB v₀+diagonal lam)⁻¹.mulVec (fun x:{x:V // x≠v₀}=>N.qa x.1 v₀)):=by
  have hpd:=(N.zH v₀ lam vM).inv;let c:{x:V // x≠v₀}→ℝ:=fun x=>N.qa v₀ x.1
  have q548:(fun x:{x:V // x≠v₀}=>N.qa x.1 v₀)=c:=by
   funext x;exact N.qc x.1 v₀
  rw[q548];refine mul_nonneg (inv_nonneg.mpr (N.qI v₀).le) ?_
  by_cases hc:c=0
  ·simp[hc]
  ·exact ((posDef_iff_dotProduct_mulVec.mp hpd).2 hc).le
 rw[N.kE v₀ ht (N.zJ v₀ lam) q532 hS];congr 2;have up:=(N.qI v₀).ne';field_simp[up];ring
lemma kF {α:Type*} (p a:α→E0) (uV:∑' x,p x=1) (k:ℕ):(∑' f:Fin k→α,(∏ i:Fin k,p (f i))*∑ i:Fin k,a (f i)) =
     (k:E0)*∑' x,p x*a x:=by
 simp_rw[mul_sum];rw[Summable.tsum_finsetSum fun _ _=>summable]
 have ub:∀ i:Fin k,(∑' f:Fin k→α,(∏ j:Fin k,p (f j))*a (f i))=∑' x,p x*a x:=by
   intro i
   let e:(Fin k→α) ≃ α × ({j:Fin k // j≠i}→α):=
     { toFun:=fun f=>(f i,fun j=>f j.1)
       invFun:=fun q j=>if h:j=i then q.1 else q.2 ⟨j,h⟩
       left_inv:=fun f=>by
         funext j;dsimp only;split_ifs with h
         · subst h;rfl
         · rfl
       right_inv:=fun⟨x,g⟩=>Prod.ext (by simp) (funext fun j=>by simp[j.2]) }
   rw[←e.symm.tsum_eq,tsum_prod']
   have pp:∀(x:α) (g:{j:Fin k // j≠i}→α),(∏ j:Fin k,p (e.symm (x,g) j))*a (e.symm (x,g) i) =
         (p x*a x)*∏ j:{j:Fin k // j≠i},p (g j):=fun x g=>by
     rw[←mul_prod_erase Finset.univ (fun j=>p (e.symm (x,g) j)) (mem_univ i)]
     have hi:e.symm (x,g) i=x:=by simp[e]
     rw[hi]
     have vB:(∏ j∈Finset.univ.erase i,p (e.symm (x,g) j)) =
         ∏ j:{j:Fin k // j≠i},p (g j):=by
       symm
       refine Finset.prod_bij (fun j _=>j.1) ?_ ?_ ?_ ?_
       · intro j _;exact mem_erase.mpr ⟨j.2,mem_univ _⟩
       · intro a _ b _ pH;exact ext pH
       · intro j hj;exact⟨⟨j,(mem_erase.mp hj).1⟩,mem_univ _,rfl⟩
       · intro j _;simp[e,j.2]
     rw[vB];ring
   simp_rw[pp,ENNReal.tsum_mul_left]
   have h1:(∑' g:{j:Fin k // j≠i}→α,∏ j:{j:Fin k // j≠i},p (g j))=1:=by
     let eqv:=Fintype.equivFin {j:Fin k // j≠i};let eqF:({j:Fin k // j≠i}→α) ≃ (Fin (Fintype.card {j:Fin k // j≠i})→α):=Equiv.arrowCongr eqv (Equiv.refl α);rw[←eqF.symm.tsum_eq]
     have vH:∀ h:Fin (Fintype.card {j:Fin k // j≠i})→α,
         ∏ j:{j:Fin k // j≠i},p (eqF.symm h j)=∏ m,p (h m):=fun h=>by
       rw[←Equiv.prod_comp eqv];rfl
     simp_rw[vH,zK,uV,one_pow]
   simp[h1]
 simp_rw[ub,sum_const,card_univ,card_fin,nsmul_eq_mul]
lemma jA {α:Type*} (p a:α→E0) (uV:∑' x,p x=1) (k:ℕ):(∑' f:Fin k→α,(∏ i:Fin k,p (f i))*(∑ i:Fin k,a (f i))^2)=(k:E0)*(∑' x,p x*(a x)^2) +
     ((k*(k - 1):ℕ):E0)*(∑' x,p x*a x)^2:=by
 have pv:∀ f:Fin k→α,(∑ i:Fin k,a (f i))^2 =
     (∑ i:Fin k,(a (f i))^2)+∑ i:Fin k,∑ j∈Finset.univ.erase i,a (f i)*a (f j):=by
   intro f;rw[sq,sum_mul]
   have vE:∀ i:Fin k,a (f i)*∑ j:Fin k,a (f j) =
       (a (f i))^2+∑ j∈Finset.univ.erase i,a (f i)*a (f j):=fun i=>by
     rw[mul_sum,←add_sum_erase Finset.univ (fun j=>a (f i)*a (f j)) (mem_univ i),sq]
   simp_rw[vE,sum_add_distrib]
 simp_rw[pv,mul_add,ENNReal.tsum_add,kF p (fun x=>(a x)^2) uV k];congr 1;simp_rw[mul_sum];rw[Summable.tsum_finsetSum fun _ _=>summable]
 have hoff:∀(i j:Fin k),i≠j →
     (∑' f:Fin k→α,(∏ r:Fin k,p (f r))*(a (f i)*a (f j)))=(∑' x,p x*a x)^2:=by
   intro i j hij
   let S:={r:Fin k // r≠i∧r≠j}
   let e:(Fin k→α) ≃ (α × α) × (S→α):=
     { toFun:=fun f=>((f i,f j),fun r=>f r.1)
       invFun:=fun q r=>if h1:r=i then q.1.1 else if h2:r=j then q.1.2 else q.2 ⟨r,h1,h2⟩
       left_inv:=fun f=>by
         funext r;dsimp only;split_ifs with h1 h2
         · subst h1;rfl
         · subst h2;rfl
         · rfl
       right_inv:=fun⟨⟨x,y⟩,g⟩=>Prod.ext (Prod.ext (by simp) (by simp[hij.symm])) (funext fun r=>by simp[r.2.1,r.2.2]) }
   rw[←e.symm.tsum_eq,tsum_prod']
   have pp:∀(xy:α × α) (g:S→α),(∏ r:Fin k,p (e.symm (xy,g) r))*(a (e.symm (xy,g) i)*a (e.symm (xy,g) j)) =
         ((p xy.1*a xy.1)*(p xy.2*a xy.2))*∏ r:S,p (g r):=fun⟨x,y⟩ g=>by
     rw[←mul_prod_erase Finset.univ (fun r=>p (e.symm ((x,y),g) r)) (mem_univ i)];have q466:j∈Finset.univ.erase i:=mem_erase.mpr ⟨hij.symm,mem_univ _⟩;rw[←mul_prod_erase (Finset.univ.erase i) (fun r=>p (e.symm ((x,y),g) r)) q466]
     have q564:e.symm ((x,y),g) i=x:=by simp[e]
     have pT:e.symm ((x,y),g) j=y:=by simp[e,hij.symm]
     rw[q564,pT]
     have vB:(∏ r∈(Finset.univ.erase i).erase j,p (e.symm ((x,y),g) r)) =
         ∏ r:S,p (g r):=by
       symm
       refine Finset.prod_bij (fun r _=>r.1) ?_ ?_ ?_ ?_
       · intro r _;exact mem_erase.mpr ⟨r.2.2,mem_erase.mpr ⟨r.2.1,mem_univ _⟩⟩
       · intro a _ b _ pH;exact ext pH
       · intro r hr;have h1:=mem_erase.mp hr;have h2:=mem_erase.mp h1.2;exact⟨⟨r,h2.1,h1.1⟩,mem_univ _,rfl⟩
       · intro r _;simp[e,r.2.1,r.2.2]
     rw[vB];ring
   simp_rw[pp,ENNReal.tsum_mul_left]
   have h1:(∑' g:S→α,∏ r:S,p (g r))=1:=by
     let eqv:=Fintype.equivFin S;let eqF:(S→α) ≃ (Fin (Fintype.card S)→α):=Equiv.arrowCongr eqv (Equiv.refl α);rw[←eqF.symm.tsum_eq]
     have vH:∀ h:Fin (Fintype.card S)→α,∏ r:S,p (eqF.symm h r)=∏ m,p (h m):=fun h=>by
       rw[←Equiv.prod_comp eqv];rfl
     simp_rw[vH,zK,uV,one_pow]
   simp_rw[h1,mul_one,tsum_prod',ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,sq]
 have ue:∀ i:Fin k,(∑' f:Fin k→α,∑ j∈Finset.univ.erase i,(∏ r:Fin k,p (f r))*(a (f i)*a (f j))) =
     ((k - 1:ℕ):E0)*(∑' x,p x*a x)^2:=fun i=>by
   rw[Summable.tsum_finsetSum fun _ _=>summable]
   calc ∑ j∈Finset.univ.erase i,∑' f:Fin k→α,(∏ r:Fin k,p (f r))*(a (f i)*a (f j))
       = ∑ _j∈Finset.univ.erase i,(∑' x,p x*a x)^2:=sum_congr rfl fun j hj=>hoff i j (mem_erase.mp hj).1.symm
     _=((k - 1:ℕ):E0)*(∑' x,p x*a x)^2:=by
         simp[sum_const,Finset.card_erase_of_mem (mem_univ i),nsmul_eq_mul]
 simp_rw[ue,sum_const,card_univ,card_fin,nsmul_eq_mul,←mul_assoc,←Nat.cast_mul]
lemma wU (N:EN V) (v₀:V) {t:ℝ} (ht:0≤ t):(∑' es:List (List {x:V // x≠v₀}),N.qk v₀ t es*(qE es:E0))=ofReal (N.qm*t)∧(∑' es:List (List {x:V // x≠v₀}),N.qk v₀ t es*ofReal (((qE es:ℝ) - N.qm*t)^2)) ≤
     ofReal (3*(N.qm)^2*N.qV v₀*t):=by
 obtain⟨hE1,hE2⟩:=N.jp v₀;set r:=N.qg v₀*t;have hr:0≤ r:=mul_nonneg (N.qI v₀).le ht;have hC0:0≤N.qm:=N.zx.le;have hR0:0≤N.qV v₀:=(N.yx v₀).le
 have h1:(∑' es:List (List {x:V // x≠v₀}),N.qk v₀ t es*(qE es:E0)) =
     ofReal (N.qm*t):=by
   rw[←(zf _).symm.tsum_eq,tsum_sigma']
   have pu:∀ k:ℕ,(∑' f:Fin k→List {x:V // x≠v₀},N.qk v₀ t (ofFn f)*(qE (ofFn f):E0)) =
       (qR r k*(k:E0))*ofReal (N.qm/N.qg v₀):=fun k=>by
     have vH:∀ f:Fin k→List {x:V // x≠v₀},N.qk v₀ t (ofFn f)*(qE (ofFn f):E0)=qR r k*((∏ i:Fin k,N.qq v₀ (f i)) *
             ∑ i:Fin k,(((f i).length+1:ℕ):E0)):=fun f=>by
       unfold qk qE;rw[length_ofFn,map_ofFn,prod_ofFn,map_ofFn,List.sum_ofFn,Nat.cast_sum,mul_assoc];rfl
     simp_rw[vH,ENNReal.tsum_mul_left]
     rw[kF (p:=N.qq v₀) (a:=fun e=>((e.length+1:ℕ):E0))
       (N.zO v₀) k,hE1,mul_assoc]
   simp_rw[zf,coe_fn_symm_mk,pu,ENNReal.tsum_mul_right,wl hr,←ofReal_mul hr];congr 1;dsimp only[r];have up:=(N.qI v₀).ne';field_simp[up]
 have h2:(∑' es:List (List {x:V // x≠v₀}),N.qk v₀ t es*((qE es:E0)^2)) ≤
     ofReal (3*(N.qm)^2*N.qV v₀*t+(N.qm*t)^2):=by
   rw[←(zf _).symm.tsum_eq,tsum_sigma']
   have pu:∀ k:ℕ,(∑' f:Fin k→List {x:V // x≠v₀},N.qk v₀ t (ofFn f)*((qE (ofFn f):E0)^2))=(qR r k*(k:E0))*(∑' e,N.qq v₀ e*(((e.length+1:ℕ):E0)^2)) +
       (qR r k*((k*(k - 1):ℕ):E0))*(ofReal (N.qm/N.qg v₀))^2:=fun k=>by
     have vH:∀ f:Fin k→List {x:V // x≠v₀},N.qk v₀ t (ofFn f)*((qE (ofFn f):E0)^2)=qR r k*((∏ i:Fin k,N.qq v₀ (f i)) *
             (∑ i:Fin k,(((f i).length+1:ℕ):E0))^2):=fun f=>by
       unfold qk qE;rw[length_ofFn,map_ofFn,prod_ofFn,map_ofFn,List.sum_ofFn,Nat.cast_sum,mul_assoc];rfl
     simp_rw[vH,ENNReal.tsum_mul_left]
     rw[jA (p:=N.qq v₀) (a:=fun e=>((e.length+1:ℕ):E0))
       (N.zO v₀) k,hE1,mul_add,mul_assoc,mul_assoc]
   simp_rw[zf,coe_fn_symm_mk,pu,ENNReal.tsum_add,ENNReal.tsum_mul_right,wl hr,wJ hr]
   have pR:ofReal (r^2)*(ofReal (N.qm/N.qg v₀))^2 =
       ofReal ((N.qm*t)^2):=by
     rw[←ofReal_pow (div_nonneg N.zx.le (N.qI v₀).le),←ofReal_mul (sq_nonneg r)];congr 1;dsimp only[r];have up:=(N.qI v₀).ne';field_simp[up]
   rw[pR];have hdeg0:0≤N.qg v₀:=(N.qI v₀).le
   calc ofReal r*(∑' e,N.qq v₀ e*(((e.length+1:ℕ):E0)^2)) +
         ofReal ((N.qm*t)^2)
       ≤ ofReal r*ofReal (3*(N.qm)^2*N.qV v₀/N.qg v₀) +
         ofReal ((N.qm*t)^2):=by gcongr
     _=ofReal (3*(N.qm)^2*N.qV v₀*t+(N.qm*t)^2):=by
         rw[←ofReal_mul hr,←ofReal_add (by positivity) (sq_nonneg _)]
         congr 1;dsimp only[r];have up:=(N.qI v₀).ne';field_simp[up]
 refine⟨h1,?_⟩
 have q289:(∑' es,N.qk v₀ t es*ofReal (((qE es:ℝ) - N.qm*t)^2))+ofReal (2*(N.qm*t)^2)≤ ofReal (3*(N.qm)^2*N.qV v₀*t) +
     ofReal (2*(N.qm*t)^2):=by
   have h2ct:ofReal (2*(N.qm*t)^2) =
       ∑' es,N.qk v₀ t es*ofReal (2*(N.qm*t)*(qE es:ℝ)):=by
     have vH:∀ es:List (List {x:V // x≠v₀}),N.qk v₀ t es*ofReal (2*(N.qm*t)*(qE es:ℝ)) =
         ofReal (2*(N.qm*t))*(N.qk v₀ t es*(qE es:E0)):=fun es=>by
       rw[ofReal_mul (by positivity),ofReal_natCast];ring
     simp_rw[vH,ENNReal.tsum_mul_left,h1]
     rw[←ofReal_mul (by positivity)]
     congr 1;ring
   conv_lhs=>rw[h2ct]
   rw[←ENNReal.tsum_add]
   have uX:∀ es:List (List {x:V // x≠v₀}),N.qk v₀ t es*ofReal (((qE es:ℝ) - N.qm*t)^2)+N.qk v₀ t es*ofReal (2*(N.qm*t)*(qE es:ℝ))=N.qk v₀ t es*((qE es:E0)^2) +
         N.qk v₀ t es*ofReal ((N.qm*t)^2):=fun es=>by
     rw[←mul_add,←mul_add,←ofReal_add (sq_nonneg _) (by positivity),←ofReal_natCast,←ofReal_pow (cast_nonneg _),←ofReal_add (sq_nonneg _) (sq_nonneg _)]
     congr 2;ring
   simp_rw[uX,ENNReal.tsum_add,ENNReal.tsum_mul_right,N.yd v₀ ht,one_mul]
   calc (∑' es,N.qk v₀ t es*(qE es:E0)^2)+ofReal ((N.qm*t)^2)
       ≤ ofReal (3*(N.qm)^2*N.qV v₀*t+(N.qm*t)^2) +
         ofReal ((N.qm*t)^2):=add_le_add h2 le_rfl
     _=ofReal (3*(N.qm)^2*N.qV v₀*t) +
         ofReal (2*(N.qm*t)^2):=by
         rw[←ofReal_add (by positivity) (sq_nonneg _),←ofReal_add (by positivity) (by positivity)]
         congr 1;ring
 exact WithTop.le_of_add_le_add_right ofReal_ne_top q289
lemma jH (N:EN V) (v₀:V) {t:ℝ} (ht:0≤ t) {T:ℕ} (hT:0<T):(∑' es:List (List {x:V // x≠v₀}),if T< qE es then N.qk v₀ t es else 0) ≤
  ofReal (N.qm*t/(T:ℝ)):=by
 have q166:(0:ℝ)<(T:ℝ):=by exact_mod_cast hT
 have h1:=(N.wU v₀ ht).1
 have vJ:(∑' es,if T< qE es then N.qk v₀ t es else 0)*(T:E0) ≤
   ofReal (N.qm*t):=by
  rw[←ENNReal.tsum_mul_right,←h1];refine tsum_le_tsum fun es=>?_
  split_ifs with h
  ·exact mul_le_mul_of_nonneg_left (cast_le.mpr h.le) bot_le
  ·simp
 rw[ofReal_div_of_pos q166,ofReal_natCast,ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hT.ne')) (Or.inl (ENNReal.natCast_ne_top T))];exact vJ
lemma kZ (N:EN V) (v₀:V) {t:ℝ} (ht:0< t):(∑' es:List (List {x:V // x≠v₀}),if(qE es:ℝ)≤(1/2:ℝ)*(N.qm*t) then N.qk v₀ t es else 0) ≤
  ofReal (12*N.qV v₀/t):=by
 have q524:0<N.qm:=N.zx;have q38:=(N.wU v₀ ht.le).2
 have q182:0<((1/2:ℝ)*(N.qm*t))^2:=by positivity
 have vJ:(∑' es,if(qE es:ℝ)≤(1/2:ℝ)*(N.qm*t)
    then N.qk v₀ t es else 0)*ofReal (((1/2:ℝ)*(N.qm*t))^2) ≤
   ofReal (3*(N.qm)^2*N.qV v₀*t):=by
  rw[←ENNReal.tsum_mul_right];refine le_trans (tsum_le_tsum fun es=>?_) q38
  split_ifs with h
  ·have q143:((1/2:ℝ)*(N.qm*t))^2≤((qE es:ℝ) - N.qm*t)^2:=by
    have h1:(1/2:ℝ)*(N.qm*t)≤N.qm*t - (qE es:ℝ):=by linarith
    have h2:=pow_le_pow_left₀ (by positivity) h1 2
    linarith
   exact mul_le_mul_of_nonneg_left (ofReal_le_ofReal q143) bot_le
  ·simp
 have hdiv:(∑' es,if(qE es:ℝ)≤(1/2:ℝ)*(N.qm*t)
    then N.qk v₀ t es else 0) ≤
   ofReal ((3*(N.qm)^2*N.qV v₀*t)/((1/2:ℝ)*(N.qm*t))^2):=by
  rw[ofReal_div_of_pos q182,ENNReal.le_div_iff_mul_le (Or.inl (ofReal_pos.mpr q182).ne') (Or.inl ofReal_ne_top)];exact vJ
 have hrhs:(3*(N.qm)^2*N.qV v₀*t)/((1/2:ℝ)*(N.qm*t))^2 =
   12*N.qV v₀/t:=by
  have hC:=N.zx.ne';have ht':=ht.ne';field_simp[hC,ht'];ring
 rwa [hrhs] at hdiv
lemma vg (N:EN V) (v₀:V) {t a:ℝ} (ht:0≤ t) (ha:a<N.qg v₀*t):(∑' es:List (List {x:V // x≠v₀}),if(es.length:ℝ)< a then N.qk v₀ t es else 0) ≤
   ofReal ((N.qg v₀*t)/(N.qg v₀*t - a)^2):=by
 have heq:(∑' es:List (List {x:V // x≠v₀}),if(es.length:ℝ)< a then N.qk v₀ t es else 0) =
     ∑' k:ℕ,if(k:ℝ)< a then qR (N.qg v₀*t) k else 0:=by
   rw[←(zf _).symm.tsum_eq,tsum_sigma'];congr 1;funext k
   have ub:∀ f:Fin k→List {x:V // x≠v₀},(if(((zf (List {x:V // x≠v₀})).symm ⟨k,f⟩).length:ℝ)< a
        then N.qk v₀ t ((zf (List {x:V // x≠v₀})).symm ⟨k,f⟩) else 0) =
       (if(k:ℝ)< a then qR (N.qg v₀*t) k else 0)*∏ i:Fin k,N.qq v₀ (f i):=fun f=>by
     change (if((ofFn f).length:ℝ)< a then N.qk v₀ t (ofFn f) else 0)=_;unfold qk;rw[length_ofFn,map_ofFn,prod_ofFn];split_ifs <;> simp
   simp_rw[ub,ENNReal.tsum_mul_left,zK,N.zO v₀,one_pow,mul_one]
 rw[heq];exact vn (mul_nonneg (N.qI v₀).le ht) ha
def qw (v₀:V):List (List {x:V // x≠v₀})→List V
 | []=>[]
 | e :: es=>e.map Subtype.val++(v₀ :: qw v₀ es)
omit [Fintype V] [DecidableEq V] in
lemma wV (v₀:V):∀ es:List (List {x:V // x≠v₀}),(qw v₀ es).length=qE es
 | []=>rfl
 | e :: es=>by
  simp[qw,qE,wV v₀ es];omega
lemma jw {α:Type*}:∀(a:α) (l:List α) (d₁ d₂:α),(a :: l).getLastD d₁=(a :: l).getLastD d₂
 | _,[],_,_=>rfl
 | _,b :: l,d₁,d₂=>by
  simp only[getLastD_cons]
lemma yh {α:Type*}:∀(l₁ l₂:List α),l₂≠[]→∀ d:α,(l₁++l₂).getLastD d=l₂.getLastD d
 | [],_,_,_=>rfl
 | a :: l₁,l₂,h₂,d=>by
  have vA:l₁++l₂≠[]:=fun h=>h₂ (List.append_eq_nil_iff.mp h).2;simp only[cons_append,getLastD_cons];have ih:=yh l₁ l₂ h₂ a;rw[ih]
  cases l₂ with
  | nil=>exact absurd rfl h₂
  | cons c cs=>exact jw c cs a d
lemma wW (N:EN V) (v₀:V):∀ es:List (List {x:V // x≠v₀}),(∀ e∈es,e≠[])→N.qn v₀ (qw v₀ es)=(es.map (N.qq v₀)).prod
 | [],_=>by simp[qw,qn]
 | e :: es,vA=>by
  have he:e≠[]:=vA e (List.mem_cons_self ..);have hes:∀ e'∈es,e'≠[]:=fun e' h=>vA e' (List.mem_cons_of_mem _ h)
  have vE:qw v₀ (e :: es)=(e.map Subtype.val++[v₀])++qw v₀ es:=by
   simp[qw]
  rw[vE,N.zT,yh _ [v₀] (cons_ne_nil _ _)];simp only[getLastD_cons,List.getLastD_nil];rw[←N.zn v₀ e he,N.wW v₀ es hes];rfl
omit [Fintype V] in
lemma yH (v₀:V) (x:{x:V // x≠v₀}):∀ es:List (List {x:V // x≠v₀}),(v₀ :: qw v₀ es).count x.1=qj es x
 | []=>by simp[qw,qj,x.2.symm]
 | e :: es=>by
  have h1:(e.map Subtype.val).count x.1=e.count x:=by
   induction e with
   | nil=>simp
   | cons y ys ih =>
    simp only[map_cons,count_cons,ih];congr 1
  have q24:=yH v₀ x es;simp only[qw,qj,map_cons,sum_cons,count_cons,count_append,h1,x.2.symm,beq_iff_eq,↓reduceIte,add_zero] at q24 ⊢
  exact congrArg (e.count x+·) q24
omit [Fintype V] in
lemma kl (v₀:V):∀ es:List (List {x:V // x≠v₀}),(v₀ :: qw v₀ es).count v₀=es.length+1
 | []=>by simp[qw]
 | e :: es=>by
  have h0:(e.map Subtype.val).count v₀=0:=by
   rw[List.count_eq_zero];simp only[mem_map,not_exists,not_and];intro y _ hy;exact y.2 hy
  have q24:=kl v₀ es;simp only[qw,count_cons,count_append,h0,beq_self_eq_true,↓reduceIte,zero_add,length_cons] at q24 ⊢;omega
omit [Fintype V] in
lemma yy (v₀:V) (e:List {x:V // x≠v₀}) (rest:List V) :
  (e.map Subtype.val++(v₀ :: rest)).takeWhile (fun z=>decide (z≠v₀))=e.map Subtype.val:=by
 induction e with
 | nil=>simp
 | cons x xs ih =>
  have hx:decide (x.1≠v₀)=true:=decide_eq_true x.2;simp only[map_cons,cons_append,List.takeWhile_cons,hx,↓reduceIte,ih]
omit [Fintype V] in
lemma jI (v₀:V):∀ {k:ℕ} {f₁ f₂:Fin k→List {x:V // x≠v₀}} {ys₁ ys₂:List V},qw v₀ (ofFn f₁)++ys₁=qw v₀ (ofFn f₂)++ys₂ →
   f₁=f₂∧ys₁=ys₂:=by
 intro k
 induction k with
 | zero =>
  intro f₁ f₂ ys₁ ys₂ h
  exact⟨Subsingleton.elim f₁ f₂,by simpa[qw] using h⟩
 | succ k ih =>
  intro f₁ f₂ ys₁ ys₂ h;simp only[ofFn_succ,qw,append_assoc,cons_append] at h;have htw:=congrArg (List.takeWhile (fun z:V=>decide (z≠v₀))) h;rw[yy,yy] at htw;have hf0:f₁ 0=f₂ 0:=List.map_injective_iff.mpr Subtype.val_injective htw;rw[hf0] at h;have vB:=List.cons.inj (List.append_cancel_left h);obtain⟨ui,hys⟩:=ih vB.2;refine⟨funext fun i=>Fin.cases hf0 (fun j=>congrFun ui j) i,hys⟩
lemma kz (N:EN V) (v₀:V):∀(k:ℕ) (xs:List V),(∑' f:Fin k→List {x:V // x≠v₀},if xs <+: qw v₀ (ofFn f) then ∏ i:Fin k,N.qq v₀ (f i) else 0) ≤
     N.qn v₀ xs:=by
 intro k
 induction k with
 | zero =>
   intro xs;rw[tsum_fintype,sum_eq_single elim0]
   · simp only[List.ofFn_zero,qw,List.prefix_nil,Finset.univ_eq_empty,Finset.prod_empty]
     split_ifs with h
     · subst h;simp[qn]
     · exact bot_le
   · intro f _ hf;exact absurd (Subsingleton.elim f elim0) hf
   · intro h;exact absurd (mem_univ _) h
 | succ k ih =>
   intro xs
   let eSplit:(Fin (k+1)→List {x:V // x≠v₀}) ≃
       List {x:V // x≠v₀} × (Fin k→List {x:V // x≠v₀}):=
     { toFun:=fun f=>(f 0,fun i=>f i.succ)
       invFun:=fun p=>cons p.1 p.2
       left_inv:=fun f=>by funext i;refine Fin.cases ?_ ?_ i <;> simp
       right_inv:=fun⟨a,g⟩=>by simp }
   by_cases hv0:v₀∈xs
   ·
     obtain⟨p,xs',hxs,hp_not⟩:∃(p xs':List V),xs=p++(v₀ :: xs')∧v₀ ∉ p:=by
       induction xs with
       | nil=>simp at hv0
       | cons z zs ihxs =>
         by_cases hz:z=v₀
         · exact⟨[],zs,by simp[hz],by simp⟩
         · have hv0':v₀∈zs:=(mem_cons.mp hv0).resolve_left (Ne.symm hz);obtain⟨p,xs',hzs,hp⟩:=ihxs hv0'
           exact⟨z :: p,xs',by simp[hzs],by simp[Ne.symm hz,hp]⟩
     let a₀:List {x:V // x≠v₀}:=p.pmap (fun z hz=>⟨z,hz⟩) (fun z hz hzv=>hp_not (hzv ▸ hz))
     have ha₀_map:a₀.map Subtype.val=p:=by
       dsimp only[a₀];rw[List.map_pmap];simp
     rw[←eSplit.symm.tsum_eq,tsum_prod']
     have q148:∀(a:List {x:V // x≠v₀}) (g:Fin k→List {x:V // x≠v₀}),(if xs <+: qw v₀ (ofFn (eSplit.symm (a,g)))
          then ∏ i:Fin (k+1),N.qq v₀ (eSplit.symm (a,g) i) else 0) ≤
         (if a=a₀ then N.qq v₀ a₀ else 0)*(if xs' <+: qw v₀ (ofFn g)
            then ∏ i:Fin k,N.qq v₀ (g i) else 0):=by
       intro a g
       by_cases vT:xs <+: qw v₀ (ofFn (eSplit.symm (a,g)))
       · rw[if_pos vT];simp only[eSplit,coe_fn_symm_mk,ofFn_succ,Fin.cons_zero,Fin.cons_succ,qw] at vT;obtain⟨t,ht⟩:=vT;rw[hxs,append_assoc,cons_append] at ht;have htw:=congrArg (List.takeWhile (fun z:V=>decide (z≠v₀))) ht;rw[←ha₀_map,yy,yy] at htw;have q231:a=a₀:=(List.map_injective_iff.mpr Subtype.val_injective htw).symm;rw[q231,←ha₀_map] at ht;have ui:xs'++t=qw v₀ (ofFn g):=(List.cons.inj (List.append_cancel_left ht)).2;have hpre':xs' <+: qw v₀ (ofFn g):=⟨t,ui⟩;rw[if_pos q231,if_pos hpre',Fin.prod_univ_succ];simp[eSplit,q231]
       · rw[if_neg vT];exact bot_le
     calc ∑' a,∑' g,(if xs <+: qw v₀ (ofFn (eSplit.symm (a,g)))
             then ∏ i:Fin (k+1),N.qq v₀ (eSplit.symm (a,g) i) else 0)
         ≤ ∑' a,∑' g,(if a=a₀ then N.qq v₀ a₀ else 0)*(if xs' <+: qw v₀ (ofFn g)
              then ∏ i:Fin k,N.qq v₀ (g i) else 0):=
           tsum_le_tsum fun a=>tsum_le_tsum fun g=>q148 a g
       _=N.qq v₀ a₀ *
           ∑' g,(if xs' <+: qw v₀ (ofFn g)
             then ∏ i:Fin k,N.qq v₀ (g i) else 0):=by
           simp_rw[ENNReal.tsum_mul_left];rw[ENNReal.tsum_mul_right,tsum_ite_eq]
       _≤N.qq v₀ a₀*N.qn v₀ xs':=by gcongr;exact ih xs'
       _≤N.qn v₀ xs:=by
           by_cases ha0:a₀=[]
           · simp[ha0,qq]
           · rw[N.zn v₀ a₀ ha0,ha₀_map,hxs]
             have vE:p++v₀ :: xs'=(p++[v₀])++xs':=by simp
             rw[vE]
             conv_rhs=>rw[N.zT]
             rw[yh _ [v₀] (cons_ne_nil _ _)];simp only[getLastD_cons,List.getLastD_nil];exact le_rfl
   ·
     cases xs with
     | nil =>
       simp only[qn]
       calc ∑' f:Fin (k+1)→List {x:V // x≠v₀},
             (if [] <+: qw v₀ (ofFn f)
              then ∏ i:Fin (k+1),N.qq v₀ (f i) else 0)
           ≤ ∑' f:Fin (k+1)→List {x:V // x≠v₀},∏ i:Fin (k+1),N.qq v₀ (f i):=tsum_le_tsum fun f=>by split_ifs <;> simp
         _=1:=by rw[zK,N.zO v₀,one_pow]
     | cons z zs =>
       let p₀:List {x:V // x≠v₀}:=(z :: zs).pmap (fun u hu=>⟨u,hu⟩) (fun u hu huv=>hv0 (huv ▸ hu))
       have hp₀_map:p₀.map Subtype.val=z :: zs:=by
         dsimp only[p₀];rw[List.map_pmap];simp
       have hp₀_ne:p₀≠[]:=by simp[p₀]
       rw[←eSplit.symm.tsum_eq,tsum_prod']
       have q148:∀(a:List {x:V // x≠v₀}) (g:Fin k→List {x:V // x≠v₀}),(if(z :: zs) <+: qw v₀ (ofFn (eSplit.symm (a,g)))
            then ∏ i:Fin (k+1),N.qq v₀ (eSplit.symm (a,g) i) else 0) ≤
           (if p₀ <+: a then N.qq v₀ a else 0)*∏ i:Fin k,N.qq v₀ (g i):=by
         intro a g
         by_cases vT:(z :: zs) <+: qw v₀ (ofFn (eSplit.symm (a,g)))
         · rw[if_pos vT];simp only[eSplit,coe_fn_symm_mk,ofFn_succ,Fin.cons_zero,Fin.cons_succ,qw] at vT;obtain⟨t,ht⟩:=vT
           have uR:(z :: zs).length≤(a.map Subtype.val).length:=by
             by_contra hgt
             push Not at hgt;have hidx:(a.map Subtype.val).length<(z :: zs).length:=hgt
             have q34:v₀∈z :: zs:=by
               have hget:(z :: zs)[(a.map Subtype.val).length]'hidx=v₀:=by
                 have h1:((z :: zs)++t)[(a.map Subtype.val).length]'(by
                     rw[length_append];omega) =
                     (z :: zs)[(a.map Subtype.val).length]'hidx:=getElem_append_left hidx
                 rw[←h1]
                 have h2:(a.map Subtype.val++(v₀ :: qw v₀ (ofFn g)))[(a.map Subtype.val).length]'(by
                     rw[length_append,length_cons];omega)=v₀:=by
                   rw[getElem_append_right le_rfl];simp
                 have h12:((z :: zs)++t)[(a.map Subtype.val).length]'(by rw[length_append];omega)=v₀:=by
                   simp only[ht];exact h2
                 exact h12
               rw[←hget];exact List.getElem_mem hidx
             exact hv0 q34
           have q291:(z :: zs) <+: a.map Subtype.val:=by
             refine⟨(a.map Subtype.val).drop (z :: zs).length,?_⟩
             refine List.ext_getElem (by rw[length_append,List.length_drop];omega) fun i hi1 hi2=>?_
             by_cases q16:i<(z :: zs).length
             · rw[getElem_append_left q16]
               have h1:((z :: zs)++t)[i]'(by rw[length_append];omega)=(z :: zs)[i]'q16:=getElem_append_left q16
               have h2:(a.map Subtype.val++(v₀ :: qw v₀ (ofFn g)))[i]'(by
                   rw[length_append];omega)=(a.map Subtype.val)[i]'hi2:=
                 getElem_append_left hi2
               have h12:((z :: zs)++t)[i]'(by rw[length_append];omega)=(a.map Subtype.val)[i]'hi2:=by
                 simp only[ht];exact h2
               exact h1.symm.trans h12
             · rw[getElem_append_right (Nat.le_of_not_lt q16),List.getElem_drop];congr 1;omega
           have hpre_p₀:p₀ <+: a:=by
             obtain⟨r,hr⟩:=q291;refine⟨a.drop p₀.length,?_⟩;apply List.map_injective_iff.mpr Subtype.val_injective;rw[map_append,hp₀_map,List.map_drop,←hr]
             have q577:p₀.length=(z :: zs).length:=by simp[p₀]
             rw[q577,List.drop_left]
           rw[if_pos hpre_p₀,Fin.prod_univ_succ];simp[eSplit]
         · rw[if_neg vT];exact bot_le
       calc ∑' a,∑' g,(if(z :: zs) <+: qw v₀ (ofFn (eSplit.symm (a,g)))
               then ∏ i:Fin (k+1),N.qq v₀ (eSplit.symm (a,g) i) else 0)
           ≤ ∑' a,∑' g,(if p₀ <+: a then N.qq v₀ a else 0) *
               ∏ i:Fin k,N.qq v₀ (g i):=
             tsum_le_tsum fun a=>tsum_le_tsum fun g=>q148 a g
         _=(∑' a,if p₀ <+: a then N.qq v₀ a else 0)*1:=by
             simp_rw[ENNReal.tsum_mul_left,zK,N.zO v₀,one_pow,mul_one]
         _=∑' tail:List {x:V // x≠v₀},N.qq v₀ (p₀++tail):=by
             rw[mul_one]
             symm
             have hinj:Injective (fun tail:List {x:V // x≠v₀}=>p₀++tail):=fun _ _ h=>List.append_cancel_left h;rw[←hinj.tsum_eq (f:=fun a=>if p₀ <+: a then N.qq v₀ a else 0)]
             · congr 1;funext tail;rw[if_pos ⟨tail,rfl⟩]
             · intro a ha
               by_contra q19
               apply ha;dsimp only;rw[if_neg];rintro⟨t,rfl⟩;exact q19 ⟨t,rfl⟩
         _=N.qn v₀ (z :: zs):=by
             let q85:{x:V // x≠v₀}:=p₀.getLast hp₀_ne
             have hfac:∀ tail:List {x:V // x≠v₀},N.qq v₀ (p₀++tail) =
                   N.qn v₀ (z :: zs)*N.zc v₀ q85 tail:=fun tail=>by
               have q378:p₀++tail≠[]:=fun h=>hp₀_ne (List.append_eq_nil_iff.mp h).1;rw[N.zn v₀ (p₀++tail) q378,map_append,hp₀_map,append_assoc,N.zT,N.yQ v₀ q85 tail];congr 2
               have vO:(z :: zs).getLastD v₀=q85.1:=by
                 have hgen:∀(l:List {x:V // x≠v₀}) (hl:l≠[]) (d:V),
                     (l.map Subtype.val).getLastD d=(l.getLast hl).1:=by
                   intro l;induction l with
                   | nil=>intro hl;exact absurd rfl hl
                   | cons a as ihl =>
                     intro _ d
                     cases as with
                     | nil=>rfl
                     | cons b bs =>
                       rw[map_cons,getLastD_cons,List.getLast_cons (cons_ne_nil b bs)];exact ihl (cons_ne_nil b bs) a.1
                 rw[←hp₀_map];exact hgen p₀ hp₀_ne v₀
               exact vO
             simp_rw[hfac,ENNReal.tsum_mul_left,N.wv v₀ q85,mul_one]
end EN
section GraphWalkBridges
variable {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj]
lemma wX (hn:2≤ n) (vz:G.Connected):∀(m:ℕ) (v₀:Fin n) (w:Fin (m+1)→Fin n),w 0=v₀→ ofReal (walkProb G v₀ w) =
    (zb G hn vz).qn v₀ (ofFn (fun i:Fin m=>w i.succ)):=by
 intro m
 induction m with
 | zero =>
  intro v₀ w uT;unfold walkProb IsValidWalk;rw[if_pos ⟨uT,fun i=>elim0 i⟩];simp[EN.qn]
 | succ m ih =>
  intro v₀ w uT;let w':Fin (m+1)→Fin n:=fun i=>w i.succ
  have vD:walkProb G v₀ w =
    (zb G hn vz).qA v₀ (w 1)*walkProb G (w 1) w':=by
   rw[kB];unfold walkProb IsValidWalk
   by_cases um:G.Adj v₀ (w 1)
   ·rw[if_pos um]
    by_cases hw':w' 0=w 1∧∀ i:Fin m,G.Adj (w' i.castSucc) (w' i.succ)
    ·have hv:w 0=v₀∧∀ i:Fin (m+1),G.Adj (w i.castSucc) (w i.succ):=by
      refine⟨uT,fun i=>Fin.cases ?_ ?_ i⟩
      ·simpa[uT] using um
      ·intro j;exact hw'.2 j
     rw[if_pos hv,if_pos hw',Fin.prod_univ_succ]
     have h0:G.degree (w (Fin.castSucc 0))=G.degree v₀:=by rw[Fin.castSucc_zero,uT]
     rw[h0];rfl
    ·have hnv:¬ (w 0=v₀∧∀ i:Fin (m+1),G.Adj (w i.castSucc) (w i.succ)):=by
      intro h;apply hw';exact⟨rfl,fun j=>h.2 j.succ⟩
     rw[if_neg hnv,if_neg hw',mul_zero]
   ·rw[if_neg um,zero_mul,if_neg];intro h;have h0:=h.2 0;simp[uT] at h0;exact um h0
  rw[vD,ofReal_mul ((zb G hn vz).qK v₀ (w 1)),ih (w 1) w' rfl];simp only[ofFn_succ,EN.qn,EN.qx];rfl
lemma wY (v₀:Fin n) {m:ℕ} (w:Fin (m+1)→Fin n) (uT:w 0=v₀) (v:Fin n) :
  visitCount w v=(v₀ :: ofFn (fun i:Fin m=>w i.succ)).count v:=by
 have hof:v₀ :: ofFn (fun i:Fin m=>w i.succ)=ofFn w:=by
  rw[ofFn_succ,uT]
 rw[hof];unfold visitCount;clear hof uT v₀
 induction m with
 | zero =>
  rw[ofFn_succ,List.ofFn_zero,count_cons,List.count_nil]
  by_cases h:w 0=v
  ·simp only[h,beq_self_eq_true,↓reduceIte,zero_add]
   have q8:(Finset.univ.filter fun i:Fin 1=>w i=v)={0}:=by
    ext i;simp[Fin.eq_zero i,h]
   rw[q8,Finset.card_singleton]
  ·simp[h,filter_eq_empty_iff]
 | succ m ih =>
  rw[ofFn_succ,count_cons]
  have q8:(Finset.univ.filter fun i:Fin (m+2)=>w i=v).card =
    (if w 0=v then 1 else 0)+(Finset.univ.filter fun i:Fin (m+1)=>w i.succ=v).card:=by
   simp only[card_filter,Fin.sum_univ_succ]
  rw[q8,ih (fun i=>w i.succ)]
  by_cases h:w 0=v <;> simp[h,add_comm]
lemma km (hn:2≤ n) (vz:G.Connected) (v₀:Fin n) (m:ℕ) {t:ℝ} (ht:0≤ t):(∑' es:List (List {x:Fin n // x≠v₀}),if m≤EN.qE es∧∃ x:{x:Fin n // x≠v₀},EN.qj es x=0 then (zb G hn vz).qk v₀ t es else 0) ≤
   ofReal (qy G v₀ (fun _=>1) m):=by
 set N:=zb G hn vz
 rw[←yi,ofReal_sum_of_nonneg fun w _=>by split_ifs <;> [exact zv G v₀ w;exact le_rfl]]
 rw[←(EN.zf _).symm.tsum_eq,tsum_sigma'];set failProbE:E0:=∑ w:Fin (m+1)→Fin n,ofReal (if ∃ v:Fin n,visitCount w v=0 then walkProb G v₀ w else 0)
 have pu:∀ k:ℕ,(∑' f:Fin k→List {x:Fin n // x≠v₀},if m≤EN.qE (ofFn f)∧∃ x:{x:Fin n // x≠v₀},EN.qj (ofFn f) x=0
       then N.qk v₀ t (ofFn f) else 0) ≤
     EN.qR (N.qg v₀*t) k*failProbE:=by
   intro k
   have pV:∀ f:Fin k→List {x:Fin n // x≠v₀},(if m≤EN.qE (ofFn f)∧∃ x:{x:Fin n // x≠v₀},EN.qj (ofFn f) x=0
        then N.qk v₀ t (ofFn f) else 0) =
       EN.qR (N.qg v₀*t) k*(if m≤EN.qE (ofFn f)∧∃ x:{x:Fin n // x≠v₀},EN.qj (ofFn f) x=0
          then ∏ i:Fin k,N.qq v₀ (f i) else 0):=fun f=>by
     unfold EN.qk;rw[length_ofFn,map_ofFn,prod_ofFn];split_ifs <;> simp
   simp_rw[pV,ENNReal.tsum_mul_left];gcongr
   have hpt:∀ f:Fin k→List {x:Fin n // x≠v₀},(if m≤EN.qE (ofFn f)∧∃ x:{x:Fin n // x≠v₀},EN.qj (ofFn f) x=0
        then ∏ i:Fin k,N.qq v₀ (f i) else 0) ≤
       ∑ w:Fin (m+1)→Fin n,if w 0=v₀∧(∃ v:Fin n,visitCount w v=0)∧(ofFn (fun i:Fin m=>w i.succ)) <+: EN.qw v₀ (ofFn f)
         then ∏ i:Fin k,N.qq v₀ (f i) else 0:=by
     intro f
     by_cases h:m≤EN.qE (ofFn f)∧∃ x:{x:Fin n // x≠v₀},EN.qj (ofFn f) x=0
     · rw[if_pos h];obtain⟨q275,x,hx⟩:=h;let xs:=(EN.qw v₀ (ofFn f)).take m
       have q371:xs.length=m:=by
         simp[xs,EN.wV,q275]
       let w₀:Fin (m+1)→Fin n:=cons (α:=fun _=>Fin n) v₀ (fun i:Fin m=>xs[i.val]'(by omega))
       have hw₀0:w₀ 0=v₀:=rfl
       have hof_w₀:ofFn (fun i:Fin m=>w₀ i.succ)=xs:=by
         refine List.ext_getElem (by simp[q371]) fun i h1 h2=>?_
         simp[w₀]
       have hpre:ofFn (fun i:Fin m=>w₀ i.succ) <+: EN.qw v₀ (ofFn f):=by
         rw[hof_w₀];exact List.take_prefix m _
       have hvc0:visitCount w₀ x.1=0:=by
         rw[wY v₀ w₀ hw₀0 x.1,hof_w₀]
         have vK:(v₀ :: xs).count x.1≤(v₀ :: EN.qw v₀ (ofFn f)).count x.1:=by
           obtain⟨t,ht⟩:=List.take_prefix m (EN.qw v₀ (ofFn f))
           have:v₀ :: EN.qw v₀ (ofFn f)=(v₀ :: xs)++t:=
             congrArg (v₀ :: ·) ht.symm
           rw[this,count_append];omega
         rw[EN.yH v₀ x,hx] at vK;omega
       calc ∏ i:Fin k,N.qq v₀ (f i)
           = (if w₀ 0=v₀∧(∃ v:Fin n,visitCount w₀ v=0)∧(ofFn (fun i:Fin m=>w₀ i.succ)) <+: EN.qw v₀ (ofFn f)
              then ∏ i:Fin k,N.qq v₀ (f i) else 0):=by
             rw[if_pos ⟨hw₀0,⟨x.1,hvc0⟩,hpre⟩]
         _≤_:=single_le_sum (f:=fun w:Fin (m+1)→Fin n =>
             if w 0=v₀∧(∃ v:Fin n,visitCount w v=0)∧(ofFn (fun i:Fin m=>w i.succ)) <+: EN.qw v₀ (ofFn f)
             then ∏ i:Fin k,N.qq v₀ (f i) else 0) (fun _ _=>bot_le) (mem_univ w₀)
     · rw[if_neg h];exact bot_le
   calc ∑' f:Fin k→List {x:Fin n // x≠v₀},
           (if m≤EN.qE (ofFn f)∧∃ x:{x:Fin n // x≠v₀},EN.qj (ofFn f) x=0
            then ∏ i:Fin k,N.qq v₀ (f i) else 0)
       ≤ ∑' f,∑ w:Fin (m+1)→Fin n,if w 0=v₀∧(∃ v:Fin n,visitCount w v=0)∧(ofFn (fun i:Fin m=>w i.succ)) <+: EN.qw v₀ (ofFn f)
           then ∏ i:Fin k,N.qq v₀ (f i) else 0:=tsum_le_tsum hpt
     _=∑ w:Fin (m+1)→Fin n,∑' f,
           if w 0=v₀∧(∃ v:Fin n,visitCount w v=0)∧(ofFn (fun i:Fin m=>w i.succ)) <+: EN.qw v₀ (ofFn f)
           then ∏ i:Fin k,N.qq v₀ (f i) else 0:=
         Summable.tsum_finsetSum fun _ _=>summable
     _≤ failProbE:=by
         refine sum_le_sum fun w _=>?_
         by_cases vT:w 0=v₀∧∃ v:Fin n,visitCount w v=0
         · simp only[vT.1,vT.2,true_and,↓reduceIte];rw[wX G hn vz m v₀ w vT.1];exact N.kz v₀ k (ofFn fun i:Fin m=>w i.succ)
         · have h0:∀ f:Fin k→List {x:Fin n // x≠v₀},(if w 0=v₀∧(∃ v:Fin n,visitCount w v=0)∧(ofFn (fun i:Fin m=>w i.succ)) <+: EN.qw v₀ (ofFn f)
                then ∏ i:Fin k,N.qq v₀ (f i) else 0)=0:=fun f =>
             if_neg fun h=>vT ⟨h.1,h.2.1⟩
           simp_rw[h0,tsum_zero];exact bot_le
 calc ∑' k:ℕ,∑' f:Fin k→List {x:Fin n // x≠v₀},
         (if m≤EN.qE (ofFn f)∧∃ x:{x:Fin n // x≠v₀},EN.qj (ofFn f) x=0
          then N.qk v₀ t (ofFn f) else 0)
     ≤ ∑' k:ℕ,EN.qR (N.qg v₀*t) k*failProbE:=tsum_le_tsum pu
   _=failProbE:=by
       rw[ENNReal.tsum_mul_right,EN.yX (mul_nonneg (N.qI v₀).le ht),one_mul]
lemma kr (hn:2≤ n) (vz:G.Connected) (v₀:Fin n) (T:ℕ) (r:Fin n→ℝ) {t:ℝ} (ht:0≤ t):(∑' es:List (List {x:Fin n // x≠v₀}),if EN.qE es≤T∧r v₀≤(es.length+1:ℝ)∧∀ x:{x:Fin n // x≠v₀},r x.1≤(EN.qj es x:ℝ) then (zb G hn vz).qk v₀ t es else 0) ≤
   ofReal (1 - qy G v₀ r T):=by
 set N:=zb G hn vz
 have q304:1 - qy G v₀ r T=∑ w:Fin (T+1)→Fin n,
       if ∀ v:Fin n,r v≤(visitCount w v:ℝ) then walkProb G v₀ w else 0:=by
   have h1:=ya G hn vz T v₀;unfold qy;rw[←h1,←sum_sub_distrib];refine sum_congr rfl fun w _=>?_
   by_cases h:∀ v:Fin n,r v≤(visitCount w v:ℝ)
   · rw[if_pos h,if_neg (by rintro⟨v,hv⟩;linarith [h v]),sub_zero]
   · rw[if_neg h,if_pos (by push Not at h;exact h),sub_self]
 rw[q304,ofReal_sum_of_nonneg fun w _=>by
   split_ifs <;> [exact zv G v₀ w;exact le_rfl]]
 set succE:E0:=∑ w:Fin (T+1)→Fin n,ofReal (if ∀ v:Fin n,r v≤(visitCount w v:ℝ) then walkProb G v₀ w else 0)
 have q305:succE=∑ xs:Fin T→Fin n,if ∀ v:Fin n,r v≤((v₀ :: ofFn xs).count v:ℝ)
     then N.qn v₀ (ofFn xs) else 0:=by
   let e:(Fin (T+1)→Fin n) ≃ Fin n × (Fin T→Fin n):=
     { toFun:=fun w=>(w 0,fun i=>w i.succ)
       invFun:=fun p=>cons (α:=fun _=>Fin n) p.1 p.2
       left_inv:=fun w=>by funext i;refine Fin.cases ?_ ?_ i <;> simp
       right_inv:=fun⟨a,f⟩=>by simp }
   dsimp only[succE];rw[←sum_comp e.symm,sum_prod_type];rw[sum_eq_single v₀]
   · refine sum_congr rfl fun xs _=>?_;simp only[e,coe_fn_symm_mk];set w:=cons (α:=fun _=>Fin n) v₀ xs;have uT:w 0=v₀:=rfl
     have hvc:∀ v:Fin n,visitCount w v=(v₀ :: ofFn xs).count v:=fun v=>by
       simpa[w] using wY v₀ w uT v
     simp_rw[hvc]
     by_cases hc:∀ v:Fin n,r v≤((v₀ :: ofFn xs).count v:ℝ)
     · rw[if_pos hc,if_pos hc,wX G hn vz T v₀ w uT];rfl
     · rw[if_neg hc,if_neg hc,ofReal_zero]
   · intro u _ huv;refine sum_eq_zero fun xs _=>?_;simp only[e,coe_fn_symm_mk];split_ifs
     · rw[zG G v₀ (cons (α:=fun _=>Fin n) u xs) (by simpa using huv),ofReal_zero]
     · simp
   · intro h;exact absurd (mem_univ _) h
 rw[←(EN.zf _).symm.tsum_eq,tsum_sigma']
 have pu:∀ k:ℕ,(∑' f:Fin k→List {x:Fin n // x≠v₀},if EN.qE (ofFn f)≤T∧r v₀≤((ofFn f).length+1:ℝ)∧∀ x:{x:Fin n // x≠v₀},r x.1≤(EN.qj (ofFn f) x:ℝ)
       then N.qk v₀ t (ofFn f) else 0) ≤
     EN.qR (N.qg v₀*t) k*succE:=by
   intro k
   have pV:∀ f:Fin k→List {x:Fin n // x≠v₀},(if EN.qE (ofFn f)≤T∧r v₀≤((ofFn f).length+1:ℝ)∧∀ x:{x:Fin n // x≠v₀},r x.1≤(EN.qj (ofFn f) x:ℝ)
        then N.qk v₀ t (ofFn f) else 0) =
       EN.qR (N.qg v₀*t) k*(if EN.qE (ofFn f)≤T∧(∀ i:Fin k,f i≠[])∧r v₀≤(k+1:ℝ)∧∀ x:{x:Fin n // x≠v₀},r x.1≤(EN.qj (ofFn f) x:ℝ)
          then ∏ i:Fin k,N.qq v₀ (f i) else 0):=fun f=>by
     unfold EN.qk;rw[length_ofFn,map_ofFn,prod_ofFn]
     by_cases vA:∀ i:Fin k,f i≠[]
     · simp[vA]
     · push Not at vA;obtain⟨i₀,hi₀⟩:=vA
       have uU:∏ i:Fin k,N.qq v₀ (f i)=0:=Finset.prod_eq_zero (mem_univ i₀) (by rw[hi₀];rfl)
       simp[uU]
   simp_rw[pV,ENNReal.tsum_mul_left];gcongr;rw[q305]
   have q360:∀ f:Fin k→List {x:Fin n // x≠v₀},(if EN.qE (ofFn f)≤T∧(∀ i:Fin k,f i≠[])∧r v₀≤(k+1:ℝ)∧∀ x:{x:Fin n // x≠v₀},r x.1≤(EN.qj (ofFn f) x:ℝ)
        then ∏ i:Fin k,N.qq v₀ (f i) else 0) ≤
       ∑ xs:Fin T→Fin n,if(EN.qw v₀ (ofFn f) <+: ofFn xs)∧(∀ i:Fin k,f i≠[])∧(∀ v:Fin n,r v≤((v₀ :: ofFn xs).count v:ℝ))
         then N.qn v₀ (ofFn xs) else 0:=by
     intro f
     by_cases h:EN.qE (ofFn f)≤T∧(∀ i:Fin k,f i≠[])∧r v₀≤(k+1:ℝ)∧∀ x:{x:Fin n // x≠v₀},r x.1≤(EN.qj (ofFn f) x:ℝ)
     · rw[if_pos h];obtain⟨uR,vA,hr0,hrx⟩:=h;set S:=EN.qE (ofFn f);set d:=T - S
       have hSd:S+d=T:=by omega
       have q53:(EN.qw v₀ (ofFn f)).length=S:=EN.wV v₀ _
       have vY:(∏ i:Fin k,N.qq v₀ (f i)) =
           N.qn v₀ (EN.qw v₀ (ofFn f)):=by
         rw[N.wW v₀ (ofFn f) (by
           intro e he;rw[List.mem_ofFn] at he;obtain⟨i,rfl⟩:=he;exact vA i)]
         rw[map_ofFn,prod_ofFn];rfl
       rw[vY,←mul_one (N.qn v₀ _),←N.jO d v₀,mul_sum]
       let mkXS (ys:Fin d→Fin n):Fin T→Fin n:=fun i=>(EN.qw v₀ (ofFn f)++ofFn ys)[i.val]'(by
           rw[length_append,q53,length_ofFn];omega)
       have q20:∀ ys:Fin d→Fin n,
           ofFn (mkXS ys)=EN.qw v₀ (ofFn f)++ofFn ys:=fun ys=>by
         refine List.ext_getElem (by simp[q53,hSd]) fun i h1 h2=>?_
         simp[mkXS]
       have hinj:Set.InjOn mkXS (Finset.univ:Finset (Fin d→Fin n)):=by
         intro y₁ _ y₂ _ hEq
         have h1:ofFn y₁=ofFn y₂:=List.append_cancel_left (by rw[←q20 y₁,←q20 y₂,hEq])
         exact List.ofFn_injective h1
       have q300:∀ ys:Fin d→Fin n,N.qn v₀ (EN.qw v₀ (ofFn f))*N.qn v₀ (ofFn ys)=if(EN.qw v₀ (ofFn f) <+: ofFn (mkXS ys))∧(∀ i:Fin k,f i≠[])∧(∀ v:Fin n,r v≤((v₀ :: ofFn (mkXS ys)).count v:ℝ))
             then N.qn v₀ (ofFn (mkXS ys)) else 0:=by
         intro ys;have hpre:EN.qw v₀ (ofFn f) <+: ofFn (mkXS ys):=⟨ofFn ys,(q20 ys).symm⟩
         have hrv:∀ v:Fin n,r v≤((v₀ :: ofFn (mkXS ys)).count v:ℝ):=by
           intro v
           have q347:(v₀ :: EN.qw v₀ (ofFn f)).count v ≤
               (v₀ :: ofFn (mkXS ys)).count v:=by
             rw[q20 ys,←cons_append,count_append];omega
           have q167:((v₀ :: EN.qw v₀ (ofFn f)).count v:ℝ) ≤
               ((v₀ :: ofFn (mkXS ys)).count v:ℝ):=by exact_mod_cast q347
           by_cases hv:v=v₀
           · subst hv;rw[EN.kl,length_ofFn] at q167;push_cast at q167;linarith
           · rw[EN.yH v₀ ⟨v,hv⟩] at q167;exact le_trans (hrx ⟨v,hv⟩) q167
         rw[if_pos ⟨hpre,vA,hrv⟩,q20 ys,N.zT]
         have vO:(EN.qw v₀ (ofFn f)).getLastD v₀=v₀:=by
           have q24:∀(l:List (List {x:Fin n // x≠v₀})),
               (EN.qw v₀ l).getLastD v₀=v₀:=by
             intro l;induction l with
             | nil=>rfl
             | cons a as ihl =>
               simp only[EN.qw];rw[EN.yh _ _ (cons_ne_nil _ _),getLastD_cons];exact ihl
           exact q24 (ofFn f)
         rw[vO]
       calc ∑ ys:Fin d→Fin n,
             N.qn v₀ (EN.qw v₀ (ofFn f))*N.qn v₀ (ofFn ys)
           = ∑ ys:Fin d→Fin n,(if(EN.qw v₀ (ofFn f) <+: ofFn (mkXS ys))∧(∀ i:Fin k,f i≠[])∧(∀ v:Fin n,r v≤((v₀ :: ofFn (mkXS ys)).count v:ℝ))
              then N.qn v₀ (ofFn (mkXS ys)) else 0):=
             sum_congr rfl fun ys _=>q300 ys
         _=∑ xs∈Finset.univ.image mkXS,
             (if(EN.qw v₀ (ofFn f) <+: ofFn xs)∧(∀ i:Fin k,f i≠[])∧(∀ v:Fin n,r v≤((v₀ :: ofFn xs).count v:ℝ))
              then N.qn v₀ (ofFn xs) else 0):=by
             rw[Finset.sum_image (fun a ha b hb h=>hinj ha hb h)]
         _≤∑ xs:Fin T→Fin n,
             (if(EN.qw v₀ (ofFn f) <+: ofFn xs)∧(∀ i:Fin k,f i≠[])∧(∀ v:Fin n,r v≤((v₀ :: ofFn xs).count v:ℝ))
              then N.qn v₀ (ofFn xs) else 0):=
             Finset.sum_le_univ_sum_of_nonneg fun _=>bot_le
     · rw[if_neg h];exact bot_le
   calc ∑' f:Fin k→List {x:Fin n // x≠v₀},
           (if EN.qE (ofFn f)≤T∧(∀ i:Fin k,f i≠[])∧r v₀≤(k+1:ℝ)∧∀ x:{x:Fin n // x≠v₀},r x.1≤(EN.qj (ofFn f) x:ℝ)
            then ∏ i:Fin k,N.qq v₀ (f i) else 0)
       ≤ ∑' f,∑ xs:Fin T→Fin n,if(EN.qw v₀ (ofFn f) <+: ofFn xs)∧(∀ i:Fin k,f i≠[])∧(∀ v:Fin n,r v≤((v₀ :: ofFn xs).count v:ℝ))
           then N.qn v₀ (ofFn xs) else 0:=tsum_le_tsum q360
     _=∑ xs:Fin T→Fin n,∑' f,
           if(EN.qw v₀ (ofFn f) <+: ofFn xs)∧(∀ i:Fin k,f i≠[])∧(∀ v:Fin n,r v≤((v₀ :: ofFn xs).count v:ℝ))
           then N.qn v₀ (ofFn xs) else 0:=
         Summable.tsum_finsetSum fun _ _=>summable
     _≤∑ xs:Fin T→Fin n,
           if ∀ v:Fin n,r v≤((v₀ :: ofFn xs).count v:ℝ)
           then N.qn v₀ (ofFn xs) else 0:=by
         refine sum_le_sum fun xs _=>?_
         by_cases hex:∃ f₀:Fin k→List {x:Fin n // x≠v₀},EN.qw v₀ (ofFn f₀) <+: ofFn xs
         · obtain⟨f₀,hf₀⟩:=hex;rw[tsum_eq_single f₀]
           · split_ifs with h1 h2
             · exact le_rfl
             · exact absurd h1.2.2 h2
             · exact bot_le
             · exact le_rfl
           · intro f vA;rw[if_neg];rintro⟨hf,_,_⟩;obtain⟨y₁,hy₁⟩:=hf;obtain⟨y₂,hy₂⟩:=hf₀;exact vA (EN.jI v₀ (hy₁.trans hy₂.symm)).1
         · have h0:∀ f:Fin k→List {x:Fin n // x≠v₀},(if(EN.qw v₀ (ofFn f) <+: ofFn xs)∧(∀ i:Fin k,f i≠[])∧(∀ v:Fin n,r v≤((v₀ :: ofFn xs).count v:ℝ))
                then N.qn v₀ (ofFn xs) else 0)=0:=fun f =>
             if_neg fun h=>hex ⟨f,h.1⟩
           simp_rw[h0,tsum_zero];exact bot_le
 calc ∑' k:ℕ,∑' f:Fin k→List {x:Fin n // x≠v₀},
         (if EN.qE (ofFn f)≤T∧r v₀≤((ofFn f).length+1:ℝ)∧∀ x:{x:Fin n // x≠v₀},r x.1≤(EN.qj (ofFn f) x:ℝ)
          then N.qk v₀ t (ofFn f) else 0)
     ≤ ∑' k:ℕ,EN.qR (N.qg v₀*t) k*succE:=tsum_le_tsum pu
   _=succE:=by
       rw[ENNReal.tsum_mul_right,EN.yX (mul_nonneg (N.qI v₀).le ht),one_mul]
end GraphWalkBridges
end M0
end

section
open scoped BigOperators Matrix Classical ENNReal
open MeasureTheory ProbabilityTheory
namespace M0
section StdGauss
variable {I:Type*} [Fintype I]
noncomputable def qu (I:Type*) [Fintype I]:Measure (I→ℝ):=Measure.pi (fun _:I=>gaussianReal 0 1)
instance stdGauss_isProbabilityMeasure (I:Type*) [Fintype I] :
  IsProbabilityMeasure (qu I):=by
 unfold qu;infer_instance
lemma yV (I:Type*) [Fintype I] :
  qu I=volume.withDensity (fun z:I→ℝ=>∏ i:I,gaussianPDF 0 1 (z i)):=by
 unfold qu;refine Measure.pi_eq fun s hs=>?_
 rw[withDensity_apply _ (MeasurableSet.univ_pi hs)]
 have hind:∀ z:I→ℝ,(Set.univ.pi s).indicator (fun z=>∏ i:I,gaussianPDF 0 1 (z i)) z =
   ofReal (∏ i:I,(s i).indicator (gaussianPDFReal 0 1) (z i)):=by
  intro z
  by_cases hz:z∈Set.univ.pi s
  ·rw[indicator_of_mem hz];have q34:∀ i:I,(s i).indicator (gaussianPDFReal 0 1) (z i)=gaussianPDFReal 0 1 (z i):=fun i=>indicator_of_mem (hz i (Set.mem_univ i)) _;simp_rw[q34,gaussianPDF_def];rw[ofReal_prod_of_nonneg fun i _=>gaussianPDFReal_nonneg 0 1 (z i)]
  ·rw[indicator_of_notMem hz]
   have ⟨i₀,hi₀⟩:∃ i:I,z i ∉ s i:=by
    by_contra uW;push Not at uW;exact hz fun i _=>uW i
   have uU:(∏ i:I,(s i).indicator (gaussianPDFReal 0 1) (z i))=0:=Finset.prod_eq_zero (mem_univ i₀) (indicator_of_notMem hi₀ _);rw[uU,ofReal_zero]
 rw[←lintegral_indicator (MeasurableSet.univ_pi hs)];simp_rw[hind];have q259:∀ i:I,Integrable ((s i).indicator (gaussianPDFReal 0 1)) volume:=fun i=>(integrable_gaussianPDFReal 0 1).indicator (hs i)
 have q211:Integrable (fun z:I→ℝ=>∏ i:I,(s i).indicator (gaussianPDFReal 0 1) (z i))
   (Measure.pi (fun _:I=>(volume:Measure ℝ))):=by
  refine Integrable.fintype_prod q259
 have q284:0 ≤ᵐ[Measure.pi (fun _:I=>(volume:Measure ℝ))]
   (fun z:I→ℝ=>∏ i:I,(s i).indicator (gaussianPDFReal 0 1) (z i)):=
  Eventually.of_forall fun z=>prod_nonneg fun i _=>Set.indicator_nonneg (fun x _=>gaussianPDFReal_nonneg 0 1 x) (z i)
 rw[volume_pi,←ofReal_integral_eq_lintegral_ofReal q211 q284,integral_fintype_prod_eq_prod (fun i x=>(s i).indicator (gaussianPDFReal 0 1) x),ofReal_prod_of_nonneg fun i _=>integral_nonneg fun x=>Set.indicator_nonneg (fun y _=>gaussianPDFReal_nonneg 0 1 y) x];refine prod_congr rfl fun i _=>?_
 rw[gaussianReal_of_var_ne_zero 0 one_ne_zero,ofReal_integral_eq_lintegral_ofReal (q259 i)
   (Eventually.of_forall fun x=>Set.indicator_nonneg (fun y _=>gaussianPDFReal_nonneg 0 1 y) x),
  withDensity_apply _ (hs i),←lintegral_indicator (hs i)]
 congr 1;funext x
 by_cases hx:x∈s i
 ·simp[indicator_of_mem hx,gaussianPDF_def]
 ·simp[indicator_of_notMem hx]
lemma ks (I:Type*) [Fintype I] :
  (qu I).map (fun z:I→ℝ=>-z)=qu I:=by
 unfold qu;have h:(fun z:I→ℝ=>-z)=(fun z i=>-(z i)):=rfl;rw[h,Measure.pi_map_pi (fun _=>measurable_neg.aemeasurable)];congr 1;funext i;simpa using (gaussianReal_map_neg (μ:=(0:ℝ)) (v:=1))
lemma zy (w:I→ℝ) :
  Integrable (fun z:I→ℝ=>exp (dotProduct w z)) (qu I):=by
 have heq:(fun z:I→ℝ=>exp (dotProduct w z)) =
   (fun z:I→ℝ=>∏ i:I,exp (w i*z i)):=by
  funext z;simp[dotProduct,Real.exp_sum]
 rw[heq];unfold qu;exact Integrable.fintype_prod fun i=>integrable_exp_mul_gaussianReal (w i)
lemma kt (w:I→ℝ):∫ z:I→ℝ,exp (dotProduct w z) ∂(qu I) =
   exp ((∑ i:I,(w i)^2)/2):=by
 have heq:(fun z:I→ℝ=>exp (dotProduct w z)) =
   (fun z:I→ℝ=>∏ i:I,exp (w i*z i)):=by
  funext z;simp[dotProduct,Real.exp_sum]
 rw[heq];unfold qu;rw[integral_fintype_prod_eq_prod (fun i x=>exp (w i*x))]
 have hi:∀ i:I,∫ x:ℝ,exp (w i*x) ∂(gaussianReal 0 1)=exp ((w i)^2/2):=by
  intro i;have hm:=congrFun (mgf_id_gaussianReal (μ:=(0:ℝ)) (v:=1)) (w i);simpa[mgf] using hm
 simp_rw[hi,←Real.exp_sum,Finset.sum_div]
lemma yO (w:I→ℝ):∫⁻ z:I→ℝ,ofReal (exp (dotProduct w z)) ∂(qu I) =
   ofReal (exp ((∑ i:I,(w i)^2)/2)):=by
 rw[←ofReal_integral_eq_lintegral_ofReal (zy w)
  (Eventually.of_forall fun _=>(exp_pos _).le),
  kt]
lemma wK (w:I→ℝ) {a v:ℝ} (ha:0≤ a) (hv:0< v) (q38:∑ i:I,(w i)^2≤ v) :
   qu I {z:I→ℝ | a≤ dotProduct w z}≤ ofReal (exp (-a^2/(2*v))):=by
 let t:ℝ:=a/v;have ht:0≤ t:=div_nonneg ha hv.le
 have uu:MeasurableSet {z:I→ℝ | a≤ dotProduct w z}:=measurableSet_le measurable_const (by fun_prop)
 have vX:ofReal (exp (t*a))*qu I {z:I→ℝ | a≤ dotProduct w z} ≤
     ∫⁻ z:I→ℝ,ofReal (exp (t*dotProduct w z)) ∂(qu I):=by
   calc ofReal (exp (t*a))*qu I {z:I→ℝ | a≤ dotProduct w z}
       = ∫⁻ _ in {z:I→ℝ | a≤ dotProduct w z},ofReal (exp (t*a)) ∂(qu I):=(setLIntegral_const _ _).symm
     _≤∫⁻ z in {z:I→ℝ | a≤ dotProduct w z},ofReal (exp (t*dotProduct w z)) ∂(qu I):=by
         refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun z hz=>?_)
         exact ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz ht))
     _≤∫⁻ z,ofReal (exp (t*dotProduct w z)) ∂(qu I):=
         setLIntegral_le_lintegral _ _
 have htw:∀ z:I→ℝ,t*dotProduct w z=dotProduct (t•w) z:=fun z=>by
   simp[dotProduct,mul_sum,mul_assoc]
 simp_rw[htw] at vX;rw[yO] at vX
 have ua:∑ i:I,((t•w) i)^2≤ t^2*v:=by
   calc ∑ i:I,(t*w i)^2=t^2*∑ i:I,(w i)^2:=by
         simp_rw[mul_pow,←mul_sum]
     _≤ t^2*v:=mul_le_mul_of_nonneg_left q38 (sq_nonneg t)
 have vR:ofReal (exp (t*a))*qu I {z:I→ℝ | a≤ dotProduct w z} ≤
     ofReal (exp (t^2*v/2)):=
   vX.trans (ofReal_le_ofReal (exp_le_exp.mpr (by linarith)))
 have vI:ofReal (exp (t*a))≠0:=(ofReal_pos.mpr (exp_pos _)).ne';have htop:ofReal (exp (t*a))≠⊤:=ofReal_ne_top
 calc qu I {z:I→ℝ | a≤ dotProduct w z}
     = (ofReal (exp (t*a)))⁻¹ *
         (ofReal (exp (t*a))*qu I {z:I→ℝ | a≤ dotProduct w z}):=by
       rw[←mul_assoc,inv_mul_cancel vI htop,one_mul]
   _≤(ofReal (exp (t*a)))⁻¹*ofReal (exp (t^2*v/2)):=by
       gcongr
   _=ofReal (exp (-a^2/(2*v))):=by
       rw[←ofReal_inv_of_pos (exp_pos _),←ofReal_mul (inv_nonneg.mpr (exp_pos _).le),←exp_neg,←exp_add];congr 2;dsimp[t];field_simp[hv.ne'];ring
lemma kN (w:I→ℝ) {a v:ℝ} (ha:0≤ a) (hv:0< v) (q38:∑ i:I,(w i)^2≤ v) :
   qu I {z:I→ℝ | a≤ |dotProduct w z|}≤ ofReal (2*exp (-a^2/(2*v))):=by
 have vK:{z:I→ℝ | a≤ |dotProduct w z|} ⊆
     {z:I→ℝ | a≤ dotProduct w z}∪{z:I→ℝ | a≤ dotProduct (-w) z}:=by
   intro z hz;simp only[mem_ofPred_eq,Set.mem_union,neg_dotProduct] at hz ⊢
   rcases le_abs.mp hz with h | h
   · exact Or.inl h
   · exact Or.inr h
 calc qu I {z:I→ℝ | a≤ |dotProduct w z|}
     ≤ qu I ({z:I→ℝ | a≤ dotProduct w z}∪{z:I→ℝ | a≤ dotProduct (-w) z}):=measure_mono vK
   _≤ qu I {z:I→ℝ | a≤ dotProduct w z}+qu I {z:I→ℝ | a≤ dotProduct (-w) z}:=
       measure_union_le _ _
   _≤ ofReal (exp (-a^2/(2*v)))+ofReal (exp (-a^2/(2*v))):=by
       refine add_le_add (wK w ha hv q38) ?_
       exact wK (-w) ha hv (by simpa using q38)
   _=ofReal (2*exp (-a^2/(2*v))):=by
       rw[←ofReal_add (exp_pos _).le (exp_pos _).le];congr 1;ring
lemma yp [DecidableEq I] (i:I) :
  Integrable (fun z:I→ℝ=>|z i|) (qu I):=by
 have vR:Integrable (fun z:I→ℝ=>exp (dotProduct (Pi.single i (1:ℝ)) z) +
   exp (dotProduct (Pi.single i (-1:ℝ)) z)) (qu I):=
  (zy _).add (zy _)
 refine vR.mono' (continuous_abs.comp (continuous_apply i)).aestronglyMeasurable (Eventually.of_forall fun z=>?_);rw[norm_eq_abs,abs_abs];simp only[dotProduct,Pi.single_apply,ite_mul,one_mul,neg_mul,zero_mul,sum_ite_eq',mem_univ,↓reduceIte];have h1:=add_one_le_exp (z i);have h2:=add_one_le_exp (-z i);have uV:=(exp_pos (z i)).le;have hp2:=(exp_pos (-z i)).le;rw[abs_le];constructor <;> linarith
lemma yI [DecidableEq I] (i:I) :
  Integrable (fun z:I→ℝ=>z i) (qu I):=
 (yp i).mono' (continuous_apply i).aestronglyMeasurable
  (Eventually.of_forall fun z=>by rw[norm_eq_abs])
lemma jB [DecidableEq I] (i:I) :
  ∫ z:I→ℝ,z i ∂(qu I)=0:=by
 have hneg:=integral_map (f:=fun z:I→ℝ=>z i) (φ:=fun z:I→ℝ=>-z)
  measurable_neg.aemeasurable (by rw[ks];exact (yI i).aestronglyMeasurable)
 rw[ks] at hneg
 have h2:(∫ z:I→ℝ,(-z) i ∂(qu I))=-(∫ z:I→ℝ,z i ∂(qu I)):=by
  simp[Pi.neg_apply,integral_neg]
 linarith
end StdGauss
section PosDefSqrt
variable {I:Type*} [Fintype I] [DecidableEq I]
noncomputable def zW (Γ:Matrix I I ℝ) (hΓ:Γ.PosDef):Matrix I I ℝ:=(hΓ.isHermitian.eigenvectorUnitary:Matrix I I ℝ)*diagonal (fun k=>sqrt (hΓ.isHermitian.eigenvalues k))
lemma zu (Γ:Matrix I I ℝ) (hΓ:Γ.PosDef) :
   zW Γ hΓ*(zW Γ hΓ)ᵀ=Γ:=by
 unfold zW;set U:Matrix I I ℝ:=(hΓ.isHermitian.eigenvectorUnitary:Matrix I I ℝ);set D:Matrix I I ℝ:=diagonal (fun k=>sqrt (hΓ.isHermitian.eigenvalues k));have q420:=hΓ.isHermitian.spectral_theorem;rw[Unitary.conjStarAlgAut_apply] at q420;have q596:star U=Uᵀ:=rfl
 have hD:D*Dᵀ=diagonal (hΓ.isHermitian.eigenvalues):=by
   rw[Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal];congr 1;funext k;exact Real.mul_self_sqrt (hΓ.eigenvalues_pos k).le
 calc (U*D)*(U*D)ᵀ
     = U*(D*Dᵀ)*Uᵀ:=by rw[Matrix.transpose_mul];noncomm_ring
   _=U*diagonal (hΓ.isHermitian.eigenvalues)*star U:=by rw[hD,q596]
   _=Γ:=by simpa[Function.comp_def] using q420.symm
lemma wZ (Γ:Matrix I I ℝ) (hΓ:Γ.PosDef) :
   |(zW Γ hΓ).det|=sqrt Γ.det:=by
 have pv:(zW Γ hΓ).det^2=Γ.det:=by
   calc (zW Γ hΓ).det^2
       = (zW Γ hΓ).det*(zW Γ hΓ)ᵀ.det:=by rw[Matrix.det_transpose,sq]
     _=(zW Γ hΓ*(zW Γ hΓ)ᵀ).det:=(Matrix.det_mul _ _).symm
     _=Γ.det:=congrArg Matrix.det (zu Γ hΓ)
 rw[←Real.sqrt_sq_eq_abs,pv]
lemma zS (Γ:Matrix I I ℝ) (hΓ:Γ.PosDef) :
  (zW Γ hΓ).det≠0:=by
 intro h0;have h:=wZ Γ hΓ;rw[h0,abs_zero] at h;have vI:0< sqrt Γ.det:=sqrt_pos.mpr hΓ.det_pos;linarith
end PosDefSqrt
namespace EN
variable {V:Type*} [Fintype V] [DecidableEq V]
noncomputable def qF (N:EN V) (v₀:V) :
  Matrix {x:V // x≠v₀} {x:V // x≠v₀} ℝ:=
 zW (N.qD v₀) (N.yw v₀)
noncomputable def qv (N:EN V) (v₀:V) :
  Measure ({x:V // x≠v₀}→ℝ):=
 (qu {x:V // x≠v₀}).map (fun z=>(N.qF v₀).mulVec z)
instance gffMeasure_isProbabilityMeasure (N:EN V) (v₀:V) :
  IsProbabilityMeasure (N.qv v₀):=by
 unfold qv
 exact isProbabilityMeasure_map (by fun_prop)
lemma ja (N:EN V) (v₀:V) :
  (N.qv v₀).map (fun η=>-η)=N.qv v₀:=by
 unfold qv
 rw[map_map (by fun_prop) (by fun_prop)]
 have q240:(fun η:{x:V // x≠v₀}→ℝ=>-η) ∘ (fun z=>(N.qF v₀).mulVec z) =
   (fun z=>(N.qF v₀).mulVec z) ∘ (fun z=>-z):=by
  funext z;simp[Matrix.mulVec_neg]
 rw[q240,←map_map (by fun_prop) (by fun_prop),ks]
lemma yT (N:EN V) (v₀:V) (u:{x:V // x≠v₀}→ℝ) {a s2:ℝ} (ha:0≤ a) (hs2:0< s2) (q38:dotProduct u ((N.qD v₀).mulVec u)≤ s2) :
  N.qv v₀ {η | a≤ |dotProduct u η|}≤ ofReal (2*exp (-a^2/(2*s2))):=by
 unfold qv
 have uu:MeasurableSet {η:{x:V // x≠v₀}→ℝ | a≤ |dotProduct u η|}:=measurableSet_le measurable_const (by fun_prop)
 rw[map_apply (by fun_prop) uu]
 have hpre:(fun z=>(N.qF v₀).mulVec z) ⁻¹' {η | a≤ |dotProduct u η|} =
   {z | a≤ |dotProduct ((N.qF v₀)ᵀ.mulVec u) z|}:=by
  ext z;simp[dotProduct_mulVec,←mulVec_transpose]
 rw[hpre];refine kN _ ha hs2 ?_
 have q416:∑ i,((N.qF v₀)ᵀ.mulVec u i)^2=dotProduct u ((N.qD v₀).mulVec u):=by
  have h1:∑ i,((N.qF v₀)ᵀ.mulVec u i)^2 =
    dotProduct ((N.qF v₀)ᵀ.mulVec u) ((N.qF v₀)ᵀ.mulVec u):=by
   simp[dotProduct,sq]
  rw[h1,dotProduct_mulVec,Matrix.vecMul_transpose,mulVec_mulVec,dotProduct_comm];have pv:=zu (N.qD v₀) (N.yw v₀);change dotProduct u ((N.qF v₀*(N.qF v₀)ᵀ).mulVec u)=_;rw[show N.qF v₀*(N.qF v₀)ᵀ=N.qD v₀ from pv]
 linarith
lemma jx (N:EN V) (v₀:V) (x y:{x:V // x≠v₀}) {a s2:ℝ} (ha:0≤ a) (hs2:0< s2) (hres:N.qD v₀ x x+N.qD v₀ y y - 2*N.qD v₀ x y≤ s2) :
  N.qv v₀ {η | a≤ |η x - η y|}≤ ofReal (2*exp (-a^2/(2*s2))):=by
 let u:{x:V // x≠v₀}→ℝ:=Pi.single x (1:ℝ) - Pi.single y (1:ℝ)
 have hdot:∀ η:{x:V // x≠v₀}→ℝ,dotProduct u η=η x - η y:=fun η=>by
  simp[u,dotProduct,Pi.sub_apply,sub_mul,sum_sub_distrib,Pi.single_apply]
 have ut:{η:{x:V // x≠v₀}→ℝ | a≤ |η x - η y|}={η | a≤ |dotProduct u η|}:=by
  ext η;simp[hdot]
 rw[ut];refine N.yT v₀ u ha hs2 ?_
 have hq:dotProduct u ((N.qD v₀).mulVec u) =
   N.qD v₀ x x+N.qD v₀ y y - 2*N.qD v₀ x y:=by
  have q78:=N.wu v₀ x y;rw[hdot];simp only[mulVec,dotProduct,u,Pi.sub_apply,mul_sub,sum_sub_distrib,Pi.single_apply,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,↓reduceIte];linarith
 linarith
lemma wL (N:EN V) (v₀:V) (x:{x:V // x≠v₀}) {a s2:ℝ} (ha:0≤ a) (hs2:0< s2) (q38:N.qD v₀ x x≤ s2) :
  N.qv v₀ {η | a≤ |η x|}≤ ofReal (2*exp (-a^2/(2*s2))):=by
 let u:{x:V // x≠v₀}→ℝ:=Pi.single x (1:ℝ)
 have hdot:∀ η:{x:V // x≠v₀}→ℝ,dotProduct u η=η x:=fun η=>by
  simp[u,dotProduct,Pi.single_apply]
 have ut:{η:{x:V // x≠v₀}→ℝ | a≤ |η x|}={η | a≤ |dotProduct u η|}:=by
  ext η;simp[hdot]
 rw[ut];refine N.yT v₀ u ha hs2 ?_
 have hq:dotProduct u ((N.qD v₀).mulVec u)=N.qD v₀ x x:=by
  simp[mulVec,dotProduct,u,Pi.single_apply]
 linarith
lemma continuous_finset_sup' {α ι:Type*} [TopologicalSpace α] {s:Finset ι} (hs:s.Nonempty)
  {f:ι→α→ℝ} (hf:∀ i∈s,Continuous (f i)) :
  Continuous (fun a:α=>s.sup' hs (fun i=>f i a)):=by
 induction hs using Finset.Nonempty.cons_induction with
 | singleton a=>simpa using hf a (Finset.mem_singleton_self a)
 | cons a s ha hs ih =>
  have vH:(fun x=>(s.cons a ha).sup' (Finset.cons_nonempty ha) (fun i=>f i x)) =
    fun x=>max (f a x) (s.sup' hs (fun i=>f i x)):=by
   funext x;apply le_antisymm
   ·refine Finset.sup'_le _ _ fun i hi=>?_
    rcases Finset.mem_cons.mp hi with rfl | his
    ·exact le_max_left _ _
    ·exact le_max_of_le_right (le_sup' (fun i=>f i x) his)
   ·exact max_le (le_sup' (fun i=>f i x) (Finset.mem_cons_self a s))
     (Finset.sup'_le _ _ fun i hi=>le_sup' (fun i=>f i x) (Finset.mem_cons.mpr (Or.inr hi)))
  rw[vH];exact (hf a (Finset.mem_cons_self a s)).max (ih fun i hi=>hf i (Finset.mem_cons.mpr (Or.inr hi)))
noncomputable def zC (N:EN V) (v₀:V) (η:{x:V // x≠v₀}→ℝ):ℝ:=Finset.univ.sup' (univ_nonempty_iff.mpr (by
  obtain⟨w,hw⟩:=N.zj v₀;exact⟨⟨w,hw⟩⟩)) η
noncomputable def ka (N:EN V) (v₀:V) (η:{x:V // x≠v₀}→ℝ):ℝ:=Finset.univ.inf' (univ_nonempty_iff.mpr (by
  obtain⟨w,hw⟩:=N.zj v₀;exact⟨⟨w,hw⟩⟩)) η
lemma kb (N:EN V) (v₀:V) (η:{x:V // x≠v₀}→ℝ) :
  N.ka v₀ η=-N.zC v₀ (-η):=by
 unfold ka zC
 have vA:(Finset.univ:Finset {x:V // x≠v₀}).Nonempty:=
  univ_nonempty_iff.mpr (by obtain⟨w,hw⟩:=N.zj v₀;exact⟨⟨w,hw⟩⟩)
 apply le_antisymm
 ·rw[le_neg,Finset.sup'_le_iff];intro x _;rw[Pi.neg_apply,neg_le,neg_neg];exact Finset.inf'_le η (mem_univ x)
 ·rw[Finset.le_inf'_iff];intro x _;rw[neg_le];exact le_sup' (f:=-η) (mem_univ x)
noncomputable def zg (N:EN V) (v₀:V):ℝ:=∫ η,N.zC v₀ η ∂(N.qv v₀)
lemma jJ (N:EN V) (v₀:V) :
   Integrable (fun z=>N.zC v₀ ((N.qF v₀).mulVec z)) (qu {x:V // x≠v₀}):=by
 have vR:Integrable (fun z:{x:V // x≠v₀}→ℝ =>
     ∑ x,∑ j,|N.qF v₀ x j| * |z j|) (qu {x:V // x≠v₀}):=
   integrable_finsetSum _ fun x _=>integrable_finsetSum _ fun j _=>(yp j).const_mul _
 refine vR.mono' (by
   unfold zC
   exact Continuous.aestronglyMeasurable (by
     refine continuous_finset_sup' _ fun x _=>?_;change Continuous fun z:{x:V // x≠v₀}→ℝ=>∑ j,N.qF v₀ x j*z j
     fun_prop)) (Eventually.of_forall fun z=>?_)
 rw[norm_eq_abs]
 have vA:(Finset.univ:Finset {x:V // x≠v₀}).Nonempty:=
   univ_nonempty_iff.mpr (by obtain⟨w,hw⟩:=N.zj v₀;exact⟨⟨w,hw⟩⟩)
 obtain⟨x₀,_,hx₀⟩:=exists_mem_eq_sup' vA (fun x=>(N.qF v₀).mulVec z x)
 change |Finset.univ.sup' vA (fun x=>(N.qF v₀).mulVec z x)|≤_
 rw[hx₀]
 calc |(N.qF v₀).mulVec z x₀|
     = |∑ j,N.qF v₀ x₀ j*z j| := rfl
   _≤∑ j,|N.qF v₀ x₀ j*z j| := abs_sum_le_sum_abs _ _
   _=∑ j,|N.qF v₀ x₀ j| * |z j| := by simp_rw[abs_mul]
   _≤∑ x,∑ j,|N.qF v₀ x j| * |z j| :=
       single_le_sum (f:=fun x=>∑ j,|N.qF v₀ x j| * |z j|)
         (fun x _=>sum_nonneg fun j _=>mul_nonneg (abs_nonneg _) (abs_nonneg _))
         (mem_univ x₀)
lemma we (N:EN V) (v₀:V) :
  N.zg v₀=∫ z,N.zC v₀ ((N.qF v₀).mulVec z) ∂(qu {x:V // x≠v₀}):=by
 unfold zg qv
 refine integral_map (by fun_prop) ?_
 unfold zC;exact Continuous.aestronglyMeasurable (continuous_finset_sup' _ fun x _=>continuous_apply x)
lemma jl (N:EN V) (v₀:V):0≤N.zg v₀:=by
 rw[N.we];obtain⟨w,hw⟩:=N.zj v₀;let x₀:{x:V // x≠v₀}:=⟨w,hw⟩
 have h0:∫ z,(N.qF v₀).mulVec z x₀ ∂(qu {x:V // x≠v₀})=0:=by
  have heq:(fun z=>(N.qF v₀).mulVec z x₀)=fun z=>∑ j,N.qF v₀ x₀ j*z j:=rfl;rw[heq,integral_finsetSum _ fun j _=>(yI j).const_mul _]
  exact sum_eq_zero fun j _=>by
   rw[integral_const_mul,jB,mul_zero]
 rw[←h0]
 refine integral_mono (integrable_finsetSum _ fun j _=>(yI j).const_mul _)
  (N.jJ v₀) fun z=>?_
 exact le_sup' (f:=(N.qF v₀).mulVec z) (mem_univ x₀)
end EN
section Pisier
variable {I:Type*} [Fintype I] [DecidableEq I]
noncomputable def qX (I:Type*) (θ:ℝ):((I→ℝ) × (I→ℝ)) →ₗ[ℝ] ((I→ℝ) × (I→ℝ)) where
 toFun p:=(Real.cos θ•p.1+Real.sin θ•p.2,-Real.sin θ•p.1+Real.cos θ•p.2)
 map_add' p q:=by ext i <;> simp <;> ring
 map_smul' c p:=by ext i <;> simp <;> ring
lemma jP (I:Type*) [Fintype I] [DecidableEq I] (θ:ℝ) :
   |LinearMap.det (qX I θ)|=1:=by
 let M:Matrix (I ⊕ I) (I ⊕ I) ℝ:=Matrix.fromBlocks (Real.cos θ•(1:Matrix I I ℝ)) (Real.sin θ•1)
     (-Real.sin θ•1) (Real.cos θ•1)
 have q441:M*Mᵀ=1:=by
   ext (i | i) (j | j) <;>
     simp only[M,mul_apply,Fintype.sum_sum_type,Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,Matrix.fromBlocks_apply₂₂,transpose_apply,Matrix.smul_apply,one_apply,smul_eq_mul,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,↓reduceIte]
   · simp only[mul_ite,ite_mul,mul_one,mul_zero,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
     split_ifs with h
     · have vV:=Real.cos_sq_add_sin_sq θ;nlinarith
     · ring
   · simp only[mul_ite,ite_mul,mul_one,mul_zero,zero_mul,sum_ite_eq,mem_univ,↓reduceIte];split_ifs <;> ring
   · simp only[mul_ite,ite_mul,mul_one,mul_zero,zero_mul,sum_ite_eq,mem_univ,↓reduceIte];split_ifs <;> ring
   · simp only[mul_ite,ite_mul,mul_one,mul_zero,zero_mul,sum_ite_eq,mem_univ,↓reduceIte]
     split_ifs with h
     · have vV:=Real.cos_sq_add_sin_sq θ;nlinarith
     · ring
 have q552:|M.det|=1:=by
   have pv:M.det^2=1:=by
     calc M.det^2=M.det*Mᵀ.det:=by rw[Matrix.det_transpose,sq]
       _=(M*Mᵀ).det:=(Matrix.det_mul M Mᵀ).symm
       _=1:=by rw[q441,Matrix.det_one]
   rw[←Real.sqrt_sq_eq_abs,pv,Real.sqrt_one]
 let e:(I ⊕ I→ℝ) ≃ₗ[ℝ] ((I→ℝ) × (I→ℝ)):=LinearEquiv.sumArrowLequivProdArrow I I ℝ ℝ
 have q547:qX I θ=(e.toLinearMap.comp (Matrix.toLin' M)).comp e.symm.toLinearMap:=by
   apply LinearMap.ext;rintro⟨z,z'⟩
   ext i <;>
     simp[qX,e,M,Matrix.fromBlocks_mulVec,Matrix.toLin'_apply,LinearEquiv.sumArrowLequivProdArrow,Matrix.neg_mulVec,Matrix.smul_mulVec,one_mulVec]
 rw[q547]
 have q351:LinearMap.det ((e.toLinearMap.comp (Matrix.toLin' M)).comp e.symm.toLinearMap) =
     LinearMap.det (Matrix.toLin' M):=by
   rw[LinearMap.comp_assoc];exact LinearMap.det_conj (Matrix.toLin' M) e
 rw[q351,LinearMap.det_toLin',q552]
lemma vd {α β:Type*} [MeasurableSpace α] [MeasurableSpace β] (μ:Measure α) (ν:Measure β) [SigmaFinite μ] [SigmaFinite ν]
  {f:α→E0} {g:β→E0} (hf:Measurable f) (hg:Measurable g)
  [SigmaFinite (μ.withDensity f)] [SigmaFinite (ν.withDensity g)] :
  (μ.withDensity f).prod (ν.withDensity g) =
   (μ.prod ν).withDensity (fun p:α × β=>f p.1*g p.2):=by
 refine Measure.prod_eq fun s t hs ht=>?_
 rw[withDensity_apply _ (hs.prod ht),withDensity_apply _ hs,withDensity_apply _ ht,←lintegral_indicator (hs.prod ht),←lintegral_indicator hs,←lintegral_indicator ht]
 rw[lintegral_prod (fun p:α × β=>(s ×ˢ t).indicator (fun q=>f q.1*g q.2) p)
  (((hf.comp measurable_fst).mul (hg.comp measurable_snd)).indicator (hs.prod ht)).aemeasurable]
 have hind:∀(x:α) (y:β),(s ×ˢ t).indicator (fun p:α × β=>f p.1*g p.2) (x,y) =
   s.indicator f x*t.indicator g y:=fun x y=>by
  by_cases hx:x∈s <;> by_cases hy:y∈t <;> simp[hx,hy]
 simp_rw[hind,lintegral_const_mul _ (hg.indicator ht),lintegral_mul_const _ (hf.indicator hs)]
lemma jy (I:Type*) [Fintype I] [DecidableEq I] (θ:ℝ):MeasurePreserving (qX I θ) ((qu I).prod (qu I))
   ((qu I).prod (qu I)):=by
 refine⟨by fun_prop,?_⟩
 let f:(I→ℝ)→E0:=fun z=>∏ i:I,gaussianPDF 0 1 (z i)
 have q170:Measurable f:=by
  dsimp[f];exact Finset.measurable_prod _ fun i _=>(measurable_gaussianPDF 0 1).comp (measurable_pi_apply i)
 have pp:(qu I).prod (qu I) =
   (volume:Measure ((I→ℝ) × (I→ℝ))).withDensity (fun p=>f p.1*f p.2):=by
  have h1:=yV I
  have:SigmaFinite ((volume:Measure (I→ℝ)).withDensity f):=by
   rw[←h1];infer_instance
  rw[h1,vd volume volume q170 q170,Measure.volume_eq_prod]
 have q352:LinearMap.det (qX I θ)≠0:=by
  intro h0;have:=jP I θ;rw[h0,abs_zero] at this;norm_num at this
 have hhaar:Measure.IsAddHaarMeasure (volume:Measure ((I→ℝ) × (I→ℝ))):=by
  rw[Measure.volume_eq_prod];exact⟨⟩
 have hvol:Measure.map (qX I θ) (volume:Measure ((I→ℝ) × (I→ℝ)))=volume:=by
  rw[Measure.map_linearMap_addHaar_eq_smul_addHaar volume q352,abs_inv,jP,inv_one,ofReal_one,one_smul]
 have q551:∀ p:(I→ℝ) × (I→ℝ),f (qX I θ p).1*f (qX I θ p).2=f p.1*f p.2:=by
  intro p;dsimp[f,qX];rw[←prod_mul_distrib,←prod_mul_distrib];refine prod_congr rfl fun i _=>?_;simp only[gaussianPDF_def,gaussianPDFReal_def,sub_zero,NNReal.coe_one,mul_one]
  rw[←ofReal_mul (by positivity),←ofReal_mul (by positivity)]
  congr 1
  have pv:((Real.cos θ•p.1+Real.sin θ•p.2) i)^2 +
    ((-Real.sin θ•p.1+Real.cos θ•p.2) i)^2=(p.1 i)^2+(p.2 i)^2:=by
   simp only[Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_smul,Pi.neg_apply];have hsc:=Real.cos_sq_add_sin_sq θ;nlinarith [sq_nonneg (p.1 i),sq_nonneg (p.2 i)]
  have vJ:∀ a b c:ℝ,a*exp b*(a*exp c)=(a*a)*exp (b+c):=fun a b c=>by rw[exp_add];ring
  rw[vJ,vJ];congr 2;simp only[Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_smul,Pi.neg_apply] at pv;linarith [pv]
 rw[pp];refine Measure.ext fun s hs=>?_
 rw[map_apply (by fun_prop) hs,withDensity_apply _ (hs.preimage (by fun_prop)),withDensity_apply _ hs,←lintegral_indicator (hs.preimage (by fun_prop)),←lintegral_indicator hs]
 have q240:∀ p:(I→ℝ) × (I→ℝ),(qX I θ ⁻¹' s).indicator (fun q=>f q.1*f q.2) p =
   s.indicator (fun q=>f q.1*f q.2) (qX I θ p):=fun p=>by
  by_cases hp:qX I θ p∈s
  ·rw[indicator_of_mem (mem_preimage.mpr hp),indicator_of_mem hp,q551 p]
  ·rw[indicator_of_notMem (show p ∉ qX I θ ⁻¹' s from hp),indicator_of_notMem hp]
 simp_rw[q240]
 rw[←lintegral_map (by fun_prop) (by fun_prop),hvol]
lemma jm [Nonempty I] (A:Matrix I I ℝ) {R:ℝ} (hR:∀ x:I,∑ j:I,(A x j)^2≤R) (t:ℝ) :
   let F:(I→ℝ)→ℝ:=fun z=>Finset.univ.sup' univ_nonempty (fun x=>A.mulVec z x);let M:ℝ:=∫ z,F z ∂(qu I)
   ∫⁻ z,ofReal (exp (t*(F z - M))) ∂(qu I) ≤
     ofReal (exp (pi^2*t^2*R/8)):=by
 intro F M
 have hR0:0≤R:=by
   obtain⟨x₀⟩:=‹Nonempty I›;exact le_trans (sum_nonneg fun j _=>sq_nonneg _) (hR x₀)
 have q539:∀ β:ℝ,0<β→∫⁻ z,ofReal (exp (t*(F z - M))) ∂(qu I)≤ ofReal (exp (|t| * log (Fintype.card I:ℝ)/β +
         pi^2*t^2*R/8)):=by
   intro β hβ;let Fβ:(I→ℝ)→ℝ:=fun z=>β⁻¹*log (∑ x:I,exp (β*A.mulVec z x));let wβ:(I→ℝ)→I→ℝ:=fun z x=>exp (β*A.mulVec z x)/∑ y:I,exp (β*A.mulVec z y);let gradFβ:(I→ℝ)→I→ℝ:=fun z j=>∑ x:I,wβ z x*A x j;have ud:∀ z:I→ℝ,0<∑ y:I,exp (β*A.mulVec z y):=fun z=>sum_pos (fun _ _=>exp_pos _) univ_nonempty;have q57:∀ z x,0≤ wβ z x:=fun z x=>div_nonneg (exp_pos _).le (ud z).le
   have q322:∀ z,∑ x:I,wβ z x=1:=fun z=>by
     dsimp[wβ];rw[←Finset.sum_div,div_self (ud z).ne']
   have uH:∀ z:I→ℝ,F z≤Fβ z∧Fβ z≤F z+log (Fintype.card I:ℝ)/β:=by
     intro z;obtain⟨x₀,_,hx₀⟩:=exists_mem_eq_sup' univ_nonempty (fun x=>A.mulVec z x);have q188:(0:ℝ)<(Fintype.card I:ℝ):=cast_pos.mpr Fintype.card_pos
     have h1:exp (β*F z)≤∑ x:I,exp (β*A.mulVec z x):=by
       dsimp[F];rw[hx₀]
       exact single_le_sum (f:=fun x=>exp (β*A.mulVec z x))
         (fun _ _=>(exp_pos _).le) (mem_univ x₀)
     have h2:∑ x:I,exp (β*A.mulVec z x)≤(Fintype.card I:ℝ)*exp (β*F z):=by
       calc ∑ x:I,exp (β*A.mulVec z x)
           ≤ ∑ _x:I,exp (β*F z):=sum_le_sum fun x _ =>
             exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_sup' (f:=A.mulVec z) (mem_univ x)) hβ.le)
         _=(Fintype.card I:ℝ)*exp (β*F z):=by simp
     constructor
     · have pc:=log_le_log (exp_pos _) h1;rw[log_exp] at pc;dsimp[Fβ]
       calc F z=β⁻¹*(β*F z):=by field_simp[hβ.ne']
         _≤β⁻¹*log (∑ x:I,exp (β*A.mulVec z x)):=
           mul_le_mul_of_nonneg_left pc (inv_nonneg.mpr hβ.le)
     · have pc:=log_le_log (ud z) h2;rw[log_mul q188.ne' (exp_pos _).ne',log_exp] at pc;dsimp[Fβ]
       calc β⁻¹*log (∑ x:I,exp (β*A.mulVec z x))
           ≤ β⁻¹*(log (Fintype.card I:ℝ)+β*F z):=mul_le_mul_of_nonneg_left pc (inv_nonneg.mpr hβ.le)
         _=F z+log (Fintype.card I:ℝ)/β:=by field_simp[hβ.ne'];ring
   have q140:∀ z:I→ℝ,∑ j:I,(gradFβ z j)^2≤R:=by
     intro z
     have vV:∀ j:I,(gradFβ z j)^2≤∑ x:I,wβ z x*(A x j)^2:=by
       intro j
       have h1:gradFβ z j=∑ x:I,sqrt (wβ z x)*(sqrt (wβ z x)*A x j):=by
         dsimp[gradFβ];refine sum_congr rfl fun x _=>?_;rw[←mul_assoc,Real.mul_self_sqrt (q57 z x)]
       have h2:∑ x:I,(sqrt (wβ z x))^2=1:=by
         simp_rw[sq_sqrt (q57 z _)];exact q322 z
       have h3:∑ x:I,(sqrt (wβ z x)*A x j)^2=∑ x:I,wβ z x*(A x j)^2:=by
         refine sum_congr rfl fun x _=>?_;rw[mul_pow,sq_sqrt (q57 z x)]
       have hcs3:|gradFβ z j|≤ sqrt (∑ x:I,wβ z x*(A x j)^2):=by
         rw[h1]
         calc |∑ x:I,sqrt (wβ z x)*(sqrt (wβ z x)*A x j)|
             ≤ ∑ x:I,|sqrt (wβ z x)*(sqrt (wβ z x)*A x j)| := abs_sum_le_sum_abs _ _
           _=∑ x:I,sqrt (wβ z x)*(sqrt (wβ z x)*|A x j|):=by
               refine sum_congr rfl fun x _=>?_;rw[abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
           _≤ sqrt (∑ x:I,(sqrt (wβ z x))^2) *
                 sqrt (∑ x:I,(sqrt (wβ z x)*|A x j|)^2):=
               Real.sum_mul_le_sqrt_mul_sqrt _ _ _
           _=sqrt (∑ x:I,wβ z x*(A x j)^2):=by
               rw[h2,Real.sqrt_one,one_mul];congr 1;refine sum_congr rfl fun x _=>?_;rw[mul_pow,sq_sqrt (q57 z x),sq_abs]
       have pv:=mul_self_le_mul_self (abs_nonneg _) hcs3;rw[←sq,sq_abs,Real.mul_self_sqrt (sum_nonneg fun x _=>mul_nonneg (q57 z x) (sq_nonneg _))] at pv;exact pv
     calc ∑ j:I,(gradFβ z j)^2
         ≤ ∑ j:I,∑ x:I,wβ z x*(A x j)^2:=sum_le_sum fun j _=>vV j
       _=∑ x:I,wβ z x*∑ j:I,(A x j)^2:=by rw[sum_comm];simp_rw[mul_sum]
       _≤∑ x:I,wβ z x*R:=sum_le_sum fun x _=>mul_le_mul_of_nonneg_left (hR x) (q57 z x)
       _=R:=by rw[←sum_mul,q322 z,one_mul]
   have uJ:Continuous (fun u:I→ℝ=>gradFβ u):=by
     refine continuous_pi fun j=>continuous_finsetSum _ fun x _=>?_;dsimp[wβ];refine Continuous.mul (Continuous.div ?_ ?_ fun u=>(ud u).ne') continuous_const
     · exact continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun k _=>by fun_prop))
     · exact continuous_finsetSum _ fun y _=>continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun k _=>by fun_prop))
   have hftc:∀ z z':I→ℝ,Fβ z - Fβ z'=∫ θ in (0:ℝ)..(pi/2),
           -(dotProduct (gradFβ (qX I θ (z,z')).1) (qX I θ (z,z')).2):=by
     intro z z'
     have q12:∀ θ:ℝ,HasDerivAt (fun s=>Fβ (qX I s (z,z')).1)
         (dotProduct (gradFβ (qX I θ (z,z')).1) (qX I θ (z,z')).2) θ:=by
       intro θ
       have hlin:∀ x:I,HasDerivAt (fun s=>A.mulVec (qX I s (z,z')).1 x)
           (A.mulVec (qX I θ (z,z')).2 x) θ:=by
         intro x
         have h1:(fun s=>A.mulVec (qX I s (z,z')).1 x) =
             fun s=>∑ j:I,A x j*(Real.cos s*z j+Real.sin s*z' j):=by
           funext s;simp[mulVec,dotProduct,qX]
         rw[h1];have ua:=HasDerivAt.fun_sum (u:=Finset.univ) fun j _=>(((Real.hasDerivAt_cos θ).mul_const (z j)).add ((Real.hasDerivAt_sin θ).mul_const (z' j))).const_mul (A x j);refine ua.congr_deriv ?_;simp only[mulVec,dotProduct,qX,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,neg_smul,Pi.neg_apply]
         refine sum_congr rfl fun j _=>by ring
       have pJ:∀ x:I,HasDerivAt (fun s=>exp (β*A.mulVec (qX I s (z,z')).1 x))
           (exp (β*A.mulVec (qX I θ (z,z')).1 x)*(β*A.mulVec (qX I θ (z,z')).2 x)) θ:=
         fun x=>((hlin x).const_mul β).exp
       have ua:=HasDerivAt.fun_sum (u:=Finset.univ) fun x _=>pJ x;have pc:=(ua.log (ud _).ne').const_mul β⁻¹;refine pc.congr_deriv ?_
       symm
       change ∑ j:I,(∑ x:I,(exp (β*(A.mulVec (qX I θ (z,z')).1 x)) /
           ∑ y:I,exp (β*(A.mulVec (qX I θ (z,z')).1 y)))*A x j) *
           (qX I θ (z,z')).2 j =
         β⁻¹*((∑ x:I,exp (β*(A.mulVec (qX I θ (z,z')).1 x))*(β*(A.mulVec (qX I θ (z,z')).2 x))) /
           ∑ y:I,exp (β*(A.mulVec (qX I θ (z,z')).1 y)))
       simp_rw[sum_mul];rw[sum_comm,Finset.sum_div,mul_sum];refine sum_congr rfl fun x _=>?_
       have q278:∑ j:I,exp (β*(A.mulVec (qX I θ (z,z')).1 x)) /
           (∑ y:I,exp (β*(A.mulVec (qX I θ (z,z')).1 y)))*A x j *
           (qX I θ (z,z')).2 j =
           (exp (β*(A.mulVec (qX I θ (z,z')).1 x)) /
             ∑ y:I,exp (β*(A.mulVec (qX I θ (z,z')).1 y))) *
           (A.mulVec (qX I θ (z,z')).2 x):=by
         change _=_*∑ j:I,A x j*(qX I θ (z,z')).2 j;rw[mul_sum]
         refine sum_congr rfl fun j _=>by ring
       rw[q278];field_simp[hβ.ne']
     have q10:Continuous fun θ=>dotProduct (gradFβ (qX I θ (z,z')).1) (qX I θ (z,z')).2:=by
       have hrot:Continuous fun θ=>qX I θ (z,z'):=by
         dsimp[qX]
         exact Continuous.prodMk (continuous_pi fun i=>by fun_prop) (continuous_pi fun i=>by fun_prop)
       refine continuous_finsetSum _ fun j _=>?_
       exact ((continuous_apply j).comp (uJ.comp (continuous_fst.comp hrot))).mul
         ((continuous_apply j).comp (continuous_snd.comp hrot))
     have q69:=integral_eq_sub_of_hasDerivAt (f:=fun s=>Fβ (qX I s (z,z')).1)
       (fun θ _=>q12 θ) (q10.intervalIntegrable 0 (pi/2))
     have h0:(qX I 0 (z,z')).1=z:=by ext i;simp[qX]
     have hpi:(qX I (pi/2) (z,z')).1=z':=by ext i;simp[qX]
     rw[h0,hpi] at q69;rw[intervalIntegral.integral_neg,q69];ring
   let μθ:Measure ℝ:=ofReal (2/pi)•volume.restrict (Set.Ioc 0 (pi/2))
   have hμθ_prob:IsProbabilityMeasure μθ:=by
     refine⟨?_⟩;dsimp[μθ]
     rw[Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,←ofReal_mul (by positivity)]
     have hpi:(2/pi)*(pi/2)=1:=by field_simp[Real.pi_ne_zero]
     rw[hpi,ofReal_one]
   have hjensen_θ:∀ z z':I→ℝ,ofReal (exp (t*(Fβ z - Fβ z')))≤∫⁻ θ,ofReal (exp (-(pi/2*t) *
           dotProduct (gradFβ (qX I θ (z,z')).1) (qX I θ (z,z')).2)) ∂μθ:=by
     intro z z';let g:ℝ→ℝ:=fun θ=>-(pi/2*t)*dotProduct (gradFβ (qX I θ (z,z')).1) (qX I θ (z,z')).2
     have q171:Continuous g:=by
       have hrot:Continuous fun θ=>qX I θ (z,z'):=by
         dsimp[qX]
         exact Continuous.prodMk (continuous_pi fun i=>by fun_prop) (continuous_pi fun i=>by fun_prop)
       exact continuous_const.mul (continuous_finsetSum _ fun j _=>((continuous_apply j).comp (uJ.comp (continuous_fst.comp hrot))).mul
           ((continuous_apply j).comp (continuous_snd.comp hrot)))
     have q457:Integrable g μθ:=by
       dsimp[μθ]
       refine (q171.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Set.Ioc_subset_Icc_self).smul_measure ofReal_ne_top
     have q47:Integrable (exp ∘ g) μθ:=by
       dsimp[μθ]
       refine ((continuous_exp.comp q171).continuousOn.integrableOn_compact isCompact_Icc
         |>.mono_set Set.Ioc_subset_Icc_self).smul_measure ofReal_ne_top
     have q465:∫ θ,g θ ∂μθ=t*(Fβ z - Fβ z'):=by
       dsimp[μθ]
       rw[integral_smul_measure,toReal_ofReal (by positivity),smul_eq_mul,←intervalIntegral.integral_of_le (by positivity:(0:ℝ)≤ pi/2),hftc z z']
       have vJ:(fun θ=>g θ)=fun θ=>(pi/2*t) *
           (-(dotProduct (gradFβ (qX I θ (z,z')).1) (qX I θ (z,z')).2)):=by
         funext θ;dsimp[g];ring
       rw[vJ,intervalIntegral.integral_const_mul];field_simp[Real.pi_ne_zero]
     have hj:=convexOn_exp.map_integral_le (μ:=μθ) continuous_exp.continuousOn isClosed_univ
       (Eventually.of_forall fun _=>Set.mem_univ _) q457 q47
     rw[q465] at hj;change ofReal (exp (t*(Fβ z - Fβ z')))≤∫⁻ θ,ofReal ((exp ∘ g) θ) ∂μθ
     rw[←ofReal_integral_eq_lintegral_ofReal q47
       (Eventually.of_forall fun _=>(exp_pos _).le)]
     exact ofReal_le_ofReal hj
   have q616:∫⁻ p:(I→ℝ) × (I→ℝ),ofReal (exp (t*(Fβ p.1 - Fβ p.2)))
       ∂((qu I).prod (qu I))≤ ofReal (exp (pi^2*t^2*R/8)):=by
     have q111:Measurable fun q:((I→ℝ) × (I→ℝ)) × ℝ=>ofReal (exp (-(pi/2*t) *
           dotProduct (gradFβ (qX I q.2 q.1).1) (qX I q.2 q.1).2)):=by
       have hrot:Continuous fun q:((I→ℝ) × (I→ℝ)) × ℝ=>qX I q.2 q.1:=by
         dsimp[qX]
         exact Continuous.prodMk
           (continuous_pi fun i=>((Real.continuous_cos.comp continuous_snd).mul
             ((continuous_apply i).comp (continuous_fst.comp continuous_fst))).add
             ((Real.continuous_sin.comp continuous_snd).mul
               ((continuous_apply i).comp (continuous_snd.comp continuous_fst))))
           (continuous_pi fun i=>(((Real.continuous_sin.comp continuous_snd).neg).mul
             ((continuous_apply i).comp (continuous_fst.comp continuous_fst))).add
             ((Real.continuous_cos.comp continuous_snd).mul
               ((continuous_apply i).comp (continuous_snd.comp continuous_fst))))
       refine continuous_ofReal.measurable.comp (continuous_exp.measurable.comp ?_)
       exact (continuous_const.mul (continuous_finsetSum _ fun j _=>((continuous_apply j).comp (uJ.comp (continuous_fst.comp hrot))).mul
           ((continuous_apply j).comp (continuous_snd.comp hrot)))).measurable
     have q177:Measurable fun p:(I→ℝ) × (I→ℝ) =>
         ofReal (exp (-(pi/2*t)*dotProduct (gradFβ p.1) p.2)):=
       (continuous_ofReal.comp (continuous_exp.comp (continuous_const.mul
         (continuous_finsetSum _ fun j _=>((continuous_apply j).comp (uJ.comp continuous_fst)).mul
             ((continuous_apply j).comp continuous_snd))))).measurable
     calc ∫⁻ p,ofReal (exp (t*(Fβ p.1 - Fβ p.2))) ∂((qu I).prod (qu I))
         ≤ ∫⁻ p,∫⁻ θ,ofReal (exp (-(pi/2*t)*dotProduct (gradFβ (qX I θ p).1) (qX I θ p).2)) ∂μθ
             ∂((qu I).prod (qu I)):=
           lintegral_mono fun p=>hjensen_θ p.1 p.2
       _=∫⁻ θ,∫⁻ p,ofReal (exp (-(pi/2*t) *
             dotProduct (gradFβ (qX I θ p).1) (qX I θ p).2))
             ∂((qu I).prod (qu I)) ∂μθ:=
           lintegral_lintegral_swap q111.aemeasurable
       _=∫⁻ _θ,∫⁻ p,ofReal (exp (-(pi/2*t) *
             dotProduct (gradFβ p.1) p.2)) ∂((qu I).prod (qu I)) ∂μθ:=
           lintegral_congr fun θ=>(jy I θ).lintegral_comp q177
       _=∫⁻ p,ofReal (exp (-(pi/2*t) *
             dotProduct (gradFβ p.1) p.2)) ∂((qu I).prod (qu I)):=by
           rw[lintegral_const,measure_univ,mul_one]
       _=∫⁻ u,∫⁻ w,ofReal (exp (-(pi/2*t) *
             dotProduct (gradFβ u) w)) ∂(qu I) ∂(qu I):=
           lintegral_prod _ q177.aemeasurable
       _≤∫⁻ _u,ofReal (exp (pi^2*t^2*R/8)) ∂(qu I):=by
           refine lintegral_mono fun u=>?_
           have vH:∀ w:I→ℝ,-(pi/2*t)*dotProduct (gradFβ u) w =
               dotProduct ((-(pi/2*t))•gradFβ u) w:=fun w=>by
             simp[dotProduct,mul_sum,mul_assoc]
           simp_rw[vH];rw[yO];refine ofReal_le_ofReal (exp_le_exp.mpr ?_)
           have pv:∑ j:I,((-(pi/2*t)•gradFβ u) j)^2 ≤
               (pi/2*t)^2*R:=by
             calc ∑ j:I,((-(pi/2*t)•gradFβ u) j)^2
                 = (pi/2*t)^2*∑ j:I,(gradFβ u j)^2:=by
                   simp only[Pi.smul_apply,smul_eq_mul,mul_pow,neg_sq,←mul_sum]
               _≤(pi/2*t)^2*R:=mul_le_mul_of_nonneg_left (q140 u) (sq_nonneg _)
           nlinarith
       _=ofReal (exp (pi^2*t^2*R/8)):=by
           rw[lintegral_const,measure_univ,mul_one]
   have q59:Integrable F (qu I):=by
     have vR:Integrable (fun z:I→ℝ=>∑ x:I,∑ j:I,|A x j| * |z j|) (qu I):=integrable_finsetSum _ fun x _=>integrable_finsetSum _ fun j _=>(yp j).const_mul _
     refine vR.mono' (Continuous.aestronglyMeasurable
       (EN.continuous_finset_sup' _ fun x _=>continuous_finsetSum _ fun j _=>by fun_prop))
       (Eventually.of_forall fun z=>?_)
     rw[norm_eq_abs];obtain⟨x₀,_,hx₀⟩:=exists_mem_eq_sup' univ_nonempty (fun x=>A.mulVec z x)
     change |Finset.univ.sup' univ_nonempty (fun x=>A.mulVec z x)|≤_
     rw[hx₀]
     calc |∑ j,A x₀ j*z j|
         ≤ ∑ j,|A x₀ j*z j| := abs_sum_le_sum_abs _ _
       _=∑ j,|A x₀ j| * |z j| := by simp_rw[abs_mul]
       _≤∑ x,∑ j,|A x j| * |z j| := single_le_sum (f:=fun x=>∑ j,|A x j| * |z j|)
           (fun x _=>sum_nonneg fun j _=>mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mem_univ x₀)
   have hFβ_cont:Continuous Fβ:=by
     dsimp[Fβ]
     exact continuous_const.mul (Continuous.log
       (continuous_finsetSum _ fun x _=>continuous_exp.comp (continuous_const.mul
         (continuous_finsetSum _ fun j _=>by fun_prop))) fun z=>(ud z).ne')
   have hFβ_int:Integrable Fβ (qu I):=by
     refine (q59.norm.add (integrable_const (|log (Fintype.card I:ℝ)/β|))).mono'
       hFβ_cont.aestronglyMeasurable (Eventually.of_forall fun z=>?_)
     have ⟨h1,h2⟩:=uH z;dsimp only[Pi.add_apply];rw[norm_eq_abs,norm_eq_abs,abs_le];constructor <;> linarith [le_abs_self (F z),neg_le_abs (F z),le_abs_self (log (Fintype.card I:ℝ)/β)]
   have hMβ_diff:M≤∫ z,Fβ z ∂(qu I) ∧
       ∫ z,Fβ z ∂(qu I)≤M+log (Fintype.card I:ℝ)/β:=by
     constructor
     · exact integral_mono q59 hFβ_int fun z=>(uH z).1
     · calc ∫ z,Fβ z ∂(qu I)
           ≤ ∫ z,(F z+log (Fintype.card I:ℝ)/β) ∂(qu I):=integral_mono hFβ_int (q59.add (integrable_const _)) fun z=>(uH z).2
         _=M+log (Fintype.card I:ℝ)/β:=by
             rw[integral_add q59 (integrable_const _),integral_const,probReal_univ,one_smul]
   have hexp_Fβ_int:∀ z:I→ℝ,Integrable (fun z'=>exp (t*(Fβ z - Fβ z'))) (qu I):=by
     intro z
     have q63:Integrable (fun z':I→ℝ=>exp (t*Fβ z+|t| * |log (Fintype.card I:ℝ)/β|) *
           ∑ x:I,(exp (|t| * A.mulVec z' x)+exp (-|t| * A.mulVec z' x))) (qu I):=by
       refine Integrable.const_mul (integrable_finsetSum _ fun x _=>?_) _
       have hp:Integrable (fun z'=>exp (|t| * A.mulVec z' x)) (qu I):=by
         convert zy (|t|•fun j=>A x j) using 1
         funext z';simp[mulVec,dotProduct,mul_sum,mul_assoc]
       have hn:Integrable (fun z'=>exp (-|t| * A.mulVec z' x)) (qu I):=by
         convert zy ((-|t|)•fun j=>A x j) using 1
         funext z';simp[mulVec,dotProduct,mul_sum,mul_assoc]
       exact hp.add hn
     refine q63.mono' (continuous_exp.comp (continuous_const.mul (continuous_const.sub hFβ_cont))).aestronglyMeasurable
       (Eventually.of_forall fun z'=>?_)
     rw[norm_eq_abs,abs_of_pos (exp_pos _)];have ⟨h1,h2⟩:=uH z';obtain⟨x₀,_,hx₀⟩:=exists_mem_eq_sup' univ_nonempty (fun x=>A.mulVec z' x)
     have habs:-t*Fβ z'≤ |t| * |F z'|+|t| * |log (Fintype.card I:ℝ)/β| := by
       have hFβ_abs:|Fβ z'|≤ |F z'|+|log (Fintype.card I:ℝ)/β| := by
         rw[abs_le];constructor <;>
           linarith [le_abs_self (F z'),neg_le_abs (F z'),le_abs_self (log (Fintype.card I:ℝ)/β)]
       calc -t*Fβ z'≤ |-t*Fβ z'| := le_abs_self _
         _=|t| * |Fβ z'| := by rw[abs_mul,abs_neg]
         _≤ |t| * (|F z'|+|log (Fintype.card I:ℝ)/β|):=
             mul_le_mul_of_nonneg_left hFβ_abs (abs_nonneg _)
         _=|t| * |F z'|+|t| * |log (Fintype.card I:ℝ)/β| := by ring
     have hFz':|F z'|=|A.mulVec z' x₀| := by dsimp[F];rw[hx₀]
     have q183:exp (|t| * |F z'|) ≤
         ∑ x:I,(exp (|t| * A.mulVec z' x)+exp (-|t| * A.mulVec z' x)):=by
       have h1':exp (|t| * |A.mulVec z' x₀|) ≤
           exp (|t| * A.mulVec z' x₀)+exp (-|t| * A.mulVec z' x₀):=by
         rcases le_total 0 (A.mulVec z' x₀) with hge | uR
         · rw[abs_of_nonneg hge];linarith [exp_pos (-|t| * A.mulVec z' x₀)]
         · rw[abs_of_nonpos uR,mul_neg,←neg_mul];linarith [exp_pos (|t| * A.mulVec z' x₀)]
       rw[hFz']
       exact h1'.trans (single_le_sum (f:=fun x=>exp (|t| * A.mulVec z' x)+exp (-|t| * A.mulVec z' x))
         (fun _ _=>add_nonneg (exp_pos _).le (exp_pos _).le) (mem_univ x₀))
     calc exp (t*(Fβ z - Fβ z'))
         = exp (t*Fβ z+(-t*Fβ z')):=by congr 1;ring
       _≤ exp (t*Fβ z+(|t| * |F z'|+|t| * |log (Fintype.card I:ℝ)/β|)):=
           exp_le_exp.mpr (by linarith)
       _=exp (t*Fβ z+|t| * |log (Fintype.card I:ℝ)/β|)*exp (|t| * |F z'|):=by
           rw[←exp_add];congr 1;ring
       _≤ exp (t*Fβ z+|t| * |log (Fintype.card I:ℝ)/β|) *
             ∑ x:I,(exp (|t| * A.mulVec z' x)+exp (-|t| * A.mulVec z' x)):=
           mul_le_mul_of_nonneg_left q183 (exp_pos _).le
   have hjensen_z':∀ z:I→ℝ,ofReal (exp (t*(Fβ z - ∫ z',Fβ z' ∂(qu I)))) ≤
         ∫⁻ z',ofReal (exp (t*(Fβ z - Fβ z'))) ∂(qu I):=by
     intro z;have q274:Integrable (fun z'=>t*(Fβ z - Fβ z')) (qu I):=((integrable_const (Fβ z)).sub hFβ_int).const_mul t
     have q366:∫ z',t*(Fβ z - Fβ z') ∂(qu I) =
         t*(Fβ z - ∫ z',Fβ z' ∂(qu I)):=by
       rw[integral_const_mul,integral_sub (integrable_const _) hFβ_int,integral_const,probReal_univ,one_smul]
     have hj:=convexOn_exp.map_integral_le (μ:=qu I) continuous_exp.continuousOn
       isClosed_univ (Eventually.of_forall fun _=>Set.mem_univ _) q274 (hexp_Fβ_int z)
     rw[q366] at hj
     rw[←ofReal_integral_eq_lintegral_ofReal (hexp_Fβ_int z)
       (Eventually.of_forall fun _=>(exp_pos _).le)]
     exact ofReal_le_ofReal hj
   have pA:0≤ log (Fintype.card I:ℝ)/β:=div_nonneg (log_nonneg (by exact_mod_cast Fintype.card_pos)) hβ.le
   calc ∫⁻ z,ofReal (exp (t*(F z - M))) ∂(qu I)
       ≤ ∫⁻ z,ofReal (exp (|t| * log (Fintype.card I:ℝ)/β)) *
           ofReal (exp (t*(Fβ z - ∫ z',Fβ z' ∂(qu I)))) ∂(qu I):=by
         refine lintegral_mono fun z=>?_;rw[←ofReal_mul (exp_pos _).le,←exp_add];refine ofReal_le_ofReal (exp_le_exp.mpr ?_);have ⟨h1,h2⟩:=uH z
         have q14:|(F z - M) - (Fβ z - ∫ z',Fβ z' ∂(qu I))| ≤
             log (Fintype.card I:ℝ)/β:=by
           rw[abs_le];constructor <;> linarith [hMβ_diff.1,hMβ_diff.2]
         have vJ:t*((F z - M) - (Fβ z - ∫ z',Fβ z' ∂(qu I))) ≤
             |t| * (log (Fintype.card I:ℝ)/β):=by
           calc t*((F z - M) - (Fβ z - ∫ z',Fβ z' ∂(qu I)))
               ≤ |t*((F z - M) - (Fβ z - ∫ z',Fβ z' ∂(qu I)))| := le_abs_self _
             _=|t| * |(F z - M) - (Fβ z - ∫ z',Fβ z' ∂(qu I))| := abs_mul _ _
             _≤ |t| * (log (Fintype.card I:ℝ)/β):=mul_le_mul_of_nonneg_left q14 (abs_nonneg _)
         have hring:|t| * (log (Fintype.card I:ℝ)/β) =
             |t| * log (Fintype.card I:ℝ)/β:=by ring
         linarith
     _=ofReal (exp (|t| * log (Fintype.card I:ℝ)/β)) *
           ∫⁻ z,ofReal (exp (t*(Fβ z - ∫ z',Fβ z' ∂(qu I)))) ∂(qu I):=
         lintegral_const_mul _ (by fun_prop)
     _≤ ofReal (exp (|t| * log (Fintype.card I:ℝ)/β)) *
           ∫⁻ z,∫⁻ z',ofReal (exp (t*(Fβ z - Fβ z'))) ∂(qu I) ∂(qu I):=by
         gcongr with z;exact hjensen_z' z
     _=ofReal (exp (|t| * log (Fintype.card I:ℝ)/β)) *
           ∫⁻ p,ofReal (exp (t*(Fβ p.1 - Fβ p.2))) ∂((qu I).prod (qu I)):=by
         rw[lintegral_prod _ (by
           exact (continuous_ofReal.comp (continuous_exp.comp
             (continuous_const.mul ((hFβ_cont.comp continuous_fst).sub (hFβ_cont.comp continuous_snd))))).measurable.aemeasurable)]
     _≤ ofReal (exp (|t| * log (Fintype.card I:ℝ)/β)) *
           ofReal (exp (pi^2*t^2*R/8)):=by
         gcongr
     _=ofReal (exp (|t| * log (Fintype.card I:ℝ)/β +
           pi^2*t^2*R/8)):=by
         rw[←ofReal_mul (exp_pos _).le,←exp_add]
 have uS:Tendsto (fun β:ℝ=>ofReal (exp (|t| * log (Fintype.card I:ℝ)/β+pi^2*t^2*R/8)))
     atTop (nhds (ofReal (exp (0+pi^2*t^2*R/8)))):=by
   refine continuous_ofReal.continuousAt.tendsto.comp
     (continuous_exp.continuousAt.tendsto.comp ?_)
   exact (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
 rw[zero_add] at uS
 exact ge_of_tendsto uS (Filter.eventually_atTop.mpr ⟨1,fun β hβ=>q539 β (by linarith)⟩)
end Pisier
namespace EN
variable {V:Type*} [Fintype V] [DecidableEq V]
lemma wm (N:EN V) (v₀:V) {α:ℝ} (hα:0≤α):N.qv v₀ {η | N.zg v₀+α≤N.zC v₀ η} ≤
     ofReal (exp (-2*α^2/(pi^2*N.qV v₀))):=by
 have:Nonempty {x:V // x≠v₀}:=by
   obtain⟨w,hw⟩:=N.zj v₀;exact⟨⟨w,hw⟩⟩
 have q7:0<N.qV v₀:=N.yx v₀
 have pu:∀ x:{x:V // x≠v₀},∑ j,(N.qF v₀ x j)^2≤N.qV v₀:=by
   intro x;have pv:=congrFun (congrFun (zu (N.qD v₀) (N.yw v₀)) x) x
   have h1:∑ j,(N.qF v₀ x j)^2=N.qD v₀ x x:=by
     simpa[qF,mul_apply,sq] using pv
   rw[h1];exact N.zR v₀ x
 let t:ℝ:=4*α/(pi^2*N.qV v₀)
 have ht:0≤ t:=by positivity
 have uu:MeasurableSet {η | N.zg v₀+α≤N.zC v₀ η}:=measurableSet_le measurable_const
     (Continuous.measurable (continuous_finset_sup' _ fun x _=>continuous_apply x))
 have pW:=jm (N.qF v₀) pu t
 have q224:(fun z=>Finset.univ.sup' univ_nonempty (fun x=>(N.qF v₀).mulVec z x)) =
     fun z=>N.zC v₀ ((N.qF v₀).mulVec z):=rfl
 have pS:(∫ z,N.zC v₀ ((N.qF v₀).mulVec z) ∂(qu {x:V // x≠v₀})) =
     N.zg v₀:=(N.we v₀).symm
 dsimp only at pW;rw[q224,pS] at pW;unfold qv
 rw[map_apply (by fun_prop) uu]
 have vX:ofReal (exp (t*α))*qu {x:V // x≠v₀} ((fun z=>(N.qF v₀).mulVec z) ⁻¹'
       {η | N.zg v₀+α≤N.zC v₀ η}) ≤
     ∫⁻ z,ofReal (exp (t*(N.zC v₀ ((N.qF v₀).mulVec z) - N.zg v₀)))
       ∂(qu {x:V // x≠v₀}):=by
   calc ofReal (exp (t*α))*_
       = ∫⁻ _ in _,ofReal (exp (t*α)) ∂(qu {x:V // x≠v₀}):=(setLIntegral_const _ _).symm
     _≤∫⁻ z in _,ofReal (exp (t*(N.zC v₀ ((N.qF v₀).mulVec z) - N.zg v₀)))
           ∂(qu {x:V // x≠v₀}):=by
         refine setLIntegral_mono_ae (by
           have q10:Continuous fun z:{x:V // x≠v₀}→ℝ =>
               ofReal (exp (t*(N.zC v₀ ((N.qF v₀).mulVec z) - N.zg v₀))):=by
             refine continuous_ofReal.comp (continuous_exp.comp (continuous_const.mul ?_));refine (continuous_finset_sup' _ fun x _=>?_).sub continuous_const;change Continuous fun z:{x:V // x≠v₀}→ℝ=>∑ j,N.qF v₀ x j*z j;fun_prop
           exact q10.measurable.aemeasurable) (Eventually.of_forall fun z hz=>?_)
         exact ofReal_le_ofReal (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by
           simp only[mem_preimage,mem_ofPred_eq] at hz;linarith) ht))
     _≤_:=setLIntegral_le_lintegral _ _
 have vR:=vX.trans pW;have vI:ofReal (exp (t*α))≠0:=(ofReal_pos.mpr (exp_pos _)).ne'
 calc qu {x:V // x≠v₀} _
     = (ofReal (exp (t*α)))⁻¹*(ofReal (exp (t*α))*qu {x:V // x≠v₀} _):=by
       rw[←mul_assoc,inv_mul_cancel vI ofReal_ne_top,one_mul]
   _≤(ofReal (exp (t*α)))⁻¹*ofReal (exp (pi^2*t^2*N.qV v₀/8)):=by
       gcongr
   _=ofReal (exp (-2*α^2/(pi^2*N.qV v₀))):=by
       rw[←ofReal_inv_of_pos (exp_pos _),←ofReal_mul (inv_nonneg.mpr (exp_pos _).le),←exp_neg,←exp_add];congr 2;dsimp[t];have hpi:pi≠0:=Real.pi_ne_zero;field_simp[hpi,q7.ne'];ring
lemma kT (N:EN V) (v₀:V) {α:ℝ} (hα:0≤α):N.qv v₀ {η | N.zC v₀ η≤N.zg v₀ - α} ≤
     ofReal (exp (-2*α^2/(pi^2*N.qV v₀))):=by
 have:Nonempty {x:V // x≠v₀}:=by
   obtain⟨w,hw⟩:=N.zj v₀;exact⟨⟨w,hw⟩⟩
 have q7:0<N.qV v₀:=N.yx v₀
 have pu:∀ x:{x:V // x≠v₀},∑ j,(N.qF v₀ x j)^2≤N.qV v₀:=by
   intro x;have pv:=congrFun (congrFun (zu (N.qD v₀) (N.yw v₀)) x) x
   have h1:∑ j,(N.qF v₀ x j)^2=N.qD v₀ x x:=by
     simpa[qF,mul_apply,sq] using pv
   rw[h1];exact N.zR v₀ x
 let t:ℝ:=4*α/(pi^2*N.qV v₀)
 have ht:0≤ t:=by positivity
 have uu:MeasurableSet {η | N.zC v₀ η≤N.zg v₀ - α}:=measurableSet_le (Continuous.measurable (continuous_finset_sup' _ fun x _=>continuous_apply x))
     measurable_const
 have pW:=jm (N.qF v₀) pu (-t)
 have q224:(fun z=>Finset.univ.sup' univ_nonempty (fun x=>(N.qF v₀).mulVec z x)) =
     fun z=>N.zC v₀ ((N.qF v₀).mulVec z):=rfl
 have pS:(∫ z,N.zC v₀ ((N.qF v₀).mulVec z) ∂(qu {x:V // x≠v₀})) =
     N.zg v₀:=(N.we v₀).symm
 dsimp only at pW;rw[q224,pS,neg_sq] at pW;unfold qv
 rw[map_apply (by fun_prop) uu]
 have vX:ofReal (exp (t*α))*qu {x:V // x≠v₀} ((fun z=>(N.qF v₀).mulVec z) ⁻¹'
       {η | N.zC v₀ η≤N.zg v₀ - α}) ≤
     ∫⁻ z,ofReal (exp ((-t)*(N.zC v₀ ((N.qF v₀).mulVec z) - N.zg v₀)))
       ∂(qu {x:V // x≠v₀}):=by
   calc ofReal (exp (t*α))*_
       = ∫⁻ _ in _,ofReal (exp (t*α)) ∂(qu {x:V // x≠v₀}):=(setLIntegral_const _ _).symm
     _≤∫⁻ z in _,ofReal (exp ((-t)*(N.zC v₀ ((N.qF v₀).mulVec z) - N.zg v₀)))
           ∂(qu {x:V // x≠v₀}):=by
         refine setLIntegral_mono_ae (by
           have q10:Continuous fun z:{x:V // x≠v₀}→ℝ =>
               ofReal (exp ((-t)*(N.zC v₀ ((N.qF v₀).mulVec z) - N.zg v₀))):=by
             refine continuous_ofReal.comp (continuous_exp.comp (continuous_const.mul ?_));refine (continuous_finset_sup' _ fun x _=>?_).sub continuous_const;change Continuous fun z:{x:V // x≠v₀}→ℝ=>∑ j,N.qF v₀ x j*z j;fun_prop
           exact q10.measurable.aemeasurable) (Eventually.of_forall fun z hz=>?_)
         refine ofReal_le_ofReal (exp_le_exp.mpr ?_);simp only[mem_preimage,mem_ofPred_eq] at hz;nlinarith
     _≤_:=setLIntegral_le_lintegral _ _
 have vR:=vX.trans pW;have vI:ofReal (exp (t*α))≠0:=(ofReal_pos.mpr (exp_pos _)).ne'
 calc qu {x:V // x≠v₀} _
     = (ofReal (exp (t*α)))⁻¹*(ofReal (exp (t*α))*qu {x:V // x≠v₀} _):=by
       rw[←mul_assoc,inv_mul_cancel vI ofReal_ne_top,one_mul]
   _≤(ofReal (exp (t*α)))⁻¹*ofReal (exp (pi^2*t^2*N.qV v₀/8)):=by
       gcongr
   _=ofReal (exp (-2*α^2/(pi^2*N.qV v₀))):=by
       rw[←ofReal_inv_of_pos (exp_pos _),←ofReal_mul (inv_nonneg.mpr (exp_pos _).le),←exp_neg,←exp_add];congr 2;dsimp[t];have hpi:pi≠0:=Real.pi_ne_zero;field_simp[hpi,q7.ne'];ring
lemma kU (N:EN V) (v₀:V) {α:ℝ} (hα:0≤α):N.qv v₀ {η | -N.zg v₀+α≤N.ka v₀ η} ≤
   ofReal (exp (-2*α^2/(pi^2*N.qV v₀))):=by
 have ut:{η:{x:V // x≠v₀}→ℝ | -N.zg v₀+α≤N.ka v₀ η} =
   (fun η=>-η) ⁻¹' {η | N.zC v₀ η≤N.zg v₀ - α}:=by
  ext η;simp only[mem_ofPred_eq,mem_preimage,N.kb];constructor <;> intro h <;> linarith
 have uu:MeasurableSet {η | N.zC v₀ η≤N.zg v₀ - α}:=measurableSet_le (Continuous.measurable (continuous_finset_sup' _ fun x _=>continuous_apply x))
   measurable_const
 rw[ut,←map_apply measurable_neg uu,N.ja];exact N.kT v₀ hα
lemma wn (N:EN V) (v₀:V) {α:ℝ} (hα:0≤α):N.qv v₀ {η | N.ka v₀ η≤ -N.zg v₀ - α} ≤
   ofReal (exp (-2*α^2/(pi^2*N.qV v₀))):=by
 have ut:{η:{x:V // x≠v₀}→ℝ | N.ka v₀ η≤ -N.zg v₀ - α} =
   (fun η=>-η) ⁻¹' {η | N.zg v₀+α≤N.zC v₀ η}:=by
  ext η;simp only[mem_ofPred_eq,mem_preimage,N.kb];constructor <;> intro h <;> linarith
 have uu:MeasurableSet {η | N.zg v₀+α≤N.zC v₀ η}:=measurableSet_le measurable_const
   (Continuous.measurable (continuous_finset_sup' _ fun x _=>continuous_apply x))
 rw[ut,←map_apply measurable_neg uu,N.ja];exact N.wm v₀ hα
lemma jZ (N:EN V) (v₀:V) (x:{x:V // x≠v₀}) :
  (N.qB v₀).mulVec (fun _=>(1:ℝ)) x=N.qa x.1 v₀:=by
 rw[N.zh v₀ (fun _=>1) x];simp only[qo,dif_neg x.2];rw[sum_eq_single v₀]
 ·simp[N.qc]
 ·intro y _ hyv;simp[hyv]
 ·intro hv;exact absurd (mem_univ v₀) hv
lemma ww (N:EN V) (v₀:V) (lam:{x:V // x≠v₀}→ℝ) (vM:∀ x,0≤ lam x) :
   let L:=N.qB v₀;let D:=diagonal lam;let M:=L+D;let ones:{x:V // x≠v₀}→ℝ:=fun _=>1
   dotProduct ones ((D - D*M⁻¹*D).mulVec ones)=N.qg v₀ - dotProduct (fun x:{x:V // x≠v₀}=>N.qa v₀ x.1)
       (M⁻¹.mulVec (fun x:{x:V // x≠v₀}=>N.qa x.1 v₀)):=by
 intro L D M ones;have q60:M.PosDef:=N.zH v₀ lam vM;have q132:M⁻¹*M=1:=nonsing_inv_mul M (isUnit_iff_ne_zero.mpr q60.det_pos.ne');have q91:M*M⁻¹=1:=mul_nonsing_inv M (isUnit_iff_ne_zero.mpr q60.det_pos.ne')
 have hD:D=M - L:=by dsimp[M];abel
 have hmat:D - D*M⁻¹*D=L - L*M⁻¹*L:=by
   calc D - D*M⁻¹*D
       = (M - L) - (M - L)*M⁻¹*(M - L):=by rw[hD]
     _=(M - L) - (M*M⁻¹*M - M*M⁻¹*L - L*M⁻¹*M+L*M⁻¹*L):=by
         noncomm_ring
     _=(M - L) - (1*M - 1*L - L*1+L*M⁻¹*L):=by
         rw[q91,Matrix.mul_assoc L M⁻¹ M,q132]
     _=L - L*M⁻¹*L:=by simp;abel
 rw[hmat,sub_mulVec,dotProduct_sub];have hL1:L.mulVec ones=fun x=>N.qa x.1 v₀:=funext (N.jZ v₀)
 have h1L1:dotProduct ones (L.mulVec ones)=N.qg v₀:=by
   rw[hL1];simp only[dotProduct,ones,one_mul];rw[zI v₀ (fun u=>N.qa u v₀) (N.qd v₀)];unfold qg;exact sum_congr rfl fun u _=>N.qc u v₀
 have q427:dotProduct ones ((L*M⁻¹*L).mulVec ones)=dotProduct (fun x:{x:V // x≠v₀}=>N.qa v₀ x.1)
       (M⁻¹.mulVec (fun x:{x:V // x≠v₀}=>N.qa x.1 v₀)):=by
   have hLt:Lᵀ=L:=(N.wk v₀).eq;rw[Matrix.mul_assoc,←mulVec_mulVec,←mulVec_mulVec,hL1,dotProduct_mulVec,←mulVec_transpose,hLt,hL1];congr 1;funext x;exact N.qc x.1 v₀
 rw[h1L1,q427]
lemma wh (N:EN V) (v₀:V) (s:ℝ) (lam:{x:V // x≠v₀}→ℝ) (vM:∀ x,0≤ lam x):∫⁻ η,ofReal (exp (-(1/2:ℝ)*∑ x,lam x*(η x+s)^2)) ∂(N.qv v₀)=ofReal (sqrt ((N.qB v₀).det/(N.qB v₀+diagonal lam).det)*exp (-(1/2:ℝ)*s^2*(N.qg v₀ - dotProduct (fun x:{x:V // x≠v₀}=>N.qa v₀ x.1) ((N.qB v₀+diagonal lam)⁻¹.mulVec
             (fun x:{x:V // x≠v₀}=>N.qa x.1 v₀))))):=by
 let I:={x:V // x≠v₀}
 let L:=N.qB v₀;let D:=diagonal lam;let M:=L+D;let A:=N.qF v₀;have hLpd:L.PosDef:=N.yP v₀;have q60:M.PosDef:=N.zH v₀ lam vM;have q40:0<L.det:=hLpd.det_pos;have q41:0<M.det:=q60.det_pos;let B:=zW M⁻¹ q60.inv;have q519:A*Aᵀ=L⁻¹:=zu (N.qD v₀) (N.yw v₀);have q521:B*Bᵀ=M⁻¹:=zu M⁻¹ q60.inv
 have q520:|A.det|=(sqrt L.det)⁻¹:=by
   dsimp[A,qF];rw[wZ (N.qD v₀) (N.yw v₀)];change sqrt L⁻¹.det=(sqrt L.det)⁻¹;rw[Matrix.det_nonsing_inv,Ring.inverse_eq_inv',Real.sqrt_inv]
 have q522:|B.det|=(sqrt M.det)⁻¹:=by
   rw[wZ M⁻¹ q60.inv,Matrix.det_nonsing_inv,Ring.inverse_eq_inv',Real.sqrt_inv]
 have q130:∀ z:I→ℝ,dotProduct (A.mulVec z) (L.mulVec (A.mulVec z))=∑ i:I,(z i)^2:=by
   intro z
   have q17:Aᵀ*L*A=1:=by
     have h1:A*(Aᵀ*L)=1:=by
       rw[←Matrix.mul_assoc,q519,nonsing_inv_mul L (isUnit_iff_ne_zero.mpr q40.ne')]
     have h2:Aᵀ*L=A⁻¹:=Matrix.inv_eq_right_inv h1 |>.symm
     rw[h2,nonsing_inv_mul A (isUnit_iff_ne_zero.mpr (zS _ _))]
   calc dotProduct (A.mulVec z) (L.mulVec (A.mulVec z))
       = dotProduct z ((Aᵀ*L*A).mulVec z):=by
         rw[dotProduct_comm,dotProduct_mulVec,←mulVec_transpose,dotProduct_comm,mulVec_mulVec,mulVec_mulVec]
     _=dotProduct z z:=by rw[q17,one_mulVec]
     _=∑ i:I,(z i)^2:=by simp[dotProduct,sq]
 have q131:∀ z:I→ℝ,dotProduct (B.mulVec z) (M.mulVec (B.mulVec z))=∑ i:I,(z i)^2:=by
   intro z
   have q17:Bᵀ*M*B=1:=by
     have h1:B*(Bᵀ*M)=1:=by
       rw[←Matrix.mul_assoc,q521,nonsing_inv_mul M (isUnit_iff_ne_zero.mpr q41.ne')]
     have h2:Bᵀ*M=B⁻¹:=Matrix.inv_eq_right_inv h1 |>.symm
     rw[h2,nonsing_inv_mul B (isUnit_iff_ne_zero.mpr (zS _ _))]
   calc dotProduct (B.mulVec z) (M.mulVec (B.mulVec z))
       = dotProduct z ((Bᵀ*M*B).mulVec z):=by
         rw[dotProduct_comm,dotProduct_mulVec,←mulVec_transpose,dotProduct_comm,mulVec_mulVec,mulVec_mulVec]
     _=dotProduct z z:=by rw[q17,one_mulVec]
     _=∑ i:I,(z i)^2:=by simp[dotProduct,sq]
 let Z0:ℝ:=(√(2*pi))⁻¹^Fintype.card I
 have q613:0<Z0:=by positivity
 have q52:∀ z:I→ℝ,
     (∏ i:I,gaussianPDF 0 1 (z i))=ofReal (Z0*exp (-(1/2:ℝ)*∑ i:I,(z i)^2)):=by
   intro z;simp only[gaussianPDF_def,gaussianPDFReal_def,sub_zero,NNReal.coe_one,mul_one]
   rw[←ofReal_prod_of_nonneg fun _ _=>by positivity,prod_mul_distrib,Finset.prod_const,card_univ,←Real.exp_sum]
   congr 1;congr 1;congr 1
   rw[mul_sum];refine sum_congr rfl fun i _=>by ring
 let ones:I→ℝ:=fun _=>1;let c:I→ℝ:=M⁻¹.mulVec (D.mulVec (s•ones))
 let Q:ℝ:=N.qg v₀ - dotProduct (fun x:I=>N.qa v₀ x.1)
   (M⁻¹.mulVec (fun x:I=>N.qa x.1 v₀))
 have q394:∀ η:I→ℝ,dotProduct η (L.mulVec η)+∑ x:I,lam x*(η x+s)^2 =
     dotProduct (η+c) (M.mulVec (η+c))+s^2*Q:=by
   intro η;have q437:Mᵀ=M:=q60.isHermitian.eq
   have hMc:M.mulVec c=D.mulVec (s•ones):=by
     dsimp[c];rw[mulVec_mulVec,mul_nonsing_inv M (isUnit_iff_ne_zero.mpr q41.ne'),one_mulVec]
   have q384:∑ x:I,lam x*(η x+s)^2=dotProduct η (D.mulVec η)+2*dotProduct η (D.mulVec (s•ones)) +
         s^2*dotProduct ones (D.mulVec ones):=by
     simp only[D,mulVec_diagonal,dotProduct,ones,Pi.smul_apply,smul_eq_mul,mul_one,mul_sum,←sum_add_distrib]
     refine sum_congr rfl fun x _=>by ring
   have hcMc:dotProduct c (M.mulVec c)=s^2*dotProduct ones ((D*M⁻¹*D).mulVec ones):=by
     have q431:Dᵀ=D:=Matrix.diagonal_transpose lam;have q439:M⁻¹ᵀ=M⁻¹:=q60.inv.isHermitian.eq;rw[hMc];dsimp[c];rw[dotProduct_comm,dotProduct_mulVec,←mulVec_transpose,q439,mulVec_mulVec,dotProduct_mulVec,←mulVec_transpose,q431,mulVec_mulVec,Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,dotProduct_comm,←Matrix.mul_assoc];ring
   have q159:dotProduct c (M.mulVec η)=dotProduct η (M.mulVec c):=by
     rw[dotProduct_mulVec,←mulVec_transpose,q437,dotProduct_comm]
   have hQ:Q=dotProduct ones ((D - D*M⁻¹*D).mulVec ones):=(N.ww v₀ lam vM).symm;rw[hQ,sub_mulVec,dotProduct_sub];rw[Matrix.mulVec_add,dotProduct_add,add_dotProduct,add_dotProduct,q159,hcMc,hMc,q384]
   have hML:dotProduct η (M.mulVec η)=dotProduct η (L.mulVec η)+dotProduct η (D.mulVec η):=by
     dsimp[M];rw[add_mulVec,dotProduct_add]
   linarith
 have q98:∀(P:Matrix I I ℝ) (hP:P.det≠0) (g:(I→ℝ)→E0),Measurable g →
     ∫⁻ z:I→ℝ,g (P.mulVec z) ∂volume=ofReal |P.det|⁻¹*∫⁻ η:I→ℝ,g η ∂volume:=by
   intro P hP g hg
   have h1:∫⁻ z,g (P.mulVec z) ∂volume=∫⁻ η,g η ∂(volume.map (Matrix.toLin' P)):=(lintegral_map hg (by fun_prop)).symm
   have hdet:LinearMap.det (Matrix.toLin' P)≠0:=by rwa [LinearMap.det_toLin']
   rw[h1,Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,LinearMap.det_toLin',abs_inv,lintegral_smul_measure,smul_eq_mul]
 have q298:∫⁻ z:I→ℝ,ofReal (Z0*exp (-(1/2:ℝ)*∑ i:I,(z i)^2)) ∂volume=1:=by
   simp_rw[←q52];have h:=measure_univ (μ:=qu I)
   rw[yV I,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
   exact h
 have uI:Measurable (fun z:I→ℝ=>∏ i:I,gaussianPDF 0 1 (z i)):=Finset.measurable_prod _ fun i _=>(measurable_gaussianPDF 0 1).comp (measurable_pi_apply i);unfold qv
 rw[lintegral_map (by fun_prop) (by fun_prop),yV I,lintegral_withDensity_eq_lintegral_mul volume uI (by fun_prop)]
 simp only[Pi.mul_apply];simp_rw[q52]
 have uX:∀ z:I→ℝ,ofReal (Z0*exp (-(1/2:ℝ)*∑ i:I,(z i)^2))*ofReal (exp (-(1/2:ℝ)*∑ x:I,lam x*(A.mulVec z x+s)^2))=ofReal (Z0*exp (-(1/2:ℝ) *
       (dotProduct (A.mulVec z) (L.mulVec (A.mulVec z))+∑ x:I,lam x*(A.mulVec z x+s)^2))):=by
   intro z
   rw[←ofReal_mul (by positivity),mul_assoc,←exp_add,q130 z]
   congr 1;congr 1;congr 1;ring
 rw[lintegral_congr uX]
 rw[q98 A (zS _ _)
   (fun η=>ofReal (Z0*exp (-(1/2:ℝ)*(dotProduct η (L.mulVec η)+∑ x:I,lam x*(η x+s)^2)))) (by fun_prop)]
 simp_rw[q394]
 have pV:∀ η:I→ℝ,ofReal (Z0*exp (-(1/2:ℝ)*(dotProduct (η+c) (M.mulVec (η+c))+s^2*Q)))=ofReal (exp (-(1/2:ℝ)*s^2*Q)) *
       ofReal (Z0*exp (-(1/2:ℝ)*dotProduct (η+c) (M.mulVec (η+c)))):=by
   intro η;rw[←ofReal_mul (exp_pos _).le];congr 1;rw[←mul_assoc,mul_comm (exp _),mul_assoc,←exp_add];congr 2;ring
 rw[lintegral_congr pV,lintegral_const_mul _ (by fun_prop)]
 have q496:∫⁻ η:I→ℝ,ofReal (Z0*exp (-(1/2:ℝ)*dotProduct (η+c) (M.mulVec (η+c)))) ∂volume =
     ∫⁻ η:I→ℝ,ofReal (Z0*exp (-(1/2:ℝ)*dotProduct η (M.mulVec η))) ∂volume:=by
   have h:=lintegral_sub_right_eq_self (μ:=(volume:Measure (I→ℝ)))
     (fun η=>ofReal (Z0*exp (-(1/2:ℝ)*dotProduct η (M.mulVec η)))) (-c)
   simpa[sub_neg_eq_add] using h
 rw[q496]
 have q523:∫⁻ η:I→ℝ,ofReal (Z0*exp (-(1/2:ℝ)*dotProduct η (M.mulVec η))) ∂volume =
     ofReal |B.det| := by
   have hc:=q98 B (zS _ _)
     (fun η=>ofReal (Z0*exp (-(1/2:ℝ)*dotProduct η (M.mulVec η)))) (by fun_prop)
   simp_rw[q131] at hc;rw[q298] at hc
   have vI:ofReal |B.det|⁻¹≠0:=(ofReal_pos.mpr (inv_pos.mpr (abs_pos.mpr (zS _ _)))).ne'
   calc ∫⁻ η,ofReal (Z0*exp (-(1/2:ℝ)*dotProduct η (M.mulVec η))) ∂volume
       = ofReal |B.det| * (ofReal |B.det|⁻¹ *
           ∫⁻ η,ofReal (Z0*exp (-(1/2:ℝ)*dotProduct η (M.mulVec η))) ∂volume):=by
         rw[←mul_assoc,←ofReal_mul (abs_nonneg _),mul_inv_cancel₀ (abs_pos.mpr (zS _ _)).ne',ofReal_one,one_mul]
     _=ofReal |B.det| * 1:=by rw[←hc]
     _=ofReal |B.det| := mul_one _
 rw[q523,q520,q522,inv_inv,←mul_assoc,mul_comm (ofReal (sqrt L.det)),mul_assoc,←ofReal_mul (sqrt_nonneg _),←ofReal_mul (exp_pos _).le];congr 1;rw[Real.sqrt_div q40.le];ring
end EN
section LaplaceUniqueness
variable {I:Type*} [Fintype I] [DecidableEq I]
lemma kc {μ ν:Measure (I→ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ:μ {x:I→ℝ | ∀ i:I,0≤ x i}ᶜ=0) (hν:ν {x:I→ℝ | ∀ i:I,0≤ x i}ᶜ=0) (hlap:∀ lam:I→ℝ,(∀ i,0≤ lam i)→∫⁻ x,ofReal (exp (-(∑ i:I,lam i*x i))) ∂μ=∫⁻ x,ofReal (exp (-(∑ i:I,lam i*x i))) ∂ν) :
   μ=ν:=by
 let K:=I→Icc (0:ℝ) 1;let Φ:(I→ℝ)→K:=fun x i=>⟨max 0 (min 1 (exp (-x i))),le_max_left 0 _,max_le zero_le_one (min_le_left 1 _)⟩;let Ψ:K→(I→ℝ):=fun y i=>-log (y i:ℝ)
 have hΦ_cont:Continuous Φ:=continuous_pi fun i=>Continuous.subtype_mk
     (continuous_const.max (continuous_const.min (continuous_exp.comp (continuous_apply i).neg))) _
 have hΨ_meas:Measurable Ψ:=measurable_pi_lambda _ fun i=>(Real.measurable_log.comp (measurable_subtype_coe.comp (measurable_pi_apply i))).neg
 have hΦ_on:∀ x:I→ℝ,(∀ i,0≤ x i)→∀ i,(Φ x i:ℝ)=exp (-x i):=by
   intro x hx i
   have uR:exp (-x i)≤1:=Real.exp_le_one_iff.mpr (by linarith [hx i])
   have hge:0≤ exp (-x i):=(exp_pos _).le;simp[Φ,min_eq_right uR,max_eq_right hge]
 have hΨΦ:∀ x:I→ℝ,(∀ i,0≤ x i)→Ψ (Φ x)=x:=by
   intro x hx;funext i;dsimp[Ψ];rw[hΦ_on x hx i,log_exp,neg_neg]
 let μK:Measure K:=μ.map Φ;let νK:Measure K:=ν.map Φ;have:IsProbabilityMeasure μK:=isProbabilityMeasure_map hΦ_cont.measurable.aemeasurable;have:IsProbabilityMeasure νK:=isProbabilityMeasure_map hΦ_cont.measurable.aemeasurable
 have q470:∀ α:I→ℕ,
     ∫ y:K,(∏ i:I,(y i:ℝ)^(α i)) ∂μK=∫ y:K,(∏ i:I,(y i:ℝ)^(α i)) ∂νK:=by
   intro α;have vP:Continuous (fun y:K=>∏ i:I,(y i:ℝ)^(α i)):=continuous_finsetProd _ fun i _=>(continuous_subtype_val.comp (continuous_apply i)).pow _;have q410:∀ y:K,0≤∏ i:I,(y i:ℝ)^(α i):=fun y=>prod_nonneg fun i _=>pow_nonneg (y i).2.1 _
   have hlin:∫⁻ y:K,ofReal (∏ i:I,(y i:ℝ)^(α i)) ∂μK =
       ∫⁻ y:K,ofReal (∏ i:I,(y i:ℝ)^(α i)) ∂νK:=by
     dsimp only[μK,νK]
     rw[lintegral_map (f:=fun y:K=>ofReal (∏ i:I,(y i:ℝ)^(α i)))
         (continuous_ofReal.measurable.comp vP.measurable) hΦ_cont.measurable,
       lintegral_map (f:=fun y:K=>ofReal (∏ i:I,(y i:ℝ)^(α i)))
         (continuous_ofReal.measurable.comp vP.measurable) hΦ_cont.measurable]
     have q232:∀ {ρ:Measure (I→ℝ)},ρ {x | ∀ i,0≤ x i}ᶜ=0→∫⁻ x,ofReal (∏ i:I,(Φ x i:ℝ)^(α i)) ∂ρ =
         ∫⁻ x,ofReal (exp (-(∑ i:I,(α i:ℝ)*x i))) ∂ρ:=by
       intro ρ hρ;refine lintegral_congr_ae ?_
       filter_upwards [ae_iff.mpr hρ] with x hx
       have pp:∏ i:I,(Φ x i:ℝ)^(α i)=exp (-(∑ i:I,(α i:ℝ)*x i)):=by
         simp_rw[hΦ_on x hx,←exp_nat_mul,←Real.exp_sum,←sum_neg_distrib]
         congr 1;refine sum_congr rfl fun i _=>by ring
       rw[pp]
     rw[q232 hμ,q232 hν];exact hlap (fun i=>(α i:ℝ)) (fun i=>cast_nonneg _)
   rw[integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall q410) vP.aestronglyMeasurable,integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall q410) vP.aestronglyMeasurable,hlin]
 let coord:I→C(K,ℝ):=fun i=>⟨fun y=>(y i:ℝ),continuous_subtype_val.comp (continuous_apply i)⟩;let A:Subalgebra ℝ C(K,ℝ):=Algebra.adjoin ℝ (Set.range coord)
 have hsep:A.SeparatesPoints:=by
   intro y₁ y₂ vA
   have ⟨i,hi⟩:∃ i:I,(y₁ i:ℝ)≠(y₂ i:ℝ):=by
     by_contra uW;push Not at uW
     exact vA (funext fun i=>ext (uW i))
   exact⟨coord i,⟨coord i,Algebra.subset_adjoin ⟨i,rfl⟩,rfl⟩,hi⟩
 have q517:∀ f∈A,∫ y,f y ∂μK=∫ y,f y ∂νK:=by
   let monom:(I→ℕ)→C(K,ℝ):=fun α=>⟨fun y=>∏ i:I,(y i:ℝ)^(α i),continuous_finsetProd _ fun i _=>(continuous_subtype_val.comp (continuous_apply i)).pow _⟩;let Msub:Submodule ℝ C(K,ℝ):=Submodule.span ℝ (Set.range monom)
   have q228:∀ f∈Msub,∫ y,f y ∂μK=∫ y,f y ∂νK:=by
     intro f hf;refine Submodule.span_induction (p:=fun f _=>∫ y,f y ∂μK=∫ y,f y ∂νK) ?_ ?_ ?_ ?_ hf
     · rintro _ ⟨α,rfl⟩;exact q470 α
     · simp
     · intro u v _ _ hu hv
       rw[show (fun y=>(u+v) y)=fun y=>u y+v y from rfl,integral_add (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
           (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
         integral_add (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
           (v.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),hu,hv]
     · intro c u _ hu;rw[show (fun y=>(c•u) y)=fun y=>c*u y from rfl,integral_const_mul,integral_const_mul,hu]
   have q146:∀ α β:I→ℕ,monom α*monom β=monom (α+β):=fun α β=>by
     ext y;simp[monom,←prod_mul_distrib,pow_add]
   have q187:∀ f∈Msub,∀ g∈Msub,f*g∈Msub:=by
     intro f hf;refine Submodule.span_induction (p:=fun f _=>∀ g∈Msub,f*g∈Msub) ?_ ?_ ?_ ?_ hf
     · rintro _ ⟨α,rfl⟩ g hg;refine Submodule.span_induction (p:=fun g _=>monom α*g∈Msub) ?_ ?_ ?_ ?_ hg
       · rintro _ ⟨β,rfl⟩;rw[q146];exact Submodule.subset_span ⟨α+β,rfl⟩
       · simp[Msub.zero_mem]
       · intro u v _ _ hu hv;rw[mul_add];exact Msub.add_mem hu hv
       · intro c u _ hu;rw[mul_smul_comm];exact Msub.smul_mem c hu
     · intro g _;simp[Msub.zero_mem]
     · intro u v _ _ hu hv g hg;rw[add_mul];exact Msub.add_mem (hu g hg) (hv g hg)
     · intro c u _ hu g hg;rw[smul_mul_assoc];exact Msub.smul_mem c (hu g hg)
   let Malg:Subalgebra ℝ C(K,ℝ):=
     { carrier:=Msub
       one_mem':=by
         have h1:(1:C(K,ℝ))=monom 0:=by ext y;simp[monom]
         rw[h1];exact Submodule.subset_span ⟨0,rfl⟩
       mul_mem':=fun hf hg=>q187 _ hf _ hg
       zero_mem':=Msub.zero_mem
       add_mem':=fun hf hg=>Msub.add_mem hf hg
       algebraMap_mem':=fun r=>by
         have hr:algebraMap ℝ C(K,ℝ) r=r•monom 0:=by
           ext y;simp[monom]
         rw[hr];exact Msub.smul_mem r (Submodule.subset_span ⟨0,rfl⟩) }
   have uR:A≤Malg:=Algebra.adjoin_le fun f hf=>by
     rcases hf with ⟨i,rfl⟩
     have hc:coord i=monom (Pi.single i 1):=by
       ext y;simp only[coord,monom,ContinuousMap.coe_mk];rw[Finset.prod_eq_single i]
       · simp
       · intro j _ hji;simp[Pi.single_eq_of_ne hji]
       · intro hi;exact absurd (mem_univ i) hi
     rw[hc];exact Submodule.subset_span ⟨Pi.single i 1,rfl⟩
   exact fun f hf=>q228 f (uR hf)
 have uW:∀ f:C(K,ℝ),∫ y,f y ∂μK=∫ y,f y ∂νK:=by
   intro f
   have q452:f∈A.topologicalClosure:=by
     rw[ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep];trivial
   have uH:∀ ε:ℝ,0<ε→ |∫ y,f y ∂μK - ∫ y,f y ∂νK|≤2*ε:=by
     intro ε hε;obtain⟨g,hgA,hdist⟩:=Metric.mem_closure_iff.mp q452 ε hε
     have hfg:∀ y:K,|f y - g y|≤ε:=fun y=>by
       have h:=ContinuousMap.dist_apply_le_dist y (f:=f) (g:=g);rw[Real.dist_eq] at h;linarith
     have vR:∀ ρ:Measure K,[IsProbabilityMeasure ρ] →
         |∫ y,f y ∂ρ - ∫ y,g y ∂ρ|≤ε:=fun ρ _=>by
       rw[←integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
         (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
       calc |∫ y,(f y - g y) ∂ρ|
           ≤ ∫ y,|f y - g y| ∂ρ:=abs_integral_le_integral_abs
         _≤∫ _y,ε ∂ρ:=integral_mono
             ((f.continuous.sub g.continuous).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
             (integrable_const ε) hfg
         _=ε:=by rw[integral_const,probReal_univ,one_smul]
     have h1:=vR μK;have h2:=vR νK;have h3:=q517 g hgA
     have htri:|∫ y,f y ∂μK - ∫ y,f y ∂νK| ≤
         |∫ y,f y ∂μK - ∫ y,g y ∂μK|+|∫ y,f y ∂νK - ∫ y,g y ∂νK| := by
       calc |∫ y,f y ∂μK - ∫ y,f y ∂νK|
           = |(∫ y,f y ∂μK - ∫ y,g y ∂μK) - (∫ y,f y ∂νK - ∫ y,g y ∂νK)| := by rw[h3];ring_nf
         _≤_:=abs_sub _ _
     linarith
   have uU:|∫ y,f y ∂μK - ∫ y,f y ∂νK|=0:=by
     by_contra vA
     have vI:0< |∫ y,f y ∂μK - ∫ y,f y ∂νK| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm vA)
     have h:=uH (|∫ y,f y ∂μK - ∫ y,f y ∂νK| / 4) (by linarith)
     linarith
   linarith [abs_eq_zero.mp uU]
 have hK:μK=νK:=Measure.ext_of_integral_eq_on_compactlySupported fun f=>uW f.toContinuousMap
 have pV:∀ {ρ:Measure (I→ℝ)},ρ {x | ∀ i,0≤ x i}ᶜ=0→(ρ.map Φ).map Ψ=ρ:=by
   intro ρ hρ;rw[map_map hΨ_meas hΦ_cont.measurable]
   have hae:(Ψ ∘ Φ) =ᵐ[ρ] id:=by
     filter_upwards [ae_iff.mpr hρ] with x hx
     exact hΨΦ x hx
   rw[Measure.map_congr hae,Measure.map_id]
 calc μ=μK.map Ψ:=(pV hμ).symm
   _=νK.map Ψ:=congrArg (Measure.map Ψ) hK
   _=ν:=pV hν
end LaplaceUniqueness
end M0
end

section
open scoped BigOperators Matrix ENNReal
open MeasureTheory ProbabilityTheory
namespace M0
section Erlang
lemma yW {α:ℝ} (hα:0<α):∀ k:ℕ,IntegrableOn (fun x:ℝ=>x^k/(k.factorial:ℝ)*exp (-α*x)) (Ioi 0) volume ∧
     ∫ x in Ioi (0:ℝ),x^k/(k.factorial:ℝ)*exp (-α*x)=α⁻¹^(k+1):=by
 have q102:∀ {c:ℝ},0< c→IntegrableOn (fun x:ℝ=>exp (-c*x)) (Ioi 0) volume:=fun hc=>integrableOn_exp_mul_Ioi (by linarith) 0
 have q63:∀(k:ℕ) (x:ℝ),0≤ x →
     x^k/(k.factorial:ℝ)*exp (-α*x)≤(2/α)^k*exp (-(α/2)*x):=by
   intro k x hx
   have pl:((α/2*x)^k)/(k.factorial:ℝ)≤ exp (α/2*x):=by
     have h:=Real.sum_le_exp_of_nonneg (by positivity:0≤α/2*x) (k+1)
     have q392:(α/2*x)^k/(k.factorial:ℝ) ≤
         ∑ i∈range (k+1),(α/2*x)^i/(i.factorial:ℝ):=
       single_le_sum (f:=fun i=>(α/2*x)^i/(i.factorial:ℝ))
         (fun _ _=>by positivity) (mem_range.mpr (Nat.lt_succ_self k))
     exact q392.trans h
   have vJ:=mul_le_mul_of_nonneg_right pl (exp_pos (-α*x)).le;rw[←exp_add] at vJ
   have py:α/2*x+-α*x=-(α/2)*x:=by ring
   rw[py] at vJ
   calc x^k/(k.factorial:ℝ)*exp (-α*x)
       = (2/α)^k*(((α/2*x)^k)/(k.factorial:ℝ)*exp (-α*x)):=by
         have q62:(2/α)^k*((α/2*x)^k/(k.factorial:ℝ))=x^k/(k.factorial:ℝ):=by
           rw[←mul_div_assoc,←mul_pow];congr 2;field_simp[hα.ne']
         rw[←mul_assoc,q62]
     _≤(2/α)^k*exp (-(α/2)*x):=
         mul_le_mul_of_nonneg_left vJ (by positivity)
 have pb:∀ k:ℕ,
     IntegrableOn (fun x:ℝ=>x^k/(k.factorial:ℝ)*exp (-α*x)) (Ioi 0) volume:=by
   intro k
   refine ((q102 (by positivity:0<α/2)).const_mul ((2/α)^k)).mono'
     (by fun_prop) ?_
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
   have hx0:0≤ x:=le_of_lt hx
   rw[norm_eq_abs,abs_of_nonneg (by positivity)]
   exact q63 k x hx0
 intro k;refine⟨pb k,?_⟩
 induction k with
 | zero =>
   have q12:∀ x∈Ici (0:ℝ),
       HasDerivAt (fun t:ℝ=>-α⁻¹*exp (-α*t)) (exp (-α*x)) x:=fun x _=>by
     have h1:HasDerivAt (fun t:ℝ=>-α*t) (-α) x:=by
       simpa using (hasDerivAt_id x).const_mul (-α)
     have h2:=h1.exp.const_mul (-α⁻¹);refine h2.congr_deriv ?_;field_simp[hα.ne']
   have uS:Tendsto (fun t:ℝ=>-α⁻¹*exp (-α*t)) atTop (nhds 0):=by
     have h1:Tendsto (fun t:ℝ=>-α*t) atTop Filter.atBot:=Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
     have h2:=(Real.tendsto_exp_atBot.comp h1).const_mul (-α⁻¹);simpa using h2
   have hres:=integral_Ioi_of_hasDerivAt_of_tendsto' q12 (q102 hα) uS;simpa[pow_zero,Nat.factorial_zero] using hres
 | succ k ih =>
   let F:ℝ→ℝ:=fun x=>-α⁻¹*(x^(k+1)/((k+1).factorial:ℝ)*exp (-α*x))
   let F':ℝ→ℝ:=fun x=>x^(k+1)/((k+1).factorial:ℝ)*exp (-α*x) -
       α⁻¹*(x^k/(k.factorial:ℝ)*exp (-α*x))
   have q12:∀ x∈Ici (0:ℝ),HasDerivAt F (F' x) x:=fun x _=>by
     have hp:HasDerivAt (fun t:ℝ=>t^(k+1)/((k+1).factorial:ℝ))
         (x^k/(k.factorial:ℝ)) x:=by
       have h1:=(hasDerivAt_pow (k+1) x).div_const (((k+1).factorial:ℝ));refine h1.congr_deriv ?_;rw[add_sub_cancel,Nat.factorial_succ,Nat.cast_mul]
       have hne1:((k+1:ℕ):ℝ)≠0:=by positivity
       have q35:(k.factorial:ℝ)≠0:=by positivity
       field_simp[hne1,q35]
     have he:HasDerivAt (fun t:ℝ=>exp (-α*t)) (exp (-α*x)*(-α)) x:=((by simpa using (hasDerivAt_id x).const_mul (-α):HasDerivAt (fun t=>-α*t) (-α) x)).exp
     have pp:=(hp.mul he).const_mul (-α⁻¹);refine pp.congr_deriv ?_;dsimp[F'];field_simp[hα.ne'];ring
   have uS:Tendsto F atTop (nhds 0):=by
     have h0:Tendsto (fun x:ℝ=>α⁻¹*((2/α)^(k+1)*exp (-(α/2)*x)))
         atTop (nhds 0):=by
       have h1:Tendsto (fun t:ℝ=>-(α/2)*t) atTop Filter.atBot:=Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
       have h2:=((Real.tendsto_exp_atBot.comp h1).const_mul ((2/α)^(k+1))).const_mul α⁻¹;simpa using h2
     refine squeeze_zero_norm' ?_ h0
     filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
     rw[norm_eq_abs];dsimp[F]
     rw[abs_mul,abs_neg,abs_of_pos (inv_pos.mpr hα),abs_of_nonneg (by positivity)]
     exact mul_le_mul_of_nonneg_left (q63 (k+1) x hx) (inv_pos.mpr hα).le
   have hF'int:IntegrableOn F' (Ioi 0) volume:=(pb (k+1)).sub ((pb k).const_mul α⁻¹);have uU:=integral_Ioi_of_hasDerivAt_of_tendsto' q12 hF'int uS
   have hF0:F 0=0:=by simp[F]
   rw[hF0,sub_zero] at uU;have vK:=integral_sub (pb (k+1)) ((pb k).const_mul α⁻¹)
   have heq:∫ x in Ioi (0:ℝ),F' x=(∫ x in Ioi (0:ℝ),x^(k+1)/((k+1).factorial:ℝ)*exp (-α*x)) -
       α⁻¹*∫ x in Ioi (0:ℝ),x^k/(k.factorial:ℝ)*exp (-α*x):=by
     simpa[F',integral_const_mul] using vK
   rw[uU,ih] at heq;rw[pow_succ'];linarith
lemma yk {α:ℝ} (hα:0<α) (k:ℕ):∫⁻ x in Ioi (0:ℝ),ofReal (x^k/(k.factorial:ℝ)*exp (-α*x)) ∂volume =
   ofReal (α⁻¹^(k+1)):=by
 have ⟨q69,uf⟩:=yW hα k;rw[←uf,ofReal_integral_eq_lintegral_ofReal q69]
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
 have hx0:0≤ x:=le_of_lt hx;positivity
noncomputable def qC (m:ℕ) (c:ℝ):Measure ℝ:=
 match m with
 | 0=>Measure.dirac 0
 | k+1=>volume.withDensity fun x:ℝ=>if 0< x then ofReal (c^(k+1)*(x^k/(k.factorial:ℝ)*exp (-c*x))) else 0
lemma zY (m:ℕ) {c t:ℝ} (hc:0< c) (ht:t< c):∫⁻ x,ofReal (exp (t*x)) ∂(qC m c) =
   ofReal ((c/(c - t))^m):=by
 cases m with
 | zero =>
  simp[qC,lintegral_dirac]
 | succ k =>
  unfold qC
  have uI:Measurable fun x:ℝ =>
    if 0< x then ofReal (c^(k+1)*(x^k/(k.factorial:ℝ)*exp (-c*x))) else 0:=
   Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
  rw[lintegral_withDensity_eq_lintegral_mul volume uI (by fun_prop)]
  simp only[Pi.mul_apply]
  have vH:∀ x:ℝ,(if 0< x then ofReal (c^(k+1)*(x^k/(k.factorial:ℝ)*exp (-c*x))) else 0)*ofReal (exp (t*x))=(Ioi (0:ℝ)).indicator (fun x=>ofReal (c^(k+1)) *
     ofReal (x^k/(k.factorial:ℝ)*exp (-(c - t)*x))) x:=by
   intro x
   by_cases hx:0< x
   ·rw[if_pos hx,indicator_of_mem (mem_Ioi.mpr hx),←ofReal_mul (by positivity),←ofReal_mul (by positivity)]
    congr 1;rw[mul_assoc,mul_assoc,←exp_add];congr 2;ring
   ·rw[if_neg hx,zero_mul,indicator_of_notMem (show x ∉ Ioi (0:ℝ) from hx)]
  rw[lintegral_congr vH,lintegral_indicator measurableSet_Ioi,lintegral_const_mul _ (by fun_prop),yk (by linarith:0< c - t) k,←ofReal_mul (by positivity)]
  congr 1;rw[div_eq_mul_inv,mul_pow]
lemma zp (m:ℕ) {c:ℝ} (hc:0< c) :
  IsProbabilityMeasure (qC m c):=by
 refine⟨?_⟩;have h:=zY m hc (t:=0) hc;simp only[zero_mul,exp_zero,ofReal_one,lintegral_const,one_mul,sub_zero,div_self hc.ne',one_pow] at h;exact h
lemma kV (m:ℕ) {c:ℝ} (_hc:0< c) :
  qC m c (Ici (0:ℝ))ᶜ=0:=by
 cases m with
 | zero =>
  simp[qC]
 | succ k =>
  unfold qC
  rw[withDensity_apply _ measurableSet_Ici.compl]
  have h0:∀ x∈(Ici (0:ℝ))ᶜ,
    (if 0< x then ofReal (c^(k+1)*(x^k/(k.factorial:ℝ)*exp (-c*x))) else 0)=0:=by
   intro x hx
   have uR:¬ (0< x):=by simp only[Set.mem_compl_iff,mem_Ici,not_le] at hx;linarith
   rw[if_neg uR]
  rw[setLIntegral_congr_fun measurableSet_Ici.compl h0,lintegral_zero]
lemma jK (m:ℕ) {c:ℝ} (hc:0< c) :
  qC m c (Ioi (0:ℝ))=if m=0 then 0 else 1:=by
 cases m with
 | zero =>
  simp[qC,Measure.dirac_apply' _ measurableSet_Ioi]
 | succ k =>
  rw[if_neg (Nat.succ_ne_zero k)];unfold qC
  rw[withDensity_apply _ measurableSet_Ioi]
  have vH:∀ x∈Ioi (0:ℝ),(if 0< x then ofReal (c^(k+1)*(x^k/(k.factorial:ℝ)*exp (-c*x))) else 0) =
    ofReal (c^(k+1))*ofReal (x^k/(k.factorial:ℝ)*exp (-c*x)):=by
   intro x hx;have hx':0< x:=mem_Ioi.mp hx
   rw[if_pos hx',ofReal_mul (by positivity)]
  rw[setLIntegral_congr_fun measurableSet_Ioi vH,lintegral_const_mul _ (by fun_prop),yk hc k,←ofReal_mul (by positivity),←mul_pow,mul_inv_cancel₀ hc.ne',one_pow,ofReal_one]
lemma jz (m:ℕ) {c δ:ℝ} (hc:0< c) (hδ0:0≤δ) (hδ1:δ<1):qC m c {x:ℝ | x≤(1 - δ)*(m:ℝ)/c} ≤
     ofReal (exp (-δ^2*(m:ℝ)/2)):=by
 let s:ℝ:=c*(δ/(1 - δ))
 have pZ:0≤ s:=by
   have h1:0<1 - δ:=by linarith
   positivity
 have vV:c+s=c/(1 - δ):=by
   have h1:1 - δ≠0:=by linarith
   dsimp[s];field_simp[h1];ring
 have vX:ofReal (exp (-s*((1 - δ)*(m:ℝ)/c)))*qC m c {x:ℝ | x≤(1 - δ)*(m:ℝ)/c} ≤
     ∫⁻ x,ofReal (exp ((-s)*x)) ∂(qC m c):=by
   calc ofReal (exp (-s*((1 - δ)*(m:ℝ)/c)))*_
       = ∫⁻ _ in _,ofReal (exp (-s*((1 - δ)*(m:ℝ)/c))) ∂(qC m c):=(setLIntegral_const _ _).symm
     _≤∫⁻ x in _,ofReal (exp ((-s)*x)) ∂(qC m c):=by
         refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun x hx=>?_)
         refine ofReal_le_ofReal (exp_le_exp.mpr ?_);simp only[mem_ofPred_eq] at hx;nlinarith
     _≤_:=setLIntegral_le_lintegral _ _
 rw[zY m hc (by linarith:-s< c)] at vX
 have vI:ofReal (exp (-s*((1 - δ)*(m:ℝ)/c)))≠0:=(ofReal_pos.mpr (exp_pos _)).ne'
 have vD:qC m c {x:ℝ | x≤(1 - δ)*(m:ℝ)/c} ≤
     ofReal (exp (δ*(m:ℝ))*(1 - δ)^m):=by
   calc qC m c {x:ℝ | x≤(1 - δ)*(m:ℝ)/c}
       = (ofReal (exp (-s*((1 - δ)*(m:ℝ)/c))))⁻¹*(ofReal (exp (-s*((1 - δ)*(m:ℝ)/c))) *
             qC m c {x:ℝ | x≤(1 - δ)*(m:ℝ)/c}):=by
         rw[←mul_assoc,inv_mul_cancel vI ofReal_ne_top,one_mul]
     _≤(ofReal (exp (-s*((1 - δ)*(m:ℝ)/c))))⁻¹ *
           ofReal ((c/(c - -s))^m):=by gcongr
     _=ofReal (exp (δ*(m:ℝ))*(1 - δ)^m):=by
         rw[←ofReal_inv_of_pos (exp_pos _),←ofReal_mul (inv_nonneg.mpr (exp_pos _).le),←exp_neg];congr 1
         have h1:-(-s*((1 - δ)*(m:ℝ)/c))=δ*(m:ℝ):=by
           have h1d:1 - δ≠0:=by linarith
           dsimp[s];field_simp[hc.ne',h1d]
         have h2:c/(c - -s)=1 - δ:=by
           rw[sub_neg_eq_add,vV]
           have h1d:1 - δ≠0:=by linarith
           field_simp[hc.ne',h1d]
         rw[h1,h2]
 refine vD.trans (ofReal_le_ofReal ?_)
 have h1m:exp δ*(1 - δ)≤ exp (-δ^2/2):=by
   have pc:log (1 - δ)≤ -δ - δ^2/2:=by
     let g:ℝ→ℝ:=fun u=>-u - u^2/2 - log (1 - u)
     have pd:MonotoneOn g (Icc 0 δ):=by
       refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ) ?_ ?_ ?_
       · refine ContinuousOn.sub (by fun_prop) (ContinuousOn.log (by fun_prop) fun u hu=>by linarith [hu.2])
       · refine DifferentiableOn.sub (by fun_prop) (DifferentiableOn.log (by fun_prop) fun u hu=>by
           have huI:=interior_subset hu;linarith [huI.2])
       · intro u hu;have huI:u∈Icc 0 δ:=interior_subset hu
         have h1u:1 - u≠0:=by linarith [huI.2]
         have hdu:HasDerivAt g (u^2/(1 - u)) u:=by
           have h1:HasDerivAt (fun t:ℝ=>-t - t^2/2) (-1 - u) u:=by
             have ha:=(hasDerivAt_id u).neg;have hb:=(hasDerivAt_pow 2 u).div_const 2;refine (ha.sub hb).congr_deriv ?_;ring
           have h2:HasDerivAt (fun t:ℝ=>log (1 - t)) (-1/(1 - u)) u:=by
             have vK:HasDerivAt (fun t:ℝ=>1 - t) (-1) u:=by
               simpa using (hasDerivAt_id u).const_sub (1:ℝ)
             exact vK.log h1u
           refine (h1.sub h2).congr_deriv ?_;field_simp[h1u];ring
         rw[hdu.deriv]
         have hpos':0<1 - u:=by linarith [huI.2]
         positivity
     have hg0:g 0≤ g δ:=pd ⟨le_rfl,hδ0⟩ ⟨hδ0,le_rfl⟩ hδ0;dsimp[g] at hg0;simp only[neg_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,sub_zero,log_one] at hg0;linarith
   have h1:1 - δ≤ exp (-δ - δ^2/2):=by
     have h:=exp_le_exp.mpr pc
     rwa [exp_log (by linarith:0<1 - δ)] at h
   calc exp δ*(1 - δ)≤ exp δ*exp (-δ - δ^2/2):=
         mul_le_mul_of_nonneg_left h1 (exp_pos _).le
     _=exp (-δ^2/2):=by rw[←exp_add];congr 1;ring
 calc exp (δ*(m:ℝ))*(1 - δ)^m
     = (exp δ*(1 - δ))^m:=by rw[mul_pow,←exp_nat_mul];ring_nf
   _≤(exp (-δ^2/2))^m:=
       pow_le_pow_left₀ (mul_nonneg (exp_pos δ).le (by linarith)) h1m m
   _=exp (-δ^2*(m:ℝ)/2):=by rw[←exp_nat_mul];congr 1;ring
end Erlang
namespace EN
variable {V:Type*} [Fintype V] [DecidableEq V]
noncomputable def qr (N:EN V) (v₀:V) (t:ℝ) :
  Measure ({x:V // x≠v₀}→ℝ):=
 Measure.sum fun es:List (List {x:V // x≠v₀})=>N.qk v₀ t es •
   Measure.pi (fun x:{x:V // x≠v₀}=>qC (qj es x) (N.qg x.1))
lemma zl (N:EN V) (v₀:V) {t:ℝ} (ht:0≤ t) :
  IsProbabilityMeasure (N.qr v₀ t):=by
 refine⟨?_⟩;unfold qr;rw[sum_apply _ MeasurableSet.univ]
 have h1:∀ es:List (List {x:V // x≠v₀}),(N.qk v₀ t es •
    Measure.pi (fun x:{x:V // x≠v₀}=>qC (qj es x) (N.qg x.1))) Set.univ =
   N.qk v₀ t es:=by
  intro es;have:∀ x:{x:V // x≠v₀},IsProbabilityMeasure (qC (qj es x) (N.qg x.1)):=fun x=>zp _ (N.qI x.1);simp[Measure.smul_apply,smul_eq_mul]
 simp_rw[h1];exact N.yd v₀ ht
lemma yq (N:EN V) (v₀:V) (t:ℝ) :
  N.qr v₀ t {ℓ:{x:V // x≠v₀}→ℝ | ∀ x,0≤ℓ x}ᶜ=0:=by
 have ut:{ℓ:{x:V // x≠v₀}→ℝ | ∀ x,0≤ℓ x}=Set.univ.pi (fun _=>Ici (0:ℝ)):=by
  ext ℓ;simp[Pi.le_def]
 have uu:MeasurableSet {ℓ:{x:V // x≠v₀}→ℝ | ∀ x,0≤ℓ x}ᶜ:=by
  rw[ut];exact (MeasurableSet.univ_pi fun _=>measurableSet_Ici).compl
 unfold qr;rw[sum_apply _ uu];refine tsum_eq_zero.mpr fun es=>?_;rw[Measure.smul_apply,smul_eq_mul]
 have h0:Measure.pi (fun x:{x:V // x≠v₀}=>qC (qj es x) (N.qg x.1))
   {ℓ:{x:V // x≠v₀}→ℝ | ∀ x,0≤ℓ x}ᶜ=0:=by
  have:∀ x:{x:V // x≠v₀},IsProbabilityMeasure (qC (qj es x) (N.qg x.1)):=fun x=>zp _ (N.qI x.1)
  have vK:{ℓ:{x:V // x≠v₀}→ℝ | ∀ x,0≤ℓ x}ᶜ ⊆
    ⋃ x:{x:V // x≠v₀},{ℓ | ℓ x ∉ Ici (0:ℝ)}:=by
   intro ℓ hℓ;simp only[Set.mem_compl_iff,mem_ofPred_eq,not_forall] at hℓ;obtain⟨x,hx⟩:=hℓ;exact Set.mem_iUnion.mpr ⟨x,hx⟩
  refine measure_mono_null vK (measure_iUnion_null fun x=>?_)
  have hpre:{ℓ:{x:V // x≠v₀}→ℝ | ℓ x ∉ Ici (0:ℝ)} =
    (fun ℓ:{x:V // x≠v₀}→ℝ=>ℓ x) ⁻¹' (Ici (0:ℝ))ᶜ:=rfl
  have q248:Measure.pi (fun y:{x:V // x≠v₀}=>qC (qj es y) (N.qg y.1))
    ((fun ℓ:{x:V // x≠v₀}→ℝ=>ℓ x) ⁻¹' (Ici (0:ℝ))ᶜ) =
    qC (qj es x) (N.qg x.1) (Ici (0:ℝ))ᶜ:=by
   have q591:(fun ℓ:{x:V // x≠v₀}→ℝ=>ℓ x) ⁻¹' (Ici (0:ℝ))ᶜ =
     Set.univ.pi (fun y=>if y=x then (Ici (0:ℝ))ᶜ else Set.univ):=by
    ext ℓ;simp
   rw[q591,Measure.pi_pi];rw[Finset.prod_eq_single x]
   ·simp
   ·intro y _ hyx;simp[hyx]
   ·intro hx';exact absurd (mem_univ x) hx'
  rw[hpre,q248,kV _ (N.qI x.1)]
 rw[h0,mul_zero]
lemma jb (N:EN V) (v₀:V) (t:ℝ):N.qr v₀ t {ℓ:{x:V // x≠v₀}→ℝ | ∀ x,0<ℓ x}=∑' es:List (List {x:V // x≠v₀}),
    if ∀ x:{x:V // x≠v₀},0< qj es x then N.qk v₀ t es else 0:=by
 have ut:{ℓ:{x:V // x≠v₀}→ℝ | ∀ x,0<ℓ x}=Set.univ.pi (fun _=>Ioi (0:ℝ)):=by
  ext ℓ;simp
 have uu:MeasurableSet {ℓ:{x:V // x≠v₀}→ℝ | ∀ x,0<ℓ x}:=by
  rw[ut];exact MeasurableSet.univ_pi fun _=>measurableSet_Ioi
 unfold qr;rw[sum_apply _ uu,ut];congr 1;funext es;have:∀ x:{x:V // x≠v₀},IsProbabilityMeasure (qC (qj es x) (N.qg x.1)):=fun x=>zp _ (N.qI x.1);rw[Measure.smul_apply,smul_eq_mul,Measure.pi_pi];simp_rw[fun x=>jK (qj es x) (N.qI x.1)]
 by_cases uW:∀ x:{x:V // x≠v₀},0< qj es x
 ·rw[if_pos uW];have h1:∀ x:{x:V // x≠v₀},(if qj es x=0 then (0:E0) else 1)=1:=fun x=>if_neg (uW x).ne';simp_rw[h1,Finset.prod_const_one,mul_one]
 ·rw[if_neg uW];push Not at uW;obtain⟨x₀,hx₀⟩:=uW;have hx0:qj es x₀=0:=Nat.le_zero.mp hx₀;have q480:(∏ x:{x:V // x≠v₀},if qj es x=0 then (0:E0) else 1)=0:=Finset.prod_eq_zero (mem_univ x₀) (if_pos hx0);rw[q480,mul_zero]
lemma jc (N:EN V) (v₀:V) (lam:{x:V // x≠v₀}→ℝ) (vM:∀ x,0≤ lam x) (es:List (List {x:V // x≠v₀})):(es.map (N.zJ v₀ lam)).prod =
   ∏ x:{x:V // x≠v₀},ofReal ((N.qg x.1/(N.qg x.1+lam x))^qj es x):=by
 have he:∀ e:List {x:V // x≠v₀},N.zJ v₀ lam e =
    ∏ x:{x:V // x≠v₀},ofReal (N.qg x.1/(N.qg x.1+lam x))^e.count x:=by
  intro e
  induction e with
  | nil=>simp[zJ]
  | cons y ys ih =>
   simp only[zJ,map_cons,prod_cons] at ih ⊢;rw[ih]
   have vE:∀ x:{x:V // x≠v₀},ofReal (N.qg x.1/(N.qg x.1+lam x))^(y :: ys).count x=(if x=y then ofReal (N.qg x.1/(N.qg x.1+lam x)) else 1) *
      ofReal (N.qg x.1/(N.qg x.1+lam x))^ys.count x:=by
    intro x;rw[count_cons]
    by_cases uo:x=y
    ·subst uo;simp[pow_succ']
    ·have vA:(y == x)=false:=beq_false_of_ne (Ne.symm uo);simp[uo,vA]
   simp only[vE,prod_mul_distrib,Finset.prod_ite_eq',mem_univ,↓reduceIte]
 have pl:∀(l:List (List {x:V // x≠v₀})) (x:{x:V // x≠v₀}),ofReal ((N.qg x.1/(N.qg x.1+lam x))^qj l x) =
   ofReal (N.qg x.1/(N.qg x.1+lam x))^qj l x:=fun l x =>
  ofReal_pow (div_nonneg (N.qI x.1).le (by linarith [N.qI x.1,vM x])) _
 simp_rw[pl]
 induction es with
 | nil=>simp[qj]
 | cons e es ih =>
  simp only[map_cons,prod_cons,qj,sum_cons] at ih ⊢;rw[he e,ih,←prod_mul_distrib];refine prod_congr rfl fun x _=>(pow_add _ _ _).symm
lemma yl (N:EN V) (v₀:V) {t:ℝ} (ht:0≤ t) (lam:{x:V // x≠v₀}→ℝ) (vM:∀ x,0≤ lam x):∫⁻ ℓ,ofReal (exp (-(∑ x,lam x*ℓ x))) ∂(N.qr v₀ t)=ofReal (exp (-(t*(N.qg v₀ - dotProduct (fun x:{x:V // x≠v₀}=>N.qa v₀ x.1)
     ((N.qB v₀+diagonal lam)⁻¹.mulVec (fun x:{x:V // x≠v₀}=>N.qa x.1 v₀)))))):=by
 unfold qr;rw[lintegral_sum_measure]
 have ub:∀ es:List (List {x:V // x≠v₀}),∫⁻ ℓ,ofReal (exp (-(∑ x,lam x*ℓ x)))
    ∂(N.qk v₀ t es •
     Measure.pi (fun x:{x:V // x≠v₀}=>qC (qj es x) (N.qg x.1))) =
   N.qk v₀ t es*(es.map (N.zJ v₀ lam)).prod:=by
  intro es;have:∀ x:{x:V // x≠v₀},IsProbabilityMeasure (qC (qj es x) (N.qg x.1)):=fun x=>zp _ (N.qI x.1);rw[lintegral_smul_measure,smul_eq_mul,N.jc v₀ lam vM es];congr 1
  have q292:∀ ℓ:{x:V // x≠v₀}→ℝ,ofReal (exp (-(∑ x,lam x*ℓ x))) =
     ofReal (∏ x:{x:V // x≠v₀},exp ((-lam x)*ℓ x)):=fun ℓ=>by
   congr 1;rw[←Real.exp_sum,←sum_neg_distrib]
   congr 1;refine sum_congr rfl fun x _=>by ring
  rw[lintegral_congr q292]
  have q260:∀ x:{x:V // x≠v₀},
    Integrable (fun u:ℝ=>exp ((-lam x)*u)) (qC (qj es x) (N.qg x.1)):=by
   intro x
   refine⟨(by fun_prop:Continuous fun u=>exp ((-lam x)*u)).aestronglyMeasurable,?_⟩
   have hfin:∫⁻ u,‖exp ((-lam x)*u)‖ₑ ∂(qC (qj es x) (N.qg x.1)) =
     ∫⁻ u,ofReal (exp ((-lam x)*u)) ∂(qC (qj es x) (N.qg x.1)):=by
    refine lintegral_congr fun u=>?_;rw[Real.enorm_eq_ofReal (exp_pos _).le]
   rw[HasFiniteIntegral,hfin,zY _ (N.qI x.1) (by linarith [N.qI x.1,vM x])]
   exact ENNReal.ofReal_lt_top
  have q202:Integrable (fun ℓ:{x:V // x≠v₀}→ℝ=>∏ x,exp ((-lam x)*ℓ x))
    (Measure.pi (fun x=>qC (qj es x) (N.qg x.1))):=
   Integrable.fintype_prod q260
  rw[←ofReal_integral_eq_lintegral_ofReal q202
   (Eventually.of_forall fun _=>prod_nonneg fun _ _=>(exp_pos _).le),
   integral_fintype_prod_eq_prod (fun x u=>exp ((-lam x)*u)),
   ofReal_prod_of_nonneg fun x _=>integral_nonneg fun _=>(exp_pos _).le]
  refine prod_congr rfl fun x _=>?_
  rw[ofReal_integral_eq_lintegral_ofReal (q260 x)
   (Eventually.of_forall fun _=>(exp_pos _).le),
   zY _ (N.qI x.1) (by linarith [N.qI x.1,vM x]),
   sub_neg_eq_add]
 simp_rw[ub];exact N.ky v₀ ht lam vM
theorem kw (N:EN V) (v₀:V) {t:ℝ} (ht:0≤ t):((N.qr v₀ t).prod (N.qv v₀)).map (fun p:({x:V // x≠v₀}→ℝ) × ({x:V // x≠v₀}→ℝ)=>fun x=>p.1 x+(p.2 x)^2/2) =
   (N.qv v₀).map (fun η x=>(η x+sqrt (2*t))^2/2):=by
 have:IsProbabilityMeasure (N.qr v₀ t):=N.zl v₀ ht
 have ps:Measurable (fun p:({x:V // x≠v₀}→ℝ) × ({x:V // x≠v₀}→ℝ) =>
   fun x=>p.1 x+(p.2 x)^2/2):=
  measurable_pi_lambda _ fun x=>by fun_prop
 have pt:Measurable (fun η:{x:V // x≠v₀}→ℝ=>fun x=>(η x+sqrt (2*t))^2/2):=measurable_pi_lambda _ fun x=>by fun_prop
 have:IsProbabilityMeasure (((N.qr v₀ t).prod (N.qv v₀)).map
   (fun p x=>p.1 x+(p.2 x)^2/2)):=isProbabilityMeasure_map ps.aemeasurable
 have:IsProbabilityMeasure ((N.qv v₀).map (fun η x=>(η x+sqrt (2*t))^2/2)):=isProbabilityMeasure_map pt.aemeasurable
 have un:MeasurableSet {z:{x:V // x≠v₀}→ℝ | ∀ x,0≤ z x}ᶜ:=by
  have ut:{z:{x:V // x≠v₀}→ℝ | ∀ x,0≤ z x}=Set.univ.pi (fun _=>Ici (0:ℝ)):=by
   ext z;simp[Pi.le_def]
  rw[ut];exact (MeasurableSet.univ_pi fun _=>measurableSet_Ici).compl
 have q158:(((N.qr v₀ t).prod (N.qv v₀)).map
   (fun p x=>p.1 x+(p.2 x)^2/2)) {z | ∀ x,0≤ z x}ᶜ=0:=by
  rw[map_apply ps un]
  have vK:(fun p:({x:V // x≠v₀}→ℝ) × ({x:V // x≠v₀}→ℝ)=>fun x=>p.1 x+(p.2 x)^2/2) ⁻¹' {z | ∀ x,0≤ z x}ᶜ ⊆
    {ℓ | ∀ x,0≤ℓ x}ᶜ ×ˢ Set.univ:=by
   intro p hp;simp only[mem_preimage,Set.mem_compl_iff,mem_ofPred_eq,not_forall,Set.mem_prod,Set.mem_univ,and_true] at hp ⊢;obtain⟨x,hx⟩:=hp
   exact⟨x,by nlinarith [sq_nonneg (p.2 x)]⟩
  refine measure_mono_null vK ?_;rw[prod_prod,N.yq v₀ t,zero_mul]
 have q494:((N.qv v₀).map (fun η x=>(η x+sqrt (2*t))^2/2))
   {z | ∀ x,0≤ z x}ᶜ=0:=by
  rw[map_apply pt un]
  have hemp:(fun η:{x:V // x≠v₀}→ℝ=>fun x=>(η x+sqrt (2*t))^2/2) ⁻¹'
    {z | ∀ x,0≤ z x}ᶜ=∅:=by
   ext η;simp only[mem_preimage,Set.mem_compl_iff,mem_ofPred_eq,Set.mem_empty_iff_false,iff_false,not_not];intro x;positivity
  rw[hemp,measure_empty]
 refine kc q158 q494 fun lam vM=>?_
 rw[lintegral_map (by fun_prop) ps,lintegral_map (by fun_prop) pt]
 have vE:∀ p:({x:V // x≠v₀}→ℝ) × ({x:V // x≠v₀}→ℝ),ofReal (exp (-∑ x,lam x*(p.1 x+(p.2 x)^2/2)))=ofReal (exp (-∑ x,lam x*p.1 x)) *
    ofReal (exp (-(1/2:ℝ)*∑ x,lam x*(p.2 x+0)^2)):=by
  intro p;rw[←ofReal_mul (exp_pos _).le,←exp_add];congr 2;rw[mul_sum,←sum_neg_distrib,←sum_neg_distrib,←sum_add_distrib]
  refine sum_congr rfl fun x _=>by ring
 rw[lintegral_congr vE,lintegral_prod _ (by fun_prop)]
 have ue:∀ x:{x:V // x≠v₀}→ℝ,∫⁻ y,ofReal (exp (-∑ i,lam i*x i))*ofReal (exp (-(1/2:ℝ)*∑ i,lam i*(y i+0)^2)) ∂(N.qv v₀)=ofReal (exp (-∑ i,lam i*x i)) *
    ∫⁻ y,ofReal (exp (-(1/2:ℝ)*∑ i,lam i*(y i+0)^2)) ∂(N.qv v₀):=
  fun x=>lintegral_const_mul _ (by fun_prop)
 rw[lintegral_congr ue,lintegral_mul_const _ (by fun_prop)]
 rw[N.yl v₀ ht lam vM,N.wh v₀ 0 lam vM]
 have q76:∀ η:{x:V // x≠v₀}→ℝ,ofReal (exp (-∑ x,lam x*((η x+sqrt (2*t))^2/2))) =
   ofReal (exp (-(1/2:ℝ)*∑ x,lam x*(η x+sqrt (2*t))^2)):=by
  intro η;congr 2;rw[mul_sum,←sum_neg_distrib]
  refine sum_congr rfl fun x _=>by ring
 rw[lintegral_congr q76,N.wh v₀ (sqrt (2*t)) lam vM]
 simp only[ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_mul,exp_zero,mul_one,sq_sqrt (by linarith:0≤2*t)]
 rw[←ofReal_mul (exp_pos _).le];congr 1;ring_nf
end EN
namespace EN
section Subdiv
universe u
variable {V:Type u} [Fintype V] [LinearOrder V]
structure qp (N:EN V):Type u where
 u:V
 v:V
 lt:u< v
 pos:0<N.qa u v
lemma qp.ext_iff {N:EN V} (e₁ e₂:qp N) :
  e₁=e₂↔e₁.u=e₂.u∧e₁.v=e₂.v:=by
 cases e₁;cases e₂;simp
instance instDecidableEqActiveEdge (N:EN V):DecidableEq (qp N):=fun e₁ e₂=>decidable_of_iff (e₁.u=e₂.u∧e₁.v=e₂.v) (qp.ext_iff e₁ e₂).symm
noncomputable instance instFintypeActiveEdge (N:EN V):Fintype (qp N):=
 letI:DecidablePred (fun p:V × V=>p.1< p.2∧0<N.qa p.1 p.2):=Classical.decPred _
 Fintype.ofEquiv {p:V × V // p.1< p.2∧0<N.qa p.1 p.2}
   { toFun:=fun p=>⟨p.1.1,p.1.2,p.2.1,p.2.2⟩
     invFun:=fun e=>⟨(e.u,e.v),e.lt,e.pos⟩
     left_inv:=fun⟨⟨_,_⟩,_,_⟩=>rfl
     right_inv:=fun⟨_,_,_,_⟩=>rfl }
inductive qi (N:EN V) (M:ℕ):Type u
 | o (v:V):qi N M
 | i (e:qp N) (k:Fin (M - 1)):qi N M
 deriving DecidableEq
noncomputable instance instFintypeSubdivV (N:EN V) (M:ℕ):Fintype (qi N M):=Fintype.ofEquiv (V ⊕ (qp N × Fin (M - 1)))
   { toFun:=fun s=>match s with | Sum.inl v=>qi.o v | Sum.inr p=>qi.i p.1 p.2
     invFun:=fun u=>match u with | qi.o v=>Sum.inl v | qi.i e k=>Sum.inr (e,k)
     left_inv:=fun s=>by cases s <;> rfl
     right_inv:=fun u=>by cases u <;> rfl }
def ym (N:EN V) (M:ℕ) (v₀:V) (f:{x:V // x≠v₀}→ℝ) :
  {u:qi N M // u≠qi.o v₀}→ℝ
 | ⟨qi.o v,vA⟩=>f ⟨v,fun hv=>vA (congrArg qi.o hv)⟩
 | ⟨qi.i _ _,_⟩=>0
def zF (N:EN V) (M:ℕ) (e:qp N) (k:Fin (M - 1)):qi N M:=if hk:k.val=0 then qi.o e.u else qi.i e ⟨k.val - 1,by omega⟩
def zA (N:EN V) (M:ℕ) (e:qp N) (k:Fin (M - 1)):qi N M:=if hk:k.val+2=M then qi.o e.v else qi.i e ⟨k.val+1,by omega⟩
lemma wN (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (k:Fin (M - 1)) :
  zF N M e k≠zA N M e k:=by
 unfold zF zA
 by_cases h1:k.val=0 <;> by_cases h2:k.val+2=M
 ·simp only[dif_pos h1,dif_pos h2];intro heq;exact ne_of_lt e.lt (qi.o.inj heq)
 ·simp only[dif_pos h1,dif_neg h2];intro h;cases h
 ·simp only[dif_neg h1,dif_pos h2];intro h;cases h
 ·simp only[dif_neg h1,dif_neg h2];intro heq;have hk:=congrArg Fin.val (qi.i.inj heq).2;dsimp at hk;omega
def zd (N:EN V) (M:ℕ):qi N M→ qi N M→ℝ
 | qi.o _,qi.o _=>0
 | qi.o v,qi.i e k=>if(e.u=v∧k.val=0)∨(e.v=v∧k.val+2=M) then (M:ℝ)*N.qa e.u e.v else 0
 | qi.i e k,qi.o v=>if(e.u=v∧k.val=0)∨(e.v=v∧k.val+2=M) then (M:ℝ)*N.qa e.u e.v else 0
 | qi.i e₁ k₁,qi.i e₂ k₂=>if e₁=e₂∧(k₁.val+1=k₂.val∨k₂.val+1=k₁.val) then (M:ℝ)*N.qa e₁.u e₁.v else 0
lemma jF (N:EN V) (M:ℕ) (u w:qi N M) :
  zd N M u w=zd N M w u:=by
 cases u with
 | o a=>cases w <;> rfl
 | i e₁ k₁ =>
  cases w with
  | o b=>rfl
  | i e₂ k₂ =>
   simp only[zd]
   by_cases he:e₁=e₂
   ·subst he;simp[or_comm]
   ·have vA:e₂≠e₁:=Ne.symm he;simp[he,vA]
lemma vi (N:EN V) (M:ℕ) (u w:qi N M) :
  0≤ zd N M u w:=by
 cases u with
 | o a =>
  cases w with
  | o b=>exact le_rfl
  | i e k =>
   dsimp[zd];split_ifs
   ·exact mul_nonneg (cast_nonneg M) (N.qb _ _)
   ·exact le_rfl
 | i e k =>
  cases w with
  | o b =>
   dsimp[zd];split_ifs
   ·exact mul_nonneg (cast_nonneg M) (N.qb _ _)
   ·exact le_rfl
  | i e₂ k₂ =>
   dsimp[zd];split_ifs
   ·exact mul_nonneg (cast_nonneg M) (N.qb _ _)
   ·exact le_rfl
lemma vm (N:EN V) (M:ℕ) (u:qi N M) :
  zd N M u u=0:=by
 cases u with
 | o a=>rfl
 | i e k=>simp[zd]
lemma wG (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (k:Fin (M - 1)) (w:qi N M):zd N M (qi.i e k) w =
   if w=zF N M e k∨w=zA N M e k then (M:ℝ)*N.qa e.u e.v else 0:=by
 cases w with
 | o v =>
  dsimp[zd]
  have vS:((e.u=v∧k.val=0)∨(e.v=v∧k.val+2=M)) ↔
    (qi.o v=zF N M e k∨qi.o v=zA N M e k):=by
   unfold zF zA
   by_cases h1:k.val=0 <;> by_cases h2:k.val+2=M
   ·have vC:M=2:=by omega
    rw[dif_pos h1,dif_pos h2];simp[h1,vC,eq_comm]
   ·have vC:M≠2:=by omega
    rw[dif_pos h1,dif_neg h2];simp[h1,vC,eq_comm]
   ·rw[dif_neg h1,dif_pos h2];simp[h1,h2,eq_comm]
   ·rw[dif_neg h1,dif_neg h2];simp[h1,h2,eq_comm]
  by_cases h:(e.u=v∧k.val=0)∨(e.v=v∧k.val+2=M)
  ·rw[if_pos h,if_pos (vS.mp h)]
  ·rw[if_neg h,if_neg (mt vS.mpr h)]
 | i e' k' =>
  dsimp[zd]
  have vS:(e=e'∧(k.val+1=k'.val∨k'.val+1=k.val)) ↔
    (qi.i e' k'=zF N M e k∨qi.i e' k'=zA N M e k):=by
   unfold zF zA
   by_cases h1:k.val=0 <;> by_cases h2:k.val+2=M
   ·simp only[dif_pos h1,dif_pos h2];constructor
    ·rintro⟨_,h | h⟩ <;> omega
    ·rintro (h | h) <;> cases h
   ·simp only[dif_pos h1,dif_neg h2];constructor
    ·rintro⟨rfl,h | h⟩
     ·exact Or.inr (congrArg (qi.i e) (Fin.ext (by dsimp;omega)))
     ·omega
    ·rintro (h | h)
     ·cases h
     ·rcases qi.i.inj h with ⟨rfl,hk'⟩
      exact⟨rfl,Or.inl (by have:=congrArg Fin.val hk';dsimp at this;omega)⟩
   ·simp only[dif_neg h1,dif_pos h2];constructor
    ·rintro⟨rfl,h | h⟩
     ·omega
     ·exact Or.inl (congrArg (qi.i e) (Fin.ext (by dsimp;omega)))
    ·rintro (h | h)
     ·rcases qi.i.inj h with ⟨rfl,hk'⟩
      exact⟨rfl,Or.inr (by have:=congrArg Fin.val hk';dsimp at this;omega)⟩
     ·cases h
   ·simp only[dif_neg h1,dif_neg h2];constructor
    ·rintro⟨rfl,h | h⟩
     ·exact Or.inr (congrArg (qi.i e) (Fin.ext (by dsimp;omega)))
     ·exact Or.inl (congrArg (qi.i e) (Fin.ext (by dsimp;omega)))
    ·rintro (h | h)
     ·rcases qi.i.inj h with ⟨rfl,hk'⟩
      exact⟨rfl,Or.inr (by have:=congrArg Fin.val hk';dsimp at this;omega)⟩
     ·rcases qi.i.inj h with ⟨rfl,hk'⟩
      exact⟨rfl,Or.inl (by have:=congrArg Fin.val hk';dsimp at this;omega)⟩
  by_cases h:e=e'∧(k.val+1=k'.val∨k'.val+1=k.val)
  ·rw[if_pos h,if_pos (vS.mp h)]
  ·rw[if_neg h,if_neg (mt vS.mpr h)]
def zi (N:EN V) {M:ℕ} (hM:2≤M) (x y:V) (uo:0<N.qa x y) :
  qp N × Fin (M - 1):=
 if uz:x< y then (⟨x,y,uz,uo⟩,⟨0,by omega⟩)
 else
  have hgt:y< x:=lt_of_le_of_ne (le_of_not_gt uz)
   (fun h=>by rw[h] at uo;linarith [N.qd x])
  (⟨y,x,hgt,by rwa [N.qc]⟩,⟨M - 2,by omega⟩)
lemma va (N:EN V) {M:ℕ} (hM:2≤M) :
  ∀ u w:qi N M,Relation.ReflTransGen (fun a b=>0< zd N M a b) u w:=by
 let R:=Relation.ReflTransGen (fun a b=>0< zd N M a b)
 have vG:(0:ℝ)<(M:ℝ):=by exact_mod_cast (by omega:0<M)
 have q134:∀(e:qp N) (k:Fin (M - 1)),R (qi.o e.u) (qi.i e k):=by
  intro e ⟨k,hk⟩
  induction k with
  | zero =>
   refine Relation.ReflTransGen.single ?_;simp[zd,mul_pos vG e.pos]
  | succ k ih =>
   refine Relation.ReflTransGen.tail (ih (by omega)) ?_
   simp[zd,mul_pos vG e.pos]
 have q101:∀(e:qp N),R (qi.o e.u) (qi.o e.v):=by
  intro e
  refine Relation.ReflTransGen.tail (q134 e ⟨M - 2,by omega⟩) ?_
  have h2:M - 2+2=M:=by omega
  simp[zd,h2,mul_pos vG e.pos]
 have q78:∀ a b,R a b→R b a:=fun a b h=>by
  induction h with
  | refl=>exact Relation.ReflTransGen.refl
  | tail _ vD ih =>
   refine Relation.ReflTransGen.head ?_ ih;rwa [jF]
 have hinl:∀ a b:V,R (qi.o a) (qi.o b):=by
  intro a b;have hN:=N.qf a b
  induction hN with
  | refl=>exact Relation.ReflTransGen.refl
  | @tail x y _ uo ih =>
   refine Relation.ReflTransGen.trans ih ?_
   rcases lt_trichotomy x y with uz | rfl | hgt
   ·exact q101 ⟨x,y,uz,uo⟩
   ·exact Relation.ReflTransGen.refl
   ·exact q78 _ _ (q101 ⟨y,x,hgt,by rwa [N.qc]⟩)
 intro u w
 have hu:∃ a:V,R u (qi.o a):=by
  cases u with
  | o a=>exact⟨a,Relation.ReflTransGen.refl⟩
  | i e k=>exact⟨e.u,q78 _ _ (q134 e k)⟩
 have hw:∃ b:V,R (qi.o b) w:=by
  cases w with
  | o b=>exact⟨b,Relation.ReflTransGen.refl⟩
  | i e k=>exact⟨e.u,q134 e k⟩
 obtain⟨a,ha⟩:=hu;obtain⟨b,hb⟩:=hw;exact ha.trans ((hinl a b).trans hb)
noncomputable def qQ (N:EN V) (M:ℕ) (hM:2≤M):EN (qi N M) where
 qa:=zd N M
 qb:=vi N M
 qc:=jF N M
 qd:=vm N M
 qf:=va N hM
 qe:=by
   let e:(V ⊕ (qp N × Fin (M - 1))) ≃ qi N M:=
     { toFun:=fun s=>match s with | Sum.inl v=>qi.o v | Sum.inr p=>qi.i p.1 p.2
       invFun:=fun u=>match u with | qi.o v=>Sum.inl v | qi.i e k=>Sum.inr (e,k)
       left_inv:=fun s=>by cases s <;> rfl
       right_inv:=fun u=>by cases u <;> rfl }
   have h1:Fintype.card V≤Fintype.card (qi N M):=by
     rw[←Fintype.card_congr e];simp
   exact le_trans N.qe h1
lemma jd (N:EN V) {M:ℕ} (hM:2≤M) (x:V) (f:qi N M→ℝ):∑ w:qi N M,(qQ N M hM).qa (qi.o x) w*f w=∑ y:V,(M:ℝ)*N.qa x y *
       (if uo:0<N.qa x y then f (qi.i (zi N hM x y uo).1 (zi N hM x y uo).2) else 0):=by
 let eEquiv:(V ⊕ (qp N × Fin (M - 1))) ≃ qi N M:=
   { toFun:=fun s=>match s with | Sum.inl v=>qi.o v | Sum.inr p=>qi.i p.1 p.2
     invFun:=fun u=>match u with | qi.o v=>Sum.inl v | qi.i e k=>Sum.inr (e,k)
     left_inv:=fun s=>by cases s <;> rfl
     right_inv:=fun u=>by cases u <;> rfl }
 rw[←sum_comp eEquiv,Fintype.sum_sum_type]
 have uU:∑ y:V,(qQ N M hM).qa (qi.o x) (qi.o y)*f (qi.o y)=0:=by
   simp[qQ,zd]
 change (∑ y:V,(qQ N M hM).qa (qi.o x) (qi.o y)*f (qi.o y))+(∑ p:qp N × Fin (M - 1),(qQ N M hM).qa (qi.o x) (qi.i p.1 p.2)*f (qi.i p.1 p.2))=_;rw[uU,zero_add];let:DecidablePred (fun y:V=>0<N.qa x y):=Classical.decPred _;let S:Finset V:=Finset.univ.filter fun y=>0<N.qa x y;let T:Finset (qp N × Fin (M - 1)):=Finset.univ.filter fun p=>(p.1.u=x∧p.2.val=0)∨(p.1.v=x∧p.2.val+2=M)
 have hL:∑ p:qp N × Fin (M - 1),(qQ N M hM).qa (qi.o x) (qi.i p.1 p.2)*f (qi.i p.1 p.2) =
     ∑ p∈T,(M:ℝ)*N.qa p.1.u p.1.v*f (qi.i p.1 p.2):=by
   rw[←Finset.sum_filter_add_sum_filter_not Finset.univ
     (fun p:qp N × Fin (M - 1)=>(p.1.u=x∧p.2.val=0)∨(p.1.v=x∧p.2.val+2=M))]
   have h2:∑ p∈Finset.univ.filter (fun p:qp N × Fin (M - 1)=>¬((p.1.u=x∧p.2.val=0)∨(p.1.v=x∧p.2.val+2=M))),
       (qQ N M hM).qa (qi.o x) (qi.i p.1 p.2)*f (qi.i p.1 p.2)=0:=
     sum_eq_zero fun p hp=>by
       have q19:=(mem_filter.mp hp).2;simp[qQ,zd,q19]
   rw[h2,add_zero]
   refine sum_congr rfl fun p hp=>by
     have q34:=(mem_filter.mp hp).2;simp[qQ,zd,q34]
 have hR:∑ y:V,(M:ℝ)*N.qa x y*(if uo:0<N.qa x y then f (qi.i (zi N hM x y uo).1 (zi N hM x y uo).2) else 0)=∑ y∈S,(M:ℝ)*N.qa x y *
       (if uo:0<N.qa x y then f (qi.i (zi N hM x y uo).1 (zi N hM x y uo).2) else 0):=by
   rw[←Finset.sum_filter_add_sum_filter_not Finset.univ (fun y:V=>0<N.qa x y)]
   have h2:∑ y∈Finset.univ.filter (fun y:V=>¬(0<N.qa x y)),(M:ℝ)*N.qa x y *
         (if uo:0<N.qa x y then f (qi.i (zi N hM x y uo).1 (zi N hM x y uo).2) else 0)=0:=
     sum_eq_zero fun y hy=>by
       have q19:=(mem_filter.mp hy).2;simp[dif_neg q19]
   rw[h2,add_zero]
 rw[hL,hR]
 symm
 refine Finset.sum_bij (fun y hy=>zi N hM x y (mem_filter.mp hy).2)
   ?_ ?_ ?_ ?_
 · intro y hy;have uo:0<N.qa x y:=(mem_filter.mp hy).2;refine mem_filter.mpr ⟨mem_univ _,?_⟩;unfold zi
   by_cases uz:x< y
   · rw[dif_pos uz];exact Or.inl ⟨rfl,rfl⟩
   · rw[dif_neg uz];exact Or.inr ⟨rfl,by dsimp;omega⟩
 · intro y₁ hy₁ y₂ hy₂ heq;have uo₁:0<N.qa x y₁:=(mem_filter.mp hy₁).2;have uo₂:0<N.qa x y₂:=(mem_filter.mp hy₂).2;unfold zi at heq
   by_cases h1:x< y₁ <;> by_cases h2:x< y₂
   · rw[dif_pos h1,dif_pos h2] at heq;exact congrArg (fun p:qp N × Fin (M - 1)=>p.1.v) heq
   · rw[dif_pos h1,dif_neg h2] at heq;have hxx:x=y₂:=congrArg (fun p:qp N × Fin (M - 1)=>p.1.u) heq
     have hgt:y₂< x:=lt_of_le_of_ne (le_of_not_gt h2)
       (fun h=>by rw[h] at uo₂;linarith [N.qd x])
     exact absurd hxx (ne_of_gt hgt)
   · rw[dif_neg h1,dif_pos h2] at heq;have hxx:y₁=x:=congrArg (fun p:qp N × Fin (M - 1)=>p.1.u) heq
     have hgt:y₁< x:=lt_of_le_of_ne (le_of_not_gt h1)
       (fun h=>by rw[h] at uo₁;linarith [N.qd x])
     exact absurd hxx (ne_of_lt hgt)
   · rw[dif_neg h1,dif_neg h2] at heq;exact congrArg (fun p:qp N × Fin (M - 1)=>p.1.u) heq
 · intro p hp;have q34:=(mem_filter.mp hp).2
   rcases p with ⟨e,k⟩
   rcases q34 with ⟨hx1,hk0⟩ | ⟨hx2,hkM⟩
   · refine⟨e.v,mem_filter.mpr ⟨mem_univ _,by rw[←hx1];exact e.pos⟩,?_⟩
     unfold zi
     have uz:x< e.v:=by rw[←hx1];exact e.lt
     rw[dif_pos uz];exact Prod.ext ((qp.ext_iff _ _).mpr ⟨hx1.symm,rfl⟩) (Fin.ext hk0.symm)
   · refine⟨e.u,mem_filter.mpr ⟨mem_univ _,by rw[←hx2,N.qc];exact e.pos⟩,?_⟩
     unfold zi
     have q19:¬(x< e.u):=not_lt.mpr (le_of_lt (by rw[←hx2];exact e.lt))
     rw[dif_neg q19];refine Prod.ext ((qp.ext_iff _ _).mpr ⟨rfl,hx2.symm⟩) (Fin.ext ?_);dsimp only at hkM;change M - 2=k.val;omega
 · intro y hy;have uo:0<N.qa x y:=(mem_filter.mp hy).2;rw[dif_pos uo];unfold zi
   by_cases uz:x< y
   · rw[dif_pos uz]
   · rw[dif_neg uz];dsimp only;congr 1;congr 1;exact N.qc x y
lemma yY (N:EN V) {M:ℕ} (hM:2≤M) (x:V) :
  (qQ N M hM).qg (qi.o x)=(M:ℝ)*N.qg x:=by
 unfold qg;have h:=jd N hM x (fun _=>(1:ℝ));simp only[mul_one] at h;rw[h,mul_sum];refine sum_congr rfl fun y _=>?_
 by_cases uo:0<N.qa x y
 ·simp[dif_pos uo]
 ·have h0:N.qa x y=0:=le_antisymm (not_lt.mp uo) (N.qb x y);simp[h0]
lemma wH (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (k:Fin (M - 1)) :
  (qQ N M hM).qg (qi.i e k)=2*((M:ℝ)*N.qa e.u e.v):=by
 change ∑ w:qi N M,zd N M (qi.i e k) w=_;simp_rw[wG N hM e k]
 rw[Finset.sum_eq_add (zF N M e k) (zA N M e k)
  (wN N hM e k)]
 ·simp;ring
 ·intro w _ ⟨hneL,hneR⟩;simp[hneL,hneR]
 ·intro h;exact absurd (mem_univ _) h
 ·intro h;exact absurd (mem_univ _) h
lemma wO (N:EN V) {M:ℕ} (hM:2≤M) (v₀:V) (lam₀:{x:V // x≠v₀}→ℝ) (vM₀:∀ x,0≤ lam₀ x) (w₀:{x:V // x≠v₀}→ℝ) (x:{x:V // x≠v₀}):(((qQ N M hM).qB (qi.o v₀)+diagonal (ym N M v₀ lam₀))⁻¹.mulVec (ym N M v₀ w₀)) ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩ =
   ((N.qB v₀+diagonal lam₀)⁻¹.mulVec w₀) x:=by
 let NM:=qQ N M hM;let lamM:=ym N M v₀ lam₀;let wM:=ym N M v₀ w₀
 have vG:(0:ℝ)<(M:ℝ):=by exact_mod_cast (by omega:0<M)
 have q174:∀ u,0≤ lamM u:=fun⟨uval,vA⟩=>by
  cases uval with
  | o v=>exact vM₀ _
  | i _ _=>exact le_rfl
 let M₀:=N.qB v₀+diagonal lam₀;let MM:=NM.qB (qi.o v₀)+diagonal lamM;have hM₀_pd:M₀.PosDef:=N.zH v₀ lam₀ vM₀;have q434:MM.PosDef:=NM.zH (qi.o v₀) lamM q174;let u₀:{x:V // x≠v₀}→ℝ:=M₀⁻¹.mulVec w₀;let uExt:V→ℝ:=qo v₀ u₀;let edgeVal:qp N→ℕ→ℝ:=fun e r=>((M - r:ℕ):ℝ)/(M:ℝ)*uExt e.u+(r:ℝ)/(M:ℝ)*uExt e.v
 let uM:{u:qi N M // u≠qi.o v₀}→ℝ:=fun u =>
  match u with
  | ⟨qi.o v,vA⟩=>u₀ ⟨v,fun hv=>vA (congrArg qi.o hv)⟩
  | ⟨qi.i e k,_⟩=>edgeVal e (k.val+1)
 have uP:∀ v:V,qo (qi.o v₀) uM (qi.o v)=uExt v:=by
  intro v
  by_cases hv:v=v₀
  ·subst hv;simp[qo,uExt]
  ·have vA:(qi.o v:qi N M)≠qi.o v₀:=fun h=>hv (qi.o.inj h);simp[qo,dif_neg hv,uM,uExt]
 have vQ:∀(e:qp N) (k:Fin (M - 1)),
   qo (qi.o v₀) uM (qi.i e k)=edgeVal e (k.val+1):=by
  intro e k;simp[qo,uM]
 have q315:∀(e:qp N) (k:Fin (M - 1)),
   qo (qi.o v₀) uM (zF N M e k)=edgeVal e k.val:=by
  intro e k;unfold zF
  by_cases hk:k.val=0
  ·rw[dif_pos hk,uP,hk];dsimp[edgeVal];simp[div_self vG.ne']
  ·rw[dif_neg hk,vQ];congr 1;dsimp;omega
 have q217:∀(e:qp N) (k:Fin (M - 1)),
   qo (qi.o v₀) uM (zA N M e k)=edgeVal e (k.val+2):=by
  intro e k;unfold zA
  by_cases hk:k.val+2=M
  ·rw[dif_pos hk,uP,hk];dsimp[edgeVal];simp[div_self vG.ne']
  ·rw[dif_neg hk,vQ]
 have q435:MM.mulVec uM=wM:=by
  funext u;dsimp[MM];rw[add_mulVec,Pi.add_apply,mulVec_diagonal,NM.zh (qi.o v₀) uM u]
  rcases u with ⟨uval,vA⟩
  cases uval with
  | o y0 =>
   have ul:y0≠v₀:=fun h=>vA (congrArg qi.o h);have q467:lamM ⟨qi.o y0,vA⟩=lam₀ ⟨y0,ul⟩:=rfl;have hu_x:uM ⟨qi.o y0,vA⟩=u₀ ⟨y0,ul⟩:=rfl;have hw_x:wM ⟨qi.o y0,vA⟩=w₀ ⟨y0,ul⟩:=rfl;rw[q467,hu_x,hw_x]
   have ug:∑ w:qi N M,NM.qa (qi.o y0) w*(qo (qi.o v₀) uM (qi.o y0) - qo (qi.o v₀) uM w) =
     (N.qB v₀).mulVec u₀ ⟨y0,ul⟩:=by
    rw[jd N hM y0 (fun w=>qo (qi.o v₀) uM (qi.o y0) -
     qo (qi.o v₀) uM w),N.zh v₀ u₀ ⟨y0,ul⟩]
    refine sum_congr rfl fun y _=>?_
    by_cases uo:0<N.qa y0 y
    ·rw[dif_pos uo,uP]
     have q456:qo (qi.o v₀) uM
       (qi.i (zi N hM y0 y uo).1 (zi N hM y0 y uo).2) =
       ((M - 1:ℕ):ℝ)/(M:ℝ)*uExt y0+(1:ℝ)/(M:ℝ)*uExt y:=by
      unfold zi
      by_cases uz:y0< y
      ·rw[dif_pos uz,vQ];dsimp[edgeVal];norm_num
      ·rw[dif_neg uz,vQ];dsimp[edgeVal]
       have h1:M - (M - 2+1)=1:=by omega
       have h2:M - 2+1=M - 1:=by omega
       rw[h1,h2];simp only[cast_one];ring
     rw[q456]
     have vK:uExt y0 - (((M - 1:ℕ):ℝ)/(M:ℝ)*uExt y0+(1:ℝ)/(M:ℝ)*uExt y) =
       (1/(M:ℝ))*(uExt y0 - uExt y):=by
      have q438:((M - 1:ℕ):ℝ)=(M:ℝ) - 1:=by
       rw[cast_sub (by omega:1≤M)];simp
      rw[q438];field_simp[vG.ne'];ring
     rw[vK];field_simp[vG.ne'];rfl
    ·have h0:N.qa y0 y=0:=le_antisymm (not_lt.mp uo) (N.qb y0 y);simp[h0]
   rw[ug]
   have hM0u:M₀.mulVec u₀ ⟨y0,ul⟩=w₀ ⟨y0,ul⟩:=by
    dsimp[u₀];rw[mulVec_mulVec,mul_nonsing_inv M₀ (isUnit_iff_ne_zero.mpr hM₀_pd.det_pos.ne'),one_mulVec]
   simpa[M₀,add_mulVec,mulVec_diagonal] using hM0u
  | i e k =>
   have q263:lamM ⟨qi.i e k,vA⟩=0:=rfl;have uT:wM ⟨qi.i e k,vA⟩=0:=rfl;rw[q263,zero_mul,add_zero,uT]
   have q241:∀ w:qi N M,NM.qa (qi.i e k) w =
     if w=zF N M e k∨w=zA N M e k then (M:ℝ)*N.qa e.u e.v else 0:=
    wG N hM e k
   simp_rw[q241]
   rw[Finset.sum_eq_add (zF N M e k) (zA N M e k)
    (wN N hM e k)]
   ·simp only[true_or,or_true,↓reduceIte,vQ,q315,q217];dsimp[edgeVal]
    have hk1:k.val+1≤M:=by omega
    have hk2:k.val+2≤M:=by omega
    have hk0:k.val≤M:=by omega
    have q447:((M - k.val:ℕ):ℝ)=(M:ℝ) - (k.val:ℝ):=by rw[cast_sub hk0]
    have q448:((M - (k.val+1):ℕ):ℝ)=(M:ℝ) - ((k.val:ℝ)+1):=by
     rw[cast_sub hk1];push_cast;ring
    have q449:((M - (k.val+2):ℕ):ℝ)=(M:ℝ) - ((k.val:ℝ)+2):=by
     rw[cast_sub hk2];push_cast;ring
    rw[q447,q448,q449];push_cast;field_simp[vG.ne'];ring
   ·intro w _ ⟨hneL,hneR⟩;simp[hneL,hneR]
   ·intro h;exact absurd (mem_univ _) h
   ·intro h;exact absurd (mem_univ _) h
 have q367:MM⁻¹.mulVec wM=uM:=by
  rw[←q435,mulVec_mulVec,nonsing_inv_mul MM (isUnit_iff_ne_zero.mpr q434.det_pos.ne'),one_mulVec]
 change (MM⁻¹.mulVec wM) ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩=u₀ x;rw[q367]
lemma vb (N:EN V) {M:ℕ} (hM:2≤M) (v₀:V) (x y:{x:V // x≠v₀}):(qQ N M hM).qD (qi.o v₀) ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩
   ⟨qi.o y.1,fun h=>y.2 (qi.o.inj h)⟩=N.qD v₀ x y:=by
 have h:=N.wO hM v₀ (fun _=>0) (fun _=>le_rfl) (Pi.single y (1:ℝ)) x
 have q263:ym N M v₀ (fun _=>(0:ℝ))=0:=by
  funext ⟨uval,vA⟩;cases uval <;> rfl
 have q320:ym N M v₀ (Pi.single y (1:ℝ))=Pi.single (⟨qi.o y.1,fun h=>y.2 (qi.o.inj h)⟩ :
    {u:qi N M // u≠qi.o v₀}) (1:ℝ):=by
  funext ⟨uval,vA⟩
  cases uval with
  | o v =>
   dsimp only[ym]
   by_cases hvy:v=y.1
   ·subst hvy;simp
   ·have hne1:(⟨v,fun hv=>vA (congrArg qi.o hv)⟩:{x:V // x≠v₀})≠y:=fun h=>hvy (congrArg Subtype.val h)
    have q35:(⟨qi.o v,vA⟩:{u:qi N M // u≠qi.o v₀}) ≠
      ⟨qi.o y.1,fun h=>y.2 (qi.o.inj h)⟩:=
     fun h=>hvy (qi.o.inj (congrArg Subtype.val h))
    simp[Pi.single_eq_of_ne hne1,Pi.single_eq_of_ne q35]
  | i e k =>
   dsimp only[ym]
   have q35:(⟨qi.i e k,vA⟩:{u:qi N M // u≠qi.o v₀}) ≠
     ⟨qi.o y.1,fun h=>y.2 (qi.o.inj h)⟩:=by
    intro h;have h2:=congrArg Subtype.val h;cases h2
   simp
 rw[q263,q320] at h
 have q13:diagonal (0:{u:qi N M // u≠qi.o v₀}→ℝ)=0:=by
  ext i j;simp[diagonal]
 have hdiag0':diagonal (fun _:{x:V // x≠v₀}=>(0:ℝ))=0:=by
  ext i j;simp[diagonal]
 rw[q13,hdiag0',add_zero,add_zero] at h;simpa[qD,Matrix.mulVec_single,mul_one] using h
def qJ (N:EN V) (M:ℕ) (v₀:V)
  (f:{u:qi N M // u≠qi.o v₀}→ℝ):{x:V // x≠v₀}→ℝ:=
 fun x=>f ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩
lemma kg (N:EN V) {M:ℕ} (hM:2≤M) (v₀:V) {t:ℝ} (ht:0≤ t):((qQ N M hM).qr (qi.o v₀) t).map (qJ N M v₀) =
   N.qr v₀ t:=by
 let NM:=qQ N M hM;have:IsProbabilityMeasure (NM.qr (qi.o v₀) t):=NM.zl (qi.o v₀) ht;have:IsProbabilityMeasure (N.qr v₀ t):=N.zl v₀ ht;have vL:Measurable (qJ N M v₀):=measurable_pi_lambda _ fun x=>measurable_pi_apply _;have:IsProbabilityMeasure ((NM.qr (qi.o v₀) t).map (qJ N M v₀)):=isProbabilityMeasure_map vL.aemeasurable
 have un:MeasurableSet {ℓ:{x:V // x≠v₀}→ℝ | ∀ x,0≤ℓ x}ᶜ:=by
  have ut:{ℓ:{x:V // x≠v₀}→ℝ | ∀ x,0≤ℓ x}=Set.univ.pi (fun _=>Ici (0:ℝ)):=by
   ext ℓ;simp[Pi.le_def]
  rw[ut];exact (MeasurableSet.univ_pi fun _=>measurableSet_Ici).compl
 have q158:((NM.qr (qi.o v₀) t).map (qJ N M v₀))
   {ℓ | ∀ x,0≤ℓ x}ᶜ=0:=by
  rw[map_apply vL un];refine measure_mono_null (fun f hf=>?_) (NM.yq (qi.o v₀) t);simp only[mem_preimage,Set.mem_compl_iff,mem_ofPred_eq,not_forall,qJ] at hf ⊢;obtain⟨x,hx⟩:=hf;exact⟨⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩,hx⟩
 refine kc q158 (N.yq v₀ t) fun lam₀ vM₀=>?_
 rw[lintegral_map (by fun_prop) vL]
 let lamM:=ym N M v₀ lam₀
 have q174:∀ u,0≤ lamM u:=fun⟨uval,vA⟩=>by
  cases uval with
  | o v=>exact vM₀ _
  | i _ _=>exact le_rfl
 let emb:{x:V // x≠v₀}→{u:qi N M // u≠qi.o v₀}:=fun x=>⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩
 have q246:Injective emb:=fun x y h =>
  ext (qi.o.inj (congrArg Subtype.val h))
 have q29:∀(g:{u:qi N M // u≠qi.o v₀}→ℝ),(∀ u:{u:qi N M // u≠qi.o v₀},(∀ x,u≠emb x)→ g u=0) →
   ∑ u,g u=∑ x:{x:V // x≠v₀},g (emb x):=by
  intro g hg;rw[←sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  ·rw[Finset.sum_image (fun a _ b _ h=>q246 h)]
  ·intro u _ hu;refine hg u fun x hx=>hu (Finset.mem_image.mpr ⟨x,mem_univ x,hx.symm⟩)
 have ug:∀ f:{u:qi N M // u≠qi.o v₀}→ℝ,∑ x:{x:V // x≠v₀},lam₀ x*qJ N M v₀ f x =
   ∑ u:{u:qi N M // u≠qi.o v₀},lamM u*f u:=by
  intro f
  symm
  refine q29 (fun u=>lamM u*f u) fun⟨uval,vA⟩ hu=>?_
  cases uval with
  | o v=>exact absurd rfl (hu ⟨v,fun h=>vA (congrArg qi.o h)⟩)
  | i _ _=>simp[lamM,ym]
 have vH:∀ f:{u:qi N M // u≠qi.o v₀}→ℝ,ofReal (exp (-∑ x,lam₀ x*qJ N M v₀ f x)) =
   ofReal (exp (-∑ u,lamM u*f u)):=fun f=>by rw[ug f]
 rw[lintegral_congr vH,NM.yl (qi.o v₀) ht lamM q174,N.yl v₀ ht lam₀ vM₀];congr 2;congr 1;rw[←NM.ww (qi.o v₀) lamM q174,←N.ww v₀ lam₀ vM₀];simp only[sub_mulVec,dotProduct_sub]
 have q79:dotProduct (fun _=>(1:ℝ)) ((diagonal lamM).mulVec (fun _=>1)) =
   dotProduct (fun _=>(1:ℝ)) ((diagonal lam₀).mulVec (fun _=>1)):=by
  simp only[dotProduct,mulVec_diagonal,one_mul,mul_one];refine q29 lamM fun⟨uval,vA⟩ hu=>?_
  cases uval with
  | o v=>exact absurd rfl (hu ⟨v,fun h=>vA (congrArg qi.o h)⟩)
  | i _ _=>rfl
 have pR:dotProduct (fun _=>(1:ℝ))
   ((diagonal lamM*(NM.qB (qi.o v₀)+diagonal lamM)⁻¹*diagonal lamM).mulVec (fun _=>1)) =
   dotProduct (fun _=>(1:ℝ))
   ((diagonal lam₀*(N.qB v₀+diagonal lam₀)⁻¹*diagonal lam₀).mulVec (fun _=>1)):=by
  have q353:(diagonal lamM).mulVec (fun _=>(1:ℝ))=lamM:=by
   funext u;simp[mulVec_diagonal]
  have hdiag1₀:(diagonal lam₀).mulVec (fun _=>(1:ℝ))=lam₀:=by
   funext x;simp[mulVec_diagonal]
  simp only[Matrix.mul_assoc,←mulVec_mulVec,q353,hdiag1₀,dotProduct,mulVec_diagonal,one_mul];rw[q29 (fun u=>lamM u*((NM.qB (qi.o v₀)+diagonal lamM)⁻¹.mulVec lamM) u)]
  ·refine sum_congr rfl fun x _=>?_
   exact congrArg (lam₀ x*·) (N.wO hM v₀ lam₀ vM₀ lam₀ x)
  ·intro ⟨uval,vA⟩ hu
   cases uval with
   | o v=>exact absurd rfl (hu ⟨v,fun h=>vA (congrArg qi.o h)⟩)
   | i _ _=>simp[lamM,ym]
 rw[q79,pR]
lemma kO (N:EN V) {M:ℕ} (hM:2≤M) (v₀:V):((qQ N M hM).qv (qi.o v₀)).map (qJ N M v₀) =
     N.qv v₀:=by
 let I₀:={x:V // x≠v₀}
 let IM:={u:qi N M // u≠qi.o v₀}
 let NM:=qQ N M hM;let toE:(I₀→ℝ) ≃ᵐ EuclideanSpace ℝ I₀:=(EuclideanSpace.equiv I₀ ℝ).symm.toHomeomorph.toMeasurableEquiv;have vL:Measurable (qJ N M v₀):=measurable_pi_lambda _ fun x=>measurable_pi_apply _;have:IsProbabilityMeasure (NM.qv (qi.o v₀)):=NM.gffMeasure_isProbabilityMeasure (qi.o v₀);have:IsProbabilityMeasure ((NM.qv (qi.o v₀)).map (qJ N M v₀)):=isProbabilityMeasure_map vL.aemeasurable;let μ₁:Measure (EuclideanSpace ℝ I₀):=((NM.qv (qi.o v₀)).map (qJ N M v₀)).map toE;let μ₂:Measure (EuclideanSpace ℝ I₀):=(N.qv v₀).map toE;have:IsProbabilityMeasure μ₁:=isProbabilityMeasure_map toE.measurable.aemeasurable;have:IsProbabilityMeasure μ₂:=isProbabilityMeasure_map toE.measurable.aemeasurable
 have q42:∀ {J:Type u} [Fintype J] [DecidableEq J] (R:Matrix I₀ J ℝ) (ξ:EuclideanSpace ℝ I₀),charFun ((qu J).map (fun z=>toE (R.mulVec z))) ξ =
       Complex.exp (-((dotProduct (EuclideanSpace.equiv I₀ ℝ ξ) ((R*Rᵀ).mulVec (EuclideanSpace.equiv I₀ ℝ ξ)):ℝ):ℂ)/2):=by
   intro J _ _ R ξ;let u:I₀→ℝ:=EuclideanSpace.equiv I₀ ℝ ξ
   have q205:Measurable (fun z:J→ℝ=>toE (R.mulVec z)):=toE.measurable.comp (measurable_pi_lambda _ fun x=>by fun_prop)
   rw[charFun_apply,integral_map q205.aemeasurable (by fun_prop)]
   have ue:∀ z:J→ℝ,inner ℝ (toE (R.mulVec z)) ξ=dotProduct (Rᵀ.mulVec u) z:=by
     intro z
     have h1:inner ℝ (toE (R.mulVec z)) ξ=∑ x:I₀,(R.mulVec z x)*u x:=by
       simp[toE,u,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,mul_comm]
     rw[h1];change dotProduct (R.mulVec z) u=dotProduct (Rᵀ.mulVec u) z;rw[dotProduct_comm,dotProduct_mulVec,←mulVec_transpose]
   simp_rw[ue]
   have q198:(fun z:J→ℝ=>Complex.exp ((dotProduct (Rᵀ.mulVec u) z:ℝ)*Complex.I)) =
       fun z:J→ℝ=>∏ j:J,Complex.exp ((((Rᵀ.mulVec u j:ℝ)*z j:ℝ):ℂ)*Complex.I):=by
     funext z;rw[←Complex.exp_sum];congr 1;simp[dotProduct,Complex.ofReal_sum,sum_mul]
   rw[q198];unfold qu;rw[integral_fintype_prod_eq_prod (fun j x=>Complex.exp ((((Rᵀ.mulVec u j:ℝ)*x:ℝ):ℂ)*Complex.I))]
   have hj:∀ j:J,∫ x:ℝ,Complex.exp ((((Rᵀ.mulVec u j:ℝ)*x:ℝ):ℂ)*Complex.I) ∂(gaussianReal 0 1) =
       Complex.exp (-(((Rᵀ.mulVec u j:ℝ):ℂ)^2)/2):=by
     intro j;have hcf:=charFun_gaussianReal (μ:=(0:ℝ)) (v:=1) (Rᵀ.mulVec u j);rw[charFun_apply_real] at hcf;simpa[mul_comm,Complex.ofReal_mul,neg_div] using hcf
   simp_rw[hj,←Complex.exp_sum];congr 1
   have q416:∑ j:J,(Rᵀ.mulVec u j)^2=dotProduct u ((R*Rᵀ).mulVec u):=by
     have h1:∑ j:J,(Rᵀ.mulVec u j)^2=dotProduct (Rᵀ.mulVec u) (Rᵀ.mulVec u):=by
       simp[dotProduct,sq]
     rw[h1,dotProduct_mulVec,Matrix.vecMul_transpose,mulVec_mulVec,dotProduct_comm]
   rw[←q416,Complex.ofReal_sum,←Finset.sum_div,←sum_neg_distrib];congr 1
   refine sum_congr rfl fun j _=>by push_cast;ring
 let R₁:Matrix I₀ IM ℝ:=Matrix.of fun x j=>NM.qF (qi.o v₀) ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩ j;let R₂:Matrix I₀ I₀ ℝ:=N.qF v₀
 have q530:R₁*R₁ᵀ=R₂*R₂ᵀ:=by
   ext x y
   have h1:(R₁*R₁ᵀ) x y=(NM.qF (qi.o v₀)*(NM.qF (qi.o v₀))ᵀ)
       ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩ ⟨qi.o y.1,fun h=>y.2 (qi.o.inj h)⟩:=by
     simp[R₁,mul_apply];rfl
   have h2:NM.qF (qi.o v₀)*(NM.qF (qi.o v₀))ᵀ=NM.qD (qi.o v₀):=zu _ _;have h3:R₂*R₂ᵀ=N.qD v₀:=zu _ _;rw[h1,h2,h3];exact N.vb hM v₀ x y
 have hμ₁_eq:μ₁=(qu IM).map (fun z=>toE (R₁.mulVec z)):=by
   dsimp[μ₁,qv]
   rw[map_map toE.measurable vL,map_map (toE.measurable.comp vL) (by fun_prop)]
   rfl
 have hμ₂_eq:μ₂=(qu I₀).map (fun z=>toE (R₂.mulVec z)):=by
   dsimp[μ₂,qv]
   rw[map_map toE.measurable (by fun_prop)]
   rfl
 have hμ_eq:μ₁=μ₂:=by
   refine Measure.ext_of_charFun ?_;funext ξ;rw[hμ₁_eq,hμ₂_eq,q42 R₁ ξ,q42 R₂ ξ,q530]
 have q407:∀ ρ:Measure (I₀→ℝ),(ρ.map toE).map toE.symm=ρ:=fun ρ=>by
   rw[map_map toE.symm.measurable toE.measurable];simp
 calc ((NM.qv (qi.o v₀)).map (qJ N M v₀))
     = μ₁.map toE.symm:=(q407 _).symm
   _=μ₂.map toE.symm:=congrArg (Measure.map toE.symm) hμ_eq
   _=N.qv v₀:=q407 _
end Subdiv
end EN
end M0
end

section
open scoped BigOperators ENNReal
namespace M0
open MeasureTheory ProbabilityTheory OMA.S_mo_50137
section NBHarmonic
noncomputable def qh (n:ℕ):ℝ:=∑ j∈range n,(1:ℝ)/((j+1:ℕ):ℝ)
lemma vx:qh 1=1:=by simp[qh]
lemma wf (n:ℕ):0≤ qh n:=sum_nonneg fun _ _=>by positivity
lemma vq:Monotone qh:=fun _ _ pH=>Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono pH) fun _ _ _=>by positivity
lemma kQ:∀ n:ℕ,1≤ n→ qh n≤1+log (n:ℝ):=by
 intro n hn
 induction n with
 | zero=>omega
 | succ k ih =>
  cases k with
  | zero=>simp[qh]
  | succ m =>
   have hih:=ih (by omega)
   have vD:qh (m+2)=qh (m+1)+1/((m+2:ℕ):ℝ):=by
    unfold qh;rw[sum_range_succ]
   have q51:(0:ℝ)<((m+1:ℕ):ℝ):=by positivity
   have q21:(0:ℝ)<((m+2:ℕ):ℝ):=by positivity
   have uR:=Real.log_le_sub_one_of_pos (div_pos q51 q21);rw[log_div q51.ne' q21.ne'] at uR
   have vK:((m+1:ℕ):ℝ)/((m+2:ℕ):ℝ) - 1=-((1:ℝ)/((m+2:ℕ):ℝ)):=by
    push_cast;field_simp[q21.ne'];ring
   linarith
lemma ve (n:ℕ) (hn:1≤ n) {μ:ℝ} (hμ:0<μ) :
  qh n≤ log μ+(n:ℝ)/μ:=by
 have q280:(0:ℝ)<(n:ℝ):=by positivity
 have h1:=kQ n hn;have h2:=Real.log_le_sub_one_of_pos (div_pos q280 hμ);rw[log_div q280.ne' hμ.ne'] at h2;linarith
lemma zQ {f:ℝ→ℝ} (hf:ContinuousOn f (Icc 0 1)) (hnn:∀ s∈Ioo (0:ℝ) 1,0≤ f s):(∫⁻ s in Ioo (0:ℝ) 1,ofReal (f s)) =
   ofReal (∫ s in (0:ℝ)..1,f s):=by
 rw[intervalIntegral.integral_of_le (zero_le_one:(0:ℝ)≤1),MeasureTheory.integral_Ioc_eq_integral_Ioo]
 exact (ofReal_integral_eq_lintegral_ofReal
  (hf.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
  ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall hnn))).symm
lemma jn (n:ℕ):ofReal (qh n) =
   ∫⁻ s in Ioo (0:ℝ) 1,ofReal (∑ j∈range n,s^j):=by
 have q69:∫ s in (0:ℝ)..1,(∑ j∈range n,s^j)=qh n:=by
  rw[intervalIntegral.integral_finsetSum fun j _=>(continuous_pow j).intervalIntegrable 0 1];unfold qh
  refine sum_congr rfl fun j _=>by rw[integral_pow];norm_num
 have q10:Continuous (fun s:ℝ=>∑ j∈range n,s^j):=by fun_prop
 rw[←q69,zQ q10.continuousOn
  (fun s hs=>sum_nonneg fun _ _=>pow_nonneg hs.1.le _)]
noncomputable def qZ (p:ℝ) {u:ℕ} (c:Fin u→ℕ):ℝ:=∏ j:Fin u,p*(1 - p)^(c j)
lemma yZ {p:ℝ} (uc:0≤ p) (uV:p≤1) {u:ℕ} (c:Fin u→ℕ) :
  0≤ qZ p c:=
 prod_nonneg fun _ _=>mul_nonneg uc (pow_nonneg (by linarith) _)
lemma je {p:ℝ} {u:ℕ} (c:Fin u→ℕ) :
  qZ p c=p^u*(1 - p)^(∑ j:Fin u,c j):=by
 unfold qZ;rw[prod_mul_distrib,Finset.prod_const,card_univ,card_fin,Finset.prod_pow_eq_pow_sum]
lemma yR (u:ℕ) {p s:ℝ} (uc:0< p) (uV:p<1) (pZ:0≤ s) (hs1:s≤1):(∑' c:Fin u→ℕ,ofReal (qZ p c*s^(∑ j:Fin u,c j))) =
   ofReal ((p/(1 - (1 - p)*s))^u):=by
 have hqs0:0≤(1 - p)*s:=mul_nonneg (by linarith) pZ
 have hqs1:(1 - p)*s<1:=by nlinarith
 have q11:0<1 - (1 - p)*s:=by linarith
 have ub:∀ c:Fin u→ℕ,ofReal (qZ p c*s^(∑ j:Fin u,c j)) =
    ∏ j:Fin u,ofReal (p*((1 - p)*s)^(c j)):=fun c=>by
  rw[←ofReal_prod_of_nonneg fun j _=>mul_nonneg uc.le (pow_nonneg hqs0 _)];congr 1;rw[je,prod_mul_distrib,Finset.prod_const,card_univ,card_fin];simp_rw[mul_pow,prod_mul_distrib,Finset.prod_pow_eq_pow_sum];ring
 simp_rw[ub];rw[EN.zK (fun m=>ofReal (p*((1 - p)*s)^m)) u]
 have pa:(∑' m:ℕ,ofReal (p*((1 - p)*s)^m)) =
   ofReal (p/(1 - (1 - p)*s)):=by
  have ua:HasSum (fun m:ℕ=>p*((1 - p)*s)^m) (p*(1 - (1 - p)*s)⁻¹):=(hasSum_geometric_of_lt_one hqs0 hqs1).mul_left p;rw[←ofReal_tsum_of_nonneg (fun m=>mul_nonneg uc.le (pow_nonneg hqs0 m)) ua.summable,ua.tsum_eq,div_eq_mul_inv]
 rw[pa,ofReal_pow (div_nonneg uc.le q11.le)]
lemma yJ (u:ℕ) {p:ℝ} (uc:0< p) (uV:p<1) :
  (∑' c:Fin u→ℕ,ofReal (qZ p c))=1:=by
 have h:=yR u uc uV zero_le_one le_rfl;simp only[one_pow,mul_one,sub_sub_cancel,div_self uc.ne',ofReal_one] at h;exact h
noncomputable def zm (p:ℝ) (u:ℕ) (g:ℕ→E0):E0:=∑' c:Fin u→ℕ,ofReal (qZ p c)*g (1+∑ j:Fin u,c j)
lemma wo {p:ℝ} (uc:0< p) (uV:p<1) (u:ℕ) (a:E0) :
  zm p u (fun _=>a)=a:=by
 unfold zm;rw[ENNReal.tsum_mul_right,yJ u uc uV,one_mul]
lemma kG (p:ℝ) (u:ℕ) (g₁ g₂:ℕ→E0) :
  zm p u (fun n=>g₁ n+g₂ n)=zm p u g₁+zm p u g₂:=by
 unfold zm;simp_rw[mul_add,ENNReal.tsum_add]
lemma wP (p:ℝ) (u:ℕ) (a:E0) (g:ℕ→E0) :
  zm p u (fun n=>a*g n)=a*zm p u g:=by
 unfold zm;rw[←ENNReal.tsum_mul_left];congr 1;funext _;ring
lemma vv {p s:ℝ} (uc:0< p) (uV:p<1) (pZ:0≤ s) (hs1:s≤1) (u:ℕ):zm p u (fun n=>ofReal (s^n)) =
   ofReal (s*(p/(1 - (1 - p)*s))^u):=by
 unfold zm
 have vH:∀ c:Fin u→ℕ,ofReal (qZ p c)*ofReal (s^(1+∑ j:Fin u,c j)) =
    ofReal s*ofReal (qZ p c*s^(∑ j:Fin u,c j)):=fun c=>by
  rw[←ofReal_mul (yZ uc.le uV.le c),←ofReal_mul pZ];congr 1;rw[pow_add,pow_one];ring
 simp_rw[vH,ENNReal.tsum_mul_left,yR u uc uV pZ hs1,←ofReal_mul pZ]
lemma vw {p:ℝ} (uc:0< p) (uV:p<1):∀ u:ℕ,zm p u (fun n=>(n:E0)) =
     ofReal (1+(u:ℝ)*((1 - p)/p)):=by
 have pI:0≤1 - p:=by linarith
 have hq1:1 - p<1:=by linarith
 have q461:(∑' m:ℕ,ofReal (p*(1 - p)^m)*(m:E0)) =
     ofReal ((1 - p)/p):=by
   have ua:HasSum (fun m:ℕ=>(m:ℝ)*(1 - p)^m) ((1 - p)/(1 - (1 - p))^2):=by
     simpa using hasSum_coe_mul_geometric_of_norm_lt_one (r:=1 - p)
       (by rw[Real.norm_of_nonneg pI];exact hq1)
   have h1:=ua.mul_left p
   have heq:p*((1 - p)/(1 - (1 - p))^2)=(1 - p)/p:=by
     have:1 - (1 - p)=p:=by ring
     rw[this];field_simp[uc.ne']
   rw[heq] at h1
   have vJ:HasSum (fun m:ℕ=>p*(1 - p)^m*(m:ℝ)) ((1 - p)/p):=h1.congr_fun fun m=>by ring
   have vH:∀ m:ℕ,ofReal (p*(1 - p)^m)*(m:E0) =
       ofReal (p*(1 - p)^m*(m:ℝ)):=fun m=>by
     rw[←ofReal_natCast,←ofReal_mul (mul_nonneg uc.le (pow_nonneg pI m))]
   simp_rw[vH]
   rw[←ofReal_tsum_of_nonneg (fun m=>by positivity) vJ.summable,vJ.tsum_eq]
 have q460:(∑' m:ℕ,ofReal (p*(1 - p)^m))=1:=by
   have ua:=(hasSum_geometric_of_lt_one pI hq1).mul_left p
   have heq:p*(1 - (1 - p))⁻¹=1:=by
     have:1 - (1 - p)=p:=by ring
     rw[this,mul_inv_cancel₀ uc.ne']
   rw[heq] at ua;rw[←ofReal_tsum_of_nonneg (fun m=>mul_nonneg uc.le (pow_nonneg pI m)) ua.summable,ua.tsum_eq,ofReal_one]
 have q156:∀ u:ℕ,(∑' c:Fin u→ℕ,ofReal (qZ p c)*((∑ j:Fin u,c j:ℕ):E0)) =
       ofReal ((u:ℝ)*((1 - p)/p)):=by
   intro u
   induction u with
   | zero=>simp[tsum_fintype]
   | succ u ih =>
     let e:(Fin (u+1)→ℕ) ≃ ℕ × (Fin u→ℕ):=
       { toFun:=fun f=>(f 0,fun i=>f i.succ)
         invFun:=fun q=>cons q.1 q.2
         left_inv:=fun f=>by funext i;refine Fin.cases ?_ ?_ i <;> simp
         right_inv:=fun⟨a,g⟩=>by simp }
     rw[←e.symm.tsum_eq,tsum_prod']
     have ub:∀(a:ℕ) (g:Fin u→ℕ),ofReal (qZ p (e.symm (a,g)))*((∑ j:Fin (u+1),e.symm (a,g) j:ℕ):E0)=(ofReal (p*(1 - p)^a)*(a:E0))*ofReal (qZ p g)+ofReal (p*(1 - p)^a) *
           (ofReal (qZ p g)*((∑ j:Fin u,g j:ℕ):E0)):=fun a g=>by
       have hnb:qZ p (e.symm (a,g))=p*(1 - p)^a*qZ p g:=by
         simp[e,qZ,Fin.prod_univ_succ]
       have hs:(∑ j:Fin (u+1),e.symm (a,g) j)=a+∑ j:Fin u,g j:=by
         simp[e,Fin.sum_univ_succ]
       rw[hnb,hs,ofReal_mul (mul_nonneg uc.le (pow_nonneg pI a)),cast_add,mul_add];ring
     simp_rw[ub,ENNReal.tsum_add,ENNReal.tsum_mul_left,yJ u uc uV,mul_one,ih,ENNReal.tsum_mul_right,q461,q460,one_mul]
     rw[←ofReal_add (div_nonneg pI uc.le)
       (mul_nonneg (cast_nonneg u) (div_nonneg pI uc.le))]
     congr 1;push_cast;ring
 intro u;unfold zm;simp_rw[cast_add,cast_one,mul_add,mul_one,ENNReal.tsum_add,yJ u uc uV,q156 u]
 rw[←ofReal_one,←ofReal_add zero_le_one
   (mul_nonneg (cast_nonneg u) (div_nonneg pI uc.le))]
private lemma zZ (n:ℕ) {t:ℝ} (ht1:t<1):HasDerivAt (fun x=>-log (1 - x) - ∑ j∈range n,x^(j+1)/((j+1:ℕ):ℝ))
   (t^n/(1 - t)) t:=by
 have h1t:0<1 - t:=by linarith
 have pX:HasDerivAt (fun x=>-log (1 - x)) (1/(1 - t)) t:=by
  have h:HasDerivAt (fun x=>-log (1 - x)) (-(-1/(1 - t))) t:=(((hasDerivAt_id t).const_sub (1:ℝ)).log h1t.ne').neg
  exact h.congr_deriv (by field_simp[h1t.ne'])
 have hd2:HasDerivAt (fun x=>∑ j∈range n,x^(j+1)/((j+1:ℕ):ℝ))
   (∑ j∈range n,t^j) t:=
  HasDerivAt.fun_sum fun j _=>by
   have h:=(hasDerivAt_pow (j+1) t).div_const ((j+1:ℕ):ℝ);refine h.congr_deriv ?_;rw[add_sub_cancel]
   have vA:((j+1:ℕ):ℝ)≠0:=by positivity
   field_simp[vA]
 refine (pX.fun_sub hd2).congr_deriv ?_;rw[geom_sum_eq ht1.ne];field_simp[h1t.ne',sub_ne_zero.mpr ht1.ne];ring
lemma vo {p:ℝ} (hp:1/2≤ p) (uV:p<1) {u:ℕ} (hu:1≤ u):ofReal (qh u) ≤
     zm p u (fun n=>ofReal (qh n))+ofReal (log (p/(1 - p))):=by
 have uc:0< p:=by linarith
 have pI:0<1 - p:=by linarith
 set q:ℝ:=1 - p
 have q176:zm p u (fun n=>ofReal (qh n))=∫⁻ s in Ioo (0:ℝ) 1,
       ofReal ((1 - s*(p/(1 - q*s))^u)/(1 - s)):=by
   unfold zm
   have ub:∀ c:Fin u→ℕ,ofReal (qZ p c)*ofReal (qh (1+∑ j,c j))=∫⁻ s in Ioo (0:ℝ) 1,
           ofReal (qZ p c)*ofReal (∑ j∈range (1+∑ j,c j),s^j):=fun c=>by
     rw[jn,←lintegral_const_mul _ (by fun_prop)]
   simp_rw[ub]
   rw[←lintegral_tsum fun c=>(by fun_prop:Measurable _).aemeasurable]
   refine setLIntegral_congr_fun measurableSet_Ioo fun s hs=>?_;have pZ:0≤ s:=hs.1.le;have hs1:s<1:=hs.2
   have h1s:0<1 - s:=by linarith
   have q11:0<1 - q*s:=by nlinarith
   have q200:∀ n:ℕ,∑ j∈range n,s^j=(1 - s^n)/(1 - s):=fun n=>by
     rw[geom_sum_eq hs1.ne];field_simp[h1s.ne',sub_ne_zero.mpr hs1.ne];ring
   have vH:∀ c:Fin u→ℕ,ofReal (qZ p c)*ofReal (∑ j∈range (1+∑ j,c j),s^j)+ofReal (qZ p c*s^(1+∑ j,c j)/(1 - s)) =
       ofReal (qZ p c/(1 - s)):=fun c=>by
     rw[←ofReal_mul (yZ uc.le uV.le c),←ofReal_add (mul_nonneg (yZ uc.le uV.le c)
         (sum_nonneg fun _ _=>pow_nonneg pZ _))
         (div_nonneg (mul_nonneg (yZ uc.le uV.le c) (pow_nonneg pZ _)) h1s.le)]
     congr 1;rw[q200];field_simp[h1s.ne'];ring
   have q307:(∑' c:Fin u→ℕ,ofReal (qZ p c)*ofReal (∑ j∈range (1+∑ j,c j),s^j)) +
       ofReal (s*(p/(1 - q*s))^u/(1 - s))=ofReal (1/(1 - s)):=by
     have q390:ofReal (s*(p/(1 - q*s))^u/(1 - s)) =
         ∑' c:Fin u→ℕ,ofReal (qZ p c*s^(1+∑ j,c j)/(1 - s)):=by
       have h1:∀ c:Fin u→ℕ,ofReal (qZ p c*s^(1+∑ j,c j)/(1 - s)) =
             ofReal (s/(1 - s))*ofReal (qZ p c*s^(∑ j,c j)):=fun c=>by
         rw[←ofReal_mul (div_nonneg pZ h1s.le)];congr 1;rw[pow_add,pow_one];ring
       simp_rw[h1,ENNReal.tsum_mul_left,yR u uc uV pZ hs1.le,←ofReal_mul (div_nonneg pZ h1s.le)];congr 1;ring
     rw[q390,←ENNReal.tsum_add];simp_rw[vH]
     have hdiv:∀ c:Fin u→ℕ,ofReal (qZ p c/(1 - s)) =
         ofReal (1/(1 - s))*ofReal (qZ p c):=fun c=>by
       rw[←ofReal_mul (div_nonneg zero_le_one h1s.le)];congr 1;ring
     simp_rw[hdiv,ENNReal.tsum_mul_left,yJ u uc uV,mul_one]
   have pD:ofReal ((1 - s*(p/(1 - q*s))^u)/(1 - s)) +
       ofReal (s*(p/(1 - q*s))^u/(1 - s))=ofReal (1/(1 - s)):=by
     have q604:p/(1 - q*s)≤1:=(div_le_one q11).mpr (by nlinarith)
     have hnum:0≤1 - s*(p/(1 - q*s))^u:=by
       have pl:(p/(1 - q*s))^u≤1:=pow_le_one₀ (div_nonneg uc.le q11.le) q604;nlinarith
     rw[←ofReal_add (div_nonneg hnum h1s.le)
       (div_nonneg (mul_nonneg pZ (pow_nonneg (div_nonneg uc.le q11.le) u)) h1s.le)]
     congr 1;ring
   exact (ENNReal.add_left_inj ofReal_ne_top).mp (q307.trans pD.symm)
 let w:ℝ→ℝ:=fun s=>p/(1 - q*s)
 have ph:∀ s∈Icc (0:ℝ) 1,0< w s:=fun s hs=>div_pos uc (by nlinarith [hs.1,hs.2])
 have pk:ContinuousOn w (Icc 0 1):=continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
     fun s hs=>(by nlinarith [hs.1,hs.2]:1 - q*s≠0)
 have q124:∀ s∈Icc (0:ℝ) 1,HasDerivAt w (q/p*(w s)^2) s:=fun s hs=>by
   have hd:0<1 - q*s:=by nlinarith [hs.1,hs.2]
   have h1:HasDerivAt (fun t=>1 - q*t) (-q) s:=by
     simpa using ((hasDerivAt_id s).const_mul q).const_sub (1:ℝ)
   exact ((hasDerivAt_const s p).fun_div h1 hd.ne').congr_deriv
     (by dsimp[w];field_simp[uc.ne',hd.ne'];ring)
 rcases eq_or_lt_of_le hu with rfl | hu2
 · let F:ℝ→ℝ:=fun s=>(1/q)*log (w s);let f:ℝ→ℝ:=fun s=>(1/q)*((q/p*(w s)^2)/w s)
   have q9:∀ s∈Ioo (0:ℝ) 1,(1 - s*(p/(1 - q*s))^1)/(1 - s)=f s:=fun s hs=>by
     have h1s:1 - s≠0:=by linarith [hs.2]
     have hd:1 - q*s≠0:=by nlinarith [hs.1,hs.2]
     have hf1:f s=1/(1 - q*s):=by dsimp[f,w];field_simp[uc.ne',pI.ne',hd]
     rw[hf1,pow_one,div_eq_div_iff h1s hd]
     have h1:(1 - s*(p/(1 - q*s)))*(1 - q*s)=1 - q*s - s*p:=by
       rw[sub_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hd]
     rw[h1];dsimp[q];ring
   have vP:ContinuousOn f (Icc 0 1):=continuousOn_const.mul ((continuousOn_const.mul (pk.pow 2)).div pk fun s hs=>(ph s hs).ne')
   have hF:∀ s∈Set.uIcc (0:ℝ) 1,HasDerivAt F (f s) s:=fun s hs=>by
     rw[Set.uIcc_of_le zero_le_one] at hs;exact ((q124 s hs).log (ph s hs).ne').const_mul (1/q)
   have uf:∫⁻ s in Ioo (0:ℝ) 1,ofReal ((1 - s*(p/(1 - q*s))^1)/(1 - s)) =
       ofReal (-log p/q):=by
     rw[setLIntegral_congr_fun measurableSet_Ioo fun s hs=>congrArg ofReal (q9 s hs),
       zQ vP (fun s hs=>by have:=ph s (Set.Ioo_subset_Icc_self hs);dsimp[f];positivity),
       integral_eq_sub_of_hasDerivAt hF (vP.intervalIntegrable_of_Icc zero_le_one)]
     congr 1;dsimp[F,w]
     have hw1:p/(1 - q*1)=1:=by
       have h1:1 - q*1=p:=by ring
       rw[h1,div_self uc.ne']
     rw[hw1,mul_zero,sub_zero,div_one,log_one];ring
   rw[q176,uf,vx]
   have hlogp:-log p≥ q:=by linarith [Real.log_le_sub_one_of_pos uc]
   have hlogq:-log q≥ p:=by linarith [Real.log_le_sub_one_of_pos pI]
   have q145:0≤ log (p/q):=log_nonneg ((one_le_div pI).mpr (by linarith))
   rw[←ofReal_add (div_nonneg (by linarith) pI.le) q145]
   refine ofReal_le_ofReal ?_;rw[log_div uc.ne' pI.ne']
   have hkey:-log p/q+log p=-p*log p/q:=by field_simp[pI.ne'];ring
   have vR:p≤ -p*log p/q:=by rw[le_div_iff₀ pI];nlinarith
   linarith
 · have q500:2≤ u:=hu2;let F:ℝ→ℝ:=fun s=>log (w s)+(∑ j∈range (u - 1),(w s)^(j+1)/((j+1:ℕ):ℝ))+(p/q)*((w s)^(u - 1)/((u - 1:ℕ):ℝ));let f:ℝ→ℝ:=fun s=>(q/p*(w s)^2)/w s*(1+(∑ j∈range (u - 1),(w s)^(j+1))+(p/q)*(w s)^(u - 1))
   have q9:∀ s∈Ioo (0:ℝ) 1,(1 - s*(p/(1 - q*s))^u)/(1 - s)=f s:=fun s hs=>by
     have h1s:1 - s≠0:=by linarith [hs.2]
     have hd:1 - q*s≠0:=by nlinarith [hs.1,hs.2]
     have hws:w s≠0:=(ph s (Set.Ioo_subset_Icc_self hs)).ne'
     have q162:w s≠1:=by
       dsimp[w];intro h;have h1:p=1 - q*s:=(div_eq_one_iff_eq hd).mp h
       have:q*(1 - s)=0:=by linarith
       nlinarith [hs.2]
     have q165:1 - w s≠0:=sub_ne_zero.mpr q162.symm
     have pa:(∑ j∈range (u - 1),(w s)^(j+1)) =
         w s*((1 - (w s)^(u - 1))/(1 - w s)):=by
       have h1:∀ j,(w s)^(j+1)=w s*(w s)^j:=fun j=>pow_succ' _ _;simp_rw[h1,←mul_sum,geom_sum_eq q162 (u - 1)];congr 1;field_simp[sub_ne_zero.mpr q162,q165];ring
     have q149:(w s)^u=w s*(w s)^(u - 1):=by
       conv_lhs=>rw[show u=1+(u - 1) by omega,pow_add,pow_one]
     have hqs:s=(w s - p)/(q*w s):=by
       dsimp[w];rw[eq_div_iff (mul_ne_zero pI.ne' (div_ne_zero uc.ne' hd))]
       have h1:s*(q*(p/(1 - q*s)))=p/(1 - q*s) - p:=by
         have ha:(p/(1 - q*s) - p)*(1 - q*s)=p*q*s:=by
           rw[sub_mul,div_mul_cancel₀ _ hd];ring
         have hb:s*(q*(p/(1 - q*s)))*(1 - q*s)=p*q*s:=by
           rw[mul_assoc,mul_assoc,div_mul_cancel₀ _ hd];ring
         exact mul_right_cancel₀ hd (hb.trans ha.symm)
       exact h1
     have q492:(q/p*(w s)^2)/w s*(1 - s)=1 - w s:=by
       have hd':1 - (1 - p)*s≠0:=by nlinarith [hs.1,hs.2]
       dsimp[w,q];field_simp[uc.ne',hd'];ring
     dsimp[f];rw[pa,div_eq_iff h1s]
     calc 1 - s*(w s)^u
         = 1 - ((w s - p)/(q*w s))*(w s*(w s)^(u - 1)):=by rw[←hqs,←q149]
       _=(1 - (w s)^u)+(p/q)*(w s)^(u - 1)*(1 - w s):=by
             rw[q149];field_simp[pI.ne',hws];ring
       _=(1 - w s)*(1+w s*((1 - (w s)^(u - 1))/(1 - w s))+(p/q)*(w s)^(u - 1)):=by
             rw[q149];field_simp[q165];ring
       _=_:=by rw[←q492];ring
   have vP:ContinuousOn f (Icc 0 1):=((continuousOn_const.mul (pk.pow 2)).div pk fun s hs=>(ph s hs).ne').mul
       ((continuousOn_const.add (continuousOn_finsetSum _ fun j _=>pk.pow (j+1))).add
         (continuousOn_const.mul (pk.pow (u - 1))))
   have hF:∀ s∈Set.uIcc (0:ℝ) 1,HasDerivAt F (f s) s:=fun s hs=>by
     rw[Set.uIcc_of_le zero_le_one] at hs;have hdw:=q124 s hs;have hwp:=ph s hs
     have hd2:HasDerivAt (fun t=>∑ j∈range (u - 1),(w t)^(j+1)/((j+1:ℕ):ℝ))
         (∑ j∈range (u - 1),(w s)^j*(q/p*(w s)^2)) s:=
       HasDerivAt.fun_sum fun j _=>by
         refine ((hdw.pow (j+1)).div_const ((j+1:ℕ):ℝ)).congr_deriv ?_
         rw[add_sub_cancel];field_simp[(by positivity:((j+1:ℕ):ℝ)≠0)]
     have hd3:HasDerivAt (fun t=>(p/q)*((w t)^(u - 1)/((u - 1:ℕ):ℝ)))
         ((p/q)*((w s)^(u - 2)*(q/p*(w s)^2))) s:=by
       refine (((hdw.pow (u - 1)).div_const ((u - 1:ℕ):ℝ)).const_mul (p/q)).congr_deriv ?_
       have vI:0< u - 1:=by omega
       have vA:((u - 1:ℕ):ℝ)≠0:=by positivity
       rw[show u - 1 - 1=u - 2 by omega];field_simp[vA]
     refine (((hdw.log hwp.ne').fun_add hd2).fun_add hd3).congr_deriv ?_;dsimp[f]
     have q580:(w s)^(u - 1)=w s*(w s)^(u - 2):=by
       conv_lhs=>rw[show u - 1=1+(u - 2) by omega,pow_add,pow_one]
     have q311:∑ j∈range (u - 1),(w s)^j*(q/p*(w s)^2) =
         (q/p*(w s)^2)/w s*∑ j∈range (u - 1),(w s)^(j+1):=by
       rw[mul_sum]
       refine sum_congr rfl fun j _=>by
         rw[pow_succ (w s) j];field_simp[hwp.ne']
     rw[q311,q580];field_simp[hwp.ne']
   have q69:∫ s in (0:ℝ)..1,f s=F 1 - F 0:=integral_eq_sub_of_hasDerivAt hF (vP.intervalIntegrable_of_Icc zero_le_one)
   have q525:0≤F 1 - F 0:=by
     rw[←q69]
     exact intervalIntegral.integral_nonneg zero_le_one fun s hs=>by
       have hwp:=ph s hs;have q398:0≤∑ j∈range (u - 1),(w s)^(j+1):=sum_nonneg fun _ _=>pow_nonneg hwp.le _;dsimp[f];positivity
   have uf:∫⁻ s in Ioo (0:ℝ) 1,
         ofReal ((1 - s*(p/(1 - q*s))^u)/(1 - s))=ofReal (F 1 - F 0):=by
     rw[setLIntegral_congr_fun measurableSet_Ioo fun s hs=>congrArg ofReal (q9 s hs),zQ vP (fun s hs=>by
         have hwp:=ph s (Set.Ioo_subset_Icc_self hs);have q398:0≤∑ j∈range (u - 1),(w s)^(j+1):=sum_nonneg fun _ _=>pow_nonneg hwp.le _
         dsimp[f];positivity),q69]
   have q526:F 1 - F 0=-log p+qh (u - 1) - (∑ j∈range (u - 1),p^(j+1)/((j+1:ℕ):ℝ)) +
         (p/q)*((1 - p^(u - 1))/((u - 1:ℕ):ℝ)):=by
     have hw1:w 1=1:=by
       dsimp[w]
       have h1:1 - q*1=p:=by ring
       rw[h1,div_self uc.ne']
     have uT:w 0=p:=by dsimp[w];simp
     dsimp[F];rw[hw1,uT,log_one]
     have pE:∑ j∈range (u - 1),(1:ℝ)^(j+1)/((j+1:ℕ):ℝ)=qh (u - 1):=by
       unfold qh;simp
     rw[pE];ring
   have q203:qh u≤(F 1 - F 0)+log (p/q):=by
     have hhu:qh u=qh (u - 1)+1/(u:ℝ):=by
       conv_lhs=>rw[show u=(u - 1)+1 by omega]
       unfold qh;rw[sum_range_succ]
       have:((u - 1+1:ℕ):ℝ)=(u:ℝ):=by norm_cast;omega
       rw[this]
     rw[q526,hhu,log_div uc.ne' pI.ne']
     have q625:1≤ p/q:=(one_le_div pI).mpr (by linarith)
     have q602:(1 - p^(u - 1))/((u - 1:ℕ):ℝ) ≤
         (p/q)*((1 - p^(u - 1))/((u - 1:ℕ):ℝ)):=by
       have hnn:0≤(1 - p^(u - 1))/((u - 1:ℕ):ℝ):=div_nonneg (sub_nonneg.mpr (pow_le_one₀ uc.le uV.le)) (cast_nonneg _);nlinarith
     let r:ℝ→ℝ:=fun t=>-log (1 - t) - ∑ j∈range (u - 1),t^(j+1)/((j+1:ℕ):ℝ);let g:ℝ→ℝ:=fun t=>r t+(1 - t^(u - 1))/((u - 1:ℕ):ℝ) - 1/(u:ℝ)
     have hdg:∀ t<1,HasDerivAt g (t^(u - 2)*(2*t - 1)/(1 - t)) t:=fun t ht1=>by
       have hd3:HasDerivAt (fun x=>(1 - x^(u - 1))/((u - 1:ℕ):ℝ)) (-(t^(u - 2))) t:=by
         refine (((hasDerivAt_pow (u - 1) t).const_sub (1:ℝ)).div_const ((u - 1:ℕ):ℝ)).congr_deriv ?_
         have vI:0< u - 1:=by omega
         have vA:((u - 1:ℕ):ℝ)≠0:=by positivity
         rw[show u - 1 - 1=u - 2 by omega];field_simp[vA]
       refine (((zZ (u - 1) ht1).fun_add hd3).sub_const (1/(u:ℝ))).congr_deriv ?_
       have pl:t^(u - 1)=t*t^(u - 2):=by
         conv_lhs=>rw[show u - 1=1+(u - 2) by omega,pow_add,pow_one]
       rw[pl];field_simp[(by linarith:1 - t≠0)];ring
     have q362:MonotoneOn g (Icc (1/2) p):=by
       refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
         (fun t ht=>(hdg t (lt_of_le_of_lt ht.2 uV)).continuousAt.continuousWithinAt)
         (fun t ht=>(hdg t (lt_of_le_of_lt (interior_subset ht).2 uV)).differentiableAt.differentiableWithinAt)
         fun t ht=>by
           have htI:=interior_subset ht;rw[(hdg t (lt_of_le_of_lt htI.2 uV)).deriv]
           have h1t:0<1 - t:=by linarith [htI.2]
           have ht0:0≤ t:=by linarith [htI.1]
           have h2t:0≤2*t - 1:=by linarith [htI.1]
           positivity
     have q627:0≤ r (1/2):=by
       have q386:MonotoneOn r (Icc 0 (1/2)):=monotoneOn_of_deriv_nonneg (convex_Icc _ _)
           (fun t ht=>(zZ (u - 1) (by linarith [ht.2])).continuousAt.continuousWithinAt)
           (fun t ht=>(zZ (u - 1) (by linarith [(interior_subset ht).2])).differentiableAt.differentiableWithinAt)
           fun t ht=>by
             have htI:=interior_subset ht
             rw[(zZ (u - 1) (by linarith [htI.2])).deriv]
             have ht0:0≤ t:=htI.1
             have h1t:0<1 - t:=by linarith [htI.2]
             positivity
       have h0:r 0=0:=by simp[r]
       linarith [q386 ⟨le_rfl,by norm_num⟩ ⟨by norm_num,le_rfl⟩ (by norm_num:(0:ℝ)≤1/2)]
     have q361:0≤ g (1/2):=by
       rcases eq_or_lt_of_le q500 with rfl | hu3
       · dsimp[g,r]
         have q570:(1:ℝ)/2< log 2:=by linarith [Real.log_two_gt_d9]
         have hneg:-log (1 - (1:ℝ)/2)=log 2:=by
           rw[show (1:ℝ) - 1/2=(2:ℝ)⁻¹ by norm_num,Real.log_inv,neg_neg]
         rw[hneg];norm_num;linarith
       · have uQ:u≤2^(u - 1):=by
           have hgen:∀ n:ℕ,n+3≤2^(n+2):=by
             intro n;induction n with
             | zero=>norm_num
             | succ k ih =>
               have h1:1≤2^(k+2):=Nat.one_le_two_pow
               rw[show k+1+2=(k+2)+1 by omega,pow_succ];omega
           have h:=hgen (u - 3)
           rwa [show u - 3+3=u by omega,show u - 3+2=u - 1 by omega] at h
         have ui:0≤(1 - ((1:ℝ)/2)^(u - 1))/((u - 1:ℕ):ℝ) - 1/(u:ℝ):=by
           have vI:0< u - 1:=by omega
           have q399:(0:ℝ)<((u - 1:ℕ):ℝ):=by positivity
           have q501:(0:ℝ)<(u:ℝ):=by positivity
           have q428:(0:ℝ)<(2:ℝ)^(u - 1):=by positivity
           have q237:((u - 1:ℕ):ℝ)=(u:ℝ) - 1:=by rw[cast_sub (by omega:1≤ u)];simp
           rw[sub_nonneg,div_le_div_iff₀ q501 q399,one_div,inv_pow,q237]
           have pp:(u:ℝ)*((2:ℝ)^(u - 1))⁻¹≤1:=by
             rw[←div_eq_mul_inv,div_le_one q428];exact_mod_cast uQ
           nlinarith
         dsimp[g];linarith
     have hg_p:=le_trans q361 (q362 ⟨le_rfl,hp⟩ ⟨hp,le_rfl⟩ hp);dsimp[g,r] at hg_p;linarith
   have q145:0≤ log (p/q):=log_nonneg ((one_le_div pI).mpr (by linarith))
   rw[q176,uf,←ofReal_add q525 q145];exact ofReal_le_ofReal q203
end NBHarmonic
section Bridge1D
def qN (M:ℕ):ℕ→List ℕ→Prop
 | x,[]=>x=M
 | x,y :: ys=>1≤ x∧x<M∧(y=x+1∨x=y+1)∧qN M y ys
abbrev qT (M:ℕ) (xs:List ℕ):Prop:=qN M 1 xs
noncomputable def qO (xs:List ℕ):E0:=(1/2:E0)^xs.length
def qU (i:ℕ):ℕ→List ℕ→ℕ
 | _,[]=>0
 | x,y :: ys=>(if x=i∧y=i+1 then 1 else 0)+qU i y ys
lemma ku (i:ℕ):∀(x:ℕ) (xs:List ℕ),qU i x xs≤(x :: xs).count i
 | _,[]=>by simp[qU]
 | x,y :: ys=>by
  have ih:=ku i y ys;unfold qU;rw[count_cons]
  by_cases h:x=i
  ·subst h;simp only[beq_self_eq_true,true_and,ite_true];split_ifs <;> omega
  ·simp only[h,false_and,ite_false,zero_add,beq_false_of_ne h];exact ih
lemma yz {M:ℕ} (hM:1≤M):∀ {x:ℕ} {xs:List ℕ},qN M x xs→1≤ x
 | x,[],h=>by dsimp[qN] at h;omega
 | _,_ :: _,h=>h.1
lemma zX {M:ℕ} (hM:2≤M):∀ {x:ℕ} {xs:List ℕ},qN M x xs→ qU 1 x xs=(x :: xs).count 1
 | x,[],h=>by
  dsimp[qN] at h;subst h
  simp[qU,count_cons,beq_false_of_ne (by omega:x≠1)]
 | x,y :: ys,⟨hx1,hxM,vD,vB⟩=>by
  have hy1:=yz (by omega) vB
  have ih:=zX hM vB;unfold qU;rw[count_cons]
  by_cases hx:x=1
  ·subst hx;have hy2:y=2:=by omega
   rw[if_pos ⟨rfl,hy2⟩,ih];simp;omega
  ·rw[if_neg (by omega),zero_add,beq_false_of_ne hx,ih];simp
def yu (M:ℕ) (xs:List ℕ):List ℕ:=((1 :: xs).dropLast.reverse.tail.map (fun x=>M - x))++[M]
lemma zr {M:ℕ} (hM:2≤M):∀ {x:ℕ} {xs:List ℕ},qN M x xs→(x :: xs).getLast?=some M∧(∀ z∈(x :: xs).dropLast,1≤ z∧z<M)∧(x :: xs).IsChain (fun a b=>b=a+1∨a=b+1)
 | x,[],h=>by dsimp[qN] at h;subst h;simp
 | x,y :: ys,⟨hx1,hxM,vD,vB⟩=>by
  obtain⟨hl,hd,hc⟩:=zr hM vB
  refine⟨by simpa using hl,?_,isChain_cons_cons.mpr ⟨vD,hc⟩⟩
  intro z hz;rw[dropLast_cons_of_ne_nil (cons_ne_nil _ _)] at hz
  rcases mem_cons.mp hz with rfl | hz'
  ·exact⟨hx1,hxM⟩
  ·exact hd z hz'
lemma kH {M:ℕ}:∀(x:ℕ) (xs:List ℕ),(x :: xs).getLast?=some M→(∀ z∈(x :: xs).dropLast,1≤ z∧z<M)→(x :: xs).IsChain (fun a b=>b=a+1∨a=b+1)→ qN M x xs
 | x,[],hl,_,_=>by simp at hl;exact hl
 | x,y :: ys,hl,hd,hc=>by
  have uo:=(isChain_cons_cons.mp hc).1;have vB:=(isChain_cons_cons.mp hc).2
  have hx:=hd x (by rw[dropLast_cons_of_ne_nil (cons_ne_nil _ _)];simp)
  exact⟨hx.1,hx.2,uo,kH y ys (by simpa using hl)
   (fun z hz=>hd z (by rw[dropLast_cons_of_ne_nil (cons_ne_nil _ _)];simp[hz])) vB⟩
lemma wa {M:ℕ} (hM:2≤M) {xs:List ℕ} (hxs:qT M xs) :
  1 :: yu M xs=((1 :: xs).dropLast.reverse.map (fun x=>M - x))++[M]:=by
 obtain⟨hl,hd,hc⟩:=zr hM hxs;have vA:(1 :: xs)≠[]:=cons_ne_nil _ _
 have vE:(1 :: xs)=(1 :: xs).dropLast++[M]:=by
  have h1:=dropLast_append_getLast vA;have h2:(1 :: xs).getLast vA=M:=Option.some.inj ((List.getLast?_eq_some_getLast vA).symm.trans hl);rw[h2] at h1;exact h1.symm
 have uY:(1 :: xs).dropLast≠[]:=by
  intro h0;rw[h0,nil_append] at vE;have:=congrArg List.head? vE;simp at this;omega
 have q264:(1 :: xs).dropLast.getLast uY=M - 1:=by
  have h1:(1 :: xs)=(1 :: xs).dropLast.dropLast++[(1 :: xs).dropLast.getLast uY,M]:=by
   conv_lhs=>rw[vE]
   conv_lhs=>rw[←dropLast_append_getLast uY]
   simp
  have hc':((1 :: xs).dropLast.dropLast++[(1 :: xs).dropLast.getLast uY,M]).IsChain
    (fun a b=>b=a+1∨a=b+1):=h1 ▸ hc
  have vD:=(isChain_cons_cons.mp (isChain_append.mp hc').2.1).1;have hbd:=hd _ (List.getLast_mem uY);omega
 have uF:(1 :: xs).dropLast.reverse.head?=some (M - 1):=by
  rw[List.head?_reverse,List.getLast?_eq_some_getLast uY,q264]
 cases hrev:(1 :: xs).dropLast.reverse with
 | nil=>rw[hrev] at uF;simp at uF
 | cons a as =>
  rw[hrev] at uF;simp only[List.head?_cons,Option.some.injEq] at uF;subst uF
  simp[yu,hrev,show M - (M - 1)=1 by omega]
lemma kj {M:ℕ} (hM:2≤M) {xs:List ℕ} (hxs:qT M xs) :
  qT M (yu M xs):=by
 obtain⟨hl,hd,hc⟩:=zr hM hxs;have q253:=wa hM hxs;have vA:(1 :: xs)≠[]:=cons_ne_nil _ _
 have vE:(1 :: xs)=(1 :: xs).dropLast++[M]:=by
  have h1:=dropLast_append_getLast vA;have h2:(1 :: xs).getLast vA=M:=Option.some.inj ((List.getLast?_eq_some_getLast vA).symm.trans hl);rw[h2] at h1;exact h1.symm
 have uY:(1 :: xs).dropLast≠[]:=fun h0=>by
  rw[h0,nil_append] at vE;have:=congrArg List.head? vE;simp at this;omega
 have q245:(1 :: xs).dropLast.head?=some 1:=by
  cases h:(1 :: xs).dropLast with
  | nil=>exact absurd h uY
  | cons a as =>
   rw[h] at vE;have h1:=congrArg List.head? vE;simp only[cons_append,List.head?_cons,Option.some.injEq] at h1;simp[h1.symm]
 have q194:(1 :: xs).dropLast.IsChain (fun a b=>b=a+1∨a=b+1):=by
  rw[vE] at hc;exact (isChain_append.mp hc).1
 refine kH 1 (yu M xs) ?_ ?_ ?_
 ·rw[q253];simp
 ·intro z hz;rw[q253,List.dropLast_concat] at hz
  rcases mem_map.mp hz with ⟨y,hy,rfl⟩
  have:=hd y (List.mem_reverse.mp hy);omega
 ·rw[q253];refine isChain_append.mpr ⟨?_,List.isChain_singleton M,?_⟩
  ·have q487:=(List.isChain_reverse.mpr q194).imp fun _ _ h=>h.symm
   have hmap:∀ l:List ℕ,(∀ z∈l,z≤M)→ l.IsChain (fun a b=>b=a+1∨a=b+1) →
     (l.map (fun x=>M - x)).IsChain (fun a b=>b=a+1∨a=b+1):=by
    intro l;induction l with
    | nil=>intros;simp
    | cons a as ih =>
     cases as with
     | nil=>intros;simp
     | cons b bs =>
      intro hbd hc'
      have ha:=hbd a (by simp)
      have hb:=hbd b (by simp)
      have pH:=(isChain_cons_cons.mp hc').1;simp only[map_cons,isChain_cons_cons]
      exact⟨by omega,ih (fun z hz=>hbd z (by simp[hz])) (isChain_cons_cons.mp hc').2⟩
   exact hmap _ (fun z hz=>le_of_lt (hd z (List.mem_reverse.mp hz)).2) q487
  ·intro x hx y hy
   have hyM:y=M:=by simp at hy;exact hy.symm
   rw[List.getLast?_map,List.getLast?_reverse,q245] at hx;simp at hx;omega
lemma jf {M:ℕ} (hM:2≤M) {xs:List ℕ} (hxs:qT M xs) :
  yu M (yu M xs)=xs:=by
 have h1:=wa hM hxs;have h2:=wa hM (kj hM hxs);obtain⟨hl,hd,_⟩:=zr hM hxs;have vA:(1 :: xs)≠[]:=cons_ne_nil _ _
 have vE:(1 :: xs)=(1 :: xs).dropLast++[M]:=by
  have ha:=dropLast_append_getLast vA;have hb:(1 :: xs).getLast vA=M:=Option.some.inj ((List.getLast?_eq_some_getLast vA).symm.trans hl);rw[hb] at ha;exact ha.symm
 rw[h1,List.dropLast_concat,←List.map_reverse,List.reverse_reverse,List.map_map] at h2
 have hmap:(1 :: xs).dropLast.map ((fun x=>M - x) ∘ (fun x=>M - x))=(1 :: xs).dropLast:=
  (List.map_congr_left fun x hx=>by dsimp;have:=(hd x hx).2;omega).trans (List.map_id _)
 rw[hmap,←vE] at h2
 exact List.cons.inj h2 |>.2
lemma vp {M:ℕ} (hM:2≤M) {xs:List ℕ} (hxs:qT M xs) :
  (yu M xs).length=xs.length:=by
 have h:=congrArg List.length (wa hM hxs);simp[List.length_dropLast] at h;exact h
lemma vr {M:ℕ} (hM:2≤M) {xs:List ℕ} (hxs:qT M xs)
  {k:ℕ} (hk1:1≤ k) (hkM:k<M) :
  (1 :: yu M xs).count k=(1 :: xs).count (M - k):=by
 obtain⟨hl,hd,_⟩:=zr hM hxs;have vA:(1 :: xs)≠[]:=cons_ne_nil _ _
 have vE:(1 :: xs)=(1 :: xs).dropLast++[M]:=by
  have ha:=dropLast_append_getLast vA;have hb:(1 :: xs).getLast vA=M:=Option.some.inj ((List.getLast?_eq_some_getLast vA).symm.trans hl);rw[hb] at ha;exact ha.symm
 rw[wa hM hxs,count_append,List.count_singleton]
 conv_rhs=>rw[vE,count_append,List.count_singleton]
 simp only[beq_false_of_ne (by omega:M≠k),beq_false_of_ne (by omega:M≠M - k),Bool.false_eq_true,ite_false,add_zero,count_eq_countP,List.countP_map,List.countP_reverse]
 refine List.countP_congr fun x hx=>by
  have:=hd x hx;simp only[comp_apply,beq_iff_eq];omega
def qL:ℕ→List ℕ→List ℕ→List ℕ
 | _,[],_=>[]
 | x,y :: ys,cs=>if x=1 then
   match cs with
   | []=>(y+1) :: qL y ys []
   | k :: cs'=>(List.replicate k [1,2]).flatten++((y+1) :: qL y ys cs')
  else
   (y+1) :: qL y ys cs
def qG:ℕ→List ℕ→List ℕ × List ℕ
 | _,[]=>([],[])
 | 2,1 :: 2 :: rest =>
  let res:=qG 2 rest
  match res.2 with
  | []=>(res.1,[1])
  | k :: cs'=>(res.1,(k+1) :: cs')
 | x,y :: rest =>
  let res:=qG y rest
  if x=2 then ((y - 1) :: res.1,0 :: res.2)
  else ((y - 1) :: res.1,res.2)
lemma wx {M:ℕ} (hM:2≤M):∀ {x:ℕ} {xs cs:List ℕ},qN M x xs→ cs.length=(x :: xs).count 1→(qL x xs cs).length=xs.length+2*cs.sum
 | x,[],cs,h,vV=>by
  dsimp[qN] at h;subst h
  have hc0:cs=[]:=List.eq_nil_of_length_eq_zero (by
   simpa[count_cons,beq_false_of_ne (by omega:x≠1)] using vV)
  subst hc0;simp[qL]
 | x,y :: ys,cs,⟨_,_,_,vB⟩,vV=>by
  unfold qL
  by_cases hx:x=1
  ·subst hx
   cases cs with
   | nil=>rw[count_cons] at vV;simp at vV
   | cons k cs' =>
    have hcs':cs'.length=(y :: ys).count 1:=by
     rw[count_cons] at vV;simp only[beq_self_eq_true,ite_true,length_cons] at vV;omega
    simp only[ite_true,length_append,List.length_flatten,List.map_replicate,length_cons,List.length_nil,List.sum_replicate,smul_eq_mul,sum_cons];rw[wx hM vB hcs'];omega
  ·rw[if_neg hx]
   have hcs':cs.length=(y :: ys).count 1:=by
    rw[count_cons] at vV;simp[beq_false_of_ne hx] at vV;exact vV
   simp only[length_cons];rw[wx hM vB hcs'];omega
lemma yK {M:ℕ} (hM:2≤M):∀ {x:ℕ} {xs cs:List ℕ},qN M x xs→ cs.length=(x :: xs).count 1→ qN (M+1) (x+1) (qL x xs cs)
 | x,[],_,h,_=>by dsimp[qN] at h;subst h;simp[qL,qN]
 | x,y :: ys,cs,⟨hx1,hxM,vD,vB⟩,vV=>by
  unfold qL
  by_cases hx:x=1
  ·subst hx
   cases cs with
   | nil=>rw[count_cons] at vV;simp at vV
   | cons k cs' =>
    have hcs':cs'.length=(y :: ys).count 1:=by
     rw[count_cons] at vV;simp only[beq_self_eq_true,ite_true,length_cons] at vV;omega
    have q94:qN (M+1) 2 ((y+1) :: qL y ys cs'):=⟨by omega,by omega,by omega,yK hM vB hcs'⟩
    clear vV;simp only[ite_true]
    induction k with
    | zero=>simpa using q94
    | succ k ih =>
     simp only[replicate_succ,flatten_cons,cons_append,nil_append]
     exact⟨by omega,by omega,Or.inr rfl,⟨by omega,by omega,Or.inl rfl,ih⟩⟩
  ·rw[if_neg hx]
   have hcs':cs.length=(y :: ys).count 1:=by
    rw[count_cons] at vV;simp[beq_false_of_ne hx] at vV;exact vV
   exact⟨by omega,by omega,by omega,yK hM vB hcs'⟩
lemma yA {M:ℕ} (hM:2≤M):∀ {x:ℕ} {xs cs:List ℕ},qN M x xs→ cs.length=(x :: xs).count 1→ qG (x+1) (qL x xs cs)=(xs,cs)
 | x,[],cs,h,vV=>by
  dsimp[qN] at h;subst h
  have hc0:cs=[]:=List.eq_nil_of_length_eq_zero (by
   simpa[count_cons,beq_false_of_ne (by omega:x≠1)] using vV)
  subst hc0;simp[qL,qG]
 | x,y :: ys,cs,⟨hx1,hxM,vD,vB⟩,vV=>by
  have hy1:=yz (by omega) vB
  unfold qL
  by_cases hx:x=1
  ·subst hx
   have hy2:y=2:=by omega
   cases cs with
   | nil=>rw[count_cons] at vV;simp at vV
   | cons k cs' =>
    have hcs':cs'.length=(y :: ys).count 1:=by
     rw[count_cons] at vV;simp only[beq_self_eq_true,ite_true,length_cons] at vV;omega
    have ih:=yA hM vB hcs'
    have q94:qG 2 ((y+1) :: qL y ys cs')=(y :: ys,0 :: cs'):=by
     subst hy2;simp[qG,ih]
    clear vV;simp only[ite_true]
    induction k with
    | zero=>simpa using q94
    | succ k ihk =>
     simp only[replicate_succ,flatten_cons,cons_append,nil_append]
     change (let res:=qG 2 ((List.replicate k [1,2]).flatten++(y+1) :: qL y ys cs')
      match res.2 with | []=>(res.1,[1]) | m :: cs''=>(res.1,(m+1) :: cs''))=_
     rw[ihk]
  ·rw[if_neg hx]
   have hcs':cs.length=(y :: ys).count 1:=by
    rw[count_cons] at vV;simp[beq_false_of_ne hx] at vV;exact vV
   have ih:=yA hM vB hcs'
   obtain⟨m,rfl⟩:∃ m,x=m+2:=⟨x - 2,by omega⟩
   simp[qG,ih]
lemma wB {M:ℕ} (hM:2≤M):∀(n:ℕ) {x:ℕ} {w:List ℕ},w.length≤ n→2≤ x→ qN (M+1) x w→ qL (x - 1) (qG x w).1 (qG x w).2=w∧qN M (x - 1) (qG x w).1 ∧
   (qG x w).2.length=((x - 1) :: (qG x w).1).count 1:=by
 intro n
 induction n with
 | zero =>
  intro x w uy hx2 hw
  cases w with
  | nil =>
   dsimp[qN] at hw;subst hw
   simp[qG,qL,qN,count_cons,beq_false_of_ne (by omega:M≠1)]
  | cons _ _=>simp at uy
 | succ n ih =>
  intro x w uy hx2 hw
  cases w with
  | nil =>
   dsimp[qN] at hw;subst hw
   simp[qG,qL,qN,count_cons,beq_false_of_ne (by omega:M≠1)]
  | cons y rest =>
   obtain⟨_,hxM,vD,vB⟩:=hw
   by_cases hx:x=2
   ·subst hx
    by_cases hy:y=1
    ·subst hy
     cases rest with
     | nil=>dsimp[qN] at vB;omega
     | cons z zs =>
      obtain⟨_,_,q725,hzs⟩:=vB
      have hz1:=yz (by omega) hzs
      have hz2:z=2:=by omega
      subst hz2
      obtain⟨i1,i2,i3⟩:=ih (by simp at uy;omega) le_rfl hzs
      change qL 1 (qG 2 (1 :: 2 :: zs)).1 (qG 2 (1 :: 2 :: zs)).2=1 :: 2 :: zs∧qN M 1 (qG 2 (1 :: 2 :: zs)).1∧(qG 2 (1 :: 2 :: zs)).2.length=(1 :: (qG 2 (1 :: 2 :: zs)).1).count 1
      have q453:qG 2 (1 :: 2 :: zs) =
        match (qG 2 zs).2 with
        | []=>((qG 2 zs).1,[1])
        | m :: cs''=>((qG 2 zs).1,(m+1) :: cs''):=rfl
      rw[q453]
      rcases hres:qG 2 zs with ⟨ys,cs⟩
      rw[hres] at i1 i2 i3;dsimp only at i1 i2 i3 ⊢
      cases cs with
      | nil=>rw[count_cons] at i3;simp at i3
      | cons k cs' =>
       cases ys with
       | nil=>dsimp[qN] at i2;omega
       | cons u us =>
        refine⟨?_,i2,by simpa using i3⟩
        simp only[qL,ite_true,replicate_succ,flatten_cons,cons_append,nil_append] at i1 ⊢;rw[i1]
    ·have hy3:y=3:=by omega
     obtain⟨i1,i2,i3⟩:=ih (by simp at uy;omega) (by omega) vB
     have her:qG 2 (y :: rest) =
       ((y - 1) :: (qG y rest).1,0 :: (qG y rest).2):=by
      subst hy3;simp[qG]
     rw[her]
     refine⟨?_,⟨by omega,by omega,by omega,i2⟩,by rw[count_cons];simp[i3]⟩
     simp only[Nat.reduceSub,qL,ite_true,List.replicate_zero,List.flatten_nil,nil_append,show y - 1+1=y by omega,i1]
   ·have hx3:3≤ x:=by omega
    have hy2:2≤ y:=by omega
    obtain⟨i1,i2,i3⟩:=ih (by simp at uy;omega) hy2 vB
    have her:qG x (y :: rest) =
      ((y - 1) :: (qG y rest).1,(qG y rest).2):=by
     obtain⟨m,rfl⟩:∃ m,x=m+3:=⟨x - 3,by omega⟩
     simp[qG]
    rw[her]
    refine⟨?_,⟨by omega,by omega,by omega,i2⟩,by rw[count_cons];simp[beq_false_of_ne (by omega:x - 1≠1),i3]⟩
    simp only[qL,show x - 1≠1 by omega,ite_false,
     show y - 1+1=y by omega,i1]
lemma yL {M:ℕ} (hM:2≤M):∀ {x:ℕ} {xs cs:List ℕ},qN M x xs→ cs.length=(x :: xs).count 1→ qU 1 (x+1) (qL x xs cs)=cs.sum
 | x,[],cs,h,vV=>by
  dsimp[qN] at h;subst h
  have hc0:cs=[]:=List.eq_nil_of_length_eq_zero (by
   simpa[count_cons,beq_false_of_ne (by omega:x≠1)] using vV)
  subst hc0;simp[qL,qU]
 | x,y :: ys,cs,⟨hx1,hxM,vD,vB⟩,vV=>by
  unfold qL
  by_cases hx:x=1
  ·subst hx
   cases cs with
   | nil=>rw[count_cons] at vV;simp at vV
   | cons k cs' =>
    have hcs':cs'.length=(y :: ys).count 1:=by
     rw[count_cons] at vV;simp only[beq_self_eq_true,ite_true,length_cons] at vV;omega
    have ih:=yL hM vB hcs';clear vV;simp only[ite_true,sum_cons]
    induction k with
    | zero=>simpa[qU] using ih
    | succ k ihk =>
     simp only[replicate_succ,flatten_cons,cons_append,nil_append];change (if(2:ℕ)=1∧(1:ℕ)=2 then 1 else 0)+((if(1:ℕ)=1∧(2:ℕ)=2 then 1 else 0)+qU 1 (1+1) ((List.replicate k [1,2]).flatten++(y+1) :: qL y ys cs'))=k+1+cs'.sum
     simp only[show (2:ℕ)≠1 by omega,false_and,ite_false,true_and,ite_true,zero_add]
     omega
  ·rw[if_neg hx]
   have hcs':cs.length=(y :: ys).count 1:=by
    rw[count_cons] at vV;simp[beq_false_of_ne hx] at vV;exact vV
   have ih:=yL hM vB hcs'
   simp only[qU,show x+1≠1 by omega,false_and,ite_false,zero_add]
   exact ih
lemma yB {M:ℕ} (hM:2≤M) (i:ℕ) (hi:1≤ i):∀ {x:ℕ} {xs cs:List ℕ},qN M x xs→ cs.length=(x :: xs).count 1→ qU (i+1) (x+1) (qL x xs cs)=qU i x xs
 | x,[],_,_,_=>by simp[qL,qU]
 | x,y :: ys,cs,⟨hx1,hxM,vD,vB⟩,vV=>by
  unfold qL
  by_cases hx:x=1
  ·subst hx
   cases cs with
   | nil=>rw[count_cons] at vV;simp at vV
   | cons k cs' =>
    have hcs':cs'.length=(y :: ys).count 1:=by
     rw[count_cons] at vV;simp only[beq_self_eq_true,ite_true,length_cons] at vV;omega
    have ih:=yB hM i hi vB hcs'
    have q94:qU (i+1) 2 ((y+1) :: qL y ys cs')=qU i 1 (y :: ys):=by
     simp only[qU,ih]
     have vS:((2:ℕ)=i+1∧y+1=i+1+1)↔((1:ℕ)=i∧y=i+1):=by omega
     by_cases h:(1:ℕ)=i∧y=i+1
     ·rw[if_pos (vS.mpr h),if_pos h]
     ·rw[if_neg (mt vS.mp h),if_neg h]
    clear vV;simp only[ite_true]
    induction k with
    | zero=>simpa using q94
    | succ k ihk =>
     simp only[replicate_succ,flatten_cons,cons_append,nil_append,qU,show (1:ℕ)≠i+1 by omega,show (1:ℕ)≠i+1+1 by omega,false_and,and_false,ite_false,zero_add]
     exact ihk
  ·rw[if_neg hx]
   have hcs':cs.length=(y :: ys).count 1:=by
    rw[count_cons] at vV;simp[beq_false_of_ne hx] at vV;exact vV
   have ih:=yB hM i hi vB hcs';simp only[qU,ih]
   have vS:(x+1=i+1∧y+1=i+1+1)↔(x=i∧y=i+1):=by omega
   by_cases h:x=i∧y=i+1
   ·rw[if_pos (vS.mpr h),if_pos h]
   ·rw[if_neg (mt vS.mp h),if_neg h]
noncomputable def kn:(m:ℕ)→ℕ→((Fin (m+1)→ℕ)→E0)→E0
 | 0,u,F=>(1/2:E0)^u*F (fun _=>u)
 | m+1,u,F=>∑' c:Fin u→ℕ,(1/2:E0)^(u+∑ j:Fin u,c j)*kn m (1+∑ j:Fin u,c j) (fun tail=>F (cons u tail))
noncomputable def qS:(m:ℕ)→ℕ→((Fin (m+1)→ℕ)→E0)→E0
 | 0,u,F=>F (fun _=>u)
 | m+1,u,F=>zm (((m+3:ℕ):ℝ)/(2*((m+2:ℕ):ℝ))) u
   (fun u'=>qS m u' (fun tail=>F (cons u tail)))
lemma yc:∀(n u:ℕ) (a:E0),qS n u (fun _=>a)=a
 | 0,_,_=>rfl
 | n+1,u,a=>by
  unfold qS;simp_rw[yc n _ a]
  exact wo (by positivity) (by rw[div_lt_one (by positivity)];push_cast;linarith) u a
lemma wg:∀(n u:ℕ) (F₁ F₂:(Fin (n+1)→ℕ)→E0),qS n u (fun v=>F₁ v+F₂ v)=qS n u F₁+qS n u F₂
 | 0,_,_,_=>rfl
 | n+1,u,F₁,F₂=>by
  unfold qS;simp_rw[wg n];exact kG _ _ _ _
lemma ye:∀(n u:ℕ) (a:E0) (F:(Fin (n+1)→ℕ)→E0),qS n u (fun v=>a*F v)=a*qS n u F
 | 0,_,_,_=>rfl
 | n+1,u,a,F=>by
  unfold qS;simp_rw[ye n];exact wP _ _ _ _
lemma yC:∀(n u:ℕ) (g:ℕ→E0),qS n u (fun v=>g (v 0))=g u
 | 0,_,_=>rfl
 | n+1,u,g=>by
  unfold qS
  have h1:∀ u',qS n u' (fun tail=>g ((cons u tail:Fin (n+2)→ℕ) 0))=g u:=fun u'=>by
   simpa using yc n u' (g u)
  simp_rw[h1]
  exact wo (by positivity) (by rw[div_lt_one (by positivity)];push_cast;linarith) u (g u)
lemma kv:∀(n u:ℕ),1≤ u→∀ {F₁ F₂:(Fin (n+1)→ℕ)→E0},(∀ v,(∀ j,1≤ v j)→F₁ v≤F₂ v)→ qS n u F₁≤ qS n u F₂
 | 0,u,hu,_,_,h=>h (fun _=>u) (fun _=>hu)
 | n+1,u,hu,_,_,h=>by
  unfold qS zm;refine tsum_le_tsum fun c=>mul_le_mul_of_nonneg_left ?_ bot_le
  refine kv n (1+∑ j,c j) (by omega) fun tail ui=>h (cons u tail) (Fin.cases hu ui)
lemma kd:∀(n k:ℕ) (hk:k+1≤ n) (u:ℕ) (g:ℕ→E0),qS n u (fun v=>g (v ⟨k+1,by omega⟩))=qS n u (fun v=>zm (((n+1 - k+1:ℕ):ℝ)/(2*((n+1 - k:ℕ):ℝ))) (v ⟨k,by omega⟩) g)
 | 0,_,hk,_,_=>by omega
 | n+1,0,_,u,g=>by
  unfold qS
  have hL:∀ u',qS n u' (fun tail=>g ((cons u tail:Fin (n+2)→ℕ) ⟨1,by omega⟩))=g u':=fun u'=>by
   have h0:(fun tail:Fin (n+1)→ℕ=>g ((cons u tail:Fin (n+2)→ℕ) ⟨1,by omega⟩)) =
     fun tail=>g (tail 0):=by
    funext tail
    have:(⟨1,by omega⟩:Fin (n+2))=Fin.succ 0:=rfl
    rw[this,Fin.cons_succ]
   rw[h0];exact yC n u' g
  have hR:∀ u',qS n u' (fun tail=>zm (((n+1+1 - 0+1:ℕ):ℝ)/(2*((n+1+1 - 0:ℕ):ℝ)))
     ((cons u tail:Fin (n+2)→ℕ) ⟨0,by omega⟩) g) =
    zm (((n+3:ℕ):ℝ)/(2*((n+2:ℕ):ℝ))) u g:=fun u'=>by
   have h0:∀ tail:Fin (n+1)→ℕ,(cons u tail:Fin (n+2)→ℕ) ⟨0,by omega⟩=u:=fun _=>rfl
   simp_rw[h0]
   rw[show n+1+1 - 0=n+2 by omega,show n+2+1=n+3 by omega]
   exact yc n u' _
  simp_rw[hL,hR]
  rw[wo (by positivity) (by rw[div_lt_one (by positivity)];push_cast;linarith)]
 | n+1,k+1,hk,u,g=>by
  unfold qS;congr 1;funext u'
  have vK:n+1+1 - (k+1)=n+1 - k:=by omega
  have hL:(fun tail:Fin (n+1)→ℕ=>g ((cons u tail:Fin (n+2)→ℕ) ⟨k+1+1,by omega⟩)) =
    fun tail=>g (tail ⟨k+1,by omega⟩):=by
   funext tail;rfl
  have hR:(fun tail:Fin (n+1)→ℕ=>zm (((n+1+1 - (k+1)+1:ℕ):ℝ)/(2*((n+1+1 - (k+1):ℕ):ℝ)))
     ((cons u tail:Fin (n+2)→ℕ) ⟨k+1,by omega⟩) g) =
    fun tail =>
     zm (((n+1 - k+1:ℕ):ℝ)/(2*((n+1 - k:ℕ):ℝ))) (tail ⟨k,by omega⟩) g:=by
   funext tail;rw[vK];rfl
  rw[hL,hR];exact kd n k (by omega) u' g
lemma jL:∀(m u:ℕ) (F:(Fin (m+1)→ℕ)→E0),kn m u F=ofReal ((1/((m+1:ℕ):ℝ))*(((m+1:ℕ):ℝ)/((m+2:ℕ):ℝ))^u) *
       qS m u F:=by
 intro m;induction m with
 | zero =>
   intro u F;simp only[kn,qS,zero_add,cast_one,div_one,one_mul,Nat.cast_ofNat];congr 1
   rw[ofReal_pow (by norm_num),ofReal_div_of_pos (by norm_num),ofReal_one,ofReal_ofNat]
 | succ m ih =>
   intro u F;unfold kn qS zm;simp_rw[ih];rw[←ENNReal.tsum_mul_left];congr 1;funext c;rw[←mul_assoc,←mul_assoc];congr 1;set s:=∑ j:Fin u,c j
   have hm1:(0:ℝ)<((m+1:ℕ):ℝ):=by positivity
   have hm2:(0:ℝ)<((m+2:ℕ):ℝ):=by positivity
   have hm3:(0:ℝ)<((m+3:ℕ):ℝ):=by positivity
   have q483:1 - ((m+3:ℕ):ℝ)/(2*((m+2:ℕ):ℝ)) =
       ((m+1:ℕ):ℝ)/(2*((m+2:ℕ):ℝ)):=by
     push_cast;field_simp[hm2.ne'];ring
   have pz:(1/2:E0)^(u+s)=ofReal ((1/2:ℝ)^(u+s)):=by
     rw[ofReal_pow (by norm_num),ofReal_div_of_pos (by norm_num)];simp
   rw[pz,←ofReal_mul (by positivity),←ofReal_mul (by positivity)]
   congr 1;rw[je,q483,pow_add,pow_add,pow_one]
   have h1:(((m+2:ℕ):ℝ)/((m+3:ℕ):ℝ))^u *
       (((m+3:ℕ):ℝ)/(2*((m+2:ℕ):ℝ)))^u=(1/2:ℝ)^u:=by
     rw[←mul_pow];congr 1;field_simp[hm2.ne',hm3.ne']
   have h2:(((m+1:ℕ):ℝ)/(2*((m+2:ℕ):ℝ)))^s =
       (1/2:ℝ)^s*(((m+1:ℕ):ℝ)/((m+2:ℕ):ℝ))^s:=by
     rw[←mul_pow];congr 1;ring
   rw[h2]
   calc (1/2:ℝ)^u*(1/2:ℝ)^s *
         (1/((m+1:ℕ):ℝ)*(((m+1:ℕ):ℝ)/((m+2:ℕ):ℝ)*(((m+1:ℕ):ℝ)/((m+2:ℕ):ℝ))^s))
       = (1/((m+2:ℕ):ℝ))*(1/2:ℝ)^u*((1/2:ℝ)^s*(((m+1:ℕ):ℝ)/((m+2:ℕ):ℝ))^s):=by
           field_simp[hm1.ne',hm2.ne']
     _=_:=by rw[←h1];ring
lemma vu:∀(m u:ℕ) (F:(Fin (m+2)→ℕ)→E0),kn (m+1) u F=kn m u (fun v=>∑' c:Fin (v (last m))→ℕ,
    (1/2:E0)^(1+2*∑ j,c j)*F (snoc v (1+∑ j,c j))):=by
 intro m;induction m with
 | zero =>
  intro u F;simp only[kn];rw[←ENNReal.tsum_mul_left];congr 1;funext c
  have pl:(1/2:E0)^(u+∑ j:Fin u,c j)*(1/2:E0)^(1+∑ j:Fin u,c j) =
    (1/2:E0)^u*(1/2:E0)^(1+2*∑ j:Fin u,c j):=by
   rw[←pow_add,←pow_add];congr 1;omega
  have harg:(cons u (fun _:Fin 1=>1+∑ j:Fin u,c j):Fin 2→ℕ) =
    snoc (fun _:Fin 1=>u) (1+∑ j:Fin u,c j):=by
   funext i;fin_cases i <;> simp[snoc]
  rw[←mul_assoc,pl,mul_assoc,harg]
 | succ m ih =>
  intro u F;unfold kn;congr 1;funext c;congr 1;rw[ih (1+∑ j:Fin u,c j) (fun tail=>F (cons u tail))];congr 1;funext v;congr 1;funext c'
  have harg:(cons u (snoc v (1+∑ j:Fin (v (last m)),c' j)):Fin (m+3)→ℕ) =
    snoc (cons u v:Fin (m+2)→ℕ) (1+∑ j:Fin (v (last m)),c' j):=by
   funext i;refine Fin.cases ?_ (fun j=>?_) i
   ·simp[snoc]
   ·refine Fin.lastCases ?_ (fun j'=>?_) j
    ·simp[snoc]
    ·have hj':j'.val< m+1:=j'.isLt;simp only[Fin.cons_succ,snoc,Fin.val_succ,Fin.val_castSucc,Nat.add_lt_add_iff_right,hj',dite_true,cast_eq];have h1:(j'.castSucc.castLT hj':Fin (m+1))=j':=Fin.ext rfl
     have h2:(j'.castSucc.succ.castLT (by simp[hj']):Fin (m+2))=j'.succ:=Fin.ext rfl
     rw[h1,h2,Fin.cons_succ]
  exact congrArg (fun x=>(1/2:E0)^(1+2*∑ j:Fin (v (last m)),c' j)*F x) harg
lemma jM:∀(m:ℕ) (F:(Fin (m+1)→ℕ)→E0),(∑' xs:{xs:List ℕ // qT (m+2) xs},qO xs.1*F (fun j:Fin (m+1)=>qU (m+1 - j.val) 1 xs.1)) =
     kn m 1 F:=by
 intro m;induction m with
 | zero =>
   intro F
   have q603:∀ xs:{xs:List ℕ // qT 2 xs},xs=⟨[2],⟨by omega,by omega,Or.inl rfl,rfl⟩⟩:=by
     rintro⟨xs,hxs⟩;apply ext
     cases xs with
     | nil=>dsimp[qT,qN] at hxs;omega
     | cons y ys =>
       obtain⟨_,_,vD,vB⟩:=hxs
       have hy1:=yz (by omega) vB
       have hy2:y=2:=by omega
       subst hy2
       cases ys with
       | nil=>rfl
       | cons _ _=>dsimp[qN] at vB;omega
   rw[tsum_eq_single ⟨[2],⟨by omega,by omega,Or.inl rfl,rfl⟩⟩ (fun xs h=>absurd (q603 xs) h)]
   simp[qO,kn,qU]
 | succ m ih =>
   intro F;rw[vu,←ih]
   let e:{xs:List ℕ // qT (m+3) xs} ≃
       Σ xs':{xs':List ℕ // qT (m+2) xs'},(Fin (qU 1 1 xs'.1)→ℕ):=
     { toFun:=fun xs =>
         have q43:∃ w,xs.1=2 :: w∧qN (m+3) 2 w:=by
           cases h:xs.1 with
           | nil=>have:=xs.2;rw[h] at this;dsimp[qT,qN] at this;omega
           | cons y ys =>
             have:=xs.2;rw[h] at this;obtain⟨_,_,vD,vB⟩:=this
             have hy1:=yz (by omega) vB
             exact⟨ys,by congr 1;omega,by rwa [show y=2 by omega] at vB⟩
         let w:=xs.1.tail
         have hw:qN (m+3) 2 w:=by
           rcases q43 with ⟨w',hw',h⟩;dsimp[w];rw[hw'];exact h
         have her:=wB (by omega:2≤ m+2) w.length le_rfl le_rfl hw
         let xs':{xs':List ℕ // qT (m+2) xs'}:=⟨(qG 2 w).1,her.2.1⟩
         have uy:(qG 2 w).2.length=qU 1 1 xs'.1:=by
           rw[zX (by omega) xs'.2];exact her.2.2
         ⟨xs',fun j=>(qG 2 w).2.get (Fin.cast uy.symm j)⟩
       invFun:=fun q =>
         have uy:(ofFn q.2).length=(1 :: q.1.1).count 1:=by
           rw[length_ofFn,zX (by omega) q.1.2]
         ⟨2 :: qL 1 q.1.1 (ofFn q.2),⟨by omega,by omega,Or.inl rfl,yK (by omega) q.1.2 uy⟩⟩
       left_inv:=fun xs=>by
         apply ext;dsimp only
         have q43:xs.1=2 :: xs.1.tail∧qN (m+3) 2 xs.1.tail:=by
           cases h:xs.1 with
           | nil=>have:=xs.2;rw[h] at this;dsimp[qT,qN] at this;omega
           | cons y ys =>
             have:=xs.2;rw[h] at this;obtain⟨_,_,vD,vB⟩:=this
             have hy1:=yz (by omega) vB
             have hy2:y=2:=by omega
             subst hy2;exact⟨rfl,vB⟩
         have her:=wB (by omega:2≤ m+2) xs.1.tail.length le_rfl le_rfl q43.2
         have q175:(qG 2 xs.1.tail).2.length=qU 1 1 (qG 2 xs.1.tail).1:=by
           rw[zX (by omega) her.2.1];exact her.2.2
         have q576:ofFn (fun j:Fin (qU 1 1 (qG 2 xs.1.tail).1)=>(qG 2 xs.1.tail).2.get (Fin.cast q175.symm j)) =
             (qG 2 xs.1.tail).2:=by
           refine List.ext_get ?_ fun i h1 h2=>by simp
           rw[length_ofFn,q175]
         rw[q576,her.1,←q43.1]
       right_inv:=fun⟨xs',c⟩=>by
         dsimp only
         have uy:(ofFn c).length=(1 :: xs'.1).count 1:=by
           rw[length_ofFn,zX (by omega) xs'.2]
         have her:=yA (by omega:2≤ m+2) xs'.2 uy
         have q222:(qG 2 (qL 1 xs'.1 (ofFn c))).1=xs'.1:=by rw[her]
         have q403:(qG 2 (qL 1 xs'.1 (ofFn c))).2=ofFn c:=by rw[her]
         refine Sigma.ext (ext q222) ?_;refine Function.hfunext (congrArg (fun l=>Fin (qU 1 1 l)) q222) fun i j hij=>?_
         have uf:i.val=j.val:=by
           have hsig:(⟨qU 1 1 (qG 2 (qL 1 xs'.1 (ofFn c))).1,i⟩:Σ n,Fin n) =
               ⟨qU 1 1 xs'.1,j⟩:=Sigma.ext (congrArg (qU 1 1) q222) hij
           exact congrArg (fun q:Σ n,Fin n=>q.2.val) hsig
         exact heq_of_eq (by
           simp only[List.get_eq_getElem,Fin.val_cast]
           have h2:(qG 2 (qL 1 xs'.1 (ofFn c))).2[i.val]'(by rw[q403];simp;exact uf ▸ j.isLt) =
               (ofFn c)[j.val]'(by simp):=by
             simp only[q403,uf]
           simpa using h2) }
   rw[←e.symm.tsum_eq,tsum_sigma'];congr 1;funext xs';rw[←ENNReal.tsum_mul_left]
   have q107:(fun j:Fin (m+1)=>qU (m+1 - j.val) 1 xs'.1) (last m)=qU 1 1 xs'.1:=by
     simp[last]
   let eFin:(Fin (qU 1 1 xs'.1)→ℕ) ≃
       (Fin ((fun j:Fin (m+1)=>qU (m+1 - j.val) 1 xs'.1) (last m))→ℕ):=
     Equiv.arrowCongr (finCongr q107.symm) (Equiv.refl ℕ)
   rw[←eFin.tsum_eq];congr 1;funext c
   have q144:(ofFn c).length=(1 :: xs'.1).count 1:=by
     rw[length_ofFn,zX (by omega) xs'.2]
   have q309:(ofFn c).sum=∑ j:Fin (qU 1 1 xs'.1),c j:=List.sum_ofFn
   have pe:qO (2 :: qL 1 xs'.1 (ofFn c)) =
       qO xs'.1*(1/2:E0)^(1+2*∑ j:Fin (qU 1 1 xs'.1),c j):=by
     unfold qO
     rw[length_cons,wx (by omega) xs'.2 q144,q309,←pow_add]
     congr 1;omega
   have hvec:(fun j:Fin (m+2)=>qU (m+2 - j.val) 1 (2 :: qL 1 xs'.1 (ofFn c))) =
       snoc (fun j:Fin (m+1)=>qU (m+1 - j.val) 1 xs'.1) (1+∑ j:Fin (qU 1 1 xs'.1),c j):=by
     funext j
     by_cases hj:j.val< m+1
     · simp only[snoc,hj,dite_true]
       have vK:m+2 - j.val=(m+1 - j.val)+1:=by omega
       rw[vK,qU,if_neg (by omega),zero_add]
       exact yB (by omega) (m+1 - j.val) (by omega) xs'.2 q144
     · have pT:j=last (m+1):=Fin.ext (by simp only[Fin.val_last];omega)
       subst pT
       simp only[Fin.val_last,Fin.snoc_last,show m+2 - (m+1)=1 by omega,qU,true_and,ite_true]
       change 1+qU 1 (1+1) (qL 1 xs'.1 (ofFn c))=_
       rw[yL (by omega) xs'.2 q144,q309]
   have q215:(∑ j:Fin ((fun j:Fin (m+1)=>qU (m+1 - j.val) 1 xs'.1) (last m)),
       eFin c j)=∑ j:Fin (qU 1 1 xs'.1),c j:=
     Fintype.sum_equiv (finCongr q107) _ _ (fun _=>rfl)
   dsimp only[e,coe_fn_symm_mk];rw[pe,hvec,q215,mul_assoc]
lemma ki (m:ℕ) (F:(Fin (m+1)→ℕ)→E0):(∑' xs:{xs:List ℕ // qT (m+2) xs},qO xs.1*F (fun j:Fin (m+1)=>qU (m+1 - j.val) 1 xs.1)) =
   ofReal (1/((m+2:ℕ):ℝ))*qS m 1 F:=by
 rw[jM,jL]
 congr 2;rw[pow_one];field_simp[(by positivity:((m+1:ℕ):ℝ)≠0)]
lemma vj (m:ℕ):∀(k:ℕ) (hk:k≤ m) {s:ℝ} (_hs0:0≤ s) (_hs1:s≤1),qS m 1 (fun v=>ofReal (s^(v ⟨k,by omega⟩))) =
   ofReal (s/(1+(((m+1 - k:ℕ):ℝ)*(k:ℝ)/((m+2:ℕ):ℝ))*(1 - s))):=by
 intro k;induction k with
 | zero =>
  intro _ s _ _
  rw[show (⟨0,by omega⟩:Fin (m+1))=0 from rfl,yC m 1 (fun n=>ofReal (s^n))]
  simp
 | succ k ih =>
  intro hk s pZ hs1;rw[kd m k hk 1 (fun n=>ofReal (s^n))];set i:ℕ:=m+1 - k
  have hi2:2≤ i:=by omega
  set p:ℝ:=((i+1:ℕ):ℝ)/(2*(i:ℝ))
  have uc:0< p:=by positivity
  have uV:p<1:=by
   dsimp[p];rw[div_lt_one (by positivity)];push_cast
   have:(2:ℝ)≤(i:ℝ):=by exact_mod_cast hi2
   linarith
  have hq:1 - p=((i - 1:ℕ):ℝ)/(2*(i:ℝ)):=by
   dsimp[p];rw[cast_sub (by omega:1≤ i)];push_cast
   field_simp[(by positivity:(i:ℝ)≠0)];ring
  have hst:∀ u:ℕ,zm p u (fun n=>ofReal (s^n)) =
    ofReal s*ofReal ((p/(1 - (1 - p)*s))^u):=fun u=>by
   rw[vv uc uV pZ hs1 u,ofReal_mul pZ]
  simp_rw[hst];rw[ye];set w:ℝ:=p/(1 - (1 - p)*s)
  have hden:0<1 - (1 - p)*s:=by nlinarith
  rw[ih (by omega) (div_nonneg uc.le hden.le) ((div_le_one hden).mpr (by nlinarith)),←ofReal_mul pZ]
  congr 1;set M:ℝ:=((m+2:ℕ):ℝ)
  have vG:0<M:=by positivity
  have q567:(0:ℝ)<(i:ℝ):=by positivity
  have h1mw:1 - w=(1 - p)*(1 - s)/(1 - (1 - p)*s):=by dsimp[w];field_simp[hden.ne'];ring
  have hqp:(1 - p)/p=((i - 1:ℕ):ℝ)/((i+1:ℕ):ℝ):=by
   rw[hq];dsimp[p];field_simp[q567.ne',(by positivity:((i+1:ℕ):ℝ)≠0)]
  have hMi:(i:ℝ)+(k:ℝ)+1=M:=by
   dsimp[M,i];exact_mod_cast (by omega:(m+1 - k)+k+1=m+2)
  have h1r:1+(i:ℝ)*(k:ℝ)/M=((i+1:ℕ):ℝ)*((k+1:ℕ):ℝ)/M:=by
   push_cast;field_simp[vG.ne'];nlinarith
  have q387:(1 - p)/p*(1+(i:ℝ)*(k:ℝ)/M) =
    ((m+1 - (k+1):ℕ):ℝ)*((k+1:ℕ):ℝ)/M:=by
   rw[hqp,h1r,show m+1 - (k+1)=i - 1 by omega]
   field_simp[(by positivity:((i+1:ℕ):ℝ)≠0),vG.ne']
  have q541:s*(w/(1+(i:ℝ)*(k:ℝ)/M*(1 - w))) =
    s/(1+((1 - p)/p*(1+(i:ℝ)*(k:ℝ)/M))*(1 - s)):=by
   rw[h1mw];dsimp[w]
   have pX:1+(i:ℝ)*(k:ℝ)/M*((1 - p)*(1 - s)/(1 - (1 - p)*s))≠0:=by positivity
   have hd2:1+(1 - p)/p*(1+(i:ℝ)*(k:ℝ)/M)*(1 - s)≠0:=by positivity
   have hA:(1+(i:ℝ)*(k:ℝ)/M*((1 - p)*(1 - s)/(1 - (1 - p)*s)))*(1 - (1 - p)*s) =
     p*(1+(1 - p)/p*(1+(i:ℝ)*(k:ℝ)/M)*(1 - s)):=by
    rw[add_mul,one_mul,mul_assoc,div_mul_cancel₀ _ hden.ne'];field_simp[uc.ne',vG.ne'];ring
   have hdiv:p/(1 - (1 - p)*s)/(1+(i:ℝ)*(k:ℝ)/M*((1 - p)*(1 - s)/(1 - (1 - p)*s))) =
     1/(1+(1 - p)/p*(1+(i:ℝ)*(k:ℝ)/M)*(1 - s)):=by
    rw[div_div,mul_comm (1 - (1 - p)*s),hA,div_eq_div_iff (mul_ne_zero uc.ne' hd2) hd2];ring
   rw[hdiv,mul_one_div]
  rw[q541,q387]
lemma vl (m:ℕ):∀(k:ℕ) (hk:k≤ m),qS m 1 (fun v=>(v ⟨k,by omega⟩:E0)) =
   ofReal ((((m+1 - k:ℕ)+1:ℕ):ℝ)*((k+1:ℕ):ℝ)/((m+2:ℕ):ℝ)):=by
 intro k;induction k with
 | zero =>
  intro _
  rw[show (⟨0,by omega⟩:Fin (m+1))=0 from rfl,yC m 1 (fun n=>(n:E0))]
  have h1:(((m+1 - 0+1:ℕ):ℝ)*((0+1:ℕ):ℝ))/((m+2:ℕ):ℝ)=1:=by
   have:m+1 - 0+1=m+2:=by omega
   rw[this,Nat.zero_add,cast_one,mul_one,div_self (by positivity)]
  rw[h1,ofReal_one,cast_one]
 | succ k ih =>
  intro hk;rw[kd m k hk 1 (fun n=>(n:E0))];set i:ℕ:=m+1 - k
  have hi2:2≤ i:=by omega
  set p:ℝ:=((i+1:ℕ):ℝ)/(2*(i:ℝ))
  have uc:0< p:=by positivity
  have uV:p<1:=by
   dsimp[p];rw[div_lt_one (by positivity)];push_cast
   have:(2:ℝ)≤(i:ℝ):=by exact_mod_cast hi2
   linarith
  have hqp:(1 - p)/p=((i - 1:ℕ):ℝ)/((i+1:ℕ):ℝ):=by
   dsimp[p];rw[cast_sub (by omega:1≤ i)];push_cast
   field_simp[(by positivity:(i:ℝ)≠0),(by positivity:(i:ℝ)+1≠0)];ring
  have hst:∀ u:ℕ,zm p u (fun n=>(n:E0)) =
    (1:E0)+ofReal ((1 - p)/p)*(u:E0):=fun u=>by
   rw[vw uc uV u,ofReal_add zero_le_one (by positivity),ofReal_one,ofReal_mul (cast_nonneg u),ofReal_natCast,mul_comm]
  simp_rw[hst]
  rw[wg,yc,ye,ih (by omega),←ofReal_mul (by positivity),←ofReal_one,←ofReal_add zero_le_one (by positivity)]
  congr 1;rw[hqp]
  have q54:((m+1 - (k+1)+1:ℕ):ℝ)=(i:ℝ):=by
   exact_mod_cast (by omega:m+1 - (k+1)+1=i)
  have q301:((i - 1:ℕ):ℝ)=(i:ℝ) - 1:=by rw[cast_sub (by omega:1≤ i)];simp
  have hMi:(i:ℝ)+(k:ℝ)+1=((m+2:ℕ):ℝ):=by
   exact_mod_cast (by omega:i+k+1=m+2)
  rw[q54,q301]
  have vC:((m+2:ℕ):ℝ)≠0:=by positivity
  have hi1':((i+1:ℕ):ℝ)≠0:=by positivity
  have hk1':((k+1:ℕ):ℝ)=(k:ℝ)+1:=by push_cast;ring
  have hk2':((k+1+1:ℕ):ℝ)=(k:ℝ)+2:=by push_cast;ring
  have q562:((i+1:ℕ):ℝ)=(i:ℝ)+1:=by push_cast;ring
  rw[hk1',hk2',q562]
  field_simp[vC,(by positivity:(i:ℝ)+1≠0)];nlinarith
lemma jQ (m k:ℕ) (hk:k≤ m):ofReal (log ((((m+1 - k:ℕ)+1:ℕ):ℝ)*((k+1:ℕ):ℝ)/((m+2:ℕ):ℝ))) ≤
   qS m 1 (fun v=>ofReal (qh (v ⟨k,by omega⟩))):=by
 set r:ℝ:=((m+1 - k:ℕ):ℝ)*(k:ℝ)/((m+2:ℕ):ℝ)
 have hr0:0≤ r:=by positivity
 have h1r:1+r=(((m+1 - k:ℕ)+1:ℕ):ℝ)*((k+1:ℕ):ℝ)/((m+2:ℕ):ℝ):=by
  dsimp[r]
  have ua:((m+1 - k:ℕ):ℝ)+(k:ℝ)+1=((m+2:ℕ):ℝ):=by
   exact_mod_cast (by omega:(m+1 - k)+k+1=m+2)
  have h1:(((m+1 - k:ℕ)+1:ℕ):ℝ)=((m+1 - k:ℕ):ℝ)+1:=by push_cast;ring
  have h2:((k+1:ℕ):ℝ)=(k:ℝ)+1:=by push_cast;ring
  rw[h1,h2];field_simp[(by positivity:((m+2:ℕ):ℝ)≠0)];nlinarith
 have q109:∀(n u:ℕ) (H:(Fin (n+1)→ℕ)→ℝ→E0),
   (∀ v,Measurable (H v))→Measurable (fun s=>qS n u (fun v=>H v s)):=by
  intro n;induction n with
  | zero=>intro u H hH;exact hH _
  | succ n ih =>
   intro u H hH;unfold qS zm;exact Measurable.tsum fun c=>measurable_const.mul (ih _ (fun tail s=>H (cons u tail) s) fun _=>hH _)
 have q313:∀(n u:ℕ) (H:(Fin (n+1)→ℕ)→ℝ→E0),(∀ v,Measurable (H v))→ qS n u (fun v=>∫⁻ s in Ioo (0:ℝ) 1,H v s) =
    ∫⁻ s in Ioo (0:ℝ) 1,qS n u (fun v=>H v s):=by
  intro n;induction n with
  | zero=>intro _ _ _;rfl
  | succ n ih =>
   intro u H hH;unfold qS zm
   have h1:∀ c:Fin u→ℕ,ofReal (qZ (((n+3:ℕ):ℝ)/(2*((n+2:ℕ):ℝ))) c)*qS n (1+∑ j,c j) (fun tail=>∫⁻ s in Ioo (0:ℝ) 1,H (cons u tail) s)=∫⁻ s in Ioo (0:ℝ) 1,ofReal (qZ (((n+3:ℕ):ℝ)/(2*((n+2:ℕ):ℝ))) c) *
       qS n (1+∑ j,c j) (fun tail=>H (cons u tail) s):=fun c=>by
    rw[ih _ (fun tail s=>H (cons u tail) s) (fun _=>hH _),←lintegral_const_mul _ (q109 n _ (fun tail s=>H (cons u tail) s) fun _=>hH _)]
   simp_rw[h1]
   rw[←lintegral_tsum (f:=fun c s=>ofReal (qZ (((n+3:ℕ):ℝ)/(2*((n+2:ℕ):ℝ))) c)*qS n (1+∑ j,c j) (fun tail=>H (cons u tail) s))
    fun c=>(measurable_const.mul (q109 n _ (fun tail s=>H (cons u tail) s) fun _=>hH _)).aemeasurable]
 have q248:qS m 1 (fun v=>ofReal (qh (v ⟨k,by omega⟩))) =
   ∫⁻ s in Ioo (0:ℝ) 1,ofReal ((1+r)/(1+r*(1 - s))):=by
  simp_rw[jn]
  rw[q313 m 1 (fun v s=>ofReal (∑ j∈range (v ⟨k,by omega⟩),s^j)) (fun _=>by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs=>?_
  have pZ:0≤ s:=hs.1.le;have hs1:s<1:=hs.2;have h1s:0<1 - s:=by linarith
  have pa:∀ n:ℕ,∑ j∈range n,s^j=(1 - s^n)/(1 - s):=fun n=>by
   rw[geom_sum_eq hs1.ne];field_simp[h1s.ne',sub_ne_zero.mpr hs1.ne];ring
  have ug:qS m 1 (fun v=>ofReal (∑ j∈range (v ⟨k,by omega⟩),s^j))+ofReal (1/(1 - s))*qS m 1 (fun v=>ofReal (s^(v ⟨k,by omega⟩))) =
    ofReal (1/(1 - s)):=by
   rw[←ye,←wg]
   have hpt:∀ v:Fin (m+1)→ℕ,ofReal (∑ j∈range (v ⟨k,by omega⟩),s^j)+ofReal (1/(1 - s))*ofReal (s^(v ⟨k,by omega⟩)) =
     ofReal (1/(1 - s)):=fun v=>by
    rw[←ofReal_mul (by positivity),←ofReal_add (sum_nonneg fun _ _=>pow_nonneg pZ _) (by positivity),pa]
    congr 1;field_simp[h1s.ne'];ring
   simp_rw[hpt,yc]
  rw[vj m k hk pZ hs1.le] at ug
  have q76:ofReal ((1+r)/(1+r*(1 - s)))+ofReal (1/(1 - s))*ofReal (s/(1+r*(1 - s))) =
    ofReal (1/(1 - s)):=by
   rw[←ofReal_mul (by positivity),←ofReal_add (by positivity) (by positivity)]
   congr 1;field_simp[h1s.ne',(by positivity:1+r*(1 - s)≠0)];ring
  exact (ENNReal.add_left_inj (mul_ne_top ofReal_ne_top ofReal_ne_top)).mp
   (ug.trans q76.symm)
 rw[q248,←h1r]
 rcases eq_or_lt_of_le hr0 with q180 | hr_pos
 ·rw[←q180];simp
 ·let F:ℝ→ℝ:=fun s=>-((1+r)/r)*log (1+r*(1 - s));let f:ℝ→ℝ:=fun s=>(1+r)/(1+r*(1 - s))
  have hF:∀ s∈Set.uIcc (0:ℝ) 1,HasDerivAt F (f s) s:=fun s hs=>by
   rw[Set.uIcc_of_le zero_le_one] at hs
   have hd:0<1+r*(1 - s):=by nlinarith [hs.1,hs.2]
   have h1:HasDerivAt (fun t=>1+r*(1 - t)) (-r) s:=by
    simpa using (((hasDerivAt_id s).const_sub (1:ℝ)).const_mul r).const_add (1:ℝ)
   exact ((h1.log hd.ne').const_mul (-((1+r)/r))).congr_deriv
    (by dsimp[f];field_simp[hr_pos.ne',hd.ne'])
  have vP:ContinuousOn f (Icc 0 1):=continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)))
    fun s hs=>(by nlinarith [hs.1,hs.2]:1+r*(1 - s)≠0)
  rw[zQ vP (fun s hs=>div_nonneg (by linarith) (by nlinarith [hs.1,hs.2])),integral_eq_sub_of_hasDerivAt hF (vP.intervalIntegrable_of_Icc zero_le_one)]
  refine ofReal_le_ofReal ?_
  have vK:F 1 - F 0=((1+r)/r)*log (1+r):=by
   dsimp[F];simp[log_one]
  rw[vK]
  have pA:0≤ log (1+r):=log_nonneg (by linarith)
  have hge1:1≤(1+r)/r:=(one_le_div hr_pos).mpr (by linarith)
  nlinarith
private noncomputable def wC (i₀ K:ℕ) (A:ℕ→ℝ):ℕ→ℕ→E0
 | 0,u=>ofReal (qh u+A i₀)
 | L+1,u=>if u≤K then ofReal (qh u+A (i₀+L+1))
  else zm (((i₀+L+2:ℕ):ℝ)/(2*((i₀+L+1:ℕ):ℝ))) u (wC i₀ K A L)
private noncomputable def wp (i₀ K:ℕ):ℕ→ℕ→E0
 | 0,u=>if u≤K then 1 else 0
 | L+1,u=>if u≤K then 1
  else zm (((i₀+L+2:ℕ):ℝ)/(2*((i₀+L+1:ℕ):ℝ))) u (wp i₀ K L)
private noncomputable def wD (i₀ K:ℕ):ℕ→ℕ→E0
 | 0,u=>if u≤K then 0 else 1
 | L+1,u=>if u≤K then 0
  else zm (((i₀+L+2:ℕ):ℝ)/(2*((i₀+L+1:ℕ):ℝ))) u (wD i₀ K L)
private noncomputable def kI (i₀:ℕ):ℕ→ℕ→E0
 | 0,u=>(u:E0)
 | L+1,u=>zm (((i₀+L+2:ℕ):ℝ)/(2*((i₀+L+1:ℕ):ℝ))) u (kI i₀ L)
open scoped Classical in
lemma jq {M i₀ i₁ K:ℕ} (hM:4≤M) (hi₀:1≤ i₀) (hi₀₁:i₀≤ i₁) (hi₁:i₁≤M - 1) (uC:qh K< log ((i₀+1:ℕ):ℝ)):(∑' xs:{xs:List ℕ // qT M xs},if ∃ i,i₀≤ i∧i≤ i₁∧qU i 1 xs.1≤K then qO xs.1 else 0)≤ ofReal (1/(M:ℝ))*ofReal ((1+log (((i₁:ℝ)/(i₀:ℝ))*((M:ℝ)/((M - i₁:ℕ):ℝ)))) /
         (log ((i₀+1:ℕ):ℝ) - qh K)):=by
 set m:ℕ:=M - 2
 have pS:m+2=M:=by omega
 let hitEv:(Fin (m+1)→ℕ)→Prop:=fun v=>∃ j:Fin (m+1),i₀≤ m+1 - j.val∧m+1 - j.val≤ i₁∧v j≤K
 have ug:(∑' xs:{xs:List ℕ // qT M xs},if ∃ i,i₀≤ i∧i≤ i₁∧qU i 1 xs.1≤K then qO xs.1 else 0) =
     ofReal (1/(M:ℝ))*qS m 1 (fun v=>if hitEv v then 1 else 0):=by
   have q237:(∑' xs:{xs:List ℕ // qT M xs},if ∃ i,i₀≤ i∧i≤ i₁∧qU i 1 xs.1≤K then qO xs.1 else 0)=∑' xs:{xs:List ℕ // qT (m+2) xs},
       qO xs.1*(if hitEv (fun j:Fin (m+1)=>qU (m+1 - j.val) 1 xs.1) then 1 else 0):=by
     have vK:∀ {M':ℕ} (h:m+2=M'),(∑' xs:{xs:List ℕ // qT M' xs},if ∃ i,i₀≤ i∧i≤ i₁∧qU i 1 xs.1≤K then qO xs.1 else 0)=∑' xs:{xs:List ℕ // qT (m+2) xs},
           qO xs.1*(if hitEv (fun j:Fin (m+1)=>qU (m+1 - j.val) 1 xs.1) then 1 else 0):=by
       rintro _ rfl;congr 1;funext xs
       have vS:(∃ i,i₀≤ i∧i≤ i₁∧qU i 1 xs.1≤K) ↔
           hitEv (fun j:Fin (m+1)=>qU (m+1 - j.val) 1 xs.1):=by
         constructor
         · rintro⟨i,h1,h2,h3⟩
           exact⟨⟨m+1 - i,by omega⟩,by dsimp;omega,by dsimp;omega,by simpa[show m+1 - (m+1 - i)=i by omega] using h3⟩
         · rintro⟨j,h1,h2,h3⟩;exact⟨m+1 - j.val,h1,h2,h3⟩
       by_cases h:∃ i,i₀≤ i∧i≤ i₁∧qU i 1 xs.1≤K
       · rw[if_pos h,if_pos (vS.mp h),mul_one]
       · rw[if_neg h,if_neg (mt vS.mpr h),mul_zero]
     exact vK pS
   rw[q237,ki m (fun v=>if hitEv v then 1 else 0),pS]
 rw[ug];gcongr;set C:ℝ:=log ((M:ℝ)*((M+1:ℕ):ℝ));let A:ℕ→ℝ:=fun i=>C - log ((i:ℝ)*((i+1:ℕ):ℝ))
 have uA:∀ i,1≤ i→ i≤M→0≤A i:=fun i h1 h2=>by
   dsimp[A,C];apply sub_nonneg.mpr;apply log_le_log (by positivity)
   have h1':(i:ℝ)≤(M:ℝ):=by exact_mod_cast h2
   have h2':((i+1:ℕ):ℝ)≤((M+1:ℕ):ℝ):=by exact_mod_cast Nat.add_le_add_right h2 1
   nlinarith
 have q333:∀ i j,1≤ i→ i≤ j→A j≤A i:=fun i j h1 h2=>by
   dsimp[A];apply sub_le_sub_left;apply log_le_log (by positivity)
   have h1':(i:ℝ)≤(j:ℝ):=by exact_mod_cast h2
   have h2':((i+1:ℕ):ℝ)≤((j+1:ℕ):ℝ):=by exact_mod_cast Nat.add_le_add_right h2 1
   nlinarith
 have q335:∀ i,2≤ i→ i≤M →
     A i+log ((((i+1:ℕ):ℝ)/(2*(i:ℝ)))/(1 - ((i+1:ℕ):ℝ)/(2*(i:ℝ))))=A (i - 1):=by
   intro i hi2 _
   have q68:(0:ℝ)<(i:ℝ):=by positivity
   have q598:0< i - 1:=by omega
   have q103:(0:ℝ)<((i - 1:ℕ):ℝ):=by positivity
   have q105:(0:ℝ)<((i+1:ℕ):ℝ):=by positivity
   have uN:(((i+1:ℕ):ℝ)/(2*(i:ℝ)))/(1 - ((i+1:ℕ):ℝ)/(2*(i:ℝ))) =
       ((i+1:ℕ):ℝ)/((i - 1:ℕ):ℝ):=by
     have q686:(2:ℝ)≤(i:ℝ):=by exact_mod_cast hi2
     have h1m:1 - ((i:ℝ)+1)/(2*(i:ℝ))=((i:ℝ) - 1)/(2*(i:ℝ)):=by
       field_simp[q68.ne'];ring
     rw[cast_sub (by omega:1≤ i)];push_cast;rw[h1m]
     field_simp[q68.ne',(by linarith:(i:ℝ) - 1≠0)]
   have q54:((i - 1+1:ℕ):ℝ)=(i:ℝ):=by exact_mod_cast (by omega:i - 1+1=i)
   dsimp[A];rw[uN,q54,log_div q105.ne' q103.ne',log_mul q68.ne' q105.ne',log_mul q103.ne' q68.ne'];ring
 have q381:∀(L u:ℕ),i₀+L≤M→1≤ u→ ofReal (qh u+A (i₀+L))≤ wC i₀ K A L u:=by
   intro L;induction L with
   | zero=>intro u _ _;simp[wC]
   | succ L ih =>
     intro u hLM hu;simp only[wC];split_ifs with huK
     · exact le_rfl
     · set i:ℕ:=i₀+L+1
       have hi2:2≤ i:=by omega
       set p:ℝ:=((i+1:ℕ):ℝ)/(2*(i:ℝ))
       have uc:0< p:=by positivity
       have uV:p<1:=by
         dsimp[p];rw[div_lt_one (by positivity)];push_cast
         have:(2:ℝ)≤(i:ℝ):=by exact_mod_cast hi2
         linarith
       have q477:1/2≤ p:=by
         dsimp[p];rw[div_le_div_iff₀ (by norm_num) (by positivity)];push_cast;linarith
       have hA_i:0≤A i:=uA i (by omega) (by omega)
       have q430:0≤A (i₀+L):=uA (i₀+L) (by omega) (by omega)
       have pA:0≤ log (p/(1 - p)):=log_nonneg ((one_le_div (by linarith)).mpr (by linarith))
       calc ofReal (qh u+A i)
           = ofReal (qh u)+ofReal (A i):=ofReal_add (wf u) hA_i
         _≤(zm p u (fun n=>ofReal (qh n))+ofReal (log (p/(1 - p)))) +
               ofReal (A i):=by gcongr;exact vo q477 uV hu
         _=zm p u (fun n=>ofReal (qh n))+ofReal (A (i₀+L)):=by
               rw[add_assoc,←ofReal_add pA hA_i,add_comm (log _)]
               congr 2;have:=q335 i hi2 (by omega);rwa [show i - 1=i₀+L by omega] at this
         _=zm p u (fun n=>ofReal (qh n+A (i₀+L))):=by
               rw[←wo uc uV u (ofReal (A (i₀+L))),←kG];congr 1;funext n;exact (ofReal_add (wf n) q430).symm
         _≤ zm p u (wC i₀ K A L):=by
               unfold zm
               exact tsum_le_tsum fun c=>mul_le_mul_of_nonneg_left
                 (ih (1+∑ j,c j) (by omega) (by omega)) bot_le
 have q258:∀(L u:ℕ),wp i₀ K L u+wD i₀ K L u=1:=by
   intro L;induction L with
   | zero=>intro u;simp only[wp,wD];split_ifs <;> simp
   | succ L ih =>
     intro u;simp only[wp,wD];split_ifs
     · simp
     · rw[←kG];simp_rw[ih]
       have hi2:2≤ i₀+L+1:=by omega
       have hi2R:(2:ℝ)≤((i₀+L+1:ℕ):ℝ):=by exact_mod_cast hi2
       exact wo (by positivity)
         (by rw[div_lt_one (by positivity)];push_cast at hi2R ⊢;linarith) u 1
 set μ:ℝ:=((i₀+1:ℕ):ℝ)
 have hμ_pos:0<μ:=by positivity
 have pcμ_nn:0≤ log μ:=log_nonneg (by dsimp[μ];norm_cast;omega)
 have q382:∀(L u:ℕ),i₀+L≤M→1≤ u→ wC i₀ K A L u≤ ofReal (qh K+A i₀)*wp i₀ K L u +
       ofReal (log μ+A i₀)*wD i₀ K L u+ofReal (1/μ)*kI i₀ L u:=by
   intro L;induction L with
   | zero =>
     intro u _ hu;simp only[wC,wp,wD,kI];split_ifs with huK
     · simp only[mul_one,mul_zero,add_zero];exact le_trans (ofReal_le_ofReal (add_le_add (vq huK) le_rfl)) le_self_add
     · simp only[mul_zero,zero_add,mul_one]
       rw[←ofReal_natCast,←ofReal_mul (by positivity),←ofReal_add (add_nonneg pcμ_nn (uA i₀ hi₀ (by omega))) (by positivity)]
       refine ofReal_le_ofReal ?_;have h1:=ve u hu hμ_pos
       linarith [show (1/μ)*(u:ℝ)=(u:ℝ)/μ by ring]
   | succ L ih =>
     intro u hLM hu;simp only[wC,wp,wD,kI];split_ifs with huK
     · simp only[mul_one,mul_zero,add_zero]
       exact le_trans (ofReal_le_ofReal (add_le_add (vq huK) (q333 i₀ (i₀+L+1) hi₀ (by omega)))) le_self_add
     · calc zm _ u (wC i₀ K A L)
           ≤ zm _ u (fun u'=>ofReal (qh K+A i₀)*wp i₀ K L u' +
               ofReal (log μ+A i₀)*wD i₀ K L u'+ofReal (1/μ)*kI i₀ L u'):=by
             unfold zm
             exact tsum_le_tsum fun c=>mul_le_mul_of_nonneg_left
               (ih (1+∑ j,c j) (by omega) (by omega)) bot_le
         _=_:=by rw[kG,kG,wP,wP,wP]
 have q192:∀(n a b:ℕ) (hb:a+b≤ n) (q279:n+1 - (a+b)=i₀) (u:ℕ),qS n u (fun v=>if ∃ j:Fin (n+1),a≤ j.val∧j.val≤ a+b∧v j≤K then (1:E0) else 0) =
       qS n u (fun v=>wp i₀ K b (v ⟨a,by omega⟩)):=by
   intro n;induction n with
   | zero =>
     intro a b hb _ u
     have ha0:a=0:=by omega
     have hb0:b=0:=by omega
     subst ha0;subst hb0;simp only[qS,wp];have vS:(∃ j:Fin 1,0≤ j.val∧j.val≤0∧u≤K)↔u≤K:=⟨fun⟨_,_,_,h⟩=>h,fun h=>⟨0,le_rfl,le_rfl,h⟩⟩
     by_cases h:u≤K
     · rw[if_pos (vS.mpr h),if_pos h]
     · rw[if_neg (mt vS.mp h),if_neg h]
   | succ n ih =>
     intro a b hb q279 u
     cases a with
     | zero =>
       cases b with
       | zero =>
         have hL:(fun v:Fin (n+2)→ℕ=>if ∃ j:Fin (n+2),0≤ j.val∧j.val≤0+0∧v j≤K then (1:E0) else 0) =
             fun v=>wp i₀ K 0 (v ⟨0,by omega⟩):=by
           funext v;simp only[wp]
           have vS:(∃ j:Fin (n+2),0≤ j.val∧j.val≤0+0∧v j≤K)↔v ⟨0,by omega⟩≤K:=⟨fun⟨j,_,hj,hv⟩=>by rwa [show j=⟨0,by omega⟩ from Fin.ext (show j.val=0 by omega)] at hv,fun hv=>⟨⟨0,by omega⟩,le_rfl,le_rfl,hv⟩⟩
           by_cases h:v ⟨0,by omega⟩≤K
           · rw[if_pos (vS.mpr h),if_pos h]
           · rw[if_neg (mt vS.mp h),if_neg h]
         rw[hL]
       | succ b' =>
         rw[show (⟨0,by omega⟩:Fin (n+2))=0 from rfl,yC (n+1) u (wp i₀ K (b'+1))]
         by_cases huK:u≤K
         · unfold qS
           have ui:∀ u',qS n u' (fun tail=>if ∃ j:Fin (n+2),0≤ j.val∧j.val≤0+(b'+1)∧(cons u tail:Fin (n+2)→ℕ) j≤K
               then (1:E0) else 0)=1:=fun u'=>by
             have hc:(fun tail:Fin (n+1)→ℕ=>if ∃ j:Fin (n+2),0≤ j.val∧j.val≤0+(b'+1)∧(cons u tail:Fin (n+2)→ℕ) j≤K
                 then (1:E0) else 0)=fun _=>1:=by
               funext tail;exact if_pos ⟨0,le_rfl,by simp,huK⟩
             rw[hc,yc]
           simp_rw[ui]
           rw[wo (by positivity) (by rw[div_lt_one (by positivity)];push_cast;linarith)]
           simp[wp,huK]
         · unfold qS
           have ui:∀ u',qS n u' (fun tail=>if ∃ j:Fin (n+2),0≤ j.val∧j.val≤0+(b'+1)∧(cons u tail:Fin (n+2)→ℕ) j≤K
               then (1:E0) else 0)=wp i₀ K b' u':=fun u'=>by
             have hc:(fun tail:Fin (n+1)→ℕ=>if ∃ j:Fin (n+2),0≤ j.val∧j.val≤0+(b'+1)∧(cons u tail:Fin (n+2)→ℕ) j≤K
                 then (1:E0) else 0) =
                 fun tail=>if ∃ j:Fin (n+1),0≤ j.val∧j.val≤0+b'∧tail j≤K then 1 else 0:=by
               funext tail
               have vS:(∃ j:Fin (n+2),0≤ j.val∧j.val≤0+(b'+1)∧(cons u tail:Fin (n+2)→ℕ) j≤K) ↔
                   (∃ j:Fin (n+1),0≤ j.val∧j.val≤0+b'∧tail j≤K):=by
                 constructor
                 · rintro⟨j,_,hj,hv⟩
                   rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j',rfl⟩
                   · exact absurd (by simpa using hv) huK
                   · exact⟨j',Nat.zero_le _,by simp only[Fin.val_succ] at hj;omega,by simpa using hv⟩
                 · rintro⟨j',_,hj',hv⟩
                   exact⟨j'.succ,Nat.zero_le _,by simp only[Fin.val_succ];omega,by simpa using hv⟩
               by_cases h:∃ j:Fin (n+1),0≤ j.val∧j.val≤0+b'∧tail j≤K
               · rw[if_pos (vS.mpr h),if_pos h]
               · rw[if_neg (mt vS.mp h),if_neg h]
             rw[hc,ih 0 b' (by omega) (by omega) u',
               show (⟨0,by omega⟩:Fin (n+1))=0 from rfl,yC n u' (wp i₀ K b')]
           simp_rw[ui];simp only[wp,huK,ite_false]
           rw[show n+2=i₀+b'+1 by omega,show n+3=i₀+b'+2 by omega]
     | succ a' =>
       unfold qS;congr 1;funext u'
       have hc:(fun tail:Fin (n+1)→ℕ=>if ∃ j:Fin (n+2),a'+1≤ j.val∧j.val≤ a'+1+b∧(cons u tail:Fin (n+2)→ℕ) j≤K
           then (1:E0) else 0) =
           fun tail=>if ∃ j:Fin (n+1),a'≤ j.val∧j.val≤ a'+b∧tail j≤K then 1 else 0:=by
         funext tail
         have vS:(∃ j:Fin (n+2),a'+1≤ j.val∧j.val≤ a'+1+b∧(cons u tail:Fin (n+2)→ℕ) j≤K) ↔
             (∃ j:Fin (n+1),a'≤ j.val∧j.val≤ a'+b∧tail j≤K):=by
           constructor
           · rintro⟨j,h1,h2,h3⟩
             rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j',rfl⟩
             · simp at h1
             · exact⟨j',by simp only[Fin.val_succ] at h1;omega,by simp only[Fin.val_succ] at h2;omega,by simpa using h3⟩
           · rintro⟨j',h1,h2,h3⟩
             exact⟨j'.succ,by simp only[Fin.val_succ];omega,by simp only[Fin.val_succ];omega,by simpa using h3⟩
         by_cases h:∃ j:Fin (n+1),a'≤ j.val∧j.val≤ a'+b∧tail j≤K
         · rw[if_pos (vS.mpr h),if_pos h]
         · rw[if_neg (mt vS.mp h),if_neg h]
       rw[hc];exact ih a' b (by omega) (by omega) u'
 have q136:∀(n a b:ℕ) (hb:a+b≤ n) (q279:n+1 - (a+b)=i₀) (u:ℕ),qS n u (fun v=>kI i₀ b (v ⟨a,by omega⟩)) =
       qS n u (fun v=>(v ⟨a+b,by omega⟩:E0)):=by
   intro n;induction n with
   | zero =>
     intro a b hb _ u
     have ha0:a=0:=by omega
     have hb0:b=0:=by omega
     subst ha0;subst hb0;simp[qS,kI]
   | succ n ih =>
     intro a b hb q279 u
     cases a with
     | zero =>
       cases b with
       | zero=>simp[kI]
       | succ b' =>
         rw[show (⟨0,by omega⟩:Fin (n+2))=0 from rfl,yC (n+1) u (kI i₀ (b'+1))]
         simp only[kI];unfold qS
         rw[show i₀+b'+1=n+2 by omega,show i₀+b'+2=n+3 by omega]
         congr 1;funext u'
         have h1:=ih 0 b' (by omega) (by omega) u'
         rw[show (⟨0,by omega⟩:Fin (n+1))=0 from rfl,yC n u' (kI i₀ b')] at h1
         have hR:(fun tail:Fin (n+1)→ℕ=>((cons u tail:Fin (n+2)→ℕ) ⟨0+(b'+1),by omega⟩:E0)) =
             fun tail=>(tail ⟨0+b',by omega⟩:E0):=by
           funext tail;rfl
         rw[hR];exact h1
     | succ a' =>
       unfold qS;congr 1;funext u'
       have hL:(fun tail:Fin (n+1)→ℕ=>kI i₀ b ((cons u tail:Fin (n+2)→ℕ) ⟨a'+1,by omega⟩)) =
           fun tail=>kI i₀ b (tail ⟨a',by omega⟩):=by funext tail;rfl
       have hR:(fun tail:Fin (n+1)→ℕ=>((cons u tail:Fin (n+2)→ℕ) ⟨a'+1+b,by omega⟩:E0)) =
           fun tail=>(tail ⟨a'+b,by omega⟩:E0):=by
         funext tail
         have:(⟨a'+1+b,by omega⟩:Fin (n+2))=(⟨a'+b,by omega⟩:Fin (n+1)).succ:=Fin.ext (by dsimp;omega)
         rw[this,Fin.cons_succ]
       rw[hL,hR];exact ih a' b (by omega) (by omega) u'
 set k₁:ℕ:=m+1 - i₁;set L:ℕ:=i₁ - i₀
 have hk₁:k₁≤ m:=by omega
 have hk₀:k₁+L≤ m:=by omega
 have hi₀_eq:m+1 - (k₁+L)=i₀:=by omega
 have hi₁_eq:m+1 - k₁=i₁:=by omega
 have q141:qS m 1 (fun v=>if hitEv v then (1:E0) else 0) =
     qS m 1 (fun v=>wp i₀ K L (v ⟨k₁,by omega⟩)):=by
   have hc:(fun v:Fin (m+1)→ℕ=>if hitEv v then (1:E0) else 0) =
       fun v=>if ∃ j:Fin (m+1),k₁≤ j.val∧j.val≤ k₁+L∧v j≤K then 1 else 0:=by
     funext v
     have vS:hitEv v↔∃ j:Fin (m+1),k₁≤ j.val∧j.val≤ k₁+L∧v j≤K:=⟨fun⟨j,h1,h2,h3⟩=>⟨j,by omega,by omega,h3⟩,fun⟨j,h1,h2,h3⟩=>⟨j,by omega,by omega,h3⟩⟩
     by_cases h:hitEv v
     · rw[if_pos h,if_pos (vS.mp h)]
     · rw[if_neg h,if_neg (mt vS.mpr h)]
   rw[hc];exact q192 m k₁ L hk₀ hi₀_eq 1
 set P_e:E0:=qS m 1 (fun v=>wp i₀ K L (v ⟨k₁,by omega⟩))
 set Q_e:E0:=qS m 1 (fun v=>wD i₀ K L (v ⟨k₁,by omega⟩))
 have hPQ:P_e+Q_e=1:=by dsimp[P_e,Q_e];rw[←wg];simp_rw[q258,yc]
 have q229:P_e≠⊤:=ne_top_of_le_ne_top one_ne_top (hPQ ▸ le_self_add);have q405:Q_e≠⊤:=ne_top_of_le_ne_top one_ne_top (hPQ ▸ le_add_self)
 have q529:P_e.toReal+Q_e.toReal=1:=by
   have h:=congrArg ENNReal.toReal hPQ;rwa [toReal_add q229 q405,ENNReal.toReal_one] at h
 have q95 :
     qS m 1 (fun v=>ofReal (qh (v ⟨k₁,by omega⟩)+A i₁))≤ ofReal (qh K+A i₀)*P_e+ofReal (log μ+A i₀)*Q_e +
       ofReal (1/μ)*qS m 1 (fun v=>(v ⟨k₁+L,by omega⟩:E0)):=by
   calc qS m 1 (fun v=>ofReal (qh (v ⟨k₁,by omega⟩)+A i₁))
       ≤ qS m 1 (fun v=>wC i₀ K A L (v ⟨k₁,by omega⟩)):=kv m 1 le_rfl fun v hv=>by
           simpa[show i₀+L=i₁ by omega] using q381 L (v ⟨k₁,by omega⟩) (by omega) (hv _)
     _≤ qS m 1 (fun v=>ofReal (qh K+A i₀)*wp i₀ K L (v ⟨k₁,by omega⟩) +
           ofReal (log μ+A i₀)*wD i₀ K L (v ⟨k₁,by omega⟩) +
           ofReal (1/μ)*kI i₀ L (v ⟨k₁,by omega⟩)):=
         kv m 1 le_rfl fun v hv=>q382 L (v ⟨k₁,by omega⟩) (by omega) (hv _)
     _=_:=by rw[wg,wg,ye,ye,ye,
         q136 m k₁ L hk₀ hi₀_eq 1]
 have q372 :
     ofReal (log (((i₁+1:ℕ):ℝ)*((M - i₁:ℕ):ℝ)/(M:ℝ))+A i₁) ≤
       qS m 1 (fun v=>ofReal (qh (v ⟨k₁,by omega⟩)+A i₁)):=by
   have pA:0≤ log (((i₁+1:ℕ):ℝ)*((M - i₁:ℕ):ℝ)/(M:ℝ)):=by
     apply log_nonneg;rw[one_le_div (by positivity:(0:ℝ)<(M:ℝ))]
     have h1:M≤(i₁+1)*(M - i₁):=by
       have q54:1≤M - i₁:=by omega
       have pE:M=i₁+(M - i₁):=by omega
       nlinarith
     exact_mod_cast h1
   rw[ofReal_add pA (uA i₁ (by omega) (by omega))]
   have vH:(fun v:Fin (m+1)→ℕ=>ofReal (qh (v ⟨k₁,by omega⟩)+A i₁)) =
       fun v=>ofReal (qh (v ⟨k₁,by omega⟩))+ofReal (A i₁):=by
     funext v;exact ofReal_add (wf _) (uA i₁ (by omega) (by omega))
   rw[vH,wg,yc];gcongr
   simpa[hi₁_eq,show k₁+1=M - i₁ by omega,pS] using jQ m k₁ hk₁
 have q389:ofReal (1/μ)*qS m 1 (fun v=>(v ⟨k₁+L,by omega⟩:E0)) ≤
     ofReal 1:=by
   rw[vl m (k₁+L) hk₀,←ofReal_mul (by positivity)]
   refine ofReal_le_ofReal ?_
   rw[hi₀_eq,show k₁+L+1=M - i₀ by omega,pS]
   have hMi0:((M - i₀:ℕ):ℝ)≤(M:ℝ):=by exact_mod_cast Nat.sub_le M i₀
   dsimp[μ]
   rw[show (1/((i₀+1:ℕ):ℝ))*(((i₀+1:ℕ):ℝ)*((M - i₀:ℕ):ℝ)/(M:ℝ))=((M - i₀:ℕ):ℝ)/(M:ℝ) by field_simp[(by positivity:((i₀+1:ℕ):ℝ)≠0)]]
   exact (div_le_one (by positivity)).mpr hMi0
 have uX:ofReal (log (((i₁+1:ℕ):ℝ)*((M - i₁:ℕ):ℝ)/(M:ℝ))+A i₁) ≤
     ofReal ((qh K+A i₀)*P_e.toReal+(log μ+A i₀)*Q_e.toReal+1):=by
   calc _≤_:=q372
     _≤_:=q95
     _≤ ofReal (qh K+A i₀)*P_e+ofReal (log μ+A i₀)*Q_e+ofReal 1:=
         add_le_add_right q389 _
     _=_:=by
       conv_lhs=>rw[←ofReal_toReal q229,←ofReal_toReal q405]
       rw[←ofReal_mul (add_nonneg (wf K) (uA i₀ hi₀ (by omega))),←ofReal_mul (add_nonneg pcμ_nn (uA i₀ hi₀ (by omega))),←ofReal_add (mul_nonneg (add_nonneg (wf K) (uA i₀ hi₀ (by omega))) toReal_nonneg)
           (mul_nonneg (add_nonneg pcμ_nn (uA i₀ hi₀ (by omega))) toReal_nonneg),
         ←ofReal_add (add_nonneg (mul_nonneg (add_nonneg (wf K) (uA i₀ hi₀ (by omega))) toReal_nonneg)
           (mul_nonneg (add_nonneg pcμ_nn (uA i₀ hi₀ (by omega))) toReal_nonneg)) zero_le_one]
 have q153:=(ofReal_le_ofReal_iff (add_nonneg (add_nonneg
   (mul_nonneg (add_nonneg (wf K) (uA i₀ hi₀ (by omega))) toReal_nonneg)
   (mul_nonneg (add_nonneg pcμ_nn (uA i₀ hi₀ (by omega))) toReal_nonneg)) zero_le_one)).mp uX
 rw[q141,←ofReal_toReal q229];refine ofReal_le_ofReal ?_
 have uZ:0< log μ - qh K:=by dsimp[μ];linarith
 rw[le_div_iff₀ uZ]
 rw[show Q_e.toReal=1 - P_e.toReal by linarith] at q153
 have q514 :
     log μ+(A i₀ - A i₁) - log (((i₁+1:ℕ):ℝ)*((M - i₁:ℕ):ℝ)/(M:ℝ)) =
       log (((i₁:ℝ)/(i₀:ℝ))*((M:ℝ)/((M - i₁:ℕ):ℝ))):=by
   have q334:A i₀ - A i₁ =
       log ((i₁:ℝ)*((i₁+1:ℕ):ℝ)) - log ((i₀:ℝ)*((i₀+1:ℕ):ℝ)):=by dsimp[A];ring
   rw[q334]
   have hi₁_pos:0< i₁:=by omega
   have hi₀_p:(0:ℝ)<(i₀:ℝ):=by positivity
   have hi₀1_p:(0:ℝ)<((i₀+1:ℕ):ℝ):=by positivity
   have hi₁_p:(0:ℝ)<(i₁:ℝ):=by positivity
   have hi₁1_p:(0:ℝ)<((i₁+1:ℕ):ℝ):=by positivity
   have hM_p:(0:ℝ)<(M:ℝ):=by positivity
   have q493:0<M - i₁:=by omega
   have hMi₁_p:(0:ℝ)<((M - i₁:ℕ):ℝ):=by positivity
   dsimp[μ];rw[log_mul hi₁_p.ne' hi₁1_p.ne',log_mul hi₀_p.ne' hi₀1_p.ne',log_div (mul_pos hi₁1_p hMi₁_p).ne' hM_p.ne',log_mul hi₁1_p.ne' hMi₁_p.ne',log_mul (div_pos hi₁_p hi₀_p).ne' (div_pos hM_p hMi₁_p).ne',log_div hi₁_p.ne' hi₀_p.ne',log_div hM_p.ne' hMi₁_p.ne'];ring
 nlinarith
open scoped Classical in
lemma kJ {M r₀ K:ℕ} (hM:6≤M) (hr₀:1≤ r₀) (hr₀_half:r₀≤(M+1)/2) (uC:qh K< log ((r₀+1:ℕ):ℝ)):(∑' xs:{xs:List ℕ // qT M xs},if ∃ k,r₀≤ k∧k≤M - r₀∧(1 :: xs.1).count k<K then qO xs.1 else 0)≤ ofReal (1/(M:ℝ))*ofReal (2*(2+log ((M:ℝ)/(r₀:ℝ))) /
         (log ((r₀+1:ℕ):ℝ) - qh K)):=by
 set i₁:ℕ:=(M+1)/2
 have vE:∀ xs:{xs:List ℕ // qT M xs},(if ∃ k,r₀≤ k∧k≤M - r₀∧(1 :: xs.1).count k<K then qO xs.1 else 0)≤(if ∃ i,r₀≤ i∧i≤ i₁∧qU i 1 xs.1≤K then qO xs.1 else 0) +
     (if ∃ i,r₀≤ i∧i≤ i₁∧qU i 1 (yu M xs.1)≤K then qO xs.1 else 0):=by
   intro xs
   by_cases h:∃ k,r₀≤ k∧k≤M - r₀∧(1 :: xs.1).count k<K
   · rw[if_pos h];rcases h with ⟨k,hk1,hk2,hcnt⟩
     by_cases q568:k≤ i₁
     · have h1:∃ i,r₀≤ i∧i≤ i₁∧qU i 1 xs.1≤K:=⟨k,hk1,q568,le_trans (ku k 1 xs.1) (le_of_lt hcnt)⟩;rw[if_pos h1];exact le_self_add
     · have hcnt':(1 :: yu M xs.1).count (M - k)<K:=by
         rw[vr (by omega) xs.2 (by omega) (by omega),show M - (M - k)=k by omega];exact hcnt
       have h2:∃ i,r₀≤ i∧i≤ i₁∧qU i 1 (yu M xs.1)≤K:=⟨M - k,by omega,by omega,le_trans (ku (M - k) 1 (yu M xs.1)) (le_of_lt hcnt')⟩
       rw[if_pos h2];exact le_add_self
   · rw[if_neg h];exact bot_le
 have q297 :
     (∑' xs:{xs:List ℕ // qT M xs},if ∃ i,r₀≤ i∧i≤ i₁∧qU i 1 (yu M xs.1)≤K then qO xs.1 else 0) =
     ∑' xs:{xs:List ℕ // qT M xs},
       if ∃ i,r₀≤ i∧i≤ i₁∧qU i 1 xs.1≤K then qO xs.1 else 0:=by
   let e:{xs:List ℕ // qT M xs} ≃ {xs:List ℕ // qT M xs}:=
     { toFun:=fun xs=>⟨yu M xs.1,kj (by omega) xs.2⟩
       invFun:=fun xs=>⟨yu M xs.1,kj (by omega) xs.2⟩
       left_inv:=fun xs=>ext (jf (by omega) xs.2)
       right_inv:=fun xs=>ext (jf (by omega) xs.2) }
   rw[←e.tsum_eq (fun xs=>if ∃ i,r₀≤ i∧i≤ i₁∧qU i 1 xs.1≤K then qO xs.1 else 0)];congr 1;funext xs
   dsimp[e];unfold qO;rw[vp (by omega) xs.2]
 have pz:=jq (M:=M) (i₀:=r₀) (i₁:=i₁) (K:=K)
   (by omega) hr₀ hr₀_half (by omega) uC
 have q373:1+log (((i₁:ℝ)/(r₀:ℝ))*((M:ℝ)/((M - i₁:ℕ):ℝ))) ≤
     2+log ((M:ℝ)/(r₀:ℝ)):=by
   have hi₁_pos:0< i₁:=by omega
   have q493:0<M - i₁:=by omega
   have hMi₁_p:(0:ℝ)<((M - i₁:ℕ):ℝ):=by positivity
   have uN:(i₁:ℝ)/((M - i₁:ℕ):ℝ)≤2:=by
     rw[div_le_iff₀ hMi₁_p];exact_mod_cast (by omega:i₁≤2*(M - i₁))
   have q293:((i₁:ℝ)/(r₀:ℝ))*((M:ℝ)/((M - i₁:ℕ):ℝ))≤2*((M:ℝ)/(r₀:ℝ)):=by
     rw[show ((i₁:ℝ)/(r₀:ℝ))*((M:ℝ)/((M - i₁:ℕ):ℝ))=((i₁:ℝ)/((M - i₁:ℕ):ℝ))*((M:ℝ)/(r₀:ℝ)) by ring]
     exact mul_le_mul_of_nonneg_right uN (by positivity)
   have h1:=log_le_log (by positivity) q293
   have h2:log (2*((M:ℝ)/(r₀:ℝ)))=log 2+log ((M:ℝ)/(r₀:ℝ)):=log_mul (by norm_num) (by positivity)
   have q570:=Real.log_two_lt_d9;linarith
 have uZ:0< log ((r₀+1:ℕ):ℝ) - qh K:=by linarith
 have q179:0≤2+log ((M:ℝ)/(r₀:ℝ)):=by
   have h1:1≤(M:ℝ)/(r₀:ℝ):=(one_le_div (by positivity)).mpr (by exact_mod_cast (by omega:r₀≤M))
   linarith [log_nonneg h1]
 have vD:(∑' xs:{xs:List ℕ // qT M xs},if ∃ i,r₀≤ i∧i≤ i₁∧qU i 1 xs.1≤K then qO xs.1 else 0)≤ ofReal (1/(M:ℝ)) *
       ofReal ((2+log ((M:ℝ)/(r₀:ℝ)))/(log ((r₀+1:ℕ):ℝ) - qh K)):=
   le_trans pz (mul_le_mul_of_nonneg_left (ofReal_le_ofReal (div_le_div_of_nonneg_right q373 uZ.le)) bot_le)
 calc _≤_:=tsum_le_tsum vE
   _=_:=ENNReal.tsum_add
   _≤ ofReal (1/(M:ℝ))*ofReal ((2+log ((M:ℝ)/(r₀:ℝ))) /
         (log ((r₀+1:ℕ):ℝ) - qh K)) +
       ofReal (1/(M:ℝ))*ofReal ((2+log ((M:ℝ)/(r₀:ℝ))) /
         (log ((r₀+1:ℕ):ℝ) - qh K)):=by
       rw[q297];exact add_le_add vD vD
   _=_:=by
       rw[←mul_add,←ofReal_add (div_nonneg q179 uZ.le) (div_nonneg q179 uZ.le)];congr 2;ring
end Bridge1D
end M0
end

section
open scoped BigOperators ENNReal
namespace M0
open MeasureTheory ProbabilityTheory OMA.S_mo_50137
namespace EN
variable {V:Type*} [Fintype V] [LinearOrder V]
def qt {N:EN V} (e:qp N) (dir:Bool):V:=if dir then e.u else e.v
def qW {N:EN V} (e:qp N) (dir:Bool):V:=if dir then e.v else e.u
lemma yM {N:EN V} (e:qp N) (dir:Bool) :
  qt e dir≠qW e dir:=by
 cases dir <;> simp[qt,qW,ne_of_lt e.lt,ne_of_gt e.lt]
lemma yv {N:EN V} (e:qp N) (dir:Bool) :
  N.qa (qt e dir) (qW e dir)=N.qa e.u e.v:=by
 cases dir
 ·simp[qt,qW,N.qc]
 ·simp[qt,qW]
def ql (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (dir:Bool) (i:ℕ) :
  qi N M:=
 if h0:i=0 then qi.o (qt e dir)
 else if uz:i<M then
  qi.i e ⟨if dir then i - 1 else M - 1 - i,by cases dir <;> dsimp <;> omega⟩
 else qi.o (qW e dir)
lemma yo (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (dir:Bool) :
  ql N hM e dir 0=qi.o (qt e dir):=by simp[ql]
lemma yn (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (dir:Bool) :
  ql N hM e dir M=qi.o (qW e dir):=by
 simp[ql,show M≠0 by omega]
lemma zq (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (dir:Bool)
  {i:ℕ} (hi1:1≤ i) (hiM:i<M) :
  ql N hM e dir i =
   qi.i e ⟨if dir then i - 1 else M - 1 - i,by cases dir <;> dsimp <;> omega⟩:=by
 simp[ql,show i≠0 by omega,hiM]
lemma qY (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (dir:Bool)
  {i:ℕ} (hi1:1≤ i) (hiM:i<M) (v:V) :
  ql N hM e dir i≠qi.o v:=by
 rw[zq N hM e dir hi1 hiM];intro h;cases h
lemma kh (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (dir:Bool)
  {i j:ℕ} (hi:i≤M) (hj:j≤M) (heq:ql N hM e dir i=ql N hM e dir j) :
  i=j:=by
 unfold ql at heq
 by_cases hi0:i=0 <;> by_cases hj0:j=0
 ·omega
 ·rw[dif_pos hi0,dif_neg hj0] at heq
  by_cases pK:j<M
  ·rw[dif_pos pK] at heq;cases heq
  ·rw[dif_neg pK] at heq;exact absurd (qi.o.inj heq) (yM e dir)
 ·rw[dif_neg hi0,dif_pos hj0] at heq
  by_cases q16:i<M
  ·rw[dif_pos q16] at heq;cases heq
  ·rw[dif_neg q16] at heq;exact absurd (qi.o.inj heq).symm (yM e dir)
 ·rw[dif_neg hi0,dif_neg hj0] at heq
  by_cases q16:i<M <;> by_cases pK:j<M
  ·rw[dif_pos q16,dif_pos pK] at heq;have hfin:=(qi.i.inj heq).2;have uf:=congrArg Fin.val hfin
   cases dir <;> dsimp at uf <;> omega
  ·rw[dif_pos q16,dif_neg pK] at heq;cases heq
  ·rw[dif_neg q16,dif_pos pK] at heq;cases heq
  ·omega
lemma zL (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (dir:Bool)
  {i:ℕ} (hi1:1≤ i) (hiM:i<M) (w:qi N M) :
  (qQ N M hM).qA (ql N hM e dir i) w =
   if w=ql N hM e dir (i - 1)∨w=ql N hM e dir (i+1) then (1/2:ℝ) else 0:=by
 rw[zq N hM e dir hi1 hiM]
 set k:Fin (M - 1):=⟨if dir then i - 1 else M - 1 - i,by cases dir <;> dsimp <;> omega⟩
 have hnb:(w=zF N M e k∨w=zA N M e k) ↔
   (w=ql N hM e dir (i - 1)∨w=ql N hM e dir (i+1)):=by
  cases dir
  ·
   have hL:zF N M e k=ql N hM e false (i+1):=by
    unfold zF ql
    by_cases hk0:k.val=0
    ·rw[dif_pos hk0,dif_neg (by omega),dif_neg (by dsimp[k] at hk0;omega)]
     simp[qW]
    ·rw[dif_neg hk0,dif_neg (by omega),dif_pos (by dsimp[k] at hk0;omega)]
     exact congrArg (qi.i e) (Fin.ext (by dsimp[k] at hk0 ⊢;omega))
   have hR:zA N M e k=ql N hM e false (i - 1):=by
    unfold zA ql
    by_cases hkM:k.val+2=M
    ·rw[dif_pos hkM,dif_pos (by dsimp[k] at hkM;omega)]
     simp[qt]
    ·rw[dif_neg hkM,dif_neg (by dsimp[k] at hkM;omega),dif_pos (by omega)]
     exact congrArg (qi.i e) (Fin.ext (by dsimp[k] at hkM ⊢;omega))
   rw[hL,hR,or_comm]
  ·
   have hL:zF N M e k=ql N hM e true (i - 1):=by
    unfold zF ql
    by_cases hk0:k.val=0
    ·rw[dif_pos hk0,dif_pos (by dsimp[k] at hk0;omega)]
     simp[qt]
    ·rw[dif_neg hk0,dif_neg (by dsimp[k] at hk0;omega),dif_pos (by omega)]
     exact congrArg (qi.i e) (Fin.ext (by dsimp[k] at hk0 ⊢))
   have hR:zA N M e k=ql N hM e true (i+1):=by
    unfold zA ql
    by_cases hkM:k.val+2=M
    ·rw[dif_pos hkM,dif_neg (by omega),dif_neg (by dsimp[k] at hkM;omega)]
     simp[qW]
    ·rw[dif_neg hkM,dif_neg (by omega),dif_pos (by dsimp[k] at hkM;omega)]
     exact congrArg (qi.i e) (Fin.ext (by dsimp[k] at hkM ⊢;omega))
   rw[hL,hR]
 unfold qA;rw[wH N hM e k,←mul_assoc];change zd N M (qi.i e k) w/(2*(M:ℝ)*N.qa e.u e.v)=_;rw[wG N hM e k w]
 have vG:(0:ℝ)<(M:ℝ):=by positivity
 have q242:0<N.qa e.u e.v:=e.pos
 by_cases h:w=ql N hM e dir (i - 1)∨w=ql N hM e dir (i+1)
 ·rw[if_pos (hnb.mpr h),if_pos h];field_simp[vG.ne',q242.ne']
 ·rw[if_neg (mt hnb.mp h),if_neg h,zero_div]
lemma wr (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (dir:Bool):(qQ N M hM).qA (ql N hM e dir 0) (ql N hM e dir 1) =
   N.qa e.u e.v/N.qg (qt e dir):=by
 rw[yo,zq N hM e dir le_rfl (by omega)]
 unfold qA;rw[yY N hM (qt e dir)]
 have vT:(qQ N M hM).qa (qi.o (qt e dir))
   (qi.i e ⟨if dir then 0 else M - 2,by cases dir <;> dsimp <;> omega⟩) =
   (M:ℝ)*N.qa e.u e.v:=by
  cases dir
  ·change zd N M (qi.o e.v) (qi.i e ⟨M - 2,by omega⟩)=_
   simp[zd,show M - 2+2=M by omega]
  ·change zd N M (qi.o e.u) (qi.i e ⟨0,by omega⟩)=_
   simp[zd]
 have vG:(0:ℝ)<(M:ℝ):=by positivity
 have up:0<N.qg (qt e dir):=N.qI _
 have hfin:(⟨if dir then 1 - 1 else M - 1 - 1,by cases dir <;> dsimp <;> omega⟩:Fin (M - 1)) =
   ⟨if dir then 0 else M - 2,by cases dir <;> dsimp <;> omega⟩:=by
  apply Fin.ext;cases dir
  ·dsimp;omega
  ·rfl
 rw[hfin,vT];field_simp[vG.ne',up.ne']
lemma ko (N:EN V) {M:ℕ} (hM:2≤M) (v₀:V) (e:qp N) (dir:Bool) {d:ℕ} (pX:1≤ d) (hdM:d<M) :
   let NM:=qQ N M hM;let w:{u:qi N M // u≠qi.o v₀}:=⟨ql N hM e dir d,qY N hM e dir pX hdM v₀⟩;let p:ℝ:=N.qa e.u e.v/N.qg (qt e dir)/(d:ℝ);let q:ℝ:=1 - p/2
   let h:qi N M→ℝ:=fun u =>
     match u with
     | qi.o _=>1
     | qi.i e' k=>if e'=e then
         let j:=if dir then k.val+1 else M - 1 - k.val
         if j< d then 1 - (j:ℝ)/(2*(d:ℝ)) else 1
       else 1
   let φ:qi N M→ℝ:=fun u=>(if u=w.1 then (1/2:ℝ) else 1)*h u
   (∀ u:qi N M,0≤φ u∧φ u≤1) ∧
   (∀ u:qi N M,∑ v:qi N M,NM.qA u v*φ v≤(if u=qi.o (qt e dir) then q else 1)*h u) ∧
   (∀(D:ℕ) (x:{u:qi N M // u≠qi.o v₀}),(∑' xs:List {u:qi N M // u≠qi.o v₀},NM.zc (qi.o v₀) x xs*(1/2:E0)^((x :: xs).count w)*(ofReal q)^(D - if vA:qt e dir≠v₀ then
           (x :: xs).count ⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩ else 0)) ≤
       (ofReal q)^D*ofReal (φ x.1)):=by
 intro NM w p q h φ
 have uj:(0:ℝ)<(d:ℝ):=by positivity
 have pr:N.qa e.u e.v≤N.qg (qt e dir):=by
   rw[←yv e dir];exact single_le_sum (fun y _=>N.qb _ y) (mem_univ (qW e dir))
 have q698:0< p:=div_pos (div_pos e.pos (N.qI _)) uj
 have q697:p≤1:=by
   dsimp[p];have h1:N.qa e.u e.v/N.qg (qt e dir)≤1:=(div_le_one (N.qI _)).mpr pr
   have h2:(1:ℝ)≤(d:ℝ):=by exact_mod_cast pX
   exact (div_le_one uj).mpr (le_trans h1 h2)
 have q23:0≤ q:=by dsimp[q];linarith
 have q482:q≤1:=by dsimp[q];linarith
 have q256:∀ j,j≤ d→ h (ql N hM e dir j)=if j< d∧1≤ j then 1 - (j:ℝ)/(2*(d:ℝ)) else 1:=by
   intro j hjd
   by_cases hj0:j=0
   · subst hj0;rw[yo];simp[h]
   · rw[zq N hM e dir (by omega) (by omega)]
     dsimp only[h];rw[if_pos rfl]
     have pT:(if dir then (if dir then j - 1 else M - 1 - j)+1
         else M - 1 - (if dir then j - 1 else M - 1 - j))=j:=by
       cases dir <;> dsimp <;> omega
     rw[pT]
     by_cases pK:j< d
     · simp[pK,show 1≤ j by omega]
     · simp[pK]
 have hφ_step:∀ j,j≤ d→φ (ql N hM e dir j)=1 - (j:ℝ)/(2*(d:ℝ)):=by
   intro j hjd;dsimp only[φ];rw[q256 j hjd]
   by_cases pT:j=d
   · subst pT
     rw[if_pos rfl,if_neg (by omega),mul_one];field_simp[uj.ne'];ring
   · have vA:ql N hM e dir j≠w.1:=fun heq=>pT (kh N hM e dir (by omega) (by omega) heq)
     rw[if_neg vA,one_mul]
     by_cases hj0:j=0
     · subst hj0;simp
     · rw[if_pos ⟨by omega,by omega⟩]
 have hφ_bd:∀ u:qi N M,0≤φ u∧φ u≤1:=by
   intro u
   have q411:0≤ h u∧h u≤1:=by
     cases u with
     | o _=>simp[h]
     | i e' k =>
       dsimp only[h]
       by_cases he':e'=e
       · rw[if_pos he'];set j:ℕ:=if dir then k.val+1 else M - 1 - k.val
         by_cases uz:j< d
         · rw[if_pos uz]
           have hj_le:(j:ℝ)≤(d:ℝ):=by exact_mod_cast le_of_lt uz
           constructor
           · rw[sub_nonneg,div_le_one (by positivity)];linarith
           · linarith [div_nonneg (cast_nonneg j) (by positivity:(0:ℝ)≤2*(d:ℝ))]
         · rw[if_neg uz];exact⟨zero_le_one,le_rfl⟩
       · rw[if_neg he'];exact⟨zero_le_one,le_rfl⟩
   dsimp only[φ];split_ifs <;> constructor <;> linarith [q411.1,q411.2]
 have q28:∀ u:qi N M,∑ v:qi N M,NM.qA u v*φ v ≤
     (if u=qi.o (qt e dir) then q else 1)*h u:=by
   intro u
   by_cases q316:u=qi.o (qt e dir)
   · subst q316;rw[if_pos rfl];have hh1:h (qi.o (qt e dir))=1:=rfl;rw[hh1,mul_one];set v1:=ql N hM e dir 1
     have htr:NM.qA (qi.o (qt e dir)) v1=N.qa e.u e.v/N.qg (qt e dir):=by
       rw[←yo N hM e dir];exact wr N hM e dir
     have hφ1:φ v1=1 - 1/(2*(d:ℝ)):=by simpa using hφ_step 1 pX
     calc ∑ v:qi N M,NM.qA (qi.o (qt e dir)) v*φ v
         ≤ ∑ v:qi N M,NM.qA (qi.o (qt e dir)) v *
             (if v=v1 then 1 - 1/(2*(d:ℝ)) else 1):=by
           refine sum_le_sum fun v _=>mul_le_mul_of_nonneg_left ?_ (NM.qK _ _)
           by_cases hv:v=v1
           · subst hv;rw[if_pos rfl,hφ1]
           · rw[if_neg hv];exact (hφ_bd v).2
       _=(∑ v:qi N M,NM.qA (qi.o (qt e dir)) v) -
             NM.qA (qi.o (qt e dir)) v1*(1/(2*(d:ℝ))):=by
           have vH:∀ v:qi N M,NM.qA (qi.o (qt e dir)) v*(if v=v1 then 1 - 1/(2*(d:ℝ)) else 1)=NM.qA (qi.o (qt e dir)) v -
                 if v=v1 then NM.qA (qi.o (qt e dir)) v*(1/(2*(d:ℝ))) else 0:=fun v=>by
             split_ifs <;> ring
           simp_rw[vH,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
       _=q:=by rw[NM.zo,htr];dsimp[q,p];ring
   · rw[if_neg q316,one_mul]
     cases u with
     | o v =>
       have hh1:h (qi.o v)=1:=rfl;rw[hh1,←NM.zo (qi.o v)];exact sum_le_sum fun z _=>mul_le_of_le_one_right (NM.qK _ _) (hφ_bd z).2
     | i e' k =>
       by_cases he':e'=e
       · subst e';set j:ℕ:=if dir then k.val+1 else M - 1 - k.val
         have hj1:1≤ j:=by cases dir <;> dsimp[j] <;> omega
         have hjM:j<M:=by cases dir <;> dsimp[j] <;> omega
         have heq_u:qi.i e k=ql N hM e dir j:=by
           rw[zq N hM e dir hj1 hjM];congr 1;apply Fin.ext
           cases dir
           · dsimp[j];omega
           · simp[j]
         by_cases pK:j< d
         · rw[heq_u,q256 j (le_of_lt pK),if_pos ⟨pK,hj1⟩];dsimp only[NM];simp_rw[zL N hM e dir hj1 hjM]
           have q472:ql N hM e dir (j - 1)≠ql N hM e dir (j+1):=fun heq=>by
             have:=kh N hM e dir (by omega) (by omega) heq;omega
           rw[Finset.sum_eq_add (ql N hM e dir (j - 1)) (ql N hM e dir (j+1)) q472]
           · simp only[true_or,or_true,ite_true,hφ_step (j - 1) (by omega),hφ_step (j+1) (by omega)]
             rw[cast_sub hj1,cast_one,cast_add,cast_one];ring_nf;exact le_rfl
           · intro z _ ⟨h1,h2⟩;simp[h1,h2]
           · intro h';exact absurd (mem_univ _) h'
           · intro h';exact absurd (mem_univ _) h'
         · have hh1:h (qi.i e k)=1:=by dsimp[h];rw[if_pos rfl,if_neg pK]
           rw[hh1,←NM.zo (qi.i e k)];exact sum_le_sum fun z _=>mul_le_of_le_one_right (NM.qK _ _) (hφ_bd z).2
       · have hh1:h (qi.i e' k)=1:=by dsimp[h];rw[if_neg he']
         rw[hh1,←NM.zo (qi.i e' k)];exact sum_le_sum fun z _=>mul_le_of_le_one_right (NM.qK _ _) (hφ_bd z).2
 refine⟨hφ_bd,q28,?_⟩
 have hfin:∀(m D:ℕ) (x:{u:qi N M // u≠qi.o v₀}),(∑ k∈range m,∑ f:Fin k→{u:qi N M // u≠qi.o v₀},NM.zc (qi.o v₀) x (ofFn f)*(1/2:E0)^((x :: ofFn f).count w)*(ofReal q)^(D - if vA:qt e dir≠v₀ then
           (x :: ofFn f).count ⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩ else 0)) ≤
       (ofReal q)^D*ofReal (φ x.1):=by
   intro m;induction m with
   | zero=>intro _ _;simp
   | succ m ih =>
     intro D x;rw[Finset.sum_range_succ'];set D':ℕ:=D - if x.1=qi.o (qt e dir) then 1 else 0;set Wx:E0:=if x=w then (1/2:E0) else 1
     have q442:Wx=ofReal (if x.1=w.1 then (1/2:ℝ) else 1):=by
       dsimp[Wx]
       by_cases hxw:x=w
       · subst hxw;rw[if_pos rfl,if_pos rfl,ofReal_div_of_pos (by norm_num)];simp
       · rw[if_neg hxw,if_neg (fun h=>hxw (ext h)),ofReal_one]
     have q238:∀ xs:List {u:qi N M // u≠qi.o v₀},D - (if vA:qt e dir≠v₀ then
           (x :: xs).count ⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩ else 0) =
         D' - (if vA:qt e dir≠v₀ then
           xs.count ⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩ else 0):=by
       intro xs
       by_cases vA:qt e dir≠v₀
       · rw[dif_pos vA,dif_pos vA]
         by_cases hxa:x.1=qi.o (qt e dir)
         · have vK:x=⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩:=ext hxa;rw[vK,List.count_cons_self];dsimp[D'];rw[if_pos hxa];omega
         · have vK:x≠⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩:=fun h=>hxa (congrArg Subtype.val h);rw[List.count_cons_of_ne vK];dsimp[D'];rw[if_neg hxa];omega
       · have hxa:x.1≠qi.o (qt e dir):=by
           intro heq;apply x.2;rw[heq,not_ne_iff.mp vA]
         simp[dif_neg vA,D',hxa]
     have q239:∀ xs:List {u:qi N M // u≠qi.o v₀},
         (1/2:E0)^((x :: xs).count w)=Wx*(1/2:E0)^(xs.count w):=by
       intro xs;dsimp[Wx]
       by_cases hxw:x=w
       · subst hxw;rw[if_pos rfl,List.count_cons_self,pow_succ']
       · rw[if_neg hxw,List.count_cons_of_ne hxw,one_mul]
     have hk0:(∑ f:Fin 0→{u:qi N M // u≠qi.o v₀},NM.zc (qi.o v₀) x (ofFn f)*(1/2:E0)^((x :: ofFn f).count w)*(ofReal q)^(D - if vA:qt e dir≠v₀ then
             (x :: ofFn f).count ⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩ else 0)) =
         Wx*(ofReal q)^D'*(NM.qx x.1 (qi.o v₀)*ofReal (φ (qi.o v₀))):=by
       rw[sum_eq_single elim0 (fun f _ hf=>absurd (Subsingleton.elim f elim0) hf)
         (fun h'=>absurd (mem_univ _) h')]
       have hφ0:φ (qi.o v₀)=1:=by
         dsimp[φ,h];rw[if_neg w.2.symm,one_mul]
       rw[List.ofFn_zero,q239,q238,hφ0,ofReal_one,mul_one];simp[zc];ring
     have q368:(∑ k∈range m,∑ f:Fin (k+1)→{u:qi N M // u≠qi.o v₀},NM.zc (qi.o v₀) x (ofFn f)*(1/2:E0)^((x :: ofFn f).count w)*(ofReal q)^(D - if vA:qt e dir≠v₀ then
             (x :: ofFn f).count ⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩ else 0)) ≤
         Wx*(ofReal q)^D'*∑ y:{u:qi N M // u≠qi.o v₀},
           NM.qx x.1 y.1*ofReal (φ y.1):=by
       have vE:∀ k:ℕ,(∑ f:Fin (k+1)→{u:qi N M // u≠qi.o v₀},NM.zc (qi.o v₀) x (ofFn f)*(1/2:E0)^((x :: ofFn f).count w)*(ofReal q)^(D - if vA:qt e dir≠v₀ then
               (x :: ofFn f).count ⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩ else 0)) =
           ∑ y:{u:qi N M // u≠qi.o v₀},Wx*NM.qx x.1 y.1*∑ g:Fin k→{u:qi N M // u≠qi.o v₀},NM.zc (qi.o v₀) y (ofFn g)*(1/2:E0)^((y :: ofFn g).count w)*(ofReal q)^(D' - if vA:qt e dir≠v₀ then
                     (y :: ofFn g).count ⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩ else 0):=by
         intro k
         let eF:(Fin (k+1)→{u:qi N M // u≠qi.o v₀}) ≃
             {u:qi N M // u≠qi.o v₀} × (Fin k→{u:qi N M // u≠qi.o v₀}):=
           { toFun:=fun f=>(f 0,fun i=>f i.succ)
             invFun:=fun r=>cons r.1 r.2
             left_inv:=fun f=>by funext i;refine Fin.cases (by simp) (fun _=>by simp) i
             right_inv:=fun⟨_,_⟩=>by simp }
         rw[←sum_comp eF.symm,sum_prod_type];refine sum_congr rfl fun y _=>?_;rw[mul_sum];refine sum_congr rfl fun g _=>?_
         have hof:ofFn (eF.symm (y,g))=y :: ofFn g:=by simp[eF,ofFn_succ]
         rw[hof,q239,q238,zc];ring
       simp_rw[vE];rw[sum_comm]
       calc ∑ y:{u:qi N M // u≠qi.o v₀},∑ k∈range m,
             Wx*NM.qx x.1 y.1*∑ g:Fin k→{u:qi N M // u≠qi.o v₀},NM.zc (qi.o v₀) y (ofFn g)*(1/2:E0)^((y :: ofFn g).count w)*(ofReal q)^(D' - if vA:qt e dir≠v₀ then
                     (y :: ofFn g).count ⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩ else 0)
           = ∑ y:{u:qi N M // u≠qi.o v₀},Wx*NM.qx x.1 y.1*∑ k∈range m,∑ g:Fin k→{u:qi N M // u≠qi.o v₀},NM.zc (qi.o v₀) y (ofFn g)*(1/2:E0)^((y :: ofFn g).count w)*(ofReal q)^(D' - if vA:qt e dir≠v₀ then
                       (y :: ofFn g).count ⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩ else 0):=by
             refine sum_congr rfl fun y _=>(mul_sum _ _ _).symm
         _≤∑ y:{u:qi N M // u≠qi.o v₀},
               Wx*NM.qx x.1 y.1*((ofReal q)^D'*ofReal (φ y.1)):=
             sum_le_sum fun y _=>mul_le_mul_of_nonneg_left (ih D' y) bot_le
         _=Wx*(ofReal q)^D'*∑ y:{u:qi N M // u≠qi.o v₀},
               NM.qx x.1 y.1*ofReal (φ y.1):=by
             rw[mul_sum];refine sum_congr rfl fun y _=>by ring
     have q81:NM.qx x.1 (qi.o v₀)*ofReal (φ (qi.o v₀))+∑ y:{u:qi N M // u≠qi.o v₀},NM.qx x.1 y.1*ofReal (φ y.1) ≤
           ofReal ((if x.1=qi.o (qt e dir) then q else 1)*h x.1):=by
       have q308:(∑ v:qi N M,NM.qA x.1 v*φ v)=NM.qA x.1 (qi.o v₀)*φ (qi.o v₀) +
           ∑ y:{u:qi N M // u≠qi.o v₀},NM.qA x.1 y.1*φ y.1:=by
         have:=zM (qi.o v₀) (fun v=>NM.qA x.1 v*φ v);linarith
       have q154:NM.qA x.1 (qi.o v₀)*φ (qi.o v₀)+∑ y:{u:qi N M // u≠qi.o v₀},NM.qA x.1 y.1*φ y.1 ≤
           (if x.1=qi.o (qt e dir) then q else 1)*h x.1:=q308 ▸ q28 x.1
       calc NM.qx x.1 (qi.o v₀)*ofReal (φ (qi.o v₀)) +
             ∑ y:{u:qi N M // u≠qi.o v₀},NM.qx x.1 y.1*ofReal (φ y.1)
           = ofReal (NM.qA x.1 (qi.o v₀)*φ (qi.o v₀) +
               ∑ y:{u:qi N M // u≠qi.o v₀},NM.qA x.1 y.1*φ y.1):=by
               rw[ofReal_add (mul_nonneg (NM.qK _ _) (hφ_bd _).1)
                 (sum_nonneg fun y _=>mul_nonneg (NM.qK _ _) (hφ_bd y.1).1),
                 ofReal_sum_of_nonneg fun y _=>mul_nonneg (NM.qK _ _) (hφ_bd y.1).1,
                 ofReal_mul (NM.qK _ _)]
               simp_rw[ofReal_mul (NM.qK x.1 _)];rfl
         _≤ ofReal ((if x.1=qi.o (qt e dir) then q else 1)*h x.1):=
               ofReal_le_ofReal q154
     have q383:(ofReal q)^D' *
           ofReal (if x.1=qi.o (qt e dir) then q else 1)≤(ofReal q)^D:=by
       by_cases hxa:x.1=qi.o (qt e dir)
       · rw[if_pos hxa];dsimp[D'];rw[if_pos hxa]
         cases D with
         | zero=>simp[ofReal_le_one.mpr q482]
         | succ D=>simp[pow_succ]
       · rw[if_neg hxa,ofReal_one,mul_one];dsimp[D'];rw[if_neg hxa,Nat.sub_zero]
     calc _≤Wx*(ofReal q)^D'*∑ y:{u:qi N M // u≠qi.o v₀},
             NM.qx x.1 y.1*ofReal (φ y.1) +
           Wx*(ofReal q)^D'*(NM.qx x.1 (qi.o v₀)*ofReal (φ (qi.o v₀))):=
           add_le_add q368 (le_of_eq hk0)
       _=Wx*(ofReal q)^D' *
             (NM.qx x.1 (qi.o v₀)*ofReal (φ (qi.o v₀)) +
               ∑ y:{u:qi N M // u≠qi.o v₀},NM.qx x.1 y.1*ofReal (φ y.1)):=by ring
       _≤Wx*(ofReal q)^D' *
             ofReal ((if x.1=qi.o (qt e dir) then q else 1)*h x.1):=
           mul_le_mul_of_nonneg_left q81 bot_le
       _=((ofReal q)^D'*ofReal (if x.1=qi.o (qt e dir) then q else 1)) *
             (Wx*ofReal (h x.1)):=by
           rw[ofReal_mul (by split_ifs <;> linarith)];ring
       _≤(ofReal q)^D*(Wx*ofReal (h x.1)):=
           mul_le_mul_of_nonneg_right q383 bot_le
       _=(ofReal q)^D*ofReal (φ x.1):=by
           rw[q442,←ofReal_mul (by split_ifs <;> norm_num)]
 intro D x;rw[←(zf _).symm.tsum_eq,tsum_sigma',tsum_eq_iSup_nat];refine iSup_le fun m=>?_
 have vH:∀ k:ℕ,(∑' f:Fin k→{u:qi N M // u≠qi.o v₀},NM.zc (qi.o v₀) x ((zf _).symm ⟨k,f⟩)*(1/2:E0)^((x :: (zf _).symm ⟨k,f⟩).count w)*(ofReal q)^(D - if vA:qt e dir≠v₀ then
           (x :: (zf _).symm ⟨k,f⟩).count ⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩ else 0)) =
     ∑ f:Fin k→{u:qi N M // u≠qi.o v₀},NM.zc (qi.o v₀) x (ofFn f)*(1/2:E0)^((x :: ofFn f).count w)*(ofReal q)^(D - if vA:qt e dir≠v₀ then
           (x :: ofFn f).count ⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩ else 0):=
   fun k=>tsum_fintype _
 simp_rw[vH];exact hfin m D x
lemma jC (N:EN V) {M:ℕ} (hM:2≤M) (v₀:V) {t:ℝ} (ht:0≤ t) (e:qp N) (dir:Bool) (vA:qt e dir≠v₀) {d:ℕ} (pX:1≤ d) (hdM:d<M) (D K:ℕ) :
   let NM:=qQ N M hM;let a':{u:qi N M // u≠qi.o v₀}:=⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩;let w:{u:qi N M // u≠qi.o v₀}:=⟨ql N hM e dir d,qY N hM e dir pX hdM v₀⟩;let q:ℝ:=1 - N.qa e.u e.v/N.qg (qt e dir)/(d:ℝ)/2
   (∑' es:List (List {u:qi N M // u≠qi.o v₀}),if D≤ qj es a'∧qj es w<K then NM.qk (qi.o v₀) t es else 0) ≤
     ofReal ((2:ℝ)^K*q^D):=by
 intro NM a' w q;obtain⟨hφ_bd,vD,ui⟩:=ko N hM v₀ e dir pX hdM
 have uj:(0:ℝ)<(d:ℝ):=by positivity
 have pr:N.qa e.u e.v≤N.qg (qt e dir):=by
   rw[←yv e dir];exact single_le_sum (fun y _=>N.qb _ y) (mem_univ (qW e dir))
 have q23:0≤ q:=by
   dsimp[q];have h1:N.qa e.u e.v/N.qg (qt e dir)≤1:=(div_le_one (N.qI _)).mpr pr
   have h2:(1:ℝ)≤(d:ℝ):=by exact_mod_cast pX
   have h3:N.qa e.u e.v/N.qg (qt e dir)/(d:ℝ)≤1:=(div_le_one uj).mpr (le_trans h1 h2);linarith
 have q555:∀ D':ℕ,(∑' exc:List {u:qi N M // u≠qi.o v₀},NM.qq (qi.o v₀) exc*(1/2:E0)^(exc.count w) *
         (ofReal q)^(D' - exc.count a'))≤(ofReal q)^D':=by
   intro D';rw[←(zU _).symm.tsum_eq,yt];simp only[zU,coe_fn_symm_mk,qq,zero_mul,zero_add];rw[tsum_prod',tsum_fintype]
   have h1:∀ x:{u:qi N M // u≠qi.o v₀},(∑' xs:List {u:qi N M // u≠qi.o v₀},NM.qx (qi.o v₀) x.1*NM.zc (qi.o v₀) x xs*(1/2:E0)^((x :: xs).count w)*(ofReal q)^(D' - (x :: xs).count a'))≤NM.qx (qi.o v₀) x.1*((ofReal q)^D'*ofReal ((if x.1=w.1 then (1/2:ℝ) else 1) *
         match x.1 with
         | qi.o _=>1
         | qi.i e' k =>
           if e'=e then let j:=if dir then k.val+1 else M - 1 - k.val
             if j< d then 1 - (j:ℝ)/(2*(d:ℝ)) else 1 else 1)):=fun x=>by
     have vH:∀ xs,NM.qx (qi.o v₀) x.1*NM.zc (qi.o v₀) x xs*(1/2:E0)^((x :: xs).count w)*(ofReal q)^(D' - (x :: xs).count a')=NM.qx (qi.o v₀) x.1*(NM.zc (qi.o v₀) x xs *
           (1/2:E0)^((x :: xs).count w)*(ofReal q)^(D' - (x :: xs).count a')):=fun _=>by ring
     simp_rw[vH,ENNReal.tsum_mul_left]
     exact mul_le_mul_of_nonneg_left (by simpa[dif_pos vA] using ui D' x) bot_le
   calc _≤∑ x:{u:qi N M // u≠qi.o v₀},
           NM.qx (qi.o v₀) x.1*((ofReal q)^D'*1):=by
         refine sum_le_sum fun x _=>le_trans (h1 x) ?_;gcongr;exact ofReal_le_one.mpr (hφ_bd x.1).2
     _=(ofReal q)^D'*∑ x:{u:qi N M // u≠qi.o v₀},NM.qx (qi.o v₀) x.1:=by
         rw[mul_sum];refine sum_congr rfl fun _ _=>by ring
     _≤(ofReal q)^D'*1:=by
         gcongr
         have q13:NM.qA (qi.o v₀) (qi.o v₀)=0:=by simp[qA,NM.qd]
         rw[show (∑ x:{u:qi N M // u≠qi.o v₀},NM.qx (qi.o v₀) x.1)=ofReal (∑ x:{u:qi N M // u≠qi.o v₀},NM.qA (qi.o v₀) x.1) from
             (ofReal_sum_of_nonneg fun x _=>NM.qK _ _).symm,
           zM (qi.o v₀) (fun v=>NM.qA (qi.o v₀) v),
           NM.zo,q13,sub_zero,ofReal_one]
     _=(ofReal q)^D':=mul_one _
 have q471:∀(n D':ℕ),(∑' f:Fin n→List {u:qi N M // u≠qi.o v₀},((ofFn f).map (NM.qq (qi.o v₀))).prod*(1/2:E0)^(qj (ofFn f) w) *
         (ofReal q)^(D' - qj (ofFn f) a'))≤(ofReal q)^D':=by
   intro n;induction n with
   | zero =>
     intro D'
     rw[tsum_fintype,sum_eq_single elim0 (fun f _ hf=>absurd (Subsingleton.elim f elim0) hf)
       (fun h'=>absurd (mem_univ _) h')]
     simp[qj]
   | succ n ih =>
     intro D'
     let eF:(Fin (n+1)→List {u:qi N M // u≠qi.o v₀}) ≃
         List {u:qi N M // u≠qi.o v₀} ×
         (Fin n→List {u:qi N M // u≠qi.o v₀}):=
       { toFun:=fun f=>(f 0,fun i=>f i.succ)
         invFun:=fun r=>cons r.1 r.2
         left_inv:=fun f=>by funext i;refine Fin.cases (by simp) (fun _=>by simp) i
         right_inv:=fun⟨_,_⟩=>by simp }
     rw[←eF.symm.tsum_eq,tsum_prod']
     calc _≤∑' exc:List {u:qi N M // u≠qi.o v₀},
             NM.qq (qi.o v₀) exc*(1/2:E0)^(exc.count w) *
               (ofReal q)^(D' - exc.count a'):=by
           refine tsum_le_tsum fun exc=>?_
           have vH:∀ g:Fin n→List {u:qi N M // u≠qi.o v₀},((ofFn (eF.symm (exc,g))).map (NM.qq (qi.o v₀))).prod*(1/2:E0)^(qj (ofFn (eF.symm (exc,g))) w)*(ofReal q)^(D' - qj (ofFn (eF.symm (exc,g))) a')=(NM.qq (qi.o v₀) exc*(1/2:E0)^(exc.count w))*(((ofFn g).map (NM.qq (qi.o v₀))).prod*(1/2:E0)^(qj (ofFn g) w) *
                   (ofReal q)^((D' - exc.count a') - qj (ofFn g) a')):=fun g=>by
             simp only[eF,coe_fn_symm_mk,ofFn_succ,map_cons,prod_cons,qj,sum_cons,pow_add,Nat.sub_add_eq,Fin.cons_zero,Fin.cons_succ];ring
           simp_rw[vH,ENNReal.tsum_mul_left];exact mul_le_mul_of_nonneg_left (ih (D' - exc.count a')) bot_le
       _≤(ofReal q)^D':=q555 D'
 have pW:(∑' es:List (List {u:qi N M // u≠qi.o v₀}),NM.qk (qi.o v₀) t es*(1/2:E0)^(qj es w) *
       (ofReal q)^(D - qj es a'))≤(ofReal q)^D:=by
   rw[←(zf _).symm.tsum_eq,tsum_sigma']
   have h1:∀ n:ℕ,(∑' f:Fin n→List {u:qi N M // u≠qi.o v₀},NM.qk (qi.o v₀) t (ofFn f)*(1/2:E0)^(qj (ofFn f) w)*(ofReal q)^(D - qj (ofFn f) a')) ≤
       qR (NM.qg (qi.o v₀)*t) n*(ofReal q)^D:=fun n=>by
     have vH:∀ f:Fin n→List {u:qi N M // u≠qi.o v₀},NM.qk (qi.o v₀) t (ofFn f)*(1/2:E0)^(qj (ofFn f) w)*(ofReal q)^(D - qj (ofFn f) a')=qR (NM.qg (qi.o v₀)*t) n*(((ofFn f).map (NM.qq (qi.o v₀))).prod*(1/2:E0)^(qj (ofFn f) w) *
             (ofReal q)^(D - qj (ofFn f) a')):=fun f=>by
       unfold qk;rw[length_ofFn];ring
     simp_rw[vH,ENNReal.tsum_mul_left];exact mul_le_mul_of_nonneg_left (q471 n D) bot_le
   calc _≤∑' n:ℕ,qR (NM.qg (qi.o v₀)*t) n*(ofReal q)^D:=
         tsum_le_tsum h1
     _=(ofReal q)^D:=by
         rw[ENNReal.tsum_mul_right,yX (mul_nonneg (NM.qI _).le ht),one_mul]
 have uQ:(2:E0)^K*(1/2:E0)^K=1:=by
   rw[←mul_pow,one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow]
 have vX:∀ es:List (List {u:qi N M // u≠qi.o v₀}),(if D≤ qj es a'∧qj es w<K then NM.qk (qi.o v₀) t es else 0)≤(2:E0)^K*(NM.qk (qi.o v₀) t es*(1/2:E0)^(qj es w) *
       (ofReal q)^(D - qj es a')):=by
   intro es;split_ifs with vT
   · rcases vT with ⟨hD,hK⟩
     rw[Nat.sub_eq_zero_of_le hD,pow_zero,mul_one]
     have pl:(1/2:E0)^K≤(1/2:E0)^(qj es w):=by
       have pz:(1/2:E0)=ofReal (1/2:ℝ):=by
         rw[ofReal_div_of_pos (by norm_num)];simp
       rw[pz,←ofReal_pow (by norm_num),←ofReal_pow (by norm_num)]
       exact ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt hK))
     calc NM.qk (qi.o v₀) t es
         = NM.qk (qi.o v₀) t es*((2:E0)^K*(1/2:E0)^K):=by rw[uQ,mul_one]
       _=(2:E0)^K*(NM.qk (qi.o v₀) t es*(1/2:E0)^K):=by ring
       _≤_:=by gcongr
   · exact bot_le
 calc _≤∑' es,(2:E0)^K*(NM.qk (qi.o v₀) t es *
         (1/2:E0)^(qj es w)*(ofReal q)^(D - qj es a')):=
       tsum_le_tsum vX
   _=(2:E0)^K*_:=ENNReal.tsum_mul_left
   _≤(2:E0)^K*(ofReal q)^D:=mul_le_mul_of_nonneg_left pW bot_le
   _=ofReal ((2:ℝ)^K*q^D):=by
       rw[ofReal_mul (by positivity),ofReal_pow (by norm_num),ofReal_pow q23,ofReal_ofNat]
lemma kW (N:EN V) {M:ℕ} (hM:2≤M) (v₀:V) {t:ℝ} (ht:0≤ t) (e:qp N) (dir:Bool) (heq:qt e dir=v₀) {d:ℕ} (pX:1≤ d) (hdM:d<M) (K:ℕ) :
   let NM:=qQ N M hM;let w:{u:qi N M // u≠qi.o v₀}:=⟨ql N hM e dir d,qY N hM e dir pX hdM v₀⟩
   (∑' es:List (List {u:qi N M // u≠qi.o v₀}),if qj es w<K then NM.qk (qi.o v₀) t es else 0) ≤
     ofReal ((2:ℝ)^K*exp (-((M:ℝ)*t*N.qa e.u e.v/(2*(d:ℝ))))):=by
 intro NM w;obtain⟨hφ_bd,vD,ui⟩:=ko N hM v₀ e dir pX hdM;set q:ℝ:=1 - N.qa e.u e.v/N.qg (qt e dir)/(d:ℝ)/2
 have uj:(0:ℝ)<(d:ℝ):=by positivity
 have pr:N.qa e.u e.v≤N.qg (qt e dir):=by
   rw[←yv e dir];exact single_le_sum (fun y _=>N.qb _ y) (mem_univ (qW e dir))
 have q23:0≤ q:=by
   dsimp[q];have h1:N.qa e.u e.v/N.qg (qt e dir)≤1:=(div_le_one (N.qI _)).mpr pr
   have h2:(1:ℝ)≤(d:ℝ):=by exact_mod_cast pX
   have h3:N.qa e.u e.v/N.qg (qt e dir)/(d:ℝ)≤1:=(div_le_one uj).mpr (le_trans h1 h2);linarith
 set S_e:E0:=∑' exc:List {u:qi N M // u≠qi.o v₀},NM.qq (qi.o v₀) exc*(1/2:E0)^(exc.count w)
 have q531:S_e≤ ofReal q:=by
   dsimp[S_e];rw[←(zU _).symm.tsum_eq,yt];simp only[zU,coe_fn_symm_mk,qq,zero_mul,zero_add];rw[tsum_prod',tsum_fintype]
   have h1:∀ x:{u:qi N M // u≠qi.o v₀},(∑' xs:List {u:qi N M // u≠qi.o v₀},NM.qx (qi.o v₀) x.1*NM.zc (qi.o v₀) x xs*(1/2:E0)^((x :: xs).count w))≤NM.qx (qi.o v₀) x.1*ofReal ((if x.1=w.1 then (1/2:ℝ) else 1) *
         match x.1 with
         | qi.o _=>1
         | qi.i e' k =>
           if e'=e then let j:=if dir then k.val+1 else M - 1 - k.val
             if j< d then 1 - (j:ℝ)/(2*(d:ℝ)) else 1 else 1):=fun x=>by
     have vH:∀ xs,NM.qx (qi.o v₀) x.1*NM.zc (qi.o v₀) x xs*(1/2:E0)^((x :: xs).count w)=NM.qx (qi.o v₀) x.1*(NM.zc (qi.o v₀) x xs *
           (1/2:E0)^((x :: xs).count w)):=fun _=>by ring
     simp_rw[vH,ENNReal.tsum_mul_left]
     exact mul_le_mul_of_nonneg_left (by simpa using ui 0 x) bot_le
   calc _≤∑ x:{u:qi N M // u≠qi.o v₀},
           ofReal (NM.qA (qi.o v₀) x.1*((if x.1=w.1 then (1/2:ℝ) else 1) *
               match x.1 with
               | qi.o _=>1
               | qi.i e' k =>
                 if e'=e then let j:=if dir then k.val+1 else M - 1 - k.val
                   if j< d then 1 - (j:ℝ)/(2*(d:ℝ)) else 1 else 1)):=by
         refine sum_le_sum fun x _=>le_trans (h1 x) ?_;rw[qx,ofReal_mul (NM.qK _ _)]
     _≤ ofReal q:=by
         rw[←ofReal_sum_of_nonneg fun x _=>mul_nonneg (NM.qK _ _) (hφ_bd x.1).1];refine ofReal_le_ofReal ?_;have ua:=vD (qi.o v₀)
         have hsn:=zM (qi.o v₀) (fun v=>NM.qA (qi.o v₀) v*((if v=w.1 then (1/2:ℝ) else 1)*match v with
             | qi.o _=>1
             | qi.i e' k=>if e'=e then let j:=if dir then k.val+1 else M - 1 - k.val
                 if j< d then 1 - (j:ℝ)/(2*(d:ℝ)) else 1 else 1))
         have q13:NM.qA (qi.o v₀) (qi.o v₀)=0:=by simp[qA,NM.qd]
         rw[q13,zero_mul,sub_zero] at hsn;rw[hsn];simpa[heq] using ua
 have q406:S_e≠⊤:=ne_top_of_le_ne_top ofReal_ne_top q531
 have pW:=NM.kE (qi.o v₀) ht
   (fun exc=>(1/2:E0)^(exc.count w)) toReal_nonneg (ofReal_toReal q406).symm
 have vY:∀ es:List (List {u:qi N M // u≠qi.o v₀}),
     (es.map (fun exc=>(1/2:E0)^(exc.count w))).prod=(1/2:E0)^(qj es w):=by
   intro es;induction es with
   | nil=>simp[qj]
   | cons exc rest ih =>
     unfold qj at ih ⊢;simp only[map_cons,prod_cons,sum_cons,pow_add];rw[ih]
 simp_rw[vY] at pW
 have q612:S_e.toReal≤ q:=(ofReal_le_ofReal_iff q23).mp (by rwa [ofReal_toReal q406])
 have q169:NM.qg (qi.o v₀)*t*(S_e.toReal - 1) ≤
     -((M:ℝ)*t*N.qa e.u e.v/(2*(d:ℝ))):=by
   have q349:NM.qg (qi.o v₀)=(M:ℝ)*N.qg (qt e dir):=by
     rw[heq];exact yY N hM v₀
   have h1:NM.qg (qi.o v₀)*t*(S_e.toReal - 1)≤NM.qg (qi.o v₀)*t*(q - 1):=mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (NM.qI _).le ht)
   have h2:NM.qg (qi.o v₀)*t*(q - 1)=-((M:ℝ)*t*N.qa e.u e.v/(2*(d:ℝ))):=by
     rw[q349];dsimp[q];field_simp[(N.qI (qt e dir)).ne',uj.ne'];ring
   linarith
 have uQ:(2:E0)^K*(1/2:E0)^K=1:=by
   rw[←mul_pow,one_div,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),one_pow]
 calc (∑' es,if qj es w<K then NM.qk (qi.o v₀) t es else 0)
     ≤ ∑' es,(2:E0)^K*(NM.qk (qi.o v₀) t es*(1/2:E0)^(qj es w)):=by
       refine tsum_le_tsum fun es=>?_
       split_ifs with hK
       · have pl:(1/2:E0)^K≤(1/2:E0)^(qj es w):=by
           have pz:(1/2:E0)=ofReal (1/2:ℝ):=by
             rw[ofReal_div_of_pos (by norm_num)];simp
           rw[pz,←ofReal_pow (by norm_num),←ofReal_pow (by norm_num)]
           exact ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_of_lt hK))
         calc NM.qk (qi.o v₀) t es
             = NM.qk (qi.o v₀) t es*((2:E0)^K*(1/2:E0)^K):=by rw[uQ,mul_one]
           _=(2:E0)^K*(NM.qk (qi.o v₀) t es*(1/2:E0)^K):=by ring
           _≤_:=by gcongr
       · exact bot_le
   _=(2:E0)^K*ofReal (exp (NM.qg (qi.o v₀)*t*(S_e.toReal - 1))):=by
       rw[ENNReal.tsum_mul_left,pW]
   _≤ ofReal ((2:ℝ)^K*exp (-((M:ℝ)*t*N.qa e.u e.v/(2*(d:ℝ))))):=by
       rw[ofReal_mul (by positivity),ofReal_pow (by norm_num),ofReal_ofNat]
       gcongr
def qH (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (dir:Bool):List (qi N M)→List ℕ × List (qi N M)
 | []=>([],[])
 | qi.i e' k :: rest=>if e'=e then
   let r:=qH N hM e dir rest
   ((if dir then k.val+1 else M - 1 - k.val) :: r.1,r.2)
  else ([],qi.i e' k :: rest)
 | qi.o v :: rest=>if v=qW e dir then ([M],rest)
  else if v=qt e dir then ([0],rest)
  else ([],qi.o v :: rest)
def qP (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N):qi N M→List (qi N M)→Option (List (qi N M) × Bool × List ℕ × List (qi N M))
 | _,[]=>none
 | cur,u :: rest=>if cur=qi.o e.u∧u=ql N hM e true 1 then
   let r:=qH N hM e true rest
   if r.1.getLast?=some M then some ([],true,r.1,r.2)
   else (qP N hM e u rest).map fun q=>(u :: q.1,q.2)
  else if cur=qi.o e.v∧u=ql N hM e false 1 then
   let r:=qH N hM e false rest
   if r.1.getLast?=some M then some ([],false,r.1,r.2)
   else (qP N hM e u rest).map fun q=>(u :: q.1,q.2)
  else (qP N hM e u rest).map fun q=>(u :: q.1,q.2)
lemma yN (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (dir:Bool):∀ {x:ℕ} {xs:List ℕ} (suff:List (qi N M)),qN M x xs→ xs≠[]→ qH N hM e dir (xs.map (ql N hM e dir)++suff)=(xs,suff)
 | _,[],_,_,vA=>absurd rfl vA
 | x,y :: ys,suff,⟨hx1,hxM,vD,vB⟩,_=>by
  cases ys with
  | nil =>
   dsimp[qN] at vB;subst vB;simp only[map_cons,map_nil,cons_append,nil_append,yn,qH,ite_true]
  | cons z zs =>
   have ⟨hy1,hyM,_,_⟩:=vB;simp only[map_cons,cons_append];rw[zq N hM e dir hy1 hyM];unfold qH;rw[if_pos rfl];have q24:=yN N hM e dir suff vB (cons_ne_nil _ _);simp only[map_cons,cons_append] at q24;rw[q24]
   have q328:(if dir then (if dir then y - 1 else M - 1 - y)+1
     else M - 1 - (if dir then y - 1 else M - 1 - y))=y:=by
    cases dir <;> dsimp <;> omega
   rw[q328]
lemma jg (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (dir:Bool):∀(w:List (qi N M)) {x:ℕ},1≤ x→ x<M→(qQ N M hM).qn (ql N hM e dir x) w≠0→(qH N hM e dir w).1.getLast?=some M →
   let r:=qH N hM e dir w
   qN M x r.1 ∧
   w=r.1.map (ql N hM e dir)++r.2 ∧
   (qQ N M hM).qn (ql N hM e dir x) w =
    qO r.1*(qQ N M hM).qn (qi.o (qW e dir)) r.2:=by
 intro w
 induction w with
 | nil=>intro _ _ _ _ hl;simp[qH] at hl
 | cons u rest ih =>
  intro x hx1 hxM hw hl
  have q495:(qQ N M hM).qx (ql N hM e dir x) u≠0:=by
   intro h0;apply hw;simp[qn,h0]
  have pF:0<(qQ N M hM).qA (ql N hM e dir x) u:=by
   by_contra uR;apply q495;unfold qx;rw[ofReal_eq_zero];linarith
  rw[zL N hM e dir hx1 hxM u] at pF
  have q317:u=ql N hM e dir (x - 1)∨u=ql N hM e dir (x+1):=by
   by_contra h;rw[if_neg h] at pF;linarith
  have q122:(qQ N M hM).qx (ql N hM e dir x) u=(1/2:E0):=by
   unfold qx;rw[zL N hM e dir hx1 hxM u,if_pos q317,ofReal_div_of_pos (by norm_num)];simp
  have vZ:(qQ N M hM).qn u rest≠0:=by
   intro h0;apply hw;simp[qn,h0]
  cases u with
  | o v =>
   have q84:v=qW e dir:=by
    unfold qH at hl
    split_ifs at hl with h1 h2
    ·exact h1
    ·simp at hl;omega
    ·simp at hl
   have hcon:qH N hM e dir (qi.o v :: rest)=([M],rest):=by
    simp[qH,q84]
   have q605:x+1=M:=by
    rcases q317 with hL | hR
    ·by_cases hx1':x=1
     ·rw[hx1',Nat.sub_self,yo] at hL;exact absurd (q84.symm.trans (qi.o.inj hL)).symm (yM e dir)
     ·exact absurd hL.symm (qY N hM e dir (by omega) (by omega) v)
    ·by_cases hxM':x+1=M
     ·exact hxM'
     ·exact absurd hR.symm (qY N hM e dir (by omega) (by omega) v)
   rw[hcon];refine⟨⟨hx1,hxM,Or.inl q605.symm,rfl⟩,?_,?_⟩
   ·simp[yn,q84]
   ·rw[qn,q122,q84];simp[qO]
  | i e' k =>
   have he':e'=e:=by
    by_cases h:e'=e;exact h;simp[qH,h] at hl
   subst e';set y:ℕ:=if dir then k.val+1 else M - 1 - k.val
   have hy1:1≤ y:=by cases dir <;> dsimp[y] <;> omega
   have hyM:y<M:=by cases dir <;> dsimp[y] <;> omega
   have pq:qi.i e k=ql N hM e dir y:=by
    rw[zq N hM e dir hy1 hyM];exact congrArg (qi.i e) (Fin.ext (by
     cases dir
     ·dsimp[y];omega
     ·simp[y]))
   have hcon:qH N hM e dir (qi.i e k :: rest) =
     (y :: (qH N hM e dir rest).1,(qH N hM e dir rest).2):=by
    simp[qH,y]
   have q369:(qH N hM e dir rest).1.getLast?=some M:=by
    rw[hcon] at hl
    cases h1:(qH N hM e dir rest).1 with
    | nil=>rw[h1] at hl;simp at hl;omega
    | cons _ _=>rw[h1] at hl;simpa using hl
   have q299:y=x+1∨x=y+1:=by
    rcases q317 with hL | hR
    ·have:=kh N hM e dir (le_of_lt hyM) (by omega) (pq.symm.trans hL);omega
    ·have:=kh N hM e dir (le_of_lt hyM) (by omega) (pq.symm.trans hR);omega
   obtain⟨hcr,ur,pe⟩:=ih hy1 hyM (pq ▸ vZ) q369;rw[hcon];refine⟨⟨hx1,hxM,q299,hcr⟩,?_,?_⟩
   ·simp only[map_cons,cons_append,←pq];congr 1
   ·rw[qn,q122,pq,pe];simp only[qO,length_cons,pow_succ'];ring
lemma zN (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N) (dir:Bool):∀(w₁ w₂:List (qi N M)),(∃ v:V,qi.o v∈w₁)→ qH N hM e dir (w₁++w₂)=((qH N hM e dir w₁).1,(qH N hM e dir w₁).2++w₂)
 | [],_,⟨_,h⟩=>by simp at h
 | qi.o v :: rest,w₂,_=>by
  simp only[cons_append];unfold qH
  by_cases h1:v=qW e dir
  ·rw[if_pos h1,if_pos h1]
  ·by_cases h2:v=qt e dir
   ·rw[if_neg h1,if_pos h2,if_neg h1,if_pos h2]
   ·rw[if_neg h1,if_neg h2,if_neg h1,if_neg h2];rfl
 | qi.i e' k :: rest,w₂,⟨v,hv⟩=>by
  have hv':qi.o v∈rest:=by
   rcases mem_cons.mp hv with h | h;cases h;exact h
  unfold qH
  by_cases he':e'=e
  ·simp[he',zN N hM e dir rest w₂ ⟨v,hv'⟩]
  ·simp[he']
lemma wy (N:EN V) {M:ℕ} (hM:2≤M) (e:qp N):∀(w:List (qi N M)) (cur:qi N M) (pref suff:List (qi N M)) (dir:Bool) (xs:List ℕ),(qQ N M hM).qn cur w≠0→ qP N hM e cur w=some (pref,dir,xs,suff)→ qT M xs∧w=pref++(ql N hM e dir 1 :: xs.map (ql N hM e dir))++suff∧pref.getLastD cur=qi.o (qt e dir)∧(qQ N M hM).qn cur w=(qQ N M hM).qn cur pref*(qQ N M hM).qx (qi.o (qt e dir)) (ql N hM e dir 1)*qO xs*(qQ N M hM).qn (qi.o (qW e dir)) suff∧(∀ xs':List ℕ,qT M xs'→ qP N hM e cur (pref++(ql N hM e dir 1 :: xs'.map (ql N hM e dir))++suff) =
     some (pref,dir,xs',suff)):=by
 intro w
 induction w with
 | nil=>intro _ _ _ _ _ _ h;simp[qP] at h
 | cons u rest ih =>
  intro cur pref suff dir xs hw hsp
  have vZ:(qQ N M hM).qn u rest≠0:=fun h0=>hw (by simp[qn,h0])
  have pf:∀(pj:(qP N hM e u rest).map (fun q=>(u :: q.1,q.2))=some (pref,dir,xs,suff))
    (q112:∀ xs':List ℕ,qT M xs'→(cur=qi.o e.u∧u=ql N hM e true 1→(qH N hM e true (pref.tail++(ql N hM e dir 1 :: xs'.map (ql N hM e dir))++suff)).1.getLast?≠some M)∧(cur=qi.o e.v∧u=ql N hM e false 1→(qH N hM e false (pref.tail++(ql N hM e dir 1 :: xs'.map (ql N hM e dir))++suff)).1.getLast?≠some M)),
    qT M xs ∧
    (u :: rest)=pref++(ql N hM e dir 1 :: xs.map (ql N hM e dir))++suff ∧
    pref.getLastD cur=qi.o (qt e dir) ∧
    (qQ N M hM).qn cur (u :: rest)=(qQ N M hM).qn cur pref*(qQ N M hM).qx (qi.o (qt e dir)) (ql N hM e dir 1)*qO xs*(qQ N M hM).qn (qi.o (qW e dir)) suff ∧
    (∀ xs':List ℕ,qT M xs'→ qP N hM e cur (pref++(ql N hM e dir 1 :: xs'.map (ql N hM e dir))++suff) =
      some (pref,dir,xs',suff)):=by
   intro pj q112
   cases hs:qP N hM e u rest with
   | none=>rw[hs] at pj;simp at pj
   | some q =>
    rcases q with ⟨pref',dir',xs',suff'⟩
    rw[hs] at pj;simp only[map_some,Option.some.injEq,Prod.mk.injEq] at pj
    rcases pj with ⟨rfl,rfl,rfl,rfl⟩
    obtain⟨hcr,ur,vO,pe,hrep⟩:=ih u pref' suff' dir' xs' vZ hs
    refine⟨hcr,by simp[ur],by rw[getLastD_cons];exact vO,?_,?_⟩
    ·simp only[qn,pe];ring
    ·intro xs2 hcr2;simp only[cons_append];unfold qP;have ⟨hn1,hn2⟩:=q112 xs2 hcr2;simp only[List.tail_cons] at hn1 hn2
     by_cases h1:cur=qi.o e.u∧u=ql N hM e true 1
     ·rw[if_pos h1];dsimp only;rw[if_neg (hn1 h1),hrep xs2 hcr2];rfl
     ·rw[if_neg h1]
      by_cases h2:cur=qi.o e.v∧u=ql N hM e false 1
      ·rw[if_pos h2];dsimp only;rw[if_neg (hn2 h2),hrep xs2 hcr2];rfl
      ·rw[if_neg h2,hrep xs2 hcr2];rfl
  have po:∀ {pref':List (qi N M)} {d':Bool},pref'.getLastD u=qi.o (qt e d')→(u=ql N hM e true 1∨u=ql N hM e false 1) →
    ∃ v:V,qi.o v∈pref':=by
   intro pref' d' vO hu_in
   cases pref' with
   | nil =>
    simp only[List.getLastD_nil] at vO
    rcases hu_in with h | h <;> rw[h] at vO <;>
     exact absurd vO (qY N hM e _ le_rfl (by omega) _)
   | cons a as =>
    exact⟨qt e d',by rw[←vO];exact List.getLast_mem (cons_ne_nil a as)⟩
  unfold qP at hsp
  by_cases h1:cur=qi.o e.u∧u=ql N hM e true 1
  ·rw[if_pos h1] at hsp
   by_cases hl1:(qH N hM e true rest).1.getLast?=some M
   ·rw[if_pos hl1] at hsp;simp only[Option.some.injEq,Prod.mk.injEq] at hsp
    rcases hsp with ⟨rfl,rfl,rfl,rfl⟩
    obtain⟨hcr,ur,pe⟩:=jg N hM e true rest le_rfl (by omega) (h1.2 ▸ vZ) hl1
    refine⟨hcr,by (conv_lhs=>rw[h1.2,ur]);simp,by simp[qt,h1.1],?_,?_⟩
    ·simp only[qn,one_mul,h1.1,h1.2,qt,ite_true,pe];ring
    ·intro xs2 hcr2
     have q35:xs2≠[]:=fun h0=>by rw[h0] at hcr2;dsimp[qT,qN] at hcr2;omega
     have q142:xs2.getLast?=some M:=by
      have:=(zr hM hcr2).1
      cases xs2 with | nil=>exact absurd rfl q35 | cons _ _=>simpa using this
     simp only[nil_append,cons_append];unfold qP;rw[if_pos ⟨h1.1,rfl⟩];dsimp only;rw[yN N hM e true (qH N hM e true rest).2 hcr2 q35,if_pos q142]
   ·rw[if_neg hl1] at hsp
    refine pf hsp fun xs2 hcr2=>⟨fun _=>?_,fun h2=>absurd (h1.1.symm.trans h2.1) (by intro h;exact ne_of_lt e.lt (qi.o.inj h))⟩
    cases hs:qP N hM e u rest with
    | none=>rw[hs] at hsp;simp at hsp
    | some q =>
     rcases q with ⟨pref',dir',xs',suff'⟩
     rw[hs] at hsp;simp only[map_some,Option.some.injEq,Prod.mk.injEq] at hsp
     rcases hsp with ⟨rfl,rfl,rfl,rfl⟩
     obtain⟨_,ur,vO,_,_⟩:=ih u pref' suff' dir' xs' vZ hs;have hor:=po vO (Or.inl h1.2);have q96:=zN N hM e true pref' ((ql N hM e dir' 1 :: xs'.map (ql N hM e dir'))++suff') hor;have q97:=zN N hM e true pref' ((ql N hM e dir' 1 :: xs2.map (ql N hM e dir'))++suff') hor;simp only[List.tail_cons,append_assoc] at q96 q97 ⊢;rw[ur,append_assoc] at hl1;rw[q96] at hl1;rw[q97];exact hl1
  ·rw[if_neg h1] at hsp
   by_cases h2:cur=qi.o e.v∧u=ql N hM e false 1
   ·rw[if_pos h2] at hsp
    by_cases hl2:(qH N hM e false rest).1.getLast?=some M
    ·rw[if_pos hl2] at hsp;simp only[Option.some.injEq,Prod.mk.injEq] at hsp
     rcases hsp with ⟨rfl,rfl,rfl,rfl⟩
     obtain⟨hcr,ur,pe⟩:=jg N hM e false rest le_rfl (by omega) (h2.2 ▸ vZ) hl2
     refine⟨hcr,by (conv_lhs=>rw[h2.2,ur]);simp,by simp[qt,h2.1],?_,?_⟩
     ·simp only[qn,one_mul,h2.1,h2.2,qt,Bool.false_eq_true,ite_false,pe];ring
     ·intro xs2 hcr2
      have q35:xs2≠[]:=fun h0=>by rw[h0] at hcr2;dsimp[qT,qN] at hcr2;omega
      have q142:xs2.getLast?=some M:=by
       have:=(zr hM hcr2).1
       cases xs2 with | nil=>exact absurd rfl q35 | cons _ _=>simpa using this
      simp only[nil_append,cons_append];unfold qP
      have q574:¬(cur=qi.o e.u∧ql N hM e false 1=ql N hM e true 1):=by
       rintro⟨hc,_⟩;exact ne_of_lt e.lt (qi.o.inj (hc.symm.trans h2.1))
      rw[if_neg q574,if_pos ⟨h2.1,rfl⟩];dsimp only;rw[yN N hM e false (qH N hM e false rest).2 hcr2 q35,if_pos q142]
    ·rw[if_neg hl2] at hsp;refine pf hsp fun xs2 hcr2=>⟨fun hc=>absurd hc h1,fun _=>?_⟩
     cases hs:qP N hM e u rest with
     | none=>rw[hs] at hsp;simp at hsp
     | some q =>
      rcases q with ⟨pref',dir',xs',suff'⟩
      rw[hs] at hsp;simp only[map_some,Option.some.injEq,Prod.mk.injEq] at hsp
      rcases hsp with ⟨rfl,rfl,rfl,rfl⟩
      obtain⟨_,ur,vO,_,_⟩:=ih u pref' suff' dir' xs' vZ hs;have hor:=po vO (Or.inr h2.2);have q96:=zN N hM e false pref' ((ql N hM e dir' 1 :: xs'.map (ql N hM e dir'))++suff') hor;have q97:=zN N hM e false pref' ((ql N hM e dir' 1 :: xs2.map (ql N hM e dir'))++suff') hor;simp only[List.tail_cons,append_assoc] at q96 q97 ⊢;rw[ur,append_assoc] at hl2;rw[q96] at hl2;rw[q97];exact hl2
   ·rw[if_neg h2] at hsp;exact pf hsp fun _ _=>⟨fun hc=>absurd hc h1,fun hc=>absurd hc h2⟩
def qz (N:EN V) {M:ℕ} (hM:2≤M) (v₀:V) (e:qp N):List (List {u:qi N M // u≠qi.o v₀})→Option (List (List {u:qi N M // u≠qi.o v₀}) × List (qi N M) × Bool × List ℕ × List (qi N M) × List (List {u:qi N M // u≠qi.o v₀}))
 | []=>none
 | exc :: rest =>
  match qP N hM e (qi.o v₀) (exc.map Subtype.val++[qi.o v₀]) with
  | some (pref,dir,xs,suff)=>some ([],pref,dir,xs,suff,rest)
  | none=>(qz N hM v₀ e rest).map fun q=>(exc :: q.1,q.2)
open scoped Classical in
lemma jr (N:EN V) {M r₀ K:ℕ} (hM:6≤M) (hr₀:1≤ r₀) (hr₀_half:r₀≤(M+1)/2) (uC:qh K< log ((r₀+1:ℕ):ℝ)) (v₀:V) {t:ℝ} (ht:0≤ t) (e:qp N) :
   let NM:=qQ N M (by omega)
   (∑' es:List (List {u:qi N M // u≠qi.o v₀}),if qz N (by omega) v₀ e es≠none∧∃ k:Fin (M - 1),r₀≤ k.val+1∧k.val+1≤M - r₀∧qj es ⟨qi.i e k,fun h=>by cases h⟩<K
     then NM.qk (qi.o v₀) t es else 0) ≤
     ofReal (2*(2+log ((M:ℝ)/(r₀:ℝ))) /
       (log ((r₀+1:ℕ):ℝ) - qh K)):=by
 intro NM
 have vC:2≤M:=by omega
 let Ctx:=List (List {u:qi N M // u≠qi.o v₀}) ×
   List (qi N M) × Bool × List (qi N M) ×
   List (List {u:qi N M // u≠qi.o v₀})
 let toPair:List (List {u:qi N M // u≠qi.o v₀})→Option (Ctx × List ℕ):=fun es =>
   match qz N vC v₀ e es with
   | none=>none
   | some (es₁,pref,dir,xs,suff,es₂)=>some ((es₁,pref,dir,suff,es₂),xs)
 let outerW:Ctx→E0:=fun⟨es₁,pref,dir,suff,es₂⟩=>qR (NM.qg (qi.o v₀)*t) (es₁.length+1+es₂.length)*(es₁.map (NM.qq (qi.o v₀))).prod*(NM.qn (qi.o v₀) pref*NM.qx (qi.o (qt e dir)) (ql N vC e dir 1)*NM.qn (qi.o (qW e dir)) suff)*(es₂.map (NM.qq (qi.o v₀))).prod
 have uL:∀(es:List (List {u:qi N M // u≠qi.o v₀}))
     (ctx:Ctx) (xs:List ℕ),
     NM.qk (qi.o v₀) t es≠0 →
     toPair es=some (ctx,xs) →
     qT M xs ∧
     NM.qk (qi.o v₀) t es=outerW ctx*qO xs ∧
     (∀ k:Fin (M - 1),(1 :: xs).count (if ctx.2.2.1 then k.val+1 else M - 1 - k.val)≤ qj es ⟨qi.i e k,fun h=>by cases h⟩) ∧
     (∀ xs':List ℕ,qT M xs'→∃ es':List (List {u:qi N M // u≠qi.o v₀}),toPair es'=some (ctx,xs') ∧
         NM.qk (qi.o v₀) t es'=outerW ctx*qO xs'):=by
   intro es
   induction es with
   | nil=>intro _ _ _ h;simp[toPair,qz] at h
   | cons exc rest ih =>
     intro ⟨es₁,pref,dir,suff,es₂⟩ xs hw htp
     have pY:NM.qq (qi.o v₀) exc≠0:=by
       intro h0;apply hw;simp[qk,h0]
     have q36:(rest.map (NM.qq (qi.o v₀))).prod≠0:=by
       intro h0;apply hw;simp[qk,h0]
     have q33:exc≠[]:=fun h0=>pY (by simp[h0,qq])
     have q125:NM.qq (qi.o v₀) exc =
         NM.qn (qi.o v₀) (exc.map Subtype.val++[qi.o v₀]):=
       NM.zn (qi.o v₀) exc q33
     dsimp only[toPair,qz] at htp
     cases hsp:qP N vC e (qi.o v₀) (exc.map Subtype.val++[qi.o v₀]) with
     | some q =>
       rcases q with ⟨p0,d0,x0,s0⟩
       rw[hsp] at htp;dsimp only[Ctx] at htp;simp only[Option.some.injEq,Prod.mk.injEq] at htp
       rcases htp with ⟨⟨rfl,uc,hd0,pZ,he2⟩,hx0⟩
       rw[uc,hd0,hx0,pZ] at hsp;rw[←he2];obtain⟨hcr,ur,vO,pe,hrep⟩:=wy N vC e _ _ _ _ _ _ (q125 ▸ pY) hsp;refine⟨hcr,?_,?_,?_⟩
       · unfold qk outerW;dsimp only
         have q70:([]:List (List {u:qi N M // u≠qi.o v₀})).length+1+rest.length =
             (exc :: rest).length:=by simp;omega
         rw[q70,map_nil,prod_nil,mul_one,map_cons,prod_cons,q125,pe];ring
       · intro k;set idx:=if dir then k.val+1 else M - 1 - k.val
         have q565:1≤ idx:=by cases dir <;> dsimp[idx] <;> omega
         have q566:idx<M:=by cases dir <;> dsimp[idx] <;> omega
         have q395:ql N vC e dir idx=qi.i e k:=by
           rw[zq N vC e dir q565 q566];congr 1;apply Fin.ext
           cases dir
           · dsimp[idx];omega
           · simp[idx]
         have q544:(1 :: xs).count idx≤(exc.map Subtype.val++[qi.o v₀]).count (qi.i e k):=by
           rw[ur,count_append,count_append]
           have h1:(1 :: xs).count idx≤(ql N vC e dir 1 :: xs.map (ql N vC e dir)).count (qi.i e k):=by
             rw[show ql N vC e dir 1 :: xs.map (ql N vC e dir)=(1 :: xs).map (ql N vC e dir) from rfl];rw[count_eq_countP,count_eq_countP,List.countP_map];refine List.countP_mono_left fun a _ ha=>?_;simp only[comp_apply,beq_iff_eq] at ha ⊢;rw[ha,q395]
           omega
         have q543:(exc.map Subtype.val++[qi.o v₀]).count (qi.i e k) =
             exc.count ⟨qi.i e k,fun h=>by cases h⟩:=by
           rw[count_append,List.count_singleton]
           have hne0:(qi.o v₀:qi N M)≠qi.i e k:=fun h=>by cases h
           rw[beq_false_of_ne hne0];simp only[Bool.false_eq_true,ite_false,add_zero];rw[count_eq_countP,count_eq_countP,List.countP_map];refine List.countP_congr fun a _=>?_;simp only[comp_apply,beq_iff_eq,Subtype.ext_iff]
         have q81:exc.count ⟨qi.i e k,fun h=>by cases h⟩ ≤
             qj (exc :: rest) ⟨qi.i e k,fun h=>by cases h⟩:=by
           simp[qj]
         omega
       · intro xs' hcr';let w':List (qi N M):=pref++(ql N vC e dir 1 :: xs'.map (ql N vC e dir))++suff
         have pB:∀ u∈(exc.map Subtype.val++[qi.o v₀]).dropLast,u≠qi.o v₀:=by
           rw[List.dropLast_concat];intro u hu
           rcases mem_map.mp hu with ⟨a,_,rfl⟩;exact a.2
         have pw:xs≠[]:=fun h0=>by rw[h0] at hcr;dsimp[qT,qN] at hcr;omega
         have hxs'_ne:xs'≠[]:=fun h0=>by rw[h0] at hcr';dsimp[qT,qN] at hcr';omega
         have q126:xs.getLast pw=M:=Option.some.inj
           ((List.getLast?_eq_some_getLast pw).symm.trans (by
             have:=(zr vC hcr).1
             cases xs with | nil=>exact absurd rfl pw | cons _ _=>simpa using this))
         have hxs'_last:xs'.getLast hxs'_ne=M:=Option.some.inj
           ((List.getLast?_eq_some_getLast hxs'_ne).symm.trans (by
             have:=(zr vC hcr').1
             cases xs' with | nil=>exact absurd rfl hxs'_ne | cons _ _=>simpa using this))
         have hxs'_inner:∀ a∈xs'.dropLast,1≤ a∧a<M:=fun a ha=>by
           have hd:=(zr vC hcr').2.1
           exact hd a (by rw[dropLast_cons_of_ne_nil hxs'_ne];exact List.mem_cons_of_mem _ ha)
         have hw'_split:w'.getLast?=some (qi.o v₀)∧∀ u∈w'.dropLast,u≠qi.o v₀:=by
           cases suff with
           | nil =>
             have pL:(exc.map Subtype.val++[qi.o v₀]).getLast?=some (qi.o v₀):=by simp
             rw[ur,List.append_nil] at pL
             have q208:(qi.o (qW e dir):qi N M)=qi.o v₀:=by
               have h1:(pref++(ql N vC e dir 1 :: xs.map (ql N vC e dir))).getLast? =
                   (xs.map (ql N vC e dir)).getLast?:=by
                 rw[List.getLast?_append_of_ne_nil _ (cons_ne_nil _ _),List.getLast?_cons_of_ne_nil (by simp[pw])]
               rw[h1,List.getLast?_map,List.getLast?_eq_some_getLast pw,q126,map_some,yn] at pL;exact Option.some.inj pL
             have q22:∀ u∈pref,u≠qi.o v₀:=fun u hu=>by
               apply pB u;rw[ur,List.append_nil,dropLast_append_of_ne_nil (cons_ne_nil _ _)];exact mem_append_left _ hu
             refine⟨?_,?_⟩
             · dsimp[w'];rw[List.append_nil,List.getLast?_append_of_ne_nil _ (cons_ne_nil _ _),List.getLast?_cons_of_ne_nil (by simp[hxs'_ne]),List.getLast?_map,List.getLast?_eq_some_getLast hxs'_ne,hxs'_last,map_some,yn,q208]
             · intro u hu;dsimp[w'] at hu
               have q355:(xs'.map (ql N vC e dir)).dropLast=xs'.dropLast.map (ql N vC e dir):=by
                 conv_lhs=>rw[←dropLast_append_getLast hxs'_ne]
                 rw[map_append,List.map_singleton,dropLast_append_of_ne_nil (cons_ne_nil _ _)];simp
               rw[List.append_nil,dropLast_append_of_ne_nil (cons_ne_nil _ _),dropLast_cons_of_ne_nil (by simp[hxs'_ne]),q355] at hu
               rcases mem_append.mp hu with h | h
               · exact q22 u h
               · rcases mem_cons.mp h with rfl | h'
                 · exact qY N vC e dir le_rfl (by omega) v₀
                 · rcases mem_map.mp h' with ⟨a,ha,rfl⟩
                   have pH:=hxs'_inner a ha;exact qY N vC e dir pH.1 pH.2 v₀
           | cons s ss =>
             have pL:(exc.map Subtype.val++[qi.o v₀]).getLast?=some (qi.o v₀):=by simp
             rw[ur,List.getLast?_append_of_ne_nil _ (cons_ne_nil _ _)] at pL
             have q22:∀ u∈pref,u≠qi.o v₀:=fun u hu=>by
               apply pB u;rw[ur,dropLast_append_of_ne_nil (cons_ne_nil _ _)];exact mem_append_left _ (mem_append_left _ hu)
             have q306:∀ u∈(s :: ss).dropLast,u≠qi.o v₀:=fun u hu=>by
               apply pB u;rw[ur,dropLast_append_of_ne_nil (cons_ne_nil _ _)];exact List.mem_append_right _ hu
             have q209:(qi.o (qW e dir):qi N M)≠qi.o v₀:=by
               apply pB;rw[ur,dropLast_append_of_ne_nil (cons_ne_nil _ _)];refine mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ ?_));rw[←yn N vC e dir]
               exact mem_map.mpr ⟨xs.getLast pw,List.getLast_mem pw,by rw[q126]⟩
             refine⟨by dsimp[w'];rw[List.getLast?_append_of_ne_nil _ (cons_ne_nil _ _)];exact pL,?_⟩
             intro u hu;dsimp[w'] at hu;rw[dropLast_append_of_ne_nil (cons_ne_nil _ _)] at hu
             rcases mem_append.mp hu with h | h
             · rcases mem_append.mp h with hp | hm
               · exact q22 u hp
               · rcases mem_cons.mp hm with rfl | hm'
                 · exact qY N vC e dir le_rfl (by omega) v₀
                 · rcases mem_map.mp hm' with ⟨a,ha,rfl⟩
                   have hsplit_xs':xs'=xs'.dropLast++[M]:=by
                     have h1:=dropLast_append_getLast hxs'_ne;rw[hxs'_last] at h1;exact h1.symm
                   rw[hsplit_xs'] at ha
                   rcases mem_append.mp ha with ha1 | ha2
                   · have pH:=hxs'_inner a ha1;exact qY N vC e dir pH.1 pH.2 v₀
                   · rw[List.mem_singleton.mp ha2,yn];exact q209
             · exact q306 u h
         let exc':List {u:qi N M // u≠qi.o v₀}:=w'.dropLast.attach.map fun⟨u,hu⟩=>⟨u,hw'_split.2 u hu⟩
         have hw'_ne:w'≠[]:=fun h0=>by rw[h0] at hw'_split;simp at hw'_split
         have hexc'_full:exc'.map Subtype.val++[qi.o v₀]=w':=by
           have hmap:exc'.map Subtype.val=w'.dropLast:=by
             dsimp[exc'];rw[List.map_map];simp
           rw[hmap];have h1:=dropLast_append_getLast hw'_ne;have h2:w'.getLast hw'_ne=qi.o v₀:=Option.some.inj ((List.getLast?_eq_some_getLast hw'_ne).symm.trans hw'_split.1);rwa [h2] at h1
         have hexc'_ne:exc'≠[]:=by
           intro h0;rw[h0,map_nil,nil_append] at hexc'_full
           have uy:2≤ w'.length:=by
             dsimp[w'];simp only[length_append,length_cons,length_map];have:=List.length_pos_of_ne_nil hxs'_ne;omega
           have h1:=congrArg List.length hexc'_full;simp at h1;omega
         refine⟨exc' :: rest,?_,?_⟩
         · dsimp only[toPair,qz];rw[hexc'_full,hrep xs' hcr']
         · unfold qk outerW;dsimp only
           have q70:([]:List (List {u:qi N M // u≠qi.o v₀})).length+1+rest.length =
               (exc' :: rest).length:=by simp;omega
           rw[q70,map_nil,prod_nil,mul_one,map_cons,prod_cons,NM.zn (qi.o v₀) exc' hexc'_ne,hexc'_full]
           have hprob':NM.qn (qi.o v₀) w'=NM.qn (qi.o v₀) pref*NM.qx (qi.o (qt e dir)) (ql N vC e dir 1)*qO xs' *
               NM.qn (qi.o (qW e dir)) suff:=by
             have q104:∀ {y:ℕ} {ys:List ℕ},qN M y ys →
                 NM.qn (ql N vC e dir y) (ys.map (ql N vC e dir))=qO ys:=by
               intro y ys;induction ys generalizing y with
               | nil=>intro _;simp[qn,qO]
               | cons z zs ihz =>
                 intro ⟨hy1,hyM,hst,hzr⟩
                 have htr:NM.qx (ql N vC e dir y) (ql N vC e dir z)=(1/2:E0):=by
                   unfold qx;rw[zL N vC e dir hy1 hyM]
                   rw[if_pos (by rcases hst with rfl | rfl;exact Or.inr rfl;exact Or.inl (by rw[add_sub_cancel]))]
                   rw[ofReal_div_of_pos (by norm_num)];simp
                 cases zs with
                 | nil =>
                   simp only[map_cons,map_nil,qn,qO,List.length_singleton,pow_one,mul_one,htr]
                 | cons w ws =>
                   rw[map_cons,qn,htr,ihz hzr];simp only[qO,length_cons,pow_succ']
             have pM:∀ d0:qi N M,(ql N vC e dir 1 :: xs'.map (ql N vC e dir)).getLastD d0 =
                   qi.o (qW e dir):=fun d0=>by
               have haux:∀(l:List ℕ) (a:qi N M) (hl:l≠[]),
                   (l.map (ql N vC e dir)).getLastD a=ql N vC e dir (l.getLast hl):=by
                 intro l;induction l with
                 | nil=>intro _ hl;exact absurd rfl hl
                 | cons x xs ihx =>
                   intro a _
                   cases xs with
                   | nil=>simp
                   | cons y ys =>
                     rw[map_cons,getLastD_cons,ihx _ (cons_ne_nil _ _)];simp
               rw[getLastD_cons,haux xs' _ hxs'_ne,hxs'_last,yn]
             dsimp[w']
             rw[NM.zT,NM.zT,vO,
               show (pref++(ql N vC e dir 1 :: xs'.map (ql N vC e dir))).getLastD (qi.o v₀)=qi.o (qW e dir) by
                   have hgd:∀(l:List (qi N M)) (d0:qi N M),(l++(ql N vC e dir 1 :: xs'.map (ql N vC e dir))).getLastD d0 =
                         (ql N vC e dir 1 :: xs'.map (ql N vC e dir)).getLastD d0:=by
                     intro l;induction l with
                     | nil=>intro _;rfl
                     | cons z zs ihz=>intro _;rw[cons_append,getLastD_cons,ihz,pM,pM]
                   rw[hgd,pM]]
             simp only[qn,q104 hcr'];ring
           rw[hprob'];ring
     | none =>
       rw[hsp] at htp
       cases vB:qz N vC v₀ e rest with
       | none=>rw[vB] at htp;simp at htp
       | some q =>
         rcases q with ⟨es₁',p0,d0,x0,s0,es₂'⟩
         rw[vB] at htp;dsimp only[Ctx] at htp;simp only[map_some,Option.some.injEq,Prod.mk.injEq] at htp
         rcases htp with ⟨⟨rfl,uc,hd0,pZ,he2⟩,hx0⟩
         rw[uc,hd0,hx0,pZ,he2] at vB
         have q181:NM.qk (qi.o v₀) t rest≠0:=by
           unfold qk;refine mul_ne_zero ?_ q36
           by_cases ht0:t=0
           · exfalso;apply hw;simp[qk,qR,ht0]
           · have q710:0< t:=lt_of_le_of_ne ht (Ne.symm ht0);have uq:0<NM.qg (qi.o v₀):=NM.qI _;unfold qR;rw[ne_eq,ofReal_eq_zero,not_le];positivity
         obtain⟨hcr,ur,hcnt,hrep⟩:=ih (es₁',pref,dir,suff,es₂) xs q181 (by simp[toPair,vB])
         have q108:∀ l a b c d f g,qz N vC v₀ e l=some (a,b,c,d,f,g) →
             a.length+1+g.length=l.length:=by
           intro l;induction l with
           | nil=>intro _ _ _ _ _ _ h;simp[qz] at h
           | cons hd tl ihtl =>
             intro a b c d f g h;dsimp only[qz] at h
             cases hs1:qP N vC e (qi.o v₀) (hd.map Subtype.val++[qi.o v₀]) with
             | some q1 =>
               rcases q1 with ⟨_,_,_,_⟩;rw[hs1] at h;simp at h
               rcases h with ⟨rfl,_,_,_,_,rfl⟩;simp;omega
             | none =>
               rw[hs1] at h
               cases hs2:qz N vC v₀ e tl with
               | none=>rw[hs2] at h;simp at h
               | some q2 =>
                 rcases q2 with ⟨a2,b2,c2,d2,f2,g2⟩;rw[hs2] at h;simp at h
                 rcases h with ⟨rfl,_,_,_,_,rfl⟩
                 have:=ihtl a2 b2 c2 d2 f2 g2 hs2;simp;omega
         have q270:es₁'.length+1+es₂.length=rest.length:=q108 rest es₁' pref dir xs suff es₂ vB
         have q113:qR (NM.qg (qi.o v₀)*t) rest.length≠0:=by
           intro h0;apply q181;simp[qk,h0]
         have q290:qR (NM.qg (qi.o v₀)*t) rest.length≠⊤:=ofReal_ne_top
         have vY:(rest.map (NM.qq (qi.o v₀))).prod=(es₁'.map (NM.qq (qi.o v₀))).prod*(NM.qn (qi.o v₀) pref*NM.qx (qi.o (qt e dir)) (ql N vC e dir 1)*NM.qn (qi.o (qW e dir)) suff) *
               (es₂.map (NM.qq (qi.o v₀))).prod*qO xs:=by
           unfold qk outerW at ur;dsimp only at ur;rw[q270] at ur
           have h1:qR (NM.qg (qi.o v₀)*t) rest.length*(rest.map (NM.qq (qi.o v₀))).prod=qR (NM.qg (qi.o v₀)*t) rest.length*((es₁'.map (NM.qq (qi.o v₀))).prod*(NM.qn (qi.o v₀) pref*NM.qx (qi.o (qt e dir)) (ql N vC e dir 1)*NM.qn (qi.o (qW e dir)) suff) *
                   (es₂.map (NM.qq (qi.o v₀))).prod*qO xs):=by
             rw[ur];ring
           exact (ENNReal.mul_right_inj q113 q290).mp h1
         refine⟨hcr,?_,fun k=>le_trans (hcnt k) (by simp[qj]),?_⟩
         · unfold qk outerW;dsimp only
           rw[length_cons,length_cons,map_cons,map_cons,prod_cons,prod_cons,vY,show es₁'.length+1+1+es₂.length=rest.length+1 by omega]
           ring
         · intro xs' hcr';obtain⟨rest',htp',hw'⟩:=hrep xs' hcr'
           have hlen_r':rest'.length=es₁'.length+1+es₂.length:=by
             cases hsp':qz N vC v₀ e rest' with
             | none=>simp[toPair,hsp'] at htp'
             | some q' =>
               rcases q' with ⟨a',b',c',d',f',g'⟩
               dsimp only[toPair,Ctx] at htp';rw[hsp'] at htp';simp only[Option.some.injEq,Prod.mk.injEq] at htp'
               rcases htp' with ⟨⟨ha',hb',hc',hf',hg'⟩,hd'⟩
               rw[ha',hb',hc',hd',hf',hg'] at hsp';exact (q108 rest' es₁' pref dir xs' suff es₂ hsp').symm
           have hprod_eq':(rest'.map (NM.qq (qi.o v₀))).prod=(es₁'.map (NM.qq (qi.o v₀))).prod*(NM.qn (qi.o v₀) pref*NM.qx (qi.o (qt e dir)) (ql N vC e dir 1)*NM.qn (qi.o (qW e dir)) suff) *
                 (es₂.map (NM.qq (qi.o v₀))).prod*qO xs':=by
             unfold qk outerW at hw';dsimp only at hw';rw[←hlen_r'] at hw'
             have h1:qR (NM.qg (qi.o v₀)*t) rest'.length*(rest'.map (NM.qq (qi.o v₀))).prod=qR (NM.qg (qi.o v₀)*t) rest'.length*((es₁'.map (NM.qq (qi.o v₀))).prod*(NM.qn (qi.o v₀) pref*NM.qx (qi.o (qt e dir)) (ql N vC e dir 1)*NM.qn (qi.o (qW e dir)) suff) *
                     (es₂.map (NM.qq (qi.o v₀))).prod*qO xs'):=by
               rw[hw'];ring
             have hpnz':qR (NM.qg (qi.o v₀)*t) rest'.length≠0:=by
               rw[hlen_r',q270];exact q113
             exact (ENNReal.mul_right_inj hpnz' ofReal_ne_top).mp h1
           refine⟨exc :: rest',?_,?_⟩
           · dsimp only[toPair,qz];rw[hsp];dsimp only[toPair,Ctx] at htp'
             cases hs':qz N vC v₀ e rest' with
             | none=>rw[hs'] at htp';simp at htp'
             | some q' =>
               rcases q' with ⟨a,b,c,d,f,g⟩;rw[hs'] at htp'
               simp only[Option.some.injEq,Prod.mk.injEq] at htp'
               rcases htp' with ⟨⟨ha,hb,hc,hf,hg⟩,hd⟩
               rw[ha,hb,hc,hd,hf,hg];rfl
           · unfold qk outerW;dsimp only
             rw[length_cons,length_cons,map_cons,map_cons,prod_cons,prod_cons,hprod_eq',hlen_r',show es₁'.length+1+1+es₂.length=es₁'.length+1+es₂.length+1 by omega]
             ring
 have q120:∀ es₁ es₂ ctx xs,NM.qk (qi.o v₀) t es₁≠0→NM.qk (qi.o v₀) t es₂≠0 →
     toPair es₁=some (ctx,xs)→ toPair es₂=some (ctx,xs)→ es₁=es₂:=by
   intro es₁
   induction es₁ with
   | nil=>intro _ _ _ _ _ h;simp[toPair,qz] at h
   | cons a as ih =>
     intro es₂ ⟨p₁,pref,dir,suff,p₂⟩ xs hw1 hw2 h1 h2
     cases es₂ with
     | nil=>simp[toPair,qz] at h2
     | cons b bs =>
       have q533:a≠[]:=fun h0=>hw1 (by simp[qk,h0,qq])
       have q536:b≠[]:=fun h0=>hw2 (by simp[qk,h0,qq])
       have ha_w:NM.qn (qi.o v₀) (a.map Subtype.val++[qi.o v₀])≠0:=by
         rw[←NM.zn (qi.o v₀) a q533];intro h0;apply hw1;simp[qk,h0]
       have hb_w:NM.qn (qi.o v₀) (b.map Subtype.val++[qi.o v₀])≠0:=by
         rw[←NM.zn (qi.o v₀) b q536];intro h0;apply hw2;simp[qk,h0]
       dsimp only[toPair,qz] at h1 h2
       cases hs1:qP N vC e (qi.o v₀) (a.map Subtype.val++[qi.o v₀]) with
       | some q1 =>
         rcases q1 with ⟨p1,d1,x1,s1⟩;rw[hs1] at h1;simp at h1
         rcases h1 with ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
         cases hs2:qP N vC e (qi.o v₀) (b.map Subtype.val++[qi.o v₀]) with
         | none =>
           rw[hs2] at h2
           cases h3:qz N vC v₀ e bs with
           | none=>simp[h3] at h2
           | some q3=>rcases q3 with ⟨_,_,_,_,_,_⟩;simp[h3] at h2;exact absurd (congrArg Prod.fst h2.1) (cons_ne_nil _ _)
         | some q2 =>
           rcases q2 with ⟨p2,d2,x2,s2⟩;rw[hs2] at h2;simp at h2
           rcases h2 with ⟨⟨_,rfl,rfl,rfl,rfl⟩,rfl⟩
           have hwa:=(wy N vC e _ _ _ _ _ _ ha_w hs1).2.1;have hwb:=(wy N vC e _ _ _ _ _ _ hb_w hs2).2.1;have q374:a.map Subtype.val=b.map Subtype.val:=List.append_inj_left' (hwa.trans hwb.symm) rfl;have pH:a=b:=List.map_injective_iff.mpr Subtype.val_injective q374;rw[pH]
       | none =>
         rw[hs1] at h1
         cases h3:qz N vC v₀ e as with
         | none=>rw[h3] at h1;simp at h1
         | some q1 =>
           rcases q1 with ⟨es1a,p1,d1,x1,s1,es2a⟩;rw[h3] at h1
           dsimp only[Ctx] at h1;simp only[map_some,Option.some.injEq,Prod.mk.injEq] at h1
           rcases h1 with ⟨⟨hp₁,uV,pX,hs1',he2a⟩,hx1⟩
           cases hs2:qP N vC e (qi.o v₀) (b.map Subtype.val++[qi.o v₀]) with
           | some q2 =>
             rcases q2 with ⟨_,_,_,_⟩;rw[hs2] at h2;dsimp only[Ctx] at h2
             simp only[Option.some.injEq,Prod.mk.injEq] at h2;exact absurd (h2.1.1.trans hp₁.symm) (cons_ne_nil _ _).symm
           | none =>
             rw[hs2] at h2
             cases h4:qz N vC v₀ e bs with
             | none=>rw[h4] at h2;simp at h2
             | some q2 =>
               rcases q2 with ⟨es1b,p2,d2,x2,s2,es2b⟩;rw[h4] at h2
               dsimp only[Ctx] at h2;simp only[map_some,Option.some.injEq,Prod.mk.injEq] at h2
               rcases h2 with ⟨⟨hp₁',hp2,hd2,hs2',he2b⟩,hx2⟩
               have q444:b :: es1b=a :: es1a:=hp₁'.trans hp₁.symm
               rcases List.cons.inj q444 with ⟨hba,hes1⟩
               subst hba
               have h4':qz N vC v₀ e bs=some (es1a,p1,d1,x1,s1,es2a):=by
                 rw[h4,hes1,hp2.trans uV.symm,hd2.trans pX.symm,hx2.trans hx1.symm,hs2'.trans hs1'.symm,he2b.trans he2a.symm]
               have q323:NM.qk (qi.o v₀) t as≠0:=by
                 unfold qk;refine mul_ne_zero ?_ (fun h0=>hw1 (by simp[qk,h0]))
                 by_cases ht0:t=0
                 · exfalso;apply hw1;simp[qk,qR,ht0]
                 · have:0< t:=lt_of_le_of_ne ht (Ne.symm ht0);have:=NM.qI (qi.o v₀);unfold qR;rw[ne_eq,ofReal_eq_zero,not_le];positivity
               have q324:NM.qk (qi.o v₀) t bs≠0:=by
                 unfold qk;refine mul_ne_zero ?_ (fun h0=>hw2 (by simp[qk,h0]))
                 by_cases ht0:t=0
                 · exfalso;apply hw2;simp[qk,qR,ht0]
                 · have:0< t:=lt_of_le_of_ne ht (Ne.symm ht0);have:=NM.qI (qi.o v₀);unfold qR;rw[ne_eq,ofReal_eq_zero,not_le];positivity
               exact congrArg (b :: ·) (ih bs (es1a,p1,d1,s1,es2a) x1 q323 q324 (by simp[toPair,h3]) (by simp[toPair,h4']))
 let ValidCtx:Set Ctx:={ctx | ∃ es xs,NM.qk (qi.o v₀) t es≠0∧toPair es=some (ctx,xs)}
 have pQ:(∑' xs:{xs:List ℕ // qT M xs},qO xs.1) =
     ofReal (1/(M:ℝ)):=by
   have h1:=ki (M - 2) (fun _=>1)
   rw[show M - 2+2=M by omega,yc,mul_one] at h1
   simpa using h1
 have q118:(∑' ctx:ValidCtx,outerW ctx.1)*ofReal (1/(M:ℝ))≤1:=by
   rw[←pQ,←ENNReal.tsum_mul_right];simp_rw[←ENNReal.tsum_mul_left];rw[←tsum_prod' (f:=fun p:ValidCtx × {xs:List ℕ // qT M xs}=>outerW p.1.1*qO p.2.1)]
   let rebuild:ValidCtx × {xs:List ℕ // qT M xs} →
       List (List {u:qi N M // u≠qi.o v₀}):=fun p =>
     (uL p.1.2.choose p.1.1 p.1.2.choose_spec.choose
       p.1.2.choose_spec.choose_spec.1 p.1.2.choose_spec.choose_spec.2).2.2.2 p.2.1 p.2.2 |>.choose
   have pN:∀ p:ValidCtx × {xs:List ℕ // qT M xs},toPair (rebuild p)=some (p.1.1,p.2.1) ∧
       NM.qk (qi.o v₀) t (rebuild p)=outerW p.1.1*qO p.2.1:=fun p =>
     (uL p.1.2.choose p.1.1 p.1.2.choose_spec.choose
       p.1.2.choose_spec.choose_spec.1 p.1.2.choose_spec.choose_spec.2).2.2.2 p.2.1 p.2.2 |>.choose_spec
   have q296:Injective rebuild:=by
     intro p₁ p₂ heq;have h1:=(pN p₁).1;have h2:=(pN p₂).1;rw[heq] at h1;have q50:=Option.some.inj (h1.symm.trans h2);exact Prod.ext (ext (congrArg Prod.fst q50)) (ext (congrArg Prod.snd q50))
   calc ∑' p:ValidCtx × {xs:List ℕ // qT M xs},outerW p.1.1*qO p.2.1
       = ∑' p:ValidCtx × {xs:List ℕ // qT M xs},NM.qk (qi.o v₀) t (rebuild p):=by
         congr 1;funext p;exact (pN p).2.symm
     _≤∑' es:List (List {u:qi N M // u≠qi.o v₀}),NM.qk (qi.o v₀) t es:=
         ENNReal.tsum_comp_le_tsum_of_injective q296 _
     _=1:=NM.yd (qi.o v₀) ht
 set B:E0:=ofReal (2*(2+log ((M:ℝ)/(r₀:ℝ))) /
   (log ((r₀+1:ℕ):ℝ) - qh K))
 have q80:∀ es,toPair es=none→ qz N vC v₀ e es=none:=by
   intro es h
   cases hs:qz N vC v₀ e es with
   | none=>rfl
   | some q=>rcases q with ⟨_,_,_,_,_,_⟩;simp[toPair,hs] at h
 let BadEs:={es:List (List {u:qi N M // u≠qi.o v₀}) //
   NM.qk (qi.o v₀) t es≠0 ∧
   qz N vC v₀ e es≠none ∧
   ∃ k:Fin (M - 1),r₀≤ k.val+1∧k.val+1≤M - r₀∧qj es ⟨qi.i e k,fun h=>by cases h⟩<K}
 have vF:∀ a:BadEs,∃ ctx xs,toPair a.1=some (ctx,xs):=fun a=>by
   cases h:toPair a.1 with
   | none=>exact absurd (q80 a.1 h) a.2.2.1
   | some p=>exact⟨p.1,p.2,rfl⟩
 let toBadPair:BadEs→ValidCtx × {xs:List ℕ // qT M xs}:=fun a=>⟨⟨(vF a).choose,a.1,(vF a).choose_spec.choose,a.2.1,(vF a).choose_spec.choose_spec⟩,⟨(vF a).choose_spec.choose,(uL a.1 _ _ a.2.1 (vF a).choose_spec.choose_spec).1⟩⟩
 have q234:Injective toBadPair:=by
   intro a b heq;apply ext;have hctx:(vF a).choose=(vF b).choose:=congrArg (fun p=>p.1.1) heq;have hxs:(vF a).choose_spec.choose=(vF b).choose_spec.choose:=congrArg (fun p=>p.2.1) heq
   have q287:((vF a).choose,(vF a).choose_spec.choose) =
       ((vF b).choose,(vF b).choose_spec.choose):=Prod.ext hctx hxs
   have q535:toPair b.1=some ((vF a).choose,(vF a).choose_spec.choose):=by
     rw[q287];exact (vF b).choose_spec.choose_spec
   exact q120 a.1 b.1 _ _ a.2.1 b.2.1 (vF a).choose_spec.choose_spec q535
 have q61:∀ a:BadEs,NM.qk (qi.o v₀) t a.1≤(if ∃ k,r₀≤ k∧k≤M - r₀∧(1 :: (toBadPair a).2.1).count k<K
        then outerW (toBadPair a).1.1*qO (toBadPair a).2.1 else 0):=by
   intro a;obtain⟨_,q320,hcnt,_⟩:=uL a.1 _ _ a.2.1 (vF a).choose_spec.choose_spec
   rcases a.2.2.2 with ⟨k,hk1,hk2,hvk⟩
   set idx:=if(vF a).choose.2.2.1 then k.val+1 else M - 1 - k.val
   have vT:∃ j,r₀≤ j∧j≤M - r₀∧(1 :: (toBadPair a).2.1).count j<K:=⟨idx,by cases hdir:(vF a).choose.2.2.1 <;> simp only[idx,hdir,Bool.false_eq_true,ite_true,ite_false] <;> omega,by cases hdir:(vF a).choose.2.2.1 <;> simp only[idx,hdir,Bool.false_eq_true,ite_true,ite_false] <;> omega,lt_of_le_of_lt (hcnt k) hvk⟩
   rw[if_pos vT,q320]
 have q83:(∑' es:List (List {u:qi N M // u≠qi.o v₀}),if qz N vC v₀ e es≠none∧∃ k:Fin (M - 1),r₀≤ k.val+1∧k.val+1≤M - r₀∧qj es ⟨qi.i e k,fun h=>by cases h⟩<K
     then NM.qk (qi.o v₀) t es else 0) =
     ∑' a:BadEs,NM.qk (qi.o v₀) t a.1:=by
   rw[←Subtype.val_injective.tsum_eq (f:=fun es=>if qz N vC v₀ e es≠none∧∃ k:Fin (M - 1),r₀≤ k.val+1∧k.val+1≤M - r₀∧qj es ⟨qi.i e k,fun h=>by cases h⟩<K
     then NM.qk (qi.o v₀) t es else 0)]
   · congr 1;funext a;exact if_pos ⟨a.2.2.1,a.2.2.2⟩
   · intro es vA;rw[Function.mem_support] at vA
     by_cases hc:qz N vC v₀ e es≠none∧∃ k:Fin (M - 1),r₀≤ k.val+1∧k.val+1≤M - r₀∧qj es ⟨qi.i e k,fun h=>by cases h⟩<K
     · rw[if_pos hc] at vA;exact⟨⟨es,vA,hc.1,hc.2⟩,rfl⟩
     · rw[if_neg hc] at vA;exact absurd rfl vA
 calc _=∑' a:BadEs,NM.qk (qi.o v₀) t a.1:=q83
   _≤∑' a:BadEs,
         (if ∃ k,r₀≤ k∧k≤M - r₀∧(1 :: (toBadPair a).2.1).count k<K
          then outerW (toBadPair a).1.1*qO (toBadPair a).2.1 else 0):=
       tsum_le_tsum q61
   _≤∑' p:ValidCtx × {xs:List ℕ // qT M xs},
         (if ∃ k,r₀≤ k∧k≤M - r₀∧(1 :: p.2.1).count k<K
          then outerW p.1.1*qO p.2.1 else 0):=
       ENNReal.tsum_comp_le_tsum_of_injective q234 _
   _=∑' ctx:ValidCtx,outerW ctx.1 *
         ∑' xs:{xs:List ℕ // qT M xs},
           (if ∃ k,r₀≤ k∧k≤M - r₀∧(1 :: xs.1).count k<K then qO xs.1 else 0):=by
       rw[tsum_prod'];congr 1;funext ctx;rw[←ENNReal.tsum_mul_left];congr 1;funext xs;split_ifs <;> simp
   _≤∑' ctx:ValidCtx,outerW ctx.1*(ofReal (1/(M:ℝ))*B):=
       tsum_le_tsum fun ctx=>mul_le_mul_of_nonneg_left
         (kJ hM hr₀ hr₀_half uC) bot_le
   _=((∑' ctx:ValidCtx,outerW ctx.1)*ofReal (1/(M:ℝ)))*B:=by
       rw[ENNReal.tsum_mul_right,mul_assoc]
   _≤1*B:=mul_le_mul_of_nonneg_right q118 bot_le
   _=B:=one_mul B
lemma jD (N:EN V) {M:ℕ} (hM:2≤M) (v₀:V) {t:ℝ}
   {es:List (List {u:qi N M // u≠qi.o v₀})}
   (hw:(qQ N M hM).qk (qi.o v₀) t es≠0)
   (hvis:∀ x:{x:V // x≠v₀},0< qj es ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩)
   (x:{x:V // x≠v₀}) :
   ∃ p:List V,p.length≤Fintype.card V∧p.head?=some v₀∧p.getLast?=some x.1∧p.IsChain (fun a b=>∃ e:qp N,
       ((e.u=a∧e.v=b)∨(e.u=b∧e.v=a))∧qz N hM v₀ e es≠none):=by
 set NM:=qQ N M hM;let R:V→V→Prop:=fun a b=>∃ e:qp N,((e.u=a∧e.v=b)∨(e.u=b∧e.v=a))∧qz N hM v₀ e es≠none
 have q115:∀(exc:List {u:qi N M // u≠qi.o v₀}),exc∈es→(∀ e:qp N,qP N hM e (qi.o v₀) (exc.map Subtype.val++[qi.o v₀])≠none→ qz N hM v₀ e es≠none)→NM.qn (qi.o v₀) (exc.map Subtype.val++[qi.o v₀])≠0→∀ v:V,qi.o v∈(exc.map Subtype.val++[qi.o v₀]) →
       Relation.ReflTransGen R v₀ v:=by
   intro exc hexc q272 hw_exc
   have q37:∀(e:qp N) (w₁ w₂:List (qi N M)) (cur:qi N M),qP N hM e (w₁.getLastD cur) w₂≠none →
       qP N hM e cur (w₁++w₂)≠none:=by
     intro e w₁;induction w₁ with
     | nil=>intro w₂ cur h;simpa using h
     | cons u rest ih =>
       intro w₂ cur h;simp only[cons_append,getLastD_cons] at h ⊢;unfold qP;dsimp only;split_ifs <;> try exact Option.some_ne_none _
       all_goals
         have q24:=ih w₂ u h
         cases hs:qP N hM e u (rest++w₂) with
         | none=>exact absurd hs q24
         | some _=>simp
   have haux:∀(n:ℕ) (w₁ w₂:List (qi N M)) (a:V),w₂.length≤ n→ w₁++w₂=exc.map Subtype.val++[qi.o v₀]→ w₁.getLastD (qi.o v₀)=qi.o a→Relation.ReflTransGen R v₀ a→NM.qn (qi.o a) w₂≠0 →
       ∀ v:V,qi.o v∈w₂→Relation.ReflTransGen R v₀ v:=by
     intro n;induction n with
     | zero=>intro _ w₂ _ uy _ _ _ _ _ hv;cases w₂ with | nil=>simp at hv | cons _ _=>simp at uy
     | succ n ih =>
       intro w₁ w₂ a uy hcat vO ha hw₂ v hv
       cases w₂ with
       | nil=>simp at hv
       | cons u rest =>
         have pF:0<NM.qA (qi.o a) u:=by
           by_contra uR;apply hw₂;simp only[qn,qx]
           rw[ofReal_eq_zero.mpr (by linarith),zero_mul]
         have uB:0<NM.qa (qi.o a) u:=by
           unfold qA at pF;exact (div_pos_iff_of_pos_right (NM.qI _)).mp pF
         cases u with
         | o b =>
           change 0< zd N M (qi.o a) (qi.o b) at uB;simp[zd] at uB
         | i e k =>
           change 0< zd N M (qi.o a) (qi.i e k) at uB;dsimp[zd] at uB
           have q45:(e.u=a∧k.val=0)∨(e.v=a∧k.val+2=M):=by
             by_contra h;rw[if_neg h] at uB;linarith
           set dir:Bool:=decide (e.u=a∧k.val=0)
           have vU:qt e dir=a:=by
             rcases q45 with ⟨h1,h2⟩ | ⟨h1,h2⟩
             · simp[dir,h1,h2,qt]
             · have vA:¬(e.u=a∧k.val=0):=fun⟨hu,_⟩=>ne_of_lt e.lt (hu.trans h1.symm);simp[dir,vA,qt,h1]
           have uK:qi.i e k=ql N hM e dir 1:=by
             rw[zq N hM e dir le_rfl (by omega)];congr 1;apply Fin.ext
             rcases q45 with ⟨h1,h2⟩ | ⟨h1,h2⟩
             · simp[dir,h1,h2]
             · have vA:¬(e.u=a∧k.val=0):=fun⟨hu,_⟩=>ne_of_lt e.lt (hu.trans h1.symm);simp[dir,vA];omega
           have pG:qi.o v∈rest:=by
             rcases mem_cons.mp hv with h | h;cases h;exact h
           have q191:∀(l:List (qi N M)) (y:ℕ) (hy1:1≤ y) (hyM:y<M),NM.qn (ql N hM e dir y) l≠0→(∃ w0:V,qi.o w0∈l) →
               let r:=qH N hM e dir l
               ∃ seg:List (qi N M),l=seg++r.2∧seg.length≥1∧(∀ w0:V,qi.o w0∈seg→(r.1.getLast?=some M∧w0=qW e dir)∨(r.1.getLast?≠some M∧w0=qt e dir))∧((r.1.getLast?=some M∧seg.getLastD (ql N hM e dir y)=qi.o (qW e dir))∨(r.1.getLast?≠some M∧seg.getLastD (ql N hM e dir y)=qi.o (qt e dir))) ∧
                 NM.qn (seg.getLastD (ql N hM e dir y)) r.2≠0:=by
             intro l;induction l with
             | nil=>intro _ _ _ _ ⟨_,h⟩;simp at h
             | cons z zs ihz =>
               intro y hy1 hyM hwl hor
               have q422:0<NM.qA (ql N hM e dir y) z:=by
                 by_contra uR;apply hwl;simp only[qn,qx]
                 rw[ofReal_eq_zero.mpr (by linarith),zero_mul]
               rw[zL N hM e dir hy1 hyM z] at q422
               have q426:z=ql N hM e dir (y - 1)∨z=ql N hM e dir (y+1):=by
                 by_contra h;rw[if_neg h] at q422;linarith
               have q164:NM.qn z zs≠0:=fun h0=>hwl (by simp[qn,h0])
               cases z with
               | o b =>
                 rcases q426 with hL | hR
                 · have hy1':y=1:=by
                     by_contra vA;exact absurd hL.symm (qY N hM e dir (by omega) (by omega) b)
                   rw[hy1',Nat.sub_self,yo] at hL;have hb:b=qt e dir:=qi.o.inj hL
                   have vN:qH N hM e dir (qi.o b :: zs)=([0],zs):=by
                     simp[qH,hb,yM e dir]
                   refine⟨[qi.o b],by simp[vN],le_rfl,?_,?_,?_⟩
                   · intro w0 uT;simp at uT;right;exact⟨by rw[vN];simp;omega,uT.trans hb⟩
                   · right;exact⟨by rw[vN];simp;omega,by simp[hb]⟩
                   · simpa[vN] using q164
                 · have hyM':y+1=M:=by
                     by_contra vA;exact absurd hR.symm (qY N hM e dir (by omega) (by omega) b)
                   rw[hyM',yn] at hR;have hb:b=qW e dir:=qi.o.inj hR
                   have vN:qH N hM e dir (qi.o b :: zs)=([M],zs):=by
                     simp[qH,hb]
                   refine⟨[qi.o b],by simp[vN],le_rfl,?_,?_,?_⟩
                   · intro w0 uT;simp at uT;left;exact⟨by rw[vN];simp,uT.trans hb⟩
                   · left;exact⟨by rw[vN];simp,by simp[hb]⟩
                   · simpa[vN] using q164
               | i e' k' =>
                 have he':e'=e:=by
                   rcases q426 with hL | hR
                   · by_cases hy1':y=1
                     · rw[hy1',Nat.sub_self,yo] at hL;cases hL
                     · rw[zq N hM e dir (by omega) (by omega)] at hL;exact (qi.i.inj hL).1
                   · by_cases hyM':y+1=M
                     · rw[hyM',yn] at hR;cases hR
                     · rw[zq N hM e dir (by omega) (by omega)] at hR;exact (qi.i.inj hR).1
                 subst e';have hk'_lt:k'.val<M - 1:=k'.isLt;set y':ℕ:=if dir then k'.val+1 else M - 1 - k'.val
                 have hy'1:1≤ y':=by
                   dsimp[y'];cases dir
                   · simp;omega
                   · simp
                 have hy'M:y'<M:=by
                   dsimp[y'];cases dir
                   · simp;omega
                   · simp;omega
                 have q330:qi.i e k'=ql N hM e dir y':=by
                   rw[zq N hM e dir hy'1 hy'M];congr 1;apply Fin.ext;dsimp[y'];cases dir
                   · dsimp;omega
                   · simp
                 have hor':∃ w0:V,qi.o w0∈zs:=by
                   rcases hor with ⟨w0,uT⟩;rcases mem_cons.mp uT with h | h;cases h;exact⟨w0,h⟩
                 obtain⟨seg,uv,hseg_len,hseg_or,hseg_last,hrem_w⟩:=ihz y' hy'1 hy'M (q330 ▸ q164) hor'
                 have vN:qH N hM e dir (qi.i e k' :: zs) =
                     (y' :: (qH N hM e dir zs).1,(qH N hM e dir zs).2):=by
                   simp[qH,y']
                 have q49:(y' :: (qH N hM e dir zs).1).getLast?=some M ↔
                     (qH N hM e dir zs).1.getLast?=some M:=by
                   cases h1:(qH N hM e dir zs).1 with
                   | nil=>simp;omega
                   | cons _ _=>simp
                 have q628:seg≠[]:=List.ne_nil_of_length_pos (by omega)
                 refine⟨qi.i e k' :: seg,by rw[vN];dsimp only;rw[cons_append];conv_lhs=>rw[uv],by simp,?_,?_,?_⟩
                 · intro w0 uT;rcases mem_cons.mp uT with h | h;cases h
                   rw[vN];simp only[ne_eq,q49];exact hseg_or w0 h
                 · rw[vN];simp only[ne_eq,q49,getLastD_cons,q330];exact hseg_last
                 · rw[vN,getLastD_cons,q330];exact hrem_w
           have pn:∀(l₁:List (qi N M)) (u0:qi N M) (s:List (qi N M)) (d0:qi N M),
               (l₁++u0 :: s).getLastD d0=s.getLastD u0:=by
             intro l₁;induction l₁ with
             | nil=>intro u0 s d0;rw[nil_append,getLastD_cons]
             | cons z zs ihz=>intro u0 s d0;rw[cons_append,getLastD_cons,ihz]
           have vZ:NM.qn (ql N hM e dir 1) rest≠0:=by
             rw[←uK];exact fun h0=>hw₂ (by simp[qn,h0])
           obtain⟨seg,uv,hseg_len,hseg_or,hseg_last,hrem_w⟩:=q191 rest 1 le_rfl (by omega) vZ ⟨v,pG⟩
           set r:=qH N hM e dir rest
           rcases hseg_last with ⟨q227,hlast_seg⟩ | ⟨hM_miss,hlast_seg⟩
           ·
             have q593:qP N hM e (qi.o a) (qi.i e k :: rest)≠none:=by
               unfold qP;have hM_hit':(qH N hM e dir rest).1.getLast?=some M:=q227
               cases hdir_eq:dir
               · rw[hdir_eq] at vU uK hM_hit'
                 have hne1:¬((qi.o a:qi N M)=qi.o e.u∧qi.i e k=ql N hM e true 1):=by
                   rintro⟨h1,_⟩;exact ne_of_lt e.lt ((qi.o.inj h1).symm.trans vU.symm)
                 have ha_v:a=e.v:=by simpa[qt] using vU.symm
                 rw[if_neg hne1,if_pos ⟨congrArg qi.o ha_v,uK⟩];dsimp only;rw[if_pos hM_hit'];exact Option.some_ne_none _
               · rw[hdir_eq] at vU uK hM_hit'
                 have ha_u:a=e.u:=by simpa[qt] using vU.symm
                 rw[if_pos ⟨congrArg qi.o ha_u,uK⟩];dsimp only;rw[if_pos hM_hit'];exact Option.some_ne_none _
             have q393:qP N hM e (qi.o v₀) (exc.map Subtype.val++[qi.o v₀])≠none:=by
               rw[←hcat];exact q37 e w₁ (qi.i e k :: rest) (qi.o v₀) (by rwa [vO])
             have hRab:R a (qW e dir):=by
               refine⟨e,?_,q272 e q393⟩
               cases hdir_eq:dir
               · rw[hdir_eq] at vU;simp only[qt,qW,Bool.false_eq_true,ite_false] at vU ⊢;exact Or.inr ⟨trivial,vU⟩
               · rw[hdir_eq] at vU;simp only[qt,qW,ite_true] at vU ⊢;exact Or.inl ⟨vU,trivial⟩
             have q93:Relation.ReflTransGen R v₀ (qW e dir):=ha.tail hRab;rw[uv] at pG
             rcases mem_append.mp pG with hv1 | hv2
             · rcases hseg_or v hv1 with ⟨_,rfl⟩ | ⟨q19,_⟩
               · exact q93
               · exact absurd q227 q19
             · refine ih (w₁++(qi.i e k :: seg)) r.2 (qW e dir)
                 (by have hlen':rest.length=seg.length+r.2.length:=by rw[uv,length_append]
                     simp only[length_cons] at uy;omega)
                 (by rw[←hcat,uv];simp[append_assoc])
                 (by rw[pn,uK,hlast_seg])
                 q93 (by rwa [←hlast_seg]) v hv2
           ·
             rw[uv] at pG
             rcases mem_append.mp pG with hv1 | hv2
             · rcases hseg_or v hv1 with ⟨hhit,_⟩ | ⟨_,rfl⟩
               · exact absurd hhit hM_miss
               · rwa [vU]
             · refine ih (w₁++(qi.i e k :: seg)) r.2 a
                 (by have hlen':rest.length=seg.length+r.2.length:=by rw[uv,length_append]
                     simp only[length_cons] at uy;omega)
                 (by rw[←hcat,uv];simp[append_assoc])
                 (by rw[pn,uK,hlast_seg,vU])
                 ha (by rwa [←vU,←hlast_seg]) v hv2
   exact haux (exc.map Subtype.val++[qi.o v₀]).length [] _ v₀ le_rfl rfl rfl
     Relation.ReflTransGen.refl hw_exc
 have q326:Relation.ReflTransGen R v₀ x.1:=by
   have hex:∃ exc∈es,⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩∈exc:=by
     by_contra hnone;push Not at hnone
     have h0:qj es ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩=0:=by
       unfold qj
       exact List.sum_eq_zero fun n hn=>by
         rcases mem_map.mp hn with ⟨exc,hexc,rfl⟩
         exact List.count_eq_zero.mpr (hnone exc hexc)
     have:=hvis x;omega
   rcases hex with ⟨exc,hexc,q34⟩
   have q272:∀ e:qp N,qP N hM e (qi.o v₀) (exc.map Subtype.val++[qi.o v₀])≠none →
       qz N hM v₀ e es≠none:=by
     intro e hsp
     have haux:∀ l:List (List {u:qi N M // u≠qi.o v₀}),exc∈l →
         qz N hM v₀ e l≠none:=by
       intro l;induction l with
       | nil=>intro h;simp at h
       | cons a as ihas =>
         intro hm;unfold qz
         cases hs:qP N hM e (qi.o v₀) (a.map Subtype.val++[qi.o v₀]) with
         | some _=>exact Option.some_ne_none _
         | none =>
           rcases mem_cons.mp hm with rfl | hm'
           · exact absurd hs hsp
           · cases hs2:qz N hM v₀ e as with
             | none=>exact absurd hs2 (ihas hm')
             | some _=>simp
     exact haux es hexc
   have q454:NM.qn (qi.o v₀) (exc.map Subtype.val++[qi.o v₀])≠0:=by
     have pY:exc≠[]:=fun h0=>by simp[h0] at q34
     rw[←NM.zn (qi.o v₀) exc pY];intro h0;apply hw;unfold qk;have:(es.map (NM.qq (qi.o v₀))).prod=0:=List.prod_eq_zero (mem_map.mpr ⟨exc,hexc,h0⟩);rw[this,mul_zero]
   exact q115 exc hexc q272 q454 x.1 (mem_append_left _ (mem_map.mpr ⟨_,q34,rfl⟩))
 have q189:∀ y:V,Relation.ReflTransGen R v₀ y →
     ∃ p:List V,p.Nodup∧p.head?=some v₀∧p.getLast?=some y∧p.IsChain R:=by
   intro y hy
   induction hy with
   | refl=>exact⟨[v₀],List.nodup_singleton v₀,rfl,rfl,List.isChain_singleton v₀⟩
   | @tail b c _ hbc ih =>
     rcases ih with ⟨p,hnd,hhd,uz,hch⟩
     by_cases hc:c∈p
     ·
       obtain⟨l₁,l₂,rfl⟩:=List.append_of_mem hc
       refine⟨l₁++[c],?_,?_,by simp,?_⟩
       · exact hnd.sublist (List.Sublist.append_left (List.cons_sublist_cons.mpr (List.nil_sublist _)) l₁)
       · cases l₁ with
         | nil=>simpa using hhd
         | cons _ _=>simpa using hhd
       · have h1:(l₁++[c])++l₂=l₁++c :: l₂:=by simp
         rw[←h1] at hch;exact (isChain_append.mp hch).1
     · refine⟨p++[c],List.nodup_append.mpr ⟨hnd,List.nodup_singleton c,fun a ha b hb heq=>hc (by rw[←List.mem_singleton.mp hb,←heq];exact ha)⟩,?_,by simp,?_⟩
       · cases p with | nil=>simp at hhd | cons _ _=>simpa using hhd
       · exact isChain_append.mpr ⟨hch,List.isChain_singleton c,fun a ha d hd=>by
           rw[uz] at ha;simp at ha hd;rw[←ha,←hd];exact hbc⟩
 obtain⟨p,hnd,hhd,uz,hch⟩:=q189 x.1 q326;exact⟨p,hnd.length_le_card,hhd,uz,hch⟩
lemma wi (m:ℕ) {c a:ℝ} (hc:0< c) (ha:0< a) :
   qC m c (Ici a)≤ ofReal (exp (-(c*a)/2)*(2:ℝ)^m):=by
 cases m with
 | zero =>
   simp only[qC,Measure.dirac_apply' _ measurableSet_Ici,Set.indicator,mem_Ici,not_le.mpr ha,ite_false];exact bot_le
 | succ k =>
   unfold qC
   have uI:Measurable (fun x:ℝ=>if 0< x then
       ofReal (c^(k+1)*(x^k/(k.factorial:ℝ)*exp (-c*x))) else 0):=
     Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) measurable_const
   rw[withDensity_apply _ measurableSet_Ici]
   have uR:(∫⁻ x in Ici a,if 0< x then
         ofReal (c^(k+1)*(x^k/(k.factorial:ℝ)*exp (-c*x))) else 0) ≤
       ofReal (exp (-(c*a)/2)*c^(k+1)) *
         ∫⁻ x in Ioi (0:ℝ),ofReal (x^k/(k.factorial:ℝ)*exp (-(c/2)*x)):=by
     rw[←lintegral_const_mul _ (by fun_prop)]
     calc _≤∫⁻ x in Ici a,ofReal (exp (-(c*a)/2)*c^(k+1)) *
             ofReal (x^k/(k.factorial:ℝ)*exp (-(c/2)*x)):=by
           refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun x hx=>?_)
           have hax:a≤ x:=hx;have q606:0< x:=lt_of_lt_of_le ha hax
           rw[if_pos q606,←ofReal_mul (by positivity)]
           refine ofReal_le_ofReal ?_
           have pJ:exp (-c*x)≤ exp (-(c*a)/2)*exp (-(c/2)*x):=by
             rw[←exp_add];exact exp_le_exp.mpr (by nlinarith)
           have q545:0≤ c^(k+1)*(x^k/(k.factorial:ℝ)):=by positivity
           calc c^(k+1)*(x^k/(k.factorial:ℝ)*exp (-c*x))
               = (c^(k+1)*(x^k/(k.factorial:ℝ)))*exp (-c*x):=by ring
             _≤(c^(k+1)*(x^k/(k.factorial:ℝ)))*(exp (-(c*a)/2)*exp (-(c/2)*x)):=
                 mul_le_mul_of_nonneg_left pJ q545
             _=_:=by ring
       _≤_:=lintegral_mono_set (fun x hx=>lt_of_lt_of_le ha hx)
   refine le_trans uR ?_
   rw[yk (by positivity:0< c/2) k,←ofReal_mul (by positivity)]
   refine ofReal_le_ofReal (le_of_eq ?_)
   have pl:c^(k+1)*((c/2)⁻¹)^(k+1)=(2:ℝ)^(k+1):=by
     rw[←mul_pow];congr 1;field_simp[hc.ne']
   calc exp (-(c*a)/2)*c^(k+1)*((c/2)⁻¹)^(k+1)
       = exp (-(c*a)/2)*(c^(k+1)*((c/2)⁻¹)^(k+1)):=by ring
     _=exp (-(c*a)/2)*(2:ℝ)^(k+1):=by rw[pl]
def zB (N:EN V) {M:ℕ} (_hM:2≤M) (v₀:V) (a:ℝ) :
  Set ({u:qi N M // u≠qi.o v₀}→ℝ):=
 {z | ∀ x:{x:V // x≠v₀},∃ p:List V,p.length≤Fintype.card V∧p.head?=some v₀∧p.getLast?=some x.1∧(∀ v∈p,∀ hv:v≠v₀,a≤ z ⟨qi.o v,fun h=>hv (qi.o.inj h)⟩)∧p.IsChain (fun u w=>∃ e:qp N,((e.u=u∧e.v=w)∨(e.u=w∧e.v=u))∧∀ k:Fin (M - 1),a≤ z ⟨qi.i e k,fun h=>by cases h⟩)}
lemma jR (N:EN V) {M:ℕ} (hM:2≤M) (v₀:V) (a:ℝ)
  {z₁ z₂:{u:qi N M // u≠qi.o v₀}→ℝ}
  (hz₁:z₁∈zB N hM v₀ a) (uR:∀ u,z₁ u≤ z₂ u) :
  z₂∈zB N hM v₀ a:=by
 intro x;obtain⟨p,uy,hhd,uz,horig,hch⟩:=hz₁ x;exact⟨p,uy,hhd,uz,fun v hv vA=>le_trans (horig v hv vA) (uR _),hch.imp fun _ _ ⟨e,he,hk⟩=>⟨e,he,fun k=>le_trans (hk k) (uR _)⟩⟩
lemma wb (N:EN V) {M:ℕ} (hM:2≤M) (v₀:V) (a:ℝ) :
  MeasurableSet (zB N hM v₀ a):=by
 have heq:zB N hM v₀ a=⋂ x:{x:V // x≠v₀},⋃ p:List V,
    {z | p.length≤Fintype.card V∧p.head?=some v₀∧p.getLast?=some x.1∧(∀ v∈p,∀ hv:v≠v₀,a≤ z ⟨qi.o v,fun h=>hv (qi.o.inj h)⟩)∧p.IsChain (fun u w=>∃ e:qp N,((e.u=u∧e.v=w)∨(e.u=w∧e.v=u)) ∧
      ∀ k:Fin (M - 1),a≤ z ⟨qi.i e k,fun h=>by cases h⟩)}:=by
  ext z;simp[zB]
 rw[heq];refine MeasurableSet.iInter fun x=>MeasurableSet.iUnion fun p=>?_
 let Rz:({u:qi N M // u≠qi.o v₀}→ℝ)→V→V→Prop:=fun z u w=>∃ e:qp N,((e.u=u∧e.v=w)∨(e.u=w∧e.v=u))∧∀ k:Fin (M - 1),a≤ z ⟨qi.i e k,fun h=>by cases h⟩
 have q110:∀ l:List V,MeasurableSet {z:{u:qi N M // u≠qi.o v₀}→ℝ |
   l.IsChain (Rz z)}:=by
  intro l;induction l with
  | nil=>simp
  | cons u rest ih =>
   cases rest with
   | nil=>simp
   | cons w ws =>
    have vD:{z:{u:qi N M // u≠qi.o v₀}→ℝ | (u :: w :: ws).IsChain (Rz z)}=(⋃ e:qp N,
       {z | ((e.u=u∧e.v=w)∨(e.u=w∧e.v=u))∧∀ k:Fin (M - 1),a≤ z ⟨qi.i e k,fun h=>by cases h⟩}) ∩
      {z | (w :: ws).IsChain (Rz z)}:=by
     ext z;simp[isChain_cons_cons,Rz]
    rw[vD];refine MeasurableSet.inter (MeasurableSet.iUnion fun e=>?_) ih
    by_cases he:(e.u=u∧e.v=w)∨(e.u=w∧e.v=u)
    ·have hs:{z:{u:qi N M // u≠qi.o v₀}→ℝ |
       ((e.u=u∧e.v=w)∨(e.u=w∧e.v=u)) ∧
       ∀ k:Fin (M - 1),a≤ z ⟨qi.i e k,fun h=>by cases h⟩} =
       ⋂ k:Fin (M - 1),(fun z=>z ⟨qi.i e k,fun h=>by cases h⟩) ⁻¹' Ici a:=by
      ext z;simp[he]
     rw[hs];exact MeasurableSet.iInter fun k=>measurableSet_Ici.preimage (measurable_pi_apply _)
    ·have hs:{z:{u:qi N M // u≠qi.o v₀}→ℝ |
       ((e.u=u∧e.v=w)∨(e.u=w∧e.v=u)) ∧
       ∀ k:Fin (M - 1),a≤ z ⟨qi.i e k,fun h=>by cases h⟩}=∅:=by
      ext z;simp[he]
     rw[hs];exact MeasurableSet.empty
 by_cases q414:p.length≤Fintype.card V∧p.head?=some v₀∧p.getLast?=some x.1
 ·have vE:{z:{u:qi N M // u≠qi.o v₀}→ℝ |
    p.length≤Fintype.card V∧p.head?=some v₀∧p.getLast?=some x.1∧(∀ v∈p,∀ hv:v≠v₀,a≤ z ⟨qi.o v,fun h=>hv (qi.o.inj h)⟩)∧p.IsChain (Rz z)} =
    (⋂ (v:{v:V // v≠v₀}),if v.1∈p then
      (fun z=>z ⟨qi.o v.1,fun h=>v.2 (qi.o.inj h)⟩) ⁻¹' Ici a else Set.univ) ∩
    {z | p.IsChain (Rz z)}:=by
   ext z;simp only[mem_ofPred_eq,Set.mem_inter_iff,Set.mem_iInter,q414,true_and];constructor
   ·rintro⟨h1,h2⟩;refine⟨fun v=>?_,h2⟩;split_ifs with hv;exact h1 v.1 hv v.2;trivial
   ·rintro⟨h1,h2⟩;refine⟨fun v hv vA=>?_,h2⟩;have:=h1 ⟨v,vA⟩;simpa[hv] using this
  rw[vE];refine MeasurableSet.inter (MeasurableSet.iInter fun v=>?_) (q110 p);split_ifs
  ·exact measurableSet_Ici.preimage (measurable_pi_apply _)
  ·exact MeasurableSet.univ
 ·have hemp:{z:{u:qi N M // u≠qi.o v₀}→ℝ |
    p.length≤Fintype.card V∧p.head?=some v₀∧p.getLast?=some x.1∧(∀ v∈p,∀ hv:v≠v₀,a≤ z ⟨qi.o v,fun h=>hv (qi.o.inj h)⟩) ∧
     p.IsChain (Rz z)}=∅:=by
   ext z;simp only[mem_ofPred_eq,Set.mem_empty_iff_false,iff_false];rintro⟨h1,h2,h3,_⟩;exact q414 ⟨h1,h2,h3⟩
  rw[hemp];exact MeasurableSet.empty
lemma ji (N:EN V) {M:ℕ} (hM:2≤M) (v₀:V)
  {t a:ℝ} (_ht:0< t) (ha:0< a) (hat:a≤ t)
  {η:{u:qi N M // u≠qi.o v₀}→ℝ}
  (hB:(fun u=>(1/2:ℝ)*(η u+sqrt (2*t))^2)∈zB N hM v₀ a)
  (q413:∀(e:qp N) (i:Fin M),
   |qo (qi.o v₀) η (ql N hM e true i.val) -
    qo (qi.o v₀) η (ql N hM e true (i.val+1))|< sqrt (2*a)) :
  ∀ x:{x:V // x≠v₀},-sqrt (2*t)< qJ N M v₀ η x:=by
 set s:=sqrt (2*a);set s0:=sqrt (2*t)
 have q490:0< s:=sqrt_pos.mpr (by positivity)
 have q418:s≤ s0:=sqrt_le_sqrt (by linarith)
 have vD:∀(u w:qi N M),s≤ qo (qi.o v₀) η u+s0 →
   |qo (qi.o v₀) η u - qo (qi.o v₀) η w|< s →
   (∀ hw:w≠qi.o v₀,a≤(1/2:ℝ)*(η ⟨w,hw⟩+s0)^2) →
   s≤ qo (qi.o v₀) η w+s0:=by
  intro u w hu q14 hw_sq
  by_cases hw:w=qi.o v₀
  ·subst hw;simp[qo,q418]
  ·have q506:qo (qi.o v₀) η w=η ⟨w,hw⟩:=by simp[qo,dif_neg hw]
   have q479:0< qo (qi.o v₀) η w+s0:=by
    have:=(abs_lt.mp q14).2;linarith
   have pv:s^2≤(qo (qi.o v₀) η w+s0)^2:=by
    rw[sq_sqrt (by positivity),q506];linarith [hw_sq hw]
   have habs:s≤ |qo (qi.o v₀) η w+s0| := by
    rw[←sqrt_sq q490.le,←Real.sqrt_sq_eq_abs];exact sqrt_le_sqrt pv
   rwa [abs_of_pos q479] at habs
 have q101:∀(e:qp N) (dir:Bool),s≤ qo (qi.o v₀) η (qi.o (qt e dir))+s0→(∀ k:Fin (M - 1),a≤(1/2:ℝ)*(η ⟨qi.i e k,fun h=>by cases h⟩+s0)^2)→(∀ vA:qW e dir≠v₀,a≤(1/2:ℝ)*(η ⟨qi.o (qW e dir),fun h=>vA (qi.o.inj h)⟩+s0)^2) →
   s≤ qo (qi.o v₀) η (qi.o (qW e dir))+s0:=by
  intro e dir hstart ue hend
  have q583:∀ r:ℕ,r≤M→ s≤ qo (qi.o v₀) η (ql N hM e dir r)+s0:=by
   intro r;induction r with
   | zero=>intro _;rw[yo];exact hstart
   | succ r ih =>
    intro hr
    refine vD (ql N hM e dir r) (ql N hM e dir (r+1)) (ih (by omega)) ?_ ?_
    ·cases dir
     ·
      have h1:ql N hM e false r=ql N hM e true (M - r - 1+1):=by
       rw[show M - r - 1+1=M - r by omega]
       unfold ql
       by_cases hr0:r=0
       ·subst hr0;simp[show M≠0 by omega,qt,qW]
       ·rw[dif_neg hr0,dif_pos (by omega),dif_neg (by omega),dif_pos (by omega)]
        congr 1;apply Fin.ext;dsimp;omega
      have h2:ql N hM e false (r+1)=ql N hM e true (M - r - 1):=by
       unfold ql
       by_cases hrM:r+1=M
       ·rw[dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)];simp[qt,qW]
       ·rw[dif_neg (by omega),dif_pos (by omega),dif_neg (by omega),dif_pos (by omega)]
        congr 1;apply Fin.ext;dsimp;omega
      rw[h1,h2,abs_sub_comm];exact q413 e ⟨M - r - 1,by omega⟩
     ·exact q413 e ⟨r,by omega⟩
    ·intro hw
     by_cases hrM:r+1=M
     ·have heq:ql N hM e dir (r+1)=qi.o (qW e dir):=by rw[hrM,yn]
      have vA:qW e dir≠v₀:=fun h=>hw (heq.trans (congrArg qi.o h))
      have vK:(⟨ql N hM e dir (r+1),hw⟩:{u:qi N M // u≠qi.o v₀}) =
        ⟨qi.o (qW e dir),fun h=>vA (qi.o.inj h)⟩:=ext heq
      rw[vK];exact hend vA
     ·have heq:=zq N hM e dir (by omega:1≤ r+1) (by omega:r+1<M)
      set k:Fin (M - 1):=⟨if dir then r+1 - 1 else M - 1 - (r+1),by cases dir <;> dsimp <;> omega⟩
      have vK:(⟨ql N hM e dir (r+1),hw⟩:{u:qi N M // u≠qi.o v₀}) =
        ⟨qi.i e k,fun h=>by cases h⟩:=ext heq
      rw[vK];exact ue k
  simpa[yn] using q583 M le_rfl
 intro x;obtain⟨p,_,hhd,uz,horig,hch⟩:=hB x
 have q163:∀(l:List V) (u:V),l.head?=some u→ s≤ qo (qi.o v₀) η (qi.o u)+s0→(∀ v∈l,∀ hv:v≠v₀,a≤(1/2:ℝ)*(η ⟨qi.o v,fun h=>hv (qi.o.inj h)⟩+s0)^2)→ l.IsChain (fun u w=>∃ e:qp N,((e.u=u∧e.v=w)∨(e.u=w∧e.v=u))∧∀ k:Fin (M - 1),a≤(1/2:ℝ)*(η ⟨qi.i e k,fun h=>by cases h⟩+s0)^2) →
   ∀ y:V,l.getLast?=some y→ s≤ qo (qi.o v₀) η (qi.o y)+s0:=by
  intro l;induction l with
  | nil=>intro _ h;simp at h
  | cons u rest ih =>
   intro u0 hhd' hu0 hmem' hch' y hlt';simp only[List.head?_cons,Option.some.injEq] at hhd';subst hhd'
   cases rest with
   | nil=>simp at hlt';subst hlt';exact hu0
   | cons w ws =>
    obtain⟨⟨e,q247,hkin⟩,hch_w⟩:=isChain_cons_cons.mp hch'
    have q321:s≤ qo (qi.o v₀) η (qi.o w)+s0:=by
     rcases q247 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     ·exact q101 e true hu0 hkin (fun vA=>hmem' e.v (by simp) vA)
     ·exact q101 e false hu0 hkin (fun vA=>hmem' e.u (by simp) vA)
    exact ih w rfl q321 (fun z hz=>hmem' z (by simp[hz])) hch_w y (by simpa using hlt')
 have hx_s:s≤ qo (qi.o v₀) η (qi.o x.1)+s0:=q163 p v₀ hhd (by simpa[qo] using q418) horig hch x.1 uz
 have q507:qo (qi.o v₀) η (qi.o x.1)=qJ N M v₀ η x:=by
  have vA:(qi.o x.1:qi N M)≠qi.o v₀:=fun h=>x.2 (qi.o.inj h);simp[qo,vA,qJ]
 rw[q507] at hx_s;linarith
private lemma yS (k:ℕ) :
  Tendsto (fun M:ℕ=>(log (M:ℝ))^k/(M:ℝ)) atTop (nhds 0):=by
 have h1:Tendsto (fun x:ℝ=>(log x)^k/x) atTop (nhds 0):=by
  cases k with
  | zero =>
   simp only[pow_zero];exact tendsto_const_nhds.div_atTop tendsto_id
  | succ k' =>
   set p:ℝ:=1/((k'+1:ℕ):ℝ)
   have hp:0< p:=by positivity
   have h:=(isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.pow (k'+1);rw[zero_pow (Nat.succ_ne_zero k')] at h;refine squeeze_zero' ?_ ?_ h
   ·filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact div_nonneg (pow_nonneg (log_nonneg hx) _) (by linarith)
   ·filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    rw[div_pow,←Real.rpow_natCast (x^p),←Real.rpow_mul (by linarith)]
    have q578:p*((k'+1:ℕ):ℝ)=1:=by dsimp[p];field_simp
    rw[q578,Real.rpow_one]
 exact h1.comp tendsto_natCast_atTop_atTop
private lemma yD {c:ℝ} (hc:0< c):Tendsto (fun M:ℕ=>(M:ℝ)*exp (-c*(log (M:ℝ))^2))
     atTop (nhds 0):=by
 have q17:Tendsto (fun M:ℕ=>(1:ℝ)/(M:ℝ)) atTop (nhds 0):=tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
 refine squeeze_zero' (Eventually.of_forall fun M=>by positivity) ?_ q17
 have pc:Tendsto (fun M:ℕ=>log (M:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 filter_upwards [pc.eventually_ge_atTop (2/c),eventually_ge_atTop 2] with M hL vC
 have vG:(0:ℝ)<(M:ℝ):=by positivity
 have q5:0< log (M:ℝ):=log_pos (by exact_mod_cast (by omega:1<M))
 have pv:2*log (M:ℝ)≤ c*(log (M:ℝ))^2:=by
   have h2:2≤ c*log (M:ℝ):=(div_le_iff₀ hc).mp hL |>.trans_eq (mul_comm _ _)
   nlinarith
 have pJ:exp (-c*(log (M:ℝ))^2)≤ exp (-(2*log (M:ℝ))):=exp_le_exp.mpr (by linarith)
 have q556:exp (-(2*log (M:ℝ)))=((M:ℝ)^2)⁻¹:=by
   rw[exp_neg,show 2*log (M:ℝ)=log ((M:ℝ)^2) by rw[log_pow];ring,exp_log (pow_pos vG 2)]
 calc (M:ℝ)*exp (-c*(log (M:ℝ))^2)
     ≤ (M:ℝ)*((M:ℝ)^2)⁻¹:=by
       rw[←q556];exact mul_le_mul_of_nonneg_left pJ vG.le
   _=1/(M:ℝ):=by field_simp
private lemma vf {c:ℝ} (hc:0< c) :
  Tendsto (fun M:ℕ=>exp (-c*(M:ℝ))) atTop (nhds 0):=by
 have h1:Tendsto (fun M:ℕ=>-c*(M:ℝ)) atTop Filter.atBot:=by
  have:=Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_natCast_atTop_atTop;simpa[neg_mul] using this
 exact Real.tendsto_exp_atBot.comp h1
open scoped Classical in
private lemma wz (N:EN V) (v₀:V) {t ε:ℝ} (ht:0< t) (hε:0<ε) (M:ℕ) (hM6:6≤M) (hr1:1≤ floor ((M:ℝ)/(log (M:ℝ))^3)) (q75:floor ((M:ℝ)/(log (M:ℝ))^3)≤(M+1)/2) (hrhi:(floor ((M:ℝ)/(log (M:ℝ))^3):ℝ)≤(M:ℝ)/(log (M:ℝ))^3) (hDx:∀ x:{x:V // x≠v₀},1≤ floor (ε/4*(M:ℝ)*N.qg x.1)∧(ε/8)*(M:ℝ)*N.qg x.1≤(floor (ε/4*(M:ℝ)*N.qg x.1):ℝ)) (uC:∀ e:qp N,qh (ceil (8*N.qa e.u e.v*(log (M:ℝ))^2)+1)< log ((floor ((M:ℝ)/(log (M:ℝ))^3)+1:ℕ):ℝ)) (q178:∀ e:qp N,(ε*N.qa e.u e.v/16)*(log (M:ℝ))^3 - (ceil (8*N.qa e.u e.v*(log (M:ℝ))^2)+1:ℕ)≥N.qa e.u e.v*(log (M:ℝ))^2∧(t*N.qa e.u e.v/2)*(log (M:ℝ))^3 - (ceil (8*N.qa e.u e.v*(log (M:ℝ))^2)+1:ℕ)≥N.qa e.u e.v*(log (M:ℝ))^2) (q92:(log (M:ℝ))^2/(M:ℝ)<ε) (hL1:1≤ log (M:ℝ)):((qQ N M (by omega)).qr (qi.o v₀) t ({ℓ | ∀ x:{x:V // x≠v₀},ε≤ qJ N M v₀ ℓ x} \ zB N (by omega) v₀ ((log (M:ℝ))^2/(M:ℝ)))).toReal≤(∑ x:{x:V // x≠v₀},exp (-(ε*N.qg x.1/4)*(M:ℝ)))+(∑ e:qp N,(2:ℝ)*((M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2)))+(∑ e:qp N,if log ((floor ((M:ℝ)/(log (M:ℝ))^3)+1:ℕ):ℝ)> qh (ceil (8*N.qa e.u e.v*(log (M:ℝ))^2)+1) then 2*(2+log ((M:ℝ)/(floor ((M:ℝ)/(log (M:ℝ))^3):ℝ)))/(log ((floor ((M:ℝ)/(log (M:ℝ))^3)+1:ℕ):ℝ) - qh (ceil (8*N.qa e.u e.v*(log (M:ℝ))^2)+1)) else 1) +
     (∑ e:qp N,(M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=by
 let aM:ℕ→ℝ:=fun M=>(log (M:ℝ))^2/(M:ℝ);let r0:ℕ→ℕ:=fun M=>floor ((M:ℝ)/(log (M:ℝ))^3);let Ke:qp N→ℕ→ℕ:=fun e M=>ceil (8*N.qa e.u e.v*(log (M:ℝ))^2)+1;let Dx:{x:V // x≠v₀}→ℕ→ℕ:=fun x M=>floor (ε/4*(M:ℝ)*N.qg x.1);let b1:ℕ→ℝ:=fun M=>∑ x:{x:V // x≠v₀},exp (-(ε*N.qg x.1/4)*(M:ℝ));let b2:ℕ→ℝ:=fun M=>∑ e:qp N,(2:ℝ)*((M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2))
 let b3:ℕ→ℝ:=fun M=>∑ e:qp N,if log ((r0 M+1:ℕ):ℝ)> qh (Ke e M) then
     2*(2+log ((M:ℝ)/(r0 M:ℝ)))/(log ((r0 M+1:ℕ):ℝ) - qh (Ke e M))
   else 1
 let b4:ℕ→ℝ:=fun M=>∑ e:qp N,(M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2);have hr1':1≤ r0 M:=hr1;have hrhalf':r0 M≤(M+1)/2:=q75;have hDx':∀ x:{x:V // x≠v₀},1≤Dx x M∧(ε/8)*(M:ℝ)*N.qg x.1≤(Dx x M:ℝ):=hDx
 have vC:2≤M:=by omega
 set NM:=qQ N M vC
 set S_bad:Set ({u:qi N M // u≠qi.o v₀}→ℝ):=
   {ℓ | ∀ x:{x:V // x≠v₀},ε≤ qJ N M v₀ ℓ x} \
     zB N vC v₀ (aM M)
 have q340:MeasurableSet S_bad:=by
   have h1:MeasurableSet {ℓ:{u:qi N M // u≠qi.o v₀}→ℝ |
       ∀ x:{x:V // x≠v₀},ε≤ qJ N M v₀ ℓ x}:=by
     have heq:{ℓ:{u:qi N M // u≠qi.o v₀}→ℝ |
         ∀ x:{x:V // x≠v₀},ε≤ qJ N M v₀ ℓ x} =
         ⋂ x:{x:V // x≠v₀},(fun ℓ=>ℓ ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩) ⁻¹' Ici ε:=by
       ext ℓ;simp[qJ]
     rw[heq];exact MeasurableSet.iInter fun _=>measurableSet_Ici.preimage (measurable_pi_apply _)
   exact h1.diff (wb N vC v₀ (aM M))
 have uG:(2:ℝ)≤ exp 1:=by linarith [add_one_le_exp (1:ℝ)]
 have vG:(0:ℝ)<(M:ℝ):=by positivity
 have q18:NM.qr (qi.o v₀) t S_bad ≤
     ofReal (b1 M+b2 M+b3 M+b4 M):=by
   unfold qr;rw[sum_apply _ q340];let T1:List (List {u:qi N M // u≠qi.o v₀})→E0:=fun _=>∑ x:{x:V // x≠v₀},ofReal (exp (-(ε*N.qg x.1/4)*(M:ℝ)))
   let T2':List (List {u:qi N M // u≠qi.o v₀})→E0:=fun es=>∑ e:qp N,∑ dir:Bool,∑ d:Fin (r0 M),if(∀ x:{x:V // x≠v₀},Dx x M≤ qj es ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩)∧qj es ⟨ql N vC e dir (d.val+1),qY N vC e dir
             (by omega) (by have:=d.isLt;omega) v₀⟩<Ke e M
       then (1:E0) else 0
   let T3:List (List {u:qi N M // u≠qi.o v₀})→E0:=fun es=>∑ e:qp N,if qz N vC v₀ e es≠none∧∃ k:Fin (M - 1),r0 M≤ k.val+1∧k.val+1≤M - r0 M∧qj es ⟨qi.i e k,fun h=>by cases h⟩<Ke e M
       then (1:E0) else 0
   let T4:List (List {u:qi N M // u≠qi.o v₀})→E0:=fun _=>∑ e:qp N,ofReal ((M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2))
   have hpt:∀ es:List (List {u:qi N M // u≠qi.o v₀}),(NM.qk (qi.o v₀) t es •
         Measure.pi (fun u:{u:qi N M // u≠qi.o v₀}=>qC (qj es u) (NM.qg u.1))) S_bad ≤
       NM.qk (qi.o v₀) t es*(T1 es+T2' es+T3 es+T4 es):=by
     intro es;rw[Measure.smul_apply,smul_eq_mul]
     by_cases hw:NM.qk (qi.o v₀) t es=0
     · rw[hw,zero_mul,zero_mul]
     refine mul_le_mul_of_nonneg_left ?_ bot_le;set μes:=Measure.pi (fun u:{u:qi N M // u≠qi.o v₀}=>qC (qj es u) (NM.qg u.1))
     have q626:∀ u:{u:qi N M // u≠qi.o v₀},
         IsProbabilityMeasure (qC (qj es u) (NM.qg u.1)):=
       fun u=>zp _ (NM.qI u.1)
     have q581:IsProbabilityMeasure μes:=inferInstance
     by_cases uD:∃ x:{x:V // x≠v₀},qj es ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩<Dx x M
     ·
       obtain⟨x,hx⟩:=uD;set ux:{u:qi N M // u≠qi.o v₀}:=⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩;have vK:S_bad⊆(fun ℓ=>ℓ ux) ⁻¹' Ici ε:=fun ℓ hℓ=>hℓ.1 x
       have hpi:μes ((fun ℓ=>ℓ ux) ⁻¹' Ici ε) =
           qC (qj es ux) (NM.qg ux.1) (Ici ε):=by
         have:=measurePreserving_eval
           (fun u:{u:qi N M // u≠qi.o v₀}=>qC (qj es u) (NM.qg u.1)) ux
         exact this.measure_preimage measurableSet_Ici.nullMeasurableSet
       have up:NM.qg ux.1=(M:ℝ)*N.qg x.1:=N.yY vC x.1;have hbd:=wi (qj es ux) (NM.qI ux.1) hε
       have q169:exp (-(NM.qg ux.1*ε)/2)*(2:ℝ)^qj es ux ≤
           exp (-(ε*N.qg x.1/4)*(M:ℝ)):=by
         have q275:(qj es ux:ℝ)≤ε/4*(M:ℝ)*N.qg x.1:=by
           have h1:(qj es ux:ℝ)≤(Dx x M:ℝ):=by exact_mod_cast hx.le
           exact h1.trans (floor_le (by have:=N.qI x.1;positivity))
         have uQ:(2:ℝ)^qj es ux≤ exp (qj es ux:ℝ):=by
           calc (2:ℝ)^qj es ux≤(exp 1)^qj es ux:=
                 pow_le_pow_left₀ (by norm_num) uG _
             _=exp (qj es ux:ℝ):=by rw[←exp_nat_mul,mul_one]
         calc exp (-(NM.qg ux.1*ε)/2)*(2:ℝ)^qj es ux
             ≤ exp (-(NM.qg ux.1*ε)/2)*exp (qj es ux:ℝ):=mul_le_mul_of_nonneg_left uQ (exp_pos _).le
           _=exp (-(NM.qg ux.1*ε)/2+(qj es ux:ℝ)):=(exp_add _ _).symm
           _≤ exp (-(ε*N.qg x.1/4)*(M:ℝ)):=
               exp_le_exp.mpr (by rw[up];linarith)
       calc μes S_bad≤μes ((fun ℓ=>ℓ ux) ⁻¹' Ici ε):=measure_mono vK
         _=qC (qj es ux) (NM.qg ux.1) (Ici ε):=hpi
         _≤ ofReal (exp (-(ε*N.qg x.1/4)*(M:ℝ))):=
             hbd.trans (ofReal_le_ofReal q169)
         _≤T1 es:=single_le_sum (f:=fun y:{x:V // x≠v₀} =>
               ofReal (exp (-(ε*N.qg y.1/4)*(M:ℝ)))) (fun _ _=>bot_le) (mem_univ x)
         _≤T1 es+T2' es+T3 es+T4 es:=by
             exact le_trans le_self_add (le_trans le_self_add le_self_add)
     ·
       push Not at uD
       by_cases q71:∃ e:qp N,qz N vC v₀ e es≠none∧∃ k:Fin (M - 1),qj es ⟨qi.i e k,fun h=>by cases h⟩<Ke e M
       · obtain⟨e,q451,k,hk⟩:=q71
         have hle1:μes S_bad≤1:=by
           calc μes S_bad≤μes Set.univ:=measure_mono (Set.subset_univ _)
             _=1:=measure_univ
         by_cases hk1:k.val+1≤ r0 M
         ·
           have q27:ql N vC e true (k.val+1)=qi.i e k:=by
             rw[zq N vC e true (by omega) (by have:=k.isLt;omega)];congr 1
           have q88:(1:E0)≤T2' es:=by
             refine le_trans ?_ (single_le_sum (fun _ _=>bot_le) (mem_univ e));refine le_trans ?_ (single_le_sum (fun _ _=>bot_le) (mem_univ true))
             refine le_trans ?_ (single_le_sum (fun _ _=>bot_le) (mem_univ (⟨k.val,by omega⟩:Fin (r0 M))))
             have pD:(⟨ql N vC e true (k.val+1),qY N vC e true (by omega) (by omega) v₀⟩ :
                 {u:qi N M // u≠qi.o v₀})=⟨qi.i e k,fun h=>by cases h⟩:=
               ext q27
             rw[if_pos ⟨uD,by simpa[pD] using hk⟩]
           exact hle1.trans (q88.trans (le_trans le_add_self (le_trans le_self_add le_self_add)))
         · by_cases hk2:M - r0 M≤ k.val+1
           ·
             set dval:ℕ:=M - (k.val+1) - 1
             have hdlt:dval< r0 M:=by have:=k.isLt;omega
             have q27:ql N vC e false (dval+1)=qi.i e k:=by
               rw[zq N vC e false (by omega) (by omega)]
               congr 1;apply Fin.ext;dsimp[dval];omega
             have q88:(1:E0)≤T2' es:=by
               refine le_trans ?_ (single_le_sum (fun _ _=>bot_le) (mem_univ e));refine le_trans ?_ (single_le_sum (fun _ _=>bot_le) (mem_univ false));refine le_trans ?_ (single_le_sum (fun _ _=>bot_le) (mem_univ (⟨dval,hdlt⟩:Fin (r0 M))))
               have pD:(⟨ql N vC e false (dval+1),qY N vC e false (by omega) (by omega) v₀⟩ :
                   {u:qi N M // u≠qi.o v₀})=⟨qi.i e k,fun h=>by cases h⟩:=
                 ext q27
               rw[if_pos ⟨uD,by simpa[pD] using hk⟩]
             exact hle1.trans (q88.trans (le_trans le_add_self (le_trans le_self_add le_self_add)))
           ·
             have q88:(1:E0)≤T3 es:=by
               refine le_trans ?_ (single_le_sum (fun _ _=>bot_le) (mem_univ e))
               rw[if_pos ⟨q451,k,by omega,by omega,hk⟩]
             exact hle1.trans (q88.trans (le_trans le_add_self le_self_add))
       ·
         push Not at q71
         have q302:S_bad⊆⋃ e:qp N,⋃ k:Fin (M - 1),if Ke e M≤ qj es ⟨qi.i e k,fun h=>by cases h⟩ then
               (fun ℓ:{u:qi N M // u≠qi.o v₀}→ℝ=>ℓ ⟨qi.i e k,fun h=>by cases h⟩) ⁻¹' Iio (aM M)
             else ∅:=by
           intro ℓ ⟨hℓε,hℓnot⟩
           by_contra hnone
           simp only[Set.mem_iUnion,not_exists] at hnone;apply hℓnot;intro x
           have hvis:∀ y:{y:V // y≠v₀},
               0< qj es ⟨qi.o y.1,fun h=>y.2 (qi.o.inj h)⟩:=
             fun y=>lt_of_lt_of_le (by have:=(hDx' y).1;omega) (uD y)
           obtain⟨p,uy,hhd,uz,hch⟩:=jD N vC v₀ hw hvis x;refine⟨p,uy,hhd,uz,fun v _ hv=>le_trans q92.le (hℓε ⟨v,hv⟩),?_⟩;refine hch.imp fun a b ⟨e,q247,hcr⟩=>⟨e,q247,fun k=>?_⟩;have hge:=q71 e hcr k;have q417:=hnone e k;rw[if_pos hge] at q417;simpa only[mem_preimage,mem_Iio,not_lt] using q417
         calc μes S_bad
             ≤ μes (⋃ e:qp N,⋃ k:Fin (M - 1),if Ke e M≤ qj es ⟨qi.i e k,fun h=>by cases h⟩ then
                   (fun ℓ=>ℓ ⟨qi.i e k,fun h=>by cases h⟩) ⁻¹' Iio (aM M) else ∅):=
               measure_mono q302
           _≤∑ e:qp N,∑ k:Fin (M - 1),
                 μes (if Ke e M≤ qj es ⟨qi.i e k,fun h=>by cases h⟩ then
                   (fun ℓ=>ℓ ⟨qi.i e k,fun h=>by cases h⟩) ⁻¹' Iio (aM M) else ∅):=by
               refine (measure_iUnion_fintype_le _ _).trans (sum_le_sum fun e _=>?_);exact measure_iUnion_fintype_le _ _
           _≤T4 es:=by
               refine sum_le_sum fun e _=>?_
               have ub:∀ k:Fin (M - 1),μes (if Ke e M≤ qj es ⟨qi.i e k,fun h=>by cases h⟩ then
                     (fun ℓ=>ℓ ⟨qi.i e k,fun h=>by cases h⟩) ⁻¹' Iio (aM M) else ∅) ≤
                   ofReal (exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=by
                 intro k
                 split_ifs with hge
                 · set uk:{u:qi N M // u≠qi.o v₀}:=⟨qi.i e k,fun h=>by cases h⟩
                   have hpi:μes ((fun ℓ=>ℓ uk) ⁻¹' Iio (aM M)) =
                       qC (qj es uk) (NM.qg uk.1) (Iio (aM M)):=by
                     exact (measurePreserving_eval _ uk).measure_preimage
                       measurableSet_Iio.nullMeasurableSet
                   rw[hpi]
                   have up:NM.qg uk.1=2*(M:ℝ)*N.qa e.u e.v:=by
                     rw[show uk.1=qi.i e k from rfl,N.wH vC e k];ring
                   have q269:aM M≤(1 - (1/2:ℝ))*(qj es uk:ℝ)/NM.qg uk.1:=by
                     have q572:8*N.qa e.u e.v*(log (M:ℝ))^2≤(qj es uk:ℝ):=by
                       have h1:(Ke e M:ℝ)≤(qj es uk:ℝ):=by exact_mod_cast hge
                       have h2:8*N.qa e.u e.v*(log (M:ℝ))^2 ≤
                           (ceil (8*N.qa e.u e.v*(log (M:ℝ))^2):ℝ):=le_ceil _
                       have q0:(Ke e M:ℝ)=(ceil (8*N.qa e.u e.v*(log (M:ℝ))^2):ℝ)+1:=by simp[Ke]
                       linarith
                     rw[up];dsimp[aM]
                     rw[le_div_iff₀ (by have:=e.pos;positivity)]
                     have:(log (M:ℝ))^2/(M:ℝ)*(2*(M:ℝ)*N.qa e.u e.v) =
                         2*N.qa e.u e.v*(log (M:ℝ))^2:=by field_simp
                     linarith
                   have q597:Iio (aM M)⊆{x:ℝ | x≤(1 - (1/2:ℝ))*(qj es uk:ℝ)/NM.qg uk.1}:=fun x hx=>(le_of_lt hx).trans q269
                   have uz:=(measure_mono q597).trans
                     (jz (qj es uk) (NM.qI uk.1) (by norm_num) (by norm_num))
                   refine uz.trans (ofReal_le_ofReal (exp_le_exp.mpr ?_))
                   have q572:8*N.qa e.u e.v*(log (M:ℝ))^2≤(qj es uk:ℝ):=by
                     have h1:(Ke e M:ℝ)≤(qj es uk:ℝ):=by exact_mod_cast hge
                     have h2:=le_ceil (8*N.qa e.u e.v*(log (M:ℝ))^2)
                     have q0:(Ke e M:ℝ)=(ceil (8*N.qa e.u e.v*(log (M:ℝ))^2):ℝ)+1:=by simp[Ke]
                     linarith
                   linarith
                 · simp
               calc ∑ k:Fin (M - 1),_≤∑ _k:Fin (M - 1),
                     ofReal (exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=
                     sum_le_sum fun k _=>ub k
                 _=((M - 1:ℕ):E0)*ofReal (exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=by
                     simp[sum_const,card_univ,card_fin]
                 _≤(M:E0)*ofReal (exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=
                     mul_le_mul_of_nonneg_right (cast_le.mpr (Nat.sub_le M 1)) bot_le
                 _=ofReal ((M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=by
                     rw[ofReal_mul (cast_nonneg M),ofReal_natCast]
           _≤T1 es+T2' es+T3 es+T4 es:=le_add_self
   have pE:(∑' es,NM.qk (qi.o v₀) t es*T1 es)=ofReal (b1 M):=by
     rw[ENNReal.tsum_mul_right,NM.yd (qi.o v₀) ht.le,one_mul];dsimp[T1,b1];rw[ofReal_sum_of_nonneg fun _ _=>(exp_pos _).le]
   have q601:(∑' es,NM.qk (qi.o v₀) t es*T4 es)=ofReal (b4 M):=by
     rw[ENNReal.tsum_mul_right,NM.yd (qi.o v₀) ht.le,one_mul];dsimp[T4,b4]
     rw[ofReal_sum_of_nonneg fun _ _=>by positivity]
   have q600:(∑' es,NM.qk (qi.o v₀) t es*T3 es)≤ ofReal (b3 M):=by
     have hrw:(∑' es,NM.qk (qi.o v₀) t es*T3 es)=∑ e:qp N,∑' es,if qz N vC v₀ e es≠none∧∃ k:Fin (M - 1),r0 M≤ k.val+1∧k.val+1≤M - r0 M∧qj es ⟨qi.i e k,fun h=>by cases h⟩<Ke e M
           then NM.qk (qi.o v₀) t es else 0:=by
       simp_rw[T3,mul_sum];rw[Summable.tsum_finsetSum fun _ _=>summable]
       refine sum_congr rfl fun e _=>tsum_congr fun es=>by split_ifs <;> simp
     rw[hrw];dsimp[b3]
     rw[ofReal_sum_of_nonneg fun e _=>by
       rw[if_pos (uC e)]
       have q6:(1:ℝ)≤(M:ℝ)/(r0 M:ℝ):=by
         have pC:(0:ℝ)<(r0 M:ℝ):=by exact_mod_cast (by omega:0< r0 M)
         have q74:(r0 M:ℝ)≤(M:ℝ):=hrhi.trans (div_le_self vG.le (one_le_pow₀ hL1));exact (one_le_div pC).mpr q74
       exact div_nonneg (by linarith [log_nonneg q6]) (sub_pos.mpr (uC e)).le]
     refine sum_le_sum fun e _=>?_;rw[if_pos (uC e)];exact jr N hM6 hr1 q75 (uC e) v₀ ht.le e
   have q599:(∑' es,NM.qk (qi.o v₀) t es*T2' es)≤ ofReal (b2 M):=by
     have hrw:(∑' es,NM.qk (qi.o v₀) t es*T2' es)=∑ e:qp N,∑ dir:Bool,∑ d:Fin (r0 M),∑' es,if(∀ x:{x:V // x≠v₀},Dx x M≤ qj es ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩)∧qj es ⟨ql N vC e dir (d.val+1),qY N vC e dir
                 (by omega) (by have:=d.isLt;omega) v₀⟩<Ke e M
           then NM.qk (qi.o v₀) t es else 0:=by
       simp_rw[T2',mul_sum];rw[Summable.tsum_finsetSum fun _ _=>summable];refine sum_congr rfl fun e _=>?_;rw[Summable.tsum_finsetSum fun _ _=>summable];refine sum_congr rfl fun dir _=>?_;rw[Summable.tsum_finsetSum fun _ _=>summable]
       refine sum_congr rfl fun d _=>tsum_congr fun es=>by split_ifs <;> simp
     rw[hrw];dsimp[b2]
     rw[ofReal_sum_of_nonneg fun _ _=>by positivity]
     refine sum_le_sum fun e _=>?_
     have q354:∀ dir:Bool,∀ d:Fin (r0 M),(∑' es,if(∀ x:{x:V // x≠v₀},Dx x M≤ qj es ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩)∧qj es ⟨ql N vC e dir (d.val+1),qY N vC e dir
                 (by omega) (by have:=d.isLt;omega) v₀⟩<Ke e M
           then NM.qk (qi.o v₀) t es else 0) ≤
         ofReal (exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=by
       intro dir d
       have pX:1≤ d.val+1:=by omega
       have hdM:d.val+1<M:=by have:=d.isLt;omega
       have q99:((d.val+1:ℕ):ℝ)≤(M:ℝ)/(log (M:ℝ))^3:=by
         have h1:((d.val+1:ℕ):ℝ)≤(r0 M:ℝ):=by exact_mod_cast d.isLt
         exact h1.trans hrhi
       have uj:(0:ℝ)<((d.val+1:ℕ):ℝ):=by positivity
       have uQ:(2:ℝ)^Ke e M≤ exp (Ke e M:ℝ):=by
         calc (2:ℝ)^Ke e M≤(exp 1)^Ke e M:=pow_le_pow_left₀ (by norm_num) uG _
           _=exp (Ke e M:ℝ):=by rw[←exp_nat_mul,mul_one]
       by_cases vA:qt e dir≠v₀
       · set x0:{x:V // x≠v₀}:=⟨qt e dir,vA⟩;have q266:=jC N vC v₀ ht.le e dir vA pX hdM (Dx x0 M) (Ke e M)
         have pd:(∑' es,if(∀ x:{x:V // x≠v₀},Dx x M≤ qj es ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩)∧qj es ⟨ql N vC e dir (d.val+1),qY N vC e dir pX hdM v₀⟩<Ke e M
             then NM.qk (qi.o v₀) t es else 0) ≤
           (∑' es,if Dx x0 M≤ qj es ⟨qi.o (qt e dir),fun h=>vA (qi.o.inj h)⟩∧qj es ⟨ql N vC e dir (d.val+1),qY N vC e dir pX hdM v₀⟩<Ke e M
             then NM.qk (qi.o v₀) t es else 0):=
           tsum_le_tsum fun es=>by split_ifs with h1 h2;exact le_rfl;exact absurd ⟨h1.1 x0,h1.2⟩ h2;exact bot_le;exact le_rfl
         refine (pd.trans q266).trans (ofReal_le_ofReal ?_);set q:ℝ:=1 - N.qa e.u e.v/N.qg (qt e dir)/((d.val+1:ℕ):ℝ)/2
         have q23:0≤ q:=by
           have pr:N.qa e.u e.v≤N.qg (qt e dir):=by
             rw[←yv e dir];exact single_le_sum (fun y _=>N.qb _ y) (mem_univ (qW e dir))
           have h1:N.qa e.u e.v/N.qg (qt e dir)≤1:=(div_le_one (N.qI _)).mpr pr
           have h2:(1:ℝ)≤((d.val+1:ℕ):ℝ):=by exact_mod_cast pX
           have h3:N.qa e.u e.v/N.qg (qt e dir)/((d.val+1:ℕ):ℝ)≤1:=(div_le_one uj).mpr (h1.trans h2);dsimp[q];linarith
         have q481:q≤ exp (-(N.qa e.u e.v/N.qg (qt e dir)/((d.val+1:ℕ):ℝ)/2)):=by
           have:=add_one_le_exp (-(N.qa e.u e.v/N.qg (qt e dir)/((d.val+1:ℕ):ℝ)/2));dsimp[q];linarith
         have q586:q^Dx x0 M≤ exp (-((Dx x0 M:ℝ)*(N.qa e.u e.v/N.qg (qt e dir)/((d.val+1:ℕ):ℝ)/2))):=by
           calc q^Dx x0 M≤(exp (-(N.qa e.u e.v/N.qg (qt e dir)/((d.val+1:ℕ):ℝ)/2)))^Dx x0 M:=
                 pow_le_pow_left₀ q23 q481 _
             _=exp (-((Dx x0 M:ℝ)*(N.qa e.u e.v/N.qg (qt e dir)/((d.val+1:ℕ):ℝ)/2))):=by
                 rw[←exp_nat_mul];congr 1;ring
         have q359:(ε*N.qa e.u e.v/16)*(log (M:ℝ))^3 ≤
             (Dx x0 M:ℝ)*(N.qa e.u e.v/N.qg (qt e dir)/((d.val+1:ℕ):ℝ)/2):=by
           have hDlo:=(hDx x0).2;have uq:0<N.qg (qt e dir):=N.qI _
           have q4:0<(log (M:ℝ))^3:=by positivity
           have h1:(ε/8)*(M:ℝ)*N.qg (qt e dir)*(N.qa e.u e.v/N.qg (qt e dir)/((d.val+1:ℕ):ℝ)/2) ≤
               (Dx x0 M:ℝ)*(N.qa e.u e.v/N.qg (qt e dir)/((d.val+1:ℕ):ℝ)/2):=
             mul_le_mul_of_nonneg_right hDlo (by have:=e.pos;positivity)
           have h2:(ε/8)*(M:ℝ)*N.qg (qt e dir)*(N.qa e.u e.v/N.qg (qt e dir)/((d.val+1:ℕ):ℝ)/2) =
               (ε*N.qa e.u e.v/16)*((M:ℝ)/((d.val+1:ℕ):ℝ)):=by field_simp;ring
           have h3:(log (M:ℝ))^3≤(M:ℝ)/((d.val+1:ℕ):ℝ):=by
             rw[le_div_iff₀ uj];have:=(le_div_iff₀ q4).mp q99;linarith
           have h4:(ε*N.qa e.u e.v/16)*(log (M:ℝ))^3 ≤
               (ε*N.qa e.u e.v/16)*((M:ℝ)/((d.val+1:ℕ):ℝ)):=
             mul_le_mul_of_nonneg_left h3 (by have:=e.pos;positivity)
           linarith
         calc (2:ℝ)^Ke e M*q^Dx x0 M
             ≤ exp (Ke e M:ℝ)*exp (-((Dx x0 M:ℝ)*(N.qa e.u e.v/N.qg (qt e dir)/((d.val+1:ℕ):ℝ)/2))):=mul_le_mul uQ q586 (pow_nonneg q23 _) (exp_pos _).le
           _=exp ((Ke e M:ℝ) - (Dx x0 M:ℝ)*(N.qa e.u e.v/N.qg (qt e dir)/((d.val+1:ℕ):ℝ)/2)):=by
               rw[←exp_add,sub_eq_add_neg]
           _≤ exp (-N.qa e.u e.v*(log (M:ℝ))^2):=
               exp_le_exp.mpr (by linarith [(q178 e).1])
       · push Not at vA;have q268:=kW N vC v₀ ht.le e dir vA pX hdM (Ke e M)
         have pd:(∑' es,if(∀ x:{x:V // x≠v₀},Dx x M≤ qj es ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩)∧qj es ⟨ql N vC e dir (d.val+1),qY N vC e dir pX hdM v₀⟩<Ke e M
             then NM.qk (qi.o v₀) t es else 0) ≤
           (∑' es,if qj es ⟨ql N vC e dir (d.val+1),qY N vC e dir pX hdM v₀⟩<Ke e M
             then NM.qk (qi.o v₀) t es else 0):=
           tsum_le_tsum fun es=>by split_ifs with h1 h2;exact le_rfl;exact absurd h1.2 h2;exact bot_le;exact le_rfl
         refine (pd.trans q268).trans (ofReal_le_ofReal ?_)
         have h3:(log (M:ℝ))^3≤(M:ℝ)/((d.val+1:ℕ):ℝ):=by
           have q4:0<(log (M:ℝ))^3:=by positivity
           rw[le_div_iff₀ uj];linarith [(le_div_iff₀ q4).mp q99]
         have q359:(t*N.qa e.u e.v/2)*(log (M:ℝ))^3 ≤
             (M:ℝ)*t*N.qa e.u e.v/(2*((d.val+1:ℕ):ℝ)):=by
           have heq:(M:ℝ)*t*N.qa e.u e.v/(2*((d.val+1:ℕ):ℝ)) =
               (t*N.qa e.u e.v/2)*((M:ℝ)/((d.val+1:ℕ):ℝ)):=by ring
           rw[heq];exact mul_le_mul_of_nonneg_left h3 (by have:=e.pos;positivity)
         calc (2:ℝ)^Ke e M*exp (-((M:ℝ)*t*N.qa e.u e.v/(2*((d.val+1:ℕ):ℝ))))
             ≤ exp (Ke e M:ℝ)*exp (-((M:ℝ)*t*N.qa e.u e.v/(2*((d.val+1:ℕ):ℝ)))):=mul_le_mul_of_nonneg_right uQ (exp_pos _).le
           _=exp ((Ke e M:ℝ) - (M:ℝ)*t*N.qa e.u e.v/(2*((d.val+1:ℕ):ℝ))):=by
               rw[←exp_add,sub_eq_add_neg]
           _≤ exp (-N.qa e.u e.v*(log (M:ℝ))^2):=
               exp_le_exp.mpr (by linarith [(q178 e).2])
     have q100:∀ dir:Bool,(∑ d:Fin (r0 M),∑' es,if(∀ x:{x:V // x≠v₀},Dx x M≤ qj es ⟨qi.o x.1,fun h=>x.2 (qi.o.inj h)⟩)∧qj es ⟨ql N vC e dir (d.val+1),qY N vC e dir
                 (by omega) (by have:=d.isLt;omega) v₀⟩<Ke e M
           then NM.qk (qi.o v₀) t es else 0) ≤
         ofReal ((M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=by
       intro dir
       calc ∑ d:Fin (r0 M),_≤∑ _d:Fin (r0 M),
             ofReal (exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=
             sum_le_sum fun d _=>q354 dir d
         _=(r0 M:E0)*ofReal (exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=by
             simp[sum_const,card_univ,card_fin]
         _≤(M:E0)*ofReal (exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=
             mul_le_mul_of_nonneg_right (cast_le.mpr (by omega)) bot_le
         _=ofReal ((M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=by
             rw[ofReal_mul (cast_nonneg M),ofReal_natCast]
     calc ∑ dir:Bool,∑ d:Fin (r0 M),_
         = (∑ d:Fin (r0 M),_)+(∑ d:Fin (r0 M),_):=by simp
       _≤ ofReal ((M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2)) +
           ofReal ((M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=
           add_le_add (q100 true) (q100 false)
       _=ofReal (2*((M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2))):=by
           rw[←ofReal_add (by positivity) (by positivity)];congr 1;ring
   calc ∑' es,(NM.qk (qi.o v₀) t es •
         Measure.pi (fun u=>qC (qj es u) (NM.qg u.1))) S_bad
       ≤ ∑' es,NM.qk (qi.o v₀) t es*(T1 es+T2' es+T3 es+T4 es):=tsum_le_tsum hpt
     _=(∑' es,NM.qk (qi.o v₀) t es*T1 es) +
         (∑' es,NM.qk (qi.o v₀) t es*T2' es) +
         (∑' es,NM.qk (qi.o v₀) t es*T3 es) +
         (∑' es,NM.qk (qi.o v₀) t es*T4 es):=by
         simp_rw[mul_add,ENNReal.tsum_add]
     _≤ ofReal (b1 M)+ofReal (b2 M)+ofReal (b3 M)+ofReal (b4 M):=
         add_le_add (add_le_add (add_le_add pE.le q599) q600) q601.le
     _=ofReal (b1 M+b2 M+b3 M+b4 M):=by
         have hb1n:0≤ b1 M:=sum_nonneg fun _ _=>(exp_pos _).le
         have hb2n:0≤ b2 M:=sum_nonneg fun _ _=>by positivity
         have hb3n:0≤ b3 M:=sum_nonneg fun e _=>by
           rw[if_pos (uC e)]
           have pC:(0:ℝ)<(r0 M:ℝ):=by exact_mod_cast (by omega:0< r0 M)
           have q226:(1:ℝ)≤(M:ℝ)/(r0 M:ℝ):=(one_le_div pC).mpr (hrhi.trans (div_le_self vG.le (one_le_pow₀ hL1)))
           exact div_nonneg (by linarith [log_nonneg q226]) (sub_pos.mpr (uC e)).le
         have hb4n:0≤ b4 M:=sum_nonneg fun _ _=>by positivity
         rw[←ofReal_add hb1n hb2n,←ofReal_add (add_nonneg hb1n hb2n) hb3n,←ofReal_add (add_nonneg (add_nonneg hb1n hb2n) hb3n) hb4n]
 have uw:=toReal_mono ofReal_ne_top q18
 have hnn:0≤ b1 M+b2 M+b3 M+b4 M:=by
   have hb1n:0≤ b1 M:=sum_nonneg fun _ _=>(exp_pos _).le
   have hb2n:0≤ b2 M:=sum_nonneg fun _ _=>by positivity
   have hb3n:0≤ b3 M:=sum_nonneg fun e _=>by
     rw[if_pos (uC e)]
     have pC:(0:ℝ)<(r0 M:ℝ):=by exact_mod_cast (by omega:0< r0 M)
     have q226:(1:ℝ)≤(M:ℝ)/(r0 M:ℝ):=(one_le_div pC).mpr (hrhi.trans (div_le_self vG.le (one_le_pow₀ hL1)))
     exact div_nonneg (by linarith [log_nonneg q226]) (sub_pos.mpr (uC e)).le
   have hb4n:0≤ b4 M:=sum_nonneg fun _ _=>by positivity
   linarith
 rwa [toReal_ofReal hnn] at uw
open scoped Classical in
lemma wq (N:EN V) (v₀:V) {t ε:ℝ} (ht:0< t) (hε:0<ε):Tendsto (fun M:ℕ=>if hM:2≤M then ((qQ N M hM).qr (qi.o v₀) t ({ℓ | ∀ x:{x:V // x≠v₀},ε≤ qJ N M v₀ ℓ x} \ zB N hM v₀ ((log (M:ℝ))^2/(M:ℝ)))).toReal else 0)
     atTop (nhds 0):=by
 let aM:ℕ→ℝ:=fun M=>(log (M:ℝ))^2/(M:ℝ);let r0:ℕ→ℕ:=fun M=>floor ((M:ℝ)/(log (M:ℝ))^3);let Ke:qp N→ℕ→ℕ:=fun e M=>ceil (8*N.qa e.u e.v*(log (M:ℝ))^2)+1;let Dx:{x:V // x≠v₀}→ℕ→ℕ:=fun x M=>floor (ε/4*(M:ℝ)*N.qg x.1);let b1:ℕ→ℝ:=fun M=>∑ x:{x:V // x≠v₀},exp (-(ε*N.qg x.1/4)*(M:ℝ));let b2:ℕ→ℝ:=fun M=>∑ e:qp N,(2:ℝ)*((M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2))
 let b3:ℕ→ℝ:=fun M=>∑ e:qp N,if log ((r0 M+1:ℕ):ℝ)> qh (Ke e M) then
     2*(2+log ((M:ℝ)/(r0 M:ℝ)))/(log ((r0 M+1:ℕ):ℝ) - qh (Ke e M))
   else 1
 let b4:ℕ→ℝ:=fun M=>∑ e:qp N,(M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2);have vW:Tendsto (fun M:ℕ=>log (M:ℝ)) atTop atTop:=Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
 have pU:Tendsto (fun M:ℕ=>log (log (M:ℝ))/log (M:ℝ))
     atTop (nhds 0):=by
   have h:=(isLittleO_log_rpow_atTop (by norm_num:(0:ℝ)<1)).tendsto_div_nhds_zero
   have h':Tendsto (fun x:ℝ=>log x/x) atTop (nhds 0):=by
     refine h.congr' ?_
     filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
     rw[Real.rpow_one]
   exact h'.comp vW
 have hb1:Tendsto b1 atTop (nhds 0):=by
   have h:=tendsto_finsetSum (Finset.univ:Finset {x:V // x≠v₀}) fun x _ =>
     vf (c:=ε*N.qg x.1/4) (by have:=N.qI x.1;positivity)
   simpa[b1] using h
 have hb2:Tendsto b2 atTop (nhds 0):=by
   have h:=tendsto_finsetSum (Finset.univ:Finset (qp N)) fun e _=>(yD e.pos).const_mul (2:ℝ);simpa[b2] using h
 have hb4:Tendsto b4 atTop (nhds 0):=by
   have h:=tendsto_finsetSum (Finset.univ:Finset (qp N)) fun e _=>yD e.pos;simpa[b4] using h
 have q73:∀ᶠ M:ℕ in atTop,6≤M∧1≤ r0 M∧r0 M≤(M+1)/2∧(M:ℝ)/(2*(log (M:ℝ))^3)≤(r0 M:ℝ) ∧
     (r0 M:ℝ)≤(M:ℝ)/(log (M:ℝ))^3:=by
   filter_upwards [eventually_ge_atTop 6,(yS 3).eventually_lt_const (by norm_num:(0:ℝ)<1/4),vW.eventually_ge_atTop (2:ℝ)] with M hM6 uN hL2
   have vG:(0:ℝ)<(M:ℝ):=by positivity
   have q4:0<(log (M:ℝ))^3:=by positivity
   have q553:(4:ℝ)≤(M:ℝ)/(log (M:ℝ))^3:=by
     have h1:(log (M:ℝ))^3<(1/4:ℝ)*(M:ℝ):=(div_lt_iff₀ vG).mp uN;rw[le_div_iff₀ q4];linarith
   have q704:(M:ℝ)/(log (M:ℝ))^3 - 1≤(r0 M:ℝ):=(Nat.sub_one_lt_floor _).le
   have q295:(r0 M:ℝ)≤(M:ℝ)/(log (M:ℝ))^3:=floor_le (by positivity)
   have q151:(M:ℝ)/(2*(log (M:ℝ))^3)≤(r0 M:ℝ):=by
     have:(M:ℝ)/(2*(log (M:ℝ))^3)=((M:ℝ)/(log (M:ℝ))^3)/2:=by ring
     linarith
   have q385:1≤ r0 M:=Nat.one_le_iff_ne_zero.mpr (by
     intro h0;have:(r0 M:ℝ)=0:=by exact_mod_cast h0
     linarith)
   have q114:r0 M≤(M+1)/2:=by
     have q339:(8:ℝ)≤(log (M:ℝ))^3:=by
       simpa[show (2:ℝ)^3=8 by norm_num] using pow_le_pow_left₀ (by norm_num) hL2 3
     have hhi2:(r0 M:ℝ)≤(M:ℝ)/8:=q295.trans (div_le_div_of_nonneg_left vG.le (by norm_num) q339)
     have q363:(r0 M:ℝ)≤((M+1)/2:ℕ):=by
       have h1:(M:ℝ)/2≤((M+1)/2:ℕ)+1:=by
         have:M≤2*((M+1)/2)+1:=by omega
         have:(M:ℝ)≤2*(((M+1)/2:ℕ):ℝ)+1:=by exact_mod_cast this
         linarith
       have:(M:ℝ)/8≤((M+1)/2:ℕ):=by
         have hM6r:(6:ℝ)≤(M:ℝ):=by exact_mod_cast hM6
         have:2*((M+1)/2)≥M:=by omega
         have:(2:ℝ)*(((M+1)/2:ℕ):ℝ)≥(M:ℝ):=by exact_mod_cast this
         linarith
       exact hhi2.trans this
     exact_mod_cast q363
   exact⟨hM6,q385,q114,q151,q295⟩
 have q67:∀ e:qp N,∀ᶠ M:ℕ in atTop,qh (Ke e M)< log ((r0 M+1:ℕ):ℝ) ∧
     log (M:ℝ)/2≤ log ((r0 M+1:ℕ):ℝ) - qh (Ke e M):=by
   intro e;set C0:ℝ:=1+log (8*N.qa e.u e.v+2)
   have pO:Tendsto (fun M:ℕ=>(5*log (log (M:ℝ))+C0)/log (M:ℝ))
       atTop (nhds 0):=by
     have h1:Tendsto (fun M:ℕ=>5*(log (log (M:ℝ))/log (M:ℝ)) +
         C0/log (M:ℝ)) atTop (nhds (5*0+0)):=
       (pU.const_mul 5).add (tendsto_const_nhds.div_atTop vW)
     rw[mul_zero,add_zero] at h1;refine h1.congr' ?_
     filter_upwards [vW.eventually_ge_atTop 1] with M hL1
     field_simp
   filter_upwards [q73,vW.eventually_ge_atTop (2:ℝ),pO.eventually_lt_const (by norm_num:(0:ℝ)<1/2)] with M ⟨_,_,_,_,_⟩ hL2 hsm
   have vG:(0:ℝ)<(M:ℝ):=by
     by_contra h;push Not at h
     have hM0:M=0:=by
       have:(M:ℝ)≤0:=h;exact_mod_cast (le_antisymm this (cast_nonneg M))
     subst hM0;simp at hL2;linarith
   have q5:0< log (M:ℝ):=by linarith
   have q485:(M:ℝ)/(log (M:ℝ))^3<((r0 M+1:ℕ):ℝ):=by
     simpa[r0,cast_add,cast_one] using Nat.lt_floor_add_one ((M:ℝ)/(log (M:ℝ))^3)
   have q620:log (M:ℝ) - 3*log (log (M:ℝ))≤ log ((r0 M+1:ℕ):ℝ):=by
     have h1:=log_le_log (by positivity) q485.le
     rw[log_div vG.ne' (pow_ne_zero 3 q5.ne'),log_pow] at h1;simpa using h1
   have q225:(Ke e M:ℝ)≤(8*N.qa e.u e.v+2)*(log (M:ℝ))^2:=by
     have q542:(ceil (8*N.qa e.u e.v*(log (M:ℝ))^2):ℝ) <
         8*N.qa e.u e.v*(log (M:ℝ))^2+1:=
       Nat.ceil_lt_add_one (by have:=e.pos;positivity)
     have hLsq:(1:ℝ)≤(log (M:ℝ))^2:=by nlinarith
     have q0:(Ke e M:ℝ)=(ceil (8*N.qa e.u e.v*(log (M:ℝ))^2):ℝ)+1:=by
       simp[Ke]
     nlinarith
   have q338:(0:ℝ)<(Ke e M:ℝ):=by simp[Ke];positivity
   have q558:qh (Ke e M)≤C0+2*log (log (M:ℝ)):=by
     have h1:=kQ (Ke e M) (by simp[Ke])
     have h2:=log_le_log q338 q225
     have q346:0<8*N.qa e.u e.v+2:=by linarith [e.pos]
     rw[log_mul q346.ne' (pow_ne_zero 2 q5.ne'),log_pow] at h2;push_cast at h2;dsimp[C0];linarith
   have h5:5*log (log (M:ℝ))+C0< log (M:ℝ)/2:=by
     have:=(div_lt_iff₀ q5).mp hsm;linarith
   constructor <;> linarith
 have hb3:Tendsto b3 atTop (nhds 0):=by
   have h:Tendsto (fun M:ℕ=>∑ e:qp N,if log ((r0 M+1:ℕ):ℝ)> qh (Ke e M) then
         2*(2+log ((M:ℝ)/(r0 M:ℝ)))/(log ((r0 M+1:ℕ):ℝ) - qh (Ke e M))
       else 1) atTop (nhds (∑ _e:qp N,(0:ℝ))):=
     tendsto_finsetSum (Finset.univ:Finset (qp N)) fun e _=>by
     have q63:Tendsto
         (fun M:ℕ=>4*(2+log 2)/log (M:ℝ)+12*(log (log (M:ℝ))/log (M:ℝ)))
         atTop (nhds (0+12*0)):=
       (tendsto_const_nhds.div_atTop vW).add (pU.const_mul 12)
     rw[mul_zero,add_zero] at q63;refine squeeze_zero' ?_ ?_ q63
     · filter_upwards [q73,q67 e] with M ⟨_,hr1,_,_,hrhi⟩ ⟨uC,_⟩
       rw[if_pos uC]
       have q6:(1:ℝ)≤(M:ℝ)/(r0 M:ℝ):=by
         have pC:(0:ℝ)<(r0 M:ℝ):=by exact_mod_cast (by omega:0< r0 M)
         have hL3:(1:ℝ)≤(log (M:ℝ))^3:=by
           have hM6:(2:ℝ)<(M:ℝ):=by exact_mod_cast (by omega:2<M)
           have:(1:ℝ)≤ log (M:ℝ):=by
             have:exp 1≤(M:ℝ):=by
               have h6:(6:ℝ)≤(M:ℝ):=by exact_mod_cast (by omega:6≤M)
               linarith [Real.exp_one_lt_d9]
             exact (Real.le_log_iff_exp_le (by linarith)).mpr this
           exact one_le_pow₀ this
         have q74:(r0 M:ℝ)≤(M:ℝ):=hrhi.trans (div_le_self (by positivity) hL3)
         exact (one_le_div pC).mpr q74
       have hnum:0≤2*(2+log ((M:ℝ)/(r0 M:ℝ))):=by
         have:=log_nonneg q6;linarith
       exact div_nonneg hnum (sub_pos.mpr uC).le
     · filter_upwards [q73,q67 e,vW.eventually_ge_atTop (2:ℝ)] with M ⟨_,hr1,_,hrlo,_⟩ ⟨uC,hden⟩ hL2
       rw[if_pos uC]
       have q5:0< log (M:ℝ):=by linarith
       have pC:(0:ℝ)<(r0 M:ℝ):=by exact_mod_cast (by omega:0< r0 M)
       have vG:(0:ℝ)<(M:ℝ):=by positivity
       have uN:(M:ℝ)/(r0 M:ℝ)≤2*(log (M:ℝ))^3:=by
         rw[div_le_iff₀ pC]
         have:=(div_le_iff₀ (by positivity:(0:ℝ)<2*(log (M:ℝ))^3)).mp hrlo
         linarith
       have q469:log ((M:ℝ)/(r0 M:ℝ))≤ log 2+3*log (log (M:ℝ)):=by
         have h1:=log_le_log (by positivity) uN
         rw[log_mul (by norm_num) (pow_ne_zero 3 q5.ne'),log_pow] at h1
         simpa using h1
       have q380:2*(2+log ((M:ℝ)/(r0 M:ℝ))) ≤
           2*(2+log 2+3*log (log (M:ℝ))):=by linarith
       calc 2*(2+log ((M:ℝ)/(r0 M:ℝ)))/(log ((r0 M+1:ℕ):ℝ) - qh (Ke e M))
           ≤ 2*(2+log 2+3*log (log (M:ℝ)))/(log (M:ℝ)/2):=
             div_le_div₀ (by have:=log_nonneg (by norm_num:(1:ℝ)≤2);have:=log_nonneg (by linarith:(1:ℝ)≤ log (M:ℝ));linarith)
               q380 (by linarith) hden
         _=4*(2+log 2)/log (M:ℝ)+12*(log (log (M:ℝ))/log (M:ℝ)):=by
             field_simp;ring
   simpa[b3] using h
 have uO:Tendsto (fun M:ℕ=>b1 M+b2 M+b3 M+b4 M) atTop (nhds 0):=by
   have:=((hb1.add hb2).add hb3).add hb4;simpa using this
 refine squeeze_zero' (Eventually.of_forall fun M=>by split_ifs <;> positivity) ?_ uO
 have q432:∀ x:{x:V // x≠v₀},∀ᶠ M:ℕ in atTop,
     1≤Dx x M∧(ε/8)*(M:ℝ)*N.qg x.1≤(Dx x M:ℝ):=by
   intro x
   have q242:0<ε/4*N.qg x.1:=by have:=N.qI x.1;positivity
   have hlin:Tendsto (fun M:ℕ=>ε/4*(M:ℝ)*N.qg x.1) atTop atTop:=by
     have:=Tendsto.const_mul_atTop q242 tendsto_natCast_atTop_atTop
     refine this.congr fun M=>by ring
   filter_upwards [hlin.eventually_ge_atTop (2:ℝ)] with M h2
   have hfl:ε/4*(M:ℝ)*N.qg x.1 - 1≤(Dx x M:ℝ):=(Nat.sub_one_lt_floor _).le
   have hge1:1≤Dx x M:=Nat.one_le_iff_ne_zero.mpr fun h0=>by
     have h0r:(Dx x M:ℝ)=0:=by exact_mod_cast h0
     linarith
   exact⟨hge1,by linarith⟩
 have q282:∀ e:qp N,∀ᶠ M:ℕ in atTop,(ε*N.qa e.u e.v/16)*(log (M:ℝ))^3 - (Ke e M:ℝ)≥N.qa e.u e.v*(log (M:ℝ))^2∧(t*N.qa e.u e.v/2)*(log (M:ℝ))^3 - (Ke e M:ℝ) ≥
       N.qa e.u e.v*(log (M:ℝ))^2:=by
   intro e
   set C1:ℝ:=max (16*(9*N.qa e.u e.v+2)/(ε*N.qa e.u e.v))
     (2*(9*N.qa e.u e.v+2)/(t*N.qa e.u e.v))
   filter_upwards [vW.eventually_ge_atTop (max 1 C1)] with M hL
   have hL1:1≤ log (M:ℝ):=le_trans (le_max_left _ _) hL;have hLC:C1≤ log (M:ℝ):=le_trans (le_max_right _ _) hL
   have q225:(Ke e M:ℝ)≤(8*N.qa e.u e.v+2)*(log (M:ℝ))^2:=by
     have q542:=Nat.ceil_lt_add_one (by have:=e.pos;positivity:0≤8*N.qa e.u e.v*(log (M:ℝ))^2)
     have hLsq:(1:ℝ)≤(log (M:ℝ))^2:=by nlinarith
     have q0:(Ke e M:ℝ)=(ceil (8*N.qa e.u e.v*(log (M:ℝ))^2):ℝ)+1:=by simp[Ke]
     nlinarith
   have h1:9*N.qa e.u e.v+2≤(ε*N.qa e.u e.v/16)*log (M:ℝ):=by
     have vI:0<ε*N.qa e.u e.v:=by have:=e.pos;positivity
     have:=(div_le_iff₀ vI).mp (le_trans (le_max_left _ _) hLC);linarith
   have h2:9*N.qa e.u e.v+2≤(t*N.qa e.u e.v/2)*log (M:ℝ):=by
     have vI:0< t*N.qa e.u e.v:=by have:=e.pos;positivity
     have:=(div_le_iff₀ vI).mp (le_trans (le_max_right _ _) hLC);linarith
   have q610:0≤(log (M:ℝ))^2:=sq_nonneg _;constructor <;> nlinarith
 have q336:∀ᶠ M:ℕ in atTop,
     ∀ x:{x:V // x≠v₀},1≤Dx x M∧(ε/8)*(M:ℝ)*N.qg x.1≤(Dx x M:ℝ):=
   Filter.eventually_all.mpr q432
 have q254:∀ᶠ M:ℕ in atTop,
     ∀ e:qp N,qh (Ke e M)< log ((r0 M+1:ℕ):ℝ):=
   Filter.eventually_all.mpr fun e=>(q67 e).mono fun _ h=>h.1
 have q206:∀ᶠ M:ℕ in atTop,∀ e:qp N,(ε*N.qa e.u e.v/16)*(log (M:ℝ))^3 - (Ke e M:ℝ)≥N.qa e.u e.v*(log (M:ℝ))^2∧(t*N.qa e.u e.v/2)*(log (M:ℝ))^3 - (Ke e M:ℝ) ≥
       N.qa e.u e.v*(log (M:ℝ))^2:=
   Filter.eventually_all.mpr q282
 filter_upwards [q73,q336,q254,q206,(yS 2).eventually_lt_const hε,vW.eventually_ge_atTop (1:ℝ)] with M ⟨hM6,hr1,q75,_,hrhi⟩ hDx uC q178 q92 hL1
 have vC:2≤M:=by omega
 rw[dif_pos vC];exact wz N v₀ ht hε M hM6 hr1 q75 hrhi hDx uC q178 q92 hL1
lemma jh (N:EN V) (v₀:V):Tendsto (fun M:ℕ=>if hM:2≤M then ((qQ N M hM).qv (qi.o v₀)
           {η | ∃(e:qp N) (i:Fin M),sqrt (2*((log (M:ℝ))^2/(M:ℝ))) ≤
               |qo (qi.o v₀) η (ql N hM e true i.val) -
                 qo (qi.o v₀) η (ql N hM e true (i.val+1))|}).toReal
       else 0)
     atTop (nhds 0):=by
 have uO:Tendsto
     (fun M:ℕ=>∑ e:qp N,(2:ℝ)*((M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2)))
     atTop (nhds 0):=by
   simpa using tendsto_finsetSum (Finset.univ:Finset (qp N)) fun e _=>(yD e.pos).const_mul (2:ℝ)
 refine squeeze_zero' (Eventually.of_forall fun M=>by split_ifs <;> positivity) ?_ uO
 filter_upwards [eventually_ge_atTop 2] with M vC
 rw[dif_pos vC];set NM:=qQ N M vC;set aM:ℝ:=(log (M:ℝ))^2/(M:ℝ)
 have vG:(0:ℝ)<(M:ℝ):=by positivity
 have q137:∀(e:qp N) (i:Fin M),
     NM.qa (ql N vC e true i.val) (ql N vC e true (i.val+1))=(M:ℝ)*N.qa e.u e.v:=by
   intro e i
   by_cases hi0:i.val=0
   · have htp:=wr N vC e true;have up:=N.yY vC e.u;have hne0:NM.qg (qi.o e.u)≠0:=(NM.qI _).ne';simp only[hi0,zero_add,yo,qt,↓reduceIte] at htp ⊢
     have htp':NM.qa (qi.o e.u) (ql N vC e true 1)/NM.qg (qi.o e.u) =
         N.qa e.u e.v/N.qg e.u:=by simpa[qA,qt] using htp
     rw[div_eq_iff hne0,up] at htp';have hdu:N.qg e.u≠0:=(N.qI e.u).ne'
     calc NM.qa (qi.o e.u) (ql N vC e true 1)
         = N.qa e.u e.v/N.qg e.u*((M:ℝ)*N.qg e.u):=htp'
       _=(M:ℝ)*N.qa e.u e.v:=by field_simp[hdu]
   · have h1:1≤ i.val:=by omega
     have uz:i.val<M:=i.isLt;have htp:=zL N vC e true h1 uz (ql N vC e true (i.val+1));rw[if_pos (Or.inr rfl)] at htp;have ue:=zq N vC e true h1 uz
     have up:NM.qg (ql N vC e true i.val)=2*(M:ℝ)*N.qa e.u e.v:=by
       rw[ue,N.wH vC e _];ring
     have hne0:NM.qg (ql N vC e true i.val)≠0:=(NM.qI _).ne';change NM.qa _ _/NM.qg _=1/2 at htp;rw[div_eq_iff hne0,up] at htp;linarith
 have q262:∀(e:qp N) (i:Fin M),NM.qv (qi.o v₀)
       {η | sqrt (2*aM)≤ |qo (qi.o v₀) η (ql N vC e true i.val) -
         qo (qi.o v₀) η (ql N vC e true (i.val+1))|} ≤
     ofReal (2*exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=by
   intro e i;set u:=ql N vC e true i.val;set w:=ql N vC e true (i.val+1);have hcuw:NM.qa u w=(M:ℝ)*N.qa e.u e.v:=q137 e i
   have px:0<NM.qa u w:=by rw[hcuw];have:=e.pos;positivity
   have q318:u≠w:=fun h=>by rw[h] at px;linarith [NM.qd w]
   have q25:0<(NM.qa u w)⁻¹:=inv_pos.mpr px
   have py:-(sqrt (2*aM))^2/(2*(NM.qa u w)⁻¹)=-N.qa e.u e.v*(log (M:ℝ))^2:=by
     rw[sq_sqrt (by dsimp[aM];positivity),hcuw]
     dsimp[aM];have hcne:N.qa e.u e.v≠0:=e.pos.ne';field_simp[hcne,vG.ne']
   by_cases hu0:u=qi.o v₀
   · have uT:w≠qi.o v₀:=fun h=>q318 (hu0.trans h.symm)
     have ut:{η:{z:qi N M // z≠qi.o v₀}→ℝ |
         sqrt (2*aM)≤ |qo (qi.o v₀) η u - qo (qi.o v₀) η w|} =
         {η | sqrt (2*aM)≤ |η ⟨w,uT⟩|}:=by
       ext η;simp[qo,hu0,uT]
     rw[ut,←py];refine NM.wL (qi.o v₀) ⟨w,uT⟩ (sqrt_nonneg _) q25 ?_
     have h:=NM.wd (qi.o v₀) w (by rwa [←hu0])
     simpa[hu0] using h
   · by_cases uT:w=qi.o v₀
     · have ut:{η:{z:qi N M // z≠qi.o v₀}→ℝ |
           sqrt (2*aM)≤ |qo (qi.o v₀) η u - qo (qi.o v₀) η w|} =
           {η | sqrt (2*aM)≤ |η ⟨u,hu0⟩|}:=by
         ext η;simp[qo,hu0,uT]
       rw[ut,←py];refine NM.wL (qi.o v₀) ⟨u,hu0⟩ (sqrt_nonneg _) q25 ?_
       have h:=NM.wd (qi.o v₀) u (by rw[←uT,NM.qc];exact px)
       simpa[uT,NM.qc] using h
     · have ut:{η:{z:qi N M // z≠qi.o v₀}→ℝ |
           sqrt (2*aM)≤ |qo (qi.o v₀) η u - qo (qi.o v₀) η w|} =
           {η | sqrt (2*aM)≤ |η ⟨u,hu0⟩ - η ⟨w,uT⟩|}:=by
         ext η;simp[qo,hu0,uT]
       rw[ut,←py];refine NM.jx (qi.o v₀) ⟨u,hu0⟩ ⟨w,uT⟩ (sqrt_nonneg _) q25 ?_;rw[←NM.vt (qi.o v₀) ⟨u,hu0⟩ ⟨w,uT⟩ q318];exact NM.wd u w px
 have q18:NM.qv (qi.o v₀)
     {η | ∃(e:qp N) (i:Fin M),sqrt (2*aM) ≤
       |qo (qi.o v₀) η (ql N vC e true i.val) -
         qo (qi.o v₀) η (ql N vC e true (i.val+1))|} ≤
     ofReal (∑ e:qp N,(2:ℝ)*((M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2))):=by
   have q30:{η:{z:qi N M // z≠qi.o v₀}→ℝ |
       ∃(e:qp N) (i:Fin M),sqrt (2*aM) ≤
         |qo (qi.o v₀) η (ql N vC e true i.val) -
           qo (qi.o v₀) η (ql N vC e true (i.val+1))|} =
       ⋃ e:qp N,⋃ i:Fin M,
         {η | sqrt (2*aM)≤ |qo (qi.o v₀) η (ql N vC e true i.val) -
           qo (qi.o v₀) η (ql N vC e true (i.val+1))|}:=by
     ext η;simp
   rw[q30,ofReal_sum_of_nonneg fun _ _=>by positivity]
   refine (measure_iUnion_fintype_le _ _).trans (sum_le_sum fun e _=>?_)
   calc NM.qv (qi.o v₀) (⋃ i:Fin M,_)
       ≤ ∑ i:Fin M,NM.qv (qi.o v₀) _:=measure_iUnion_fintype_le _ _
     _≤∑ _i:Fin M,ofReal (2*exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=
         sum_le_sum fun i _=>q262 e i
     _=(M:E0)*ofReal (2*exp (-N.qa e.u e.v*(log (M:ℝ))^2)):=by
         simp[sum_const,card_univ,card_fin]
     _=ofReal (2*((M:ℝ)*exp (-N.qa e.u e.v*(log (M:ℝ))^2))):=by
         rw[←ofReal_natCast M,←ofReal_mul (cast_nonneg M)];congr 1;ring
 have uw:=toReal_mono ofReal_ne_top q18
 rwa [toReal_ofReal (sum_nonneg fun _ _=>by positivity)] at uw
theorem jE (N:EN V) (v₀:V) {t:ℝ} (ht:0< t):N.qr v₀ t {ℓ:{x:V // x≠v₀}→ℝ | ∀ x,0<ℓ x} ≤
     N.qv v₀ {η:{x:V // x≠v₀}→ℝ | ∀ x,-sqrt (2*t)<η x}:=by
 have vL:∀ M:ℕ,Measurable (qJ N M v₀):=fun M=>measurable_pi_lambda _ fun _=>measurable_pi_apply _
 have q376:MeasurableSet {η:{x:V // x≠v₀}→ℝ | ∀ x,-sqrt (2*t)<η x}:=by
   have heq:{η:{x:V // x≠v₀}→ℝ | ∀ x,-sqrt (2*t)<η x} =
       Set.univ.pi (fun _=>Ioi (-sqrt (2*t))):=by ext η;simp
   rw[heq];exact MeasurableSet.univ_pi fun _=>measurableSet_Ioi
 have q214:∀ {ε:ℝ},0<ε→N.qr v₀ t {ℓ:{x:V // x≠v₀}→ℝ | ∀ x,ε≤ℓ x} ≤
       N.qv v₀ {η:{x:V // x≠v₀}→ℝ | ∀ x,-sqrt (2*t)<η x}:=by
   intro ε hε
   set S_ε:Set ({x:V // x≠v₀}→ℝ):={ℓ | ∀ x,ε≤ℓ x}
   set T_t:Set ({x:V // x≠v₀}→ℝ):={η | ∀ x,-sqrt (2*t)<η x}
   have q375:MeasurableSet S_ε:=by
     have heq:S_ε=Set.univ.pi (fun _=>Ici ε):=by ext ℓ;simp[S_ε,Pi.le_def]
     rw[heq];exact MeasurableSet.univ_pi fun _=>measurableSet_Ici
   have:IsProbabilityMeasure (N.qr v₀ t):=N.zl v₀ ht.le;have:IsProbabilityMeasure (N.qv v₀):=N.gffMeasure_isProbabilityMeasure v₀
   let badLT:ℕ→ℝ:=fun M=>if hM:2≤M then
     ((qQ N M hM).qr (qi.o v₀) t
       ({ℓ | ∀ x:{x:V // x≠v₀},ε≤ qJ N M v₀ ℓ x} \
         zB N hM v₀ ((log (M:ℝ))^2/(M:ℝ)))).toReal else 0
   let badGFF:ℕ→ℝ:=fun M=>if hM:2≤M then
     ((qQ N M hM).qv (qi.o v₀)
       {η | ∃(e:qp N) (i:Fin M),sqrt (2*((log (M:ℝ))^2/(M:ℝ))) ≤
           |qo (qi.o v₀) η (ql N hM e true i.val) -
             qo (qi.o v₀) η (ql N hM e true (i.val+1))|}).toReal else 0
   have hlim:Tendsto (fun M:ℕ=>(N.qv v₀ T_t).toReal+(badLT M+badGFF M))
       atTop (nhds ((N.qv v₀ T_t).toReal+(0+0))):=
     tendsto_const_nhds.add ((wq N v₀ ht hε).add
       (jh N v₀))
   rw[add_zero,add_zero] at hlim
   have hev:∀ᶠ M:ℕ in atTop,
       (N.qr v₀ t S_ε).toReal≤(N.qv v₀ T_t).toReal+(badLT M+badGFF M):=by
     filter_upwards [eventually_ge_atTop 2,(yS 2).eventually_lt_const (lt_min hε ht)] with M vC q92
     set NM:=qQ N M vC;set aM:ℝ:=(log (M:ℝ))^2/(M:ℝ)
     have q443:0< aM:=by
       have q5:0< log (M:ℝ):=log_pos (by exact_mod_cast (by omega:1<M))
       dsimp[aM];positivity
     have q341:aM≤ t:=(lt_of_lt_of_le q92 (min_le_right _ _)).le;have:IsProbabilityMeasure (NM.qr (qi.o v₀) t):=NM.zl (qi.o v₀) ht.le;have:IsProbabilityMeasure (NM.qv (qi.o v₀)):=NM.gffMeasure_isProbabilityMeasure (qi.o v₀);set BM:=zB N vC v₀ aM;have q90:MeasurableSet BM:=wb N vC v₀ aM
     set E_jump:Set ({u:qi N M // u≠qi.o v₀}→ℝ):=
       {η | ∃(e:qp N) (i:Fin M),sqrt (2*aM)≤ |qo (qi.o v₀) η (ql N vC e true i.val) -
           qo (qi.o v₀) η (ql N vC e true (i.val+1))|}
     have h1:N.qr v₀ t S_ε =
         NM.qr (qi.o v₀) t (qJ N M v₀ ⁻¹' S_ε):=by
       rw[←N.kg vC v₀ ht.le,map_apply (vL M) q375]
     have h2:NM.qr (qi.o v₀) t (qJ N M v₀ ⁻¹' S_ε)≤NM.qr (qi.o v₀) t BM +
           NM.qr (qi.o v₀) t ((qJ N M v₀ ⁻¹' S_ε) \ BM):=by
       calc NM.qr (qi.o v₀) t (qJ N M v₀ ⁻¹' S_ε)
           ≤ NM.qr (qi.o v₀) t (BM∪((qJ N M v₀ ⁻¹' S_ε) \ BM)):=measure_mono fun ℓ hℓ=>by by_cases hB:ℓ∈BM;exact Or.inl hB;exact Or.inr ⟨hℓ,hB⟩
         _≤_:=measure_union_le _ _
     have h3:NM.qr (qi.o v₀) t BM ≤
         NM.qv (qi.o v₀) {η | (fun u=>(η u+sqrt (2*t))^2/2)∈BM}:=by
       have vY:NM.qr (qi.o v₀) t BM=((NM.qr (qi.o v₀) t).prod (NM.qv (qi.o v₀)))
             (BM ×ˢ Set.univ):=by
         rw[prod_prod,measure_univ,mul_one]
       have pP:BM ×ˢ Set.univ ⊆
           (fun p:({u:qi N M // u≠qi.o v₀}→ℝ) × ({u:qi N M // u≠qi.o v₀}→ℝ) =>
             fun u=>p.1 u+(p.2 u)^2/2) ⁻¹' BM:=by
         rintro⟨ℓ,η⟩ ⟨hℓ,_⟩
         show (fun u=>ℓ u+(η u)^2/2)∈BM
         exact jR N vC v₀ aM hℓ (fun u=>by nlinarith [sq_nonneg (η u)])
       have ps:Measurable (fun p:({u:qi N M // u≠qi.o v₀}→ℝ) ×
           ({u:qi N M // u≠qi.o v₀}→ℝ)=>fun u=>p.1 u+(p.2 u)^2/2):=
         measurable_pi_lambda _ fun _=>by fun_prop
       have pt:Measurable (fun η:{u:qi N M // u≠qi.o v₀}→ℝ =>
           fun u=>(η u+sqrt (2*t))^2/2):=
         measurable_pi_lambda _ fun _=>by fun_prop
       calc NM.qr (qi.o v₀) t BM
           = ((NM.qr (qi.o v₀) t).prod (NM.qv (qi.o v₀))) (BM ×ˢ Set.univ):=vY
         _≤((NM.qr (qi.o v₀) t).prod (NM.qv (qi.o v₀)))
               ((fun p u=>p.1 u+(p.2 u)^2/2) ⁻¹' BM):=measure_mono pP
         _=(((NM.qr (qi.o v₀) t).prod (NM.qv (qi.o v₀))).map
               (fun p u=>p.1 u+(p.2 u)^2/2)) BM:=(map_apply ps q90).symm
         _=((NM.qv (qi.o v₀)).map (fun η u=>(η u+sqrt (2*t))^2/2)) BM:=by
               rw[NM.kw (qi.o v₀) ht.le]
         _=NM.qv (qi.o v₀) {η | (fun u=>(η u+sqrt (2*t))^2/2)∈BM}:=
               map_apply pt q90
     have h4:NM.qv (qi.o v₀) {η | (fun u=>(η u+sqrt (2*t))^2/2)∈BM} ≤
         N.qv v₀ T_t+NM.qv (qi.o v₀) E_jump:=by
       have q303:{η:{u:qi N M // u≠qi.o v₀}→ℝ |
           (fun u=>(η u+sqrt (2*t))^2/2)∈BM} ⊆
           (qJ N M v₀ ⁻¹' T_t)∪E_jump:=by
         intro η hη
         by_cases hj:η∈E_jump
         · exact Or.inr hj
         · refine Or.inl ?_
           have q379:∀(e:qp N) (i:Fin M),
               |qo (qi.o v₀) η (ql N vC e true i.val) -
                 qo (qi.o v₀) η (ql N vC e true (i.val+1))|< sqrt (2*aM):=by
             intro e i;by_contra h;push Not at h;exact hj ⟨e,i,h⟩
           have hfeq:(fun u=>(1/2:ℝ)*(η u+sqrt (2*t))^2) =
               (fun u=>(η u+sqrt (2*t))^2/2):=funext fun u=>by ring
           have hη':(fun u=>(1/2:ℝ)*(η u+sqrt (2*t))^2)∈BM:=by rw[hfeq];exact hη
           exact ji N vC v₀ ht q443 q341 hη' q379
       have q582:NM.qv (qi.o v₀) (qJ N M v₀ ⁻¹' T_t)=N.qv v₀ T_t:=by
         rw[←N.kO vC v₀,map_apply (vL M) q376]
       calc NM.qv (qi.o v₀) {η | (fun u=>(η u+sqrt (2*t))^2/2)∈BM}
           ≤ NM.qv (qi.o v₀) ((qJ N M v₀ ⁻¹' T_t)∪E_jump):=measure_mono q303
         _≤NM.qv (qi.o v₀) (qJ N M v₀ ⁻¹' T_t) +
               NM.qv (qi.o v₀) E_jump:=measure_union_le _ _
         _=N.qv v₀ T_t+NM.qv (qi.o v₀) E_jump:=by rw[q582]
     have uX:N.qr v₀ t S_ε≤N.qv v₀ T_t+(NM.qr (qi.o v₀) t ((qJ N M v₀ ⁻¹' S_ε) \ BM) +
             NM.qv (qi.o v₀) E_jump):=by
       calc N.qr v₀ t S_ε
           = NM.qr (qi.o v₀) t (qJ N M v₀ ⁻¹' S_ε):=h1
         _≤NM.qr (qi.o v₀) t BM +
               NM.qr (qi.o v₀) t ((qJ N M v₀ ⁻¹' S_ε) \ BM):=h2
         _≤(N.qv v₀ T_t+NM.qv (qi.o v₀) E_jump) +
               NM.qr (qi.o v₀) t ((qJ N M v₀ ⁻¹' S_ε) \ BM):=
               add_le_add (h3.trans h4) le_rfl
         _=_:=by ring
     have q252:N.qv v₀ T_t≠⊤:=measure_ne_top _ _;have q66:NM.qr (qi.o v₀) t ((qJ N M v₀ ⁻¹' S_ε) \ BM)≠⊤:=measure_ne_top _ _;have q65:NM.qv (qi.o v₀) E_jump≠⊤:=measure_ne_top _ _;have uw:=toReal_mono (add_ne_top.mpr ⟨q252,add_ne_top.mpr ⟨q66,q65⟩⟩) uX;rw[toReal_add q252 (add_ne_top.mpr ⟨q66,q65⟩),toReal_add q66 q65] at uw;simpa[badLT,badGFF,dif_pos vC,S_ε,aM,BM,E_jump] using uw
   have q267:(N.qr v₀ t S_ε).toReal≤(N.qv v₀ T_t).toReal:=ge_of_tendsto hlim hev;exact (toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp q267
 let Sn:ℕ→Set ({x:V // x≠v₀}→ℝ):=fun n =>
   {ℓ | ∀ x,(1:ℝ)/((n+1:ℕ):ℝ)≤ℓ x}
 have pd:Monotone Sn:=by
   intro m n hmn ℓ hℓ x
   have q17:(1:ℝ)/((n+1:ℕ):ℝ)≤(1:ℝ)/((m+1:ℕ):ℝ):=one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
   exact q17.trans (hℓ x)
 have q30:{ℓ:{x:V // x≠v₀}→ℝ | ∀ x,0<ℓ x}=⋃ n:ℕ,Sn n:=by
   ext ℓ;simp only[mem_ofPred_eq,Set.mem_iUnion,Sn];constructor
   · intro vI
     by_cases hemp:(Finset.univ:Finset {x:V // x≠v₀}).Nonempty
     · set m:=Finset.univ.inf' hemp ℓ;have hm:0< m:=(Finset.lt_inf'_iff hemp).mpr fun x _=>vI x;obtain⟨n,hn⟩:=exists_nat_one_div_lt hm
       exact⟨n,fun x=>by simpa[cast_add,cast_one] using hn.le.trans (Finset.inf'_le ℓ (mem_univ x))⟩
     · refine⟨0,fun x=>absurd ⟨x,mem_univ x⟩ hemp⟩
   · rintro⟨n,hn⟩ x
     exact lt_of_lt_of_le (by positivity:(0:ℝ)<1/((n+1:ℕ):ℝ)) (hn x)
 rw[q30,pd.measure_iUnion]
 exact iSup_le fun n=>q214 (by positivity:(0:ℝ)<1/((n+1:ℕ):ℝ))
end EN
end M0
end

section
namespace M0
open MeasureTheory
open scoped ENNReal
open OMA.S_mo_50137
section MainAssembly
private lemma jS {V:Type*} [Fintype V] [LinearOrder V] (N:EN V) (w u:V) (huw:u≠w) :
  (N.qg u)⁻¹≤N.qD w ⟨u,huw⟩ ⟨u,huw⟩:=by
 let u':{x:V // x≠w}:=⟨u,huw⟩;let g:{x:V // x≠w}→ℝ:=Pi.single u' (1:ℝ);let f:{x:V // x≠w}→ℝ:=(N.qD w).mulVec g;let t:ℝ:=(N.qg u)⁻¹
 have hLf:(N.qB w).mulVec f=g:=by
  dsimp[f];rw[mulVec_mulVec,N.yr,one_mulVec]
 have hfg:dotProduct f g=N.qD w u' u':=by
  simp[f,g,dotProduct,Pi.single_apply]
 have hgg:dotProduct g g=1:=by simp[g,dotProduct,Pi.single_apply]
 have hLgg:dotProduct g ((N.qB w).mulVec g)=N.qg u:=by
  have h1:dotProduct g ((N.qB w).mulVec g)=N.qB w u' u':=by
   simp[g,dotProduct,mulVec,Pi.single_apply]
  rw[h1];simp[EN.qB,u']
 have q78:dotProduct f ((N.qB w).mulVec g)=1:=by
  rw[dotProduct_mulVec,←mulVec_transpose,←Matrix.conjTranspose_eq_transpose_of_trivial,(N.wk w).eq,hLf,dotProduct_comm,hgg]
 have q588:0≤ dotProduct (f - t•g) ((N.qB w).mulVec (f - t•g)):=by
  rw[N.wR w (f - t•g)];have ua:0≤∑ x:V,∑ y:V,N.qa x y*(EN.qo w (f - t•g) x - EN.qo w (f - t•g) y)^2:=sum_nonneg fun _ _=>sum_nonneg fun _ _=>mul_nonneg (N.qb _ _) (sq_nonneg _);linarith
 have pJ:dotProduct (f - t•g) ((N.qB w).mulVec (f - t•g)) =
   N.qD w u' u' - 2*t+t^2*N.qg u:=by
  rw[Matrix.mulVec_sub,Matrix.mulVec_smul,dotProduct_sub,sub_dotProduct,sub_dotProduct,smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul,hLf,hfg,q78,hLgg,dotProduct_comm g g,hgg];simp only[smul_eq_mul];ring
 have uq:0<N.qg u:=N.qI u
 have ht2:t^2*N.qg u=t:=by dsimp[t];field_simp[uq.ne']
 linarith
private lemma ke {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (x:Fin n) :
  (1/2:ℝ)≤ stationaryDist G x*coverTime G:=by
 set N:=zb G hn vz;obtain⟨w,hwx⟩:=N.zj x;have q17:(N.qg x)⁻¹≤N.qV w:=(jS N w x hwx.symm).trans (N.zR w ⟨x,hwx.symm⟩);have hcm:=zP G hn vz w;have pm:0<N.qm:=N.zx;have up:0<N.qg x:=N.qI x
 have h1:N.qm/N.qg x≤2*coverTime G:=by
  rw[div_eq_mul_inv];exact (mul_le_mul_of_nonneg_left q17 pm.le).trans hcm
 rw[yG G hn vz x]
 have h2:(1:ℝ)≤(N.qg x/N.qm)*(2*coverTime G):=by
  have vJ:=mul_le_mul_of_nonneg_left h1 (div_nonneg up.le pm.le)
  have q419:(N.qg x/N.qm)*(N.qm/N.qg x)=1:=by
   field_simp[up.ne',pm.ne']
  linarith
 linarith
private lemma kK {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (v₀:Fin n):(zb G hn vz).qm*((zb G hn vz).zg v₀)^2 ≤
     800*coverTime G:=by
 set N:=zb G hn vz;set M:=N.zg v₀;set R:=N.qV v₀;have q7:0<R:=N.yx v₀;have hMnn:0≤M:=N.jl v₀;have pm:0<N.qm:=N.zx;have hcm:N.qm*R≤2*coverTime G:=zP G hn vz v₀
 by_cases pO:M^2≤400*R
 · calc N.qm*M^2≤N.qm*(400*R):=mul_le_mul_of_nonneg_left pO pm.le
     _=400*(N.qm*R):=by ring
     _≤400*(2*coverTime G):=by linarith
     _=800*coverTime G:=by ring
 · push Not at pO
   have vG:0<M:=by
     by_contra uR;push Not at uR
     have hM0:M=0:=le_antisymm uR hMnn;rw[hM0] at pO;norm_num at pO;linarith
   set t:ℝ:=M^2/8
   have pg:0< t:=by positivity
   have q594:sqrt (2*t)=M/2:=by
     rw[show 2*t=(M/2)^2 by dsimp[t];ring,sqrt_sq (by positivity)]
   set m:ℕ:=floor ((1/2:ℝ)*(N.qm*t))
   have q537:(∑' es:List (List {x:Fin n // x≠v₀}),
       if EN.qE es< m then N.qk v₀ t es else 0)≤ ofReal (1/4:ℝ):=by
     have pd:(∑' es:List (List {x:Fin n // x≠v₀}),if EN.qE es< m then N.qk v₀ t es else 0)≤(∑' es:List (List {x:Fin n // x≠v₀}),
         if(EN.qE es:ℝ)≤(1/2:ℝ)*(N.qm*t) then N.qk v₀ t es else 0):=
       tsum_le_tsum fun es=>by
         split_ifs with h1 h2
         · exact le_rfl
         · exfalso;apply h2
           have q275:(m:ℝ)≤(1/2:ℝ)*(N.qm*t):=floor_le (by positivity)
           have h1r:(EN.qE es:ℝ)<(m:ℝ):=by exact_mod_cast h1
           linarith
         · exact bot_le
         · exact le_rfl
     refine (pd.trans (N.kZ v₀ pg)).trans (ofReal_le_ofReal ?_)
     have uN:12*R/t=96*R/M^2:=by dsimp[t];field_simp[vG.ne'];ring
     rw[uN,div_le_iff₀ (sq_pos_of_pos vG)];linarith
   have q538:(∑' es:List (List {x:Fin n // x≠v₀}),if ∀ x:{x:Fin n // x≠v₀},0<EN.qj es x then N.qk v₀ t es else 0) ≤
       ofReal (1/4:ℝ):=by
     rw[←N.jb v₀ t];have q63:=N.jE v₀ pg
     have vK:{η:{x:Fin n // x≠v₀}→ℝ | ∀ x,-sqrt (2*t)<η x} ⊆
         {η | -M+M/2≤N.ka v₀ η}:=by
       intro η hη;rw[q594] at hη
       show -M+M/2≤Finset.univ.inf' _ η
       rw[Finset.le_inf'_iff];intro x _;linarith [hη x]
     have hpis:=N.kU v₀ (α:=M/2) (by positivity)
     refine (q63.trans ((measure_mono vK).trans hpis)).trans (ofReal_le_ofReal ?_)
     have q478:pi^2<16:=by
       have hpi0:0< pi:=Real.pi_pos;have hpi4:pi<4:=Real.pi_lt_four;nlinarith
     have q250:-2*(M/2)^2/(pi^2*R)≤ -2:=by
       rw[div_le_iff₀ (mul_pos (sq_pos_of_pos Real.pi_pos) q7)];nlinarith
     have uG:(2:ℝ)≤ exp 1:=by linarith [add_one_le_exp (1:ℝ)]
     have q223:(4:ℝ)≤ exp 2:=by
       calc (4:ℝ)=(2:ℝ)^2:=by norm_num
         _≤(exp 1)^2:=pow_le_pow_left₀ (by norm_num) uG 2
         _=exp 2:=by rw[←exp_nat_mul];norm_num
     have q197:exp (-2)≤(1/4:ℝ):=by
       rw[exp_neg,one_div];exact inv_anti₀ (by norm_num) q223
     exact (exp_le_exp.mpr q250).trans q197
   have q251:(1/2:ℝ)≤ qy G v₀ (fun _=>1) m:=by
     have hone:(1:E0)≤(∑' es:List (List {x:Fin n // x≠v₀}),if EN.qE es< m then N.qk v₀ t es else 0)+(∑' es:List (List {x:Fin n // x≠v₀}),if ∀ x:{x:Fin n // x≠v₀},0<EN.qj es x then N.qk v₀ t es else 0) +
         (∑' es:List (List {x:Fin n // x≠v₀}),if m≤EN.qE es∧∃ x:{x:Fin n // x≠v₀},EN.qj es x=0 then N.qk v₀ t es else 0):=by
       rw[←N.yd v₀ pg.le,←ENNReal.tsum_add,←ENNReal.tsum_add];refine tsum_le_tsum fun es=>?_
       by_cases h1:EN.qE es< m
       · rw[if_pos h1];exact le_trans le_self_add le_self_add
       · by_cases h2:∀ x:{x:Fin n // x≠v₀},0<EN.qj es x
         · rw[if_pos h2];exact le_trans le_add_self le_self_add
         · push Not at h1 h2
           rcases h2 with ⟨x,hx⟩
           rw[if_neg (not_lt.mpr h1),if_neg (by push Not;exact⟨x,hx⟩),if_pos ⟨h1,x,Nat.le_zero.mp hx⟩];exact le_add_self
     have q81:=hone.trans (add_le_add (add_le_add q537 q538) (km G hn vz v₀ m pg.le))
     have q504:0≤ qy G v₀ (fun _=>1) m:=sum_nonneg fun w _=>by split_ifs;exact zv G v₀ w;exact le_rfl
     rw[←ofReal_add (by norm_num) (by norm_num),←ofReal_add (by norm_num) q504,←ofReal_one] at q81
     have q590:=(ofReal_le_ofReal_iff (by linarith)).mp q81
     linarith
   have q573:(1/2:ℝ)*(N.qm*t)<((m+1:ℕ):ℝ):=by
     simpa[m,cast_add,cast_one] using Nat.lt_floor_add_one ((1/2:ℝ)*(N.qm*t))
   have q98:=(kL G hn vz v₀ m).trans (yb G v₀)
   have vJ:((1/2:ℝ)*(N.qm*t))*(1/2:ℝ)≤((m+1:ℕ):ℝ)*qy G v₀ (fun _=>1) m:=mul_le_mul q573.le q251 (by norm_num) (by positivity)
   have uX:((1/2:ℝ)*(N.qm*t))*(1/2:ℝ)≤ coverTime G:=vJ.trans q98
   have q665:N.qm*M^2≤32*coverTime G:=by
     have:((1/2:ℝ)*(N.qm*t))*(1/2:ℝ)=(1/32:ℝ)*(N.qm*M^2):=by
       dsimp[t];ring
     linarith
   have hCnn:0≤ coverTime G:=le_trans (by positivity) uX
   linarith
open scoped Classical in
private lemma kP {n:ℕ} (G:SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn:2≤ n) (vz:G.Connected) (u:Fin n):qy G u (fun x=>stationaryDist G x*coverTime G)
     (ceil (8*(50000:ℝ)*coverTime G))≤5/8:=by
 set N:=zb G hn vz;set C:=coverTime G;set A:ℝ:=50000;set r:Fin n→ℝ:=fun x=>stationaryDist G x*C;set T:ℕ:=ceil (8*A*C);set t:ℝ:=A*C/N.qm;have hC1:1≤C:=jt G hn vz
 have q524:0<C:=by linarith
 have pm:0<N.qm:=N.zx
 have pg:0< t:=by positivity
 have q58:N.qm*t=A*C:=by dsimp[t];field_simp[pm.ne']
 have hT_ge:8*A*C≤(T:ℝ):=le_ceil _
 have q230:0<T:=Nat.ceil_pos.mpr (by positivity)
 have q44:∀ x:Fin n,A/2≤N.qg x*t:=fun x=>by
   have pz:=ke G hn vz x;rw[yG G hn vz x] at pz
   have h1:N.qg x*t=A*(N.qg x/N.qm*C):=by dsimp[t];ring
   linarith
 have q180:∀ x:Fin n,r x=N.qg x*t/A:=fun x=>by
   dsimp[r];rw[yG G hn vz x];dsimp[N,t,A];field_simp[pm.ne']
 have uG:(2:ℝ)≤ exp 1:=by linarith [add_one_le_exp (1:ℝ)]
 have q46:exp (-4)≤(1/16:ℝ):=by
   have h16:(16:ℝ)≤ exp 4:=by
     calc (16:ℝ)=(2:ℝ)^4:=by norm_num
       _≤(exp 1)^4:=pow_le_pow_left₀ (by norm_num) uG 4
       _=exp 4:=by rw[←exp_nat_mul];norm_num
   rw[exp_neg,one_div];exact inv_anti₀ (by norm_num) h16
 have q133:(∑' es:List (List {x:Fin n // x≠u}),
     if T<EN.qE es then N.qk u t es else 0)≤ ofReal (1/8:ℝ):=by
   refine (N.jH u pg.le q230).trans (ofReal_le_ofReal ?_)
   rw[q58,div_le_iff₀ (by exact_mod_cast q230:(0:ℝ)<(T:ℝ))];linarith
 have q235:(∑' es:List (List {x:Fin n // x≠u}),
     if(es.length:ℝ)< r u then N.qk u t es else 0)≤ ofReal (1/8:ℝ):=by
   have hdu:A/2≤N.qg u*t:=q44 u
   have q489:r u≤(1/2:ℝ)*(N.qg u*t):=by rw[q180 u];dsimp[A];linarith
   have pd:(∑' es:List (List {x:Fin n // x≠u}),if(es.length:ℝ)< r u then N.qk u t es else 0)≤(∑' es:List (List {x:Fin n // x≠u}),
       if(es.length:ℝ)<(1/2:ℝ)*(N.qg u*t) then N.qk u t es else 0):=
     tsum_le_tsum fun es=>by
       split_ifs with h1 h2;exact le_rfl;exact absurd (lt_of_lt_of_le h1 q489) h2;exact bot_le;exact le_rfl
   have q571:(1/2:ℝ)*(N.qg u*t)<N.qg u*t:=by dsimp[A] at hdu;linarith
   refine (pd.trans (N.vg u pg.le q571)).trans (ofReal_le_ofReal ?_)
   have vI:0<N.qg u*t:=by dsimp[A] at hdu;linarith
   have q419:N.qg u*t/(N.qg u*t - (1/2:ℝ)*(N.qg u*t))^2=4/(N.qg u*t):=by
     field_simp[vI.ne'];ring
   rw[q419,div_le_iff₀ vI];dsimp[A] at hdu;linarith
 have q345:N.qr u t {ℓ:{x:Fin n // x≠u}→ℝ | ∃ x,ℓ x<(1/4:ℝ)*t} ≤
     ofReal (3/16:ℝ):=by
   set M:=N.zg u;set R:=N.qV u;set α:ℝ:=(1/10:ℝ)*sqrt (2*t);have q7:0<R:=N.yx u;have hMnn:0≤M:=N.jl u
   have hαnn:0≤α:=by positivity
   have hR_le:R≤(1/25000:ℝ)*t:=by
     have hcm:=zP G hn vz u
     have:N.qm*R≤N.qm*((1/25000:ℝ)*t):=by
       rw[show N.qm*((1/25000:ℝ)*t)=(1/25000:ℝ)*(N.qm*t) by ring,q58]
       dsimp[A];linarith
     exact le_of_mul_le_mul_left this pm
   have hM_le:M≤(1/10:ℝ)*sqrt (2*t):=by
     have hMsq:M^2≤((1/10:ℝ)*sqrt (2*t))^2:=by
       rw[mul_pow,sq_sqrt (by positivity)]
       have hcm:=kK G hn vz u
       have:N.qm*M^2≤N.qm*((1/10:ℝ)^2*(2*t)):=by
         rw[show N.qm*((1/10:ℝ)^2*(2*t))=(1/50:ℝ)*(N.qm*t) by ring,q58]
         dsimp[A];linarith
       exact le_of_mul_le_mul_left this pm
     have habs:=sqrt_le_sqrt hMsq
     rwa [sqrt_sq hMnn,sqrt_sq (by positivity)] at habs
   have q72:ofReal (exp (-2*α^2/(pi^2*R)))≤ ofReal (1/16:ℝ):=by
     refine ofReal_le_ofReal ((exp_le_exp.mpr ?_).trans q46)
     have hαsq:α^2=(1/50:ℝ)*t:=by dsimp[α];rw[mul_pow,sq_sqrt (by positivity)];ring
     have q478:pi^2<16:=by have:=Real.pi_pos;have:=Real.pi_lt_four;nlinarith
     rw[hαsq,div_le_iff₀ (mul_pos (sq_pos_of_pos Real.pi_pos) q7)];nlinarith
   have:IsProbabilityMeasure (N.qr u t):=N.zl u pg.le;have:IsProbabilityMeasure (N.qv u):=N.gffMeasure_isProbabilityMeasure u
   set A1:Set ({x:Fin n // x≠u}→ℝ):={z | ∃ x,z x<(16/25:ℝ)*t}
   have q89:MeasurableSet A1:=by
     have heq:A1=⋃ x:{x:Fin n // x≠u},(fun z=>z x) ⁻¹' Iio ((16/25:ℝ)*t):=by
       ext z;simp[A1]
     rw[heq];exact MeasurableSet.iUnion fun _=>measurableSet_Iio.preimage (measurable_pi_apply _)
   have vY:N.qr u t {ℓ | ∃ x,ℓ x<(1/4:ℝ)*t} =
       ((N.qr u t).prod (N.qv u)) ({ℓ | ∃ x,ℓ x<(1/4:ℝ)*t} ×ˢ Set.univ):=by
     rw[prod_prod,measure_univ,mul_one]
   have pP:({ℓ:{x:Fin n // x≠u}→ℝ | ∃ x,ℓ x<(1/4:ℝ)*t} ×ˢ Set.univ) ⊆
       ((fun p:({x:Fin n // x≠u}→ℝ) × ({x:Fin n // x≠u}→ℝ)=>fun x=>p.1 x+(p.2 x)^2/2) ⁻¹' A1) ∪
       (Set.univ ×ˢ {η:{x:Fin n // x≠u}→ℝ | ∃ x,(1/25:ℝ)*t<(η x)^2/2}):=by
     rintro⟨ℓ,η⟩ ⟨⟨x,hx⟩,_⟩
     by_cases hηx:(1/25:ℝ)*t<(η x)^2/2
     · exact Or.inr ⟨trivial,x,hηx⟩
     · push Not at hηx;exact Or.inl ⟨x,by linarith⟩
   have ps:Measurable (fun p:({x:Fin n // x≠u}→ℝ) × ({x:Fin n // x≠u}→ℝ) =>
       fun x=>p.1 x+(p.2 x)^2/2):=measurable_pi_lambda _ fun _=>by fun_prop
   have pt:Measurable (fun η:{x:Fin n // x≠u}→ℝ =>
       fun x=>(η x+sqrt (2*t))^2/2):=measurable_pi_lambda _ fun _=>by fun_prop
   have q79:((N.qr u t).prod (N.qv u))
       ((fun p x=>p.1 x+(p.2 x)^2/2) ⁻¹' A1)≤ ofReal (1/16:ℝ):=by
     rw[←map_apply ps q89,N.kw u pg.le,map_apply pt q89]
     have q54:((fun η x=>(η x+sqrt (2*t))^2/2) ⁻¹' A1) ⊆
         {η | N.ka u η≤ -M - α}:=by
       rintro η ⟨x,hx⟩
       have uz:η x< -M - α:=by
         by_contra hge;push Not at hge
         have hlow:(4/5:ℝ)*sqrt (2*t)≤η x+sqrt (2*t):=by dsimp[α] at hge;linarith
         have pv:((4/5:ℝ)*sqrt (2*t))^2≤(η x+sqrt (2*t))^2:=pow_le_pow_left₀ (by positivity) hlow 2
         rw[mul_pow,sq_sqrt (by positivity)] at pv
         linarith
       exact (Finset.inf'_le η (mem_univ x)).trans uz.le
     exact (measure_mono q54).trans ((N.wn u hαnn).trans q72)
   have pR:((N.qr u t).prod (N.qv u))
       (Set.univ ×ˢ {η:{x:Fin n // x≠u}→ℝ | ∃ x,(1/25:ℝ)*t<(η x)^2/2}) ≤
       ofReal (1/8:ℝ):=by
     rw[prod_prod,measure_univ,one_mul]
     have q301:{η:{x:Fin n // x≠u}→ℝ | ∃ x,(1/25:ℝ)*t<(η x)^2/2} ⊆
         {η | M+α≤N.zC u η}∪{η | N.ka u η≤ -M - α}:=by
       rintro η ⟨x,hx⟩
       by_cases vI:0≤η x
       · left
         have hge:M+α≤η x:=by
           by_contra uz;push Not at uz
           have hhi:η x≤(1/5:ℝ)*sqrt (2*t):=by dsimp[α] at uz;linarith
           have pv:(η x)^2≤((1/5:ℝ)*sqrt (2*t))^2:=pow_le_pow_left₀ vI hhi 2
           rw[mul_pow,sq_sqrt (by positivity)] at pv;linarith
         exact hge.trans (le_sup' η (mem_univ x))
       · right
         have uR:η x≤ -M - α:=by
           by_contra hgt;push Not at hgt
           have hhi:-η x≤(1/5:ℝ)*sqrt (2*t):=by dsimp[α] at hgt;linarith
           have pv:(-η x)^2≤((1/5:ℝ)*sqrt (2*t))^2:=pow_le_pow_left₀ (by linarith) hhi 2
           rw[neg_sq,mul_pow,sq_sqrt (by positivity)] at pv;linarith
         exact (Finset.inf'_le η (mem_univ x)).trans uR
     calc N.qv u {η | ∃ x,(1/25:ℝ)*t<(η x)^2/2}
         ≤ N.qv u ({η | M+α≤N.zC u η}∪{η | N.ka u η≤ -M - α}):=measure_mono q301
       _≤N.qv u {η | M+α≤N.zC u η}+N.qv u {η | N.ka u η≤ -M - α}:=
           measure_union_le _ _
       _≤ ofReal (1/16:ℝ)+ofReal (1/16:ℝ):=
           add_le_add ((N.wm u hαnn).trans q72)
             ((N.wn u hαnn).trans q72)
       _=ofReal (1/8:ℝ):=by rw[←ofReal_add (by norm_num) (by norm_num)];norm_num
   calc N.qr u t {ℓ | ∃ x,ℓ x<(1/4:ℝ)*t}
       = ((N.qr u t).prod (N.qv u)) ({ℓ | ∃ x,ℓ x<(1/4:ℝ)*t} ×ˢ Set.univ):=vY
     _≤_:=(measure_mono pP).trans (measure_union_le _ _)
     _≤ ofReal (1/16:ℝ)+ofReal (1/8:ℝ):=add_le_add q79 pR
     _=ofReal (3/16:ℝ):=by rw[←ofReal_add (by norm_num) (by norm_num)];norm_num
 have q236:(∑' es:List (List {x:Fin n // x≠u}),if ∃ x:{x:Fin n // x≠u},(EN.qj es x:ℝ)< r x.1 then N.qk u t es else 0) ≤
     ofReal (3/8:ℝ):=by
   have q277:MeasurableSet {ℓ:{x:Fin n // x≠u}→ℝ | ∃ x,ℓ x<(1/4:ℝ)*t}:=by
     have heq:{ℓ:{x:Fin n // x≠u}→ℝ | ∃ x,ℓ x<(1/4:ℝ)*t} =
         ⋃ x:{x:Fin n // x≠u},(fun ℓ=>ℓ x) ⁻¹' Iio ((1/4:ℝ)*t):=by ext ℓ;simp
     rw[heq];exact MeasurableSet.iUnion fun _=>measurableSet_Iio.preimage (measurable_pi_apply _)
   have q257:ofReal (1/2:ℝ)*(∑' es:List (List {x:Fin n // x≠u}),if ∃ x:{x:Fin n // x≠u},(EN.qj es x:ℝ)< r x.1 then N.qk u t es else 0) ≤
       N.qr u t {ℓ | ∃ x,ℓ x<(1/4:ℝ)*t}:=by
     rw[←ENNReal.tsum_mul_left];unfold EN.qr;rw[sum_apply _ q277];refine tsum_le_tsum fun es=>?_;rw[Measure.smul_apply,smul_eq_mul]
     split_ifs with hex
     · obtain⟨x₀,hx₀⟩:=hex;rw[mul_comm];refine mul_le_mul_of_nonneg_left ?_ bot_le;set μes:=Measure.pi (fun x:{x:Fin n // x≠u}=>qC (EN.qj es x) (N.qg x.1));have:∀ x:{x:Fin n // x≠u},IsProbabilityMeasure (qC (EN.qj es x) (N.qg x.1)):=fun x=>zp _ (N.qI x.1);have:IsProbabilityMeasure μes:=inferInstance
       have hpi:μes ((fun ℓ=>ℓ x₀) ⁻¹' Ici ((1/4:ℝ)*t)) =
           qC (EN.qj es x₀) (N.qg x₀.1) (Ici ((1/4:ℝ)*t)):=
         (measurePreserving_eval _ x₀).measure_preimage measurableSet_Ici.nullMeasurableSet
       have herl:=EN.wi (EN.qj es x₀) (N.qI x₀.1) (by positivity:(0:ℝ)<(1/4:ℝ)*t)
       have q458:μes ((fun ℓ=>ℓ x₀) ⁻¹' Ici ((1/4:ℝ)*t))≤ ofReal (1/16:ℝ):=by
         rw[hpi];refine herl.trans (ofReal_le_ofReal ?_)
         have uQ:(2:ℝ)^EN.qj es x₀≤ exp (EN.qj es x₀:ℝ):=by
           calc (2:ℝ)^EN.qj es x₀≤(exp 1)^EN.qj es x₀:=
                 pow_le_pow_left₀ (by norm_num) uG _
             _=exp (EN.qj es x₀:ℝ):=by rw[←exp_nat_mul,mul_one]
         have hdu:=q44 x₀.1;have hrx:=q180 x₀.1
         calc exp (-(N.qg x₀.1*((1/4:ℝ)*t))/2)*(2:ℝ)^EN.qj es x₀
             ≤ exp (-(N.qg x₀.1*((1/4:ℝ)*t))/2)*exp (EN.qj es x₀:ℝ):=mul_le_mul_of_nonneg_left uQ (exp_pos _).le
           _=exp (-(N.qg x₀.1*((1/4:ℝ)*t))/2+(EN.qj es x₀:ℝ)):=
               (exp_add _ _).symm
           _≤ exp (-4):=exp_le_exp.mpr (by dsimp[A] at hdu hrx;linarith)
           _≤1/16:=q46
       have hle1:(1:E0)≤μes {ℓ | ∃ x,ℓ x<(1/4:ℝ)*t}+ofReal (1/16:ℝ):=by
         have q30:Set.univ⊆{ℓ:{x:Fin n // x≠u}→ℝ | ∃ x,ℓ x<(1/4:ℝ)*t} ∪
             ((fun ℓ:{x:Fin n // x≠u}→ℝ=>ℓ x₀) ⁻¹' Ici ((1/4:ℝ)*t)):=fun ℓ _=>by
           by_cases h:ℓ x₀<(1/4:ℝ)*t;exact Or.inl ⟨x₀,h⟩;exact Or.inr (not_lt.mp h)
         calc (1:E0)=μes Set.univ:=measure_univ.symm
           _≤μes _+μes ((fun ℓ=>ℓ x₀) ⁻¹' Ici ((1/4:ℝ)*t)):=
               (measure_mono q30).trans (measure_union_le _ _)
           _≤μes _+ofReal (1/16:ℝ):=add_le_add le_rfl q458
       have uw:=toReal_mono (add_ne_top.mpr ⟨measure_ne_top _ _,ofReal_ne_top⟩) hle1
       rw[ENNReal.toReal_one,toReal_add (measure_ne_top _ _) ofReal_ne_top,toReal_ofReal (by norm_num)] at uw
       have q255:(1/2:ℝ)≤(μes {ℓ | ∃ x,ℓ x<(1/4:ℝ)*t}).toReal:=by linarith
       exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mpr q255
     · rw[mul_zero];exact bot_le
   have q415:=mul_le_mul_of_nonneg_left (q257.trans q345) (bot_le:(0:E0)≤ ofReal 2)
   have q429:ofReal (2:ℝ)*ofReal (1/2:ℝ)=1:=by
     rw[←ofReal_mul (by norm_num)];norm_num
   rw[←mul_assoc,q429,one_mul,←ofReal_mul (by norm_num)] at q415
   simpa[show (2:ℝ)*(3/16:ℝ)=3/8 by norm_num] using q415
 have hone:(1:E0)≤ ofReal (1/8:ℝ)+ofReal (1/8:ℝ)+ofReal (3/8:ℝ) +
       ofReal (1 - qy G u r T):=by
   have vE:(1:E0)≤(∑' es:List (List {x:Fin n // x≠u}),if T<EN.qE es then N.qk u t es else 0)+(∑' es:List (List {x:Fin n // x≠u}),if(es.length:ℝ)< r u then N.qk u t es else 0)+(∑' es:List (List {x:Fin n // x≠u}),if ∃ x:{x:Fin n // x≠u},(EN.qj es x:ℝ)< r x.1 then N.qk u t es else 0)+(∑' es:List (List {x:Fin n // x≠u}),if EN.qE es≤T∧r u≤(es.length+1:ℝ)∧∀ x:{x:Fin n // x≠u},r x.1≤(EN.qj es x:ℝ)
         then N.qk u t es else 0):=by
     rw[←N.yd u pg.le,←ENNReal.tsum_add,←ENNReal.tsum_add,←ENNReal.tsum_add];refine tsum_le_tsum fun es=>?_
     by_cases h1:T<EN.qE es
     · rw[if_pos h1];exact le_trans le_self_add (le_trans le_self_add le_self_add)
     · by_cases h2:(es.length:ℝ)< r u
       · rw[if_pos h2];exact le_trans le_add_self (le_trans le_self_add le_self_add)
       · by_cases h3:∃ x:{x:Fin n // x≠u},(EN.qj es x:ℝ)< r x.1
         · rw[if_pos h3];exact le_trans le_add_self le_self_add
         · push Not at h1 h2 h3
           rw[if_neg (not_lt.mpr h1),if_neg (not_lt.mpr h2),if_neg (by push Not;exact h3),if_pos ⟨h1,by linarith,h3⟩];exact le_add_self
   exact vE.trans (add_le_add (add_le_add (add_le_add q133 q235) q236)
     (kr G hn vz u T r pg.le))
 have q634:qy G u r T≤1:=by
   have pE:∑ w:Fin (T+1)→Fin n,walkProb G u w=1:=ya G hn vz T u
   calc qy G u r T
       ≤ ∑ w:Fin (T+1)→Fin n,walkProb G u w:=sum_le_sum fun w _=>by split_ifs;exact le_rfl;exact zv G u w
     _=1:=pE
 rw[←ofReal_add (by norm_num) (by norm_num),←ofReal_add (by norm_num) (by norm_num),←ofReal_add (by norm_num) (by linarith),←ofReal_one] at hone
 have q590:=(ofReal_le_ofReal_iff (by linarith)).mp hone
 linarith
end MainAssembly
end M0
end
theorem OMA.solution:type_of% @OMA.S_mo_50137.main:=by
 refine⟨2000000,by norm_num,?_⟩
 intro n G _ hn vz v₀;set C:=OMA.S_mo_50137.coverTime G;set T:ℕ:=ceil (8*(50000:ℝ)*C);have hC1:1≤C:=M0.jt G hn vz
 have hT1:1≤T:=Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
 have hbd:=(M0.yE G hn vz
  (fun x=>OMA.S_mo_50137.stationaryDist G x*C) T hT1 (5/8)
  (by norm_num) (by norm_num) (M0.kP G hn vz) v₀).2
 rw[M0.wQ]
 have hT_le:(T:ℝ)≤8*(50000:ℝ)*C+1:=(Nat.ceil_lt_add_one (by positivity)).le
 norm_num at hbd;linarith
