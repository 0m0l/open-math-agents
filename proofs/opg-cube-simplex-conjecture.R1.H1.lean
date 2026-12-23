-- Credit: @longvvy
import OMAReductions.R_opg_cube_simplex_conjecture_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
open _root_ renaming Real→O,Nat→Y,Int→Z
open Inner renaming inner→N
open SetLike renaming coe→W
open OMA.S_opg_cube_simplex_conjecture renaming dim→X
open _root_ renaming Finset→M,convexHull→U,Submodule→ET,subset_convexHull→EV,EuclideanSpace→E3,IsExposed→E5,Fintype→E6,congrArg→E8,Set→R,Quotient→Ff,vectorSpan→Fg,finrank_euclideanSpace_fin→Fi,real_inner_comm→Fk,mul_le_mul_of_nonneg_left→Fn,interior→Fq,smul_eq_mul→Fr,Fin→Fw,real_inner_smul_right→Fy,direction_affineSpan→FB,map_smul→FC,interior_subset→FD,vsub_mem_vectorSpan→FG,lt_of_le_of_ne→FH,real_inner_smul_left→FN,finrank_span_singleton→FP,ne_of_gt→FR,convex_convexHull→FU,lt_trichotomy→FV,dist_zero_right→FW,inner_add_right→FX,inner_smul_right→F6,inner_sub_right→F8,extremePoints_convexHull_subset→Ga,Module→Gb,map_add→Ge,SimpleGraph→Gl,convexHull_empty→Gp,DecidableEq→Gq,vsub_eq_sub→Gr,affineSpan_convexHull→Gt,pow_succ'→Gv,one_smul→Gw,smul_smul→Gy,if_neg→Gz,map_sub→GC,vectorSpan_singleton→GG,inner_add_left→GN,extremePoints_singleton→GP,closure_convexHull_extremePoints→GV,openSegment→GW,add_zero→GZ,norm_nonneg→G0,sub_self→G5,inner_smul_left→G9,vectorSpan_def→Hb,finrank_bot→Hd,norm_smul→He,add_left_cancel→Hg,add_sub_cancel_left→Hj,zero_lt_one→Hl,if_pos→Hr,mul_comm→Hs,inner_zero_right→Hw,zero_add→Hx,nsmul_eq_mul→HD,real_inner_self_eq_norm_sq→HE,map_sum→HJ,inner_sub_left→HM,lt_or_gt_of_ne→HN,mul_one→HP,one_mul→HQ,subset_affineSpan→HR,smul_sub→HU,add_comm→H0,affineSpan→H2,mul_nonneg→H3,vectorSpan_pair→H6,not_le_of_gt→Ib,vadd_eq_add→Ic,Nonempty→Ih,convexHull_min→Ii,mul_nonpos_of_nonpos_of_nonneg→Ij,smul_add→Ik,sq_nonneg→Il,finrank_top→Im,AddCommGroup→Io,Convex→IA,eq_top_iff→IE,IsCompact→IJ,conj_trivial→IL,dif_pos→IM,div_pos→IN,pow_add→IQ,smul_zero→IR,zero_smul→IS,le_of_not_gt→I8,sub_eq_add_neg→I9,sub_smul→Ja,div_nonneg→Jh,lt_irrefl→Ji,mul_assoc→Jj,mul_nonpos_of_nonneg_of_nonpos→Jk,add_smul→Jp,ite_true→Jq,stdOrthonormalBasis→Jv,mul_pos→Jx,zpow_natCast→Jy,inner_sum→Jz,NormedAddCommGroup→JD,existsUnique_congr→JE,lt_of_lt_of_le→JF,pow_orderOf_eq_one→JG,OrthonormalBasis→JK,continuous_const→JM,abs_of_pos→JN,div_lt_one→JO,mul_lt_mul_of_pos_left→JP,not_lt_of_gt→JQ,pow_one→JR,inner_zero_left→JU,mul_self_nonneg→JV,mul_neg_of_pos_of_neg→JZ,Finite→J0,IsClosed→J3,and_comm→Kb,ext_inner_left→Kc,extremePoints_subset→Kd,id_eq→Ke,inner_neg_left→Kf,le_abs_self→Kg,map_zero→Kh,ite_false→Kj,Continuous→Ku,geometric_hahn_banach_closed_point→Kz,ne_of_lt→KK,neg_pos→KL,one_div→KM,pow_zero→KN,sub_zero→KO,absurd→KX,add_right_cancel→KY,div_nonpos_of_nonpos_of_nonneg→KZ,eq_sub_of_add_eq→K0,mul_nonneg_of_nonpos_of_nonpos→K1,NormedSpace→K3,inv_ne_zero→K4,neg_eq_zero→K5,orderOf_pos→K6,convexHull_mono→Ld,vectorSpan_mono→Le
open Finset renaming mem_filter→ES,mem_erase→EX,mem_univ→EY,sum_congr→E0,univ→E4,mem_coe→Fj,not_nonempty_iff_eq_empty→Fm,centerMass_eq_of_sum_1→Fv,sum_add_distrib→FF,convexHull_eq→FQ,sum_le_sum→FY,card_insert_of_notMem→Gc,sum_const→Gd,sum_eq_single→Gf,mem_image→Gi,sum_sub_distrib→Gj,sum_comm→GB,card_bij→GJ,sum_mul→GK,coe_empty→GS,mem_insert→GU,mem_of_mem_erase→G1,filter_subset→G2,mem_singleton→G3,sum_eq_zero→G6,le_sup'→Hn,mem_insert_of_mem→Ho,mul_sum→Hp,ne_of_mem_erase→Hz,sum_subset→HA,sum_range_succ→HF,subset_univ→HH,card_le_card_of_injOn→HS,sum_smul→HT,sum_neg_distrib→HV,sum_filter→H7,sum_insert→H8,mem_image_of_mem→Ig,sum_range_zero→It,centerMass→Iw,sum_lt_sum→Ix,card_pair→IF,card_univ→IG,sum_apply→IH,card_filter→IY,lt_inf'_iff→IZ,sum_ite_eq'→I0,mem_insert_self→I5,card_singleton→Jb,card_image_of_injective→Je,sum_singleton→Jm,inf'_le→JA,smul_sum→JS,sum_bij→J1,sum_erase_add→J2,card_le_card→Kk,card_lt_card→Kl,induction_on→Km,sum_subtype→Kw,range→KC,sum_eq_zero_iff_of_nonpos→KD,eq_of_subset_of_card_le→KU
open Set renaming extremePoints→EU,mem_image_of_mem→Fo,singleton_nonempty→Fs,mem_singleton_iff→Fu,mem_singleton→Fz,singleton_subset_iff→FA,mem_insert→FL,mem_insert_of_mem→FM,mem_ofPred_eq→Gu,image_mono→HB,inter_subset_left→H5,pair_comm→Ir,ncard_coe_finset→ID,mem_insert_iff→I1,mem_inter_iff→I7,preimage_image_eq→Jd,image_singleton→Ju,Icc→Jw,finite_singleton→J7,mem_iInter→J8,mem_image→Ks,Ioo→KH,ncard_image_of_injective→Lc
open Subtype renaming ext→EW,val→Fc
open EuclideanSpace renaming single→EZ,norm_sq_eq→Gn
open Submodule renaming span→E2,mem_orthogonal_singleton_iff_inner_right→Fh,span_le→FZ,smul_mem→F1,subset_span→Gm,starProjection→GF,finrank_add_finrank_orthogonal→GO,zero_mem→GX,finrank_le→G4,finrank_mono→G7,mem_span_singleton→G8,equivMapOfInjective→Hk,eq_of_le_of_finrank_eq→HC,finrank_sup_add_finrank_inf_eq→HG,orthogonalProjectionOnto_mem_subspace_eq_self→HO,starProjection_apply_mem→HZ,coe_add→H9,sub_mem→Ia,mem_orthogonal→IV,span_induction→IW,eq_top_of_finrank_eq→Jg,starProjection_add_starProjection_orthogonal→Jr,add_mem_sup→JY,exists_mem_ne_zero_of_ne_bot→J9,span_mono→Kq,coe_smul→Ky,add_mem→KI,mem_top→KJ,bot_orthogonal_eq_top→KQ,orthogonal_orthogonal→KR
open Equiv renaming Perm→E7,ofBijective→Gh,swap_apply_of_ne_of_ne→Hu,swap→IX
open Equiv.Perm renaming mul_apply→E9,coe_one→Kv
open Function renaming Injective→Fe,Bijective→Go,Surjective→Ie,support→Jf,mem_support→Jn,comp_apply→Ko
open Module renaming finrank→Fl,finrank_fintype_fun_eq_card→Kx
open Relation renaming EqvGen→Ft
open Or renaming inr→FE,inl→FI
open Fintype renaming card→FJ,ofFinite→FO,sum_fiberwise→Iu,card_coe→II,card_congr→JB,card_option→Kn,sum_equiv→KE
open Nat renaming card_eq_fintype_card→FK,mod_eq_of_lt→GA,card_congr→GM,card→GR,find_spec→Hq,find_min→Ip,find→IU,mod_lt→JC,zero_lt_of_lt→JH,strong_induction_on→JJ,mod_add_mod→JT,mod_self→KF,add_mod_left→KW,cast_nonneg→K7,div_add_mod→K8
open Equiv.Perm.SameCycle renaming refl→FS,symm→Hi
open Real renaming norm_of_nonneg→FT,norm_eq_abs→JL
open Relation.EqvGen renaming rel→F0,refl→Hf,trans→Jc
open Quotient renaming sound→F7,mk→Gg,exact→GD,exists_rep→Hc,inductionOn→HL,lift→Jl,out→KG,out_eq→La
open Metric renaming mem_ball→F9,mem_closedBall→Iv,isBounded_iff_subset_closedBall→IB,isCompact_of_isClosed_isBounded→IC
open LinearMap renaming range→Gk,finrank_range_of_inj→Hh,ker→Hy,finrank_range_add_finrank_ker→Iy,comp_apply→J4,sub_apply→Kp,ext→Kr,coe_mk→KV,adjoint_inner_right→K2
open InnerProductSpace renaming toDual_symm_apply→Gs,toDual→Gx,toDual_apply_apply→IT
open LinearIsometry renaming coe_toLinearMap→GH
open PiLp renaming inner_apply→GI,sub_apply→HK,smul_apply→Iq,norm_single→IK,add_apply→I6,continuous_apply→JX,zero_apply→K9
open Set.Subset renaming antisymm→GQ,refl→Lb
open Quot renaming out→GY,out_eq→Jo
open AffineMap renaming map_vectorSpan→Hm,image_convexHull→Iz,lineMap_apply_module→KS
open Fin renaming ext→HI,sum_univ_two→HW,sum_univ_three→HY,val→I4,sum_univ_succ→KB
open Sym2 renaming inductionOn→HX,other_spec→Js
open Classical renaming choose_spec→H4,choice→JI,choose→KT
open Ne renaming symm→If
open AffineSubspace renaming vadd_mem_of_mem_direction→Is,vsub_mem_direction→I3
open ContinuousLinearMap renaming ext→I2
open Homeomorph renaming subRight→Jt
open AffineEquiv renaming vaddConst→JW
open Prod renaming ext→J5,fst→J6
open Sym2.Mem renaming other→Ka
open LinearIsometryEquiv renaming coe_toLinearEquiv→Ki,piLpCongrLeft→KA
open Set.Finite renaming isCompact_convexHull→KP
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
open OMA.R_opg_cube_simplex_conjecture_R1
abbrev E (m:Y):=E3 O (Fw m)
section
lemma exposed_eq_convexHull_inter {n:Y} (S:M (E n)) {F:R (E n)}
  (hF:E5 O (U O (W S)) F):
  F=U O ((S:R (E n))∩F):=by
 classical
 rcases F.eq_empty_or_nonempty with rfl | ar
 ·simp
 obtain ⟨l,rfl⟩:=hF ar;have ax:(S:R (E n))∩{x∈U O (W S) |
   ∀ y∈U O (W S),l y<=l x}⊆
   {x∈U O (W S) | ∀ y∈U O (W S),l y<=l x}:=
  R.inter_subset_right
 have bP:IA O {x∈U O (W S) |
   ∀ y∈U O (W S),l y<=l x}:=by
  intro x hx y hy a b ha hb al;refine ⟨(FU O _) hx.1 hy.1 ha hb al,fun z hz=> ?_⟩
  rw [Ge,FC,FC,Fr,Fr];have h1:=hx.2 z hz;have h2:=hy.2 z hz
  calc
   l z=(a+b)*l z:=by rw [al,HQ]
   _=a*l z+b*l z:=add_mul a b (l z)
   _<=a*l x+b*l y:=add_le_add (Fn h1 ha) (Fn h2 hb)
 refine GQ ?_ (Ii ax bP);intro x hx;have fl:=hx.1;rw [FQ] at fl;obtain ⟨w,dH,b7,rfl⟩:=fl;let T:M (E n):=S.filter (fun s=>∀ y∈U O (W S),l y<=l s)
 have tx:(T:R (E n))=(S:R (E n))∩
   {x∈U O (W S) | ∀ y∈U O (W S),l y<=l x}:=by
  ext s;simp only [T,Fj,ES,I7,Gu];constructor
  ·intro ⟨hs,cC⟩
   exact ⟨hs,EV O _ hs,cC⟩
  ·intro ⟨hs,_,cC⟩
   exact ⟨hs,cC⟩
 rw [←tx,FQ];have aY:∀ s∈S,s∉T ->w s=0:=by
  intro s hs hns;by_contra zC;have rI:0<w s:=FH (dH s hs) (If zC);have a3:l s<l (S.centerMass w id):=by
   have b4:l s<=l (S.centerMass w id):=hx.2 s (EV O _ hs);refine FH b4 ?_;intro aq;apply hns;simp only [T,ES];exact ⟨hs,fun y hy=>by rw [aq];exact hx.2 y hy⟩
  have cr:∑t∈S,w t*l t<∑t∈S,w t*l (S.centerMass w id):=by
   refine Ix (fun t ht=> ?_) ⟨s,hs,JP a3 rI⟩
   exact Fn (hx.2 t (EV O _ ht)) (dH t ht)
  have xq:l (S.centerMass w id)=∑t∈S,w t*l t:=by
   rw [Fv _ _ b7,HJ];refine E0 rfl fun t _=> ?_
   simp [Fr]
  rw [←GK,b7,HQ,xq] at cr;exact Ji _ cr
 refine ⟨w,fun t ht=>dH t (G2 _ S ht), ?_, ?_⟩
 ·rw [←b7]
  exact HA (G2 _ S) (fun s hs hns=>aY s hs hns)
 ·rw [Fv _ _ b7]
  have yn:∑t∈T,w t=1:=by
   rw [←b7];exact HA (G2 _ S) (fun s hs hns=>aY s hs hns)
  rw [Fv _ _ yn];exact HA (G2 _ S) (fun s hs hns=>by simp [aY s hs hns])
lemma isExposed_trans_polytope {n:Y} (S:M (E n)) {G F:R (E n)}
  (hG:E5 O (U O (W S)) G)
  (hF:E5 O G F):
  E5 O (U O (W S)) F:=by
 classical
 intro aJ;have cR:G.Nonempty:=aJ.mono hF.subset;obtain ⟨lG,rfl⟩:=hG cR;obtain ⟨lF,rfl⟩:=hF aJ;let P:=U O (W S);let sN:={x∈P | ∀ y∈P,lG y<=lG x}
 let CY:={x∈sN | ∀ y∈sN,lF y<=lF x}
 obtain ⟨ad,hx₀⟩:=aJ;let el:=S.filter (fun s=>lG s<lG ad)
 have lK:∃ ε:O,0<ε∧∀ s∈el,ε*(lF s-lF ad)<lG ad-lG s:=by
  by_cases cp:el.Nonempty
  ·let mM:=el.sup' cp (fun s=> |lF s-lF ad| +1)
   let δ:=el.inf' cp (fun s=>lG ad-lG s)
   have hM:0< mM:=by
    obtain ⟨s,hs⟩:=cp;have h1:0< |lF s-lF ad| +1:=by positivity
    exact JF h1 (Hn (f:=fun s=> |lF s-lF ad| +1) hs)
   have zK:0<δ:=by
    rw [IZ];intro s hs;have a3:lG s<lG ad:=(ES.mp hs).2;linarith
   refine ⟨δ/(2*mM),by positivity,fun s hs=> ?_⟩
   have h1:lF s-lF ad<=mM:=
    le_trans (le_trans (Kg _) (by linarith))
     (Hn (f:=fun s=> |lF s-lF ad| +1) hs)
   have h2:δ<=lG ad-lG s:=JA (f:=fun s=>lG ad-lG s) hs
   have h3:δ/(2*mM)*(lF s-lF ad)<=δ/2:=by
    have dF:δ/(2*mM)*(lF s-lF ad)<=δ/(2*mM)*mM:=
     Fn h1 (by positivity)
    have pH:δ/(2*mM)*mM=δ/2:=by field_simp
    linarith
   linarith
  ·refine ⟨1,Hl,fun s hs=>(cp ⟨s,hs⟩).elim⟩
 obtain ⟨ε,hε_pos,hε_bound⟩:=lK;refine ⟨lG+ε•lF, ?_⟩;have fC:∀ v:E n,(lG+ε•lF) v=lG v+ε*lF v:=fun _=>rfl
 have fA:∀ y∈P,(lG+ε•lF) y<=(lG+ε•lF) ad:=by
  have og:∀ s∈S,(lG+ε•lF) s<=(lG+ε•lF) ad:=by
   intro s hs;rw [fC,fC];have Dg:lG s<=lG ad:=hx₀.1.2 s (EV O _ hs);by_cases aq:lG s=lG ad
   ·have Eg:s∈sN:=⟨EV O _ hs,fun y hy=>by
     rw [aq];exact hx₀.1.2 y hy⟩
    have EC:lF s<=lF ad:=hx₀.2 s Eg;nlinarith
   ·have u1:s∈el:=ES.mpr ⟨hs,FH Dg aq⟩
    have hb:=hε_bound s u1;linarith
  intro y hy;dsimp only [P] at hy;rw [FQ] at hy;obtain ⟨w,dH,b7,rfl⟩:=hy;rw [Fv _ _ b7,HJ]
  calc
   ∑s∈S,(lG+ε•lF) (w s•s)
    =∑s∈S,w s*(lG+ε•lF) s:=by
     refine E0 rfl fun s _=>by rw [FC,Fr]
   _<=∑s∈S,w s*(lG+ε•lF) ad:=
     FY fun s hs=>Fn (og s hs) (dH s hs)
   _=(lG+ε•lF) ad:=by rw [←GK,b7,HQ]
 ext x;simp only [Gu];constructor
 ·intro ⟨⟨bL,lH⟩,du⟩
  refine ⟨bL,fun y hy=> ?_⟩
  have h1:=fA y hy;have h2:lG x=lG ad:=le_antisymm (hx₀.1.2 x bL) (lH ad hx₀.1.1);have h3:lF x=lF ad:=le_antisymm (hx₀.2 x ⟨bL,lH⟩) (du ad hx₀.1);rw [fC,fC] at h1 ⊢;rw [h2,h3];exact h1
 ·intro ⟨bL,hxmax⟩
  have iG:(lG+ε•lF) x=(lG+ε•lF) ad:=
   le_antisymm (fA x bL) (hxmax ad hx₀.1.1)
  have td:lG x=lG ad:=by
   have fl:=bL;rw [FQ] at fl;obtain ⟨w,dH,b7,hx_cm⟩:=fl;by_contra ar;have a3:lG x<lG ad:=FH (hx₀.1.2 x bL) ar;have op:∃ s∈S,0<w s∧lG s<lG ad:=by
    by_contra eC
    push Not at eC
    have lg:lG ad<=lG x:=by
     rw [←hx_cm,Fv _ _ b7,HJ]
     calc
      lG ad=∑s∈S,w s*lG ad:=by rw [←GK,b7,HQ]
      _<=∑s∈S,w s*lG s:=by
       refine FY fun s hs=> ?_
       by_cases zC:w s=0
       ·simp [zC]
       ·exact Fn
         (eC s hs (FH (dH s hs) (If zC))) (dH s hs)
      _=∑s∈S,lG (w s•s):=by
       refine E0 rfl fun s _=>by rw [FC,Fr]
    linarith
   obtain ⟨s₀,hs₀S,hws₀,hGs₀⟩:=op;have bb:(lG+ε•lF) s₀<(lG+ε•lF) ad:=by
    rw [fC,fC];have hb:=hε_bound s₀ (ES.mpr ⟨hs₀S,hGs₀⟩);linarith
   have og:∀ s∈S,(lG+ε•lF) s<=(lG+ε•lF) ad:=fun s hs=>
    fA s (EV O _ hs)
   have CD:(lG+ε•lF) x<(lG+ε•lF) ad:=by
    rw [←hx_cm,Fv _ _ b7,HJ]
    calc
     ∑s∈S,(lG+ε•lF) (w s•s)
      =∑s∈S,w s*(lG+ε•lF) s:=
       E0 rfl fun s _=>by rw [FC,Fr]
     _<∑s∈S,w s*(lG+ε•lF) ad:=
       Ix (fun s hs=>Fn (og s hs) (dH s hs))
        ⟨s₀,hs₀S,JP bb hws₀⟩
     _=(lG+ε•lF) ad:=by rw [←GK,b7,HQ]
   linarith
  have lH:∀ y∈P,lG y<=lG x:=fun y hy=>by rw [td];exact hx₀.1.2 y hy
  refine ⟨⟨bL,lH⟩,fun y hy=> ?_⟩
  have ED:lG y=lG ad:=le_antisymm (hx₀.1.2 y hy.1) (hy.2 ad hx₀.1.1);have b4:=hxmax y hy.1;rw [fC,fC] at b4;nlinarith
lemma isExposed_of_subset {n:Y} {P G F:R (E n)}
  (hF:E5 O P F) (nI:F⊆G) (Cp:G⊆P):E5 O G F:=by
 intro aJ;obtain ⟨l,rfl⟩:=hF aJ;refine ⟨l, ?_⟩;ext x;constructor
 ·intro hx
  exact ⟨nI hx,fun y hy=>hx.2 y (Cp hy)⟩
 ·intro ⟨lH,hxmax⟩
  obtain ⟨ad,hx₀⟩:=aJ;refine ⟨Cp lH,fun y hy=>le_trans (hx₀.2 y hy) (hxmax ad (nI hx₀))⟩
lemma finite_faces {n:Y} (S:M (E n)):
  J0 (Faces (U O (W S))):=by
 classical
 let f:Faces (U O (W S)) ->S.powerset:=fun F=>
  ⟨S.filter (·∈F.1),M.mem_powerset.mpr (G2 _ S)⟩
 refine J0.of_injective f ?_;intro bf bp h;have bU:(S:R (E n))∩bf.1=(S:R (E n))∩bp.1:=by
  have h1:=E8 (fun x:S.powerset=>(x.1:R (E n))) h
  simpa [f,R.ext_iff] using h1
 apply EW;rw [exposed_eq_convexHull_inter S bf.2.2,exposed_eq_convexHull_inter S bp.2.2,bU]
lemma exists_mem_interior_of_dim_eq {m:Y} (S:M (E m)) (b5:S.Nonempty)
  (bd:X (U O (W S))=m):
  ∃ ad:E m,ad∈Fq (U O (W S)):=by
 classical
 obtain ⟨s₀,hs₀⟩:=b5;have nu:E2 O ((fun s=>s-s₀) '' (S:R (E m)))=⊤:=by
  have CP:Fg O (U O (W S))=⊤:=by
   apply Jg;rw [Fi];exact bd
  rw [←FB,Gt,FB,
   vectorSpan_eq_span_vsub_set_right O (Fj.mpr hs₀)] at CP
  simpa [Gr] using CP
 obtain ⟨I,hIsub,hIspan,hIlin⟩:=exists_linearIndependent O
  ((fun s=>s-s₀) '' (S:R (E m)))
 rw [nu] at hIspan;have hIfin:I.Finite:=(S.finite_toSet.image _).subset hIsub;let _:E6 I:=hIfin.fintype;let zN:Gb.Basis I O (E m):=Gb.Basis.mk hIlin (by rw [Subtype.range_coe];exact le_of_eq hIspan.symm)
 have th:FJ I=m:=by
  have:=Gb.finrank_eq_card_basis zN;rw [Fi] at this;exact this.symm
 let nT:Fw m≃I:=(E6.equivFinOfCardEq th).symm;let b:Gb.Basis (Fw m) O (E m):=zN.reindex nT.symm;have kZ:∀ i:Fw m,s₀+b i∈S:=by
  intro i;have hi:b i∈(fun s=>s-s₀) '' (S:R (E m)):=by
   have h1:b i=(nT i:E m):=by simp [b,zN]
   rw [h1];exact hIsub (nT i).2
  obtain ⟨s,hs,hseq⟩:=hi;have:s₀+(s-s₀)=s:=by abel
  rw [←hseq,this];exact hs
 let v:Fw m ->E m:=fun i=>s₀+b i
 let f:E m ->(Fw m ->O):=fun y i=>b.repr (y-s₀) i
 have mm:∀ i:Fw m,Ku (fun y:E m=>f y i):=fun i=>
  ((b.coord i).toContinuousLinearMap).continuous.comp (continuous_id.sub JM)
 let uU:R (E m):={y | (∀ i:Fw m,0<f y i)∧∑i:Fw m,f y i<1}
 have qZ:IsOpen uU:=by
  have h1:IsOpen {y:E m | ∀ i:Fw m,0<f y i}:=by
   have:{y:E m | ∀ i:Fw m,0<f y i}=⋂ i:Fw m,(fun y=>f y i) ⁻¹' R.Ioi 0:=by
    ext y;simp
   rw [this];exact isOpen_iInter_of_finite fun i=>isOpen_Ioi.preimage (mm i)
  have h2:IsOpen {y:E m | ∑i:Fw m,f y i<1}:=
   isOpen_Iio.preimage (continuous_finsetSum _ fun i _=>mm i)
  exact h1.inter h2
 have tA:uU⊆U O (W S):=by
  intro y ⟨hy_pos,hy_sum⟩;let w:E m ->O:=fun s=>
   (if s=s₀ then 1-∑i:Fw m,f y i else 0)+
    ∑i:Fw m,if s=v i then f y i else 0
  rw [FQ];refine ⟨w, ?_, ?_, ?_⟩
  ·intro s _
   dsimp only [w];have h1:0<=(if s=s₀ then 1-∑i:Fw m,f y i else 0):=by
    split_ifs<;>linarith
   have h2:0<=∑i:Fw m,if s=v i then f y i else 0:=
    M.sum_nonneg fun i _=>by split_ifs;exact (hy_pos i).le;exact le_rfl
   linarith
  ·dsimp only [w]
   rw [FF,I0 S s₀,Hr hs₀,GB];have pL:∑i:Fw m,∑s∈S,(if s=v i then f y i else 0)=
     ∑i:Fw m,f y i:=by
    refine E0 rfl fun i _=> ?_
    rw [I0 S (v i),Hr (kZ i)]
   rw [pL];ring
  ·have b7:∑s∈S,w s=1:=by
    dsimp only [w];rw [FF,I0 S s₀,Hr hs₀,GB];have pL:∑i:Fw m,∑s∈S,(if s=v i then f y i else 0)=
      ∑i:Fw m,f y i:=by
     refine E0 rfl fun i _=> ?_
     rw [I0 S (v i),Hr (kZ i)]
    rw [pL];ring
   rw [Fv _ _ b7];dsimp only [w]
   simp_rw [Ke,Jp,FF]
   have u8:∑s∈S,(if s=s₀ then 1-∑i:Fw m,f y i else 0)•s=
     (1-∑i:Fw m,f y i)•s₀:=by
    simp [hs₀]
   have u9:∑s∈S,(∑i:Fw m,if s=v i then f y i else 0)•s=
     ∑i:Fw m,f y i•v i:=by
    simp_rw [HT]
    rw [GB];refine E0 rfl fun i _=> ?_
    have:∀ s∈S,(if s=v i then f y i else 0)•s=
      if s=v i then f y i•v i else 0:=by
     intro s _;split_ifs with h<;>simp [h]
    rw [E0 rfl this,I0 S (v i),Hr (kZ i)]
   rw [u8,u9];have rO:y-s₀=∑i:Fw m,f y i•b i:=(b.sum_repr (y-s₀)).symm
   calc
    (1-∑i:Fw m,f y i)•s₀+∑i:Fw m,f y i•v i
     =s₀-(∑i:Fw m,f y i)•s₀+
       (∑i:Fw m,f y i•s₀+∑i:Fw m,f y i•b i):=by
      simp only [v,Ik,FF,Ja,Gw]
    _=s₀+∑i:Fw m,f y i•b i:=by
      rw [←HT];abel
    _=s₀+(y-s₀):=by rw [←rO]
    _=y:=by abel
 let ad:E m:=s₀+∑i:Fw m,(1/((m:O)+1))•b i;have vx:ad∈uU:=by
  have o3:∀ i:Fw m,f ad i=1/((m:O)+1):=by
   intro i;dsimp only [f,ad];rw [Hj,HJ];simp [b.repr_self]
  refine ⟨fun i=>by rw [o3 i];positivity, ?_⟩
  simp_rw [o3,Gd,IG,E6.card_fin,HD]
  have Bl:(0:O)<(m:O)+1:=by positivity
  rw [mul_one_div,JO Bl];linarith
 exact ⟨ad,mem_interior.mpr ⟨uU,tA,qZ,vx⟩⟩
lemma exists_full_dim_iso {n m:Y} (S:M (E n)) (b5:S.Nonempty)
  (bd:X (U O (W S))=m):
  ∃ (S':M (E m)) (φ:E m ->E n),
   (0:E m)∈Fq (U O (W S'))∧
   X (U O (W S'))=m∧
   Fe φ∧
   φ '' (U O (W S'))=U O (W S)∧
   (∀ F':R (E m),F'⊆U O (W S')→
    (E5 O (U O (W S')) F'↔
     E5 O (U O (W S)) (φ '' F')))∧
   (∀ F':R (E m),X (φ '' F')=X F')∧
   (∀ F':R (E m),EU O (φ '' F')=φ '' EU O F'):=by
 classical
 obtain ⟨s₀,hs₀⟩:=b5;let P:=U O (W S);let wW:ET O (E n):=Fg O P;have oo:Fl O wW=m:=bd;let bW:JK (Fw m) O wW:=
  (Jv O wW).reindex (finCongr oo)
 let e:E m≃ₗᵢ[O] wW:=bW.repr.symm;let d3:E m ->E n:=fun y=>s₀+(e y:E n)
 have g8:∀ x∈P,x-s₀∈wW:=fun x hx=>
  FG O hx (EV O _ hs₀)
 let aN:M (E m):=S.image (fun s=>if hs:s∈P then e.symm ⟨s-s₀,g8 s hs⟩ else 0)
 have kA:d3 '' (aN:R (E m))=(S:R (E n)):=by
  ext x;simp only [Ks,Fj,aN,Gi];constructor
  ·rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
   have BK:s∈P:=EV O _ hs;simp [BK,d3];exact hs
  ·intro hx
   have bL:x∈P:=EV O _ hx;refine ⟨e.symm ⟨x-s₀,g8 x bL⟩,⟨x,hx,by simp [bL]⟩, ?_⟩
   simp [d3]
 let ca:E m→ᵃ[O] E n:=
  {toFun:=d3
   linear:=wW.subtype.comp e.toLinearEquiv.toLinearMap
   map_vadd':=fun p v=>by
    simp only [d3,Ic,J4,ET.coe_subtype,
     LinearEquiv.coe_coe,Ki,Ge,
     H9]
    abel}
 have f3:d3 '' (U O (W aN))=P:=by
  change ca '' (U O (W aN))=P;rw [Iz,show (ca '' (aN:R (E m)))=(S:R (E n)) from kA]
 have m2:X (U O (W aN))=m:=by
  have kb:Fe ca.linear:=
   wW.injective_subtype.comp e.injective
  have pg:Fg O P=(Fg O (U O (W aN))).map ca.linear:=by
   rw [←f3];exact (Hm ca).symm
  have o0:Fl O ((Fg O (U O (W aN))).map ca.linear)=
    Fl O (Fg O (U O (W aN))):=
   (Hk ca.linear kb _).finrank_eq.symm
  unfold X at bd ⊢;rw [←o0,←pg];exact bd
 have iZ:aN.Nonempty:=by
  refine ⟨e.symm ⟨s₀-s₀,g8 s₀ (EV O _ hs₀)⟩, ?_⟩;simp only [aN,Gi];exact ⟨s₀,hs₀,by rw [IM (EV O _ hs₀)]⟩
 obtain ⟨ad,hx₀_int⟩:=exists_mem_interior_of_dim_eq aN iZ m2;let S':M (E m):=aN.image (·-ad)
 let qm:E m≃ᵃ[O] E m:=JW O (-ad);have jT:U O (W S')=(fun y=>y-ad) '' U O (W aN):=by
  have:(S':R (E m))=qm.toAffineMap '' (aN:R (E m)):=by
   ext y;simp [S',qm,I9,H0]
  rw [this,←Iz];ext y;simp [qm,I9,H0]
 have sT:(0:E m)∈Fq (U O (W S')):=by
  rw [jT];have aq:(fun y:E m=>y-ad) '' U O (W aN)=
    (Jt ad) '' U O (W aN):=rfl
  rw [aq,←Homeomorph.image_interior];exact ⟨ad,hx₀_int,G5 ad⟩
 let cQ:E m→ᵃ[O] E n:=ca.comp (JW O ad).toAffineMap;let φ:E m ->E n:=cQ;have cg:∀ y,φ y=d3 (y+ad):=fun y=>by
  simp [φ,cQ,ca,H0]
 have ag:Fe φ:=by
  intro bJ bK h;have h1:e (bJ+ad)=e (bK+ad):=by
   apply EW;have:=Hg (show s₀+(e (bJ+ad):E n)=s₀+(e (bK+ad):E n) by
    simpa [cg,d3] using h)
   exact this
  exact KY (e.injective h1)
 have aa:φ '' (U O (W S'))=P:=by
  rw [jT,←R.image_comp];have bO:φ∘(fun y=>y-ad)=d3:=by
   ext y;simp [cg]
  rw [bO,f3]
 have an:∀ F':R (E m),X (φ '' F')=X F':=by
  intro F';have kb:Fe cQ.linear:=by
   change Fe (ca.linear.comp LinearMap.id);exact wW.injective_subtype.comp e.injective
  unfold X;have h1:Fg O (φ '' F')=(Fg O F').map cQ.linear:=
   (Hm cQ).symm
  rw [h1];exact (Hk cQ.linear kb _).finrank_eq.symm
 have ra:X (U O (W S'))=m:=by
  rw [←an,aa];exact bd
 have ai:∀ F':R (E m),F'⊆U O (W S')→
   (E5 O (U O (W S')) F'↔E5 O P (φ '' F')):=by
  intro F' kL;constructor
  ·intro hExp ar
   have dJ:F'.Nonempty:=ar.of_image;obtain ⟨l',hl'⟩:=hExp dJ;let l:E n→L[O] O:=
    (l'.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap).comp wW.orthogonalProjectionOnto
   refine ⟨l, ?_⟩;have ms:∀ y:E m,l (φ y)=l (φ 0)+l' y:=by
    intro y;have bA:φ y-φ 0=(e y:E n):=by
     simp [cg,d3,Ge,H9]
    have h1:l (φ y)-l (φ 0)=l (φ y-φ 0):=(GC l _ _).symm;rw [bA] at h1;have fY:wW.orthogonalProjectionOnto (e y:E n)=e y:=
     HO (e y)
    have CC:l (e y:E n)=l' y:=by
     simp [l,fY]
    linarith
   ext x;constructor
   ·rintro ⟨y,hyF',rfl⟩
    rw [hl'] at hyF';refine ⟨aa ▸ Fo φ hyF'.1,fun z hz=> ?_⟩
    rw [←aa] at hz;obtain ⟨w,hw,rfl⟩:=hz;rw [ms w,ms y];linarith [hyF'.2 w hw]
   ·intro ⟨bL,hxmax⟩
    rw [←aa] at bL;obtain ⟨y,hy,rfl⟩:=bL;refine ⟨y, ?_,rfl⟩;rw [hl'];refine ⟨hy,fun w hw=> ?_⟩
    have b4:=hxmax (φ w) (aa ▸ Fo φ hw);rw [ms w,ms y] at b4;linarith
  ·intro hExp dJ
   obtain ⟨l,hl⟩:=hExp (dJ.image φ);let l':E m→L[O] O:=
    l.comp (wW.subtypeL.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
   refine ⟨l', ?_⟩;have je:∀ y:E m,l (φ y)=l (φ 0)+l' y:=by
    intro y;have bA:φ y-φ 0=(e y:E n):=by
     simp [cg,d3,Ge,H9]
    have h1:l (φ y)-l (φ 0)=l (φ y-φ 0):=(GC l _ _).symm;rw [bA] at h1;have CB:l' y=l (e y:E n):=rfl;linarith
   ext y;constructor
   ·intro hyF'
    have rU:φ y∈φ '' F':=Fo φ hyF';rw [hl] at rU;refine ⟨kL hyF',fun w hw=> ?_⟩
    have b4:=rU.2 (φ w) (aa ▸ Fo φ hw);rw [je w,je y] at b4;linarith
   ·intro ⟨hy,hymax⟩
    have rU:φ y∈φ '' F':=by
     rw [hl];refine ⟨aa ▸ Fo φ hy,fun z hz=> ?_⟩
     rw [←aa] at hz;obtain ⟨w,hw,rfl⟩:=hz;rw [je w,je y];linarith [hymax w hw]
    obtain ⟨y',hy'F',hy'eq⟩:=rU;rwa [←ag hy'eq]
 have aM:∀ F':R (E m),EU O (φ '' F')=φ '' EU O F':=by
  intro F';have br:∀ a b c:E m,φ c∈GW O (φ a) (φ b)↔c∈GW O a b:=by
   intro a b c;constructor
   ·rintro ⟨cV,b8,ht₁,ht₂,aS,aq⟩
    refine ⟨cV,b8,ht₁,ht₂,aS,ag ?_⟩;rw [←aq];have kf:cQ (cV•a+b8•b)=cV•cQ a+b8•cQ b:=by
     have vZ:cV=1-b8:=by linarith
     subst vZ;simpa [KS] using AffineMap.apply_lineMap cQ a b b8
    exact kf
   ·rintro ⟨cV,b8,ht₁,ht₂,aS,rfl⟩
    refine ⟨cV,b8,ht₁,ht₂,aS, ?_⟩;have jY:cV•φ a+b8•φ b=φ (cV•a+b8•b):=by
     have:cV=1-b8:=by linarith
     subst this;change (1-b8)•cQ a+b8•cQ b=cQ ((1-b8)•a+b8•b);simpa [KS] using (AffineMap.apply_lineMap cQ a b b8).symm
    exact jY
  ext x;constructor
  ·rintro ⟨⟨y,hyF',rfl⟩,pj⟩
   refine ⟨y,⟨hyF',fun a ha b hb hyseg=> ?_⟩,rfl⟩
   exact ag (pj (Fo φ ha) (Fo φ hb) ((br a b y).mpr hyseg))
  ·rintro ⟨y,⟨hyF',hymin⟩,rfl⟩
   refine ⟨Fo φ hyF',fun ba hx₁ cW hx₂ hyseg=> ?_⟩
   obtain ⟨a,ha,rfl⟩:=hx₁;obtain ⟨b,hb,rfl⟩:=hx₂;exact E8 φ (hymin ha hb ((br a b y).mp hyseg))
 exact ⟨S',φ,sT,ra,ag,aa,ai,an,aM⟩
end
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming exposed_eq_convexHull_inter→Lf,isExposed_trans_polytope→Lh,isExposed_of_subset→Lj,finite_faces→Lk,exists_full_dim_iso→Ll
section
def polar {m:Y} (K:R (E m)):R (E m):=
 {a:E m | ∀ x∈K,N O a x<=1}
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming polar→Lm
lemma polar_convexHull {m:Y} (S:M (E m)):
  Lm (U O (W S))={a:E m | ∀ s∈S,N O a s<=1}:=by
 ext a;simp only [Lm,Gu];constructor
 ·intro h s hs
  exact h s (EV O _ hs)
 ·intro h x hx
  rw [FQ] at hx;obtain ⟨w,dH,b7,rfl⟩:=hx;rw [Fv _ _ b7,Jz]
  calc
   ∑s∈S,N O a (w s•s)
    =∑s∈S,w s*N O a s:=by
     refine E0 rfl fun s _=>by rw [Fy]
   _<=∑s∈S,w s*1:=
     FY fun s hs=>Fn (h s hs) (dH s hs)
   _=1:=by simp [b7]
lemma convex_polar {m:Y} (K:R (E m)):IA O (Lm K):=by
 intro a ha b hb s t hs ht iz x hx;rw [GN,FN,FN];have h1:=ha x hx;have h2:=hb x hx;nlinarith
lemma isClosed_polar {m:Y} (K:R (E m)):J3 (Lm K):=by
 have:Lm K=⋂ x∈K,{a:E m | N O a x<=1}:=by
  ext a;simp [Lm]
 rw [this];refine isClosed_biInter fun x _=> ?_
 exact isClosed_le (continuous_id.inner JM) JM
lemma isCompact_polar {m:Y} {K:R (E m)} (h0:(0:E m)∈Fq K):
  IJ (Lm K):=by
 obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0);refine IC (isClosed_polar K) ?_;rw [IB 0];refine ⟨2/r,fun a ha=> ?_⟩
 rw [Iv,FW];by_cases wL:a=0
 ·rw [wL,norm_zero];positivity
 ·have vV:0<‖a‖:=norm_pos_iff.mpr wL
  let x:E m:=(r/(2*‖a‖))•a;have rK:x∈Metric.ball 0 r:=by
   rw [F9,FW,He,FT (by positivity)]
   have:r/(2*‖a‖)*‖a‖=r/2:=by field_simp
   linarith
  have b4:N O a x<=1:=ha x (hball rK);have cH:N O a x=r/2*‖a‖:=by
   dsimp only [x];rw [Fy,HE];field_simp
  rw [cH] at b4;rw [le_div_iff₀ hr];linarith
lemma zero_mem_interior_polar {m:Y} (S:M (E m)):
  (0:E m)∈Fq (Lm (U O (W S))):=by
 classical
 have bM:∃ rR:O,0<rR∧∀ s∈S,‖s‖<=rR:=by
  by_cases ar:S.Nonempty
  ·refine ⟨S.sup' ar (fun s=>‖s‖)+1, ?_,fun s hs=> ?_⟩
   ·obtain ⟨s,hs⟩:=ar
    have:0<=‖s‖:=G0 s;have:=Hn (f:=fun s:E m=>‖s‖) hs
    linarith
   ·linarith [Hn (f:=fun s:E m=>‖s‖) hs]
  ·exact ⟨1,Hl,fun s hs=>(ar ⟨s,hs⟩).elim⟩
 obtain ⟨rR,hR,hSR⟩:=bM;rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff];refine ⟨1/rR,by positivity,fun a ha=> ?_⟩
 rw [polar_convexHull];intro s hs;rw [F9,FW] at ha
 calc
  N O a s<=‖a‖*‖s‖:=real_inner_le_norm a s
  _<=(1/rR)*rR:=mul_le_mul ha.le (hSR s hs) (G0 s) (by positivity)
  _=1:=by field_simp
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming zero_mem_interior_polar→Lo
lemma finite_extremePoints_polar {m:Y} (S:M (E m)):
  (EU O (Lm (U O (W S)))).Finite:=by
 classical
 let P:=U O (W S);let T:E m ->M (E m):=fun a=>S.filter (fun s=>N O a s=1)
 have dD:∀ a∈EU O (Lm P),
   E2 O (T a:R (E m))=⊤:=by
  intro a ha;by_contra ar;have ce:(E2 O (T a:R (E m)))ᗮ≠⊥:=by
   intro k1;apply ar;have h1:=E8 ET.orthogonal k1;rw [KR,KQ] at h1;exact h1
  obtain ⟨u,lC,hu_ne⟩:=J9 ce;let nO:=S.filter (fun s=>N O a s<1)
  have lK:∃ ε:O,0<ε∧∀ s∈nO,ε* |N O u s| <=1-N O a s:=by
   by_cases ji:nO.Nonempty
   ·let mM:=nO.sup' ji (fun s=> |N O u s| +1)
    let δ:=nO.inf' ji (fun s=>1-N O a s)
    have hM:0< mM:=by
     obtain ⟨s,hs⟩:=ji;have h1:0< |N O u s| +1:=by positivity
     exact JF h1 (Hn (f:=fun s=> |N O u s| +1) hs)
    have zK:0<δ:=by
     rw [IZ];intro s hs;have a3:=(ES.mp hs).2;linarith
    refine ⟨δ/mM,by positivity,fun s hs=> ?_⟩
    have h1: |N O u s| <=mM:=
     le_trans (by linarith) (Hn (f:=fun s=> |N O u s| +1) hs)
    have h2:δ<=1-N O a s:=JA (f:=fun s=>1-N O a s) hs
    calc
     δ/mM* |N O u s| <=δ/mM*mM:=Fn h1 (by positivity)
     _=δ:=by field_simp
     _<=1-N O a s:=h2
   ·exact ⟨1,Hl,fun s hs=>(ji ⟨s,hs⟩).elim⟩
  obtain ⟨ε,hε_pos,hε_bound⟩:=lK;have mu:∀ c:O, |c| <=ε ->a+c•u∈Lm P:=by
   intro c hc;rw [polar_convexHull];intro s hs;rw [GN,FN];have sa:N O a s<=1:=by
    have:=ha.1;rw [polar_convexHull] at this;exact this s hs
   by_cases aq:N O a s=1
   ·have Ei:s∈T a:=ES.mpr ⟨hs,aq⟩
    have BS:N O u s=0:=by
     rw [Fk];exact lC s (Gm (Fj.mpr Ei))
    rw [aq,BS,mul_zero,GZ]
   ·have yd:s∈nO:=ES.mpr ⟨hs,FH sa aq⟩
    have hb:=hε_bound s yd;have h1:c*N O u s<= |c| * |N O u s| :=by
     rw [←abs_mul];exact Kg _
    have h2: |c| * |N O u s| <=ε* |N O u s| :=
     mul_le_mul_of_nonneg_right hc (abs_nonneg _)
    linarith
  have xT:a+ε•u∈Lm P:=mu ε (by rw [JN hε_pos])
  have uy:a-ε•u∈Lm P:=by
   have:a-ε•u=a+(-ε)•u:=by rw [neg_smul,I9]
   rw [this];exact mu (-ε) (by rw [abs_neg,JN hε_pos])
  have tC:a∈GW O (a+ε•u) (a-ε•u):=by
   refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num, ?_⟩
   ext i;simp only [I6,Iq,HK,Fr];ring
  have aq:a+ε•u=a:=ha.2 xT uy tC;have Ci:ε•u=0:=
   Hg (show a+ε•u=a+0 by simpa using aq)
  exact hu_ne ((smul_eq_zero.mp Ci).resolve_left (FR hε_pos))
 have ty:(T '' EU O (Lm P)).Finite:=
  (S.powerset.finite_toSet).subset (by
   rintro _ ⟨a,_,rfl⟩;exact Fj.mpr (M.mem_powerset.mpr (G2 _ S)))
 refine R.Finite.of_finite_image ty ?_;intro a ha b hb hTab;have bA:∀ s∈T a,N O (a-b) s=0:=by
  intro s hs;have vX:N O a s=1:=(ES.mp hs).2;have rD:s∈T b:=by rwa [←hTab]
  have nK:N O b s=1:=(ES.mp rD).2;rw [HM,vX,nK,G5]
 have ce:a-b∈(E2 O (T a:R (E m)))ᗮ:=by
  rw [IV];intro v hv;refine IW (fun s hs=> ?_) (by simp)
   (fun x y _ _ hx hy=>by rw [GN,hx,hy,GZ])
   (fun c x _ hx=>by rw [FN,hx,mul_zero]) hv
  rw [Fk];exact bA s (Fj.mp hs)
 rw [dD a ha,ET.top_orthogonal_eq_bot,ET.mem_bot] at ce;exact sub_eq_zero.mp ce
lemma polar_eq_convexHull_extremePoints {m:Y} (S:M (E m))
  (h0:(0:E m)∈Fq (U O (W S))):
  Lm (U O (W S))=
   U O (EU O (Lm (U O (W S)))):=by
 let P:=U O (W S);have bO:IJ (Lm P):=isCompact_polar h0;have bP:IA O (Lm P):=convex_polar P;have jd:Lm P=closure (U O (EU O (Lm P))):=
  (GV bO bP).symm
 have A0:(EU O (Lm P)).Finite:=finite_extremePoints_polar S;have cI:J3 (U O (EU O (Lm P))):=
  (A0.isCompact_convexHull (𝕜:=O)).isClosed
 rw [cI.closure_eq] at jd;exact jd
lemma polar_polar_eq {m:Y} (S:M (E m))
  (h0:(0:E m)∈Fq (U O (W S))):
  Lm (Lm (U O (W S)))=U O (W S):=by
 let P:=U O (W S);refine GQ ?_ (fun x hx a ha=>by rw [Fk];exact ha x hx)
 intro x hx;by_contra bL;have mX:J3 P:=(S.finite_toSet.isCompact_convexHull (𝕜:=O)).isClosed;have qR:IA O P:=FU O _;obtain ⟨f,u,hfP,y7⟩:=Kz qR mX bL;have eL:0<u:=by
  have qF:(0:E m)∈P:=FD h0;have:=hfP 0 qF;simpa using this
 let a:E m:=(1/u)•(Gx O (E m)).symm f;have ot:a∈Lm P:=by
  intro y hy;dsimp only [a];rw [FN,Gs];have EG:f y<u:=hfP y hy;rw [KM,inv_mul_le_iff₀ eL];linarith
 have ic:1< N O a x:=by
  dsimp only [a];rw [FN,Gs,KM,
   lt_inv_mul_iff₀ eL]
  linarith
 have b4:N O a x<=1:=by
  rw [Fk];exact hx a ot
 linarith
def dualFace {m:Y} (P F:R (E m)):R (E m):=
 {a∈Lm P | ∀ x∈F,N O a x=1}
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming dualFace→Lt
lemma isExposed_dualFace {m:Y} (S:M (E m))
  (h0:(0:E m)∈Fq (U O (W S)))
  {F:R (E m)} (aJ:F.Nonempty)
  (hF:E5 O (U O (W S)) F)
  (c4:F≠U O (W S)):
  (Lt (U O (W S)) F).Nonempty∧
  E5 O (Lm (U O (W S)))
   (Lt (U O (W S)) F)∧
  Lt (U O (W S)) F≠Lm (U O (W S)):=by
 classical
 let P:=U O (W S);obtain ⟨l,hl⟩:=hF aJ;obtain ⟨ad,hx₀F⟩:=aJ;have xp:l≠0:=by
  intro h0l;apply c4;rw [hl,h0l];ext x;simp
 have eI:0<l ad:=by
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0);obtain ⟨v,hv⟩:∃ v:E m,l v≠0:=by
   by_contra h;push Not at h;exact xp (I2 h)
  let w:E m:=(if 0<l v then (r/(2*‖v‖))•v else (-(r/(2*‖v‖)))•v)
  have v4:v≠0:=fun h=>hv (by simp [h])
  have uM:0<‖v‖:=norm_pos_iff.mpr v4;have jt:w∈Metric.ball 0 r:=by
   dsimp only [w]
   split_ifs
   ·rw [F9,FW,He,FT (by positivity)]
    have:r/(2*‖v‖)*‖v‖=r/2:=by field_simp
    linarith
   ·rw [F9,FW,He,JL,abs_neg,
     JN (by positivity)]
    have:r/(2*‖v‖)*‖v‖=r/2:=by field_simp
    linarith
  have jH:0<l w:=by
   dsimp only [w]
   split_ifs with ni
   ·rw [FC,Fr];positivity
   ·rw [FC,Fr]
    have rr:l v<0:=FH (not_lt.mp ni) hv;have:0<r/(2*‖v‖):=by positivity
    nlinarith
  have v5:l w<=l ad:=by
   rw [hl] at hx₀F;exact hx₀F.2 w (hball jt)
  linarith
 let a6:E m:=(1/l ad)•(Gx O (E m)).symm l;have c8:a6∈Lt P F:=by
  refine ⟨fun y hy=> ?_,fun x hx=> ?_⟩
  ·dsimp only [a6]
   rw [FN,Gs,KM,
    inv_mul_le_iff₀ eI,HP]
   rw [hl] at hx₀F;exact hx₀F.2 y hy
  ·dsimp only [a6]
   rw [FN,Gs];rw [hl] at hx₀F hx;have aq:l x=l ad:=le_antisymm (hx₀F.2 x hx.1) (hx.2 ad hx₀F.1);rw [aq,KM,inv_mul_cancel₀ (FR eI)]
 have ar:(Lt P F).Nonempty:=⟨a6,c8⟩;have jl:Lt P F≠Lm P:=by
  intro aq;have bD:(0:E m)∈Lm P:=FD (Lo S);rw [←aq] at bD;have:=bD.2 ad hx₀F;simp at this
 let SF:M (E m):=S.filter (·∈F)
 have qX:(SF:R (E m))=(S:R (E m))∩F:=by
  ext s;simp [SF]
 have bw:F=U O (W SF):=by
  rw [qX];exact Lf S hF
 have b3:SF.Nonempty:=by
  by_contra au;rw [Fm.mp au,GS,Gp] at bw;rw [bw] at hx₀F;exact hx₀F
 let xF:E m:=((SF.card:O)⁻¹)•∑s∈SF,s;have gr:xF∈F:=by
  rw [bw,FQ];have a5:(0:O)<SF.card:=Nat.cast_pos.mpr (M.card_pos.mpr b3);refine ⟨fun _=>(SF.card:O)⁻¹,fun _ _=>inv_nonneg.mpr (K7 _), ?_, ?_⟩
  ·rw [Gd,HD,mul_inv_cancel₀ (FR a5)]
  ·rw [Fv _ _
    (by rw [Gd,HD,mul_inv_cancel₀ (FR a5)])]
   simp [xF,JS]
 have dm:E5 O (Lm P) (Lt P F):=by
  intro _;refine ⟨Gx O (E m) xF, ?_⟩;ext a;simp only [Lt,Gu,IT];constructor
  ·intro ⟨ha_pol,r7⟩
   refine ⟨ha_pol,fun b hb=> ?_⟩
   rw [Fk a xF,r7 xF gr,Fk b xF];exact hb xF (hF.subset gr)
  ·intro ⟨ha_pol,hamax⟩
   have As:N O a xF=1:=by
    have h1:N O xF a<=1:=by
     rw [Fk];exact ha_pol xF (hF.subset gr)
    have h2:N O xF a6<=N O xF a:=hamax a6 c8.1;rw [Fk a6 xF,c8.2 xF gr] at h2;rw [Fk];linarith
   refine ⟨ha_pol,fun x hx=> ?_⟩
   have ak:∀ s∈SF,N O a s=1:=by
    intro s hs;by_contra uG;have a3:N O a s<1:=
     FH (ha_pol s (EV O _ (G2 _ S hs))) uG
    have cr:∑t∈SF,N O a t<∑_t∈SF,(1:O):=
     Ix
      (fun t ht=>ha_pol t (EV O _ (G2 _ S ht)))
      ⟨s,hs,a3⟩
    have a5:(0:O)<SF.card:=Nat.cast_pos.mpr (M.card_pos.mpr b3);have cH:N O a xF=(SF.card:O)⁻¹*∑t∈SF,N O a t:=by
     dsimp only [xF];rw [Fy,Jz]
    rw [As] at cH;simp only [Gd,HD,HP] at cr;have:(SF.card:O)*1=∑t∈SF,N O a t:=by
     have dF:=E8 ((SF.card:O)*·) cH
     rw [mul_inv_cancel_left₀ (FR a5)] at dF;exact dF
    linarith
   rw [bw,FQ] at hx;obtain ⟨w,dH,b7,rfl⟩:=hx;rw [Fv _ _ b7,Jz]
   calc
    ∑s∈SF,N O a (w s•s)
     =∑s∈SF,w s*N O a s:=by
      refine E0 rfl fun s _=>by rw [Fy]
    _=∑s∈SF,w s*1:=
      E0 rfl fun s hs=>by rw [ak s hs]
    _=1:=by simp only [HP];exact b7
 exact ⟨ar,dm,jl⟩
lemma dualFace_dualFace {m:Y} (S:M (E m))
  (h0:(0:E m)∈Fq (U O (W S)))
  {F:R (E m)} (aJ:F.Nonempty)
  (hF:E5 O (U O (W S)) F)
  (c4:F≠U O (W S)):
  Lt (Lm (U O (W S)))
   (Lt (U O (W S)) F)=F:=by
 let P:=U O (W S);obtain ⟨l,hl⟩:=hF aJ;obtain ⟨ad,hx₀F⟩:=aJ;have xp:l≠0:=by
  intro h0l;apply c4;rw [hl,h0l];ext x;simp
 have eI:0<l ad:=by
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0);obtain ⟨v,hv⟩:∃ v:E m,l v≠0:=by
   by_contra h;push Not at h;exact xp (I2 h)
  have v4:v≠0:=fun h=>hv (by simp [h])
  have uM:0<‖v‖:=norm_pos_iff.mpr v4;let w:E m:=if 0<l v then (r/(2*‖v‖))•v else (-(r/(2*‖v‖)))•v
  have jt:w∈Metric.ball 0 r:=by
   dsimp only [w];split_ifs
   ·rw [F9,FW,He,FT (by positivity)]
    have:r/(2*‖v‖)*‖v‖=r/2:=by field_simp
    linarith
   ·rw [F9,FW,He,JL,abs_neg,
     JN (by positivity)]
    have:r/(2*‖v‖)*‖v‖=r/2:=by field_simp
    linarith
  have jH:0<l w:=by
   dsimp only [w];split_ifs with ni
   ·rw [FC,Fr];positivity
   ·rw [FC,Fr]
    have rr:l v<0:=FH (not_lt.mp ni) hv;have:0<r/(2*‖v‖):=by positivity
    nlinarith
  rw [hl] at hx₀F;linarith [hx₀F.2 w (hball jt)]
 let a6:E m:=(1/l ad)•(Gx O (E m)).symm l;have c8:a6∈Lt P F:=by
  refine ⟨fun y hy=> ?_,fun x hx=> ?_⟩
  ·dsimp only [a6]
   rw [FN,Gs,KM,
    inv_mul_le_iff₀ eI,HP]
   rw [hl] at hx₀F;exact hx₀F.2 y hy
  ·dsimp only [a6]
   rw [FN,Gs];rw [hl] at hx₀F hx;have aq:l x=l ad:=le_antisymm (hx₀F.2 x hx.1) (hx.2 ad hx₀F.1);rw [aq,KM,inv_mul_cancel₀ (FR eI)]
 ext x;simp only [Lt,Gu,polar_polar_eq S h0];constructor
 ·intro ⟨bL,hxall⟩
  have h1:N O x a6=1:=hxall a6 c8;rw [Fk] at h1;dsimp only [a6] at h1;rw [FN,Gs,KM,
   inv_mul_eq_one₀ (FR eI)] at h1
  rw [hl] at hx₀F ⊢;exact ⟨bL,fun y hy=>by rw [←h1];exact hx₀F.2 y hy⟩
 ·intro du
  exact ⟨hF.subset du,fun a ha=>by rw [Fk];exact ha.2 x du⟩
lemma dim_add_dim_dualFace {m:Y} (S:M (E m))
  (h0:(0:E m)∈Fq (U O (W S)))
  {F:R (E m)} (aJ:F.Nonempty)
  (hF:E5 O (U O (W S)) F)
  (c4:F≠U O (W S)):
  X F+X (Lt (U O (W S)) F)+1=m:=by
 classical
 let P:=U O (W S);let G:=Lt P F;obtain ⟨cR,bv,hGprop⟩:=isExposed_dualFace S h0 aJ hF c4;obtain ⟨ad,hx₀F⟩:=aJ;obtain ⟨a6,ha₀G⟩:=cR;have nt:E2 O F=E2 O {ad} ⊔ Fg O F:=by
  apply le_antisymm
  ·rw [FZ]
   intro x hx;have:x=ad+(x-ad):=by abel
   rw [this];exact JY (Gm (Fz ad))
    (FG O hx hx₀F)
  ·refine sup_le (Kq (FA.mpr hx₀F)) ?_
   rw [Hb,FZ];rintro _ ⟨x,hx,y,hy,rfl⟩;exact Ia _ (Gm hx) (Gm hy)
 have e7:Disjoint (E2 O {ad}) (Fg O F):=by
  rw [ET.disjoint_def];intro v vi hv2;rw [G8] at vi;obtain ⟨c,rfl⟩:=vi;have lX:N O a6 (c•ad)=0:=by
   have:Fg O F<=(E2 O {a6})ᗮ:=by
    rw [Hb,FZ];rintro _ ⟨x,hx,y,hy,rfl⟩;change x-y∈(E2 O {a6})ᗮ;rw [Fh];rw [F8,ha₀G.2 x hx,ha₀G.2 y hy,G5]
   have mG:=this hv2;rw [Fh] at mG;exact mG
  rw [Fy,ha₀G.2 ad hx₀F,HP] at lX;simp [lX]
 have pY:ad≠0:=by
  intro h;have:=ha₀G.2 ad hx₀F;rw [h,Hw] at this;norm_num at this
 have m9:Fl O (E2 O F)=X F+1:=by
  rw [nt];have kq:=HG (E2 O {ad}) (Fg O F);have Ba:(E2 O {ad} ⊓ Fg O F)=⊥:=e7.eq_bot;rw [Ba,Hd,GZ,FP pY] at kq;rw [kq,H0];rfl
 have rH:Fg O G=(E2 O F)ᗮ:=by
  apply le_antisymm
  ·rw [Hb,FZ]
   rintro _ ⟨a,ha,b,hb,rfl⟩;change a-b∈(E2 O F)ᗮ;rw [IV];intro v hv;refine IW (fun x hx=> ?_) (by simp)
    (fun x y _ _ hx hy=>by rw [GN,hx,hy,GZ])
    (fun c x _ hx=>by rw [FN,hx,mul_zero]) hv
   rw [Fk,HM,ha.2 x hx,hb.2 x hx,G5]
  ·
   let ay:M (E m):=(finite_extremePoints_polar S).toFinset;have aH:Lm P=U O (W ay):=by
    simpa [ay] using polar_eq_convexHull_extremePoints S h0
   let AG:M (E m):=ay.filter (·∈G)
   have iV:G=U O (W AG):=by
    have h1:E5 O (U O (W ay)) G:=by rwa [←aH]
    have h2:=Lf ay h1;have bU:(AG:R (E m))=(ay:R (E m))∩G:=by ext a;simp [AG]
    rwa [bU]
   have r1:AG.Nonempty:=by
    by_contra au;have qP:G=∅:=by
     rw [iV,Fm.mp au,GS,Gp]
    have:a6∈G:=ha₀G;rw [qP] at this;exact this
   let aG:E m:=((AG.card:O)⁻¹)•∑a∈AG,a;have gh:aG∈G:=by
    rw [iV,FQ];have a5:(0:O)<AG.card:=Nat.cast_pos.mpr (M.card_pos.mpr r1);have sD:∑_a∈AG,(AG.card:O)⁻¹=1:=by
     rw [Gd,HD,mul_inv_cancel₀ (FR a5)]
    refine ⟨fun _=>(AG.card:O)⁻¹,fun _ _=>inv_nonneg.mpr (K7 _),sD, ?_⟩
    rw [Fv _ _ sD];simp [aG,JS]
   have kT:∀ s∈S,s∉F ->N O aG s<1:=by
    intro s hs hnsF;have b4:N O aG s<=1:=gh.1 s (EV O _ hs);refine FH b4 ?_;intro aq;apply hnsF;rw [←dualFace_dualFace S h0 ⟨ad,hx₀F⟩ hF c4];refine ⟨by rw [polar_polar_eq S h0];exact EV O _ hs,fun a ha=> ?_⟩
    have sZ:∀ b∈AG,N O b s=1:=by
     intro b hb;by_contra uG;have a3:N O b s<1:=
      FH ((ES.mp hb).2.1 s (EV O _ hs)) uG
     have cr:∑t∈AG,N O t s<∑_t∈AG,(1:O):=
      Ix
       (fun t ht=>(ES.mp ht).2.1 s (EV O _ hs))
       ⟨b,hb,a3⟩
     have a5:(0:O)<AG.card:=Nat.cast_pos.mpr (M.card_pos.mpr r1);have cH:N O aG s=(AG.card:O)⁻¹*∑t∈AG,N O t s:=by
      dsimp only [aG];rw [FN,sum_inner]
     rw [aq] at cH;simp only [Gd,HD,HP] at cr;have:(AG.card:O)*1=∑t∈AG,N O t s:=by
      have dF:=E8 ((AG.card:O)*·) cH
      rw [mul_inv_cancel_left₀ (FR a5)] at dF;exact dF
     linarith
    change a∈G at ha;rw [iV,FQ] at ha;obtain ⟨w,dH,b7,rfl⟩:=ha;rw [Fk,Fv _ _ b7,sum_inner]
    calc
     ∑b∈AG,N O (w b•b) s
      =∑b∈AG,w b*N O b s:=
       E0 rfl fun b _=>by rw [FN]
     _=∑b∈AG,w b*1:=E0 rfl fun b hb=>by rw [sZ b hb]
     _=1:=by simp only [HP];exact b7
   intro u hu;let el:=S.filter (·∉F)
   have lK:∃ ε:O,0<ε∧∀ s∈el,ε* |N O u s| <=1-N O aG s:=by
    by_cases cp:el.Nonempty
    ·let mM:=el.sup' cp (fun s=> |N O u s| +1)
     let δ:=el.inf' cp (fun s=>1-N O aG s)
     have hM:0< mM:=by
      obtain ⟨s,hs⟩:=cp;have h1:0< |N O u s| +1:=by positivity
      exact JF h1 (Hn (f:=fun s=> |N O u s| +1) hs)
     have zK:0<δ:=by
      rw [IZ];intro s hs;have h:=ES.mp hs;linarith [kT s h.1 h.2]
     refine ⟨δ/mM,by positivity,fun s hs=> ?_⟩
     have h1: |N O u s| <=mM:=
      le_trans (by linarith) (Hn (f:=fun s=> |N O u s| +1) hs)
     have h2:δ<=1-N O aG s:=JA (f:=fun s=>1-N O aG s) hs
     calc
      δ/mM* |N O u s| <=δ/mM*mM:=Fn h1 (by positivity)
      _=δ:=by field_simp
      _<=1-N O aG s:=h2
    ·exact ⟨1,Hl,fun s hs=>(cp ⟨s,hs⟩).elim⟩
   obtain ⟨ε,hε_pos,hε_bound⟩:=lK;have wP:aG+ε•u∈G:=by
    refine ⟨?_,fun x hx=> ?_⟩
    ·rw [polar_convexHull]
     intro s hs;have ds:N O (aG+ε•u) s=N O aG s+ε*N O u s:=by
      rw [GN,FN u s ε]
     rw [ds];by_cases BJ:s∈F
     ·have BS:N O u s=0:=by
       rw [Fk];exact hu s (Gm BJ)
      rw [gh.2 s BJ,BS,mul_zero,GZ]
     ·have hb:=hε_bound s (ES.mpr ⟨hs,BJ⟩)
      have h1:ε*N O u s<=ε* |N O u s| :=
       Fn (Kg _) hε_pos.le
      linarith
    ·have ds:N O (aG+ε•u) x=N O aG x+ε*N O u x:=by
      rw [GN,FN u x ε]
     rw [ds,gh.2 x hx];have BT:N O u x=0:=by
      rw [Fk];exact hu x (Gm hx)
     rw [BT,mul_zero,GZ]
   have aj:ε•u∈Fg O G:=by
    have:ε•u=(aG+ε•u) -ᵥ aG:=by simp [Gr]
    rw [this];exact FG O wP gh
   have:u=ε⁻¹•(ε•u):=by rw [inv_smul_smul₀ (FR hε_pos)]
   rw [this];exact F1 _ _ aj
 have aS:=GO (E2 O F);rw [Fi,m9,←rH] at aS;have w5:X G=Fl O (Fg O G):=rfl;rw [←w5] at aS;dsimp only [G,P] at aS;omega
lemma exists_facet_of_dim_pos {m:Y} (hm:1<=m) (S:M (E m))
  (h0:(0:E m)∈Fq (U O (W S))):
  ∃ G:R (E m),G.Nonempty∧E5 O (U O (W S)) G∧X G=m-1:=by
 classical
 let P:=U O (W S);let ay:M (E m):=(finite_extremePoints_polar S).toFinset;have aH:Lm P=U O (W ay):=by
  simpa [ay] using polar_eq_convexHull_extremePoints S h0
 have n0:ay.Nonempty:=by
  by_contra au;have lq:Lm P=∅:=by
   rw [aH,Fm.mp au,GS,Gp]
  have bD:(0:E m)∈Lm P:=FD (Lo S);rw [lq] at bD;exact bD
 obtain ⟨a,ha_mem,ha_max⟩:=M.exists_max_image ay (fun x=>‖x‖^2) n0
 have tD:a≠0:=by
  intro sU;obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp
   (mem_interior_iff_mem_nhds.mp (Lo S))
  let e0:E m:=EZ ⟨0,by omega⟩ (r/2)
  have rb:e0∈Lm P:=hball (by
   rw [F9,FW];have a4:‖e0‖=r/2:=by
    dsimp only [e0];rw [IK,FT (by positivity)]
   linarith)
  rw [aH,FQ] at rb;obtain ⟨w,dH,b7,he0_eq⟩:=rb;have uL:∀ b∈ay,b=0:=by
   intro b hb;have b4:‖b‖^2<=‖a‖^2:=ha_max b hb;rw [sU,norm_zero,zero_pow two_ne_zero] at b4;exact norm_eq_zero.mp (le_antisymm (by nlinarith [G0 b]) (G0 b))
  have oS:e0=0:=by
   rw [←he0_eq,Fv _ _ b7];exact G6 fun b hb=>by simp [uL b hb]
  have wf:=E8 (fun f:E m=>f ⟨0,by omega⟩) oS
  simp [e0] at wf;linarith
 have os:E5 O (Lm P) {a}:=by
  intro _;refine ⟨Gx O (E m) a, ?_⟩;ext x;simp only [Fu,Gu,IT];constructor
  ·intro iG
   rw [iG];refine ⟨aH ▸ EV O _ ha_mem,fun y hy=> ?_⟩
   rw [aH,FQ] at hy;obtain ⟨w,dH,b7,rfl⟩:=hy;rw [Fv _ _ b7,Jz]
   calc
    ∑b∈ay,N O a (w b•b)
     =∑b∈ay,w b*N O a b:=
      E0 rfl fun b _=>by rw [Fy]
    _<=∑b∈ay,w b*(‖a‖*‖b‖):=
      FY fun b hb=>Fn (real_inner_le_norm a b) (dH b hb)
    _<=∑b∈ay,w b*‖a‖^2:=by
      refine FY fun b hb=>Fn ?_ (dH b hb)
      have b4:‖b‖^2<=‖a‖^2:=ha_max b hb;have sx:‖b‖<=‖a‖:=by nlinarith [G0 a,G0 b]
      nlinarith [G0 a]
    _=N O a a:=by
      rw [←GK,b7,HQ,HE]
  ·intro ⟨hxpol,hxmax⟩
   have lg:‖a‖^2<=N O a x:=by
    rw [←HE];exact hxmax a (aH ▸ EV O _ ha_mem)
   have Bs:‖x‖<=‖a‖:=by
    rw [aH,FQ] at hxpol;obtain ⟨w,dH,b7,rfl⟩:=hxpol;rw [Fv _ _ b7]
    calc
     ‖∑b∈ay,w b•b‖
      ≤∑b∈ay,‖w b•b‖:=norm_sum_le _ _
     _=∑b∈ay,w b*‖b‖:=E0 rfl fun b hb=>by
       rw [He,FT (dH b hb)]
     _<=∑b∈ay,w b*‖a‖:=FY fun b hb=>
       Fn (by nlinarith [ha_max b hb,G0 a,G0 b]) (dH b hb)
     _=‖a‖:=by rw [←GK,b7,HQ]
   have ax:‖x-a‖^2<=0:=by
    rw [norm_sub_sq_real];rw [Fk] at lg;nlinarith [G0 x,G0 a]
   exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by nlinarith [G0 (x-a)]) (G0 _)))
 have vQ:({a}:R (E m))≠Lm P:=by
  intro aq;have bD:(0:E m)∈Lm P:=FD (Lo S);rw [←aq] at bD;exact tD bD.symm
 have nX:(0:E m)∈Fq (U O (W ay)):=by
  rw [←aH];exact Lo S
 have l9:E5 O (U O (W ay)) {a}:=by rwa [←aH]
 have jZ:({a}:R (E m))≠U O (W ay):=by rwa [←aH]
 obtain ⟨cR,bv,_⟩:=isExposed_dualFace ay nX (Fs a) l9 jZ;have n8:=dim_add_dim_dualFace ay nX (Fs a) l9 jZ;have t3:X ({a}:R (E m))=0:=by simp [X]
 rw [t3,Hx] at n8;have fh:Lm (U O (W ay))=P:=by
  rw [←aH];exact polar_polar_eq S h0
 rw [fh] at bv;exact ⟨Lt (U O (W ay)) {a},cR,bv,by omega⟩
lemma exists_exposed_face_of_dim_le {n:Y} (S:M (E n)) (k:Y)
  (hk:k<=X (U O (W S))) (b5:S.Nonempty):
  ∃ F:R (E n),F.Nonempty∧E5 O (U O (W S)) F∧X F=k:=by
 classical
 have qv:∀ r:Y,∀ T:M (E n),T.Nonempty→
   X (U O (W T))=k+r→
   ∃ F:R (E n),F.Nonempty∧E5 O (U O (W T)) F∧X F=k:=by
  intro r
  induction r with
  | zero=>
   intro T oi bd;obtain ⟨t,ht⟩:=oi;refine ⟨U O (W T),⟨t,EV O _ ht⟩,
    fun _=>⟨0,by ext x;simp⟩,by omega⟩
  | succ r ih=>
   intro T oi bd;obtain ⟨T',φ,h0,hdim',_,aa,ai,an,_⟩:=
    Ll T oi bd
   obtain ⟨G',hG'ne,hG'exp,hG'X⟩:=
    exists_facet_of_dim_pos (by omega) T' h0
   let G:=φ '' G';have cR:G.Nonempty:=hG'ne.image φ;have bv:E5 O (U O (W T)) G:=
    (ai G' hG'exp.subset).mp hG'exp
   have n8:X G=k+r:=by
    dsimp only [G];rw [an,hG'X];omega
   let TG:M (E n):=T.filter (·∈G)
   have eX:U O (W TG)=G:=by
    have bU:(TG:R (E n))=(T:R (E n))∩G:=by ext x;simp [TG]
    rw [bU];exact (Lf T bv).symm
   have wI:TG.Nonempty:=by
    by_contra h;rw [Fm.mp h,GS,Gp] at eX;obtain ⟨g,hg⟩:=cR;rw [←eX] at hg;exact hg
   obtain ⟨F,aJ,aD,aF⟩:=ih TG wI (by rwa [eX])
   rw [eX] at aD;exact ⟨F,aJ,Lh T bv aD,aF⟩
 exact qv (X (U O (W S))-k) S b5 (by omega)
end
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming polar→Ln,zero_mem_interior_polar→Lp,finite_extremePoints_polar→Lq,polar_eq_convexHull_extremePoints→Lr,polar_polar_eq→Ls,dualFace→Lu,isExposed_dualFace→Lv,dualFace_dualFace→Lw,dim_add_dim_dualFace→Lx
section
lemma isExposed_inter_of_isExposed {n:Y} {P bf bp:R (E n)}
  (be:E5 O P bf) (bs:E5 O P bp):
  E5 O P (bf∩bp):=by
 intro ar;obtain ⟨ad,hx₀₁,hx₀₂⟩:=ar;obtain ⟨l₁,hl₁⟩:=be ⟨ad,hx₀₁⟩;obtain ⟨l₂,hl₂⟩:=bs ⟨ad,hx₀₂⟩;refine ⟨l₁+l₂, ?_⟩;have fC:∀ v:E n,(l₁+l₂) v=l₁ v+l₂ v:=fun _=>rfl
 ext x;simp only [I7,Gu];rw [hl₁] at hx₀₁ ⊢;rw [hl₂] at hx₀₂ ⊢;constructor
 ·rintro ⟨⟨bL,kx⟩,⟨_,hx2⟩⟩
  refine ⟨bL,fun y hy=> ?_⟩
  rw [fC,fC];linarith [kx y hy,hx2 y hy]
 ·intro ⟨bL,cC⟩
  have DS:l₁ x<=l₁ ad:=hx₀₁.2 x bL;have ut:l₂ x<=l₂ ad:=hx₀₂.2 x bL;have lg:l₁ ad+l₂ ad<=l₁ x+l₂ x:=by
   have:=cC ad hx₀₁.1;rwa [fC,fC] at this
  have AQ:l₁ x=l₁ ad:=by linarith
  have AR:l₂ x=l₂ ad:=by linarith
  exact ⟨⟨bL,fun y hy=>by rw [AQ];exact hx₀₁.2 y hy⟩,
   ⟨bL,fun y hy=>by rw [AR];exact hx₀₂.2 y hy⟩⟩
lemma isExposed_singleton_of_mem_extremePoints {n:Y} (S:M (E n)) {v:E n}
  (hv:v∈EU O (U O (W S))):
  E5 O (U O (W S)) {v}:=by
 classical
 let P:=U O (W S);have qC:v∈S:=Fj.mp (Ga hv);let Q:=U O ((S.erase v:M (E n)):R (E n));have Er:v∉Q:=by
  intro dX;have j2:IA O (P\{v}):=
   (FU O _).mem_extremePoints_iff_convex_sdiff.mp hv |>.2
  have ax:((S.erase v:M (E n)):R (E n))⊆P\{v}:=by
   intro x hx;have lE:=EX.mp (Fj.mp hx);exact ⟨EV O _ (Fj.mpr lE.2),lE.1⟩
  have wE:Q⊆P\{v}:=Ii ax j2;exact (wE dX).2 rfl
 have mY:J3 Q:=((S.erase v).finite_toSet.isCompact_convexHull (𝕜:=O)).isClosed;have qT:IA O Q:=FU O _;obtain ⟨l,c,hlQ,ni⟩:=Kz qT mY Er;intro _;refine ⟨l, ?_⟩;ext x;simp only [Fu,Gu];have ll:∀ y∈P,l y<=l v:=by
  intro y hy;dsimp only [P] at hy;rw [FQ] at hy;obtain ⟨w,dH,b7,rfl⟩:=hy;rw [Fv _ _ b7,HJ]
  calc
   ∑s∈S,l (w s•s)
    =∑s∈S,w s*l s:=E0 rfl fun s _=>by rw [FC,Fr]
   _<=∑s∈S,w s*l v:=by
    refine FY fun s hs=>Fn ?_ (dH s hs)
    by_cases sE:s=v
    ·rw [sE]
    ·have Eh:s∈Q:=EV O _ (Fj.mpr (EX.mpr ⟨sE,hs⟩))
     linarith [hlQ s Eh]
   _=l v:=by rw [←GK,b7,HQ]
 constructor
 ·rintro rfl
  exact ⟨hv.1,ll⟩
 ·intro ⟨bL,hxmax⟩
  have DT:l x=l v:=le_antisymm (ll x bL) (hxmax v hv.1);by_contra zE;rw [FQ] at bL;obtain ⟨w,dH,b7,hx_cm⟩:=bL;have nh:∃ s∈S,s≠v∧0<w s:=by
   by_contra eC
   push Not at eC
   have ep:w v=1:=by
    rw [←b7];symm;refine Gf v (fun s hs sE=> ?_) (fun h=>(h qC).elim)
    exact le_antisymm (eC s hs sE) (dH s hs)
   have rL:x=v:=by
    rw [←hx_cm,Fv _ _ b7];rw [Gf v (fun s hs sE=> ?_) (fun h=>(h qC).elim)]
    ·simp [ep]
    ·have:w s=0:=le_antisymm (eC s hs sE) (dH s hs)
     simp [this]
   exact zE rL
  obtain ⟨s₀,hs₀S,hs₀ne,hws₀⟩:=nh;have bb:l s₀<l v:=by
   have u7:s₀∈Q:=EV O _ (Fj.mpr (EX.mpr ⟨hs₀ne,hs₀S⟩));linarith [hlQ s₀ u7]
  have a3:l x<l v:=by
   rw [←hx_cm,Fv _ _ b7,HJ]
   calc
    ∑s∈S,l (w s•s)
     =∑s∈S,w s*l s:=E0 rfl fun s _=>by rw [FC,Fr]
    _<∑s∈S,w s*l v:=
      Ix (fun s hs=>Fn (ll s (EV O _ hs)) (dH s hs))
       ⟨s₀,hs₀S,JP bb hws₀⟩
    _=l v:=by rw [←GK,b7,HQ]
  linarith
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming isExposed_singleton_of_mem_extremePoints→Ly
lemma extremePoints_exposed_eq {n:Y} {P F:R (E n)} (hF:E5 O P F):
  EU O F=EU O P∩F:=by
 ext x;constructor
 ·intro hx
  refine ⟨⟨hF.subset hx.1,fun y hy z hz hxseg=> ?_⟩,hx.1⟩
  obtain ⟨l,hl⟩:=hF ⟨x,hx.1⟩;obtain ⟨a,b,ha,hb,al,aC⟩:=hxseg;have du:=hx.1;rw [hl] at du;have EI:l y<=l x:=du.2 y hy;have DU:l z<=l x:=du.2 z hz;have kf:a*l y+b*l z=l x:=by
   have:=E8 l aC;simpa [Ge,FC,Fr] using this
  have lk:l y=l x:=by
   have h1:0<=a*(l x-l y):=H3 ha.le (by linarith)
   have h2:0<=b*(l x-l z):=H3 hb.le (by linarith)
   have h3:a*(l x-l y)+b*(l x-l z)=0:=by linear_combination l x*al-kf
   have h4:a*(l x-l y)=0:=by linarith
   have h5:=(mul_eq_zero.mp h4).resolve_left (FR ha);linarith
  have uw:l z=l x:=by
   have h1:0<=a*(l x-l y):=H3 ha.le (by linarith)
   have h2:0<=b*(l x-l z):=H3 hb.le (by linarith)
   have h3:a*(l x-l y)+b*(l x-l z)=0:=by linear_combination l x*al-kf
   have h4:b*(l x-l z)=0:=by linarith
   have h5:=(mul_eq_zero.mp h4).resolve_left (FR hb);linarith
  have B5:y∈F:=by rw [hl];exact ⟨hy,fun w hw=>by rw [lk];exact du.2 w hw⟩
  have vC:z∈F:=by rw [hl];exact ⟨hz,fun w hw=>by rw [uw];exact du.2 w hw⟩
  exact hx.2 B5 vC ⟨a,b,ha,hb,al,aC⟩
 ·intro ⟨bL,du⟩
  exact ⟨du,fun y hy z hz hxseg=>bL.2 (hF.subset hy) (hF.subset hz) hxseg⟩
lemma dim_eq_zero_iff_exists_singleton {n:Y} {F:R (E n)} (aJ:F.Nonempty):
  X F=0↔∃ x,F={x}:=by
 constructor
 ·intro h0
  obtain ⟨ad,hx₀⟩:=aJ;have k1:Fg O F=⊥:=ET.finrank_eq_zero.mp h0;refine ⟨ad,GQ (fun x hx=> ?_) (FA.mpr hx₀)⟩
  have aj:x-ad∈(⊥:ET O (E n)):=k1 ▸ FG O hx hx₀;rw [ET.mem_bot] at aj;exact sub_eq_zero.mp aj
 ·rintro ⟨x,rfl⟩
  simp [X]
lemma dim_one_polytope_structure {n:Y} (S:M (E n))
  (bd:X (U O (W S))=1):
  ∃ a b:E n,a≠b∧
   EU O (U O (W S))={a,b}∧
   (∀ F:R (E n),F.Nonempty ->E5 O (U O (W S)) F→
    F≠U O (W S) ->F={a}∨F={b})∧
   E5 O (U O (W S)) {a}∧
   E5 O (U O (W S)) {b}:=by
 classical
 have b5:S.Nonempty:=by
  by_contra h;rw [Fm.mp h,GS,Gp,
   X,vectorSpan_empty,Hd] at bd
  omega
 obtain ⟨S',φ,h0,hdim',ag,aa,ai,_,aM⟩:=
  Ll S b5 bd
 let P':=U O (W S');have r5:S'.Nonempty:=by
  by_contra h;have qF:(0:E 1)∈P':=FD h0;rw [show P'=∅ by simp [P',Fm.mp h]] at qF
  exact qF
 obtain ⟨a',ha'S,ha'min⟩:=M.exists_min_image S' (fun x:E 1=>x 0) r5
 obtain ⟨b',hb'S,hb'max⟩:=M.exists_max_image S' (fun x:E 1=>x 0) r5
 have wK:a' 0<b' 0:=by
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0);have pi:EZ (0:Fw 1) (r/2)∈P':=hball (by
   rw [F9,FW,IK,FT (by positivity)]
   linarith)
  have ph:EZ (0:Fw 1) (-(r/2))∈P':=hball (by
   rw [F9,FW,IK,JL,abs_neg,
    JN (by positivity)]
   linarith)
  have xs:∀ x∈P',x 0<=b' 0:=by
   intro x hx;dsimp only [P'] at hx;rw [FQ] at hx;obtain ⟨w,dH,b7,rfl⟩:=hx;rw [Fv _ _ b7];simp only [Ke];have bZ:(∑s∈S',w s•s) 0=∑s∈S',w s*s 0:=by
    simp [IH,Fr]
   rw [bZ]
   calc
    ∑s∈S',w s*s 0<=∑s∈S',w s*b' 0:=
      FY fun s hs=>Fn (hb'max s hs) (dH s hs)
    _=b' 0:=by rw [←GK,b7,HQ]
  have wR:∀ x∈P',a' 0<=x 0:=by
   intro x hx;dsimp only [P'] at hx;rw [FQ] at hx;obtain ⟨w,dH,b7,rfl⟩:=hx;rw [Fv _ _ b7];simp only [Ke];have bZ:(∑s∈S',w s•s) 0=∑s∈S',w s*s 0:=by
    simp [IH,Fr]
   rw [bZ]
   calc
    a' 0=∑s∈S',w s*a' 0:=by rw [←GK,b7,HQ]
    _<=∑s∈S',w s*s 0:=
      FY fun s hs=>Fn (ha'min s hs) (dH s hs)
  have h1:=xs _ pi;have h2:=wR _ ph;simp only [PiLp.single_apply,if_true] at h1 h2;linarith
 have ex:P'={x:E 1 | a' 0<=x 0∧x 0<=b' 0}:=by
  ext x;simp only [Gu];constructor
  ·intro hx
   dsimp only [P'] at hx;rw [FQ] at hx;obtain ⟨w,dH,b7,rfl⟩:=hx;rw [Fv _ _ b7];simp only [Ke];have bZ:(∑s∈S',w s•s) 0=∑s∈S',w s*s 0:=by
    simp [IH,Fr]
   rw [bZ];constructor
   ·calc a' 0=∑s∈S',w s*a' 0:=by rw [←GK,b7,HQ]
     _<=∑s∈S',w s*s 0:=
       FY fun s hs=>Fn (ha'min s hs) (dH s hs)
   ·calc∑s∈S',w s*s 0<=∑s∈S',w s*b' 0:=
       FY fun s hs=>Fn (hb'max s hs) (dH s hs)
     _=b' 0:=by rw [←GK,b7,HQ]
  ·intro ⟨ic,qD⟩
   let t:O:=(x 0-a' 0)/(b' 0-a' 0);have k7:0<b' 0-a' 0:=by linarith
   have rG:0<=t:=Jh (by linarith) k7.le
   have vZ:t<=1:=(div_le_one k7).mpr (by linarith)
   have iG:x=(1-t)•a'+t•b':=by
    ext i
    fin_cases i
    change x.ofLp 0=(1-t)*a'.ofLp 0+t*b'.ofLp 0;dsimp only [t];have a4:b' 0-a' 0≠0:=FR k7;field_simp [a4];ring
   rw [iG];exact (FU O _) (EV O _ ha'S) (EV O _ hb'S)
    (by linarith) rG (by ring)
 have i8:EU O P'={a',b'}:=by
  ext x;simp only [I1,Fu];constructor
  ·intro hx
   have lI:=hx.1;rw [ex] at lI;by_contra ar
   push Not at ar
   have mK:a' 0<x 0:=FH lI.1 (fun h=>ar.1 (by ext i;fin_cases i;exact h.symm))
   have qD:x 0<b' 0:=FH lI.2 (fun h=>ar.2 (by ext i;fin_cases i;exact h))
   let t:O:=(x 0-a' 0)/(b' 0-a' 0);have k7:0<b' 0-a' 0:=by linarith
   have rG:0<t:=IN (by linarith) k7
   have vZ:t<1:=(JO k7).mpr (by linarith)
   have vv:x∈GW O a' b':=by
    refine ⟨1-t,t,by linarith,rG,by ring, ?_⟩
    ext i;fin_cases i;change (1-t)*a'.ofLp 0+t*b'.ofLp 0=x.ofLp 0;dsimp only [t];have a4:b' 0-a' 0≠0:=FR k7;field_simp [a4];ring
   have aq:=hx.2 (EV O _ ha'S) (EV O _ hb'S) vv;exact ar.1 aq.symm
  ·rintro (hx | hx)
   ·rw [hx]
    refine ⟨EV O _ ha'S,fun y hy z hz br=> ?_⟩
    rw [ex] at hy hz;obtain ⟨c,d,hc,hd,ie,aC⟩:=br;have lW:=E8 (fun v:E 1=>v 0) aC
    simp only [I6,Iq,Fr] at lW;have h1:0<=c*(y 0-a' 0):=H3 hc.le (by linarith [hy.1])
    have h2:0<=d*(z 0-a' 0):=H3 hd.le (by linarith [hz.1])
    have ym:c*(y 0-a' 0)+d*(z 0-a' 0)=0:=by
     linear_combination lW-a'.ofLp 0*ie
    have h4:c*(y 0-a' 0)=0:=by linarith
    have kE:y 0=a' 0:=by linarith [(mul_eq_zero.mp h4).resolve_left (FR hc)]
    ext i;fin_cases i;exact kE
   ·rw [hx]
    refine ⟨EV O _ hb'S,fun y hy z hz br=> ?_⟩
    rw [ex] at hy hz;obtain ⟨c,d,hc,hd,ie,aC⟩:=br;have lW:=E8 (fun v:E 1=>v 0) aC
    simp only [I6,Iq,Fr] at lW;have h1:0<=c*(b' 0-y 0):=H3 hc.le (by linarith [hy.2])
    have h2:0<=d*(b' 0-z 0):=H3 hd.le (by linarith [hz.2])
    have ym:c*(b' 0-y 0)+d*(b' 0-z 0)=0:=by
     linear_combination b'.ofLp 0*ie-lW
    have h4:c*(b' 0-y 0)=0:=by linarith
    have kE:y 0=b' 0:=by linarith [(mul_eq_zero.mp h4).resolve_left (FR hc)]
    ext i;fin_cases i;exact kE
 have or:a'≠b':=fun h=>KK wK (E8 (fun v:E 1=>v 0) h)
 have rg:E5 O P' {a'}:=
  Ly S' (i8 ▸ FL a' {b'})
 have rh:E5 O P' {b'}:=
  Ly S' (i8 ▸ FM a' (Fz b'))
 have lr:∀ F':R (E 1),F'.Nonempty ->E5 O P' F' ->F'≠P'→
   F'={a'}∨F'={b'}:=by
  intro F' dJ dg iP;obtain ⟨l,hl⟩:=dg dJ;let c:O:=l (EZ 0 1);have fd:∀ x:E 1,l x=c*x 0:=by
   intro x;have hx:x=x 0•EZ 0 1:=by
    ext i;fin_cases i;simp
   conv_lhs=>rw [hx]
   rw [FC,Fr,Hs]
  rcases FV c 0 with hc | hc | hc
  ·left
   rw [hl];ext x;simp only [Gu,Fu];constructor
   ·intro ⟨hxP',hxmax⟩
    rw [ex] at hxP';have h1:=hxmax a' (EV O _ ha'S);rw [fd,fd] at h1;have nM:x 0=a' 0:=by nlinarith [hxP'.1]
    ext i;fin_cases i;exact nM
   ·rintro rfl
    refine ⟨EV O _ ha'S,fun y hy=> ?_⟩
    rw [ex] at hy;rw [fd,fd];nlinarith [hy.1]
  ·exfalso;apply iP
   rw [hl];ext x;simp only [Gu,fd,hc,zero_mul,le_refl,implies_true,and_true]
  ·right
   rw [hl];ext x;simp only [Gu,Fu];constructor
   ·intro ⟨hxP',hxmax⟩
    rw [ex] at hxP';have h1:=hxmax b' (EV O _ hb'S);rw [fd,fd] at h1;have nM:x 0=b' 0:=by nlinarith [hxP'.2]
    ext i;fin_cases i;exact nM
   ·rintro rfl
    refine ⟨EV O _ hb'S,fun y hy=> ?_⟩
    rw [ex] at hy;rw [fd,fd];nlinarith [hy.2]
 refine ⟨φ a',φ b',fun h=>or (ag h), ?_, ?_, ?_, ?_⟩
 ·rw [←aa,aM,i8,R.image_pair]
 ·intro F aJ aD dK
  let F':R (E 1):=φ ⁻¹' F;have r3:F⊆φ '' P':=aa.symm ▸ aD.subset;have gC:φ '' F'=F:=by
   ext x;constructor
   ·rintro ⟨y,hy,rfl⟩;exact hy
   ·intro hx;obtain ⟨y,_,rfl⟩:=r3 hx;exact ⟨y,hx,rfl⟩
  have kL:F'⊆P':=by
   intro y hy;have:φ y∈φ '' P':=r3 hy;obtain ⟨z,hz,hzy⟩:=this;rwa [←ag hzy]
  have dJ:F'.Nonempty:=by
   obtain ⟨x,hx⟩:=aJ;rw [←gC] at hx;obtain ⟨y,hy,_⟩:=hx;exact ⟨y,hy⟩
  have dg:E5 O P' F':=(ai F' kL).mpr (gC.symm ▸ aD);have iP:F'≠P':=fun h=>dK (by rw [←gC,h,aa])
  rcases lr F' dJ dg iP with h1 | h2
  ·left;rw [←gC,h1,Ju]
  ·right;rw [←gC,h2,Ju]
 ·have:=(ai {a'} (FA.mpr (EV O _ ha'S))).mp rg
  simpa [Ju] using this
 ·have:=(ai {b'} (FA.mpr (EV O _ hb'S))).mp rh
  simpa [Ju] using this
lemma diamond_codim_two {m:Y} (hm:2<=m) (S:M (E m))
  (h0:(0:E m)∈Fq (U O (W S)))
  {F:R (E m)} (aJ:F.Nonempty)
  (hF:E5 O (U O (W S)) F) (aF:X F=m-2):
  ∃ ck cl:R (E m),ck≠cl∧
   ck.Nonempty∧E5 O (U O (W S)) ck∧X ck=m-1∧F⊆ck∧
   cl.Nonempty∧E5 O (U O (W S)) cl∧X cl=m-1∧F⊆cl∧
   ∀ G:R (E m),G.Nonempty ->E5 O (U O (W S)) G→
    F⊂G ->G≠U O (W S) ->G=ck∨G=cl:=by
 classical
 let P:=U O (W S);have dB:X P=m:=by
  apply le_antisymm
  ·calc X P<=Fl O (E m):=G4 _
    _=m:=Fi
  ·obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
   have dt:Fg O P=⊤:=by
    rw [IE];intro v _;by_cases hv:v=0
    ·rw [hv];exact GX _
    ·have Es:0<‖v‖:=norm_pos_iff.mpr hv
     let w:E m:=(r/(2*‖v‖))•v;have BW:w∈P:=hball (by
      rw [F9,FW,He,FT (by positivity)]
      have:r/(2*‖v‖)*‖v‖=r/2:=by field_simp
      linarith)
     have aj:w∈Fg O P:=by
      simpa [Gr] using FG O BW (FD h0)
     have:v=(2*‖v‖/r)•w:=by
      dsimp only [w];rw [Gy];field_simp;simp
     rw [this];exact F1 _ _ aj
   unfold X;rw [dt,Im,Fi]
 have dK:F≠P:=fun h=>by rw [h] at aF;change X P=m-2 at aF;omega
 obtain ⟨hFdne,hFdexp,hFdprop⟩:=Lv S h0 aJ hF dK;have z9:X (Lu P F)=1:=by
  have aS:=Lx S h0 aJ hF dK;change X F+X (Lu P F)+1=m at aS;omega
 let ay:M (E m):=(Lq S).toFinset;have aH:Ln P=U O (W ay):=by
  simpa [ay] using Lr S h0
 have bD:(0:E m)∈Fq (U O (W ay)):=by
  rw [←aH];exact Lp S
 let AF:M (E m):=ay.filter (·∈Lu P F)
 have eQ:Lu P F=U O (W AF):=by
  have h1:E5 O (U O (W ay)) (Lu P F):=by rwa [←aH]
  have bU:(AF:R (E m))=(ay:R (E m))∩Lu P F:=by ext x;simp [AF]
  rw [bU];exact Lf ay h1
 obtain ⟨a₁,a₂,ha₁₂,_,hFd_proper,ha₁_expF,ha₂_expF⟩:=
  dim_one_polytope_structure AF (by rwa [←eQ])
 rw [←eQ] at ha₁_expF ha₂_expF;have d8:E5 O (U O (W ay)) {a₁}:=
  Lh ay (aH ▸ hFdexp) ha₁_expF
 have fD:E5 O (U O (W ay)) {a₂}:=
  Lh ay (aH ▸ hFdexp) ha₂_expF
 have eD:({a₁}:R (E m))≠U O (W ay):=fun h=>by
  have j5:X ({a₁}:R (E m))=0:=by simp [X]
  rw [h] at j5;have xU:X (U O (W ay))=m:=by
   have dt:Fg O (U O (W ay))=⊤:=by
    obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp bD);rw [IE];intro v _;by_cases hv:v=0
    ·rw [hv];exact GX _
    ·have Es:0<‖v‖:=norm_pos_iff.mpr hv
     let w:E m:=(r/(2*‖v‖))•v;have hw:w∈U O (W ay):=hball (by
      rw [F9,FW,He,FT (by positivity)]
      have:r/(2*‖v‖)*‖v‖=r/2:=by field_simp
      linarith)
     have aj:w∈Fg O (U O (W ay)):=by
      simpa [Gr] using FG O hw (FD bD)
     have:v=(2*‖v‖/r)•w:=by dsimp only [w];rw [Gy];field_simp;simp
     rw [this];exact F1 _ _ aj
   unfold X;rw [dt,Im,Fi]
  omega
 have eE:({a₂}:R (E m))≠U O (W ay):=fun h=>by
  have j5:X ({a₂}:R (E m))=0:=by simp [X]
  rw [h] at j5;have jN:(0:E m)∈({a₂}:R (E m)):=h ▸ FD bD;have sX:a₁∈({a₂}:R (E m)):=h ▸ d8.subset (Fz a₁);exact ha₁₂ sX
 let ck:=Lu (Ln P) {a₁};let cl:=Lu (Ln P) {a₂};have fh:Ln (U O (W ay))=P:=by
  rw [←aH];exact Ls S h0
 obtain ⟨hG₁ne,hG₁exp,_⟩:=Lv ay bD (Fs a₁) d8 eD;obtain ⟨hG₂ne,hG₂exp,_⟩:=Lv ay bD (Fs a₂) fD eE;have eS:X ck=m-1:=by
  have h:=Lx ay bD (Fs a₁) d8 eD;have sU:X ({a₁}:R (E m))=0:=by simp [X]
  rw [sU,Hx,←aH] at h;change X ck+1=m at h;omega
 have eT:X cl=m-1:=by
  have h:=Lx ay bD (Fs a₂) fD eE;have sU:X ({a₂}:R (E m))=0:=by simp [X]
  rw [sU,Hx,←aH] at h;change X cl+1=m at h;omega
 have s4:F⊆ck:=by
  intro x hx;refine ⟨by rw [Ls S h0];exact hF.subset hx,fun a ha=> ?_⟩
  rw [Fu.mp ha,Fk];exact (ha₁_expF.subset (Fz a₁)).2 x hx
 have s5:F⊆cl:=by
  intro x hx;refine ⟨by rw [Ls S h0];exact hF.subset hx,fun a ha=> ?_⟩
  rw [Fu.mp ha,Fk];exact (ha₂_expF.subset (Fz a₂)).2 x hx
 have gE:ck≠cl:=by
  intro aq;have h1:=Lw ay bD (Fs a₁) d8 eD;have h2:=Lw ay bD (Fs a₂) fD eE;rw [←aH] at h1 h2;have yg:({a₁}:R (E m))={a₂}:=by
   rw [←h1,←h2];change Lu (Ln (Ln P)) ck=Lu (Ln (Ln P)) cl;rw [aq]
  exact ha₁₂ (R.singleton_eq_singleton_iff.mp yg)
 rw [←aH,Ls S h0] at hG₁exp hG₂exp;rw [←aH] at hG₁ne hG₂ne;refine ⟨ck,cl,gE,hG₁ne,hG₁exp,eS,s4,hG₂ne,hG₂exp,eT,s5, ?_⟩;intro G cR bv nI hGprop;obtain ⟨hGdne,hGdexp,_⟩:=Lv S h0 cR bv hGprop;have qO:Lu P G⊆Lu P F:=fun a ha=>
  ⟨ha.1,fun x hx=>ha.2 x (nI.1 hx)⟩
 have vN:Lu P G≠Lu P F:=by
  intro aq;have h1:=Lw S h0 cR bv hGprop;have h2:=Lw S h0 aJ hF dK;rw [aq,h2] at h1;exact nI.2 (subset_of_eq h1.symm)
 have tc:E5 O (Lu P F) (Lu P G):=
  Lj hGdexp qO hFdexp.subset
 rcases hFd_proper (Lu P G) hGdne (by rwa [←eQ]) (by rwa [←eQ]) with h1 | h2
 ·left
  have si:=Lw S h0 cR bv hGprop;rw [h1] at si;exact si.symm
 ·right
  have si:=Lw S h0 cR bv hGprop;rw [h2] at si;exact si.symm
lemma case_k_eq_one:
  ∀ (n:Y) (S:M (E n)),
   1<=n ->2<=S.card ->3<=S.card→
   (∀ x∈S,x∉U O ((S:R (E n))\{x}))→
   EU O (U O (W S))=(S:R (E n))→
   1<=X (U O (W S))→
   ∃ F:R (E n),
    F.Nonempty∧E5 O (U O (W S)) F∧
    X F=1∧
    ((EU O F).ncard=2∨Ih (Faces F≃o Faces (cube 1))):=by
 classical
 intro n S _ aX _ _ _ bd;have b5:S.Nonempty:=M.card_pos.mp (by omega)
 obtain ⟨F,aJ,aD,aF⟩:=exists_exposed_face_of_dim_le S 1 bd b5;let SF:M (E n):=S.filter (·∈F)
 have bw:U O (W SF)=F:=by
  have bU:(SF:R (E n))=(S:R (E n))∩F:=by ext x;simp [SF]
  rw [bU];exact (Lf S aD).symm
 obtain ⟨a,b,al,eh,_,_,_⟩:=dim_one_polytope_structure SF (by rwa [bw])
 rw [bw] at eh;refine ⟨F,aJ,aD,aF,FI ?_⟩;rw [eh,R.ncard_pair al]
inductive QuadFace:Type
 | vert (i:Fw 4)
 | edge (i:Fw 4)
 | top
 deriving Gq
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming QuadFace→LF
def QuadFace.le:LF ->LF ->Prop
 | _, .top=>True
 | .vert i, .vert j=>i=j
 | .edge i, .edge j=>i=j
 | .vert i, .edge j=>i=j∨i=j+1
 | _,_=>False
instance:PartialOrder LF where
 le:=QuadFace.le
 le_refl a:=by cases a<;>simp [QuadFace.le]
 le_trans a b c al cj:=by
  cases a<;>cases b<;>cases c<;>simp [QuadFace.le] at al cj ⊢
  ·exact al.trans cj
  ·subst al;exact cj
  ·subst cj;exact al
  ·exact al.trans cj
 le_antisymm a b al gL:=by
  cases a<;>cases b<;>simp [QuadFace.le] at al gL ⊢
  ·exact al
  ·exact al
lemma faces_iso_quadFace_of_dim_two_card_four {n:Y} (S:M (E n))
  (bd:X (U O (W S))=2)
  (aX:(EU O (U O (W S))).ncard=4):
  Ih (Faces (U O (W S))≃o LF):=by
 classical
 have b5:S.Nonempty:=by
  by_contra h;rw [Fm.mp h,GS,Gp,
   X,vectorSpan_empty,Hd] at bd
  omega
 obtain ⟨S',φ,h0,hdim',ag,aa,ai,an,aM⟩:=
  Ll S b5 bd
 let P:=U O (W S);let P':=U O (W S');have mS:Faces P'≃o Faces P:=
  {toFun:=fun F=>⟨φ '' F.1,F.2.1.image φ,(ai F.1 F.2.2.subset).mp F.2.2⟩
   invFun:=fun F=>
    ⟨φ ⁻¹' F.1,
     by
      obtain ⟨x,hx⟩:=F.2.1;have bL:x∈U O (W S):=F.2.2.subset hx;rw [←aa] at bL;obtain ⟨y,_,rfl⟩:=bL;exact ⟨y,hx⟩,
     (ai (φ ⁻¹' F.1) (fun y hy=>by
      have h1:φ y∈U O (W S):=F.2.2.subset hy;rw [←aa] at h1;obtain ⟨z,hz,hzy⟩:=h1;rwa [←ag hzy])).mpr (by
      have ig:φ '' (φ ⁻¹' F.1)=F.1:=by
       ext x;constructor
       ·rintro ⟨y,hy,rfl⟩;exact hy
       ·intro hx
        have h1:x∈U O (W S):=F.2.2.subset hx;rw [←aa] at h1;obtain ⟨y,_,rfl⟩:=h1;exact ⟨y,hx,rfl⟩
      rw [ig];exact F.2.2)⟩
   left_inv:=fun F=>EW (Jd F.1 ag)
   right_inv:=fun F=>EW (by
    ext x;constructor
    ·rintro ⟨y,hy,rfl⟩;exact hy
    ·intro hx
     have h1:x∈U O (W S):=F.2.2.subset hx;rw [←aa] at h1;obtain ⟨y,_,rfl⟩:=h1;exact ⟨y,hx,rfl⟩)
   map_rel_iff':=fun {bf bp}=>by
    change φ '' bf.1⊆φ '' bp.1↔bf.1⊆bp.1;exact R.image_subset_image_iff ag}
 have r6:(EU O P').Finite:=
  S'.finite_toSet.subset Ga
 let V:M (E 2):=r6.toFinset;have im:(V:R (E 2))=EU O P':=r6.coe_toFinset;have kR:V.card=4:=by
  have h1:(EU O P).ncard=(EU O P').ncard:=by
   dsimp only [P,P'];rw [←aa,aM,Lc _ ag]
  rw [←im,ID] at h1;change (EU O P).ncard=4 at aX;omega
 have bc:P'=U O (W V):=by
  have bO:IJ P':=S'.finite_toSet.isCompact_convexHull (𝕜:=O);have jd:=GV bO (FU O _);have AE:J3 (U O (W V)):=
   (V.finite_toSet.isCompact_convexHull (𝕜:=O)).isClosed
  rw [←im,AE.closure_eq] at jd;exact jd.symm
 have yP:(0:E 2)∈Fq (U O (W V)):=bc ▸ h0;let ql (e:R (E 2)):Prop:=e.Nonempty∧E5 O P' e∧X e=1;let jD (u w:E 2):Prop:=u∈V∧w∈V∧u≠w∧∃ e,ql e∧u∈e∧w∈e;have cJ:∀ e,ql e ->∃ u w:E 2,u∈V∧w∈V∧u≠w∧
   (V:R (E 2))∩e={u,w}∧e=U O {u,w}:=by
  intro e ⟨m7,heexp,hedim⟩;let Ve:=V.filter (·∈e)
  have l8:(Ve:R (E 2))=(V:R (E 2))∩e:=by ext x;simp [Ve]
  have i5:U O (W Ve)=e:=by
   rw [l8];exact (Lf V (bc ▸ heexp)).symm
  obtain ⟨u,w,pP,eh,_,_,_⟩:=dim_one_polytope_structure Ve (by rwa [i5])
  rw [i5,extremePoints_exposed_eq heexp,←im] at eh;have lC:u∈(V:R (E 2))∩e:=by rw [eh];simp
  have vo:w∈(V:R (E 2))∩e:=by rw [eh];simp
  refine ⟨u,w,lC.1,vo.1,pP,eh, ?_⟩;rw [←i5,l8,eh]
 have oK:∀ u∈V,∃ aI aU:E 2,aI≠aU∧jD u aI∧jD u aU∧
   ∀ w,jD u w ->w=aI∨w=aU:=by
  intro u hu;have ve:E5 O (U O (W V)) {u}:=
   Ly V (by rw [←bc,←im];exact hu)
  obtain ⟨cm,bu,he₁₂,he₁ne,he₁exp,he₁dim,hI,he₂ne,he₂exp,he₂dim,iC,huniq⟩:=
   diamond_codim_two (le_refl 2) V yP (Fs u) ve (by simp [X])
  rw [←bc] at he₁exp he₂exp;obtain ⟨a₁,dI,ha₁V,hb₁V,hab₁,hVint₁,he₁_eq⟩:=cJ cm ⟨he₁ne,he₁exp,he₁dim⟩;obtain ⟨a₂,b₂,ha₂V,hb₂V,hab₂,hVint₂,he₂_eq⟩:=cJ bu ⟨he₂ne,he₂exp,he₂dim⟩;have kr:u∈({a₁,dI}:R (E 2)):=hVint₁ ▸ ⟨hu,hI (Fz u)⟩;have ks:u∈({a₂,b₂}:R (E 2)):=hVint₂ ▸ ⟨hu,iC (Fz u)⟩;let aI:=if u=a₁ then dI else a₁
  let aU:=if u=a₂ then b₂ else a₂
  have g2:({a₁,dI}:R (E 2))={u,aI}:=by
   rcases kr with rfl | rfl
   ·simp [aI]
   ·simp [aI,If hab₁,Ir]
  have g3:({a₂,b₂}:R (E 2))={u,aU}:=by
   rcases ks with rfl | rfl
   ·simp [aU]
   ·simp [aU,If hab₂,Ir]
  have vq:aI∈V:=by dsimp only [aI];split_ifs<;>assumption
  have vr:aU∈V:=by dsimp only [aU];split_ifs<;>assumption
  have vg:u≠aI:=by
   dsimp only [aI];rcases kr with rfl | rfl
   ·simp [hab₁]
   ·simp [If hab₁]
  have vh:u≠aU:=by
   dsimp only [aU];rcases ks with rfl | rfl
   ·simp [hab₂]
   ·simp [If hab₂]
  have pV:aI≠aU:=by
   intro aq;apply he₁₂;rw [he₁_eq,he₂_eq,g2,g3,aq]
  have e1:jD u aI:=
   ⟨hu,vq,vg,cm,⟨he₁ne,he₁exp,he₁dim⟩,hI (Fz u),
    (hVint₁.symm ▸ (g2.symm ▸ FM u (Fz aI))).2⟩
  have i2:jD u aU:=
   ⟨hu,vr,vh,bu,⟨he₂ne,he₂exp,he₂dim⟩,iC (Fz u),
    (hVint₂.symm ▸ (g3.symm ▸ FM u (Fz aU))).2⟩
  refine ⟨aI,aU,pV,e1,i2, ?_⟩;intro w ⟨_,kv,pP,e,⟨m7,heexp,hedim⟩,hue,hwe⟩;have yi:({u}:R (E 2))⊂e:=
   ⟨FA.mpr hue,fun h=>pP (Fu.mp (h hwe)).symm⟩
  have t8:e≠U O (W V):=fun h=>by
   rw [←bc] at h;rw [h] at hedim;change X P'=2 at hdim';omega
  rcases huniq e m7 (bc ▸ heexp) yi t8 with rfl | rfl
  ·left
   have:w∈({u,aI}:R (E 2)):=g2 ▸ hVint₁ ▸ ⟨kv,hwe⟩;rcases this with rfl | rfl
   ·exact (pP rfl).elim
   ·rfl
  ·right
   have:w∈({u,aU}:R (E 2)):=g3 ▸ hVint₂ ▸ ⟨kv,hwe⟩;rcases this with rfl | rfl
   ·exact (pP rfl).elim
   ·rfl
 have jW:V.Nonempty:=M.card_pos.mp (by omega)
 obtain ⟨v₀,hv₀⟩:=jW;obtain ⟨v₁,v₃,hv₁₃,hadj01,hadj03,huniq0⟩:=oK v₀ hv₀;have ku:v₁∈V:=hadj01.2.1;have CQ:v₃∈V:=hadj03.2.1;have dY:v₀≠v₁:=hadj01.2.2.1;have dc:v₀≠v₃:=hadj03.2.2.1;let V3:M (E 2):={v₀,v₁,v₃};have q0:V3⊆V:=by
  intro x hx;simp only [V3,GU,G3] at hx;rcases hx with rfl | rfl | rfl<;>assumption
 have ok:V3.card=3:=by
  dsimp only [V3];rw [Gc,Gc,Jb]
  ·simp [hv₁₃]
  ·simp [dY,dc]
 have oM:(V\V3).Nonempty:=by
  rw [←M.card_pos,M.card_sdiff,M.inter_eq_left.mpr q0,kR,ok];omega
 obtain ⟨v₂,hv₂_diff⟩:=oM;have iE:v₂∈V:=(M.mem_sdiff.mp hv₂_diff).1;have eM:v₂∉V3:=(M.mem_sdiff.mp hv₂_diff).2;have dZ:v₀≠v₂:=fun h=>eM (by simp [V3,h])
 have d0:v₁≠v₂:=fun h=>eM (by simp [V3,h])
 have dd:v₃≠v₂:=fun h=>eM (by simp [V3,h])
 have l7:V={v₀,v₁,v₂,v₃}:=by
  apply KU
  ·intro x hx
   by_contra ii;have h5:(insert x {v₀,v₁,v₂,v₃}:M (E 2))⊆V:=by
    intro y hy;simp only [GU,G3] at hy;rcases hy with rfl | rfl | rfl | rfl | rfl<;>assumption
   have tP:({v₀,v₁,v₂,v₃}:M (E 2)).card=4:=by
    rw [Gc,Gc,
     Gc,Jb]
    ·simp [If dd]
    ·simp [d0,hv₁₃]
    ·simp [dY,dZ,dc]
   have tQ:=Kk h5;rw [Gc ii,tP,kR] at tQ;omega
  ·rw [kR,Gc,Gc,
    Gc,Jb]
   ·simp [If dd]
   ·simp [d0,hv₁₃]
   ·simp [dY,dZ,dc]
 have bi:∀ a b,jD a b ->jD b a:=fun a b ⟨ha,hb,al,e,he,hae,hbe⟩=>
  ⟨hb,ha,al.symm,e,he,hbe,hae⟩
 have eJ:¬jD v₀ v₂:=fun h=>by
  rcases huniq0 v₂ h with h1 | h3
  ·exact d0 h1.symm
  ·exact dd h3.symm
 obtain ⟨aO,aP,hu₁₂,hadj21,hadj22,huniq2⟩:=oK v₂ iE;have f9:∀ u,jD v₂ u ->u=v₁∨u=v₃:=by
  intro u hu;have vd:u∈V:=hu.2.1;rw [l7] at vd;simp only [GU,G3] at vd;rcases vd with rfl | rfl | rfl | rfl
  ·exact (eJ (bi _ _ hu)).elim
  ·exact FI rfl
  ·exact (hu.2.2.1 rfl).elim
  ·exact FE rfl
 have ov:jD v₂ v₁:=by
  rcases f9 aO hadj21 with rfl | rfl
  ·exact hadj21
  ·rcases f9 aP hadj22 with rfl | rfl
   ·exact hadj22
   ·exact (hu₁₂ rfl).elim
 have ow:jD v₂ v₃:=by
  rcases f9 aO hadj21 with rfl | rfl
  ·rcases f9 aP hadj22 with rfl | rfl
   ·exact (hu₁₂ rfl).elim
   ·exact hadj22
  ·exact hadj21
 have kW:jD v₁ v₂:=bi _ _ ov;have ou:jD v₂ v₃:=ow;have ox:jD v₃ v₀:=bi _ _ hadj03;have g0:¬jD v₁ v₃:=by
  intro h13;obtain ⟨a,b,al,h1a,h1b,huniq1⟩:=oK v₁ ku;have h0:=huniq1 v₀ (bi _ _ hadj01);have h2:=huniq1 v₂ kW;have h3:=huniq1 v₃ h13;rcases h0 with rfl | rfl<;>rcases h2 with rfl | rfl<;>rcases h3 with rfl | rfl<;>
   first | exact dZ rfl | exact dc rfl | exact dd rfl
 let v:Fw 4 ->E 2:= ![v₀,v₁,v₂,v₃];have hQ:Fe v:=by
  intro i j a2
  fin_cases i<;>fin_cases j<;>simp [v] at a2 ⊢<;>
   first | exact dY a2 | exact dZ a2 | exact dc a2 | exact d0 a2 |
    exact hv₁₃ a2 | exact dd a2.symm | exact dY a2.symm | exact dZ a2.symm |
    exact dc a2.symm | exact d0 a2.symm | exact hv₁₃ a2.symm | exact dd a2
 have dX:∀ i:Fw 4,v i∈V:=by
  intro i;fin_cases i<;>simpa [v]
 have js:∀ x∈V,∃ i:Fw 4,v i=x:=by
  intro x hx;rw [l7] at hx;simp only [GU,G3] at hx;rcases hx with rfl | rfl | rfl | rfl
  ·exact ⟨0,rfl⟩
  ·exact ⟨1,rfl⟩
  ·exact ⟨2,rfl⟩
  ·exact ⟨3,rfl⟩
 have j1:∀ i j:Fw 4,jD (v i) (v j)↔(j=i+1∨i=j+1):=by
  intro i j
  fin_cases i<;>fin_cases j<;>simp [v]
  all_goals
   first
   | exact fun h=>h.2.2.1 rfl
   | exact hadj01
   | exact bi _ _ hadj01
   | exact kW
   | exact bi _ _ kW
   | exact ou
   | exact bi _ _ ou
   | exact ox
   | exact bi _ _ ox
   | exact eJ
   | exact fun h=>eJ (bi _ _ h)
   | exact g0
   | exact fun h=>g0 (bi _ _ h)
 have lD:∀ i:Fw 4,({v i}:R (E 2)).Nonempty∧E5 O P' {v i}:=by
  intro i;refine ⟨Fs _, ?_⟩;rw [bc];exact Ly V (by rw [←bc,←im];exact dX i)
 have eH:∀ i:Fw 4,
   (U O ({v i,v (i+1)}:R (E 2))).Nonempty∧
   E5 O P' (U O ({v i,v (i+1)}:R (E 2)))∧
   (V:R (E 2))∩U O ({v i,v (i+1)}:R (E 2))={v i,v (i+1)}:=by
  intro i;have tE:jD (v i) (v (i+1)):=(j1 i (i+1)).mpr (FI rfl);obtain ⟨_,_,ar,e,he,hi_e,hi1_e⟩:=tE;obtain ⟨a,b,eB,eO,al,hVint,he_eq⟩:=cJ e he;have ax:({v i,v (i+1)}:R (E 2))⊆{a,b}:=by
   intro x hx;rw [←hVint];rcases hx with rfl | rfl
   ·exact ⟨dX i,hi_e⟩
   ·exact ⟨dX (i+1),hi1_e⟩
  have iy:({a,b}:R (E 2))={v i,v (i+1)}:=by
   have vP:=ax (FL (v i) _);have Dr:=ax (FM (v i) (Fz _));rcases vP with h1 | h1<;>rcases Dr with h2 | h2
   ·exact (ar (h1.trans h2.symm)).elim
   ·rw [h1,h2]
   ·rw [h1,h2,Ir]
   ·exact (ar (h1.trans h2.symm)).elim
  rw [iy] at he_eq hVint;rw [←he_eq];exact ⟨he.1,he.2.1,hVint⟩
 have wB:P'.Nonempty:=⟨0,FD h0⟩;let kC:LF ->Faces P'
  | .vert i=>⟨{v i},lD i⟩
  | .edge i=>⟨U O {v i,v (i+1)},(eH i).1,(eH i).2.1⟩
  | .top=>⟨P',wB,fun _=>⟨0,by ext x;simp⟩⟩
 have f1:Ie kC:=by
  intro F;have mj:X F.1<=2:=by
   calc
    X F.1<=Fl O (E 2):=G4 _
    _=2:=Fi
  interval_cases hFd:X F.1
  ·obtain ⟨x,hx⟩:=(dim_eq_zero_iff_exists_singleton F.2.1).mp hFd
   have ju:x∈EU O P':=by
    have h1:EU O F.1={x}:=by rw [hx];exact GP
    have h2:=extremePoints_exposed_eq F.2.2;rw [h1] at h2;exact (h2 ▸ Fz x).1
   obtain ⟨i,hi⟩:=js x (by rwa [←Fj,im])
   refine ⟨.vert i,EW ?_⟩;change ({v i}:R (E 2))=F.1;rw [hi,hx]
  ·obtain ⟨a,b,eB,eO,al,hVint,he_eq⟩:=cJ F.1 ⟨F.2.1,F.2.2,hFd⟩
   obtain ⟨i,rfl⟩:=js a eB;obtain ⟨j,rfl⟩:=js b eO;have q3:jD (v i) (v j):=
    ⟨eB,eO,al,F.1,⟨F.2.1,F.2.2,hFd⟩,(hVint.symm ▸ FL _ _).2,
     (hVint.symm ▸ FM _ (Fz _)).2⟩
   rcases (j1 i j).mp q3 with rfl | rfl
   ·exact ⟨.edge i,EW he_eq.symm⟩
   ·refine ⟨.edge j,EW ?_⟩
    change U O ({v j,v (j+1)}:R (E 2))=F.1;rw [Ir];exact he_eq.symm
  ·refine ⟨.top,EW ?_⟩
   change P'=F.1;by_contra ar;have py:F.1≠U O (W V):=fun h=>ar (bc.trans h.symm)
   have aS:=Lx V yP F.2.1 (bc ▸ F.2.2) py;omega
 have xP:∀ a b:LF,kC a<=kC b↔a<=b:=by
  intro a b;have il:∀ x:LF,
    (V:R (E 2))∩(kC x).1=match x with
     | .vert i=>{v i}
     | .edge i=>{v i,v (i+1)}
     | .top=>(V:R (E 2)):=by
   intro x;cases x with
   | vert i=>
    ext y;simp only [kC,I7,Fj,Fu];exact ⟨fun h=>h.2,fun h=>⟨h ▸ dX i,h⟩⟩
   | edge i=>exact (eH i).2.2
   | top=>
    ext y;simp only [kC,I7,Fj];exact ⟨fun h=>h.1,fun h=>⟨h,bc ▸ EV O _ h⟩⟩
  have pK:(kC a).1⊆(kC b).1↔
    (V:R (E 2))∩(kC a).1⊆(V:R (E 2))∩(kC b).1:=by
   have os:E5 O (U O (W V)) (kC a).1:=bc ▸ (kC a).2.2;have tM:E5 O (U O (W V)) (kC b).1:=bc ▸ (kC b).2.2;constructor
   ·intro h;exact R.inter_subset_inter_right _ h
   ·intro h
    rw [Lf V os,Lf V tM];exact Ld h
  change (kC a).1⊆(kC b).1↔QuadFace.le a b;rw [pK,il a,il b]
  cases a with
  | vert i=>
   cases b with
   | vert j=>
    simp [QuadFace.le,hQ.eq_iff]
   | edge j=>
    simp only [QuadFace.le,FA,I1,
     Fu,hQ.eq_iff]
   | top=>
    simp only [QuadFace.le,FA,Fj,dX i]
  | edge i=>
   cases b with
   | vert j=>
    simp only [QuadFace.le,iff_false];intro h;have h1:v i=v j:=h (FL _ _);have h2:v (i+1)=v j:=h (FM _ (Fz _));have qw:i=i+1:=hQ (h1.trans h2.symm)
    fin_cases i<;>simp at qw
   | edge j=>
    simp only [QuadFace.le];constructor
    ·intro h
     have h1:i=j∨i=j+1:=by
      have:=h (FL _ _);simpa [hQ.eq_iff] using this
     have h2:i+1=j∨i+1=j+1:=by
      have:=h (FM _ (Fz _));simpa [hQ.eq_iff] using this
     fin_cases i<;>fin_cases j<;>simp at h1 h2 ⊢
    ·rintro rfl;exact Lb _
   | top=>
    simp only [QuadFace.le,iff_true];intro x hx;rcases hx with rfl | rfl<;>exact dX _
  | top=>
   cases b with
   | vert j=>
    simp only [QuadFace.le,iff_false];intro h;have AB:V.card<=1:=by
     have:(V:R (E 2)).ncard<=({v j}:R (E 2)).ncard:=
      R.ncard_le_ncard h (J7 _)
     rw [ID,R.ncard_singleton] at this;exact this
    omega
   | edge j=>
    simp only [QuadFace.le,iff_false];intro h;have AC:V.card<=2:=by
     have:(V:R (E 2)).ncard<=({v j,v (j+1)}:R (E 2)).ncard:=
      R.ncard_le_ncard h (R.toFinite _)
     rw [ID] at this;exact this.trans (R.ncard_insert_le _ _ |>.trans (by simp))
    omega
   | top=>simp [QuadFace.le]
 have wD:LF≃o Faces P':=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff kC (fun {_ _}=>xP _ _)) f1
 exact ⟨(mS.symm.trans wD.symm)⟩
lemma faces_cube2_iso_quadFace:Ih (Faces (cube 2)≃o LF):=by
 classical
 let iL:E 2:= !₂[0,0];let jK:E 2:= !₂[1,0];let nH:E 2:= !₂[1,1];let jJ:E 2:= !₂[0,1];let C:M (E 2):={iL,jK,nH,jJ};have dN:cube 2=U O (W C):=by
  ext x;constructor
  ·intro hx
   have nM:x 0∈Jw (0:O) 1:=hx 0;have kx:x 1∈Jw (0:O) 1:=hx 1;let a:=x 0;let b:=x 1;have bP:IA O (U O (W C)):=FU O _;have CZ:iL∈U O (W C):=EV O _ (by simp [C])
   have zS:jK∈U O (W C):=EV O _ (by simp [C])
   have C3:nH∈U O (W C):=EV O _ (by simp [C])
   have vL:jJ∈U O (W C):=EV O _ (by simp [C])
   have k1:=bP CZ zS (show 0<=1-a by linarith [nM.2]) nM.1 (by ring)
   have dt:=bP vL C3 (show 0<=1-a by linarith [nM.2]) nM.1 (by ring)
   have gZ:=bP k1 dt (show 0<=1-b by linarith [kx.2]) kx.1 (by ring)
   have aq:(1-b)•((1-a)•iL+a•jK)+b•((1-a)•jJ+a•nH)=x:=by
    ext i;fin_cases i<;>
     simp [iL,jK,nH,jJ,a,b]<;>ring
   rwa [aq] at gZ
  ·intro hx
   have s0:(C:R (E 2))⊆cube 2:=by
    intro y hy;simp only [C,M.coe_insert,M.coe_singleton,I1,
     Fu] at hy
    rcases hy with rfl | rfl | rfl | rfl<;>intro i<;>fin_cases i<;>
     simp [iL,jK,nH,jJ]
   have k5:IA O (cube 2):=by
    intro y hy z hz s t hs ht iz i;simp only [I6,Iq,Fr,R.mem_Icc];have vB:=hy i;have yB:=hz i;constructor<;>nlinarith [vB.1,vB.2,yB.1,yB.2]
   exact Ii s0 k5 hx
 have m4:X (cube 2)=2:=by
  apply le_antisymm
  ·calc X (cube 2)<=Fl O (E 2):=G4 _
    _=2:=Fi
  ·have dt:Fg O (cube 2)=⊤:=by
    rw [IE];intro v _;have wY:iL∈cube 2:=by intro i;fin_cases i<;>simp [iL]
    have Az:jK∈cube 2:=by intro i;fin_cases i<;>simp [jK]
    have Ay:jJ∈cube 2:=by intro i;fin_cases i<;>simp [jJ]
    have rb:jK-iL∈Fg O (cube 2):=FG O Az wY;have ia:jJ-iL∈Fg O (cube 2):=FG O Ay wY;have hv:v=v 0•(jK-iL)+v 1•(jJ-iL):=by
     ext i;fin_cases i<;>simp [iL,jK,jJ]
    rw [hv];exact KI _ (F1 _ _ rb) (F1 _ _ ia)
   unfold X;rw [dt,Im,Fi]
 have m8:EU O (cube 2)=(C:R (E 2)):=by
  refine GQ (dN ▸ Ga) ?_;intro x hx;have e5:∀ i:Fw 2,x i=0∨x i=1:=by
   simp only [C,M.coe_insert,M.coe_singleton,I1,
    Fu] at hx
   rcases hx with rfl | rfl | rfl | rfl<;>intro i<;>fin_cases i<;>
    simp [iL,jK,nH,jJ]
  refine ⟨dN ▸ EV O _ hx,fun y hy z hz br=> ?_⟩
  obtain ⟨a,b,ha,hb,al,aC⟩:=br;ext i;have Dy:=E8 (fun v:E 2=>v i) aC
  simp only [I6,Iq,Fr] at Dy;have vB:=hy i;have yB:=hz i;rcases e5 i with h0 | h1
  ·nlinarith [vB.1,yB.1]
  ·nlinarith [vB.2,yB.2]
 have s1:C.card=4:=by
  have sP:iL≠jK:=fun h=>by simpa [iL,jK] using E8 (fun v:E 2=>v 0) h
  have sQ:iL≠nH:=fun h=>by simpa [iL,nH] using E8 (fun v:E 2=>v 0) h
  have sR:iL≠jJ:=fun h=>by simpa [iL,jJ] using E8 (fun v:E 2=>v 1) h
  have sV:jK≠nH:=fun h=>by simpa [jK,nH] using E8 (fun v:E 2=>v 1) h
  have sW:jK≠jJ:=fun h=>by simpa [jK,jJ] using E8 (fun v:E 2=>v 0) h
  have sY:nH≠jJ:=fun h=>by simpa [nH,jJ] using E8 (fun v:E 2=>v 0) h
  dsimp only [C];rw [Gc,Gc,
   Gc,Jb]
  ·simp [sY]
  ·simp [sV,sW]
  ·simp [sP,sQ,sR]
 have uF:(EU O (U O (W C))).ncard=4:=by
  rw [←dN,m8,ID,s1]
 rw [dN];exact faces_iso_quadFace_of_dim_two_card_four C (dN ▸ m4) uF
lemma faces_iso_cube2_of_dim_two_card_four {n:Y} (S:M (E n))
  (bd:X (U O (W S))=2)
  (aX:(EU O (U O (W S))).ncard=4):
  Ih (Faces (U O (W S))≃o Faces (cube 2)):=by
 obtain ⟨cm⟩:=faces_iso_quadFace_of_dim_two_card_four S bd aX;obtain ⟨bu⟩:=faces_cube2_iso_quadFace;exact ⟨cm.trans bu.symm⟩
lemma exists_vertexFigure_iso {m:Y} (hm:1<=m) (S:M (E m))
  (h0:(0:E m)∈Fq (U O (W S)))
  {v:E m} (hv:v∈EU O (U O (W S))):
  ∃ (Sv:M (E (m-1)))
   (b2:{F:Faces (U O (W S))//v∈F.1∧F.1≠{v}}≃o
    Faces (U O (Sv:R (E (m-1))))),
   (0:E (m-1))∈Fq (U O (Sv:R (E (m-1))))∧
   ∀ F,X (b2 F).1+1=X F.1.1:=by
 classical
 let P:=U O (W S);have hO:E5 O P {v}:=Ly S hv;have gq:({v}:R (E m))≠P:=by
  intro aq;have qF:(0:E m)∈P:=FD h0;obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0);let e0:E m:=EZ ⟨0,by omega⟩ (r/2)
  have rb:e0∈P:=hball (by
   rw [F9,FW,IK,FT (by positivity)]
   linarith)
  have h1:(0:E m)=v:=Fu.mp (aq.symm ▸ qF);have h2:e0=v:=Fu.mp (aq.symm ▸ rb);have h3:e0=0:=h2.trans h1.symm;have h4:=E8 (fun f:E m=>f ⟨0,by omega⟩) h3
  simp [e0] at h4;linarith
 obtain ⟨hvdne,hvdexp,_⟩:=Lv S h0 (Fs v) hO gq;have vj:X (Lu P {v})=m-1:=by
  have h:=Lx S h0 (Fs v) hO gq;have lX:X ({v}:R (E m))=0:=by simp [X]
  rw [lX,Hx] at h;change X (Lu P {v})+1=m at h;omega
 let ay:M (E m):=(Lq S).toFinset;have aH:Ln P=U O (W ay):=by
  simpa [ay] using Lr S h0
 let Av:M (E m):=ay.filter (·∈Lu P {v})
 have aT:Lu P {v}=U O (W Av):=by
  have h1:E5 O (U O (W ay)) (Lu P {v}):=by rwa [←aH]
  have bU:(Av:R (E m))=(ay:R (E m))∩Lu P {v}:=by ext x;simp [Av]
  rw [bU];exact Lf ay h1
 have wi:Av.Nonempty:=by
  by_contra h;rw [Fm.mp h,GS,Gp] at aT;obtain ⟨a,ha⟩:=hvdne;rw [aT] at ha;exact ha
 obtain ⟨cD,φ,nU,hdimK,ag,aa,ai,an,_⟩:=
  Ll (m:=m-1) Av wi (by rw [←aT];exact vj)
 let K:=U O (cD:R (E (m-1)));let Sv:M (E (m-1)):=(Lq cD).toFinset;have dj:Ln K=U O (Sv:R (E (m-1))):=by
  simpa [Sv] using Lr cD nU
 have nV:(0:E (m-1))∈Fq (U O (Sv:R (E (m-1)))):=by
  rw [←dj];exact Lp cD
 have dB:X P=m:=by
  apply le_antisymm
  ·calc X P<=Fl O (E m):=G4 _
    _=m:=Fi
  ·obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
   have dt:Fg O P=⊤:=by
    rw [IE];intro u _;by_cases hu:u=0
    ·rw [hu];exact GX _
    ·have v3:0<‖u‖:=norm_pos_iff.mpr hu
     let w:E m:=(r/(2*‖u‖))•u;have hw:w∈P:=hball (by
      rw [F9,FW,He,FT (by positivity)]
      have:r/(2*‖u‖)*‖u‖=r/2:=by field_simp
      linarith)
     have aj:w∈Fg O P:=by
      simpa [Gr] using FG O hw (FD h0)
     have:u=(2*‖u‖/r)•w:=by dsimp only [w];rw [Gy];field_simp;simp
     rw [this];exact F1 _ _ aj
   unfold X;rw [dt,Im,Fi]
 have qU:X (Ln K)=m-1:=by
  apply le_antisymm
  ·calc X (Ln K)<=Fl O (E (m-1)):=G4 _
    _=m-1:=Fi
  ·obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp (Lp cD))
   have dt:Fg O (Ln K)=⊤:=by
    rw [IE];intro u _;by_cases hu:u=0
    ·rw [hu];exact GX _
    ·have v3:0<‖u‖:=norm_pos_iff.mpr hu
     let w:E (m-1):=(r/(2*‖u‖))•u;have hw:w∈Ln K:=hball (by
      rw [F9,FW,He,FT (by positivity)]
      have:r/(2*‖u‖)*‖u‖=r/2:=by field_simp
      linarith)
     have aj:w∈Fg O (Ln K):=by
      simpa [Gr] using FG O hw (FD (Lp cD))
     have:u=(2*‖u‖/r)•w:=by dsimp only [w];rw [Gy];field_simp;simp
     rw [this];exact F1 _ _ aj
   unfold X;rw [dt,Im,Fi]
 let bS (G:R (E m)):R (E (m-1)):=φ ⁻¹' G;have cq:∀ (F:Faces P),v∈F.1 ->F.1≠{v} ->F.1≠P→
   (bS (Lu P F.1)).Nonempty∧
   E5 O K (bS (Lu P F.1))∧
   bS (Lu P F.1)≠K∧
   X (bS (Lu P F.1))=X (Lu P F.1):=by
  intro F dW hFne_v dK;obtain ⟨hFdne,hFdexp,_⟩:=Lv S h0 F.2.1 F.2.2 dK;have eR:Lu P F.1⊆Lu P {v}:=fun a ha=>
   ⟨ha.1,fun x hx=>ha.2 x (Fu.mp hx ▸ dW)⟩
  have s7:Lu P F.1≠Lu P {v}:=by
   intro aq;have h1:=Lw S h0 F.2.1 F.2.2 dK;have h2:=Lw S h0 (Fs v) hO gq;rw [aq,h2] at h1;exact hFne_v h1.symm
  have ig:φ '' bS (Lu P F.1)=Lu P F.1:=by
   ext x;constructor
   ·rintro ⟨y,hy,rfl⟩;exact hy
   ·intro hx
    have lE:x∈φ '' K:=by rw [aa,←aT];exact eR hx
    obtain ⟨y,_,rfl⟩:=lE;exact ⟨y,hx,rfl⟩
  have yj:bS (Lu P F.1)⊆K:=by
   intro y hy;have:φ y∈φ '' K:=by rw [aa,←aT];exact eR hy
   obtain ⟨z,hz,hzy⟩:=this;rwa [←ag hzy]
  have Bq:(bS (Lu P F.1)).Nonempty:=by
   obtain ⟨a,ha⟩:=hFdne;rw [←ig] at ha;obtain ⟨y,hy,_⟩:=ha;exact ⟨y,hy⟩
  have xc:E5 O K (bS (Lu P F.1)):=by
   have ri:E5 O (U O (W Av)) (Lu P F.1):=by
    rw [←aT];exact Lj hFdexp eR hvdexp.subset
   exact (ai _ yj).mpr (ig.symm ▸ ri)
  have uT:bS (Lu P F.1)≠K:=fun h=>
   s7 (by rw [←ig,h,aa,←aT])
  have i3:X (bS (Lu P F.1))=X (Lu P F.1):=by
   rw [←an,ig]
  exact ⟨Bq,xc,uT,i3⟩
 let toFun:{F:Faces P//v∈F.1∧F.1≠{v}} ->Faces (U O (Sv:R (E (m-1)))):=
  fun F=>
   if hP:F.1.1=P then
    ⟨U O (Sv:R (E (m-1))),⟨0,FD nV⟩,fun _=>⟨0,by ext x;simp⟩⟩
   else
    let hp:=cq F.1 F.2.1 F.2.2 hP;let hd:=Lv cD nU hp.1 hp.2.1 hp.2.2.1
    ⟨Lu K (bS (Lu P F.1.1)),hd.1,dj ▸ hd.2.1⟩
 let invFun:Faces (U O (Sv:R (E (m-1)))) ->{F:Faces P//v∈F.1∧F.1≠{v}}:=
  fun H=>
   if hH:H.1=U O (Sv:R (E (m-1))) then
    ⟨⟨P,⟨0,FD h0⟩,fun _=>⟨0,by ext x;simp⟩⟩,hv.1,gq.symm⟩
   else
    have te:E5 O (U O (Sv:R (E (m-1)))) H.1:=H.2.2;have sg:=Lv Sv nV H.2.1 te hH;let fs:R (E (m-1)):=Lu (U O (Sv:R (E (m-1)))) H.1
    have cd:E5 O K fs:=by
     have:Ln (U O (Sv:R (E (m-1))))=K:=by
      rw [←dj];exact Ls cD nU
     exact this ▸ sg.2.1
    have fz:E5 O (Lu P {v}) (φ '' fs):=by
     rw [aT];exact (ai fs cd.subset).mp cd
    have dh:E5 O (U O (W ay)) (φ '' fs):=
     Lh ay (aH ▸ hvdexp) (aT ▸ fz)
    have gc:φ '' fs≠U O (W ay):=fun aq=>by
     have ax:φ '' fs⊆Lu P {v}:=by
      rw [aT,←aa];exact HB cd.subset
     have bD:(0:E m)∈Ln P:=FD (Lp S);have jN:(0:E m)∈Lu P {v}:=ax (aq.symm ▸ (aH ▸ bD));have:=jN.2 v (Fz v);simp at this
    have si:=Lv ay (aH ▸ Lp S)
     (sg.1.image φ) dh gc
    have t1:(Lu (Ln P) (φ '' fs)).Nonempty:=by
     rw [aH];exact si.1
    have kM:E5 O P (Lu (Ln P) (φ '' fs)):=by
     have h2:=si.2.1;rw [←aH,Ls S h0] at h2;exact h2
    have yu:v∈Lu (Ln P) (φ '' fs):=by
     refine ⟨by rw [Ls S h0];exact hv.1,fun a ha=> ?_⟩
     have wS:a∈Lu P {v}:=by
      rw [aT,←aa];exact HB cd.subset ha
     rw [Fk];exact wS.2 v (Fz v)
    have qK:Lu (Ln P) (φ '' fs)≠{v}:=fun aq=>by
     have sb:=Lw ay (aH ▸ Lp S)
      (sg.1.image φ) dh gc
     rw [←aH,Ls S h0,aq] at sb;have qM:fs=K:=by
      have:φ '' fs=φ '' K:=by rw [aa,←aT,←sb]
      exact R.image_injective.mpr ag this
     have:Ln (U O (Sv:R (E (m-1))))=K:=by
      rw [←dj];exact Ls cD nU
     exact sg.2.2 (this ▸ qM)
    ⟨⟨Lu (Ln P) (φ '' fs),t1,kM⟩,yu,qK⟩
 have bn:Function.LeftInverse invFun toFun:=by
  intro F;apply EW;apply EW;dsimp only [toFun];by_cases hP:F.1.1=P
  ·simp only [hP,↓reduceDIte,invFun]
  ·simp only [hP,↓reduceDIte,invFun]
   let hp:=cq F.1 F.2.1 F.2.2 hP;let hd:=Lv cD nU hp.1 hp.2.1 hp.2.2.1;have xM:Lu K (bS (Lu P F.1.1))≠U O (Sv:R (E (m-1))):=
    fun h=>hd.2.2 (dj.symm ▸ h)
   simp only [xM,↓reduceDIte];have AK:Lu (U O (Sv:R (E (m-1)))) (Lu K (bS (Lu P F.1.1)))=
     bS (Lu P F.1.1):=by
    rw [←dj];exact Lw cD nU hp.1 hp.2.1 hp.2.2.1
   change Lu (Ln P) (φ '' Lu (U O (Sv:R (E (m-1))))
    (Lu K (bS (Lu P F.1.1))))=F.1.1
   rw [AK];have ig:φ '' bS (Lu P F.1.1)=Lu P F.1.1:=by
    ext x;constructor
    ·rintro ⟨y,hy,rfl⟩;exact hy
    ·intro hx
     have eR:Lu P F.1.1⊆Lu P {v}:=fun a ha=>
      ⟨ha.1,fun z hz=>ha.2 z (Fu.mp hz ▸ F.2.1)⟩
     have lE:x∈φ '' K:=by rw [aa,←aT];exact eR hx
     obtain ⟨y,_,rfl⟩:=lE;exact ⟨y,hx,rfl⟩
   rw [ig];exact Lw S h0 F.1.2.1 F.1.2.2 hP
 have b0:Function.RightInverse invFun toFun:=by
  intro H;apply EW;dsimp only [invFun];by_cases hH:H.1=U O (Sv:R (E (m-1)))
  ·simp only [hH,↓reduceDIte]
   dsimp only [toFun];simp only [↓reduceDIte]
  ·simp only [hH,↓reduceDIte]
   dsimp only [toFun];have sg:=Lv Sv nV H.2.1 H.2.2 hH;let fs:=Lu (U O (Sv:R (E (m-1)))) H.1;have pv:Ln (U O (Sv:R (E (m-1))))=K:=by
    rw [←dj];exact Ls cD nU
   have cd:E5 O K fs:=pv ▸ sg.2.1;have DY:Lu (Ln P) (φ '' fs)≠P:=by
    intro hP_eq;obtain ⟨y,hy⟩:=sg.1;have jN:(0:E m)∈Lu (Ln P) (φ '' fs):=hP_eq.symm ▸ FD h0;have:=jN.2 (φ y) (Fo φ hy);simp at this
   have Bn:Lu (Ln P) (φ '' Lu (U O (Sv:R (E (m-1)))) H.1)≠P:=DY;simp only [Bn,↓reduceDIte];have fz:E5 O (Lu P {v}) (φ '' fs):=by
    rw [aT];exact (ai fs cd.subset).mp cd
   have dh:E5 O (U O (W ay)) (φ '' fs):=
    Lh ay (aH ▸ hvdexp) (aT ▸ fz)
   have gc:φ '' fs≠U O (W ay):=fun aq=>by
    have ax:φ '' fs⊆Lu P {v}:=by
     rw [aT,←aa];exact HB cd.subset
    have bD:(0:E m)∈Ln P:=FD (Lp S);have jN:(0:E m)∈Lu P {v}:=ax (aq.symm ▸ (aH ▸ bD));have:=jN.2 v (Fz v);simp at this
   have AL:Lu P (Lu (Ln P) (φ '' fs))=φ '' fs:=by
    have h1:=Lw ay (aH ▸ Lp S)
     (sg.1.image φ) dh gc
    have fh:Ln (U O (W ay))=P:=by
     rw [←aH];exact Ls S h0
    rw [fh,←aH] at h1;exact h1
   change Lu K (bS (Lu P (Lu (Ln P) (φ '' fs))))=H.1;rw [AL];have xW:bS (φ '' fs)=fs:=Jd fs ag;rw [xW];have w3:=Lw Sv nV H.2.1 H.2.2 hH;rwa [pv] at w3
 have xC:∀ a b,a<=b ->toFun a<=toFun b:=by
  intro a b al;change (toFun a).1⊆(toFun b).1;dsimp only [toFun];by_cases ha:a.1.1=P
  ·have eZ:a.1.1⊆b.1.1:=al
   rw [ha] at eZ;have hb:b.1.1=P:=GQ b.1.2.2.subset eZ;simp only [ha,hb,↓reduceDIte];exact Lb _
  ·by_cases hb:b.1.1=P
   ·simp only [ha,hb,↓reduceDIte]
    have hp:=cq a.1 a.2.1 a.2.2 ha;have hd:=Lv cD nU hp.1 hp.2.1 hp.2.2.1;rw [←dj];exact hd.2.1.subset
   ·simp only [ha,hb,↓reduceDIte]
    intro x hx;refine ⟨hx.1,fun y hy=>hx.2 y ?_⟩
    exact ⟨hy.1,fun z hz=>hy.2 z (al hz)⟩
 have nk:∀ a b,a<=b ->invFun a<=invFun b:=by
  intro a b al;change (invFun a).1.1⊆(invFun b).1.1;dsimp only [invFun];by_cases ha:a.1=U O (Sv:R (E (m-1)))
  ·have eZ:a.1⊆b.1:=al
   rw [ha] at eZ;have hb:b.1=U O (Sv:R (E (m-1))):=
    GQ b.2.2.subset eZ
   simp only [ha,hb,↓reduceDIte];exact Lb _
  ·by_cases hb:b.1=U O (Sv:R (E (m-1)))
   ·simp only [ha,hb,↓reduceDIte]
    intro x hx;have kx:=hx.1;rw [Ls S h0] at kx;exact kx
   ·simp only [ha,hb,↓reduceDIte]
    intro x hx;refine ⟨hx.1,fun y hy=>hx.2 y ?_⟩
    obtain ⟨z,hz,rfl⟩:=hy;exact Fo φ ⟨hz.1,fun w hw=>hz.2 w (al hw)⟩
 let b2:{F:Faces P//v∈F.1∧F.1≠{v}}≃o Faces (U O (Sv:R (E (m-1)))):=
  {toFun:=toFun
   invFun:=invFun
   left_inv:=bn
   right_inv:=b0
   map_rel_iff':=fun {a b}=>
    ⟨fun h=>by simpa [bn a,bn b] using nk _ _ h,xC a b⟩ }
 refine ⟨Sv,b2,nV,fun F=> ?_⟩
 change X (toFun F).1+1=X F.1.1;dsimp only [toFun];by_cases hP:F.1.1=P
 ·simp only [hP,↓reduceDIte]
  rw [←dj,qU,dB];omega
 ·simp only [hP,↓reduceDIte]
  let hp:=cq F.1 F.2.1 F.2.2 hP;have h1:=Lx S h0 F.1.2.1 F.1.2.2 hP;have h2:=Lx cD nU hp.1 hp.2.1 hp.2.2.1;have h3:=hp.2.2.2;change X F.1.1+X (Lu P F.1.1)+1=m at h1;change X (bS (Lu P F.1.1))+X (Lu K (bS (Lu P F.1.1)))+1=m-1 at h2;omega
end
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming isExposed_singleton_of_mem_extremePoints→Lz,extremePoints_exposed_eq→LA,dim_eq_zero_iff_exists_singleton→LC,dim_one_polytope_structure→LD,exists_vertexFigure_iso→LG
section
def IsLeftConst (g:O ->Z) (t:O) (L:Z):Prop:=
 ∃ ε:O,0<ε∧∀ s:O,t-ε<s ->s<t ->g s=L
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming IsLeftConst→LH
lemma isLeftConst_unique {g:O ->Z} {t:O} {L₁ L₂:Z}
  (be:LH g t L₁) (bs:LH g t L₂):L₁=L₂:=by
 obtain ⟨ε₁,hε₁,hg₁⟩:=be;obtain ⟨ε₂,hε₂,hg₂⟩:=bs;let s:O:=t-min ε₁ ε₂/2;have pE:t-ε₁<s:=by dsimp only [s];linarith [min_le_left ε₁ ε₂,lt_min hε₁ hε₂]
 have u0:t-ε₂<s:=by dsimp only [s];linarith [min_le_right ε₁ ε₂,lt_min hε₁ hε₂]
 have iz:s<t:=by dsimp only [s];linarith [lt_min hε₁ hε₂]
 rw [←hg₁ s pE iz,hg₂ s u0 iz]
noncomputable def leftLim (g:O ->Z) (t:O):Z:=
 by classical exact if h:∃ L,LH g t L then KT h else 0
lemma leftLim_eq {g:O ->Z} {t:O} {L:Z} (h:LH g t L):leftLim g t=L:=by
 classical
 dsimp only [leftLim];rw [IM ⟨L,h⟩];exact isLeftConst_unique (H4 (⟨L,h⟩:∃ L,LH g t L)) h
noncomputable def jump (g:O ->Z) (t:O):Z:=g t-leftLim g t
def IsStep (g:O ->Z):Prop:=
 (∀ t:O,∃ L,LH g t L)∧(Jf (jump g)).Finite
noncomputable def chi1 (g:O ->Z):Z:=∑ᶠ t:O,jump g t
lemma isStep_zero:IsStep (0:O ->Z):=by
 refine ⟨fun t=>⟨0,1,Hl,fun _ _ _=>rfl⟩, ?_⟩
 have a1:Jf (jump 0)=∅:=by
  ext t;simp [jump,leftLim_eq (show LH 0 t 0 from ⟨1,Hl,fun _ _ _=>rfl⟩)]
 rw [a1];exact R.finite_empty
lemma chi1_zero:chi1 0=0:=by
 dsimp only [chi1];have h:jump 0=fun _=>0:=funext fun t=>by
  simp [jump,leftLim_eq (show LH 0 t 0 from ⟨1,Hl,fun _ _ _=>rfl⟩)]
 rw [h,finsum_zero]
lemma isStep_add {g₁ g₂:O ->Z} (be:IsStep g₁) (bs:IsStep g₂):
  IsStep (g₁+g₂)∧chi1 (g₁+g₂)=chi1 g₁+chi1 g₂:=by
 have bn:∀ t:O,LH (g₁+g₂) t (leftLim g₁ t+leftLim g₂ t):=by
  intro t;obtain ⟨L₁,hL₁⟩:=be.1 t;obtain ⟨L₂,hL₂⟩:=bs.1 t;rw [leftLim_eq hL₁,leftLim_eq hL₂];obtain ⟨ε₁,hε₁,hg₁⟩:=hL₁;obtain ⟨ε₂,hε₂,hg₂⟩:=hL₂;refine ⟨min ε₁ ε₂,lt_min hε₁ hε₂,fun s hs iz=> ?_⟩
  have pE:t-ε₁<s:=by linarith [min_le_left ε₁ ε₂]
  have u0:t-ε₂<s:=by linarith [min_le_right ε₁ ε₂]
  change g₁ s+g₂ s=L₁+L₂;rw [hg₁ s pE iz,hg₂ s u0 iz]
 have fV:∀ t:O,jump (g₁+g₂) t=jump g₁ t+jump g₂ t:=fun t=>by
  dsimp only [jump];rw [leftLim_eq (bn t)];change g₁ t+g₂ t-(leftLim g₁ t+leftLim g₂ t)=(g₁ t-leftLim g₁ t)+(g₂ t-leftLim g₂ t);ring
 have a1:(Jf (jump (g₁+g₂))).Finite:=by
  refine (be.2.union bs.2).subset fun t ht=> ?_
  simp only [Jn,fV] at ht;by_contra cS;simp only [R.mem_union,Jn,not_or,not_not] at cS;rw [cS.1,cS.2,GZ] at ht;exact ht rfl
 refine ⟨⟨fun t=>⟨_,bn t⟩,a1⟩, ?_⟩
 dsimp only [chi1];have dR:jump (g₁+g₂)=fun t=>jump g₁ t+jump g₂ t:=funext fV
 rw [dR,finsum_add_distrib be.2 bs.2]
lemma isStep_const_Icc (c:Z) {a b:O} (al:a<=b):
  IsStep (fun t=>if t∈Jw a b then c else 0)∧
  chi1 (fun t=>if t∈Jw a b then c else 0)=c:=by
 let g:O ->Z:=fun t=>if t∈Jw a b then c else 0
 have bn:∀ t:O,LH g t (if a<t∧t<=b then c else 0):=by
  intro t;by_cases h:a<t∧t<=b
  ·rw [Hr h]
   refine ⟨t-a,by linarith,fun s hs iz=> ?_⟩
   dsimp only [g];rw [Hr ⟨by linarith,by linarith⟩]
  ·rw [Gz h]
   by_cases mE:t<=a
   ·refine ⟨1,Hl,fun s _ iz=> ?_⟩
    dsimp only [g];rw [Gz (fun hs=>by linarith [hs.1])]
   ·have sF:b<t:=by
     push Not at h mE;exact h mE
    refine ⟨t-b,by linarith,fun s hs _=> ?_⟩
    dsimp only [g];rw [Gz (fun zp=>by linarith [zp.2])]
 have fV:∀ t:O,jump g t=if t=a then c else 0:=by
  intro t;dsimp only [jump];rw [leftLim_eq (bn t)];dsimp only [g];by_cases mE:t=a
  ·subst mE
   simp [al]
  ·by_cases h1:a<=t∧t<=b
   ·have a3:a<t:=FH h1.1 (If mE)
    simp [mE,R.mem_Icc,h1.1,h1.2,a3]
   ·have cS:¬(a<t∧t<=b):=fun h=>h1 ⟨h.1.le,h.2⟩
    simp [mE,R.mem_Icc,h1,cS]
 have a1:(Jf (jump g)).Finite:=
  (J7 a).subset fun t ht=>by
   simp only [Jn,fV] at ht;exact Fu.mpr (by by_contra ar;simp [ar] at ht)
 refine ⟨⟨fun t=>⟨_,bn t⟩,a1⟩, ?_⟩
 dsimp only [chi1];have dR:jump g=fun t=>if t=a then c else 0:=funext fV
 rw [dR,finsum_eq_single (fun t=>if t=a then c else 0) a (fun x hx=>by simp [hx])]
 simp
lemma isStep_const_Ioo (c:Z) {a b:O} (al:a<b):
  IsStep (fun t=>if t∈KH a b then c else 0)∧
  chi1 (fun t=>if t∈KH a b then c else 0)= -c:=by
 let g:O ->Z:=fun t=>if t∈KH a b then c else 0
 have bn:∀ t:O,LH g t (if a<t∧t<=b then c else 0):=by
  intro t;by_cases h:a<t∧t<=b
  ·rw [Hr h]
   refine ⟨t-a,by linarith,fun s hs iz=> ?_⟩
   dsimp only [g];rw [Hr ⟨by linarith,by linarith⟩]
  ·rw [Gz h]
   by_cases mE:t<=a
   ·refine ⟨1,Hl,fun s _ iz=> ?_⟩
    dsimp only [g];rw [Gz (fun hs=>by linarith [hs.1])]
   ·have sF:b<t:=by push Not at h mE;exact h mE
    refine ⟨t-b,by linarith,fun s hs _=> ?_⟩
    dsimp only [g];rw [Gz (fun zp=>by linarith [zp.2])]
 have fV:∀ t:O,jump g t=if t=b then -c else 0:=by
  intro t;dsimp only [jump];rw [leftLim_eq (bn t)];dsimp only [g];by_cases sF:t=b
  ·subst sF
   simp [al]
  ·by_cases h1:a<t∧t<b
   ·simp [sF,R.mem_Ioo,h1.1,h1.2,h1.2.le]
   ·have cS:¬(a<t∧t<=b):=fun h=>h1 ⟨h.1,FH h.2 sF⟩
    simp [sF,R.mem_Ioo,h1,cS]
 have a1:(Jf (jump g)).Finite:=
  (J7 b).subset fun t ht=>by
   simp only [Jn,fV] at ht;exact Fu.mpr (by by_contra ar;simp [ar] at ht)
 refine ⟨⟨fun t=>⟨_,bn t⟩,a1⟩, ?_⟩
 dsimp only [chi1];have dR:jump g=fun t=>if t=b then -c else 0:=funext fV
 rw [dR,finsum_eq_single (fun t=>if t=b then -c else 0) b (fun x hx=>by simp [hx])]
 simp
def consE {m:Y} (t:O) (x:E m):E (m+1):=
 WithLp.toLp 2 (Fw.cons t x.ofLp)
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming consE→LI
def tailE {m:Y} (x:E (m+1)):E m:=
 WithLp.toLp 2 (Fw.tail x.ofLp)
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming tailE→LJ
lemma tailE_consE {m:Y} (t:O) (x:E m):LJ (LI t x)=x:=by
 ext i;simp [LJ,LI]
lemma consE_head_tailE {m:Y} (x:E (m+1)):LI (x 0) (LJ x)=x:=by
 ext i;refine Fw.cases ?_ (fun j=> ?_) i
 ·rfl
 ·simp [LI,LJ]
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming consE_head_tailE→LK
lemma consE_add {m:Y} (cV b8:O) (ba cW:E m):
  LI (cV+b8) (ba+cW)=LI cV ba+LI b8 cW:=by
 ext i;refine Fw.cases rfl (fun j=>by simp [LI]) i
lemma consE_smul {m:Y} (c t:O) (x:E m):
  LI (c*t) (c•x)=c•LI t x:=by
 ext i;refine Fw.cases rfl (fun j=>by simp [LI]) i
lemma inner_consE {m:Y} (a:E (m+1)) (t:O) (x:E m):
  N O a (LI t x)=a 0*t+N O (LJ a) x:=by
 rw [GI,KB,GI];congr 1;simp [LI,Hs]
lemma continuous_consE {m:Y} (t:O):Ku (LI (m:=m) t):=by
 have h1:Ku (fun x:E m=>Fw.cons (α:=fun _=>O) t x.ofLp):=by
  rw [continuous_pi_iff];intro i;refine Fw.cases (by simpa using JM) (fun j=> ?_) i
  simpa using (JX 2 (fun _:Fw m=>O) j)
 exact (PiLp.continuous_toLp 2 (fun _:Fw (m+1)=>O)).comp h1
noncomputable def IsVal:∀ m:Y,(E m ->Z) ->Prop
 | 0,_=>True
 | m+1,f=>(∀ t:O,IsVal m (fun x=>f (LI t x)))∧
   IsStep (fun t:O=>chi_aux m (fun x=>f (LI t x)))
where
 chi_aux:∀ m:Y,(E m ->Z) ->Z
 | 0,f=>f 0
 | m+1,f=>chi1 (fun t:O=>chi_aux m (fun x=>f (LI t x)))
noncomputable def chi (m:Y) (f:E m ->Z):Z:=IsVal.chi_aux m f
lemma isVal_zero (m:Y):IsVal m 0∧chi m 0=0:=by
 induction m with
 | zero=>exact ⟨trivial,rfl⟩
 | succ m ih=>
  refine ⟨⟨fun _=>ih.1, ?_⟩, ?_⟩
  ·change IsStep (fun _=>chi m 0)
   rw [show (fun _:O=>chi m 0)=(0:O ->Z) from funext fun _=>ih.2]
   exact isStep_zero
  ·change chi1 (fun _=>chi m 0)=0
   rw [show (fun _:O=>chi m 0)=(0:O ->Z) from funext fun _=>ih.2]
   exact chi1_zero
lemma isVal_add {m:Y} {f g:E m ->Z} (hf:IsVal m f) (hg:IsVal m g):
  IsVal m (f+g)∧chi m (f+g)=chi m f+chi m g:=by
 induction m with
 | zero=>exact ⟨trivial,rfl⟩
 | succ m ih=>
  have pI:∀ t:O,IsVal m (fun x=>(f+g) (LI t x))∧
    chi m (fun x=>(f+g) (LI t x))=
     chi m (fun x=>f (LI t x))+chi m (fun x=>g (LI t x)):=fun t=>
   ih (hf.1 t) (hg.1 t)
  have dR:(fun t:O=>chi m (fun x=>(f+g) (LI t x)))=
    (fun t:O=>chi m (fun x=>f (LI t x)))+
    (fun t:O=>chi m (fun x=>g (LI t x))):=
   funext fun t=>(pI t).2
  have aR:=isStep_add hf.2 hg.2;refine ⟨⟨fun t=>(pI t).1, ?_⟩, ?_⟩
  ·change IsStep (fun t=>chi m (fun x=>(f+g) (LI t x)))
   rw [dR];exact aR.1
  ·change chi1 (fun t=>chi m (fun x=>(f+g) (LI t x)))=
    chi1 (fun t=>chi m (fun x=>f (LI t x)))+
    chi1 (fun t=>chi m (fun x=>g (LI t x)))
   rw [dR];exact aR.2
lemma isVal_sum {m:Y} {ι:Type*} (s:M ι) (f:ι ->E m ->Z)
  (hf:∀ i∈s,IsVal m (f i)):
  IsVal m (∑i∈s,f i)∧chi m (∑i∈s,f i)=∑i∈s,chi m (f i):=by
 classical
 induction s using Km with
 | empty=>simpa using isVal_zero m
 | insert a s ha ih=>
  have DE:IsVal m (f a):=hf a (I5 a s);have Cw:=ih (fun i hi=>hf i (Ho hi))
  rw [H8 ha,H8 ha];have wT:=isVal_add DE Cw.1;exact ⟨wT.1,by rw [wT.2,Cw.2]⟩
noncomputable def ind {m:Y} (A:R (E m)):E m ->Z:=by
 classical exact fun x=>if x∈A then 1 else 0
lemma isVal_ind_compact_convex:
  ∀ {m:Y} {K:R (E m)},K.Nonempty ->IJ K ->IA O K→
   IsVal m (ind K)∧chi m (ind K)=1
 | 0,K,mU,_,_=>by
  obtain ⟨x,hx⟩:=mU;have nU:(0:E 0)∈K:=by
   have:x=0:=Subsingleton.elim x 0;rwa [←this]
  refine ⟨trivial, ?_⟩;change ind K 0=1;simp [ind,nU]
 | m+1,K,mU,hKcomp,hKconv=>by
  let π:E (m+1) ->O:=fun x=>x 0
  have d1:Ku π:=JX 2 (fun _:Fw (m+1)=>O) 0
  obtain ⟨p,hpK,hpmin⟩:=hKcomp.exists_isMinOn mU d1.continuousOn;obtain ⟨q,hqK,hqmax⟩:=hKcomp.exists_isMaxOn mU d1.continuousOn;let a:O:=p 0;let b:O:=q 0;have al:a<=b:=hpmin hqK;have ns:∀ t:O,(fun x=>ind K (LI t x))=ind {x:E m | LI t x∈K}:=by
   intro t;ext x;simp [ind]
  have bC:∀ t:O,
    IsVal m (fun x=>ind K (LI t x))∧
    chi m (fun x=>ind K (LI t x))=if t∈Jw a b then 1 else 0:=by
   intro t;rw [ns t];let Kt:R (E m):={x:E m | LI t x∈K}
   by_cases ht:t∈Jw a b
   ·rw [Hr ht]
    have gF:Kt.Nonempty:=by
     by_cases gJ:a=b
     ·have Ek:t=p 0:=le_antisymm (by linarith [ht.2,gJ]) ht.1
      exact ⟨LJ p,by show LI t (LJ p)∈K;rw [Ek,LK];exact hpK⟩
     ·have a3:a<b:=FH al gJ
      let s:O:=(t-a)/(b-a);have yc:0<=s:=Jh (by linarith [ht.1]) (by linarith)
      have pE:s<=1:=(div_le_one (by linarith)).mpr (by linarith [ht.2])
      let z:E (m+1):=(1-s)•p+s•q;have Cc:z∈K:=hKconv hpK hqK (by linarith) yc (by ring)
      have yz:z 0=t:=by
       dsimp only [z,s];change (1-(t-a)/(b-a))*a+((t-a)/(b-a))*b=t;have ar:b-a≠0:=FR (sub_pos.mpr a3);field_simp [ar];ring
      exact ⟨LJ z,by show LI t (LJ z)∈K;rw [←yz,LK];exact Cc⟩
    have ew:J3 Kt:=hKcomp.isClosed.preimage (continuous_consE t);have oc:IJ Kt:=by
     obtain ⟨rR,hR⟩:=hKcomp.isBounded.subset_closedBall (0:E (m+1));refine IC ew ?_;rw [IB 0];refine ⟨rR,fun x hx=> ?_⟩
     have h1:‖LI t x‖<=rR:=by
      have:=hR hx;rwa [Iv,FW] at this
     rw [Iv,FW];have h2:‖x‖<=‖LI t x‖:=by
      have rE:‖x‖^2<=‖LI t x‖^2:=by
       rw [Gn,Gn,KB];have h0:0<=‖(LI t x) 0‖^2:=Il _;have mF:∑i:Fw m,‖(LI t x) i.succ‖^2=∑i:Fw m,‖x i‖^2:=by
        refine E0 rfl fun i _=>rfl
       linarith
      nlinarith [G0 x,G0 (LI t x)]
     linarith
    have od:IA O Kt:=by
     intro x hx y hy c d hc hd ie
     show LI t (c•x+d•y)∈K
     have:LI t (c•x+d•y)=c•LI t x+d•LI t y:=by
      rw [←consE_smul,←consE_smul,←consE_add];congr 1;linear_combination -t*ie
     rw [this];exact hKconv hx hy hc hd ie
    exact isVal_ind_compact_convex gF oc od
   ·rw [Gz ht]
    have mV:Kt=∅:=by
     ext x;simp only [Kt,Gu,R.mem_empty_iff_false,iff_false];intro hx;exact ht ⟨hpmin hx,hqmax hx⟩
    have xi:ind Kt=0:=by ext x;simp [ind,mV]
    rw [xi];exact isVal_zero m
  have dR:(fun t=>chi m (fun x=>ind K (LI t x)))=
    fun t=>if t∈Jw a b then 1 else 0:=funext fun t=>(bC t).2
  have n9:=isStep_const_Icc 1 al;refine ⟨⟨fun t=>(bC t).1, ?_⟩, ?_⟩
  ·change IsStep (fun t=>chi m (fun x=>ind K (LI t x)))
   rw [dR];exact n9.1
  ·change chi1 (fun t=>chi m (fun x=>ind K (LI t x)))=1
   rw [dR];exact n9.2
def relint {m:Y} (K:R (E m)):R (E m):=
 {x∈K | ∀ F:R (E m),E5 O K F ->x∈F ->F=K}
structure HPoly (m:Y) where
 K:R (E m)
 kne:K.Nonempty
 kcomp:IJ K
 kconv:IA O K
 I:Type
 hIfin:E6 I
 a:I ->E m
 c:I ->O
 hK:K={x:E m | x∈H2 O K∧∀ i:I,N O (a i) x<=c i}
def HPoly.strictInt {m:Y} (H:HPoly m):R (E m):=
 {x∈H.K | ∀ i:H.I,(∃ y∈H.K,N O (H.a i) y<H.c i) ->N O (H.a i) x<H.c i}
lemma HPoly.strictInt_nonempty {m:Y} (H:HPoly m):H.strictInt.Nonempty:=by
 classical
 let _:=H.hIfin;let J:M H.I:=E4.filter (fun i=>∃ y∈H.K,N O (H.a i) y<H.c i)
 by_cases hJ:J.Nonempty
 ·choose w zA hwlt using fun i (hi:i∈J)=>(ES.mp hi).2
  let x:E m:=((J.card:O)⁻¹)•∑i∈J,if hi:i∈J then w i hi else 0
  have a5:(0:O)<J.card:=Nat.cast_pos.mpr (M.card_pos.mpr hJ);have hU:x∈H.K:=by
   have Cv:=H.kconv.centerMass_mem (t:=J) (w:=fun _=>(J.card:O)⁻¹)
    (z:=fun i=>if hi:i∈J then w i hi else 0)
    (fun _ _=>inv_nonneg.mpr (K7 _))
    (by rw [Gd,HD,mul_inv_cancel₀ (FR a5)];exact Hl)
    (fun i hi=>by simp only [hi,↓reduceDIte];exact zA i hi)
   rw [Fv _ _
    (by rw [Gd,HD,mul_inv_cancel₀ (FR a5)])] at Cv
   simpa [x,JS] using Cv
  refine ⟨x,hU,fun i hi=> ?_⟩
  have rl:i∈J:=ES.mpr ⟨EY i,hi⟩;have rq:∀ j∈J,N O (H.a i) (if hj:j∈J then w j hj else 0)<=H.c i:=by
   intro j hj;simp only [hj,↓reduceDIte];have CR:w j hj∈H.K:=zA j hj;rw [H.hK] at CR;exact CR.2 i
  have xx:N O (H.a i) (if nc:i∈J then w i nc else 0)<H.c i:=by
   simp only [rl,↓reduceDIte];exact hwlt i rl
  have cr:∑j∈J,N O (H.a i) (if hj:j∈J then w j hj else 0)<
    ∑_j∈J,H.c i:=Ix rq ⟨i,rl,xx⟩
  simp only [Gd,HD] at cr;have cH:N O (H.a i) x=(J.card:O)⁻¹*
    ∑j∈J,N O (H.a i) (if hj:j∈J then w j hj else 0):=by
   dsimp only [x];rw [Fy,Jz]
  rw [cH,inv_mul_lt_iff₀ a5];exact cr
 ·obtain ⟨x,hx⟩:=H.kne
  refine ⟨x,hx,fun i hi=>(hJ ⟨i,ES.mpr ⟨EY i,hi⟩⟩).elim⟩
lemma HPoly.strictInt_eq_relint {m:Y} (H:HPoly m):H.strictInt=relint H.K:=by
 classical
 let _:=H.hIfin;ext x;constructor
 ·intro ⟨hU,hx_strict⟩
  refine ⟨hU,fun F hF du=> ?_⟩
  obtain ⟨l,hl⟩:=hF ⟨x,du⟩;refine GQ hF.subset fun y hyK=> ?_
  let J:M H.I:=E4.filter (fun i=>∃ z∈H.K,N O (H.a i) z<H.c i)
  have lK:∃ ε:O,0<ε∧∀ i∈J,ε* |N O (H.a i) (x-y)| <=H.c i-N O (H.a i) x:=by
   by_cases hJ:J.Nonempty
   ·let mM:=J.sup' hJ (fun i=> |N O (H.a i) (x-y)| +1)
    let δ:=J.inf' hJ (fun i=>H.c i-N O (H.a i) x)
    have hM:0< mM:=by
     obtain ⟨i,hi⟩:=hJ;exact JF (by positivity)
      (Hn (f:=fun i=> |N O (H.a i) (x-y)| +1) hi)
    have zK:0<δ:=by
     rw [IZ];intro i hi;linarith [hx_strict i (ES.mp hi).2]
    refine ⟨δ/mM,by positivity,fun i hi=> ?_⟩
    have h1: |N O (H.a i) (x-y)| <=mM:=
     le_trans (by linarith) (Hn (f:=fun i=> |N O (H.a i) (x-y)| +1) hi)
    have h2:δ<=H.c i-N O (H.a i) x:=JA (f:=fun i=>H.c i-N O (H.a i) x) hi
    calc
     δ/mM* |N O (H.a i) (x-y)| <=δ/mM*mM:=Fn h1 (by positivity)
     _=δ:=by field_simp
     _<=H.c i-N O (H.a i) x:=h2
   ·exact ⟨1,Hl,fun i hi=>(hJ ⟨i,hi⟩).elim⟩
  obtain ⟨ε,hε_pos,hε_bound⟩:=lK;let w:E m:=x+ε•(x-y);have zA:w∈H.K:=by
   rw [H.hK];refine ⟨?_,fun i=> ?_⟩
   ·have ky:x∈H2 O H.K:=HR O H.K hU
    have hv:x-y∈Fg O H.K:=FG O hU hyK;have yh:ε•(x-y)∈(H2 O H.K).direction:=by
     rw [FB];exact F1 _ _ hv
    have:=Is yh ky;simpa [w,Ic,H0] using this
   ·have ds:N O (H.a i) w=N O (H.a i) x+ε*N O (H.a i) (x-y):=by
     dsimp only [w];rw [FX,Fy]
    rw [ds];by_cases rl:i∈J
    ·have hb:=hε_bound i rl
     have h1:ε*N O (H.a i) (x-y)<=ε* |N O (H.a i) (x-y)| :=
      Fn (Kg _) hε_pos.le
     linarith
    ·have cS:∀ z∈H.K,H.c i<=N O (H.a i) z:=by
      intro z hz;by_contra a3;push Not at a3;exact rl (ES.mpr ⟨EY i,z,hz,a3⟩)
     have DM:N O (H.a i) x=H.c i:=
      le_antisymm ((H.hK ▸ hU).2 i) (cS x hU)
     have DN:N O (H.a i) y=H.c i:=
      le_antisymm ((H.hK ▸ hyK).2 i) (cS y hyK)
     rw [F8,DM,DN,G5,mul_zero,GZ]
  rw [hl] at du ⊢;have jH:l w<=l x:=du.2 w zA;have Bk:l w=l x+ε*(l x-l y):=by
   dsimp only [w];rw [Ge,FC,GC,Fr]
  have uv:l x<=l y:=by nlinarith
  have lk:l y=l x:=le_antisymm (du.2 y hyK) uv;exact ⟨hyK,fun z hz=>by rw [lk];exact du.2 z hz⟩
 ·intro ⟨hU,hx_rel⟩
  refine ⟨hU,fun i ⟨y,hyK,hylt⟩=> ?_⟩
  have b4:N O (H.a i) x<=H.c i:=(H.hK ▸ hU).2 i;refine FH b4 ?_;intro aq;let F:R (E m):={z∈H.K | ∀ w∈H.K,N O (H.a i) w<=N O (H.a i) z}
  have kM:E5 O H.K F:=fun _=>
   ⟨Gx O (E m) (H.a i),by ext z;simp [F]⟩
  have du:x∈F:=⟨hU,fun w hw=>by rw [aq];exact (H.hK ▸ hw).2 i⟩
  have wq:F=H.K:=hx_rel F kM du;have B5:y∈F:=wq.symm ▸ hyK;have:=B5.2 x hU;linarith
def HPoly.slice {m:Y} (H:HPoly (m+1)) (t:O)
  (gF:{x:E m | LI t x∈H.K}.Nonempty):HPoly m where
 K:={x:E m | LI t x∈H.K}
 kne:=gF
 kcomp:=by
  let Kt:R (E m):={x:E m | LI t x∈H.K}
  have ew:J3 Kt:=H.kcomp.isClosed.preimage (continuous_consE t);obtain ⟨rR,hR⟩:=H.kcomp.isBounded.subset_closedBall (0:E (m+1));refine IC ew ?_;rw [IB 0];refine ⟨rR,fun x hx=> ?_⟩
  have h1:‖LI t x‖<=rR:=by
   have:=hR hx;rwa [Iv,FW] at this
  rw [Iv,FW];have rE:‖x‖^2<=‖LI t x‖^2:=by
   rw [Gn,Gn,KB];have h0:0<=‖(LI t x) 0‖^2:=Il _;have mF:∑i:Fw m,‖(LI t x) i.succ‖^2=∑i:Fw m,‖x i‖^2:=
    E0 rfl fun _ _=>rfl
   linarith
  nlinarith [G0 x,G0 (LI t x)]
 kconv:=by
  intro x hx y hy c d hc hd ie
  show LI t (c•x+d•y)∈H.K
  have:LI t (c•x+d•y)=c•LI t x+d•LI t y:=by
   rw [←consE_smul,←consE_smul,←consE_add];congr 1;linear_combination -t*ie
  rw [this];exact H.kconv hx hy hc hd ie
 I:=H.I
 hIfin:=H.hIfin
 a:=fun i=>LJ (H.a i)
 c:=fun i=>H.c i-(H.a i) 0*t
 hK:=by
  let Kt:R (E m):={x:E m | LI t x∈H.K}
  have oy:∀ x∈H2 O Kt,LI t x∈H2 O H.K:=by
   let bT:E m→ᵃ[O] E (m+1):=
    {toFun:=LI t
     linear:=
      {toFun:=LI 0
       map_add':=fun x y=>by simpa using consE_add 0 0 x y
       map_smul':=fun c x=>by simpa using consE_smul c 0 x}
     map_vadd':=fun x v=>by
      change LI t (v+x)=LI 0 v+LI t x;simpa [H0] using consE_add 0 t v x}
   intro x hx;have h1:bT x∈(H2 O Kt).map bT:=Fo bT hx;rw [AffineSubspace.map_span] at h1;have ax:bT '' Kt⊆H.K:=by rintro _ ⟨y,hy,rfl⟩;exact hy
   exact affineSpan_mono O ax h1
  ext x;simp only [Gu];constructor
  ·intro hx
   refine ⟨HR O Kt hx,fun i=> ?_⟩
   have hU:LI t x∈H.K:=hx;rw [H.hK] at hU;have h1:=hU.2 i;rw [inner_consE] at h1;linarith
  ·intro ⟨ky,hineq⟩
   show LI t x∈H.K
   rw [H.hK];refine ⟨oy x ky,fun i=> ?_⟩
   rw [inner_consE];linarith [hineq i]
lemma isVal_ind_strictInt:
  ∀ {m:Y} (H:HPoly m),
   IsVal m (ind H.strictInt)∧chi m (ind H.strictInt)=(-1:Z)^(X H.K)
 | 0,H=>by
  obtain ⟨x,hx⟩:=H.strictInt_nonempty;have jN:(0:E 0)∈H.strictInt:=by rwa [Subsingleton.elim x 0] at hx
  have j5:X H.K=0:=by
   have:X H.K<=Fl O (E 0):=G4 _;rw [Fi] at this;omega
  refine ⟨trivial, ?_⟩;change ind H.strictInt 0=(-1:Z)^X H.K;simp [ind,jN,j5]
 | m+1,H=>by
  classical
  let _:=H.hIfin;let π:E (m+1) ->O:=fun x=>x 0
  have d1:Ku π:=JX 2 (fun _:Fw (m+1)=>O) 0
  obtain ⟨p,hpK,hpmin⟩:=H.kcomp.exists_isMinOn H.kne d1.continuousOn;obtain ⟨q,hqK,hqmax⟩:=H.kcomp.exists_isMaxOn H.kne d1.continuousOn;let a:O:=p 0;let b:O:=q 0;have al:a<=b:=hpmin hqK;by_cases gJ:a=b
  ·
   have eV:∀ z∈H.K,z 0=a:=fun z hz=>le_antisymm (gJ ▸ hqmax hz) (hpmin hz)
   have tk:{x:E m | LI a x∈H.K}.Nonempty:=
    ⟨LJ p,by show LI a (LJ p)∈H.K;rw [LK];exact hpK⟩
   let Ha:HPoly m:=H.slice a tk;have l0:∀ (i:H.I) (x:E m),N O (Ha.a i) x-Ha.c i=N O (H.a i) (LI a x)-H.c i:=
    fun i x=>by dsimp only [Ha,HPoly.slice];rw [inner_consE];ring
   have i3:X Ha.K=X H.K:=by
    let L:E m→ₗ[O] E (m+1):=
     {toFun:=LI 0
      map_add':=fun x y=>by simpa using consE_add 0 0 x y
      map_smul':=fun c x=>by simpa using consE_smul c 0 x}
    have jS:Fe L:=fun x y h=>by
     simpa [L,tailE_consE] using E8 LJ h
    have pg:(Fg O Ha.K).map L=Fg O H.K:=by
     let bT:E m→ᵃ[O] E (m+1):=
      {toFun:=LI a
       linear:=L
       map_vadd':=fun x v=>by
        change LI a (v+x)=LI 0 v+LI a x;simpa [H0] using consE_add 0 a v x}
     have ig:bT '' Ha.K=H.K:=by
      ext z;constructor
      ·rintro ⟨x,hx,rfl⟩;exact hx
      ·intro hz
       refine ⟨LJ z, ?_,by change LI a (LJ z)=z;rw [←eV z hz,LK]⟩
       show LI a (LJ z)∈H.K;rw [←eV z hz,LK];exact hz
     rw [←ig];exact Hm bT
    unfold X;rw [←pg];exact (Hk L jS _).finrank_eq
   have bC:∀ t:O,
     IsVal m (fun x=>ind H.strictInt (LI t x))∧
     chi m (fun x=>ind H.strictInt (LI t x))=
      if t∈Jw a a then (-1:Z)^X H.K else 0:=by
    intro t;by_cases mE:t=a
    ·subst mE
     have g5:(fun x=>ind H.strictInt (LI a x))=ind Ha.strictInt:=by
      ext x;simp only [ind];have un:LI a x∈H.strictInt↔x∈Ha.strictInt:=by
       constructor
       ·intro ⟨hU,hxst⟩
        refine ⟨hU,fun i ⟨y,hyK,hylt⟩=> ?_⟩
        have w9:=l0 i y;have AT:=l0 i x;have h1:N O (H.a i) (LI a y)<H.c i:=by
         change N O (Ha.a i) y<Ha.c i at hylt;linarith
        have h2:=hxst i ⟨LI a y,hyK,h1⟩;change N O (Ha.a i) x<Ha.c i;linarith
       ·intro ⟨hU,hxst⟩
        refine ⟨hU,fun i ⟨z,Cc,hzlt⟩=> ?_⟩
        have cO:LI a (LJ z)=z:=by rw [←eV z Cc,LK]
        have AU:=l0 i (LJ z);have AT:=l0 i x;have h1:N O (Ha.a i) (LJ z)<Ha.c i:=by
         rw [cO] at AU;linarith
        have h2:=hxst i ⟨LJ z,by show LI a (LJ z)∈H.K;rwa [cO],h1⟩
        change N O (Ha.a i) x<Ha.c i at h2;linarith
      simp [un]
     rw [g5,Hr ⟨le_refl a,le_refl a⟩,←i3];exact isVal_ind_strictInt Ha
    ·have cS:t∉Jw a a:=fun h=>mE (le_antisymm h.2 h.1)
     rw [Gz cS];have h0:(fun x=>ind H.strictInt (LI t x))=0:=by
      ext x;simp only [ind,Pi.zero_apply,ite_eq_right_iff,one_ne_zero,imp_false];intro hx;exact mE (eV _ hx.1)
     rw [h0];exact isVal_zero m
   have dR:(fun t=>chi m (fun x=>ind H.strictInt (LI t x)))=
     fun t=>if t∈Jw a a then (-1:Z)^X H.K else 0:=funext fun t=>(bC t).2
   have n9:=isStep_const_Icc ((-1:Z)^X H.K) (le_refl a);refine ⟨⟨fun t=>(bC t).1, ?_⟩, ?_⟩
   ·change IsStep (fun t=>chi m (fun x=>ind H.strictInt (LI t x)))
    rw [dR];exact n9.1
   ·change chi1 (fun t=>chi m (fun x=>ind H.strictInt (LI t x)))=(-1:Z)^X H.K
    rw [dR];exact n9.2
  ·
   have a3:a<b:=FH al gJ;have w6:1<=X H.K:=by
    have ar:q-p≠0:=fun h=>by
     have:=E8 (fun v:E (m+1)=>v 0) h
     simp only [HK,K9] at this;linarith
    have aj:q-p∈Fg O H.K:=FG O hqK hpK;have h1:1<=Fl O (E2 O {q-p}):=by
     rw [FP ar]
    exact h1.trans (G7 (FZ.mpr (FA.mpr aj)))
   have mC:∀ z∈H.strictInt,z 0∈KH a b:=by
    intro z hz;rw [H.strictInt_eq_relint] at hz;have lg:a<=z 0:=hpmin hz.1;have b4:z 0<=b:=hqmax hz.1;refine ⟨FH lg ?_,FH b4 ?_⟩
    ·intro aq
     let e0:E (m+1):=EZ 0 (-1);let F:={w∈H.K | ∀ u∈H.K,N O e0 u<=N O e0 w}
     have aD:E5 O H.K F:=fun _=>
      ⟨Gx O (E (m+1)) e0,by ext w;simp [F]⟩
     have vC:z∈F:=⟨hz.1,fun u hu=>by
      have h1:N O e0 u= -(u 0):=by
       rw [GI,Gf (0:Fw (m+1))]
       ·simp [e0]
       ·intro j _ hj;simp [e0,hj]
       ·simp
      have h2:N O e0 z= -(z 0):=by
       rw [GI,Gf (0:Fw (m+1))]
       ·simp [e0]
       ·intro j _ hj;simp [e0,hj]
       ·simp
      have EK:a<=u 0:=hpmin hu;rw [h1,h2,←aq];linarith⟩
     have wq:=hz.2 F aD vC;have D6:q∈F:=wq.symm ▸ hqK;have xu:=D6.2 z hz.1;have h1:N O e0 q= -b:=by
      rw [GI,Gf (0:Fw (m+1))]
      ·simp [e0,b]
      ·intro j _ hj;simp [e0,hj]
      ·simp
     have h2:N O e0 z= -a:=by
      rw [GI,Gf (0:Fw (m+1))]
      ·simp [e0,←aq]
      ·intro j _ hj;simp [e0,hj]
      ·simp
     rw [h1,h2] at xu;linarith
    ·intro aq
     let e0:E (m+1):=EZ 0 1;let F:={w∈H.K | ∀ u∈H.K,N O e0 u<=N O e0 w}
     have aD:E5 O H.K F:=fun _=>
      ⟨Gx O (E (m+1)) e0,by ext w;simp [F]⟩
     have vC:z∈F:=⟨hz.1,fun u hu=>by
      have h1:N O e0 u=u 0:=by
       rw [GI,Gf (0:Fw (m+1))]
       ·simp [e0]
       ·intro j _ hj;simp [e0,hj]
       ·simp
      have h2:N O e0 z=z 0:=by
       rw [GI,Gf (0:Fw (m+1))]
       ·simp [e0]
       ·intro j _ hj;simp [e0,hj]
       ·simp
      rw [h1,h2,aq];exact hqmax hu⟩
     have wq:=hz.2 F aD vC;have D4:p∈F:=wq.symm ▸ hpK;have xt:=D4.2 z hz.1;have h1:N O e0 p=a:=by
      rw [GI,Gf (0:Fw (m+1))]
      ·simp [e0,a]
      ·intro j _ hj;simp [e0,hj]
      ·simp
     have h2:N O e0 z=b:=by
      rw [GI,Gf (0:Fw (m+1))]
      ·simp [e0,aq]
      ·intro j _ hj;simp [e0,hj]
      ·simp
     rw [h1,h2] at xt;linarith
   obtain ⟨z₀,hz₀⟩:=H.strictInt_nonempty;have cv:=mC z₀ hz₀;have bC:∀ t:O,
     IsVal m (fun x=>ind H.strictInt (LI t x))∧
     chi m (fun x=>ind H.strictInt (LI t x))=
      if t∈KH a b then (-1:Z)^(X H.K-1) else 0:=by
    intro t;by_cases ht:t∈KH a b
    ·rw [Hr ht]
     have Ey:∃ zt:E (m+1),zt∈H.strictInt∧zt 0=t:=by
      rcases FV t (z₀ 0) with h1 | h1 | h1
      ·let s:O:=(t-a)/(z₀ 0-a)
       have yc:0<s:=IN (by linarith [ht.1]) (by linarith [cv.1])
       have pE:s<1:=(JO (by linarith [cv.1])).mpr (by linarith)
       let zt:E (m+1):=(1-s)•p+s•z₀;refine ⟨zt,⟨H.kconv hpK hz₀.1 (by linarith) yc.le (by ring),fun i hi=> ?_⟩, ?_⟩
       ·have CG:N O (H.a i) p<=H.c i:=(H.hK ▸ hpK).2 i
        have yA:N O (H.a i) z₀<H.c i:=hz₀.2 i hi;dsimp only [zt];rw [FX,Fy,Fy];nlinarith
       ·dsimp only [zt,s]
        change (1-(t-a)/(z₀ 0-a))*a+((t-a)/(z₀ 0-a))*z₀ 0=t;have ar:z₀ 0-a≠0:=FR (by linarith [cv.1])
        field_simp [ar];ring
      ·exact ⟨z₀,hz₀,h1.symm⟩
      ·let s:O:=(b-t)/(b-z₀ 0)
       have yc:0<s:=IN (by linarith [ht.2]) (by linarith [cv.2])
       have pE:s<1:=(JO (by linarith [cv.2])).mpr (by linarith)
       let zt:E (m+1):=(1-s)•q+s•z₀;refine ⟨zt,⟨H.kconv hqK hz₀.1 (by linarith) yc.le (by ring),fun i hi=> ?_⟩, ?_⟩
       ·have CH:N O (H.a i) q<=H.c i:=(H.hK ▸ hqK).2 i
        have yA:N O (H.a i) z₀<H.c i:=hz₀.2 i hi;dsimp only [zt];rw [FX,Fy,Fy];nlinarith
       ·dsimp only [zt,s]
        change (1-(b-t)/(b-z₀ 0))*b+((b-t)/(b-z₀ 0))*z₀ 0=t;have ar:b-z₀ 0≠0:=FR (by linarith [cv.2])
        field_simp [ar];ring
     obtain ⟨zt,hzt_st,hzt0⟩:=Ey;have gF:{x:E m | LI t x∈H.K}.Nonempty:=
      ⟨LJ zt,by show LI t (LJ zt)∈H.K;rw [←hzt0,LK];exact hzt_st.1⟩
     let Ht:HPoly m:=H.slice t gF;have l1:∀ (i:H.I) (x:E m),N O (Ht.a i) x-Ht.c i=N O (H.a i) (LI t x)-H.c i:=
      fun i x=>by dsimp only [Ht,HPoly.slice];rw [inner_consE];ring
     have g5:(fun x=>ind H.strictInt (LI t x))=ind Ht.strictInt:=by
      ext x;simp only [ind];have un:LI t x∈H.strictInt↔x∈Ht.strictInt:=by
       constructor
       ·intro ⟨hU,hxst⟩
        refine ⟨hU,fun i ⟨y,hyK,hylt⟩=> ?_⟩
        have h1:N O (H.a i) (LI t y)<H.c i:=by linarith [l1 i y]
        have h2:=hxst i ⟨LI t y,hyK,h1⟩;linarith [l1 i x]
       ·intro ⟨hU,hxst⟩
        refine ⟨hU,fun i hi=> ?_⟩
        have vE:N O (H.a i) zt<H.c i:=hzt_st.2 i hi;have h1:N O (Ht.a i) (LJ zt)<Ht.c i:=by
         have cO:LI t (LJ zt)=zt:=by rw [←hzt0,LK]
         linarith [l1 i (LJ zt),cO ▸ vE]
        have h2:=hxst i ⟨LJ zt,by
         show LI t (LJ zt)∈H.K
         rw [←hzt0,LK];exact hzt_st.1,h1⟩
        linarith [l1 i x]
      simp [un]
     have k9:X Ht.K=X H.K-1:=by
      let L:E m→ₗ[O] E (m+1):=
       {toFun:=LI 0
        map_add':=fun x y=>by simpa using consE_add 0 0 x y
        map_smul':=fun c x=>by simpa using consE_smul c 0 x}
      have jS:Fe L:=fun x y h=>by
       simpa [L,tailE_consE] using E8 LJ h
      let f0:Fg O H.K→ₗ[O] O:=
       {toFun:=fun v=>(v:E (m+1)) 0
        map_add':=fun _ _=>rfl
        map_smul':=fun _ _=>rfl}
      have oY:Gk f0=⊤:=by
       rw [IE];intro r _;have x4:q-p∈Fg O H.K:=FG O hqK hpK;have ar:b-a≠0:=FR (sub_pos.mpr a3);refine ⟨⟨(r/(b-a))•(q-p),F1 _ _ x4⟩, ?_⟩;change (r/(b-a))*(b-a)=r;field_simp [ar]
      have rp:(Hy f0).map (Fg O H.K).subtype=
        (Fg O Ht.K).map L:=by
       apply le_antisymm
       ·rintro v ⟨⟨w,hw_vs⟩,hw_ker,rfl⟩
        let J:M H.I:=E4.filter (fun i=>∃ z∈H.K,N O (H.a i) z<H.c i)
        have lK:∃ ε:O,0<ε∧∀ i∈J,ε* |N O (H.a i) w| <=H.c i-N O (H.a i) zt:=by
         by_cases hJ:J.Nonempty
         ·let mM:=J.sup' hJ (fun i=> |N O (H.a i) w| +1)
          let δ:=J.inf' hJ (fun i=>H.c i-N O (H.a i) zt)
          have hM:0< mM:=by
           obtain ⟨i,hi⟩:=hJ;exact JF (by positivity)
            (Hn (f:=fun i=> |N O (H.a i) w| +1) hi)
          have zK:0<δ:=by
           rw [IZ];intro i hi;linarith [hzt_st.2 i (ES.mp hi).2]
          refine ⟨δ/mM,by positivity,fun i hi=> ?_⟩
          have h1: |N O (H.a i) w| <=mM:=
           le_trans (by linarith) (Hn (f:=fun i=> |N O (H.a i) w| +1) hi)
          have h2:δ<=H.c i-N O (H.a i) zt:=JA (f:=fun i=>H.c i-N O (H.a i) zt) hi
          calc
           δ/mM* |N O (H.a i) w| <=δ/mM*mM:=Fn h1 (by positivity)
           _=δ:=by field_simp
           _<=H.c i-N O (H.a i) zt:=h2
         ·exact ⟨1,Hl,fun i hi=>(hJ ⟨i,hi⟩).elim⟩
        obtain ⟨ε,hε_pos,hε_bound⟩:=lK;have Ch:zt+ε•w∈H.K:=by
         rw [H.hK];refine ⟨?_,fun i=> ?_⟩
         ·have h1:ε•w∈(H2 O H.K).direction:=by
           rw [FB];exact F1 _ _ hw_vs
          have:=Is h1 (HR O H.K hzt_st.1);simpa [Ic,H0] using this
         ·rw [FX,Fy]
          by_cases rl:i∈J
          ·have hb:=hε_bound i rl
           have h1:ε*N O (H.a i) w<=ε* |N O (H.a i) w| :=
            Fn (Kg _) hε_pos.le
           linarith
          ·have gQ:∀ z∈H.K,N O (H.a i) z=H.c i:=by
            intro z hz;refine le_antisymm ((H.hK ▸ hz).2 i) ?_;by_contra xw;push Not at xw;exact rl (ES.mpr ⟨EY i,z,hz,xw⟩)
           have C1:N O (H.a i) w=0:=by
            have nv:Fg O H.K<=(E2 O {H.a i})ᗮ:=by
             rw [Hb,FZ];rintro _ ⟨ba,hx₁,cW,hx₂,rfl⟩;change ba-cW∈(E2 O {H.a i})ᗮ;rw [Fh,F8,
              gQ ba hx₁,gQ cW hx₂,G5]
            have BX:=nv hw_vs;rwa [Fh] at BX
           rw [gQ zt hzt_st.1,C1,mul_zero,GZ]
        have dH:w 0=0:=hw_ker;have sX:LJ zt∈Ht.K:=by
         show LI t (LJ zt)∈H.K;rw [←hzt0,LK];exact hzt_st.1
        have zX:LJ (zt+ε•w)∈Ht.K:=by
         show LI t (LJ (zt+ε•w))∈H.K
         have zR:(zt+ε•w) 0=t:=by
          change zt 0+ε*w 0=t;rw [hzt0,dH,mul_zero,GZ]
         rw [←zR,LK];exact Ch
        have bA:ε•LJ w∈Fg O Ht.K:=by
         have aq:LJ (zt+ε•w) -ᵥ LJ zt=ε•LJ w:=by
          ext j;change (zt j.succ+ε*w j.succ)-zt j.succ=ε*w j.succ;ring
         rw [←aq];exact FG O zX sX
        have vb:LJ w∈Fg O Ht.K:=by
         have:LJ w=ε⁻¹•(ε•LJ w):=by rw [inv_smul_smul₀ (FR hε_pos)]
         rw [this];exact F1 _ _ bA
        refine ⟨LJ w,vb, ?_⟩;change LI 0 (LJ w)=w;rw [←dH,LK]
       ·rintro _ ⟨u,hu,rfl⟩
        have tn:L u∈Fg O H.K:=by
         let bT:E m→ᵃ[O] E (m+1):=
          {toFun:=LI t
           linear:=L
           map_vadd':=fun x v=>by
            change LI t (v+x)=LI 0 v+LI t x;simpa [H0] using consE_add 0 t v x}
         have ax:bT '' Ht.K⊆H.K:=by rintro _ ⟨x,hx,rfl⟩;exact hx
         have h1:L u∈(Fg O Ht.K).map bT.linear:=⟨u,hu,rfl⟩;rw [Hm] at h1;exact Le O ax h1
        exact ⟨⟨L u,tn⟩,rfl,rfl⟩
      have ja:=Iy f0;rw [oY,Im,Gb.finrank_self] at ja;have rk:Fl O (Hy f0)=X Ht.K:=by
       have h1:=(Hk (Fg O H.K).subtype
        (Fg O H.K).injective_subtype (Hy f0)).finrank_eq
       have h2:=(Hk L jS (Fg O Ht.K)).finrank_eq;rw [rp] at h1;exact h1.trans h2.symm
      rw [rk] at ja;change 1+X Ht.K=X H.K at ja;omega
     rw [g5,←k9];exact isVal_ind_strictInt Ht
    ·rw [Gz ht]
     have h0:(fun x=>ind H.strictInt (LI t x))=0:=by
      ext x;simp only [ind,Pi.zero_apply,ite_eq_right_iff,one_ne_zero,imp_false];intro hx;exact ht (mC _ hx)
     rw [h0];exact isVal_zero m
   have dR:(fun t=>chi m (fun x=>ind H.strictInt (LI t x)))=
     fun t=>if t∈KH a b then (-1:Z)^(X H.K-1) else 0:=
    funext fun t=>(bC t).2
   have wy:=isStep_const_Ioo ((-1:Z)^(X H.K-1)) a3;have fi: -((-1:Z)^(X H.K-1))=(-1:Z)^X H.K:=by
    have:X H.K=(X H.K-1)+1:=by omega
    conv_rhs=>rw [this,pow_succ]
    ring
   refine ⟨⟨fun t=>(bC t).1, ?_⟩, ?_⟩
   ·change IsStep (fun t=>chi m (fun x=>ind H.strictInt (LI t x)))
    rw [dR];exact wy.1
   ·change chi1 (fun t=>chi m (fun x=>ind H.strictInt (LI t x)))=(-1:Z)^X H.K
    rw [dR,wy.2,fi]
lemma exists_hpoly_of_convexHull {m:Y} (S:M (E m)) (b5:S.Nonempty):
  ∃ H:HPoly m,H.K=U O (W S):=by
 classical
 let P:=U O (W S);let k:=X P;obtain ⟨s₀,hs₀⟩:=b5;let wW:ET O (E m):=Fg O P;let bW:JK (Fw k) O wW:=(Jv O wW).reindex (finCongr rfl);let e:E k≃ₗᵢ[O] wW:=bW.repr.symm;have g8:∀ x∈P,x-s₀∈wW:=fun x hx=>
  FG O hx (EV O _ hs₀)
 let eP:M (E k):=S.image (fun s=>if hs:s∈P then e.symm ⟨s-s₀,g8 s hs⟩ else 0)
 have qY:eP.Nonempty:=⟨e.symm ⟨s₀-s₀,g8 s₀ (EV O _ hs₀)⟩,
  Gi.mpr ⟨s₀,hs₀,by rw [IM (EV O _ hs₀)]⟩⟩
 let bT:E k→ᵃ[O] E m:=
  {toFun:=fun y=>s₀+(e y:E m)
   linear:=wW.subtype.comp e.toLinearEquiv.toLinearMap
   map_vadd':=fun p v=>by
    simp only [Ic,J4,ET.coe_subtype,
     LinearEquiv.coe_coe,Ki,Ge,H9]
    abel}
 have lf:bT '' (eP:R (E k))=(S:R (E m)):=by
  ext x;simp only [Ks,Fj,eP,Gi];constructor
  ·rintro ⟨_,⟨s,hs,rfl⟩,rfl⟩
   have BK:s∈P:=EV O _ hs;simp [bT,BK];exact hs
  ·intro hx
   have bL:x∈P:=EV O _ hx;exact ⟨e.symm ⟨x-s₀,g8 x bL⟩,⟨x,hx,by rw [IM bL]⟩,by simp [bT]⟩
 have dn:bT '' (U O (W eP))=P:=by
  rw [Iz,lf]
 have m3:X (U O (W eP))=k:=by
  have kb:Fe bT.linear:=wW.injective_subtype.comp e.injective;have pg:(Fg O (U O (W eP))).map bT.linear=Fg O P:=by
   rw [←dn];exact Hm bT
  have o0:=(Hk bT.linear kb (Fg O (U O (W eP)))).finrank_eq
  calc
   X (U O (W eP))
    =Fl O ((Fg O (U O (W eP))).map bT.linear):=o0
   _=k:=by rw [pg];rfl
 obtain ⟨y₀,hy₀_int⟩:=exists_mem_interior_of_dim_eq eP qY m3;let gv:M (E k):=eP.image (·-y₀)
 have eA:U O (W gv)=(fun y=>y-y₀) '' U O (W eP):=by
  let sh:E k≃ᵃ[O] E k:=JW O (-y₀);have:(gv:R (E k))=sh.toAffineMap '' (eP:R (E k)):=by
   ext y;simp [gv,sh,I9,H0]
  rw [this,←Iz];ext y;simp [sh,I9,H0]
 have nW:(0:E k)∈Fq (U O (W gv)):=by
  rw [eA];change (0:E k)∈Fq ((Jt y₀) '' U O (W eP));rw [←Homeomorph.image_interior];exact ⟨y₀,hy₀_int,G5 y₀⟩
 let ib:M (E k):=(Lq gv).toFinset;have l5:U O (W gv)={y:E k | ∀ a∈ib,N O a y<=1}:=by
  have h1:=Ls gv nW;have h2:Ln (U O (W gv))=U O (W ib):=by
   simpa [ib] using Lr gv nW
  rw [←h1,h2,polar_convexHull];ext y;simp only [Gu];constructor<;>intro h a ha<;>rw [Fk]<;>exact h a ha
 let fq:E m:=bT y₀;have nq:fq∈H2 O P:=by
  have:fq∈P:=dn ▸ Fo bT (FD hy₀_int);exact HR O P this
 refine ⟨{
  K:=P
  kne:=⟨s₀,EV O _ hs₀⟩
  kcomp:=S.finite_toSet.isCompact_convexHull (𝕜:=O)
  kconv:=FU O _
  I:=ib
  hIfin:=inferInstance
  a:=fun i=>(e i.1:E m)
  c:=fun i=>1+N O (e i.1:E m) fq
  hK:=by
   ext x;simp only [Gu];constructor
   ·intro bL
    refine ⟨HR O P bL,fun i=> ?_⟩
    rw [←dn] at bL;obtain ⟨y,hy,rfl⟩:=bL;have zG:y-y₀∈U O (W gv):=eA ▸ Fo _ hy;have b4:N O i.1 (y-y₀)<=1:=(l5 ▸ zG) i.1 i.2;have bA:bT y-fq=(e (y-y₀):E m):=by
     simp [bT,fq,GC]
    have gV:N O (e i.1:E m) (bT y-fq)=N O i.1 (y-y₀):=by
     rw [bA];exact e.inner_map_map i.1 (y-y₀)
    rw [F8] at gV;linarith
   ·intro ⟨ky,hineq⟩
    have ax:x-fq∈wW:=by
     have:=I3 ky nq;rwa [FB] at this
    let y:E k:=e.symm ⟨x-fq,ax⟩;have zG:y∈U O (W gv):=by
     rw [l5];intro a ha;have h1:=hineq ⟨a,ha⟩;have gV:N O (e a:E m) (x-fq)=N O a y:=by
      have ek:x-fq=(e y:E m):=by simp [y]
      rw [ek];exact e.inner_map_map a y
     rw [F8] at gV;linarith
    rw [eA] at zG;obtain ⟨z,hz,hzy⟩:=zG;have iG:x=bT z:=by
     have cO:z=y+y₀:=by rw [←hzy];exact (sub_add_cancel z y₀).symm
     have h1:x-fq=(e y:E m):=by simp [y]
     have h2:bT z-fq=(e y:E m):=by
      rw [cO];simp [bT,fq,Ge]
     exact eq_of_sub_eq_zero (by rw [←sub_sub_sub_cancel_right x (bT z) fq,h1,h2,G5])
    rw [iG,←dn];exact Fo bT hz
 },rfl⟩
theorem euler_poincare_polytope {m:Y} (S:M (E m)) (b5:S.Nonempty)
  [E6 (Faces (U O (W S)))]:
  (∑F:Faces (U O (W S)),(-1:Z)^(X F.1))=1:=by
 classical
 have kl:ind (U O (W S))=
   ∑F:Faces (U O (W S)),ind (relint F.1):=by
  ext x;rw [IH];by_cases bL:x∈U O (W S)
  ·let cw:M (Faces (U O (W S))):=
    E4.filter (fun F=>x∈F.1)
   let rY:Faces (U O (W S)):=
    ⟨U O (W S),⟨x,bL⟩,fun _=>⟨0,by ext y;simp⟩⟩
   have tq:rY∈cw:=
    ES.mpr ⟨EY rY,bL⟩
   let fx:R (E m):=⋂ F∈cw,F.1;have vt:x∈fx:=by
    simp only [fx,J8];intro F hF;exact (ES.mp hF).2
   have iS:E5 O (U O (W S)) fx:=by
    have qv:∀ (C:M (Faces (U O (W S)))),
      C.Nonempty ->E5 O (U O (W S)) (⋂ F∈C,F.1):=by
     intro C hC
     induction C using Km with
     | empty=>exact (M.not_nonempty_empty hC).elim
     | insert F C' hFC' ih=>
      by_cases r2:C'.Nonempty
      ·have aq:(⋂ G∈insert F C',G.1)=F.1∩(⋂ G∈C',G.1):=by
        ext y;simp [J8]
       rw [aq];exact isExposed_inter_of_isExposed F.2.2 (ih r2)
      ·rw [Fm.mp r2]
       simpa using F.2.2
    exact qv cw ⟨_,tq⟩
   let Fx:Faces (U O (W S)):=⟨fx,⟨x,vt⟩,iS⟩;have nA:x∈relint Fx.1:=by
    refine ⟨vt,fun G hG lH=> ?_⟩
    have qN:E5 O (U O (W S)) G:=Lh S iS hG;let nN:Faces (U O (W S)):=⟨G,⟨x,lH⟩,qN⟩;have Ad:nN∈cw:=
     ES.mpr ⟨EY nN,lH⟩
    refine GQ hG.subset fun y hy=> ?_
    simp only [Fx,fx,J8] at hy;exact hy nN Ad
   have jw:∀ F:Faces (U O (W S)),F≠Fx ->x∉relint F.1:=by
    intro F aJ du;have Aa:F∈cw:=ES.mpr ⟨EY _,du.1⟩;have ax:Fx.1⊆F.1:=fun y hy=>by
     simp only [Fx,fx,J8] at hy;exact hy F Aa
    have n6:E5 O F.1 Fx.1:=Lj iS ax F.2.2.subset;have aq:Fx.1=F.1:=du.2 Fx.1 n6 vt;exact aJ (EW aq.symm)
   rw [Gf Fx (fun F _ aJ=>by simp [ind,jw F aJ])
    (fun h=>(h (EY Fx)).elim)]
   simp [ind,bL,nA]
  ·have cS:∀ F:Faces (U O (W S)),x∉relint F.1:=
    fun F du=>bL (F.2.2.subset du.1)
   simp [ind,bL,cS]
 have iv:∀ F:Faces (U O (W S)),IsVal m (ind (relint F.1))∧
   chi m (ind (relint F.1))=(-1:Z)^(X F.1):=by
  intro F;let SF:M (E m):=S.filter (·∈F.1)
  have bw:U O (W SF)=F.1:=by
   have bU:(SF:R (E m))=(S:R (E m))∩F.1:=by ext y;simp [SF]
   rw [bU];exact (Lf S F.2.2).symm
  have b3:SF.Nonempty:=by
   by_contra h;rw [Fm.mp h,GS,Gp] at bw;obtain ⟨y,hy⟩:=F.2.1;rw [←bw] at hy;exact hy
  obtain ⟨H,hHK⟩:=exists_hpoly_of_convexHull SF b3;rw [bw] at hHK;have iz:=H.strictInt_eq_relint;rw [hHK] at iz;have bV:=isVal_ind_strictInt H;rw [iz,hHK] at bV;exact bV
 have aS:=isVal_sum E4 (fun F:Faces (U O (W S))=>ind (relint F.1))
  (fun F _=>(iv F).1)
 have wC:=isVal_ind_compact_convex (K:=U O (W S))
  (by obtain ⟨s,hs⟩:=b5;exact ⟨s,EV O _ hs⟩)
  (S.finite_toSet.isCompact_convexHull (𝕜:=O)) (FU O _)
 have ml:chi m (ind (U O (W S)))=
   ∑F:Faces (U O (W S)),chi m (ind (relint F.1)):=by
  rw [kl];exact aS.2
 rw [wC.2] at ml
 calc
  (∑F:Faces (U O (W S)),(-1:Z)^(X F.1))
   =∑F:Faces (U O (W S)),chi m (ind (relint F.1)):=
    E0 rfl fun F _=>(iv F).2.symm
  _=1:=ml.symm
end
section
def IsFlex {d:Y} {V:Type*} (p:V ->E d) (G:Gl V) (u:V ->E d):Prop:=
 ∀ v w:V,G.Adj v w ->N O (p v-p w) (u v-u w)=0
def IsRigidMotion {d:Y} {V:Type*} (p:V ->E d) (u:V ->E d):Prop:=
 ∃ (A:E d→ₗ[O] E d) (b:E d),
  (∀ x y:E d,N O x (A y)= -N O (A x) y)∧
  ∀ v:V,u v=A (p v)+b
def IsSelfStress {d:Y} {V:Type*} [E6 V] [Gq V]
  (p:V ->E d) (G:Gl V) [DecidableRel G.Adj] (ω:Sym2 V ->O):Prop:=
 (∀ e,e∉G.edgeFinset ->ω e=0)∧
 ∀ v:V,(∑w∈E4.filter (G.Adj v),ω s(v,w)•(p w-p v))=0
def SkewSubmodule (d:Y):ET O (E d→ₗ[O] E d) where
 carrier:={A | ∀ x y:E d,N O x (A y)= -N O (A x) y}
 add_mem':=fun ha hb x y=>by
  have h1:=ha x y;have h2:=hb x y;simp only [LinearMap.add_apply,FX,GN];linarith
 zero_mem':=fun x y=>by simp
 smul_mem':=fun c A hA x y=>by
  simp only [LinearMap.smul_apply,Fy,FN,hA x y];ring
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming SkewSubmodule→LL
lemma finrank_skewSubmodule_four_le:Fl O (LL 4)<=6:=by
 let sL:Fw 6 ->Fw 4×Fw 4:= ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)];let φ:LL 4→ₗ[O] (Fw 6 ->O):=
  {toFun:=fun A k=>N O (EZ (sL k).1 1)
    (A.1 (EZ (sL k).2 1))
   map_add':=fun A B=>by ext k;simp [FX]
   map_smul':=fun c A=>by ext k;simp [Fy] }
 have ag:Fe φ:=by
  intro A B hAB;apply EW;have ux:∀ i j:Fw 4,N O (EZ i 1)
    ((A.1-B.1) (EZ j 1))=0:=by
   have cN:∀ x y:E 4,N O x ((A.1-B.1) y)= -N O ((A.1-B.1) x) y:=by
    intro x y;simp [F8,HM,A.2 x y,B.2 x y];ring
   have j4:∀ i:Fw 4,N O (EZ i 1)
     ((A.1-B.1) (EZ i 1))=0:=by
    intro i;have h:=cN (EZ i 1) (EZ i 1)
    conv_rhs at h=>rw [Fk]
    linarith
   have a3:∀ i j:Fw 4,i<j ->N O (EZ i 1)
     ((A.1-B.1) (EZ j 1))=0:=by
    intro i j a2;have hk:∃ k:Fw 6,sL k=(i,j):=by
     fin_cases i<;>fin_cases j<;>simp at a2
     ·exact ⟨0,rfl⟩
     ·exact ⟨1,rfl⟩
     ·exact ⟨2,rfl⟩
     ·exact ⟨3,rfl⟩
     ·exact ⟨4,rfl⟩
     ·exact ⟨5,rfl⟩
    obtain ⟨k,hk⟩:=hk;have h:=congrFun hAB k;simp only [φ,KV,AddHom.coe_mk,hk] at h;rw [Kp,F8,h,G5]
   intro i j;rcases FV i j with a2 | rfl | jb
   ·exact a3 i j a2
   ·exact j4 i
   ·have h1:=cN (EZ i 1) (EZ j 1)
    conv_rhs at h1=>rw [Fk]
    rw [a3 j i jb,neg_zero] at h1;exact h1
  apply sub_eq_zero.mp;apply Kr;intro x;ext i;have hx:x=∑j:Fw 4,x j•EZ j (1:O):=by
   ext m;change x m=∑j:Fw 4,x j*(EZ j (1:O) m);rw [Gf m (fun j _ hj=>by simp [hj]) (by simp)]
   simp
  have bZ:∀ v:E 4,v i=N O (EZ i 1) v:=fun v=>by
   rw [GI,Gf i]
   ·simp
   ·intro j _ hj;simp [hj]
   ·simp
  change ((A.1-B.1) x) i=(0:E 4) i;rw [K9,bZ,hx,HJ,Jz];refine G6 fun j _=> ?_
  rw [FC,Fy,ux i j,mul_zero]
 calc
  Fl O (LL 4)
   ≤Fl O (Fw 6 ->O):=LinearMap.finrank_le_finrank_of_injective ag
  _=6:=Gb.finrank_fin_fun O
lemma finrank_skewSubmodule_three:Fl O (LL 3)=3:=by
 let sL:Fw 3 ->Fw 3×Fw 3:= ![(0,1),(0,2),(1,2)];let φ:LL 3→ₗ[O] (Fw 3 ->O):=
  {toFun:=fun A k=>N O (EZ (sL k).1 1)
    (A.1 (EZ (sL k).2 1))
   map_add':=fun A B=>by ext k;simp [FX]
   map_smul':=fun c A=>by ext k;simp [Fy] }
 have ag:Fe φ:=by
  intro A B hAB;apply EW;have ux:∀ i j:Fw 3,N O (EZ i 1)
    ((A.1-B.1) (EZ j 1))=0:=by
   have cN:∀ x y:E 3,N O x ((A.1-B.1) y)= -N O ((A.1-B.1) x) y:=by
    intro x y;simp [F8,HM,A.2 x y,B.2 x y];ring
   have j4:∀ i:Fw 3,N O (EZ i 1)
     ((A.1-B.1) (EZ i 1))=0:=by
    intro i;have h:=cN (EZ i 1) (EZ i 1)
    conv_rhs at h=>rw [Fk]
    linarith
   have a3:∀ i j:Fw 3,i<j ->N O (EZ i 1)
     ((A.1-B.1) (EZ j 1))=0:=by
    intro i j a2;have hk:∃ k:Fw 3,sL k=(i,j):=by
     fin_cases i<;>fin_cases j<;>simp at a2
     ·exact ⟨0,rfl⟩
     ·exact ⟨1,rfl⟩
     ·exact ⟨2,rfl⟩
    obtain ⟨k,hk⟩:=hk;have h:=congrFun hAB k;simp only [φ,KV,AddHom.coe_mk,hk] at h;rw [Kp,F8,h,G5]
   intro i j;rcases FV i j with a2 | rfl | jb
   ·exact a3 i j a2
   ·exact j4 i
   ·have h1:=cN (EZ i 1) (EZ j 1)
    conv_rhs at h1=>rw [Fk]
    rw [a3 j i jb,neg_zero] at h1;exact h1
  apply sub_eq_zero.mp;apply Kr;intro x;ext i;have hx:x=∑j:Fw 3,x j•EZ j (1:O):=by
   ext m;change x m=∑j:Fw 3,x j*(EZ j (1:O) m);rw [Gf m (fun j _ hj=>by simp [hj]) (by simp)]
   simp
  have bZ:∀ v:E 3,v i=N O (EZ i 1) v:=fun v=>by
   rw [GI,Gf i]
   ·simp
   ·intro j _ hj;simp [hj]
   ·simp
  change ((A.1-B.1) x) i=(0:E 3) i;rw [K9,bZ,hx,HJ,Jz];refine G6 fun j _=> ?_
  rw [FC,Fy,ux i j,mul_zero]
 have qi:Ie φ:=by
  intro c;let L:E 3→ₗ[O] E 3:=
   {toFun:=fun x=> !₂[c 0*x 1+c 1*x 2,-c 0*x 0+c 2*x 2,-c 1*x 0-c 2*x 1]
    map_add':=fun x y=>by ext i;fin_cases i<;>simp<;>ring
    map_smul':=fun r x=>by ext i;fin_cases i<;>simp<;>ring}
  have hL:L∈LL 3:=by
   intro x y;rw [GI,GI,HY,HY];simp [L];ring
  refine ⟨⟨L,hL⟩, ?_⟩;ext k
  fin_cases k<;>
   ·simp only [φ,sL,GI,HY,L]
    simp
 have e:=LinearEquiv.ofBijective φ ⟨ag,qi⟩;rw [e.finrank_eq,Gb.finrank_fin_fun]
lemma rigidity_edge_bound_four {V:Type*} [E6 V] [Gq V]
  (p:V ->E 4) (G:Gl V) [DecidableRel G.Adj]
  (uZ:∀ u:V ->E 4,IsFlex p G u ->IsRigidMotion p u):
  4*(FJ V:Z)-10<=(G.edgeFinset.card:Z):=by
 let rR:(V ->E 4)→ₗ[O] (G.edgeFinset ->O):=
  {toFun:=fun u e=>
    Sym2.lift ⟨fun v w=>N O (p v-p w) (u v-u w),
     fun v w=>by
      dsimp only;rw [show p w-p v= -(p v-p w) by abel,
        show u w-u v= -(u v-u w) by abel,
        Kf,inner_neg_right,neg_neg]⟩ e.1
   map_add':=fun aO aP=>by
    funext ⟨e,he⟩
    refine HX e (fun v w _=> ?_) he
    change N O (p v-p w) ((aO v+aP v)-(aO w+aP w))=
     N O (p v-p w) (aO v-aO w)+N O (p v-p w) (aP v-aP w)
    rw [show (aO v+aP v)-(aO w+aP w)=(aO v-aO w)+(aP v-aP w) by abel,
     FX]
   map_smul':=fun c u=>by
    funext ⟨e,he⟩
    refine HX e (fun v w _=> ?_) he
    change N O (p v-p w) (c•u v-c•u w)=c*N O (p v-p w) (u v-u w);rw [←HU,Fy] }
 let T:(LL 4×E 4)→ₗ[O] (V ->E 4):=
  {toFun:=fun ⟨A,b⟩ v=>A.1 (p v)+b
   map_add':=fun ⟨A₁,dI⟩ ⟨ib,b₂⟩=>by
    funext v;ext i;simp [add_assoc,add_left_comm,H0]
   map_smul':=fun c ⟨A,b⟩=>by
    funext v;ext i;simp}
 have pa:Hy rR<=Gk T:=by
  intro u hu;have oZ:IsFlex p G u:=by
   intro v w nL;have aj:s(v,w)∈G.edgeFinset:=G.mem_edgeFinset.mpr nL;have h0:=congrFun hu ⟨s(v,w),aj⟩;simpa [rR] using h0
  obtain ⟨A,b,hA,pO⟩:=uZ u oZ;exact ⟨(⟨A,hA⟩,b),funext fun v=>(pO v).symm⟩
 have zd:Fl O (Hy rR)<=10:=by
  calc
   Fl O (Hy rR)
    ≤Fl O (Gk T):=G7 pa
   _<=Fl O (LL 4×E 4):=LinearMap.finrank_range_le T
   _=Fl O (LL 4)+Fl O (E 4):=Gb.finrank_prod
   _<=6+4:=Nat.add_le_add finrank_skewSubmodule_four_le (by rw [Fi])
   _=10:=rfl
 have t5:Fl O (V ->E 4)=4*FJ V:=by
  rw [Gb.finrank_pi_fintype,Gd,IG,Fr,
   Fi,Hs]
 have Ed:Fl O (Gk rR)<=G.edgeFinset.card:=by
  calc
   Fl O (Gk rR)
    ≤Fl O (G.edgeFinset ->O):=G4 _
   _=FJ G.edgeFinset:=Kx O
   _=G.edgeFinset.card:=II _
 have zo:=Iy rR;rw [t5] at zo;omega
lemma rigid_three_of_no_self_stress {V:Type*} [E6 V] [Gq V]
  (p:V ->E 3) (G:Gl V) [DecidableRel G.Adj]
  (dD:Fg O (R.range p)=⊤)
  (tR:G.edgeFinset.card=3*FJ V-6)
  (AD:2<=FJ V)
  (jo:∀ ω:Sym2 V ->O,IsSelfStress p G ω ->∀ e,ω e=0):
  ∀ u:V ->E 3,IsFlex p G u ->IsRigidMotion p u:=by
 let rR:(V ->E 3)→ₗ[O] (G.edgeFinset ->O):=
  {toFun:=fun u e=>
    Sym2.lift ⟨fun v w=>N O (p v-p w) (u v-u w),
     fun v w=>by
      dsimp only;rw [show p w-p v= -(p v-p w) by abel,
        show u w-u v= -(u v-u w) by abel,
        Kf,inner_neg_right,neg_neg]⟩ e.1
   map_add':=fun aO aP=>by
    funext ⟨e,he⟩;refine HX e (fun v w _=> ?_) he
    change N O (p v-p w) ((aO v+aP v)-(aO w+aP w))=
     N O (p v-p w) (aO v-aO w)+N O (p v-p w) (aP v-aP w)
    rw [show (aO v+aP v)-(aO w+aP w)=(aO v-aO w)+(aP v-aP w) by abel,
     FX]
   map_smul':=fun c u=>by
    funext ⟨e,he⟩;refine HX e (fun v w _=> ?_) he
    change N O (p v-p w) (c•u v-c•u w)=c*N O (p v-p w) (u v-u w);rw [←HU,Fy] }
 have qV:Gk rR=⊤:=by
  by_contra ar;obtain ⟨f,hf_ne,hf_ker⟩:∃ f:(G.edgeFinset ->O)→ₗ[O] O,f≠0∧Gk rR<=Hy f:=by
   let nT:=(E3.equiv G.edgeFinset O).symm.toLinearEquiv;let K:ET O (E3 O G.edgeFinset):=(Gk rR).map nT.toLinearMap;have mU:K≠⊤:=by
    intro dt;apply ar;rw [IE];intro y _;have hy:nT y∈K:=dt ▸ KJ;obtain ⟨y',nC,hy'eq⟩:=hy;rwa [←nT.injective hy'eq]
   have ce:Kᗮ≠⊥:=by
    intro k1;apply mU;have h1:=E8 ET.orthogonal k1;rw [KR,KQ] at h1;exact h1
   obtain ⟨v₀,hv₀K,hv₀ne⟩:=J9 ce;let f:(G.edgeFinset ->O)→ₗ[O] O:=
    (Gx O (E3 O G.edgeFinset) v₀).toLinearMap.comp nT.toLinearMap
   refine ⟨f, ?_, ?_⟩
   ·intro h0
    have:f (nT.symm v₀)=0:=by rw [h0];rfl
    have yf:N O v₀ v₀=0:=by simpa [f] using this
    exact hv₀ne (inner_self_eq_zero.mp yf)
   ·intro y hy
    rw [LinearMap.mem_ker];have w9:nT y∈K:=⟨y,hy,rfl⟩;have mz:=(IV K v₀).mp hv₀K (nT y) w9;rw [Fk] at mz;exact mz
  let ω:Sym2 V ->O:=fun e=>
   if h:e∈G.edgeFinset then f (Pi.single ⟨e,h⟩ (1:O)) else 0
  have lO:IsSelfStress p G ω:=by
   refine ⟨fun e he=>dif_neg he,fun v=> ?_⟩
   suffices gV:∀ z:E 3,N O (∑w∈E4.filter (G.Adj v),ω s(v,w)•(p w-p v)) z=0 from
    inner_self_eq_zero.mp (gV _)
   intro z;let u:V ->E 3:=fun w=>if w=v then z else 0
   have tt:f (rR u)=0:=hf_ker ⟨u,rfl⟩;have kP:rR u=∑e:G.edgeFinset,(rR u e)•Pi.single e (1:O):=by
    ext e;simp [IH,Pi.single_apply]
   have uc:f (rR u)=∑e:G.edgeFinset,rR u e*ω e.1:=by
    conv_lhs=>rw [kP,HJ]
    refine E0 rfl fun e _=> ?_
    dsimp only [ω];rw [FC,Fr,IM e.2]
   rw [uc] at tt;have jq:∑e:G.edgeFinset,rR u e*ω e.1=
     -N O (∑w∈E4.filter (G.Adj v),ω s(v,w)•(p w-p v)) z:=by
    have h1:∑e:G.edgeFinset,rR u e*ω e.1=
      ∑e∈G.edgeFinset.filter (v∈·),
       (if he:e∈G.edgeFinset then rR u ⟨e,he⟩*ω e else 0):=by
     have u6:∑e:G.edgeFinset,rR u e*ω e.1=
       ∑e∈G.edgeFinset,(if he:e∈G.edgeFinset then rR u ⟨e,he⟩*ω e else 0):=by
      rw [←M.sum_coe_sort G.edgeFinset
       (fun e=>if he:e∈G.edgeFinset then rR u ⟨e,he⟩*ω e else 0)]
      exact E0 rfl fun e _=>by rw [IM e.2]
     rw [u6];symm;refine HA (G2 _ _) fun e he ar=> ?_
     have my:v∉e:=fun hv=>ar (ES.mpr ⟨he,hv⟩)
     rw [IM he]
     suffices rR u ⟨e,he⟩=0 by rw [this,zero_mul]
     refine HX e (fun a b _ my=> ?_) he my
     have oA:a≠v:=fun h=>my (by simp [h])
     have q6:b≠v:=fun h=>my (by simp [h])
     change N O (p a-p b) (u a-u b)=0;simp [u,oA,q6]
    rw [h1];have e3:∑e∈G.edgeFinset.filter (v∈·),
      (if he:e∈G.edgeFinset then rR u ⟨e,he⟩*ω e else 0)=
      ∑w∈E4.filter (G.Adj v),
       N O (p v-p w) z*ω s(v,w):=by
     refine J1 (fun e he=>Ka (ES.mp he).2)
      (fun e he=> ?_) (fun cm fU bu en aq=> ?_) (fun w hw=> ?_) (fun e he=> ?_)
     ·have aj:=ES.mp he
      have aQ:G.Adj v (Ka aj.2):=by
       have bR:=Js aj.2;have:s(v,Ka aj.2)∈G.edgeFinset:=bR.symm ▸ aj.1;exact G.mem_edgeFinset.mp this
      exact ES.mpr ⟨EY _,aQ⟩
     ·have h1:=Js (ES.mp fU).2
      have h2:=Js (ES.mp en).2;rw [←h1,←h2,aq]
     ·have aQ:G.Adj v w:=(ES.mp hw).2
      refine ⟨s(v,w),ES.mpr ⟨G.mem_edgeFinset.mpr aQ,Sym2.mem_mk_left v w⟩, ?_⟩;have bR:=Js (Sym2.mem_mk_left v w);exact (Sym2.eq_iff.mp bR).elim (fun h=>h.2) (fun h=>by
       have ar:v≠w:=G.ne_of_adj aQ;exact (ar h.1).elim)
     ·have aj:=ES.mp he
      have bR:=Js aj.2
      set w:=Ka aj.2
      have ar:v≠w:=G.ne_of_adj (G.mem_edgeFinset.mp (bR.symm ▸ aj.1));rw [IM aj.1];have qW:rR u ⟨e,aj.1⟩=N O (p v-p w) z:=by
       have aq:(⟨e,aj.1⟩:G.edgeFinset)=⟨s(v,w),bR.symm ▸ aj.1⟩:=
        EW bR.symm
       rw [aq];change N O (p v-p w) (u v-u w)=N O (p v-p w) z;simp [u,If ar]
      rw [qW,←bR]
    rw [e3,sum_inner,←HV];refine E0 rfl fun w _=> ?_
    rw [FN];have:p v-p w= -(p w-p v):=by abel
    rw [this,Kf];ring
   rw [jq,K5] at tt;exact tt
  have qk:=jo ω lO;apply hf_ne;apply Kr;intro y;have hy:y=∑e:G.edgeFinset,y e•Pi.single e (1:O):=by
   ext e;simp [IH,Pi.single_apply]
  rw [hy,HJ];refine G6 fun e _=> ?_
  rw [FC];have DG:f (Pi.single e (1:O))=0:=by
   have h0:=qk e.1;dsimp only [ω] at h0;rw [IM e.2] at h0;exact h0
  rw [DG,IR]
 let T:(LL 3×E 3)→ₗ[O] (V ->E 3):=
  {toFun:=fun ⟨A,b⟩ v=>A.1 (p v)+b
   map_add':=fun ⟨A₁,dI⟩ ⟨ib,b₂⟩=>by
    funext v;ext i;simp [add_assoc,add_left_comm,H0]
   map_smul':=fun c ⟨A,b⟩=>by
    funext v;ext i;simp}
 have ez:Gk T<=Hy rR:=by
  rintro _ ⟨⟨A,b⟩,rfl⟩
  funext ⟨e,he⟩
  refine HX e (fun v w _=> ?_) he
  change N O (p v-p w) ((A.1 (p v)+b)-(A.1 (p w)+b))=0;have h1:(A.1 (p v)+b)-(A.1 (p w)+b)=A.1 (p v-p w):=by
   rw [GC];abel
  rw [h1];have h2:=A.2 (p v-p w) (p v-p w)
  conv_rhs at h2=>rw [Fk]
  linarith
 have tz:Fe T:=by
  rw [injective_iff_map_eq_zero];rintro ⟨A,b⟩ h0;have pQ:∀ v:V,A.1 (p v)+b=0:=fun v=>congrFun h0 v
  have lY:A.1=0:=by
   have xn:Fg O (R.range p)<=Hy A.1:=by
    rw [Hb,FZ];rintro _ ⟨_,⟨v,rfl⟩,_,⟨w,rfl⟩,rfl⟩;change A.1 (p v-p w)=0;rw [GC];have h1:=pQ v;have h2:=pQ w;exact sub_eq_zero.mpr (KY (h1.trans h2.symm))
   rw [dD,top_le_iff] at xn;ext x i;have:A.1 x=0:=LinearMap.mem_ker.mp (xn ▸ KJ);simp [this]
  have jW:Ih V:=E6.card_pos_iff.mp (by omega)
  obtain ⟨v₀⟩:=jW;have q4:b=0:=by
   have:=pQ v₀;rw [lY,LinearMap.zero_apply,Hx] at this;exact this
  exact J5 (EW lY) q4
 have A2:Fl O (Gk T)=6:=by
  rw [Hh tz,Gb.finrank_prod,
   finrank_skewSubmodule_three,Fi]
 have uh:Fl O (Hy rR)=6:=by
  have zo:=Iy rR;rw [qV,Im,Kx,II,tR] at zo;have t5:Fl O (V ->E 3)=3*FJ V:=by
   rw [Gb.finrank_pi_fintype,Gd,IG,Fr,
    Fi,Hs]
  rw [t5] at zo;omega
 have Db:Gk T=Hy rR:=
  HC ez (A2.trans uh.symm)
 intro u hu;have sG:u∈Hy rR:=by
  ext ⟨e,he⟩;refine HX e (fun v w aj=> ?_) he
  exact hu v w (G.mem_edgeFinset.mp aj)
 rw [←Db] at sG;obtain ⟨⟨A,b⟩,hTub⟩:=sG;exact ⟨A.1,b,A.2,fun v=>(congrFun hTub v).symm⟩
lemma skew_four_eq_zero_of_planes {A:E 4→ₗ[O] E 4}
  (cN:∀ x y:E 4,N O x (A y)= -N O (A x) y)
  {e:E 4} (he:e≠0) (yR:A e=0)
  {nN:R (E 4)} (v9:∀ n∈nN,N O n e=0)
  (gf:E2 O nN=(E2 O {e})ᗮ)
  (cZ:∀ n∈nN,∀ x y:E 4,N O n x=0 ->N O n y=0 ->N O x (A y)=0):
  A=0:=by
 have o1:Fl O (E2 O {e})ᗮ=3:=by
  have h:=GO (E2 O {e});rw [Fi,FP he] at h;omega
 let bo:JK (Fw 3) O (E2 O {e})ᗮ:=
  (Jv O (E2 O {e})ᗮ).reindex (finCongr o1)
 let ci:E 4:=(bo 0:E 4);let aO:E 4:=(bo 1:E 4);let aP:E 4:=(bo 2:E 4);let qt:O:=N O ci (A aO);let nR:O:=N O ci (A aP);let qu:O:=N O aO (A aP);let ω:E 4:=qu•ci-nR•aO+qt•aP;have dM:∀ i j:Fw 3,N O (bo i:E 4) (bo j:E 4)=if i=j then 1 else 0:=by
  intro i j;have h:=orthonormal_iff_ite.mp bo.orthonormal i j;exact h
 have Ct:∀ i:Fw 3,N O (bo i:E 4) e=0:=fun i=>by
  have:=(bo i).2;rw [ET.mem_orthogonal_singleton_iff_inner_left] at this;exact this
 have d5:∀ x:E 4,N O x (A x)=0:=fun x=>by
  have h:=cN x x;conv_rhs at h=>rw [Fk]
  linarith
 have lN:∀ n∈nN,N O ω n=0:=by
  intro n hn;have uA:n∈(E2 O {e})ᗮ:=gf ▸ Gm hn;let c0:=N O ci n;let c1:=N O aO n;let c2:=N O aP n;have sv:n=c0•ci+c1•aO+c2•aP:=by
   have kn:=bo.sum_repr ⟨n,uA⟩;have bU:=E8 Fc kn;rw [HY] at bU;simpa [c0,c1,c2,ci,aO,aP,JK.repr_apply_apply,H9,
    Ky,add_assoc] using bU.symm
  have d9:∀ (x0 x1 x2:O),c0*x0+c1*x1+c2*x2=0→
    N O n (x0•ci+x1•aO+x2•aP)=0:=by
   intro x0 x1 x2 h0;rw [sv];simp only [GN,FX,FN,Fy,
    ci,aO,aP,dM]
   simp;linarith
  have h1:N O (c1•ci+(-c0)•aO+(0:O)•aP) (A (c2•ci+(0:O)•aO+(-c0)•aP))=0:=
   cZ n hn _ _ (d9 c1 (-c0) 0 (by ring)) (d9 c2 0 (-c0) (by ring))
  have h2:N O (c1•ci+(-c0)•aO+(0:O)•aP) (A ((0:O)•ci+c2•aO+(-c1)•aP))=0:=
   cZ n hn _ _ (d9 c1 (-c0) 0 (by ring)) (d9 0 c2 (-c1) (by ring))
  have h3:N O (c2•ci+(0:O)•aO+(-c0)•aP) (A ((0:O)•ci+c2•aO+(-c1)•aP))=0:=
   cZ n hn _ _ (d9 c2 0 (-c0) (by ring)) (d9 0 c2 (-c1) (by ring))
  have zS:N O aO (A ci)= -qt:=by rw [cN];dsimp only [qt];rw [Fk]
  have zU:N O aP (A ci)= -nR:=by rw [cN];dsimp only [nR];rw [Fk]
  have yQ:N O aP (A aO)= -qu:=by rw [cN];dsimp only [qu];rw [Fk]
  have vL:N O ci (A aO)=qt:=rfl;have wd:N O ci (A aP)=nR:=rfl;have qw:N O aO (A aP)=qu:=rfl;have ia:c0*(c0*qu-c1*nR+c2*qt)=0:=by
   simp only [IS,GZ,Ge,FC,GN,FX,
    FN,Fy,d5,zS,wd,qw] at h1
   linarith
  have t6:c1*(c0*qu-c1*nR+c2*qt)=0:=by
   simp only [IS,GZ,Hx,Ge,FC,GN,FX,
    FN,Fy,d5,vL,wd,qw] at h2
   linarith
  have DD:c2*(c0*qu-c1*nR+c2*qt)=0:=by
   simp only [IS,GZ,Hx,Ge,FC,GN,FX,
    FN,Fy,d5,yQ,vL,wd] at h3
   linarith
  have bV:N O ω n=c0*qu-c1*nR+c2*qt:=by
   rw [sv];dsimp only [ω];simp only [GN,FX,HM,FN,
    Fy,ci,aO,aP,dM]
   simp;ring
  rw [bV];by_cases h0:c0*qu-c1*nR+c2*qt=0
  ·exact h0
  ·have tO:c0=0:=(mul_eq_zero.mp ia).resolve_right h0
   have jF:c1=0:=(mul_eq_zero.mp t6).resolve_right h0;have Du:c2=0:=(mul_eq_zero.mp DD).resolve_right h0;rw [tO,jF,Du];ring
 have rV:ω∈(E2 O {e})ᗮ:=by
  dsimp only [ω];exact KI _ (Ia _ (F1 _ _ (bo 0).2)
   (F1 _ _ (bo 1).2)) (F1 _ _ (bo 2).2)
 have fp:ω∈(E2 O nN)ᗮ:=by
  rw [IV];intro v hv;refine IW (fun n hn=> ?_) (by simp)
   (fun x y _ _ hx hy=>by rw [GN,hx,hy,GZ])
   (fun c x _ hx=>by rw [FN,hx,mul_zero]) hv
  rw [Fk];exact lN n hn
 rw [gf] at fp;have qk:ω=0:=by
  have:N O ω ω=0:=fp ω rV;exact inner_self_eq_zero.mp this
 have wO:qu=0:=by
  have:=E8 (N O ci) qk;dsimp only [ω] at this;simp only [FX,F8,Fy,Hw,
   ci,aO,aP,dM] at this
  simpa using this
 have wN:nR=0:=by
  have:=E8 (N O aO) qk;dsimp only [ω] at this;simp only [FX,F8,Fy,Hw,
   ci,aO,aP,dM] at this
  have pH: -nR=0:=by simpa using this
  linarith
 have wM:qt=0:=by
  have:=E8 (N O aP) qk;dsimp only [ω] at this;simp only [FX,F8,Fy,Hw,
   ci,aO,aP,dM] at this
  simpa using this
 have nY:∀ i:Fw 3,A (bo i:E 4)=0:=by
  intro i
  suffices h:∀ z:E 4,N O (A (bo i:E 4)) z=0 from inner_self_eq_zero.mp (h _)
  intro z;have ds:(GF (E2 O {e}) z:E 4)+
    (GF (E2 O {e})ᗮ z:E 4)=z:=
   Jr z
  have Ce:N O (A (bo i:E 4)) (GF (E2 O {e}) z)=0:=by
   obtain ⟨c,hc⟩:=G8.mp
    (HZ (E2 O {e}) z)
   rw [←hc,Fy,Fk,cN,yR,JU,neg_zero,mul_zero]
  have vD:N O (A (bo i:E 4)) (GF (E2 O {e})ᗮ z)=0:=by
   have kn:=bo.sum_repr ⟨GF (E2 O {e})ᗮ z,
    HZ (E2 O {e})ᗮ z⟩
   have bU:=E8 Fc kn;dsimp only at bU;rw [←bU,HY];simp only [H9,Ky,FX,Fy];have e3:∀ j:Fw 3,N O (A (bo i:E 4)) (bo j:E 4)=0:=by
    intro j;rw [Fk];have zT:N O aO (A ci)=0:=by
     rw [cN,K5,Fk];exact wM
    have zV:N O aP (A ci)=0:=by
     rw [cN,K5,Fk];exact wN
    have zW:N O aP (A aO)=0:=by
     rw [cN,K5,Fk];exact wO
    fin_cases i<;>fin_cases j<;>dsimp only
    ·exact d5 _
    ·exact zT
    ·exact zV
    ·exact wM
    ·exact d5 _
    ·exact zW
    ·exact wN
    ·exact wO
    ·exact d5 _
   simp [e3]
  rw [←ds,FX,Ce,vD,GZ]
 apply Kr;intro x;have ds:(GF (E2 O {e}) x:E 4)+
   (GF (E2 O {e})ᗮ x:E 4)=x:=
  Jr x
 rw [←ds,Ge];have h1:A (GF (E2 O {e}) x)=0:=by
  obtain ⟨c,hc⟩:=G8.mp
   (HZ (E2 O {e}) x)
  rw [←hc,FC,yR,IR]
 have h2:A (GF (E2 O {e})ᗮ x)=0:=by
  have kn:=bo.sum_repr ⟨GF (E2 O {e})ᗮ x,
   HZ (E2 O {e})ᗮ x⟩
  have bU:=E8 Fc kn;dsimp only at bU;rw [←bU,HY];simp only [H9,Ky,Ge,FC,nY,IR,GZ]
 rw [h1,h2,GZ];rfl
end
section
def det2 (u v:E 2):O:=u 0*v 1-u 1*v 0
lemma det2_self (u:E 2):det2 u u=0:=by unfold det2;ring
lemma det2_anticomm (u v:E 2):det2 u v= -det2 v u:=by unfold det2;ring
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming det2_anticomm→LM
lemma det2_add_left (aO aP v:E 2):det2 (aO+aP) v=det2 aO v+det2 aP v:=by
 unfold det2;change (aO 0+aP 0)*v 1-(aO 1+aP 1)*v 0=_;ring
lemma det2_add_right (u v₁ v₂:E 2):det2 u (v₁+v₂)=det2 u v₁+det2 u v₂:=by
 unfold det2;change u 0*(v₁ 1+v₂ 1)-u 1*(v₁ 0+v₂ 0)=_;ring
lemma det2_sub_right (u v₁ v₂:E 2):det2 u (v₁-v₂)=det2 u v₁-det2 u v₂:=by
 unfold det2;change u 0*(v₁ 1-v₂ 1)-u 1*(v₁ 0-v₂ 0)=_;ring
lemma det2_smul_left (c:O) (u v:E 2):det2 (c•u) v=c*det2 u v:=by
 unfold det2;change (c*u 0)*v 1-(c*u 1)*v 0=_;ring
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming det2_smul_left→LO
lemma det2_smul_right (c:O) (u v:E 2):det2 u (c•v)=c*det2 u v:=by
 unfold det2;change u 0*(c*v 1)-u 1*(c*v 0)=_;ring
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming det2_smul_right→LP
lemma det2_sum_right {ι:Type*} (s:M ι) (u:E 2) (f:ι ->E 2):
  det2 u (∑i∈s,f i)=∑i∈s,det2 u (f i):=by
 classical
 induction s using Km with
 | empty=>simp [det2]
 | insert a s ha ih=>rw [H8 ha,H8 ha,det2_add_right,ih]
lemma linear_indep_of_det2_ne_zero {u v:E 2} (h:det2 u v≠0) {a b:O}
  (aC:a•u+b•v=0):a=0∧b=0:=by
 have h1:det2 (a•u+b•v) v=0:=by rw [aC];simp [det2]
 rw [det2_add_left,LO,LO,det2_self,mul_zero,GZ] at h1;have ha:a=0:=(mul_eq_zero.mp h1).resolve_right h;have h2:det2 u (a•u+b•v)=0:=by rw [aC];simp [det2]
 rw [det2_add_right,LP,LP,det2_self,mul_zero,Hx] at h2;exact ⟨ha,(mul_eq_zero.mp h2).resolve_right h⟩
lemma eq_smul_of_det2_eq_zero {u v:E 2} (hu:u≠0) (h:det2 u v=0):
  ∃ c:O,v=c•u:=by
 unfold det2 at h;by_cases h0:u 0=0
 ·have h1:u 1≠0:=by
   intro h1;apply hu;ext i;fin_cases i<;>assumption
  refine ⟨v 1/u 1, ?_⟩;ext i;fin_cases i
  ·change v 0=(v 1/u 1)*u 0
   rw [h0,mul_zero];have:u 1*v 0=0:=by rw [h0,zero_mul,zero_sub] at h;linarith
   exact (mul_eq_zero.mp this).resolve_left h1
  ·change v 1=(v 1/u 1)*u 1;field_simp [h1]
 ·refine ⟨v 0/u 0, ?_⟩
  ext i;fin_cases i
  ·change v 0=(v 0/u 0)*u 0;field_simp [h0]
  ·change v 1=(v 0/u 0)*u 1
   have:u 0*v 1=v 0*u 1:=by linarith
   field_simp [h0];linarith
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming eq_smul_of_det2_eq_zero→LQ
lemma cramer_two {u v w:E 2} (h:det2 u v≠0):
  w=(det2 w v/det2 u v)•u+(det2 u w/det2 u v)•v:=by
 ext i
 fin_cases i
 ·apply mul_left_cancel₀ h
  change det2 u v*w 0=det2 u v*((det2 w v/det2 u v)*u 0+(det2 u w/det2 u v)*v 0);rw [mul_add,←Jj,←Jj,mul_div_cancel₀ _ h,mul_div_cancel₀ _ h];unfold det2;ring
 ·apply mul_left_cancel₀ h
  change det2 u v*w 1=det2 u v*((det2 w v/det2 u v)*u 1+(det2 u w/det2 u v)*v 1);rw [mul_add,←Jj,←Jj,mul_div_cancel₀ _ h,mul_div_cancel₀ _ h];unfold det2;ring
private def p31 {V:Type*} [Gq V] (a b:V) (c:O) (i j:V):O:=
 if (i=a∧j=b)∨(i=b∧j=a) then c else 0
private lemma p79 {V:Type*} [Gq V] (a b:V) (c:O) (i j:V):
  p31 a b c i j=p31 a b c j i:=by
 simp only [p31,Kb (b:=j=b),Kb (b:=j=a)];simp only [or_comm]
private def p26 {V:Type*} [Gq V] (p:V ->E 2)
  (a b:V) (c:O) (i:V):E 2:=
 (if i=a then c•(p b-p a) else 0)+(if i=b then c•(p a-p b) else 0)
private lemma p78 {V:Type*} [E6 V] [Gq V] (p:V ->E 2)
  (a b:V) (al:a≠b) (c:O) (i:V):
  (∑j,p31 a b c i j•(p j-p i))=p26 p a b c i:=by
 by_cases ha:i=a
 ·subst i
  simp [p31,p26,al,ite_smul]
 ·by_cases hb:i=b
  ·subst i
   simp [p31,p26,al.symm,ite_smul]
  ·simp [p31,p26,ha,hb]
private lemma p131 {V:Type*} [E6 V] [Gq V] (p:V ->E 2)
  (a b:V) (c:O):∑i,p26 p a b c i=0:=by
 simp [p26,FF,←Ik]
private lemma p132 {V:Type*} [E6 V] [Gq V] (p:V ->E 2)
  (a b:V) (c:O) (o:E 2):
  ∑i,det2 (p i-o) (p26 p a b c i)=0:=by
 simp only [p26,det2_add_right,FF];have qn (j:V) (x:E 2):
   (∑i,det2 (p i-o) (if i=j then x else 0))=det2 (p j-o) x:=by
  simp [apply_ite,show ∀ u,det2 u 0=0 by intro u;simp [det2]]
 rw [qn,qn,LP,LP];simp only [det2,HK];ring
private lemma p170 {m:Y} (o:Fw m) (ho:o.val=0)
  (p:Fw m ->E 2) (a8:Fe p)
  (AP:∀ i j:Fw m,1<=j.val ->j.val+1=i.val→
   det2 (p o-p i) (p j-p i)≠0)
  (dG:Fw m ->E 2) (bl:∑i,dG i=0)
  (jr:∑i,det2 (p i-p o) (dG i)=0):
  ∃ ω:Fw m ->Fw m ->O,(∀ i j,ω i j=ω j i)∧
   (∀ i j,ω i j≠0 ->i≠j∧
    (i=o∨j=o∨i.val+1=j.val∨j.val+1=i.val))∧
   ∀ i,(∑j,ω i j•(p j-p i))=dG i:=by
 let d4 (i j:Fw m):=
  i≠j∧(i=o∨j=o∨i.val+1=j.val∨j.val+1=i.val)
 have aW {i j} (h:d4 i j):d4 j i:=by
  refine ⟨h.1.symm, ?_⟩;rcases h.2 with h | h | h | h
  ·exact FE (FI h)
  ·exact FI h
  ·exact FE (FE (FE h))
  ·exact FE (FE (FI h))
 suffices qv:∀ n (f:Fw m ->E 2),
   (∀ i,n<=i.val ->f i=0) ->(∑i,f i=0)→
   (∑i,det2 (p i-p o) (f i)=0)→
   ∃ ω:Fw m ->Fw m ->O,(∀ i j,ω i j=ω j i)∧
    (∀ i j,ω i j≠0 ->d4 i j)∧
    ∀ i,(∑j,ω i j•(p j-p i))=f i from
  qv m dG (fun i hi=>(Ib i.isLt hi).elim) bl jr
 intro n
 induction n with
 | zero=>
  intro f hf _ _;exact ⟨fun _ _=>0,fun _ _=>rfl,fun _ _ h=>(h rfl).elim,
   fun i=>by simp [hf i]⟩
 | succ n ih=>
  intro f hf hfF hfT;by_cases hn:n< m
  ·let i:Fw m:=⟨n,hn⟩
   have hi:i.val=n:=rfl;by_cases hz:n=0
   ·have DH:f i=0:=by
     rwa [Gf i] at hfF
     ·intro j _ jb
      apply hf;have hv:j.val≠i.val:=fun e=>jb (HI e)
      omega
     ·simp
    apply ih f _ hfF hfT;intro j hj;by_cases jb:j=i
    ·simpa [jb] using DH
    ·apply hf
     have hv:j.val≠i.val:=fun e=>jb (HI e)
     omega
   ·have y9:i≠o:=fun h=>hz (by simpa only [hi] using (E8 I4 h).trans ho)
    have r8:d4 i o:=⟨y9,FE (FI rfl)⟩;let j:Fw m:=⟨n-1,by omega⟩
    have hj:j.val=n-1:=rfl;have a2:i≠j:=fun h=>by have:=E8 I4 h;omega
    have Dm:d4 i j:=⟨a2,FE (FE (FE (by omega)))⟩
    have tU:∃ a b:O,f i=a•(p o-p i)+b•(p j-p i):=by
     by_cases h1:n=1
     ·have ht:det2 (p i-p o) (f i)=0:=by
       rwa [Gf i] at hfT
       ·intro k _ sp
        by_cases ze:k=o
        ·simp [ze,det2]
        ·have Bf:k.val≠i.val:=fun e=>sp (HI e)
         have DR:k.val≠o.val:=fun e=>ze (HI e)
         rw [hf k (by omega)]
         simp [det2]
       ·simp
      obtain ⟨c,hc⟩:=LQ (sub_ne_zero.mpr (a8.ne y9)) ht;exact ⟨-c,0,by rw [hc,neg_smul,←smul_neg,neg_sub,IS,GZ]⟩
     ·have hd:=AP i j (by omega) (by omega)
      exact ⟨_,_,cramer_two hd⟩
    obtain ⟨a,b,al⟩:=tU;let g (k:Fw m):=p26 p i o a k+p26 p i j b k;have DK:g i=f i:=by simp [g,p26,y9,a2,al]
    have DJ (k:Fw m) (hk:n+1<=k.val):g k=0:=by
     have sp:k≠i:=fun e=>by have:=E8 I4 e;omega
     have ze:k≠o:=fun e=>by have:=E8 I4 e;omega
     have qA:k≠j:=fun e=>by have:=E8 I4 e;omega
     simp [g,p26,sp,ze,qA]
    obtain ⟨ω,hωs,hωa,hωl⟩:=ih (fun k=>f k-g k)
     (fun k hk=>by
      by_cases sp:k=i
      ·simp [sp,DK]
      ·have Bf:k.val≠i.val:=fun e=>sp (HI e)
       rw [hf k (by omega),DJ k (by omega),KO])
     (by simp [g,Gj,FF,hfF,p131])
     (by simp [g,det2_sub_right,det2_add_right,Gj,
      FF,hfT,p132])
    refine ⟨fun k l=>ω k l+(p31 i o a k l+p31 i j b k l),
     fun k l=>by simp only [hωs k l,p79 i o a k l,p79 i j b k l],
     ?_, ?_⟩
    ·intro k l Bd
     by_contra uK;have cS (s:Fw m) (hs:d4 i s):¬((k=i∧l=s)∨(k=s∧l=i)):=by
      rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      ·exact uK hs
      ·exact uK (aW hs)
     exact Bd (by simp [not_not.mp (mt (hωa k l) uK),p31,
      cS o r8,cS j Dm])
    ·intro k
     simp only [Jp,FF,hωl,p78 p i o y9,
      p78 p i j a2]
     exact sub_add_cancel (f k) (g k)
  ·exact ih f (fun k hk=>(by have:=k.isLt;omega:False).elim) hfF hfT
private lemma p169 {m:Y} (o:Fw m) (ho:o.val=0)
  (p:Fw m ->E 2) (a8:Fe p)
  (ao:∀ a b c:Fw m,a<b ->b<c→
   0<det2 (p b-p a) (p c-p a))
  (dG:Fw m ->E 2) (bl:∑i,dG i=0)
  (jr:∑i,det2 (p i-p o) (dG i)=0):
  ∃ ω:Fw m ->Fw m ->O,(∀ i j,ω i j=ω j i)∧
   (∀ i j,ω i j≠0 ->i≠j∧
    (i=o∨j=o∨i.val+1=j.val∨j.val+1=i.val))∧
   ∀ i,(∑j,ω i j•(p j-p i))=dG i:=by
 refine p170 o ho p a8 (fun i j hj jb=> ?_) dG bl jr
 have aZ:=ao o j i (show o.val<j.val by omega) (show j.val< i.val by omega)
 have eG:det2 (p o-p i) (p j-p i)=det2 (p j-p o) (p i-p o):=by
  simp only [det2,HK];ring
 exact eG.symm ▸ aZ.ne'
private lemma p180 {m:Y} (o:Fw m) (ho:o.val=0)
  (p:Fw m ->E 2) (a8:Fe p)
  (ao:∀ a b c:Fw m,a<b ->b<c→
   0<det2 (p b-p a) (p c-p a))
  (ρ:Fw m ->Fw m ->O) (v8:∀ i j,ρ i j=ρ j i):
  ∃ ω:Fw m ->Fw m ->O,(∀ i j,ω i j=ω j i)∧
   (∀ i j,ω i j≠0 ->i≠j∧
    (i=o∨j=o∨i.val+1=j.val∨j.val+1=i.val))∧
   ∀ i,(∑j,ω i j•(p j-p i))=∑j,ρ i j•(p j-p i):=by
 let dG (i:Fw m):=∑j,ρ i j•(p j-p i);refine p169 o ho p a8 ao dG ?_ ?_
 ·have h:(∑i,dG i)= -(∑i,dG i):=by
   dsimp only [dG]
   conv_lhs=>rw [GB]
   simp only [←HV,←smul_neg,neg_sub];exact E0 rfl fun i _=>E0 rfl fun j _=>by
    rw [v8 j i]
  ext k;have hk:=E8 (fun x:E 2=>x k) h
  change (∑i,dG i) k= -(∑i,dG i) k at hk;change (∑i,dG i) k=0;linarith
 ·let turn (i j:Fw m):=det2 (p i-p o) (p j-p i)
  have nw (i j:Fw m):turn i j= -turn j i:=by
   simp only [turn,det2,HK];ring
  have ht:(∑i,∑j,ρ i j*turn i j)= -(∑i,∑j,ρ i j*turn i j):=by
   conv_lhs=>rw [GB]
   simp only [←HV,←mul_neg];exact E0 rfl fun i _=>E0 rfl fun j _=>by
    rw [v8 j i,nw j i]
  simp only [dG,det2_sum_right,LP];change (∑i,∑j,ρ i j*turn i j)=0;linarith
noncomputable def angleKey (x:E 2):O:=
 if 0<x 1∨(x 1=0∧0<=x 0) then 1-x 0/‖x‖ else 3+x 0/‖x‖
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming angleKey→LR
lemma angleKey_eq_iff_pos_smul {x y:E 2} (hx:x≠0) (hy:y≠0):
  LR x=LR y↔∃ c:O,0<c∧y=c•x:=by
 have ii:0<‖x‖:=norm_pos_iff.mpr hx;have jI:0<‖y‖:=norm_pos_iff.mpr hy;have zv:(x 0/‖x‖)^2+(x 1/‖x‖)^2=1:=by
  have rE:‖x‖^2=x 0^2+x 1^2:=by
   rw [Gn,HW];simp
  have ar:‖x‖≠0:=FR ii;field_simp [ar];linarith
 have zw:(y 0/‖y‖)^2+(y 1/‖y‖)^2=1:=by
  have rE:‖y‖^2=y 0^2+y 1^2:=by
   rw [Gn,HW];simp
  have ar:‖y‖≠0:=FR jI;field_simp [ar];linarith
 have tN: -1<=x 0/‖x‖∧x 0/‖x‖<=1:=by
  constructor<;>nlinarith [Il (x 1/‖x‖)]
 have sd: -1<=y 0/‖y‖∧y 0/‖y‖<=1:=by
  constructor<;>nlinarith [Il (y 1/‖y‖)]
 constructor
 ·intro aq
  dsimp only [LR] at aq
  split_ifs at aq with h1 h2 h2
  ·
   have tX:x 0/‖x‖=y 0/‖y‖:=by linarith
   have zq:(x 1/‖x‖)^2=(y 1/‖y‖)^2:=by nlinarith
   have BZ:0<=x 1/‖x‖:=Jh (by rcases h1 with h | ⟨h,_⟩<;>linarith) ii.le
   have B3:0<=y 1/‖y‖:=Jh (by rcases h2 with h | ⟨h,_⟩<;>linarith) jI.le
   have u2:x 1/‖x‖=y 1/‖y‖:=by nlinarith
   refine ⟨‖y‖/‖x‖,IN jI ii, ?_⟩;ext i;fin_cases i
   ·change y 0=(‖y‖/‖x‖)*x 0
    have:=E8 (‖y‖*·) tX;field_simp [FR ii,FR jI] at this ⊢;linarith
   ·change y 1=(‖y‖/‖x‖)*x 1
    have:=E8 (‖y‖*·) u2;field_simp [FR ii,FR jI] at this ⊢;linarith
  ·
   have nM:x 0/‖x‖= -1:=by linarith
   have kx:x 1=0:=by
    have:(x 1/‖x‖)^2=0:=by nlinarith
    have:x 1/‖x‖=0:=sq_eq_zero_iff.mp this;exact (div_eq_zero_iff.mp this).resolve_right (FR ii)
   have zD:x 0<0:=by
    have:=(div_eq_iff (FR ii)).mp nM;linarith
   rcases h1 with h | ⟨_,h⟩<;>linarith
  ·
   have kE:y 0/‖y‖= -1:=by linarith
   have EO:y 1=0:=by
    have:(y 1/‖y‖)^2=0:=by nlinarith
    have:y 1/‖y‖=0:=sq_eq_zero_iff.mp this;exact (div_eq_zero_iff.mp this).resolve_right (FR jI)
   have zF:y 0<0:=by
    have:=(div_eq_iff (FR jI)).mp kE;linarith
   rcases h2 with h | ⟨_,h⟩<;>linarith
  ·
   have tX:x 0/‖x‖=y 0/‖y‖:=by linarith
   have B0:x 1/‖x‖<=0:=by
    push Not at h1
    exact KZ h1.1 ii.le
   have B4:y 1/‖y‖<=0:=by
    push Not at h2
    exact KZ h2.1 jI.le
   have u2:x 1/‖x‖=y 1/‖y‖:=by nlinarith
   refine ⟨‖y‖/‖x‖,IN jI ii, ?_⟩;ext i;fin_cases i
   ·change y 0=(‖y‖/‖x‖)*x 0
    have:=E8 (‖y‖*·) tX;field_simp [FR ii,FR jI] at this ⊢;linarith
   ·change y 1=(‖y‖/‖x‖)*x 1
    have:=E8 (‖y‖*·) u2;field_simp [FR ii,FR jI] at this ⊢;linarith
 ·rintro ⟨c,hc,rfl⟩
  have xL:‖c•x‖=c*‖x‖:=by rw [He,FT hc.le]
  have h0:(c•x) 0/‖c•x‖=x 0/‖x‖:=by
   rw [xL];change (c*x 0)/(c*‖x‖)=x 0/‖x‖;rw [mul_div_mul_left _ _ (FR hc)]
  have w0:(0<(c•x) 1∨((c•x) 1=0∧0<=(c•x) 0))↔
    (0<x 1∨(x 1=0∧0<=x 0)):=by
   change (0<c*x 1∨(c*x 1=0∧0<=c*x 0))↔_;constructor
   ·rintro (h | ⟨h1,h2⟩)
    ·left;exact pos_of_mul_pos_right h hc.le
    ·right;exact ⟨(mul_eq_zero.mp h1).resolve_left (FR hc),
      nonneg_of_mul_nonneg_right h2 hc⟩
   ·rintro (h | ⟨h1,h2⟩)
    ·left;exact Jx hc h
    ·right;exact ⟨by rw [h1,mul_zero],H3 hc.le h2⟩
  dsimp only [LR];rw [h0];simp only [w0]
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming angleKey_eq_iff_pos_smul→LU
private lemma p56 (p q:E 2) (hp:p 0^2+p 1^2=1)
  (hq:q 0^2+q 1^2=1)
  (ps:0<p 1∨(p 1=0∧0<=p 0)) (nJ:0<q 1∨(q 1=0∧0<=q 0)):
  0<det2 p q↔q 0<p 0:=by
 have EJ:0<=p 1:=by rcases ps with h | ⟨h,_⟩<;>linarith
 have EM:0<=q 1:=by rcases nJ with h | ⟨h,_⟩<;>linarith
 unfold det2;constructor
 ·intro aZ
  by_contra lg;have x4:p 0<=q 0:=not_lt.mp lg;by_cases uQ:0<=p 0
  ·have Bz:q 1<=p 1:=by nlinarith
   nlinarith
  ·by_cases xZ:0<=q 0
   ·nlinarith
   ·have Bx:p 1<=q 1:=by nlinarith
    nlinarith
 ·intro x4
  by_cases xZ:0<=q 0
  ·have By:p 1<q 1:=by nlinarith
   nlinarith
  ·by_cases uQ:0<=p 0
   ·have zm:0<q 1:=by rcases nJ with h | ⟨_,h0⟩<;>linarith
    by_cases pr:p 0=0
    ·have zl:0<p 1:=by rcases ps with h | ⟨h1,_⟩;exact h;nlinarith
     nlinarith
    ·have zk:0<p 0:=FH uQ (If pr)
     nlinarith
   ·have BA:q 1<p 1:=by nlinarith
    nlinarith
private lemma p64 {p:E 2} (hp:p 0^2+p 1^2=1) (vW:‖p‖=1):
  0<=LR p∧LR p<4:=by
 dsimp only [LR];rw [vW,div_one]
 split_ifs with h
 ·constructor<;>nlinarith
 ·push Not at h
  have uQ:p 0<1:=by
   by_contra lg;have h1:p 0=1:=by nlinarith
   have h0:p 1=0:=by nlinarith
   linarith [h.2 h0]
  constructor<;>nlinarith
private lemma p119 (p q:E 2) (hp:p 0^2+p 1^2=1)
  (hq:q 0^2+q 1^2=1) (vW:‖p‖=1) (D1:‖q‖=1):
  0<det2 p q↔
   (LR p<LR q∧LR q-LR p<2)∨
   (LR q<LR p∧LR p-LR q>2):=by
 have gn:∀ r:E 2,r 0^2+r 1^2=1 ->(-r) 0^2+(-r) 1^2=1:=fun r hr=>by
  change (-r 0)^2+(-r 1)^2=1;linarith
 have jj:∀ r:E 2,¬(0<r 1∨(r 1=0∧0<=r 0))→
   0<(-r) 1∨((-r) 1=0∧0<=(-r) 0):=fun r hr=>by
  push Not at hr
  change 0< -r 1∨(-r 1=0∧0<= -r 0);rcases lt_or_eq_of_le hr.1 with a3 | aq
  ·left;linarith
  ·right;exact ⟨by linarith,by linarith [hr.2 aq]⟩
 dsimp only [LR];rw [vW,D1,div_one,div_one]
 split_ifs with ps nJ nJ
 ·have uQ: -1<p 0∧p 0<=1:=⟨by rcases ps with h | ⟨_,h0⟩<;>nlinarith,by nlinarith⟩
  have xZ: -1<q 0∧q 0<=1:=⟨by rcases nJ with h | ⟨_,h0⟩<;>nlinarith,by nlinarith⟩
  rw [p56 p q hp hq ps nJ];constructor
  ·intro h;left;exact ⟨by linarith,by linarith⟩
  ·rintro (⟨h1,_⟩ | ⟨_,h2⟩)<;>linarith
 ·have uQ: -1<p 0:=by rcases ps with h | ⟨_,h0⟩<;>nlinarith
  have xZ: -1<=q 0:=by nlinarith
  have e6:det2 p q=det2 (-q) p:=by
   unfold det2;change p 0*q 1-p 1*q 0=(-q 0)*p 1-(-q 1)*p 0;ring
  rw [e6,p56 (-q) p (gn q hq) hp (jj q nJ) ps];change p 0< -q 0↔_;constructor
  ·intro h;left;exact ⟨by linarith,by linarith⟩
  ·rintro (⟨_,h2⟩ | ⟨h1,_⟩)<;>linarith
 ·have xZ: -1<q 0:=by rcases nJ with h | ⟨_,h0⟩<;>nlinarith
  have uQ: -1<=p 0:=by nlinarith
  have e6:det2 p q=det2 q (-p):=by
   unfold det2;change p 0*q 1-p 1*q 0=q 0*(-p 1)-q 1*(-p 0);ring
  rw [e6,p56 q (-p) hq (gn p hp) nJ (jj p ps)];change -p 0<q 0↔_;constructor
  ·intro h;right;exact ⟨by linarith,by linarith⟩
  ·rintro (⟨h1,_⟩ | ⟨_,h2⟩)<;>linarith
 ·have uQ: -1<=p 0∧p 0<1:=by
   push Not at ps
   refine ⟨by nlinarith, ?_⟩
   by_contra lg;have h1:p 0=1:=by nlinarith
   have h0:p 1=0:=by nlinarith
   linarith [ps.2 h0]
  have xZ: -1<=q 0∧q 0<1:=by
   push Not at nJ
   refine ⟨by nlinarith, ?_⟩
   by_contra lg;have h1:q 0=1:=by nlinarith
   have h0:q 1=0:=by nlinarith
   linarith [nJ.2 h0]
  have e6:det2 p q=det2 (-p) (-q):=by
   unfold det2;change p 0*q 1-p 1*q 0=(-p 0)*(-q 1)-(-p 1)*(-q 0);ring
  rw [e6,p56 (-p) (-q) (gn p hp) (gn q hq) (jj p ps) (jj q nJ)];change -q 0< -p 0↔_;constructor
  ·intro h;left;exact ⟨by linarith,by linarith⟩
  ·rintro (⟨h1,_⟩ | ⟨_,h2⟩)<;>linarith
lemma mem_posCone_iff_angleKey_between {a b z:E 2} (ha:a≠0) (hb:b≠0) (hz:z≠0)
  (eG:0<det2 a b):
  (0<det2 a z∧0<det2 z b)↔
   if LR a<LR b then LR a<LR z∧LR z<LR b
   else LR a<LR z∨LR z<LR b:=by
 have pl:0<‖a‖:=norm_pos_iff.mpr ha;have sx:0<‖b‖:=norm_pos_iff.mpr hb;have uO:0<‖z‖:=norm_pos_iff.mpr hz;let u:E 2:=‖a‖⁻¹•a;let v:E 2:=‖b‖⁻¹•b;let w:E 2:=‖z‖⁻¹•z;have zu:u 0^2+u 1^2=1:=by
  have rE:‖a‖^2=a 0^2+a 1^2:=by rw [Gn,HW];simp
  change (‖a‖⁻¹*a 0)^2+(‖a‖⁻¹*a 1)^2=1;have ar:‖a‖≠0:=FR pl;field_simp [ar];linarith
 have vi:v 0^2+v 1^2=1:=by
  have rE:‖b‖^2=b 0^2+b 1^2:=by rw [Gn,HW];simp
  change (‖b‖⁻¹*b 0)^2+(‖b‖⁻¹*b 1)^2=1;have ar:‖b‖≠0:=FR sx;field_simp [ar];linarith
 have b7:w 0^2+w 1^2=1:=by
  have rE:‖z‖^2=z 0^2+z 1^2:=by rw [Gn,HW];simp
  change (‖z‖⁻¹*z 0)^2+(‖z‖⁻¹*z 1)^2=1;have ar:‖z‖≠0:=FR uO;field_simp [ar];linarith
 have us:LR u=LR a:=
  (LU (by intro h;have:u 0^2+u 1^2=0:=(by simp [h]);linarith) ha).mpr
   ⟨‖a‖,pl,by dsimp only [u];rw [smul_inv_smul₀ (FR pl)]⟩
 have so:LR v=LR b:=
  (LU (by intro h;have:v 0^2+v 1^2=0:=(by simp [h]);linarith) hb).mpr
   ⟨‖b‖,sx,by dsimp only [v];rw [smul_inv_smul₀ (FR sx)]⟩
 have CA:LR w=LR z:=
  (LU (by intro h;have:w 0^2+w 1^2=0:=(by simp [h]);linarith) hz).mpr
   ⟨‖z‖,uO,by dsimp only [w];rw [smul_inv_smul₀ (FR uO)]⟩
 have xN:‖u‖=1:=by
  have:‖u‖^2=1:=by rw [Gn,HW];simpa using zu
  nlinarith [G0 u]
 have xO:‖v‖=1:=by
  have:‖v‖^2=1:=by rw [Gn,HW];simpa using vi
  nlinarith [G0 v]
 have Bv:‖w‖=1:=by
  have:‖w‖^2=1:=by rw [Gn,HW];simpa using b7
  nlinarith [G0 w]
 have fG:=p119;have AM:0<det2 u v:=by
  dsimp only [u,v];rw [LO,LP];positivity
 have oQ:0<det2 a z↔0<det2 u w:=by
  dsimp only [u,w];rw [LO,LP];exact ⟨fun h=>by positivity,fun h=>by
   have:0<‖a‖*(‖z‖*(‖a‖⁻¹*(‖z‖⁻¹*det2 a z))):=by positivity
   have pH:‖a‖*(‖z‖*(‖a‖⁻¹*(‖z‖⁻¹*det2 a z)))=det2 a z:=by
    field_simp [FR pl,FR uO]
   linarith⟩
 have oR:0<det2 z b↔0<det2 w v:=by
  dsimp only [w,v];rw [LO,LP];exact ⟨fun h=>by positivity,fun h=>by
   have:0<‖z‖*(‖b‖*(‖z‖⁻¹*(‖b‖⁻¹*det2 z b))):=by positivity
   have pH:‖z‖*(‖b‖*(‖z‖⁻¹*(‖b‖⁻¹*det2 z b)))=det2 z b:=by
    field_simp [FR uO,FR sx]
   linarith⟩
 have zb:0<=LR a∧LR a<4:=us ▸ p64 zu xN;have zc:0<=LR b∧LR b<4:=so ▸ p64 vi xO;have zf:0<=LR z∧LR z<4:=CA ▸ p64 b7 Bv;have dV:=(fG u v zu vi xN xO).mp AM;rw [us,so] at dV;rw [oQ,oR,fG u w zu b7 xN Bv,fG w v b7 vi Bv xO,us,so,CA]
 split_ifs with al
 ·rcases dV with ⟨_,bA⟩ | ⟨gM,_⟩
  ·constructor
   ·rintro ⟨h1,h2⟩
    rcases h1 with ⟨h1a,h1b⟩ | ⟨h1a,h1b⟩<;>rcases h2 with ⟨h2a,h2b⟩ | ⟨h2a,h2b⟩<;>
     constructor<;>linarith
   ·rintro ⟨haz,iI⟩
    exact ⟨FI ⟨haz,by linarith⟩,FI ⟨iI,by linarith⟩⟩
  ·linarith
 ·rcases dV with ⟨gM,_⟩ | ⟨gL,bA⟩
  ·exact (al gM).elim
  ·constructor
   ·rintro ⟨h1,h2⟩
    rcases h1 with ⟨h1a,h1b⟩ | ⟨h1a,h1b⟩<;>rcases h2 with ⟨h2a,h2b⟩ | ⟨h2a,h2b⟩
    ·exact FI h1a
    ·exact FI h1a
    ·exact FE h2a
    ·linarith
   ·rintro (haz | iI)
    ·exact ⟨FI ⟨haz,by linarith⟩,FE ⟨by linarith,by linarith⟩⟩
    ·exact ⟨FE ⟨by linarith,by linarith⟩,FI ⟨iI,by linarith⟩⟩
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming mem_posCone_iff_angleKey_between→LV
private lemma p93 {a b z:E 2}
  (ha:a≠0) (hb:b≠0) (hz:z≠0) (al:0<det2 a b)
  (tG:if LR a<LR b then LR a<LR z∧LR z<LR b
   else LR a<LR z∨LR z<LR b):
  ∃ s t:O,0<s∧0<t∧z=s•a+t•b:=by
 obtain ⟨haz,iI⟩:=(LV ha hb hz al).mpr tG;exact ⟨_,_,IN iI al,IN haz al,cramer_two al.ne'⟩
def finNext {n:Y} (i:Fw n):Fw n:=
 ⟨(i.1+1)%n,JC _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.2)⟩
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming finNext→LW
def finPrev {n:Y} (i:Fw n):Fw n:=
 ⟨if i.1=0 then n-1 else i.1-1,by split_ifs<;>omega⟩
lemma finPrev_finNext {n:Y} (i:Fw n):finPrev (LW i)=i:=by
 apply HI;change (if (i.1+1)%n=0 then n-1 else (i.1+1)%n-1)=i.1
 by_cases h:i.1+1=n
 ·simp [h];omega
 ·have a3:i.1+1<n:=by omega
  rw [GA a3,Gz (by omega)];omega
lemma polygon_cyclic_order (V:M (E 2))
  (h0:(0:E 2)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 2))):
  ∃ (cyc:Fw V.card≃V),
   3<=V.card∧
   (∀ i:Fw V.card,0<det2 (cyc i).1 (cyc (LW i)).1)∧
   (∀ i j k:Fw V.card,i<j ->j<k→
    0<det2 ((cyc j).1-(cyc i).1) ((cyc k).1-(cyc i).1))∧
   (∀ i:Fw V.card,E5 O (U O (W V))
    (U O ({(cyc i).1,(cyc (LW i)).1}:R (E 2))))∧
   (∀ F:R (E 2),F.Nonempty ->E5 O (U O (W V)) F ->X F=1→
    ∃ i:Fw V.card,F=U O ({(cyc i).1,(cyc (LW i)).1}:R (E 2))):=by
 classical
 let P:=U O (W V);have dB:X P=2:=by
  apply le_antisymm
  ·calc X P<=Fl O (E 2):=G4 _
    _=2:=Fi
  ·obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
   have dt:Fg O P=⊤:=by
    rw [IE];intro u _;by_cases hu:u=0
    ·rw [hu];exact GX _
    ·have v3:0<‖u‖:=norm_pos_iff.mpr hu
     let w:E 2:=(r/(2*‖u‖))•u;have hw:w∈P:=hball (by
      rw [F9,FW,He,FT (by positivity)]
      have:r/(2*‖u‖)*‖u‖=r/2:=by field_simp
      linarith)
     have aj:w∈Fg O P:=by
      simpa [Gr] using FG O hw (FD h0)
     have:u=(2*‖u‖/r)•w:=by dsimp only [w];rw [Gy];field_simp;simp
     rw [this];exact F1 _ _ aj
   unfold X;rw [dt,Im,Fi]
 have oD:3<=V.card:=by
  by_contra a3;push Not at a3;have jW:V.Nonempty:=by
   by_contra au;rw [Fm] at au;have:=FD h0;simp [au] at this
  obtain ⟨v₀,hv₀⟩:=jW;have g7:Fg O P<=E2 O ((V.erase v₀).image (fun v=>v-v₀):R (E 2)):=by
   rw [show Fg O P=Fg O (V:R (E 2)) from by
    dsimp only [P];rw [←FB,Gt,FB]]
   rw [Hb,FZ];rintro _ ⟨x,hx,y,hy,rfl⟩;have aj:∀ z∈V,z-v₀∈E2 O ((V.erase v₀).image (fun v=>v-v₀):R (E 2)):=by
    intro z hz;by_cases yC:z=v₀
    ·subst yC;rw [G5];exact GX _
    ·exact Gm (Fj.mpr (Gi.mpr ⟨z,EX.mpr ⟨yC,hz⟩,rfl⟩))
   have aq:x -ᵥ y=(x-v₀)-(y-v₀):=by rw [Gr];abel
   dsimp only;rw [aq];exact Ia _ (aj x hx) (aj y hy)
  have mj:X P<=(V.erase v₀).card:=by
   calc
    X P=Fl O (Fg O P):=rfl
    _<=Fl O (E2 O ((V.erase v₀).image (fun v=>v-v₀):R (E 2))):=
      G7 g7
    _<=((V.erase v₀).image (fun v=>v-v₀)).card:=by
      have h:=finrank_span_le_card (R:=O) (((V.erase v₀).image (fun v=>v-v₀):M (E 2)):R (E 2))
      have aX:(((V.erase v₀).image (fun v=>v-v₀):M (E 2)):R (E 2)).toFinset=
        (V.erase v₀).image (fun v=>v-v₀):=by ext x;simp [Kb]
      rwa [aX] at h
    _<=(V.erase v₀).card:=M.card_image_le
  have AV:(V.erase v₀).card=V.card-1:=M.card_erase_of_mem hv₀;omega
 have a4:∀ v∈V,v≠0:=by
  intro v hv lX;subst lX;have yv:(0:E 2)∈EU O P:=af.symm ▸ hv;obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0);let e0:E 2:=EZ 0 (r/2);have hp:e0∈P:=hball (by
   rw [F9,FW,IK,FT (by positivity)];linarith)
  have hm: -e0∈P:=hball (by
   rw [F9,FW,norm_neg,IK,FT (by positivity)];linarith)
  have gZ:(0:E 2)∈GW O e0 (-e0):=by
   refine ⟨1/2,1/2,by norm_num,by norm_num,by norm_num, ?_⟩
   ext i;simp [e0]
  have aq:e0=0:=yv.2 hp hm gZ;have:=E8 (fun x:E 2=>x 0) aq
  simp [e0] at this;linarith
 have pb:R.InjOn LR (V:R (E 2)):=by
  intro x hx y hy ek;obtain ⟨c,hc,rfl⟩:=(LU (a4 x hx) (a4 y hy)).mp ek;by_contra ar;rcases FV c 1 with a3 | rfl | hgt
  ·
   have br:c•x∈GW O (0:E 2) x:=
    ⟨1-c,c,by linarith,hc,by ring,by simp⟩
   have eh:c•x∈EU O P:=af.symm ▸ hy;have:=eh.2 (FD h0) (EV O _ hx) br;exact a4 (c•x) hy this.symm
  ·exact ar (by simp)
  ·
   have br:x∈GW O (0:E 2) (c•x):=
    ⟨1-c⁻¹,c⁻¹,by have:c⁻¹<1:=inv_lt_one_of_one_lt₀ hgt;linarith,
     inv_pos.mpr hc,by ring,by simp [inv_smul_smul₀ (FR hc)]⟩
   have eh:x∈EU O P:=af.symm ▸ hx;have:=eh.2 (FD h0) (EV O _ hy) br;exact a4 x hx this.symm
 let K:M O:=V.image LR;have ob:K.card=V.card:=M.card_image_of_injOn pb;let wc:Fw V.card ↪o O:=K.orderEmbOfFin ob;have oU:∀ i:Fw V.card,wc i∈K:=fun i=>M.orderEmbOfFin_mem K ob i
 choose cycVal hcycMem hcycKey using fun i:Fw V.card=>Gi.mp (oU i)
 let kH:Fw V.card ->V:=fun i=>⟨cycVal i,hcycMem i⟩
 have oH:Fe kH:=by
  intro i j a2;have hv:cycVal i=cycVal j:=E8 Fc a2;have hk:wc i=wc j:=by rw [←hcycKey i,←hcycKey j,hv]
  exact wc.injective hk
 let cyc:Fw V.card≃V:=Gh kH
  (E6.bijective_iff_injective_and_card kH |>.mpr ⟨oH,by simp⟩)
 have bQ:∀ i j:Fw V.card,i<j ->LR (cyc i).1<LR (cyc j).1:=by
  intro i j a2;change LR (cycVal i)<LR (cycVal j);rw [hcycKey i,hcycKey j];exact wc.strictMono a2
 have dl:∀ F:R (E 2),F.Nonempty ->E5 O P F ->X F=1→
   ∃ i:Fw V.card,F=U O ({(cyc i).1,(cyc (LW i)).1}:R (E 2))∧
    0<det2 (cyc i).1 (cyc (LW i)).1:=by
  intro F aJ aD aF;let VF:=V.filter (·∈F)
  have gG:U O (W VF)=F:=by
   have bU:(VF:R (E 2))=(V:R (E 2))∩F:=by ext x;simp [VF]
   rw [bU];exact (Lf V aD).symm
  obtain ⟨u,w,pP,hextF,_,_,_⟩:=LD VF (by rwa [gG])
  rw [gG,LA aD,af] at hextF;have vd:u∈V:=(hextF ▸ FL u {w}).1;have kv:w∈V:=(hextF ▸ FM u (Fz w)).1;have lZ:F=U O ({u,w}:R (E 2)):=by
   rw [←gG];congr 1;ext x;simp [VF];exact (R.ext_iff.mp hextF x)
  obtain ⟨l,hl⟩:=aD aJ;have eI:0<l u:=by
   obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0);have xp:l≠0:=by
    intro h0l;have Dd:F=P:=by rw [hl,h0l];ext x;simp
    rw [Dd] at aF;omega
   obtain ⟨z,hz⟩:∃ z:E 2,l z≠0:=by
    by_contra h;push Not at h;exact xp (I2 h)
   have yz:z≠0:=fun h=>hz (by simp [h])
   have EP:0<‖z‖:=norm_pos_iff.mpr yz;let z':E 2:=if 0<l z then (r/(2*‖z‖))•z else (-(r/(2*‖z‖)))•z
   have Cb:z'∈P:=hball (by
    dsimp only [z'];split_ifs
    ·rw [F9,FW,He,FT (by positivity)]
     have:r/(2*‖z‖)*‖z‖=r/2:=by field_simp
     linarith
    ·rw [F9,FW,He,JL,abs_neg,
      JN (by positivity)]
     have:r/(2*‖z‖)*‖z‖=r/2:=by field_simp
     linarith)
   have DV:0<l z':=by
    dsimp only [z'];split_ifs with h1
    ·rw [FC,Fr];positivity
    ·rw [FC,Fr]
     have:l z<0:=FH (not_lt.mp h1) hz;have:0<r/(2*‖z‖):=by positivity
     nlinarith
   have kD:u∈F:=(hextF ▸ FL u {w}).2;rw [hl] at kD;linarith [kD.2 z' Cb]
  have xy:l u=l w:=by
   have kD:u∈F:=(hextF ▸ FL u {w}).2;have fw:w∈F:=(hextF ▸ FM u (Fz w)).2;rw [hl] at kD fw;exact le_antisymm (fw.2 u kD.1) (kD.2 w fw.1)
  have q9:det2 u w≠0:=by
   intro h0d;obtain ⟨c,hc⟩:=LQ (a4 u vd) h0d;have:l w=c*l u:=by rw [hc,FC,Fr]
   have jF:c=1:=by nlinarith
   rw [jF,Gw] at hc;exact pP hc.symm
  have rf:∃ a b:E 2,a∈V∧b∈V∧0<det2 a b∧
    F=U O ({a,b}:R (E 2))∧l a=l u∧l b=l u∧
    ∀ z∈V,z≠a ->z≠b ->l z<l u:=by
   have bb:∀ z∈V,z≠u ->z≠w ->l z<l u:=by
    intro z hz hzu hzw;have kD:u∈F:=(hextF ▸ FL u {w}).2;rw [hl] at kD;refine FH (kD.2 z (EV O _ hz)) ?_;intro aq;have vC:z∈F:=by rw [hl];exact ⟨EV O _ hz,fun y hy=>by rw [aq];exact kD.2 y hy⟩
    have rP:z∈({u,w}:R (E 2)):=hextF ▸ ⟨hz,vC⟩;rcases rP with rfl | rfl
    ·exact hzu rfl
    ·exact hzw rfl
   rcases HN q9 with fM | aZ
   ·refine ⟨w,u,kv,vd,by rw [LM];linarith,by rw [Ir];exact lZ,
     xy.symm,rfl,fun z hz hzw hzu=>bb z hz hzu hzw⟩
   ·exact ⟨u,w,vd,kv,aZ,lZ,rfl,xy.symm,bb⟩
  obtain ⟨a,b,eB,eO,hdet_ab,hFab,hla,hlb,hlstrict⟩:=rf;have kj:∀ z∈V,¬(0<det2 a z∧0<det2 z b):=by
   intro z hz ⟨sf,tY⟩;have cO:=cramer_two (u:=a) (v:=b) (w:=z) (FR hdet_ab);let α:=det2 z b/det2 a b;let β:=det2 a z/det2 a b;have f2:0<α:=IN tY hdet_ab;have vI:0<β:=IN sf hdet_ab;by_cases aS:α+β<=1
   ·
    have lJ:z≠a:=by intro h;rw [h,det2_self] at sf;linarith
    have iI:z≠b:=by intro h;rw [h,det2_self] at tY;linarith
    have rs:(α/(α+β))•a+(β/(α+β))•b∈P:=
     (FU O _) (EV O _ eB) (EV O _ eO)
      (Jh f2.le (by linarith)) (Jh vI.le (by linarith))
      (by field_simp [FR (show 0<α+β by linarith)])
    by_cases h1:α+β=1
    ·have br:z∈GW O a b:=⟨α,β,f2,vI,h1,cO.symm⟩
     have hX:z∈EU O P:=af.symm ▸ Fj.mpr hz;have aq:=hX.2 (EV O _ eB) (EV O _ eO) br;exact lJ aq.symm
    ·have Bi:α+β<1:=FH aS h1
     have br:z∈GW O (0:E 2) ((α/(α+β))•a+(β/(α+β))•b):=by
      refine ⟨1-(α+β),α+β,by linarith,by linarith,by ring, ?_⟩
      rw [IR,Hx,Ik,Gy,Gy,
       mul_div_cancel₀ _ (FR (show 0<α+β by linarith)),
       mul_div_cancel₀ _ (FR (show 0<α+β by linarith))]
      exact cO.symm
     have hX:z∈EU O P:=af.symm ▸ Fj.mpr hz;have aq:=hX.2 (FD h0) rs br;exact a4 z hz aq.symm
   ·
    have ul:1<α+β:=not_le.mp aS;have DU:l z=(α+β)*l u:=by
     conv_lhs=>rw [cO]
     rw [Ge,FC,FC,Fr,Fr,hla,hlb];ring
    have lJ:z≠a:=by intro h;rw [h,det2_self] at sf;linarith
    have iI:z≠b:=by intro h;rw [h,det2_self] at tY;linarith
    have:=hlstrict z hz lJ iI;nlinarith
  let i:=cyc.symm ⟨a,eB⟩;let j:=cyc.symm ⟨b,eO⟩;have hi:(cyc i).1=a:=E8 Fc (cyc.apply_symm_apply ⟨a,eB⟩);have hj:(cyc j).1=b:=E8 Fc (cyc.apply_symm_apply ⟨b,eO⟩);have o6:j=LW i:=by
   have uI:i≠j:=fun h=>by
    have al:a=b:=by rw [←hi,←hj,h]
    rw [al,det2_self] at hdet_ab;linarith
   have pp:∀ k:Fw V.card,¬(if LR a<LR b then
     LR a<LR (cyc k).1∧LR (cyc k).1<LR b
     else LR a<LR (cyc k).1∨LR (cyc k).1<LR b):=by
    intro k hk;exact kj (cyc k).1 (cyc k).2
     ((LV (a4 a eB) (a4 b eO)
      (a4 (cyc k).1 (cyc k).2) hdet_ab).mpr hk)
   rcases HN uI with a3 | hgt
   ·have q2:LR a<LR b:=by rw [←hi,←hj];exact bQ i j a3
    have gT:j.1=i.1+1:=by
     by_contra zi;have Bj:i.1+1<j.1:=by omega
     let k:Fw V.card:=⟨i.1+1,by omega⟩
     have vU:i<k:=by change i.1< i.1+1;omega
     have za:k<j:=by change i.1+1<j.1;exact Bj
     have gM:=pp k;rw [Hr q2] at gM;exact gM ⟨by rw [←hi];exact bQ i k vU,by rw [←hj];exact bQ k j za⟩
    apply HI;dsimp only [LW];rw [GA (by omega)];exact gT
   ·have md:¬(LR a<LR b):=by
     have:=bQ j i hgt;rw [hi,hj] at this;linarith
    have y8:i.1=V.card-1:=by
     by_contra xI;let k:Fw V.card:=⟨i.1+1,by omega⟩
     have gM:=pp k;rw [Gz md] at gM;exact gM (FI (by rw [←hi];exact bQ i k (by change i.1< i.1+1;omega)))
    have rn:j.1=0:=by
     by_contra xK;let k:Fw V.card:=⟨0,by omega⟩
     have gM:=pp k;rw [Gz md] at gM;exact gM (FE (by rw [←hj];exact bQ k j (by change 0<j.1;omega)))
    apply HI;dsimp only [LW];rw [show i.1+1=V.card by omega,KF];exact rn
  rw [←hi,←hj,o6] at hFab hdet_ab;exact ⟨i,hFab,hdet_ab⟩
 have fT:∀ i:Fw V.card,
   E5 O P (U O ({(cyc i).1,(cyc (LW i)).1}:R (E 2)))∧
   0<det2 (cyc i).1 (cyc (LW i)).1:=by
  let fy:M (Fw V.card):=E4.filter fun i=>
   E5 O P (U O ({(cyc i).1,(cyc (LW i)).1}:R (E 2)))∧
   0<det2 (cyc i).1 (cyc (LW i)).1
  have oL:∀ k:Fw V.card,k∈fy∧finPrev k∈fy:=by
   intro k;have ur:E5 O P {(cyc k).1}:=
    Lz V (af.symm ▸ (cyc k).2)
   obtain ⟨ck,cl,gE,hG₁ne,hG₁exp,eS,hk₁,hG₂ne,hG₂exp,eT,hk₂,_⟩:=
    diamond_codim_two (le_refl 2) V h0 (Fs (cyc k).1) ur (by simp [X])
   obtain ⟨i₁,hG₁_eq,hd₁⟩:=dl ck hG₁ne hG₁exp eS;obtain ⟨i₂,hG₂_eq,hd₂⟩:=dl cl hG₂ne hG₂exp eT;have o5:∀ (i:Fw V.card) (G:R (E 2)),
     E5 O P G ->X G=1 ->G=U O ({(cyc i).1,(cyc (LW i)).1}:R (E 2))→
     (cyc k).1∈G ->i=k∨i=finPrev k:=by
    intro i G bv n8 hGeq hkG;have xd:=LA bv;have o8:(cyc k).1∈EU O G:=by
     rw [xd];exact ⟨af.symm ▸ (cyc k).2,hkG⟩
    rw [hGeq] at o8;have ax:=Ga o8;rcases ax with h | h
    ·left;exact (cyc.injective (EW h)).symm
    ·right
     have vU:k=LW i:=cyc.injective (EW h);rw [vU,finPrev_finNext]
   have h1:=o5 i₁ ck hG₁exp eS hG₁_eq (hk₁ (Fz _));have h2:=o5 i₂ cl hG₂exp eT hG₂_eq (hk₂ (Fz _));have kc:i₁≠i₂:=fun h=>gE (by rw [hG₁_eq,hG₂_eq,h])
   have jP:i₁∈fy:=ES.mpr ⟨EY _,hG₁_eq ▸ hG₁exp,hd₁⟩;have jQ:i₂∈fy:=ES.mpr ⟨EY _,hG₂_eq ▸ hG₂exp,hd₂⟩;rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl
   ·exact (kc rfl).elim
   ·exact ⟨jP,jQ⟩
   ·exact ⟨jQ,jP⟩
   ·exact (kc rfl).elim
  intro i;exact (ES.mp (oL i).1).2
 have j3:∀ i j k:Fw V.card,i<j ->j<k→
   0<det2 ((cyc j).1-(cyc i).1) ((cyc k).1-(cyc i).1):=by
  intro i j k a2 nf;let a:=(cyc i).1;let b:=(cyc j).1;let c:=(cyc k).1;have eB:=(cyc i).2;have eO:=(cyc j).2;have qx:=(cyc k).2;have kV:a≠b:=fun h=>KK a2 (cyc.injective (EW h))
  have Au:b≠c:=fun h=>KK nf (cyc.injective (EW h))
  have Ap:a≠c:=fun h=>KK (a2.trans nf) (cyc.injective (EW h))
  have jq:det2 (b-a) (c-a)=det2 a b+det2 b c+det2 c a:=by
   unfold det2;change (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)=_;ring
  rw [jq];have us:LR a<LR b:=bQ i j a2;have so:LR b<LR c:=bQ j k nf;have fF:∀ (p q r:E 2),p∈V ->q∈V ->r∈V→
    0<det2 p r ->0<det2 p q ->0<det2 q r ->0<det2 p q+det2 q r+det2 r p:=by
   intro p q r hpV hqV hrV hdpr hdpq hdqr;have sA:=cramer_two (u:=p) (v:=r) (w:=q) (FR hdpr);let α:=det2 q r/det2 p r;let β:=det2 p q/det2 p r;have f2:0<α:=IN hdqr hdpr;have vI:0<β:=IN hdpq hdpr;have ul:1<α+β:=by
    by_contra b4;have aS:α+β<=1:=not_lt.mp b4;have x4:q≠p:=fun h=>by rw [h,det2_self] at hdpq;linarith
    have gZ:(α/(α+β))•p+(β/(α+β))•r∈P:=
     (FU O _) (EV O _ hpV) (EV O _ hrV)
      (Jh f2.le (by linarith)) (Jh vI.le (by linarith))
      (by field_simp [FR (show 0<α+β by linarith)])
    by_cases h1:α+β=1
    ·have br:q∈GW O p r:=⟨α,β,f2,vI,h1,sA.symm⟩
     have ls:q∈EU O P:=af.symm ▸ Fj.mpr hqV;exact x4 (ls.2 (EV O _ hpV) (EV O _ hrV) br).symm
    ·have Bi:α+β<1:=FH aS h1
     have br:q∈GW O (0:E 2) ((α/(α+β))•p+(β/(α+β))•r):=by
      refine ⟨1-(α+β),α+β,by linarith,by linarith,by ring, ?_⟩
      rw [IR,Hx,Ik,Gy,Gy,
       mul_div_cancel₀ _ (FR (show 0<α+β by linarith)),
       mul_div_cancel₀ _ (FR (show 0<α+β by linarith))]
      exact sA.symm
     have ls:q∈EU O P:=af.symm ▸ Fj.mpr hqV;exact a4 q hqV (ls.2 (FD h0) gZ br).symm
   have dF:det2 p r<det2 q r+det2 p q:=by
    have:=(lt_div_iff₀ hdpr).mp (by dsimp only [α,β] at ul;rwa [←add_div] at ul)
    linarith
   rw [LM r p];linarith
  by_cases eb:0<det2 c a
  ·by_cases al:0<det2 a b
   ·by_cases cj:0<det2 b c
    ·linarith
    ·
     have fE:0<=det2 c b:=by rw [LM];linarith
     rcases eq_or_lt_of_le fE with hcb0 | gj
     ·have:det2 b c=0:=by rw [LM];linarith
      linarith
     ·have gO:=(LV (a4 c qx) (a4 b eO)
       (a4 a eB) gj).mpr (by rw [Gz (by linarith)];exact FE us)
      have h1:=fF c a b qx eB eO gj gO.1 gO.2;linarith
   ·
    have gL:0<=det2 b a:=by rw [LM];linarith
    rcases eq_or_lt_of_le gL with hba0 | gi
    ·have Ao:det2 a b=0:=by rw [LM];linarith
     obtain ⟨lam,b6⟩:=LQ (a4 a eB) Ao;have ke:lam<0:=by
      rcases FV lam 0 with h | rfl | h
      ·exact h
      ·simp at b6;exact (a4 b eO b6).elim
      ·have:=(LU (a4 a eB) (a4 b eO)).mpr ⟨lam,h,b6⟩
       linarith
     have me:0<det2 b c:=by
      rw [b6,LO,LM a c];nlinarith
     linarith
    ·have gO:=(LV (a4 b eO) (a4 a eB)
      (a4 c qx) gi).mpr (by rw [Gz (by linarith)];exact FI so)
     have h1:=fF b c a eO qx eB gi gO.1 gO.2;linarith
  ·
   have ft:0<=det2 a c:=by rw [LM];linarith
   rcases eq_or_lt_of_le ft with hac0 | hac_pos
   ·have Dx:det2 c a=0:=by rw [LM];linarith
    obtain ⟨lam,b6⟩:=LQ (a4 a eB) hac0.symm;have ke:lam<0:=by
     rcases FV lam 0 with h | rfl | h
     ·exact h
     ·simp at b6;exact (a4 c qx b6).elim
     ·have:=(LU (a4 a eB) (a4 c qx)).mpr ⟨lam,h,b6⟩
      linarith
    have yY:0<det2 a b:=by
     have uH:det2 a b≠0:=by
      intro h0d;obtain ⟨μ,hμ⟩:=LQ (a4 a eB) h0d;rcases FV μ 0 with hμn | rfl | hμp
      ·have gj:∃ t:O,0<t∧c=t•b:=
        ⟨lam/μ,div_pos_of_neg_of_neg ke hμn,by
         rw [b6,hμ,Gy,div_mul_cancel₀ _ (KK hμn)]⟩
       have:=(LU (a4 b eO) (a4 c qx)).mpr gj;linarith
      ·simp at hμ;exact a4 b eO hμ
      ·have:=(LU (a4 a eB) (a4 b eO)).mpr ⟨μ,hμp,hμ⟩
       linarith
     rcases HN uH with fM | aZ
     ·exfalso
      have gi:0<det2 b a:=by rw [LM];linarith
      have gO:=(LV (a4 b eO) (a4 a eB)
       (a4 c qx) gi).mpr (by rw [Gz (by linarith)];exact FI so)
      have me:0<det2 b c:=gO.1;have y2:0<det2 c a:=gO.2;linarith
     ·exact aZ
    have me:0<det2 b c:=by
     rw [b6,LP,LM b a];nlinarith
    linarith
   ·have gO:=(LV (a4 a eB) (a4 c qx)
     (a4 b eO) hac_pos).mpr (by rw [Hr (us.trans so)];exact ⟨us,so⟩)
    exact fF a b c eB eO qx hac_pos gO.1 gO.2
 refine ⟨cyc,oD,fun i=>(fT i).2,j3,fun i=>(fT i).1,
  fun F h1 h2 h3=>let ⟨i,hi,_⟩:=dl F h1 h2 h3;⟨i,hi⟩⟩
end
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming finNext→LX,finPrev→LY
open scoped BigOperators RealInnerProductSpace Classical
abbrev PFace {n:Y} (S:M (E n)):=Faces (U O (W S))
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming PFace→LZ
noncomputable def fCount {n:Y} (S:M (E n)) [E6 (LZ S)] (k:Y):Y:=
 (E4.filter fun F:LZ S=>X F.1=k).card
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming fCount→L1
noncomputable def subCount {n:Y} (S:M (E n)) [E6 (LZ S)] (j:Y) (B:LZ S):Y:=
 (E4.filter fun A:LZ S=>X A.1=j∧A.1⊆B.1).card
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming subCount→L2
noncomputable def flagCount {n:Y} (S:M (E n)) [E6 (LZ S)] (j k:Y):Y:=
 ((E4:M (LZ S)).filter fun B=>X B.1=k).sum (L2 S j)
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming flagCount→L3
section
private lemma p34 {m:Y} (S:M (E m))
  (h0:(0:E m)∈Fq (U O (W S))):
  X (U O (W S))=m:=by
 let P:=U O (W S);apply le_antisymm
 ·calc X P<=Fl O (E m):=G4 _
   _=m:=Fi
 ·obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have dt:Fg O P=⊤:=by
   rw [IE];intro u _;by_cases hu:u=0
   ·rw [hu];exact GX _
   ·have v3:0<‖u‖:=norm_pos_iff.mpr hu
    let w:E m:=(r/(2*‖u‖))•u;have hw:w∈P:=hball (by
     rw [F9,FW,He,FT (by positivity)]
     have:r/(2*‖u‖)*‖u‖=r/2:=by field_simp
     linarith)
    have aj:w∈Fg O P:=by
     simpa [Gr] using FG O hw (FD h0)
    have:u=(2*‖u‖/r)•w:=by dsimp only [w];rw [Gy];field_simp;simp
    rw [this];exact F1 _ _ aj
  unfold X;rw [dt,Im,Fi]
lemma polytope_extremePoints_finset {n:Y} (S:M (E n)):
  ∃ V:M (E n),V⊆S∧
   (V:R (E n))=EU O (U O (W S))∧
   U O (W V)=U O (W S):=by
 let V:M (E n):=S.filter (·∈EU O (U O (W S)))
 have ol:(V:R (E n))=EU O (U O (W S)):=by
  ext x;simp only [V,Fj,ES];exact ⟨fun h=>h.2,fun h=>⟨Ga h,h⟩⟩
 have q1:U O (W V)=U O (W S):=by
  have bO:IJ (U O (W S)):=S.finite_toSet.isCompact_convexHull (𝕜:=O);have jd:=GV bO (FU O _);rw [←ol,(V.finite_toSet.isCompact_convexHull (𝕜:=O)).isClosed.closure_eq] at jd;exact jd
 exact ⟨V,G2 _ _,ol,q1⟩
lemma exists_full_dim_linearIsometry {n m:Y} (S:M (E n)) (b5:S.Nonempty)
  (bd:X (U O (W S))=m):
  ∃ (S':M (E m)) (ad:E n) (L:E m→ₗᵢ[O] E n),
   let φ:E m ->E n:=fun y=>ad+L y
   (0:E m)∈Fq (U O (W S'))∧
   φ '' (U O (W S'))=U O (W S)∧
   (∀ F':R (E m),F'⊆U O (W S')→
    (E5 O (U O (W S')) F'↔
     E5 O (U O (W S)) (φ '' F')))∧
   (∀ F':R (E m),X (φ '' F')=X F')∧
   (∀ F':R (E m),EU O (φ '' F')=φ '' EU O F')∧
   Gk L.toLinearMap=Fg O (U O (W S)):=by
 let P:=U O (W S);let wW:ET O (E n):=Fg O P;have oo:Fl O wW=m:=bd;let bW:=Jv O wW;let zO:E m≃ₗᵢ[O] E (Fl O wW):=
  KA 2 O O (finCongr oo.symm)
 let eW:E m≃ₗᵢ[O] wW:=zO.trans bW.repr.symm;let L:E m→ₗᵢ[O] E n:=wW.subtypeₗᵢ.comp eW.toLinearIsometry;obtain ⟨a6,ha₀S⟩:=b5;have iq:a6∈P:=EV O _ ha₀S;have st:∀ x∈P,x-a6∈wW:=fun x hx=>by
  simpa [Gr] using FG O hx iq
 let ch:E n→ₗ[O] E m:=eW.symm.toLinearMap.comp wW.orthogonalProjectionOnto.toLinearMap;have go:∀ y:E m,ch (L y)=y:=fun y=>by
  dsimp only [ch,L];simp [HO]
 have l2:∀ x∈wW,L (ch x)=x:=fun x hx=>by
  dsimp only [ch,L];have:wW.orthogonalProjectionOnto x=⟨x,hx⟩:=HO ⟨x,hx⟩;simp [this]
 let aN:M (E m):=S.image (fun x=>ch (x-a6))
 have iZ:aN.Nonempty:=⟨ch (a6-a6),Ig _ ha₀S⟩;let jM:E m→ᵃ[O] E n:=
  {toFun:=fun y=>a6+L y
   linear:=L.toLinearMap
   map_vadd':=fun p v=>by simp only [Ic,Ge,GH];abel}
 have mZ:jM '' (aN:R (E m))=(S:R (E n)):=by
  ext x;constructor
  ·rintro ⟨y,hy,rfl⟩
   simp only [aN,M.coe_image,Ks] at hy;obtain ⟨s,hs,rfl⟩:=hy;have:jM (ch (s-a6))=s:=by
    change a6+L (ch (s-a6))=s;rw [l2 _ (st s (EV O _ hs))];abel
   rwa [this]
  ·intro hx
   refine ⟨ch (x-a6),Fj.mpr (Ig _ hx), ?_⟩;change a6+L (ch (x-a6))=x;rw [l2 _ (st x (EV O _ hx))];abel
 have ik:jM '' U O (W aN)=P:=by
  rw [jM.image_convexHull,mZ]
 have m5:∀ A:R (E m),X (jM '' A)=X A:=fun A=>by
  unfold X;have:Fg O (jM '' A)=(Fg O A).map L.toLinearMap:=by
   simpa [jM] using (Hm (f:=jM) (s:=A)).symm
  rw [this];conv_lhs=>rw [←ET.range_subtype (Fg O A),←LinearMap.range_comp]
  exact Hh (f:=L.toLinearMap.comp (Fg O A).subtype)
   (fun x y h=>EW (L.injective h))
 have oh:X (U O (W aN))=m:=by
  rw [←m5,ik];exact bd
 obtain ⟨y₀,hy₀⟩:=exists_mem_interior_of_dim_eq aN iZ oh;let S':M (E m):=aN.image (·-y₀)
 let ad:E n:=a6+L y₀;let b9:E m→ᵃ[O] E n:=
  {toFun:=fun y=>ad+L y
   linear:=L.toLinearMap
   map_vadd':=fun p v=>by simp only [Ic,Ge,GH];abel}
 have pG:(fun y:E m=>y-y₀) '' U O (W aN)=U O (W S'):=by
  let T:E m→ᵃ[O] E m:=AffineMap.const O (E m) (-y₀)+AffineMap.id O (E m);have hT:∀ y,T y=y-y₀:=fun y=>by simp [T,sub_eq_neg_add]
  have h1:T '' U O (W aN)=U O (T '' (aN:R (E m))):=T.image_convexHull _;have h2:T '' (aN:R (E m))=(S':R (E m)):=by ext z;simp [S',hT]
  have DI:(fun y:E m=>y-y₀)=(T:E m ->E m):=funext fun y=>(hT y).symm
  rw [DI,h1,h2]
 have gy:(0:E m)∈Fq (U O (W S')):=by
  have hh:=(Jt y₀).image_interior (U O (W aN));rw [←pG];change (Jt y₀) '' _=Fq ((fun y=>y-y₀) '' _) at hh
  rw [←hh];exact ⟨y₀,hy₀,by simp⟩
 have aa:b9 '' U O (W S')=P:=by
  rw [←pG,←R.image_comp,←ik];refine R.image_congr fun y _=> ?_
  change ad+L (y-y₀)=a6+L y;simp [ad,GC]
 have ag:Fe b9:=fun bJ bK h=>L.injective (Hg h)
 have ai:∀ F'⊆U O (W S'),
   E5 O (U O (W S')) F'↔E5 O P (b9 '' F'):=fun F' kK=>by
  constructor
  ·intro hE ar
   obtain ⟨l,hl⟩:=hE ar.of_image;let g:E n→L[O] O:=l.comp (LinearMap.toContinuousLinearMap ch);refine ⟨g, ?_⟩;ext x;constructor
   ·rintro ⟨y,hy,rfl⟩
    have pZ:y∈U O (W S'):=kK hy;refine ⟨aa ▸ Fo b9 pZ,fun z hz=> ?_⟩
    rw [←aa] at hz;obtain ⟨w,hw,rfl⟩:=hz;have b4:l w<=l y:=(hl ▸ hy).2 w hw;have A5:g (b9 w)=g ad+l w:=by
     change l (ch (ad+L w))=l (ch ad)+l w;rw [Ge,Ge,go]
    have A6:g (b9 y)=g ad+l y:=by
     change l (ch (ad+L y))=l (ch ad)+l y;rw [Ge,Ge,go]
    linarith
   ·rintro ⟨bL,cC⟩
    rw [←aa] at bL;obtain ⟨y,pZ,rfl⟩:=bL;refine Fo b9 (hl ▸ ⟨pZ,fun w hw=> ?_⟩)
    have b4:=cC (b9 w) (aa ▸ Fo b9 hw);have A5:g (b9 w)=g ad+l w:=by
     change l (ch (ad+L w))=l (ch ad)+l w;rw [Ge,Ge,go]
    have A6:g (b9 y)=g ad+l y:=by
     change l (ch (ad+L y))=l (ch ad)+l y;rw [Ge,Ge,go]
    linarith
  ·intro hE ar
   obtain ⟨g,hg⟩:=hE (ar.image b9);let l:E m→L[O] O:=g.comp L.toContinuousLinearMap;refine ⟨l, ?_⟩;ext y;constructor
   ·intro hy
    have aj:=hg ▸ Fo b9 hy;refine ⟨kK hy,fun w hw=> ?_⟩
    have b4:=aj.2 (b9 w) (aa ▸ Fo b9 hw);have A5:g (b9 w)=g ad+l w:=by change g (ad+L w)=g ad+g (L w);rw [Ge]
    have A6:g (b9 y)=g ad+l y:=by change g (ad+L y)=g ad+g (L y);rw [Ge]
    linarith
   ·rintro ⟨pZ,cC⟩
    have aj:b9 y∈b9 '' F':=hg ▸ ⟨aa ▸ Fo b9 pZ,fun z hz=>by
     rw [←aa] at hz;obtain ⟨w,hw,rfl⟩:=hz;have b4:=cC w hw;have A5:g (b9 w)=g ad+l w:=by change g (ad+L w)=g ad+g (L w);rw [Ge]
     have A6:g (b9 y)=g ad+l y:=by change g (ad+L y)=g ad+g (L y);rw [Ge]
     linarith⟩
    obtain ⟨y',nC,hy'eq⟩:=aj;exact (ag hy'eq) ▸ nC
 have an:∀ F':R (E m),X (b9 '' F')=X F':=fun F'=>by
  unfold X;have:Fg O (b9 '' F')=(Fg O F').map L.toLinearMap:=by
   simpa [b9] using (Hm (f:=b9) (s:=F')).symm
  rw [this];conv_lhs=>rw [←ET.range_subtype (Fg O F'),←LinearMap.range_comp]
  exact Hh (f:=L.toLinearMap.comp (Fg O F').subtype)
   (fun x y h=>EW (L.injective h))
 have aM:∀ F':R (E m),EU O (b9 '' F')=b9 '' EU O F':=fun F'=>by
  ext x;constructor
  ·rintro ⟨⟨y,hy,rfl⟩,i7⟩
   refine ⟨y,⟨hy,fun bJ hy₁ bK hy₂ hy_seg=> ?_⟩,rfl⟩
   have br:b9 y∈GW O (b9 bJ) (b9 bK):=by
    obtain ⟨a,b,ha,hb,al,aC⟩:=hy_seg;refine ⟨a,b,ha,hb,al, ?_⟩;change a•(ad+L bJ)+b•(ad+L bK)=ad+L y;have h1:a•(ad+L bJ)+b•(ad+L bK)=(a+b)•ad+L (a•bJ+b•bK):=by
     simp only [Ik,Ge,FC,Jp];abel
    rw [h1,al,Gw,aC]
   exact ag (i7 (Fo b9 hy₁) (Fo b9 hy₂) br)
  ·rintro ⟨y,⟨hy,i7⟩,rfl⟩
   refine ⟨Fo b9 hy,fun ba hx₁ cW hx₂ br=> ?_⟩
   obtain ⟨bJ,hy₁,rfl⟩:=hx₁;obtain ⟨bK,hy₂,rfl⟩:=hx₂;obtain ⟨a,b,ha,hb,al,aC⟩:=br;have tV:a•bJ+b•bK=y:=L.injective (by
    have h1:a•(ad+L bJ)+b•(ad+L bK)=(a+b)•ad+L (a•bJ+b•bK):=by
     simp only [Ik,Ge,FC,Jp];abel
    rw [al,Gw] at h1;exact Hg (h1.symm.trans aC))
   exact E8 b9 (i7 hy₁ hy₂ ⟨a,b,ha,hb,al,tV⟩)
 have uY:Gk L.toLinearMap=wW:=by
  ext x;simp only [LinearMap.mem_range,L,GH,LinearIsometry.coe_comp,
   Ko,ET.coe_subtypeₗᵢ,LinearIsometryEquiv.coe_toLinearIsometry]
  exact ⟨fun ⟨y,hy⟩=>hy ▸ (eW y).2,fun hx=>⟨eW.symm ⟨x,hx⟩,by simp⟩⟩
 exact ⟨S',ad,L,gy,aa,ai,an,aM,uY⟩
def edgeGraph {m:Y} (V:M (E m)):Gl V where
 Adj u v:=u≠v∧E5 O (U O (W V)) (U O ({u.1,v.1}:R (E m)))
 symm:=⟨fun _ _ h=>⟨h.1.symm,by rw [Ir];exact h.2⟩⟩
 loopless:=⟨fun _ h=>h.1 rfl⟩
lemma edgeGraph_iff_exists_dim_one_face {m:Y} (V:M (E m))
  (af:EU O (U O (W V))=(V:R (E m)))
  (u v:V):
  (edgeGraph V).Adj u v↔
   u≠v∧∃ F:R (E m),F.Nonempty∧E5 O (U O (W V)) F∧
    X F=1∧u.1∈F∧v.1∈F:=by
 constructor
 ·rintro ⟨ar,dm⟩
  refine ⟨ar,U O ({u.1,v.1}:R (E m)),⟨u.1,EV O _ (FL _ _)⟩,
   dm, ?_,EV O _ (FL _ _),EV O _ (FM _ rfl)⟩
  unfold X;rw [←FB,Gt,FB,H6];exact FP (sub_ne_zero.mpr (fun h=>ar (EW h)))
 ·rintro ⟨ar,F,_,aD,aF,kD,dW⟩
  refine ⟨ar, ?_⟩;let SF:M (E m):=V.filter (·∈F)
  have ak:U O (W SF)=F:=by
   have hc:(SF:R (E m))=(V:R (E m))∩F:=by ext x;simp [SF]
   rw [hc];exact (Lf V aD).symm
  obtain ⟨a,b,_,hextF,_,_,_⟩:=LD SF (ak.symm ▸ aF);have om:EU O F=(V:R (E m))∩F:=by
   rw [LA aD,af]
  have yq:u.1∈({a,b}:R (E m)):=by
   rw [←hextF,ak,om];exact ⟨u.2,kD⟩
  have yt:v.1∈({a,b}:R (E m)):=by
   rw [←hextF,ak,om];exact ⟨v.2,dW⟩
  have vf:({u.1,v.1}:R (E m))={a,b}:=by
   rcases yq with hu | hu<;>rcases yt with hv | hv
   ·exact KX (EW (hu.trans hv.symm)) ar
   ·rw [hu,hv]
   ·rw [hu,hv,Ir]
   ·exact KX (EW (hu.trans hv.symm)) ar
  have qJ:U O ({a,b}:R (E m))=F:=by
   have bO:IJ F:=by rw [←ak];exact SF.finite_toSet.isCompact_convexHull (𝕜:=O)
   have jd:=GV bO (by rw [←ak];exact FU O _)
   rw [←ak,hextF] at jd;rw [←ak,←jd];exact (KP (𝕜:=O) (R.toFinite _)).isClosed.closure_eq.symm
  rw [vf,qJ];exact aD
lemma geometric_vertex_figure {m:Y} (hm:2<=m) (V:M (E m))
  (h0:(0:E m)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E m)))
  (v:V):
  ∃ (mv:E m) (Vv:M (E (m-1))) (ad:E m) (L:E (m-1)→ₗᵢ[O] E m),
   let P:=U O (W V);let Hv:R (E m):={x | N O mv (x-v.1)=1}
   let q:E m ->E m:=fun w=>v.1+(N O mv (w-v.1))⁻¹•(w-v.1)
   let ψ:E (m-1) ->E m:=fun y=>ad+L y
   (∀ w:V,w≠v ->1< N O mv (w.1-v.1))∧
   (∀ y:E (m-1),N O mv (L y)=0)∧
   N O mv (ad-v.1)=1∧
   (0:E (m-1))∈Fq (U O (Vv:R (E (m-1))))∧
   EU O (U O (Vv:R (E (m-1))))=(Vv:R (E (m-1)))∧
   ψ '' U O (Vv:R (E (m-1)))=P∩Hv∧
   (∀ w:V,w≠v ->q w∈P∩Hv)∧
   (∀ aI aU:V,aI≠v ->aU≠v ->q aI.1=q aU.1 ->aI=aU)∧
   (∀ w:V,(edgeGraph V).Adj v w↔w≠v∧q w∈ψ '' (Vv:R (E (m-1))))∧
   (∀ a∈Vv,∃ w:V,(edgeGraph V).Adj v w∧q w.1=ψ a)∧
   (∀ F':R (E (m-1)),F'⊆U O (Vv:R (E (m-1)))→
    (E5 O (U O (Vv:R (E (m-1)))) F'↔E5 O (P∩Hv) (ψ '' F')))∧
   (∀ F':R (E (m-1)),X (ψ '' F')=X F')∧
   (∀ F:R (E m),v.1∈F ->F≠{v.1} ->E5 O P F→
    (F∩Hv).Nonempty∧E5 O (P∩Hv) (F∩Hv)∧X (F∩Hv)+1=X F)∧
   (∀ G:R (E m),G.Nonempty ->E5 O (P∩Hv) G→
    ∃ F:R (E m),v.1∈F∧F≠{v.1}∧E5 O P F∧F∩Hv=G):=by
 let P:=U O (W V);have hO:E5 O P {v.1}:=Lz V (af.symm ▸ v.2);obtain ⟨lv,ni⟩:=hO (Fs v.1);have lj:∀ x∈P,x≠v.1 ->lv x<lv v.1:=fun x hx ar=>by
  have b4:lv x<=lv v.1:=(ni ▸ Fz v.1).2 x hx;refine FH b4 fun aq=>ar ?_
  have:x∈({v.1}:R (E m)):=ni ▸ ⟨hx,fun y hy=>aq ▸ (ni ▸ Fz v.1).2 y hy⟩
  exact Fu.mp this
 let u:E m:= -((Gx O (E m)).symm lv);have eL:∀ x∈P,x≠v.1 ->0< N O u (x-v.1):=fun x hx ar=>by
  have:N O u (x-v.1)=lv v.1-lv x:=by
   simp [u,Kf,Gs,GC]
  linarith [lj x hx ar]
 have qG:(0:E m)≠v.1:=fun h=>by
  obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0);have pR:u≠0:=by
   have dB:=p34 V h0;have aX:1<V.card:=by
    by_contra hc;push Not at hc;have Ak:(V:R (E m))={v.1}:=by
     have:V={v.1}:=M.eq_singleton_iff_unique_mem.mpr ⟨v.2,fun w hw=>by
      by_contra ar;have:=M.one_lt_card.mpr ⟨w,hw,v.1,v.2,ar⟩;omega⟩
     simp [this]
    have Ah:P={v.1}:=by simp [P,Ak]
    have:X P=0:=by rw [Ah];unfold X;rw [GG,Hd]
    change X P=m at dB;omega
   obtain ⟨w,kv,ep⟩:=M.exists_mem_ne aX v.1;intro BR;have:=eL w (EV O _ kv) ep;simp [BR] at this
  let z:E m:= -(r/(2*‖u‖))•u;have Cd:z∈P:=hball (by
   rw [F9,FW];dsimp only [z];rw [He,norm_neg,FT (by positivity)]
   have:r/(2*‖u‖)*‖u‖=r/2:=by
    have v3:0<‖u‖:=norm_pos_iff.mpr pR;field_simp
   linarith)
  have Cg:z≠v.1:=by
   rw [←h];intro yz;have:=E8 norm yz;simp only [z,He,norm_neg,norm_zero,FT (show 0<=r/(2*‖u‖) by positivity)] at this
   have v3:0<‖u‖:=norm_pos_iff.mpr pR;have:r/(2*‖u‖)*‖u‖=r/2:=by field_simp
   linarith
  have aZ:=eL z Cd Cg;rw [←h,KO] at aZ;have:N O u z= -(r/(2*‖u‖))*‖u‖^2:=by
   simp only [z,F6,HE]
  have Br:0<=(r/(2*‖u‖))*‖u‖^2:=by positivity
  linarith
 let A:M (E m):=insert 0 (V.erase v.1);have n0:A.Nonempty:=⟨0,I5 _ _⟩;let rX:M O:=A.image (fun x=>N O u (x-v.1))
 have kt:rX.Nonempty:=n0.image _;let δ:=rX.min' kt;have rR:0<δ:=by
  obtain ⟨x,B1,hxeq⟩:=Gi.mp (M.min'_mem rX kt);dsimp only [δ];rw [←hxeq];rcases GU.mp B1 with rfl | mH
  ·exact eL 0 (FD h0) qG
  ·exact eL x (EV O _ (G1 mH)) (Hz mH)
 let mv:E m:=(2/δ)•u;have mw:∀ x∈A,2<=N O mv (x-v.1):=fun x hx=>by
  have b4:δ<=N O u (x-v.1):=M.min'_le rX _ (Ig _ hx);rw [show N O mv (x-v.1)=(2/δ)*N O u (x-v.1) by simp [mv,G9]]
  rw [div_mul_eq_mul_div,le_div_iff₀ rR];linarith
 have aK:∀ w:V,w≠v ->1< N O mv (w.1-v.1):=fun w hw=>by
  have h2:=mw w.1 (Ho (EX.mpr ⟨fun h=>hw (EW h),w.2⟩))
  linarith
 have su:1< N O mv ((0:E m)-v.1):=by
  have h2:=mw 0 (I5 _ _);linarith
 have dp:mv≠0:=fun h=>by simp [h] at su;linarith
 let Hv:R (E m):={x | N O mv (x-v.1)=1}
 let q:E m ->E m:=fun w=>v.1+(N O mv (w-v.1))⁻¹•(w-v.1)
 have dr:∀ w:V,w≠v ->q w.1∈P∩Hv:=fun w hw=>by
  have b6:1< N O mv (w.1-v.1):=aK w hw;have pc:0< N O mv (w.1-v.1):=by linarith
  refine ⟨?_, ?_⟩
  ·let t:=(N O mv (w.1-v.1))⁻¹
   have rG:0<=t:=by positivity
   have vZ:t<=1:=inv_le_one_of_one_le₀ (by linarith)
   have aC:q w.1=(1-t)•v.1+t•w.1:=by
    dsimp only [q,t];rw [Ja,Gw,HU];abel
   rw [aC];exact FU O _ (EV O _ v.2) (EV O _ w.2) (by linarith) rG (by ring)
  ·show N O mv (q w.1-v.1)=1
   dsimp only [q];rw [Hj,F6,inv_mul_cancel₀ (FR pc)]
 let Sq:M (E m):=(V.erase v.1).image q;have di:P∩Hv=U O (W Sq):=by
  apply GQ
  ·intro x ⟨bL,hxH⟩
   dsimp only [P] at bL;rw [FQ] at bL;obtain ⟨c,tO,jF,hcx⟩:=bL;have kp:∑w∈V.erase v.1,c w*N O mv (w-v.1)=1:=by
    have h1:x-v.1=∑w∈V,c w•(w-v.1):=by
     rw [←hcx,Iw,jF,inv_one,Gw];simp only [Ke];simp only [HU,Gj,←HT,jF,Gw]
    have h2:N O mv (x-v.1)=∑w∈V,c w*N O mv (w-v.1):=by
     rw [h1,Jz];refine E0 rfl fun w _=>by rw [F6]
    rw [←M.add_sum_erase _ _ v.2,G5,Hw,mul_zero,Hx] at h2;exact h2.symm.trans hxH
   have aC:x=∑w∈V.erase v.1,(c w*N O mv (w-v.1))•q w:=by
    have h1:x=v.1+∑w∈V.erase v.1,c w•(w-v.1):=by
     rw [←hcx,Iw,jF,inv_one,Gw];simp only [Ke];have ax:(∑w∈V,c w•w)-v.1=∑w∈V,c w•(w-v.1):=by
      simp only [HU,Gj,←HT,jF,Gw]
     conv_rhs at ax=>rw [←M.add_sum_erase _ _ v.2];simp only [G5,IR,Hx]
     calc
      ∑w∈V,c w•w=v.1+((∑w∈V,c w•w)-v.1):=by abel
      _=v.1+∑w∈V.erase v.1,c w•(w-v.1):=by rw [ax]
    rw [h1];simp only [q,Ik,FF,←HT,kp,Gw];congr 1;refine E0 rfl fun w hw=> ?_
    have b6:0< N O mv (w-v.1):=by
     have:=aK ⟨w,G1 hw⟩ (fun h=>Hz hw (E8 Fc h))
     linarith
    rw [Gy,Jj,mul_inv_cancel₀ (FR b6),HP]
   rw [aC];refine (FU O (Sq:R (E m))).sum_mem (fun w hw=> ?_) kp (fun w hw=> ?_)
   ·have b6:0< N O mv (w-v.1):=by
     have:=aK ⟨w,G1 hw⟩ (fun h=>Hz hw (E8 Fc h))
     linarith
    exact H3 (tO w (G1 hw)) (le_of_lt b6)
   ·exact EV O _ (Fj.mpr (Ig q hw))
  ·refine Ii (fun z hz=> ?_) ((FU O _).inter ?_)
   ·obtain ⟨w,hw,rfl⟩:=Gi.mp (Fj.mp hz)
    exact dr ⟨w,G1 hw⟩ (fun h=>Hz hw (E8 Fc h))
   ·intro a ha b hb s t _ _ iz
    show N O mv (s•a+t•b-v.1)=1
    have h1:s•a+t•b-v.1=s•(a-v.1)+t•(b-v.1):=by
     calc
      s•a+t•b-v.1=s•a+t•b-(s+t)•v.1:=by rw [iz,Gw]
      _=s•(a-v.1)+t•(b-v.1):=by rw [Jp,HU,HU];abel
    rw [h1,FX,F6,F6,ha,hb];linarith
 have qS:X (P∩Hv)=m-1:=by
  let wW:=(E2 O ({mv}:R (E m)))ᗮ;have tB:Fl O wW=m-1:=by
   have h1:=GO (E2 O ({mv}:R (E m)));have h2:Fl O (E2 O ({mv}:R (E m)))=1:=FP dp;have h3:Fl O (E m)=m:=Fi;dsimp only [wW];omega
  have ax:Fg O (P∩Hv)<=wW:=by
   rw [Hb,FZ];rintro _ ⟨x,hx,y,hy,rfl⟩;change x -ᵥ y∈wW;dsimp only [wW];rw [Fh];have lE:N O mv (x-v.1)=1:=hx.2;have nC:N O mv (y-v.1)=1:=hy.2;have:x-y=(x-v.1)-(y-v.1):=by abel
   rw [Gr,this,F8,lE,nC,G5]
  have kq:wW<=Fg O (P∩Hv):=by
   obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0);let h7:O:=(N O mv ((0:E m)-v.1))⁻¹;have fP:0<h7:=inv_pos.mpr (by linarith)
   have v0:h7<1:=inv_lt_one_of_one_lt₀ su;let gx:E m:=v.1+h7•((0:E m)-v.1);have is:gx∈P∩Hv:=by
    refine ⟨?_, ?_⟩
    ·have:gx=(1-h7)•v.1+h7•(0:E m):=by dsimp only [gx];rw [Ja,Gw,HU];abel
     rw [this];exact FU O _ (EV O _ v.2) (FD h0) (by linarith) (le_of_lt fP) (by ring)
    ·show N O mv (gx-v.1)=1
     dsimp only [gx,h7];rw [Hj,F6,inv_mul_cancel₀ (by linarith)]
   intro y hyW;by_cases kE:y=0
   ·rw [kE];exact GX _
   ·have CV:0<‖y‖:=norm_pos_iff.mpr kE
    let ε:O:=(r*h7)/(2*‖y‖);have lK:0<ε:=by positivity
    have q8:gx+ε•y∈P∩Hv:=by
     refine ⟨?_, ?_⟩
     ·let z:E m:=(h7⁻¹*ε)•y
      have Cd:z∈P:=hball (by
       rw [F9,FW,He,FT (by positivity)]
       have:h7⁻¹*ε*‖y‖=r/2:=by dsimp only [ε];field_simp
       linarith)
      have aC:gx+ε•y=(1-h7)•v.1+h7•z:=by
       dsimp only [gx,z];rw [Ja,Gw,HU,IR,Gy,←Jj,
        mul_inv_cancel₀ (FR fP),HQ];abel
      rw [aC];exact FU O _ (EV O _ v.2) Cd (by linarith) (le_of_lt fP) (by ring)
     ·show N O mv (gx+ε•y-v.1)=1
      have jx:N O mv y=0:=Fh.mp hyW;have:gx+ε•y-v.1=(gx-v.1)+ε•y:=by abel
      rw [this,FX,is.2,F6,jx,mul_zero,GZ]
    have aj:=FG O q8 is;rw [Gr,Hj] at aj;have:y=ε⁻¹•(ε•y):=by rw [Gy,inv_mul_cancel₀ (FR lK),Gw]
    rw [this];exact F1 _ _ aj
  unfold X;rw [le_antisymm ax kq,tB]
 have tw:Sq.Nonempty:=by
  have Dj:1<V.card:=by
   have dB:=p34 V h0;by_contra hc;push Not at hc;have Ak:V={v.1}:=M.eq_singleton_iff_unique_mem.mpr ⟨v.2,fun w hw=>by
    by_contra ar;have:=M.one_lt_card.mpr ⟨w,hw,v.1,v.2,ar⟩;omega⟩
   have Ah:P={v.1}:=by simp [P,Ak]
   have:X P=0:=by rw [Ah];unfold X;rw [GG,Hd]
   change X P=m at dB;omega
  obtain ⟨w,kv,ep⟩:=M.exists_mem_ne Dj v.1;exact ⟨q w,Ig q (EX.mpr ⟨ep,kv⟩)⟩
 obtain ⟨S',ad,L,gy,aa,ai,an,aM,hL_range⟩:=
  exists_full_dim_linearIsometry Sq tw (di.symm ▸ qS)
 obtain ⟨Vv,_,hVv_ext,hVv_hull⟩:=polytope_extremePoints_finset S';let ψ:E (m-1) ->E m:=fun y=>ad+L y
 have zL:Fe ψ:=fun bJ bK h=>L.injective (Hg h)
 have cA:ψ '' U O (Vv:R (E (m-1)))=P∩Hv:=by
  rw [hVv_hull,aa,di]
 have dA:(0:E (m-1))∈Fq (U O (Vv:R (E (m-1)))):=hVv_hull.symm ▸ gy;have gH:EU O (U O (Vv:R (E (m-1))))=(Vv:R (E (m-1))):=by
  rw [hVv_hull];exact hVv_ext.symm
 have fm:N O mv (ad-v.1)=1:=by
  have nB:ad∈P∩Hv:=by
   rw [←cA];exact ⟨0,FD dA,by simp [ψ]⟩
  exact nB.2
 have gd:∀ y:E (m-1),N O mv (L y)=0:=fun y=>by
  have h1:L y∈Fg O (P∩Hv):=by
   rw [di,←hL_range];exact ⟨y,rfl⟩
  have ax:Fg O (P∩Hv)<=(E2 O ({mv}:R (E m)))ᗮ:=by
   rw [Hb,FZ];rintro _ ⟨a,ha,b,hb,rfl⟩;change a -ᵥ b∈(E2 O ({mv}:R (E m)))ᗮ;rw [Fh];have:a-b=(a-v.1)-(b-v.1):=by abel
   rw [Gr,this,F8,ha.2,hb.2,G5]
  exact Fh.mp (ax h1)
 have gS:∀ F:R (E m),v.1∈F ->F≠{v.1} ->E5 O P F→
   (F∩Hv).Nonempty∧E5 O (P∩Hv) (F∩Hv)∧X (F∩Hv)+1=X F:=by
  intro F dW aJ aD;let SF:M (E m):=V.filter (·∈F)
  have ak:U O (W SF)=F:=by
   have hc:(SF:R (E m))=(V:R (E m))∩F:=by ext x;simp [SF]
   rw [hc];exact (Lf V aD).symm
  have gB:(F∩Hv).Nonempty:=by
   have i7:∃ w∈SF,w≠v.1:=by
    by_contra eC;push Not at eC;apply aJ;apply GQ _ (FA.mpr dW);rw [←ak];refine Ii (fun w hw=> ?_) (convex_singleton v.1)
    exact Fu.mpr (eC w (Fj.mp hw))
   obtain ⟨w,hwSF,ep⟩:=i7;have kv:w∈V:=(ES.mp hwSF).1;have fw:w∈F:=(ES.mp hwSF).2;have b6:1< N O mv (w-v.1):=aK ⟨w,kv⟩ (fun h=>ep (E8 Fc h))
   have x9:q w∈Hv:=(dr ⟨w,kv⟩ (fun h=>ep (E8 Fc h))).2
   have x8:q w∈F:=by
    let t:=(N O mv (w-v.1))⁻¹;have aC:q w=(1-t)•v.1+t•w:=by dsimp only [q,t];rw [Ja,Gw,HU];abel
    rw [aC,←ak];exact FU O _ (by rwa [ak]) (by rwa [ak]) (by have:t<=1:=inv_le_one_of_one_le₀ (by linarith);linarith) (by positivity) (by ring)
   exact ⟨q w,x8,x9⟩
  have iR:E5 O (P∩Hv) (F∩Hv):=by
   intro _;obtain ⟨l,hl⟩:=aD ⟨v.1,dW⟩;obtain ⟨z₀,hz₀F,hz₀H⟩:=gB;have sr:l v.1=l z₀:=le_antisymm
    ((hl ▸ hz₀F).2 v.1 (EV O _ v.2))
    ((hl ▸ dW).2 z₀ (aD.subset hz₀F))
   refine ⟨l, ?_⟩;ext x;constructor
   ·rintro ⟨du,hxH⟩
    have aj:=hl ▸ du;exact ⟨⟨aj.1,hxH⟩,fun y hy=>aj.2 y hy.1⟩
   ·rintro ⟨⟨bL,hxH⟩,cC⟩
    have Et:l v.1<=l x:=by
     have h1:l z₀<=l x:=cC z₀ ⟨aD.subset hz₀F,hz₀H⟩;linarith
    have zE:l x<=l v.1:=(hl ▸ dW).2 x bL;have kf:∀ w∈V,l w<=l x:=fun w hw=>by
     by_cases ep:w=v.1
     ·rw [ep];exact Et
     ·have b6:1< N O mv (w-v.1):=aK ⟨w,hw⟩ (fun h=>ep (E8 Fc h))
      have EN:l (q w)<=l x:=cC (q w) (dr ⟨w,hw⟩ (fun h=>ep (E8 Fc h)))
      have zn:l (q w)=l v.1+(N O mv (w-v.1))⁻¹*(l w-l v.1):=by
       dsimp only [q];rw [Ge,FC,GC,Fr]
      have xk:0<(N O mv (w-v.1))⁻¹:=inv_pos.mpr (by linarith)
      nlinarith
    refine ⟨hl ▸ ⟨bL,fun y hyP=> ?_⟩,hxH⟩
    dsimp only [P] at hyP;rw [FQ] at hyP;obtain ⟨c,tO,jF,rfl⟩:=hyP;rw [Iw,jF,inv_one,Gw,HJ];simp only [Ke]
    calc
     ∑w∈V,l (c w•w)=∑w∈V,c w*l w:=E0 rfl fun w _=>by rw [FC,Fr]
     _<=∑w∈V,c w*l x:=FY fun w hw=>Fn (kf w hw) (tO w hw)
     _=l x:=by rw [←GK,jF,HQ]
  have gb:X (F∩Hv)+1=X F:=by
   obtain ⟨z₀,hz₀F,hz₀H⟩:=gB;have qd:z₀-v.1∈Fg O F:=by simpa [Gr] using FG O hz₀F dW
   have g6:Fg O F=Fg O (F∩Hv) ⊔ E2 O ({z₀-v.1}:R (E m)):=by
    apply le_antisymm
    ·rw [←ak,←FB,Gt,FB,Hb,FZ]
     rintro _ ⟨a,ha,b,hb,rfl⟩;have aj:∀ w∈SF,w-v.1∈Fg O (F∩Hv) ⊔ E2 O ({z₀-v.1}:R (E m)):=fun w hw=>by
      by_cases ep:w=v.1
      ·rw [ep,G5];exact GX _
      ·have kv:w∈V:=(ES.mp hw).1
       have fw:w∈F:=(ES.mp hw).2;have b6:1< N O mv (w-v.1):=aK ⟨w,kv⟩ (fun h=>ep (E8 Fc h))
       have qB:q w∈F∩Hv:=by
        refine ⟨?_,(dr ⟨w,kv⟩ (fun h=>ep (E8 Fc h))).2⟩
        let t:=(N O mv (w-v.1))⁻¹;have aC:q w=(1-t)•v.1+t•w:=by dsimp only [q,t];rw [Ja,Gw,HU];abel
        rw [aC,←ak];exact FU O _ (by rwa [ak]) (by rwa [ak]) (by have:t<=1:=inv_le_one_of_one_le₀ (by linarith);linarith) (by positivity) (by ring)
       have h1:q w-z₀∈Fg O (F∩Hv):=by
        simpa [Gr] using FG O qB ⟨hz₀F,hz₀H⟩
       have h2:q w-v.1=(q w-z₀)+(z₀-v.1):=by abel
       have h3:q w-v.1∈Fg O (F∩Hv) ⊔ E2 O ({z₀-v.1}:R (E m)):=by
        rw [h2];exact JY h1 (Gm rfl)
       have h4:w-v.1=N O mv (w-v.1)•(q w-v.1):=by
        dsimp only [q];rw [Hj,Gy,mul_inv_cancel₀ (by linarith),Gw]
       rw [h4];exact F1 _ _ h3
     have:a-b=(a-v.1)-(b-v.1):=by abel
     change a-b∈Fg O (U O (W SF)∩Hv) ⊔ E2 O ({z₀-v.1}:R (E m));rw [ak,this];exact Ia _ (aj a (Fj.mp ha)) (aj b (Fj.mp hb))
    ·refine sup_le (Le O H5) (FZ.mpr (FA.mpr qd))
   have e7:Fg O (F∩Hv) ⊓ E2 O ({z₀-v.1}:R (E m))=⊥:=by
    rw [eq_bot_iff];rintro x ⟨kx,hx2⟩;change x∈E2 O ({z₀-v.1}:R (E m)) at hx2;rw [G8] at hx2;obtain ⟨c,rfl⟩:=hx2;have ax:Fg O (F∩Hv)<=(E2 O ({mv}:R (E m)))ᗮ:=
     (Le O (R.inter_subset_inter_left Hv aD.subset)).trans (by
      rw [Hb,FZ];rintro _ ⟨a,ha,b,hb,rfl⟩;change a -ᵥ b∈(E2 O ({mv}:R (E m)))ᗮ;rw [Fh];have:a-b=(a-v.1)-(b-v.1):=by abel
      rw [Gr,this,F8,ha.2,hb.2,G5])
    have lW:N O mv (c•(z₀-v.1))=0:=Fh.mp (ax kx);rw [F6,hz₀H,HP] at lW;simp [lW]
   have a4:z₀-v.1≠0:=fun h=>by
    have h1:N O mv (z₀-v.1)=1:=hz₀H;rw [h,Hw] at h1;norm_num at h1
   have nj:=HG (Fg O (F∩Hv)) (E2 O ({z₀-v.1}:R (E m)));rw [←g6,e7,Hd,GZ,FP a4] at nj;exact nj.symm
  exact ⟨gB,iR,gb⟩
 have q7:∀ G:R (E m),G.Nonempty ->E5 O (P∩Hv) G→
   ∃ F:R (E m),v.1∈F∧F≠{v.1}∧E5 O P F∧F∩Hv=G:=by
  intro G cR bv;obtain ⟨f,hf⟩:=bv cR;obtain ⟨g₀,hg₀⟩:=cR;let c:O:=f g₀;have iu:∀ x∈G,f x=c:=fun x hx=>
   le_antisymm ((hf ▸ hg₀).2 x (bv.subset hx)) ((hf ▸ hx).2 g₀ (bv.subset hg₀))
  let g:E m→L[O] O:=f-(c-f v.1)•(Gx O (E m) mv);have ui:∀ x:E m,g x-g v.1=f (x-v.1)-(c-f v.1)*N O mv (x-v.1):=fun x=>by
   simp [g,GC,IT,F8];ring
  have mn:∀ x∈Hv,g x-g v.1=f x-c:=fun x hx=>by
   rw [ui,hx,HP,GC];ring
  have mo:∀ x∈P,g x<=g v.1:=fun x bL=>by
   have kf:∀ w∈V,g w<=g v.1:=fun w hw=>by
    by_cases ep:w=v.1
    ·rw [ep]
    ·have b6:1< N O mv (w-v.1):=aK ⟨w,hw⟩ (fun h=>ep (E8 Fc h))
     have qB:q w∈P∩Hv:=dr ⟨w,hw⟩ (fun h=>ep (E8 Fc h))
     have EF:f (q w)<=c:=(hf ▸ hg₀).2 (q w) qB;have h1:g (q w)-g v.1<=0:=by rw [mn _ qB.2];linarith
     have h2:g w-g v.1=N O mv (w-v.1)*(g (q w)-g v.1):=by
      have uV:w-v.1=N O mv (w-v.1)•(q w-v.1):=by
       dsimp only [q];rw [Hj,Gy,mul_inv_cancel₀ (by linarith),Gw]
      calc
       g w-g v.1=g (w-v.1):=(GC g w v.1).symm
       _=g (N O mv (w-v.1)•(q w-v.1)):=by conv_lhs=>rw [uV]
       _=N O mv (w-v.1)*g (q w-v.1):=by rw [FC,Fr]
       _=N O mv (w-v.1)*(g (q w)-g v.1):=by rw [GC]
     nlinarith
   dsimp only [P] at bL;rw [FQ] at bL;obtain ⟨a,wL,vP,rfl⟩:=bL;rw [Iw,vP,inv_one,Gw,HJ];simp only [Ke]
   calc
    ∑w∈V,g (a w•w)=∑w∈V,a w*g w:=E0 rfl fun w _=>by rw [FC,Fr]
    _<=∑w∈V,a w*g v.1:=FY fun w hw=>Fn (kf w hw) (wL w hw)
    _=g v.1:=by rw [←GK,vP,HQ]
  let F:R (E m):={x∈P | ∀ y∈P,g y<=g x}
  have dW:v.1∈F:=⟨EV O _ v.2,mo⟩;have um:g₀∈F:=by
   refine ⟨(bv.subset hg₀).1,fun y hyP=> ?_⟩
   have h1:g g₀=g v.1:=by have:=mn g₀ (bv.subset hg₀).2;rw [iu g₀ hg₀] at this;linarith
   rw [h1];exact mo y hyP
  have aJ:F≠{v.1}:=fun h=>by
   have:g₀=v.1:=Fu.mp (h ▸ um);have hH:N O mv (g₀-v.1)=1:=(bv.subset hg₀).2;rw [this,G5,Hw] at hH;norm_num at hH
  have aD:E5 O P F:=fun _=>⟨g,rfl⟩
  have iQ:F∩Hv=G:=by
   ext x;constructor
   ·rintro ⟨⟨bL,hxmax⟩,hxH⟩
    have Cx:g x=g v.1:=le_antisymm (mo x bL) (hxmax v.1 (EV O _ v.2));have y7:f x=c:=by have:=mn x hxH;linarith
    exact hf ▸ ⟨⟨bL,hxH⟩,fun y hy=>y7.symm ▸ (hf ▸ hg₀).2 y hy⟩
   ·intro lH
    have nz:=bv.subset lH;refine ⟨⟨nz.1,fun y hyP=> ?_⟩,nz.2⟩
    have Cx:g x=g v.1:=by have:=mn x nz.2;rw [iu x lH] at this;linarith
    rw [Cx];exact mo y hyP
  exact ⟨F,dW,aJ,aD,iQ⟩
 have dC:∀ w:V,(edgeGraph V).Adj v w↔w≠v∧q w.1∈ψ '' (Vv:R (E (m-1))):=fun w=>by
  have i0:ψ '' (Vv:R (E (m-1)))=EU O (P∩Hv):=by
   rw [←gH,←aM,hVv_hull,aa,di]
  rw [i0];constructor
  ·rintro ⟨nL,dm⟩
   have ep:w≠v:=nL.symm;refine ⟨ep, ?_⟩;let F:=U O ({v.1,w.1}:R (E m));have dW:v.1∈F:=EV O _ (FL _ _);have fw:w.1∈F:=EV O _ (FM _ rfl);have aJ:F≠{v.1}:=fun h=>ep (EW (Fu.mp (h ▸ fw)))
   have aF:X F=1:=by
    unfold X;rw [←FB,Gt,FB,H6];exact FP (sub_ne_zero.mpr (fun h=>nL (EW h)))
   obtain ⟨gB,iR,gb⟩:=gS F dW aJ dm;have z7:X (F∩Hv)=0:=by omega
   obtain ⟨z,hz⟩:=(LC gB).mp z7;have lu:q w.1∈F∩Hv:=by
    refine ⟨?_,(dr w ep).2⟩;let t:=(N O mv (w.1-v.1))⁻¹;have b6:=aK w ep;have aC:q w.1=(1-t)•v.1+t•w.1:=by dsimp only [q,t];rw [Ja,Gw,HU];abel
    rw [aC];exact FU O _ dW fw (by have:t<=1:=inv_le_one_of_one_le₀ (by linarith);linarith) (by positivity) (by ring)
   have cO:z=q w.1:=(Fu.mp (hz ▸ lu)).symm;rw [cO] at hz;have:=LA iR;rw [hz,GP] at this;exact (R.ext_iff.mp this (q w.1) |>.mp rfl).1
  ·rintro ⟨ep,hqw_ext⟩
   have rx:E5 O (P∩Hv) {q w.1}:=by
    rw [di];exact Lz Sq (di.symm ▸ hqw_ext)
   obtain ⟨F,dW,aJ,aD,iQ⟩:=q7 {q w.1} (Fs _) rx;obtain ⟨_,_,gb⟩:=gS F dW aJ aD;have aF:X F=1:=by
    have C0:X ({q w.1}:R (E m))=0:=by unfold X;rw [GG,Hd]
    rw [iQ,C0] at gb;omega
   have fw:w.1∈F:=by
    have x7:q w.1∈F:=(R.ext_iff.mp iQ (q w.1) |>.mpr rfl).1
    obtain ⟨l,hl⟩:=aD ⟨v.1,dW⟩;have ni:l v.1=l (q w.1):=le_antisymm ((hl ▸ x7).2 v.1 (EV O _ v.2))
     ((hl ▸ dW).2 (q w.1) (aD.subset x7))
    have b6:=aK w ep;have jH:l w.1=l v.1:=by
     have h1:l (q w.1)=l v.1+(N O mv (w.1-v.1))⁻¹*(l w.1-l v.1):=by
      dsimp only [q];rw [Ge,FC,GC,Fr]
     have f7:(N O mv (w.1-v.1))⁻¹≠0:=K4 (by linarith)
     have dF:(N O mv (w.1-v.1))⁻¹*(l w.1-l v.1)=0:=by linarith
     exact sub_eq_zero.mp ((mul_eq_zero.mp dF).resolve_left f7)
    exact hl ▸ ⟨EV O _ w.2,fun y hy=>jH.symm ▸ (hl ▸ dW).2 y hy⟩
   exact (edgeGraph_iff_exists_dim_one_face V af v w).mpr ⟨ep.symm,F,⟨v.1,dW⟩,aD,aF,dW,fw⟩
 have g4:∀ aI aU:V,aI≠v ->aU≠v ->q aI.1=q aU.1 ->aI=aU:=fun aI aU eq dE hqeq=>by
  have zg:=aK aI eq;have zh:=aK aU dE;have ax:(N O mv (aI.1-v.1))⁻¹•(aI.1-v.1)=(N O mv (aU.1-v.1))⁻¹•(aU.1-v.1):=
   Hg hqeq
  by_contra ar;rcases FV (N O mv (aI.1-v.1)) (N O mv (aU.1-v.1)) with a3 | aq | hgt
  ·let t:=N O mv (aI.1-v.1)/N O mv (aU.1-v.1)
   have rG:0<t:=IN (by linarith) (by linarith)
   have vZ:t<1:=(JO (by linarith)).mpr a3
   have aC:(1-t)•v.1+t•aU.1=aI.1:=by
    have h1:aI.1-v.1=t•(aU.1-v.1):=by
     have:=E8 (N O mv (aI.1-v.1)•·) ax
     simp only [Gy] at this;rw [mul_inv_cancel₀ (by linarith),Gw] at this
     simpa [t,div_eq_mul_inv] using this
    calc
     (1-t)•v.1+t•aU.1=v.1+t•(aU.1-v.1):=by rw [Ja,Gw,HU];abel
     _=v.1+(aI.1-v.1):=by rw [←h1]
     _=aI.1:=by abel
   have nx:aI.1∈EU O P:=af.symm ▸ aI.2;have h:=nx.2 (EV O _ v.2) (EV O _ aU.2) ⟨1-t,t,by linarith,rG,by ring,aC⟩
   exact eq (EW h.symm)
  ·have:=E8 (N O mv (aI.1-v.1)•·) ax
   simp only [Gy,aq] at this;rw [mul_inv_cancel₀ (by linarith),Gw,Gw] at this
   exact ar (EW (sub_left_inj.mp this))
  ·let t:=N O mv (aU.1-v.1)/N O mv (aI.1-v.1)
   have rG:0<t:=IN (by linarith) (by linarith)
   have vZ:t<1:=(JO (by linarith)).mpr hgt
   have aC:(1-t)•v.1+t•aI.1=aU.1:=by
    have h1:aU.1-v.1=t•(aI.1-v.1):=by
     have:=E8 (N O mv (aU.1-v.1)•·) ax.symm
     simp only [Gy] at this;rw [mul_inv_cancel₀ (by linarith),Gw] at this
     simpa [t,div_eq_mul_inv] using this
    calc
     (1-t)•v.1+t•aI.1=v.1+t•(aI.1-v.1):=by rw [Ja,Gw,HU];abel
     _=v.1+(aU.1-v.1):=by rw [←h1]
     _=aU.1:=by abel
   have ny:aU.1∈EU O P:=af.symm ▸ aU.2;have h:=ny.2 (EV O _ v.2) (EV O _ aI.2) ⟨1-t,t,by linarith,rG,by ring,aC⟩
   exact dE (EW h.symm)
 have bY:∀ a∈Vv,∃ w:V,(edgeGraph V).Adj v w∧q w.1=ψ a:=fun a ha=>by
  have i0:ψ '' (Vv:R (E (m-1)))=EU O (P∩Hv):=by
   rw [←gH,←aM,hVv_hull,aa,di]
  have kU:ψ a∈EU O (U O (W Sq)):=by
   rw [←di,←i0];exact ⟨a,ha,rfl⟩
  have wQ:ψ a∈Sq:=Fj.mp (Ga kU);obtain ⟨w,hw,qB⟩:=Gi.mp wQ;let wV:V:=⟨w,G1 hw⟩;have ep:wV≠v:=fun h=>Hz hw (E8 Fc h)
  exact ⟨wV,(dC wV).mpr ⟨ep,qB.symm ▸ ⟨a,ha,rfl⟩⟩,qB⟩
 have jB:∀ F'⊆U O (Vv:R (E (m-1))),
   E5 O (U O (Vv:R (E (m-1)))) F'↔E5 O (P∩Hv) (ψ '' F'):=fun F' kK=>by
  rw [hVv_hull] at kK ⊢;rw [di];exact ai F' kK
 exact ⟨mv,Vv,ad,L,aK,gd,fm,dA,gH,cA,dr,g4,dC,bY,jB,an,gS,q7⟩
lemma one_skeleton_connected {m:Y} (hm:2<=m) (V:M (E m))
  (h0:(0:E m)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E m))):
  (edgeGraph V).Connected:=by
 have jW:Ih V:=by
  by_contra h;rw [not_nonempty_iff] at h;have Al:V=∅:=M.eq_empty_iff_forall_notMem.mpr fun x hx=>h.false ⟨x,hx⟩
  have:=FD h0;simp [Al] at this
 refine ⟨fun u w=> ?_⟩
 obtain ⟨lw,jH⟩:=Lz V (af.symm ▸ w.2) (Fs w.1);have gX:∀ x:V,x≠w ->lw x.1<lw w.1:=fun x hx=>by
  have b4:lw x.1<=lw w.1:=(jH ▸ Fz w.1).2 x.1 (EV O _ x.2);refine FH b4 fun aq=>hx (EW (Fu.mp (jH ▸
   ⟨EV O _ x.2,fun y hy=>aq ▸ (jH ▸ Fz w.1).2 y hy⟩)))
 suffices ∀ k:Y,∀ x:V,(E4.filter fun y:V=>lw x.1<lw y.1).card<=k→
   (edgeGraph V).Reachable x w by
  exact this (FJ V) u (M.card_le_univ _)
 intro k;induction k with
 | zero=>
  intro x aX;by_cases vw:x=w
  ·rw [vw]
  ·have aj:w∈E4.filter (fun y:V=>lw x.1<lw y.1):=
    ES.mpr ⟨EY _,gX x vw⟩
   have:=M.card_pos.mpr ⟨w,aj⟩;omega
 | succ k ih=>
  intro x aX;by_cases vw:x=w
  ·rw [vw]
  ·obtain ⟨mv,Vv,ad,L,aK,_,_,_,_,cA,dr,_,_,bY,_,_,_,_⟩:=
    geometric_vertex_figure hm V h0 af x
   let q:E m ->E m:=fun z=>x.1+(N O mv (z-x.1))⁻¹•(z-x.1)
   have lu:q w.1∈(fun y=>ad+L y) '' U O (Vv:R (E (m-1))):=
    cA.symm ▸ dr w (If vw)
   obtain ⟨yw,hyw_hull,hyw_eq⟩:=lu;rw [FQ] at hyw_hull;obtain ⟨c,tO,jF,hcy⟩:=hyw_hull;have BD:lw x.1<lw (q w.1):=by
    have b6:=aK w (If vw);have h1:=gX x vw;have h2:lw (q w.1)=lw x.1+(N O mv (w.1-x.1))⁻¹*(lw w.1-lw x.1):=by
     dsimp only [q];rw [Ge,FC,GC,Fr]
    have f7:0<(N O mv (w.1-x.1))⁻¹:=inv_pos.mpr (by linarith)
    nlinarith
   have xb:∃ a∈Vv,lw x.1<lw (ad+L a):=by
    by_contra eC;push Not at eC;have zr:lw (q w.1)<=lw x.1:=by
     rw [←hyw_eq];dsimp only;rw [←hcy,Iw,jF,inv_one,Gw,HJ];simp only [Ke];have h1:ad+∑a∈Vv,L (c a•a)=∑a∈Vv,c a•(ad+L a):=by
      simp only [Ik,FF,←HT,jF,Gw,FC]
     rw [h1,HJ]
     calc
      ∑a∈Vv,lw (c a•(ad+L a))=∑a∈Vv,c a*lw (ad+L a):=
        E0 rfl fun a _=>by rw [FC,Fr]
      _<=∑a∈Vv,c a*lw x.1:=FY fun a ha=>Fn (eC a ha) (tO a ha)
      _=lw x.1:=by rw [←GK,jF,HQ]
    linarith
   obtain ⟨a,haVv,ha_gt⟩:=xb;obtain ⟨y,hxy_adj,hqy_eq⟩:=bY a haVv;have sJ:lw x.1<lw y.1:=by
    have b6:=aK y hxy_adj.1.symm;have h1:lw (q y.1)=lw x.1+(N O mv (y.1-x.1))⁻¹*(lw y.1-lw x.1):=by
     dsimp only [q];rw [Ge,FC,GC,Fr]
    have h2:lw (q y.1)=lw (ad+L a):=E8 lw hqy_eq;have f7:0<(N O mv (y.1-x.1))⁻¹:=inv_pos.mpr (by linarith)
    nlinarith
   have u4:E4.filter (fun z:V=>lw y.1<lw z.1)⊂
     E4.filter (fun z:V=>lw x.1<lw z.1):=by
    rw [M.ssubset_iff_subset_ne];refine ⟨fun z hz=>ES.mpr ⟨EY _,sJ.trans (ES.mp hz).2⟩, ?_⟩
    intro aq;have p0:y∈E4.filter (fun z:V=>lw x.1<lw z.1):=
     ES.mpr ⟨EY _,sJ⟩
    rw [←aq] at p0;exact Ji _ (ES.mp p0).2
   have k3:(E4.filter fun z:V=>lw y.1<lw z.1).card<=k:=by
    have:=Kl u4;omega
   exact (Gl.Adj.reachable hxy_adj).trans (ih y k3)
end
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming polytope_extremePoints_finset→L4,exists_full_dim_linearIsometry→L5,edgeGraph→L6
private lemma p43 {m:Y} (i:Fw m):
  (LX i).val=if i.val+1< m then i.val+1 else 0:=by
 have hi:=i.isLt;change (i.val+1)%m=_
 split_ifs with h
 ·exact GA h
 ·have hm:i.val+1=m:=by omega
  rw [hm,KF]
private lemma p57 {m:Y} (i:Fw m):
  (LY i).val=if 0< i.val then i.val-1 else m-1:=by
 change (if i.val=0 then m-1 else i.val-1)=_
 split_ifs<;>omega
private lemma p81 {m:Y} (i:Fw m):LX (LY i)=i:=by
 apply HI;have hi:=i.isLt;rw [p43,p57]
 split_ifs<;>omega
section
def fanTriGraph {n:Y} (V:M (E n))
  (az:{F:R (E n)//F.Nonempty∧E5 O (U O (W V)) F∧X F=2} ->V):
  Gl V where
 Adj u v:=u≠v∧((L6 V).Adj u v∨
  ∃ F:{F:R (E n)//F.Nonempty∧E5 O (U O (W V)) F∧X F=2},
   u.1∈F.1∧v.1∈F.1∧(u=az F∨v=az F))
 symm:=⟨fun _ _ h=>⟨h.1.symm,h.2.imp (fun he=>he.symm)
  (fun ⟨F,hu,hv,r9⟩=>⟨F,hv,hu,r9.symm⟩)⟩⟩
 loopless:=⟨fun _ h=>h.1 rfl⟩
variable (p20:∀ (V:M (E 3))
  (Cm:(0:E 3)∈Fq (U O (W V)))
  (nP:EU O (U O (W V))=(V:R (E 3)))
  (az:{F:R (E 3)//F.Nonempty∧E5 O (U O (W V)) F∧X F=2} ->V)
  (nQ:∀ F,(az F).1∈F.1),
  ∀ u:V ->E 3,IsFlex Fc (fanTriGraph V az) u ->IsRigidMotion Fc u)
include p20 in
lemma cone_lemma_four (V:M (E 4))
  (h0:(0:E 4)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 4)))
  (u:V ->E 4)
  (gl:∀ C:R (E 4),C.Nonempty ->E5 O (U O (W V)) C ->X C=3→
   ∀ x y:V,x.1∈C ->y.1∈C ->N O (x.1-y.1) (u x-u y)=0)
  (v:V):
  ∃ A:E 4→ₗ[O] E 4,
   (∀ x y:E 4,N O x (A y)= -N O (A x) y)∧
   ∀ w:V,(L6 V).Adj v w ->u w-u v=A (w.1-v.1):=by
 obtain ⟨mv,Vv,ad,L,aK,gd,fm,dA,hVv_ext,cA,_,g4,dC,bY,jB,hψ_dim,gS,q7⟩:=
  geometric_vertex_figure (by omega) V h0 af v
 let q:E 4 ->E 4:=fun w=>v.1+(N O mv (w-v.1))⁻¹•(w-v.1)
 let ψ:E 3 ->E 4:=fun y=>ad+L y
 let nb:Vv ->V:=fun a=>(bY a.1 a.2).choose
 have fg:∀ a:Vv,(L6 V).Adj v (nb a):=fun a=>(bY a.1 a.2).choose_spec.1
 have ix:∀ a:Vv,q (nb a).1=ψ a.1:=fun a=>(bY a.1 a.2).choose_spec.2
 let bq:E 4→ₗ[O] E 3:=LinearMap.adjoint L.toLinearMap;have a7:∀ (z:E 3) (x:E 4),N O z (bq x)=N O (L z) x:=fun z x=>
  K2 L.toLinearMap z x
 have ge:∀ z:E 3,bq (L z)=z:=fun z=>by
  apply Kc O;intro w;rw [a7,L.inner_map_map]
 let dy:Vv ->E 4:=fun a=>(N O mv ((nb a).1-v.1))⁻¹•(u (nb a)-u v)
 let u':Vv ->E 3:=fun a=>bq (dy a)
 have fW:∀ (F':R (E 3)),F'.Nonempty ->E5 O (U O (W Vv)) F'→
   X F'=2 ->∀ a₁ a₂:Vv,a₁.1∈F' ->a₂.1∈F'→
   N O (a₁.1-a₂.1) (u' a₁-u' a₂)=0:=by
  intro F' dJ dg hF'X a₁ a₂ ha₁ ha₂;have bv:E5 O (U O (W V)∩{x | N O mv (x-v.1)=1}) (ψ '' F'):=
   (jB F' dg.subset).mp dg
  obtain ⟨C,fv,f6,bE,hCH_eq⟩:=q7 (ψ '' F') (dJ.image ψ) bv;have cF:X C=3:=by
   have t2:=(gS C fv f6 bE).2.2;rw [hCH_eq,hψ_dim F',hF'X] at t2;omega
  have h1:(nb a₁).1∈C:=by
   have pz:q (nb a₁).1∈C:=by
    have:ψ a₁.1∈C∩{x | N O mv (x-v.1)=1}:=hCH_eq.symm ▸ Fo ψ ha₁
    rw [ix a₁];exact this.1
   obtain ⟨l,hl⟩:=bE ⟨v.1,fv⟩;have ni:l v.1=l (q (nb a₁).1):=le_antisymm ((hl ▸ pz).2 v.1 (EV O _ v.2))
    ((hl ▸ fv).2 (q (nb a₁).1) (bE.subset pz))
   have b6:=aK (nb a₁) (fg a₁).1.symm;have jH:l (nb a₁).1=l v.1:=by
    have x5:l (q (nb a₁).1)=l v.1+(N O mv ((nb a₁).1-v.1))⁻¹*(l (nb a₁).1-l v.1):=by
     dsimp only [q];rw [Ge,FC,GC,Fr]
    have f7:(N O mv ((nb a₁).1-v.1))⁻¹≠0:=K4 (by linarith)
    have dF:(N O mv ((nb a₁).1-v.1))⁻¹*(l (nb a₁).1-l v.1)=0:=by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp dF).resolve_left f7)
   exact hl ▸ ⟨EV O _ (nb a₁).2,fun z hz=>jH.symm ▸ (hl ▸ fv).2 z hz⟩
  have h2:(nb a₂).1∈C:=by
   have pA:q (nb a₂).1∈C:=by
    have:ψ a₂.1∈C∩{x | N O mv (x-v.1)=1}:=hCH_eq.symm ▸ Fo ψ ha₂
    rw [ix a₂];exact this.1
   obtain ⟨l,hl⟩:=bE ⟨v.1,fv⟩;have ni:l v.1=l (q (nb a₂).1):=le_antisymm ((hl ▸ pA).2 v.1 (EV O _ v.2))
    ((hl ▸ fv).2 (q (nb a₂).1) (bE.subset pA))
   have b6:=aK (nb a₂) (fg a₂).1.symm;have jH:l (nb a₂).1=l v.1:=by
    have x5:l (q (nb a₂).1)=l v.1+(N O mv ((nb a₂).1-v.1))⁻¹*(l (nb a₂).1-l v.1):=by
     dsimp only [q];rw [Ge,FC,GC,Fr]
    have f7:(N O mv ((nb a₂).1-v.1))⁻¹≠0:=K4 (by linarith)
    have dF:(N O mv ((nb a₂).1-v.1))⁻¹*(l (nb a₂).1-l v.1)=0:=by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp dF).resolve_left f7)
   exact hl ▸ ⟨EV O _ (nb a₂).2,fun z hz=>jH.symm ▸ (hl ▸ fv).2 z hz⟩
  have D8:=gl C ⟨v.1,fv⟩ bE cF (nb a₁) v h1 fv;have D9:=gl C ⟨v.1,fv⟩ bE cF (nb a₂) v h2 fv;have BF:=gl C ⟨v.1,fv⟩ bE cF (nb a₁) (nb a₂) h1 h2;let ba:E 4:=(nb a₁).1-v.1;let cW:E 4:=(nb a₂).1-v.1;let bJ:E 4:=u (nb a₁)-u v;let bK:E 4:=u (nb a₂)-u v;have BE:N O ba bJ=0:=D8;have BG:N O cW bK=0:=D9;have bz:N O ba bK+N O cW bJ=0:=by
   have CJ:N O (ba-cW) (bJ-bK)=0:=by
    have C2:ba-cW=(nb a₁).1-(nb a₂).1:=by dsimp only [ba,cW];abel
    have C4:bJ-bK=u (nb a₁)-u (nb a₂):=by dsimp only [bJ,bK];abel
    rw [C2,C4];exact BF
   have dm:N O (ba-cW) (bJ-bK)=
     N O ba bJ-N O ba bK-(N O cW bJ-N O cW bK):=by
    rw [HM,F8 ba bJ bK,F8 cW bJ bK]
   linarith
  have tl:L (a₁.1-a₂.1)=q (nb a₁).1-q (nb a₂).1:=by
   rw [ix a₁,ix a₂];simp [ψ,GC]
  rw [show u' a₁-u' a₂=bq (dy a₁-dy a₂) from by simp [u',GC],
   a7,tl]
  let cV:O:=(N O mv ba)⁻¹;let b8:O:=(N O mv cW)⁻¹;have uX:q (nb a₁).1-q (nb a₂).1=cV•ba-b8•cW:=by simp [q,cV,b8,ba,cW]
  have vA:dy a₁-dy a₂=cV•bJ-b8•bK:=rfl;rw [uX,vA,HM,F8 (cV•ba) (cV•bJ) (b8•bK),
   F8 (b8•cW) (cV•bJ) (b8•bK),
   G9,F6,G9,F6,
   G9,F6,G9,F6,
   IL,IL,BE,BG]
  linear_combination -(cV*b8)*bz
 have dL:∀ F:{F:R (E 3)//F.Nonempty∧E5 O (U O (W Vv)) F∧X F=2},
   ∃ a:Vv,a.1∈F.1:=fun F=>by
  have ax:=Lf Vv F.2.2.1;by_contra cM;push Not at cM;have au:(Vv:R (E 3))∩F.1=∅:=R.eq_empty_iff_forall_notMem.mpr fun x ⟨mH,du⟩=>
   cM ⟨x,mH⟩ du
  rw [au,Gp] at ax;obtain ⟨x,hx⟩:=F.2.1;rw [ax] at hx;exact hx
 let az:{F:R (E 3)//F.Nonempty∧E5 O (U O (W Vv)) F∧X F=2} ->Vv:=
  fun F=>(dL F).choose
 have bx:∀ F,(az F).1∈F.1:=fun F=>(dL F).choose_spec
 have uf:IsFlex Fc (fanTriGraph Vv az) u':=by
  intro a₁ a₂ aQ;rcases aQ.2 with hedge' | ⟨F,kX,kY,_⟩
  ·
   let e:=U O ({a₁.1,a₂.1}:R (E 3));have it:e.Nonempty:=⟨a₁.1,EV O _ (FL _ _)⟩;have fH:E5 O (U O (W Vv)) e:=hedge'.2;have dO:X e=1:=by
    unfold X;rw [←FB,Gt,FB,H6];exact FP (sub_ne_zero.mpr (fun h=>aQ.1 (EW h)))
   have cu:e≠U O (W Vv):=fun h=>by
    have:=p34 Vv dA;rw [h,this] at dO;omega
   obtain ⟨hdne,hdexp,_⟩:=Lv Vv dA it fH cu;let Sp:M (E 3):=(Lq Vv).toFinset;have bk:U O (W Sp)=Ln (U O (W Vv)):=by
    simpa [Sp] using (Lr Vv dA).symm
   have jE:(0:E 3)∈Fq (U O (W Sp)):=bk.symm ▸ Lp Vv;have c9:=Lf Sp (bk.symm ▸ hdexp);have oW:∃ p∈Sp,p∈Lu (U O (W Vv)) e:=by
    by_contra cM;push Not at cM;have au:(Sp:R (E 3))∩Lu (U O (W Vv)) e=∅:=
     R.eq_empty_iff_forall_notMem.mpr fun x ⟨kx,hx2⟩=>cM x (Fj.mp kx) hx2
    rw [au,Gp] at c9;obtain ⟨x,hx⟩:=hdne;rw [c9] at hx;exact hx
   obtain ⟨p,hpSp,hp_df⟩:=oW;have ln:p∈EU O (U O (W Sp)):=by
    rw [bk];exact (R.Finite.mem_toFinset _).mp hpSp
   have g1:E5 O (U O (W Sp)) {p}:=
    Lz Sp ln
   have da:({p}:R (E 3))≠U O (W Sp):=fun h=>by
    have h1:=p34 Sp jE;have h2:X ({p}:R (E 3))=0:=by unfold X;rw [GG,Hd]
    rw [h,h1] at h2;omega
   obtain ⟨aJ,hFexp_p,_⟩:=Lv Sp jE (Fs p) g1 da;have np:Ln (U O (W Sp))=U O (W Vv):=by
    rw [bk];exact Ls Vv dA
   let F':=Lu (U O (W Sp)) {p};have aD:E5 O (U O (W Vv)) F':=np ▸ hFexp_p;have aF:X F'=2:=by
    have h1:=Lx Sp jE (Fs p) g1 da;have h2:X ({p}:R (E 3))=0:=by unfold X;rw [GG,Hd]
    dsimp only [F'];omega
   have kX:a₁.1∈F':=by
    refine ⟨np.symm ▸ EV O _ a₁.2,fun z hz=> ?_⟩
    rw [Fu.mp hz,Fk];exact hp_df.2 a₁.1 (EV O _ (FL _ _))
   have kY:a₂.1∈F':=by
    refine ⟨np.symm ▸ EV O _ a₂.2,fun z hz=> ?_⟩
    rw [Fu.mp hz,Fk];exact hp_df.2 a₂.1 (EV O _ (FM _ rfl))
   exact fW F' aJ aD aF a₁ a₂ kX kY
  ·exact fW F.1 F.2.1 F.2.2.1 F.2.2.2 a₁ a₂ kX kY
 obtain ⟨A',b',hA'skew,zs⟩:=p20 Vv dA hVv_ext az bx u' uf;have dp:mv≠0:=fun h=>by simp [h] at fm
 let n:E 4:=‖mv‖⁻¹•mv;have jg:N O n n=1:=by
  simp only [n,G9,F6,IL,HE];have aZ:‖mv‖≠0:=norm_ne_zero_iff.mpr dp;field_simp
 have dq:∀ z:E 3,N O n (L z)=0:=fun z=>by
  simp only [n,G9,IL,gd z,mul_zero]
 have gk:∀ x:E 4,x=L (bq x)+N O n x•n:=fun x=>by
  have jR:Gk L.toLinearMap=(E2 O ({mv}:R (E 4)))ᗮ:=by
   apply HC
   ·rintro _ ⟨z,rfl⟩;exact Fh.mpr (gd z)
   ·have h1:Fl O (Gk L.toLinearMap)=Fl O (E 3):=
     Hh L.injective
    have h2:=GO (E2 O ({mv}:R (E 4)));have h3:Fl O (E2 O ({mv}:R (E 4)))=1:=FP dp;have h4:Fl O (E 3)=3:=Fi;have h5:Fl O (E 4)=4:=Fi;omega
  have ce:x-N O n x•n∈(E2 O ({mv}:R (E 4)))ᗮ:=by
   rw [Fh,F8,F6];have Bm:N O mv n=‖mv‖:=by
    simp only [n,F6,HE];have aZ:‖mv‖≠0:=norm_ne_zero_iff.mpr dp;field_simp
   rw [Bm,show N O n x=‖mv‖⁻¹*N O mv x from by simp [n,G9]]
   have aZ:‖mv‖≠0:=norm_ne_zero_iff.mpr dp;field_simp;ring
  rw [←jR] at ce;obtain ⟨z,hz⟩:=ce;change L z=x-N O n x•n at hz;have cO:bq x=z:=by
   have h1:bq (x-N O n x•n)=z:=by rw [←hz,ge]
   have Ag:bq n=0:=by
    apply Kc O;intro w;rw [a7,Fk,dq w,Hw]
   rw [GC,FC,Ag,IR,KO] at h1;exact h1
  rw [cO,hz];abel
 let h:O:=N O n (ad-v.1);have lh:h≠0:=by
  have:h=‖mv‖⁻¹:=by
   simp only [h,n,G9,IL,fm,HP]
  rw [this];exact K4 (norm_ne_zero_iff.mpr dp)
 let c:E 3:=bq (ad-v.1);let d:E 3:=h⁻¹•(A' c-b');let A:E 4→ₗ[O] E 4:=
  {toFun:=fun x=>L (A' (bq x)-N O n x•d)+N O d (bq x)•n
   map_add':=fun x y=>by simp only [Ge,GC,FC,FX,Jp];abel
   map_smul':=fun r x=>by
    simp only [FC,GC,F6,RingHom.id_apply,HU,Ik,Gy] }
 have kJ:∀ x y:E 4,N O x (A y)= -N O (A x) y:=fun x y=>by
  have cH:∀ p q:E 4,N O p (A q)=
    N O (bq p) (A' (bq q))-N O n q*N O (bq p) d+
    N O n p*N O d (bq q):=fun p q=>by
   conv_lhs=>rw [gk p]
   simp only [A,KV,AddHom.coe_mk,GN,FX,
    G9,F6,IL,L.inner_map_map,dq,jg,
    mul_zero,GZ,HP,F8]
   rw [Fk n (L (bq p)),dq];ring
  rw [Fk y (A x),cH x y,cH y x,hA'skew (bq x) (bq y),
   Fk (bq x) d,Fk (bq y) d,Fk (A' (bq x)) (bq y)]
  ring
 refine ⟨A,kJ,fun w nL=> ?_⟩
 have ry:=(dC w).mp nL;obtain ⟨a0,ha0Vv,ha0_eq⟩:=ry.2;let a:Vv:=⟨a0,ha0Vv⟩;have uD:nb a=w:=g4 (nb a) w (fg a).1.symm nL.1.symm ((ix a).trans ha0_eq);have pB:N O (q (nb a).1-v.1) (dy a)=0:=by
  have h1:N O ((nb a).1-v.1) (u (nb a)-u v)=0:=by
   let e:=U O ({v.1,(nb a).1}:R (E 4));have it:e.Nonempty:=⟨v.1,EV O _ (FL _ _)⟩;have fH:E5 O (U O (W V)) e:=(fg a).2;have dO:X e=1:=by
    unfold X;rw [←FB,Gt,FB,H6];exact FP (sub_ne_zero.mpr (fun h=>(fg a).1 (EW h)))
   have cu:e≠U O (W V):=fun h=>by
    have:=p34 V h0;rw [h,this] at dO;omega
   obtain ⟨hdne,hdexp,_⟩:=Lv V h0 it fH cu;let Sp:M (E 4):=(Lq V).toFinset;have bk:U O (W Sp)=Ln (U O (W V)):=by
    simpa [Sp] using (Lr V h0).symm
   have jE:(0:E 4)∈Fq (U O (W Sp)):=bk.symm ▸ Lp V;have c9:=Lf Sp (bk.symm ▸ hdexp);have oW:∃ p∈Sp,p∈Lu (U O (W V)) e:=by
    by_contra cM;push Not at cM;have au:(Sp:R (E 4))∩Lu (U O (W V)) e=∅:=
     R.eq_empty_iff_forall_notMem.mpr fun x ⟨kx,hx2⟩=>cM x (Fj.mp kx) hx2
    rw [au,Gp] at c9;obtain ⟨x,hx⟩:=hdne;rw [c9] at hx;exact hx
   obtain ⟨p,hpSp,hp_df⟩:=oW;have ln:p∈EU O (U O (W Sp)):=by
    rw [bk];exact (R.Finite.mem_toFinset _).mp hpSp
   have g1:E5 O (U O (W Sp)) {p}:=
    Lz Sp ln
   have da:({p}:R (E 4))≠U O (W Sp):=fun h=>by
    have h1:=p34 Sp jE;have h2:X ({p}:R (E 4))=0:=by unfold X;rw [GG,Hd]
    rw [h,h1] at h2;omega
   obtain ⟨f6,hCexp_p,_⟩:=Lv Sp jE (Fs p) g1 da;have np:Ln (U O (W Sp))=U O (W V):=by
    rw [bk];exact Ls V h0
   let C:=Lu (U O (W Sp)) {p};have bE:E5 O (U O (W V)) C:=np ▸ hCexp_p;have cF:X C=3:=by
    have h1:=Lx Sp jE (Fs p) g1 da;have h2:X ({p}:R (E 4))=0:=by unfold X;rw [GG,Hd]
    dsimp only [C];omega
   have fv:v.1∈C:=⟨np.symm ▸ EV O _ v.2,fun z hz=>by
    rw [Fu.mp hz,Fk];exact hp_df.2 v.1 (EV O _ (FL _ _))⟩
   have Bo:(nb a).1∈C:=⟨np.symm ▸ EV O _ (nb a).2,fun z hz=>by
    rw [Fu.mp hz,Fk];exact hp_df.2 (nb a).1 (EV O _ (FM _ rfl))⟩
   exact gl C f6 bE cF (nb a) v Bo fv
  dsimp only [q,dy];rw [Hj,G9,F6,h1,mul_zero,mul_zero]
 have lt:q (nb a).1-v.1=L (a.1+c)+h•n:=by
  rw [ix a];simp only [ψ,Ge];have rN:=gk (ad-v.1);have:ad+L a.1-v.1=L a.1+(ad-v.1):=by abel
  rw [this,rN];dsimp only [c,h];abel
 have oe:bq (q (nb a).1-v.1)=a.1+c:=by
  rw [lt,Ge,FC,ge];have Ag:bq n=0:=by
   apply Kc O;intro z;rw [a7,Fk,dq z,Hw]
  rw [Ag,IR,GZ]
 have xE:N O n (q (nb a).1-v.1)=h:=by
  rw [lt,FX,dq,Hx,F6,jg,HP]
 have wg:A (q (nb a).1-v.1)=dy a:=by
  conv_rhs=>rw [gk (dy a)]
  change L (A' (bq (q (nb a).1-v.1))-N O n (q (nb a).1-v.1)•d)+
    N O d (bq (q (nb a).1-v.1))•n=L (bq (dy a))+N O n (dy a)•n
  rw [oe,xE];have tm:A' (a.1+c)-h•d=bq (dy a):=by
   have vc:bq (dy a)=A' a.1+b':=zs a;rw [vc,Ge];dsimp only [d];rw [Gy,mul_inv_cancel₀ lh,Gw];abel
  have uN:N O d (a.1+c)=N O n (dy a):=by
   have zQ:N O (a.1+c) (A' a.1+b')+h*N O n (dy a)=0:=by
    have h1:=pB;rw [lt] at h1
    conv_lhs at h1=>rw [gk (dy a)]
    simp only [GN,FX,G9,F6,
     IL,L.inner_map_map,dq,jg,mul_zero,GZ,HP] at h1
    rw [Fk n (L (a.1+c)),dq,Hx,←GN] at h1;have vc:bq (dy a)=A' a.1+b':=zs a;rw [vc] at h1;linarith
   have zZ:N O a.1 (A' a.1)=0:=by
    have h1:=hA'skew a.1 a.1;conv_rhs at h1=>rw [Fk]
    linarith
   have z2:N O c (A' c)=0:=by
    have h1:=hA'skew c c;conv_rhs at h1=>rw [Fk]
    linarith
   have z1:N O c (A' a.1)= -N O (A' c) a.1:=hA'skew c a.1;have vO:h*N O d (a.1+c)=N O (A' c-b') (a.1+c):=by
    dsimp only [d];rw [G9,IL,←Jj,mul_inv_cancel₀ lh,HQ]
   have Cr:N O (A' c-b') (a.1+c)= -(N O (a.1+c) (A' a.1+b')):=by
    simp only [HM,FX,GN,zZ,z1,
     Fk b' a.1,Fk b' c]
    rw [Fk c (A' c),z2];ring
   have dF:h*N O d (a.1+c)=h*N O n (dy a):=by linarith
   exact mul_left_cancel₀ lh dF
  rw [tm,uN]
 have b6:=aK w nL.1.symm;have jm:=E8 (N O mv (w.1-v.1)•·) wg
 dsimp only [q,dy] at jm;rw [uD] at jm;rw [Hj,FC,Gy,mul_inv_cancel₀ (by linarith),Gw,
  Gy,mul_inv_cancel₀ (by linarith),Gw] at jm
 exact jm.symm
abbrev fanTriGraph4 (V:M (E 4)):=@fanTriGraph 4 V
private lemma p122 {n:Y} (V:M (E n))
  (af:EU O (U O (W V))=(V:R (E n)))
  [E6 (LZ V)]:
  (L6 V).edgeFinset.card=L1 V 1:=by
 unfold L1;refine GJ (fun e he=>
  let u:=GY e
  (⟨U O ({u.1.1,u.2.1}:R (E n)),
   ⟨u.1.1,EV O _ (FL _ _)⟩,
   by
    have aQ:(L6 V).Adj u.1 u.2:=by
     have:=Gl.mem_edgeFinset.mp he;rwa [←Jo e] at this
    exact aQ.2⟩:LZ V)) ?_ ?_ ?_
 ·intro e he
  refine ES.mpr ⟨EY _, ?_⟩;dsimp only;have aQ:(L6 V).Adj (GY e).1 (GY e).2:=by
   have:=Gl.mem_edgeFinset.mp he;rwa [←Jo e] at this
  unfold X;rw [←FB,Gt,FB,H6];exact FP (sub_ne_zero.mpr (fun h=>aQ.1 (EW h)))
 ·intro cm fU bu en aq
  have bV:U O ({(GY cm).1.1,(GY cm).2.1}:R (E n))=
    U O ({(GY bu).1.1,(GY bu).2.1}:R (E n)):=E8 Fc aq
  have e1:(L6 V).Adj (GY cm).1 (GY cm).2:=by
   have:=Gl.mem_edgeFinset.mp fU;rwa [←Jo cm] at this
  have i2:(L6 V).Adj (GY bu).1 (GY bu).2:=by
   have:=Gl.mem_edgeFinset.mp en;rwa [←Jo bu] at this
  have i7:∀ (u w:V),(L6 V).Adj u w→
    EU O (U O ({u.1,w.1}:R (E n)))={u.1,w.1}:=fun u w h=>by
   rw [LA h.2,af];ext x;constructor
   ·rintro ⟨mH,hxseg⟩
    have pX:x∈EU O (U O (W V)):=af.symm ▸ mH;have pW:x∈EU O (U O ({u.1,w.1}:R (E n))):=by
     rw [LA h.2];exact ⟨pX,hxseg⟩
    exact Ga pW
   ·rintro (rfl | rfl)
    ·exact ⟨u.2,EV O _ (FL _ _)⟩
    ·exact ⟨w.2,EV O _ (FM _ rfl)⟩
  have iy:({(GY cm).1.1,(GY cm).2.1}:R (E n))=
    {(GY bu).1.1,(GY bu).2.1}:=by
   rw [←i7 _ _ e1,bV,i7 _ _ i2]
  have xA:(GY cm).1.1∈({(GY bu).1.1,(GY bu).2.1}:R (E n)):=
   iy ▸ FL _ _
  have xB:(GY cm).2.1∈({(GY bu).1.1,(GY bu).2.1}:R (E n)):=
   iy ▸ FM _ rfl
  rw [←Jo cm,←Jo bu];rcases xA with h1 | h1<;>rcases xB with h2 | h2
  ·exact KX (EW (h1.trans h2.symm)) e1.1
  ·change s((GY cm).1,(GY cm).2)=s((GY bu).1,(GY bu).2)
   rw [EW h1,EW h2]
  ·change s((GY cm).1,(GY cm).2)=s((GY bu).1,(GY bu).2)
   rw [EW h1,EW h2,Sym2.eq_swap]
  ·exact KX (EW (h1.trans h2.symm)) e1.1
 ·intro F hF
  have aF:X F.1=1:=(ES.mp hF).2;let SF:M (E n):=V.filter (·∈F.1)
  have ak:U O (W SF)=F.1:=by
   have hc:(SF:R (E n))=(V:R (E n))∩F.1:=by ext x;simp [SF]
   rw [hc];exact (Lf V F.2.2).symm
  obtain ⟨a,b,al,hextF,_,_,_⟩:=LD SF (ak.symm ▸ aF);have ma:a∈EU O F.1:=by rw [←ak,hextF];exact FL _ _
  have mc:b∈EU O F.1:=by rw [←ak,hextF];exact FM _ rfl
  have eB:a∈V:=Fj.mp (af ▸ (LA F.2.2 ▸ ma).1);have eO:b∈V:=Fj.mp (af ▸ (LA F.2.2 ▸ mc).1);have r7:a∈F.1:=(LA F.2.2 ▸ ma).2;have tL:b∈F.1:=(LA F.2.2 ▸ mc).2;have aQ:(L6 V).Adj ⟨a,eB⟩ ⟨b,eO⟩:=
   (edgeGraph_iff_exists_dim_one_face V af ⟨a,eB⟩ ⟨b,eO⟩).mpr
    ⟨fun h=>al (E8 Fc h),F.1,F.2.1,F.2.2,aF,r7,tL⟩
  refine ⟨s(⟨a,eB⟩,⟨b,eO⟩),Gl.mem_edgeFinset.mpr aQ, ?_⟩;apply EW;dsimp only
  set q:=GY s((⟨a,eB⟩:V),(⟨b,eO⟩:V))
  have ei:(q.1=⟨a,eB⟩∧q.2=⟨b,eO⟩)∨(q.1=⟨b,eO⟩∧q.2=⟨a,eB⟩):=
   Sym2.eq_iff.mp (Jo s((⟨a,eB⟩:V),(⟨b,eO⟩:V)))
  have iy:({q.1.1,q.2.1}:R (E n))={a,b}:=by
   rcases ei with ⟨h1,h2⟩ | ⟨h1,h2⟩
   ·rw [E8 Fc h1,E8 Fc h2]
   ·rw [E8 Fc h1,E8 Fc h2,Ir]
  rw [iy];have bO:IJ F.1:=by rw [←ak];exact SF.finite_toSet.isCompact_convexHull (𝕜:=O)
  have jd:=GV bO (by rw [←ak];exact FU O _)
  rw [←ak,hextF] at jd;have AE:closure (U O ({a,b}:R (E n)))=U O ({a,b}:R (E n)):=
   (KP (𝕜:=O) (R.toFinite ({a,b}:R (E n)))).isClosed.closure_eq
  rw [←AE,jd,ak]
private lemma p120 {n:Y} (V:M (E n))
  (af:EU O (U O (W V))=(V:R (E n)))
  [E6 (LZ V)] (F:LZ V) (aF:X F.1=2) (ap:V) (tH:ap.1∈F.1):
  ((E4.filter fun w:V=>w.1∈F.1∧w≠ap∧¬(L6 V).Adj ap w).image
   (fun w=>s(ap,w))).card+3=L2 V 0 F:=by
 let SF:M (E n):=V.filter (·∈F.1)
 have ak:U O (W SF)=F.1:=by
  have hc:(SF:R (E n))=(V:R (E n))∩F.1:=by ext x;simp [SF]
  rw [hc];exact (Lf V F.2.2).symm
 have b3:SF.Nonempty:=⟨ap.1,ES.mpr ⟨ap.2,tH⟩⟩;obtain ⟨S',ad,L,gy,aa,ai,an,aM,_⟩:=
  L5 SF b3 (ak.symm ▸ aF)
 obtain ⟨V',_,hV'ext,hV'hull⟩:=L4 S';let φ:E 2 ->E n:=fun y=>ad+L y
 have ag:Fe φ:=fun bJ bK h=>L.injective (Hg h)
 have zP:(0:E 2)∈Fq (U O (W V')):=hV'hull.symm ▸ gy;have gg:EU O (U O (W V'))=(V':R (E 2)):=by
  rw [hV'hull];exact hV'ext.symm
 have fo:φ '' (V':R (E 2))=(SF:R (E n)):=by
  rw [←gg,←aM,hV'hull,aa,ak,LA F.2.2,af];ext x;simp [SF]
 obtain ⟨cyc,oD,_,_,hcyc_exp,hcyc_all⟩:=polygon_cyclic_order V' zP gg;have rF:L2 V 0 F=V'.card:=by
  have oE:SF.card=V'.card:=by
   rw [←Je V' ag];congr 1;ext x;simpa [Gi] using (R.ext_iff.mp fo x).symm
  rw [←oE];unfold L2;refine GJ
   (fun A hA=>((LC A.2.1).mp (ES.mp hA).2.1).choose)
   ?_ ?_ ?_
  ·intro A hA
   have bR:=((LC A.2.1).mp (ES.mp hA).2.1).choose_spec
   set x:=((LC A.2.1).mp (ES.mp hA).2.1).choose
   have du:x∈F.1:=(ES.mp hA).2.2 (bR ▸ Fz _);have mH:x∈V:=by
    have:=LA A.2.2;rw [bR,GP] at this;exact Fj.mp (af ▸ (R.ext_iff.mp this x |>.mp rfl).1)
   exact ES.mpr ⟨mH,du⟩
  ·intro A₁ hA₁ ib hA₂ aq
   have h1:=((LC A₁.2.1).mp (ES.mp hA₁).2.1).choose_spec;have h2:=((LC ib.2.1).mp (ES.mp hA₂).2.1).choose_spec;exact EW (by rw [h1,h2,aq])
  ·intro x hxSF
   have mH:=(ES.mp hxSF).1;have du:=(ES.mp hxSF).2;let Ax:LZ V:=⟨{x},Fs x,Lz V (af.symm ▸ mH)⟩;have wj:Ax∈E4.filter (fun A:LZ V=>X A.1=0∧A.1⊆F.1):=
    ES.mpr ⟨EY _,⟨by unfold X;rw [GG,Hd],FA.mpr du⟩⟩
   refine ⟨Ax,wj, ?_⟩;have bR:=((LC Ax.2.1).mp (ES.mp wj).2.1).choose_spec;exact (R.singleton_eq_singleton_iff.mp bR).symm
 have oz:ap.1∈(SF:R (E n)):=Fj.mpr (ES.mpr ⟨ap.2,tH⟩);rw [←fo] at oz;obtain ⟨ap',hap'V',hap'_eq⟩:=oz;let av:Fw V'.card:=cyc.symm ⟨ap',hap'V'⟩;have bG:φ (cyc av).1=ap.1:=by simpa [av] using hap'_eq
 let b9:E 2→ᵃ[O] E n:=⟨φ,L.toLinearMap,fun _ _=>by simp only [φ,Ic,Ge,GH];abel⟩
 have jh:∀ w:V,w.1∈F.1 ->((L6 V).Adj ap w↔
   w.1=φ (cyc (LX av)).1∨w.1=φ (cyc (LY av)).1):=fun w fw=>by
  have sH:w.1∈(SF:R (E n)):=Fj.mpr (ES.mpr ⟨w.2,fw⟩);rw [←fo] at sH;obtain ⟨w',hw'V',hw'_eq⟩:=sH;let j:Fw V'.card:=cyc.symm ⟨w',hw'V'⟩;have kd:φ (cyc j).1=w.1:=by simpa [j] using hw'_eq
  constructor
  ·intro aQ
   let eF:=U O ({ap.1,w.1}:R (E n));have rd:eF⊆F.1:=Ii (by rintro z (rfl | rfl);exacts [tH,fw])
    (by rw [←ak];exact FU O _)
   have oT:E5 O F.1 eF:=Lj aQ.2 rd F.2.2.subset;let e':=U O ({(cyc av).1,(cyc j).1}:R (E 2));have yL:φ '' e'=eF:=by
    change b9 '' U O _=_;rw [b9.image_convexHull];congr 1;ext z;simp [b9,bG,kd,eq_comm]
   have ee:E5 O (U O (W V')) e':=by
    rw [hV'hull];refine (ai e' (by rw [←hV'hull];exact Ld (by rintro z (rfl | rfl);exacts [(cyc av).2,(cyc j).2]))).mpr ?_
    rw [yL,ak];exact oT
   have ed:X e'=1:=by
    unfold X;rw [←FB,Gt,FB,H6];exact FP (sub_ne_zero.mpr fun h=>aQ.1 (EW (by rw [←bG,←kd,h])))
   obtain ⟨k,hk⟩:=hcyc_all e' ⟨(cyc av).1,EV O _ (FL _ _)⟩ ee ed;have j9:∀ (a b:V'),E5 O (U O (W V')) (U O ({a.1,b.1}:R (E 2)))→
     EU O (U O ({a.1,b.1}:R (E 2)))={a.1,b.1}:=fun a b dm=>by
    rw [LA dm,gg];ext z;constructor
    ·rintro ⟨hzV',Ce⟩
     have hX:z∈EU O (U O (W V')):=gg.symm ▸ hzV';have Cf:z∈EU O (U O ({a.1,b.1}:R (E 2))):=by
      rw [LA dm];exact ⟨hX,Ce⟩
     exact Ga Cf
    ·rintro (rfl | rfl);exacts [⟨a.2,EV O _ (FL _ _)⟩,
      ⟨b.2,EV O _ (FM _ rfl)⟩]
   have oV:({(cyc av).1,(cyc j).1}:R (E 2))={(cyc k).1,(cyc (LX k)).1}:=by
    have h1:=j9 (cyc av) (cyc j) ee;have h2:=j9 (cyc k) (cyc (LX k)) (hcyc_exp k);change EU O e'=_ at h1;rw [←h1,hk,h2]
   have Bl:(cyc av).1∈({(cyc k).1,(cyc (LX k)).1}:R (E 2)):=oV ▸ FL _ _;have DW:(cyc j).1∈({(cyc k).1,(cyc (LX k)).1}:R (E 2)):=oV ▸ FM _ rfl;have a2:av≠j:=fun h=>aQ.1 (EW (by rw [←bG,←kd,h]))
   rcases Bl with h1 | h1<;>rcases DW with h2 | h2
   ·exact KX (cyc.injective (EW (h1.trans h2.symm))) a2
   ·have gW:av=k:=cyc.injective (EW h1)
    left;rw [←kd,h2,←gW]
   ·have gW:av=LX k:=cyc.injective (EW h1)
    have xS:LY av=k:=gW.symm ▸ finPrev_finNext k;right;rw [←kd,h2,xS]
   ·exact KX (cyc.injective (EW (h1.trans h2.symm))) a2
  ·rintro (h | h)
   ·have ar:ap≠w:=fun aq=>by
     have h1:cyc av=cyc (LX av):=EW (ag (bG.trans ((E8 Fc aq).trans h)));have h2:av.1=(LX av).1:=E8 I4 (cyc.injective h1);rw [p43] at h2;by_cases a3:av.1+1<V'.card
     ·rw [Hr a3] at h2;omega
     ·rw [Gz a3] at h2;have:=av.2;omega
    refine ⟨ar, ?_⟩;have lM:φ '' U O ({(cyc av).1,(cyc (LX av)).1}:R (E 2))=
      U O ({ap.1,w.1}:R (E n)):=by
     change b9 '' U O _=_;rw [b9.image_convexHull];congr 1;ext z;simp [b9,bG,h,eq_comm]
    rw [←lM];refine Lh V F.2.2 ?_;rw [←ak];refine (ai _ (hV'hull ▸ (hcyc_exp av).subset)).mp ?_;rw [←hV'hull];exact hcyc_exp av
   ·have ar:ap≠w:=fun aq=>by
     have h1:cyc av=cyc (LY av):=EW (ag (bG.trans ((E8 Fc aq).trans h)));have h2:av.1=(LY av).1:=E8 I4 (cyc.injective h1);rw [p57] at h2;by_cases aZ:0< av.1
     ·rw [Hr aZ] at h2;omega
     ·rw [Gz aZ] at h2;have:=av.2;omega
    refine ⟨ar, ?_⟩;have vW:LX (LY av)=av:=p81 av;have lM:φ '' U O ({(cyc (LY av)).1,(cyc (LX (LY av))).1}:R (E 2))=
      U O ({ap.1,w.1}:R (E n)):=by
     change b9 '' U O _=_;rw [b9.image_convexHull];congr 1;ext z;simp only [Ks,I1,Fu];constructor
     ·rintro ⟨_,(rfl | rfl),rfl⟩
      ·exact FE (show φ (cyc (LY av)).1=w.1 from h.symm)
      ·exact FI (show φ (cyc (LX (LY av))).1=ap.1 by rw [vW,bG])
     ·rintro (rfl | rfl)
      ·exact ⟨(cyc (LX (LY av))).1,FE rfl,by change φ _=_;rw [vW,bG]⟩
      ·exact ⟨(cyc (LY av)).1,FI rfl,h.symm⟩
    rw [←lM];refine Lh V F.2.2 ?_;rw [←ak];refine (ai _ (hV'hull ▸ (hcyc_exp (LY av)).subset)).mp ?_;rw [←hV'hull];exact hcyc_exp (LY av)
 rw [M.card_image_of_injOn (fun aI eq aU dE aq=>by
  have h2:=(ES.mp (Fj.mp dE)).2.2.1;rcases Sym2.eq_iff.mp aq with ⟨_,h⟩ | ⟨h,_⟩
  ·exact h
  ·exact KX h.symm h2)]
 have oC:(E4.filter fun w:V=>w.1∈F.1∧w≠ap∧¬(L6 V).Adj ap w).card=
   (E4.filter fun k:Fw V'.card=>k≠av∧k≠LX av∧k≠LY av).card:=by
  refine GJ (fun w hw=>
   let h:=(R.ext_iff.mp fo w.1).mpr (Fj.mpr (ES.mpr ⟨w.2,(ES.mp hw).2.1⟩))
   cyc.symm ⟨h.choose,h.choose_spec.1⟩) ?_ ?_ ?_
  ·intro w hw
   obtain ⟨fw,hwap,hwnb⟩:=(ES.mp hw).2;refine ES.mpr ⟨EY _, ?_⟩;have y4:=((R.ext_iff.mp fo w.1).mpr (Fj.mpr (ES.mpr ⟨w.2,fw⟩))).choose_spec
   set k:=cyc.symm ⟨_,y4.1⟩
   have gW:φ (cyc k).1=w.1:=by simpa [k] using y4.2
   refine ⟨fun h=>hwap (EW (by rw [←gW,h,bG])),
    fun h=>hwnb ((jh w fw).mpr (FI (by rw [←gW,h]))),
    fun h=>hwnb ((jh w fw).mpr (FE (by rw [←gW,h])))⟩
  ·intro aI eq aU dE aq
   have h1:=((R.ext_iff.mp fo aI.1).mpr (Fj.mpr (ES.mpr ⟨aI.2,(ES.mp eq).2.1⟩))).choose_spec;have h2:=((R.ext_iff.mp fo aU.1).mpr (Fj.mpr (ES.mpr ⟨aU.2,(ES.mp dE).2.1⟩))).choose_spec;have bV:=E8 (fun x=>φ (cyc x).1) aq
   simp only [Equiv.apply_symm_apply] at bV;exact EW (h1.2.symm.trans (bV.trans h2.2))
  ·intro k hk
   obtain ⟨Bb,vU,za⟩:=(ES.mp hk).2;have aj:φ (cyc k).1∈(SF:R (E n)):=fo ▸ ⟨(cyc k).1,(cyc k).2,rfl⟩;have kv:φ (cyc k).1∈V:=(ES.mp (Fj.mp aj)).1;have fw:φ (cyc k).1∈F.1:=(ES.mp (Fj.mp aj)).2;let w:V:=⟨φ (cyc k).1,kv⟩;have yy:w∈E4.filter fun w:V=>w.1∈F.1∧w≠ap∧¬(L6 V).Adj ap w:=by
    refine ES.mpr ⟨EY _,fw,
     fun h=>Bb (cyc.injective (EW (ag ((E8 Fc h).trans bG.symm)))),
     fun h=>by
      rcases (jh w fw).mp h with h1 | h1
      ·exact vU (cyc.injective (EW (ag h1)))
      ·exact za (cyc.injective (EW (ag h1)))⟩
   refine ⟨w,yy, ?_⟩;apply cyc.injective;apply EW;apply ag;have y4:=((R.ext_iff.mp fo w.1).mpr (Fj.mpr (ES.mpr ⟨w.2,fw⟩))).choose_spec;simpa using y4.2
 rw [oC,rF];have jO:({av,LX av,LY av}:M (Fw V'.card)).card=3:=by
  have hi:=av.2;have vL:av≠LX av:=fun h=>by
   have h2:av.1=(LX av).1:=E8 I4 h;rw [p43] at h2;by_cases a3:av.1+1<V'.card
   ·rw [Hr a3] at h2;omega
   ·rw [Gz a3] at h2;omega
  have wd:av≠LY av:=fun h=>by
   have h2:av.1=(LY av).1:=E8 I4 h;rw [p57] at h2;by_cases aZ:0< av.1
   ·rw [Hr aZ] at h2;omega
   ·rw [Gz aZ] at h2;omega
  have qw:LX av≠LY av:=fun h=>by
   have h2:(LX av).1=(LY av).1:=E8 I4 h;rw [p43,p57] at h2;by_cases a3:av.1+1<V'.card<;>by_cases aZ:0< av.1
   ·rw [Hr a3,Hr aZ] at h2;omega
   ·rw [Hr a3,Gz aZ] at h2;omega
   ·rw [Gz a3,Hr aZ] at h2;omega
   ·rw [Gz a3,Gz aZ] at h2;omega
  rw [Gc (by simp [vL,wd]),IF qw]
 have tW:E4.filter (fun k:Fw V'.card=>k≠av∧k≠LX av∧k≠LY av)=
   E4\{av,LX av,LY av}:=by ext k;simp
 rw [tW,M.card_sdiff,M.inter_univ,IG,E6.card_fin,jO];omega
private lemma p80 {n:Y} (V:M (E n))
  (af:EU O (U O (W V))=(V:R (E n)))
  (az:{F:R (E n)//F.Nonempty∧E5 O (U O (W V)) F∧X F=2} ->V)
  (bx:∀ F,(az F).1∈F.1)
  [E6 (LZ V)]:
  ((fanTriGraph V az).edgeFinset.card:Z)=
   (L1 V 1:Z)+(L3 V 0 2:Z)-3*(L1 V 2:Z):=by
 let G:=fanTriGraph V az;let E1:=(L6 V).edgeFinset;let F2:=(E4:M (LZ V)).filter fun F=>X F.1=2
 have n2:E1.card=L1 V 1:=p122 V af;let dz:LZ V ->M (Sym2 V):=fun F=>
  if hF:X F.1=2 then
   let ap:=az ⟨F.1,F.2.1,F.2.2,hF⟩
   (E4.filter fun w:V=>w.1∈F.1∧w≠ap∧¬(L6 V).Adj ap w).image (fun w=>s(ap,w))
  else ∅
 have k8:∀ F∈F2,(dz F).card+3=L2 V 0 F:=fun F hF=>by
  have aF:X F.1=2:=(ES.mp hF).2;let kG:{xX:R (E n)//xX.Nonempty∧E5 O (U O (W V)) xX∧X xX=2}:=
   ⟨F.1,F.2.1,F.2.2,aF⟩
  simp only [dz,IM aF];exact p120 V af F aF (az kG) (bx kG)
 have oO:∀ F∈F2,Disjoint E1 (dz F):=fun F hF=>by
  have aF:X F.1=2:=(ES.mp hF).2;rw [M.disjoint_left];intro e ia qy;simp only [dz,IM aF,Gi,ES,EY,true_and] at qy;obtain ⟨w,⟨_,_,hwnb⟩,rfl⟩:=qy;exact hwnb (Gl.mem_edgeFinset.mp ia)
 have oP:R.PairwiseDisjoint (F2:R (LZ V)) dz:=fun bf hF₁ bp hF₂ ar=>by
  have sf:X bf.1=2:=(ES.mp hF₁).2;have tY:X bp.1=2:=(ES.mp hF₂).2;let lQ:{xX:R (E n)//xX.Nonempty∧E5 O (U O (W V)) xX∧X xX=2}:=
   ⟨bf.1,bf.2.1,bf.2.2,sf⟩
  let lR:{xX:R (E n)//xX.Nonempty∧E5 O (U O (W V)) xX∧X xX=2}:=
   ⟨bp.1,bp.2.1,bp.2.2,tY⟩
  rw [Function.onFun,M.disjoint_left];intro e ia t6;simp only [dz,IM sf,Gi,ES,EY,true_and] at ia;simp only [dz,IM tY,Gi,ES,EY,true_and] at t6;obtain ⟨aI,⟨hw₁F₁,hw₁ne,hw₁nb⟩,rfl⟩:=ia;obtain ⟨aU,⟨hw₂F₂,_,_⟩,aq⟩:=t6;let cE:=az lQ;let nS:=az lR;have cx:cE.1∈bf.1:=bx lQ;have gK:nS.1∈bp.1:=bx lR;have j7:(nS=cE∧aU=aI)∨(nS=aI∧aU=cE):=Sym2.eq_iff.mp aq;have cy:cE.1∈bp.1:=by
   rcases j7 with ⟨h,_⟩ | ⟨_,h⟩
   ·rw [←h];exact gK
   ·rw [←h];exact hw₂F₂
  have iF:aI.1∈bp.1:=by
   rcases j7 with ⟨_,h⟩ | ⟨h,_⟩
   ·rw [←h];exact hw₂F₂
   ·rw [←h];exact gK
  let I:=bf.1∩bp.1;have r4:E5 O (U O (W V)) I:=isExposed_inter_of_isExposed bf.2.2 bp.2.2;have tg:1<=X I:=by
   have ax:E2 O ({aI.1-cE.1}:R (E n))<=Fg O I:=by
    rw [FZ,FA];have Eu:aI.1∈I:=⟨hw₁F₁,iF⟩;have Dk:cE.1∈I:=⟨cx,cy⟩;simpa [Gr] using FG O Eu Dk
   calc
    1=Fl O (E2 O ({aI.1-cE.1}:R (E n))):=
      (FP (sub_ne_zero.mpr fun h=>hw₁ne (EW h))).symm
    _<=X I:=G7 ax
  have Cq:X I<2:=by
   have Af:I≠bf.1:=fun h=>ar (EW (by
    have gD:bf.1⊆bp.1:=fun x hx=>(h ▸ hx).2
    let lU:M (E n):=V.filter (·∈bp.1)
    have c6:U O (W lU)=bp.1:=by
     have hc:(lU:R (E n))=(V:R (E n))∩bp.1:=by ext x;simp [lU]
     rw [hc];exact (Lf V bp.2.2).symm
    obtain ⟨S',ad,L,gy,aa,ai,an,_,_⟩:=
     L5 lU ⟨cE.1,ES.mpr ⟨cE.2,cy⟩⟩ (c6.symm ▸ tY)
    let φ:E 2 ->E n:=fun y=>ad+L y
    have ag:Fe φ:=fun bJ bK h=>L.injective (Hg h)
    let G':=φ ⁻¹' bf.1;have cn:φ '' G'=bf.1:=R.image_preimage_eq_iff.mpr fun x hx=>by
     obtain ⟨y,_,rfl⟩:=aa.symm ▸ c6.symm ▸ gD hx;exact ⟨y,rfl⟩
    have iU:G'⊆U O (W S'):=fun y hy=>by
     obtain ⟨z,hz,hzy⟩:=aa.symm ▸ c6.symm ▸ gD hy;exact (ag hzy) ▸ hz
    have iT:E5 O (U O (W S')) G':=
     (ai G' iU).mpr (by rw [cn,c6];exact Lj bf.2.2 gD bp.2.2.subset)
    have yT:X G'=2:=by rw [←an G',cn];exact sf
    have s9:G'=U O (W S'):=by
     by_contra po;have kN:G'.Nonempty:=by obtain ⟨x,hx⟩:=bf.2.1;rw [←cn] at hx;obtain ⟨y,hy,_⟩:=hx;exact ⟨y,hy⟩
     have:=Lx S' gy kN iT po;omega
    rw [←cn,s9,aa,c6]))
   let lT:M (E n):=V.filter (·∈bf.1)
   have c5:U O (W lT)=bf.1:=by
    have hc:(lT:R (E n))=(V:R (E n))∩bf.1:=by ext x;simp [lT]
    rw [hc];exact (Lf V bf.2.2).symm
   obtain ⟨S',ad,L,gy,aa,ai,an,_,_⟩:=
    L5 lT ⟨cE.1,ES.mpr ⟨cE.2,cx⟩⟩ (c5.symm ▸ sf)
   let φ:E 2 ->E n:=fun y=>ad+L y
   have ag:Fe φ:=fun bJ bK h=>L.injective (Hg h)
   let G':=φ ⁻¹' I;have cn:φ '' G'=I:=R.image_preimage_eq_iff.mpr fun x hx=>by
    obtain ⟨y,_,rfl⟩:=aa.symm ▸ c5.symm ▸ hx.1;exact ⟨y,rfl⟩
   have iU:G'⊆U O (W S'):=fun y hy=>by
    obtain ⟨z,hz,hzy⟩:=aa.symm ▸ c5.symm ▸ hy.1;exact (ag hzy) ▸ hz
   have iT:E5 O (U O (W S')) G':=
    (ai G' iU).mpr (by rw [cn,c5];exact Lj r4 H5 bf.2.2.subset)
   have kN:G'.Nonempty:=by
    have:cE.1∈φ '' G':=cn.symm ▸ ⟨cx,cy⟩;obtain ⟨y,hy,_⟩:=this;exact ⟨y,hy⟩
   have kO:G'≠U O (W S'):=fun h=>Af (by rw [←cn,h,aa,c5])
   have:=Lx S' gy kN iT kO;rw [←cn,an G'];omega
  have tf:X I=1:=by omega
  exact hw₁nb ((edgeGraph_iff_exists_dim_one_face V af cE aI).mpr
   ⟨hw₁ne.symm,I,⟨cE.1,cx,cy⟩,r4,tf,⟨cx,cy⟩,⟨hw₁F₁,iF⟩⟩)
 have kl:G.edgeFinset=E1∪F2.biUnion dz:=by
  ext e;induction e using Sym2.ind with
  | _ u v=>
   dsimp only [G,E1];simp only [M.mem_union,M.mem_biUnion,Gl.mem_edgeFinset];constructor
   ·intro aQ
    change u≠v∧((L6 V).Adj u v∨_) at aQ;rcases aQ.2 with ia | ⟨F,kD,dW,r9⟩
    ·exact FI ia
    ·by_cases ia:(L6 V).Adj u v
     ·exact FI ia
     ·right
      let Fp:LZ V:=⟨F.1,F.2.1,F.2.2.1⟩;refine ⟨Fp,ES.mpr ⟨EY _,F.2.2.2⟩, ?_⟩;have AI:X Fp.1=2:=F.2.2.2;simp only [dz,IM AI,Gi,ES,EY,true_and];rcases r9 with rfl | rfl
      ·exact ⟨v,⟨dW,aQ.1.symm,ia⟩,rfl⟩
      ·exact ⟨u,⟨kD,aQ.1,fun h=>ia h.symm⟩,Sym2.eq_swap⟩
   ·rintro (ia | ⟨F,hF,qy⟩)
    ·exact ⟨ia.1,FI ia⟩
    ·have aF:X F.1=2:=(ES.mp hF).2
     simp only [dz,IM aF,Gi,ES,EY,true_and] at qy;obtain ⟨w,⟨fw,hwap,_⟩,aq⟩:=qy;let kG:{xX:R (E n)//xX.Nonempty∧E5 O (U O (W V)) xX∧X xX=2}:=
      ⟨F.1,F.2.1,F.2.2,aF⟩
     rcases Sym2.eq_iff.mp aq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
     ·exact ⟨hwap.symm,FE ⟨kG,bx kG,fw,FI rfl⟩⟩
     ·exact ⟨hwap,FE ⟨kG,fw,bx kG,FE rfl⟩⟩
 have j6:Disjoint E1 (F2.biUnion dz):=
  M.disjoint_left.mpr fun e ia qy=>by
   obtain ⟨F,hF,kK⟩:=M.mem_biUnion.mp qy;exact M.disjoint_left.mp (oO F hF) ia kK
 have vR:(fanTriGraph V az).edgeFinset.card+3*L1 V 2=L1 V 1+L3 V 0 2:=by
  change G.edgeFinset.card+3*L1 V 2=L1 V 1+L3 V 0 2;rw [kl,M.card_union_of_disjoint j6,M.card_biUnion oP,n2];have aS:(F2.sum fun F=>(dz F).card)+3*L1 V 2=L3 V 0 2:=by
   have h3:3*L1 V 2=F2.sum (fun _=>3):=by unfold L1;rw [Gd,Fr,Hs]
   rw [h3,←FF];exact E0 rfl k8
  omega
 omega
include p20 in
private lemma p133 (V:M (E 4))
  (h0:(0:E 4)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 4)))
  (az:{F:R (E 4)//F.Nonempty∧E5 O (U O (W V)) F∧X F=2} ->V)
  (bx:∀ F,(az F).1∈F.1):
  ∀ u:V ->E 4,IsFlex Fc (fanTriGraph4 V az) u ->IsRigidMotion Fc u:=by
 intro u oZ;have fa:∀ C:R (E 4),C.Nonempty ->E5 O (U O (W V)) C ->X C=3→
   ∃ B:E 4→ₗ[O] E 4,
    (∀ x y:V,x.1∈C ->y.1∈C ->N O (x.1-y.1) (u x-u y)=0)∧
    (∀ x y:V,x.1∈C ->y.1∈C ->∀ z∈Fg O C,N O z (u x-u y)=N O z (B (x.1-y.1))):=by
  intro C f6 bE cF;let SC:M (E 4):=V.filter (·∈C)
  have aL:U O (W SC)=C:=by
   have hc:(SC:R (E 4))=(V:R (E 4))∩C:=by ext x;simp [SC]
   rw [hc];exact (Lf V bE).symm
  have jU:SC.Nonempty:=by
   by_contra au;rw [Fm] at au;rw [au,GS,Gp] at aL;obtain ⟨x,hx⟩:=f6;rw [←aL] at hx;exact hx
  obtain ⟨S',ad,L,gy,aa,ai,an,aM,hL_range⟩:=
   L5 SC jU (aL.symm ▸ cF)
  obtain ⟨VC,_,hVCext,hVChull⟩:=L4 S';let φ:E 3 ->E 4:=fun y=>ad+L y
  have ag:Fe φ:=fun bJ bK h=>L.injective (Hg h)
  have sS:(0:E 3)∈Fq (U O (W VC)):=hVChull.symm ▸ gy;have eY:EU O (U O (W VC))=(VC:R (E 3)):=by
   rw [hVChull];exact hVCext.symm
  have er:φ '' (VC:R (E 3))=(SC:R (E 4)):=by
   rw [←eY,←aM,hVChull,aa,aL,LA bE,af];ext x;simp [SC]
  let fr:VC ->V:=fun a=>⟨φ a.1,(ES.mp (Fj.mp (er ▸ Fo φ a.2))).1⟩
  have BO:∀ a:VC,(fr a).1∈C:=fun a=>
   (ES.mp (Fj.mp (er ▸ Fo φ a.2))).2
  let eu:{F':R (E 3)//F'.Nonempty∧E5 O (U O (W VC)) F'∧X F'=2}→
    {F:R (E 4)//F.Nonempty∧E5 O (U O (W V)) F∧X F=2}:=fun F'=>
   ⟨φ '' F'.1,F'.2.1.image φ,
    Lh V bE (aL ▸ (ai F'.1 (hVChull ▸ F'.2.2.1.subset)).mp (hVChull ▸ F'.2.2.1)),
    (an F'.1).trans F'.2.2.2⟩
  have fB:∀ F':{F':R (E 3)//F'.Nonempty∧E5 O (U O (W VC)) F'∧X F'=2},
    ∃ a∈VC,φ a=(az (eu F')).1:=fun F'=>by
   have h1:(az (eu F')).1∈φ '' F'.1:=bx (eu F');have h2:(az (eu F')).1∈C:=by
    obtain ⟨y,hy,hy_eq⟩:=h1;rw [←hy_eq,←aL,←aa,←hVChull];exact Fo φ (F'.2.2.1.subset hy)
   have aj:(az (eu F')).1∈φ '' (VC:R (E 3)):=
    er.symm ▸ Fj.mpr (ES.mpr ⟨(az (eu F')).2,h2⟩)
   exact aj
  let ij:{F':R (E 3)//F'.Nonempty∧E5 O (U O (W VC)) F'∧X F'=2} ->VC:=fun F'=>
   ⟨(fB F').choose,(fB F').choose_spec.1⟩
  have ip:∀ F',φ (ij F').1=(az (eu F')).1:=fun F'=>
   (fB F').choose_spec.2
  have tI:∀ F',(ij F').1∈F'.1:=fun F'=>by
   have aj:φ (ij F').1∈φ '' F'.1:=(ip F').symm ▸ bx (eu F');obtain ⟨y,hy,hy_eq⟩:=aj;exact (ag hy_eq) ▸ hy
  let bq:E 4→ₗ[O] E 3:=LinearMap.adjoint L.toLinearMap;have a7:∀ (z:E 3) (x:E 4),N O z (bq x)=N O (L z) x:=fun z x=>
   K2 L.toLinearMap z x
  let b9:E 3→ᵃ[O] E 4:=⟨φ,L.toLinearMap,fun _ _=>by simp only [φ,Ic,Ge,GH];abel⟩
  let uC:VC ->E 3:=fun a=>bq (u (fr a))
  have ug:IsFlex Fc (fanTriGraph VC ij) uC:=by
   intro a₁ a₂ aQ;have xH:fr a₁≠fr a₂:=fun h=>aQ.1 (EW (ag (E8 Fc h)))
   have wU:(fanTriGraph4 V az).Adj (fr a₁) (fr a₂):=by
    refine ⟨xH, ?_⟩;rcases aQ.2 with he | ⟨F',ha₁,ha₂,r9⟩
    ·left;refine ⟨xH, ?_⟩
     have lM:φ '' U O ({a₁.1,a₂.1}:R (E 3))=U O ({(fr a₁).1,(fr a₂).1}:R (E 4)):=by
      change b9 '' U O _=_;rw [b9.image_convexHull];congr 1;ext z;simp [b9,fr,eq_comm]
     rw [←lM];refine Lh V bE ?_;rw [←aL];exact (ai _ (hVChull ▸ he.2.subset)).mp (hVChull ▸ he.2)
    ·right
     have mb:fr (ij F')=az (eu F'):=EW (ip F');refine ⟨eu F',Fo φ ha₁,Fo φ ha₂, ?_⟩;rcases r9 with rfl | rfl
     ·exact FI mb
     ·exact FE mb
   rw [show uC a₁-uC a₂=bq (u (fr a₁)-u (fr a₂)) from by simp [uC,GC],a7]
   have bA:L (a₁.1-a₂.1)=(fr a₁).1-(fr a₂).1:=by simp [fr,φ,GC]
   rw [bA];exact oZ (fr a₁) (fr a₂) wU
  obtain ⟨A',b',hA'skew,huC⟩:=p20 VC sS eY ij tI uC ug;let B:E 4→ₗ[O] E 4:=L.toLinearMap.comp (A'.comp bq);refine ⟨B, ?_, ?_⟩
  ·intro x y sI v6
   have lE:∃ a:VC,fr a=x:=by
    have vu:x.1∈(SC:R (E 4)):=Fj.mpr (ES.mpr ⟨x.2,sI⟩);obtain ⟨a,ha,jY⟩:=er ▸ vu;exact ⟨⟨a,ha⟩,EW jY⟩
   have nC:∃ b:VC,fr b=y:=by
    have vy:y.1∈(SC:R (E 4)):=Fj.mpr (ES.mpr ⟨y.2,v6⟩);obtain ⟨b,hb,hb_eq⟩:=er ▸ vy;exact ⟨⟨b,hb⟩,EW hb_eq⟩
   obtain ⟨a,rfl⟩:=lE;obtain ⟨b,rfl⟩:=nC;have bA:(fr a).1-(fr b).1=L (a.1-b.1):=by simp [fr,φ,GC]
   rw [bA,←a7,GC];change N O (a.1-b.1) (uC a-uC b)=0;rw [huC a,huC b,show A' a.1+b'-(A' b.1+b')=A' (a.1-b.1) from by rw [GC];abel]
   have Ej:=hA'skew (a.1-b.1) (a.1-b.1);conv_rhs at Ej=>rw [Fk]
   linarith
  ·intro x y sI v6 z zI
   have qc:z∈Gk L.toLinearMap:=by rw [hL_range,aL];exact zI
   obtain ⟨w,rfl⟩:=qc;have lE:∃ a:VC,fr a=x:=by
    have vu:x.1∈(SC:R (E 4)):=Fj.mpr (ES.mpr ⟨x.2,sI⟩);obtain ⟨a,ha,jY⟩:=er ▸ vu;exact ⟨⟨a,ha⟩,EW jY⟩
   have nC:∃ b:VC,fr b=y:=by
    have vy:y.1∈(SC:R (E 4)):=Fj.mpr (ES.mpr ⟨y.2,v6⟩);obtain ⟨b,hb,hb_eq⟩:=er ▸ vy;exact ⟨⟨b,hb⟩,EW hb_eq⟩
   obtain ⟨a,rfl⟩:=lE;obtain ⟨b,rfl⟩:=nC;have bA:(fr a).1-(fr b).1=L (a.1-b.1):=by simp [fr,φ,GC]
   have ge:∀ t:E 3,bq (L t)=t:=fun t=>by
    apply Kc O;intro s;rw [a7,L.inner_map_map]
   change N O (L w) (u (fr a)-u (fr b))=_;rw [←a7,GC];change N O w (uC a-uC b)=_;rw [huC a,huC b,show A' a.1+b'-(A' b.1+b')=A' (a.1-b.1) from by rw [GC];abel]
   simp only [B,J4,GH,bA,ge,L.inner_map_map]
 have i9:∀ C:R (E 4),C.Nonempty ->E5 O (U O (W V)) C ->X C=3→
   ∀ x y:V,x.1∈C ->y.1∈C ->N O (x.1-y.1) (u x-u y)=0:=fun C h1 h2 h3=>
  (fa C h1 h2 h3).choose_spec.1
 have e4:=fun v:V=>cone_lemma_four p20 V h0 af u i9 v
 let Av:V ->(E 4→ₗ[O] E 4):=fun v=>(e4 v).choose
 have gA:∀ v x y,N O x (Av v y)= -N O (Av v x) y:=fun v=>(e4 v).choose_spec.1
 have iN:∀ v w,(L6 V).Adj v w ->u w-u v=Av v (w.1-v.1):=fun v=>(e4 v).choose_spec.2
 have lz:∀ (C:R (E 4)),C.Nonempty ->E5 O (U O (W V)) C ->X C=3→
   ∀ v:V,v.1∈C→
    E2 O {z:E 4 | ∃ w:V,(L6 V).Adj v w∧w.1∈C∧z=w.1-v.1}=Fg O C:=by
  intro C f6 bE cF v fv;let SC:M (E 4):=V.filter (·∈C)
  have aL:U O (W SC)=C:=by
   have hc:(SC:R (E 4))=(V:R (E 4))∩C:=by ext x;simp [SC]
   rw [hc];exact (Lf V bE).symm
  obtain ⟨S',ad,L,gy,aa,ai,an,aM,hL_range⟩:=
   L5 SC ⟨v.1,ES.mpr ⟨v.2,fv⟩⟩ (aL.symm ▸ cF)
  obtain ⟨VC,_,hVCext,hVChull⟩:=L4 S';let φ:E 3 ->E 4:=fun y=>ad+L y
  have ag:Fe φ:=fun bJ bK h=>L.injective (Hg h)
  have sS:(0:E 3)∈Fq (U O (W VC)):=hVChull.symm ▸ gy;have eY:EU O (U O (W VC))=(VC:R (E 3)):=by
   rw [hVChull];exact hVCext.symm
  have er:φ '' (VC:R (E 3))=(SC:R (E 4)):=by
   rw [←eY,←aM,hVChull,aa,aL,LA bE,af];ext x;simp [SC]
  obtain ⟨v',hv'VC,hv'_eq⟩:=er ▸ (show v.1∈(SC:R (E 4)) from Fj.mpr (ES.mpr ⟨v.2,fv⟩));obtain ⟨mv,Vv,ba,L₁,aK,_,hx₁_Hv,dA,_,cA,_,_,_,bY,_,_,_,_⟩:=
   geometric_vertex_figure (by omega) VC sS eY ⟨v',hv'VC⟩
  let qs:R (E 4):={z:E 4 | ∃ w:V,(L6 V).Adj v w∧w.1∈C∧z=w.1-v.1}
  apply HC
  ·rw [FZ];rintro _ ⟨w,_,vn,rfl⟩
   simpa [Gr] using FG O vn fv
  ·
   suffices b4:Gk L.toLinearMap<=E2 O qs by
    have h1:3<=Fl O (E2 O qs):=by
     calc
      3=Fl O (E 3):=Fi.symm
      _=Fl O (Gk L.toLinearMap):=(Hh L.injective).symm
      _<=Fl O (E2 O qs):=G7 b4
    have h2:Fl O (E2 O qs)<=3:=by
     rw [←cF];exact G7 (by
      rw [FZ];rintro _ ⟨w,_,vn,rfl⟩;simpa [Gr] using FG O vn fv)
    have h3:Fl O (Fg O C)=3:=cF;dsimp only [qs] at h1 h2;omega
   let b9:E 3→ᵃ[O] E 4:=⟨φ,L.toLinearMap,fun _ _=>by simp only [φ,Ic,Ge,GH];abel⟩
   have oq:∀ a∈Vv,L (ba+L₁ a-v')∈E2 O qs:=fun a ha=>by
    obtain ⟨w',hvw',hqw'⟩:=bY a ha;have yx:φ w'.1∈(SC:R (E 4)):=er ▸ Fo φ w'.2;let w:V:=⟨φ w'.1,(ES.mp (Fj.mp yx)).1⟩;have vn:w.1∈C:=(ES.mp (Fj.mp yx)).2;have nL:(L6 V).Adj v w:=by
     have ar:v≠w:=fun h=>hvw'.1 (EW (ag (hv'_eq.trans (E8 Fc h))))
     refine ⟨ar, ?_⟩;have lM:φ '' U O ({v',w'.1}:R (E 3))=U O ({v.1,w.1}:R (E 4)):=by
      change b9 '' U O _=_;rw [b9.image_convexHull];congr 1;ext z;simp [b9,hv'_eq,w,eq_comm]
     rw [←lM];refine Lh V bE ?_;rw [←aL];exact (ai _ (hVChull ▸ hvw'.2.subset)).mp (hVChull ▸ hvw'.2)
    have b6:=aK w' hvw'.1.symm;have h1:ba+L₁ a-v'=(N O mv (w'.1-v'))⁻¹•(w'.1-v'):=by
     have x6:v'+(N O mv (w'.1-v'))⁻¹•(w'.1-v')=ba+L₁ a:=hqw';rw [←x6];abel
    have h2:L (w'.1-v')=w.1-v.1:=by simp [w,←hv'_eq,φ,GC]
    rw [h1,FC,h2];exact F1 _ _ (Gm ⟨w,nL,vn,rfl⟩)
   have gI:∀ z∈U O (W Vv),L (ba+L₁ z-v')∈E2 O qs:=fun z hz=>by
    rw [FQ] at hz;obtain ⟨c,_,jF,rfl⟩:=hz;rw [Iw,jF,inv_one,Gw,HJ];simp only [Ke];have h1:ba+∑a∈Vv,L₁ (c a•a)-v'=∑a∈Vv,c a•(ba+L₁ a-v'):=by
     simp only [HU,Ik,Gj,FF,←HT,jF,Gw,FC]
    rw [h1,HJ];exact ET.sum_mem _ fun a ha=>by rw [FC];exact F1 _ _ (oq a ha)
   have iH:L (ba-v')∈E2 O qs:=by
    simpa using gI 0 (FD dA)
   have mW:∀ y:E 2,L (L₁ y)∈E2 O qs:=fun y=>by
    obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp dA);by_cases kE:y=0
    ·rw [kE,Kh,Kh];exact GX _
    ·have CV:0<‖y‖:=norm_pos_iff.mpr kE
     let ε:=r/(2*‖y‖);have lK:0<ε:=by positivity
     have aj:=gI (ε•y) (hball (by
      rw [F9,FW,He,FT (by positivity)]
      have:ε*‖y‖=r/2:=by dsimp only [ε];field_simp
      linarith))
     have ax:L (L₁ (ε•y))=L (ba+L₁ (ε•y)-v')-L (ba-v'):=by
      rw [←GC];congr 1;abel
     have yF:L (L₁ (ε•y))∈E2 O qs:=ax ▸ Ia _ aj iH;rw [FC,FC] at yF;have:L (L₁ y)=ε⁻¹•(ε•L (L₁ y)):=by rw [Gy,inv_mul_cancel₀ (FR lK),Gw]
     rw [this];exact F1 _ _ yF
   have yo:E2 O ({ba-v'}:R (E 3)) ⊔ Gk L₁.toLinearMap=⊤:=by
    apply Jg;have e7:E2 O ({ba-v'}:R (E 3)) ⊓ Gk L₁.toLinearMap=⊥:=by
     rw [eq_bot_iff];rintro z ⟨hz1,hz2⟩;change z∈E2 O ({ba-v'}:R (E 3)) at hz1;rw [G8] at hz1;obtain ⟨c,rfl⟩:=hz1;obtain ⟨y,hy⟩:=hz2;have jx:N O mv (L₁ y)=0:=by
      obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp dA);by_cases kE:y=0
      ·simp [kE]
      ·have CV:0<‖y‖:=norm_pos_iff.mpr kE
       let ε:=r/(2*‖y‖);have lK:0<ε:=by positivity
       have hm:ba+L₁ (ε•y)∈U O (W VC)∩{z | N O mv (z-v')=1}:=
        cA ▸ Fo _ (hball (by
         rw [F9,FW,He,FT (by positivity)]
         have:ε*‖y‖=r/2:=by dsimp only [ε];field_simp
         linarith))
       have h1:N O mv (ba+L₁ (ε•y)-v')=1:=hm.2;have h2:ba+L₁ (ε•y)-v'=(ba-v')+ε•L₁ y:=by rw [FC];abel
       rw [h2,FX,hx₁_Hv,F6] at h1;have:ε*N O mv (L₁ y)=0:=by linarith
       exact (mul_eq_zero.mp this).resolve_left (FR lK)
     have lW:N O mv (c•(ba-v'))=0:=by rw [←hy];exact jx
     rw [F6,hx₁_Hv,HP] at lW;simp [lW]
    have a4:ba-v'≠0:=fun h=>by have:=hx₁_Hv;rw [h,Hw] at this;norm_num at this
    have nj:=HG (E2 O ({ba-v'}:R (E 3))) (Gk L₁.toLinearMap);rw [e7,Hd,GZ,FP a4,Hh L₁.injective,
     Fi] at nj
    rw [Fi];omega
   rintro _ ⟨t,rfl⟩;have ht:t∈E2 O ({ba-v'}:R (E 3)) ⊔ Gk L₁.toLinearMap:=yo ▸ KJ;obtain ⟨cV,ht₁,b8,ht₂,rfl⟩:=ET.mem_sup.mp ht;rw [G8] at ht₁;obtain ⟨c,rfl⟩:=ht₁;obtain ⟨y,rfl⟩:=ht₂;rw [Ge,FC];exact KI _ (F1 _ _ iH) (mW y)
 have lb:∀ v₁ v₂:V,(L6 V).Adj v₁ v₂ ->Av v₁=Av v₂:=by
  intro v₁ v₂ aQ;let A:E 4→ₗ[O] E 4:=Av v₁-Av v₂
  suffices hA0:A=0 by exact sub_eq_zero.mp hA0
  have kJ:∀ x y:E 4,N O x (A y)= -N O (A x) y:=fun x y=>by
   simp only [A,Kp,F8,HM,gA v₁ x y,gA v₂ x y];ring
  let e0:E 4:=v₂.1-v₁.1;have rb:e0≠0:=sub_ne_zero.mpr (fun h=>aQ.1 (EW h.symm))
  have z3:A e0=0:=by
   have h1:=iN v₁ v₂ aQ;have h2:=iN v₂ v₁ aQ.symm;change Av v₁ (v₂.1-v₁.1)-Av v₂ (v₂.1-v₁.1)=0;rw [←h1,show v₂.1-v₁.1= -(v₁.1-v₂.1) from by abel,map_neg,←h2];abel
  let mQ:R (E 4):=U O ({v₁.1,v₂.1}:R (E 4));have it:mQ.Nonempty:=⟨v₁.1,EV O _ (FL _ _)⟩;have fH:E5 O (U O (W V)) mQ:=aQ.2;have dO:X mQ=1:=by
   unfold X;rw [←FB,Gt,FB,H6];exact FP (sub_ne_zero.mpr (fun h=>aQ.1 (EW h)))
  have cu:mQ≠U O (W V):=fun h=>by
   have:=p34 V h0;rw [h,this] at dO;omega
  let bN:=Lu (U O (W V)) mQ;obtain ⟨hFs_ne,hFs_exp,_⟩:=Lv V h0 it fH cu;have qL:X bN=2:=by
   have:=Lx V h0 it fH cu;dsimp only [bN];omega
  let nN:R (E 4):=EU O bN;have qQ:∀ n∈nN,N O n e0=0:=fun n hn=>by
   have nl:n∈bN:=Kd hn;have h1:N O n v₁.1=1:=nl.2 v₁.1 (EV O _ (FL _ _));have h2:N O n v₂.1=1:=nl.2 v₂.1 (EV O _ (FM _ rfl));dsimp only [e0];rw [F8,h2,h1,G5]
  have gf:E2 O nN=(E2 O ({e0}:R (E 4)))ᗮ:=by
   let Sp:M (E 4):=(Lq V).toFinset;have bk:U O (W Sp)=Ln (U O (W V)):=by
    simpa [Sp] using (Lr V h0).symm
   have n5:U O nN=bN:=by
    have ax:=Lf Sp (bk.symm ▸ hFs_exp);have bO:IJ bN:=by
     dsimp only [bN];rw [ax];exact (R.Finite.inter_of_left Sp.finite_toSet _).isCompact_convexHull (𝕜:=O)
    have bP:IA O bN:=by
     dsimp only [bN];rw [ax];exact FU O _
    have jd:=GV bO bP;have wA:nN.Finite:=by
     have:nN⊆EU O (Ln (U O (W V))):=by
      dsimp only [nN,bN];rw [LA hFs_exp];exact H5
     exact (Lq V).subset this
    rwa [(wA.isCompact_convexHull (𝕜:=O)).isClosed.closure_eq] at jd
   have g6:E2 O nN=E2 O bN:=by
    apply le_antisymm (Kq Kd);have b4:bN⊆(E2 O nN:R (E 4)):=by
     have h1:U O nN⊆(E2 O nN:R (E 4)):=
      Ii Gm (E2 O nN).convex
     exact fun x hx=>h1 (n5.symm ▸ hx)
    exact FZ.mpr b4
   rw [g6];apply HC
   ·rw [FZ];intro a ha
    change a∈(E2 O ({e0}:R (E 4)))ᗮ;rw [Fh,Fk];have h1:N O a v₁.1=1:=ha.2 v₁.1 (EV O _ (FL _ _));have h2:N O a v₂.1=1:=ha.2 v₂.1 (EV O _ (FM _ rfl));dsimp only [e0];rw [F8,h2,h1,G5]
   ·obtain ⟨a6,iq⟩:=hFs_ne
    have kq:E2 O bN=Fg O bN ⊔ E2 O ({a6}:R (E 4)):=by
     apply le_antisymm
     ·rw [FZ];intro x hx
      have h1:x-a6∈Fg O bN:=by simpa [Gr] using FG O hx iq
      have:x=(x-a6)+a6:=by abel
      rw [this];exact JY h1 (Gm rfl)
     ·refine sup_le ?_ (Kq (FA.mpr iq))
      rw [Hb,FZ];rintro _ ⟨x,hx,y,hy,rfl⟩;exact Ia _ (Gm hx) (Gm hy)
    have e7:Fg O bN ⊓ E2 O ({a6}:R (E 4))=⊥:=by
     rw [eq_bot_iff];rintro z ⟨hz1,hz2⟩;change z∈E2 O ({a6}:R (E 4)) at hz2;rw [G8] at hz2;obtain ⟨c,rfl⟩:=hz2;have ce:Fg O bN<=(E2 O ({v₁.1}:R (E 4)))ᗮ:=by
      rw [Hb,FZ];rintro _ ⟨x,hx,y,hy,rfl⟩;change x -ᵥ y∈(E2 O ({v₁.1}:R (E 4)))ᗮ;rw [Fh,Fk,Gr,HM,
       hx.2 v₁.1 (EV O _ (FL _ _)),
       hy.2 v₁.1 (EV O _ (FL _ _)),G5]
     have lW:N O v₁.1 (c•a6)=0:=Fh.mp (ce hz1);rw [F6,Fk,iq.2 v₁.1 (EV O _ (FL _ _)),HP] at lW;simp [lW]
    have m0:a6≠0:=fun h=>by
     have:=iq.2 v₁.1 (EV O _ (FL _ _));rw [h,JU] at this;norm_num at this
    have nj:=HG (Fg O bN) (E2 O ({a6}:R (E 4)));rw [←kq,e7,Hd,GZ,FP m0] at nj;have nn:=GO (E2 O ({e0}:R (E 4)));rw [FP rb,Fi] at nn;have De:Fl O (Fg O bN)=2:=qL;omega
  have cZ:∀ n∈nN,∀ x y:E 4,N O n x=0 ->N O n y=0 ->N O x (A y)=0:=by
   intro n hn x y ii jI;let Sp:M (E 4):=(Lq V).toFinset;have bk:U O (W Sp)=Ln (U O (W V)):=by
    simpa [Sp] using (Lr V h0).symm
   have jE:(0:E 4)∈Fq (U O (W Sp)):=bk.symm ▸ Lp V;have uz:n∈EU O (U O (W Sp)):=by
    have DX:n∈EU O (Lu (U O (W V)) mQ):=hn;rw [bk];exact (LA hFs_exp ▸ DX).1
   have pk:E5 O (U O (W Sp)) {n}:=
    Lz Sp uz
   have iw:({n}:R (E 4))≠U O (W Sp):=fun h=>by
    have h1:=p34 Sp jE;have h2:X ({n}:R (E 4))=0:=by unfold X;rw [GG,Hd]
    rw [h,h1] at h2;omega
   obtain ⟨f6,hCexp_p,_⟩:=Lv Sp jE (Fs n) pk iw;have np:Ln (U O (W Sp))=U O (W V):=by
    rw [bk];exact Ls V h0
   let C:=Lu (U O (W Sp)) {n};have bE:E5 O (U O (W V)) C:=np ▸ hCexp_p;have cF:X C=3:=by
    have h1:=Lx Sp jE (Fs n) pk iw;have h2:X ({n}:R (E 4))=0:=by unfold X;rw [GG,Hd]
    dsimp only [C];omega
   have nl:n∈bN:=Kd hn;have vl:v₁.1∈C:=⟨np.symm ▸ EV O _ v₁.2,fun z hz=>by
    rw [Fu.mp hz,Fk];exact nl.2 v₁.1 (EV O _ (FL _ _))⟩
   have vm:v₂.1∈C:=⟨np.symm ▸ EV O _ v₂.2,fun z hz=>by
    rw [Fu.mp hz,Fk];exact nl.2 v₂.1 (EV O _ (FM _ rfl))⟩
   have uB:n≠0:=fun h=>by
    have:=nl.2 v₁.1 (EV O _ (FL _ _));rw [h,JU] at this;norm_num at this
   have on:Fg O C=(E2 O ({n}:R (E 4)))ᗮ:=by
    apply HC
    ·rw [Hb,FZ];rintro _ ⟨a,ha,b,hb,rfl⟩
     change a -ᵥ b∈(E2 O ({n}:R (E 4)))ᗮ;rw [Fh,Gr,F8,
      Fk a n,ha.2 n rfl,Fk b n,hb.2 n rfl,G5]
    ·have ce:=GO (E2 O ({n}:R (E 4)))
     rw [FP uB,Fi] at ce;change X C=_;omega
   have sI:x∈Fg O C:=on.symm ▸ Fh.mpr ii;have v6:y∈Fg O C:=on.symm ▸ Fh.mpr jI;obtain ⟨B,_,hB_eq⟩:=fa C f6 bE cF;have gY:∀ v:V,v.1∈C ->∀ z∈Fg O C,N O x (Av v z)=N O x (B z):=by
    intro v fv z hz;rw [←lz C f6 bE cF v fv] at hz
    induction hz using IW with
    | mem _ aj=>
     obtain ⟨w,nL,vn,rfl⟩:=aj;rw [←iN v w nL];exact hB_eq w v vn fv x sI
    | zero=>simp
    | add a b _ _ iha ihb=>simp only [Ge,FX,iha,ihb]
    | smul r a _ iha=>simp only [FC,F6,iha]
   change N O x (Av v₁ y-Av v₂ y)=0;rw [F8,gY v₁ vl y v6,gY v₂ vm y v6,G5]
  exact skew_four_eq_zero_of_planes kJ rb z3 qQ gf cZ
 have w1:=one_skeleton_connected (by omega) V h0 af
 have jW:Ih V:=by
  by_contra h;rw [not_nonempty_iff] at h;have Al:V=∅:=M.eq_empty_iff_forall_notMem.mpr fun x hx=>h.false ⟨x,hx⟩
  have:=FD h0;simp [Al] at this
 obtain ⟨v₀⟩:=jW;let ev:=Av v₀;let wb:=u v₀-ev v₀.1;have gQ:∀ v:V,Av v=ev∧u v-ev v.1=wb:=fun v=>by
  obtain ⟨walk⟩:=w1 v v₀
  induction walk with
  | nil=>exact ⟨rfl,rfl⟩
  | @cons a b c aQ _ ih=>
   have z0:Av a=Av b:=lb a b aQ;have Co:Av a=ev:=z0.trans ih.1;have sx:=iN a b aQ;rw [Co,GC] at sx;refine ⟨Co, ?_⟩;have bA:u a-ev a.1=u b-ev b.1:=by
    have:(u b-u a)-(ev b.1-ev a.1)=0:=sub_eq_zero.mpr sx;have h2:(u b-ev b.1)-(u a-ev a.1)=(u b-u a)-(ev b.1-ev a.1):=by abel
    exact (sub_eq_zero.mp (h2.trans this)).symm
   exact bA.trans ih.2
 refine ⟨ev,wb,gA v₀,fun v=> ?_⟩
 have h:=(gQ v).2;have:u v=ev v.1+(u v-ev v.1):=by abel
 rw [this,h]
private lemma p51 {n:Y} (V:M (E n))
  (af:EU O (U O (W V))=(V:R (E n)))
  [E6 (LZ V)]:L1 V 0=FJ V:=by
 unfold L1;rw [II];refine GJ
  (fun A hA=>((LC A.2.1).mp (ES.mp hA).2).choose)
  (fun A hA=>by
   have bR:=((LC A.2.1).mp (ES.mp hA).2).choose_spec
   set x:=((LC A.2.1).mp (ES.mp hA).2).choose
   have:=LA A.2.2;rw [bR,GP] at this;have aj:x∈EU O (U O (W V)):=(R.ext_iff.mp this x |>.mp rfl).1
   rw [af] at aj;exact Fj.mp aj)
  (fun A₁ hA₁ ib hA₂ aq=>by
   have h1:=((LC A₁.2.1).mp (ES.mp hA₁).2).choose_spec;have h2:=((LC ib.2.1).mp (ES.mp hA₂).2).choose_spec;exact EW (by rw [h1,h2,aq]))
  (fun x hx=>by
   let Ax:LZ V:=⟨{x},Fs x,Lz V (af.symm ▸ hx)⟩;have wj:Ax∈E4.filter (fun A:LZ V=>X A.1=0):=
    ES.mpr ⟨EY _,by unfold X;rw [GG,Hd]⟩
   refine ⟨Ax,wj, ?_⟩;have bR:=((LC Ax.2.1).mp (ES.mp wj).2).choose_spec;exact (R.singleton_eq_singleton_iff.mp bR).symm)
include p20 in
theorem g2_nonneg_four_polytope (S:M (E 4))
  (h0:(0:E 4)∈Fq (U O (W S)))
  [E6 (LZ S)]:
  4*(L1 S 0:Z)-10<=(L1 S 1:Z)+(L3 S 0 2:Z)-3*(L1 S 2:Z):=by
 obtain ⟨V,_,af,hVhull⟩:=L4 S;have yP:(0:E 4)∈Fq (U O (W V)):=hVhull.symm ▸ h0;have kS:EU O (U O (W V))=(V:R (E 4)):=by
  rw [hVhull];exact af.symm
 let:E6 (LZ V):=@FO _ (Lk V);let eF:LZ S≃LZ V:=
  {toFun:=fun F=>⟨F.1,F.2.1,by rw [hVhull];exact F.2.2⟩
   invFun:=fun F=>⟨F.1,F.2.1,by rw [←hVhull];exact F.2.2⟩
   left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
 have iu:∀ k,L1 S k=L1 V k:=fun k=>by
  unfold L1;exact GJ (fun F _=>eF F)
   (fun F hF=>ES.mpr ⟨EY _,(ES.mp hF).2⟩)
   (fun _ _ _ _ h=>eF.injective h)
   (fun G hG=>⟨eF.symm G,ES.mpr ⟨EY _,(ES.mp hG).2⟩,eF.apply_symm_apply G⟩)
 have ue:L3 S 0 2=L3 V 0 2:=by
  unfold L3 L2;refine J1 (fun F _=>eF F)
   (fun F hF=>ES.mpr ⟨EY _,(ES.mp hF).2⟩)
   (fun _ _ _ _ h=>eF.injective h)
   (fun G hG=>⟨eF.symm G,ES.mpr ⟨EY _,(ES.mp hG).2⟩,eF.apply_symm_apply G⟩)
   (fun F _=>GJ (fun A _=>eF A)
    (fun A hA=>ES.mpr ⟨EY _,(ES.mp hA).2⟩)
    (fun _ _ _ _ h=>eF.injective h)
    (fun B hB=>⟨eF.symm B,ES.mpr ⟨EY _,(ES.mp hB).2⟩,eF.apply_symm_apply B⟩))
 have oX:=p51 V kS;have dL:∀ F:{F:R (E 4)//F.Nonempty∧E5 O (U O (W V)) F∧X F=2},
   ∃ a:V,a.1∈F.1:=fun F=>by
  have ax:=Lf V F.2.2.1;by_contra cM;push Not at cM;have au:(V:R (E 4))∩F.1=∅:=R.eq_empty_iff_forall_notMem.mpr fun x ⟨mH,du⟩=>
   cM ⟨x,mH⟩ du
  rw [au,Gp] at ax;obtain ⟨x,hx⟩:=F.2.1;rw [ax] at hx;exact hx
 let az:{F:R (E 4)//F.Nonempty∧E5 O (U O (W V)) F∧X F=2} ->V:=
  fun F=>(dL F).choose
 have bx:∀ F,(az F).1∈F.1:=fun F=>(dL F).choose_spec
 have bM:=rigidity_edge_bound_four (p:=Fc) (G:=fanTriGraph4 V az)
  (p133 p20 V yP kS az bx)
 have k6:=p80 V kS az bx;rw [iu 0,iu 1,iu 2,ue,oX];linarith
end
section
variable (p20:∀ (V:M (E 3))
  (Cm:(0:E 3)∈Fq (U O (W V)))
  (nP:EU O (U O (W V))=(V:R (E 3)))
  (az:{F:R (E 3)//F.Nonempty∧E5 O (U O (W V)) F∧X F=2} ->V)
  (nQ:∀ F,(az F).1∈F.1),
  ∀ u:V ->E 3,IsFlex Fc (fanTriGraph V az) u ->IsRigidMotion Fc u)
open scoped Classical
noncomputable def supCount {n:Y} (S:M (E n)) [E6 (LZ S)] (k:Y) (A:LZ S):Y:=
 (E4.filter fun B:LZ S=>X B.1=k∧A.1⊆B.1).card
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming supCount→L9
private lemma p141 {n:Y} (P:R (E n)):E5 O P P:=
 fun _=>⟨0,by ext x;simp⟩
private lemma p27 {n:Y} (a:E n):X ({a}:R (E n))=0:=by
 unfold X;rw [GG,Hd]
private lemma p23 {m:Y} (S:M (E m))
  (h0:(0:E m)∈Fq (U O (W S))):
  X (U O (W S))=m:=by
 let P:=U O (W S);apply le_antisymm
 ·calc X P<=Fl O (E m):=G4 _
   _=m:=Fi
 ·obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have dt:Fg O P=⊤:=by
   rw [IE];intro u _;by_cases hu:u=0
   ·rw [hu];exact GX _
   ·have v3:0<‖u‖:=norm_pos_iff.mpr hu
    let w:E m:=(r/(2*‖u‖))•u;have hw:w∈P:=hball (by
     rw [F9,FW,He,FT (by positivity)]
     have:r/(2*‖u‖)*‖u‖=r/2:=by field_simp
     linarith)
    have aj:w∈Fg O P:=by
     simpa [Gr] using FG O hw (FD h0)
    have:u=(2*‖u‖/r)•w:=by dsimp only [w];rw [Gy];field_simp;simp
    rw [this];exact F1 _ _ aj
  unfold X;rw [dt,Im,Fi]
private lemma p121 {m:Y} (S:M (E m))
  (h0:(0:E m)∈Fq (U O (W S)))
  {F:R (E m)} (aJ:F.Nonempty) (hF:E5 O (U O (W S)) F)
  (ws:F≠U O (W S)):X F< m:=by
 have:=Lx S h0 aJ hF ws;omega
private lemma p52 {n:Y} (S:M (E n)) [E6 (LZ S)] (j k:Y):
  L3 S j k=
   ((E4:M (LZ S)).filter fun A=>X A.1=j).sum (L9 S k):=by
 unfold L3 L2 L9;simp only [IY,H7];have h1:(∑B:LZ S,if X B.1=k then∑A:LZ S,if X A.1=j∧A.1⊆B.1 then 1 else 0 else 0)=
   ∑B:LZ S,∑A:LZ S,if X B.1=k∧X A.1=j∧A.1⊆B.1 then 1 else 0:=
  E0 rfl fun B _=>by by_cases h:X B.1=k<;>simp [h]
 have h2:(∑A:LZ S,if X A.1=j then∑B:LZ S,if X B.1=k∧A.1⊆B.1 then 1 else 0 else 0)=
   ∑A:LZ S,∑B:LZ S,if X B.1=k∧X A.1=j∧A.1⊆B.1 then 1 else 0:=
  E0 rfl fun A _=>by
   by_cases h:X A.1=j
   ·simp only [h,Jq];refine E0 rfl fun B _=>by split_ifs<;>tauto
   ·simp [h]
 rw [h1,h2,GB]
private lemma p42 {m:Y} (S:M (E m))
  (h0:(0:E m)∈Fq (U O (W S)))
  [E6 (LZ S)]:m+1<=L1 S 0:=by
 let P:=U O (W S);let cB:M (E m):=S.filter (·∈EU O P)
 have n3:(cB:R (E m))=EU O P:=by
  ext x;simp only [cB,Fj,ES];exact ⟨fun h=>h.2,fun h=>⟨Ga h,h⟩⟩
 have l3:P=U O (W cB):=by
  have bO:IJ P:=S.finite_toSet.isCompact_convexHull (𝕜:=O);have jd:=(GV bO (FU O _)).symm;rw [←n3,(cB.finite_toSet.isCompact_convexHull (𝕜:=O)).isClosed.closure_eq] at jd;exact jd
 have dB:X P=m:=p23 S h0;have z6:cB.Nonempty:=by
  by_contra au;rw [Fm] at au;have qF:(0:E m)∈P:=FD h0;rw [l3,au,GS,Gp] at qF;exact qF
 obtain ⟨v₀,hv₀⟩:=z6;have g7:Fg O P<=E2 O ((cB.erase v₀).image (fun v=>v-v₀):R (E m)):=by
  rw [show Fg O P=Fg O (cB:R (E m)) from by
   conv_lhs=>rw [l3]
   rw [←FB,Gt,FB]]
  rw [Hb,FZ];rintro _ ⟨x,hx,y,hy,rfl⟩;have aj:∀ z∈cB,z-v₀∈E2 O ((cB.erase v₀).image (fun v=>v-v₀):R (E m)):=fun z hz=>by
   by_cases yC:z=v₀
   ·subst yC;rw [G5];exact GX _
   ·exact Gm (Fj.mpr (Gi.mpr ⟨z,EX.mpr ⟨yC,hz⟩,rfl⟩))
  have aq:x -ᵥ y=(x-v₀)-(y-v₀):=by rw [Gr];abel
  dsimp only;rw [aq];exact Ia _ (aj x hx) (aj y hy)
 have mj:m<=(cB.erase v₀).card:=by
  calc
   m=X P:=dB.symm
   _<=Fl O (E2 O ((cB.erase v₀).image (fun v=>v-v₀):R (E m))):=G7 g7
   _<=((cB.erase v₀).image (fun v=>v-v₀)).card:=by
     have h:=finrank_span_le_card (R:=O) (((cB.erase v₀).image (fun v=>v-v₀):M (E m)):R (E m))
     have hc:(((cB.erase v₀).image (fun v=>v-v₀):M (E m)):R (E m)).toFinset=
       (cB.erase v₀).image (fun v=>v-v₀):=by ext x;simp [Kb]
     rwa [hc] at h
   _<=(cB.erase v₀).card:=M.card_image_le
 have s3:m+1<=cB.card:=by
  have aZ:=M.card_pos.mpr ⟨v₀,hv₀⟩;have:=M.card_erase_of_mem hv₀;omega
 have e3:cB.card<=L1 S 0:=by
  unfold L1;rw [←M.card_attach (s:=cB)];refine HS (fun x=>
   (⟨{x.1},Fs x.1,
    Lz S (ES.mp x.2).2⟩:LZ S))
   (fun x _=>Fj.mpr (ES.mpr ⟨EY _,p27 x.1⟩))
   (fun x _ y _ aq=>EW (R.singleton_eq_singleton_iff.mp (E8 Fc aq)))
 omega
private lemma p66 {n:Y} (S:M (E n)) [E6 (LZ S)]
  (e:LZ S) (oN:X e.1=1):L2 S 0 e=2:=by
 unfold L2;let Se:M (E n):=S.filter (·∈e.1)
 have ey:U O (W Se)=e.1:=by
  have hc:(Se:R (E n))=(S:R (E n))∩e.1:=by ext x;simp [Se]
  rw [hc];exact (Lf S e.2.2).symm
 obtain ⟨a,b,al,_,py,hae,hbe⟩:=LD Se (ey.symm ▸ oN);let Fa:LZ S:=⟨{a},Fs a,Lh S e.2.2 (ey ▸ hae)⟩;let Fb:LZ S:=⟨{b},Fs b,Lh S e.2.2 (ey ▸ hbe)⟩;have g5:E4.filter (fun A:LZ S=>X A.1=0∧A.1⊆e.1)={Fa,Fb}:=by
  ext A;simp only [ES,EY,true_and,GU,G3];constructor
  ·rintro ⟨hdA,yR⟩
   have wh:E5 O (U O (W Se)) A.1:=
    ey.symm ▸ Lj A.2.2 yR e.2.2.subset
   have n0:A.1≠U O (W Se):=fun h=>by rw [h,ey,oN] at hdA;omega
   rcases py A.1 A.2.1 wh n0 with h | h<;>[left;right]<;>exact EW h
  ·rintro (rfl | rfl)
   ·exact ⟨p27 a,ey ▸ hae.subset⟩
   ·exact ⟨p27 b,ey ▸ hbe.subset⟩
 rw [g5];exact IF (fun h=>al (R.singleton_eq_singleton_iff.mp (E8 Fc h)))
private lemma p67 {m:Y} (hm:2<=m) (S:M (E m))
  (h0:(0:E m)∈Fq (U O (W S)))
  (e:LZ S) (dO:X e.1=1):
  ∃ (Se:M (E (m-2)))
   (b2:{F:LZ S//e.1⊆F.1∧F.1≠e.1}≃o LZ Se),
   (0:E (m-2))∈Fq (U O (Se:R (E (m-2))))∧
   ∀ F,X (b2 F).1+2=X F.1.1:=by
 obtain ⟨k,rfl⟩:∃ k,m=k+2:=⟨m-2,by omega⟩
 let Sf:M (E (k+2)):=S.filter (·∈e.1)
 have kQ:U O (Sf:R (E (k+2)))=e.1:=by
  have hc:(Sf:R (E (k+2)))=(S:R (E (k+2)))∩e.1:=by ext x;simp [Sf]
  rw [hc];exact (Lf S e.2.2).symm
 obtain ⟨a,_,_,hext_e,_,_,_⟩:=LD Sf (kQ.symm ▸ dO);have kU:a∈EU O (U O (S:R (E (k+2)))):=
  (LA e.2.2 ▸ (kQ ▸ hext_e ▸ FL a _)).1
 have d7:a∈e.1:=(LA e.2.2 ▸ (kQ ▸ hext_e ▸ FL a _)).2;have e8:e.1≠{a}:=fun h=>by rw [h,p27] at dO;omega
 obtain ⟨Sa,iso1,sU,hdim1⟩:=LG (by omega) S h0 kU
 let ea:LZ Sa:=iso1 ⟨e,d7,e8⟩;have re:X ea.1=0:=by have h:=hdim1 ⟨e,d7,e8⟩;change X ea.1+1=X e.1 at h;omega
 obtain ⟨xe,pW⟩:=(LC ea.2.1).mp re;have rM:xe∈EU O (U O (Sa:R (E (k+2-1)))):=by
  have:=LA ea.2.2;rw [pW,GP] at this;exact (R.ext_iff.mp this xe |>.mp rfl).1
 obtain ⟨Se,iso2,h0e,hdim2⟩:=LG (by omega) Sa sU rM
 have bF:∀ F:{F:LZ S//e.1⊆F.1∧F.1≠e.1},
   a∈F.1.1∧F.1.1≠{a}:=fun F=>
  ⟨F.2.1 d7,fun h=>e8 (GQ (h ▸ F.2.1) (FA.mpr d7))⟩
 have gp:∀ F:{F:LZ S//e.1⊆F.1∧F.1≠e.1},
   xe∈(iso1 ⟨F.1,(bF F).1,(bF F).2⟩).1∧
   (iso1 ⟨F.1,(bF F).1,(bF F).2⟩).1≠{xe}:=fun F=>
  ⟨(iso1.monotone (show (⟨e,d7,e8⟩:{xX:LZ S//_})<=⟨F.1,(bF F).1,(bF F).2⟩ from F.2.1))
    (pW ▸ Fz xe),
  fun h=>F.2.2 (E8 (fun x=>x.1.1) (iso1.injective (EW (h.trans pW.symm))))⟩
 have mq:∀ H:LZ Se,
   e.1⊆(iso1.symm (iso2.symm H).1).1.1∧(iso1.symm (iso2.symm H).1).1.1≠e.1:=fun H=>
  ⟨by
    have h1:ea<=(iso2.symm H).1:=by show ea.1⊆_;rw [pW,FA];exact (iso2.symm H).2.1
    have h2:=iso1.symm.monotone h1;rwa [iso1.symm_apply_apply] at h2,
  fun h=>(iso2.symm H).2.2 (by
   have h1:iso1.symm (iso2.symm H).1=⟨e,d7,e8⟩:=EW (EW h);have h2:(iso2.symm H).1=ea:=by simpa [ea] using E8 iso1 h1
   exact (E8 Fc h2).trans pW)⟩
 let b2:{F:LZ S//e.1⊆F.1∧F.1≠e.1}≃o LZ Se:=
  {toFun:=fun F=>iso2 ⟨iso1 ⟨F.1,(bF F).1,(bF F).2⟩,(gp F).1,(gp F).2⟩
   invFun:=fun H=>⟨(iso1.symm (iso2.symm H).1).1,(mq H).1,(mq H).2⟩
   left_inv:=fun F=>EW (EW (by simp))
   right_inv:=fun H=>by dsimp only;simp only [iso1.apply_symm_apply];exact iso2.apply_symm_apply H
   map_rel_iff':=fun {bf bp}=>by
    change iso2 _<=iso2 _↔_;rw [iso2.le_iff_le];change iso1 _<=iso1 _↔_;rw [iso1.le_iff_le];rfl}
 refine ⟨Se,b2,h0e,fun F=> ?_⟩
 have h1:=hdim2 ⟨iso1 ⟨F.1,(bF F).1,(bF F).2⟩,(gp F).1,(gp F).2⟩;have h2:=hdim1 ⟨F.1,(bF F).1,(bF F).2⟩;change X (b2 F).1+1=X (iso1 ⟨F.1,(bF F).1,(bF F).2⟩).1 at h1;change X (iso1 ⟨F.1,(bF F).1,(bF F).2⟩).1+1=X F.1.1 at h2;omega
private lemma p30 {n:Y} (S:M (E n))
  {G:R (E n)} (cR:G.Nonempty) (hG:E5 O (U O (W S)) G):
  ∃ (SG:M (E n)) (e:LZ SG≃{F:LZ S//F.1⊆G}),
   SG.Nonempty∧U O (W SG)=G∧∀ F,(e F).1.1=F.1:=by
 let SG:M (E n):=S.filter (·∈G)
 have bg:U O (W SG)=G:=by
  have hc:(SG:R (E n))=(S:R (E n))∩G:=by ext x;simp [SG]
  rw [hc];exact (Lf S hG).symm
 have jV:SG.Nonempty:=by
  by_contra au;rw [Fm] at au;rw [au,GS,Gp] at bg;obtain ⟨x,hx⟩:=cR;rw [←bg] at hx;exact hx
 let e:LZ SG≃{F:LZ S//F.1⊆G}:=
  {toFun:=fun F=>⟨⟨F.1,F.2.1,Lh S hG (by rw [←bg];exact F.2.2)⟩,
    fun x hx=>bg ▸ F.2.2.subset hx⟩
   invFun:=fun F=>⟨F.1.1,F.1.2.1,by rw [bg];exact Lj F.1.2.2 F.2 hG.subset⟩
   left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
 exact ⟨SG,e,jV,bg,fun _=>rfl⟩
private lemma p24 {n:Y} (S:M (E n)) [E6 (LZ S)]
  (G:LZ S) (SG:M (E n)) [E6 (LZ SG)]
  (rZ:LZ SG≃{F:LZ S//F.1⊆G.1}) (bV:∀ F,(rZ F).1.1=F.1) (k:Y):
  L1 SG k=L2 S k G:=by
 unfold L1 L2;refine GJ (fun A _=>(rZ A).1) (fun A hA=> ?_)
  (fun _ _ _ _ h=>rZ.injective (EW h)) (fun B hB=> ?_)
 ·simp only [ES,EY,true_and] at hA ⊢
  exact ⟨by rw [bV];exact hA,(rZ A).2⟩
 ·obtain ⟨mh,hBG⟩:=(ES.mp hB).2
  refine ⟨rZ.symm ⟨B,hBG⟩, ?_,E8 Fc (rZ.apply_symm_apply ⟨B,hBG⟩)⟩;simp only [ES,EY,true_and];have:=bV (rZ.symm ⟨B,hBG⟩);rw [rZ.apply_symm_apply] at this;rw [←this];exact mh
private lemma p37 {m:Y} (S:M (E m))
  (h0:(0:E m)∈Fq (U O (W S))) [E6 (LZ S)]:
  (∑k∈KC m,(-1:Z)^k*(L1 S k:Z))+(-1:Z)^m=1:=by
 let P:=U O (W S);have b5:S.Nonempty:=by
  by_contra au;rw [Fm] at au;have:=FD h0;simp [au] at this
 have j8:=euler_poincare_polytope S b5;have dB:X P=m:=p23 S h0;let yO:LZ S:=⟨P,⟨0,FD h0⟩,p141 P⟩;have kl:(∑F:LZ S,(-1:Z)^(X F.1))=
   (∑k∈KC m,∑F∈E4.filter (fun F:LZ S=>X F.1=k),(-1:Z)^(X F.1))+(-1:Z)^m:=by
  rw [←J2 _ _ (EY yO),show X yO.1=m from dB];congr 1;rw [←M.sum_fiberwise_of_maps_to (g:=fun F:LZ S=>X F.1) (t:=KC m) (fun F hF=>by
   rw [M.mem_range];exact p121 S h0 F.2.1 F.2.2 (fun h=>(EX.mp hF).1 (EW h)))]
  refine E0 rfl fun k hk=>E0 ?_ (fun _ _=>rfl)
  ext F;simp only [ES,EX,EY,and_true,true_and];exact ⟨fun ⟨_,hd⟩=>hd,fun hd=>⟨fun aq=>by
   have h1:X F.1=m:=by rw [E8 Fc aq];exact dB
   exact KX (M.mem_range.mp hk) (by omega),hd⟩⟩
 rw [kl] at j8;have pN:∀ k∈KC m,
   (∑F∈E4.filter (fun F:LZ S=>X F.1=k),(-1:Z)^(X F.1))=(-1:Z)^k*(L1 S k:Z):=fun k _=>by
  calc
   _=∑_F∈E4.filter (fun F:LZ S=>X F.1=k),(-1:Z)^k:=
      E0 rfl fun F hF=>by rw [(ES.mp hF).2]
   _=(-1:Z)^k*(L1 S k:Z):=by simp [L1,Hs]
 rw [E0 rfl pN] at j8;exact j8
private lemma p41 {n:Y} (S:M (E n)) (b5:S.Nonempty)
  (bd:X (U O (W S))=2) [E6 (LZ S)]:
  L1 S 0=L1 S 1∧3<=L1 S 0:=by
 obtain ⟨S',φ,gy,_,ag,aa,ai,an,_⟩:=Ll S b5 bd;let:E6 (LZ S'):=@FO _ (Lk S');let eF:LZ S'≃LZ S:=
  {toFun:=fun F=>⟨φ '' F.1,F.2.1.image φ,(ai F.1 F.2.2.subset).mp F.2.2⟩
   invFun:=fun F=>⟨φ ⁻¹' F.1,by obtain ⟨x,hx⟩:=F.2.1;obtain ⟨y,_,rfl⟩:=aa.symm ▸ F.2.2.subset hx;exact ⟨y,hx⟩,
    (ai (φ ⁻¹' F.1) (fun y hy=>by obtain ⟨z,hz,hzy⟩:=aa.symm ▸ F.2.2.subset hy;exact (ag hzy) ▸ hz)).mpr
     (by rw [R.image_preimage_eq_iff.mpr fun x hx=>by obtain ⟨y,_,rfl⟩:=aa.symm ▸ F.2.2.subset hx;exact ⟨y,rfl⟩];exact F.2.2)⟩
   left_inv:=fun F=>EW (Jd F.1 ag)
   right_inv:=fun F=>EW (R.image_preimage_eq_iff.mpr fun x hx=>by
    obtain ⟨y,_,rfl⟩:=aa.symm ▸ F.2.2.subset hx;exact ⟨y,rfl⟩) }
 have fZ:∀ k,L1 S k=L1 S' k:=fun k=>by
  unfold L1;refine GJ (fun F _=>eF.symm F) (fun F hF=> ?_)
   (fun _ _ _ _ h=>eF.symm.injective h) (fun F' kK=>⟨eF F', ?_,eF.symm_apply_apply F'⟩)
  ·simp only [ES,EY,true_and] at hF ⊢
   have h1:=an (eF.symm F).1;change X (eF (eF.symm F)).1=_ at h1;rw [eF.apply_symm_apply,hF] at h1;exact h1.symm
  ·simp only [ES,EY,true_and] at kK ⊢;exact (an F'.1).trans kK
 have j8:=p37 S' gy;simp only [HF,It,KN,JR,show (-1:Z)^2=1 by norm_num] at j8
 have uj:=p42 S' gy;rw [fZ 0,fZ 1];exact ⟨by omega,uj⟩
private lemma p70 (S:M (E 3))
  (h0:(0:E 3)∈Fq (U O (W S))) [E6 (LZ S)]:
  L3 S 1 2=2*L1 S 1:=by
 rw [p52];have yp:∀ e∈E4.filter (fun A:LZ S=>X A.1=1),L9 S 2 e=2:=by
  intro e he;unfold L9;obtain ⟨ck,cl,hG12,hG1ne,hG1exp,hG1dim,ia,hG2ne,hG2exp,hG2dim,t6,huniq⟩:=
   diamond_codim_two (by omega) S h0 e.2.1 e.2.2 (ES.mp he).2
  let bf:LZ S:=⟨ck,hG1ne,hG1exp⟩;let bp:LZ S:=⟨cl,hG2ne,hG2exp⟩;have g5:E4.filter (fun B:LZ S=>X B.1=2∧e.1⊆B.1)={bf,bp}:=by
   ext B;simp only [ES,EY,true_and,GU,G3];constructor
   ·rintro ⟨mh,rc⟩
    have u4:e.1⊂B.1:=R.ssubset_iff_subset_ne.mpr ⟨rc,fun h=>by have:=(ES.mp he).2;rw [h,mh] at this;omega⟩
    have wl:B.1≠U O (W S):=fun h=>by have:=p23 S h0;rw [h,this] at mh;omega
    rcases huniq B.1 B.2.1 B.2.2 u4 wl with h | h<;>[left;right]<;>exact EW h
   ·rintro (rfl | rfl)<;>exact ⟨by assumption,by assumption⟩
  rw [g5];exact IF (fun h=>hG12 (E8 Fc h))
 rw [E0 rfl yp,Gd,Fr,Hs];rfl
private lemma p82 {n:Y} (S:M (E n))
  [E6 (LZ S)]:L3 S 0 2=L3 S 1 2:=by
 unfold L3;refine E0 rfl fun F hF=> ?_
 have hd:X F.1=2:=(ES.mp hF).2;obtain ⟨SF,eSF,b3,ak,hSF_val⟩:=p30 S F.2.1 F.2.2;let:E6 (LZ SF):=@FO _ (Lk SF);rw [←p24 S F SF eSF hSF_val 0,←p24 S F SF eSF hSF_val 1];exact (p41 SF b3 (ak.symm ▸ hd)).1
private lemma p135 (V:M (E 3))
  (h0:(0:E 3)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (az:{F:R (E 3)//F.Nonempty∧E5 O (U O (W V)) F∧X F=2} ->V)
  (bx:∀ F,(az F).1∈F.1):
  (fanTriGraph V az).edgeFinset.card=3*FJ V-6:=by
 let:E6 (LZ V):=@FO _ (Lk V);have bX:=p37 V h0;norm_num [HF] at bX;have s2:=p80 V af az bx;rw [p82,p70 V h0,Nat.cast_mul,
  Nat.cast_ofNat] at s2
 rw [p51 V af] at bX;omega
private lemma p213 (V:M (E 3))
  (h0:(0:E 3)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (v:V):
  ∃ (wW:M (E 2)) (z:{w:V//w≠v} ->E 2)
   (mv ad:E 3) (L:E 2→ₗᵢ[O] E 3),
   (0:E 2)∈Fq (U O (W wW))∧
   Fe z∧
   (∀ w,z w∈U O (W wW))∧
   (∀ y,N O mv (L y)=0)∧
   N O mv (ad-v.1)=1∧
   (∀ w:{w:V//w≠v},
    1< N O mv (w.1.1-v.1)∧
    ad+L (z w)=v.1+(N O mv (w.1.1-v.1))⁻¹•(w.1.1-v.1))∧
   ∀ F:R (E 3),v.1∈F ->E5 O (U O (W V)) F→
    X F=2 ->∃ B:R (E 2),B.Nonempty∧
     E5 O (U O (W wW)) B∧X B=1∧
     ∀ w:{w:V//w≠v},z w∈B↔w.1.1∈F:=by
 classical
 obtain ⟨mv,wW,ad,L,hm,hL,hx₀,hW0,_,gU,hq,g4,_,_,dm,bd,gS,_⟩:=
  geometric_vertex_figure (by omega) V h0 af v
 let P:=U O (W V);let C:=U O (wW:R (E (3-1)));let H:R (E 3):={x | N O mv (x-v.1)=1}
 let q (x:E 3):=v.1+(N O mv (x-v.1))⁻¹•(x-v.1);let ψ (y:E (3-1)):=ad+L y;have pw (w:{w:V//w≠v}):∃ y∈C,ψ y=q w.1.1:=by
  change ψ '' C=P∩H at gU;change q w.1.1∈ψ '' C;rw [gU];exact hq w.1 w.2
 let z (w:{w:V//w≠v}):=(pw w).choose;have zI (w:{w:V//w≠v}):z w∈C:=(pw w).choose_spec.1;have zJ (w:{w:V//w≠v}):ψ (z w)=q w.1.1:=(pw w).choose_spec.2;refine ⟨wW,z,mv,ad,L,hW0, ?_,zI,hL,hx₀,fun w=>⟨hm w.1 w.2,zJ w⟩, ?_⟩
 ·intro w u h
  apply EW;exact g4 w.1 u.1 w.2 u.2 ((zJ w).symm.trans ((E8 ψ h).trans (zJ u)))
 ·intro F dW hF tZ
  have ar:F≠{v.1}:=by
   intro e;rw [e,p27] at tZ;omega
  obtain ⟨po,hexp',hd'⟩:=gS F dW ar hF;let B:=C∩ψ ⁻¹' (F∩H);have wm:B⊆C:=H5;have iO:ψ '' B=F∩H:=by
   ext x;constructor
   ·rintro ⟨y,hy,rfl⟩
    exact hy.2
   ·intro hx
    have nz:x∈P∩H:=⟨hF.subset hx.1,hx.2⟩;rw [←gU] at nz;obtain ⟨y,hy,rfl⟩:=nz;exact ⟨y,⟨hy,hx⟩,rfl⟩
  have f5:B.Nonempty:=by
   obtain ⟨x,hx⟩:=po;rw [←iO] at hx;obtain ⟨y,hy,_⟩:=hx;exact ⟨y,hy⟩
  have wk:E5 O C B:=
   (dm B wm).mpr (by rwa [iO])
  have C8:=bd B;rw [iO] at C8;change X (F∩H)+1=X F at hd';refine ⟨B,f5,wk,by omega,fun w=> ?_⟩
  have qB:=hq w.1 w.2;have BW:w.1.1∈P:=EV O _ w.1.2;obtain ⟨ℓ,hℓ⟩:=hF ⟨v.1,dW⟩;have cC:∀ y∈P,ℓ y<=ℓ v.1:=(hℓ ▸ dW).2;have dT (x:E 3) (hx:x∈P):x∈F↔ℓ x=ℓ v.1:=by
   rw [hℓ];exact ⟨fun hy=>le_antisymm (cC x hx) (hy.2 v.1 (hF.subset dW)),
    fun hy=>⟨hx,fun y nC=>hy ▸ cC y nC⟩⟩
  have uO:N O mv (w.1.1-v.1)≠0:=FR (lt_trans Hl (hm w.1 w.2));have cH:ℓ (q w.1.1)=ℓ v.1↔ℓ w.1.1=ℓ v.1:=by
   simp [q,Ge,FC,GC,Fr,uO,sub_eq_zero]
  change (z w∈C∧ψ (z w)∈F∩H)↔w.1.1∈F;rw [zJ,and_iff_right (zI w),I7,and_iff_left qB.2,
   dT _ qB.1,dT _ BW,cH]
private lemma p136 (V:M (E 3))
  (h0:(0:E 3)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (az:{F:R (E 3)//F.Nonempty∧E5 O (U O (W V)) F∧X F=2} ->V)
  (bx:∀ F,(az F).1∈F.1)
  (jo:∀ ω:Sym2 V ->O,IsSelfStress Fc (fanTriGraph V az) ω ->∀ e,ω e=0):
  ∀ u:V ->E 3,IsFlex Fc (fanTriGraph V az) u ->IsRigidMotion Fc u:=by
 let:E6 (LZ V):=@FO _ (Lk V);have hV:=p42 V h0;rw [p51 V af] at hV;have bd:=p23 V h0;have dD:Fg O (R.range (Fc:V ->E 3))=⊤:=by
  rw [show R.range (Fc:V ->E 3)=(V:R (E 3)) by ext x;simp]
  rw [←FB,←Gt,FB];apply Jg;exact bd.trans Fi.symm
 exact rigid_three_of_no_self_stress Fc (fanTriGraph V az) dD
  (p135 V h0 af az bx) (by omega) jo
private lemma p99 {n:Y} (S:M (E n)) (b5:S.Nonempty)
  (bd:X (U O (W S))=3) [E6 (LZ S)]:
  (L1 S 0:Z)-(L1 S 1:Z)+(L1 S 2:Z)=2∧6<=L1 S 1∧
  ((∀ F:LZ S,X F.1=2 ->5<=L2 S 0 F) ->30<=L1 S 1):=by
 obtain ⟨S',φ,gy,_,ag,aa,ai,an,_⟩:=Ll S b5 bd;let:E6 (LZ S'):=@FO _ (Lk S');let eF:LZ S'≃LZ S:=
  {toFun:=fun F=>⟨φ '' F.1,F.2.1.image φ,(ai F.1 F.2.2.subset).mp F.2.2⟩
   invFun:=fun F=>⟨φ ⁻¹' F.1,by obtain ⟨x,hx⟩:=F.2.1;obtain ⟨y,_,rfl⟩:=aa.symm ▸ F.2.2.subset hx;exact ⟨y,hx⟩,
    (ai (φ ⁻¹' F.1) (fun y hy=>by obtain ⟨z,hz,hzy⟩:=aa.symm ▸ F.2.2.subset hy;exact (ag hzy) ▸ hz)).mpr
     (by rw [R.image_preimage_eq_iff.mpr fun x hx=>by obtain ⟨y,_,rfl⟩:=aa.symm ▸ F.2.2.subset hx;exact ⟨y,rfl⟩];exact F.2.2)⟩
   left_inv:=fun F=>EW (Jd F.1 ag)
   right_inv:=fun F=>EW (R.image_preimage_eq_iff.mpr fun x hx=>by
    obtain ⟨y,_,rfl⟩:=aa.symm ▸ F.2.2.subset hx;exact ⟨y,rfl⟩) }
 have fZ:∀ k,L1 S k=L1 S' k:=fun k=>by
  unfold L1;refine GJ (fun F _=>eF.symm F) (fun F hF=> ?_)
   (fun _ _ _ _ h=>eF.symm.injective h) (fun F' kK=>⟨eF F', ?_,eF.symm_apply_apply F'⟩)
  ·simp only [ES,EY,true_and] at hF ⊢
   have h1:=an (eF.symm F).1;change X (eF (eF.symm F)).1=_ at h1;rw [eF.apply_symm_apply,hF] at h1;exact h1.symm
  ·simp only [ES,EY,true_and] at kK ⊢;exact (an F'.1).trans kK
 have xa:=p37 S' gy;simp only [HF,It,KN,JR,
  show (-1:Z)^2=1 by norm_num,show (-1:Z)^3= -1 by norm_num] at xa
 have r0:L3 S' 0 1=2*L1 S' 1:=by
  unfold L3 L1;rw [E0 rfl (fun e he=>p66 S' e (ES.mp he).2),
   Gd,Fr,Hs]
 have sk:3*L1 S' 0<=L3 S' 0 1:=by
  rw [p52];have w4:∀ v∈E4.filter (fun A:LZ S'=>X A.1=0),3<=L9 S' 1 v:=by
   intro v hv;obtain ⟨x,hx⟩:=(LC v.2.1).mp (ES.mp hv).2;have ju:x∈EU O (U O (W S')):=by
    have:=LA v.2.2;rw [hx,GP] at this;exact (R.ext_iff.mp this x |>.mp rfl).1
   obtain ⟨Sv,b2,lX,hdimv⟩:=LG (by omega) S' gy ju
   let:E6 (LZ Sv):=@FO _ (Lk Sv);refine (p42 Sv lX).trans ?_;unfold L1 L9;refine HS (fun F=>(b2.symm F).1) (fun F hF=> ?_)
    (fun _ _ _ _ h=>b2.symm.injective (EW h))
   have hd:=hdimv (b2.symm F);rw [b2.apply_symm_apply,(ES.mp hF).2] at hd;simp only [Fj,ES,EY,true_and];exact ⟨by omega,by rw [hx,FA];exact (b2.symm F).2.1⟩
  calc
   3*L1 S' 0=(E4.filter (fun A:LZ S'=>X A.1=0)).sum (fun _=>3):=by
     unfold L1;rw [Gd,Fr,Hs]
   _<=_:=FY w4
 have y6:=p42 S' gy;refine ⟨by rw [fZ 0,fZ 1,fZ 2];linarith,by rw [fZ 1];omega,fun io=> ?_⟩
 have sl:=p70 S' gy;have sm:5*L1 S' 2<=L3 S' 1 2:=by
  unfold L3;have A4:∀ F∈E4.filter (fun B:LZ S'=>X B.1=2),5<=L2 S' 1 F:=by
   intro F hF;have gR:X F.1=2:=(ES.mp hF).2;obtain ⟨SF,eSF,b3,ak,hSF_val⟩:=p30 S' F.2.1 F.2.2;let:E6 (LZ SF):=@FO _ (Lk SF);rw [←p24 S' F SF eSF hSF_val 1,
    ←(p41 SF b3 (ak.symm ▸ gR)).1,
    p24 S' F SF eSF hSF_val 0]
   refine (io (eF F) ((an F.1).trans gR)).trans_eq ?_;unfold L2;refine GJ (fun A _=>eF.symm A) (fun A hA=> ?_)
    (fun _ _ _ _ h=>eF.symm.injective h) (fun A' hA'=>⟨eF A', ?_,eF.symm_apply_apply A'⟩)
   ·obtain ⟨hdA,hAF⟩:=(ES.mp hA).2
    simp only [ES,EY,true_and];have h1:=an (eF.symm A).1;change X (eF (eF.symm A)).1=_ at h1;rw [eF.apply_symm_apply,hdA] at h1;refine ⟨h1.symm,fun x hx=> ?_⟩
    have y7:φ x∈(eF F).1:=hAF (by have:φ x∈(eF (eF.symm A)).1:=Fo φ hx;rwa [eF.apply_symm_apply] at this)
    obtain ⟨y,hy,hyx⟩:=y7;exact (ag hyx) ▸ hy
   ·obtain ⟨hdA',hA'F⟩:=(ES.mp hA').2
    simp only [ES,EY,true_and];exact ⟨(an A'.1).trans hdA',HB hA'F⟩
  calc
   5*L1 S' 2=(E4.filter (fun B:LZ S'=>X B.1=2)).sum (fun _=>5):=by
     unfold L1;rw [Gd,Fr,Hs]
   _<=_:=FY A4
 rw [fZ 1];omega
include p20 in
private lemma p142 (S:M (E 5))
  (h0:(0:E 5)∈Fq (U O (W S)))
  [E6 (LZ S)] (rj:L3 S 0 1=2*L1 S 1):
  (2*(L1 S 1:Z)-(L3 S 0 2:Z)+(L3 S 0 3:Z)-(L3 S 0 4:Z)=0)∧
  (10*(L1 S 0:Z)-8*(L1 S 1:Z)+(L3 S 0 2:Z)+
   2*(L3 S 1 3:Z)-3*(L3 S 0 3:Z)>=0):=by
 let V0:=(E4:M (LZ S)).filter fun A=>X A.1=0
 let F3:=(E4:M (LZ S)).filter fun C=>X C.1=3
 let kI:LZ S ->Y:=fun v=>
  (E4.filter fun C:LZ S=>X C.1=3∧v.1⊆C.1).sum fun C=>
   (E4.filter fun e:LZ S=>X e.1=1∧v.1⊆e.1∧e.1⊆C.1).card
 have pu:∀ v∈V0,
   ((L9 S 1 v:Z)-(L9 S 2 v:Z)+(L9 S 3 v:Z)-(L9 S 4 v:Z)=0)∧
   (4*(L9 S 1 v:Z)-10<=(L9 S 2 v:Z)+(kI v:Z)-3*(L9 S 3 v:Z)):=by
  intro v hv;obtain ⟨x,hx⟩:=(LC v.2.1).mp (ES.mp hv).2;have ju:x∈EU O (U O (W S)):=by
   have:=LA v.2.2;rw [hx,GP] at this;exact (R.ext_iff.mp this x |>.mp rfl).1
  obtain ⟨Sv,b2,lX,hdimv⟩:=LG (by omega) S h0 ju
  let:E6 (LZ Sv):=@FO _ (Lk Sv);have gP:∀ k,L1 Sv k=L9 S (k+1) v:=fun k=>by
   unfold L1 L9;refine GJ (fun F _=>(b2.symm F).1) (fun F hF=> ?_)
    (fun _ _ _ _ h=>b2.symm.injective (EW h)) (fun B hB=> ?_)
   ·simp only [ES,EY,true_and] at hF ⊢
    have hd:=hdimv (b2.symm F);rw [b2.apply_symm_apply,hF] at hd;exact ⟨by omega,by rw [hx,FA];exact (b2.symm F).2.1⟩
   ·obtain ⟨mh,hvB⟩:=(ES.mp hB).2
    have CS:x∈B.1:=hvB (hx ▸ Fz x);have f5:B.1≠{x}:=fun h=>by rw [h,p27] at mh;omega
    refine ⟨b2 ⟨B,CS,f5⟩, ?_,by simp⟩
    simp only [ES,EY,true_and];have:=hdimv ⟨B,CS,f5⟩;dsimp only at this;omega
  have xh:L3 Sv 0 2=kI v:=by
   unfold L3 L2 kI;refine J1 (fun F _=>(b2.symm F).1) (fun F hF=> ?_)
    (fun _ _ _ _ h=>b2.symm.injective (EW h)) (fun C hC=> ?_) (fun F _=> ?_)
   ·simp only [ES,EY,true_and] at hF ⊢
    have hd:=hdimv (b2.symm F);rw [b2.apply_symm_apply,hF] at hd;exact ⟨by omega,by rw [hx,FA];exact (b2.symm F).2.1⟩
   ·obtain ⟨hdC,fv⟩:=(ES.mp hC).2
    have sI:x∈C.1:=fv (hx ▸ Fz x);have f6:C.1≠{x}:=fun h=>by rw [h,p27] at hdC;omega
    refine ⟨b2 ⟨C,sI,f6⟩, ?_,by simp⟩
    simp only [ES,EY,true_and];have:=hdimv ⟨C,sI,f6⟩;dsimp only at this;omega
   ·refine GJ (fun w _=>(b2.symm w).1) (fun w hw=> ?_)
     (fun _ _ _ _ h=>b2.symm.injective (EW h)) (fun e he=> ?_)
    ·obtain ⟨hdw,fw⟩:=(ES.mp hw).2
     have hd:=hdimv (b2.symm w);rw [b2.apply_symm_apply,hdw] at hd;simp only [ES,EY,true_and];exact ⟨by omega,by rw [hx,FA];exact (b2.symm w).2.1,b2.symm.monotone fw⟩
    ·obtain ⟨hde,BU,w8⟩:=(ES.mp he).2
     have pW:x∈e.1:=BU (hx ▸ Fz x);have m7:e.1≠{x}:=fun h=>by rw [h,p27] at hde;omega
     refine ⟨b2 ⟨e,pW,m7⟩, ?_,by simp⟩
     simp only [ES,EY,true_and];have hd:=hdimv ⟨e,pW,m7⟩;dsimp only at hd;have b4:b2 ⟨e,pW,m7⟩<=F:=by rw [←b2.apply_symm_apply F];exact b2.monotone w8
     exact ⟨by omega,b4⟩
  have sj:=p37 Sv lX;simp only [HF,It,KN,JR,
   show (-1:Z)^2=1 by norm_num,show (-1:Z)^3= -1 by norm_num,
   show (-1:Z)^4=1 by norm_num] at sj
  have A3:=g2_nonneg_four_polytope p20 Sv lX;rw [gP 0,gP 1,gP 2,gP 3] at sj;rw [gP 0,gP 1,gP 2,xh] at A3;exact ⟨by linarith,by linarith⟩
 have eK:∀ k,(V0.sum fun v=>(L9 S k v:Z))=(L3 S 0 k:Z):=fun k=>by
  rw [p52];push_cast;rfl
 have pM:(V0.sum fun v=>(kI v:Z))=2*(L3 S 1 3:Z):=by
  have pn:V0.sum kI=2*L3 S 1 3:=by
   have aR:V0.sum kI=F3.sum fun C=>
     (E4.filter fun e:LZ S=>X e.1=1∧e.1⊆C.1).sum fun e=>L2 S 0 e:=by
    simp only [kI,L2,V0,F3,IY,H7]
    calc
     ∑v:LZ S,(if X v.1=0 then∑C:LZ S,if X C.1=3∧v.1⊆C.1 then
        ∑e:LZ S,if X e.1=1∧v.1⊆e.1∧e.1⊆C.1 then 1 else 0 else 0 else 0)
      =∑v:LZ S,∑C:LZ S,∑e:LZ S,
        if X v.1=0∧X C.1=3∧X e.1=1∧v.1⊆e.1∧e.1⊆C.1 then 1 else 0:=by
       refine E0 rfl fun v _=> ?_
       by_cases v4:X v.1=0
       ·simp only [v4,true_and,Jq]
        refine E0 rfl fun C _=> ?_
        by_cases mR:X C.1=3<;>by_cases fv:v.1⊆C.1
        ·simp only [mR,fv,and_self,Jq,true_and]
        ·simp only [mR,fv,and_false,Kj];symm;exact G6 fun e _=>Gz fun h=>fv (h.2.2.1.trans h.2.2.2)
        ·simp [mR]
        ·simp [mR]
       ·simp [v4]
     _=∑C:LZ S,∑v:LZ S,∑e:LZ S,
        if X v.1=0∧X C.1=3∧X e.1=1∧v.1⊆e.1∧e.1⊆C.1 then 1 else 0:=GB
     _=∑C:LZ S,∑e:LZ S,∑v:LZ S,
        if X v.1=0∧X C.1=3∧X e.1=1∧v.1⊆e.1∧e.1⊆C.1 then 1 else 0:=
       E0 rfl fun _ _=>GB
     _=_:=E0 rfl fun C _=>by
       by_cases mR:X C.1=3
       ·simp only [mR,true_and,Jq]
        refine E0 rfl fun e _=> ?_
        by_cases he:X e.1=1∧e.1⊆C.1
        ·simp only [he];refine E0 rfl fun v _=>by split_ifs<;>tauto
        ·simp only [he,Kj];refine G6 fun v _=>Gz fun h=>he ⟨h.2.1,h.2.2.2⟩
       ·simp [mR]
   rw [aR];unfold L3;rw [Hp];refine E0 rfl fun C _=> ?_
   rw [E0 rfl (fun e he=>p66 S e (ES.mp he).2.1),
    Gd,Fr,Hs];rfl
  exact_mod_cast pn
 have iA:=G6 fun v hv=>(pu v hv).1
 have mD:=FY fun v hv=>(pu v hv).2
 simp only [Gj,FF,←Hp,Gd,HD] at iA mD;rw [eK 1,eK 2,eK 3,eK 4,rj] at iA;rw [eK 1,eK 2,eK 3,pM,rj] at mD;have Aj:(V0.card:Z)=(L1 S 0:Z):=rfl;rw [Aj] at mD;push_cast at iA mD;exact ⟨by linarith,by linarith⟩
private lemma p143 (S:M (E 5))
  (h0:(0:E 5)∈Fq (U O (W S)))
  [E6 (LZ S)] (ua:L3 S 1 2=L3 S 0 2):
  (L3 S 0 2:Z)-(L3 S 1 3:Z)+(L3 S 1 4:Z)=2*(L1 S 1:Z):=by
 let E1:=(E4:M (LZ S)).filter fun A=>X A.1=1
 have uR:∀ e∈E1,(L9 S 2 e:Z)-(L9 S 3 e:Z)+(L9 S 4 e:Z)=2:=by
  intro e he;obtain ⟨Se,b2,h0e,hdime⟩:=p67 (by omega) S h0 e (ES.mp he).2
  let:E6 (LZ Se):=@FO _ (Lk Se);have gP:∀ k,L1 Se k=L9 S (k+2) e:=fun k=>by
   unfold L1 L9;refine GJ (fun F _=>(b2.symm F).1) (fun F hF=> ?_)
    (fun _ _ _ _ h=>b2.symm.injective (EW h)) (fun B hB=> ?_)
   ·simp only [ES,EY,true_and] at hF ⊢
    have hd:=hdime (b2.symm F);rw [b2.apply_symm_apply,hF] at hd;exact ⟨by omega,(b2.symm F).2.1⟩
   ·obtain ⟨mh,rc⟩:=(ES.mp hB).2
    have f5:B.1≠e.1:=fun h=>by have:=(ES.mp he).2;rw [h,this] at mh;omega
    refine ⟨b2 ⟨B,rc,f5⟩, ?_,by simp⟩
    simp only [ES,EY,true_and];have:=hdime ⟨B,rc,f5⟩;dsimp only at this;omega
  have j8:=p37 Se h0e;simp only [HF,It,KN,JR,
   show (-1:Z)^2=1 by norm_num,show (-1:Z)^3= -1 by norm_num] at j8
  rw [gP 0,gP 1,gP 2] at j8;linarith
 have aS:=E0 rfl uR;simp only [FF,Gj,Gd,HD] at aS;have BN:∀ k,E1.sum (fun e=>(L9 S k e:Z))=(L3 S 1 k:Z):=fun k=>by
  rw [p52];push_cast;rfl
 rw [BN 2,BN 3,BN 4,ua] at aS;have z5:(E1.card:Z)=(L1 S 1:Z):=rfl;rw [z5] at aS;linarith
private lemma p144 (S:M (E 5)) [E6 (LZ S)]
  (io:∀ F:LZ S,X F.1=2 ->5<=L2 S 0 F):
  ((L3 S 0 3:Z)-(L3 S 1 3:Z)+(L3 S 2 3:Z)=2*(L1 S 3:Z))∧
  ((L3 S 1 3:Z)>=30*(L1 S 3:Z)):=by
 let F3:=(E4:M (LZ S)).filter fun C=>X C.1=3
 have pt:∀ C∈F3,
   ((L2 S 0 C:Z)-(L2 S 1 C:Z)+(L2 S 2 C:Z)=2)∧30<=L2 S 1 C:=by
  intro C hC;obtain ⟨SC,eSC,jU,aL,hSC_val⟩:=p30 S C.2.1 C.2.2;let:E6 (LZ SC):=@FO _ (Lk SC);obtain ⟨heulC,_,h30C⟩:=p99 SC jU (aL.symm ▸ (ES.mp hC).2);rw [p24 S C SC eSC hSC_val 0,p24 S C SC eSC hSC_val 1,
   p24 S C SC eSC hSC_val 2] at heulC
  refine ⟨heulC, ?_⟩;rw [←p24 S C SC eSC hSC_val 1];refine h30C fun F gR=> ?_
  refine (io (eSC F).1 (by rw [hSC_val];exact gR)).trans_eq ?_
  unfold L2;refine GJ (fun v hv=>eSC.symm ⟨v,(ES.mp hv).2.2.trans (eSC F).2⟩)
   (fun v hv=> ?_) (fun _ _ _ _ h=>E8 Fc (eSC.symm.injective h)) (fun w hw=> ?_)
  ·obtain ⟨hdv,dW⟩:=(ES.mp hv).2
   simp only [ES,EY,true_and];have h1:=hSC_val (eSC.symm ⟨v,dW.trans (eSC F).2⟩);rw [eSC.apply_symm_apply] at h1;exact ⟨by rw [←h1];exact hdv,by rw [←h1,←hSC_val F];exact dW⟩
  ·obtain ⟨hdw,fw⟩:=(ES.mp hw).2
   refine ⟨(eSC w).1, ?_,by simp⟩
   simp only [ES,EY,true_and];exact ⟨by rw [hSC_val];exact hdw,by rw [hSC_val,hSC_val];exact fw⟩
 have iA:=E0 rfl fun C hC=>(pt C hC).1
 have lA:=FY fun C hC=>(pt C hC).2
 simp only [FF,Gj,Gd,HD,Fr] at iA lA;have AX:(F3.card:Z)=(L1 S 3:Z):=rfl;have A1:∀ k,(F3.sum fun C=>(L2 S k C:Z))=(L3 S k 3:Z):=fun k=>by unfold L3;push_cast;rfl
 rw [A1 0,A1 1,A1 2,AX] at iA;change F3.card*30<=L3 S 1 3 at lA;have AY:F3.card=L1 S 3:=rfl;rw [AY] at lA;exact ⟨by linarith,by exact_mod_cast (show 30*L1 S 3<=L3 S 1 3 by omega)⟩
private lemma p145 (S:M (E 5))
  (h0:(0:E 5)∈Fq (U O (W S))) [E6 (LZ S)]:
  (((E4:M (LZ S)).filter fun F=>X F.1=2).sum
    fun F=>L2 S 0 F*L9 S 3 F)=2*L3 S 1 3∧
  (∀ F∈(E4:M (LZ S)).filter (fun F=>X F.1=2),
   L9 S 3 F=L9 S 4 F∧3<=L9 S 3 F):=by
 let F2:=(E4:M (LZ S)).filter fun F=>X F.1=2
 let F3:=(E4:M (LZ S)).filter fun C=>X C.1=3
 constructor
 ·have BU:∀ F∈F2,L2 S 0 F=L2 S 1 F:=fun F hF=>by
   obtain ⟨SF,eSF,b3,ak,hSF_val⟩:=p30 S F.2.1 F.2.2;let:E6 (LZ SF):=@FO _ (Lk SF);rw [←p24 S F SF eSF hSF_val 0,←p24 S F SF eSF hSF_val 1];exact (p41 SF b3 (ak.symm ▸ (ES.mp hF).2)).1
  have aR:(F2.sum fun F=>L2 S 0 F*L9 S 3 F)=
    F3.sum fun C=>(E4.filter fun e:LZ S=>X e.1=1∧e.1⊆C.1).sum fun e=>
     (E4.filter fun F:LZ S=>X F.1=2∧e.1⊆F.1∧F.1⊆C.1).card:=by
   rw [E0 rfl fun F hF=>by rw [BU F hF]]
   simp only [L2,L9,F2,F3,IY,H7]
   calc
    ∑F:LZ S,(if X F.1=2 then
       (∑e:LZ S,if X e.1=1∧e.1⊆F.1 then 1 else 0)*
       (∑C:LZ S,if X C.1=3∧F.1⊆C.1 then 1 else 0) else 0)
     =∑F:LZ S,∑C:LZ S,∑e:LZ S,
       if X F.1=2∧X C.1=3∧X e.1=1∧e.1⊆F.1∧F.1⊆C.1 then 1 else 0:=by
      refine E0 rfl fun F _=> ?_
      by_cases wp:X F.1=2
      ·simp only [wp,true_and,Jq,GK,Hp]
       refine E0 rfl fun C _=>E0 rfl fun e _=>by split_ifs<;>tauto
      ·simp [wp]
    _=∑C:LZ S,∑F:LZ S,∑e:LZ S,
       if X F.1=2∧X C.1=3∧X e.1=1∧e.1⊆F.1∧F.1⊆C.1 then 1 else 0:=GB
    _=∑C:LZ S,∑e:LZ S,∑F:LZ S,
       if X F.1=2∧X C.1=3∧X e.1=1∧e.1⊆F.1∧F.1⊆C.1 then 1 else 0:=
      E0 rfl fun _ _=>GB
    _=_:=E0 rfl fun C _=>by
      by_cases mR:X C.1=3
      ·simp only [mR,true_and,Jq]
       refine E0 rfl fun e _=> ?_
       by_cases he:X e.1=1∧e.1⊆C.1
       ·simp only [he];refine E0 rfl fun F _=>by split_ifs<;>tauto
       ·simp only [he,Kj];refine G6 fun F _=>Gz fun h=>he ⟨h.2.1,h.2.2.1.trans h.2.2.2⟩
      ·simp [mR]
  rw [aR];unfold L3 L2;rw [Hp];refine E0 rfl fun C hC=> ?_
  rw [show 2*(E4.filter fun e:LZ S=>X e.1=1∧e.1⊆C.1).card=
   (E4.filter fun e:LZ S=>X e.1=1∧e.1⊆C.1).sum (fun _=>2) from by simp [Hs]]
  refine E0 rfl fun e he=> ?_
  obtain ⟨SC,_,jU,aL,_⟩:=p30 S C.2.1 C.2.2;obtain ⟨SC',φ,h0C,_,ag,aa,ai,an,_⟩:=
   Ll SC jU (aL.symm ▸ (ES.mp hC).2)
  have w8:e.1⊆C.1:=(ES.mp he).2.2;let e':R (E 3):=φ ⁻¹' e.1;have cb:φ '' e'=e.1:=R.image_preimage_eq_iff.mpr fun x hx=>by
   obtain ⟨y,_,rfl⟩:=aa.symm ▸ aL.symm ▸ w8 hx;exact ⟨y,rfl⟩
  have i4:e'⊆U O (W SC'):=fun y hy=>by
   obtain ⟨z,hz,hzy⟩:=aa.symm ▸ aL.symm ▸ w8 hy;exact (ag hzy) ▸ hz
  have la:e'.Nonempty:=by obtain ⟨x,hx⟩:=e.2.1;rw [←cb] at hx;obtain ⟨y,hy,_⟩:=hx;exact ⟨y,hy⟩
  have ee:E5 O (U O (W SC')) e':=
   (ai e' i4).mpr (by rw [cb,aL];exact Lj e.2.2 w8 C.2.2.subset)
  have ed:X e'=1:=by rw [←an e',cb];exact (ES.mp he).2.1
  obtain ⟨ck,cl,hG12,hG1ne,hG1exp,hG1dim,ia,hG2ne,hG2exp,hG2dim,t6,huniq⟩:=
   diamond_codim_two (by omega) SC' h0C la ee ed
  let bf:LZ S:=⟨φ '' ck,hG1ne.image φ,Lh S C.2.2 (aL ▸ (ai ck hG1exp.subset).mp hG1exp)⟩;let bp:LZ S:=⟨φ '' cl,hG2ne.image φ,Lh S C.2.2 (aL ▸ (ai cl hG2exp.subset).mp hG2exp)⟩;have g5:E4.filter (fun F:LZ S=>X F.1=2∧e.1⊆F.1∧F.1⊆C.1)={bf,bp}:=by
   ext F;simp only [ES,EY,true_and,GU,G3];constructor
   ·rintro ⟨tZ,vS,hFC⟩
    let G:=φ ⁻¹' F.1;have iW:φ '' G=F.1:=R.image_preimage_eq_iff.mpr fun x hx=>by
     obtain ⟨y,_,rfl⟩:=aa.symm ▸ aL.symm ▸ hFC hx;exact ⟨y,rfl⟩
    have tb:G⊆U O (W SC'):=fun y hy=>by
     obtain ⟨z,hz,hzy⟩:=aa.symm ▸ aL.symm ▸ hFC hy;exact (ag hzy) ▸ hz
    have ww:G.Nonempty:=by obtain ⟨x,hx⟩:=F.2.1;rw [←iW] at hx;obtain ⟨y,hy,_⟩:=hx;exact ⟨y,hy⟩
    have ta:E5 O (U O (W SC')) G:=
     (ai G tb).mpr (by rw [iW,aL];exact Lj F.2.2 hFC C.2.2.subset)
    have n7:X G=2:=by rw [←an G,iW];exact tZ
    have u4:e'⊂G:=R.ssubset_iff_subset_ne.mpr ⟨R.preimage_mono vS,fun h=>by rw [h,n7] at ed;omega⟩
    have cR:G≠U O (W SC'):=fun h=>by have:=p23 SC' h0C;rw [h,this] at n7;omega
    rcases huniq G ww ta u4 cR with h | h<;>[left;right]<;>exact EW (by rw [←iW,h])
   ·rintro (rfl | rfl)
    ·exact ⟨(an ck).trans hG1dim,cb ▸ HB ia,aL ▸ aa ▸ HB hG1exp.subset⟩
    ·exact ⟨(an cl).trans hG2dim,cb ▸ HB t6,aL ▸ aa ▸ HB hG2exp.subset⟩
  rw [g5];exact IF (fun h=>hG12 (R.image_injective.mpr ag (E8 Fc h)))
 ·intro F hF
  obtain ⟨SF,_,b3,ak,_⟩:=p30 S F.2.1 F.2.2;have aF:X F.1=2:=(ES.mp hF).2;obtain ⟨e0,he0ne,he0exp,he0dim⟩:=exists_exposed_face_of_dim_le SF 1 (by rw [ak,aF];omega) b3
  let e:LZ S:=⟨e0,he0ne,Lh S F.2.2 (ak ▸ he0exp)⟩;have vS:e.1⊆F.1:=ak ▸ he0exp.subset;have aJ:F.1≠e.1:=fun h=>by rw [h,he0dim] at aF;omega
  obtain ⟨Se,isoe,h0e,hdime⟩:=p67 (by omega) S h0 e he0dim
  let F':=isoe ⟨F,vS,aJ⟩;have qH:X F'.1=0:=by have:=hdime ⟨F,vS,aJ⟩;change X F'.1+2=X F.1 at this;omega
  obtain ⟨xF,du⟩:=(LC F'.2.1).mp qH;have rJ:xF∈EU O (U O (W Se)):=by
   have:=LA F'.2.2;rw [du,GP] at this;exact (R.ext_iff.mp this xF |>.mp rfl).1
  obtain ⟨Sq,isoq,h0q,hdimq⟩:=LG (by omega) Se h0e rJ
  let:E6 (LZ Sq):=@FO _ (Lk Sq);have wG:Sq.Nonempty:=by
   by_contra au;rw [Fm] at au;have:=FD h0q;simp [au] at this
  obtain ⟨h01q,hge3q⟩:=p41 Sq wG (p23 Sq h0q);have gY:∀ k,L1 Sq k=L9 S (k+3) F:=fun k=>by
   unfold L1 L9;refine GJ (fun H _=>(isoe.symm (isoq.symm H).1).1) (fun H hH=> ?_)
    (fun _ _ _ _ h=>isoq.symm.injective (EW (isoe.symm.injective (EW h)))) (fun B hB=> ?_)
   ·simp only [ES,EY,true_and] at hH ⊢
    have h1:=hdimq (isoq.symm H);rw [isoq.apply_symm_apply,hH] at h1;have h2:=hdime (isoe.symm (isoq.symm H).1);rw [isoe.apply_symm_apply] at h2;have b4:F'<=(isoq.symm H).1:=by show F'.1⊆_;rw [du,FA];exact (isoq.symm H).2.1
    have ut:=isoe.symm.monotone b4;rw [isoe.symm_apply_apply] at ut;exact ⟨by omega,ut⟩
   ·obtain ⟨mh,hFB⟩:=(ES.mp hB).2
    have rc:e.1⊆B.1:=vS.trans hFB;have f5:B.1≠e.1:=fun h=>by rw [h,he0dim] at mh;omega
    let B':=isoe ⟨B,rc,f5⟩;have vs:xF∈B'.1:=(isoe.monotone (show (⟨F,vS,aJ⟩:{xX:LZ S//_})<=⟨B,rc,f5⟩ from hFB))
     (du ▸ Fz xF)
    have n1:B'.1≠{xF}:=fun h=>by have:=hdime ⟨B,rc,f5⟩;dsimp only at this;rw [h,p27] at this;omega
    refine ⟨isoq ⟨B',vs,n1⟩, ?_,by simp [B']⟩
    simp only [ES,EY,true_and];have h1:=hdimq ⟨B',vs,n1⟩;have h2:=hdime ⟨B,rc,f5⟩;change X (isoq ⟨B',vs,n1⟩).1+1=X B'.1 at h1;change X B'.1+2=X B.1 at h2;omega
  rw [←gY 0,←gY 1];exact ⟨h01q,hge3q⟩
private lemma p146 (S:M (E 5))
  (h0:(0:E 5)∈Fq (U O (W S))) [E6 (LZ S)]:
  (L1 S 4:Z)>=6:=by
 let P:=U O (W S);let Sp:M (E 5):=(Lq S).toFinset;have bk:U O (W Sp)=Ln P:=by
  simpa [Sp,P] using (Lr S h0).symm
 have jE:(0:E 5)∈Fq (U O (W Sp)):=bk.symm ▸ Lp S;let:E6 (LZ Sp):=@FO _ (Lk Sp);have h6:=p42 Sp jE;have np:Ln (U O (W Sp))=P:=by rw [bk];exact Ls S h0
 have b4:L1 Sp 0<=L1 S 4:=by
  unfold L1;let Vp:=(E4:M (LZ Sp)).filter fun F=>X F.1=0
  have ar:∀ F:Vp,F.1.1≠U O (W Sp):=fun F h=>by
   have h1:=p23 Sp jE;have h2:=(ES.mp F.2).2;rw [h,h1] at h2;omega
  change Vp.card<=_;rw [←M.card_attach (s:=Vp)];refine HS (fun F=>
   have hd:=Lv Sp jE F.1.2.1 F.1.2.2 (ar F)
   (⟨Lu (U O (W Sp)) F.1.1,hd.1,by change E5 O P _;rw [←np];exact hd.2.1⟩:LZ S)) ?_ ?_
  ·intro F _
   refine Fj.mpr (ES.mpr ⟨EY _, ?_⟩);dsimp only;have h1:=Lx Sp jE F.1.2.1 F.1.2.2 (ar F);have h2:=(ES.mp F.2).2;omega
  ·intro bf _ bp _ aq
   have bV:Lu (U O (W Sp)) bf.1.1=
     Lu (U O (W Sp)) bp.1.1:=E8 Fc aq
   apply EW;apply EW;rw [←Lw Sp jE bf.1.2.1 bf.1.2.2 (ar bf),
     ←Lw Sp jE bp.1.2.1 bp.1.2.2 (ar bp),bV]
 exact_mod_cast h6.trans b4
private lemma p147 (S:M (E 5))
  (h0:(0:E 5)∈Fq (U O (W S))) [E6 (LZ S)]
  (e9:(((E4:M (LZ S)).filter fun F=>X F.1=2).sum
    fun F=>L2 S 0 F*L9 S 3 F)=2*L3 S 1 3)
  (ga:∀ F∈(E4:M (LZ S)).filter (fun F=>X F.1=2),
   L9 S 3 F=L9 S 4 F∧3<=L9 S 3 F):
  (2*(L3 S 1 3:Z)>=3*(L3 S 1 4:Z))∧
  (2*(L3 S 1 3:Z)>=6*(L3 S 0 4:Z)):=by
 let F2:=(E4:M (LZ S)).filter fun F=>X F.1=2
 let F3:=(E4:M (LZ S)).filter fun C=>X C.1=3
 let F4:=(E4:M (LZ S)).filter fun G=>X G.1=4
 constructor
 ·have pn:3*L3 S 1 4<=2*L3 S 1 3:=by
   have CO:(F4.sum fun G=>(E4.filter fun e:LZ S=>X e.1=1∧e.1⊆G.1).sum
     fun e=>(E4.filter fun C:LZ S=>X C.1=3∧e.1⊆C.1∧C.1⊆G.1).card)=
     (F3.sum fun C=>(E4.filter fun e:LZ S=>X e.1=1∧e.1⊆C.1).sum fun _=>L9 S 4 C):=by
    simp only [L9,F4,F3,IY,H7]
    calc
     ∑G:LZ S,(if X G.1=4 then∑e:LZ S,if X e.1=1∧e.1⊆G.1 then
        ∑C:LZ S,if X C.1=3∧e.1⊆C.1∧C.1⊆G.1 then 1 else 0 else 0 else 0)
      =∑G:LZ S,∑C:LZ S,∑e:LZ S,
        if X G.1=4∧X C.1=3∧X e.1=1∧e.1⊆C.1∧C.1⊆G.1 then 1 else 0:=by
       refine E0 rfl fun G _=> ?_
       by_cases wu:X G.1=4
       ·simp only [wu,true_and,Jq]
        rw [GB];refine E0 rfl fun e _=> ?_
        by_cases he:X e.1=1∧e.1⊆G.1
        ·simp only [he];refine E0 rfl fun C _=>by split_ifs<;>tauto
        ·simp only [he,Kj];symm;refine G6 fun C _=>Gz fun h=>he ⟨h.2.1,h.2.2.1.trans h.2.2.2⟩
       ·simp [wu]
     _=∑C:LZ S,∑G:LZ S,∑e:LZ S,
        if X G.1=4∧X C.1=3∧X e.1=1∧e.1⊆C.1∧C.1⊆G.1 then 1 else 0:=GB
     _=∑C:LZ S,∑e:LZ S,∑G:LZ S,
        if X G.1=4∧X C.1=3∧X e.1=1∧e.1⊆C.1∧C.1⊆G.1 then 1 else 0:=
       E0 rfl fun _ _=>GB
     _=_:=E0 rfl fun C _=>by
       by_cases mR:X C.1=3
       ·simp only [mR,true_and,Jq]
        refine E0 rfl fun e _=> ?_
        by_cases he:X e.1=1∧e.1⊆C.1
        ·simp only [he];refine E0 rfl fun G _=>by split_ifs<;>tauto
        ·simp only [he,Kj];refine G6 fun G _=>Gz fun h=>he ⟨h.2.1,h.2.2.1⟩
       ·simp [mR]
   have Ec:(F3.sum fun C=>(E4.filter fun e:LZ S=>X e.1=1∧e.1⊆C.1).sum fun _=>L9 S 4 C)=
     2*L3 S 1 3:=by
    unfold L3 L2;rw [Hp];refine E0 rfl fun C hC=> ?_
    obtain ⟨ck,cl,hG12,hG1ne,hG1exp,hG1dim,hC1,hG2ne,hG2exp,hG2dim,hC2,huniq⟩:=
     diamond_codim_two (by omega) S h0 C.2.1 C.2.2 (ES.mp hC).2
    let bf:LZ S:=⟨ck,hG1ne,hG1exp⟩;let bp:LZ S:=⟨cl,hG2ne,hG2exp⟩;have h2:L9 S 4 C=2:=by
     unfold L9;have g5:E4.filter (fun G:LZ S=>X G.1=4∧C.1⊆G.1)={bf,bp}:=by
      ext G;simp only [ES,EY,true_and,GU,G3];constructor
      ·rintro ⟨t0,hCG⟩
       have u4:C.1⊂G.1:=R.ssubset_iff_subset_ne.mpr ⟨hCG,fun h=>by have:=(ES.mp hC).2;rw [h,t0] at this;omega⟩
       have wx:G.1≠U O (W S):=fun h=>by have:=p23 S h0;rw [h,this] at t0;omega
       rcases huniq G.1 G.2.1 G.2.2 u4 wx with h | h<;>[left;right]<;>exact EW h
      ·rintro (rfl | rfl)<;>exact ⟨by assumption,by assumption⟩
     rw [g5];exact IF (fun h=>hG12 (E8 Fc h))
    simp [h2,Hs]
   have Bg:3*L3 S 1 4<=F4.sum fun G=>(E4.filter fun e:LZ S=>X e.1=1∧e.1⊆G.1).sum
     fun e=>(E4.filter fun C:LZ S=>X C.1=3∧e.1⊆C.1∧C.1⊆G.1).card:=by
    unfold L3 L2;rw [Hp];refine FY fun G hG=> ?_
    rw [show 3*(E4.filter fun e:LZ S=>X e.1=1∧e.1⊆G.1).card=
     (E4.filter fun e:LZ S=>X e.1=1∧e.1⊆G.1).sum (fun _=>3) from by simp [Hs]]
    refine FY fun e he=> ?_
    obtain ⟨SG,_,jV,bg,_⟩:=p30 S G.2.1 G.2.2;obtain ⟨SG',φ,h0G,_,ag,aa,ai,an,_⟩:=
     Ll SG jV (bg.symm ▸ (ES.mp hG).2)
    have AN:e.1⊆G.1:=(ES.mp he).2.2;let e':R (E 4):=φ ⁻¹' e.1;have cb:φ '' e'=e.1:=R.image_preimage_eq_iff.mpr fun x hx=>by
     obtain ⟨y,_,rfl⟩:=aa.symm ▸ bg.symm ▸ AN hx;exact ⟨y,rfl⟩
    have i4:e'⊆U O (W SG'):=fun y hy=>by
     obtain ⟨z,hz,hzy⟩:=aa.symm ▸ bg.symm ▸ AN hy;exact (ag hzy) ▸ hz
    have la:e'.Nonempty:=by obtain ⟨x,hx⟩:=e.2.1;rw [←cb] at hx;obtain ⟨y,hy,_⟩:=hx;exact ⟨y,hy⟩
    have ee:E5 O (U O (W SG')) e':=
     (ai e' i4).mpr (by rw [cb,bg];exact Lj e.2.2 AN G.2.2.subset)
    have ed:X e'=1:=by rw [←an e',cb];exact (ES.mp he).2.1
    obtain ⟨Sge,b2,h0ge,hdimge⟩:=p67 (by omega) SG' h0G ⟨e',la,ee⟩ ed
    let:E6 (LZ Sge):=@FO _ (Lk Sge);have tv:Sge.Nonempty:=by
     by_contra au;rw [Fm] at au;have:=FD h0ge;simp [au] at this
    have zY:3<=L1 Sge 1:=by
     have:=p41 Sge tv (p23 Sge h0ge);omega
    refine zY.trans ?_;unfold L1;refine HS (fun A=>
     let B:=(b2.symm A).1
     (⟨φ '' B.1,B.2.1.image φ,Lh S G.2.2 (bg ▸ (ai B.1 B.2.2.subset).mp B.2.2)⟩:LZ S))
     (fun A hA=> ?_) (fun _ _ _ _ h=>b2.symm.injective (EW (EW (R.image_injective.mpr ag (E8 Fc h)))))
    have mh:=hdimge (b2.symm A);rw [b2.apply_symm_apply,(ES.mp hA).2] at mh;refine Fj.mpr (ES.mpr ⟨EY _, ?_⟩);dsimp only;exact ⟨by rw [an];omega,by rw [←cb];exact HB (b2.symm A).2.1,
     by rw [←bg,←aa];exact HB (b2.symm A).1.2.2.subset⟩
   omega
  exact_mod_cast pn
 ·have pn:6*L3 S 0 4<=2*L3 S 1 3:=by
   have xf:(F4.sum fun G=>(E4.filter fun v:LZ S=>X v.1=0∧v.1⊆G.1).sum
     fun v=>(E4.filter fun F:LZ S=>X F.1=2∧v.1⊆F.1∧F.1⊆G.1).card)=
     2*L3 S 1 3:=by
    have h1:(F4.sum fun G=>(E4.filter fun v:LZ S=>X v.1=0∧v.1⊆G.1).sum
      fun v=>(E4.filter fun F:LZ S=>X F.1=2∧v.1⊆F.1∧F.1⊆G.1).card)=
      F2.sum fun F=>L2 S 0 F*L9 S 4 F:=by
     simp only [L2,L9,F4,F2,IY,H7]
     calc
      ∑G:LZ S,(if X G.1=4 then∑v:LZ S,if X v.1=0∧v.1⊆G.1 then
         ∑F:LZ S,if X F.1=2∧v.1⊆F.1∧F.1⊆G.1 then 1 else 0 else 0 else 0)
       =∑G:LZ S,∑v:LZ S,∑F:LZ S,
         if X F.1=2∧X v.1=0∧X G.1=4∧v.1⊆F.1∧F.1⊆G.1 then 1 else 0:=by
        refine E0 rfl fun G _=> ?_
        by_cases wu:X G.1=4
        ·simp only [wu,true_and,Jq]
         refine E0 rfl fun v _=> ?_
         by_cases hv:X v.1=0∧v.1⊆G.1
         ·simp only [hv];refine E0 rfl fun F _=>by split_ifs<;>tauto
         ·simp only [hv,Kj];symm;refine G6 fun F _=>Gz fun h=>hv ⟨h.2.1,h.2.2.1.trans h.2.2.2⟩
        ·simp [wu]
      _=∑F:LZ S,∑G:LZ S,∑v:LZ S,
         if X F.1=2∧X v.1=0∧X G.1=4∧v.1⊆F.1∧F.1⊆G.1 then 1 else 0:=by
        rw [E0 rfl fun _ _=>GB,GB]
      _=∑F:LZ S,∑v:LZ S,∑G:LZ S,
         if X F.1=2∧X v.1=0∧X G.1=4∧v.1⊆F.1∧F.1⊆G.1 then 1 else 0:=
        E0 rfl fun _ _=>GB
      _=_:=E0 rfl fun F _=>by
        by_cases wp:X F.1=2
        ·simp only [wp,true_and,Jq,GK,Hp]
         rw [GB];refine E0 rfl fun v _=>E0 rfl fun G _=>by split_ifs<;>tauto
        ·simp [wp]
    rw [h1,←e9];exact E0 rfl fun F hF=>by rw [(ga F hF).1]
   have Bg:6*L3 S 0 4<=F4.sum fun G=>(E4.filter fun v:LZ S=>X v.1=0∧v.1⊆G.1).sum
     fun v=>(E4.filter fun F:LZ S=>X F.1=2∧v.1⊆F.1∧F.1⊆G.1).card:=by
    unfold L3 L2;rw [Hp];refine FY fun G hG=> ?_
    rw [show 6*(E4.filter fun v:LZ S=>X v.1=0∧v.1⊆G.1).card=
     (E4.filter fun v:LZ S=>X v.1=0∧v.1⊆G.1).sum (fun _=>6) from by simp [Hs]]
    refine FY fun v hv=> ?_
    obtain ⟨SG,_,jV,bg,_⟩:=p30 S G.2.1 G.2.2;obtain ⟨SG',φ,h0G,_,ag,aa,ai,an,aM⟩:=
     Ll SG jV (bg.symm ▸ (ES.mp hG).2)
    obtain ⟨x,hx⟩:=(LC v.2.1).mp (ES.mp hv).2.1;have lH:x∈G.1:=(ES.mp hv).2.2 (hx ▸ Fz x);obtain ⟨y,_,rfl⟩:=aa.symm ▸ bg.symm ▸ lH;have vz:y∈EU O (U O (W SG')):=by
     have jv:φ y∈EU O (U O (W S)):=by
      have:=LA v.2.2;rw [hx,GP] at this;exact (R.ext_iff.mp this (φ y) |>.mp rfl).1
     have mJ:φ y∈EU O G.1:=(LA G.2.2).symm ▸ ⟨jv,lH⟩;rw [←bg,←aa,aM] at mJ;obtain ⟨z,hz,hzy⟩:=mJ;exact (ag hzy) ▸ hz
    obtain ⟨Sv,b2,lX,hdimv⟩:=LG (by omega) SG' h0G vz
    let:E6 (LZ Sv):=@FO _ (Lk Sv);have wH:Sv.Nonempty:=by
     by_contra au;rw [Fm] at au;have:=FD lX;simp [au] at this
    refine (p99 Sv wH (p23 Sv lX)).2.1.trans ?_;unfold L1;refine HS (fun A=>
     let B:=(b2.symm A).1
     (⟨φ '' B.1,B.2.1.image φ,Lh S G.2.2 (bg ▸ (ai B.1 B.2.2.subset).mp B.2.2)⟩:LZ S))
     (fun A hA=> ?_) (fun _ _ _ _ h=>b2.symm.injective (EW (EW (R.image_injective.mpr ag (E8 Fc h)))))
    have mh:=hdimv (b2.symm A);rw [b2.apply_symm_apply,(ES.mp hA).2] at mh;refine Fj.mpr (ES.mpr ⟨EY _, ?_⟩);dsimp only;exact ⟨by rw [an];omega,
     by rw [hx,FA];exact Fo φ (b2.symm A).2.1,
     by rw [←bg,←aa];exact HB (b2.symm A).1.2.2.subset⟩
   omega
  exact_mod_cast pn
include p20 in
theorem kalai_five_polytope_has_tri_or_quad (S:M (E 5))
  (h0:(0:E 5)∈Fq (U O (W S))):
  ∃ F:R (E 5),F.Nonempty∧E5 O (U O (W S)) F∧
   X F=2∧((EU O F).ncard=3∨(EU O F).ncard=4):=by
 let:E6 (LZ S):=@FO _ (Lk S);by_contra cM;push Not at cM;have io:∀ F:LZ S,X F.1=2 ->5<=L2 S 0 F:=by
  intro F gR;obtain ⟨SF,eSF,b3,ak,hSF_val⟩:=p30 S F.2.1 F.2.2;let:E6 (LZ SF):=@FO _ (Lk SF);have uj:=(p41 SF b3 (ak.symm ▸ gR)).2;rw [p24 S F SF eSF hSF_val 0] at uj;have wZ:L2 S 0 F=(EU O F.1).ncard:=by
   let cB:M (E 5):=SF.filter (·∈EU O F.1)
   have wo:(cB:R (E 5))=EU O F.1:=by
    ext x;simp only [cB,Fj,ES];exact ⟨fun h=>h.2,fun h=>⟨Ga (ak.symm ▸ h),h⟩⟩
   rw [←wo,ID];unfold L2;symm;refine GJ (fun x hx=>(⟨{x},Fs x,
     Lz S (LA F.2.2 ▸ (ES.mp hx).2).1⟩:LZ S))
    (fun x hx=>ES.mpr ⟨EY _,
     ⟨p27 x,FA.mpr (LA F.2.2 ▸ (ES.mp hx).2).2⟩⟩)
    (fun _ _ _ _ h=>R.singleton_eq_singleton_iff.mp (E8 Fc h))
    (fun v hv=>by
     obtain ⟨hd0,dW⟩:=(ES.mp hv).2;obtain ⟨x,hx⟩:=(LC v.2.1).mp hd0;have jv:x∈EU O (U O (W S)):=by
      have:=LA v.2.2;rw [hx,GP] at this;exact (R.ext_iff.mp this x |>.mp rfl).1
     have mI:x∈EU O F.1:=
      (LA F.2.2).symm ▸ ⟨jv,dW (hx ▸ Fz x)⟩
     exact ⟨x,ES.mpr ⟨Ga (ak.symm ▸ mI),mI⟩,EW hx.symm⟩)
  have ⟨hne3,hne4⟩:=cM F.1 F.2.1 F.2.2 gR;omega
 have C9:(L1 S 0:Z)-(L1 S 1:Z)+(L1 S 2:Z)-(L1 S 3:Z)+(L1 S 4:Z)=2:=by
  have h:=p37 S h0;simp only [HF,It,KN,JR,
   show (-1:Z)^2=1 by norm_num,show (-1:Z)^3= -1 by norm_num,
   show (-1:Z)^4=1 by norm_num,show (-1:Z)^5= -1 by norm_num] at h
  linarith
 have rj:L3 S 0 1=2*L1 S 1:=by
  unfold L3 L1;rw [E0 rfl (fun e he=>p66 S e (ES.mp he).2),
   Gd,Fr,Hs]
 have ua:L3 S 1 2=L3 S 0 2:=by
  unfold L3;refine E0 rfl fun F hF=> ?_
  obtain ⟨SF,eSF,b3,ak,hSF_val⟩:=p30 S F.2.1 F.2.2;let:E6 (LZ SF):=@FO _ (Lk SF);rw [←p24 S F SF eSF hSF_val 1,←p24 S F SF eSF hSF_val 0];exact (p41 SF b3 (ak.symm ▸ (ES.mp hF).2)).1.symm
 obtain ⟨hE2,hR⟩:=p142 p20 S h0 rj;have Da:=p143 S h0 ua;obtain ⟨hE4,hI3⟩:=p144 S io;obtain ⟨e9,ga⟩:=p145 S h0;have Dh:2*(L3 S 1 3:Z)-3*(L3 S 0 2:Z)-5*(L3 S 2 3:Z)+15*(L1 S 2:Z)>=0:=by
  let F2:=(E4:M (LZ S)).filter fun F=>X F.1=2
  have Br:0<=F2.sum fun F=>((L2 S 0 F:Z)-5)*((L9 S 3 F:Z)-3):=
   M.sum_nonneg fun F hF=>H3 (by have:=io F (ES.mp hF).2;omega)
    (by have:=(ga F hF).2;omega)
  have dm:F2.sum (fun F=>((L2 S 0 F:Z)-5)*((L9 S 3 F:Z)-3))=
    2*(L3 S 1 3:Z)-3*(L3 S 0 2:Z)-5*(L3 S 2 3:Z)+15*(L1 S 2:Z):=by
   have h1:∀ F∈F2,((L2 S 0 F:Z)-5)*((L9 S 3 F:Z)-3)=
     ((L2 S 0 F*L9 S 3 F:Y):Z)-3*(L2 S 0 F:Z)-5*(L9 S 3 F:Z)+15:=fun _ _=>by push_cast;ring
   rw [E0 rfl h1];simp only [FF,Gj,←Hp,Gd,HD];have pE:(F2.sum fun F=>((L2 S 0 F*L9 S 3 F:Y):Z))=2*(L3 S 1 3:Z):=by exact_mod_cast e9
   have u0:(F2.sum fun F=>(L2 S 0 F:Z))=(L3 S 0 2:Z):=by unfold L3;push_cast;rfl
   have Ee:(F2.sum fun F=>(L9 S 3 F:Z))=(L3 S 2 3:Z):=by rw [p52];push_cast;rfl
   have Ef:(F2.card:Z)=(L1 S 2:Z):=rfl;rw [pE,u0,Ee,Ef];ring
  linarith
 have Di:=p146 S h0;obtain ⟨hI4,hI5⟩:=p147 S h0 e9 ga;linarith [C9,hE2,hR,Da,hE4,hI3,Dh,Di,hI4,hI5]
end
end OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming exposed_eq_convexHull_inter→Lg,isExposed_trans_polytope→Li,extremePoints_exposed_eq→LB,det2_anticomm→LN,angleKey→LS,PFace→L0,edgeGraph→L7,fanTriGraph→L8
open OMA.S_opg_cube_simplex_conjecture OMA.P_opg_cube_simplex_conjecture_R1_H1 in
theorem cube_simplex_H1_of_fan_rigidity (p20:∀ (V:M (E 3))
  (Cm:(0:E 3)∈Fq (U O (W V)))
  (nP:EU O (U O (W V))=(V:R (E 3)))
  (az:{F:R (E 3)//F.Nonempty∧E5 O (U O (W V)) F∧X F=2} ->V)
  (nQ:∀ F,(az F).1∈F.1),
  ∀ u:V ->E 3,IsFlex Fc (L8 V az) u ->IsRigidMotion Fc u):OMA.R_opg_cube_simplex_conjecture_R1.H1:=by
 classical
 intro k vU za;have o7:k=1∨k=2:=by omega
 rcases o7 with rfl | rfl
 ·refine ⟨1,fun n S h1n h2S h3S hirr eh bd=> ?_⟩
  exact OMA.P_opg_cube_simplex_conjecture_R1_H1.case_k_eq_one n S h1n h2S h3S hirr eh bd
 ·refine ⟨5,fun n S _ h6S _ _ _ bd=> ?_⟩
  have b5:S.Nonempty:=M.card_pos.mp (by omega)
  obtain ⟨F5,hF5ne,hF5exp,hF5dim⟩:=
   OMA.P_opg_cube_simplex_conjecture_R1_H1.exists_exposed_face_of_dim_le S 5 bd b5
  let S5:M (OMA.P_opg_cube_simplex_conjecture_R1_H1.E n):=S.filter (·∈F5)
  have iY:U O (S5:R (OMA.P_opg_cube_simplex_conjecture_R1_H1.E n))=F5:=by
   have hc:(S5:R (OMA.P_opg_cube_simplex_conjecture_R1_H1.E n))=(S:R _)∩F5:=by ext x;simp [S5]
   rw [hc];exact (Lg S hF5exp).symm
  have wF:S5.Nonempty:=by
   by_contra au;rw [Fm] at au;rw [au,GS,Gp] at iY;obtain ⟨x,hx⟩:=hF5ne;rw [←iY] at hx;exact hx
  obtain ⟨S',φ,gy,_,ag,_,ai,an,aM⟩:=
   OMA.P_opg_cube_simplex_conjecture_R1_H1.exists_full_dim_iso S5 wF (iY.symm ▸ hF5dim)
  obtain ⟨F',dJ,dg,hF'X,hF'card⟩:=
   OMA.P_opg_cube_simplex_conjecture_R1_H1.kalai_five_polytope_has_tri_or_quad p20 S' gy
  let F:=φ '' F';have s8:E5 O F5 F:=iY ▸ (ai F' dg.subset).mp dg;have aD:E5 O (U O (S:R _)) F:=
   Li S hF5exp s8
  have aF:X F=2:=(an F').trans hF'X;have s6:(EU O F).ncard=(EU O F').ncard:=by
   rw [aM F'];exact Lc _ ag
  refine ⟨F,dJ.image φ,aD,aF, ?_⟩;rcases hF'card with h3 | h4
  ·left;omega
  ·right
   let SF:M (OMA.P_opg_cube_simplex_conjecture_R1_H1.E n):=S.filter (·∈F)
   have ak:U O (SF:R _)=F:=by
    have hc:(SF:R _)=(S:R _)∩F:=by ext x;simp [SF]
    rw [hc];exact (Lg S aD).symm
   rw [←ak];exact OMA.P_opg_cube_simplex_conjecture_R1_H1.faces_iso_cube2_of_dim_two_card_four SF
    (ak.symm ▸ aF) (ak.symm ▸ s6.trans h4)
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
section
private def p13 {α:Type*} (p:E7 α):Setoid α where
 r:=p.SameCycle
 iseqv:=⟨FS p,fun h=>h.symm,fun h1 h2=>h1.trans h2⟩
private def p11 {α:Type*} (a s:E7 α):Setoid α where
 r:=Ft (fun x y=>a x=y∨s x=y)
 iseqv:=Ft.is_equivalence _
private lemma p15 {α:Type*} {r:α ->α ->Prop} {x y z:α}
  (h1:Ft r x y) (h2:Ft r y z):Ft r x z:=
 Jc x y z h1 h2
private lemma p28 {α:Type*} {r:α ->α ->Prop} {x y:α}
  (h:Ft r x y):Ft r y x:=
 Ft.symm x y h
noncomputable def permOrbitCount {α:Type*} (p:E7 α):Y:=
 GR (Ff (p13 p))
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming permOrbitCount→Ma
noncomputable def mapCompCount {α:Type*} (a s:E7 α):Y:=
 GR (Ff (p11 a s))
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming mapCompCount→Mc
private lemma p59 {β:Type*} [J0 β] (ad:β):
  GR {y:β//y≠ad}+1=GR β:=by
 classical
 have _:=FO β;have e:Option {y:β//y≠ad}≃β:=
  {toFun:=fun o=>o.elim ad Fc
   invFun:=fun y=>if h:y=ad then none else some ⟨y,h⟩
   left_inv:=fun o=>by cases o with | none=>simp | some y=>simp [y.2]
   right_inv:=fun y=>by by_cases h:y=ad<;>simp [h] }
 rw [FK,FK,←JB e,Kn]
private lemma p58 {α β:Type*} [J0 α] [J0 β] (f:α ->β)
  (hf:Ie f):GR β<=GR α:=by
 classical
 have _:=FO α;have _:=FO β;rw [FK,FK];exact E6.card_le_of_surjective f hf
private lemma p7 {α:Type*} [E6 α] (p:E7 α) (x y:α):
  p.SameCycle x y↔∃ n:Y,(p^n) x=y:=by
 constructor
 ·rintro ⟨m,rfl⟩
  let yM:=orderOf p;have xP:0<yM:=K6 p;let r:Y:=Int.toNat (m%(yM:Z));have hr:(r:Z)=m%(yM:Z):=
   Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
  refine ⟨r, ?_⟩;have t4:(p^(yM:Z))=1:=by rw [Jy,JG]
  have ej:p^m=p^(r:Z):=by
   conv_lhs=>rw [←Int.mul_ediv_add_emod m (yM:Z),zpow_add,zpow_mul,t4,one_zpow,HQ,←hr]
  rw [←Jy,←ej]
 ·rintro ⟨n,rfl⟩;exact ⟨(n:Z),by simp [Jy]⟩
private lemma p12 {α:Type*} [E6 α] (p:E7 α)
  (S:M α) (s:S):∃ k:Y,0<k∧(p^k) s.1∈S:=by
 refine ⟨orderOf p,K6 p, ?_⟩;rw [JG,Kv,Ke];exact s.2
noncomputable def firstReturn {α:Type*} [E6 α] (p:E7 α) (S:M α):
  E7 S:=by
 classical
 let rt:S ->Y:=fun s=>IU (p12 p S s)
 have rC:∀ s:S,0<rt s:=fun s=>(Hq (p12 p S s)).1
 have rA:∀ s:S,(p^rt s) s.1∈S:=fun s=>(Hq (p12 p S s)).2
 have rB:∀ (s:S) (k:Y),0<k ->k<rt s ->(p^k) s.1∉S:=fun s k hk a3 aj=>
  Ip (p12 p S s) a3 ⟨hk,aj⟩
 let f:S ->S:=fun s=>⟨(p^rt s) s.1,rA s⟩
 have ub:Fe f:=by
  intro s₁ s₂ aq;have bV:(p^rt s₁) s₁.1=(p^rt s₂) s₂.1:=E8 Fc aq;have qv:∀ (a b:S),(p^rt a) a.1=(p^rt b) b.1 ->rt a<=rt b ->a=b:=by
   intro a b al b4;have An:=rC a;by_cases a3:rt a<rt b
   ·exfalso
    have bA:(p^(rt b-rt a)) b.1=a.1:=by
     apply (p^rt a).injective;change ((p^rt a)*(p^(rt b-rt a))) b.1=(p^rt a) a.1;rw [←IQ,show rt a+(rt b-rt a)=rt b by omega]
     exact al.symm
    exact rB b (rt b-rt a) (by omega) (by omega) (bA ▸ a.2)
   ·have AS:rt a=rt b:=le_antisymm b4 (not_lt.mp a3)
    rw [AS] at al;exact EW ((p^rt b).injective al)
  rcases le_total (rt s₁) (rt s₂) with h | h
  ·exact qv s₁ s₂ bV h
  ·exact (qv s₂ s₁ bV.symm h).symm
 exact Gh f (J0.injective_iff_bijective.mp ub)
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming firstReturn→Me
private lemma p8 {α:Type*} [E6 α] (p:E7 α) (S:M α)
  (s:S) (k:Y) (hk:0<k) (aj:(p^k) s.1∈S)
  (pj:∀ j,0<j ->j<k ->(p^j) s.1∉S):
  (Me p S s).1=(p^k) s.1:=by
 classical
 have xg:IU (p12 p S s)=k:=by
  apply le_antisymm
  ·exact Nat.find_min' _ ⟨hk,aj⟩
  ·by_contra a3;push Not at a3
   have bR:=Hq (p12 p S s);exact pj _ bR.1 a3 bR.2
 change (p^IU (p12 p S s)) s.1=(p^k) s.1;rw [xg]
private lemma p44 {α:Type*} [E6 α] (p:E7 α)
  (S:M α) (s₁ s₂:S):
  (Me p S).SameCycle s₁ s₂↔p.SameCycle s₁.1 s₂.1:=by
 classical
 constructor
 ·intro pF
  obtain ⟨n,rfl⟩:=(p7 (Me p S) s₁ s₂).mp pF;have aR:∀ s:S,p.SameCycle s.1 (Me p S s).1:=fun s=>
   ⟨(IU (p12 p S s):Z),by simp [Me,Jy]⟩
  have ej:∀ m:Y,p.SameCycle s₁.1 ((Me p S^m) s₁).1:=by
   intro m;induction m with
   | zero=>exact FS p s₁.1
   | succ m ih=>
    have:((Me p S^(m+1)) s₁).1=(Me p S ((Me p S^m) s₁)).1:=by
     rw [Gv];rfl
    rw [this];exact ih.trans (aR _)
  exact ej n
 ·intro pF
  obtain ⟨n,hn⟩:=(p7 p s₁.1 s₂.1).mp pF;have qv:∀ n:Y,∀ a b:S,(p^n) a.1=b.1 ->(Me p S).SameCycle a b:=by
   intro n;induction n using JJ with
   | _ n ih=>
    intro a b al;by_cases CE:n=0
    ·subst CE;simp only [KN,Kv,Ke] at al
     rw [EW al]
    ·let r:=IU (p12 p S a)
     have BH:0<r:=(Hq (p12 p S a)).1;have CK:r<=n:=Nat.find_min' _ ⟨Nat.pos_of_ne_zero CE,al.symm ▸ b.2⟩;have BI:(p^(n-r)) (Me p S a).1=b.1:=by
      change ((p^(n-r))*(p^r)) a.1=b.1;rw [←IQ,show n-r+r=n by omega];exact al
     exact E7.SameCycle.trans ⟨1,by simp⟩
      (ih (n-r) (by omega) (Me p S a) b BI)
  exact qv n s₁ s₂ hn
private lemma p39 {α β:Type*} [E6 α] [E6 β]
  (e:α≃β) (p:E7 α) (q:E7 β) (h:∀ x,e (p x)=q (e x)):
  Ma p=Ma q:=by
 have ej:∀ n:Y,∀ x:α,e ((p^n) x)=(q^n) (e x):=by
  intro n;induction n with
  | zero=>intro x;simp
  | succ n ih=>intro x;rw [Gv,Gv];dsimp only [E9];rw [h,ih]
 have pF:∀ x y:α,p.SameCycle x y↔q.SameCycle (e x) (e y):=fun x y=>by
  rw [p7,p7];exact ⟨fun ⟨n,hn⟩=>⟨n,by rw [←ej,hn]⟩,fun ⟨n,hn⟩=>⟨n,e.injective (by rw [ej,hn])⟩⟩
 exact GM (Ff.congr e (fun {a b}=>pF a b))
private lemma p84 {α β:Type*} [E6 α] [E6 β]
  (e:α≃β) (a₁ s₁:E7 α) (a₂ s₂:E7 β)
  (ha:∀ x,e (a₁ x)=a₂ (e x)) (hs:∀ x,e (s₁ x)=s₂ (e x)):
  Mc a₁ s₁=Mc a₂ s₂:=by
 have hR:∀ x y:α,(p11 a₁ s₁).r x y↔(p11 a₂ s₂).r (e x) (e y):=by
  intro x y;constructor
  ·intro h;induction h with
   | rel u v dV=>exact F0 _ _ (by rcases dV with rfl | rfl;exact FI (ha u).symm;exact FE (hs u).symm)
   | refl _=>exact Hf _
   | symm _ _ _ ih=>exact p28 ih
   | trans _ _ _ _ _ ih1 ih2=>exact p15 ih1 ih2
  ·intro h
   have o4:∀ u v:β,(p11 a₂ s₂).r u v ->(p11 a₁ s₁).r (e.symm u) (e.symm v):=by
    intro u v dV;induction dV with
    | rel p q hpq=>
     refine F0 _ _ ?_;rcases hpq with rfl | rfl
     ·left;apply e.injective;rw [ha,e.apply_symm_apply,e.apply_symm_apply]
     ·right;apply e.injective;rw [hs,e.apply_symm_apply,e.apply_symm_apply]
    | refl _=>exact Hf _
    | symm _ _ _ ih=>exact p28 ih
    | trans _ _ _ _ _ ih1 ih2=>exact p15 ih1 ih2
   simpa using o4 (e x) (e y) h
 exact GM (Ff.congr e (fun {a b}=>hR a b))
private lemma p60 {α:Type*} [E6 α] (p:E7 α)
  (S:M α) (xz:∀ d:α,∃ s:S,p.SameCycle d s.1):
  Ma (Me p S)=Ma p:=by
 let f:Ff (p13 (Me p S)) ->Ff (p13 p):=
  Jl (fun s:S=>Gg (p13 p) s.1)
   (fun _ _ h=>F7 ((p44 p S _ _).mp h))
 have e3:Go f:=by
  refine ⟨fun q₁ q₂=>Ff.inductionOn₂ q₁ q₂ fun s₁ s₂ aq=>
   F7 ((p44 p S s₁ s₂).mpr (GD aq)),
   fun q=>HL q fun d=> ?_⟩
  obtain ⟨s,hds⟩:=xz d;exact ⟨Gg _ s,F7 hds.symm⟩
 exact GM (Gh f e3)
private lemma p46 {α:Type*} [E6 α] (p:E7 α)
  (S:M α) (ad:α)
  (e7:∀ s:S,¬p.SameCycle ad s.1)
  (ya:∀ d:α,¬p.SameCycle ad d ->∃ s:S,p.SameCycle d s.1):
  Ma (Me p S)+1=Ma p:=by
 let yN:Ff (p13 p):=Gg (p13 p) ad;let f:Ff (p13 (Me p S)) ->{q:Ff (p13 p)//q≠yN}:=
  Jl (fun s:S=>⟨Gg (p13 p) s.1,fun h=>e7 s (GD h.symm)⟩)
   (fun _ _ h=>EW (F7 ((p44 p S _ _).mp h)))
 have e3:Go f:=by
  refine ⟨fun q₁ q₂=>Ff.inductionOn₂ q₁ q₂ fun s₁ s₂ aq=>
   F7 ((p44 p S s₁ s₂).mpr (GD (E8 Fc aq))),
   fun ⟨q,hq⟩=>HL q (fun d hq=> ?_) hq⟩
  have DZ:¬p.SameCycle ad d:=fun h=>hq (F7 h.symm)
  obtain ⟨s,hds⟩:=ya d DZ;exact ⟨Gg _ s,EW (F7 hds.symm)⟩
 unfold Ma;rw [GM (Gh f e3)];exact p59 yN
private lemma p87 {α:Type*} [E6 α] [Gq α]
  (p:E7 α) {a b:α} (al:¬p.SameCycle a b):
  Ma (IX a b*p)+1=Ma p:=by
 let q:=IX a b*p;have bh:∀ x:α,¬p.SameCycle a x ->¬p.SameCycle b x→
   ∀ y:α,q.SameCycle x y↔p.SameCycle x y:=by
  intro x ic tN;have aR:∀ k:Y,(q^k) x=(p^k) x:=by
   intro k;induction k with
   | zero=>simp
   | succ k ih=>
    rw [Gv,Gv];dsimp only [E9];rw [ih];have xR:p ((p^k) x)≠a:=fun h=>ic (Hi
     ((p7 p x a).mpr ⟨k+1,by rw [Gv];exact h⟩))
    have D5:p ((p^k) x)≠b:=fun h=>tN (Hi
     ((p7 p x b).mpr ⟨k+1,by rw [Gv];exact h⟩))
    exact Hu xR D5
  intro y;rw [p7,p7];simp_rw [aR]
 have kw:∀ (u:α),∀ k:Y,
   (∀ j,0<j ->j<=k ->(p^j) u≠a∧(p^j) u≠b) ->(q^k) u=(p^k) u:=by
  intro u k havoid;induction k with
  | zero=>simp
  | succ k ih=>
   rw [Gv,Gv];dsimp only [E9];rw [ih (fun j hj1 hj2=>havoid j hj1 (by omega))]
   have qw:=havoid (k+1) (by omega) (le_refl _);rw [Gv] at qw
   exact Hu qw.1 qw.2
 have lx:∀ (u v x:α),(u=a∧v=b∨u=b∧v=a) ->p.SameCycle u x ->q.SameCycle u x:=by
  classical
  intro u v x dV BT;have Bu:¬p.SameCycle u v:=by rcases dV with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩;exact al;exact fun h=>al h.symm
  obtain ⟨n,hn⟩:=(p7 p u x).mp BT;let k:=IU (⟨n,hn⟩:∃ m,(p^m) u=x);have hk:(p^k) u=x:=Hq (⟨n,hn⟩:∃ m,(p^m) u=x);by_cases CU:x=u
  ·rw [CU]
  ·have xJ:∀ j,0<j ->j<k ->(p^j) u≠u:=fun j hj1 hj2 aq=>by
    have ax:(p^(k-j)) u=x:=by
     rw [←hk];conv_rhs=>rw [show k=(k-j)+j by omega,IQ]
     dsimp only [E9];rw [aq]
    exact Ip (⟨n,hn⟩:∃ m,(p^m) u=x) (by omega) ax
   have sy:∀ j,(p^j) u≠v:=fun j aq=>Bu ((p7 p u v).mpr ⟨j,aq⟩)
   have aq:=kw u k (fun j hj1 hj2=>by
    have Cz:(p^j) u≠u:=if nf:j=k then nf ▸ hk.symm ▸ CU else xJ j hj1 (by omega)
    rcases dV with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    ·exact ⟨Cz,sy j⟩
    ·exact ⟨sy j,Cz⟩)
   exact (p7 q u x).mpr ⟨k,aq.trans hk⟩
 have x3:q.SameCycle a b:=
  (lx a b (p⁻¹ a) (FI ⟨rfl,rfl⟩) ⟨-1,by simp⟩).trans ⟨1,by change IX a b (p (p⁻¹ a))=b;simp⟩
 have bB:∀ x:α,(p.SameCycle a x∨p.SameCycle b x) ->q.SameCycle a x:=by
  rintro x (ic | tN)
  ·exact lx a b x (FI ⟨rfl,rfl⟩) ic
  ·exact x3.trans (lx b a x (FE ⟨rfl,rfl⟩) tN)
 classical
 let qb:Ff (p13 p):=Gg (p13 p) b;let f:Ff (p13 q) ->{c:Ff (p13 p)//c≠qb}:=
  Jl (fun x=>
   if h:p.SameCycle b x then ⟨Gg (p13 p) a,fun aq=>al (GD aq)⟩
   else ⟨Gg (p13 p) x,fun aq=>h (GD aq.symm)⟩)
   (fun x y ek=>by
    apply EW
    split_ifs with hx hy hy
    ·rfl
    ·apply F7
     have uW:q.SameCycle a y:=(bB x (FE hx)).trans ek;by_contra ru;exact ru ((bh y ru hy a).mp uW.symm).symm
    ·apply F7
     have BC:q.SameCycle a x:=(bB y (FE hy)).trans ek.symm;by_contra h;have xG:¬p.SameCycle a x:=fun h'=>h h'.symm
     exact xG ((bh x xG hx a).mp BC.symm).symm
    ·apply F7
     by_cases ic:p.SameCycle a x
     ·by_contra ru
      have uW:q.SameCycle a y:=(bB x (FI ic)).trans ek;have sw:¬p.SameCycle a y:=fun h=>ru (ic.symm.trans h)
      exact sw ((bh y sw hy a).mp uW.symm).symm
     ·exact (bh x ic hx y).mp ek)
 have e3:Go f:=by
  refine ⟨fun c₁ c₂=>Ff.inductionOn₂ c₁ c₂ fun x y aq=> ?_,
   fun ⟨c,hc⟩=>HL c (fun x hx=> ?_) hc⟩
  ·have bV:=E8 Fc aq
   simp only [f,Ff.lift_mk] at bV;apply F7
   split_ifs at bV with hx hy hy
   ·exact (bB x (FE hx)).symm.trans (bB y (FE hy))
   ·exact (bB x (FE hx)).symm.trans (bB y (FI (GD bV)))
   ·exact (bB x (FI (GD bV.symm))).symm.trans (bB y (FE hy))
   ·have xX:p.SameCycle x y:=GD bV
    by_cases ic:p.SameCycle a x
    ·exact (bB x (FI ic)).symm.trans (bB y (FI (ic.trans xX)))
    ·exact (bh x ic hx y).mpr xX
  ·have Bp:¬p.SameCycle b x:=fun h=>hx (F7 h.symm)
   refine ⟨Gg _ x,EW ?_⟩;simp only [f,Ff.lift_mk,dif_neg Bp]
 unfold Ma;rw [GM (Gh f e3)];exact p59 qb
private lemma p161 {α:Type*} [E6 α] [Gq α]
  (p:E7 α) {a b:α} (ar:a≠b) (al:p.SameCycle a b):
  Ma (IX a b*p)=Ma p+1:=by
 classical
 let q:=IX a b*p;have cS:¬q.SameCycle a b:=by
  obtain ⟨n,hn⟩:=(p7 p a b).mp al;let k:=IU (⟨n,hn⟩:∃ m,(p^m) a=b);have hk:(p^k) a=b:=Hq (⟨n,hn⟩:∃ m,(p^m) a=b);have o9:0<k:=by by_contra h0;have:k=0:=(by omega);rw [this] at hk;exact ar hk
  have ki:∀ j,j<k ->(p^j) a≠b:=fun j hj aq=>Ip (⟨n,hn⟩:∃ m,(p^m) a=b) hj aq
  have mx:∀ j,0<j ->j<k ->(p^j) a≠a:=fun j hj1 hj2 aq=>by
   have ax:(p^(k-j)) a=b:=by
    rw [←hk];conv_rhs=>rw [show k=(k-j)+j by omega,IQ]
    dsimp only [E9];rw [aq]
   exact Ip (⟨n,hn⟩:∃ m,(p^m) a=b) (by omega) ax
  have sB:∀ j,j<k ->(q^j) a=(p^j) a:=by
   intro j;induction j with
   | zero=>intro _;simp
   | succ j ih=>
    intro hj;rw [Gv,Gv];dsimp only [E9];rw [ih (by omega)]
    exact Hu (by have:=mx (j+1) (by omega) hj;rwa [Gv] at this)
     (by have:=ki (j+1) hj;rwa [Gv] at this)
  have BB:(q^k) a=a:=by
   rw [show k=(k-1)+1 by omega,Gv];dsimp only [E9]
   rw [sB (k-1) (by omega)]
   have xS:p ((p^(k-1)) a)=b:=by rw [←hk,show k=(k-1)+1 by omega,Gv];rfl
   change IX a b (p ((p^(k-1)) a))=a;rw [xS,Equiv.swap_apply_right]
  have uU:∀ m:Y,(q^m) a=(q^(m%k)) a:=by
   intro m;have t4:∀ c:Y,(q^(c*k)) a=a:=by
    intro c;induction c with
    | zero=>simp
    | succ c ih=>rw [show (c+1)*k=c*k+k by ring,IQ];dsimp only [E9];rw [BB,ih]
   conv_lhs=>rw [←K8 m k,Hs k (m/k),IQ]
   dsimp only [E9];rw [show (q^(m/k*k)) ((q^(m%k)) a)=(q^(m%k)) ((q^(m/k*k)) a) by
    rw [←E9,←E9,←IQ,←IQ,H0],t4]
  intro hqab;obtain ⟨m,hm⟩:=(p7 q a b).mp hqab;rw [uU m,sB (m%k) (JC m o9)] at hm;exact ki (m%k) (JC m o9) hm
 have xQ:IX a b*q=p:=by dsimp only [q];rw [←Jj,Equiv.swap_mul_self,HQ]
 have h:=p87 q cS;rw [xQ] at h;exact h.symm
private lemma p123 {T:Type*} [E6 T] [Gq T]
  (αT σT:E7 T) (a:T)
  (mL:∀ x,αT (αT x)=x) (yE:∀ x,αT x≠x)
  (fe:∀ x,¬σT.SameCycle x (αT x))
  (Ae:2*Mc αT σT+Ma αT<=Ma σT+Ma (σT*αT)):
  let b:=αT a;let S':M T:=(E4.erase a).erase b
  2*Mc (Me αT S') (Me σT S')+Ma (Me αT S')≤
   Ma (Me σT S')+Ma (Me σT S'*Me αT S'):=by
 classical
 intro b S';let bj:=σT*αT;let cX:=Me αT S';let cs:=Me σT S';let h8:=cs*cX;change 2*Mc cX cs+Ma cX<=Ma cs+Ma h8;change 2*Mc αT σT+Ma αT<=Ma σT+Ma bj at Ae;have kV:a≠b:=(yE a).symm;have dv:αT a=b:=rfl;have cU:αT b=a:=mL a;have cP:¬σT.SameCycle a b:=fe a;have dk:∀ x∈S',αT x∈S':=fun x hx=>by
  simp only [S',EX,EY,and_true] at hx ⊢;exact ⟨fun h=>hx.2 (by have:=E8 αT h;rwa [mL,cU] at this),
   fun h=>hx.1 (by have:=E8 αT h;rwa [mL] at this)⟩
 have cf:∀ y:S',(cX y).1=αT y.1:=fun y=>by
  simpa using p8 αT S' y 1 (by omega) (by simpa using dk y.1 y.2) (fun j h1 h2=>by omega)
 have bI:∀ y:S',(cs y).1=
   if σT y.1=a then σT a else if σT y.1=b then σT b else σT y.1:=fun y=>by
  have B6:y.1≠a:=(EX.mp (EX.mp y.2).2).1;have B7:y.1≠b:=(EX.mp y.2).1
  split_ifs with h1 h2
  ·have jz:σT a∈S':=EX.mpr
    ⟨fun h=>cP ⟨1,by simpa using h⟩,
    EX.mpr ⟨fun h=>B6 (σT.injective (h1.trans h.symm)),EY _⟩⟩
   have gz:(σT^2) y.1=σT a:=by rw [sq];dsimp only [E9];rw [h1]
   rw [p8 σT S' y 2 (by omega) (gz.symm ▸ jz) (fun j hj1 hj2=>by
    have:j=1:=(by omega);subst this;simp [S',h1]),gz]
  ·have jA:σT b∈S':=EX.mpr
    ⟨fun h=>B7 (σT.injective (h2.trans h.symm)),
    EX.mpr ⟨fun h=>cP (Hi ⟨1,by simpa using h⟩),EY _⟩⟩
   have gz:(σT^2) y.1=σT b:=by rw [sq];dsimp only [E9];rw [h2]
   rw [p8 σT S' y 2 (by omega) (gz.symm ▸ jA) (fun j hj1 hj2=>by
    have:j=1:=(by omega);subst this;simp [S',h2]),gz]
  ·simpa using p8 σT S' y 1 (by omega) (by simpa [S'] using ⟨h2,h1⟩) (fun j h1 h2=>by omega)
 have yS:Ma cX+1=Ma αT:=
  p46 αT S' a (fun s pF=>by
   obtain ⟨n,hn⟩:=(p7 αT a s.1).mp pF;have h2:∀ m,(αT^m) a=a∨(αT^m) a=b:=fun m=>by
    induction m with
    | zero=>left;simp
    | succ m ih=>
     rw [Gv];dsimp only [E9];rcases ih with h | h<;>rw [h]
     ·right;rfl
     ·left;exact cU
   rcases h2 n with h | h
   ·exact (EX.mp (EX.mp s.2).2).1 (hn.symm.trans h)
   ·exact (EX.mp s.2).1 (hn.symm.trans h))
   (fun d hd=>⟨⟨d,EX.mpr ⟨fun h=>hd (h ▸ ⟨1,by simp [b]⟩),
    EX.mpr ⟨fun h=>hd (h ▸ FS _ _),EY _⟩⟩⟩,
    FS _ _⟩)
 let RT:=(p11 αT σT).r;let RS:=(p11 cX cs).r;have tr:∀ x y:S',RS x y ->RT x.1 y.1:=by
  intro x y h;induction h with
  | rel u v dV=>
   rcases dV with rfl | rfl
   ·exact F0 _ _ (FI (cf u).symm)
   ·rw [bI u];split_ifs with h1 h2
    ·exact p15 (F0 _ _ (FE h1)) (F0 _ _ (FE rfl))
    ·exact p15 (F0 _ _ (FE h2)) (F0 _ _ (FE rfl))
    ·exact F0 _ _ (FE rfl)
  | refl _=>exact Hf _
  | symm _ _ _ ih=>exact p28 ih
  | trans _ _ _ _ _ ih1 ih2=>exact p15 ih1 ih2
 have l4:∀ x y:S',RT x.1 y.1 ->¬RT a x.1 ->RS x y:=by
  intro x y ek pl;have o4:∀ u v:T,RT u v ->¬RT a u ->∀ (hu:u∈S') (hv:v∈S'),RS ⟨u,hu⟩ ⟨v,hv⟩:=by
   intro u v dV;induction dV with
   | rel p q hpq=>
    intro hnap hp hq;rcases hpq with rfl | rfl
    ·exact F0 _ _ (FI (EW (cf ⟨p,hp⟩)))
    ·refine F0 _ _ (FE (EW ?_))
     rw [bI ⟨p,hp⟩,Gz (fun h=>hnap (p28 (F0 _ _ (FE h)))),
      Gz (fun h=>hnap (p15 (F0 _ _ (FI dv)) (p28 (F0 _ _ (FE h)))))]
   | refl _=>intro _ _ _;exact Hf _
   | symm _ _ hpq ih=>intro pm hq hp;exact p28 (ih (fun h=>pm (p15 h hpq)) hp hq)
   | trans p q r hpq _ ih1 ih2=>
    intro hnap hp hr;have pm:¬RT a q:=fun h=>hnap (p15 h (p28 hpq))
    have hq:q∈S':=EX.mpr ⟨fun h=>pm (h ▸ F0 _ _ (FI dv)),
     EX.mpr ⟨fun h=>pm (h ▸ Hf a),EY _⟩⟩
    exact p15 (ih1 hnap hp hq) (ih2 pm hq hr)
  exact o4 x.1 y.1 ek pl x.2 y.2
 let qa:Ff (p11 αT σT):=Gg _ a;have kk:∀ q:{q:Ff (p11 αT σT)//q≠qa},KG q.1∈S':=by
  intro ⟨q,hq⟩;have pl:¬RT a (KG q):=fun h=>hq (by rw [←La q];exact F7 (p28 h))
  exact EX.mpr ⟨fun h=>pl (h ▸ F0 _ _ (FI dv)),
   EX.mpr ⟨fun h=>pl (h ▸ Hf a),EY _⟩⟩
 let eg:{q:Ff (p11 αT σT)//q≠qa} ->Ff (p11 cX cs):=
  fun q=>Gg _ ⟨KG q.1,kk q⟩
 have cK:∀ (s:S') (h:Gg (p11 αT σT) s.1≠qa),
   eg ⟨Gg _ s.1,h⟩=Gg _ s:=fun s h=>by
  have pl:¬RT a s.1:=fun hr=>h (F7 (p28 hr))
  have CL:RT (KG (Gg (p11 αT σT) s.1)) s.1:=
   GD (La _)
  exact F7 (l4 ⟨_,kk ⟨_,h⟩⟩ s CL (fun hr=>pl (p15 hr CL)))
 have c3:∀ s:S',RT a s.1→
   (∃ ha:σT a∈S',RS ⟨σT a,ha⟩ s)∨(∃ hb:σT b∈S',RS ⟨σT b,hb⟩ s):=by
  let fy:T ->Prop:=fun u=>u=a∨u=b∨∃ hu:u∈S',
   (∃ ha:σT a∈S',RS ⟨σT a,ha⟩ ⟨u,hu⟩)∨(∃ hb:σT b∈S',RS ⟨σT b,hb⟩ ⟨u,hu⟩)
  have gS:∀ u v:T,(αT u=v∨σT u=v) ->fy u ->fy v:=by
   intro u v dV hu;rcases dV with rfl | rfl
   ·rcases hu with rfl | rfl | ⟨huS,hr⟩
    ·right;left;rfl
    ·left;exact cU
    ·refine FE (FE ⟨dk u huS, ?_⟩)
     have aR:RS ⟨u,huS⟩ ⟨αT u,dk u huS⟩:=F0 _ _ (FI (EW (cf ⟨u,huS⟩)));rcases hr with ⟨ha,h⟩ | ⟨hb,h⟩
     ·exact FI ⟨ha,p15 h aR⟩
     ·exact FE ⟨hb,p15 h aR⟩
   ·rcases hu with hua | hub | ⟨huS,hr⟩
    ·rw [hua];by_cases h1:σT a=a
     ·exact FI h1
     ·have h9:σT a∈S':=EX.mpr ⟨fun h=>cP ⟨1,by simpa using h⟩,EX.mpr ⟨h1,EY _⟩⟩
      exact FE (FE ⟨h9,FI ⟨h9,Hf _⟩⟩)
    ·rw [hub];by_cases h2:σT b=b
     ·exact FE (FI h2)
     ·have fu:σT b∈S':=EX.mpr ⟨h2,EX.mpr ⟨fun h=>cP (Hi ⟨1,by simpa using h⟩),EY _⟩⟩
      exact FE (FE ⟨fu,FE ⟨fu,Hf _⟩⟩)
    ·by_cases h1:σT u=a
     ·exact FI h1
     ·by_cases h2:σT u=b
      ·exact FE (FI h2)
      ·have qC:σT u∈S':=EX.mpr ⟨h2,EX.mpr ⟨h1,EY _⟩⟩
       refine FE (FE ⟨qC, ?_⟩);have aR:RS ⟨u,huS⟩ ⟨σT u,qC⟩:=
        F0 _ _ (FE (EW (by rw [bI ⟨u,huS⟩,Gz h1,Gz h2])))
       rcases hr with ⟨ha,h⟩ | ⟨hb,h⟩
       ·exact FI ⟨ha,p15 h aR⟩
       ·exact FE ⟨hb,p15 h aR⟩
  have aR:∀ u v:T,(αT u=v∨σT u=v) ->(fy u↔fy v):=fun u v dV=>⟨gS u v dV,by
   intro hv;rcases dV with rfl | rfl
   ·exact gS (αT u) u (FI (mL u)) hv
   ·let n:=orderOf σT;have hn:0<n:=K6 σT
    have hp:∀ k w,fy w ->fy ((σT^k) w):=fun k=>by
     induction k with
     | zero=>intro w hw;simpa using hw
     | succ k ih=>intro w hw;rw [Gv];exact gS _ _ (FE rfl) (ih w hw)
    have pO:(σT^(n-1)) (σT u)=u:=by
     change ((σT^(n-1))*(σT^1)) u=u;rw [←IQ,show n-1+1=n by omega,JG];rfl
    rw [←pO];exact hp (n-1) (σT u) hv⟩
  have o4:∀ u v:T,RT u v ->(fy u↔fy v):=fun u v h=>by
   induction h with
   | rel p q hpq=>exact aR p q hpq
   | refl _=>exact Iff.rfl
   | symm _ _ _ ih=>exact ih.symm
   | trans _ _ _ _ _ ih1 ih2=>exact ih1.trans ih2
  intro s hs;rcases (o4 a s.1 hs).mp (FI rfl) with h1 | h2 | ⟨_,hr⟩
  ·exact ((EX.mp (EX.mp s.2).2).1 h1).elim
  ·exact ((EX.mp s.2).1 h2).elim
  ·exact hr
 have ec:GR (Option {q:Ff (p11 αT σT)//q≠qa})=Mc αT σT:=by
  have _:=FO (Ff (p11 αT σT));have h1:=p59 qa;rw [FK,Kn,←FK];exact h1
 have k4:GR (Option (Option {q:Ff (p11 αT σT)//q≠qa}))=Mc αT σT+1:=by
  have _:=FO (Ff (p11 αT σT));rw [FK,Kn,←FK,ec]
 by_cases f8:σT a=a
 ·by_cases fn:σT b=b
  ·
   have yV:Mc cX cs+1=Mc αT σT:=by
    have sz:∀ s:S',¬RT a s.1:=fun s ic=>by
     rcases c3 s ic with ⟨h9,_⟩ | ⟨fu,_⟩
     ·rw [f8] at h9;exact (EX.mp (EX.mp h9).2).1 rfl
     ·rw [fn] at fu;exact (EX.mp fu).1 rfl
    let g:Ff (p11 cX cs) ->{q:Ff (p11 αT σT)//q≠qa}:=
     Jl (fun s:S'=>⟨Gg _ s.1,fun h=>sz s (GD h.symm)⟩)
      (fun _ _ h=>EW (F7 (tr _ _ h)))
    have e3:Go g:=
     ⟨fun c₁ c₂=>Ff.inductionOn₂ c₁ c₂ fun s₁ s₂ aq=>
      F7 (l4 s₁ s₂ (GD (E8 Fc aq)) (sz s₁)),
     fun q=>⟨eg q,EW (La q.1)⟩⟩
    unfold Mc;rw [GM (Gh g e3)];exact p59 qa
   have l6:Ma cs+2=Ma σT:=by
    let aN:M T:=E4.erase a;have h1:Ma (Me σT aN)+1=Ma σT:=
     p46 σT aN a
      (fun s h=>by
             obtain ⟨n,hn⟩:=(p7 σT a s.1).mp h
             have hf:∀ m,(σT^m) a=a:=fun m=>by
              induction m with | zero=>simp | succ m ih=>rw [Gv];dsimp only [E9];rw [ih,f8]
             exact (EX.mp s.2).1 (hn.symm.trans (hf n)))
      (fun d hd=>⟨⟨d,EX.mpr ⟨fun h=>hd (h ▸ FS _ _),EY _⟩⟩,FS _ _⟩)
    let dI:aN:=⟨b,EX.mpr ⟨kV.symm,EY b⟩⟩;have m1:Me σT aN dI=dI:=EW (by
     simpa [dI,fn] using p8 σT aN dI 1 (by omega) (by simpa [dI,fn] using dI.2) (fun j h1 h2=>by omega))
    let iK:M aN:=E4.erase dI;have h2:Ma (Me (Me σT aN) iK)+1=Ma (Me σT aN):=
     p46 (Me σT aN) iK dI
      (fun s h=>by
             obtain ⟨n,hn⟩:=(p7 (Me σT aN) dI s.1).mp h
             have hf:∀ m,(Me σT aN^m) dI=dI:=fun m=>by
              induction m with | zero=>simp | succ m ih=>rw [Gv];dsimp only [E9];rw [ih,m1]
             exact (EX.mp s.2).1 (hn.symm.trans (hf n)))
      (fun d hd=>⟨⟨d,EX.mpr ⟨fun h=>hd (h ▸ FS _ _),EY _⟩⟩,FS _ _⟩)
    let bu:S'≃iK:=
     {toFun:=fun x=>⟨⟨x.1,(EX.mp x.2).2⟩,EX.mpr ⟨fun h=>(EX.mp x.2).1 (E8 Fc h),EY _⟩⟩
      invFun:=fun y=>⟨y.1.1,EX.mpr ⟨fun h=>(EX.mp y.2).1 (EW h),y.1.2⟩⟩
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
    have en:∀ x:S',bu (cs x)=Me (Me σT aN) iK (bu x):=fun x=>by
     apply EW;apply EW;have mK:σT x.1≠a:=fun h=>(EX.mp (EX.mp x.2).2).1 (σT.injective (h.trans f8.symm))
     have qD:σT x.1≠b:=fun h=>(EX.mp x.2).1 (σT.injective (h.trans fn.symm))
     have pE:(Me σT aN (bu x).1).1=σT x.1:=by
      simpa [bu] using p8 σT aN (bu x).1 1 (by omega) (by simpa [aN,bu] using mK) (fun j h1 h2=>by omega)
     have u0:(Me (Me σT aN) iK (bu x)).1=Me σT aN (bu x).1:=by
      have hm:(Me σT aN^1) (bu x).1∈iK:=by
       simp only [JR,iK,EX,EY,and_true];intro h;exact qD (pE ▸ E8 Fc h)
      simpa using p8 (Me σT aN) iK (bu x) 1 (by omega) hm (fun j h1 h2=>by omega)
     change (cs x).1=(Me (Me σT aN) iK (bu x)).1.1;rw [u0,pE,bI x,Gz mK,Gz qD]
    rw [p39 bu cs _ en];omega
   have qI:Ma h8+1=Ma bj:=by
    have yK:bj a=b:=by dsimp only [bj,E9];rw [dv,fn]
    have Ck:bj b=a:=by dsimp only [bj,E9];rw [cU,f8]
    have cg:h8=Me bj S':=by
     ext y;change (cs (cX y)).1=(Me bj S' y).1;have v7:=dk y.1 y.2;have lJ:σT (αT y.1)≠a:=fun h=>(EX.mp (EX.mp v7).2).1 (σT.injective (h.trans f8.symm))
     have iI:σT (αT y.1)≠b:=fun h=>(EX.mp v7).1 (σT.injective (h.trans fn.symm))
     have o0:(Me bj S' y).1=bj y.1:=by
      simpa [bj] using p8 bj S' y 1 (by omega) (by simpa [S',bj] using ⟨iI,lJ⟩) (fun j h1 h2=>by omega)
     rw [o0,bI (cX y),cf y,Gz lJ,Gz iI];rfl
    rw [cg];refine p46 bj S' a (fun s h=> ?_) (fun d hd=>
     ⟨⟨d,EX.mpr ⟨fun h=>hd (h ▸ ⟨1,by simpa using yK⟩),
      EX.mpr ⟨fun h=>hd (h ▸ FS _ _),EY _⟩⟩⟩,FS _ _⟩)
    obtain ⟨n,hn⟩:=(p7 bj a s.1).mp h;have h2:∀ m,(bj^m) a=a∨(bj^m) a=b:=fun m=>by
     induction m with
     | zero=>left;simp
     | succ m ih=>
      rw [Gv];dsimp only [E9];rcases ih with h | h<;>rw [h]
      ·exact FE yK
      ·exact FI Ck
    rcases h2 n with h | h
    ·exact (EX.mp (EX.mp s.2).2).1 (hn.symm.trans h)
    ·exact (EX.mp s.2).1 (hn.symm.trans h)
   omega
  ·
   have fu:σT b∈S':=EX.mpr ⟨fn,EX.mpr ⟨fun h=>cP (Hi ⟨1,by simpa using h⟩),EY _⟩⟩
   have oa:Mc cX cs<=Mc αT σT:=by
    rw [←ec];refine p58 (fun o=>o.elim (Gg _ ⟨σT b,fu⟩) eg) (fun c=>HL c fun s=> ?_)
    by_cases h:Gg (p11 αT σT) s.1=qa
    ·refine ⟨none,F7 ?_⟩
     rcases c3 s (GD h.symm) with ⟨h9,_⟩ | ⟨_,hr⟩
     ·rw [f8] at h9;exact ((EX.mp (EX.mp h9).2).1 rfl).elim
     ·exact hr
    ·exact ⟨some ⟨_,h⟩,cK s h⟩
   have l6:Ma cs+1=Ma σT:=
    p46 σT S' a
     (fun s h=>by
            obtain ⟨n,hn⟩:=(p7 σT a s.1).mp h
            have hf:∀ m,(σT^m) a=a:=fun m=>by
             induction m with | zero=>simp | succ m ih=>rw [Gv];dsimp only [E9];rw [ih,f8]
            exact (EX.mp (EX.mp s.2).2).1 (hn.symm.trans (hf n)))
     (fun d hd=>by
      by_cases jG:d=b
      ·rw [jG];exact ⟨⟨σT b,fu⟩,⟨1,by simp⟩⟩
      ·exact ⟨⟨d,EX.mpr ⟨jG,EX.mpr ⟨fun h=>hd (h ▸ FS _ _),EY _⟩⟩⟩,FS _ _⟩)
   have wr:Ma h8=Ma bj:=by
    have cg:h8=Me bj S':=by
     ext y;change (cs (cX y)).1=(Me bj S' y).1;have v7:=dk y.1 y.2;have lJ:σT (αT y.1)≠a:=fun h=>(EX.mp (EX.mp v7).2).1 (σT.injective (h.trans f8.symm))
     rw [bI (cX y),cf y,Gz lJ];by_cases iI:σT (αT y.1)=b
     ·rw [Hr iI]
      have h1:(bj^1) y.1=b:=by simpa [bj] using iI
      have h2:(bj^2) y.1=a:=by rw [sq];dsimp only [E9];rw [show bj y.1=b from iI];dsimp only [bj,E9];rw [cU,f8]
      have h3:(bj^3) y.1=σT b:=by rw [show (3:Y)=2+1 by rfl,Gv];dsimp only [E9];rw [h2];rfl
      have o0:=p8 bj S' y 3 (by omega) (h3.symm ▸ fu) (fun j hj1 hj2=>by
       have:j=1∨j=2:=(by omega);rcases this with rfl | rfl<;>[rw [h1];rw [h2]]<;>simp [S'])
      rw [o0,h3]
     ·rw [Gz iI]
      simpa [bj] using (p8 bj S' y 1 (by omega) (by simpa [S',bj] using ⟨iI,lJ⟩) (fun j h1 h2=>by omega)).symm
    rw [cg];refine p60 bj S' (fun d=> ?_)
    by_cases mi:d=a
    ·rw [mi];exact ⟨⟨σT b,fu⟩,⟨1,by simp [bj,dv]⟩⟩
    ·by_cases jG:d=b
     ·rw [jG];refine ⟨⟨σT b,fu⟩,⟨2, ?_⟩⟩
      rw [show (2:Z)=((2:Y):Z) from rfl,Jy,sq];dsimp only [E9];rw [show bj b=a by dsimp only [bj,E9];rw [cU,f8]];rfl
     ·exact ⟨⟨d,EX.mpr ⟨jG,EX.mpr ⟨mi,EY _⟩⟩⟩,FS _ _⟩
   omega
 ·by_cases fn:σT b=b
  ·
   have h9:σT a∈S':=EX.mpr ⟨fun h=>cP ⟨1,by simpa using h⟩,EX.mpr ⟨f8,EY _⟩⟩
   have oa:Mc cX cs<=Mc αT σT:=by
    rw [←ec];refine p58 (fun o=>o.elim (Gg _ ⟨σT a,h9⟩) eg) (fun c=>HL c fun s=> ?_)
    by_cases h:Gg (p11 αT σT) s.1=qa
    ·refine ⟨none,F7 ?_⟩
     rcases c3 s (GD h.symm) with ⟨_,hr⟩ | ⟨fu,_⟩
     ·exact hr
     ·rw [fn] at fu;exact ((EX.mp fu).1 rfl).elim
    ·exact ⟨some ⟨_,h⟩,cK s h⟩
   have l6:Ma cs+1=Ma σT:=
    p46 σT S' b
     (fun s h=>by
            obtain ⟨n,hn⟩:=(p7 σT b s.1).mp h
            have hf:∀ m,(σT^m) b=b:=fun m=>by
             induction m with | zero=>simp | succ m ih=>rw [Gv];dsimp only [E9];rw [ih,fn]
            exact (EX.mp s.2).1 (hn.symm.trans (hf n)))
     (fun d hd=>by
      by_cases mi:d=a
      ·rw [mi];exact ⟨⟨σT a,h9⟩,⟨1,by simp⟩⟩
      ·exact ⟨⟨d,EX.mpr ⟨fun h=>hd (h ▸ FS _ _),EX.mpr ⟨mi,EY _⟩⟩⟩,FS _ _⟩)
   have wr:Ma h8=Ma bj:=by
    have cg:h8=Me bj S':=by
     ext y;change (cs (cX y)).1=(Me bj S' y).1;have v7:=dk y.1 y.2;have iI:σT (αT y.1)≠b:=fun h=>(EX.mp v7).1 (σT.injective (h.trans fn.symm))
     rw [bI (cX y),cf y];by_cases lJ:σT (αT y.1)=a
     ·rw [Hr lJ]
      have h1:(bj^1) y.1=a:=by simpa [bj] using lJ
      have h2:(bj^2) y.1=b:=by rw [sq];dsimp only [E9];rw [show bj y.1=a from lJ];dsimp only [bj,E9];rw [dv,fn]
      have h3:(bj^3) y.1=σT a:=by rw [show (3:Y)=2+1 by rfl,Gv];dsimp only [E9];rw [h2];dsimp only [bj,E9];rw [cU]
      have o0:=p8 bj S' y 3 (by omega) (h3.symm ▸ h9) (fun j hj1 hj2=>by
       have:j=1∨j=2:=(by omega);rcases this with rfl | rfl<;>[rw [h1];rw [h2]]<;>simp [S'])
      rw [o0,h3]
     ·rw [Gz lJ,Gz iI]
      simpa [bj] using (p8 bj S' y 1 (by omega) (by simpa [S',bj] using ⟨iI,lJ⟩) (fun j h1 h2=>by omega)).symm
    rw [cg];refine p60 bj S' (fun d=> ?_)
    by_cases jG:d=b
    ·rw [jG];exact ⟨⟨σT a,h9⟩,⟨1,by simp [bj,cU]⟩⟩
    ·by_cases mi:d=a
     ·rw [mi];refine ⟨⟨σT a,h9⟩,⟨2, ?_⟩⟩
      rw [show (2:Z)=((2:Y):Z) from rfl,Jy,sq];dsimp only [E9];rw [show bj a=b by dsimp only [bj,E9];rw [dv,fn]];dsimp only [bj,E9];rw [cU]
     ·exact ⟨⟨d,EX.mpr ⟨jG,EX.mpr ⟨mi,EY _⟩⟩⟩,FS _ _⟩
   omega
  ·
   have h9:σT a∈S':=EX.mpr ⟨fun h=>cP ⟨1,by simpa using h⟩,EX.mpr ⟨f8,EY _⟩⟩
   have fu:σT b∈S':=EX.mpr ⟨fn,EX.mpr ⟨fun h=>cP (Hi ⟨1,by simpa using h⟩),EY _⟩⟩
   have ol:Ma cs=Ma σT:=
    p60 σT S' (fun d=>by
     by_cases mi:d=a
     ·rw [mi];exact ⟨⟨σT a,h9⟩,⟨1,by simp⟩⟩
     ·by_cases jG:d=b
      ·rw [jG];exact ⟨⟨σT b,fu⟩,⟨1,by simp⟩⟩
      ·exact ⟨⟨d,EX.mpr ⟨jG,EX.mpr ⟨mi,EY _⟩⟩⟩,FS _ _⟩)
   let τ:=IX a b*bj;have yH:τ a=σT b:=by
    dsimp only [τ,bj,E9];rw [dv];exact Hu (EX.mp (EX.mp fu).2).1 (EX.mp fu).1
   have yI:τ b=σT a:=by
    dsimp only [τ,bj,E9];rw [cU];exact Hu (EX.mp (EX.mp h9).2).1 (EX.mp h9).1
   have cg:h8=Me τ S':=by
    ext y;change (cs (cX y)).1=(Me τ S' y).1;rw [bI (cX y),cf y]
    split_ifs with h1 h2
    ·have kz:(τ^1) y.1=b:=by simp only [JR];dsimp only [τ,bj,E9];rw [h1,Equiv.swap_apply_left]
     have qh:(τ^2) y.1=σT a:=by rw [sq];dsimp only [E9];rw [show τ y.1=b by simpa using kz,yI]
     rw [p8 τ S' y 2 (by omega) (qh.symm ▸ h9) (fun j hj1 hj2=>by have:j=1:=(by omega);subst this;rw [kz];simp [S']),qh]
    ·have kz:(τ^1) y.1=a:=by simp only [JR];dsimp only [τ,bj,E9];rw [h2,Equiv.swap_apply_right]
     have qh:(τ^2) y.1=σT b:=by rw [sq];dsimp only [E9];rw [show τ y.1=a by simpa using kz,yH]
     rw [p8 τ S' y 2 (by omega) (qh.symm ▸ fu) (fun j hj1 hj2=>by have:j=1:=(by omega);subst this;rw [kz];simp [S']),qh]
    ·have kz:(τ^1) y.1=σT (αT y.1):=by simp only [JR];dsimp only [τ,bj,E9];exact Hu h1 h2
     rw [p8 τ S' y 1 (by omega) (kz.symm ▸ EX.mpr ⟨h2,EX.mpr ⟨h1,EY _⟩⟩) (fun j h1 h2=>by omega),kz]
   have n4:Ma h8=Ma τ:=by
    rw [cg];refine p60 τ S' (fun d=> ?_)
    by_cases mi:d=a
    ·rw [mi];exact ⟨⟨σT b,fu⟩,⟨1,by simpa using yH⟩⟩
    ·by_cases jG:d=b
     ·rw [jG];exact ⟨⟨σT a,h9⟩,⟨1,by simpa using yI⟩⟩
     ·exact ⟨⟨d,EX.mpr ⟨jG,EX.mpr ⟨mi,EY _⟩⟩⟩,FS _ _⟩
   by_cases ly:bj.SameCycle a b
   ·have z8:Ma h8=Ma bj+1:=
     n4.trans (p161 bj kV ly)
    have oa:Mc cX cs<=Mc αT σT+1:=by
     rw [←k4];refine p58 (fun o=>o.elim (Gg _ ⟨σT a,h9⟩) (fun o2=>o2.elim (Gg _ ⟨σT b,fu⟩) eg))
      (fun c=>HL c fun s=> ?_)
     by_cases h:Gg (p11 αT σT) s.1=qa
     ·rcases c3 s (GD h.symm) with ⟨_,hr⟩ | ⟨_,hr⟩
      ·exact ⟨none,F7 hr⟩
      ·exact ⟨some none,F7 hr⟩
     ·exact ⟨some (some ⟨_,h⟩),cK s h⟩
    omega
   ·have qI:Ma h8+1=Ma bj:=
     n4 ▸ p87 bj ly
    have ts:RS ⟨σT a,h9⟩ ⟨σT b,fu⟩:=by
     by_contra cS;have kw:∀ k:Y,0<k ->∃ aj:(bj^k) a∈S',RS ⟨σT b,fu⟩ ⟨(bj^k) a,aj⟩:=by
      intro k hk;induction k with
      | zero=>omega
      | succ k ih=>
       by_cases Bb:k=0
       ·subst Bb
        have h1:(bj^1) a=σT b:=by dsimp only [bj];simp [dv]
        refine ⟨h1.symm ▸ fu, ?_⟩;have aq:(⟨(bj^(0+1)) a,h1.symm ▸ fu⟩:S')=⟨σT b,fu⟩:=EW h1;rw [aq]
       ·obtain ⟨huS,hru⟩:=ih (by omega)
        let u:S':=⟨(bj^k) a,huS⟩;have bH:(bj^(k+1)) a=σT (αT u.1):=by rw [Gv];rfl
        have mM:=dk u.1 u.2;have pD:RS ⟨σT b,fu⟩ ⟨αT u.1,mM⟩:=p15 hru (F0 _ _ (FI (EW (cf u))));have ki:σT (αT u.1)≠b:=fun h=>ly ((p7 bj a b).mpr ⟨k+1,bH.trans h⟩)
        have mx:σT (αT u.1)≠a:=fun h=>cS (p28 (p15 pD (F0 _ _
         (FE (EW (by rw [bI ⟨αT u.1,mM⟩,Hr h]))))))
        have qC:(bj^(k+1)) a∈S':=by rw [bH];exact EX.mpr ⟨ki,EX.mpr ⟨mx,EY _⟩⟩
        refine ⟨qC,p15 pD (F0 _ _ (FE (EW ?_)))⟩;change (cs ⟨αT u.1,mM⟩).1=(bj^(k+1)) a;rw [bI ⟨αT u.1,mM⟩,Gz mx,Gz ki,bH]
     obtain ⟨aj,_⟩:=kw (orderOf bj) (K6 bj);rw [JG,Kv,Ke] at aj;exact (EX.mp (EX.mp aj).2).1 rfl
    have oa:Mc cX cs<=Mc αT σT:=by
     rw [←ec];refine p58 (fun o=>o.elim (Gg _ ⟨σT b,fu⟩) eg) (fun c=>HL c fun s=> ?_)
     by_cases h:Gg (p11 αT σT) s.1=qa
     ·refine ⟨none,F7 ?_⟩
      rcases c3 s (GD h.symm) with ⟨_,hr⟩ | ⟨_,hr⟩
      ·exact p15 (p28 ts) hr
      ·exact hr
     ·exact ⟨some ⟨_,h⟩,cK s h⟩
    omega
theorem euler_combinatorial_map_subgraph {D:Type*} [E6 D] [Gq D]
  (α σ:E7 D)
  (jy:∀ d,α (α d)=d) (vH:∀ d,α d≠d)
  (ng:∀ d,¬σ.SameCycle d (α d))
  (gN:2*Mc α σ+Ma α<=Ma σ+Ma (σ*α))
  (S:M D) (tu:∀ d∈S,α d∈S):
  let lP:E7 S:=Me α S;let gu:E7 S:=Me σ S
  2*Mc lP gu+Ma lP<=Ma gu+Ma (gu*lP):=by
 classical
 have dw:∀ (T:M D) (hT:∀ d∈T,α d∈T) (s:T),
   (Me α T s).1=α s.1:=fun T hT s=>by
  simpa using p8 α T s 1 (by omega) (by simpa using hT s.1 s.2) (fun j h1 h2=>by omega)
 have A9:∀ k:Y,∀ T:M D,(∀ d∈T,α d∈T) ->(E4\T).card=k→
   2*Mc (Me α T) (Me σ T)+Ma (Me α T)≤
    Ma (Me σ T)+Ma (Me σ T*Me α T):=by
  intro k;induction k using JJ with
  | _ k ih=>
   intro T hT hk;by_cases sn:T=E4
   ·subst sn
    let eU:(E4:M D)≃D:=Equiv.subtypeUnivEquiv EY;have lc:∀ x,eU (Me α E4 x)=α (eU x):=fun x=>dw E4 hT x
    have ld:∀ x,eU (Me σ E4 x)=σ (eU x):=fun x=>by
     simpa [eU] using p8 σ E4 x 1 (by omega) (EY _) (fun j h1 h2=>by omega)
    have t9:∀ x,eU ((Me σ E4*Me α E4) x)=(σ*α) (eU x):=fun x=>by
     dsimp only [E9];rw [ld,lc]
    rw [p84 eU _ _ α σ lc ld,p39 eU _ α lc,
     p39 eU _ σ ld,p39 eU _ (σ*α) t9]
    exact gN
   ·have ar:(E4\T).Nonempty:=by
     by_contra au;rw [Fm,M.sdiff_eq_empty_iff_subset] at au;exact sn (M.Subset.antisymm (HH T) au)
    obtain ⟨d,hd⟩:=ar;have AJ:d∉T:=(M.mem_sdiff.mp hd).2;have sK:α d∉T:=fun h=>AJ (jy d ▸ hT (α d) h)
    let T1:M D:=insert (α d) (insert d T);have cG:∀ x∈T1,α x∈T1:=fun x hx=>by
     simp only [T1,GU] at hx ⊢;rcases hx with rfl | rfl | hxT
     ·exact FE (FI (jy d))
     ·exact FI rfl
     ·exact FE (FE (hT x hxT))
    have oF:(E4\T1).card<k:=by
     rw [←hk];apply Kl;refine M.ssubset_iff_subset_ne.mpr ⟨fun x hx=> ?_,fun aq=>by
      have:d∈E4\T1:=aq ▸ hd;simp [T1] at this⟩
     simp only [M.mem_sdiff,EY,true_and,T1,GU,not_or] at hx ⊢;exact hx.2.2
    have Ae:=ih (E4\T1).card oF T1 cG rfl;let a:T1:=⟨d,Ho (I5 d T)⟩;let mP:=Me α T1;let eN:=Me σ T1;have vF:∀ x:T1,mP (mP x)=x:=fun x=>EW (by rw [dw T1 cG,dw T1 cG,jy])
    have vG:∀ x:T1,mP x≠x:=fun x h=>vH x.1 (by rw [←dw T1 cG x];exact E8 Fc h)
    have pe:∀ x:T1,¬eN.SameCycle x (mP x):=fun x pF=>by
     have:=(p44 σ T1 x (mP x)).mp pF;rw [dw T1 cG x] at this;exact ng x.1 this
    have aR:=p123 mP eN a vF vG pe Ae;let b:T1:=mP a;let S':M T1:=(E4.erase a).erase b;have k0:b.1=α d:=dw T1 cG a;have d6:∀ x:T1,x∈S'↔x.1∈T:=fun x=>by
     simp only [S',EX,EY,and_true];constructor
     ·rintro ⟨h1,h2⟩
      have kx:=x.2;simp only [T1,GU] at kx;rcases kx with h | h | hxT
      ·exact (h1 (EW (h.trans k0.symm))).elim
      ·exact (h2 (EW h)).elim
      ·exact hxT
     ·intro hxT
      exact ⟨fun h=>sK (by rw [←k0,←E8 Fc h];exact hxT),
       fun h=>AJ (by change a.1∈T;rw [←E8 Fc h];exact hxT)⟩
    let e:T≃S':=
     {toFun:=fun x=>⟨⟨x.1,Ho (Ho x.2)⟩,(d6 _).mpr x.2⟩
      invFun:=fun y=>⟨y.1.1,(d6 y.1).mp y.2⟩
      left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}
    have lc:∀ x:T,e (Me α T x)=Me mP S' (e x):=fun x=>by
     apply EW;apply EW;have aj:mP (e x).1∈S':=(d6 _).mpr (by rw [dw T1 cG];exact hT x.1 x.2)
     have o0:=p8 mP S' (e x) 1 (by omega) (by simpa using aj) (fun j h1 h2=>by omega)
     change (Me α T x).1=(Me mP S' (e x)).1.1;rw [dw T hT x,show (Me mP S' (e x)).1=mP (e x).1 by simpa using o0,dw T1 cG];rfl
    have ld:∀ x:T,e (Me σ T x)=Me eN S' (e x):=fun x=>by
     apply EW;apply EW;change (Me σ T x).1=(Me eN S' (e x)).1.1;have ez:T⊆T1:=fun z hz=>Ho (Ho hz)
     let dx:=IU (p12 σ T1 (e x).1);have mr:0<dx:=(Hq (p12 σ T1 (e x).1)).1;have gm:∀ j,0<j ->j<dx ->(σ^j) x.1∉T1:=fun j hj1 hj2 hm=>
      Ip (p12 σ T1 (e x).1) hj2 ⟨hj1,hm⟩
     have dS:(σ^dx) x.1=(eN (e x).1).1:=
      (p8 σ T1 (e x).1 dx mr (Hq (p12 σ T1 (e x).1)).2 gm).symm
     have mN:¬eN.SameCycle a b:=pe a;by_cases h1:eN (e x).1=a
     ·have jz:eN a∈S':=EX.mpr
       ⟨fun h=>mN ⟨1,by simpa using h⟩,
       EX.mpr ⟨fun h=>(EX.mp (EX.mp (e x).2).2).1 (eN.injective (h1.trans h.symm)),EY _⟩⟩
      have ja:(Me eN S' (e x)).1=eN a:=by
       have gz:(eN^2) (e x).1=eN a:=by rw [sq];dsimp only [E9];rw [h1]
       rw [p8 eN S' (e x) 2 (by omega) (gz.symm ▸ jz) (fun j hj1 hj2=>by have:j=1:=(by omega);subst this;simp [S'];exact fun _=>h1),gz]
      let fR:=IU (p12 σ T1 a);have jc:0<fR:=(Hq (p12 σ T1 a)).1;have fb:∀ j,0<j ->j<fR ->(σ^j) a.1∉T1:=fun j hj1 hj2 hm=>
       Ip (p12 σ T1 a) hj2 ⟨hj1,hm⟩
      have li:(σ^fR) a.1=(eN a).1:=
       (p8 σ T1 a fR jc (Hq (p12 σ T1 a)).2 fb).symm
      have aC:(σ^(fR+dx)) x.1=(eN a).1:=by rw [IQ];dsimp only [E9];rw [dS,h1,li]
      rw [ja,p8 σ T x (fR+dx) (by omega) (aC.symm ▸ (d6 _).mp jz) (fun j hj1 hj2 hm=>by
       rcases FV j dx with a3 | rfl | hgt
       ·exact gm j hj1 a3 (ez hm)
       ·rw [dS,h1] at hm;exact AJ hm
       ·have hs:(σ^(j-dx)) a.1=(σ^j) x.1:=by
         conv_rhs=>rw [show j=(j-dx)+dx by omega,IQ]
         dsimp only [E9];rw [dS,h1]
        exact fb (j-dx) (by omega) (by omega) (hs.symm ▸ ez hm)),aC]
     ·by_cases h2:eN (e x).1=b
      ·have jA:eN b∈S':=EX.mpr
        ⟨fun h=>(EX.mp (e x).2).1 (eN.injective (h2.trans h.symm)),
        EX.mpr ⟨fun h=>mN (Hi ⟨1,by simpa using h⟩),EY _⟩⟩
       have ja:(Me eN S' (e x)).1=eN b:=by
        have gz:(eN^2) (e x).1=eN b:=by rw [sq];dsimp only [E9];rw [h2]
        rw [p8 eN S' (e x) 2 (by omega) (gz.symm ▸ jA) (fun j hj1 hj2=>by have:j=1:=(by omega);subst this;simp [S'];intro h;exact (h h2).elim),gz]
       let fR:=IU (p12 σ T1 b);have jc:0<fR:=(Hq (p12 σ T1 b)).1;have fb:∀ j,0<j ->j<fR ->(σ^j) b.1∉T1:=fun j hj1 hj2 hm=>
        Ip (p12 σ T1 b) hj2 ⟨hj1,hm⟩
       have li:(σ^fR) b.1=(eN b).1:=
        (p8 σ T1 b fR jc (Hq (p12 σ T1 b)).2 fb).symm
       have aC:(σ^(fR+dx)) x.1=(eN b).1:=by rw [IQ];dsimp only [E9];rw [dS,h2,li]
       rw [ja,p8 σ T x (fR+dx) (by omega) (aC.symm ▸ (d6 _).mp jA) (fun j hj1 hj2 hm=>by
        rcases FV j dx with a3 | rfl | hgt
        ·exact gm j hj1 a3 (ez hm)
        ·rw [dS,h2,k0] at hm;exact sK hm
        ·have hs:(σ^(j-dx)) b.1=(σ^j) x.1:=by
          conv_rhs=>rw [show j=(j-dx)+dx by omega,IQ]
          dsimp only [E9];rw [dS,h2]
         exact fb (j-dx) (by omega) (by omega) (hs.symm ▸ ez hm)),aC]
      ·have ss:eN (e x).1∈S':=EX.mpr ⟨h2,EX.mpr ⟨h1,EY _⟩⟩
       have ja:(Me eN S' (e x)).1=eN (e x).1:=by
        simpa using p8 eN S' (e x) 1 (by omega) (by simpa using ss) (fun j h1 h2=>by omega)
       rw [ja,p8 σ T x dx mr (dS.symm ▸ (d6 _).mp ss)
        (fun j hj1 hj2 hm=>gm j hj1 hj2 (ez hm)),dS]
    have t9:∀ x:T,e ((Me σ T*Me α T) x)=(Me eN S'*Me mP S') (e x):=fun x=>by
     dsimp only [E9];rw [ld,lc]
    rw [p84 e _ _ _ _ lc ld,p39 e _ _ lc,
     p39 e _ _ ld,p39 e _ _ t9]
    exact aR
 exact A9 (E4\S).card S tu rfl
end
end OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.P_opg_cube_simplex_conjecture_R1_H1 renaming permOrbitCount→Mb,mapCompCount→Md,firstReturn→Mf
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private noncomputable def p90 {D V:Type*} (ae:D ->V×V)
  (a8:Fe ae)
  (bm:∀ d,∃ e,ae e=(ae d).swap):E7 D where
 toFun d:=KT (bm d)
 invFun d:=KT (bm d)
 left_inv d:=a8 (by rw [H4 (bm _),H4 (bm d)];rfl)
 right_inv d:=a8 (by rw [H4 (bm _),H4 (bm d)];rfl)
private lemma p182 {D V:Type*} (ae:D ->V×V)
  (a8:Fe ae) (bm:∀ d,∃ e,ae e=(ae d).swap)
  (d:D):ae (p90 ae a8 bm d)=(ae d).swap:=
 H4 (bm d)
private lemma p118 {D V:Type*}
  (ae:D ->V×V) (α τ:E7 D)
  (f2:∀ d,ae (α d)=(ae d).swap)
  (Cj:∀ d,(ae (τ d)).1=(ae d).2) (d:D):
  (ae ((τ*α) d)).1=(ae d).1:=by
 rw [E9,Cj,f2];rfl
private lemma p117 {D V:Type*} [J0 D]
  (G:Gl V) (hG:G.Preconnected) (ae:D ->V×V)
  (α σ:E7 D)
  (f2:∀ d,ae (α d)=(ae d).swap)
  (aV:∀ u v,G.Adj u v ->∃ d,ae d=(u,v))
  (cz:∀ d e,(ae d).1=(ae e).1 ->σ.SameCycle d e) (d e:D):
  Ft (fun x y=>α x=y∨σ x=y) d e:=by
 let lS:=Ft (fun x y=>α x=y∨σ x=y)
 have oI:∀ x y,σ.SameCycle x y ->lS x y:=by
  intro x y h;obtain ⟨n,rfl⟩:=h.exists_nat_pow_eq;clear h
  induction n with
  | zero=>exact Hf _
  | succ n ih=>
   rw [Gv,E9];exact Jc _ _ _ ih (F0 _ _ (FE rfl))
 have kw:∀ {u v},G.Walk u v ->∀ x y,(ae x).1=u ->(ae y).1=v ->lS x y:=by
  intro u v path
  induction path with
  | nil=>
   intro x y hx hy;exact oI x y (cz x y (hx.trans hy.symm))
  | @cons u v w dV _ ih=>
   intro x y hx hy;obtain ⟨z,hz⟩:=aV u v dV;have ao:lS x z:=oI x z (cz x z (by rw [hx,hz]))
   have bm:lS z (α z):=F0 _ _ (FI rfl);exact Jc _ _ _
    (Jc _ _ _ ao bm) (ih (α z) y (by rw [f2,hz];rfl) hy)
 obtain ⟨path⟩:=hG (ae d).1 (ae e).1;exact kw path d e rfl rfl
private def p16 (a b c:O×O):O:=
 (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
private lemma p162 (a b c:O×O):
  p16 a b c=p16 b c a:=by
 unfold p16;ring
private lemma p163 (a b c:O×O):
  p16 a b c= -p16 a c b:=by
 unfold p16;ring
private lemma p101 {m:Y} (p:Fw m ->O×O) (w:Fw m ->O)
  (bP:∀ i j k,i<j ->j<k ->0<=p16 (p i) (p j) (p k))
  (aS:∑i,w i=0)
  (hx:∑i,w i*(p i).1=0) (hy:∑i,w i*(p i).2=0)
  {a b:Fw m} (al:a<b)
  (rm:∀ i,a< i ->i<b ->0<=w i)
  (q5:∀ i,i<a ->w i<=0)
  (tF:∀ i,b< i ->w i<=0):
  ∀ i,w i≠0 ->p16 (p a) (p b) (p i)=0:=by
 have jk:∀ i,w i*p16 (p a) (p b) (p i)<=0:=by
  intro i;rcases FV i a with hia | rfl | r8
  ·rw [←p162 (p i) (p a) (p b)]
   exact Ij (q5 i hia) (bP i a b hia al)
  ·simp [p16]
  ·rcases FV i b with vT | rfl | y0
   ·rw [p163]
    exact Jk (rm i r8 vT)
     (neg_nonpos.mpr (bP a i b r8 vT))
   ·simp [p16,Hs]
   ·exact Ij (tF i y0) (bP a b i al y0)
 have aY:∑i,w i*p16 (p a) (p b) (p i)=0:=by
  calc
   _=∑i,(((p b).1-(p a).1)*(w i*(p i).2-(p a).2*w i) -
     ((p b).2-(p a).2)*(w i*(p i).1-(p a).1*w i)):=by
    apply E0 rfl;intro i _;unfold p16;ring
   _=0:=by
    simp only [Gj,←Hp,hx,hy,aS,mul_zero,KO]
 intro i hi;exact (mul_eq_zero.mp
  ((KD (fun j _=>jk j)).mp aY i (EY i))).resolve_left hi
private lemma p138 {m:Y} (i j:Fw m) (ar:i≠j)
  (gT:∀ k:Fw m,¬((i<k∧k<j)∨(j< i∧(i<k∨k<j)))):
  j.val=(i.val+1)%m:=by
 have hi:=i.isLt;have hj:=j.isLt;by_cases a2:i<j
 ·have uo:i.val<j.val:=a2
  have aq:j.val=i.val+1:=by
   by_contra hn;let k:Fw m:=⟨i.val+1,by omega⟩
   exact gT k (FI ⟨show i.val<k.val by dsimp [k];omega,
    show k.val<j.val by dsimp [k];omega⟩)
  rw [GA (by omega),aq]
 ·have jb:j< i:=FH (I8 a2) ar.symm
  have xr:i.val+1=m:=by
   by_contra hn;let k:Fw m:=⟨i.val+1,by omega⟩
   exact gT k (FE ⟨jb,FI (show i.val<k.val by dsimp [k];omega)⟩)
  have dP:j.val=0:=by
   by_contra hn;let k:Fw m:=⟨0,by omega⟩
   exact gT k (FE ⟨jb,FE (show k.val<j.val by dsimp [k];omega)⟩)
  rw [xr,KF,dP]
private lemma p140 {D V:Type*} [J0 D]
  (tail:D ->V) (σ:E7 D)
  (v:V) {m:Y} (ah:Fw m≃{d:D//tail d=v})
  (aR:∀ i,∃ j,(ah j).1=σ (ah i).1∧
   j.val=(i.val+1)%m) (d e:D) (hd:tail d=v) (he:tail e=v):
  σ.SameCycle d e:=by
 let i:=ah.symm ⟨d,hd⟩;let j:=ah.symm ⟨e,he⟩;have hi:(ah i).1=d:=E8 Fc (ah.apply_symm_apply _);have hj:(ah j).1=e:=E8 Fc (ah.apply_symm_apply _);have ej:∀ (n:Y) (k:Fw m),k.val=(i.val+n)%m→
   (σ^n) d=(ah k).1:=by
  intro n
  induction n with
  | zero=>
   intro k hk;have ro:k=i:=HI (by simpa [GA i.isLt] using hk)
   simpa [ro] using hi.symm
  | succ n ih=>
   intro k hk;let l:Fw m:=⟨(i.val+n)%m,JC _ (JH i.isLt)⟩;obtain ⟨l',hl',hl'val⟩:=aR l;have xv:l'=k:=by
    apply HI;rw [hl'val,hk];change ((i.val+n)%m+1)%m=(i.val+(n+1))%m;rw [JT,Nat.add_assoc]
   rw [Gv,E9,ih l rfl,←hl',xv]
 let n:=m-i.val+j.val;have hn:(i.val+n)%m=j.val:=by
  rw [show i.val+n=m+j.val by dsimp [n];omega,KW,
   GA j.isLt]
 exact ⟨n,(ej n j hn.symm).trans hj⟩
private def p6 {D:Type*} (p:E7 D) (am:D ->Bool) (d:D):Y:=
 if am d=am (p d) then 0 else 1
private lemma p95 {D:Type*} [E6 D]
  (p:E7 D) (am:D ->Bool):
  Even (∑d,p6 p am d):=by
 let up:D ->Z:=fun d=>if am d=false∧am (p d)=true then 1 else 0
 let f4:D ->Z:=fun d=>if am d=true∧am (p d)=false then 1 else 0
 let b:D ->Z:=fun d=>if am d=true then 1 else 0
 have bA (d:D):up d-f4 d=b (p d)-b d:=by
  cases be:am d<;>cases bs:am (p d)<;>simp [up,f4,b,be,bs]
 have aS (d:D):(p6 p am d:Z)=up d+f4 d:=by
  cases be:am d<;>cases bs:am (p d)<;>simp [p6,up,f4,be,bs]
 have y3:(∑d,up d)-(∑d,f4 d)=0:=by
  calc
   _=∑d,(up d-f4 d):=(Gj ..).symm
   _=∑d,(b (p d)-b d):=E0 rfl fun d _=>bA d
   _=0:=by rw [Gj,Equiv.sum_comp p b,G5]
 have Cu:((∑d,p6 p am d:Y):Z)=2*(∑d,up d):=by
  push_cast
  rw [E0 rfl (fun d _=>aS d),FF]
  omega
 exact ⟨(∑d,up d).toNat,by omega⟩
private lemma p124 {D:Type*} [E6 D]
  (p:E7 D) (am:D ->Bool) (aX:3<=FJ D):
  (∑d,p6 p am d)<=2*FJ D-4:=by
 have b4:(∑d,p6 p am d)<=FJ D:=by
  simpa using FY (s:=E4)
   (fun d _=>show p6 p am d<=1 by unfold p6;split<;>omega)
 obtain ⟨n,hn⟩:=p95 p am;omega
private lemma p211 {D:Type*} [E6 D]
  (α σ:E7 D) (am:D ->Bool) (f2:∀ d,am (α d)=am d):
  (∑d,p6 (σ*α) am d)=∑d,p6 σ am d:=by
 calc
  _=∑d,p6 σ am (α d):=
   E0 rfl fun d _=>by
    unfold p6;rw [E9,f2]
  _=_:=Equiv.sum_comp α _
private lemma p110 {D V F:Type*} [E6 D] [E6 V] [E6 F]
  [Gq V] [Gq F]
  (α σ:E7 D) (am:D ->Bool) (f2:∀ d,am (α d)=am d)
  (d2:D ->V) (face:D ->F)
  (eo:∀ d,face ((σ*α) d)=face d)
  (fj:∀ f:F,3<=FJ {d:D//face d=f})
  (AW:FJ D+2<=2*(FJ V+FJ F)):
  ∃ v:V,(∑d:{d:D//d2 d=v},p6 σ am d.val)<4:=by
 by_contra! hv;have Bh:4*FJ V<=∑d,p6 σ am d:=by
  rw [←Iu d2 (p6 σ am)];simpa [Hs] using FY (s:=E4) (fun v _=>hv v)
 let p:=σ*α;let pf (f:F):E7 {d:D//face d=f}:=
  {toFun:=fun d=>⟨p d.val,(eo d.val).trans d.property⟩
   invFun:=fun d=>⟨p.symm d.val,by
    have h:=eo (p.symm d.val);change face (p (p.symm d.val))=_ at h;rw [p.apply_symm_apply] at h;exact h.symm.trans d.property⟩
   left_inv:=fun d=>EW (p.symm_apply_apply d.val)
   right_inv:=fun d=>EW (p.apply_symm_apply d.val) }
 have hf (f:F):
   (∑d:{d:D//face d=f},p6 p am d.val)+4≤
    2*FJ {d:D//face d=f}:=by
  have:=p124 (pf f) (am∘Fc) (fj f);change (∑d:{d:D//face d=f},p6 p am d.val)<=_ at this;have:=fj f;omega
 have tS:(∑f:F,FJ {d:D//face d=f})=FJ D:=by
  simpa using Iu face (fun _=>(1:Y))
 have hu:=FY (s:=E4) (fun f _=>hf f)
 rw [FF,Iu face (p6 p am),
  ←Hp,tS] at hu
 simp only [Gd,IG,Nat.nsmul_eq_mul] at hu;have ao:=p211 α σ am f2;change (∑d,p6 p am d)=_ at ao;omega
private lemma p148 {D V F:Type*} [E6 D] [Gq F]
  (ae:D ->V×V) (a8:Fe ae)
  (α σ:E7 D) (bm:∀ d,ae (α d)=(ae d).swap)
  (px:∀ d,(ae (σ d)).1=(ae d).1)
  (fN:∀ d,(ae d).1≠(ae d).2) (EA:∀ d,σ d≠d)
  (face:D ->F) (eo:∀ d,face ((σ*α) d)=face d)
  (f:F) (d:D) (hd:face d=f):3<=FJ {d:D//face d=f}:=by
 let p:=σ*α;have bH (e:D):(ae (p e)).1=(ae e).2:=by
  change (ae (σ (α e))).1=_;rw [px,bm];rfl
 have ar (e:D):p e≠e:=by
  intro he;have hn:=bH e;rw [he] at hn;exact fN e hn
 have uJ:p (p d)≠d:=by
  intro h;have hr:ae (p d)=(ae d).swap:=
   J5 (bH d) (by simpa only [h,Prod.snd_swap] using (bH (p d)).symm)
  exact EA (α d) (a8 (hr.trans (bm d).symm))
 let a:{d:D//face d=f}:=⟨d,hd⟩;let b:{d:D//face d=f}:=⟨p d,(eo d).trans hd⟩;let c:{d:D//face d=f}:=⟨p (p d),(eo (p d)).trans b.property⟩;have al:a≠b:=fun h=>ar d (E8 Fc h).symm
 have ft:a≠c:=fun h=>uJ (E8 Fc h).symm
 have cj:b≠c:=fun h=>ar (p d) (E8 Fc h).symm
 have h3:=E6.card_le_of_injective (fun i:Fw 3=> ![a,b,c] i) (by
  intro i j h
  fin_cases i<;>fin_cases j<;>simp_all)
 simpa using h3
private lemma p107 {E:Type*} [JD E]
  [K3 O E] {C:R E} (hC:IA O C) (h0:(0:E)∈Fq C)
  {a b z:E} (ha:a∈C) (hb:b∈C) (hz:z∈C) (Ex:z∉Fq C)
  (aB:E→ₗ[O] O) (bM:∀ w∈C,aB w<=1)
  (wJ:aB a=1) (tK:aB b=1)
  {s t:O} (hs:0<s) (ht:0<t) (pC:z=s•a+t•b):
  z∈GW O a b:=by
 have aZ:0<s+t:=add_pos hs ht;have b4:=bM z hz;rw [pC,Ge,FC,FC,wJ,tK,Fr,Fr,
  HP,HP] at b4
 have aq:s+t=1:=by
  by_contra ar;have a3:s+t<1:=FH b4 ar;let u:=(s/(s+t))•a+(t/(s+t))•b;have hu:u∈C:=hC ha hb (IN hs aZ).le (IN ht aZ).le (by
   rw [←add_div,div_self aZ.ne'])
  apply Ex;apply hC.openSegment_interior_self_subset_interior h0 hu;refine ⟨1-(s+t),s+t,sub_pos.mpr a3,aZ,by ring, ?_⟩
  rw [IR,Hx,Ik,Gy,Gy,
   mul_div_cancel₀ _ aZ.ne',mul_div_cancel₀ _ aZ.ne']
  exact pC.symm
 exact ⟨s,t,hs,ht,aq,pC.symm⟩
private lemma p103 {m:Y} (et:Fw m ->O) (fL:StrictMono et)
  (i j:Fw m) (ar:i≠j)
  (D0:∀ k,¬(if et i<et j then et i<et k∧et k<et j
   else et i<et k∨et k<et j)):
  j.val=(i.val+1)%m:=by
 apply p138 i j ar;intro k hk;apply D0 k;rcases hk with ⟨qz,qA⟩ | ⟨jb,qz | qA⟩
 ·rw [Hr (fL (qz.trans qA))]
  exact ⟨fL qz,fL qA⟩
 ·rw [Gz (fL jb).not_gt]
  exact FI (fL qz)
 ·rw [Gz (fL jb).not_gt]
  exact FE (fL qA)
private lemma p68 {m:Y} (p:E7 (Fw m))
  (bH:∀ i,(p i).val=(i.val+1)%m) (am:Fw m ->Bool)
  {i j:Fw m} (a2:i<j) (ar:am i≠am j):
  ∃ k,i<=k∧k<j∧p6 p am k=1:=by
 classical
 let bt:=E4.filter (fun k:Fw m=>i<k∧k<=j∧am k≠am i)
 have hj:j∈bt:=by simp [bt,a2,If ar]
 let q:=bt.min' ⟨j,hj⟩;have hq:q∈bt:=bt.min'_mem _;have xY:=(ES.mp hq).2;have CI:0<q.val:=by have:=xY.1;exact JH this
 let k:Fw m:=⟨q.val-1,by have:=q.isLt;omega⟩
 have Be:k<q:=by change q.val-1<q.val;omega
 have qz:i<=k:=by
  have hi:i.val<q.val:=xY.1;change i.val<=q.val-1;omega
 have xS:p k=q:=by
  apply HI;rw [bH];change (q.val-1+1)%m=q.val;rw [show q.val-1+1=q.val by omega,GA q.isLt]
 have fi:am k=am i:=by
  by_contra hk;have sp:i<k:=FH qz (fun h=>hk (E8 am h.symm))
  have aj:k∈bt:=by simp [bt,sp,Be.le.trans xY.2.1,hk]
  exact (Ib Be) (bt.min'_le k aj)
 exact ⟨k,qz,Be.trans_le xY.2.1,by simp [p6,xS,fi,If xY.2.2]⟩
private lemma p212 {m:Y} (p:E7 (Fw m))
  (bH:∀ i,(p i).val=(i.val+1)%m) (am:Fw m ->Bool)
  (a9:Fw m) (pJ:∀ i,a9<=i)
  (lm:∃ i,am i≠am a9)
  (k6:(∑i,p6 p am i)<4):
  ∃ a b:Fw m,a<=b∧∀ i,am i≠am a9↔a<=i∧i<=b:=by
 classical
 let cY:=E4.filter (fun i:Fw m=>am i≠am a9)
 obtain ⟨j,hj⟩:=lm;have wX:cY.Nonempty:=⟨j,by simp [cY,hj]⟩
 let a:=cY.min' wX;let b:=cY.max' wX;have ha:a∈cY:=cY.min'_mem _;have hb:b∈cY:=cY.max'_mem _;have vX:am a≠am a9:=(ES.mp ha).2;have nK:am b≠am a9:=(ES.mp hb).2;refine ⟨a,b,cY.min'_le b hb,fun i=>⟨fun hi=> ?_,fun ⟨r8,vT⟩=> ?_⟩⟩
 ·have nc:i∈cY:=by simp [cY,hi]
  exact ⟨cY.min'_le i nc,cY.le_max' i nc⟩
 ·intro hi
  have be:a9<a:=FH (pJ a) (fun h=>vX (E8 am h.symm))
  have bs:a< i:=FH r8 (fun h=>vX ((E8 am h).trans hi))
  have Cl:i<b:=FH vT (fun h=>nK ((E8 am h.symm).trans hi))
  obtain ⟨x,_,mK,hx⟩:=p68 p bH am be (If vX);obtain ⟨y,hay,vB,hy⟩:=p68 p bH am bs (fun h=>vX (h.trans hi))
  obtain ⟨z,hiz,_,hz⟩:=p68 p bH am Cl (fun h=>nK (h.symm.trans hi))
  have ek:x<y:=mK.trans_le hay;have zH:y<z:=vB.trans_le hiz;have ax:{x,y,z}⊆(E4:M (Fw m)):=HH _;have aS:=M.sum_le_sum_of_subset ax (f:=p6 p am);rw [H8 (by simp [ek.ne,(ek.trans zH).ne]),
   H8 (by simp [zH.ne]),Jm,hx,hy,hz] at aS
  obtain ⟨n,hn⟩:=p95 p am;omega
private lemma p194 {m:Y}
  (kF:E7 (Fw m)) (bH:∀ i,(kF i).val=(i.val+1)%m)
  (a9:Fw m) (pJ:a9.val=0)
  (p:Fw m ->O×O) (w:Fw m ->O) (ar:∀ i,w i≠0)
  (bP:∀ i j k,i<j ->j<k ->0<=p16 (p i) (p j) (p k))
  (bl:∑i,w i=0)
  (hx:∑i,w i*(p i).1=0) (hy:∑i,w i*(p i).2=0)
  (k6:(∑i,p6 kF (fun j=>decide (0<w j)) i)<4):
  ∃ a b:Fw m,a<b∧∀ i,p16 (p a) (p b) (p i)=0:=by
 let am (i:Fw m):=decide (0<w i);have kh (i:Fw m):a9<=i:=by change a9.val<=i.val;omega
 have lm:∃ i,am i≠am a9:=by
  by_contra! eC;by_cases hs:0<w a9
  ·have aZ (i:Fw m):0<w i:=by simpa [am,hs] using eC i
   exact ar a9 ((M.sum_eq_zero_iff_of_nonneg (fun i _=>(aZ i).le)).mp
    bl a9 (EY _))
  ·have jk (i:Fw m):w i<=0:=by simpa [am,hs,not_lt] using eC i
   exact ar a9 ((KD (fun i _=>jk i)).mp
    bl a9 (EY _))
 obtain ⟨a,b,al,hblock⟩:=p212 kF bH am a9 kh lm k6;let aE (i:Fw m):=if 0<w a9 then -w i else w i
 have pT (i:Fw m):aE i≠0:=by
  by_cases hs:0<w a9<;>simp [aE,hs,ar]
 have aZ {i:Fw m} (hi:am i≠am a9):0<=aE i:=by
  by_cases hs:0<w a9
  ·simpa [am,aE,hs,not_lt] using hi
  ·have:0<w i:=by simpa [am,hs] using hi
   simpa [aE,hs] using this.le
 have fM {i:Fw m} (hi:am i=am a9):aE i<=0:=by
  by_cases hs:0<w a9
  ·have:0<w i:=by simpa [am,hs] using hi
   simpa [aE,hs] using this.le
  ·simpa [am,aE,hs,not_lt] using hi
 have aS:∑i,aE i=0:=by
  by_cases hs:0<w a9<;>simp [aE,hs,HV,bl]
 have CT:∑i,aE i*(p i).1=0:=by
  by_cases hs:0<w a9<;>simp [aE,hs,HV,hx]
 have CW:∑i,aE i*(p i).2=0:=by
  by_cases hs:0<w a9<;>simp [aE,hs,HV,hy]
 have gt (i:Fw m) (hi:¬(a<=i∧i<=b)):aE i<=0:=
  fM (by by_contra hn;exact hi ((hblock i).mp hn))
 rcases al.lt_or_eq with j0 | rfl
 ·exact ⟨a,b,j0,fun i=>p101 p aE bP aS CT CW j0
   (fun k hk₁ hk₂=>aZ ((hblock k).mpr ⟨hk₁.le,hk₂.le⟩))
   (fun k hk=>gt k (fun h=>hk.not_ge h.1))
   (fun k hk=>gt k (fun h=>hk.not_ge h.2)) i (pT i)⟩
 ·have dP:a9<a:=
   FH (kh a) (fun h=>((hblock a).mpr ⟨le_rfl,le_rfl⟩) (by rw [h]))
  have wL:0<a.val:=by have:a9.val<a.val:=dP;omega
  let jC:Fw m:=⟨a.val-1,by have:=a.isLt;omega⟩
  have km:jC.val+1=a.val:=by dsimp [jC];omega
  have xR:jC<a:=by change jC.val<a.val;omega
  exact ⟨jC,a,xR,fun i=>p101 p aE bP aS CT CW xR
   (fun k hk₁ hk₂=>by
    change jC.val<k.val at hk₁;change k.val<a.val at hk₂;omega)
   (fun k hk=>gt k (fun h=>(hk.trans xR).not_ge h.1))
   (fun k hk=>gt k (fun h=>hk.not_ge h.2)) i (pT i)⟩
private lemma p113 {I E:Type*}
  [JD E] [K3 O E] {C B:R E} (hB:E5 O C B)
  (z:I ->E) (hz:∀ i,z i∈C) (a u:E) (t:I ->O)
  (cL:∀ i,z i=a+t i•u)
  {i j k:I} (a2:t i<t j) (nf:t j<t k) (hj:z j∈B):
  ∀ l,z l∈B:=by
 obtain ⟨ℓ,hℓ⟩:=hB ⟨z j,hj⟩;have cC:∀ x∈C,ℓ x<=ℓ (z j):=(hℓ ▸ hj).2;have bV (l:I):ℓ (z l)=ℓ a+t l*ℓ u:=by
  rw [cL l,Ge,FC,Fr]
 have bn:=cC _ (hz i);have b0:=cC _ (hz k);rw [bV,bV] at bn b0;have u3:ℓ u=0:=by
  rcases FV (ℓ u) 0 with hn | h | hp
  ·have:=JZ (sub_pos.mpr a2) hn
   nlinarith only [this,bn]
  ·exact h
  ·have:=Jx (sub_pos.mpr nf) hp
   nlinarith only [this,b0]
 intro l;rw [hℓ];refine ⟨hz l,fun x hx=> ?_⟩
 have aq:ℓ (z j)=ℓ (z l):=by simp [bV,u3]
 rw [←aq];exact cC x hx
private lemma p177 {V E:Type*} [E6 V] [Gq V]
  [Io E] [Gb O E] (p:V ->E) (aw:M V)
  (ω ρ:V ->V ->O) (v x y:V)
  (rW:∀ i j,ω i j=ω j i) (rS:∀ i j,ρ i j=ρ j i)
  (aq:∀ i,∑j,ω i j•(p j-p i)=0)
  (hv:∀ j,ω v j≠0 ->v∈aw∧j∈aw)
  (yG:∀ j,ρ v j=0)
  (nD:∀ i j,ρ i j≠0 ->∃ k,ω i k≠0)
  (pd:∀ i,(∑j,ρ i j•(p j-p i))=
   ∑j,(if i∈aw∧j∈aw then ω i j else 0)•(p j-p i))
  (ek:ω x y≠0) (bh:¬(x∈aw∧y∈aw))
  (lL:ρ x y=0):
  ∃ ct:V ->V ->O,
   (∀ i j,ct i j=ct j i)∧(∀ i,∑j,ct i j•(p j-p i)=0)∧
   ct x y≠0∧(∀ j,ct v j=0)∧
   (∀ i,(∃ j,ct i j≠0) ->∃ j,ω i j≠0)∧
   (∀ i j,ct i j=ω i j-(if i∈aw∧j∈aw then ω i j else 0)+ρ i j):=by
 let b1:V ->V ->O:=fun i j=>if i∈aw∧j∈aw then ω i j else 0
 let ct:V ->V ->O:=fun i j=>ω i j-b1 i j+ρ i j
 refine ⟨ct, ?_, ?_, ?_, ?_, ?_,fun _ _=>rfl⟩
 ·intro i j
  by_cases hi:i∈aw<;>by_cases hj:j∈aw<;>
   simp [ct,b1,hi,hj,rW i j,rS i j]
 ·intro i
  simp only [ct,Jp,Ja,FF,Gj];rw [aq,pd];change 0-(∑j,b1 i j•(p j-p i))+(∑j,b1 i j•(p j-p i))=0;abel
 ·simpa only [ct,b1,Gz bh,lL,KO,GZ] using ek
 ·intro j
  by_cases h:ω v j=0
  ·simp [ct,b1,h,yG]
  ·simp [ct,b1,(hv j h).1,(hv j h).2,yG]
 ·rintro i ⟨j,hj⟩
  by_cases h:ω i j=0
  ·apply nD i j
   simpa [ct,b1,h] using hj
  ·exact ⟨j,h⟩
private noncomputable def p14 {V:Type*} [E6 V]
  (ω:V ->V ->O):M V:=by
 classical
 exact E4.filter fun i=>∃ j,ω i j≠0
private lemma p102 {V:Type*} [E6 V]
  {ω ct:V ->V ->O} {v:V} (hv:∃ j,ω v j≠0) (Eo:∀ j,ct v j=0)
  (i1:∀ i,(∃ j,ct i j≠0) ->∃ j,ω i j≠0):
  (p14 ct).card<(p14 ω).card:=by
 classical
 apply Kl;refine M.ssubset_iff_exists_subset_erase.mpr ⟨v,by simpa [p14], ?_⟩
 intro i hi;have nc:∃ j,ct i j≠0:=by simpa [p14] using hi
 refine EX.mpr ⟨?_,by simpa [p14] using i1 i nc⟩
 rintro rfl;obtain ⟨j,hj⟩:=nc;exact hj (Eo j)
private lemma p171 {V E:Type*} [E6 V]
  [Io E] [Gb O E] (p:V ->E) (v:V) (df:M V)
  (t a:V ->O) (El:t v=0) (oA:a v=0)
  (iB:∀ i,t i≠0 ->i∈df)
  (c7:∀ i,a i≠0 ->i∈df)
  (ht:∑j,t j•(p j-p v)=0)
  (ha:∑j,a j•(p j-p v)=0) (jX:∑j,a j=1):
  ∃ ρ:V ->V ->O,(∀ i j,ρ i j=ρ j i)∧(∀ j,ρ v j=0)∧
   (∀ i j,ρ i j≠0 ->i∈df∧j∈df)∧
   (∀ i,∑j,ρ i j•(p j-p i)=t i•(p v-p i)):=by
 classical
 let qo:=∑j,t j;let ρ (i j:V):=a i*t j+t i*a j-(a i*qo)*a j;refine ⟨ρ,fun i j=>by dsimp [ρ];ring,fun j=>by simp [ρ,El,oA], ?_, ?_⟩
 ·intro i j a2
  constructor
  ·by_contra hi
   exact a2 (by simp [ρ,not_not.mp (mt (iB i) hi),
    not_not.mp (mt (c7 i) hi)])
  ·by_contra hj
   exact a2 (by simp [ρ,not_not.mp (mt (iB j) hj),
    not_not.mp (mt (c7 j) hj)])
 ·have kB (b:V ->O) (hb:∑j,b j•(p j-p v)=0) (i:V):
    ∑j,b j•(p j-p i)=(∑j,b j)•(p v-p i):=by
   calc
    _=∑j,b j•((p j-p v)+(p v-p i)):=by
     apply E0 rfl;intro j _;congr 1;abel
    _=_:=by
     simp only [Ik,FF,hb,Hx,HT]
  intro i;simp only [ρ,Jp,Ja,mul_smul,FF,
   Gj,←JS,kB t ht i,kB a ha i,
   jX,Gw]
  change a i•(qo•(p v-p i))+t i•(p v-p i) -
   a i•(qo•(p v-p i))=t i•(p v-p i)
  abel
private lemma p176 {V E:Type*} [E6 V] [Gq V]
  [Io E] [Gb O E] (p:V ->E) (v:V) (S:M V)
  (ω:V ->V ->O) (a:V ->O)
  (aW:∀ i j,ω i j=ω j i)
  (db:∀ i j,ω i j≠0 ->i∈S∧j∈S)
  (aY:∑j,ω v j•(p j-p v)=0)
  (c7:∀ j,a j≠0 ->j∈S.erase v)
  (ha:∑j,a j•(p j-p v)=0) (jX:∑j,a j=1):
  ∃ ρ:V ->V ->O,(∀ i j,ρ i j=ρ j i)∧
   (∀ i j,ρ i j≠0 ->i∈S.erase v∧j∈S.erase v)∧
   (∀ i,∑j,ρ i j•(p j-p i)=∑j,ω i j•(p j-p i)):=by
 let t (j:V):=if j=v then 0 else ω v j
 have ht:∑j,t j•(p j-p v)=0:=by
  rw [←aY];apply E0 rfl;intro j _;by_cases h:j=v<;>simp [t,h]
 obtain ⟨κ,hκsym,_,hκsupp,hκload⟩:=
  p171 p v (S.erase v) t a (by simp [t])
   (by by_contra h;exact (Hz (c7 v h)) rfl)
   (fun j hj=>by
    by_cases h:j=v
    ·simp [t,h] at hj
    ·exact EX.mpr ⟨h,(db v j (by simpa [t,h] using hj)).2⟩)
   c7 ht ha jX
 let hZ (i j:V):=if i=v∨j=v then 0 else ω i j
 refine ⟨fun i j=>hZ i j+κ i j, ?_, ?_, ?_⟩
 ·intro i j
  change hZ i j+κ i j=hZ j i+κ j i;rw [hκsym i j];by_cases hi:i=v<;>by_cases hj:j=v<;>
   simp [hZ,hi,hj,aW i j]
 ·intro i j a2
  by_cases hk:hZ i j=0
  ·exact hκsupp i j (by simpa [hk] using a2)
  ·have hn:¬(i=v∨j=v):=fun h=>hk (Hr h)
   obtain ⟨hi,hj⟩:=not_or.mp hn;obtain ⟨hiS,hjS⟩:=db i j (by simpa [hZ,hn] using hk)
   exact ⟨EX.mpr ⟨hi,hiS⟩,EX.mpr ⟨hj,hjS⟩⟩
 ·intro i
  simp only [Jp,FF,hκload];by_cases hi:i=v
  ·subst i
   simp [hZ,aY]
  ·have fc:∑j,hZ i j•(p j-p i)=
     ∑j∈E4.erase v,ω i j•(p j-p i):=by
    calc
     _=(∑j∈E4.erase v,hZ i j•(p j-p i))+
        hZ i v•(p v-p i):=
      (J2 _ _ (EY v)).symm
     _=_:=by
      simp only [hZ,hi,false_or,Hr,IS,GZ];exact E0 rfl fun j hj=>by rw [Gz (Hz hj)]
   rw [fc,show t i=ω i v by simp [t,hi,aW v i]]
   exact J2 _ _ (EY v)
private lemma p181 {V E:Type*} [E6 V] [Gq V]
  [Io E] [Gb O E] (p:V ->E) (A S:M V) (C5:A⊆S)
  (ω:V ->V ->O) (aW:∀ i j,ω i j=ω j i)
  (db:∀ i j,ω i j≠0 ->i∈S∧j∈S)
  (aY:∀ i∉A,∑j,ω i j•(p j-p i)=0)
  (dD:∀ i∈S,i∉A ->p i∈H2 O (p '' (A:R V))):
  ∃ ρ:V ->V ->O,(∀ i j,ρ i j=ρ j i)∧
   (∀ i j,ρ i j≠0 ->i∈A∧j∈A)∧
   (∀ i,∑j,ρ i j•(p j-p i)=∑j,ω i j•(p j-p i)):=by
 induction S using M.strongInductionOn generalizing ω with
 | _ S ih=>
  by_cases Ai:S⊆A
  ·exact ⟨ω,aW,fun i j h=>⟨Ai (db i j h).1,Ai (db i j h).2⟩,fun _=>rfl⟩
  ·obtain ⟨v,qC,yr⟩:=M.not_subset.mp Ai
   have Cn:A⊆S.erase v:=
    fun j hj=>EX.mpr ⟨fun e=>yr (e ▸ hj),C5 hj⟩
   obtain ⟨B,b,hBA,hb,hv⟩:=eq_affineCombination_of_mem_affineSpan_image (dD v qC yr);let a:V ->O:=fun j=>if j∈B then b j else 0
   have jX:∑j,a j=1:=by
    simpa only [a,←H7,M.filter_mem_eq_inter,M.univ_inter] using hb
   have ha:∑j,a j•(p j-p v)=0:=by
    simp only [a,ite_smul,IS,←H7,M.filter_mem_eq_inter,
     M.univ_inter]
    simpa only [Gr,←hv,G5] using
     (B.sum_smul_vsub_const_eq_affineCombination_vsub b p (p v) hb)
   have tJ:∀ j,a j≠0 ->j∈A:=fun j hj=>
    hBA (show j∈B from by by_contra h;exact hj (Gz h))
   obtain ⟨θ,hθsym,hθsupp,hθload⟩:=p176 p v S ω a aW db
    (aY v yr) (fun j hj=>Cn (tJ j hj)) ha jX
   obtain ⟨ρ,hρsym,hρsupp,hρload⟩:=ih (S.erase v) (M.erase_ssubset qC)
    Cn θ hθsym hθsupp (fun i hi=>(hθload i).trans (aY i hi))
    (fun i hi=>dD i (G1 hi))
   exact ⟨ρ,hρsym,hρsupp,fun i=>(hρload i).trans (hθload i)⟩
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private abbrev p33:=E3 O (Fw 3)
private def p2 (x y z:p33):O:=
 x 0*(y 1*z 2-y 2*z 1) -
 x 1*(y 0*z 2-y 2*z 0)+
 x 2*(y 0*z 1-y 1*z 0)
private def p1 (n x:p33):O:=
 n 0*x 0+n 1*x 1+n 2*x 2
private lemma p49 (n e u v w:p33)
  (he:p1 n e=0) (hu:p1 n u=0):
  p1 n v*p2 e u w=p1 n w*p2 e u v:=by
 linear_combination (norm:=skip) (p2 v u w)*he+(p2 e v w)*hu
 unfold p2 p1;ring
private lemma p185 (e u v:p33):
  p2 e u v= -p2 e v u:=by
 unfold p2;ring
private lemma p188 (e u v w n₁ n₂:p33)
  (fU:p1 n₁ e=0) (hI:p1 n₁ u=0)
  (ku:p1 n₁ v<0) (eq:p1 n₁ w<0)
  (en:p1 n₂ e=0) (iE:p1 n₂ v=0)
  (iC:p1 n₂ u<0) (dE:p1 n₂ w<0)
  (be:p2 e u w<0):
  0<p2 e v w:=by
 have hd:p2 e u v<0:=by
  by_contra! h;have fX:=Ij eq.le h;rw [←p49 n₁ e u v w fU hI] at fX;exact (mul_pos_of_neg_of_neg ku be).not_ge fX
 have hs:0<p2 e v u:=by
  rw [p185 e v u];exact KL.mpr hd
 by_contra! h;have fX:=K1 iC.le h;rw [p49 n₂ e v u w en iE] at fX;exact (mul_neg_of_neg_of_pos dE hs).not_ge fX
private lemma p72 (n w:p33) (hw:p1 n w<0):
  0<p1 n n:=by
 unfold p1 at*;by_contra! h;have EB:=JV (n 0);have be:=JV (n 1);have bs:=JV (n 2);have aY (a:O) (ha:a*a<=0):a=0:=
  mul_self_eq_zero.mp (le_antisymm ha (JV a))
 rw [aY (n 0) (by linarith),aY (n 1) (by linarith),
  aY (n 2) (by linarith)] at hw
 simp at hw
private lemma p187 (e u w n:p33)
  (he:p1 n e=0) (hu:p1 n u=0)
  (hw:p1 n w<0):
  0<p2 e u n↔p2 e u w<0:=by
 have hn:=p72 n w hw;have dF:=p49 n e u n w he hu;constructor
 ·intro h
  by_contra! h';exact (mul_neg_of_neg_of_pos hw h).not_ge
   (dF ▸ H3 hn.le h')
 ·intro h
  by_contra! h';exact (JZ hn h).not_ge
   (dF.symm ▸ K1 hw.le h')
private lemma p189 (e u v w n₁ n₂:p33)
  (fU:p1 n₁ e=0) (hI:p1 n₁ u=0)
  (ku:p1 n₁ v<0) (eq:p1 n₁ w<0)
  (en:p1 n₂ e=0) (iE:p1 n₂ v=0)
  (iC:p1 n₂ u<0) (dE:p1 n₂ w<0)
  (be:0<p2 e u n₁):
  p2 e v n₂<0:=by
 have bm:=p188 e u v w n₁ n₂ fU hI ku eq
  en iE iC dE ((p187 e u w n₁ fU hI eq).mp be)
 by_contra! h;have fX:=Jx (p72 n₂ w dE) bm;rw [p49 n₂ e v n₂ w en iE] at fX;exact fX.not_ge (Ij dE.le h)
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private lemma p130 {d:Y} (V:M (E d))
  (af:EU O (U O (W V))=(V:R (E d)))
  (F:L0 V) (aF:X F.1=2):
  ∃ (n:Y) (cyc:Fw n≃{v:V//v.1∈F.1})
   (q:Fw n ->E 2) (ad:E d) (L:E 2→ₗᵢ[O] E d),
   3<=n∧Fe q∧
   (∀ i,ad+L (q i)=(cyc i).1.1)∧
   (∀ a b c:Fw n,a<b ->b<c ->0<det2 (q b-q a) (q c-q a))∧
   ∀ i j,(L7 V).Adj (cyc i).1 (cyc j).1↔
    ∃ k,({q i,q j}:R (E 2))={q k,q (finNext k)}:=by
 classical
 let T:=V.filter (·∈F.1)
 have hT:U O (W T)=F.1:=by
  have bU:(T:R (E d))=(V:R (E d))∩F.1:=by ext x;simp [T]
  rw [bU,←Lg V F.2.2]
 have oi:T.Nonempty:=by
  by_contra h;rw [Fm.mp h,GS,Gp] at hT;have aJ:=F.2.1;rw [←hT] at aJ;exact R.not_nonempty_empty aJ
 obtain ⟨S,ad,L,h0,hφhull,hφexp,_,hφext,_⟩:=
  exists_full_dim_linearIsometry T oi (hT.symm ▸ aF)
 obtain ⟨uU,_,hUext,hUhull⟩:=polytope_extremePoints_finset S;let φ:E 2 ->E d:=fun y=>ad+L y
 have vK:Fe φ:=fun x y h=>L.injective (Hg h)
 have yJ:φ '' (uU:R (E 2))=(T:R (E d)):=by
  rw [hUext,←hφext,hφhull,hT,LB F.2.2,af];ext x;simp [T]
 have oj:EU O (U O (W uU))=(uU:R (E 2)):=
  hUhull ▸ hUext.symm
 obtain ⟨order,aX,_,ao,dm,hexhaust⟩:=
  polygon_cyclic_order uU (hUhull.symm ▸ h0) oj
 let q (i:Fw uU.card):=(order i).1;have hq:Fe q:=fun i j h=>order.injective (EW h)
 have qj (i:Fw uU.card):φ (q i)∈T:=
  Fj.mp (yJ ▸ Fo φ (order i).2)
 let f (i:Fw uU.card):{v:V//v.1∈F.1}:=
  ⟨⟨φ (q i),(ES.mp (qj i)).1⟩,(ES.mp (qj i)).2⟩
 have hf:Go f:=by
  refine ⟨fun i j h=>hq (vK (E8 (fun v:{v:V//v.1∈F.1}=>v.1.1) h)), ?_⟩
  intro v;have hv:v.1.1∈(T:R (E d)):=
   Fj.mpr (ES.mpr ⟨v.1.2,v.2⟩)
  rw [←yJ] at hv;obtain ⟨y,hy,hyv⟩:=hv;obtain ⟨i,hi⟩:=order.surjective ⟨y,hy⟩;exact ⟨i,EW (EW ((E8 φ (E8 Fc hi)).trans hyv))⟩
 let cyc:=Gh f hf;refine ⟨uU.card,cyc,q,ad,L,aX,hq,fun _=>rfl,ao, ?_⟩
 let b9:E 2→ᵃ[O] E d:=
  ⟨φ,L.toLinearMap,fun _ _=>by
   simp only [φ,Ic,Ge,GH];abel⟩
 let cc (i j:Fw uU.card):=U O ({q i,q j}:R (E 2));have gU (i j:Fw uU.card):
   φ '' cc i j=U O ({(cyc i).1.1,(cyc j).1.1}:R (E d)):=by
  change b9 '' U O _=_;rw [b9.image_convexHull,R.image_pair];rfl
 have ax (i j:Fw uU.card):cc i j⊆U O (W uU):=
  Ld (by rintro x (rfl | rfl);exacts [(order i).2,(order j).2])
 have ko (i j:Fw uU.card):
   E5 O (U O (W uU)) (cc i j)↔
    E5 O F.1 (U O ({(cyc i).1.1,(cyc j).1.1}:R (E d))):=by
  rw [hUhull,←gU,←hT];exact hφexp _ (hUhull ▸ ax i j)
 have iD (i j:Fw uU.card)
   (h:E5 O (U O (W uU)) (cc i j)):
   EU O (cc i j)={q i,q j}:=by
  refine GQ Ga ?_;rw [LB h,oj];rintro x (rfl | rfl)
  ·exact ⟨(order i).2,EV O _ (FL _ _)⟩
  ·exact ⟨(order j).2,EV O _ (FM _ rfl)⟩
 intro i j;constructor
 ·rintro ⟨ar,h⟩
  have po:q i≠q j:=fun e=>ar (E8 (fun z=>(cyc z).1) (hq e))
  have bd:X (cc i j)=1:=by
   unfold cc X;rw [←FB,Gt,FB,H6];exact FP (sub_ne_zero.mpr po)
  have h':E5 O (U O (W uU)) (cc i j):=
   (ko i j).mpr (isExposed_of_subset h
    (Ii (by rintro x (rfl | rfl);exacts [(cyc i).2,(cyc j).2])
     (hT ▸ FU O _)) F.2.2.subset)
  obtain ⟨k,hk⟩:=hexhaust _ ⟨q i,EV O _ (FL _ _)⟩ h' bd;change cc i j=cc k (finNext k) at hk;exact ⟨k,(iD i j h').symm.trans
   ((E8 (EU O) hk).trans (iD k (finNext k) (dm k)))⟩
 ·rintro ⟨k,hk⟩
  have DQ:q k≠q (finNext k):=by
   intro h;have bV:=E8 I4 (hq h);rw [p43] at bV
   split_ifs at bV<;>omega
  have a2:(cyc i).1≠(cyc j).1:=by
   intro h;have uo:=cyc.injective (EW h);subst j;have be:q k=q i:=by
    have hx:q k∈({q i,q i}:R (E 2)):=hk.symm ▸ FL _ _;simpa using hx
   have bs:q (finNext k)=q i:=by
    have hx:q (finNext k)∈({q i,q i}:R (E 2)):=
     hk.symm ▸ FM _ rfl
    simpa using hx
   exact DQ (be.trans bs.symm)
  refine ⟨a2,Li V F.2.2 ((ko i j).mp ?_)⟩;change E5 O _ (U O ({q i,q j}:R (E 2)));rw [hk];exact dm k
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p152 {m:Y}
  (rR:Fw m ->Fw m ->Prop) (aW:∀ i j,rR i j ->rR j i)
  (bz:∀ a b c d,a<c ->c<b ->b<d ->rR a b ->¬rR c d)
  (ar:∃ i j,rR i j):
  ∃ v,(∃ j,rR v j)∧
   (∀ i j,rR v i ->rR v j ->i<v ->j<v ->i=j)∧
   (∀ i j,rR v i ->rR v j ->v< i ->v<j ->i=j):=by
 classical
 let gw (v:Fw m):=∃ j,rR v j;let lV (a b:Fw m):=rR a b∧
  (∃ v,gw v∧a<v∧v<b)∧
  (∃ w,gw w∧(w<a∨b<w))
 by_cases i7:∃ n:Y,∃ a b,lV a b∧b.val-a.val=n
 ·obtain ⟨a,b,⟨al,⟨v,hv,oA,hvb⟩,⟨w,hw,hwout⟩⟩,hn⟩:=
   Hq i7
  have sC:∀ i,rR v i ->a<=i∧i<=b:=by
   intro i hi;constructor
   ·exact I8 fun h=>bz i v a b h oA hvb (aW _ _ hi) al
   ·exact I8 fun h=>bz a b v i oA hvb h al hi
  have jn (i j:Fw m) (hi:rR v i) (hj:rR v j) (a2:i<j):
    ¬(j<v∨v< i):=by
   have vT:=sC i hi;have DO:=sC j hj;rintro (uq | vk)
   ·have hc:lV i v:=⟨aW _ _ hi,⟨j,⟨v,aW _ _ hj⟩,a2,uq⟩,
     ⟨w,hw,hwout.imp (fun h=>h.trans_le vT.1) (fun h=>hvb.trans h)⟩⟩
    have a3:v.val-i.val<IU i7:=by
     rw [←hn];omega
    exact Ip i7 a3 ⟨i,v,hc,rfl⟩
   ·have hc:lV v j:=⟨hj,⟨i,⟨v,aW _ _ hi⟩,vk,a2⟩,
     ⟨w,hw,hwout.imp (fun h=>h.trans oA) (fun h=>DO.2.trans_lt h)⟩⟩
    have a3:j.val-v.val<IU i7:=by
     rw [←hn];omega
    exact Ip i7 a3 ⟨v,j,hc,rfl⟩
  refine ⟨v,hv, ?_, ?_⟩
  ·intro i j hi hj xl uq
   rcases FV i j with h | h | h
   ·exact (jn i j hi hj h (FI uq)).elim
   ·exact h
   ·exact (jn j i hj hi h (FI xl)).elim
  ·intro i j hi hj vk hvj
   rcases FV i j with h | h | h
   ·exact (jn i j hi hj h (FE vk)).elim
   ·exact h
   ·exact (jn j i hj hi h (FE hvj)).elim
 ·have hn:∀ a b,¬lV a b:=fun a b h=>i7 ⟨_,a,b,h,rfl⟩
  by_cases gZ:∃ v,gw v∧(∃ x,gw x∧x<v)∧(∃ y,gw y∧v<y)
  ·obtain ⟨v,hv,⟨x,hx,zE⟩,⟨y,hy,hvy⟩⟩:=gZ
   have bn (i j:Fw m) (hi:rR v i) (hj:rR v j) (a2:i<j) (uq:j<v):
     False:=hn i v ⟨aW _ _ hi,⟨j,⟨v,aW _ _ hj⟩,a2,uq⟩,y,hy,FE hvy⟩
   have b0 (i j:Fw m) (hi:rR v i) (hj:rR v j) (vk:v< i) (a2:i<j):
     False:=hn v j ⟨hj,⟨i,⟨v,aW _ _ hi⟩,vk,a2⟩,x,hx,FI zE⟩
   refine ⟨v,hv, ?_, ?_⟩
   ·intro i j hi hj xl uq
    rcases FV i j with h | h | h
    ·exact (bn i j hi hj h uq).elim
    ·exact h
    ·exact (bn j i hj hi h xl).elim
   ·intro i j hi hj vk hvj
    rcases FV i j with h | h | h
    ·exact (b0 i j hi hj vk h).elim
    ·exact h
    ·exact (b0 j i hj hi hvj h).elim
  ·obtain ⟨v,j,hvj⟩:=ar
   refine ⟨v,⟨j,hvj⟩, ?_, ?_⟩
   ·intro a b ha hb oA q6
    rcases FV a b with h | h | h
    ·exact (gZ ⟨b,⟨v,aW _ _ hb⟩,⟨a,⟨v,aW _ _ ha⟩,h⟩,v,⟨a,ha⟩,q6⟩).elim
    ·exact h
    ·exact (gZ ⟨a,⟨v,aW _ _ ha⟩,⟨b,⟨v,aW _ _ hb⟩,h⟩,v,⟨a,ha⟩,oA⟩).elim
   ·intro a b ha hb hva hvb
    rcases FV a b with h | h | h
    ·exact (gZ ⟨a,⟨v,aW _ _ ha⟩,⟨v,⟨a,ha⟩,hva⟩,b,⟨v,aW _ _ hb⟩,h⟩).elim
    ·exact h
    ·exact (gZ ⟨b,⟨v,aW _ _ hb⟩,⟨v,⟨a,ha⟩,hvb⟩,a,⟨v,aW _ _ ha⟩,h⟩).elim
private lemma p151 {m:Y}
  (p:Fw m ->E 2) (a8:Fe p)
  (ao:∀ a b c:Fw m,a<b ->b<c→
   0<det2 (p b-p a) (p c-p a))
  (ω:Fw m ->Fw m ->O) (aW:∀ i j,ω i j=ω j i)
  (fe:∀ i,ω i i=0)
  (bz:∀ a b c d,a<c ->c<b ->b<d ->ω a b≠0 ->ω c d=0)
  (aq:∀ i,∑j,ω i j•(p j-p i)=0):
  ∀ i j,ω i j=0:=by
 classical
 intro i j;by_contra a2;obtain ⟨v,⟨k,hk⟩,bn,b0⟩:=p152
  (fun a b=>ω a b≠0) (fun a b h=>by rwa [←aW a b])
  (fun a b c d ha hb hc al ie=>ie (bz a b c d ha hb hc al))
  ⟨i,j,a2⟩
 let nN:=E4.filter fun a=>ω v a≠0
 have aj (a):a∈nN↔ω v a≠0:=by simp [nN]
 have hN:∑a∈nN,ω v a•(p a-p v)=0:=by
  rw [←aq v];apply HA (HH _);intro a _ ha;rw [not_ne_iff.mp (fun h=>ha ((aj a).2 h)),IS]
 have xo:k≠v:=fun e=>hk (e.symm ▸ fe v)
 by_cases hl:∃ l,ω v l≠0∧l≠k
 ·obtain ⟨l,hl,xv⟩:=hl
  have uu:l≠v:=fun e=>hl (e.symm ▸ fe v)
  have CM:¬(k<v∧l<v)∧¬(v<k∧v<l):=
   ⟨fun h=>xv (bn l k hl hk h.2 h.1),fun h=>xv (b0 l k hl hk h.2 h.1)⟩
  have cT:k<v∧v<l∨l<v∧v<k:=by
   rcases HN xo with h | h<;>
    rcases HN uu with h' | h'<;>tauto
  have tp:nN={k,l}:=by
   ext a;simp only [aj,GU,G3];refine ⟨fun ha=> ?_,fun h=>h.elim (fun e=>e.symm ▸ hk) (fun e=>e.symm ▸ hl)⟩
   have Ar:a≠v:=fun e=>ha (e.symm ▸ fe v)
   rcases cT with ⟨ro,hl'⟩ | ⟨hl',ro⟩<;>
    rcases HN Ar with h | h
   ·exact FI (bn a k ha hk h ro)
   ·exact FE (b0 a l ha hl h hl')
   ·exact FE (bn a l ha hl h hl')
   ·exact FI (b0 a k ha hk h ro)
  have hd:det2 (p k-p v) (p l-p v)≠0:=by
   rcases cT with ⟨Bf,hvl⟩ | ⟨ni,hvk⟩
   ·have hp:=ao k v l Bf hvl
    have e:det2 (p k-p v) (p l-p v)= -det2 (p v-p k) (p l-p k):=by
     simp only [det2,HK];ring
    rw [e];linarith
   ·have hp:=ao l v k ni hvk
    have e:det2 (p k-p v) (p l-p v)=det2 (p v-p l) (p k-p l):=by
     simp only [det2,HK];ring
    rw [e];linarith
  rw [tp,H8 (by simpa using xv.symm),Jm] at hN
  exact hk (linear_indep_of_det2_ne_zero hd hN).1
 ·have tp:nN={k}:=by
   ext a;simp only [aj,G3];exact ⟨fun ha=>not_not.mp (fun h=>hl ⟨a,ha,h⟩),fun e=>e.symm ▸ hk⟩
  rw [tp,Jm] at hN;exact hk ((smul_eq_zero.mp hN).resolve_right (sub_ne_zero.mpr (a8.ne xo)))
private lemma p196 {V mM:Type*}
  [E6 V] [Io mM] [Gb O mM] {n:Y}
  (A:M V) (cyc:Fw n≃A) (p:V ->mM)
  (q:Fw n ->E 2) (hq:Fe q)
  (ao:∀ a b c:Fw n,a<b ->b<c→
   0<det2 (q b-q a) (q c-q a))
  (L:E 2→ₗ[O] mM) (jS:Fe L)
  (hL:∀ a b,L (q b-q a)=p (cyc b)-p (cyc a))
  (ω:V ->V ->O) (aW:∀ i j,ω i j=ω j i)
  (fe:∀ i,ω i i=0)
  (hA:∀ i j,ω i j≠0 ->i∈A∧j∈A)
  (bz:∀ a b c d:Fw n,a<c ->c<b ->b<d→
   ω (cyc a) (cyc b)≠0 ->ω (cyc c) (cyc d)=0)
  (aq:∀ i,∑j,ω i j•(p j-p i)=0):
  ∀ i j,ω i j=0:=by
 classical
 let ρ (a b:Fw n):=ω (cyc a) (cyc b);have j7 (a:Fw n):∑b,ρ a b•(q b-q a)=0:=by
  apply jS;rw [Kh,HJ];simp only [FC,hL];change∑b,ω (cyc a) (cyc b)•(p (cyc b)-p (cyc a))=0;rw [cyc.sum_comp (fun b:A=>ω (cyc a) b•(p b-p (cyc a)))]
  rw [←Kw A (fun _=>Iff.rfl)
   (fun b:V=>ω (cyc a) b•(p b-p (cyc a)))]
  rw [←aq (cyc a)];apply HA (HH _);intro j _ hj;rw [not_ne_iff.mp (fun h=>hj (hA _ _ h).2),IS]
 have hz:=p151 q hq ao ρ
  (fun a b=>aW (cyc a) (cyc b)) (fun a=>fe (cyc a)) bz j7
 intro i j;by_contra h;obtain ⟨hi,hj⟩:=hA i j h;apply h;simpa [ρ] using hz (cyc.symm ⟨i,hi⟩) (cyc.symm ⟨j,hj⟩)
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private def p10 {n:Y} (A:M (Fw n)) (a b:Fw n):Prop:=
 a<b∧(a.val+1=b.val∨
  (a.val=0∧(b.val+1=n∨b∈A))∨
  (a∈A∧∀ s∈A,a<s ->b<=s))
private lemma p65 {n:Y} (A:M (Fw n)) {a b c d:Fw n}
  (ft:a<c) (fE:c<b) (mf:b<d)
  (al:p10 A a b) (ie:p10 A c d):False:=by
 rcases al.2 with h | ⟨_,h | hb⟩ | ⟨_,al⟩
 ·omega
 ·have:=d.isLt
  omega
 ·rcases ie.2 with h | ⟨h,_⟩ | ⟨_,ie⟩
  ·omega
  ·omega
  ·exact (Ib mf) (ie b hb fE)
 ·rcases ie.2 with h | ⟨h,_⟩ | ⟨hc,_⟩
  ·omega
  ·omega
  ·exact (Ib fE) (al c hc ft)
private lemma p105 {n:Y} (A:M (Fw n))
  (o:Fw n) (ho:o.val=0) (fO:o∈A) {a b:Fw n} (al:a<b)
  (ff:¬p10 A a b):
  ∃ c d,p10 A c d∧
   ((a<c∧c<b∧b<d)∨(c<a∧a<d∧d<b)):=by
 classical
 have gT:a.val+1<b.val:=by
  have ar:a.val+1≠b.val:=fun h=>ff ⟨al,FI h⟩
  omega
 have jC (v:Fw n) (D3:o<v):
   ∃ c∈A,c<v∧∀ s∈A,c<s ->v<=s:=by
  let B:=A.filter (·<v)
  have hB:B.Nonempty:=⟨o,ES.mpr ⟨fO,D3⟩⟩;let c:=B.max' hB;have hc:=ES.mp (B.max'_mem hB);refine ⟨c,hc.1,hc.2,fun s hs hcs=>I8 fun sE=> ?_⟩
  exact (Ib hcs) (B.le_max' s (ES.mpr ⟨hs,sE⟩))
 by_cases ha:a∈A
 ·have xj:∃ s∈A,a<s∧s<b:=by
   by_contra h;apply ff;exact ⟨al,FE (FE ⟨ha,fun s hs sa=>I8 fun nK=>
    h ⟨s,hs,sa,nK⟩⟩)⟩
  by_cases Do:a=o
  ·subst a
   have Ds:b∉A:=fun h=>ff ⟨al,FE (FI ⟨ho,FE h⟩)⟩
   have Aw:b.val+1<n:=by
    have ar:b.val+1≠n:=fun h=>
     ff ⟨al,FE (FI ⟨ho,FI h⟩)⟩
    have:=b.isLt;omega
   let d:Fw n:=⟨b.val+1,Aw⟩;obtain ⟨c,hc,fE,km⟩:=jC b al;obtain ⟨s,hs,hos,nK⟩:=xj;have D2:o<c:=by
    have pF:s<=c:=I8 fun h=>(Ib nK) (km s hs h)
    exact hos.trans_le pF
   have mf:b<d:=by change b.val<b.val+1;omega
   refine ⟨c,d,⟨fE.trans mf,FE (FE ⟨hc, ?_⟩)⟩,FI ⟨D2,fE,mf⟩⟩;intro s hs hcs;have h:=km s hs hcs;have ar:s≠b:=fun e=>Ds (e ▸ hs)
   have a3:b<s:=FH h (If ar);change b.val+1<=s.val;omega
  ·obtain ⟨s,hs,sa,nK⟩:=xj
   have zj:o<a:=by
    have ar:a.val≠o.val:=fun h=>Do (HI h)
    omega
   exact ⟨o,s,⟨zj.trans sa,FE (FI ⟨ho,FE hs⟩)⟩,
    FE ⟨zj,sa,nK⟩⟩
 ·have zj:o<a:=by
   have ar:a.val≠o.val:=fun h=>ha (HI h ▸ fO)
   omega
  obtain ⟨c,hc,eb,km⟩:=jC a zj;let d:Fw n:=⟨a.val+1,by have:=b.isLt;omega⟩
  have yZ:a<d:=by change a.val<a.val+1;omega
  have jG:d<b:=gT;refine ⟨c,d,⟨eb.trans yZ,FE (FE ⟨hc, ?_⟩)⟩,FE ⟨eb,yZ,jG⟩⟩;intro s hs hcs;have h:=km s hs hcs;have ar:s≠a:=fun e=>ha (e ▸ hs)
  have a3:a<s:=FH h (If ar);change a.val+1<=s.val;omega
private lemma p104 {n m:Y} (A:M (Fw n))
  (aX:A.card=m) (o:Fw n) (ho:o.val=0) (fO:o∈A)
  (a b:Fw m) (al:a<b) (dC:a.val=0∨a.val+1=b.val):
  p10 A (A.orderEmbOfFin aX a) (A.orderEmbOfFin aX b):=by
 let e:=A.orderEmbOfFin aX;have he (i):e i∈A:=A.orderEmbOfFin_mem aX i;have f7 (s:Fw n) (hs:s∈A):∃ k:Fw m,e k=s:=by
  obtain ⟨k,hk⟩:=(A.orderIsoOfFin aX).surjective ⟨s,hs⟩;exact ⟨k,E8 Fc hk⟩
 refine ⟨e.strictMono al,FE ?_⟩;rcases dC with ha | j0
 ·obtain ⟨k,hk⟩:=f7 o fO
  have Dn:a<=k:=by omega
  have AO:e a<=o:=(e.monotone Dn).trans_eq hk;change (e a).val<=o.val at AO;have hz:(e a).val=0:=by omega
  exact FI ⟨hz,FE (he b)⟩
 ·refine FE ⟨he a,fun s hs sa=>I8 fun nK=> ?_⟩
  obtain ⟨k,rfl⟩:=f7 s hs;have be:=e.lt_iff_lt.mp sa;have bs:=e.lt_iff_lt.mp nK;omega
private lemma p32 {n:Y} (p:Fw n ->E 2)
  (ao:∀ a b c:Fw n,a<b ->b<c→
   0<det2 (p b-p a) (p c-p a))
  (a b c:Fw n):
  0<det2 (p b-p a) (p c-p a)↔
   (a<b∧b<c)∨(b<c∧c<a)∨(c<a∧a<b):=by
 have iM (x y z:Fw n):
   det2 (p y-p x) (p z-p x)=det2 (p z-p y) (p x-p y):=by
  simp only [det2,HK];ring
 rcases FV a b with al | rfl | gL
 ·rcases FV b c with cj | rfl | fE
  ·simp [ao _ _ _ al cj,al,cj]
  ·simp [det2_self];omega
  ·rcases FV a c with ft | rfl | eb
   ·rw [LN (p b-p a),KL]
    have h:=ao a c b ft fE;exact iff_of_false (JQ h) (by omega)
   ·simp [det2];omega
   ·rw [←iM c a b]
    exact iff_of_true (ao c a b eb al) (by omega)
 ·simp [det2];omega
 ·rcases FV a c with ft | rfl | eb
  ·rw [iM,LN (p c-p b),KL]
   exact iff_of_false (JQ (ao b a c gL ft)) (by omega)
  ·simp [det2];omega
  ·rcases FV b c with cj | rfl | fE
   ·rw [iM]
    exact iff_of_true (ao b c a cj eb) (by omega)
   ·simp [det2_self];omega
   ·rw [←iM c a b,LN (p a-p c),KL]
    exact iff_of_false (JQ (ao c b a fE gL)) (by omega)
private lemma p71 {n:Y} (p:Fw n ->E 2)
  (ao:∀ a b c:Fw n,a<b ->b<c→
   0<det2 (p b-p a) (p c-p a))
  (edge:Fw n ->Fw n ->Prop) (aW:∀ a b,edge a b ->edge b a)
  (bz:∀ a b c d,a<c ->c<b ->b<d ->edge a b ->¬edge c d)
  {a b c:Fw n} (al:a<b) (cj:b<c)
  (m6:edge a b) (t7:edge b c) (fI:edge a c):
  let qq (v x y r:Fw n):=
   0<det2 (p x-p v) (p r-p v)∧0<det2 (p r-p v) (p y-p v)
  (∀ r,edge a r ->¬qq a b c r)∧
  (∀ r,edge b r ->¬qq b c a r)∧
  (∀ r,edge c r ->¬qq c a b r):=by
 dsimp only;simp only [p32 p ao];refine ⟨?_, ?_, ?_⟩
 ·rintro r her ⟨be,bs⟩
  have Dt:b<r:=by omega
  have Eb:r<c:=by omega
  exact bz a r b c al Dt Eb her t7
 ·rintro r her ⟨be,bs⟩
  have ei:r<a∨c<r:=by omega
  rcases ei with hra | y5
  ·exact bz r b a c hra al cj (aW _ _ her) fI
  ·exact bz a c b r al cj y5 fI her
 ·rintro r her ⟨be,bs⟩
  have Dp:a<r:=by omega
  have Ea:r<b:=by omega
  exact bz a b r c Dp Ea cj m6 (aW _ _ her)
private lemma p149 {n:Y}
  (edge:Fw n ->Fw n ->Prop)
  (as:∀ a b,a.val+1=b.val ->edge a b)
  (aA:∀ a b c d,a<c ->c<b ->b<d ->edge a b ->¬edge c d)
  (dU:∀ a b,a<b ->¬edge a b ->∃ c d,edge c d∧
   ((a<c∧c<b∧b<d)∨(c<a∧a<d∧d<b)))
  {a b:Fw n} (al:edge a b) (gT:a.val+1<b.val):
  ∃! c,a<c∧c<b∧edge a c∧edge c b:=by
 classical
 let C:=E4.filter fun c:Fw n=>a<c∧c<b∧edge a c
 let d:Fw n:=⟨a.val+1,by have:=b.isLt;omega⟩
 have hC:C.Nonempty:=⟨d,ES.mpr
  ⟨EY _,by change a.val<a.val+1;omega,gT,as _ _ rfl⟩⟩
 let c:=C.max' hC;obtain ⟨ft,fE,fI⟩:=(ES.mp (C.max'_mem hC)).2;have i6:edge c b:=by
  by_contra hn;obtain ⟨x,y,hexy,h⟩:=dU c b fE hn;rcases h with ⟨hcx,qD,sd⟩ | ⟨hxc,hcy,hyb⟩
  ·exact aA a b x y (ft.trans hcx) qD sd al hexy
  ·rcases FV x a with mK | rfl | ic
   ·exact aA x y a b mK (ft.trans hcy) hyb hexy al
   ·exact (Ib hcy) (C.le_max' y (ES.mpr
     ⟨EY _,ft.trans hcy,hyb,hexy⟩))
   ·exact aA a c x y ic hxc hcy fI hexy
 refine ⟨c,⟨ft,fE,fI,i6⟩,fun x ⟨ic,qD,heax,hexb⟩=> ?_⟩
 rcases FV x c with hxc | h | hcx
 ·exact (aA a c x b ic hxc fE fI hexb).elim
 ·exact h
 ·exact (aA a x c b ft hcx qD heax i6).elim
private lemma p150 {n:Y}
  (edge:Fw n ->Fw n ->Prop)
  (as:∀ a b,a.val+1=b.val ->edge a b)
  (pU:∀ a b,a.val=0 ->b.val+1=n ->edge a b)
  (aA:∀ a b c d,a<c ->c<b ->b<d ->edge a b ->¬edge c d)
  (dU:∀ a b,a<b ->¬edge a b ->∃ c d,edge c d∧
   ((a<c∧c<b∧b<d)∨(c<a∧a<d∧d<b)))
  {a b:Fw n} (al:a<b) (m6:edge a b)
  (uP:0<a.val∨b.val+1<n):
  ∃! c,(c<a∧edge c a∧edge c b)∨(b<c∧edge a c∧edge b c):=by
 classical
 have k2:(∃ c,c<a∧edge c b)∨(∃ c,b<c∧edge a c):=by
  by_contra hn;have bn:∀ c,c<a ->¬edge c b:=fun c hc he=>hn (FI ⟨c,hc,he⟩)
  have b0:∀ c,b<c ->¬edge a c:=fun c hc he=>hn (FE ⟨c,hc,he⟩)
  by_cases ha:0<a.val
  ·let C:=E4.filter fun c:Fw n=>c<a∧edge c a
   let p:Fw n:=⟨a.val-1,by have:=a.isLt;omega⟩
   have hp:p.val+1=a.val:=by change a.val-1+1=a.val;omega
   have hC:C.Nonempty:=⟨p,ES.mpr
    ⟨EY _,by omega,as _ _ hp⟩⟩
   let c:=C.min' hC;obtain ⟨eb,heca⟩:=(ES.mp (C.min'_mem hC)).2;obtain ⟨x,y,hexy,h⟩:=dU c b (eb.trans al) (bn c eb);rcases h with ⟨hcx,qD,sd⟩ | ⟨hxc,hcy,hyb⟩
   ·rcases FV x a with mK | rfl | ic
    ·exact aA c a x y hcx mK (al.trans sd) heca hexy
    ·exact b0 y sd hexy
    ·exact aA a b x y ic qD sd m6 hexy
   ·rcases FV y a with hya | rfl | hay
    ·exact aA x y c a hxc hcy hya hexy heca
    ·exact (Ib hxc) (C.min'_le x
      (ES.mpr ⟨EY _,hxc.trans eb,hexy⟩))
    ·exact aA x y a b (hxc.trans eb) hay hyb hexy m6
  ·have hl:b.val+1<n:=uP.resolve_left ha
   let c:Fw n:=⟨n-1,by have:=b.isLt;omega⟩
   have fE:b<c:=by change b.val<n-1;omega
   exact b0 c fE (pU a c (by omega) (by change n-1+1=n;omega))
 have i7:∃ c,(c<a∧edge c a∧edge c b)∨(b<c∧edge a c∧edge b c):=by
  rcases k2 with ⟨x,mK,hexb⟩ | ⟨y,sd,heay⟩
  ·let C:=E4.filter fun c:Fw n=>c<a∧edge c b
   have hC:C.Nonempty:=⟨x,ES.mpr ⟨EY _,mK,hexb⟩⟩;let c:=C.max' hC;obtain ⟨eb,i6⟩:=(ES.mp (C.max'_mem hC)).2;refine ⟨c,FI ⟨eb, ?_,i6⟩⟩;by_contra hn;obtain ⟨u,v,heuv,h⟩:=dU c a eb hn;rcases h with ⟨AH,hua,oA⟩ | ⟨huc,hcv,hva⟩
   ·rcases FV v b with hvb | rfl | q6
    ·exact aA u v a b hua oA hvb heuv m6
    ·exact (Ib AH) (C.le_max' u (ES.mpr
      ⟨EY _,hua,heuv⟩))
    ·exact aA c b u v AH (hua.trans al) q6 i6 heuv
   ·exact aA u v c b huc hcv (hva.trans al) heuv i6
  ·let C:=E4.filter fun c:Fw n=>b<c∧edge a c
   have hC:C.Nonempty:=⟨y,ES.mpr ⟨EY _,sd,heay⟩⟩;let c:=C.min' hC;obtain ⟨cj,fI⟩:=(ES.mp (C.min'_mem hC)).2;refine ⟨c,FE ⟨cj,fI, ?_⟩⟩;by_contra hn;obtain ⟨u,v,heuv,h⟩:=dU b c cj hn;rcases h with ⟨hbu,huc,hcv⟩ | ⟨hub,q6,hvc⟩
   ·exact aA a c u v (al.trans hbu) huc hcv fI heuv
   ·rcases FV u a with hua | rfl | hau
    ·exact aA u v a c hua (al.trans q6) hvc heuv fI
    ·exact (Ib hvc) (C.min'_le v (ES.mpr
      ⟨EY _,q6,heuv⟩))
    ·exact aA a b u v hau hub q6 m6 heuv
 obtain ⟨c,hc⟩:=i7;refine ⟨c,hc,fun x hx=> ?_⟩
 rcases hc with ⟨eb,heca,i6⟩ | ⟨cj,fI,t7⟩<;>
  rcases hx with ⟨mK,hexa,hexb⟩ | ⟨tN,heax,hebx⟩
 ·rcases FV x c with hxc | h | hcx
  ·exact (aA x a c b hxc eb al hexa i6).elim
  ·exact h
  ·exact (aA c a x b hcx mK al heca hexb).elim
 ·exact (aA c b a x eb al tN i6 heax).elim
 ·exact (aA x b a c mK al cj hexb fI).elim
 ·rcases FV x c with hxc | h | hcx
  ·exact (aA a x b c al tN hxc heax t7).elim
  ·exact h
  ·exact (aA a c b x al cj hcx fI hebx).elim
private lemma p73 {n:Y}
  (A:M (Fw n)) (o:Fw n) (ho:o.val=0) (fO:o∈A)
  (p:Fw n ->E 2)
  (ao:∀ a b c:Fw n,a<b ->b<c→
   0<det2 (p b-p a) (p c-p a))
  {a b:Fw n} (al:p10 A a b):
  ((0<a.val∨b.val+1<n)→
   ∃! c,0<det2 (p b-p a) (p c-p a)∧
    ((p10 A c a∧p10 A c b)∨
     (p10 A a c∧p10 A b c)))∧
  (a.val+1<b.val→
   ∃! c,0<det2 (p a-p b) (p c-p b)∧
    p10 A a c∧p10 A c b):=by
 have as (x y:Fw n) (h:x.val+1=y.val):p10 A x y:=
  ⟨by omega,FI h⟩
 have pU (x y:Fw n) (hx:x.val=0) (hy:y.val+1=n):
   p10 A x y∨x=y:=by
  by_cases h:x<y
  ·exact FI ⟨h,FE (FI ⟨hx,FI hy⟩)⟩
  ·exact FE (HI (by omega))
 have aA (a b c d:Fw n) (ft:a<c) (fE:c<b) (mf:b<d):
   p10 A a b ->¬p10 A c d:=
  p65 A ft fE mf
 have cC (x y:Fw n):=@p105 n A o ho fO x y;constructor
 ·intro ei
  have vp (x y:Fw n) (hx:x.val=0) (hy:y.val+1=n):
    p10 A x y:=by
   rcases pU x y hx hy with h | h
   ·exact h
   ·have ek:=E8 I4 h
    have j0:=al.1;have:=b.isLt;omega
  refine (JE ?_).mp
   (p150 _ as vp aA cC al.1 al ei)
  intro c;rw [p32 p ao];constructor
  ·rintro (⟨h,be,bs⟩ | ⟨h,be,bs⟩)
   ·exact ⟨FE (FE ⟨h,al.1⟩),FI ⟨be,bs⟩⟩
   ·exact ⟨FI ⟨al.1,h⟩,FE ⟨be,bs⟩⟩
  ·rintro ⟨_,⟨be,bs⟩ | ⟨be,bs⟩⟩
   ·exact FI ⟨be.1,be,bs⟩
   ·exact FE ⟨bs.1,be,bs⟩
 ·intro gT
  refine (JE ?_).mp
   (p149 _ as aA cC al gT)
  intro c;rw [p32 p ao];constructor
  ·rintro ⟨ft,fE,be,bs⟩
   exact ⟨FE (FI ⟨ft,fE⟩),be,bs⟩
  ·rintro ⟨_,be,bs⟩
   exact ⟨be.1,bs.1,be,bs⟩
private lemma p116 {n:Y} (p:Fw n ->E 2)
  (ao:∀ a b c:Fw n,a<b ->b<c→
   0<det2 (p b-p a) (p c-p a))
  (k a b c:Fw n) (al:a<b) (cj:b<c):
  0<det2 (p (b+k)-p (a+k)) (p (c+k)-p (a+k)):=by
 rw [p32 p ao];have ha:=a.isLt;have hb:=b.isLt;have hc:=c.isLt;have hk:=k.isLt;simp only [Fw.lt_def,Fw.val_add_eq_ite]
 split_ifs<;>omega
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p83 {D:Type*} [E6 D]
  (α:E7 D) (f7:∀ d,α (α d)=d) (dQ:∀ d,α d≠d):
  FJ D=2*Mb α:=by
 classical
 let Q:=Ff (p13 α);let:E6 Q:=FO Q;let q:D ->Q:=Gg _;have hq (d:D):q (α d)=q d:=
  (F7 ((p7 α d (α d)).2 ⟨1,by simp⟩)).symm
 have ej (d:D) (n:Y):(α^n) d=d∨(α^n) d=α d:=by
  induction n with
  | zero=>exact FI (by simp)
  | succ n ih=>
   rw [Gv,E9];rcases ih with h | h
   ·exact FE (E8 α h)
   ·exact FI ((E8 α h).trans (f7 d))
 have fK (x:Q):FJ {d:D//q d=x}=2:=by
  obtain ⟨d,rfl⟩:=Hc x;change FJ {e:D//q e=q d}=2;let a:{e:D//q e=q d}:=⟨d,rfl⟩;let b:{e:D//q e=q d}:=⟨α d,hq d⟩;have al:a≠b:=fun h=>dQ d (E8 Fc h).symm
  let f:Bool ->{e:D//q e=q d}:=fun t=>if t then b else a
  have hf:Go f:=by
   constructor
   ·intro i j h
    cases i<;>cases j<;>simp_all [f]
   ·intro e
    have he:α.SameCycle d e.1:=GD e.2.symm;obtain ⟨n,hn⟩:=(p7 α d e.1).mp he;rcases ej d n with h | h
    ·exact ⟨false,EW (h.symm.trans hn)⟩
    ·exact ⟨true,EW (h.symm.trans hn)⟩
  simpa using (JB (Gh f hf)).symm
 have aS:=Iu q (fun _=>(1:Y))
 simpa [fK,Mb,FK,Hs] using aS.symm
private lemma p198 {D V:Type*}
  [E6 D] [Gq D] [E6 V] [Gq V]
  (ae:D ->V×V) (a8:Fe ae)
  (α σ:E7 D) (bm:∀ d,ae (α d)=(ae d).swap)
  (fN:∀ d,(ae d).1≠(ae d).2)
  (cz:∀ d e,σ.SameCycle d e↔(ae d).1=(ae e).1)
  (gN:2*Md α σ+Mb α≤
   Mb σ+Mb (σ*α))
  (S:M D) (hS:S.Nonempty) (cI:∀ d∈S,α d∈S)
  (co:∀ d:S,∃ e:S,d≠e∧(ae d.1).1=(ae e.1).1)
  (am:D ->Bool) (fi:∀ d,am (α d)=am d):
  let gu:=Mf σ S
  ∃ v:{v:V//∃ d:S,(ae d.1).1=v},
   (∑d:{d:S//(ae d.1).1=v.1},p6 gu (am∘Fc) d.1)<4:=by
 classical
 dsimp only;let lP:=Mf α S;let gu:=Mf σ S;let τ:=gu*lP;let V':={v:V//∃ d:S,(ae d.1).1=v};let F':=Ff (p13 τ);let:E6 F':=FO F';let d2:S ->V':=fun d=>⟨(ae d.1).1,d,rfl⟩
 let face:S ->F':=Gg _;have f2 (d:D):α (α d)=d:=a8 (by rw [bm,bm];rfl)
 have dQ (d:D):α d≠d:=fun h=>
  fN d (E8 J6 (h ▸ bm d))
 have fe (d:D):¬σ.SameCycle d (α d):=by
  intro h;have ht:=(cz _ _).mp h;rw [bm] at ht;exact fN d ht
 have qe (d:S):(lP d).1=α d.1:=by
  simpa using p8 α S d 1 (by omega)
   (by simpa using cI d.1 d.2) (fun j h1 h2=>by omega)
 have yb (d:S):ae (lP d).1=(ae d.1).swap:=by rw [qe,bm]
 have jf (d e:S):gu.SameCycle d e↔(ae d.1).1=(ae e.1).1:=
  (p44 σ S d e).trans (cz _ _)
 have px (d:S):(ae (gu d).1).1=(ae d.1).1:=
  (jf d (gu d)).mp ((p7 gu _ _).2 ⟨1,by simp⟩) |>.symm
 have rT (d:S):gu d≠d:=by
  intro hfix;obtain ⟨e,hde,he⟩:=co d;obtain ⟨n,hn⟩:=(p7 gu d e).mp ((jf d e).2 he);have ej (k:Y):(gu^k) d=d:=by
   induction k with
   | zero=>simp
   | succ k ih=>rw [Gv,E9,ih,hfix]
  exact hde ((ej n).symm.trans hn)
 have eo (d:S):face (τ d)=face d:=
  (F7 ((p7 τ d (τ d)).2 ⟨1,by simp⟩)).symm
 have fj (f:F'):3<=FJ {d:S//face d=f}:=by
  obtain ⟨d,rfl⟩:=Hc f;exact p148 (ae∘Fc) (a8.comp Subtype.val_injective)
   lP gu yb px (fun e=>fN e.1) rT face eo (face d) d rfl
 have hV:Mb gu=FJ V':=by
  let q:Ff (p13 gu) ->V':=
   Jl d2 (fun d e h=>EW ((jf d e).mp h))
  have hq:Go q:=by
   constructor
   ·intro x y
    obtain ⟨d,rfl⟩:=Hc x;obtain ⟨e,rfl⟩:=Hc y;intro h;exact F7 ((jf d e).2 (E8 Fc h))
   ·rintro ⟨v,d,rfl⟩
    exact ⟨Gg _ d,rfl⟩
  rw [Mb,GM (Gh q hq),FK]
 have hF:Mb τ=FJ F':=FK;have hD:=p83 lP (fun d=>EW (by rw [qe,qe,f2]))
  (fun d h=>dQ d.1 ((qe d).symm.trans (E8 Fc h)))
 have hC:0< Md lP gu:=by
  obtain ⟨d,hd⟩:=hS;let:Ih (Ff (p11 lP gu)):=⟨Gg _ ⟨d,hd⟩⟩;exact Nat.card_pos
 have bX:=euler_combinatorial_map_subgraph α σ f2 dQ fe gN S cI;change 2*Md lP gu+Mb lP≤
  Mb gu+Mb τ at bX
 rw [hV,hF] at bX;obtain ⟨v,hv⟩:=p110 lP gu (am∘Fc)
  (fun d=>by change am (lP d).1=am d.1;rw [qe,fi])
  d2 face eo fj (by omega)
 let e:{d:S//(ae d.1).1=v.1}≃{d:S//d2 d=v}:=
  Equiv.subtypeEquivProp (funext fun d=>propext
   ⟨fun h=>EW (show (d2 d).1=v.1 from h),
    fun h=>E8 Fc h⟩)
 have aS:
   (∑d:{d:S//(ae d.1).1=v.1},p6 gu (am∘Fc) d.1)=
    ∑d:{d:S//d2 d=v},p6 gu (am∘Fc) d.1:=
  KE e _ _ (fun _=>rfl)
 exact ⟨v,aS.symm ▸ hv⟩
private lemma p197 {D V:Type*}
  [E6 D] [Gq D] [E6 V] [Gq V]
  (ae:D ->V×V) (a8:Fe ae)
  (α σ:E7 D) (bm:∀ d,ae (α d)=(ae d).swap)
  (fN:∀ d,(ae d).1≠(ae d).2)
  (cz:∀ d e,σ.SameCycle d e↔(ae d).1=(ae e).1)
  (gN:2*Md α σ+Mb α≤
   Mb σ+Mb (σ*α))
  (S:M D) (hS:S.Nonempty) (cI:∀ d∈S,α d∈S)
  (co:∀ d:S,∃ e:S,d≠e∧(ae d.1).1=(ae e.1).1)
  (am:D ->Bool) (fi:∀ d,am (α d)=am d)
  (n:V ->Y) (p:∀ v,Fw (n v) ->O×O) (w:∀ v,Fw (n v) ->O)
  (na:∀ v:{v:V//∃ d:S,(ae d.1).1=v},
   ∃ (ah:Fw (n v.1)≃{d:S//(ae d.1).1=v.1})
    (kF:E7 (Fw (n v.1))),
    0<n v.1∧
    (∀ i,(ah (kF i)).1=Mf σ S (ah i).1)∧
    (∀ i,(kF i).val=(i.val+1)%n v.1)∧
    (∀ i,am (ah i).1.1=decide (0<w v.1 i))∧
    (∀ i,w v.1 i≠0)∧
    (∀ i j k,i<j ->j<k ->0<=p16 (p v.1 i) (p v.1 j) (p v.1 k))∧
    (∑i,w v.1 i)=0∧
    (∑i,w v.1 i*(p v.1 i).1)=0∧
    (∑i,w v.1 i*(p v.1 i).2)=0):
  ∃ (v:{v:V//∃ d:S,(ae d.1).1=v})
   (a b:Fw (n v.1)),a<b∧∀ i,p16 (p v.1 a) (p v.1 b) (p v.1 i)=0:=by
 obtain ⟨v,hv⟩:=p198 ae a8 α σ bm fN cz gN
  S hS cI co am fi
 obtain ⟨ah,kF,hn,hrot,bH,hw,ar,bP,bl,hx,hy⟩:=na v;have aS:(∑i,p6 kF (fun j=>decide (0<w v.1 j)) i)=
   ∑d:{d:S//(ae d.1).1=v.1},
    p6 (Mf σ S) (am∘Fc) d.1:=by
  apply KE ah;intro i;simp only [p6,Ko,←hrot,hw]
 change (∑d:{d:S//(ae d.1).1=v.1},
  p6 (Mf σ S) (am∘Fc) d.1)<4 at hv
 rw [←aS] at hv;obtain ⟨a,b,al,cL⟩:=p194
  kF bH ⟨0,hn⟩ rfl (p v.1) (w v.1) ar bP bl hx hy hv
 exact ⟨v,a,b,al,cL⟩
private lemma p115 {I F E:Type*}
  [E6 I] [JD E] [K3 O E]
  (aX:3<=FJ I) (C:R E) (B:F ->R E)
  (hB:∀ f,E5 O C (B f))
  (z:I ->E) (hz:∀ i,z i∈C) (aV:∀ i,∃ f,z i∈B f)
  (hY:Fe z) (a u:E) (t:I ->O)
  (cL:∀ i,z i=a+t i•u):
  ∃ f,∀ i,z i∈B f:=by
 classical
 have ht:Fe t:=by
  intro i j a2;apply hY;rw [cL,cL,a2]
 let T:=E4.image t;have hT:T.card=FJ I:=by simp [T,Je _ ht]
 have ar:T.Nonempty:=M.card_pos.mp (by omega)
 let lo:=T.min' ar;let hi:=T.max' ar;obtain ⟨y,hy,nC⟩:∃ y∈T,y∉({lo,hi}:M O):=by
  by_contra! h;have b4:=Kk (show T⊆{lo,hi} from h);have yp:({lo,hi}:M O).card<=2:=by
   simpa using M.card_insert_le lo ({hi}:M O)
  omega
 have B9:lo<y:=
  FH (M.min'_le T y hy) (fun h=>nC (by simp [h]))
 have B8:y<hi:=
  FH (M.le_max' T y hy) (fun h=>nC (by simp [h]))
 obtain ⟨i,_,nc⟩:=Gi.mp (M.min'_mem T ar);obtain ⟨j,_,xm⟩:=Gi.mp hy;obtain ⟨k,_,ro⟩:=Gi.mp (M.max'_mem T ar);obtain ⟨f,hf⟩:=aV j;exact ⟨f,p113 (hB f) z hz a u t cL
  (i:=i) (j:=j) (k:=k)
  (by simpa only [nc,xm] using B9) (by simpa only [xm,ro] using B8) hf⟩
private lemma p179 {V E:Type*} [E6 V] [Gq V]
  [Io E] [Gb O E] {m:Y} (A:M V) (cyc:Fw m≃A)
  (p:V ->E) (q:Fw m ->E3 O (Fw 2))
  (L:E3 O (Fw 2)→ₗ[O] E)
  (hL:∀ i j,L (q j-q i)=p (cyc j)-p (cyc i))
  (o:Fw m) (ho:o.val=0) (hq:Fe q)
  (ao:∀ a b c:Fw m,a<b ->b<c→
   0<det2 (q b-q a) (q c-q a))
  (ρ:V ->V ->O) (v8:∀ i j,ρ i j=ρ j i)
  (a1:∀ i j,ρ i j≠0 ->i∈A∧j∈A):
  ∃ η:V ->V ->O,(∀ i j,η i j=η j i)∧
   (∀ i j,η i j≠0 ->∃ a b:Fw m,(cyc a).val=i∧(cyc b).val=j∧
    a≠b∧(a=o∨b=o∨a.val+1=b.val∨b.val+1=a.val))∧
   ∀ i,(∑j,η i j•(p j-p i))=∑j,ρ i j•(p j-p i):=by
 classical
 obtain ⟨τ,hτsym,hτsupp,pd⟩:=
  p180 o ho q hq ao (fun i j=>ρ (cyc i) (cyc j))
   (fun i j=>v8 _ _)
 let η (i j:V):O:=
  if hi:i∈A then if hj:j∈A then τ (cyc.symm ⟨i,hi⟩) (cyc.symm ⟨j,hj⟩)
  else 0 else 0
 have eh (i j:Fw m):η (cyc i) (cyc j)=τ i j:=by
  simp [η,(cyc i).property,(cyc j).property]
 have fQ (i j:V) (h:¬(i∈A∧j∈A)):η i j=0:=by
  by_cases hi:i∈A<;>by_cases hj:j∈A<;>simp_all [η]
 refine ⟨η, ?_, ?_, ?_⟩
 ·intro i j
  by_cases hi:i∈A<;>by_cases hj:j∈A<;>simp [η,hi,hj,hτsym]
 ·intro i j a2
  have aj:i∈A∧j∈A:=by_contra fun h=>a2 (fQ i j h)
  refine ⟨cyc.symm ⟨i,aj.1⟩,cyc.symm ⟨j,aj.2⟩,by simp,by simp, ?_⟩
  exact hτsupp _ _ (by simpa [η,aj.1,aj.2] using a2)
 ·intro i
  by_cases hi:i∈A
  ·let a:=cyc.symm ⟨i,hi⟩
   have ha:(cyc a).val=i:=E8 Fc (cyc.apply_symm_apply ⟨i,hi⟩);have aS (σ:V ->V ->O) (ei:∀ j∉A,σ i j=0):
     (∑j:Fw m,σ i (cyc j)•(p (cyc j)-p i))=
      ∑j:V,σ i j•(p j-p i):=by
    calc
     _=∑j∈A,σ i j•(p j-p i):=by
      refine J1 (fun j _=>(cyc j).val) (fun j _=>(cyc j).property)
       (fun j _ k _ h=>cyc.injective (EW h)) ?_ (fun j _=>rfl)
      intro j hj;exact ⟨cyc.symm ⟨j,hj⟩,EY _,by simp⟩
     _=_:=HA (HH A) fun j _ hj=>by
      rw [ei j hj,IS]
   rw [←aS η (fun j hj=>fQ i j fun h=>hj h.2),
    ←aS ρ (fun j hj=>by_contra fun h=>hj (a1 i j h).2)]
   have h:=E8 L (pd a);simp only [HJ,FC,hL,ha,←eh a] at h;exact h
  ·simp [fQ,hi,show ∀ j,ρ i j=0 from fun j=>
    by_contra fun h=>hi (a1 i j h).1,η]
open scoped Classical in
private lemma p125 {V E:Type*} [E6 V] [Gq V]
  [Io E] [Gb O E] (p:V ->E) (aw:M V)
  (ω:V ->V ->O) (v:V) (aW:∀ i j,ω i j=ω j i)
  (aq:∀ i,∑j,ω i j•(p j-p i)=0) (j4:ω v v=0)
  (hv:∀ j,ω v j≠0 ->v∈aw∧j∈aw)
  (co:3<=((E4:M V).filter fun j=>ω v j≠0).card):
  let A:=(aw∩p14 ω).erase v
  3<=A.card∧A⊆aw∧v∉A∧
   (∀ i∈A,∃ j,ω i j≠0)∧
   (∀ i∉A,∑j,(if i∈aw∧j∈aw then ω i j else 0)•(p j-p i)=0):=by
 classical
 simp only;have aj (i:V):i∈p14 ω↔∃ j,ω i j≠0:=by
  simp [p14]
 have aX:((E4:M V).filter fun j=>ω v j≠0).card≤
   ((aw∩p14 ω).erase v).card:=by
  apply Kk;intro j hj;have hn:=(ES.mp hj).2;exact EX.mpr ⟨fun e=>hn (by simpa [e] using j4),
   M.mem_inter.mpr ⟨(hv j hn).2,(aj j).mpr ⟨v,by rwa [aW j v]⟩⟩⟩
 refine ⟨co.trans aX,fun i hi=>(M.mem_inter.mp (G1 hi)).1,
  M.notMem_erase _ _,fun i hi=>(aj i).mp
   (M.mem_inter.mp (G1 hi)).2, ?_⟩
 intro i hi;by_cases A7:i∈aw
 ·by_cases xl:i=v
  ·subst i
   rw [←aq v];apply E0 rfl;intro j _;by_cases hj:ω v j=0
   ·simp [hj]
   ·simp [A7,(hv j hj).2]
  ·have nd:i∉p14 ω:=
    fun ha=>hi (EX.mpr ⟨xl,M.mem_inter.mpr ⟨A7,ha⟩⟩)
   have hz (j:V):ω i j=0:=by_contra fun h=>nd ((aj i).mpr ⟨j,h⟩)
   simp [hz]
 ·simp [A7]
private lemma p178 {V E:Type*} [E6 V] [Gq V]
  [Io E] [Gb O E] {m:Y} (A aw:M V) (vM:A⊆aw)
  (cyc:Fw m≃A) (p:V ->E) (q:Fw m ->E3 O (Fw 2))
  (L:E3 O (Fw 2)→ₗ[O] E)
  (hL:∀ i j,L (q j-q i)=p (cyc j)-p (cyc i))
  (o:Fw m) (ho:o.val=0) (hq:Fe q)
  (ao:∀ a b c:Fw m,a<b ->b<c→
   0<det2 (q b-q a) (q c-q a))
  (G G':Gl V)
  (fc:∀ i j,¬(i∈aw∧j∈aw) ->G.Adj i j ->G'.Adj i j)
  (ud:∀ a b:Fw m,a≠b→
   (a=o∨b=o∨a.val+1=b.val∨b.val+1=a.val)→
   G'.Adj (cyc a) (cyc b))
  (ω:V ->V ->O) (v x y:V) (aW:∀ i j,ω i j=ω j i)
  (aq:∀ i,∑j,ω i j•(p j-p i)=0)
  (a1:∀ i j,ω i j≠0 ->G.Adj i j)
  (hv:∀ j,ω v j≠0 ->v∈aw∧j∈aw)
  (pS:∃ j,ω v j≠0) (yr:v∉A)
  (nZ:∀ i∈A,∃ j,ω i j≠0)
  (aY:∀ i∉A,
   ∑j,(if i∈aw∧j∈aw then ω i j else 0)•(p j-p i)=0)
  (dD:∀ i∈aw,i∉A ->p i∈H2 O (p '' (A:R V)))
  (ek:ω x y≠0) (bh:¬(x∈aw∧y∈aw)):
  ∃ ct:V ->V ->O,(∀ i j,ct i j=ct j i)∧
   (∀ i,∑j,ct i j•(p j-p i)=0)∧ct x y≠0∧
   (p14 ct).card<(p14 ω).card∧
   (∀ i j,¬(i∈aw∧j∈aw) ->ct i j=ω i j)∧
   (∀ i j,ct i j≠0 ->G'.Adj i j):=by
 let b1 (i j:V):=if i∈aw∧j∈aw then ω i j else 0
 have hs (i j:V) (h:b1 i j≠0):i∈aw∧j∈aw:=
  by_contra fun hn=>h (Gz hn)
 have lB (i j:V):b1 i j=b1 j i:=by
  simp only [b1,aW i j,Kb]
 obtain ⟨ρ,hρsym,hρsupp,hρload⟩:=
  p181 p A aw vM b1 lB hs aY dD
 obtain ⟨η,hηsym,hηedges,hηload⟩:=
  p179 A cyc p q L hL o ho hq ao ρ hρsym hρsupp
 have gs (i j:V) (h:η i j≠0):i∈A∧j∈A:=by
  obtain ⟨a,b,rfl,rfl,_,_⟩:=hηedges i j h;exact ⟨(cyc a).property,(cyc b).property⟩
 have fQ (i j:V) (ei:¬(i∈aw∧j∈aw)):η i j=0:=
  by_contra fun h=>ei ⟨vM (gs i j h).1,vM (gs i j h).2⟩
 obtain ⟨ct,hωsym,hωeq,hωxy,hωv,hωactive,hωform⟩:=
  p177 p aw ω η v x y aW hηsym aq hv
   (fun j=>by_contra fun h=>yr (gs v j h).1)
   (fun i j h=>nZ i (gs i j h).1)
   (fun i=>(hηload i).trans (hρload i)) ek bh (fQ x y bh)
 have g9 (i j:V) (ei:¬(i∈aw∧j∈aw)):ct i j=ω i j:=by
  simp [hωform i j,ei,fQ i j ei]
 refine ⟨ct,hωsym,hωeq,hωxy,p102 pS hωv hωactive,
  g9, ?_⟩
 intro i j a2;by_cases A8:i∈aw∧j∈aw
 ·have Ez:η i j≠0:=by simpa only [hωform i j,Hr A8,G5,Hx] using a2
  obtain ⟨a,b,rfl,rfl,al,hfanEdge⟩:=hηedges i j Ez;exact ud a b al hfanEdge
 ·exact fc i j A8 (a1 i j (by rwa [g9 i j A8] at a2))
private lemma p195 {V E:Type*} [E6 V]
  [Io E] [Gb O E] (p:V ->E) (de:Gl V ->Prop)
  (qE:∀ (G:Gl V) (ω:V ->V ->O),de G→
   (∀ i j,ω i j=ω j i)→
   (∀ i,∑j,ω i j•(p j-p i)=0)→
   (∀ i j,ω i j≠0 ->G.Adj i j)→
   (∃ i j,ω i j≠0)→
   ∃ (G':Gl V) (ct:V ->V ->O),de G'∧
    (∀ i j,ct i j=ct j i)∧(∀ i,∑j,ct i j•(p j-p i)=0)∧
    (∀ i j,ct i j≠0 ->G'.Adj i j)∧(∃ i j,ct i j≠0)∧
    (p14 ct).card<(p14 ω).card):
  ∀ (G:Gl V) (ω:V ->V ->O),de G→
   (∀ i j,ω i j=ω j i)→
   (∀ i,∑j,ω i j•(p j-p i)=0)→
   (∀ i j,ω i j≠0 ->G.Adj i j)→
   ∀ i j,ω i j=0:=by
 suffices h:∀ n (G:Gl V) (ω:V ->V ->O),
   (p14 ω).card=n ->de G→
   (∀ i j,ω i j=ω j i)→
   (∀ i,∑j,ω i j•(p j-p i)=0)→
   (∀ i j,ω i j≠0 ->G.Adj i j)→
   ∀ i j,ω i j=0 from fun G ω=>h _ G ω rfl
 intro n
 induction n using JJ with
 | h n ih=>
  intro G ω hn hG aW aq a1 i j;by_contra a2;obtain ⟨G',ct,Ac,hsym',j7,hsupp',⟨i',j',uo⟩,a3⟩:=
   qE G ω hG aW aq a1 ⟨i,j,a2⟩
  exact uo (ih _ (hn ▸ a3) G' ct rfl Ac hsym' j7 hsupp' i' j')
private lemma p139 {D:Type*} [E6 D]
  {n:Y} (σ:E7 D) (ah:Fw n ->D)
  (aR:∀ i j,j.val=(i.val+1)%n ->σ (ah i)=ah j)
  (S:M D) (A:M (Fw n)) (hA:∀ i,i∈A↔ah i∈S)
  (i j:Fw A.card) (hj:j.val=(i.val+1)%A.card):
  let e:=A.orderIsoOfFin rfl
  (Mf σ S ⟨ah (e i).1,(hA _).mp (e i).2⟩).1=ah (e j).1:=by
 classical
 let e:=A.orderIsoOfFin rfl;let a:=(e i).1;let b:=(e j).1;let d:=if i.val+1<A.card then b.val-a.val else n-a.val+b.val
 have hn:0<n:=JH a.isLt;have hd:0<d:=by
  dsimp only [d]
  split_ifs with hi
  ·have a2:i<j:=by rw [GA hi] at hj;omega
   have al:a<b:=e.strictMono a2;omega
  ·have:=a.isLt
   omega
 have ej (k:Y) (l:Fw n) (hl:l.val=(a.val+k)%n):
   (σ^k) (ah a)=ah l:=by
  induction k generalizing l with
  | zero=>
   have he:l=a:=HI (by simpa [GA a.isLt] using hl)
   simp [he]
  | succ k ih=>
   let t:Fw n:=⟨(a.val+k)%n,JC _ hn⟩;rw [Gv,E9,ih t rfl];apply aR t l;dsimp only [t];rw [JT,hl,Nat.add_assoc]
 have sc:b.val=(a.val+d)%n:=by
  dsimp only [d]
  split_ifs with hi
  ·have a2:i<j:=by rw [GA hi] at hj;omega
   have al:a<b:=e.strictMono a2;rw [show a.val+(b.val-a.val)=b.val by omega,GA b.isLt]
  ·rw [show a.val+(n-a.val+b.val)=n+b.val by have:=a.isLt;omega,
    KW,GA b.isLt]
 change (Mf σ S ⟨ah a,(hA _).mp (e i).2⟩).1=ah b;rw [p8 σ S _ d hd (by rw [ej d b sc];exact (hA _).mp (e j).2)]
 ·exact ej d b sc
 ·intro k hk hkd hm
  let t:Fw n:=⟨(a.val+k)%n,JC _ hn⟩;change (σ^k) (ah a)∈S at hm;rw [ej k t rfl] at hm;let u:=e.symm ⟨t,(hA t).mpr hm⟩;have hu:(e u).1=t:=E8 Fc (e.apply_symm_apply _);by_cases hi:i.val+1<A.card
  ·rw [GA hi] at hj
   have a2:i<j:=by omega
   have al:a<b:=e.strictMono a2;have Bc:k<b.val-a.val:=by simpa [d,hi] using hkd
   have ht:t.val=a.val+k:=GA (by have:=b.isLt;omega)
   have Dq:a<t:=by omega
   have sF:t<b:=by omega
   have be:i<u:=e.lt_iff_lt.mp (by change a<(e u).1;rwa [hu])
   have bs:u<j:=e.lt_iff_lt.mp (by change (e u).1<b;rwa [hu])
   omega
  ·have nc:i.val+1=A.card:=by have:=i.isLt;omega
   have xm:j.val=0:=by rw [hj,nc,KF]
   have Bc:k<n-a.val+b.val:=by simpa [d,hi] using hkd
   by_cases ht:a.val+k<n
   ·have vY:t.val=a.val+k:=GA ht
    have Dq:a<t:=by omega
    have be:i<u:=e.lt_iff_lt.mp (by change a<(e u).1;rwa [hu])
    have:=u.isLt;omega
   ·have vY:t.val=a.val+k-n:=by
     have a3:a.val+k-n<n:=by have:=b.isLt;have:=a.isLt;omega
     calc
      t.val=(n+(a.val+k-n))%n:=by
       change (a.val+k)%n=_;exact E8 (·%n) (by omega)
      _=a.val+k-n:=by rw [KW,GA a3]
    have sF:t<b:=by have:=a.isLt;omega
    have bs:u<j:=e.lt_iff_lt.mp (by change (e u).1<b;rwa [hu])
    omega
open OMA.S_opg_cube_simplex_conjecture in
private lemma p134 (V:M (E 3))
  (h0:(0:E 3)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (az:{F:R (E 3)//F.Nonempty∧E5 O (U O (W V)) F∧
   X F=2} ->V)
  (bx:∀ F,(az F).1∈F.1)
  (aY:∀ ω:V ->V ->O,(∀ i j,ω i j=ω j i)→
   (∀ i,∑j,ω i j•(j.1-i.1)=0)→
   (∀ i j,ω i j≠0 ->(L8 V az).Adj i j)→
   ∀ i j,ω i j=0):
  ∀ u:V ->E 3,IsFlex Fc (L8 V az) u ->IsRigidMotion Fc u:=by
 classical
 apply p136 V h0 af az bx;intro ω zM;let G:=L8 V az;let ρ (i j:V):=ω s(i,j);have a1 (i j:V) (h:ρ i j≠0):G.Adj i j:=by
  by_contra hn;exact h (zM.1 _ (fun hm=>hn (Gl.mem_edgeFinset.mp hm)))
 have aq (i:V):∑j,ρ i j•(j.1-i.1)=0:=by
  rw [←zM.2 i];symm;apply HA (HH _);intro j _ hj;have hz:ρ i j=0:=by
   by_contra hn;exact hj (ES.mpr ⟨EY _,a1 i j hn⟩)
  change ρ i j•(j.1-i.1)=0;rw [hz,IS]
 have v8:∀ i j,ρ i j=0:=
  aY ρ (fun i j=>E8 ω Sym2.eq_swap) aq a1
 intro e;exact HX e v8
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p155 {D B:Type*} [J0 D] [J0 B]
  (kF:E7 D) (mO:D ->B) (f1:Ie mO)
  (fK:∀ d e,kF.SameCycle d e↔mO d=mO e):
  Mb kF=GR B:=by
 let f:Ff (p13 kF) ->B:=
  Jl mO (fun d e h=>(fK d e).mp h)
 have hf:Go f:=by
  constructor
  ·intro x y
   obtain ⟨d,rfl⟩:=Hc x;obtain ⟨e,rfl⟩:=Hc y;exact fun h=>F7 ((fK d e).mpr h)
  ·intro b
   obtain ⟨d,rfl⟩:=f1 b;exact ⟨Gg _ d,rfl⟩
 exact GM (Gh f hf)
private lemma p100 {D:Type*} [E6 D]
  (τ:E7 D) (mg:∀ d,(τ^3) d=d) (dQ:∀ d,τ d≠d):
  FJ D=3*Mb τ:=by
 classical
 let Q:=Ff (p13 τ);letI:E6 Q:=FO Q;let q:D ->Q:=Gg _;have vJ:τ^3=1:=by ext d;exact mg d
 have hp (d:D) (k:Y):(τ^k) d=(τ^(k%3)) d:=by
  conv_lhs=>rw [←K8 k 3,IQ,pow_mul,vJ,one_pow,HQ]
 have fK (x:Q):FJ {d:D//q d=x}=3:=by
  obtain ⟨d,rfl⟩:=Hc x;let f (i:Fw 3):{e:D//q e=q d}:=
   ⟨(τ^i.val) d,F7 ((p7 τ _ _).2 ⟨i.val,rfl⟩).symm⟩
  have zU:τ (τ d)≠d:=by
   intro h;apply dQ d;have he:=mg d;simpa [Gv,E9,h] using he
  have yQ:τ (τ d)≠τ d:=fun h=>dQ d (τ.injective h)
  have hf:Go f:=by
   constructor
   ·intro i j h
    have he:=E8 Fc h
    fin_cases i<;>fin_cases j<;>try rfl
    all_goals
     false_or_by_contra
     simp [f,pow_succ,E9] at he
     first | exact dQ d he | exact dQ d he.symm |
      exact zU he | exact zU he.symm | exact yQ he | exact yQ he.symm
   ·intro e
    obtain ⟨k,hk⟩:=(p7 τ d e.val).mp (GD e.property.symm);exact ⟨⟨k%3,JC _ (by decide)⟩,EW ((hp d k).symm.trans hk)⟩
  simpa using (JB (Gh f hf)).symm
 have aS:=Iu q (fun _=>(1:Y))
 simpa [fK,Mb,FK,Hs] using aS.symm
private lemma p210 {D V:Type*}
  [E6 D] [E6 V]
  (G:Gl V) (hG:G.Preconnected) (hv:2<=FJ V)
  (ae:D ->V×V) (a8:Fe ae)
  (aQ:∀ d,G.Adj (ae d).1 (ae d).2)
  (aV:∀ u v,G.Adj u v ->∃ d,ae d=(u,v))
  (τ:E7 D) (Cj:∀ d,(ae (τ d)).1=(ae d).2)
  (mg:∀ d,(τ^3) d=d) (dQ:∀ d,τ d≠d)
  (fj:FJ D+12=6*FJ V)
  (n:V ->Y) (ah:∀ v,Fw (n v)≃{d:D//(ae d).1=v})
  (C:V ->R (E 2)) (bP:∀ v,IA O (C v))
  (h0:∀ v,(0:E 2)∈Fq (C v))
  (z:∀ v,Fw (n v) ->E 2) (hz:∀ v i,z v i∈C v)
  (as:∀ v i,z v i∉Fq (C v))
  (et:∀ v,Fw (n v) ->O) (fL:∀ v,StrictMono (et v))
  (e5:∀ (v:V) (i j:Fw (n v)) (d:D),
   ae d=(ae (ah v i).val).swap ->τ d=(ah v j).val→
   i≠j∧∃ aB:E 2→ₗ[O] O,
    (∀ x∈C v,aB x<=1)∧aB (z v i)=1∧aB (z v j)=1∧
    (∀ k,z v k∉GW O (z v i) (z v j))∧
    (∀ k,(if et v i<et v j then et v i<et v k∧et v k<et v j
     else et v i<et v k∨et v k<et v j)→
     ∃ s t:O,0<s∧0<t∧z v k=s•z v i+t•z v j)):
  ∃ α σ:E7 D,
   (∀ d,ae (α d)=(ae d).swap)∧σ*α=τ∧
   (∀ d e,σ.SameCycle d e↔(ae d).1=(ae e).1)∧
   2*Md α σ+Mb α=
    Mb σ+Mb (σ*α)∧
   ∀ (v:V) (i:Fw (n v)),∃ j:Fw (n v),
    (ah v j).val=σ (ah v i).val∧j.val=(i.val+1)%n v:=by
 classical
 have bm (d:D):∃ e,ae e=(ae d).swap:=
  aV (ae d).2 (ae d).1 (aQ d).symm
 let α:=p90 ae a8 bm;let σ:=τ*α;have f2 (d:D):ae (α d)=(ae d).swap:=p182 ae a8 bm d;have qf (d:D):α (α d)=d:=by
  apply a8;rw [f2,f2];rfl
 have rQ (d:D):α d≠d:=fun h=>
  (aQ d).ne (E8 J6 (h ▸ f2 d))
 have qg:σ*α=τ:=by
  ext d;change τ (α (α d))=τ d;rw [qf]
 have mF (d:D):(ae (σ d)).1=(ae d).1:=
  p118 ae α τ f2 Cj d
 have aR (v:V) (i:Fw (n v)):∃ j:Fw (n v),
   (ah v j).val=σ (ah v i).val∧j.val=(i.val+1)%n v:=by
  let e:=(ah v i).val;let j:=(ah v).symm ⟨σ e,(mF e).trans (ah v i).property⟩;have hj:(ah v j).val=σ e:=E8 Fc ((ah v).apply_symm_apply _);have ht:τ (α e)=(ah v j).val:=by
   rw [←qg,E9,qf,hj]
  obtain ⟨ar,aB,bM,hi,xm,hnochord,e4⟩:=
   e5 v i j (α e) (f2 e) ht
  refine ⟨j,hj,p103 (et v) (fL v) i j ar (fun k hk=> ?_)⟩
  obtain ⟨s,t,hs,vY,pC⟩:=e4 k hk;exact hnochord k (p107
   (bP v) (h0 v) (hz v i) (hz v j) (hz v k) (as v k)
   aB bM hi xm hs vY pC)
 have cz (d e:D):σ.SameCycle d e↔(ae d).1=(ae e).1:=by
  constructor
  ·intro h
   obtain ⟨k,rfl⟩:=h.exists_nat_pow_eq;clear h;symm
   induction k with
   | zero=>simp
   | succ k ih=>rw [Gv,E9,mF,←ih]
  ·intro h
   exact p140 (fun d=>(ae d).1) σ (ae d).1
    (ah (ae d).1) (aR (ae d).1) d e rfl h.symm
 have f1:Ie (fun d:D=>(ae d).1):=by
  intro v;haveI:Nontrivial V:=E6.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w,hw⟩:=exists_ne v;obtain ⟨path⟩:=hG v w
  cases path with
  | nil=>exact (hw rfl).elim
  | cons h _=>
   obtain ⟨d,hd⟩:=aV _ _ h;exact ⟨d,E8 J6 hd⟩
 have bO:Md α σ=1:=by
  letI:Ih V:=E6.card_pos_iff.mp (by omega)
  letI:Ih (Ff (p11 α σ)):=
   ⟨Gg _ (f1 (JI (inferInstance:Ih V))).choose⟩
  letI:Subsingleton (Ff (p11 α σ)):=
   ⟨by
    intro x y;obtain ⟨d,rfl⟩:=Hc x;obtain ⟨e,rfl⟩:=Hc y;exact F7 (p117 G hG ae α σ f2 aV
     (fun d e=>(cz d e).mpr) d e)⟩
  exact Nat.card_unique
 have hV:=p155 σ (fun d=>(ae d).1) f1 cz
 have hF:=p100 τ mg dQ;have hD:=p83 α qf rQ;refine ⟨α,σ,f2,qg,cz, ?_,aR⟩;rw [qg,bO,hV,FK];omega
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private def p9 {n:Y} (A:M (Fw n)) (a b:Fw n):Prop:=
 p10 A a b∨p10 A b a
private def p25 {n:Y} (A:M (Fw n)) (a b c:Fw n):Prop:=
 ((a<b∧b<c)∨(b<c∧c<a)∨(c<a∧a<b))∧
  p9 A a b∧p9 A b c∧p9 A c a
private lemma p62 {n:Y} (A:M (Fw n)) (a b c:Fw n):
  p25 A a b c ->p25 A b c a:=by
 unfold p25;tauto
private lemma p21 {n:Y} (A:M (Fw n)) {a b:Fw n} (al:a<b):
  p9 A a b↔p10 A a b:=by
 exact or_iff_left (fun h=>(JQ al) h.1)
private lemma p53 {n:Y}
  (A:M (Fw n)) (o:Fw n) (ho:o.val=0) (fO:o∈A)
  (p:Fw n ->E 2)
  (ao:∀ a b c:Fw n,a<b ->b<c→
   0<det2 (p b-p a) (p c-p a))
  {a b:Fw n} (he:p9 A a b)
  (as:if a<b then 0<a.val∨b.val+1<n else b.val+1<a.val):
  ∃! c,p25 A a b c:=by
 have hs (x y:Fw n):p9 A x y↔p9 A y x:=or_comm;rcases he with al | gL
 ·have h:=(p73 A o ho fO p ao al).1
   (by simpa [Hr al.1] using as)
  refine (JE (fun c=> ?_)).mp h
  rw [p32 p ao];unfold p25;refine and_congr_right fun hcyc=> ?_
  rcases hcyc with ⟨_,cj⟩ | ⟨cj,eb⟩ | ⟨eb,_⟩
  ·have ft:=al.1.trans cj
   have hn:¬p10 A c a:=fun hp=>ft.not_gt hp.1
   simp [hn,al,p21 A al.1,p21 A cj,
    (hs c a).trans (p21 A ft),Kb]
  ·exact (lt_asymm (al.1.trans cj) eb).elim
  ·have fE:=eb.trans al.1
   have hn:¬p10 A a c:=fun hp=>eb.not_gt hp.1
   simp [hn,al,p21 A al.1,p21 A eb,
    (hs b c).trans (p21 A fE),Kb]
 ·have h:=(p73 A o ho fO p ao gL).2
   (by simpa [Gz gL.1.not_gt] using as)
  refine (JE (fun c=> ?_)).mp h
  rw [p32 p ao];unfold p25;by_cases hc:b<c∧c<a
  ·simp [hc.1,hc.2,gL.1.not_gt,p21,(hs a b).trans (p21 A gL.1),gL]
  ·simp [gL.1.not_gt,hc]
private def p4 {n:Y} (A:M (Fw n)):=
 {t:Fw n×Fw n×Fw n//p25 A t.1 t.2.1 t.2.2}
private def p61 {n:Y} (A:M (Fw n)):E7 (p4 A) where
 toFun d:=⟨(d.1.2.1,d.1.2.2,d.1.1),p62 A _ _ _ d.2⟩
 invFun d:=⟨(d.1.2.2,d.1.1,d.1.2.1),
  p62 A _ _ _ (p62 A _ _ _ d.2)⟩
 left_inv _:=rfl
 right_inv _:=rfl
private lemma p166 {n:Y} (A:M (Fw n)) (d:p4 A):
  (p61 A^3) d=d:=by
 rfl
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private def p18 {n:Y} (A:M (Fw n)) (a b:Fw n):Prop:=
 p9 A a b∧
  if a<b then 0<a.val∨b.val+1<n else b.val+1<a.val
private lemma p35 {n:Y} (A:M (Fw n)) {a b c:Fw n}
  (ht:p25 A a b c):p18 A a b:=by
 rcases ht with ⟨ho,he,_,_⟩
 refine ⟨he, ?_⟩;have EE:=c.isLt
 split<;>omega
private def p36 {F V:Type*} {m:F ->Y} (A:∀ f,M (Fw (m f)))
  (p:∀ f,Fw (m f) ->V) (d:Σ f,p4 (A f)):V×V:=
 (p d.1 d.2.val.1,p d.1 d.2.val.2.1)
private def p54 {F:Type*} {m:F ->Y}
  (A:∀ f,M (Fw (m f))):E7 (Σ f,p4 (A f)) where
 toFun d:=⟨d.1,p61 (A d.1) d.2⟩
 invFun d:=⟨d.1,(p61 (A d.1)).symm d.2⟩
 left_inv d:=by cases d;rfl
 right_inv d:=by cases d;rfl
private lemma p202 {F V:Type*} {m:F ->Y}
  (A:∀ f,M (Fw (m f))) (p:∀ f,Fw (m f) ->V)
  (d:Σ f,p4 (A f)):
  (p36 A p (p54 A d)).1=(p36 A p d).2:=
 rfl
private lemma p200 {F:Type*} {m:F ->Y}
  (A:∀ f,M (Fw (m f))) (d:Σ f,p4 (A f)):
  (p54 A^3) d=d:=by
 cases d
 rfl
private lemma p201 {F:Type*} {m:F ->Y}
  (A:∀ f,M (Fw (m f))) (d:Σ f,p4 (A f)):
  p54 A d≠d:=by
 rcases d with ⟨f,⟨⟨a,b,c⟩,ht⟩⟩
 intro aq;have al:b=a:=by
  have h:=(Sigma.mk.inj_iff.mp aq).2;exact E8 (fun d:p4 (A f)=>d.val.1) (eq_of_heq h)
 rcases ht with ⟨h,_,_,_⟩
 change (a<b∧b<c)∨(b<c∧c<a)∨(c<a∧a<b) at h;omega
private lemma p96 {F V:Type*} {m:F ->Y}
  (A:∀ f,M (Fw (m f))) (p:∀ f,Fw (m f) ->V)
  (hp:∀ f,Fe (p f)) (o:∀ f,Fw (m f))
  (ho:∀ f,(o f).val=0) (fO:∀ f,o f∈A f)
  (q:∀ f,Fw (m f) ->E 2)
  (ao:∀ f,∀ a b c:Fw (m f),a<b ->b<c→
   0<det2 (q f b-q f a) (q f c-q f a))
  (G:Gl V)
  (aQ:∀ f a b,p18 (A f) a b ->G.Adj (p f a) (p f b))
  (fJ:∀ f g a b c d,p18 (A f) a b ->p18 (A g) c d→
   p f a=p g c ->p f b=p g d ->f=g)
  (aV:∀ u v,G.Adj u v ->∃ f a b,
   p18 (A f) a b∧p f a=u∧p f b=v):
  Fe (p36 A p)∧
   (∀ d,G.Adj (p36 A p d).1 (p36 A p d).2)∧
   ∀ u v,G.Adj u v ->∃ d,p36 A p d=(u,v):=by
 refine ⟨?_, ?_, ?_⟩
 ·rintro ⟨f,⟨⟨a,b,c⟩,ht⟩⟩ ⟨g,⟨⟨a',b',c'⟩,vY⟩⟩ h
  have dP:=E8 J6 h;have mA:=E8 Prod.snd h;have hf:=fJ f g a b a' b' (p35 _ ht)
   (p35 _ vY) dP mA
  subst g;have ha:a=a':=hp f dP;have hb:b=b':=hp f mA;subst a';subst b';have ka:=p35 _ ht;obtain ⟨_,_,fk⟩:=
   p53 (A f) (o f) (ho f) (fO f) (q f) (ao f)
    ka.1 ka.2
  have hc:c=c':=(fk c ht).trans (fk c' vY).symm;subst c';rfl
 ·rintro ⟨f,⟨⟨a,b,c⟩,ht⟩⟩
  exact aQ f a b (p35 _ ht)
 ·intro u v dV
  obtain ⟨f,a,b,he,ha,hb⟩:=aV u v dV;obtain ⟨c,hc,_⟩:=
   p53 (A f) (o f) (ho f) (fO f) (q f) (ao f) he.1 he.2
  exact ⟨⟨f,⟨(a,b,c),hc⟩⟩,J5 ha hb⟩
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p165 {n:Y} (A:M (Fw n)):
  GR (p4 A)=
   3*GR {d:p4 A//d.val.2.1<d.val.1}:=by
 classical
 letI:E6 (p4 A):=by unfold p4;infer_instance
 let τ:=p61 A;have hc (d:p4 A):(τ^3) d=d:=p166 A d;have hf (d:p4 A):τ d≠d:=by
  intro h;have gL:=E8 (fun d:p4 A=>d.val.1) h
  change d.val.2.1=d.val.1 at gL;have ho:=d.property.1;omega
 have aX:=p100 τ hc hf;rw [←FK] at aX
 suffices hh:Mb τ=GR {d:p4 A//d.val.2.1<d.val.1} by
  rwa [hh] at aX
 have vJ:τ^3=1:=by ext d;exact hc d
 have hp (d:p4 A) (k:Y):(τ^k) d=(τ^(k%3)) d:=by
  conv_lhs=>rw [←K8 k 3,IQ,pow_mul,vJ,one_pow,HQ]
 let f:{d:p4 A//d.val.2.1<d.val.1} ->Ff (p13 τ):=
  fun d=>Gg _ d.val
 have a8:Fe f:=by
  intro x y h;obtain ⟨k,hk⟩:=(p7 τ x.val y.val).mp (GD h);rw [hp] at hk;rcases show k%3=0∨k%3=1∨k%3=2 by omega with h0 | h1 | h2
  ·apply EW
   simpa [h0] using hk
  ·have ek:τ x.val=y.val:=by simpa [h1] using hk
   have hx:=x.property;have hy:x.val.val.2.2<x.val.val.2.1:=by
    have hy:=y.property;rw [←ek] at hy;exact hy
   have ht:=x.val.property.1;omega
  ·have ek:τ (τ x.val)=y.val:=by simpa [h2,sq,E9] using hk
   have hx:=x.property;have hy:=y.property;rw [←ek] at hy;change x.val.val.1<x.val.val.2.2 at hy;have ht:=x.val.property.1;omega
 have f1:Ie f:=by
  intro x;obtain ⟨d,rfl⟩:=Hc x;rcases d.property.1 with ⟨al,cj⟩ | ⟨cj,eb⟩ | ⟨eb,al⟩
  ·refine ⟨⟨τ (τ d),al.trans cj⟩,F7 ?_⟩
   exact ((p7 τ _ _).2 ⟨2,by simp [sq,E9]⟩).symm
  ·exact ⟨⟨d,cj.trans eb⟩,rfl⟩
  ·refine ⟨⟨τ d,eb.trans al⟩,F7 ?_⟩
   exact ((p7 τ _ _).2 ⟨1,by simp⟩).symm
 exact (GM (Gh f ⟨a8,f1⟩)).symm
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p164 {n:Y} (hn:3<=n)
  (A:M (Fw n)) (o:Fw n) (ho:o.val=0) (fO:o∈A)
  (p:Fw n ->E 2)
  (ao:∀ a b c:Fw n,a<b ->b<c→
   0<det2 (p b-p a) (p c-p a)):
  GR (p4 A)=3*(n-2):=by
 classical
 letI:E6 (p4 A):=by unfold p4;infer_instance
 let S:={ab:Fw n×Fw n//p10 A ab.1 ab.2};letI:E6 S:=by dsimp [S];infer_instance
 let up (d:p4 A):=d.val.1<d.val.2.1;let f4 (d:p4 A):=d.val.2.1<d.val.1;let qr (e:S):=e.val.1.val=0∧e.val.2.val+1=n;let nE (e:S):=e.val.1.val+1=e.val.2.val;have tT (d:p4 A):¬up d↔f4 d:=by
  unfold up f4;have h:=d.property.1;omega
 have BP:GR {d//up d}+GR {d//f4 d}=
   GR (p4 A):=by
  rw [←GM (Equiv.subtypeEquivProp (funext fun d=>propext (tT d)))]
  simp only [FK];have h:=E6.card_subtype_compl up;have hl:=E6.card_subtype_le up;omega
 have BY:GR {e//qr e}=1:=by
  let a:Fw n:=⟨0,by omega⟩
  let b:Fw n:=⟨n-1,by omega⟩
  have al:p10 A a b:=
   ⟨by change 0<n-1;omega,FE (FI ⟨rfl,FI (by dsimp [b];omega)⟩)⟩
  letI:Unique {e//qr e}:=by
   refine ⟨⟨⟨⟨(a,b),al⟩,rfl,by dsimp [b];omega⟩⟩, ?_⟩
   intro e;apply EW;apply EW;apply J5<;>apply HI
   ·exact e.property.1
   ·have h:=e.property.2
    change e.val.val.2.val+1=n at h;change e.val.val.2.val=n-1;omega
  exact Nat.card_unique
 have BL:GR {e//nE e}=n-1:=by
  let f (i:Fw (n-1)):{e//nE e}:=
   ⟨⟨(⟨i.val,by have:=i.isLt;omega⟩,⟨i.val+1,by have:=i.isLt;omega⟩),
    ⟨by change i.val< i.val+1;omega,FI rfl⟩⟩,rfl⟩
  have e3:Go f:=by
   constructor
   ·intro i j h
    exact HI (E8 (fun e:{e//nE e}=>e.val.val.1.val) h)
   ·intro e
    have hs:=e.property;change e.val.val.1.val+1=e.val.val.2.val at hs;refine ⟨⟨e.val.val.1.val,by have:=e.val.val.2.isLt;omega⟩, ?_⟩
    apply EW;apply EW;exact J5 rfl (HI hs)
  rw [←GM (Gh f e3),Nat.card_fin]
 let qp (d:{d//up d}):{e//¬qr e}:=by
  have h:=p35 A d.val.property;have a3:d.val.val.1<d.val.val.2.1:=d.property;refine ⟨⟨(d.val.val.1,d.val.val.2.1),(p21 A a3).mp h.1⟩, ?_⟩;have e2:=h.2;rw [Hr a3] at e2;intro hw;change d.val.val.1.val=0∧d.val.val.2.1.val+1=n at hw;omega
 let jL (d:{d//f4 d}):{e//¬nE e}:=by
  have h:=p35 A d.val.property;have a3:d.val.val.2.1<d.val.val.1:=d.property;have bm:p9 A d.val.val.2.1 d.val.val.1:=Or.symm h.1;refine ⟨⟨(d.val.val.2.1,d.val.val.1),(p21 A a3).mp bm⟩, ?_⟩;have e2:=h.2;rw [Gz a3.not_gt] at e2;intro hs;exact (KK e2) hs
 have fk {a b c d:Fw n} (hc:p25 A a b c)
   (hd:p25 A a b d):c=d:=by
  have hf:=p35 A hc;obtain ⟨_,_,hu⟩:=p53 A o ho fO p ao hf.1 hf.2;exact (hu _ hc).trans (hu _ hd).symm
 have En:Go qp:=by
  constructor
  ·rintro ⟨⟨⟨a,b,c⟩,hc⟩,al⟩ ⟨⟨⟨a',b',d⟩,hd⟩,j0⟩ he
   have dV:(a,b)=(a',b'):=
    E8 (fun e:{e//¬qr e}=>e.val.val) he
   obtain ⟨rfl,rfl⟩:=Prod.mk.inj dV;have ie:c=d:=fk hc hd;subst d;rfl
  ·rintro ⟨⟨⟨a,b⟩,he⟩,hw⟩
   have zy:¬(a.val=0∧b.val+1=n):=hw;have hb:=b.isLt;have a3:a<b:=he.1;have hf:0<a.val∨b.val+1<n:=by omega
   obtain ⟨c,hc,_⟩:=p53 A o ho fO p ao
    (a:=a) (b:=b) (FI he) (by rwa [Hr a3])
   exact ⟨⟨⟨(a,b,c),hc⟩,a3⟩,rfl⟩
 have w7:Go jL:=by
  constructor
  ·rintro ⟨⟨⟨a,b,c⟩,hc⟩,al⟩ ⟨⟨⟨a',b',d⟩,hd⟩,j0⟩ he
   have dV:(b,a)=(b',a'):=
    E8 (fun e:{e//¬nE e}=>e.val.val) he
   obtain ⟨rfl,rfl⟩:=Prod.mk.inj dV;have ie:c=d:=fk hc hd;subst d;rfl
  ·rintro ⟨⟨⟨a,b⟩,he⟩,hs⟩
   have zp:a.val+1≠b.val:=hs;have a3:a<b:=he.1;have hv:a.val<b.val:=a3;have hf:a.val+1<b.val:=by omega
   obtain ⟨c,hc,_⟩:=p53 A o ho fO p ao
    (a:=b) (b:=a) (FE he) (by rwa [Gz a3.not_gt])
   exact ⟨⟨⟨(b,a,c),hc⟩,a3⟩,rfl⟩
 have AH:=GM (Gh qp En);have ie:=GM (Gh jL w7);have bO (r:S ->Prop):
   GR {e//r e}+GR {e//¬r e}=GR S:=by
  simp only [FK];have h:=E6.card_subtype_compl r;have hl:=E6.card_subtype_le r;omega
 have hw:=bO qr;have hs:=bO nE;have va:=p165 A;change GR (p4 A)=3*GR {d//f4 d} at va;omega
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p89 {n:Y} (a b:Fw n):
  p9 E4 a b↔
   a≠b∧(a.val=0∨b.val=0∨a.val+1=b.val∨b.val+1=a.val):=by
 have mB {x y:Fw n} (h:x<y):
   p9 E4 x y↔x.val=0∨x.val+1=y.val:=by
  rw [p21 _ h];constructor
  ·rintro ⟨_,bH | ⟨aY,_⟩ | ⟨_,pj⟩⟩
   ·exact FE bH
   ·exact FI aY
   ·have hz:x.val+1<n:=by have:=y.isLt;omega
    let z:Fw n:=⟨x.val+1,hz⟩;have Ev:x<z:=by change x.val<x.val+1;omega
    have zH:=pj z (EY _) Ev;have Ew:y.val<=x.val+1:=zH;exact FE (by omega)
  ·rintro (aY | bH)
   ·exact ⟨h,FE (FI ⟨aY,FE (EY _)⟩)⟩
   ·exact ⟨h,FI bH⟩
 rcases FV a b with h | rfl | h
 ·rw [mB h]
  have hv:a.val<b.val:=h;have hn:a≠b:=h.ne;omega
 ·simp [p9,p10]
 ·rw [show p9 E4 a b↔p9 E4 b a from or_comm,mB h]
  have hv:b.val<a.val:=h;have hn:a≠b:=h.ne';omega
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private def p5 {n:Y} (a b:Fw n):Prop:=
 a.val+1=b.val∨(a.val+1=n∧b.val=0)
private lemma p40 {n:Y} (hn:3<=n)
  (A:M (Fw n)) (a b:Fw n):
  p18 A a b↔p5 a b∨
   (p9 A a b∧¬p5 a b∧¬p5 b a):=by
 have ha:=a.isLt;have hb:=b.isLt;have gL:p5 a b ->p9 A a b:=by
  rintro (hs | ⟨hl,hz⟩)
  ·exact FI ⟨by change a.val<b.val;omega,FI hs⟩
  ·exact FE ⟨by change b.val<a.val;omega,FE (FI ⟨hz,FI hl⟩)⟩
 unfold p18;rcases FV a b with al | rfl | hba'
 ·have hv:a.val<b.val:=al
  rw [Hr al];unfold p5 at*;constructor
  ·rintro ⟨he,hd⟩
   by_cases hs:a.val+1=b.val
   ·exact FI (FI hs)
   ·exact FE ⟨he,by omega,by omega⟩
  ·rintro (hs | ⟨he,_,hd⟩)
   ·exact ⟨gL hs,by omega⟩
   ·exact ⟨he,by omega⟩
 ·simp [p9,p10,p5]
  omega
 ·have hv:b.val<a.val:=hba'
  rw [Gz hba'.not_gt];unfold p5 at*;constructor
  ·rintro ⟨he,hd⟩
   by_cases hs:a.val+1=n∧b.val=0
   ·exact FI (FE hs)
   ·exact FE ⟨he,by omega,by omega⟩
  ·rintro (hs | ⟨he,_,hd⟩)
   ·exact ⟨gL hs,by omega⟩
   ·exact ⟨he,by omega⟩
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p92 (L:E 2→ₗ[O] E 3) (x y:E 2) (t:E 3):
  p2 (L x) (L y) t=
   det2 x y*p2 (L (EZ 0 1)) (L (EZ 1 1)) t:=by
 let sO:E 2:=EZ 0 1;let cm:E 2:=EZ 1 1;have h (u:E 2):L u=u 0•L sO+u 1•L cm:=by
  rw [←FC,←FC,←Ge];congr 1;ext i
  fin_cases i<;>simp [sO,cm,PiLp.single_apply]
 change p2 (L x) (L y) t=det2 x y*p2 (L sO) (L cm) t;rw [h x,h y];simp only [p2,det2,I6,Iq,Fr];ring
private lemma p159
  (L:E 2→ₗ[O] E 3) (x y:E 2) (c u v n:E 3)
  {s t:O} (hs:0<s) (ht:0<t)
  (hx:c+L x=s•u) (hy:c+L y=t•v)
  (xN:p1 n u=0) (xO:p1 n v=0)
  (CF:p1 n c<0) (ao:p2 u v n<0)
  (hL:0<p2 (L (EZ 0 1)) (L (EZ 1 1)) c):
  0<det2 x y:=by
 have rz:=p49 n u v n c xN xO;have hn:=p72 n c CF;have hp:=mul_pos_of_neg_of_neg CF ao;rw [←rz] at hp;have no:0<p2 u v c:=pos_of_mul_pos_right hp hn.le;have yk:L x=s•u-c:=K0 (by simpa [H0] using hx)
 have yl:L y=t•v-c:=K0 (by simpa [H0] using hy)
 have eG:p2 (L x) (L y) c=s*t*p2 u v c:=by
  rw [yk,yl];simp only [p2,HK,Iq,Fr];ring
 rw [p92] at eG;exact pos_of_mul_pos_left (eG.symm ▸ Jx (Jx hs ht) no) hL.le
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p106 {C:R (E 2)}
  (hC:IA O C) (h0:(0:E 2)∈Fq C):
  R.InjOn LS (C\Fq C):=by
 intro x hx y hy he;have nM:x≠0:=fun e=>hx.2 (e.symm ▸ h0)
 have kE:y≠0:=fun e=>hy.2 (e.symm ▸ h0)
 obtain ⟨c,hc,rfl⟩:=(angleKey_eq_iff_pos_smul nM kE).mp he;rcases FV c 1 with a3 | rfl | hgt
 ·exact (hy.2 (hC.openSegment_interior_self_subset_interior h0 hx.1
   ⟨1-c,c,by linarith,hc,by ring,by simp⟩)).elim
 ·simp
 ·have br:x∈GW O (0:E 2) (c•x):=
   ⟨1-c⁻¹,c⁻¹,by have:=inv_lt_one_of_one_lt₀ hgt;linarith,
    inv_pos.mpr hc,by ring,by simp [inv_smul_smul₀ hc.ne']⟩
  exact (hx.2 (hC.openSegment_interior_self_subset_interior h0 hy.1 br)).elim
private lemma p156 {D:Type*} [E6 D] (z:D ->E 2)
  {C:R (E 2)} (hC:IA O C) (h0:(0:E 2)∈Fq C)
  (hz:∀ d,z d∈C\Fq C) (a8:Fe z):
  ∃ ah:Fw (FJ D)≃D,StrictMono (LS∘z∘ah):=by
 classical
 let et:=LS∘z;have hk:Fe et:=
  fun d e he=>a8 (p106 hC h0 (hz d) (hz e) he)
 let K:=E4.image et;have hK:K.card=FJ D:=by simp [K,Je _ hk]
 let f:D ->K:=fun d=>⟨et d,Gi.mpr ⟨d,EY _,rfl⟩⟩
 have hf:Go f:=by
  constructor
  ·intro d e he
   exact hk (E8 Fc he)
  ·intro k
   obtain ⟨d,_,hd⟩:=Gi.mp k.property;exact ⟨d,EW hd⟩
 let e:=Gh f hf;let ah:=(K.orderIsoOfFin hK).toEquiv.trans e.symm;refine ⟨ah,fun i j a2=> ?_⟩
 have hi:et (ah i)=(K.orderIsoOfFin hK i).val:=
  E8 Fc (e.apply_symm_apply _)
 have hj:et (ah j)=(K.orderIsoOfFin hK j).val:=
  E8 Fc (e.apply_symm_apply _)
 change et (ah i)<et (ah j);rw [hi,hj];exact (K.orderIsoOfFin hK).strictMono a2
private lemma p109 {C:R (E 2)}
  (hC:IA O C) (h0:(0:E 2)∈Fq C) {a b c:E 2}
  (ha:a∈C\Fq C) (hb:b∈C\Fq C) (hc:c∈C\Fq C)
  (al:LS a<LS b) (cj:LS b<LS c):
  0<=det2 (b-a) (c-a):=by
 have ar {x:E 2} (hx:x∈C\Fq C):x≠0:=
  fun h=>hx.2 (h.symm ▸ h0)
 have e4 {x y z:E 2} (hx:x∈C\Fq C) (hy:y∈C\Fq C)
   (hz:z∈C\Fq C) (hd:0<det2 x z)
   (hk:if LS x<LS z then LS x<LS y∧LS y<LS z
    else LS x<LS y∨LS y<LS z):
   0<=det2 x y+det2 y z+det2 z x:=by
  obtain ⟨s,t,hs,ht,hy_eq⟩:=
   p93 (ar hx) (ar hz) (ar hy) hd hk
  have iz:0<s+t:=by linarith
  have aS:1<=s+t:=by
   by_contra! a3;let w:=(s/(s+t))•x+(t/(s+t))•z;have hw:w∈C:=hC hx.1 hz.1 (by positivity) (by positivity) (by field_simp)
   have br:y∈GW O (0:E 2) w:=by
    refine ⟨1-(s+t),s+t,by linarith,iz,by ring, ?_⟩
    rw [IR,Hx,show w=_ from rfl,Ik,Gy,Gy,
     mul_div_cancel₀ _ iz.ne',mul_div_cancel₀ _ iz.ne']
    exact hy_eq.symm
   exact hy.2 (hC.openSegment_interior_self_subset_interior h0 hw br)
  rw [hy_eq,det2_add_right,det2_add_left,det2_smul_left,det2_smul_left,
   det2_smul_right,det2_smul_right,det2_self,det2_self,LN z x]
  nlinarith [H3 (sub_nonneg.mpr aS) hd.le]
 have aS:det2 (b-a) (c-a)=det2 a b+det2 b c+det2 c a:=by
  simp only [det2,HK];ring
 rw [aS];by_cases j0:det2 a b<0
 ·have hd:0<det2 b a:=by rw [LN b a];linarith
  have:=e4 hb hc ha hd (by rw [Gz al.not_gt];exact FI cj)
  linarith
 by_cases At:det2 b c<0
 ·have hd:0<det2 c b:=by rw [LN c b];linarith
  have:=e4 hc ha hb hd (by rw [Gz cj.not_gt];exact FE al)
  linarith
 by_cases Dw:det2 c a<0
 ·have hd:0<det2 a c:=by rw [LN a c];linarith
  exact e4 ha hb hc hd (by rw [Hr (al.trans cj)];exact ⟨al,cj⟩)
 linarith
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
open scoped Classical
private lemma p126 {n:Y} (V:M (E n))
  (af:EU O (U O (W V))=(V:R (E n)))
  [E6 (L0 V)] (F:L0 V):
  GR {v:V//v.val∈F.val}=subCount V 0 F:=by
 classical
 let K:=(E4:M (L0 V)).filter fun A=>X A.1=0∧A.1⊆F.1
 let f (v:{v:V//v.val∈F.val}):K:=
  ⟨⟨{v.val.val},Fs _,
   isExposed_singleton_of_mem_extremePoints V (af.symm ▸ v.val.property)⟩,
   ES.mpr ⟨EY _,p27 _,by simpa using v.property⟩⟩
 have hf:Go f:=by
  constructor
  ·intro x y h
   apply EW;apply EW;exact R.singleton_eq_singleton_iff.mp (E8 (fun k:K=>k.val.val) h)
  ·intro A
   obtain ⟨hd,ax⟩:=(ES.mp A.property).2;obtain ⟨x,hx⟩:=(dim_eq_zero_iff_exists_singleton A.val.property.1).mp hd;have B1:x∈A.val.val:=hx ▸ Fz x;have pX:x∈EU O A.val.val:=by simp [hx]
   have mH:x∈V:=by
    apply Fj.mp;exact af ▸ ((LB A.val.property.2) ▸ pX).1
   refine ⟨⟨⟨x,mH⟩,ax B1⟩, ?_⟩;exact EW (EW hx.symm)
 change GR {v:V//v.val∈F.val}=K.card;rw [GM (Gh f hf),FK,II]
private lemma p199 (V:M (E 3))
  (h0:(0:E 3)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (m:{F:L0 V//X F.val=2} ->Y)
  (ac:∀ f,Fw (m f)≃{v:V//v.val∈f.val.val})
  (hm:∀ f,3<=m f)
  (A:∀ f,M (Fw (m f))) (o:∀ f,Fw (m f))
  (ho:∀ f,(o f).val=0) (fO:∀ f,o f∈A f)
  (q:∀ f,Fw (m f) ->E 2)
  (ao:∀ f,∀ a b c:Fw (m f),a<b ->b<c→
   0<det2 (q f b-q f a) (q f c-q f a)):
  GR (Σ f,p4 (A f))+12=6*FJ V:=by
 classical
 letI:E6 (L0 V):=@FO _ (finite_faces V);let K:={F:L0 V//X F.val=2};let L:=(E4:M (L0 V)).filter fun f=>X f.val=2
 letI:E6 K:=by dsimp [K];infer_instance
 letI:∀ f:K,E6 (p4 (A f)):=fun _=>by unfold p4;infer_instance
 have hL (f:L0 V):f∈L↔X f.val=2:=by simp [L]
 have hc:FJ K=fCount V 2:=by
  change FJ K=L.card;simpa [L,K] using (E6.card_subtype (fun f:L0 V=>X f.val=2))
 have xD (f:K):m f=subCount V 0 f.val:=by
  rw [←p126 V af f.val,←GM (ac f),Nat.card_fin]
 have aS:(∑f:K,m f)=flagCount V 0 2:=by
  simp only [xD];exact (Kw L hL (subCount V 0)).symm
 have DA:GR (Σ f,p4 (A f))=∑f:K,3*(m f-2):=by
  change GR (Σ f:K,p4 (A f))=_;rw [Nat.card_sigma];exact E0 rfl fun f _=>p164 (hm f) (A f) (o f) (ho f)
   (fO f) (q f) (ao f)
 have CN:GR (Σ f,p4 (A f))+6*fCount V 2=
   3*flagCount V 0 2:=by
  have BM:(∑_f:K,(6:Y))=6*fCount V 2:=by
   simp [←hc,Hs]
  rw [DA,←aS,Hp,←BM,←FF];exact E0 rfl fun f _=>by have:=hm f;omega
 have DL:flagCount V 0 2=2*fCount V 1:=by
  rw [p82,p70 V h0]
 have bX:=p37 V h0;norm_num [HF] at bX;rw [p51 V af] at bX;omega
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
open scoped Classical
private lemma p205 (V:M (E 3))
  (h0:(0:E 3)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (m:{F:L0 V//X F.val=2} ->Y)
  (ac:∀ f,Fw (m f)≃{v:V//v.val∈f.val.val})
  (hm:∀ f,3<=m f)
  (A:∀ f,M (Fw (m f))) (o:∀ f,Fw (m f))
  (ho:∀ f,(o f).val=0) (fO:∀ f,o f∈A f)
  (q:∀ f,Fw (m f) ->E 2)
  (ao:∀ f,∀ a b c:Fw (m f),a<b ->b<c→
   0<det2 (q f b-q f a) (q f c-q f a))
  (G:Gl V) (hG:(L7 V)<=G)
  (aQ:∀ f a b,p18 (A f) a b ->G.Adj (ac f a).val (ac f b).val)
  (fJ:∀ f g a b c d,p18 (A f) a b ->p18 (A g) c d→
   (ac f a).val=(ac g c).val ->(ac f b).val=(ac g d).val ->f=g)
  (aV:∀ u v,G.Adj u v ->∃ f a b,
   p18 (A f) a b∧(ac f a).val=u∧(ac f b).val=v):
  let D:=Σ f,p4 (A f);let ae:=p36 A (fun f i=>(ac f i).val)
  let τ:=p54 A
  ∀ (C:V ->R (E 2)) (hC:∀ v,IA O (C v))
   (wn:∀ v,(0:E 2)∈Fq (C v))
   (z:∀ v,{d:D//(ae d).1=v} ->E 2)
   (hz:∀ v d,z v d∈C v\Fq (C v))
   (iJ:∀ v,Fe (z v))
   (wa:∀ v (d e:{d:D//(ae d).1=v}) (r:D),
    ae r=(ae d.val).swap ->τ r=e.val→
    0<det2 (z v d) (z v e)∧∃ aB:E 2→ₗ[O] O,
     (∀ x∈C v,aB x<=1)∧aB (z v d)=1∧aB (z v e)=1∧
     (∀ k,z v k∉GW O (z v d) (z v e))),
  Fe ae∧
  (∀ d,G.Adj (ae d).1 (ae d).2)∧
  (∀ u v,G.Adj u v ->∃ d,ae d=(u,v))∧
  ∃ α σ:E7 D,
   (∀ d,ae (α d)=(ae d).swap)∧σ*α=τ∧
   (∀ d e,σ.SameCycle d e↔(ae d).1=(ae e).1)∧
   2*Md α σ+Mb α=Mb σ+Mb (σ*α)∧
   ∃ (n:V ->Y) (ah:∀ v,Fw (n v)≃{d:D//(ae d).1=v}),
    (∀ v i,∃ j,(ah v j).val=σ (ah v i).val∧j.val=(i.val+1)%n v)∧
    ∀ v (i j k:Fw (n v)),i<j ->j<k→
     0<=det2 (z v (ah v j)-z v (ah v i)) (z v (ah v k)-z v (ah v i)):=by
 classical
 intro D ae τ C hC wn z hz iJ e5;letI:E6 (L0 V):=@FO _ (finite_faces V);letI:∀ f,E6 (p4 (A f)):=fun _=>by unfold p4;infer_instance
 letI:E6 D:=by dsimp [D];infer_instance
 have fj:=p199 V h0 af m ac hm A o ho fO q ao;change GR D+12=6*FJ V at fj;rw [FK] at fj;have hv:=p42 V h0;rw [p51 V af] at hv;have pw:G.Preconnected:=
  Gl.Preconnected.mono hG (one_skeleton_connected (by omega) V h0 af).preconnected
 obtain ⟨a8,hadj',hcover'⟩:=p96 A
  (fun f i=>(ac f i).val) (fun f=>Subtype.val_injective.comp (ac f).injective)
  o ho fO q ao G aQ fJ aV
 let n (v:V):=FJ {d:D//(ae d).1=v}
 choose ah fL using fun v=>p156 (z v) (hC v) (wn v) (hz v) (iJ v)
 let z' (v:V) (i:Fw (n v)):=z v (ah v i);have ar (v:V) (i:Fw (n v)):z' v i≠0:=by
  intro h;apply (hz v (ah v i)).2;change z' v i∈Fq (C v);rw [h];exact wn v
 obtain ⟨α,σ,bm,aR,horbit,bX,cT⟩:=
  p210 G pw (by omega) ae a8 hadj' hcover' τ
   (p202 A (fun f i=>(ac f i).val)) (p200 A) (p201 A)
   fj n ah C hC wn z' (fun v i=>(hz v (ah v i)).1)
   (fun v i=>(hz v (ah v i)).2) (fun v i=>LS (z' v i)) fL
   (fun v i j d hd he=>by
    obtain ⟨eG,aB,bM,hi,hj,br⟩:=e5 v (ah v i) (ah v j) d hd he;refine ⟨fun e=> ?_,aB,bM,hi,hj,fun k=>br (ah v k),fun k hk=> ?_⟩
    ·subst j
     rw [det2_self] at eG;exact (Ji 0 eG)
    ·exact p93 (ar v i) (ar v j) (ar v k) eG hk)
 exact ⟨a8,hadj',hcover',α,σ,bm,aR,horbit,bX,n,ah,cT,
  fun v i j k a2 nf=>p109 (hC v) (wn v)
   (hz v (ah v i)) (hz v (ah v j)) (hz v (ah v k)) (fL v a2) (fL v nf)⟩
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p69 {E:Type*}
  [JD E] [K3 O E] {C B:R E}
  (hB:E5 O C B) (ar:B≠C) {b:E} (hb:b∈B):
  ∃ l:E→L[O] O,
   (∀ x∈C,l x<=l b)∧(∀ x∈C,x∈B↔l x=l b)∧
   ∀ x∈Fq C,l x<l b:=by
 obtain ⟨l,hl⟩:=hB ⟨b,hb⟩;have tK:=(hl ▸ hb);have bM:∀ x∈C,l x<=l b:=tK.2;have dT (x:E) (hx:x∈C):x∈B↔l x=l b:=by
  rw [hl];exact ⟨fun h=>le_antisymm (bM x hx) (h.2 b tK.1),
   fun h=>⟨hx,fun y hy=>h ▸ bM y hy⟩⟩
 have uu:l≠0:=by
  intro h;apply ar;rw [hl,h];simp
 obtain ⟨u,hu⟩:∃ u:E,0<l u:=by
  have i7:∃ u:E,l u≠0:=by
   by_contra! h;exact uu (I2 (fun u=>by simpa using h u))
  obtain ⟨u,hu⟩:=i7;rcases HN hu with h | h
  ·exact ⟨-u,by simpa⟩
  ·exact ⟨u,h⟩
 refine ⟨l,bM,dT,fun x hx=> ?_⟩
 obtain ⟨r,hr,hball⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx);let c:O:=r/(2*‖u‖);have BR:u≠0:=fun h=>by simp [h] at hu
 have hc:0<c:=by dsimp [c];positivity
 have aj:x+c•u∈C:=hball (by
  rw [F9,dist_eq_norm,Hj,He,
   FT hc.le]
  have aq:c*‖u‖=r/2:=by
   dsimp [c];field_simp [norm_ne_zero_iff.mpr BR]
  linarith)
 have h:=bM _ aj;rw [Ge,FC,Fr] at h;linarith [Jx hc hu]
private lemma p193 {C B:R (E 2)}
  (hB:E5 O C B) (ar:B≠C) {a b:E 2}
  (ha:a∈B) (hb:b∈B) (h0:(0:E 2)∈Fq C):
  ∃ l:E 2→ₗ[O] O,(∀ x∈C,l x<=1)∧l a=1∧l b=1:=by
 obtain ⟨l,b4,aq,bb⟩:=p69 hB ar ha;have hp:0<l a:=by simpa using bb 0 h0
 refine ⟨(l a)⁻¹•l.toLinearMap, ?_, ?_, ?_⟩
 ·intro x hx
  change (l a)⁻¹*l x<=1
  calc
   _<=(l a)⁻¹*l a:=Fn (b4 x hx) (inv_nonneg.mpr hp.le)
   _=1:=inv_mul_cancel₀ hp.ne'
 ·exact inv_mul_cancel₀ hp.ne'
 ·change (l a)⁻¹*l b=1
  rw [(aq b (hB.subset hb)).mp hb,inv_mul_cancel₀ hp.ne']
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private lemma p63 {n:Y} (V:M (E n))
  {F J:R (E n)} (hF:E5 O (U O (W V)) F)
  (hJ:E5 O (U O (W V)) J)
  (iX:J.Nonempty) (ax:J⊆F) (ar:J≠F):X J<X F:=by
 classical
 let S:=V.filter (·∈F)
 have hS:U O (W S)=F:=by
  have bU:(S:R (E n))=(V:R (E n))∩F:=by ext x;simp [S]
  rw [bU,←Lg V hF]
 have b5:S.Nonempty:=by
  by_contra h;rw [Fm] at h;obtain ⟨x,hx⟩:=iX;have lE:=ax hx;rw [←hS,h,GS,Gp] at lE;exact lE
 obtain ⟨T,φ,hz,_,hφ,hφF,dm,bd,_⟩:=
  exists_full_dim_iso S b5 (m:=X F) (by rw [hS])
 rw [hS] at hφF;let J':=φ ⁻¹' J;have yU:φ '' J'=J:=by
  apply R.image_preimage_eq_iff.mpr;rw [←hφF] at ax;exact ax.trans (R.image_subset_range _ _)
 have tj:J'⊆U O (T:R (E (X F))):=by
  intro x hx;obtain ⟨y,hy,aq⟩:=hφF ▸ (show φ x∈F from ax hx);exact hφ aq ▸ hy
 have wz:J'.Nonempty:=by
  obtain ⟨x,hx⟩:=iX;rw [←yU] at hx;obtain ⟨y,hy,_⟩:=hx;exact ⟨y,hy⟩
 have ti:=(dm J' tj).mpr (by rw [hS,yU];exact isExposed_of_subset hJ ax hF.subset)
 have mT:J'≠U O (T:R (E (X F))):=fun h=>
  ar (by rw [←yU,h,hφF])
 have hh:=dim_add_dim_dualFace T hz wz ti mT;rw [←yU,bd];omega
private lemma p85 (V:M (E 3))
  (af:EU O (U O (W V))=(V:R (E 3)))
  {u v:V} (dV:u≠v) (hn:¬(L7 V).Adj u v)
  (F G:{F:L0 V//X F.val=2})
  (kD:u.val∈F.val.val) (dW:v.val∈F.val.val)
  (Em:u.val∈G.val.val) (Ep:v.val∈G.val.val):F=G:=by
 by_contra! nI;let J:=F.val.val∩G.val.val;have v1:u.val∈J:=⟨kD,Em⟩;have ys:v.val∈J:=⟨dW,Ep⟩;have iX:J.Nonempty:=⟨u.val,v1⟩;have hJ:=isExposed_inter_of_isExposed F.val.property.2 G.val.property.2;have ar:J≠F.val.val:=by
  intro aq;have ax:F.val.val⊆G.val.val:=fun x hx=>(aq ▸ hx:x∈J).2
  have bb:F.val.val≠G.val.val:=fun h=>nI (EW (EW h))
  have h:=p63 V G.val.property.2 F.val.property.2 F.val.property.1 ax bb;rw [F.property,G.property] at h;omega
 have a3:=p63 V F.val.property.2 hJ iX H5 ar;change X J<X F.val.val at a3;have ax:E2 O ({u.val-v.val}:R (E 3))<=Fg O J:=by
  rw [FZ,FA];simpa [Gr] using FG O v1 ys
 have lg:1<=X J:=by
  calc
   1=Fl O (E2 O ({u.val-v.val}:R (E 3))):=
    (FP (sub_ne_zero.mpr fun h=>dV (EW h))).symm
   _<=X J:=G7 ax
 have hd:X J=1:=by have:=F.property;omega
 exact hn ((edgeGraph_iff_exists_dim_one_face V af u v).mpr ⟨dV,J,iX,hJ,hd,v1,ys⟩)
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private def p22 (V:M (E 3))
  {m:{F:L0 V//X F.val=2} ->Y}
  (ac:∀ f,Fw (m f)≃{v:V//v.val∈f.val.val})
  (A:∀ f,M (Fw (m f))):Gl V where
 Adj u v:=∃ f a b,p9 (A f) a b∧(ac f a).val=u∧(ac f b).val=v
 symm:=⟨by
  rintro u v ⟨f,a,b,he,ha,hb⟩;exact ⟨f,b,a,Or.symm he,hb,ha⟩⟩
 loopless:=⟨by
  rintro u ⟨f,a,b,he,ha,hb⟩;have h:a=b:=(ac f).injective (EW (ha.trans hb.symm));subst b;exact he.elim (fun h=>Ji _ h.1) (fun h=>Ji _ h.1)⟩
private lemma p97 (V:M (E 3))
  (h0:(0:E 3)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 3)))
  {m:{F:L0 V//X F.val=2} ->Y}
  (ac:∀ f,Fw (m f)≃{v:V//v.val∈f.val.val})
  (hm:∀ f,3<=m f)
  (A:∀ f,M (Fw (m f)))
  (as:∀ f a b,(L7 V).Adj (ac f a).val (ac f b).val↔
   p5 a b∨p5 b a)
  (ir:∀ f g a b c d,f≠g ->(ac f a).val=(ac g c).val→
   (ac f b).val=(ac g d).val ->p5 a b→
   ¬p5 c d):
  let G:=p22 V ac A
  (L7 V)<=G∧
  (∀ f a b,p18 (A f) a b ->G.Adj (ac f a).val (ac f b).val)∧
  (∀ f g a b c d,p18 (A f) a b ->p18 (A g) c d→
   (ac f a).val=(ac g c).val ->(ac f b).val=(ac g d).val ->f=g)∧
  (∀ u v,G.Adj u v ->∃ f a b,
   p18 (A f) a b∧(ac f a).val=u∧(ac f b).val=v):=by
 dsimp only;have hR {u v:V} (h:(L7 V).Adj u v):
   ∃ f g:{F:L0 V//X F.val=2},f≠g∧
    u.val∈f.val.val∧v.val∈f.val.val∧u.val∈g.val.val∧v.val∈g.val.val:=by
  obtain ⟨_,J,iX,hJ,hdJ,v1,ys⟩:=(edgeGraph_iff_exists_dim_one_face V af u v).mp h;obtain ⟨F,G,ar,aJ,hF,tZ,hJF,cR,hG,t0,hJG,_⟩:=
   diamond_codim_two (by omega) V h0 iX hJ (by simpa using hdJ)
  exact ⟨⟨⟨F,aJ,hF⟩,tZ⟩,⟨⟨G,cR,hG⟩,t0⟩,
   fun h=>ar (E8 (fun f:{F:L0 V//X F.val=2}=>f.val.val) h),
   hJF v1,hJF ys,hJG v1,hJG ys⟩
 have wt {u v:V} (h:(L7 V).Adj u v):
   ∃ f a b,p18 (A f) a b∧(ac f a).val=u∧(ac f b).val=v:=by
  obtain ⟨f,g,AZ,v2,zx,hug,hvg⟩:=hR h;let a:=(ac f).symm ⟨u,v2⟩;let b:=(ac f).symm ⟨v,zx⟩;let c:=(ac g).symm ⟨u,hug⟩;let d:=(ac g).symm ⟨v,hvg⟩;have ha:(ac f a).val=u:=E8 Fc ((ac f).apply_symm_apply _);have hb:(ac f b).val=v:=E8 Fc ((ac f).apply_symm_apply _);have hc:(ac g c).val=u:=E8 Fc ((ac g).apply_symm_apply _);have hd:(ac g d).val=v:=E8 Fc ((ac g).apply_symm_apply _);rcases (as f a b).mp (by simpa [ha,hb] using h) with hf | hf
  ·exact ⟨f,a,b,(p40 (hm f) _ _ _).mpr (FI hf),ha,hb⟩
  ·rcases (as g c d).mp (by simpa [hc,hd] using h) with hg | hg
   ·exact ⟨g,c,d,(p40 (hm g) _ _ _).mpr (FI hg),hc,hd⟩
   ·exact (ir f g b a d c AZ (hb.trans hd.symm) (ha.trans hc.symm) hf hg).elim
 have aQ (f) (a b:Fw (m f)) (h:p18 (A f) a b):
   (p22 V ac A).Adj (ac f a).val (ac f b).val:=
  ⟨f,a,b,h.1,rfl,rfl⟩
 refine ⟨fun u v h=> ?_,aQ, ?_, ?_⟩
 ·obtain ⟨f,a,b,hf,rfl,rfl⟩:=wt h
  exact aQ f a b hf
 ·intro f g a b c d hf hg hfst hsnd
  by_cases ha:(L7 V).Adj (ac f a).val (ac f b).val
  ·by_contra! ar
   have hb:(L7 V).Adj (ac g c).val (ac g d).val:=hfst ▸ hsnd ▸ ha;rcases (p40 (hm f) _ _ _).mp hf with hf | hf
   ·rcases (p40 (hm g) _ _ _).mp hg with hg | hg
    ·exact ir f g a b c d ar hfst hsnd hf hg
    ·exact ((as g c d).mp hb).elim hg.2.1 hg.2.2
   ·exact ((as f a b).mp ha).elim hf.2.1 hf.2.2
  ·have al:a≠b:=fun e=>by
    subst b;exact hf.1.elim (fun h=>Ji _ h.1) (fun h=>Ji _ h.1)
   have dV:(ac f a).val≠(ac f b).val:=fun h=>
    al ((ac f).injective (EW h))
   exact p85 V af dV ha f g (ac f a).property (ac f b).property
    (hfst.symm ▸ (ac g c).property) (hsnd.symm ▸ (ac g d).property)
 ·intro u v hu
  by_cases ha:(L7 V).Adj u v
  ·exact wt ha
  ·obtain ⟨f,a,b,he,rfl,rfl⟩:=hu
   have hn:¬(p5 a b∨p5 b a):=
    fun h=>ha ((as f a b).mpr h)
   exact ⟨f,a,b,(p40 (hm f) _ _ _).mpr
    (FE ⟨he,fun h=>hn (FI h),fun h=>hn (FE h)⟩),rfl,rfl⟩
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p75 {m:Y} {a b:Fw m}:
  p5 a b↔b=finNext a:=by
 rw [Fw.ext_iff,p43];have ha:=a.isLt;unfold p5
 split<;>omega
private lemma p108 {n:Y} {Q:Type*}
  (q:Fw n ->Q) (hq:Fe q) (a b:Fw n):
  (∃ k,({q a,q b}:R Q)={q k,q (finNext k)})↔
   p5 a b∨p5 b a:=by
 simp only [p75,R.pair_eq_pair_iff,hq.eq_iff];constructor
 ·rintro ⟨k,⟨rfl,h⟩ | ⟨h,rfl⟩⟩
  ·exact FI h
  ·exact FE h
 ·rintro (h | h)
  ·exact ⟨a,FI ⟨rfl,h⟩⟩
  ·exact ⟨b,FE ⟨h,rfl⟩⟩
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p167 {n:Y} (A:M (Fw n))
  (q:Fw n ->E 2)
  (ao:∀ a b c:Fw n,a<b ->b<c ->0<det2 (q b-q a) (q c-q a))
  {a b c r:Fw n} (ht:p25 A a b c) (hr:p9 A a r):
  ¬(0<det2 (q b-q a) (q r-q a)∧0<det2 (q r-q a) (q c-q a)):=by
 have hs (i j:Fw n) (h:p9 A i j):p9 A j i:=Or.symm h;have bz (i j k l:Fw n) (qz:i<k) (qA:k<j) (Cy:j<l)
   (a2:p9 A i j) (Bd:p9 A k l):False:=
  p65 A qz qA Cy
   ((p21 A (qz.trans qA)).mp a2) ((p21 A (qA.trans Cy)).mp Bd)
 rcases ht with ⟨h,al,cj,eb⟩
 rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
 ·exact (p71 q ao (p9 A) hs bz
   h1 h2 al cj (hs _ _ eb)).1 r hr
 ·exact (p71 q ao (p9 A) hs bz
   h1 h2 cj eb (hs _ _ al)).2.2 r hr
 ·exact (p71 q ao (p9 A) hs bz
   h1 h2 eb al (hs _ _ cj)).2.1 r hr
private lemma p168
  (L K:E 2→ₗ[O] E 3) (hK:Fe K)
  (a b z u v w:E 2) (base:E 3) {r s t:O}
  (hr:0<r) (hs:0<s) (ht:0<t)
  (ha:base+L a=r•K u) (hb:base+L b=s•K v)
  (hz:base+L z=t•K w) (dV:0<det2 u v)
  (br:z∈GW O a b):
  0<det2 u w∧0<det2 w v:=by
 obtain ⟨α,β,f2,vI,aS,aC⟩:=br;have h:t•K w=(α*r)•K u+(β*s)•K v:=by
  rw [←hz,←aC,Ge,FC,FC,←Gy,←Gy,
   ←ha,←hb,Ik,Ik]
  calc
   _=(α+β)•base+(α•L a+β•L b):=by rw [aS,Gw]
   _=_:=by rw [Jp];abel
 have h':t•w=(α*r)•u+(β*s)•v:=by
  apply hK;simpa only [FC,Ge] using h
 constructor
 ·have hd:=E8 (det2 u) h'
  simp only [det2_add_right,det2_smul_right,det2_self,mul_zero,Hx] at hd;by_contra! hn;have b4:=Jk ht.le hn;rw [hd] at b4;exact (Jx (Jx vI hs) dV).not_ge b4
 ·have hd:=E8 (fun x=>det2 x v) h'
  simp only [det2_add_left,det2_smul_left,det2_self,mul_zero,GZ] at hd;by_contra! hn;have b4:=Jk ht.le hn;rw [hd] at b4;exact (Jx (Jx f2 hr) dV).not_ge b4
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private lemma p204 (V:M (E 3))
  {m:{F:L0 V//X F.val=2} ->Y}
  (ac:∀ f,Fw (m f)≃{v:V//v.val∈f.val.val})
  (az:{F:R (E 3)//F.Nonempty∧E5 O (U O (W V)) F∧
   X F=2} ->V)
  (aY:∀ f a,a.val=0↔
   (ac f a).val=az ⟨f.val.val,f.val.property.1,f.val.property.2,f.property⟩)
  (as:∀ f a b,(L7 V).Adj (ac f a).val (ac f b).val↔
   p5 a b∨p5 b a)
  (fc:(L7 V)<=p22 V ac (fun _=>E4)):
  p22 V ac (fun _=>E4)=L8 V az:=by
 ext u v;constructor
 ·rintro ⟨f,a,b,al,rfl,rfl⟩
  obtain ⟨ar,h⟩:=(p89 a b).mp al;refine ⟨fun h=>ar ((ac f).injective (EW h)), ?_⟩
  rcases h with ha | hb | al | gL
  ·exact FE ⟨⟨f.val.val,f.val.property.1,f.val.property.2,f.property⟩,
    (ac f a).property,(ac f b).property,FI ((aY f a).mp ha)⟩
  ·exact FE ⟨⟨f.val.val,f.val.property.1,f.val.property.2,f.property⟩,
    (ac f a).property,(ac f b).property,FE ((aY f b).mp hb)⟩
  ·exact FI ((as f a b).mpr (FI (FI al)))
  ·exact FI ((as f a b).mpr (FE (FI gL)))
 ·rintro ⟨ar,h | ⟨F,hu,hv,h⟩⟩
  ·exact fc h
  ·let f:{F:L0 V//X F.val=2}:=⟨⟨F.val,F.property.1,F.property.2.1⟩,F.property.2.2⟩
   let a:=(ac f).symm ⟨u,hu⟩;let b:=(ac f).symm ⟨v,hv⟩;have ha:(ac f a).val=u:=E8 Fc ((ac f).apply_symm_apply _);have hb:(ac f b).val=v:=E8 Fc ((ac f).apply_symm_apply _);have al:a≠b:=fun e=>ar (ha.symm.trans ((E8 (fun k=>(ac f k).val) e).trans hb))
   refine ⟨f,a,b,(p89 a b).mpr ⟨al, ?_⟩,ha,hb⟩;rcases h with h | h
   ·exact FI ((aY f a).mpr (ha.trans h))
   ·exact FE (FI ((aY f b).mpr (hb.trans h)))
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p153 {I:Type*} [E6 I]
  (r:I ->E 3) (ω:I ->O) (z:I ->E 2)
  (base:E 3) (L:E 2→ₗ[O] E 3) (hL:Fe L)
  (aB:E 3→ₗ[O] O) (aZ:∀ i,0<aB (r i))
  (fY:∀ i,base+L (z i)=(aB (r i))⁻¹•r i)
  (aq:∑i,ω i•r i=0):
  (∑i,ω i*aB (r i))=0∧
   ∑i,(ω i*aB (r i))•z i=0:=by
 have bl:(∑i,ω i*aB (r i))=0:=by
  simpa only [HJ,FC,Fr,Kh] using E8 aB aq
 refine ⟨bl,hL ?_⟩;rw [L.map_zero,HJ];simp only [FC];have pN (i:I):(ω i*aB (r i))•L (z i)=
   ω i•r i-(ω i*aB (r i))•base:=by
  have h:=fY i;have hs:L (z i)=(aB (r i))⁻¹•r i-base:=
   K0 (by simpa [H0] using h)
  rw [hs,HU,Gy,Jj,mul_inv_cancel₀ (aZ i).ne',HP]
 rw [E0 rfl (fun i _=>pN i),Gj,←HT,
  bl,aq,IS,KO]
private lemma p154 {I:Type*} [E6 I] [Ih I]
  (z:I ->E 2) (a8:Fe z) (w:I ->O) (hw:∀ i,w i≠0)
  (bl:∑i,w i=0) (aq:∑i,w i•z i=0):
  3<=FJ I:=by
 classical
 by_contra! hn;let i:I:=JI inferInstance;by_cases h:∃ j:I,j≠i
 ·obtain ⟨j,jb⟩:=h
  have aV:(E4:M I)={i,j}:=by
   symm;apply KU (HH _);rw [IF jb.symm,IG];omega
  rw [aV,M.sum_pair jb.symm] at bl aq;have aY:w i•(z i-z j)=0:=by
   rw [HU,I9,←neg_smul,show -w i=w j by linarith]
   exact aq
  exact jb (a8 (sub_eq_zero.mp ((smul_eq_zero.mp aY).resolve_left (hw i)))).symm
 ·have hc:∀ j:I,j=i:=by simpa using h
  have aV:(E4:M I)={i}:=by
   ext j;simp [hc j]
  rw [aV,Jm] at bl;exact hw i bl
private lemma p88 (a b c:E 2):
  p16 (a 0,a 1) (b 0,b 1) (c 0,c 1)=det2 (b-a) (c-a):=rfl
private lemma p191 {I:Type*} (z:I ->E 2) (a8:Fe z)
  (a b:I) (al:a≠b)
  (cL:∀ i,det2 (z b-z a) (z i-z a)=0):
  ∃ t:I ->O,∀ i,z i=z a+t i•(z b-z a):=by
 have ar:z b-z a≠0:=sub_ne_zero.mpr (fun h=>al (a8 h.symm))
 choose t ht using fun i=>eq_smul_of_det2_eq_zero ar (cL i)
 exact ⟨t,fun i=>by rw [←ht i];abel⟩
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p209 {D V:Type*} [E6 D] [E6 V]
  (G:Gl V) (p:V ->E 3) (ω:V ->V ->O) (zM:∃ i j,ω i j≠0)
  (aW:∀ i j,ω i j=ω j i)
  (aq:∀ i,∑j,ω i j•(p j-p i)=0)
  (a1:∀ i j,ω i j≠0 ->G.Adj i j)
  (ae:D ->V×V) (a8:Fe ae)
  (aQ:∀ d,G.Adj (ae d).1 (ae d).2)
  (aV:∀ u v,G.Adj u v ->∃ d,ae d=(u,v))
  (α σ:E7 D) (bm:∀ d,ae (α d)=(ae d).swap)
  (cz:∀ d e,σ.SameCycle d e↔(ae d).1=(ae e).1)
  (bX:2*Md α σ+Mb α≤
   Mb σ+Mb (σ*α))
  (n:V ->Y) (ah:∀ v,Fw (n v)≃{d:D//(ae d).1=v})
  (aR:∀ v i,∃ j,(ah v j).val=σ (ah v i).val∧j.val=(i.val+1)%n v)
  (z:∀ v,Fw (n v) ->E 2) (iJ:∀ v,Fe (z v))
  (ao:∀ v (i j k:Fw (n v)),i<j ->j<k→
   0<=det2 (z v j-z v i) (z v k-z v i))
  (base:V ->E 3) (L:V ->E 2→ₗ[O] E 3) (hL:∀ v,Fe (L v))
  (aB:V ->E 3→ₗ[O] O)
  (aZ:∀ v i,0<aB v (p (ae (ah v i).val).2-p v))
  (fY:∀ v i,base v+L v (z v i)=
   (aB v (p (ae (ah v i).val).2-p v))⁻¹•(p (ae (ah v i).val).2-p v)):
  ∃ v,3<=GR {u:V//ω v u≠0}∧
   ∃ (a u:E 2) (t:{w:V//ω v w≠0} ->O),
    ∀ (i:Fw (n v)) (h:ω v (ae (ah v i).val).2≠0),
     z v i=a+t ⟨(ae (ah v i).val).2,h⟩•u:=by
 classical
 let aE (d:D):=ω (ae d).1 (ae d).2;let S:=E4.filter fun d=>aE d≠0
 let A (v:V):=E4.filter fun i:Fw (n v)=>aE (ah v i).val≠0
 have hS (d:D):d∈S↔aE d≠0:=by simp [S]
 have hA (v:V) (i:Fw (n v)):i∈A v↔(ah v i).val∈S:=by simp [A,S]
 have yD (v:V) (i:Fw (n v)):aE (ah v i).val=ω v (ae (ah v i).val).2:=by
  unfold aE;rw [(ah v i).property]
 have aj (v:V) (i:Fw (n v)):i∈A v↔ω v (ae (ah v i).val).2≠0:=by
  rw [hA,hS,yD]
 have cI (d:D) (hd:d∈S):α d∈S:=by
  rw [hS] at hd ⊢;simpa [aE,bm,aW (ae d).2 (ae d).1] using hd
 have nm:S.Nonempty:=by
  obtain ⟨i,j,a2⟩:=zM;obtain ⟨d,hd⟩:=aV _ _ (a1 _ _ a2);exact ⟨d,(hS d).mpr (by simpa [aE,hd] using a2)⟩
 let e (v:V):=(A v).orderIsoOfFin rfl;let av (v:V) (i:Fw (A v).card):=(e v i).val;let wv (v:V) (i:Fw (A v).card):{w:V//ω v w≠0}:=
  ⟨(ae (ah v (av v i)).val).2,(aj v _).mp (e v i).property⟩
 have ep (v:V):Go (wv v):=by
  constructor
  ·intro i j h
   apply (e v).injective;apply EW;apply (ah v).injective;apply EW;apply a8;exact J5 ((ah v (av v i)).property.trans (ah v (av v j)).property.symm)
    (E8 Fc h)
  ·intro w
   obtain ⟨d,hd⟩:=aV _ _ (a1 v w.val w.property);let j:=(ah v).symm ⟨d,E8 J6 hd⟩;have hj:(ah v j).val=d:=E8 Fc ((ah v).apply_symm_apply _);have hm:j∈A v:=(aj v j).mpr (by rw [hj,hd];exact w.property)
   refine ⟨(e v).symm ⟨j,hm⟩,EW ?_⟩;change (ae (ah v ((e v ((e v).symm ⟨j,hm⟩)).val)).val).2=w.val;rw [(e v).apply_symm_apply,hj,hd]
 let we (v:V):=Gh (wv v) (ep v);let w (v:V) (i:Fw (A v).card):=ω v (wv v i).val*
  aB v (p (wv v i).val-p v)
 let zz (v:V) (i:Fw (A v).card):=z v (av v i);have pT (v:V) (i:Fw (A v).card):w v i≠0:=
  mul_ne_zero (wv v i).property (aZ v (av v i)).ne'
 have oB (v:V):(∑i,w v i)=0∧(∑i,w v i•zz v i)=0:=by
  have nr:
    (∑u:{u:V//ω v u≠0},ω v u.val•(p u.val-p v))=0:=by
   rw [←Kw (E4.filter fun u:V=>ω v u≠0)
    (by simp) (fun u=>ω v u•(p u-p v))]
   rw [←aq v];apply HA (HH _);intro j _ hj;have h:ω v j=0:=by simpa using hj
   simp [h]
  have bl:(∑i,ω v (wv v i).val•(p (wv v i).val-p v))=0:=
   (KE (we v) _ _ (fun _=>rfl)).trans nr
  exact p153 _ _ _ (base v) (L v) (hL v) (aB v)
   (fun i=>aZ v (av v i)) (fun i=>fY v (av v i)) bl
 have CX (v:V):Fe (zz v):=fun _ _ h=>
  (e v).injective (EW (iJ v h))
 have lg (v:V) [Ih (Fw (A v).card)]:3<=FJ (Fw (A v).card):=
  p154 (zz v) (CX v) (w v) (pT v) (oB v).1 (oB v).2
 let sub (v:V) (i:Fw (A v).card):{d:S//(ae d.val).1=v}:=
  ⟨⟨(ah v (av v i)).val,(hA v _).mp (e v i).property⟩,(ah v (av v i)).property⟩
 have ax (v:V):Go (sub v):=by
  constructor
  ·intro i j h
   apply (e v).injective;apply EW;apply (ah v).injective;exact EW (E8 (fun d:{d:S//(ae d.val).1=v}=>d.val.val) h)
  ·intro d
   let j:=(ah v).symm ⟨d.val.val,d.property⟩;have hj:(ah v j).val=d.val.val:=E8 Fc ((ah v).apply_symm_apply _);have hm:j∈A v:=(hA v j).mpr (by rw [hj];exact d.val.property)
   refine ⟨(e v).symm ⟨j,hm⟩,EW (EW ?_)⟩;change (ah v ((e v ((e v).symm ⟨j,hm⟩)).val)).val=d.val.val;rw [(e v).apply_symm_apply,hj]
 let se (v:V):=Gh (sub v) (ax v);have co (d:S):∃ d':S,d≠d'∧(ae d.val).1=(ae d'.val).1:=by
  let v:=(ae d.val).1;let i:=(se v).symm ⟨d,rfl⟩;haveI:Ih (Fw (A v).card):=⟨i⟩;haveI:Nontrivial (Fw (A v).card):=
   E6.one_lt_card_iff_nontrivial.mp (by have:=lg v;omega)
  obtain ⟨j,hj⟩:=exists_ne i;refine ⟨(sub v j).val,fun h=>hj (by
   apply (se v).injective;exact (EW h.symm).trans ((se v).apply_symm_apply _).symm),(sub v j).property.symm⟩
 let kF (v:V):E7 (Fw (A v).card):=
  ⟨finNext,finPrev,finPrev_finNext,p81⟩
 let am (d:D):=decide (0<aE d);have fi (d:D):am (α d)=am d:=by
  simp [am,aE,bm,aW (ae d).2 (ae d).1]
 have u5 (v:V) (i j:Fw (n v)) (hj:j.val=(i.val+1)%n v):
   σ (ah v i).val=(ah v j).val:=by
  obtain ⟨k,hk,ro⟩:=aR v i;rw [show k=j from HI (ro.trans hj.symm)] at hk;exact hk.symm
 let coord (v:V) (i:Fw (A v).card):=(zz v i 0,zz v i 1);obtain ⟨v,a,b,al,cL⟩:=
  p197 ae a8 α σ bm (fun d=>(aQ d).ne) cz bX S
   nm cI co am fi (fun v=>(A v).card) coord w
   (fun ⟨v,d,hd⟩=>by
    let i:=(se v).symm ⟨d,hd⟩;refine ⟨se v,kF v,JH i.isLt, ?_,fun _=>rfl, ?_,pT v,
     ?_,(oB v).1, ?_, ?_⟩
    ·intro j
     apply EW;exact (p139 σ (fun i=>(ah v i).val)
      (u5 v) S (A v) (hA v) j (kF v j) rfl).symm
    ·intro j
     change decide (0<aE (ah v (av v j)).val)=decide (0<w v j);rw [yD];have he:0<w v j↔0<ω v (ae (ah v (av v j)).val).2:=
      mul_pos_iff_of_pos_right (aZ v (av v j))
     by_cases h:0<w v j
     ·simp [h,he.mp h]
     ·have hn:¬0<ω v (ae (ah v (av v j)).val).2:=fun hp=>h (he.mpr hp)
      simp [h,hn]
    ·intro i j k a2 nf
     rw [p88];exact ao v _ _ _ ((e v).strictMono a2) ((e v).strictMono nf)
    ·let ch:E 2→ₗ[O] O:=⟨⟨fun x=>x 0,fun _ _=>rfl⟩,fun _ _=>rfl⟩
     change (∑i,w v i*ch (zz v i))=0;simpa only [HJ,FC,Fr,Kh] using E8 ch (oB v).2
    ·let ch:E 2→ₗ[O] O:=⟨⟨fun x=>x 1,fun _ _=>rfl⟩,fun _ _=>rfl⟩
     change (∑i,w v i*ch (zz v i))=0;simpa only [HJ,FC,Fr,Kh] using E8 ch (oB v).2)
 letI:Ih (Fw (A v.val).card):=⟨a⟩;have hv:=lg v.val;rw [←FK,GM (we v.val)] at hv;obtain ⟨t,ht⟩:=p191 (zz v.val) (CX v.val) a b al.ne
  (fun i=>(p88 _ _ _) ▸ cL i)
 refine ⟨v.val,hv,zz v.val a,zz v.val b-zz v.val a,t∘(we v.val).symm, ?_⟩;intro i hi;let j:=(e v.val).symm ⟨i,(aj v.val i).mpr hi⟩;have hj:av v.val j=i:=E8 Fc ((e v.val).apply_symm_apply _);have hk:we v.val j=⟨(ae (ah v.val i).val).2,hi⟩:=
  EW (E8 (fun i=>(ae (ah v.val i).val).2) hj)
 rw [←hk,Ko,(we v.val).symm_apply_apply];simpa only [zz,hj] using ht j
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p114 {D V F:Type*} [E6 V]
  (ω:V ->V ->O) (v:V) (ae:D ->V×V)
  {n:Y} (ah:Fw n≃{d:D//(ae d).1=v})
  (z:Fw n ->E 2) (iJ:Fe z)
  (aV:∀ w,ω v w≠0 ->∃ i,(ae (ah i).val).2=w)
  (C:R (E 2)) (B:F ->R (E 2)) (hB:∀ f,E5 O C (B f))
  (hz:∀ i,z i∈C) (eo:∀ i,∃ f,z i∈B f)
  (aX:3<=GR {w:V//ω v w≠0})
  (a u:E 2) (t:{w:V//ω v w≠0} ->O)
  (cL:∀ (i:Fw n) (h:ω v (ae (ah i).val).2≠0),
   z i=a+t ⟨(ae (ah i).val).2,h⟩•u):
  ∃ f,∀ i,ω v (ae (ah i).val).2≠0 ->z i∈B f:=by
 classical
 let wW:={w:V//ω v w≠0};let sM (w:wW):=(aV w.val w.property).choose;have rv (w:wW):(ae (ah (sM w)).val).2=w.val:=
  (aV w.val w.property).choose_spec
 have pq:Fe sM:=by
  intro x y h;apply EW;rw [←rv x,←rv y,h]
 have hw (w:wW):z (sM w)=a+t w•u:=by
  have hs:ω v (ae (ah (sM w)).val).2≠0:=by rw [rv];exact w.property
  have h:(⟨(ae (ah (sM w)).val).2,hs⟩:wW)=w:=EW (rv w);rw [cL _ hs,h]
 have k3:3<=FJ wW:=by rwa [FK] at aX
 obtain ⟨f,hf⟩:=p115 k3 C B hB
  (z∘sM) (fun w=>hz (sM w)) (fun w=>eo (sM w))
  (iJ.comp pq) a u t hw
 refine ⟨f,fun i hi=> ?_⟩
 let w:wW:=⟨(ae (ah i).val).2,hi⟩;rw [cL i hi,←hw w];exact hf w
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p184 (x y n:E 3)
  (B2:p1 x x=1) (Ca:p1 y y=1)
  (ek:p1 x y=0) (ii:p1 n x=0) (jI:p1 n y=0):
  p2 x y n^2=p1 n n:=by
 linear_combination (norm:=skip)
  p1 y y*p1 n n*(B2)+p1 n n*Ca -
  p1 x y*p1 n n*ek -
  p1 y y*p1 n x*ii -
  p1 x x*p1 n y*jI+
  2*p1 x y*p1 n y*ii
 unfold p2 p1;ring
private lemma p183 (x y n t:E 3)
  (B2:p1 x x=1) (Ca:p1 y y=1)
  (ek:p1 x y=0) (ii:p1 n x=0) (jI:p1 n y=0)
  (Bt:p1 n t≠0):
  p2 x y t≠0:=by
 intro h;have rE:=p184 x y n B2 Ca ek ii jI;have rz:=p49 n x y n t ii jI;rw [h,mul_zero] at rz;have eG:p2 x y n=0:=(mul_eq_zero.mp rz.symm).resolve_left Bt;rw [eG] at rE;have hn:p1 n n=0:=by simpa using rE.symm
 unfold p1 at hn Bt;have h0:n 0=0:=by nlinarith [Il (n 0),Il (n 1),Il (n 2)]
 have h1:n 1=0:=by nlinarith [Il (n 0),Il (n 1),Il (n 2)]
 have h2:n 2=0:=by nlinarith [Il (n 0),Il (n 1),Il (n 2)]
 exact Bt (by simp [h0,h1,h2])
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
private lemma p137 {n:Y} (i k:Fw n):
  finNext (i+k)=finNext i+k:=by
 apply HI;change ((i+k).val+1)%n=(finNext i+k).val;rw [Fw.val_add,Fw.val_add];change ((i.val+k.val)%n+1)%n=((i.val+1)%n+k.val)%n;rw [JT,JT];congr 1;omega
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private lemma p98 (V:M (E 3))
  (af:EU O (U O (W V))=(V:R (E 3)))
  {m:{F:L0 V//X F.val=2} ->Y}
  (ac:∀ f,Fw (m f)≃{v:V//v.val∈f.val.val})
  (A:∀ f,M (Fw (m f)))
  (hm:∀ f,3<=m f)
  (as:∀ f a b,(L7 V).Adj (ac f a).val (ac f b).val↔
   p5 a b∨p5 b a)
  (f:{F:L0 V//X F.val=2}) (a b:Fw (m f)):
  (p22 V ac A).Adj (ac f a).val (ac f b).val↔p9 (A f) a b:=by
 constructor
 ·rintro ⟨g,c,d,he,hc,hd⟩
  by_cases h:(L7 V).Adj (ac f a).val (ac f b).val
  ·rcases (as f a b).mp h with h | h
   ·exact ((p40 (hm f) _ _ _).mpr (FI h)).1
   ·exact Or.symm ((p40 (hm f) _ _ _).mpr (FI h)).1
  ·have ar:(ac f a).val≠(ac f b).val:=
    (show (p22 V ac A).Adj (ac f a).val (ac f b).val
     from ⟨g,c,d,he,hc,hd⟩).ne
   have EH:f=g:=p85 V af ar h f g
    (ac f a).property (ac f b).property
    (hc ▸ (ac g c).property) (hd ▸ (ac g d).property)
   subst g;have eb:c=a:=(ac f).injective (EW hc);have jG:d=b:=(ac f).injective (EW hd);simpa [eb,jG] using he
 ·exact fun h=>⟨f,a,b,h,rfl,rfl⟩
private lemma p203 (V:M (E 3))
  {m:{F:L0 V//X F.val=2} ->Y}
  (ac chart':∀ f,Fw (m f)≃{v:V//v.val∈f.val.val})
  (A A':∀ f,M (Fw (m f)))
  (f:{F:L0 V//X F.val=2})
  (oG:∀ g,g≠f ->chart' g=ac g) (hA:∀ g,g≠f ->A' g=A g)
  {u v:V} (ei:¬(u.val∈f.val.val∧v.val∈f.val.val))
  (h:(p22 V ac A).Adj u v):
  (p22 V chart' A').Adj u v:=by
 obtain ⟨g,a,b,he,ha,hb⟩:=h;have ar:g≠f:=by
  intro h;subst g;exact ei ⟨ha ▸ (ac f a).property,hb ▸ (ac f b).property⟩
 exact ⟨g,a,b,by rwa [hA g ar],by rwa [oG g ar],by rwa [oG g ar]⟩
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open scoped RealInnerProductSpace
private lemma p29 (u v:E 3):p1 u v=N O u v:=by
 rw [E3.inner_eq_star_dotProduct,dotProduct,HY];simp [p1,Hs]
private lemma p91 (L:E 2→ₗᵢ[O] E 3) (n t:E 3)
  (hL:∀ y,N O n (L y)=0) (ht:N O n t≠0):
  p2 (L (EZ 0 1)) (L (EZ 1 1)) t≠0:=by
 apply p183 _ _ n t
 ·rw [p29,L.inner_map_map]
  simp
 ·rw [p29,L.inner_map_map]
  simp
 ·rw [p29,L.inner_map_map]
  simp [E3.inner_single_left]
 ·rw [p29,hL]
 ·rw [p29,hL]
 ·rwa [p29]
private noncomputable def p19:E 2≃ₗᵢ[O] E 2:=
 KA 2 O O (IX 0 1)
private lemma p48 (x:E 2):p19 x 0=x 1:=rfl
private lemma p47 (x:E 2):p19 x 1=x 0:=rfl
private lemma p174 (x y:E 2):
  det2 (p19 x) (p19 y)= -det2 x y:=by
 simp only [det2,p48,p47];ring
private lemma p157 (L:E 2→ₗᵢ[O] E 3) (n t:E 3)
  (hL:∀ y,N O n (L y)=0) (ht:N O n t≠0):
  ∃ s:E 2≃ₗᵢ[O] E 2,
   0<p2 (L (s (EZ 0 1)))
    (L (s (EZ 1 1))) t:=by
 rcases HN (p91 L n t hL ht) with h | h
 ·refine ⟨p19, ?_⟩
  have h0:p19 (EZ 0 1)=EZ 1 1:=by
   ext i
   fin_cases i<;>simp [p48,p47]
  have h1:p19 (EZ 1 1)=EZ 0 1:=by
   ext i
   fin_cases i<;>simp [p48,p47]
  rw [h0,h1];have h':p2 (L (EZ 1 1)) (L (EZ 0 1)) t=
    -p2 (L (EZ 0 1)) (L (EZ 1 1)) t:=by
   unfold p2;ring
  rwa [h',KL]
 ·exact ⟨LinearIsometryEquiv.refl O (E 2),h⟩
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private lemma p77 (V:M (E 3))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (F G:{F:L0 V//X F.val=2}) (nI:F≠G)
  {a b c:V} (al:a≠b) (ft:a≠c) (cj:b≠c)
  (r7:a.val∈F.val.val) (tL:b.val∈F.val.val) (y1:c.val∈F.val.val)
  (yX:a.val∈G.val.val) (wW:b.val∈G.val.val):
  c.val∉G.val.val:=by
 classical
 intro AA;let J:=F.val.val∩G.val.val;have hJ:E5 O (U O (W V)) J:=
  isExposed_inter_of_isExposed F.val.property.2 G.val.property.2
 have Am:a.val∈J:=⟨r7,yX⟩;have Cs:b.val∈J:=⟨tL,wW⟩;have Dv:c.val∈J:=⟨y1,AA⟩;have iX:J.Nonempty:=⟨a.val,Am⟩;have ar:J≠F.val.val:=by
  intro aq;have ax:F.val.val⊆G.val.val:=fun x hx=>(aq ▸ hx:x∈J).2
  have bb:F.val.val≠G.val.val:=fun h=>nI (EW (EW h))
  have h:=p63 V G.val.property.2 F.val.property.2 F.val.property.1 ax bb;rw [F.property,G.property] at h;omega
 have a3:=p63 V F.val.property.2 hJ iX H5 ar;change X J<X F.val.val at a3;have ax:E2 O ({a.val-b.val}:R (E 3))<=Fg O J:=by
  rw [FZ,FA];simpa [Gr] using FG O Am Cs
 have lg:1<=X J:=by
  calc
   1=Fl O (E2 O ({a.val-b.val}:R (E 3))):=
    (FP (sub_ne_zero.mpr fun h=>al (EW h))).symm
   _<=X J:=G7 ax
 have hd:X J=1:=by have:=F.property;omega
 let T:=V.filter (·∈J)
 have hT:U O (W T)=J:=by
  have bU:(T:R (E 3))=(V:R (E 3))∩J:=by ext x;simp [T]
  rw [bU,←Lg V hJ]
 obtain ⟨x,y,_,ek,_⟩:=dim_one_polytope_structure T (by rwa [hT])
 rw [hT,LB hJ,af] at ek;have jp (v:V) (hv:v.val∈J):v.val=x∨v.val=y:=by
  have:v.val∈(V:R (E 3))∩J:=⟨v.property,hv⟩;simpa [ek] using this
 have j0:a.val≠b.val:=fun h=>al (EW h)
 have Dl:a.val≠c.val:=fun h=>ft (EW h)
 have At:b.val≠c.val:=fun h=>cj (EW h)
 rcases jp a Am with h1 | h1<;>rcases jp b Cs with h2 | h2<;>
  rcases jp c Dv with h3 | h3<;>aesop
private lemma p160 (V:M (E 3))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (F G:{F:L0 V//X F.val=2}) (nI:F≠G)
  {a b c d:V} (al:a≠b) (ft:a≠c) (cj:b≠c)
  (yZ:a≠d) (mf:b≠d)
  (r7:a.val∈F.val.val) (tL:b.val∈F.val.val) (y1:c.val∈F.val.val)
  (yX:a.val∈G.val.val) (wW:b.val∈G.val.val) (t0:d.val∈G.val.val)
  (nF nG x:E 3)
  (Dc:p1 nF (x-a.val)<0)
  (Df:p1 nG (x-a.val)<0)
  (hF:∀ y:V,y.val∈F.val.val ->p1 nF (y.val-a.val)=0)
  (hG:∀ y:V,y.val∈G.val.val ->p1 nG (y.val-a.val)=0)
  (kK:∀ y:V,y.val∉F.val.val ->p1 nF (y.val-a.val)<0)
  (Ac:∀ y:V,y.val∉G.val.val ->p1 nG (y.val-a.val)<0)
  (ht:0<p2 (b.val-a.val) (c.val-a.val) nF):
  p2 (b.val-a.val) (d.val-a.val) nG<0:=by
 have AA:=p77 V af F G nI al ft cj r7 tL y1 yX wW;have tZ:=p77 V af G F nI.symm al yZ mf yX wW t0 r7 tL;exact p189 _ _ _ _ nF nG (hF b tL) (hF c y1)
  (kK d tZ) Dc (hG b wW) (hG d t0) (Ac c AA) Df ht
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private lemma p186 (l:E 3→L[O] O):
  ∃ n:E 3,∀ x,p1 n x=l x:=by
 let n:E 3:=WithLp.toLp 2 fun i=>l (EZ i 1)
 refine ⟨n,fun x=> ?_⟩
 have hx:x=x 0•EZ 0 1+x 1•EZ 1 1+
   x 2•EZ 2 1:=by
  ext i
  fin_cases i<;>simp
 have hl:=E8 l hx;simp only [Ge,FC,Fr] at hl;unfold p1;change l (EZ 0 1)*x 0+l (EZ 1 1)*x 1+
  l (EZ 2 1)*x 2=l x
 linarith only [hl]
private lemma p128 (V:M (E 3))
  (h0:(0:E 3)∈Fq (U O (W V)))
  (F:{F:L0 V//X F.val=2}):
  ∃ n:E 3,∀ a:V,a.val∈F.val.val→
   p1 n (0-a.val)<0∧
   (∀ b:V,b.val∈F.val.val ->p1 n (b.val-a.val)=0)∧
   (∀ b:V,b.val∉F.val.val ->p1 n (b.val-a.val)<0):=by
 obtain ⟨x,hx⟩:=F.val.property.1;have ar:F.val.val≠U O (W V):=by
  intro h;have hh:=F.property;rw [h,p23 V h0] at hh;omega
 obtain ⟨l,bM,dT,bb⟩:=
  p69 F.val.property.2 ar hx
 obtain ⟨n,hn⟩:=p186 l;refine ⟨n,fun a ha=> ?_⟩
 have wJ:=(dT _ (EV O _ a.property)).mp ha;refine ⟨?_,fun b hb=> ?_,fun b hb=> ?_⟩
 ·rw [hn,GC,wJ]
  linarith [bb 0 h0]
 ·rw [hn,GC,wJ,(dT _ (EV O _ b.property)).mp hb,G5]
 ·have tK:=EV O (V:R (E 3)) b.property
  rw [hn,GC,wJ];exact sub_neg.mpr (FH (bM _ tK) (fun h=>hb ((dT _ tK).mpr h)))
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private lemma p175:Function.Involutive p19:=by
 intro x;ext i
 fin_cases i<;>simp [p48,p47]
private lemma p173:
  p19 (EZ 0 1)=EZ 1 1:=by
 ext i
 fin_cases i<;>simp [p48,p47]
private lemma p172:
  p19 (EZ 1 1)=EZ 0 1:=by
 ext i
 fin_cases i<;>simp [p48,p47]
private lemma p76 {m:Y} (a b:Fw m):
  p5 a.rev b.rev↔p5 b a:=by
 unfold p5;simp only [Fw.val_rev];have:=a.isLt;have:=b.isLt;omega
private lemma p129 (V:M (E 3))
  (h0:(0:E 3)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (F:{F:L0 V//X F.val=2}):
  ∃ (m:Y) (ac:Fw m≃{v:V//v.val∈F.val.val})
   (q:Fw m ->E 2) (ad n:E 3) (L:E 2→ₗᵢ[O] E 3),
   3<=m∧Fe q∧
   (∀ i,ad+L (q i)=(ac i).val.val)∧
   (∀ a b c:Fw m,a<b ->b<c ->0<det2 (q b-q a) (q c-q a))∧
   (∀ i j,(L7 V).Adj (ac i).val (ac j).val↔
    p5 i j∨p5 j i)∧
   (0<p2 (L (EZ 0 1)) (L (EZ 1 1)) n)∧
   (∀ a:V,a.val∈F.val.val→
    p1 n (0-a.val)<0∧
    (∀ b:V,b.val∈F.val.val ->p1 n (b.val-a.val)=0)∧
    (∀ b:V,b.val∉F.val.val ->p1 n (b.val-a.val)<0)):=by
 obtain ⟨m,ac,q,ad,L,hm,hq,bZ,ao,dC⟩:=
  p130 V af F.val F.property
 obtain ⟨n,hn⟩:=p128 V h0 F;have as (i j:Fw m):(L7 V).Adj (ac i).val (ac j).val↔
   p5 i j∨p5 j i:=
  (dC i j).trans (p108 q hq i j)
 let a:Fw m:=⟨0,by omega⟩
 let b:Fw m:=⟨1,by omega⟩
 let c:Fw m:=⟨2,by omega⟩
 have hd (i j:Fw m):L (q i-q j)=(ac i).val.val-(ac j).val.val:=by
  rw [GC,←bZ i,←bZ j];abel
 have ce (y:E 2):N O n (L y)=0:=by
  have ar:det2 (q b-q a) (q c-q a)≠0:=
   FR (ao a b c (show a.val<b.val from by change 0<1;omega) (show b.val<c.val from by change 1<2;omega))
  conv_lhs=>rw [cramer_two (w:=y) ar]
  rw [Ge,FC,FC,FX,F6,F6,
   hd,hd,←p29,←p29,
   (hn (ac a).val (ac a).property).2.1 _ (ac b).property,
   (hn (ac a).val (ac a).property).2.1 _ (ac c).property]
  simp
 have Br:N O n n≠0:=by
  intro h;have he:n=0:=inner_self_eq_zero.mp h;have hs:=(hn (ac a).val (ac a).property).1;rw [p29,he,JU] at hs;exact (Ji _ hs)
 rcases HN (p91 L n n ce Br) with fM | aZ
 ·let e:Fw m≃Fw m:=⟨Fw.rev,Fw.rev,Fw.rev_rev,Fw.rev_rev⟩
  let K:=L.comp p19.toLinearIsometry;refine ⟨m,e.trans ac,fun i=>p19 (q i.rev),ad,n,K,hm,
   p19.injective.comp (hq.comp e.injective), ?_, ?_, ?_, ?_,hn⟩
  ·intro i
   change ad+L (p19 (p19 (q i.rev)))=(ac i.rev).val.val;rw [p175];exact bZ i.rev
  ·intro i j k a2 nf
   rw [←GC,←GC,p174,KL,LN,neg_lt_zero];apply (p32 q ao i.rev k.rev j.rev).2;exact FE (FI ⟨Fw.rev_lt_rev.mpr nf,Fw.rev_lt_rev.mpr a2⟩)
  ·intro i j
   change (L7 V).Adj (ac i.rev).val (ac j.rev).val↔_;rw [as,p76,p76,or_comm]
  ·change 0<p2 (L (p19 (EZ 0 1)))
    (L (p19 (EZ 1 1))) n
   rw [p173,p172];have aq:p2 (L (EZ 1 1)) (L (EZ 0 1)) n=
     -p2 (L (EZ 0 1)) (L (EZ 1 1)) n:=by
    unfold p2;ring
   rwa [aq,KL]
 ·exact ⟨m,ac,q,ad,n,L,hm,hq,bZ,ao,as,aZ,hn⟩
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private abbrev p3 (V:M (E 3)):={F:L0 V//X F.val=2}
private structure p17 {V:M (E 3)} (F:p3 V) where
 m:Y
 cyc:Fw m≃{v:V//v.val∈F.val.val}
 q:Fw m ->E 2
 base:E 3
 normal:E 3
 L:E 2→ₗᵢ[O] E 3
 size:3<=m
 injective:Fe q
 coord:∀ i,base+L (q i)=(cyc i).val.val
 turn:∀ a b c:Fw m,a<b ->b<c ->0<det2 (q b-q a) (q c-q a)
 boundary:∀ i j,(L7 V).Adj (cyc i).val (cyc j).val↔
  p5 i j∨p5 j i
 orientation:0<p2 (L (EZ 0 1)) (L (EZ 1 1)) normal
 support:∀ a:V,a.val∈F.val.val→
  p1 normal (0-a.val)<0∧
  (∀ b:V,b.val∈F.val.val ->p1 normal (b.val-a.val)=0)∧
  (∀ b:V,b.val∉F.val.val ->p1 normal (b.val-a.val)<0)
private noncomputable def p111 (V:M (E 3))
  (h0:(0:E 3)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (F:p3 V):p17 F:=
 JI (by
  obtain ⟨m,c,q,x,n,L,hm,hq,hx,ht,hb,ho,hn⟩:=
   p129 V h0 af F
  exact ⟨⟨m,c,q,x,n,L,hm,hq,hx,ht,hb,ho,hn⟩⟩)
private lemma p17.map_chord {V:M (E 3)} {F:p3 V}
  (Q:p17 F) (a b:Fw Q.m):
  Q.L (Q.q b-Q.q a)=(Q.cyc b).val.val-(Q.cyc a).val.val:=by
 rw [GC,←Q.coord b,←Q.coord a];abel
private lemma p17.positive_triangle {V:M (E 3)} {F:p3 V}
  (Q:p17 F) {a b c:Fw Q.m}
  (h:(a<b∧b<c)∨(b<c∧c<a)∨(c<a∧a<b)):
  0<p2 ((Q.cyc b).val.val-(Q.cyc a).val.val)
   ((Q.cyc c).val.val-(Q.cyc a).val.val) Q.normal:=by
 rw [←Q.map_chord a b,←Q.map_chord a c];change 0<p2 (Q.L.toLinearMap _) (Q.L.toLinearMap _) Q.normal;rw [p92];exact Jx ((p32 Q.q Q.turn a b c).2 h) Q.orientation
private lemma p74 {m:Y} (hm:3<=m)
  {a b:Fw m} (h:p5 a b):
  ∃ c:Fw m,(a<b∧b<c)∨(b<c∧c<a)∨(c<a∧a<b):=by
 rcases h with h | ⟨ha,hb⟩
 ·by_cases hz:a.val=0
  ·exact ⟨⟨2,by omega⟩,FI ⟨by change a.val<b.val;omega,by change b.val<2;omega⟩⟩
  ·exact ⟨⟨0,by omega⟩,FE (FE ⟨by change 0<a.val;omega,
    by change a.val<b.val;omega⟩)⟩
 ·exact ⟨⟨1,by omega⟩,FE (FI ⟨by change b.val<1;omega,
   by change 1<a.val;omega⟩)⟩
private lemma p86 {V:M (E 3)}
  (af:EU O (U O (W V))=(V:R (E 3)))
  (Q:∀ f:p3 V,p17 f)
  (f g:p3 V) (a b:Fw (Q f).m) (c d:Fw (Q g).m) (AZ:f≠g)
  (ha:((Q f).cyc a).val=((Q g).cyc c).val)
  (hb:((Q f).cyc b).val=((Q g).cyc d).val)
  (hf:p5 a b) (hg:p5 c d):False:=by
 obtain ⟨i,hi⟩:=p74 (Q f).size hf;obtain ⟨j,hj⟩:=p74 (Q g).size hg;have fN {f:p3 V} {a b:Fw (Q f).m} (h:a≠b):
   ((Q f).cyc a).val≠((Q f).cyc b).val:=
  fun he=>h ((Q f).cyc.injective (EW he))
 have al:a≠b:=by rcases hi with h | h | h<;>omega
 have r8:a≠i:=by rcases hi with h | h | h<;>omega
 have y0:b≠i:=by rcases hi with h | h | h<;>omega
 have Dz:c≠j:=by rcases hj with h | h | h<;>omega
 have DB:d≠j:=by rcases hj with h | h | h<;>omega
 have hF:=(Q f).support ((Q f).cyc a).val ((Q f).cyc a).property;have hG:=(Q g).support ((Q g).cyc c).val ((Q g).cyc c).property;have fM:=p160 V af f g AZ
  (fN al) (fN r8) (fN y0)
  (ha.symm ▸ fN Dz) (hb.symm ▸ fN DB)
  ((Q f).cyc a).property ((Q f).cyc b).property ((Q f).cyc i).property
  (ha.symm ▸ ((Q g).cyc c).property) (hb.symm ▸ ((Q g).cyc d).property)
  ((Q g).cyc j).property (Q f).normal (Q g).normal 0
  hF.1 (ha.symm ▸ hG.1) hF.2.1 (ha.symm ▸ hG.2.1)
  hF.2.2 (ha.symm ▸ hG.2.2) ((Q f).positive_triangle hi)
 rw [ha,hb] at fM;exact (JQ ((Q g).positive_triangle hj)) fM
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private structure p50 {V:M (E 3)} (v:V) where
 C:R (E 2)
 z:{w:V//w≠v} ->E 2
 base:E 3
 L:E 2→ₗᵢ[O] E 3
 mv:E 3
 convex:IA O C
 interior_zero:(0:E 2)∈Fq C
 injective:Fe z
 mem:∀ w,z w∈C
 orientation:0<p2 (L (EZ 0 1)) (L (EZ 1 1)) base
 project:∀ w:{w:V//w≠v},
  1< N O mv (w.val.val-v.val)∧
  base+L (z w)=(N O mv (w.val.val-v.val))⁻¹•(w.val.val-v.val)
 face:∀ f:p3 V,v.val∈f.val.val ->∃ B:R (E 2),
  E5 O C B∧B≠C∧∀ w,z w∈B↔w.val.val∈f.val.val
private noncomputable def p112 (V:M (E 3))
  (h0:(0:E 3)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (v:V):p50 v:=
 JI (by
  obtain ⟨wW,z,mv,ad,L,hW,hz,aj,ce,gN,fY,hf⟩:=
   p213 V h0 af v
  obtain ⟨s,hs⟩:=p157 L mv (ad-v.val) ce (by rw [gN];norm_num)
  let K:=L.comp s.toLinearIsometry;let C:=U O (W wW);let C':R (E 2):=s ⁻¹' C;have z4:(0:E 2)∈Fq C':=by
   change (0:E 2)∈Fq (s.toHomeomorph ⁻¹' C);rw [←s.toHomeomorph.preimage_interior];simpa using hW
  refine ⟨⟨C',s.symm∘z,ad-v.val,K,mv, ?_,z4,
   s.symm.injective.comp hz, ?_,hs, ?_, ?_⟩⟩
  ·exact (FU O _).linear_preimage s.toLinearEquiv.toLinearMap
  ·intro w
   change s (s.symm (z w))∈C;rw [s.apply_symm_apply];exact aj w
  ·intro w
   refine ⟨(fY w).1, ?_⟩;change ad-v.val+L (s (s.symm (z w)))=_;rw [s.apply_symm_apply];have h:=(fY w).2
   calc
    _=ad+L (z w)-v.val:=by abel
    _=_:=by rw [h];abel
  ·intro f hv
   obtain ⟨B,ar,dm,hd,hB⟩:=hf f.val.val hv f.val.property.2 f.property;have jl:B≠C:=by
    intro h;have bd:=p23 wW hW;rw [h] at hd;change X C=1 at hd;change X C=2 at bd;omega
   refine ⟨s ⁻¹' B, ?_, ?_,fun w=> ?_⟩
   ·intro _
    obtain ⟨l,hl⟩:=dm ar;refine ⟨l.comp s.toContinuousLinearEquiv.toContinuousLinearMap, ?_⟩;ext y;rw [R.mem_preimage,hl];change (s y∈C∧∀ x∈C,l x<=l (s y))↔
     s y∈C∧∀ x,s x∈C ->l (s x)<=l (s y)
    exact and_congr_right fun _=>⟨fun h x hx=>h _ hx,fun h x hx=>by
     obtain ⟨w,rfl⟩:=s.surjective x;exact h w hx⟩
   ·intro h
    apply jl;ext y;obtain ⟨x,rfl⟩:=s.surjective y;exact R.ext_iff.mp h x
   ·change s (s.symm (z w))∈B↔_
    rw [s.apply_symm_apply,hB])
private lemma p94 {V:M (E 3)} {v:V}
  (S:p50 v) (f:p3 V) (hv:v.val∈f.val.val)
  (u w:{w:V//w≠v}) (hu:u.val.val∈f.val.val) (hw:w.val.val∈f.val.val):
  ∃ l:E 2→ₗ[O] O,(∀ x∈S.C,l x<=1)∧l (S.z u)=1∧l (S.z w)=1:=by
 obtain ⟨B,he,hn,hB⟩:=S.face f hv;exact p193 he hn ((hB u).2 hu) ((hB w).2 hw) S.interior_zero
private lemma p192 {V:M (E 3)} {v:V}
  (S:p50 v) (f:p3 V) (hv:v.val∈f.val.val)
  (w:{w:V//w≠v}) (hw:w.val.val∈f.val.val):
  S.z w∈S.C\Fq S.C:=by
 obtain ⟨B,he,hn,hB⟩:=S.face f hv;obtain ⟨l,_,_,bb⟩:=p69 he hn ((hB w).2 hw);exact ⟨S.mem w,fun h=>(Ji _ (bb _ h))⟩
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private lemma p190 {V:M (E 3)} {v:V}
  (S:p50 v) {f:p3 V} (Q:p17 f)
  (h0:(0:E 3)∈Fq (U O (W V)))
  (hv:v.val∈f.val.val)
  (u w:{w:V//w≠v}) (pP:u≠w)
  (hu:u.val.val∈f.val.val) (hw:w.val.val∈f.val.val):
  p1 Q.normal S.base<0:=by
 obtain ⟨l,hl,hlu,jH⟩:=p94 S f hv u w hu hw;have eG:det2 (S.z u) (S.z w)≠0:=by
  intro h;have hn:S.z u≠0:=by
   intro h;rw [h,Kh] at hlu;norm_num at hlu
  obtain ⟨a,ha⟩:=eq_smul_of_det2_eq_zero hn h;have vP:a=1:=by
   rw [ha,FC,Fr,hlu,HP] at jH;exact jH
  rw [vP,Gw] at ha;exact pP (S.injective ha.symm)
 have bh:∃ r:V,r.val∉f.val.val:=by
  by_contra! h;have he:(V:R (E 3))∩f.val.val=V:=
   R.inter_eq_left.mpr (fun x hx=>h ⟨x,hx⟩)
  have hd:=f.property;rw [Lg V f.val.property.2,he,
   p23 V h0] at hd
  omega
 obtain ⟨r,hr⟩:=bh;let r':{w:V//w≠v}:=⟨r,fun h=>hr (h.symm ▸ hv)⟩
 let nN:=(innerSL O Q.normal).toLinearMap;have hn (i:{w:V//w≠v}):
   nN (S.base+S.L (S.z i))=
    (N O S.mv (i.val.val-v.val))⁻¹*p1 Q.normal (i.val.val-v.val):=by
  rw [(S.project i).2,FC,Fr,p29];rfl
 have zs:=hn u;have zy:=hn w;rw [(Q.support v hv).2.1 _ hu,mul_zero,Ge] at zs;rw [(Q.support v hv).2.1 _ hw,mul_zero,Ge] at zy;have D7:=hn r';have fM:nN (S.base+S.L (S.z r'))<0:=by
  rw [D7];exact JZ (inv_pos.mpr (lt_trans Hl (S.project r').1))
   ((Q.support v hv).2.2 r hr)
 let a:=det2 (S.z r') (S.z w)/det2 (S.z u) (S.z w);let b:=det2 (S.z u) (S.z r')/det2 (S.z u) (S.z w);have y5:S.z r'=a•S.z u+b•S.z w:=cramer_two eG;have al:a+b<=1:=by
  have h:=hl _ (S.mem r');rw [y5,Ge,FC,FC,Fr,Fr,hlu,jH,
   HP,HP] at h
  exact h
 rw [Ge,y5,Ge,FC,FC,Ge,FC,FC,
  Fr,Fr] at fM
 have BQ:nN (S.L (S.z u))= -nN S.base:=by linarith
 have BV:nN (S.L (S.z w))= -nN S.base:=by linarith
 rw [BQ,BV] at fM;have a3:(1-(a+b))*nN S.base<0:=by nlinarith only [fM]
 rw [p29];exact neg_of_mul_neg_right a3 (sub_nonneg.mpr al)
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private lemma p158 {V:M (E 3)}
  (h0:(0:E 3)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (Q:∀ f:p3 V,p17 f)
  (A:∀ f,M (Fw (Q f).m))
  (f:p3 V) (a b c:Fw (Q f).m)
  (ht:p25 (A f) a b c)
  (S:p50 ((Q f).cyc a).val)
  (u w:{w:V//w≠((Q f).cyc a).val})
  (hu:u.val=((Q f).cyc b).val) (hw:w.val=((Q f).cyc c).val):
  0<det2 (S.z w) (S.z u)∧
  ∃ l:E 2→ₗ[O] O,(∀ x∈S.C,l x<=1)∧l (S.z w)=1∧l (S.z u)=1∧
   ∀ k:{w:V//w≠((Q f).cyc a).val},
    (p22 V (fun f=>(Q f).cyc) A).Adj ((Q f).cyc a).val k.val→
    S.z k∉GW O (S.z w) (S.z u):=by
 let v:=((Q f).cyc a).val;have hv:v.val∈f.val.val:=((Q f).cyc a).property;have v2:u.val.val∈f.val.val:=hu.symm ▸ ((Q f).cyc b).property;have zB:w.val.val∈f.val.val:=hw.symm ▸ ((Q f).cyc c).property;have pP:u≠w:=by
  intro he;have cj:b=c:=(Q f).cyc.injective (EW
   (hu.symm.trans ((E8 Fc he).trans hw)))
  rcases ht.1 with h | h | h<;>omega
 have uE:=p190 S (Q f) h0 hv u w pP v2 zB;have ao:=(Q f).positive_triangle ht.1;rw [←hu,←hw] at ao;have fM:p2 (w.val.val-v.val) (u.val.val-v.val) (Q f).normal<0:=by
  have he:p2 (w.val.val-v.val) (u.val.val-v.val) (Q f).normal=
    -p2 (u.val.val-v.val) (w.val.val-v.val) (Q f).normal:=by
   unfold p2;ring
  rw [he];exact neg_neg_of_pos ao
 have aZ (k:{w:V//w≠v}):0<(N O S.mv (k.val.val-v.val))⁻¹:=
  inv_pos.mpr (lt_trans Hl (S.project k).1)
 refine ⟨p159 S.L.toLinearMap (S.z w) (S.z u)
  S.base _ _ (Q f).normal (aZ w) (aZ u) (S.project w).2 (S.project u).2
  (((Q f).support v hv).2.1 _ zB) (((Q f).support v hv).2.1 _ v2) uE fM S.orientation, ?_⟩
 obtain ⟨l,hl,jH,hlu⟩:=p94 S f hv w u zB v2;refine ⟨l,hl,jH,hlu,fun k hk br=> ?_⟩
 obtain ⟨B,hB,_,aj⟩:=S.face f hv;have DP:k.val.val∈f.val.val:=(aj k).mp
  ((hB.convex S.convex).openSegment_subset ((aj w).2 zB) ((aj u).2 v2) br)
 let d:=(Q f).cyc.symm ⟨k.val,DP⟩;have hd:((Q f).cyc d).val=k.val:=E8 Fc ((Q f).cyc.apply_symm_apply _);have DC:p9 (A f) a d:=by
  apply (p98 V af (fun f=>(Q f).cyc) A
   (fun f=>(Q f).size) (fun f=>(Q f).boundary) f a d).mp
  rwa [hd]
 have hp (i:Fw (Q f).m) (y:{w:V//w≠v})
   (hy:((Q f).cyc i).val=y.val):
   S.base+S.L (S.z y)=
    (N O S.mv (y.val.val-v.val))⁻¹•(Q f).L ((Q f).q i-(Q f).q a):=by
  rw [(Q f).map_chord a i,hy];exact (S.project y).2
 have xV:=(p32 (Q f).q (Q f).turn a b c).2 ht.1;have ye:S.z k∈GW O (S.z u) (S.z w):=by rwa [openSegment_symm]
 exact p167 (A f) (Q f).q (Q f).turn ht DC
  (p168 S.L.toLinearMap (Q f).L.toLinearMap (Q f).L.injective
   _ _ _ _ _ _ S.base (aZ u) (aZ w) (aZ k) (hp b u hu.symm) (hp c w hw.symm)
   (hp d k hd) xV ye)
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private lemma p206 {V:M (E 3)}
  (h0:(0:E 3)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (Q:∀ f:p3 V,p17 f)
  (A:∀ f,M (Fw (Q f).m))
  (o:∀ f,Fw (Q f).m) (ho:∀ f,(o f).val=0) (fO:∀ f,o f∈A f)
  (ω:V ->V ->O) (ar:∃ v w,ω v w≠0) (aW:∀ v w,ω v w=ω w v)
  (aq:∀ v,∑w,ω v w•(w.val-v.val)=0)
  (a1:∀ v w,ω v w≠0 ->(p22 V (fun f=>(Q f).cyc) A).Adj v w):
  ∃ (v:V) (f:p3 V),3<=((E4:M V).filter fun w=>ω v w≠0).card∧v.val∈f.val.val∧
   ∀ w,ω v w≠0 ->w.val∈f.val.val:=by
 classical
 letI:E6 (L0 V):=@FO _ (finite_faces V);letI:∀ f,E6 (p4 (A f)):=fun _=>by unfold p4;infer_instance
 let D:=Σ f,p4 (A f);letI:E6 D:=by dsimp [D];infer_instance
 let ac (f:p3 V):=(Q f).cyc;let G:=p22 V ac A;let ae:D ->V×V:=p36 A (fun f i=>(ac f i).val)
 let τ:E7 D:=p54 A;obtain ⟨dC,aQ,fJ,aV⟩:=p97 V h0 af ac
  (fun f=>(Q f).size) A (fun f=>(Q f).boundary) (p86 af Q)
 have oJ (d:D):G.Adj (ae d).1 (ae d).2:=
  aQ d.1 _ _ (p35 _ d.2.property)
 let S (v:V):=p112 V h0 af v;let next (v:V) (d:{d:D//(ae d).1=v}):{w:V//w≠v}:=
  ⟨(ae d.val).2,fun h=>(oJ d.val).ne (d.property.trans h.symm)⟩
 let z (v:V) (d:{d:D//(ae d).1=v}):=(S v).z (next v d);have mf (v:V) (d:{d:D//(ae d).1=v}):
   z v d∈(S v).C\Fq (S v).C:=by
  have hv:v.val∈d.val.1.val.val:=by
   exact Eq.mp (E8 (fun w:V=>w.val∈d.val.1.val.val) d.property) (ac _ _).property
  exact p192 (S v) d.val.1 hv (next v d) (ac _ _).property
 have hY (a8:Fe ae) (v:V):Fe (z v):=by
  intro d e h;have he:=E8 Fc ((S v).injective h);exact EW (a8 (J5 (d.property.trans e.property.symm) he))
 have hc (v:V) (d e:{d:D//(ae d).1=v}) (r:D)
   (hr:ae r=(ae d.val).swap) (he:τ r=e.val):
   0<det2 (z v d) (z v e)∧∃ l:E 2→ₗ[O] O,
    (∀ x∈(S v).C,l x<=1)∧l (z v d)=1∧l (z v e)=1∧
    ∀ k,z v k∉GW O (z v d) (z v e):=by
  let f:=r.1;let a:=r.2.val.2.1;let b:=r.2.val.2.2;let c:=r.2.val.1;have ht:p25 (A f) a b c:=p62 _ c a b r.2.property;have hv:v=(ac f a).val:=d.property.symm.trans (E8 Prod.snd hr).symm;subst v;have hu:(next _ e).val=(ac f b).val:=(E8 (fun x=>(ae x).2) he).symm
  have hw:(next _ d).val=(ac f c).val:=(E8 J6 hr).symm;obtain ⟨eG,l,hl,hd,he',br⟩:=
   p158 h0 af Q A f a b c ht (S _) (next _ e) (next _ d) hu hw
  refine ⟨eG,l,hl,hd,he',fun k=>br (next _ k) ?_⟩
  change G.Adj (ac f a).val (ae k.val).2;exact Eq.mp (E8 (fun w:V=>G.Adj w (ae k.val).2) k.property) (oJ k.val)
 obtain ⟨a8,_,_⟩:=p96 A (fun f i=>(ac f i).val)
  (fun f=>Subtype.val_injective.comp (ac f).injective)
  o ho fO (fun f=>(Q f).q) (fun f=>(Q f).turn) G aQ fJ aV
 obtain ⟨_,_,hcover',α,σ,bm,_,cz,bX,n,ah,aR,ao⟩:=
  p205 V h0 af (fun f=>(Q f).m) ac
   (fun f=>(Q f).size) A o ho fO (fun f=>(Q f).q) (fun f=>(Q f).turn)
   G dC aQ fJ aV (fun v=>(S v).C) (fun v=>(S v).convex)
   (fun v=>(S v).interior_zero) z mf (hY a8) hc
 let z' (v:V) (i:Fw (n v)):=z v (ah v i);obtain ⟨v,aX,p,u,t,ht⟩:=p209 G Fc
  ω ar aW aq a1 ae a8 oJ hcover' α σ bm cz bX.le n ah aR z'
  (fun v=>(hY a8 v).comp (ah v).injective) ao (fun v=>(S v).base)
  (fun v=>(S v).L.toLinearMap) (fun v=>(S v).L.injective)
  (fun v=>(innerSL O (S v).mv).toLinearMap)
  (fun v i=>lt_trans Hl ((S v).project (next v (ah v i))).1)
  (fun v i=>((S v).project (next v (ah v i))).2)
 have uS (f:p3 V):∃ B,E5 O (S v).C B∧
   ∀ w:{w:V//w≠v},(S v).z w∈B↔v.val∈f.val.val∧w.val.val∈f.val.val:=by
  by_cases hv:v.val∈f.val.val
  ·obtain ⟨B,he,_,hB⟩:=(S v).face f hv
   exact ⟨B,he,fun w=>by simpa [hv] using hB w⟩
  ·exact ⟨∅,isExposed_empty,fun _=>by simp [hv]⟩
 choose B hB hBmem using uS
 have DF (i:Fw (n v)):∃ f,z' v i∈B f:=by
  let d:=ah v i;exact ⟨d.val.1,(hBmem _ _).mpr
   ⟨Eq.mp (E8 (fun w:V=>w.val∈d.val.1.val.val) d.property) (ac _ _).property,(ac _ _).property⟩⟩
 have w2 (w:V) (hw:ω v w≠0):∃ i,(ae (ah v i).val).2=w:=by
  obtain ⟨d,hd⟩:=hcover' v w (a1 v w hw);let e:{d:D//(ae d).1=v}:=⟨d,E8 J6 hd⟩;exact ⟨(ah v).symm e,by rw [(ah v).apply_symm_apply];exact E8 Prod.snd hd⟩
 obtain ⟨f,hf⟩:=p114 ω v ae (ah v) (z' v)
  ((hY a8 v).comp (ah v).injective) w2 (S v).C B hB (fun i=>(mf v _).1)
  DF aX p u t ht
 have kg (w:V) (hw:ω v w≠0):v.val∈f.val.val∧w.val∈f.val.val:=by
  obtain ⟨i,hi⟩:=w2 w hw;have hz:=(hBmem f (next v (ah v i))).mp (hf i (hi.symm ▸ hw));exact ⟨hz.1,hi ▸ hz.2⟩
 obtain ⟨w,hw⟩:∃ w,ω v w≠0:=by
  by_contra! h;letI:IsEmpty {w:V//ω v w≠0}:=⟨fun w=>w.property (h w.val)⟩
  simp at aX
 let e:{w:V//ω v w≠0}≃((E4:M V).filter fun w=>ω v w≠0):=
  Equiv.subtypeEquivRight fun _=>by simp
 rw [GM e,FK,II] at aX;exact ⟨v,f,aX,(kg w hw).1,fun w hw=>(kg w hw).2⟩
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private noncomputable def p17.rotate {V:M (E 3)} {f:p3 V}
  (Q:p17 f) (k:Fw Q.m):p17 f:=by
 letI:NeZero Q.m:=⟨by have:=Q.size;omega⟩
 let e:Fw Q.m≃Fw Q.m:=Equiv.addRight k;refine ⟨Q.m,e.trans Q.cyc,Q.q∘e,Q.base,Q.normal,Q.L,Q.size,
  Q.injective.comp e.injective,fun i=>Q.coord (e i),
  p116 Q.q Q.turn k, ?_,Q.orientation,Q.support⟩
 intro a b;change (L7 V).Adj (Q.cyc (a+k)).val (Q.cyc (b+k)).val↔_;rw [Q.boundary];simp only [p75,p137,add_right_cancel_iff]
private noncomputable def p38 {V:M (E 3)} (f:p3 V):M V:=by
 classical
 exact E4.filter fun (v:V)=>v.val∈f.val.val
private lemma p45 {V:M (E 3)} {f:p3 V} {v:V}:
  v∈p38 f↔v.val∈f.val.val:=by
 classical
 simp [p38]
private noncomputable def p17.indexOrder {V:M (E 3)} {f:p3 V}
  (Q:p17 f):Fw Q.m≃p38 f:=
 Q.cyc.trans (Equiv.subtypeEquivRight fun _=>p45.symm)
private lemma p208 {V:M (E 3)}
  (af:EU O (U O (W V))=(V:R (E 3)))
  (Q:∀ f:p3 V,p17 f)
  (A:∀ f,M (Fw (Q f).m)) (f:p3 V)
  (ω:V ->V ->O) (ar:∃ v w,ω v w≠0) (aW:∀ v w,ω v w=ω w v)
  (aq:∀ v,∑w,ω v w•(w.val-v.val)=0)
  (a1:∀ v w,ω v w≠0 ->(p22 V (fun f=>(Q f).cyc) A).Adj v w):
  ∃ x y,ω x y≠0∧¬(x∈p38 f∧y∈p38 f):=by
 classical
 by_contra! h;have hz:=p196 (p38 f)
  (Q f).indexOrder Fc (Q f).q (Q f).injective (Q f).turn
  (Q f).L.toLinearMap (Q f).L.injective (Q f).map_chord ω aW
  (fun i=>by by_contra hi;exact (a1 i i hi).ne rfl) h ?_ aq
 ·obtain ⟨x,y,ek⟩:=ar
  exact ek (hz x y)
 ·intro a b c d ft fE mf al
  by_contra ie;have qy (i j:Fw (Q f).m) (a2:ω ((Q f).indexOrder i) ((Q f).indexOrder j)≠0):
    p9 (A f) i j:=(p98 V af (fun f=>(Q f).cyc)
   A (fun f=>(Q f).size) (fun f=>(Q f).boundary) f i j).mp (a1 _ _ a2)
  exact p65 (A f) ft fE mf
   ((p21 _ (ft.trans fE)).mp (qy a b al))
   ((p21 _ (fE.trans mf)).mp (qy c d ie))
private lemma p127 {V:M (E 3)} {f:p3 V}
  (Q:p17 f) (T:M V)
  (a b c:Fw Q.m) (al:a<b) (cj:b<c)
  (ha:(Q.cyc a).val∈T) (hb:(Q.cyc b).val∈T) (hc:(Q.cyc c).val∈T)
  (i:Fw Q.m):(Q.cyc i).val.val∈H2 O (Fc '' (T:R V)):=by
 let P:=H2 O (Fc '' (T:R V));have hA:(Q.cyc a).val.val∈P:=HR O _ ⟨_,ha,rfl⟩;have hB:(Q.cyc b).val.val∈P:=HR O _ ⟨_,hb,rfl⟩;have hC:(Q.cyc c).val.val∈P:=HR O _ ⟨_,hc,rfl⟩;have C6:(Q.cyc b).val.val-(Q.cyc a).val.val∈P.direction:=
  I3 hB hA
 have z4:(Q.cyc c).val.val-(Q.cyc a).val.val∈P.direction:=
  I3 hC hA
 have nc:(Q.cyc i).val.val-(Q.cyc a).val.val∈P.direction:=by
  rw [←Q.map_chord a i,cramer_two (w:=Q.q i-Q.q a) (FR (Q.turn a b c al cj)),
   Ge,FC,FC,Q.map_chord a b,Q.map_chord a c]
  exact P.direction.add_mem (P.direction.smul_mem _ C6) (P.direction.smul_mem _ z4)
 simpa [Ic] using Is nc hA
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private def p55 (V:M (E 3)) (G:Gl V):Prop:=
 ∃ (Q:∀ f:p3 V,p17 f) (A:∀ f,M (Fw (Q f).m))
  (o:∀ f,Fw (Q f).m),(∀ f,(o f).val=0)∧(∀ f,o f∈A f)∧
  G=p22 V (fun f=>(Q f).cyc) A
private lemma p207 (V:M (E 3))
  (h0:(0:E 3)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (G:Gl V) (ω:V ->V ->O) (hG:p55 V G)
  (aW:∀ v w,ω v w=ω w v) (aq:∀ v,∑w,ω v w•(w.val-v.val)=0)
  (a1:∀ v w,ω v w≠0 ->G.Adj v w) (ar:∃ v w,ω v w≠0):
  ∃ (G':Gl V) (ct:V ->V ->O),p55 V G'∧
   (∀ v w,ct v w=ct w v)∧(∀ v,∑w,ct v w•(w.val-v.val)=0)∧
   (∀ v w,ct v w≠0 ->G'.Adj v w)∧(∃ v w,ct v w≠0)∧
   (p14 ct).card<(p14 ω).card:=by
 classical
 obtain ⟨Q,A,o,ho,fO,rfl⟩:=hG;let G:=p22 V (fun f=>(Q f).cyc) A
 obtain ⟨v,f,co,hv,hf⟩:=p206 h0 af Q A o ho fO
  ω ar aW aq a1
 let F:=p38 f;let T:=(F∩p14 ω).erase v;have zx (w:V) (hw:ω v w≠0):v∈F∧w∈F:=
  ⟨p45.mpr hv,p45.mpr (hf w hw)⟩
 obtain ⟨hTcard,hTF,hvT,i1,aY⟩:=p125 Fc F ω v aW aq
  (by by_contra h;exact (a1 v v h).ne rfl) zx co
 obtain ⟨w,hw⟩:=M.card_pos.mp (show 0<((E4:M V).filter
  fun w=>ω v w≠0).card by omega)
 have zy:=(ES.mp hw).2;obtain ⟨x,y,ek,ei⟩:=p208 af Q A f ω ar aW aq a1;change 3<=T.card at hTcard;obtain ⟨s,hs⟩:=M.card_pos.mp (by omega:0<T.card)
 let fS (g:p3 V):Fw (Q g).m:=
  if h:g=f then h ▸ (Q f).indexOrder.symm ⟨s,hTF hs⟩ else ⟨0,by have:=(Q g).size;omega⟩
 let Q' (g:p3 V):=(Q g).rotate (fS g);let o' (g:p3 V):Fw (Q' g).m:=⟨0,by have:=(Q' g).size;omega⟩
 let B:M (Fw (Q' f).m):=E4.filter fun i=>((Q' f).cyc i).val∈T
 have hB (i:Fw (Q' f).m):i∈B↔((Q' f).cyc i).val∈T:=by
  simp [B]
 have C7:o' f∈B:=by
  apply (hB _).mpr;letI:NeZero (Q f).m:=⟨by have:=(Q f).size;omega⟩
  have hz:((Q' f).cyc (o' f)).val=s:=by
   change ((Q f).indexOrder (0+fS f)).val=s;rw [Hx];simp [fS]
  rwa [hz]
 let A' (g:p3 V):M (Fw (Q' g).m):=
  if h:g=f then h ▸ B else A g
 have vM:A' f=B:=by simp [A']
 have Bw (g:p3 V):o' g∈A' g:=by
  by_cases h:g=f
  ·subst g
   rwa [vM]
  ·have he:o' g=o g:=HI (ho g).symm
   rw [show A' g=A g from dif_neg h,he];exact fO g
 let G':=p22 V (fun f=>(Q' f).cyc) A'
 have fc (i j:V) (a2:¬(i∈F∧j∈F)) (dC:G.Adj i j):G'.Adj i j:=by
  apply p203 V (fun g=>(Q g).cyc) (fun g=>(Q' g).cyc)
   A A' f ?_ (fun g hg=>dif_neg hg) _ dC
  ·intro g hg
   letI:NeZero (Q g).m:=⟨by have:=(Q g).size;omega⟩
   ext a:1;let b:Fw (Q g).m:=a;change (Q g).cyc (b+fS g)=(Q g).cyc b;have h:fS g=0:=by simp [fS,hg]
   rw [h,GZ]
  ·exact fun h=>a2 ⟨p45.mpr h.1,p45.mpr h.2⟩
 let k:Fw B.card≃B:=(B.orderIsoOfFin rfl).toEquiv;let e:B≃T:=Gh (fun a=>⟨((Q' f).cyc a.val).val,(hB _).mp a.property⟩) (by
  refine ⟨fun a b h=>EW ((Q' f).cyc.injective (EW (E8 (fun u:T=>u.val) h))), ?_⟩
  intro u;let i:=(Q' f).cyc.symm ⟨u.val,p45.mp (hTF u.property)⟩;have hi:((Q' f).cyc i).val=u.val:=E8 Fc ((Q' f).cyc.apply_symm_apply _);exact ⟨⟨i,(hB i).mpr (hi.symm ▸ u.property)⟩,EW hi⟩)
 let cyc:=k.trans e;let q (i:Fw B.card):=(Q' f).q (k i).val;have cT:StrictMono (fun i:Fw B.card=>(k i).val):=B.orderEmbOfFin rfl |>.strictMono
 have yW:3<=B.card:=by
  have he:=JB e;simp only [II] at he;omega
 let first:Fw B.card:=⟨0,by omega⟩
 have dP (a:Fw B.card):a=first↔a.val=0:=Fw.ext_iff
 have ud (a b:Fw B.card) (al:a≠b)
   (h:a=first∨b=first∨a.val+1=b.val∨b.val+1=a.val):
   G'.Adj (cyc a) (cyc b):=by
  have ha (a b:Fw B.card) (al:a<b) (he:a.val=0∨a.val+1=b.val):
    G'.Adj (cyc a) (cyc b):=by
   refine ⟨f,(k a).val,(k b).val,FI ?_,rfl,rfl⟩;rw [vM];exact p104 B rfl (o' f) rfl C7 a b al he
  simp only [dP] at h;rcases HN al with al | gL
  ·apply ha a b al
   rcases h with h | h | h | h<;>(try subst first)<;>omega
  ·apply (G'.adj_symm (ha b a gL ?_))
   rcases h with h | h | h | h<;>(try subst first)<;>omega
 have dD (i:V) (hi:i∈F) (_:i∉T):
   i.val∈H2 O (Fc '' (T:R V)):=by
  let i':=(Q' f).indexOrder.symm ⟨i,hi⟩;let a:Fw B.card:=⟨0,by omega⟩
  let b:Fw B.card:=⟨1,by omega⟩
  let c:Fw B.card:=⟨2,by omega⟩
  have ht:=p127 (Q' f) T (k a).val (k b).val (k c).val
   (cT (show a.val<b.val from by change 0<1;omega))
   (cT (show b.val<c.val from by change 1<2;omega))
   ((hB _).mp (k a).property) ((hB _).mp (k b).property) ((hB _).mp (k c).property) i'
  change ((Q' f).indexOrder i').val.val∈_ at ht;simpa [i'] using ht
 obtain ⟨ct,hsym',j7,hxy',a3,_,hsupp'⟩:=
  p178 T F hTF cyc Fc q (Q' f).L.toLinearMap
   (fun i j=>(Q' f).map_chord (k i).val (k j).val) first rfl
   ((Q' f).injective.comp cT.injective)
   (fun a b c al cj=>(Q' f).turn _ _ _ (cT al) (cT cj))
   G G' fc ud ω v x y aW aq a1 zx ⟨w,zy⟩ hvT i1 aY dD ek ei
 exact ⟨G',ct,⟨Q',A',o',fun _=>rfl,Bw,rfl⟩,hsym',j7,hsupp',⟨x,y,hxy'⟩,a3⟩
end OMA.P_opg_cube_simplex_conjecture_R1_H1
namespace OMA.P_opg_cube_simplex_conjecture_R1_H1
open OMA.S_opg_cube_simplex_conjecture
private lemma p20 (V:M (E 3))
  (h0:(0:E 3)∈Fq (U O (W V)))
  (af:EU O (U O (W V))=(V:R (E 3)))
  (az:{F:R (E 3)//F.Nonempty∧E5 O (U O (W V)) F∧
   X F=2} ->V)
  (bx:∀ F,(az F).val∈F.val):
  ∀ u:V ->E 3,IsFlex Fc (L8 V az) u ->IsRigidMotion Fc u:=by
 classical
 let Q (f:p3 V):=p111 V h0 af f;let aw (f:p3 V):{F:R (E 3)//F.Nonempty∧E5 O (U O (W V)) F∧X F=2}:=
  ⟨f.val.val,f.val.property.1,f.val.property.2,f.property⟩
 let ap (f:p3 V):=az (aw f);let k (f:p3 V):=(Q f).cyc.symm ⟨ap f,bx (aw f)⟩;let Q' (f:p3 V):=(Q f).rotate (k f);let A (f:p3 V):M (Fw (Q' f).m):=E4;let o (f:p3 V):Fw (Q' f).m:=⟨0,by have:=(Q' f).size;omega⟩
 have hz (f:p3 V) (a:Fw (Q' f).m):
   a.val=0↔((Q' f).cyc a).val=ap f:=by
  letI:NeZero (Q f).m:=⟨by have:=(Q f).size;omega⟩
  let b:Fw (Q f).m:=a;change b.val=0↔((Q f).cyc (b+k f)).val=ap f;have ha:(Q f).cyc (k f)=⟨ap f,bx (aw f)⟩:=(Q f).cyc.apply_symm_apply _;have r9:((Q f).cyc (k f)).val=ap f:=
   E8 (fun w:{w:V//w.val∈f.val.val}=>w.val) ha
  constructor
  ·intro h
   have he:b=0:=HI h
   calc
    ((Q f).cyc (b+k f)).val=((Q f).cyc (k f)).val:=by rw [he,Hx]
    _=ap f:=r9
  ·intro h
   have he:b+k f=k f:=(Q f).cyc.injective (EW (h.trans r9.symm));exact E8 I4 (KY (he.trans (Hx _).symm))
 obtain ⟨fc,_,_,_⟩:=p97 V h0 af (fun f=>(Q' f).cyc)
  (fun f=>(Q' f).size) A (fun f=>(Q' f).boundary) (p86 af Q')
 have uk:=p204 V (fun f=>(Q' f).cyc) az hz
  (fun f=>(Q' f).boundary) fc
 have Aq:p55 V (L8 V az):=
  ⟨Q',A,o,fun _=>rfl,fun _=>EY _,uk.symm⟩
 exact p134 V h0 af az bx
  (fun ω hs he kq=>p195 Fc (p55 V)
   (p207 V h0 af) (L8 V az) ω Aq hs he kq)
end OMA.P_opg_cube_simplex_conjecture_R1_H1
theorem OMA.solution : OMA.R_opg_cube_simplex_conjecture_R1.H1 :=
 cube_simplex_H1_of_fan_rigidity OMA.P_opg_cube_simplex_conjecture_R1_H1.p20
