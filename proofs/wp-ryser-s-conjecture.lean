import OMAStatements.S_wp_ryser_s_conjecture
-- Problem: Ryser's conjecture
-- Upstream: https://en.wikipedia.org/wiki/Ryser's_conjecture
-- Credit: @gearashi
-- Source: https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/Combinatorics/Ryser (Apache-2.0)
-- Changes: ported to Lean 4.33.1, unused declarations dropped, proofs and names shortened, the last theorem is new.
open Classical renaming choice→VZ,choose_spec→ı,decEq→VY,propDecidable→Ŵ
open Equiv renaming apply_symm_apply→yS,embeddingCongr→H2,ofBijective→Ji,piEquivPiSubtypeProd→bB,refl→Fa,sum_comp→L2,swap→QB,symm_apply_apply→aM
open Equiv.Perm renaming exists_extending_pair→TG
open Fact renaming out→TF
open False renaming elim→E'
open Filter renaming Tendsto→ϧ,atTop→ϖ,eventually_atTop→cM,eventually_ge_atTop→Ŷ,eventually_gt_atTop→Dz,tendsto_pow_atTop→Op
open Filter.Eventually renaming of_forall→z5
open Fin renaming cons→b0,elim0→TE
open FiniteField renaming card→GZ
open Finset renaming Icc→Oo,Ico→EN,add_mem_add→dL,card_biUnion_le→ř,card_biUnion→H0,card_bij→DO,card_disjSum→HZ,card_empty→bg,card_eq_sum_card_fiberwise→fP,card_eq_sum_ones→F7,card_eq_zero→AQ,card_erase_add_one→E_,card_erase_lt_of_mem→s6,card_erase_of_mem→ gH,card_filter_add_card_filter_not→z4,card_filter_le→GY,card_filter→ni,card_image_le→aA,card_image_of_injOn→ua,card_image_of_injective→Đ,card_insert_le→yV,card_insert_of_notMem→sh,card_le_card_of_injOn→ŀ,card_le_card_of_injective→ oQ,card_le_card_sdiff_add_card→BB,card_le_card→ã,card_le_one→cA,card_le_two→Ih,card_neg→DN,card_nsmul_le_sum→wc,card_pos→eB,card_product→bY,card_range→wa,card_sdiff_add_card_eq_card→cz,card_sdiff_add_card_inter→ gh,card_sigma→I1,card_singleton→GX,card_union_le→Χ,card_union_of_disjoint→iY,card_univ→Ğ,card→ ro,coe_empty→Jh,coe_insert→I0,disjoint_left→ų,disjoint_union_left→EM,disjoint_union_right→s5,empty_subset→s0,eq_empty_iff_forall_notMem→nK,eq_univ_iff_forall→E9,erase_subset→HY,exists_le_of_sum_le→EL,exists_max_image→xa,exists_subset_card_eq→sg,filter_congr_decidable→Φ,filter_image→sZ,filter_subset_filter→s4,filter_subset→ĭ,filter→dX,insert_empty→HX,inter_comm→Cs,inter_subset_left→Fq,mem_Icc→KO,mem_add→ϒ,mem_biUnion→Ď,mem_div→KN,mem_erase→ſ,mem_filter→Ä,mem_image_of_mem→ş,mem_image→Ø,mem_insert_of_mem→ gG,mem_insert_self→ oP,mem_insert→ŏ,mem_inter→Þ,mem_map→KM,mem_of_mem_erase→an,mem_offDiag→BA,mem_powersetCard→nH,mem_powerset→HW,mem_product→İ,mem_range→qE,mem_sdiff→Ą,mem_sigma→ii,mem_singleton→ rn,mem_smul_finset→ļ,mem_sub→aT,mem_union_left→fy,mem_union_right→bM,mem_union→Ϟ,mem_univ→Ý,mul_sum→Ŋ,natCast_card_filter→t',notMem_empty→AP,not_nonempty_iff_eq_empty→ gg,one_lt_card→t_,prod_congr→IZ,prod_const→v',prod_le_prod→lK,product_eq_sprod→cL,range→aK,sdiff_subset→AO,single_le_sum→Hb,smul_finset_subset_smul_finset→AB,smul_mem_smul_finset→ž,sub_mem_sub→t9,sub_subset_sub→GW,subset_univ→Ig,sum_add_distrib→Ĥ,sum_boole→qD,sum_comm→Ĵ,sum_congr→ç,sum_const_nat→ rm,sum_const→ė,sum_div→KL,sum_empty→Dm,sum_eq_single→Ha,sum_filter_add_sum_filter_not→eF,sum_filter→bf,sum_insert→IY,sum_le_card_nsmul→wb,sum_le_sum_of_subset_of_nonneg→Ř,sum_le_sum→Ô,sum_mul_sq_le_sq_mul_sq→qC,sum_mul_sum→Bz,sum_mul→c7,sum_nonneg→χ,sum_product→By,sum_sub_distrib→c6,union_subset→sY,univ→Û
open Finset.Subset renaming refl→yR,trans→QA
open Fintype renaming card_coe→Ĺ,card_congr→mZ,card_embedding_eq→lm,card_fin→Ŗ,card_fun→IX,card_le_of_injective→aR,card_ne_zero→ rl,card_option→sf,card_pos_iff→zO,card_pos→ŕ,card_prod→au,card_subtype_compl→Ez,card_subtype_eq→Fp,card_subtype→kL,card_sum→IW,card→À,equivFin→ă,ofFinite→lb,prod_sum→IV,sum_prod_type→pK
open Function renaming Bijective→ms,Injective→č,Involutive→ gW,LeftInverse→fU,Surjective→ r5,comp_apply→z3,comp_def→jJ,update_of_ne→pm,update→ğ
open Function.Embedding renaming coe_injective→KK,nonempty_of_card_le→KJ,some→KI,sumMap→AA
open Function.Surjective renaming bijective_of_finite→Ky
open GaloisField renaming card→SN
open List renaming prod_cons→MH
open Module renaming finrank→kM
open MonoidHom renaming ofInjective→VX
open Nat renaming Coprime→ĵ,add_comm→HV,add_le_add_left→Cn,add_le_add_right→ gV,add_le_add→v_,add_sub_cancel→Kx,add_zero→Qz,card_Icc→Qy,card_congr→Bv,card_eq_finsetCard→jI,card_eq_fintype_card→be,card_fin→zN,card_le_card_of_injective→EK,card_sum→zM,card_units→F6,card→ę,cast_add→cK,cast_le→ś,cast_mul→Ŏ,cast_ne_zero→Ey,cast_nonneg→Ù,cast_ofNat→qx,cast_one→fs,cast_pos→ϐ,cast_pow→fr,cast_sub→jH,cast_sum→bo,cast_zero→On,ceil_lt_add_one→Jg,ceil→Ϗ,descFactorial_le_pow→nG,descFactorial_succ→HU,floor→av,le_ceil→sX,le_mul_of_pos_left→HT,le_of_lt→Qx,le_of_not_gt→L1,le_succ→IU,lt_of_not_ge→Ex,lt_succ_iff_lt_or_eq→GV,lt_succ_of_le→KH,mod_add_div→MG,mod_lt→SK,mul_assoc→Om,mul_comm→jG,mul_le_mul_left→cf,mul_le_mul_right→eA,mul_le_mul→Bu,mul_mod→Rh,mul_one→w',mul_pos→EJ,ne_of_lt→Dy,not_succ_le_self→IT,pos_of_ne_zero→Kw,pow_le_pow_right→IS,sub_le_sub_left→Jf,sub_le→F5,sub_pos_of_lt→KG,succ_le_of_lt→di,two_mul→Rg,zero_le→Bt,zero_lt_one→cJ
open Nat.Coprime renaming pow_left_bijective→SL
open Option renaming some_injective→GU,some→G'
open Option.some renaming inj→ϕ
open Or renaming inl→bz,inr→bn
open Polynomial renaming X→Je,card_le_degree_of_subset_roots→TD,eval_add→TC,eval_monomial→TB,induction_on'→TA,mem_roots→Tz,natDegree_le_iff_coeff_eq_zero→Ty
open Prod renaming fst→Ϧ,snd→dK
open Quotient renaming out_eq'→Wm
open QuotientGroup renaming eq_iff_div_mem→Qw,mk→Qv
open Real renaming add_one_le_exp→IR,exp_add→jo,exp_le_exp→eE,exp_log→Dl,exp_nat_mul→iy,exp_pos→aN,exp→Ò,log_le_log→L0,log_mul→Ol,log_pow→Dk,log→Ĉ,one_sub_inv_le_log_of_pos→DM,rpow_add→fq,rpow_le_rpow_of_exponent_le→pJ,rpow_mul_natCast→HS,rpow_mul→N4,rpow_natCast→kK,rpow_neg→Gi,rpow_nonneg→dW,rpow_one→ g4,rpow_pos_of_pos→bD,rpow_sub→N3,rpow_two→N2,rpow_zero→MF,sq_sqrt→G_,sqrt_eq_rpow→Kv,sqrt_nonneg→yd,sqrt_pos→ g3,sqrt→î,tendsto_log_atTop→pI
open Set renaming InjOn→Bx,injOn_empty→ME,injOn_insert→LZ,range→G9
open Subfield renaming mem_top→Wl
open Subgroup renaming card_eq_card_quotient_mul_card_subgroup→Wk
open Subsingleton renaming elim→z2
open Subtype renaming val_injective→jF,val→nh
open Sum renaming inl→ó,inr→ä
open Sum.inl renaming inj→ rk
open Sum.inr renaming inj→vh
open Units renaming mk0→AN
open ZMod renaming card→GT
open _root_ renaming AddCommGroup→V0,DecidableEq→É,DecidablePred→ln,Decidable→QC,Disjoint→c_,Fact→Kz,False→DP,Field→ē,Filter→H1,Finset→Á,Fintype→Ö,Fin→õ,Nat→SM,Nonempty→Ć,Polynomial→N5,Set→VW,Subfield→la,ZMod→Az,abs_le→zL,add_assoc→Jd,add_comm→E8,add_le_add_right→F4,add_le_add→Ž,add_neg_cancel→SJ,add_nonneg→HR,add_right_cancel→Qu,add_sub_assoc→IQ,add_zero→C',and_assoc→Jc,and_comm→LY,and_left_comm→IP,congrArg→ô,dif_pos→Ok,div_div_div_cancel_right₀→w_,div_eq_mul_inv→aJ,div_le_div_of_nonneg_left→nJ,div_le_div_of_nonneg_right→Ę,div_le_div₀→t8,div_le_iff₀→ϓ,div_left_inj'→IN,div_lt_iff₀→zK,div_mul_cancel₀→E7,div_ne_zero→Wj,div_nonneg→c5,div_pos→kJ,eq_comm→Oj,eq_sub_iff_add_eq→E6,eventually_lt_nhds→N1,gt_mem_nhds→LX,if_neg→ gu,if_pos→v9,inferInstance→DL,inv_div→VV,inv_ne_zero→mY,inv_nonneg→HQ,le_add_of_nonneg_right→Ku,le_div_iff₀→bX,le_max_left→u2,le_max_right→Bs,le_mul_of_one_le_right→Kt,le_of_eq→Ay,le_of_lt→LW,le_of_mul_le_mul_left→KF,le_of_not_gt→ r4,le_refl→G8,le_rfl→x1,le_trans→mX,lt_of_le_of_lt→SI,lt_of_lt_of_le→Ă,lt_of_not_ge→a4,lt_trans→E5,map_add→VU,map_zero→HP,min_eq_left→Wi,min_eq_right→VT,mul_add→G7,mul_assoc→a1,mul_comm→c9,mul_div_assoc→zJ,mul_div_cancel₀→Oi,mul_inv_cancel₀→Oh,mul_le_mul_iff_left₀→kI,mul_le_mul_iff_right₀→Jb,mul_le_mul_of_nonneg_left→Í,mul_le_mul_of_nonneg_right→Î,mul_le_mul→qw,mul_left_cancel₀→x0,mul_left_comm→DK,mul_lt_mul_iff_left₀→Ks,mul_lt_mul_iff_right₀→Ja,mul_lt_mul_of_pos_right→jE,mul_ne_zero→Wh,mul_nonneg→ą,mul_one_div→Wg,mul_one→kH,mul_pos→bm,mul_pow→w9,mul_right_inj'→C_,mul_sub→Kr,ne_of_gt→ef,neg_neg→Og,neg_sub→VS,not_false_eq_true→yU,not_le_of_gt→Kq,not_lt_of_ge→E4,nsmul_eq_mul→ĥ,one_div→Of,one_le_pow₀→IM,one_le_two→N0,one_mul→jn,one_ne_zero→u1,one_nsmul→Qt,pow_le_pow_left₀→ď,pow_le_pow_of_le_one→u0,pow_le_pow_right₀→cx,pow_mul→Dj,pow_nonneg→ϯ,pow_one→E3,pow_pos→ gF,pow_succ→C9,pow_two→ gE,pow_zero→SH,propext→w8,sq_le_sq₀→Wf,sq_nonneg→ť,squeeze_zero'→IL,sub_add_cancel→xZ,sub_eq_add_neg→ r3,sub_eq_iff_eq_add→Oe,sub_eq_zero→uZ,sub_le_self→We,sub_le_sub_left→Rf,sub_le_sub_right→Ax,sub_ne_zero→mW,sub_nonneg→Br,sub_pos→Od,sub_self→Aw,tendsto_natCast_atTop_atTop→Ϣ,tendsto_order→DJ,tendsto_pow_atTop_nhds_zero_of_lt_one→Di,tendsto_rpow_atTop→qv,tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero→jD,tendsto_rpow_neg_atTop→Bq,true_and→Ϯ,two_mul→Dh,two_nsmul→Qs,zero_add→E2,zero_div→SG,zero_lt_one→cy,zero_lt_two→LV
noncomputable section
namespace VR
abbrev Ë(F:Type*):=F×F
abbrev Õ(F:Type*):=Option F
abbrev Æ(F:Type*):=Õ F×F
abbrev Ç(F:Type*):=Ë F⊕Õ F
abbrev å(F:Type*):=Option (Æ F)
variable{F:Type*}[ē F]
def Ì:Õ F→Ë F→F|none,p=>p.1|some a,p=>p.2-a*p.1
def Å(p:Ë F)(l:Æ F):Prop:=Ì l.1 p=l.2
instance[É F](p:Ë F)(l:Æ F):QC (Å p l):=inferInstanceAs(QC (Ì l.1 p=l.2))
def į(d:Õ F)(p:Ë F):Æ F:=(d,Ì d p)
@[simp]theorem I3(p:Ë F):Ì none p=p.1:=rfl
@[simp]theorem I2(a:F)(p:Ë F):Ì (some a) p=p.2-a*p.1:=rfl
@[simp]theorem y8(p:Ë F):Ì (some 0) p=p.2:=by simp[Ì]
@[simp]theorem KS(p:Ë F)(d:Õ F)(b:F):Å p (d,b)↔Ì d p=b:=Iff.rfl
@[simp]theorem yz(d:Õ F)(p:Ë F):(į d p).1=d:=rfl
@[simp]theorem Hi(d:Õ F)(p:Ë F):(į d p).2=Ì d p:=rfl
@[simp]theorem fw(d:Õ F)(p:Ë F):Å p (į d p):=rfl
@[simp]theorem EF(d:Õ F)(p q:Ë F):Å p (į d q)↔Ì d p=Ì d q:=Iff.rfl
theorem eL{p:Ë F}{l:Æ F}(h:Å p l):l=į l.1 p:=by
 apply Prod.ext;·rfl
 ·exact h.symm
theorem tj(d:Õ F)(p q:Ë F):Ì d (p.1+q.1,p.2+q.2)=Ì d p+Ì d q:=by cases d with|none=>rfl|some slope=>simp only[Ì];ring
theorem y7(d:Õ F)(p q:Ë F):Ì d (p.1-q.1,p.2-q.2)=Ì d p-Ì d q:=by cases d with|none=>rfl|some slope=>simp only[Ì];ring
def Â:Ç F→å F→Prop|ó p,some l=>Å p l|ä d,some l=>d=l.1|ó _,none=>DP|ä _,none=>True
instance[É F](p:Ç F)(l:å F):QC (Â p l):=by cases p<;>cases l<;>simp only[Â]<;>infer_instance
@[simp]theorem ϩ(p:Ë F)(l:Æ F):Â (ó p) (some l)↔Å p l:=Iff.rfl
@[simp]theorem lS(d:Õ F)(l:Æ F):Â (ä d) (some l)↔d=l.1:=Iff.rfl
@[simp]theorem AE(p:Ë F):¬Â (ó p) (none:å F):=not_false
@[simp]theorem zP(d:Õ F):Â (ä d) (none:å F):=trivial
section
variable[Ö F][É F]
def Ñ(l:Æ F):Á (Ë F):=Û.filter fun p=>Å p l
def û(p:Ç F):Á (Æ F):=Û.filter fun l=>Â p (some l)
def d6(l:å F):Á (Ç F):=Û.filter fun p=>Â p l
def g7(p:Ç F):Á (å F):=Û.filter fun l=>Â p l
@[simp]theorem Ė(p:Ë F)(l:Æ F):p∈Ñ l↔Å p l:=by simp only[Ñ,Ä,Ý,Ϯ]
@[simp]theorem Ű(p:Ç F)(l:Æ F):l∈û p↔Â p (some l):=by simp only[û,Ä,Ý,Ϯ]
@[simp]theorem ES(p:Ç F)(l:å F):p∈d6 l↔Â p l:=by simp only[d6,Ä,Ý,Ϯ]
@[simp]theorem Gr(p:Ç F)(l:å F):l∈g7 p↔Â p l:=by simp only[g7,Ä,Ý,Ϯ]
end
namespace ċ
structure Data(F:Type*)[ē F](n:ℕ)where
 W:õ n→Á (Ë F)
 bP:õ n→Á (Õ F)
abbrev ñ(n K:ℕ):=õ n×õ K
abbrev dh(F:Type*)(n K:ℕ):=ñ n K→Ë F
variable{F:Type*}[ē F][í:É F]{n K:ℕ}
def dt(Ê:Data F n)(i j:õ n)(b b':Ë F):Prop:=∃u∈Ê.W i,∃v∈Ê.W j,∃d∈Ê.bP i∪Ê.bP j,Ì d ((b+u)-(b'+v))=0
theorem eg(d:Õ F)(p q:Ë F):Ì d (p-q)=Ì d p-Ì d q:=let _:=í;by exact y7 d p q
theorem jP(d:Õ F)(p q:Ë F):Ì d (p+q)=Ì d p+Ì d q:=let _:=í;by exact tj d p q
theorem oJ(Ê:Data F n)(i j:õ n)(b b':Ë F):dt Ê i j b b'↔∃u∈Ê.W i,∃v∈Ê.W j,∃d∈Ê.bP i∪Ê.bP j,Ì d b=Ì d b'+Ì d (v-u):=by
 unfold dt;constructor;·rintro⟨u,hu,v,hv,d,hd,h⟩;refine⟨u,hu,v,hv,d,hd,?_⟩;rw[eg,jP,jP]at h;rw[eg,←IQ];exact E6.mpr (uZ.mp h)
 ·rintro⟨u,hu,v,hv,d,hd,h⟩;refine⟨u,hu,v,hv,d,hd,?_⟩;rw[eg,←IQ]at h;rw[eg,jP,jP];exact uZ.mpr (E6.mp h)
theorem dt.symm{Ê:Data F n}{i j:õ n}{b b':Ë F}(h:dt Ê i j b b'):dt Ê j i b' b:=by
 rcases h with⟨u,hu,v,hv,d,hd,dr⟩;refine⟨v,hv,u,hu,d,?_,?_⟩;·simpa only[Finset.union_comm]using hd
 ·rw[eg]at dr⊢;exact uZ.mpr (uZ.mp dr).symm
def Ş(Ê:Data F n)(ì:dh F n K):Prop:=∃Ĳ:õ n→õ K,∀i j,i≠j→¬dt Ê i j (ì (i,Ĳ i)) (ì (j,Ĳ j))
def ϑ(Ê:Data F n)(T:Á (ñ n K))(ì:dh F n K)(i:õ n)(b:Ë F):Prop:=∀e∈T,¬dt Ê i e.1 b (ì e)
@[simp]theorem Kn(Ê:Data F n)(ì:dh F n K)(i:õ n)(b:Ë F):ϑ Ê ∅ ì i b:=by simp[ϑ]
theorem tS(Ê:Data F n)(T:Á (ñ n K))(ì qQ:dh F n K)(h:∀e∈T,ì e=qQ e)(i:õ n)(b:Ë F):ϑ Ê T ì i b↔ϑ Ê T qQ i b:=by
 unfold ϑ;constructor<;>intro hb e he;·simpa only[h e he]using hb e he
 ·simpa only[h e he]using hb e he
section
variable[Ö F]
def Bounded(D:ℕ)(Ê:Data F n):Prop:=n≤D*À F∧(∀i,(Ê.W i).card≤D)∧(∀i,(Ê.bP i).card≤D)∧∀d,(Û.filter fun i=>d∈Ê.bP i).card≤D
noncomputable def ab(Ê:Data F n)(T:Á (ñ n K))(ì:dh F n K)(i:õ n):Á (Ë F):=by classical exact Û.filter (ϑ Ê T ì i)
@[simp]theorem mj(Ê:Data F n)(T:Á (ñ n K))(ì:dh F n K)(i:õ n)(b:Ë F):b∈ab Ê T ì i↔ϑ Ê T ì i b:=by classical simp only[ab,Ä,Ý,Ϯ]
@[simp]theorem Cc(Ê:Data F n)(ì:dh F n K)(i:õ n):ab Ê ∅ ì i=Û:=by classical ext b;simp
noncomputable def Ι(Ê:Data F n)(I:Á (õ n))(T:Á (ñ n K))(ì:dh F n K):ℕ:=∑i∈I,(ab Ê T ì i).card
def cl(T:Á (ñ n K))(i:õ n):ℕ:=(T.filter fun e=>e.1=i).card
end
end ċ
structure ð(F:Type*)[ē F]where
 points:Ç F≃Ç F
 lines:å F≃å F
 ah:∀p l,Â (points p) (lines l)↔Â p l
namespace ð
variable{F:Type*}[ē F]
def refl(F:Type*)[ē F]:ð F where points:=Fa _;lines:=Fa _;ah _ _:=Iff.rfl
def trans(T U:ð F):ð F where points:=T.points.trans U.points;lines:=T.lines.trans U.lines;ah p l:=(U.ah (T.points p) (T.lines l)).trans (T.ah p l)
@[simp]theorem L3(p:Ç F):(refl F).points p=p:=rfl
@[simp]theorem MM(l:å F):(refl F).lines l=l:=rfl
@[simp]theorem nP(T U:ð F)(p:Ç F):(T.trans U).points p=U.points (T.points p):=rfl
@[simp]theorem Gj(T U:ð F)(l:å F):(T.trans U).lines l=U.lines (T.lines l):=rfl
def symm(T:ð F):ð F where points:=T.points.symm;lines:=T.lines.symm;ah p l:=by simpa using(T.ah (T.points.symm p) (T.lines.symm l)).symm
end ð
theorem nw{P I J:Type*}[É P][É I][É J](left:P→I)(right:P→J)(D h:ℕ)(S:Á P)(hX:∀i,(S.filter fun x=>left x=i).card≤D)(cu:∀j,(S.filter fun x=>right x=j).card≤D)(Į:2*D*h<S.card):∃T:Á P,T⊆S∧T.card=h∧Bx left (T:VW P)∧Bx right (T:VW P):=by
 classical
  induction h generalizing S with
  |zero=>
   refine⟨∅,s0 S,by simp,?_,?_⟩;·simpa only[Jh]using ME left
   ·simpa only[Jh]using ME right
  |succ h ih=>
   obtain⟨x,hx⟩:=eB.mp (SI (Bt _) Į);let B:=(S.filter fun y=>left y=left x)∪(S.filter fun y=>right y=right x);let U:=S\B;have Sp:U⊆S:=AO;have hB:B.card≤2*D:=by
    calc B.card≤(S.filter fun y=>left y=left x).card+(S.filter fun y=>right y=right x).card:=Χ _ _
    _≤D+D:=v_ (hX (left x)) (cu (right x))
    _=2*D:=(Rg D).symm
   have LD:2*D*h<U.card:=by
    have ŭ:S.card≤U.card+B.card:=BB;have zY:2*D*h+2*D<S.card:=by simpa only[Nat.mul_succ]using Į
    have qc:2*D*h+2*D<U.card+2*D:=zY.trans_le (ŭ.trans (Cn hB U.card));exact Nat.add_lt_add_iff_right.mp qc
   have NJ:∀i,(U.filter fun y=>left y=i).card≤D:=by intro i;exact(ã (s4 (fun y=>left y=i) Sp)).trans (hX i)
   have LC:∀j,(U.filter fun y=>right y=j).card≤D:=by intro j;exact(ã (s4 (fun y=>right y=j) Sp)).trans (cu j)
   obtain⟨T,LF,ġ,Ss,Sr⟩:=ih U NJ LC LD;have fe(y:P)(hy:y∈T):left y≠left x∧right y≠right x:=by
    have N6:=Ą.mp (LF hy);constructor;·intro dr;exact N6.2 (Ϟ.mpr (bz (Ä.mpr ⟨N6.1,dr⟩)))
    ·intro dr;exact N6.2 (Ϟ.mpr (bn (Ä.mpr ⟨N6.1,dr⟩)))
   have Ma:x∉T:=fun Ma=>(fe x Ma).1 rfl;refine⟨insert x T,?_,?_,?_,?_⟩
   ·intro y hy;rcases ŏ.mp hy with rfl|hy;·exact hx
    ·exact Sp (LF hy)
   ·rw[sh Ma,ġ]
   ·rw[I0];refine(LZ Ma).2 ⟨Ss,?_⟩;rintro⟨y,hy,dr⟩;exact(fe y hy).1 dr
   ·rw[I0];refine(LZ Ma).2 ⟨Sr,?_⟩;rintro⟨y,hy,dr⟩;exact(fe y hy).2 dr
theorem fC{P I J:Type*}[É P][É I][É J](S:Á P)(left:P→I)(right:P→J)(D h:ℕ)(hX:∀i,(S.filter fun x=>left x=i).card≤D)(cu:∀j,(S.filter fun x=>right x=j).card≤D)(Į:2*D*h<S.card):∃e:õ h↪↥S,č (fun k=>left (e k).val)∧č (fun k=>right (e k).val):=by
 classical
  obtain⟨T,Sq,ġ,Ss,Sr⟩:=nw left right D h S hX cu Į;let q:õ h≃↥T:=(Finset.equivFinOfCardEq (s:=T) ġ).symm;let e:õ h↪↥S:={toFun:=fun k=>⟨(q k).val,Sq (q k).property⟩,inj':=by intro i j nI;apply q.injective;apply Subtype.ext;exact ô (fun x:↥S=>x.val) nI};refine⟨e,?_,?_⟩;·intro i j nI;apply q.injective;apply Subtype.ext;change left (q i).val=left (q j).val at nI;exact Ss (q i).property (q j).property nI
  ·intro i j nI;apply q.injective;apply Subtype.ext;change right (q i).val=right (q j).val at nI;exact Sr (q i).property (q j).property nI
abbrev eb(p n:ℕ)[Kz p.Prime]:=GaloisField p n
noncomputable instance Ge(p n:ℕ)[Kz p.Prime]:Ö (eb p n):=lb _
theorem sb(p n:ℕ)[Kz p.Prime](hn:n≠0):À (eb p n)=p^n:=by simpa only[be]using SN p n hn
noncomputable def zc(p n:ℕ)[Kz p.Prime]:Az p→+*eb p n:=algebraMap _ _
abbrev mV(V:Type*):=Á (Á V)
variable{V:Type*}[É V]
def g2(H:mV V)(C:Á V):Prop:=∀e∈H,∃v∈C,v∈e
def k9(H:mV V):Prop:=∀e∈H,∀f∈H,e≠f→(e∩f).Nonempty
def fp{I:Type*}(wz:V→I)(H:mV V):Prop:=∀e∈H,∀i:I,∃! v:V,v∈e∧wz v=i
def fT(r:ℕ)(H:mV V):Prop:=∃wz:V→õ r,fp wz H
section
variable{F:Type*}[ē F]
theorem ϛ{d e:Õ F}{p q:Ë F}(J6:d≠e)(hd:Ì d p=Ì d q)(he:Ì e p=Ì e q):p=q:=by
 rcases p with⟨x,y⟩;rcases q with⟨z,w⟩;cases d with
 |none=>
  cases e with
  |none=>grind
  |some b=>simp_all
 |some a=>
  cases e with
  |none=>simp_all
  |some b=>have tO:=fun h=>J6 (ô G' h);change y-a*x=w-a*z at hd;change y-b*x=w-b*z at he;grind
theorem ŝ{l m:Æ F}{p:Ë F}(V6:l.1=m.1)(Ao:Å p l)(A7:Å p m):l=m:=by aesop
theorem g_{p q:Ë F}{l m:Æ F}(vP:p≠q)(Ao:Å p l)(CR:Å q l)(A7:Å p m)(DE:Å q m):l=m:=by
 by_cases f6:l.1=m.1;·aesop
 ·exact(vP (ϛ f6 (Ao.trans CR.symm) (A7.trans DE.symm))).elim
theorem Ļ{l m:Æ F}{p q:Ë F}(Cq:l≠m)(Ao:Å p l)(A7:Å p m)(CR:Å q l)(DE:Å q m):p=q:=by by_contra vP;exact Cq (g_ vP Ao CR A7 DE)
theorem ο(l m:Æ F)(f6:l.1≠m.1):∃! p:Ë F,Å p l∧Å p m:=by
 have B4:∃p:Ë F,Å p l∧Å p m:=by
  rcases l with⟨d,b⟩;rcases m with⟨e,c⟩;cases d with
  |none=>
   cases e with
   |none=>grind
   |some a=>refine⟨(b,c+a*b),?_⟩;simp
  |some a=>
   cases e with
   |none=>refine⟨(c,b+a*c),?_⟩;simp
   |some a'=>let x:=(c-b)/(a-a');refine⟨(x,b+a*x),?_⟩;change(b+a*x)-a*x=b∧(b+a*x)-a'*x=c;grind
 obtain⟨p,hp⟩:=B4;refine⟨p,hp,?_⟩;intro q hq;exact ϛ f6 (hq.1.trans hp.1.symm) (hq.2.trans hp.2.symm)
section
variable[É F]
def φ(p q:Ë F):Õ F:=if p.1=q.1 then none else some ((q.2-p.2)/(q.1-p.1))
def l1(p q:Ë F):Æ F:=į (φ p q) p
@[simp]theorem cD(p q:Ë F):Å p (l1 p q):=rfl
@[simp]theorem ϸ(p q:Ë F):Å q (l1 p q):=by
 change Ì (φ p q) q=Ì (φ p q) p;by_cases hx:p.1=q.1
 ·have hd:φ p q=none:=by unfold φ;grind
  simp_all
 ·let a:=(q.2-p.2)/(q.1-p.1);have hd:φ p q=some a:=by unfold φ;grind
  simp[hd];grind
theorem dQ{p q:Ë F}{l:Æ F}(vP:p≠q)(Ao:Å p l)(CR:Å q l):l=l1 p q:=g_ vP Ao CR (cD p q) (ϸ p q)
theorem ra{p q:Ë F}(vP:p≠q):∃! l:Æ F,Å p l∧Å q l:=by refine⟨l1 p q,⟨cD p q,ϸ p q⟩,?_⟩;intro l hl;exact dQ vP hl.1 hl.2
theorem mA{p q:Ë F}(vP:p≠q)(d:Õ F):Ì d p=Ì d q↔d=φ p q:=by
 constructor
 ·intro hd;have Ao:Å p (į d p):=rfl;have CR:Å q (į d p):=by simp_all
  have hl:=dQ vP Ao CR;have hf:=ô Ϧ hl;aesop
 ·intro hd;have hq:=ϸ p q;change Ì (φ p q) q=Ì (φ p q) p at hq;grind
end
theorem ny{p q:Ç F}(vP:p≠q):∃! l:å F,Â p l∧Â q l:=by
 classical
  cases p with
  |inl p=>
   cases q with
   |inl q=>
    have RG:p≠q:=fun h=>vP (ô ó h);obtain⟨l,hl,l2⟩:=ra RG;refine⟨some l,hl,?_⟩;intro m hm;cases m with
    |none=>exact hm.1.elim
    |some m=>exact ô some (l2 m hm)
   |inr d=>
    refine⟨some (į d p),⟨rfl,rfl⟩,?_⟩;intro m hm;cases m with
    |none=>exact hm.1.elim
    |some m=>apply ô some;exact ŝ hm.2.symm hm.1 rfl
  |inr d=>
   cases q with
   |inl q=>
    refine⟨some (į d q),⟨rfl,rfl⟩,?_⟩;intro m hm;cases m with
    |none=>exact hm.2.elim
    |some m=>apply ô some;exact ŝ hm.1.symm hm.2 rfl
   |inr e=>
    refine⟨none,⟨trivial,trivial⟩,?_⟩;intro m hm;cases m with
    |none=>rfl
    |some m=>have J6:d=e:=hm.1.trans hm.2.symm;exact(vP (ô ä J6)).elim
theorem fg{l m:å F}(Cq:l≠m):∃! p:Ç F,Â p l∧Â p m:=by
 classical
  cases l with
  |none=>cases m with|none=>exact(Cq rfl).elim|some m=>refine⟨ä m.1,⟨trivial,rfl⟩,?_⟩;intro p hp;cases p with|inl p=>exact hp.1.elim|inr d=>exact ô ä hp.2
  |some l=>
   cases m with
   |none=>refine⟨ä l.1,⟨rfl,trivial⟩,?_⟩;intro p hp;cases p with|inl p=>exact hp.2.elim|inr d=>exact ô ä hp.1
   |some m=>
    by_cases f6:l.1=m.1;·refine⟨ä l.1,⟨rfl,f6⟩,?_⟩;intro p hp;cases p with|inl p=>have dr:l=m:=ŝ f6 hp.1 hp.2;exact(Cq (ô some dr)).elim|inr d=>exact ô ä hp.1
    ·obtain⟨p,hp,l2⟩:=ο l m f6;refine⟨ó p,hp,?_⟩;intro q hq;cases q with|inl q=>exact ô ó (l2 q hq)|inr d=>exact(f6 (hq.1.symm.trans hq.2)).elim
theorem Ϻ{p q:Ç F}{l m:å F}(vP:p≠q)(Ao:Â p l)(CR:Â q l)(A7:Â p m)(DE:Â q m):l=m:=by obtain⟨k,_,l2⟩:=ny vP;exact(l2 l ⟨Ao,CR⟩).trans (l2 m ⟨A7,DE⟩).symm
theorem bv{l m:å F}{p q:Ç F}(Cq:l≠m)(Ao:Â p l)(A7:Â p m)(CR:Â q l)(DE:Â q m):p=q:=by obtain⟨x,_,l2⟩:=fg Cq;exact(l2 p ⟨Ao,A7⟩).trans (l2 q ⟨CR,DE⟩).symm
theorem cG{l m:Æ F}(Cq:l≠m):∃! p:Ç F,Â p (some l)∧Â p (some m):=by apply fg;intro h;exact Cq (ϕ h)
theorem ς{p q:Ç F}{l m:Æ F}(vP:p≠q)(Ao:Â p (some l))(CR:Â q (some l))(A7:Â p (some m))(DE:Â q (some m)):l=m:=ϕ (Ϻ vP Ao CR A7 DE)
theorem ϔ{p q:Ç F}{l:å F}(Ao:Â p l)(CR:¬Â q l):p≠q:=by intro vP;exact CR (vP▸Ao)
private def cR(u v:F):Ç F→Ç F|ó p=>ó (p.1+u,p.2+v)|ä d=>ä d
private def cB(u v:F):å F→å F|none=>none|some (none,b)=>some (none,b+u)|some (some a,b)=>some (some a,b+v-a*u)
private theorem j8(u v:F):fU (cR (-u) (-v)) (cR u v):=by rintro(⟨x,y⟩|d)<;>simp[cR]
private theorem ld(u v:F):fU (cB (-u) (-v)) (cB u v):=by intro l;cases l with|none=>rfl|some l=>rcases l with⟨d,b⟩;cases d with|none=>simp[cB]|some slope=>simp[cB];ring
def m1(u v:F):ð F where
 points:={toFun:=cR u v,invFun:=cR (-u) (-v),left_inv:=j8 u v,right_inv:=by intro p;simpa only[Og]using j8 (-u) (-v) p};lines:={toFun:=cB u v,invFun:=cB (-u) (-v),left_inv:=ld u v,right_inv:=by intro l;simpa only[Og]using ld (-u) (-v) l};ah:=by
  intro p l;change Â (cR u v p) (cB u v l)↔Â p l;cases p with
  |inl p=>
   rcases p with⟨x,y⟩;cases l with
   |none=>rfl
   |some l=>
    rcases l with⟨d,b⟩;cases d with
    |none=>simp[cR,cB,Â,Å,Ì]
    |some a=>
     change y+v-a*(x+u)=b+v-a*u↔y-a*x=b;have hX:y+v-a*(x+u)=(y-a*x)+(v-a*u):=by ring
     have cu:b+v-a*u=b+(v-a*u):=by ring
     rw[hX,cu];exact add_right_cancel_iff
  |inr d=>cases l with|none=>rfl|some l=>rcases l with⟨e,b⟩;cases e<;>rfl
@[simp]theorem wf(u v:F)(p:Ë F):(m1 u v).points (ó p)=ó (p.1+u,p.2+v):=rfl
@[simp]theorem fF(u v:F)(d:Õ F):(m1 u v).points (ä d)=ä d:=rfl
@[simp]theorem EO(u v:F):(m1 u v).lines none=none:=rfl
@[simp]theorem vj(u v b:F):(m1 u v).lines (some (none,b))=some (none,b+u):=rfl
@[simp]theorem F8(u v a b:F):(m1 u v).lines (some (some a,b))=some (some a,b+v-a*u):=rfl
private def eP(r:F):Ç F→Ç F|ó p=>ó (p.1,p.2+r*p.1)|ä none=>ä none|ä (some a)=>ä (some (a+r))
private def iB(r:F):å F→å F|none=>none|some (none,b)=>some (none,b)|some (some a,b)=>some (some (a+r),b)
private theorem nY(r:F):fU (eP (-r)) (eP r):=by intro p;cases p with|inl p=>simp[eP]|inr d=>cases d<;>simp[eP]
private theorem pt(r:F):fU (iB (-r)) (iB r):=by intro l;cases l with|none=>rfl|some l=>rcases l with⟨d,b⟩;cases d<;>simp[iB]
def BF(r:F):ð F where
 points:={toFun:=eP r,invFun:=eP (-r),left_inv:=nY r,right_inv:=by intro p;simpa only[Og]using nY (-r) p};lines:={toFun:=iB r,invFun:=iB (-r),left_inv:=pt r,right_inv:=by intro l;simpa only[Og]using pt (-r) l};ah:=by
  intro p l;change Â (eP r p) (iB r l)↔Â p l;cases p with
  |inl p=>
   rcases p with⟨x,y⟩;cases l with
   |none=>rfl
   |some l=>
    rcases l with⟨d,b⟩;cases d with
    |none=>rfl
    |some a=>
     change y+r*x-(a+r)*x=b↔y-a*x=b;have h:y+r*x-(a+r)*x=y-a*x:=by ring
     rw[h]
  |inr d=>cases l with|none=>cases d<;>rfl|some l=>rcases l with⟨e,b⟩;cases d<;>cases e<;>simp[eP,iB,Â]
@[simp]theorem G2(r:F)(p:Ë F):(BF r).points (ó p)=ó (p.1,p.2+r*p.1):=rfl
@[simp]theorem CA(r:F):(BF r).points (ä none)=ä none:=rfl
@[simp]theorem sr(r a:F):(BF r).points (ä (some a))=ä (some (a+r)):=rfl
@[simp]theorem Go(r:F):(BF r).lines none=none:=rfl
@[simp]theorem Gn(r b:F):(BF r).lines (some (none,b))=some (none,b):=rfl
@[simp]theorem BE(r a b:F):(BF r).lines (some (some a,b))=some (some (a+r),b):=rfl
private def d4(c:F):Ç F→Ç F|ó p=>ó (p.1,c*p.2)|ä none=>ä none|ä (some a)=>ä (some (c*a))
private def gl(c:F):å F→å F|none=>none|some (none,b)=>some (none,b)|some (some a,b)=>some (some (c*a),c*b)
private theorem m2(c:F)(hc:c≠0):fU (d4 c⁻¹) (d4 c):=by intro p;cases p with|inl p=>simp[d4,hc]|inr d=>cases d<;>simp[d4,hc]
private theorem n2(c:F)(hc:c≠0):fU (gl c⁻¹) (gl c):=by intro l;cases l with|none=>rfl|some l=>rcases l with⟨d,b⟩;cases d<;>simp[gl,hc]
def AS(c:F)(hc:c≠0):ð F where
 points:={toFun:=d4 c,invFun:=d4 c⁻¹,left_inv:=m2 c hc,right_inv:=by intro p;simpa only[inv_inv]using m2 c⁻¹ (mY hc) p};lines:={toFun:=gl c,invFun:=gl c⁻¹,left_inv:=n2 c hc,right_inv:=by intro l;simpa only[inv_inv]using n2 c⁻¹ (mY hc) l};ah:=by
  intro p l;change Â (d4 c p) (gl c l)↔Â p l;cases p with
  |inl p=>
   rcases p with⟨x,y⟩;cases l with
   |none=>rfl
   |some l=>
    rcases l with⟨d,b⟩;cases d with
    |none=>rfl
    |some a=>
     change c*y-(c*a)*x=c*b↔y-a*x=b;have h:c*y-(c*a)*x=c*(y-a*x):=by ring
     rw[h];exact C_ hc
  |inr d=>cases l with|none=>cases d<;>rfl|some l=>rcases l with⟨e,b⟩;cases d<;>cases e<;>simp[d4,gl,Â,C_ hc]
@[simp]theorem Gp(c:F)(hc:c≠0)(p:Ë F):(AS c hc).points (ó p)=ó (p.1,c*p.2):=rfl
@[simp]theorem Cp(c:F)(hc:c≠0):(AS c hc).points (ä none)=ä none:=rfl
@[simp]theorem ry(c:F)(hc:c≠0)(a:F):(AS c hc).points (ä (some a))=ä (some (c*a)):=rfl
@[simp]theorem Gb(c:F)(hc:c≠0):(AS c hc).lines none=none:=rfl
@[simp]theorem Ga(c:F)(hc:c≠0)(b:F):(AS c hc).lines (some (none,b))=some (none,b):=rfl
@[simp]theorem Hg(c:F)(hc:c≠0)(a b:F):(AS c hc).lines (some (some a,b))=some (some (c*a),c*b):=rfl
noncomputable def Β(d:Õ F):Õ F:=by classical exact match d with|none=>some 0|some a=>if a=0 then none else some a⁻¹
@[simp]theorem Gm:Β (none:Õ F)=some 0:=rfl
@[simp]theorem Gl:Β (some (0:F))=none:=by simp[Β]
@[simp]theorem Fb(a:F)(ha:a≠0):Β (some a)=some a⁻¹:=by simp[Β,ha]
theorem j_:gW (Β (F:=F)):=by
 classical
  intro d;cases d with
  |none=>simp[Β]
  |some a=>
   by_cases ha:a=0;·simp[Β,ha]
   ·simp[Β,ha]
noncomputable def u5:Ç F→Ç F|ó p=>ó (p.2,p.1)|ä d=>ä (Β d)
theorem nS:gW (u5 (F:=F)):=by intro p;cases p with|inl p=>rfl|inr d=>change ä (Β (Β d))=ä d;rw[j_]
noncomputable def ů(l:Æ F):Æ F:=by classical exact match l with|(none,b)=>(some 0,b)|(some a,b)=>if a=0 then(none,b)else(some a⁻¹,-b/a)
@[simp]theorem s_(l:Æ F):(ů l).1=Β l.1:=by classical rcases l with⟨d,b⟩;cases d with|none=>rfl|some a=>by_cases ha:a=0<;>simp[ů,Β,ha]
theorem sn:gW (ů (F:=F)):=by
 classical
  rintro⟨d,b⟩;cases d with
  |none=>simp[ů]
  |some a=>
   by_cases ha:a=0;·simp[ů,ha]
   ·simp[ů,ha,aJ]
noncomputable def xj:å F→å F|none=>none|some l=>some (ů l)
theorem pq:gW (xj (F:=F)):=by intro l;cases l with|none=>rfl|some l=>change some (ů (ů l))=some l;rw[sn]
private theorem s9(a b x y:F)(ha:a≠0):(x-a⁻¹*y=-b/a)↔(y-a*x=b):=by
 have JG:x-a⁻¹*y=-(y-a*x)/a:=by field_simp[ha];ring
 rw[JG,IN ha];exact neg_inj
theorem wi(p:Ë F)(l:Æ F):Å (p.2,p.1) (ů l)↔Å p l:=by
 classical
  rcases p with⟨x,y⟩;rcases l with⟨d,b⟩;cases d with
  |none=>simp[ů,Å,Ì]
  |some a=>
   by_cases ha:a=0;·simp[ů,Å,Ì,ha]
   ·simpa only[ů,gu ha,Å,Ì]using s9 a b x y ha
theorem Cw(p:Ç F)(l:å F):Â (u5 p) (xj l)↔Â p l:=by
 cases p with
 |inl p=>
  cases l with
  |none=>rfl
  |some l=>exact wi p l
 |inr d=>
  cases l with
  |none=>rfl
  |some l=>change Β d=(ů l).1↔d=l.1;rw[s_];exact j_.injective.eq_iff
noncomputable def yZ(F:Type*)[ē F]:ð F where points:={toFun:=u5,invFun:=u5,left_inv:=nS,right_inv:=nS};lines:={toFun:=xj,invFun:=xj,left_inv:=pq,right_inv:=pq};ah:=Cw
@[simp]theorem Gk(p:Ë F):(yZ F).points (ó p)=ó (p.2,p.1):=rfl
@[simp]theorem Fr(d:Õ F):(yZ F).points (ä d)=ä (Β d):=rfl
@[simp]theorem F':(yZ F).lines none=none:=rfl
@[simp]theorem z7(l:Æ F):(yZ F).lines (some l)=some (ů l):=rfl
@[simp]theorem F_(b:F):(yZ F).lines (some (none,b))=some (some 0,b):=rfl
@[simp]theorem wh(b:F):(yZ F).lines (some (some 0,b))=some (none,b):=by rw[z7];simp[ů]
noncomputable def ű:Ç F→Ç F:=by classical exact fun p=>match p with|ó (x,y)=>if x=0 then ä (some y)else ó (1/x,y/x)|ä none=>ä none|ä (some a)=>ó (0,a)
noncomputable def ź:å F→å F:=by classical exact fun l=>match l with|none=>some (none,0)|some (none,c)=>if c=0 then none else some (none,1/c)|some (some a,b)=>some (some b,a)
@[simp]theorem DQ(a:F):ű (ä (some a))=ó (0,a):=rfl
@[simp]theorem Da:ű (ä (none:Õ F))=ä none:=rfl
@[simp]theorem G1:ź (none:å F)=some (none,0):=rfl
@[simp]theorem vm:ź (some (none,(0:F)))=none:=by classical simp[ź]
@[simp]theorem H3(a b:F):ź (some (some a,b))=some (some b,a):=rfl
theorem nR:gW (ű (F:=F)):=by
 classical
  intro p;cases p with
  |inl p=>
   rcases p with⟨x,y⟩;by_cases hx:x=0;·subst x;simp[ű]
   ·have hy:y/x/(1/x)=y:=by simpa only[div_one]using w_ hx y (1:F)
    simp[ű,hx]
  |inr d=>cases d<;>simp[ű]
theorem pp:gW (ź (F:=F)):=by
 classical
  intro l;cases l with
  |none=>simp[ź]
  |some l=>
   rcases l with⟨d,c⟩;cases d with
   |none=>
    by_cases hc:c=0;·subst c;simp[ź]
    ·simp[ź,hc]
   |some a=>rfl
theorem Cv(p:Ç F)(l:å F):Â (ű p) (ź l)↔Â p l:=by
 classical
  cases p with
  |inl p=>
   rcases p with⟨x,y⟩;cases l with
   |none=>
    by_cases hx:x=0;·simp[ű,ź,Â,hx]
    ·simp[ű,ź,Â,Å,Ì,hx]
   |some l=>
    rcases l with⟨d,b⟩;cases d with
    |none=>
     by_cases hx:x=0
     ·by_cases hb:b=0;·simp[ű,ź,Â,Å,Ì,hx,hb]
      ·simp[ű,ź,Â,Å,Ì,hx,hb,Ne.symm hb]
     ·by_cases hb:b=0;·simp[ű,ź,Â,Å,Ì,hx,hb]
      ·simp only[ű,gu hx,ź,gu hb,Â,Å,Ì];exact⟨eq_of_one_div_eq_one_div,fun h=>ô (fun c:F=>1/c) h⟩
    |some a=>
     by_cases hx:x=0;·simp[ű,ź,Â,Å,Ì,hx]
     ·simp only[ű,gu hx,ź,Â,Å,Ì];rw[Wg,←sub_div,div_eq_iff hx,Oe,Oe,E8 (a*x) b]
  |inr d=>
   cases d with
   |none=>cases l with|none=>simp[ű,ź,Â]|some l=>rcases l with⟨d,c⟩;cases d with|none=>by_cases hc:c=0<;>simp[ű,ź,Â,hc]|some a=>simp[ű,ź,Â]
   |some a=>
    cases l with
    |none=>simp[ű,ź,Â,Å,Ì]
    |some l=>
     rcases l with⟨d,c⟩;cases d with
     |none=>
      by_cases hc:c=0;·simp[ű,ź,Â,hc]
      ·simp[ű,ź,Â,Å,Ì,hc,Ne.symm hc]
     |some b=>simp[ű,ź,Â,Å,Ì]
noncomputable def xi(F:Type*)[ē F]:ð F where points:={toFun:=ű,invFun:=ű,left_inv:=nR,right_inv:=nR};lines:={toFun:=ź,invFun:=ź,left_inv:=pp,right_inv:=pp};ah:=Cv
@[simp]theorem KA(p:Ç F):(xi F).points p=ű p:=rfl
@[simp]theorem KQ(l:å F):(xi F).lines l=ź l:=rfl
@[simp]theorem Do(a:F):(xi F).points (ä (some a))=ó (0,a):=rfl
@[simp]theorem Co:(xi F).points (ä none)=ä none:=rfl
@[simp]theorem F9:(xi F).lines none=some (none,0):=rfl
@[simp]theorem s8:(xi F).lines (some (none,0))=none:=vm
@[simp]theorem G0(a b:F):(xi F).lines (some (some a,b))=some (some b,a):=rfl
theorem ϴ{p:Ç F}(h:Â p none):∃d,p=ä d:=by cases p with|inl p=>exact h.elim|inr d=>exact⟨d,rfl⟩
theorem j1{p:Ç F}(h:¬Â p none):∃x,p=ó x:=by cases p with|inl x=>exact⟨x,rfl⟩|inr d=>exact(h trivial).elim
theorem bC{p:Ç F}(h:Â p none)(r_:p≠ä none):∃a,p=ä (some a):=by obtain⟨d,rfl⟩:=ϴ h;cases d with|none=>exact(r_ rfl).elim|some a=>exact⟨a,rfl⟩
theorem io(l:å F):∃T:ð F,T.lines l=none:=by cases l with|none=>exact⟨ð.refl F,rfl⟩|some l=>rcases l with⟨d,b⟩;cases d with|none=>refine⟨(m1 (-b) 0).trans (xi F),?_⟩;simp|some a=>refine⟨(((BF (-a)).trans (yZ F)).trans (m1 (-b) 0)).trans (xi F),?_⟩;simp only[ð.Gj,BE,SJ,wh,vj,s8]
theorem fN(d:Õ F):∃T:ð F,T.points (ä d)=ä none∧T.points (ó (0,0))=ó (0,0)∧T.lines none=none:=by cases d with|none=>exact⟨ð.refl F,rfl,rfl,rfl⟩|some a=>refine⟨(BF (-a)).trans (yZ F),?_,?_,?_⟩<;>simp
theorem iN(d1 d2 d3:Õ F)(SD:d1≠d2)(SC:d1≠d3)(SB:d2≠d3):∃T:ð F,T.points (ä d1)=ä (some 0)∧T.points (ä d2)=ä none∧T.points (ä d3)=ä (some 1)∧T.points (ó (0,0))=ó (0,0):=by
 obtain⟨S,a6,B0,dc⟩:=fN d2;have Pq(d:Õ F):Â (S.points (ä d)) none:=by rw[←dc];exact(S.ah (ä d) none).mpr trivial
 have eI:S.points (ä d1)≠ä none:=by intro h;exact SD (vh (S.points.injective (h.trans a6.symm)))
 have qa:S.points (ä d3)≠ä none:=by intro h;exact SB (vh (S.points.injective (a6.trans h.symm)))
 obtain⟨a,ha⟩:=bC (Pq d1) eI;obtain⟨c,hc⟩:=bC (Pq d3) qa;have U4:a≠c:=by intro h;apply SC;apply vh;apply S.points.injective;rw[ha,hc,h]
 have Tj:c-a≠0:=mW.mpr (Ne.symm U4);refine⟨S.trans ((BF (-a)).trans (AS (c-a)⁻¹ (mY Tj))),?_,?_,?_,?_⟩;·simp[ha]
 ·simp[a6]
 ·simp only[ð.nP,hc,sr,ry,←r3];simp[Tj]
 ·simp[B0]
theorem jy{p1 p2 p3 p4:Ç F}{l:å F}(SD:p1≠p2)(SC:p1≠p3)(SB:p2≠p3)(h1:Â p1 l)(h2:Â p2 l)(h3:Â p3 l)(h4:¬Â p4 l):∃T:ð F,T.points p1=ä (some 0)∧T.points p2=ä none∧T.points p3=ä (some 1)∧T.points p4=ó (0,0):=by
 obtain⟨S,dc⟩:=io l;have eI:Â (S.points p1) none:=by rw[←dc];exact(S.ah p1 l).mpr h1
 have a6:Â (S.points p2) none:=by rw[←dc];exact(S.ah p2 l).mpr h2
 have qa:Â (S.points p3) none:=by rw[←dc];exact(S.ah p3 l).mpr h3
 have Lh:¬Â (S.points p4) none:=by rw[←dc];exact fun h=>h4 ((S.ah p4 l).mp h)
 obtain⟨d1,PL⟩:=ϴ eI;obtain⟨d2,Ny⟩:=ϴ a6;obtain⟨d3,PK⟩:=ϴ qa;obtain⟨x,hx⟩:=j1 Lh;have Se:d1≠d2:=by intro h;apply SD;apply S.points.injective;rw[PL,Ny,h]
 have Sd:d1≠d3:=by intro h;apply SC;apply S.points.injective;rw[PL,PK,h]
 have Sc:d2≠d3:=by intro h;apply SB;apply S.points.injective;rw[Ny,PK,h]
 obtain⟨U,T3,T2,T1,TZ⟩:=iN d1 d2 d3 Se Sd Sc;refine⟨(S.trans (m1 (-x.1) (-x.2))).trans U,?_,?_,?_,?_⟩;·simpa only[ð.nP,PL,fF]using T3
 ·simpa only[ð.nP,Ny,fF]using T2
 ·simpa only[ð.nP,PK,fF]using T1
 ·simpa only[ð.nP,hx,wf,SJ]using TZ
end
namespace ċ
theorem nU{ι:Type*}(T:Á ι)(Gh:ι→Prop)[ln Gh](z:ι→ℝ)(pO SE:ℝ)(kq:0≤pO)(tC:∀e∈T,¬Gh e→z e≤pO)(A_:∀e∈T,Gh e→z e≤SE):(∑e∈T,z e)≤(T.card:ℝ)*pO+((T.filter Gh).card:ℝ)*SE:=by
 calc
 (∑e∈T,z e)≤∑e∈T,(pO+if Gh e then SE else 0):=by
  apply Ô;intro e he;by_cases hb:Gh e;·simp only[v9 hb];linarith[A_ e he hb]
  ·simpa only[gu hb,C']using tC e he hb
 _=_:=by rw[Ĥ,←bf];simp only[ė,ĥ]
theorem An{ι:Type*}(T:Á ι)(Gh:ι→Prop)[ln Gh](z:ι→ℝ)(M M' m q C α γ:ℝ)(hM:0≤M)(hm:0≤ m)(hq:0<q)(hC:0≤C)(yT:0≤γ)(oo:C*α=1/2)(cE:(T.card:ℝ)≤α*q)(pa:((T.filter Gh).card:ℝ)≤2*γ*q)(tC:∀e∈T,¬Gh e→z e≤C*M/q+γ*m*q)(A_:∀e∈T,Gh e→z e≤C*m*q)(JR:M-(∑e∈T,z e)≤M'):M/2-(α+2*C)*γ*(m*q^2)≤M':=by
 have kq:0≤C*M/q+γ*m*q:=HR (c5 (ą hC hM) hq.le) (ą (ą yT hm) hq.le);have vT:0≤C*m*q:=ą (ą hC hm) hq.le;have qc:=nU T Gh z (C*M/q+γ*m*q) (C*m*q) kq tC A_;have kp:(∑e∈T,z e)≤(α*q)*(C*M/q+γ*m*q)+(2*γ*q)*(C*m*q):=qc.trans (Ž (Î cE kq) (Î pa vT));have dr:(α*q)*(C*M/q+γ*m*q)+(2*γ*q)*(C*m*q)=(C*α)*M+(α+2*C)*γ*(m*q^2):=by field_simp[hq.ne'];ring
 rw[dr,oo]at kp;linarith
theorem sE(oa:ℕ→ℝ)(eQ Fn:ℝ)(J:ℕ)(mJ:0≤eQ)(Iz:0≤Fn)(FD:eQ≤oa 0)(D4:∀j<J,oa j/2-Fn*eQ≤oa (j+1)):eQ*(1/2:ℝ)^J-2*Fn*eQ≤oa J:=by
 have HJ:∀j≤J,eQ*(1/2:ℝ)^j-2*Fn*eQ≤oa j:=by intro j;induction j with|zero=>intro _;simp only[SH,kH];nlinarith[ą Iz mJ]|succ j ih=>intro hj;have Mf:=ih (Nat.le_trans (IU j) hj);have S_:=D4 j (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hj);rw[C9];nlinarith
 exact HJ J x1
theorem rF(oa:ℕ→ℝ)(eQ Fn:ℝ)(J J0:ℕ)(mJ:0≤eQ)(Iz:0≤Fn)(FD:eQ≤oa 0)(D4:∀j<J,oa j/2-Fn*eQ≤oa (j+1))(hJ:J≤J0)(ϫ:2*Fn≤(1/2:ℝ)^(J0+1)):(1/2:ℝ)^(J0+1)*eQ≤oa J:=by
 have bk:=sE oa eQ Fn J mJ Iz FD D4;have ly:(1/2:ℝ)^J0≤(1/2:ℝ)^J:=u0 (by norm_num) (by norm_num) hJ;have K_:=Í ly mJ;have NE:=Î ϫ mJ;calc(1/2:ℝ)^(J0+1)*eQ=eQ*(1/2:ℝ)^J0-(1/2:ℝ)^(J0+1)*eQ:=by rw[C9];ring
 _≤eQ*(1/2:ℝ)^J0-2*Fn*eQ:=by linarith
 _≤eQ*(1/2:ℝ)^J-2*Fn*eQ:=Ax K_ _
 _≤oa J:=bk
theorem Ct{ι:Type*}(I:Á ι)(p:ι→ℝ)(t:ι→ℕ)(K:ℕ)(δ m:ℝ)(hp:∀i∈I,p i≤1)(ht:∀i∈I,t i≤K)(h6:δ*m≤∑i∈I,p i)(ŭ:(∑i∈I,(t i:ℝ))≤2*m):((K:ℝ)*δ-2)*m≤∑i∈I,((K-t i:ℕ):ℝ)*p i:=by
 have PB:(∑i∈I,(t i:ℝ)*p i)≤∑i∈I,(t i:ℝ):=by apply Ô;intro i hi;simpa only[kH]using Í (hp i hi) (Ù (t i))
 have R':=Í h6 (Ù K:(0:ℝ)≤K);have Iw:(∑i∈I,((K-t i:ℕ):ℝ)*p i)=(K:ℝ)*(∑i∈I,p i)-∑i∈I,(t i:ℝ)*p i:=by
  calc _=∑i∈I,((K:ℝ)*p i-(t i:ℝ)*p i):=by apply ç rfl;intro i hi;rw[jH (ht i hi),sub_mul]
  _=_:=by rw[c6,Ŋ]
 rw[Iw];nlinarith
theorem o0{ι:Type*}(I:Á ι)(p:ι→ℝ)(k:ι→ℕ)(hp:∀i∈I,p i≤1):(∏i∈I,(1-p i)^k i)≤Ò (-(∑i∈I,(k i:ℝ)*p i)):=by
 calc
 (∏i∈I,(1-p i)^k i)≤∏i∈I,Ò (-p i)^k i:=by
  apply lK;·intro i hi;exact ϯ (Br.mpr (hp i hi)) _
  ·intro i hi;exact ď (Br.mpr (hp i hi)) (Real.one_sub_le_exp_neg (p i)) _
 _=∏i∈I,Ò (-((k i:ℝ)*p i)):=by apply IZ rfl;intro i _;rw[←iy,mul_neg]
 _=Ò (∑i∈I,-((k i:ℝ)*p i)):=(Real.exp_sum I _).symm
 _=Ò (-(∑i∈I,(k i:ℝ)*p i)):=by rw[Finset.sum_neg_distrib]
theorem nX(m K:ℕ)(C D q:ℝ)(hm:0< m)(hK:3≤K)(hq:0<q):(((Ò 1*D*q/(m:ℝ))^m*(3*(K:ℝ)^2)^m)*(2*C*(m:ℝ)/q)^((K-2)*m))=((6*C*Ò 1*D*(K:ℝ)^2)*(2*C*(m:ℝ)/q)^(K-3))^m:=by
 have FK:(0:ℝ)<(m:ℝ):=ϐ.mpr hm;have Hs:K-2=(K-3)+1:=by omega
 have B8:((Ò 1*D*q/(m:ℝ))*(3*(K:ℝ)^2))*(2*C*(m:ℝ)/q)=6*C*Ò 1*D*(K:ℝ)^2:=by field_simp[FK.ne',hq.ne'];ring
 have bk:((Ò 1*D*q/(m:ℝ))*(3*(K:ℝ)^2))*(2*C*(m:ℝ)/q)^(K-2)=(6*C*Ò 1*D*(K:ℝ)^2)*(2*C*(m:ℝ)/q)^(K-3):=by
  rw[Hs,C9 (2*C*(m:ℝ)/q) (K-3)];calc _=(((Ò 1*D*q/(m:ℝ))*(3*(K:ℝ)^2))*(2*C*(m:ℝ)/q))*(2*C*(m:ℝ)/q)^(K-3):=by ring
  _=_:=by rw[B8]
 calc _=(((Ò 1*D*q/(m:ℝ))*(3*(K:ℝ)^2))*(2*C*(m:ℝ)/q)^(K-2))^m:=by simp only[w9,Dj]
 _=_:=by rw[bk]
theorem zj(m K:ℕ)(D q c1:ℝ)(hm:0< m)(hD:0≤D)(hq:0<q)(IF:0<c1)(Į:c1*q<(m:ℝ)):(Ò 1*D*q/(m:ℝ))^m*(3*(K:ℝ)^2)^m≤((Ò 1*D/c1)*3*(K:ℝ)^2)^m:=by
 have FK:(0:ℝ)<(m:ℝ):=ϐ.mpr hm;have Mz:0≤Ò 1*D:=ą (aN 1).le hD;have FF:0≤Ò 1*D*q/(m:ℝ):=c5 (ą Mz hq.le) FK.le;have J7:0≤Ò 1*D/c1:=c5 Mz IF.le;have cN:Ò 1*D*q/(m:ℝ)≤Ò 1*D/c1:=by
  apply(ϓ FK).mpr;calc Ò 1*D*q=(Ò 1*D/c1)*(c1*q):=by field_simp[IF.ne']
  _≤(Ò 1*D/c1)*(m:ℝ):=Í Į.le J7
 have JJ:0≤3*(K:ℝ)^2:=ą (by norm_num) (ť _);have xI:(Ò 1*D*q/(m:ℝ))*(3*(K:ℝ)^2)≤(Ò 1*D/c1)*(3*(K:ℝ)^2):=Î cN JJ;calc _=((Ò 1*D*q/(m:ℝ))*(3*(K:ℝ)^2))^m:=(w9 _ _ m).symm
 _≤((Ò 1*D/c1)*(3*(K:ℝ)^2))^m:=ď (ą FF JJ) xI m
 _=_:=by rw[a1]
theorem Aa(a b:ℕ)(tO:a≤b):(∑m∈EN a b,(1/2:ℝ)^m)=2*((1/2:ℝ)^a-(1/2:ℝ)^b):=by obtain⟨n,rfl⟩:=Nat.exists_eq_add_of_le tO;clear tO;induction n with|zero=>simp|succ n ih=>rw[Nat.add_succ,Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right a n),IY (by simp),ih,C9];ring
theorem z_(a b:ℕ):(∑m∈EN a b,(1/2:ℝ)^m)≤2*(1/2:ℝ)^a:=by
 by_cases tO:a≤b;·rw[Aa a b tO];have om:0≤(1/2:ℝ)^b:=ϯ (by norm_num) b;exact Í (We _ om) (by norm_num)
 ·rw[Finset.Ico_eq_empty_of_le (Qx (Ex tO)),Dm];exact ą (by norm_num) (ϯ (by norm_num) a)
theorem nV(T:Á ℕ)(R:ℕ)(hT:∀m∈T,R< m):(∑m∈T,(1/2:ℝ)^m)≤(1/2:ℝ)^R:=by
 have bA:T⊆EN (R+1) (T.sup id+1):=by intro m hm;exact Finset.mem_Ico.mpr ⟨di (hT m hm),KH (show m≤T.sup id from Finset.le_sup (f:=id) hm)⟩
 calc(∑m∈T,(1/2:ℝ)^m)≤∑m∈EN (R+1) (T.sup id+1),(1/2:ℝ)^m:=Ř bA (fun m _ _=>ϯ (by norm_num) m)
 _≤2*(1/2:ℝ)^(R+1):=z_ _ _
 _=(1/2:ℝ)^R:=by rw[C9];ring
theorem rt(T:Á ℕ)(R:ℕ)(f:ℕ→ℝ)(u:ℝ)(hu:0≤u)(jk:∀m∈T,1≤ m)(QU:∀m∈T,0≤f m)(J1:∀m∈T,f m≤1/2)(or:∀m∈T,m≤R→f m≤u):(∑m∈T,(f m)^m)≤(R:ℝ)*u+(1/2:ℝ)^R:=by
 have bA:T.filter (fun m=>m≤R)⊆Oo 1 R:=by intro m hm;obtain⟨JP,JQ⟩:=Ä.mp hm;exact KO.mpr ⟨jk m JP,JQ⟩
 have ġ:(T.filter (fun m=>m≤R)).card≤R:=by simpa only[Qy,Kx]using ã bA
 have JT:(∑m∈T.filter (fun m=>m≤R),(f m)^m)≤(R:ℝ)*u:=by
  calc _≤∑m∈T.filter (fun m=>m≤R),u:=by apply Ô;intro m hm;obtain⟨JP,JQ⟩:=Ä.mp hm;have De:0< m:=Ă cJ (jk m JP);have Px:f m≤1:=(J1 m JP).trans (by norm_num);exact(pow_le_of_le_one (QU m JP) Px De.ne').trans (or m JP JQ)
  _=((T.filter (fun m=>m≤R)).card:ℝ)*u:=by simp only[ė,ĥ]
  _≤(R:ℝ)*u:=Î (ś.mpr ġ) hu
 have l3:(∑m∈T.filter (fun m=>¬m≤R),(f m)^m)≤(1/2:ℝ)^R:=by
  calc _≤∑m∈T.filter (fun m=>¬m≤R),(1/2:ℝ)^m:=by apply Ô;intro m hm;have JP:=(Ä.mp hm).1;exact ď (QU m JP) (J1 m JP) m
  _≤(1/2:ℝ)^R:=nV _ R (fun m hm=>Ex (Ä.mp hm).2)
 calc(∑m∈T,(f m)^m)=(∑m∈T.filter (fun m=>m≤R),(f m)^m)+∑m∈T.filter (fun m=>¬m≤R),(f m)^m:=(eF T (fun m=>m≤R) (fun m=>(f m)^m)).symm
 _≤(R:ℝ)*u+(1/2:ℝ)^R:=Ž JT l3
theorem vq(T:Á ℕ)(K R:ℕ)(A C q:ℝ)(hA:0≤A)(hC:0≤C)(hq:0<q)(jk:∀m∈T,1≤ m)(M6:∀m∈T,2*C*(m:ℝ)/q≤1/2)(ņ:A*(1/2:ℝ)^(K-3)≤1/2):(∑m∈T,(A*(2*C*(m:ℝ)/q)^(K-3))^m)≤(R:ℝ)*A*(2*C*(R:ℝ)/q)^(K-3)+(1/2:ℝ)^R:=by
 have HH(m:ℕ):0≤2*C*(m:ℝ)/q:=c5 (ą (ą (by norm_num) hC) (Ù m)) hq.le;have om(m:ℕ):0≤A*(2*C*(m:ℝ)/q)^(K-3):=ą hA (ϯ (HH m) _);have oo(m:ℕ)(hm:m∈T):A*(2*C*(m:ℝ)/q)^(K-3)≤1/2:=(Í (ď (HH m) (M6 m hm) (K-3)) hA).trans ņ;have or(m:ℕ)(V':m∈T)(JQ:m≤R):A*(2*C*(m:ℝ)/q)^(K-3)≤A*(2*C*(R:ℝ)/q)^(K-3):=by apply Í _ hA;apply ď (HH m) _ (K-3);exact Ę (Í (ś.mpr JQ) (ą (by norm_num) hC)) hq.le
 simpa only[a1]using rt T R (fun m:ℕ=>A*(2*C*(m:ℝ)/q)^(K-3)) (A*(2*C*(R:ℝ)/q)^(K-3)) (om R) jk (fun m _=>om m) oo or
theorem mx(T:Á ℕ)(N:ℕ)(B:ℝ)(hB:0≤B)(jk:∀m∈T,1≤ m)(cE:∀m∈T,m≤N):(∑m∈T,B^m)≤(N:ℝ)*(max 1 B)^N:=by
 have bA:T⊆Oo 1 N:=by intro m hm;exact KO.mpr ⟨jk m hm,cE m hm⟩
 have ġ:T.card≤N:=by simpa only[Qy,Kx]using ã bA
 have Pm:(0:ℝ)≤ max 1 B:=(by norm_num:(0:ℝ)≤1).trans (u2 _ _);calc(∑m∈T,B^m)≤∑_m∈T,(max 1 B)^N:=by apply Ô;intro m hm;exact(ď hB (Bs 1 B) m).trans (cx (u2 1 B) (cE m hm))
 _=(T.card:ℝ)*(max 1 B)^N:=by simp only[ė,ĥ]
 _≤(N:ℝ)*(max 1 B)^N:=Î (ś.mpr ġ) (ϯ Pm N)
theorem pL(B δ:ℝ)(K m:ℕ):B^m*Ò (-(((K:ℝ)*δ-2)*(m:ℝ)))=(B*Ò (2-(K:ℝ)*δ))^m:=by
 have dC:-(((K:ℝ)*δ-2)*(m:ℝ))=(m:ℝ)*(2-(K:ℝ)*δ):=by ring
 rw[dC,iy,w9]
theorem A4(T:Á ℕ)(D K q:ℕ)(B J c c1 δ:ℝ)(hB:0≤B)(hJ:0≤J)(IF:0<c1)(jk:∀m∈T,1≤ m)(cE:∀m∈T,m≤D*q)(Į:∀m∈T,c1*(q:ℝ)<(m:ℝ))(cN:B*Ò (2-(K:ℝ)*δ)≤1/2):(∑m∈T,B^m*(J*Ò (-c*(q:ℝ)*Ĉ (q:ℝ))+Ò (-(((K:ℝ)*δ-2)*(m:ℝ)))))≤J*((D:ℝ)*(q:ℝ))*(max 1 B)^(D*q)*Ò (-c*(q:ℝ)*Ĉ (q:ℝ))+(1/2:ℝ)^av (c1*(q:ℝ)):=by
 have h6:(∑m∈T,B^m*(J*Ò (-c*(q:ℝ)*Ĉ (q:ℝ))))≤J*((D:ℝ)*(q:ℝ))*(max 1 B)^(D*q)*Ò (-c*(q:ℝ)*Ĉ (q:ℝ)):=by
  calc _=(∑m∈T,B^m)*(J*Ò (-c*(q:ℝ)*Ĉ (q:ℝ))):=by rw[c7]
  _≤((D*q:ℕ):ℝ)*(max 1 B)^(D*q)*(J*Ò (-c*(q:ℝ)*Ĉ (q:ℝ))):=Î (mx T (D*q) B hB jk cE) (ą hJ (aN _).le)
  _=_:=by rw[Ŏ];ring
 have FF:0≤B*Ò (2-(K:ℝ)*δ):=ą hB (aN _).le;have K0:(∑m∈T,B^m*Ò (-(((K:ℝ)*δ-2)*(m:ℝ))))≤(1/2:ℝ)^av (c1*(q:ℝ)):=by
  calc _=∑m∈T,(B*Ò (2-(K:ℝ)*δ))^m:=by apply ç rfl;intro m _;exact pL B δ K m
  _≤∑m∈T,(1/2:ℝ)^m:=Ô (fun m _=>ď FF cN m)
  _≤(1/2:ℝ)^av (c1*(q:ℝ)):=by apply nV;intro m hm;exact(Nat.floor_lt (ą IF.le (Ù q))).mpr (Į m hm)
 calc _=(∑m∈T,B^m*(J*Ò (-c*(q:ℝ)*Ĉ (q:ℝ))))+∑m∈T,B^m*Ò (-(((K:ℝ)*δ-2)*(m:ℝ))):=by simp only[G7,Ĥ]
 _≤_:=Ž h6 K0
structure kD(V:Type*)where
 Adj:V→V→Prop
 symm:Std.Symm Adj
 loopless:Std.Irrefl Adj
namespace kD
protected theorem irrefl{V:Type*}{G:kD V}{v:V}:¬G.Adj v v:=G.loopless.irrefl v
theorem Adj.symm{V:Type*}{G:kD V}{v w:V}(h:G.Adj v w):G.Adj w v:=G.symm.symm v w h
end kD
variable{V ι:Type*}[dB:É V][É ι]
def Ŀ(G:kD V)(ì:V→ι)(J:Á ι)(U:Á V):Prop:=(∀x∈U,∀y∈U,¬G.Adj x y)∧Bx ì (U:VW V)∧U.image ì=J
noncomputable def ŗ(G:kD V)(x:V)(U:Á V):Á V:=by classical exact U.filter (G.Adj x)
@[simp]theorem eq{G:kD V}{x y:V}{U:Á V}:y∈ŗ G x U↔y∈U∧G.Adj x y:=let _:=dB;by classical simp[ŗ]
theorem A0(G:kD V)(x:V)(U:Á V):ŗ G x U⊆U:=by intro y hy;exact(eq.mp hy).1
theorem vI{G:kD V}{x:V}{U:Á V}:ŗ G x U=∅↔∀y∈U,¬G.Adj x y:=by
 constructor;·intro h y hy uC;have hm:y∈ŗ G x U:=eq.mpr ⟨hy,uC⟩;simp[h]at hm
 ·intro h;apply nK.mpr;intro y hy;exact h y (eq.mp hy).1 (eq.mp hy).2
def nf(G:kD V)(ì:V→ι)(I:Á ι)(T:Á V):Prop:=∀x,ì x∈I→x∉T→∃y∈T,G.Adj x y
def pH(G:kD V)(ì:V→ι):Prop:=∃I:Á ι,∃T:Á V,I.Nonempty∧(∀x∈T,ì x∈I)∧T.card≤2*(I.card-1)∧nf G ì I T
end ċ
namespace Construction
noncomputable def ň(s K:ℕ):ℝ:=Ò (-4*(K:ℝ)*((s-1:ℕ):ℝ))
theorem mf(s K:ℕ):0<ň s K:=aN _
theorem tr{t:ℝ}(Mb:0≤t)(ht:t≤1/2):-2*t≤Ĉ (1-t):=by
 have hb:0<1-t:=by linarith
 have cN:t/(1-t)≤2*t:=by apply(ϓ hb).2;have q2:=ą Mb (show 0≤1-2*t by linarith);nlinarith only[q2]
 have G3:1-(1-t)⁻¹=-(t/(1-t)):=by field_simp[hb.ne'];ring
 calc-2*t≤-(t/(1-t)):=by linarith only[cN]
 _=1-(1-t)⁻¹:=G3.symm
 _≤Ĉ (1-t):=DM hb
theorem qh(N:ℕ){t:ℝ}(Mb:0≤t)(ht:t≤1/2):Ò (-2*(N:ℝ)*t)≤(1-t)^N:=by
 have hb:0<1-t:=by linarith
 apply(Real.le_log_iff_exp_le (gF hb N)).mp;rw[Dk];have B2:=Í (tr Mb ht) (Ù N:(0:ℝ)≤(N:ℝ));nlinarith only[B2]
theorem sW(s K q N:ℕ)(hs:2≤ s)(hq:0<q)(ņ:2*(s-1)^2≤q)(ŭ:N*(s-1)≤2*K*q):ň s K≤(1-((s-1:ℕ):ℝ)^2/(q:ℝ))^N:=by
 have Md:(0:ℝ)<(q:ℝ):=by exact_mod_cast hq
 have hm:(0:ℝ)<((s-1:ℕ):ℝ):=by exact_mod_cast KG (Ă (by decide:1<2) hs)
 have BV:(2:ℝ)*((s-1:ℕ):ℝ)^2≤(q:ℝ):=by exact_mod_cast ņ
 have Lo:(N:ℝ)*((s-1:ℕ):ℝ)≤2*(K:ℝ)*(q:ℝ):=by exact_mod_cast ŭ
 let t:ℝ:=((s-1:ℕ):ℝ)^2/(q:ℝ);have Mb:0≤t:=c5 (ť _) Md.le;have ht:t≤1/2:=by apply(ϓ Md).2;nlinarith only[BV]
 have kp:(N:ℝ)*t≤2*(K:ℝ)*((s-1:ℕ):ℝ):=by dsimp only[t];rw[←zJ];apply(ϓ Md).2;have q2:=Î Lo hm.le;nlinarith only[q2]
 have dC:-4*(K:ℝ)*((s-1:ℕ):ℝ)≤-2*(N:ℝ)*t:=by nlinarith only[kp]
 unfold ň;exact(eE.mpr dC).trans (qh N Mb ht)
theorem mg{ι:Type*}(I:Á ι)(s K q:ℕ)(hs:2≤ s)(hq:0<q)(ņ:2*(s-1)^2≤q)(ŭ:I.card*(s-1)≤2*K*q)(p:ι→ℝ)(hp:∀i∈I,p i≤((s-1:ℕ):ℝ)^2/(q:ℝ)):ň s K≤∏i∈I,(1-p i):=by
 have Md:(0:ℝ)<(q:ℝ):=by exact_mod_cast hq
 have BV:(2:ℝ)*((s-1:ℕ):ℝ)^2≤(q:ℝ):=by exact_mod_cast ņ
 have oo:((s-1:ℕ):ℝ)^2/(q:ℝ)≤1/2:=by apply(ϓ Md).2;nlinarith only[BV]
 have bk:0≤1-((s-1:ℕ):ℝ)^2/(q:ℝ):=by linarith
 apply(sW s K q I.card hs hq ņ ŭ).trans;calc(1-((s-1:ℕ):ℝ)^2/(q:ℝ))^I.card=∏_i∈I,(1-((s-1:ℕ):ℝ)^2/(q:ℝ)):=by rw[v']
 _≤∏i∈I,(1-p i):=lK (fun _ _=>bk) (fun i hi=>Rf (hp i hi) 1)
theorem r1{ι:Type*}[Ö ι](s K q:ℕ)(hs:2≤ s)(hq:0<q)(ņ:2*(s-1)^2≤q)(ŭ:À ι*(s-1)≤2*K*q)(p:ι→ℝ)(hp:∀i,p i≤((s-1:ℕ):ℝ)^2/(q:ℝ)):ň s K≤∏i,(1-p i):=by
 classical
  apply mg Û s K q hs hq ņ ?_ p ?_;·simpa only[Ğ]using ŭ
  ·intro i _;exact hp i
theorem zD{ι V:Type*}(E:Á ι)(C:Á V)(R:V→ι→Prop)[∀v,ln (R v)](Ev:V→ℕ)(Ū:∀e∈E,∃v∈C,R v e)(wH:∀v∈C,(E.filter (R v)).card≤Ev v):E.card≤∑v∈C,Ev v:=by
 classical
  calc E.card≤(C.biUnion fun v=>E.filter (R v)).card:=by apply ã;intro e he;obtain⟨v,hv,Hm⟩:=Ū e he;exact Ď.mpr ⟨v,hv,Ä.mpr ⟨he,Hm⟩⟩
  _≤∑v∈C,(E.filter (R v)).card:=ř
  _≤∑v∈C,Ev v:=Ô wH
theorem uV{ι V:Type*}(E:Á ι)(C:Á V)(R:V→ι→Prop)[∀v,ln (R v)](b:ℕ)(Ū:∀e∈E,∃v∈C,R v e)(wH:∀v∈C,(E.filter (R v)).card≤b):E.card≤b*C.card:=by
 calc E.card≤∑_v∈C,b:=zD E C R (fun _=>b) Ū wH
 _=C.card*b:=rm (s:=C) (m:=b) (f:=fun _:V=>b) (fun _ _=>rfl)
 _=b*C.card:=jG _ _
private theorem l8(L:List ℕ)(hL:L.prod%3=2):∃p∈L,p%3=2:=by
 induction L with
 |nil=>simp at hL
 |cons a L ih=>
  by_cases ha:a%3=2;·exact⟨a,List.mem_cons_self,ha⟩
  ·have RR:a%3=0∨a%3=1:=by have:=SK a (by decide:0<3);omega
   rcases RR with LB|U8;·simp only[MH,Rh,LB,zero_mul,Nat.zero_mod]at hL;contradiction
   ·have l3:L.prod%3=2:=by simpa only[MH,Rh,U8,jn,Nat.mod_mod]using hL
    obtain⟨p,hp,wD⟩:=ih l3;exact⟨p,List.mem_cons_of_mem a hp,wD⟩
theorem nx{n:ℕ}(hn:n%3=2):∃p:ℕ,p.Prime∧p∣n∧p%3=2:=by
 have Pf:n≠0:=by omega
 obtain⟨p,hp,wD⟩:=l8 n.primeFactorsList (by simpa only[Nat.prod_primeFactorsList Pf]using hn);exact⟨p,Nat.prime_of_mem_primeFactorsList hp,Nat.dvd_of_mem_primeFactorsList hp,wD⟩
theorem oz(B:ℕ):∃p:ℕ,B<p∧p.Prime∧p%3=2:=by
 let N:=3*B.factorial-1;have QR:=Nat.factorial_pos B;have S5:N+1=3*B.factorial:=by dsimp[N];exact Nat.sub_add_cancel (by omega)
 have P8:N%3=2:=by omega
 obtain⟨p,hp,RK,wD⟩:=nx P8;refine⟨p,?_,hp,wD⟩;by_contra fc;have RL:p≤B:=L1 fc;have O9:p∣B.factorial:=Nat.dvd_factorial hp.pos RL;have M_:p∣3*B.factorial:=dvd_mul_of_dvd_right O9 3;have bA:3*B.factorial-N=1:=by omega
 have O7:p∣1:=by have h:=Nat.dvd_sub M_ RK;simpa only[bA]using h
 have Ue:=Nat.le_of_dvd (by decide:0<1) O7;have S8:=hp.two_le;omega
end Construction
namespace Å
noncomputable def Ψ(U q:ℝ):ℝ:=16*U^3*î q
noncomputable def Ϝ(U q:ℝ):ℝ:=î q/(8*U^2)
theorem pn{U q:ℝ}(hU:0<U)(hq:0<q):0<Ψ U q:=bm (bm (by norm_num) (gF hU _)) (g3.mpr hq)
theorem yw{U q:ℝ}(hU:0<U)(hq:0<q):0<Ϝ U q:=kJ (g3.mpr hq) (bm (by norm_num) (gF hU _))
private theorem ws(U q t:ℝ)(hU:U≠0)(ht:t≠0)(OW:t^2=q):q*t/U-(2*U^2*q^2)/(16*U^3*t)-(2*U^2*q^2)/(16*U^3*t)-(t/(8*U^2))*(2*U*q)=q*t/(2*U):=by rw[←OW];field_simp[hU,ht];ring
theorem y6{U q:ℝ}(hU:0<U)(hq:0<q):q*î q/U-(2*U^2*q^2)/Ψ U q-(2*U^2*q^2)/Ψ U q-Ϝ U q*(2*U*q)=q*î q/(2*U):=by exact ws U q (î q) hU.ne' (g3.mpr hq).ne' (G_ hq.le)
theorem u6{U q:ℝ}(hU:0<U)(hq:0<q):(q*î q/(2*U))/Ψ U q=q/(32*U^4):=by have ht:=(g3.mpr hq).ne';have NK:=hU.ne';unfold Ψ;field_simp[NK,ht];ring
theorem Ep{U q:ℝ}(hU:0<U)(hq:0≤q):Ψ U q*Ϝ U q=2*U*q:=by
 have NK:=hU.ne';unfold Ψ Ϝ;calc 16*U^3*î q*(î q/(8*U^2))=2*U*(î q)^2:=by field_simp[NK];ring
 _=2*U*q:=by rw[G_ hq]
theorem zI{U q n:ℝ}(hU:0<U)(hq:0<q)(hd:2≤Ϝ U q)(hn:n≤U*q):n/(Ϝ U q-1)≤Ψ U q:=by
 have hH:=pn hU hq;have tD:=Ep hU hq.le;have oo:Ψ U q≤U*q:=by nlinarith
 apply(ϓ (show 0<Ϝ U q-1 by linarith)).2;nlinarith
theorem l7{r U:ℝ}(hr:0<r)(hU:2≤U)(iH:4096*U^7≤r):2≤r/(8*U^2):=by
 let _:=hr;have f8:0<U:=by linarith
 have PW:1≤U:=by linarith
 have ly:U^2≤U^7:=cx PW (by norm_num);apply(bX (show 0<8*U^2 by positivity)).mpr;nlinarith only[iH,ly,ť U]
theorem xJ{r U:ℝ}(hr:0<r)(hU:2≤U)(iH:4096*U^7≤r):r^2/(128*U^4)≤(r/(8*U^2))*(r/(8*U^2)-1):=by
 have f8:0<U:=by linarith
 have Eg:U≠0:=ef f8;let d:ℝ:=r/(8*U^2);have hd:2≤d:=l7 hr hU iH;have UQ:0≤d:=by linarith
 have Ny:0≤d-2:=by linarith
 have G3:r^2/(128*U^4)=d^2/2:=by dsimp[d];field_simp[Eg];ring
 change r^2/(128*U^4)≤d*(d-1);rw[G3];nlinarith only[ą UQ Ny]
theorem li{r U:ℝ}(hr:0<r)(hU:2≤U)(iH:4096*U^7≤r){N:ℝ}(hN:r^2/(128*U^4)≤N):r^3/(2048*U^6)≤(r/(8*U^2))*N-2*(U*r^2):=by
 have f8:0<U:=by linarith
 have Eg:U≠0:=ef f8;have J8:2*(U*r^2)≤r^3/(2048*U^6):=by
  apply(bX (show 0<2048*U^6 by positivity)).mpr;calc 2*(U*r^2)*(2048*U^6)=(4096*U^7)*r^2:=by ring
  _≤r*r^2:=Î iH (ť r)
  _=r^3:=by ring
 have Po:(r/(8*U^2))*(r^2/(128*U^4))≤(r/(8*U^2))*N:=Í hN (by positivity);have G3:(r/(8*U^2))*(r^2/(128*U^4))=2*(r^3/(2048*U^6)):=by field_simp[Eg];ring
 nlinarith only[J8,Po,G3]
theorem vU{r U:ℝ}(hr:0<r)(hU:2≤U)(iH:4096*U^7≤r):r^2/(256*U^4)≤r^2/(128*U^4)-16*U^3*r:=by
 have f8:0<U:=by linarith
 have Eg:U≠0:=ef f8;have J8:16*U^3*r≤r^2/(256*U^4):=by
  apply(bX (show 0<256*U^4 by positivity)).mpr;calc(16*U^3*r)*(256*U^4)=(4096*U^7)*r:=by ring
  _≤r*r:=Î iH hr.le
  _=r^2:=by ring
 have G3:r^2/(128*U^4)=2*(r^2/(256*U^4)):=by field_simp[Eg];ring
 linarith only[J8,G3]
theorem wP{r U:ℝ}(hr:0<r)(hU:2≤U)(iH:4096*U^7≤r){N L T:ℝ}(hN:r^2/(128*U^4)≤N)(Vu:0≤L)(hL:L≤U*r^2)(Vd:0≤T)(ŭ:(2/9:ℝ)*((r/(8*U^2))*N-2*(U*r^2))^3≤L^2*T):r^5/(9*2^32*U^20)≤T:=by
 have f8:0<U:=by linarith
 have Eg:U≠0:=ef f8;let a:ℝ:=r^3/(2048*U^6);let k:ℝ:=r^5/(9*2^32*U^20);have LB:0≤a:=by dsimp[a];positivity
 have D3:a≤(r/(8*U^2))*N-2*(U*r^2):=li hr hU iH hN;have B6:=ď LB D3 3;have P_:L^2≤(U*r^2)^2:=ď Vu hL 2;have Ţ:(2/9:ℝ)*a^3≤(U*r^2)^2*T:=by
  calc(2/9:ℝ)*a^3≤(2/9:ℝ)*((r/(8*U^2))*N-2*(U*r^2))^3:=Í B6 (by norm_num)
  _≤L^2*T:=ŭ
  _≤(U*r^2)^2*T:=Î P_ Vd
 have G3:(U*r^2)^2*k=(2/9:ℝ)*a^3:=by dsimp[k,a];field_simp[Eg];ring
 change k≤T;apply(Jb (show 0<(U*r^2)^2 by positivity)).mp;rw[G3];exact Ţ
theorem wN{r U:ℝ}(hr:0<r)(hU:2≤U){P extra T total:ℝ}(hP:r^2/(32*U^4)≤P)(Kk:r^2/(256*U^4)≤extra)(hT:r^5/(9*2^32*U^20)≤T)(Eh:P*extra*T≤total):r^9/(9*2^45*U^28)≤total:=by
 have f8:0<U:=by linarith
 have Eg:U≠0:=ef f8;have Uh:0≤r^2/(32*U^4):=by positivity
 have QW:0≤r^2/(256*U^4):=by positivity
 have Mb:0≤r^5/(9*2^32*U^20):=by positivity
 have Oc:0≤P:=Uh.trans hP;have LL:0≤extra:=QW.trans Kk;have tD:(r^2/(32*U^4))*(r^2/(256*U^4))*(r^5/(9*2^32*U^20))≤P*extra*T:=qw (qw hP Kk QW Oc) hT Mb (ą Oc LL);calc r^9/(9*2^45*U^28)=(r^2/(32*U^4))*(r^2/(256*U^4))*(r^5/(9*2^32*U^20)):=by field_simp[Eg];ring
 _≤P*extra*T:=tD
 _≤total:=Eh
theorem sK{r U:ℝ}(hr:0<r)(hU:2≤U){L P:ℝ}(VQ:0≤L)(hL:L≤U*r^2)(Oc:0≤P)(hP:P≤U*r^2):L*(16*U^3*r)^3*P≤2^12*U^11*r^7:=by
 have f8:0<U:=by linarith
 have Ms:0≤(16*U^3*r)^3:=by positivity
 have Vt:0≤U*r^2:=by positivity
 calc L*(16*U^3*r)^3*P≤(U*r^2)*(16*U^3*r)^3*P:=Î (Î hL Ms) Oc
 _≤(U*r^2)*(16*U^3*r)^3*(U*r^2):=Í hP (ą Vt Ms)
 _=2^12*U^11*r^7:=by ring
theorem uG{r U:ℝ}(hr:0<r)(hU:2≤U){total C8 W:ℝ}(Eh:r^9/(9*2^45*U^28)≤total)(HM:C8≤2^12*U^11*r^7)(hW:0≤W)(Qb:total≤C8*W):r^2/(9*2^57*U^39)≤W:=by
 have f8:0<U:=by linarith
 have Eg:U≠0:=ef f8;have vT:0<2^12*U^11*r^7:=by positivity
 apply(Jb vT).mp;calc(2^12*U^11*r^7)*(r^2/(9*2^57*U^39))=r^9/(9*2^45*U^28):=by field_simp[Eg]
 _≤total:=Eh
 _≤C8*W:=Qb
 _≤(2^12*U^11*r^7)*W:=Î HM hW
theorem pY(K s t:ℝ)(j:ℕ)(hK:0<K)(hs:0<s)(ht:s/(2*K)≤t)(Į:4*K^(j+2)<s):K^j*s<t^2:=by
 have oq:0<2*K:=bm (by norm_num) hK;have OV:s≤2*K*t:=by simpa only[c9 t]using(ϓ oq).mp ht
 have OW:s^2≤(2*K*t)^2:=ď hs.le OV 2;apply(Ks (gF oq 2)).mp;calc(K^j*s)*(2*K)^2=4*K^(j+2)*s:=by rw[pow_add];ring
 _<s^2:=by nlinarith[jE Į hs]
 _≤t^2*(2*K)^2:=by nlinarith only[OW]
theorem sD(K s t:ℝ)(hK:2≤K)(ht:s/(2*K)≤t)(Į:4*K^127942<s):0<s∧2<t∧K^127940*s<t^2∧2*(K^527*s)<t^2:=by
 have pB:0<K:=Ă (by norm_num) hK;have Mx:1≤K:=mX (by norm_num) hK;have hs:0<s:=E5 (bm (by norm_num) (gF pB _)) Į;have oq:0<2*K:=bm (by norm_num) pB;have OV:s≤2*K*t:=by simpa only[c9 t]using(ϓ oq).mp ht
 have Qc:K≤K^127942:=le_self_pow₀ Mx (by norm_num);have K3:2<t:=by apply(Ja oq).mp;nlinarith only[Į,Qc,OV]
 have Mm:K^127940*s<t^2:=pY K s t 127940 pB hs ht Į;have ly:2*K^527≤K^127940:=by
  calc 2*K^527≤K*K^527:=Î hK (ϯ pB.le _)
  _=K^528:=(pow_succ' K 527).symm
  _≤K^127940:=cx Mx (by norm_num)
 refine⟨hs,K3,Mm,?_⟩;calc 2*(K^527*s)=(2*K^527)*s:=by ring
 _≤K^127940*s:=Î ly hs.le
 _<t^2:=Mm
theorem v0(K s t q:ℝ)(hK:0<K)(hs:0≤ s)(ht:s/(2*K)≤t)(Į:8*K^3*q<s^3):q<t^3:=by
 have oq:0<2*K:=bm (by norm_num) hK;have OV:s≤2*K*t:=by simpa only[c9 t]using(ϓ oq).mp ht
 have B6:s^3≤(2*K*t)^3:=ď hs OV 3;apply(Ja (bm (by norm_num:(0:ℝ)<8) (gF hK 3))).mp;calc 8*K^3*q<s^3:=Į
 _≤(2*K*t)^3:=B6
 _=8*K^3*t^3:=by ring
end Å
namespace Å
variable{F:Type*}[ē F][í:É F]
def iW(L:Á (å F))(p:Ç F)(z:Ë F):Prop:=∃l∈L,Â p l∧Â (ó z) l
def ϻ(L:Á (å F))(p:Ç F):Á (å F):=L.filter fun l=>Â p l
private theorem g0{L:Á (å F)}{p:Ç F}{z:Ë F}{l:å F}(r_:p≠ó z)(h:iW L p z)(hp:Â p l)(hz:Â (ó z) l):l∈L:=let _:=í;by obtain⟨m,hm,A7,TK⟩:=h;have dr:l=m:=Ϻ r_ hp hz A7 TK;rw[dr];exact hm
theorem vH{L:Á (å F)}{z:Ë F}(hz:z.1≠0)(hV:iW L (ä none) z)(hH:iW L (ä (some 0)) z)(hD:iW L (ä (some 1)) z)(hO:iW L (ó (0,0)) z):some (none,z.1)∈L∧some (some 0,z.2)∈L∧some (some 1,-(z.1-z.2))∈L∧some (some (z.1/z.2)⁻¹,0)∈L:=by
 have kW(d:Õ F):ä d≠(ó z:Ç F):=by intro h;cases h
 have B0:(ó (0,0):Ç F)≠ó z:=by intro h;exact hz (ô Ϧ (rk h)).symm
 refine⟨g0 (kW none) hV rfl rfl,?_,?_,?_⟩;·apply g0 (l:=some (some 0,z.2)) (kW (some 0)) hH rfl;simp only[Â,Å,Ì,zero_mul,sub_zero]
 ·apply g0 (l:=some (some 1,-(z.1-z.2))) (kW (some 1)) hD rfl;simp only[Â,Å,Ì,jn,VS]
 ·apply g0 B0 hO;·simp only[Â,Å,Ì,mul_zero,Aw]
  ·change z.2-(z.1/z.2)⁻¹*z.1=0;rw[VV,E7 _ hz,Aw]
private theorem dm(G:Á (Ë F))(L:Á (å F))(p:Ç F)(f:Ë F→F)(Ģ:F→å F)(tH:č Ģ)(dc:∀z∈G,Ģ (f z)∈L)(hp:∀a,Â p (Ģ a)):(G.image f).card≤(ϻ L p).card:=by
 apply ŀ Ģ;·intro a ha;obtain⟨z,hz,rfl⟩:=Ø.mp ha;exact Ä.mpr ⟨dc z hz,hp (f z)⟩
 ·exact fun _ _ _ _ h=>tH h
theorem nq(G:Á (Ë F))(L:Á (å F))(q1:∀z∈G,z.1≠0∧z.2≠0)(tG:∀z∈G,iW L (ä none) z∧iW L (ä (some 0)) z∧iW L (ä (some 1)) z∧iW L (ó (0,0)) z):(G.image Ϧ).card≤(ϻ L (ä none)).card∧(G.image dK).card≤(ϻ L (ä (some 0))).card∧(G.image (fun z=>z.1-z.2)).card≤(ϻ L (ä (some 1))).card∧(G.image (fun z=>z.1/z.2)).card≤(ϻ L (ó (0,0))).card:=by
 have ca(z:Ë F)(hz:z∈G):=vH (q1 z hz).1 (tG z hz).1 (tG z hz).2.1 (tG z hz).2.2.1 (tG z hz).2.2.2;refine⟨?_,?_,?_,?_⟩
 ·apply dm G L (ä none) Ϧ (fun a=>some (none,a));·intro a b h;exact ô dK (ϕ h)
  ·exact fun z hz=>(ca z hz).1
  ·exact fun _=>rfl
 ·apply dm G L (ä (some 0)) dK (fun a=>some (some 0,a));·intro a b h;exact ô dK (ϕ h)
  ·exact fun z hz=>(ca z hz).2.1
  ·exact fun _=>rfl
 ·apply dm G L (ä (some 1)) (fun z=>z.1-z.2) (fun a=>some (some 1,-a));·intro a b h;exact neg_injective (ô dK (ϕ h))
  ·exact fun z hz=>(ca z hz).2.2.1
  ·exact fun _=>rfl
 ·apply dm G L (ó (0,0)) (fun z=>z.1/z.2) (fun a=>some (some a⁻¹,0));·intro a b h;exact inv_injective (ϕ (ô Ϧ (ϕ h)))
  ·exact fun z hz=>(ca z hz).2.2.2
  ·intro a;simp only[Â,Å,Ì,mul_zero,Aw]
def x9(T:ð F)(W:Á (Ç F)):Á (Ç F):=W.filter fun w=>¬Â w (T.lines.symm none)∧¬Â w (T.lines.symm (some (some 0,0)))∧¬Â w (T.lines.symm (some (none,0)))
def xY:Ç F→Ë F|ó z=>z|ä _=>(0,0)
def ō(T:ð F)(W:Á (Ç F)):Á (Ë F):=(x9 T W).image fun w=>xY (T.points w)
@[simp]theorem CI(T:ð F)(W:Á (Ç F))(w:Ç F):w∈x9 T W↔w∈W∧¬Â w (T.lines.symm none)∧¬Â w (T.lines.symm (some (some 0,0)))∧¬Â w (T.lines.symm (some (none,0))):=by exact Ä
theorem FZ(T:ð F)(W:Á (Ç F)):x9 T W⊆W:=ĭ _ _
theorem gj(T:ð F)(W:Á (Ç F)){w:Ç F}(hw:w∈x9 T W):T.points w=ó (xY (T.points w)):=by
 have hn:¬Â (T.points w) none:=by intro h;apply((CI T W w).mp hw).2.1;apply(T.ah w (T.lines.symm none)).mp;simpa only[yS]using h
 cases T4:T.points w with|inl z=>rfl|inr d=>exact(hn (by simp only[T4,Â])).elim
theorem m8(T:ð F)(W:Á (Ç F))(z:Ë F):z∈ō T W↔∃w∈x9 T W,T.points w=ó z:=by
 constructor;·intro hz;obtain⟨w,hw,dr⟩:=Ø.mp hz;refine⟨w,hw,?_⟩;simpa only[dr]using gj T W hw
 ·rintro⟨w,hw,dr⟩;apply Ø.mpr;refine⟨w,hw,?_⟩;rw[dr];rfl
theorem na(T:ð F)(W:Á (Ç F)){z:Ë F}(hz:z∈ō T W):z.1≠0∧z.2≠0:=by
 obtain⟨w,hw,dr⟩:=(m8 T W z).mp hz;have KV:=(CI T W w).mp hw;constructor;·intro hx;apply KV.2.2.2;apply(T.ah w (T.lines.symm (some (none,0)))).mp;simpa[dr,Â,Å,Ì]using hx
 ·intro hy;apply KV.2.2.1;apply(T.ah w (T.lines.symm (some (some 0,0)))).mp;simpa[dr,Â,Å,Ì]using hy
theorem rg(T:ð F)(W:Á (Ç F)):(ō T W).card=(x9 T W).card:=by apply ua;intro w hw v hv h;change xY (T.points w)=xY (T.points v)at h;apply T.points.injective;rw[gj T W hw,gj T W hv];exact ô (fun z:Ë F=>(ó z:Ç F)) h
theorem t2(P W:Á (Ç F))(T:ð F)(H:ℝ)(NI:W⊆P)(vT:∀l:å F,((P.filter fun p=>Â p l).card:ℝ)≤H):(W.card:ℝ)-3*H≤(ō T W).card:=by
 let A:=P.filter fun p=>Â p (T.lines.symm none);let B:=P.filter fun p=>Â p (T.lines.symm (some (some 0,0)));let C:=P.filter fun p=>Â p (T.lines.symm (some (none,0)));have Ū:W⊆((x9 T W∪A)∪B)∪C:=by
  intro w hw;simp only[Ϟ];by_cases hA:Â w (T.lines.symm none);·exact bz (bz (bn (Ä.mpr ⟨NI hw,hA⟩)))
  by_cases hB:Â w (T.lines.symm (some (some 0,0)));·exact bz (bn (Ä.mpr ⟨NI hw,hB⟩))
  by_cases hC:Â w (T.lines.symm (some (none,0)));·exact bn (Ä.mpr ⟨NI hw,hC⟩)
  exact bz (bz (bz ((CI T W w).mpr ⟨hw,hA,hB,hC⟩)))
 have CV:W.card≤(x9 T W).card+A.card+B.card+C.card:=by
  calc W.card≤(((x9 T W∪A)∪B)∪C).card:=ã Ū
  _≤((x9 T W∪A)∪B).card+C.card:=Χ _ _
  _≤((x9 T W∪A).card+B.card)+C.card:=gV (Χ _ _) _
  _≤(((x9 T W).card+A.card)+B.card)+C.card:=gV (gV (Χ _ _) _) _
 have fb:=(ś (α:=ℝ)).mpr CV;simp only[cK]at fb;have hA:(A.card:ℝ)≤H:=vT (T.lines.symm none);have hB:(B.card:ℝ)≤H:=vT (T.lines.symm (some (some 0,0)));have hC:(C.card:ℝ)≤H:=vT (T.lines.symm (some (none,0)));rw[rg T W];linarith
def ϗ(E:Á F)(a:F):ℕ:=(((E.product E).product (E.product E)).filter (fun p=>p.1.1+a*p.1.2=p.2.1+a*p.2.2)).card
theorem te(x y x' y':F)(hy:y≠y')(a:F):x+a*y=x'+a*y'↔a=(x'-x)/(y-y'):=let _:=í;by
 have FO:x+a*y=x'+a*y'↔a*(y-y')=x'-x:=by
  constructor
  ·intro h;calc a*(y-y')=(x+a*y)-(x'+a*y')+(x'-x):=by ring
   _=x'-x:=by rw[h];ring
  ·intro h;calc x+a*y=(a*(y-y')-(x'-x))+(x'+a*y'):=by ring
   _=x'+a*y':=by rw[h];ring
 exact FO.trans (eq_div_iff (mW.mpr hy)).symm
variable[Ö F]
private theorem qK(x y x' y':F):(∑a:F,if x+a*y=x'+a*y' then(1:ℕ)else 0)+(if y=y' then 1 else 0)=(if x=x'∧y=y' then À F else 0)+1:=by
 by_cases hy:y=y'
 ·subst y';by_cases hx:x=x';·subst x';simp
  ·simp[hx]
 ·simp_rw[te x y x' y' hy];simp[hy]
theorem vn(E:Á F):(∑a:F,ϗ E a)+E.card^3=À F*E.card^2+E.card^4:=by
 let Q:=(E.product E).product (E.product E);have ŭ:(∑a:F,ϗ E a)=∑p∈Q,∑a:F,if p.1.1+a*p.1.2=p.2.1+a*p.2.2 then(1:ℕ)else 0:=by simp only[ϗ,F7,bf];exact Ĵ
 have a6:(∑p∈Q,if p.1.2=p.2.2 then(1:ℕ)else 0)=E.card^3:=by
  dsimp[Q];simp only[By];calc(∑x∈E,∑y∈E,∑x'∈E,∑y'∈E,if y=y' then(1:ℕ)else 0)=∑x∈E,∑y∈E,E.card:=by apply ç rfl;intro x hx;apply ç rfl;intro y hy;simp[hy]
  _=E.card^3:=by simp;ring
 have IC:(∑p∈Q,if p.1.1=p.2.1∧p.1.2=p.2.2 then À F else 0)=À F*E.card^2:=by
  dsimp[Q];simp only[By];calc
  (∑x∈E,∑y∈E,∑x'∈E,∑y'∈E,if x=x'∧y=y' then À F else 0)=∑x∈E,∑y∈E,À F:=by
   apply ç rfl;intro x hx;apply ç rfl;intro y hy;calc
   (∑x'∈E,∑y'∈E,if x=x'∧y=y' then À F else 0)=∑x'∈E,if x=x' then À F else 0:=by
    apply ç rfl;intro x' H6;by_cases L7:x=x';·simp[L7,hy]
    ·simp[L7]
   _=À F:=by simp[hx]
  _=À F*E.card^2:=by simp;ring
 have Gu:(∑p∈Q,(1:ℕ))=E.card^4:=by simp only[ė,ĥ,kH];dsimp[Q];rw[bY,bY];ring
 have qc:(∑p∈Q,((∑a:F,if p.1.1+a*p.1.2=p.2.1+a*p.2.2 then(1:ℕ)else 0)+(if p.1.2=p.2.2 then 1 else 0)))=∑p∈Q,((if p.1.1=p.2.1∧p.1.2=p.2.2 then À F else 0)+1):=by apply ç rfl;intro p hp;exact qK p.1.1 p.1.2 p.2.1 p.2.2
 simp only[Ĥ]at qc;rw[←ŭ,a6,IC,Gu]at qc;exact qc
end Å
namespace Construction
variable{F:Type*}[ē F]
structure Ð(F:Type*)[ē F]where
 xx:F
 xy:F
 yx:F
 yy:F
 aZ:xx*yy-xy*yx≠0
namespace Ð
def determinant(M:Ð F):F:=M.xx*M.yy-M.xy*M.yx
def apply(M:Ð F)(p:Ë F):Ë F:=(M.xx*p.1+M.xy*p.2,M.yx*p.1+M.yy*p.2)
def inverse(M:Ð F)(p:Ë F):Ë F:=((M.yy*p.1-M.xy*p.2)/M.determinant,(M.xx*p.2-M.yx*p.1)/M.determinant)
@[simp]theorem inverse_apply(M:Ð F)(p:Ë F):M.inverse (M.apply p)=p:=by
 have hd:M.determinant≠0:=M.aZ;apply Prod.ext<;>dsimp[inverse,apply];·field_simp[hd];simp only[determinant];ring
 ·field_simp[hd];simp only[determinant];ring
@[simp]theorem E0(M:Ð F)(p:Ë F):M.apply (M.inverse p)=p:=by
 have hd:M.determinant≠0:=M.aZ;apply Prod.ext<;>dsimp[inverse,apply];·field_simp[hd];simp only[determinant];ring
 ·field_simp[hd];simp only[determinant];ring
def toEquiv(M:Ð F):Ë F≃Ë F where toFun:=M.apply;invFun:=M.inverse;left_inv:=M.inverse_apply;right_inv:=M.E0
theorem yb(M:Ð F):č M.apply:=M.toEquiv.injective
@[simp]theorem NY(M:Ð F):M.apply (0,0)=(0,0):=by simp[apply]
def diagonal(a:F)(ha:a≠0):Ð F where xx:=1;xy:=0;yx:=0;yy:=a;aZ:=by simpa using ha
@[simp]theorem Ko(a:F)(ha:a≠0)(p:Ë F):(diagonal a ha).apply p=(p.1,a*p.2):=by simp[diagonal,apply]
def extra(u v:F)(Ľ:u≠v):Ð F where xx:=1;xy:=1;yx:=u;yy:=v;aZ:=by simpa only[jn]using mW.mpr Ľ.symm
@[simp]theorem MB(u v:F)(Ľ:u≠v)(p:Ë F):(extra u v Ľ).apply p=(p.1+p.2,u*p.1+v*p.2):=by simp[extra,apply]
end Ð
section
variable{k:Type*}[ē k]
def km(σ:k→+*F)(p:Ë k):Ë F:=(σ p.1,σ p.2)
theorem tu(σ:k→+*F):č (km σ):=by
 intro p q vP;apply Prod.ext;·exact σ.injective (ô Ϧ vP)
 ·exact σ.injective (ô dK vP)
def ý(σ:k→+*F)(M:Ð F)(b:Ë F)(w:Ë k):Ë F:=b+M.apply (km σ w)
theorem ft(σ:k→+*F)(M:Ð F)(b:Ë F):č (ý σ M b):=by intro p q vP;apply tu σ;apply M.yb;exact add_left_cancel vP
end
def Μ(p:Ë F):Ë F:=(p.1^3,p.2)
def mQ(d z x:F):Ë F:=(x^3,d*x+z)
theorem zw(d z:F)(hd:d≠0):č (mQ d z):=by intro x y h;exact x0 hd (Qu (ô dK h))
variable[ĉ:Ö F]
theorem oG(h:ĵ 3 (À F-1)):ms (fun x:F=>x^3):=by
 classical
  have hU:(ę Fˣ).Coprime 3:=by rw[F6,be];grind
  have ly:=SL hU;apply Ky;intro y;by_cases hy:y=0;·simp_all
  ·obtain⟨u,hu⟩:=ly.surjective (AN y hy);refine⟨u,?_⟩;simpa using ô (fun v:Fˣ=>(v:F)) hu
theorem oH(h:ĵ 3 (À F-1)):ms (Μ:Ë F→Ë F):=by
 have hc:=oG h;constructor;·intro p q vP;have hx:=ô (fun r:Ë F=>r.1) vP;have hy:=ô (fun r:Ë F=>r.2) vP;exact Prod.ext (hc.injective hx) hy
 ·rintro⟨x,y⟩;obtain⟨z,hz⟩:=hc.surjective x;aesop
variable[í:É F]
def ţ(d z:F):Á (Ë F):=Û.image (mQ d z)
@[simp]theorem ts{d z:F}{p:Ë F}:p∈ţ d z↔∃x,mQ d z x=p:=by simp[ţ]
theorem x_(d z:F)(hd:d≠0):(ţ d z).card=À F:=by rw[ţ,Đ _ (zw d z hd),Ğ]
theorem qn(d z:F):ţ d z=(Ñ (some d,z)).image Μ:=by
 ext p;constructor;·aesop
 ·intro hp;obtain⟨q,hq,rfl⟩:=Ø.mp hp;refine ts.mpr ⟨q.1,?_⟩;apply Prod.ext;·rfl
  ·have Md:q.2-d*q.1=z:=(Ė _ _).mp hq;change d*q.1+z=q.2;grind
open Polynomial
def a0(d z:F):Æ F→F[X]|(none,b)=>X^3-C b|(some m,b)=>C d*X+C z-C m*X^3-C b
theorem lH(d z:F)(l:Æ F)(x:F):(a0 d z l).eval x=0↔Å (mQ d z x) l:=let _:=ĉ;let _:=í;by obtain⟨a,b⟩:=l;cases a<;>simp[a0,mQ,uZ]
theorem sP(d z:F)(hd:d≠0)(l:Æ F):a0 d z l≠0:=let _:=ĉ;let _:=í;by obtain⟨a,b⟩:=l;cases a with|none=>intro hp;have hc:=ô (fun p:F[X]=>p.coeff 3) hp;exact(u1:1≠0) (by simp[a0]at hc)|some m=>intro hp;have hc:=ô (fun p:F[X]=>p.coeff 1) hp;exact hd (by simpa[a0]using hc)
theorem oF(d z:F)(l:Æ F):(a0 d z l).natDegree≤3:=let _:=ĉ;let _:=í;by
 apply Ty.mpr;intro n hn;have Pf:n≠0:=by omega
 have Ul:n≠1:=by omega
 have Nh:n≠3:=by omega
 obtain⟨a,b⟩:=l;cases a<;>simp[a0,coeff_C,coeff_X,Pf,Ne.symm Ul,Nh]
theorem eT(d z:F)(hd:d≠0)(l:Æ F):((ţ d z).filter (fun p=>Å p l)).card≤3:=by
 have ŭ:(Û.filter (fun x=>Å (mQ d z x) l)).card≤(a0 d z l).natDegree:=by apply TD;intro x hx;exact(Tz (sP d z hd l)).2 ((lH d z l x).2 (Ä.mp hx).2)
 rw[ţ,sZ];exact(aA.trans ŭ).trans (oF d z l)
theorem mb(d z:F)(hd:d≠0)(l:Æ F):(ţ d z∩Ñ l).card≤3:=by
 have dr:ţ d z∩Ñ l=(ţ d z).filter (fun p=>Å p l):=by ext p;simp
 rw[dr];exact eT d z hd l
theorem vZ(d z:F)(hd:d≠0)(ġ:3<À F)(l:Æ F):ţ d z≠Ñ l:=by
 intro dr;have HJ:(ţ d z).filter (fun p=>Å p l)=ţ d z:=by simp_all
 have Gd:=eT d z hd l;rw[HJ,x_ d z hd]at Gd;omega
theorem sO(h:ĵ 3 (À F-1))(d:F)(p:Ë F):∃! z,p∈ţ d z:=by
 obtain⟨x,hx⟩:=(oG h).surjective p.1;refine⟨p.2-d*x,?_,?_⟩
 ·refine ts.mpr ⟨x,?_⟩;apply Prod.ext;·exact hx
  ·change d*x+(p.2-d*x)=p.2;ring
 ·intro z hz;obtain⟨y,hy⟩:=ts.mp hz;have QE:=(oG h).injective ((ô Ϧ hy).trans hx.symm);subst y;apply E6.mpr;simpa[mQ,E8]using ô dK hy
theorem uT(h:ĵ 3 (À F-1))(d:F)(p:Ë F):(Û.filter (fun z=>p∈ţ d z)).card=1:=by obtain⟨z,hz,hu⟩:=sO h d p;apply Finset.card_eq_one.mpr;refine⟨z,?_⟩;grind
theorem gD{p:ℕ}[Kz p.Prime](wD:p%3=2):ĵ 3 (À (Az p)-1):=by rw[GT];apply Nat.prime_three.coprime_iff_not_dvd.mpr;omega
end Construction
namespace Å
open scoped Pointwise
variable{F:Type*}[ē F][É F]
private lemma fG{B:Á F}{x:F}(hx:x∈B-B):-x∈B-B:=by rcases aT.mp hx with⟨u,hu,v,hv,rfl⟩;exact aT.mpr ⟨v,hv,u,hu,by ring⟩
theorem wn{B T U V:Á F}{a b:F}(ha:a•B⊆T+(B-B))(hb:b•B⊆U+(B-B))(hH:(B-B)+(B-B)⊆V+(B-B)):(a+b)•B⊆(T+U+V)+(B-B):=by
 intro z hz;rcases ļ.mp hz with⟨x,hx,rfl⟩;rcases ϒ.mp (ha (ž hx))with⟨t,ht,h,hh,MC⟩;rcases ϒ.mp (hb (ž hx))with⟨u,hu,k,hk,Qr⟩;change t+h=a*x at MC;change u+k=b*x at Qr;rcases ϒ.mp (hH (dL hh hk))with⟨v,hv,d,hd,Qq⟩;refine ϒ.mpr ⟨t+u+v,dL (dL ht hu) hv,d,hd,?_⟩;change t+u+v+d=(a+b)*x;calc t+u+v+d=t+u+(v+d):=by ring
 _=t+u+(h+k):=by rw[Qq]
 _=(t+h)+(u+k):=by ring
 _=(a+b)*x:=by rw[MC,Qr];ring
theorem wk{B T U V:Á F}{a b:F}(ha:a•B⊆T+(B-B))(hb:b•B⊆U+(B-B))(hH:(B-B)+(B-B)⊆V+(B-B)):(a-b)•B⊆(T-U+V)+(B-B):=by
 intro z hz;rcases ļ.mp hz with⟨x,hx,rfl⟩;rcases ϒ.mp (ha (ž hx))with⟨t,ht,h,hh,MC⟩;rcases ϒ.mp (hb (ž hx))with⟨u,hu,k,hk,Qr⟩;change t+h=a*x at MC;change u+k=b*x at Qr;rcases ϒ.mp (hH (dL hh (fG hk)))with⟨v,hv,d,hd,Qq⟩;refine ϒ.mpr ⟨t-u+v,dL (t9 ht hu) hv,d,hd,?_⟩;change t-u+v+d=(a-b)*x;calc t-u+v+d=t-u+(v+d):=by ring
 _=t-u+(h+-k):=by rw[Qq]
 _=(t+h)-(u+k):=by ring
 _=(a-b)*x:=by rw[MC,Qr];ring
theorem wl{B T:Á F}{a:F}(ha:a•B⊆T+(B-B)):(-a)•B⊆(-T)+(B-B):=by
 intro z hz;rcases ļ.mp hz with⟨x,hx,rfl⟩;rcases ϒ.mp (ha (ž hx))with⟨t,ht,h,hh,MC⟩;change t+h=a*x at MC;refine ϒ.mpr ⟨-t,Finset.neg_mem_neg ht,-h,fG hh,?_⟩;change-t+-h=(-a)*x;calc-t+-h=-(t+h):=by ring
 _=-(a*x):=by rw[MC]
 _=(-a)*x:=by ring
theorem wm{B T U V:Á F}{a b:F}(ha:a•B⊆T+(B-B))(hb:b•B⊆U+(B-B))(hH:(B-B)+(B-B)⊆V+(B-B)):(a*b)•B⊆(a•U+T-T+V)+(B-B):=by
 intro z hz;rcases ļ.mp hz with⟨x,hx,rfl⟩;rcases ϒ.mp (hb (ž hx))with⟨u,hu,h,hh,Tw⟩;rcases aT.mp hh with⟨y,hy,w,hw,rfl⟩;change u+(y-w)=b*x at Tw;rcases ϒ.mp (ha (ž hy))with⟨He,OQ,CO,Ps,Qp⟩;rcases ϒ.mp (ha (ž hw))with⟨Hd,OP,BT,Pr,Qo⟩;change He+CO=a*y at Qp;change Hd+BT=a*w at Qo;rcases ϒ.mp (hH (dL Ps (fG Pr)))with⟨v,hv,d,hd,Qq⟩;have U1:a*u∈a•U:=ļ.mpr ⟨u,hu,rfl⟩;refine ϒ.mpr ⟨a*u+He-Hd+v,?_,d,hd,?_⟩;·exact dL (t9 (dL U1 OQ) OP) hv
 ·change a*u+He-Hd+v+d=(a*b)*x;calc a*u+He-Hd+v+d=a*u+(He-Hd)+(v+d):=by ring
  _=a*u+(He-Hd)+(CO+-BT):=by rw[Qq]
  _=a*u+((He+CO)-(Hd+BT)):=by ring
  _=a*u+(a*y-a*w):=by rw[Qp,Qo]
  _=a*(u+(y-w)):=by ring
  _=(a*b)*x:=by rw[Tw];ring
theorem qL(B:Á F){a:F}(ha:a≠0):(-a⁻¹)•(a•B-B)=a⁻¹•B-B:=by
 have H7(u v:F):(-a⁻¹)•(a•u-v)=a⁻¹•v-u:=by
  change(-a⁻¹)*(a*u-v)=a⁻¹*v-u;calc(-a⁻¹)*(a*u-v)=a⁻¹*v-(a⁻¹*a)*u:=by ring
  _=a⁻¹*v-u:=by rw[inv_mul_cancel₀ ha,jn]
 ext z;constructor;·intro hz;rcases ļ.mp hz with⟨w,hw,rfl⟩;rcases aT.mp hw with⟨u,hu,v,hv,rfl⟩;rcases ļ.mp hu with⟨x,hx,rfl⟩;exact aT.mpr ⟨a⁻¹•v,ļ.mpr ⟨v,hv,rfl⟩,x,hx,(H7 x v).symm⟩
 ·intro hz;rcases aT.mp hz with⟨u,hu,v,hv,rfl⟩;rcases ļ.mp hu with⟨x,hx,rfl⟩;refine ļ.mpr ⟨a•v-x,?_,H7 v x⟩;exact aT.mpr ⟨a•v,ļ.mpr ⟨v,hv,rfl⟩,x,hx,rfl⟩
def Ϩ(E:Á F):Á F:=((E-E)×ˢ((E-E).erase 0)).image (fun z=>z.1/z.2)
def b3(E:Á F)(c:F):Á F:=E+E.image (fun x=>c*x)
theorem ET{E:Á F}{c z:F}:z∈b3 E c↔∃x∈E,∃y∈E,x+c*y=z:=by
 constructor;·intro hz;obtain⟨x,hx,w,hw,QD⟩:=ϒ.mp hz;obtain⟨y,hy,rfl⟩:=Ø.mp hw;exact⟨x,hx,y,hy,QD⟩
 ·rintro⟨x,hx,y,hy,rfl⟩;exact ϒ.mpr ⟨x,hx,c*y,Ø.mpr ⟨y,hy,rfl⟩,rfl⟩
theorem eH{E:Á F}{c:F}:c∈Ϩ E↔∃x∈E,∃x'∈E,∃y∈E,∃y'∈E,y≠y'∧(x-x')/(y-y')=c:=by
 constructor;·intro hc;obtain⟨⟨u,v⟩,Ľ,MX⟩:=Ø.mp hc;obtain⟨hu,hv⟩:=İ.mp Ľ;obtain⟨Rz,hv⟩:=ſ.mp hv;obtain⟨x,hx,x',H6,rfl⟩:=aT.mp hu;obtain⟨y,hy,y',Il,rfl⟩:=aT.mp hv;exact⟨x,hx,x',H6,y,hy,y',Il,mW.mp Rz,MX⟩
 ·rintro⟨x,hx,x',H6,y,hy,y',Il,DZ,x8⟩;apply Ø.mpr;refine⟨(x-x',y-y'),İ.mpr ⟨?_,?_⟩,x8⟩;·exact aT.mpr ⟨x,hx,x',H6,rfl⟩
  ·exact ſ.mpr ⟨mW.mpr DZ,aT.mpr ⟨y,hy,y',Il,rfl⟩⟩
theorem uA{E:Á F}{c:F}{x y x' y':F}(hx:x∈E)(hy:y∈E)(H6:x'∈E)(Il:y'∈E)(r_:(x,y)≠(x',y'))(dr:x+c*y=x'+c*y'):c∈Ϩ E:=by
 have DZ:y≠y':=by
  intro h;apply r_;apply Prod.ext;·exact Qu (by simpa only[h]using dr)
  ·exact h
 apply eH.mpr;refine⟨x',H6,x,hx,y,hy,y',Il,DZ,?_⟩;apply(div_eq_iff (mW.mpr DZ)).mpr;calc x'-x=(x'+c*y')-(x+c*y'):=by ring
 _=(x+c*y)-(x+c*y'):=by rw[dr]
 _=c*(y-y'):=by ring
theorem fz{E:Á F}{c:F}(ġ:(b3 E c).card<E.card^2):c∈Ϩ E:=by
 have NC:(b3 E c).card<(E×ˢE).card:=by simpa only[bY,gE]using ġ
 obtain⟨z,hz,z',Rl,r_,dr⟩:=Finset.exists_ne_map_eq_of_card_lt_of_maps_to NC (f:=fun z:F×F=>z.1+c*z.2) (by intro z hz;have OC:=İ.mp hz;exact ET.mpr ⟨z.1,OC.1,z.2,OC.2,rfl⟩);have OC:=İ.mp hz;have OB:=İ.mp Rl;exact uA OC.1 OC.2 OB.1 OB.2 r_ dr
theorem u3{E:Á F}(hE:2≤E.card):(0:F)∈Ϩ E:=by obtain⟨x,hx,y,hy,uC⟩:=t_.mp hE;exact eH.mpr ⟨x,hx,x,hx,x,hx,y,hy,uC,by simp⟩
theorem CG{E:Á F}(hE:2≤E.card):(1:F)∈Ϩ E:=by obtain⟨x,hx,y,hy,uC⟩:=t_.mp hE;exact eH.mpr ⟨x,hx,y,hy,x,hx,y,hy,uC,div_self (mW.mpr uC)⟩
theorem CH{E:Á F}{c:F}(hc:c∈Ϩ E):-c∈Ϩ E:=by obtain⟨x,hx,x',H6,y,hy,y',Il,DZ,x8⟩:=eH.mp hc;apply eH.mpr;refine⟨x',H6,x,hx,y,hy,y',Il,DZ,?_⟩;rw[←VS x x',neg_div,x8]
theorem CJ{E:Á F}{c:F}(hE:2≤E.card)(hc:c∈Ϩ E):c⁻¹∈Ϩ E:=by
 by_cases I8:c=0;·simpa only[I8,inv_zero]using u3 hE
 obtain⟨x,hx,x',H6,y,hy,y',Il,DZ,x8⟩:=eH.mp hc;have Rp:x≠x':=by intro h;apply I8;simpa only[h,Aw,SG]using x8.symm
 exact eH.mpr ⟨y,hy,y',Il,x,hx,x',H6,Rp,by simpa only[VV]using ô Inv.inv x8⟩
def AD(E:Á F)(hE:2≤E.card)(HK:∀r∈Ϩ E,∀r'∈Ϩ E,(b3 E (r+r')).card<E.card^2)(q2:∀r∈Ϩ E,∀r'∈Ϩ E,(b3 E (r*r')).card<E.card^2):la F where carrier:=(Ϩ E:VW F);zero_mem':=u3 hE;one_mem':=CG hE;add_mem':=fun hr M7=>fz (HK _ hr _ M7);mul_mem':=fun hr M7=>fz (q2 _ hr _ M7);neg_mem':=fun hc=>CH hc;inv_mem':=fun _ hc=>CJ hE hc
@[simp]theorem H4(E:Á F)(hE:2≤E.card)(HK:∀r∈Ϩ E,∀r'∈Ϩ E,(b3 E (r+r')).card<E.card^2)(q2:∀r∈Ϩ E,∀r'∈Ϩ E,(b3 E (r*r')).card<E.card^2)(x:F):x∈AD E hE HK q2↔x∈Ϩ E:=Iff.rfl
theorem yL{E:Á F}(hE:2≤E.card):E.card≤(Ϩ E).card:=by
 obtain⟨x₀,L6,x₁,OF,r_⟩:=t_.mp hE;have oq:x₁-x₀≠0:=mW.mpr r_.symm;apply ŀ (fun x=>(x-x₀)/(x₁-x₀));·intro x hx;exact eH.mpr ⟨x,hx,x₀,L6,x₁,OF,x₀,L6,r_.symm,rfl⟩
 ·intro x hx y hy dr;have hd:x-x₀=y-x₀:=(IN oq).mp dr;calc x=(x-x₀)+x₀:=(xZ x x₀).symm
  _=(y-x₀)+x₀:=by rw[hd]
  _=y:=xZ y x₀
end Å
namespace à
theorem fJ(n k:ℕ)(h:2*k≤n):((n:ℝ)/2)^k≤(n.descFactorial k:ℝ):=by
 have hk:k≤n:=(HT k (by decide:0<2)).trans h;have Uq:k≤n+1:=hk.trans (IU n);have hr:(2:ℝ)*k≤n:=by exact_mod_cast h
 have bk:(n:ℝ)/2≤((n+1-k:ℕ):ℝ):=by rw[jH Uq,cK,fs];linarith
 calc((n:ℝ)/2)^k≤(((n+1-k:ℕ):ℝ))^k:=ď (by positivity) bk k
 _≤(n.descFactorial k:ℝ):=by exact_mod_cast Nat.pow_sub_le_descFactorial n k
theorem uB(m D R t h:ℕ)(hm:0< m)(Į:4*h≤ m):(t:ℝ)^(2*h)*((m:ℝ)*D*R)^h/(m.descFactorial (2*h):ℝ)≤(4*(D:ℝ)*(t:ℝ)^2*R/m)^h:=by
 have JQ:(0:ℝ)< m:=by exact_mod_cast hm
 have oq:((m:ℝ)/2)^(2*h)≤(m.descFactorial (2*h):ℝ):=fJ m (2*h) (by simpa only[←Om]using Į);have BZ:0<((m:ℝ)/2)^(2*h):=by positivity
 calc _≤(t:ℝ)^(2*h)*((m:ℝ)*D*R)^h/(((m:ℝ)/2)^(2*h)):=nJ (by positivity) BZ oq
 _=((t:ℝ)^2*((m:ℝ)*D*R)/((m:ℝ)/2)^2)^h:=by simp only[div_pow,w9,Dj]
 _=_:=by congr 1;field_simp;ring
theorem tJ(R N D t h:ℕ)(hR:0<R)(hN:0<N)(B_:2*h≤R)(B':2*h≤N):(t:ℝ)^(2*h)*((D:ℝ)*N)^h/((R.descFactorial h:ℝ)*(N.descFactorial h:ℝ))≤(4*(D:ℝ)*(t:ℝ)^2/R)^h:=by
 have V7:(0:ℝ)<R:=by exact_mod_cast hR
 have V9:(0:ℝ)<N:=by exact_mod_cast hN
 have oq:((R:ℝ)/2)^h*((N:ℝ)/2)^h≤(R.descFactorial h:ℝ)*(N.descFactorial h:ℝ):=qw (fJ R h B_) (fJ N h B') (by positivity) (by positivity);have BZ:0<((R:ℝ)/2)^h*((N:ℝ)/2)^h:=by positivity
 calc _≤(t:ℝ)^(2*h)*((D:ℝ)*N)^h/(((R:ℝ)/2)^h*((N:ℝ)/2)^h):=nJ (by positivity) BZ oq
 _=((t:ℝ)^2*((D:ℝ)*N)/(((R:ℝ)/2)*((N:ℝ)/2)))^h:=by simp only[div_pow,w9,Dj]
 _=_:=by congr 1;field_simp;ring
private theorem rM(m:ℕ)(hm:2≤ m):(m:ℝ)^2/2≤(m.descFactorial 2:ℝ):=by
 have Up:1≤ m:=(by decide:1≤2).trans hm;have JQ:(2:ℝ)≤ m:=by exact_mod_cast hm
 have oo:(m:ℝ)/2≤(m:ℝ)-1:=by linarith
 have q2:=Î oo (Ù m);have op:m.descFactorial 2=(m-1)*m:=by simpa only[Nat.descFactorial_one]using HU m 1
 rw[op,Ŏ,jH Up,fs];nlinarith only[q2]
private theorem q5(m j:ℕ)(h:2*j≤ m):(m:ℝ)/2≤((m-j:ℕ):ℝ):=by
 have Ur:j≤ m:=(HT j (by decide:0<2)).trans h;have hR:(2:ℝ)*j≤ m:=by exact_mod_cast h
 rw[jH Ur];linarith
theorem p7(m D R t h K:ℕ)(P δ:ℝ)(hm:4≤ m)(ho:0<δ)(Į:4*h≤ m)(hP:0≤P):2*P/(δ*(m.descFactorial 2:ℝ))+((2*t).descFactorial 2:ℝ)*R/((m-1:ℕ):ℝ)+((2*t).descFactorial 3:ℝ)*R/((m-2:ℕ):ℝ)+(K:ℝ)*(t:ℝ)^(2*h)*((m*D*R:ℕ):ℝ)^h/(m.descFactorial (2*h):ℝ)≤4*P/(δ*(m:ℝ)^2)+8*(t:ℝ)^2*R/m+16*(t:ℝ)^3*R/m+(K:ℝ)*(4*(D:ℝ)*(t:ℝ)^2*R/m)^h:=by
 have De:0< m:=Ă (by decide:0<4) hm;have JQ:(0:ℝ)< m:=by exact_mod_cast De
 have JK:δ*((m:ℝ)^2/2)≤δ*(m.descFactorial 2:ℝ):=Í (rM m ((by decide:2≤4).trans hm)) ho.le;have AK:2*P/(δ*(m.descFactorial 2:ℝ))≤4*P/(δ*(m:ℝ)^2):=by
  calc _≤2*P/(δ*((m:ℝ)^2/2)):=nJ (by positivity) (by positivity) JK
  _=_:=by field_simp[ho.ne',JQ.ne'];ring
 have Gt:((2*t).descFactorial 2:ℝ)≤4*(t:ℝ)^2:=by
  calc _≤((2*t:ℕ):ℝ)^2:=by exact_mod_cast nG (2*t) 2
  _=_:=by rw[Ŏ,qx];ring
 have MY:((2*t).descFactorial 3:ℝ)≤8*(t:ℝ)^3:=by
  calc _≤((2*t:ℕ):ℝ)^3:=by exact_mod_cast nG (2*t) 3
  _=_:=by rw[Ŏ,qx];ring
 have OU:(m:ℝ)/2≤((m-1:ℕ):ℝ):=q5 m 1 ((by decide:2*1≤4).trans hm);have OT:(m:ℝ)/2≤((m-2:ℕ):ℝ):=q5 m 2 hm;have s3:((2*t).descFactorial 2:ℝ)*R/((m-1:ℕ):ℝ)≤8*(t:ℝ)^2*R/m:=by
  calc _≤(4*(t:ℝ)^2*R)/((m:ℝ)/2):=t8 (by positivity) (Î Gt (Ù R)) (by positivity) OU
  _=_:=by field_simp[JQ.ne'];ring
 have m9:((2*t).descFactorial 3:ℝ)*R/((m-2:ℕ):ℝ)≤16*(t:ℝ)^3*R/m:=by
  calc _≤(8*(t:ℝ)^3*R)/((m:ℝ)/2):=t8 (by positivity) (Î MY (Ù R)) (by positivity) OT
  _=_:=by field_simp[JQ.ne'];ring
 have iI:(K:ℝ)*(t:ℝ)^(2*h)*((m*D*R:ℕ):ℝ)^h/(m.descFactorial (2*h):ℝ)≤(K:ℝ)*(4*(D:ℝ)*(t:ℝ)^2*R/m)^h:=by simpa only[Ŏ,a1,zJ]using Í (uB m D R t h De Į) (Ù K)
 exact Ž (Ž (Ž AK s3) m9) iI
theorem q3(R N D t h K:ℕ)(hR:0<R)(hN:0<N)(B_:2*h≤R)(B':2*h≤N):(K:ℝ)*(t.descFactorial h:ℝ)^2*((D*N:ℕ):ℝ)^h/((R.descFactorial h:ℝ)*(N.descFactorial h:ℝ))≤(K:ℝ)*(4*(D:ℝ)*(t:ℝ)^2/R)^h:=by
 have Py:(t.descFactorial h:ℝ)≤(t:ℝ)^h:=by exact_mod_cast nG t h
 have Nw:(t.descFactorial h:ℝ)^2≤(t:ℝ)^(2*h):=(ď (Ù _) Py 2).trans_eq (pow_mul' (t:ℝ) 2 h).symm;have CU:(t.descFactorial h:ℝ)^2*((D:ℝ)*N)^h≤(t:ℝ)^(2*h)*((D:ℝ)*N)^h:=Î Nw (by positivity);have cN:(t.descFactorial h:ℝ)^2*((D:ℝ)*N)^h/((R.descFactorial h:ℝ)*(N.descFactorial h:ℝ))≤(4*(D:ℝ)*(t:ℝ)^2/R)^h:=(Ę CU (ą (Ù _) (Ù _))).trans (tJ R N D t h hR hN B_ B');simpa only[Ŏ,a1,zJ]using Í cN (Ù K)
private theorem tv:Ĉ (1/4:ℝ)≤-1:=by
 have Ta:(1:ℝ)≤Ĉ 4:=by have h:=Real.le_log_one_add_of_nonneg (x:=3) (by norm_num);norm_num at h;linarith
 rw[Of,Real.log_inv];linarith
theorem f1(q:ℕ)(hq:2≤q):(1/4:ℝ)≤(1-1/(q:ℝ))^(q-1):=by
 have N9:1≤q:=mX (by decide:1≤2) hq;have S7:(2:ℝ)≤q:=by exact_mod_cast hq
 have D7:(0:ℝ)<q:=by linarith
 have DE:(0:ℝ)<(q:ℝ)-1:=by linarith
 have bk:1-1/(q:ℝ)=((q:ℝ)-1)/(q:ℝ):=by field_simp[D7.ne']
 have hb:(0:ℝ)<1-1/(q:ℝ):=by rw[bk];exact kJ DE D7
 have OO:((q-1:ℕ):ℝ)*(1-(1-1/(q:ℝ))⁻¹)=-1:=by rw[jH N9,fs,bk,VV];field_simp[DE.ne'];ring
 have B2:=Í (DM hb) (Ù (q-1):(0:ℝ)≤((q-1:ℕ):ℝ));rw[OO]at B2;apply(Real.log_le_log_iff (by norm_num:(0:ℝ)<1/4) (gF hb (q-1))).mp;rw[Dk];exact tv.trans B2
theorem sC(q n:ℕ)(hq:2≤q)(hn:n≤q-1):(1/4:ℝ)≤(1-1/(q:ℝ))^n:=by
 have S7:(2:ℝ)≤q:=by exact_mod_cast hq
 have D7:(0:ℝ)<q:=by linarith
 have Le:1/(q:ℝ)≤1:=(div_le_one D7).2 (by linarith);have NF:(0:ℝ)≤1-1/(q:ℝ):=Br.mpr Le;have UY:1-1/(q:ℝ)≤1:=by have om:(0:ℝ)≤1/(q:ℝ):=c5 (by norm_num) D7.le;linarith
 exact(f1 q hq).trans (u0 NF UY hn)
theorem lU(q:ℕ)(hq:2≤q):(1/4:ℝ)≤(1-1/(q:ℝ))^(q-2):=sC q (q-2) hq (Jf (by decide:1≤2) q)
theorem rA(q:ℕ)(hq:2≤q):(q:ℝ)/4≤(q:ℝ)*(1-1/(q:ℝ))^(q-2):=by have h:=Í (lU q hq) (Ù q:(0:ℝ)≤q);simpa only[Wg]using h
end à
namespace ċ
variable{V ι:Type*}[É V][É ι]
structure Ġ(G:kD V)(ì:V→ι)(J:Á ι)(c8:ι)(k:ℕ)where
 x:ℕ→V
 y:ℕ→Á V
 nonempty:∀a,a<k→(y a).Nonempty
 disjoint:∀a,a<k→∀b,b<k→a≠b→c_ (y a) (y b)
 BM:∃U,Ŀ G ì J U∧∀a,a<k→ŗ G (x a) U=y a
 minimal:∀a,a<k→∀U,Ŀ G ì J U→(∀b,b<a→ŗ G (x b) U=y b)→(y a).card≤(ŗ G (x a) U).card
 origin:∀a,a<k→ì (x a)=c8∨∃b,b<a∧∃v∈y b,ì (x a)=ì v
namespace Ġ
variable{G:kD V}{ì:V→ι}{J:Á ι}{c8:ι}{k:ℕ}
def jj(t:Ġ G ì J c8 k):Á V:=(aK k).image t.x
def ay(t:Ġ G ì J c8 k):Á V:=(aK k).biUnion t.y
def indices(t:Ġ G ì J c8 k):Á ι:=insert c8 (t.ay.image ì)
def vertices(t:Ġ G ì J c8 k):Á V:=t.jj∪t.ay
@[simp]theorem lZ{t:Ġ G ì J c8 k}{v:V}:v∈t.ay↔∃a,a<k∧v∈t.y a:=by simp[ay]
@[simp]theorem AG{t:Ġ G ì J c8 k}{v:V}:v∈t.jj↔∃a,a<k∧t.x a=v:=by simp[jj]
def empty(v:V){U:Á V}(hU:Ŀ G ì J U):Ġ G ì J c8 0 where
 x:=fun _=>v;y:=fun _=>∅;nonempty:=by simp
 disjoint:=by simp
 BM:=⟨U,hU,by simp⟩;minimal:=by simp
 origin:=by simp
end Ġ
theorem yY{G:kD V}{ì:V→ι}{J:Á ι}{U:Á V}{x y:V}(hU:Ŀ G ì J U)(hy:y∈U)(gy:ì x=ì y)(GC:∀z∈U,¬G.Adj x z):Ŀ G ì J (insert x (U.erase y)):=by
 rcases hU with⟨R4,tH,JU⟩;refine⟨?_,?_,?_⟩
 ·intro a ha b hb;rcases ŏ.mp ha with G5|z1
  ·rcases ŏ.mp hb with ND|vc;·rw[G5,ND];exact G.irrefl
   ·rw[G5];exact GC b (an vc)
  ·rcases ŏ.mp hb with ND|vc;·rw[ND];intro tO;exact GC a (an z1) tO.symm
   ·exact R4 a (an z1) b (an vc)
 ·intro a ha b hb tO;rcases ŏ.mp ha with G5|z1
  ·rcases ŏ.mp hb with ND|vc;·exact G5.trans ND.symm
   ·have QZ:b=y:=tH (an vc) hy (tO.symm.trans ((ô ì G5).trans gy));exact E' ((ſ.mp vc).1 QZ)
  ·rcases ŏ.mp hb with ND|vc;·have UZ:a=y:=tH (an z1) hy (tO.trans ((ô ì ND).trans gy));exact E' ((ſ.mp z1).1 UZ)
   ·exact tH (an z1) (an vc) tO
 ·rw[←JU];ext i;constructor
  ·intro hi;rcases Ø.mp hi with⟨z,hz,Oz⟩;rcases ŏ.mp hz with rfl|hz;·exact Ø.mpr ⟨y,hy,gy.symm.trans Oz⟩
   ·exact Ø.mpr ⟨z,an hz,Oz⟩
  ·intro hi;rcases Ø.mp hi with⟨z,hz,Oz⟩;by_cases TI:z=y;·subst z;exact Ø.mpr ⟨x,oP x _,gy.trans Oz⟩
   ·exact Ø.mpr ⟨z,gG (ſ.mpr ⟨TI,hz⟩),Oz⟩
theorem qS(G:kD V)(a x y:V)(U:Á V)(G5:¬G.Adj a x):ŗ G a (insert x (U.erase y))=(ŗ G a U).erase y:=by
 ext z;simp only[eq,ŏ,ſ];constructor
 ·rintro⟨hz,Tm⟩;rcases hz with rfl|hz;·exact(G5 Tm).elim
  ·exact⟨hz.1,hz.2,Tm⟩
 ·intro hz;exact⟨bn ⟨hz.1,hz.2.1⟩,hz.2.2⟩
theorem mG(G:kD V)(a x y:V)(U:Á V)(G5:¬G.Adj a x)(hy:y∉ŗ G a U):ŗ G a (insert x (U.erase y))=ŗ G a U:=by rw[qS G a x y U G5,Finset.erase_eq_of_notMem hy]
theorem rY(G:kD V)(a x y:V)(U:Á V)(G5:¬G.Adj a x)(hy:y∈ŗ G a U):(ŗ G a (insert x (U.erase y))).card<(ŗ G a U).card:=by rw[qS G a x y U G5];exact s6 hy
end ċ
namespace Construction
variable{F:Type*}[ē F][Ö F][É F]
theorem cp{l m:Æ F}(Cq:l≠m):(Ñ l∩Ñ m).card≤1:=by apply cA.mpr;intro x hx y hy;exact Ļ Cq ((Ė _ _).mp (Þ.mp hx).1) ((Ė _ _).mp (Þ.mp hx).2) ((Ė _ _).mp (Þ.mp hy).1) ((Ė _ _).mp (Þ.mp hy).2)
theorem el(X:Á (Ë F))(L:Á (Æ F))(p:Ç F)(Ģ:Æ F)(Ū:∀x∈X,∃l∈L,Å x l)(l4:Â p (some Ģ))(bZ:Ģ∉L):(X∩Ñ Ģ).card≤1+(L\û p).card:=by
 classical
  let T:=X∩Ñ Ģ;let A:=T.filter fun x=>ó x=p;let R:=L\û p;have hA:A.card≤1:=by apply cA.mpr;intro x hx y hy;exact rk ((Ä.mp hx).2.trans (Ä.mp hy).2.symm)
  have EW:∀m∈R,(T∩Ñ m).card≤1:=by intro m hm;have Ml:m∈L:=(Ą.mp hm).1;have r_:Ģ≠m:=fun dr=>bZ (dr.symm▸Ml);apply mX (ã ?_) (cp r_);intro x hx;exact Þ.mpr ⟨(Þ.mp (Þ.mp hx).1).2,(Þ.mp hx).2⟩
  have bA:T⊆A∪R.biUnion (fun m=>T∩Ñ m):=by
   intro x hx;have TR:x∈X:=(Þ.mp hx).1;have Jt:Å x Ģ:=(Ė _ _).mp (Þ.mp hx).2;obtain⟨m,Ml,QG⟩:=Ū x TR;by_cases S':m∈û p
   ·have OG:ó x=p:=by by_contra r_;have dr:Ģ=m:=ς r_ Jt l4 QG ((Ű _ _).mp S');exact bZ (dr.symm▸Ml)
    exact fy _ (Ä.mpr ⟨hx,OG⟩)
   ·apply bM;exact Ď.mpr ⟨m,Ą.mpr ⟨Ml,S'⟩,Þ.mpr ⟨hx,(Ė _ _).mpr QG⟩⟩
  calc(X∩Ñ Ģ).card=T.card:=rfl
  _≤(A∪R.biUnion (fun m=>T∩Ñ m)).card:=ã bA
  _≤A.card+(R.biUnion (fun m=>T∩Ñ m)).card:=Χ _ _
  _≤1+∑m∈R,(T∩Ñ m).card:=v_ hA ř
  _≤1+∑_m∈R,1:=Cn (Ô EW) 1
  _=1+(L\û p).card:=by simp[R]
theorem qU(X:Á (Ë F))(L:Á (Æ F))(p:Ç F)(Ģ:Æ F)(Ū:∀x∈X,∃l∈L,Å x l)(l4:Â p (some Ģ))(D':1+(L\û p).card<(X∩Ñ Ģ).card):Ģ∈L:=by by_contra bZ;exact(Kq D') (el X L p Ģ Ū l4 bZ)
end Construction
section
variable{F:Type*}[ag:ē F][Ö F][í:É F]
@[simp]theorem iR:À (Ë F)=À F^2:=let _:=ag;let _:=í;by simp only[Ë,au,gE]
@[simp]theorem ie:À (Õ F)=À F+1:=let _:=ag;let _:=í;by exact sf
@[simp]theorem r0:À (Æ F)=À F*(À F+1):=by simp only[Æ,au,ie,jG]
@[simp]theorem GR:À (Ç F)=À F^2+À F+1:=by simp only[Ç,IW,iR,ie,Nat.add_assoc]
@[simp]theorem G6:À (å F)=À F^2+À F+1:=by simp only[å,sf,r0,Nat.mul_add,w',gE]
def DV(l:Æ F):F≃↥(Ñ l):=by
 rcases l with⟨d,b⟩;cases d with
 |none=>
  refine{toFun:=fun t=>⟨(b,t),by simp[Å,Ì]⟩,invFun:=fun p=>p.val.2,left_inv:=fun _=>rfl,right_inv:=?_};intro p;apply Subtype.ext;apply Prod.ext;·have hp:=(Ė p.val (none,b)).mp p.property;change p.val.1=b at hp;exact hp.symm
  ·rfl
 |some a=>
  refine{toFun:=fun t=>⟨(t,b+a*t),by simp[Å,Ì]⟩,invFun:=fun p=>p.val.1,left_inv:=fun _=>rfl,right_inv:=?_};intro p;apply Subtype.ext;apply Prod.ext;·rfl
  ·have hp:=(Ė p.val (some a,b)).mp p.property;change p.val.2-a*p.val.1=b at hp;simpa only[xZ]using(ô (fun u:F=>u+a*p.val.1) hp).symm
@[simp]theorem cq(l:Æ F):(Ñ l).card=À F:=by simpa only[Ĺ]using(mZ (DV l)).symm
theorem yK(d:Õ F)(b:F):(Û.filter (fun p:Ë F=>Ì d p=b)).card=À F:=cq (d,b)
def w6(p:Ë F):Õ F≃↥(û (ó p))where toFun d:=⟨į d p,by simp⟩;invFun l:=l.val.1;left_inv _:=rfl;right_inv l:=by apply Subtype.ext;have hl:Å p l.val:=(Ű (ó p) l.val).mp l.property;exact(eL hl).symm
def uY(d:Õ F):F≃↥(û (ä d))where
 toFun b:=⟨(d,b),by simp⟩;invFun l:=l.val.2;left_inv _:=rfl;right_inv l:=by
  apply Subtype.ext;apply Prod.ext;·exact(Ű (ä d) l.val).mp l.property
  ·rfl
@[simp]theorem dU(p:Ë F):(û (ó p)).card=À F+1:=by simpa only[Ĺ,ie]using(mZ (w6 p)).symm
@[simp]theorem c2(d:Õ F):(û (ä d)).card=À F:=by simpa only[Ĺ]using(mZ (uY d)).symm
theorem um(l:Æ F):d6 (some l)=(Ñ l).disjSum {l.1}:=by ext p;cases p with|inl p=>simp|inr d=>simp
theorem un:d6 (none:å F)=(∅:Á (Ë F)).disjSum (Û:Á (Õ F)):=by ext p;cases p with|inl p=>simp|inr d=>simp
theorem wu(p:Ë F):g7 (ó p)=(û (ó p)).map KI:=by ext l;cases l with|none=>simp[KM]|some l=>simp[KM]
theorem ul(d:Õ F):g7 (ä d)=(û (ä d)).insertNone:=by ext l;cases l with|none=>simp|some l=>simp
@[simp]theorem EI(l:å F):(d6 l).card=À F+1:=by cases l with|none=>rw[un,HZ,bg,Ğ,ie,Nat.zero_add]|some l=>rw[um,HZ,cq,GX]
@[simp]theorem Gg(p:Ç F):(g7 p).card=À F+1:=by cases p with|inl p=>rw[wu,Finset.card_map,dU]|inr d=>rw[ul,Finset.card_insertNone,c2]
end
namespace à
open scoped Classical
variable{F:Type*}[ag:ē F][ĉ:Ö F][í:É F]
abbrev ŉ(F:Type*)(t:ℕ):=(õ t⊕õ t)↪Æ F
def Ĝ{t:ℕ}(a:ŉ F t):Á (Ë F):=Û.filter fun x=>∃i j,Å x (a (ó i))∧Å x (a (ä j))
def mr{t:ℕ}(a:ŉ F t):Prop:=∀i j,∃x,Å x (a (ó i))∧Å x (a (ä j))
def ũ{t:ℕ}(a:ŉ F t):Á (Á (Ë F)):=Û.image fun i=>Ñ (a i)
def ϝ(ò:Á (Á (Ë F)))(D h:ℕ){t:ℕ}(a:ŉ F t):Prop:=mr a∧(Ĝ a).card=t*t∧∀S∈ò,S∉ũ a→(S∩Ĝ a).card≤2*D*h
def ct(ò:Á (Á (Ë F)))(D:ℕ):Prop:=∀S∈ò,∀l:Æ F,S≠Ñ l→(S∩Ñ l).card≤D
def ï(L:Á (Æ F))(p:Ç F):Á (Æ F):=L.filter fun l=>Â p (some l)
@[simp]theorem da{t:ℕ}(a:ŉ F t)(x:Ë F):x∈Ĝ a↔∃i j,Å x (a (ó i))∧Å x (a (ä j)):=by simp only[Ĝ,Ä,Ý,Ϯ]
@[simp]theorem rD{t:ℕ}(a:ŉ F t)(S:Á (Ë F)):S∈ũ a↔∃i,Ñ (a i)=S:=by simp only[ũ,Ø,Ý,Ϯ]
@[simp]theorem fR(L:Á (Æ F))(p:Ç F)(l:Æ F):l∈ï L p↔l∈L∧Â p (some l):=let _:=ĉ;by simp only[ï,Ä]
theorem mR(L:Á (Æ F))(p:Ç F):ï L p⊆L:=let _:=ĉ;ĭ _ _
theorem AI{t:ℕ}(a:ŉ F t)(i j:õ t):a (ó i)≠a (ä j):=let _:=ag;let _:=ĉ;let _:=í;by intro h;cases a.injective h
end à
section
open scoped Classical
namespace à
variable{P:Type*}[É P]
abbrev ł(ò:Á (Á P))(D:ℕ):={A:Á ↥ò//A.card≤D}
def dR(ò:Á (Á P))(D:ℕ):ł ò D:=⟨∅,by simp⟩
variable{ò:Á (Á P)}{D n:ℕ}
def aS(ignore:Á (Á P))(a:ł ò D):Á P:=(a.val.filter (fun L=>L.val∉ignore)).biUnion nh
@[simp]theorem iu{ignore:Á (Á P)}{a:ł ò D}{x:P}:x∈aS ignore a↔∃L∈a.val,L.val∉ignore∧x∈L.val:=by simp[aS,Ď,Jc]
@[simp]theorem GQ(ignore:Á (Á P)):aS ignore (dR ò D)=∅:=by simp[aS,dR]
def cC(ω:õ n→ł ò D):Á (Á P):=Û.biUnion (fun i=>(ω i).val.image nh)
@[simp]theorem n_{ω:õ n→ł ò D}{L:Á P}:L∈cC ω↔∃i,∃s∈(ω i).val,s.val=L:=by simp[cC,Ď,Ø]
variable[BS:Ö P]
def Ĕ(ignore:Á (Á P))(ω:õ n→ł ò D):Á P:=Û\Û.biUnion (fun i=>aS ignore (ω i))
@[simp]theorem aU{ignore:Á (Á P)}{ω:õ n→ł ò D}{x:P}:x∈Ĕ ignore ω↔∀i,x∉aS ignore (ω i):=by simp[Ĕ,Ď]
theorem d9{ignore:Á (Á P)}{ω:õ n→ł ò D}{x:P}:x∈Ĕ ignore ω↔∀L∈cC ω\ignore,x∉L:=by
 rw[aU];constructor;·intro h L hL OJ;rcases Ą.mp hL with⟨RE,hI⟩;rcases n_.mp RE with⟨i,s,hs,rfl⟩;exact h i (iu.mpr ⟨s,hs,hI,OJ⟩)
 ·intro h i hx;rcases iu.mp hx with⟨s,hs,hI,MT⟩;exact h s.val (Ą.mpr ⟨n_.mpr ⟨i,s,hs,rfl⟩,hI⟩) MT
theorem pr{ignore Jo:Á (Á P)}(h:ignore⊆Jo)(ω:õ n→ł ò D):Ĕ ignore ω⊆Ĕ Jo ω:=by intro x hx;apply aU.mpr;intro i L9;rcases iu.mp L9 with⟨s,hs,fc,MT⟩;exact aU.mp hx i (iu.mpr ⟨s,hs,fun hI=>fc (h hI),MT⟩)
theorem b4{ignore:Á (Á P)}{ω:õ n→ł ò D}{L:Á P}(hL:L∉cC ω):Ĕ (insert L ignore) ω=Ĕ ignore ω:=by ext x;rw[d9,d9,Finset.sdiff_insert_of_notMem hL ignore]
end à
end
section
open scoped Classical
structure Ã(Ω:Type*)[Ö Ω]where
 weight:Ω→ℝ
 nonneg:∀ω,0≤weight ω
 total:∑ω,weight ω=1
namespace Ã
def È{Ω:Type*}[Ö Ω](μ:Ã Ω)(f:Ω→ℝ):ℝ:=∑ω,μ.weight ω*f ω
def é{Ω:Type*}[Ö Ω](μ:Ã Ω)(P:Ω→Prop):ℝ:=by classical exact∑ω,if P ω then μ.weight ω else 0
variable{Ω Γ:Type*}[Ö Ω][Ö Γ]
@[simp]theorem Š(μ:Ã Ω)(c:ℝ):μ.È (fun _=>c)=c:=by rw[È,←c7,μ.total,jn]
theorem cm(μ:Ã Ω)(f g:Ω→ℝ):μ.È (fun ω=>f ω+g ω)=μ.È f+μ.È g:=by simp[È,G7,Ĥ]
theorem jc(μ:Ã Ω)(f g:Ω→ℝ):μ.È (fun ω=>f ω-g ω)=μ.È f-μ.È g:=by simp[È,Kr]
theorem cF(μ:Ã Ω)(c:ℝ)(f:Ω→ℝ):μ.È (fun ω=>c*f ω)=c*μ.È f:=by simp[È,Ŋ,DK]
theorem rP{ι:Type*}[Ö ι](μ:Ã Ω)(f:ι→Ω→ℝ):μ.È (fun ω=>∑i,f i ω)=∑i,μ.È (f i):=by simp[È,Ŋ];exact Ĵ
theorem Bc(μ:Ã Ω){f:Ω→ℝ}(hf:∀ω,0≤f ω):0≤μ.È f:=χ fun ω _=>ą (μ.nonneg ω) (hf ω)
theorem am(μ:Ã Ω){f g:Ω→ℝ}(UD:∀ω,f ω≤g ω):μ.È f≤μ.È g:=Ô fun ω _=>Í (UD ω) (μ.nonneg ω)
theorem Ŝ(μ:Ã Ω)(P:Ω→Prop):μ.é P=μ.È (fun ω=>if P ω then 1 else 0):=by classical simp[é,È]
@[simp]theorem Fc(μ:Ã Ω):μ.é (fun _=>True)=1:=by simp[é,μ.total]
@[simp]theorem DT(μ:Ã Ω):μ.é (fun _=>DP)=0:=by simp[é]
theorem zb(μ:Ã Ω)(P:Ω→Prop):0≤μ.é P:=by classical exact χ fun ω _=>by split_ifs<;>simp[μ.nonneg]
theorem ϱ(μ:Ã Ω){P Q:Ω→Prop}(V8:∀ω,P ω→Q ω):μ.é P≤μ.é Q:=by
 classical
  apply Ô;intro ω _;by_cases hp:P ω;·grind
  ·by_cases hq:Q ω<;>simp[hp,hq,μ.nonneg ω]
theorem prob_le_one(μ:Ã Ω)(P:Ω→Prop):μ.é P≤1:=by simpa using μ.ϱ (fun _ _=>trivial)
theorem e6(μ:Ã Ω)(P:Ω→Prop):μ.é (fun ω=>¬P ω)=1-μ.é P:=by
 classical
  have h:μ.é P+μ.é (fun ω=>¬P ω)=1:=by rw[é,é,←Ĥ,←μ.total];grind
  grind
theorem dN(μ:Ã Ω)(P Q:Ω→Prop):μ.é (fun ω=>P ω∨Q ω)≤μ.é P+μ.é Q:=by classical rw[é,é,é,←Ĥ];apply Ô;intro ω _;by_cases hp:P ω<;>by_cases hq:Q ω<;>simp[hp,hq,μ.nonneg]
theorem gY(μ:Ã Ω)(P:Ω→Prop)(f:Ω→ℝ)(hf:∀ω,0≤f ω)(hP:∀ω,P ω→1≤f ω):μ.é P≤μ.È f:=by classical rw[Ŝ];apply μ.am;grind
theorem e4(μ:Ã Ω)(f:Ω→ℝ)(hf:∀ω,0≤f ω){t:ℝ}(ht:0<t):μ.é (fun ω=>t≤f ω)≤μ.È f/t:=by have h:=μ.gY (fun ω=>t≤f ω) (fun ω=>t⁻¹*f ω) (fun ω=>ą (HQ.mpr ht.le) (hf ω)) (fun ω I5=>by simpa[ht.ne']using Í I5 (HQ.mpr ht.le));rw[cF]at h;grind
def prod(μ:Ã Ω)(ν:Ã Γ):Ã (Ω×Γ)where weight ω:=μ.weight ω.1*ν.weight ω.2;nonneg ω:=ą (μ.nonneg _) (ν.nonneg _);total:=by simp only[pK,←Ŋ,ν.total,kH,μ.total]
@[simp]theorem L4(μ:Ã Ω)(ν:Ã Γ)(ω:Ω)(γ:Γ):(μ.prod ν).weight (ω,γ)=μ.weight ω*ν.weight γ:=rfl
theorem wT(μ:Ã Ω)(ν:Ã Γ)(f:Ω×Γ→ℝ):(μ.prod ν).È f=μ.È (fun ω=>ν.È (fun γ=>f (ω,γ))):=by simp[È,pK,Ŋ,a1]
def pi{ι:Type*}[Ö ι][É ι]{A:ι→Type*}[∀i,Ö (A i)](μ:∀i,Ã (A i)):Ã (∀i,A i):=by classical exact{weight:=fun ω=>∏i,(μ i).weight (ω i),nonneg:=fun ω=>Finset.prod_nonneg fun i _=>(μ i).nonneg (ω i),total:=by rw[←IV (fun i a=>(μ i).weight a)];simp_rw[(μ _).total];simp}
@[simp]theorem Fd{ι:Type*}[Ö ι][É ι]{A:ι→Type*}[∀i,Ö (A i)](μ:∀i,Ã (A i))(ω:∀i,A i):(pi μ).weight ω=∏i,(μ i).weight (ω i):=rfl
def TH(μ:Ã Ω)(n:ℕ):Ã (õ n→Ω):=pi (fun _:õ n=>μ)
@[simp]theorem MO(μ:Ã Ω)(n:ℕ)(ω:õ n→Ω):(TH μ n).weight ω=∏i,μ.weight (ω i):=rfl
def uniform(Ω:Type*)[Ö Ω][Ć Ω]:Ã Ω where weight _:=(À Ω:ℝ)⁻¹;nonneg _:=HQ.mpr (Ù _);total:=by have hN:(À Ω:ℝ)≠0:=Ey.mpr rl;simp[hN]
theorem cg(Ω:Type*)[Ö Ω][Ć Ω](P:Ω→Prop):(uniform Ω).é P=(Û.filter P).card/À Ω:=by simp[é,uniform,←bf,aJ]
theorem Bb{mu nu:Ã Ω}(h:mu.weight=nu.weight):mu=nu:=by cases mu;cases nu;grind
theorem ic[Ć Ω](mu:Ã Ω)(h:∀x y,mu.weight x=mu.weight y):mu=uniform Ω:=by
 apply Bb;funext x;change mu.weight x=(À Ω:ℝ)⁻¹;have qc:À Ω*mu.weight x=1:=by
  calc _=∑y:Ω,mu.weight x:=by simp
  _=∑y:Ω,mu.weight y:=ç rfl (fun y _=>(h y x).symm)
  _=1:=mu.total
 grind
theorem gX(Ω:Type*)[Ö Ω][Ć Ω](f:Ω→ℝ):(uniform Ω).È f=(∑x,f x)/À Ω:=by change(∑x,(À Ω:ℝ)⁻¹*f x)=_;rw[←Ŋ,aJ,c9]
theorem ŷ{ι:Type*}[Ö ι](mu:Ã Ω)(P:ι→Ω→Prop):mu.é (fun x=>∃i,P i x)≤∑i,mu.é (P i):=by
 classical
  have hn(i:ι)(x:Ω):0≤(if P i x then(1:ℝ)else 0):=by grind
  calc
  _≤ mu.È (fun x=>∑i,if P i x then 1 else 0):=by
   apply mu.gY;·simp
   ·rintro x⟨i,hi⟩;calc 1=(if P i x then 1 else 0):=by grind
    _≤∑j,if P j x then 1 else 0:=Hb (fun j _=>hn j x) (Ý i)
  _=∑i,mu.é (P i):=by rw[rP];simp_rw[←Ŝ]
end Ã
end
open scoped Classical
namespace Ã
section
variable{I:Type*}[Ö I][É I]{A:I→Type*}[∀i,Ö (A i)]
theorem ow(μ:∀i,Ã (A i))(f:∀i,A i→ℝ):(pi μ).È (fun ω=>∏i,f i (ω i))=∏i,(μ i).È (f i):=by classical simp only[È,Fd];simp_rw[←Finset.prod_mul_distrib];exact(IV (fun i a=>(μ i).weight a*f i a)).symm
theorem uO(μ:∀i,Ã (A i))(i:I)(f:A i→ℝ):(pi μ).È (fun ω=>f (ω i))=(μ i).È f:=by
 classical
  let g:=fun j a=>if h:j=i then f (h▸a)else 1;have hg(ω:∀j,A j):(∏j,g j (ω j))=f (ω i):=by aesop
  have he(j:I):(μ j).È (g j)=if h:j=i then(μ i).È f else 1:=by aesop
  calc _=(pi μ).È (fun ω=>∏j,g j (ω j)):=by simp_all
  _=∏j,(μ j).È (g j):=ow μ g
  _=_:=by simp_rw[he];simp
theorem tm(μ:∀i,Ã (A i))(i:I)(P:A i→Prop):(pi μ).é (fun ω=>P (ω i))=(μ i).é P:=by classical rw[Ŝ,Ŝ];exact uO μ i (fun a=>if P a then 1 else 0)
theorem zQ(μ:∀i,Ã (A i))(P:∀i,A i→Prop):(pi μ).é (fun ω=>∀i,P i (ω i))=∏i,(μ i).é (P i):=by
 classical
  rw[Ŝ];calc
  _=(pi μ).È (fun ω=>∏i,if P i (ω i)then 1 else 0):=by
   congr 1;funext ω;symm;by_cases h:∀i,P i (ω i);·simp_all
   ·simpa[gu h]using(Fintype.prod_boole (p:=fun i=>P i (ω i)))
  _=∏i,(μ i).È (fun a=>if P i a then 1 else 0):=ow μ (fun i a=>if P i a then 1 else 0)
  _=_:=by simp_rw[Ŝ]
end
variable{Ω Γ:Type*}[Ö Ω][Ö Γ]
def map(μ:Ã Ω)(f:Ω→Γ):Ã Γ where
 weight γ:=∑ω,if f ω=γ then μ.weight ω else 0;nonneg γ:=χ fun ω _=>by
  split_ifs;·exact μ.nonneg ω
  ·exact x1
 total:=by rw[Ĵ];simpa using μ.total
@[simp]theorem MN(μ:Ã Ω)(f:Ω→Γ)(γ:Γ):(map μ f).weight γ=∑ω,if f ω=γ then μ.weight ω else 0:=rfl
theorem fa(μ:Ã Ω)(f:Ω→Γ)(γ:Γ):(map μ f).weight γ=μ.é (fun ω=>f ω=γ):=rfl
theorem jd(μ:Ã Ω)(f:Ω→Γ)(g:Γ→ℝ):(map μ f).È g=μ.È (fun ω=>g (f ω)):=by unfold È;simp[c7];rw[Ĵ];simp
theorem i6(μ:Ã Ω)(f:Ω→Γ)(P:Γ→Prop):(map μ f).é P=μ.é (fun ω=>P (f ω)):=by rw[Ŝ,jd,Ŝ]
theorem i_[Ć Ω][Ć Γ](f:Ω→Γ)(tN:∀y z:Γ,ę {x:Ω//f x=y}=ę {x:Ω//f x=z}):(uniform Ω).map f=uniform Γ:=by
 classical
  apply ic;intro y z;rw[fa,fa,cg,cg];have hc:(Û.filter (fun x:Ω=>f x=y)).card=(Û.filter (fun x:Ω=>f x=z)).card:=by simpa[kL]using tN y z
  grind
theorem cW[Ć Ω][Ć Γ](e:Ω≃Γ):(uniform Ω).map e=uniform Γ:=by classical simp[map,uniform,←e.eq_symm_apply,mZ e]
theorem sj(Ω Γ:Type*)[Ö Ω][Ö Γ][Ć Ω][Ć Γ]:uniform (Ω×Γ)=(uniform Ω).prod (uniform Γ):=(ic ((uniform Ω).prod (uniform Γ)) (fun _ _=>rfl)).symm
theorem cV{I:Type*}[Ö I][É I]{A:I→Type*}[∀i,Ö (A i)][∀i,Ć (A i)]:pi (fun i=>uniform (A i))=uniform (∀i,A i):=ic (pi (fun i=>uniform (A i))) (fun _ _=>rfl)
theorem bV(mu:Ã Ω)(nu:Ã Γ)(P:Ω×Γ→Prop):(mu.prod nu).é P=mu.È (fun x=>nu.é (fun y=>P (x,y))):=by simp[Ŝ];exact wT mu nu (fun z=>if P z then 1 else 0)
theorem y9(mu:Ã Ω)(nu:Ã Γ)(P:Ω×Γ→Prop)(LU:Ω→Prop)(b:ℝ)(hb:0≤b)(jR:∀x,¬LU x→nu.é (fun y=>P (x,y))≤b):(mu.prod nu).é P≤ mu.é LU+b:=by
 classical
  rw[bV];calc
  _≤ mu.È (fun x=>(if LU x then 1 else 0)+b):=by
   apply am;intro x;by_cases hx:LU x;·simp[v9 hx];exact(nu.prob_le_one _).trans (Ku hb)
   grind
  _=mu.é LU+b:=by rw[cm,Š,←Ŝ]
theorem m5{X Y Z:Type*}[Ö X][Ö Y][Ö Z][Ć X][Ć Y][Ć Z](e:X≃Y×Z)(P:X→Prop):(uniform X).é P=(uniform Y).È (fun x=>(uniform Z).é (fun y=>P (e.symm (x,y)))):=by
 calc _=((uniform X).map e).é (fun z=>P (e.symm z)):=by rw[i6];simp
 _=_:=by rw[cW,sj,bV]
section
variable{I:Type*}[Ö I][É I][Ć Ω]
theorem yo(p:I→Prop)[ln p](P:(I→Ω)→Prop):(pi (fun _:I=>uniform Ω)).é P=(uniform ({i:I//p i}→Ω)).È (fun x=>(uniform ({i:I//¬p i}→Ω)).é (fun y=>P ((bB p (fun _=>Ω)).symm (x,y)))):=by rw[cV];exact m5 (bB p (fun _=>Ω)) P
theorem vA(p:I→Prop)[ln p](P:(I→Ω)→Prop)(b:ℝ)(h:∀x:{i:I//p i}→Ω,(uniform ({i:I//¬p i}→Ω)).é (fun y=>P ((bB p (fun _=>Ω)).symm (x,y)))≤b):(pi (fun _:I=>uniform Ω)).é P≤b:=by
 rw[yo p P];calc _≤(uniform ({i:I//p i}→Ω)).È (fun _=>b):=am _ h
 _=b:=Š _ b
end
end Ã
section
open scoped Classical
namespace à
structure ķ(F:Type*)[ē F][Ö F][É F](D:ℕ)(δ:ℝ)where
 ò:Á (Á (Ë F))
 AR:ò.card≤D*À F^D
 CB:∀S∈ò,S.card≤D*À F
 Fs:ct ò D
 fW:ℕ
 jq:õ fW→Ã (ł ò D)
 j7:fW≤D*À F
 DU:∀i x,(jq i).é (fun a=>x∈aS ∅ a)≤(D:ℝ)/À F
 a5:ℝ
 lP:δ≤a5
 i1:∀x,(Ã.pi jq).é (fun ω=>x∈Ĕ ∅ ω)=a5
 Fv:∀l:Æ F,(∑i,(jq i).é (fun a=>∃S∈a.val,S.val=Ñ l))≤(D:ℝ)/À F
variable{F:Type*}[ē F][Ö F][É F]{ò:Á (Á (Ë F))}{D n:ℕ}
def as(δ ρ:ℝ)(ω:õ n→ł ò D):Prop:=(∀l:Æ F,δ*À F/2≤((Ĕ {Ñ l} ω∩Ñ l).card:ℝ))∧(∀L:Á (Æ F),L.card≤À F→(Ĕ ∅ ω\L.biUnion Ñ).card≤2*À F→∃p:Ç F,(1-ρ)*À F≤((ï L p).card:ℝ))
namespace ķ
variable{δ:ℝ}(æ:ķ F D δ)
abbrev Config:=õ æ.fW→ł æ.ò D
def o7:Ã æ.Config:=Ã.pi æ.jq
def y0(ω:æ.Config):Á (Ë F):=Ĕ ∅ ω
theorem BQ(x:Ë F):δ≤æ.o7.é (fun ω=>x∈æ.y0 ω):=by change δ≤(Ã.pi æ.jq).é (fun ω=>x∈Ĕ ∅ ω);rw[æ.i1];exact æ.lP
end ķ
end à
end
section
open scoped Classical
namespace Construction
variable{F:Type*}[ē F][Ö F][É F]
def aW(F:Type*)[ē F][Ö F][É F]:Á (Á (Ë F)):=Û.image Ñ
theorem es(l:Æ F):Ñ l∈aW F:=ş _ (Ý l)
theorem jh:č (Ñ (F:=F)):=by intro l m h;by_contra Cq;have Ţ:=cp Cq;rw[h,Finset.inter_self,cq]at Ţ;exact(Fintype.one_lt_card:1<À F).not_ge Ţ
theorem xW{D:ℕ}(hD:2≤D):(aW F).card≤D*À F^D:=by
 have hq:1≤À F:=di ŕ;have ly:À F^2≤À F^D:=cx hq hD;calc(aW F).card≤À (Æ F):=(aA).trans_eq (Ğ)
 _=À F*(À F+1):=r0
 _≤2*À F^2:=by nlinarith
 _≤D*À F^D:=Bu hD ly
theorem yP{D:ℕ}(hD:1≤D)(S:Á (Ë F))(hS:S∈aW F):S.card≤D*À F:=by obtain⟨l,_,rfl⟩:=Ø.mp hS;rw[cq];simpa only[jn]using eA (À F) hD
theorem zG{D:ℕ}(hD:1≤D):à.ct (aW F) D:=by intro S hS l r_;obtain⟨m,_,rfl⟩:=Ø.mp hS;have RU:m≠l:=fun h=>r_ (ô Ñ h);exact(cp RU).trans hD
def iT{D:ℕ}(B:Á (Æ F))(hB:B.card≤D):à.ł (aW F) D:=⟨B.image (fun l=>(⟨Ñ l,es l⟩:↥(aW F))),aA.trans hB⟩
theorem dy{D:ℕ}(B:Á (Æ F))(hB:B.card≤D)(ignore:Á (Á (Ë F)))(x:Ë F):x∈à.aS ignore (iT B hB)↔∃l∈B,Ñ l∉ignore∧Å x l:=by
 rw[à.iu];constructor;·rintro⟨S,hS,B3,hx⟩;obtain⟨l,hl,rfl⟩:=Ø.mp hS;exact⟨l,hl,B3,(Ė x l).mp hx⟩
 ·rintro⟨l,hl,B3,hx⟩;exact⟨⟨Ñ l,es l⟩,ş _ hl,B3,(Ė x l).mpr hx⟩
theorem rj{D:ℕ}(B:Á (Æ F))(hB:B.card≤D)(l:Æ F):(∃S∈(iT B hB).val,S.val=Ñ l)↔l∈B:=by
 constructor;·rintro⟨S,hS,dr⟩;obtain⟨m,hm,rfl⟩:=Ø.mp hS;exact jh dr▸hm
 ·intro hl;exact⟨⟨Ñ l,es l⟩,ş _ hl,rfl⟩
theorem oE{D:ℕ}(B:Á (Æ F))(hB:B.card≤D):à.aS ∅ (iT B hB)=B.biUnion Ñ:=by ext x;simp only[dy,AP,yU,Ϯ,Ď,Ė]
def Ĩ(s K:ℕ):ℕ:=2+(s-1)^2+2*K+2*K*(s-1)
theorem bK(s K:ℕ):2≤Ĩ s K:=by unfold Ĩ;omega
theorem gf(s K:ℕ):(s-1)^2≤Ĩ s K:=by unfold Ĩ;omega
theorem nF(s K:ℕ):2*K≤Ĩ s K:=by unfold Ĩ;omega
theorem mh(s K:ℕ):2*K*(s-1)≤Ĩ s K:=by unfold Ĩ;omega
end Construction
end
namespace Construction
variable{F:Type*}[ē F][í:É F]
def jg:Õ F→Ë F|none=>(0,1)|some a=>(1,a)
theorem ku(d e:Õ F):Ì d (jg e)=0↔d=e:=let _:=í;by cases d<;>cases e<;>simp[jg,Ì,uZ,Oj]
namespace Ð
def œ(M:Ð F):Õ F→Õ F|none=>if M.xy=0 then none else some (M.yy/M.xy)|some a=>if M.xx+M.xy*a=0 then none else some ((M.yx+M.yy*a)/(M.xx+M.xy*a))
def aP(M:Ð F):Õ F→F|none=>if M.xy=0 then M.xx else-M.determinant/M.xy|some a=>if M.xx+M.xy*a=0 then M.xy else M.determinant/(M.xx+M.xy*a)
theorem m4(M:Ð F)(d:Õ F):M.aP d≠0:=by
 cases d with
 |none=>
  by_cases uC:M.xy=0;·simp only[aP,v9 uC];intro L7;exact M.aZ (by simp[uC,L7])
  ·simp only[aP,gu uC];exact Wj (neg_ne_zero.mpr M.aZ) uC
 |some a=>
  by_cases hA:M.xx+M.xy*a=0
  ·simp only[aP,v9 hA];intro uC;have L7:M.xx=0:=by simpa only[uC,zero_mul,C']using hA
   exact M.aZ (by simp[uC,L7])
  ·simp only[aP,gu hA];exact Wj M.aZ hA
theorem bU(M:Ð F)(d:Õ F)(p:Ë F):Ì (M.œ d) (M.apply p)=M.aP d*Ì d p:=by
 cases d with
 |none=>
  by_cases uC:M.xy=0;·simp[œ,aP,uC,Ì,apply]
  ·simp only[œ,aP,gu uC,Ì,apply];field_simp[uC];simp only[determinant];ring
 |some a=>
  by_cases hA:M.xx+M.xy*a=0;·have L7:M.xx=-(M.xy*a):=eq_neg_of_add_eq_zero_left hA;simp only[œ,aP,v9 hA,Ì,apply];rw[L7];ring
  ·simp only[œ,aP,gu hA,Ì,apply];apply mul_right_cancel₀ hA;calc(M.yx*p.1+M.yy*p.2-(M.yx+M.yy*a)/(M.xx+M.xy*a)*(M.xx*p.1+M.xy*p.2))*(M.xx+M.xy*a)=(M.yx*p.1+M.yy*p.2)*(M.xx+M.xy*a)-((M.yx+M.yy*a)/(M.xx+M.xy*a)*(M.xx+M.xy*a))*(M.xx*p.1+M.xy*p.2):=by ring
   _=(M.yx*p.1+M.yy*p.2)*(M.xx+M.xy*a)-(M.yx+M.yy*a)*(M.xx*p.1+M.xy*p.2):=by rw[E7 _ hA]
   _=M.determinant*(p.2-a*p.1):=by simp only[determinant];ring
   _=(M.determinant/(M.xx+M.xy*a)*(M.xx+M.xy*a))*(p.2-a*p.1):=by rw[E7 _ hA]
   _=(M.determinant/(M.xx+M.xy*a)*(p.2-a*p.1))*(M.xx+M.xy*a):=by ring
theorem lu(M:Ð F)(d:Õ F)(p q:Ë F):Ì (M.œ d) (M.apply p)=Ì (M.œ d) (M.apply q)↔Ì d p=Ì d q:=by rw[M.bU,M.bU];exact⟨x0 (M.m4 d),ô (fun x=>M.aP d*x)⟩
theorem oD(M:Ð F):č M.œ:=by
 intro d e J6;have hd:Ì d (jg d)=0:=(ku d d).2 rfl;have hz:Ì (M.œ e) (M.apply (jg d))=0:=by rw[←J6,M.bU,hd,mul_zero]
 rw[M.bU]at hz;have he:Ì e (jg d)=0:=(mul_eq_zero.mp hz).resolve_left (M.m4 e);exact((ku e d).1 he).symm
theorem kU(M:Ð F)(b:Ë F)(d:Õ F)(p q:Ë F):Ì (M.œ d) (b+M.apply p)=Ì (M.œ d) (b+M.apply q)↔Ì d p=Ì d q:=by change Ì (M.œ d) (b.1+(M.apply p).1,b.2+(M.apply p).2)=Ì (M.œ d) (b.1+(M.apply q).1,b.2+(M.apply q).2)↔_;rw[tj,tj,add_left_cancel_iff];exact M.lu d p q
@[simp]theorem Eo(a:F)(ha:a≠0):(diagonal a ha).œ none=none:=by simp[œ,diagonal]
@[simp]theorem En(a:F)(ha:a≠0)(t:F):(diagonal a ha).œ (some t)=some (a*t):=by simp[œ,diagonal]
@[simp]theorem Fm(u v:F)(Ľ:u≠v):(extra u v Ľ).œ none=some v:=by simp[œ,extra]
@[simp]theorem Fl(u v:F)(Ľ:u≠v):(extra u v Ľ).œ (some 0)=some u:=by simp[œ,extra]
end Ð
section
variable{k:Type*}[ē k][ī:É k]
def Θ(σ:k→+*F):Õ k→Õ F:=Option.map σ
theorem oc(σ:k→+*F):č (Θ σ):=let _:=í;let _:=ī;by
 intro d e J6;cases d with
 |none=>
  cases e with
  |none=>rfl
  |some b=>cases J6
 |some a=>
  cases e with
  |none=>cases J6
  |some b=>exact ô G' (σ.injective (ϕ J6))
theorem fZ(σ:k→+*F)(d:Õ k)(p:Ë k):Ì (Θ σ d) (km σ p)=σ (Ì d p):=let _:=í;let _:=ī;by cases d<;>simp[Θ,km,Ì,map_sub,map_mul]
def ö(σ:k→+*F)(M:Ð F):Õ k→Õ F:=fun d=>M.œ (Θ σ d)
theorem az(σ:k→+*F)(M:Ð F):č (ö σ M):=M.oD.comp (oc σ)
theorem d7(σ:k→+*F)(M:Ð F)(b:Ë F)(d:Õ k)(p q:Ë k):Ì (ö σ M d) (ý σ M b p)=Ì (ö σ M d) (ý σ M b q)↔Ì d p=Ì d q:=by unfold ö ý;rw[M.kU,fZ,fZ];exact σ.injective.eq_iff
end
end Construction
namespace Construction
variable{k:Type*}[ē k]
def ko(l:Æ k):Ë k:=match l.1 with|none=>(l.2,0)|some _=>(0,l.2)
@[simp]theorem pv(l:Æ k):Ì l.1 (ko l)=l.2:=by obtain⟨d,c⟩:=l;cases d<;>simp[ko,Ì]
@[simp]theorem qZ(l:Æ k):Å (ko l) l:=pv l
variable{F:Type*}[ē F][É F][ī:É k]
def ϟ(σ:k→+*F)(M:Ð F)(b:Ë F)(l:Æ k):Æ F:=į (ö σ M l.1) (ý σ M b (ko l))
@[simp]theorem zf(σ:k→+*F)(M:Ð F)(b:Ë F)(l:Æ k):(ϟ σ M b l).1=ö σ M l.1:=let _:=ī;rfl
theorem Ϸ(σ:k→+*F)(M:Ð F)(b:Ë F)(p:Ë k)(l:Æ k):Å (ý σ M b p) (ϟ σ M b l)↔Å p l:=by change Ì (ö σ M l.1) (ý σ M b p)=Ì (ö σ M l.1) (ý σ M b (ko l))↔Ì l.1 p=l.2;rw[d7,pv]
theorem ze(σ:k→+*F)(M:Ð F)(b:Ë F):č (ϟ σ M b):=by
 intro l m Cq;have f6:l.1=m.1:=az σ M (ô Ϧ Cq);have sI:Å (ko l) m:=by apply(Ϸ σ M b (ko l) m).mp;rw[←Cq];exact(Ϸ σ M b (ko l) l).mpr (qZ l)
 exact ŝ f6 (qZ l) sI
theorem dJ(σ:k→+*F)(M:Ð F)(b:Ë F)(p:Ë k)(d:Õ k)(Ģ:Æ F)(f6:Ģ.1=ö σ M d)(sI:Å (ý σ M b p) Ģ):Ģ=ϟ σ M b (d,Ì d p):=by
 apply ŝ;·exact f6
 ·exact sI
 ·exact(Ϸ σ M b p (d,Ì d p)).mpr rfl
end Construction
namespace Construction
variable{k F:Type*}[ē k][ē F]
variable[É k][É F][cj:Ö k]
def ß(σ:k→+*F)(M:Ð F):Á (Õ F):=(Û.erase 0).image (fun t:k=>ö σ M (some t))
def ā(σ:k→+*F)(M:Ð F):Á (Õ F):=({none,some 0}:Á (Õ k)).image (ö σ M)
theorem ώ(σ:k→+*F)(M:Ð F)(d:Õ F):d∈ß σ M↔∃t:k,t≠0∧ö σ M (some t)=d:=by simp only[ß,Ø,ſ,Ý,and_true]
theorem aD(σ:k→+*F)(M:Ð F)(d:Õ F):d∈ā σ M↔d=ö σ M none∨d=ö σ M (some 0):=let _:=cj;by simp[ā]
theorem ő(σ:k→+*F)(M:Ð F)(t:k)(ht:t≠0):ö σ M (some t)∈ß σ M:=(ώ σ M _).mpr ⟨t,ht,rfl⟩
theorem df(σ:k→+*F)(M:Ð F):c_ (ß σ M) (ā σ M):=by
 apply ų.mpr;intro d hd ha;obtain⟨t,ht,rfl⟩:=(ώ σ M d).mp hd;rcases(aD σ M _).mp ha with r9|q0;·have h:=az σ M r9;cases h
 ·exact ht (ϕ (az σ M q0))
theorem gK(σ:k→+*F)(M:Ð F)(d:Õ k)(Fk:d=none∨d=some 0):ö σ M d∉ß σ M:=by
 have ha:ö σ M d∈ā σ M:=by
  apply(aD σ M _).mpr;rcases Fk with rfl|rfl;·exact bz rfl
  ·exact bn rfl
 intro hd;exact ų.mp (df σ M) hd ha
theorem eR(σ:k→+*F)(M:Ð F)(d:Õ k):ö σ M d∈ß σ M∪ā σ M:=by
 cases d with
 |none=>exact bM _ ((aD σ M _).mpr (bz rfl))
 |some t=>
  by_cases ht:t=0;·subst t;exact bM _ ((aD σ M _).mpr (bn rfl))
  ·exact fy _ (ő σ M t ht)
theorem iS(σ:k→+*F)(M:Ð F):(ß σ M).card=À k-1:=by
 have tH:č (fun t:k=>ö σ M (some t)):=by intro t u h;exact ϕ (az σ M h)
 unfold ß;rw[Đ _ tH,gH (Ý 0),Ğ]
theorem lk(σ:k→+*F)(M:Ð F)(d:{d:Õ F//d∈ß σ M}):∃! t:k,t≠0∧ö σ M (some t)=d.val:=by obtain⟨t,ht,QI⟩:=(ώ σ M d.val).mp d.property;refine⟨t,⟨ht,QI⟩,?_⟩;intro u hu;exact ϕ (az σ M (hu.2.trans QI.symm))
noncomputable def eD(σ:k→+*F)(M:Ð F)(d:{d:Õ F//d∈ß σ M}):k:=Classical.choose (lk σ M d).exists
theorem v7(σ:k→+*F)(M:Ð F)(d:{d:Õ F//d∈ß σ M}):eD σ M d≠0∧ö σ M (some (eD σ M d))=d.val:=ı (lk σ M d).exists
theorem rC(σ:k→+*F)(M:Ð F)(d:{d:Õ F//d∈ß σ M}):ö σ M (some (eD σ M d))=d.val:=(v7 σ M d).2
theorem rH(σ:k→+*F)(M:Ð F)(t:k)(ht:t≠0):eD σ M ⟨ö σ M (some t),ő σ M t ht⟩=t:=by apply ϕ;apply az σ M;exact rC σ M ⟨ö σ M (some t),ő σ M t ht⟩
end Construction
namespace Construction
variable{k:Type*}[ē k][Ö k][É k]
abbrev â(k:Type*)[Zero k]:={d:k//d≠0}
abbrev Ú(k:Type*)[Zero k]:=â k→k
def ϥ(a:Ú k)(d:â k):Æ k:=(some d.val,a d)
def ĕ(a:Ú k):Á (Ë k):=Û\Û.biUnion (fun d=>Ñ (ϥ a d))
def Α(a:Ú k):Á (Ë k):=(ĕ a).image Μ
def iP(a:Ú k):Á (Ë k):=Û.biUnion fun d:â k=>ţ d.val (a d)
@[simp]theorem mH(a:Ú k)(w:Ë k):w∈ĕ a↔∀d,¬Å w (ϥ a d):=by simp[ĕ]
theorem ux(a:Ú k){w:Ë k}(hw:w∈ĕ a)(d:â k):¬Å w (ϥ a d):=(mH a w).mp hw d
theorem tZ(aL:ĵ 3 (À k-1))(w:Ë k)(d z:k):Μ w∈ţ d z↔Å w (some d,z):=by
 rw[qn];constructor;·intro hw;obtain⟨v,hv,Rx⟩:=Ø.mp hw;have JD:v=w:=(oH aL).injective Rx;subst v;exact(Ė _ _).mp hv
 ·intro hw;exact Ø.mpr ⟨w,(Ė _ _).mpr hw,rfl⟩
theorem mc(aL:ĵ 3 (À k-1))(a:Ú k)(w:Ë k):Μ w∈Α a↔w∈ĕ a:=by
 constructor;·intro hw;obtain⟨v,hv,Rx⟩:=Ø.mp hw;exact(oH aL).injective Rx▸hv
 ·intro hw;exact Ø.mpr ⟨w,hw,rfl⟩
theorem nO(aL:ĵ 3 (À k-1))(a:Ú k):Α a=Û\iP a:=by ext p;obtain⟨w,rfl⟩:=(oH aL).surjective p;rw[mc aL];simp[mH,iP,tZ aL,ϥ]
def ĸ(a:Ú k)(d:â k)(z:k):Á (Ë k):=(Ñ (some d.val,z)).filter (fun p=>∀e:â k,e≠d→¬Å p (ϥ a e))
def Ħ(a:Ú k)(d:â k)(z:k):ℝ:=(ĸ a d z).card
@[simp]theorem dk(a:Ú k)(d:â k)(z:k)(p:Ë k):p∈ĸ a d z↔Å p (some d.val,z)∧∀e:â k,e≠d→¬Å p (ϥ a e):=by simp only[ĸ,Ä,Ė]
theorem ju(a:Ú k)(d:â k)(z:k)(hz:z≠a d):ĸ a d z=(ĕ a).filter (fun p=>Å p (some d.val,z)):=by
 ext p;simp only[dk,Ä,mH];constructor
 ·rintro⟨hp,fe⟩;refine⟨?_,hp⟩;intro e;by_cases Lj:e=d;·subst e;intro he;change Ì (some d.val) p=z at hp;change Ì (some d.val) p=a d at he;exact hz (hp.symm.trans he)
  ·exact fe e Lj
 ·rintro⟨fe,hp⟩;exact⟨hp,fun e _=>fe e⟩
theorem i8(a:Ú k)(d:â k)(z:k)(hz:z≠a d):Ħ a d z=((ĕ a).filter (fun p=>Å p (some d.val,z))).card:=by rw[Ħ,ju a d z hz]
theorem np(a:Ú k)(d:â k)(z x:k):ĸ (ğ a d x) d z=ĸ a d z:=by
 ext p;simp only[dk];constructor;·rintro⟨hp,fe⟩;refine⟨hp,?_⟩;intro e Lj;simpa only[ϥ,pm Lj]using fe e Lj
 ·rintro⟨hp,fe⟩;refine⟨hp,?_⟩;intro e Lj;simpa only[ϥ,pm Lj]using fe e Lj
private theorem br(a b:Ú k)(d:â k)(z:k)(i:â k)(G3:i≠d)(NH:∀e,e≠i→a e=b e):(ĸ a d z).card≤(ĸ b d z).card+1:=by
 have ca:(some d.val,z)≠ϥ b i:=by intro h;apply G3;apply Subtype.ext;exact(ϕ (ô Ϧ h)).symm
 have Nq:(Ñ (some d.val,z)∩Ñ (ϥ b i)).card≤1:=by apply cA.mpr;intro p hp q hq;obtain⟨hp₁,hp₂⟩:=Þ.mp hp;obtain⟨O1,O0⟩:=Þ.mp hq;exact Ļ ca ((Ė _ _).mp hp₁) ((Ė _ _).mp hp₂) ((Ė _ _).mp O1) ((Ė _ _).mp O0)
 have bA:ĸ a d z⊆ĸ b d z∪(Ñ (some d.val,z)∩Ñ (ϥ b i)):=by
  intro p hp;by_cases hb:p∈ĸ b d z;·exact fy _ hb
  ·apply bM;have K':=(dk a d z p).mp hp;refine Þ.mpr ⟨(Ė _ _).mpr K'.1,?_⟩;apply(Ė _ _).mpr;by_contra fc;apply hb;apply(dk b d z p).mpr;refine⟨K'.1,?_⟩;intro e Lj;by_cases Nx:e=i;·subst e;exact fc
   ·change¬Å p (some e.val,b e);rw[←NH e Nx];exact K'.2 e Lj
 calc(ĸ a d z).card≤(ĸ b d z∪(Ñ (some d.val,z)∩Ñ (ϥ b i))).card:=ã bA
 _≤(ĸ b d z).card+(Ñ (some d.val,z)∩Ñ (ϥ b i)).card:=Χ _ _
 _≤(ĸ b d z).card+1:=Cn Nq _
theorem o5(a:Ú k)(d:â k)(z:k)(i:â k)(x:k):|Ħ (ğ a i x) d z-Ħ a d z|≤2:=by
 by_cases G3:i=d;·subst i;simp only[Ħ,np,Aw,abs_zero];norm_num
 ·have JY:=br (ğ a i x) a d z i G3 (by intro e Nx;exact pm Nx x a);have JH:=br a (ğ a i x) d z i G3 (by intro e Nx;exact(pm Nx x a).symm);have Ob:Ħ (ğ a i x) d z≤Ħ a d z+1:=by unfold Ħ;exact_mod_cast JY
  have N8:Ħ a d z≤Ħ (ğ a i x) d z+1:=by unfold Ħ;exact_mod_cast JH
  apply zL.mpr;constructor<;>linarith
private theorem Κ{Ω ι:Type*}[Ö Ω](μ:Ã Ω)(s:Á ι)(f:ι→Ω→ℝ):μ.È (fun a=>∑i∈s,f i a)=∑i∈s,μ.È (f i):=by classical induction s using Finset.induction_on with|empty=>simp only[Dm,Ã.Š]|@insert i s hi ih=>simp only[IY hi,Ã.cm,ih]
theorem Ch:À (â k)=À k-1:=by change À {e:k//¬e=0}=_;rw[Ez,Fp]
theorem sx(d:â k)(w:Ë k):(Ã.pi (fun _:â k=>Ã.uniform k)).é (fun a=>∀e,e≠d→¬Å w (ϥ a e))=(1-1/(À k:ℝ))^(À k-2):=by
 classical
  have BW(e:â k):(Ã.uniform k).é (fun z:k=>Å w (some e.val,z))=1/(À k:ℝ):=by
   rw[Ã.é];rw[Finset.sum_eq_single_of_mem (Ì (some e.val) w) (Ý _)];·simp[Å,Ã.uniform,Of]
   ·intro b _ hb;apply gu;intro h;exact hb (show Ì (some e.val) w=b from h).symm
  have vS(e:â k):(Ã.uniform k).é (fun z:k=>e≠d→¬Å w (some e.val,z))=if e=d then 1 else 1-1/(À k:ℝ):=by
   by_cases he:e=d;·simp[he]
   ·simp only[ne_eq,he,yU,true_implies,ite_false];rw[Ã.e6,BW e]
  change(Ã.pi (fun _:â k=>Ã.uniform k)).é (fun a=>∀e,e≠d→¬Å w (some e.val,a e))=_;rw[Ã.zQ (A:=fun _:â k=>k) (fun _:â k=>Ã.uniform k) (fun(e:â k)(b:k)=>e≠d→¬Å w (some e.val,b))];simp_rw[vS];rw[Finset.prod_ite];simp only[Finset.prod_const_one,jn,v'];rw[Finset.filter_ne',gH (Ý d),Ğ,Ch];simp only[Nat.sub_sub]
theorem q8(d:â k)(z:k):(Ã.pi (fun _:â k=>Ã.uniform k)).È (fun a=>Ħ a d z)=(À k:ℝ)*(1-1/(À k:ℝ))^(À k-2):=by
 classical
  have ŭ(a:Ú k):Ħ a d z=∑w∈Ñ (some d.val,z),if∀e:â k,e≠d→¬Å w (ϥ a e)then(1:ℝ)else 0:=by simp only[Ħ,ĸ,qD]
  calc _=∑w∈Ñ (some d.val,z),(Ã.pi (fun _:â k=>Ã.uniform k)).È (fun a=>if∀e:â k,e≠d→¬Å w (ϥ a e)then(1:ℝ)else 0):=by simpa only[←ŭ]using(Κ (Ã.pi (fun _:â k=>Ã.uniform k)) (Ñ (some d.val,z)) (fun(w:Ë k)(a:Ú k)=>if∀e:â k,e≠d→¬Å w (ϥ a e)then(1:ℝ)else 0))
  _=∑w∈Ñ (some d.val,z),(Ã.pi (fun _:â k=>Ã.uniform k)).é (fun a=>∀e,e≠d→¬Å w (ϥ a e)):=by
   apply ç rfl;intro w _;rw[Ã.Ŝ];apply ô (Ã.È (Ã.pi (fun _:â k=>Ã.uniform k)));funext a;by_cases h:∀e:â k,e≠d→¬Å w (ϥ a e);·simp
   ·simp
  _=_:=by simp only[sx,ė,ĥ,cq]
end Construction
namespace Construction
variable{k F:Type*}[ē k][ē F]
variable[Ö k][ĉ:Ö F][É k][É F]
def ù(a:Ú k):Prop:=∀t:â k,∀c:k,c≠a t→5≤((ĕ a).filter (fun p=>Å p (some t.val,c))).card
def Ā(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k):Á (Æ F):=Û.filter (fun Ģ=>Ģ.1∈ß σ M∧∃y∈ĕ a,Å (ý σ M b y) Ģ)
@[simp]theorem af(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k)(Ģ:Æ F):Ģ∈Ā σ M b a↔Ģ.1∈ß σ M∧∃y∈ĕ a,Å (ý σ M b y) Ģ:=by simp only[Ā,Ä,Ý,Ϯ]
theorem lx(a:Ú k)(t:â k){p:Ë k}{c:k}(hp:p∈ĕ a)(RI:Å p (some t.val,c)):c≠a t:=by intro hc;apply ux a hp t;simpa only[ϥ,hc]using RI
theorem gB(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k)(ha:ù a)(t:â k):(Ā σ M b a).filter (fun Ģ=>Ģ.1=ö σ M (some t.val))=(Û.erase (a t)).image (fun c:k=>ϟ σ M b (some t.val,c)):=by
 ext Ģ;constructor;·intro bZ;obtain⟨Sa,f6⟩:=Ä.mp bZ;obtain⟨y,hy,D0⟩:=((af σ M b a Ģ).mp Sa).2;have dc:Ģ=ϟ σ M b (some t.val,Ì (some t.val) y):=dJ σ M b y (some t.val) Ģ f6 D0;have hc:Ì (some t.val) y≠a t:=lx a t hy rfl;exact Ø.mpr ⟨Ì (some t.val) y,ſ.mpr ⟨hc,Ý _⟩,dc.symm⟩
 ·intro bZ;obtain⟨c,hc,rfl⟩:=Ø.mp bZ;have BZ:0<((ĕ a).filter (fun p=>Å p (some t.val,c))).card:=Ă (by decide:0<5) (ha t c (ſ.mp hc).1);obtain⟨y,hy⟩:=eB.mp BZ;obtain⟨OD,MS⟩:=Ä.mp hy;apply Ä.mpr;refine⟨(af σ M b a _).mpr ?_,rfl⟩;exact⟨ő σ M t.val t.property,y,OD,(Ϸ σ M b y _).mpr MS⟩
theorem sU(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k)(ha:ù a)(t:â k):((Ā σ M b a).filter (fun Ģ=>Ģ.1=ö σ M (some t.val))).card=À k-1:=by
 have tH:č (fun c:k=>ϟ σ M b (some t.val,c)):=by intro c c' h;exact ô dK (ze σ M b h)
 rw[gB σ M b a ha t,Đ _ tH,gH (Ý (a t)),Ğ]
theorem aI(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k)(ha:ù a)(d:Õ F)(hd:d∈ß σ M):((Ā σ M b a).filter (fun Ģ=>Ģ.1=d)).card=À k-1:=by obtain⟨t,ht,rfl⟩:=(ώ σ M d).mp hd;exact sU σ M b a ha ⟨t,ht⟩
theorem vf(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k)(ha:ù a):(Ā σ M b a).card=(À k-1)^2:=by
 calc(Ā σ M b a).card=∑d∈ß σ M,((Ā σ M b a).filter (fun Ģ=>Ģ.1=d)).card:=fP (fun Ģ bZ=>((af σ M b a Ģ).mp bZ).1)
 _=(ß σ M).card*(À k-1):=rm (fun d hd=>aI σ M b a ha d hd)
 _=(À k-1)^2:=by rw[iS,gE]
theorem j3(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k)(l:Æ k):(((ĕ a).image (ý σ M b)).filter (fun p=>Å p (ϟ σ M b l))).card=((ĕ a).filter (fun p=>Å p l)).card:=let _:=ĉ;by rw[sZ,Đ _ (ft σ M b)];congr 1;ext p;simp only[Ä,Ϸ]
theorem k1(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k)(ha:ù a){Ģ:Æ F}(bZ:Ģ∈Ā σ M b a):5≤(((ĕ a).image (ý σ M b)).filter (fun p=>Å p Ģ)).card:=by obtain⟨t,ht,QI⟩:=(ώ σ M Ģ.1).mp ((af σ M b a Ģ).mp bZ).1;have tN:Ģ∈(Ā σ M b a).filter (fun Ģ=>Ģ.1=ö σ M (some t)):=Ä.mpr ⟨bZ,QI.symm⟩;rw[gB σ M b a ha ⟨t,ht⟩]at tN;obtain⟨c,hc,rfl⟩:=Ø.mp tN;rw[j3];exact ha ⟨t,ht⟩ c (ſ.mp hc).1
end Construction
namespace ċ
variable{F:Type*}[ē F][ĉ:Ö F][É F]{n K:ℕ}
theorem m0(d:Õ F)(c:F):(Ã.uniform (Ë F)).é (fun b=>Ì d b=c)=1/(À F:ℝ):=by
 classical
  rw[Ã.cg];calc _=((Ñ (d,c)).card:ℝ)/(À (Ë F):ℝ):=by apply ô (fun T:Á (Ë F)=>(T.card:ℝ)/(À (Ë F):ℝ));ext b;simp only[Ä,Ý,Ϯ,Ė,Å]
  _=_:=by rw[cq,iR,fr];have hq:(À F:ℝ)≠0:=Ey.mpr rl;field_simp
abbrev dV(Ê:Data F n)(i j:õ n):=↥(Ê.W i)×↥(Ê.W j)×↥(Ê.bP i∪Ê.bP j)
def vY(Ê:Data F n)(i j:õ n)(b':Ë F)(e:dV Ê i j)(b:Ë F):Prop:=Ì e.2.2.val b=Ì e.2.2.val b'+Ì e.2.2.val (e.2.1.val-e.1.val)
theorem yH(Ê:Data F n)(i j:õ n)(b b':Ë F):dt Ê i j b b'↔∃e:dV Ê i j,vY Ê i j b' e b:=let _:=ĉ;by
 rw[oJ];constructor;·rintro⟨u,hu,v,hv,d,hd,h⟩;exact⟨(⟨u,hu⟩,⟨v,hv⟩,⟨d,hd⟩),h⟩
 ·rintro⟨⟨u,v,d⟩,h⟩;exact⟨u.val,u.property,v.val,v.property,d.val,d.property,h⟩
theorem yN{D:ℕ}(Ê:Data F n)(Ρ:Bounded D Ê)(i j:õ n):À (dV Ê i j)≤2*D^3:=by
 have GF:(Ê.bP i∪Ê.bP j).card≤D+D:=(Χ _ _).trans (v_ (Ρ.2.2.1 i) (Ρ.2.2.1 j));calc À (dV Ê i j)=(Ê.W i).card*((Ê.W j).card*(Ê.bP i∪Ê.bP j).card):=by simp only[dV,au,Ĺ]
 _≤D*(D*(D+D)):=Bu (Ρ.2.1 i) (Bu (Ρ.2.1 j) GF)
 _=2*D^3:=by ring
theorem CF{D:ℕ}(Ê:Data F n)(Ρ:Bounded D Ê)(i j:õ n)(b':Ë F):(Ã.uniform (Ë F)).é (fun b=>dt Ê i j b b')≤(2*(D:ℝ)^3)/(À F:ℝ):=by
 classical
  have hP:(fun b=>dt Ê i j b b')=(fun b=>∃e:dV Ê i j,vY Ê i j b' e b):=by funext b;exact w8 (yH Ê i j b b')
  rw[hP];calc _≤∑e:dV Ê i j,(Ã.uniform (Ë F)).é (vY Ê i j b' e):=Ã.ŷ _ _
  _=(À (dV Ê i j):ℝ)/(À F:ℝ):=by
   calc _=∑_e:dV Ê i j,1/(À F:ℝ):=by apply ç rfl;intro e _;exact m0 e.2.2.val (Ì e.2.2.val b'+Ì e.2.2.val (e.2.1.val-e.1.val))
   _=_:=by simp[aJ]
  _≤(2*(D:ℝ)^3)/(À F:ℝ):=by apply Ę _ (Ù _);exact_mod_cast yN Ê Ρ i j
theorem za{D:ℕ}(Ê:Data F n)(Ρ:Bounded D Ê)(T:Á (ñ n K))(ì:dh F n K)(i:õ n):(Ã.uniform (Ë F)).é (fun b=>¬ϑ Ê T ì i b)≤(T.card:ℝ)*((2*(D:ℝ)^3)/(À F:ℝ)):=by
 classical
  have hP:(fun b=>¬ϑ Ê T ì i b)=(fun b=>∃e:↥T,dt Ê i e.val.1 b (ì e.val)):=by funext b;simp[ϑ]
  rw[hP];calc _≤∑e:↥T,(Ã.uniform (Ë F)).é (fun b=>dt Ê i e.val.1 b (ì e.val)):=Ã.ŷ _ _
  _≤∑_e:↥T,((2*(D:ℝ)^3)/(À F:ℝ)):=Ô (fun e _=>CF Ê Ρ i e.val.1 (ì e.val))
  _=_:=by simp
end ċ
namespace Construction
variable{F:Type*}[ē F]
def ψ(b:Ë F)(l:Æ F):Æ F:=(l.1,l.2+Ì l.1 b)
@[simp]theorem EB(b:Ë F)(l:Æ F):(ψ b l).1=l.1:=rfl
@[simp]theorem Ft(b:Ë F)(l:Æ F):(ψ b l).2=l.2+Ì l.1 b:=rfl
theorem d_(b x:Ë F)(l:Æ F):Å x (ψ b l)↔Å (x-b) l:=by change Ì l.1 x=l.2+Ì l.1 b↔Ì l.1 (x-b)=l.2;have BY:Ì l.1 (x-b)=Ì l.1 x-Ì l.1 b:=y7 l.1 x b;grind
section
variable[Ö F][É F]
def Ŕ(B:Á (Æ F)):Á (Ë F):=B.biUnion Ñ
@[simp]theorem qV(B:Á (Æ F))(x:Ë F):x∈Ŕ B↔∃l∈B,Å x l:=by simp[Ŕ]
theorem tt(B:Á (Æ F))(b x:Ë F):x∈Ŕ (B.image (ψ b))↔x-b∈Ŕ B:=by
 rw[qV,qV];constructor;·rintro⟨l,hl,EG⟩;obtain⟨m,hm,rfl⟩:=Ø.mp hl;exact⟨m,hm,(d_ b x m).mp EG⟩
 ·rintro⟨l,hl,EG⟩;exact⟨ψ b l,Ø.mpr ⟨l,hl,rfl⟩,(d_ b x l).mpr EG⟩
theorem v6(B:Á (Æ F)):(Ŕ B).card≤B.card*À F:=Finset.card_biUnion_le_card_mul B Ñ (À F) (fun l _=>(cq l).le)
theorem dH(B:Á (Æ F))(x:Ë F):(Ã.uniform (Ë F)).é (fun b=>x∈Ŕ (B.image (ψ b)))=((Ŕ B).card:ℝ)/(À F:ℝ)^2:=by
 classical
  have tH:č (fun y:Ë F=>x-y):=by intro y z V1;grind
  rw[Ã.cg];calc _=(((Ŕ B).image (fun y=>x-y)).card:ℝ)/(À (Ë F):ℝ):=by apply ô (fun T:Á (Ë F)=>(T.card:ℝ)/(À (Ë F):ℝ));ext b;simp only[Ä,Ý,Ϯ,tt];grind
  _=_:=by rw[Đ _ tH,iR,fr]
theorem iz(B:Á (Æ F))(x:Ë F):(Ã.uniform (Ë F)).é (fun b=>x∈Ŕ (B.image (ψ b)))≤B.card/À F:=by
 rw[dH];have ġ:(Ŕ B).card≤B.card*(À F:ℝ):=by exact_mod_cast v6 B
 calc(Ŕ B).card/À F^2≤(B.card*À F)/(À F:ℝ)^2:=Ę ġ (ť _)
 _=B.card/À F:=by grind
theorem i0(B:Á (Æ F))(l:Æ F):(Ã.uniform (Ë F)).é (fun b=>l∈B.image (ψ b))≤((B.filter (fun e=>e.1=l.1)).card:ℝ)/(À F:ℝ):=by
 classical
  let T:=B.filter (fun e=>e.1=l.1);have hP:(fun b=>l∈B.image (ψ b))=(fun b=>∃e:↥T,Ì l.1 b=l.2-e.val.2):=by
   funext b;apply w8;constructor
   ·intro hb;obtain⟨e,UK,dr⟩:=Ø.mp hb;have f6:=ô Ϧ dr;change e.1=l.1 at f6;have Hw:=ô dK dr;change e.2+Ì e.1 b=l.2 at Hw;have BY:Ì l.1 b=l.2-e.2:=by grind
    exact⟨⟨e,Ä.mpr ⟨UK,f6⟩⟩,BY⟩
   aesop
  rw[hP];calc _≤∑e:↥T,(Ã.uniform (Ë F)).é (fun b=>Ì l.1 b=l.2-e.val.2):=Ã.ŷ _ _
  _=∑_e:↥T,1/(À F:ℝ):=by apply ç rfl;intro e _;exact ċ.m0 l.1 (l.2-e.val.2)
  _=((B.filter (fun e=>e.1=l.1)).card:ℝ)/(À F:ℝ):=by simp[T,aJ]
end
section
variable{k:Type*}[ē k][cj:Ö k][ī:É k]
variable[ĉ:Ö F][í:É F]
theorem ys(σ:k→+*F)(M:Ð F)(b:Ë F)(y:Ë k):ý σ M b y-b=ý σ M 0 y:=let _:=cj;let _:=ī;let _:=ĉ;let _:=í;by simp only[ý,add_sub_cancel_left,E2]
theorem n'(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k)(l:Æ F):ψ b l∈Ā σ M b a↔l∈Ā σ M 0 a:=by simp[d_,ys]
theorem bJ(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k):Ā σ M b a=(Ā σ M 0 a).image (ψ b):=by
 ext l;constructor
 ·intro hl;let m:Æ F:=(l.1,l.2-Ì l.1 b);have hm:ψ b m=l:=by
   apply Prod.ext;·rfl
   ·exact xZ _ _
  refine Ø.mpr ⟨m,?_,hm⟩;apply(n' σ M b a m).mp;grind
 ·intro hl;obtain⟨m,hm,RU⟩:=Ø.mp hl;rw[←RU];exact(n' σ M b a m).mpr hm
theorem eM(σ:k→+*F)(M:Ð F)(a:Ú k)(x:Ë F):(Ã.uniform (Ë F)).é (fun b=>x∈Ŕ (Ā σ M b a))=(Ŕ (Ā σ M 0 a)).card/À F^2:=by
 have hP:(fun b=>x∈Ŕ (Ā σ M b a))=(fun b=>x∈Ŕ ((Ā σ M 0 a).image (ψ b))):=by funext b;rw[bJ σ M b a]
 rw[hP];exact dH (Ā σ M 0 a) x
theorem j6(σ:k→+*F)(M:Ð F)(a:Ú k)(x:Ë F):(Ã.uniform (Ë F)).é (fun b=>x∈Ŕ (Ā σ M b a))≤((Ā σ M 0 a).card:ℝ)/(À F:ℝ):=by
 have hP:(fun b=>x∈Ŕ (Ā σ M b a))=(fun b=>x∈Ŕ ((Ā σ M 0 a).image (ψ b))):=by funext b;rw[bJ σ M b a]
 rw[hP];exact iz (Ā σ M 0 a) x
theorem nM(σ:k→+*F)(M:Ð F)(a:Ú k)(l:Æ F):(Ã.uniform (Ë F)).é (fun b=>l∈Ā σ M b a)≤((Ā σ M 0 a).filter (fun e=>e.1=l.1)).card/À F:=by
 have hP:(fun b=>l∈Ā σ M b a)=(fun b=>l∈(Ā σ M 0 a).image (ψ b)):=by funext b;rw[bJ σ M b a]
 rw[hP];exact i0 (Ā σ M 0 a) l
end
end Construction
namespace Construction
variable{k F:Type*}[ē k][ē F]
def cQ(σ:k→+*F):kˣ→*Fˣ:=Units.map σ.toMonoidHom
theorem wX(σ:k→+*F):č (cQ σ):=Units.map_injective σ.injective
def fX(σ:k→+*F):Subgroup Fˣ:=(cQ σ).range
abbrev bx(σ:k→+*F):=Fˣ⧸fX σ
def dv(σ:k→+*F)(a:Fˣ):bx σ:=Qv a
def Ũ(σ:k→+*F)(c:bx σ):Fˣ:=by classical exact if c=1 then 1 else c.out
@[simp]theorem Fo(σ:k→+*F):Ũ σ 1=1:=by classical simp[Ũ]
@[simp]theorem lM(σ:k→+*F)(c:bx σ):dv σ (Ũ σ c)=c:=by
 classical
  by_cases hc:c=1;·subst c;simp[Ũ,dv]
  ·simp only[Ũ,gu hc,dv];exact Wm c
theorem wd(σ:k→+*F)(a b:Fˣ):dv σ a=dv σ b↔∃u:kˣ,cQ σ u=a/b:=by change(a:Fˣ⧸fX σ)=b↔_;rw[Qw];rfl
theorem kt(σ:k→+*F)(a:Fˣ):∃u:kˣ,a=cQ σ u*Ũ σ (dv σ a):=by
 have hc:dv σ a=dv σ (Ũ σ (dv σ a)):=by simp
 obtain⟨u,hu⟩:=(wd σ _ _).mp hc;refine⟨u,?_⟩;rw[hu,div_mul_cancel]
abbrev Ó(σ:k→+*F):=Option (bx σ)
theorem uz(σ:k→+*F):ę (fX σ)=ę k-1:=by
 calc ę (fX σ)=ę kˣ:=(Bv (VX (wX σ)).toEquiv).symm
 _=ę k-1:=F6 k
theorem xu(σ:k→+*F):ę (bx σ)*(ę k-1)=ę F-1:=by have h:=Wk (fX σ);rw[F6,uz]at h;exact h.symm
section
variable[cj:Ö k][Ö F]
instance(σ:k→+*F):Ö (bx σ):=lb _
theorem Av(σ:k→+*F):À (bx σ)*(À k-1)=À F-1:=by simpa only[be]using xu σ
theorem w4(σ:k→+*F):À (Ó σ)=À (bx σ)+1:=let _:=cj;sf
end
end Construction
namespace Construction
variable{k F:Type*}[ē k][ē F]
variable[ī:É k][í:É F][cj:Ö k]
def ū(σ:k→+*F)(c:bx σ):Ð F:=Ð.diagonal (Ũ σ c:F) (Ũ σ c).ne_zero
@[simp]theorem tq(σ:k→+*F)(c:bx σ)(t:k):ö σ (ū σ c) (some t)=some ((Ũ σ c:F)*σ t):=let _:=ī;let _:=cj;by simp[ö,Θ,ū]
theorem a3(σ:k→+*F)(c:bx σ)(d:Õ F):d∈ß σ (ū σ c)↔∃t:k,t≠0∧d=some ((Ũ σ c:F)*σ t):=by rw[ώ];simp only[tq,Oj]
@[simp]theorem ED(σ:k→+*F)(c:bx σ):none∉ß σ (ū σ c):=by simp[a3]
@[simp]theorem EA(σ:k→+*F)(c:bx σ):some 0∉ß σ (ū σ c):=by rintro hd;obtain⟨t,ht,dr⟩:=(a3 σ c _).mp hd;have hz:=ϕ dr;exact Wh (Ũ σ c).ne_zero (fun Rl=>ht (σ.injective (Rl.trans (HP σ).symm))) hz.symm
theorem nL(σ:k→+*F)(a:Fˣ)(u:kˣ):dv σ (a*cQ σ u)=dv σ a:=let _:=ī;let _:=í;let _:=cj;by apply(wd σ _ _).mpr;refine⟨u,?_⟩;simp only[mul_div_cancel_left]
theorem dg(σ:k→+*F)(c:bx σ)(a:Fˣ):some (a:F)∈ß σ (ū σ c)↔dv σ a=c:=by
 constructor
 ·intro ha;obtain⟨t,ht,dr⟩:=(a3 σ c _).mp ha;have hu:a=Ũ σ c*cQ σ (AN t ht):=by apply Units.ext;simpa[cQ]using ϕ dr
  rw[hu,nL,lM]
 ·intro ha;obtain⟨u,hu⟩:=kt σ a;apply(a3 σ c _).mpr;refine⟨(u:k),u.ne_zero,?_⟩;apply ô G';have hv:=ô (fun z:Fˣ=>(z:F)) hu;simpa[cQ,ha,c9]using hv
theorem tW(σ:k→+*F)(a:F)(ha:a≠0):∃! c:bx σ,some a∈ß σ (ū σ c):=by
 refine⟨dv σ (AN a ha),?_,?_⟩;·exact(dg σ _ (AN a ha)).mpr rfl
 ·intro c hc;exact((dg σ c (AN a ha)).mp hc).symm
theorem oI(σ:k→+*F){c e:bx σ}{d:Õ F}(hc:d∈ß σ (ū σ c))(he:d∈ß σ (ū σ e)):c=e:=by
 obtain⟨t,ht,rfl⟩:=(a3 σ c d).mp hc;let a:Fˣ:=Ũ σ c*cQ σ (AN t ht);have Sk:dv σ a=c:=by simp only[a,nL,lM]
 have R_:dv σ a=e:=by apply(dg σ e a).mp;simpa[a,cQ]using he
 exact Sk.symm.trans R_
end Construction
namespace Construction
variable{k F:Type*}[ē k][ē F][É k][É F]
namespace Ð
theorem xQ[Ö F](M:Ð F):ms M.œ:=M.oD.bijective_of_finite
end Ð
theorem pC(σ:k→+*F)(u v:k)(Ľ:u≠v)(d:Õ k):ö σ (Ð.extra (σ u) (σ v) (σ.injective.ne Ľ)) d=Θ σ ((Ð.extra u v Ľ).œ d):=by
 cases d with
 |none=>simp[ö,Θ]
 |some t=>
  have q0:1+σ t=0↔1+t=0:=by
   constructor;·intro h;apply σ.injective;simpa only[VU,map_one,HP]using h
   ·intro h;simpa only[VU,map_one,HP]using ô σ h
  by_cases ht:1+t=0;·have hF:=q0.mpr ht;simp[ö,Θ,Ð.œ,Ð.extra,ht,hF]
  ·have hF:1+σ t≠0:=fun h=>ht (q0.mp h);simp[ö,Θ,Ð.œ,Ð.extra,ht,hF,map_div₀,VU,map_mul]
variable[cj:Ö k]
theorem uM(σ:k→+*F)(u v:k)(Ľ:u≠v):(Û.image (ö σ (Ð.extra (σ u) (σ v) (σ.injective.ne Ľ))))=Û.image (Θ σ):=by
 ext d;constructor;·intro hd;obtain⟨e,_,rfl⟩:=Ø.mp hd;exact Ø.mpr ⟨(Ð.extra u v Ľ).œ e,Ý _,(pC σ u v Ľ e).symm⟩
 ·intro hd;obtain⟨e,_,rfl⟩:=Ø.mp hd;obtain⟨a,ha⟩:=(Ð.extra u v Ľ).xQ.surjective e;refine Ø.mpr ⟨a,Ý _,?_⟩;rw[pC σ u v Ľ a,ha]
theorem q7(σ:k→+*F)(u v:k)(Ľ:u≠v):ā σ (Ð.extra (σ u) (σ v) (σ.injective.ne Ľ))={some (σ u),some (σ v)}:=let _:=cj;by simp[ā,ö,Θ,Finset.pair_comm]
theorem ee(σ:k→+*F)(M:Ð F):ß σ M=(Û.image (ö σ M))\ā σ M:=by
 ext d;constructor
 ·intro hd;refine Ą.mpr ⟨?_,?_⟩;·obtain⟨t,_,rfl⟩:=(ώ σ M d).mp hd;exact Ø.mpr ⟨some t,Ý _,rfl⟩
  ·intro ha;exact ų.mp (df σ M) hd ha
 ·intro hd;obtain⟨hf,hn⟩:=Ą.mp hd;obtain⟨a,_,rfl⟩:=Ø.mp hf;rcases Ϟ.mp (eR σ M a)with ha|ha;·exact ha
  ·exact E' (hn ha)
theorem h9(σ:k→+*F)(u v:k)(Ľ:u≠v):ß σ (Ð.extra (σ u) (σ v) (σ.injective.ne Ľ))=(Û.image (Θ σ))\{some (σ u),some (σ v)}:=by rw[ee,uM σ u v Ľ,q7 σ u v Ľ]
theorem f2(σ:k→+*F)(u v:k)(Ľ:u≠v):none∈ß σ (Ð.extra (σ u) (σ v) (σ.injective.ne Ľ)):=by
 rw[h9 σ u v Ľ];refine Ą.mpr ⟨?_,?_⟩;·exact Ø.mpr ⟨none,Ý _,rfl⟩
 ·simp
theorem fV(σ:k→+*F)(u v:k)(Ľ:u≠v)(hu:u≠0)(hv:v≠0):some 0∈ß σ (Ð.extra (σ u) (σ v) (σ.injective.ne Ľ)):=by
 have Rj:σ u≠0:=by intro h;apply hu;apply σ.injective;simpa only[HP]using h
 have Ri:σ v≠0:=by intro h;apply hv;apply σ.injective;simpa only[HP]using h
 rw[h9 σ u v Ľ];refine Ą.mpr ⟨?_,?_⟩;·exact Ø.mpr ⟨some 0,Ý _,by simp[Θ]⟩
 ·simp[Ne.symm Rj,Ne.symm Ri]
theorem dG(σ:k→+*F)(u v:k)(Ľ:u≠v)(hu:u≠0)(hv:v≠0):ā σ (Ð.diagonal (1:F) u1)⊆ß σ (Ð.extra (σ u) (σ v) (σ.injective.ne Ľ)):=by
 intro d hd;rcases(aD σ (Ð.diagonal (1:F) u1) d).mp hd with h|h
 ·have Sf:d=none:=by simpa[ö,Θ]using h
  subst d;simpa[ö,Θ]using f2 σ u v Ľ
 ·have Sf:d=some 0:=by simpa[ö,Θ]using h
  subst d;simpa[ö,Θ]using fV σ u v Ľ hu hv
theorem dE(σ:k→+*F)(u v:k)(Ľ:u≠v)(hu:u≠0)(hv:v≠0):ā σ (Ð.extra (σ u) (σ v) (σ.injective.ne Ľ))⊆ß σ (Ð.diagonal (1:F) u1):=by
 intro d hd;rw[q7 σ u v Ľ]at hd;rcases ŏ.mp hd with hd|hd;·subst d;simpa[ö,Θ]using ő σ (Ð.diagonal (1:F) u1) u hu
 ·have Sf:d=some (σ v):=rn.mp hd;subst d;simpa[ö,Θ]using ő σ (Ð.diagonal (1:F) u1) v hv
end Construction
namespace Construction
variable{k F:Type*}[ē k][ē F]
variable[É k][É F][Ö k]
def bw(σ:k→+*F):Á (Õ F):=Û.image (Θ σ)
def á(σ:k→+*F)(u v:k)(Ľ:u≠v):Ó σ→Ð F|none=>Ð.extra (σ u) (σ v) (σ.injective.ne Ľ)|some c=>ū σ c
def ĺ(σ:k→+*F)(u v:k)(Ľ:u≠v)(i:Ó σ):Á (Õ F):=ß σ (á σ u v Ľ i)
def wK(σ:k→+*F)(u v:k)(Ľ:u≠v)(i:Ó σ):Á (Õ F):=ā σ (á σ u v Ľ i)
def Ō(σ:k→+*F)(u v:k)(Ľ:u≠v)(i:Ó σ):Á (Õ F):=by classical exact match i with|none=>bw σ|some c=>if c=1 then bw σ else ĺ σ u v Ľ (some c)
theorem vd(σ:k→+*F)(u v:k)(Ľ:u≠v)(i:Ó σ):(ĺ σ u v Ľ i).card=À k-1:=iS σ _
theorem m_(σ:k→+*F):(bw σ).card=À k+1:=by rw[bw,Đ _ (oc σ),Ğ,sf]
theorem co(σ:k→+*F){c:bx σ}{d:Õ F}(hc:d∈ß σ (ū σ c))(hd:d∈bw σ):c=1:=by
 obtain⟨e,_,he⟩:=Ø.mp hd;cases e with
 |none=>have R_:d=none:=he.symm;simp_all
 |some t=>
  have R_:d=some (σ t):=he.symm;subst d;have ht:t≠0:=by aesop
  have h1:some (σ t)∈ß σ (ū σ 1):=by apply(a3 σ 1 _).mpr;exact⟨t,ht,by simp⟩
  exact oI σ hc h1
theorem ok(σ:k→+*F):ß σ (ū σ 1)⊆bw σ:=by intro d hd;obtain⟨t,ht,rfl⟩:=(a3 σ 1 d).mp hd;apply Ø.mpr;exact⟨some t,Ý _,by simp[Θ]⟩
theorem ck(σ:k→+*F)(u v:k)(Ľ:u≠v)(i:Ó σ):ĺ σ u v Ľ i⊆Ō σ u v Ľ i:=by
 classical
  cases i with
  |none=>intro d hd;change d∈ß σ (Ð.extra (σ u) (σ v) (σ.injective.ne Ľ))at hd;rw[h9 σ u v Ľ]at hd;exact(Ą.mp hd).1
  |some c=>
   by_cases hc:c=1;·subst c;simpa[Ō,ĺ,á]using ok σ
   ·simp only[Ō,gu hc];rfl
theorem Aq(σ:k→+*F)(u v:k)(Ľ:u≠v)(hu:u≠0)(hv:v≠0)(d:Õ F):∃i:Ó σ,d∈ĺ σ u v Ľ i:=by
 cases d with
 |none=>exact⟨none,f2 σ u v Ľ⟩
 |some a=>
  by_cases ha:a=0;·subst a;exact⟨none,fV σ u v Ľ hu hv⟩
  ·obtain⟨c,hc,_⟩:=tW σ a ha;exact⟨some c,hc⟩
theorem kd(σ:k→+*F)(u v:k)(Ľ:u≠v){i j:Ó σ}{d:Õ F}(nI:i≠j)(hi:d∈Ō σ u v Ľ i)(hj:d∈Ō σ u v Ľ j):(i=none∧j=some 1)∨(i=some 1∧j=none):=by
 classical
  cases i with
  |none=>
   cases j with
   |none=>grind
   |some c=>
    have hc:c=1:=by
     by_contra hc;have No:d∈ß σ (ū σ c):=by simpa[Ō,hc,ĺ,á]using hj
     exact hc (co σ No hi)
    grind
  |some c=>
   cases j with
   |none=>
    have hc:c=1:=by
     by_contra hc;have N':d∈ß σ (ū σ c):=by simpa[Ō,hc,ĺ,á]using hi
     exact hc (co σ N' hj)
    grind
   |some e=>
    have Th:c≠e:=fun h=>nI (ô some h);by_cases hc:c=1
    ·subst c;have he:e≠1:=Ne.symm Th;have No:d∈ß σ (ū σ e):=by simpa[Ō,he,ĺ,á]using hj
     have N':d∈bw σ:=by simpa[Ō]using hi
     exact(he (co σ No N')).elim
    ·have N':d∈ß σ (ū σ c):=by simpa[Ō,hc,ĺ,á]using hi
     by_cases he:e=1
     ·subst e;have No:d∈bw σ:=by simpa[Ō]using hj
      exact(hc (co σ N' No)).elim
     ·have No:d∈ß σ (ū σ e):=by simpa[Ō,he,ĺ,á]using hj
      exact(Th (oI σ N' No)).elim
theorem Ae(σ:k→+*F)(u v:k)(Ľ:u≠v){i j:Ó σ}{d:Õ F}(nI:i≠j)(hi:d∈ĺ σ u v Ľ i)(hj:d∈ĺ σ u v Ľ j):(i=none∧j=some 1)∨(i=some 1∧j=none):=kd σ u v Ľ nI (ck σ u v Ľ i hi) (ck σ u v Ľ j hj)
section
variable[Ö F]
theorem fA(σ:k→+*F)(u v:k)(Ľ:u≠v)(d:Õ F):(Û.filter (fun i=>d∈Ō σ u v Ľ i)).card≤2:=by
 classical
  let I:=Û.filter (fun i=>d∈Ō σ u v Ľ i);by_cases BW:∀i∈I,∀j∈I,i=j;·have ġ:I.card≤1:=cA.mpr BW;grind
  ·push Not at BW;obtain⟨i,hi,j,hj,nI⟩:=BW;have bA:I⊆({none,some 1}:Á (Ó σ)):=by
    intro a ha;by_cases Tn:a=i;·subst a;rcases kd σ u v Ľ nI (Ä.mp hi).2 (Ä.mp hj).2 with h|h;all_goals grind
    ·rcases kd σ u v Ľ Tn (Ä.mp ha).2 (Ä.mp hi).2 with h|h;all_goals grind
   exact(ã bA).trans Ih
theorem f9(σ:k→+*F)(u v:k)(Ľ:u≠v)(d:Õ F):(Û.filter (fun i=>d∈ĺ σ u v Ľ i)).card≤2:=by apply(ã ?_).trans (fA σ u v Ľ d);intro i hi;exact Ä.mpr ⟨Ý _,ck σ u v Ľ i (Ä.mp hi).2⟩
end
end Construction
namespace Construction
variable{k F:Type*}[ē k][ē F]
variable[ī:É k][í:É F][Ö k]
theorem wV(ġ:2<À k):∃u v:k,u≠0∧v≠0∧u≠v:=by
 classical
  have B4:∃v:k,v≠0∧v≠1:=by
   by_contra h;push Not at h;have bA:(Û:Á k)⊆{0,1}:=by
    intro x _;by_cases hx:x=0;·simp[hx]
    ·simp[h x hx]
   have hc:=(ã bA).trans Ih;rw[Ğ]at hc;omega
  obtain⟨v,Rz,TX⟩:=B4;exact⟨1,v,u1,Rz,TX.symm⟩
theorem qf(σ:k→+*F)(u v:k)(Ľ:u≠v)(hu:u≠0)(hv:v≠0):wK σ u v Ľ (some 1)⊆ĺ σ u v Ľ none:=by simpa[wK,ĺ,á,ū]using dG σ u v Ľ hu hv
theorem qg(σ:k→+*F)(u v:k)(Ľ:u≠v)(hu:u≠0)(hv:v≠0):wK σ u v Ľ none⊆ĺ σ u v Ľ (some 1):=by simpa[wK,ĺ,á,ū]using dE σ u v Ľ hu hv
theorem gv(σ:k→+*F)(u v:k)(Ľ:u≠v)(hu:u≠0)(hv:v≠0){i j:Ó σ}{d:Õ F}(nI:i≠j)(hi:d∈ĺ σ u v Ľ i)(hj:d∈ĺ σ u v Ľ j):wK σ u v Ľ i⊆ĺ σ u v Ľ j:=by
 rcases Ae σ u v Ľ nI hi hj with h|h;·rcases h with⟨rfl,rfl⟩;exact qg σ u v Ľ hu hv
 ·rcases h with⟨rfl,rfl⟩;exact qf σ u v Ľ hu hv
theorem yB(σ:k→+*F)(u v:k)(Ľ:u≠v)(i:Ó σ):(Ō σ u v Ľ i).card≤À k+1:=by
 classical
  cases i with
  |none=>exact Ay (m_ σ)
  |some c=>
   by_cases hc:c=1;·simpa[Ō,hc]using Ay (m_ σ)
   ·simp only[Ō,gu hc,vd];omega
def dd(σ:k→+*F)(u v:k)(Ľ:u≠v)(i:Ó σ):Á (Ë F):=Û.image (fun w:Ë k=>(á σ u v Ľ i).apply (km σ w))
theorem wJ(σ:k→+*F)(u v:k)(Ľ:u≠v)(i:Ó σ):(dd σ u v Ľ i).card=À k^2:=by have tH:č (fun w:Ë k=>(á σ u v Ľ i).apply (km σ w)):=(á σ u v Ľ i).yb.comp (tu σ);rw[dd,Đ _ tH,Ğ];exact iR
section
variable[Ö F]
theorem fm(σ:k→+*F):À (Ó σ)*(À k-1)≤2*À F:=let _:=ī;let _:=í;by have ġ:À k≤À F:=aR σ σ.injective;rw[w4,Nat.add_mul,Av,jn];omega
end
end Construction
section
open scoped Classical
namespace Ã
theorem map_map{Ω Γ Λ:Type*}[Ö Ω][Ö Γ][Ö Λ](mu:Ã Ω)(f:Ω→Γ)(g:Γ→Λ):(mu.map f).map g=mu.map (g∘f):=by apply Bb;funext z;simp only[fa,i6,z3]
theorem map_pi{I:Type*}[Ö I][É I]{A B:I→Type*}[∀i,Ö (A i)][∀i,Ö (B i)](mu:∀i,Ã (A i))(f:∀i,A i→B i):(pi mu).map (fun a i=>f i (a i))=pi (fun i=>(mu i).map (f i)):=by
 apply Bb;funext b;rw[fa];calc(pi mu).é (fun a=>(fun i=>f i (a i))=b)=(pi mu).é (fun a=>∀i,f i (a i)=b i):=by congr 1;funext a;exact w8 ⟨fun h i=>congrFun h i,fun h=>funext h⟩
 _=∏i,(mu i).é (fun a=>f i a=b i):=zQ mu (fun i a=>f i a=b i)
 _=(pi (fun i=>(mu i).map (f i))).weight b:=by simp only[Fd,fa]
end Ã
end
section
open scoped Classical
namespace Construction
variable{k F:Type*}[ē k][ē F][Ö k][Ö F][É k][É F]
def ad(σ:k→+*F)(M:Ð F)(a:Ú k)(ha:ù a)(K:ℕ)(b:Ë F):à.ł (aW F) (Ĩ (À k) K):=iT (Ā σ M b a) (by rw[vf σ M b a ha];exact gf _ _)
def fS(σ:k→+*F)(M:Ð F)(a:Ú k)(ha:ù a)(K:ℕ):Ã (à.ł (aW F) (Ĩ (À k) K)):=(Ã.uniform (Ë F)).map (ad σ M a ha K)
def qt(σ:k→+*F)(M:Ð F)(a:Ú k):ℝ:=((Ŕ (Ā σ M 0 a)).card:ℝ)/(À F:ℝ)^2
theorem fE(σ:k→+*F)(M:Ð F)(a:Ú k)(ha:ù a)(K:ℕ)(x:Ë F):(fS σ M a ha K).é (fun A=>x∈à.aS ∅ A)=qt σ M a:=by rw[fS,Ã.i6];simp only[ad,oE];exact eM σ M a x
theorem se(σ:k→+*F)(M:Ð F)(a:Ú k)(ha:ù a):qt σ M a≤((À k-1:ℕ):ℝ)^2/À F:=by have h:=j6 σ M a (0:Ë F);rw[eM,vf σ M 0 a ha,fr]at h;exact h
theorem me(σ:k→+*F)(M:Ð F)(a:Ú k)(ha:ù a)(K:ℕ)(l:Æ F):(fS σ M a ha K).é (fun A=>∃S∈A.val,S.val=Ñ l)≤ if l.1∈ß σ M then((À k-1:ℕ):ℝ)/À F else 0:=by
 rw[fS,Ã.i6];simp only[ad,rj];have h:=nM σ M a l;by_cases hd:l.1∈ß σ M;·rw[v9 hd];rw[aI σ M 0 a ha l.1 hd]at h;exact h
 ·rw[gu hd];have rL:((Ā σ M 0 a).filter (fun e=>e.1=l.1))=∅:=by apply nK.mpr;intro e he;obtain⟨he,f6⟩:=Ä.mp he;have PF:=((af σ M 0 a e).mp he).1;exact hd (f6▸PF)
  simpa only[rL,bg,On,SG]using h
abbrev ae(σ:k→+*F)(K:ℕ):=Ó σ×õ K
def Ů(σ:k→+*F)(K:ℕ):ℕ:=À (ae σ K)
def Δ(σ:k→+*F)(K:ℕ)(t:õ (Ů σ K)):ae σ K:=(ă (ae σ K)).symm t
def eU(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(ha:ù a)(K:ℕ)(t:õ (Ů σ K)):Ã (à.ł (aW F) (Ĩ (À k) K)):=fS σ (á σ u v Ľ (Δ σ K t).1) a ha K
theorem ge(σ:k→+*F)(K:ℕ):Ů σ K*(À k-1)≤2*K*À F:=by
 unfold Ů ae;rw[au,Ŗ];calc À (Ó σ)*K*(À k-1)=K*(À (Ó σ)*(À k-1)):=by ring
 _≤K*(2*À F):=cf K (fm σ)
 _=2*K*À F:=by ring
theorem zF(σ:k→+*F)(K:ℕ)(hs:2≤À k):Ů σ K≤Ĩ (À k) K*À F:=by
 have T9:1≤À k-1:=by omega
 calc Ů σ K=Ů σ K*1:=by rw[w']
 _≤Ů σ K*(À k-1):=cf _ T9
 _≤2*K*À F:=ge σ K
 _≤Ĩ (À k) K*À F:=eA _ (nF _ _)
theorem k5(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(ha:ù a)(K:ℕ)(l:Æ F):(∑t,(eU σ u v Ľ a ha K t).é (fun A=>∃S∈A.val,S.val=Ñ l))≤(2:ℝ)*K*((À k-1:ℕ):ℝ)/À F:=by
 let Hh:ℝ:=((À k-1:ℕ):ℝ)/À F;have OZ:0≤Hh:=c5 (Ù _) (Ù _);have qc:(∑i:Ó σ,if l.1∈ĺ σ u v Ľ i then Hh else 0)≤2*Hh:=by
  rw[←bf];simp only[ė,ĥ];have Pg:((Û.filter (fun i=>l.1∈ĺ σ u v Ľ i)).card:ℝ)≤2:=by exact_mod_cast f9 σ u v Ľ l.1
  exact Î Pg OZ
 calc _=∑p:ae σ K,(fS σ (á σ u v Ľ p.1) a ha K).é (fun A=>∃S∈A.val,S.val=Ñ l):=L2 (ă (ae σ K)).symm _
 _≤∑i:Ó σ,∑_j:õ K,if l.1∈ĺ σ u v Ľ i then Hh else 0:=by rw[pK];apply Ô;intro i _;apply Ô;intro j _;exact me σ (á σ u v Ľ i) a ha K l
 _=(K:ℝ)*∑i:Ó σ,if l.1∈ĺ σ u v Ľ i then Hh else 0:=by simp only[ė,Ğ,Ŗ,ĥ];rw[Ŋ]
 _≤(K:ℝ)*(2*Hh):=Í qc (Ù _)
 _=(2:ℝ)*K*((À k-1:ℕ):ℝ)/À F:=by dsimp only[Hh];ring
def mq(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(K:ℕ):ℝ:=∏t:õ (Ů σ K),(1-qt σ (á σ u v Ľ (Δ σ K t).1) a)
theorem ri(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(ha:ù a)(K:ℕ)(x:Ë F):(Ã.pi (eU σ u v Ľ a ha K)).é (fun ω=>x∈à.Ĕ ∅ ω)=mq σ u v Ľ a K:=by simp only[à.aU];rw[Ã.zQ (eU σ u v Ľ a ha K) (fun _ A=>x∉à.aS ∅ A)];simp_rw[Ã.e6];simp only[eU,fE,mq]
theorem yO(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(ha:ù a)(K:ℕ)(hs:2≤À k)(ņ:2*(À k-1)^2≤À F):ň (À k) K≤ mq σ u v Ľ a K:=by
 apply r1 (À k) K (À F) hs ŕ ņ ?_ _ ?_;·simpa only[Ŗ]using ge σ K
 ·intro t;exact se σ (á σ u v Ľ (Δ σ K t).1) a ha
def xX(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(ha:ù a)(K:ℕ)(hs:2≤À k)(ņ:2*(À k-1)^2≤À F):à.ķ F (Ĩ (À k) K) (ň (À k) K)where
 ò:=aW F;AR:=xW (bK _ _);CB:=yP (mX (by decide) (bK _ _));Fs:=zG (mX (by decide) (bK _ _));fW:=Ů σ K;jq:=eU σ u v Ľ a ha K;j7:=zF σ K hs;DU:=by intro t x;rw[eU,fE];apply(se σ (á σ u v Ľ (Δ σ K t).1) a ha).trans;apply Ę _ (Ù _);exact_mod_cast gf (À k) K
 a5:=mq σ u v Ľ a K;lP:=yO σ u v Ľ a ha K hs ņ;i1:=ri σ u v Ľ a ha K;Fv:=by intro l;apply(k5 σ u v Ľ a ha K l).trans;apply Ę _ (Ù _);exact_mod_cast mh (À k) K
end Construction
end
namespace Construction
variable{F:Type*}[ē F][Ö F][í:É F]
def qu(W:Á (Ë F))(S:Á (Õ F))(p:Ë F)(Ģ:Æ F)(b:Ë F):Prop:=∃w∈W,∃d∈S,Å (b+w) Ģ∧Ì d (b+w)=Ì d p
def w5(W:Á (Ë F))(S:Á (Õ F))(p:Ë F)(Ģ:Æ F):Á (Ë F):=by classical exact Û.filter (qu W S p Ģ)
@[simp]theorem AH(W:Á (Ë F))(S:Á (Õ F))(p:Ë F)(Ģ:Æ F)(b:Ë F):b∈w5 W S p Ģ↔qu W S p Ģ b:=let _:=í;by classical simp only[w5,Ä,Ý,Ϯ]
theorem zE(W:Á (Ë F))(S:Á (Õ F))(p:Ë F)(Ģ:Æ F):w5 W S p Ģ=W.biUnion (fun w=>S.biUnion (fun d=>(Ñ Ģ∩Ñ (į d p)).image (fun y=>y-w))):=by
 ext b;constructor
 ·intro hb;obtain⟨w,hw,d,hd,PP,UU⟩:=(AH W S p Ģ b).mp hb;apply Ď.mpr;refine⟨w,hw,Ď.mpr ⟨d,hd,?_⟩⟩;apply Ø.mpr;refine⟨b+w,Þ.mpr ⟨?_,?_⟩,by simp⟩;·exact(Ė _ _).mpr PP
  ·exact(Ė _ _).mpr UU
 ·intro hb;obtain⟨w,hw,hb⟩:=Ď.mp hb;obtain⟨d,hd,hb⟩:=Ď.mp hb;obtain⟨y,hy,L5⟩:=Ø.mp hb;apply(AH W S p Ģ b).mpr;have QZ:b+w=y:=by rw[←L5];simp
  refine⟨w,hw,d,hd,?_,?_⟩;·rw[QZ];exact(Ė _ _).mp (Þ.mp hy).1
  ·rw[QZ];exact(Ė _ _).mp (Þ.mp hy).2
theorem Cl(W:Á (Ë F))(S:Á (Õ F))(p:Ë F)(Ģ:Æ F)(hp:¬Å p Ģ):(w5 W S p Ģ).card≤W.card*S.card:=by
 have cX(d:Õ F):(Ñ Ģ∩Ñ (į d p)).card≤1:=by apply cp;intro dr;exact hp (dr.symm▸fw d p)
 rw[zE];calc _≤∑w∈W,(S.biUnion (fun d=>(Ñ Ģ∩Ñ (į d p)).image (fun y=>y-w))).card:=ř
 _≤∑_w∈W,S.card:=by
  apply Ô;intro w hw;calc _≤∑d∈S,((Ñ Ģ∩Ñ (į d p)).image (fun y=>y-w)).card:=ř
  _≤∑_d∈S,1:=Ô fun d _=>aA.trans (cX d)
  _=S.card:=by simp
 _=W.card*S.card:=by simp
theorem uc(W:Á (Ë F))(S:Á (Õ F))(p:Ë F)(Ģ:Æ F)(hp:¬Å p Ģ):(Ã.uniform (Ë F)).é (qu W S p Ģ)≤(W.card:ℝ)*S.card/(À F:ℝ)^2:=by
 classical
  rw[Ã.cg];change((w5 W S p Ģ).card:ℝ)/À (Ë F)≤_;rw[iR,fr];apply Ę;·exact_mod_cast Cl W S p Ģ hp
  ·positivity
end Construction
section
open scoped Classical
namespace Construction
variable{F:Type*}[ē F][Ö F][É F]
def bq(G:Type*)[Ö G][É G](K:ℕ):Ã (G→õ K→Ë F):=Ã.pi (fun _:G=>Ã.uniform (õ K→Ë F))
def f0{K:ℕ}(W:Á (Ë F))(S:Á (Õ F))(p:Ë F)(Ģ:Æ F)(a:õ K→Ë F):Prop:=∃j,qu W S p Ģ (a j)
variable{G:Type*}[Ö G][É G]{K:ℕ}
def qz(W:G→Á (Ë F))(S:G→Á (Õ F))(p:Ë F)(Ģ:Æ F)(ω:G→õ K→Ë F):Á G:=Û.filter (fun i=>f0 (W i) (S i) p Ģ (ω i))
def w7(W:G→Á (Ë F))(S:G→Á (Õ F))(ω:G→õ K→Ë F):Prop:=∀p Ģ,¬Å p Ģ→(qz W S p Ģ ω).card≤5
theorem rp(W:Á (Ë F))(S:Á (Õ F))(p:Ë F)(Ģ:Æ F)(hp:¬Å p Ģ):(Ã.uniform (õ K→Ë F)).é (f0 W S p Ģ)≤K*W.card*S.card/À F^2:=by
 calc _≤∑j:õ K,(Ã.uniform (õ K→Ë F)).é (fun a=>qu W S p Ģ (a j)):=Ã.ŷ _ _
 _=∑_j:õ K,(Ã.uniform (Ë F)).é (qu W S p Ģ):=by apply ç rfl;intro j _;rw[←Ã.cV];exact Ã.tm (fun _:õ K=>Ã.uniform (Ë F)) j (qu W S p Ģ)
 _≤∑_j:õ K,W.card*S.card/(À F:ℝ)^2:=Ô (fun _ _=>uc W S p Ģ hp)
 _=_:=by simp;ring
theorem lq(W:Á (Ë F))(S:Á (Õ F))(w s:ℕ)(hW:W.card≤w)(hS:S.card≤ s)(p:Ë F)(Ģ:Æ F)(hp:¬Å p Ģ):(Ã.uniform (õ K→Ë F)).é (f0 W S p Ģ)≤K*w*s/À F^2:=by refine(rp W S p Ģ hp).trans ?_;gcongr
theorem sA(W:G→Á (Ë F))(S:G→Á (Õ F))(w s:ℕ)(hW:∀i,(W i).card≤w)(hS:∀i,(S i).card≤ s)(p:Ë F)(Ģ:Æ F)(hp:¬Å p Ģ)(T:Á G):(bq G K).é (fun ω=>∀i∈T,f0 (W i) (S i) p Ģ (ω i))≤(K*w*s/À F^2)^T.card:=by
 let b:ℝ:=K*w*s/À F^2;change(Ã.pi (fun _:G=>Ã.uniform (õ K→Ë F))).é (fun ω=>∀i,i∈T→f0 (W i) (S i) p Ģ (ω i))≤b^T.card;rw[Ã.zQ (fun _:G=>Ã.uniform (õ K→Ë F)) (fun i a=>i∈T→f0 (W i) (S i) p Ģ a)];calc
 _≤∏i:G,if i∈T then b else 1:=by
  apply lK;·intro i _;exact Ã.zb _ _
  ·intro i _;by_cases hi:i∈T;·simpa[hi]using lq (W i) (S i) w s (hW i) (hS i) p Ģ hp
   ·simp[hi]
 _=b^T.card:=by simp
theorem sz(W:G→Á (Ë F))(S:G→Á (Õ F))(w s:ℕ)(hW:∀i,(W i).card≤w)(hS:∀i,(S i).card≤ s)(p:Ë F)(Ģ:Æ F)(hp:¬Å p Ģ):(bq (F:=F) G K).é (fun ω=>6≤(qz W S p Ģ ω).card)≤(À G:ℝ)^6*((K:ℝ)*w*s/(À F:ℝ)^2)^6:=by
 let b:ℝ:=(K:ℝ)*w*s/(À F:ℝ)^2;have hb:0≤b:=by positivity
 let C:Á (Á G):=(Û:Á G).powersetCard 6;calc _≤(bq (F:=F) G K).é (fun ω=>∃T:↥C,∀i∈T.val,f0 (W i) (S i) p Ģ (ω i)):=by apply Ã.ϱ;intro ω I5;obtain⟨T,hT,ġ⟩:=sg I5;refine⟨⟨T,nH.mpr ⟨Ig _,ġ⟩⟩,?_⟩;intro i hi;exact(Ä.mp (hT hi)).2
 _≤∑T:↥C,(bq (F:=F) G K).é (fun ω=>∀i∈T.val,f0 (W i) (S i) p Ģ (ω i)):=Ã.ŷ _ _
 _≤∑_T:↥C,b^6:=by apply Ô;intro T _;have hT:=sA (K:=K) W S w s hW hS p Ģ hp T.val;grind
 _=((À G).choose 6:ℝ)*b^6:=by aesop
 _≤(À G:ℝ)^6*b^6:=by apply Î _ (ϯ hb _);exact_mod_cast Nat.choose_le_pow (À G) 6
theorem y_(W:G→Á (Ë F))(S:G→Á (Õ F))(w s:ℕ)(hW:∀i,(W i).card≤w)(hS:∀i,(S i).card≤ s):(bq (F:=F) G K).é (fun ω=>¬w7 W S ω)≤(À F:ℝ)^3*((À F:ℝ)+1)*(À G:ℝ)^6*((K:ℝ)*w*s/(À F:ℝ)^2)^6:=by
 let b:ℝ:=(K:ℝ)*w*s/(À F:ℝ)^2;have hb:0≤b:=by positivity
 have hB:0≤(À G:ℝ)^6*b^6:=by positivity
 change(bq (F:=F) G K).é (fun ω=>¬w7 W S ω)≤(À F:ℝ)^3*((À F:ℝ)+1)*(À G:ℝ)^6*b^6;calc _≤(bq (F:=F) G K).é (fun ω=>∃z:Ë F×Æ F,¬Å z.1 z.2∧6≤(qz W S z.1 z.2 ω).card):=by apply Ã.ϱ;intro ω I5;by_contra hn;apply I5;intro p Ģ hp;by_contra ġ;apply hn;refine⟨(p,Ģ),hp,?_⟩;grind
 _≤∑z:Ë F×Æ F,(bq (F:=F) G K).é (fun ω=>¬Å z.1 z.2∧6≤(qz W S z.1 z.2 ω).card):=Ã.ŷ _ _
 _≤∑_z:Ë F×Æ F,(À G:ℝ)^6*b^6:=by
  apply Ô;intro z _;by_cases hp:Å z.1 z.2;·simpa[hp]using hB
  ·simpa[hp]using sz (K:=K) W S w s hW hS z.1 z.2 hp
 _=_:=by simp only[ė,Ğ,au,ie,Ŏ,cK,fs,ĥ];ring
end Construction
end
namespace ċ
variable(F:Type*)[ag:ē F][ĉ:Ö F][í:É F](n K:ℕ)
noncomputable def Ζ:Ã (dh F n K):=Ã.pi (fun _:ñ n K=>Ã.uniform (Ë F))
theorem tp:Ζ F n K=Ã.uniform (dh F n K):=let _:=í;Ã.cV
variable{F n K}
abbrev đ(T:Á (ñ n K)):={e:ñ n K//e∈T}→Ë F
abbrev Ķ(T:Á (ñ n K)):={e:ñ n K//e∉T}→Ë F
def ĳ(T:Á (ñ n K))(x:đ (F:=F) T)(y:Ķ (F:=F) T):dh F n K:=(bB (fun e:ñ n K=>e∈T) (fun _=>Ë F)).symm (x,y)
@[simp]theorem ej(T:Á (ñ n K))(x:đ (F:=let _:=ag;let _:=ĉ;let _:=í;F) T)(y:Ķ (F:=F) T)(e:{e:ñ n K//e∈T}):ĳ T x y e.val=x e:=by simp[ĳ,bB,e.property]
@[simp]theorem fv(T:Á (ñ n K))(x:đ (F:=let _:=ag;let _:=ĉ;let _:=í;F) T)(y:Ķ (F:=F) T)(e:{e:ñ n K//e∉T}):ĳ T x y e.val=y e:=by simp[ĳ,bB,e.property]
def ϋ(T:Á (ñ n K))(x:đ (F:=F) T):dh F n K:=ĳ T x (fun _=>0)
theorem ov(Ê:Data F n)(T:Á (ñ n K))(x:đ (F:=F) T)(y:Ķ (F:=F) T)(i:õ n)(b:Ë F):ϑ Ê T (ĳ T x y) i b↔ϑ Ê T (ϋ T x) i b:=by apply tS;intro e he;change ĳ T x y (⟨e,he⟩:{e//e∈T}).val=ĳ T x (fun _=>0) (⟨e,he⟩:{e//e∈T}).val;rw[ej,ej]
theorem mD(T:Á (ñ n K))(P:dh F n K→Prop):(Ζ F n K).é P=(Ã.uniform (đ (F:=F) T)).È (fun x=>(Ã.uniform (Ķ (F:=F) T)).é (fun y=>P (ĳ T x y))):=by rw[tp];exact Ã.m5 (X:=dh F n K) (Y:=đ (F:=F) T) (Z:=Ķ (F:=F) T) (bB (fun e:ñ n K=>e∈T) (fun _=>Ë F)) P
theorem pw(T:Á (ñ n K))(P:dh F n K→Prop)(b:ℝ)(h:∀x:đ (F:=let _:=í;F) T,(Ã.uniform (Ķ (F:=F) T)).é (fun y=>P (ĳ T x y))≤b):(Ζ F n K).é P≤b:=Ã.vA (fun e:ñ n K=>e∈T) P b h
theorem uu(T:Á (ñ n K))(P:dh F n K→Prop)(LU:đ (F:=F) T→Prop)(b:ℝ)(hb:0≤b)(h:∀x:đ (F:=F) T,¬LU x→(Ã.uniform (Ķ (F:=F) T)).é (fun y=>P (ĳ T x y))≤b):(Ζ F n K).é P≤(Ã.uniform (đ (F:=F) T)).é LU+b:=by rw[mD T P];simpa only[Ã.bV]using Ã.y9 (Ã.uniform (đ (F:=F) T)) (Ã.uniform (Ķ (F:=F) T)) (fun z=>P (ĳ T z.1 z.2)) LU b hb h
end ċ
namespace ċ
variable{F:Type*}[ē F][Ö F][É F]{n K:ℕ}
noncomputable def ev(Ê:Data F n)(T:Á (ñ n K))(ì:dh F n K)(i:õ n):ℝ:=(Ã.uniform (Ë F)).é (ϑ Ê T ì i)
theorem xK(Ê:Data F n)(T:Á (ñ n K))(ì:dh F n K)(i:õ n):ev Ê T ì i≤1:=(Ã.uniform (Ë F)).prob_le_one _
theorem wR(Ê:Data F n)(T:Á (ñ n K))(ì:dh F n K)(i:õ n):ev Ê T ì i=((ab Ê T ì i).card:ℝ)/(À F:ℝ)^2:=by classical rw[ev,Ã.cg,iR,fr];rfl
theorem Ac(Ê:Data F n)(I:Á (õ n))(T:Á (ñ n K))(ì:dh F n K):(∑i∈I,ev Ê T ì i)=(Ι Ê I T ì:ℝ)/(À F:ℝ)^2:=by classical simp only[wR,Ι,bo,aJ,c7]
theorem Ap(Ê:Data F n)(T:Á (ñ n K))(x:đ (F:=F) T)(y:Ķ (F:=F) T)(i:õ n):ab Ê T (ĳ T x y) i=ab Ê T (ϋ T x) i:=by ext b;simp only[mj,ov]
theorem zu(Ê:Data F n)(I:Á (õ n))(T:Á (ñ n K))(x:đ (F:=F) T)(y:Ķ (F:=F) T):Ι Ê I T (ĳ T x y)=Ι Ê I T (ϋ T x):=by simp only[Ι,Ap]
theorem o3(Ê:Data F n)(I:Á (õ n))(T:Á (ñ n K))(a:ℝ):(Ζ F n K).é (fun ì=>(Ι Ê I T ì:ℝ)<a)=(Ã.uniform (đ (F:=F) T)).é (fun x=>(Ι Ê I T (ϋ T x):ℝ)<a):=by
 classical
  rw[mD T];simp only[zu];have hc(x:đ (F:=F) T):(Ã.uniform (Ķ (F:=F) T)).é (fun _=>(Ι Ê I T (ϋ T x):ℝ)<a)=if(Ι Ê I T (ϋ T x):ℝ)<a then 1 else 0:=by split_ifs with hx<;>simp[hx]
  simp_rw[hc];exact((Ã.uniform (đ (F:=F) T)).Ŝ _).symm
theorem og(T:Á (ñ n K))(x:đ (F:=F) T)(y:Ķ (F:=F) T):(fun e:{e:ñ n K//e∈T}=>ĳ T x y e.val)=x:=by funext e;exact ej T x y e
theorem pc(Ê:Data F n)(T:Á (ñ n K))(ì:dh F n K):ab Ê T (ϋ T (fun e:{e:ñ n K//e∈T}=>ì e.val))=ab Ê T ì:=by funext i;apply Finset.ext;intro b;rw[mj,mj];apply tS;intro e he;exact ej T (fun e=>ì e.val) (fun _=>0) ⟨e,he⟩
theorem iF(T:Á (ñ n K))(Q:dh F n K→Prop)(hQ:∀ì qQ:dh F n K,(∀e,e∉T→ì e=qQ e)→(Q ì↔Q qQ))(x:đ (F:=F) T):(Ã.uniform (Ķ (F:=F) T)).é (fun y=>Q (ĳ T x y))=(Ζ F n K).é Q:=by
 symm;rw[mD T Q];calc _=(Ã.uniform (đ (F:=F) T)).È (fun _=>(Ã.uniform (Ķ (F:=F) T)).é (fun y=>Q (ĳ T x y))):=by apply ô (Ã.È (Ã.uniform (đ (F:=F) T)));funext x';apply ô (Ã.é (Ã.uniform (Ķ (F:=F) T)));funext y;apply w8;apply hQ;intro e he;exact(fv T x' y ⟨e,he⟩).trans (fv T x y ⟨e,he⟩).symm
 _=_:=Ã.Š _ _
theorem vF(T:Á (ñ n K))(H:đ (F:=F) T→dh F n K→Prop)(b:ℝ)(HF:∀x:đ (F:=F) T,∀ì qQ:dh F n K,(∀e,e∉T→ì e=qQ e)→(H x ì↔H x qQ))(Ţ:∀x:đ (F:=F) T,(Ζ F n K).é (H x)≤b):(Ζ F n K).é (fun ì=>H (fun e:{e:ñ n K//e∈T}=>ì e.val) ì)≤b:=by
 apply pw T;intro x;calc _=(Ã.uniform (Ķ (F:=F) T)).é (fun y=>H x (ĳ T x y)):=by apply ô (Ã.é (Ã.uniform (Ķ (F:=F) T)));funext y;rw[og]
 _=(Ζ F n K).é (H x):=iF T (H x) (HF x) x
 _≤b:=Ţ x
end ċ
section
open scoped Classical
namespace Construction
variable{k F:Type*}[ē k][ē F][Fw:Ö k][Ö F][CK:É k][É F]
abbrev Ų(σ:k→+*F)(K:ℕ):=Ó σ→õ K→Ë F
def pG(σ:k→+*F)(K:ℕ):Ų σ K≃(õ (Ů σ K)→Ë F)where
 toFun b t:=b (Δ σ K t).1 (Δ σ K t).2;invFun b i j:=b ((ă (ae σ K)) (i,j));left_inv b:=by funext i j;simp only[Δ,aM]
 right_inv b:=by funext t;change b ((ă (ae σ K)) ((ă (ae σ K)).symm t))=b t;exact ô b ((ă (ae σ K)).apply_symm_apply t)
def ea(σ:k→+*F)(K:ℕ):Ų σ K≃ċ.dh F (À (Ó σ)) K where
 toFun b p:=b ((ă (Ó σ)).symm p.1) p.2;invFun b i j:=b ((ă (Ó σ)) i,j);left_inv b:=by funext i j;simp only[aM]
 right_inv b:=by funext p;simp only[yS,Prod.mk.eta]
theorem lw(σ:k→+*F)(K:ℕ):(bq (F:=F) (Ó σ) K).map (ea σ K)=ċ.Ζ F (À (Ó σ)) K:=let _:=Fw;let _:=CK;by rw[bq,Ã.cV,Ã.cW,ċ.tp]
def ar(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(ha:ù a)(K:ℕ)(b:Ų σ K):õ (Ů σ K)→à.ł (aW F) (Ĩ (À k) K):=fun t=>ad σ (á σ u v Ľ (Δ σ K t).1) a ha K (b (Δ σ K t).1 (Δ σ K t).2)
@[simp]theorem zH(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(ha:ù a)(K:ℕ)(b:Ų σ K)(i:Ó σ)(j:õ K):ar σ u v Ľ a ha K b ((ă (ae σ K)) (i,j))=ad σ (á σ u v Ľ i) a ha K (b i j):=by simp only[ar,Δ,aM]
theorem no(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(ha:ù a)(K:ℕ):(bq (F:=F) (Ó σ) K).map (ar σ u v Ľ a ha K)=Ã.pi (eU σ u v Ľ a ha K):=by
 let f:(õ (Ů σ K)→Ë F)→(õ (Ů σ K)→à.ł (aW F) (Ĩ (À k) K)):=fun b t=>ad σ (á σ u v Ľ (Δ σ K t).1) a ha K (b t);have FV:ar σ u v Ľ a ha K=f∘pG σ K:=rfl;rw[FV,←Ã.map_map];have D5:(bq (F:=F) (Ó σ) K).map (pG σ K)=Ã.pi (fun _:õ (Ů σ K)=>Ã.uniform (Ë F)):=by rw[bq,Ã.cV,Ã.cW,Ã.cV]
 rw[D5];exact Ã.map_pi (fun _=>Ã.uniform (Ë F)) (fun t=>ad σ (á σ u v Ľ (Δ σ K t).1) a ha K)
end Construction
end
namespace Construction
variable{k F:Type*}[ē k][ē F][É k][É F]
theorem eW(σ:k→+*F)(M:Ð F)(b:Ë F){p:Ë F}{l m:Æ k}(Cq:ϟ σ M b l≠ϟ σ M b m)(Ao:Å p (ϟ σ M b l))(A7:Å p (ϟ σ M b m)):p∈G9 (ý σ M b):=by
 have f6:l.1≠m.1:=by
  intro JD;have FH:(ϟ σ M b l).1=(ϟ σ M b m).1:=by simpa only[zf]using ô (ö σ M) JD
  exact Cq (ŝ (l:=ϟ σ M b l) (m:=ϟ σ M b m) (p:=p) FH Ao A7)
 obtain⟨q,hq,_⟩:=ο l m f6;have CR:Å (ý σ M b q) (ϟ σ M b l):=(Ϸ σ M b q l).2 hq.1;have DE:Å (ý σ M b q) (ϟ σ M b m):=(Ϸ σ M b q m).2 hq.2;have vP:p=ý σ M b q:=Ļ Cq Ao A7 CR DE;exact⟨q,vP.symm⟩
theorem jf(σ:k→+*F)(M:Ð F)(b:Ë F){p:Ë F}{l m:Æ k}(a7:p∉G9 (ý σ M b))(Ao:Å p (ϟ σ M b l))(A7:Å p (ϟ σ M b m)):ϟ σ M b l=ϟ σ M b m:=by by_contra Cq;exact a7 (eW σ M b Cq Ao A7)
end Construction
namespace Construction
variable{k F:Type*}[ē k][ē F]
variable[Ö k][ĉ:Ö F][ī:É k][É F]
def Ο(σ:k→+*F)(M:Ð F)(b:Ë F):Á (Ë F):=Û.image (ý σ M b)
@[simp]theorem bF(σ:k→+*F)(M:Ð F)(b p:Ë F):p∈Ο σ M b↔p∈G9 (ý σ M b):=let _:=ĉ;let _:=ī;by simp only[Ο,Ø,Ý,Ϯ,Set.mem_range]
theorem ek(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k){Ģ:Æ F}(bZ:Ģ∈Ā σ M b a):∃l:Æ k,ϟ σ M b l=Ģ:=by
 have o_:Ģ.1∈ß σ M∧∃y∈ĕ a,Å (ý σ M b y) Ģ:=by simpa only[Ā,Ä,Ý,Ϯ]using bZ
 obtain⟨t,_,ht⟩:=(ώ σ M Ģ.1).mp o_.1;obtain⟨y,_,hy⟩:=o_.2;refine⟨(some t,Ì (some t) y),?_⟩;exact(dJ σ M b y (some t) Ģ ht.symm hy).symm
theorem eY(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k){p:Ë F}{Ģ m:Æ F}(a7:p∉Ο σ M b)(bZ:Ģ∈Ā σ M b a)(hm:m∈Ā σ M b a)(l4:Å p Ģ)(A7:Å p m):Ģ=m:=by
 have wE:p∉G9 (ý σ M b):=by simpa only[bF]using a7
 obtain⟨l,rfl⟩:=ek σ M b a bZ;obtain⟨l',rfl⟩:=ek σ M b a hm;exact jf σ M b wE l4 A7
end Construction
namespace Construction
variable{G k F:Type*}[ē k][ē F]
variable[sG:Ö G][Ö k][Ö F]
variable[ξ:É G][É k][É F]
def š(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k):Prop:=∀i j:G,i≠j→∀p∈Ο σ (M i) (b i),∀y∈(ĕ a).image (ý σ (M j) (b j)),∀d∈ß σ (M j),Ì d p≠Ì d y
def ϳ(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k):Á (Æ F):=Û.biUnion (fun i=>Ā σ (M i) (b i) a)
def dS(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F):Á (Æ F):=(ϳ σ M b a).filter (fun Ģ=>Å p Ģ)
def Ŭ(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F):Á G:=Û.filter (fun i=>∃Ģ∈Ā σ (M i) (b i) a,Å p Ģ)
@[simp]theorem bR(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(Ģ:Æ F):Ģ∈ϳ σ M b a↔∃i,Ģ∈Ā σ (M i) (b i) a:=let _:=ξ;by simp only[ϳ,Ď,Ý,Ϯ]
@[simp]theorem eh(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F)(Ģ:Æ F):Ģ∈dS σ M b a p↔Ģ∈ϳ σ M b a∧Å p Ģ:=let _:=ξ;by simp only[dS,Ä]
@[simp]theorem gq(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F)(i:G):i∈Ŭ σ M b a p↔∃Ģ∈Ā σ (M i) (b i) a,Å p Ģ:=let _:=ξ;by simp only[Ŭ,Ä,Ý,Ϯ]
theorem bO(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(ol:š σ M b a){i j:G}(nI:i≠j){p:Ë F}(hp:p∈Ο σ (M i) (b i)){Ģ:Æ F}(bZ:Ģ∈Ā σ (M j) (b j) a):¬Å p Ģ:=let _:=sG;let _:=ξ;by obtain⟨f6,y,hy,D0⟩:=(af σ (M j) (b j) a Ģ).mp bZ;have Jp:ý σ (M j) (b j) y∈(ĕ a).image (ý σ (M j) (b j)):=Ø.mpr ⟨y,hy,rfl⟩;intro l4;exact ol i j nI p hp (ý σ (M j) (b j) y) Jp Ģ.1 f6 (l4.trans D0.symm)
theorem mN(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(ol:š σ M b a){i j:G}(nI:i≠j):c_ (Ā σ (M i) (b i) a) (Ā σ (M j) (b j) a):=by apply ų.mpr;intro Ģ PE PD;obtain⟨y,_,D0⟩:=((af σ (M i) (b i) a Ģ).mp PE).2;have KT:ý σ (M i) (b i) y∈Ο σ (M i) (b i):=(bF σ (M i) (b i) _).mpr ⟨y,rfl⟩;exact bO σ M b a ol nI KT PD D0
end Construction
namespace Construction
variable{G k F:Type*}[ē k][ē F]
variable[Ö G][Ö k][Ö F]
variable[É G][É k][É F]
def ϡ(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F)(i:{i//i∈Ŭ σ M b a p}):Æ F:=Classical.choose ((gq σ M b a p i.val).mp i.property)
theorem nd(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F)(i:{i//i∈Ŭ σ M b a p}):ϡ σ M b a p i∈Ā σ (M i.val) (b i.val) a∧Å p (ϡ σ M b a p i):=ı ((gq σ M b a p i.val).mp i.property)
theorem bL(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F)(i:{i//i∈Ŭ σ M b a p}):ϡ σ M b a p i∈Ā σ (M i.val) (b i.val) a:=(nd σ M b a p i).1
theorem eu(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F)(i:{i//i∈Ŭ σ M b a p}):Å p (ϡ σ M b a p i):=(nd σ M b a p i).2
theorem r2(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F)(ol:š σ M b a):č (ϡ σ M b a p):=by
 intro i j nI;apply Subtype.ext;by_contra r_;have GE:=mN σ M b a ol r_;have Pk:ϡ σ M b a p i∈Ā σ (M j.val) (b j.val) a:=by rw[nI];exact bL σ M b a p j
 exact(ų.mp GE) (bL σ M b a p i) Pk
def fo(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F)(i:{i//i∈Ŭ σ M b a p}):{Ģ//Ģ∈dS σ M b a p}:=⟨ϡ σ M b a p i,(eh σ M b a p _).mpr ⟨(bR σ M b a _).mpr ⟨i.val,bL σ M b a p i⟩,eu σ M b a p i⟩⟩
theorem k7(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F)(wE:∀i,p∉Ο σ (M i) (b i)):r5 (fo σ M b a p):=by intro Ģ;obtain⟨bZ,l4⟩:=(eh σ M b a p Ģ.val).mp Ģ.property;obtain⟨i,hi⟩:=(bR σ M b a Ģ.val).mp bZ;have jS:i∈Ŭ σ M b a p:=(gq σ M b a p i).mpr ⟨Ģ.val,hi,l4⟩;refine⟨⟨i,jS⟩,?_⟩;apply Subtype.ext;change ϡ σ M b a p ⟨i,jS⟩=Ģ.val;exact eY σ (M i) (b i) a (wE i) (bL σ M b a p ⟨i,jS⟩) hi (eu σ M b a p ⟨i,jS⟩) l4
theorem lJ(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F)(ol:š σ M b a)(wE:∀i,p∉Ο σ (M i) (b i)):ms (fo σ M b a p):=by
 constructor;·intro i j nI;exact r2 σ M b a p ol (ô nh nI)
 ·exact k7 σ M b a p wE
def k8(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F)(ol:š σ M b a)(wE:∀i,p∉Ο σ (M i) (b i)):{i//i∈Ŭ σ M b a p}≃{Ģ//Ģ∈dS σ M b a p}:=Ji (fo σ M b a p) (lJ σ M b a p ol wE)
theorem gd(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F)(ol:š σ M b a)(wE:∀i,p∉Ο σ (M i) (b i)):(dS σ M b a p).card=(Ŭ σ M b a p).card:=by simpa only[Ĺ]using(mZ (k8 σ M b a p ol wE)).symm
theorem l_(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F):dS σ M b a p=ϳ σ M b a∩û (ó p):=by ext Ģ;simp only[eh,Þ,Ű,ϩ]
theorem cc(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F)(ol:š σ M b a)(wE:∀i,p∉Ο σ (M i) (b i)):(ϳ σ M b a∩û (ó p)).card=(Ŭ σ M b a p).card:=by rw[←l_ σ M b a p];exact gd σ M b a p ol wE
theorem ig(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(p:Ë F)(ha:ù a)(i:{i//i∈Ŭ σ M b a p}):5≤(((ĕ a).image (ý σ (M i.val) (b i.val))).filter (fun q=>Å q (ϡ σ M b a p i))).card:=k1 σ (M i.val) (b i.val) a ha (bL σ M b a p i)
theorem fi(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k)(d:Õ F):Ā σ M b a∩û (ä d)=(Ā σ M b a).filter (fun Ģ=>Ģ.1=d):=by ext Ģ;simp only[Þ,Ä,Ű,lS];constructor<;>rintro⟨o_,f6⟩<;>exact⟨o_,f6.symm⟩
theorem gT(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k)(ha:ù a)(d:Õ F)(hd:d∈ß σ M):(Ā σ M b a∩û (ä d)).card=À k-1:=by rw[fi];exact aI σ M b a ha d hd
theorem ez(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(d:Õ F):ϳ σ M b a∩û (ä d)=(Û.filter (fun i=>d∈ß σ (M i))).biUnion (fun i=>Ā σ (M i) (b i) a∩û (ä d)):=by
 ext Ģ;constructor;·intro bZ;obtain⟨FS,mm⟩:=Þ.mp bZ;obtain⟨i,hi⟩:=(bR σ M b a Ģ).mp FS;have J5:d=Ģ.1:=(Ű (ä d) Ģ).mp mm;refine Ď.mpr ⟨i,Ä.mpr ⟨Ý _,?_⟩,Þ.mpr ⟨hi,mm⟩⟩;rw[J5];exact((af σ (M i) (b i) a Ģ).mp hi).1
 ·intro bZ;obtain⟨i,_,hi⟩:=Ď.mp bZ;obtain⟨A8,mm⟩:=Þ.mp hi;exact Þ.mpr ⟨(bR σ M b a Ģ).mpr ⟨i,A8⟩,mm⟩
theorem eZ(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(ha:ù a)(d:Õ F):(ϳ σ M b a∩û (ä d)).card≤(Û.filter (fun i=>d∈ß σ (M i))).card*(À k-1):=by rw[ez];refine ř.trans (Ay ?_);exact rm (fun i hi=>gT σ (M i) (b i) a ha d (Ä.mp hi).2)
end Construction
namespace Construction
variable{k F:Type*}[ē k][ē F]
variable[É k][É F][Ö k][Ö F]
def ϊ(σ:k→+*F)(u v:k)(Ľ:u≠v):ċ.Data F (À (Ó σ))where W i:=dd σ u v Ľ ((ă (Ó σ)).symm i);bP i:=Ō σ u v Ľ ((ă (Ó σ)).symm i)
@[simp]theorem Dg(σ:k→+*F)(u v:k)(Ľ:u≠v)(i:Ó σ):(ϊ σ u v Ľ).W ((ă (Ó σ)) i)=dd σ u v Ľ i:=by simp only[ϊ,aM]
@[simp]theorem Cb(σ:k→+*F)(u v:k)(Ľ:u≠v)(i:Ó σ):(ϊ σ u v Ľ).bP ((ă (Ó σ)) i)=Ō σ u v Ľ i:=by simp only[ϊ,aM]
def aF(s:ℕ):ℕ:=s^2+s+2
theorem sS(σ:k→+*F)(hs:2≤À k):À (Ó σ)≤2*À F:=by
 have op:1≤À k-1:=by omega
 have Gd:À (Ó σ)≤À (Ó σ)*(À k-1):=by simpa only[w']using cf (À (Ó σ)) op
 exact Gd.trans (fm σ)
theorem fL(σ:k→+*F)(u v:k)(Ľ:u≠v)(d:Õ F):(Û.filter (fun i=>d∈(ϊ σ u v Ľ).bP i)).card≤2:=by
 classical
  let e:=ă (Ó σ);let I:=Û.filter (fun i=>d∈(ϊ σ u v Ľ).bP i);let J:=Û.filter (fun i=>d∈Ō σ u v Ľ i);have bA:I.image e.symm⊆J:=by intro i hi;obtain⟨j,hj,rfl⟩:=Ø.mp hi;exact Ä.mpr ⟨Ý _,(Ä.mp hj).2⟩
  have hc:=ã bA;rw[Đ _ e.symm.injective]at hc;exact hc.trans (fA σ u v Ľ d)
theorem tP(σ:k→+*F)(u v:k)(Ľ:u≠v)(hs:2≤À k):ċ.Bounded (aF (À k)) (ϊ σ u v Ľ):=by
 classical
  have Gt:2≤aF (À k):=by unfold aF;omega
  refine⟨?_,?_,?_,?_⟩;·exact(sS σ hs).trans (eA (À F) Gt)
  ·intro i;change(dd σ u v Ľ ((ă (Ó σ)).symm i)).card≤_;rw[wJ];unfold aF;omega
  ·intro i;have hc:=yB σ u v Ľ ((ă (Ó σ)).symm i);change(Ō σ u v Ľ ((ă (Ó σ)).symm i)).card≤_;unfold aF;omega
  ·intro d;exact(fL σ u v Ľ d).trans Gt
def g6(σ:k→+*F){K:ℕ}(ì:ċ.dh F (À (Ó σ)) K)(Ĳ:õ (À (Ó σ))→õ K)(i:Ó σ):Ë F:=ì ((ă (Ó σ)) i,Ĳ ((ă (Ó σ)) i))
theorem rx(σ:k→+*F)(u v:k)(Ľ:u≠v){K:ℕ}(ì:ċ.dh F (À (Ó σ)) K)(Ĳ:õ (À (Ó σ))→õ K)(qA:∀i j,i≠j→¬ċ.dt (ϊ σ u v Ľ) i j (ì (i,Ĳ i)) (ì (j,Ĳ j)))(i j:Ó σ)(nI:i≠j)(x y:Ë k)(d:Õ F)(hd:d∈Ō σ u v Ľ i∪Ō σ u v Ľ j):Ì d (ý σ (á σ u v Ľ i) (g6 σ ì Ĳ i) x)≠Ì d (ý σ (á σ u v Ľ j) (g6 σ ì Ĳ j) y):=by
 classical
  let e:=ă (Ó σ);intro dr;apply qA (e i) (e j) (fun h=>nI (e.injective h));refine⟨(á σ u v Ľ i).apply (km σ x),?_,(á σ u v Ľ j).apply (km σ y),?_,d,?_,?_⟩;·change(á σ u v Ľ i).apply (km σ x)∈dd σ u v Ľ (e.symm (e i));rw[e.symm_apply_apply];exact Ø.mpr ⟨x,Ý _,rfl⟩
  ·change(á σ u v Ľ j).apply (km σ y)∈dd σ u v Ľ (e.symm (e j));rw[e.symm_apply_apply];exact Ø.mpr ⟨y,Ý _,rfl⟩
  ·change d∈Ō σ u v Ľ (e.symm (e i))∪Ō σ u v Ľ (e.symm (e j));simpa only[e.symm_apply_apply]using hd
  ·rw[ċ.eg];exact uZ.mpr (by simpa only[ý,g6,e]using dr)
theorem n1(σ:k→+*F)(u v:k)(Ľ:u≠v){K:ℕ}(ì:ċ.dh F (À (Ó σ)) K)(Ĳ:õ (À (Ó σ))→õ K)(qA:∀i j,i≠j→¬ċ.dt (ϊ σ u v Ľ) i j (ì (i,Ĳ i)) (ì (j,Ĳ j)))(a:Ú k):š σ (á σ u v Ľ) (g6 σ ì Ĳ) a:=by classical intro i j nI p hp q hq d hd;obtain⟨x,rfl⟩:=(bF σ (á σ u v Ľ i) (g6 σ ì Ĳ i) p).mp hp;obtain⟨y,_,rfl⟩:=Ø.mp hq;apply rx σ u v Ľ ì Ĳ qA i j nI x y d;exact bM _ (ck σ u v Ľ j hd)
end Construction
section
open Filter Topology
open scoped Classical
namespace Construction
def bQ(s K:ℕ):ℝ:=128*(K:ℝ)^6*(s:ℝ)^12
theorem z6(s K N:ℕ){q:ℝ}(hq:1≤q)(hN:(N:ℝ)*(s-1:ℕ)≤2*q):q^3*(q+1)*(N:ℝ)^6*((K:ℝ)*(s^2:ℕ)*(s-1:ℕ)/q^2)^6≤bQ s K/q^2:=by
 have b_:0<q:=by linarith
 have O5:q≠0:=b_.ne';have bk:(N:ℝ)*((K:ℝ)*(s^2:ℕ)*(s-1:ℕ)/q^2)≤2*(K:ℝ)*(s:ℝ)^2/q:=by
  calc _=(K:ℝ)*(s:ℝ)^2*((N:ℝ)*(s-1:ℕ))/q^2:=by push_cast;ring
  _≤(K:ℝ)*(s:ℝ)^2*(2*q)/q^2:=by
   apply Ę;·exact Í hN (by positivity)
   ·positivity
  _=2*(K:ℝ)*(s:ℝ)^2/q:=by field_simp[O5]
 have op:q^3*(q+1)≤2*q^4:=by
  calc _≤q^3*(2*q):=Í (by linarith) (by positivity)
  _=2*q^4:=by ring
 calc _=q^3*(q+1)*((N:ℝ)*((K:ℝ)*(s^2:ℕ)*(s-1:ℕ)/q^2))^6:=by rw[w9];ring
 _≤q^3*(q+1)*(2*(K:ℝ)*(s:ℝ)^2/q)^6:=Í (ď (by positivity) bk 6) (by positivity)
 _≤2*q^4*(2*(K:ℝ)*(s:ℝ)^2/q)^6:=Î op (by positivity)
 _=bQ s K/q^2:=by unfold bQ;field_simp[O5];ring
theorem vk(s K:ℕ):ϧ (fun q:ℕ=>bQ s K/(q:ℝ)^2) ϖ (𝓝 0):=by have h:ϧ (fun q:ℝ=>bQ s K/q^2) ϖ (𝓝 0):=tendsto_const_nhds.div_atTop (Op (by decide:(2:ℕ)≠0));exact h.comp Ϣ
theorem uP(s K:ℕ){η:ℝ}(Rk:0<η):∃Q:ℕ,∀q:ℕ,Q≤q→bQ s K/(q:ℝ)^2≤η:=by exact cM.mp ((vk s K).eventually_le_const Rk)
variable{k F:Type*}[ē k][ē F][Ö k][Ö F]
variable[É k][É F]
theorem yp(σ:k→+*F)(u v:k)(Ľ:u≠v)(K:ℕ):1-bQ (À k) K/(À F:ℝ)^2≤(bq (F:=F) (Ó σ) K).é (w7 (dd σ u v Ľ) (ĺ σ u v Ľ)):=by
 have RF:=y_ (K:=K) (dd σ u v Ľ) (ĺ σ u v Ľ) (À k^2) (À k-1) (fun i=>Ay (wJ σ u v Ľ i)) (fun i=>Ay (vd σ u v Ľ i));have hq:(1:ℝ)≤À F:=by exact_mod_cast(di (ŕ (α:=F)))
 have hN:(À (Ó σ):ℝ)*(À k-1:ℕ)≤2*(À F:ℝ):=by exact_mod_cast fm σ
 have Ţ:=RF.trans (z6 (À k) K (À (Ó σ)) hq hN);rw[Ã.e6]at Ţ;linarith
end Construction
end
section
open scoped Classical
namespace à
variable{P:Type*}[É P]{ò:Á (Á P)}{D n:ℕ}
def ba(ignore:Á (Á P))(Ő:Á P)(a:ł ò D):Á P:=aS ignore a∩Ő
def BN(ignore:Á (Á P))(Ő:Á P)(a:ł ò D):Prop:=(ba ignore Ő a).Nonempty
@[simp]theorem EH(ignore:Á (Á P))(Ő:Á P):ba ignore Ő (dR ò D)=∅:=by rfl
theorem ky(ignore:Á (Á P))(Ő:Á P)(a:ł ò D)(H:ℕ)(rI:∀L∈ò,L∉ignore→(L∩Ő).card≤H):(ba ignore Ő a).card≤D*H:=by
 let A:=a.val.filter (fun L=>L.val∉ignore);change(A.biUnion nh∩Ő).card≤D*H;rw[Finset.biUnion_inter];calc _≤∑L∈A,(L.val∩Ő).card:=ř
 _≤∑_L∈A,H:=Ô fun L hL=>rI L.val L.property (Ä.mp hL).2
 _=A.card*H:=by simp
 _≤D*H:=eA H ((GY a.val _).trans a.property)
private theorem eo{A B K:Á P}(h:A\B⊆K):(A.card:ℝ)-(B.card:ℝ)≤(K.card:ℝ):=by
 have hc:A.card≤K.card+B.card:=(BB (s:=A) (t:=B)).trans (gV (ã h) B.card);have hr:(A.card:ℝ)≤(K.card:ℝ)+(B.card:ℝ):=by exact_mod_cast hc
 linarith
variable[BS:Ö P]
def ø(ignore:Á (Á P))(Ő:Á P)(ω:õ n→ł ò D):ℝ:=((Ĕ ignore ω∩Ő).card:ℝ)
theorem qH(ignore:Á (Á P))(Ő:Á P)(ω:õ n→ł ò D)(i:õ n)(a:ł ò D):(Ĕ ignore (ğ ω i a)∩Ő)\(Ĕ ignore ω∩Ő)⊆ba ignore Ő (ω i):=by
 intro x hx;rcases Ą.mp hx with⟨Jr,Jq⟩;rcases Þ.mp Jr with⟨MT,OI⟩;refine Þ.mpr ⟨?_,OI⟩;by_contra L9;apply Jq;refine Þ.mpr ⟨aU.mpr ?_,OI⟩;intro j;by_cases Iv:j=i;·grind
 ·have hj:=aU.mp MT j;grind
theorem qI(ignore:Á (Á P))(Ő:Á P)(ω:õ n→ł ò D)(i:õ n)(a:ł ò D):(Ĕ ignore ω∩Ő)\(Ĕ ignore (ğ ω i a)∩Ő)⊆ba ignore Ő a:=by
 intro x hx;rcases Ą.mp hx with⟨Jq,Jr⟩;rcases Þ.mp Jq with⟨MT,OI⟩;refine Þ.mpr ⟨?_,OI⟩;by_contra L_;apply Jr;refine Þ.mpr ⟨aU.mpr ?_,OI⟩;intro j;by_cases Iv:j=i;·grind
 ·have hj:=aU.mp MT j;grind
theorem jO(ignore:Á (Á P))(Ő:Á P)(ω:õ n→ł ò D)(i:õ n)(a:ł ò D):-(ba ignore Ő a).card≤ø ignore Ő (ğ ω i a)-ø ignore Ő ω∧ø ignore Ő (ğ ω i a)-ø ignore Ő ω≤(ba ignore Ő (ω i)).card:=by have TY:=eo (qH ignore Ő ω i a);have Tg:=eo (qI ignore Ő ω i a);change-(ba ignore Ő a).card≤((Ĕ ignore (ğ ω i a)∩Ő).card:ℝ)-(Ĕ ignore ω∩Ő).card∧_;exact⟨by grind,TY⟩
theorem st(ignore:Á (Á P))(Ő:Á P)(ω:õ n→ł ò D)(i:õ n)(a:ł ò D):|ø ignore Ő (ğ ω i a)-ø ignore Ő ω|≤(ba ignore Ő (ω i)).card+(ba ignore Ő a).card:=by obtain⟨FN,G4⟩:=jO ignore Ő ω i a;grind
theorem ke(ignore:Á (Á P))(Ő:Á P)(ω:õ n→ł ò D)(i:õ n):0≤ø ignore Ő (ğ ω i (dR ò D))-ø ignore Ő ω∧ø ignore Ő (ğ ω i (dR ò D))-ø ignore Ő ω≤(ba ignore Ő (ω i)).card:=by simpa using jO ignore Ő ω i (dR ò D)
theorem th(ignore:Á (Á P))(Ő:Á P)(ω:õ n→ł ò D)(i:õ n):|ø ignore Ő ω-ø ignore Ő (ğ ω i (dR ò D))|≤(ba ignore Ő (ω i)).card:=by obtain⟨FN,G4⟩:=ke ignore Ő ω i;grind
theorem uw(ignore:Á (Á P))(Ő:Á P)(ω:õ n→ł ò D)(i:õ n)(h:¬BN ignore Ő (ω i)):ø ignore Ő ω=ø ignore Ő (ğ ω i (dR ò D)):=by have he:=gg.mp h;obtain⟨FN,G4⟩:=ke ignore Ő ω i;rw[he,bg,On]at G4;grind
theorem pS(ignore:Á (Á P))(Ő:Á P)(H:ℕ)(rI:∀L∈ò,L∉ignore→(L∩Ő).card≤H)(ω:õ n→ł ò D)(i:õ n):|ø ignore Ő ω-ø ignore Ő (ğ ω i (dR ò D))|≤D*H:=by apply(th ignore Ő ω i).trans;exact_mod_cast ky ignore Ő (ω i) H rI
section
variable{Ω:Type*}[Ö Ω]
theorem ox(μ:Ã Ω)(S:Ω→Á P)(Ő:Á P):μ.È (fun ω=>(S ω∩Ő).card)=∑x∈Ő,μ.é (fun ω=>x∈S ω):=let _:=BS;by
 have hc(ω:Ω):((S ω∩Ő).card:ℝ)=∑x∈Ő,if x∈S ω then 1 else 0:=by simp[Cs]
 simp only[Ã.È,hc,Ŋ,Ã.é,mul_ite,kH,mul_zero];calc _=∑x∈Ő,∑ω,if x∈S ω then μ.weight ω else 0:=Ĵ
 _=_:=by ring
theorem xs(μ:Ã Ω)(S:Ω→Á P)(Ő:Á P):μ.é (fun ω=>(S ω∩Ő).Nonempty)≤∑x∈Ő,μ.é (fun ω=>x∈S ω):=by rw[←ox μ S Ő];apply μ.gY;all_goals simp
end
theorem Fu(μ:Ã (ł ò D))(ignore:Á (Á P))(Ő:Á P):μ.é (BN ignore Ő)≤∑x∈Ő,μ.é (fun a=>x∈aS ignore a):=xs μ (aS ignore) Ő
theorem fM(μ:õ n→Ã (ł ò D))(ignore:Á (Á P))(Ő:Á P):(Ã.pi μ).È (ø ignore Ő)=∑x∈Ő,(Ã.pi μ).é (fun ω=>x∈Ĕ ignore ω):=ox (Ã.pi μ) (Ĕ ignore) Ő
end à
end
section
open scoped Classical
namespace à.ķ
variable{F:Type*}[ē F][Ö F][É F]{D:ℕ}{δ:ℝ}(æ:ķ F D δ)
theorem oy(Ő:Á (Ë F)):æ.o7.È (ø ∅ Ő)=æ.a5*(Ő.card:ℝ):=by change(Ã.pi æ.jq).È (ø ∅ Ő)=_;rw[fM];simp_rw[æ.i1];simp[c9]
theorem xL:æ.o7.È (ø ∅ (Û:Á (Ë F)))=æ.a5*(À F:ℝ)^2:=by rw[æ.oy];simp only[Ğ,iR,fr]
theorem tU(l:Æ F):æ.o7.È (ø ∅ (Ñ l))=æ.a5*(À F:ℝ):=by simpa only[cq]using æ.oy (Ñ l)
theorem yl(l:Æ F):æ.o7.é (fun ω=>Ñ l∈cC ω)≤(D:ℝ)/(À F:ℝ):=by
 change(Ã.pi æ.jq).é (fun ω=>Ñ l∈cC ω)≤_;calc _=(Ã.pi æ.jq).é (fun ω=>∃i,∃S∈(ω i).val,S.val=Ñ l):=by congr 1;funext ω;exact w8 n_
 _≤∑i,(Ã.pi æ.jq).é (fun ω=>∃S∈(ω i).val,S.val=Ñ l):=Ã.ŷ (Ã.pi æ.jq) (fun i ω=>∃S∈(ω i).val,S.val=Ñ l)
 _=∑i,(æ.jq i).é (fun a=>∃S∈a.val,S.val=Ñ l):=by apply ç rfl;intro i _;exact Ã.tm æ.jq i (fun a=>∃S∈a.val,S.val=Ñ l)
 _≤(D:ℝ)/(À F:ℝ):=æ.Fv l
theorem p6(l:Æ F)(ω:æ.Config)(x:Ë F)(hx:x∈Ĕ {Ñ l} ω):x∈Ĕ ∅ ω∨Ñ l∈cC ω:=by
 by_cases s1:Ñ l∈cC ω;·exact bn s1
 ·left;have dr:=b4 (ignore:=∅) (ω:=ω) s1;simp only[HX]at dr;exact dr▸hx
theorem vB(l:Æ F)(x:Ë F):æ.o7.é (fun ω=>x∈Ĕ {Ñ l} ω)≤æ.a5+(D:ℝ)/(À F:ℝ):=by
 calc _≤æ.o7.é (fun ω=>x∈Ĕ ∅ ω∨Ñ l∈cC ω):=æ.o7.ϱ (fun ω hx=>æ.p6 l ω x hx)
 _≤æ.o7.é (fun ω=>x∈Ĕ ∅ ω)+æ.o7.é (fun ω=>Ñ l∈cC ω):=æ.o7.dN _ _
 _≤æ.a5+(D:ℝ)/(À F:ℝ):=Ž (æ.i1 x).le (æ.yl l)
theorem lC(l:Æ F):æ.a5*(À F:ℝ)≤æ.o7.È (ø {Ñ l} (Ñ l))∧æ.o7.È (ø {Ñ l} (Ñ l))≤æ.a5*(À F:ℝ)+(D:ℝ):=by
 constructor;·rw[←æ.tU l];apply æ.o7.am;intro ω;change((Ĕ ∅ ω∩Ñ l).card:ℝ)≤((Ĕ {Ñ l} ω∩Ñ l).card:ℝ);apply ś.mpr;apply ã;intro x hx;rcases Þ.mp hx with⟨hs,hl⟩;exact Þ.mpr ⟨pr (s0 {Ñ l}) ω hs,hl⟩
 ·change(Ã.pi æ.jq).È (ø {Ñ l} (Ñ l))≤_;rw[fM];calc _≤∑_x∈Ñ l,(æ.a5+(D:ℝ)/(À F:ℝ)):=Ô fun x _=>æ.vB l x
  _=(À F:ℝ)*(æ.a5+(D:ℝ)/(À F:ℝ)):=by simp only[ė,ĥ,cq]
  _=æ.a5*(À F:ℝ)+(D:ℝ):=by
   have hq:(À F:ℝ)≠0:=by exact_mod_cast(rl (α:=F))
   rw[G7,Oi (D:ℝ) hq,c9 (À F:ℝ) æ.a5]
end à.ķ
end
lemma vu{Ω:Type*}[Ö Ω](w:Ω→ℝ)(hw:∀ω,0≤w ω)(kp:(∑ω,w ω)=1)(g:Ω→ℝ)(b C r:ℝ)(E:Ω→Prop)[ln E](Ţ:∀ω,|g ω-b|≤C)(a7:∀ω,¬E ω→ g ω=b)(Dc:(∑ω,if E ω then w ω else 0)≤r):let m:=∑ω,w ω*g ω;(∑ω,w ω*(g ω-m))=0∧(∀ω,|g ω-m|≤2*C)∧(∑ω,w ω*(g ω-m)^2)≤C^2*r:=by
 classical
  let m:ℝ:=∑ω,w ω*g ω;change(∑ω,w ω*(g ω-m))=0∧(∀ω,|g ω-m|≤2*C)∧(∑ω,w ω*(g ω-m)^2)≤C^2*r;have HE(a:ℝ):(∑ω,w ω*a)=a:=by rw[←c7,kp,jn]
  have RS:b-C≤ m:=by
   calc b-C=∑ω,w ω*(b-C):=(HE _).symm
   _≤∑ω,w ω*g ω:=by apply Ô;intro ω _;apply Í _ (hw ω);have FN:=(zL.mp (Ţ ω)).1;linarith
   _=m:=rfl
  have RV:m≤b+C:=by
   calc m=∑ω,w ω*g ω:=rfl
   _≤∑ω,w ω*(b+C):=by apply Ô;intro ω _;apply Í _ (hw ω);have G4:=(zL.mp (Ţ ω)).2;linarith
   _=b+C:=HE _
  have FL:(∑ω,w ω*(g ω-m))=0:=by
   calc(∑ω,w ω*(g ω-m))=(∑ω,w ω*g ω)-(∑ω,w ω*m):=by simp only[Kr,c6]
   _=m-m:=by change m-(∑ω,w ω*m)=m-m;rw[HE m]
   _=0:=Aw m
  have FW:∀ω,|g ω-m|≤2*C:=by intro ω;rcases zL.mp (Ţ ω)with⟨FN,G4⟩;apply zL.mpr;constructor<;>linarith
  have JC:∀ω,(g ω-b)^2≤C^2:=by
   intro ω;rcases zL.mp (Ţ ω)with⟨FN,G4⟩;have Nk:0≤C-(g ω-b):=by linarith
   have O8:0≤C+(g ω-b):=by linarith
   have Me:=ą Nk O8;nlinarith
  have z0:(∑ω,w ω*(g ω-b)^2)≤C^2*r:=by
   calc
   (∑ω,w ω*(g ω-b)^2)≤∑ω,(if E ω then w ω else 0)*C^2:=by
    apply Ô;intro ω _;by_cases hE:E ω;·simp only[v9 hE];exact Í (JC ω) (hw ω)
    ·simp[hE,a7 ω hE]
   _=(∑ω,if E ω then w ω else 0)*C^2:=by rw[c7]
   _≤r*C^2:=Î Dc (ť C)
   _=C^2*r:=c9 _ _
  have Im:(∑ω,w ω*(g ω-b)^2)=(∑ω,w ω*(g ω-m)^2)+(m-b)^2:=by
   calc(∑ω,w ω*(g ω-b)^2)=∑ω,(w ω*(g ω-m)^2+(w ω*(g ω-m))*(2*(m-b))+w ω*(m-b)^2):=by apply ç rfl;intro ω _;ring
   _=(∑ω,w ω*(g ω-m)^2)+(∑ω,w ω*(g ω-m))*(2*(m-b))+(∑ω,w ω)*(m-b)^2:=by rw[Ĥ,Ĥ,←c7,←c7]
   _=(∑ω,w ω*(g ω-m)^2)+(m-b)^2:=by simp only[FL,kp,zero_mul,jn,C']
  refine⟨FL,FW,?_⟩;have K6:=ť (m-b);linarith[Im,z0]
lemma Ã.y5{Ω:Type*}[Ö Ω](μ:Ã Ω)(g:Ω→ℝ)(b C r:ℝ)(E:Ω→Prop)[ln E](Ţ:∀ω,|g ω-b|≤C)(a7:∀ω,¬E ω→ g ω=b)(Dc:μ.é E≤r):μ.È (fun ω=>g ω-μ.È g)=0∧(∀ω,|g ω-μ.È g|≤2*C)∧μ.È (fun ω=>(g ω-μ.È g)^2)≤C^2*r:=by exact@vu Ω _ μ.weight μ.nonneg μ.total g b C r E (fun ω=>Ŵ (E ω)) Ţ a7 Dc
namespace Exposure
variable{bd:Type*}[p_:Ö bd]
def Db(n:SM):(õ (n+1)→bd)≃bd×(õ n→bd)where
 toFun w:=(w 0,fun i=>w i.succ);invFun p:=b0 p.1 p.2;left_inv w:=by funext i;refine Fin.cases ?_ (fun j=>?_) i<;>rfl
 right_inv p:=by rcases p with⟨x,lO⟩;rfl
theorem Er{n:SM}(w:õ (n+1)→bd):b0 (w 0) (fun i=>w i.succ)=w:=let _:=p_;(Db n).left_inv w
def al{n:SM}(mu:õ (n+1)→Ã bd)(f:(õ (n+1)→bd)→ℝ)(x:bd):ℝ:=(Ã.pi (fun i:õ n=>mu i.succ)).È (fun lO=>f (b0 x lO))
theorem sc{n:SM}(mu:õ (n+1)→Ã bd)(f:(õ (n+1)→bd)→ℝ):(Ã.pi mu).È f=(mu 0).È (al mu f):=by
 classical
  change(∑w,(∏i,(mu i).weight (w i))*f w)=∑x,(mu 0).weight x*(∑lO:õ n→bd,(∏i,(mu i.succ).weight (lO i))*f (b0 x lO));calc _=∑p:bd×(õ n→bd),((mu 0).weight p.1*∏i,(mu i.succ).weight (p.2 i))*f (b0 p.1 p.2):=by refine Fintype.sum_equiv (Db n) _ _ ?_;intro w;change(∏i,(mu i).weight (w i))*f w=((mu 0).weight (w 0)*∏i:õ n,(mu i.succ).weight (w i.succ))*f (b0 (w 0) (fun i=>w i.succ));rw[Er,Fin.prod_univ_succ]
  _=_:=by rw[pK];apply ç rfl;intro x _;rw[Ŋ];apply ç rfl;intro lO _;ring
def kE(M:ℝ):(n:SM)→(õ n→Ã bd)→((õ n→bd)→ℝ)→(õ n→ℝ)→Prop|0,_,_,_=>True|n+1,mu,f,v=>(∀x,|al mu f x-(mu 0).È (al mu f)|≤M)∧(mu 0).È (fun x=>(al mu f x-(mu 0).È (al mu f))^2)≤v 0∧∀x,kE M n (fun i=>mu i.succ) (fun lO=>f (b0 x lO)) (fun i=>v i.succ)
theorem jv{A:Type*}[Ö A](p:Ã A)(f g:A→ℝ)(C:ℝ)(h:∀a,|f a-g a|≤C):|p.È f-p.È g|≤C:=by
 have FN:p.È (fun a=>g a-C)≤p.È f:=by apply p.am;intro a;have hh:=(zL.mp (h a)).1;linarith
 have G4:p.È f≤p.È (fun a=>g a+C):=by apply p.am;intro a;have hh:=(zL.mp (h a)).2;linarith
 rw[Ã.jc,Ã.Š]at FN;rw[Ã.cm,Ã.Š]at G4;exact zL.mpr ⟨by linarith,by linarith⟩
theorem CC{A:Type*}[Ö A](p:Ã A)(f:A→ℝ)(C:ℝ)(h:∀a,|f a|≤C):p.È (fun a=>(f a)^2)≤C^2:=by
 calc _≤p.È (fun _=>C^2):=by apply p.am;intro a;rcases zL.mp (h a)with⟨hl,hu⟩;have hp:0≤(C-f a)*(C+f a):=ą (by linarith) (by linarith);nlinarith
 _=C^2:=p.Š _
theorem pN{n:SM}(x y:bd)(lO:õ n→bd):ğ (b0 (n:=let _:=p_;n) (α:=fun _:õ (n+1)=>bd) x lO) 0 y=b0 (n:=n) (α:=fun _:õ (n+1)=>bd) y lO:=Fin.update_cons_zero (n:=n) (α:=fun _:õ (n+1)=>bd) x lO y
theorem zA{n:SM}(x y:bd)(lO:õ n→bd)(i:õ n):b0 (n:=let _:=p_;n) (α:=fun _:õ (n+1)=>bd) x (ğ lO i y)=ğ (b0 (n:=n) (α:=fun _:õ (n+1)=>bd) x lO) i.succ y:=Fin.cons_update (n:=n) (α:=fun _:õ (n+1)=>bd) x lO i y
theorem nv(M:ℝ)(n:SM)(mu:õ n→Ã bd)(f:(õ n→bd)→ℝ)(c:õ n→ℝ)(vS:∀i w x,|f (ğ w i x)-f w|≤c i)(hM:∀i,c i≤M):kE M n mu f (fun i=>(c i)^2):=by
 classical
  induction n with
  |zero=>trivial
  |succ n ih=>
   have PJ(x y:bd):|al mu f x-al mu f y|≤c 0:=by apply jv;intro lO;simpa only[pN]using vS 0 (b0 y lO) x
   have zZ(x:bd):|al mu f x-(mu 0).È (al mu f)|≤c 0:=by have hh:=jv (mu 0) (fun _=>al mu f x) (al mu f) (c 0) (PJ x);simpa only[Ã.Š]using hh
   refine⟨fun x=>(zZ x).trans (hM 0),?_,?_⟩;·exact CC (mu 0) (fun x=>al mu f x-(mu 0).È (al mu f)) (c 0) zZ
   ·intro x;refine ih (fun i=>mu i.succ) (fun lO=>f (b0 x lO)) (fun i=>c i.succ) ?_ (fun i=>hM i.succ);intro i lO y;simpa only[zA]using vS i.succ (b0 x lO) y
theorem rO(M:ℝ)(n:SM)(mu:õ n→Ã bd)(f:(õ n→bd)→ℝ)(e:bd)(C r:õ n→ℝ)(BN:õ n→bd→Prop)(z0:∀i w,|f w-f (ğ w i e)|≤C i)(a7:∀i w,¬BN i (w i)→f w=f (ğ w i e))(Dc:∀i,(mu i).é (BN i)≤r i)(hM:∀i,2*C i≤M):kE M n mu f (fun i=>(C i)^2*r i):=by
 classical
  induction n with
  |zero=>trivial
  |succ n ih=>
   have GA(x:bd):|al mu f x-al mu f e|≤C 0:=by apply jv;intro lO;simpa only[pN]using z0 0 (b0 x lO)
   have FQ(x:bd)(hx:¬BN 0 x):al mu f x=al mu f e:=by apply ô ((Ã.pi (fun i:õ n=>mu i.succ)).È);funext lO;simpa only[pN]using a7 0 (b0 x lO) hx
   rcases Ã.y5 (mu 0) (al mu f) (al mu f e) (C 0) (r 0) (BN 0) GA FQ (Dc 0)with⟨q0,zZ,a6⟩;refine⟨fun x=>(zZ x).trans (hM 0),a6,?_⟩;intro x;refine ih (fun i=>mu i.succ) (fun lO=>f (b0 x lO)) (fun i=>C i.succ) (fun i=>r i.succ) (fun i=>BN i.succ) ?_ ?_ (fun i=>Dc i.succ) (fun i=>hM i.succ);·intro i lO;simpa only[zA]using z0 i.succ (b0 x lO)
   ·intro i lO fc;simpa only[zA]using a7 i.succ (b0 x lO) fc
end Exposure
namespace Ã
lemma dl{Ω:Type*}[Ö Ω](p:Ã Ω)(c:ℝ)(f:Ω→ℝ):p.È (fun a=>c*f a)=c*p.È f:=by classical unfold È;rw[Ŋ];grind
lemma yD{x:ℝ}(hx:|x|≤1):Ò x≤1+x+x^2:=by have h:=(le_abs_self (Ò x-1-x)).trans (Real.abs_exp_sub_one_sub_id_le hx);grind
lemma pd{Ω:Type*}[Ö Ω](p:Ã Ω)(z:Ω→ℝ)(M v θ:ℝ)(hz:p.È z=0)(Ţ:∀a,|z a|≤M)(a6:p.È (fun a=>(z a)^2)≤v)(KD:|θ| *M≤1):p.È (fun a=>Ò (θ*z a))≤Ò (θ^2*v):=by
 classical
  have cX(a:Ω):Ò (θ*z a)≤1+θ*z a+θ^2*(z a)^2:=by
   have LA:|θ*z a|≤1:=calc|θ*z a|=|θ| *|z a|:=abs_mul _ _
   _≤|θ| *M:=Í (Ţ a) (abs_nonneg θ)
   _≤1:=KD;have he:=yD LA;grind
  have Nm:(∑a,p.weight a*(θ*z a))=θ*p.È z:=by exact dl p θ z
  have O2:(∑a,p.weight a*(θ^2*(z a)^2))=θ^2*p.È (fun a=>(z a)^2):=by exact dl p (θ^2) (fun a=>(z a)^2)
  calc p.È (fun a=>Ò (θ*z a))≤p.È (fun a=>1+θ*z a+θ^2*(z a)^2):=by unfold È;exact Ô fun a _=>Í (cX a) (p.nonneg a)
  _=1+θ*p.È z+θ^2*p.È (fun a=>(z a)^2):=by change(∑a,p.weight a*(1+θ*z a+θ^2*(z a)^2))=_;simp only[G7,kH,Ĥ];rw[p.total,Nm,O2]
  _=1+θ^2*p.È (fun a=>(z a)^2):=by grind
  _≤1+θ^2*v:=Ž x1 (Í a6 (ť θ))
  _≤Ò (θ^2*v):=by simpa only[E8]using IR (θ^2*v)
lemma vN{A B:Type*}[Ö A][Ö B](p:Ã A)(q:A→Ã B)(f:A→B→ℝ)(GD:A→ℝ)(v3 θ v V:ℝ)(GA:p.È (fun a=>Ò (θ*(GD a-v3)))≤Ò (θ^2*v))(l3:∀a,(q a).È (fun b=>Ò (θ*(f a b-GD a)))≤Ò (θ^2*V)):p.È (fun a=>(q a).È (fun b=>Ò (θ*(f a b-v3))))≤Ò (θ^2*(v+V)):=by
 classical
  have tA(a:A):(q a).È (fun b=>Ò (θ*(f a b-v3)))=Ò (θ*(GD a-v3))*(q a).È (fun b=>Ò (θ*(f a b-GD a))):=by rw[←dl];congr 1;funext b;rw[←jo];ring
  have FP(a:A):(q a).È (fun b=>Ò (θ*(f a b-v3)))≤Ò (θ^2*V)*Ò (θ*(GD a-v3)):=by have h:=Í (l3 a) (aN (θ*(GD a-v3))).le;grind
  calc p.È (fun a=>(q a).È (fun b=>Ò (θ*(f a b-v3))))≤p.È (fun a=>Ò (θ^2*V)*Ò (θ*(GD a-v3))):=Ô fun a _=>Í (FP a) (p.nonneg a)
  _=Ò (θ^2*V)*p.È (fun a=>Ò (θ*(GD a-v3))):=dl p _ _
  _≤Ò (θ^2*V)*Ò (θ^2*v):=Í GA (aN _).le
  _=Ò (θ^2*(v+V)):=by rw[←jo];ring
lemma Es{Ω:Type*}[Ö Ω](p:Ã Ω)(f:Ω→ℝ)(u θ:ℝ)(KD:0≤θ):p.é (fun a=>u≤f a)≤Ò (-θ*u)*p.È (fun a=>Ò (θ*f a)):=by
 classical
  unfold é È;rw[Ŋ];apply Ô;intro a ha;by_cases S2:u≤f a
  ·simp only[v9 S2];have he:=calc 1=Ò 0:=(Real.exp_zero).symm
   _≤Ò (-θ*u+θ*f a):=by apply eE.mpr;nlinarith
   _=Ò (-θ*u)*Ò (θ*f a):=jo _ _;calc p.weight a=p.weight a*1:=by ring
   _≤p.weight a*(Ò (-θ*u)*Ò (θ*f a)):=Í he (p.nonneg a)
   _=Ò (-θ*u)*(p.weight a*Ò (θ*f a)):=by ring
  ·simp[gu S2];exact ą (aN _).le (ą (p.nonneg a) (aN _).le)
lemma pE{Ω:Type*}[Ö Ω](p:Ã Ω)(f:Ω→ℝ)(u θ V:ℝ)(KD:0≤θ)(Nl:p.È (fun a=>Ò (θ*f a))≤Ò (θ^2*V)):p.é (fun a=>u≤f a)≤Ò (θ^2*V-θ*u):=by
 calc p.é (fun a=>u≤f a)≤Ò (-θ*u)*p.È (fun a=>Ò (θ*f a)):=Es p f u θ KD
 _≤Ò (-θ*u)*Ò (θ^2*V):=Í Nl (aN _).le
 _=Ò (θ^2*V-θ*u):=by rw[←jo];ring
lemma ix(M V u P:ℝ)(hM:0<M)(hV:0<V)(hu:0<u)(h:∀t:ℝ,0<t→t≤1/M→P≤Ò (t^2*V-t*u)):P≤Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=by
 by_cases PM:u/(2*V)≤1/M
 ·have ht:0<u/(2*V):=kJ hu (bm (by simp) hV);have HA:(u/(2*V))^2*V-(u/(2*V))*u=-(1/4:ℝ)*(u^2/V):=by grind
  calc P≤Ò ((u/(2*V))^2*V-(u/(2*V))*u):=h _ ht PM
  _≤Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=by simp_all
 ·have Sg:2*V<u*M:=by have ht:1/M<u/(2*V):=a4 PM;have S4:=(div_lt_div_iff₀ hM (bm (by simp) hV)).mp ht;grind
  have CU:V-u*M≤-(u*M)/4:=by grind
  have HA:(1/M)^2*V-(1/M)*u≤-(1/4:ℝ)*(u/M):=by
   calc(1/M)^2*V-(1/M)*u=(V-u*M)/M^2:=by grind
   _≤(-(u*M)/4)/M^2:=Ę CU (ť M)
   _=-(1/4:ℝ)*(u/M):=by grind
  calc P≤Ò ((1/M)^2*V-(1/M)*u):=h _ (kJ (by simp) hM) x1
  _≤Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=by apply eE.mpr;grind
lemma AW{Ω:Type*}[Ö Ω](p:Ã Ω)(f:Ω→ℝ)(u:ℝ):p.é (fun a=>u≤|f a|)≤p.é (fun a=>u≤f a)+p.é (fun a=>u≤-f a):=by
 classical
  unfold é;rw[←Ĥ];apply Ô;intro a ha;change(if u≤|f a|then p.weight a else 0)≤(if u≤f a then p.weight a else 0)+(if u≤-f a then p.weight a else 0);by_cases hs:0≤f a;·rw[abs_of_nonneg hs];split_ifs<;>linarith[p.nonneg a]
  ·rw[abs_of_nonpos (le_of_not_ge hs)];split_ifs<;>linarith[p.nonneg a]
lemma uX{Ω:Type*}[Ö Ω](p:Ã Ω)(f:Ω→ℝ)(M V u:ℝ)(hM:0<M)(hV:0<V)(hu:0<u)(Nl:∀θ:ℝ,|θ| *M≤1→p.È (fun a=>Ò (θ*f a))≤Ò (θ^2*V)):p.é (fun a=>u≤|f a|)≤2*Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=by
 have Oq:p.é (fun a=>u≤f a)≤Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=by
  apply ix M V u _ hM hV hu;intro θ KD MQ;have PS:|θ| *M≤1:=by rw[abs_of_pos KD];exact(bX hM).mp MQ
  exact pE p f u θ V KD.le (Nl θ PS)
 have Ot:p.é (fun a=>u≤-f a)≤Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=by
  apply ix M V u _ hM hV hu;intro θ KD MQ;have PS:|θ| *M≤1:=by rw[abs_of_pos KD];exact(bX hM).mp MQ
  have Q2:|-θ| *M≤1:=by grind
  have Pe:p.È (fun a=>Ò (θ*(-f a)))≤Ò (θ^2*V):=by grind
  exact pE p (fun a=>-f a) u θ V KD.le Pe
 calc p.é (fun a=>u≤|f a|)≤p.é (fun a=>u≤f a)+p.é (fun a=>u≤-f a):=AW p f u
 _≤Ò (-(1/4:ℝ)*min (u^2/V) (u/M))+Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=Ž Oq Ot
 _=2*Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=by ring
end Ã
namespace qB
open Exposure
variable{bd:Type*}[Ö bd]
theorem F0(M:ℝ)(n:SM)(mu:õ n→Ã bd)(f:(õ n→bd)→ℝ)(v:õ n→ℝ)(u4:ℝ)(hb:kE M n mu f v)(Hq:|u4| *M≤1):(Ã.pi mu).È (fun w=>Ò (u4*(f w-(Ã.pi mu).È f)))≤Ò (u4^2*∑i,v i):=by
 classical
  induction n with
  |zero=>
   have hf:f=fun _=>f (fun i=>TE i):=by funext w;apply ô f;funext i;exact TE i
   rw[hf];simp[Ã.Š]
  |succ n ih=>
   rcases hb with⟨Ţ,a6,hrec⟩;have q0:(mu 0).È (fun x=>al mu f x-(mu 0).È (al mu f))=0:=by rw[Ã.jc,Ã.Š,Aw]
   have GA:=Ã.pd (mu 0) (fun x=>al mu f x-(mu 0).È (al mu f)) M (v 0) u4 q0 Ţ a6 Hq;have l3(x:bd):(Ã.pi (fun i:õ n=>mu i.succ)).È (fun w=>Ò (u4*(f (b0 x w)-al mu f x)))≤Ò (u4^2*∑i:õ n,v i.succ):=by exact ih (fun i=>mu i.succ) (fun w=>f (b0 x w)) (fun i=>v i.succ) (hrec x)
   calc _=(mu 0).È (fun x=>(Ã.pi (fun i:õ n=>mu i.succ)).È (fun w=>Ò (u4*(f (b0 x w)-(Ã.pi mu).È f)))):=sc (n:=n) mu (fun w:õ (n+1)→bd=>Ò (u4*(f w-(Ã.pi mu).È f)))
   _=(mu 0).È (fun x=>(Ã.pi (fun i:õ n=>mu i.succ)).È (fun w=>Ò (u4*(f (b0 x w)-(mu 0).È (al mu f))))):=by rw[sc mu f]
   _≤Ò (u4^2*(v 0+∑i:õ n,v i.succ)):=Ã.vN (mu 0) (fun _=>Ã.pi (fun i:õ n=>mu i.succ)) (fun x w=>f (b0 x w)) (al mu f) ((mu 0).È (al mu f)) u4 (v 0) (∑i:õ n,v i.succ) GA l3
   _=_:=by rw[Fin.sum_univ_succ]
theorem AM(n:SM)(mu:õ n→Ã bd)(f:(õ n→bd)→ℝ)(v:õ n→ℝ)(M V u:ℝ)(hM:0<M)(hV:0<V)(hu:0<u)(hb:kE M n mu f v)(hv:(∑i,v i)≤V):(Ã.pi mu).é (fun w=>u≤|f w-(Ã.pi mu).È f|)≤2*Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=by apply Ã.uX (Ã.pi mu) (fun w=>f w-(Ã.pi mu).È f) M V u hM hV hu;intro u4 Hq;exact(F0 M n mu f v u4 hb Hq).trans (eE.mpr (Í hv (ť u4)))
theorem md(n:SM)(mu:õ n→Ã bd)(f:(õ n→bd)→ℝ)(c:õ n→ℝ)(M V u:ℝ)(hM:0<M)(hV:0<V)(hu:0<u)(vS:∀i w x,|f (ğ w i x)-f w|≤c i)(Sj:∀i,c i≤M)(Si:(∑i,(c i)^2)≤V):(Ã.pi mu).é (fun w=>u≤|f w-(Ã.pi mu).È f|)≤2*Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=by exact AM n mu f (fun i=>(c i)^2) M V u hM hV hu (nv M n mu f c vS Sj) Si
theorem uj(n:SM)(mu:õ n→Ã bd)(f:(õ n→bd)→ℝ)(e:bd)(C r:õ n→ℝ)(BN:õ n→bd→Prop)(M V u:ℝ)(hM:0<M)(hV:0<V)(hu:0<u)(z0:∀i w,|f w-f (ğ w i e)|≤C i)(a7:∀i w,¬BN i (w i)→f w=f (ğ w i e))(Dc:∀i,(mu i).é (BN i)≤r i)(NV:∀i,2*C i≤M)(LO:(∑i,(C i)^2*r i)≤V):(Ã.pi mu).é (fun w=>u≤|f w-(Ã.pi mu).È f|)≤2*Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=by exact AM n mu f (fun i=>(C i)^2*r i) M V u hM hV hu (rO M n mu f e C r BN z0 a7 Dc NV) LO
end qB
section
open scoped Classical
namespace à
variable{P:Type*}[Ö P][É P]{ò:Á (Á P)}{D n:ℕ}
theorem uq(μ:Ã (ł ò D))(ignore:Á (Á P))(Ő:Á P)(CD:ℝ)(cX:∀x∈Ő,μ.é (fun a=>x∈aS ignore a)≤CD):μ.é (BN ignore Ő)≤(Ő.card:ℝ)*CD:=by
 calc _≤∑x∈Ő,μ.é (fun a=>x∈aS ignore a):=Fu μ ignore Ő
 _≤∑_x∈Ő,CD:=Ô fun x hx=>cX x hx
 _=(Ő.card:ℝ)*CD:=by simp
theorem d5(μ:õ n→Ã (ł ò D))(ignore:Á (Á P))(Ő:Á P)(H:ℕ)(rI:∀L∈ò,L∉ignore→(L∩Ő).card≤H)(M V u:ℝ)(hM:0<M)(hV:0<V)(hu:0<u)(NV:2*(D:ℝ)*(H:ℝ)≤M)(LO:(n:ℝ)*(2*(D:ℝ)*(H:ℝ))^2≤V):(Ã.pi μ).é (fun ω=>u≤|ø ignore Ő ω-(Ã.pi μ).È (ø ignore Ő)|)≤2*Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=by
 apply qB.md n μ (ø ignore Ő) (fun _=>2*(D:ℝ)*(H:ℝ)) M V u hM hV hu
 ·intro i ω a;have Ui:((ba ignore Ő (ω i)).card:ℝ)≤(D:ℝ)*(H:ℝ):=by exact_mod_cast ky ignore Ő (ω i) H rI
  have Pd:((ba ignore Ő a).card:ℝ)≤(D:ℝ)*(H:ℝ):=by exact_mod_cast ky ignore Ő a H rI
  apply(st ignore Ő ω i a).trans;linarith
 ·intro i;exact NV
 ·simpa using LO
theorem n4(μ:õ n→Ã (ł ò D))(ignore:Á (Á P))(Ő:Á P)(H:ℕ)(rI:∀L∈ò,L∉ignore→(L∩Ő).card≤H)(CD:ℝ)(cX:∀i x,x∈Ő→(μ i).é (fun a=>x∈aS ignore a)≤CD)(M V u:ℝ)(hM:0<M)(hV:0<V)(hu:0<u)(NV:2*(D:ℝ)*(H:ℝ)≤M)(LO:(n:ℝ)*((D:ℝ)*(H:ℝ))^2*((Ő.card:ℝ)*CD)≤V):(Ã.pi μ).é (fun ω=>u≤|ø ignore Ő ω-(Ã.pi μ).È (ø ignore Ő)|)≤2*Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=by
 apply qB.uj n μ (ø ignore Ő) (dR ò D) (fun _=>(D:ℝ)*(H:ℝ)) (fun _=>(Ő.card:ℝ)*CD) (fun _=>BN ignore Ő) M V u hM hV hu;·intro i ω;exact pS ignore Ő H rI ω i
 ·intro i ω h;exact uw ignore Ő ω i h
 ·intro i;exact uq (μ i) ignore Ő CD (cX i)
 ·intro i;simpa only[a1]using NV
 ·simpa[a1]using LO
theorem vC{Ω:Type*}[Ö Ω](ν:Ã Ω)(f:Ω→ℝ)(u:ℝ)(pA:2*u≤ν.È f):ν.é (fun ω=>f ω<u)≤ν.é (fun ω=>u≤|f ω-ν.È f|):=by apply ν.ϱ;intro ω I5;have Pe:=neg_le_abs (f ω-ν.È f);linarith
theorem qO(μ:õ n→Ã (ł ò D))(ignore:Á (Á P))(Ő:Á P)(H:ℕ)(rI:∀L∈ò,L∉ignore→(L∩Ő).card≤H)(CD:ℝ)(cX:∀i x,x∈Ő→(μ i).é (fun a=>x∈aS ignore a)≤CD)(M V u:ℝ)(hM:0<M)(hV:0<V)(hu:0<u)(NV:2*(D:ℝ)*(H:ℝ)≤M)(LO:(n:ℝ)*((D:ℝ)*(H:ℝ))^2*((Ő.card:ℝ)*CD)≤V)(pA:2*u≤(Ã.pi μ).È (ø ignore Ő)):(Ã.pi μ).é (fun ω=>ø ignore Ő ω<u)≤2*Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=(vC (Ã.pi μ) (ø ignore Ő) u pA).trans (n4 μ ignore Ő H rI CD cX M V u hM hV hu NV LO)
theorem gN(μ:õ n→Ã (ł ò D))(ignore:Á (Á P))(Ő:Á P)(δ:ℝ)(bk:∀x∈Ő,δ≤(Ã.pi μ).é (fun ω=>x∈Ĕ ∅ ω)):δ*(Ő.card:ℝ)≤(Ã.pi μ).È (ø ignore Ő):=by
 rw[fM];calc δ*(Ő.card:ℝ)=∑_x∈Ő,δ:=by simp[c9]
 _≤∑x∈Ő,(Ã.pi μ).é (fun ω=>x∈Ĕ ignore ω):=by apply Ô;intro x hx;apply(bk x hx).trans;apply(Ã.pi μ).ϱ;intro ω I5;exact pr (s0 ignore) ω I5
end à
end
section
open scoped Classical
namespace à.ķ
variable{F:Type*}[ē F][Ö F][í:É F]{D:ℕ}{δ:ℝ}(æ:ķ F D δ)
private theorem tR:0<(À F:ℝ):=let _:=í;by exact_mod_cast ŕ (α:=F)
theorem ue(hD:0<D)(u:ℝ)(hu:0<u):æ.o7.é (fun ω=>u≤|ø ∅ Û ω-æ.a5*(À F:ℝ)^2|)≤2*Ò (-(1/4:ℝ)*min (u^2/(4*(D:ℝ)^5*(À F:ℝ)^3)) (u/(2*(D:ℝ)^2*(À F:ℝ)))):=by
 have FY:0<(D:ℝ):=by exact_mod_cast hD
 have hq:=tR (F:=F);have hn:(æ.fW:ℝ)≤(D:ℝ)*(À F:ℝ):=by exact_mod_cast æ.j7
 have hC:2*(D:ℝ)*((D*À F:ℕ):ℝ)=2*(D:ℝ)^2*(À F:ℝ):=by rw[Ŏ];ring
 have hV:(æ.fW:ℝ)*(2*(D:ℝ)*((D*À F:ℕ):ℝ))^2≤4*(D:ℝ)^5*(À F:ℝ)^3:=by
  rw[hC];calc _≤((D:ℝ)*(À F:ℝ))*(2*(D:ℝ)^2*(À F:ℝ))^2:=Î hn (ť _)
  _=_:=by ring
 have h:=d5 æ.jq ∅ Û (D*À F) (fun S hS _=>by simpa using æ.CB S hS) (2*(D:ℝ)^2*(À F:ℝ)) (4*(D:ℝ)^5*(À F:ℝ)^3) u (by positivity) (by positivity) hu hC.le hV;change æ.o7.é (fun ω=>u≤|ø ∅ Û ω-æ.o7.È (ø ∅ Û)|)≤_ at h;rw[æ.xL]at h;exact h
theorem oj(hD:0<D)(l:Æ F)(u:ℝ)(hu:0<u):æ.o7.é (fun ω=>u≤|ø {Ñ l} (Ñ l) ω-æ.o7.È (ø {Ñ l} (Ñ l))|)≤2*Ò (-(1/4:ℝ)*min (u^2/(4*(D:ℝ)^5*(À F:ℝ))) (u/(2*(D:ℝ)^2))):=by
 have FY:0<(D:ℝ):=by exact_mod_cast hD
 have hq:=tR (F:=F);have hn:(æ.fW:ℝ)≤(D:ℝ)*(À F:ℝ):=by exact_mod_cast æ.j7
 have hC:2*(D:ℝ)*(D:ℝ)=2*(D:ℝ)^2:=by ring
 have hV:(æ.fW:ℝ)*(2*(D:ℝ)*(D:ℝ))^2≤4*(D:ℝ)^5*(À F:ℝ):=by
  calc _≤((D:ℝ)*(À F:ℝ))*(2*(D:ℝ)*(D:ℝ))^2:=Î hn (ť _)
  _=_:=by ring
 exact d5 æ.jq {Ñ l} (Ñ l) D (fun S hS fc=>æ.Fs S hS l (by simpa using fc)) (2*(D:ℝ)^2) (4*(D:ℝ)^5*(À F:ℝ)) u (by positivity) (by positivity) hu hC.le hV
end à.ķ
end
namespace à
open Filter Topology
theorem mv(k:ℕ){a:ℝ}(ha:0<a):ϧ (fun q:ℝ=>(Ĉ q)^k*q^(-a)) ϖ (𝓝 0):=by
 have Ed:ϧ (fun q:ℝ=>(Ĉ q)^k/q^a) ϖ (𝓝 0):=by simpa only[kK]using(isLittleO_log_rpow_rpow_atTop (s:=a) (k:ℝ) ha).tendsto_div_nhds_zero
 refine Ed.congr' ?_;filter_upwards[Ŷ (0:ℝ)]with q hq;simp only[Gi hq,aJ]
theorem eN(r:ℝ){a c:ℝ}(ha:0<a)(hc:0<c):ϧ (fun q:ℝ=>q^r*Ò (-c*q^a)) ϖ (𝓝 0):=by refine((jD (r/a) c hc).comp (qv ha)).congr' ?_;filter_upwards[Ŷ (0:ℝ)]with q hq;dsimp only[z3];rw[←N4 hq,Oi r ha.ne']
theorem i2(p:N5 ℝ){a c:ℝ}(ha:0<a)(hc:0<c):ϧ (fun q:ℝ=>p.eval q*Ò (-c*q^a)) ϖ (𝓝 0):=by induction p using TA with|add p r hp hr=>simpa only[TC,add_mul,C']using hp.add hr|monomial k b=>simpa only[TB,kK,a1,mul_zero]using(eN (k:ℝ) ha hc).const_mul b
theorem sl{D ε:ℝ}(hD:0<D)(Ik:0<ε):ϧ (fun q:ℝ=>2*(1+q*(q+1))*Ò (-q^(2*ε)/(16*D^5))) ϖ (𝓝 0):=by
 have hc:0<(16*D^5)⁻¹:=by positivity
 have ha:0<2*ε:=by positivity
 have h:=i2 (2*(1+Je*(Je+1)):N5 ℝ) ha hc;simpa[aJ,c9,DK,a1]using h
def è(A q:ℝ):ℕ:=⌈A*Ĉ q⌉₊
theorem eO{A:ℝ}(hA:0<A):ϧ (fun q:ℝ=>(è A q:ℝ)) ϖ ϖ:=by apply tendsto_atTop_mono (fun q=>sX (A*Ĉ q));exact pI.const_mul_atTop hA
theorem ľ(k:ℕ){A a:ℝ}(hA:0<A)(ha:0<a):ϧ (fun q:ℝ=>(è A q:ℝ)^k*q^(-a)) ϖ (𝓝 0):=by
 have Ţ:ϧ (fun q:ℝ=>(A+1)^k*((Ĉ q)^k*q^(-a))) ϖ (𝓝 0):=by simpa only[mul_zero]using(mv k ha).const_mul ((A+1)^k)
 apply IL ?_ ?_ Ţ;·filter_upwards[Ŷ (0:ℝ)]with q hq;exact ą (ϯ (Ù _) _) (dW hq _)
 ·filter_upwards[Ŷ (0:ℝ),pI.eventually_ge_atTop 1]with q hq B2;have NG:0≤A*Ĉ q:=ą hA.le (by linarith);have J9:(è A q:ℝ)≤A*Ĉ q+1:=(Jg NG).le;have hs:(è A q:ℝ)≤(A+1)*Ĉ q:=by nlinarith
  have hp:=ď (Ù (è A q)) hs k;simpa only[w9,a1]using Î hp (dW hq (-a))
theorem vL{q:ℝ}(hq:4≤q):Ĉ (q*(q+1))≤(5/2:ℝ)*Ĉ q:=by
 have D7:0<q:=by linarith
 have N9:0<q+1:=by linarith
 have ņ:=L0 N9 (show q+1≤2*q by linarith);rw[Ol (by norm_num:(2:ℝ)≠0) D7.ne']at ņ;have Į:=L0 (show 0<(2:ℝ)^2 by norm_num) (show(2:ℝ)^2≤q by nlinarith);rw[Dk]at Į;norm_num only[qx]at Į;rw[Ol D7.ne' N9.ne'];nlinarith
theorem ud{q A c0:ℝ}(t:ℕ)(hq:4≤q)(hA:0<A)(ht:A*Ĉ q≤(t:ℝ)):2*(q*(q+1))^(2*t)*Ò (-c0*(t:ℝ)^2)≤2*Ò (-(c0-5/A)*(t:ℝ)^2):=by
 have D7:0<q:=by linarith
 have hb:0<q*(q+1):=bm D7 (by linarith);have B2:=vL hq;have ŭ:(q*(q+1))^(2*t)≤Ò (5*(t:ℝ)*Ĉ q):=by rw[←Dl (gF hb (2*t))];apply eE.mpr;rw[Dk];simp only[Ŏ,qx];nlinarith[Í B2 (Ù t)]
 have La:Ĉ q≤(t:ℝ)/A:=(bX hA).2 (by nlinarith[ht]);have dC:5*(t:ℝ)*Ĉ q-c0*(t:ℝ)^2≤-(c0-5/A)*(t:ℝ)^2:=by have q2:=Í La (show 0≤5*(t:ℝ)by positivity);simp only[aJ]at q2⊢;nlinarith
 calc 2*(q*(q+1))^(2*t)*Ò (-c0*(t:ℝ)^2)≤2*Ò (5*(t:ℝ)*Ĉ q)*Ò (-c0*(t:ℝ)^2):=Î (Í ŭ (by norm_num)) (aN _).le
 _=2*Ò (5*(t:ℝ)*Ĉ q-c0*(t:ℝ)^2):=by rw[a1,←jo,r3,neg_mul]
 _≤2*Ò (-(c0-5/A)*(t:ℝ)^2):=Í (eE.mpr dC) (by norm_num)
theorem sk{A c0:ℝ}(I8:0<c0)(hA:5/c0<A):ϧ (fun q:ℝ=>2*(q*(q+1))^(2*è A q)*Ò (-c0*(è A q:ℝ)^2)) ϖ (𝓝 0):=by
 have I':0<A:=E5 (kJ (by norm_num) I8) hA;have Te:5<A*c0:=(zK I8).mp hA;have xI:0<c0-5/A:=by have Ed:5/A<c0:=(zK I').2 (by nlinarith);linarith
 have FE:ϧ (fun q:ℝ=>(è A q:ℝ)^2) ϖ ϖ:=(Op (by decide:(2:ℕ)≠0)).comp (eO I');have IA:ϧ (fun q:ℝ=>2*Ò (-(c0-5/A)*(è A q:ℝ)^2)) ϖ (𝓝 0):=by simpa only[z3,MF,jn,mul_zero]using((jD 0 (c0-5/A) xI).comp FE).const_mul (2:ℝ)
 apply IL ?_ ?_ IA
 ·filter_upwards[Ŷ (4:ℝ)]with q hq;have D7:0≤q:=by linarith
  positivity
 ·filter_upwards[Ŷ (4:ℝ)]with q hq;exact ud (è A q) hq I' (sX (A*Ĉ q))
def bs(D:ℕ)(δ A κ q:ℝ):ℝ:=let h:=10*(D+1);let t:=(è A q:ℝ);(16/δ)*(((D:ℝ)+4)*q^(-(7*κ/30))+q^(-(3*κ/4)))+(16*(t^2*q^(-(1/2-κ/4)))+32*(t^3*q^(-(1/2-κ/4))))+((D:ℝ)*(8*(D:ℝ))^h)*(t^(2*h)*q^(-((h:ℝ)*(1/2-κ/4)-D)))
def aY(D:ℕ)(δ ρ A κ q:ℝ):ℝ:=let h:=10*(D+1);let t:=(è A q:ℝ);(4*((D:ℝ)+4)/(δ*ρ))*q^(-(3*κ/20))+(t^2*q^(-(1/2+κ/4))+t^3*q^(-(1/2+κ/4)))+((D:ℝ)*(4*(D:ℝ))^h)*(t^(2*h)*q^(-((h:ℝ)*(1/2+κ/4)-D)))
theorem wA(D:ℕ){κ:ℝ}(Bw:κ≤1):0<10*(D+1)*(1/2-κ/4)-D:=by have q2:=ą (by grind:0≤(D:ℝ)+1) (Br.mpr Bw);grind
theorem vQ(D:ℕ){κ:ℝ}(Bw:0<κ):0<10*(D+1)*(1/2+κ/4)-D:=by have q2:=bm (by grind:0<(D:ℝ)+1) Bw;grind
theorem nQ(D:ℕ)(δ:ℝ){A κ:ℝ}(hA:0<A)(Bw:0<κ)(Hj:κ≤1):ϧ (bs D δ A κ) ϖ (𝓝 0):=by
 have eI:=(Bq (by grind:0<7*κ/30)).const_mul ((D:ℝ)+4);have a6:=Bq (by grind:0<3*κ/4);have qb:=(eI.add a6).const_mul (16/δ);have Ee:0<1/2-κ/4:=by grind
 have s3:=(ľ 2 hA Ee).const_mul 16;have m9:=(ľ 3 hA Ee).const_mul 32;have iI:=(ľ (2*(10*(D+1))) hA (wA D Hj)).const_mul (D*(8*(D:ℝ))^(10*(D+1)));unfold bs;simpa using(qb.add (s3.add m9)).add iI
theorem nl(D:ℕ)(δ ρ:ℝ){A κ:ℝ}(hA:0<A)(Bw:0<κ):ϧ (aY D δ ρ A κ) ϖ (𝓝 0):=by
 have qb:=(Bq (by grind:0<3*κ/20)).const_mul (4*(D+4)/(δ*ρ));have Ee:0<1/2+κ/4:=by grind
 have zX:=(ľ 2 hA Ee).add (ľ 3 hA Ee);have iI:=(ľ (2*(10*(D+1))) hA (vQ D Bw)).const_mul ((D:ℝ)*(4*D)^(10*(D+1)));unfold aY;simpa using(qb.add zX).add iI
theorem lG(D:ℕ)(δ:ℝ){A κ:ℝ}(hA:0<A)(Bw:0<κ)(Hj:κ≤1):∀ᶠq:ℝ in ϖ,bs D δ A κ q<1:=(DJ.mp (nQ D δ hA Bw Hj)).2 1 (by simp)
theorem k0(D:ℕ)(δ ρ:ℝ){A κ:ℝ}(hA:0<A)(Bw:0<κ):∀ᶠq:ℝ in ϖ,aY D δ ρ A κ q<1:=(DJ.mp (nl D δ ρ hA Bw)).2 1 (by simp)
theorem vK{q m R κ:ℝ}(hq:0<q)(hm:q/2≤ m)(hR:R≤q^(1/2+κ/4)):R/m≤2*q^(-(1/2-κ/4)):=by
 calc R/m≤q^(1/2+κ/4)/(q/2):=t8 (dW hq.le _) hR (by grind) hm
 _=2*(q^(1/2+κ/4)/q):=by ring
 _=2*q^(-(1/2-κ/4)):=by rw[←Real.rpow_sub_one hq.ne'];ring
theorem sJ{q R κ:ℝ}(hq:0<q)(hR:q^(1/2+κ/4)≤R):1/R≤q^(-(1/2+κ/4)):=by
 calc 1/R≤1/q^(1/2+κ/4):=one_div_le_one_div_of_le (bD hq _) hR
 _=q^(-(1/2+κ/4)):=by rw[Gi hq.le,Of]
theorem jM(D h t:ℕ){q K B C β:ℝ}(hq:0<q)(Ra:0≤K)(hB:0≤B)(hC:0≤C)(hK:K≤D*q^(D:ℝ))(bk:B≤C*t^2*q^(-β)):K*B^h≤(D*C^h)*(t^(2*h)*q^(-(h*β-D))):=by
 have hp:=ď hB bk h;have AL:q^(D:ℝ)*(q^(-β))^h=q^(-(h*β-D)):=by rw[←HS hq.le,←fq hq];ring
 calc K*B^h≤(D*q^(D:ℝ))*(C*t^2*q^(-β))^h:=qw hK hp (ϯ hB _) (by grind)
 _=(D*C^h)*t^(2*h)*(q^(D:ℝ)*(q^(-β))^h):=by ring
 _=_:=by grind
theorem yA{q E R N δ ρ κ:ℝ}(D:ℕ)(hq:0<q)(ho:0<δ)(EV:0<ρ)(NT:0≤E)(hE:E≤((D:ℝ)+4)*q^(3/2+κ/10))(hR:q^(1/2+κ/4)≤R)(hN:ρ*q/2≤N):2*E/(δ*R*N)≤(4*((D:ℝ)+4)/(δ*ρ))*q^(-(3*κ/20)):=by
 let _:=NT;have Q':0<R:=Ă (bD hq _) hR;have Tp:0<N:=Ă (by positivity) hN;have oq:δ*q^(1/2+κ/4)*(ρ*q/2)≤δ*R*N:=qw (Í hR ho.le) hN (by positivity) (ą ho.le Q'.le);have cN:q^(3/2+κ/10)/(q^(1/2+κ/4)*q)=q^(-(3*κ/20)):=by rw[←Real.rpow_add_one hq.ne',←N3 hq];ring
 calc 2*E/(δ*R*N)≤(2*(((D:ℝ)+4)*q^(3/2+κ/10)))/(δ*q^(1/2+κ/4)*(ρ*q/2)):=t8 (by grind) (by grind) (by positivity) oq
 _=(4*((D:ℝ)+4)/(δ*ρ))*(q^(3/2+κ/10)/(q^(1/2+κ/4)*q)):=by ring
 _=_:=by grind
theorem p8(D m R K:ℕ){δ A κ q P:ℝ}(hq:0<q)(ho:0<δ)(hm:q/2≤(m:ℝ))(hR:(R:ℝ)≤q^(1/2+κ/4))(hK:(K:ℝ)≤(D:ℝ)*q^(D:ℝ))(hP:P/(m:ℝ)^2≤4*(((D:ℝ)+4)*q^(-(7*κ/30))+q^(-(3*κ/4)))):let t:=(è A q:ℝ);let h:=10*(D+1);4*P/(δ*(m:ℝ)^2)+8*t^2*R/m+16*t^3*R/m+(K:ℝ)*(4*(D:ℝ)*t^2*R/m)^h≤bs D δ A κ q:=by
 let t:=è A q;let h:=10*(D+1);have V5:(0:ℝ)< m:=Ă (by grind) hm;have cN:=vK hq hm hR;have AK:4*P/(δ*(m:ℝ)^2)≤(16/δ)*(((D:ℝ)+4)*q^(-(7*κ/30))+q^(-(3*κ/4))):=by
  have hh:=Í hP (by positivity:0≤4/δ);calc _=(4/δ)*(P/(m:ℝ)^2):=by ring
  _≤(4/δ)*(4*(((D:ℝ)+4)*q^(-(7*κ/30))+q^(-(3*κ/4)))):=hh
  _=_:=by ring
 have s3:8*(t:ℝ)^2*R/m≤16*((t:ℝ)^2*q^(-(1/2-κ/4))):=by have hh:=Í cN (by simp:0≤8*(t:ℝ)^2);grind
 have m9:16*(t:ℝ)^3*R/m≤32*((t:ℝ)^3*q^(-(1/2-κ/4))):=by have hh:=Í cN (by simp:0≤16*(t:ℝ)^3);grind
 have bk:4*(D:ℝ)*(t:ℝ)^2*R/m≤(8*(D:ℝ))*(t:ℝ)^2*q^(-(1/2-κ/4)):=by have hh:=Í cN (by positivity:0≤4*(D:ℝ)*(t:ℝ)^2);grind
 have iI:=jM D h t hq (Ù K) (by positivity:0≤4*(D:ℝ)*(t:ℝ)^2*R/m) (by simp:0≤8*(D:ℝ)) hK bk;dsimp only[bs];grind
theorem o'(D R N K:ℕ){δ ρ A κ q E:ℝ}(hq:0<q)(ho:0<δ)(EV:0<ρ)(NT:0≤E)(hE:E≤((D:ℝ)+4)*q^(3/2+κ/10))(hR:q^(1/2+κ/4)≤(R:ℝ))(hN:ρ*q/2≤(N:ℝ))(hK:(K:ℝ)≤(D:ℝ)*q^(D:ℝ)):let t:=(è A q:ℝ);let h:=10*(D+1);2*E/(δ*R*N)+(t^2+t^3)/R+(K:ℝ)*(4*(D:ℝ)*t^2/R)^h≤aY D δ ρ A κ q:=by
 let t:=è A q;let h:=10*(D+1);have Q':(0:ℝ)<R:=Ă (bD hq _) hR;have qb:=yA D hq ho EV NT hE hR hN;have wF:=sJ hq hR;have zX:((t:ℝ)^2+(t:ℝ)^3)/R≤(t:ℝ)^2*q^(-(1/2+κ/4))+(t:ℝ)^3*q^(-(1/2+κ/4)):=by have hh:=Í wF (by positivity:0≤(t:ℝ)^2+(t:ℝ)^3);grind
 have bk:4*(D:ℝ)*(t:ℝ)^2/R≤(4*(D:ℝ))*(t:ℝ)^2*q^(-(1/2+κ/4)):=by have hh:=Í wF (by positivity:0≤4*(D:ℝ)*(t:ℝ)^2);grind
 have iI:=jM D h t hq (Ù K) (by positivity:0≤4*(D:ℝ)*(t:ℝ)^2/R) (by simp:0≤4*(D:ℝ)) hK bk;dsimp only[aY];grind
theorem od(D m R K:ℕ){δ A κ q P:ℝ}(hq:0<q)(ho:0<δ)(hm:q/2≤ m)(RX:4≤ m)(Į:4*(10*(D+1))≤ m)(Oc:0≤P)(hR:R≤q^(1/2+κ/4))(hK:K≤D*q^(D:ℝ))(hP:P/m^2≤4*((D+4)*q^(-(7*κ/30))+q^(-(3*κ/4)))):let t:=è A q;let h:=10*(D+1);2*P/(δ*m.descFactorial 2)+(2*t).descFactorial 2*R/(m-1:ℕ)+(2*t).descFactorial 3*R/(m-2:ℕ)+K*t^(2*h)*(m*D*R:ℕ)^h/m.descFactorial (2*h)≤bs D δ A κ q:=(p7 m D R (è A q) (10*(D+1)) K P δ RX ho Į Oc).trans (p8 D m R K hq ho hm hR hK hP)
theorem nr(D R N K:ℕ){δ ρ A κ q E:ℝ}(hq:0<q)(ho:0<δ)(EV:0<ρ)(NT:0≤E)(hE:E≤(D+4)*q^(3/2+κ/10))(hR:q^(1/2+κ/4)≤R)(hN:ρ*q/2≤N)(B_:2*(10*(D+1))≤R)(B':2*(10*(D+1))≤N)(hK:K≤D*q^(D:ℝ)):let t:=è A q;let h:=10*(D+1);2*E/(δ*R*N)+(t^2+t^3)/R+K*t.descFactorial h^2*(D*N:ℕ)^h/(R.descFactorial h*N.descFactorial h)≤aY D δ ρ A κ q:=by
 have Q':0<R:=by omega
 have Tp:0<N:=by omega
 exact(Ž (G8 _) (q3 R N D (è A q) (10*(D+1)) K Q' Tp B_ B')).trans (o' D R N K hq ho EV NT hE hR hN hK)
theorem cO{A a c:ℝ}(hA:0<A)(ha:0<a)(hc:0<c):∀ᶠq:ℝ in ϖ,è A q≤c*q^a:=by have RZ:=ľ 1 hA ha;filter_upwards[(DJ.mp RZ).2 c hc,Dz 0]with q ņ hq;rw[E3,Gi hq.le,←aJ]at ņ;exact((zK (bD hq _)).mp ņ).le
theorem pg(D:ℕ){A ρ κ:ℝ}(hA:0<A)(EV:0<ρ)(Bw:0<κ):∀ᶠq:ℝ in ϖ,8≤q∧10*(D+1)≤è A q∧4*(10*(D+1))≤q/2∧2*è A q≤q/2∧2*è A q≤q^(1/2+κ/4)∧2*è A q≤ρ*q/2:=by
 have B2:=(eO hA).eventually_ge_atTop ((10*(D+1):ℝ));have FO:=cO hA (by simp:(0:ℝ)<1) (by simp:(0:ℝ)<1/4);have mm:=cO hA (by grind:0<1/2+κ/4) (by simp:(0:ℝ)<1/2);have GG:=cO hA (by simp:(0:ℝ)<1) (by grind:0<ρ/4);filter_upwards[Ŷ 8,B2,FO,mm,GG,Ŷ (8*(10*((D:ℝ)+1)))]with q hq ht FN G4 US Į;have S3:10*(D+1)≤è A q:=by exact_mod_cast ht
 rw[g4]at FN US;grind
def Ξ(D:ℕ)(κ q:ℝ):ℝ:=2*q^(3/2+κ/10)+((D:ℝ)+2)*q
theorem vt(D:ℕ){κ q:ℝ}(hq:0<q):Ξ D κ q=q^(3/2+κ/10)+q*((D:ℝ)+q^(1/2+κ/10))+2*q:=by
 have q2:q*q^(1/2+κ/10)=q^(3/2+κ/10):=by
  calc _=q^(1:ℝ)*q^(1/2+κ/10):=by rw[g4]
  _=q^((1:ℝ)+(1/2+κ/10)):=(fq hq _ _).symm
  _=_:=by congr 1;ring
 unfold Ξ;rw[G7,q2];ring
theorem jN(D:ℕ){κ q:ℝ}(Bw:0≤κ)(hq:1≤q):Ξ D κ q≤((D:ℝ)+4)*q^(3/2+κ/10):=by
 have ly:q≤q^(3/2+κ/10):=by
  calc q=q^(1:ℝ):=(g4 q).symm
  _≤_:=pJ hq (by linarith)
 have q2:=Í ly (show 0≤(D:ℝ)+2 by positivity);unfold Ξ;nlinarith only[q2]
private theorem fh(C c a b:ℝ)(hc:0<c)(tO:a<b):∀ᶠq:ℝ in ϖ,C*q^a≤c*q^b:=by
 have wG:0<b-a:=Od.mpr tO;filter_upwards[Ŷ (1:ℝ),(qv wG).eventually_ge_atTop (C/c)]with q hq Į;have b_:0<q:=Ă cy hq;have hC:C≤q^(b-a)*c:=(ϓ hc).mp Į;calc C*q^a≤(q^(b-a)*c)*q^a:=Î hC (dW b_.le _)
 _=c*q^b:=by rw[c9 (q^(b-a)) c,a1,←fq b_];rw[show b-a+a=b by ring]
private theorem f_(D:ℕ){δ c κ:ℝ}(ho:0<δ)(hc:0<c)(Bw:0≤κ)(DY:κ≤1/10):∀ᶠq:ℝ in ϖ,Ξ D κ q/(δ*q)≤c*q/2:=by
 have ņ:=fh ((D:ℝ)+4) (δ*c/2) (3/2+κ/10) 2 (by positivity) (by linarith);filter_upwards[Ŷ (1:ℝ),ņ]with q hq zU;have b_:0<q:=Ă cy hq;apply(ϓ (bm ho b_)).2;calc Ξ D κ q≤((D:ℝ)+4)*q^(3/2+κ/10):=jN D Bw hq
 _≤(δ*c/2)*q^(2:ℝ):=zU
 _=(c*q/2)*(δ*q):=by rw[N2];ring
theorem lF(D:ℕ){δ ρ κ:ℝ}(ho:0<δ)(EV:0<ρ)(Bw:0<κ)(DY:κ≤1/10):∀ᶠq:ℝ in ϖ,Ξ D κ q/(δ*q)≤ min (q/2) (ρ*q/2):=by filter_upwards[f_ D ho cy Bw.le DY,f_ D ho EV Bw.le DY]with q hX cu;exact le_min (by simpa only[jn]using hX) cu
theorem oB(D:ℕ){κ:ℝ}(Bw:0<κ)(DY:κ≤1/10):∀ᶠq:ℝ in ϖ,1<q^(1/2-κ/3)∧Ξ D κ q/(q^(1/2-κ/3)-1)≤q^(1+κ):=by
 have hd:0<(1/2:ℝ)-κ/3:=by linarith
 have wG:(3/2:ℝ)+κ/10<(1+κ)+(1/2-κ/3):=by linarith
 have ņ:=fh (2*((D:ℝ)+4)) 1 (3/2+κ/10) ((1+κ)+(1/2-κ/3)) cy wG;filter_upwards[Ŷ (1:ℝ),(qv hd).eventually_ge_atTop 2,ņ]with q hq hT zU;have b_:0<q:=Ă cy hq;rw[jn,fq b_ (1+κ) (1/2-κ/3)]at zU;have zW:=Í hT (dW b_.le (1+κ));constructor;·linarith
 ·apply(ϓ (by linarith:0<q^(1/2-κ/3)-1)).2;calc Ξ D κ q≤((D:ℝ)+4)*q^(3/2+κ/10):=jN D Bw.le hq
  _≤q^(1+κ)*(q^(1/2-κ/3)-1):=by nlinarith only[zU,zW]
theorem rc{δ κ:ℝ}(ho:0<δ)(DY:κ≤1/10):∀ᶠq:ℝ in ϖ,q^(1/2+κ/10)≤δ*q/2:=by
 have ņ:=fh 1 (δ/2) (1/2+κ/10) 1 (by positivity) (by linarith);filter_upwards[ņ]with q zU;calc q^(1/2+κ/10)≤(δ/2)*q^(1:ℝ):=by simpa only[jn]using zU
 _=δ*q/2:=by rw[g4];ring
theorem uv(D:ℕ){q κ m B R P:ℝ}(hq:1≤q)(hB:B≤((D:ℝ)+4)*q^(3/2+κ/10))(hR:R≤q^(1/2+κ/4))(hm:q/2≤ m)(hP:P≤q^(1/2-κ/3)*B+R*q^(3/2-κ)):P/m^2≤4*(((D:ℝ)+4)*q^(-(7*κ/30))+q^(-(3*κ/4))):=by
 have b_:0<q:=Ă cy hq;have PA:(1/2-κ/3)+(3/2+κ/10)=2-7*κ/30:=by ring
 have Pz:(1/2+κ/4)+(3/2-κ)=2-3*κ/4:=by ring
 have CU:P≤((D:ℝ)+4)*q^(2-7*κ/30)+q^(2-3*κ/4):=by
  calc P≤q^(1/2-κ/3)*B+R*q^(3/2-κ):=hP
  _≤q^(1/2-κ/3)*(((D:ℝ)+4)*q^(3/2+κ/10))+q^(1/2+κ/4)*q^(3/2-κ):=Ž (Í hB (dW b_.le _)) (Î hR (dW b_.le _))
  _=_:=by rw[DK (q^(1/2-κ/3)) ((D:ℝ)+4) (q^(3/2+κ/10))];simp only[←fq b_,PA,Pz]
 have oq:(q/2)^2≤ m^2:=ď (by positivity) hm 2;have Ed(a:ℝ):q^a/q^2=q^(a-2):=(Real.rpow_sub_natCast b_.ne' a 2).symm;calc P/m^2≤(((D:ℝ)+4)*q^(2-7*κ/30)+q^(2-3*κ/4))/(q/2)^2:=t8 (by positivity) CU (by positivity) oq
 _=4*(((D:ℝ)+4)*(q^(2-7*κ/30)/q^2)+q^(2-3*κ/4)/q^2):=by field_simp[b_.ne'];ring
 _=_:=by rw[Ed (2-7*κ/30),Ed (2-3*κ/4),show(2-7*κ/30)-2=-(7*κ/30)by ring,show(2-3*κ/4)-2=-(3*κ/4)by ring]
theorem xo(D:ℕ){q κ m E R P:ℝ}(hq:1≤q)(Bw:0≤κ)(hm:q/2≤ m)(hR:R≤q^(1/2+κ/4))(hE:E≤Ξ D κ q)(AK:P≤q^(1/2-κ/3)*E+R*q^(3/2-κ)):P/m^2≤4*(((D:ℝ)+4)*q^(-(7*κ/30))+q^(-(3*κ/4))):=uv D hq (hE.trans (jN D Bw hq)) hR hm AK
structure iU(D:ℕ)(δ ρ A κ q:ℝ):Prop where
 Gq:1≤q
 Jm:4≤q/2
 SU:4*((10*(D+1):ℕ):ℝ)≤q/2
 SS:2*(è A q:ℝ)≤q/2
 Q4:10*(D+1)≤è A q
 SO:(è A q:ℝ)≤q^(1/2+κ/4)
 SP:2*((10*(D+1):ℕ):ℝ)≤q^(1/2+κ/4)
 SQ:(è A q:ℝ)≤ρ*q/2
 SR:2*((10*(D+1):ℕ):ℝ)≤ρ*q/2
 T_one:1<q^(1/2-κ/3)
 GN:Ξ D κ q/(δ*q)≤q/2
 If:Ξ D κ q/(δ*q)≤ρ*q/2
 Mq:Ξ D κ q/(q^(1/2-κ/3)-1)≤q^(1+κ)
 low:bs D δ A κ q<1
 high:aY D δ ρ A κ q<1
 Ff:q^(1/2+κ/10)≤δ*q/2
theorem rb(D:ℕ){δ ρ A κ:ℝ}(ho:0<δ)(EV:0<ρ)(hA:0<A)(Bw:0<κ)(DX:κ≤1/10):∀ᶠq:ℝ in ϖ,iU D δ ρ A κ q:=by
 have M2:=pg D hA EV Bw;have Pv:=lF D ho EV Bw DX;have A9:=oB D Bw DX;have Gz:=lG D δ hA Bw (show κ≤1 by linarith);have Eb:=k0 D δ ρ hA Bw;have dc:=rc ho DX;filter_upwards[M2,Pv,A9,Gz,Eb,dc]with q cE wG H_ FN G4 Nm;rcases cE with⟨hq,Oa,Un,Um,V2,V4⟩;have UA:((10*(D+1):ℕ):ℝ)≤(è A q:ℝ):=by exact_mod_cast Oa
 have Mb:(0:ℝ)≤è A q:=Ù _;refine{
  Gq:=by linarith
  Jm:=by linarith
  SU:=?_,SS:=Um,Q4:=Oa,SO:=by linarith
  SP:=by linarith
  SQ:=by linarith
  SR:=by linarith
  T_one:=H_.1,GN:=wG.trans (min_le_left _ _),If:=wG.trans (min_le_right _ _),Mq:=H_.2,low:=FN,high:=G4,Ff:=Nm};simpa only[Ŏ,qx,cK,fs]using Un
end à
namespace à
theorem zz{q D ε k:ℝ}(hq:0<q)(hD:D≠0):(q^(k+1/2+ε))^2/(4*D^5*q^(2*k+1))=q^(2*ε)/(4*D^5):=by
 have hp:(q^(k+1/2+ε))^2=q^(2*ε)*q^(2*k+1):=by
  calc _=q^((k+1/2+ε)*(2:ℝ)):=by rw[N4 hq.le,N2]
  _=q^(2*ε+(2*k+1)):=by congr 1;ring
  _=_:=fq hq _ _
 rw[hp];have ly:q^(2*k+1)≠0:=(bD hq _).ne';field_simp[hD,ly]
theorem xR{q D ε k:ℝ}(hq:0<q)(hD:D≠0):q^(k+1/2+ε)/(2*D^2*q^k)=q^(1/2+ε)/(2*D^2):=by rw[show k+1/2+ε=(1/2+ε)+k by ring,fq hq];have ly:q^k≠0:=(bD hq _).ne';field_simp[hD,ly]
theorem mS{q D ε:ℝ}(hq:1≤q)(hD:1≤D)(Ik:ε≤1/2):q^(2*ε)/(4*D^5)≤q^(1/2+ε)/(2*D^2):=by
 have NU:0<D:=Ă (by norm_num) hD;have D7:0≤q:=mX (by norm_num) hq;have hp:q^(2*ε)≤q^(1/2+ε):=pJ hq (by linarith);have Ts:D^2≤D^5:=by
  calc D^2=D^2*1:=by ring
  _≤D^2*D^3:=Í (IM hD) (ť D)
  _=D^5:=by ring
 have oq:2*D^2≤4*D^5:=by nlinarith[ť D]
 exact t8 (dW D7 _) hp (by positivity) oq
theorem jU{q D ε k:ℝ}(hq:1≤q)(hD:1≤D)(Ik:ε≤1/2):2*Ò (-(1/4:ℝ)*min ((q^(k+1/2+ε))^2/(4*D^5*q^(2*k+1))) (q^(k+1/2+ε)/(2*D^2*q^k)))≤2*Ò (-q^(2*ε)/(16*D^5)):=by
 have D7:0<q:=Ă (by norm_num) hq;have NU:D≠0:=ef (Ă (by norm_num) hD);rw[zz D7 NU,xR D7 NU,Wi (mS hq hD Ik)];have dC:-(1/4:ℝ)*(q^(2*ε)/(4*D^5))=-q^(2*ε)/(16*D^5):=by field_simp[NU];ring
 rw[dC]
theorem nk{q ε:ℝ}{D:ℕ}(hq:1≤q)(hD:1≤D)(Ik:ε≤1/2):2*Ò (-(1/4:ℝ)*min ((q^(3/2+ε))^2/(4*(D:ℝ)^5*q^3)) (q^(3/2+ε)/(2*(D:ℝ)^2*q)))≤2*Ò (-q^(2*ε)/(16*(D:ℝ)^5)):=by
 have FY:1≤(D:ℝ):=by exact_mod_cast hD
 simpa only[one_add_one_eq_two,kH,g4,show(1:ℝ)+1/2=3/2 by norm_num,show(2:ℝ)+1=(3:ℕ)by norm_num,kK]using(jU (q:=q) (D:=(D:ℝ)) (ε:=ε) (k:=1) hq FY Ik)
theorem oe{q ε:ℝ}{D:ℕ}(hq:1≤q)(hD:1≤D)(Ik:ε≤1/2):2*Ò (-(1/4:ℝ)*min ((q^(1/2+ε))^2/(4*(D:ℝ)^5*q)) (q^(1/2+ε)/(2*(D:ℝ)^2)))≤2*Ò (-q^(2*ε)/(16*(D:ℝ)^5)):=by
 have FY:1≤(D:ℝ):=by exact_mod_cast hD
 simpa only[mul_zero,E2,MF,g4,kH]using(jU (q:=q) (D:=(D:ℝ)) (ε:=ε) (k:=0) hq FY Ik)
end à
section
open scoped Classical
namespace à
variable{F:Type*}[ē F][Ö F][É F]{D:ℕ}{δ:ℝ}
def t6(æ:ķ F D δ)(ε:ℝ)(ω:æ.Config):Prop:=|((Ĕ ∅ ω).card:ℝ)-æ.a5*(À F:ℝ)^2|≤(À F:ℝ)^((3:ℝ)/2+ε)∧∀l:Æ F,æ.a5*(À F:ℝ)-(À F:ℝ)^((1:ℝ)/2+ε)≤ø {Ñ l} (Ñ l) ω∧ø {Ñ l} (Ñ l) ω≤æ.a5*(À F:ℝ)+(D:ℝ)+(À F:ℝ)^((1:ℝ)/2+ε)
namespace ķ
variable(æ:ķ F D δ)
theorem Ah(ε:ℝ)(hD:1≤D)(VP:0<ε)(DD:ε≤1/2):æ.o7.é (fun ω=>¬t6 æ ε ω)≤2*(1+(À F:ℝ)*((À F:ℝ)+1))*Ò (-(À F:ℝ)^(2*ε)/(16*(D:ℝ)^5)):=by
 have O6:1≤À F:=Nat.succ_le_iff.mpr (ŕ (α:=F));have hq:1≤(À F:ℝ):=by exact_mod_cast O6
 have D7:0<(À F:ℝ):=Ă cy hq;have NU:0<D:=Ă cJ hD;let T:æ.Config→Prop:=fun ω=>(À F:ℝ)^((3:ℝ)/2+ε)≤|((Ĕ ∅ ω).card:ℝ)-æ.a5*(À F:ℝ)^2|;let L:Æ F→æ.Config→Prop:=fun l ω=>(À F:ℝ)^((1:ℝ)/2+ε)≤|ø {Ñ l} (Ñ l) ω-æ.o7.È (ø {Ñ l} (Ñ l))|;let B:ℝ:=2*Ò (-(À F:ℝ)^(2*ε)/(16*(D:ℝ)^5));have kp:æ.o7.é T≤B:=by have h:=(æ.ue NU ((À F:ℝ)^((3:ℝ)/2+ε)) (bD D7 _)).trans (nk hq hD DD);simpa only[T,B,ø,Finset.inter_univ]using h
 have dc(l:Æ F):æ.o7.é (L l)≤B:=by exact(æ.oj NU l ((À F:ℝ)^((1:ℝ)/2+ε)) (bD D7 _)).trans (oe hq hD DD)
 have Ū:∀ω,¬t6 æ ε ω→T ω∨∃l,L l ω:=by
  intro ω pa;by_cases ht:T ω;·exact bz ht
  ·right;by_contra ca;apply pa;refine⟨?_,?_⟩;·exact(a4 ht).le
   ·intro l;have hl:¬L l ω:=fun h=>ca ⟨l,h⟩;have LA:|ø {Ñ l} (Ñ l) ω-æ.o7.È (ø {Ñ l} (Ñ l))|≤(À F:ℝ)^((1:ℝ)/2+ε):=(a4 hl).le;obtain⟨FN,G4⟩:=zL.mp LA;obtain⟨RS,RV⟩:=æ.lC l;constructor<;>linarith
 calc _≤æ.o7.é (fun ω=>T ω∨∃l,L l ω):=æ.o7.ϱ Ū
 _≤æ.o7.é T+æ.o7.é (fun ω=>∃l,L l ω):=æ.o7.dN T (fun ω=>∃l,L l ω)
 _≤B+∑l,æ.o7.é (L l):=Ž kp (Ã.ŷ æ.o7 L)
 _≤B+∑_l:Æ F,B:=Ž x1 (Ô fun l _=>dc l)
 _=(1+(À (Æ F):ℝ))*B:=by simp only[ė,Ğ,ĥ];ring
 _=_:=by simp only[r0,Ŏ,cK,fs];dsimp only[B];ring
end ķ
end à
end
section
open scoped Classical
namespace à
variable{P Λ:Type*}[eX:É P][f3:É Λ]
def Ě(I:P→Λ→Prop)(L:Á Λ)(x:P):ℕ:=(L.filter (I x)).card
def dT(I:P→Λ→Prop)(X:Á P)(L:Á Λ):Á P:=X.filter fun x=>0<Ě I L x
def Η(I:P→Λ→Prop)(X:Á P)(L:Á Λ):ℕ:=∑x∈X,(Ě I L x-1)
def ϲ(I:P→Λ→Prop)(X:Á P)(L:Á Λ):ℕ:=∑x∈X,Ě I L x*(Ě I L x-1)
def d'(I:P→Λ→Prop)(X:Á P)(L:Á Λ)(T:ℝ):Á P:=X.filter fun x=>T≤(Ě I L x:ℝ)
theorem xz(I:P→Λ→Prop)(X:Á P)(L:Á Λ):(∑l∈L,(X.filter fun x=>I x l).card)=∑x∈X,Ě I L x:=let _:=eX;let _:=f3;by simp only[Ě,F7,bf];exact Ĵ
theorem j'(I:P→Λ→Prop)(X:Á P)(L:Á Λ):(∑x∈X,Ě I L x)=(dT I X L).card+Η I X L:=let _:=eX;let _:=f3;by
 calc _=∑x∈X,((if 0<Ě I L x then 1 else 0)+(Ě I L x-1)):=by apply ç rfl;intro x hx;cases h:Ě I L x with|zero=>simp|succ n=>simp[HV]
 _=_:=by rw[Ĥ,qD];rfl
theorem o8(I:P→Λ→Prop)(X:Á P)(L:Á Λ):(∑l∈L,(X.filter fun x=>I x l).card)=(dT I X L).card+Η I X L:=by rw[xz,j']
theorem t0(I:P→Λ→Prop)(X:Á P)(L:Á Λ):(dT I X L).card+(X\dT I X L).card=X.card:=let _:=f3;by rw[HV];exact cz (ĭ _ _)
theorem Bh(I:P→Λ→Prop)(X:Á P)(L:Á Λ)(d q e0 e1 b δ:ℝ)(ho:0<δ)(hd:δ≤d)(hq:0<q)(QV:0≤e1)(cE:d*q^2-e0≤(X.card:ℝ))(dc:∀l∈L,((X.filter fun x=>I x l).card:ℝ)≤d*q+e1)(Hn:((X\dT I X L).card:ℝ)≤b)(ġ:(L.card:ℝ)≤q):(Η I X L:ℝ)≤e0+q*e1+b∧q-(L.card:ℝ)≤(e0+q*e1+b)/(δ*q):=by
 let N:ℝ:=X.card;let M:ℝ:=L.card;let C:ℝ:=(dT I X L).card;let U:ℝ:=(X\dT I X L).card;let E:ℝ:=Η I X L;let J:ℝ:=∑l∈L,((X.filter fun x=>I x l).card:ℝ);have ŭ:J=C+E:=by dsimp[J,C,E];exact_mod_cast o8 I X L
 have mK:C+U=N:=by dsimp[C,U,N];exact_mod_cast t0 I X L
 have vO:J≤M*(d*q+e1):=by
  calc J≤∑_l∈L,(d*q+e1):=Ô dc
  _=_:=by simp[M,G7]
 have vT:0≤d*q+e1:=HR (ą (ho.le.trans hd) hq.le) QV;have KY:=vO.trans (Î ġ vT);have NT:0≤E:=Ù _;have Pj:M*e1≤q*e1:=Î ġ QV;have hN:d*q^2-e0≤N:=cE;have hU:U≤b:=Hn;have hM:M≤q:=ġ;have LM:E≤e0+q*e1+b:=by nlinarith[KY,ŭ,mK,hN,hU]
 have wG:d*q*(q-M)≤e0+q*e1+b:=by nlinarith[vO,ŭ,mK,hN,hU,NT,Pj]
 have mJ:δ*q*(q-M)≤d*q*(q-M):=Î (Î hd hq.le) (Br.mpr hM);refine⟨LM,?_⟩;apply(bX (bm ho hq)).2;simpa only[c9]using mJ.trans wG
theorem qe(I:P→Λ→Prop)(X:Á P)(L:Á Λ)(T:ℝ)(hT:1<T):((d' I X L T).card:ℝ)*(T-1)≤(Η I X L:ℝ):=let _:=eX;let _:=f3;by
 have qc:(∑x∈X,((Ě I L x-1:ℕ):ℝ))=(Η I X L:ℝ):=by simp only[Η,bo]
 rw[←qc];calc _=∑_x∈d' I X L T,(T-1):=by simp only[ė,ĥ]
 _≤∑x∈d' I X L T,((Ě I L x-1:ℕ):ℝ):=by
  apply Ô;intro x hx;have Ma:T≤(Ě I L x:ℝ):=(Ä.mp hx).2;have Uk:(1:ℝ)≤Ě I L x:=hT.le.trans Ma;have hn:1≤Ě I L x:=by exact_mod_cast Uk
  rw[jH hn,fs];exact Ax Ma 1
 _≤_:=Ř (ĭ _ _) (by intro x hx SX;exact Ù _)
theorem mE(I:P→Λ→Prop)(X:Á P)(L:Á Λ)(T R:ℝ)(hT:0≤T)(hR:∀x∈X,(Ě I L x:ℝ)≤R):(ϲ I X L:ℝ)≤T*(Η I X L:ℝ)+R*∑x∈d' I X L T,(Ě I L x:ℝ):=let _:=eX;let _:=f3;by
 have cX(x:P)(hx:x∈X):(Ě I L x:ℝ)*((Ě I L x-1:ℕ):ℝ)≤T*((Ě I L x-1:ℕ):ℝ)+if T≤(Ě I L x:ℝ)then R*(Ě I L x:ℝ)else 0:=by
  have LB:0≤((Ě I L x-1:ℕ):ℝ):=Ù _;have Pf:0≤(Ě I L x:ℝ):=Ù _;have U6:((Ě I L x-1:ℕ):ℝ)≤(Ě I L x:ℝ):=by exact_mod_cast F5 (Ě I L x) 1
  by_cases hh:T≤(Ě I L x:ℝ);·simp only[v9 hh];have hp:=Í (U6.trans (hR x hx)) Pf;nlinarith[ą hT LB]
  ·simpa only[gu hh,C']using Î (LW (a4 hh)) LB
 have qc:=Ô cX;simpa only[ϲ,Η,d',bo,Ŏ,Ĥ,Ŋ,bf,mul_ite,mul_zero]using qc
end à
end
section
open scoped Classical
namespace à
variable{F:Type*}[ē F][Ö F][É F]{ò:Á (Á (Ë F))}{D n:ℕ}
def fk(ω:õ n→ł ò D)(L:Á (Æ F)):Á (Æ F):=L.filter fun l=>Ñ l∉cC ω
theorem gb(ω:õ n→ł ò D)(L:Á (Æ F)):fk ω L⊆L:=ĭ _ _
theorem nb{ω:õ n→ł ò D}{L:Á (Æ F)}{l:Æ F}(hl:l∈fk ω L):Ñ l∉cC ω:=(Ä.mp hl).2
theorem oU{ω:õ n→ł ò D}{x:Ë F}{l:Æ F}(hx:x∈Ĕ ∅ ω)(hl:Å x l):Ñ l∉cC ω:=by
 intro hs;have jS:Ñ l∈cC ω\∅:=by simpa using hs
 exact d9.mp hx (Ñ l) jS ((Ė x l).mpr hl)
theorem ta(ω:õ n→ł ò D)(L:Á (Æ F)):Ĕ ∅ ω∩L.biUnion Ñ=Ĕ ∅ ω∩(fk ω L).biUnion Ñ:=by
 ext x;constructor;·intro hx;obtain⟨hs,hc⟩:=Þ.mp hx;obtain⟨l,hl,EG⟩:=Ď.mp hc;exact Þ.mpr ⟨hs,Ď.mpr ⟨l,Ä.mpr ⟨hl,oU hs ((Ė x l).mp EG)⟩,EG⟩⟩
 ·intro hx;obtain⟨hs,hc⟩:=Þ.mp hx;obtain⟨l,hl,EG⟩:=Ď.mp hc;exact Þ.mpr ⟨hs,Ď.mpr ⟨l,gb ω L hl,EG⟩⟩
theorem s'(ω:õ n→ł ò D)(L:Á (Æ F)):Ĕ ∅ ω\L.biUnion Ñ=Ĕ ∅ ω\(fk ω L).biUnion Ñ:=by
 ext x;constructor;·intro hx;obtain⟨hs,hc⟩:=Ą.mp hx;refine Ą.mpr ⟨hs,?_⟩;intro Ef;obtain⟨l,hl,EG⟩:=Ď.mp Ef;exact hc (Ď.mpr ⟨l,gb ω L hl,EG⟩)
 ·intro hx;obtain⟨hs,hc⟩:=Ą.mp hx;refine Ą.mpr ⟨hs,?_⟩;intro O_;have Ib:=Þ.mpr ⟨hs,O_⟩;rw[ta]at Ib;exact hc (Þ.mp Ib).2
theorem C4{L K:Á (Æ F)}(h:L⊆K)(p:Ç F):ï L p⊆ï K p:=by intro l hl;obtain⟨hL,hi⟩:=(fR L p l).mp hl;exact(fR K p l).mpr ⟨h hL,hi⟩
theorem qo(X:Á (Ë F))(L:Á (Æ F)):dT Å X L=X∩L.biUnion Ñ:=by
 ext x;change x∈X.filter (fun x=>0<Ě Å L x)↔_;rw[Ä,Þ];unfold Ě;have cY:@dX _ (Å x) (fun l=>Ŵ (Å x l)) L=L.filter (Å x):=Φ _ _ _;rw[cY];constructor;·rintro⟨hx,hn⟩;obtain⟨l,hl⟩:=eB.mp hn;obtain⟨hL,hi⟩:=Ä.mp hl;exact⟨hx,Ď.mpr ⟨l,hL,(Ė x l).mpr hi⟩⟩
 ·rintro⟨hx,hl⟩;obtain⟨l,hL,hi⟩:=Ď.mp hl;exact⟨hx,eB.mpr ⟨l,Ä.mpr ⟨hL,(Ė x l).mp hi⟩⟩⟩
theorem uh{t:ℕ}(ω:õ n→ł ò D)(a:ŉ F t)(ha:∀i,Ñ (a i)∉cC ω):Ĕ (ũ a) ω=Ĕ ∅ ω:=by
 have hd:cC ω\ũ a=cC ω:=by
  ext S;simp only[Ą];constructor;·exact And.left
  ·intro hs;refine⟨hs,?_⟩;intro ht;obtain⟨i,rfl⟩:=(rD a S).mp ht;exact ha i hs
 ext x;rw[d9,d9,hd,Finset.sdiff_empty]
theorem uL(X:Á (Ë F))(l:Æ F):(X.filter fun x=>Å x l)=X∩Ñ l:=by ext x;simp only[Ä,Þ,Ė]
theorem xk(X:Á (Ë F))(L:Á (Æ F)):X\dT Å X L=X\L.biUnion Ñ:=by
 rw[qo];ext x;simp only[Ą,Þ];constructor;·rintro⟨hx,hn⟩;exact⟨hx,fun h=>hn ⟨hx,h⟩⟩
 ·rintro⟨hx,hn⟩;exact⟨hx,fun h=>hn h.2⟩
theorem pR(ω:õ n→ł ò D)(L:Á (Æ F)){l:Æ F}(hl:l∈fk ω L):Ĕ {Ñ l} ω=Ĕ ∅ ω:=by simpa only[HX]using(b4 (ignore:=∅) (nb hl))
theorem v2(ω:õ n→ł ò D)(L:Á (Æ F))(τ δ e0 e1 b:ℝ)(ho:0<δ)(SV:δ≤τ)(QV:0≤e1)(kp:τ*(À F:ℝ)^2-e0≤(Ĕ ∅ ω).card)(ca:∀l:Æ F,((Ĕ {Ñ l} ω∩Ñ l).card:ℝ)≤τ*(À F:ℝ)+e1)(Gx:((Ĕ ∅ ω\L.biUnion Ñ).card:ℝ)≤b)(ġ:L.card≤À F):(Η Å (Ĕ ∅ ω) (fk ω L):ℝ)≤e0+(À F:ℝ)*e1+b∧(À F:ℝ)-(fk ω L).card≤(e0+(À F:ℝ)*e1+b)/(δ*À F):=by
 have hq:0<(À F:ℝ):=by exact_mod_cast ŕ (α:=F)
 apply Bh Å (Ĕ ∅ ω) (fk ω L) τ (À F) e0 e1 b δ ho SV hq QV kp;·intro l hl;have cY:@dX _ (fun x=>Å x l) (fun x=>Ŵ (Å x l)) (Ĕ ∅ ω)=(Ĕ ∅ ω).filter (fun x=>Å x l):=Φ _ _ _;rw[cY,uL,←pR ω L hl];exact ca l
 ·rw[xk,←s'];exact Gx
 ·exact_mod_cast(ã (gb ω L)).trans ġ
end à
end
section
open scoped Classical
namespace à
def ga(D H:ℕ)(δ:ℝ):ℝ:=min (δ^2/(16*(D:ℝ)^2*((D:ℝ)*(H:ℝ))^2)) (δ/(16*((D:ℝ)*(H:ℝ))))
def ao(D h:ℕ)(δ:ℝ):ℝ:=ga D (2*D*h) δ
theorem yG{D H:ℕ}{δ:ℝ}(hD:0<D)(hH:0<H)(ho:0<δ):0<ga D H δ:=by unfold ga;positivity
theorem po{D h:ℕ}{δ:ℝ}(hD:0<D)(hh:0<h)(ho:0<δ):0<ao D h δ:=yG hD (EJ (EJ (by simp) hD) hh) ho
private theorem yX(n D q C t:ℝ)(hD:0≤D)(hq:0<q)(hn:n≤D*q):n*C^2*(t^2*(D/q))≤D^2*C^2*t^2:=by
 have mJ:=ą (ť C) (ą (ť t) (c5 hD (LW hq)));calc n*C^2*(t^2*(D/q))=n*(C^2*(t^2*(D/q))):=by ring
 _≤(D*q)*(C^2*(t^2*(D/q))):=Î hn mJ
 _=D^2*C^2*t^2:=by grind
private theorem xh(D C T δ:ℝ)(hD:0<D)(hC:0<C)(hT:0<T):-(1/4:ℝ)*min (((δ*T^2/2)^2)/(D^2*C^2*T^2)) ((δ*T^2/2)/(2*C))=-(min (δ^2/(16*D^2*C^2)) (δ/(16*C)))*T^2:=by
 let a:ℝ:=δ^2/(16*D^2*C^2);let b:ℝ:=δ/(16*C);have hA:((δ*T^2/2)^2)/(D^2*C^2*T^2)=4*a*T^2:=by grind
 have hB:(δ*T^2/2)/(2*C)=4*b*T^2:=by ring
 change-(1/4:ℝ)*min _ _=-(min a b)*T^2;rw[hA,hB];rcases le_total a b with h|h;·have hs:4*a*T^2≤4*b*T^2:=Î (Í h (by simp:(0:ℝ)≤4)) (ť T);grind
 ·have hs:4*b*T^2≤4*a*T^2:=Î (Í h (by simp:(0:ℝ)≤4)) (ť T);rw[VT hs,VT h];ring
section
variable{P:Type*}[Ö P][É P]{ò:Á (Á P)}{D n:ℕ}
theorem oY(μ:õ n→Ã (ł ò D))(ignore:Á (Á P))(Ő:Á P)(H q t:ℕ)(δ:ℝ)(hD:0<D)(hH:0<H)(hq:0<q)(ht:0<t)(ho:0<δ)(hn:n≤D*q)(ġ:Ő.card=t*t)(rI:∀L∈ò,L∉ignore→(L∩Ő).card≤H)(cX:∀i x,x∈Ő→(μ i).é (fun a=>x∈aS ∅ a)≤(D:ℝ)/(q:ℝ))(bk:∀x∈Ő,δ≤(Ã.pi μ).é (fun ω=>x∈Ĕ ∅ ω)):(Ã.pi μ).é (fun ω=>ø ignore Ő ω<δ*(t:ℝ)^2/2)≤2*Ò (-(ga D H δ)*(t:ℝ)^2):=by
 let C:ℝ:=(D:ℝ)*(H:ℝ);have FY:0<(D:ℝ):=by positivity
 have VA:0<(H:ℝ):=by positivity
 have Mc:0<(q:ℝ):=by positivity
 have T5:0<(t:ℝ):=by positivity
 have hC:0<C:=bm FY VA;have Uj:(n:ℝ)≤(D:ℝ)*(q:ℝ):=by exact_mod_cast hn
 have Fj:(Ő.card:ℝ)=(t:ℝ)^2:=by rw[ġ,Ŏ,gE]
 have FG:∀i x,x∈Ő→(μ i).é (fun a=>x∈aS ignore a)≤(D:ℝ)/(q:ℝ):=by
  intro i x hx;calc _≤(μ i).é (fun a=>x∈aS ∅ a):=by apply(μ i).ϱ;intro a L_;rcases iu.mp L_ with⟨L,hL,fc,OJ⟩;exact iu.mpr ⟨L,hL,by simp,OJ⟩
  _≤_:=cX i x hx
 have LO:(n:ℝ)*C^2*((Ő.card:ℝ)*((D:ℝ)/(q:ℝ)))≤(D:ℝ)^2*C^2*(t:ℝ)^2:=by rw[Fj];exact yX (n:ℝ) (D:ℝ) (q:ℝ) C (t:ℝ) FY.le Mc Uj
 have FL:=gN μ ignore Ő δ bk;rw[Fj]at FL;have pA:2*(δ*(t:ℝ)^2/2)≤(Ã.pi μ).È (ø ignore Ő):=by grind
 have l3:=qO μ ignore Ő H rI ((D:ℝ)/(q:ℝ)) FG (2*C) ((D:ℝ)^2*C^2*(t:ℝ)^2) (δ*(t:ℝ)^2/2) (by grind) (by positivity) (by positivity) (Ay (by ring)) LO pA;apply l3.trans_eq;apply ô (fun z:ℝ=>2*Ò z);simpa only[ga,C]using xh (D:ℝ) C (t:ℝ) δ FY hC T5
end
variable{F:Type*}[ē F][Ö F][É F]{ò:Á (Á (Ë F))}{D n h t:ℕ}
theorem t4(μ:õ n→Ã (ł ò D))(a:ŉ F t)(ha:ϝ ò D h a)(δ:ℝ)(hD:0<D)(hh:0<h)(ht:0<t)(ho:0<δ)(hn:n≤D*À F)(cX:∀i x,(μ i).é (fun b=>x∈aS ∅ b)≤D/À F)(bk:∀x,δ≤(Ã.pi μ).é (fun ω=>x∈Ĕ ∅ ω)):(Ã.pi μ).é (fun ω=>ø (ũ a) (Ĝ a) ω<δ*t^2/2)≤2*Ò (-(ao D h δ)*t^2):=by have hH:0<2*D*h:=EJ (EJ (by simp) hD) hh;have hq:0<À F:=zO.mpr ⟨0⟩;simpa[ao]using oY μ (ũ a) (Ĝ a) (2*D*h) (À F) t δ hD hH hq ht ho hn ha.2.1 ha.2.2 (fun i x _=>cX i x) (fun x _=>bk x)
theorem mC(μ:õ n→Ã (ł ò D))(δ:ℝ)(hD:0<D)(hh:0<h)(ht:0<t)(ho:0<δ)(hn:n≤D*À F)(cX:∀i x,(μ i).é (fun b=>x∈aS ∅ b)≤(D:ℝ)/(À F:ℝ))(bk:∀x,δ≤(Ã.pi μ).é (fun ω=>x∈Ĕ ∅ ω)):(Ã.pi μ).é (fun ω=>∃a:ŉ F t,ϝ ò D h a∧ø (ũ a) (Ĝ a) ω<δ*(t:ℝ)^2/2)≤2*(À (ŉ F t):ℝ)*Ò (-(ao D h δ)*(t:ℝ)^2):=by
 classical
  calc _≤∑a:ŉ F t,(Ã.pi μ).é (fun ω=>ϝ ò D h a∧ø (ũ a) (Ĝ a) ω<δ*(t:ℝ)^2/2):=(Ã.pi μ).ŷ _
  _≤∑_a:ŉ F t,2*Ò (-(ao D h δ)*(t:ℝ)^2):=by
   apply Ô;intro a _;by_cases ha:ϝ ò D h a
   ·calc _≤(Ã.pi μ).é (fun ω=>ø (ũ a) (Ĝ a) ω<δ*(t:ℝ)^2/2):=by grind
    _≤_:=t4 μ a ha δ hD hh ht ho hn cX bk
   ·simp only[ha,false_and,Ã.DT];positivity
  _=_:=by simp[a1,c9]
theorem Ci(F:Type*)[ē F][Ö F][É F](t:ℕ):À (ŉ F t)≤(À F*(À F+1))^(2*t):=by
 classical
  calc À (ŉ F t)≤À ((õ t⊕õ t)→Æ F):=aR (fun a:ŉ F t=>a) KK
  _=_:=by simp[Dh,jG]
theorem gJ(μ:õ n→Ã (ł ò D))(δ:ℝ)(hD:0<D)(hh:0<h)(ht:0<t)(ho:0<δ)(hn:n≤D*À F)(cX:∀i x,(μ i).é (fun b=>x∈aS ∅ b)≤D/À F)(bk:∀x,δ≤(Ã.pi μ).é (fun ω=>x∈Ĕ ∅ ω)):(Ã.pi μ).é (fun ω=>∃a:ŉ F t,ϝ ò D h a∧ø (ũ a) (Ĝ a) ω<δ*t^2/2)≤2*(À F*(À F+1))^(2*t)*Ò (-(ao D h δ)*t^2):=by
 have ġ:À (ŉ F t)≤((À F:ℝ)*(À F+1))^(2*t):=by exact_mod_cast Ci F t
 apply(mC μ δ hD hh ht ho hn cX bk).trans;gcongr
end à
end
section
open scoped Classical
namespace à
variable{F:Type*}[ē F][Ö F][É F]{D:ℕ}{δ:ℝ}
def iX(æ:ķ F D δ)(h t:ℕ)(ω:æ.Config):Prop:=∀a:ŉ F t,ϝ æ.ò D h a→δ*(t:ℝ)^2/2≤ø (ũ a) (Ĝ a) ω
theorem AY(æ:ķ F D δ)(h t:ℕ)(ω:æ.Config):¬iX æ h t ω↔∃a:ŉ F t,ϝ æ.ò D h a∧ø (ũ a) (Ĝ a) ω<δ*(t:ℝ)^2/2:=by classical simp only[iX,not_forall,not_le,exists_prop]
theorem ķ.Ag(æ:ķ F D δ)(h t:ℕ)(hD:0<D)(hh:0<h)(ht:0<t)(ho:0<δ):æ.o7.é (fun ω=>¬iX æ h t ω)≤2*((À F:ℝ)*((À F:ℝ)+1))^(2*t)*Ò (-(ao D h δ)*(t:ℝ)^2):=by
 calc _≤æ.o7.é (fun ω=>∃a:ŉ F t,ϝ æ.ò D h a∧ø (ũ a) (Ĝ a) ω<δ*(t:ℝ)^2/2):=by apply æ.o7.ϱ;intro ω I5;exact(AY æ h t ω).mp I5
 _≤_:=gJ æ.jq δ hD hh ht ho æ.j7 æ.DU (fun x=>æ.BQ x)
namespace iX
variable{æ:ķ F D δ}{h t:ℕ}{ω:æ.Config}
theorem Bk(jR:iX æ h t ω)(L:Á (Æ F))(a:ŉ F t)(ha:ϝ æ.ò D h a)(Ef:∀i,a i∈fk ω L):δ*(t:ℝ)^2/2≤((æ.y0 ω∩Ĝ a).card:ℝ):=by have dr:=uh ω a (fun i=>nb (Ef i));have Ţ:=jR a ha;change δ*(t:ℝ)^2/2≤((Ĕ (ũ a) ω∩Ĝ a).card:ℝ)at Ţ;change δ*(t:ℝ)^2/2≤((Ĕ ∅ ω∩Ĝ a).card:ℝ);rw[dr]at Ţ;exact Ţ
theorem yt(jR:iX æ h t ω)(L:Á (Æ F))(a:ŉ F t)(ha:ϝ æ.ò D h a)(Ef:∀i,a i∈fk ω L)(ņ:((æ.y0 ω∩Ĝ a).card:ℝ)<δ*(t:ℝ)^2/2):DP:=(E4 (jR.Bk L a ha Ef)) ņ
end iX
end à
end
section
open scoped Classical
namespace Å
variable{Pt Ln:Type*}[aq:É Pt][Ź:É Ln]
def ě(R:Pt→Ln→Prop)(L:Á Ln)(p:Pt):ℕ:=by classical exact(L.filter (R p)).card
def ħ(R:Pt→Ln→Prop)(P:Á Pt)(l:Ln):ℕ:=ě (fun l p=>R p l) P l
def ë(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln):ℕ:=∑p∈P,ě R L p
theorem u'(R:Pt→Ln→Prop)(L:Á Ln)(p:Pt):ě R L p=∑l∈L,if R p l then 1 else 0:=let _:=aq;let _:=Ź;by classical exact(qD (R:=ℕ) (R p) L).symm
theorem bS(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln):ë R P L=ë (fun l p=>R p l) L P:=by classical simp only[ë,u'];exact Ĵ
theorem x6(R:Pt→Ln→Prop){L L':Á Ln}(hL:L⊆L')(p:Pt):ě R L p≤ě R L' p:=let _:=aq;let _:=Ź;by classical exact ã (s4 (R p) hL)
theorem wo(R:Pt→Ln→Prop){P P':Á Pt}(hP:P⊆P')(l:Ln):ħ R P l≤ħ R P' l:=x6 (fun l p=>R p l) hP l
theorem lh(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln){p:Pt}(hp:p∈P):ë R (P.erase p) L+ě R L p=ë R P L:=let _:=Ź;Finset.sum_erase_add P (ě R L) hp
theorem ty(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln){l:Ln}(hl:l∈L):ë R P (L.erase l)+ħ R P l=ë R P L:=by rw[bS R P (L.erase l),bS R P L];exact lh (fun l p=>R p l) L P hl
def Ϛ(R:Pt→Ln→Prop)(d:ℝ)(P:Á Pt)(L:Á Ln):ℝ:=(ë R P L:ℝ)-d*((P.card:ℝ)+(L.card:ℝ))
theorem pT(R:Pt→Ln→Prop)(d:ℝ)(P:Á Pt)(L:Á Ln){p:Pt}(hp:p∈P)(A':(ě R L p:ℝ)≤d):Ϛ R d P L≤Ϛ R d (P.erase p) L:=by
 have ŭ:(ë R (P.erase p) L:ℝ)+(ě R L p:ℝ)=(ë R P L:ℝ):=by exact_mod_cast lh R P L hp
 have ġ:((P.erase p).card:ℝ)+1=(P.card:ℝ):=by exact_mod_cast E_ hp
 unfold Ϛ;rw[←ŭ,←ġ];nlinarith
theorem oZ(R:Pt→Ln→Prop)(d:ℝ)(P:Á Pt)(L:Á Ln){l:Ln}(hl:l∈L)(A':(ħ R P l:ℝ)≤d):Ϛ R d P L≤Ϛ R d P (L.erase l):=by
 have ŭ:(ë R P (L.erase l):ℝ)+(ħ R P l:ℝ)=(ë R P L:ℝ):=by exact_mod_cast ty R P L hl
 have ġ:((L.erase l).card:ℝ)+1=(L.card:ℝ):=by exact_mod_cast E_ hl
 unfold Ϛ;rw[←ŭ,←ġ];nlinarith
def kC(R:Pt→Ln→Prop)(d:ℝ)(P:Á Pt)(L:Á Ln):Prop:=(∀p∈P,d≤(ě R L p:ℝ))∧(∀l∈L,d≤(ħ R P l:ℝ))
private theorem xO(R:Pt→Ln→Prop)(d:ℝ)(n:ℕ):∀(P:Á Pt)(L:Á Ln),P.card+L.card=n→∃P':Á Pt,P'⊆P∧∃L':Á Ln,L'⊆L∧kC R d P' L'∧Ϛ R d P L≤Ϛ R d P' L':=by
 classical
  induction n using Nat.strong_induction_on with
  |h n ih=>
   intro P L cE;by_cases Mg:∀p∈P,d≤(ě R L p:ℝ)
   ·by_cases Mn:∀l∈L,d≤(ħ R P l:ℝ);·exact⟨P,yR _,L,yR _,⟨Mg,Mn⟩,x1⟩
    ·have B4:∃l∈L,(ħ R P l:ℝ)<d:=by by_contra r9;apply Mn;intro l hl;apply r4;intro A';exact r9 ⟨l,hl,A'⟩
     obtain⟨l,hl,A'⟩:=B4;have Gc:P.card+(L.erase l).card<n:=by rw[←cE];exact Nat.add_lt_add_left (s6 hl) _
     obtain⟨P',I9,L',I_,rJ,Hu⟩:=ih _ Gc P (L.erase l) rfl;exact⟨P',I9,L',I_.trans (HY _ _),rJ,(oZ R d P L hl A'.le).trans Hu⟩
   ·have B4:∃p∈P,(ě R L p:ℝ)<d:=by by_contra r9;apply Mg;intro p hp;apply r4;intro A';exact r9 ⟨p,hp,A'⟩
    obtain⟨p,hp,A'⟩:=B4;have Gc:(P.erase p).card+L.card<n:=by rw[←cE];exact Nat.add_lt_add_right (s6 hp) _
    obtain⟨P',I9,L',I_,rJ,Hu⟩:=ih _ Gc (P.erase p) L rfl;exact⟨P',I9.trans (HY _ _),L',I_,rJ,(pT R d P L hp A'.le).trans Hu⟩
theorem Bf(R:Pt→Ln→Prop)(d:ℝ)(P:Á Pt)(L:Á Ln):∃P':Á Pt,P'⊆P∧∃L':Á Ln,L'⊆L∧kC R d P' L'∧Ϛ R d P L≤Ϛ R d P' L':=xO R d (P.card+L.card) P L rfl
theorem nA(R:Pt→Ln→Prop){d:ℝ}(hd:0≤d)(P P':Á Pt)(L L':Á Ln)(Hu:Ϛ R d P L≤Ϛ R d P' L'):(ë R P L:ℝ)-d*((P.card:ℝ)+(L.card:ℝ))≤(ë R P' L':ℝ):=let _:=aq;let _:=Ź;by have om:0≤d*((P'.card:ℝ)+(L'.card:ℝ)):=ą hd (HR (Ù _) (Ù _));unfold Ϛ at Hu;linarith
theorem tK{A:Type*}(S:Á A)(LQ:A→ℕ){H B:ℝ}(hH:0<H)(hB:(∑a∈S,(LQ a:ℝ)^2)≤B):(∑a∈S.filter (fun a=>¬(LQ a:ℝ)≤H),(LQ a:ℝ))≤B/H:=by
 classical
  apply(bX hH).2;rw[c7];calc(∑a∈S.filter (fun a=>¬(LQ a:ℝ)≤H),(LQ a:ℝ)*H)≤∑a∈S.filter (fun a=>¬(LQ a:ℝ)≤H),(LQ a:ℝ)^2:=by apply Ô;intro a ha;have Į:=(Ä.mp ha).2;have om:0≤(LQ a:ℝ):=Ù _;nlinarith[a4 Į]
  _≤∑a∈S,(LQ a:ℝ)^2:=Ř (ĭ _ _) (by intro a _ _;exact ť _)
  _≤B:=hB
theorem xE(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln){H BP BL:ℝ}(hH:0<H)(Qi:(∑p∈P,(ě R L p:ℝ)^2)≤BP)(Qj:(∑l∈L,(ħ R P l:ℝ)^2)≤BL):let yQ:=P.filter (fun p=>(ě R L p:ℝ)≤H);let Dx:=L.filter (fun l=>(ħ R P l:ℝ)≤H);(ë R P L:ℝ)-BP/H-BL/H≤(ë R yQ Dx:ℝ):=by
 classical
  dsimp only;let yQ:=P.filter (fun p=>(ě R L p:ℝ)≤H);let Dx:=L.filter (fun l=>(ħ R P l:ℝ)≤H);let NZ:=P.filter (fun p=>¬(ě R L p:ℝ)≤H);let LS:=L.filter (fun l=>¬(ħ R P l:ℝ)≤H);have hX:(ë R yQ L:ℝ)+(∑p∈NZ,(ě R L p:ℝ))=(ë R P L:ℝ):=by simpa only[yQ,NZ,ë,bo]using eF P (fun p=>(ě R L p:ℝ)≤H) (fun p=>(ě R L p:ℝ))
  have cu:(ë R yQ Dx:ℝ)+(∑l∈LS,(ħ R yQ l:ℝ))=(ë R yQ L:ℝ):=by rw[bS R yQ Dx,bS R yQ L];simpa only[Dx,LS,ë,ħ,bo]using eF L (fun l=>(ħ R P l:ℝ)≤H) (fun l=>(ħ R yQ l:ℝ))
  have Tk:(∑p∈NZ,(ě R L p:ℝ))≤BP/H:=tK P (ě R L) hH Qi;have Tl:(∑l∈LS,(ħ R yQ l:ℝ))≤BL/H:=by
   calc _≤∑l∈LS,(ħ R P l:ℝ):=by apply Ô;intro l _;exact_mod_cast wo R (ĭ _ _) l
   _≤BL/H:=tK L (ħ R P) hH Qj
  change(ë R P L:ℝ)-BP/H-BL/H≤(ë R yQ Dx:ℝ);linarith
theorem Be(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln){d H BP BL:ℝ}(hd:0≤d)(hH:0<H)(Qi:(∑p∈P,(ě R L p:ℝ)^2)≤BP)(Qj:(∑l∈L,(ħ R P l:ℝ)^2)≤BL):∃P':Á Pt,P'⊆P∧∃L':Á Ln,L'⊆L∧kC R d P' L'∧(∀p∈P',(ě R L' p:ℝ)≤H)∧(∀l∈L',(ħ R P' l:ℝ)≤H)∧(ë R P L:ℝ)-BP/H-BL/H-d*((P.card:ℝ)+(L.card:ℝ))≤(ë R P' L':ℝ):=by
 classical
  let yQ:=P.filter (fun p=>(ě R L p:ℝ)≤H);let Dx:=L.filter (fun l=>(ħ R P l:ℝ)≤H);have Kc:yQ⊆P:=ĭ _ _;have Kf:Dx⊆L:=ĭ _ _;obtain⟨P',I9,L',I_,rJ,Hu⟩:=Bf R d yQ Dx;refine⟨P',I9.trans Kc,L',I_.trans Kf,rJ,?_,?_,?_⟩
  ·intro p hp;have A':=(Ä.mp (I9 hp)).2;have D_:(ě R L' p:ℝ)≤(ě R L p:ℝ):=by exact_mod_cast x6 R (I_.trans Kf) p
   exact D_.trans A'
  ·intro l hl;have A':=(Ä.mp (I_ hl)).2;have D_:(ħ R P' l:ℝ)≤(ħ R P l:ℝ):=by exact_mod_cast wo R (I9.trans Kc) l
   exact D_.trans A'
  ·have Eb:=xE R P L hH Qi Qj;change(ë R P L:ℝ)-BP/H-BL/H≤(ë R yQ Dx:ℝ)at Eb;have Gz:=nA R hd yQ P' Dx L' Hu;have NA:(yQ.card:ℝ)≤(P.card:ℝ):=by exact_mod_cast ã Kc
   have NB:(Dx.card:ℝ)≤(L.card:ℝ):=by exact_mod_cast ã Kf
   have Lr:=Í (Ž NA NB) hd;linarith
end Å
end
section
open scoped Classical
namespace à
variable{F:Type*}[ag:ē F][ĉ:Ö F][É F]
def iD(X:Á (Ë F)):Á (Ç F):=X.image ó
def fY(L:Á (Æ F)):Á (å F):=L.image some
@[simp]theorem w2(X:Á (Ë F)):(iD X).card=X.card:=let _:=ag;let _:=ĉ;Đ X Sum.inl_injective
@[simp]theorem xU(L:Á (Æ F)):(fY L).card=L.card:=let _:=ag;let _:=ĉ;Đ L (GU _)
theorem rG(L:Á (Æ F))(x:Ë F):Å.ě Â (fY L) (ó x)=Ě Å L x:=let _:=ĉ;by unfold Å.ě fY Ě;have JL:@dX _ (Â (ó x)) (fun l=>Ŵ (Â (ó x) l)) (L.image some)=(L.image some).filter (Â (ó x)):=Φ _ _ _;have FP:@dX _ (Å x) (fun l=>Ŵ (Å x l)) L=L.filter (Å x):=Φ _ _ _;rw[JL,FP,sZ,Đ _ (GU _)];congr 1
theorem o9(X:Á (Ë F))(L:Á (Æ F)):Å.ë Â (iD X) (fY L)=∑x∈X,Ě Å L x:=by
 unfold Å.ë iD;rw[Finset.sum_image];·exact ç rfl (fun x _=>rG L x)
 ·intro x hx y hy uC;exact rk uC
theorem qT(L:Á (Æ F))(x:Ë F):Ě Å L x=(L.filter fun l=>Â (ó x) (some l)).card:=let _:=ĉ;by unfold Ě;have cY:@dX _ (Å x) (fun l=>Ŵ (Å x l)) L=L.filter (Å x):=Φ _ _ _;rw[cY];congr 1
end à
end
section
open scoped Classical
namespace Å
variable{Pt Ln:Type*}[É Pt][É Ln]
private theorem yj(R:Pt→Ln→Prop)(P:Á Pt)(l:Ln):ħ R P l^2=∑p∈P,∑q∈P,if R p l∧R q l then 1 else 0:=by classical rw[ħ,u',gE,Bz];apply ç rfl;intro p hp;apply ç rfl;intro q hq;by_cases Ao:R p l<;>by_cases CR:R q l<;>simp[Ao,CR]
theorem nm(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln):(∑l∈L,ħ R P l^2)=∑p∈P,∑q∈P,(L.filter fun l=>R p l∧R q l).card:=by classical simp_rw[yj];rw[Ĵ];apply ç rfl;intro p hp;rw[Ĵ];apply ç rfl;intro q hq;exact qD (R:=ℕ) (fun l=>R p l∧R q l) L
theorem ui(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln)(l2:∀p∈P,∀q∈P,p≠q→∀l∈L,∀m∈L,R p l→R q l→R p m→R q m→l=m):(∑l∈L,ħ R P l^2)≤ë R P L+P.card^2:=by
 classical
  have AK(p:Pt)(hp:p∈P)(q:Pt)(hq:q∈P):(L.filter fun l=>R p l∧R q l).card≤(if p=q then ě R L p else 0)+1:=by
   by_cases vP:p=q;·subst q;simp only[and_self];change ě R L p≤ě R L p+1;exact IU _
   ·rw[gu vP,E2];apply cA.mpr;intro l hl m hm;obtain⟨R0,Ao,CR⟩:=Ä.mp hl;obtain⟨Ml,A7,DE⟩:=Ä.mp hm;exact l2 p hp q hq vP l R0 m Ml Ao CR A7 DE
  have M3(p:Pt)(hp:p∈P):(∑q∈P,(L.filter fun l=>R p l∧R q l).card)≤ě R L p+P.card:=by
   calc(∑q∈P,(L.filter fun l=>R p l∧R q l).card)≤∑q∈P,((if p=q then ě R L p else 0)+1):=Ô fun q hq=>AK p hp q hq
   _=ě R L p+P.card:=by simp[Ĥ,hp]
  calc(∑l∈L,ħ R P l^2)=∑p∈P,∑q∈P,(L.filter fun l=>R p l∧R q l).card:=nm R P L
  _≤∑p∈P,(ě R L p+P.card):=Ô fun p hp=>M3 p hp
  _=ë R P L+P.card^2:=by simp[ë,Ĥ,gE]
theorem ps(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln)(l2:∀p∈P,∀q∈P,p≠q→∀l∈L,∀m∈L,R p l→R q l→R p m→R q m→l=m):(∑l∈L,(ħ R P l:ℝ)^2)≤(ë R P L:ℝ)+(P.card:ℝ)^2:=by exact_mod_cast ui R P L l2
theorem y2(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln)(l2:∀l∈L,∀m∈L,l≠m→∀p∈P,∀q∈P,R p l→R p m→R q l→R q m→p=q):(∑p∈P,(ě R L p:ℝ)^2)≤(ë R P L:ℝ)+(L.card:ℝ)^2:=by have h:=ps (fun l p=>R p l) L P l2;rw[←bS R P L]at h;exact h
variable{F:Type*}[ē F][É F]
theorem nT(P:Á (Ç F))(L:Á (å F)):(∑l∈L,(ħ Â P l:ℝ)^2)≤(ë Â P L:ℝ)+(P.card:ℝ)^2:=by apply ps;intro p hp q hq vP l hl m hm Ao CR A7 DE;exact Ϻ vP Ao CR A7 DE
theorem oV(P:Á (Ç F))(L:Á (å F)):(∑p∈P,(ě Â L p:ℝ)^2)≤(ë Â P L:ℝ)+(L.card:ℝ)^2:=by apply y2;intro l hl m hm Cq p hp q hq Ao A7 CR DE;exact bv Cq Ao A7 CR DE
end Å
end
section
open scoped Classical
namespace Å
variable{Pt Ln:Type*}[aq:É Pt][É Ln]
theorem sF(R:Pt→Ln→Prop)(L:Á Ln)(p:Pt)(l:Ln):ě R L p≤ě R (L.erase l) p+1:=let _:=aq;by
 classical
  apply(ã (show L.filter (R p)⊆insert l ((L.erase l).filter (R p))from ?_)).trans (yV _ _);intro m hm;obtain⟨Ml,A7⟩:=Ä.mp hm;apply ŏ.mpr;by_cases he:m=l;·exact bz he
  ·exact bn (Ä.mpr ⟨ſ.mpr ⟨he,Ml⟩,A7⟩)
theorem tf(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln){d:ℝ}(rJ:∀p∈P,d≤(ě R L p:ℝ))(l2:∀l m:Ln,l≠m→∀p q:Pt,R p l→R p m→R q l→R q m→p=q)(l:Ln):(ħ R P l:ℝ)*(d-1)≤(L.card:ℝ):=by
 classical
  let Q:=P.filter (fun p=>R p l);have vO:ë R Q (L.erase l)≤L.card:=by
   calc ë R Q (L.erase l)=ë (fun l p=>R p l) (L.erase l) Q:=bS R Q _
   _≤∑m∈L.erase l,1:=by apply Ô;intro m hm;change(Q.filter (fun p=>R p m)).card≤1;apply cA.mpr;intro p hp q hq;obtain⟨RJ,A7⟩:=Ä.mp hp;obtain⟨Ua,DE⟩:=Ä.mp hq;exact l2 m l (ſ.mp hm).1 p q A7 (Ä.mp RJ).2 DE (Ä.mp Ua).2
   _=(L.erase l).card:=by simp
   _≤L.card:=Finset.card_erase_le
  have Ea:(Q.card:ℝ)*(d-1)≤(ë R Q (L.erase l):ℝ):=by
   calc(Q.card:ℝ)*(d-1)=∑p∈Q,(d-1):=by simp[Kr]
   _≤∑p∈Q,(ě R (L.erase l) p:ℝ):=by
    apply Ô;intro p hp;have eJ:=rJ p (Ä.mp hp).1;have QX:(ě R L p:ℝ)≤(ě R (L.erase l) p:ℝ)+1:=by exact_mod_cast sF R L p l
    linarith
   _=(ë R Q (L.erase l):ℝ):=by simp only[ë,bo]
  have KZ:(ë R Q (L.erase l):ℝ)≤(L.card:ℝ):=by exact_mod_cast vO
  exact Ea.trans KZ
theorem tg(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln){d:ℝ}(hd:1<d)(rJ:∀p∈P,d≤(ě R L p:ℝ))(l2:∀l m:Ln,l≠m→∀p q:Pt,R p l→R p m→R q l→R q m→p=q)(l:Ln):(ħ R P l:ℝ)≤(L.card:ℝ)/(d-1):=(bX (Od.mpr hd)).2 (tf R P L rJ l2 l)
variable{F:Type*}[ē F][É F]
theorem wt(P:Á (Ç F))(L:Á (å F)){d:ℝ}(hd:1<d)(rJ:∀p∈P,d≤(ě Â L p:ℝ))(l:å F):(ħ Â P l:ℝ)≤(L.card:ℝ)/(d-1):=by apply tg Â P L hd rJ;intro l m Cq p q Ao A7 CR DE;exact bv Cq Ao A7 CR DE
end Å
end
section
open scoped Classical
namespace Å
variable{Pt Ln:Type*}[aq:É Pt][Ź:É Ln]
theorem tx(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln):ë R P L≤P.card*L.card:=let _:=aq;let _:=Ź;by
 calc ë R P L≤∑p∈P,L.card:=by apply Ô;intro p _;exact ã (ĭ _ _)
 _=P.card*L.card:=by simp
theorem g'(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln){H:ℝ}(FM:∀p∈P,(ě R L p:ℝ)≤H):(ë R P L:ℝ)≤(P.card:ℝ)*H:=let _:=aq;let _:=Ź;by
 calc(ë R P L:ℝ)=∑p∈P,(ě R L p:ℝ):=by simp only[ë,bo]
 _≤∑p∈P,H:=Ô FM
 _=(P.card:ℝ)*H:=by simp
variable{F:Type*}[ē F][É F]
theorem qi(P:Á (Ç F))(L:Á (å F)){U q:ℝ}(hU:2≤U)(hq:0<q)(hd:2≤Ϝ U q)(hP:(P.card:ℝ)≤U*q)(hL:(L.card:ℝ)≤U*q)(hI:q*î q/U≤(ë Â P L:ℝ)):∃P':Á (Ç F),P'⊆P∧∃L':Á (å F),L'⊆L∧q*î q/(2*U)≤(ë Â P' L':ℝ)∧q/(32*U^4)≤(P'.card:ℝ)∧q/(32*U^4)≤(L'.card:ℝ)∧(P'.card:ℝ)≤U*q∧(L'.card:ℝ)≤U*q∧kC Â (Ϝ U q) P' L'∧(∀p∈P',(ě Â L' p:ℝ)≤Ψ U q)∧(∀l∈L',(ħ Â P' l:ℝ)≤Ψ U q)∧(∀l:å F,(ħ Â P' l:ℝ)≤Ψ U q):=by
 classical
  have f8:0<U:=Ă (by norm_num) hU;have Sn:0≤U*q:=ą f8.le hq.le;have Ej:(ë Â P L:ℝ)≤(P.card:ℝ)*(L.card:ℝ):=by exact_mod_cast tx Â P L
  have Me:(P.card:ℝ)*(L.card:ℝ)≤(U*q)^2:=by simpa only[gE]using qw hP hL (Ù _) Sn
  have Vn:(P.card:ℝ)^2≤(U*q)^2:=(Wf (Ù _) Sn).2 hP;have P_:(L.card:ℝ)^2≤(U*q)^2:=(Wf (Ù _) Sn).2 hL;have Qi:(∑p∈P,(ě Â L p:ℝ)^2)≤2*U^2*q^2:=by have hs:=oV P L;nlinarith
  have Qj:(∑l∈L,(ħ Â P l:ℝ)^2)≤2*U^2*q^2:=by have hs:=nT P L;nlinarith
  have Ki:=pn f8 hq;have Mr:=yw f8 hq;obtain⟨P',I9,L',I_,rJ,Mj,Mk,JR⟩:=Be Â P L Mr.le Ki Qi Qj;have LJ:(P'.card:ℝ)≤U*q:=by
   have bA:(P'.card:ℝ)≤(P.card:ℝ):=by exact_mod_cast ã I9
   exact bA.trans hP
  have Ic:(L'.card:ℝ)≤U*q:=by
   have bA:(L'.card:ℝ)≤(L.card:ℝ):=by exact_mod_cast ã I_
   exact bA.trans hL
  have DG:q*î q/(2*U)≤(ë Â P' L':ℝ):=by have Lr:=Í (Ž hP hL) Mr.le;have ϫ:=y6 f8 hq;linarith
  have NP:q/(32*U^4)≤(P'.card:ℝ):=by rw[←u6 f8 hq];apply(ϓ Ki).2;exact DG.trans (g' Â P' L' Mj)
  have CY:q/(32*U^4)≤(L'.card:ℝ):=by
   rw[←u6 f8 hq];apply(ϓ Ki).2;have JA:(ë Â P' L':ℝ)=(ë (fun l p=>Â p l) L' P':ℝ):=by rw[bS]
   rw[JA]at DG;exact DG.trans (g' (fun l p=>Â p l) L' P' Mk)
  refine⟨P',I9,L',I_,DG,NP,CY,LJ,Ic,rJ,Mj,Mk,?_⟩;intro l;exact(wt P' L' (by linarith) rJ.1 l).trans (zI f8 hq hd Ic)
theorem uQ(P:Á (Ç F))(L:Á (å F)){U q r:ℝ}(hU:2≤U)(hq:0<q)(OW:r^2=q)(hr:16*U^2≤r)(hP:(P.card:ℝ)≤U*q)(hL:(L.card:ℝ)≤U*q)(hI:q*r/U≤(ë Â P L:ℝ)):∃P':Á (Ç F),P'⊆P∧∃L':Á (å F),L'⊆L∧q*r/(2*U)≤(ë Â P' L':ℝ)∧q/(32*U^4)≤(P'.card:ℝ)∧q/(32*U^4)≤(L'.card:ℝ)∧(P'.card:ℝ)≤U*q∧(L'.card:ℝ)≤U*q∧kC Â (r/(8*U^2)) P' L'∧(∀p∈P',(ě Â L' p:ℝ)≤16*U^3*r)∧(∀l∈L',(ħ Â P' l:ℝ)≤16*U^3*r)∧(∀l:å F,(ħ Â P' l:ℝ)≤16*U^3*r):=by
 have f8:0<U:=Ă (by norm_num) hU;have JE:0≤r:=(ą (by norm_num) (ť U)).trans hr;have JB:î q=r:=(Real.sqrt_eq_iff_eq_sq hq.le JE).2 OW.symm;have hd:2≤Ϝ U q:=by unfold Ϝ;rw[JB];apply(bX (bm (by norm_num) (gF f8 2))).2;nlinarith
 have Vz:q*î q/U≤(ë Â P L:ℝ):=by simpa only[JB]using hI
 simpa only[Ϝ,Ψ,JB]using qi P L hU hq hd hP hL Vz
end Å
end
namespace Å
open scoped Classical
variable{Pt Ln:Type*}[É Pt][Ź:É Ln]
def Ň(P:Á Pt):Á (Σ_:Pt,Σ_:Pt,Pt):=P.sigma fun a=>(P.erase a).sigma fun b=>(P.erase a).erase b
@[simp]theorem A3{P:Á Pt}{t:Σ_:Pt,Σ_:Pt,Pt}:t∈Ň P↔t.1∈P∧t.2.1∈P∧t.2.2∈P∧t.2.1≠t.1∧t.2.2≠t.1∧t.2.2≠t.2.1:=by simp only[Ň,ii,ſ];simp only[Jc,IP,LY]
theorem sd(P:Á Pt):(Ň P).card=P.card*(P.card-1)*(P.card-2):=by
 simp[Ň];calc(∑a∈P,∑b∈P.erase a,((P.erase a).erase b).card)=∑a∈P,((P.card-1)*(P.card-2)):=by aesop
 _=P.card*(P.card-1)*(P.card-2):=by simp;ring
theorem v4(P:Á Pt):((Ň P).card:ℝ)=(P.card:ℝ)*((P.card:ℝ)-1)*((P.card:ℝ)-2):=by
 rw[sd];by_cases h:2≤P.card;·rw[Ŏ,Ŏ,jH (by omega:1≤P.card),jH h];simp
 ·have Sh:P.card=0∨P.card=1:=by omega
  aesop
theorem nj(P:Á Pt)(h:3≤P.card):2/9*(P.card:ℝ)^3≤(Ň P).card:=by
 rw[v4];have ht:(3:ℝ)≤P.card:=by exact_mod_cast h
 have Me:=ą (ą (Br.mpr ht) (by grind:0≤7*(P.card:ℝ)-6)) (Ù P.card);grind
theorem Cz(I:Á Ln)(f:Ln→ℝ)(hf:∀i∈I,0≤f i):(∑i∈I,f i)^3≤(I.card:ℝ)^2*∑i∈I,f i^3:=let _:=Ź;by
 by_cases hI:I.Nonempty
 ·let m:ℝ:=I.card;let a:ℝ:=(∑i∈I,f i)/m;have hm:0< m:=by positivity
  have ha:0≤a:=c5 (χ hf) hm.le;have dr:m*a=∑i∈I,f i:=by grind
  have Pb:0≤∑i∈I,(f i-a)^2*(f i+2*a):=χ fun i hi=>ą (ť _) (by grind);have zY:(∑i∈I,(f i-a)^2*(f i+2*a))=(∑i∈I,f i^3)-3*a^2*(∑i∈I,f i)+2*m*a^3:=by
   calc _=∑i∈I,(f i^3-3*a^2*f i+2*a^3):=by grind
   _=_:=by simp only[Ĥ,c6,Ŋ,ė,ĥ];ring
  rw[zY]at Pb;have hc:m*a^3≤∑i∈I,f i^3:=by nlinarith
  have q2:=Í hc (ť m);have B6:=ô (fun z:ℝ=>z^3) dr;linarith
 simp_all
def ŋ(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln)(x:Pt):Á Pt:=by classical exact P.filter fun p=>x≠p∧∃l∈L,R x l∧R p l
def ń(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln):Á (Σ_:Ln,(Σ_:Pt,Σ_:Pt,Pt)×Pt):=by classical exact L.sigma fun l=>Ň (P.filter fun p=>R p l)×ˢ(P.filter fun p=>¬R p l)
def cr(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln)(c:Σ_:Ln,(Σ_:Pt,Σ_:Pt,Pt)×Pt):Á Pt:=by classical exact P.filter fun x=>c.2.1.1∈ŋ R P L x∧c.2.1.2.1∈ŋ R P L x∧c.2.1.2.2∈ŋ R P L x∧c.2.2∈ŋ R P L x
@[simp]theorem vJ(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln)(c:Σ_:Ln,(Σ_:Pt,Σ_:Pt,Pt)×Pt):c∈ń R P L↔c.1∈L∧c.2.1.1∈P∧c.2.1.2.1∈P∧c.2.1.2.2∈P∧c.2.2∈P∧R c.2.1.1 c.1∧R c.2.1.2.1 c.1∧R c.2.1.2.2 c.1∧¬R c.2.2 c.1∧c.2.1.2.1≠c.2.1.1∧c.2.1.2.2≠c.2.1.1∧c.2.1.2.2≠c.2.1.2.1:=let _:=Ź;by classical simp only[ń,ii,İ,A3,Ä];simp only[Jc,IP,LY]
theorem ll(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln):(ń R P L).card=∑l∈L,(Ň (P.filter fun p=>R p l)).card*(P.filter fun p=>¬R p l).card:=let _:=Ź;by classical simp[ń]
theorem jW(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln):(∑x∈P,(ń R (ŋ R P L x) L).card)=∑c∈ń R P L,(cr R P L c).card:=by
 classical
  have dr(x:Pt):ń R (ŋ R P L x) L=(ń R P L).filter (fun c=>c.2.1.1∈ŋ R P L x∧c.2.1.2.1∈ŋ R P L x∧c.2.1.2.2∈ŋ R P L x∧c.2.2∈ŋ R P L x):=by have bA:ŋ R P L x⊆P:=ĭ _ _;aesop
  simp_rw[dr,cr,ni];exact Ĵ
theorem tw(R:Pt→Ln→Prop)(K1:∀{x y:Pt}{l m:Ln},x≠y→R x l→R y l→R x m→R y m→l=m)(P:Á Pt)(L:Á Ln)(x:Pt)(hx:x∈P){d:ℝ}(hd:1≤d)(cX:d≤((L.filter fun l=>R x l).card:ℝ))(ca:∀l∈L,d≤((P.filter fun p=>R p l).card:ℝ)):d*(d-1)≤((ŋ R P L x).card:ℝ):=let _:=Ź;by
 classical
  let I:=L.filter fun l=>R x l;let S:=I.sigma fun l=>(P.filter fun p=>R p l).erase x;have ġ:S.card≤(ŋ R P L x).card:=by
   apply ŀ (fun w:Σ_:Ln,Pt=>w.2);·intro w hw;obtain⟨hl,hp⟩:=ii.mp hw;obtain⟨QE,hy⟩:=ſ.mp hp;obtain⟨TP,Rm⟩:=Ä.mp hy;obtain⟨R0,EG⟩:=Ä.mp hl;exact Ä.mpr ⟨TP,Ne.symm QE,w.1,R0,EG,Rm⟩
   ·intro w hw v hv dr;obtain⟨hl,hp⟩:=ii.mp hw;obtain⟨hm,hq⟩:=ii.mp hv;obtain⟨QE,hy⟩:=ſ.mp hp;obtain⟨_,hz⟩:=ſ.mp hq;have Cq:w.1=v.1:=K1 (Ne.symm QE) (Ä.mp hl).2 (Ä.mp hy).2 (Ä.mp hm).2 (by simpa only[dr]using(Ä.mp hz).2);rcases w with⟨l,y⟩;rcases v with⟨m,z⟩;dsimp at Cq dr;subst m;subst z;rfl
  have hS:(S.card:ℝ)=∑l∈I,(((P.filter fun p=>R p l).card:ℝ)-1):=by dsimp[S];rw[I1,bo];apply ç rfl;intro l hl;have H5:x∈P.filter fun p=>R p l:=Ä.mpr ⟨hx,(Ä.mp hl).2⟩;rw[gH H5,jH (Finset.one_le_card.mpr ⟨x,H5⟩)];norm_num
  calc d*(d-1)≤(I.card:ℝ)*(d-1):=Î cX (by linarith)
  _=∑_l∈I,(d-1):=by simp only[ė,ĥ]
  _≤∑l∈I,(((P.filter fun p=>R p l).card:ℝ)-1):=by apply Ô;intro l hl;exact Ax (ca l (Ä.mp hl).1) 1
  _=(S.card:ℝ):=hS.symm
  _≤((ŋ R P L x).card:ℝ):=by exact_mod_cast ġ
theorem kT{F:Type*}[ē F][É F](P:Á (Ç F))(L:Á (å F))(x:Ç F)(hx:x∈P){d:ℝ}(hd:1≤d)(cX:d≤((L.filter fun l=>Â x l).card:ℝ))(ca:∀l∈L,d≤((P.filter fun p=>Â p l).card:ℝ)):d*(d-1)≤((ŋ Â P L x).card:ℝ):=tw Â (fun uC EG Rm QG TM=>Ϻ uC EG Rm QG TM) P L x hx hd (by convert cX using 1;congr) (by intro l hl;convert ca l hl using 1;congr)
end Å
namespace Å
open scoped Classical
variable{Pt Ln:Type*}[aq:É Pt][Ź:É Ln]
theorem kQ(R:Pt→Ln→Prop)(N:Á Pt)(L:Á Ln):(∑l∈L,((N.filter fun p=>R p l).card:ℝ))=∑p∈N,((L.filter fun l=>R p l).card:ℝ):=let _:=aq;let _:=Ź;by
 have h:(∑l∈L,(N.filter fun p=>R p l).card)=∑p∈N,(L.filter fun l=>R p l).card:=by simp only[ni];exact Ĵ
 exact_mod_cast h
theorem rr(R:Pt→Ln→Prop)(N:Á Pt)(L:Á Ln)(d:ℝ)(eJ:∀p∈N,d≤((L.filter fun l=>R p l).card:ℝ)):d*(N.card:ℝ)≤∑l∈L,((N.filter fun p=>R p l).card:ℝ):=by
 rw[kQ];calc d*(N.card:ℝ)=∑_p∈N,d:=by simp only[ė,ĥ];ring
 _≤_:=Ô eJ
theorem ru(R:Pt→Ln→Prop)(N:Á Pt)(L:Á Ln)(d:ℝ)(eJ:∀p∈N,d≤((L.filter fun l=>R p l).card:ℝ)):d*(N.card:ℝ)-2*(L.card:ℝ)≤∑l∈L,if 3≤(N.filter fun p=>R p l).card then((N.filter fun p=>R p l).card:ℝ)else 0:=by
 let f:Ln→ℝ:=fun l=>if 3≤(N.filter fun p=>R p l).card then((N.filter fun p=>R p l).card:ℝ)else 0;have cX(l:Ln):((N.filter fun p=>R p l).card:ℝ)≤f l+2:=by
  dsimp only[f];split_ifs with h;·linarith
  ·have ņ:(N.filter fun p=>R p l).card≤2:=by omega
   have BV:((N.filter fun p=>R p l).card:ℝ)≤2:=by exact_mod_cast ņ
   simpa only[E2]using BV
 have qc:=(rr R N L d eJ).trans (Ô fun l _=>cX l);have HK:(∑l∈L,(f l+2))=(∑l∈L,f l)+2*(L.card:ℝ):=by simp only[Ĥ,ė,ĥ];ring
 rw[HK]at qc;change d*(N.card:ℝ)-2*(L.card:ℝ)≤∑l∈L,f l;linarith
theorem xf(R:Pt→Ln→Prop)(N:Á Pt)(L:Á Ln)(d:ℝ)(eJ:∀p∈N,d≤((L.filter fun l=>R p l).card:ℝ))(bk:0≤d*(N.card:ℝ)-2*(L.card:ℝ)):(2/9:ℝ)*(d*(N.card:ℝ)-2*(L.card:ℝ))^3≤(L.card:ℝ)^2*∑l∈L,((Ň (N.filter fun p=>R p l)).card:ℝ):=by
 let f:Ln→ℝ:=fun l=>if 3≤(N.filter fun p=>R p l).card then((N.filter fun p=>R p l).card:ℝ)else 0;have hf:∀l∈L,0≤f l:=by intro l _;dsimp only[f];split_ifs<;>positivity
 have Eb:d*(N.card:ℝ)-2*(L.card:ℝ)≤∑l∈L,f l:=ru R N L d eJ;have B6:=ď bk Eb 3;have pA:=Cz L f hf;have cX:∀l∈L,(2/9:ℝ)*f l^3≤((Ň (N.filter fun p=>R p l)).card:ℝ):=by
  intro l _;dsimp only[f];split_ifs with h;·exact nj _ h
  ·simp only[zero_pow (by decide:3≠0),mul_zero];exact Ù _
 have qc:(2/9:ℝ)*(∑l∈L,f l^3)≤∑l∈L,((Ň (N.filter fun p=>R p l)).card:ℝ):=by rw[Ŋ];exact Ô cX
 calc(2/9:ℝ)*(d*(N.card:ℝ)-2*(L.card:ℝ))^3≤(2/9:ℝ)*(∑l∈L,f l)^3:=Í B6 (by norm_num)
 _≤(2/9:ℝ)*((L.card:ℝ)^2*∑l∈L,f l^3):=Í pA (by norm_num)
 _=(L.card:ℝ)^2*((2/9:ℝ)*∑l∈L,f l^3):=by ring
 _≤_:=Í qc (ť _)
theorem pl(R:Pt→Ln→Prop)(N:Á Pt)(L:Á Ln)(extra:ℝ)(FT:0≤extra)(Hw:∀l∈L,extra≤((N.filter fun p=>¬R p l).card:ℝ)):extra*(∑l∈L,((Ň (N.filter fun p=>R p l)).card:ℝ))≤((ń R N L).card:ℝ):=by
 let _:=FT;simp only[ll,bo,Ŏ];rw[Ŋ];apply Ô;intro l hl;calc extra*((Ň (N.filter fun p=>R p l)).card:ℝ)=((Ň (N.filter fun p=>R p l)).card:ℝ)*extra:=c9 _ _
 _≤_:=Í (Hw l hl) (Ù _)
private theorem oK(P:Á Pt):(Ň P).card≤P.card^3:=by
 rw[sd];calc P.card*(P.card-1)*(P.card-2)≤P.card*P.card*P.card:=Bu (cf P.card (F5 P.card 1)) (F5 P.card 2)
 _=P.card^3:=by ring
theorem pk(R:Pt→Ln→Prop)(P:Á Pt)(L:Á Ln)(H:ℝ)(hH:0≤H)(vT:∀l∈L,((P.filter fun p=>R p l).card:ℝ)≤H):((ń R P L).card:ℝ)≤(L.card:ℝ)*H^3*(P.card:ℝ):=by
 have Jz(l:Ln)(hl:l∈L):((Ň (P.filter fun p=>R p l)).card:ℝ)*((P.filter fun p=>¬R p l).card:ℝ)≤H^3*(P.card:ℝ):=by
  have ht:((Ň (P.filter fun p=>R p l)).card:ℝ)≤((P.filter fun p=>R p l).card:ℝ)^3:=by exact_mod_cast oK (P.filter fun p=>R p l)
  have T6:((Ň (P.filter fun p=>R p l)).card:ℝ)≤H^3:=ht.trans (ď (Ù _) (vT l hl) 3);have Hw:((P.filter fun p=>¬R p l).card:ℝ)≤(P.card:ℝ):=by exact_mod_cast ã (ĭ (fun p=>¬R p l) P)
  exact qw T6 Hw (Ù _) (ϯ hH 3)
 calc((ń R P L).card:ℝ)=∑l∈L,((Ň (P.filter fun p=>R p l)).card:ℝ)*((P.filter fun p=>¬R p l).card:ℝ):=by simp only[ll,bo,Ŏ]
 _≤∑_l∈L,H^3*(P.card:ℝ):=Ô Jz
 _=(L.card:ℝ)*H^3*(P.card:ℝ):=by simp only[ė,ĥ];ring
end Å
namespace Å
open scoped Classical
variable{F:Type*}[ē F][É F]
theorem wO(P:Á (Ç F))(L:Á (å F)){r U:ℝ}(hr:0<r)(hU:2≤U)(iH:4096*U^7≤r)(Ke:r^2/(32*U^4)≤(P.card:ℝ))(Kd:(P.card:ℝ)≤U*r^2)(II:(L.card:ℝ)≤U*r^2)(xD:∀p∈P,r/(8*U^2)≤((L.filter fun l=>Â p l).card:ℝ))(ca:∀l∈L,r/(8*U^2)≤((P.filter fun p=>Â p l).card:ℝ))(vT:∀l∈L,((P.filter fun p=>Â p l).card:ℝ)≤16*U^3*r):∃c∈ń Â P L,r^2/(9*2^57*U^39)≤((cr Â P L c).card:ℝ):=by
 classical
  have f8:0<U:=by grind
  let d:ℝ:=r/(8*U^2);let extra:ℝ:=r^2/(256*U^4);let T0:ℝ:=r^5/(9*2^32*U^20);have hd:1≤d:=by have:=l7 hr hU iH;grind
  have FT:0≤extra:=by positivity
  have A8(x:Ç F)(hx:x∈P):extra*T0≤((ń Â (ŋ Â P L x) L).card:ℝ):=by
   let N:=ŋ Â P L x;have Vp:N⊆P:=by intro p hp;simp only[N,ŋ,Ä]at hp;grind
   have hN:r^2/(128*U^4)≤(N.card:ℝ):=(xJ hr hU iH).trans (kT P L x hx hd (xD x hx) ca);have eJ:∀p∈N,d≤((L.filter fun l=>Â p l).card:ℝ):=fun p hp=>xD p (Vp hp);have D3:0≤d*(N.card:ℝ)-2*(U*r^2):=by
    have h:=li hr hU iH hN;have Pb:0≤r^3/(2048*U^6):=by positivity
    linarith
   have bk:0≤d*(N.card:ℝ)-2*(L.card:ℝ):=by grind
   have Jx:(2/9:ℝ)*(d*(N.card:ℝ)-2*(L.card:ℝ))^3≤(L.card:ℝ)^2*∑l∈L,((Ň (N.filter fun p=>Â p l)).card:ℝ):=by convert xf Â N L d (by grind) bk using 1;grind
   have GH:d*(N.card:ℝ)-2*(U*r^2)≤d*(N.card:ℝ)-2*(L.card:ℝ):=by gcongr
   have ŭ:(2/9:ℝ)*(d*(N.card:ℝ)-2*(U*r^2))^3≤(L.card:ℝ)^2*∑l∈L,((Ň (N.filter fun p=>Â p l)).card:ℝ):=by exact(Í (ď D3 GH 3) (by grind)).trans Jx
   have hT:T0≤∑l∈L,((Ň (N.filter fun p=>Â p l)).card:ℝ):=wP hr hU iH hN (Ù _) II (χ fun _ _=>Ù _) ŭ;have Hw:∀l∈L,extra≤((N.filter fun p=>¬Â p l).card:ℝ):=by
    intro l hl;have RB:((N.filter fun p=>Â p l).card:ℝ)≤16*U^3*r:=by apply mX _ (vT l hl);gcongr
    have mK:=z4 (s:=N) (fun p=>Â p l);have Mh:((N.filter fun p=>Â p l).card:ℝ)+((N.filter fun p=>¬Â p l).card:ℝ)=(N.card:ℝ):=by exact_mod_cast mK
    have QO:=vU hr hU iH;grind
   have LN:extra*(∑l∈L,((Ň (N.filter fun p=>Â p l)).card:ℝ))≤((ń Â N L).card:ℝ):=by convert pl Â N L extra FT (by grind)using 1;grind
   exact(Í hT FT).trans LN
  let total:ℝ:=∑x∈P,((ń Â (ŋ Â P L x) L).card:ℝ);have Eh:r^9/(9*2^45*U^28)≤total:=by
   apply wN hr hU Ke (G8 extra) (G8 T0);calc(P.card:ℝ)*extra*T0=∑_x∈P,(extra*T0):=by simp only[ė,ĥ];ring
   _≤total:=Ô A8
  let C:=ń Â P L;have CZ:total=∑c∈C,((cr Â P L c).card:ℝ):=by dsimp[total,C];exact_mod_cast jW Â P L
  have hC:C.Nonempty:=by
   by_contra h;have NS:C=∅:=gg.mp h;rw[NS]at CZ;simp only[Dm]at CZ;have BZ:0<r^9/(9*2^45*U^28):=by positivity
   grind
  obtain⟨c,hc,FM⟩:=xa C (fun c=>((cr Â P L c).card:ℝ)) hC;refine⟨c,hc,?_⟩;apply uG hr hU Eh;·exact(pk Â P L (16*U^3*r) (by positivity) (by intro l hl;convert vT l hl using 1;congr)).trans (sK hr hU (Ù _) II (Ù _) Kd)
  ·simp
  ·rw[CZ];calc(∑c'∈C,((cr Â P L c').card:ℝ))≤∑Wd∈C,((cr Â P L c).card:ℝ):=Ô fun c' Sk=>FM c' Sk
   _=(C.card:ℝ)*((cr Â P L c).card:ℝ):=by simp
end Å
namespace Å
variable{F:Type*}[ē F][É F]
theorem sB(T:ð F)(L:Á (å F))(p:Ç F):ϻ (L.image T.lines) (T.points p)=(ϻ L p).image T.lines:=by
 ext l;constructor;·intro hl;obtain⟨hl,hp⟩:=Ä.mp hl;obtain⟨m,hm,rfl⟩:=Ø.mp hl;exact Ø.mpr ⟨m,Ä.mpr ⟨hm,(T.ah p m).mp hp⟩,rfl⟩
 ·intro hl;obtain⟨m,hm,rfl⟩:=Ø.mp hl;obtain⟨hm,hp⟩:=Ä.mp hm;exact Ä.mpr ⟨ş T.lines hm,(T.ah p m).mpr hp⟩
theorem bc(T:ð F)(L:Á (å F))(p:Ç F):(ϻ (L.image T.lines) (T.points p)).card=(ϻ L p).card:=by rw[sB];exact Đ _ T.lines.injective
theorem wI(T:ð F)(L:Á (å F))(p w:Ç F)(z:Ë F)(hw:T.points w=ó z)(AL:∃l∈L,Â p l∧Â w l):iW (L.image T.lines) (T.points p) z:=by obtain⟨l,hl,hp,Rw⟩:=AL;refine⟨T.lines l,ş T.lines hl,(T.ah p l).mpr hp,?_⟩;rw[←hw];exact(T.ah w l).mpr Rw
theorem en(T:ð F)(W:Á (Ç F))(L:Á (å F))(p:Ç F)(AL:∀w∈W,∃l∈L,Â p l∧Â w l)(z:Ë F)(hz:z∈ō T W):iW (L.image T.lines) (T.points p) z:=by obtain⟨w,hw,Vb⟩:=(m8 T W z).mp hz;exact wI T L p w z Vb (AL w (FZ T W hw))
theorem As(P W:Á (Ç F))(L:Á (å F))(T:ð F)(p1 p2 p3 p4:Ç F)(H:ℝ)(NI:W⊆P)(vT:∀l:å F,((P.filter (fun p=>Â p l)).card:ℝ)≤H)(eJ:∀p∈P,((ϻ L p).card:ℝ)≤H)(Mi:p1∈P)(Nc:p2∈P)(RN:p3∈P)(RM:p4∈P)(Q9:T.points p1=ä (some 0))(Q8:T.points p2=ä none)(Q7:T.points p3=ä (some 1))(Q6:T.points p4=ó (0,0))(tG:∀w∈W,(∃l∈L,Â p1 l∧Â w l)∧(∃l∈L,Â p2 l∧Â w l)∧(∃l∈L,Â p3 l∧Â w l)∧(∃l∈L,Â p4 l∧Â w l)):(W.card:ℝ)-3*H≤(ō T W).card∧(∀z∈ō T W,z.1≠0∧z.2≠0)∧(((ō T W).image Ϧ).card:ℝ)≤H∧(((ō T W).image dK).card:ℝ)≤H∧(((ō T W).image (fun z=>z.1-z.2)).card:ℝ)≤H∧(((ō T W).image (fun z=>z.1/z.2)).card:ℝ)≤H:=by
 have Uw(z:Ë F)(hz:z∈ō T W):iW (L.image T.lines) (ä (some 0)) z:=by simpa only[Q9]using en T W L p1 (fun w hw=>(tG w hw).1) z hz
 have Uv(z:Ë F)(hz:z∈ō T W):iW (L.image T.lines) (ä none) z:=by simpa only[Q8]using en T W L p2 (fun w hw=>(tG w hw).2.1) z hz
 have Uu(z:Ë F)(hz:z∈ō T W):iW (L.image T.lines) (ä (some 1)) z:=by simpa only[Q7]using en T W L p3 (fun w hw=>(tG w hw).2.2.1) z hz
 have Ut(z:Ë F)(hz:z∈ō T W):iW (L.image T.lines) (ó (0,0)) z:=by simpa only[Q6]using en T W L p4 (fun w hw=>(tG w hw).2.2.2) z hz
 have hb:=nq (ō T W) (L.image T.lines) (fun z hz=>na T W hz) (fun z hz=>⟨Uv z hz,Uw z hz,Uu z hz,Ut z hz⟩);have PL:((ϻ (L.image T.lines) (ä (some 0))).card:ℝ)≤H:=by rw[←Q9,bc];exact eJ p1 Mi
 have Ny:((ϻ (L.image T.lines) (ä none)).card:ℝ)≤H:=by rw[←Q8,bc];exact eJ p2 Nc
 have PK:((ϻ (L.image T.lines) (ä (some 1))).card:ℝ)≤H:=by rw[←Q7,bc];exact eJ p3 RN
 have UP:((ϻ (L.image T.lines) (ó (0,0))).card:ℝ)≤H:=by rw[←Q6,bc];exact eJ p4 RM
 refine⟨t2 P W T H NI vT,(fun z hz=>na T W hz),?_,?_,?_,?_⟩;·exact(show(((ō T W).image Ϧ).card:ℝ)≤((ϻ (L.image T.lines) (ä none)).card:ℝ)by exact_mod_cast hb.1).trans Ny
 ·exact(show(((ō T W).image dK).card:ℝ)≤((ϻ (L.image T.lines) (ä (some 0))).card:ℝ)by exact_mod_cast hb.2.1).trans PL
 ·exact(show(((ō T W).image (fun z=>z.1-z.2)).card:ℝ)≤((ϻ (L.image T.lines) (ä (some 1))).card:ℝ)by exact_mod_cast hb.2.2.1).trans PK
 ·exact(show(((ō T W).image (fun z=>z.1/z.2)).card:ℝ)≤((ϻ (L.image T.lines) (ó (0,0))).card:ℝ)by exact_mod_cast hb.2.2.2).trans UP
end Å
namespace Å
variable{α β:Type*}[É α][É β]
def b1(A:Á α)(G:Á (α×β))(b:β):Á α:=A.filter fun a=>(a,b)∈G
def ģ(B:Á β)(G:Á (α×β))(a a':α):Á β:=B.filter fun b=>(a,b)∈G∧(a',b)∈G
def dD(A:Á α)(B:Á β)(G:Á (α×β))(a a':α):Á (Σ_:α,β×β):=A.sigma fun Kp=>ģ B G a Kp×ˢģ B G Kp a'
@[simp]theorem KB(A:Á α)(G:Á (α×β))(a:α)(b:β):a∈b1 A G b↔a∈A∧(a,b)∈G:=by simp only[b1,Ä]
@[simp]theorem Am(B:Á β)(G:Á (α×β))(a a':α)(b:β):b∈ģ B G a a'↔b∈B∧(a,b)∈G∧(a',b)∈G:=by simp only[ģ,Ä]
@[simp]theorem KC(A:Á α)(B:Á β)(G:Á (α×β))(a a':α)(w:Σ_:α,β×β):w∈dD A B G a a'↔w.1∈A∧w.2.1∈ģ B G a w.1∧w.2.2∈ģ B G w.1 a':=by simp only[dD,ii,İ]
theorem p5(A:Á α)(G:Á (α×β))(b:β):b1 A G b⊆A:=ĭ _ _
theorem zB(B:Á β)(G:Á (α×β))(a a':α):ģ B G a a'=ģ B G a' a:=by ext b;simp only[Am,LY]
theorem Et(A:Á α)(B:Á β)(G:Á (α×β))(a a':α):(dD A B G a a').card=∑Kp∈A,(ģ B G a Kp).card*(ģ B G Kp a').card:=by simp only[dD,I1,bY]
theorem sT(A:Á α)(B:Á β)(G:Á (α×β))(hG:G⊆A×ˢB):G.card=∑b∈B,(b1 A G b).card:=by
 have cY:(A×ˢB).filter (fun e=>e∈G)=G:=by ext e;simp only[Ä];exact⟨fun h=>h.2,fun h=>⟨hG h,h⟩⟩
 calc G.card=((A×ˢB).filter (fun e=>e∈G)).card:=ô ro cY.symm
 _=∑b∈B,(b1 A G b).card:=by simp only[b1,ni,Finset.sum_product_right]
open scoped Classical
def cd(A:Á α)(B:Á β)(G:Á (α×β))(t:ℝ):Á (α×α):=(A×ˢA).filter fun p=>((ģ B G p.1 p.2).card:ℝ)<t
def Ϙ(A:Á α)(B:Á β)(G:Á (α×β))(t:ℝ)(a:α):Á α:=A.filter fun a'=>((ģ B G a a').card:ℝ)<t
def kn(A:Á α)(B:Á β)(G:Á (α×β))(t:ℝ)(b:β):Á (α×α):=(cd A B G t).filter fun p=>(p.1,b)∈G∧(p.2,b)∈G
@[simp]theorem KR(A:Á α)(B:Á β)(G:Á (α×β))(t:ℝ)(p:α×α):p∈cd A B G t↔(p.1∈A∧p.2∈A)∧((ģ B G p.1 p.2).card:ℝ)<t:=by simp only[cd,Ä,İ]
@[simp]theorem I4(A:Á α)(B:Á β)(G:Á (α×β))(t:ℝ)(a a':α):a'∈Ϙ A B G t a↔a'∈A∧((ģ B G a a').card:ℝ)<t:=by simp only[Ϙ,Ä]
theorem oN(A:Á α)(B:Á β)(G:Á (α×β))(t:ℝ):(cd A B G t).card=∑a∈A,(Ϙ A B G t a).card:=by simp only[cd,Ϙ,ni,By]
theorem oW(A:Á α)(B:Á β)(G:Á (α×β))(t:ℝ):(∑b∈B,(kn A B G t b).card)=∑p∈cd A B G t,(ģ B G p.1 p.2).card:=by simp only[kn,ģ,ni];exact Ĵ
theorem p9(A:Á α)(B:Á β)(G:Á (α×β))(t:ℝ)(b:β):kn A B G t b=cd (b1 A G b) B G t:=by ext p;simp only[kn,cd,b1,Ä,İ];simp only[Jc,IP,LY]
end Å
namespace Å
variable{α β:Type*}[É α][É β]
theorem uR(A:Á α)(B:Á β)(G:Á (α×β))(hG:G⊆A×ˢB){n V:ℝ}(hn:0<n)(hV:2≤V)(hA:(A.card:ℝ)≤V*n)(hB:(B.card:ℝ)≤V*n)(hE:n^2/V≤(G.card:ℝ)):∃b∈B,n/(2*V^2)≤((b1 A G b).card:ℝ)∧((cd (b1 A G b) B G (n/(512*V^8))).card:ℝ)≤((b1 A G b).card:ℝ)^2/16:=by
 classical
  have zp:0<V:=by linarith
  have IH:V≠0:=ef zp;have U9:0<V*n:=bm zp hn;let c:ℝ:=n/(2*V^2);let t:ℝ:=n/(512*V^8);let U:ℝ:=n^2/(256*V^4);let d:β→ℝ:=fun b=>((b1 A G b).card:ℝ);let H:Á β:=B.filter fun b=>c≤d b;let L:Á β:=B.filter fun b=>¬c≤d b;have hc:0<c:=by dsimp[c];positivity
  have ht:0≤t:=by dsimp[t];positivity
  have hU:0≤U:=by dsimp[U];positivity
  have Jw:n^2/V=2*((V*n)*c):=by dsimp[c];field_simp[IH]
  have Sm:(V*n)^2*t=c*U:=by dsimp[c,t,U];field_simp[IH];ring
  have mJ:64*U=c^2:=by dsimp[c,U];field_simp[IH];ring
  have A'(b:β):d b≤V*n:=by exact(show((b1 A G b).card:ℝ)≤(A.card:ℝ)from ś.mpr (ã (p5 A G b))).trans hA
  have Hr:(G.card:ℝ)=∑b∈B,d b:=by simpa only[d,bo]using ô (fun k:ℕ=>(k:ℝ)) (sT A B G hG)
  have tA:(∑b∈H,d b)+(∑b∈L,d b)=∑b∈B,d b:=by exact eF B (fun b=>c≤d b) d
  have Eb:(∑b∈H,d b)≤(H.card:ℝ)*(V*n):=by simpa only[ĥ]using wb H d (V*n) (fun b _=>A' b)
  have Gz:(∑b∈L,d b)≤(V*n)*c:=by
   calc(∑b∈L,d b)≤(L.card:ℝ)*c:=by simpa only[ĥ]using wb L d c (fun b hb=>(a4 (Ä.mp hb).2).le)
   _≤(B.card:ℝ)*c:=Î (ś.mpr (ã (ĭ _ _))) hc.le
   _≤(V*n)*c:=Î hB hc.le
  have kp:n^2/V≤(H.card:ℝ)*(V*n)+(V*n)*c:=by
   calc n^2/V≤(G.card:ℝ):=hE
   _=(∑b∈H,d b)+(∑b∈L,d b):=Hr.trans tA.symm
   _≤(H.card:ℝ)*(V*n)+(V*n)*c:=Ž Eb Gz
  have Kj:c≤(H.card:ℝ):=by apply(kI U9).mp;nlinarith only[kp,Jw]
  have hH:H.Nonempty:=eB.mp (ϐ.mp (hc.trans_le Kj));have J':((cd A B G t).card:ℝ)≤(A.card:ℝ)^2:=by
   have CV:(cd A B G t).card≤A.card*A.card:=by
    calc(cd A B G t).card≤(A×ˢA).card:=ã (ĭ _ _)
    _=A.card*A.card:=bY A A
   exact_mod_cast(show(cd A B G t).card≤A.card^2 by simpa only[gE]using CV)
  have ŭ:(∑b∈B,((kn A B G t b).card:ℝ))=∑p∈cd A B G t,((ģ B G p.1 p.2).card:ℝ):=by simpa only[bo]using ô (fun k:ℕ=>(k:ℝ)) (oW A B G t)
  have pa:(∑b∈B,((kn A B G t b).card:ℝ))≤c*U:=by
   calc(∑b∈B,((kn A B G t b).card:ℝ))=∑p∈cd A B G t,((ģ B G p.1 p.2).card:ℝ):=ŭ
   _≤((cd A B G t).card:ℝ)*t:=by simpa only[ĥ]using wb (cd A B G t) (fun p=>((ģ B G p.1 p.2).card:ℝ)) t (fun p hp=>(Ä.mp hp).2.le)
   _≤(A.card:ℝ)^2*t:=Î J' ht
   _≤(V*n)^2*t:=Î (ď (Ù _) hA 2) ht
   _=c*U:=Sm
  have ņ:(∑b∈H,((kn A B G t b).card:ℝ))≤(H.card:ℝ)*U:=by
   calc(∑b∈H,((kn A B G t b).card:ℝ))≤∑b∈B,((kn A B G t b).card:ℝ):=Ř (ĭ _ _) (fun b _ _=>Ù _)
   _≤c*U:=pa
   _≤(H.card:ℝ)*U:=Î Kj hU
  obtain⟨b,hb,A8⟩:=EL (s:=H) (f:=fun b=>((kn A B G t b).card:ℝ)) (g:=fun _=>U) hH (by simpa only[ė,ĥ]using ņ);have UX:b∈B:=(Ä.mp hb).1;have Ti:c≤d b:=(Ä.mp hb).2;have FE:c^2≤(d b)^2:=ď hc.le Ti 2;have Ţ:U≤(d b)^2/16:=by nlinarith only[mJ,FE,ť (d b)]
  refine⟨b,UX,Ti,?_⟩;change((cd (b1 A G b) B G t).card:ℝ)≤(d b)^2/16;rw[←p9 A B G t b];exact A8.trans Ţ
theorem q9(jC A:Á α)(B:Á β)(G:Á (α×β))(Qk:jC⊆A)(t:ℝ)(ht:0≤t)(hm:0<(jC.card:ℝ))(pa:((cd jC B G t).card:ℝ)≤(jC.card:ℝ)^2/16):∃S:Á α,S⊆jC∧3*(jC.card:ℝ)/4≤(S.card:ℝ)∧∀a∈S,∀a'∈S,(jC.card:ℝ)/2*t^2≤((dD A B G a a').card:ℝ):=by
 classical
  let m:ℝ:=jC.card;let R:Á α:=jC.filter fun a=>m/4<((Ϙ jC B G t a).card:ℝ);let S:Á α:=jC\R;have Mw:R⊆jC:=ĭ _ _;have kp:(∑a∈jC,((Ϙ jC B G t a).card:ℝ))=((cd jC B G t).card:ℝ):=by rw[←bo,←oN]
  have LI:(R.card:ℝ)*(m/4)≤∑a∈R,((Ϙ jC B G t a).card:ℝ):=by simpa only[ĥ]using(wc R (fun a=>((Ϙ jC B G t a).card:ℝ)) (m/4) (fun a ha=>LW (Ä.mp ha).2))
  have LG:(∑a∈R,((Ϙ jC B G t a).card:ℝ))≤((cd jC B G t).card:ℝ):=by
   calc _≤∑a∈jC,((Ϙ jC B G t a).card:ℝ):=Ř Mw (fun a _ _=>Ù _)
   _=_:=kp
  have De:0< m:=hm;have Kb:(R.card:ℝ)≤ m/4:=by
   have D6:0< m/4:=by positivity
   apply(kI D6).mp;have Ţ:=LI.trans (LG.trans pa);change(R.card:ℝ)*(m/4)≤ m^2/16 at Ţ;nlinarith
  have Ip:S.card+R.card=jC.card:=cz Mw;have tA:(S.card:ℝ)+(R.card:ℝ)=m:=by simpa only[cK]using ô (fun n:ℕ=>(n:ℝ)) Ip
  have Ei:3*m/4≤(S.card:ℝ):=by linarith
  have Mo(a:α)(ha:a∈S):((Ϙ jC B G t a).card:ℝ)≤ m/4:=by apply r4;intro Td;exact(Ą.mp ha).2 (Ä.mpr ⟨(Ą.mp ha).1,Td⟩)
  refine⟨S,AO,Ei,?_⟩;intro a ha a' Cr;let U:Á α:=Ϙ jC B G t a∪Ϙ jC B G t a';let C:Á α:=jC\U;have PV:U⊆jC:=by
   intro x hx;rcases Ϟ.mp hx with hx|hx;·exact(Ä.mp hx).1
   ·exact(Ä.mp hx).1
  have So:(U.card:ℝ)≤ m/2:=by
   have hu:(U.card:ℝ)≤((Ϙ jC B G t a).card:ℝ)+((Ϙ jC B G t a').card:ℝ):=by simpa only[cK]using(ś.mpr (Χ (Ϙ jC B G t a) (Ϙ jC B G t a')):(((Ϙ jC B G t a∪Ϙ jC B G t a').card:ℕ):ℝ)≤(((Ϙ jC B G t a).card+(Ϙ jC B G t a').card:ℕ):ℝ))
   linarith[Mo a ha,Mo a' Cr]
  have HL:C.card+U.card=jC.card:=cz PV;have Rb:(C.card:ℝ)+(U.card:ℝ)=m:=by simpa only[cK]using ô (fun n:ℕ=>(n:ℝ)) HL
  have fK:m/2≤(C.card:ℝ):=by linarith
  have Qh:C⊆A:=QA AO Qk;have jR(x:α)(hx:x∈C):t≤((ģ B G a x).card:ℝ)∧t≤((ģ B G x a').card:ℝ):=by
   have SZ:x∈jC:=(Ą.mp hx).1;have SY:x∉U:=(Ą.mp hx).2;constructor;·apply r4;intro Gc;exact SY (Ϟ.mpr (bz (Ä.mpr ⟨SZ,Gc⟩)))
   ·have cu:t≤((ģ B G a' x).card:ℝ):=by apply r4;intro Gc;exact SY (Ϟ.mpr (bn (Ä.mpr ⟨SZ,Gc⟩)))
    simpa only[zB B G x a']using cu
  have Hl:((dD A B G a a').card:ℝ)=∑x∈A,((ģ B G a x).card:ℝ)*((ģ B G x a').card:ℝ):=by rw[Et];simp only[bo,Ŏ]
  calc m/2*t^2≤(C.card:ℝ)*t^2:=Î fK (ť t)
  _≤∑x∈C,((ģ B G a x).card:ℝ)*((ģ B G x a').card:ℝ):=by simpa only[ĥ]using(wc C (fun x=>((ģ B G a x).card:ℝ)*((ģ B G x a').card:ℝ)) (t^2) (by intro x hx;rw[gE];exact qw (jR x hx).1 (jR x hx).2 ht (Ù _)))
  _≤∑x∈A,((ģ B G a x).card:ℝ)*((ģ B G x a').card:ℝ):=Ř Qh (fun x _ _=>ą (Ù _) (Ù _))
  _=((dD A B G a a').card:ℝ):=Hl.symm
theorem yE(A:Á α)(B:Á β)(G:Á (α×β))(hG:G⊆A×ˢB){n V:ℝ}(hn:0<n)(hV:2≤V)(hA:(A.card:ℝ)≤V*n)(hB:(B.card:ℝ)≤V*n)(hE:n^2/V≤(G.card:ℝ)):∃S:Á α,S⊆A∧3*n/(8*V^2)≤(S.card:ℝ)∧∀a∈S,∀a'∈S,n^3/(2^20*V^18)≤((dD A B G a a').card:ℝ):=by
 classical
  have zp:0<V:=by linarith
  have IH:V≠0:=ef zp;obtain⟨b,Wa,cE,pa⟩:=uR A B G hG hn hV hA hB hE;have hc:0<n/(2*V^2):=by positivity
  have hm:0<((b1 A G b).card:ℝ):=hc.trans_le cE;have ht:0≤n/(512*V^8):=by positivity
  obtain⟨S,P0,Ei,Hl⟩:=q9 (b1 A G b) A B G (p5 A G b) (n/(512*V^8)) ht hm pa;refine⟨S,P0.trans (p5 A G b),?_,?_⟩
  ·calc 3*n/(8*V^2)=3*(n/(2*V^2))/4:=by field_simp[IH];ring
   _≤3*((b1 A G b).card:ℝ)/4:=by linarith
   _≤(S.card:ℝ):=Ei
  ·intro a ha a' Cr;calc n^3/(2^20*V^18)=(n/(2*V^2))/2*(n/(512*V^8))^2:=by field_simp[IH];ring
   _≤((b1 A G b).card:ℝ)/2*(n/(512*V^8))^2:=Î (by linarith) (ť _)
   _≤((dD A B G a a').card:ℝ):=Hl a ha a' Cr
end Å
namespace Å
open scoped Pointwise
theorem e2{α β:Type*}[É α][É β](T:Á α)(D:Á β)(eval:(β×β)×(β×β)→α)(L:ℝ)(hf:∀t∈T,L≤((((D×ˢD)×ˢ(D×ˢD)).filter fun q=>eval q=t).card:ℝ)):(T.card:ℝ)*L≤(D.card:ℝ)^4:=by
 classical
  have ŭ:=Finset.card_nsmul_le_card_nsmul (R:=ℝ) (s:=T) (t:=(D×ˢD)×ˢ(D×ˢD)) (m:=L) (n:=1) (fun t q=>eval q=t) hf (by
   intro q _;have ġ:(T.bipartiteBelow (fun t q=>eval q=t) q).card≤1:=by apply Finset.card_le_one_iff.mpr;intro x y hx hy;exact(Ä.mp hx).2.symm.trans (Ä.mp hy).2
   exact_mod_cast ġ);calc(T.card:ℝ)*L≤(((D×ˢD)×ˢ(D×ˢD)).card:ℝ):=by simpa only[ĥ,kH]using ŭ
  _=(D.card:ℝ)^4:=by simp only[bY,Ŏ];ring
theorem h_{c d n V:ℝ}(hc:0≤c)(hd:0≤d)(hn:0<n)(hV:2≤V)(UO:d≤V*n)(h:c*(n^3/(2^20*V^18))≤d^4):c≤2^20*V^22*n:=by
 let _:=hc;have zp:0<V:=Ă (by norm_num) hV;have Kg:0<n^3/(2^20*V^18):=by positivity
 apply(kI Kg).mp;calc c*(n^3/(2^20*V^18))≤d^4:=h
 _≤(V*n)^4:=ď hd UO 4
 _=(2^20*V^22*n)*(n^3/(2^20*V^18)):=by field_simp[ef zp]
theorem iL{F:Type*}[É F]{A B:Á F}{G:Á (F×F)}{a a':F}{w:Σ_:F,F×F}(hw:w∈dD A B G a a'):w.1∈A∧w.2.1∈B∧w.2.2∈B∧(a,w.2.1)∈G∧(w.1,w.2.1)∈G∧(w.1,w.2.2)∈G∧(a',w.2.2)∈G:=by have h:=ii.mp hw;have hp:=İ.mp h.2;have hX:=Ä.mp hp.1;have cu:=Ä.mp hp.2;exact⟨h.1,hX.1,cu.1,hX.2.1,hX.2.2,cu.2.1,cu.2.2⟩
variable{F:Type*}[ē F][í:É F]
def ew(G:Á (F×F)):Á F:=G.image fun e=>e.1-e.2
private def kv(a a':F)(w:Σ_:F,F×F):(F×F)×(F×F):=((a-w.2.1,w.1-w.2.1),(w.1-w.2.2,a'-w.2.2))
private theorem ql(a a':F):č (kv a a'):=let _:=í;by
 intro w v h;rcases w with⟨m,HO,b₂⟩;rcases v with⟨m',c₁,c₂⟩;have CO:=ô (fun q:(F×F)×(F×F)=>q.1.1) h;have BT:=ô (fun q:(F×F)×(F×F)=>q.1.2) h;have Fx:=ô (fun q:(F×F)×(F×F)=>q.2.1) h;change a-HO=a-c₁ at CO;change m-HO=m'-c₁ at BT;change m-b₂=m'-c₂ at Fx;have GJ:HO=c₁:=by linear_combination-CO
 subst c₁;have hm:m=m':=by linear_combination BT
 subst m';have Ia:b₂=c₂:=by linear_combination-Fx
 subst c₂;rfl
theorem mO(A B:Á F)(G:Á (F×F))(S:Á F){n V:ℝ}(hn:0<n)(hV:2≤V)(hD:((ew G).card:ℝ)≤V*n)(hw:∀a∈S,∀a'∈S,n^3/(2^20*V^18)≤((dD A B G a a').card:ℝ)):((S-S).card:ℝ)≤2^20*V^22*n:=by
 classical
  apply h_ (Ù _) (Ù _) hn hV hD;apply e2 (S-S) (ew G) (fun q=>q.1.1-q.1.2+q.2.1-q.2.2);intro d hd;obtain⟨a,ha,a',Cr,rfl⟩:=aT.mp hd;have ġ:(dD A B G a a').card≤((((ew G×ˢew G)×ˢ(ew G×ˢew G)).filter fun q=>q.1.1-q.1.2+q.2.1-q.2.2=a-a').card):=by
   apply ŀ (kv a a')
   ·intro w OL;obtain⟨_,_,_,CO,BT,Fx,MP⟩:=iL OL;apply Ä.mpr;constructor
    ·apply İ.mpr;constructor;·apply İ.mpr;exact⟨Ø.mpr ⟨(a,w.2.1),CO,rfl⟩,Ø.mpr ⟨(w.1,w.2.1),BT,rfl⟩⟩
     ·apply İ.mpr;exact⟨Ø.mpr ⟨(w.1,w.2.2),Fx,rfl⟩,Ø.mpr ⟨(a',w.2.2),MP,rfl⟩⟩
    ·dsimp[kv];ring
   ·exact(ql a a').injOn
  exact(hw a ha a' Cr).trans (by exact_mod_cast ġ)
end Å
namespace Å
open scoped Pointwise
variable{F:Type*}[ē F][í:É F]
def aV(G:Á (F×F)):Á F:=G.image (fun e=>e.1/e.2)
theorem fx{G:Á (F×F)}{a b:F}(h:(a,b)∈G):a/b∈aV G:=Ø.mpr ⟨(a,b),h,rfl⟩
def du(a a':F)(w:Σ_:F,F×F):(F×F)×(F×F):=((a/w.2.1,w.1/w.2.1),(w.1/w.2.2,a'/w.2.2))
def kS(q:(F×F)×(F×F)):F:=q.1.1*q.2.1/(q.1.2*q.2.2)
theorem oR{a a':F}{w v:Σ_:F,F×F}(ha:a≠0)(hm:w.1≠0)(hb:w.2.1≠0)(h:du a a' w=du a a' v):w=v:=let _:=í;by
 rcases w with⟨m,HO,b₂⟩;rcases v with⟨n,c₁,c₂⟩;have CO:a/HO=a/c₁:=ô (fun q:(F×F)×(F×F)=>q.1.1) h;have GJ:HO=c₁:=by simpa only[aJ,C_ ha,inv_inj]using CO
 have BT:m/HO=n/c₁:=ô (fun q:(F×F)×(F×F)=>q.1.2) h;rw[←GJ]at BT;have QN:m=n:=(IN hb).mp BT;have Fx:m/b₂=n/c₂:=ô (fun q:(F×F)×(F×F)=>q.2.1) h;rw[←QN]at Fx;have Ia:b₂=c₂:=by simpa only[aJ,C_ hm,inv_inj]using Fx
 cases QN;cases GJ;cases Ia;rfl
theorem wr{a a':F}{w:Σ_:F,F×F}(hm:w.1≠0)(GJ:w.2.1≠0)(Ia:w.2.2≠0):kS (du a a' w)=a/a':=let _:=í;by unfold kS du;rw[mul_div_mul_comm,w_ GJ,w_ Ia,div_mul_div_cancel₀ hm]
theorem xb{A B:Á F}{G:Á (F×F)}{a a':F}{w:Σ_:F,F×F}(hw:w∈dD A B G a a'):du a a' w∈(aV G×ˢaV G)×ˢ(aV G×ˢaV G):=by obtain⟨_,_,_,CO,BT,Fx,MP⟩:=iL hw;exact İ.mpr ⟨İ.mpr ⟨fx CO,fx BT⟩,İ.mpr ⟨fx Fx,fx MP⟩⟩
theorem n6(A B:Á F)(G:Á (F×F))(S:Á F)(hS:S⊆A)(I':∀a∈A,a≠0)(NW:∀b∈B,b≠0){n V:ℝ}(hn:0<n)(hV:2≤V)(hD:((aV G).card:ℝ)≤V*n)(hw:∀a∈S,∀a'∈S,n^3/(2^20*V^18)≤((dD A B G a a').card:ℝ)):((S/S).card:ℝ)≤2^20*V^22*n:=by
 have ŭ:((S/S).card:ℝ)*(n^3/(2^20*V^18))≤((aV G).card:ℝ)^4:=by
  apply e2 (S/S) (aV G) kS (n^3/(2^20*V^18));intro t ht;obtain⟨a,ha,a',Cr,rfl⟩:=KN.mp ht;have hc:(dD A B G a a').card≤(((aV G×ˢaV G)×ˢ(aV G×ˢaV G)).filter (fun q=>kS q=a/a')).card:=by
   refine ŀ (du a a') ?_ ?_;·intro w KV;have CP:=iL KV;exact Ä.mpr ⟨xb KV,wr (I' _ CP.1) (NW _ CP.2.1) (NW _ CP.2.2.1)⟩
   ·intro w KV v _ dr;have CP:=iL KV;exact oR (I' _ (hS ha)) (I' _ CP.1) (NW _ CP.2.1) dr
  exact(hw a ha a' Cr).trans (ś.mpr hc)
 exact h_ (Ù _) (Ù _) hn hV hD ŭ
theorem gO(A B:Á F)(G:Á (F×F))(hG:G⊆A×ˢB)(I':∀a∈A,a≠0)(NW:∀b∈B,b≠0){n V:ℝ}(hn:0<n)(hV:2≤V)(hA:(A.card:ℝ)≤V*n)(hB:(B.card:ℝ)≤V*n)(hE:n^2/V≤(G.card:ℝ))(hD:((ew G).card:ℝ)≤V*n)(hQ:((aV G).card:ℝ)≤V*n):∃S:Á F,S⊆A∧3*n/(8*V^2)≤(S.card:ℝ)∧(S.card:ℝ)≤V*n∧((S-S).card:ℝ)≤2^20*V^22*n∧((S/S).card:ℝ)≤2^20*V^22*n:=by obtain⟨S,hS,Ei,hw⟩:=yE A B G hG hn hV hA hB hE;exact⟨S,hS,Ei,(ś.mpr (ã hS)).trans hA,mO A B G S hn hV hD hw,n6 A B G S hS I' NW hn hV hQ hw⟩
end Å
namespace Å
open Filter Topology
def Ċ:ℝ:=1/10000000000
def fQ:ℝ:=1/(9*2^57)
def Ŧ:ℝ:=9*2^58
def bH(q:ℝ):ℝ:=q^Ċ
def ŵ(U:ℝ):ℝ:=Ŧ*U^39
def Υ(V:ℝ):ℝ:=2^23*V^24
@[simp]theorem dw:0<Ċ:=by norm_num[Ċ]
theorem m3:Ċ<1/10:=by norm_num[Ċ]
theorem iJ:0<Ŧ:=by norm_num[Ŧ]
theorem zr{U:ℝ}(hU:0<U):0<ŵ U:=bm iJ (gF hU _)
theorem Bd{V:ℝ}(hV:0<V):0<Υ V:=bm (by norm_num) (gF hV _)
theorem yi(A U:ℝ)(a b c:ℕ):A*U^a*(ŵ U)^b*(Υ (ŵ U))^c=(A*Ŧ^b*(2^23*Ŧ^24)^c)*U^(a+39*b+936*c):=by simp only[ŵ,Υ,w9,pow_add,Dj];rw[show(936:ℕ)=39*24 from rfl,Dj];ring
theorem ib(A:ℝ)(m:ℕ)(hm:Ċ*m<1/2):∀ᶠq:ℝ in ϖ,A*bH q^m<î q:=by
 have wG:0<(1/2:ℝ)-Ċ*m:=Od.mpr hm;have Pu:=(qv wG).eventually_gt_atTop A;filter_upwards[Dz (0:ℝ),Pu]with q hq Ţ;have ly:0<q^(Ċ*m):=bD hq _;have q2:=jE Ţ ly;have G3:q^((1/2:ℝ)-Ċ*m)*q^(Ċ*m)=î q:=by rw[←fq hq,xZ,Kv]
 rw[G3]at q2;simpa only[bH,HS hq.le]using q2
theorem π(A:ℝ)(a b c:ℕ)(Sy:Ċ*(a+39*b+936*c:ℕ)<1/2):∀ᶠq:ℝ in ϖ,A*bH q^a*(ŵ (bH q))^b*(Υ (ŵ (bH q)))^c<î q:=by have h:=ib (A*Ŧ^b*(2^23*Ŧ^24)^c) (a+39*b+936*c) Sy;filter_upwards[h]with q hq;simpa only[yi]using hq
def vg(q:ℝ):Prop:=let U:=bH q;let V:=ŵ U;let K:=Υ V;0<q∧2≤U∧16*U^2≤î q∧4096*U^7≤î q∧(96/fQ)*U^42≤î q∧32*V^2*K^127942<3*î q∧4096*V^6*K^3<27*î q∧2*K^527*V≤î q
theorem xP:∀ᶠq:ℝ in ϖ,vg q:=by
 have hU:=(qv dw).eventually_ge_atTop 2;have h2:=π 16 2 0 0 (by norm_num[Ċ]);have h7:=π 4096 7 0 0 (by norm_num[Ċ]);have VJ:=π (96/fQ) 42 0 0 (by norm_num[Ċ]);have eI:=π (32/3) 0 2 127942 (by norm_num[Ċ]);have a6:=π (4096/27) 0 6 3 (by norm_num[Ċ]);have qa:=π 2 0 1 527 (by norm_num[Ċ]);filter_upwards[Dz (0:ℝ),hU,h2,h7,VJ,eI,a6,qa]with q hq hu Tv Tu Qn hf hs ht;simp only[SH,E3,kH]at Tv Tu Qn hf hs ht;refine⟨hq,hu,Tv.le,Tu.le,Qn.le,?_,?_,?_⟩;·nlinarith only[hf]
 ·nlinarith only[hs]
 ·have dr:2*Υ (ŵ (bH q))^527*ŵ (bH q)=2*ŵ (bH q)*Υ (ŵ (bH q))^527:=by ring
  rw[dr];exact ht.le
theorem je:∃Q:ℕ,∀q:ℕ,Q≤q→vg (q:ℝ):=by have h:∀ᶠq:ℕ in ϖ,vg (q:ℝ):=(Ϣ (R:=ℝ)).eventually xP;exact cM.mp h
def Ϡ:ℕ:=Classical.choose je
theorem vM{q:ℕ}(hq:Ϡ≤q):vg (q:ℝ):=ı je q hq
end Å
namespace Å
theorem ve{U:ℝ}(hU:2≤U):2≤ŵ U∧16*U^3≤ŵ U:=by
 have To:1≤U:=mX (by norm_num) hU;have Q5:0≤U:=mX (by norm_num) hU;have hC:16≤Ŧ:=by norm_num[Ŧ]
 have ly:1≤U^39:=IM To;constructor
 ·calc 2≤Ŧ:=mX (by norm_num) hC
  _≤Ŧ*U^39:=Kt iJ.le ly
  _=ŵ U:=rfl
 ·calc 16*U^3≤Ŧ*U^3:=Î hC (ϯ Q5 _)
  _≤Ŧ*U^39:=Í (cx To (by decide)) iJ.le
  _=ŵ U:=rfl
theorem yg{V:ℝ}(hV:2≤V):2≤Υ V:=by
 have U_:1≤V:=mX (by norm_num) hV;calc 2≤(2:ℝ)^23:=by norm_num
 _≤2^23*V^24:=Kt (by norm_num) (IM U_)
 _=Υ V:=rfl
theorem xp(r U w g:ℝ)(hr:0<r)(hU:2≤U)(hW:r^2/(9*2^57*U^39)≤w)(hG:w-3*(16*U^3*r)≤g)(BX:(96/fQ)*U^42≤r):r^2/ŵ U≤g:=by
 have f8:0<U:=Ă (by norm_num) hU;have zp:=zr f8;have JR:3*(16*U^3*r)≤r^2/ŵ U:=by
  apply(bX zp).mpr;calc 3*(16*U^3*r)*ŵ U=((96/fQ)*U^42)*r:=by norm_num[ŵ,Ŧ,fQ];ring
  _≤r*r:=Î BX hr.le
  _=r^2:=(gE r).symm
 have Jw:2*(r^2/ŵ U)≤w:=by convert hW using 1;dsimp[ŵ,Ŧ];field_simp[ef f8]
 linarith
theorem wS(r V s:ℝ)(hr:0≤r)(hV:0<V)(FN:3*r/(8*V^2)≤ s):2^20*V^22*r≤Υ V*s:=by
 have hB:0≤(2:ℝ)^20*V^22*r:=by positivity
 calc 2^20*V^22*r≤3*(2^20*V^22*r):=by linarith
 _=Υ V*(3*r/(8*V^2)):=by dsimp[Υ];field_simp[ef hV];norm_num;ring
 _≤Υ V*s:=Í FN (Bd hV).le
end Å
namespace Å.t7
open scoped Pointwise
variable{F:Type*}[V0 F][É F]
theorem F2(A B:Á F)(hB:B.Nonempty){K:ℝ}(hK:((A+B).card:ℝ)≤K*(B.card:ℝ)):∃T⊆A,(T.card:ℝ)≤K∧A⊆T+(B-B):=by exact Finset.ruzsa_covering_add hB hK
end Å.t7
section
open scoped Pointwise
namespace Å
variable{F:Type*}[V0 F][É F]
theorem EZ(X Y:Á F):(X-Y).card=(Y-X).card:=by
 calc(X-Y).card=(-(X-Y)).card:=(DN _).symm
 _=(Y-X).card:=by rw[VS]
theorem Cu(X Y Z:Á F):(X-Y).card*Z.card≤(X-Z).card*(Z-Y).card:=by simpa only[EZ Y Z]using Finset.ruzsa_triangle_inequality_sub_sub_sub X Z Y
theorem Cd(X Y:Á F)(hY:Y.Nonempty){M:ℝ}(hM:((X-Y).card:ℝ)≤M*Y.card):∃T⊆X,(T.card:ℝ)≤M∧X⊆T+(Y-Y):=by obtain⟨T,Vc,hT,Ū⟩:=t7.F2 X (-Y) hY.neg (by simpa only[DN,r3]using hM);exact⟨T,Vc,hT,by simpa only[neg_sub_neg]using Ū⟩
theorem go(Y:Á F)(hY:Y.Nonempty){M:ℝ}(hM:((Y-Y).card:ℝ)≤M*Y.card)(u v:ℕ):((u•Y-v•Y).card:ℝ)≤M^(u+v)*Y.card:=by
 have Vq:=Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub (A:=Y) hY Y u v;have Sv:((u•Y-v•Y).card:ℚ)≤(((Y-Y).card:ℚ)/Y.card)^(u+v)*Y.card:=by exact_mod_cast Vq
 have P4:((u•Y-v•Y).card:ℝ)≤(((Y-Y).card:ℝ)/Y.card)^(u+v)*Y.card:=by have J_:=(Rat.cast_le (K:=ℝ)).2 Sv;simpa only[Rat.cast_natCast,Rat.cast_mul,Rat.cast_pow,Rat.cast_div]using J_
 have hy:(0:ℝ)<Y.card:=ϐ.mpr hY.card_pos;have hr:((Y-Y).card:ℝ)/Y.card≤M:=(ϓ hy).2 hM;exact P4.trans (Î (ď (c5 (Ù _) hy.le) hr (u+v)) (Ù _))
end Å
end
namespace Å
variable{ι α:Type*}[oh:É ι][É α]
private theorem lQ(A U:Á α)(VG:A⊆U):(∑x∈U,if x∈A then(1:ℝ)else 0)=(A.card:ℝ):=by
 have cY:U.filter (fun x=>x∈A)=A:=by apply Finset.ext;intro x;simp only[Ä];exact⟨fun hx=>hx.2,fun hx=>⟨VG hx,hx⟩⟩
 rw[qD,cY]
private theorem vo(I:Á ι)(T:ι→Á α)(U:Á α)(LF:∀i∈I,T i⊆U):(∑x∈U,∑i∈I,if x∈T i then(1:ℝ)else 0)=∑i∈I,((T i).card:ℝ):=let _:=oh;by rw[Ĵ];apply ç rfl;intro i hi;exact lQ (T i) U (LF i hi)
private theorem so(I:Á ι)(T:ι→Á α)(U:Á α)(LF:∀i∈I,T i⊆U):(∑x∈U,(∑i∈I,if x∈T i then(1:ℝ)else 0)^2)=∑i∈I,∑j∈I,((T i∩T j).card:ℝ):=let _:=oh;by
 calc(∑x∈U,(∑i∈I,if x∈T i then(1:ℝ)else 0)^2)=∑x∈U,∑i∈I,∑j∈I,(if x∈T i then(1:ℝ)else 0)*(if x∈T j then(1:ℝ)else 0):=by apply ç rfl;intro x hx;rw[gE,Bz]
 _=∑i∈I,∑j∈I,∑x∈U,(if x∈T i then(1:ℝ)else 0)*(if x∈T j then(1:ℝ)else 0):=by rw[Ĵ];apply ç rfl;intro i hi;exact Ĵ
 _=∑i∈I,∑j∈I,((T i∩T j).card:ℝ):=by
  apply ç rfl;intro i hi;apply ç rfl;intro j hj;calc(∑x∈U,(if x∈T i then(1:ℝ)else 0)*(if x∈T j then(1:ℝ)else 0))=∑x∈U,if x∈T i∩T j then(1:ℝ)else 0:=by apply ç rfl;intro x hx;by_cases L9:x∈T i<;>by_cases Rs:x∈T j<;>simp[Þ,L9,Rs]
  _=((T i∩T j).card:ℝ):=by apply lQ;intro x hx;exact LF i hi (Þ.mp hx).1
private theorem zg{β:Type*}(U:Á β)(r:β→ℝ)(s K R:ℝ)(hs:0<s)(hK:0<K)(Gy:(∑x∈U,r x)=s^2)(DF:(∑x∈U,r x^2)=R)(hU:(U.card:ℝ)≤K*s):s^3/K≤R:=by
 have hR:0≤R:=by rw[←DF];exact χ (fun x _=>ť (r x))
 have UR:(s^2)^2≤(U.card:ℝ)*R:=by have h:=qC U (fun _=>(1:ℝ)) r;simpa only[jn,one_pow,ė,ĥ,kH,Gy,DF]using h
 have zW:(s^2)^2≤(K*s)*R:=UR.trans (Î hU hR);apply(ϓ hK).2;refine KF (a:=s) ?_ hs;calc s*s^3=(s^2)^2:=by ring
 _≤(K*s)*R:=zW
 _=s*(R*K):=by ring
private theorem AX(I:Á ι)(f:ι→ℝ)(n a:ℝ)(hn:0<n)(ha:0≤a)(ġ:(I.card:ℝ)=n)(vO:∀i∈I,f i≤n)(qc:2*n*a≤∑i∈I,f i):a≤((I.filter fun i=>a≤f i).card:ℝ):=let _:=oh;by
 classical
  have Ţ:(∑i∈I,f i)≤((I.filter fun i=>a≤f i).card:ℝ)*n+n*a:=by
   calc
   (∑i∈I,f i)≤∑i∈I,((if a≤f i then n else 0)+a):=by
    apply Ô;intro i hi;by_cases h:a≤f i;·rw[v9 h];exact(vO i hi).trans (Ku ha)
    ·rw[gu h,E2];exact(a4 h).le
   _=((I.filter fun i=>a≤f i).card:ℝ)*n+n*a:=by simp only[Ĥ,←bf,ė,ĥ,ġ]
  refine KF (a:=n) ?_ hn;nlinarith only[qc,Ţ]
theorem rS(I:Á ι)(T:ι→Á α)(U:Á α)(s:ℕ)(K:ℝ)(hI:I.card=s)(r_:I.Nonempty)(hT:∀i∈I,(T i).card=s)(LF:∀i∈I,T i⊆U)(hU:(U.card:ℝ)≤K*s)(hK:2≤K):∃b∈I,∃A:Á ι,A⊆I∧(s:ℝ)/(2*K)≤A.card∧∀a∈A,(s:ℝ)/(2*K)≤(T a∩T b).card:=by
 classical
  have OX:0<s:=by simpa only[hI]using eB.mpr r_
  have hs:(0:ℝ)<s:=ϐ.mpr OX;have pB:0<K:=Ă LV hK;let r(x:α):ℝ:=∑i∈I,if x∈T i then 1 else 0;let R:ℝ:=∑i∈I,∑j∈I,((T i∩T j).card:ℝ);let Os(b:ι):ℝ:=∑a∈I,((T a∩T b).card:ℝ);have Gy:(∑x∈U,r x)=(s:ℝ)^2:=by
   calc(∑x∈U,r x)=∑i∈I,((T i).card:ℝ):=vo I T U LF
   _=∑_i∈I,(s:ℝ):=by apply ç rfl;intro i hi;exact ô (fun n:ℕ=>(n:ℝ)) (hT i hi)
   _=(s:ℝ)^2:=by simp only[ė,ĥ,hI,gE]
  have DF:(∑x∈U,r x^2)=R:=so I T U LF;have Ea:(s:ℝ)^3/K≤R:=zg U r s K R hs pB Gy DF hU;have OY:(∑b∈I,Os b)=R:=by dsimp only[Os,R];exact Ĵ
  have pA:(∑_b∈I,(s:ℝ)^2/K)≤∑b∈I,Os b:=by
   calc(∑_b∈I,(s:ℝ)^2/K)=(s:ℝ)^3/K:=by rw[ė,ĥ,hI];ring
   _≤R:=Ea
   _=∑b∈I,Os b:=OY.symm
  obtain⟨b,hb,M3⟩:=EL (s:=I) (f:=fun _=>(s:ℝ)^2/K) (g:=Os) r_ pA;let A:=I.filter (fun a=>(s:ℝ)/(2*K)≤(T a∩T b).card);refine⟨b,hb,A,?_,?_,?_⟩;·intro a ha;exact(Ä.mp ha).1
  ·apply AX I (fun a=>((T a∩T b).card:ℝ)) (s:ℝ) ((s:ℝ)/(2*K)) hs;·exact c5 hs.le (ą zero_le_two pB.le)
   ·exact ô (fun n:ℕ=>(n:ℝ)) hI
   ·intro a ha;apply ś.mpr;exact(ã Fq).trans_eq (hT a ha)
   ·calc 2*(s:ℝ)*((s:ℝ)/(2*K))=(s:ℝ)^2/K:=by field_simp[ef pB]
    _≤∑a∈I,((T a∩T b).card:ℝ):=M3
  ·intro a ha;exact(Ä.mp ha).2
end Å
section
open scoped Pointwise
namespace Å
variable{F:Type*}[ē F][É F]
private theorem ey(c:F)(hc:c≠0)(X:Á F):(c•X).card=X.card:=by change(X.image (fun x:F=>c*x)).card=X.card;apply Đ;intro x y h;exact x0 hc h
private theorem mo(c d:F)(X:Á F):c•(d•X)=(c*d)•X:=by change(X.image (fun x:F=>d*x)).image (fun y:F=>c*y)=X.image (fun x:F=>(c*d)*x);rw[Finset.image_image];apply Finset.image_congr;intro x hx;exact(a1 c d x).symm
private theorem El(X:Á F):(1:F)•X=X:=by change X.image (fun x:F=>1*x)=X;simp only[jn,Finset.image_id']
private theorem tQ(c:F)(X Y:Á F):c•(X-Y)=c•X-c•Y:=by
 ext z;constructor;·intro hz;obtain⟨w,hw,rfl⟩:=ļ.mp hz;obtain⟨x,hx,y,hy,rfl⟩:=aT.mp hw;change c*(x-y)∈c•X-c•Y;rw[Kr];exact t9 (ž hx) (ž hy)
 ·intro hz;obtain⟨x,hx,y,hy,rfl⟩:=aT.mp hz;obtain⟨u,hu,rfl⟩:=ļ.mp hx;obtain⟨v,hv,rfl⟩:=ļ.mp hy;refine ļ.mpr ⟨u-v,t9 hu hv,?_⟩;change c*(u-v)=c*u-c*v;exact Kr c u v
private theorem C1(c:F)(hc:c≠0)(X Y:Á F):c•(X∩Y)=c•X∩c•Y:=by change(X∩Y).image (fun x:F=>c*x)=X.image (fun x:F=>c*x)∩Y.image (fun x:F=>c*x);apply Finset.image_inter;intro x y h;exact x0 hc h
private theorem yk(S:Á F)(a b:F)(ha:a≠0):((a⁻¹•S)∩(b⁻¹•S)).card=(S∩(b⁻¹*a)•S).card:=by
 calc((a⁻¹•S)∩(b⁻¹•S)).card=(a•((a⁻¹•S)∩(b⁻¹•S))).card:=(ey a ha _).symm
 _=(S∩(b⁻¹*a)•S).card:=by rw[C1 a ha,mo,mo,Oh ha,El,c9 a b⁻¹]
private theorem vE(S:Á F)(c:F)(hc:c≠0)(K:ℝ)(hS:S.Nonempty)(hK:0<K)(bA:((S-S).card:ℝ)≤K*S.card)(D9:(S.card:ℝ)/(2*K)≤(S∩c•S).card):((S-c•S).card:ℝ)≤2*K^3*S.card:=by
 let Z:=S∩c•S;have BU:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
 have JS:(S-Z).card≤(S-S).card:=ã (GW (fun _ h=>h) Fq);have Fg:(Z-c•S).card≤(c•S-c•S).card:=ã (GW Finset.inter_subset_right (fun _ h=>h));rw[←tQ c S S,ey c hc (S-S)]at Fg;have hX:((S-Z).card:ℝ)≤K*S.card:=(show((S-Z).card:ℝ)≤(S-S).card by exact_mod_cast JS).trans bA;have cu:((Z-c•S).card:ℝ)≤K*S.card:=(show((Z-c•S).card:ℝ)≤(S-S).card by exact_mod_cast Fg).trans bA;have In:((S-c•S).card:ℝ)*Z.card≤((S-Z).card:ℝ)*(Z-c•S).card:=by exact_mod_cast Cu S (c•S) Z
 have tD:((S-c•S).card:ℝ)*Z.card≤(K*S.card)*(K*S.card):=In.trans (qw hX cu (Ù _) (ą hK.le (Ù _)));have wC:(S.card:ℝ)≤(Z.card:ℝ)*(2*K):=(ϓ (by positivity:0<2*K)).mp D9;have Nv:((S-c•S).card:ℝ)*S.card≤(2*K^3*S.card)*S.card:=calc((S-c•S).card:ℝ)*S.card≤((S-c•S).card:ℝ)*((Z.card:ℝ)*(2*K)):=Í wC (Ù _)
  _=(2*K)*(((S-c•S).card:ℝ)*Z.card):=by ring
  _≤(2*K)*((K*S.card)*(K*S.card)):=Í tD (by positivity)
  _=(2*K^3*S.card)*S.card:=by ring
 exact le_of_mul_le_mul_right Nv BU
theorem xN(S:Á F)(K:ℝ)(hS:S.Nonempty)(q0:(0:F)∉S)(hK:2≤K)(bA:((S-S).card:ℝ)≤K*S.card)(Ed:((S/S).card:ℝ)≤K*S.card):∃B E:Á F,E⊆B∧B.card=S.card∧(S.card:ℝ)/(2*K)≤E.card∧((B-B).card:ℝ)≤K*B.card∧∀e∈E,((B-e•B).card:ℝ)≤2*K^3*B.card:=by
 classical
  have q1:∀a∈S,a≠(0:F):=by rintro a ha rfl;exact q0 ha
  have pB:0<K:=Ă (by norm_num) hK;have Ir:∀a∈S,a⁻¹•S⊆S/S:=by intro a ha z hz;obtain⟨x,hx,rfl⟩:=ļ.mp hz;refine KN.mpr ⟨x,hx,a,ha,?_⟩;change x/a=a⁻¹*x;rw[aJ,c9]
  obtain⟨b,hb,A,Tt,NX,wC⟩:=rS S (fun a:F=>a⁻¹•S) (S/S) S.card K rfl hS (fun a ha=>ey a⁻¹ (mY (q1 a ha)) S) Ir Ed hK;have NF:b≠0:=q1 b hb;have zq:(b⁻¹•S).card=S.card:=ey b⁻¹ (mY NF) S;have FX:(b⁻¹•A).card=A.card:=ey b⁻¹ (mY NF) A;refine⟨b⁻¹•S,b⁻¹•A,AB Tt,zq,?_,?_,?_⟩;·simpa only[FX]using NX
  ·rw[←tQ b⁻¹ S S,ey b⁻¹ (mY NF) (S-S),zq];exact bA
  ·intro e he;obtain⟨a,ha,U3⟩:=ļ.mp he;change b⁻¹*a=e at U3;subst e;have LB:a≠0:=q1 a (Tt ha);have QW:b⁻¹*a≠0:=Wh (mY NF) LB;have D9:(S.card:ℝ)/(2*K)≤(S∩(b⁻¹*a)•S).card:=by rw[←yk S a b LB];exact wC a ha
   have Ţ:=vE S (b⁻¹*a) QW K hS pB bA D9;have mJ:b⁻¹•S-(b⁻¹*a)•(b⁻¹•S)=b⁻¹•(S-(b⁻¹*a)•S):=by rw[tQ];congr 1;rw[mo,mo,c9 (b⁻¹*a) b⁻¹]
   rw[mJ,ey b⁻¹ (mY NF) (S-(b⁻¹*a)•S),zq];exact Ţ
end Å
end
namespace Å
open scoped Pointwise
variable{F:Type*}[ē F][É F]
private theorem y3(c:F)(T:Á F):(c•T).card≤T.card:=by change(T.image (fun x:F=>c*x)).card≤T.card;grind
def Ť(B:Á F)(K:ℝ)(c:F)(a:ℕ):Prop:=∃T:Á F,(T.card:ℝ)≤K^a∧c•B⊆T+(B-B)
private theorem ϭ{T U:Á F}{p q:ℝ}(hT:T.card≤p)(hU:U.card≤q):(T+U).card≤p*q:=by
 have ġ:(T+U).card≤(T.card:ℝ)*U.card:=by exact_mod_cast(Finset.card_add_le)
 nlinarith
private theorem lf{T U:Á F}{p q:ℝ}(hT:T.card≤p)(hU:U.card≤q):(T-U).card≤p*q:=by
 have ġ:(T-U).card≤(T.card:ℝ)*U.card:=by exact_mod_cast(Finset.card_sub_le)
 nlinarith
variable{B E:Á F}{K:ℝ}{c d:F}{a b:ℕ}
theorem bp(hK:1≤K)(h:Ť B K c a)(tO:a≤b):Ť B K c b:=by rcases h with⟨T,hT,Ū⟩;exact⟨T,hT.trans (cx hK tO),Ū⟩
theorem dj(hB:B.Nonempty)(h:(c•B-B).card≤K^a*B.card):Ť B K c a:=by obtain⟨T,_,hT,Ū⟩:=Cd (c•B) B hB h;exact⟨T,hT,Ū⟩
theorem gm(hB:B.Nonempty)(hD:((B-B).card:ℝ)≤K*B.card):∃V:Á F,(V.card:ℝ)≤K^5∧(B-B)+(B-B)⊆V+(B-B):=by
 have dr:(B-B)+(B-B)-B=(2:ℕ)•B-(3:ℕ)•B:=by rw[show(3:ℕ)=2+1 from rfl,add_nsmul];simp only[Qs,Qt,r3,neg_add];grind
 have ņ:(((B-B)+(B-B)-B).card:ℝ)≤K^5*B.card:=by rw[dr];simpa using go B hB hD 2 3
 obtain⟨V,_,hV,Ū⟩:=Cd ((B-B)+(B-B)) B hB ņ;grind
private theorem ss(hB:B.Nonempty)(hD:(B-B).card≤K*B.card):((B-B)-B).card≤K^3*B.card:=by simpa only[Qt,Qs,r3,neg_add,Jd]using go B hB hD 1 2
private theorem y4(hB:B.Nonempty)(hD:(B-B).card≤K*B.card):(B+(B-B)).card≤K^3*B.card:=by simpa only[Qt,Qs,r3,Jd]using go B hB hD 2 1
theorem AT(hB:B.Nonempty)(hK:2≤K)(hD:((B-B).card:ℝ)≤K*B.card)(IJ:∀e∈E,((B-e•B).card:ℝ)≤2*K^3*B.card)(hc:c∈E∨c=0∨c=1):Ť B K c 4:=by
 have Ra:0≤K:=(by simp:(0:ℝ)≤2).trans hK;have My:=N0.trans hK;rcases hc with hc|rfl|rfl
 ·apply dj hB;have JA:(c•B-B).card=(B-c•B).card:=by simpa using DN (B-c•B)
  have ly:2*K^3≤K^4:=by
   calc 2*K^3≤K*K^3:=Î hK (ϯ Ra 3)
   _=K^4:=by ring
  rw[JA];exact(IJ c hc).trans (Î ly (Ù _))
 ·have q0:Ť B K (0:F) 0:=by apply dj hB;simp_all
  exact bp My q0 (by simp)
 ·have CT:Ť B K (1:F) 1:=by apply dj hB;simp_all
  exact bp My CT (by simp)
theorem BH(h:Ť B K c a):Ť B K (-c) a:=by rcases h with⟨T,hT,Ū⟩;refine⟨-T,?_,wl Ū⟩;simp_all
theorem BK(hB:B.Nonempty)(hK:2≤K)(hD:(B-B).card≤K*B.card)(hc:Ť B K c a)(hd:Ť B K d b):Ť B K (c+d) (a+b+5):=by
 rcases hc with⟨T,hT,PZ⟩;rcases hd with⟨U,hU,PX⟩;obtain⟨V,hV,B9⟩:=gm hB hD;refine⟨T+U+V,?_,wn PZ PX B9⟩;calc(T+U+V).card≤(K^a*K^b)*K^5:=ϭ (ϭ hT hU) hV
 _=K^(a+b+5):=by ring
theorem BG(hB:B.Nonempty)(hK:2≤K)(hD:(B-B).card≤K*B.card)(hc:Ť B K c a)(hd:Ť B K d b):Ť B K (c-d) (a+b+5):=by
 rcases hc with⟨T,hT,PZ⟩;rcases hd with⟨U,hU,PX⟩;obtain⟨V,hV,B9⟩:=gm hB hD;refine⟨T-U+V,?_,wk PZ PX B9⟩;calc(T-U+V).card≤(K^a*K^b)*K^5:=ϭ (lf hT hU) hV
 _=K^(a+b+5):=by ring
theorem BI(hB:B.Nonempty)(hK:2≤K)(hD:(B-B).card≤K*B.card)(hc:Ť B K c a)(hd:Ť B K d b):Ť B K (c*d) (b+2*a+5):=by
 rcases hc with⟨T,hT,PZ⟩;rcases hd with⟨U,hU,PX⟩;obtain⟨V,hV,B9⟩:=gm hB hD;have VD:=(ś.mpr (y3 c U)).trans hU;refine⟨c•U+T-T+V,?_,wm PZ PX B9⟩;calc(c•U+T-T+V).card≤((K^b*K^a)*K^a)*K^5:=ϭ (lf (ϭ VD hT) hT) hV
 _=K^(b+2*a+5):=by ring
theorem xm(hB:B.Nonempty)(hK:2≤K)(hD:((B-B).card:ℝ)≤K*B.card)(hc:Ť B K c a):((c•B-B).card:ℝ)≤K^(a+3)*B.card:=by
 let _:=hK;rcases hc with⟨T,hT,Ū⟩;have bA:c•B-B⊆T+((B-B)-B):=by simpa only[IQ]using Finset.sub_subset_sub_right Ū
 calc((c•B-B).card:ℝ)≤((T+((B-B)-B)).card:ℝ):=ś.mpr (ã bA)
 _≤K^a*(K^3*B.card):=ϭ hT (ss hB hD)
 _=K^(a+3)*B.card:=by ring
theorem BJ(hB:B.Nonempty)(hK:2≤K)(hD:(B-B).card≤K*B.card)(hc:Ť B K c a)(I8:c≠0):Ť B K c⁻¹ (a+3):=by
 have ġ:(c⁻¹•B-B).card=(c•B-B).card:=by rw[←qL B I8];simp_all
 apply dj hB;rw[ġ];exact xm hB hK hD hc
theorem xn(hB:B.Nonempty)(hK:2≤K)(hD:(B-B).card≤K*B.card)(hc:Ť B K c a):(B+c•B).card≤K^(a+3)*B.card:=by
 rcases hc with⟨T,hT,Ū⟩;have bA:B+c•B⊆T+(B+(B-B)):=by
  calc B+c•B⊆B+(T+(B-B)):=Finset.add_subset_add_left Ū
  _=T+(B+(B-B)):=by grind
 calc((B+c•B).card:ℝ)≤(T+(B+(B-B))).card:=ś.mpr (ã bA)
 _≤K^a*(K^3*B.card):=ϭ hT (y4 hB hD)
 _=K^(a+3)*B.card:=by ring
end Å
namespace Å
open scoped Pointwise
variable{F:Type*}[ē F][í:É F]
inductive ü(E:Á F):F→ℕ→Prop|Jk{c:F}(hc:c∈E∨c=0∨c=1):ü E c 0|neg{c:F}{m:ℕ}(h:ü E c m):ü E (-c) (m+1)|add{c d:F}{m n:ℕ}(hc:ü E c m)(hd:ü E d n):ü E (c+d) (m+n+1)|sub{c d:F}{m n:ℕ}(hc:ü E c m)(hd:ü E d n):ü E (c-d) (m+n+1)|mul{c d:F}{m n:ℕ}(hc:ü E c m)(hd:ü E d n):ü E (c*d) (m+n+1)|inv{c:F}{m:ℕ}(h:ü E c m)(hc:c≠0):ü E c⁻¹ (m+1)
def Ī:ℕ→ℕ|0=>4|m+1=>3*Ī m+5
@[simp]theorem EQ:Ī 0=4:=rfl
@[simp]theorem dM(m:ℕ):Ī (m+1)=3*Ī m+5:=rfl
theorem jL(m:ℕ):Ī m≤Ī (m+1):=by rw[dM];omega
theorem aO:Monotone Ī:=monotone_nat_of_le_succ jL
private theorem qN(m:ℕ):Ī m+3≤Ī (m+1):=by rw[dM];omega
private theorem is(m n:ℕ):Ī m+Ī n+5≤Ī (m+n+1):=by have hm:=aO (show m≤ m+n by omega);have hn:=aO (show n≤ m+n by omega);rw[dM];omega
private theorem qM(m n:ℕ):Ī n+2*Ī m+5≤Ī (m+n+1):=by have hm:=aO (show m≤ m+n by omega);have hn:=aO (show n≤ m+n by omega);rw[dM];omega
variable{B E:Á F}{K:ℝ}
theorem ü.EP(hB:B.Nonempty)(hK:2≤K)(hD:((B-B).card:ℝ)≤K*(B.card:ℝ))(IJ:∀e∈E,((B-e•B).card:ℝ)≤2*K^3*(B.card:ℝ)){c:F}{n:ℕ}(h:ü E c n):Ť B K c (Ī n):=by have My:1≤K:=N0.trans hK;induction h with|Jk hc=>exact AT hB hK hD IJ hc|neg h ih=>exact bp My (BH ih) (jL _)|add hc hd Ov Ou=>exact bp My (BK hB hK hD Ov Ou) (is _ _)|sub hc hd Ov Ou=>exact bp My (BG hB hK hD Ov Ou) (is _ _)|mul hc hd Ov Ou=>exact bp My (BI hB hK hD Ov Ou) (qM _ _)|inv h hc ih=>exact bp My (BJ hB hK hD ih hc) (qN _)
theorem ü.Af(hB:B.Nonempty)(hK:2≤K)(hD:((B-B).card:ℝ)≤K*(B.card:ℝ))(IJ:∀e∈E,((B-e•B).card:ℝ)≤2*K^3*(B.card:ℝ)){c:F}{n m:ℕ}(h:ü E c n)(Pc:n≤ m):Ť B K c (Ī m):=bp (N0.trans hK) (ü.EP hB hK hD IJ h) (aO Pc)
theorem ü.Eu(hB:B.Nonempty)(hK:2≤K)(hD:((B-B).card:ℝ)≤K*(B.card:ℝ))(IJ:∀e∈E,((B-e•B).card:ℝ)≤2*K^3*(B.card:ℝ)){c:F}{n m:ℕ}(h:ü E c n)(Pc:n≤ m):((B+c•B).card:ℝ)≤K^(Ī m+3)*(B.card:ℝ):=xn hB hK hD (ü.Af hB hK hD IJ h Pc)
theorem ü.pF(hB:B.Nonempty)(hK:2≤K)(hD:((B-B).card:ℝ)≤K*(B.card:ℝ))(Ie:∀e∈E,((B-e•B).card:ℝ)≤2*K^3*(B.card:ℝ))(IJ:E⊆B){c:F}{n m:ℕ}(h:ü E c n)(Pc:n≤ m):((E+c•E).card:ℝ)≤K^(Ī m+3)*(B.card:ℝ):=by have bA:E+c•E⊆B+c•B:=Finset.add_subset_add IJ (AB IJ);have ġ:((E+c•E).card:ℝ)≤((B+c•B).card:ℝ):=ś.mpr (ã bA);exact ġ.trans (ü.Eu hB hK hD Ie h Pc)
theorem xl{x x' y y':F}(hx:x∈E)(H6:x'∈E)(hy:y∈E)(Il:y'∈E)(DZ:y≠y'):ü E ((x-x')/(y-y')) 4:=let _:=í;by have CU:ü E (x-x') 1:=ü.sub (ü.Jk (bz hx)) (ü.Jk (bz H6));have oq:ü E (y-y') 1:=ü.sub (ü.Jk (bz hy)) (ü.Jk (bz Il));have Le:ü E (y-y')⁻¹ 2:=ü.inv oq (mW.mpr DZ);simpa only[aJ]using(ü.mul CU Le)
end Å
open scoped Pointwise
namespace Å
section
variable{α β:Type*}[oi:É α][É β]
theorem rh(s:Á α)(f:α→β):((s.product s).filter (fun p=>f p.1=f p.2)).card=∑b∈s.image f,(s.filter (fun a=>f a=b)).card^2:=let _:=oi;by
 classical
  let C2(b:β):=s.filter (fun a=>f a=b);have GE:(s.image f:VW β).PairwiseDisjoint (fun b=>(C2 b).product (C2 b)):=by intro b hb c hc UV;apply ų.mpr;intro p hp RI;have Uf:f p.1=b:=(Ä.mp (İ.mp hp).1).2;have RH:f p.1=c:=(Ä.mp (İ.mp RI).1).2;exact UV (Uf.symm.trans RH)
  have mK:(s.product s).filter (fun p=>f p.1=f p.2)=(s.image f).disjiUnion (fun b=>(C2 b).product (C2 b)) GE:=by
   ext p;simp only[cL,Ä,İ,Finset.mem_disjiUnion,C2];constructor;·rintro⟨⟨Mi,Nc⟩,hf⟩;exact⟨f p.1,ş f Mi,⟨⟨Mi,rfl⟩,⟨Nc,hf.symm⟩⟩⟩
   ·rintro⟨b,hb,⟨⟨Mi,UG⟩,⟨Nc,UF⟩⟩⟩;exact⟨⟨Mi,Nc⟩,UG.trans UF.symm⟩
  rw[mK,Finset.card_disjiUnion];simp only[cL,bY,C2,gE]
theorem jB(s:Á α)(f:α→β):s.card^2≤(s.image f).card*((s.product s).filter (fun p=>f p.1=f p.2)).card:=by
 calc s.card^2=(∑b∈s.image f,(s.filter (fun a=>f a=b)).card)^2:=by rw[←Finset.card_eq_sum_card_image f s]
 _≤(s.image f).card*∑b∈s.image f,(s.filter (fun a=>f a=b)).card^2:=by simpa using qC (R:=ℕ) (s.image f) (fun _=>1) (fun b=>(s.filter (fun a=>f a=b)).card)
 _=_:=by rw[←rh s f]
end
variable{F:Type*}[ē F][É F]
theorem CN(E:Á F)(c:F):(E.product E).image (fun p:F×F=>p.1+c*p.2)=b3 E c:=by
 ext z;simp only[b3,cL,Ø,İ,ϒ];constructor;·rintro⟨⟨x,y⟩,⟨hx,hy⟩,uC⟩;exact⟨x,hx,c*y,⟨y,hy,rfl⟩,uC⟩
 ·rintro⟨x,hx,z,⟨y,hy,rfl⟩,uC⟩;exact⟨(x,y),⟨hx,hy⟩,uC⟩
theorem pD(E:Á F)(c:F):b3 E c=E+c•E:=rfl
theorem j5(E:Á F)(c:F):E.card^4≤(b3 E c).card*ϗ E c:=by have h:=jB (E.product E) (fun p:F×F=>p.1+c*p.2);rw[CN E c]at h;simp only[cL,bY]at h;simpa only[ϗ,cL,gE,C9,SH,kH,a1]using h
variable[Ö F]
theorem gS(E:Á F)(U:ℝ)(Q5:0≤U)(hU:∀c:F,((b3 E c).card:ℝ)≤U)(ņ:2*U<(E.card:ℝ)^2):(À F:ℝ)<2*U:=by
 have Lt(c:F):(E.card:ℝ)^4≤((b3 E c).card:ℝ)*(ϗ E c:ℝ):=by exact_mod_cast j5 E c
 have qc:(À F:ℝ)*(E.card:ℝ)^4≤U*∑c:F,(ϗ E c:ℝ):=by
  calc _=∑_c:F,(E.card:ℝ)^4:=by simp
  _≤∑c:F,U*(ϗ E c:ℝ):=by apply Ô;intro c hc;exact(Lt c).trans (Î (hU c) (Ù _))
  _=_:=(Ŋ _ _ _).symm
 have kp:(∑c:F,(ϗ E c:ℝ))+(E.card:ℝ)^3=(À F:ℝ)*(E.card:ℝ)^2+(E.card:ℝ)^4:=by exact_mod_cast vn E
 have Io:(∑c:F,(ϗ E c:ℝ))≤(À F:ℝ)*(E.card:ℝ)^2+(E.card:ℝ)^4:=by have B6:0≤(E.card:ℝ)^3:=ϯ (Ù _) _;linarith
 have vO:=Í Io Q5;have b_:0<(À F:ℝ):=by exact_mod_cast(ŕ:0<À F)
 have Qg:0<(E.card:ℝ)^2:=SI (ą (by norm_num) Q5) ņ;by_contra fc;have hq:2*U≤(À F:ℝ):=r4 fc;have CO:=Î hq (ť (E.card:ℝ));have BT:=jE ņ b_;have wG:U*(À F:ℝ)+U*(E.card:ℝ)^2<(À F:ℝ)*(E.card:ℝ)^2:=by nlinarith
 have va:=jE wG Qg;nlinarith
end Å
namespace Å
open scoped Pointwise
variable{F:Type*}[ē F][É F]
theorem n3{E:Á F}{c:F}(hc:c∈Ϩ E):ü E c 4:=by obtain⟨x,hx,x',H6,y,hy,y',Il,DZ,x8⟩:=eH.mp hc;rw[←x8];exact xl hx H6 hy Il DZ
theorem p0[Ö F](S:Á F)(K:ℝ)(q0:(0:F)∉S)(hK:2≤K)(bA:((S-S).card:ℝ)≤K*(S.card:ℝ))(Ed:((S/S).card:ℝ)≤K*(S.card:ℝ))(Dr:∀L:la F,L≠⊤→(ę L:ℝ)^3≤(À F:ℝ))(Į:4*K^127942<(S.card:ℝ)):(S.card:ℝ)^3≤8*K^3*(À F:ℝ)∨(À F:ℝ)<2*K^527*(S.card:ℝ):=by
 classical
  by_cases eI:(S.card:ℝ)^3≤8*K^3*(À F:ℝ);·exact bz eI
  apply bn;have pB:0<K:=Ă (by norm_num) hK;have BU:0<(S.card:ℝ):=E5 (bm (by norm_num) (gF pB _)) Į;have hS:S.Nonempty:=eB.mp (ϐ.mp BU);obtain⟨B,E,IJ,zq,wC,hD,Ie⟩:=xN S K hS q0 hK bA Ed;have hB:B.Nonempty:=by apply eB.mp;rw[zq];exact hS.card_pos
  have CU:=sD K (S.card:ℝ) (E.card:ℝ) hK wC Į;have hE:2≤E.card:=by exact_mod_cast CU.2.1.le
  have VF:Ī 4+3=527:=by decide
  have VE:Ī 9+3=127940:=by decide
  have cN(r:F)(hr:r∈Ϩ E):ü E r 4:=n3 hr;have ņ(c:F)(hc:ü E c 9):(b3 E c).card<E.card^2:=by
   have FR:=ü.pF hB hK hD Ie IJ hc (show 9≤9 from x1);have Ţ:((b3 E c).card:ℝ)≤K^127940*(S.card:ℝ):=by rw[pD];simpa only[VE,zq]using FR
   exact_mod_cast Ţ.trans_lt CU.2.2.1
  have HK:∀r∈Ϩ E,∀r'∈Ϩ E,(b3 E (r+r')).card<E.card^2:=by intro r hr r' M7;exact ņ (r+r') (ü.add (cN r hr) (cN r' M7))
  have q2:∀r∈Ϩ E,∀r'∈Ϩ E,(b3 E (r*r')).card<E.card^2:=by intro r hr r' M7;exact ņ (r*r') (ü.mul (cN r hr) (cN r' M7))
  let L:la F:=AD E hE HK q2;have CY:ę L=(Ϩ E).card:=by change ę (Ϩ E)=(Ϩ E).card;exact jI _
  have FX:(E.card:ℝ)≤(ę L:ℝ):=by rw[CY];exact_mod_cast yL hE
  have JZ:(À F:ℝ)<(E.card:ℝ)^3:=v0 K (S.card:ℝ) (E.card:ℝ) (À F:ℝ) pB BU.le wC (a4 eI);have P9:L=⊤:=by by_contra xC;have B6:(E.card:ℝ)^3≤(ę L:ℝ)^3:=ď (Ù _) FX 3;exact(E4 (B6.trans (Dr L xC))) JZ
  have IG(c:F):c∈Ϩ E:=by
   have hc:c∈L:=by rw[P9];exact Wl _
   exact hc
  have HI(c:F):((b3 E c).card:ℝ)≤K^527*(S.card:ℝ):=by have FR:=ü.pF hB hK hD Ie IJ (cN c (IG c)) (show 4≤4 from x1);rw[pD];simpa only[VF,zq]using FR
  have HG:=gS E (K^527*(S.card:ℝ)) (ą (ϯ pB.le _) (Ù _)) HI CU.2.2.2;simpa only[a1]using HG
end Å
namespace Å
theorem tT(q r V K s:ℝ)(hq:0<q)(hr:0<r)(I6:r^2=q)(hV:0<V)(hK:0≤K)(FN:3*r/(8*V^2)≤ s)(G4:s≤V*r)(eI:32*V^2*K^127942<3*r)(a6:4096*V^6*K^3<27*r)(qa:2*K^527*V≤r):4*K^127942<s∧8*K^3*q<s^3∧2*K^527*s≤q:=by
 let _:=hq;have oq:0<8*V^2:=by positivity
 have RY:3*r≤ s*(8*V^2):=(ϓ oq).mp FN;have Į:4*K^127942<s:=by
  apply Ă _ FN;apply(lt_div_iff₀ oq).mpr;have dr:4*K^127942*(8*V^2)=32*V^2*K^127942:=by ring
  rw[dr];exact eI
 have op:0<512*V^6:=by positivity
 have HD:8*K^3*q<s^3:=by
  apply(Ks op).mp;calc
  (8*K^3*q)*(512*V^6)<27*r^3:=by
   rw[←I6];calc(8*K^3*r^2)*(512*V^6)=(4096*V^6*K^3)*r^2:=by ring
   _<(27*r)*r^2:=jE a6 (gF hr 2)
   _=27*r^3:=by ring
  _=(3*r)^3:=by ring
  _≤(s*(8*V^2))^3:=ď (by positivity:(0:ℝ)≤3*r) RY 3
  _=s^3*(512*V^6):=by ring
 refine⟨Į,HD,?_⟩;calc 2*K^527*s≤2*K^527*(V*r):=Í G4 (by positivity)
 _=(2*K^527*V)*r:=by ring
 _≤r*r:=Î qa hr.le
 _=q:=by rw[←gE,I6]
variable{F:Type*}[ē F][Ö F][É F]
open scoped Pointwise
theorem sL(S:Á F)(r V K:ℝ)(q0:(0:F)∉S)(hK:2≤K)(hV:0<V)(hr:0<r)(I6:r^2=(À F:ℝ))(bA:((S-S).card:ℝ)≤K*S.card)(Ed:((S/S).card:ℝ)≤K*S.card)(xC:∀L:la F,L≠⊤→(ę L:ℝ)^3≤(À F:ℝ))(FN:3*r/(8*V^2)≤(S.card:ℝ))(G4:(S.card:ℝ)≤V*r)(eI:32*V^2*K^127942<3*r)(a6:4096*V^6*K^3<27*r)(qa:2*K^527*V≤r):DP:=by
 have hq:(0:ℝ)<À F:=ϐ.mpr ŕ;have Ra:0≤K:=mX (by norm_num) hK;obtain⟨Į,HD,vO⟩:=tT (À F) r V K S.card hq hr I6 hV Ra FN G4 eI a6 qa;rcases p0 S K q0 hK bA Ed xC Į with h|h;·exact(Kq HD) h
 ·exact(E4 vO) h
end Å
namespace Å
open scoped Pointwise
variable{F:Type*}[ē F][Ö F][É F]
theorem su(P:Á (Ç F))(L:Á (å F))(r U:ℝ)(hr:0<r)(I6:r^2=(À F:ℝ))(hU:2≤U)(Į:4096*U^7≤r)(BX:(96/fQ)*U^42≤r)(eI:32*(ŵ U)^2*(Υ (ŵ U))^127942<3*r)(a6:4096*(ŵ U)^6*(Υ (ŵ U))^3<27*r)(qa:2*(Υ (ŵ U))^527*ŵ U≤r)(xC:∀M:la F,M≠⊤→(ę M:ℝ)^3≤(À F:ℝ))(Ke:r^2/(32*U^4)≤(P.card:ℝ))(Kd:(P.card:ℝ)≤U*r^2)(II:(L.card:ℝ)≤U*r^2)(xD:∀p∈P,r/(8*U^2)≤((L.filter fun l=>Â p l).card:ℝ))(ca:∀l∈L,r/(8*U^2)≤((P.filter fun p=>Â p l).card:ℝ))(FM:∀p∈P,((L.filter fun l=>Â p l).card:ℝ)≤16*U^3*r)(vT:∀l,((P.filter fun p=>Â p l).card:ℝ)≤16*U^3*r):DP:=by
 classical
  obtain⟨c,hc,Hk⟩:=wO P L hr hU Į Ke Kd II xD ca (fun l _=>vT l);rcases c with⟨Ģ,triple,p4⟩;rcases triple with⟨p1,p2,p3⟩;obtain⟨bZ,Mi,Nc,RN,RM,Uz,Uy,Ux,Pa,VM,VL,VK⟩:=(vJ Â P L ⟨Ģ,(⟨p1,p2,p3⟩,p4)⟩).mp hc;obtain⟨T,Q9,Q8,Q7,Q6⟩:=jy VM.symm VL.symm VK.symm Uz Uy Ux Pa;let W:=cr Â P L ⟨Ģ,(⟨p1,p2,p3⟩,p4)⟩;have NI:W⊆P:=by intro w hw;exact(Ä.mp hw).1
  have hj{w p:Ç F}(h:p∈ŋ Â P L w):∃l∈L,Â p l∧Â w l:=by simp only[ŋ,Ä]at h;obtain⟨_,_,l,hl,Rw,Ao⟩:=h;exact⟨l,hl,Ao,Rw⟩
  have tG(w:Ç F)(hw:w∈W):(∃l∈L,Â p1 l∧Â w l)∧(∃l∈L,Â p2 l∧Â w l)∧(∃l∈L,Â p3 l∧Â w l)∧(∃l∈L,Â p4 l∧Â w l):=by have hh:=(Ä.mp hw).2;exact⟨hj hh.1,hj hh.2.1,hj hh.2.2.1,hj hh.2.2.2⟩
  obtain⟨s2,q1,hX,cu,PI,x8⟩:=As P W L T p1 p2 p3 p4 (16*U^3*r) NI vT (fun p hp=>FM p hp) Mi Nc RN RM Q9 Q8 Q7 Q6 tG;let G:=ō T W;let A:=G.image Ϧ;let B:=G.image dK;let V:=ŵ U;let K:=Υ V;have f8:0<U:=Ă (by norm_num) hU;have zp:0<V:=zr f8;have hV:2≤V:=(ve hU).1;have hK:2≤K:=yg hV;have eJ:16*U^3*r≤V*r:=Î (ve hU).2 hr.le;have NR:r^2/V≤(G.card:ℝ):=xp r U W.card G.card hr hU Hk s2 BX;have hG:G⊆A×ˢB:=by intro z hz;exact İ.mpr ⟨ş Ϧ hz,ş dK hz⟩
  have I'(a:F)(ha:a∈A):a≠0:=by obtain⟨z,hz,rfl⟩:=Ø.mp ha;exact(q1 z hz).1
  have NW(b:F)(hb:b∈B):b≠0:=by obtain⟨z,hz,rfl⟩:=Ø.mp hb;exact(q1 z hz).2
  obtain⟨S,Ve,P3,St,NO,NN⟩:=gO A B G hG I' NW hr hV (hX.trans eJ) (cu.trans eJ) NR (PI.trans eJ) (x8.trans eJ);have Vf:(0:F)∉S:=by intro h;exact I' 0 (Ve h) rfl
  have zY:2^20*V^22*r≤K*(S.card:ℝ):=wS r V S.card hr.le zp P3;exact sL S r V K Vf hK zp hr I6 (NO.trans zY) (NN.trans zY) xC P3 St eI a6 qa
end Å
namespace Å
def ϙ(F:Type*)[ē F][Ö F]:Prop:=∀M:la F,M≠⊤→ę M^3≤À F
theorem re{q:ℝ}(hq:0<q):q^(1+Ċ)=bH q*q:=by rw[fq hq,g4];exact c9 _ _
theorem A5{q:ℝ}(hq:0<q):q^((3:ℝ)/2-Ċ)=q*î q/bH q:=by rw[N3 hq];congr 1;rw[show(3:ℝ)/2=1+1/2 by norm_num,fq hq,g4,Kv]
theorem we(F:Type*)[ē F][Ö F][É F](hq:Ϡ≤À F)(bA:ϙ F)(P:Á (Ç F))(L:Á (å F))(hP:(P.card:ℝ)≤(À F:ℝ)^(1+Ċ))(hL:(L.card:ℝ)≤(À F:ℝ)^(1+Ċ)):(ë Â P L:ℝ)≤(À F:ℝ)^((3:ℝ)/2-Ċ):=by
 classical
  let q:ℝ:=À F;let U:=bH q;let r:=î q;obtain⟨b_,hU,eJ,Į,BX,eI,a6,qa⟩:=vM hq;have hr:0<r:=g3.2 b_;have I6:r^2=q:=G_ b_.le;have I9:(P.card:ℝ)≤U*q:=by simpa only[re b_]using hP
  have I_:(L.card:ℝ)≤U*q:=by simpa only[re b_]using hL
  by_contra fc;have hI:q*r/U≤(ë Â P L:ℝ):=by have va:=a4 fc;rw[A5 b_]at va;exact va.le
  obtain⟨P',_,L',_,_,Ke,_,Kd,II,rJ,FM,_,vT⟩:=uQ P L hU b_ I6 eJ I9 I_ hI;have xC:∀M:la F,M≠⊤→(ę M:ℝ)^3≤(À F:ℝ):=by intro M hM;exact_mod_cast bA M hM
  have hX(p:Ç F):ě Â L' p=(L'.filter fun l=>Â p l).card:=by unfold ě;apply ô ro;ext l;simp only[Ä]
  have cu(l:å F):ħ Â P' l=(P'.filter fun p=>Â p l).card:=by unfold ħ ě;apply ô ro;ext p;simp only[Ä]
  apply su P' L' r U hr I6 hU Į BX eI a6 qa xC;·simpa only[I6]using Ke
  ·simpa only[I6]using Kd
  ·simpa only[I6]using II
  ·intro p hp;simpa only[hX]using rJ.1 p hp
  ·intro l hl;simpa only[cu]using rJ.2 l hl
  ·intro p hp;simpa only[hX]using FM p hp
  ·intro l;simpa only[cu]using vT l
end Å
section
open scoped Classical
namespace à
variable{F:Type*}[ē F][ĉ:Ö F][É F]
theorem xH(hq:Å.Ϡ≤À F)(bA:Å.ϙ F)(X:Á (Ë F))(L:Á (Æ F))(T:ℝ)(A9:((d' Å X L T).card:ℝ)≤(À F:ℝ)^(1+Å.Ċ))(hL:L.card≤À F):(∑x∈d' Å X L T,(Ě Å L x:ℝ))≤(À F:ℝ)^((3:ℝ)/2-Å.Ċ):=by
 have O4:1≤(À F:ℝ):=by exact_mod_cast(di (ŕ (α:=F)))
 have O3:(À F:ℝ)≤(À F:ℝ)^(1+Å.Ċ):=by simpa only[g4]using(pJ O4 (show(1:ℝ)≤1+Å.Ċ by linarith[Å.dw]))
 have Ţ:=Å.we F hq bA (iD (d' Å X L T)) (fY L) (by simpa only[w2]using A9) (by rw[xU];exact(show(L.card:ℝ)≤(À F:ℝ)by exact_mod_cast hL).trans O3);rw[o9,bo]at Ţ;exact Ţ
theorem jY(hq:Å.Ϡ≤À F)(bA:Å.ϙ F)(X:Á (Ë F))(L:Á (Æ F))(T R:ℝ)(hT:0≤T)(hR:0≤R)(A9:((d' Å X L T).card:ℝ)≤(À F:ℝ)^(1+Å.Ċ))(hL:L.card≤À F)(mm:∀p:Ç F,((ï L p).card:ℝ)≤R):(ϲ Å X L:ℝ)≤T*(Η Å X L:ℝ)+R*(À F:ℝ)^((3:ℝ)/2-Å.Ċ):=by
 have cX:∀x∈X,(Ě Å L x:ℝ)≤R:=by intro x _;rw[qT];simpa only[ï]using mm (ó x)
 exact(mE Å X L T R hT cX).trans (Ž x1 (Í (xH hq bA X L T A9 hL) hR))
theorem q4(X:Á (Ë F))(L:Á (Æ F))(T B:ℝ)(hT:1<T)(hE:(Η Å X L:ℝ)≤B):((d' Å X L T).card:ℝ)≤B/(T-1):=let _:=ĉ;by apply(bX (Od.mpr hT)).2;exact(qe Å X L T hT).trans hE
abbrev Ē(L:Á (Æ F))(p:Ç F):=↥(ï L p)
abbrev ê(L:Á (Æ F))(p:Ç F):=↥(L\ï L p)
abbrev cw(L:Á (Æ F))(p:Ç F)(t:ℕ):=(õ t↪Ē L p)×(õ t↪ê L p)
theorem ύ(L:Á (Æ F))(p:Ç F)(k:Ē L p):Â p (some k.val):=(fR L p k.val).mp k.property|>.2
theorem gs(L:Á (Æ F))(p:Ç F)(c:ê L p):c.val∈L:=let _:=ĉ;(Ą.mp c.property).1
theorem Ϫ(L:Á (Æ F))(p:Ç F)(c:ê L p):¬Â p (some c.val):=by intro hc;exact(Ą.mp c.property).2 ((fR L p c.val).mpr ⟨gs L p c,hc⟩)
theorem d8(L:Á (Æ F))(p:Ç F)(k:Ē L p)(c:ê L p):k.val≠c.val:=by intro h;apply Ϫ L p c;rw[←h];exact ύ L p k
def Ϲ(L:Á (Æ F))(p:Ç F){t:ℕ}(s:cw L p t):ŉ F t where
 toFun:=Sum.elim (fun i=>(s.1 i).val) (fun j=>(s.2 j).val);inj':=by
  intro a b tO;cases a with
  |inl i=>
   cases b with
   |inl j=>exact ô ó (s.1.injective (Subtype.ext tO))
   |inr j=>exact(d8 L p (s.1 i) (s.2 j) tO).elim
  |inr i=>
   cases b with
   |inl j=>exact(d8 L p (s.1 j) (s.2 i) tO.symm).elim
   |inr j=>exact ô ä (s.2.injective (Subtype.ext tO))
@[simp]theorem JV(L:Á (Æ F))(p:Ç F){t:ℕ}(s:cw L p t)(i:õ t):Ϲ L p s (ó i)=(s.1 i).val:=rfl
@[simp]theorem I7(L:Á (Æ F))(p:Ç F){t:ℕ}(s:cw L p t)(i:õ t):Ϲ L p s (ä i)=(s.2 i).val:=rfl
theorem EX(L:Á (Æ F))(p:Ç F){t:ℕ}(s:cw L p t)(i:õ t⊕õ t):Ϲ L p s i∈L:=by cases i with|inl i=>exact mR L p (s.1 i).property|inr i=>exact gs L p (s.2 i)
def ak(X:Á (Ë F))(L:Á (Æ F))(p:Ç F):Á (Ē L p×ê L p):=Û.filter fun kc=>∃x∈X,Å x kc.1.val∧Å x kc.2.val
@[simp]theorem mI(X:Á (Ë F))(L:Á (Æ F))(p:Ç F)(kc:Ē L p×ê L p):kc∈ak X L p↔∃x∈X,Å x kc.1.val∧Å x kc.2.val:=let _:=ĉ;by simp only[ak,Ä,Ý,Ϯ]
def aQ(S:Á (Ë F))(L:Á (Æ F))(p:Ç F):Á (Ē L p×ê L p):=(ak S L p).filter fun kc=>S≠Ñ kc.1.val∧S≠Ñ kc.2.val
@[simp]theorem iG(S:Á (Ë F))(L:Á (Æ F))(p:Ç F)(kc:Ē L p×ê L p):kc∈aQ S L p↔(∃x∈S,Å x kc.1.val∧Å x kc.2.val)∧S≠Ñ kc.1.val∧S≠Ñ kc.2.val:=by simp only[aQ,Ä,mI]
def aa(X:Á (Ë F))(L:Á (Æ F))(p:Ç F){t:ℕ}(s:cw L p t):ℕ:=(Û.filter fun ij:õ t×õ t=>(s.1 ij.1,s.2 ij.2)∈ak X L p).card
def f4(L:Á (Æ F))(p:Ç F){t:ℕ}(b:õ t↪ê L p):Á (Ē L p):=Û.biUnion fun j=>Û.filter fun k=>k.val.1=(b j).val.1
def fd(L:Á (Æ F))(p:Ç F){t:ℕ}(b:õ t↪ê L p):Á (Ē L p):=Û.biUnion fun ij:õ t×õ t=>Û.filter fun k=>ij.1≠ij.2∧∃x:Ç F,Â x (some k.val)∧Â x (some (b ij.1).val)∧Â x (some (b ij.2).val)
def f5(L:Á (Æ F))(p:Ç F){t:ℕ}(b:õ t↪ê L p):Á (Ē L p):=f4 L p b∪fd L p b
@[simp]theorem yv(L:Á (Æ F))(p:Ç F){t:ℕ}(b:õ t↪ê L p)(k:Ē L p):k∈f4 L p b↔∃j,k.val.1=(b j).val.1:=let _:=ĉ;by simp only[f4,Ď,Ý,Ä,Ϯ]
@[simp]theorem xv(L:Á (Æ F))(p:Ç F){t:ℕ}(b:õ t↪ê L p)(k:Ē L p):k∈fd L p b↔∃i j,i≠j∧∃x:Ç F,Â x (some k.val)∧Â x (some (b i).val)∧Â x (some (b j).val):=by simp only[fd,Ď,Ý,Ä,Ϯ,Prod.exists]
theorem uE(L:Á (Æ F))(p:Ç F){t:ℕ}(b:õ t↪ê L p):(f4 L p b).card≤t:=by
 have CT(j:õ t):(Û.filter fun k:Ē L p=>k.val.1=(b j).val.1).card≤1:=by apply cA.mpr;intro k hk k' R2;have hd:=(Ä.mp hk).2;have Sf:=(Ä.mp R2).2;cases p with|inl x=>aesop|inr d=>have Pp:d=k.val.1:=ύ L (ä d) k;exact(Ϫ L (ä d) (b j) (Pp.trans hd)).elim
 calc _≤∑j:õ t,(Û.filter fun k:Ē L p=>k.val.1=(b j).val.1).card:=ř
 _≤∑_j:õ t,1:=Ô (fun j _=>CT j)
 _=t:=by simp
theorem tM(L:Á (Æ F))(p:Ç F){t:ℕ}(b:õ t↪ê L p):(fd L p b).card≤t*t:=by
 have CT(ij:õ t×õ t):(Û.filter fun k:Ē L p=>ij.1≠ij.2∧∃x:Ç F,Â x (some k.val)∧Â x (some (b ij.1).val)∧Â x (some (b ij.2).val)).card≤1:=by
  apply cA.mpr;intro k hk k' R2;obtain⟨nI,x,Rr,MU,Rt⟩:=(Ä.mp hk).2;obtain⟨_,y,TN,TO,Rn⟩:=(Ä.mp R2).2;have ca:(b ij.1).val≠(b ij.2).val:=by grind
  have uC:=bv (fun he=>ca (ϕ he)) MU Rt TO Rn;subst y;have OG:=ϔ MU (Ϫ L p (b ij.1));apply Subtype.ext;exact ς OG.symm (ύ L p k) Rr (ύ L p k') TN
 calc _≤∑ij:õ t×õ t,(Û.filter fun k:Ē L p=>ij.1≠ij.2∧∃x:Ç F,Â x (some k.val)∧Â x (some (b ij.1).val)∧Â x (some (b ij.2).val)).card:=ř
 _≤∑VO:õ t×õ t,1:=Ô (fun ij _=>CT ij)
 _=t*t:=by simp
theorem zl(L:Á (Æ F))(p:Ç F){t:ℕ}(b:õ t↪ê L p):(f5 L p b).card≤t+t*t:=(Χ (f4 L p b) (fd L p b)).trans (v_ (uE L p b) (tM L p b))
theorem vR(L:Á (Æ F))(p:Ç F){t:ℕ}(s:cw L p t)(fe:∀i,s.1 i∉f5 L p s.2):mr (Ϲ L p s)∧(Ĝ (Ϲ L p s)).card=t*t:=by
 have kW(i j:õ t):∃x,Å x (s.1 i).val∧Å x (s.2 j).val:=by
  have f6:(s.1 i).val.1≠(s.2 j).val.1:=by intro he;apply fe i;exact fy _ ((yv L p s.2 (s.1 i)).mpr ⟨j,he⟩)
  exact(ο _ _ f6).exists
 let f:õ t×õ t→Ë F:=fun ij=>Classical.choose (kW ij.1 ij.2);have hf(ij:õ t×õ t):Å (f ij) (s.1 ij.1).val∧Å (f ij) (s.2 ij.2).val:=ı (kW ij.1 ij.2);have tH:č f:=by
  intro ij kl he;have R1:=hf kl;rw[←he]at R1;have OG:(ó (f ij):Ç F)≠p:=ϔ (l:=some (s.2 ij.2).val) (hf ij).2 (Ϫ L p (s.2 ij.2));have eI:ij.1=kl.1:=by apply s.1.injective;apply Subtype.ext;exact ς OG.symm (ύ L p (s.1 ij.1)) (hf ij).1 (ύ L p (s.1 kl.1)) R1.1
  have a6:ij.2=kl.2:=by by_contra r_;apply fe ij.1;apply bM;apply(xv L p s.2 (s.1 ij.1)).mpr;exact⟨ij.2,kl.2,r_,ó (f ij),(hf ij).1,(hf ij).2,R1.2⟩
  grind
 have RD:Ĝ (Ϲ L p s)=Û.image f:=by
  ext x;constructor;·intro hx;obtain⟨i,j,hi,hj⟩:=(da (Ϲ L p s) x).mp hx;have he:f (i,j)=x:=Ļ (d8 L p (s.1 i) (s.2 j)) (hf (i,j)).1 (hf (i,j)).2 hi hj;exact Ø.mpr ⟨(i,j),Ý _,he⟩
  ·intro hx;obtain⟨ij,_,rfl⟩:=Ø.mp hx;exact(da (Ϲ L p s) (f ij)).mpr ⟨ij.1,ij.2,(hf ij).1,(hf ij).2⟩
 refine⟨kW,?_⟩;rw[RD,Đ _ tH];simp
end à
end
section
open scoped Classical
namespace à
variable{F:Type*}[ē F][Ö F][É F]
theorem oA(L:Á (Æ F)):∃p:Ç F,∀r:Ç F,(ï L r).card≤(ï L p).card:=by obtain⟨p,_,hp⟩:=xa (Û:Á (Ç F)) (fun p=>(ï L p).card) ⟨ä none,Ý _⟩;exact⟨p,fun r=>hp r (Ý r)⟩
def Fe(L:Á (Æ F)):Ç F:=Classical.choose (oA L)
def e'(L:Á (Æ F)):ℕ:=(ï L (Fe L)).card
theorem fj(L:Á (Æ F))(p:Ç F):(ï L p).card≤e' L:=ı (oA L) p
theorem lI(L:Á (Æ F))(p:Ç F):(L\ï L p).card+(ï L p).card=L.card:=cz (mR L p)
theorem j2(L:Á (Æ F))(p:Ç F)(q ρ b δ:ℝ)(ŭ:q-b/(δ*q)≤(L.card:ℝ))(J3:b/(δ*q)≤ρ*q/2)(hp:((ï L p).card:ℝ)<(1-ρ)*q):ρ*q/2≤((L\ï L p).card:ℝ):=by
 have qc:((L\ï L p).card:ℝ)+((ï L p).card:ℝ)=(L.card:ℝ):=by exact_mod_cast lI L p
 nlinarith
theorem iQ(L:Á (Æ F))(q ρ b δ:ℝ)(ŭ:q-b/(δ*q)≤(L.card:ℝ))(J3:b/(δ*q)≤ρ*q/2)(ņ:∀p:Ç F,((ï L p).card:ℝ)<(1-ρ)*q)(p:Ç F):ρ*q/2≤((L\ï L p).card:ℝ):=j2 L p q ρ b δ ŭ J3 (ņ p)
private theorem m7(x:Ë F)(L:Á (Æ F))(p:Ç F)(c:ê L p)(k l:Ē L p)(MU:Å x c.val)(Rr:Å x k.val)(EG:Å x l.val):k=l:=by apply Subtype.ext;exact ς (ϔ ((ϩ x c.val).mpr MU) (Ϫ L p c)) ((ϩ x k.val).mpr Rr) (ύ L p k) ((ϩ x l.val).mpr EG) (ύ L p l)
private theorem wy(x:Ë F)(L:Á (Æ F))(p:Ç F):(Û.filter fun kc:Ē L p×ê L p=>Å x kc.1.val∧Å x kc.2.val).card≤Ě Å L x-1:=by
 let B:=Û.filter fun kc:Ē L p×ê L p=>Å x kc.1.val∧Å x kc.2.val;change B.card≤Ě Å L x-1;by_cases hB:B.Nonempty
 ·obtain⟨kc,QP⟩:=hB;have Rq:=(Ä.mp QP).2;let C:=(L.filter (Å x)).erase kc.1.val;have hk:kc.1.val∈L.filter (Å x):=Ä.mpr ⟨mR L p kc.1.property,Rq.1⟩;let f:↥B→↥C:=fun q=>⟨q.val.2.val,ſ.mpr ⟨(d8 L p kc.1 q.val.2).symm,Ä.mpr ⟨gs L p q.val.2,(Ä.mp q.property).2.2⟩⟩⟩;have hf:č f:=by
   intro a b tO;apply Subtype.ext;apply Prod.ext;·exact m7 x L p a.val.2 a.val.1 b.val.1 (Ä.mp a.property).2.2 (Ä.mp a.property).2.1 (Ä.mp b.property).2.1
   ·exact Subtype.ext (ô (fun z:↥C=>z.val) tO)
  calc B.card≤C.card:=oQ hf
  _=Ě Å L x-1:=by have cY:@dX _ (Å x) (fun l=>Ŵ (Å x l)) L=L.filter (Å x):=Φ _ _ _;unfold Ě;rw[cY];exact gH hk
 ·rw[gg.mp hB,bg];exact Bt _
theorem xG(X:Á (Ë F))(L:Á (Æ F))(p:Ç F):(ak X L p).card≤Η Å X L:=by
 let B(x:Ë F):=Û.filter fun kc:Ē L p×ê L p=>Å x kc.1.val∧Å x kc.2.val;have Ū:ak X L p=X.biUnion B:=by ext kc;simp only[mI,Ď,B,Ä,Ý,Ϯ]
 calc(ak X L p).card=(X.biUnion B).card:=ô ro Ū
 _≤∑x∈X,(B x).card:=ř
 _≤∑x∈X,(Ě Å L x-1):=Ô fun x _=>wy x L p
 _=Η Å X L:=rfl
theorem xF(S:Á (Ë F))(L:Á (Æ F))(p:Ç F)(D:ℕ)(ml:∀l,S≠Ñ l→(S∩Ñ l).card≤D):(aQ S L p).card≤D*(L\ï L p).card:=by
 let B:=aQ S L p;have tN(c:ê L p):(B.filter fun kc=>kc.2=c).card≤D:=by
  by_cases dr:S=Ñ c.val
  ·have rL:(B.filter fun kc=>kc.2=c)=∅:=by apply gg.mp;rintro⟨kc,QP⟩;have hm:=(iG S L p kc).mp (Ä.mp QP).1;have hc:kc.2=c:=(Ä.mp QP).2;exact hm.2.2 (dr.trans (ô (fun a:ê L p=>Ñ a.val) hc.symm))
   rw[rL,bg];exact Bt _
  ·let T:=B.filter fun kc=>kc.2=c;let KP(q:↥T):Ë F:=Classical.choose ((iG S L p q.val).mp (Ä.mp q.property).1).1;have KU(q:↥T):KP q∈S∧Å (KP q) q.val.1.val∧Å (KP q) q.val.2.val:=ı ((iG S L p q.val).mp (Ä.mp q.property).1).1;have MU(q:↥T):Å (KP q) c.val:=by have hq:=(KU q).2.2;rw[(Ä.mp q.property).2]at hq;exact hq
   let f:↥T→↥(S∩Ñ c.val):=fun q=>⟨KP q,Þ.mpr ⟨(KU q).1,(Ė (KP q) c.val).mpr (MU q)⟩⟩;have hf:č f:=by
    intro a b tO;have uC:KP a=KP b:=ô (fun z:↥(S∩Ñ c.val)=>z.val) tO;apply Subtype.ext;apply Prod.ext
    ·apply m7 (KP a) L p c a.val.1 b.val.1;·exact MU a
     ·exact(KU a).2.1
     ·rw[uC];exact(KU b).2.1
    ·exact(Ä.mp a.property).2.trans (Ä.mp b.property).2.symm
   exact(oQ hf).trans (ml c.val dr)
 have tA:B.card=∑c:ê L p,(B.filter fun kc=>kc.2=c).card:=fP (f:=dK) (t:=Û) (fun _ _=>Ý _);calc(aQ S L p).card=∑c:ê L p,(B.filter fun kc=>kc.2=c).card:=tA
 _≤∑_c:ê L p,D:=Ô fun c _=>tN c
 _=D*(L\ï L p).card:=by simp[ê,jG]
theorem on(S:Á (Ë F))(L:Á (Æ F))(p:Ç F)(D h:ℕ){t:ℕ}(s:cw L p t)(ml:∀l:Æ F,S≠Ñ l→(S∩Ñ l).card≤D)(fc:S∉ũ (Ϲ L p s))(Į:2*D*h<(S∩Ĝ (Ϲ L p s)).card):∃i j:õ h↪õ t,∀k,(s.1 (i k),s.2 (j k))∈aQ S L p:=by
 let P:=S∩Ĝ (Ϲ L p s);have B4(x:↥P):∃ij:õ t×õ t,Å x.val (s.1 ij.1).val∧Å x.val (s.2 ij.2).val:=by obtain⟨i,j,hi,hj⟩:=(da (Ϲ L p s) x.val).mp (Þ.mp x.property).2;exact⟨(i,j),hi,hj⟩
 let DB:↥P→õ t×õ t:=fun x=>Classical.choose (B4 x);have zk(x:↥P):Å x.val (s.1 (DB x).1).val∧Å x.val (s.2 (DB x).2).val:=ı (B4 x);have Gw(i:õ t):S≠Ñ (s.1 i).val:=by intro he;exact fc ((rD (Ϲ L p s) S).mpr ⟨ó i,he.symm⟩)
 have Fh(j:õ t):S≠Ñ (s.2 j).val:=by intro he;exact fc ((rD (Ϲ L p s) S).mpr ⟨ä j,he.symm⟩)
 have hX(i:õ t):(Û.filter fun x:↥P=>(DB x).1=i).card≤D:=by
  calc
  _≤(S∩Ñ (s.1 i).val).card:=by
   apply ŀ (fun x:↥P=>x.val);·intro x hx;have L9:=(Ä.mp hx).2;refine Þ.mpr ⟨(Þ.mp x.property).1,?_⟩;apply(Ė x.val (s.1 i).val).mpr;simpa only[L9]using(zk x).1
   ·intro x _ y _ uC;exact Subtype.ext uC
  _≤D:=ml _ (Gw i)
 have cu(j:õ t):(Û.filter fun x:↥P=>(DB x).2=j).card≤D:=by
  calc
  _≤(S∩Ñ (s.2 j).val).card:=by
   apply ŀ (fun x:↥P=>x.val);·intro x hx;have Rs:=(Ä.mp hx).2;refine Þ.mpr ⟨(Þ.mp x.property).1,?_⟩;apply(Ė x.val (s.2 j).val).mpr;simpa only[Rs]using(zk x).2
   ·intro x _ y _ uC;exact Subtype.ext uC
  _≤D:=ml _ (Fh j)
 obtain⟨e,Nx,UH⟩:=fC (Û:Á ↥P) (fun x=>(DB x).1) (fun x=>(DB x).2) D h hX cu (by simpa only[Ğ,Ĺ]using Į);let i:õ h↪õ t:=⟨fun k=>(DB (e k).val).1,Nx⟩;let j:õ h↪õ t:=⟨fun k=>(DB (e k).val).2,UH⟩;refine⟨i,j,?_⟩;intro k;apply(iG S L p (s.1 (i k),s.2 (j k))).mpr;refine⟨?_,Gw (i k),Fh (j k)⟩;exact⟨(e k).val.val,(Þ.mp (e k).val.property).1,(zk (e k).val).1,(zk (e k).val).2⟩
theorem tL(X:Á (Ë F))(L:Á (Æ F))(p:Ç F){t:ℕ}(s:cw L p t):(X∩Ĝ (Ϲ L p s)).card≤aa X L p s:=by
 let P:=X∩Ĝ (Ϲ L p s);let Q:=Û.filter fun ij:õ t×õ t=>(s.1 ij.1,s.2 ij.2)∈ak X L p;have B4(x:↥P):∃ij:õ t×õ t,Å x.val (s.1 ij.1).val∧Å x.val (s.2 ij.2).val:=by obtain⟨i,j,hi,hj⟩:=(da (Ϲ L p s) x.val).mp (Þ.mp x.property).2;exact⟨(i,j),hi,hj⟩
 let DB:↥P→õ t×õ t:=fun x=>Classical.choose (B4 x);have zk(x:↥P):Å x.val (s.1 (DB x).1).val∧Å x.val (s.2 (DB x).2).val:=ı (B4 x);let Re:↥P→↥Q:=fun x=>⟨DB x,Ä.mpr ⟨Ý _,(mI X L p _).mpr ⟨x.val,(Þ.mp x.property).1,(zk x).1,(zk x).2⟩⟩⟩;have tH:č Re:=by intro x y uC;have he:DB x=DB y:=ô nh uC;have hy:=zk y;rw[←he]at hy;apply Subtype.ext;exact Ļ (d8 L p (s.1 (DB x).1) (s.2 (DB x).2)) (zk x).1 (zk x).2 hy.1 hy.2
 exact oQ tH
end à
end
section
open scoped Classical
namespace à
variable{F:Type*}[ag:ē F][ĉ:Ö F][í:É F]
abbrev Ņ(L:Á (Æ F))(t:ℕ):=(õ t⊕õ t)↪↥L
def Œ(L:Á (Æ F)){t:ℕ}(u:Ņ L t):ŉ F t:=u.trans ⟨nh,jF⟩
theorem DW(L:Á (Æ F)){t:ℕ}(u:Ņ L t)(i:õ t⊕õ t):Œ L u i∈L:=let _:=ag;let _:=ĉ;let _:=í;(u i).property
def mi(X:Á (Ë F)){t:ℕ}(a:ŉ F t)(p:õ t×õ t):Prop:=∃x∈X,Å x (a (ó p.1))∧Å x (a (ä p.2))
def gr(X:Á (Ë F)){t:ℕ}(a:ŉ F t):ℕ:=(Û.filter (mi X a)).card
end à
end
section
open scoped Classical
namespace à
variable{F:Type*}[ē F]
def gk(X:Á (Ë F))(L:Á (Æ F)):Á (Æ F×Æ F):=X.biUnion fun x=>(L.filter (Å x)).offDiag
theorem u8(X:Á (Ë F))(L:Á (Æ F))(a b:Æ F):(a,b)∈gk X L↔a∈L∧b∈L∧a≠b∧∃x∈X,Å x a∧Å x b:=by
 simp only[gk,Ď,BA,Ä];constructor;·rintro⟨x,hx,⟨ha,L_⟩,⟨hb,OH⟩,tO⟩;exact⟨ha,hb,tO,x,hx,L_,OH⟩
 ·rintro⟨ha,hb,tO,x,hx,L_,OH⟩;exact⟨x,hx,⟨ha,L_⟩,⟨hb,OH⟩,tO⟩
theorem qJ(X:Á (Ë F))(L:Á (Æ F)):(X:VW (Ë F)).PairwiseDisjoint (fun x=>(L.filter (Å x)).offDiag):=by intro x _ y _ uC;apply ų.mpr;intro p hx hy;obtain⟨L_,OH,tO⟩:=BA.mp hx;obtain⟨Ro,L5,_⟩:=BA.mp hy;apply uC;exact Ļ tO (Ä.mp L_).2 (Ä.mp OH).2 (Ä.mp Ro).2 (Ä.mp L5).2
theorem Bl(X:Á (Ë F))(L:Á (Æ F)):(gk X L).card=∑x∈X,(L.filter (Å x)).card*((L.filter (Å x)).card-1):=by rw[gk,H0 (qJ X L)];apply ç rfl;intro x _;simp only[Finset.offDiag_card,Nat.mul_sub_left_distrib,w']
theorem k4(X:Á (Ë F))(L:Á (Æ F)):(gk X L).card=ϲ Å X L:=by rw[Bl];unfold ϲ Ě;apply ç rfl;intro x _;apply ô (fun n:ℕ=>n*(n-1));apply ô ro;ext l;simp only[Ä]
def Ϥ(X:Á (Ë F))(L:Á (Æ F)):Á (↥L×↥L):=Û.filter fun p=>(p.1.val,p.2.val)∈gk X L
theorem jQ(X:Á (Ë F))(L:Á (Æ F))(p:↥L×↥L):p∈Ϥ X L↔p.1≠p.2∧∃x∈X,Å x p.1.val∧Å x p.2.val:=by simp only[Ϥ,Ä,Ý,Ϯ,u8,p.1.property,p.2.property];exact and_congr (not_congr Subtype.val_inj) Iff.rfl
theorem rX(X:Á (Ë F))(L:Á (Æ F)):(Ϥ X L).card=(gk X L).card:=by
 apply DO (fun p _=>(p.1.val,p.2.val));·intro p hp;exact(Ä.mp hp).2
 ·intro p _ q _ vP;apply Prod.ext;·exact Subtype.ext (ô Ϧ vP)
  ·exact Subtype.ext (ô dK vP)
 ·intro p hp;have hm:=(u8 X L p.1 p.2).mp hp;refine⟨(⟨p.1,hm.1⟩,⟨p.2,hm.2.1⟩),?_,rfl⟩;exact Ä.mpr ⟨Ý _,hp⟩
theorem gc(X:Á (Ë F))(L:Á (Æ F)):(Ϥ X L).card=ϲ Å X L:=by rw[rX,k4]
end à
end
namespace InjectionSampling
universe u v w
def b6{I:Type u}{J:Type v}{Ω:Type w}(j:I↪J)(cT:J↪Ω):I↪Ω:=j.trans cT
@[simp]theorem Jl{I:Type u}{J:Type v}{Ω:Type w}(j:I↪J)(cT:J↪Ω)(i:I):b6 j cT i=cT (j i):=rfl
theorem rz{I:Type u}{J:Type v}{Ω:Type w}[Finite I](j:I↪J)(MJ MI:I↪Ω):ę {cT:J↪Ω//b6 j cT=MJ}=ę {cT:J↪Ω//b6 j cT=MI}:=by classical obtain⟨σ,hσ⟩:=TG MJ MI MJ.injective MI.injective;let E:=H2 (Fa J) σ;refine Bv (E.subtypeEquiv ?_);aesop
theorem A1{A:Type u}{B:Type v}[Finite A][Finite B]:ę (A↪B)=(ę B).descFactorial (ę A):=by classical let:=lb A;let:=lb B;simp
section
variable{I:Type u}{J:Type v}{Ω:Type w}[Ö I][Ö J][Ö Ω]
theorem qW[Ć (J↪Ω)][Ć (I↪Ω)](j:I↪J):(Ã.uniform (J↪Ω)).map (b6 j)=Ã.uniform (I↪Ω):=Ã.i_ (b6 j) (rz j)
theorem vy[Ć (J↪Ω)][Ć (I↪Ω)](j:I↪J)(P:(I↪Ω)→Prop):(Ã.uniform (J↪Ω)).é (fun cT=>P (b6 j cT))=(Ã.uniform (I↪Ω)).é P:=by
 calc _=((Ã.uniform (J↪Ω)).map (b6 j)).é P:=(Ã.i6 _ _ _).symm
 _=_:=by rw[qW j]
theorem ob[Ć (I↪Ω)][Ć Ω](i:I):(Ã.uniform (I↪Ω)).map (fun cT=>cT i)=Ã.uniform Ω:=by classical apply Ã.i_;intro a b;let E:=H2 (Fa I) (QB a b);refine Bv (E.subtypeEquiv ?_);intro cT;change cT i=a↔QB a b (cT i)=b;grind
theorem x4[Ć (I↪Ω)][Ć Ω](i:I)(P:Ω→Prop):(Ã.uniform (I↪Ω)).é (fun cT=>P (cT i))=(Ã.uniform Ω).é P:=by
 calc _=((Ã.uniform (I↪Ω)).map (fun cT=>cT i)).é P:=(Ã.i6 _ _ _).symm
 _=_:=by rw[ob i]
theorem xM[Ć (I↪Ω)][Ć Ω](i:I)(f:Ω→ℝ):(Ã.uniform (I↪Ω)).È (fun cT=>f (cT i))=(Ã.uniform Ω).È f:=by
 calc _=((Ã.uniform (I↪Ω)).map (fun cT=>cT i)).È f:=(Ã.jd _ _ _).symm
 _=_:=by rw[ob i]
end
theorem ch(I:Type u)(Ω:Type v)[Ö I][Ö Ω](Gd:ę I≤ę Ω):Ć (I↪Ω):=KJ (by simp_all)
noncomputable def o7(I:Type u)(Ω:Type v)[Ö I][Ö Ω](Gd:ę I≤ę Ω):Ã (I↪Ω):=by letI:Ć (I↪Ω):=ch I Ω Gd;exact Ã.uniform (I↪Ω)
theorem of(I:Type u)(Ω:Type v)[Ö I][Ö Ω][Ć (I↪Ω)](Gd:ę I≤ę Ω):o7 I Ω Gd=Ã.uniform (I↪Ω):=rfl
theorem Jn(I:Type u)(Ω:Type v)[Ö I][Ö Ω](Gd:ę I≤ę Ω)(P:(I↪Ω)→Prop):(o7 I Ω Gd).é P=ę {cT:I↪Ω//P cT}/(ę Ω).descFactorial (ę I):=by classical let:=ch I Ω Gd;simpa[of,kL]using(Ã.cg (I↪Ω) P)
variable{I:Type u}{J:Type v}{Ω:Type w}[Ö I][Ö J][Ö Ω]
theorem BO(j:I↪J)(hJ:ę J≤ę Ω)(hI:ę I≤ę Ω)(P:(I↪Ω)→Prop):(o7 J Ω hJ).é (fun cT=>P (b6 j cT))=(o7 I Ω hI).é P:=by let:=ch J Ω hJ;let:=ch I Ω hI;simpa[of]using(vy j P)
end InjectionSampling
section
open scoped Classical
namespace InjectionSampling
theorem nE{Ω:Type*}[Ö Ω](B:Á (Ω×Ω))(h:ℕ):À {u:(õ h⊕õ h)↪Ω//∀k,(u (ó k),u (ä k))∈B}≤B.card^h:=by
 classical
  let Em:{u:(õ h⊕õ h)↪Ω//∀k,(u (ó k),u (ä k))∈B}→(õ h→↥B):=fun u k=>⟨(u.val (ó k),u.val (ä k)),u.property k⟩;have Li:č Em:=by intro u v Ľ;apply Subtype.ext;apply Function.Embedding.ext;intro Ii;cases Ii with|inl k=>exact ô (fun f:õ h→↥B=>(f k).val.1) Ľ|inr k=>exact ô (fun f:õ h→↥B=>(f k).val.2) Ľ
  simpa only[IX,Ĺ,Ŗ]using aR Em Li
theorem n8{I Ω:Type*}[Ö I][Ö Ω][Ć (I↪Ω)]{h:ℕ}(j:(õ h⊕õ h)↪I)(B:Á (Ω×Ω)):(Ã.uniform (I↪Ω)).é (fun u=>∀k,(u (j (ó k)),u (j (ä k)))∈B)≤(B.card:ℝ)^h/((À Ω).descFactorial (2*h):ℝ):=by
 classical
  let:Ć ((õ h⊕õ h)↪Ω):=⟨j.trans (VZ (DL:Ć (I↪Ω)))⟩;let P:((õ h⊕õ h)↪Ω)→Prop:=fun u=>∀k,(u (ó k),u (ä k))∈B;change(Ã.uniform (I↪Ω)).é (fun u=>P (b6 j u))≤_;rw[vy j P,Ã.cg];have cY:@dX _ P (fun cT=>Ŵ (P cT)) Û=Û.filter P:=Φ _ _ _;rw[cY];have CV:(Û.filter P).card≤B.card^h:=by simpa only[kL]using nE B h
  have fb:((Û.filter P).card:ℝ)≤((B.card^h:ℕ):ℝ):=ś.mpr CV;rw[fr]at fb;calc _≤(B.card:ℝ)^h/À ((õ h⊕õ h)↪Ω):=Ę fb (Ù _)
  _=_:=by simp only[lm,IW,Ŗ,←Rg]
theorem ik{Ω:Type*}[Ö Ω]{h t:ℕ}[Ć ((õ t⊕õ t)↪Ω)](B:Á (Ω×Ω)):(Ã.uniform ((õ t⊕õ t)↪Ω)).é (fun u=>∃left right:õ h↪õ t,∀k,(u (ó (left k)),u (ä (right k)))∈B)≤(t.descFactorial h:ℝ)^2*(B.card:ℝ)^h/((À Ω).descFactorial (2*h):ℝ):=by
 classical
  let μ:=Ã.uniform ((õ t⊕õ t)↪Ω);calc _≤∑left:õ h↪õ t,μ.é (fun u=>∃right:õ h↪õ t,∀k,(u (ó (left k)),u (ä (right k)))∈B):=μ.ŷ _
  _≤∑left:õ h↪õ t,∑right:õ h↪õ t,μ.é (fun u=>∀k,(u (ó (left k)),u (ä (right k)))∈B):=by apply Ô;intro left _;exact μ.ŷ _
  _≤∑Tx:õ h↪õ t,∑SF:õ h↪õ t,(B.card:ℝ)^h/((À Ω).descFactorial (2*h):ℝ):=by apply Ô;intro left _;apply Ô;intro right _;exact n8 (AA left right) B
  _=_:=by simp only[ė,Ğ,ĥ,lm,Ŗ];ring
theorem qP{Ω:Type*}[Ö Ω]{h t:ℕ}[Ć ((õ t⊕õ t)↪Ω)](B:Á (Ω×Ω)):(Ã.uniform ((õ t⊕õ t)↪Ω)).é (fun u=>∃left right:õ h↪õ t,∀k,(u (ó (left k)),u (ä (right k)))∈B)≤(t:ℝ)^(2*h)*(B.card:ℝ)^h/((À Ω).descFactorial (2*h):ℝ):=by
 have M1:(t.descFactorial h:ℝ)≤(t:ℝ)^h:=by have J_:(t.descFactorial h:ℝ)≤((t^h:ℕ):ℝ):=ś.mpr (nG t h);simpa only[fr]using J_
 calc _≤(t.descFactorial h:ℝ)^2*(B.card:ℝ)^h/((À Ω).descFactorial (2*h):ℝ):=ik B
 _≤((t:ℝ)^h)^2*(B.card:ℝ)^h/((À Ω).descFactorial (2*h):ℝ):=by apply Ę _ (Ù _);exact Î (ď (Ù _) M1 2) (ϯ (Ù _) h)
 _=_:=by rw[←Dj,jG h 2]
theorem sR{A B:Type*}[Ö A][Ö B](S:Á (A×B))(h:ℕ):À {z:(õ h↪A)×(õ h↪B)//∀i,(z.1 i,z.2 i)∈S}≤S.card^h:=by
 classical
  let Re:{z:(õ h↪A)×(õ h↪B)//∀i,(z.1 i,z.2 i)∈S}→(õ h→↥S):=fun z i=>⟨(z.val.1 i,z.val.2 i),z.property i⟩;have tH:č Re:=by
   intro z w QD;apply Subtype.ext;apply Prod.ext;·apply Function.Embedding.ext;intro i;exact ô (fun f:õ h→↥S=>(f i).val.1) QD
   ·apply Function.Embedding.ext;intro i;exact ô (fun f:õ h→↥S=>(f i).val.2) QD
  simpa only[IX,Ĺ,Ŗ]using aR Re tH
theorem yn{A B I J K L:Type*}[Ö A][Ö B][Ö I][Ö J][Ö K][Ö L][Ć (J↪A)][Ć (I↪A)][Ć (L↪B)][Ć (K↪B)](i:I↪J)(j:K↪L)(P:(I↪A)×(K↪B)→Prop):((Ã.uniform (J↪A)).prod (Ã.uniform (L↪B))).é (fun z=>P (b6 i z.1,b6 j z.2))=((Ã.uniform (I↪A)).prod (Ã.uniform (K↪B))).é P:=by
 rw[Ã.bV,Ã.bV];calc _=(Ã.uniform (J↪A)).È (fun a=>(Ã.uniform (K↪B)).é (fun b=>P (b6 i a,b))):=by congr 1;funext a;exact vy j (fun b=>P (b6 i a,b))
 _=_:=by simpa only[Ã.jd]using ô (fun mu:Ã (I↪A)=>mu.È (fun a=>(Ã.uniform (K↪B)).é (fun b=>P (a,b)))) (qW (Ω:=A) i)
theorem sw{A B:Type*}[Ö A][Ö B](S:Á (A×B))(h:ℕ)[Ć (õ h↪A)][Ć (õ h↪B)]:((Ã.uniform (õ h↪A)).prod (Ã.uniform (õ h↪B))).é (fun z=>∀i,(z.1 i,z.2 i)∈S)≤(S.card:ℝ)^h/((À A).descFactorial h*(À B).descFactorial h:ℝ):=by
 classical
  rw[←Ã.sj,Ã.cg];have cY:@dX _ (fun z:(õ h↪A)×(õ h↪B)=>∀i,(z.1 i,z.2 i)∈S) (fun z=>Ŵ (∀i,(z.1 i,z.2 i)∈S)) Û=Û.filter (fun z:(õ h↪A)×(õ h↪B)=>∀i,(z.1 i,z.2 i)∈S):=Φ _ _ _;rw[cY];have CV:(Û.filter (fun z:(õ h↪A)×(õ h↪B)=>∀i,(z.1 i,z.2 i)∈S)).card≤S.card^h:=by simpa only[kL]using sR S h
  have fb:((Û.filter (fun z:(õ h↪A)×(õ h↪B)=>∀i,(z.1 i,z.2 i)∈S)).card:ℝ)≤((S.card^h:ℕ):ℝ):=ś.mpr CV;rw[fr]at fb;simpa only[au,lm,Ŗ,Ŏ]using(Ę fb (Ù (À ((õ h↪A)×(õ h↪B))):(0:ℝ)≤(À ((õ h↪A)×(õ h↪B)):ℝ)))
theorem sv{A B:Type*}[Ö A][Ö B]{h t:ℕ}[Ć (õ t↪A)][Ć (õ h↪A)][Ć (õ t↪B)][Ć (õ h↪B)](S:Á (A×B))(i j:õ h↪õ t):((Ã.uniform (õ t↪A)).prod (Ã.uniform (õ t↪B))).é (fun z=>∀k,(z.1 (i k),z.2 (j k))∈S)≤(S.card:ℝ)^h/((À A).descFactorial h*(À B).descFactorial h:ℝ):=by change((Ã.uniform (õ t↪A)).prod (Ã.uniform (õ t↪B))).é (fun z=>(fun w:(õ h↪A)×(õ h↪B)=>∀k,(w.1 k,w.2 k)∈S) (b6 i z.1,b6 j z.2))≤_;rw[yn i j (fun w:(õ h↪A)×(õ h↪B)=>∀k,(w.1 k,w.2 k)∈S)];exact sw S h
theorem uo{A B:Type*}[Ö A][Ö B]{h t:ℕ}[Ć (õ t↪A)][Ć (õ h↪A)][Ć (õ t↪B)][Ć (õ h↪B)](S:Á (A×B)):((Ã.uniform (õ t↪A)).prod (Ã.uniform (õ t↪B))).é (fun z=>∃i j:õ h↪õ t,∀k,(z.1 (i k),z.2 (j k))∈S)≤(t.descFactorial h:ℝ)^2*(S.card:ℝ)^h/((À A).descFactorial h*(À B).descFactorial h:ℝ):=by
 classical
  let mu:=(Ã.uniform (õ t↪A)).prod (Ã.uniform (õ t↪B));calc _≤∑i:õ h↪õ t,mu.é (fun z=>∃j:õ h↪õ t,∀k,(z.1 (i k),z.2 (j k))∈S):=mu.ŷ _
  _≤∑i:õ h↪õ t,∑j:õ h↪õ t,mu.é (fun z=>∀k,(z.1 (i k),z.2 (j k))∈S):=by apply Ô;intro i _;exact mu.ŷ _
  _≤∑_i:õ h↪õ t,∑_j:õ h↪õ t,(S.card:ℝ)^h/((À A).descFactorial h*(À B).descFactorial h:ℝ):=by apply Ô;intro i _;apply Ô;intro j _;exact sv S i j
  _=_:=by simp only[ė,Ğ,ĥ,lm,Ŗ];ring
theorem tl{A B:Type*}[Ö A][Ö B](mu:Ã A)(nu:Ã B)(P:A×B→Prop):(mu.prod nu).é P=nu.È (fun b=>mu.é (fun a=>P (a,b))):=by rw[Ã.bV];unfold Ã.È Ã.é;simp_rw[Ŋ];rw[Ĵ];apply ç rfl;intro b _;apply ç rfl;intro a _;by_cases hp:P (a,b)<;>simp[hp,c9]
theorem ww{A B I J:Type*}[Ö A][Ö B][Ö I][Ö J][Ć A][Ć B][Ć (I↪A)][Ć (J↪B)](i:I)(j:J)(P:A×B→Prop):((Ã.uniform (I↪A)).prod (Ã.uniform (J↪B))).é (fun z=>P (z.1 i,z.2 j))=((Ã.uniform A).prod (Ã.uniform B)).é P:=by
 rw[Ã.bV,Ã.bV];calc _=(Ã.uniform (I↪A)).È (fun a=>(Ã.uniform B).é (fun b=>P (a i,b))):=by congr 1;funext a;exact x4 j (fun b=>P (a i,b))
 _=_:=xM i (fun a=>(Ã.uniform B).é (fun b=>P (a,b)))
theorem vD{A B I J:Type*}[Ö A][Ö B][Ö I][Ö J][Ć A][Ć B][Ć (I↪A)][Ć (J↪B)](S:Á (A×B))(i:I)(j:J):((Ã.uniform (I↪A)).prod (Ã.uniform (J↪B))).é (fun z=>(z.1 i,z.2 j)∈S)=(S.card:ℝ)/((À A:ℝ)*À B):=by
 rw[ww,←Ã.sj,Ã.cg];have cY:@dX _ (fun z=>z∈S) (fun z=>Ŵ (z∈S)) Û=S:=by ext z;simp only[Ä,Ý,Ϯ]
 rw[cY,au,Ŏ]
def qy{A B:Type*}[Ö A][Ö B]{t:ℕ}(S:Á (A×B))(z:(õ t↪A)×(õ t↪B)):ℕ:=(Û.filter fun ij:õ t×õ t=>(z.1 ij.1,z.2 ij.2)∈S).card
theorem uN{A B:Type*}[Ö A][Ö B][Ć A][Ć B]{t:ℕ}[Ć (õ t↪A)][Ć (õ t↪B)](S:Á (A×B)):((Ã.uniform (õ t↪A)).prod (Ã.uniform (õ t↪B))).È (fun z=>(qy S z:ℝ))=(t:ℝ)^2*S.card/((À A:ℝ)*À B):=by
 let mu:=(Ã.uniform (õ t↪A)).prod (Ã.uniform (õ t↪B));have ŭ(z:(õ t↪A)×(õ t↪B)):(qy S z:ℝ)=∑ij:õ t×õ t,if(z.1 ij.1,z.2 ij.2)∈S then 1 else 0:=t' _ _;calc _=mu.È (fun z=>∑ij:õ t×õ t,if(z.1 ij.1,z.2 ij.2)∈S then 1 else 0):=by congr 1;funext z;exact ŭ z
 _=∑ij:õ t×õ t,mu.È (fun z=>if(z.1 ij.1,z.2 ij.2)∈S then 1 else 0):=mu.rP _
 _=∑ij:õ t×õ t,mu.é (fun z=>(z.1 ij.1,z.2 ij.2)∈S):=by apply ç rfl;intro ij _;rw[Ã.Ŝ];congr 1;funext z;by_cases hz:(z.1 ij.1,z.2 ij.2)∈S<;>simp[hz]
 _=∑VO:õ t×õ t,(S.card:ℝ)/((À A:ℝ)*À B):=by apply ç rfl;intro ij _;exact vD S ij.1 ij.2
 _=_:=by simp only[ė,Ğ,au,Ŗ,ĥ,Ŏ];ring
theorem Ak{A:Type*}[Ö A][Ć A]{t:ℕ}[Ć (õ t↪A)](S:Á A):(Ã.uniform (õ t↪A)).é (fun z=>∃i,z i∈S)≤(t:ℝ)*S.card/À A:=by
 have cY:@dX _ (fun a=>a∈S) (fun a=>Ŵ (a∈S)) Û=S:=by ext a;simp only[Ä,Ý,Ϯ]
 calc _≤∑i:õ t,(Ã.uniform (õ t↪A)).é (fun z=>z i∈S):=(Ã.uniform (õ t↪A)).ŷ _
 _=∑_i:õ t,(S.card:ℝ)/À A:=by apply ç rfl;intro i _;rw[x4 i,Ã.cg,cY]
 _=_:=by simp only[ė,Ğ,Ŗ,ĥ];ring
end InjectionSampling
end
section
open scoped Classical
namespace à
variable{F:Type*}[ē F][Ö F][É F]
def cS(L:Á (Æ F))(S:Á (Ë F)):Á (↥L×↥L):=Û.filter fun p=>p.1≠p.2∧S≠Ñ p.1.val∧S≠Ñ p.2.val∧∃x∈S,Å x p.1.val∧Å x p.2.val
@[simp]theorem zi(L:Á (Æ F))(S:Á (Ë F))(p:↥L×↥L):p∈cS L S↔p.1≠p.2∧S≠Ñ p.1.val∧S≠Ñ p.2.val∧∃x∈S,Å x p.1.val∧Å x p.2.val:=by simp only[cS,Ä,Ý,Ϯ]
theorem Bm(ò:Á (Á (Ë F)))(L:Á (Æ F)){D R:ℕ}(mn:ct ò D)(hR:∀p:Ç F,(ï L p).card≤R){S:Á (Ë F)}(hS:S∈ò):(cS L S).card≤L.card*D*R:=by
 classical
  have tN(a:↥L):((cS L S).filter fun p=>p.1=a).card≤D*R:=by
   by_cases ha:S=Ñ a.val
   ·have rL:(cS L S).filter (fun p=>p.1=a)=∅:=by apply Finset.filter_eq_empty_iff.mpr;aesop
    grind
   ·let C:=S∩Ñ a.val;let ì:=C.biUnion fun x=>ï L (ó x);calc
    ((cS L S).filter fun p=>p.1=a).card≤ì.card:=by
     apply ŀ (fun p:↥L×↥L=>p.2.val);·intro p hp;have V3:=(Ä.mp hp).2;obtain⟨_,_,_,x,hx,eI,a6⟩:=(zi L S p).mp (Ä.mp hp).1;apply Ď.mpr;refine⟨x,Þ.mpr ⟨hx,?_⟩,?_⟩;all_goals simp_all
     ·intro p hp q hq vP;grind
    _≤∑x∈C,(ï L (ó x)).card:=ř
    _≤∑_x∈C,R:=Ô fun x _=>hR (ó x)
    _=C.card*R:=by simp
    _≤D*R:=eA R (mn S hS a.val ha)
  calc(cS L S).card=∑a:↥L,((cS L S).filter fun p=>p.1=a).card:=fP (s:=cS L S) (t:=Û) (f:=Ϧ) (fun _ _=>Ý _)
  _≤∑_a:↥L,D*R:=Ô fun a _=>tN a
  _=L.card*D*R:=by simp only[ė,Ğ,Ĺ,Nat.nsmul_eq_mul,Om]
theorem iC{t:ℕ}(a:ŉ F t){S:Á (Ë F)}(hS:S∉ũ a)(Ii:õ t⊕õ t):S≠Ñ (a Ii):=by intro dr;simp_all
theorem j0(ò:Á (Á (Ë F)))(L:Á (Æ F)){D h t:ℕ}(mn:ct ò D){S:Á (Ë F)}(hS:S∈ò)(u:Ņ L t)(fc:S∉ũ (Œ L u))(Į:2*D*h<(S∩Ĝ (Œ L u)).card):∃left right:õ h↪õ t,∀k,(u (ó (left k)),u (ä (right k)))∈cS L S:=by
 classical
  let a:=Œ L u;let C:=S∩Ĝ a;have JI(x:↥C):∃i j:õ t,Å x.val (a (ó i))∧Å x.val (a (ä j)):=(da a x.val).mp (Þ.mp x.property).2;let left:↥C→õ t:=fun x=>Classical.choose (JI x);let right:↥C→õ t:=fun x=>Classical.choose (ı (JI x));have sI(x:↥C):Å x.val (a (ó (left x)))∧Å x.val (a (ä (right x))):=ı (ı (JI x));have r_(Ii:õ t⊕õ t):S≠Ñ (a Ii):=iC a fc Ii;have tN(MD:↥C→õ t)(Jj:õ t→õ t⊕õ t)(vS:∀x:↥C,Å x.val (a (Jj (MD x))))(i:õ t):((Û:Á ↥C).filter fun x=>MD x=i).card≤D:=by
   calc
   _≤(S∩Ñ (a (Jj i))).card:=by
    apply ŀ (fun x:↥C=>x.val);·intro x hx;refine Þ.mpr ⟨(Þ.mp x.property).1,?_⟩;apply(Ė x.val (a (Jj i))).mpr;simpa only[(Ä.mp hx).2]using vS x
    simp
   _≤D:=mn S hS (a (Jj i)) (r_ (Jj i))
  have Ld:2*D*h<(Û:Á ↥C).card:=by simpa only[Ğ,Ĺ]using Į
  obtain⟨e,hX,cu⟩:=fC (Û:Á ↥C) left right D h (tN left ó (fun x=>(sI x).1)) (tN right ä (fun x=>(sI x).2)) Ld;let i:õ h↪õ t:=⟨fun k=>left (e k).val,hX⟩;let j:õ h↪õ t:=⟨fun k=>right (e k).val,cu⟩;refine⟨i,j,?_⟩;intro k;let x:↥C:=(e k).val;apply(zi L S _).mpr;refine⟨?_,r_ (ó (i k)),r_ (ä (j k)),x.val,(Þ.mp x.property).1,(sI x).1,(sI x).2⟩;simp
theorem wv(ò:Á (Á (Ë F)))(L:Á (Æ F)){D R h t:ℕ}[Ć (Ņ L t)](mn:ct ò D)(hR:∀p:Ç F,(ï L p).card≤R){S:Á (Ë F)}(hS:S∈ò):(Ã.uniform (Ņ L t)).é (fun u=>S∉ũ (Œ L u)∧2*D*h<(S∩Ĝ (Œ L u)).card)≤(t:ℝ)^(2*h)*((L.card*D*R:ℕ):ℝ)^h/(L.card.descFactorial (2*h):ℝ):=by
 classical
  let μ:=Ã.uniform (Ņ L t);have ġ:((cS L S).card:ℝ)≤((L.card*D*R:ℕ):ℝ):=ś.mpr (Bm ò L mn hR hS);calc _≤μ.é (fun u=>∃left right:õ h↪õ t,∀k,(u (ó (left k)),u (ä (right k)))∈cS L S):=by apply μ.ϱ;intro u hu;exact j0 ò L mn hS u hu.1 hu.2
  _≤(t:ℝ)^(2*h)*((cS L S).card:ℝ)^h/(L.card.descFactorial (2*h):ℝ):=by simpa only[Ĺ]using(InjectionSampling.qP (h:=h) (t:=t) (cS L S))
  _≤_:=by gcongr
theorem yq(ò:Á (Á (Ë F)))(L:Á (Æ F)){D R h t:ℕ}[Ć (Ņ L t)](mn:ct ò D)(hR:∀p:Ç F,(ï L p).card≤R):(Ã.uniform (Ņ L t)).é (fun u=>∃S∈ò,S∉ũ (Œ L u)∧2*D*h<(S∩Ĝ (Œ L u)).card)≤(ò.card:ℝ)*(t:ℝ)^(2*h)*((L.card*D*R:ℕ):ℝ)^h/(L.card.descFactorial (2*h):ℝ):=by
 classical
  let μ:=Ã.uniform (Ņ L t);calc
  _=μ.é (fun u=>∃S:↥ò,S.val∉ũ (Œ L u)∧2*D*h<(S.val∩Ĝ (Œ L u)).card):=by
   congr 1;funext u;apply w8;constructor;·rintro⟨S,hS,pa⟩;exact⟨⟨S,hS⟩,pa⟩
   grind
  _≤∑S:↥ò,μ.é (fun u=>S.val∉ũ (Œ L u)∧2*D*h<(S.val∩Ĝ (Œ L u)).card):=μ.ŷ _
  _≤∑_S:↥ò,(t:ℝ)^(2*h)*((L.card*D*R:ℕ):ℝ)^h/(L.card.descFactorial (2*h):ℝ):=by apply Ô;intro S _;exact wv ò L mn hR S.property
  _=_:=by simp only[ė,Ğ,Ĺ,ĥ];ring
def bt(L:Á (Æ F))(p:Ç F)(t:ℕ)[Ć (õ t↪Ē L p)][Ć (õ t↪ê L p)]:Ã (cw L p t):=(Ã.uniform (õ t↪Ē L p)).prod (Ã.uniform (õ t↪ê L p))
def hZ(X:Á (Ë F))(L:Á (Æ F))(p:Ç F)(ò:Á (Á (Ë F)))(D h t:ℕ)(δ:ℝ):ℝ:=let R:=(ï L p).card;let N:=(L\ï L p).card;2*(Η Å X L:ℝ)/(δ*R*N)+((t:ℝ)^2+(t:ℝ)^3)/R+(ò.card:ℝ)*(t.descFactorial h:ℝ)^2*((D*N:ℕ):ℝ)^h/((R.descFactorial h:ℝ)*(N.descFactorial h:ℝ))
theorem lz(X:Á (Ë F))(L:Á (Æ F))(p:Ç F){t:ℕ}[Ć (Ē L p)][Ć (ê L p)][Ć (õ t↪Ē L p)][Ć (õ t↪ê L p)](δ:ℝ)(ho:0<δ)(ht:0<t):(bt L p t).é (fun s=>δ*(t:ℝ)^2/2≤(aa X L p s:ℝ))≤2*(Η Å X L:ℝ)/(δ*(ï L p).card*(L\ï L p).card):=by
 have S4:0<(t:ℝ):=ϐ.mpr ht;have hR:0<((ï L p).card:ℝ):=by simpa only[Ĺ]using ϐ.mpr (ŕ (α:=Ē L p))
 have hN:0<((L\ï L p).card:ℝ):=by simpa only[Ĺ]using ϐ.mpr (ŕ (α:=ê L p))
 have kq:0<δ*(t:ℝ)^2/2:=kJ (bm ho (gF S4 2)) (by simp);have pA:(bt L p t).È (fun s=>(aa X L p s:ℝ))=(t:ℝ)^2*(ak X L p).card/((ï L p).card*(L\ï L p).card:ℝ):=by
  have ŭ(s:cw L p t):aa X L p s=InjectionSampling.qy (ak X L p) s:=by unfold aa InjectionSampling.qy;simp
  simp only[ŭ];simpa only[bt,Ĺ]using(InjectionSampling.uN (ak X L p) (t:=t))
 have ġ:((ak X L p).card:ℝ)≤(Η Å X L:ℝ):=ś.mpr (xG X L p);calc _≤(bt L p t).È (fun s=>(aa X L p s:ℝ))/(δ*(t:ℝ)^2/2):=(bt L p t).e4 _ (fun s=>Ù _) kq
 _=2*(ak X L p).card/(δ*(ï L p).card*(L\ï L p).card):=by grind
 _≤_:=Ę (Í ġ (by simp)) (ą (ą ho.le hR.le) hN.le)
theorem uD(L:Á (Æ F))(p:Ç F){t:ℕ}[Ć (Ē L p)][Ć (õ t↪Ē L p)][Ć (õ t↪ê L p)]:(bt L p t).é (fun s=>∃i,s.1 i∈f5 L p s.2)≤(t^2+t^3)/(ï L p).card:=by
 rw[bt,InjectionSampling.tl];calc
 _≤(Ã.uniform (õ t↪ê L p)).È (fun _=>t*(t+t*t)/(ï L p).card):=by
  apply Ã.am;intro b;have ġ:(f5 L p b).card≤((t+t*t:ℕ):ℝ):=ś.mpr (zl L p b);rw[cK,Ŏ]at ġ;calc _≤(t:ℝ)*(f5 L p b).card/(ï L p).card:=by simpa using InjectionSampling.Ak (f5 L p b)
  _≤_:=Ę (Í ġ (Ù _)) (Ù _)
 _=_:=by rw[Ã.Š];ring
theorem tI(L:Á (Æ F))(p:Ç F)(ò:Á (Á (Ë F)))(D h:ℕ){t:ℕ}[Ć (õ t↪Ē L p)][Ć (õ t↪ê L p)][Ć (õ h↪Ē L p)][Ć (õ h↪ê L p)](ml:ct ò D):(bt L p t).é (fun s=>∃S∈ò,S∉ũ (Ϲ L p s)∧2*D*h<(S∩Ĝ (Ϲ L p s)).card)≤ò.card*(t.descFactorial h:ℝ)^2*((D*(L\ï L p).card:ℕ):ℝ)^h/(((ï L p).card.descFactorial h:ℝ)*((L\ï L p).card.descFactorial h:ℝ)):=by
 let mu:=bt L p t;have CT(S:↥ò):mu.é (fun s=>∃i j:õ h↪õ t,∀k,(s.1 (i k),s.2 (j k))∈aQ S.val L p)≤(t.descFactorial h:ℝ)^2*((D*(L\ï L p).card:ℕ):ℝ)^h/(((ï L p).card.descFactorial h:ℝ)*((L\ï L p).card.descFactorial h:ℝ)):=by
  have ġ:((aQ S.val L p).card:ℝ)≤(D*(L\ï L p).card:ℕ):=ś.mpr (xF S.val L p D (ml S.val S.property));calc _≤t.descFactorial h^2*(aQ S.val L p).card^h/(((ï L p).card.descFactorial h:ℝ)*((L\ï L p).card.descFactorial h:ℝ)):=by simpa only[mu,bt,Ĺ]using(InjectionSampling.uo (aQ S.val L p) (h:=h) (t:=t))
  _≤_:=Ę (Í (ď (Ù _) ġ h) (ť _)) (ą (Ù _) (Ù _))
 calc _≤ mu.é (fun s=>∃S:↥ò,∃i j:õ h↪õ t,∀k,(s.1 (i k),s.2 (j k))∈aQ S.val L p):=by apply mu.ϱ;intro s hs;obtain⟨S,hS,fc,Į⟩:=hs;exact⟨⟨S,hS⟩,on S L p D h s (ml S hS) fc Į⟩
 _≤∑S:↥ò,mu.é (fun s=>∃i j:õ h↪õ t,∀k,(s.1 (i k),s.2 (j k))∈aQ S.val L p):=mu.ŷ _
 _≤∑_S:↥ò,(t.descFactorial h:ℝ)^2*((D*(L\ï L p).card:ℕ):ℝ)^h/(((ï L p).card.descFactorial h:ℝ)*((L\ï L p).card.descFactorial h:ℝ)):=Ô (fun S _=>CT S)
 _=_:=by simp;ring
theorem ns(X:Á (Ë F))(L:Á (Æ F))(p:Ç F)(ò:Á (Á (Ë F)))(D h t:ℕ)(δ:ℝ)(ml:ct ò D)(ho:0<δ)(hh:1≤h)(Oa:h≤t)(M0:t≤(ï L p).card)(OR:t≤(L\ï L p).card)(h5:hZ X L p ò D h t δ<1):∃a:ŉ F t,(∀k,a k∈L)∧ϝ ò D h a∧((X∩Ĝ a).card:ℝ)<δ*(t:ℝ)^2/2:=by
 have Jy:0<t:=Ă cJ (hh.trans Oa);let:Ć (Ē L p):=zO.mp (by simpa only[Ĺ]using(Ă Jy M0));let:Ć (ê L p):=zO.mp (by simpa only[Ĺ]using(Ă Jy OR));let:Ć (õ t↪Ē L p):=InjectionSampling.ch (õ t) (Ē L p) (by simpa only[be,Ŗ,Ĺ]using M0);let:Ć (õ t↪ê L p):=InjectionSampling.ch (õ t) (ê L p) (by simpa only[be,Ŗ,Ĺ]using OR);let:Ć (õ h↪Ē L p):=InjectionSampling.ch (õ h) (Ē L p) (by simpa only[be,Ŗ,Ĺ]using Oa.trans M0);let:Ć (õ h↪ê L p):=InjectionSampling.ch (õ h) (ê L p) (by simpa only[be,Ŗ,Ĺ]using Oa.trans OR);let mu:=bt L p t;let oO:cw L p t→Prop:=fun s=>δ*(t:ℝ)^2/2≤(aa X L p s:ℝ);let ng:cw L p t→Prop:=fun s=>∃i,s.1 i∈f5 L p s.2;let k_:cw L p t→Prop:=fun s=>∃S∈ò,S∉ũ (Ϲ L p s)∧2*D*h<(S∩Ĝ (Ϲ L p s)).card;have qb:=lz X L p δ ho Jy;have zX:=uD L p (t:=t);have iI:=tI L p ò D h (t:=t) ml;have Ţ:mu.é (fun s=>oO s∨ng s∨k_ s)≤hZ X L p ò D h t δ:=by have hu:=(mu.dN oO (fun s=>ng s∨k_ s)).trans (Ž qb ((mu.dN ng k_).trans (Ž zX iI)));simpa only[hZ,Jd]using hu
 have ņ:=Ţ.trans_lt h5;have B4:∃s:cw L p t,¬(oO s∨ng s∨k_ s):=by
  by_contra hn;have HJ(s:cw L p t):oO s∨ng s∨k_ s:=not_not.mp (fun hs=>hn ⟨s,hs⟩);have dr:mu.é (fun s=>oO s∨ng s∨k_ s)=1:=by
   calc _=mu.é (fun _=>True):=by congr 1;funext s;exact w8 ⟨fun _=>trivial,fun _=>HJ s⟩
   _=1:=mu.Fc
  rw[dr]at ņ;exact(lt_irrefl (1:ℝ)) ņ
 obtain⟨s,hs⟩:=B4;have fe(i:õ t):s.1 i∉f5 L p s.2:=by intro hi;exact hs (bn (bz ⟨i,hi⟩))
 have GB:=vR L p s fe;have RO:∀S∈ò,S∉ũ (Ϲ L p s)→(S∩Ĝ (Ϲ L p s)).card≤2*D*h:=by intro S hS fc;by_contra Į;exact hs (bn (bn ⟨S,hS,fc,a4 Į⟩))
 have AK:(aa X L p s:ℝ)<δ*(t:ℝ)^2/2:=a4 (fun he=>hs (bz he));refine⟨Ϲ L p s,EX L p s,⟨GB.1,GB.2,RO⟩,?_⟩;exact(ś.mpr (tL X L p s)).trans_lt AK
end à
end
section
open scoped Classical
namespace à
variable{F:Type*}[ē F][ĉ:Ö F][í:É F]
theorem oM(X:Á (Ë F)){t:ℕ}(a:ŉ F t):(X∩Ĝ a).card≤gr X a:=by
 classical
  let S:=X∩Ĝ a;have B4(x:↥S):∃p:õ t×õ t,Å x.val (a (ó p.1))∧Å x.val (a (ä p.2)):=by obtain⟨i,j,hi,hj⟩:=(da a x.val).mp (Þ.mp x.property).2;exact⟨(i,j),hi,hj⟩
  let DB(x:↥S):õ t×õ t:=Classical.choose (B4 x);have zk(x:↥S):Å x.val (a (ó (DB x).1))∧Å x.val (a (ä (DB x).2)):=ı (B4 x);let Em:↥S→{p:õ t×õ t//mi X a p}:=fun x=>⟨DB x,x.val,(Þ.mp x.property).1,(zk x).1,(zk x).2⟩;have tH:č Em:=by intro x y uC;have hp:DB x=DB y:=ô nh uC;apply Subtype.ext;exact Ļ (AI a (DB x).1 (DB x).2) (zk x).1 (zk x).2 (by simpa only[hp]using(zk y).1) (by simpa only[hp]using(zk y).2)
  calc(X∩Ĝ a).card=À ↥S:=(Ĺ S).symm
  _≤À {p:õ t×õ t//mi X a p}:=aR Em tH
  _=gr X a:=by rw[kL];unfold gr;apply ô ro;ext p;simp only[Ä]
theorem zy(X:Á (Ë F)){t:ℕ}(a:ŉ F t):(gr X a:ℝ)=∑p:õ t×õ t,if mi X a p then(1:ℝ)else 0:=let _:=ĉ;let _:=í;by exact t' (mi X a) Û
theorem CE(X:Á (Ë F))(L:Á (Æ F)){t:ℕ}[Ć (Ņ L t)](p:õ t×õ t):(Ã.uniform (Ņ L t)).é (fun u=>mi X (Œ L u) p)≤(ϲ Å X L:ℝ)/(L.card.descFactorial 2:ℝ):=let _:=ĉ;let _:=í;by
 classical
  let left:õ 1↪õ t:=⟨fun _=>p.1,fun _ _ _=>z2 _ _⟩;let right:õ 1↪õ t:=⟨fun _=>p.2,fun _ _ _=>z2 _ _⟩;have h:=InjectionSampling.n8 (AA left right) (Ϥ X L);have rK:(fun u:Ņ L t=>∀k:õ 1,(u (ó (left k)),u (ä (right k)))∈Ϥ X L)=(fun u=>mi X (Œ L u) p):=by
   funext u;apply w8;have r_:u (ó p.1)≠u (ä p.2):=by intro dr;exact Sum.inl_ne_inr (u.injective dr)
   change(∀_k:õ 1,(u (ó p.1),u (ä p.2))∈Ϥ X L)↔_;constructor;·intro hu;exact((jQ X L _).mp (hu 0)).2
   ·intro hu _k;exact(jQ X L _).mpr ⟨r_,hu⟩
  change(Ã.uniform (Ņ L t)).é (fun u=>∀k:õ 1,(u (ó (left k)),u (ä (right k)))∈Ϥ X L)≤_ at h;rw[rK]at h;simpa only[E3,w',Ĺ,gc]using h
theorem rQ(X:Á (Ë F))(L:Á (Æ F)){t:ℕ}[Ć (Ņ L t)]:(Ã.uniform (Ņ L t)).È (fun u=>(gr X (Œ L u):ℝ))≤(t:ℝ)^2*(ϲ Å X L:ℝ)/(L.card.descFactorial 2:ℝ):=by
 let μ:=Ã.uniform (Ņ L t);calc _=μ.È (fun u=>∑p:õ t×õ t,if mi X (Œ L u) p then(1:ℝ)else 0):=by congr 1;funext u;exact zy X (Œ L u)
 _=∑p:õ t×õ t,μ.È (fun u=>if mi X (Œ L u) p then(1:ℝ)else 0):=μ.rP _
 _=∑p:õ t×õ t,μ.é (fun u=>mi X (Œ L u) p):=by apply ç rfl;intro p _;exact(μ.Ŝ _).symm
 _≤∑_p:õ t×õ t,(ϲ Å X L:ℝ)/(L.card.descFactorial 2:ℝ):=by apply Ô;intro p _;exact CE X L p
 _=_:=by simp only[ė,Ğ,au,Ŗ,ĥ,Ŏ];ring
theorem rB(X:Á (Ë F))(L:Á (Æ F)){t:ℕ}[Ć (Ņ L t)]{δ:ℝ}(ho:0<δ)(ht:0<t):(Ã.uniform (Ņ L t)).é (fun u=>δ*(t:ℝ)^2/2≤((X∩Ĝ (Œ L u)).card:ℝ))≤2*(ϲ Å X L:ℝ)/(δ*(L.card.descFactorial 2:ℝ)):=by
 let μ:=Ã.uniform (Ņ L t);have M0:0<(t:ℝ):=ϐ.mpr ht;have kq:0<δ*(t:ℝ)^2/2:=by positivity
 calc _≤μ.é (fun u=>δ*(t:ℝ)^2/2≤(gr X (Œ L u):ℝ)):=by apply μ.ϱ;intro u hu;exact hu.trans (ś.mpr (oM X _))
 _≤μ.È (fun u=>(gr X (Œ L u):ℝ))/(δ*(t:ℝ)^2/2):=μ.e4 _ (fun _=>Ù _) kq
 _≤((t:ℝ)^2*(ϲ Å X L:ℝ)/(L.card.descFactorial 2:ℝ))/(δ*(t:ℝ)^2/2):=Ę (rQ X L) kq.le
 _=_:=by
  by_cases oq:(L.card.descFactorial 2:ℝ)=0;·simp only[oq,div_zero,mul_zero,SG]
  ·field_simp[ho.ne',M0.ne',oq]
end à
end
section
open scoped Classical
namespace à.ce
open InjectionSampling
private theorem lX{A B:Type*}[Ö A][Ö B](f:A→B)(R:ℕ)(h:∀b,ę {a:A//f a=b}≤R):ę A≤ę B*R:=by
 classical
  calc ę A=∑b:B,ę {a:A//f a=b}:=by rw[←Bv (Equiv.sigmaFiberEquiv f)];simp
  _≤∑_b:B,R:=Ô (fun b _=>h b)
  _=ę B*R:=by simp
variable{F:Type*}[ag:ē F][í:É F]
def eV{L:Á (Æ F)}(u:õ 2↪↥L):Prop:=(u 0).val.1=(u 1).val.1
def kF{L:Á (Æ F)}(u:õ 3↪↥L):Prop:=∃p:Ç F,∀i,Â p (some (u i).val)
def C0{L:Á (Æ F)}(u:õ 3↪↥L):õ 2↪↥L:=(Fin.castLEEmb (by decide:2≤3)).trans u
private theorem AF{L:Á (Æ F)}(u:õ 2↪↥L):(u 0).val≠(u 1).val:=by simp
def BR{L:Á (Æ F)}(u:õ 2↪↥L):Ç F:=Classical.choose (cG (AF u))
theorem GO{L:Á (Æ F)}(u:õ 2↪↥L){p:Ç F}(h0:Â p (some (u 0).val))(h1:Â p (some (u 1).val)):p=BR u:=(ı (cG (AF u))).2 p ⟨h0,h1⟩
theorem yJ(L:Á (Æ F))(R:ℕ)(hR:∀d:Õ F,(L.filter fun l=>l.1=d).card≤R):ę {u:õ 2↪↥L//eV u}≤L.card*R:=let _:=ag;by
 classical
  let A:={u:õ 2↪↥L//eV u};let f:A→↥L:=fun u=>u.val 0;have hf:∀l,ę {u:A//f u=l}≤R:=by
   intro l;let g:{u:A//f u=l}→↥(L.filter fun k=>k.1=l.val.1):=fun u=>⟨(u.val.val 1).val,Ä.mpr ⟨(u.val.val 1).property,u.val.property.symm.trans (ô (fun k:↥L=>k.val.1) u.property)⟩⟩;have hg:č g:=by intro u v Ľ;apply Subtype.ext;apply Subtype.ext;apply Function.Embedding.ext;intro i;fin_cases i;all_goals grind
   exact(EK g hg).trans (by simpa only[jI]using hR l.val.1)
  simpa only[jI]using lX f R hf
theorem Bn(L:Á (Æ F))(R:ℕ)(hR:∀p:Ç F,(L.filter fun l=>Â p (some l)).card≤R):ę {u:õ 3↪↥L//kF u}≤L.card.descFactorial 2*R:=by
 classical
  let A:={u:õ 3↪↥L//kF u};let f:A→(õ 2↪↥L):=fun u=>C0 u.val;have hf:∀e,ę {u:A//f u=e}≤R:=by
   intro e;let g:{u:A//f u=e}→↥(L.filter fun l=>Â (BR e) (some l)):=fun u=>⟨(u.val.val 2).val,by refine Ä.mpr ⟨(u.val.val 2).property,?_⟩;obtain⟨p,hp⟩:=u.val.property;have h0:u.val.val 0=e 0:=ô (fun b:õ 2↪↥L=>b 0) u.property;have h1:u.val.val 1=e 1:=ô (fun b:õ 2↪↥L=>b 1) u.property;have dr:p=BR e:=GO e (by grind) (by grind);grind⟩;have hg:č g:=by
    intro u v Ľ;have he:C0 u.val.val=C0 v.val.val:=u.property.trans v.property.symm;apply Subtype.ext;apply Subtype.ext;apply Function.Embedding.ext;intro i;fin_cases i;·exact ô (fun b:õ 2↪↥L=>b 0) he
    ·exact ô (fun b:õ 2↪↥L=>b 1) he
    grind
   exact(EK g hg).trans (by simpa only[jI]using hR (BR e))
  simpa only[A1,zN,jI]using lX f R hf
private theorem x3{Ω:Type*}[Ö Ω](k R:ℕ)(Gd:ę (õ (k+1))≤ę Ω)(P:(õ (k+1)↪Ω)→Prop)(ġ:ę {u:õ (k+1)↪Ω//P u}≤(ę Ω).descFactorial k*R):(o7 (õ (k+1)) Ω Gd).é P≤(R:ℝ)/((ę Ω-k:ℕ):ℝ):=by
 have hk:k≤ę Ω:=by have h:=Gd;rw[zN]at h;omega
 have hn:((ę Ω).descFactorial k:ℝ)≠0:=Ey.mpr (Nat.descFactorial_pos.mpr hk).ne';rw[Jn,zN];calc _≤(((ę Ω).descFactorial k*R:ℕ):ℝ)/((ę Ω).descFactorial (k+1):ℝ):=Ę (by gcongr) (Ù _)
 _=(R:ℝ)/((ę Ω-k:ℕ):ℝ):=by rw[HU,Ŏ,Ŏ];grind
theorem ym(L:Á (Æ F))(R:ℕ)(hL:2≤L.card)(hR:∀d:Õ F,(L.filter fun l=>l.1=d).card≤R):(o7 (õ 2) ↥L (by simpa using hL)).é eV≤R/(L.card-1:ℕ):=by
 have ġ:ę {u:õ 2↪↥L//eV u}≤(ę ↥L).descFactorial 1*R:=by simpa using yJ L R hR
 simpa using x3 1 R (by simpa using hL) eV ġ
theorem AV(L:Á (Æ F))(R:ℕ)(hL:3≤L.card)(hR:∀p:Ç F,(L.filter fun l=>Â p (some l)).card≤R):(o7 (õ 3) ↥L (by simpa using hL)).é kF≤(R:ℝ)/((L.card-2:ℕ):ℝ):=by
 have ġ:ę {u:õ 3↪↥L//kF u}≤(ę ↥L).descFactorial 2*R:=by simpa using Bn L R hR
 simpa using x3 2 R (by simpa using hL) kF ġ
theorem m6{I Ω:Type*}[Ö I][Ö Ω](k:ℕ)(hI:ę I≤ę Ω)(hk:ę (õ k)≤ę Ω)(P:(õ k↪Ω)→Prop)(B:ℝ)(hP:(o7 (õ k) Ω hk).é P≤B):(o7 I Ω hI).é (fun u=>∃j:õ k↪I,P (b6 j u))≤(ę I).descFactorial k*B:=by
 classical
  calc _≤∑j:õ k↪I,(o7 I Ω hI).é (fun u=>P (b6 j u)):=Ã.ŷ _ _
  _=∑_j:õ k↪I,(o7 (õ k) Ω hk).é P:=by apply ç rfl;intro j _;exact BO j hI hk P
  _≤∑_j:õ k↪I,B:=Ô (fun _ _=>hP)
  _=(ę I).descFactorial k*B:=by simp
def kG{I:Type*}{L:Á (Æ F)}(u:I↪↥L):Prop:=∃j:õ 2↪I,eV (b6 j u)
def gt{I:Type*}{L:Á (Æ F)}(u:I↪↥L):Prop:=∃j:õ 3↪I,kF (b6 j u)
theorem Dw{I:Type*}{L:Á (Æ F)}(u:I↪↥L):kG u↔∃i j,i≠j∧(u i).val.1=(u j).val.1:=let _:=ag;let _:=í;by
 classical
  constructor;·rintro⟨j,hj⟩;aesop
  ·rintro⟨i,j,nI,f6⟩;let e:õ 2↪I:={toFun:=![i,j],inj':=by simp_all};exact⟨e,f6⟩
theorem Cm{I:Type*}{L:Á (Æ F)}(u:I↪↥L):gt u↔∃i j k,i≠j∧i≠k∧j≠k∧∃p:Ç F,Â p (some (u i).val)∧Â p (some (u j).val)∧Â p (some (u k).val):=let _:=í;by
 classical
  constructor;·rintro⟨j,p,hp⟩;refine⟨j 0,j 1,j 2,?_,?_,?_,p,hp 0,hp 1,hp 2⟩;all_goals simp
  ·rintro⟨i,j,k,nI,N_,QQ,p,hi,hj,hk⟩;let e:õ 3↪I:={toFun:=![i,j,k],inj':=by intro a b tO;fin_cases a<;>fin_cases b<;>simp_all};refine⟨e,p,?_⟩;intro a;fin_cases a;·exact hi
   ·exact hj
   ·exact hk
theorem Al{I:Type*}[Ö I](L:Á (Æ F))(R:ℕ)(hI:ę I≤ę ↥L)(hL:2≤L.card)(hR:∀d:Õ F,(L.filter fun l=>l.1=d).card≤R):(o7 I ↥L hI).é kG≤((ę I).descFactorial 2:ℝ)*R/((L.card-1:ℕ):ℝ):=by
 have rK:(kG:(I↪↥L)→Prop)=(fun u=>∃j:õ 2↪I,eV (b6 j u)):=by rfl
 rw[rK];simpa only[zJ]using m6 2 hI (by simpa using hL) eV ((R:ℝ)/((L.card-1:ℕ):ℝ)) (ym L R hL hR)
theorem yr{I:Type*}[Ö I](L:Á (Æ F))(R:ℕ)(hI:ę I≤ę ↥L)(hL:3≤L.card)(hR:∀p:Ç F,(L.filter fun l=>Â p (some l)).card≤R):(o7 I ↥L hI).é gt≤((ę I).descFactorial 3:ℝ)*R/((L.card-2:ℕ):ℝ):=by
 have rK:(gt:(I↪↥L)→Prop)=(fun u=>∃j:õ 3↪I,kF (b6 j u)):=by rfl
 rw[rK];simpa only[zJ]using m6 3 hI (by simpa using hL) kF ((R:ℝ)/((L.card-2:ℕ):ℝ)) (AV L R hL hR)
theorem xr(L:Á (Æ F))(t R:ℕ)(ht:2*t≤L.card)(hL:2≤L.card)(hR:∀d:Õ F,(L.filter fun l=>l.1=d).card≤R):(o7 (õ t⊕õ t) ↥L (by simpa[zM,Dh]using ht)).é kG≤((2*t).descFactorial 2:ℝ)*R/((L.card-1:ℕ):ℝ):=by simpa only[zM,zN,←Dh]using Al (I:=õ t⊕õ t) L R (by simpa[zM,Dh]using ht) hL hR
theorem vx(L:Á (Æ F))(t R:ℕ)(ht:2*t≤L.card)(hL:3≤L.card)(hR:∀p:Ç F,(L.filter fun l=>Â p (some l)).card≤R):(o7 (õ t⊕õ t) ↥L (by simpa[Dh]using ht)).é gt≤((2*t).descFactorial 3:ℝ)*R/((L.card-2:ℕ):ℝ):=by simpa only[zM,zN,←Dh]using yr (I:=õ t⊕õ t) L R (by simpa[Dh]using ht) hL hR
end à.ce
end
section
open scoped Classical
namespace à
variable{F:Type*}[ē F][ĉ:Ö F][í:É F]{t:ℕ}
def Bo(a:ŉ F t):Prop:=∀i j,i≠j→(a i).1≠(a j).1
def mU(a:ŉ F t):Prop:=∀p:Ç F,∀i j k,i≠j→i≠k→j≠k→Â p (some (a i))→Â p (some (a j))→Â p (some (a k))→DP
theorem h8(a:ŉ F t)(h:Bo a):mr a:=let _:=ĉ;let _:=í;by intro i j;exact(ο (a (ó i)) (a (ä j)) (h _ _ (by intro he;cases he))).exists
theorem uU(a:ŉ F t)(g:õ t×õ t→Ë F)(hg:∀ij,Å (g ij) (a (ó ij.1))∧Å (g ij) (a (ä ij.2))):Ĝ a=Û.image g:=by
 ext x;constructor;·intro hx;obtain⟨i,j,hi,hj⟩:=(da a x).mp hx;apply Ø.mpr;refine⟨(i,j),Ý _,?_⟩;exact Ļ (AI a i j) (hg (i,j)).1 (hg (i,j)).2 hi hj
 ·intro hx;obtain⟨ij,_,rfl⟩:=Ø.mp hx;exact(da a (g ij)).mpr ⟨ij.1,ij.2,(hg ij).1,(hg ij).2⟩
theorem v1(a:ŉ F t)(g:õ t×õ t→Ë F)(hg:∀ij,Å (g ij) (a (ó ij.1))∧Å (g ij) (a (ä ij.2)))(tH:č g):(Ĝ a).card=t*t:=by rw[uU a g hg,Đ _ tH];simp only[Ğ,au,Ŗ]
theorem kY(a:ŉ F t)(g:õ t×õ t→Ë F)(hg:∀ij,Å (g ij) (a (ó ij.1))∧Å (g ij) (a (ä ij.2)))(h:mU a):č g:=let _:=ĉ;let _:=í;by
 rintro⟨i,j⟩⟨k,l⟩he;have hX:Å (g (i,j)) (a (ó k)):=by rw[he];exact(hg (k,l)).1
 have cu:Å (g (i,j)) (a (ä l)):=by rw[he];exact(hg (k,l)).2
 have N_:i=k:=by by_contra N_;exact h (ó (g (i,j))) (ó i) (ó k) (ä j) (fun hi=>N_ (rk hi)) (by intro hi;cases hi) (by intro hi;cases hi) (hg (i,j)).1 hX (hg (i,j)).2
 have R3:j=l:=by by_contra R3;exact h (ó (g (i,j))) (ó i) (ä j) (ä l) (by intro hi;cases hi) (by intro hi;cases hi) (fun hi=>R3 (vh hi)) (hg (i,j)).1 (hg (i,j)).2 cu
 exact Prod.ext N_ R3
theorem ed(a:ŉ F t)(hp:Bo a)(hc:mU a):mr a∧(Ĝ a).card=t*t:=by have kW:=h8 a hp;choose g hg using kW;let LP:õ t×õ t→Ë F:=fun ij=>g ij.1 ij.2;have GB:∀ij,Å (LP ij) (a (ó ij.1))∧Å (LP ij) (a (ä ij.2)):=fun ij=>hg ij.1 ij.2;exact⟨h8 a hp,v1 a LP GB (kY a LP GB hc)⟩
end à
end
section
open scoped Classical
namespace à
variable{F:Type*}[ē F][ĉ:Ö F][É F]
def i'(X:Á (Ë F))(L:Á (Æ F))(ò:Á (Á (Ë F)))(D R h t:ℕ)(δ:ℝ):ℝ:=2*(ϲ Å X L:ℝ)/(δ*(L.card.descFactorial 2:ℝ))+((2*t).descFactorial 2:ℝ)*R/((L.card-1:ℕ):ℝ)+((2*t).descFactorial 3:ℝ)*R/((L.card-2:ℕ):ℝ)+(ò.card:ℝ)*(t:ℝ)^(2*h)*((L.card*D*R:ℕ):ℝ)^h/(L.card.descFactorial (2*h):ℝ)
def Bp(X:Á (Ë F))(L:Á (Æ F))(ò:Á (Á (Ë F)))(D h t:ℕ)(δ:ℝ)(u:Ņ L t):Prop:=δ*(t:ℝ)^2/2≤((X∩Ĝ (Œ L u)).card:ℝ)∨ce.kG u∨ce.gt u∨∃S∈ò,S∉ũ (Œ L u)∧2*D*h<(S∩Ĝ (Œ L u)).card
theorem oC(L:Á (Æ F)){R:ℕ}(hR:∀p:Ç F,(ï L p).card≤R)(d:Õ F):(L.filter fun l=>l.1=d).card≤R:=let _:=ĉ;by simpa only[ï,Â,Oj]using hR (ä d)
private theorem AU{Ω:Type*}[Ö Ω](μ:Ã Ω)(P Q R S:Ω→Prop):μ.é (fun u=>P u∨Q u∨R u∨S u)≤μ.é P+μ.é Q+μ.é R+μ.é S:=by
 calc _≤μ.é P+μ.é (fun u=>Q u∨R u∨S u):=μ.dN _ _
 _≤μ.é P+(μ.é Q+μ.é (fun u=>R u∨S u)):=Ž (G8 (μ.é P)) (μ.dN Q (fun u=>R u∨S u))
 _≤μ.é P+(μ.é Q+(μ.é R+μ.é S)):=Ž (G8 (μ.é P)) (Ž (G8 (μ.é Q)) (μ.dN R S))
 _=_:=by simp only[Jd]
private theorem vw(L:Á (Æ F))(t R:ℕ)[Ć (Ņ L t)](cE:2*t≤L.card)(hL:3≤L.card)(hR:∀p:Ç F,(ï L p).card≤R):(Ã.uniform (Ņ L t)).é ce.kG≤((2*t).descFactorial 2:ℝ)*R/((L.card-1:ℕ):ℝ):=by have Ţ:=ce.xr L t R cE ((by decide:2≤3).trans hL) (oC L hR);rw[InjectionSampling.of]at Ţ;exact Ţ
private theorem tk(L:Á (Æ F))(t R:ℕ)[Ć (Ņ L t)](cE:2*t≤L.card)(hL:3≤L.card)(hR:∀p:Ç F,(ï L p).card≤R):(Ã.uniform (Ņ L t)).é ce.gt≤((2*t).descFactorial 3:ℝ)*R/((L.card-2:ℕ):ℝ):=let _:=ĉ;by have Ţ:=ce.vx L t R cE hL hR;rw[InjectionSampling.of]at Ţ;exact Ţ
theorem DS(X:Á (Ë F))(L:Á (Æ F))(ò:Á (Á (Ë F)))(D R h t:ℕ)(δ:ℝ)[Ć (Ņ L t)](ho:0<δ)(ht:0<t)(cE:2*t≤L.card)(hL:3≤L.card)(mn:ct ò D)(hR:∀p:Ç F,(ï L p).card≤R):(Ã.uniform (Ņ L t)).é (Bp X L ò D h t δ)≤ i' X L ò D R h t δ:=by unfold Bp i';apply(AU (Ã.uniform (Ņ L t)) _ _ _ _).trans;exact Ž (Ž (Ž (rB X L ho ht) (vw L t R cE hL hR)) (tk L t R cE hL hR)) (yq (h:=h) (t:=t) ò L mn hR)
theorem v8(X:Á (Ë F))(L:Á (Æ F))(ò:Á (Á (Ë F)))(D h t:ℕ)(δ:ℝ)(u:Ņ L t)(hu:¬Bp X L ò D h t δ u):ϝ ò D h (Œ L u)∧((X∩Ĝ (Œ L u)).card:ℝ)<δ*(t:ℝ)^2/2:=by
 have D':¬δ*(t:ℝ)^2/2≤((X∩Ĝ (Œ L u)).card:ℝ):=fun he=>hu (bz he);have s3:¬ce.kG u:=fun he=>hu (bn (bz he));have m9:¬ce.gt u:=fun he=>hu (bn (bn (bz he)));have It:¬∃S∈ò,S∉ũ (Œ L u)∧2*D*h<(S∩Ĝ (Œ L u)).card:=fun he=>hu (bn (bn (bn he)));have hp:Bo (Œ L u):=by intro i j nI f6;exact s3 ((ce.Dw u).mpr ⟨i,j,nI,f6⟩)
 have hc:mU (Œ L u):=by intro p i j k nI N_ QQ hi hj hk;exact m9 ((ce.Cm u).mpr ⟨i,j,k,nI,N_,QQ,p,hi,hj,hk⟩)
 obtain⟨kW,ġ⟩:=ed (Œ L u) hp hc;refine⟨⟨kW,ġ,?_⟩,a4 D'⟩;intro S hS fc;exact L1 (fun Į=>It ⟨S,hS,fc,Į⟩)
theorem jz(X:Á (Ë F))(L:Á (Æ F))(ò:Á (Á (Ë F)))(D R h t:ℕ)(δ:ℝ)(ho:0<δ)(ht:0<t)(cE:2*t≤L.card)(hL:3≤L.card)(mn:ct ò D)(hR:∀p:Ç F,(ï L p).card≤R)(ϫ:i' X L ò D R h t δ<1):∃a:ŉ F t,(∀i,a i∈L)∧ϝ ò D h a∧((X∩Ĝ a).card:ℝ)<δ*(t:ℝ)^2/2:=by
 classical
  let:Ć (Ņ L t):=InjectionSampling.ch (õ t⊕õ t) ↥L (by simpa[zM,Dh]using cE);let μ:=Ã.uniform (Ņ L t);have D8:=DS X L ò D R h t δ ho ht cE hL mn hR;have B4:∃u:Ņ L t,¬Bp X L ò D h t δ u:=by
   by_contra r9;have HJ(u:Ņ L t):Bp X L ò D h t δ u:=by by_contra hu;exact r9 ⟨u,hu⟩
   have CT:1≤μ.é (Bp X L ò D h t δ):=by simpa only[Ã.Fc]using(μ.ϱ (P:=fun _=>True) (Q:=Bp X L ò D h t δ) (fun u _=>HJ u))
   exact(Kq (D8.trans_lt ϫ)) CT
  obtain⟨u,hu⟩:=B4;exact⟨Œ L u,DW L u,v8 X L ò D h t δ u hu⟩
end à
end
section
open scoped Classical
namespace à
variable{F:Type*}[ē F][Ö F][É F]
theorem lD(X:Á (Ë F))(L:Á (Æ F))(ò:Á (Á (Ë F)))(D:ℕ)(δ ρ A:ℝ)(ho:0<δ)(EV:0<ρ)(hq:Å.Ϡ≤À F)(bA:Å.ϙ F)(dx:iU D δ ρ A Å.Ċ (À F))(ml:ct ò D)(K7:ò.card≤D*À F^D)(hL:L.card≤À F)(hE:(Η Å X L:ℝ)≤Ξ D Å.Ċ (À F))(wG:(À F:ℝ)-L.card≤Ξ D Å.Ċ (À F)/(δ*À F))(ņ:∀p:Ç F,((ï L p).card:ℝ)<(1-ρ)*À F):∃a:ŉ F (è A (À F)),(∀i,a i∈L)∧ϝ ò D (10*(D+1)) a∧((X∩Ĝ a).card:ℝ)<δ*(è A (À F):ℝ)^2/2:=by
 let q:ℝ:=À F;let κ:ℝ:=Å.Ċ;let t:=è A q;let h:=10*(D+1);have b_:0<q:=Ă cy dx.Gq;have Bw:0≤κ:=Å.dw.le;have hm:q/2≤(L.card:ℝ):=by have hg:=dx.GN;linarith
 have ŭ:q-Ξ D κ q/(δ*q)≤(L.card:ℝ):=by linarith
 have hh:1≤h:=by dsimp[h];omega
 have ht:0<t:=Ă cJ (hh.trans dx.Q4);have hK:(ò.card:ℝ)≤(D:ℝ)*q^(D:ℝ):=by
  have Ns:(ò.card:ℝ)≤(D:ℝ)*(À F:ℝ)^D:=by exact_mod_cast K7
  simpa only[kK]using Ns
 by_cases Gz:(e' L:ℝ)≤q^(1/2+κ/4)
 ·have A9:((d' Å X L (q^(1/2-κ/3))).card:ℝ)≤q^(1+κ):=(q4 X L _ _ dx.T_one hE).trans dx.Mq;have AK:=jY hq bA X L (q^(1/2-κ/3)) (e' L) (dW b_.le _) (Ù _) A9 hL (fun p=>ś.mpr (fj L p));have cN:=xo D dx.Gq Bw hm Gz hE AK;have RX:4≤L.card:=by exact_mod_cast dx.Jm.trans hm
  have Uo:4*h≤L.card:=by exact_mod_cast dx.SU.trans hm
  have JP:2*t≤L.card:=by exact_mod_cast dx.SS.trans hm
  have h5:i' X L ò D (e' L) h t δ<1:=by have Ţ:=od (A:=A) D L.card (e' L) ò.card b_ ho hm RX Uo (Ù (ϲ Å X L)) Gz hK cN;exact(show i' X L ò D (e' L) h t δ≤bs D δ A κ q from Ţ).trans_lt dx.low
  exact jz X L ò D (e' L) h t δ ho ht JP (by omega) ml (fj L) h5
 ·let p:=Fe L;have hR:q^(1/2+κ/4)≤((ï L p).card:ℝ):=(a4 Gz).le;have hN:ρ*q/2≤((L\ï L p).card:ℝ):=iQ L q ρ (Ξ D κ q) δ ŭ dx.If ņ p;have M0:t≤(ï L p).card:=by exact_mod_cast dx.SO.trans hR
  have OR:t≤(L\ï L p).card:=by exact_mod_cast dx.SQ.trans hN
  have UB:2*h≤(ï L p).card:=by exact_mod_cast dx.SP.trans hR
  have UC:2*h≤(L\ï L p).card:=by exact_mod_cast dx.SR.trans hN
  have h5:hZ X L p ò D h t δ<1:=by have Ţ:=nr (A:=A) D (ï L p).card (L\ï L p).card ò.card b_ ho EV (Ù (Η Å X L)) (hE.trans (jN D Bw dx.Gq)) hR hN UB UC hK;exact(show hZ X L p ò D h t δ≤aY D δ ρ A κ q from Ţ).trans_lt dx.high
  exact ns X L p ò D h t δ ml ho hh dx.Q4 M0 OR h5
end à
end
section
open scoped Classical
namespace à
variable{F:Type*}[ē F][Ö F][É F]{D:ℕ}{δ ρ A:ℝ}
theorem kr(æ:ķ F D δ)(ho:0<δ)(EV:0<ρ)(hq:Å.Ϡ≤À F)(bA:Å.ϙ F)(dx:iU D δ ρ A Å.Ċ (À F))(ω:æ.Config)(B7:t6 æ (Å.Ċ/10) ω)(FA:iX æ (10*(D+1)) (è A (À F)) ω):as δ ρ ω:=by
 let q:ℝ:=À F;let κ:ℝ:=Å.Ċ;have b_:0<q:=Ă cy dx.Gq;have SV:δ*q≤æ.a5*q:=Î æ.lP b_.le;refine⟨?_,?_⟩;·intro l;have hl:=(B7.2 l).1;have Iz:=dx.Ff;change δ*q/2≤ø {Ñ l} (Ñ l) ω;linarith
 ·intro L hL Gx;by_contra r9;have ņ(p:Ç F):((ï L p).card:ℝ)<(1-ρ)*q:=a4 (fun hp=>r9 ⟨p,hp⟩);let K:=fk ω L;have hK:K.card≤À F:=(ã (gb ω L)).trans hL;have K5(p:Ç F):((ï K p).card:ℝ)<(1-ρ)*q:=(ś.mpr (ã (C4 (gb ω L) p))).trans_lt (ņ p);have kp:æ.a5*q^2-q^(3/2+κ/10)≤((Ĕ ∅ ω).card:ℝ):=by have h:=(zL.mp B7.1).1;linarith
  have ca(l:Æ F):((Ĕ {Ñ l} ω∩Ñ l).card:ℝ)≤æ.a5*q+((D:ℝ)+q^(1/2+κ/10)):=by have h:=(B7.2 l).2;change ø {Ñ l} (Ñ l) ω≤_;linarith
  have Nj:((Ĕ ∅ ω\L.biUnion Ñ).card:ℝ)≤2*q:=by dsimp only[q];exact_mod_cast Gx
  have hb:=v2 ω L æ.a5 δ (q^(3/2+κ/10)) ((D:ℝ)+q^(1/2+κ/10)) (2*q) ho æ.lP (by positivity) kp ca Nj hL;have ϫ:=vt D (κ:=κ) b_;rw[←ϫ]at hb;obtain⟨a,U7,ha,J2⟩:=lD (Ĕ ∅ ω) K æ.ò D δ ρ A ho EV hq bA dx æ.Fs æ.AR hK hb.1 hb.2 K5;exact FA.yt L a ha U7 J2
end à
end
section
open Filter Topology
open scoped Classical
namespace à
universe u
def fu(D:ℕ)(δ A q:ℝ):ℝ:=2*(1+q*(q+1))*Ò (-q^(2*(Å.Ċ/10))/(16*(D:ℝ)^5))+2*(q*(q+1))^(2*è A q)*Ò (-ao D (10*(D+1)) δ*(è A q:ℝ)^2)
theorem ur{F:Type*}[ē F][Ö F][É F]{D:ℕ}{δ ρ A:ℝ}(æ:ķ F D δ)(hD:0<D)(ho:0<δ)(EV:0<ρ)(hq:Å.Ϡ≤À F)(bA:Å.ϙ F)(dx:iU D δ ρ A Å.Ċ (À F)):æ.o7.é (fun ω=>¬as δ ρ ω)≤fu D δ A (À F):=by
 let h:=10*(D+1);let t:=è A (À F);have hh:0<h:=by dsimp[h];omega
 have ht:0<t:=Ă hh dx.Q4;have Ik:0<Å.Ċ/10:=by exact kJ Å.dw (by norm_num)
 have DD:Å.Ċ/10≤1/2:=by linarith[Å.m3]
 have B7:=æ.Ah (Å.Ċ/10) (by omega:1≤D) Ik DD;have FA:=æ.Ag h t hD hh ht ho;have pa:æ.o7.é (fun ω=>¬as δ ρ ω)≤æ.o7.é (fun ω=>¬t6 æ (Å.Ċ/10) ω∨¬iX æ h t ω):=by
  apply æ.o7.ϱ;intro ω fc;by_cases hc:t6 æ (Å.Ċ/10) ω;·right;intro RA;exact fc (kr æ ho EV hq bA dx ω hc RA)
  ·exact bz hc
 exact pa.trans ((æ.o7.dN _ _).trans (Ž B7 FA))
theorem qG(D:ℕ){δ A:ℝ}(hD:0<D)(ho:0<δ)(hA:5/ao D (10*(D+1)) δ<A):ϧ (fu D δ A) ϖ (𝓝 0):=by
 have FY:0<(D:ℝ):=by exact_mod_cast hD
 have I8:=po hD (show 0<10*(D+1)by omega) ho;have hc:=sl FY (show 0<Å.Ċ/10 from kJ Å.dw (by norm_num));have ht:=sk I8 hA;unfold fu;simpa only[C']using hc.add ht
theorem ir(D:ℕ)(δ ρ:ℝ)(hD:0<D)(ho:0<δ)(EV:0<ρ)(η:ℝ)(Rk:0<η):∃Q:ℕ,∀(F:Type u)[ē F][Ö F][É F],Q≤À F→Å.ϙ F→∀æ:ķ F D δ,1-η≤æ.o7.é (as δ ρ):=by let c0:=ao D (10*(D+1)) δ;have I8:0<c0:=po hD (by omega) ho;let A:=6/c0;have hA:0<A:=kJ (by norm_num) I8;have VH:5/c0<A:=div_lt_div_of_pos_right (by norm_num) I8;have JN:=rb D ho EV hA Å.dw Å.m3.le;have h5:∀ᶠq:ℝ in ϖ,fu D δ A q≤η:=(qG D hD ho VH).eventually_le_const Rk;obtain⟨R,hR⟩:=cM.mp (JN.and h5);refine⟨max ⌈R⌉₊ Å.Ϡ,?_⟩;intro F Ij Gs EU hQ bA æ;have Kb:R≤(À F:ℝ):=(sX R).trans (by exact_mod_cast(u2 ⌈R⌉₊ Å.Ϡ).trans hQ);have hq:Å.Ϡ≤À F:=(Bs ⌈R⌉₊ Å.Ϡ).trans hQ;obtain⟨dx,Ţ⟩:=hR (À F) Kb;have D8:=(ur æ hD ho EV hq bA dx).trans Ţ;rw[æ.o7.e6]at D8;linarith
end à
end
section
variable{F:Type*}[ē F]
theorem vv(d e:Õ F)(r_:d≠e):ms (fun p:Ë F=>(Ì d p,Ì e p)):=by
 constructor;·intro p q vP;exact ϛ r_ (ô Ϧ vP) (ô dK vP)
 ·intro z;obtain⟨p,hp,_⟩:=ο (d,z.1) (e,z.2) r_;exact⟨p,Prod.ext hp.1 hp.2⟩
noncomputable def r6(d e:Õ F)(r_:d≠e):Ë F≃F×F:=Ji (fun p:Ë F=>(Ì d p,Ì e p)) (vv d e r_)
@[simp]theorem EC(d e:Õ F)(r_:d≠e)(p:Ë F):r6 d e r_ p=(Ì d p,Ì e p):=rfl
theorem sp[Ö F][É F](p q:Ë F):(∑d:Õ F,if Ì d p=Ì d q then(1:ℝ)else 0)=if p=q then(À F:ℝ)+1 else 1:=by
 classical
  by_cases vP:p=q;·subst q;simp[cK]
  ·rw[gu vP];calc(∑d:Õ F,if Ì d p=Ì d q then(1:ℝ)else 0)=∑d:Õ F,if d=φ p q then(1:ℝ)else 0:=by apply ç rfl;intro d _;simp only[mA vP d]
   _=1:=Fintype.sum_ite_eq' _ _
end
section
variable{F:Type*}[ē F][ĉ:Ö F][É F]
def aC(U:Á (Ë F))(d:Õ F)(t:F):ℕ:=(U.filter (fun p=>Ì d p=t)).card
noncomputable def ϣ(U:Á (Ë F))(d:Õ F):ℝ:=(∑t:F,((aC U d t:ℝ)-(U.card:ℝ)/(À F:ℝ))^2)/(À F:ℝ)
theorem lR(U:Á (Ë F))(d:Õ F)(t:F):aC U d t≤À F:=by rw[←yK d t];apply ã;intro p hp;exact Ä.mpr ⟨Ý _,(Ä.mp hp).2⟩
theorem jK(U:Á (Ë F))(d:Õ F)(t:F):(aC U d t:ℝ)=∑p∈U,if Ì d p=t then(1:ℝ)else 0:=let _:=ĉ;by exact t' _ _
theorem y1(U:Á (Ë F))(d:Õ F):(∑t:F,(aC U d t:ℝ))=(U.card:ℝ):=by classical simp_rw[jK];rw[Ĵ];simp
private theorem rs(d:Õ F)(p p':Ë F):(∑t:F,(if Ì d p=t then(1:ℝ)else 0)*(if Ì d p'=t then(1:ℝ)else 0))=if Ì d p=Ì d p' then(1:ℝ)else 0:=by
 classical
  calc
  _=(if Ì d p=Ì d p then(1:ℝ)else 0)*(if Ì d p'=Ì d p then(1:ℝ)else 0):=by
   apply Ha (Ì d p);·intro t _ ht;simp[Ne.symm ht]
   ·simp
  _=_:=by simp[Oj]
theorem BD(U:Á (Ë F))(d:Õ F):(∑t:F,(aC U d t:ℝ)^2)=∑p∈U,∑p'∈U,if Ì d p=Ì d p' then(1:ℝ)else 0:=by classical simp_rw[jK,gE,Bz];rw[Ĵ];apply ç rfl;intro p hp;rw[Ĵ];apply ç rfl;intro p' K';exact rs d p p'
theorem yh(U:Á (Ë F)):(∑d:Õ F,∑t:F,(aC U d t:ℝ)^2)=(U.card:ℝ)^2+(À F:ℝ)*(U.card:ℝ):=by
 classical
  simp_rw[BD];rw[Ĵ];calc(∑p∈U,∑d:Õ F,∑p'∈U,if Ì d p=Ì d p' then(1:ℝ)else 0)=∑p∈U,∑p'∈U,if p=p' then(À F:ℝ)+1 else 1:=by apply ç rfl;intro p hp;rw[Ĵ];apply ç rfl;intro p' K';exact sp p p'
  _=∑p∈U,((À F:ℝ)+(U.card:ℝ)):=by
   apply ç rfl;intro p hp;calc
   _=∑p'∈U,((if p'=p then(À F:ℝ)else 0)+1):=by
    apply ç rfl;intro p' K';by_cases h:p'=p;·subst p';simp
    ·simp[h,Ne.symm h]
   _=_:=by simp[Ĥ,hp]
  _=_:=by simp only[ė,ĥ];ring
theorem iA(U:Á (Ë F))(d:Õ F):0≤ϣ U d:=by unfold ϣ;positivity
theorem DR(U:Á (Ë F))(d:Õ F):ϣ U d=(∑t:F,(aC U d t:ℝ)^2)/(À F:ℝ)-(U.card:ℝ)^2/(À F:ℝ)^2:=by
 have hq:(À F:ℝ)≠0:=ef (ϐ.mpr ŕ);have zZ:(∑t:F,((aC U d t:ℝ)-(U.card:ℝ)/(À F:ℝ))^2)=(∑t:F,(aC U d t:ℝ)^2)-(2*((U.card:ℝ)/(À F:ℝ)))*(U.card:ℝ)+(À F:ℝ)*((U.card:ℝ)/(À F:ℝ))^2:=by
  calc _=∑t:F,((aC U d t:ℝ)^2-(2*((U.card:ℝ)/(À F:ℝ)))*(aC U d t:ℝ)+((U.card:ℝ)/(À F:ℝ))^2):=by apply ç rfl;intro t ht;ring
  _=_:=by simp only[Ĥ,c6,←Ŋ,y1,ė,Ğ,ĥ]
 unfold ϣ;rw[zZ];field_simp;ring
theorem Dp(U:Á (Ë F)):(∑d:Õ F,ϣ U d)=(U.card:ℝ)-(U.card:ℝ)^2/(À F:ℝ)^2:=by have hq:(À F:ℝ)≠0:=ef (ϐ.mpr ŕ);simp_rw[DR];rw[c6,←KL,yh];simp only[ė,Ğ,ĥ,ie,cK,fs];field_simp;ring
theorem wj(U:Á (Ë F)):(∑d:Õ F,ϣ U d)≤(U.card:ℝ):=by rw[Dp];exact We _ (c5 (ť _) (ť _))
theorem tb(U:Á (Ë F)):(∑d:Õ F,ϣ U d)≤(À F:ℝ)^2:=by apply(wj U).trans;have h:=U.card_le_univ;rw[iR]at h;exact_mod_cast h
end
namespace Ã
variable{Ω I:Type*}[Ö Ω]
def variance(μ:Ã Ω)(f:Ω→ℝ):ℝ:=μ.È (fun ω=>(f ω-μ.È f)^2)
def covariance(μ:Ã Ω)(f g:Ω→ℝ):ℝ:=μ.È (fun ω=>(f ω-μ.È f)*(g ω-μ.È g))
theorem variance_nonneg(μ:Ã Ω)(f:Ω→ℝ):0≤μ.variance f:=μ.Bc (fun ω=>ť (f ω-μ.È f))
theorem ya(μ:Ã Ω)(f:Ω→ℝ):μ.covariance f f=μ.variance f:=by simp only[covariance,variance,gE]
theorem si(μ:Ã Ω)(f:Ω→ℝ)(b:ℝ):μ.variance f+(μ.È f-b)^2=μ.È (fun ω=>(f ω-b)^2):=by
 calc μ.variance f+(μ.È f-b)^2=μ.È (fun ω=>(f ω-μ.È f)^2+(2*(μ.È f-b))*(f ω-μ.È f)+(μ.È f-b)^2):=by rw[cm,cm,cF,jc,Š,Š];simp[variance]
 _=μ.È (fun ω=>(f ω-b)^2):=by grind
theorem lo(μ:Ã Ω)(f:Ω→ℝ)(b:ℝ):μ.variance f≤μ.È (fun ω=>(f ω-b)^2):=by have h:=μ.si f b;nlinarith
theorem variance_le_expectation_sq(μ:Ã Ω)(f:Ω→ℝ):μ.variance f≤μ.È (fun ω=>(f ω)^2):=by simpa using μ.lo f 0
theorem k2(μ:Ã Ω)(f g:Ω→ℝ):μ.covariance f g=μ.È (fun ω=>f ω*g ω)-μ.È f*μ.È g:=by
 calc μ.covariance f g=μ.È (fun ω=>f ω*g ω-μ.È g*f ω-μ.È f*g ω+μ.È f*μ.È g):=by unfold covariance;grind
 _=μ.È (fun ω=>f ω*g ω)-μ.È f*μ.È g:=by rw[cm,jc,jc,cF,cF,Š];ring
theorem Dn(μ:Ã Ω)(f g:Ω→ℝ):μ.variance (fun ω=>f ω+g ω)≤2*μ.variance f+2*μ.variance g:=by
 calc μ.variance (fun ω=>f ω+g ω)=μ.È (fun ω=>((f ω-μ.È f)+(g ω-μ.È g))^2):=by unfold variance;rw[cm];grind
 _≤μ.È (fun ω=>2*(f ω-μ.È f)^2+2*(g ω-μ.È g)^2):=by apply μ.am;intro ω;nlinarith[ť ((f ω-μ.È f)-(g ω-μ.È g))]
 _=2*μ.variance f+2*μ.variance g:=by rw[cm,cF,cF];rfl
theorem Κ(μ:Ã Ω)(S:Á I)(f:I→Ω→ℝ):μ.È (fun ω=>∑i∈S,f i ω)=∑i∈S,μ.È (f i):=by simp[È,Ŋ];exact Ĵ
theorem t1(μ:Ã Ω)(S:Á I)(f:I→Ω→ℝ)(g:Ω→ℝ):μ.covariance (fun ω=>∑i∈S,f i ω) g=∑i∈S,μ.covariance (f i) g:=by unfold covariance;rw[Κ μ S f];simp_rw[←c6,c7];exact Κ μ S (fun i ω=>(f i ω-μ.È (f i))*(g ω-μ.È g))
theorem sQ(μ:Ã Ω)(S:Á I)(g:Ω→ℝ)(f:I→Ω→ℝ):μ.covariance g (fun ω=>∑i∈S,f i ω)=∑i∈S,μ.covariance g (f i):=by unfold covariance;rw[Κ μ S f];simp_rw[←c6,Ŋ];exact Κ μ S (fun i ω=>(g ω-μ.È g)*(f i ω-μ.È (f i)))
theorem x2(μ:Ã Ω)(S:Á I)(f:I→Ω→ℝ):μ.variance (fun ω=>∑i∈S,f i ω)≤S.card*∑i∈S,μ.variance (f i):=by
 classical
  calc μ.variance (fun ω=>∑i∈S,f i ω)=μ.È (fun ω=>(∑i∈S,(f i ω-μ.È (f i)))^2):=by simp[variance,Κ]
  _≤μ.È (fun ω=>S.card*∑i∈S,(f i ω-μ.È (f i))^2):=by apply μ.am;intro ω;simpa using(qC S (fun _:I=>1) (fun i=>f i ω-μ.È (f i)))
  _=S.card*∑i∈S,μ.variance (f i):=by simp[cF,Κ,variance]
theorem jp(μ:Ã Ω)(S:Á I)(f:I→Ω→ℝ)(PN:∀i∈S,∀j∈S,i≠j→μ.covariance (f i) (f j)=0):μ.variance (fun ω=>∑i∈S,f i ω)=∑i∈S,μ.variance (f i):=by
 classical
  rw[←ya μ (fun ω=>∑i∈S,f i ω),t1];apply ç rfl;intro i hi;rw[sQ];calc(∑j∈S,μ.covariance (f i) (f j))=μ.covariance (f i) (f i):=by apply Ha i;all_goals grind
  _=μ.variance (f i):=ya μ (f i)
theorem vi(μ:Ã Ω)(f:Ω→ℝ){L:ℝ}(QU:∀ω,0≤f ω)(UE:∀ω,f ω≤L):μ.variance f≤L^2:=by
 calc μ.variance f≤μ.È (fun ω=>(f ω)^2):=μ.variance_le_expectation_sq f
 _≤μ.È (fun _=>L^2):=μ.am (fun ω=>ď (QU ω) (UE ω) 2)
 _=L^2:=μ.Š (L^2)
theorem IK(μ:Ã Ω)(f:Ω→ℝ){t:ℝ}(ht:0<t):μ.é (fun ω=>t≤|f ω-μ.È f|)≤μ.variance f/t^2:=by
 calc μ.é (fun ω=>t≤|f ω-μ.È f|)≤μ.é (fun ω=>t^2≤(f ω-μ.È f)^2):=by apply μ.ϱ;intro ω I5;simpa using ď ht.le I5 2
 _≤μ.variance f/t^2:=μ.e4 (fun ω=>(f ω-μ.È f)^2) (fun ω=>ť (f ω-μ.È f)) (gF ht 2)
theorem ut(μ:Ã Ω)(f:Ω→ℝ)(m t:ℝ)(hm:μ.È f≤ m)(ht:0<t):μ.é (fun ω=>m+t<f ω)≤μ.variance f/t^2:=by
 calc μ.é (fun ω=>m+t<f ω)≤μ.é (fun ω=>t≤|f ω-μ.È f|):=by apply μ.ϱ;grind
 _≤μ.variance f/t^2:=μ.IK f ht
end Ã
section
variable{F:Type*}[ē F][Ö F]
theorem cb(d e:Õ F)(r_:d≠e)(f g:F→ℝ):(Ã.uniform (Ë F)).È (fun p=>f (Ì d p)*g (Ì e p))=(Ã.uniform F).È f*(Ã.uniform F).È g:=by
 calc _=((Ã.uniform (Ë F)).map (r6 d e r_)).È (fun z:F×F=>f z.1*g z.2):=by rw[Ã.jd];rfl
 _=((Ã.uniform F).prod (Ã.uniform F)).È (fun z:F×F=>f z.1*g z.2):=by rw[Ã.cW,Ã.sj]
 _=(Ã.uniform F).È (fun t=>f t*(Ã.uniform F).È g):=by rw[Ã.wT];simp only[Ã.cF]
 _=_:=by simp only[Ã.È,←a1,c7]
theorem dF(d:Õ F)(f:F→ℝ):(Ã.uniform (Ë F)).È (fun p=>f (Ì d p))=(Ã.uniform F).È f:=by cases d with|none=>simpa only[Ã.Š,kH]using cb (F:=F) none (some 0) (by simp) f (fun _=>1)|some a=>simpa only[Ã.Š,kH]using cb (F:=F) (some a) none (by simp) f (fun _=>1)
theorem rd(d e:Õ F)(r_:d≠e)(f g:F→ℝ):(Ã.uniform (Ë F)).covariance (fun p=>f (Ì d p)) (fun p=>g (Ì e p))=0:=by rw[Ã.k2,cb d e r_ f g,dF d f,dF e g,Aw]
theorem ff(d:Õ F)(c:F)(f:F→ℝ):(Ã.uniform (Ë F)).È (fun p=>f (Ì d p+c))=(Ã.uniform F).È f:=by rw[dF d (fun t=>f (t+c)),Ã.gX,Ã.gX];apply ô (fun s:ℝ=>s/(À F:ℝ));simpa only[Equiv.coe_addRight]using L2 (Equiv.addRight c) f
variable[É F]
theorem fB(U:Á (Ë F))(d:Õ F)(c:F):(Ã.uniform (Ë F)).È (fun p=>(aC U d (Ì d p+c):ℝ))=(U.card:ℝ)/(À F:ℝ):=by
 calc _=(Ã.uniform F).È (fun t=>(aC U d t:ℝ)):=ff d c _
 _=_:=by rw[Ã.gX,y1]
theorem pM(U:Á (Ë F))(d:Õ F)(c:F):(Ã.uniform (Ë F)).variance (fun p=>(aC U d (Ì d p+c):ℝ))=ϣ U d:=by
 unfold Ã.variance;rw[fB];calc _=(Ã.uniform F).È (fun t=>((aC U d t:ℝ)-(U.card:ℝ)/(À F:ℝ))^2):=ff d c _
 _=ϣ U d:=by rw[Ã.gX];rfl
end
namespace ċ
variable{F:Type*}[ē F][ĉ:Ö F][É F]{n:ℕ}
def cn(U:Á (Ë F))(d:Õ F)(c:F)(x:Ë F):ℝ:=(aC U d (Ì d x+c):ℝ)
def dA(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n)(bP:õ n→Á (Õ F))(x:Ë F):ℝ:=∑i∈I,∑d∈bP i,∑u∈Ê.W i,∑v∈Ê.W j,cn (U i) d (Ì d (v-u)) x
def mw(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n):Ë F→ℝ:=dA Ê I U j Ê.bP
def tc(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n):Ë F→ℝ:=dA Ê I U j (fun _=>Ê.bP j)
def b2(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n)(x:Ë F):ℝ:=mw Ê I U j x+tc Ê I U j x
def Τ(I:Á (õ n))(U:õ n→Á (Ë F)):ℝ:=∑i∈I,(U i).card
def eG(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n):ℝ:=∑i∈I,∑d∈Ê.bP j,ϣ (U i) d
theorem Dt(U:Á (Ë F))(d:Õ F)(c:F)(x:Ë F):cn U d c x≤À F:=by change(aC U d (Ì d x+c):ℝ)≤À F;exact_mod_cast lR U d (Ì d x+c)
theorem vV(U:Á (Ë F))(d:Õ F)(c:F):(Ã.uniform (Ë F)).È (cn U d c)=U.card/À F:=fB U d c
theorem ye(U:Á (Ë F))(d:Õ F)(c:F):(Ã.uniform (Ë F)).variance (cn U d c)=ϣ U d:=pM U d c
private theorem bT{A:Type*}(s:Á A)(N:ℕ)(f:A→ℝ)(b:ℝ)(ġ:s.card≤N)(hb:0≤b)(hf:∀a∈s,f a≤b):(∑a∈s,f a)≤N*b:=by
 calc(∑a∈s,f a)≤∑_a∈s,b:=Ô hf
 _=s.card*b:=by simp
 _≤N*b:=Î (by gcongr) hb
private theorem AC{A B C:Type*}(s:Á A)(t:Á B)(u:Á C)(N:ℕ)(f:A→B→C→ℝ)(b:ℝ)(hs:s.card≤N)(ht:t.card≤N)(hu:u.card≤N)(hb:0≤b)(hf:∀a∈s,∀c∈t,∀e∈u,f a c e≤b):(∑a∈s,∑c∈t,∑e∈u,f a c e)≤N^3*b:=by
 calc _≤N*(N*(N*b)):=by apply bT s N _ _ hs (by positivity);intro a ha;apply bT t N _ _ ht (by positivity);intro c hc;exact bT u N _ b hu hb (hf a ha c hc)
 _=_:=by ring
private theorem e3{A Ω:Type*}[Ö Ω](mu:Ã Ω)(s:Á A)(N:ℕ)(f:A→Ω→ℝ)(hs:s.card≤N):mu.variance (fun x=>∑a∈s,f a x)≤N*∑a∈s,mu.variance (f a):=by refine(mu.x2 s f).trans ?_;apply Î (by gcongr);exact χ (fun a _=>mu.variance_nonneg (f a))
private theorem xc{A B C Ω:Type*}[Ö Ω](mu:Ã Ω)(s:Á A)(t:Á B)(u:Á C)(N:ℕ)(f:A→B→C→Ω→ℝ)(hs:s.card≤N)(ht:t.card≤N)(hu:u.card≤N):mu.variance (fun x=>∑a∈s,∑b∈t,∑c∈u,f a b c x)≤N^3*∑a∈s,∑b∈t,∑c∈u,mu.variance (f a b c):=by
 calc _≤N*∑a∈s,mu.variance (fun x=>∑b∈t,∑c∈u,f a b c x):=e3 mu s N _ hs
 _≤N*∑a∈s,N*∑b∈t,N*∑c∈u,mu.variance (f a b c):=by apply Í _ (Ù N);apply Ô;intro a ha;refine(e3 mu t N _ ht).trans ?_;apply Í _ (Ù N);apply Ô;intro b hb;exact e3 mu u N _ hu
 _=_:=by simp[←Ŋ];ring
theorem r8(D:ℕ)(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n)(bP:õ n→Á (Õ F))(hW:∀i,(Ê.W i).card≤D)(GF:∀i,(bP i).card≤D)(x:Ë F):dA Ê I U j bP x≤D^3*I.card*À F:=by
 calc _≤∑_i∈I,(D:ℝ)^3*À F:=by apply Ô;intro i hi;exact AC (bP i) (Ê.W i) (Ê.W j) D _ _ (GF i) (hW i) (hW j) (Ù _) (fun d _ u _ v _=>Dt (U i) d (Ì d (v-u)) x)
 _=_:=by simp;ring
theorem gz(D:ℕ)(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n)(bP:õ n→Á (Õ F))(hW:∀i,(Ê.W i).card≤D)(GF:∀i,(bP i).card≤D):(Ã.uniform (Ë F)).È (dA Ê I U j bP)≤D^3*Τ I U/À F:=by
 calc _=∑i∈I,∑d∈bP i,∑u∈Ê.W i,∑v∈Ê.W j,(U i).card/(À F:ℝ):=by unfold dA;simp_rw[Ã.Κ];simp_rw[vV]
 _≤∑i∈I,D^3*((U i).card/(À F:ℝ)):=by apply Ô;intro i hi;exact AC (bP i) (Ê.W i) (Ê.W j) D _ _ (GF i) (hW i) (hW j) (by positivity) (fun _ _ _ _ _ _=>x1)
 _=_:=by simp[Τ,←Ŋ,←KL];ring
theorem F1(D:ℕ)(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n)(x:Ë F):b2 Ê I U j x≤2*D^3*I.card*À F:=by have ht:=r8 D Ê I U j Ê.bP Ρ.2.1 Ρ.2.2.1 x;have hs:=r8 D Ê I U j (fun _=>Ê.bP j) Ρ.2.1 (fun _=>Ρ.2.2.1 j) x;unfold b2 mw tc;grind
theorem vW(D:ℕ)(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n):(Ã.uniform (Ë F)).È (b2 Ê I U j)≤2*D^3*Τ I U/À F:=by have ht:=gz D Ê I U j Ê.bP Ρ.2.1 Ρ.2.2.1;have hs:=gz D Ê I U j (fun _=>Ê.bP j) Ρ.2.1 (fun _=>Ρ.2.2.1 j);unfold b2;rw[Ã.cm];change(Ã.uniform (Ë F)).È (dA Ê I U j Ê.bP)+(Ã.uniform (Ë F)).È (dA Ê I U j (fun _=>Ê.bP j))≤_;grind
theorem Ad(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n):0≤eG Ê I U j:=χ (fun i _=>χ (fun d _=>iA (U i) d))
theorem xe(D:ℕ)(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n):(Ã.uniform (Ë F)).variance (tc Ê I U j)≤(D:ℝ)^5*I.card*eG Ê I U j:=by
 let mu:=Ã.uniform (Ë F);have K4(i:õ n):mu.variance (fun x=>∑d∈Ê.bP j,∑u∈Ê.W i,∑v∈Ê.W j,cn (U i) d (Ì d (v-u)) x)≤(D:ℝ)^5*∑d∈Ê.bP j,ϣ (U i) d:=by
  calc _≤(D:ℝ)^3*∑d∈Ê.bP j,∑u∈Ê.W i,∑v∈Ê.W j,mu.variance (cn (U i) d (Ì d (v-u))):=xc mu (Ê.bP j) (Ê.W i) (Ê.W j) D _ (Ρ.2.2.1 j) (Ρ.2.1 i) (Ρ.2.1 j)
  _=(D:ℝ)^3*∑d∈Ê.bP j,∑_u∈Ê.W i,∑_v∈Ê.W j,ϣ (U i) d:=by simp only[mu,ye]
  _≤(D:ℝ)^3*∑d∈Ê.bP j,(D:ℝ)*((D:ℝ)*ϣ (U i) d):=by apply Í _ (by simp);apply Ô;intro d hd;apply bT (Ê.W i) D _ _ (Ρ.2.1 i) (ą (Ù D) (iA (U i) d));intro u hu;exact bT (Ê.W j) D _ _ (Ρ.2.1 j) (iA (U i) d) (fun _ _=>x1)
  _=_:=by simp only[←Ŋ];ring
 calc _≤(I.card:ℝ)*∑i∈I,mu.variance (fun x=>∑d∈Ê.bP j,∑u∈Ê.W i,∑v∈Ê.W j,cn (U i) d (Ì d (v-u)) x):=mu.x2 I _
 _≤(I.card:ℝ)*∑i∈I,(D:ℝ)^5*∑d∈Ê.bP j,ϣ (U i) d:=Í (Ô (fun i _=>K4 i)) (Ù _)
 _=_:=by simp only[eG,←Ŋ];ring
def aw(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n)(d:Õ F)(t:F):ℝ:=∑i∈I.filter (fun i=>d∈Ê.bP i),∑u∈Ê.W i,∑v∈Ê.W j,(aC (U i) d (t+Ì d (v-u)):ℝ)
theorem sm(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n)(d:Õ F)(t:F):0≤aw Ê I U j d t:=let _:=ĉ;χ (fun i _=>χ (fun u _=>χ (fun v _=>Ù _)))
theorem wg(D:ℕ)(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n)(d:Õ F)(t:F):aw Ê I U j d t≤D^3*À F:=by
 have ŭ:(I.filter (fun i=>d∈Ê.bP i)).card≤D:=by refine(ã ?_).trans (Ρ.2.2.2 d);grind
 calc _≤D*((D:ℝ)*(D*À F)):=by apply bT _ D _ _ ŭ (by positivity);intro i hi;apply bT _ D _ _ (Ρ.2.1 i) (by positivity);intro u hu;apply bT _ D _ _ (Ρ.2.1 j) (Ù _);intro v hv;exact_mod_cast lR (U i) d (t+Ì d (v-u))
 _=_:=by ring
theorem vl(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n)(x:Ë F):mw Ê I U j x=∑d∈I.biUnion Ê.bP,aw Ê I U j d (Ì d x):=let _:=ĉ;by
 classical
  unfold aw;simp[bf];rw[Ĵ];apply ç rfl;intro i hi;have cY:(I.biUnion Ê.bP).filter (fun d=>d∈Ê.bP i)=Ê.bP i:=by grind
  rw[←bf,cY];rfl
theorem xd(D:ℕ)(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n):(Ã.uniform (Ë F)).variance (mw Ê I U j)≤(D:ℝ)^7*I.card*(À F:ℝ)^2:=by
 let mu:=Ã.uniform (Ë F);let S:=I.biUnion Ê.bP;have hS:S.card≤I.card*D:=by
  refine ř.trans ?_;calc(∑i∈I,(Ê.bP i).card)≤∑_i∈I,D:=Ô (fun i _=>Ρ.2.2.1 i)
  _=I.card*D:=by simp
 have dr:mw Ê I U j=fun x=>∑d∈S,aw Ê I U j d (Ì d x):=by funext x;exact vl Ê I U j x
 rw[dr];calc _=∑d∈S,mu.variance (fun x=>aw Ê I U j d (Ì d x)):=by apply mu.jp;intro d hd e he J6;exact rd d e J6 (aw Ê I U j d) (aw Ê I U j e)
 _≤∑_d∈S,((D:ℝ)^3*À F)^2:=by apply Ô;intro d hd;exact mu.vi _ (fun x=>sm Ê I U j d (Ì d x)) (fun x=>wg D Ê Ρ I U j d (Ì d x))
 _=(S.card:ℝ)*((D:ℝ)^3*À F)^2:=by simp
 _≤((I.card*D:ℕ):ℝ)*((D:ℝ)^3*À F)^2:=Î (by gcongr) (ť _)
 _=_:=by grind
theorem yf(D:ℕ)(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n):(Ã.uniform (Ë F)).variance (b2 Ê I U j)≤2*D^7*I.card*À F^2+2*D^5*I.card*eG Ê I U j:=by have ht:=xd D Ê Ρ I U j;have hs:=xe D Ê Ρ I U j;have qc:=(Ã.uniform (Ë F)).Dn (mw Ê I U j) (tc Ê I U j);change(Ã.uniform (Ë F)).variance (fun x=>mw Ê I U j x+tc Ê I U j x)≤_;grind
end ċ
namespace ċ
variable{F:Type*}[ē F][Ö F][É F]{n K:ℕ}
theorem qr(D:ℕ)(Ê:Data F n)(Ρ:Bounded D Ê)(E:Á (ñ n K))(d:Õ F):(E.filter (fun e=>d∈Ê.bP e.1)).card≤K*D:=by
 have bA:E.filter (fun e=>d∈Ê.bP e.1)⊆(Û.filter (fun i=>d∈Ê.bP i))×ˢ(Û:Á (õ K)):=by intro e he;apply İ.mpr;exact⟨Ä.mpr ⟨Ý _,(Ä.mp he).2⟩,Ý _⟩
 calc _≤((Û.filter (fun i=>d∈Ê.bP i))×ˢ(Û:Á (õ K))).card:=ã bA
 _=(Û.filter (fun i=>d∈Ê.bP i)).card*K:=by simp
 _≤D*K:=eA K (Ρ.2.2.2 d)
 _=K*D:=jG _ _
theorem z9(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(E:Á (ñ n K)):(∑e∈E,eG Ê I U e.1)=∑i∈I,∑d:Õ F,((E.filter (fun e=>d∈Ê.bP e.1)).card:ℝ)*ϣ (U i) d:=by
 classical
  unfold eG;rw[Ĵ];apply ç rfl;intro i hi;calc _=∑e∈E,∑d:Õ F,if d∈Ê.bP e.1 then ϣ (U i) d else 0:=by apply ç rfl;intro e he;rw[←bf];simp
  _=∑d:Õ F,∑e∈E,if d∈Ê.bP e.1 then ϣ (U i) d else 0:=Ĵ
  _=_:=by apply ç rfl;intro d hd;rw[←bf];simp
theorem z8(D:ℕ)(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(U:õ n→Á (Ë F))(E:Á (ñ n K)):(∑e∈E,eG Ê I U e.1)≤(K:ℝ)*D*I.card*(À F:ℝ)^2:=by
 rw[z9];calc _≤∑i∈I,∑d:Õ F,((K:ℝ)*D)*ϣ (U i) d:=by apply Ô;intro i hi;apply Ô;intro d hd;exact Î (by exact_mod_cast qr D Ê Ρ E d) (iA (U i) d)
 _=∑i∈I,((K:ℝ)*D)*∑d:Õ F,ϣ (U i) d:=by simp only[Ŋ]
 _≤∑_i∈I,((K:ℝ)*D)*(À F:ℝ)^2:=by apply Ô;intro i hi;exact Í (tb (U i)) (by positivity)
 _=_:=by simp;ring
end ċ
namespace ċ
section
variable{ι ε β:Type*}[É β]
theorem gR(U:Á β)(E:Á ε)(L:ε→Á β):U.card≤(U\E.biUnion L).card+∑e∈E,(U∩L e).card:=by
 have mK:=gh U (E.biUnion L);have Ū:(U∩E.biUnion L).card≤∑e∈E,(U∩L e).card:=by rw[Finset.inter_biUnion];exact ř
 omega
theorem eC(I:Á ι)(U:ι→Á β)(E:Á ε)(L:ε→ι→Á β):(∑i∈I,(U i).card)≤(∑i∈I,(U i\E.biUnion (fun e=>L e i)).card)+∑e∈E,∑i∈I,(U i∩L e i).card:=by
 calc(∑i∈I,(U i).card)≤∑i∈I,((U i\E.biUnion (fun e=>L e i)).card+∑e∈E,(U i∩L e i).card):=Ô fun i _=>gR (U i) E (fun e=>L e i)
 _=_:=by rw[Ĥ,Ĵ]
theorem ka(I:Á ι)(U:ι→Á β)(E:Á ε)(L:ε→ι→Á β):(∑i∈I,((U i).card:ℝ))-(∑i∈I,((U i\E.biUnion (fun e=>L e i)).card:ℝ))≤∑e∈E,∑i∈I,((U i∩L e i).card:ℝ):=by have CV:=eC I U E L;have fb:=(ś (α:=ℝ)).mpr CV;simp at fb;grind
end
section
variable{F:Type*}[ē F][ĉ:Ö F][É F]{n K:ℕ}
noncomputable def ż(Ê:Data F n)(U:õ n→Á (Ë F))(E:Á (ñ n K))(ì:dh F n K)(i:õ n):Á (Ë F):=by classical exact(U i).filter (ϑ Ê E ì i)
@[simp]theorem kk(Ê:Data F n)(U:õ n→Á (Ë F))(E:Á (ñ n K))(ì:dh F n K)(i:õ n)(b:Ë F):b∈ż Ê U E ì i↔b∈U i∧ϑ Ê E ì i b:=let _:=ĉ;by classical simp[ż]
noncomputable def bb(Ê:Data F n)(U:Á (Ë F))(i j:õ n)(x:Ë F):Á (Ë F):=by classical exact U.filter fun b=>dt Ê i j b x
@[simp]theorem pz(Ê:Data F n)(U:Á (Ë F))(i j:õ n)(x b:Ë F):b∈bb Ê U i j x↔b∈U∧dt Ê i j b x:=let _:=ĉ;by classical simp[bb]
theorem nB(Ê:Data F n)(U:õ n→Á (Ë F))(E:Á (ñ n K))(ì:dh F n K)(i:õ n):ż Ê U E ì i=U i\E.biUnion (fun e=>bb Ê (U i) i e.1 (ì e)):=by classical ext b;simp only[kk,Ą,Ď,pz,ϑ];grind
theorem rW(Ê:Data F n)(P E:Á (ñ n K))(ì:dh F n K)(i:õ n):ż Ê (ab Ê P ì) E ì i=ab Ê (P∪E) ì i:=by classical ext b;simp only[kk,mj,ϑ];grind
theorem dn(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(E:Á (ñ n K))(ì:dh F n K):(∑i∈I,((U i).card:ℝ))-(∑i∈I,((ż Ê U E ì i).card:ℝ))≤∑e∈E,∑i∈I,((bb Ê (U i) i e.1 (ì e)).card:ℝ):=by classical have h:=ka I U E (fun e i=>bb Ê (U i) i e.1 (ì e));simpa[nB,bb,Finset.inter_filter]using h
end
variable{F:Type*}[ē F][Ö F][É F]{n K:ℕ}
theorem kz(Ê:Data F n)(U:Á (Ë F))(i j:õ n)(x:Ë F):((bb Ê U i j x).card:ℝ)≤(∑d∈Ê.bP i,∑u∈Ê.W i,∑v∈Ê.W j,cn U d (Ì d (v-u)) x)+(∑d∈Ê.bP j,∑u∈Ê.W i,∑v∈Ê.W j,cn U d (Ì d (v-u)) x):=by
 classical
  let Hf:Õ F→Ë F→Ë F→Á (Ë F):=fun d u v=>U.filter fun b=>Ì d b=Ì d x+Ì d (v-u);let DI:Á (Õ F)→Á (Ë F):=fun ds=>ds.biUnion fun d=>(Ê.W i).biUnion fun u=>(Ê.W j).biUnion fun v=>Hf d u v;have Ū:bb Ê U i j x⊆DI (Ê.bP i)∪DI (Ê.bP j):=by intro b hb;obtain⟨Mu,CX⟩:=(pz Ê U i j x b).mp hb;obtain⟨u,hu,v,hv,d,hd,dr⟩:=(oJ Ê i j b x).mp CX;grind
  have ŭ(ds:Á (Õ F)):(DI ds).card≤∑d∈ds,∑u∈Ê.W i,∑v∈Ê.W j,(Hf d u v).card:=by dsimp only[DI];refine ř.trans (Ô ?_);intro d hd;refine ř.trans (Ô ?_);intro u hu;exact ř
  have CV:=(ã Ū).trans ((Χ _ _).trans (v_ (ŭ (Ê.bP i)) (ŭ (Ê.bP j))));have fb:=(ś (α:=ℝ)).mpr CV;simpa only[cK,bo,Hf,cn,aC]using fb
theorem jV(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n)(x:Ë F):(∑i∈I,((bb Ê (U i) i j x).card:ℝ))≤b2 Ê I U j x:=by
 calc _≤∑i∈I,((∑d∈Ê.bP i,∑u∈Ê.W i,∑v∈Ê.W j,cn (U i) d (Ì d (v-u)) x)+(∑d∈Ê.bP j,∑u∈Ê.W i,∑v∈Ê.W j,cn (U i) d (Ì d (v-u)) x)):=Ô fun i _=>kz Ê (U i) i j x
 _=b2 Ê I U j x:=by rw[Ĥ];rfl
theorem rV(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(E:Á (ñ n K))(ì:dh F n K):Τ I U-Τ I (ż Ê U E ì)≤∑e∈E,b2 Ê I U e.1 (ì e):=by refine(dn Ê I U E ì).trans ?_;exact Ô fun e _=>jV Ê I U e.1 (ì e)
end ċ
section
open scoped Classical
namespace ċ
variable{Ω A:Type*}[Ö Ω]
theorem e5(mu:Ã Ω)(S:Á A)(P:A→Ω→Prop):mu.é (fun x=>∃a∈S,P a x)≤∑a∈S,mu.é (P a):=by
 classical
  calc
  _≤ mu.È (fun x=>∑a∈S,if P a x then(1:ℝ)else 0):=by
   apply mu.gY;·intro x;exact χ (fun a _=>by by_cases h:P a x<;>simp[h])
   ·rintro x⟨a,ha,G5⟩;calc 1=(if P a x then(1:ℝ)else 0):=by rw[v9 G5]
    _≤∑b∈S,if P b x then(1:ℝ)else 0:=Hb (f:=fun b=>if P b x then(1:ℝ)else 0) (fun b _=>by by_cases h:P b x<;>simp[h]) ha
  _=∑a∈S,mu.é (P a):=by rw[Ã.Κ];simp_rw[←Ã.Ŝ]
variable{E:Type*}[Ö E][É E]{X:E→Type*}[∀e,Ö (X e)]
theorem mB(mu:∀e,Ã (X e))(S:Á E)(P:∀e,X e→Prop):(Ã.pi mu).é (fun x=>∀e∈S,P e (x e))=∏e∈S,(mu e).é (P e):=by
 classical
  rw[Ã.zQ mu (fun e x=>e∈S→P e x)];have Jz(e:E):(mu e).é (fun x=>e∈S→P e x)=if e∈S then(mu e).é (P e)else 1:=by by_cases he:e∈S<;>simp[he]
  simp_rw[Jz];rw[←Finset.prod_filter];simp
theorem pX(mu:∀e,Ã (X e))(S:Á E)(P:∀e,X e→Prop)(r:ℕ)(p:ℝ)(hp:0≤p)(hP:∀e∈S,(mu e).é (P e)≤p):(Ã.pi mu).é (fun x=>r≤(S.filter (fun e=>P e (x e))).card)≤(2:ℝ)^S.card*p^r:=by
 classical
  have FC(x:∀e,X e)(hx:r≤(S.filter (fun e=>P e (x e))).card):∃T∈S.powersetCard r,∀e∈T,P e (x e):=by
   obtain⟨T,hT,ġ⟩:=sg hx;refine⟨T,nH.mpr ⟨?_,ġ⟩,?_⟩;·exact fun e he=>(Ä.mp (hT he)).1
   ·exact fun e he=>(Ä.mp (hT he)).2
  have tD(T:Á E)(hT:T∈S.powersetCard r):(Ã.pi mu).é (fun x=>∀e∈T,P e (x e))≤p^r:=by
   rcases nH.mp hT with⟨Sq,ġ⟩;rw[mB];calc
   (∏e∈T,(mu e).é (P e))≤∏_e∈T,p:=by
    apply lK;·exact fun e _=>(mu e).zb (P e)
    ·exact fun e he=>hP e (Sq he)
   _=p^r:=by simp[ġ]
  have ŭ:(S.powersetCard r).card≤2^S.card:=by rw[←Finset.card_powerset];apply ã;intro T hT;exact HW.mpr (nH.mp hT).1
  calc _≤(Ã.pi mu).é (fun x=>∃T∈S.powersetCard r,∀e∈T,P e (x e)):=(Ã.pi mu).ϱ FC
  _≤∑T∈S.powersetCard r,(Ã.pi mu).é (fun x=>∀e∈T,P e (x e)):=e5 _ _ _
  _≤∑_T∈S.powersetCard r,p^r:=Ô tD
  _=((S.powersetCard r).card:ℝ)*p^r:=by simp
  _≤(2:ℝ)^S.card*p^r:=Î (by exact_mod_cast ŭ) (ϯ hp _)
end ċ
end
namespace ċ
theorem up{Ω:Type*}[Ö Ω](μ:Ã Ω)(Z:Ω→ℝ)(D m q γ C M:ℝ)(hm:0< m)(hq:0<q)(yT:0<γ)(pA:μ.È Z≤C*M/q)(Jv:μ.variance Z≤2*D^7*m*q^2+2*D^5*m^2*q*î q):μ.é (fun x=>C*M/q+γ*m*q<Z x)≤2*D^7/(γ^2*m)+2*D^5/(γ^2*î q):=by
 have ht:0<γ*m*q:=bm (bm yT hm) hq;have hs:0<î q:=g3.mpr hq;calc μ.é (fun x=>C*M/q+γ*m*q<Z x)≤μ.variance Z/(γ*m*q)^2:=μ.ut Z (C*M/q) (γ*m*q) pA ht
 _≤(2*D^7*m*q^2+2*D^5*m^2*q*î q)/(γ*m*q)^2:=Ę Jv (ť _)
 _=2*D^7/(γ^2*m)+(2*D^5/γ^2)*(î q/q):=by field_simp[yT.ne',hm.ne',hq.ne']
 _=2*D^7/(γ^2*m)+(2*D^5/γ^2)*(1/î q):=by rw[Real.sqrt_div_self']
 _=2*D^7/(γ^2*m)+2*D^5/(γ^2*î q):=by field_simp[yT.ne',hm.ne',hs.ne']
theorem ti(D m q C γ:ℝ)(hD:0≤D)(hm:0< m)(hq:1≤q)(hC:0<C)(yT:0<γ)(Į:q/(4*C)< m):2*D^7/(γ^2*m)+2*D^5/(γ^2*î q)≤((8*C*D^7+2*D^5)/γ^2)/î q:=by
 have hs:0<î q:=g3.mpr (Ă cy hq);have RC:î q≤q:=Real.sqrt_le_self_iff.mpr (bn hq);have R6:0<γ^2:=gF yT 2;have VI:0<4*C:=bm (by norm_num) hC;have T7:î q≤(4*C)*m:=by
  calc î q≤q:=RC
  _≤ m*(4*C):=((zK VI).mp Į).le
  _=(4*C)*m:=c9 _ _
 have PO:0≤2*D^7*γ^2:=ą (ą (by norm_num) (ϯ hD 7)) R6.le;have eI:2*D^7/(γ^2*m)≤8*C*D^7/(γ^2*î q):=by
  apply(div_le_div_iff₀ (bm R6 hm) (bm R6 hs)).mpr;calc(2*D^7)*(γ^2*î q)=(2*D^7*γ^2)*î q:=by ring
  _≤(2*D^7*γ^2)*((4*C)*m):=Í T7 PO
  _=(8*C*D^7)*(γ^2*m):=by ring
 calc 2*D^7/(γ^2*m)+2*D^5/(γ^2*î q)≤8*C*D^7/(γ^2*î q)+2*D^5/(γ^2*î q):=Ž eI x1
 _=((8*C*D^7+2*D^5)/γ^2)/î q:=by rw[←add_div,div_div]
theorem pV{Ω:Type*}[Ö Ω](μ:Ã Ω)(Z:Ω→ℝ)(D m q γ C M:ℝ)(hD:0≤D)(hm:0< m)(hq:1≤q)(yT:0<γ)(hC:0<C)(Į:q/(4*C)< m)(pA:μ.È Z≤C*M/q)(Jv:μ.variance Z≤2*D^7*m*q^2+2*D^5*m^2*q*î q):μ.é (fun x=>C*M/q+γ*m*q<Z x)≤((8*C*D^7+2*D^5)/γ^2)/î q:=by exact(up μ Z D m q γ C M hm (Ă cy hq) yT pA Jv).trans (ti D m q C γ hD hm hq hC yT Į)
theorem Cj{ι:Type*}(S:Á ι)(A:ι→ℝ)(K D m q:ℝ)(hm:0< m)(hq:0<q)(hA:∀i∈S,0≤A i)(qc:(∑i∈S,A i)≤K*D*m*q^2):((S.filter (fun i=>m*q*î q<A i)).card:ℝ)≤K*D*î q:=by
 classical
  let T:=S.filter (fun i=>m*q*î q<A i);change(T.card:ℝ)≤K*D*î q;have hs:0<î q:=g3.mpr hq;have ht:0< m*q*î q:=bm (bm hm hq) hs;have ŭ:(T.card:ℝ)*(m*q*î q)≤∑i∈T,A i:=by simpa only[ĥ]using(wc T A (m*q*î q) (fun i hi=>(Ä.mp hi).2.le))
  have bA:(∑i∈T,A i)≤∑i∈S,A i:=Ř (ĭ _ _) (fun i hi _=>hA i hi);have x8:(T.card:ℝ)≤(K*D*m*q^2)/(m*q*î q):=(bX ht).mpr (ŭ.trans (bA.trans qc));calc(T.card:ℝ)≤(K*D*m*q^2)/(m*q*î q):=x8
  _=K*D*(q/î q):=by field_simp[hm.ne',hq.ne',hs.ne']
  _=K*D*î q:=by rw[Real.div_sqrt]
end ċ
section
open scoped Classical
namespace ċ
variable{F:Type*}[ē F][Ö F][É F]{n K:ℕ}
def ÿ(D:ℕ):ℝ:=2*(D:ℝ)^3
def Ń(D:ℕ)(γ:ℝ):ℝ:=(8*ÿ D*(D:ℝ)^7+2*(D:ℝ)^5)/γ^2
def iV(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n):Prop:=eG Ê I U j≤(I.card:ℝ)*À F*î (À F)
noncomputable def n5(Ê:Data F n)(I:Á (õ n))(U:õ n→Á (Ë F))(E:Á (ñ n K)):Á (ñ n K):=by classical exact E.filter (fun e=>iV Ê I U e.1)
theorem kf(D:ℕ)(γ:ℝ):0≤Ń D γ:=by unfold Ń ÿ;positivity
theorem vz(D:ℕ)(hD:1≤D)(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(U:õ n→Á (Ë F))(j:õ n)(γ:ℝ)(hm:0<(I.card:ℝ))(yT:0<γ)(Į:À F/(4*ÿ D)<I.card)(tC:iV Ê I U j):(Ã.uniform (Ë F)).é (fun x=>ÿ D*Τ I U/À F+γ*I.card*À F<b2 Ê I U j x)≤Ń D γ/î (À F):=by
 have hq:(1:ℝ)≤À F:=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr rl
 have hC:0<ÿ D:=by unfold ÿ;positivity
 have pA:(Ã.uniform (Ë F)).È (b2 Ê I U j)≤ÿ D*Τ I U/À F:=by simpa[ÿ]using vW D Ê Ρ I U j
 have Jv:(Ã.uniform (Ë F)).variance (b2 Ê I U j)≤2*D^7*I.card*À F^2+2*D^5*I.card^2*À F*î (À F):=by have Q3:=yf D Ê Ρ I U j;have q2:=Í tC (by positivity:0≤2*(D:ℝ)^5*I.card);grind
 exact pV (Ã.uniform (Ë F)) (b2 Ê I U j) D I.card (À F) γ (ÿ D) (Τ I U) (Ù D) hm hq yT hC Į pA Jv
theorem v5(D:ℕ)(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(U:õ n→Á (Ë F))(E:Á (ñ n K))(hm:0<(I.card:ℝ)):(E.filter (fun e:ñ n K=>¬iV Ê I U e.1)).card≤K*D*î (À F):=by
 classical
  have hq:(0:ℝ)<À F:=by positivity
  simpa only[iV,not_le]using Cj E (fun e=>eG Ê I U e.1) K D I.card (À F) hm hq (fun e _=>Ad Ê I U e.1) (z8 D Ê Ρ I U E)
theorem n7(D:ℕ)(hD:1≤D)(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(U:õ n→Á (Ë F))(E:Á (ñ n K))(γ:ℝ)(hm:0<(I.card:ℝ))(yT:0<γ)(Į:À F/(4*ÿ D)<I.card):(Ã.pi (fun _:ñ n K=>Ã.uniform (Ë F))).é (fun ì=>Ϗ (γ*À F)≤((n5 Ê I U E).filter (fun e=>ÿ D*Τ I U/À F+γ*I.card*À F<b2 Ê I U e.1 (ì e))).card)≤2^E.card*(Ń D γ/î (À F))^Ϗ (γ*À F):=by classical have hp:0≤Ń D γ/î (À F):=c5 (kf D γ) (yd _);have l3:=pX (fun _:ñ n K=>Ã.uniform (Ë F)) (n5 Ê I U E) (fun e x=>ÿ D*Τ I U/À F+γ*I.card*À F<b2 Ê I U e.1 x) (Ϗ (γ*À F)) (Ń D γ/î (À F)) hp (fun e he=>vz D hD Ê Ρ I U e.1 γ hm yT Į (Ä.mp he).2);refine l3.trans ?_;apply Î _ (ϯ hp _);exact cx (by simp) (GY _ _)
theorem ip(D:ℕ)(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(U:õ n→Á (Ë F))(E:Á (ñ n K))(ì:dh F n K)(α γ:ℝ)(hm:0<(I.card:ℝ))(yT:0≤γ)(oo:ÿ D*α=1/2)(cE:(E.card:ℝ)≤α*À F)(or:(K:ℝ)*D*î (À F)≤γ*À F)(J2:((n5 Ê I U E).filter (fun e=>ÿ D*Τ I U/À F+γ*I.card*À F<b2 Ê I U e.1 (ì e))).card<Ϗ (γ*À F)):Τ I U/2-(α+2*ÿ D)*γ*((I.card:ℝ)*(À F:ℝ)^2)≤Τ I (ż Ê U E ì):=by
 classical
  let pO:=ÿ D*Τ I U/À F+γ*I.card*À F;let Gh:ñ n K→Prop:=fun e=>¬iV Ê I U e.1∨pO<b2 Ê I U e.1 (ì e);let zR:=E.filter (fun e:ñ n K=>¬iV Ê I U e.1);let DH:=(n5 Ê I U E).filter (fun e=>pO<b2 Ê I U e.1 (ì e));have Lu:E.filter Gh⊆zR∪DH:=by
   intro e he;obtain⟨UJ,Tf⟩:=Ä.mp he;by_cases tC:iV Ê I U e.1;·apply Ϟ.mpr;right;apply Ä.mpr;refine⟨Ä.mpr ⟨UJ,tC⟩,?_⟩;grind
   grind
  have Lv:(E.filter Gh).card≤zR.card+DH.card:=(ã Lu).trans (Χ _ _);have Np:(zR.card:ℝ)≤γ*À F:=(v5 D Ê Ρ I U E hm).trans or;have PC:(DH.card:ℝ)<γ*À F:=Nat.lt_ceil.mp J2;have pa:((E.filter Gh).card:ℝ)≤2*γ*À F:=by
   have PQ:((E.filter Gh).card:ℝ)≤(zR.card:ℝ)+DH.card:=by exact_mod_cast Lv
   grind
  have JR:=rV Ê I U E ì;refine An E Gh (fun e=>b2 Ê I U e.1 (ì e)) (Τ I U) (Τ I (ż Ê U E ì)) I.card (À F) (ÿ D) α γ ?_ hm.le ?_ ?_ yT oo cE pa ?_ ?_ ?_;·exact χ (fun i _=>Ù _)
  ·grind
  ·unfold ÿ;simp
  ·grind
  ·intro e he pa;exact F1 D Ê Ρ I U e.1 (ì e)
  grind
theorem n9(D:ℕ)(hD:1≤D)(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(U:õ n→Á (Ë F))(E:Á (ñ n K))(α γ:ℝ)(hm:0<(I.card:ℝ))(yT:0<γ)(Į:À F/(4*ÿ D)<I.card)(oo:ÿ D*α=1/2)(cE:E.card≤α*À F)(or:K*D*î (À F)≤γ*À F):(Ã.pi (fun _:ñ n K=>Ã.uniform (Ë F))).é (fun ì=>Τ I (ż Ê U E ì)<Τ I U/2-(α+2*ÿ D)*γ*(I.card*À F^2))≤2^E.card*(Ń D γ/î (À F))^Ϗ (γ*À F):=by classical refine(Ã.ϱ _ ?_).trans (n7 D hD Ê Ρ I U E γ hm yT Į);intro ì h5;by_contra fc;have J2:=Ex fc;have jR:=ip D Ê Ρ I U E ì α γ hm yT.le oo cE or J2;grind
end ċ
end
namespace ċ
def ϵ(D:ℕ):ℕ:=16*D^4+1
def Ł(D:ℕ):ℝ:=1/(4*(D:ℝ)^3)
def bI(D:ℕ):ℝ:=(1/2:ℝ)^(ϵ D+1)
def a_(D:ℕ):ℝ:=bI D/(2*(Ł D+4*(D:ℝ)^3))
def kw(D:ℕ):ℝ:=a_ D/4
theorem qm(D:ℕ)(hD:1≤D):0<Ł D:=by
 have FY:(0:ℝ)<D:=by exact_mod_cast(Ă cJ hD)
 unfold Ł;positivity
theorem wZ(D:ℕ):0<bI D:=by unfold bI;exact gF (by norm_num) _
theorem wY(D:ℕ)(hD:1≤D):0<a_ D:=by have Fy:=qm D hD;have ho:=wZ D;unfold a_;positivity
theorem Du(D:ℕ)(hD:1≤D):0<kw D:=by unfold kw;exact kJ (wY D hD) (by norm_num)
theorem qk(D:ℕ)(hD:1≤D):ÿ D*Ł D=1/2:=by
 have FY:(0:ℝ)<D:=by exact_mod_cast(Ă cJ hD)
 unfold ÿ Ł;field_simp[FY.ne'];ring
theorem zv(D:ℕ)(hD:1≤D):2*((Ł D+2*ÿ D)*a_ D)=bI D:=by
 have Fy:=qm D hD;have oq:Ł D+4*(D:ℝ)^3≠0:=by
  have BZ:0<Ł D+4*(D:ℝ)^3:=by positivity
  exact BZ.ne'
 unfold a_ ÿ;field_simp[oq];ring
theorem sN(D:ℕ):(ϵ D:ℝ)=4*(D:ℝ)/Ł D+1:=by simp only[ϵ,Ł,cK,Ŏ,fr,qx,Of,div_inv_eq_mul];ring
theorem wq(D:ℕ)(hD:1≤D)(γ:ℝ)(yT:0<γ):0<Ń D γ:=by
 have FY:(0:ℝ)<D:=by exact_mod_cast(Ă cJ hD)
 unfold Ń ÿ;positivity
end ċ
section
open Filter Topology
namespace ċ
theorem oT(m:ℕ){δ:ℝ}(ho:0<δ):ϧ (fun K:ℕ=>(K:ℝ)^m*Ò (-δ*(K:ℝ))) ϖ (𝓝 0):=by simpa only[jJ,kK]using(jD (m:ℝ) δ ho).comp (Ϣ (R:=ℝ))
theorem j9{a:ℝ}(ha:0<a)(b:ℝ):ϧ (fun q:ℕ=>(q:ℝ)*Ò (b*(q:ℝ)-a*(q:ℝ)*Ĉ (q:ℝ))) ϖ (𝓝 0):=by
 have B2:ϧ (fun q:ℕ=>a*Ĉ (q:ℝ)) ϖ ϖ:=by simpa only[jJ]using(pI.comp (Ϣ (R:=ℝ))).const_mul_atTop ha
 have HC:ϧ (fun q:ℕ=>(q:ℝ)*Ò (-(q:ℝ))) ϖ (𝓝 0):=by simpa only[jJ,E3]using(Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (Ϣ (R:=ℝ))
 refine IL ?_ ?_ HC;·exact z5 fun q:ℕ=>ą (Ù q) (aN _).le
 ·filter_upwards[B2.eventually_ge_atTop (b+1)]with q hq;have HA:b*(q:ℝ)-a*(q:ℝ)*Ĉ (q:ℝ)≤-(q:ℝ):=by
   calc b*(q:ℝ)-a*(q:ℝ)*Ĉ (q:ℝ)=(b-a*Ĉ (q:ℝ))*(q:ℝ):=by ring
   _≤(-1)*(q:ℝ):=Î (by linarith) (Ù q)
   _=-(q:ℝ):=by ring
  exact Í (eE.mpr HA) (Ù q)
theorem kN(A:ℝ):ϧ (fun K:ℕ=>A*(K:ℝ)^2*(1/2:ℝ)^(K-3)) ϖ (𝓝 0):=by
 have bk:ϧ (fun K:ℕ=>(8*A)*((K:ℝ)^2*(1/2:ℝ)^K)) ϖ (𝓝 0):=by simpa only[mul_zero]using(tendsto_pow_const_mul_const_pow_of_lt_one 2 (by norm_num:(0:ℝ)≤1/2) (by norm_num:(1/2:ℝ)<1)).const_mul (8*A)
 refine bk.congr' ?_;filter_upwards[Ŷ (3:ℕ)]with K hK;have ly:(1/2:ℝ)^(K-3)=8*(1/2:ℝ)^K:=by rw[pow_sub₀ (1/2:ℝ) (by norm_num) hK];norm_num;ring
 rw[ly];ring
theorem kP(B:ℝ){δ:ℝ}(ho:0<δ):ϧ (fun K:ℕ=>B*(K:ℝ)^2*Ò (2-(K:ℝ)*δ)) ϖ (𝓝 0):=by
 have bk:ϧ (fun K:ℕ=>(B*Ò 2)*((K:ℝ)^2*Ò (-δ*(K:ℝ)))) ϖ (𝓝 0):=by simpa only[mul_zero]using(oT 2 ho).const_mul (B*Ò 2)
 refine bk.congr' (z5 fun K:ℕ=>?_);change(B*Ò 2)*((K:ℝ)^2*Ò (-δ*(K:ℝ)))=B*(K:ℝ)^2*Ò (2-(K:ℝ)*δ);have dC:2-(K:ℝ)*δ=2+(-δ*(K:ℝ)):=by ring
 rw[dC,jo];ring
theorem C3(A B:ℝ){δ:ℝ}(ho:0<δ):∃K:ℕ,6≤K∧A*(K:ℝ)^2*(1/2:ℝ)^(K-3)≤1/2∧B*(K:ℝ)^2*Ò (2-(K:ℝ)*δ)<1/2:=by
 have ņ:∀ᶠK:ℕ in ϖ,A*(K:ℝ)^2*(1/2:ℝ)^(K-3)<1/2:=(kN A).eventually (N1 (by norm_num:(0:ℝ)<1/2));have Į:∀ᶠK:ℕ in ϖ,B*(K:ℝ)^2*Ò (2-(K:ℝ)*δ)<1/2:=(kP B ho).eventually (N1 (by norm_num:(0:ℝ)<1/2));have Ib:∀ᶠK:ℕ in ϖ,6≤K∧A*(K:ℝ)^2*(1/2:ℝ)^(K-3)≤1/2∧B*(K:ℝ)^2*Ò (2-(K:ℝ)*δ)<1/2:=by filter_upwards[Ŷ (6:ℕ),ņ,Į]with K hK hs hl;exact⟨hK,hs.le,hl⟩
 exact Ib.exists
theorem pj(α γ B q:ℝ)(Fy:0≤α)(hB:0<B)(hq:1≤q)(bk:Ĉ B≤Ĉ q/2)(ϫ:(α+1)*Ĉ 2+γ*Ĉ B≤(γ/4)*Ĉ q):(2:ℝ)^Ϗ (α*q)*(B/î q)^Ϗ (γ*q)≤Ò (-(γ/4)*q*Ĉ q):=by
 have b_:0<q:=Ă cy hq;have BU:0<î q:=g3.mpr b_;have cN:0<B/î q:=kJ hB BU;have Fi:Ĉ (B/î q)=Ĉ B-Ĉ q/2:=by rw[Real.log_div hB.ne' BU.ne',Real.log_sqrt b_.le]
 have Hy:Ĉ (B/î q)≤0:=by rw[Fi];linarith
 have Ls:(Ϗ (α*q):ℝ)≤(α+1)*q:=by
  calc(Ϗ (α*q):ℝ)≤α*q+1:=(Jg (ą Fy b_.le)).le
  _≤(α+1)*q:=by nlinarith
 have eI:(Ϗ (α*q):ℝ)*Ĉ 2≤(α+1)*q*Ĉ 2:=Î Ls (Real.log_nonneg (by norm_num));have a6:(Ϗ (γ*q):ℝ)*Ĉ (B/î q)≤γ*q*Ĉ (B/î q):=mul_le_mul_of_nonpos_right (sX (γ*q)) Hy;have Gt:(2:ℝ)^Ϗ (α*q)=Ò ((Ϗ (α*q):ℝ)*Ĉ 2):=by rw[iy,Dl (by norm_num:(0:ℝ)<2)]
 have Na:(B/î q)^Ϗ (γ*q)=Ò ((Ϗ (γ*q):ℝ)*Ĉ (B/î q)):=by rw[iy,Dl cN]
 rw[Gt,Na,←jo];apply eE.mpr;calc(Ϗ (α*q):ℝ)*Ĉ 2+(Ϗ (γ*q):ℝ)*Ĉ (B/î q)≤(α+1)*q*Ĉ 2+γ*q*Ĉ (B/î q):=Ž eI a6
 _=q*((α+1)*Ĉ 2+γ*Ĉ B-(γ/2)*Ĉ q):=by rw[Fi];ring
 _≤q*((γ/4)*Ĉ q-(γ/2)*Ĉ q):=Í (Ax ϫ _) b_.le
 _=-(γ/4)*q*Ĉ q:=by ring
theorem sM(α γ B:ℝ)(Fy:0≤α)(yT:0<γ)(hB:0<B):∃Q:ℕ,∀q:ℕ,Q≤q→(2:ℝ)^Ϗ (α*(q:ℝ))*(B/î (q:ℝ))^Ϗ (γ*(q:ℝ))≤Ò (-(γ/4)*(q:ℝ)*Ĉ (q:ℝ)):=by
 have B2:ϧ (fun q:ℕ=>Ĉ (q:ℝ)) ϖ ϖ:=by simpa only[jJ]using pI.comp (Ϣ (R:=ℝ))
 have oo:ϧ (fun q:ℕ=>(1/2:ℝ)*Ĉ (q:ℝ)) ϖ ϖ:=B2.const_mul_atTop (by norm_num);have D6:ϧ (fun q:ℕ=>(γ/4)*Ĉ (q:ℝ)) ϖ ϖ:=B2.const_mul_atTop (kJ yT (by norm_num));have R9:∀ᶠq:ℕ in ϖ,(2:ℝ)^Ϗ (α*(q:ℝ))*(B/î (q:ℝ))^Ϗ (γ*(q:ℝ))≤Ò (-(γ/4)*(q:ℝ)*Ĉ (q:ℝ)):=by
  filter_upwards[Ŷ (1:ℕ),oo.eventually_ge_atTop (Ĉ B),D6.eventually_ge_atTop ((α+1)*Ĉ 2+γ*Ĉ B)]with q hq bk ϫ;have M9:(1:ℝ)≤(q:ℝ):=by simpa only[fs]using(ś (α:=ℝ)).mpr hq
  exact pj α γ B (q:ℝ) Fy hB M9 (by linarith) ϫ
 exact cM.1 R9
theorem rR(K D γ:ℝ)(yT:0<γ):∃Q:ℕ,∀q:ℕ,Q≤q→K*D*î (q:ℝ)≤γ*(q:ℝ):=by
 have hs:ϧ (fun q:ℕ=>î (q:ℝ)) ϖ ϖ:=by simpa only[jJ]using Real.tendsto_sqrt_atTop.comp (Ϣ (R:=ℝ))
 have hr:ϧ (fun q:ℕ=>K*D/î (q:ℝ)) ϖ (𝓝 0):=hs.const_div_atTop (K*D);have R9:∀ᶠq:ℕ in ϖ,K*D*î (q:ℝ)≤γ*(q:ℝ):=by
  filter_upwards[hr.eventually (LX yT),hs.eventually_ge_atTop 1]with q hq T8;have BU:0<î (q:ℝ):=Ă cy T8;have Vv:K*D≤γ*î (q:ℝ):=(ϓ BU).mp hq.le;calc K*D*î (q:ℝ)≤(γ*î (q:ℝ))*î (q:ℝ):=Î Vv (yd _)
  _=γ*(q:ℝ):=by rw[a1,Real.mul_self_sqrt (Ù q)]
 exact cM.1 R9
theorem im(α γ B K D:ℝ)(Fy:0≤α)(yT:0<γ)(hB:0<B):∃Q:ℕ,∀q:ℕ,Q≤q→((2:ℝ)^Ϗ (α*(q:ℝ))*(B/î (q:ℝ))^Ϗ (γ*(q:ℝ))≤Ò (-(γ/4)*(q:ℝ)*Ĉ (q:ℝ)))∧K*D*î (q:ℝ)≤γ*(q:ℝ):=by obtain⟨Q₁,P6⟩:=sM α γ B Fy yT hB;obtain⟨Q₂,P5⟩:=rR K D γ yT;refine⟨max Q₁ Q₂,?_⟩;intro q hq;exact⟨P6 q ((u2 _ _).trans hq),P5 q ((Bs _ _).trans hq)⟩
theorem qp(α γ B q:ℝ)(N:ℕ)(hB:0≤B)(hN:(N:ℝ)≤α*q)(J9:(2:ℝ)^Ϗ (α*q)*(B/î q)^Ϗ (γ*q)≤Ò (-(γ/4)*q*Ĉ q)):(2:ℝ)^N*(B/î q)^Ϗ (γ*q)≤Ò (-(γ/4)*q*Ĉ q):=by have Vr:N≤Ϗ (α*q):=(ś (α:=ℝ)).mp (hN.trans (sX (α*q)));have ly:(2:ℝ)^N≤(2:ℝ)^Ϗ (α*q):=cx (by norm_num) Vr;exact(Î ly (ϯ (c5 hB (yd q)) _)).trans J9
theorem rq(K R:ℕ)(A C:ℝ)(hK:3<K):ϧ (fun q:ℕ=>(R:ℝ)*A*(2*C*(R:ℝ)/(q:ℝ))^(K-3)) ϖ (𝓝 0):=by have hm:K-3≠0:=(KG hK).ne';have cN:ϧ (fun q:ℕ=>2*C*(R:ℝ)/(q:ℝ)) ϖ (𝓝 0):=(Ϣ (R:=ℝ)).const_div_atTop (2*C*(R:ℝ));simpa only[zero_pow hm,mul_zero]using(cN.pow (K-3)).const_mul ((R:ℝ)*A)
theorem pQ(D:ℕ)(J B c:ℝ)(hB:0<B)(hc:0<c):ϧ (fun q:ℕ=>J*((D:ℝ)*(q:ℝ))*B^(D*q)*Ò (-c*(q:ℝ)*Ĉ (q:ℝ))) ϖ (𝓝 0):=by
 have Nn:ϧ (fun q:ℕ=>(J*(D:ℝ))*((q:ℝ)*Ò (((D:ℝ)*Ĉ B)*(q:ℝ)-c*(q:ℝ)*Ĉ (q:ℝ)))) ϖ (𝓝 0):=by simpa only[mul_zero]using(j9 hc ((D:ℝ)*Ĉ B)).const_mul (J*(D:ℝ))
 apply Nn.congr;intro q;have ly:B^(D*q)=Ò ((D:ℝ)*(q:ℝ)*Ĉ B):=by rw[←Ŏ,iy,Dl hB]
 have NG:((D:ℝ)*Ĉ B)*(q:ℝ)-c*(q:ℝ)*Ĉ (q:ℝ)=(D:ℝ)*(q:ℝ)*Ĉ B+(-c*(q:ℝ)*Ĉ (q:ℝ)):=by ring
 rw[ly,NG,jo];ring
theorem pP{c1:ℝ}(IF:0<c1):ϧ (fun q:ℕ=>(1/2:ℝ)^av (c1*(q:ℝ))) ϖ (𝓝 0):=by have ly:ϧ (fun N:ℕ=>(1/2:ℝ)^N) ϖ (𝓝 0):=Di (by norm_num) (by norm_num);simpa only[jJ]using ly.comp (tendsto_nat_floor_mul_atTop c1 IF)
noncomputable def dp(D K R:ℕ)(A B C J c c1:ℝ)(q:ℕ):ℝ:=(R:ℝ)*A*(2*C*(R:ℝ)/(q:ℝ))^(K-3)+(1/2:ℝ)^R+J*((D:ℝ)*(q:ℝ))*B^(D*q)*Ò (-c*(q:ℝ)*Ĉ (q:ℝ))+(1/2:ℝ)^av (c1*(q:ℝ))
theorem qF(D K R:ℕ)(A B C J c c1:ℝ)(hK:3<K)(hB:0<B)(hc:0<c)(IF:0<c1):ϧ (dp D K R A B C J c c1) ϖ (𝓝 ((1/2:ℝ)^R)):=by change ϧ (fun q:ℕ=>(R:ℝ)*A*(2*C*(R:ℝ)/(q:ℝ))^(K-3)+(1/2:ℝ)^R+J*((D:ℝ)*(q:ℝ))*B^(D*q)*Ò (-c*(q:ℝ)*Ĉ (q:ℝ))+(1/2:ℝ)^av (c1*(q:ℝ))) ϖ (𝓝 ((1/2:ℝ)^R));simpa only[E2,C']using(((rq K R A C hK).add_const ((1/2:ℝ)^R)).add (pQ D J B c hB hc)).add (pP IF)
theorem gP(D K:ℕ)(A B C J c c1:ℝ)(hK:3<K)(hB:0<B)(hc:0<c)(IF:0<c1){ε:ℝ}(Ik:0<ε):∃R:ℕ,1≤R∧∃Q:ℕ,∀q:ℕ,Q≤q→dp D K R A B C J c c1 q<ε:=by have ly:ϧ (fun R:ℕ=>(1/2:ℝ)^R) ϖ (𝓝 0):=Di (by norm_num) (by norm_num);have ņ:∀ᶠR:ℕ in ϖ,(1/2:ℝ)^R<ε:=ly.eventually (LX Ik);obtain⟨R,Su,LH⟩:=((Ŷ (1:ℕ)).and ņ).exists;have Ţ:∀ᶠq:ℕ in ϖ,dp D K R A B C J c c1 q<ε:=(qF D K R A B C J c c1 hK hB hc IF).eventually (LX LH);obtain⟨Q,hQ⟩:=cM.1 Ţ;exact⟨R,Su,Q,hQ⟩
end ċ
end
namespace ċ
def ϰ(D:ℕ):ℝ:=1/(4*ÿ D)
def dZ(D:ℕ):ℝ:=6*ÿ D*Ò 1*(D:ℝ)
def d0(D:ℕ):ℝ:=(Ò 1*(D:ℝ)/ϰ D)*3
def Ϭ(D K:ℕ):ℝ:=dZ D*(K:ℝ)^2
def ό(D K:ℕ):ℝ:=d0 D*(K:ℝ)^2
theorem jT(D:ℕ)(hD:1≤D):0<ÿ D:=by have FY:(0:ℝ)<D:=ϐ.mpr (Ă cJ hD);unfold ÿ;positivity
theorem lt(D:ℕ)(hD:1≤D):0<ϰ D:=by unfold ϰ;exact kJ cy (bm (by norm_num) (jT D hD))
theorem vr(D:ℕ)(hD:1≤D):0<dZ D:=by have hC:=jT D hD;have FY:(0:ℝ)<D:=ϐ.mpr (Ă cJ hD);unfold dZ;positivity
theorem vs(D:ℕ)(hD:1≤D):0<d0 D:=by have hc:=lt D hD;have FY:(0:ℝ)<D:=ϐ.mpr (Ă cJ hD);unfold d0;positivity
theorem nZ(D K:ℕ)(hD:1≤D):0≤Ϭ D K:=ą (vr D hD).le (ť _)
theorem n0(D K:ℕ)(hD:1≤D):0≤ό D K:=ą (vs D hD).le (ť _)
theorem tV(D:ℕ):∃K:ℕ,6≤K∧Ϭ D K*(1/2:ℝ)^(K-3)≤1/2∧ό D K*Ò (2-(K:ℝ)*bI D)<1/2:=C3 (dZ D) (d0 D) (wZ D)
end ċ
namespace ċ
variable{F:Type*}[ē F][Ö F][É F]{n K:ℕ}
def ĩ(Ê:Data F n)(I:Á (õ n))(T:Á (ñ n K))(ì:dh F n K):Prop:=∀e:ñ n K,e.1∈I→e∉T→¬ϑ Ê T ì e.1 (ì e)
def Ĭ(I:Á (õ n))(T:Á (ñ n K)):Á {e:ñ n K//e∉T}:=Û.filter fun e=>e.val.1∈I
theorem ki(Ê:Data F n)(I:Á (õ n))(T:Á (ñ n K))(x:đ (F:=F) T)(y:Ķ (F:=F) T):ĩ Ê I T (ĳ T x y)↔∀e∈Ĭ I T,¬ϑ Ê T (ϋ T x) e.val.1 (y e):=by
 constructor;·intro h e he;have hi:=(Ä.mp he).2;have hh:=h e.val hi e.property;simpa only[fv,ov]using hh
 ·intro h e hi he;have o_:(⟨e,he⟩:{e:ñ n K//e∉T})∈Ĭ I T:=by simp only[Ĭ,Ä,Ý,Ϯ];exact hi
  have hh:=h ⟨e,he⟩ o_;have hj:ĳ T x y e=y ⟨e,he⟩:=fv T x y ⟨e,he⟩;rw[hj,ov];exact hh
theorem us{D:ℕ}(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(T:Á (ñ n K)):(Ζ F n K).é (ĩ Ê I T)≤((T.card:ℝ)*((2*(D:ℝ)^3)/(À F:ℝ)))^(Ĭ I T).card:=by
 classical
  refine pw T (ĩ Ê I T) (((T.card:ℝ)*((2*(D:ℝ)^3)/(À F:ℝ)))^(Ĭ I T).card) ?_;intro x;have hP:(fun y:Ķ (F:=F) T=>ĩ Ê I T (ĳ T x y))=(fun y=>∀e∈Ĭ I T,¬ϑ Ê T (ϋ T x) e.val.1 (y e)):=by funext y;exact w8 (ki Ê I T x y)
  rw[hP];calc _=(Ã.pi (fun _:{e:ñ n K//e∉T}=>Ã.uniform (Ë F))).é (fun y=>∀e∈Ĭ I T,¬ϑ Ê T (ϋ T x) e.val.1 (y e)):=by rw[Ã.cV]
  _=∏e∈Ĭ I T,(Ã.uniform (Ë F)).é (fun b=>¬ϑ Ê T (ϋ T x) e.val.1 b):=mB (fun _:{e:ñ n K//e∉T}=>Ã.uniform (Ë F)) (Ĭ I T) (fun e b=>¬ϑ Ê T (ϋ T x) e.val.1 b)
  _≤∏_e∈Ĭ I T,((T.card:ℝ)*((2*(D:ℝ)^3)/(À F:ℝ))):=by
   apply lK;·exact fun e _=>(Ã.uniform (Ë F)).zb _
   ·exact fun e _=>za Ê Ρ T (ϋ T x) e.val.1
  _=_:=by simp
theorem lT(Ê:Data F n)(I:Á (õ n))(T:Á (ñ n K))(x:đ (F:=F) T):(Ã.uniform (Ķ (F:=F) T)).é (fun y=>ĩ Ê I T (ĳ T x y))=∏e∈Ĭ I T,(1-(Ã.uniform (Ë F)).é (ϑ Ê T (ϋ T x) e.val.1)):=by
 classical
  have hP:(fun y:Ķ (F:=F) T=>ĩ Ê I T (ĳ T x y))=(fun y=>∀e∈Ĭ I T,¬ϑ Ê T (ϋ T x) e.val.1 (y e)):=by funext y;exact w8 (ki Ê I T x y)
  rw[hP];calc _=(Ã.pi (fun _:{e:ñ n K//e∉T}=>Ã.uniform (Ë F))).é (fun y=>∀e∈Ĭ I T,¬ϑ Ê T (ϋ T x) e.val.1 (y e)):=by rw[Ã.cV]
  _=∏e∈Ĭ I T,(Ã.uniform (Ë F)).é (fun b=>¬ϑ Ê T (ϋ T x) e.val.1 b):=mB (fun _:{e:ñ n K//e∉T}=>Ã.uniform (Ë F)) (Ĭ I T) (fun e b=>¬ϑ Ê T (ϋ T x) e.val.1 b)
  _=_:=by apply IZ rfl;intro e he;exact(Ã.uniform (Ë F)).e6 (ϑ Ê T (ϋ T x) e.val.1)
theorem iE(Ê:Data F n)(I:Á (õ n))(T:Á (ñ n K))(x:đ (F:=F) T):(Ã.uniform (Ķ (F:=F) T)).é (fun y=>ĩ Ê I T (ĳ T x y))≤Ò (-(∑e∈Ĭ I T,(Ã.uniform (Ë F)).é (ϑ Ê T (ϋ T x) e.val.1))):=by rw[lT];simpa only[E3,fs,jn]using o0 (Ĭ I T) (fun e=>(Ã.uniform (Ë F)).é (ϑ Ê T (ϋ T x) e.val.1)) (fun _=>1) (fun e _=>(Ã.uniform (Ë F)).prob_le_one _)
end ċ
namespace ċ
variable{n K:ℕ}
def ĝ(I:Á (õ n))(K:ℕ):Á (ñ n K):=I.product Û
@[simp]theorem gZ{I:Á (õ n)}{e:ñ n K}:e∈ĝ I K↔e.1∈I:=by simp only[ĝ,cL,İ,Ý,and_true]
@[simp]theorem zC(I:Á (õ n))(K:ℕ):(ĝ I K).card=I.card*K:=by simp only[ĝ,cL,bY,Ğ,Ŗ]
theorem xB(I:Á (õ n))(T:Á (ñ n K)):(Ĭ I T).image (fun e=>e.val)=ĝ I K\T:=by
 ext e;constructor;·intro he;obtain⟨z,hz,rfl⟩:=Ø.mp he;exact Ą.mpr ⟨gZ.mpr (Ä.mp hz).2,z.property⟩
 ·intro he;obtain⟨hi,hn⟩:=Ą.mp he;refine Ø.mpr ⟨⟨e,hn⟩,?_,rfl⟩;simp only[Ĭ,Ä,Ý,Ϯ];exact gZ.mp hi
theorem t3(I:Á (õ n))(T:Á (ñ n K)):(Ĭ I T).card=(ĝ I K\T).card:=by
 calc(Ĭ I T).card=((Ĭ I T).image (fun e=>e.val)).card:=(Đ _ jF).symm
 _=(ĝ I K\T).card:=ô ro (xB I T)
theorem Ck{I:Á (õ n)}{T:Á (ñ n K)}(hT:T⊆ĝ I K):(Ĭ I T).card=I.card*K-T.card:=by rw[t3,Finset.card_sdiff_of_subset hT,zC]
theorem wM{I:Á (õ n)}{T:Á (ñ n K)}(hT:T⊆ĝ I K)(ġ:T.card≤2*I.card):(K-2)*I.card≤(Ĭ I T).card:=by rw[Ck hT,Nat.sub_mul,jG K I.card];exact Jf ġ (I.card*K)
theorem Cy{I:Á (õ n)}{T:Á (ñ n K)}(hT:T⊆ĝ I K):(∑i∈I,cl T i)=T.card:=by
 have RW:(T:VW (ñ n K)).MapsTo Ϧ I:=by intro e he;exact gZ.mp (hT he)
 simpa only[cl]using(fP RW).symm
theorem ug(I:Á (õ n))(K:ℕ):ĝ I K=Û.filter (fun e:ñ n K=>e.1∈I):=by ext e;simp only[gZ,Ä,Ý,Ϯ]
theorem Ds(T:Á (ñ n K))(i:õ n):cl T i≤K:=by
 classical
  unfold cl;calc
  (T.filter (fun e=>e.1=i)).card≤(Û:Á (õ K)).card:=by
   refine ŀ (fun e:ñ n K=>e.2) ?_ ?_;·intro e _;exact Ý _
   ·intro e he f hf Mp;exact Prod.ext ((Ä.mp he).2.trans (Ä.mp hf).2.symm) Mp
  _=K:=by simp
theorem w3(I:Á (õ n))(T:Á (ñ n K))(i:õ n)(hi:i∈I):((Ĭ I T).filter (fun e=>e.val.1=i)).card=K-cl T i:=by
 classical
  let MK:Á (õ K):=Û.filter (fun j=>(i,j)∈T);let Hc:Á (õ K):=Û.filter (fun j=>(i,j)∉T);have ON:cl T i=MK.card:=by
   unfold cl;refine DO (fun(e:ñ n K)_=>e.2) ?_ ?_ ?_
   ·intro e he;have HB:e=(i,e.2):=Prod.ext (Ä.mp he).2 rfl;have o_:(i,e.2)∈T:=by rw[←HB];exact(Ä.mp he).1
    exact Ä.mpr ⟨Ý _,o_⟩
   ·intro e he f hf Mp;exact Prod.ext ((Ä.mp he).2.trans (Ä.mp hf).2.symm) Mp
   ·intro j hj;refine⟨(i,j),?_,rfl⟩;exact Ä.mpr ⟨(Ä.mp hj).2,rfl⟩
  have Nt:((Ĭ I T).filter (fun e=>e.val.1=i)).card=Hc.card:=by
   refine DO (fun(e:{e:ñ n K//e∉T})_=>e.val.2) ?_ ?_ ?_
   ·intro e he;have HB:e.val=(i,e.val.2):=Prod.ext (Ä.mp he).2 rfl;have fc:(i,e.val.2)∉T:=by rw[←HB];exact e.property
    exact Ä.mpr ⟨Ý _,fc⟩
   ·intro e he f hf Mp;apply Subtype.ext;exact Prod.ext ((Ä.mp he).2.trans (Ä.mp hf).2.symm) Mp
   ·intro j hj;have Us:(i,j)∉T:=(Ä.mp hj).2;refine⟨⟨(i,j),Us⟩,?_,rfl⟩;refine Ä.mpr ⟨?_,rfl⟩;simpa only[Ĭ,Ä,Ý,Ϯ]using hi
  have tA:MK.card+Hc.card=K:=by simpa only[MK,Hc,Ğ,Ŗ]using(z4 (s:=(Û:Á (õ K))) (fun j:õ K=>(i,j)∈T))
  rw[Nt,ON];exact Nat.eq_sub_of_add_eq' tA
theorem Cx(I:Á (õ n))(T:Á (ñ n K))(f:õ n→ℝ):(∑e∈Ĭ I T,f e.val.1)=∑i∈I,((K-cl T i:ℕ):ℝ)*f i:=by
 classical
  have Pn:∀e∈Ĭ I T,e.val.1∈I:=by intro e he;exact(Ä.mp he).2
  calc(∑e∈Ĭ I T,f e.val.1)=∑i∈I,∑e∈(Ĭ I T).filter (fun e=>e.val.1=i),f i:=(Finset.sum_fiberwise_of_maps_to' (s:=Ĭ I T) (t:=I) (g:=fun e:{e:ñ n K//e∉T}=>e.val.1) Pn f).symm
  _=∑i∈I,((K-cl T i:ℕ):ℝ)*f i:=by apply ç rfl;intro i hi;rw[ė,ĥ,w3 I T i hi]
end ċ
namespace ċ
variable{F:Type*}[ē F][Ö F][É F]{n K:ℕ}
theorem o2{D:ℕ}(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(T:Á (ñ n K))(hT:T⊆ĝ I K)(ġ:T.card≤2*I.card)(ņ:(2*(I.card:ℝ))*((2*(D:ℝ)^3)/(À F:ℝ))≤1):(Ζ F n K).é (ĩ Ê I T)≤((2*(I.card:ℝ))*((2*(D:ℝ)^3)/(À F:ℝ)))^((K-2)*I.card):=by
 have om:0≤(2*(D:ℝ)^3)/(À F:ℝ):=c5 (ą (by norm_num) (ϯ (Ù D) _)) (Ù _);have bk:(T.card:ℝ)*((2*(D:ℝ)^3)/(À F:ℝ))≤(2*(I.card:ℝ))*((2*(D:ℝ)^3)/(À F:ℝ)):=by apply Î _ om;exact_mod_cast ġ
 have D2:0≤(2*(I.card:ℝ))*((2*(D:ℝ)^3)/(À F:ℝ)):=ą (ą (by norm_num) (Ù _)) om;calc _≤((T.card:ℝ)*((2*(D:ℝ)^3)/(À F:ℝ)))^(Ĭ I T).card:=us Ê Ρ I T
 _≤((2*(I.card:ℝ))*((2*(D:ℝ)^3)/(À F:ℝ)))^(Ĭ I T).card:=ď (ą (Ù _) om) bk _
 _≤_:=u0 D2 ņ (wM hT ġ)
theorem rv(Ê:Data F n)(I:Á (õ n))(T:Á (ñ n K))(ì:dh F n K)(δ:ℝ)(hT:T⊆ĝ I K)(ġ:T.card≤2*I.card)(h6:δ*(I.card:ℝ)*(À F:ℝ)^2≤(Ι Ê I T ì:ℝ)):((K:ℝ)*δ-2)*I.card≤∑e∈Ĭ I T,ev Ê T ì e.val.1:=by
 have hq:(0:ℝ)<À F:=by exact_mod_cast ŕ
 have Gy:δ*(I.card:ℝ)≤∑i∈I,ev Ê T ì i:=by rw[Ac];exact(bX (gF hq 2)).mpr h6
 have ŭ:(∑i∈I,(cl T i:ℝ))≤2*(I.card:ℝ):=by
  have CV:(∑i∈I,cl T i)≤2*I.card:=by rw[Cy hT];exact ġ
  exact_mod_cast CV
 rw[Cx];exact Ct I (ev Ê T ì) (cl T) K δ I.card (fun i _=>xK Ê T ì i) (fun i _=>Ds T i) Gy ŭ
theorem i5(Ê:Data F n)(I:Á (õ n))(T:Á (ñ n K))(x:đ (F:=F) T)(δ:ℝ)(hT:T⊆ĝ I K)(ġ:T.card≤2*I.card)(h6:δ*(I.card:ℝ)*(À F:ℝ)^2≤(Ι Ê I T (ϋ T x):ℝ)):(Ã.uniform (Ķ (F:=F) T)).é (fun y=>ĩ Ê I T (ĳ T x y))≤Ò (-(((K:ℝ)*δ-2)*I.card)):=by have qc:=rv Ê I T (ϋ T x) δ hT ġ h6;refine(iE Ê I T x).trans ?_;exact eE.mpr (neg_le_neg qc)
theorem gI(Ê:Data F n)(I:Á (õ n))(T:Á (ñ n K))(δ:ℝ)(hT:T⊆ĝ I K)(ġ:T.card≤2*I.card):(Ζ F n K).é (ĩ Ê I T)≤(Ζ F n K).é (fun ì=>(Ι Ê I T ì:ℝ)<δ*(I.card:ℝ)*(À F:ℝ)^2)+Ò (-(((K:ℝ)*δ-2)*I.card)):=by have tA:=uu T (ĩ Ê I T) (fun x=>(Ι Ê I T (ϋ T x):ℝ)<δ*(I.card:ℝ)*(À F:ℝ)^2) (Ò (-(((K:ℝ)*δ-2)*I.card))) (aN _).le (fun x hx=>i5 Ê I T x δ hT ġ (r4 hx));rw[←o3 Ê I T (δ*(I.card:ℝ)*(À F:ℝ)^2)]at tA;exact tA
end ċ
namespace ċ
variable{E:Type*}[É E]
noncomputable def bl(T:Á E)(e:E):ℕ:=if h:e∈T then(T.equivFin ⟨e,h⟩).val else 0
def cZ(T:Á E)(L:ℕ):ℕ:=T.card/L+1
noncomputable def c3(T:Á E)(L j:ℕ):Á E:=T.filter (fun e=>bl T e/L=j)
noncomputable def iw(T:Á E)(L j:ℕ):Á E:=T.filter (fun e=>bl T e/L<j)
@[simp]theorem qq(T:Á E)(e:E)(he:e∈T):bl T e=(T.equivFin ⟨e,he⟩).val:=by simp only[bl,Ok he]
theorem Ce(T:Á E)(e:E)(he:e∈T):bl T e<T.card:=by rw[qq T e he];exact(T.equivFin ⟨e,he⟩).isLt
theorem Dv(T:Á E):Bx (bl T) (T:VW E):=by
 intro a ha b hb tO;have Ry:(T.equivFin ⟨a,ha⟩).val=(T.equivFin ⟨b,hb⟩).val:=by simpa only[qq T a ha,qq T b hb]using tO
 exact ô nh ((T.equivFin).injective (Fin.ext Ry))
@[simp]theorem e_(T:Á E)(L j:ℕ)(e:E):e∈c3 T L j↔e∈T∧bl T e/L=j:=Ä
@[simp]theorem ci(T:Á E)(L j:ℕ)(e:E):e∈iw T L j↔e∈T∧bl T e/L<j:=Ä
theorem xV(T:Á E)(L j:ℕ)(hL:0<L):(c3 T L j).card≤L:=by
 calc
 (c3 T L j).card≤(aK L).card:=by
  apply ŀ (fun e=>bl T e%L);·intro e _;exact qE.mpr (SK _ hL)
  ·intro a ha b hb tO;change bl T a%L=bl T b%L at tO;obtain⟨U5,U2⟩:=(e_ T L j a).mp ha;obtain⟨UW,UT⟩:=(e_ T L j b).mp hb;apply Dv T U5 UW;calc bl T a=bl T a%L+L*(bl T a/L):=(MG (bl T a) L).symm
   _=bl T b%L+L*(bl T b/L):=by rw[tO,U2,UT]
   _=bl T b:=MG (bl T b) L
 _=L:=wa L
@[simp]theorem C5(T:Á E)(L:ℕ):iw T L 0=∅:=by ext e;simp only[ci,Nat.not_lt_zero,and_false,AP]
theorem C6(T:Á E)(L j:ℕ):iw T L (j+1)=iw T L j∪c3 T L j:=by
 ext e;constructor
 ·intro he;obtain⟨KE,hj⟩:=(ci T L (j+1) e).mp he;rcases GV.mp hj with Gc|dr;·exact Ϟ.mpr (bz ((ci T L j e).mpr ⟨KE,Gc⟩))
  ·exact Ϟ.mpr (bn ((e_ T L j e).mpr ⟨KE,dr⟩))
 ·intro he;rcases Ϟ.mp he with hp|hc;·obtain⟨KE,Gc⟩:=(ci T L j e).mp hp;exact(ci T L (j+1) e).mpr ⟨KE,Nat.lt_succ_of_lt Gc⟩
  ·obtain⟨KE,dr⟩:=(e_ T L j e).mp hc;exact(ci T L (j+1) e).mpr ⟨KE,GV.mpr (bn dr)⟩
theorem l9(T:Á E)(L j:ℕ):c_ (iw T L j) (c3 T L j):=by apply ų.mpr;intro e hp hc;have Gc:=((ci T L j e).mp hp).2;have dr:=((e_ T L j e).mp hc).2;exact(Dy Gc) dr
theorem At(T:Á E)(L:ℕ)(e:E)(he:e∈T):bl T e/L<cZ T L:=by exact KH (Nat.div_le_div_right (Qx (Ce T e he)))
@[simp]theorem Cf(T:Á E)(L:ℕ):iw T L (cZ T L)=T:=by
 ext e;constructor;·exact fun he=>((ci T L (cZ T L) e).mp he).1
 ·intro he;exact(ci T L (cZ T L) e).mpr ⟨he,At T L e he⟩
end ċ
namespace ċ
variable{F:Type*}[ē F][Ö F][É F]{n K:ℕ}
theorem xS(Ê:Data F n)(U:õ n→Á (Ë F))(E:Á (ñ n K))(ì qQ:dh F n K)(h:∀e∈E,ì e=qQ e):ż Ê U E ì=ż Ê U E qQ:=by funext i;ext b;simp only[kk];exact and_congr Iff.rfl (tS Ê E ì qQ h i b)
theorem uF(Ê:Data F n)(I:Á (õ n))(T:Á (ñ n K))(ì:dh F n K):Τ I (ab Ê T ì)=Ι Ê I T ì:=by simp[Τ,Ι]
theorem i7(D:ℕ)(hD:1≤D)(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(P E:Á (ñ n K))(Vo:c_ P E)(α γ:ℝ)(hm:0<(I.card:ℝ))(yT:0<γ)(Į:(À F:ℝ)/(4*ÿ D)<I.card)(oo:ÿ D*α=1/2)(cE:(E.card:ℝ)≤α*À F)(or:(K:ℝ)*D*î (À F)≤γ*À F):(Ζ F n K).é (fun ì=>Τ I (ab Ê (P∪E) ì)<Τ I (ab Ê P ì)/2-(α+2*ÿ D)*γ*((I.card:ℝ)*(À F:ℝ)^2))≤(2:ℝ)^E.card*(Ń D γ/î (À F))^Ϗ (γ*À F):=by
 classical
  let U:đ (F:=F) P→õ n→Á (Ë F):=fun x=>ab Ê P (ϋ P x);let H:đ (F:=F) P→dh F n K→Prop:=fun x ì=>Τ I (ż Ê (U x) E ì)<Τ I (U x)/2-(α+2*ÿ D)*γ*((I.card:ℝ)*(À F:ℝ)^2);let b:ℝ:=(2:ℝ)^E.card*(Ń D γ/î (À F))^Ϗ (γ*À F);have HF:∀x:đ (F:=F) P,∀ì qQ:dh F n K,(∀e,e∉P→ì e=qQ e)→(H x ì↔H x qQ):=by
   intro x ì qQ gy;have dr:ż Ê (U x) E ì=ż Ê (U x) E qQ:=by apply xS;intro e he;exact gy e (fun UI=>ų.mp Vo UI he)
   grind
  have Ţ:∀x:đ (F:=F) P,(Ζ F n K).é (H x)≤b:=by intro x;exact n9 D hD Ê Ρ I (U x) E α γ hm yT Į oo cE or
  refine(Ã.ϱ (Ζ F n K) ?_).trans (vF P H b HF Ţ);intro ì h5;dsimp only[H,U];rw[pc];have S6:ż Ê (ab Ê P ì) E ì=ab Ê (P∪E) ì:=by funext i;exact rW Ê P E ì i
  grind
theorem o4(D:ℕ)(hD:1≤D)(Ê:Data F n)(Ρ:Bounded D Ê)(I:Á (õ n))(T:Á (ñ n K))(L J0:ℕ)(α γ:ℝ)(hm:0<(I.card:ℝ))(yT:0<γ)(Į:(À F:ℝ)/(4*ÿ D)<I.card)(oo:ÿ D*α=1/2)(hL:0<L)(NQ:(L:ℝ)≤α*À F)(or:(K:ℝ)*D*î (À F)≤γ*À F)(hJ:cZ T L≤J0)(ϫ:2*((α+2*ÿ D)*γ)≤(1/2:ℝ)^(J0+1)):(Ζ F n K).é (fun ì=>(Ι Ê I T ì:ℝ)<(1/2:ℝ)^(J0+1)*((I.card:ℝ)*(À F:ℝ)^2))≤(cZ T L:ℝ)*(2:ℝ)^L*(Ń D γ/î (À F))^Ϗ (γ*À F):=by
 classical
  let J:=cZ T L;let eQ:ℝ:=(I.card:ℝ)*(À F:ℝ)^2;let Fn:ℝ:=(α+2*ÿ D)*γ;let oa:dh F n K→ℕ→ℝ:=fun ì j=>Τ I (ab Ê (iw T L j) ì);let b:ℝ:=(2:ℝ)^L*(Ń D γ/î (À F))^Ϗ (γ*À F);have mJ:0≤eQ:=by positivity
  have hC:0≤ÿ D:=by unfold ÿ;simp
  have Fy:0≤α:=by nlinarith
  have Iz:0≤Fn:=ą (HR Fy (ą (by simp) hC)) yT.le;have l3:0≤(Ń D γ/î (À F))^Ϗ (γ*À F):=ϯ (c5 (kf D γ) (yd _)) _;have CT(j:ℕ):(Ζ F n K).é (fun ì=>oa ì (j+1)<oa ì j/2-Fn*eQ)≤b:=by
   have ġ:(c3 T L j).card≤L:=xV T L j hL;have cE:((c3 T L j).card:ℝ)≤α*À F:=(ś.mpr ġ).trans NQ;have Nz:=i7 D hD Ê Ρ I (iw T L j) (c3 T L j) (l9 T L j) α γ hm yT Į oo cE or;have Ţ:(2:ℝ)^(c3 T L j).card*(Ń D γ/î (À F))^Ϗ (γ*À F)≤b:=by exact Î (cx (by simp) ġ) l3
   simpa only[oa,Fn,eQ,C6]using Nz.trans Ţ
  have FD(ì:dh F n K):eQ≤oa ì 0:=by dsimp only[oa,eQ];rw[C5];simp only[Cc,Τ,Ğ,iR,fr,ė,ĥ];rfl
  have N7(ì:dh F n K):oa ì J=(Ι Ê I T ì:ℝ):=by dsimp only[oa,J];rw[Cf,uF]
  have FC(ì:dh F n K)(h5:(Ι Ê I T ì:ℝ)<(1/2:ℝ)^(J0+1)*eQ):∃j∈aK J,oa ì (j+1)<oa ì j/2-Fn*eQ:=by
   by_contra r9;have D4:∀j<J,oa ì j/2-Fn*eQ≤oa ì (j+1):=by grind
   have h6:=rF (oa ì) eQ Fn J J0 mJ Iz (FD ì) D4 hJ ϫ;grind
  calc _≤(Ζ F n K).é (fun ì=>∃j∈aK J,oa ì (j+1)<oa ì j/2-Fn*eQ):=(Ζ F n K).ϱ FC
  _≤∑j∈aK J,(Ζ F n K).é (fun ì=>oa ì (j+1)<oa ì j/2-Fn*eQ):=e5 _ _ _
  _≤∑_j∈aK J,b:=Ô (fun j _=>CT j)
  _=_:=by simp only[ė,wa,ĥ,J,b];ring
end ċ
namespace ċ
theorem sa(α q:ℝ)(Į:2≤α*q):0<av (α*q):=by apply Nat.floor_pos.mpr;linarith
theorem Ba(α q:ℝ)(Fy:0<α)(hq:0<q):(av (α*q):ℝ)≤α*q:=Nat.floor_le (bm Fy hq).le
theorem wQ(α q:ℝ)(Į:2≤α*q):α*q/2≤(av (α*q):ℝ):=by have R8:=Nat.lt_floor_add_one (α*q);linarith
variable{E:Type*}[CL:É E]
theorem Au(T:Á E)(α q D:ℝ)(Fy:0<α)(hq:0<q)(Į:2≤α*q)(hT:(T.card:ℝ)≤2*D*q)(hD:0≤D):(cZ T (av (α*q)):ℝ)≤4*D/α+1:=let _:=CL;by
 have Ix:0<(av (α*q):ℝ):=ϐ.mpr (sa α q Į);have JW:0<α*q/2:=kJ (bm Fy hq) LV;have CU:0≤2*D*q:=ą (ą (LW (LV:(0:ℝ)<2)) hD) hq.le;have cN:(2*D*q)/(α*q/2)=4*D/α:=by field_simp[ef Fy,ef hq];ring
 calc(cZ T (av (α*q)):ℝ)=((T.card/av (α*q):ℕ):ℝ)+1:=by simp only[cZ,cK,fs]
 _≤(T.card:ℝ)/(av (α*q):ℝ)+1:=by simpa only[E8]using(F4 (Nat.cast_div_le (α:=ℝ) (m:=T.card) (n:=av (α*q))) (1:ℝ))
 _≤(2*D*q)/(av (α*q):ℝ)+1:=by simpa only[E8]using(F4 (Ę hT Ix.le) (1:ℝ))
 _≤(2*D*q)/(α*q/2)+1:=by simpa only[E8]using(F4 (nJ CU JW (wQ α q Į)) (1:ℝ))
 _=4*D/α+1:=by rw[cN]
end ċ
section
universe u
namespace ċ
theorem lv(D:ℕ)(hD:1≤D)(K:ℕ):∃Q:ℕ,∀(F:Type u)[ē F][Ö F][É F](n:ℕ)(Ê:Data F n),Bounded D Ê→Q≤À F→∀(I:Á (õ n))(T:Á (ñ n K)),(À F:ℝ)/(4*ÿ D)<I.card→T.card≤2*I.card→(Ζ F n K).é (fun ì=>(Ι Ê I T ì:ℝ)<bI D*((I.card:ℝ)*(À F:ℝ)^2))≤(ϵ D:ℝ)*Ò (-kw D*(À F:ℝ)*Ĉ (À F:ℝ)):=by
 have Fy:=qm D hD;have yT:=wY D hD;have hB:=wq D hD (a_ D) yT;obtain⟨Q₀,P7⟩:=im (Ł D) (a_ D) (Ń D (a_ D)) (K:ℝ) (D:ℝ) Fy.le yT hB;refine⟨max Q₀ (Ϗ (2/Ł D)),?_⟩;intro F _ _ _ n Ê Ρ hq I T Į hT;have b_:(0:ℝ)<À F:=ϐ.mpr ŕ;have M8:Q₀≤À F:=(u2 _ _).trans hq;obtain⟨l3,gy⟩:=P7 (À F) M8;have K9:Ϗ (2/Ł D)≤À F:=(Bs _ _).trans hq;have cN:2/Ł D≤(À F:ℝ):=(sX (2/Ł D)).trans (ś.mpr K9);have Df:2≤Ł D*(À F:ℝ):=by simpa only[c9]using(ϓ Fy).mp cN
 have Kg:0<av (Ł D*(À F:ℝ)):=sa (Ł D) (À F:ℝ) Df;have Qa:(av (Ł D*(À F:ℝ)):ℝ)≤Ł D*(À F:ℝ):=Ba (Ł D) (À F:ℝ) Fy b_;have Ej:I.card≤D*À F:=by
  have Vx:I.card≤n:=by simpa only[Ŗ]using I.card_le_univ
  exact Vx.trans Ρ.1
 have NM:T.card≤2*D*À F:=by
  calc T.card≤2*I.card:=hT
  _≤2*(D*À F):=cf 2 Ej
  _=_:=by ring
 have NL:(T.card:ℝ)≤2*(D:ℝ)*(À F:ℝ):=by exact_mod_cast NM
 have Kh:=Au T (Ł D) (À F:ℝ) (D:ℝ) Fy b_ Df NL (Ù D);rw[←sN D]at Kh;have hJ:cZ T (av (Ł D*(À F:ℝ)))≤ϵ D:=by exact_mod_cast Kh
 have hC:0<ÿ D:=by
  have FY:(0:ℝ)<D:=by exact_mod_cast(Ă cJ hD)
  unfold ÿ;positivity
 have hm:0<(I.card:ℝ):=(kJ b_ (bm (by norm_num) hC)).trans Į;have kW:=o4 D hD Ê Ρ I T (av (Ł D*(À F:ℝ))) (ϵ D) (Ł D) (a_ D) hm yT Į (qk D hD) Kg Qa gy hJ (zv D hD).le;have ņ:=qp (Ł D) (a_ D) (Ń D (a_ D)) (À F:ℝ) (av (Ł D*(À F:ℝ))) hB.le Qa l3;have IE:(Ζ F n K).é (fun ì=>(Ι Ê I T ì:ℝ)<bI D*((I.card:ℝ)*(À F:ℝ)^2))≤(cZ T (av (Ł D*(À F:ℝ))):ℝ)*Ò (-(a_ D/4)*(À F:ℝ)*Ĉ (À F:ℝ)):=by have q2:=Í ņ (Ù (cZ T (av (Ł D*(À F:ℝ)))));simpa only[bI]using kW.trans (by simpa only[a1]using q2)
 calc _≤(cZ T (av (Ł D*(À F:ℝ))):ℝ)*Ò (-(a_ D/4)*(À F:ℝ)*Ĉ (À F:ℝ)):=IE
 _≤(ϵ D:ℝ)*Ò (-(a_ D/4)*(À F:ℝ)*Ĉ (À F:ℝ)):=Î (by exact_mod_cast hJ) (aN _).le
 _=_:=rfl
def dY(D q m:ℕ):ℝ:=(2*(m:ℝ))*((2*(D:ℝ)^3)/(q:ℝ))
def g1(D q:ℕ):ℝ:=(ϵ D:ℝ)*Ò (-kw D*(q:ℝ)*Ĉ (q:ℝ))
def Ÿ(D K q m:ℕ):ℝ:=if(m:ℝ)≤ϰ D*(q:ℝ)then dY D q m^((K-2)*m)else g1 D q+Ò (-(((K:ℝ)*bI D-2)*(m:ℝ)))
theorem ex(D K q m:ℕ):0≤Ÿ D K q m:=by unfold Ÿ dY g1;split_ifs<;>positivity
theorem g5(D q m:ℕ):dY D q m=2*ÿ D*(m:ℝ)/(q:ℝ):=by unfold dY ÿ;ring
theorem i4(D q m:ℕ)(hD:1≤D)(hq:0<q)(ņ:(m:ℝ)≤ϰ D*(q:ℝ)):dY D q m≤1/2:=by
 have hC:=jT D hD;have Mc:(0:ℝ)<q:=ϐ.mpr hq;have op:0≤2*ÿ D/(q:ℝ):=c5 (ą (by norm_num) hC.le) Mc.le;have zW:=Í ņ op;have oo:(2*ÿ D/(q:ℝ))*(ϰ D*(q:ℝ))=1/2:=by unfold ϰ;field_simp[hC.ne',Mc.ne'];ring
 rw[oo]at zW;rw[g5];calc _=(2*ÿ D/(q:ℝ))*(m:ℝ):=by ring
 _≤1/2:=zW
theorem jx(D:ℕ)(hD:1≤D)(K:ℕ):∃Q:ℕ,∀(F:Type u)[ē F][Ö F][É F](n:ℕ)(Ê:Data F n),Bounded D Ê→Q≤À F→∀(I:Á (õ n))(T:Á (ñ n K)),T⊆ĝ I K→T.card≤2*I.card→(Ζ F n K).é (ĩ Ê I T)≤Ÿ D K (À F) I.card:=by
 obtain⟨Q,hQ⟩:=lv.{u} D hD K;refine⟨Q,?_⟩;intro F _ _ _ n Ê Ρ hq I T hT ġ;unfold Ÿ;by_cases ņ:(I.card:ℝ)≤ϰ D*(À F:ℝ);·rw[v9 ņ];have bk:=i4 D (À F) I.card hD ŕ ņ;exact o2 Ê Ρ I T hT ġ (bk.trans (by norm_num))
 ·rw[gu ņ];have Į:(À F:ℝ)/(4*ÿ D)<I.card:=by
   calc _=ϰ D*(À F:ℝ):=by unfold ϰ;ring
   _<I.card:=a4 ņ
  have h6:=hQ F n Ê Ρ hq I T Į ġ;have ID:(Ζ F n K).é (fun ì=>(Ι Ê I T ì:ℝ)<bI D*(I.card:ℝ)*(À F:ℝ)^2)≤g1 D (À F):=by simpa only[g1,a1]using h6
  exact(gI Ê I T (bI D) hT ġ).trans (Ž ID x1)
end ċ
end
namespace ċ
variable{V ι:Type*}[dB:É V][É ι]
namespace Ġ
variable{G:kD V}{ì:V→ι}{J:Á ι}{c8:ι}{k:ℕ}
theorem E1(t:Ġ G ì J c8 k)(v:V)(Y:Á V)(r_:Y.Nonempty)(PH:∀a,a<k→c_ Y (t.y a))(fb:∃U,Ŀ G ì J U∧(∀a,a<k→ŗ G (t.x a) U=t.y a)∧ŗ G v U=Y)(rJ:∀U,Ŀ G ì J U→(∀a,a<k→ŗ G (t.x a) U=t.y a)→Y.card≤(ŗ G v U).card)(B0:ì v=c8∨∃b,b<k∧∃w∈t.y b,ì v=ì w):Ć (Ġ G ì J c8 (k+1)):=let _:=dB;by
 classical
  let X:ℕ→V:=fun a=>if a=k then v else t.x a;let Z:ℕ→Á V:=fun a=>if a=k then Y else t.y a;have Ka:X k=v:=by simp[X]
  have GK:Z k=Y:=by simp[Z]
  have GM(a:ℕ)(ha:a<k):X a=t.x a:=by simp only[X,gu (Dy ha)]
  have zo(a:ℕ)(ha:a<k):Z a=t.y a:=by simp only[Z,gu (Dy ha)]
  refine⟨⟨X,Z,?_,?_,?_,?_,?_⟩⟩
  ·intro a ha;by_cases Ly:a=k;·subst a;rw[GK];exact r_
   ·have Cr:a<k:=by omega
    rw[zo a Cr];exact t.nonempty a Cr
  ·intro a ha b hb tO;by_cases Ly:a=k
   ·subst a;have PR:b<k:=by omega
    rw[GK,zo b PR];exact PH b PR
   ·have Cr:a<k:=by omega
    by_cases Sl:b=k;·subst b;rw[zo a Cr,GK];exact(PH a Cr).symm
    ·have PR:b<k:=by omega
     rw[zo a Cr,zo b PR];exact t.disjoint a Cr b PR tO
  ·obtain⟨U,hU,Mf,Pd⟩:=fb;refine⟨U,hU,?_⟩;intro a ha;by_cases Ly:a=k;·subst a;rw[Ka,GK];exact Pd
   ·have Cr:a<k:=by omega
    rw[GM a Cr,zo a Cr];exact Mf a Cr
  ·intro a ha U hU B5;by_cases Ly:a=k;·subst a;rw[Ka,GK];apply rJ U hU;intro b hb;have dr:=B5 b hb;rw[GM b hb,zo b hb]at dr;exact dr
   ·have Cr:a<k:=by omega
    rw[GM a Cr,zo a Cr];apply t.minimal a Cr U hU;intro b hb;have Sl:b<k:=E5 hb Cr;have dr:=B5 b hb;rw[GM b Sl,zo b Sl]at dr;exact dr
  ·intro a ha;by_cases Ly:a=k
   ·subst a;rw[Ka];rcases B0 with hr|⟨b,hb,w,hw,hp⟩;·exact bz hr
    ·apply bn;refine⟨b,hb,w,?_,hp⟩;rw[zo b hb];exact hw
   ·have Cr:a<k:=by omega
    rw[GM a Cr];rcases t.origin a Cr with hr|⟨b,hb,w,hw,hp⟩;·exact bz hr
    ·apply bn;refine⟨b,hb,w,?_,hp⟩;rw[zo b (E5 hb Cr)];exact hw
end Ġ
end ċ
namespace ċ
variable{V ι:Type*}[dB:É V][É ι]
variable{G:kD V}{ì:V→ι}
theorem xg{J:Á ι}{U:Á V}{c8:ι}{x:V}(hU:Ŀ G ì J U)(tB:c8∉J)(gy:ì x=c8)(GC:∀y∈U,¬G.Adj x y):Ŀ G ì (insert c8 J) (insert x U):=by
 have Gv(y:V)(hy:y∈U):ì y≠c8:=by intro dr;apply tB;rw[←hU.2.2];exact Ø.mpr ⟨y,hy,dr⟩
 refine⟨?_,?_,?_⟩
 ·intro a ha b hb;rcases ŏ.mp ha with rfl|PU
  ·rcases ŏ.mp hb with rfl|Mu;·exact G.irrefl
   ·exact GC b Mu
  ·rcases ŏ.mp hb with rfl|Mu;·intro tO;exact GC a PU tO.symm
   ·exact hU.1 a PU b Mu
 ·intro a ha b hb tO;change a∈insert x U at ha;change b∈insert x U at hb;rcases ŏ.mp ha with rfl|PU
  ·rcases ŏ.mp hb with rfl|Mu;·rfl
   ·exact(Gv b Mu (tO.symm.trans gy)).elim
  ·rcases ŏ.mp hb with rfl|Mu;·exact(Gv a PU (tO.trans gy)).elim
   ·exact hU.2.1 PU Mu tO
 ·rw[Finset.image_insert,hU.2.2,gy]
theorem pe[Ö ι](Pw:¬∃U:Á V,Ŀ G ì Û U):∃c8:ι,∃J:Á ι,∃U:Á V,c8∉J∧Ŀ G ì J U∧¬∃U':Á V,Ŀ G ì (insert c8 J) U':=let _:=dB;by
 classical
  let qs:Á (Á ι):=Û.filter (fun J=>∃U:Á V,Ŀ G ì J U);have rL:(∅:Á ι)∈qs:=by apply Ä.mpr;refine⟨Ý _,∅,?_⟩;simp[Ŀ,Bx]
  obtain⟨J,hJ,FM⟩:=xa qs (fun J:Á ι=>J.card) ⟨∅,rL⟩;obtain⟨U,hU⟩:=(Ä.mp hJ).2;have Sw:J≠Û:=by intro dr;apply Pw;exact⟨U,dr▸hU⟩
  obtain⟨c8,tB⟩:∃c8:ι,c8∉J:=by by_contra r9;apply Sw;apply E9.mpr;intro i;by_contra hi;exact r9 ⟨i,hi⟩
  refine⟨c8,J,U,tB,hU,?_⟩;intro Sx;have o_:insert c8 J∈qs:=Ä.mpr ⟨Ý _,Sx⟩;have Gd:=FM (insert c8 J) o_;rw[sh tB]at Gd;exact IT J.card Gd
end ċ
namespace ċ
variable{V ι:Type*}[É V][É ι]
namespace Ġ
variable{G:kD V}{ì:V→ι}{J:Á ι}{c8:ι}{k:ℕ}
theorem AZ(t:Ġ G ì J c8 k)(tB:c8∉J)(Nf:¬∃U',Ŀ G ì (insert c8 J) U'){v:V}{U:Á V}(hU:Ŀ G ì J U)(fb:∀a,a<k→ŗ G (t.x a) U=t.y a)(D1:ì v∈t.indices)(Fz:∀z∈t.vertices,¬G.Adj v z):(ŗ G v U).Nonempty:=by
 apply Finset.nonempty_iff_ne_empty.mpr;intro rL;have JX:=vI.mp rL;have G5(a:ℕ)(ha:a<k):¬G.Adj (t.x a) v:=by
  have o_:t.x a∈t.vertices:=by change t.x a∈t.jj∪t.ay;exact fy _ (AG.mpr ⟨a,ha,rfl⟩)
  intro U0;exact Fz (t.x a) o_ U0.symm
 change ì v∈insert c8 (t.ay.image ì)at D1;rcases ŏ.mp D1 with MW|KW;·exact Nf ⟨insert v U,xg hU tB MW JX⟩
 ·obtain⟨y,hy,MR⟩:=Ø.mp KW;obtain⟨b,hb,L5⟩:=lZ.mp hy;have SW:y∈ŗ G (t.x b) U:=by rw[fb b hb];exact L5
  have N6:y∈U:=(eq.mp SW).1;have NK:=yY hU N6 MR.symm JX;have B5:∀a,a<b→ŗ G (t.x a) (insert v (U.erase y))=t.y a:=by
   intro a ha;have Ly:a<k:=E5 ha hb;have OE:y∉ŗ G (t.x a) U:=by rw[fb a Ly];intro Ro;exact ų.mp (t.disjoint a Ly b hb (Dy ha)) Ro L5
   exact(mG G (t.x a) v y U (G5 a Ly) OE).trans (fb a Ly)
  have rJ:=t.minimal b hb (insert v (U.erase y)) NK B5;have va:=rY G (t.x b) v y U (G5 b hb) SW;rw[fb b hb]at va;exact Nat.not_lt_of_ge rJ va
theorem ep(t:Ġ G ì J c8 k){U:Á V}(fb:∀a,a<k→ŗ G (t.x a) U=t.y a):t.ay⊆U:=by
 intro v hv;obtain⟨a,ha,TV⟩:=lZ.mp hv;have TU:v∈ŗ G (t.x a) U:=by rw[fb a ha];exact TV
 exact A0 G (t.x a) U TU
theorem zd(t:Ġ G ì J c8 k):Bx ì (t.ay:VW V):=by obtain⟨U,hU,fb⟩:=t.BM;intro x hx y hy uC;exact hU.2.1 (t.ep fb hx) (t.ep fb hy) uC
theorem xA(t:Ġ G ì J c8 k):t.ay.image ì⊆J:=by obtain⟨U,hU,fb⟩:=t.BM;intro i hi;obtain⟨x,hx,rfl⟩:=Ø.mp hi;rw[←hU.2.2];exact Ø.mpr ⟨x,t.ep fb hx,rfl⟩
theorem l0(t:Ġ G ì J c8 k):k≤t.ay.card:=by
 have GE:((aK k:Á ℕ):VW ℕ).PairwiseDisjoint t.y:=by intro a ha b hb tO;exact t.disjoint a (qE.mp ha) b (qE.mp hb) tO
 simpa only[ay,wa]using(Finset.card_le_card_biUnion GE (fun a ha=>t.nonempty a (qE.mp ha)))
theorem length_le_card(t:Ġ G ì J c8 k)[Ö V]:k≤À V:=t.l0.trans (Finset.card_le_univ t.ay)
theorem CM(t:Ġ G ì J c8 k):t.indices.Nonempty:=by exact⟨c8,oP c8 (t.ay.image ì)⟩
theorem x5(t:Ġ G ì J c8 k){i:ι}:i∈t.indices↔i=c8∨∃b,b<k∧∃y∈t.y b,i=ì y:=by
 unfold indices;constructor
 ·intro hi;rcases ŏ.mp hi with hi|hi;·exact bz hi
  ·obtain⟨y,hy,gy⟩:=Ø.mp hi;obtain⟨b,hb,L5⟩:=lZ.mp hy;exact bn ⟨b,hb,y,L5,gy.symm⟩
 ·intro hi;apply ŏ.mpr;rcases hi with hi|⟨b,hb,y,hy,gy⟩;·exact bz hi
  ·exact bn (Ø.mpr ⟨y,lZ.mpr ⟨b,hb,hy⟩,gy.symm⟩)
theorem BC(t:Ġ G ì J c8 k):∀x∈t.vertices,ì x∈t.indices:=by
 intro x hx;change x∈t.jj∪t.ay at hx;rcases Ϟ.mp hx with hx|hx
 ·obtain⟨a,ha,rfl⟩:=AG.mp hx;apply(x5 t).mpr;rcases t.origin a ha with gy|⟨b,hb,y,hy,gy⟩;·exact bz gy
  ·exact bn ⟨b,Nat.lt_trans hb ha,y,hy,gy⟩
 ·change ì x∈insert c8 (t.ay.image ì);exact gG (Ø.mpr ⟨x,hx,rfl⟩)
theorem Cg(t:Ġ G ì J c8 k):t.jj.card≤k:=by simpa only[jj,wa]using(aA (s:=aK k) (f:=t.x))
theorem F3(t:Ġ G ì J c8 k)(tB:c8∉J):t.indices.card=t.ay.card+1:=by
 have fc:c8∉t.ay.image ì:=by intro o_;exact tB (t.xA o_)
 rw[indices,sh fc,ua t.zd]
theorem C7(t:Ġ G ì J c8 k)(tB:c8∉J):t.vertices.card≤2*(t.indices.card-1):=by
 calc t.vertices.card≤t.jj.card+t.ay.card:=Χ t.jj t.ay
 _≤t.ay.card+t.ay.card:=gV (t.Cg.trans t.l0) _
 _=2*(t.indices.card-1):=by rw[t.F3 tB];omega
theorem extend[Ö V](t:Ġ G ì J c8 k)(tB:c8∉J)(Nf:¬∃U',Ŀ G ì (insert c8 J) U')(FJ:¬pH G ì):Ć (Ġ G ì J c8 (k+1)):=by
 classical
  have FI:¬nf G ì t.indices t.vertices:=by intro hd;exact FJ ⟨t.indices,t.vertices,t.CM,t.BC,t.C7 tB,hd⟩
  unfold nf at FI;push Not at FI;obtain⟨v,D1,S0,Fz⟩:=FI;let qs:Á (Á V):=Û.filter (fun U=>Ŀ G ì J U∧∀a,a<k→ŗ G (t.x a) U=t.y a);have GI:qs.Nonempty:=by obtain⟨U,hU,fb⟩:=t.BM;exact⟨U,Ä.mpr ⟨Ý _,hU,fb⟩⟩
  obtain⟨U,Va,rJ⟩:=Finset.exists_min_image qs (fun U=>(ŗ G v U).card) GI;have hU:=(Ä.mp Va).2;have r_:=t.AZ tB Nf hU.1 hU.2 D1 Fz;apply t.E1 v (ŗ G v U) r_
  ·intro a ha;apply ų.mpr;intro z Oy Ox;have TJ:z∈t.vertices:=by change z∈t.jj∪t.ay;exact bM _ (lZ.mpr ⟨a,ha,Ox⟩)
   exact Fz z TJ (eq.mp Oy).2
  ·exact⟨U,hU.1,hU.2,rfl⟩
  ·intro U' NK M5;exact rJ U' (Ä.mpr ⟨Ý _,NK,M5⟩)
  ·exact(t.x5).mp D1
end Ġ
end ċ
namespace ċ
variable{V ι:Type*}[É V][É ι]
theorem jA[Ö V][Ö ι](G:kD V)(ì:V→ι)(gy:r5 ì)(Nf:¬∃U,Ŀ G ì Û U):pH G ì:=by
 classical
  by_contra FJ;obtain⟨c8,J,U,tB,hU,RP⟩:=pe Nf;obtain⟨v,hv⟩:=gy c8;have K2:∀k,Ć (Ġ G ì J c8 k):=by intro k;induction k with|zero=>exact⟨Ġ.empty v hU⟩|succ k ih=>obtain⟨t⟩:=ih;exact t.extend tB RP FJ
  obtain⟨t⟩:=K2 (À V+1);exact IT (À V) t.length_le_card
theorem rT[Ö V][Ö ι](G:kD V)(ì:V→ι)(gy:r5 ì)(Nf:¬∃U,Ŀ G ì Û U):∃I:Á ι,∃T:Á V,I.Nonempty∧T⊆Û.filter (fun x=>ì x∈I)∧T.card≤2*(I.card-1)∧nf G ì I T:=by obtain⟨I,T,hI,hT,ġ,HC⟩:=jA G ì gy Nf;refine⟨I,T,hI,?_,ġ,HC⟩;intro x hx;exact Ä.mpr ⟨Ý _,hT x hx⟩
end ċ
namespace ċ
variable{F:Type*}[ē F][É F]{n K:ℕ}
def fn(Ê:Data F n)(ì:dh F n K):kD (ñ n K)where Adj e f:=e.1≠f.1∧dt Ê e.1 f.1 (ì e) (ì f);symm:=⟨fun _ _ h=>⟨Ne.symm h.1,h.2.symm⟩⟩;loopless:=⟨fun _ h=>h.1 rfl⟩
@[simp]theorem HN(Ê:Data F n)(ì:dh F n K)(e f:ñ n K):(fn Ê ì).Adj e f↔e.1≠f.1∧dt Ê e.1 f.1 (ì e) (ì f):=Iff.rfl
theorem ph(Ê:Data F n)(ì:dh F n K){U:Á (ñ n K)}(hU:Ŀ (fn Ê ì) Ϧ Û U):Ş Ê ì:=by
 classical
  have B4(i:õ n):∃k:õ K,(i,k)∈U:=by
   have hi:i∈U.image Ϧ:=by rw[hU.2.2];exact Ý i
   obtain⟨⟨j,k⟩,QQ,Iv⟩:=Ø.mp hi;change j=i at Iv;subst j;exact⟨k,QQ⟩
  let Ĳ:õ n→õ K:=fun i=>Classical.choose (B4 i);have qA(i:õ n):(i,Ĳ i)∈U:=ı (B4 i);refine⟨Ĳ,?_⟩;intro i j nI CX;exact hU.1 (i,Ĳ i) (qA i) (j,Ĳ j) (qA j) ⟨nI,CX⟩
theorem oS(Ê:Data F n)(ì:dh F n K)(h:Ş Ê ì):∃U:Á (ñ n K),Ŀ (fn Ê ì) Ϧ Û U:=by
 classical
  obtain⟨Ĳ,qA⟩:=h;refine⟨Û.image (fun i:õ n=>(i,Ĳ i)),?_,?_,?_⟩;·intro e he f hf Lz;obtain⟨i,_,rfl⟩:=Ø.mp he;obtain⟨j,_,rfl⟩:=Ø.mp hf;exact qA i j Lz.1 Lz.2
  ·intro e he f hf R7;obtain⟨i,_,rfl⟩:=Ø.mp he;obtain⟨j,_,rfl⟩:=Ø.mp hf;change i=j at R7;subst j;rfl
  ·apply E9.mpr;intro i;exact Ø.mpr ⟨(i,Ĳ i),Ø.mpr ⟨i,Ý i,rfl⟩,rfl⟩
theorem lN(Ê:Data F n)(ì:dh F n K):(∃U:Á (ñ n K),Ŀ (fn Ê ì) Ϧ Û U)↔Ş Ê ì:=by
 constructor;·rintro⟨U,hU⟩;exact ph Ê ì hU
 ·exact oS Ê ì
theorem wx(hK:0<K):r5 (Ϧ:ñ n K→õ n):=fun i=>⟨(i,⟨0,hK⟩),rfl⟩
theorem mF(Ê:Data F n)(ì:dh F n K)(hK:0<K)(pa:¬Ş Ê ì):∃I:Á (õ n),∃T:Á (ñ n K),I.Nonempty∧T⊆Û.filter (fun e=>e.1∈I)∧T.card≤2*(I.card-1)∧nf (fn Ê ì) Ϧ I T:=by apply rT (fn Ê ì) Ϧ (wx hK);intro FB;exact pa ((lN Ê ì).mp FB)
theorem uy(Ê:Data F n)(ì:dh F n K){I:Á (õ n)}{T:Á (ñ n K)}(HC:nf (fn Ê ì) Ϧ I T){e:ñ n K}(he:e.1∈I)(KE:e∉T):¬ϑ Ê T ì e.1 (ì e):=by intro Iy;obtain⟨f,hf,Lz⟩:=HC e he KE;exact Iy f hf Lz.2
theorem lW(Ê:Data F n)(ì:dh F n K)(hK:0<K)(pa:¬Ş Ê ì):∃I:Á (õ n),∃T:Á (ñ n K),I.Nonempty∧T⊆Û.filter (fun e=>e.1∈I)∧T.card≤2*I.card∧∀e:ñ n K,e.1∈I→e∉T→¬ϑ Ê T ì e.1 (ì e):=by
 obtain⟨I,T,hI,hT,ġ,HC⟩:=mF Ê ì hK pa;refine⟨I,T,hI,hT,?_,?_⟩;·exact ġ.trans (cf 2 (F5 I.card 1))
 ·intro e he KE;exact uy Ê ì HC he KE
end ċ
namespace ċ
variable{α:Type*}[oi:É α]
theorem i3(S:Á α)(x:ℝ)(hx:0≤x):(∑T∈S.powerset,x^T.card)≤Ò ((S.card:ℝ)*x):=let _:=oi;by
 calc(∑T∈S.powerset,x^T.card)=∏_a∈S,(1+x):=by simpa only[v']using(Finset.prod_one_add (f:=fun _:α=>x) S).symm
 _≤Ò (∑_a∈S,x):=Real.prod_one_add_le_exp_sum S (fun _=>hx)
 _=Ò ((S.card:ℝ)*x):=by simp
theorem nC(S:Á α)(r:ℕ)(x:ℝ)(hx:0≤x)(MV:x≤1):(((S.powerset.filter (fun T=>T.card≤r)).card:ℝ)*x^r)≤Ò ((S.card:ℝ)*x):=by
 calc(((S.powerset.filter (fun T=>T.card≤r)).card:ℝ)*x^r)=∑_T∈S.powerset.filter (fun T=>T.card≤r),x^r:=by simp
 _≤∑T∈S.powerset.filter (fun T=>T.card≤r),x^T.card:=by apply Ô;intro T hT;exact u0 hx MV (Ä.mp hT).2
 _≤∑T∈S.powerset,x^T.card:=Ř (ĭ _ _) (fun T _ _=>ϯ hx T.card)
 _≤Ò ((S.card:ℝ)*x):=i3 S x hx
theorem nD(S:Á α)(m:ℕ)(x:ℝ)(hx:0≤x):(((S.powerset.filter (fun T=>T.card=m)).card:ℝ)*x^m)≤Ò ((S.card:ℝ)*x):=by
 calc(((S.powerset.filter (fun T=>T.card=m)).card:ℝ)*x^m)=∑_T∈S.powerset.filter (fun T=>T.card=m),x^m:=by simp
 _=∑T∈S.powerset.filter (fun T=>T.card=m),x^T.card:=by apply ç rfl;intro T hT;rw[(Ä.mp hT).2]
 _≤∑T∈S.powerset,x^T.card:=Ř (ĭ _ _) (fun T _ _=>ϯ hx T.card)
 _≤Ò ((S.card:ℝ)*x):=i3 S x hx
theorem yI(S:Á α)(K m:ℕ)(hK:1≤K)(ġ:S.card=K*m):((S.powerset.filter (fun T=>T.card≤2*m)).card:ℝ)≤(3*(K:ℝ)^2)^m:=by
 have Tr:(1:ℝ)≤(K:ℝ):=by exact Nat.one_le_cast.mpr hK
 have pB:(0:ℝ)<(K:ℝ):=Ă cy Tr;have Qd:(K:ℝ)≠0:=ef pB;have J4:Ò 1≤(3:ℝ):=by have h:=Real.exp_le_two_add_div_two_sub (x:=(1:ℝ)) zero_le_one one_lt_two;norm_num at h;exact h
 have zS:=nC S (2*m) (K:ℝ)⁻¹ (HQ.mpr pB.le) (inv_le_one_of_one_le₀ Tr);have dC:(S.card:ℝ)*(K:ℝ)⁻¹=(m:ℝ):=by rw[ġ,Ŏ];field_simp[Qd]
 have HA:Ò (m:ℝ)=Ò 1^m:=by simpa only[kH]using iy (1:ℝ) m
 have B8:(3*(K:ℝ)^2)^m*((K:ℝ)⁻¹)^(2*m)=(3:ℝ)^m:=by rw[Dj,←w9];congr 1;rw[a1,←w9,Oh Qd,one_pow,kH]
 apply(kI (gF (inv_pos.mpr pB) (2*m))).mp;calc((S.powerset.filter (fun T=>T.card≤2*m)).card:ℝ)*((K:ℝ)⁻¹)^(2*m)≤Ò (m:ℝ):=by simpa only[dC]using zS
 _=Ò 1^m:=HA
 _≤(3:ℝ)^m:=ď (aN 1).le J4 m
 _=(3*(K:ℝ)^2)^m*((K:ℝ)⁻¹)^(2*m):=B8.symm
theorem yM(S:Á α)(m:ℕ):((S.powerset.filter (fun T=>T.card=m)).card:ℝ)≤(Ò 1*(S.card:ℝ)/(m:ℝ))^m:=by
 by_cases hm:m=0
 ·subst m;have rL:S.powerset.filter (fun T=>T.card=0)={∅}:=by
   ext T;simp only[Ä,HW,AQ,rn];constructor;·exact And.right
   ·intro hT;subst T;exact⟨s0 S,rfl⟩
  rw[rL];simp
 by_cases hS:S.card=0;·have Q_:S=∅:=AQ.mp hS;subst S;simp[hm,Ne.symm hm]
 have De:(0:ℝ)<(m:ℝ):=by exact ϐ.mpr (Kw hm)
 have Mv:(0:ℝ)<(S.card:ℝ):=by exact ϐ.mpr (Kw hS)
 have Pi:(m:ℝ)≠0:=ef De;have P2:(S.card:ℝ)≠0:=ef Mv;have L8:(0:ℝ)<(m:ℝ)/(S.card:ℝ):=kJ De Mv;have zS:=nD S m ((m:ℝ)/(S.card:ℝ)) L8.le;have dC:(S.card:ℝ)*((m:ℝ)/(S.card:ℝ))=(m:ℝ):=by field_simp[Pi,P2]
 have HA:Ò (m:ℝ)=Ò 1^m:=by simpa only[kH]using iy (1:ℝ) m
 have B8:(Ò 1*(S.card:ℝ)/(m:ℝ))^m*((m:ℝ)/(S.card:ℝ))^m=Ò 1^m:=by rw[←w9];congr 1;field_simp[Pi,P2]
 apply(kI (gF L8 m)).mp;calc((S.powerset.filter (fun T=>T.card=m)).card:ℝ)*((m:ℝ)/(S.card:ℝ))^m≤Ò (m:ℝ):=by simpa only[dC]using zS
 _=Ò 1^m:=HA
 _=(Ò 1*(S.card:ℝ)/(m:ℝ))^m*((m:ℝ)/(S.card:ℝ))^m:=B8.symm
end ċ
namespace ċ
variable{F:Type*}[ē F][ĉ:Ö F][É F]{n K:ℕ}
theorem gM(Ê:Data F n)(ì:dh F n K)(hK:0<K)(pa:¬Ş Ê ì):∃I∈(Û:Á (õ n)).powerset.filter Finset.Nonempty,∃T∈(ĝ I K).powerset.filter (fun T=>T.card≤2*I.card),ĩ Ê I T ì:=let _:=ĉ;by
 classical
  obtain⟨I,T,hI,hT,ġ,r9⟩:=lW Ê ì hK pa;have PY:T⊆ĝ I K:=by simpa only[ug]using hT
  refine⟨I,Ä.mpr ⟨?_,hI⟩,T,?_,r9⟩;all_goals grind
theorem vp(Ê:Data F n)(I:Á (õ n))(hK:1≤K)(b:ℝ)(hb:0≤b)(Ţ:∀T:Á (ñ n K),T⊆ĝ I K→T.card≤2*I.card→(Ζ F n K).é (ĩ Ê I T)≤b):(∑T∈(ĝ I K).powerset.filter (fun T=>T.card≤2*I.card),(Ζ F n K).é (ĩ Ê I T))≤(3*K^2)^I.card*b:=by
 classical
  calc _≤∑_T∈(ĝ I K).powerset.filter (fun T=>T.card≤2*I.card),b:=by apply Ô;grind
  _=((ĝ I K).powerset.filter (fun T=>T.card≤2*I.card)).card*b:=by simp
  _≤(3*K^2)^I.card*b:=by apply Î _ hb;apply yI (ĝ I K) K I.card hK;simp[jG]
theorem nW(Ê:Data F n)(m:ℕ)(hK:1≤K)(b:ℝ)(hb:0≤b)(Ţ:∀I:Á (õ n),I.card=m→∀T:Á (ñ n K),T⊆ĝ I K→T.card≤2*I.card→(Ζ F n K).é (ĩ Ê I T)≤b):(∑I∈(Û:Á (õ n)).powerset.filter (fun I=>I.card=m),∑T∈(ĝ I K).powerset.filter (fun T=>T.card≤2*I.card),(Ζ F n K).é (ĩ Ê I T))≤((Ò 1*(n:ℝ)/(m:ℝ))^m*(3*(K:ℝ)^2)^m)*b:=by
 classical
  have ŭ:(((Û:Á (õ n)).powerset.filter (fun I=>I.card=m)).card:ℝ)≤(Ò 1*(n:ℝ)/(m:ℝ))^m:=by simpa using yM (Û:Á (õ n)) m
  have op:0≤(3*(K:ℝ)^2)^m*b:=ą (ϯ (ą (by simp) (ť (K:ℝ))) m) hb;calc _≤∑_I∈(Û:Á (õ n)).powerset.filter (fun I=>I.card=m),(3*(K:ℝ)^2)^m*b:=by apply Ô;intro I hI;have ġ:=(Ä.mp hI).2;simpa only[ġ]using vp Ê I hK b hb (Ţ I ġ)
  _=(((Û:Á (õ n)).powerset.filter (fun I=>I.card=m)).card:ℝ)*((3*(K:ℝ)^2)^m*b):=by simp
  _≤(Ò 1*(n:ℝ)/(m:ℝ))^m*((3*(K:ℝ)^2)^m*b):=Î ŭ op
  _=((Ò 1*(n:ℝ)/(m:ℝ))^m*(3*(K:ℝ)^2)^m)*b:=(a1 _ _ _).symm
theorem kh(Ê:Data F n)(ì:dh F n K)(hK:0<K)(pa:¬Ş Ê ì):∃m∈(aK (n+1)).filter (fun m=>0< m),∃I∈Û.powerset.filter (fun I=>I.card=m),∃T∈(ĝ I K).powerset.filter (fun T=>T.card≤2*I.card),ĩ Ê I T ì:=by
 classical
  obtain⟨I,hI,T,hT,r9⟩:=gM Ê ì hK pa;have ġ:I.card≤n:=by simpa using ã (Ig I)
  refine⟨I.card,?_,I,?_,T,hT,r9⟩;all_goals grind
theorem ec(Ê:Data F n)(hK:0<K):(Ζ F n K).é (fun ì=>¬Ş Ê ì)≤∑m∈(aK (n+1)).filter (fun m=>0< m),∑I∈Û.powerset.filter (fun I=>I.card=m),∑T∈(ĝ I K).powerset.filter (fun T=>T.card≤2*I.card),(Ζ F n K).é (ĩ Ê I T):=by
 classical
  calc _≤(Ζ F n K).é (fun ì=>∃m∈(aK (n+1)).filter (fun m=>0< m),∃I∈Û.powerset.filter (fun I=>I.card=m),∃T∈(ĝ I K).powerset.filter (fun T=>T.card≤2*I.card),ĩ Ê I T ì):=(Ζ F n K).ϱ (fun ì pa=>kh Ê ì hK pa)
  _≤∑m∈(aK (n+1)).filter (fun m=>0< m),(Ζ F n K).é (fun ì=>∃I∈Û.powerset.filter (fun I=>I.card=m),∃T∈(ĝ I K).powerset.filter (fun T=>T.card≤2*I.card),ĩ Ê I T ì):=e5 _ _ _
  _≤∑m∈(aK (n+1)).filter (fun m=>0< m),∑I∈Û.powerset.filter (fun I=>I.card=m),(Ζ F n K).é (fun ì=>∃T∈(ĝ I K).powerset.filter (fun T=>T.card≤2*I.card),ĩ Ê I T ì):=by apply Ô;intro m _;exact e5 _ _ _
  _≤∑m∈(aK (n+1)).filter (fun m=>0< m),∑I∈Û.powerset.filter (fun I=>I.card=m),∑T∈(ĝ I K).powerset.filter (fun T=>T.card≤2*I.card),(Ζ F n K).é (ĩ Ê I T):=by apply Ô;intro m _;apply Ô;intro I _;exact e5 _ _ _
theorem jt(Ê:Data F n)(hK:0<K)(b:ℕ→ℝ)(hb:∀m,0≤b m)(Ţ:∀I:Á (õ n),I.Nonempty→∀T:Á (ñ n K),T⊆ĝ I K→T.card≤2*I.card→(Ζ F n K).é (ĩ Ê I T)≤b I.card):(Ζ F n K).é (fun ì=>¬Ş Ê ì)≤∑m∈(aK (n+1)).filter (fun m=>0< m),((Ò 1*n/m)^m*(3*K^2)^m)*b m:=by classical refine(ec Ê hK).trans ?_;apply Ô;intro m hm;apply nW Ê m (di hK) (b m) (hb m);aesop
end ċ
section
universe u
namespace ċ
theorem xw(D n K q m:ℕ)(hn:n≤D*q):(Ò 1*(n:ℝ)/(m:ℝ))^m*(3*(K:ℝ)^2)^m≤(Ò 1*(D:ℝ)*(q:ℝ)/(m:ℝ))^m*(3*(K:ℝ)^2)^m:=by
 have Nd:(n:ℝ)≤(D:ℝ)*(q:ℝ):=by exact_mod_cast hn
 have bk:Ò 1*(n:ℝ)/(m:ℝ)≤Ò 1*(D:ℝ)*(q:ℝ)/(m:ℝ):=by simpa only[a1]using Ę (Í Nd (aN 1).le) (Ù m)
 exact Î (ď (by positivity) bk m) (by positivity)
theorem jw(D:ℕ)(hD:1≤D)(K:ℕ)(hK:6≤K)(ņ:Ϭ D K*(1/2:ℝ)^(K-3)≤1/2)(Į:ό D K*Ò (2-(K:ℝ)*bI D)≤1/2):∃Q:ℕ,∀(F:Type u)[ē F][Ö F][É F](n:ℕ)(Ê:Data F n),Bounded D Ê→Q≤À F→∀R:ℕ,(Ζ F n K).é (fun ì=>¬Ş Ê ì)≤dp D K R (Ϭ D K) (max 1 (ό D K)) (ÿ D) (ϵ D:ℝ) (kw D) (ϰ D) (À F):=by
 classical
  obtain⟨Q,hQ⟩:=jx.{u} D hD K;refine⟨Q,?_⟩;intro F _ _ _ n Ê Ρ hq R;let q:=À F;let S:=(aK (n+1)).filter (fun m=>0< m);let A:=Ϭ D K;let B:=ό D K;let C:=ÿ D;let c1:=ϰ D;let J:=(ϵ D:ℝ);let c:=kw D;let GP:=bI D;have b_:0<q:=ŕ;have Mc:(0:ℝ)<q:=ϐ.mpr b_;have hA:0≤A:=nZ D K hD;have hB:0≤B:=n0 D K hD;have hC:0<C:=jT D hD;have IF:0<c1:=lt D hD;have BZ(m:ℕ)(hm:m∈S):0< m:=(Ä.mp hm).2;have cE(m:ℕ)(hm:m∈S):m≤D*q:=by have RT:m≤n:=Nat.lt_succ_iff.mp (qE.mp (Ä.mp hm).1);exact RT.trans Ρ.1
  have D8:=jt Ê (by omega:0<K) (Ÿ D K q) (ex D K q) (fun I _ T hT ġ=>hQ F n Ê Ρ hq I T hT ġ);have Hv(m:ℕ)(hm:m∈S):((Ò 1*(n:ℝ)/(m:ℝ))^m*(3*(K:ℝ)^2)^m)*Ÿ D K q m≤ if(m:ℝ)≤c1*(q:ℝ)then(A*(2*C*(m:ℝ)/(q:ℝ))^(K-3))^m else B^m*(J*Ò (-c*(q:ℝ)*Ĉ (q:ℝ))+Ò (-(((K:ℝ)*GP-2)*(m:ℝ)))):=by
   have ŭ:=Î (xw D n K q m Ρ.1) (ex D K q m);refine ŭ.trans ?_;by_cases B1:(m:ℝ)≤c1*(q:ℝ)
   ·rw[v9 B1];have rK:Ÿ D K q m=(2*C*(m:ℝ)/(q:ℝ))^((K-2)*m):=by rw[Ÿ,v9 B1,g5]
    rw[rK];exact Ay (by simpa only[A,Ϭ,dZ,C]using nX m K C (D:ℝ) (q:ℝ) (BZ m hm) (by omega) Mc)
   ·rw[gu B1];have rK:Ÿ D K q m=J*Ò (-c*(q:ℝ)*Ĉ (q:ℝ))+Ò (-(((K:ℝ)*GP-2)*(m:ℝ))):=by rw[Ÿ,gu B1];rfl
    rw[rK];apply Î;·simpa only[B,ό,d0,c1]using zj m K (D:ℝ) (q:ℝ) c1 (BZ m hm) (Ù D) Mc IF (a4 B1)
    ·exact mX (ex D K q m) (Ay rK)
  have Iq:=vq (S.filter (fun m=>(m:ℝ)≤c1*(q:ℝ))) K R A C (q:ℝ) hA hC.le Mc (fun m hm=>di (BZ m (Ä.mp hm).1)) (fun m hm=>by simpa only[g5]using i4 D q m hD b_ (Ä.mp hm).2) ņ;have Iu:=A4 (S.filter (fun m=>¬(m:ℝ)≤c1*(q:ℝ))) D K q B J c c1 GP hB (Ù _) IF (fun m hm=>di (BZ m (Ä.mp hm).1)) (fun m hm=>cE m (Ä.mp hm).1) (fun m hm=>a4 (Ä.mp hm).2) Į;calc _≤∑m∈S,((Ò 1*(n:ℝ)/(m:ℝ))^m*(3*(K:ℝ)^2)^m)*Ÿ D K q m:=D8
  _≤∑m∈S,if(m:ℝ)≤c1*(q:ℝ)then(A*(2*C*(m:ℝ)/(q:ℝ))^(K-3))^m else B^m*(J*Ò (-c*(q:ℝ)*Ĉ (q:ℝ))+Ò (-(((K:ℝ)*GP-2)*(m:ℝ)))):=Ô Hv
  _=(∑m∈S.filter (fun m:ℕ=>(m:ℝ)≤c1*(q:ℝ)),(A*(2*C*(m:ℝ)/(q:ℝ))^(K-3))^m)+∑m∈S.filter (fun m:ℕ=>¬(m:ℝ)≤c1*(q:ℝ)),B^m*(J*Ò (-c*(q:ℝ)*Ĉ (q:ℝ))+Ò (-(((K:ℝ)*GP-2)*(m:ℝ)))):=Finset.sum_ite _ _
  _≤((R:ℝ)*A*(2*C*(R:ℝ)/(q:ℝ))^(K-3)+(1/2:ℝ)^R)+(J*((D:ℝ)*(q:ℝ))*(max 1 B)^(D*q)*Ò (-c*(q:ℝ)*Ĉ (q:ℝ))+(1/2:ℝ)^av (c1*(q:ℝ))):=Ž Iq Iu
  _=_:=by simp only[dp,A,B,C,J,c,c1,q];ring
theorem rU(D:ℕ)(hD:1≤D):∃K:ℕ,6≤K∧∀ε:ℝ,0<ε→∃Q:ℕ,∀(F:Type u)[ē F][Ö F][É F](n:ℕ)(Ê:Data F n),Bounded D Ê→Q≤À F→1-ε≤(Ζ F n K).é (fun ì=>Ş Ê ì):=by classical obtain⟨K,hK,ņ,Į⟩:=tV D;refine⟨K,hK,?_⟩;intro ε Ik;obtain⟨Q0,Vm⟩:=jw.{u} D hD K hK ņ Į.le;have Vw:3<K:=Ă (by norm_num:3<6) hK;have hB:(0:ℝ)< max 1 (ό D K):=Ă cy (u2 _ _);obtain⟨R,Wb,Q1,Vl⟩:=gP D K (Ϭ D K) (max 1 (ό D K)) (ÿ D) (ϵ D:ℝ) (kw D) (ϰ D) Vw hB (Du D hD) (lt D hD) Ik;refine⟨max Q0 Q1,?_⟩;intro F _ _ _ n Ê Ρ hq;have D7:Q0≤À F:=(u2 _ _).trans hq;have N9:Q1≤À F:=(Bs _ _).trans hq;have h5:(Ζ F n K).é (fun ì=>¬Ş Ê ì)<ε:=(Vm F n Ê Ρ D7 R).trans_lt (Vl (À F) N9);rw[(Ζ F n K).e6 (fun ì=>Ş Ê ì)]at h5;linarith
end ċ
end
section
open scoped Classical
namespace Construction
universe uk uf
variable{k:Type uk}[ē k][Ö k][É k]
def yc{F:Type uf}[ē F][Ö F][É F](σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(ha:ù a)(K:ℕ)(ì:Ų σ K):Prop:=ċ.Ş (ϊ σ u v Ľ) (ea σ K ì)∧à.as (ň (À k) K) (ň (À k) K/10) (ar σ u v Ľ a ha K ì)∧w7 (dd σ u v Ľ) (ĺ σ u v Ľ) ì
theorem qj(u v:k)(Ľ:u≠v)(a:Ú k)(ha:ù a)(hs:2≤À k):∃K Q:ℕ,6≤K∧∀(F:Type uf)[ē F][Ö F][É F](σ:k→+*F),Q≤À F→Å.ϙ F→(1+ň (À k) K/10*À F<ň (À k) K*À F/2)∧∃ì:Ų σ K,yc σ u v Ľ a ha K ì:=by
 classical
  let s:=À k;let D:=aF s;have hD:1≤D:=by dsimp[D,aF];omega
  obtain⟨K,hK,Ht⟩:=ċ.rU.{uf} D hD;obtain⟨QS,Vj⟩:=Ht (1/4) (by norm_num);let δ:=ň s K;let ρ:=δ/10;let DA:=Ĩ s K;have ho:0<δ:=mf s K;have EV:0<ρ:=kJ ho (by norm_num);have VB:0<DA:=Ă (by decide:0<2) (bK s K);obtain⟨QL,Vk⟩:=à.ir.{uf} DA δ ρ VB ho EV (1/4) (by norm_num);obtain⟨QT,Vi⟩:=uP s K (η:=1/4) (by norm_num);let QF:ℕ:=⌈10/δ⌉₊+1;refine⟨K,QS+QL+QT+2*(s-1)^2+QF,hK,?_⟩;intro F Ij Gs EU σ hq bA;have T':QS≤À F:=by omega
  have Ub:QL≤À F:=by omega
  have T_:QT≤À F:=by omega
  have ņ:2*(À k-1)^2≤À F:=by change 2*(s-1)^2≤À F;omega
  have Uc:QF≤À F:=by omega
  have H8:(QF:ℝ)≤À F:=by exact_mod_cast Uc
  have Nu:1+ρ*À F<δ*À F/2:=by
   have J9:10/δ≤(⌈10/δ⌉₊:ℝ):=sX _;have Į:10/δ<(À F:ℝ):=by dsimp[QF]at H8;push_cast at H8;linarith
   have tD:10<(À F:ℝ)*δ:=(zK ho).mp Į;dsimp[ρ];nlinarith
  refine⟨Nu,?_⟩;let μ:=bq (F:=F) (Ó σ) K;let Ew:Ų σ K→Prop:=fun ì=>ċ.Ş (ϊ σ u v Ľ) (ea σ K ì);let GS:Ų σ K→Prop:=fun ì=>à.as δ ρ (ar σ u v Ľ a ha K ì);let LR:Ų σ K→Prop:=w7 (dd σ u v Ľ) (ĺ σ u v Ľ);have QJ:1-(1/4:ℝ)≤μ.é Ew:=by have h:=Vj F (À (Ó σ)) (ϊ σ u v Ľ) (tP σ u v Ľ hs) T';rw[←lw σ K,Ã.i6]at h;exact h
  have JF:1-(1/4:ℝ)≤μ.é GS:=by have h:=Vk F Ub bA (xX σ u v Ľ a ha K hs ņ);change 1-(1/4:ℝ)≤(Ã.pi (eU σ u v Ľ a ha K)).é (à.as δ ρ)at h;rw[←no σ u v Ľ a ha K,Ã.i6]at h;exact h
  have x7:1-(1/4:ℝ)≤μ.é LR:=by have h:=yp σ u v Ľ K;have l3:=Vi (À F) T_;exact(Rf l3 1).trans h
  have B4:∃ì:Ų σ K,Ew ì∧GS ì∧LR ì:=by
   by_contra fc;have Nr:∀ì,Ew ì→¬GS ì∨¬LR ì:=by
    intro ì s1;by_cases hr:GS ì;·exact bn (fun ht=>fc ⟨ì,s1,hr,ht⟩)
    ·exact bz hr
   have D_:=(μ.ϱ Nr).trans (μ.dN (fun ì=>¬GS ì) (fun ì=>¬LR ì));rw[μ.e6,μ.e6]at D_;linarith
  obtain⟨ì,s1,K8,Hp⟩:=B4;exact⟨ì,s1,K8,Hp⟩
end Construction
end
section
open scoped Classical
namespace Construction
variable{k F:Type*}[ē k][ē F][Ö k][Ö F][É k][É F]
def nc(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(K:ℕ)(b:Ų σ K):Á (Æ F):=Û.biUnion (fun i=>Û.biUnion (fun j=>Ā σ (á σ u v Ľ i) (b i j) a))
@[simp]theorem DC(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(K:ℕ)(b:Ų σ K)(l:Æ F):l∈nc σ u v Ľ a K b↔∃i j,l∈Ā σ (á σ u v Ľ i) (b i j) a:=by simp only[nc,Ď,Ý,Ϯ]
def cH(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(K:ℕ)(b:Ų σ K)(Ĳ:Ó σ→õ K):Á (Æ F):=ϳ σ (á σ u v Ľ) (fun i=>b i (Ĳ i)) a
@[simp]theorem gp(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(K:ℕ)(b:Ų σ K)(Ĳ:Ó σ→õ K)(l:Æ F):l∈cH σ u v Ľ a K b Ĳ↔∃i,l∈Ā σ (á σ u v Ľ i) (b i (Ĳ i)) a:=bR σ (á σ u v Ľ) (fun i=>b i (Ĳ i)) a l
def Ν(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(K:ℕ)(b:Ų σ K)(Ĳ:Ó σ→õ K):Á (Ë F):=Û\(cH σ u v Ľ a K b Ĳ).biUnion Ñ
theorem er(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(K:ℕ)(b:Ų σ K)(Ĳ:Ó σ→õ K)(x:Ë F):x∈Ν σ u v Ľ a K b Ĳ↔∀l∈cH σ u v Ľ a K b Ĳ,¬Å x l:=by
 constructor;·intro hx l hl EG;exact(Ą.mp hx).2 (Ď.mpr ⟨l,hl,(Ė x l).mpr EG⟩)
 ·intro hx;refine Ą.mpr ⟨Ý _,?_⟩;intro h;obtain⟨l,hl,EG⟩:=Ď.mp h;exact hx l hl ((Ė x l).mp EG)
theorem gx(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(ha:ù a)(K:ℕ)(b:Ų σ K)(ignore:Á (Á (Ë F)))(x:Ë F):x∈à.Ĕ ignore (ar σ u v Ľ a ha K b)↔∀i j l,l∈Ā σ (á σ u v Ľ i) (b i j) a→Ñ l∉ignore→¬Å x l:=by
 constructor;·intro hx i j l hl hi EG;have ht:=à.aU.mp hx ((ă (ae σ K)) (i,j));rw[zH]at ht;apply ht;exact(dy _ _ ignore x).mpr ⟨l,hl,hi,EG⟩
 ·intro h;apply à.aU.mpr;intro t hx;change x∈à.aS ignore (ad σ (á σ u v Ľ (Δ σ K t).1) a ha K (b (Δ σ K t).1 (Δ σ K t).2))at hx;rw[ad,dy]at hx;grind
theorem k6(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(ha:ù a)(K:ℕ)(b:Ų σ K)(Ĳ:Ó σ→õ K):à.Ĕ ∅ (ar σ u v Ľ a ha K b)⊆Ν σ u v Ľ a K b Ĳ:=by intro x hx;apply(er σ u v Ľ a K b Ĳ x).mpr;intro l hl;obtain⟨i,hi⟩:=(gp σ u v Ľ a K b Ĳ l).mp hl;exact(gx σ u v Ľ a ha K b ∅ x).mp hx i (Ĳ i) l hi (by simp)
theorem gU(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(ha:ù a)(K:ℕ)(b:Ų σ K)(Ĳ:Ó σ→õ K)(Ģ:Æ F)(bZ:Ģ∉cH σ u v Ľ a K b Ĳ):à.Ĕ {Ñ Ģ} (ar σ u v Ľ a ha K b)⊆Ν σ u v Ľ a K b Ĳ:=by intro x hx;apply(er σ u v Ľ a K b Ĳ x).mpr;intro l hl;obtain⟨i,hi⟩:=(gp σ u v Ľ a K b Ĳ l).mp hl;apply(gx σ u v Ľ a ha K b {Ñ Ģ} x).mp hx i (Ĳ i) l hi;intro B3;have dr:=jh (rn.mp B3);grind
theorem mT(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(ha:ù a)(K:ℕ)(b:Ų σ K)(Ĳ:Ó σ→õ K)(δ ρ:ℝ)(jR:à.as δ ρ (ar σ u v Ľ a ha K b)):(∀Ģ,Ģ∉cH σ u v Ľ a K b Ĳ→δ*À F/2≤(Ν σ u v Ľ a K b Ĳ∩Ñ Ģ).card)∧(∀L:Á (Æ F),L.card≤À F→Ν σ u v Ľ a K b Ĳ⊆L.biUnion Ñ→∃p:Ç F,(1-ρ)*À F≤(à.ï L p).card):=by
 constructor;·intro Ģ bZ;apply(jR.1 Ģ).trans;exact_mod_cast ã (Finset.inter_subset_inter (gU σ u v Ľ a ha K b Ĳ Ģ bZ) (yR _))
 ·intro L hL Ū;apply jR.2 L hL;have bA:=(k6 σ u v Ľ a ha K b Ĳ).trans Ū;rw[Finset.sdiff_eq_empty_iff_subset.mpr bA,bg];simp
end Construction
end
section
variable{V I J:Type*}[dB:É V]
theorem fp.relabel{wz:V→I}{H:mV V}(AJ:fp wz H)(f:I≃J):fp (f∘wz) H:=let _:=dB;by
 intro e he j;obtain⟨v,hv,l2⟩:=AJ e he (f.symm j);refine⟨v,⟨hv.1,?_⟩,?_⟩;·change f (wz v)=j;rw[hv.2,f.apply_symm_apply]
 ·intro w hw;apply l2 w;refine⟨hw.1,?_⟩;exact f.injective (hw.2.trans (f.apply_symm_apply j).symm)
theorem fp.Dq[Ö I]{wz:V→I}{H:mV V}(AJ:fp wz H):fT (À I) H:=by refine⟨(ă I)∘wz,?_⟩;exact AJ.relabel (ă I)
end
namespace Construction
structure Ü(k F G:Type*)[É F]where
 Č:G→Á (Õ F)
 bG:∀i,{d:Õ F//d∈Č i}→k
 base:G→Ë k→Ë F
 transform:Ë k→Ë k
 dq:Á (Ë k)
 b8:Á (Ë F)
abbrev ŧ{k F G:Type*}[É F](Č:G→Á (Õ F)):=Æ F⊕(Σi:G,{d:Õ F//d∈Č i}×k)
variable{k F G:Type*}[et:ē k][ag:ē F]
variable[ī:É k][É F][ξ:É G]
def Ś(Ê:Ü k F G)(Ģ:Æ F):ŧ (k:=k) Ê.Č:=ó Ģ
def b5(Ê:Ü k F G)(i:G)(d:{d:Õ F//d∈Ê.Č i})(c:k):ŧ (k:=k) Ê.Č:=ä ⟨i,(d,c)⟩
def gi(Ê:Ü k F G):ŧ (k:=k) Ê.Č→Õ F|ó Ģ=>Ģ.1|ä v=>v.2.1.val
@[simp]theorem ub(Ê:Ü k F G)(Ģ:Æ F):gi Ê (Ś Ê Ģ)=Ģ.1:=by rfl
@[simp]theorem lL(Ê:Ü k F G)(i:G)(d:{d:Õ F//d∈Ê.Č i})(c:k):gi Ê (b5 Ê i d c)=d.val:=by rfl
def a9(Ê:Ü k F G)(i:G)(w:Ë k)(d:Õ F):ŧ (k:=k) Ê.Č:=if h:d∈Ê.Č i then b5 Ê i ⟨d,h⟩ (Ì (some (Ê.bG i ⟨d,h⟩)) (Ê.transform w))else Ś Ê (į d (Ê.base i w))
theorem dP(Ê:Ü k F G)(i:G)(w:Ë k)(d:Õ F)(hd:d∈Ê.Č i):a9 Ê i w d=b5 Ê i ⟨d,hd⟩ (Ì (some (Ê.bG i ⟨d,hd⟩)) (Ê.transform w)):=let _:=ī;let _:=ξ;by simp[a9,Ok hd]
theorem eK(Ê:Ü k F G)(i:G)(w:Ë k)(d:Õ F)(hd:d∉Ê.Č i):a9 Ê i w d=Ś Ê (į d (Ê.base i w)):=let _:=ī;let _:=ξ;by simp[a9,dif_neg hd]
@[simp]theorem iZ(Ê:Ü k F G)(i:G)(w:Ë k)(d:Õ F):gi Ê (a9 Ê i w d)=d:=by
 by_cases hd:d∈Ê.Č i;·rw[dP Ê i w d hd];rfl
 ·rw[eK Ê i w d hd];rfl
variable[Ö F]
def dO(Ê:Ü k F G)(x:Ë F):Á (ŧ (k:=k) Ê.Č):=Û.image (fun d=>Ś Ê (į d x))
def þ(Ê:Ü k F G)(i:G)(w:Ë k):Á (ŧ (k:=k) Ê.Č):=Û.image (a9 Ê i w)
theorem gw(Ê:Ü k F G)(x:Ë F)(d:Õ F):Ś Ê (į d x)∈dO Ê x:=let _:=et;ş _ (Ý d)
theorem pu{I V:Type*}[Ö I][É I][É V](wz:V→I)(td:I→V)(AJ:∀i,wz (td i)=i):∀i,∃! v,v∈Û.image td∧wz v=i:=by intro i;refine⟨td i,⟨ş _ (Ý i),AJ i⟩,?_⟩;grind
theorem yu{I V:Type*}[Ö I][É I][É V](wz:V→I)(td:I→V)(AJ:∀i,wz (td i)=i)(v:V):v∈Û.image td↔v=td (wz v):=by grind
theorem zh(Ê:Ü k F G)(x:Ë F):∀d,∃! v,v∈dO Ê x∧gi Ê v=d:=let _:=et;pu (gi Ê) (fun d=>Ś Ê (į d x)) (fun _=>rfl)
theorem wW(Ê:Ü k F G)(i:G)(w:Ë k):∀d,∃! v,v∈þ Ê i w∧gi Ê v=d:=pu (gi Ê) (a9 Ê i w) (iZ Ê i w)
theorem g9(Ê:Ü k F G)(i:G)(w:Ë k)(v:ŧ Ê.Č):v∈þ Ê i w↔v=a9 Ê i w (gi Ê v):=yu (gi Ê) (a9 Ê i w) (iZ Ê i w) v
variable[Ö G]
def Ż(Ê:Ü k F G):mV (ŧ (k:=k) Ê.Č):=by classical exact Ê.b8.image (dO Ê)∪Û.biUnion (fun i=>Ê.dq.image (þ Ê i))
@[simp]theorem e9(Ê:Ü k F G)(e:Á (ŧ Ê.Č)):e∈Ż Ê↔(∃x∈Ê.b8,dO Ê x=e)∨(∃i,∃w∈Ê.dq,þ Ê i w=e):=by classical simp only[Ż,Ϟ,Ø,Ď,Ý,Ϯ]
theorem A6(Ê:Ü k F G):fp (gi Ê) (Ż Ê):=by
 intro e he;rcases(e9 Ê e).mp he with⟨x,_,rfl⟩|⟨i,w,_,rfl⟩;·exact zh Ê x
 ·exact wW Ê i w
theorem tz(Ê:Ü k F G):fT (À F+1) (Ż Ê):=by simpa using(A6 Ê).Dq
end Construction
namespace Construction
variable{k F G:Type*}[et:ē k][ē F]
variable[É k][É F][É G][Ö F]
theorem eS(Ê:Ü k F G)(x:Ë F)(Ģ:Æ F):Ś Ê Ģ∈dO Ê x↔Å x Ģ:=by
 constructor;·intro hv;obtain⟨d,_,hd⟩:=Ø.mp hv;have dc:į d x=Ģ:=rk hd;rw[←dc];exact fw d x
 ·intro sI;rw[eL sI];exact gw Ê x Ģ.1
theorem ć(Ê:Ü k F G)(i:G)(w:Ë k)(Ģ:Æ F):Ś Ê Ģ∈þ Ê i w↔Ģ.1∉Ê.Č i∧Å (Ê.base i w) Ģ:=by
 rw[g9 Ê i w,ub];by_cases hd:Ģ.1∈Ê.Č i
 ·rw[dP Ê i w Ģ.1 hd];constructor;·intro tF;simp[Ś,b5]at tF
  ·intro h;exact E' (h.1 hd)
 ·rw[eK Ê i w Ģ.1 hd];constructor;·intro tF;have dc:Ģ=į Ģ.1 (Ê.base i w):=rk tF;exact⟨hd,(ô dK dc).symm⟩
  ·rintro⟨_,sI⟩;exact ô (Ś Ê) (eL sI)
theorem bE(Ê:Ü k F G)(i:G)(w:Ë k)(d:{d:Õ F//d∈Ê.Č i})(c:k):b5 Ê i d c∈þ Ê i w↔Å (Ê.transform w) (some (Ê.bG i d),c):=by
 rw[g9 Ê i w,lL,dP Ê i w d.val d.property];change b5 Ê i d c=b5 Ê i d (Ì (some (Ê.bG i d)) (Ê.transform w))↔Å (Ê.transform w) (some (Ê.bG i d),c);constructor;·intro tF;have hc:c=Ì (some (Ê.bG i d)) (Ê.transform w):=ô (fun v:Σj:G,{e:Õ F//e∈Ê.Č j}×k=>v.2.2) (vh tF);exact hc.symm
 ·intro sI;change Ì (some (Ê.bG i d)) (Ê.transform w)=c at sI;rw[sI]
theorem aB(Ê:Ü k F G)(i j:G)(nI:i≠j)(w:Ë k)(d:{d:Õ F//d∈Ê.Č i})(c:k):b5 Ê i d c∉þ Ê j w:=by
 intro hv;have tF:=(g9 Ê j w _).mp hv;rw[lL]at tF;by_cases hd:d.val∈Ê.Č j;·rw[dP Ê j w d.val hd]at tF;exact nI (ô Sigma.fst (vh tF))
 ·rw[eK Ê j w d.val hd]at tF;simp[Ś,b5]at tF
end Construction
namespace Construction
variable{k F G:Type*}[ē k][ē F]
variable[É k][É F][É G][Ö F]
private theorem ia{K:Type*}[ē K][É K](p q:Ë K):∃d:Õ K,Ì d p=Ì d q:=by have hp:Ì (l1 p q).1 p=(l1 p q).2:=cD p q;have hq:Ì (l1 p q).1 q=(l1 p q).2:=ϸ p q;grind
theorem o6(Ê:Ü k F G)(x y:Ë F):(dO Ê x∩dO Ê y).Nonempty:=by
 refine⟨Ś Ê (l1 x y),Þ.mpr ⟨?_,?_⟩⟩;·exact(eS Ê x _).2 (cD x y)
 ·exact(eS Ê y _).2 (ϸ x y)
theorem bu(Ê:Ü k F G)(i j:G)(w z:Ë k)(d:Õ F)(hi:d∉Ê.Č i)(hj:d∉Ê.Č j)(dr:Ì d (Ê.base i w)=Ì d (Ê.base j z)):(þ Ê i w∩þ Ê j z).Nonempty:=by
 refine⟨Ś Ê (į d (Ê.base i w)),Þ.mpr ⟨?_,?_⟩⟩;·exact(ć Ê i w _).2 ⟨hi,rfl⟩
 ·exact(ć Ê j z _).2 ⟨hj,dr.symm⟩
theorem e8(Ê:Ü k F G)(x:Ë F)(i:G)(w:Ë k)(fe:∀d∈Ê.Č i,Ì d x≠Ì d (Ê.base i w)):(dO Ê x∩þ Ê i w).Nonempty:=by
 obtain⟨d,hd⟩:=ia x (Ê.base i w);have fc:=fun hm=>fe d hm hd;refine⟨Ś Ê (į d x),Þ.mpr ⟨?_,?_⟩⟩;·exact gw Ê x d
 ·exact(ć Ê i w _).2 ⟨fc,hd.symm⟩
theorem mM(Ê:Ü k F G)(i j:G)(w z:Ë k)(hi:∀d∈Ê.Č i,Ì d (Ê.base i w)≠Ì d (Ê.base j z))(hj:∀d∈Ê.Č j,Ì d (Ê.base j z)≠Ì d (Ê.base i w)):(þ Ê i w∩þ Ê j z).Nonempty:=by obtain⟨d,hd⟩:=ia (Ê.base i w) (Ê.base j z);exact bu Ê i j w z d (fun hm=>hi d hm hd) (fun hm=>hj d hm hd.symm) hd
theorem pf(Ê:Ü k F G)(i:G)(cv:Õ k→Õ F)(o_:∀t:k,t≠0→cv (some t)∈Ê.Č i)(wF:∀(t:k)(ht:t≠0),Ê.bG i ⟨cv (some t),o_ t ht⟩=t)(kX:∀a:Õ k,a=none∨a=some 0→cv a∉Ê.Č i)(os:∀a:Õ k,a=none∨a=some 0→∀p q:Ë k,Ì a (Ê.transform p)=Ì a (Ê.transform q)→Ì (cv a) (Ê.base i p)=Ì (cv a) (Ê.base i q))(w z:Ë k):(þ Ê i w∩þ Ê i z).Nonempty:=by
 obtain⟨a,ha⟩:=ia (Ê.transform w) (Ê.transform z);cases a with
 |none=>exact bu Ê i i w z (cv none) (kX none (bz rfl)) (kX none (bz rfl)) (os none (bz rfl) w z ha)
 |some t=>
  by_cases ht:t=0;·subst t;exact bu Ê i i w z (cv (some 0)) (kX (some 0) (bn rfl)) (kX (some 0) (bn rfl)) (os (some 0) (bn rfl) w z ha)
  ·let d:{d:Õ F//d∈Ê.Č i}:=⟨cv (some t),o_ t ht⟩;have Le:Ê.bG i d=t:=wF t ht;let c:=Ì (some (Ê.bG i d)) (Ê.transform w);refine⟨b5 Ê i d c,Þ.mpr ⟨?_,?_⟩⟩;·exact(bE Ê i w d c).2 rfl
   ·apply(bE Ê i z d c).2;aesop
variable[Ö G]
theorem ja(Ê:Ü k F G)(cv:G→Õ k→Õ F)(o_:∀(i:G)(t:k),t≠0→cv i (some t)∈Ê.Č i)(wF:∀(i:G)(t:k)(ht:t≠0),Ê.bG i ⟨cv i (some t),o_ i t ht⟩=t)(kX:∀(i:G)(a:Õ k),a=none∨a=some 0→cv i a∉Ê.Č i)(os:∀(i:G)(a:Õ k),a=none∨a=some 0→∀p q:Ë k,Ì a (Ê.transform p)=Ì a (Ê.transform q)→Ì (cv i a) (Ê.base i p)=Ì (cv i a) (Ê.base i q))(fe:∀x∈Ê.b8,∀i,∀w∈Ê.dq,∀d∈Ê.Č i,Ì d x≠Ì d (Ê.base i w))(zV:∀i j:G,i≠j→∀w∈Ê.dq,∀z∈Ê.dq,∀d∈Ê.Č i,Ì d (Ê.base i w)≠Ì d (Ê.base j z)):k9 (Ż Ê):=by
 intro e he f hf _;rcases(e9 Ê e).mp he with⟨x,hx,rfl⟩|⟨i,w,hw,rfl⟩
 ·rcases(e9 Ê f).mp hf with⟨y,_,rfl⟩|⟨j,z,hz,rfl⟩;·exact o6 Ê x y
  ·exact e8 Ê x j z (fe x hx j z hz)
 ·rcases(e9 Ê f).mp hf with⟨y,hy,rfl⟩|⟨j,z,hz,rfl⟩;·simpa[Cs]using e8 Ê y i w (fe y hy i w hw)
  ·by_cases nI:i=j;·subst j;exact pf Ê i (cv i) (o_ i) (wF i) (kX i) (os i) w z
   ·exact mM Ê i j w z (zV i j nI w hw z hz) (zV j i (fun h=>nI h.symm) z hz w hw)
end Construction
namespace Construction
variable{k F G:Type*}[ē k][ē F]
variable[cj:Ö k][ī:É k][É F][É G]
theorem pU(aL:ĵ 3 (À k-1))(d:Õ k)(hd:d=none∨d=some 0)(p q:Ë k):Ì d (Μ p)=Ì d (Μ q)↔Ì d p=Ì d q:=let _:=ī;by
 rcases hd with rfl|rfl;·change p.1^3=q.1^3↔p.1=q.1;exact(oG aL).injective.eq_iff
 ·simp only[y8,Μ]
theorem cU(σ:k→+*F)(M:Ð F)(b:Ë F)(aL:ĵ 3 (À k-1))(d:Õ k)(hd:d=none∨d=some 0)(p q:Ë k):Ì (ö σ M d) (ý σ M b p)=Ì (ö σ M d) (ý σ M b q)↔Ì d (Μ p)=Ì d (Μ q):=(d7 σ M b d p q).trans (pU aL d hd p q).symm
theorem aH(σ:k→+*F)(M:Ð F)(b:Ë F)(aL:ĵ 3 (À k-1))(d:Õ k)(hd:d=none∨d=some 0)(Ģ:Æ F)(bZ:Ģ.1=ö σ M d)(p q:Ë k)(hp:Å (ý σ M b p) Ģ)(hq:Å (ý σ M b q) Ģ):Å (Μ p) (į d (Μ q)):=by have BY:Ì Ģ.1 (ý σ M b p)=Ì Ģ.1 (ý σ M b q):=hp.trans hq.symm;rw[bZ]at BY;exact(cU σ M b aL d hd p q).1 BY
theorem fH(σ:k→+*F)(M:Ð F)(b:Ë F)(Ģ:Æ F)(a7:∀d:Õ k,Ģ.1≠ö σ M d)(p q:Ë k)(hp:Å (ý σ M b p) Ģ)(hq:Å (ý σ M b q) Ģ):p=q:=let _:=cj;by let d:=(l1 p q).1;have ņ:Ì d p=Ì d q:=(cD p q).trans (ϸ p q).symm;have FH:=(d7 σ M b d p q).2 ņ;have bZ:Ì Ģ.1 (ý σ M b p)=Ì Ģ.1 (ý σ M b q):=hp.trans hq.symm;apply ft σ M b;exact ϛ (a7 d) bZ FH
theorem bN(σ:k→+*F)(M:Ð F)(b:Ë F)(Ģ:Æ F)(a7:Ģ.1∉ß σ M∪ā σ M)(p q:Ë k)(hp:Å (ý σ M b p) Ģ)(hq:Å (ý σ M b q) Ģ):p=q:=by apply fH σ M b Ģ ?_ p q hp hq;intro d hd;apply a7;rw[hd];exact eR σ M d
def Ï(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(Y:Á (Ë k))(X:Á (Ë F)):Ü k F G where Č i:=ß σ (M i);bG i:=eD σ (M i);base i:=ý σ (M i) (b i);transform:=Μ;dq:=Y;b8:=X
variable[Ö F]
variable[Ö G]
theorem qR(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(Y:Á (Ë k))(X:Á (Ë F))(aL:ĵ 3 (À k-1))(fe:∀x∈X,∀i,∀w∈Y,∀d∈ß σ (M i),Ì d x≠Ì d (ý σ (M i) (b i) w))(zV:∀i j:G,i≠j→∀w∈Y,∀z∈Y,∀d∈ß σ (M i),Ì d (ý σ (M i) (b i) w)≠Ì d (ý σ (M j) (b j) z)):k9 (Ż (Ï σ M b Y X)):=by exact ja (Ï σ M b Y X) (fun i=>ö σ (M i)) (fun i=>ő σ (M i)) (fun i=>rH σ (M i)) (fun i=>gK σ (M i)) (fun i d hd p q BY=>(cU σ (M i) (b i) aL d hd p q).2 BY) fe zV
end Construction
namespace Construction
variable(k:Type*)[ē k][Ö k][É k]
def ax:Á (Á (Ë k)):=Û.image fun dz:â k×k=>ţ dz.1.val dz.2
theorem tY:(ax k).card≤À k^2:=by
 calc(ax k).card≤(Û:Á (â k×k)).card:=aA
 _=À (â k)*À k:=by rw[Ğ,au]
 _≤À k*À k:=eA _ (Fintype.card_subtype_le (fun d:k=>d≠0))
 _=À k^2:=(gE _).symm
theorem Ar:(ax k).card≤3*À k^3:=by
 have hq:1≤À k:=di ŕ;have D4:À k^2≤À k^3:=by rw[C9 (À k) 2];simpa only[w']using(cf (À k^2) hq)
 exact(tY k).trans (D4.trans (by omega))
variable{k}
@[simp]theorem rE{S:Á (Ë k)}:S∈ax k↔∃d:â k,∃z:k,ţ d.val z=S:=by simp only[ax,Ø,Ý,Ϯ,Prod.exists]
theorem kx(d:â k)(z:k):ţ d.val z∈ax k:=Ø.mpr ⟨(d,z),Ý _,rfl⟩
theorem w0{S:Á (Ë k)}(hS:S∈ax k):S.card=À k:=by obtain⟨d,z,rfl⟩:=rE.mp hS;exact x_ d.val z d.property
theorem tX{S:Á (Ë k)}(hS:S∈ax k):S.card≤3*À k:=by rw[w0 hS];omega
variable(k)in theorem Bg:à.ct (ax k) 3:=by intro S hS Ģ _;obtain⟨d,z,rfl⟩:=rE.mp hS;exact mb d.val z d.property Ģ
theorem f'(ġ:3<À k){S:Á (Ë k)}(hS:S∈ax k)(Ģ:Æ k):S≠Ñ Ģ:=by obtain⟨d,z,rfl⟩:=rE.mp hS;exact vZ d.val z d.property ġ Ģ
def υ(d:â k)(z:k):à.ł (ax k) 3:=⟨{⟨ţ d.val z,kx d z⟩},by simp⟩
@[simp]theorem Gf(d:â k)(z:k):(υ d z).val={⟨ţ d.val z,kx d z⟩}:=rfl
@[simp]theorem it(ignore:Á (Á (Ë k)))(d:â k)(z:k)(x:Ë k):x∈à.aS ignore (υ d z)↔ţ d.val z∉ignore∧x∈ţ d.val z:=by simp[à.iu,υ]
@[simp]theorem gA(d:â k)(z:k):à.aS ∅ (υ d z)=ţ d.val z:=by ext x;simp only[it,AP,yU,Ϯ]
theorem uS(d:â k)(z:k)(ġ:3<À k)(Ģ:Æ k):¬∃S∈(υ d z).val,S.val=Ñ Ģ:=by rintro⟨S,_,dc⟩;exact f' ġ S.property Ģ dc
theorem my{n:ℕ}(ω:õ n→à.ł (ax k) 3)(ġ:3<À k){S:Á (Ë k)}(hS:S∈à.cC ω)(Ģ:Æ k):S≠Ñ Ģ:=by obtain⟨i,T,_,rfl⟩:=à.n_.mp hS;exact f' ġ T.property Ģ
@[simp]theorem ER{n:ℕ}(d:õ n→â k)(z:õ n→k)(S:Á (Ë k)):S∈à.cC (fun i=>υ (d i) (z i))↔∃i,ţ (d i).val (z i)=S:=by simp[à.n_,υ]
@[simp]theorem EE{n:ℕ}(ignore:Á (Á (Ë k)))(d:õ n→â k)(z:õ n→k)(x:Ë k):x∈à.Ĕ ignore (fun i=>υ (d i) (z i))↔∀i,ţ (d i).val (z i)∉ignore→x∉ţ (d i).val (z i):=by simp only[à.aU,it,not_and]
end Construction
section
open scoped Classical
namespace Construction
variable{k:Type*}[ē k][Ö k][É k]
theorem u7(k:Type*)[ē k][Ö k][É k]:À (â k)=À k-1:=by change À {d:k//¬d=0}=_;rw[Ez,Fp]
def jl(d:â k):Ã (à.ł (ax k) 3):=(Ã.uniform k).map (υ d)
theorem gC(aL:ĵ 3 (À k-1))(d:â k)(x:Ë k):(jl d).é (fun a=>x∈à.aS ∅ a)=1/(À k:ℝ):=by rw[jl,Ã.i6];simp only[gA];rw[Ã.cg];have cY:@dX _ (fun z=>x∈ţ d.val z) (fun z=>Ŵ (x∈ţ d.val z)) Û=Û.filter (fun z=>x∈ţ d.val z):=Φ _ _ _;rw[cY,uT aL];simp
theorem mP(aL:ĵ 3 (À k-1))(d:â k)(x:Ë k):(jl d).é (fun a=>x∈à.aS ∅ a)≤(3:ℝ)/À k:=by rw[gC aL];exact Ę (by norm_num) (by positivity)
theorem ma(ġ:3<À k)(d:â k)(l:Æ k):(jl d).é (fun a=>∃S∈a.val,S.val=Ñ l)=0:=by
 rw[jl,Ã.i6];have rK:(fun z:k=>∃S∈(υ d z).val,S.val=Ñ l)=(fun _:k=>DP):=by funext z;exact w8 (iff_false_intro (uS d z ġ l))
 rw[rK,Ã.DT]
def de(i:õ (À (â k))):â k:=(ă (â k)).symm i
def iK(i:õ (À (â k))):Ã (à.ł (ax k) 3):=jl (de i)
def ot(k:Type*)[ē k][Ö k]:ℝ:=(1-1/(À k:ℝ))^(À k-1)
theorem rN(aL:ĵ 3 (À k-1))(x:Ë k):(Ã.pi (iK (k:=k))).é (fun a=>x∈à.Ĕ ∅ a)=ot k:=by simp only[à.aU];rw[Ã.zQ (iK (k:=k)) (fun _ a=>x∉à.aS ∅ a)];simp_rw[Ã.e6];simp only[iK,gC aL];simp only[v',Ğ,Ŗ,u7,ot]
def yC(aL:ĵ 3 (À k-1))(ġ:3<À k)(δ:ℝ)(ho:δ≤ot k):à.ķ k 3 δ where
 ò:=ax k;AR:=Ar k;CB:=by intro S hS;exact tX hS
 Fs:=Bg k;fW:=À (â k);jq:=iK;j7:=by rw[u7];omega
 DU:=fun i x=>mP aL (de i) x;a5:=ot k;lP:=ho;i1:=rN aL;Fv:=by intro l;have q0:∀i:õ (À (â k)),(iK i).é (fun a=>∃S∈a.val,S.val=Ñ l)=0:=fun i=>ma ġ (de i) l;simp only[q0,Finset.sum_const_zero];positivity
def zx(aL:ĵ 3 (À k-1))(ġ:3<À k):à.ķ k 3 (1/4:ℝ):=yC aL ġ (1/4) (à.f1 (À k) (by omega))
def wL(k:Type*)[ē k][Ö k][É k]:Ã (Ú k):=Ã.pi (fun _:â k=>Ã.uniform k)
def q6:Ú k≃(õ (À (â k))→k)where
 toFun a i:=a (de i);invFun b d:=b ((ă (â k)) d);left_inv a:=by funext d;simp only[de,aM]
 right_inv b:=by funext i;simp only[de,yS]
def a8(a:Ú k):õ (À (â k))→à.ł (ax k) 3:=fun i=>υ (de i) (a (de i))
theorem zt:(wL k).map a8=Ã.pi (iK (k:=k)):=by
 let f:(õ (À (â k))→k)→(õ (À (â k))→à.ł (ax k) 3):=fun a i=>υ (de i) (a i);have FV:a8 (k:=k)=f∘q6:=rfl;rw[FV,←Ã.map_map];have D5:(wL k).map q6=Ã.pi (fun _:õ (À (â k))=>Ã.uniform k):=by rw[wL,Ã.cV,Ã.cW,Ã.cV]
 rw[D5];exact Ã.map_pi (fun _=>Ã.uniform k) (fun i=>υ (de i))
theorem ou(aL:ĵ 3 (À k-1))(a:Ú k):à.Ĕ ∅ (a8 a)=Α a:=by
 rw[nO aL];ext x;have cu:x∈Û\iP a↔∀d:â k,x∉ţ d.val (a d):=by simp[iP]
 rw[cu,à.aU];simp only[a8,gA];constructor;·intro h d;simpa only[de,aM]using h ((ă (â k)) d)
 ·intro h i;exact h (de i)
end Construction
end
namespace Construction
variable{F:Type*}[ē F][Ö F][É F]
theorem il(X B:Á (Ë F))(L:Á (Æ F))(p:Ç F)(Ģ:Æ F)(Ū:∀x∈X,x∈B∨∃l∈L,Å x l)(l4:Â p (some Ģ))(bZ:Ģ∉L):(X∩Ñ Ģ).card≤1+(L\û p).card+B.card:=by
 have Hz:∀x∈X\B,∃l∈L,Å x l:=by
  intro x hx;rcases Ū x (Ą.mp hx).1 with QH|OJ;·exact((Ą.mp hx).2 QH).elim
  ·exact OJ
 have Ţ:=el (X\B) L p Ģ Hz l4 bZ;have bA:X∩Ñ Ģ⊆((X\B)∩Ñ Ģ)∪B:=by
  intro x hx;by_cases QH:x∈B;·exact bM _ QH
  ·exact fy _ (Þ.mpr ⟨Ą.mpr ⟨(Þ.mp hx).1,QH⟩,(Þ.mp hx).2⟩)
 calc(X∩Ñ Ģ).card≤(((X\B)∩Ñ Ģ)∪B).card:=ã bA
 _≤((X\B)∩Ñ Ģ).card+B.card:=Χ _ _
 _≤1+(L\û p).card+B.card:=gV Ţ _
theorem kj(Y B:Á (Ë F))(L:Á (Æ F))(Į:200<19*À F)(ca:∀Ģ:Æ F,À F≤8*(Y∩Ñ Ģ).card)(Ū:∀y∈Y,y∈B∨∃Ģ∈L,Å y Ģ)(ϫ:2*L.card+B.card≤2*À F)(Dd:∃p:Ç F,99*À F≤100*(L∩û p).card):∃d:Õ F,L=û (ä d)∧B=∅:=by
 obtain⟨p,hp⟩:=Dd;have CY:L.card≤À F:=by omega
 have QY:=gh L (û p);have ac:û p⊆L:=by intro Ģ bZ;by_contra JO;have l4:Â p (some Ģ):=(Ű _ _).mp bZ;have ŭ:=il Y B L p Ģ Ū l4 JO;have Ea:=ca Ģ;omega
 cases p with
 |inl p=>have ġ:=ã ac;rw[dU]at ġ;omega
 |inr d=>
  have dr:û (ä d)=L:=Finset.eq_of_subset_of_card_le ac (by simpa using CY);have hL:L.card=À F:=by rw[←dr,c2]
  have hB:B.card=0:=by omega
  exact⟨d,dr.symm,AQ.mp hB⟩
theorem lY(Y B:Á (Ë F))(L:Á (Æ F))(Ū:∀y∈Y,y∈B∨∃Ģ∈L,Å y Ģ):Y\L.biUnion Ñ⊆B:=by
 intro y hy;rcases Ū y (Ą.mp hy).1 with TQ|⟨Ģ,bZ,D0⟩;·exact TQ
 ·exact((Ą.mp hy).2 (Ď.mpr ⟨Ģ,bZ,(Ė _ _).mpr D0⟩)).elim
def Ε(Y:Á (Ë F)):Prop:=∀(B:Á (Ë F))(L:Á (Æ F)),(∀y∈Y,y∈B∨∃Ģ∈L,Å y Ģ)→2*L.card+B.card≤2*À F→∃d:Õ F,L=û (ä d)∧B=∅
theorem l6(Y:Á (Ë F))(Į:200<19*À F)(ca:∀Ģ:Æ F,À F≤8*(Y∩Ñ Ģ).card)(Dd:∀(B:Á (Ë F))(L:Á (Æ F)),(∀y∈Y,y∈B∨∃Ģ∈L,Å y Ģ)→2*L.card+B.card≤2*À F→∃p:Ç F,99*À F≤100*(L∩û p).card):Ε Y:=by intro B L Ū ϫ;exact kj Y B L Į ca Ū ϫ (Dd B L Ū ϫ)
theorem Ε.lc{Y:Á (Ë F)}(hY:Ε Y)(B:Á (Ë F))(L:Á (Æ F))(Ū:∀y∈Y,y∈B∨∃Ģ∈L,Å y Ģ):2*À F≤2*L.card+B.card:=by
 by_cases ϫ:2*L.card+B.card≤2*À F
 ·obtain⟨d,hL,hB⟩:=hY B L Ū ϫ;have ġ:L.card=À F:=by rw[hL,c2]
  have zq:B.card=0:=by rw[hB,bg]
  omega
 ·omega
theorem Ε.kV{Y:Á (Ë F)}(hY:Ε Y)(L:Á (Æ F))(ġ:L.card≤À F){Ģ m:Æ F}(bZ:Ģ∈L)(hm:m∈L)(zm:Ģ.1≠m.1):¬(∀y∈Y,∃l∈L,Å y l):=by
 intro Ū;have Ni:∀y∈Y,y∈(∅:Á (Ë F))∨∃l∈L,Å y l:=by intro y hy;exact bn (Ū y hy)
 have ϫ:2*L.card+(∅:Á (Ë F)).card≤2*À F:=by simpa only[bg,Qz]using cf 2 ġ
 obtain⟨d,hL,_⟩:=hY ∅ L Ni ϫ;rw[hL]at bZ hm;have J5:d=Ģ.1:=(Ű (ä d) Ģ).mp bZ;have UL:d=m.1:=(Ű (ä d) m).mp hm;exact zm (J5.symm.trans UL)
end Construction
namespace Construction
variable{k:Type*}[ē k][Ö k][É k]
def t5(a:Ú k):Prop:=ù a∧(∀Ģ:Æ k,À k≤8*(Α a∩Ñ Ģ).card)∧Ε (Α a)
theorem lB(aL:ĵ 3 (À k-1))(ġ:3<À k)(a:Ú k)(Ģ:Æ k):à.Ĕ {Ñ Ģ} (a8 a)=Α a:=by
 have fc:Ñ Ģ∉à.cC (a8 a):=by intro o_;exact my (a8 a) ġ o_ Ģ rfl
 calc _=à.Ĕ ∅ (a8 a):=à.b4 fc
 _=Α a:=ou aL a
theorem lA(aL:ĵ 3 (À k-1))(ġ:3<À k)(a:Ú k)(jR:à.as (1/4) (1/100) (a8 a))(Ģ:Æ k):À k≤8*(Α a∩Ñ Ģ).card:=by
 have h:=jR.1 Ģ;rw[lB aL ġ a Ģ]at h;have fb:(À k:ℝ)≤8*((Α a∩Ñ Ģ).card:ℝ):=by linarith
 exact_mod_cast fb
theorem l5(aL:ĵ 3 (À k-1))(a:Ú k)(jR:à.as (1/4) (1/100) (a8 a))(B:Á (Ë k))(L:Á (Æ k))(Ū:∀y∈Α a,y∈B∨∃Ģ∈L,Å y Ģ)(ϫ:2*L.card+B.card≤2*À k):∃p:Ç k,99*À k≤100*(L∩û p).card:=by
 have hL:L.card≤À k:=by omega
 have hB:B.card≤2*À k:=by omega
 have Gx:(à.Ĕ ∅ (a8 a)\L.biUnion Ñ).card≤2*À k:=by rw[ou aL a];exact(ã (lY (Α a) B L Ū)).trans hB
 obtain⟨p,hp⟩:=jR.2 L hL Gx;have dr:à.ï L p=L∩û p:=by ext Ģ;simp only[à.fR,Þ,Ű]
 rw[dr]at hp;refine⟨p,?_⟩;have fb:(99:ℝ)*À k≤100*((L∩û p).card:ℝ):=by linarith
 exact_mod_cast fb
theorem zs(aL:ĵ 3 (À k-1))(ġ:3<À k)(Į:200<19*À k)(a:Ú k)(CS:ù a)(jR:à.as (1/4) (1/100) (a8 a)):t5 a:=by have ca:=lA aL ġ a jR;refine⟨CS,ca,?_⟩;exact l6 (Α a) Į ca (l5 aL a jR)
end Construction
section
open scoped Classical
namespace Construction
variable{k F:Type*}[ē k][ē F][Ö k][Ö F][É k][É F]
theorem kA(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(K:ℕ)(b:Ų σ K)(Ĳ:Ó σ→õ K)(x:Ë F)(hx:x∈Ν σ u v Ľ a K b Ĳ)(i:Ó σ)(w:Ë k)(hw:w∈ĕ a)(d:Õ F)(hd:d∈ß σ (á σ u v Ľ i)):Ì d x≠Ì d (ý σ (á σ u v Ľ i) (b i (Ĳ i)) w):=by
 intro BY;let Ģ:=į d (ý σ (á σ u v Ľ i) (b i (Ĳ i)) w);have bZ:Ģ∈cH σ u v Ľ a K b Ĳ:=by apply(gp σ u v Ľ a K b Ĳ Ģ).mpr;refine⟨i,?_⟩;apply(af σ (á σ u v Ľ i) (b i (Ĳ i)) a Ģ).mpr;exact⟨hd,w,hw,rfl⟩
 exact(er σ u v Ľ a K b Ĳ x).mp hx Ģ bZ BY
theorem š.xq{G:Type*}[Ö G][É G](σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(ol:š σ M b a)(i j:G)(nI:i≠j)(w:Ë k)(hw:w∈ĕ a)(z:Ë k)(d:Õ F)(hd:d∈ß σ (M i)):Ì d (ý σ (M i) (b i) w)≠Ì d (ý σ (M j) (b j) z):=by have hz:ý σ (M j) (b j) z∈Ο σ (M j) (b j):=(bF σ (M j) (b j) _).mpr ⟨z,rfl⟩;have KV:ý σ (M i) (b i) w∈(ĕ a).image (ý σ (M i) (b i)):=Ø.mpr ⟨w,hw,rfl⟩;exact(ol j i (Ne.symm nI) _ hz _ KV d hd).symm
def cs(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(K:ℕ)(b:Ų σ K)(Ĳ:Ó σ→õ K):Ü k F (Ó σ):=Ï σ (á σ u v Ľ) (fun i=>b i (Ĳ i)) (ĕ a) (Ν σ u v Ľ a K b Ĳ)
theorem kB(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(K:ℕ)(b:Ų σ K)(Ĳ:Ó σ→õ K)(aL:ĵ 3 (À k-1))(ol:š σ (á σ u v Ľ) (fun i=>b i (Ĳ i)) a):k9 (Ż (cs σ u v Ľ a K b Ĳ)):=by
 apply qR σ (á σ u v Ľ) (fun i=>b i (Ĳ i)) (ĕ a) (Ν σ u v Ľ a K b Ĳ) aL;·intro x hx i w hw d hd;exact kA σ u v Ľ a K b Ĳ x hx i w hw d hd
 ·intro i j nI w hw z _ d hd;exact š.xq σ (á σ u v Ľ) (fun i=>b i (Ĳ i)) a ol i j nI w hw z d hd
theorem ji(σ:k→+*F)(u v:k)(Ľ:u≠v)(a:Ú k)(K:ℕ)(b:Ų σ K)(Ĳ:Ó σ→õ K):fT (À F+1) (Ż (cs σ u v Ľ a K b Ĳ)):=tz (cs σ u v Ľ a K b Ĳ)
end Construction
end
namespace Construction
variable{G P:Type*}
theorem vX(I:Á G)(W:G→Á P)(n:ℕ)(hW:∀i∈I,n≤(W i).card):∃S:G→Á P,(∀i∈I,S i⊆W i∧(S i).card=n)∧(∀i∉I,S i=∅):=by
 classical
  have H'(i:G)(hi:i∈I):∃T:Á P,T⊆W i∧T.card=n:=sg (hW i hi);let S:G→Á P:=fun i=>if hi:i∈I then Classical.choose (H' i hi)else∅;refine⟨S,?_,?_⟩;·intro i hi;simpa only[S,Ok hi]using ı (H' i hi)
  ·intro i hi;simp only[S,dif_neg hi]
theorem yF(I:Á G)(W:G→Á P)(hW:∀i∈I,5≤(W i).card):∃S:G→Á P,(∀i∈I,S i⊆W i∧(S i).card=5)∧(∀i∉I,S i=∅):=vX I W 5 hW
variable[É G][eX:É P]
def ζ(I:Á G)(S:G→Á P):Á (G×P):=I.biUnion (fun i=>(S i).image (fun w=>(i,w)))
@[simp]theorem a2{I:Á G}{S:G→Á P}{x:G×P}:x∈ζ I S↔x.1∈I∧x.2∈S x.1:=by rcases x with⟨i,w⟩;simp[ζ]
theorem rf(I:Á G)(S:G→Á P):(ζ I S).card=∑i∈I,(S i).card:=by
 have IB:(I:VW G).PairwiseDisjoint (fun i=>(S i).image (fun w=>(i,w))):=by intro i hi j hj nI;apply ų.mpr;intro x hx hy;obtain⟨w,_,hx⟩:=Ø.mp hx;obtain⟨z,_,hy⟩:=Ø.mp hy;exact nI ((ô Ϧ hx).trans (ô Ϧ hy).symm)
 calc(ζ I S).card=∑i∈I,((S i).image (fun w=>(i,w))).card:=H0 IB
 _=∑i∈I,(S i).card:=by apply ç rfl;intro i hi;exact Đ _ (fun w z TS=>ô dK TS)
theorem xT(I:Á G)(S:G→Á P)(n:ℕ)(hS:∀i∈I,(S i).card=n):(ζ I S).card=n*I.card:=by
 calc(ζ I S).card=∑i∈I,(S i).card:=rf I S
 _=I.card*n:=rm hS
 _=n*I.card:=jG _ _
theorem j4(E:Á (G×P))(hE:∀(i:G)(w z:P),(i,w)∈E→(i,z)∈E→w=z):E.card=(E.image Ϧ).card:=let _:=eX;by symm;apply ua;intro x hx y hy uC;rcases x with⟨i,w⟩;rcases y with⟨j,z⟩;change i=j at uC;subst j;exact ô (fun p:P=>(i,p)) (hE i w z hx hy)
theorem oL(I:Á G)(S:G→Á P)(E:Á (G×P))(i:G)(hE:E⊆ζ I S)(Ec:∀x∈E,x.1=i):E.card≤(S i).card:=by
 apply ŀ dK;·intro x hx;change x.2∈S i;have hs:x.2∈S x.1:=(a2.mp (hE hx)).2;rw[Ec x hx]at hs;exact hs
 ·intro x hx y hy uC;exact Prod.ext ((Ec x hx).trans (Ec y hy).symm) uC
theorem fl(I:Á G)(S:G→Á P)(E:Á (G×P))(i:G)(hE:E⊆ζ I S)(Ec:∀x∈E,x.1=i)(hS:(S i).card≤5):E.card≤5:=(oL I S E i hE Ec).trans hS
end Construction
namespace Construction
variable{k F G:Type*}[et:ē k][ē F]
variable[ī:É k][É F][ξ:É G]
variable[ĉ:Ö F][sG:Ö G]
def i9(Ê:Ü k F G)(p:Ë F)(Ģ:Æ F):Á G:=by classical exact Û.filter (fun i=>∃w∈Ê.dq,Å (Ê.base i w) Ģ∧φ p (Ê.base i w)∈Ê.Č i)
@[simp]theorem r7(Ê:Ü k F G)(p:Ë F)(Ģ:Æ F)(i:G):i∈i9 Ê p Ģ↔∃w∈Ê.dq,Å (Ê.base i w) Ģ∧φ p (Ê.base i w)∈Ê.Č i:=let _:=et;let _:=ī;let _:=ξ;let _:=ĉ;by classical simp only[i9,Ä,Ý,Ϯ]
def jm(Ê:Ü k F G)(p:Ë F):Prop:=∀Ģ:Æ F,¬Å p Ģ→(i9 Ê p Ģ).card≤5
theorem aE(Ê:Ü k F G)(i:G)(p:Ë F)(w:Ë k)(Ģ:Æ F)(r_:p≠Ê.base i w)(hp:Å p Ģ)(hw:Å (Ê.base i w) Ģ)(hd:Ģ.1∈Ê.Č i):φ p (Ê.base i w)∈Ê.Č i:=let _:=et;let _:=ī;let _:=ξ;let _:=ĉ;let _:=sG;by have f6:=ô Ϧ (dQ r_ hp hw);change Ģ.1=φ p (Ê.base i w)at f6;rw[←f6];exact hd
theorem aX(Ê:Ü k F G)(p:Ë F)(i:G)(w:Ë k)(r_:p≠Ê.base i w)(AL:φ p (Ê.base i w)∈Ê.Č i)(Ģ:Æ F)(hp:Å p Ģ):Ś Ê Ģ∉þ Ê i w:=let _:=sG;by intro R5;obtain⟨Ho,hw⟩:=(ć Ê i w Ģ).mp R5;have f6:=ô Ϧ (dQ r_ hp hw);change Ģ.1=φ p (Ê.base i w)at f6;apply Ho;rw[f6];exact AL
open scoped Classical
theorem mz(Ê:Ü k F G)(p:Ë F)(I:Á G)(lines:G→Æ F)(S:G→Á (Ë k))(bk:∀i,č (Ê.base i))(s2:∀i∈I,S i⊆Ê.dq)(a7:∀i∈I,∀w∈S i,p≠Ê.base i w)(wB:∀i∈I,Å p (lines i))(zn:∀i∈I,(lines i).1∈Ê.Č i)(tE:∀i∈I,∀w∈S i,Å (Ê.base i w) (lines i))(cE:∀i,(S i).card≤5)(x7:jm Ê p)(v:ŧ (k:=k) Ê.Č):((ζ I S).filter (fun x:G×Ë k=>v∈þ Ê x.1 x.2)).card≤5:=by
 classical
  cases v with
  |inl Ģ=>
   change((ζ I S).filter (fun x:G×Ë k=>Ś Ê Ģ∈þ Ê x.1 x.2)).card≤5;let E:=(ζ I S).filter (fun x:G×Ë k=>Ś Ê Ģ∈þ Ê x.1 x.2);change E.card≤5;by_cases hp:Å p Ģ
   ·have rL:E=∅:=by apply nK.mpr;intro x hx;obtain⟨Ru,Js⟩:=Ä.mp hx;obtain⟨hi,hw⟩:=a2.mp Ru;have AL:=aE Ê x.1 p x.2 (lines x.1) (a7 x.1 hi x.2 hw) (wB x.1 hi) (tE x.1 hi x.2 hw) (zn x.1 hi);exact aX Ê p x.1 x.2 (a7 x.1 hi x.2 hw) AL Ģ hp Js
    simp only[rL,bg,Bt]
   ·have CT:∀(i:G)(w z:Ë k),(i,w)∈E→(i,z)∈E→w=z:=by
     intro i w z hw hz;obtain⟨TT,OM⟩:=Ä.mp hw;obtain⟨TL,OA⟩:=Ä.mp hz;obtain⟨hi,OK⟩:=a2.mp TT;have Ow:=(a2.mp TL).2;have r_:Ģ≠lines i:=by intro dr;apply hp;rw[dr];exact wB i hi
     apply bk i;exact Ļ r_ ((ć Ê i w Ģ).mp OM).2 (tE i hi w OK) ((ć Ê i z Ģ).mp OA).2 (tE i hi z Ow)
    have Lf:E.image Ϧ⊆i9 Ê p Ģ:=by intro i hi;obtain⟨x,hx,rfl⟩:=Ø.mp hi;obtain⟨Ru,Js⟩:=Ä.mp hx;obtain⟨hi,hw⟩:=a2.mp Ru;apply(r7 Ê p Ģ x.1).mpr;refine⟨x.2,s2 x.1 hi hw,((ć Ê x.1 x.2 Ģ).mp Js).2,?_⟩;exact aE Ê x.1 p x.2 (lines x.1) (a7 x.1 hi x.2 hw) (wB x.1 hi) (tE x.1 hi x.2 hw) (zn x.1 hi)
    calc E.card=(E.image Ϧ).card:=j4 E CT
    _≤(i9 Ê p Ģ).card:=ã Lf
    _≤5:=x7 Ģ hp
  |inr label=>
   rcases label with⟨i,d,c⟩;change((ζ I S).filter (fun x:G×Ë k=>b5 Ê i d c∈þ Ê x.1 x.2)).card≤5;apply fl I S _ i;·exact ĭ _ _
   ·intro x hx;by_contra L9;exact aB Ê i x.1 (Ne.symm L9) x.2 d c (Ä.mp hx).2
   ·exact cE i
end Construction
section
open scoped Classical
namespace Construction
variable{k F:Type*}[ē k][ē F][Ö k][Ö F]
variable[É k][É F]{K:ℕ}
theorem pZ(σ:k→+*F)(u v:k)(Ľ:u≠v)(ì:Ó σ→õ K→Ë F)(Ĳ:Ó σ→õ K)(Y:Á (Ë k))(X:Á (Ë F))(x7:w7 (dd σ u v Ľ) (ĺ σ u v Ľ) ì)(p:Ë F):jm (Ï σ (á σ u v Ľ) (fun i=>ì i (Ĳ i)) Y X) p:=by
 classical
  let Ê:=Ï σ (á σ u v Ľ) (fun i=>ì i (Ĳ i)) Y X;intro Ģ hp;apply(ã ?_).trans (x7 p Ģ hp);intro i hi;obtain⟨w,hw,sI,f6⟩:=(r7 Ê p Ģ i).mp hi;apply Ä.mpr;refine⟨Ý _,Ĳ i,?_⟩;refine⟨(á σ u v Ľ i).apply (km σ w),?_,φ p (Ê.base i w),f6,sI,?_⟩;·exact Ø.mpr ⟨w,Ý _,rfl⟩
  ·exact ϸ p (Ê.base i w)
end Construction
end
namespace Construction
variable{k F G:Type*}[et:ē k][ag:ē F]
variable[ī:É k][É F][ξ:É G]
def ap(Ê:Ü k F G)(C:Á (ŧ (k:=k) Ê.Č)):Á (Æ F):=C.toLeft
@[simp]theorem u9(Ê:Ü k F G)(C:Á (ŧ (k:=let _:=et;let _:=ag;let _:=ī;let _:=ξ;k) Ê.Č))(Ģ:Æ F):Ģ∈ap Ê C↔Ś Ê Ģ∈C:=Finset.mem_toLeft
theorem vG(Ê:Ü k F G):č (Ś Ê):=let _:=et;let _:=ag;let _:=ī;let _:=ξ;by intro l m Cq;exact rk Cq
theorem py(Ê:Ü k F G)(C:Á (ŧ (k:=let _:=et;let _:=ag;let _:=ī;let _:=ξ;k) Ê.Č)):(ap Ê C).card≤C.card:=Finset.card_toLeft_le
variable[Ö F]
def ú(Ê:Ü k F G)(B:Á (Æ F))(p:Ç F):Á (ŧ (k:=k) Ê.Č):=(û p\B).image (Ś Ê)
theorem uW(Ê:Ü k F G)(B:Á (Æ F))(p:Ç F):(ú Ê B p).card=(û p\B).card:=Đ _ (vG Ê)
theorem jX(Ê:Ü k F G)(C:Á (ŧ (k:=k) Ê.Č))(p:Ç F):(ap Ê C\û p).card+(ap Ê C∩û p).card≤C.card:=by rw[gh];exact py Ê C
variable[Ö G]
theorem e7(Ê:Ü k F G)(C:Á (ŧ (k:=k) Ê.Č))(hC:g2 (Ż Ê) C):∀x∈Ê.b8,∃Ģ∈ap Ê C,Å x Ģ:=by intro x hx;have he:dO Ê x∈Ż Ê:=(e9 Ê _).2 (bz ⟨x,hx,rfl⟩);obtain⟨v,KX,Hm⟩:=hC (dO Ê x) he;obtain⟨d,_,rfl⟩:=Ø.mp Hm;exact⟨į d x,(u9 Ê C _).2 KX,fw d x⟩
theorem g8(Ê:Ü k F G)(C:Á (ŧ (k:=k) Ê.Č))(hC:g2 (Ż Ê) C)(p:Ç F)(Ģ:Æ F)(l4:Â p (some Ģ))(D':1+(ap Ê C\û p).card<(Ê.b8∩Ñ Ģ).card):Ś Ê Ģ∈C:=by apply(u9 Ê C Ģ).1;exact qU Ê.b8 (ap Ê C) p Ģ (e7 Ê C hC) l4 D'
theorem nt(Ê:Ü k F G)(C:Á (ŧ (k:=k) Ê.Č))(hC:g2 (Ż Ê) C)(B:Á (Æ F))(p:Ç F)(D':∀Ģ∈û p,Ģ∉B→1+(ap Ê C\û p).card<(Ê.b8∩Ñ Ģ).card):ú Ê B p⊆C:=by intro v hv;obtain⟨Ģ,bZ,rfl⟩:=Ø.mp hv;obtain⟨l4,fc⟩:=Ą.mp bZ;exact g8 Ê C hC p Ģ ((Ű _ _).1 l4) (D' Ģ l4 fc)
end Construction
namespace Construction
variable{k F G:Type*}[ē k][ē F]
variable[É k][É F][É G][Ö F]
def c4(Ê:Ü k F G)(i:G)(v:ŧ (k:=k) Ê.Č):Prop:=∃w∈Ê.dq,v∈þ Ê i w
def cI(Ê:Ü k F G)(sV:G→Á (Õ F))(i:G):ŧ (k:=k) Ê.Č→Prop|ó Ģ=>Ģ.1∈sV i|ä tag=>tag.1=i
def b9(Ê:Ü k F G)(sV:G→Á (Õ F))(C:Á (ŧ (k:=k) Ê.Č))(i:G):Á (ŧ (k:=k) Ê.Č):=by classical exact C.filter fun v=>cI Ê sV i v∧c4 Ê i v
def b7(Ê:Ü k F G)(sV:G→Á (Õ F))(C:Á (ŧ (k:=k) Ê.Č))(i:G):Á (ŧ (k:=k) Ê.Č):=by classical exact C.filter fun v=>¬cI Ê sV i v∧c4 Ê i v
@[simp]theorem u_(Ê:Ü k F G)(sV:G→Á (Õ F))(C:Á (ŧ Ê.Č))(i:G)(v:ŧ Ê.Č):v∈b9 Ê sV C i↔v∈C∧cI Ê sV i v∧c4 Ê i v:=by classical simp[b9]
@[simp]theorem A2(Ê:Ü k F G)(sV:G→Á (Õ F))(C:Á (ŧ Ê.Č))(i:G)(v:ŧ Ê.Č):v∈b7 Ê sV C i↔v∈C∧¬cI Ê sV i v∧c4 Ê i v:=by classical simp[b7]
theorem qX(Ê:Ü k F G)(sV:G→Á (Õ F))(C:Á (ŧ Ê.Č))(i:G):b9 Ê sV C i⊆C:=by intro v hv;simp_all
theorem px(Ê:Ü k F G)(sV:G→Á (Õ F))(C:Á (ŧ Ê.Č))(i:G):b7 Ê sV C i⊆C:=by intro v hv;simp_all
theorem ei(Ê:Ü k F G)(sV:G→Á (Õ F))(C:Á (ŧ Ê.Č))(i:G):c_ (b9 Ê sV C i) (b7 Ê sV C i):=by apply ų.mpr;simp_all
theorem cP(Ê:Ü k F G)(sV:G→Á (Õ F))(C:Á (ŧ Ê.Č))(i j:G)(nI:i≠j)(Fk:sV i⊆Ê.Č j):c_ (b9 Ê sV C i) (b9 Ê sV C j∪b7 Ê sV C j):=by
 apply ų.mpr;intro v hi hj;have dc:=((u_ Ê sV C i v).1 hi).2.1;have jS:c4 Ê j v:=by aesop
 obtain⟨w,_,hw⟩:=jS;cases v with|inl Ģ=>have sI:=(ć Ê j w Ģ).1 hw;exact sI.1 (Fk dc)|inr tag=>rcases tag with⟨a,d,c⟩;have Tn:a=i:=dc;subst a;exact aB Ê i j nI w d c hw
theorem jb(Ê:Ü k F G)(B:Á (Æ F))(d:Õ F)(i:G)(hd:d∈Ê.Č i)(v:ŧ Ê.Č)(hv:v∈ú Ê B (ä d))(w:Ë k):v∉þ Ê i w:=by obtain⟨Ģ,bZ,rfl⟩:=Ø.mp hv;have mm:=(Ű (ä d) Ģ).1 (Ą.mp bZ).1;have f6:d=Ģ.1:=mm;intro o_;have fc:=((ć Ê i w Ģ).1 o_).1;grind
section
variable[Ö G]
theorem fD(Ê:Ü k F G)(C:Á (ŧ Ê.Č))(hC:g2 (Ż Ê) C)(i:G):∀w∈Ê.dq,∃v∈C,v∈þ Ê i w:=by intro w hw;exact hC _ ((e9 Ê _).2 (bn ⟨i,w,hw,rfl⟩))
theorem lE(Ê:Ü k F G)(C P:Á (ŧ Ê.Č))(hC:g2 (Ż Ê) C)(i:G)(hP:∀v∈P,∀w∈Ê.dq,v∉þ Ê i w):∀w∈Ê.dq,∃v∈C\P,v∈þ Ê i w:=by intro w hw;obtain⟨v,KX,Hm⟩:=fD Ê C hC i w hw;grind
theorem bh(Ê:Ü k F G)(C:Á (ŧ Ê.Č))(hC:g2 (Ż Ê) C)(B:Á (Æ F))(d:Õ F)(i:G)(hd:d∈Ê.Č i):∀w∈Ê.dq,∃v∈C\ú Ê B (ä d),v∈þ Ê i w:=by apply lE Ê C _ hC i;intro v hv w _;exact jb Ê B d i hd v hv w
end
variable[Ö k]
variable(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)
variable(Y:Á (Ë k))(X:Á (Ë F))
theorem qY(aL:ĵ 3 (À k-1))(i:G)(v:ŧ (k:=k) ((Ï σ M b Y X)).Č)(hv:cI (Ï σ M b Y X) (fun i=>ā σ (M i)) i v):∃Ģ:Æ k,∀w∈Y,v∈þ (Ï σ M b Y X) i w→Å (Μ w) Ģ:=by
 classical
  cases v with
  |inl Ģ=>
   have ha:Ģ.1∈ā σ (M i):=hv;have B4:∃d:Õ k,(d=none∨d=some 0)∧Ģ.1=ö σ (M i) d:=by rcases(aD σ (M i) Ģ.1).1 ha with h|h;all_goals grind
   obtain⟨d,hd,f6⟩:=B4;by_cases jS:∃q∈Y,Ś (Ï σ M b Y X) Ģ∈þ (Ï σ M b Y X) i q;·obtain⟨q,_,hq⟩:=jS;refine⟨į d (Μ q),?_⟩;intro w _ hw;exact aH σ (M i) (b i) aL d hd Ģ f6 w q ((ć (Ï σ M b Y X) i w Ģ).1 hw).2 ((ć (Ï σ M b Y X) i q Ģ).1 hq).2
   ·refine⟨(none,0),?_⟩;intro w hw o_;exact(jS ⟨w,hw,o_⟩).elim
  |inr tag=>rcases tag with⟨j,d,c⟩;have Iv:j=i:=hv;subst j;refine⟨(some (((Ï σ M b Y X)).bG i d),c),?_⟩;intro w _ hw;exact(bE (Ï σ M b Y X) i w d c).1 hw
theorem xt(i:G)(v:ŧ ((Ï σ M b Y X)).Č)(hv:¬cI (Ï σ M b Y X) (fun i=>ā σ (M i)) i v)(p q:Ë k)(hp:v∈þ (Ï σ M b Y X) i p)(hq:v∈þ (Ï σ M b Y X) i q):Μ p=Μ q:=by
 cases v with
 |inl Ģ=>
  have K':=(ć (Ï σ M b Y X) i p Ģ).1 hp;have Md:=(ć (Ï σ M b Y X) i q Ģ).1 hq;have wE:Ģ.1∉ß σ (M i)∪ā σ (M i):=by
   intro h;rcases Ϟ.mp h with h|h;·exact K'.1 h
   ·exact hv h
  exact ô Μ (bN σ (M i) (b i) Ģ wE p q K'.2 Md.2)
 |inr tag=>rcases tag with⟨j,d,c⟩;have Iv:=hv;exact(aB (Ï σ M b Y X) j i Iv p d c hp).elim
theorem lg(i:G)(v:ŧ ((Ï σ M b Y X)).Č)(hv:¬cI (Ï σ M b Y X) (fun i=>ā σ (M i)) i v):∃p:Ë k,∀w∈Y,v∈þ (Ï σ M b Y X) i w→Μ w=p:=by
 classical
  by_cases ha:c4 (Ï σ M b Y X) i v;·obtain⟨q,_,hq⟩:=ha;refine⟨Μ q,?_⟩;intro w _ hw;exact xt σ M b Y X i v hv w q hw hq
  ·refine⟨(0,0),?_⟩;intro w hw o_;exact(ha ⟨w,hw,o_⟩).elim
theorem bW(aL:ĵ 3 (À k-1))(i:G)(v:ŧ (k:=k) ((Ï σ M b Y X)).Č):∃Ģ:Æ k,∀w∈Y,v∈þ (Ï σ M b Y X) i w→Å (Μ w) Ģ:=by
 classical
  by_cases hv:cI (Ï σ M b Y X) (fun i=>ā σ (M i)) i v;·exact qY σ M b Y X aL i v hv
  ·obtain⟨p,hp⟩:=lg σ M b Y X i v hv;refine⟨į none p,?_⟩;simp_all
theorem ks(aL:ĵ 3 (À k-1))(i:G)(C:Á (ŧ ((Ï σ M b Y X)).Č))(Ū:∀w∈Y,∃v∈C,v∈þ (Ï σ M b Y X) i w):∃L:Á (Æ k),L.card≤C.card∧∀y∈Y.image Μ,∃Ģ∈L,Å y Ģ:=by classical let f:=fun v=>Classical.choose (bW σ M b Y X aL i v);refine⟨C.image f,aA,?_⟩;intro y hy;obtain⟨w,hw,rfl⟩:=Ø.mp hy;obtain⟨v,hv,Hm⟩:=Ū w hw;exact⟨f v,ş _ hv,ı (bW σ M b Y X aL i v) w hw Hm⟩
theorem jZ(aL:ĵ 3 (À k-1))(i:G)(C:Á (ŧ (k:=k) ((Ï σ M b Y X)).Č))(Ū:∀w∈Y,∃v∈C,v∈þ (Ï σ M b Y X) i w):∃(L:Á (Æ k))(B:Á (Ë k)),L.card≤(b9 (Ï σ M b Y X) (fun i=>ā σ (M i)) C i).card∧B.card≤(b7 (Ï σ M b Y X) (fun i=>ā σ (M i)) C i).card∧∀y∈Y.image Μ,y∈B∨∃Ģ∈L,Å y Ģ:=by
 classical
  have ca:∀v:ŧ (k:=k) ((Ï σ M b Y X)).Č,∃Ģ:Æ k,cI (Ï σ M b Y X) (fun i=>ā σ (M i)) i v→∀w∈Y,v∈þ (Ï σ M b Y X) i w→Å (Μ w) Ģ:=by
   intro v;by_cases hv:cI (Ï σ M b Y X) (fun i=>ā σ (M i)) i v;·obtain⟨Ģ,bZ⟩:=qY σ M b Y X aL i v hv;exact⟨Ģ,fun _=>bZ⟩
   ·exact⟨(none,0),fun h=>(hv h).elim⟩
  have xD:∀v:ŧ (k:=k) ((Ï σ M b Y X)).Č,∃p:Ë k,¬cI (Ï σ M b Y X) (fun i=>ā σ (M i)) i v→∀w∈Y,v∈þ (Ï σ M b Y X) i w→Μ w=p:=by
   intro v;by_cases hv:cI (Ï σ M b Y X) (fun i=>ā σ (M i)) i v;·exact⟨(0,0),fun h=>(h hv).elim⟩
   ·obtain⟨p,hp⟩:=lg σ M b Y X i v hv;exact⟨p,fun _=>hp⟩
  let f:=fun v=>Classical.choose (ca v);let g:=fun v=>Classical.choose (xD v);refine⟨(b9 (Ï σ M b Y X) (fun i=>ā σ (M i)) C i).image f,(b7 (Ï σ M b Y X) (fun i=>ā σ (M i)) C i).image g,aA,aA,?_⟩;intro y hy;obtain⟨w,hw,rfl⟩:=Ø.mp hy;obtain⟨v,KX,Hm⟩:=Ū w hw;have jS:c4 (Ï σ M b Y X) i v:=⟨w,hw,Hm⟩;by_cases hv:cI (Ï σ M b Y X) (fun i=>ā σ (M i)) i v;·exact bn ⟨f v,ş _ ((u_ (Ï σ M b Y X) (fun i=>ā σ (M i)) C i v).2 ⟨KX,hv,jS⟩),ı (ca v) hv w hw Hm⟩
  ·apply bz;rw[ı (xD v) hv w hw Hm];exact ş _ ((A2 (Ï σ M b Y X) (fun i=>ā σ (M i)) C i v).2 ⟨KX,hv,jS⟩)
end Construction
namespace Construction
variable{V:Type*}[É V]
theorem s7(C Ai Bi Aj Bj:Á V)(Rd:Ai⊆C)(SA:Bi⊆C)(Rc:Aj⊆C)(Sz:Bj⊆C)(Km:c_ Ai Bi)(Kl:c_ Aj Bj)(Ca:c_ Ai (Aj∪Bj))(Ek:c_ Aj (Ai∪Bi)):2*Ai.card+Bi.card+2*Aj.card+Bj.card≤2*C.card:=by
 have MA:c_ Ai Aj:=(s5.mp Ca).1;have Qm:c_ Ai Bj:=(s5.mp Ca).2;have Ql:c_ Aj Bi:=(s5.mp Ek).2;have Lc:c_ (Ai∪Aj) Bi:=EM.mpr ⟨Km,Ql⟩;have Lb:c_ (Ai∪Aj) Bj:=EM.mpr ⟨Qm,Kl⟩;have hX:Ai.card+Aj.card+Bi.card≤C.card:=by have h:=ã (sY (sY Rd Rc) SA);rw[iY Lc,iY MA]at h;exact h
 have cu:Ai.card+Aj.card+Bj.card≤C.card:=by have h:=ã (sY (sY Rd Rc) Sz);rw[iY Lb,iY MA]at h;exact h
 omega
theorem lr(s ai bi aj bj n:ℕ)(hs:0<s)(hi:2*s≤2*ai+bi)(hj:2*s≤2*aj+bj)(PT:2*ai+bi+2*aj+bj≤2*n)(ϫ:n≤2*(s-1)):DP:=by omega
theorem ls(C Ai Bi Aj Bj:Á V)(s:ℕ)(hs:0<s)(Rd:Ai⊆C)(SA:Bi⊆C)(Rc:Aj⊆C)(Sz:Bj⊆C)(Km:c_ Ai Bi)(Kl:c_ Aj Bj)(Ca:c_ Ai (Aj∪Bj))(Ek:c_ Aj (Ai∪Bi))(hi:2*s≤2*Ai.card+Bi.card)(hj:2*s≤2*Aj.card+Bj.card)(ϫ:C.card≤2*(s-1)):DP:=lr s Ai.card Bi.card Aj.card Bj.card C.card hs hi hj (s7 C Ai Bi Aj Bj Rd SA Rc Sz Km Kl Ca Ek) ϫ
end Construction
namespace Construction
variable{k F G:Type*}[et:ē k][ē F]
variable[É k][É F][É G][Ö F]
theorem fO(Ê:Ü k F G)(B:Á (Æ F))(p:Ç F):(ú Ê B p).card+(B∩û p).card=(û p).card:=by rw[uW];simpa only[Cs]using gh (û p) B
theorem uJ(Ê:Ü k F G)(B:Á (Æ F))(p:Ç F)(C:Á (ŧ (k:=let _:=et;k) Ê.Č))(ac:ú Ê B p⊆C):(ú Ê B p).card+(C\ú Ê B p).card=C.card:=by simpa only[HV]using cz ac
theorem uI(Ê:Ü k F G)(B:Á (Æ F))(p:Ç F)(C:Á (ŧ (k:=k) Ê.Č))(ac:ú Ê B p⊆C)(hC:C.card≤À F):(ú Ê B p).card+(C\ú Ê B p).card≤À F:=(uJ Ê B p C ac).trans_le hC
theorem fI(Ê:Ü k F G)(B:Á (Æ F))(p:Ç F)(C:Á (ŧ (k:=k) Ê.Č))(ac:ú Ê B p⊆C)(hC:C.card≤À F):(û p).card+(C\ú Ê B p).card≤À F+(B∩û p).card:=by have tA:=fO Ê B p;have ϫ:=uI Ê B p C ac hC;omega
theorem iv(Ê:Ü k F G)(B:Á (Æ F))(p:Ë F)(C:Á (ŧ (k:=k) Ê.Č))(ac:ú Ê B (ó p)⊆C)(hC:C.card≤À F):0<(B∩û (ó p)).card:=by have ϫ:=fI Ê B (ó p) C ac hC;rw[dU]at ϫ;omega
theorem lj(Ê:Ü k F G)(B:Á (Æ F))(p:Ë F)(C:Á (ŧ (k:=k) Ê.Č))(ac:ú Ê B (ó p)⊆C)(hC:C.card≤À F):(C\ú Ê B (ó p)).card≤(B∩û (ó p)).card-1:=by have ϫ:=fI Ê B (ó p) C ac hC;rw[dU]at ϫ;omega
theorem sH(Ê:Ü k F G)(B:Á (Æ F))(d:Õ F)(C:Á (ŧ (k:=k) Ê.Č))(ac:ú Ê B (ä d)⊆C)(hC:C.card≤À F):(C\ú Ê B (ä d)).card≤(B∩û (ä d)).card:=by have ϫ:=fI Ê B (ä d) C ac hC;rw[c2]at ϫ;omega
theorem db(Ê:Ü k F G)(B:Á (Æ F))(d:Õ F)(C:Á (ŧ (k:=k) Ê.Č))(ac:ú Ê B (ä d)⊆C)(hC:C.card≤À F)(N:ℕ)(f7:(B∩û (ä d)).card≤N):(C\ú Ê B (ä d)).card≤N:=(sH Ê B d C ac hC).trans f7
end Construction
namespace Construction
variable{k F G:Type*}[ē k][ē F]
variable[É k][É F][É G]
variable[Ö k][Ö F]
variable(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)
variable(Y:Á (Ë k))(X:Á (Ë F))
theorem mL(aL:ĵ 3 (À k-1))(hY:Ε (Y.image Μ))(i:G)(C:Á (ŧ (k:=k) ((Ï σ M b Y X)).Č))(Ū:∀w∈Y,∃v∈C,v∈þ (Ï σ M b Y X) i w):À k≤C.card:=by obtain⟨L,V_,LK⟩:=ks σ M b Y X aL i C Ū;have zS:=hY.lc ∅ L (by intro y hy;exact bn (LK y hy));simp only[bg,Qz]at zS;omega
theorem dI(aL:ĵ 3 (À k-1))(hY:Ε (Y.image Μ))(i:G)(C:Á (ŧ (k:=k) ((Ï σ M b Y X)).Č))(Ū:∀w∈Y,∃v∈C,v∈þ (Ï σ M b Y X) i w):2*À k≤2*(b9 (Ï σ M b Y X) (fun i=>ā σ (M i)) C i).card+(b7 (Ï σ M b Y X) (fun i=>ā σ (M i)) C i).card:=by obtain⟨L,B,hL,hB,Lm⟩:=jZ σ M b Y X aL i C Ū;have zS:=hY.lc B L Lm;omega
variable[Ö G]
theorem nn(aL:ĵ 3 (À k-1))(hY:Ε (Y.image Μ))(C:Á (ŧ (k:=k) ((Ï σ M b Y X)).Č))(hC:g2 (Ż (Ï σ M b Y X)) C)(fK:C.card≤À F)(B:Á (Æ F))(d:Õ F)(i:G)(hd:d∈ß σ (M i))(ac:ú (Ï σ M b Y X) B (ä d)⊆C)(f7:(B∩û (ä d)).card≤À k-1):DP:=by have Ū:=bh (Ï σ M b Y X) C hC B d i hd;have Ea:=mL σ M b Y X aL hY i (C\ú (Ï σ M b Y X) B (ä d)) Ū;have vO:=db (Ï σ M b Y X) B d C ac fK (À k-1) f7;have hs:0<À k:=ŕ;omega
theorem nz(aL:ĵ 3 (À k-1))(hY:Ε (Y.image Μ))(C:Á (ŧ (k:=k) ((Ï σ M b Y X)).Č))(hC:g2 (Ż (Ï σ M b Y X)) C)(fK:C.card≤À F)(B:Á (Æ F))(d:Õ F)(i j:G)(nI:i≠j)(UN:d∈ß σ (M i))(UM:d∈ß σ (M j))(Lx:ā σ (M i)⊆ß σ (M j))(Lw:ā σ (M j)⊆ß σ (M i))(ac:ú (Ï σ M b Y X) B (ä d)⊆C)(f7:(B∩û (ä d)).card≤2*(À k-1)):DP:=by let A:=C\ú (Ï σ M b Y X) B (ä d);have Ll:∀w∈Y,∃v∈A,v∈þ (Ï σ M b Y X) i w:=bh (Ï σ M b Y X) C hC B d i UN;have Lk:∀w∈Y,∃v∈A,v∈þ (Ï σ M b Y X) j w:=bh (Ï σ M b Y X) C hC B d j UM;have hi:=dI σ M b Y X aL hY i A Ll;have hj:=dI σ M b Y X aL hY j A Lk;have ϫ:A.card≤2*(À k-1):=db (Ï σ M b Y X) B d C ac fK (2*(À k-1)) f7;exact ls A (b9 (Ï σ M b Y X) (fun i=>ā σ (M i)) A i) (b7 (Ï σ M b Y X) (fun i=>ā σ (M i)) A i) (b9 (Ï σ M b Y X) (fun i=>ā σ (M i)) A j) (b7 (Ï σ M b Y X) (fun i=>ā σ (M i)) A j) (À k) ŕ (qX (Ï σ M b Y X) (fun i=>ā σ (M i)) A i) (px (Ï σ M b Y X) (fun i=>ā σ (M i)) A i) (qX (Ï σ M b Y X) (fun i=>ā σ (M i)) A j) (px (Ï σ M b Y X) (fun i=>ā σ (M i)) A j) (ei (Ï σ M b Y X) (fun i=>ā σ (M i)) A i) (ei (Ï σ M b Y X) (fun i=>ā σ (M i)) A j) (cP (Ï σ M b Y X) (fun i=>ā σ (M i)) A i j nI Lx) (cP (Ï σ M b Y X) (fun i=>ā σ (M i)) A j i nI.symm Lw) hi hj ϫ
end Construction
namespace Construction
variable{k F G:Type*}[ē k][ē F]
variable[É k][É F][É G]
variable[Ö k][Ö F]
variable(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)
variable(Y:Á (Ë k))(X:Á (Ë F))
theorem uH(aL:ĵ 3 (À k-1))(i:G)(wp:Ë k)(B:Á (Æ F))(v:ŧ (k:=k) ((Ï σ M b Y X)).Č)(hv:v∈ú (Ï σ M b Y X) B (ó (ý σ (M i) (b i) wp)))(w:Ë k)(Hm:v∈þ (Ï σ M b Y X) i w):Å (Μ w) (į none (Μ wp))∨Å (Μ w) (į (some 0) (Μ wp)):=by
 obtain⟨Ģ,bZ,rfl⟩:=Ø.mp hv;have Rv:Å (ý σ (M i) (b i) wp) Ģ:=(Ű _ Ģ).1 (Ą.mp bZ).1;have hw:=(ć (Ï σ M b Y X) i w Ģ).1 Hm;by_cases Fk:Ģ.1∈ā σ (M i)
 ·rcases(aD σ (M i) Ģ.1).1 Fk with hd|hd;·exact bz (aH σ (M i) (b i) aL none (bz rfl) Ģ hd w wp hw.2 Rv)
  ·exact bn (aH σ (M i) (b i) aL (some 0) (bn rfl) Ģ hd w wp hw.2 Rv)
 ·have wE:Ģ.1∉ß σ (M i)∪ā σ (M i):=by
   intro h;rcases Ϟ.mp h with h|h;·exact hw.1 h
   ·exact Fk h
  have JD:w=wp:=bN σ (M i) (b i) Ģ wE w wp hw.2 Rv;subst w;exact bz (fw none (Μ wp))
variable[Ö G]
theorem q'(aL:ĵ 3 (À k-1))(i:G)(wp:Ë k)(C:Á (ŧ (k:=k) ((Ï σ M b Y X)).Č))(hC:g2 (Ż (Ï σ M b Y X)) C)(B:Á (Æ F)):∃L:Á (Æ k),L.card≤(C\ú (Ï σ M b Y X) B (ó (ý σ (M i) (b i) wp))).card+2∧į none (Μ wp)∈L∧į (some 0) (Μ wp)∈L∧∀y∈Y.image Μ,∃Ģ∈L,Å y Ģ:=by
 classical
  let P:=ú (Ï σ M b Y X) B (ó (ý σ (M i) (b i) wp));let A:=C\P;let f:ŧ (k:=k) ((Ï σ M b Y X)).Č→Æ k:=fun v=>Classical.choose (bW σ M b Y X aL i v);let yW:=į none (Μ wp);let qd:=į (some 0) (Μ wp);let L:=insert yW (insert qd (A.image f));have zT:yW∈L:=oP _ _;have vb:qd∈L:=gG (oP _ _);have ġ:L.card≤A.card+2:=by have JL:=yV yW (insert qd (A.image f));have FP:=yV qd (A.image f);have JU:(A.image f).card≤A.card:=aA;change(insert yW (insert qd (A.image f))).card≤A.card+2;omega
  refine⟨L,ġ,zT,vb,?_⟩;intro y hy;obtain⟨w,hw,rfl⟩:=Ø.mp hy;obtain⟨v,KX,Hm⟩:=fD (Ï σ M b Y X) C hC i w hw;by_cases S1:v∈P
  ·rcases uH σ M b Y X aL i wp B v S1 w Hm with hv|hh;·exact⟨yW,zT,hv⟩
   ·exact⟨qd,vb,hh⟩
  ·have TW:v∈A:=Ą.mpr ⟨KX,S1⟩;refine⟨f v,gG (gG (ş f TW)),?_⟩;exact ı (bW σ M b Y X aL i v) w hw Hm
theorem pb(aL:ĵ 3 (À k-1))(hY:Ε (Y.image Μ))(i:G)(wp:Ë k)(C:Á (ŧ (k:=k) ((Ï σ M b Y X)).Č))(hC:g2 (Ż (Ï σ M b Y X)) C)(fK:C.card≤À F)(B:Á (Æ F))(ac:ú (Ï σ M b Y X) B (ó (ý σ (M i) (b i) wp))⊆C)(f7:(B∩û (ó (ý σ (M i) (b i) wp))).card≤À k-1):DP:=by
 obtain⟨L,CY,zT,vb,Ū⟩:=q' σ M b Y X aL i wp C hC B;have jk:=iv (Ï σ M b Y X) B (ý σ (M i) (b i) wp) C ac fK;have M4:=lj (Ï σ M b Y X) B (ý σ (M i) (b i) wp) C ac fK;have ņ:L.card≤À k:=by omega
 have zm:(į none (Μ wp)).1≠(į (some 0) (Μ wp)).1:=by simp only[yz,ne_eq,reduceCtorEq,yU]
 exact hY.kV L ņ zT vb zm Ū
end Construction
namespace Construction
variable{k F G:Type*}[ē k][ē F]
variable[É k][É F][É G]
variable[Ö F][Ö G]
theorem lV(Ê:Ü k F G)(B:Á (Æ F))(p:Ë F)(I:Á G)(lines:G→Æ F)(bk:∀i,č (Ê.base i))(a7:∀i w,p≠Ê.base i w)(wB:∀i∈I,Å p (lines i))(zn:∀i∈I,(lines i).1∈Ê.Č i)(h6:∀i∈I,5≤(Ê.dq.filter (fun w=>Å (Ê.base i w) (lines i))).card)(Ej:I.card=(B∩û (ó p)).card)(x7:jm Ê p)(C:Á (ŧ (k:=k) Ê.Č))(ac:ú Ê B (ó p)⊆C)(fK:C.card≤À F):¬g2 (Ż Ê) C:=by
 classical
  intro hC;obtain⟨S,hS,P1⟩:=yF I (fun i=>Ê.dq.filter (fun w=>Å (Ê.base i w) (lines i))) h6;have s2:∀i∈I,S i⊆Ê.dq:=by intro i hi w hw;exact(Ä.mp ((hS i hi).1 hw)).1
  have tE:∀i∈I,∀w∈S i,Å (Ê.base i w) (lines i):=by intro i hi w hw;exact(Ä.mp ((hS i hi).1 hw)).2
  have CQ:∀i∈I,∀w∈S i,p≠Ê.base i w:=by intro i _ w _;exact a7 i w
  have cE:∀i,(S i).card≤5:=by
   intro i;by_cases hi:i∈I;·exact(hS i hi).2.le
   ·rw[P1 i hi,bg];exact Bt _
  let E:=ζ I S;let R:=C\ú Ê B (ó p);have Hx:∀x∈E,∀v∈þ Ê x.1 x.2,v∉ú Ê B (ó p):=by intro x hx v hv Ju;obtain⟨hi,hw⟩:=a2.mp hx;obtain⟨Ģ,bZ,rfl⟩:=Ø.mp Ju;have l4:Å p Ģ:=(Ű (ó p) Ģ).mp (Ą.mp bZ).1;have AL:=aE Ê x.1 p x.2 (lines x.1) (a7 x.1 x.2) (wB x.1 hi) (tE x.1 hi x.2 hw) (zn x.1 hi);exact aX Ê p x.1 x.2 (a7 x.1 x.2) AL Ģ l4 hv
  have Ū:∀x∈E,∃v∈R,v∈þ Ê x.1 x.2:=by intro x hx;obtain⟨hi,hw⟩:=a2.mp hx;have PG:þ Ê x.1 x.2∈Ż Ê:=(e9 Ê _).mpr (bn ⟨x.1,x.2,s2 x.1 hi hw,rfl⟩);obtain⟨v,KX,hv⟩:=hC _ PG;exact⟨v,Ą.mpr ⟨KX,Hx x hx v hv⟩,hv⟩
  have wH:∀v∈R,(E.filter (fun x=>v∈þ Ê x.1 x.2)).card≤5:=by intro v _;exact mz Ê p I lines S bk s2 CQ wB zn tE cE x7 v
  have ŭ:E.card≤5*R.card:=uV E R (fun v x=>v∈þ Ê x.1 x.2) 5 Ū wH;have FX:E.card=5*I.card:=xT I S 5 (fun i hi=>(hS i hi).2);have jk:0<I.card:=by rw[Ej];exact iv Ê B p C ac fK
  have ϫ:R.card≤I.card-1:=by rw[Ej];exact lj Ê B p C ac fK
  omega
variable[Ö k]
theorem gL(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(ha:ù a)(ol:š σ M b a)(Ê:Ü k F G)(CW:∀i,Ê.base i=ý σ (M i) (b i))(FU:∀i,Ê.Č i=ß σ (M i))(EY:Ê.dq=ĕ a)(p:Ë F)(wE:∀i,p∉Ο σ (M i) (b i))(x7:jm Ê p)(C:Á (ŧ (k:=k) Ê.Č))(ac:ú Ê (ϳ σ M b a) (ó p)⊆C)(fK:C.card≤À F):¬g2 (Ż Ê) C:=by
 classical
  let I:=Ŭ σ M b a p;let lines:G→Æ F:=fun i=>if hi:i∈I then ϡ σ M b a p ⟨i,hi⟩else(none,0);have dc(i:G)(hi:i∈I):lines i=ϡ σ M b a p ⟨i,hi⟩:=by simp only[lines,Ok hi]
  apply lV Ê (ϳ σ M b a) p I lines;·intro i;rw[CW i];exact ft σ (M i) (b i)
  ·intro i w;rw[CW i];intro Ud;exact wE i ((bF σ (M i) (b i) p).mpr ⟨w,Ud.symm⟩)
  ·intro i hi;rw[dc i hi];exact eu σ M b a p ⟨i,hi⟩
  ·intro i hi;rw[dc i hi,FU i];exact((af σ (M i) (b i) a _).mp (bL σ M b a p ⟨i,hi⟩)).1
  ·intro i hi;rw[EY,CW i,dc i hi];have hd:=ig σ M b a p ha ⟨i,hi⟩;rw[sZ,Đ _ (ft σ (M i) (b i))]at hd;exact hd
  ·exact(cc σ M b a p ol wE).symm
  ·exact x7
  ·exact ac
  ·exact fK
end Construction
namespace Construction
variable{k F:Type*}[ē k][ē F]
variable[Ö k][Ö F][É k][É F]
theorem rZ(σ:k→+*F)(M:Ð F)(b:Ë F)(a:Ú k)(p:Ë F):((Ā σ M b a).filter (fun Ģ=>Å p Ģ)).card≤À k-1:=by
 calc
 ((Ā σ M b a).filter (fun Ģ=>Å p Ģ)).card≤(ß σ M).card:=by
  apply ŀ (fun Ģ:Æ F=>Ģ.1);·intro Ģ bZ;exact((af σ M b a Ģ).mp (Ä.mp bZ).1).1
  ·intro Ģ bZ m hm f6;exact ŝ f6 (Ä.mp bZ).2 (Ä.mp hm).2
 _=À k-1:=iS σ M
variable{G:Type*}[Ö G][É G]
theorem gQ(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(ol:š σ M b a)(i:G)(p:Ë F)(hp:p∈Ο σ (M i) (b i)):dS σ M b a p=(Ā σ (M i) (b i) a).filter (fun Ģ=>Å p Ģ):=by
 ext Ģ;constructor
 ·intro bZ;obtain⟨FS,sI⟩:=(eh σ M b a p Ģ).mp bZ;obtain⟨j,hj⟩:=(bR σ M b a Ģ).mp FS;by_cases nI:i=j;·subst j;exact Ä.mpr ⟨hj,sI⟩
  ·exact(bO σ M b a ol nI hp hj sI).elim
 ·intro bZ;obtain⟨A8,sI⟩:=Ä.mp bZ;exact(eh σ M b a p Ģ).mpr ⟨(bR σ M b a Ģ).mpr ⟨i,A8⟩,sI⟩
theorem iq(σ:k→+*F)(M:G→Ð F)(b:G→Ë F)(a:Ú k)(ol:š σ M b a)(i:G)(p:Ë F)(hp:p∈Ο σ (M i) (b i)):(dS σ M b a p).card≤À k-1:=by rw[gQ σ M b a ol i p hp];exact rZ σ (M i) (b i) a p
end Construction
namespace Construction
section
variable{k F G:Type*}[ē k][ē F]
variable[É k][É F][É G][Ö F][Ö G]
theorem iM(Ê:Ü k F G)(C:Á (ŧ (k:=k) Ê.Č))(hC:g2 (Ż Ê) C)(fK:C.card≤À F)(B:Á (Æ F))(p:Ç F)(δ ρ:ℝ)(wG:1+ρ*À F<δ*À F/2)(dc:∀Ģ∉B,δ*À F/2≤((Ê.b8∩Ñ Ģ).card:ℝ))(Dd:(1-ρ)*À F≤((ap Ê C∩û p).card:ℝ)):ú Ê B p⊆C:=by
 have ϫ:=(jX Ê C p).trans fK;have Mt:((ap Ê C\û p).card:ℝ)+((ap Ê C∩û p).card:ℝ)≤À F:=by exact_mod_cast ϫ
 have Hw:((ap Ê C\û p).card:ℝ)≤ρ*À F:=by nlinarith
 apply nt Ê C hC B p;intro Ģ _ bZ;have h6:=dc Ģ bZ;have va:(1:ℝ)+((ap Ê C\û p).card:ℝ)<((Ê.b8∩Ñ Ģ).card:ℝ):=by linarith
 exact_mod_cast va
end
variable{k F:Type*}[ē k][ē F]
variable[É k][É F][Ö k][Ö F]
variable(σ:k→+*F)(u v:k)(Ľ:u≠v)
variable(a:Ú k)(b:Ó σ→Ë F)
variable(X:Á (Ë F))
local instance VN:É (Ó σ):=VY _
theorem kg(hu:u≠0)(hv:v≠0)(aL:ĵ 3 (À k-1))(ha:t5 a)(δ:ℝ)(ho:0<δ)(wG:1+(δ/10)*À F<δ*À F/2)(ol:š σ (á σ u v Ľ) b a)(x7:∀p:Ë F,jm (Ï σ (á σ u v Ľ) b (ĕ a) X) p)(dc:∀Ģ∉ϳ σ (á σ u v Ľ) b a,δ*À F/2≤((X∩Ñ Ģ).card:ℝ))(Dd:∀L:Á (Æ F),L.card≤À F→(∀x∈X,∃Ģ∈L,Å x Ģ)→∃p:Ç F,(1-δ/10)*À F≤((L∩û p).card:ℝ))(C:Á (ŧ (k:=k) ((Ï σ (á σ u v Ľ) b (ĕ a) X)).Č))(fK:C.card≤À F):¬g2 (Ż (Ï σ (á σ u v Ľ) b (ĕ a) X)) C:=by
 let _:=ho;classical
  intro hC;let B:=ϳ σ (á σ u v Ľ) b a;have hY:Ε ((ĕ a).image Μ):=ha.2.2;have Is:=e7 (Ï σ (á σ u v Ľ) b (ĕ a) X) C hC;obtain⟨p,hp⟩:=Dd (ap (Ï σ (á σ u v Ľ) b (ĕ a) X) C) ((py (Ï σ (á σ u v Ľ) b (ĕ a) X) C).trans fK) Is;have ac:ú (Ï σ (á σ u v Ľ) b (ĕ a) X) B p⊆C:=iM (Ï σ (á σ u v Ľ) b (ĕ a) X) C hC fK B p δ (δ/10) wG dc hp;cases p with
  |inr d=>
   let I:Á (Ó σ):=Û.filter (fun i=>d∈ĺ σ u v Ľ i);have Vy:I.card≤2:=f9 σ u v Ľ d;have f7:(B∩û (ä d)).card≤I.card*(À k-1):=eZ σ (á σ u v Ľ) b a ha.1 d;obtain⟨i,hi⟩:=Aq σ u v Ľ hu hv d;have Tc:i∈I:=Ä.mpr ⟨Ý i,hi⟩;by_cases JM:∃j∈I,j≠i
   ·obtain⟨j,Tb,Iv⟩:=JM;have nI:i≠j:=Iv.symm;have hj:d∈ĺ σ u v Ľ j:=(Ä.mp Tb).2;have Qe:I.card=2:=by have Td:1<I.card:=t_.mpr ⟨i,Tc,j,Tb,nI⟩;omega
    rw[Qe]at f7;exact nz σ (á σ u v Ľ) b (ĕ a) X aL hY C hC fK B d i j nI hi hj (gv σ u v Ľ hu hv nI hi hj) (gv σ u v Ľ hu hv Iv hj hi) ac f7
   ·have Qf:I.card=1:=by
     have bA:I⊆{i}:=by
      intro j hj;have Iv:j=i:=by by_contra Iv;exact JM ⟨j,hj,Iv⟩
      exact rn.mpr Iv
     have Gd:I.card≤1:=by simpa only[GX]using(ã bA)
     have BZ:0<I.card:=eB.mpr ⟨i,Tc⟩;omega
    rw[Qf,jn]at f7;exact nn σ (á σ u v Ľ) b (ĕ a) X aL hY C hC fK B d i hi ac f7
  |inl p=>
   by_cases H9:∃i:Ó σ,p∈Ο σ ((á σ u v Ľ) i) (b i)
   ·obtain⟨i,S9⟩:=H9;have f7:=iq σ (á σ u v Ľ) b a ol i p S9;have mm:dS σ (á σ u v Ľ) b a p=B∩û (ó p):=by ext Ģ;simp only[eh,Þ,Ű,ϩ,B]
    rw[mm]at f7;obtain⟨wp,rfl⟩:=(bF σ ((á σ u v Ľ) i) (b i) p).1 S9;exact pb σ (á σ u v Ľ) b (ĕ a) X aL hY i wp C hC fK B ac f7
   ·have wE:∀i:Ó σ,p∉Ο σ ((á σ u v Ľ) i) (b i):=by intro i hi;exact H9 ⟨i,hi⟩
    exact gL σ (á σ u v Ľ) b a ha.1 ol (Ï σ (á σ u v Ľ) b (ĕ a) X) (fun _=>rfl) (fun _=>rfl) rfl p wE (x7 p) C ac fK hC
end Construction
namespace Construction
variable{k F:Type}[ē k][ē F][Ö k][Ö F][É k][É F]
theorem k3(σ:k→+*F)(u v:k)(Ľ:u≠v)(hu:u≠0)(hv:v≠0)(a:Ú k)(ha:t5 a)(aL:ĵ 3 (À k-1))(K:ℕ)(ì:Ų σ K)(gy:yc σ u v Ľ a ha.1 K ì)(wG:1+ň (À k) K/10*À F<ň (À k) K*À F/2):∃(V:Type)(_:Ö V)(_:É V)(H:Á (Á V)),fT (À F+1) H∧k9 H∧∀C:Á V,C.card≤À F→¬g2 H C:=by
 classical
  obtain⟨⟨w1,qA⟩,JF,x7⟩:=gy;let Ĳ:Ó σ→õ K:=fun i=>w1 ((ă (Ó σ)) i);let b:Ó σ→Ë F:=fun i=>ì i (Ĳ i);let X:=Ν σ u v Ľ a K ì Ĳ;let Ê:=cs σ u v Ľ a K ì Ĳ;let δ:=ň (À k) K;have Hs:g6 σ (ea σ K ì) w1=b:=by funext i;change ì ((ă (Ó σ)).symm ((ă (Ó σ)) i)) (w1 ((ă (Ó σ)) i))=ì i (w1 ((ă (Ó σ)) i));rw[aM]
  have ol:š σ (á σ u v Ľ) b a:=by have h:=n1 σ u v Ľ (ea σ K ì) w1 qA a;rw[Hs]at h;exact h
  obtain⟨dc,Dd⟩:=mT σ u v Ľ a ha.1 K ì Ĳ δ (δ/10) JF;have Ng:∀L:Á (Æ F),L.card≤À F→(∀x∈X,∃Ģ∈L,Å x Ģ)→∃p:Ç F,(1-δ/10)*À F≤((L∩û p).card:ℝ):=by
   intro L hL Ū;have bA:X⊆L.biUnion Ñ:=by intro x hx;obtain⟨Ģ,bZ,Jt⟩:=Ū x hx;exact Ď.mpr ⟨Ģ,bZ,(Ė x Ģ).mpr Jt⟩
   obtain⟨p,hp⟩:=Dd L hL bA;refine⟨p,?_⟩;have dr:à.ï L p=L∩û p:=by ext Ģ;simp only[à.fR,Þ,Ű]
   rw[dr]at hp;exact hp
  have Hp:∀p:Ë F,jm Ê p:=fun p=>pZ σ u v Ľ ì Ĳ (ĕ a) X x7 p;have hI:k9 (Ż Ê):=kB σ u v Ľ a K ì Ĳ aL ol;have AJ:fT (À F+1) (Ż Ê):=ji σ u v Ľ a K ì Ĳ;refine⟨_,DL,DL,Ż Ê,AJ,hI,fun C VC=>?_⟩;have fc:=kg σ u v Ľ a b X hu hv aL ha δ (mf _ _) wG ol Hp dc Ng C VC;have Sb:VN σ=(DL:É (Ó σ)):=z2 _ _;rw[Sb]at fc;exact fc
end Construction
namespace Construction
variable(I Ω:Type*)[Ö I]
def aG:(õ (À I)→Ω)≃(I→Ω)where
 toFun w i:=w (ă I i);invFun a j:=a ((ă I).symm j);left_inv w:=by funext j;simp
 right_inv a:=by funext i;simp
theorem uK[É I](w:õ (À I)→Ω)(j:õ (À I))(x:Ω):aG I Ω (ğ w j x)=ğ (aG I Ω w) ((ă I).symm j) x:=by
 funext i;change ğ w j x (ă I i)=ğ (fun i=>w (ă I i)) ((ă I).symm j) x i;by_cases hi:i=(ă I).symm j;·subst i;simp
 ·have nI:ă I i≠j:=by intro h;apply hi;have h':=ô (ă I).symm h;simpa only[aM]using h'
  simp[ğ,hi,nI]
variable{I Ω}[É I][Ö Ω][Ć Ω]
theorem nN(f:(I→Ω)→ℝ)(c M V u:ℝ)(hM:0<M)(hV:0<V)(hu:0<u)(vS:∀i w x,|f (ğ w i x)-f w|≤c)(Sj:c≤M)(Si:(À I:ℝ)*c^2≤V):(Ã.uniform (I→Ω)).é (fun w=>u≤|f w-(Ã.uniform (I→Ω)).È f|)≤2*Ò (-(1/4:ℝ)*min (u^2/V) (u/M)):=by
 have Lq:∀(j:õ (À I))(w:õ (À I)→Ω)x,|f (aG I Ω (ğ w j x))-f (aG I Ω w)|≤c:=by intro j w x;rw[uK];exact vS _ _ _
 have h:=qB.md (À I) (fun _=>Ã.uniform Ω) (fun w=>f (aG I Ω w)) (fun _=>c) M V u hM hV hu Lq (fun _=>Sj) (by simpa using Si);have pA:(Ã.pi (fun _:õ (À I)=>Ã.uniform Ω)).È (fun w=>f (aG I Ω w))=(Ã.uniform (I→Ω)).È f:=by
  rw[Ã.cV];calc _=((Ã.uniform (õ (À I)→Ω)).map (aG I Ω)).È f:=(Ã.jd _ _ _).symm
  _=_:=by rw[Ã.cW]
 rw[pA,Ã.cV]at h;have D8:(Ã.uniform (õ (À I)→Ω)).é (fun w=>u≤|f (aG I Ω w)-(Ã.uniform (I→Ω)).È f|)=(Ã.uniform (I→Ω)).é (fun w=>u≤|f w-(Ã.uniform (I→Ω)).È f|):=by
  calc _=((Ã.uniform (õ (À I)→Ω)).map (aG I Ω)).é (fun w=>u≤|f w-(Ã.uniform (I→Ω)).È f|):=(Ã.i6 _ _ _).symm
  _=_:=by rw[Ã.cW]
 rw[D8]at h;exact h
end Construction
namespace Construction
open Filter Topology
variable{k:Type*}[ē k][Ö k][É k]
theorem pW(hq:2048≤À k)(d:â k)(z:k):(Ã.pi (fun _:â k=>Ã.uniform k)).é (fun a=>Ħ a d z<5)≤Ò (-(À k:ℝ)/2048):=by
 classical
  let q:ℝ:=À k;have S7:2048≤q:=by dsimp only[q];exact_mod_cast hq
  have D7:0<q:=by linarith
  have Lp:(À (â k):ℝ)≤q:=by dsimp only[q];exact_mod_cast aR (fun d:â k=>d.val) jF
  have pA:q/4≤(Ã.uniform (Ú k)).È (fun a=>Ħ a d z):=by have hm:=à.rA (À k) (by omega);rw[←q8 d z,Ã.cV]at hm;exact hm
  have l3:=nN (fun a:Ú k=>Ħ a d z) 2 2 (4*q) (q/8) (by norm_num) (by positivity) (by positivity) (fun i a x=>o5 a d z i x) (by norm_num) (by nlinarith);have cN:(q/8)^2/(4*q)=q/256:=by field_simp[D7.ne'];ring
  have rJ:min ((q/8)^2/(4*q)) ((q/8)/2)=q/256:=by rw[cN];apply Wi;linarith
  rw[rJ]at l3;have dC:-(1/4:ℝ)*(q/256)=-q/1024:=by ring
  rw[dC]at l3;have pa:(Ã.uniform (Ú k)).é (fun a=>Ħ a d z<5)≤(Ã.uniform (Ú k)).é (fun a=>q/8≤|Ħ a d z-(Ã.uniform (Ú k)).È (fun a=>Ħ a d z)|):=by apply Ã.ϱ;intro a ha;have LA:=neg_le_abs (Ħ a d z-(Ã.uniform (Ú k)).È (fun a=>Ħ a d z));linarith
  have Gt:(2:ℝ)≤Ò (q/2048):=by have he:=IR (q/2048);linarith
  rw[Ã.cV];change _≤Ò (-q/2048);calc _≤2*Ò (-q/1024):=pa.trans l3
  _≤Ò (q/2048)*Ò (-q/1024):=Î Gt (aN _).le
  _=Ò (-q/2048):=by rw[←jo];congr 1;ring
theorem gn(a:Ú k)(ha:¬ù a):∃j:â k×k,Ħ a j.1 j.2<5:=by classical simp only[ù,not_forall,not_le]at ha;obtain⟨d,z,hz,ġ⟩:=ha;refine⟨(d,z),?_⟩;rw[i8 a d z hz];exact_mod_cast ġ
theorem o1(hq:2048≤À k):(Ã.pi (fun _:â k=>Ã.uniform k)).é (fun a=>¬ù a)≤(À k:ℝ)^2*Ò (-(À k:ℝ)/2048):=by
 classical
  let μ:=Ã.pi (fun _:â k=>Ã.uniform k);have MZ:(À (â k×k):ℝ)≤(À k:ℝ)^2:=by
   rw[au,Ŏ];have hc:(À (â k):ℝ)≤(À k:ℝ):=by exact_mod_cast aR (fun d:â k=>d.val) jF
   simpa only[gE]using Î hc (Ù (À k))
  calc _≤μ.é (fun a=>∃j:â k×k,Ħ a j.1 j.2<5):=μ.ϱ gn
  _≤∑j:â k×k,μ.é (fun a=>Ħ a j.1 j.2<5):=μ.ŷ _
  _≤∑_j:â k×k,Ò (-(À k:ℝ)/2048):=by apply Ô;intro j _;exact pW hq j.1 j.2
  _=(À (â k×k):ℝ)*Ò (-(À k:ℝ)/2048):=by simp
  _≤_:=Î MZ (aN _).le
theorem sy(hq:2048≤À k):1-(À k:ℝ)^2*Ò (-(À k:ℝ)/2048)≤(Ã.pi (fun _:â k=>Ã.uniform k)).é ù:=by have h:=o1 (k:=k) hq;rw[Ã.e6]at h;linarith
theorem kO:ϧ (fun q:ℕ=>(q:ℝ)^2*Ò (-(q:ℝ)/2048)) ϖ (𝓝 0):=by
 have h:ϧ (fun q:ℝ=>q^2*Ò (-q/2048)) ϖ (𝓝 0):=by have h':=à.eN (2:ℝ) (a:=1) (c:=1/2048) (by norm_num) (by norm_num);simpa[kK,aJ,c9,DK,a1]using h'
 exact h.comp Ϣ
end Construction
section
variable{F:Type*}[ē F][Ö F]
theorem kb(S:la F)[Ö S](hS:S≠⊤):À S<À F:=by apply Fintype.card_lt_of_injective_not_surjective (fun x:S=>(x:F)) jF;intro OS;apply hS;apply top_unique;intro x _;obtain⟨y,hy⟩:=OS x;exact hy▸y.property
variable{p n:ℕ}[CharP F p]
theorem kR(hp:p.Prime)(hn:n.Prime)(ġ:À F=p^n)(S:la F)[Ö S](hS:S≠⊤):À S=p:=by
 obtain⟨m,_,hm⟩:=GZ S p;have ly:p^n=p^((m:ℕ)*kM S F):=by
  calc p^n=À F:=ġ.symm
  _=À S^kM S F:=Module.card_eq_pow_finrank (K:=S) (V:=F)
  _=(p^(m:ℕ))^kM S F:=by rw[hm]
  _=p^((m:ℕ)*kM S F):=(Dj p (m:ℕ) (kM S F)).symm
 have RQ:n=(m:ℕ)*kM S F:=Nat.pow_right_injective hp.one_lt ly;have Pl:(m:ℕ)∣n:=⟨kM S F,RQ⟩;rcases hn.eq_one_or_self_of_dvd (m:ℕ) Pl with Ph|QN;·simpa only[Ph,E3]using hm
 ·have Gc:=kb S hS;have dr:À S=À F:=by rw[hm,QN,ġ]
  exact((ne_of_lt Gc) dr).elim
theorem jr(hp:p.Prime)(hn:n.Prime)(ġ:À F=p^n)(S:la F)(hS:S≠⊤):ę S=p:=by classical let:Ö S:=lb S;simpa only[be]using kR hp hn ġ S hS
theorem js(hp:p.Prime)(hn:n.Prime)(ġ:À F=p^n)(Nh:2<n)(S:la F)(hS:S≠⊤):ę S^3≤À F:=by rw[jr hp hn ġ S hS,ġ];exact IS hp.pos (di Nh)
theorem oX(hp:p.Prime)(ġ:À F=p)(S:la F):S=⊤:=by
 classical
  let:Ö S:=lb S;by_contra hS;obtain⟨m,_,hm⟩:=GZ S p;have Ug:p≤À S:=by rw[hm];simpa only[E3]using(IS hp.pos m.property:p^1≤p^(m:ℕ))
  have Gc:=kb S hS;rw[ġ]at Gc;exact(E4 Ug) Gc
end
theorem kZ(p n:ℕ)[Kz p.Prime](hn:n.Prime)(Nh:2<n)(S:la (eb p n))(hS:S≠⊤):ę S^3≤À (eb p n):=js (TF:p.Prime) hn (sb p n hn.ne_zero) Nh S hS
theorem tn(p:ℕ)[Kz p.Prime](S:la (Az p)):S=⊤:=oX (TF:p.Prime) (GT p) S
section
open Filter Topology
namespace Construction
theorem q_(B:ℕ):∃(p:ℕ)(hp:p.Prime),B<p∧5<p∧p%3=2∧letI:Kz p.Prime:=⟨hp⟩;∃a:Ú (Az p),t5 a:=by
 classical
  obtain⟨Q,hQ⟩:=à.ir 3 (1/4) (1/100) (by norm_num) (by norm_num) (by norm_num) (1/4) (by norm_num);have ņ:∀ᶠq:ℕ in ϖ,(q:ℝ)^2*Ò (-(q:ℝ)/2048)<1/4:=(DJ.mp kO).2 _ (by norm_num);obtain⟨N,hN⟩:=cM.mp ņ;obtain⟨p,QK,hp,wD⟩:=oz (B+Q+N+2048);have RL:B<p:=by omega
  have QM:5<p:=by omega
  have RJ:Q≤p:=by omega
  have RK:N≤p:=by omega
  have Nb:2048≤p:=by omega
  refine⟨p,hp,RL,QM,wD,?_⟩;let:Kz p.Prime:=⟨hp⟩;have ġ:3<À (Az p):=by simpa using(show 3<p by omega)
  have aL:ĵ 3 (À (Az p)-1):=gD wD;have bA:Å.ϙ (Az p):=by intro M hM;exact(hM (tn p M)).elim
  have dc:=hQ (Az p) (by simpa using RJ) bA (zx aL ġ);change 1-(1/4:ℝ)≤(Ã.pi (iK (k:=Az p))).é (à.as (1/4) (1/100))at dc;rw[←zt,Ã.i6]at dc;have CS:=sy (k:=Az p) (by simpa using Nb);change 1-(À (Az p):ℝ)^2*Ò (-(À (Az p):ℝ)/2048)≤(wL (Az p)).é ù at CS;have h5:(À (Az p):ℝ)^2*Ò (-(À (Az p):ℝ)/2048)<1/4:=by simpa using hN p RK
  have B4:∃a:Ú (Az p),ù a∧à.as (1/4) (1/100) (a8 a):=by
   by_contra fc;have Nr:∀a:Ú (Az p),ù a→¬à.as (1/4) (1/100) (a8 a):=by intro a ha jR;exact fc ⟨a,ha,jR⟩
   have D_:=(wL (Az p)).ϱ Nr;rw[Ã.e6]at D_;linarith
  obtain⟨a,ha,jR⟩:=B4;refine⟨a,zs aL ġ ?_ a ha jR⟩;simpa using(show 200<19*p by omega)
theorem wU:∃(p:ℕ)(hp:p.Prime),5<p∧p%3=2∧letI:Kz p.Prime:=⟨hp⟩;∃a:Ú (Az p),t5 a:=by obtain⟨p,hp,_,QM,wD,ha⟩:=q_ 0;exact⟨p,hp,QM,wD,ha⟩
end Construction
end
section
open Construction
theorem iO:∃q:ℕ,2≤q+1∧∃(V:Type)(_:Ö V)(_:É V)(H:Á (Á V)),fT (q+1) H∧k9 H∧∀C:Á V,C.card≤q→¬g2 H C:=by
 classical
  obtain⟨p,hp,QM,wD,Lg⟩:=wU;let:Kz p.Prime:=⟨hp⟩;obtain⟨a,ha⟩:=Lg;have hs:2≤À (Az p):=by rw[GT];omega
  obtain⟨u,v,hu,hv,Ľ⟩:=wV (k:=Az p) (by rw[GT];omega);have aL:ĵ 3 (À (Az p)-1):=gD wD;obtain⟨K,Q,Wc,gy⟩:=qj.{0,0} u v Ľ a ha.1 hs;obtain⟨n,Vg,hn⟩:=Nat.exists_infinite_primes (Q+3);have Vh:Q≤n:=by omega
  have Nh:2<n:=by omega
  have cE:Q≤À (eb p n):=by rw[sb p n hn.ne_zero];have O':n<p^n:=Nat.lt_pow_self (by omega:1<p);exact Vh.trans O'.le
  have bA:Å.ϙ (eb p n):=by intro S hS;exact kZ p n hn Nh S hS
  obtain⟨wG,ì,jR⟩:=gy (eb p n) (zc p n) cE bA;have hr:=k3 (zc p n) u v Ľ hu hv a ha aL K ì jR wG;exact⟨_,Nat.succ_le_succ ŕ,hr⟩
theorem ML:¬(∀(r:ℕ),2≤r→∀(V:Type)[Ö V][É V](wz:V→õ r)(H:Á (Á V)),(∀e∈H,∀i:õ r,∃! v,v∈e∧wz v=i)→∃T:Á V,(∀e∈H,(e∩T).Nonempty)∧∃M⊆H,(∀e∈M,∀f∈M,e≠f→c_ e f)∧T.card≤(r-1)*M.card):=by
 intro h;obtain⟨q,hq,V,fin,dec,H,⟨wz,AJ⟩,hI,PN⟩:=iO;obtain⟨T,hT,M,Tq,Vs,hc⟩:=h (q+1) hq V wz H AJ;have hM:M.card≤1:=by refine cA.mpr fun e he f hf=>?_;by_contra Mp;have:=hI e (Tq he) f (Tq hf) Mp;rw[Finset.disjoint_iff_inter_eq_empty.mp (Vs e he f hf Mp)]at this;exact Finset.not_nonempty_empty this
 refine PN T (hc.trans ((cf _ hM).trans (by simp))) fun e he=>?_;obtain⟨v,hv⟩:=hT e he;exact⟨v,(Þ.mp hv).2,(Þ.mp hv).1⟩
end
end VR
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_ryser_s_conjecture.main) := VR.ML
