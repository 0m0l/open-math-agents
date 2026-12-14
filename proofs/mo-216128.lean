import OMAStatements.S_mo_216128
open MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace Topology
namespace MP
open Metric renaming mem_closure_iff → wC,mem_closedBall → wB
open EuclideanSpace renaming proj → wP
open _root_.Nat renaming cast_nonneg → wN,add_mod_right → wM
open Int renaming le_add_of_nonneg_right → wL
open _root_.Finset renaming sum_le_sum → wS
open MeasureTheory renaming integral_congr_ae → wI,integral_mono_ae → wJ,setIntegral_nonneg → wG
open Filter renaming eventually_of_mem → wE
open ENNReal renaming toReal_nonneg → wR
open OMA.S_mo_216128
open Bornology (IsBounded)
open ContinuousLinearMap (lsmul sub_apply neg_apply comp_apply)
open ENNReal (ofReal ofReal_le_ofReal ofReal_sum_of_nonneg ofReal_mul ofReal_ne_top ofReal_lt_top sum_le_tsum toReal_ofReal)
open Filter (atTop Tendsto eventually_atTop)
open Filter.Eventually (of_forall)
open _root_.Finset renaming mem_univ → fU,mem_range → fR,mem_singleton → fS,mem_insert → fI,subset_iff → fF,mem_Icc → fJ,mem_union → fV,mem_biUnion → fW,mem_image → fG,mem_filter → fH,mem_product → fQ,card_le_card → fL
open _root_.Finset (range sum_le_sum_of_subset_of_nonneg range_add_one sum_boole card_eq_zero sum_congr mul_sum sum_nonneg sum_eq_zero sum_add_distrib sum_const sum_range_succ sum_mul sum_filter card_product single_le_sum card_pos abs_sum_le_sum_abs)
open HasCompactSupport (of_support_subset_isCompact)
open Metric (mem_ball thickening ball closedBall isBounded_iff_subset_ball)
open Int (cast_add cast_mul cast_one cast_zero cast_neg cast_ofNat cast_sub floor_le lt_floor_add_one mul_ediv_add_emod)
open Nat (mod_eq_of_lt mod_lt pairEquiv succ_pos)
open PiLp (single)
open Real (pi pi_pos sqrt sqrt_nonneg sqrt_sq smoothTransition norm_eq_abs dist_eq)
open MeasureTheory renaming volume → vV,integrable_indicator_iff → vI,setIntegral_congr_fun → vC,integral_add → vA,integral_const_mul → vM
open Filter.Eventually renaming of_forall → vF
open Filter renaming eventually_atTop → vT
open _root_.Finset renaming sum_congr → vG,sum_nonneg → vN,sum_eq_zero → vZ,sum_add_distrib → vD,sum_range_succ → vR,sum_le_sum_of_subset_of_nonneg → vS,abs_sum_le_sum_abs → vB,single_le_sum → vL
open Set renaming mem_ofPred → vP,disjoint_left → vJ,mem_iUnion₂ → vU,subset_iUnion → vO
open _root_.Nat renaming mod_eq_of_lt → vQ,succ_pos → vK,pairEquiv → vE
open Int renaming cast_zero → gJ,cast_one → gK,cast_neg → gL,cast_add → gM,cast_mul → gN,cast_ofNat → gO,lt_floor_add_one → gH,mul_ediv_add_emod → gI,add_one_le_iff → f0,natCast_nonneg → f4,le_of_lt_add_one → f5
open HasCompactSupport renaming of_support_subset_isCompact → gS
open MeasureTheory renaming setIntegral_eq_integral_of_forall_compl_eq_zero → uD,setIntegral_mono_set → g6,setIntegral_le_integral → gA,integral_eq_zero_of_ae → gB
open Set renaming indicator_nonneg → gP,inter_eq_self_of_subset_right → vH
open _root_.Finset renaming sum_const → vW
open ENNReal renaming ofReal_sum_of_nonneg → gR,ofReal_le_ofReal → gQ,toReal_ofReal → gT
abbrev uN:=@mul_nonneg
abbrev uI:=@image_eq_zero_of_notMem_tsupport
abbrev uV:=@div_eq_mul_inv
abbrev uR:=@le_max_right
abbrev uF:=@le_max_left
abbrev uG:=@div_lt_iff₀
abbrev uH:=@lt_div_iff₀
abbrev uJ:=@div_le_iff₀'
abbrev uK:=@le_div_iff₀'
abbrev uO:=@abs_of_nonneg
abbrev uW:=@abs_of_pos
abbrev uZ:=@zero_le_one
abbrev uX:=@lt_of_le_of_lt
abbrev uY:=@lt_of_lt_of_le
abbrev uT:=@add_nonneg
abbrev uC:=@sub_le_sub
abbrev gC:=@div_lt_div_of_pos_right
abbrev gD:=@le_antisymm
abbrev gE:=@pow_succ
abbrev gF:=@le_trans
abbrev gG:=@mul_comm
abbrev gU:=@mul_zero
abbrev gW:=@congrArg
abbrev gX:=@add_le_add
abbrev gY:=@mul_assoc
abbrev gZ:=@zero_add
abbrev v7:=@add_zero
abbrev g7:=@one_mul
abbrev g8:=@mul_one
abbrev g9:=@add_assoc
abbrev v0:=@le_div_iff₀
abbrev v8:=@sq_nonneg
abbrev v9:=@div_le_div_of_nonneg_right
abbrev u6:=@sub_le_sub_right
abbrev u7:=@sub_lt_sub_right
abbrev u8:=@le_add_of_nonneg_right
abbrev u9:=@le_add_of_nonneg_left
abbrev uA:=@one_le_pow₀
abbrev uB:=@neg_neg_of_pos
abbrev uE:=@contDiff_const
abbrev uL:=@mul_lt_mul_of_pos_left
abbrev uM:=@pow_le_pow_right₀
abbrev uP:=@isClosed_tsupport
abbrev uQ:=@isCompact_Icc
abbrev uS:=@abs_sub_le
abbrev uU:=@min_le_right
abbrev g3:=@min_le_left
abbrev g4:=@closure_minimal
abbrev g5:=@isOpen_lt
abbrev vX:=@zero_lt_one
abbrev vY:=@le_of_not_gt
abbrev j6:=@mul_inv_cancel₀
abbrev j7:=@div_mul_cancel₀
abbrev j8:=@inv_mul_cancel₀
abbrev j9:=@norm_eq_abs
abbrev jA:=@isClosed_le
abbrev jB:=@nsmul_eq_mul
abbrev jC:=@measurableSet_Ioo
abbrev jD:=@sq_pos_of_pos
abbrev jE:=@mul_le_of_le_one_left
abbrev jF:=@zero_mul
abbrev jG:=@div_le_iff₀
abbrev jH:=@norm_smul
abbrev jJ:=@sub_zero
abbrev jK:=@smul_eq_mul
abbrev jL:=@lt_of_not_ge
abbrev jM:=@tendsto_const_nhds
abbrev jN:=@isClosed_closure
abbrev jP:=@sub_nonneg
abbrev jQ:=@sub_le_self
abbrev jR:=@sub_add_cancel
abbrev jS:=@sub_pos
abbrev jT:=@neg_le_neg
abbrev jU:=@sub_eq_add_neg
abbrev jV:=@add_sub_cancel_left
abbrev jW:=@mul_le_of_le_one_right
abbrev jX:=@div_le_one_of_le₀
abbrev jY:=@add_lt_add_of_le_of_lt
abbrev jZ:=@le_add_of_le_of_nonneg
abbrev f6:=@one_div_pos
abbrev f7:=@div_le_self
abbrev f8:=@inv_le_one_of_one_le₀
abbrev k1:=@le_of_eq
abbrev k2:=@lt_add_of_pos_right
noncomputable section
abbrev pL:=PLift
abbrev E2:=EuclideanSpace ℝ (Fin 2)
lemma aB:(0:ℝ)<5:=by norm_num
lemma ao(k:ℕ):(0:ℝ)<(5:ℝ)^k:=pow_pos aB k
lemma cV:(1:ℝ)≤5:=by norm_num
lemma aV:(0:ℝ)<2:=by norm_num
lemma er:(1:ℝ)≤2:=by norm_num
lemma cd:(0:ℝ)<4:=by norm_num
lemma cK:(0:ℝ)<16:=by norm_num
lemma bP(k:ℕ):(0:ℝ)<(2:ℝ)^k:=pow_pos aV k
lemma cU(k:ℕ):(0:ℝ)<(4:ℝ)^k:=pow_pos cd k
lemma dZ(k:ℕ):(5:ℝ)^k≠0:=(ao k).ne'
lemma bz{a:ℝ}(h:0≤ a):0≤ a⁻¹:=inv_nonneg.mpr h
lemma dH(a b:ℝ):|a-b| = |b-a|:=abs_sub_comm a b
lemma bn{k:ℕ}:(0:ℝ)≤((5:ℝ)^k)⁻¹:=bz (ao k).le
lemma ds{n:ℕ}:(0:ℝ)<(n:ℝ)+1:=Nat.cast_add_one_pos n
lemma dt{n:ℕ}:(0:ℝ)≤(n:ℝ)+1:=ds.le
lemma bf{a:ℝ}(h:1≤ a):0≤ a:=uZ.trans h
lemma dw:(0:ℝ)<3:=by norm_num
lemma lp:(0:ℝ)≤(7:ℝ)⁻¹:=by norm_num
lemma kp{k:ℕ}:(0:ℝ)≤((5:ℝ)/7)^k:=pow_nonneg (by norm_num) k
lemma du{a b c:ℝ}(p:0≤ a)(q:0≤ b)(r:0≤ c):0≤ a*b*c:=uN (uN p q) r
lemma bJ{g:ℕ}:0<4*7^g:=Nat.mul_pos (vK 3) (Nat.pow_pos (vK 6))
lemma km{X:Type*}[TopologicalSpace X]{f g:X→ℝ}(a:Continuous f)(b:Continuous g):Continuous (fun x:X=>(WithLp.toLp 2 ![f x,g x]:E2)):=(PiLp.continuous_toLp 2 _).comp (continuous_pi (Fin.cases a (Fin.cases b fun i=>Fin.elim0 i)))
lemma eL(i:Fin 2):Continuous (fun x:E2=>x i):=(wP i:E2 →L[ℝ] ℝ).continuous
open OMA.S_mo_216128 renaming gradientVec → gV, traceDist → tD, SobolevRep → SR, IsTest → IT
open _root_.Finset renaming range → yR, Icc → y3, sum_insert → ySI, sum_singleton → ySS, sum_range_zero → ySZ, sum_range_succ' → ySR, sum_sub_distrib → ySD, sum_empty → ySE, sum_neg_distrib → ySN, sum_div → ySV, sum_subset → ySB, filter_subset → yFS, subset_univ → ySU, sum_eq_single → ySQ, sum_sigma → ySG, sum_image → ySM, sum_comm → ySC, sum_fiberwise_of_maps_to → ySF, univ → yUV, induction_on → yIN, disjoint_left → yDL, mem_symmDiff → yMD, measurableSet_biUnion → yMB
open ENNReal renaming ofReal → yO, tsum_le_of_sum_range_le → yTR, ofReal_le_ofReal_iff → yOI, toReal_mono → yTM, tsum_le_tsum → yTT, ofReal_toReal → yOT, toReal_mul → yTU, toReal_natCast → yTN
open intervalIntegral renaming integral_eq_sub_of_hasDerivAt → yID, abs_integral_le_integral_abs → yIA, integral_of_le → yIL
open MeasureTheory renaming abs_integral_le_integral_abs → yAI
open Real renaming smoothTransition → yS, enorm_eq_ofReal_abs → yEA, enorm_eq_ofReal → yER, sqrt_le_sqrt → yQL, volume_Ioo → yVI
open MeasureTheory renaming memLp_one_iff_integrable → yL, IntegrableOn → yI, Integrable → yJ, integrable_finsetSum → yIF, integral_finsetSum → yIS, setIntegral_mono_on → yMO, ofReal_integral_eq_lintegral_ofReal → yOL, integral_indicator → yII, lintegral_finsetSum → yLF, setLIntegral_mono' → yLM, integrableOn_const → yIC, setIntegral_const → ySX, tendsto_integral_of_dominated_convergence → yDC
lemma yP{α:Type*}{ι:Sort*}{x:α}{s:ι→Set α}:(x∈iUnion s)↔∃ i,x∈s i:=Set.mem_iUnion
lemma y1{α M:Type*}[Zero M]{s:Set α}{a:α}(h:a∉s)(f:α→ M):s.indicator f a=0:=indicator_of_notMem h f
lemma y2{α M:Type*}[Zero M]{s:Set α}{a:α}(h:a∈s)(f:α→ M):s.indicator f a=f a:=indicator_of_mem h f
lemma yM{α:Type*}[Zero α][Mul α][Preorder α][PosMulMono α]{a b c:α}(h:a≤ b)(g:0≤ c):c*a≤ c*b:=mul_le_mul_of_nonneg_left h g
lemma yN{α:Type*}[Zero α][Mul α][Preorder α][MulPosMono α]{a b c:α}(h:a≤ b)(g:0≤ c):a*c≤ b*c:=mul_le_mul_of_nonneg_right h g
lemma yD{a b c:ℝ}(h:a≤ b)(g:0≤ c):a/c≤ b/c:=v9 h g
lemma yC{α β:Type*}[TopologicalSpace α][TopologicalSpace β]{b:β}:Continuous fun _:α=>b:=continuous_const
lemma yA(a:ℝ):0≤ |a| :=abs_nonneg a
lemma yK{E:Type*}[SeminormedAddCommGroup E](x:E):0≤‖x‖:=norm_nonneg x
lemma dv{α E:Type*}[MeasurableSpace α][SeminormedAddCommGroup E]{f:α→E}{μ:Measure α}:0≤∫ x,‖f x‖ ∂μ:=integral_nonneg fun _=>yK _
lemma ko{f:E2→ℝ}{μ:Measure E2}:0≤∫ x,|f x| ∂μ:=integral_nonneg fun _=>yA _
lemma db{α:Type*}{f:α→ℝ}:0≤∑' x,|f x|:=tsum_nonneg fun _=>yA _
lemma yB{X:Type*}[TopologicalSpace X]{s:Set X}:s⊆closure s:=subset_closure
lemma pW:(⊤:ℕ∞)≠0:=ENat.top_ne_zero
lemma b8:((⊤:ℕ∞):WithTop ℕ∞)≠0:=WithTop.coe_ne_zero.mpr pW
lemma fz{a b:ℤ}(h:a≤ b):a-1≤ b-1:=Int.sub_le_sub_right h 1
lemma fx{a b:ℤ}(h:a≤ b):a-1≤ b:=(Int.sub_le_self a uZ).trans h
lemma lm:(0:ℝ)≤3:=by norm_num
lemma e7:(1:ℝ)≤4:=by norm_num
lemma cm:(0:ℝ)≤9/4:=by norm_num
lemma pZ:(0:ℝ)≤2/3:=by norm_num
lemma cL:(0:ℝ)<1/2:=by norm_num
lemma pX:(2:ℝ)≤4:=by norm_num
lemma gk:(3:ℝ)≤4:=by norm_num
lemma gj{f:E2→ℝ}{y:E2}(h:∀ z,f y≤ f z):gV f y=0:=by have q:IsLocalMin f y:=vF h;ext i;change fderiv ℝ f y (single 2 i 1)=0;rw[q.fderiv_eq_zero];rfl
lemma nv{d:ℤ}(a: -1≤ d)(b:d≤1):d= -1∨d=0∨d=1:=if h:d≤0 then if k:d≤ -1 then .inl (gD k a) else .inr (.inl (gD h (Int.add_one_le_iff.mpr (jL k)))) else .inr (.inr (gD b (Int.add_one_le_iff.mpr (jL h))))
lemma nu{r:ℤ}(a:0≤ r)(b:r≤4):r=0∨r=1∨r=2∨r=3∨r=4:=if h:r≤1 then if k:r≤0 then .inl (gD k a) else .inr (.inl (gD h (Int.add_one_le_iff.mpr (jL k)))) else if k:r≤2 then .inr (.inr (.inl (gD k (Int.add_one_le_iff.mpr (jL h))))) else if m:r≤3 then .inr (.inr (.inr (.inl (gD m (Int.add_one_le_iff.mpr (jL k)))))) else .inr (.inr (.inr (.inr (gD b (Int.add_one_le_iff.mpr (jL m))))))
lemma dc{x y:ℤ}{n:ℕ}(c:ℤ)(e:(n:ℤ)=c)(a: -c≤ x-y)(b:x-y≤ c):(x-y).natAbs≤ n:=by omega
lemma fk{x y:ℤ}{n:ℕ}(c:ℤ)(e:(n:ℤ)=c)(h:(x-y).natAbs≤ n):y-c≤ x∧x≤ y+c:=by omega
lemma lB(x y:ℤ):(x-y).natAbs=(y-x).natAbs:=by rw[←Int.natAbs_neg,neg_sub]
lemma ex(x a b:ℤ):(x+a+1-(x-b)).toNat=(a+b+1).toNat:=gW Int.toNat (by ring)
lemma e9(x:ℤ):5*(x/5)≤ x∧x≤5*(x/5)+4:=by have q:(0:ℤ)<5:=by{norm_num};have e:=(gI x 5).symm;have a:=Int.emod_nonneg x q.ne';have b:=Int.le_sub_one_iff.mpr (Int.emod_lt_of_pos x q);exact⟨by linarith,by linarith⟩
lemma gn{A x:ℤ}(h:(A-x/5).natAbs≤1):5*A-5≤ x∧x≤5*A+9:=by obtain⟨a,b⟩:=fk 1 rfl h;exact⟨by omega,by omega⟩
lemma cC{x I:ℤ}(a:5*I≤ x)(b:x≤5*I+4):x/5=I:=by have q:(0:ℤ)<5:=by{norm_num};have e:=(gI x 5).symm;have r0:=Int.emod_nonneg x q.ne';have r4:=Int.le_sub_one_iff.mpr (Int.emod_lt_of_pos x q);exact gD (Int.le_of_lt_add_one (by by_contra h;linarith)) (Int.le_of_lt_add_one (by by_contra h;linarith))
lemma nL{a b q:ℤ}(h:(b-a).natAbs≤1)(h1:min a b≤ q)(h2:q≤ max a b):q=a∨q=b:=by
 obtain⟨u,v⟩:=fk 1 rfl h;rcases le_total a b with c|c
 · rw[min_eq_left c] at h1;rw[max_eq_right c] at h2;exact if e:q=a then .inl e else .inr (by omega)
 · rw[min_eq_right c] at h1;rw[max_eq_left c] at h2;exact if e:q=b then .inr e else .inl (by omega)
lemma bo{a b:ℝ}(h:a≤ b)(c:ℝ):a+c≤ b+c:=gX h le_rfl
lemma bB{a b:ℝ}(h:a≤ b)(c:ℝ):c+a≤ c+b:=gX le_rfl h
lemma cf{a b:ℝ}(h:a< b)(c:ℝ):a+c< b+c:=add_lt_add_of_lt_of_le h le_rfl
lemma dd{a b:ℝ}(h:a< b)(c:ℝ):c+a< c+b:=jY le_rfl h
lemma bU{a b x y c:ℝ}(p:a≤ x)(q:y≤ b)(e:c≤ a-b):c≤ x-y:=e.trans (uC p q)
lemma nN{a b x y c:ℝ}(p:x≤ a)(q:b≤ y)(e:a-b≤ c):x-y≤ c:=(uC p q).trans e
lemma nR{a b x y c:ℝ}(p:a≤ x)(q:b≤ y)(e:c≤ a+b):c≤ x+y:=e.trans (gX p q)
lemma gr{a b x y c:ℝ}(p:x≤ a)(q:y≤ b)(e:a+b≤ c):x+y≤ c:=(gX p q).trans e
lemma fB{x y:ℝ}(h:5*x≤5*y):x≤ y:=le_of_mul_le_mul_left h aB
lemma eQ{x y:ℝ}(h:5*x<5*y):x< y:=lt_of_mul_lt_mul_left h aB.le
lemma gq{x a b:ℝ}(h:a≤5*x)(e:b≤ a/5):b≤ x:=e.trans ((uJ aB).mpr h)
lemma gp{x a b:ℝ}(h:5*x≤ a)(e:a/5≤ b):x≤ b:=((uK aB).mpr h).trans e
lemma cD{x a b:ℝ}(h:a<5*x)(e:b≤ a/5):b< x:=uX e ((div_lt_iff₀' aB).mpr h)
lemma cM{x a b:ℝ}(h:5*x< a)(e:a/5≤ b):x< b:=uY ((lt_div_iff₀' aB).mpr h) e
lemma ec{x a b:ℝ}(h:5*x=a)(e:a/5=b):x=b:=by rw[←e,←h,mul_div_cancel_left₀ x aB.ne']
lemma nQ(x A p a b:ℝ)(h1:5*A-a≤ p)(h2:p≤5*A+b)(q1:p-1/4< x)(q2:x< p+5/4)(e1: -15≤ -a-1/4)(e2:b+5/4≤15):|x-5*A| ≤15:=abs_le.mpr ⟨gF e1 (by have r:=u6 ((u6 h1 (1/4)).trans q1.le) (5*A);rwa[show 5*A-a-1/4-5*A= -a-1/4 by ring] at r),gF (by have r:=u6 (q2.le.trans (bo h2 (5/4))) (5*A);rwa[show 5*A+b+5/4-5*A=b+5/4 by ring] at r) e2⟩
lemma lC{a b c:ℝ}(p:|a| ≤ c)(q:|b| ≤ c):a^2+b^2≤2*c^2:=by rw[two_mul,←sq_abs a,←sq_abs b];exact gX (pow_le_pow_left₀ (abs_nonneg a) p 2) (pow_le_pow_left₀ (abs_nonneg b) q 2)
lemma nP{a b c:ℝ}(ha:0≤ a)(hb:0< b)(hc:0< c):a*(b/(c*(a+1)))< b/c:=by have p:0< c*(a+1):=mul_pos hc (add_pos_of_nonneg_of_pos ha vX);rw[mul_div_assoc',div_lt_div_iff₀ p hc,show a*b*c=(b*c)*a by ring,show b*(c*(a+1))=(b*c)*(a+1) by ring];exact uL (lt_add_one a) (mul_pos hb hc)
def zu(x y:ℝ):E2:=WithLp.toLp 2 ![x,y]
def zr(s:ℕ×Finset ℕ):Prop:=∀ j∈s.2,j<2^s.1
def zs(s t:{s:ℕ×Finset ℕ // zr s}):ℝ:=let m:=max s.val.1 t.val.1;let S':=(range (2^m)).filter (fun j=>j/2^(m-s.val.1)∈s.val.2);let T':=(range (2^m)).filter (fun j=>j/2^(m-t.val.1)∈t.val.2)
 ((symmDiff S' T').card:ℝ)/(2:ℝ)^m
def ze(k:ℕ)(i j:ℤ):Set E2:={x|(i:ℝ)/(5:ℝ)^k< x 0∧x 0<((i:ℝ)+1)/(5:ℝ)^k∧(j:ℝ)/(5:ℝ)^k< x 1∧x 1<((j:ℝ)+1)/(5:ℝ)^k}
def zb(k:ℕ)(i j:ℤ):Set E2:={x|((i:ℝ)-1/4)/(5:ℝ)^k< x 0∧x 0<((i:ℝ)+5/4)/(5:ℝ)^k∧((j:ℝ)-1/4)/(5:ℝ)^k< x 1∧x 1<((j:ℝ)+5/4)/(5:ℝ)^k}
def zm(k:ℕ)(i j:ℤ)(f:E2→ℝ):ℝ:=((5:ℝ)^k)^2*∫ x in ze k i j,f x
def zg(cx cy r:ℝ)(z:E2):E2:=WithLp.toLp 2 ![cx+r*z 0,cy+r*z 1]
def zn(d:Fin 4):ℤ×ℤ:=match d.val with|0=>(1,0)|1=>(0,1)|2=>(-1,0)|_=>(0,-1)
def zk(d:Fin 4):ℤ×ℤ:=((zn d).2,-(zn d).1)
def zx(e:ℤ×ℤ×Fin 4)(c:Fin 7):ℤ×ℤ×Fin 4:=let px:=e.1;let py:=e.2.1;let d:=e.2.2;let t:=zn d;let n:=zk d;let cw:Fin 4:=⟨(d.val+3) % 4,mod_lt _ (vK 3)⟩;let ccw:Fin 4:=⟨(d.val+1) % 4,mod_lt _ (vK 3)⟩
 match c.val with
|0=>(5*px,5*py,d)
|1=>(5*px+t.1,5*py+t.2,d)
|2=>(5*px+2*t.1,5*py+2*t.2,cw)
|3=>(5*px+2*t.1+n.1,5*py+2*t.2+n.2,d)
|4=>(5*px+3*t.1+n.1,5*py+3*t.2+n.2,ccw)
|5=>(5*px+3*t.1,5*py+3*t.2,d)
|_=>(5*px+4*t.1,5*py+4*t.2,d)
def zf:(g:ℕ)→Fin (4*7^g)→ℤ×ℤ×Fin 4
|0,i=>
    match i.val with
   |0=>(0,0,⟨0,vK 3⟩)
   |1=>(1,0,⟨1,Nat.lt_succ_of_le (Nat.le_add_left 1 2)⟩)
   |2=>(1,1,⟨2,Nat.lt_succ_of_le (Nat.le_add_left 2 1)⟩)
   |_=>(0,1,⟨3,Nat.lt_succ_self 3⟩)
|g+1,i=>
    have h7:0<7:=vK 6;have hq:i.val/7<4*7^g:=Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq i.isLt
      (calc 4*(7^g*7)=4*(7*7^g):=gW (4*·) (Nat.mul_comm _ _)
       _=7*(4*7^g):=(Nat.mul_left_comm 7 4 (7^g)).symm))
    zx (zf g ⟨i.val/7,hq⟩) ⟨i.val % 7,mod_lt i.val h7⟩
def z7(g:ℕ)(i:Fin (4*7^g)):Set E2:=let e:=zf g i;let t:=zn e.2.2;let n:=zk e.2.2;let L:=((5:ℝ)^g)⁻¹
 {x|∃ s∈Ioo ((2:ℝ)/5) ((3:ℝ)/5),∃ u∈Ico (0:ℝ) ((1:ℝ)/5),x 0=((e.1:ℝ)+s*(t.1:ℝ)+u*(n.1:ℝ))*L∧x 1=((e.2.1:ℝ)+s*(t.2:ℝ)+u*(n.2:ℝ))*L}
def zo(k:ℕ):Set E2:=ze 0 0 0∪⋃ g∈range k,⋃ i:Fin (4*7^g),z7 g i
def za:Set E2:=⋃ k:ℕ,zo k
def zj:Set E2:=⋃ (d:ℕ) (j:Fin (2^(d+1))),zg (((j.val:ℝ)+1/2)/(2:ℝ)^(d+1)) (((4:ℝ)^(d+1))⁻¹)
   (((4:ℝ)^(d+1))⁻¹/16) '' za
lemma kh:min (-1:ℤ) 0= -1:=rfl
lemma kg:min (1:ℤ) 0=0:=rfl
lemma kl:(-1:ℤ)≤0:=Int.negSucc_le_zero 0
lemma kk:(0:ℤ)≤1:=Int.ofNat_le.mpr (Nat.zero_le 1)
lemma kj:(-1:ℤ)≤1:=kl.trans kk
lemma aM{a b:ℕ}(h:b< a):b< a.succ:=Nat.lt_succ_of_lt h
abbrev zS1:=@Nat.lt_succ_self
lemma cz:∀ i:Fin 2,i=⟨0,vK 1⟩∨i=⟨1,zS1 1⟩|⟨0,_⟩=>.inl rfl|⟨1,_⟩=>.inr rfl
lemma be:∀ i:Fin 4,i=⟨0,vK 3⟩∨i=⟨1,aM (aM (zS1 1))⟩∨i=⟨2,aM (zS1 2)⟩∨i=⟨3,zS1 3⟩|⟨0,_⟩=>.inl rfl|⟨1,_⟩=>.inr (.inl rfl)|⟨2,_⟩=>.inr (.inr (.inl rfl))|⟨3,_⟩=>.inr (.inr (.inr rfl))
lemma fh(i:Fin (4*7^0)):i=⟨0,vK 3⟩∨i=⟨1,aM (aM (zS1 1))⟩∨i=⟨2,aM (zS1 2)⟩∨i=⟨3,zS1 3⟩:=be i
lemma bH:∀ i:Fin 7,i=⟨0,vK 6⟩∨i=⟨1,aM (aM (aM (aM (aM (zS1 1)))))⟩∨i=⟨2,aM (aM (aM (aM (zS1 2))))⟩∨i=⟨3,aM (aM (aM (zS1 3)))⟩∨i=⟨4,aM (aM (zS1 4))⟩∨i=⟨5,aM (zS1 5)⟩∨i=⟨6,zS1 6⟩|⟨0,_⟩=>.inl rfl|⟨1,_⟩=>.inr (.inl rfl)|⟨2,_⟩=>.inr (.inr (.inl rfl))|⟨3,_⟩=>.inr (.inr (.inr (.inl rfl)))|⟨4,_⟩=>.inr (.inr (.inr (.inr (.inl rfl))))|⟨5,_⟩=>.inr (.inr (.inr (.inr (.inr (.inl rfl)))))|⟨6,_⟩=>.inr (.inr (.inr (.inr (.inr (.inr rfl)))))
lemma lH{n:ℕ}(Ω:Set (EuclideanSpace ℝ (Fin n))):IT Ω 0:=⟨uE,HasCompactSupport.zero,by simp⟩
lemma ru{n:ℕ}{Ω:Set (EuclideanSpace ℝ (Fin n))}
 {φ:EuclideanSpace ℝ (Fin n)→ℝ} (hφ:IT Ω φ):IT Ω (-φ):=⟨hφ.1.neg,hφ.2.1.neg,by simpa[tsupport] using hφ.2.2⟩
lemma o7{n:ℕ}{Ω:Set (EuclideanSpace ℝ (Fin n))}
 {φ ψ:EuclideanSpace ℝ (Fin n)→ℝ} (hφ:IT Ω φ) (hψ:IT Ω ψ):IT Ω (φ+ψ):=⟨hφ.1.add hψ.1,hφ.2.1.add hψ.2.1,(tsupport_add φ ψ).trans (union_subset hφ.2.2 hψ.2.2)⟩
lemma lJ{n:ℕ}{Ω₁ Ω₂:Set (EuclideanSpace ℝ (Fin n))}
 {φ:EuclideanSpace ℝ (Fin n)→ℝ} (hφ:IT Ω₁ φ) (h:Ω₁⊆Ω₂):IT Ω₂ φ :=⟨hφ.1,hφ.2.1,hφ.2.2.trans h⟩
lemma gw{n:ℕ}{φ:EuclideanSpace ℝ (Fin n)→ℝ}
 {x:EuclideanSpace ℝ (Fin n)} (hx:x∉tsupport φ):fderiv ℝ φ x=0:=by
 have h0:φ=ᶠ[nhds x] 0:=Filter.eventuallyEq_iff_exists_mem.2
  ⟨(tsupport φ)ᶜ,(uP φ).isOpen_compl.mem_nhds hx,fun _ hy=>uI hy⟩
 simpa using h0.fderiv_eq
lemma lD{n:ℕ}{φ:EuclideanSpace ℝ (Fin n)→ℝ}
 {x:EuclideanSpace ℝ (Fin n)} (hx:x∉tsupport φ):gV φ x=0:=by
 ext i;simp[gV,gw hx]
lemma dA{n:ℕ}{φ:EuclideanSpace ℝ (Fin n)→ℝ}
 (hφ:ContDiff ℝ 1 φ) (i:Fin n):Continuous (fun x=>fderiv ℝ φ x (single 2 i 1)):=(hφ.continuous_fderiv one_ne_zero).clm_apply yC
lemma gv{n:ℕ}{φ:EuclideanSpace ℝ (Fin n)→ℝ}
 (hφ:HasCompactSupport φ) (i:Fin n):HasCompactSupport (fun x=>fderiv ℝ φ x (single 2 i 1)):=gS hφ fun _ hx=>by_contra fun h=>hx (by simp[gw h])
lemma fC{n:ℕ}{φ:EuclideanSpace ℝ (Fin n)→ℝ}
 (hφ:ContDiff ℝ 1 φ):Continuous (gV φ):=(PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=>dA hφ i)
lemma nS{n:ℕ}{φ:EuclideanSpace ℝ (Fin n)→ℝ}
 (hφ:HasCompactSupport φ):HasCompactSupport (gV φ):=gS hφ fun _ hx=>by_contra fun h=>hx (lD h)
lemma co{n:ℕ}{Ω:Set (EuclideanSpace ℝ (Fin n))}{p:ℝ≥0∞}
 {φ:EuclideanSpace ℝ (Fin n)→ℝ} (hφ:IT Ω φ):MemLp φ p (vV.restrict Ω)∧MemLp (gV φ) p (vV.restrict Ω):=⟨(hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1).restrict Ω,((fC (hφ.1.of_le (by simp))).memLp_of_hasCompactSupport
   (nS hφ.2.1)).restrict Ω⟩
lemma ro{n:ℕ}(x:EuclideanSpace ℝ (Fin n)):gV (0:EuclideanSpace ℝ (Fin n)→ℝ) x=0:=by
 ext i;simp[gV]
lemma rq{n:ℕ}(φ:EuclideanSpace ℝ (Fin n)→ℝ)
 (x:EuclideanSpace ℝ (Fin n)):gV (-φ) x= -gV φ x:=by
 ext i;change fderiv ℝ (-φ) x (single 2 i 1)= -fderiv ℝ φ x (single 2 i 1);rw[fderiv_neg];rfl
lemma nU{n:ℕ}{φ ψ:EuclideanSpace ℝ (Fin n)→ℝ}
 (hφ:Differentiable ℝ φ) (hψ:Differentiable ℝ ψ) (x:EuclideanSpace ℝ (Fin n)):gV (φ+ψ) x=gV φ x+gV ψ x:=by
 ext i;simp[gV,fderiv_add (hφ x) (hψ x)]
lemma eJ{n:ℕ}(v:EuclideanSpace ℝ (Fin n))(i:Fin n): |v i| ≤‖v‖:=by
 simpa using PiLp.norm_apply_le v i
lemma mP(v:E2):‖v‖≤ |v 0| + |v 1| :=by
 have hv:v=v 0•(single 2 0 (1:ℝ):E2)+v 1•single 2 1 1:=by ext i;(rcases cz i with rfl|rfl)<;>simp
 conv_lhs=>rw[hv]
 refine(norm_add_le _ _).trans ?_
 simp[jH,PiLp.norm_single]
lemma kx{Ω:Set E2}
 {g:E2→E2}
 (hg:yI g Ω vV)(i:Fin 2):yI (fun x=>(g x) i) Ω vV:=(wP i:E2 →L[ℝ] ℝ).integrable_comp hg
lemma de{Ω:Set E2}
 {g b:E2→ℝ}(hg:yI g Ω vV)
 (hb:Continuous b)(a:HasCompactSupport b):yI (fun x=>g x*b x) Ω vV:=by
 obtain⟨C,hC⟩:=a.exists_bound_of_continuous hb
 refine(hg.norm.mul_const C).mono' (hg.aestronglyMeasurable.mul hb.aestronglyMeasurable)
  (vF fun x=>?_)
 rw[norm_mul];exact yM (hC x) (yK _)
lemma kt{F:Type*}[NormedAddCommGroup F]
 {Ω:Set E2} {f:E2→ F}
 (hf:yI f Ω vV):(eLpNorm f 1 (vV.restrict Ω)).toReal=∫ x in Ω,‖f x‖:=by
 rw[eLpNorm_one_eq_lintegral_enorm,←integral_norm_eq_lintegral_enorm hf.aestronglyMeasurable]
lemma zV{Ω:Set E2}(u:SR Ω 1):yI u.val.1 Ω vV:=yL.1 u.property.1
lemma z8{Ω:Set E2}(u:SR Ω 1):yI u.val.2 Ω vV:=yL.1 u.property.2.1
lemma p8{Ω:Set E2}
 (u v:SR Ω 1):MemLp (fun x=>u.val.1 x-v.val.1 x) 1 (vV.restrict Ω)∧MemLp (fun x=>u.val.2 x-v.val.2 x) 1 (vV.restrict Ω)∧∀(φ:E2→ℝ),IT Ω φ→∀ i:Fin 2,(∫ x in Ω,(u.val.1 x-v.val.1 x)*fderiv ℝ φ x (single 2 i 1))= -(∫ x in Ω,((u.val.2 x-v.val.2 x) i)*φ x):=by
 refine⟨u.property.1.sub v.property.1,u.property.2.1.sub v.property.2.1,fun φ hφ i=>?_⟩
 have b:=dA (hφ.1.of_le (by simp)) i;have a:=gv hφ.2.1 i;have f:=de (zV u) b a;have d:=de (zV v) b a;have e:=de (kx (z8 u) i) hφ.1.continuous hφ.2.1;have c:=de (kx (z8 v) i) hφ.1.continuous hφ.2.1;simp_rw[sub_mul,PiLp.sub_apply,sub_mul];rw[integral_sub f d,integral_sub e c,u.property.2.2 φ hφ i,v.property.2.2 φ hφ i];ring
def zw{Ω:Set E2}
 (u v:SR Ω 1):SR Ω 1:=⟨(fun x=>u.val.1 x-v.val.1 x,fun x=>u.val.2 x-v.val.2 x),p8 u v⟩
def zt(a b:ℝ):E2:=WithLp.toLp 2 ![a,b]
def ck:ℝ×ℝ ≃ᵐ E2:=(MeasurableEquiv.finTwoArrow (α:=ℝ)).symm.trans
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.toMeasurableEquiv
lemma ke(p:ℝ×ℝ):ck p=zt p.1 p.2:=by ext i;(rcases cz i with rfl|rfl)<;>simp[ck,zt]
lemma eT:MeasurePreserving ck (vV.prod vV) vV:=by
 have a:(ck:ℝ×ℝ→E2)=WithLp.toLp 2∘(MeasurableEquiv.finTwoArrow (α:=ℝ)).symm:=by
  ext p i;(rcases cz i with rfl|rfl)<;>simp[ck]
 rw[a];exact(PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
lemma ku(b:ℝ):Continuous (fun t:ℝ=>zt t b):=km continuous_id yC
lemma eR(a:ℝ):Continuous (fun s:ℝ=>zt a s):=km yC continuous_id
def o9:pL (∀{F:E2→ℝ}{a b:ℝ},DifferentiableAt ℝ F (zt a b) → HasDerivAt (fun t=>F (zt t b)) (fderiv ℝ F (zt a b) (single 2 0 1)) a):=⟨fun {F} {a} {b} hF=>by
 let e0:E2:=single 2 0 1;let e1:E2:=single 2 1 1;have c:(fun t:ℝ=>zt t b)=fun t:ℝ=>t•e0+b•e1:=by ext t i;(rcases cz i with rfl|rfl)<;>simp[zt,e0,e1]
 have hp:HasDerivAt (fun t:ℝ=>zt t b) e0 a:=by rw[c];simpa using ((hasDerivAt_id a).smul_const e0).add_const (b•e1)
 exact hF.hasFDerivAt.comp_hasDerivAt a hp⟩
def o8:pL (∀{F:E2→ℝ}{a b:ℝ},DifferentiableAt ℝ F (zt a b) → HasDerivAt (fun s=>F (zt a s)) (fderiv ℝ F (zt a b) (single 2 1 1)) b):=⟨fun {F} {a} {b} hF=>by
 let e0:E2:=single 2 0 1;let e1:E2:=single 2 1 1;have c:(fun s:ℝ=>zt a s)=fun s:ℝ=>a•e0+s•e1:=by ext s i;(rcases cz i with rfl|rfl)<;>simp[zt,e0,e1]
 have hp:HasDerivAt (fun s:ℝ=>zt a s) e1 b:=by rw[c];simpa using ((hasDerivAt_id b).smul_const e1).const_add (a•e0)
 exact hF.hasFDerivAt.comp_hasDerivAt b hp⟩
def rx:pL (∀{F:E2→ℝ},ContDiff ℝ 1 F → HasCompactSupport F → ∀(i:Fin 2),(∫ x:E2,fderiv ℝ F x (single 2 i 1))=0):=⟨fun {F} hF m i=>by
 let g:E2→ℝ:=fun x=>fderiv ℝ F x (single 2 i 1)
 have h:yJ g vV:=(dA hF i).integrable_of_hasCompactSupport
   (gv m i)
 have d:yJ (g∘ck) (vV.prod vV):=(eT.integrable_comp_emb ck.measurableEmbedding).2 h;obtain⟨eC,dR⟩:=m.isCompact.isBounded.subset_ball (0:E2);let R:ℝ:=max eC 1;have c:0< R:=uY vX (uR _ _);have j:tsupport F⊆ball 0 R:=dR.trans (Metric.ball_subset_ball (uF eC 1));have e:∀ x,R≤‖x‖→ F x=0∧fderiv ℝ F x=0:=fun x hx=>by
  have k:x∉tsupport F:=fun hm=>not_lt_of_ge hx (by simpa[dist_zero_right] using j hm)
  exact⟨uI k,gw k⟩
 have l:∀ t:ℝ,t∉Ioc (-R) R→ R≤ |t| :=fun t ht=>by
  rw[mem_Ioc,not_and_or,not_lt,not_le] at ht;rcases ht with ht|ht
  · rw[abs_of_nonpos (ht.trans (neg_nonpos.mpr c.le))];exact le_neg.mp ht
  · exact ht.le.trans (le_abs_self t)
 change (∫ x,g x)=0;rw[←eT.integral_comp' g];have f:Differentiable ℝ F:=hF.differentiable one_ne_zero
 rcases cz i with rfl|rfl
 · rw[show (∫ p,g (ck p) ∂vV.prod vV)=∫ p,(g∘ck) p ∂vV.prod vV from rfl,integral_prod_symm _ d]
   refine gB (vF fun b=>?_)
   change (∫ a:ℝ,fderiv ℝ F (zt a b) (single 2 0 1))=0
   have h1:(∫ a:ℝ,fderiv ℝ F (zt a b) (single 2 0 1))=∫ a in Ioc (-R) R,fderiv ℝ F (zt a b) (single 2 0 1):=(uD fun a ha=>by
     rw[(e _ ((l a ha).trans (by simpa[zt] using eJ (zt a b) 0))).2]
     rfl).symm
   rw[h1,←yIL ((neg_nonpos.mpr c.le).trans c.le),yID (fun a _=>o9.1 (f _))
     (((dA hF 0).comp (ku b)).intervalIntegrable _ _),(e (zt R b) (by simpa[zt,uW c] using eJ (zt R b) 0)).1,(e (zt (-R) b) (by simpa[zt,uW c] using eJ (zt (-R) b) 0)).1,sub_self]
 · rw[show (∫ p,g (ck p) ∂vV.prod vV)=∫ p,(g∘ck) p ∂vV.prod vV from rfl,integral_prod _ d]
   refine gB (vF fun a=>?_)
   change (∫ b:ℝ,fderiv ℝ F (zt a b) (single 2 1 1))=0
   have h1:(∫ b:ℝ,fderiv ℝ F (zt a b) (single 2 1 1))=∫ b in Ioc (-R) R,fderiv ℝ F (zt a b) (single 2 1 1):=(uD fun b hb=>by
     rw[(e _ ((l b hb).trans (by simpa[zt] using eJ (zt a b) 1))).2]
     rfl).symm
   rw[h1,←yIL ((neg_nonpos.mpr c.le).trans c.le),yID (fun b _=>o8.1 (f _))
     (((dA hF 1).comp (eR a)).intervalIntegrable _ _),(e (zt a R) (by simpa[zt,uW c] using eJ (zt a R) 1)).1,(e (zt a (-R)) (by simpa[zt,uW c] using eJ (zt a (-R)) 1)).1,sub_self]⟩
lemma nX(Ω:Set E2)
 (hΩ:IsOpen Ω) (f:E2→ℝ) (hf:ContDiffOn ℝ ∞ f Ω)
 (k:yI f Ω vV)(j:yI (gV f) Ω vV):MemLp f 1 (vV.restrict Ω)∧MemLp (gV f) 1 (vV.restrict Ω)∧∀(ψ:E2→ℝ),IT Ω ψ→∀ i:Fin 2,(∫ x in Ω,f x*fderiv ℝ ψ x (single 2 i 1))= -(∫ x in Ω,(gV f x) i*ψ x):=by
 refine⟨yL.2 k,yL.2 j,fun ψ hψ i=>?_⟩
 let F:E2→ℝ:=fun x=>f x*ψ x
 have a:ContDiff ℝ ∞ F:=contDiff_iff_contDiffAt.2 fun x=>by
  by_cases hx:x∈Ω
  · exact(hf.contDiffAt (hΩ.mem_nhds hx)).mul hψ.1.contDiffAt
  · have b:x∉tsupport ψ:=fun hm=>hx (hψ.2.2 hm)
    exact contDiffAt_const (c:=(0:ℝ)).congr_of_eventuallyEq
     (Filter.eventuallyEq_iff_exists_mem.2
      ⟨(tsupport ψ)ᶜ,(uP ψ).isOpen_compl.mem_nhds b,fun y hy=>by simp[F,uI hy]⟩)
 have d:HasCompactSupport F:=gS hψ.2.1
  ((Function.support_mul_subset_right f ψ).trans (subset_tsupport ψ))
 have e:(∫ x in Ω,fderiv ℝ F x (single 2 i 1))=0:=by
  rw[uD fun x hx=>by
   have b:x∉tsupport F:=fun hm=>hx (hψ.2.2 ((closure_mono (Function.support_mul_subset_right f ψ)) hm))
   simp[gw b]]
  exact rx.1 (a.of_le (by simp)) d i
 have g:∀ x∈Ω,fderiv ℝ F x (single 2 i 1)=f x*fderiv ℝ ψ x (single 2 i 1)+(gV f x) i*ψ x:=fun x hx=>by
  have n:=(hf.contDiffAt (hΩ.mem_nhds hx)).differentiableAt b8;have hdψ:DifferentiableAt ℝ ψ x:=hψ.1.differentiable b8 x;change fderiv ℝ (f*ψ) x (single 2 i 1)=_;rw[(n.hasFDerivAt.mul hdψ.hasFDerivAt).fderiv];simp[gV,gG]
 have m:=de k (dA (hψ.1.of_le (by simp)) i)
  (gv hψ.2.1 i)
 have l:=de (kx j i) hψ.1.continuous hψ.2.1;rw[vC hΩ.measurableSet g,vA m l] at e;exact eq_neg_of_add_eq_zero_left e
def pR(Ω:Set E2)
 (hΩ:IsOpen Ω) (f:E2→ℝ) (hf:ContDiffOn ℝ ∞ f Ω)
 (b:yI f Ω vV)(a:yI (gV f) Ω vV):SR Ω 1:=⟨(f,gV f),nX Ω hΩ f hf b a⟩
lemma p7(Ω:Set E2)
 (hΩ:IsOpen Ω) (φ:E2→ℝ) (hφ:IT Ω φ):MemLp φ 1 (vV.restrict Ω)∧MemLp (gV φ) 1 (vV.restrict Ω)∧∀(ψ:E2→ℝ),IT Ω ψ→∀ i:Fin 2,(∫ x in Ω,φ x*fderiv ℝ ψ x (single 2 i 1))= -(∫ x in Ω,(gV φ x) i*ψ x):=nX Ω hΩ φ hφ.1.contDiffOn
  (yL.1 (co hφ).1)
  (yL.1 (co hφ).2)
def zG(Ω:Set E2)
 (hΩ:IsOpen Ω) (φ:E2→ℝ) (hφ:IT Ω φ):SR Ω 1:=⟨(φ,gV φ),p7 Ω hΩ φ hφ⟩
lemma mN{n:ℕ}{Ω:Set (EuclideanSpace ℝ (Fin n))}{p:ℝ≥0∞}
 (u v:SR Ω p){φ:EuclideanSpace ℝ (Fin n)→ℝ}(hφ:IT Ω φ):tD u v≤(eLpNorm (fun x=>u.val.1 x-v.val.1 x - φ x) p (vV.restrict Ω)).toReal+(eLpNorm (fun x=>u.val.2 x-v.val.2 x-gV φ x) p
    (vV.restrict Ω)).toReal:=csInf_le ⟨0,fun _ ⟨_,_,hr⟩=>hr▸uT wR wR⟩
  ⟨φ,hφ,rfl⟩
lemma mM{Ω:Set E2}
 (u v:SR Ω 1){φ:E2→ℝ}(hφ:IT Ω φ):tD u v≤(∫ x in Ω,|u.val.1 x-v.val.1 x - φ x|)+∫ x in Ω,‖u.val.2 x-v.val.2 x-gV φ x‖:=by
 have h1:yI (fun x=>u.val.1 x-v.val.1 x - φ x) Ω vV:=((zV u).sub (zV v)).sub (yL.1 (co hφ).1);have h2:yI (fun x=>u.val.2 x-v.val.2 x-gV φ x) Ω vV:=((z8 u).sub (z8 v)).sub (yL.1 (co hφ).2);simpa[kt h1,kt h2] using
  mN u v hφ
lemma o0{Ω:Set E2}
 (u v:SR Ω 1){c:ℝ}
 (hc:∀ φ,IT Ω φ→ c≤(∫ x in Ω,|u.val.1 x-v.val.1 x - φ x|)+∫ x in Ω,‖u.val.2 x-v.val.2 x-gV φ x‖):c≤ tD u v:=by
 refine le_csInf ⟨_,0,lH Ω,rfl⟩ ?_
 rintro _ ⟨φ,hφ,rfl⟩
 have h1:yI (fun x=>u.val.1 x-v.val.1 x - φ x) Ω vV:=((zV u).sub (zV v)).sub (yL.1 (co hφ).1);have h2:yI (fun x=>u.val.2 x-v.val.2 x-gV φ x) Ω vV:=((z8 u).sub (z8 v)).sub (yL.1 (co hφ).2);simpa[kt h1,kt h2] using hc φ hφ
lemma rr{Ω:Set E2}
 (u v:SR Ω 1){ε:ℝ}(hε:0 < ε):∃ φ,IT Ω φ∧(∫ x in Ω,|u.val.1 x-v.val.1 x - φ x|)+(∫ x in Ω,‖u.val.2 x-v.val.2 x-gV φ x‖)< tD u v+ε:=by
 by_contra h
 push Not at h;exact not_le_of_gt (k2 _ hε) (o0 u v h)
lemma ns{n:ℕ}{Ω:Set (EuclideanSpace ℝ (Fin n))}
 (hΩ:IsOpen Ω) {p:ℝ≥0∞} (u v:SR Ω p):0≤ tD u v:=by
 have _:=hΩ.measurableSet;exact Real.sInf_nonneg fun _ ⟨_,_,hr⟩=>hr▸uT wR wR
lemma nq{n:ℕ}{Ω:Set (EuclideanSpace ℝ (Fin n))}
 (hΩ:IsOpen Ω) {p:ℝ≥0∞} (u v:SR Ω p):tD u v=tD v u:=by
 have _:=hΩ.measurableSet;have c:∀ a b:SR Ω p,{r:ℝ|∃ φ,IT Ω φ ∧r=(eLpNorm (fun x=>a.val.1 x-b.val.1 x - φ x) p (vV.restrict Ω)).toReal+(eLpNorm (fun x=>a.val.2 x-b.val.2 x-gV φ x) p
     (vV.restrict Ω)).toReal}⊆
  {r:ℝ|∃ φ,IT Ω φ ∧r=(eLpNorm (fun x=>b.val.1 x-a.val.1 x - φ x) p (vV.restrict Ω)).toReal+(eLpNorm (fun x=>b.val.2 x-a.val.2 x-gV φ x) p
     (vV.restrict Ω)).toReal}:=by
  rintro a b _ ⟨φ,hφ,rfl⟩
  refine⟨-φ,ru hφ,?_⟩
  have h1:(fun x=>b.val.1 x-a.val.1 x-(-φ) x)= -(fun x=>a.val.1 x-b.val.1 x - φ x):=by ext x;simp;ring
  have h2:(fun x=>b.val.2 x-a.val.2 x-gV (-φ) x)= -(fun x=>a.val.2 x-b.val.2 x-gV φ x):=by
   ext x i;simp[rq];ring
  rw[h1,h2,eLpNorm_neg,eLpNorm_neg]
 exact gW sInf (Subset.antisymm (c u v) (c v u))
lemma nW{α F:Type*}[MeasurableSpace α][NormedAddCommGroup F]
 {μ:Measure α} {p:ℝ≥0∞} (hp:1≤ p) {f g:α→ F}
 (hf:MemLp f p μ)(hg:MemLp g p μ):(eLpNorm (f+g) p μ).toReal≤(eLpNorm f p μ).toReal+(eLpNorm g p μ).toReal:=by
 rw[←ENNReal.toReal_add hf.eLpNorm_lt_top.ne hg.eLpNorm_lt_top.ne];exact yTM (ENNReal.add_ne_top.2 ⟨hf.eLpNorm_lt_top.ne,hg.eLpNorm_lt_top.ne⟩)
  (eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable hp)
lemma zM{n:ℕ}{Ω:Set (EuclideanSpace ℝ (Fin n))}
 (hΩ:IsOpen Ω) {p:ℝ≥0∞} (hp:1≤ p) (c:p < ⊤)
 (u v w:SR Ω p):tD u w≤ tD u v+tD v w:=by
 have _:=hΩ.measurableSet;have _:=c.ne;have f:∀ a b:SR Ω p,({r:ℝ|∃ φ,IT Ω φ ∧r=(eLpNorm (fun x=>a.val.1 x-b.val.1 x - φ x) p (vV.restrict Ω)).toReal+(eLpNorm (fun x=>a.val.2 x-b.val.2 x-gV φ x) p
     (vV.restrict Ω)).toReal}).Nonempty:=fun _ _=>⟨_,0,lH Ω,rfl⟩
 rw[←sub_le_iff_le_add'];refine le_csInf (f v w) ?_
 rintro _ ⟨φ₂,hφ₂,rfl⟩
 rw[sub_le_iff_le_add',←sub_le_iff_le_add];refine le_csInf (f u v) ?_
 rintro _ ⟨φ₁,hφ₁,rfl⟩
 rw[sub_le_iff_le_add]
 refine(mN u w (o7 hφ₁ hφ₂)).trans ?_
 have e:(fun x=>u.val.1 x-w.val.1 x-(φ₁+φ₂) x)=(u.val.1-v.val.1 - φ₁)+(v.val.1-w.val.1 - φ₂):=by
  ext x;simp;ring
 have d:(fun x=>u.val.2 x-w.val.2 x-gV (φ₁+φ₂) x)=(u.val.2-v.val.2-gV φ₁)+(v.val.2-w.val.2-gV φ₂):=by
  ext x i;rw[nU (hφ₁.1.differentiable b8) (hφ₂.1.differentiable b8)];simp only[Pi.add_apply,Pi.sub_apply,PiLp.add_apply,PiLp.sub_apply];ring
 have h1:=nW hp
  ((u.property.1.sub v.property.1).sub (co hφ₁).1)
  ((v.property.1.sub w.property.1).sub (co hφ₂).1)
 have h2:=nW hp
  ((u.property.2.1.sub v.property.2.1).sub (co hφ₁).2)
  ((v.property.2.1.sub w.property.2.1).sub (co hφ₂).2)
 rw[e,d]
 exact(gX h1 h2).trans_eq (by
  change (eLpNorm (fun x=>u.val.1 x-v.val.1 x - φ₁ x) p (vV.restrict Ω)).toReal+(eLpNorm (fun x=>v.val.1 x-w.val.1 x - φ₂ x) p (vV.restrict Ω)).toReal+((eLpNorm (fun x=>u.val.2 x-v.val.2 x-gV φ₁ x) p
    (vV.restrict Ω)).toReal+(eLpNorm (fun x=>v.val.2 x-w.val.2 x-gV φ₂ x) p
     (vV.restrict Ω)).toReal)=_
  ring)
def bV(δ:ℝ)(hδ:0 < δ):ContDiffBump (0:E2) where
 rIn:=δ/2
 rOut:=δ
 rIn_pos:=half_pos hδ
 rIn_lt_rOut:=half_lt_self hδ
def aZ(δ:ℝ)(hδ:0 < δ):E2→ℝ:=(bV δ hδ).normed vV
def zR{F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
 (δ:ℝ) (hδ:0 < δ) (g:E2→ F)
 (x:E2):F:=∫ y,aZ δ hδ (x-y)•g y
lemma kA{δ:ℝ}(hδ:0 < δ){z:E2}
 (hz:δ≤‖z‖):aZ δ hδ z=0:=by
 by_contra bm
 have hm:z∈Function.support (aZ δ hδ):=bm;rw[aZ,(bV δ hδ).support_normed_eq,bV,mem_ball,dist_zero_right] at hm;exact not_le_of_gt hm hz
lemma od{F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
 {δ:ℝ} (hδ:0 < δ) (g:E2→ F):zR δ hδ g=MeasureTheory.convolution (aZ δ hδ) g
  (lsmul ℝ ℝ) vV:=by
 ext x;simp only[zR,MeasureTheory.convolution,ContinuousLinearMap.lsmul_apply]
 simpa[sub_sub_cancel] using
  (integral_sub_left_eq_self (fun y=>aZ δ hδ (x-y)•g y) vV x).symm
lemma kz{F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
 {δ:ℝ} (hδ:0 < δ) {g:E2→ F} (hg:yJ g vV):ContDiff ℝ ∞ (zR δ hδ g):=by
 rw[od hδ g]
 exact(bV δ hδ).hasCompactSupport_normed.contDiff_convolution_left
  (lsmul ℝ ℝ) (bV δ hδ).contDiff_normed hg.locallyIntegrable
lemma gx{F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
 {δ:ℝ} (hδ:0 < δ) {g:E2→ F} (hg:yJ g vV)
 (x:E2):yJ (fun y=>aZ δ hδ (x-y)•g y) vV:=by
 have hk:Continuous (aZ δ hδ):=((bV δ hδ).contDiff_normed (n:=⊤)).continuous;obtain⟨C,hC⟩:=(bV δ hδ).hasCompactSupport_normed.exists_bound_of_continuous hk
 refine(hg.norm.const_mul C).mono'
  ((hk.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.smul
   hg.aestronglyMeasurable)
  (vF fun y=>?_)
 rw[jH];exact yN (hC (x-y)) (yK _)
lemma mL{F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
 {δ:ℝ} (hδ:0 < δ) {g:E2→ F} (hg:yJ g vV)
 {A:Set E2}(hA:MeasurableSet A):(∫⁻ x in A,‖zR δ hδ g x‖ₑ)≤∫⁻ y in (⋃ x∈A,ball x δ),‖g y‖ₑ:=by
 let B:Set E2:=⋃ x∈A,ball x δ;have hB:MeasurableSet B:=(isOpen_biUnion fun x _=>Metric.isOpen_ball).measurableSet;have a:∀ z,0≤ aZ δ hδ z:=(bV δ hδ).nonneg_normed;have b:Continuous (aZ δ hδ):=((bV δ hδ).contDiff_normed (n:=⊤)).continuous
 have c:∀ x∈A,‖zR δ hδ g x‖ₑ ≤∫⁻ y in B,ofReal (aZ δ hδ (x-y))*‖g y‖ₑ:=fun x hx=>by
  refine(enorm_integral_le_lintegral_enorm _).trans ?_
  have d:(∫⁻ y in B,ofReal (aZ δ hδ (x-y))*‖g y‖ₑ)=∫⁻ y,ofReal (aZ δ hδ (x-y))*‖g y‖ₑ:=by
   rw[←lintegral_indicator hB];refine lintegral_congr fun y=>?_
   by_cases hy:y∈B
   · simp[hy]
   · have hd:δ≤‖x-y‖:=by
      by_contra bb
      exact hy (mem_biUnion hx (by simpa[mem_ball,dist_eq_norm'] using not_le.1 bb))
     simp[hy,kA hδ hd]
  rw[d];exact lintegral_mono fun y=>by rw[enorm_smul,yER (a _)]
 calc
  (∫⁻ x in A,‖zR δ hδ g x‖ₑ)
  ≤∫⁻ x in A,∫⁻ y in B,ofReal (aZ δ hδ (x-y))*‖g y‖ₑ :=setLIntegral_mono_ae' hA (vF c)
  _≤∫⁻ x,∫⁻ y in B,ofReal (aZ δ hδ (x-y))*‖g y‖ₑ :=lintegral_mono' Measure.restrict_le_self le_rfl
  _=∫⁻ y in B,∫⁻ x,ofReal (aZ δ hδ (x-y))*‖g y‖ₑ :=lintegral_lintegral_swap (((ENNReal.measurable_ofReal.comp
    (b.comp (continuous_fst.sub continuous_snd)).measurable).aemeasurable).mul
    (hg.aestronglyMeasurable.restrict.enorm.comp_quasiMeasurePreserving
     Measure.quasiMeasurePreserving_snd))
  _=∫⁻ y in B,‖g y‖ₑ:=lintegral_congr fun y=>by
   have hm:Measurable (fun x=>ofReal (aZ δ hδ (x-y))):=ENNReal.measurable_ofReal.comp (b.comp (continuous_id.sub yC)).measurable;rw[lintegral_mul_const _ hm,lintegral_sub_right_eq_self (fun z=>ofReal (aZ δ hδ z)) y,←yOL
     (b.integrable_of_hasCompactSupport (bV δ hδ).hasCompactSupport_normed)
     (vF a),aZ,(bV δ hδ).integral_normed,ENNReal.ofReal_one,g7]
lemma dB{F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
 {δ:ℝ} (hδ:0 < δ) {g:E2→ F} (hg:yJ g vV):yJ (zR δ hδ g) vV:=by
 refine⟨(kz hδ hg).continuous.aestronglyMeasurable,?_⟩
 rw[hasFiniteIntegral_def]
 exact((by simpa using mL hδ hg MeasurableSet.univ: (∫⁻ x,‖zR δ hδ g x‖ₑ)≤_).trans
   (lintegral_mono' Measure.restrict_le_self le_rfl)).trans_lt hg.2
lemma kR{F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
 {δ:ℝ} (hδ:0 < δ) {g:E2→ F} (hg:yJ g vV)
 {A:Set E2}(hA:MeasurableSet A):(∫ x in A,‖zR δ hδ g x‖)≤∫ y in (⋃ x∈A,ball x δ),‖g y‖:=by
 rw[integral_norm_eq_lintegral_enorm (dB hδ hg).aestronglyMeasurable.restrict,integral_norm_eq_lintegral_enorm hg.aestronglyMeasurable.restrict];exact yTM hg.integrableOn.2.ne (mL hδ hg hA)
lemma rz{F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
 {δ:ℝ} (hδ:0 < δ) {g:E2→ F} (hg:yJ g vV):(∫ x,‖zR δ hδ g x‖)≤∫ y,‖g y‖:=by
 have h:=kR hδ hg MeasurableSet.univ;rw[setIntegral_univ] at h;exact h.trans (gA hg.norm
  (vF fun _=>yK _))
lemma pG{F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
 {δ:ℝ} (hδ:0 < δ) {aK an:E2→ F}
 (hg₁:yJ aK vV) (hg₂:yJ an vV)
 (x:E2):zR δ hδ (aK - an) x=zR δ hδ aK x-zR δ hδ an x:=by
 simp only[zR,Pi.sub_apply,smul_sub];exact integral_sub (gx hδ hg₁ x) (gx hδ hg₂ x)
lemma oc{F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
 {δ:ℝ} (hδ:0 < δ) {g:E2→ F} {x:E2}
 (h:∀ y,dist x y < δ→ g y=0):zR δ hδ g x=0:=gB (vF fun y=>by
  by_cases hy:dist x y < δ
  · simp[h y hy]
  · rw[dist_eq_norm] at hy;simp[kA hδ (not_lt.1 hy)])
lemma kd{F:Type*}[NormedAddCommGroup F][NormedSpace ℝ F]
 [CompleteSpace F] {g:E2→ F} (hg:yJ g vV)
 {ε:ℝ} (hε:0 < ε):∃ δ₀:ℝ,0 < δ₀∧∀(δ:ℝ) (hδ:0 < δ),δ < δ₀ →(∫ x,‖zR δ hδ g x-g x‖) < ε:=by
 obtain⟨h,hh_cpt,hgh,hh_cont,hh_int⟩:=hg.exists_hasCompactSupport_integral_sub_le (div_pos hε dw)
 obtain⟨eC,dR⟩:=hh_cpt.isCompact.isBounded.subset_ball (0:E2);let R:ℝ:=max eC 0
 have d:tsupport h⊆ball 0 R:=dR.trans (Metric.ball_subset_ball (uF _ _));let B:Set E2:=closedBall 0 (R+1);let M:ℝ:=vV.real B;have l:0≤ M:=measureReal_nonneg;let η:ℝ:=ε/(3*(M+1));obtain⟨δ₁,hδ₁,je⟩:=Metric.uniformContinuous_iff.1
  (hh_cpt.uniformContinuous_of_continuous hh_cont) η (div_pos hε (mul_pos dw (add_pos_of_nonneg_of_pos l vX)))
 refine⟨min δ₁ 1,lt_min hδ₁ vX,fun δ hδ hδ_lt=>?_⟩
 have hδ₁':δ < δ₁ :=hδ_lt.trans_le (g3 _ _);have hδ1:δ<1:=hδ_lt.trans_le (uU _ _);have a:∀ x,yJ (fun y=>aZ δ hδ (x-y)) vV:=fun x=>(((bV δ hδ).contDiff_normed (n:=⊤)).continuous.integrable_of_hasCompactSupport
   (bV δ hδ).hasCompactSupport_normed).comp_sub_left x
 have b:∀ x,(∫ y,aZ δ hδ (x-y))=1:=fun x=>by
  rw[integral_sub_left_eq_self];exact(bV δ hδ).integral_normed
 have e:∀ x,‖zR δ hδ h x-h x‖≤η:=fun x=>by
  have hi:yJ (fun y=>aZ δ hδ (x-y)•(h y-h x)) vV:=((gx hδ hh_int x).sub ((a x).smul_const (h x))).congr
    (vF fun y=>(smul_sub _ _ _).symm)
  have s:zR δ hδ h x-h x=∫ y,aZ δ hδ (x-y)•(h y-h x):=by
   simp_rw[smul_sub];rw[integral_sub (gx hδ hh_int x) ((a x).smul_const (h x)),integral_smul_const,b x,one_smul];rfl
  rw[s]
  refine(norm_integral_le_integral_norm _).trans ?_
  refine(integral_mono hi.norm ((a x).mul_const η) fun y=>?_).trans
   (by rw[integral_mul_const,b x,g7])
  have j:0≤ aZ δ hδ (x-y):=(bV δ hδ).nonneg_normed _;rw[jH,Real.norm_of_nonneg j]
  by_cases hy:dist x y < δ
  · rw[←dist_eq_norm]
    exact yM
     (je (by rw[dist_comm];exact hy.trans hδ₁')).le j
  · rw[dist_eq_norm] at hy;simp[kA hδ (not_lt.1 hy)]
 have c:∀ x,x∉B→ zR δ hδ h x-h x=0:=fun x hx=>by
  have v:R+1 < ‖x‖:=by simpa[B,wB,dist_zero_right] using hx
  have r:h x=0:=uI fun hm=>not_lt_of_ge ((lt_add_one R).trans v).le (by simpa[dist_zero_right] using d hm)
  have p:zR δ hδ h x=0:=oc hδ fun y hy=>uI fun hm=>by
    have t:‖y‖ < R:=by simpa[dist_zero_right] using d hm
    have u:‖x‖≤‖y‖+dist x y:=by simpa[dist_eq_norm] using norm_le_insert' x y
    exact not_le_of_gt (add_lt_add t (hy.trans hδ1)) (v.le.trans u)
  simp[p,r]
 have f:(∫ x,‖zR δ hδ h x-h x‖) < ε/3:=by
  have o:(∫ x,‖zR δ hδ h x-h x‖)=∫ x in B,‖zR δ hδ h x-h x‖ :=(uD fun x hx=>by simp[c x hx]).symm
  rw[o];have k:(∫ x in B,‖zR δ hδ h x-h x‖)≤∫ _ in B,η :=yMO ((dB hδ hh_int).sub hh_int).norm.integrableOn
    (yIC measure_closedBall_lt_top.ne)
    Metric.isClosed_closedBall.measurableSet fun x _=>e x
  rw[ySX,jK] at k;have q:M*η < ε/3:=by
   exact nP l hε dw
  exact k.trans_lt q
 have i1:yJ (fun x=>‖zR δ hδ (g-h) x‖) vV:=(dB hδ (hg.sub hh_int)).norm;have i2:yJ (fun x=>‖zR δ hδ h x-h x‖) vV:=((dB hδ hh_int).sub hh_int).norm;have i3:yJ (fun x=>‖g x-h x‖) vV:=(hg.sub hh_int).norm;have m:(∫ x,‖zR δ hδ g x-g x‖)≤(∫ x,‖zR δ hδ (g-h) x‖)+(∫ x,‖zR δ hδ h x-h x‖)+∫ x,‖g x-h x‖:=by
  have i:(∫ x,(((fun y=>‖zR δ hδ (g-h) y‖)+(fun y=>‖zR δ hδ h y-h y‖))+(fun y=>‖g y-h y‖)) x)=(∫ x,‖zR δ hδ (g-h) x‖)+(∫ x,‖zR δ hδ h x-h x‖)+∫ x,‖g x-h x‖ :=(vA (i1.add i2) i3).trans (gW (·+_) (vA i1 i2));rw[←i];refine integral_mono ((dB hδ hg).sub hg).norm ((i1.add i2).add i3) fun x=>?_
  change ‖zR δ hδ g x-g x‖≤‖zR δ hδ (g-h) x‖+‖zR δ hδ h x-h x‖+‖g x-h x‖
  have hs:zR δ hδ g x-g x=zR δ hδ (g-h) x+(zR δ hδ h x-h x)-(g x-h x):=by
   rw[pG hδ hg hh_int x,sub_add_sub_cancel,sub_sub_sub_cancel_right]
  rw[hs];exact(norm_sub_le _ _).trans (bo (norm_add_le _ _) _)
 have hy:(∫ x,‖zR δ hδ (g-h) x‖)≤∫ x,‖g x-h x‖ :=rz hδ (hg.sub hh_int)
 linarith
lemma rA{δ:ℝ}(hδ:0 < δ){g:E2→ℝ}
 (hg:yJ g vV)(x:E2)(i:Fin 2):fderiv ℝ (zR δ hδ g) x (single 2 i 1)= -(∫ y,g y*fderiv ℝ (fun z=>aZ δ hδ (x-z)) y (single 2 i 1)):=by
 have d:HasCompactSupport (aZ δ hδ):=(bV δ hδ).hasCompactSupport_normed;have b:=d.hasFDerivAt_convolution_left (lsmul ℝ ℝ)
  ((bV δ hδ).contDiff_normed (n:=1)) hg.locallyIntegrable x
 rw[←od hδ g] at b;rw[b.fderiv];let ev:(E2 →L[ℝ] ℝ) →L[ℝ] ℝ:=ContinuousLinearMap.apply ℝ ℝ (single 2 i 1);have a:yJ (fun t=>g (x-t)•fderiv ℝ (aZ δ hδ) t) vV:=by
  have f:Continuous (fderiv ℝ (aZ δ hδ)):=((bV δ hδ).contDiff_normed (n:=1)).continuous_fderiv one_ne_zero;obtain⟨C,hC⟩:=(d.fderiv ℝ).exists_bound_of_continuous f;have e:yJ (fun t=>g (x-t)) vV:=hg.comp_sub_left x
  refine(e.norm.mul_const C).mono' (e.aestronglyMeasurable.smul f.aestronglyMeasurable)
   (vF fun t=>by
    rw[jH];exact yM (hC t) (yK _))
 have k:(MeasureTheory.convolution (fderiv ℝ (aZ δ hδ)) g
  (ContinuousLinearMap.precompL E2
   (lsmul ℝ ℝ)) vV x)=∫ t,g (x-t)•fderiv ℝ (aZ δ hδ) t:=wI (vF fun t=>by
   ext v;simp[ContinuousLinearMap.precompL,gG])
 rw[k];change ev (∫ t,g (x-t)•fderiv ℝ (aZ δ hδ) t)=_;rw[←ev.integral_comp_comm a];simp_rw[show ∀ t,ev (g (x-t)•fderiv ℝ (aZ δ hδ) t)=g (x-t)*fderiv ℝ (aZ δ hδ) t (single 2 i 1) from fun _=>rfl]
 have h2:=integral_sub_left_eq_self
  (fun y=>g y*fderiv ℝ (aZ δ hδ) (x-y) (single 2 i 1)) vV x
 simp only[sub_sub_cancel] at h2;rw[h2,←integral_neg];refine wI (vF fun y=>?_)
 have c:HasFDerivAt (fun z=>x-z)
  (-ContinuousLinearMap.id ℝ E2) y:=(hasFDerivAt_id y).const_sub x
 have j:DifferentiableAt ℝ (aZ δ hδ) (x-y):=((bV δ hδ).contDiff_normed (n:=1)).differentiable one_ne_zero (x-y)
 change _= -(g y*fderiv ℝ (aZ δ hδ∘fun z=>x-z) y (single 2 i 1));rw[(j.hasFDerivAt.comp y c).fderiv];simp
lemma ob{δ:ℝ}(hδ:0 < δ)
 {w:E2→ℝ}
 {g:E2→E2}
 (hw:yJ w vV)(hg:yJ g vV)(x:E2)
 (a:∀ i:Fin 2,(∫ y,w y*fderiv ℝ (fun z=>aZ δ hδ (x-z)) y (single 2 i 1))= -(∫ y,(g y) i*aZ δ hδ (x-y))):gV (zR δ hδ w) x=zR δ hδ g x:=by
 ext i
 change fderiv ℝ (zR δ hδ w) x (single 2 i 1)=(wP i:E2 →L[ℝ] ℝ) (zR δ hδ g x)
 rw[rA hδ hw x i,a i,neg_neg,zR,←(wP i:E2 →L[ℝ] ℝ).integral_comp_comm
   (gx hδ hg x)]
 exact wI (vF fun _=>by simp[gG])
lemma o4{Ω:Set E2}
 {δ:ℝ} (hδ:0 < δ) {x:E2}
 (a:closedBall x δ⊆Ω):IT Ω (fun z=>aZ δ hδ (x-z)):=by
 have b:tsupport (fun z=>aZ δ hδ (x-z))⊆closedBall x δ:=by
  refine g4 (fun z hz=>?_) Metric.isClosed_closedBall
  rw[wB,dist_comm,dist_eq_norm]
  by_contra bb
  exact hz (kA hδ (not_le.1 bb).le)
 exact⟨((bV δ hδ).contDiff_normed (n:=⊤)).comp (uE.sub contDiff_id),gS (isCompact_closedBall x δ)
   ((subset_tsupport _).trans b),b.trans a⟩
lemma oa{Ω:Set E2}(hΩ:IsOpen Ω)
 (u:SR Ω 1){δ:ℝ}(hδ:0 < δ){x:E2}
 (a:closedBall x δ⊆Ω):gV (zR δ hδ (Ω.indicator u.val.1)) x=zR δ hδ (Ω.indicator u.val.2) x:=by
 have c:=(vI hΩ.measurableSet).2 (zV u);have b:=(vI hΩ.measurableSet).2 (z8 u);refine ob hδ c b x fun i=>?_
 have h1:(fun y=>Ω.indicator u.val.1 y*fderiv ℝ (fun z=>aZ δ hδ (x-z)) y (single 2 i 1))=Ω.indicator (fun y=>u.val.1 y*fderiv ℝ (fun z=>aZ δ hδ (x-z)) y (single 2 i 1)):=by
  ext y;by_cases hy:y∈Ω<;>simp[hy]
 have h2:(fun y=>(Ω.indicator u.val.2 y) i*aZ δ hδ (x-y))=Ω.indicator (fun y=>(u.val.2 y) i*aZ δ hδ (x-y)):=by
  ext y;by_cases hy:y∈Ω<;>simp[hy]
 rw[h1,h2,yII hΩ.measurableSet,yII hΩ.measurableSet];exact u.property.2.2 _ (o4 hδ a) i
lemma lF{K Ω:Set E2}
 (hK:IsCompact K)(hΩ:IsOpen Ω)(a:K⊆Ω):∃ δ₀:ℝ,0 < δ₀∧∀ δ,0 < δ→δ < δ₀→∀ x∈K,closedBall x δ⊆Ω:=by
 obtain⟨δ₀,hδ₀,hth⟩:=hK.exists_thickening_subset_open hΩ a
 exact⟨δ₀,hδ₀,fun _ _ bb x hx _ hy=>hth (Metric.mem_thickening_iff.2 ⟨x,hx,(wB.1 hy).trans_lt bb⟩)⟩
lemma mK{K:Set E2}
 (hK:IsClosed K){f:E2→ℝ}(hf:yJ f vV):Tendsto
  (fun n:ℕ=>∫ y in (⋃ x∈K,ball x (1/((n:ℝ)+1))),f y) atTop (nhds (∫ y in K,f y)):=by
 let B:ℕ→Set E2:=fun n=>⋃ x∈K,ball x (1/((n:ℝ)+1))
 have b:∀ n,MeasurableSet (B n):=fun _=>(isOpen_biUnion fun _ _=>Metric.isOpen_ball).measurableSet
 have a:(fun n=>∫ y in B n,f y)=fun n=>∫ y,(B n).indicator f y:=funext fun n=>(yII (b n)).symm
 rw[a,←yII hK.measurableSet];refine yDC (fun y=>‖f y‖)
  (fun n=>hf.aestronglyMeasurable.indicator (b n)) hf.norm
  (fun _=>vF fun y=>norm_indicator_le_norm_self f y)
  (vF fun y=>?_)
 by_cases hy:y∈K
 · rw[y2 hy]
   exact jM.congr fun n=>(y2 (mem_biUnion hy (Metric.mem_ball_self (f6.mpr ds))) f).symm
 · rw[y1 hy]
   obtain⟨r,hr,hdisj⟩:=Metric.isOpen_iff.1 hK.isOpen_compl y hy;obtain⟨N,hN⟩:=exists_nat_gt (1/r)
   refine jM.congr' (vT.2 ⟨N,fun n hn=>?_⟩)
   symm;refine y1 (fun hm=>?_) f
   obtain⟨x,hxK,fP⟩:=vU.1 hm
   have c:1/((n:ℝ)+1)< r:=by
    rw[uG ds,←div_lt_iff₀' hr];exact hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
   exact hdisj (by rw[mem_ball,dist_comm];exact(mem_ball.1 fP).trans c) hxK
def zz(a8 a9 aa ac:ℝ):Set E2:={x|a8 < x 0∧x 0< a9∧aa < x 1∧x 1< ac}
def cW(a8 a9 aa ac:ℝ):Set E2:={x|a8≤ x 0∧x 0≤ a9∧aa≤ x 1∧x 1≤ ac}
lemma eH{a8 a9 aa ac:ℝ}:zz a8 a9 aa ac⊆cW a8 a9 aa ac :=fun _ ⟨h1,h2,h3,h4⟩=>⟨h1.le,h2.le,h3.le,h4.le⟩
lemma cE{a8 a9 aa ac:ℝ}:IsOpen (zz a8 a9 aa ac):=by
 have c0:Continuous (fun x:E2=>x 0):=(wP 0:E2 →L[ℝ] ℝ).continuous;have c1:Continuous (fun x:E2=>x 1):=(wP 1:E2 →L[ℝ] ℝ).continuous
 exact(g5 yC c0).inter ((g5 c0 yC).inter
  ((g5 yC c1).inter (g5 c1 yC)))
lemma kw{a8 a9 aa ac:ℝ}:IsClosed (cW a8 a9 aa ac):=by
 have c0:Continuous (fun x:E2=>x 0):=(wP 0:E2 →L[ℝ] ℝ).continuous;have c1:Continuous (fun x:E2=>x 1):=(wP 1:E2 →L[ℝ] ℝ).continuous
 exact(jA yC c0).inter ((jA c0 yC).inter
  ((jA yC c1).inter (jA c1 yC)))
def kv:pL (∀{a8 a9 aa ac:ℝ},IsCompact (cW a8 a9 aa ac)):=⟨fun {a8} {a9} {aa} {ac}=>by
 refine Metric.isCompact_of_isClosed_isBounded kw ?_
 refine isBounded_iff_forall_norm_le.2 ⟨max |a8| |a9| +max |aa| |ac|,fun x hx=>?_⟩
 have h0: |x 0| ≤ max |a8| |a9| :=abs_le.2
  ⟨(jT (uF |a8| |a9|)).trans ((neg_abs_le a8).trans hx.1),hx.2.1.trans ((le_abs_self a9).trans (uR _ _))⟩
 have h1: |x 1| ≤ max |aa| |ac| :=abs_le.2
  ⟨(jT (uF |aa| |ac|)).trans ((neg_abs_le aa).trans hx.2.2.1),hx.2.2.2.trans ((le_abs_self ac).trans (uR _ _))⟩
 exact(mP x).trans (gX h0 h1)⟩
def fD:pL (∀{a8 a9 aa ac:ℝ},a8 < a9 → aa < ac → cW a8 a9 aa ac⊆closure (zz a8 a9 aa ac)):=⟨fun {a8} {a9} {aa} {ac} ha hb=>by
 intro x ⟨bW,dk,m1,ja⟩;rw[wC];intro ε hε;let D:ℝ:=(a9 - a8)+(ac - aa)+1
 have hD:0< D:=add_pos (add_pos (jS.mpr ha) (jS.mpr hb)) vX;let t:ℝ:=min (1/2) (ε/D);have c:0< t:=lt_min cL (div_pos hε hD);have e:t<1:=(g3 _ _).trans_lt (by norm_num);let y:=zt ((1-t)*x 0+t*((a8+a9)/2)) ((1-t)*x 1+t*((aa+ac)/2));have t1:0<1-t:=jS.mpr e;have L{p q u:ℝ}(pq:p< q)(pu:p≤ u)(uq:u≤ q):p<(1-t)*u+t*((p+q)/2)∧(1-t)*u+t*((p+q)/2)< q:=⟨by{(conv_lhs=>rw[show p=(1-t)*p+t*p by ring]);exact jY (yM pu t1.le) (uL (by{rw[uH aV,mul_two];exact dd pq p}) c)},by{(conv_rhs=>rw[show q=(1-t)*q+t*q by ring]);exact jY (yM uq t1.le) (uL (by{rw[uG aV,mul_two];exact cf pq q}) c)}⟩
 refine⟨y,⟨(L ha bW dk).1,(L ha bW dk).2,(L hb m1 ja).1,(L hb m1 ja).2⟩,?_⟩
 rw[dist_eq_norm];have hd:‖x-y‖≤ t*(|x 0-(a8+a9)/2| + |x 1-(aa+ac)/2|):=by
  refine(mP (x-y)).trans ?_
  have e0:(x-y) 0=t*(x 0-(a8+a9)/2):=by simp[y,zt];ring
  have e1:(x-y) 1=t*(x 1-(aa+ac)/2):=by simp[y,zt];ring
  rw[e0,e1,abs_mul,abs_mul,uW c,mul_add]
 have d: |x 0-(a8+a9)/2| + |x 1-(aa+ac)/2| < D:=by
  have B{p q u:ℝ}(pq:p< q)(pu:p≤ u)(uq:u≤ q):|u-(p+q)/2| ≤ q-p:=abs_le.2 ⟨by{rw[le_sub_iff_add_le];exact gF (by{rw[show -(q-p)+(p+q)/2=p-(q-p)/2 by ring];exact jQ p (half_pos (jS.mpr pq)).le}) pu},sub_le_iff_le_add.mpr (uq.trans (by{rw[show q-p+(p+q)/2=q+(q-p)/2 by ring];exact u8 (half_pos (jS.mpr pq)).le}))⟩;exact lt_add_of_le_of_pos (gX (B ha bW dk) (B hb m1 ja)) vX
 calc
  ‖x-y‖≤ t*(|x 0-(a8+a9)/2| + |x 1-(aa+ac)/2|):=hd
  _< t*D:=uL d c
  _≤(ε/D)*D:=yN (uU _ _) hD.le
  _=ε:=j7 ε hD.ne'⟩
def dW:pL (∀{a8 a9 aa ac:ℝ},a8≤ a9 → vV (zz a8 a9 aa ac)=ofReal ((a9 - a8)*(ac - aa))):=⟨fun {a8} {a9} {aa} {ac} ha=>by
 have c:ck ⁻¹' zz a8 a9 aa ac=Ioo a8 a9×ˢIoo aa ac :=by ext ⟨a,b⟩;simp only[mem_preimage,mem_prod,mem_Ioo,ke,zt,zz,vP,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,and_assoc]
 rw[←eT.measure_preimage cE.measurableSet.nullMeasurableSet,c,Measure.prod_prod,yVI,yVI,←ofReal_mul (jP.2 ha)]⟩
def gf:pL (∀{a8 a9 aa ac:ℝ},a8≤ a9 → vV (cW a8 a9 aa ac)=ofReal ((a9 - a8)*(ac - aa))):=⟨fun {a8} {a9} {aa} {ac} ha=>by
 have c:ck ⁻¹' cW a8 a9 aa ac=Icc a8 a9×ˢIcc aa ac :=by ext ⟨a,b⟩;simp only[mem_preimage,mem_prod,mem_Icc,ke,zt,cW,vP,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,and_assoc]
 rw[←eT.measure_preimage
  kw.measurableSet.nullMeasurableSet,c,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,←ofReal_mul (jP.2 ha)]⟩
lemma pF{a8 a9 aa ac:ℝ}(ha:a8≤ a9)
 (g:E2→ℝ):(∫ x in cW a8 a9 aa ac,g x)=∫ x in zz a8 a9 aa ac,g x:=by
 refine setIntegral_congr_set (ae_eq_set.2 ⟨?_,?_⟩)
 · rw[measure_sdiff eH cE.measurableSet.nullMeasurableSet
    (by simp[dW.1 ha]),gf.1 ha,dW.1 ha,tsub_self]
 · rw[Set.sdiff_eq_empty.2 eH,measure_empty]
def ed:pL (∀{a8 a9 aa ac:ℝ}{g:E2→ℝ},yI g (zz a8 a9 aa ac) vV → yJ (fun p:ℝ×ℝ=>g (zt p.1 p.2))
  ((vV.restrict (Ioo a8 a9)).prod (vV.restrict (Ioo aa ac)))∧(∫ x in zz a8 a9 aa ac,g x)=∫ p,g (zt p.1 p.2) ∂((vV.restrict (Ioo a8 a9)).prod (vV.restrict (Ioo aa ac)))):=⟨fun {a8} {a9} {aa} {ac} {g} hg=>by
 have c:∀ p:ℝ×ℝ,(zz a8 a9 aa ac).indicator g (ck p)=(Ioo a8 a9×ˢIoo aa ac).indicator (fun q:ℝ×ℝ=>g (zt q.1 q.2)) p:=fun ⟨a,b⟩=>by
  have hm:zt a b∈zz a8 a9 aa ac↔(a,b)∈Ioo a8 a9×ˢIoo aa ac :=by simp only[mem_prod,mem_Ioo,zt,zz,vP,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one,and_assoc]
  by_cases h:(a,b)∈Ioo a8 a9×ˢIoo aa ac
  · simp[ke,h,hm.2 h]
  · simp[ke,h,mt hm.1 h]
 have hi:yJ ((zz a8 a9 aa ac).indicator g) vV:=(vI cE.measurableSet).2 hg;have d:yJ ((Ioo a8 a9×ˢIoo aa ac).indicator
  (fun p:ℝ×ℝ=>g (zt p.1 p.2))) (vV.prod vV):=by
  rw[←funext c];exact(eT.integrable_comp_emb ck.measurableEmbedding).2 hi
 have h1:yI (fun p:ℝ×ℝ=>g (zt p.1 p.2)) (Ioo a8 a9×ˢIoo aa ac)
  (vV.prod vV):=(vI (isOpen_Ioo.prod isOpen_Ioo).measurableSet).1 d
 rw[yI,←Measure.prod_restrict] at h1
 refine⟨h1,?_⟩
 rw[←yII cE.measurableSet,←eT.integral_comp'];simp_rw[c];rw[yII (isOpen_Ioo.prod isOpen_Ioo).measurableSet,Measure.prod_restrict]⟩
lemma gd{a8 a9 aa ac:ℝ}{g:E2→ℝ}
 (hg:yI g (zz a8 a9 aa ac) vV):(∫ x in zz a8 a9 aa ac,g x)=∫ a in Ioo a8 a9,∫ b in Ioo aa ac,g (zt a b):=(ed.1 hg).2.trans (integral_prod _ (ed.1 hg).1)
lemma mJ{a8 a9 aa ac:ℝ}{g:E2→ℝ}
 (hg:yI g (zz a8 a9 aa ac) vV):(∫ x in zz a8 a9 aa ac,g x)=∫ b in Ioo aa ac,∫ a in Ioo a8 a9,g (zt a b):=(ed.1 hg).2.trans (integral_prod_symm _ (ed.1 hg).1)
lemma dz{a8 a9 aa ac:ℝ}
 {g:E2→ℝ}(hg:Continuous g):yI g (zz a8 a9 aa ac) vV:=(hg.continuousOn.integrableOn_compact kv.1).mono_set eH
def mH:pL (∀{f:E2→ℝ},ContDiff ℝ 1 f → ∀{a8 a9 aG aq ae:ℝ},aG∈Ioo a8 a9 → aq∈Ioo a8 a9 → |f (zt aG ae)-f (zt aq ae)| ≤∫ t in Ioo a8 a9,‖gV f (zt t ae)‖):=⟨fun {f} hf {a8} {a9} {aG} {aq} {ae} hx₀ hy₀=>by
 have c:=hf.differentiable one_ne_zero;have e:Continuous (fun t=>‖gV f (zt t ae)‖):=((fC hf).comp (ku ae)).norm;have d:yI (fun t=>‖gV f (zt t ae)‖) (Ioo a8 a9) vV:=(e.continuousOn.integrableOn_compact uQ).mono_set Ioo_subset_Icc_self;have b:uIoc aq aG⊆Ioo a8 a9 :=fun t ht=>by
  exact(mem_uIoc.1 ht).elim (fun⟨p,q⟩=>⟨hy₀.1.trans p,q.trans_lt hx₀.2⟩) (fun⟨p,q⟩=>⟨hx₀.1.trans p,q.trans_lt hy₀.2⟩)
 rw[←yID
  (fun t _=>o9.1 (c _))
  (((dA hf 0).comp (ku ae)).intervalIntegrable _ _)]
 calc
  |∫ t in aq..aG,fderiv ℝ f (zt t ae) (single 2 0 1)|
  ≤∫ t in uIoc aq aG,|fderiv ℝ f (zt t ae) (single 2 0 1)| :=by
    simpa only[j9] using
     (intervalIntegral.norm_integral_le_integral_norm_uIoc
      (f:=fun t=>fderiv ℝ f (zt t ae) (single 2 0 1)))
  _≤∫ t in uIoc aq aG,‖gV f (zt t ae)‖ :=setIntegral_mono ((((dA hf 0).comp
    (ku ae)).abs.continuousOn.integrableOn_compact
    uQ).mono_set (b.trans Ioo_subset_Icc_self))
    (d.mono_set b) fun t=>eJ (gV f (zt t ae)) 0
  _≤∫ t in Ioo a8 a9,‖gV f (zt t ae)‖ :=g6 d (vF fun _=>yK _)
    (vF b)⟩
def pE:pL (∀{f:E2→ℝ},ContDiff ℝ 1 f → ∀{aa ac aq ae aD:ℝ},ae∈Ioo aa ac → aD∈Ioo aa ac → |f (zt aq ae)-f (zt aq aD)| ≤∫ s in Ioo aa ac,‖gV f (zt aq s)‖):=⟨fun {f} hf {aa} {ac} {aq} {ae} {aD} hx₁ hy₁=>by
 have c:=hf.differentiable one_ne_zero;have e:Continuous (fun s=>‖gV f (zt aq s)‖):=((fC hf).comp (eR aq)).norm;have d:yI (fun s=>‖gV f (zt aq s)‖) (Ioo aa ac) vV:=(e.continuousOn.integrableOn_compact uQ).mono_set Ioo_subset_Icc_self;have a:uIoc aD ae⊆Ioo aa ac :=fun s hs=>by
  exact(mem_uIoc.1 hs).elim (fun⟨p,q⟩=>⟨hy₁.1.trans p,q.trans_lt hx₁.2⟩) (fun⟨p,q⟩=>⟨hx₁.1.trans p,q.trans_lt hy₁.2⟩)
 rw[←yID
  (fun s _=>o8.1 (c _))
  (((dA hf 1).comp (eR aq)).intervalIntegrable _ _)]
 calc
  |∫ s in aD..ae,fderiv ℝ f (zt aq s) (single 2 1 1)|
  ≤∫ s in uIoc aD ae,|fderiv ℝ f (zt aq s) (single 2 1 1)| :=by
    simpa only[j9] using
     (intervalIntegral.norm_integral_le_integral_norm_uIoc
      (f:=fun s=>fderiv ℝ f (zt aq s) (single 2 1 1)))
  _≤∫ s in uIoc aD ae,‖gV f (zt aq s)‖ :=setIntegral_mono ((((dA hf 1).comp
    (eR aq)).abs.continuousOn.integrableOn_compact
    uQ).mono_set (a.trans Ioo_subset_Icc_self))
    (d.mono_set a) fun s=>eJ (gV f (zt aq s)) 1
  _≤∫ s in Ioo aa ac,‖gV f (zt aq s)‖ :=g6 d (vF fun _=>yK _)
    (vF a)⟩
lemma gc{a8 a9:ℝ}(ha:a8≤ a9)(c:ℝ):(∫ _ in Ioo a8 a9,c)=(a9 - a8)*c:=by
 rw[ySX,jK,measureReal_def,yVI,gT (jP.2 ha)]
def nZ:pL (∀{ak ah af av h:ℝ},0< h → ah - ak=h → av - af=h → ∀{f:E2→ℝ},yI f (zz ak ah af av) vV → ∀(v:ℝ),|v-(h^2)⁻¹*∫ y in zz ak ah af av,f y| ≤(h^2)⁻¹*∫ y in zz ak ah af av,|v-f y|):=⟨fun {ak} {ah} {af} {av} {h} hh hc hd {f} hf v=>by
 have e:ak≤ ah :=(jS.mp (hc▸hh)).le;have b:vV (zz ak ah af av)≠⊤:=by simp[dW.1 e]
 have a:vV.real (zz ak ah af av)=h^2:=by rw[measureReal_def,dW.1 e,hc,hd,gT (uN hh.le hh.le),sq]
 have g:yI (fun _:E2=>v)
  (zz ak ah af av) vV:=yIC b
 have i:v-(h^2)⁻¹*(∫ y in zz ak ah af av,f y)=(h^2)⁻¹*∫ y in zz ak ah af av,(v-f y):=by
  rw[integral_sub g hf,ySX,jK,a,mul_sub,inv_mul_cancel_left₀ (pow_ne_zero 2 hh.ne')]
 rw[i,abs_mul,uW (inv_pos.mpr (jD hh))];exact yM yAI (bz (v8 h))⟩
def pD:pL (∀{f:E2→ℝ},ContDiff ℝ 1 f → ∀{a8 a9 aa ac ak ah af av H h:ℝ},0< H → 0< h → a9 - a8=H → ac - aa=H → ah - ak=h → av - af=h → a8≤ ak∧ah≤ a9 → aa≤ af∧av≤ ac → (∫ x in zz a8 a9 aa ac,|f x-(h^2)⁻¹*∫ y in zz ak ah af av,f y|)≤(H+H^2/h)*∫ x in zz a8 a9 aa ac,‖gV f x‖):=⟨fun {f} hf {a8} {a9} {aa} {ac} {ak} {ah} {af} {av} {H} {h} hH hh ha hb hc hd i w=>by
 let g:E2→ℝ:=fun x=>‖gV f x‖;have qe:Continuous g:=(fC hf).norm;have p:yI g (zz a8 a9 aa ac) vV:=dz qe;have e:=(ed.1 p).1;let A:ℝ→ℝ:=fun ae=>∫ t in Ioo a8 a9,g (zt t ae);let B:ℝ→ℝ:=fun aq=>∫ s in Ioo aa ac,g (zt aq s);have qc:yI A (Ioo aa ac) vV:=e.integral_prod_right;have qb:yI B (Ioo a8 a9) vV:=e.integral_prod_left;have l:yI B (Ioo ak ah) vV:=qb.mono_set (Ioo_subset_Ioo i.1 i.2)
 have k:(∫ aq in Ioo ak ah,B aq)≤∫ z in zz a8 a9 aa ac,g z:=by
  rw[gd p];exact g6 qb
   (vF fun _=>integral_nonneg fun _=>yK _)
   (vF (Ioo_subset_Ioo i.1 i.2))
 let q:ℝ:=(h^2)⁻¹*∫ y in zz ak ah af av,f y;let I:ℝ:=∫ z in zz a8 a9 aa ac,g z;have qd:∀ aG∈Ioo a8 a9,∀ ae∈Ioo aa ac,|f (zt aG ae)-q| ≤ A ae+h⁻¹*I:=by
  intro aG hx₀ ae hx₁
  refine(nZ.1 hh hc hd
   (dz hf.continuous) _).trans ?_
  have u:yI (fun y=>|f (zt aG ae)-f y|) (zz ak ah af av) vV:=dz (continuous_const.sub hf.continuous).abs;rw[gd u];have o:(∫ aq in Ioo ak ah,∫ aD in Ioo af av,|f (zt aG ae)-f (zt aq aD)|)≤∫ aq in Ioo ak ah,h*(A ae+B aq):=by
   refine yMO (ed.1 u).1.integral_prod_left
    (((yIC (by simp)).add l).const_mul h) jC fun aq hy₀=>?_
   have qg:(∫ aD in Ioo af av,|f (zt aG ae)-f (zt aq aD)|)≤∫ _ in Ioo af av,(A ae+B aq):=yMO
     (((continuous_const.sub (hf.continuous.comp
      (eR aq))).abs.continuousOn.integrableOn_compact
      uQ).mono_set Ioo_subset_Icc_self)
     (yIC (by simp)) jC fun aD hy₁ =>(uS (f (zt aG ae)) (f (zt aq ae)) (f (zt aq aD))).trans
      (gX (mH.1 hf hx₀ (Ioo_subset_Ioo i.1 i.2 hy₀))
       (pE.1 hf hx₁ (Ioo_subset_Ioo w.1 w.2 hy₁)))
   rwa[gc (jS.mp (hd▸hh)).le _,hd] at qg
  have v:(∫ aq in Ioo ak ah,h*(A ae+B aq))=h^2*A ae+h*∫ aq in Ioo ak ah,B aq :=by
   have qf:yI (fun _:ℝ=>h*A ae) (Ioo ak ah) vV:=yIC (by simp);simp_rw[mul_add];rw[vA qf (l.const_mul h),gc (jS.mp (hc▸hh)).le,hc,vM];ring
  have n:(∫ aq in Ioo ak ah,∫ aD in Ioo af av,|f (zt aG ae)-f (zt aq aD)|)≤ h^2*A ae+h*I:=by linarith[yM k hh.le]
  calc
   (h^2)⁻¹*(∫ aq in Ioo ak ah,∫ aD in Ioo af av,|f (zt aG ae)-f (zt aq aD)|)
   ≤(h^2)⁻¹*(h^2*A ae+h*I):=yM n (bz (v8 h))
   _=A ae+h⁻¹*I:=by rw[mul_add,inv_mul_cancel_left₀ (pow_ne_zero 2 hh.ne'),sq,mul_inv,gY,inv_mul_cancel_left₀ hh.ne']
 have r:yI (fun x=>|f x-q|) (zz a8 a9 aa ac) vV:=dz (hf.continuous.sub yC).abs;rw[gd r];have m:(∫ ae in Ioo aa ac,A ae)=I:=(mJ p).symm;have j:∀ aG∈Ioo a8 a9,(∫ ae in Ioo aa ac,|f (zt aG ae)-q|)≤ I+H*(h⁻¹*I):=fun aG hx₀=>by
  have qa:yI (fun _:ℝ=>h⁻¹*I) (Ioo aa ac) vV:=yIC (hs:=by simp)
  refine(yMO
   ((((hf.continuous.comp (eR aG)).sub
    yC).abs.continuousOn.integrableOn_compact
    uQ).mono_set Ioo_subset_Icc_self)
   (qc.add qa) jC (qd aG hx₀)).trans ?_
  change (∫ ae in Ioo aa ac,A ae+h⁻¹*I)≤_;rw[vA qc qa,m,gc (jS.mp (hb▸hH)).le,hb]
 refine(yMO (ed.1 r).1.integral_prod_left
  (yIC (by simp)) jC j).trans ?_
 rw[gc (jS.mp (ha▸hH)).le,ha,uV];exact k1 (by ring)⟩
lemma mG{Ω:Set E2}(hΩ:IsOpen Ω)
 (u:SR Ω 1){a8 a9 aa ac ak ah af av H h:ℝ}(hH:0< H)(hh:0< h)
 (ha:a9 - a8=H)(hb:ac - aa=H)(hc:ah - ak=h)(hd:av - af=h)
 (w:a8≤ ak∧ah≤ a9)(v:aa≤ af∧av≤ ac)
 (j:cW a8 a9 aa ac⊆Ω):(∫ x in zz a8 a9 aa ac,|u.val.1 x-(h^2)⁻¹*∫ y in zz ak ah af av,u.val.1 y|)≤(H+H^2/h)*∫ x in zz a8 a9 aa ac,‖u.val.2 x‖:=by
 let Q:=zz a8 a9 aa ac;let Q':=zz ak ah af av;let K:=cW a8 a9 aa ac;have r:Q'⊆Q:=fun _ ⟨h1,h2,h3,h4⟩=>⟨w.1.trans_lt h1,h2.trans_le w.2,v.1.trans_lt h3,h4.trans_le v.2⟩
 have hQΩ:Q⊆Ω:=eH.trans j;let b9 :=Ω.indicator u.val.1;let aN :=Ω.indicator u.val.2;have hu₁:yJ b9 vV:=(vI hΩ.measurableSet).2 (zV u);have hu₂:yJ aN vV:=(vI hΩ.measurableSet).2 (z8 u);obtain⟨δ₀,hδ₀,ba⟩:=lF kv.1 hΩ j;refine le_of_forall_pos_le_add fun ε hε=>?_
 have hC:0< H+H^2/h:=add_pos hH (div_pos (jD hH) hh);have qa:(∫ y in K,‖aN y‖)=∫ y in Q,‖u.val.2 y‖:=by
  rw[vC kw.measurableSet
   (fun y hy=>gW norm (y2 (j hy) u.val.2)),pF (jS.mp (ha▸hH)).le]
 have g:=mK (K:=K) kw hu₂.norm;rw[qa] at g;obtain⟨cP,dT⟩:=vT.1
  ((Metric.tendsto_nhds.1 g) (ε/(2*(H+H^2/h))) (div_pos hε (mul_pos aV hC)))
 let η:ℝ:=ε/(2*(1+H^2/h^2));obtain⟨δ₁,hδ₁,dN⟩:=kd hu₁ (div_pos hε (mul_pos aV (add_pos vX (div_pos (jD hH) (jD hh)))));obtain⟨cN,dS⟩:=exists_nat_gt (1/min δ₀ δ₁);let n:ℕ:=max cP cN;let δ:ℝ:=1/((n:ℝ)+1);have hδ:0 < δ:=f6.mpr ds;have hδ_min:δ < min δ₀ δ₁ :=by
  rw[uG ds,←div_lt_iff₀' (lt_min hδ₀ hδ₁)];exact dS.trans (by exact_mod_cast Nat.lt_succ_of_le (uR cP cN))
 let f:=zR δ hδ b9;have s:ContDiff ℝ ∞ f:=kz hδ hu₁;have qi:=pD.1 (s.of_le (by simp)) hH hh ha hb hc hd w v;have o:(∫ x in Q,‖gV f x‖)≤(∫ y in Q,‖u.val.2 y‖)+ε/(2*(H+H^2/h)):=by
  have qg:(∫ x in Q,‖gV f x‖)=∫ x in Q,‖zR δ hδ aN x‖ :=vC cE.measurableSet fun x hx=>gW norm (oa hΩ u hδ
     (ba δ hδ (hδ_min.trans_le (g3 _ _)) x (eH hx)))
  have m:(⋃ x∈Q,ball x δ)⊆⋃ x∈K,ball x δ :=biUnion_subset_biUnion_left eH;have t:(∫ x in Q,‖zR δ hδ aN x‖)≤∫ y in (⋃ x∈K,ball x δ),‖aN y‖ :=(kR hδ hu₂ cE.measurableSet).trans
    (g6 hu₂.norm.integrableOn
     (vF fun _=>yK _) (vF m))
  have e:=dT n (uF cP cN);rw[dist_eq] at e;rw[qg];exact t.trans (sub_lt_iff_lt_add'.mp (abs_lt.1 e).2).le
 have p:(∫ x,|f x-b9 x|) < η:=by simpa[f] using dN δ hδ (hδ_min.trans_le (uU _ _))
 let aF:ℝ:=(h^2)⁻¹*∫ y in Q',f y;let aU:ℝ:=(h^2)⁻¹*∫ y in Q',u.val.1 y;have z: |aF-aU| ≤(h^2)⁻¹*η:=by
  have qh:yI f Q' vV:=dz s.continuous;have qe:yI u.val.1 Q' vV:=(zV u).mono_set (r.trans hQΩ);have h1:aF-aU=(h^2)⁻¹*∫ y in Q',(f y-u.val.1 y):=by dsimp[aF,aU];rw[←mul_sub,integral_sub qh qe]
  have h2:(∫ y in Q',|f y-u.val.1 y|)≤η:=by
   rw[vC cE.measurableSet (fun y hy=>show |f y-u.val.1 y| = |f y - Ω.indicator u.val.1 y| by
     rw[y2 (hQΩ (r hy))])]
   exact(gA ((dB hδ hu₁).sub hu₁).norm
    (vF fun _=>yA _)).trans p.le
  rw[h1,abs_mul,uW (inv_pos.mpr (jD hh))];exact yM (yAI.trans h2) (bz (v8 h))
 have qd:(∫ x in Q,|f x-u.val.1 x|)≤η:=by
  rw[vC cE.measurableSet (fun x hx=>show |f x-u.val.1 x| = |f x - Ω.indicator u.val.1 x| by rw[y2 (hQΩ hx)])]
  exact(gA ((dB hδ hu₁).sub hu₁).norm
   (vF fun _=>yA _)).trans p.le
 have q:a8≤ a9:=(jS.mp (ha▸hH)).le;have i:vV Q≠⊤:=by simp[Q,dW.1 q]
 have k:vV.real Q=H^2:=by rw[measureReal_def,dW.1 q,ha,hb,gT (uN hH.le hH.le),sq]
 have i1:yI (fun x=>|f x-aF|) Q vV:=dz (s.continuous.sub yC).abs;have i2:yI (fun x=>|f x-u.val.1 x|) Q vV:=((dz s.continuous).sub
   ((zV u).mono_set hQΩ)).norm
 have i3:yI (fun _:E2=>|aF-aU|) Q vV:=yIC (hs:=i);have qf:(∫ x in Q,|u.val.1 x-aU|)≤(∫ x in Q,|f x-aF|)+η+H^2*((h^2)⁻¹*η):=by
  have l:(∫ x in Q,(((fun y=>|f y-aF|)+(fun y=>|f y-u.val.1 y|))+(fun _:E2=>|aF-aU|)) x)=(∫ x in Q,|f x-aF|)+(∫ x in Q,|f x-u.val.1 x|)+H^2 * |aF-aU| :=(vA (i1.add i2) i3).trans (congrArg₂ (·+·) (vA i1 i2)
    (by rw[ySX,jK,k]))
  refine(yMO
   (((zV u).mono_set hQΩ).sub (yIC (hs:=i))).norm
   ((i1.add i2).add i3) cE.measurableSet fun x _=>?_).trans
   (by rw[l];exact gX (bB qd _) (yM z (v8 H)))
  change |u.val.1 x-aU| ≤ |f x-aF| + |f x-u.val.1 x| + |aF-aU|;exact(uS (u.val.1 x) (f x) aU).trans (by rw[dH (u.val.1 x) (f x)];exact gF (bB (uS (f x) aF aU) _) (k1 (by ring)))
 have qc:η+H^2*((h^2)⁻¹*η)=ε/2:=by
  have q1:1+H^2/h^2≠0:=(add_pos vX (div_pos (jD hH) (jD hh))).ne';calc η+H^2*((h^2)⁻¹*η)=(1+H^2/h^2)*(ε/(2*(1+H^2/h^2))):=by{dsimp only[η];rw[uV (H^2)];ring}
   _=ε/2:=by rw[gG (2:ℝ),←div_div,←mul_div_assoc,mul_div_cancel₀ _ q1]
 have qb:(H+H^2/h)*(ε/(2*(H+H^2/h)))=ε/2:=by rw[gG (2:ℝ),←div_div,←mul_div_assoc,mul_div_cancel₀ _ hC.ne']
 exact qf.trans (by rw[g9,qc];exact(bo (qi.trans ((yM o hC.le).trans (k1 (by rw[mul_add,qb])))) _).trans (k1 (by rw[g9,add_halves])))
lemma pV{Ω:Set E2}(hΩ:IsOpen Ω)
 (u:SR Ω 1)(k:ℕ)(i j:ℤ)(b:closure (zb k i j)⊆Ω):(∫ x in zb k i j,|u.val.1 x-zm k i j u.val.1|)≤8*((5:ℝ)^k)⁻¹*∫ x in zb k i j,‖u.val.2 x‖:=by
 have hp:(0:ℝ)<(5:ℝ)^k:=ao k;let h:ℝ:=((5:ℝ)^k)⁻¹;let H:ℝ:=3/2*h;have hh:0< h:=inv_pos.mpr hp;have hH:0< H:=mul_pos (by norm_num) hh;have ha:((i:ℝ)+5/4)/(5:ℝ)^k-((i:ℝ)-1/4)/(5:ℝ)^k=H:=by dsimp[H,h];ring
 have hb:((j:ℝ)+5/4)/(5:ℝ)^k-((j:ℝ)-1/4)/(5:ℝ)^k=H:=by dsimp[H,h];ring
 have hc:((i:ℝ)+1)/(5:ℝ)^k-(i:ℝ)/(5:ℝ)^k=h:=by dsimp[h];ring
 have hd:((j:ℝ)+1)/(5:ℝ)^k-(j:ℝ)/(5:ℝ)^k=h:=by dsimp[h];ring
 have e:((i:ℝ)-1/4)/(5:ℝ)^k≤(i:ℝ)/(5:ℝ)^k∧((i:ℝ)+1)/(5:ℝ)^k≤((i:ℝ)+5/4)/(5:ℝ)^k:=⟨yD (jQ _ (by norm_num)) hp.le,yD (bB (by norm_num) _) hp.le⟩;have d:((j:ℝ)-1/4)/(5:ℝ)^k≤(j:ℝ)/(5:ℝ)^k∧((j:ℝ)+1)/(5:ℝ)^k≤((j:ℝ)+5/4)/(5:ℝ)^k:=⟨yD (jQ _ (by norm_num)) hp.le,yD (bB (by norm_num) _) hp.le⟩;have a:=mG hΩ u hH hh ha hb hc hd e d
  ((fD.1 (jS.mp (ha▸hH)) (jS.mp (hb▸hH))).trans b)
 have c:(h^2)⁻¹=((5:ℝ)^k)^2:=by rw[inv_pow,inv_inv]
 rw[c] at a;refine a.trans (yN ?_ dv)
 have:H+H^2/h=15/4*h:=by dsimp only[H];rw[uV];linear_combination (9/4:ℝ)*h*j6 hh.ne'
 rw[this];exact yN (by norm_num) bn
lemma mF{f:E2→ℝ}(hf:ContDiff ℝ 1 f)
 {a b h:ℝ}(hh:0< h):h * |(h^2)⁻¹*(∫ x in zz a (a+h) b (b+h),f x) -
  (h^2)⁻¹*(∫ x in zz (a+h) (a+2*h) b (b+h),f x)| ≤∫ x in zz a (a+2*h) b (b+h),‖gV f x‖:=by
 have h1:=gd (a8 :=a) (a9 :=a+h) (aa :=b) (ac :=b+h)
  (dz hf.continuous)
 have h2:(∫ x in zz (a+h) (a+2*h) b (b+h),f x)=∫ aG in Ioo a (a+h),∫ ae in Ioo b (b+h),f (zt (aG+h) ae):=by
  rw[gd (dz hf.continuous)];let aK:ℝ→ℝ:=fun t=>∫ ae in Ioo b (b+h),f (zt t ae)
  have d:∀ t,t+h∈Ioo (a+h) (a+2*h)↔ t∈Ioo a (a+h):=fun t=>⟨fun ⟨p,q⟩=>⟨lt_of_add_lt_add_right p,lt_of_add_lt_add_right (by rwa[two_mul,←g9] at q)⟩,fun ⟨p,q⟩=>⟨cf p h,by rw[two_mul,←g9];exact cf q h⟩⟩
  rw[←yII jC,←integral_add_right_eq_self _ h];change (∫ t,(Ioo (a+h) (a+2*h)).indicator aK (t+h))=∫ t in Ioo a (a+h),aK (t+h);rw[←yII jC];exact wI (vF fun t=>by
   by_cases ht:t∈Ioo a (a+h)
   · simp[ht,(d t).2 ht]
   · simp[ht,mt (d t).1 ht])
 let g:E2→ℝ:=fun x=>‖gV f x‖
 have j:yI g (zz a (a+2*h) b (b+h)) vV:=dz (fC hf).norm;have c:=(ed.1 j).1;let A:ℝ→ℝ:=fun ae=>∫ t in Ioo a (a+2*h),g (zt t ae);have o:yI A (Ioo b (b+h)) vV:=c.integral_prod_right
 have i:(∫ ae in Ioo b (b+h),A ae)=∫ x in zz a (a+2*h) b (b+h),g x:=(mJ j).symm;have l:=(ed.1
  (dz hf.continuous:  yI f (zz a (a+h) b (b+h)) vV)).1
 have k:yJ (fun p:ℝ×ℝ=>f (zt (p.1+h) p.2))
  ((vV.restrict (Ioo a (a+h))).prod (vV.restrict (Ioo b (b+h)))):=by
  have m:Continuous (fun z:E2=>f (zt (z 0+h) (z 1))):=hf.continuous.comp (km ((eL 0).add yC) (eL 1));simpa[zt] using (ed.1 (dz m)).1
 have e: |(∫ x in zz a (a+h) b (b+h),f x) -
  ∫ x in zz (a+h) (a+2*h) b (b+h),f x| ≤ h*∫ x in zz a (a+2*h) b (b+h),g x:=by
  rw[h1,h2,←integral_sub l.integral_prod_left k.integral_prod_left];refine yAI.trans ?_;have n:yI (fun _:ℝ=>∫ x in zz a (a+2*h) b (b+h),g x)
   (Ioo a (a+h)) vV:=yIC (by simp)
  refine(yMO (l.integral_prod_left.sub k.integral_prod_left).norm
   n jC fun aG hx₀=>?_).trans
   (by rw[gc (k2 a hh).le,jV])
  have s1:yI (fun ae=>f (zt aG ae)) (Ioo b (b+h)) vV:=((hf.continuous.comp (eR aG)).continuousOn.integrableOn_compact
    uQ).mono_set Ioo_subset_Icc_self
  have s2:yI (fun ae=>f (zt (aG+h) ae)) (Ioo b (b+h)) vV:=((hf.continuous.comp (eR (aG+h))).continuousOn.integrableOn_compact
    uQ).mono_set Ioo_subset_Icc_self
  change |(∫ ae in Ioo b (b+h),f (zt aG ae)) -
   ∫ ae in Ioo b (b+h),f (zt (aG+h) ae)| ≤_
  rw[←integral_sub s1 s2];refine yAI.trans ?_;rw[←i];exact yMO (s1.sub s2).norm o jC fun ae _=>mH.1 hf ⟨hx₀.1,hx₀.2.trans (by rw[two_mul,←g9];exact k2 _ hh)⟩ ⟨(k2 a hh).trans (cf hx₀.1 h),by rw[two_mul,←g9];exact cf hx₀.2 h⟩
 rw[←mul_sub,abs_mul,uW (inv_pos.mpr (jD hh))];calc
  h*((h^2)⁻¹ * |(∫ x in zz a (a+h) b (b+h),f x) -
   ∫ x in zz (a+h) (a+2*h) b (b+h),f x|)
  ≤ h*((h^2)⁻¹*(h*∫ x in zz a (a+2*h) b (b+h),g x)):=yM (yM e (bz (v8 h))) hh.le
  _=∫ x in zz a (a+2*h) b (b+h),g x:=by rw[←gY,←gY,mul_right_comm h,←sq,j6 (pow_ne_zero 2 hh.ne'),g7]
lemma pC:MeasurePreserving (fun x:E2=>zt (x 1) (x 0)) vV vV:=by
 have a:(fun x:E2=>zt (x 1) (x 0))=ck∘Prod.swap∘ck.symm:=by
  ext x i;(rcases cz i with rfl|rfl)<;>simp[ck,zt]
 rw[a];exact eT.comp
  (Measure.measurePreserving_swap.comp eT.symm)
def pB:pL (∀{f:E2→ℝ},ContDiff ℝ 1 f → ∀{a b h:ℝ},0< h → h * |(h^2)⁻¹*(∫ x in zz a (a+h) b (b+h),f x) -
  (h^2)⁻¹*(∫ x in zz a (a+h) (b+h) (b+2*h),f x)| ≤∫ x in zz a (a+h) b (b+2*h),‖gV f x‖):=⟨fun {f} hf {a} {b} {h} hh=>by
 let σ:E2 →L[ℝ] E2:=(EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
   (ContinuousLinearMap.pi fun i:Fin 2=>
    wP (if i=0 then (1:Fin 2) else 0))
 have hσ:∀ x,σ x=zt (x 1) (x 0):=fun x=>by ext i;(rcases cz i with rfl|rfl)<;>simp[σ,zt]
 have o:MeasurePreserving σ vV vV:=by simpa[funext hσ] using pC
 have m:MeasurableEmbedding σ :=(Homeomorph.mk ⟨σ,σ,fun x=>by ext i;(rcases cz i with rfl|rfl)<;>simp[hσ,zt],fun x=>by ext i;(rcases cz i with rfl|rfl)<;>simp[hσ,zt]⟩
   σ.continuous σ.continuous).measurableEmbedding
 have k:∀(ak ah af av:ℝ) (g:E2→ℝ),(∫ x in zz ak ah af av,g (σ x))=∫ y in zz af av ak ah,g y:=by
  intro ak ah af av g
  have l:σ ⁻¹' zz af av ak ah=zz ak ah af av :=by ext x;simp only[mem_preimage,hσ,zt,zz,vP,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one];exact⟨fun⟨a,b,c,d⟩=>⟨c,d,a,b⟩,fun⟨a,b,c,d⟩=>⟨c,d,a,b⟩⟩
  rw[←l,o.setIntegral_preimage_emb m]
 have e:=mF (hf.comp σ.contDiff) (a:=b) (b:=a) hh;have p:∀ x,‖gV (f∘σ) x‖=‖gV f (σ x)‖:=fun x=>by
  have hd:∀ i:Fin 2,fderiv ℝ (f∘σ) x (single 2 i 1)=fderiv ℝ f (σ x) (single 2 (if i=0 then 1 else 0) 1):=fun i=>by
   rw[((hf.differentiable one_ne_zero (σ x)).hasFDerivAt.comp x σ.hasFDerivAt).fderiv];exact gW (fderiv ℝ f (σ x)) (by (rcases cz i with rfl|rfl)<;>(ext j;(rcases cz j with rfl|rfl)<;>simp[hσ,zt]))
  have n:∀ v:E2,‖v‖ ^ 2=v 0*v 0+v 1*v 1:=fun v=>by
   rw[←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_two];simp[sq]
  have q:‖gV (f∘σ) x‖ ^ 2=‖gV f (σ x)‖ ^ 2:=by rw[n,n];simp[gV,hd,add_comm]
  rwa[sq_eq_sq₀ (yK _) (yK _)] at q
 simp_rw[Function.comp_apply,p] at e;rw[k,k,k (g:=fun y=>‖gV f y‖)] at e;exact e⟩
lemma mE{Ω:Set E2}(hΩ:IsOpen Ω)
 (u:SR Ω 1){aT aX R K:Set E2}{h:ℝ}(hh:0< h)
 (eX:IsOpen aT) (d4:IsOpen aX) (hR:IsOpen R) (hK:IsCompact K)
 (p:aT⊆R)(o:aX⊆R)(e:R⊆K)(hKΩ:K⊆Ω)
 (d:Disjoint aT aX)(j:vV K=vV aT+vV aX)(i:vV K≠⊤)
 (v:∀ f:E2→ℝ,ContDiff ℝ 1 f→ h * |(h^2)⁻¹*(∫ x in aT,f x)-(h^2)⁻¹*(∫ x in aX,f x)| ≤∫ x in R,‖gV f x‖):h * |(h^2)⁻¹*(∫ x in aT,u.val.1 x)-(h^2)⁻¹*(∫ x in aX,u.val.1 x)| ≤(∫ x in aT,‖u.val.2 x‖)+∫ x in aX,‖u.val.2 x‖:=by
 let b9 :=Ω.indicator u.val.1;let aN :=Ω.indicator u.val.2;have hu₁ :=(vI hΩ.measurableSet).2 (zV u);have hu₂ :=(vI hΩ.measurableSet).2 (z8 u);obtain⟨δ₀,hδ₀,ba⟩:=lF hK hΩ hKΩ;have g:(∫ y in K,‖aN y‖)=(∫ y in aT,‖u.val.2 y‖)+∫ y in aX,‖u.val.2 y‖:=by
  have s:aT∪aX⊆K:=(union_subset p o).trans e;have b:vV (aT∪aX)=vV K:=by rw[measure_union d d4.measurableSet,j]
  have qa:(K:Set E2) =ᵐ[vV] (aT∪aX:Set _):=ae_eq_set.2 ⟨by rw[measure_sdiff s (eX.union d4).measurableSet.nullMeasurableSet
    (b.symm▸i),b,tsub_self], by rw[Set.sdiff_eq_empty.2 s,measure_empty]⟩
  rw[vC hK.isClosed.measurableSet
   (fun y hy=>gW norm (y2 (hKΩ hy) u.val.2)),setIntegral_congr_set qa,setIntegral_union d d4.measurableSet
    ((z8 u).mono_set (p.trans (e.trans hKΩ))).norm
    ((z8 u).mono_set (o.trans (e.trans hKΩ))).norm]
 refine le_of_forall_pos_le_add fun ε hε=>?_
 have c:=mK hK.isClosed hu₂.norm;rw[g] at c;obtain⟨cP,dT⟩:=vT.1
  ((Metric.tendsto_nhds.1 c) (ε/2) (half_pos hε))
 obtain⟨δ₁,hδ₁,dN⟩:=kd hu₁ (div_pos (mul_pos hh hε) cd);obtain⟨cN,dS⟩:=exists_nat_gt (1/min δ₀ δ₁);let n:=max cP cN;let δ:ℝ:=1/((n:ℝ)+1)
 have hδ:0 < δ:=f6.mpr ds;have hδ_min:δ < min δ₀ δ₁ :=by
  rw[uG ds,←div_lt_iff₀' (lt_min hδ₀ hδ₁)];exact dS.trans (by exact_mod_cast Nat.lt_succ_of_le (uR cP cN))
 let f:=zR δ hδ b9;have r:ContDiff ℝ ∞ f:=kz hδ hu₁;have m:(∫ x,|f x-b9 x|)< h*ε/4:=by simpa[f] using dN δ hδ (hδ_min.trans_le (uU _ _))
 have a:∀(Q:Set E2),IsOpen Q→ Q⊆K→|(∫ x in Q,f x)-∫ x in Q,u.val.1 x| ≤ h*ε/4:=fun Q sn mb=>by
  have z:yI f Q vV:=(r.continuous.continuousOn.integrableOn_compact hK).mono_set mb;have t:yI u.val.1 Q vV:=(zV u).mono_set (mb.trans hKΩ);rw[←integral_sub z t];refine yAI.trans ?_;rw[vC sn.measurableSet (fun x hx=>show |f x-u.val.1 x| = |f x - Ω.indicator u.val.1 x| by
    rw[y2 (hKΩ (mb hx))])]
  exact(gA ((dB hδ hu₁).sub hu₁).norm
   (vF fun _=>yA _)).trans m.le
 have q:(∫ x in R,‖gV f x‖)≤(∫ y in aT,‖u.val.2 y‖)+(∫ y in aX,‖u.val.2 y‖)+ε/2:=by
  have w:(∫ x in R,‖gV f x‖)=∫ x in R,‖zR δ hδ aN x‖ :=vC hR.measurableSet fun x hx=>gW norm
    (oa hΩ u hδ
     (ba δ hδ (hδ_min.trans_le (g3 _ _)) x (e hx)))
  have hy:(∫ x in R,‖zR δ hδ aN x‖)≤∫ y in (⋃ x∈K,ball x δ),‖aN y‖ :=(kR hδ hu₂ hR.measurableSet).trans
    (g6 hu₂.norm.integrableOn
     (vF fun _=>yK _)
     (vF (biUnion_subset_biUnion_left e)))
  have hc:=dT n (uF cP cN);rw[dist_eq] at hc;rw[w];linarith[(abs_lt.1 hc).2]
 have d1:=a aT eX (p.trans e);have d2:=a aX d4 (o.trans e);have k: |(h^2)⁻¹*(∫ x in aT,u.val.1 x)-(h^2)⁻¹*(∫ x in aX,u.val.1 x)| ≤ |(h^2)⁻¹*(∫ x in aT,f x)-(h^2)⁻¹*(∫ x in aX,f x)| +(h^2)⁻¹*(h*ε/2):=by
  rw[←mul_sub,←mul_sub,abs_mul,abs_mul,uW (inv_pos.mpr (jD hh)),←mul_add];refine yM ?_ (bz (v8 h));have hs:(∫ x in aT,u.val.1 x)-(∫ x in aX,u.val.1 x)=((∫ x in aT,f x)-∫ x in aX,f x)-((∫ x in aT,f x)-∫ x in aT,u.val.1 x)+((∫ x in aX,f x)-∫ x in aX,u.val.1 x):=by ring
  rw[hs]
  linarith[abs_add_le (((∫ x in aT,f x)-∫ x in aX,f x) -
   ((∫ x in aT,f x)-∫ x in aT,u.val.1 x)) ((∫ x in aX,f x)-∫ x in aX,u.val.1 x),abs_sub ((∫ x in aT,f x)-∫ x in aX,f x) ((∫ x in aT,f x)-∫ x in aT,u.val.1 x)]
 have l:=yM k hh.le;rw[mul_add,show h*((h^2)⁻¹*(h*ε/2))=ε/2 by rw[mul_div_assoc,←gY,←gY,mul_right_comm h,←sq,j6 (pow_ne_zero 2 hh.ne'),g7]] at l
 linarith[v f (r.of_le (by simp))]
lemma nr{Ω:Set E2}(hΩ:IsOpen Ω)
 (u:SR Ω 1)(k:ℕ)(aS aw ax au:ℤ)
 (l:(aS - ax).natAbs+(aw - au).natAbs=1)
 (hsub₁:closure (ze k aS aw)⊆Ω)
 (hsub₂:closure (ze k ax au)⊆Ω):((5:ℝ)^k)⁻¹ * |zm k aS aw u.val.1-zm k ax au u.val.1| ≤2*((∫ x in ze k aS aw,‖u.val.2 x‖)+∫ x in ze k ax au,‖u.val.2 x‖):=by
 let h:ℝ:=((5:ℝ)^k)⁻¹;have hh:0< h:=inv_pos.mpr (ao k);have g:(h^2)⁻¹=((5:ℝ)^k)^2:=by rw[inv_pow,inv_inv]
 have c:∀(i j:ℤ),closure (ze k i j)⊆Ω→ closure (ze k (i+1) j)⊆Ω → h * |zm k i j u.val.1-zm k (i+1) j u.val.1| ≤(∫ x in ze k i j,‖u.val.2 x‖)+∫ x in ze k (i+1) j,‖u.val.2 x‖:=by
  intro i j bN jb;let a:ℝ:=(i:ℝ)/(5:ℝ)^k;let b:ℝ:=(j:ℝ)/(5:ℝ)^k
  have e1:ze k i j=zz a (a+h) b (b+h):=by
   have p1:((i:ℝ)+1)/(5:ℝ)^k=a+h:=by dsimp[a,h];ring
   have p2:((j:ℝ)+1)/(5:ℝ)^k=b+h:=by dsimp[b,h];ring
   dsimp[ze,zz];rw[p1,p2]
  have e2:ze k (i+1) j=zz (a+h) (a+2*h) b (b+h):=by
   have p1:((i:ℝ)+1)/(5:ℝ)^k=a+h:=by dsimp[a,h];ring
   have p2:((i:ℝ)+1+1)/(5:ℝ)^k=a+2*h:=by dsimp[a,h];ring
   have p3:((j:ℝ)+1)/(5:ℝ)^k=b+h:=by dsimp[b,h];ring
   simp only[ze,zz,gM,gK];rw[p1,p2,p3]
  have cp:a< a+h:=k2 a hh;have d3:b< b+h:=k2 b hh;have sG:0<2*h:=mul_pos aV hh;have dQ:a+h< a+2*h:=by{rw[two_mul,←g9];exact k2 _ hh};have ha02:a< a+2*h:=k2 a sG;have hsq:0≤(a+h-a)*(b+h-b):=by{simp only[jV];exact uN hh.le hh.le};have hsq2:0≤(a+2*h-(a+h))*(b+h-b):=by{rw[show a+2*h-(a+h)=h by ring,jV];exact uN hh.le hh.le}
  have hKΩ:cW a (a+2*h) b (b+h)⊆Ω:=fun x hx=>(le_total (x 0) (a+h)).elim (fun bR=>bN (e1.symm▸fD.1 cp d3 ⟨hx.1,bR,hx.2.2⟩)) (fun fo=>jb (e2.symm▸fD.1 dQ d3 ⟨fo,hx.2.1,hx.2.2⟩))
  have e:vV (cW a (a+2*h) b (b+h))=vV (zz a (a+h) b (b+h))+vV (zz (a+h) (a+2*h) b (b+h)):=by
   rw[gf.1 ha02.le,dW.1 cp.le,dW.1 dQ.le,←ENNReal.ofReal_add hsq hsq2];congr 1;ring
  have hr:=mE hΩ u hh cE cE cE kv.1 (fun _ ⟨p,q,r,s⟩=>⟨p,q.trans dQ,r,s⟩) (fun _ ⟨p,q,r,s⟩=>⟨cp.trans p,q,r,s⟩) eH hKΩ (vJ.2 fun _ p q=>(p.2.1.trans q.1).false) e (by simp[gf.1 ha02.le])
   (fun _ hf=>mF hf hh)
  simpa[zm,e1,e2,g] using hr
 have d:∀(i j:ℤ),closure (ze k i j)⊆Ω→ closure (ze k i (j+1))⊆Ω → h * |zm k i j u.val.1-zm k i (j+1) u.val.1| ≤(∫ x in ze k i j,‖u.val.2 x‖)+∫ x in ze k i (j+1),‖u.val.2 x‖:=by
  intro i j bN jb;let a:ℝ:=(i:ℝ)/(5:ℝ)^k;let b:ℝ:=(j:ℝ)/(5:ℝ)^k
  have e1:ze k i j=zz a (a+h) b (b+h):=by
   have p1:((i:ℝ)+1)/(5:ℝ)^k=a+h:=by dsimp[a,h];ring
   have p2:((j:ℝ)+1)/(5:ℝ)^k=b+h:=by dsimp[b,h];ring
   dsimp[ze,zz];rw[p1,p2]
  have e2:ze k i (j+1)=zz a (a+h) (b+h) (b+2*h):=by
   have p1:((i:ℝ)+1)/(5:ℝ)^k=a+h:=by dsimp[a,h];ring
   have p2:((j:ℝ)+1)/(5:ℝ)^k=b+h:=by dsimp[b,h];ring
   have p3:((j:ℝ)+1+1)/(5:ℝ)^k=b+2*h:=by dsimp[b,h];ring
   simp only[ze,zz,gM,gK];rw[p1,p2,p3]
  have cp:a< a+h:=k2 a hh;have d3:b< b+h:=k2 b hh;have dP:b+h< b+2*h:=by{rw[two_mul,←g9];exact k2 _ hh};have hsq:0≤(a+h-a)*(b+h-b):=by{simp only[jV];exact uN hh.le hh.le};have hsq2:0≤(a+h-a)*(b+2*h-(b+h)):=by{rw[show b+2*h-(b+h)=h by ring,jV];exact uN hh.le hh.le}
  have hKΩ:cW a (a+h) b (b+2*h)⊆Ω:=fun x hx=>(le_total (x 1) (b+h)).elim (fun bR=>bN (e1.symm▸fD.1 cp d3 ⟨hx.1,hx.2.1,hx.2.2.1,bR⟩)) (fun fo=>jb (e2.symm▸fD.1 cp dP ⟨hx.1,hx.2.1,fo,hx.2.2.2⟩))
  have e:vV (cW a (a+h) b (b+2*h))=vV (zz a (a+h) b (b+h))+vV (zz a (a+h) (b+h) (b+2*h)):=by
   rw[gf.1 cp.le,dW.1 cp.le,dW.1 cp.le,←ENNReal.ofReal_add hsq hsq2];congr 1;ring
  have hr:=mE hΩ u hh cE cE cE kv.1 (fun _ ⟨p,q,r,s⟩=>⟨p,q,r,s.trans dP⟩) (fun _ ⟨p,q,r,s⟩=>⟨p,q,d3.trans r,s⟩) eH hKΩ (vJ.2 fun _ p q=>(p.2.2.2.trans q.2.2.1).false) e (by simp[gf.1 cp.le])
   (fun _ hf=>pB.1 hf hh)
  simpa[zm,e1,e2,g] using hr
 have h1:h * |zm k aS aw u.val.1-zm k ax au u.val.1| ≤(∫ x in ze k aS aw,‖u.val.2 x‖)+∫ x in ze k ax au,‖u.val.2 x‖:=by
  have f:(ax=aS+1∧au=aw)∨(aS=ax+1∧au=aw)∨(ax=aS∧au=aw+1)∨(ax=aS∧aw=au+1):=by omega
  rcases f with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact c aS au hsub₁ hsub₂
  · rw[abs_sub_comm,add_comm (∫ _ in _,_)];exact c ax au hsub₂ hsub₁
  · exact d ax aw hsub₁ hsub₂
  · rw[abs_sub_comm,add_comm (∫ _ in _,_)];exact d ax au hsub₂ hsub₁
 have m:0≤(∫ x in ze k aS aw,‖u.val.2 x‖)+∫ x in ze k ax au,‖u.val.2 x‖ :=uT dv dv
 linarith
lemma pU{Ω:Set E2}(hΩ:IsOpen Ω)
 (u:SR Ω 1)(k:ℕ)(i j:ℤ)(d:closure (ze k i j)⊆Ω):((5:ℝ)^(k+1))⁻¹* |zm (k+1) (5*i+2) (5*j+2) u.val.1-zm k i j u.val.1| ≤10*∫ x in ze k i j,‖u.val.2 x‖:=by
 have hp:(0:ℝ)<(5:ℝ)^k:=ao k;let H:ℝ:=((5:ℝ)^k)⁻¹;let h:ℝ:=((5:ℝ)^(k+1))⁻¹;have hH:0< H:=inv_pos.mpr hp;have hh:0< h:=inv_pos.mpr (ao _);have ha:((i:ℝ)+1)/(5:ℝ)^k-(i:ℝ)/(5:ℝ)^k=H:=by dsimp[H];ring
 have hb:((j:ℝ)+1)/(5:ℝ)^k-(j:ℝ)/(5:ℝ)^k=H:=by dsimp[H];ring
 have hc:(((5*i+2:ℤ):ℝ)+1)/(5:ℝ)^(k+1) -
  ((5*i+2:ℤ):ℝ)/(5:ℝ)^(k+1)=h:=by dsimp[h];ring
 have hd:(((5*j+2:ℤ):ℝ)+1)/(5:ℝ)^(k+1) -
  ((5*j+2:ℤ):ℝ)/(5:ℝ)^(k+1)=h:=by dsimp[h];ring
 have p:(i:ℝ)/(5:ℝ)^k≤((5*i+2:ℤ):ℝ)/(5:ℝ)^(k+1)∧(((5*i+2:ℤ):ℝ)+1)/(5:ℝ)^(k+1)≤((i:ℝ)+1)/(5:ℝ)^k:=by
  push_cast;rw[gE]
  exact⟨(div_le_div_iff₀ hp (mul_pos hp aB)).2 (jP.mp (by{ring_nf;exact uN hp.le aV.le})),(div_le_div_iff₀ (mul_pos hp aB) hp).2 (jP.mp (by{ring_nf;exact uN hp.le aV.le}))⟩
 have o:(j:ℝ)/(5:ℝ)^k≤((5*j+2:ℤ):ℝ)/(5:ℝ)^(k+1)∧(((5*j+2:ℤ):ℝ)+1)/(5:ℝ)^(k+1)≤((j:ℝ)+1)/(5:ℝ)^k:=by
  push_cast;rw[gE]
  exact⟨(div_le_div_iff₀ hp (mul_pos hp aB)).2 (jP.mp (by{ring_nf;exact uN hp.le aV.le})),(div_le_div_iff₀ (mul_pos hp aB) hp).2 (jP.mp (by{ring_nf;exact uN hp.le aV.le}))⟩
 have a:=mG hΩ u hH hh ha hb hc hd p o
  ((fD.1 (jS.mp (ha▸hH)) (jS.mp (hb▸hH))).trans d)
 have m:(h^2)⁻¹=((5:ℝ)^(k+1))^2:=by rw[inv_pow,inv_inv]
 have f:(H^2)⁻¹=((5:ℝ)^k)^2:=by rw[inv_pow,inv_inv]
 rw[m] at a;have n:=nZ.1 hH ha hb
  ((zV u).mono_set (yB.trans d))
  (zm (k+1) (5*i+2) (5*j+2) u.val.1)
 have l: |zm (k+1) (5*i+2) (5*j+2) u.val.1-zm k i j u.val.1| ≤(H^2)⁻¹*((H+H^2/h)*∫ x in ze k i j,‖u.val.2 x‖):=by
  let c:=zm (k+1) (5*i+2) (5*j+2) u.val.1;have b:(∫ y in zz ((i:ℝ)/(5:ℝ)^k) (((i:ℝ)+1)/(5:ℝ)^k)
   ((j:ℝ)/(5:ℝ)^k) (((j:ℝ)+1)/(5:ℝ)^k),|c-u.val.1 y|)≤(H+H^2/h)*∫ x in ze k i j,‖u.val.2 x‖:=by
   refine(k1 (vC cE.measurableSet
    fun y _=>dH c (u.val.1 y))).trans a
  have h1:=n.trans (yM b (bz (v8 H)));have q:(H^2)⁻¹*(∫ y in zz ((i:ℝ)/(5:ℝ)^k)
   (((i:ℝ)+1)/(5:ℝ)^k) ((j:ℝ)/(5:ℝ)^k) (((j:ℝ)+1)/(5:ℝ)^k),u.val.1 y)=zm k i j u.val.1:=by rw[f];rfl
  rwa[q] at h1
 have e:h * |zm (k+1) (5*i+2) (5*j+2) u.val.1-zm k i j u.val.1| ≤(h*(H^2)⁻¹*(H+H^2/h))*∫ x in ze k i j,‖u.val.2 x‖:=by simpa[gY] using yM l hh.le
 have g:h*(H^2)⁻¹*(H+H^2/h)=6/5:=by rw[f];dsimp only[h,H];rw[gE,uV,inv_inv,mul_inv];set t:=(5:ℝ)^k*((5:ℝ)^k)⁻¹;linear_combination (t^2+(6/5:ℝ)*t+(6/5:ℝ))*j6 (dZ k)
 rw[g] at e;exact e.trans (yN (by norm_num) dv)
lemma z4{Ω:Set E2}(hΩ:IsOpen Ω)
 (u E:SR Ω 1)
 (o:∀ ε:ℝ,0 < ε→∃ Θ:E2→ℝ,IT Ω Θ ∧(∫ x in Ω,|(1 - Θ x)*(u.val.1 x-E.val.1 x)|)+(∫ x in Ω,|1 - Θ x| * ‖u.val.2 x-E.val.2 x‖)+(∫ x in Ω,|u.val.1 x-E.val.1 x| * ‖gV Θ x‖) < ε):tD u E=0:=by
 refine gD (le_of_forall_pos_le_add fun ε hε=>?_) (ns hΩ u E)
 rw[gZ];let d:=zw u E;obtain⟨Θ,hΘ,hΘ_err⟩:=o (ε/2) (half_pos hε);let w:E2→ℝ:=Ω.indicator (fun x=>d.val.1 x*Θ x);let g:E2→E2:=Ω.indicator (fun x=>Θ x•d.val.2 x+d.val.1 x•gV Θ x);have hw:yJ w vV:=(vI hΩ.measurableSet).2
  (de (zV d) hΘ.1.continuous hΘ.2.1)
 have m:yI (fun x=>Θ x•d.val.2 x) Ω vV:=by
  obtain⟨C,hC⟩:=hΘ.2.1.exists_bound_of_continuous hΘ.1.continuous
  refine((z8 d).norm.const_mul C).mono'
   (hΘ.1.continuous.aestronglyMeasurable.smul (z8 d).aestronglyMeasurable)
   (vF fun x=>by
    rw[jH];exact yN (hC x) (yK _))
 have qa:yI (fun x=>d.val.1 x•gV Θ x) Ω vV:=by
  have v:=fC (hΘ.1.of_le (by simp));obtain⟨C,hC⟩:=(nS hΘ.2.1).exists_bound_of_continuous v
  refine((zV d).norm.mul_const C).mono'
   ((zV d).aestronglyMeasurable.smul v.aestronglyMeasurable)
   (vF fun x=>by
    rw[jH];exact yM (hC x) (yK _))
 have hg:yJ g vV:=(vI hΩ.measurableSet).2 (m.add qa);obtain⟨δ₀,hδ₀,ba⟩:=lF hΘ.2.1 hΩ hΘ.2.2;obtain⟨δ₁,hδ₁,hmw⟩:=kd hw (div_pos hε cd);obtain⟨δ₂,hδ₂,hmg⟩:=kd hg (div_pos hε cd);let δ:ℝ:=min δ₀ (min δ₁ δ₂)/2;have hδ:0 < δ:=half_pos (lt_min hδ₀ (lt_min hδ₁ hδ₂));have hδ_lt:δ < min δ₀ (min δ₁ δ₂):=half_lt_self (lt_min hδ₀ (lt_min hδ₁ hδ₂));have hδ₀':δ < δ₀ :=hδ_lt.trans_le (g3 _ _);let φ:=zR δ hδ w;have hφ_test:IT Ω φ:=by
  let K':Set E2:=(fun p:E2×E2=>p.1+p.2) ''
    (tsupport Θ×ˢclosedBall 0 δ)
  have j:IsCompact K':=(hΘ.2.1.isCompact.prod (isCompact_closedBall 0 δ)).image (continuous_fst.add continuous_snd);have hK'Ω:K'⊆Ω:=by
   rintro _ ⟨⟨x,z⟩,⟨hx,hz⟩,rfl⟩
   exact ba δ hδ hδ₀' x hx (by simpa[wB,dist_eq_norm] using hz)
  have t:tsupport φ⊆K':=g4 (fun x hx=>by
   by_contra bl
   refine hx (oc hδ fun y hy=>?_)
   have hyΘ:y∉tsupport Θ:=fun hyK=>bl ⟨(y,x-y),⟨hyK,by rw[wB,dist_zero_right,←dist_eq_norm];exact hy.le⟩,add_sub_cancel y x⟩
   exact indicator_apply_eq_zero.2 fun _=>by
    rw[uI hyΘ,gU]) j.isClosed
  exact⟨kz hδ hw,gS j ((subset_tsupport φ).trans t),t.trans hK'Ω⟩
 have f:∀ x,gV φ x=zR δ hδ g x:=fun x=>by
  refine ob hδ hw hg x fun i=>?_
  let ψ:E2→ℝ:=fun z=>aZ δ hδ (x-z)
  have hψ:ContDiff ℝ ∞ ψ :=((bV δ hδ).contDiff_normed (n:=⊤)).comp (uE.sub contDiff_id);have hψc:HasCompactSupport ψ:=(o4 hδ (subset_univ _)).2.1;have hΘψ:IT Ω (fun z=>Θ z*ψ z):=⟨hΘ.1.mul hψ,gS hΘ.2.1
    ((Function.support_mul_subset_left Θ ψ).trans (subset_tsupport Θ)),(closure_mono (Function.support_mul_subset_left Θ ψ)).trans hΘ.2.2⟩
  have e:=d.property.2.2 _ hΘψ i;have b:∀ y,d.val.1 y*fderiv ℝ (fun z=>Θ z*ψ z) y (single 2 i 1)=(d.val.1 y*(gV Θ y) i)*ψ y+(d.val.1 y*Θ y)*fderiv ℝ ψ y (single 2 i 1):=fun y=>by
   change d.val.1 y*fderiv ℝ (Θ*ψ) y (single 2 i 1)=_
   rw[((hΘ.1.differentiable b8 y).hasFDerivAt.mul
    (hψ.differentiable b8 y).hasFDerivAt).fderiv]
   simp[gV];ring
  have j1:yI (fun y=>(d.val.1 y*(gV Θ y) i)*ψ y) Ω vV:=de (de (zV d)
    (dA (hΘ.1.of_le (by simp)) i)
    (gv hΘ.2.1 i)) hψ.continuous hψc
  have j2:yI
   (fun y=>(d.val.1 y*Θ y)*fderiv ℝ ψ y (single 2 i 1)) Ω vV:=de (de (zV d)
    hΘ.1.continuous hΘ.2.1) (dA (hψ.of_le (by simp)) i)
    (gv hψc i)
  simp_rw[b] at e;rw[vA j1 j2] at e
  have qb:yI (fun y=>(d.val.2 y) i*(Θ y*ψ y)) Ω vV:=(de (kx m i) hψ.continuous hψc).congr_fun
    (fun y _=>by simp[PiLp.smul_apply];ring) hΩ.measurableSet
  have h1:(∫ y,w y*fderiv ℝ ψ y (single 2 i 1))=∫ y in Ω,(d.val.1 y*Θ y)*fderiv ℝ ψ y (single 2 i 1):=by
   rw[←yII hΩ.measurableSet];exact wI (vF fun y=>by
    by_cases hy:y∈Ω<;>simp[w,hy])
  have h2:(∫ y,(g y) i*ψ y)=(∫ y in Ω,(d.val.2 y) i*(Θ y*ψ y))+∫ y in Ω,(d.val.1 y*(gV Θ y) i)*ψ y:=by
   rw[←vA qb j1,←yII hΩ.measurableSet];exact wI (vF fun y=>by
    by_cases hy:y∈Ω<;>simp[g,hy,gV];ring)
  rw[h1,h2];linarith
 refine(mM u E hφ_test).trans ?_
 have s:yI (fun x=>|(1 - Θ x)*d.val.1 x|) Ω vV:=((zV d).sub (de (zV d) hΘ.1.continuous hΘ.2.1)).norm.congr
   (vF fun x=>by
    change |d.val.1 x-d.val.1 x*Θ x| =_;congr 1;ring)
 have r:yI (fun x=>|φ x-w x|) Ω vV:=((dB hδ hw).sub hw).norm.integrableOn;have b1:(∫ x in Ω,|d.val.1 x - φ x|)≤(∫ x in Ω,|(1 - Θ x)*d.val.1 x|)+∫ x,|φ x-w x| :=by
  refine(yMO
   ((zV d).sub (yL.1 (co hφ_test).1)).norm
   (s.add r) hΩ.measurableSet fun x hx=>?_).trans ?_
  · change |d.val.1 x - φ x| ≤ |(1 - Θ x)*d.val.1 x| + |φ x-w x|
    have hs:d.val.1 x - φ x=(1 - Θ x)*d.val.1 x-(φ x-w x):=by simp[w,y2 hx];ring
    rw[hs];exact abs_sub _ _
  · have qc:(∫ x in Ω,((fun y=>|(1 - Θ y)*d.val.1 y|)+(fun y=>|φ y-w y|)) x)=(∫ x in Ω,|(1 - Θ x)*d.val.1 x|)+∫ x in Ω,|φ x-w x| :=vA s r
    have qe:(∫ x in Ω,|φ x-w x|)≤∫ x,|φ x-w x| :=gA ((dB hδ hw).sub hw).norm
      (vF fun _=>yA _)
    rw[qc];exact bB qe _
 have l:yI (fun x=>|1 - Θ x| * ‖d.val.2 x‖) Ω vV:=((z8 d).sub m).norm.congr (vF fun x=>by
   change ‖d.val.2 x - Θ x•d.val.2 x‖=_
   rw[show d.val.2 x - Θ x•d.val.2 x=(1 - Θ x)•d.val.2 x by rw[sub_smul,one_smul],jH,j9])
 have k:yI (fun x=>|d.val.1 x| * ‖gV Θ x‖) Ω vV:=qa.norm.congr (vF fun x=>by simp[jH])
 have q:yI (fun x=>‖zR δ hδ g x-g x‖) Ω vV:=((dB hδ hg).sub hg).norm.integrableOn;have b2:(∫ x in Ω,‖d.val.2 x-gV φ x‖)≤(∫ x in Ω,|1 - Θ x| * ‖d.val.2 x‖)+(∫ x in Ω,|d.val.1 x| * ‖gV Θ x‖)+∫ x,‖zR δ hδ g x-g x‖:=by
  have a:(∫ x in Ω,(((fun y=>|1 - Θ y| * ‖d.val.2 y‖)+(fun y=>|d.val.1 y| * ‖gV Θ y‖))+(fun y=>‖zR δ hδ g y-g y‖)) x)=(∫ x in Ω,|1 - Θ x| * ‖d.val.2 x‖)+(∫ x in Ω,|d.val.1 x| * ‖gV Θ x‖)+∫ x in Ω,‖zR δ hδ g x-g x‖ :=(vA (l.add k) q).trans (gW (·+_) (vA l k));have qd:(∫ x in Ω,‖zR δ hδ g x-g x‖)≤∫ x,‖zR δ hδ g x-g x‖ :=gA ((dB hδ hg).sub hg).norm
    (vF fun _=>yK _)
  refine(yMO
   ((z8 d).sub (yL.1 (co hφ_test).2)).norm
   ((l.add k).add q) hΩ.measurableSet fun x hx=>?_).trans
   (by rw[a];exact bB qd _)
  change ‖d.val.2 x-gV φ x‖≤ |1 - Θ x| * ‖d.val.2 x‖+ |d.val.1 x| * ‖gV Θ x‖+‖zR δ hδ g x-g x‖
  have hs:d.val.2 x-gV φ x=(1 - Θ x)•d.val.2 x-d.val.1 x•gV Θ x-(zR δ hδ g x-g x):=by
   rw[f x];ext i;simp only[g,y2 hx,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,jK];ring
  rw[hs];exact(norm_sub_le _ _).trans (bo ((norm_sub_le _ _).trans (by simp only[jH,j9];exact le_rfl)) _)
 have ew:(∫ x,|φ x-w x|) < ε/4:=by simpa[φ] using hmw δ hδ (hδ_lt.trans_le ((uU _ _).trans (g3 _ _)))
 have eg:(∫ x,‖zR δ hδ g x-g x‖) < ε/4:=hmg δ hδ (hδ_lt.trans_le ((uU _ _).trans (uU _ _)));have hΘ':(∫ x in Ω,|(1 - Θ x)*d.val.1 x|)+(∫ x in Ω,|1 - Θ x| * ‖d.val.2 x‖)+(∫ x in Ω,|d.val.1 x| * ‖gV Θ x‖) < ε/2:=hΘ_err;exact(gX b1 b2).trans (gF (k1 (by ring)) ((gX hΘ'.le (gX ew.le eg.le)).trans (k1 (by ring))))
lemma kc(cx cy r:ℝ)(z:E2):zg cx cy r z=r•z+zt cx cy:=by
 ext i;(rcases cz i with rfl|rfl)<;>simp[zg,zt,add_comm]
def ct(cx cy r:ℝ):E2→E2:=zg (-(r⁻¹*cx)) (-(r⁻¹*cy)) r⁻¹
lemma d9{cx cy r:ℝ}(hr:r≠0)(z:E2):ct cx cy r (zg cx cy r z)=z:=by
 ext i
 (rcases cz i with rfl|rfl)<;>
  (simp only[ct,zg,Fin.zero_eta,Fin.mk_one,Fin.isValue,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one];first|linear_combination z 0*j8 hr|linear_combination z 1*j8 hr)
lemma mD{cx cy r:ℝ}(hr:r≠0)(x:E2):zg cx cy r (ct cx cy r x)=x:=by
 ext i
 (rcases cz i with rfl|rfl)<;>
  (simp only[ct,zg,Fin.zero_eta,Fin.mk_one,Fin.isValue,WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one];first|linear_combination (x 0-cx)*j6 hr|linear_combination (x 1-cy)*j6 hr)
lemma eS(cx cy r:ℝ):ContDiff ℝ ∞ (zg cx cy r):=by
 have a:zg cx cy r=fun z=>r•z+zt cx cy:=funext (kc cx cy r);rw[a];exact((uE (c:=r)).smul contDiff_id).add uE
lemma nV{cx cy r:ℝ}{ψ:E2→ℝ}
 {z:E2}(hψ:DifferentiableAt ℝ ψ (zg cx cy r z))
 (i:Fin 2):fderiv ℝ (ψ∘zg cx cy r) z (single 2 i 1)=r*fderiv ℝ ψ (zg cx cy r z) (single 2 i 1):=by
 have a:zg cx cy r=fun w=>r•w+zt cx cy:=funext (kc cx cy r);have hτ:HasFDerivAt (zg cx cy r)
  (r•ContinuousLinearMap.id ℝ E2) z:=by
  rw[a];simpa using ((hasFDerivAt_id z).const_smul r).add_const (zt cx cy)
 rw[(hψ.hasFDerivAt.comp z hτ).fderiv];simp
lemma nT{cx cy r:ℝ}{ψ:E2→ℝ}
 (hψ:Differentiable ℝ ψ) (z:E2):gV (ψ∘zg cx cy r) z=r•gV ψ (zg cx cy r z):=by
 ext i;simp[gV,nV (hψ _) i]
lemma kQ{cx cy r:ℝ}(hr:r≠0)
 (A:Set E2):zg cx cy r '' A=ct cx cy r ⁻¹' A:=by
 ext x;constructor
 · rintro⟨z,hz,rfl⟩;change ct cx cy r (zg cx cy r z)∈A
   rwa[d9 hr]
 · intro hx;exact⟨ct cx cy r x,hx,mD hr x⟩
def lG:pL (∀{cx cy r:ℝ},0< r → Measure.map (zg cx cy r) vV=ofReal ((r⁻¹)^2)•vV):=⟨fun {cx} {cy} {r} hr=>by
 refine Measure.ext fun B hB=>?_
 rw[Measure.map_apply (eS cx cy r).continuous.measurable hB,Measure.smul_apply,jK];let dn:Set E2:=(fun x=>x+zt cx cy) ⁻¹' B;have b:zg cx cy r ⁻¹' B=(fun w=>r⁻¹•w) '' dn :=by
  ext z;constructor
  · intro hz
    exact⟨r•z,by simpa[dn,kc] using hz,inv_smul_smul₀ hr.ne' z⟩
  · rintro⟨w,hw,rfl⟩
    simpa[dn,kc,smul_inv_smul₀ hr.ne'] using hw
 have a:vV ((fun w=>r⁻¹•w) '' dn)=ofReal |(r⁻¹)^Module.finrank ℝ E2| * vV dn :=Measure.addHaar_smul vV r⁻¹ dn;rw[b,a,finrank_euclideanSpace_fin,uW (pow_pos (inv_pos.2 hr) 2),measure_preimage_add_right]⟩
lemma h9{F:Type*}[NormedAddCommGroup F]{cx cy r:ℝ}
 (hr:0< r){A:Set E2}(hA:MeasurableSet A)
 (g:E2→ F):yI g (zg cx cy r '' A) vV↔ yI (fun z=>g (zg cx cy r z)) A vV:=by
 have e:MeasurableSet (zg cx cy r '' A):=by
  rw[kQ hr.ne'];exact(eS _ _ _).continuous.measurable hA
 have b:Function.Injective (zg cx cy r):=Function.LeftInverse.injective (d9 hr.ne');have d:(fun z=>(zg cx cy r '' A).indicator g (zg cx cy r z))=A.indicator (fun z=>g (zg cx cy r z)):=by
  ext z;by_cases hz:z∈A<;>simp[hz,b.mem_set_image]
 have a:∀ {ak ah s:ℝ} (hs:0< s) {f:E2→ F},yJ f vV→ yJ (fun z=>f (zg ak ah s z)) vV:=by
  intro ak ah s hs f hf
  have hm:yJ f (Measure.map (zg ak ah s) vV):=by rw[lG.1 hs];exact hf.smul_measure ofReal_ne_top
  exact hm.comp_measurable (eS ak ah s).continuous.measurable
 rw[←vI e,←vI hA,←d]
 refine⟨a hr,fun hi=>?_⟩
 exact(a (ak := -(r⁻¹*cx)) (ah := -(r⁻¹*cy)) (inv_pos.2 hr) hi).congr
  (vF fun x=>gW ((zg cx cy r '' A).indicator g) (mD hr.ne' x))
def eG:pL (∀{cx cy r:ℝ},0< r → ∀{A:Set E2},MeasurableSet A → ∀(g:E2→ℝ),(∫ x in zg cx cy r '' A,g x)=r^2*∫ z in A,g (zg cx cy r z)):=⟨fun {cx} {cy} {r} hr {A} hA g=>by
 have c:MeasurableSet (zg cx cy r '' A):=by
  rw[kQ hr.ne'];exact(eS _ _ _).continuous.measurable hA
 have b:Function.Injective (zg cx cy r):=Function.LeftInverse.injective (d9 hr.ne');have a:(fun z=>(zg cx cy r '' A).indicator g (zg cx cy r z))=A.indicator (fun z=>g (zg cx cy r z)):=by
  ext z;by_cases hz:z∈A<;>simp[hz,b.mem_set_image]
 rw[←yII c,←yII hA,←a]
 by_cases hi:yJ ((zg cx cy r '' A).indicator g) vV
 · have e:yJ ((zg cx cy r '' A).indicator g)
    (Measure.map (zg cx cy r) vV):=by
    rw[lG.1 hr];exact hi.smul_measure ofReal_ne_top
   have d:=integral_map (eS cx cy r).continuous.aemeasurable
    e.aestronglyMeasurable
   rw[lG.1 hr,integral_smul_measure,gT (v8 r⁻¹),jK] at d;rw[←d,inv_pow,mul_inv_cancel_left₀ (pow_ne_zero 2 hr.ne')]
 · have f:¬yJ
    (fun z=>(zg cx cy r '' A).indicator g (zg cx cy r z)) vV:=fun h=>hi ((vI c).2 ((h9 hr hA g).2
     ((vI hA).1 (a▸h))))
   rw[integral_undef hi,integral_undef f,gU]⟩
lemma o5{cx cy r:ℝ}(hr:r≠0)
 {A:Set E2}{ψ:E2→ℝ}
 (hψ:IT (zg cx cy r '' A) ψ):IT A (ψ∘zg cx cy r):=by
 have hK:IsCompact (ct cx cy r '' tsupport ψ):=hψ.2.1.isCompact.image (eS _ _ _).continuous;have a:tsupport (ψ∘zg cx cy r)⊆ct cx cy r '' tsupport ψ :=g4 (fun z hz=>⟨zg cx cy r z,subset_tsupport ψ hz,d9 hr z⟩) hK.isClosed
 refine⟨hψ.1.comp (eS cx cy r),gS hK ((subset_tsupport _).trans a),a.trans ?_⟩
 rintro _ ⟨x,hx,rfl⟩
 obtain⟨z,hz,rfl⟩:=hψ.2.2 hx;rwa[d9 hr]
lemma o6{cx cy r:ℝ}(hr:r≠0)
 {A:Set E2}{φ:E2→ℝ}
 (hφ:IT A φ):IT (zg cx cy r '' A) (φ∘ct cx cy r):=by
 have a:ct cx cy r '' (zg cx cy r '' A)=A:=by
  ext z;constructor
  · rintro⟨_,⟨w,hw,rfl⟩,rfl⟩;rwa[d9 hr]
  · intro hz;exact⟨zg cx cy r z,⟨z,hz,rfl⟩,d9 hr z⟩
 exact o5 (inv_ne_zero hr) (a.symm▸hφ)
def pA:pL (∀{S:Set E2},IsOpen S → ∀{cx cy r:ℝ},0< r → ∀(W:SR (zg cx cy r '' S) 1),MemLp (fun z=>W.val.1 (zg cx cy r z)) 1 (vV.restrict S)∧MemLp (fun z=>r•W.val.2 (zg cx cy r z)) 1 (vV.restrict S)∧∀ φ,IT S φ→∀ i:Fin 2,(∫ z in S,W.val.1 (zg cx cy r z)*fderiv ℝ φ z (single 2 i 1))= -(∫ z in S,((r•W.val.2 (zg cx cy r z)) i)*φ z)):=⟨fun {S} hS {cx} {cy} {r} hr W=>by
 refine⟨yL.2 ((h9 hr hS.measurableSet _).1
  (zV W)),yL.2 (((h9 hr hS.measurableSet _).1
   (z8 W)).smul r),fun φ hφ i=>?_⟩
 have a:=W.property.2.2 (φ∘ct cx cy r)
  (o6 hr.ne' hφ) i
 rw[eG.1 hr hS.measurableSet,eG.1 hr hS.measurableSet] at a;have hl:∀ z,W.val.1 (zg cx cy r z)*fderiv ℝ (φ∘ct cx cy r) (zg cx cy r z) (single 2 i 1)=r⁻¹*(W.val.1 (zg cx cy r z)*fderiv ℝ φ z (single 2 i 1)):=fun z=>by
  rw[ct,nV (hφ.1.differentiable b8 _)];change _ * (r⁻¹*fderiv ℝ φ (ct cx cy r (zg cx cy r z)) _)=_;rw[d9 hr.ne'];ring
 have b:∀ z,(W.val.2 (zg cx cy r z)) i*(φ∘ct cx cy r) (zg cx cy r z)=r⁻¹*(((r•W.val.2 (zg cx cy r z)) i)*φ z):=fun z=>by
  rw[Function.comp_apply,d9 hr.ne',PiLp.smul_apply,jK,←gY,inv_mul_cancel_left₀ hr.ne']
 simp_rw[hl,b,vM] at a
 have c:0< r^2*r⁻¹:=mul_pos (jD hr) (inv_pos.mpr hr)
 nlinarith⟩
def dV{S:Set E2}(hS:IsOpen S)
 {cx cy r:ℝ} (hr:0< r) (W:SR (zg cx cy r '' S) 1):SR S 1:=⟨(fun z=>W.val.1 (zg cx cy r z),fun z=>r•W.val.2 (zg cx cy r z)),pA.1 hS hr W⟩
lemma rv{S:Set E2}(hS:IsOpen S)
 {cx cy r:ℝ} (hr:r≠0):IsOpen (zg cx cy r '' S):=by
 rw[kQ hr];exact hS.preimage (eS _ _ _).continuous
lemma lK{A G:Set E2}
 (hA:IsOpen A)(f:closure A∩G=A){φ:E2→ℝ}
 (hφ:IT G φ):IT A (A.indicator φ):=by
 have i:ContDiff ℝ ∞ (A.indicator φ):=contDiff_iff_contDiffAt.2 fun x=>by
  by_cases a:x∈A
  · exact hφ.1.contDiffAt.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.2
     ⟨A,hA.mem_nhds a,fun _ hy=>y2 hy φ⟩)
  · by_cases d:x∈closure A
    · have g:x∉tsupport φ:=fun h=>a (f▸⟨d,hφ.2.2 h⟩)
      exact contDiffAt_const (c:=(0:ℝ)).congr_of_eventuallyEq
       (Filter.eventuallyEq_iff_exists_mem.2
        ⟨(tsupport φ)ᶜ,(uP φ).isOpen_compl.mem_nhds g,fun y hy=>indicator_apply_eq_zero.2 fun _=>uI hy⟩)
    · exact contDiffAt_const (c:=(0:ℝ)).congr_of_eventuallyEq
       (Filter.eventuallyEq_iff_exists_mem.2
        ⟨(closure A)ᶜ,jN.isOpen_compl.mem_nhds d,fun _ hy=>y1 (fun h=>hy (yB h)) φ⟩)
 have e:tsupport (A.indicator φ)⊆closure A∩tsupport φ :=g4 (fun x hx=>by
   have b:A.indicator φ x≠0:=hx
   by_cases a:x∈A
   · rw[y2 a] at b;exact⟨yB a,subset_tsupport φ b⟩
   · exact absurd (y1 a φ) b)
   (jN.inter (uP φ))
 exact⟨i,gS hφ.2.1
  ((subset_tsupport _).trans (e.trans inter_subset_right)),e.trans fun _ ⟨h1,h2⟩=>f▸⟨h1,hφ.2.2 h2⟩⟩
lemma lE{A:Set E2}(hA:IsOpen A)
 (φ:E2→ℝ) {x:E2} (hx:x∈A):fderiv ℝ (A.indicator φ) x=fderiv ℝ φ x:=Filter.EventuallyEq.fderiv_eq (Filter.eventuallyEq_iff_exists_mem.2
  ⟨A,hA.mem_nhds hx,fun _ hy=>y2 hy φ⟩)
lemma rt{T M Ω:Set E2}
 (hT:IsOpen T)(a:T⊆M)(hMΩ:M⊆Ω)(f:closure T∩Ω=T)
 (U:SR Ω 1):MemLp (T.indicator U.val.1) 1 (vV.restrict M)∧MemLp (T.indicator U.val.2) 1 (vV.restrict M)∧∀ φ,IT M φ→∀ i:Fin 2,(∫ x in M,T.indicator U.val.1 x*fderiv ℝ φ x (single 2 i 1))= -(∫ x in M,(T.indicator U.val.2 x) i*φ x):=by
 have hTΩ:T⊆Ω:=a.trans hMΩ;have h1:yJ (T.indicator U.val.1) vV:=(vI hT.measurableSet).2 ((zV U).mono_set hTΩ);have h2:yJ (T.indicator U.val.2) vV:=(vI hT.measurableSet).2 ((z8 U).mono_set hTΩ)
 refine⟨yL.2 h1.integrableOn,yL.2 h2.integrableOn,fun φ hφ i=>?_⟩
 have d:closure T∩M=T:=Subset.antisymm (fun _ ⟨p,q⟩=>f▸⟨p,hMΩ q⟩) (subset_inter yB a);have hφT:IT T (T.indicator φ):=lK hT d hφ;have c:=U.property.2.2 (T.indicator φ) (lJ hφT hTΩ) i;have hl:(∫ x in M,T.indicator U.val.1 x*fderiv ℝ φ x (single 2 i 1))=∫ x in Ω,U.val.1 x*fderiv ℝ (T.indicator φ) x (single 2 i 1):=by
  have e1:(∫ x in M,T.indicator U.val.1 x*fderiv ℝ φ x (single 2 i 1))=∫ x in T,U.val.1 x*fderiv ℝ φ x (single 2 i 1):=by
   have hi:(fun x=>T.indicator U.val.1 x*fderiv ℝ φ x (single 2 i 1))=T.indicator (fun x=>U.val.1 x*fderiv ℝ φ x (single 2 i 1)):=by
    ext x;by_cases hx:x∈T<;>simp[hx]
   rw[hi,setIntegral_indicator hT.measurableSet,vH a]
  have e2:(∫ x in Ω,U.val.1 x*fderiv ℝ (T.indicator φ) x (single 2 i 1))=∫ x in T,U.val.1 x*fderiv ℝ φ x (single 2 i 1):=by
   have hi:(fun x=>U.val.1 x*fderiv ℝ (T.indicator φ) x (single 2 i 1))=T.indicator (fun x=>U.val.1 x*fderiv ℝ φ x (single 2 i 1)):=by
    ext x
    by_cases hx:x∈T
    · simp[hx,lE hT φ hx]
    · have b:x∉tsupport (T.indicator φ):=fun h=>hx (hφT.2.2 h)
      simp[hx,gw b]
   rw[hi,setIntegral_indicator hT.measurableSet,vH hTΩ]
  rw[e1,e2]
 have e:(∫ x in Ω,(U.val.2 x) i*T.indicator φ x)=∫ x in M,(T.indicator U.val.2 x) i*φ x:=by
  have p1:(fun x=>(U.val.2 x) i*T.indicator φ x)=T.indicator (fun x=>(U.val.2 x) i*φ x):=by
   ext x;by_cases hx:x∈T<;>simp[hx]
  have p2:(fun x=>(T.indicator U.val.2 x) i*φ x)=T.indicator (fun x=>(U.val.2 x) i*φ x):=by
   ext x;by_cases hx:x∈T<;>simp[hx]
  rw[p1,p2,setIntegral_indicator hT.measurableSet,setIntegral_indicator hT.measurableSet,vH hTΩ,vH a]
 rw[hl,c,e]
def dE{T M Ω:Set E2}
 (hT:IsOpen T)(b:T⊆M)(hMΩ:M⊆Ω)(a:closure T∩Ω=T)
 (U:SR Ω 1):SR M 1:=⟨(T.indicator U.val.1,T.indicator U.val.2),rt hT b hMΩ a U⟩
def cc(r:ℝ)(φ:ℕ→ℝ):ℕ→ℝ
|0=>r^2*φ 0
|n+1=>r*φ (n+1)
lemma pz{S T Ω:Set E2}(hS:IsOpen S)
 {cx cy r:ℝ}(a:0< r)(h:r≤1)
 (hT:IsOpen T)(d:T⊆zg cx cy r '' S)
 (hSΩ:zg cx cy r '' S⊆Ω) (l:closure T∩Ω=T)
 {Φ:SR S 1→ℕ→ℝ} {aE:ℝ} (bj:1≤ aE)
 (h0:∀ u,|Φ u 0| ≤ aE*((∫ x in S,|u.val.1 x|)+∫ x in S,‖u.val.2 x‖))
 (b:∀ u,Summable (fun n:ℕ=>|Φ u (n+1)|)∧(∑' n:ℕ,|Φ u (n+1)|)≤ aE*∫ x in S,‖u.val.2 x‖)
 (U:SR Ω 1):let u:=dV hS a (dE hT d hSΩ l U)
 Summable (fun k=>|cc r (Φ u) k|)∧(∑' k,|cc r (Φ u) k|)≤2*aE*((∫ x in T,|U.val.1 x|)+∫ x in T,‖U.val.2 x‖):=by
 intro u
 have g:Summable (fun n:ℕ=>|cc r (Φ u) (n+1)|):=by simpa[cc,abs_mul,uW a] using (b u).1.mul_left r
 have f:Summable (fun k:ℕ=>|cc r (Φ u) k|):=(summable_nat_add_iff 1).1 g;have j:r^2*(∫ z in S,|u.val.1 z|)=∫ x in T,|U.val.1 x| :=by
  change r^2*(∫ z in S,|T.indicator U.val.1 (zg cx cy r z)|)=_;rw[←eG.1 a hS.measurableSet (fun x=>|T.indicator U.val.1 x|)]
  have hi:(fun x=>|T.indicator U.val.1 x|)=T.indicator (fun x=>|U.val.1 x|):=by ext x;by_cases hx:x∈T<;>[rw[y2 hx,y2 hx];rw[y1 hx,y1 hx,abs_zero]]
  rw[hi,setIntegral_indicator hT.measurableSet,vH d]
 have i:r*(∫ z in S,‖u.val.2 z‖)=∫ x in T,‖U.val.2 x‖:=by
  have c:r^2*(∫ z in S,‖u.val.2 z‖)=r*∫ x in T,‖U.val.2 x‖:=by
   have hs:∀ z,‖u.val.2 z‖=r*‖T.indicator U.val.2 (zg cx cy r z)‖:=fun z=>by
    simp[u,dV,dE,jH,uW a]
   simp_rw[hs,vM];rw[←gY,gG (r^2) r,gY,←eG.1 a hS.measurableSet (fun x=>‖T.indicator U.val.2 x‖)]
   congr 1
   have hi:(fun x=>‖T.indicator U.val.2 x‖)=T.indicator (fun x=>‖U.val.2 x‖):=by ext x;by_cases hx:x∈T<;>[rw[y2 hx,y2 hx];rw[y1 hx,y1 hx,norm_zero]]
   rw[hi,setIntegral_indicator hT.measurableSet,vH d]
  refine mul_left_cancel₀ a.ne' ?_
  rw[←gY,←sq,c]
 have p: |cc r (Φ u) 0| ≤ aE*((∫ x in T,|U.val.1 x|)+∫ x in T,‖U.val.2 x‖):=by
  rw[cc,abs_mul,uW (jD a)];have h1:=yM (h0 u) (v8 r);have h2:r^2*(∫ z in S,‖u.val.2 z‖)=r*∫ x in T,‖U.val.2 x‖:=by rw[sq,gY,i]
  rw[show r^2*(aE*((∫ x in S,|u.val.1 x|)+∫ x in S,‖u.val.2 x‖))=aE*(r^2*(∫ x in S,|u.val.1 x|)+r^2*∫ x in S,‖u.val.2 x‖) by ring,j,h2] at h1;have e:r*(∫ x in T,‖U.val.2 x‖)≤∫ x in T,‖U.val.2 x‖ :=jE dv h;exact h1.trans (yM (bB e _) (bf bj))
 have o:(∑' n:ℕ,|cc r (Φ u) (n+1)|)≤ aE*∫ x in T,‖U.val.2 x‖:=by
  simp only[cc,abs_mul,uW a,tsum_mul_left];exact(yM (b u).2 a.le).trans (by rw[←gY,gG r aE,gY,i])
 refine⟨f,?_⟩
 rw[f.tsum_eq_zero_add];exact(gX p o).trans (gF (bB (yM (u9 ko) (bf bj)) _) (k1 (by ring)))
lemma pw{S T Ω:Set E2}(hS:IsOpen S)
 {cx cy r:ℝ}(a:0< r)(qc:r≤1)
 (hT:IsOpen T)(b:T⊆zg cx cy r '' S)
 (hSΩ:zg cx cy r '' S⊆Ω) (j:closure T∩Ω=T)
 {φseq:ℕ→ℝ} {ar:ℝ} (aH:1≤ ar)
 (s:Summable (fun k=>|cc r φseq k|))
 (D:SR Ω 1)(E:SR S 1)
 (o:tD (dV hS a (dE hT b hSΩ j D)) E=0)
 (qa:(∫ z in S,|E.val.1 z|)≤ ar*(|φseq 0| +∑' n:ℕ,|φseq (n+1)|))
 (y:(∫ z in S,‖E.val.2 z‖)≤ ar*∑' n:ℕ,|φseq (n+1)|)
 {η:ℝ} (hη:0 < η):∃ φm,IT T φm∧(∫ x in T,|D.val.1 x - φm x|)+(∫ x in T,‖D.val.2 x-gV φm x‖)≤2*ar*(∑' k,|cc r φseq k|)+η:=by
 let W:=dE hT b hSΩ j D;let u:=dV hS a W;obtain⟨φ₀,hφ₀,hφ₀_lt⟩:=rr u E (div_pos hη a);rw[o,gZ] at hφ₀_lt;let τi:=ct cx cy r;have hχ:IT (zg cx cy r '' S) (φ₀∘τi):=o6 a.ne' hφ₀;have g:closure T∩(zg cx cy r '' S)=T:=Subset.antisymm (fun _ ⟨p,q⟩=>j▸⟨p,hSΩ q⟩) (subset_inter yB b);let φm:=T.indicator (φ₀∘τi);have hφm:IT T φm:=lK hT g hχ
 refine⟨φm,hφm,?_⟩
 have e:yI (fun x=>E.val.1 (τi x)) (zg cx cy r '' S) vV:=(h9 a hS.measurableSet (fun x=>E.val.1 (τi x))).2
   ((zV E).congr_fun (fun z _=>by simp[τi,d9 a.ne'])
    hS.measurableSet)
 have d:yI (fun x=>r⁻¹•E.val.2 (τi x)) (zg cx cy r '' S) vV:=((h9 a hS.measurableSet (fun x=>E.val.2 (τi x))).2
   ((z8 E).congr_fun (fun z _=>by simp[τi,d9 a.ne'])
    hS.measurableSet)).smul r⁻¹
 have h1:(∫ x in T,|D.val.1 x - φm x|)≤ r^2*(∫ z in S,|u.val.1 z-E.val.1 z - φ₀ z|)+r^2*∫ z in S,|E.val.1 z| :=by
  have j1:yI (fun x=>|W.val.1 x-E.val.1 (τi x)-(φ₀∘τi) x|)
   (zg cx cy r '' S) vV:=(((zV W).sub e).sub (yL.1 (co hχ).1)).norm
  have j2:yI (fun x=>|E.val.1 (τi x)|) (zg cx cy r '' S) vV:=e.norm
  refine(yMO
   (((zV D).mono_set (b.trans hSΩ)).sub
    (yL.1 (co hφm).1)).norm
   ((j1.add j2).mono_set b) hT.measurableSet fun x hx=>?_).trans ?_
  · change |D.val.1 x - φm x| ≤ |W.val.1 x-E.val.1 (τi x)-(φ₀∘τi) x| + |E.val.1 (τi x)|
    have hs:D.val.1 x - φm x=(W.val.1 x-E.val.1 (τi x)-(φ₀∘τi) x)+E.val.1 (τi x):=by
     simp[W,dE,φm,y2 hx];ring
    rw[hs];exact abs_add_le _ _
  · refine(g6 (j1.add j2)
     (vF
      (Pi.le_def.2 fun _=>uT (yA _) (yA _)))
     (vF b)).trans (k1 ((vA j1 j2).trans ?_))
    rw[eG.1 a hS.measurableSet,eG.1 a hS.measurableSet];have hτi:∀ z,τi (zg cx cy r z)=z:=d9 a.ne';exact congrArg₂ (·+·)
     (gW (r^2*·) (vC hS.measurableSet fun z _=>by
      dsimp only[Function.comp_apply,u,dV];rw[hτi z]))
     (gW (r^2*·) (vC hS.measurableSet fun z _=>by rw[hτi z]))
 have h2:(∫ x in T,‖D.val.2 x-gV φm x‖)≤ r*(∫ z in S,‖u.val.2 z-E.val.2 z-gV φ₀ z‖)+r*∫ z in S,‖E.val.2 z‖:=by
  have j1:yI
   (fun x=>‖W.val.2 x-r⁻¹•E.val.2 (τi x)-gV (φ₀∘τi) x‖)
   (zg cx cy r '' S) vV:=(((z8 W).sub d).sub (yL.1 (co hχ).2)).norm
  have j2:yI (fun x=>‖r⁻¹•E.val.2 (τi x)‖)
   (zg cx cy r '' S) vV:=d.norm
  refine(yMO
   (((z8 D).mono_set (b.trans hSΩ)).sub
    (yL.1 (co hφm).2)).norm
   ((j1.add j2).mono_set b) hT.measurableSet fun x hx=>?_).trans ?_
  · change ‖D.val.2 x-gV φm x‖ ≤‖W.val.2 x-r⁻¹•E.val.2 (τi x)-gV (φ₀∘τi) x‖+‖r⁻¹•E.val.2 (τi x)‖
    have hgφ:gV φm x=gV (φ₀∘τi) x:=by ext i;simp[gV,φm,lE hT _ hx]
    have hs:D.val.2 x-gV φm x=(W.val.2 x-r⁻¹•E.val.2 (τi x)-gV (φ₀∘τi) x)+r⁻¹•E.val.2 (τi x):=by
     simp only[W,dE,y2 hx,hgφ];rw[sub_right_comm,jR]
    rw[hs];exact norm_add_le _ _
  · refine(g6 (j1.add j2)
     (vF
      (Pi.le_def.2 fun _=>uT (yK _) (yK _)))
     (vF b)).trans (k1 ((vA j1 j2).trans ?_))
    rw[eG.1 a hS.measurableSet,eG.1 a hS.measurableSet];have hτi:∀ z,τi (zg cx cy r z)=z:=d9 a.ne';have s1:∀ z,‖W.val.2 (zg cx cy r z) -
     r⁻¹•E.val.2 (τi (zg cx cy r z)) -
     gV (φ₀∘τi) (zg cx cy r z)‖ =r⁻¹*‖u.val.2 z-E.val.2 z-gV φ₀ z‖:=fun z=>by
     have v:gV (φ₀∘τi) (zg cx cy r z)=r⁻¹•gV φ₀ z:=by
      change gV (φ₀∘zg (-(r⁻¹*cx)) (-(r⁻¹*cy)) r⁻¹) _=_;rw[nT (hφ₀.1.differentiable b8)];exact gW (r⁻¹•·) (gW (gV φ₀) (hτi z))
     have f:W.val.2 (zg cx cy r z)-r⁻¹•E.val.2 z-r⁻¹•gV φ₀ z=r⁻¹•(u.val.2 z-E.val.2 z-gV φ₀ z):=by
      change _=r⁻¹•(r•W.val.2 (zg cx cy r z)-E.val.2 z-gV φ₀ z);rw[smul_sub,smul_sub,inv_smul_smul₀ a.ne']
     rw[v,hτi z,f,jH,Real.norm_of_nonneg (inv_nonneg.2 a.le)]
    have s2:∀ z,‖r⁻¹•E.val.2 (τi (zg cx cy r z))‖=r⁻¹*‖E.val.2 z‖:=fun z=>by
     rw[hτi z,jH,Real.norm_of_nonneg (inv_nonneg.2 a.le)]
    simp_rw[s1,s2,vM];rw[sq,gY,mul_inv_cancel_left₀ a.ne',gY,mul_inv_cancel_left₀ a.ne']
 have t:r^2≤ r:=by rw[sq];exact jE a.le qc
 have w:r^2*(∫ z in S,|u.val.1 z-E.val.1 z - φ₀ z|)+r*(∫ z in S,‖u.val.2 z-E.val.2 z-gV φ₀ z‖)≤η:=by
  have qb:0≤∫ z in S,|u.val.1 z-E.val.1 z - φ₀ z| :=ko;exact(bo (yN t qb) _).trans (by rw[←mul_add];exact(yM hφ₀_lt.le a.le).trans (k1 (mul_div_cancel₀ η a.ne')))
 have l:(∑' k,|cc r φseq k|)=r^2 * |φseq 0| +r*∑' n,|φseq (n+1)| :=by
  rw[s.tsum_eq_zero_add];simp[cc,abs_mul,uW a,uW (jD a),tsum_mul_left]
 have c:0≤∑' n,|φseq (n+1)| :=db;have qf:r^2*(∫ z in S,|E.val.1 z|)≤ ar*∑' k,|cc r φseq k| :=by
  have qd:r^2*(∑' n,|φseq (n+1)|)≤ r*∑' n,|φseq (n+1)| :=yN t c;rw[l];exact(yM qa (v8 r)).trans (by rw[←gY,gG (r^2) ar,gY,mul_add];exact yM (bB qd _) (bf aH))
 have qe:r*(∫ z in S,‖E.val.2 z‖)≤ ar*∑' k,|cc r φseq k| :=by rw[l];exact(yM y a.le).trans (by rw[←gY,gG r ar,gY];exact yM (u9 (uN (v8 r) (yA _))) (bf aH))
 linarith
lemma z5{S:Set E2}
 (hS:IsOpen S)(qP:IsBounded S)
 (Φ:SR S 1→ℕ→ℝ) (aE ar:ℝ) (bj:1≤ aE) (aH:1≤ ar)
 (qv:∀ u v n,Φ u n - Φ v n=Φ (zw u v) n)
 (ql:∀ u φ (hφ:IT S φ) n,Φ (zw u (zG S hS φ hφ)) n=Φ u n)
 (h0:∀ u,|Φ u 0| ≤ aE*((∫ x in S,|u.val.1 x|)+∫ x in S,‖u.val.2 x‖))
 (qz:∀ u,Summable (fun n:ℕ=>|Φ u (n+1)|)∧(∑' n:ℕ,|Φ u (n+1)|)≤ aE*∫ x in S,‖u.val.2 x‖)
 (qC:∀ u,∃ E:SR S 1,tD u E=0∧(∫ x in S,|E.val.1 x|)≤ ar*(|Φ u 0| +∑' n:ℕ,|Φ u (n+1)|)∧(∫ x in S,‖E.val.2 x‖)≤ ar*∑' n:ℕ,|Φ u (n+1)|)
 (cx cy r:ℕ→ℝ)(hr:∀ m,0< r m∧r m≤1)
 (Ω:Set E2)
 (hΩ_eq:Ω=⋃ m:ℕ,zg (cx m) (cy m) (r m) '' S)
 (qb:ℕ→Set E2)
 (qq:∀ m:ℕ,IsOpen (qb m)∧closure (zg (cx m) (cy m) (r m) '' S)⊆qb m∧Ω∩qb m=zg (cx m) (cy m) (r m) '' S):∃ Ψ:SR Ω 1→ℕ→ℝ,(∀ U V n,Ψ U n - Ψ V n=Ψ (zw U V) n)∧(∀ U,Summable (fun n:ℕ=>|Ψ U n|))∧∀ U V:SR Ω 1,Summable (fun n:ℕ=>|Ψ U n - Ψ V n|)∧tD U V/(2*ar)≤(∑' n:ℕ,|Ψ U n - Ψ V n|)∧(∑' n:ℕ,|Ψ U n - Ψ V n|)≤2*aE*tD U V:=by
 have _:=qP.subset_ball 0;let Sm:ℕ→Set E2:=fun m=>zg (cx m) (cy m) (r m) '' S
 have l:∀ m,IsOpen (Sm m):=fun m=>rv hS (hr m).1.ne';have e:∀ m,Sm m⊆Ω:=fun m=>hΩ_eq▸vO Sm m;have hΩ_open:IsOpen Ω:=hΩ_eq▸isOpen_iUnion l
 have qg:∀ m,closure (Sm m)∩Ω=Sm m:=fun m=>Subset.antisymm (fun x ⟨hc,hΩ⟩=>by
   change x∈zg (cx m) (cy m) (r m) '' S;rw[←(qq m).2.2];exact⟨hΩ,(qq m).2.1 hc⟩)
   (subset_inter yB (e m))
 let Tm:ℕ→Set E2:=fun m=>Sm m \ ⋃ k∈range m,Sm k
 have d:∀ m,Tm m⊆Sm m:=fun _=>sdiff_subset;have hTm_Ω:∀ m,Tm m⊆Ω:=fun m=>(d m).trans (e m)
 have b:∀ m,IsOpen (Tm m):=fun m=>by
  have qt:Tm m=Sm m \ ⋃ k∈range m,closure (Sm k):=by
   ext x;simp only[Tm,mem_sdiff,mem_iUnion,fR];constructor
   · rintro⟨hx,hno⟩
     exact⟨hx,fun ⟨k,hk,hkc⟩=>hno ⟨k,hk,qg k▸⟨hkc,e m hx⟩⟩⟩
   · rintro⟨hx,hno⟩
     exact⟨hx,fun ⟨k,hk,hks⟩=>hno ⟨k,hk,yB hks⟩⟩
  rw[qt];exact(l m).sdiff ((range m).finite_toSet.isClosed_biUnion
   fun _ _=>jN)
 have qa:∀ m,closure (Tm m)∩Ω=Tm m:=fun m=>by
  refine Subset.antisymm (fun x ⟨hxc,hxΩ⟩=>?_) (subset_inter yB (hTm_Ω m))
  refine⟨qg m▸⟨closure_mono (d m) hxc,hxΩ⟩,?_⟩
  simp only[mem_iUnion,fR];rintro⟨k,hk,hxk⟩;obtain⟨_,hyk,hyt⟩:=mem_closure_iff.1 hxc (Sm k) (l k) hxk;exact hyt.2 (mem_biUnion (fR.2 hk) hyk)
 have f:Pairwise (Function.onFun Disjoint Tm):=fun rH rG bm=>by
  rcases lt_or_gt_of_ne bm with qj|hgt
  · exact vJ.2 fun _ h1 h2=>h2.2 (mem_biUnion (fR.2 qj) h1.1)
  · exact vJ.2 fun _ h1 h2=>h1.2 (mem_biUnion (fR.2 hgt) h2.1)
 have t:(⋃ m:ℕ,Tm m)=Ω:=by
  refine Subset.antisymm (iUnion_subset hTm_Ω) fun x hx=>?_
  rw[hΩ_eq,mem_iUnion] at hx;obtain⟨m,hm⟩:=hx;have qy:∀ n,x∈Sm n→∃ k,x∈Tm k:=fun n=>Nat.strongRecOn n fun n ih hxn=>by
    by_cases qF:∃ k∈range n,x∈Sm k
    · rcases qF with ⟨k,hk,hxk⟩;exact ih k (fR.1 hk) hxk
    · exact⟨n,hxn,by simpa using qF⟩
  exact mem_iUnion.2 (qy m hm)
 let pull:∀ m,SR Ω 1→ SR S 1:=fun m U=>dV hS (hr m).1
   (dE (b m) (d m) (e m) (qa m) U)
 let ψ:ℕ→ SR Ω 1→ℕ→ℝ:=fun m U=>cc (r m) (Φ (pull m U))
 let Ψ:SR Ω 1→ℕ→ℝ:=fun U p=>ψ (vE.symm p).1 U (vE.symm p).2
 have qd:∀ m U V,pull m (zw U V)=zw (pull m U) (pull m V):=fun m U V=>by
   apply Subtype.ext;ext z:2
   · by_cases hz:zg (cx m) (cy m) (r m) z∈Tm m<;>
      simp[pull,dV,dE,zw,hz]
   · ext i
     by_cases hz:zg (cx m) (cy m) (r m) z∈Tm m<;>
      simp[pull,dV,dE,zw,hz,mul_sub]
 have hΨ_sub:∀ U V p,Ψ U p - Ψ V p=Ψ (zw U V) p:=fun U V p=>by
  dsimp only[Ψ,ψ];rw[qd]
  cases (vE.symm p).2<;>simp[cc,←mul_sub,qv]
 have qf:∀ m U,Summable (fun k=>|ψ m U k|)∧(∑' k,|ψ m U k|)≤2*aE*((∫ x in Tm m,|U.val.1 x|)+∫ x in Tm m,‖U.val.2 x‖):=fun m U=>pz hS (hr m).1 (hr m).2 (b m) (d m) (e m)
   (qa m) bj h0 qz U
 have o:∀ g:E2→ℝ,(∀ x,0≤ g x)→ yI g Ω vV→ Summable (fun m=>∫ x in Tm m,g x)∧(∑' m,∫ x in Tm m,g x)=∫ x in Ω,g x:=by
  intro g hgn hgi
  refine⟨summable_of_sum_le (c:=∫ x in Ω,g x)
   (fun _=>integral_nonneg fun x=>hgn x) (fun s=>?_),?_⟩
  · rw[←integral_biUnion_finset s (fun _ _=>(b _).measurableSet)
     (fun _ _ _ _ h=>f h) (fun m _=>hgi.mono_set (hTm_Ω m))]
    exact g6 hgi (vF hgn)
     (vF (iUnion₂_subset fun m _=>hTm_Ω m))
  · rw[←t,integral_iUnion (fun m=>(b m).measurableSet) f
     (t.symm▸hgi)]
 have hΨ_sum_le:∀ U,Summable (fun p=>|Ψ U p|)∧(∑' p,|Ψ U p|)≤2*aE*((∫ x in Ω,|U.val.1 x|)+∫ x in Ω,‖U.val.2 x‖):=by
  intro U;obtain⟨qp,qN⟩:=o _ (fun _=>yA _) (zV U).norm;obtain⟨qo,qM⟩:=o _ (fun _=>yK _) (z8 U).norm
  have qx:Summable (fun m=>∑' k,|ψ m U k|):=Summable.of_nonneg_of_le (fun _=>tsum_nonneg fun _=>yA _)
    (fun m=>(qf m U).2) ((qp.add qo).mul_left (2*aE))
  have qu:Summable (fun p=>|Ψ U (vE p)|):=by
   simp_rw[Ψ,vE.symm_apply_apply];exact(summable_prod_of_nonneg fun _=>yA _).2 ⟨fun m=>(qf m U).1,qx⟩
  have qw:Summable (fun q:ℕ×ℕ=>|ψ q.1 U q.2|):=(summable_prod_of_nonneg fun _=>yA _).2 ⟨fun m=>(qf m U).1,qx⟩
  refine⟨vE.summable_iff.1 qu,?_⟩
  have qc:(∑' p,|Ψ U p|)=∑' m,∑' k,|ψ m U k| :=by
   rw[←vE.tsum_eq (fun p=>|Ψ U p|)];simp_rw[Ψ,vE.symm_apply_apply];exact qw.tsum_prod
  rw[qc]
  exact(Summable.tsum_le_tsum (fun m=>(qf m U).2) qx
   ((qp.add qo).mul_left (2*aE))).trans
   (by rw[tsum_mul_left,qp.tsum_add qo,qN,qM])
 refine⟨Ψ,hΨ_sub,fun U=>(hΨ_sum_le U).1,fun U V=>?_⟩
 let D:=zw U V;simp_rw[hΨ_sub U V]
 refine⟨(hΨ_sum_le D).1,?_,?_⟩
 · rw[jG (mul_pos aV (vX.trans_le aH))]
   refine le_of_forall_pos_le_add fun ε hε=>?_
   obtain⟨qp,_⟩:=o _ (fun _=>yA _) (zV D).norm;obtain⟨qo,_⟩:=o _ (fun _=>yK _) (z8 D).norm;let a:ℕ→ℝ:=fun m=>(∫ x in Tm m,|D.val.1 x|)+∫ x in Tm m,‖D.val.2 x‖;have qD:Summable a:=qp.add qo
   have qn:Tendsto (fun M=>∑' m,a (m+M)) atTop (nhds 0):=by
    have qt:∀ M,(∑' m,a (m+M))=(∑' m,a m)-∑ m∈range M,a m:=fun M=>by
     exact eq_sub_of_add_eq' (qD.sum_add_tsum_nat_add M)
    simp_rw[qt]
    simpa only[sub_self] using
     (jM (x:=∑' m,a m)).sub qD.hasSum.tendsto_sum_nat
   obtain⟨M,hM⟩:=vT.1
    ((Metric.tendsto_nhds.1 qn) (ε/2) (half_pos hε))
   have qQ:(∑' m,a (m+M)) < ε/2:=by
    have h:=hM M le_rfl
    rwa[dist_eq,jJ,uO (tsum_nonneg fun _=>uT ko
      dv)] at h
   let η:ℝ:=ε/(2*((M:ℝ)+1));have qB:∀ m:ℕ,∃ φm,IT (Tm m) φm∧(∫ x in Tm m,|D.val.1 x - φm x|)+(∫ x in Tm m,‖D.val.2 x-gV φm x‖)≤2*ar*(∑' k,|ψ m D k|)+η:=fun m=>by
    obtain⟨Em,qJ,qS,qR⟩:=qC (pull m D)
    exact pw hS (hr m).1 (hr m).2 (b m) (d m) (e m)
     (qa m) aH (qf m D).1 D Em qJ qS qR (div_pos hε (mul_pos aV ds))
   choose φm hφm_test hφm_le using qB
   let φ:E2→ℝ:=fun x=>∑ k∈range M,φm k x
   have hφ_test:IT Ω φ:=by
    have qk:∀ N:ℕ,IT Ω (fun x=>∑ k∈range N,φm k x):=fun N=>by
     induction N with
    |zero=>simp_rw[Finset.range_zero,ySE];exact lH Ω
    |succ N ih=>
       simp_rw[vR];exact o7 ih (lJ (hφm_test N) (hTm_Ω N))
    exact qk M
   have hφ_on:∀ m:ℕ,∀ x∈Tm m,(m< M→φ x=φm m x∧gV φ x=gV (φm m) x)∧(M≤ m→φ x=0∧gV φ x=0):=by
    intro m x hx
    have w:∀ k,k≠m→φm k x=0∧gV (φm k) x=0:=fun k hkm=>by
     have qi:x∉tsupport (φm k):=fun ht=>vJ.1 (f hkm) ((hφm_test k).2.2 ht) hx
     exact⟨uI qi,lD qi⟩
    have qE:gV φ x=∑ k∈range M,gV (φm k) x:=by
     have qk:∀ N:ℕ,gV (fun y=>∑ k∈range N,φm k y) x=∑ k∈range N,gV (φm k) x:=fun N=>by
      induction N with
     |zero=>simp_rw[Finset.range_zero,ySE];exact ro x
     |succ N ih=>
        have qO:Differentiable ℝ (fun y=>∑ k∈range N,φm k y):=Differentiable.fun_sum fun k _=>(hφm_test k).1.differentiable b8
        simp_rw[vR];rw[←ih];exact nU qO ((hφm_test N).1.differentiable b8) x
     exact qk M
    exact⟨fun qj=>⟨ySQ m (fun k _ hk=>(w k hk).1)
      (fun h=>absurd (fR.2 qj) h),qE.trans (ySQ m (fun k _ hk=>(w k hk).2)
       (fun h=>absurd (fR.2 qj) h))⟩,fun qs=>⟨vZ fun k hk=>(w k (Nat.ne_of_lt ((fR.1 hk).trans_le qs))).1,qE.trans (vZ fun k hk=>(w k (Nat.ne_of_lt ((fR.1 hk).trans_le qs))).2)⟩⟩
   refine(mM U V hφ_test).trans ?_
   obtain⟨qH,qU⟩:=o (fun x=>|D.val.1 x - φ x|) (fun _=>yA _)
    ((zV D).sub (yL.1 (co hφ_test).1)).norm
   obtain⟨qG,qT⟩:=o (fun x=>‖D.val.2 x-gV φ x‖) (fun _=>yK _)
    ((z8 D).sub (yL.1 (co hφ_test).2)).norm
   change (∫ x in Ω,|D.val.1 x - φ x|)+(∫ x in Ω,‖D.val.2 x-gV φ x‖)≤_;rw[←qU,←qT,←qH.tsum_add qG,←(qH.add qG).sum_add_tsum_nat_add M]
   have qe:(∑' m,((∫ x in Tm (m+M),|D.val.1 x - φ x|)+∫ x in Tm (m+M),‖D.val.2 x-gV φ x‖))=∑' m,a (m+M):=tsum_congr fun m=>by
     have qs:M≤ m+M:=Nat.le_add_left M m;have e1:(∫ x in Tm (m+M),|D.val.1 x - φ x|)=∫ x in Tm (m+M),|D.val.1 x| :=vC (b (m+M)).measurableSet fun x hx=>by
       dsimp only;rw[((hφ_on _ x hx).2 qs).1,jJ]
     have e2:(∫ x in Tm (m+M),‖D.val.2 x-gV φ x‖)=∫ x in Tm (m+M),‖D.val.2 x‖ :=vC (b (m+M)).measurableSet fun x hx=>by
       dsimp only;rw[((hφ_on _ x hx).2 qs).2,jJ]
     exact congrArg₂ (·+·) e1 e2
   have qr:(∑ m∈range M,((∫ x in Tm m,|D.val.1 x - φ x|)+∫ x in Tm m,‖D.val.2 x-gV φ x‖))≤2*ar*(∑' p,|Ψ D p|)+(M:ℝ)*η:=by
    have qm:(∑ m∈range M,((∫ x in Tm m,|D.val.1 x - φ x|)+∫ x in Tm m,‖D.val.2 x-gV φ x‖))≤∑ m∈range M,(2*ar*(∑' k,|ψ m D k|)+η):=wS fun m hm=>by
      have qj:=fR.1 hm;have e1:(∫ x in Tm m,|D.val.1 x - φ x|)=∫ x in Tm m,|D.val.1 x - φm m x| :=vC (b m).measurableSet fun x hx=>by
        dsimp only;rw[((hφ_on m x hx).1 qj).1]
      have e2:(∫ x in Tm m,‖D.val.2 x-gV φ x‖)=∫ x in Tm m,‖D.val.2 x-gV (φm m) x‖ :=vC (b m).measurableSet fun x hx=>by
        dsimp only;rw[((hφ_on m x hx).1 qj).2]
      exact(k1 (congrArg₂ (·+·) e1 e2)).trans (hφm_le m)
    have qu:Summable (fun q:ℕ×ℕ=>|ψ q.1 D q.2|):=by
     simpa only[Function.comp_def,Ψ,vE.symm_apply_apply] using
      vE.summable_iff.2 (hΨ_sum_le D).1
    have qh:(∑ m∈range M,∑' k,|ψ m D k|)≤∑' p,|Ψ D p| :=by
     have qc:(∑' p,|Ψ D p|)=∑' m,∑' k,|ψ m D k| :=by
      rw[←vE.tsum_eq (fun p=>|Ψ D p|)];simp_rw[Ψ,vE.symm_apply_apply];exact qu.tsum_prod
     rw[qc];exact Summable.sum_le_tsum (range M) (fun _ _=>tsum_nonneg fun _=>yA _)
      ((summable_prod_of_nonneg fun _=>yA _).1 qu).2
    refine qm.trans ?_
    rw[vD,←mul_sum,vW,Finset.card_range,jB];exact add_le_add_left (yM qh (uN aV.le (bf aH))) _
   have hMη:(M:ℝ)*η < ε/2:=by
    exact nP (wN M) hε aV
   rw[qe];linarith
 · have qK:(2*aE)⁻¹*(∑' p,|Ψ D p|)≤ tD U V:=by
    refine o0 U V fun φ hφ=>?_
    let D':=zw D (zG Ω hΩ_open φ hφ);have qtΨ:∀ p,Ψ D' p=Ψ D p:=fun p=>by
     let m:=(vE.symm p).1;have hφT:IT (Tm m) ((Tm m).indicator φ):=lK (b m) (qa m) hφ;have hφS:IT S ((Tm m).indicator φ∘zg (cx m) (cy m) (r m)):=o5 (hr m).1.ne' (lJ hφT (d m));have qA:pull m D'=zw (pull m D) (zG S hS _ hφS):=by
      apply Subtype.ext;ext z:2
      · by_cases hz:zg (cx m) (cy m) (r m) z∈Tm m<;>
         simp[pull,D',dV,dE,zw,zG,hz]
      · ext i
        have hg:gV ((Tm m).indicator φ∘zg (cx m) (cy m) (r m)) z=r m•gV ((Tm m).indicator φ) (zg (cx m) (cy m) (r m) z):=nT (hφT.1.differentiable b8) z
        by_cases hz:zg (cx m) (cy m) (r m) z∈Tm m
        · have qL:gV ((Tm m).indicator φ) (zg (cx m) (cy m) (r m) z)=gV φ (zg (cx m) (cy m) (r m) z):=by
           ext j;simp[gV,lE (b m) φ hz]
          change (r m•(Tm m).indicator (fun x=>D.val.2 x-gV φ x)
           (zg (cx m) (cy m) (r m) z)) i=(r m•(Tm m).indicator D.val.2 (zg (cx m) (cy m) (r m) z) -
            gV ((Tm m).indicator φ∘zg (cx m) (cy m) (r m)) z) i
          rw[y2 hz,y2 hz,hg,qL,smul_sub]
        · have qi:zg (cx m) (cy m) (r m) z∉tsupport ((Tm m).indicator φ):=fun ht=>hz (hφT.2.2 ht)
          simp[pull,D',dV,dE,zw,zG,hz,hg,lD qi]
     change cc (r m) (Φ (pull m D')) (vE.symm p).2=cc (r m) (Φ (pull m D)) (vE.symm p).2
     rw[qA]
     cases (vE.symm p).2<;>simp[cc,ql]
    have qI:(∑' p,|Ψ D p|)=∑' p,|Ψ D' p| :=tsum_congr fun p=>by rw[qtΨ]
    calc
     (2*aE)⁻¹*(∑' p,|Ψ D p|)
     ≤(2*aE)⁻¹*(2*aE*((∫ x in Ω,|D'.val.1 x|)+∫ x in Ω,‖D'.val.2 x‖)):=by rw[qI];exact yM (hΨ_sum_le D').2 (bz (mul_pos aV (vX.trans_le bj)).le)
     _=(∫ x in Ω,|U.val.1 x-V.val.1 x - φ x|)+∫ x in Ω,‖U.val.2 x-V.val.2 x-gV φ x‖:=by
      rw[inv_mul_cancel_left₀ (mul_pos aV (vX.trans_le bj)).ne'];rfl
   calc
    (∑' p,|Ψ D p|)=(2*aE)*((2*aE)⁻¹*∑' p,|Ψ D p|):=by rw[mul_inv_cancel_left₀ (mul_pos aV (vX.trans_le bj)).ne']
    _≤2*aE*tD U V:=yM qK (uN aV.le (bf bj))
def zd{g:ℕ}(a:Fin (4*7^g))(c:Fin 7):Fin (4*7^(g+1)):=⟨7*a.val+c.val,Nat.lt_of_lt_of_eq
   (Nat.add_lt_add_of_le_of_lt
    (Nat.mul_le_mul_left 7 (Nat.le_sub_one_of_lt a.isLt)) c.isLt)
   (calc 7*(4*7^g-1)+7=7*(4*7^g-1+1):=(Nat.mul_succ _ _).symm
    _=7*(4*7^g):=gW (7*·) (Nat.sub_add_cancel
     (Nat.mul_pos (vK 3) (Nat.pow_pos (vK 6))))
    _=4*(7*7^g):=Nat.mul_left_comm 7 4 (7^g)
    _=4*(7^g*7):=gW (4*·) (Nat.mul_comm _ _)
    _=4*7^(g+1):=rfl)⟩
def zy{M:ℕ}(a b:Fin M):ℕ:=min ((a.val+M-b.val) % M) ((b.val+M-a.val) % M)
def zi(g:ℕ)(a:Fin (4*7^g)):ℤ×ℤ:=let e:=zf g a;let t:=zn e.2.2;let n:=zk e.2.2;let c:=10*e.1+5*t.1-3*n.1;let b:=10*e.2.1+5*t.2-3*n.2
 ((c-1)/2,(b-1)/2)
def zv(L:List (ℤ×ℤ)):Prop:=L.IsChain (fun p q=>(p.1-q.1).natAbs+(p.2-q.2).natAbs=1)
def zF(k:ℕ):Set E2:={x∈za|∃ y∉za,max |x 0-y 0| |x 1-y 1| ≤25/(5:ℝ)^k}
lemma zY(x y:ℝ):zu x y 0=x:=rfl
lemma zW(x y:ℝ):zu x y 1=y:=rfl
lemma kb(cx cy r:ℝ)(z:E2):zg cx cy r z 0=cx+r*z 0:=rfl
lemma ka(cx cy r:ℝ)(z:E2):zg cx cy r z 1=cy+r*z 1:=rfl
lemma dC{x y:E2}(h0:x 0=y 0)(h1:x 1=y 1):x=y:=by
 ext i
 rcases cz i with rfl|rfl
 · exact h0
 · exact h1
lemma eU(i:Fin 2):Continuous (fun x:E2=>x i):=PiLp.continuous_apply 2 _ i
def zK(x y:E2):ℝ:=max |x 0-y 0| |x 1-y 1|
lemma k9(x y:E2):zK x y=zK y x:=by
 simp only[zK,abs_sub_comm]
lemma kP(x y z:E2):zK x z≤ zK x y+zK y z:=by
 refine max_le ?_ ?_
 · exact(uS (x 0) (y 0) (z 0)).trans
    (gX (uF _ _) (uF _ _))
 · exact(uS (x 1) (y 1) (z 1)).trans
    (gX (uR _ _) (uR _ _))
lemma pv(x y:E2):zK x y≤ dist x y:=by
 rw[dist_eq_norm];refine max_le ?_ ?_
 · simpa only[j9,PiLp.sub_apply] using PiLp.norm_apply_le (x-y) 0
 · simpa only[j9,PiLp.sub_apply] using PiLp.norm_apply_le (x-y) 1
def fm:pL (∀(x y:E2),dist x y≤2*zK x y):=⟨fun x y=>by
 have h0: |x 0-y 0| ≤ zK x y:=uF _ _;have h1: |x 1-y 1| ≤ zK x y:=uR _ _;have hm:0≤ zK x y:=(yA _).trans h0;rw[EuclideanSpace.dist_eq,Fin.sum_univ_two,←sqrt_sq (uN aV.le hm)];simp only[dist_eq];rw[sq_abs,sq_abs];exact yQL ((lC h0 h1).trans (show 2*zK x y^2≤(2*zK x y)^2 by rw[mul_pow];exact yN (by norm_num:(2:ℝ)≤2^2) (v8 _)))⟩
lemma mC(x:E2):‖x‖≤2*max |x 0| |x 1| :=by
 simpa only[dist_zero_right,zK,PiLp.zero_apply,jJ] using fm.1 x 0
def cr(bD bT a8 aa:ℝ):Set E2:={x|bD < x 0∧x 0< bT∧a8 < x 1∧x 1< aa}
def lU(bD bT a8 aa:ℝ):Set E2:={x|bD≤ x 0∧x 0≤ bT∧a8≤ x 1∧x 1≤ aa}
lemma k8(bD bT a8 aa:ℝ):IsOpen (cr bD bT a8 aa):=(g5 yC (eU 0)).inter
  ((g5 (eU 0) yC).inter
   ((g5 yC (eU 1)).inter
    (g5 (eU 1) yC)))
lemma pt(bD bT a8 aa:ℝ):IsClosed (lU bD bT a8 aa):=(jA yC (eU 0)).inter
  ((jA (eU 0) yC).inter
   ((jA yC (eU 1)).inter
    (jA (eU 1) yC)))
lemma fK(bD bT a8 aa:ℝ):closure (cr bD bT a8 aa)⊆lU bD bT a8 aa :=g4
  (fun _ h=>⟨h.1.le,h.2.1.le,h.2.2.1.le,h.2.2.2.le⟩)
  (pt bD bT a8 aa)
lemma ps(k:ℕ)(i j:ℤ):IsOpen (ze k i j):=k8 _ _ _ _
def bq(g:ℕ)(e:ℤ×ℤ×Fin 4)(s u:ℝ):E2:=let t:=zn e.2.2;let n:=zk e.2.2;let L:=((5:ℝ)^g)⁻¹
 zu (((e.1:ℝ)+s*(t.1:ℝ)+u*(n.1:ℝ))*L)
  (((e.2.1:ℝ)+s*(t.2:ℝ)+u*(n.2:ℝ))*L)
def zA(g:ℕ)(e:ℤ×ℤ×Fin 4)
 (x:E2):ℝ×ℝ:=let t:=zn e.2.2;let n:=zk e.2.2;let dx:=(5:ℝ)^g*x 0-(e.1:ℝ);let dy:=(5:ℝ)^g*x 1-(e.2.1:ℝ)
 (dx*(t.1:ℝ)+dy*(t.2:ℝ),dx*(n.1:ℝ)+dy*(n.2:ℝ))
lemma kC(g:ℕ)(e:ℤ×ℤ×Fin 4):Continuous (fun x=>(zA g e x).1):=(((yC.mul (eL 0)).sub yC).mul yC).add (((yC.mul (eL 1)).sub yC).mul yC)
lemma kH(g:ℕ)(e:ℤ×ℤ×Fin 4):Continuous (fun x=>(zA g e x).2):=(((yC.mul (eL 0)).sub yC).mul yC).add (((yC.mul (eL 1)).sub yC).mul yC)
lemma ej(g:ℕ)(e:ℤ×ℤ×Fin 4)(s u:ℝ):zA g e (bq g e s u)=(s,u):=by
 obtain⟨px,py,d⟩:=e
 have hp:(5:ℝ)^g≠0:=dZ g;simp only[zA,bq,zY,zW];have b:∀ a:ℝ,(5:ℝ)^g*(a*((5:ℝ)^g)⁻¹)=a:=fun a=>by
  rw[gG a,←gY,j6 hp,g7]
 rw[b,b]
 (rcases be d with rfl|rfl|rfl|rfl)<;>simp[zn,zk]
def hV:pL (∀(g:ℕ)(e:ℤ×ℤ×Fin 4)(x:E2),bq g e (zA g e x).1 (zA g e x).2=x):=⟨fun g e x=>by
 obtain⟨px,py,d⟩:=e
 have hp:(5:ℝ)^g≠0:=dZ g;refine dC ?_ ?_<;>
  ((rcases be d with rfl|rfl|rfl|rfl)<;>simp only[bq,zA,zY,zW,zn,zk,gJ,gK,gL,gU,g8,mul_neg,v7,gZ,neg_neg]<;>first|linear_combination x 0*j6 hp|linear_combination x 1*j6 hp)⟩
def mB:pL (∀(g:ℕ)(e:ℤ×ℤ×Fin 4)(ad b9 aj aN:ℝ),zK (bq g e ad b9) (bq g e aj aN)=max |ad - aj| |b9 - aN| /(5:ℝ)^g):=⟨fun g e _ _ _ _=>by
 obtain⟨px,py,d⟩:=e
 have hp:(0:ℝ)<(5:ℝ)^g:=ao g;have i:∀ a b:ℝ,|a*((5:ℝ)^g)⁻¹-b*((5:ℝ)^g)⁻¹| = |a-b| /(5:ℝ)^g:=fun a b=>by
  rw[←sub_mul,abs_mul,uW (inv_pos.mpr hp),uV]
 simp only[zK,bq,zY,zW,i];rw[max_div_div_right hp.le];refine gW (·/(5:ℝ)^g) ?_;have h:∀ a b c:ℝ,|c+ -a-(c+ -b)| = |a-b| :=fun a b c=>by
  rw[show c+ -a-(c+ -b)= -(a-b) by ring,abs_neg]
 have f:∀ a b c:ℝ,|c+a-(c+b)| = |a-b| :=fun a b c=>gW abs (by ring)
 (rcases be d with rfl|rfl|rfl|rfl)<;>simp only[zn,zk,gK,gJ,gL,neg_zero,neg_neg,g8,gU,v7,mul_neg]
 · rw[f,h]
 · rw[f,f,max_comm]
 · rw[h,f]
 · rw[h,h,max_comm]⟩
lemma fc(g:ℕ)(e:ℤ×ℤ×Fin 4)
 (x y:E2):zK x y=max |(zA g e x).1-(zA g e y).1|
  |(zA g e x).2-(zA g e y).2| /(5:ℝ)^g:=by
 conv_lhs=>rw[←hV.1 g e x,←hV.1 g e y]
 exact mB.1 g e _ _ _ _
lemma z6(g:ℕ)(a:Fin (4*7^g))(c:Fin 7):zf (g+1) (zd a c)=zx (zf g a) c:=by
 simp only[zf,zd];have d:(7*a.val+c.val)/7=a.val:=by rw[Nat.mul_add_div (vK 6),Nat.div_eq_of_lt c.isLt,v7]
 have b:(7*a.val+c.val) % 7=c.val:=by rw[Nat.mul_add_mod,vQ c.isLt]
 exact congrArg₂ zx (gW (zf g) (Fin.ext d)) (Fin.ext b)
lemma cT{g:ℕ}(j:Fin (4*7^(g+1))):∃(a:Fin (4*7^g)) (c:Fin 7),j=zd a c:=by
 refine⟨⟨j.val/7,(by omega)⟩,⟨j.val % 7,mod_lt _ (vK 6)⟩,?_⟩
 exact Fin.ext (Nat.div_add_mod j.val 7).symm
def dM(d:Fin 4):Fin 4:=⟨(d.val+3) % 4,mod_lt _ (vK 3)⟩
def dL(d:Fin 4):Fin 4:=⟨(d.val+1) % 4,mod_lt _ (vK 3)⟩
lemma oz(d:Fin 4):zn (dM d)=zk d:=by (rcases be d with rfl|rfl|rfl|rfl)<;>rfl
lemma pr(d:Fin 4):zk (dM d)=(-(zn d).1,-(zn d).2):=by (rcases be d with rfl|rfl|rfl|rfl)<;>rfl
lemma oA(d:Fin 4):zn (dL d)=(-(zk d).1,-(zk d).2):=by (rcases be d with rfl|rfl|rfl|rfl)<;>rfl
lemma pp(d:Fin 4):zk (dL d)=zn d:=by (rcases be d with rfl|rfl|rfl|rfl)<;>rfl
def bQ(c:Fin 7)(su:ℝ×ℝ):ℝ×ℝ:=match c.val with
|0=>(5*su.1,5*su.2)
|1=>(5*su.1-1,5*su.2)
|2=>(5*su.2,2-5*su.1)
|3=>(5*su.1-2,5*su.2-1)
|4=>(1-5*su.2,5*su.1-3)
|5=>(5*su.1-3,5*su.2)
|_=>(5*su.1-4,5*su.2)
lemma cX(g:ℕ)(e:ℤ×ℤ×Fin 4)(c:Fin 7)
 (x:E2):zA (g+1) (zx e c) x=bQ c (zA g e x):=by
 obtain⟨px,py,d⟩:=e
 have h1:(zn d).1*(zn d).1+(zn d).2*(zn d).2=1:=by (rcases be d with rfl|rfl|rfl|rfl)<;>rfl
 have h2:(zk d).1*(zk d).1+(zk d).2*(zk d).2=1:=by (rcases be d with rfl|rfl|rfl|rfl)<;>rfl
 have h3:(zn d).1*(zk d).1+(zn d).2*(zk d).2=0:=by (rcases be d with rfl|rfl|rfl|rfl)<;>rfl
 have b:((zn d).1:ℝ)*(zn d).1+(zn d).2*(zn d).2=1:=by exact_mod_cast h1
 have i:((zk d).1:ℝ)*(zk d).1+(zk d).2*(zk d).2=1:=by exact_mod_cast h2
 have a:((zn d).1:ℝ)*(zk d).1+(zn d).2*(zk d).2=0:=by exact_mod_cast h3
 have h:dM d=⟨(d.val+3) % 4,mod_lt _ (vK 3)⟩:=rfl;have f:dL d=⟨(d.val+1) % 4,mod_lt _ (vK 3)⟩:=rfl
 (rcases bH c with rfl|rfl|rfl|rfl|rfl|rfl|rfl)<;>
  simp only[zx,bQ,←h,←f,oz,pr,oA,pp,zA,gE,gN,gM,gL,gO,Prod.mk.injEq]
 · exact⟨by ring,by ring⟩
 · exact⟨by linear_combination -b,by linear_combination -a⟩
 · exact⟨by linear_combination -2*a,by linear_combination 2*b⟩
 · exact⟨by linear_combination -2*b-a,by linear_combination -2*a-i⟩
 · exact⟨by linear_combination 3*a+i,by linear_combination -3*b-a⟩
 · exact⟨by linear_combination -3*b,by linear_combination -3*a⟩
 · exact⟨by linear_combination -4*b,by linear_combination -4*a⟩
def cQ:pL (∀(g:ℕ)(i:Fin (4*7^g))(x:E2),x∈z7 g i↔(2:ℝ)/5<(zA g (zf g i) x).1∧(zA g (zf g i) x).1<3/5∧0≤(zA g (zf g i) x).2∧(zA g (zf g i) x).2<1/5):=⟨fun g i x=>by
 constructor
 · rintro⟨s,hs,u,hu,dm,bW⟩
   have hx:x=bq g (zf g i) s u:=dC dm bW;rw[hx,ej];exact⟨hs.1,hs.2,hu.1,hu.2⟩
 · rintro⟨bN,jb,hu1,hu2⟩
   refine⟨(zA g (zf g i) x).1,⟨bN,jb⟩,(zA g (zf g i) x).2,⟨hu1,hu2⟩,?_,?_⟩
   · exact gW (· 0) (hV.1 g (zf g i) x).symm
   · exact gW (· 1) (hV.1 g (zf g i) x).symm⟩
def z9(g:ℕ)(i:Fin (4*7^g)):Set E2:={x|0<(zA g (zf g i) x).2∧(zA g (zf g i) x).2<1/3∧(zA g (zf g i) x).2<(zA g (zf g i) x).1∧(zA g (zf g i) x).1<1-(zA g (zf g i) x).2}
def zS(g:ℕ)(i:Fin (4*7^g)):Set E2:={x|0≤(zA g (zf g i) x).2∧(zA g (zf g i) x).2≤1/3∧(zA g (zf g i) x).2≤(zA g (zf g i) x).1∧(zA g (zf g i) x).1≤1-(zA g (zf g i) x).2}
def mA(g:ℕ)(i:Fin (4*7^g)):Set E2:={x|(2:ℝ)/5<(zA g (zf g i) x).1∧(zA g (zf g i) x).1<3/5∧0<(zA g (zf g i) x).2∧(zA g (zf g i) x).2<1/5}
def k0(g:ℕ)(i:Fin (4*7^g)):Set E2:={x|(2:ℝ)/5≤(zA g (zf g i) x).1∧(zA g (zf g i) x).1≤3/5∧0≤(zA g (zf g i) x).2∧(zA g (zf g i) x).2≤1/5}
def lk(g:ℕ)(i:Fin (4*7^g)):Set E2:={x|0<(zA g (zf g i) x).1∧(zA g (zf g i) x).1<1∧-(1:ℝ)<(zA g (zf g i) x).2∧(zA g (zf g i) x).2<0}
def mz(g:ℕ)(i:Fin (4*7^g)):Set E2:={x|(2:ℝ)/5<(zA g (zf g i) x).1∧(zA g (zf g i) x).1<3/5∧-(1:ℝ)<(zA g (zf g i) x).2∧(zA g (zf g i) x).2<1/5}
lemma mx(g:ℕ)(i:Fin (4*7^g)):IsOpen (z9 g i):=by
 have h1:=kC g (zf g i);have h2:=kH g (zf g i)
 exact(g5 yC h2).inter
  ((g5 h2 yC).inter
   ((g5 h2 h1).inter (g5 h1 (continuous_const.sub h2))))
lemma mw(g:ℕ)(i:Fin (4*7^g)):IsClosed (zS g i):=by
 have h1:=kC g (zf g i);have h2:=kH g (zf g i)
 exact(jA yC h2).inter
  ((jA h2 yC).inter
   ((jA h2 h1).inter (jA h1 (continuous_const.sub h2))))
lemma po(g:ℕ)(i:Fin (4*7^g)):IsClosed (k0 g i):=by
 have h1:=kC g (zf g i);have h2:=kH g (zf g i)
 exact(jA yC h1).inter
  ((jA h1 yC).inter
   ((jA yC h2).inter (jA h2 yC)))
lemma pn(g:ℕ)(i:Fin (4*7^g)):IsOpen (mz g i):=by
 have h1:=kC g (zf g i);have h2:=kH g (zf g i)
 exact(g5 yC h1).inter
  ((g5 h1 yC).inter
   ((g5 yC h2).inter (g5 h2 yC)))
def pm:pL (∀(g:ℕ)(i:Fin (4*7^g)),zS g i⊆closure (z9 g i)):=⟨fun g i=>by
 intro x ⟨hu0,hu1,hus,hsu⟩;rw[wC];intro ε hε;set s:=(zA g (zf g i) x).1;set u:=(zA g (zf g i) x).2
 have hp:(0:ℝ)<(5:ℝ)^g:=ao g;let t:ℝ:=min (1/2) (ε/4);have a:0< t:=lt_min cL (div_pos hε cd);have f:t<1:=(g3 _ _).trans_lt (by norm_num);let y:=bq g (zf g i) ((1-t)*s+t*(1/2)) ((1-t)*u+t*(1/6))
 refine⟨y,?_,?_⟩
 · simp only[z9,vP,y,ej]
   have t1:0<1-t:=jS.mpr f
   exact⟨add_pos_of_nonneg_of_pos (uN t1.le hu0) (mul_pos a (by norm_num)),by{rw[show (1:ℝ)/3=(1-t)*(1/3)+t*(1/3) by ring];exact jY (yM hu1 t1.le) (uL (by norm_num) a)},jY (yM hus t1.le) (uL (by norm_num) a),by{rw[show 1-((1-t)*u+t*(1/6))=(1-t)*(1-u)+t*(5/6) by ring];exact jY (yM hsu t1.le) (uL (by norm_num) a)}⟩
 · have e:(1:ℝ)≤(5:ℝ)^g:=uA cV
   have su1:s≤1:=hsu.trans (jQ 1 hu0);have c: |s-((1-t)*s+t*(1/2))| ≤ t:=by
    rw[show s-((1-t)*s+t*(1/2))=t*(s-1/2) by ring,abs_mul,uW a];exact jW a.le (abs_le.mpr ⟨gF (by norm_num:-(1:ℝ)≤0-1/2) (u6 (hu0.trans hus) _),(u6 su1 _).trans (by norm_num)⟩)
   have b: |u-((1-t)*u+t*(1/6))| ≤ t:=by
    rw[show u-((1-t)*u+t*(1/6))=t*(u-1/6) by ring,abs_mul,uW a];exact jW a.le (abs_le.mpr ⟨gF (by norm_num:-(1:ℝ)≤0-1/6) (u6 hu0 _),(u6 hu1 _).trans (by norm_num)⟩)
   have j:zK x y≤ t:=by
    conv_lhs=>rw[←hV.1 g (zf g i) x]
    rw[mB.1];exact(f7 (le_max_of_le_left (yA _)) e).trans (max_le c b)
   exact uX ((fm.1 x y).trans (yM ((by assumption:zK x y≤ t).trans (uU _ _)) aV.le)) ((by rw[show 2*(ε/4)=ε/2 by ring]:2*(ε/4)=ε/2).trans_lt (half_lt_self hε))⟩
lemma mv(g:ℕ)(i:Fin (4*7^g)):z7 g i⊆zS g i:=by
 intro x hx;rw[cQ.1] at hx;exact⟨hx.2.2.1,hx.2.2.2.le.trans (by norm_num),hx.2.2.2.le.trans ((by norm_num:(1:ℝ)/5≤2/5).trans hx.1.le),hx.2.1.le.trans ((by norm_num:(3:ℝ)/5≤1-1/5).trans (sub_le_sub_left hx.2.2.2.le 1))⟩
lemma kD(g:ℕ)(i:Fin (4*7^g)):closure (z7 g i)⊆k0 g i:=g4
  (fun _ h=>by
   rw[cQ.1] at h;exact⟨h.1.le,h.2.1.le,h.2.2.1,h.2.2.2.le⟩)
  (po g i)
lemma oj(g:ℕ)(i:Fin (4*7^g)):closure (z7 g i)⊆zS g i:=g4 (mv g i) (mw g i)
lemma eo{az al:ℕ}(h:az≤ al):zo az⊆zo al :=by
 intro x hx
 rcases hx with hx|hx
 · exact .inl hx
 · right
   simp only[yP,fR] at hx ⊢;obtain⟨g,hg,i,hi⟩:=hx;exact⟨g,uY hg h,i,hi⟩
lemma cS(g:ℕ):zo (g+1)=zo g∪⋃ i:Fin (4*7^g),z7 g i:=by
 ext x;simp only[zo,range_add_one,fI,mem_union,yP,fR];constructor
 · rintro (h|⟨k,rfl|hk,i,hi⟩)
   · exact .inl (.inl h)
   · exact .inr ⟨i,hi⟩
   · exact .inl (.inr ⟨k,hk,i,hi⟩)
 · rintro ((h|⟨k,hk,i,hi⟩)|⟨i,hi⟩)
   · exact .inl h
   · exact .inr ⟨k,.inr hk,i,hi⟩
   · exact .inr ⟨g,.inl rfl,i,hi⟩
lemma fZ:∀(g:ℕ) (i:Fin (4*7^g)),lk g i⊆zo g
|0,i=>by
    intro x hx;left
    have N{t:ℝ}(a: -(1:ℝ)< -t)(b: -t<0):0< t∧t<1:=⟨neg_lt_zero.mp b,neg_lt_neg_iff.mp a⟩;have M{t:ℝ}(a: -(1:ℝ)< t-1)(b:t-1<0):0< t∧t<1:=⟨by simpa using cf a 1,sub_neg.mp b⟩;have K{t:ℝ}(a:0< -(t-1))(b: -(t-1)<1):0< t∧t<1:=⟨by rw[neg_sub,sub_lt_self_iff] at b;exact b,sub_neg.mp (neg_pos.mp a)⟩
    (rcases fh i with rfl|rfl|rfl|rfl)<;>simp only[lk,vP,zf,zA,zn,zk,pow_zero,g7,gJ,gK,gL,jJ,g8,gU,v7,gZ,neg_zero,neg_neg,mul_neg,ze,div_one] at hx ⊢
    exacts[⟨hx.1,hx.2.1,N hx.2.2.1 hx.2.2.2⟩,⟨(M hx.2.2.1 hx.2.2.2).1,(M hx.2.2.1 hx.2.2.2).2,hx.1,hx.2.1⟩,⟨(K hx.1 hx.2.1).1,(K hx.1 hx.2.1).2,M hx.2.2.1 hx.2.2.2⟩,⟨(N hx.2.2.1 hx.2.2.2).1,(N hx.2.2.1 hx.2.2.2).2,K hx.1 hx.2.1⟩]
|g+1,j=>by
    obtain⟨i,c,rfl⟩:=cT j;intro x hx;simp only[lk,vP,z6,cX] at hx;rw[cS];set p:=zA g (zf g i) x
    have A{a:ℝ}(u:0≤ a)(v:a≤4)(h:0<5*p.1-a∧5*p.1-a<1∧-(1:ℝ)<5*p.2∧5*p.2<0):x∈zo g:=fZ g i ⟨cD (u.trans_lt (jS.mp h.1)) (by norm_num),cM ((sub_lt_iff_lt_add.mp h.2.1).trans_le (bB v 1)) (by norm_num),cD h.2.2.1 (by norm_num),cM h.2.2.2 (by norm_num)⟩;have B(h:(2:ℝ)/5< p.1∧p.1<3/5∧0≤ p.2∧p.2<1/5):=yP.mpr ⟨i,(cQ.1 g i x).mpr h⟩;rcases bH c with rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp only[bQ] at hx
    · exact .inl (A le_rfl cd.le ⟨by rw[jJ];exact hx.1,by rw[jJ];exact hx.2.1,hx.2.2⟩)
    · exact .inl (A uZ e7 hx)
    · exact .inr (B ⟨cD (sub_neg.mp hx.2.2.2) (by norm_num),cM (a:=3) (by have r:=cf (lt_sub_iff_add_lt.mp hx.2.2.1) 1;rwa[show -1+5*p.1+1=5*p.1 by ring,show (2:ℝ)+1=3 by norm_num] at r) le_rfl,(cD (b:=0) hx.1 (by norm_num)).le,cM hx.2.1 (by norm_num)⟩)
    · exact .inr (B ⟨cD (jS.mp hx.1) (by norm_num),cM (sub_lt_iff_lt_add.mp hx.2.1) (by norm_num),(cD (a:=0) (b:=0) (by have r:=cf hx.2.2.1 1;rwa[neg_add_cancel,jR] at r) (zero_div 5).ge).le,cM (sub_lt_iff_lt_add.mp hx.2.2.2) (by norm_num)⟩)
    · exact .inr (B ⟨cD (a:=2) (by have r:=cf hx.2.2.1 3;rwa[show (-1:ℝ)+3=2 by norm_num,jR] at r) le_rfl,cM (sub_neg.mp hx.2.2.2) (by norm_num),(cD (b:=0) (sub_lt_comm.mp hx.2.1) (by norm_num)).le,cM (jS.mp hx.1) (by norm_num)⟩)
    · exact .inl (A lm gk hx)
    · exact .inl (A cd.le le_rfl hx)
lemma lj:∀ k:ℕ,IsOpen (zo k)
|0=>by
    have h:zo 0=ze 0 0 0:=by simp[zo]
    rw[h];exact ps 0 0 0
|g+1=>by
    have a:zo (g+1)=zo g∪⋃ i:Fin (4*7^g),mz g i:=by
     rw[cS];refine Subset.antisymm ?_ ?_
     · refine union_subset_union_right _ (iUnion_mono fun i x hx=>?_)
       rw[cQ.1] at hx;exact⟨hx.1,hx.2.1,(uB vX).trans_le hx.2.2.1,hx.2.2.2⟩
     · refine union_subset (subset_union_left) (iUnion_subset fun i x hx=>?_)
       rcases lt_or_ge (zA g (zf g i) x).2 0 with bb|fo
       · exact .inl (fZ g i
          ⟨(by norm_num:(0:ℝ)<2/5).trans hx.1,hx.2.1.trans (by norm_num),hx.2.2.1,bb⟩)
       · exact .inr (yP.mpr ⟨i,(cQ.1 g i x).mpr ⟨hx.1,hx.2.1,fo,hx.2.2.2⟩⟩)
    rw[a];exact(lj g).union (isOpen_iUnion fun i=>pn g i)
lemma zh:IsOpen za:=isOpen_iUnion lj
def jx:pL (∀(g:ℕ)(i:Fin (4*7^g))(c:Fin 7),z9 (g+1) (zd i c)⊆z9 g i):=⟨fun g i c=>by
 intro x hx;simp only[z9,vP,z6,cX] at hx ⊢;set p:=zA g (zf g i) x
 have A{a:ℝ}(u:0≤ a)(v:a≤4)(h:0<5*p.2∧5*p.2<1/3∧5*p.2<5*p.1-a∧5*p.1-a<1-5*p.2):0< p.2∧p.2<1/3∧p.2< p.1∧p.1<1-p.2:=⟨cD h.1 (by norm_num),cM h.2.1 (by norm_num),eQ (uY (lt_add_of_lt_of_nonneg h.2.2.1 u) (jR _ _).le),lt_sub_iff_add_lt.mpr (eQ (by rw[mul_add];exact(cf (sub_lt_iff_lt_add.mp h.2.2.2) (5*p.2)).trans_le (by rw[show 1-5*p.2+a+5*p.2=1+a by ring];exact(bB v 1).trans (by norm_num))))⟩;have B{s:ℝ}(h:0<2-5*s∧2-5*s<1/3∧2-5*s<5*p.2∧5*p.2<1-(2-5*s)):0< p.2∧p.2<1/3∧p.2< s∧s<1-p.2:=by
  have q0:0< p.2:=cD (h.1.trans h.2.2.1) (by norm_num);have q1:5*p.2<1:=uY h.2.2.2 (jQ 1 h.1.le);have qs1:5*s<2:=jS.mp h.1
  exact⟨q0,cM q1 (by norm_num),eQ (h.2.2.2.trans (by rw[show 1-(2-5*s)=5*s-1 by ring];exact sub_lt_self _ vX)),lt_sub_iff_add_lt.mpr (eQ (by rw[mul_add];exact(add_lt_add qs1 q1).trans_le (by norm_num)))⟩
 rcases bH c with rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp only[bQ] at hx
 · exact A le_rfl cd.le ⟨hx.1,hx.2.1,by rw[jJ];exact hx.2.2.1,by rw[jJ];exact hx.2.2.2⟩
 · exact A uZ e7 hx
 · exact B hx
 · have u0:0< p.2:=cD (jS.mp hx.1) (by norm_num);have u1:p.2<4/15:=cM (sub_lt_iff_lt_add.mp hx.2.1) (by norm_num)
   exact⟨u0,u1.trans (by norm_num),eQ ((k2 (5*p.2) vX).trans (by have r:=cf hx.2.2.1 2;rwa[show 5*p.2-1+2=5*p.2+1 by ring,jR] at r)),lt_sub_iff_add_lt.mpr (eQ (by rw[mul_add];exact uY (by have r:=cf hx.2.2.2 (5*p.2+2);rwa[show 5*p.1-2+(5*p.2+2)=5*p.1+5*p.2 by ring,show 1-(5*p.2-1)+(5*p.2+2)=4 by ring] at r) (by norm_num)))⟩
 · obtain⟨q1,q2,q3,q4⟩:=B (s:=1-p.1) (by rw[show 2-5*(1-p.1)=5*p.1-3 by ring];exact⟨hx.1,hx.2.1,(sub_lt_sub_iff_left 1).mp hx.2.2.2,lt_sub_comm.mp hx.2.2.1⟩);exact⟨q1,q2,(sub_lt_sub_iff_left 1).mp q4,lt_sub_comm.mp q3⟩
 · exact A lm gk hx
 · exact A cd.le le_rfl hx⟩
lemma kn{g:ℕ}{i:Fin (4*7^g)}{c:Fin 7}{x:E2}(hx:x∈zS (g+1) (zd i c)):
 let s:=(zA g (zf g i) x).1;let u:=(zA g (zf g i) x).2
 (x∈zS g i∧0≤ s∧s≤1∧0≤ u∧u≤4/15)∧(c.val=0→ s≤1/5∧u≤1/15)∧(c.val=1→1/5≤ s∧s≤2/5∧u≤1/15)∧(c.val=2→1/3≤ s∧s≤2/5∧u≤1/5)∧(c.val=3→2/5≤ s∧s≤3/5∧1/5≤ u)∧(c.val=4→3/5≤ s∧s≤2/3∧u≤1/5)∧(c.val=5→3/5≤ s∧s≤4/5∧u≤1/15)∧(c.val=6→4/5≤ s∧u≤1/15):=by
 simp only[zS,vP,z6,cX] at hx ⊢;set s:=(zA g (zf g i) x).1;set u:=(zA g (zf g i) x).2;have N4:(4:ℝ)/15≤1/3:=by{norm_num};have N5:(1:ℝ)/5≤4/15:=by{norm_num}
 have D(h:0≤ u∧u≤4/15∧u≤ s∧s≤1-u):(0≤ u∧u≤1/3∧u≤ s∧s≤1-u)∧0≤ s∧s≤1∧0≤ u∧u≤4/15:=⟨⟨h.1,h.2.1.trans N4,h.2.2⟩,h.1.trans h.2.2.1,h.2.2.2.trans (jQ 1 h.1),h.1,h.2.1⟩;have A{a:ℝ}(p:0≤ a)(q:a≤4)(h:0≤5*u∧5*u≤1/3∧5*u≤5*s-a∧5*s-a≤1-5*u):((0≤ u∧u≤1/3∧u≤ s∧s≤1-u)∧0≤ s∧s≤1∧0≤ u∧u≤4/15)∧a/5≤ s∧s≤(a+1)/5∧u≤1/15:=by
  have u1:u≤1/15:=gp h.2.1 (by norm_num);have s1:=add_le_of_le_sub_right h.2.2.1;have s2:=sub_le_iff_le_add'.mp h.2.2.2
  exact⟨D ⟨gq h.1 (by norm_num),u1.trans (by norm_num),fB ((u8 p).trans s1),le_sub_iff_add_le.mpr (fB (by rw[mul_add];exact(bo s2 (5*u)).trans (by rw[show a+(1-5*u)+5*u=1+a by ring];exact(bB q 1).trans (by norm_num))))⟩,(uJ aB).mpr ((u9 h.1).trans s1),(uK aB).mpr (s2.trans (bB (jQ 1 h.1) a)),u1⟩
 have B{t:ℝ}(h:0≤2-5*t∧2-5*t≤1/3∧2-5*t≤5*u∧5*u≤1-(2-5*t)):0≤ u∧u≤1/5∧u≤ t∧t≤1-u∧1/3≤ t∧t≤2/5:=by
  have u1:5*u≤1:=h.2.2.2.trans (jQ 1 h.1);have t2:5*t≤2:=jP.mp h.1
  exact⟨gq (h.1.trans h.2.2.1) (by norm_num),gp u1 (by norm_num),fB (h.2.2.2.trans (by rw[show 1-(2-5*t)=5*t-1 by ring];exact jQ _ uZ)),le_sub_iff_add_le.mpr (fB (by rw[mul_add];exact(gX t2 u1).trans (by norm_num))),gq (sub_le_comm.mp h.2.1) (by norm_num),gp t2 (by norm_num)⟩
 rcases bH c with rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp only[bQ] at hx
 · obtain⟨d,_,r2,r3⟩:=A le_rfl cd.le ⟨hx.1,hx.2.1,by rw[jJ];exact hx.2.2.1,by rw[jJ];exact hx.2.2.2⟩;rw[gZ] at r2;exact⟨d,fun _=>⟨r2,r3⟩,nofun,nofun,nofun,nofun,nofun,nofun⟩
 · obtain⟨d,r1,r2,r3⟩:=A uZ e7 hx;rw[show ((1:ℝ)+1)/5=2/5 by ring] at r2;exact⟨d,nofun,fun _=>⟨r1,r2,r3⟩,nofun,nofun,nofun,nofun,nofun⟩
 · obtain⟨u0,u1,r1,r2,t1,t2⟩:=B hx;exact⟨D ⟨u0,u1.trans N5,r1,r2⟩,nofun,nofun,fun _=>⟨t1,t2,u1⟩,nofun,nofun,nofun,nofun⟩
 · have w1:=jP.mp hx.1;have u0:(1:ℝ)/5≤ u:=gq w1 (by norm_num);have u1:u≤4/15:=gp (sub_le_iff_le_add.mp hx.2.1) (by norm_num);have s1:5*u+1≤5*s:=by{have:=bo hx.2.2.1 2;rwa[show 5*u-1+2=5*u+1 by ring,jR] at this};have s2:5*s+5*u≤4:=by{have q:=jP.mpr hx.2.2.2;rwa[show 1-(5*u-1)-(5*s-2)=4-(5*s+5*u) by ring,jP] at q};have s3:5*s≤3:=le_of_add_le_add_right (a:=5*u) (s2.trans (by rw[show (4:ℝ)=3+1 by norm_num];exact bB w1 3))
   exact⟨D ⟨(by norm_num:(0:ℝ)≤1/5).trans u0,u1,fB ((u8 uZ).trans s1),le_sub_iff_add_le.mpr (fB (by rw[mul_add];exact s2.trans (by norm_num)))⟩,nofun,nofun,nofun,fun _=>⟨gq ((bo w1 1).trans s1) (by norm_num),gp s3 (by norm_num),u0⟩,nofun,nofun,nofun⟩
 · obtain⟨u0,u1,r1,r2,t1,t2⟩:=B (t:=1-s) (by rw[show 2-5*(1-s)=5*s-3 by ring];exact⟨hx.1,hx.2.1,(sub_le_sub_iff_left 1).mp hx.2.2.2,le_sub_comm.mp hx.2.2.1⟩);exact⟨D ⟨u0,u1.trans N5,(sub_le_sub_iff_left 1).mp r2,le_sub_comm.mp r1⟩,nofun,nofun,nofun,nofun,fun _=>⟨by simpa only[sub_sub_cancel] using bU (a:=1) (b:=2/5) le_rfl t2 (by norm_num),by simpa only[sub_sub_cancel] using nN (a:=1) (b:=1/3) le_rfl t1 (by norm_num),u1⟩,nofun,nofun⟩
 · obtain⟨d,r1,r2,r3⟩:=A lm gk hx;rw[show ((3:ℝ)+1)/5=4/5 by ring] at r2;exact⟨d,nofun,nofun,nofun,nofun,nofun,fun _=>⟨r1,r2,r3⟩,nofun⟩
 · obtain⟨d,r1,_,r3⟩:=A cd.le le_rfl hx;exact⟨d,nofun,nofun,nofun,nofun,nofun,nofun,fun _=>⟨r1,r3⟩⟩
lemma gb(g:ℕ)(i:Fin (4*7^g))(c:Fin 7):zS (g+1) (zd i c)⊆zS g i:=fun _ h=>(kn h).1.1
def pl:pL (∀(g:ℕ)(i:Fin (4*7^g)){ak ah:Fin 7},ak≠ah → Disjoint (z9 (g+1) (zd i ak)) (z9 (g+1) (zd i ah))):=⟨fun g i {ak} {ah} a=>by
 rw[vJ];intro x h1 h2;simp only[z9,vP,z6,cX] at h1 h2;set p:=zA g (zf g i) x;have T (c:Fin 7)(h:0<(bQ c p).2∧(bQ c p).2<1/3∧(bQ c p).2<(bQ c p).1∧(bQ c p).1<1-(bQ c p).2):
  c.val=if p.1<1/5 then 0 else if p.1<2/5 then (if p.1+p.2<2/5 then 1 else 2) else if p.1<3/5 then 3 else if p.1<4/5 then (if p.1-p.2<3/5 then 4 else 5) else 6:=by
  have A{a:ℝ}(h:0<5*p.2∧5*p.2<1/3∧5*p.2<5*p.1-a∧5*p.1-a<1-5*p.2):a/5< p.1∧p.1<(a+1)/5∧p.1+p.2<(a+1)/5∧a/5< p.1-p.2:=by{have q1:a/5< p.1-p.2:=(div_lt_iff₀' aB).mpr (by rw[mul_sub];exact lt_sub_comm.mp h.2.2.1);have q2:p.1+p.2<(a+1)/5:=(lt_div_iff₀' aB).mpr (by rw[mul_add];have r:=cf (sub_lt_iff_lt_add.mp h.2.2.2) (5*p.2);rwa[show 1-5*p.2+a+5*p.2=a+1 by ring] at r);have u0:0< p.2:=cD h.1 (by norm_num);exact⟨uY q1 (jQ _ u0.le),(k2 p.1 u0).trans q2,q2,q1⟩}
  have N{x y z:ℝ}(u:x≤ y)(v:y< z):¬z< x:=not_lt.mpr (u.trans v.le);have N1:(1:ℝ)/5≤2/5:=by norm_num
  have N2:(2:ℝ)/5≤3/5:=by norm_num
  have N3:(3:ℝ)/5≤4/5:=by norm_num
  rcases bH c with rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp only[bQ] at h
  · obtain⟨_,v,_,_⟩:=A (a:=0) ⟨h.1,h.2.1,by rw[jJ];exact h.2.2.1,by rw[jJ];exact h.2.2.2⟩;rw[gZ] at v;rw[if_pos v]
  · obtain⟨u,v,w,_⟩:=A h;rw[show ((1:ℝ)+1)/5=2/5 by ring] at v w;rw[if_neg u.not_gt,if_pos v,if_pos w]
  · have u:(1:ℝ)/5< p.1∧p.1<2/5∧2/5< p.1+p.2:=⟨cD (sub_lt_comm.mp h.2.1) (by norm_num),cM (jS.mp h.1) (by norm_num),cD (by rw[mul_add];exact lt_add_of_sub_left_lt h.2.2.1) (by norm_num)⟩;rw[if_neg u.1.not_gt,if_pos u.2.1,if_neg u.2.2.not_gt]
  · have u:(2:ℝ)/5< p.1∧p.1<3/5:=⟨cD (jS.mp (h.1.trans h.2.2.1)) (by norm_num),cM (by have q:=jS.mpr h.2.2.2;have r:=add_pos q h.1;rwa[show 1-(5*p.2-1)-(5*p.1-2)+(5*p.2-1)=3-5*p.1 by ring,jS] at r) (by norm_num)⟩;rw[if_neg (N N1 u.1),if_neg u.1.not_gt,if_pos u.2]
  · have u:(3:ℝ)/5< p.1∧p.1<4/5∧p.1-p.2<3/5:=⟨cD (jS.mp h.1) (by norm_num),cM (sub_lt_iff_lt_add.mp h.2.1) (by norm_num),cM (by rw[mul_sub];have q:=jS.mpr h.2.2.2;rwa[show 1-(5*p.1-3)-(1-5*p.2)=3-(5*p.1-5*p.2) by ring,jS] at q) (by norm_num)⟩;rw[if_neg (N (N1.trans N2) u.1),if_neg (N N2 u.1),if_neg u.1.not_gt,if_pos u.2.1,if_pos u.2.2]
  · obtain⟨u,v,_,w⟩:=A h;rw[show ((3:ℝ)+1)/5=4/5 by ring] at v;rw[if_neg (N (N1.trans N2) u),if_neg (N N2 u),if_neg u.not_gt,if_pos v,if_neg w.not_gt]
  · obtain⟨u,_,_,_⟩:=A h;rw[if_neg (N (N1.trans (N2.trans N3)) u),if_neg (N (N2.trans N3) u),if_neg (N N3 u),if_neg u.not_gt]
 exact a (Fin.ext ((T ak h1).trans (T ah h2).symm))⟩
def pk:pL (∀(g:ℕ)(i:Fin (4*7^g))(c:Fin 7),Disjoint (z9 (g+1) (zd i c)) (k0 g i)):=⟨fun g i c=>by
 rw[vJ];intro x h1 h2;simp only[z9,k0,vP,z6,cX] at h1 h2;set x0:=(zA g (zf g i) x).1;set x1:=(zA g (zf g i) x).2;have A{a:ℝ}(p:1+a≤2)(h:5*x0-a<1-5*x1)(u:0<5*x1)(s:(2:ℝ)/5≤ x0):False:=((uY (sub_lt_iff_lt_add.mp h) (bo (jQ 1 u.le) a)).trans_le (p.trans ((uJ aB).mp s))).false;have B{a:ℝ}(p:3≤ a)(h:5*x1<5*x0-a)(u:0<5*x1)(s:x0≤3/5):False:=(sub_nonpos.mpr (((uK aB).mp s).trans p)).not_gt (u.trans h);rcases bH c with rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp only[bQ] at h1
 exacts[A (a:=0) (by norm_num) (by simpa only[jJ] using h1.2.2.2) h1.1 h2.1,A (a:=1) (by norm_num) h1.2.2.2 h1.1 h2.1,((jS.mp h1.1).not_ge ((uJ aB).mp h2.1)),((jS.mp h1.1).not_ge ((uK aB).mp h2.2.2.2)),((jS.mp h1.1).not_ge ((uK aB).mp h2.2.1)),B le_rfl h1.2.2.1 h1.1 h2.2.1,B gk h1.2.2.1 h1.1 h2.2.1]⟩
lemma lh:∀(g:ℕ) {i j:Fin (4*7^g)},i≠j→ Disjoint (z9 g i) (z9 g j)
|0,i,j,bm=>by
    rw[vJ];intro x hi hj;have T (q:Fin 4)(h:x∈z9 0 q):q.val=if x 1<0 then 0 else if 1< x 0 then 1 else if 1< x 1 then 2 else 3:=by
     rcases be q with rfl|rfl|rfl|rfl<;>simp only[z9,vP,zf,zA,zn,zk,pow_zero,g7,gJ,gK,gL,jJ,g8,gU,v7,gZ,neg_zero,neg_neg,mul_neg] at h
     · rw[if_pos (neg_pos.mp h.1)]
     · rw[if_neg (h.1.trans h.2.2.1).not_gt,if_pos (jS.mp h.1)]
     · have y1:1< x 1:=jS.mp h.1;have x1:x 0<1:=sub_neg.mp (neg_pos.mp (h.1.trans h.2.2.1));rw[if_neg (vX.trans y1).not_gt,if_neg x1.not_gt,if_pos y1]
     · have x0:x 0<0:=neg_pos.mp h.1;have y1:x 1<1:=sub_neg.mp (neg_pos.mp (h.1.trans h.2.2.1));have y0:0< x 1:=h.1.trans ((sub_lt_sub_iff_left 1).mp (by simpa only[neg_sub] using h.2.2.2));rw[if_neg y0.not_gt,if_neg (x0.trans vX).not_gt,if_neg y1.not_gt]
    exact bm (Fin.ext ((T i hi).trans (T j hj).symm))
|g+1,i,j,bm=>by
    obtain⟨pi,ci,rfl⟩:=cT i;obtain⟨pj,cj,rfl⟩:=cT j
    by_cases hp:pi=pj
    · subst hp
      exact pl.1 g pi (fun hc=>bm (gW _ hc))
    · exact(lh g hp).mono
       (jx.1 g pi ci) (jx.1 g pj cj)
lemma lg(g:ℕ){i j:Fin (4*7^g)}(a:i≠j):Disjoint (z9 g i) (zS g j):=((lh g a).closure_right (mx g i)).mono_right
  (pm.1 g j)
lemma mu:∀(g:ℕ) (i:Fin (4*7^g)),Disjoint (z9 g i) (zo g)
|0,i=>by
    have h:zo 0=ze 0 0 0:=by simp[zo]
    rw[h,vJ];intro x hi hx;rcases fh i with rfl|rfl|rfl|rfl<;>simp only[z9,vP,zf,zA,zn,zk,pow_zero,g7,gJ,gK,gL,jJ,g8,gU,v7,gZ,neg_zero,neg_neg,mul_neg,ze,div_one] at hi hx
    exacts[not_le_of_gt hx.2.2.1 (neg_pos.mp hi.1).le,not_le_of_gt hx.2.1 (jS.mp hi.1).le,not_le_of_gt hx.2.2.2 (jS.mp hi.1).le,not_le_of_gt hx.1 (neg_pos.mp hi.1).le]
|g+1,j=>by
    obtain⟨i,c,rfl⟩:=cT j;rw[cS,disjoint_union_right]
    refine⟨(mu g i).mono_left (jx.1 g i c),disjoint_iUnion_right.mpr fun i'=>?_⟩
    by_cases h:i=i'
    · subst h
      exact(pk.1 g i c).mono_right
       (yB.trans (kD g i))
    · exact(lg g h).mono
       (jx.1 g i c) (mv g i')
def fb(g:ℕ):Set E2:=closure (zo g)∪⋃ i:Fin (4*7^g),zS g i
lemma ph(g:ℕ):IsClosed (fb g):=jN.union (isClosed_iUnion_of_finite fun i=>mw g i)
def pg:pL (∀(g:ℕ),fb (g+1)⊆fb g):=⟨fun g=>by
 refine union_subset ?_ ?_
 · rw[cS,closure_union,closure_iUnion_of_finite]
   refine union_subset subset_union_left (iUnion_subset fun i=>?_)
   exact(oj g i).trans
    ((vO (zS g) i).trans subset_union_right)
 · refine iUnion_subset fun j=>?_
   obtain⟨i,c,rfl⟩:=cT j
   exact(gb g i c).trans
    ((vO (zS g) i).trans subset_union_right)⟩
lemma pf{aK an:ℕ}(h:aK≤ an):fb an⊆fb aK :=by
 induction h with
|refl=>exact Subset.rfl
|step _ ih=>exact(pg.1 _).trans ih
lemma lT(g:ℕ):closure za⊆fb g:=by
 refine g4 (iUnion_subset fun k=>?_) (ph g)
 rcases le_total k g with hkg|hgk
 · exact(eo hkg).trans (yB.trans subset_union_left)
 · exact(yB.trans subset_union_left).trans (pf hgk)
lemma ol:∀ x∈closure za,-(1:ℝ)/3< x 0∧x 0<4/3∧-(1:ℝ)/3< x 1∧x 1<4/3:=by
 have S{t:ℝ}(p:0≤ t)(q:t≤1):-(1:ℝ)/3< t∧t<4/3:=⟨uY (by norm_num) p,uX q (by norm_num)⟩;have W(i:Fin (4*7^0))(x:E2)(b:0≤(zA 0 (zf 0 i) x).1∧(zA 0 (zf 0 i) x).1≤1∧0≤(zA 0 (zf 0 i) x).2∧(zA 0 (zf 0 i) x).2<1/3):-(1:ℝ)/3< x 0∧x 0<4/3∧-(1:ℝ)/3< x 1∧x 1<4/3:=by
  have U{t:ℝ}(p:0≤ t)(q:t<1/3):(-(1:ℝ)/3< -t∧-t<4/3)∧-(1:ℝ)/3< t+1∧t+1<4/3:=⟨⟨by simpa only[neg_div] using neg_lt_neg q,(neg_nonpos.mpr p).trans_lt (by norm_num)⟩,uY (by norm_num) (u9 p),uY (cf q 1) (by norm_num)⟩;have V{t:ℝ}(p:0≤ -(t-1))(q: -(t-1)≤1):-(1:ℝ)/3< t∧t<4/3:=S (by{have r:=jP.mpr q;rwa[show 1 - -(t-1)=t by ring] at r}) (sub_nonpos.mp (neg_nonneg.mp p))
  (rcases fh i with rfl|rfl|rfl|rfl)<;>simp only[zf,zA,zn,zk,pow_zero,g7,gJ,gK,gL,jJ,g8,gU,v7,gZ,neg_zero,neg_neg,mul_neg] at b
  · have u:=(U b.2.2.1 b.2.2.2).1;rw[neg_neg] at u;exact⟨(S b.1 b.2.1).1,(S b.1 b.2.1).2,u⟩
  · have u:=(U b.2.2.1 b.2.2.2).2;rw[jR] at u;exact⟨u.1,u.2,S b.1 b.2.1⟩
  · have u:=(U b.2.2.1 b.2.2.2).2;rw[jR] at u;exact⟨(V b.1 b.2.1).1,(V b.1 b.2.1).2,u⟩
  · have u:=(U b.2.2.1 b.2.2.2).1;rw[neg_neg] at u;exact⟨u.1,u.2,V b.1 b.2.1⟩
 intro x hx
 rcases lT 1 hx with hx|hx
 · rw[cS,closure_union,closure_iUnion_of_finite] at hx;rcases hx with hx|hx
   · have h0:zo 0=cr 0 1 0 1:=by{simp[zo,ze,cr,div_one]};rw[h0] at hx;obtain⟨c1,c2,c3,c4⟩:=fK 0 1 0 1 hx;exact⟨(S c1 c2).1,(S c1 c2).2,S c3 c4⟩
   · obtain⟨i,hi⟩:=yP.mp hx;obtain⟨c1,c2,c3,c4⟩:=kD 0 i hi;exact W i x ⟨(by norm_num:(0:ℝ)≤2/5).trans c1,c2.trans (by norm_num),c3,c4.trans_lt (by norm_num)⟩
 · obtain⟨j,hj⟩:=yP.mp hx;obtain⟨i,c,rfl⟩:=cT j;obtain⟨c1,c2,c3,c4⟩:=(kn hj).1.2;exact W i x ⟨c1,c2,c3,c4.trans_lt (by norm_num)⟩
lemma zZ:∀ x∈za,-(1:ℝ)/3< x 0∧x 0<4/3∧-(1:ℝ)/3< x 1∧x 1<4/3:=fun x hx=>ol x (yB hx)
lemma zQ:IsBounded za:=by
 rw[isBounded_iff_subset_ball (0:E2)]
 refine⟨3,fun x hx=>?_⟩
 obtain⟨mj,mh,mf,me⟩:=zZ x hx;rw[mem_ball,dist_zero_right]
 exact uX (mC x) ((uL (max_lt (abs_lt.mpr ⟨lt_trans (by norm_num) mj,mh⟩) (abs_lt.mpr ⟨lt_trans (by norm_num) mf,me⟩)) aV).trans_le (by norm_num))
lemma ms:zu (1/2) (1/2)∈za:=yP.mpr ⟨0,.inl (by simp[ze,zY,zW];norm_num)⟩
def bv(g:ℕ)(i:Fin (4*7^g)):E2:=bq g (zf g i) (1/2) (7/20)
lemma rT:∀(g:ℕ) (i:Fin (4*7^g)),bv g i∉fb g
|0,i=>by
    intro hx;have S{t:ℝ}(p:0≤ t)(q:t≤1):-(1:ℝ)/3≤ t∧t≤4/3:=⟨gF (by norm_num) p,q.trans (by norm_num)⟩
    have B: -(1:ℝ)/3≤(bv 0 i) 0∧(bv 0 i) 0≤4/3∧-(1:ℝ)/3≤(bv 0 i) 1∧(bv 0 i) 1≤4/3:=by
     rcases hx with hx|hx
     · have h0:zo 0=cr 0 1 0 1:=by{simp[zo,ze,cr,div_one]};rw[h0] at hx;obtain⟨a,b,c,d⟩:=fK 0 1 0 1 hx;exact⟨(S a b).1,(S a b).2,S c d⟩
     · obtain⟨j,hj⟩:=yP.mp hx
       have W{s u:ℝ}(h:0≤ u∧u≤1/3∧u≤ s∧s≤1-u):(-(1:ℝ)/3≤ s∧s≤4/3)∧(-(1:ℝ)/3≤ -u∧-u≤4/3)∧(-(1:ℝ)/3≤ u+1∧u+1≤4/3)∧(-(1:ℝ)/3≤1-s∧1-s≤4/3):=by
        have s0:=h.1.trans h.2.2.1;have s1:=h.2.2.2.trans (jQ 1 h.1)
        exact⟨S s0 s1,⟨by simpa only[neg_div] using jT h.2.1,(neg_nonpos.mpr h.1).trans (by norm_num)⟩,⟨gF (by norm_num) (u9 h.1),(bo h.2.1 1).trans (by norm_num)⟩,S (jP.mpr s1) (jQ 1 s0)⟩
       (rcases fh j with rfl|rfl|rfl|rfl)<;>simp only[zS,vP,zf,zA,zn,zk,pow_zero,g7,gJ,gK,gL,jJ,g8,gU,v7,gZ,neg_zero,neg_neg,mul_neg] at hj
       · have w:=(W hj).2.1;rw[neg_neg] at w;exact⟨(W hj).1.1,(W hj).1.2,w⟩
       · have w:=(W hj).2.2.1;rw[jR] at w;exact⟨w.1,w.2,(W hj).1⟩
       · have w:=(W hj).2.2.1;have v:=(W hj).2.2.2;rw[jR] at w;rw[neg_sub,sub_sub_cancel] at v;exact⟨v.1,v.2,w⟩
       · have w:=(W hj).2.1;have v:=(W hj).2.2.2;rw[neg_neg] at w;rw[neg_sub,sub_sub_cancel] at v;exact⟨w.1,w.2,v⟩
    (rcases fh i with rfl|rfl|rfl|rfl)<;>simp only[bv,zf,bq,zn,zk,zY,zW,pow_zero,inv_one,gJ,gK,gL,g8,gU,mul_neg,v7,gZ,neg_zero,neg_neg] at B<;>norm_num at B
|g+1,idx=>by
    obtain⟨i,c,rfl⟩:=cT idx;have a:zA (g+1) (zf (g+1) (zd i c)) (bv (g+1) (zd i c))=(1/2,7/20):=ej _ _ _ _;set p:=zA g (zf g i) (bv (g+1) (zd i c))
    have E(v q r:ℝ)(h:5*v-q=1/2)(e:(1/2+q)/5=r):v=r:=ec (eq_add_of_sub_eq h) e;have Q:(p.1,p.2)=(1/10,7/100)∨(p.1,p.2)=(3/10,7/100)∨(p.1,p.2)=(33/100,1/10)∨(p.1,p.2)=(1/2,27/100)∨(p.1,p.2)=(67/100,1/10)∨(p.1,p.2)=(7/10,7/100)∨(p.1,p.2)=(9/10,7/100):=by
     rw[z6,cX] at a;change bQ c p=_ at a;have U{v:ℝ}(h:5*v=7/20):v=7/100:=ec h (by norm_num);rcases bH c with rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>simp only[bQ,Prod.mk.injEq] at a
     exacts[.inl (Prod.ext (ec a.1 (by norm_num)) (U a.2)),.inr (.inl (Prod.ext (E _ _ _ a.1 (by norm_num)) (U a.2))),.inr (.inr (.inl (Prod.ext (ec (a:=2-7/20) (eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp a.2).symm) (by norm_num)) (ec a.1 (by norm_num))))),.inr (.inr (.inr (.inl (Prod.ext (E _ _ _ a.1 (by norm_num)) (ec (eq_add_of_sub_eq a.2) (by norm_num)))))),.inr (.inr (.inr (.inr (.inl (Prod.ext (ec (eq_add_of_sub_eq a.2) (by norm_num)) (ec (a:=1-1/2) (eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp a.1).symm) (by norm_num))))))),.inr (.inr (.inr (.inr (.inr (.inl (Prod.ext (E _ _ _ a.1 (by norm_num)) (U a.2))))))),.inr (.inr (.inr (.inr (.inr (.inr (Prod.ext (E _ _ _ a.1 (by norm_num)) (U a.2)))))))]
    have C1 (P:ℝ→ℝ→Prop)(h:P p.1 p.2→False)(w1:P (1/10) (7/100))(w2:P (3/10) (7/100))(w3:P (33/100) (1/10))(w4:P (1/2) (27/100))(w5:P (67/100) (1/10))(w6:P (7/10) (7/100))(w7:P (9/10) (7/100)):False:=h (by rcases Q with e|e|e|e|e|e|e<;>rw[(Prod.mk.inj e).1,(Prod.mk.inj e).2];exacts[w1,w2,w3,w4,w5,w6,w7])
    have c0:(1:ℝ)/15<7/100:=by{norm_num};have c1:(7:ℝ)/100<1/10:=by{norm_num};have c2:(1:ℝ)/10<1/5:=by{norm_num};have c15:(1:ℝ)/5<4/15:=by{norm_num};have c3:(4:ℝ)/15<27/100:=by{norm_num};have c4:(27:ℝ)/100<3/10:=by{norm_num};have c5:(3:ℝ)/10<33/100:=by{norm_num};have c6:(33:ℝ)/100<1/3:=by{norm_num};have c25:(1:ℝ)/3<2/5:=by{norm_num};have c58:(2:ℝ)/5<3/5:=by{norm_num};have c8:(3:ℝ)/5<2/3:=by{norm_num};have c9:(2:ℝ)/3<67/100:=by{norm_num};have cA:(67:ℝ)/100<7/10:=by{norm_num};have cB:(7:ℝ)/10<9/10:=by{norm_num};have c13:=c5.trans c6;have c7:=c58.trans (c8.trans c9);have c46:=c25.trans c58;have c27:=c15.trans c3;have c10:=c2.trans (c27.trans (c4.trans c13));have N{x y:ℝ}(h:x< y):y≤ x→False:=not_le_of_gt h
    have b:bv (g+1) (zd i c)∈z9 g i:=by change 0< p.2∧p.2<1/3∧p.2< p.1∧p.1<1-p.2;rcases Q with e|e|e|e|e|e|e<;>rw[(Prod.mk.inj e).1,(Prod.mk.inj e).2]<;>norm_num
    rintro (hx|hx)
    · rw[cS,closure_union,closure_iUnion_of_finite] at hx;rcases hx with hx|hx
      · exact vJ.mp ((mu g i).closure_right (mx g i)) b hx
      · obtain⟨j,hj⟩:=yP.mp hx;by_cases d:i=j
        · subst d;have e:=kD g i hj;exact C1 (fun s u=>¬((2:ℝ)/5≤ s∧s≤3/5∧u≤1/5)) (fun f=>f ⟨e.1,e.2.1,e.2.2.2⟩) (N (c10.trans c25)∘And.left) (N (c13.trans c25)∘And.left) (N (c6.trans c25)∘And.left) (fun h=>N c27 h.2.2) (fun h=>N (c8.trans c9) h.2.1) (fun h=>N (c8.trans (c9.trans cA)) h.2.1) (fun h=>N (c8.trans (c9.trans (cA.trans cB))) h.2.1)
        · exact vJ.mp (lg g d) b (oj g j hj)
    · obtain⟨j',hj'⟩:=yP.mp hx;obtain⟨j,c',rfl⟩:=cT j';by_cases d:i=j
      · subst d;have K:=kn hj';have K7(h:p.2≤1/15):False:=C1 (fun _ u=>¬u≤1/15) (· h) (N c0) (N c0) (N (c0.trans c1)) (N (c0.trans (c1.trans (c2.trans c27)))) (N (c0.trans c1)) (N c0) (N c0)
        rcases bH c' with rfl|rfl|rfl|rfl|rfl|rfl|rfl
        exacts[K7 (K.2.1 rfl).2,K7 (K.2.2.1 rfl).2.2,C1 (fun s u=>¬((1:ℝ)/3≤ s∧s≤2/5∧u≤1/5)) (· (K.2.2.2.1 rfl)) (N c10∘And.left) (N c13∘And.left) (N c6∘And.left) (fun h=>N c27 h.2.2) (fun h=>N c7 h.2.1) (fun h=>N (c7.trans cA) h.2.1) (fun h=>N (c7.trans (cA.trans cB)) h.2.1),C1 (fun _ u=>¬((1:ℝ)/5≤ u∧u≤4/15)) (· ⟨(K.2.2.2.2.1 rfl).2.2,K.1.2.2.2.2⟩) (N (c1.trans c2)∘And.left) (N (c1.trans c2)∘And.left) (N c2∘And.left) (N c3∘And.right) (N c2∘And.left) (N (c1.trans c2)∘And.left) (N (c1.trans c2)∘And.left),C1 (fun s u=>¬((3:ℝ)/5≤ s∧s≤2/3∧u≤1/5)) (· (K.2.2.2.2.2.1 rfl)) (N (c10.trans c46)∘And.left) (N (c13.trans c46)∘And.left) (N (c6.trans c46)∘And.left) (fun h=>N c27 h.2.2) (fun h=>N c9 h.2.1) (fun h=>N (c9.trans cA) h.2.1) (fun h=>N (c9.trans (cA.trans cB)) h.2.1),K7 (K.2.2.2.2.2.2.1 rfl).2.2,K7 (K.2.2.2.2.2.2.2 rfl).2]
      · exact vJ.mp (lg g d) b (gb g j c' hj')
lemma ou(g:ℕ)(i:Fin (4*7^g)):bv g i∉closure za:=fun h=>rT g i (lT g h)
lemma lV(g:ℕ)(i:Fin (4*7^g)):bv g i∉za:=fun h=>ou g i (yB h)
def dg(g:ℕ)(i:Fin (4*7^g)):Set E2:={x|0≤(zA g (zf g i) x).1∧(zA g (zf g i) x).1≤1∧(zA g (zf g i) x).2=0}
lemma rQ(g:ℕ)(i:Fin (4*7^g)):dg g i⊆zS g i:=fun _ ⟨h1,h2,h3⟩=>⟨h3.symm.le,h3.symm▸by norm_num,h3.symm▸h1,by rwa[h3,jJ]⟩
lemma om:∀(g:ℕ) {x:E2},x∈closure (zo g)→ x∉zo g→∃ i:Fin (4*7^g),x∈dg g i
|0,x,ch,bl=>by
    have h0:zo 0=cr 0 1 0 1:=by simp[zo,ze,cr,div_one]
    rw[h0] at ch bl;obtain⟨ha,hb,hc,hd⟩:=fK 0 1 0 1 ch;have b:x 0=0∨x 0=1∨x 1=0∨x 1=1:=by
     by_contra h
     push Not at h;exact bl ⟨lt_of_le_of_ne ha h.1.symm,lt_of_le_of_ne hb h.2.1,lt_of_le_of_ne hc h.2.2.1.symm,lt_of_le_of_ne hd h.2.2.2⟩
    rcases b with h|h|h|h
    · refine⟨3,?_⟩
      simp[dg,zf,zA,zn,zk,h,hc,hd]
    · refine⟨1,?_⟩
      simp[dg,zf,zA,zn,zk,h,hc,hd]
    · refine⟨0,?_⟩
      simp[dg,zf,zA,zn,zk,h,ha,hb]
    · refine⟨2,?_⟩
      simp[dg,zf,zA,zn,zk,h,ha,hb]
|g+1,x,ch,bl=>by
    rw[cS] at ch bl;rw[closure_union,closure_iUnion_of_finite] at ch;rcases ch with ch|ch
    · rcases om g ch (fun h=>bl (.inl h)) with
       ⟨i,cG,bN,hu0⟩
      have u5:5*(zA g (zf g i) x).2=0:=by{rw[hu0,gU]};have a:¬((2:ℝ)/5<(zA g (zf g i) x).1∧(zA g (zf g i) x).1<3/5):=fun ⟨h1,h2⟩=>bl (.inr (yP.mpr ⟨i,(cQ.1 g i x).mpr ⟨h1,h2,hu0.ge,hu0▸by norm_num⟩⟩))
      set s:=(zA g (zf g i) x).1;have K{q:ℝ}(p:q/5≤ s)(r:s≤(q+1)/5):0≤5*s-q∧5*s-q≤1∧5*(zA g (zf g i) x).2=0:=⟨jP.mpr ((uJ aB).mp p),sub_le_iff_le_add'.mpr ((uK aB).mp r),u5⟩;rcases le_or_gt s (1/5) with h1|h1
      · exact⟨zd i 0,by simp only[dg,vP,z6,cX,bQ,Fin.isValue,Fin.coe_ofNat_eq_mod];exact⟨uN aB.le cG,(uK aB).mp h1,u5⟩⟩
      · rcases le_or_gt s (2/5) with h2|h2
        · exact⟨zd i 1,by simp only[dg,vP,z6,cX,bQ,Fin.isValue,Fin.val_one];exact K h1.le (by norm_num at h2 ⊢;exact h2)⟩
        · have h3:(3:ℝ)/5≤ s:=by{by_contra bb;exact a ⟨h2,jL bb⟩}
          rcases le_or_gt s (4/5) with h4|h4
          · exact⟨zd i 5,by simp only[dg,vP,z6,cX,bQ,Fin.isValue,Fin.coe_ofNat_eq_mod];exact K h3 (by norm_num at h4 ⊢;exact h4)⟩
          · exact⟨zd i 6,by simp only[dg,vP,z6,cX,bQ,Fin.isValue,Fin.coe_ofNat_eq_mod];exact K h4.le (by simpa only[show ((4:ℝ)+1)/5=1 by norm_num] using bN)⟩
    · obtain⟨i,hi⟩:=yP.mp ch
      obtain⟨cG,bN,hu0,hu1⟩:=kD g i hi
      have a:¬((2:ℝ)/5<(zA g (zf g i) x).1∧(zA g (zf g i) x).1<3/5∧(zA g (zf g i) x).2<1/5):=fun ⟨h1,h2,h3⟩=>bl (.inr (yP.mpr ⟨i,(cQ.1 g i x).mpr ⟨h1,h2,hu0,h3⟩⟩))
      have b:(zA g (zf g i) x).1=2/5∨(zA g (zf g i) x).1=3/5∨(zA g (zf g i) x).2=1/5:=by
       by_contra h
       push Not at h;exact a ⟨lt_of_le_of_ne cG h.1.symm,lt_of_le_of_ne bN h.2.1,lt_of_le_of_ne hu1 h.2.2⟩
      have U1:5*(zA g (zf g i) x).2≤1:=(uK aB).mp hu1;have U0:0≤5*(zA g (zf g i) x).2:=uN aB.le hu0;rcases b with h|h|h
      · exact⟨zd i 2,by simp only[dg,vP,z6,cX,bQ,Fin.isValue,Fin.coe_ofNat_eq_mod,h];exact⟨U0,U1,by norm_num⟩⟩
      · exact⟨zd i 4,by simp only[dg,vP,z6,cX,bQ,Fin.isValue,Fin.coe_ofNat_eq_mod,h];exact⟨jP.mpr U1,jQ 1 U0,by norm_num⟩⟩
      · exact⟨zd i 3,by simp only[dg,vP,z6,cX,bQ,Fin.isValue,Fin.coe_ofNat_eq_mod,h];exact⟨jP.mpr ((uJ aB).mp cG),sub_le_iff_le_add.mpr (((uK aB).mp bN).trans_eq (by norm_num)),by norm_num⟩⟩
lemma ov(R:ℝ):∃ g:ℕ,R<(5:ℝ)^g:=by
 have a:∀ n:ℕ,(n:ℝ)≤(5:ℝ)^n:=fun n=>by
  induction n with
 |zero=>norm_num
 |succ m ih=>
     rw[gE,Nat.cast_succ];linarith[show (1:ℝ)≤(5:ℝ)^m from uA cV]
 obtain⟨n,hn⟩:=exists_nat_gt R;exact⟨n,hn.trans_le (a n)⟩
def pQ:pL (interior (closure za)=za):=⟨by
 refine Subset.antisymm ?_ (interior_maximal yB zh)
 intro x hx
 by_contra bl
 obtain⟨ε,hε,ba⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx);obtain⟨g,hg⟩:=ov (2/ε)
 have hp:(0:ℝ)<(5:ℝ)^g:=ao g;have b:2/(5:ℝ)^g < ε:=by
  rw[uG hp]
  have:=(uG hε).mp hg
  linarith
 have a:∃ i:Fin (4*7^g),x∈zS g i:=by
  rcases lT g (interior_subset hx) with ch|a
  · rcases om g ch
     (fun h=>bl (yP.mpr ⟨g,h⟩)) with ⟨i,hi⟩
    exact⟨i,rQ g i hi⟩
  · exact yP.mp a
 obtain⟨i,hu0,hu1,hus,hsu⟩:=a
 have c:zK x (bv g i)≤1/(5:ℝ)^g:=by
  rw[bv,fc g (zf g i),ej];refine yD (max_le ?_ ?_) hp.le
  · exact abs_le.mpr ⟨gF (by norm_num:-(1:ℝ)≤0-1/2) (u6 (hu0.trans hus) _),(u6 (hsu.trans (jQ 1 hu0)) _).trans (by norm_num)⟩
  · exact abs_le.mpr ⟨gF (by norm_num:-(1:ℝ)≤0-7/20) (u6 hu0 _),(u6 hu1 _).trans (by norm_num)⟩
 have hd:dist x (bv g i) < ε:=uX ((fm.1 x (bv g i)).trans (gF (yM c aV.le) (k1 (mul_one_div 2 _)))) b;exact ou g i (ba (Metric.mem_ball'.mpr hd))⟩
def zO(m:ℕ)(e:ℤ×ℤ×Fin 4):ℤ×ℤ×Fin 4:=((5:ℤ)^m*e.1,(5:ℤ)^m*e.2.1,e.2.2)
def z1(e:ℤ×ℤ×Fin 4)(a b:ℤ):ℤ×ℤ:=let t:=zn e.2.2;let n:=zk e.2.2
 (e.1+a*t.1+b*n.1+min t.1 0+min n.1 0,e.2.1+a*t.2+b*n.2+min t.2 0+min n.2 0)
def lf:pL (∀(g m:ℕ)(e:ℤ×ℤ×Fin 4)(a b:ℤ)(x:E2),x∈ze (g+m) (z1 (zO m e) a b).1 (z1 (zO m e) a b).2↔(a:ℝ)/(5:ℝ)^m<(zA g e x).1∧(zA g e x).1<((a:ℝ)+1)/(5:ℝ)^m∧(b:ℝ)/(5:ℝ)^m<(zA g e x).2∧(zA g e x).2<((b:ℝ)+1)/(5:ℝ)^m):=⟨fun g m e _ _ _=>by
 obtain⟨px,py,d⟩:=e
 have l:(0:ℝ)<(5:ℝ)^g:=ao g;have k:(0:ℝ)<(5:ℝ)^m:=ao m;have c:(0:ℝ)<(5:ℝ)^(g+m):=ao (g+m);have j:∀(z w:ℝ),z/(5:ℝ)^(g+m)< w↔ z<(5:ℝ)^(g+m)*w:=fun z w=>by
  rw[uG c,gG]
 have i:∀(z w:ℝ),w< z/(5:ℝ)^(g+m)↔(5:ℝ)^(g+m)*w< z:=fun z w=>by
  rw[uH c,gG]
 have h:∀(z w:ℝ),z/(5:ℝ)^m< w↔ z<(5:ℝ)^m*w:=fun z w=>by
  rw[uG k,gG]
 have f:∀(z w:ℝ),w< z/(5:ℝ)^m↔(5:ℝ)^m*w< z:=fun z w=>by
  rw[uH k,gG]
 simp only[ze,vP,j,i,h,f];rw[pow_add];set G:=(5:ℝ)^g;set M:=(5:ℝ)^m;have L{u v p q:ℝ}(e:v-u=q-p):u< v↔ p< q:=by rw[←jS,e,jS]
 have P(p w u:ℝ):(M*p+u< G*M*w↔ u< M*(G*w-p))∧(G*M*w< M*p+u+1↔ M*(G*w-p)< u+1):=⟨L (by ring),L (by ring)⟩;have Q(p w u:ℝ):(M*p+-u+-1< G*M*w↔ -(M*(G*w-p))< u+1)∧(G*M*w< M*p+-u+-1+1↔ u< -(M*(G*w-p))):=⟨L (by ring),L (by ring)⟩;have C1{a1 a2 a3 a4 b1 b2 b3 b4:Prop}(e:(a1↔b1)∧(a2↔b2))(q:(a3↔b4)∧(a4↔b3)):(a1∧a2∧a3∧a4)↔(b1∧b2∧b3∧b4):=⟨fun⟨r1,r2,r3,r4⟩=>⟨e.1.mp r1,e.2.mp r2,q.2.mp r4,q.1.mp r3⟩,fun⟨r1,r2,r3,r4⟩=>⟨e.1.mpr r1,e.2.mpr r2,q.1.mpr r4,q.2.mpr r3⟩⟩;have C2{a1 a2 a3 a4 b1 b2 b3 b4:Prop}(e:(a1↔b3)∧(a2↔b4))(q:(a3↔b1)∧(a4↔b2)):(a1∧a2∧a3∧a4)↔(b1∧b2∧b3∧b4):=⟨fun⟨r1,r2,r3,r4⟩=>⟨q.1.mp r3,q.2.mp r4,e.1.mp r1,e.2.mp r2⟩,fun⟨r1,r2,r3,r4⟩=>⟨e.1.mpr r3,e.2.mpr r4,q.1.mpr r1,q.2.mpr r2⟩⟩;rcases be d with rfl|rfl|rfl|rfl<;>simp only[z1,zO,zA,zn,zk,kh,kg,min_self,gM,gN,Int.cast_pow,gO,gK,gJ,gL,g8,gU,mul_neg,v7,gZ,neg_zero,neg_neg]
 exacts[C1 (P _ _ _) (Q _ _ _),C2 (P _ _ _) (P _ _ _),⟨fun⟨r1,r2,r3,r4⟩=>⟨(Q _ _ _).2.mp r2,(Q _ _ _).1.mp r1,(P _ _ _).1.mp r3,(P _ _ _).2.mp r4⟩,fun⟨r1,r2,r3,r4⟩=>⟨(Q _ _ _).1.mpr r2,(Q _ _ _).2.mpr r1,(P _ _ _).1.mpr r3,(P _ _ _).2.mpr r4⟩⟩,⟨fun⟨r1,r2,r3,r4⟩=>⟨(Q _ _ _).2.mp r4,(Q _ _ _).1.mp r3,(Q _ _ _).2.mp r2,(Q _ _ _).1.mp r1⟩,fun⟨r1,r2,r3,r4⟩=>⟨(Q _ _ _).1.mpr r4,(Q _ _ _).2.mpr r3,(Q _ _ _).1.mpr r2,(Q _ _ _).2.mpr r1⟩⟩]⟩
def cq(g:ℕ)(i:Fin (4*7^g)):ℤ×ℤ:=z1 (zO 1 (zf g i)) 2 0
lemma na(g:ℕ)(i:Fin (4*7^g)):mA g i=ze (g+1) (cq g i).1 (cq g i).2:=by
 ext x;rw[cq,lf.1];simp only[mA,vP,pow_one];norm_num
def cR(k:ℕ)(a b:ℤ):Set E2:=cr (((a:ℝ)-1)/(5:ℝ)^k) (((a:ℝ)+2)/(5:ℝ)^k)
  (((b:ℝ)-1)/(5:ℝ)^k) (((b:ℝ)+2)/(5:ℝ)^k)
def ho:pL (∀(k:ℕ)(a b:ℤ),closure (ze k a b)⊆cR k a b):=⟨fun k _ _=>by
 have hp:(0:ℝ)<(5:ℝ)^k:=ao k
 refine(fK _ _ _ _).trans fun x ⟨h1,h2,h3,h4⟩=>?_
 exact⟨uY (gC (sub_lt_self _ vX) hp) h1,uX h2 (gC (dd one_lt_two _) hp),uY (gC (sub_lt_self _ vX) hp) h3,uX h4 (gC (dd one_lt_two _) hp)⟩⟩
def rJ:pL (∀(k:ℕ)(a b:ℤ),closure (zb k a b)⊆cR k a b):=⟨fun k _ _=>by
 have hp:(0:ℝ)<(5:ℝ)^k:=ao k
 refine(fK _ _ _ _).trans fun x ⟨h1,h2,h3,h4⟩=>?_
 exact⟨uY (gC (sub_lt_sub_left (by norm_num:(1:ℝ)/4<1) _) hp) h1,uX h2 (gC (dd (by norm_num) _) hp),uY (gC (sub_lt_sub_left (by norm_num:(1:ℝ)/4<1) _) hp) h3,uX h4 (gC (dd (by norm_num) _) hp)⟩⟩
def n9:pL (∀{k:ℕ}{a b:ℤ}{x y:E2},x∈ze k a b → zK x y<1/(5:ℝ)^k → y∈cR k a b):=⟨fun {k} {a} {b} {x} {y} hx e=>by
 have h0:=abs_lt.mp ((uF _ _).trans_lt e);have h1:=abs_lt.mp ((uR _ _).trans_lt e);have c:∀ z:ℝ,z/(5:ℝ)^k-1/(5:ℝ)^k=(z-1)/(5:ℝ)^k:=fun z=>(sub_div z 1 _).symm
 have d:∀ z:ℝ,(z+1)/(5:ℝ)^k+1/(5:ℝ)^k=(z+2)/(5:ℝ)^k:=fun z=>by rw[←add_div,g9];norm_num
 have H{z u v:ℝ}(p:z/(5:ℝ)^k< u)(q:u<(z+1)/(5:ℝ)^k)(h:-(1/(5:ℝ)^k)< u-v∧u-v<1/(5:ℝ)^k):(z-1)/(5:ℝ)^k< v∧v<(z+2)/(5:ℝ)^k:=⟨c z▸(u7 p _).trans (sub_lt_comm.mp h.2),d z▸(show v< u+1/(5:ℝ)^k by{have r:=cf (neg_lt.mp h.1) u;rw[neg_sub,jR,add_comm] at r;exact r}).trans (cf q _)⟩;exact⟨(H hx.1 hx.2.1 h0).1,(H hx.1 hx.2.1 h0).2,(H hx.2.2.1 hx.2.2.2 h1).1,(H hx.2.2.1 hx.2.2.2 h1).2⟩⟩
def n8:pL (∀(g m:ℕ)(e:ℤ×ℤ×Fin 4)(a b:ℤ)(x:E2),x∈cR (g+m) (z1 (zO m e) a b).1 (z1 (zO m e) a b).2↔((a:ℝ)-1)/(5:ℝ)^m<(zA g e x).1∧(zA g e x).1<((a:ℝ)+2)/(5:ℝ)^m∧((b:ℝ)-1)/(5:ℝ)^m<(zA g e x).2∧(zA g e x).2<((b:ℝ)+2)/(5:ℝ)^m):=⟨fun g m e _ _ _=>by
 obtain⟨px,py,d⟩:=e
 have f:(0:ℝ)<(5:ℝ)^m:=ao m;have c:(0:ℝ)<(5:ℝ)^(g+m):=ao (g+m);simp only[cR,cr,vP,uG c,uH c,uG f,uH f];rw[pow_add];set G:=(5:ℝ)^g;set M:=(5:ℝ)^m;have L{u v p q:ℝ}(e:v-u=q-p):u< v↔ p< q:=by rw[←jS,e,jS]
 have P(p w u:ℝ):(M*p+u-1< w*(G*M)↔ u-1<(G*w-p)*M)∧(w*(G*M)< M*p+u+2↔(G*w-p)*M< u+2):=⟨L (by ring),L (by ring)⟩;have Q(p w u:ℝ):(M*p+-u+-1-1< w*(G*M)↔ -((G*w-p)*M)< u+2)∧(w*(G*M)< M*p+-u+-1+2↔ u-1< -((G*w-p)*M)):=⟨L (by ring),L (by ring)⟩;rcases be d with rfl|rfl|rfl|rfl<;>simp only[z1,zO,zA,zn,zk,kh,kg,min_self,gM,gN,Int.cast_pow,gO,gK,gJ,gL,g8,gU,mul_neg,neg_mul,v7,gZ,neg_zero,neg_neg]
 exacts[⟨fun⟨r1,r2,r3,r4⟩=>⟨(P _ _ _).1.mp r1,(P _ _ _).2.mp r2,(Q _ _ _).2.mp r4,(Q _ _ _).1.mp r3⟩,fun⟨r1,r2,r3,r4⟩=>⟨(P _ _ _).1.mpr r1,(P _ _ _).2.mpr r2,(Q _ _ _).1.mpr r4,(Q _ _ _).2.mpr r3⟩⟩,⟨fun⟨r1,r2,r3,r4⟩=>⟨(P _ _ _).1.mp r3,(P _ _ _).2.mp r4,(P _ _ _).1.mp r1,(P _ _ _).2.mp r2⟩,fun⟨r1,r2,r3,r4⟩=>⟨(P _ _ _).1.mpr r3,(P _ _ _).2.mpr r4,(P _ _ _).1.mpr r1,(P _ _ _).2.mpr r2⟩⟩,⟨fun⟨r1,r2,r3,r4⟩=>⟨(Q _ _ _).2.mp r2,(Q _ _ _).1.mp r1,(P _ _ _).1.mp r3,(P _ _ _).2.mp r4⟩,fun⟨r1,r2,r3,r4⟩=>⟨(Q _ _ _).1.mpr r2,(Q _ _ _).2.mpr r1,(P _ _ _).1.mpr r3,(P _ _ _).2.mpr r4⟩⟩,⟨fun⟨r1,r2,r3,r4⟩=>⟨(Q _ _ _).2.mp r4,(Q _ _ _).1.mp r3,(Q _ _ _).2.mp r2,(Q _ _ _).1.mp r1⟩,fun⟨r1,r2,r3,r4⟩=>⟨(Q _ _ _).1.mpr r4,(Q _ _ _).2.mpr r3,(Q _ _ _).1.mpr r2,(Q _ _ _).2.mpr r1⟩⟩]⟩
def kG:pL (∀(m:ℕ)(e:ℤ×ℤ×Fin 4)(a b:ℤ),((z1 (zO m e) a b).1/(5:ℤ)^m,(z1 (zO m e) a b).2/(5:ℤ)^m)=z1 e (a/(5:ℤ)^m) (b/(5:ℤ)^m)):=⟨fun m e a b=>by
 obtain⟨px,py,d⟩:=e;set M:ℤ:=(5:ℤ)^m
 have hM:0< M:=pow_pos (by norm_num) _;have c:∀ p z:ℤ,(M*p+z)/M=p+z/M:=fun p z=>by
  rw[add_comm,Int.add_mul_ediv_left _ _ hM.ne',add_comm]
 have f:∀ p z:ℤ,(M*p+ -z+ -1)/M=p+ -(z/M)+ -1:=fun p z=>by
  have hq:M*p+ -z+ -1=(M-1-z % M)+M*(p+ -(z/M)+ -1):=by linarith[gI z M]
  have _:=Int.emod_lt_of_pos z hM;have _:=Int.emod_nonneg z hM.ne';have h:0≤ M-1-z % M:=by omega
  have g:M-1-z % M< M:=by omega
  rw[hq,Int.add_mul_ediv_left _ _ hM.ne',Int.ediv_eq_zero_of_lt h g,gZ]
 have j:min (1:ℤ) 0=0:=rfl;have i:min (-1:ℤ) 0= -1:=rfl
 (rcases be d with rfl|rfl|rfl|rfl)<;>simp only[z1,zO,zn,zk,g8,gU,mul_neg,v7,neg_zero,neg_neg,min_self,j,i,Prod.mk.injEq]
 · exact⟨c px a,f py b⟩
 · exact⟨c px b,c py a⟩
 · exact⟨f px a,c py b⟩
 · exact⟨f px b,f py a⟩⟩
def ox:pL (∀(e:ℤ×ℤ×Fin 4)(a8 aa a9 ac:ℤ),((z1 e a8 aa).1-(z1 e a9 ac).1).natAbs+((z1 e a8 aa).2-(z1 e a9 ac).2).natAbs=(a8 - a9).natAbs+(aa - ac).natAbs):=⟨fun e _ _ _ _=>by
 obtain⟨px,py,d⟩:=e
 have S (p u v m n:ℤ):(p+u+m+n-(p+v+m+n)).natAbs=(u-v).natAbs:=gW Int.natAbs (by ring);have U (u v:ℤ):(-u - -v).natAbs=(u-v).natAbs:=by rw[show -u - -v= -(u-v) by ring,Int.natAbs_neg]
 (rcases be d with rfl|rfl|rfl|rfl)<;>simp only[z1,zn,zk,g8,gU,mul_neg,neg_neg,neg_zero,v7,S,U,Nat.add_comm]⟩
lemma fw(g:ℕ)(a:Fin (4*7^g)):zi g a=z1 (zO 1 (zf g a)) 2 (-2):=by
 simp only[zi,z1,zO,pow_one];obtain⟨px,py,d⟩:=zf g a
 (rcases be d with rfl|rfl|rfl|rfl)<;>simp only[zn,zk,Prod.mk.injEq]<;>omega
lemma nt:zi 0 0=(2,1)∧zi 0 1=(3,2)∧zi 0 2=(2,3)∧zi 0 3=(1,2):=⟨rfl,rfl,rfl,rfl⟩
lemma n7(g:ℕ)(a:Fin (4*7^g)):cR (g+1) (zi g a).1 (zi g a).2⊆za:=by
 intro x hx;rw[fw,n8.1] at hx;simp only[pow_one] at hx
 exact yP.mpr ⟨g,fZ g a ⟨uX (by push_cast;norm_num) hx.1,uY hx.2.1 (by push_cast;norm_num),uX (by push_cast;norm_num) hx.2.2.1,uY hx.2.2.2 (by push_cast;norm_num)⟩⟩
lemma zB(g:ℕ)(a:Fin (4*7^g)):closure (ze (g+1) (zi g a).1 (zi g a).2)⊆za:=(ho.1 _ _ _).trans (n7 g a)
def zN:pL (∀(i j:ℤ),1≤ i∧i≤3 → 1≤ j∧j≤3 → closure (ze 1 i j)⊆za):=⟨fun i j hi hj=>by
 refine(ho.1 1 i j).trans fun x ⟨h1,h2,h3,h4⟩=>?_
 refine yP.mpr ⟨0,.inl ?_⟩
 simp only[ze,vP,pow_zero,gJ,gZ,div_one];simp only[pow_one] at h1 h2 h3 h4;have d:(1:ℝ)≤ i:=by exact_mod_cast hi.1
 have c:(i:ℝ)≤3:=by exact_mod_cast hi.2
 have b:(1:ℝ)≤ j:=by exact_mod_cast hj.1
 have a:(j:ℝ)≤3:=by exact_mod_cast hj.2
 exact⟨uX (div_nonneg (jP.mpr d) aB.le) h1,uY h2 ((div_le_one aB).mpr (gr c le_rfl (by norm_num))),uX (div_nonneg (jP.mpr b) aB.le) h3,uY h4 ((div_le_one aB).mpr (gr a le_rfl (by norm_num)))⟩⟩
def zC(g:ℕ)(i:Fin (4*7^g)):ℤ×ℤ:=z1 (zf g i) 0 (-1)
def dD(g:ℕ)(i:Fin (4*7^g)):ℤ×ℤ:=z1 (zf g i) 0 0
lemma pP(g:ℕ):Function.Injective (zf g):=by
 intro i j hij
 by_contra bm
 have b:bq g (zf g i) (1/2) (1/6)∈z9 g i:=by simp only[z9,vP,ej];norm_num
 have a:bq g (zf g i) (1/2) (1/6)∈z9 g j:=by simpa only[z9,hij] using b
 exact vJ.mp (lh g bm) b a
def ot:pL (∀(g:ℕ)(a b:ℤ)(q:ℤ×ℤ),(yUV.filter (fun i:Fin (4*7^g)=>z1 (zf g i) a b=q)).card≤4):=⟨fun g a b q=>by
 have d:Set.InjOn (fun i:Fin (4*7^g)=>(zf g i).2.2)
  ↑(yUV.filter (fun i:Fin (4*7^g)=>z1 (zf g i) a b=q)):=by
  intro i hi j hj hd;have c:z1 (zf g i) a b=q:=(fH.mp (Finset.mem_coe.mp hi)).2;have e:z1 (zf g j) a b=q:=(fH.mp (Finset.mem_coe.mp hj)).2;apply pP g
  rcases hi':zf g i with ⟨xi,yi,di⟩
  rcases hj':zf g j with ⟨xj,yj,dj⟩
  dsimp only at hd
  rw[hi'] at c hd;rw[hj'] at e hd;change di=dj at hd;subst hd;rw[←e] at c;simp only[z1,Prod.mk.injEq] at c;exact Prod.ext (by linarith[c.1]) (Prod.ext (by linarith[c.2]) rfl)
 calc
  (yUV.filter (fun i:Fin (4*7^g)=>z1 (zf g i) a b=q)).card
  ≤(yUV:Finset (Fin 4)).card:=Finset.card_le_card_of_injOn _ (fun _ _=>fU _) d
  _=4:=by simp⟩
lemma os(g:ℕ)(q:ℤ×ℤ):(yUV.filter (fun i:Fin (4*7^g)=>zC g i=q)).card≤4:=ot.1 g 0 (-1) q
lemma rL(g:ℕ)(q:ℤ×ℤ):(yUV.filter (fun i:Fin (4*7^g)=>dD g i=q)).card≤4:=ot.1 g 0 0 q
def d8(start a:ℤ):ℕ→ List ℤ
|0=>[start]
|n+1=>start :: d8 (start+a) a n
lemma n6(start b:ℤ)(hs:b.natAbs=1):∀ n:ℕ,(d8 start b n).head?=some start∧(d8 start b n).getLast?=some (start+(n:ℤ)*b)∧(d8 start b n).length=n+1∧(d8 start b n).IsChain (fun u v=>(u-v).natAbs=1)∧∀ z∈d8 start b n,∃ k:ℕ,k≤ n∧z=start+(k:ℤ)*b
|0=>by simp[d8]
|n+1=>by
    obtain⟨hh,hl,hlen,hch,cg⟩:=n6 (start+b) b hs n
    refine⟨rfl,?_,by simp[d8,hlen],?_,?_⟩
    · rw[d8,List.getLast?_cons,hl]
      simp only[Option.getD_some,Option.some.injEq]
      push_cast;ring
    · rw[d8]
      cases h:d8 (start+b) b n with
     |nil=>simp[h] at hh
     |cons a tl=>
         rw[h] at hh hch;simp only[List.head?_cons,Option.some.injEq] at hh;refine List.IsChain.cons_cons ?_ hch;rw[hh];omega
    · intro z hz
      simp only[d8,List.mem_cons] at hz;rcases hz with rfl|hz
      · exact⟨0,Nat.zero_le _,by simp⟩
      · obtain⟨k,hk,rfl⟩:=cg z hz
        exact⟨k+1,Nat.succ_le_succ hk,by push_cast;ring⟩
def eF(a b:ℤ):List ℤ:=d8 a (if a≤ b then 1 else -1) (b-a).natAbs
def n5:pL (∀(a b:ℤ),(eF a b).head?=some a∧(eF a b).getLast?=some b∧(eF a b).length=(b-a).natAbs+1∧(eF a b).IsChain (fun u v=>(u-v).natAbs=1)∧∀ z∈eF a b,min a b≤ z∧z≤ max a b):=⟨fun a b=>by
 have hs:(if a≤ b then (1:ℤ) else -1).natAbs=1:=by split_ifs<;>rfl
 rcases n6 a (if a≤ b then 1 else -1) hs (b-a).natAbs with
  ⟨hh,hl,hlen,hch,cg⟩
 refine⟨hh,?_,hlen,hch,?_⟩
 · rw[eF,hl];congr 1;by_cases h:a≤ b<;>[rw[if_pos h,g8,Int.ofNat_natAbs_of_nonneg (jP.mpr h),add_sub_cancel];rw[if_neg h,mul_neg_one,Int.ofNat_natAbs_of_nonpos (sub_nonpos.mpr (le_of_not_ge h)),neg_neg,add_sub_cancel]]
 · intro z hz;obtain⟨k,hk,rfl⟩:=cg z hz;by_cases h:a≤ b
   · rw[if_pos h,g8,min_eq_left h,max_eq_right h];have:=Int.ofNat_le.mpr hk;rw[Int.ofNat_natAbs_of_nonneg (jP.mpr h)] at this;exact⟨by omega,by omega⟩
   · have h':=(le_of_not_ge h);rw[if_neg h,mul_neg_one,min_eq_right h',max_eq_left h'];have:=Int.ofNat_le.mpr hk;rw[Int.ofNat_natAbs_of_nonpos (sub_nonpos.mpr h')] at this;exact⟨by omega,by omega⟩⟩
def d7(ae bA y:ℤ):List (ℤ×ℤ):=(eF ae bA).map (·,y)
def d6(x aD bx:ℤ):List (ℤ×ℤ):=(eF aD bx).map (x,·)
def cF(bF bE:List (ℤ×ℤ)):List (ℤ×ℤ):=bF ++ bE.tail
def jw:pL (∀(ae bA y:ℤ),(d7 ae bA y).head?=some (ae,y)∧(d7 ae bA y).getLast?=some (bA,y)∧(d7 ae bA y).length=(bA - ae).natAbs+1∧zv (d7 ae bA y)∧∀ p∈d7 ae bA y,min ae bA≤ p.1∧p.1≤ max ae bA∧p.2=y):=⟨fun ae bA _=>by
 obtain⟨hh,hl,hlen,hch,cg⟩:=n5.1 ae bA
 refine⟨by simp[d7,hh],by simp[d7,hl],by simp[d7,hlen],?_,?_⟩
 · simp only[zv,d7,List.isChain_map]
   exact hch.imp fun u v h=>by simp[h]
 · intro p hp
   obtain⟨z,hz,rfl⟩:=List.mem_map.mp hp;exact⟨(cg z hz).1,(cg z hz).2,rfl⟩⟩
def jv:pL (∀(x aD bx:ℤ),(d6 x aD bx).head?=some (x,aD)∧(d6 x aD bx).getLast?=some (x,bx)∧(d6 x aD bx).length=(bx - aD).natAbs+1∧zv (d6 x aD bx)∧∀ p∈d6 x aD bx,p.1=x∧min aD bx≤ p.2∧p.2≤ max aD bx):=⟨fun _ aD bx=>by
 obtain⟨hh,hl,hlen,hch,cg⟩:=n5.1 aD bx
 refine⟨by simp[d6,hh],by simp[d6,hl],by simp[d6,hlen],?_,?_⟩
 · simp only[zv,d6,List.isChain_map]
   exact hch.imp fun u v h=>by simp[h]
 · intro p hp
   obtain⟨z,hz,rfl⟩:=List.mem_map.mp hp;exact⟨rfl,(cg z hz).1,(cg z hz).2⟩⟩
def hP:pL (∀{bF bE:List (ℤ×ℤ)}{p m q:ℤ×ℤ},bF.head?=some p → bF.getLast?=some m → zv bF → bE.head?=some m → bE.getLast?=some q → zv bE → (cF bF bE).head?=some p∧(cF bF bE).getLast?=some q∧(cF bF bE).length=bF.length+bE.length-1∧zv (cF bF bE)∧∀ r∈cF bF bE,r∈bF∨r∈bE):=⟨fun {bF} {bE} {p} {m} {q} f h g e d c=>by
 cases bF with
|nil=>simp at f
|cons a8 rn =>
    cases bE with
   |nil=>simp at e
   |cons a9 gs =>
       simp only[List.head?_cons,Option.some.injEq] at f e
       subst f;subst e
       refine⟨rfl,?_,by simp[cF];omega,?_,?_⟩
       · cases gs with
        |nil=>
            simp only[List.getLast?_singleton,Option.some.injEq] at d
            subst d;simpa[cF] using h
        |cons ac aN =>
            rw[cF,List.tail_cons,List.getLast?_append_of_ne_nil _ (by simp)];simpa using d
       · simp only[zv,cF,List.tail_cons] at g c ⊢
         refine g.append c.tail fun x hx y hy=>?_
         rw[Option.mem_def,h,Option.some.injEq] at hx;subst hx
         cases gs with
        |nil=>simp at hy
        |cons ac aN =>
            simp only[List.head?_cons,Option.mem_def,Option.some.injEq] at hy
            subst hy;exact(List.isChain_cons_cons.mp c).1
       · intro r hr
         simp only[cF,List.tail_cons,List.mem_append] at hr;exact hr.imp_right (List.mem_cons_of_mem a9)⟩
def cs(c:Fin 7):ℤ×ℤ:=match c.val with
|0=>(2,-2)
|1=>(7,-2)
|2=>(11,2)
|3=>(12,3)
|4=>(13,2)
|5=>(17,-2)
|_=>(22,-2)
def fa(c:Fin 7):List (ℤ×ℤ):=cF (d6 12 (-8) (cs c).2) (d7 12 (cs c).1 (cs c).2)
def cv(g:ℕ)(a:Fin (4*7^g))(c:Fin 7):List (ℤ×ℤ):=(fa c).map (fun p=>z1 (zO 2 (zf g a)) p.1 p.2)
lemma pN(g:ℕ)(a:Fin (4*7^g)):(5*(zi g a).1+2,5*(zi g a).2+2)=z1 (zO 2 (zf g a)) 12 (-8):=by
 rw[fw];obtain⟨px,py,d⟩:=zf g a
 (rcases be d with rfl|rfl|rfl|rfl)<;>simp only[z1,zO,zn,zk,Prod.mk.injEq]<;>omega
def ll:pL (∀(m:ℕ)(e:ℤ×ℤ×Fin 4)(c:Fin 7)(u v:ℤ),z1 (zO m (zx e c)) u v=z1 (zO (m+1) e) (match c.val with|0=>u|1=>5^m+u|2=>2*5^m-1-v|3=>2*5^m+u|4=>3*5^m+v|5=>3*5^m+u|_=>4*5^m+u) (match c.val with|2=>u|3=>5^m+v|4=>5^m-1-u|_=>v)):=⟨fun m e c u v=>by
 obtain⟨x,y,d⟩:=e;set q:=(5:ℤ)^m
 have X (a b:ℤ):z1 (q*(5*x+a*(zn d).1+b*(zk d).1),q*(5*y+a*(zn d).2+b*(zk d).2),d) u v=z1 (5*q*x,5*q*y,d) (a*q+u) (b*q+v)∧z1 (q*(5*x+a*(zn d).1+b*(zk d).1),q*(5*y+a*(zn d).2+b*(zk d).2),dM d) u v=z1 (5*q*x,5*q*y,d) (a*q-1-v) (b*q+u)∧z1 (q*(5*x+a*(zn d).1+b*(zk d).1),q*(5*y+a*(zn d).2+b*(zk d).2),dL d) u v=z1 (5*q*x,5*q*y,d) (a*q+v) (b*q-1-u):=by
  (rcases be d with rfl|rfl|rfl|rfl)<;>simp only[z1,dM,dL,zn,zk,neg_zero,neg_neg,kh,kg,min_self,Prod.mk.injEq]<;>exact⟨⟨by ring,by ring⟩,⟨by ring,by ring⟩,⟨by ring,by ring⟩⟩
 have h5:(5:ℤ)^(m+1)=5*q:=by rw[gE];ring
 rcases bH c with rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>dsimp[zO,zx]<;>rw[h5]
 · simpa using (X 0 0).1
 · simpa using (X 1 0).1
 · simpa[dM] using (X 2 0).2.1
 · simpa using (X 2 1).1
 · simpa[dL] using (X 3 1).2.2
 · simpa using (X 3 0).1
 · simpa using (X 4 0).1⟩
lemma pM(g:ℕ)(a:Fin (4*7^g))(c:Fin 7):zi (g+1) (zd a c)=z1 (zO 2 (zf g a)) (cs c).1 (cs c).2:=by
 rw[fw,z6,ll.1];(rcases bH c with rfl|rfl|rfl|rfl|rfl|rfl|rfl)<;>rfl
lemma hX{k:ℕ}{a b:ℤ}{x:E2}
 (hx:x∈ze k a b):a=⌊(5:ℝ)^k*x 0⌋∧b=⌊(5:ℝ)^k*x 1⌋:=by
 have hp:(0:ℝ)<(5:ℝ)^k:=ao k;simp only[ze,vP,uG hp,uH hp,gG (x _)] at hx;exact⟨(Int.floor_eq_iff.mpr ⟨hx.1.le,hx.2.1⟩).symm,(Int.floor_eq_iff.mpr ⟨hx.2.2.1.le,hx.2.2.2⟩).symm⟩
lemma oq{S:Finset ℕ}(h:∀ a∈S,∀ b∈S,a≤ b+1):S.card≤2:=by
 rcases S.eq_empty_or_nonempty with rfl|bm
 · simp
 · let m:=S.min' bm
   have c:S⊆{m,m+1}:=fun a ha=>by
    have h1:m≤ a:=S.min'_le a ha;have h2:a≤ m+1:=h a ha m (S.min'_mem bm);simp only[fI,fS];omega
   exact(fL c).trans (Finset.card_le_two)
lemma ld{α:Type*}(s:Finset α)
 (P:α→Set E2)(x:E2)
 (d:DecidablePred (fun a=>x∈P a)):(∑ a∈s,(P a).indicator (fun _=>(1:ℝ)) x)=((@Finset.filter _ _ d s).card:ℝ):=by
 have h:∀ a,(P a).indicator (fun _=>(1:ℝ)) x=@ite _ (x∈P a) (d a) 1 0:=fun a=>by by_cases ha:x∈P a<;>[rw[y2 ha,if_pos ha];rw[y1 ha,if_neg ha]]
 simp_rw[h];simp[sum_boole]
def pT:pL (∃(e:(g:ℕ)→Fin (4*7^g)→Fin 7→ List (ℤ×ℤ)) (y:ℕ),(∀ g d c,(e g d c).head?=some (5*(zi g d).1+2,5*(zi g d).2+2)∧(e g d c).getLast?=some (zi (g+1) (zd d c))∧(e g d c).length≤17∧zv (e g d c)∧∀ p∈e g d c,closure (ze (g+2) p.1 p.2)⊆za)∧(∀(G:ℕ) (x:E2),(∑ g∈range G,∑ d:Fin (4*7^g),(ze (g+1) (zi g d).1 (zi g d).2).indicator
     (fun _=>(1:ℝ)) x)≤(y:ℝ))∧(∀(G:ℕ) (x:E2),(∑ g∈range G,∑ d:Fin (4*7^g),∑ c:Fin 7,∑ p∈(e g d c).toFinset,(ze (g+2) p.1 p.2).indicator (fun _=>(1:ℝ)) x)≤(y:ℝ))):=⟨by
 have o:∀ c:Fin 7,(fa c).head?=some (12,-8)∧(fa c).getLast?=some (cs c)∧(fa c).length≤17∧zv (fa c)∧∀ q∈fa c,(1≤ q.1∧q.1≤23∧-8≤ q.2∧q.2≤ -2)∨(11≤ q.1∧q.1≤13∧-8≤ q.2∧q.2≤3):=by
  intro c;obtain⟨v1,v2,v3,v4,v5⟩:=jv.1 12 (-8) (cs c).2;obtain⟨h1,h2,h3,h4,h5⟩:=jw.1 12 (cs c).1 (cs c).2;obtain⟨j1,j2,j3,j4,j5⟩:=hP.1 v1 v2 v4 h1 h2 h4
  refine⟨j1,j2,?_,j4,?_⟩
  · rw[fa,j3,v3,h3];rcases bH c with rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts[le_rfl,Nat.le_add_right 12 5,Nat.le_add_right 12 5,Nat.le_add_right 12 5,Nat.le_add_right 12 5,Nat.le_add_right 12 5,le_rfl]
  · have N:((cs c).2= -2∧2≤(cs c).1∧(cs c).1≤22)∨(11≤(cs c).1∧(cs c).1≤13∧2≤(cs c).2∧(cs c).2≤3):=by
     rcases bH c with rfl|rfl|rfl|rfl|rfl|rfl|rfl<;>dsimp only[cs]
     exacts[.inl ⟨rfl,le_rfl,wL (Int.natCast_nonneg 20)⟩,.inl ⟨rfl,wL (Int.natCast_nonneg 5),wL (Int.natCast_nonneg 15)⟩,.inr ⟨le_rfl,wL (Int.natCast_nonneg 2),le_rfl,wL uZ⟩,.inr ⟨wL uZ,wL uZ,wL uZ,le_rfl⟩,.inr ⟨wL (Int.natCast_nonneg 2),le_rfl,le_rfl,wL uZ⟩,.inl ⟨rfl,wL (Int.natCast_nonneg 15),wL (Int.natCast_nonneg 5)⟩,.inl ⟨rfl,wL (Int.natCast_nonneg 20),le_rfl⟩]
    intro q hq;rcases j5 q hq with hq|hq
    · have hv:=v5 q hq;omega
    · have hh:=h5 q hq;omega
 have f:∀(g:ℕ) (d:Fin (4*7^g)) (c:Fin 7) (p:ℤ×ℤ),p∈cv g d c→ cR (g+2) p.1 p.2⊆za:=by
  intro g d c p hp x hx;obtain⟨q,hq,rfl⟩:=List.mem_map.mp hp;rw[n8.1] at hx
  rcases (o c).2.2.2.2 q hq with ⟨cp,dQ,d3,dP⟩|⟨cp,dQ,d3,dP⟩
  · have qg:(1:ℝ)≤ q.1:=by exact_mod_cast cp
    have qf:(q.1:ℝ)≤23:=by exact_mod_cast dQ
    have qe:(-8:ℝ)≤ q.2:=by exact_mod_cast d3
    have qd:(q.2:ℝ)≤ -2:=by exact_mod_cast dP
    norm_num at hx
    exact yP.mpr ⟨g,fZ g d ⟨uX ((by norm_num:(0:ℝ)≤(1-1)/25).trans (v9 (u6 qg 1) (by norm_num))) hx.1,uY hx.2.1 ((v9 (bo qf 2) (by norm_num)).trans (by norm_num)),uX ((by norm_num:-(1:ℝ)≤(-8-1)/25).trans (v9 (u6 qe 1) (by norm_num))) hx.2.2.1,uY hx.2.2.2 ((v9 (bo qd 2) (by norm_num)).trans (by norm_num))⟩⟩
  · have qg:(11:ℝ)≤ q.1:=by exact_mod_cast cp
    have qf:(q.1:ℝ)≤13:=by exact_mod_cast dQ
    have qe:(-8:ℝ)≤ q.2:=by exact_mod_cast d3
    have qd:(q.2:ℝ)≤3:=by exact_mod_cast dP
    norm_num at hx
    rcases lt_or_ge (zA g (zf g d) x).2 0 with bb|fo
    · exact yP.mpr ⟨g,fZ g d ⟨uX ((by norm_num:(0:ℝ)≤(11-1)/25).trans (v9 (u6 qg 1) (by norm_num))) hx.1,uY hx.2.1 ((v9 (bo qf 2) (by norm_num)).trans (by norm_num)),uX ((by norm_num:-(1:ℝ)≤(-8-1)/25).trans (v9 (u6 qe 1) (by norm_num))) hx.2.2.1,bb⟩⟩
    · exact yP.mpr ⟨g+1,(cS g).symm▸.inr (yP.mpr ⟨d,(cQ.1 g d x).mpr ⟨uX (by norm_num:(2:ℝ)/5≤(11-1)/25) (uX (v9 (u6 qg 1) (by norm_num)) hx.1),uY hx.2.1 ((v9 (bo qf 2) (by norm_num)).trans (by norm_num)),fo,uY hx.2.2.2 ((v9 (bo qd 2) (by norm_num)).trans (by norm_num))⟩⟩)⟩
 refine⟨cv,112,?_,?_,?_⟩
 · intro g d c
   obtain⟨j1,j2,j3,j4,_⟩:=o c
   refine⟨?_,?_,by simpa[cv] using j3,?_,?_⟩
   · simp[cv,j1,pN]
   · simp[cv,j2,pM]
   · simp only[zv,cv,List.isChain_map]
     exact j4.imp fun a b h=>by rwa[ox.1]
   · intro p hp
     exact(ho.1 _ _ _).trans (f g d c p hp)
 · intro G x
   let activeRef (g:ℕ):Finset (Fin (4*7^g)):=@Finset.filter _ (fun d=>x∈ze (g+1) (zi g d).1 (zi g d).2)
     (Classical.decPred _) yUV
   have t:∀ g:ℕ,(∑ d:Fin (4*7^g),(ze (g+1) (zi g d).1 (zi g d).2).indicator
     (fun _=>(1:ℝ)) x)=((activeRef g).card:ℝ):=fun g=>ld yUV _ x (Classical.decPred _)
   have m:∀ g:ℕ,(activeRef g).card≤4:=by
    intro g;let q:ℤ×ℤ:=(⌊(5:ℝ)^(g+1)*x 0⌋/5,⌊(5:ℝ)^(g+1)*x 1⌋/5)
    refine(fL fun d hidx=>?_).trans (os g q)
    simp only[activeRef,fH,fU,true_and] at hidx ⊢;obtain⟨h0,h1⟩:=hX hidx;have k:=kG.1 1 (zf g d) 2 (-2);rw[←fw,h0,h1,pow_one] at k;simpa only[zC,q,show (2:ℤ)/5=0 from rfl,show (-2:ℤ)/5= -1 by omega] using k.symm
   have s:∀ aK an:ℕ,(activeRef aK).Nonempty→(activeRef an).Nonempty→ an≤ aK :=by
    intro aK an ⟨aS,hi₁⟩ ⟨ax,hi₂⟩
    by_contra bb
    have qb:aK+1≤ an :=by omega
    simp only[activeRef,fH,fU,true_and] at hi₁ hi₂;have qi:=hi₂;rw[fw,lf.1] at qi;simp only[pow_one] at qi;have qc:zK x (bv an ax)<1/(5:ℝ)^(aK+1):=by
     rw[bv,fc an (zf an ax),ej];have qa:(0:ℝ)<(5:ℝ)^an:=ao an;have u:(5:ℝ)^(aK+1)≤(5:ℝ)^an :=uM cV qb;have hm:max |(zA an (zf an ax) x).1-1/2| |(zA an (zf an ax) x).2-7/20| <1:=max_lt (abs_lt.mpr ⟨uX (by norm_num) (u7 qi.1 _),uY (u7 qi.2.1 _) (by norm_num)⟩) (abs_lt.mpr ⟨uX (by norm_num) (u7 qi.2.2.1 _),uY (u7 qi.2.2.2 _) (by norm_num)⟩);calc
      max |(zA an (zf an ax) x).1-1/2|
       |(zA an (zf an ax) x).2-7/20| /(5:ℝ)^an
      <1/(5:ℝ)^an :=gC hm qa
      _≤1/(5:ℝ)^(aK+1):=one_div_le_one_div_of_le (ao _) u
    exact lV an ax
     (n7 aK aS (n9.1 hi₁ qc))
   simp_rw[t];let S:=(range G).filter (fun g=>(activeRef g).Nonempty)
   have n:∑ g∈range G,((activeRef g).card:ℝ)=∑ g∈S,((activeRef g).card:ℝ):=by
    symm
    refine ySB (yFS _ _) fun g hg hng=>?_
    simp only[S,fH,hg,true_and,Finset.not_nonempty_iff_eq_empty] at hng;simp[hng]
   have j:S.card≤2:=oq fun a ha b hb=>by
    simp only[S,fH] at ha hb;exact(s b a hb.2 ha.2).trans (Nat.le_succ b)
   rw[n];calc
    ∑ g∈S,((activeRef g).card:ℝ)
    ≤∑ _g∈S,(4:ℝ):=wS fun g _=>by exact_mod_cast m g
    _=(S.card:ℝ)*4:=by simp
    _≤112:=by
     exact(yN (by exact_mod_cast j:(S.card:ℝ)≤2) cd.le).trans (by norm_num)
 · intro G x
   have w:∀(g:ℕ) (d:Fin (4*7^g)) (c:Fin 7),(∑ p∈(cv g d c).toFinset,(ze (g+2) p.1 p.2).indicator (fun _=>(1:ℝ)) x)≤1:=by
    intro g d c;let q0:ℤ×ℤ:=(⌊(5:ℝ)^(g+2)*x 0⌋,⌊(5:ℝ)^(g+2)*x 1⌋)
    let F:=@Finset.filter _ (fun p:ℤ×ℤ=>x∈ze (g+2) p.1 p.2)
     (Classical.decPred _) (cv g d c).toFinset
    have qn:(∑ p∈(cv g d c).toFinset,(ze (g+2) p.1 p.2).indicator (fun _=>(1:ℝ)) x)=(F.card:ℝ):=ld _ _ x (Classical.decPred _);have l:F⊆{q0}:=fun p hp=>by
     simp only[F,fH] at hp;obtain⟨h0,h1⟩:=hX hp.2;exact fS.mpr (Prod.ext h0 h1)
    rw[qn];exact_mod_cast (fL l).trans (by simp)
   let f9 (g:ℕ):Finset (Fin (4*7^g)):=@Finset.filter _ (fun d=>∃ c:Fin 7,∃ p∈cv g d c,x∈ze (g+2) p.1 p.2)
     (Classical.decPred _) yUV
   have t:∀ g:ℕ,(∑ d:Fin (4*7^g),∑ c:Fin 7,∑ p∈(cv g d c).toFinset,(ze (g+2) p.1 p.2).indicator (fun _=>(1:ℝ)) x)≤((f9 g).card:ℝ)*7:=by
    intro g
    have l:(∑ d:Fin (4*7^g),∑ c:Fin 7,∑ p∈(cv g d c).toFinset,(ze (g+2) p.1 p.2).indicator (fun _=>(1:ℝ)) x)=∑ d∈f9 g,∑ c:Fin 7,∑ p∈(cv g d c).toFinset,(ze (g+2) p.1 p.2).indicator (fun _=>(1:ℝ)) x:=by
     symm
     refine ySB (ySU _) fun d _ hn=>?_
     simp only[f9,fH,fU,true_and,not_exists,not_and] at hn;refine vZ fun c _=>vZ fun p hp=>?_
     exact y1 (hn c p (List.mem_toFinset.mp hp)) _
    rw[l];calc
     ∑ d∈f9 g,∑ c:Fin 7,∑ p∈(cv g d c).toFinset,(ze (g+2) p.1 p.2).indicator (fun _=>(1:ℝ)) x
     ≤∑ _idx∈f9 g,(7:ℝ):=wS fun d _=>by
       calc
        ∑ c:Fin 7,∑ p∈(cv g d c).toFinset,(ze (g+2) p.1 p.2).indicator (fun _=>(1:ℝ)) x
        ≤∑ _c:Fin 7,(1:ℝ):=wS fun c _=>w g d c
        _=7:=by simp
     _=((f9 g).card:ℝ)*7:=by simp
   have m:∀ g:ℕ,(f9 g).card≤8:=by
    intro g;let q:ℤ×ℤ:=(⌊(5:ℝ)^(g+2)*x 0⌋/25,⌊(5:ℝ)^(g+2)*x 1⌋/25)
    have l:f9 g⊆yUV.filter (fun d:Fin (4*7^g)=>zC g d=q) ∪
     yUV.filter (fun d:Fin (4*7^g)=>dD g d=q):=by
     rw[fF];intro d hidx;simp only[f9,fV,fH,fU,true_and] at hidx ⊢;obtain⟨c,p,hp,hx⟩:=hidx;obtain⟨r,hr,rfl⟩:=List.mem_map.mp hp;obtain⟨h0,h1⟩:=hX hx;have k:=kG.1 2 (zf g d) r.1 r.2;rw[h0,h1,show (5:ℤ)^2=25 by norm_num] at k;have v:1≤ r.1∧r.1≤23∧-8≤ r.2∧r.2≤3:=by rcases (o c).2.2.2.2 r hr with h|h<;>omega
     have qh:r.1/25=0:=by omega
     rcases lt_or_ge r.2 0 with hneg|hnn
     · have z:r.2/25= -1:=by omega
       left;simpa only[zC,q,qh,z] using k.symm
     · have z:r.2/25=0:=by omega
       right;simpa only[dD,q,qh,z] using k.symm
    exact(fL l).trans ((Finset.card_union_le _ _).trans
     (Nat.add_le_add (os g q) (rL g q)))
   have s:∀ aK an:ℕ,(f9 aK).Nonempty→(f9 an).Nonempty→ an≤ aK+1:=by
    intro aK an ⟨aS,hi₁⟩ ⟨ax,hi₂⟩
    by_contra bb
    have qb:aK+2≤ an :=by omega
    simp only[f9,fH,fU,true_and] at hi₁ hi₂;obtain⟨ak,aA,hp₁,hx₁⟩:=hi₁;obtain⟨ah,aQ,hp₂,hx₂⟩:=hi₂;obtain⟨r,hr,rfl⟩:=List.mem_map.mp hp₂;have v:1≤ r.1∧r.1≤23∧-8≤ r.2∧r.2≤3:=by rcases (o ah).2.2.2.2 r hr with h|h<;>omega
    rw[lf.1] at hx₂;have qm:(1:ℝ)≤ r.1:=by exact_mod_cast v.1
    have ql:(r.1:ℝ)≤23:=by exact_mod_cast v.2.1
    have qk:(-8:ℝ)≤ r.2:=by exact_mod_cast v.2.2.1
    have qj:(r.2:ℝ)≤3:=by exact_mod_cast v.2.2.2
    norm_num at hx₂
    have qc:zK x (bv an ax)<1/(5:ℝ)^(aK+2):=by
     rw[bv,fc an (zf an ax),ej];have qa:(0:ℝ)<(5:ℝ)^an:=ao an;have u:(5:ℝ)^(aK+2)≤(5:ℝ)^an :=uM cV qb;have hm:max |(zA an (zf an ax) x).1-1/2| |(zA an (zf an ax) x).2-7/20| <1:=max_lt (abs_lt.mpr ⟨uX (by norm_num:-(1:ℝ)≤1/25-1/2) (u7 (uX (v9 qm (by norm_num)) hx₂.1) _),uY (u7 (uY hx₂.2.1 (v9 (bo ql 1) (by norm_num))) _) (by norm_num)⟩) (abs_lt.mpr ⟨uX (by norm_num:-(1:ℝ)≤-8/25-7/20) (u7 (uX (v9 qk (by norm_num)) hx₂.2.2.1) _),uY (u7 (uY hx₂.2.2.2 (v9 (bo qj 1) (by norm_num))) _) (by norm_num)⟩);calc
      max |(zA an (zf an ax) x).1-1/2|
       |(zA an (zf an ax) x).2-7/20| /(5:ℝ)^an
      <1/(5:ℝ)^an :=gC hm qa
      _≤1/(5:ℝ)^(aK+2):=one_div_le_one_div_of_le (ao _) u
    exact lV an ax
     (f aK aS ak aA hp₁ (n9.1 hx₁ qc))
   let S:=(range G).filter (fun g=>(f9 g).Nonempty);have j:S.card≤2:=oq fun a ha b hb=>by
    simp only[S,fH] at ha hb;exact s b a hb.2 ha.2
   calc
    ∑ g∈range G,∑ d:Fin (4*7^g),∑ c:Fin 7,∑ p∈(cv g d c).toFinset,(ze (g+2) p.1 p.2).indicator (fun _=>(1:ℝ)) x
    ≤∑ g∈range G,((f9 g).card:ℝ)*7:=wS fun g _=>t g
    _=∑ g∈S,((f9 g).card:ℝ)*7:=by
     symm
     refine ySB (yFS _ _) fun g hg hng=>?_
     simp only[S,fH,hg,true_and,Finset.not_nonempty_iff_eq_empty] at hng;simp[hng]
    _≤∑ _g∈S,(56:ℝ):=wS fun g _=>by
     exact(yN (by exact_mod_cast m g:((f9 g).card:ℝ)≤8) (by norm_num)).trans (by norm_num)
    _=(S.card:ℝ)*56:=by simp
    _≤112:=by
     exact(yN (by exact_mod_cast j:(S.card:ℝ)≤2) (by norm_num)).trans (by norm_num)⟩
def l6(a:ℤ):Finset ℤ:={5*a,5*a+1,5*a+2,5*a+3,5*a+4}
def n4(p:ℤ×ℤ):Finset (ℤ×ℤ):=l6 p.1×ˢl6 p.2
def zI:ℕ→ Finset (ℤ×ℤ)
|0=>{(0,0)}
|k+1=>(zI k).biUnion n4 ∪
    yUV.image (fun i:Fin (4*7^k)=>cq k i)
lemma en(k:ℕ)(q:ℤ×ℤ):q∈zI (k+1)↔(q.1/5,q.2/5)∈zI k∨∃ i:Fin (4*7^k),q=cq k i:=by
 have c:∀ a z:ℤ,z∈l6 a↔ z/5=a:=fun a z=>by
  simp only[l6,fI,fS];omega
 simp only[zI,fV,fW,n4,fQ,c,fG,fU,true_and];exact or_congr ⟨fun ⟨⟨a,b⟩,hab,h1,h2⟩=>h1.symm▸h2.symm▸hab,fun h=>⟨(q.1/5,q.2/5),h,rfl,rfl⟩⟩ (exists_congr fun _=>eq_comm)
def d5:pL (∀{k:ℕ}{q:ℤ×ℤ},q∈zI (k+1) → ¬(q.1 % 5=2∧(q.2 % 5=0∨q.2 % 5=4)) → ¬(q.2 % 5=2∧(q.1 % 5=0∨q.1 % 5=4)) → (q.1/5,q.2/5)∈zI k):=⟨fun {k} {q} hq h1 h2=>by
 rcases (en k q).mp hq with h|⟨i,rfl⟩
 · exact h
 · exfalso
   simp only[cq] at h1 h2;rcases he:zf k i with ⟨px,py,d⟩
   rw[he] at h1 h2
   (rcases be d with rfl|rfl|rfl|rfl)<;>simp only[z1,zO,pow_one,zn,zk] at h1 h2<;>omega⟩
lemma eD{k:ℕ}{q:ℤ×ℤ}(h:(q.1/5,q.2/5)∈zI k):q∈zI (k+1):=(en k q).mpr (.inl h)
lemma lc(k:ℕ)(i:Fin (4*7^k)):cq k i∈zI (k+1):=(en k _).mpr (.inr ⟨i,rfl⟩)
def oE:pL (∀(k:ℕ)(a b:ℤ),ze (k+1) a b⊆ze k (a/5) (b/5)):=⟨fun k a b=>by
 intro x ⟨h1,h2,h3,h4⟩
 have d:(0:ℝ)<(5:ℝ)^k:=ao k;have c:(0:ℝ)<(5:ℝ)^(k+1):=ao (k+1);rw[uG c] at h1 h3;rw[uH c] at h2 h4;have h:(5:ℝ)*((a/5:ℤ):ℝ)≤ a:=by exact_mod_cast (by omega:5*(a/5)≤ a)
 have g:(a:ℝ)+1≤5*((a/5:ℤ)+1):=by exact_mod_cast (by omega:a+1≤5*(a/5+1))
 have f:(5:ℝ)*((b/5:ℤ):ℝ)≤ b:=by exact_mod_cast (by omega:5*(b/5)≤ b)
 have e:(b:ℝ)+1≤5*((b/5:ℤ)+1):=by exact_mod_cast (by omega:b+1≤5*(b/5+1))
 have A{u v w:ℝ}(p:5*v≤ u)(q:u< w*((5:ℝ)^k*5)):v< w*(5:ℝ)^k:=eQ (uX p (uY q (k1 (by ring))));have B{u v w:ℝ}(p:w*((5:ℝ)^k*5)< u+1)(q:u+1≤5*(v+1)):w*(5:ℝ)^k< v+1:=eQ (uX (k1 (by ring)) (uY p q));simp only[ze,vP,uG d,uH d];rw[gE] at h1 h2 h3 h4;exact⟨A h h1,B h2 g,A f h3,B h4 e⟩⟩
lemma oG:∀ k:ℕ,(∀ a b:ℤ,(a,b)∈zI k→ ze k a b⊆zo k)∧(∀ c d:ℤ,(c-1,d)∈zI k→(c,d)∈zI k→∀ s:ℝ,0< s→ s<1→ zu ((c:ℝ)/(5:ℝ)^k) (((d:ℝ)+s)/(5:ℝ)^k)∈zo k)∧(∀ c d:ℤ,(c,d-1)∈zI k→(c,d)∈zI k→∀ s:ℝ,0< s→ s<1→ zu (((c:ℝ)+s)/(5:ℝ)^k) ((d:ℝ)/(5:ℝ)^k)∈zo k)∧(∀ c d:ℤ,(c-1,d-1)∈zI k→(c,d-1)∈zI k→(c-1,d)∈zI k→(c,d)∈zI k→ zu ((c:ℝ)/(5:ℝ)^k) ((d:ℝ)/(5:ℝ)^k)∈zo k)
|0=>by
    refine⟨?_,?_,?_,?_⟩
    · intro a b hab
      simp only[zI,fS,Prod.mk.injEq] at hab;rw[hab.1,hab.2];exact fun _ h=>.inl h
    · intro c d h1 h2;simp only[zI,fS,Prod.mk.injEq] at h1 h2;exact absurd (h2.1▸h1.1) nofun
    · intro c d h1 h2;simp only[zI,fS,Prod.mk.injEq] at h1 h2;exact absurd (h2.2▸h1.2) nofun
    · intro c d h1 h2;simp only[zI,fS,Prod.mk.injEq] at h1 h2;exact absurd (h2.1▸h1.1) nofun
|k+1=>by
    obtain⟨hcell,hvface,hhface,hcorn⟩:=oG k
    have m:(0:ℝ)<(5:ℝ)^k:=ao k;have e:∀ z:ℝ,z/(5:ℝ)^(k+1)=(z/5)/(5:ℝ)^k:=fun z=>by
     rw[gE,div_div,gG]
    have D (c:ℤ):(5:ℝ)*((c/5:ℤ):ℝ)≤ c∧(c:ℝ)+1≤5*((c/5:ℤ)+1)∧(0:ℝ)≤(c%5:ℤ)∧((c%5:ℤ):ℝ)≤4∧(c:ℝ)=5*((c/5:ℤ):ℝ)+((c%5:ℤ):ℝ)∧(c%5=0→(c:ℝ)=5*((c/5:ℤ):ℝ)∧(c-1)/5=c/5-1)∧(c%5≠0→(5:ℝ)*((c/5:ℤ):ℝ)< c∧(c:ℝ)<5*((c/5:ℤ)+1)∧(0:ℝ)<(c%5:ℤ)∧((c%5:ℤ):ℝ)<5):=by
     have q:0≤ c%5∧c%5≤4∧(c%5=0→(c-1)/5=c/5-1)∧(c%5≠0→0< c%5):=by omega
     have r0:(0:ℝ)≤(c%5:ℤ):=Int.cast_nonneg_iff.mpr q.1;have r4:((c%5:ℤ):ℝ)≤4:=by exact_mod_cast q.2.1
     have re:(c:ℝ)=5*((c/5:ℤ):ℝ)+((c%5:ℤ):ℝ):=by exact_mod_cast (gI c 5).symm
     have c1:(5:ℝ)*((c/5:ℤ):ℝ)≤ c:=re▸u8 r0;have c2:(c:ℝ)+1≤5*(((c/5:ℤ):ℝ)+1):=by{rw[re,mul_add,g8,g9];exact bB (gF (bo r4 1) (by norm_num)) _}
     refine⟨c1,c2,r0,r4,re,fun h=>⟨by rw[re,h,gJ,v7],q.2.2.1 h⟩,fun h=>?_⟩
     have rp:(0:ℝ)<(c%5:ℤ):=Int.cast_pos.mpr (q.2.2.2 h);exact⟨re▸k2 _ rp,uY (lt_add_one (c:ℝ)) c2,rp,uX r4 (by norm_num)⟩
    have M13{x:ℤ}(h:x%5=1∨x%5=3):x%5≠2∧¬(x%5=0∨x%5=4):=h.elim (fun e=>⟨fun q=>(nomatch e.symm.trans q),fun q=>q.elim (fun r=>nomatch e.symm.trans r) (fun r=>nomatch e.symm.trans r)⟩) (fun e=>⟨fun q=>(nomatch e.symm.trans q),fun q=>q.elim (fun r=>nomatch e.symm.trans r) (fun r=>nomatch e.symm.trans r)⟩);have GP(x:ℤ)(hx:x%5≠0):(x%5=1∨x%5=3)∨(x/5=(x-1)/5∧((x-1)%5=1∨(x-1)%5=3)):=by omega
    have G (c d:ℤ)(hc:c%5≠0)(h1:(c-1,d)∈zI (k+1))(h2:(c,d)∈zI (k+1)):(c/5,d/5)∈zI k:=(GP c hc).elim (fun h=>d5.1 h2 (fun q=>(M13 h).1 q.1) (fun q=>(M13 h).2 q.2)) (fun ⟨e1,h⟩=>e1.symm▸d5.1 h1 (fun q=>(M13 h).1 q.1) (fun q=>(M13 h).2 q.2));have G2 (c d:ℤ)(hd:d%5≠0)(h1:(c,d-1)∈zI (k+1))(h2:(c,d)∈zI (k+1)):(c/5,d/5)∈zI k:=(GP d hd).elim (fun h=>d5.1 h2 (fun q=>(M13 h).2 q.2) (fun q=>(M13 h).1 q.1)) (fun ⟨e1,h⟩=>e1.symm▸d5.1 h1 (fun q=>(M13 h).2 q.2) (fun q=>(M13 h).1 q.1));have ZD(dir:Fin 4)(px py:ℤ):z1 (zO 1 (px,py,dir)) 2 0=match dir.val with|0=>(5*px+2,5*py+ -1)|1=>(5*px+0,5*py+2)|2=>(5*px+ -3,5*py+0)|_=>(5*px+ -1,5*py+ -3):=by rcases be dir with rfl|rfl|rfl|rfl<;>simp only[z1,zO,pow_one,zn,zk,Prod.mk.injEq]<;>omega
    have M5{u a v b:ℤ}(q:5*u+a=5*v+b)(h:a%5≠b%5):False:=h (by have:=gW (·%5) q;rwa[Int.mul_add_emod_self_left,Int.mul_add_emod_self_left] at this);have E5{u v a:ℤ}(q:5*u+a=5*v+a):u=v:=Int.eq_of_mul_eq_mul_left (by norm_num) (add_right_cancel q);have CL{c d:ℤ}{x y:ℝ}(a:(5:ℝ)*c< x)(b:x<5*((c:ℝ)+1))(u:(5:ℝ)*d< y)(v:y<5*((d:ℝ)+1)):zu (x/(5:ℝ)^(k+1)) (y/(5:ℝ)^(k+1))∈ze k c d:=by have F{p q:ℝ}(h:5*p< q):p< q/5:=(uH aB).mpr (gG p 5▸h);have H{p q:ℝ}(h:q<5*p):q/5< p:=(uG aB).mpr (gG p 5▸h);simp only[ze,vP,zY,zW,e,div_lt_div_iff_of_pos_right m];exact⟨F a,H b,F u,H v⟩
    have R5{r s:ℝ}(a:0≤ r)(b:r≤4)(u:0< s)(v:s<1):0<(r+s)/5∧(r+s)/5<1:=⟨div_pos (add_pos_of_nonneg_of_pos a u) aB,(div_lt_one aB).mpr (uY (jY b v) (by norm_num))⟩
    refine⟨?_,?_,?_,?_⟩
    · intro a b hab
      rcases (en k (a,b)).mp hab with h|⟨i,hi⟩
      · exact(oE.1 k a b).trans
         ((hcell _ _ h).trans (eo (Nat.le_succ k)))
      · have ha:a=(cq k i).1:=(Prod.mk.inj hi).1
        have hb:b=(cq k i).2:=(Prod.mk.inj hi).2;rw[ha,hb,←na,cS];exact fun x hx=>.inr (yP.mpr ⟨i,(cQ.1 k i x).mpr ⟨hx.1,hx.2.1,hx.2.2.1.le,hx.2.2.2⟩⟩)
    · intro c d hL hR s cG bN
      by_cases hc:c % 5=0
      · set I:=c/5
        have w:c=5*I:=by omega
        by_cases qe:(I,d/5)∈zI k
        · by_cases qh:(I-1,d/5)∈zI k
          · obtain⟨_,_,p,o,hd,_,_⟩:=D d;refine eo (Nat.le_succ k) ?_
            convert hvface I (d/5) qh qe (((d%5:ℤ)+s)/5) (R5 p o cG bN).1 (R5 p o cG bN).2 using 1
            exact dC (by simp only[zY,e,(D c).2.2.2.2.2.1 hc];ring) (by simp only[zW,e,hd];ring)
          · have qf:((c-1)/5,d/5)∉zI k:=by
             rwa[show (c-1)/5=I-1 by omega]
            rcases (en k (c-1,d)).mp hL with h|⟨i,hi⟩
            · exact absurd h qf
            · rw[cS];right;refine yP.mpr ⟨i,?_⟩
              rw[cQ.1];rcases he:zf k i with ⟨px,py,dir⟩
              simp only[cq,he] at hi;have n:(5:ℝ)^k≠0:=m.ne';rw[ZD,w,jU] at hi;rcases be dir with rfl|rfl|rfl|rfl<;>dsimp only at hi
              · exact(M5 (Prod.mk.inj hi).1 nofun).elim
              · exact(M5 (Prod.mk.inj hi).1 nofun).elim
              · exact(M5 (Prod.mk.inj hi).1 nofun).elim
              · have r:=E5 (Prod.mk.inj hi).1;have j:d=5*py-3:=(Prod.mk.inj hi).2.trans (jU (5*py) 3).symm
                have S1:(2:ℝ)/5<(3-s)/5:=gC (by simpa only[show (3:ℝ)-1=2 by norm_num] using sub_lt_sub_left bN 3) aB;have S2:(3-s)/5<3/5:=gC (sub_lt_self 3 cG) aB;simp only[zA,zn,zk,zY,zW,e,w,r,j,mul_div_cancel₀ _ n];push_cast;exact⟨by convert S1 using 1;ring,by convert S2 using 1;ring,k1 (by ring),by ring_nf;norm_num⟩
        · rcases (en k (c,d)).mp hR with h|⟨i,hi⟩
          · exact absurd h qe
          · rw[cS];right;refine yP.mpr ⟨i,?_⟩
            rw[cQ.1];rcases he:zf k i with ⟨px,py,dir⟩
            simp only[cq,he] at hi;have n:(5:ℝ)^k≠0:=m.ne';rw[ZD,w,show 5*I=5*I+0 from (v7 _).symm] at hi;rcases be dir with rfl|rfl|rfl|rfl<;>dsimp only at hi
            · exact(M5 (Prod.mk.inj hi).1 nofun).elim
            · have r:=E5 (Prod.mk.inj hi).1;have j:d=5*py+2:=(Prod.mk.inj hi).2
              have S1:(2:ℝ)/5<(2+s)/5:=gC (k2 2 cG) aB;have S2:(2+s)/5<3/5:=gC (uY (dd bN 2) (by norm_num)) aB;simp only[zA,zn,zk,zY,zW,e,w,r,j,mul_div_cancel₀ _ n];push_cast;exact⟨by convert S1 using 1;ring,by convert S2 using 1;ring,k1 (by ring),by ring_nf;norm_num⟩
            · exact(M5 (Prod.mk.inj hi).1 nofun).elim
            · exact(M5 (Prod.mk.inj hi).1 nofun).elim
      · obtain⟨qc,qb,_,_⟩:=(D c).2.2.2.2.2.2 hc;obtain⟨qa,y,_⟩:=D d
        refine eo (Nat.le_succ k) (hcell _ _ (G c d hc hL hR) ?_)
        exact CL qc qb (lt_add_of_le_of_pos qa cG) ((add_lt_add_right bN _).trans_le y)
    · intro c d hB hT s cG bN
      by_cases hd:d % 5=0
      · set J:=d/5
        have t:d=5*J:=by omega
        by_cases qd:(c/5,J)∈zI k
        · by_cases qg:(c/5,J-1)∈zI k
          · obtain⟨_,_,p,o,hc,_,_⟩:=D c;refine eo (Nat.le_succ k) ?_
            convert hhface (c/5) J qg qd (((c%5:ℤ)+s)/5) (R5 p o cG bN).1 (R5 p o cG bN).2 using 1
            exact dC (by simp only[zY,e,hc];ring) (by simp only[zW,e,(D d).2.2.2.2.2.1 hd];ring)
          · have qi:(c/5,(d-1)/5)∉zI k:=by
             rwa[show (d-1)/5=J-1 by omega]
            rcases (en k (c,d-1)).mp hB with h|⟨i,hi⟩
            · exact absurd h qi
            · rw[cS];right;refine yP.mpr ⟨i,?_⟩
              rw[cQ.1];rcases he:zf k i with ⟨px,py,dir⟩
              simp only[cq,he] at hi;have n:(5:ℝ)^k≠0:=m.ne';rw[ZD,t,jU] at hi;rcases be dir with rfl|rfl|rfl|rfl<;>dsimp only at hi
              · have q:=E5 (Prod.mk.inj hi).2;have l:c=5*px+2:=(Prod.mk.inj hi).1
                have S1:(2:ℝ)/5<(2+s)/5:=gC (k2 2 cG) aB;have S2:(2+s)/5<3/5:=gC (uY (dd bN 2) (by norm_num)) aB;simp only[zA,zn,zk,zY,zW,e,t,q,l,mul_div_cancel₀ _ n];push_cast;exact⟨by convert S1 using 1;ring,by convert S2 using 1;ring,k1 (by ring),by ring_nf;norm_num⟩
              · exact(M5 (Prod.mk.inj hi).2 nofun).elim
              · exact(M5 (Prod.mk.inj hi).2 nofun).elim
              · exact(M5 (Prod.mk.inj hi).2 nofun).elim
        · rcases (en k (c,d)).mp hT with h|⟨i,hi⟩
          · exact absurd h qd
          · rw[cS];right;refine yP.mpr ⟨i,?_⟩
            rw[cQ.1];rcases he:zf k i with ⟨px,py,dir⟩
            simp only[cq,he] at hi;have n:(5:ℝ)^k≠0:=m.ne';rw[ZD,t,show 5*J=5*J+0 from (v7 _).symm] at hi;rcases be dir with rfl|rfl|rfl|rfl<;>dsimp only at hi
            · exact(M5 (Prod.mk.inj hi).2 nofun).elim
            · exact(M5 (Prod.mk.inj hi).2 nofun).elim
            · have q:=E5 (Prod.mk.inj hi).2;have l:c=5*px-3:=(Prod.mk.inj hi).1.trans (jU (5*px) 3).symm
              have S1:(2:ℝ)/5<(3-s)/5:=gC (by simpa only[show (3:ℝ)-1=2 by norm_num] using sub_lt_sub_left bN 3) aB;have S2:(3-s)/5<3/5:=gC (sub_lt_self 3 cG) aB;simp only[zA,zn,zk,zY,zW,e,t,q,l,mul_div_cancel₀ _ n];push_cast;exact⟨by convert S1 using 1;ring,by convert S2 using 1;ring,k1 (by ring),by ring_nf;norm_num⟩
            · exact(M5 (Prod.mk.inj hi).2 nofun).elim
      · obtain⟨qa,y,_,_⟩:=(D d).2.2.2.2.2.2 hd;obtain⟨qc,qb,_⟩:=D c
        refine eo (Nat.le_succ k) (hcell _ _ (G2 c d hd hB hT) ?_)
        exact CL (lt_add_of_le_of_pos qc cG) ((add_lt_add_right bN _).trans_le qb) qa y
    · intro c d ml mg kM kL
      refine eo (Nat.le_succ k) ?_
      by_cases hc:c%5=0
      · obtain⟨l,hI⟩:=(D c).2.2.2.2.2.1 hc
        by_cases hd:d%5=0
        · obtain⟨j,hJ⟩:=(D d).2.2.2.2.2.1 hd
          have N (x:ℤ)(h:x%5=0):(x-1)%5≠2∧x%5≠2:=by omega
          convert hcorn (c/5) (d/5) (hI▸hJ▸d5.1 ml (fun h=>(N c hc).1 h.1) (fun h=>(N d hd).1 h.1)) (hJ▸d5.1 mg (fun h=>(N c hc).2 h.1) (fun h=>(N d hd).1 h.1)) (hI▸d5.1 kM (fun h=>(N c hc).1 h.1) (fun h=>(N d hd).2 h.1)) (d5.1 kL (fun h=>(N c hc).2 h.1) (fun h=>(N d hd).2 h.1)) using 1
          exact dC (by simp only[zY,e,l];ring) (by simp only[zW,e,j];ring)
        · obtain⟨_,_,p,o⟩:=(D d).2.2.2.2.2.2 hd;have j:=(D d).2.2.2.2.1
          convert hvface (c/5) (d/5) (hI▸G2 (c-1) d hd ml kM) (G2 c d hd mg kL) (((d%5:ℤ):ℝ)/5) (div_pos p aB) ((div_lt_one aB).mpr o) using 1
          exact dC (by simp only[zY,e,l];ring) (by simp only[zW,e,j];ring)
      · by_cases hd:d%5=0
        · obtain⟨j,hJ⟩:=(D d).2.2.2.2.2.1 hd;obtain⟨_,_,p,o⟩:=(D c).2.2.2.2.2.2 hc;have l:=(D c).2.2.2.2.1
          convert hhface (c/5) (d/5) (hJ▸G c (d-1) hc ml mg) (G c d hc kM kL) (((c%5:ℤ):ℝ)/5) (div_pos p aB) ((div_lt_one aB).mpr o) using 1
          exact dC (by simp only[zY,e,l];ring) (by simp only[zW,e,j];ring)
        · obtain⟨qc,qb,_,_⟩:=(D c).2.2.2.2.2.2 hc;obtain⟨qa,y,_,_⟩:=(D d).2.2.2.2.2.2 hd
          refine hcell _ _ (G c d hc kM kL) ?_
          exact CL qc qb qa y
lemma oF:∀(k:ℕ) (a b:ℤ),(ze k a b∩zo k).Nonempty→(a,b)∈zI k
|0,a,b,⟨x,hxa,dm⟩=>by
    have h0:zo 0=ze 0 0 0:=by simp[zo]
    rw[h0] at dm;simp only[ze,vP,pow_zero,div_one,gJ,gZ] at hxa dm;have ha:a=0:=by{have r1:a<1:=by{exact_mod_cast hxa.1.trans dm.2.1};have r2:0< a+1:=by{exact_mod_cast dm.1.trans hxa.2.1};omega}
    have hb:b=0:=by{have r1:b<1:=by{exact_mod_cast hxa.2.2.1.trans dm.2.2.2};have r2:0< b+1:=by{exact_mod_cast dm.2.2.1.trans hxa.2.2.2};omega}
    simp[zI,ha,hb]
|k+1,a,b,⟨x,hxa,bW⟩=>by
    rw[cS] at bW;rcases bW with hxk|hxt
    · exact eD
       (oF k (a/5) (b/5) ⟨x,oE.1 k a b hxa,hxk⟩)
    · obtain⟨i,hi⟩:=yP.mp hxt
      rw[cQ.1] at hi;have c:∀ m:ℤ,(5:ℝ)^k*x 0≠m∧(5:ℝ)^k*x 1≠m:=by
       intro m
       have hp:(0:ℝ)<(5:ℝ)^(k+1):=ao (k+1);have j:=(uG hp).mp hxa.1;have g:=(uH hp).mp hxa.2.1;have f:=(uG hp).mp hxa.2.2.1;have e:=(uH hp).mp hxa.2.2.2;rw[gE] at j g f e
       refine⟨fun h=>?_,fun h=>?_⟩
       · have r1:a<5*m:=by{exact_mod_cast (show (a:ℝ)<5*(m:ℝ) by rw[←gY,gG (x 0),h,gG] at j;exact j)};have r2:5*m< a+1:=by{exact_mod_cast (show 5*(m:ℝ)<(a:ℝ)+1 by rw[←gY,gG (x 0),h,gG] at g;exact g)};omega
       · have r1:b<5*m:=by{exact_mod_cast (show (b:ℝ)<5*(m:ℝ) by rw[←gY,gG (x 1),h,gG] at f;exact f)};have r2:5*m< b+1:=by{exact_mod_cast (show 5*(m:ℝ)<(b:ℝ)+1 by rw[←gY,gG (x 1),h,gG] at e;exact e)};omega
      have hu:0<(zA k (zf k i) x).2:=by
       rcases eq_or_lt_of_le hi.2.2.1 with h0|hpos
       · exfalso
         rcases he:zf k i with ⟨px,py,d⟩
         rw[he] at h0
         (rcases be d with rfl|rfl|rfl|rfl)<;>simp only[zA,zn,zk,gK,gJ,gL,neg_zero,neg_neg,g8,gU,v7,gZ,mul_neg] at h0
         · exact(c py).2 (sub_eq_zero.mp (neg_eq_zero.mp h0.symm))
         · exact(c px).1 (sub_eq_zero.mp h0.symm)
         · exact(c py).2 (sub_eq_zero.mp h0.symm)
         · exact(c px).1 (sub_eq_zero.mp (neg_eq_zero.mp h0.symm))
       · exact hpos
      have o:x∈ze (k+1) (cq k i).1 (cq k i).2:=by
       rw[←na];exact⟨hi.1,hi.2.1,hu,hi.2.2.2⟩
      have n:=hX hxa;have l:=hX o;have q:(a,b)=cq k i:=Prod.ext (n.1.trans l.1.symm) (n.2.trans l.2.symm);rw[q];exact lc k i
def lb(k:ℕ)(q:ℤ×ℤ):Bool:=if q∈zI k then true else false
def jz:List ℤ:=[-1,0,1]
def bX(k:ℕ)(p:ℤ×ℤ):Bool:=jz.all (fun dx=>jz.all (fun dy=>lb k (p.1+dx,p.2+dy)))
lemma mr(k:ℕ)(q:ℤ×ℤ):lb k q=true↔ q∈zI k:=by
 unfold lb;split_ifs with h<;>simp[h]
def eE:pL (∀(k:ℕ)(p:ℤ×ℤ),bX k p=true↔∀ dx:ℤ,-1≤ dx→ dx≤1→∀ dy:ℤ,-1≤ dy→ dy≤1→(p.1+dx,p.2+dy)∈zI k):=⟨fun _ _=>by
 simp only[bX,jz,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,mr];constructor
 · rintro⟨h1,h2,h3⟩ dx hdx1 hdx2 dy hdy1 hdy2
   rcases nv hdx1 hdx2 with rfl|rfl|rfl<;>rcases nv hdy1 hdy2 with rfl|rfl|rfl;exacts[h1.1,h1.2.1,h1.2.2,h2.1,h2.2.1,h2.2.2,h3.1,h3.2.1,h3.2.2]
 · intro h
   have u:(-1:ℤ)≤0:=by omega
   have v:(0:ℤ)≤1:=by omega
   have w:(-1:ℤ)≤1:=by omega
   exact⟨⟨h (-1) le_rfl w (-1) le_rfl w,h (-1) le_rfl w 0 u v,h (-1) le_rfl w 1 w le_rfl⟩,⟨h 0 u v (-1) le_rfl w,h 0 u v 0 u v,h 0 u v 1 w le_rfl⟩,⟨h 1 w le_rfl (-1) le_rfl w,h 1 w le_rfl 0 u v,h 1 w le_rfl 1 w le_rfl⟩⟩⟩
def la:pL (∀{k:ℕ}{p:ℤ×ℤ},bX k p=true → cR k p.1 p.2⊆zo k):=⟨fun {k} {p} hs=>by
 rw[eE.1] at hs;obtain⟨hcell,hvface,hhface,hcorn⟩:=oG k;intro x ⟨h1,h2,h3,h4⟩;have hp:(0:ℝ)<(5:ℝ)^k:=ao k;have m:(5:ℝ)^k≠0:=hp.ne';rw[uG hp,gG] at h1 h3;rw[uH hp,gG] at h2 h4;set u:=(5:ℝ)^k*x 0;set v:=(5:ℝ)^k*x 1;set i:=⌊u⌋;set j:=⌊v⌋;have c:∀ a b:ℤ,p.1-1≤ a→ a≤ p.1+1→ p.2-1≤ b→ b≤ p.2+1→(a,b)∈zI k:=fun a b cp dQ d3 dP=>by
  have hq:=hs (a-p.1) (by omega) (by omega) (b-p.2) (by omega) (by omega);rwa[add_sub_cancel,add_sub_cancel] at hq
 have l:p.1-1≤ i:=Int.le_of_lt_add_one (by exact_mod_cast h1.trans (gH u));have e:i≤ p.1+1:=Int.le_of_lt_add_one (by exact_mod_cast (show (i:ℝ)<((p.1:ℝ)+1)+1 from ((floor_le u).trans_lt h2).trans_eq (by ring)));have h:p.2-1≤ j:=Int.le_of_lt_add_one (by exact_mod_cast h3.trans (gH v));have d:j≤ p.2+1:=Int.le_of_lt_add_one (by exact_mod_cast (show (j:ℝ)<((p.2:ℝ)+1)+1 from ((floor_le v).trans_lt h4).trans_eq (by ring)));have g:x 0=u/(5:ℝ)^k:=(mul_div_cancel_left₀ (x 0) m).symm;have f:x 1=v/(5:ℝ)^k:=(mul_div_cancel_left₀ (x 1) m).symm;rcases eq_or_lt_of_le (floor_le u) with hu|hu<;>
  rcases eq_or_lt_of_le (floor_le v) with hv|hv
 · have o:p.1≤ i:=Int.le_of_sub_one_lt (by exact_mod_cast (hu▸h1))
   have n:p.2≤ j:=Int.le_of_sub_one_lt (by exact_mod_cast (hv▸h3));have hx:x=zu ((i:ℝ)/(5:ℝ)^k) ((j:ℝ)/(5:ℝ)^k):=dC (by rw[g,←hu,zY]) (by rw[f,←hv,zW]);rw[hx];exact hcorn i j (c _ _ (fz o) (fx e) (fz n) (fx d)) (c _ _ ((Int.sub_le_self p.1 uZ).trans o) e (fz n) (fx d)) (c _ _ (fz o) (fx e) ((Int.sub_le_self p.2 uZ).trans n) d) (c _ _ ((Int.sub_le_self p.1 uZ).trans o) e ((Int.sub_le_self p.2 uZ).trans n) d)
 · have o:p.1≤ i:=Int.le_of_sub_one_lt (by exact_mod_cast (hu▸h1))
   have hx:x=zu ((i:ℝ)/(5:ℝ)^k) (((j:ℝ)+(v-j))/(5:ℝ)^k):=dC (by rw[g,←hu,zY]) (by rw[f,zW,add_sub_cancel]);rw[hx];exact hvface i j (c _ _ (fz o) (fx e) h d) (c _ _ ((Int.sub_le_self p.1 uZ).trans o) e h d)
    (v-j) (jS.mpr hv) (sub_lt_iff_lt_add'.mpr (gH v))
 · have n:p.2≤ j:=Int.le_of_sub_one_lt (by exact_mod_cast (hv▸h3))
   have hx:x=zu (((i:ℝ)+(u-i))/(5:ℝ)^k) ((j:ℝ)/(5:ℝ)^k):=dC (by rw[g,zY,add_sub_cancel]) (by rw[f,←hv,zW]);rw[hx];exact hhface i j (c _ _ l e (fz n) (fx d)) (c _ _ l e ((Int.sub_le_self p.2 uZ).trans n) d)
    (u-i) (jS.mpr hu) (sub_lt_iff_lt_add'.mpr (gH u))
 · refine hcell i j (c i j l e h d) ?_
   simp only[ze,vP,g,f,div_lt_div_iff_of_pos_right hp];exact⟨hu,gH u,hv,gH v⟩⟩
def n0:pL (∀{k:ℕ}{p:ℤ×ℤ},cR k p.1 p.2⊆zo k → bX k p=true):=⟨fun {k} {p} h=>by
 rw[eE.1];intro dx hdx1 hdx2 dy hdy1 hdy2;have hp:(0:ℝ)<(5:ℝ)^k:=ao k;let z:=zu ((((p.1+dx:ℤ):ℝ)+1/2)/(5:ℝ)^k)
  ((((p.2+dy:ℤ):ℝ)+1/2)/(5:ℝ)^k)
 have d:(-1:ℝ)≤ dx:=by exact_mod_cast hdx1
 have c:(dx:ℝ)≤1:=by exact_mod_cast hdx2
 have b:(-1:ℝ)≤ dy:=by exact_mod_cast hdy1
 have a:(dy:ℝ)≤1:=by exact_mod_cast hdy2
 have H1(t:ℝ):t< t+1/2∧t+1/2< t+1:=⟨k2 t cL,dd (by norm_num) t⟩;have H2(t q:ℝ)(u: -1≤ q)(v:q≤1):t-1< t+q+1/2∧t+q+1/2< t+2:=⟨by rw[jU];exact(bB u t).trans_lt (k2 _ cL),by rw[g9];exact dd ((bo v _).trans_lt (by norm_num)) t⟩;have f:z∈ze k (p.1+dx) (p.2+dy):=by simp only[ze,vP,z,zY,zW,div_lt_div_iff_of_pos_right hp];exact⟨(H1 _).1,(H1 _).2,H1 _⟩
 have e:z∈cR k p.1 p.2:=by simp only[cR,cr,vP,z,zY,zW,gM,div_lt_div_iff_of_pos_right hp];exact⟨(H2 _ _ d c).1,(H2 _ _ d c).2,H2 _ _ b a⟩
 exact oF k (p.1+dx) (p.2+dy) ⟨z,f,h e⟩⟩
def l9:pL (∀{k:ℕ}{p:ℤ×ℤ},bX (k+1) p=true → (p.1/5,p.2/5)∈zI k∧(p.1 % 5=0→(p.1/5-1,p.2/5)∈zI k)∧(p.1 % 5=4→(p.1/5+1,p.2/5)∈zI k)∧(p.2 % 5=0→(p.1/5,p.2/5-1)∈zI k)∧(p.2 % 5=4→(p.1/5,p.2/5+1)∈zI k)):=⟨fun {k} {p} hs=>by
 rw[eE.1] at hs;have F (q:ℤ):∃ d:ℤ,-1≤ d∧d≤1∧(q+d)/5=q/5∧((q+d) % 5=1∨(q+d) % 5=3):=by
  have q5:(0:ℤ)<5:=Int.natCast_pos.mpr (vK 4);rcases nu (Int.emod_nonneg q q5.ne') (Int.le_sub_one_iff.mpr (Int.emod_lt_of_pos q q5)) with h|h|h|h|h
  · exact⟨1,(by omega)⟩
  · exact⟨0,(by omega)⟩
  · exact⟨1,(by omega)⟩
  · exact⟨0,(by omega)⟩
  · exact⟨-1,(by omega)⟩
 obtain⟨dx,bW,dk,hxd,hxm⟩:=F p.1;obtain⟨dy,hZ,hy2,fM,hym⟩:=F p.2
 have M1{x:ℤ}(h:x%5=1∨x%5=3):x%5≠2∧¬(x%5=0∨x%5=4):=h.elim (fun e=>⟨fun q=>(nomatch e.symm.trans q),fun q=>q.elim (fun r=>nomatch e.symm.trans r) (fun r=>nomatch e.symm.trans r)⟩) (fun e=>⟨fun q=>(nomatch e.symm.trans q),fun q=>q.elim (fun r=>nomatch e.symm.trans r) (fun r=>nomatch e.symm.trans r)⟩);have M0{x:ℤ}(h:x%5=0):x/5-1=(x+ -1)/5:=by omega
 have M4{x:ℤ}(h:x%5=4):x/5+1=(x+1)/5:=by omega
 have hx:=M1 hxm;have hy:=M1 hym
 refine⟨?_,fun h0=>?_,fun h4=>?_,fun h0=>?_,fun h4=>?_⟩
 · rw[←hxd];have hq:=hs dx bW dk 0 kl kk;rw[v7] at hq;exact d5.1 hq (fun q=>hx.1 q.1) (fun q=>hx.2 q.2)
 · rw[M0 h0,←fM];exact d5.1 (hs (-1) le_rfl kj dy hZ hy2) (fun q=>hy.2 q.2) (fun q=>hy.1 q.1)
 · rw[M4 h4,←fM];exact d5.1 (hs 1 kj le_rfl dy hZ hy2) (fun q=>hy.2 q.2) (fun q=>hy.1 q.1)
 · rw[←hxd,M0 h0];exact d5.1 (hs dx bW dk (-1) le_rfl kj) (fun q=>hx.1 q.1) (fun q=>hx.2 q.2)
 · rw[←hxd,M4 h4];exact d5.1 (hs dx bW dk 1 kj le_rfl) (fun q=>hx.1 q.1) (fun q=>hx.2 q.2)⟩
def ef(c:Fin 7):ℤ×ℤ:=match c.val with
|0=>(0,-1)
|1=>(1,-1)
|2=>(2,0)
|3=>(2,0)
|4=>(2,0)
|5=>(3,-1)
|_=>(4,-1)
def kF(c:Fin 7):ℤ×ℤ:=match c.val with
|0=>(0,0)
|1=>(1,0)
|2=>(1,0)
|3=>(2,1)
|4=>(3,0)
|5=>(3,0)
|_=>(4,0)
lemma oo(g:ℕ)(i:Fin (4*7^g))(c:Fin 7):zC (g+1) (zd i c)=z1 (zO 1 (zf g i)) (ef c).1 (ef c).2:=by
 simp only[zC,z6];have h:=ll.1 0 (zf g i) c 0 (-1);simp only[zO,pow_zero,g7] at h;rw[h];(rcases bH c with rfl|rfl|rfl|rfl|rfl|rfl|rfl)<;>rfl
lemma rK(g:ℕ)(i:Fin (4*7^g))(c:Fin 7):dD (g+1) (zd i c)=z1 (zO 1 (zf g i)) (kF c).1 (kF c).2:=by
 simp only[dD,z6];have h:=ll.1 0 (zf g i) c 0 0;simp only[zO,pow_zero,g7] at h;rw[h];(rcases bH c with rfl|rfl|rfl|rfl|rfl|rfl|rfl)<;>rfl
lemma mZ:∀(g:ℕ) (i:Fin (4*7^g)),zC g i∈zI g
|0,i=>by
    (rcases fh i with rfl|rfl|rfl|rfl)<;>exact fS.mpr rfl
|g+1,j=>by
    obtain⟨i,c,rfl⟩:=cT j;rw[oo]
    by_cases a:c.val=2∨c.val=3∨c.val=4
    · have b:ef c=(2,0):=by
       rcases a with h|h|h<;>simp[ef,h]
      rw[b];exact lc g i
    · refine eD ?_
      have hq:(ef c).1/5=0∧(ef c).2/5= -1:=by
       rcases bH c with rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts[⟨rfl,rfl⟩,⟨rfl,rfl⟩,absurd (.inl rfl) a,absurd (.inr (.inl rfl)) a,absurd (.inr (.inr rfl)) a,⟨rfl,rfl⟩,⟨rfl,rfl⟩]
      have hd:=kG.1 1 (zf g i) (ef c).1 (ef c).2;simp only[pow_one,hq.1,hq.2] at hd;rw[hd];exact mZ g i
lemma ow:∀(g:ℕ) (ab ab':ℤ×ℤ),ab∈zI g→ ab'∉zI g→(ab.1-ab'.1).natAbs+(ab.2-ab'.2).natAbs=1→∃ i:Fin (4*7^g),zC g i=ab∧dD g i=ab'
|0,⟨a,b⟩,⟨a',b'⟩,hab,_,bM=>by
    simp only[zI,fS,Prod.mk.injEq] at hab;obtain⟨rfl,rfl⟩:=hab;exact if ha:a'=0 then if hb:b'= -1 then ⟨0,rfl,by rw[ha,hb];rfl⟩ else ⟨2,rfl,by rw[ha,show b'=1 by omega];rfl⟩ else if h1:a'=1 then ⟨1,rfl,by rw[h1,show b'=0 by omega];rfl⟩ else ⟨3,rfl,by rw[show a'= -1 by omega,show b'=0 by omega];rfl⟩
|g+1,⟨a,b⟩,⟨a',b'⟩,hab,hab',bM=>by
    have e:∀(i:Fin (4*7^g)) (c:Fin 7),(a,b)=z1 (zO 1 (zf g i)) (ef c).1 (ef c).2→(a',b')=z1 (zO 1 (zf g i)) (kF c).1 (kF c).2→∃ idx:Fin (4*7^(g+1)),zC (g+1) idx=(a,b)∧dD (g+1) idx=(a',b'):=fun i c h1 h2=>⟨zd i c,(oo g i c).trans h1.symm,(rK g i c).trans h2.symm⟩
    rcases (en g (a,b)).mp hab with hdiv|⟨i,htooth⟩
    · have f:(a'/5,b'/5)∉zI g:=fun h=>hab' (eD h)
      have S5 {u v:ℤ}(h:(u-v).natAbs≤1):(u/5-v/5).natAbs≤1:=by obtain⟨p,q⟩:=fk 1 rfl h;obtain⟨c,d⟩:=e9 u;obtain⟨m,n⟩:=e9 v;exact dc 1 rfl (Int.le_of_lt_add_one (by by_contra w;linarith)) (Int.le_of_lt_add_one (by by_contra w;linarith))
      have Z0 {u v:ℤ}(h:(u-v).natAbs=0):u=v:=sub_eq_zero.mp (Int.natAbs_eq_zero.mp h);have k:(a/5-a'/5).natAbs+(b/5-b'/5).natAbs=1:=by
       by_cases h0:(a-a').natAbs=0
       · have ea:=Z0 h0;subst ea;rw[sub_self,Int.natAbs_zero,gZ] at bM ⊢;exact gD (S5 bM.le) (Nat.pos_of_ne_zero fun z=>f (Z0 z▸hdiv))
       · have eb:=Z0 (show (b-b').natAbs=0 by omega);subst eb;rw[sub_self,Int.natAbs_zero,v7] at bM ⊢;exact gD (S5 bM.le) (Nat.pos_of_ne_zero fun z=>f (Z0 z▸hdiv))
      rcases ow g (a/5,b/5) (a'/5,b'/5) hdiv f k with
       ⟨i,hin,hout⟩
      have j:∃ r:ℤ,0≤ r∧r≤4∧(a,b)=z1 (zO 1 (zf g i)) r (-1)∧(a',b')=z1 (zO 1 (zf g i)) r 0:=by
       simp only[zC,dD] at hin hout;rcases he:zf g i with ⟨px,py,d⟩
       rw[he] at hin hout
       (rcases be d with rfl|rfl|rfl|rfl)<;>simp only[z1,zO,pow_one,zn,zk,Prod.mk.injEq] at hin hout ⊢
       · exact⟨a-5*px,by omega⟩
       · exact⟨b-5*py,by omega⟩
       · exact⟨5*px-1-a,by omega⟩
       · exact⟨5*py-1-b,by omega⟩
      obtain⟨r,jc,m3,hrab,hrab'⟩:=j
      rcases nu jc m3 with rfl|rfl|rfl|rfl|rfl
      · exact e i 0 hrab hrab'
      · exact e i 1 hrab hrab'
      · exact absurd (hrab'▸lc g i) hab'
      · exact e i 5 hrab hrab'
      · exact e i 6 hrab hrab'
    · have j:(a',b')=z1 (zO 1 (zf g i)) 2 (-1)∨(a',b')=z1 (zO 1 (zf g i)) 1 0∨(a',b')=z1 (zO 1 (zf g i)) 2 1∨(a',b')=z1 (zO 1 (zf g i)) 3 0:=by
       have Q:∃ u v:ℤ,(a',b')=z1 (zO 1 (zf g i)) u v:=by obtain⟨x,y,d⟩:=zf g i;(rcases be d with rfl|rfl|rfl|rfl)<;>simp only[z1,zO,pow_one,zn,zk,kh,kg,min_self,neg_zero,neg_neg,Prod.mk.injEq]<;>[exact⟨a'-5*x,5*y-1-b',by ring,by ring⟩;exact⟨b'-5*y,a'-5*x,by ring,by ring⟩;exact⟨5*x-1-a',b'-5*y,by ring,by ring⟩;exact⟨5*y-1-b',5*x-1-a',by ring,by ring⟩]
       obtain⟨u,v,huv⟩:=Q;have H:=ox.1 (zO 1 (zf g i)) 2 0 u v;rw[←cq,←htooth,←huv] at H;dsimp only at H;rw[bM] at H;rw[huv]
       by_cases h0:(2-u).natAbs=0
       · have hu:u=2:=by omega
         subst hu;rcases (by omega:v= -1∨v=1) with rfl|rfl
         · exact .inl rfl
         · exact .inr (.inr (.inl rfl))
       · have hv:v=0:=by omega
         subst hv;rcases (by omega:u=1∨u=3) with rfl|rfl
         · exact .inr (.inl rfl)
         · exact .inr (.inr (.inr rfl))
      rcases j with h|h|h|h
      · exfalso;apply hab';rw[h];refine eD ?_
        have hd:=kG.1 1 (zf g i) 2 (-1);simp only[pow_one,show (2:ℤ)/5=0 from rfl,show (-1:ℤ)/5= -1 from rfl] at hd;rw[hd];exact mZ g i
      · exact e i 2 htooth h
      · exact e i 3 htooth h
      · exact e i 4 htooth h
def pK:pL (∀(e:ℤ×ℤ×Fin 4)(ca cb:Fin 7),cb.val=ca.val+1 → (zx e cb).1=(zx e ca).1+(zn (zx e ca).2.2).1∧(zx e cb).2.1=(zx e ca).2.1+(zn (zx e ca).2.2).2∧((zx e cb).2.2=(zx e ca).2.2∨(zx e cb).2.2=dL (zx e ca).2.2∨(zx e cb).2.2=dM (zx e ca).2.2)):=⟨fun e ca cb b=>by
 obtain⟨px,py,d⟩:=e
 have h1:zn ⟨(d.val+3)%4,mod_lt _ (vK 3)⟩=zk d:=oz d;have h2:zn ⟨(d.val+1)%4,mod_lt _ (vK 3)⟩=(-(zk d).1,-(zk d).2):=oA d;have h3:dL ⟨(d.val+3)%4,mod_lt _ (vK 3)⟩=d:=by (rcases be d with rfl|rfl|rfl|rfl)<;>rfl
 have h4:dM ⟨(d.val+1)%4,mod_lt _ (vK 3)⟩=d:=by (rcases be d with rfl|rfl|rfl|rfl)<;>rfl
 have hl:ca.val<6:=by have:=cb.isLt;omega
 have S (m:ℕ)(hm:ca.val=m)(h7:m+1<7):cb=⟨m+1,h7⟩:=Fin.ext (b.trans (gW (·+1) hm));rcases bH ca with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · rw[S 0 rfl (aM (aM (aM (aM (aM (zS1 1))))))];exact⟨rfl,rfl,.inl rfl⟩
 · rw[S 1 rfl (aM (aM (aM (aM (zS1 2)))))];exact⟨by simp only[zx];ring,by simp only[zx];ring,.inr (.inr rfl)⟩
 · rw[S 2 rfl (aM (aM (aM (zS1 3))))];exact⟨by simp only[zx,h1],by simp only[zx,h1],.inr (.inl h3.symm)⟩
 · rw[S 3 rfl (aM (aM (zS1 4)))];exact⟨by simp only[zx];ring,by simp only[zx];ring,.inr (.inl rfl)⟩
 · rw[S 4 rfl (aM (zS1 5))];exact⟨by simp only[zx,h2];ring,by simp only[zx,h2];ring,.inr (.inr h4.symm)⟩
 · rw[S 5 rfl (zS1 6)];exact⟨by simp only[zx];ring,by simp only[zx];ring,.inl rfl⟩
 · exact absurd hl (lt_irrefl 6)⟩
lemma mX:∀(g:ℕ) (a b:Fin (4*7^g)),b.val=(a.val+1) % (4*7^g)→(zf g b).1=(zf g a).1+(zn (zf g a).2.2).1∧(zf g b).2.1=(zf g a).2.1+(zn (zf g a).2.2).2∧((zf g b).2.2=(zf g a).2.2∨(zf g b).2.2=dL (zf g a).2.2∨(zf g b).2.2=dM (zf g a).2.2)
|0,a,b,h=>by
    rcases fh a with rfl|rfl|rfl|rfl
    · rw[show b=⟨1,aM (aM (zS1 1))⟩ from Fin.ext h];exact⟨rfl,rfl,.inr (.inl rfl)⟩
    · rw[show b=⟨2,aM (zS1 2)⟩ from Fin.ext h];exact⟨rfl,rfl,.inr (.inl rfl)⟩
    · rw[show b=⟨3,zS1 3⟩ from Fin.ext h];exact⟨rfl,rfl,.inr (.inl rfl)⟩
    · rw[show b=⟨0,vK 3⟩ from Fin.ext h];exact⟨rfl,rfl,.inr (.inl rfl)⟩
|g+1,a,b,h=>by
    obtain⟨pa,ca,rfl⟩:=cT a;obtain⟨pb,cb,rfl⟩:=cT b;rw[z6,z6]
    by_cases i:ca.val<6
    · have d:pb=pa∧cb.val=ca.val+1:=by
       have f:7*pa.val+ca.val+1<4*7^(g+1):=by have:=pa.isLt;rw[gE];omega
       simp only[zd,vQ f] at h
       have:=cb.isLt
       exact⟨Fin.ext (by omega),(by omega)⟩
      rw[d.1];exact pK.1 (zf g pa) ca cb d.2
    · have c:ca=6:=Fin.ext (by have:=ca.isLt;omega)
      subst c
      have e:pb.val=(pa.val+1) % (4*7^g)∧cb=0:=by
       have hM:4*7^(g+1)=7*(4*7^g):=by rw[gE];ring
       have h1:7*pa.val+6+1=7*(pa.val+1):=by omega
       simp only[zd,Fin.isValue,Fin.coe_ofNat_eq_mod,show 6 % 7=6 from rfl,h1,hM,Nat.mul_mod_mul_left] at h
       have:=cb.isLt
       exact⟨by omega,Fin.ext (by omega)⟩
      obtain⟨hpb1,rfl⟩:=e;obtain⟨hx,hy,hd⟩:=mX g pa pb hpb1;simp only[zx,Fin.isValue,Fin.coe_ofNat_eq_mod,hx,hy];exact⟨by ring,by ring,hd⟩
lemma kE{g:ℕ}{i:Fin (4*7^g)}{c:Fin 7}
 {x:E2}(hx:x∈zS (g+1) (zd i c)):let s:=(zA g (zf g i) x).1;let u:=(zA g (zf g i) x).2
 0≤ s∧s≤1∧0≤ u∧u≤4/15∧(c.val=0→ s≤1/5∧u≤1/15)∧(c.val=1→1/5≤ s∧s≤2/5∧u≤1/15)∧(c.val=2→1/3≤ s∧s≤2/5∧u≤1/5)∧(c.val=3→2/5≤ s∧s≤3/5∧1/5≤ u)∧(c.val=4→3/5≤ s∧s≤2/3∧u≤1/5)∧(c.val=5→3/5≤ s∧s≤4/5∧u≤1/15)∧(c.val=6→4/5≤ s∧u≤1/15):=by
 obtain⟨⟨_,h1,h2,h3,h4⟩,r⟩:=kn hx;exact⟨h1,h2,h3,h4,r⟩
def oB:pL (∀{M:ℕ}(a b:Fin M),zy a b≤1 → a=b∨b.val=(a.val+1) % M∨a.val=(b.val+1) % M):=⟨fun {M} a b h=>by
 have ha:=a.isLt;have hb:=b.isLt;have c:∀ u v:ℕ,u< M→ v< M→ u≠v→(u+M-v) % M≤1→ u=(v+1) % M:=by
  intro u v hu hv bm hm
  by_cases f:u< v
  · rw[vQ (by omega)] at hm
    have e:v+1=M:=by omega
    rw[e,Nat.mod_self];omega
  · rw[show u+M-v=(u-v)+M by omega,wM,vQ (by omega)] at hm
    rw[vQ (by omega)];omega
 by_cases d:a.val=b.val
 · exact .inl (Fin.ext d)
 · simp only[zy,min_le_iff] at h
   rcases h with h1|h2
   · exact .inr (.inr (c a.val b.val ha hb d h1))
   · exact .inr (.inl (c b.val a.val hb ha (Ne.symm d) h2))⟩
def rR:pL (∀{M K:ℕ},0< K → ∀(a b:Fin (K*M))(ha:a.val/K< M)(hb:b.val/K< M),zy (⟨a.val/K,ha⟩:Fin M) ⟨b.val/K,hb⟩≤1 → zy a b≤2*K):=⟨fun {M} {K} hK a b ha hb h=>by
 have d:∀ u v:ℕ,v≤ u→ u< K*M→ u/K=v/K→(u+K*M-v) % (K*M)≤2*K:=by
  intro u v bR hu hq;have f:=Nat.div_add_mod u K;have g:=Nat.div_add_mod v K
  have:=mod_lt u hK;have:=mod_lt v hK
  rw[hq] at f;rw[show u+K*M-v=(u-v)+K*M by omega,wM]
  exact(Nat.mod_le _ _).trans (by omega)
 have c:∀ u v:ℕ,u< K*M→ v< K*M→ v/K< M→ u/K=(v/K+1) % M→(u+K*M-v) % (K*M)≤2*K:=by
  intro u v hu hv hqv hq;have f:K*(u/K)+u % K=u:=Nat.div_add_mod u K;have g:K*(v/K)+v % K=v:=Nat.div_add_mod v K;have j:=mod_lt u hK;have i:=mod_lt v hK
  by_cases e:v/K+1=M
  · rw[e,Nat.mod_self] at hq
    have l:K*M=K*(v/K)+K:=by rw[←e,mul_add,g8]
    exact(Nat.mod_le _ _).trans (by rw[hq,gU] at f;omega)
  · rw[vQ (by omega)] at hq
    have k:K*(u/K)=K*(v/K)+K:=by rw[hq,mul_add,g8]
    rw[show u+K*M-v=(u-v)+K*M by omega,wM]
    exact(Nat.mod_le _ _).trans (by omega)
 rcases oB.1 _ _ h with heq|h1|h2
 · have hq:a.val/K=b.val/K:=gW Fin.val heq
   rcases le_total b.val a.val with bR|bR
   · exact(g3 _ _).trans (d a.val b.val bR a.isLt hq)
   · exact(uU _ _).trans (d b.val a.val bR b.isLt hq.symm)
 · exact(uU _ _).trans (c b.val a.val b.isLt a.isLt ha h1)
 · exact(g3 _ _).trans (c a.val b.val a.isLt b.isLt hb h2)⟩
def kN:pL (∀(g:ℕ)(pa pb:Fin (4*7^g)) (ca cb:Fin 7)
     (u v:E2),pb.val=(pa.val+1) % (4*7^g)→¬(ca.val=6∧cb.val=0)→u∈zS (g+1) (zd pa ca)→v∈zS (g+1) (zd pb cb)→((2:ℝ)/3)/(5:ℝ)^(g+1)≤ zK u v):=⟨fun g=>by
     intro pa pb ca cb u v hpb bm hu hv
     rcases kE hu with
      ⟨_,hau1,hau2,_,oK,cp,dQ,ha3,ha4,ha5,ha6⟩
     rcases kE hv with
      ⟨hbv0,_,hbv2,hbv3,oJ,d3,dP,hb3,hb4,hb5,hb6⟩
     set su:=(zA g (zf g pa) u).1;set uu:=(zA g (zf g pa) u).2;set sv:=(zA g (zf g pa) v).1;set uv:=(zA g (zf g pa) v).2;set s':=(zA g (zf g pb) v).1;set u':=(zA g (zf g pb) v).2;have s:(0:ℝ)<(5:ℝ)^g:=ao g
     suffices h:(2:ℝ)/15≤ max |su-sv| |uu-uv| by
      rw[fc g (zf g pa),show ((2:ℝ)/3)/(5:ℝ)^(g+1)=((2:ℝ)/15)/(5:ℝ)^g by
        rw[gE];ring]
      exact yD h s.le
     have f:(2:ℝ)/15≤ sv-su→(2:ℝ)/15≤ max |su-sv| |uu-uv| :=fun h=>(h.trans (le_abs.mpr (.inr (neg_sub _ _).ge))).trans (uF _ _)
     have n:(2:ℝ)/15≤ uu-uv→(2:ℝ)/15≤ max |su-sv| |uu-uv| :=fun h=>(h.trans (le_abs_self _)).trans (uR _ _)
     have j:(2:ℝ)/15≤ uv-uu→(2:ℝ)/15≤ max |su-sv| |uu-uv| :=fun h=>(h.trans (le_abs.mpr (.inr (neg_sub _ _).ge))).trans (uR _ _)
     obtain⟨hex,hey,hed⟩:=mX g pa pb hpb
     have t:(sv=1+s'∧uv=u')∨(sv=1+u'∧uv= -s')∨(sv=1-u'∧uv=s'):=by
      have qj:∀ aW bS:ℤ×ℤ×Fin 4,bS.1=aW.1+(zn aW.2.2).1→ bS.2.1=aW.2.1+(zn aW.2.2).2→(bS.2.2=aW.2.2∨bS.2.2=dL aW.2.2∨bS.2.2=dM aW.2.2)→((zA g aW v).1=1+(zA g bS v).1∧(zA g aW v).2=(zA g bS v).2)∨((zA g aW v).1=1+(zA g bS v).2∧(zA g aW v).2= -(zA g bS v).1)∨((zA g aW v).1=1-(zA g bS v).2∧(zA g aW v).2=(zA g bS v).1):=by
       rintro⟨ae,aD,af⟩ ⟨bA,bx,av⟩ h1 h2 hd
       simp only at h1 h2 hd;subst h1;subst h2
       rcases hd with rfl|rfl|rfl
       · left;(rcases be av with rfl|rfl|rfl|rfl)<;>simp only[zA,zn,zk,gM,gK,gJ,gL]<;>exact⟨by ring,by ring⟩
       · right;left;(rcases be af with rfl|rfl|rfl|rfl)<;>simp only[zA,zn,zk,dL,gM,gK,gJ,gL]<;>exact⟨by ring,by ring⟩
       · right;right;(rcases be af with rfl|rfl|rfl|rfl)<;>simp only[zA,zn,zk,dM,gM,gK,gJ,gL]<;>exact⟨by ring,by ring⟩
      exact qj _ _ hex hey hed
     have D5{a b:ℝ}(h:a≤ b):a/5≤ b/5:=v9 h aB.le;have N2:=D5 er;have M1:=D5 (show (2:ℝ)≤3 by norm_num);have M2:=D5 gk;have N6:=N2.trans M1;have N8:=N6.trans M2;have N3:(1:ℝ)/5≤1/3:=by{norm_num};have M3:(2:ℝ)/3≤4/5:=by{norm_num};have M4:(1:ℝ)/15≤1/5:=by{norm_num}
     have i:cb.val≠0→(1:ℝ)/5≤ s':=fun h0=>by
      rcases bH cb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exacts[absurd rfl h0,(d3 rfl).1,N3.trans (dP rfl).1,N2.trans (hb3 rfl).1,N6.trans (hb4 rfl).1,N6.trans (hb5 rfl).1,N8.trans (hb6 rfl).1]
     have k:ca.val<6→ su≤4/5:=fun h6=>by
      rcases bH ca with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      exacts[(oK rfl).1.trans N8,(cp rfl).2.1.trans (M1.trans M2),(dQ rfl).2.1.trans (M1.trans M2),(ha3 rfl).2.1.trans M2,(ha4 rfl).2.1.trans M3,(ha5 rfl).2.1,absurd h6 (lt_irrefl 6)]
     have T{a b:ℝ}(p:u'≤ a)(q:su≤ b)(e:(2:ℝ)/15≤1-a-b):(2:ℝ)/15≤1-u'-su:=bU (sub_le_sub_left p 1) q e;rcases t with ⟨hsv,huv⟩|⟨hsv,huv⟩|⟨hsv,huv⟩
     · exact if h6:ca.val=6 then f (hsv▸bU (bB (i fun h0=>bm ⟨h6,h0⟩) 1) hau1 (by norm_num)) else f (hsv▸bU (u8 hbv0) (k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ca.isLt) h6)) (by norm_num))
     · exact if h6:ca.val=6 then n (by rw[huv,sub_neg_eq_add];exact nR hau2 (i fun h0=>bm ⟨h6,h0⟩) (by norm_num)) else f (by rw[hsv];exact bU (u8 hbv2) (k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ ca.isLt) h6)) (by norm_num))
     · have F3(qp:su≤3/5):=f (hsv▸T hbv3 qp (by norm_num))
       rcases (show ca.val≤3∨ca.val=4∨ca.val=5∨ca.val=6 by rcases bH ca with rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts[.inl (Nat.zero_le 3),.inl (Nat.le_add_right 1 2),.inl (Nat.le_add_right 2 1),.inl le_rfl,.inr (.inl rfl),.inr (.inr (.inl rfl)),.inr (.inr (.inr rfl))]) with h3|h4|h5|h6
       · exact F3 (by rcases bH ca with rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts[(oK rfl).1.trans N6,(cp rfl).2.1.trans M1,(dQ rfl).2.1.trans M1,(ha3 rfl).2.1,absurd h3 (zS1 3).not_ge,absurd h3 (aM (zS1 3)).not_ge,absurd h3 (aM (aM (zS1 3))).not_ge])
       · have qh:=ha4 h4;by_cases qm:cb.val=3
         · exact j (huv▸bU (hb3 qm).1 qh.2.2 (by norm_num))
         · have qi:u'≤1/5:=by{rcases bH cb with rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts[(oJ rfl).2.trans M4,(d3 rfl).2.2.trans M4,(dP rfl).2.2,absurd rfl qm,(hb4 rfl).2.2,(hb5 rfl).2.2.trans M4,(hb6 rfl).2.trans M4]}
           exact f (hsv▸T qi qh.2.1 (by norm_num))
       · have qg:=ha5 h5;rcases bH cb with rfl|rfl|rfl|rfl|rfl|rfl|rfl
         exacts[f (hsv▸T (oJ rfl).2 qg.2.1 (by norm_num)),f (hsv▸T (d3 rfl).2.2 qg.2.1 (by norm_num)),j (huv▸bU (dP rfl).1 qg.2.2 (by norm_num)),j (huv▸bU (hb3 rfl).1 qg.2.2 (by norm_num)),j (huv▸bU (hb4 rfl).1 qg.2.2 (by norm_num)),f (hsv▸T (hb5 rfl).2.2 qg.2.1 (by norm_num)),f (hsv▸T (hb6 rfl).2 qg.2.1 (by norm_num))]
       · exact j (huv▸bU (i fun h0=>bm ⟨h6,h0⟩) (ha6 h6).2 (by norm_num))⟩
lemma mW:∀(g:ℕ) (a b:Fin (4*7^g)) {x y:E2},x∈zS g a→ y∈zS g b→2≤ zy a b→((2:ℝ)/3)/(5:ℝ)^g≤ zK x y
|0,a,b,x,y,hx,hy,hcd=>by
    have S (q:Fin 4)(z:E2)(h:z∈zS 0 q):(q.val=0→ z 1≤0)∧(q.val=1→1≤ z 0)∧(q.val=2→1≤ z 1)∧(q.val=3→ z 0≤0):=by
     rcases be q with rfl|rfl|rfl|rfl<;>simp only[zS,vP,zf,zA,zn,zk,pow_zero,g7,gJ,gK,gL,jJ,g8,gU,v7,gZ,neg_zero,neg_neg,mul_neg] at h
     · exact⟨fun _=>neg_nonneg.mp h.1,nofun,nofun,nofun⟩
     · exact⟨nofun,fun _=>jP.mp h.1,nofun,nofun⟩
     · exact⟨nofun,nofun,fun _=>jP.mp h.1,nofun⟩
     · exact⟨nofun,nofun,nofun,fun _=>neg_nonneg.mp h.1⟩
    have sa:=S a x hx;have sb:=S b y hy;rw[pow_zero,div_one];have X{k:ℕ}(h:2≤ k)(e:k=0∨k=1):False:=by{rcases e with rfl|rfl;exacts[Nat.not_succ_le_zero _ h,Nat.not_succ_le_zero _ (Nat.le_of_succ_le_succ h)]}
    have h4:(a.val=0∧b.val=2)∨(a.val=1∧b.val=3)∨(b.val=0∧a.val=2)∨(b.val=1∧a.val=3):=by{rcases be a with rfl|rfl|rfl|rfl<;>rcases be b with rfl|rfl|rfl|rfl;exacts[(X hcd (.inl rfl)).elim,(X hcd (.inr rfl)).elim,.inl ⟨rfl,rfl⟩,(X hcd (.inr rfl)).elim,(X hcd (.inr rfl)).elim,(X hcd (.inl rfl)).elim,(X hcd (.inr rfl)).elim,.inr (.inl ⟨rfl,rfl⟩),.inr (.inr (.inl ⟨rfl,rfl⟩)),(X hcd (.inr rfl)).elim,(X hcd (.inl rfl)).elim,(X hcd (.inr rfl)).elim,(X hcd (.inr rfl)).elim,.inr (.inr (.inr ⟨rfl,rfl⟩)),(X hcd (.inr rfl)).elim,(X hcd (.inl rfl)).elim]}
    rcases h4 with ⟨p,q⟩|⟨p,q⟩|⟨q,p⟩|⟨q,p⟩
    · exact((bU (sb.2.2.1 q) (sa.1 p) (by norm_num)).trans (le_abs.mpr (.inr (neg_sub _ _).ge))).trans (uR _ _)
    · exact((bU (sa.2.1 p) (sb.2.2.2 q) (by norm_num)).trans (le_abs_self _)).trans (uF _ _)
    · exact((bU (sa.2.2.1 p) (sb.1 q) (by norm_num)).trans (le_abs_self _)).trans (uR _ _)
    · exact((bU (sb.2.1 q) (sa.2.2.2 p) (by norm_num)).trans (le_abs.mpr (.inr (neg_sub _ _).ge))).trans (uF _ _)
|g+1,a,b,x,y,hx,hy,hcd=>by
    have m:=kN.1 g;have l:∀(aA aQ:Fin (4*7^g)) (ak ah:Fin 7),aQ.val=(aA.val+1) % (4*7^g)→2≤ zy (zd aA ak) (zd aQ ah)→¬(ak.val=6∧ah.val=0):=by
     intro aA aQ ak ah hsucc h2 ⟨h6,h0⟩
     have qf:4*7^(g+1)=7*(4*7^g):=by rw[gE];ring
     have qe:1≤4*7^g:=by have:1≤7^g:=Nat.one_le_pow g 7 (vK 6);omega
     have qs:=aA.isLt;have q:((zd aQ ah).val+4*7^(g+1)-(zd aA ak).val) %
      (4*7^(g+1))=1:=by
      simp only[zd,h6,h0,v7]
      by_cases r:aA.val+1=4*7^g
      · rw[r,Nat.mod_self] at hsucc
        rw[hsucc,gU,qf,show 0+7*(4*7^g)-(7*aA.val+6)=1 by omega,vQ (by omega)]
      · rw[vQ (by omega)] at hsucc
        rw[hsucc,qf,show 7*(aA.val+1)+7*(4*7^g)-(7*aA.val+6)=1+7*(4*7^g) by omega,wM,vQ (by omega)]
     have qa:zy (zd aA ak) (zd aQ ah)≤1:=(uU _ _).trans q.le
     omega
    obtain⟨pa,ca,rfl⟩:=cT a;obtain⟨pb,cb,rfl⟩:=cT b
    by_cases qc:2≤ zy pa pb
    · refine gF ?_ (mW g pa pb (gb g pa ca hx)
       (gb g pb cb hy) qc)
      exact div_le_div_of_nonneg_left pZ (ao g) (uM cV (Nat.le_succ g))
    · rcases oB.1 pa pb (by omega) with rfl|hsucc|hsucc
      · have s:(0:ℝ)<(5:ℝ)^g:=ao g
        have o:∀(ak ah:Fin 7) (u v:E2),ak.val+2≤ ah.val→ u∈zS (g+1) (zd pa ak)→ v∈zS (g+1) (zd pa ah)→(2:ℝ)/15≤ max |(zA g (zf g pa) u).1 -
          (zA g (zf g pa) v).1|
          |(zA g (zf g pa) u).2-(zA g (zf g pa) v).2| :=by
         intro ak ah u v bR hu hv
         rcases kE hu with
          ⟨_,_,_,_,u0,u1,u2,u3,u4,_,_⟩
         rcases kE hv with
          ⟨_,_,_,_,_,_,v2,v3,v4,v5,v6⟩
         have z:(2:ℝ)/15≤(zA g (zf g pa) v).1 -
          (zA g (zf g pa) u).1→(2:ℝ)/15≤ max |(zA g (zf g pa) u).1 -
           (zA g (zf g pa) v).1|
           |(zA g (zf g pa) u).2-(zA g (zf g pa) v).2| :=fun h=>(h.trans (le_abs.mpr (.inr (neg_sub _ _).ge))).trans (uF _ _)
         have P1:(1:ℝ)/3≤2/5:=by norm_num
         have P2:(1:ℝ)/3≤3/5:=by norm_num
         have P3:(1:ℝ)/3≤4/5:=by norm_num
         have P4:(3:ℝ)/5≤4/5:=by norm_num
         have G2 (h:2≤ ah.val):(1:ℝ)/3≤(zA g (zf g pa) v).1:=by rcases bH ah with rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts[absurd h (vK 1).not_ge,absurd h (zS1 1).not_ge,(v2 rfl).1,P1.trans (v3 rfl).1,P2.trans (v4 rfl).1,P2.trans (v5 rfl).1,P3.trans (v6 rfl).1]
         have G4 (h:4≤ ah.val):(3:ℝ)/5≤(zA g (zf g pa) v).1:=by rcases bH ah with rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts[absurd h (vK 3).not_ge,absurd h (aM (aM (zS1 1))).not_ge,absurd h (aM (zS1 2)).not_ge,absurd h (zS1 3).not_ge,(v4 rfl).1,(v5 rfl).1,P4.trans (v6 rfl).1]
         rcases bH ak with rfl|rfl|rfl|rfl|rfl|rfl|rfl
         · exact z (bU (G2 bR) (u0 rfl).1 (by norm_num))
         · by_cases h3:ah.val=3
           · exact (bU (v3 h3).2.2 (u1 rfl).2.2 (by norm_num)).trans ((le_abs.mpr (.inr (neg_sub _ _).ge)).trans (uR _ _))
           · exact z (bU (G4 (by change 3≤ ah.val at bR;omega)) (u1 rfl).2.1 (by norm_num))
         · exact z (bU (G4 bR) (u2 rfl).2.1 (by norm_num))
         · have qo:(zA g (zf g pa) v).2≤1/15:=by{change 5≤ ah.val at bR;rcases bH ah with rfl|rfl|rfl|rfl|rfl|rfl|rfl;exacts[absurd bR (vK 4).not_ge,absurd bR (aM (aM (aM (zS1 1)))).not_ge,absurd bR (aM (aM (zS1 2))).not_ge,absurd bR (aM (zS1 3)).not_ge,absurd bR (zS1 4).not_ge,(v5 rfl).2.2,(v6 rfl).2]}
           exact (bU (u3 rfl).2.2 qo (by norm_num)).trans ((le_abs_self _).trans (uR _ _))
         · exact z (bU (v6 (Nat.le_antisymm (Nat.le_of_lt_succ ah.isLt) bR)).1 (u4 rfl).2.1 (by norm_num))
         · exact absurd (uX bR ah.isLt) (lt_irrefl 7)
         · exact absurd (uY (aM ah.isLt) bR) (lt_irrefl _)
        have qb:ca.val+2≤ cb.val∨cb.val+2≤ ca.val:=by
         have hM:7≤4*7^(g+1):=by have:1≤7^g:=Nat.one_le_pow g 7 (vK 6);rw[gE];omega
         have:=pa.isLt;have:=ca.isLt;have:=cb.isLt
         by_contra hng
         have qa:zy (zd pa ca) (zd pa cb)≤1:=by
          rcases (by omega:cb.val=ca.val∨cb.val=ca.val+1∨ca.val=cb.val+1) with hc|hc|hc
          · refine(g3 _ _).trans ?_
            simp[zd,hc]
          · refine(uU _ _).trans ?_
            simp only[zd,hc];rw[show 7*pa.val+(ca.val+1)+4*7^(g+1)-(7*pa.val+ca.val)=1+4*7^(g+1) by omega,wM,vQ (by omega)]
          · refine(g3 _ _).trans ?_
            simp only[zd,hc];rw[show 7*pa.val+(cb.val+1)+4*7^(g+1)-(7*pa.val+cb.val)=1+4*7^(g+1) by omega,wM,vQ (by omega)]
         omega
        rw[show ((2:ℝ)/3)/(5:ℝ)^(g+1)=((2:ℝ)/15)/(5:ℝ)^g by
         rw[gE];ring]
        rcases qb with h|h
        · rw[fc g (zf g pa)]
          exact yD (o ca cb x y h hx hy) s.le
        · rw[k9,fc g (zf g pa)]
          exact yD (o cb ca y x h hy hx) s.le
      · exact m pa pb ca cb x y hsucc (l pa pb ca cb hsucc hcd) hx hy
      · rw[k9]
        have qd:2≤ zy (zd pb cb) (zd pa ca):=by simpa[zy,min_comm] using hcd
        exact m pb pa cb ca y x hsucc (l pb pa cb ca hsucc qd) hy hx
def oC:pL (∀{g:ℕ}{a b:Fin (4*7^g)}{x y:E2},x∈zS g a → y∈zS g b → zK x y≤25/(5:ℝ)^g → zy a b≤686):=⟨fun {g} {a} {b} {x} {y} hx hy hd=>by
 have d:∀(s m:ℕ) (i:Fin (4*7^(m+s))) (z:E2),z∈zS (m+s) i→∃ hi:i.val/7^s<4*7^m,z∈zS m ⟨i.val/7^s,hi⟩:=by
  intro s
  induction s with
 |zero=>
     intro m i z hz;have h1:i.val/7^0=i.val:=Nat.div_one i.val
     exact⟨h1.symm▸i.isLt,by
      have hf:(⟨i.val/7^0,h1.symm▸i.isLt⟩:Fin (4*7^m))=i:=Fin.ext h1;rwa[hf]⟩
 |succ s ih=>
     intro m i z hz;obtain⟨pi,ci,rfl⟩:=cT i;have h:z∈zS (m+s) pi:=gb _ pi ci hz;obtain⟨hpi,hzm⟩:=ih m pi z h;have hv:(zd pi ci).val=7*pi.val+ci.val:=rfl
     have c:(zd pi ci).val/7^(s+1)=pi.val/7^s:=by rw[hv,show 7^(s+1)=7*7^s by rw[pow_succ'],←Nat.div_div_eq_div_mul,Nat.mul_add_div (by omega),Nat.div_eq_of_lt ci.isLt,v7]
     exact⟨c▸hpi,by convert hzm using 2;exact Fin.ext c⟩
 by_cases hg:g<3
 · have hM:4*7^g≤686:=by
    rcases (by omega:g=0∨g=1∨g=2) with rfl|rfl|rfl<;>norm_num
   exact(g3 _ _).trans ((mod_lt _ bJ).le.trans hM)
 · obtain⟨m,rfl⟩:∃ m,g=m+3:=⟨g-3,(by omega)⟩
   obtain⟨ha,hxa⟩:=d 3 m a x hx;obtain⟨hb,hyb⟩:=d 3 m b y hy
   have f:zy (⟨a.val/7^3,ha⟩:Fin (4*7^m)) ⟨b.val/7^3,hb⟩≤1:=by
    by_contra h2
    have e:=mW m _ _ hxa hyb (by omega);have j:(0:ℝ)<(5:ℝ)^m:=ao m;have l:zK x y≤(1/5:ℝ)/(5:ℝ)^m:=by convert hd using 1;rw[pow_add];ring
    have:(2:ℝ)/3≤1/5:=(div_le_div_iff_of_pos_right j).mp (e.trans l)
    norm_num at this
   have hM:4*7^(m+3)=7^3*(4*7^m):=by rw[pow_add];ring
   let a':Fin (7^3*(4*7^m)):=Fin.cast hM a;let b':Fin (7^3*(4*7^m)):=Fin.cast hM b;have k:zy a b=zy a' b':=by simp[zy,a',b',hM]
   rw[k];exact(rR.1 (by norm_num) a' b' ha hb f).trans (by norm_num)⟩
def l8(g:ℕ):Fin (4*7^g):=⟨0,Nat.mul_pos (vK 3) (Nat.pow_pos (vK 6))⟩
def kJ(g:ℕ)(ab ab':ℤ×ℤ):Fin (4*7^g):=((List.finRange (4*7^g)).find?
  (fun i=>(zC g i == ab) && (dD g i == ab'))).getD (l8 g)
def rS:pL (∀{g:ℕ}{ab ab':ℤ×ℤ},ab∈zI g → ab'∉zI g → (ab.1-ab'.1).natAbs+(ab.2-ab'.2).natAbs=1 → zC g (kJ g ab ab')=ab∧dD g (kJ g ab ab')=ab'):=⟨fun {g} {ab} {ab'} e c b=>by
 let p:Fin (4*7^g)→ Bool:=fun i=>(zC g i == ab) && (dD g i == ab');obtain⟨i,hi1,hi2⟩:=ow g ab ab' e c b
 have a:(List.finRange (4*7^g)).find? p≠none:=by
  intro hn
  have:=(List.find?_eq_none.mp hn) i (List.mem_finRange i)
  simp[p,hi1,hi2] at this
 obtain⟨j,hj⟩:=Option.ne_none_iff_exists'.mp a
 have d:=List.find?_some hj;simp only[p,Bool.and_eq_true,beq_iff_eq] at d;simpa only[kJ,p,hj,Option.getD_some] using d⟩
def eh(g:ℕ)(I J:ℤ):(ℤ×ℤ)×(ℤ×ℤ):=if(I-1,J)∉zI g then ((I,J),(I-1,J))
 else if(I+1,J)∉zI g then ((I,J),(I+1,J))
 else if(I-1,J-1)∉zI g then ((I-1,J),(I-1,J-1))
 else if(I-1,J+1)∉zI g then ((I-1,J),(I-1,J+1))
 else if(I,J-1)∉zI g then ((I,J),(I,J-1))
 else if(I,J+1)∉zI g then ((I,J),(I,J+1))
 else if(I+1,J-1)∉zI g then ((I+1,J),(I+1,J-1))
 else ((I+1,J),(I+1,J+1))
def rP:pL (∀{g:ℕ}{I J:ℤ},(I,J)∈zI g → bX g (I,J)=false → (eh g I J).1∈zI g∧(eh g I J).2∉zI g∧((eh g I J).1.1-(eh g I J).2.1).natAbs+((eh g I J).1.2-(eh g I J).2.2).natAbs=1∧((eh g I J).1.1-I).natAbs≤1∧(eh g I J).1.2=J):=⟨fun {g} {I} {J} c b=>by
 have a:¬((I-1,J)∈zI g∧(I+1,J)∈zI g∧(I-1,J-1)∈zI g∧(I-1,J+1)∈zI g∧(I,J-1)∈zI g∧(I,J+1)∈zI g∧(I+1,J-1)∈zI g∧(I+1,J+1)∈zI g):=by
  rintro⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  have hs:bX g (I,J)=true:=by simp only[bX,jz,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,mr,←jU,v7];exact⟨⟨h3,h1,h4⟩,⟨h5,c,h6⟩,⟨h7,h2,h8⟩⟩
  rw[hs] at b;cases b
 have e1:(I-(I-1)).natAbs=1:=by rw[sub_sub_cancel];rfl
 have e2:(I-(I+1)).natAbs=1:=by rw[sub_add_cancel_left];rfl
 have e3:((I-1)-I).natAbs≤1:=by rw[sub_right_comm,sub_self,zero_sub];exact le_rfl
 have e4:((I+1)-I).natAbs≤1:=by rw[jV];exact le_rfl
 have e5:(J-(J-1)).natAbs=1:=by rw[sub_sub_cancel];rfl
 have e6:(J-(J+1)).natAbs=1:=by rw[sub_add_cancel_left];rfl
 have n1:(0:ℕ)≤1:=Nat.zero_le 1
 unfold eh
 by_cases h1:(I-1,J)∈zI g;swap
 · rw[if_pos h1];exact⟨c,h1,by rw[sub_self,e1];rfl,by rw[sub_self];exact n1,rfl⟩
 · rw[if_neg (not_not.mpr h1)];by_cases h2:(I+1,J)∈zI g;swap
   · rw[if_pos h2];exact⟨c,h2,by rw[sub_self,e2];rfl,by rw[sub_self];exact n1,rfl⟩
   · rw[if_neg (not_not.mpr h2)];by_cases h3:(I-1,J-1)∈zI g;swap
     · rw[if_pos h3];exact⟨h1,h3,by rw[sub_self,e5];rfl,e3,rfl⟩
     · rw[if_neg (not_not.mpr h3)];by_cases h4:(I-1,J+1)∈zI g;swap
       · rw[if_pos h4];exact⟨h1,h4,by rw[sub_self,e6];rfl,e3,rfl⟩
       · rw[if_neg (not_not.mpr h4)];by_cases h5:(I,J-1)∈zI g;swap
         · rw[if_pos h5];exact⟨c,h5,by rw[sub_self,e5];rfl,by rw[sub_self];exact n1,rfl⟩
         · rw[if_neg (not_not.mpr h5)];by_cases h6:(I,J+1)∈zI g;swap
           · rw[if_pos h6];exact⟨c,h6,by rw[sub_self,e6];rfl,by rw[sub_self];exact n1,rfl⟩
           · rw[if_neg (not_not.mpr h6)];by_cases h7:(I+1,J-1)∈zI g;swap
             · rw[if_pos h7];exact⟨h2,h7,by rw[sub_self,e5];rfl,e4,rfl⟩
             · rw[if_neg (not_not.mpr h7)];exact⟨h2,fun h8=>a ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩,by rw[sub_self,e6];rfl,e4,rfl⟩⟩
def bZ:ℕ→ Finset (ℤ×ℤ)
|0=>∅
|1=>(zI 1).filter (fun p=>bX 1 p)
|g+2=>(zI (g+2)).filter
    (fun p=>bX (g+2) p && !bX (g+1) (p.1/5,p.2/5))
def zP(k:ℕ)(p:ℤ×ℤ):Fin (4*7^(k-1)):=match k with
|0=>l8 0
|1=>l8 0
|g+2=>
    let ep:=eh (g+1) (p.1/5) (p.2/5)
    kJ (g+1) ep.1 ep.2
def eV(x lo hi:ℤ):ℤ:=min (max x lo) hi
def em(k:ℕ)(p:ℤ×ℤ):List (ℤ×ℤ):=match k with
|0=>[p]
|1=>cF (d7 p.1 2 p.2) (d6 2 p.2 1)
|g+2=>
    let I:=p.1/5;let J:=p.2/5;let cx:=eV p.1 (5*I+1) (5*I+3);let cy:=eV p.2 (5*J+1) (5*J+3);let r:=zi (g+1) (zP (g+2) p)
    cF
     (cF (cF (d7 p.1 cx p.2) (d6 cx p.2 cy)) (d7 cx r.1 cy))
     (d6 r.1 cy r.2)
lemma ju{g:ℕ}{p:ℤ×ℤ}(hp:p∈bZ (g+2)):(zC (g+1) (zP (g+2) p)).2=p.2/5∧((zC (g+1) (zP (g+2) p)).1-p.1/5).natAbs≤1∧zC (g+1) (zP (g+2) p)∈zI (g+1):=by
 simp only[bZ,fH,Bool.and_eq_true,Bool.not_eq_true'] at hp;have a:=(l9.1 hp.2.1).1;obtain⟨he1,he2,he3,he4,he5⟩:=rP.1 a hp.2.2;have hf:=(rS.1 he1 he2 he3).1;simp only[zP,hf];exact⟨he5,he4,he1⟩
lemma mV(g:ℕ)(a:Fin (4*7^g)):5*(zC g a).1+1≤(zi g a).1∧(zi g a).1≤5*(zC g a).1+3∧5*(zC g a).2+1≤(zi g a).2∧(zi g a).2≤5*(zC g a).2+3:=by
 rw[fw];simp only[zC];obtain⟨px,py,d⟩:=zf g a
 (rcases be d with rfl|rfl|rfl|rfl)<;>simp only[z1,zO,pow_one,zn,zk]<;>omega
def rN:pL (∀(g:ℕ)(a:Fin (4*7^g)),((zC g a).1:ℝ)-1≤(5:ℝ)^g*(bv g a) 0∧(5:ℝ)^g*(bv g a) 0≤((zC g a).1:ℝ)+2∧((zC g a).2:ℝ)-1≤(5:ℝ)^g*(bv g a) 1∧(5:ℝ)^g*(bv g a) 1≤((zC g a).2:ℝ)+2):=⟨fun g a=>by
 have c:(5:ℝ)^g≠0:=dZ g;simp only[zC,bv,bq,zY,zW];have b:∀ z:ℝ,(5:ℝ)^g*(z*((5:ℝ)^g)⁻¹)=z:=fun z=>by
  rw[gG z,←gY,j6 c,g7]
 rw[b,b];have f:min (1:ℤ) 0=0:=rfl;have e:min (-1:ℤ) 0= -1:=rfl;obtain⟨px,py,d⟩:=zf g a;have q0(p:ℝ){v:ℝ}(p1:(0:ℝ)≤ v)(p2:v≤1):p-1≤ p+v∧p+v≤ p+2:=⟨(jQ p uZ).trans (u8 p1),bB (p2.trans er) p⟩;have q1(p:ℝ){v:ℝ}(p1:(0:ℝ)≤ v)(p2:v≤1):p-1≤ p+-(v)∧p+-(v)≤ p+2:=by{simp only[←jU];exact⟨sub_le_sub_left p2 p,(jQ p p1).trans (u8 aV.le)⟩};have q2(p:ℝ){v:ℝ}(p1:(0:ℝ)≤ v)(p2:v≤1):p+-1-1≤ p+v∧p+v≤ p+-1+2:=⟨by rw[←jU];exact(jQ _ uZ).trans (q0 p p1 p2).1,by rw[g9,show (-1:ℝ)+2=1 by norm_num];exact bB p2 p⟩;have q3(p:ℝ){v:ℝ}(p1:(0:ℝ)≤ v)(p2:v≤1):p+-1-1≤ p+-(v)∧p+-(v)≤ p+-1+2:=⟨by simp only[←jU];exact(jQ _ uZ).trans (sub_le_sub_left p2 p),by rw[←jU,g9];exact(jQ p p1).trans (u8 (by norm_num:(0:ℝ)≤ -1+2))⟩;have h7:(0:ℝ)≤7/20∧(7:ℝ)/20≤1:=by{norm_num};have y21:(1:ℝ)/2≤1:=by{norm_num};(rcases be d with rfl|rfl|rfl|rfl)<;>simp only[z1,zn,zk,f,e,min_self,neg_zero,neg_neg,add_neg_cancel_right,gM,gK,gJ,gL,g8,gU,mul_neg,v7]
 exacts[⟨(q0 _ cL.le y21).1,(q0 _ cL.le y21).2,q1 _ h7.1 h7.2⟩,⟨(q2 _ h7.1 h7.2).1,(q2 _ h7.1 h7.2).2,q0 _ cL.le y21⟩,⟨(q3 _ cL.le y21).1,(q3 _ cL.le y21).2,q2 _ h7.1 h7.2⟩,⟨(q1 _ h7.1 h7.2).1,(q1 _ h7.1 h7.2).2,q3 _ cL.le y21⟩]⟩
def rM:pL (∀(g:ℕ)(a:Fin (4*7^g)),((zC g a).1:ℝ)≤(5:ℝ)^g*(bq g (zf g a) 0 0) 0∧(5:ℝ)^g*(bq g (zf g a) 0 0) 0≤((zC g a).1:ℝ)+1∧((zC g a).2:ℝ)≤(5:ℝ)^g*(bq g (zf g a) 0 0) 1∧(5:ℝ)^g*(bq g (zf g a) 0 0) 1≤((zC g a).2:ℝ)+1):=⟨fun g a=>by
 have c:(5:ℝ)^g≠0:=dZ g;simp only[zC,bq,zY,zW];have b:∀ z:ℝ,(5:ℝ)^g*(z*((5:ℝ)^g)⁻¹)=z:=fun z=>by
  rw[gG z,←gY,j6 c,g7]
 rw[b,b];have f:min (1:ℤ) 0=0:=rfl;have e:min (-1:ℤ) 0= -1:=rfl;obtain⟨px,py,d⟩:=zf g a;have q0(p:ℝ):p≤ p∧p≤ p+1:=⟨le_rfl,u8 uZ⟩;have q1(p:ℝ):p+-1≤ p∧p≤ p+-1+1:=⟨add_le_of_nonpos_right (neg_nonpos.mpr uZ),(neg_add_cancel_right p 1).symm.le⟩;(rcases be d with rfl|rfl|rfl|rfl)<;>simp only[z1,zn,zk,f,e,min_self,neg_zero,neg_neg,gM,gK,gJ,gL,g8,gU,mul_neg,v7,add_neg_cancel_right]
 exacts[⟨(q0 _).1,(q0 _).2,q0 _⟩,⟨(q1 _).1,(q1 _).2,q0 _⟩,⟨(q1 _).1,(q1 _).2,q1 _⟩,⟨(q0 _).1,(q0 _).2,q1 _⟩]⟩
lemma mU{k:ℕ}{I J:ℤ}(h:(I,J)∈zI k){x y:ℤ}
 (d:5*I+1≤ x)(c:x≤5*I+3)(b:5*J+1≤ y)(a:y≤5*J+3):bX (k+1) (x,y)=true:=by
 rw[eE.1];intro dx hdx1 hdx2 dy hdy1 hdy2;refine eD ?_
 rwa[show (x+dx)/5=I by omega,show (y+dy)/5=J by omega]
lemma ga{k:ℕ}{p:ℤ×ℤ}(hp:p∈bZ k):1≤ k∧bX k p=true:=by
 cases k with
|zero=>simp[bZ] at hp
|succ m=>
    cases m with
   |zero=>exact⟨le_rfl,(fH.mp hp).2⟩
   |succ g=>
       simp only[bZ,fH,Bool.and_eq_true] at hp;exact⟨by omega,hp.2.1⟩
def mT:pL (∀{g al:ℕ},al+2≤ g+2 → ∀(a8 a9:ℤ)(zc yc:ℝ),((a8:ℝ)-1/4)/(5:ℝ)^(g+2)< zc → zc<((a8:ℝ)+5/4)/(5:ℝ)^(g+2) → ((a9:ℝ)-1/4)/(5:ℝ)^al < zc → zc<((a9:ℝ)+5/4)/(5:ℝ)^al → (((a8/5:ℤ):ℝ)-1)/(5:ℝ)^(g+1)< yc → yc<(((a8/5:ℤ):ℝ)+2)/(5:ℝ)^(g+1) → ((a9:ℝ)-1)/(5:ℝ)^al < yc∧yc<((a9:ℝ)+2)/(5:ℝ)^al):=⟨fun {g} {al} _ a8 a9 zc yc u1 u2 v1 v2 w1 w2=>by
 have c:(0:ℝ)<(5:ℝ)^(g+2):=ao (g+2);have b:(0:ℝ)<(5:ℝ)^(g+1):=ao (g+1);have d:(0:ℝ)<(5:ℝ)^al:=ao al;have e:5*(5:ℝ)^al≤(5:ℝ)^(g+1):=by rw[gG,←gE];exact uM cV (by omega)
 have l:(5:ℝ)*((a8/5:ℤ):ℝ)≤ a8 :=by exact_mod_cast (by omega:5*(a8/5)≤ a8)
 have j:(a8:ℝ)≤5*((a8/5:ℤ):ℝ)+4:=by exact_mod_cast (by omega:a8≤5*(a8/5)+4)
 rw[uG c,gE] at u1;rw[uH c,gE] at u2;rw[uG b] at w1;rw[uH b] at w2;have z1:((a8/5:ℤ):ℝ)-1/20< zc*(5:ℝ)^(g+1):=by{have q:=(u6 l _).trans_lt u1;rw[←gY,gG _ (5:ℝ)] at q;exact lt_of_eq_of_lt (by ring) ((div_lt_iff₀' aB).mpr q)}
 have z2:zc*(5:ℝ)^(g+1)<((a8/5:ℤ):ℝ)+21/20:=by{have q:=u2.trans_le (bo j _);rw[←gY,gG _ (5:ℝ)] at q;exact((lt_div_iff₀' aB).mpr q).trans_eq (by ring)}
 have i: |yc-zc| <(3:ℝ)/(5:ℝ)^(g+1):=abs_lt.mpr ⟨by rw[←neg_div,uG b,sub_mul];exact uX (jP.mp (by ring_nf;norm_num)) (sub_lt_sub w1 z2),by rw[uH b,sub_mul];exact(sub_lt_sub w2 z1).trans_le (jP.mp (by ring_nf;norm_num))⟩;have f:(3:ℝ)/(5:ℝ)^(g+1)≤(3/4:ℝ)/(5:ℝ)^al :=by rw[div_le_div_iff₀ b d];have r1:(3:ℝ)*(5:ℝ)^al≤(3/4)*(5*(5:ℝ)^al):=by{rw[show (3:ℝ)*(5:ℝ)^al=(3/4)*(5*(5:ℝ)^al)-(3/4)*(5:ℝ)^al by ring];exact jQ _ (uN (by norm_num) d.le)};exact r1.trans (yM e (by norm_num))
 have hd:=abs_lt.mp (i.trans_le f)
 exact⟨by rw[show ((a9:ℝ)-1)/(5:ℝ)^al=((a9:ℝ)-1/4)/(5:ℝ)^al-(3/4)/(5:ℝ)^al by ring];exact (by have:=add_lt_add v1 hd.1;rwa[←jU,add_sub_cancel] at this),by rw[show ((a9:ℝ)+2)/(5:ℝ)^al=((a9:ℝ)+5/4)/(5:ℝ)^al+(3/4)/(5:ℝ)^al by ring];exact (by have:=add_lt_add v2 hd.2;rwa[add_sub_cancel] at this)⟩⟩
lemma pJ{az al:ℕ}{aA aQ:ℤ×ℤ}
 (b:aA∈bZ az)(e:aQ∈bZ al)
 (h:(zb az aA.1 aA.2∩zb al aQ.1 aQ.2).Nonempty):az≤ al+1:=by
 obtain⟨z,hz1,hz2⟩:=h;have d:=(ga e).2
 by_contra bb
 obtain⟨g,rfl⟩:∃ g,az=g+2:=⟨az - 2,(by omega)⟩
 have f:bX (g+1) (aA.1/5,aA.2/5)=false:=by
  simp only[bZ,fH,Bool.and_eq_true,Bool.not_eq_true'] at b;exact b.2.2
 have c:al+2≤ g+2:=by omega
 have a:cR (g+1) (aA.1/5) (aA.2/5)⊆zo (g+1):=fun y hy=>by
  refine eo (by omega:al≤ g+1) (la.1 d ?_)
  rcases mT.1 c aA.1 aQ.1 (z 0) (y 0) hz1.1 hz1.2.1 hz2.1 hz2.2.1 hy.1 hy.2.1 with
   ⟨c1,c2⟩
  rcases mT.1 c aA.2 aQ.2 (z 1) (y 1) hz1.2.2.1 hz1.2.2.2 hz2.2.2.1 hz2.2.2.2
   hy.2.2.1 hy.2.2.2 with ⟨c3,c4⟩
  exact⟨c1,c2,c3,c4⟩
 exact Bool.false_ne_true (f.symm.trans (n0.1 a))
lemma l7{k:ℕ}(a:Fin (4*7^(k-1)))
 {x:E2}(hk:1≤ k)(d:x∈za)
 (f: |(5:ℝ)^k*x 0-5*((zC (k-1) a).1:ℝ)| ≤15)
 (e: |(5:ℝ)^k*x 1-5*((zC (k-1) a).2:ℝ)| ≤15):x∈zF k:=by
 refine⟨d,bv (k-1) a,lV (k-1) a,?_⟩
 have b:(0:ℝ)<(5:ℝ)^k:=ao k;have he:=rN.1 (k-1) a;have c:(5:ℝ)^k=(5:ℝ)^(k-1)*5:=by rw[←gE,Nat.sub_add_cancel hk]
 refine max_le ((v0 b).mpr ?_) ((v0 b).mpr ?_)
 · rw[←uW b,←abs_mul,sub_mul,gG (x 0),gG ((bv _ _) 0)]
   have h1:=abs_le.mp f;have hz:(5:ℝ)^k*(bv (k-1) a) 0=5*((5:ℝ)^(k-1)*(bv (k-1) a) 0):=by rw[c];ring
   rw[hz];exact abs_le.mpr ⟨gF (jP.mp (by ring_nf;norm_num)) (uC (add_le_of_le_sub_right h1.1) (yM he.2.1 aB.le)),(uC (sub_le_iff_le_add.mp h1.2) (yM he.1 aB.le)).trans (jP.mp (by ring_nf;norm_num))⟩
 · rw[←uW b,←abs_mul,sub_mul,gG (x 1),gG ((bv _ _) 1)]
   have h1:=abs_le.mp e;have hz:(5:ℝ)^k*(bv (k-1) a) 1=5*((5:ℝ)^(k-1)*(bv (k-1) a) 1):=by rw[c];ring
   rw[hz];exact abs_le.mpr ⟨gF (jP.mp (by ring_nf;norm_num)) (uC (add_le_of_le_sub_right h1.1) (yM he.2.2.2 aB.le)),(uC (sub_le_iff_le_add.mp h1.2) (yM he.2.2.1 aB.le)).trans (jP.mp (by ring_nf;norm_num))⟩
lemma mS{p:ℤ×ℤ}(hp:p∈bZ 1):1≤ p.1∧p.1≤3∧1≤ p.2∧p.2≤3:=by
 obtain⟨h0,dm,ja,fN,lZ⟩:=l9.1 (ga hp).2;simp only[zI,fS,Prod.mk.injEq] at h0 dm ja fN lZ;omega
def pH:pL (∀{k:ℕ}{p:ℤ×ℤ}{x:E2},p∈bZ k → x∈zb k p.1 p.2 → zK x (bq (k-1) (zf (k-1) (zP k p)) 0 0)≤3/(5:ℝ)^(k-1)):=⟨fun {k} {p} {x} hp hx=>by
 have hk:=(ga hp).1;have a:(0:ℝ)<(5:ℝ)^k:=ao k;have b:(5:ℝ)^k=5*(5:ℝ)^(k-1):=by rw[gG,←gE,Nat.sub_add_cancel hk]
 have hb:=rM.1 (k-1) (zP k p);have c:((zC (k-1) (zP k p)).1-p.1/5).natAbs≤1∧(zC (k-1) (zP k p)).2=p.2/5:=by
  cases k with
 |zero=>omega
 |succ m=>
     cases m with
    |zero=>
        have:=mS hp
        change ((0:ℤ)-p.1/5).natAbs≤1∧(0:ℤ)=p.2/5;rw[cC (I:=0) (by omega) (by omega),cC (I:=0) (x:=p.2) (by omega) (by omega)];exact⟨Nat.zero_le 1,rfl⟩
    |succ g=>
        obtain⟨h1,h2,_⟩:=ju hp;exact⟨h2,h1⟩
 set A:=(zC (k-1) (zP k p)).1;set B:=(zC (k-1) (zP k p)).2;have h:(5:ℝ)*A-5≤ p.1:=by exact_mod_cast (gn c.1).1
 have f:(p.1:ℝ)≤5*A+9:=by exact_mod_cast (gn c.1).2
 have e:(5:ℝ)*B≤ p.2:=by exact_mod_cast (c.2▸(e9 p.2).1)
 have d:(p.2:ℝ)≤5*B+4:=by exact_mod_cast (c.2▸(e9 p.2).2)
 simp only[zb,vP,uG a,uH a,gG (x _)] at hx;set z:=bq (k-1) (zf (k-1) (zP k p)) 0 0;rw[show (3:ℝ)/(5:ℝ)^(k-1)=15/(5:ℝ)^k by rw[b];ring];refine max_le ((v0 a).mpr ?_) ((v0 a).mpr ?_)
 · rw[←uW a,←abs_mul,sub_mul,gG (x 0),gG (z 0)]
   have j:(5:ℝ)^k*z 0=5*((5:ℝ)^(k-1)*z 0):=by rw[b];ring
   rw[j];exact abs_le.mpr ⟨gF (jP.mp (by ring_nf;norm_num)) (uC ((u6 h _).trans hx.1.le) (yM hb.2.1 aB.le)),(uC (hx.2.1.le.trans (bo f _)) (yM hb.1 aB.le)).trans (jP.mp (by ring_nf;norm_num))⟩
 · rw[←uW a,←abs_mul,sub_mul,gG (x 1),gG (z 1)]
   have i:(5:ℝ)^k*z 1=5*((5:ℝ)^(k-1)*z 1):=by rw[b];ring
   rw[i];exact abs_le.mpr ⟨gF (jP.mp (by ring_nf;norm_num)) (uC ((u6 e _).trans hx.2.2.1.le) (yM hb.2.2.2 aB.le)),(uC (hx.2.2.2.le.trans (bo d _)) (yM hb.2.2.1 aB.le)).trans (jP.mp (by ring_nf;norm_num))⟩⟩
def nM:pL (∀{x I:ℤ},5*I≤ x → x≤5*I+4 → 5*I+1≤ eV x (5*I+1) (5*I+3)∧eV x (5*I+1) (5*I+3)≤5*I+3∧(eV x (5*I+1) (5*I+3)-x).natAbs≤1):=⟨fun {x} {I} _ _=>by
 dsimp only[eV];by_cases h1:x≤5*I+1
 · rw[max_eq_right h1,min_eq_left (by omega)];exact⟨le_rfl,by omega,dc 1 rfl (by omega) (by omega)⟩
 · rw[max_eq_left (le_of_not_ge h1)];by_cases h2:x≤5*I+3
   · rw[min_eq_left h2];exact⟨by omega,h2,dc 1 rfl (by omega) (by omega)⟩
   · rw[min_eq_right (le_of_not_ge h2)];exact⟨by omega,le_rfl,dc 1 rfl (by omega) (by omega)⟩⟩
def p6:pL (∀(g:ℕ)(p:ℤ×ℤ),p∈bZ (g+2) → (em (g+2) p).head?=some p∧(em (g+2) p).getLast?=some (zi (g+1) (zP (g+2) p))∧(em (g+2) p).length≤12∧zv (em (g+2) p)∧∀ q∈em (g+2) p,closure (ze (g+2) q.1 q.2)⊆za∧(q.1-p.1).natAbs≤15∧(q.2-p.2).natAbs≤15∧ze (g+2) q.1 q.2⊆zF (g+2)):=⟨fun g p hp=>by
 have hs:=(ga hp).2;obtain⟨sD,_,_,fN,lZ⟩:=l9.1 hs;obtain⟨hin2,hin1,hinG⟩:=ju hp;set I:=p.1/5;set J:=p.2/5;set cx:=eV p.1 (5*I+1) (5*I+3);set cy:=eV p.2 (5*J+1) (5*J+3);set a:=zP (g+2) p;set r:=zi (g+1) a;set A:=(zC (g+1) a).1;obtain⟨d1,d2,h3,h4⟩:=mV (g+1) a;have v1:5*J+1≤ r.2:=hin2▸h3;have v2:r.2≤5*J+3:=hin2▸h4;obtain⟨aL,aR⟩:=fk 1 rfl hin1;obtain⟨p1L,p1R⟩:=e9 p.1;obtain⟨p2L,p2R⟩:=e9 p.2;obtain⟨o1,o2,o3⟩:=nM.1 p1L p1R;obtain⟨n1,n2,n3⟩:=nM.1 p2L p2R;obtain⟨w1a,w1b,w1c,w1d,w1e⟩:=jw.1 p.1 cx p.2;obtain⟨w2a,w2b,w2c,w2d,w2e⟩:=jv.1 cx p.2 cy;obtain⟨w3a,w3b,w3c,w3d,w3e⟩:=jw.1 cx r.1 cy;obtain⟨w4a,w4b,w4c,w4d,w4e⟩:=jv.1 r.1 cy r.2;obtain⟨u1a,u1b,u1c,u1d,u1e⟩:=hP.1 w1a w1b w1d w2a w2b w2d;obtain⟨u2a,u2b,u2c,u2d,u2e⟩:=hP.1 u1a u1b u1d w3a w3b w3d;obtain⟨u3a,u3b,u3c,u3d,u3e⟩:=hP.1 u2a u2b u2d w4a w4b w4d;have j:(em (g+2) p).length≤12:=by change (cF _ _).length≤12;rw[u3c,u2c,u1c,w1c,w2c,w3c,w4c];have l3:(r.1-cx).natAbs≤7:=dc 7 rfl (by linarith) (by linarith);have l4:(r.2-cy).natAbs≤2:=dc 2 rfl (by linarith) (by linarith);have L (a b c d:ℕ)(h1:a≤1)(h2:b≤1)(h3:c≤7)(h4:d≤2):((a+1+(b+1)-1)+(c+1)-1)+(d+1)-1≤12:=by{omega};exact L _ _ _ _ o3 n3 l3 l4
 refine⟨u3a,u3b,j,u3d,fun q hq=>?_⟩;clear w1a w1b w1c w1d w2a w2b w2c w2d w3a w3b w3c w3d w4a w4b w4c w4d u1a u1b u1c u1d u2a u2b u2c u2d u3a u3b u3c u3d j
 have xA1:5*A-5≤5*I:=by{linarith};have xA2:5*I+4≤5*A+9:=by{linarith};have pA1:=xA1.trans p1L;have pA2:=p1R.trans xA2;have cA1:=(xA1.trans (wL uZ)).trans o1;have cA2:=o2.trans ((Int.add_le_add_left (by norm_num:(3:ℤ)≤4) _).trans xA2);have yJ1:5*J≤ cy:=(wL uZ).trans n1;have yJ2:cy≤5*J+4:=n2.trans (Int.add_le_add_left (by norm_num) _)
 have e:bX (g+2) (cx,p.2)=true:=by
  rw[eE.1];intro dx x1 x2 dy y1 y2;refine eD ?_;dsimp only;rw[cC (x:=cx+dx) (I:=I) (by linarith) (by linarith)]
  by_cases hd:(p.2+dy)/5=J
  · rwa[hd]
  · by_cases h0:p.2≤5*J
    · have ep:p.2=5*J:=gD h0 p2L;rw[cC (I:=J-1) (by linarith) (by by_contra w;exact hd (cC (by linarith) (by linarith)))];exact fN (by rw[ep,Int.mul_emod_right])
    · have ep:p.2=5*J+4:=gD p2R (by by_contra w;exact hd (cC (by linarith) (by linarith)));rw[cC (I:=J+1) (by by_contra w;exact hd (cC (by linarith) (by linarith))) (by linarith)];exact lZ (by rw[ep,Int.mul_add_emod_self_left];rfl)
 have b:bX (g+2) q=true∧5*A-5≤ q.1∧q.1≤5*A+9∧5*J≤ q.2∧q.2≤5*J+4:=by
  rcases u3e q hq with hq|hq
  · rcases u2e q hq with hq|hq
    · rcases u1e q hq with hq|hq
      · obtain⟨h1,h2,h3⟩:=w1e q hq;rcases nL o3 h1 h2 with hx|hx<;>[rw[show q=p from Prod.ext hx h3];rw[show q=(cx,p.2) from Prod.ext hx h3]];exacts[⟨hs,pA1,pA2,p2L,p2R⟩,⟨e,cA1,cA2,p2L,p2R⟩]
      · obtain⟨h1,h2,h3⟩:=w2e q hq;rcases nL n3 h2 h3 with hy|hy<;>[rw[show q=(cx,p.2) from Prod.ext h1 hy];rw[show q=(cx,cy) from Prod.ext h1 hy]];exacts[⟨e,cA1,cA2,p2L,p2R⟩,⟨mU sD o1 o2 n1 n2,cA1,cA2,yJ1,yJ2⟩]
    · obtain⟨h1,h2,h3⟩:=w3e q hq;have qL:=(min_le_min o1 d1).trans h1;have qR:=h2.trans (max_le_max o2 d2)
      rcases le_total I A with h|h
      · rw[min_eq_left (by linarith)] at qL;rw[max_eq_right (by linarith)] at qR;refine⟨?_,(xA1.trans (wL uZ)).trans qL,qR.trans (Int.add_le_add_left (by norm_num) _),h3▸yJ1,h3▸yJ2⟩
        rw[eE.1];intro dx x1 x2 dy y1 y2;refine eD ?_;dsimp only;rw[cC (x:=q.2+dy) (I:=J) (by linarith) (by linarith)];by_cases hd:(q.1+dx)/5=I
        · rwa[hd]
        · rw[cC (x:=q.1+dx) (I:=A) (by by_contra w;exact hd (cC (by linarith) (by linarith))) (by linarith),←hin2,Prod.mk.eta];exact hinG
      · rw[min_eq_right (by linarith)] at qL;rw[max_eq_left (by linarith)] at qR;refine⟨?_,(by linarith:5*A-5≤5*A+1).trans qL,qR.trans ((Int.add_le_add_left (by norm_num) _).trans xA2),h3▸yJ1,h3▸yJ2⟩
        rw[eE.1];intro dx x1 x2 dy y1 y2;refine eD ?_;dsimp only;rw[cC (x:=q.2+dy) (I:=J) (by linarith) (by linarith)];by_cases hd:(q.1+dx)/5=I
        · rwa[hd]
        · rw[cC (x:=q.1+dx) (I:=A) (by linarith) (by by_contra w;exact hd (cC (by linarith) (by linarith))),←hin2,Prod.mk.eta];exact hinG
  · rcases q with ⟨qx,qy⟩;obtain⟨h1,h2,h3⟩:=w4e (qx,qy) hq;dsimp only at h1 h2 h3 ⊢;have l1:=(le_min n1 v1).trans h2;have l2:=h3.trans (max_le n2 v2);have f:(A,J)∈zI (g+1):=by{rcases hc:zC (g+1) a with ⟨ca,cb⟩;have e1:ca=A:=gW Prod.fst hc.symm;have e2:cb=J:=(gW Prod.snd hc.symm).trans hin2;rwa[hc,e1,e2] at hinG};have u:bX (g+2) (qx,qy)=true:=mU (k:=g+1) (I:=A) (J:=J) f (x:=qx) (y:=qy) (by rw[h1];exact d1) (by rw[h1];exact d2) l1 l2;exact⟨u,by linarith[h1,d1],by linarith[h1,d2],by linarith[l1],by linarith[l2]⟩
 have s:closure (ze (g+2) q.1 q.2)⊆za:=(ho.1 _ _ _).trans ((la.1 b.1).trans (vO zo (g+2)));obtain⟨_,x1,x2,y1,y2⟩:=b;refine⟨s,dc 15 rfl (by linarith) (by linarith),dc 15 rfl (by linarith) (by linarith),fun x hx=>?_⟩;have m:=ao (g+2);have t:=hx;simp only[ze,vP,uG m,uH m,gG (x _)] at t;have qa:(5:ℝ)*A-5≤ q.1:=by exact_mod_cast x1
 have z:(q.1:ℝ)≤5*A+9:=by exact_mod_cast x2
 have y:(5:ℝ)*J≤ q.2:=by exact_mod_cast y1
 have w:(q.2:ℝ)≤5*J+4:=by exact_mod_cast y2
 have B(u C p0 a0 b0:ℝ)(r1:5*C-a0≤ p0)(r2:p0≤5*C+b0)(s1:p0< u)(s2:u< p0+1)(e1:(-15:ℝ)≤ -a0)(e2:b0+1≤15):|u-5*C| ≤15:=abs_le.mpr ⟨e1.trans (by have r:=u6 (r1.trans s1.le) (5*C);rwa[show 5*C-a0-5*C= -a0 by ring] at r),gF (by have r:=u6 (s2.le.trans (bo r2 1)) (5*C);rwa[show 5*C+b0+1-5*C=b0+1 by ring] at r) e2⟩;refine l7 (k:=g+2) a (vK _) (s (yB hx)) (B _ A q.1 5 9 qa z t.1 t.2.1 (by norm_num) (by norm_num)) ?_
 change |(5:ℝ)^(g+2)*x 1-5*((zC (g+1) a).2:ℝ)| ≤15;rw[hin2];exact B _ J q.2 0 4 (by simpa using y) w t.2.2.1 t.2.2.2 (by norm_num) (by norm_num)⟩
def z0:pL (∃(e:ℕ→ Finset (ℤ×ℤ))
  (s:(k:ℕ)→ℤ×ℤ→Fin (4*7^(k-1)))
  (r:ℕ→ℤ×ℤ→ List (ℤ×ℤ))
  (C_mult C_cyc:ℕ),e 0=∅ ∧(∀ k p,p∈e k→1≤ k∧closure (zb k p.1 p.2)⊆za∧closure (ze k p.1 p.2)⊆za∧zb k p.1 p.2⊆zF k)∧(∀ x∈za,∃ k,∃ p∈e k,x∈closure (ze k p.1 p.2))∧(∀ az aA al aQ,aA∈e az→ aQ∈e al →(zb az aA.1 aA.2∩zb al aQ.1 aQ.2).Nonempty→ az≤ al+1∧al≤ az+1)∧(∀ k (x:E2),(∑ p∈e k,(zb k p.1 p.2).indicator (fun _=>(1:ℝ)) x)≤4)∧(∀ k,1≤ k→∀ v:Fin (4*7^(k-1)),((e k).filter (fun p=>s k p=v)).card≤ C_mult)∧(∀ k p q,p∈e k→ q∈e k→(zb k p.1 p.2∩zb k q.1 q.2).Nonempty→ zy (s k p) (s k q)≤ C_cyc)∧(∀ g p q,p∈e (g+2)→ q∈e (g+1)→(zb (g+2) p.1 p.2∩zb (g+1) q.1 q.2).Nonempty→ zy (s (g+2) p) (zd (s (g+1) q) 3)≤ C_cyc)∧(∀ k p,p∈e k→(r k p).head?=some p∧(r k p).getLast?=some (zi (k-1) (s k p))∧(r k p).length≤12∧zv (r k p)∧∀ q∈r k p,closure (ze k q.1 q.2)⊆za∧(q.1-p.1).natAbs≤15∧(q.2-p.2).natAbs≤15∧ze k q.1 q.2⊆zF k)):=⟨by
 have j:∀(g:ℕ) (v:Fin (4*7^g)),bq g (zf g v) 0 0∈zS g v:=fun g v=>by
  simp only[zS,vP,ej];norm_num
 have qk:=@ga;have o:=@mS;have qj:∀(k:ℕ) (v:Fin (4*7^(k-1))) (x:E2),1≤ k→ x∈za→|(5:ℝ)^k*x 0-5*((zC (k-1) v).1:ℝ)| ≤15→|(5:ℝ)^k*x 1-5*((zC (k-1) v).2:ℝ)| ≤15→x∈zF k:=fun k v x=>l7 v
 have l:∀(k:ℕ) (p:ℤ×ℤ) (x:E2),p∈bZ k→ x∈zb k p.1 p.2→ zK x (bq (k-1) (zf (k-1) (zP k p)) 0 0)≤3/(5:ℝ)^(k-1):=fun _ _ _=>pH.1;have qg:=@pJ
 refine⟨bZ,zP,em,75,686,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · intro k p hp
   obtain⟨hk,hs⟩:=qk hp
   have hm:cR k p.1 p.2⊆za:=(la.1 hs).trans (vO zo k);have qC:=(rJ.1 k p.1 p.2).trans hm
   refine⟨hk,qC,(ho.1 k p.1 p.2).trans hm,fun x hx=>?_⟩
   have w:(0:ℝ)<(5:ℝ)^k:=ao k;have qK:((zC (k-1) (zP k p)).1-p.1/5).natAbs≤1∧(zC (k-1) (zP k p)).2=p.2/5:=by
    cases k with
   |zero=>omega
   |succ m=>
       cases m with
      |zero=>
          have:=o hp
          change ((0:ℤ)-p.1/5).natAbs≤1∧(0:ℤ)=p.2/5;rw[cC (I:=0) (by omega) (by omega),cC (I:=0) (x:=p.2) (by omega) (by omega)];exact⟨Nat.zero_le 1,rfl⟩
      |succ g=>
          obtain⟨h1,h2,_⟩:=ju hp;exact⟨h2,h1⟩
   set A:=(zC (k-1) (zP k p)).1;set B:=(zC (k-1) (zP k p)).2;have qO:(5:ℝ)*A-5≤ p.1:=by exact_mod_cast (gn qK.1).1
   have qN:(p.1:ℝ)≤5*A+9:=by exact_mod_cast (gn qK.1).2
   have qM:(5:ℝ)*B≤ p.2:=by exact_mod_cast (qK.2▸(e9 p.2).1)
   have qL:(p.2:ℝ)≤5*B+4:=by exact_mod_cast (qK.2▸(e9 p.2).2)
   have qt:=hx;simp only[zb,vP,uG w,uH w,gG (x _)] at qt;exact qj k (zP k p) x hk (qC (yB hx))
    (nQ _ A p.1 5 9 qO qN qt.1 qt.2.1 (by norm_num) (by norm_num)) (nQ _ B p.2 0 4 (by simpa using qM) qL qt.2.2.1 qt.2.2.2 (by norm_num) (by norm_num))
 · intro x hx
   obtain⟨a7,hxk₀⟩:=yP.mp hx;obtain⟨ε,hε,ba⟩:=Metric.mem_nhds_iff.mp ((lj a7).mem_nhds hxk₀);obtain⟨az,hk₁⟩:=ov (4/ε);let k:=max 1 (max a7 az);have qn:1≤ k:=uF _ _;have qo:a7≤ k:=(uF _ _).trans (uR _ _);have qe:az≤ k:=(uR _ _).trans (uR _ _)
   have w:(0:ℝ)<(5:ℝ)^k:=ao k;let p:ℤ×ℤ:=(⌊(5:ℝ)^k*x 0⌋,⌊(5:ℝ)^k*x 1⌋);have qd:bX k p=true:=by
    refine n0.1 fun y hy=>eo qo (ba ?_)
    rw[mem_ball];simp only[cR,cr,vP,uG w,uH w,gG (y _)] at hy;have qU:zK y x≤2/(5:ℝ)^k:=by
     refine max_le ((v0 w).mpr ?_) ((v0 w).mpr ?_)
     · dsimp only[p] at hy;rw[←uW w,←abs_mul,sub_mul,gG (y 0),gG (x 0)];exact abs_le.mpr ⟨gF (jP.mp (by ring_nf;norm_num)) (uC hy.1.le (gH ((5:ℝ)^k*x 0)).le),(uC hy.2.1.le (floor_le ((5:ℝ)^k*x 0))).trans (jP.mp (by ring_nf;norm_num))⟩
     · dsimp only[p] at hy;rw[←uW w,←abs_mul,sub_mul,gG (y 1),gG (x 1)];exact abs_le.mpr ⟨gF (jP.mp (by ring_nf;norm_num)) (uC hy.2.2.1.le (gH ((5:ℝ)^k*x 1)).le),(uC hy.2.2.2.le (floor_le ((5:ℝ)^k*x 1))).trans (jP.mp (by ring_nf;norm_num))⟩
    have qR:4/(5:ℝ)^k < ε:=(uG w).mpr (((uG hε).mp hk₁).trans_le ((gG _ _).trans_le (yM (uM cV qe) hε.le)))
    exact((fm.1 y x).trans ((yM qU aV.le).trans_eq (by ring))).trans_lt qR
   let anc (d:ℕ):ℤ×ℤ:=(p.1/(5:ℤ)^d,p.2/(5:ℤ)^d);let ok (m:ℕ):Prop:=1≤ m∧m≤ k∧bX m (anc (k-m))=true;have qu:∃ m:ℕ,ok m:=⟨k,qn,le_rfl,by simpa[anc] using qd⟩;let qa:=Classical.decPred ok;set m:=@Nat.find ok qa qu;obtain⟨hm1,hmk,hms⟩:=@Nat.find_spec ok qa qu;have qr:∀ m:ℕ,1≤ m→ m≤ k→ bX m (anc (k-m))=true→(∀ n< m,¬ ok n)→ anc (k-m)∈bZ m:=by
    intro m hm1 hmk hms hmin
    have qA:anc (k-m)∈zI m:=by
     simpa using (eE.1 m (anc (k-m))).mp hms 0 kl kk
      0 kl kk
    rcases (by omega:m=1∨2≤ m) with rfl|hm2
    · exact fH.mpr ⟨qA,hms⟩
    · obtain⟨g,rfl⟩:∃ g,m=g+2:=⟨m-2,(by omega)⟩
      refine fH.mpr ⟨qA,?_⟩
      simp only[Bool.and_eq_true,Bool.not_eq_true']
      refine⟨hms,Bool.eq_false_iff.mpr fun htr=>hmin (g+1) (by omega) ?_⟩
      have qf:((anc (k-(g+2))).1/5,(anc (k-(g+2))).2/5)=anc (k-(g+1)):=by
       have hd:k-(g+1)=k-(g+2)+1:=by omega
       simp only[anc,hd,gE,Int.ediv_ediv_of_nonneg (pow_nonneg (by norm_num:(0:ℤ)≤5) _)]
      exact⟨by omega,(by omega),qf▸htr⟩
   have qF:anc (k-m)∈bZ m:=qr m hm1 hmk hms fun n hn=>@Nat.find_min ok qa qu n hn
   refine⟨m,anc (k-m),qF,?_⟩
   have qm:(0:ℝ)<(5:ℝ)^m:=ao m;have qB:(0:ℝ)<(5:ℝ)^(k-m):=ao (k-m);have qq:(5:ℝ)^k=(5:ℝ)^(k-m)*(5:ℝ)^m:=by rw[←pow_add,Nat.sub_add_cancel hmk]
   have z:∀(c:ℝ),((⌊(5:ℝ)^k*c⌋/(5:ℤ)^(k-m):ℤ):ℝ)/(5:ℝ)^m≤ c∧c≤(((⌊(5:ℝ)^k*c⌋/(5:ℤ)^(k-m):ℤ):ℝ)+1)/(5:ℝ)^m:=by
    intro c;set M:ℤ:=(5:ℤ)^(k-m)
    have hM:0< M:=pow_pos (by norm_num) _;set f:=⌊(5:ℝ)^k*c⌋;have qQ:M*(f/M)≤ f:=by{have:=Int.emod_nonneg f hM.ne';have:=gI f M;omega}
    have qX:f< M*(f/M+1):=by{rw[mul_add,g8];have:=Int.emod_lt_of_pos f hM;have:=gI f M;omega}
    have qz:(5:ℝ)^(k-m)*((f/M:ℤ):ℝ)≤(5:ℝ)^k*c:=(show (5:ℝ)^(k-m)*((f/M:ℤ):ℝ)≤ f by exact_mod_cast qQ).trans
      (floor_le _)
    have qy:(5:ℝ)^k*c<(5:ℝ)^(k-m)*(((f/M:ℤ):ℝ)+1):=(gH _).trans_le
      (show (f:ℝ)+1≤(5:ℝ)^(k-m)*(((f/M:ℤ):ℝ)+1) by
       exact_mod_cast (by omega:f+1≤ M*(f/M+1)))
    rw[qq,gY] at qz qy;have qZ:=le_of_mul_le_mul_left qz qB;have qY:=lt_of_mul_lt_mul_left qy qB.le;rw[uJ qm,uK qm];exact⟨qZ,qY.le⟩
   rw[wC];intro δ hδ;have qw:=z (x 0);have qv:=z (x 1);set a:ℝ:=((anc (k-m)).1:ℝ);set b:ℝ:=((anc (k-m)).2:ℝ);let t:ℝ:=min (1/2) (δ/4*(5:ℝ)^m);have qx:0< t:=lt_min cL (mul_pos (div_pos hδ cd) (ao m));have qT:t<1:=(g3 _ _).trans_lt (by norm_num);let y:=zu ((1-t)*x 0+t*((a+1/2)/(5:ℝ)^m))
    ((1-t)*x 1+t*((b+1/2)/(5:ℝ)^m))
   have qp:∀(u c:ℝ),u/(5:ℝ)^m≤ c→ c≤(u+1)/(5:ℝ)^m→(u/(5:ℝ)^m<(1-t)*c+t*((u+1/2)/(5:ℝ)^m)∧(1-t)*c+t*((u+1/2)/(5:ℝ)^m)<(u+1)/(5:ℝ)^m)∧|c-((1-t)*c+t*((u+1/2)/(5:ℝ)^m))| ≤δ/4:=by
    intro u c h1 h2;have t1:0<1-t:=jS.mpr qT;have g1:u/(5:ℝ)^m<(u+1/2)/(5:ℝ)^m:=(div_lt_div_iff_of_pos_right qm).mpr (k2 u cL);have g2:(u+1/2)/(5:ℝ)^m<(u+1)/(5:ℝ)^m:=(div_lt_div_iff_of_pos_right qm).mpr (dd (by norm_num) u)
    refine⟨⟨(by ring:(u/(5:ℝ)^m)=(1-t)*(u/(5:ℝ)^m)+t*(u/(5:ℝ)^m)).trans_lt (jY (yM h1 t1.le) (uL g1 qx)),(jY (yM h2 t1.le) (uL g2 qx)).trans_eq (by ring)⟩,?_⟩
    have eq:c-((1-t)*c+t*((u+1/2)/(5:ℝ)^m))=t*(c-(u+1/2)/(5:ℝ)^m):=by ring
    have ab: |c-(u+1/2)/(5:ℝ)^m| ≤1/(5:ℝ)^m:=abs_le.mpr
     ⟨by rw[le_sub_iff_add_le];refine gF ?_ h1;rw[show -(1/(5:ℝ)^m)+(u+1/2)/(5:ℝ)^m=(u-1/2)/(5:ℝ)^m by ring];exact(div_le_div_iff_of_pos_right qm).mpr (jQ u cL.le), by refine(u6 h2 _).trans ?_;rw[show (u+1)/(5:ℝ)^m-(u+1/2)/(5:ℝ)^m=(1/2)/(5:ℝ)^m by ring];exact(div_le_div_iff_of_pos_right qm).mpr (by norm_num)⟩
    rw[eq,abs_mul,uW qx];exact(yM ab qx.le).trans (by rw[mul_one_div,jG qm];exact uU _ _)
   obtain⟨⟨m0a,m0b⟩,d0⟩:=qp a (x 0) qw.1 qw.2;obtain⟨⟨m1a,m1b⟩,d1⟩:=qp b (x 1) qv.1 qv.2
   refine⟨y,?_,?_⟩
   · simp only[ze,vP,y,zY,zW];exact⟨m0a,m0b,m1a,m1b⟩
   · have dl:zK x y≤δ/4:=max_le (by simpa only[y,zY] using d0) (by simpa only[y,zW] using d1)
     exact((fm.1 x y).trans (yM dl aV.le)).trans_lt (by rw[show 2*(δ/4)=δ/2 by ring];exact half_lt_self hδ)
 · intro az aA al aQ hp1 hp2 bm
   exact⟨qg hp1 hp2 bm,qg hp2 hp1 (inter_comm _ _▸bm)⟩
 · intro k x
   let d:=Classical.decPred (fun p:ℤ×ℤ=>x∈zb k p.1 p.2);rw[ld (bZ k) (fun p=>zb k p.1 p.2) x d];let bD:ℤ:=⌊(5:ℝ)^k*x 0-1/4⌋;let a8:ℤ:=⌊(5:ℝ)^k*x 1-1/4⌋;have ql:@Finset.filter _ _ d (bZ k)⊆({bD,bD+1}:Finset ℤ)×ˢ({a8,a8+1}:Finset ℤ):=by
    rw[fF];intro p hp;simp only[fH,zb,vP] at hp;have w:(0:ℝ)<(5:ℝ)^k:=ao k;have qi:∀(i:ℤ) (c:ℝ),((i:ℝ)-1/4)/(5:ℝ)^k< c→ c<((i:ℝ)+5/4)/(5:ℝ)^k→ i∈({⌊(5:ℝ)^k*c-1/4⌋,⌊(5:ℝ)^k*c-1/4⌋+1}:Finset ℤ):=by
     intro i c h1 h2;rw[uG w,gG c] at h1;rw[uH w,gG c] at h2;set f:=⌊(5:ℝ)^k*c-1/4⌋
     have qW:f-1 < i:=by exact_mod_cast (show (f:ℝ)-1 < i from uX (u6 (floor_le ((5:ℝ)^k*c-1/4)) 1) (by rw[sub_sub];exact(u7 h2 _).trans_eq (by ring)))
     have qV:i< f+2:=by exact_mod_cast (show (i:ℝ)<(f:ℝ)+2 from by have q:=(u7 h1 (1/4)).trans (gH ((5:ℝ)^k*c-1/4));have r:=cf q (1/2);rw[show (i:ℝ)-1/4-1/4+1/2=i by ring,g9] at r;exact r.trans (dd (by norm_num) _))
     simp only[fI,fS];omega
    exact fQ.mpr ⟨qi p.1 (x 0) hp.2.1 hp.2.2.1,qi p.2 (x 1) hp.2.2.2.1 hp.2.2.2.2⟩
   have qs:(@Finset.filter _ _ d (bZ k)).card≤4:=by
    refine(fL ql).trans ?_
    rw[card_product];exact Nat.mul_le_mul Finset.card_le_two Finset.card_le_two
   exact_mod_cast qs
 · intro k hk v
   have ql:(bZ k).filter (fun p=>zP k p=v)⊆y3 (5*(zC (k-1) v).1-5) (5*(zC (k-1) v).1+9) ×ˢ
     y3 (5*(zC (k-1) v).2) (5*(zC (k-1) v).2+4):=by
    rw[fF];intro p hp;simp only[fH,fQ,fJ] at hp ⊢;obtain⟨hp,hidx⟩:=hp;subst hidx
    cases k with
   |zero=>omega
   |succ m=>
       cases m with
      |zero=>
          have:=o hp;change (-5≤ p.1∧p.1≤9)∧(0≤ p.2∧p.2≤4);exact⟨⟨by omega,by omega⟩,by omega,by omega⟩
      |succ g=>
          obtain⟨h1,h2,_⟩:=ju hp;exact⟨gn h2,h1.symm▸(e9 p.2).1,h1.symm▸(e9 p.2).2⟩
   refine(fL ql).trans ?_
   rw[card_product,Int.card_Icc,Int.card_Icc,ex _ 9 5,show (5*(zC (k-1) v).2+4+1-5*(zC (k-1) v).2).toNat=5 from gW Int.toNat (show 5*(zC (k-1) v).2+4+1-5*(zC (k-1) v).2=5 by ring)];exact le_rfl
 · intro k p q hp hq ⟨x,hxp,eW⟩
   have h1:=l k p x hp hxp;have h2:=l k q x hq eW;refine oC.1 (j _ _) (j _ _) ?_;calc
    zK (bq (k-1) (zf (k-1) (zP k p)) 0 0)
     (bq (k-1) (zf (k-1) (zP k q)) 0 0)
    ≤ zK x (bq (k-1) (zf (k-1) (zP k p)) 0 0)+zK x (bq (k-1) (zf (k-1) (zP k q)) 0 0):=by rw[k9 x];exact kP _ x _
    _≤3/(5:ℝ)^(k-1)+3/(5:ℝ)^(k-1):=gX h1 h2
    _≤25/(5:ℝ)^(k-1):=by rw[←add_div];exact yD (by norm_num) (ao _).le
 · intro g p q hp hq ⟨x,hxp,eW⟩
   have h1:zK x (bq (g+1) (zf (g+1) (zP (g+2) p)) 0 0)≤3/(5:ℝ)^(g+1):=l (g+2) p x hp hxp;have h2:zK x (bq g (zf g (zP (g+1) q)) 0 0)≤3/(5:ℝ)^g:=l (g+1) q x hq eW;set iq:=zP (g+1) q;set zc:=bq (g+1) (zf (g+1) (zd iq 3)) 0 0;have qc:zc∈zS (g+1) (zd iq 3):=j _ _;have h3:zK (bq g (zf g iq) 0 0) zc≤1/(5:ℝ)^g:=by
    have qb:zA g (zf g iq) zc=(2/5,1/5):=by
     have hc:zA (g+1) (zf (g+1) (zd iq 3)) zc=(0,0):=ej _ _ _ _;rw[z6,cX] at hc;simp only[bQ,Fin.isValue,Fin.coe_ofNat_eq_mod,Prod.mk.injEq] at hc;exact Prod.ext (ec (eq_add_of_sub_eq hc.1) (by norm_num)) (ec (eq_add_of_sub_eq hc.2) (by norm_num))
    rw[fc g (zf g iq),ej,qb];refine yD (by norm_num) (ao g).le
   refine oC.1 (j _ _) qc ?_
   set zp:=bq (g+1) (zf (g+1) (zP (g+2) p)) 0 0;set zq:=bq g (zf g iq) 0 0;have qS:3/(5:ℝ)^(g+1)+(3/(5:ℝ)^g+1/(5:ℝ)^g)=23/(5:ℝ)^(g+1):=by rw[gE];ring
   calc
    zK zp zc≤ zK x zp+zK x zc:=by rw[k9 x zp];exact kP zp x zc
    _≤ zK x zp+(zK x zq+zK zq zc):=add_le_add_right (kP x zq zc) _
    _≤3/(5:ℝ)^(g+1)+(3/(5:ℝ)^g+1/(5:ℝ)^g):=gX h1 (gX h2 h3)
    _=23/(5:ℝ)^(g+1):=qS
    _≤25/(5:ℝ)^(g+1):=yD (by norm_num) (ao _).le
 · intro k p hp
   cases k with
  |zero=>simp[bZ] at hp
  |succ m=>
      cases m with
     |zero=>
         have hb:=o hp;have qE:zi 0 (zP 1 p)=(2,1):=nt.1;obtain⟨a1,a2,a3,a4,a5⟩:=jw.1 p.1 2 p.2;obtain⟨b1,b2,b3,b4,b5⟩:=jv.1 2 p.2 1;obtain⟨j1,j2,j3,j4,j5⟩:=hP.1 a1 a2 a4 b1 b2 b4
         refine⟨j1,by simpa[em,qE] using j2,?_,j4,?_⟩
         · simp only[em,j3,a3,b3];have:=dc (x:=2) (y:=p.1) 1 rfl (by omega) (by omega);have:=dc (x:=1) (y:=p.2) 2 rfl (by omega) (by omega);omega
         · intro q hq
           have qh:1≤ q.1∧q.1≤3∧1≤ q.2∧q.2≤3:=by
            rcases j5 q hq with h|h
            · obtain⟨u,v,w⟩:=a5 q h;omega
            · obtain⟨w,u,v⟩:=b5 q h;omega
           have qD:=zN.1 q.1 q.2 ⟨qh.1,qh.2.1⟩ ⟨qh.2.2.1,qh.2.2.2⟩
           refine⟨qD,dc 15 rfl (by omega) (by omega),dc 15 rfl (by omega) (by omega),fun x hx=>?_⟩
           have qP:zC 0 (zP 1 p)=(0,0):=rfl;have qt:=hx;simp only[ze,vP] at qt;have qJ:(1:ℝ)≤ q.1:=by exact_mod_cast qh.1
           have qI:(q.1:ℝ)≤3:=by exact_mod_cast qh.2.1
           have qH:(1:ℝ)≤ q.2:=by exact_mod_cast qh.2.2.1
           have qG:(q.2:ℝ)≤3:=by exact_mod_cast qh.2.2.2
           have B1(u r:ℝ)(r1:1≤ r)(r2:r≤3)(u1:r/5< u)(u2:u<(r+1)/5):|(5:ℝ)^1*u-5*((0:ℤ):ℝ)| ≤15:=by rw[pow_one,gJ,gU,jJ];exact abs_le.mpr ⟨(by norm_num:(-15:ℝ)≤1).trans (r1.trans ((div_lt_iff₀' aB).mp u1).le),(((lt_div_iff₀' aB).mp u2).le.trans (bo r2 1)).trans (by norm_num)⟩
           rw[gZ,pow_one] at qt;exact qj 1 (zP 1 p) x le_rfl (qD (yB hx)) (by dsimp only;rw[qP];exact B1 _ _ qJ qI qt.1 qt.2.1) (by dsimp only;rw[qP];exact B1 _ _ qH qG qt.2.2.1 qt.2.2.2)
     |succ g=>exact p6.1 g p hp⟩
lemma p5(cx cy r:ℝ)(hr:r≠0)
 (z:E2):zg (-cx/r) (-cy/r) r⁻¹ (zg cx cy r z)=z:=dC (by simp only[kb,uV];linear_combination z 0*j6 hr) (by simp only[ka,uV];linear_combination z 1*j6 hr)
lemma p4(cx cy r:ℝ)(hr:r≠0)
 (z:E2):zg cx cy r (zg (-cx/r) (-cy/r) r⁻¹ z)=z:=dC (by simp only[kb,uV];linear_combination (z 0-cx)*j6 hr) (by simp only[ka,uV];linear_combination (z 1-cy)*j6 hr)
lemma oD(cx cy r:ℝ):Continuous (zg cx cy r):=km (yC.add (yC.mul (eL 0))) (yC.add (yC.mul (eL 1)))
def fv(cx cy r:ℝ)(hr:r≠0):E2 ≃ₜ E2 where
 toFun:=zg cx cy r
 invFun:=zg (-cx/r) (-cy/r) r⁻¹
 left_inv:=p5 cx cy r hr;right_inv:=p4 cx cy r hr
 continuous_toFun:=oD cx cy r
 continuous_invFun:=oD (-cx/r) (-cy/r) r⁻¹
def el(d j:ℕ):Set E2:=zg (((j:ℝ)+1/2)/(2:ℝ)^(d+1)) (((4:ℝ)^(d+1))⁻¹)
  (((4:ℝ)^(d+1))⁻¹/16) '' za
def dX(d j:ℕ):Set E2:=let cx:=((j:ℝ)+1/2)/(2:ℝ)^(d+1);let cy:=((4:ℝ)^(d+1))⁻¹
 cr (cx-cy/4) (cx+cy/4) (3/4*cy) (5/4*cy)
def ce(m:ℕ):ℕ:=Nat.log 2 (m+2)-1
def ek(m:ℕ):ℕ:=m+2-2^(ce m+1)
def mR:pL (∀(m:ℕ),ek m<2^(ce m+1)):=⟨fun m=>by
 have a:1≤ Nat.log 2 (m+2):=Nat.le_log_of_pow_le (by omega) (by omega);have hd:ce m+1=Nat.log 2 (m+2):=Nat.sub_add_cancel a;have c:2^(ce m+1)≤ m+2:=hd▸Nat.pow_log_le_self 2 (by omega);have b:m+2<2^(ce m+1)*2:=by
  rw[←gE,show ce m+1+1=Nat.log 2 (m+2)+1 by omega];exact Nat.lt_pow_succ_log_self (by omega) (m+2)
 have hi:ek m=m+2-2^(ce m+1):=rfl;omega⟩
def oZ:pL (∀(d:ℕ)(j:Fin (2^(d+1))),∃ m:ℕ,ce m=d∧ek m=j.val):=⟨fun d j=>by
 have h2:2≤2^(d+1):=by rw[gE];have:=Nat.one_le_pow d 2 (vK 1);omega
 let m:=2^(d+1)+j.val-2;have b:m+2=2^(d+1)+j.val:=by omega
 have c:j.val<2^(d+1):=j.isLt;have e:m+2<2^(d+1+1):=by rw[b,show 2^(d+1+1)=2^(d+1)*2 from gE 2 (d+1)];omega
 have a:Nat.log 2 (m+2)=d+1:=(Nat.log_eq_iff (.inr (by omega))).mpr ⟨by omega,e⟩;have hd:ce m=d:=by simp[ce,a]
 exact⟨m,hd,by simp[ek,hd,b]⟩⟩
def zH:pL (IsOpen zj∧IsBounded zj∧zj.Nonempty∧frontier zj=frontier ((closure zj)ᶜ)∧(∀ x:E2,x 1<0→ x∈(closure zj)ᶜ)∧(∀ t:ℝ,t∈Icc (0:ℝ) 1→ zu t 0∉(closure zj)ᶜ)∧∃(cx cy r:ℕ→ℝ) (f:ℕ→Set E2),(∀ m,0< r m∧r m≤1)∧zj=(⋃ m:ℕ,zg (cx m) (cy m) (r m) '' za)∧(∀ m,IsOpen (f m)∧closure (zg (cx m) (cy m) (r m) '' za)⊆f m∧zj∩f m=zg (cx m) (cy m) (r m) '' za)):=⟨by
 have q:∀ d j:ℕ,IsOpen (el d j):=fun d j=>(fv _ _ _ (div_pos (inv_pos.mpr (cU (d+1))) cK).ne').isOpenMap _ zh
 have e:∀ d j:ℕ,closure (el d j)⊆dX d j:=by
  intro d j x hx
  have hr:(((4:ℝ)^(d+1))⁻¹/16)≠0:=(div_pos (inv_pos.mpr (cU (d+1))) cK).ne'
  change x∈closure (fv _ _ _ hr '' za) at hx;rw[←(fv _ _ _ hr).image_closure] at hx;obtain⟨z,hz,rfl⟩:=hx;obtain⟨mj,mh,mf,me⟩:=ol z hz
  have qW:(0:ℝ)<((4:ℝ)^(d+1))⁻¹/16:=div_pos (inv_pos.mpr (cU (d+1))) cK
  change zg _ _ _ z∈cr _ _ _ _;simp only[cr,vP,kb,ka];set r0:ℝ:=((4:ℝ)^(d+1))⁻¹/16;have Q1:r0*4=((4:ℝ)^(d+1))⁻¹/4:=by{dsimp only[r0];ring};have Q2:((4:ℝ)^(d+1))⁻¹-r0*4=3/4*((4:ℝ)^(d+1))⁻¹:=by{dsimp only[r0];ring};have Q3:((4:ℝ)^(d+1))⁻¹+r0*4=5/4*((4:ℝ)^(d+1))⁻¹:=by{dsimp only[r0];ring};have N{c v:ℝ}(h:-(4:ℝ)< v):c-r0*4< c+r0*v:=by{rw[jU,←mul_neg];exact dd (uL h qW) c};have P{c v:ℝ}(h:v<4):c+r0*v< c+r0*4:=dd (uL h qW) c;exact⟨Q1▸N (uX (by norm_num:-(4:ℝ)≤ -1/3) mj),Q1▸P (uY mh (by norm_num:(4:ℝ)/3≤4)),Q2▸N (uX (by norm_num:-(4:ℝ)≤ -1/3) mf),Q3▸P (uY me (by norm_num:(4:ℝ)/3≤4))⟩
 have s:∀(d:ℕ) (j:Fin (2^(d+1))),dX d j.val⊆cr 0 1 0 1:=by
  intro d j x ⟨h1,h2,h3,h4⟩
  have l:(0:ℝ)<(2:ℝ)^(d+1):=bP (d+1);have qg:(2:ℝ)≤(2:ℝ)^(d+1):=by rw[gE];exact le_mul_of_one_le_left aV.le (uA er)
  have qC:((4:ℝ)^(d+1))⁻¹=((2:ℝ)^(d+1))⁻¹*((2:ℝ)^(d+1))⁻¹:=by rw[←mul_inv,←mul_pow];norm_num
  have qo:((4:ℝ)^(d+1))⁻¹≤(1/2)*((2:ℝ)^(d+1))⁻¹:=by
   rw[qC,one_div];exact yN
    ((inv_le_inv₀ l aV).mpr qg) (bz (bP _).le)
  have qH:((4:ℝ)^(d+1))⁻¹≤1/4:=by
   rw[one_div];exact inv_anti₀ cd (by rw[gE];exact le_mul_of_one_le_left cd.le (uA e7))
  have q2:(0:ℝ)≤ j.val:=wN _;have q1:(j.val:ℝ)+1≤(2:ℝ)^(d+1):=by exact_mod_cast j.isLt
  have qY:(1/2)*((2:ℝ)^(d+1))⁻¹≤((j.val:ℝ)+1/2)/(2:ℝ)^(d+1):=by rw[uV];exact yN (u9 q2) (bz l.le)
  have qX:((j.val:ℝ)+1/2)/(2:ℝ)^(d+1)≤1-(1/2)*((2:ℝ)^(d+1))⁻¹:=by rw[le_sub_iff_add_le,uV,←add_mul,←v0 (inv_pos.mpr l),div_inv_eq_mul,g7];exact gF (by ring_nf;exact le_rfl) q1
  have qo4:((4:ℝ)^(d+1))⁻¹/4≤1/2*((2:ℝ)^(d+1))⁻¹:=(f7 (bz (cU _).le) e7).trans qo;exact⟨(jP.mpr (qo4.trans qY)).trans_lt h1,uY h2 ((bB qo4 _).trans (le_sub_iff_add_le.mp qX)),(uN (by norm_num) (bz (cU _).le)).trans_lt h3,uY h4 ((yM qH (by norm_num)).trans (by norm_num))⟩
 have u:∀(af aw av au:ℕ),(af≠av∨aw≠au)→ Disjoint (dX af aw) (dX av au):=by
  intro af aw av au qr;rw[vJ];intro x bW dk
  by_cases hd:af=av
  · subst hd
    have hj:aw≠au :=qr.resolve_left (fun h=>h rfl);have l:(0:ℝ)<(2:ℝ)^(af+1):=bP (af+1);have qg:(2:ℝ)≤(2:ℝ)^(af+1):=by rw[gE];exact le_mul_of_one_le_left aV.le (uA er)
    have qo:((4:ℝ)^(af+1))⁻¹≤(1/2)*(1/(2:ℝ)^(af+1)):=by
     rw[show (4:ℝ)^(af+1)=(2:ℝ)^(af+1)*(2:ℝ)^(af+1) by
      rw[←mul_pow];norm_num,mul_inv,one_div,one_div]
     exact yN ((inv_le_inv₀ l aV).mpr qg) (bz (bP _).le)
    have qG:0<1/(2:ℝ)^(af+1):=f6.mpr l;have qN:((aw:ℝ)+1/2)/(2:ℝ)^(af+1)-((4:ℝ)^(af+1))⁻¹/4< x 0:=bW.1;have qM:x 0<((aw:ℝ)+1/2)/(2:ℝ)^(af+1)+((4:ℝ)^(af+1))⁻¹/4:=bW.2.1;have qL:((au:ℝ)+1/2)/(2:ℝ)^(af+1)-((4:ℝ)^(af+1))⁻¹/4< x 0:=dk.1;have qK:x 0<((au:ℝ)+1/2)/(2:ℝ)^(af+1)+((4:ℝ)^(af+1))⁻¹/4:=dk.2.1;rcases lt_or_gt_of_ne hj with h|h
    · have qv:(aw:ℝ)+1≤ au :=by exact_mod_cast h
      have q2:((4:ℝ)^(af+1))⁻¹/4+((4:ℝ)^(af+1))⁻¹/4≤1/(2:ℝ)^(af+1):=by{rw[show ((4:ℝ)^(af+1))⁻¹/4+((4:ℝ)^(af+1))⁻¹/4=(1/2)*((4:ℝ)^(af+1))⁻¹ by ring];exact(yM qo (by norm_num)).trans (by rw[←gY];exact jE qG.le (by norm_num))}
      have qz:((aw:ℝ)+1/2)/(2:ℝ)^(af+1)+1/(2:ℝ)^(af+1)≤((au:ℝ)+1/2)/(2:ℝ)^(af+1):=by rw[←add_div];exact yD (by rw[add_right_comm];exact bo qv _) l.le
      exact(uY qM (le_sub_iff_add_le.mpr ((g9 _ _ _).le.trans ((bB q2 _).trans qz)))).not_gt qL
    · have qv:(au:ℝ)+1≤ aw :=by exact_mod_cast h
      have q2:((4:ℝ)^(af+1))⁻¹/4+((4:ℝ)^(af+1))⁻¹/4≤1/(2:ℝ)^(af+1):=by{rw[show ((4:ℝ)^(af+1))⁻¹/4+((4:ℝ)^(af+1))⁻¹/4=(1/2)*((4:ℝ)^(af+1))⁻¹ by ring];exact(yM qo (by norm_num)).trans (by rw[←gY];exact jE qG.le (by norm_num))}
      have qz:((au:ℝ)+1/2)/(2:ℝ)^(af+1)+1/(2:ℝ)^(af+1)≤((aw:ℝ)+1/2)/(2:ℝ)^(af+1):=by rw[←add_div];exact yD (by rw[add_right_comm];exact bo qv _) l.le
      exact(uY qK (le_sub_iff_add_le.mpr ((g9 _ _ _).le.trans ((bB q2 _).trans qz)))).not_gt qN
  · have qh:∀ a b ak ah:ℕ,a< b→ x∈dX a ak→ x∈dX b ah→ False:=by
     intro a b ak ah hab ha hb
     have qq:(4:ℝ)*(4:ℝ)^(a+1)≤(4:ℝ)^(b+1):=by rw[gG,←gE];exact uM e7 (Nat.succ_le_succ hab)
     have qw:((4:ℝ)^(b+1))⁻¹≤(1/4)*((4:ℝ)^(a+1))⁻¹:=by
      have:=(inv_le_inv₀ (cU (b+1)) (mul_pos cd (cU (a+1)))).mpr qq
      rw[mul_inv] at this;rwa[one_div]
     have qj:(0:ℝ)<((4:ℝ)^(a+1))⁻¹:=inv_pos.mpr (cU (a+1));exact not_le_of_gt (ha.2.2.1.trans hb.2.2.2) ((yM qw (by norm_num)).trans (by rw[←gY];exact yN (by norm_num) qj.le))
    rcases lt_or_gt_of_ne hd with h|h
    · exact qh af av aw au h bW dk
    · exact qh av af au aw h dk bW
 have i:∀(d:ℕ) (j:Fin (2^(d+1))),zj∩dX d j.val=el d j.val:=by
  intro d j
  refine Subset.antisymm ?_ ?_
  · rintro x ⟨hx,qp⟩
    simp only[zj,yP] at hx;obtain⟨d',j',hxj'⟩:=hx
    by_cases qV:d'=d∧j'.val=j.val
    · rcases qV with ⟨rfl,qt⟩;rwa[←qt]
    · exfalso
      have qr:d'≠d∨j'.val≠j.val:=if h:d'=d then .inr fun k=>qV ⟨h,k⟩ else .inl h
      exact vJ.mp (u d' j'.val d j.val qr)
       (e d' j'.val (yB hxj')) qp
  · intro x hx
    exact⟨yP.mpr ⟨d,yP.mpr ⟨j,hx⟩⟩,e d j.val (yB hx)⟩
 have qc:IsOpen zj:=isOpen_iUnion fun d=>isOpen_iUnion fun j=>q d j.val
 have o:zj⊆cr 0 1 0 1:=iUnion_subset fun d=>iUnion_subset fun j=>yB.trans ((e d j.val).trans (s d j))
 have p:closure zj⊆lU 0 1 0 1:=(closure_mono o).trans (fK 0 1 0 1);have g:∀ x:E2,x 1<0→ x∈(closure zj)ᶜ :=fun x hx ch=>hx.not_ge (p ch).2.2.1
 refine⟨qc,?_,?_,?_,g,?_,?_⟩
 · rw[isBounded_iff_subset_ball (0:E2)]
   refine⟨3,fun x hx=>?_⟩
   obtain⟨h1,h2,h3,h4⟩:=o hx;rw[mem_ball,dist_zero_right]
   exact uX (mC x) (uY (uL (max_lt (abs_lt.mpr ⟨(uB vX).trans h1,h2⟩) (abs_lt.mpr ⟨(uB vX).trans h3,h4⟩)) aV) (by norm_num))
 · exact⟨_,yP.mpr ⟨0,yP.mpr
    ⟨⟨0,vK 1⟩,mem_image_of_mem _ ms⟩⟩⟩
 · have qx:interior (closure zj)=zj:=by
    refine Subset.antisymm ?_ (interior_maximal yB qc)
    intro x hx;have qJ:0≤ x 1:=(p (interior_subset hx)).2.2.1
    have qE:0< x 1:=by
     rcases eq_or_lt_of_le qJ with h0|qj
     · exfalso
       obtain⟨ε,hε,ba⟩:=Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx);let w:=zu (x 0) (-ε/3)
       have qO:w∈ball x ε:=by
        rw[mem_ball];have qS:zK w x=ε/3:=by
         simp only[zK,w,zY,zW,←h0,sub_self,abs_zero,jJ,show -ε/3= -(ε/3) by ring,abs_neg,uW (div_pos hε dw),max_eq_right (div_pos hε dw).le]
        exact uX (qS▸fm.1 w x) (by rw[show 2*(ε/3)=(2/3)*ε by ring];exact mul_lt_of_lt_one_left hε (by norm_num))
       exact g w (by simp only[w,zW];exact (neg_div (3:ℝ) ε).symm▸uB (div_pos hε dw)) (ba qO)
     · exact qj
    obtain⟨D,hD⟩:=exists_nat_gt (5/(2*x 1))
    have qn:∀ k:ℕ,(k:ℝ)≤(4:ℝ)^(k+1):=fun k=>by
     induction k with
    |zero=>norm_num
    |succ n ih=>
        rw[gE,Nat.cast_succ];exact(gX ih (uA e7)).trans (by rw[show (4:ℝ)^(n+1)*4=(4:ℝ)^(n+1)+(4:ℝ)^(n+1)*3 by ring];exact bB (le_mul_of_one_le_right (cU _).le (by norm_num)) _)
    have qi:∀(d:ℕ) (j:Fin (2^(d+1))),D≤ d→∀ y∈el d j.val,y 1≤ x 1/2:=by
     intro d j hd y hy;have q0:=(e d j.val (yB hy)).2.2.2
     have h4:5/(2*x 1)<(4:ℝ)^(d+1):=hD.trans_le ((qn D).trans (uM e7 (Nat.succ_le_succ hd)));have qw:((4:ℝ)^(d+1))⁻¹<2*x 1/5:=(inv_lt_comm₀ (cU (d+1)) (div_pos (mul_pos aV qE) aB)).mpr (by rwa[inv_div])
     exact(q0.trans (uL qw (by norm_num))).le.trans (k1 (by ring))
    let qD:Set E2:=⋃ d∈range D,⋃ j:Fin (2^(d+1)),el d j.val;have qb:x∈closure qD:=by
     rw[wC];intro ε hε;let δ:=min ε (x 1/2);have hδ:0 < δ:=lt_min hε (half_pos qE);obtain⟨y,hy,fM⟩:=wC.mp (interior_subset hx) δ hδ;have qF:x 1/2< y 1:=by
      have h1:=(abs_lt.mp ((uR |x 0-y 0| |x 1-y 1|).trans_lt ((pv x y).trans_lt fM))).2;have r:=sub_lt_comm.mp (uY h1 (uU ε (x 1/2)));rwa[sub_half] at r
     simp only[zj,yP] at hy;obtain⟨d,j,oH⟩:=hy;have qA:d< D:=by
      by_contra qy
      exact qF.not_ge (qi d j (vY qy) y oH)
     exact⟨y,yP.mpr ⟨d,yP.mpr
      ⟨fR.mpr qA,yP.mpr ⟨j,oH⟩⟩⟩,fM.trans_le (g3 _ _)⟩
    have qd:∀ n:ℕ,closure (⋃ d∈range n,⋃ j:Fin (2^(d+1)),el d j.val)=⋃ d∈range n,⋃ j:Fin (2^(d+1)),closure (el d j.val):=fun n=>by
     induction n with
    |zero=>simp
    |succ m ih=>
        rw[range_add_one,Finset.set_biUnion_insert,closure_union,closure_iUnion_of_finite,ih];simp only[Finset.set_biUnion_insert]
    rw[qd D] at qb;simp only[yP,fR] at qb;obtain⟨d,_,j,hxdj⟩:=qb;have qp:x∈dX d j.val:=e d j.val hxdj;let U:=interior (closure zj)∩dX d j.val;have qf:IsOpen U:=isOpen_interior.inter (k8 _ _ _ _);have ql:U⊆closure (el d j.val):=by
     rintro y ⟨qF,hy2⟩
     rw[←i d j];exact wC.mpr fun ε hε=>by
      rcases Metric.mem_nhds_iff.mp ((k8 _ _ _ _).mem_nhds hy2) with
       ⟨δ,hδ,hdb⟩
      rcases wC.mp (interior_subset qF) (min ε δ) (lt_min hε hδ) with
       ⟨z,hz,hzd⟩
      exact⟨z,⟨hz,hdb (Metric.mem_ball'.mpr (hzd.trans_le (uU _ _)))⟩,hzd.trans_le (g3 _ _)⟩
    have qa:x∈interior (closure (el d j.val)):=interior_maximal ql qf ⟨hx,qp⟩;have hr:(((4:ℝ)^(d+1))⁻¹/16)≠0:=(div_pos (inv_pos.mpr (cU (d+1))) cK).ne'
    change x∈interior (closure (fv _ _ _ hr '' za)) at qa;rw[←(fv _ _ _ hr).image_closure,←(fv _ _ _ hr).image_interior,pQ.1] at qa;exact yP.mpr ⟨d,yP.mpr ⟨j,qa⟩⟩
   rw[frontier_compl,frontier,frontier,closure_closure,qx,qc.interior_eq]
 · intro t ⟨ht0,ht1⟩ bl
   apply bl;rw[wC];intro ε hε;obtain⟨d,hd⟩:=exists_nat_gt (4/ε)
   have v:∀ k:ℕ,(k:ℝ)<(2:ℝ)^(k+1):=fun k=>by
    induction k with
   |zero=>norm_num
   |succ n ih=>
       rw[gE,Nat.cast_succ];exact uY (add_lt_add_of_lt_of_le ih (uA er)) (k1 (mul_two _).symm)
   have qI:(d:ℝ)<(2:ℝ)^(d+1):=v d;set M:ℕ:=2^(d+1);have qe:0< M:=Nat.pow_pos (vK 1);have qm:(0:ℝ)<(M:ℝ):=Nat.cast_pos.mpr qe;have qB:(M:ℝ)=(2:ℝ)^(d+1):=by simp[M]
   let jn:ℕ:=min (⌊t*(M:ℝ)⌋.toNat) (M-1);have qU:jn< M:=uX (uU _ _) (Nat.sub_lt qe (vK 0));let j:Fin (2^(d+1)):=⟨jn,qU⟩;have qT: |t-((j.val:ℝ)+1/2)/(2:ℝ)^(d+1)| ≤(1/2)/(2:ℝ)^(d+1):=by
    rw[←qB,v0 qm];have qs: |t-((j.val:ℝ)+1/2)/(M:ℝ)| * (M:ℝ)= |t*(M:ℝ)-((j.val:ℝ)+1/2)| :=by
     rw[←uW qm,←abs_mul,uW qm,sub_mul,j7 _ qm.ne']
    rw[qs];have qQ:0≤⌊t*(M:ℝ)⌋:=Int.floor_nonneg.mpr (uN ht0 qm.le);have qP:((⌊t*(M:ℝ)⌋.toNat:ℕ):ℝ)=(⌊t*(M:ℝ)⌋:ℝ):=by exact_mod_cast Int.toNat_of_nonneg qQ
    rcases eq_or_lt_of_le ht1 with rfl|bb
    · have qy:M-1≤⌊(1:ℝ)*(M:ℝ)⌋.toNat:=by
       rw[g7,show (M:ℝ)=((M:ℤ):ℝ) by simp,Int.floor_intCast];omega
      have qt:j.val=M-1:=min_eq_right qy;have qu:(j.val:ℝ)=(M:ℝ)-1:=by rw[qt,Nat.cast_sub qe,Nat.cast_one]
      rw[qu,g7,show (M:ℝ)-((M:ℝ)-1+1/2)=1/2 by ring];exact abs_le.mpr ⟨by norm_num,le_rfl⟩
    · have q3:⌊t*(M:ℝ)⌋<(M:ℤ):=Int.floor_lt.mpr (by simpa using mul_lt_of_lt_one_left qm bb)
      have qR:⌊t*(M:ℝ)⌋.toNat≤ M-1:=by omega
      have qu:(j.val:ℝ)=(⌊t*(M:ℝ)⌋:ℝ):=by change ((min _ _:ℕ):ℝ)=_;rw[min_eq_left qR,qP]
      rw[qu];exact abs_le.mpr ⟨by have r:=u6 (floor_le (t*(M:ℝ))) ((⌊t*(M:ℝ)⌋:ℝ)+1/2);rwa[show (⌊t*(M:ℝ)⌋:ℝ)-((⌊t*(M:ℝ)⌋:ℝ)+1/2)= -(1/2) by ring] at r,by have r:=u6 (gH (t*(M:ℝ))).le ((⌊t*(M:ℝ)⌋:ℝ)+1/2);rwa[show (⌊t*(M:ℝ)⌋:ℝ)+1-((⌊t*(M:ℝ)⌋:ℝ)+1/2)=1/2 by ring] at r⟩
   let y:=zg (((j.val:ℝ)+1/2)/(2:ℝ)^(d+1)) (((4:ℝ)^(d+1))⁻¹)
    (((4:ℝ)^(d+1))⁻¹/16) (zu (1/2) (1/2))
   refine⟨y,yP.mpr ⟨d,yP.mpr
    ⟨j,mem_image_of_mem _ ms⟩⟩,?_⟩
   have qo:((4:ℝ)^(d+1))⁻¹≤1/(2:ℝ)^(d+1):=by
    rw[one_div]
    exact(inv_le_inv₀ (cU (d+1)) (bP (d+1))).mpr
     (pow_le_pow_left₀ aV.le pX _)
   have qS:zK (zu t 0) y≤2/(2:ℝ)^(d+1):=by
    have qW:(0:ℝ)<((4:ℝ)^(d+1))⁻¹:=inv_pos.mpr (cU (d+1));have q4:(0:ℝ)<1/(2:ℝ)^(d+1):=f6.mpr (bP (d+1));refine max_le ?_ ?_
    · simp only[zY,y,kb]
      have h1:=abs_le.mp qT;rw[show (2:ℝ)/(2:ℝ)^(d+1)=2*(1/(2:ℝ)^(d+1)) by ring];rw[show (1/2:ℝ)/(2:ℝ)^(d+1)=(1/2)*(1/(2:ℝ)^(d+1)) by ring] at h1;have d0:0≤((4:ℝ)^(d+1))⁻¹/16*(1/2):=uN (div_nonneg qW.le cK.le) (by norm_num);have d1:((4:ℝ)^(d+1))⁻¹/16*(1/2)≤(3/2)*(1/(2:ℝ)^(d+1)):=(gF (k1 (by ring)) (yM qo (by norm_num:(0:ℝ)≤1/32))).trans (yN (by norm_num:(1:ℝ)/32≤3/2) q4.le);rw[←sub_sub];exact abs_le.mpr ⟨by{rw[show -(2*(1/(2:ℝ)^(d+1)))= -((1/2)*(1/(2:ℝ)^(d+1)))-(3/2)*(1/(2:ℝ)^(d+1)) by ring];exact uC h1.1 d1},(jQ _ d0).trans (h1.2.trans (yN (by norm_num:(1:ℝ)/2≤2) q4.le))⟩
    · simp only[zW,y,ka,zero_sub,abs_neg];rw[show ((4:ℝ)^(d+1))⁻¹+((4:ℝ)^(d+1))⁻¹/16*(1/2)=(33/32)*((4:ℝ)^(d+1))⁻¹ by ring,uW (mul_pos (by norm_num) qW),show (2:ℝ)/(2:ℝ)^(d+1)=2*(1/(2:ℝ)^(d+1)) by ring];exact(yM qo (by norm_num)).trans (yN (by norm_num) q4.le)
   have qZ:4/(2:ℝ)^(d+1) < ε:=by
    rw[uG (bP (d+1))];exact(gG ε _▸((uG hε).mp hd).trans (mul_lt_mul_of_pos_right qI hε))
   exact uX ((fm.1 (zu t 0) y).trans (gF (yM qS aV.le) (k1 (by ring)))) qZ
 · let cx (m:ℕ):ℝ:=((ek m:ℝ)+1/2)/(2:ℝ)^(ce m+1)
   let cy (m:ℕ):ℝ:=((4:ℝ)^(ce m+1))⁻¹;let r (m:ℕ):ℝ:=((4:ℝ)^(ce m+1))⁻¹/16;let f (m:ℕ):Set E2:=dX (ce m) (ek m)
   refine⟨cx,cy,r,f,fun m=>?_,?_,fun m=>?_⟩
   · refine⟨div_pos (inv_pos.mpr (cU _)) cK,?_⟩
     have:(1:ℝ)≤(4:ℝ)^(ce m+1):=uA e7
     have:((4:ℝ)^(ce m+1))⁻¹≤1:=f8 this
     exact(v9 this cK.le).trans (by norm_num)
   · ext x
     simp only[zj,yP];constructor
     · rintro⟨d,j,h⟩
       obtain⟨m,hmd,hmj⟩:=oZ.1 d j;exact⟨m,by simpa only[cx,cy,r,hmd,hmj] using h⟩
     · rintro⟨m,h⟩
       exact⟨ce m,⟨ek m,mR.1 m⟩,h⟩
   · exact⟨k8 _ _ _ _,e (ce m) (ek m),i (ce m) ⟨ek m,mR.1 m⟩⟩⟩
def pS:pL (∀(g:ℕ)(a:Fin (4*7^g))(x:E2),x∈ze (g+1) (zi g a).1 (zi g a).2 → ∃ y∉za,max |x 0-y 0| |x 1-y 1| ≤5/(5:ℝ)^g):=⟨fun g a x hx=>by
 have hr:=mV g a;have b:(0:ℝ)<(5:ℝ)^(g+1):=ao (g+1);have c:=hx;simp only[ze,vP,uG b,uH b,gG (x _)] at c;have h1:(5:ℝ)*(zC g a).1≤(zi g a).1:=by exact_mod_cast (by omega:5*(zC g a).1≤(zi g a).1)
 have h2:((zi g a).1:ℝ)≤5*(zC g a).1+4:=by exact_mod_cast (by omega:(zi g a).1≤5*(zC g a).1+4)
 have h3:(5:ℝ)*(zC g a).2≤(zi g a).2:=by exact_mod_cast (by omega:5*(zC g a).2≤(zi g a).2)
 have h4:((zi g a).2:ℝ)≤5*(zC g a).2+4:=by exact_mod_cast (by omega:(zi g a).2≤5*(zC g a).2+4)
 have G{z u v:ℝ}(p:5*z≤ u)(q:u≤5*z+4)(r:u< v)(t:v< u+1):|v-5*z| ≤15:=abs_le.mpr ⟨(by norm_num:-(15:ℝ)≤0).trans (jP.mpr (p.trans r.le)),(u6 (t.le.trans (bo q 1)) _).trans (by ring_nf;norm_num)⟩;rcases (l7 (k:=g+1) a (Nat.succ_pos _) (zB g a (yB hx)) (G h1 h2 c.1 c.2.1) (G h3 h4 c.2.2.1 c.2.2.2)).2 with ⟨y,hy,hd⟩
 exact⟨y,hy,hd.trans_eq (by rw[gE];ring)⟩⟩
lemma fX:vV za < ⊤:=zQ.measure_lt_top
def zE(u:SR za 1)(g:ℕ)
 (a:Fin (4*7^g)):ℝ:=zm (g+1) (zi g a).1 (zi g a).2 u.val.1
def b6(u:SR za 1)(g:ℕ)
 (a:Fin (4*7^g)):ℕ→ℝ
|0=>zE u g a
|m+1=>((7:ℝ)⁻¹)*∑ c:Fin 7,b6 u (g+1) (zd a c) m
def s7:pL (∀(u v:SR za 1)(g:ℕ)(a:Fin (4*7^g))(m:ℕ),b6 u g a m-b6 v g a m=b6 (zw u v) g a m):=⟨fun u v g a m=>by
 induction m generalizing g a with
|zero=>
    simp only[b6,zE,zm,zw];have hu:yI u.val.1 (ze (g+1) (zi g a).1 (zi g a).2) vV:=IntegrableOn.mono_set (yL.mp u.property.1)
      (yB.trans (zB g a))
    have hv:yI v.val.1 (ze (g+1) (zi g a).1 (zi g a).2) vV:=IntegrableOn.mono_set (yL.mp v.property.1)
      (yB.trans (zB g a))
    rw[integral_sub hu hv,mul_sub]
|succ m ih=>
    simp only[b6,←mul_sub,←ySD,ih]⟩
lemma oS{Ω:Set E2}(hΩ:IsOpen Ω)
 (u:SR Ω 1)(k:ℕ)(L:List (ℤ×ℤ))(p q:ℤ×ℤ)
 (hh:L.head?=some p)(hl:L.getLast?=some q)(e:zv L)
 (w:∀ r∈L,closure (ze k r.1 r.2)⊆Ω):((5:ℝ)^k)⁻¹ * |zm k p.1 p.2 u.val.1-zm k q.1 q.2 u.val.1| ≤4*∑ r∈L.toFinset,∫ x in ze k r.1 r.2,‖u.val.2 x‖:=by
 have c:∀ r:ℤ×ℤ,0≤∫ x in ze k r.1 r.2,‖u.val.2 x‖ :=fun r=>integral_nonneg (fun _=>yK _)
 have qb:∀ M:List (ℤ×ℤ),∀ a b:ℤ×ℤ,M.head?=some a→ M.getLast?=some b→ zv M→(∀ r∈M,closure (ze k r.1 r.2)⊆Ω)→((5:ℝ)^k)⁻¹ * |zm k a.1 a.2 u.val.1-zm k b.1 b.2 u.val.1| ≤2*((M.map (fun r=>∫ x in ze k r.1 r.2,‖u.val.2 x‖)).sum+((M.drop 1).map (fun r=>∫ x in ze k r.1 r.2,‖u.val.2 x‖)).sum):=by
  intro M
  induction M with
 |nil=>intro a b h;simp at h
 |cons r rs ih=>
     intro a b ha hb hch hs
     simp only[List.head?_cons,Option.some.injEq] at ha
     subst ha
     cases rs with
    |nil=>
        simp only[List.getLast?_singleton,Option.some.injEq] at hb
        subst hb;simp only[sub_self,abs_zero,gU,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,v7,List.drop_succ_cons,List.drop_zero];exact uN (by norm_num) (c r)
    |cons s ss=>
        have y:(r.1-s.1).natAbs+(r.2-s.2).natAbs=1:=match hch with|List.IsChain.cons_cons hr _=>hr;have qk:zv (s :: ss):=List.IsChain.tail hch;have qm:∀ z∈s :: ss,closure (ze k z.1 z.2)⊆Ω :=fun z hz=>hs z (List.mem_cons_of_mem r hz)
        have qp:(s :: ss).getLast?=some b:=by simpa[List.getLast?_cons_cons] using hb
        have h1:=nr hΩ u k r.1 r.2 s.1 s.2 y
         (hs r List.mem_cons_self) (hs s (List.mem_cons_of_mem r List.mem_cons_self))
        have h2:=ih s b rfl qp qk qm;have ql:((5:ℝ)^k)⁻¹* |zm k r.1 r.2 u.val.1-zm k b.1 b.2 u.val.1| ≤((5:ℝ)^k)⁻¹ * |zm k r.1 r.2 u.val.1-zm k s.1 s.2 u.val.1| +((5:ℝ)^k)⁻¹ * |zm k s.1 s.2 u.val.1-zm k b.1 b.2 u.val.1| :=by
         rw[←mul_add];exact yM
          ((uS _ (zm k s.1 s.2 u.val.1) _)) bn
        simp only[List.map_cons,List.sum_cons,List.drop_succ_cons,List.drop_zero] at h2 ⊢;exact(ql.trans (gX h1 h2)).trans (k1 (by ring))
 have f:∀ M:List (ℤ×ℤ),M.Nodup→(M.map (fun r=>∫ x in ze k r.1 r.2,‖u.val.2 x‖)).sum=∑ r∈M.toFinset,∫ x in ze k r.1 r.2,‖u.val.2 x‖:=by
  intro M hM
  induction M with
 |nil=>simp
 |cons a as iha=>
     obtain⟨ha,has⟩:=List.nodup_cons.mp hM;rw[List.toFinset_cons,ySI (mt List.mem_toFinset.mp ha),List.map_cons,List.sum_cons,iha has]
 have qo:∃ M:List (ℤ×ℤ),M.Nodup∧M.head?=some p∧M.getLast?=some q∧zv M∧∀ r∈M,r∈L:=by
  clear qb f w
  induction hlen:L.length using Nat.strong_induction_on generalizing L with
 |h n ih=>
     by_cases hn:L.Nodup
     · exact⟨L,hn,hh,hl,e,fun _ hr=>hr⟩
     · rw[List.nodup_iff_injective_get] at hn
       unfold Function.Injective at hn;push Not at hn;obtain⟨i0,j0,he0,hn0⟩:=hn
       obtain⟨i,j,hij_eq,bb⟩:∃ i j:Fin L.length,L.get i=L.get j∧i.val<j.val:=(Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hn0)).elim (fun h=>⟨i0,j0,he0,h⟩) (fun h=>⟨j0,i0,he0.symm,h⟩)
       let M:=L.take i.val ++ L.drop j.val;have v:M.length< n:=by
        simp only[M,List.length_append,List.length_take,List.length_drop,hlen];omega
       have m:M.head?=some p:=by
        by_cases qh:i.val=0
        · simp only[M,qh,List.take_zero,List.nil_append]
          have hj:j.val< L.length:=j.isLt;rw[List.head?_drop,List.getElem?_eq_getElem hj];have h0:L[0]'(Nat.zero_lt_of_lt hj)=p:=by
           cases L with
          |nil=>simp at hj
          |cons a as=>simpa using hh
          have qn:L[j.val]=L[0]'(Nat.zero_lt_of_lt hj):=by simpa[qh] using hij_eq.symm
          simp[qn,h0]
        · have qj:L.take i.val≠[]:=by
           rw[ne_eq,List.take_eq_nil_iff]
           rintro (h0|hnil)
           · exact qh h0
           · exact Nat.not_lt_zero i.val (by simpa[hnil] using i.isLt)
          rw[List.head?_append_of_ne_nil _ qj,List.head?_take,if_neg qh];exact hh
       have l:M.getLast?=some q:=by
        have qj:L.drop j.val≠[]:=by rw[ne_eq,List.drop_eq_nil_iff];exact Nat.not_le_of_lt j.isLt
        rw[List.getLast?_append_of_ne_nil _ qj,List.getLast?_drop,if_neg (Nat.not_le_of_lt j.isLt)];exact hl
       have t:∀ r∈M,r∈L:=by
        intro r hr
        rcases List.mem_append.mp hr with h1|h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop h2
       have qc:zv M:=by
        unfold zv at e ⊢;rw[List.isChain_iff_getElem] at e ⊢
        have d:(L.take i.val).length=i.val:=by rw[List.length_take];exact Nat.min_eq_left (Nat.le_of_lt i.isLt)
        intro idx hidx
        have qg:idx+1 < i.val+(L.length-j.val):=by simpa only[M,List.length_append,d,List.length_drop] using hidx
        have hidx0:=Nat.lt_of_succ_lt hidx
        by_cases h1:idx+1 < i.val
        · have h0:=Nat.lt_of_succ_lt h1;have p1:M[idx]'hidx0=L[idx]'(Nat.lt_trans h0 i.isLt):=by{rw[List.getElem_append_left (d.symm▸h0),List.getElem_take]};have p2:M[idx+1]'hidx=L[idx+1]'(Nat.lt_trans h1 i.isLt):=by{rw[List.getElem_append_left (d.symm▸h1),List.getElem_take]};rw[p1,p2];exact e idx (Nat.lt_trans h1 i.isLt)
        · by_cases h2:idx < i.val
          · have g:idx+1=i.val:=gD (Nat.succ_le_of_lt h2) (vY h1);have p1:M[idx]'hidx0=L[idx]'(Nat.lt_trans h2 i.isLt):=by{rw[List.getElem_append_left (d.symm▸h2),List.getElem_take]};have p2:M[idx+1]'hidx=L[j.val]'j.isLt:=by{rw[List.getElem_append_right (d.symm▸g.ge),List.getElem_drop];simp only[d,g,Nat.sub_self,v7]};rw[p1,p2,show L[j.val]'j.isLt=L[i.val]'i.isLt from hij_eq.symm];simpa only[g] using e idx (g▸i.isLt)
          · have md:=vY h2;have p1:M[idx]'hidx0=L[j.val+(idx-i.val)]'(by omega):=by{rw[List.getElem_append_right (d.symm▸md),List.getElem_drop];simp only[d]};have p2:M[idx+1]'hidx=L[j.val+(idx-i.val)+1]'(by omega):=by{have g1:j.val+(idx+1-i.val)=j.val+(idx-i.val)+1:=by{rw[Nat.succ_sub md,Nat.add_assoc]};rw[List.getElem_append_right (d.symm▸Nat.le_succ_of_le md),List.getElem_drop];simp only[d,g1]};rw[p1,p2];exact e (j.val+(idx-i.val)) (by omega)
       obtain⟨K,sz,sB,sA,sC,sx⟩:=ih M.length v M m l qc rfl
       exact⟨K,sz,sB,sA,sC,fun r hr=>t r (sx r hr)⟩
 obtain⟨M,so,sr,sp,sw,oW⟩:=qo;have qf:=f M so
 have qi:(∑ r∈M.toFinset,∫ x in ze k r.1 r.2,‖u.val.2 x‖)≤∑ r∈L.toFinset,∫ x in ze k r.1 r.2,‖u.val.2 x‖ :=vS
   (fun r hr=>List.mem_toFinset.mpr (oW r (List.mem_toFinset.mp hr)))
   (fun r _ _=>c r)
 have qa:((M.drop 1).map (fun r=>∫ x in ze k r.1 r.2,‖u.val.2 x‖)).sum≤(M.map (fun r=>∫ x in ze k r.1 r.2,‖u.val.2 x‖)).sum:=by
  cases M with
 |nil=>simp
 |cons r rs=>
     simp only[List.drop_succ_cons,List.drop_zero,List.map_cons,List.sum_cons];exact u9 (c r)
 have h0:=qb M p q sr sp sw (fun r hr=>w r (oW r hr));linarith
def m6:pL (∃ b7:ℝ,1≤ b7∧∀ u:SR za 1,(∀ G:ℕ,(∑ g∈range G,∑ a:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zE u (g+1) (zd a c)-zE u g a|)≤ b7*∫ x in za,‖u.val.2 x‖)∧Summable (fun g:ℕ=>∑ a:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zE u (g+1) (zd a c)-zE u g a|)∧(∑' g:ℕ,∑ a:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zE u (g+1) (zd a c)-zE u g a|)≤ b7*∫ x in za,‖u.val.2 x‖):=⟨by
 obtain⟨b,l,qh,n,t⟩:=pT.1
 refine⟨1+(350+20)*((l:ℝ)+1),u8 (uN (by norm_num) dt),?_⟩
 intro u
 have qc:yI (fun x=>‖u.val.2 x‖) za vV:=(yL.mp u.property.2.1).norm;have d:∀ k i j,MeasurableSet (ze k i j):=fun k i j=>by
  unfold ze
  have qj:Continuous (fun x:E2=>x 0):=(continuous_apply 0).comp (PiLp.continuous_ofLp 2 _);have qi:Continuous (fun x:E2=>x 1):=(continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
  exact((g5 yC qj).inter
   ((g5 qj yC).inter
    ((g5 yC qi).inter
     (g5 qi yC)))).measurableSet
 have f:∀ k (p:ℤ×ℤ),yI ((ze k p.1 p.2).indicator (fun y=>‖u.val.2 y‖)) za vV:=fun k p=>Integrable.indicator qc (d k p.1 p.2)
 have h:∀ G:ℕ,(∑ g∈range G,∑ a:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zE u (g+1) (zd a c)-zE u g a|)≤(1+(350+20)*((l:ℝ)+1))*∫ x in za,‖u.val.2 x‖:=by
  intro G
  have w:∀ g (a:Fin (4*7^g)) (c:Fin 7),((5:ℝ)^(g+1))⁻¹ * |zE u (g+1) (zd a c)-zE u g a| ≤50*(∫ x in ze (g+1) (zi g a).1 (zi g a).2,‖u.val.2 x‖)+20*∑ p∈(b g a c).toFinset,∫ x in ze (g+2) p.1 p.2,‖u.val.2 x‖:=by
   intro g a c;obtain⟨hh,hl,_,bM,r⟩:=qh g a c;set q:=zm (g+2) (5*(zi g a).1+2) (5*(zi g a).2+2) u.val.1
   have h1:=pU zh u (g+1)
    (zi g a).1 (zi g a).2 (zB g a)
   have h2:=oS zh u (g+2) (b g a c)
    (5*(zi g a).1+2,5*(zi g a).2+2)
    (zi (g+1) (zd a c)) hh hl bM r
   have z: |zE u (g+1) (zd a c)-zE u g a| ≤ |q-zE u g a| + |q-zE u (g+1) (zd a c)| :=by
    calc
     |zE u (g+1) (zd a c)-zE u g a|
     ≤ |zE u (g+1) (zd a c)-q| + |q-zE u g a| :=uS _ q _
     _= |q-zE u g a| + |q-zE u (g+1) (zd a c)| :=by rw[dH (zE u (g+1) (zd a c)) q,add_comm]
   have qa:((5:ℝ)^(g+1))⁻¹=5*((5:ℝ)^(g+2))⁻¹:=by rw[gE,mul_inv];ring
   rw[qa,gY];have qb:=yM z (bz (ao (g+2)).le);simp only[zE] at qb ⊢;linarith
  have qg:(∑ g∈range G,∑ a:Fin (4*7^g),∑ _c:Fin 7,50*∫ x in ze (g+1) (zi g a).1 (zi g a).2,‖u.val.2 x‖)≤350*(l:ℝ)*∫ x in za,‖u.val.2 x‖:=by
   simp only[vW,Finset.card_univ,Fintype.card_fin,jB];have s:∀ g (a:Fin (4*7^g)),(∫ x in ze (g+1) (zi g a).1 (zi g a).2,‖u.val.2 x‖)=∫ x in za,(ze (g+1) (zi g a).1 (zi g a).2).indicator
       (fun y=>‖u.val.2 y‖) x:=by
    intro g a;rw[yII (d _ _ _),Measure.restrict_restrict (d _ _ _),inter_eq_left.mpr (yB.trans (zB g a))]
   have qe:(∑ g∈range G,∑ a:Fin (4*7^g),((7:ℕ):ℝ)*(50*∫ x in ze (g+1) (zi g a).1 (zi g a).2,‖u.val.2 x‖))=350*∑ g∈range G,∑ a:Fin (4*7^g),∫ x in za,(ze (g+1) (zi g a).1 (zi g a).2).indicator
       (fun y=>‖u.val.2 y‖) x:=by
    rw[mul_sum];refine vG rfl fun g _=>?_
    rw[mul_sum];refine vG rfl fun a _=>?_
    rw[s g a];ring
   rw[qe];rw[gY];refine yM ?_ (by norm_num);have e:(∑ g∈range G,∑ a:Fin (4*7^g),∫ x in za,(ze (g+1) (zi g a).1 (zi g a).2).indicator
      (fun y=>‖u.val.2 y‖) x)=∫ x in za,∑ g∈range G,∑ a:Fin (4*7^g),(ze (g+1) (zi g a).1 (zi g a).2).indicator
      (fun y=>‖u.val.2 y‖) x:=by
    rw[yIS _ (fun g _=>yIF _ (fun a _=>f (g+1) (zi g a)))];exact vG rfl fun g _=>(yIS _ (fun a _=>f (g+1) (zi g a))).symm
   rw[e,←vM];refine integral_mono_of_nonneg (vF fun x=>vN fun g _=>vN fun a _=>gP (fun _ _=>yK _) x) (qc.const_mul _)
    (vF fun x=>?_)
   change (∑ g∈range G,∑ a:Fin (4*7^g),(ze (g+1) (zi g a).1 (zi g a).2).indicator
     (fun y=>‖u.val.2 y‖) x)≤(l:ℝ)*‖u.val.2 x‖
   have qd:(∑ g∈range G,∑ a:Fin (4*7^g),(ze (g+1) (zi g a).1 (zi g a).2).indicator
     (fun y=>‖u.val.2 y‖) x)=(∑ g∈range G,∑ a:Fin (4*7^g),(ze (g+1) (zi g a).1 (zi g a).2).indicator
      (fun _=>(1:ℝ)) x)*‖u.val.2 x‖:=by
    simp_rw[sum_mul]
    refine vG rfl fun g _=>vG rfl fun a _=>?_
    by_cases hx:x∈ze (g+1) (zi g a).1 (zi g a).2<;>
     simp[hx]
   rw[qd];exact yN (n G x) (yK _)
  have qf:(∑ g∈range G,∑ a:Fin (4*7^g),∑ c:Fin 7,20*∑ p∈(b g a c).toFinset,∫ x in ze (g+2) p.1 p.2,‖u.val.2 x‖)≤20*(l:ℝ)*∫ x in za,‖u.val.2 x‖:=by
   simp_rw[←mul_sum];rw[gY]
   refine yM ?_ (by norm_num)
   have o:∀ k (p:ℤ×ℤ),yI ((ze k p.1 p.2).indicator (fun y=>‖u.val.2 y‖))
     za vV:=f
   have s:∀ g (a:Fin (4*7^g)) (c:Fin 7),∀ p∈(b g a c).toFinset,(∫ x in ze (g+2) p.1 p.2,‖u.val.2 x‖)=∫ x in za,(ze (g+2) p.1 p.2).indicator (fun y=>‖u.val.2 y‖) x:=by
    intro g a c p hp;have r:=(qh g a c).2.2.2.2 p (List.mem_toFinset.mp hp);rw[yII (d _ _ _),Measure.restrict_restrict (d _ _ _),inter_eq_left.mpr (yB.trans r)]
   have e:(∑ g∈range G,∑ a:Fin (4*7^g),∑ c:Fin 7,∑ p∈(b g a c).toFinset,∫ x in ze (g+2) p.1 p.2,‖u.val.2 x‖)=∫ x in za,∑ g∈range G,∑ a:Fin (4*7^g),∑ c:Fin 7,∑ p∈(b g a c).toFinset,(ze (g+2) p.1 p.2).indicator (fun y=>‖u.val.2 y‖) x:=by
    rw[yIS _ (fun g _=>yIF _ (fun a _=>yIF _ (fun c _=>yIF _ (fun p _=>o _ p))))];refine vG rfl fun g _=>?_
    rw[yIS _ (fun a _=>yIF _ (fun c _=>yIF _ (fun p _=>o _ p)))];refine vG rfl fun a _=>?_
    rw[yIS _ (fun c _=>yIF _ (fun p _=>o _ p))];refine vG rfl fun c _=>?_
    rw[yIS _ (fun p _=>o _ p)];exact vG rfl fun p hp=>s g a c p hp
   rw[e,←vM];refine integral_mono_of_nonneg (vF fun x=>vN fun g _=>vN fun a _=>vN fun c _=>vN fun p _=>gP (fun _ _=>yK _) x) (qc.const_mul _)
    (vF fun x=>?_)
   change (∑ g∈range G,∑ a:Fin (4*7^g),∑ c:Fin 7,∑ p∈(b g a c).toFinset,(ze (g+2) p.1 p.2).indicator (fun y=>‖u.val.2 y‖) x)≤(l:ℝ)*‖u.val.2 x‖
   have qd:(∑ g∈range G,∑ a:Fin (4*7^g),∑ c:Fin 7,∑ p∈(b g a c).toFinset,(ze (g+2) p.1 p.2).indicator (fun y=>‖u.val.2 y‖) x)=(∑ g∈range G,∑ a:Fin (4*7^g),∑ c:Fin 7,∑ p∈(b g a c).toFinset,(ze (g+2) p.1 p.2).indicator (fun _=>(1:ℝ)) x)*‖u.val.2 x‖:=by
    simp_rw[sum_mul]
    refine vG rfl fun g _=>vG rfl fun a _=>vG rfl fun c _=>vG rfl fun p _=>?_
    by_cases hx:x∈ze (g+2) p.1 p.2<;>simp[hx]
   rw[qd];exact yN (t G x) (yK _)
  have qk:(∑ g∈range G,∑ a:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zE u (g+1) (zd a c)-zE u g a|)≤(∑ g∈range G,∑ a:Fin (4*7^g),∑ c:Fin 7,(50*(∫ x in ze (g+1) (zi g a).1 (zi g a).2,‖u.val.2 x‖)+20*∑ p∈(b g a c).toFinset,∫ x in ze (g+2) p.1 p.2,‖u.val.2 x‖)):=wS fun g _=>wS fun a _=>wS fun c _=>w g a c
  simp_rw[vD] at qk;exact(qk.trans (gX qg qf)).trans (by rw[←add_mul];exact yN (by rw[show 1+(350+20)*((l:ℝ)+1)=(350*(l:ℝ)+20*(l:ℝ))+371 by ring];exact u8 (by norm_num)) dv)
 have m:∀ g:ℕ,0≤∑ a:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹ * |zE u (g+1) (zd a c)-zE u g a| :=fun g=>vN fun _ _=>vN fun _ _=>uN bn (yA _)
 have v:Summable (fun g:ℕ=>∑ a:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹ * |zE u (g+1) (zd a c)-zE u g a|):=summable_of_sum_range_le m h
 exact⟨h,v,v.tsum_le_of_sum_range_le h⟩⟩
def jg:pL (∀{g:ℕ}(f:Fin (4*7^(g+1))→ℝ),(∑ j:Fin (4*7^(g+1)),f j)=∑ idx:Fin (4*7^g),∑ c:Fin 7,f (zd idx c)):=⟨fun {g} _=>by
 rw[←Fintype.sum_prod_type']
 refine(Fintype.sum_equiv
  { toFun:=fun p:Fin (4*7^g)×Fin 7=>zd p.1 p.2
    invFun:=fun j=>(⟨j.val/7,Nat.div_lt_of_lt_mul (by
      have hj:j.val<4*(7^g*7):=j.isLt;omega)⟩,⟨j.val % 7,mod_lt _ (by omega)⟩)
    left_inv:=fun ⟨idx,c⟩=>by
     ext<;>dsimp only[zd]<;>omega
    right_inv:=fun j=>by
     ext;dsimp only[zd];omega } _ _ (fun _=>rfl)).symm⟩
def bw(u:SR za 1)(g:ℕ):ℝ:=∑ idx:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹ * |zE u (g+1) (zd idx c)-zE u g idx|
lemma jl(u:SR za 1)(g:ℕ):0≤ bw u g:=vN fun _ _=>vN fun _ _=>uN bn (yA _)
lemma oQ(u:SR za 1)(g m:ℕ):(∑ idx:Fin (4*7^g),|b6 u g idx (m+1)-b6 u g idx m|)≤((5:ℝ)/7)^(m+1)*((5:ℝ)^g)*bw u (g+m):=by
 induction m generalizing g with
|zero=>
    simp only[b6,Nat.add_zero,bw];rw[pow_one];calc
     (∑ idx:Fin (4*7^g),|(7:ℝ)⁻¹*(∑ c:Fin 7,zE u (g+1) (zd idx c))-zE u g idx|)
     =∑ idx:Fin (4*7^g),|(7:ℝ)⁻¹*∑ c:Fin 7,(zE u (g+1) (zd idx c)-zE u g idx)| :=by
       refine vG rfl fun idx _=>gW abs ?_
       rw[ySD,vW];have hc:(yUV:Finset (Fin 7)).card=7:=rfl;rw[hc,jB];push_cast;ring
     _≤∑ idx:Fin (4*7^g),(7:ℝ)⁻¹*∑ c:Fin 7,|zE u (g+1) (zd idx c)-zE u g idx| :=by
      refine wS fun idx _=>?_
      rw[abs_mul,uO (show (0:ℝ)≤(7:ℝ)⁻¹ by norm_num)];exact yM (vB _ _) lp
     _=(5:ℝ)/7*(5:ℝ)^g*∑ idx:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zE u (g+1) (zd idx c)-zE u g idx| :=by
      rw[mul_sum];refine vG rfl fun idx _=>?_
      rw[mul_sum,mul_sum];refine vG rfl fun c _=>?_
      rw[gE,mul_inv];linear_combination -(1/7:ℝ)* |zE u (g+1) (zd idx c)-zE u g idx| *j6 (dZ g)
|succ m ih=>
    calc
     (∑ idx:Fin (4*7^g),|b6 u g idx (m+2)-b6 u g idx (m+1)|)
     ≤∑ idx:Fin (4*7^g),(7:ℝ)⁻¹*∑ c:Fin 7,|b6 u (g+1) (zd idx c) (m+1) -
        b6 u (g+1) (zd idx c) m| :=by
       refine wS fun idx _=>?_
       change |(7:ℝ)⁻¹*(∑ c:Fin 7,b6 u (g+1) (zd idx c) (m+1)) -
        (7:ℝ)⁻¹*(∑ c:Fin 7,b6 u (g+1) (zd idx c) m)| ≤_
       rw[←mul_sub,←ySD,abs_mul,uO (show (0:ℝ)≤(7:ℝ)⁻¹ by norm_num)];exact yM (vB _ _) lp
     _=(7:ℝ)⁻¹*∑ j:Fin (4*7^(g+1)),|b6 u (g+1) j (m+1)-b6 u (g+1) j m| :=by
      rw[←mul_sum,jg.1]
     _≤(7:ℝ)⁻¹*(((5:ℝ)/7)^(m+1)*(5:ℝ)^(g+1)*bw u (g+1+m)):=yM (ih (g+1)) lp
     _=((5:ℝ)/7)^(m+2)*(5:ℝ)^g*bw u (g+(m+1)):=by rw[show g+1+m=g+(m+1) by omega];simp only[gE];ring
def oP:pL (∀(u:SR za 1)(g:ℕ)(c:Fin (4*7^g)),∃ a:ℝ,Tendsto (b6 u g c) atTop (nhds a)):=⟨fun u g c=>by
 obtain⟨b7,_,hpc⟩:=m6.1;obtain⟨_,_,hsum_le⟩:=hpc u
 have hB:∀ m:ℕ,bw u (g+m)≤ b7*∫ x in za,‖u.val.2 x‖:=by
  intro m
  calc
   bw u (g+m)
   ≤∑ k∈range (g+m+1),bw u k:=vL (fun k _=>jl u k) (fR.mpr (by omega))
   _≤ b7*∫ x in za,‖u.val.2 x‖:=(hpc u).1 (g+m+1)
 set K:=(5:ℝ)^g*(b7*∫ x in za,‖u.val.2 x‖);have d:∀ m:ℕ,dist (b6 u g c m) (b6 u g c (m+1))≤ K*((5:ℝ)/7)^(m+1):=by
  intro m;rw[dist_eq,abs_sub_comm]
  calc
   |b6 u g c (m+1)-b6 u g c m|
   ≤∑ j:Fin (4*7^g),|b6 u g j (m+1)-b6 u g j m| :=vL (f:=fun j=>|b6 u g j (m+1)-b6 u g j m|)
      (fun _ _=>yA _) (fU c)
   _≤((5:ℝ)/7)^(m+1)*(5:ℝ)^g*bw u (g+m):=oQ u g m
   _≤((5:ℝ)/7)^(m+1)*(5:ℝ)^g*(b7*∫ x in za,‖u.val.2 x‖):=yM (hB m) (uN kp (ao g).le)
   _=K*((5:ℝ)/7)^(m+1):=by simp only[K];ring
 have b:CauchySeq (b6 u g c):=cauchySeq_of_le_geometric ((5:ℝ)/7) (K*((5:ℝ)/7)) (by norm_num)
   (fun m=>by simpa[gE,gY,gG ((5:ℝ)/7)] using d m)
 exact cauchySeq_tendsto_of_complete b⟩
def zl(u:SR za 1)(g:ℕ)
 (a:Fin (4*7^g)):ℝ:=Classical.choose (oP.1 u g a)
lemma jk(u:SR za 1)(g:ℕ)
 (a:Fin (4*7^g)):Tendsto (b6 u g a) atTop (nhds (zl u g a)):=Classical.choose_spec (oP.1 u g a)
lemma jj(u v:SR za 1)(g:ℕ)
 (a:Fin (4*7^g)):zl u g a-zl v g a=zl (zw u v) g a:=by
 have h1:=(jk u g a).sub (jk v g a);simp_rw[s7.1] at h1;exact tendsto_nhds_unique h1 (jk (zw u v) g a)
lemma jh(φ:E2→ℝ)
 (hφ:IT za φ) (g:ℕ) (e:Fin (4*7^g)):zl (zG za zh φ hφ) g e=0:=by
 set uφ:=zG za zh φ hφ;have hK:IsCompact (tsupport φ):=hφ.2.1;have i:tsupport φ⊆za:=hφ.2.2;have hδ:∃ δ:ℝ,0 < δ∧∀ x∈tsupport φ,∀ y∉za,δ≤ max |x 0-y 0| |x 1-y 1| :=by
  by_cases f:(tsupport φ).Nonempty
  · obtain⟨ε,hε,hth⟩:=hK.exists_thickening_subset_open zh i
    refine⟨ε/2,half_pos hε,fun x hx y hy=>?_⟩
    by_contra bb
    push Not at bb;apply hy;apply hth;rw[Metric.mem_thickening_iff]
    refine⟨x,hx,?_⟩
    rw[EuclideanSpace.dist_eq,Fin.sum_univ_two,dist_eq,dist_eq];have h0: |y 0-x 0| < ε/2:=by rw[abs_sub_comm];exact uX (uF _ _) bb
    have h1: |y 1-x 1| < ε/2:=by rw[abs_sub_comm];exact uX (uR _ _) bb
    have o:=lC h0.le h1.le;rw[sq_abs,sq_abs];calc
     sqrt ((y 0-x 0)^2+(y 1-x 1)^2)
     ≤ sqrt (2*(ε/2)^2):=yQL o
     _< sqrt (ε ^ 2):=Real.sqrt_lt_sqrt (uN aV.le (v8 _)) (by rw[show 2*(ε/2)^2=(1/2)*ε^2 by ring];exact mul_lt_of_lt_one_left (jD hε) (by norm_num))
     _=ε:=sqrt_sq hε.le
  · rw[Set.not_nonempty_iff_eq_empty] at f
    exact⟨1,vX,fun x hx=>False.elim (by simp[f] at hx)⟩
 obtain⟨δ,hδ_pos,hδ_sep⟩:=hδ
 have a:∀(h:ℕ) (j:Fin (4*7^h)),∀ x∈ze (h+1) (zi h j).1 (zi h j).2,∃ y∉za,max |x 0-y 0| |x 1-y 1| ≤5/(5:ℝ)^h:=by
  intro h j x hx;have r:=zZ;exact pS.1 h j x hx
 obtain⟨M,hM⟩:∃ M:ℕ,5/(5:ℝ)^(g+M) < δ:=by
  have ht:Tendsto (fun M:ℕ=>5/(5:ℝ)^(g+M)) atTop (nhds 0):=by
   have h1:Tendsto (fun M:ℕ=>((5:ℝ)^M)⁻¹) atTop (nhds 0):=tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num));have h2:=h1.const_mul (5*((5:ℝ)^g)⁻¹);rw[gU] at h2;refine h2.congr fun M=>?_
   rw[uV,pow_add,mul_inv,gY]
  exact((tendsto_order.mp ht).2 δ hδ_pos).exists
 have b:∀(h:ℕ),g+M≤ h→∀ j:Fin (4*7^h),zE uφ h j=0:=by
  intro h hh j;simp only[zE,zm,uφ,zG]
  have h0:∀ x∈ze (h+1) (zi h j).1 (zi h j).2,φ x=0:=by
   intro x hx
   by_contra f
   have n:x∈tsupport φ:=subset_tsupport φ (Function.mem_support.mpr f);obtain⟨y,hy,fM⟩:=a h j x hx;have l:5/(5:ℝ)^h≤5/(5:ℝ)^(g+M):=div_le_div_of_nonneg_left aB.le (ao _)
     (uM cV hh)
   linarith[hδ_sep x n y hy]
  rw[setIntegral_eq_zero_of_forall_eq_zero h0,gU]
 have d:∀(m:ℕ),M≤ m→∀(h:ℕ),g+M≤ h+(m-M)→ True:=fun _ _ _ _=>trivial
 have q:∀(k:ℕ) (h:ℕ) (j:Fin (4*7^h)),g+M≤ h+k→ b6 uφ h j k=0:=by
  intro k
  induction k with
 |zero=>intro h j l;exact b h (by omega) j
 |succ k ih=>
     intro h j l;simp only[b6];rw[vZ (fun c _=>ih (h+1) (zd j c) (by omega)),gU]
 have p:∀ᶠ m in atTop,b6 uφ g e m=0:=vT.mpr ⟨M,fun m hm=>q m g e (by omega)⟩;exact tendsto_nhds_unique (jk uφ g e)
  (jM.congr' (p.mono fun _ h=>h.symm))
def oN:pL (∃ aJ:ℝ,1≤ aJ∧∀ u:SR za 1,Summable (fun g:ℕ=>((5:ℝ)^g)⁻¹*∑ idx:Fin (4*7^g),|zl u g idx-zE u g idx|)∧(∑' g:ℕ,((5:ℝ)^g)⁻¹*∑ idx:Fin (4*7^g),|zl u g idx-zE u g idx|)≤ aJ*∫ x in za,‖u.val.2 x‖):=⟨by
 obtain⟨b7,w,v⟩:=m6.1
 refine⟨(5/2)*b7,gF w (le_mul_of_one_le_left (uZ.trans w) (by norm_num)),fun u=>?_⟩
 obtain⟨_,hsum_pc,hle_pc⟩:=v u
 have e:∀(g M:ℕ),((5:ℝ)^g)⁻¹*(∑ idx:Fin (4*7^g),|b6 u g idx M-zE u g idx|)≤∑ m∈range M,((5:ℝ)/7)^(m+1)*bw u (g+m):=by
  intro g M
  induction M with
 |zero=>simp[b6]
 |succ M ih=>
     have p:(∑ idx:Fin (4*7^g),|b6 u g idx (M+1)-zE u g idx|)≤(∑ idx:Fin (4*7^g),|b6 u g idx M-zE u g idx|)+(∑ idx:Fin (4*7^g),|b6 u g idx (M+1)-b6 u g idx M|):=by
      rw[←vD];refine wS fun idx _=>?_
      calc
       |b6 u g idx (M+1)-zE u g idx|
       ≤ |b6 u g idx (M+1)-b6 u g idx M| + |b6 u g idx M-zE u g idx| :=uS _ _ _
       _= |b6 u g idx M-zE u g idx| + |b6 u g idx (M+1)-b6 u g idx M| :=add_comm _ _
     rw[vR];have n:=yM (oQ u g M) (bn (k:=g));have j:((5:ℝ)^g)⁻¹*(((5:ℝ)/7)^(M+1)*(5:ℝ)^g*bw u (g+M))=((5:ℝ)/7)^(M+1)*bw u (g+M):=by
      linear_combination ((5:ℝ)/7)^(M+1)*bw u (g+M)*j8 (dZ g)
     rw[j] at n;have r:=yM p (bn (k:=g));rw[mul_add] at r;exact r.trans (gX ih n)
 have c:∀ g:ℕ,Summable (fun m:ℕ=>((5:ℝ)/7)^(m+1)*bw u (g+m)):=fun g=>Summable.of_nonneg_of_le (fun m=>uN kp (jl u (g+m)))
   (fun m=>jE (jl u (g+m))
    (pow_le_one₀ (by norm_num) (by norm_num)))
   (((summable_nat_add_iff g (f:=bw u)).mpr hsum_pc).congr fun m=>by rw[add_comm])
 have l:∀ g:ℕ,((5:ℝ)^g)⁻¹*(∑ idx:Fin (4*7^g),|zl u g idx-zE u g idx|)≤∑' m:ℕ,((5:ℝ)/7)^(m+1)*bw u (g+m):=by
  intro g
  have z:Tendsto
   (fun M:ℕ=>((5:ℝ)^g)⁻¹*∑ idx:Fin (4*7^g),|b6 u g idx M-zE u g idx|) atTop
   (nhds (((5:ℝ)^g)⁻¹*∑ idx:Fin (4*7^g),|zl u g idx-zE u g idx|)):=(tendsto_finsetSum _ fun idx _=>((jk u g idx).sub_const _).abs).const_mul _
  have y:=(c g).hasSum.tendsto_sum_nat;exact le_of_tendsto_of_tendsto z y (vF (e g))
 have d:∀ G:ℕ,(∑ g∈range G,((5:ℝ)^g)⁻¹*∑ idx:Fin (4*7^g),|zl u g idx-zE u g idx|)≤(5/2)*b7*∫ x in za,‖u.val.2 x‖:=by
  intro G
  have o:∀ k:ℕ,(∑ m∈range k,((5:ℝ)/7)^(m+1))≤5/2:=by
   intro k
   induction k with
  |zero=>norm_num
  |succ k ih=>
      have qb:(∑ m∈range (k+1),((5:ℝ)/7)^(m+1))=((5:ℝ)/7)*∑ m∈range (k+1),((5:ℝ)/7)^m:=by
       rw[mul_sum];exact vG rfl fun m _=>by rw[gE];ring
      rw[qb,geom_sum_eq (by norm_num)];rw[show (((5:ℝ)/7)^(k+1)-1)/((5:ℝ)/7-1)=(7/2)*(1-((5:ℝ)/7)^(k+1)) by ring,←gY];exact(yM (jQ 1 kp) (by norm_num)).trans (by norm_num)
  have t:∀ M:ℕ,(∑ g∈range G,∑ m∈range M,((5:ℝ)/7)^(m+1)*bw u (g+m))≤(5/2)*∑ s∈range (G+M),bw u s:=by
   intro M
   calc
    (∑ g∈range G,∑ m∈range M,((5:ℝ)/7)^(m+1)*bw u (g+m))
    =∑ m∈range M,((5:ℝ)/7)^(m+1)*∑ g∈range G,bw u (g+m):=by
      rw[ySC];exact vG rfl fun m _=>(mul_sum _ _ _).symm
    _≤∑ m∈range M,((5:ℝ)/7)^(m+1)*∑ s∈range (G+M),bw u s:=by
     refine wS fun m hm=>yM ?_ kp
     have qc:=fR.mp hm;have q:(range G).image (·+m)⊆range (G+M):=by
      rw[fF];intro s hs;obtain⟨g,hg,rfl⟩:=fG.mp hs;exact fR.mpr (by have:=fR.mp hg;omega)
     rw[←ySM (fun a _ b _ h=>Nat.add_right_cancel h)];exact vS q (fun s _ _=>jl u s)
    _=(∑ m∈range M,((5:ℝ)/7)^(m+1))*∑ s∈range (G+M),bw u s:=(sum_mul _ _ _).symm
    _≤(5/2)*∑ s∈range (G+M),bw u s:=yN (o M)
      (vN fun s _=>jl u s)
  have i:(∑ g∈range G,∑' m:ℕ,((5:ℝ)/7)^(m+1)*bw u (g+m))≤(5/2)*b7*∫ x in za,‖u.val.2 x‖:=by
   have ht:Tendsto
    (fun M:ℕ=>∑ g∈range G,∑ m∈range M,((5:ℝ)/7)^(m+1)*bw u (g+m)) atTop
    (nhds (∑ g∈range G,∑' m:ℕ,((5:ℝ)/7)^(m+1)*bw u (g+m))):=tendsto_finsetSum _ fun g _=>(c g).hasSum.tendsto_sum_nat
   refine le_of_tendsto ht (vF fun M=>?_)
   exact(t M).trans (gF (yM ((v u).1 (G+M)) (by norm_num)) (k1 (gY _ _ _).symm))
  exact(wS fun g _=>l g).trans i
 have qa:∀ g:ℕ,0≤((5:ℝ)^g)⁻¹*∑ idx:Fin (4*7^g),|zl u g idx-zE u g idx| :=fun g=>uN bn (vN fun _ _=>yA _)
 have hs:=summable_of_sum_range_le qa d;exact⟨hs,hs.tsum_le_of_sum_range_le d⟩⟩
lemma sm:Nonempty ((Σ g:ℕ,Fin (4*7^g)×Fin 7) ≃ ℕ):=by
 have:Infinite (Σ g:ℕ,Fin (4*7^g)×Fin 7):=Infinite.of_injective (fun g:ℕ=>⟨g,(0,0)⟩) (fun _ _ h=>(Sigma.mk.inj h).1)
 exact nonempty_equiv_of_countable
def cH:(Σ g:ℕ,Fin (4*7^g)×Fin 7) ≃ ℕ:=Classical.choice sm
def zD(u:SR za 1):ℕ→ℝ
|0=>zl u 0 0
|1=>zl u 0 1-zl u 0 0
|2=>zl u 0 2-zl u 0 0
|3=>zl u 0 3-zl u 0 0
|n+4=>
    let p:=cH.symm n
    ((5:ℝ)^(p.1+1))⁻¹*(zl u (p.1+1) (zd p.2.1 p.2.2)-zl u p.1 p.2.1)
lemma oU(u v:SR za 1)(n:ℕ):zD u n-zD v n=zD (zw u v) n:=by
 match n with
|0=>exact jj u v 0 0
|1=>
    simp only[zD,←jj];ring
|2=>
    simp only[zD,←jj];ring
|3=>
    simp only[zD,←jj];ring
|m+4=>
    simp only[zD,←jj];ring
lemma sh(u:SR za 1)
 (φ:E2→ℝ) (hφ:IT za φ) (n:ℕ):zD (zw u (zG za zh φ hφ)) n=zD u n:=by
 rw[←oU];have hz:zD (zG za zh φ hφ) n=0:=by
  match n with
 |0=>simp[zD,jh φ hφ]
 |1=>simp[zD,jh φ hφ]
 |2=>simp[zD,jh φ hφ]
 |3=>simp[zD,jh φ hφ]
 |m+4=>simp[zD,jh φ hφ]
 rw[hz,jJ]
def zJ{M:ℕ}(hM:0< M)(a:Fin M):Fin M:=⟨(a.val+1) % M,mod_lt _ hM⟩
def s8:pL (∀(u:SR za 1),Summable (fun n:ℕ=>|zD u (n+1)|) → Summable (fun g:ℕ=>((5:ℝ)^g)⁻¹*∑ e:Fin (4*7^g),|zl u g e-zl u g (zJ bJ e)|)∧(∑' g:ℕ,((5:ℝ)^g)⁻¹*∑ e:Fin (4*7^g),|zl u g e-zl u g (zJ bJ e)|)≤5*∑' n:ℕ,|zD u (n+1)|):=⟨fun u hs=>by
 let C:ℕ→ℝ:=fun g=>((5:ℝ)^g)⁻¹*∑ e:Fin (4*7^g),|zl u g e-zl u g (zJ bJ e)|
 let H:ℕ→ℝ:=fun g=>∑ e:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd e c)-zl u g e|
 have q:∀ g,0≤ C g:=fun g=>uN bn (vN fun _ _=>yA _)
 have qc:∀ g,0≤ H g:=fun g=>vN fun _ _=>vN fun _ _=>uN bn (yA _)
 have o:Summable (fun m:ℕ=>|zD u (m+4)|):=(summable_nat_add_iff 3).mpr hs;have s:(∑' m:ℕ,|zD u (m+4)|)+(|zD u 1| + |zD u 2| + |zD u 3|)=∑' n:ℕ,|zD u (n+1)| :=by
  rw[←hs.sum_add_tsum_nat_add 3,add_comm];simp only[vR,ySZ,gZ]
 have l:∀ G:ℕ,(∑ g∈range G,H g)≤∑' m:ℕ,|zD u (m+4)| :=by
  intro G
  let S:Finset (Σ g:ℕ,Fin (4*7^g)×Fin 7):=(range G).sigma (fun g=>yUV);have qo:(∑ g∈range G,H g)=∑ m∈S.image cH,|zD u (m+4)| :=by
   rw[ySM (fun _ _ _ _ h=>cH.injective h),ySG];refine vG rfl fun g _=>?_
   rw[Fintype.sum_prod_type];refine vG rfl fun e _=>vG rfl fun c _=>?_
   have hk:zD u (cH ⟨g,(e,c)⟩+4)=((5:ℝ)^(g+1))⁻¹*(zl u (g+1) (zd e c)-zl u g e):=by
    dsimp only[zD];rw[Equiv.symm_apply_apply]
   rw[hk,abs_mul,uO (bz (ao (g+1)).le)]
  rw[qo];exact o.sum_le_tsum _ (fun _ _=>yA _)
 have qt:C 0≤2*(|zD u 1| + |zD u 2| + |zD u 3|):=by
  simp only[C,pow_zero,inv_one,g7];change (∑ e:Fin 4,|zl u 0 e-zl u 0 (zJ (by norm_num) e)|)≤_;rw[Fin.sum_univ_four];have qm:zJ (vK 3) (0:Fin 4)=1:=rfl;have ql:zJ (vK 3) (1:Fin 4)=2:=rfl;have qk:zJ (vK 3) (2:Fin 4)=3:=rfl;have qj:zJ (vK 3) (3:Fin 4)=0:=rfl;rw[qm,ql,qk,qj];have qw: |zl u 0 1-zl u 0 2| ≤ |zD u 1| + |zD u 2| :=by
   simp only[zD];calc
    |zl u 0 1-zl u 0 2|
    = |(zl u 0 1-zl u 0 0)-(zl u 0 2-zl u 0 0)| :=gW abs (by ring)
    _≤_:=abs_sub _ _
  have qv: |zl u 0 2-zl u 0 3| ≤ |zD u 2| + |zD u 3| :=by
   simp only[zD];calc
    |zl u 0 2-zl u 0 3|
    = |(zl u 0 2-zl u 0 0)-(zl u 0 3-zl u 0 0)| :=gW abs (by ring)
    _≤_:=abs_sub _ _
  have qx: |zl u 0 0-zl u 0 1| = |zD u 1| :=by simp only[zD];exact dH _ _
  exact(gX (gX (gX (k1 qx) qw) qv) (le_refl |zD u 3|)).trans (k1 (by ring))
 have x:∀ g:ℕ,C (g+1)≤2*H g+(1/5)*C g:=by
  intro g
  have hM:0<4*7^g:=bJ;have f:0<4*7^(g+1):=bJ;simp only[C];rw[jg.1,mul_sum];have k:∀(e:Fin (4*7^g)) (c:Fin 7) (hc:c.val<6),zJ f (zd e c)=zd e ⟨c.val+1,Nat.succ_lt_succ hc⟩:=by
   intro e c hc
   ext;simp only[zJ,zd]
   have t:7*e.val+c.val+1<4*7^(g+1):=by have hi:=e.isLt;rw[gE];omega
   rw[vQ t,g9]
  have p:∀(e:Fin (4*7^g)),zJ f (zd e 6)=zd (zJ hM e) 0:=by
   intro e
   ext;simp only[zJ,zd,Fin.val_zero,v7]
   have h6:(6:Fin 7).val=6:=rfl;rw[h6]
   by_cases v:e.val+1=4*7^g
   · have h1:7*e.val+6+1=4*7^(g+1):=by rw[gE];omega
     rw[h1,v,Nat.mod_self,Nat.mod_self,gU]
   · have t:e.val+1<4*7^g:=by have:=e.isLt;omega
     have y:7*e.val+6+1<4*7^(g+1):=by rw[gE];omega
     rw[vQ t,vQ y];omega
  let d:Fin (4*7^g)→Fin 7→ℝ:=fun e c=>((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e c)-zl u g e|
  have j:∀ e:Fin (4*7^g),((5:ℝ)^(g+1))⁻¹*(∑ c:Fin 7,|zl u (g+1) (zd e c) -
     zl u (g+1) (zJ f (zd e c))|)≤(d e 0+2*d e 1+2*d e 2+2*d e 3+2*d e 4+2*d e 5+2*d e 6)+d (zJ hM e) 0+(1/5)*((5:ℝ)^g)⁻¹ * |zl u g e-zl u g (zJ hM e)| :=by
   intro e
   have qn:(∑ c:Fin 7,|zl u (g+1) (zd e c) -
    zl u (g+1) (zJ f (zd e c))|)= |zl u (g+1) (zd e 0)-zl u (g+1) (zJ f (zd e 0))| + |zl u (g+1) (zd e 1)-zl u (g+1) (zJ f (zd e 1))| + |zl u (g+1) (zd e 2)-zl u (g+1) (zJ f (zd e 2))| + |zl u (g+1) (zd e 3)-zl u (g+1) (zJ f (zd e 3))| + |zl u (g+1) (zd e 4)-zl u (g+1) (zJ f (zd e 4))| + |zl u (g+1) (zd e 5)-zl u (g+1) (zJ f (zd e 5))| + |zl u (g+1) (zd e 6)-zl u (g+1) (zJ f (zd e 6))| :=Fin.sum_univ_seven _
   rw[qn];have hb:∀(c:Fin 7) (hc:c.val<6),((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e c) -
     zl u (g+1) (zJ f (zd e c))| ≤ d e c+d e ⟨c.val+1,Nat.succ_lt_succ hc⟩:=by
    intro c hc;rw[k e c hc];simp only[d,←mul_add]
    refine yM ?_ bn
    calc
     |zl u (g+1) (zd e c) -
      zl u (g+1) (zd e ⟨c.val+1,Nat.succ_lt_succ hc⟩)|
     ≤ |zl u (g+1) (zd e c)-zl u g e| + |zl u g e -
        zl u (g+1) (zd e ⟨c.val+1,Nat.succ_lt_succ hc⟩)| :=uS _ _ _
     _=_:=by rw[dH (zl u g e)]
   have qp:((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e 6) -
    zl u (g+1) (zJ f (zd e 6))| ≤ d e 6+d (zJ hM e) 0+(1/5)*((5:ℝ)^g)⁻¹* |zl u g e-zl u g (zJ hM e)| :=by
    rw[p e];have w: |zl u (g+1) (zd e 6) -
     zl u (g+1) (zd (zJ hM e) 0)| ≤ |zl u (g+1) (zd e 6)-zl u g e| + |zl u g e-zl u g (zJ hM e)| + |zl u (g+1) (zd (zJ hM e) 0) -
      zl u g (zJ hM e)| :=by
     have t1:=uS (zl u (g+1) (zd e 6)) (zl u g e)
      (zl u (g+1) (zd (zJ hM e) 0))
     have t2:=uS (zl u g e) (zl u g (zJ hM e))
      (zl u (g+1) (zd (zJ hM e) 0))
     rw[dH (zl u g (zJ hM e))] at t2;rw[g9];exact t1.trans (bB t2 _)
    have hm:=yM w
     (bz (ao (g+1)).le)
    have qg:((5:ℝ)^(g+1))⁻¹=(1/5)*((5:ℝ)^g)⁻¹:=by rw[gE,mul_inv];ring
    simp only[d] at hm ⊢;have qe:((5:ℝ)^(g+1))⁻¹* |zl u g e-zl u g (zJ hM e)| =(1/5)*((5:ℝ)^g)⁻¹* |zl u g e-zl u g (zJ hM e)| :=by{rw[qg,gY]};exact hm.trans (k1 (by rw[mul_add,mul_add,qe];ring))
   have h0:((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e 0) -
    zl u (g+1) (zJ f (zd e 0))| ≤ d e 0+d e 1:=hb 0 (by norm_num)
   have h1:((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e 1) -
    zl u (g+1) (zJ f (zd e 1))| ≤ d e 1+d e 2:=hb 1 (by norm_num)
   have h2:((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e 2) -
    zl u (g+1) (zJ f (zd e 2))| ≤ d e 2+d e 3:=hb 2 (by norm_num)
   have h3:((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e 3) -
    zl u (g+1) (zJ f (zd e 3))| ≤ d e 3+d e 4:=hb 3 (by norm_num)
   have h4:((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e 4) -
    zl u (g+1) (zJ f (zd e 4))| ≤ d e 4+d e 5:=hb 4 (by norm_num)
   have h5:((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e 5) -
    zl u (g+1) (zJ f (zd e 5))| ≤ d e 5+d e 6:=hb 5 (by norm_num)
   calc
    ((5:ℝ)^(g+1))⁻¹*(
     |zl u (g+1) (zd e 0)-zl u (g+1) (zJ f (zd e 0))| + |zl u (g+1) (zd e 1)-zl u (g+1) (zJ f (zd e 1))| + |zl u (g+1) (zd e 2)-zl u (g+1) (zJ f (zd e 2))| + |zl u (g+1) (zd e 3)-zl u (g+1) (zJ f (zd e 3))| + |zl u (g+1) (zd e 4)-zl u (g+1) (zJ f (zd e 4))| + |zl u (g+1) (zd e 5)-zl u (g+1) (zJ f (zd e 5))| + |zl u (g+1) (zd e 6)-zl u (g+1) (zJ f (zd e 6))|)
    =((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e 0)-zl u (g+1) (zJ f (zd e 0))| +((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e 1)-zl u (g+1) (zJ f (zd e 1))| +((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e 2)-zl u (g+1) (zJ f (zd e 2))| +((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e 3)-zl u (g+1) (zJ f (zd e 3))| +((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e 4)-zl u (g+1) (zJ f (zd e 4))| +((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e 5)-zl u (g+1) (zJ f (zd e 5))| +((5:ℝ)^(g+1))⁻¹ * |zl u (g+1) (zd e 6)-zl u (g+1) (zJ f (zd e 6))| :=by ring
    _≤(d e 0+d e 1)+(d e 1+d e 2)+(d e 2+d e 3)+(d e 3+d e 4)+(d e 4+d e 5)+(d e 5+d e 6)+(d e 6+d (zJ hM e) 0+(1/5)*((5:ℝ)^g)⁻¹* |zl u g e-zl u g (zJ hM e)|):=gX (gX (gX (gX (gX (gX h0 h1) h2) h3) h4) h5) qp
    _=_:=by ring
  have z:(∑ e:Fin (4*7^g),d (zJ hM e) 0)=∑ e:Fin (4*7^g),d e 0:=by
   refine Fintype.sum_equiv
    { toFun:=zJ hM
      invFun:=fun b=>⟨(b.val+(4*7^g-1)) % (4*7^g),mod_lt _ hM⟩
      left_inv:=fun a=>by
       have r:∀(n m:ℕ),0< m→ n< m→((n+1) % m+(m-1)) % m=n:=by
        clear*-;intro n m hm hn
        by_cases hl:n+1=m
        · rw[hl,Nat.mod_self,gZ,vQ (Nat.sub_lt hm vX)];omega
        · have t:n+1< m:=by omega
          have h1:n+1+(m-1)=n+m:=by omega
          rw[vQ t,h1,wM,vQ hn]
       exact Fin.ext (r a.val (4*7^g) hM a.isLt)
      right_inv:=fun b=>by
       have r:∀(n m:ℕ),0< m→ n< m→((n+(m-1)) % m+1) % m=n:=by
        clear*-;intro n m hm hn
        rcases Nat.eq_zero_or_pos n with rfl|hpos
        · have h1:m-1+1=m:=Nat.sub_add_cancel hm
          rw[gZ,vQ (Nat.sub_lt hm vX),h1,Nat.mod_self]
        · have h1:n+(m-1)=(n-1)+m:=by omega
          have h2:n-1< m:=by omega
          have h3:n-1+1=n:=by omega
          rw[h1,wM,vQ h2,h3,vQ hn]
       exact Fin.ext (r b.val (4*7^g) hM b.isLt) } _ _ (fun _=>rfl)
  calc
   (∑ e:Fin (4*7^g),((5:ℝ)^(g+1))⁻¹*∑ c:Fin 7,|zl u (g+1) (zd e c) -
     zl u (g+1) (zJ f (zd e c))|)
   ≤∑ e:Fin (4*7^g),((d e 0+2*d e 1+2*d e 2+2*d e 3+2*d e 4+2*d e 5+2*d e 6)+d (zJ hM e) 0+(1/5)*((5:ℝ)^g)⁻¹* |zl u g e-zl u g (zJ hM e)|):=wS fun e _=>j e
   _≤2*H g+(1/5)*((5:ℝ)^g)⁻¹*∑ e:Fin (4*7^g),|zl u g e-zl u g (zJ hM e)| :=by
    simp only[vD,z,←mul_sum,gY];have qq:2*H g=∑ e:Fin (4*7^g),(2*d e 0+2*d e 1+2*d e 2+2*d e 3+2*d e 4+2*d e 5+2*d e 6):=by
     simp only[H,mul_sum];refine vG rfl fun e _=>?_
     rw[Fin.sum_univ_seven]
    have qr:0≤∑ e:Fin (4*7^g),d e 6:=vN fun e _=>uN bn (yA _)
    simp only[vD,←mul_sum] at qq;linarith
   _=2*H g+(1/5)*C g:=by simp only[C];ring
 have i:∀ G:ℕ,(∑ g∈range G,C g)≤5*∑' n:ℕ,|zD u (n+1)| :=by
  intro G
  cases G with
 |zero=>
     simp only[ySZ];exact uN (by norm_num) db
 |succ G=>
     have qd:(∑ g∈range (G+1),C g)=(∑ g∈range G,C (g+1))+C 0:=ySR C G;have qa:(∑ g∈range G,C (g+1))≤2*(∑ g∈range G,H g)+(1/5)*∑ g∈range G,C g:=by
      calc
       (∑ g∈range G,C (g+1))
       ≤∑ g∈range G,(2*H g+(1/5)*C g):=wS fun g _=>x g
       _=_:=by rw[vD,←mul_sum,←mul_sum]
     have qe:(∑ g∈range G,C g)≤∑ g∈range (G+1),C g:=by rw[vR];exact u8 (q G)
     have qs:=l G;have qi:0≤∑' m:ℕ,|zD u (m+4)| :=db;have qh:=uT (uT (yA (zD u 1)) (yA (zD u 2))) (yA (zD u 3));have r1:=gX (qa.trans (gX (yM qs aV.le) (yM qe (by norm_num)))) qt;rw[←qd] at r1;have r2:(4/5:ℝ)*∑ g∈range (G+1),C g≤2*∑' n:ℕ,|zD u (n+1)|:=by{rw[←s];have p:=u6 r1 ((1/5)*∑ g∈range (G+1),C g);exact(k1 (by ring)).trans (p.trans (k1 (by ring)))};have p:=yM r2 (by norm_num:(0:ℝ)≤5/4);rw[←gY,show (5/4:ℝ)*(4/5)=1 by norm_num,g7,←gY] at p;exact p.trans (yN (by norm_num) (s▸uT qi qh))
 have qb:=summable_of_sum_range_le q i;exact⟨qb,qb.tsum_le_of_sum_range_le i⟩⟩
def oT:pL (∃ aE:ℝ,1≤ aE ∧(∀ u:SR za 1,|zD u 0| ≤ aE*((∫ x in za,|u.val.1 x|)+∫ x in za,‖u.val.2 x‖))∧(∀ u:SR za 1,Summable (fun n:ℕ=>|zD u (n+1)|)∧(∑' n:ℕ,|zD u (n+1)|)≤ aE*∫ x in za,‖u.val.2 x‖)):=⟨by
 obtain⟨b7,ql,qp⟩:=m6.1;obtain⟨aJ,y,l⟩:=oN.1
 have y0:0≤ aJ:=uZ.trans y;have q0:0≤ b7:=uZ.trans ql;refine⟨25+12*aJ+b7+150,jZ (jZ (jZ (by norm_num:(1:ℝ)≤25) (uN (by norm_num:(0:ℝ)≤12) y0)) q0) (by norm_num:(0:ℝ)≤150),?_,?_⟩
 · intro u
   have qm:yI (fun x=>|u.val.1 x|) za vV:=(yL.mp u.property.1).norm;have t:0≤∫ x in za,‖u.val.2 x‖:=dv;have qb:0≤∫ x in za,|u.val.1 x| :=ko;have qk: |zE u 0 0| ≤25*∫ x in za,|u.val.1 x| :=by
    simp only[zE,zm,gZ,pow_one];rw[abs_mul,show |(5:ℝ)^2| =25 by norm_num];refine yM ?_ (by norm_num);calc
     |∫ x in ze 1 (zi 0 0).1 (zi 0 0).2,u.val.1 x|
     ≤∫ x in ze 1 (zi 0 0).1 (zi 0 0).2,|u.val.1 x| :=abs_integral_le_integral_abs
     _≤∫ x in za,|u.val.1 x| :=g6 qm (vF fun _=>yA _)
       (yB.trans (zB 0 0)).eventuallyLE
   have qj: |zl u 0 0-zE u 0 0| ≤ aJ*∫ x in za,‖u.val.2 x‖:=by
    have h1: |zl u 0 0-zE u 0 0| ≤((5:ℝ)^(0:ℕ))⁻¹*∑ a:Fin (4*7^0),|zl u 0 a-zE u 0 a| :=by
     simp only[pow_zero,inv_one,g7];exact vL
      (fun(j:Fin (4*7^0)) _=>yA (zl u 0 j-zE u 0 j))
      (fU 0)
    exact h1.trans (((l u).1.le_tsum 0 fun g _=>uN bn (vN fun _ _=>yA _)).trans (l u).2)
   have qn: |zD u 0| ≤ |zl u 0 0-zE u 0 0| + |zE u 0 0| :=by
    simpa only[zD,jR] using abs_add_le (zl u 0 0-zE u 0 0) (zE u 0 0)
   rw[mul_add];exact(qn.trans (gX qj qk)).trans (by rw[add_comm];exact gX (yN (jZ (jZ (jZ le_rfl (uN (by norm_num) y0)) q0) (by norm_num)) qb) (yN (jZ (jZ (le_add_of_nonneg_of_le (by norm_num) (le_mul_of_one_le_left y0 (by norm_num))) q0) (by norm_num)) t))
 · intro u
   have qq:yI (fun x=>‖u.val.2 x‖) za vV:=(yL.mp u.property.2.1).norm;have t:0≤∫ x in za,‖u.val.2 x‖:=dv;have q:∀ i j:ℤ,1≤ i∧i≤3→1≤ j∧j≤3→(∫ x in ze 1 i j,‖u.val.2 x‖)≤∫ x in za,‖u.val.2 x‖:=fun i j hi hj=>g6 qq (vF fun _=>yK _)
     (yB.trans (zN.1 i j hi hj)).eventuallyLE
   have b:∀(aS aw ax au:ℤ),(aS - ax).natAbs+(aw - au).natAbs=1→(1≤ aS∧aS≤3)→(1≤ aw∧aw≤3)→(1≤ ax∧ax≤3)→(1≤ au∧au≤3)→|zm 1 aS aw u.val.1-zm 1 ax au u.val.1| ≤20*∫ x in za,‖u.val.2 x‖:=by
    intro aS aw ax au bM hi1 hj1 hi2 hj2
    have h:=nr zh u 1 aS aw ax au bM
     (zN.1 aS aw hi1 hj1) (zN.1 ax au hi2 hj2)
    rw[pow_one] at h;have r:=yM (h.trans (yM (gX (q aS aw hi1 hj1) (q ax au hi2 hj2)) aV.le)) aB.le;rw[←gY,j6 aB.ne',g7] at r;exact r.trans (k1 (by ring))
   obtain⟨jc,m3,rX,rW⟩:=nt
   have b1:(1:ℤ)≤1∧(1:ℤ)≤3:=⟨le_rfl,wL (Int.natCast_nonneg 2)⟩;have b2:(1:ℤ)≤2∧(2:ℤ)≤3:=⟨wL uZ,wL uZ⟩;have b3:(1:ℤ)≤3∧(3:ℤ)≤3:=⟨b1.2,le_rfl⟩;have t2:=b 2 2 2 1 rfl b2 b2 b2 b1;have qh: |zE u 0 1-zE u 0 0| ≤40*∫ x in za,‖u.val.2 x‖:=by simp only[zE,gZ,jc,m3];exact(uS _ (zm 1 2 2 u.val.1) _).trans (gF (gX (b 3 2 2 2 rfl b3 b2 b2 b2) t2) (k1 (by ring)))
   have qg: |zE u 0 2-zE u 0 0| ≤40*∫ x in za,‖u.val.2 x‖:=by simp only[zE,gZ,jc,rX];exact(uS _ (zm 1 2 2 u.val.1) _).trans (gF (gX (b 2 3 2 2 rfl b2 b3 b2 b2) t2) (k1 (by ring)))
   have qf: |zE u 0 3-zE u 0 0| ≤40*∫ x in za,‖u.val.2 x‖:=by simp only[zE,gZ,jc,rW];exact(uS _ (zm 1 2 2 u.val.1) _).trans (gF (gX (b 1 2 2 2 rfl b1 b2 b2 b2) t2) (k1 (by ring)))
   have e:∀ r:Fin 4,|zl u 0 r-zE u 0 r| ≤ aJ*∫ x in za,‖u.val.2 x‖:=by
    intro r
    have h1: |zl u 0 r-zE u 0 r| ≤((5:ℝ)^(0:ℕ))⁻¹*∑ a:Fin (4*7^0),|zl u 0 a-zE u 0 a| :=by
     simp only[pow_zero,inv_one,g7];exact vL
      (fun(j:Fin (4*7^0)) _=>yA (zl u 0 j-zE u 0 j))
      (fU r)
    exact h1.trans (((l u).1.le_tsum 0 fun g _=>uN bn (vN fun _ _=>yA _)).trans (l u).2)
   have qi: |zD u 1| + |zD u 2| + |zD u 3| ≤(6*aJ+120)*∫ x in za,‖u.val.2 x‖:=by
    have hb:∀(r:Fin 4),|zl u 0 r-zl u 0 0| ≤ |zl u 0 r-zE u 0 r| + |zE u 0 r-zE u 0 0| + |zl u 0 0-zE u 0 0| :=fun r=>by
     exact(uS _ (zE u 0 r) _).trans (gF (bB (dH (zE u 0 0) (zl u 0 0)▸uS _ (zE u 0 0) _) _) (k1 (g9 _ _ _).symm))
    simp only[zD];exact(gX (gX ((hb 1).trans (gX (gX (e 1) qh) (e 0))) ((hb 2).trans (gX (gX (e 2) qg) (e 0)))) ((hb 3).trans (gX (gX (e 3) qf) (e 0)))).trans (k1 (by ring))
   have d:∀ F:Finset ℕ,(∑ m∈F,|zD u (m+4)|)≤(3*aJ+b7)*∫ x in za,‖u.val.2 x‖:=by
    intro F
    obtain⟨G,hG⟩:∃ G:ℕ,∀ m∈F,(cH.symm m).1< G:=⟨(F.sup fun m=>(cH.symm m).1)+1,fun m hm=>Nat.lt_succ_of_le (Finset.le_sup (f:=fun k=>(cH.symm k).1) hm)⟩
    let S:Finset (Σ g:ℕ,Fin (4*7^g)×Fin 7):=(range G).sigma (fun _=>yUV);have qc:F.image cH.symm⊆S:=by
     rw[fF];intro p hp;obtain⟨m,hm,rfl⟩:=fG.mp hp;exact Finset.mem_sigma.mpr ⟨fR.mpr (hG m hm),fU _⟩
    have qe:(∑ m∈F,|zD u (m+4)|)≤∑ g∈range G,∑ a:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd a c)-zl u g a| :=by
     let f:(Σ g:ℕ,Fin (4*7^g)×Fin 7)→ℝ:=fun p=>((5:ℝ)^(p.1+1))⁻¹* |zl u (p.1+1) (zd p.2.1 p.2.2)-zl u p.1 p.2.1|
     have qs:(∑ m∈F,|zD u (m+4)|)=∑ p∈F.image cH.symm,f p:=by
      rw[ySM (fun _ _ _ _ h=>cH.symm.injective h)];refine vG rfl fun m _=>?_
      simp only[zD,f,abs_mul,uO bn]
     have qr:(∑ p∈S,f p)=∑ g∈range G,∑ a:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd a c)-zl u g a| :=by
      rw[ySG];exact vG rfl fun g _=>Fintype.sum_prod_type _
     rw[qs,←qr];exact vS qc (fun _ _ _=>uN bn (yA _))
    have qd:(∑ g∈range G,∑ a:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd a c)-zl u g a|)≤(3*aJ+b7)*∫ x in za,‖u.val.2 x‖:=by
     have w:∀ g:ℕ,(∑ a:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd a c)-zl u g a|)≤((5:ℝ)^(g+1))⁻¹*(∑ j:Fin (4*7^(g+1)),|zl u (g+1) j-zE u (g+1) j|)+bw u g+(7/5)*(((5:ℝ)^g)⁻¹*∑ a:Fin (4*7^g),|zl u g a-zE u g a|):=by
      intro g
      have qo:∀(a:Fin (4*7^g)) (c:Fin 7),((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd a c)-zl u g a| ≤((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd a c)-zE u (g+1) (zd a c)| +((5:ℝ)^(g+1))⁻¹* |zE u (g+1) (zd a c)-zE u g a| +((5:ℝ)^(g+1))⁻¹ * |zl u g a-zE u g a| :=fun a c=>by
       have t1:=uS (zl u (g+1) (zd a c))
        (zE u (g+1) (zd a c)) (zl u g a)
       have t2:=uS (zE u (g+1) (zd a c))
        (zE u g a) (zl u g a)
       rw[dH (zE u g a) (zl u g a)] at t2
       exact(yM (t1.trans (bB t2 _)) (bz (ao (g+1)).le)).trans (k1 (by ring))
      calc
       (∑ a:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd a c)-zl u g a|)
       ≤∑ a:Fin (4*7^g),∑ c:Fin 7,(((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd a c)-zE u (g+1) (zd a c)| +((5:ℝ)^(g+1))⁻¹* |zE u (g+1) (zd a c)-zE u g a| +((5:ℝ)^(g+1))⁻¹ * |zl u g a-zE u g a|):=wS fun a _=>wS fun c _=>qo a c
       _=_:=by
        simp only[vD,bw]
        congr 1;congr 1
        · rw[jg.1,mul_sum]
          exact vG rfl fun a _=>(mul_sum _ _ _).symm
        · simp only[vW,Finset.card_univ,Fintype.card_fin,jB]
          rw[mul_sum,mul_sum];refine vG rfl fun a _=>?_
          rw[gE,mul_inv];push_cast;ring
     let D:ℕ→ℝ:=fun g=>((5:ℝ)^g)⁻¹*∑ a:Fin (4*7^g),|zl u g a-zE u g a|
     have v:∀ g,0≤ D g:=fun g=>uN bn (vN fun _ _=>yA _)
     have qv:(∑ g∈range G,D (g+1))≤ aJ*∫ x in za,‖u.val.2 x‖:=by
      have z:(∑ g∈range G,D (g+1))≤∑ g∈range (G+1),D g:=by rw[ySR];exact u8 (v 0)
      exact z.trans (((l u).1.sum_le_tsum _ fun g _=>v g).trans (l u).2)
     have qw:(∑ g∈range G,D g)≤ aJ*∫ x in za,‖u.val.2 x‖ :=((l u).1.sum_le_tsum _ fun g _=>v g).trans (l u).2
     have qu:(∑ g∈range G,bw u g)≤ b7*∫ x in za,‖u.val.2 x‖ :=(qp u).1 G;calc
      (∑ g∈range G,∑ a:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd a c)-zl u g a|)
      ≤∑ g∈range G,(D (g+1)+bw u g+(7/5)*D g):=wS fun g _=>w g
      _=(∑ g∈range G,D (g+1))+(∑ g∈range G,bw u g)+(7/5)*∑ g∈range G,D g:=by
       rw[vD,vD,←mul_sum]
      _≤(3*aJ+b7)*∫ x in za,‖u.val.2 x‖:=by
       have hI:0≤∫ x in za,‖u.val.2 x‖:=dv;nlinarith
    exact qe.trans qd
   have o:Summable (fun m:ℕ=>|zD u (m+4)|):=summable_of_sum_le (fun _=>yA _) d;have qa:(∑' m:ℕ,|zD u (m+4)|)≤(3*aJ+b7)*∫ x in za,‖u.val.2 x‖ :=o.tsum_le_of_sum_le d;have s:Summable (fun n:ℕ=>|zD u (n+1)|):=(summable_nat_add_iff 3).mp o
   refine⟨s,?_⟩
   have qt: |zD u 1| + |zD u 2| + |zD u 3| +(∑' m:ℕ,|zD u (m+4)|)=∑' n:ℕ,|zD u (n+1)| :=by
    have h:=s.sum_add_tsum_nat_add 3;simp only[vR,ySZ,gZ] at h;exact h
   rw[←qt];exact(gX qi qa).trans (by rw[←add_mul];exact yN (by rw[show 25+12*aJ+b7+150=(6*aJ+120+(3*aJ+b7))+(55+3*aJ) by ring];exact u8 (uT (by norm_num) (uN dw.le y0))) dv)⟩
lemma fT{ι:Type*}(s:Finset ι)
 (L:ι→E2 →L[ℝ] ℝ)(v:E2):(∑ a∈s,L a) v=∑ a∈s,L a v:=by
 classical
 refine yIN s (by simp) fun a t ha ih=>?_
 rw[ySI ha,ySI ha,add_apply,ih]
def bc(t:ℝ):ℝ:=yS (8*t+2)*yS (10-8*t)
def sc:pL (ContDiff ℝ ∞ bc∧(∀ t,0≤ bc t∧bc t≤1)∧(∀ t,t∈Icc (0:ℝ) 1→ bc t=1)∧(∀ t,t≤ -(1:ℝ)/4∨(5:ℝ)/4≤ t→ bc t=0)∧∃ Kb:ℝ,1≤ Kb∧∀ t,|deriv bc t| ≤ Kb):=⟨by
 have d:ContDiff ℝ ∞ bc:=(yS.contDiff.comp ((uE.mul contDiff_id).add uE)).mul
   (yS.contDiff.comp (uE.sub (uE.mul contDiff_id)))
 have i:∀ t,0≤ bc t∧bc t≤1:=fun t=>⟨uN (yS.nonneg _) (yS.nonneg _),mul_le_one₀ (yS.le_one _) (yS.nonneg _)
    (yS.le_one _)⟩
 have c:∀ t,t∈Icc (0:ℝ) 1→ bc t=1:=fun t ht=>by
  simp only[bc];rw[yS.one_of_one_le (nR (a:=0) (b:=2) (uN (by norm_num:(0:ℝ)≤8) ht.1) le_rfl (by norm_num)),yS.one_of_one_le (bU (a:=10) (b:=8*1) le_rfl (yM ht.2 (by norm_num:(0:ℝ)≤8)) (by norm_num)),g7]
 have a:∀ t,t≤ -(1:ℝ)/4∨(5:ℝ)/4≤ t→ bc t=0:=fun t ht=>by
  simp only[bc];rcases ht with h1|h2
  · rw[yS.zero_of_nonpos (gr (yM h1 (by norm_num:(0:ℝ)≤8)) le_rfl (by norm_num)),jF]
  · rw[yS.zero_of_nonpos (nN le_rfl (yM h2 (by norm_num:(0:ℝ)≤8)) (by norm_num)),gU]
 have b:Continuous (fun t=>deriv bc t):=d.continuous_deriv (by simp);obtain⟨bC,_,ht₀⟩:=uQ.exists_isMaxOn
  (f:=fun t=>|deriv bc t|)
  (⟨0,by norm_num,by norm_num⟩:(Icc (-(1:ℝ)) 2).Nonempty) b.abs.continuousOn
 refine⟨d,i,c,a,max (1:ℝ) |deriv bc bC|,uF _ _,fun t=>?_⟩
 by_cases ht:t∈Icc (-(1:ℝ)) 2
 · have e: |deriv bc t| ≤ |deriv bc bC| :=isMaxOn_iff.mp ht₀ t ht
   exact e.trans (uR (1:ℝ) |deriv bc bC|)
 · have h:deriv bc t=0:=by
    have g:bc=ᶠ[nhds t] (fun _=>(0:ℝ)):=by
     rw[mem_Icc] at ht;rcases not_and_or.mp ht with h1|h2
     · filter_upwards [Iio_mem_nhds ((not_le.mp h1).trans_le (by norm_num:-(1:ℝ)≤ -(1:ℝ)/4))] with s hs
       exact a s (.inl hs.le)
     · filter_upwards [Ioi_mem_nhds (uX (by norm_num:(5:ℝ)/4≤2) (not_le.mp h2))] with s hs
       exact a s (.inr hs.le)
    rw[g.deriv_eq,deriv_const]
   rw[h,abs_zero];exact uZ.trans (uF (1:ℝ) |deriv bc bC|)⟩
def zL(k:ℕ)(p:ℤ×ℤ)(x:E2):ℝ:=bc ((5:ℝ)^k*x 0-(p.1:ℝ))*bc ((5:ℝ)^k*x 1-(p.2:ℝ))
def sg:pL (∃ Kr:ℝ,1≤ Kr∧(∀ k p,ContDiff ℝ ∞ (zL k p))∧(∀ k p x,0≤ zL k p x∧zL k p x≤1)∧(∀ k p x,x∈closure (ze k p.1 p.2)→ zL k p x=1)∧(∀ k p x,x∉zb k p.1 p.2→ zL k p x=0)∧(∀ k p,tsupport (zL k p)⊆closure (zb k p.1 p.2))∧(∀ k p x,‖gV (zL k p) x‖≤ Kr*(5:ℝ)^k)):=⟨by
 obtain⟨f,d,g,a,Kb,qb,h⟩:=sc.1
 have j:ContDiff ℝ ∞ (fun x:E2=>x 0):=(wP (𝕜:=ℝ) (0:Fin 2)).contDiff;have i:ContDiff ℝ ∞ (fun x:E2=>x 1):=(wP (𝕜:=ℝ) (1:Fin 2)).contDiff
 refine⟨4*Kb,gF qb (le_mul_of_one_le_left (uZ.trans qb) e7),?_,?_,?_,?_,?_,?_⟩
 · intro k p
   exact(f.comp ((uE.mul j).sub uE)).mul
    (f.comp ((uE.mul i).sub uE))
 · intro k p x
   exact⟨uN (d _).1 (d _).1,mul_le_one₀ (d _).2 (d _).1 (d _).2⟩
 · intro k p x hx
   have u:ze k p.1 p.2⊆
    {y:E2 |
     (p.1:ℝ)/(5:ℝ)^k≤ y 0∧y 0≤((p.1:ℝ)+1)/(5:ℝ)^k∧(p.2:ℝ)/(5:ℝ)^k≤ y 1∧y 1≤((p.2:ℝ)+1)/(5:ℝ)^k}:=fun y hy=>⟨hy.1.le,hy.2.1.le,hy.2.2.1.le,hy.2.2.2.le⟩
   have c:IsClosed {y:E2 |
    (p.1:ℝ)/(5:ℝ)^k≤ y 0∧y 0≤((p.1:ℝ)+1)/(5:ℝ)^k∧(p.2:ℝ)/(5:ℝ)^k≤ y 1∧y 1≤((p.2:ℝ)+1)/(5:ℝ)^k}:=(jA yC j.continuous).inter
     ((jA j.continuous yC).inter
      ((jA yC i.continuous).inter
       (jA i.continuous yC)))
   obtain⟨dm,bW,fN,hZ⟩:=g4 u c hx
   have h5:(0:ℝ)<(5:ℝ)^k:=ao k;have G{c u:ℝ}(p:c≤ u*(5:ℝ)^k)(q:u*(5:ℝ)^k≤ c+1):(0:ℝ)≤(5:ℝ)^k*u-c∧(5:ℝ)^k*u-c≤1:=⟨jP.mpr (gG u _▸p),sub_le_iff_le_add'.mpr (gG u _▸q)⟩;rw[jG h5] at dm fN;rw[v0 h5] at bW hZ;simp only[zL];rw[g _ (G dm bW),g _ (G fN hZ),g7]
 · intro k p x hx
   have h5:(0:ℝ)<(5:ℝ)^k:=ao k
   change ¬(((p.1:ℝ)-1/4)/(5:ℝ)^k< x 0∧x 0<((p.1:ℝ)+5/4)/(5:ℝ)^k∧((p.2:ℝ)-1/4)/(5:ℝ)^k< x 1∧x 1<((p.2:ℝ)+5/4)/(5:ℝ)^k) at hx;simp only[zL]
   by_cases h1:((p.1:ℝ)-1/4)/(5:ℝ)^k< x 0
   · by_cases h2:x 0<((p.1:ℝ)+5/4)/(5:ℝ)^k
     · by_cases h3:((p.2:ℝ)-1/4)/(5:ℝ)^k< x 1
       · have h4:((p.2:ℝ)+5/4)/(5:ℝ)^k≤ x 1:=vY fun h4=>hx (show x∈zb k p.1 p.2 from ⟨h1,h2,h3,h4⟩)
         rw[a ((5:ℝ)^k*x 1-p.2) (.inr (le_sub_iff_add_le'.mpr (gG (x 1) _▸(jG h5).mp h4))),gU]
       · rw[a ((5:ℝ)^k*x 1-p.2) (.inl (by rw[neg_div];exact sub_le_iff_le_add'.mpr (by simpa only[jU,gG (x 1)] using (v0 h5).mp (vY h3)))),gU]
     · rw[a _ (.inr (le_sub_iff_add_le'.mpr (gG (x 0) _▸(jG h5).mp (vY h2)))),jF]
   · rw[a _ (.inl (by rw[neg_div];exact sub_le_iff_le_add'.mpr (by simpa only[jU,gG (x 0)] using (v0 h5).mp (vY h1)))),jF]
 · intro k p
   refine g4 (fun x hx=>?_) jN
   refine yB ?_
   by_contra hnf
   apply(Function.mem_support.mp hx)
   have h5:(0:ℝ)<(5:ℝ)^k:=ao k
   change ¬(((p.1:ℝ)-1/4)/(5:ℝ)^k< x 0∧x 0<((p.1:ℝ)+5/4)/(5:ℝ)^k∧((p.2:ℝ)-1/4)/(5:ℝ)^k< x 1∧x 1<((p.2:ℝ)+5/4)/(5:ℝ)^k) at hnf;simp only[zL]
   by_cases h1:((p.1:ℝ)-1/4)/(5:ℝ)^k< x 0
   · by_cases h2:x 0<((p.1:ℝ)+5/4)/(5:ℝ)^k
     · by_cases h3:((p.2:ℝ)-1/4)/(5:ℝ)^k< x 1
       · have h4:((p.2:ℝ)+5/4)/(5:ℝ)^k≤ x 1:=vY fun h4=>hnf ⟨h1,h2,h3,h4⟩
         rw[a ((5:ℝ)^k*x 1-p.2) (.inr (le_sub_iff_add_le'.mpr (gG (x 1) _▸(jG h5).mp h4))),gU]
       · rw[a ((5:ℝ)^k*x 1-p.2) (.inl (by rw[neg_div];exact sub_le_iff_le_add'.mpr (by simpa only[jU,gG (x 1)] using (v0 h5).mp (vY h3)))),gU]
     · rw[a _ (.inr (le_sub_iff_add_le'.mpr (gG (x 0) _▸(jG h5).mp (vY h2)))),jF]
   · rw[a _ (.inl (by rw[neg_div];exact sub_le_iff_le_add'.mpr (by simpa only[jU,gG (x 0)] using (v0 h5).mp (vY h1)))),jF]
 · intro k p x
   have e:DifferentiableAt ℝ (zL k p) x:=(((f.comp ((uE.mul j).sub uE)).mul (f.comp ((uE.mul i).sub uE))).differentiable b8).differentiableAt;have df:=f.differentiable b8;have H (z b:ℝ):HasDerivAt (fun t:ℝ=>(5:ℝ)^k*(z+t)-b) ((5:ℝ)^k) 0:=by simpa using (((hasDerivAt_id (0:ℝ)).const_add z).const_mul ((5:ℝ)^k)).sub_const b
   have E (u:Fin 2):HasDerivAt (fun t:ℝ=>zL k p (x+t•single 2 u (1:ℝ))) (fderiv ℝ (zL k p) x (single 2 u 1)) 0:=by have g0:HasDerivAt (fun t:ℝ=>x+t•single 2 u (1:ℝ)) (single 2 u (1:ℝ)) 0:=by{simpa using ((hasDerivAt_id (0:ℝ)).smul_const (single 2 u (1:ℝ))).const_add x};exact(show HasFDerivAt (zL k p) (fderiv ℝ (zL k p) x) (x+(0:ℝ)•single 2 u (1:ℝ)) by simpa using e.hasFDerivAt).comp_hasDerivAt 0 g0
   have q:fderiv ℝ (zL k p) x (single 2 (0:Fin 2) 1)=deriv bc ((5:ℝ)^k*x 0-(p.1:ℝ))*(5:ℝ)^k*bc ((5:ℝ)^k*x 1-(p.2:ℝ)):=(E 0).unique (by have hg:(fun t:ℝ=>zL k p (x+t•single 2 (0:Fin 2) (1:ℝ)))=(fun t:ℝ=>bc ((5:ℝ)^k*(x 0+t)-(p.1:ℝ))*bc ((5:ℝ)^k*x 1-(p.2:ℝ))):=by{ext t;simp[zL]};rw[hg];simpa[v7] using (df.differentiableAt.hasDerivAt.comp (0:ℝ) (H (x 0) p.1)).mul_const (bc ((5:ℝ)^k*x 1-(p.2:ℝ))));have o:fderiv ℝ (zL k p) x (single 2 (1:Fin 2) 1)=bc ((5:ℝ)^k*x 0-(p.1:ℝ))*(deriv bc ((5:ℝ)^k*x 1-(p.2:ℝ))*(5:ℝ)^k):=(E 1).unique (by have hg:(fun t:ℝ=>zL k p (x+t•single 2 (1:Fin 2) (1:ℝ)))=(fun t:ℝ=>bc ((5:ℝ)^k*x 0-(p.1:ℝ))*bc ((5:ℝ)^k*(x 1+t)-(p.2:ℝ))):=by{ext t;simp[zL]};rw[hg];simpa[v7] using (df.differentiableAt.hasDerivAt.comp (0:ℝ) (H (x 1) p.2)).const_mul (bc ((5:ℝ)^k*x 0-(p.1:ℝ))));have w: |fderiv ℝ (zL k p) x (single 2 (0:Fin 2) 1)| ≤ Kb*(5:ℝ)^k:=by
    rw[q,abs_mul,abs_mul,uO (ao k).le,uO (d _).1];calc
     |deriv bc _| * (5:ℝ)^k*bc _
     ≤ |deriv bc _| * (5:ℝ)^k*1:=yM (d _).2 (uN (yA _) (ao k).le)
     _≤ Kb*(5:ℝ)^k:=by rw[g8];exact yN (h _) (ao k).le
   have v: |fderiv ℝ (zL k p) x (single 2 (1:Fin 2) 1)| ≤ Kb*(5:ℝ)^k:=by
    rw[o,abs_mul,uO (d _).1,abs_mul,uO (ao k).le];calc
     bc _ * (|deriv bc _| * (5:ℝ)^k)
     ≤1*(|deriv bc _| * (5:ℝ)^k):=yN (d _).2 (uN (yA _) (ao k).le)
     _≤ Kb*(5:ℝ)^k:=by rw[g7];exact yN (h _) (ao k).le
   rw[gV,EuclideanSpace.norm_eq,Fin.sum_univ_two];dsimp only;simp only[j9];have h5:(0:ℝ)≤ Kb*(5:ℝ)^k:=uN ((yA _).trans (h 0)) (ao k).le;calc
    sqrt (|fderiv ℝ (zL k p) x (single 2 0 1)| ^ 2+ |fderiv ℝ (zL k p) x (single 2 1 1)| ^ 2)
    ≤ sqrt ((4*Kb*(5:ℝ)^k)^2):=yQL ((gX (pow_le_pow_left₀ (yA _) (by assumption) 2) (pow_le_pow_left₀ (yA _) v 2)).trans (by rw[←two_mul,show (4*Kb*(5:ℝ)^k)^2=16*(Kb*(5:ℝ)^k)^2 by ring];exact yN (by norm_num) (v8 _)))
    _=4*Kb*(5:ℝ)^k:=sqrt_sq (by rw[gY];exact uN cd.le h5)⟩
def kK:pL (∀(k:ℕ)(i j:ℤ),(vV (zb k i j)).toReal=(9/4:ℝ)/((5:ℝ)^k)^2):=⟨fun k i j=>by
 let e:E2 ≃ᵐ ℝ×ℝ:=(MeasurableEquiv.toLp 2 (Fin 2→ℝ)).symm.trans (MeasurableEquiv.finTwoArrow (α:=ℝ));have d:MeasurePreserving e vV vV:=(PiLp.volume_preserving_ofLp (Fin 2)).trans (volume_preserving_finTwoArrow ℝ);let Ix:=Ioo (((i:ℝ)-1/4)/(5:ℝ)^k) (((i:ℝ)+5/4)/(5:ℝ)^k);let Iy:=Ioo (((j:ℝ)-1/4)/(5:ℝ)^k) (((j:ℝ)+5/4)/(5:ℝ)^k);have c:zb k i j=e ⁻¹' (Ix×ˢIy):=by
  ext x;have g:(e x).1=x 0:=rfl;have f:(e x).2=x 1:=rfl;exact⟨fun⟨p,q,r,s⟩=>⟨⟨p,q⟩,r,s⟩,fun⟨⟨p,q⟩,r,s⟩=>⟨p,q,r,s⟩⟩
 rw[c,d.measure_preimage ((isOpen_Ioo.prod isOpen_Ioo).measurableSet).nullMeasurableSet,Measure.volume_eq_prod,Measure.prod_prod,yVI,yVI];have b:∀ a:ℝ,((a+5/4)/(5:ℝ)^k-(a-1/4)/(5:ℝ)^k)=(3/2:ℝ)/(5:ℝ)^k:=fun a=>by ring
 have q0:(0:ℝ)≤(3/2:ℝ)/(5:ℝ)^k:=div_nonneg (by norm_num) (ao k).le;rw[b,b,←ofReal_mul q0,gT (uN q0 q0)];ring⟩
lemma bG(k:ℕ)(i j:ℤ):IsOpen (zb k i j):=by
 have b:Continuous (fun x:E2=>x 0):=(continuous_apply 0).comp (PiLp.continuous_ofLp 2 _);have a:Continuous (fun x:E2=>x 1):=(continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
 exact(g5 yC b).inter
  ((g5 b yC).inter
   ((g5 yC a).inter (g5 a yC)))
def oL:pL (∀(a:ℕ→ Finset (ℤ×ℤ))(k:ℕ)(p:ℤ×ℤ),((a k).filter (fun q=>(q.1-p.1).natAbs≤1∧(q.2-p.2).natAbs≤1)).card≤9):=⟨fun a k p=>by
 let c:Finset (ℤ×ℤ):=(y3 (p.1-1) (p.1+1))×ˢ(y3 (p.2-1) (p.2+1));have b:(a k).filter (fun q=>(q.1-p.1).natAbs≤1∧(q.2-p.2).natAbs≤1)⊆c:=by
  rw[fF];intro q hq;obtain⟨h1,h2⟩:=(fH.mp hq).2;exact fQ.mpr ⟨fJ.mpr (fk 1 rfl h1),fJ.mpr (fk 1 rfl h2)⟩
 calc
  _≤ c.card:=fL b
  _=(y3 (p.1-1) (p.1+1)).card*(y3 (p.2-1) (p.2+1)).card:=card_product _ _
  _=9:=by
   rw[Int.card_Icc,Int.card_Icc,ex p.1 1 1,ex p.2 1 1];rfl⟩
def s5:pL (∀{k:ℕ}{p q:ℤ×ℤ},(zb k p.1 p.2∩zb k q.1 q.2).Nonempty → (q.1-p.1).natAbs≤1∧(q.2-p.2).natAbs≤1):=⟨fun {k} {p} {q} h=>by
 obtain⟨x,hp,hq⟩:=h
 have h5:(0:ℝ)<(5:ℝ)^k:=ao k;have j:=(uG h5).mp hp.1;have i:=(uH h5).mp hp.2.1;have e:=(uG h5).mp hq.1;have d:=(uH h5).mp hq.2.1;have g:=(uG h5).mp hp.2.2.1;have f:=(uH h5).mp hp.2.2.2;have c:=(uG h5).mp hq.2.2.1;have b:=(uH h5).mp hq.2.2.2;have P {u v:ℤ}(h1:(-2:ℝ)<(u:ℝ)-v)(h2:(u:ℝ)-v<2):(u-v).natAbs≤1:=dc 1 rfl (Int.add_one_le_iff.mpr (by exact_mod_cast h1)) (Int.le_sub_one_iff.mpr (by exact_mod_cast h2));have Q{u v w:ℝ}(p:u-1/4< w)(q:w< v+5/4):(-2:ℝ)< v-u:=uX (by norm_num:(-2:ℝ)≤ -(3/2)) (by{have r:=u7 (p.trans q) (u+5/4);rwa[show u-1/4-(u+5/4)= -(3/2) by ring,show v+5/4-(u+5/4)=v-u by ring] at r});have R{u v:ℝ}(h:(-2:ℝ)< u-v):v-u<2:=by{have r:=neg_lt_neg h;rwa[neg_sub,neg_neg] at r};exact⟨P (Q j d) (R (Q e i)),P (Q g b) (R (Q c f))⟩⟩
def oM:pL (∀{k:ℕ}{p q:ℤ×ℤ},(zb (k+1) p.1 p.2∩zb k q.1 q.2).Nonempty → p∈y3 (5*q.1-3) (5*q.1+7)×ˢy3 (5*q.2-3) (5*q.2+7)∧q∈y3 (p.1/5-2) (p.1/5+2)×ˢy3 (p.2/5-2) (p.2/5+2)):=⟨fun {k} {p} {q} h=>by
 obtain⟨x,hp,hq⟩:=h
 have h5:(0:ℝ)<(5:ℝ)^k:=ao k;have a:(0:ℝ)<(5:ℝ)^(k+1):=ao (k+1);have e:=(uG a).mp hp.1;have d:=(uH a).mp hp.2.1;have j:=(uG h5).mp hq.1;have i:=(uH h5).mp hq.2.1;have c:=(uG a).mp hp.2.2.1;have b:=(uH a).mp hp.2.2.2;have g:=(uG h5).mp hq.2.2.1;have f:=(uH h5).mp hq.2.2.2;rw[gE] at e d c b;have A{u v w:ℝ}(p:u-1/4< w)(q:w*5< v+5/4):5*u-4< v:=uX (by{rw[show 5*u-4=(u-1/4)*5-5/4-(3/2:ℝ) by ring];exact jQ _ (by norm_num:(0:ℝ)≤3/2)}) (sub_lt_iff_lt_add.mpr ((mul_lt_mul_of_pos_right p aB).trans q));have B{u v w:ℝ}(p:v-1/4< w*5)(q:w< u+5/4):v<5*u+(7+1):=(sub_lt_iff_lt_add.mp (p.trans (mul_lt_mul_of_pos_right q aB))).trans_le (by{rw[show 5*u+(7+1)=(u+5/4)*5+1/4+(3/2:ℝ) by ring];exact u8 (by norm_num:(0:ℝ)≤3/2)});simp only[←gY] at e d c b;have o:(5*q.1-3:ℤ)≤ p.1:=by rw[show (5*q.1-3:ℤ)=5*q.1-4+1 by ring];exact Int.add_one_le_iff.mpr (by exact_mod_cast A j d)
 have n:p.1≤5*q.1+7:=Int.le_of_lt_add_one (by rw[g9];exact_mod_cast B e i);have m:(5*q.2-3:ℤ)≤ p.2:=by rw[show (5*q.2-3:ℤ)=5*q.2-4+1 by ring];exact Int.add_one_le_iff.mpr (by exact_mod_cast A g b)
 have l:p.2≤5*q.2+7:=Int.le_of_lt_add_one (by rw[g9];exact_mod_cast B c f)
 exact⟨fQ.mpr ⟨fJ.mpr ⟨o,n⟩,fJ.mpr ⟨m,l⟩⟩,fQ.mpr ⟨fJ.mpr (by omega),fJ.mpr (by omega)⟩⟩⟩
def bp{M:ℕ}(hM:0< M)(a:Fin M)(s:ℕ):Fin M:=⟨(a.val+s) % M,mod_lt _ hM⟩
def oR:pL (∀{M:ℕ}(hM:0< M)(f:Fin M→ℝ)(a b:Fin M)(D:ℕ),zy a b≤ D → |f a-f b| ≤(∑ s∈range D,|f (bp hM a s)-f (zJ hM (bp hM a s))|)+(∑ s∈range D,|f (bp hM b s)-f (zJ hM (bp hM b s))|)):=⟨fun {M} hM f a b _ hD=>by
 have d:∀(x:Fin M) (m:ℕ),|f x-f (bp hM x m)| ≤∑ s∈range m,|f (bp hM x s)-f (zJ hM (bp hM x s))| :=by
  intro x m
  induction m with
 |zero=>
     have h0:bp hM x 0=x:=Fin.ext (by simp[bp,vQ x.isLt]);simp[h0]
 |succ m ih=>
     have h:bp hM x (m+1)=zJ hM (bp hM x m):=Fin.ext (by
       dsimp only[bp,zJ];rw[Nat.mod_add_mod,g9])
     rw[vR,h];exact(uS (f x) (f (bp hM x m)) _).trans (add_le_add_left ih _)
 have e:∀ x:Fin M,∀ s:ℕ,0≤ |f (bp hM x s)-f (zJ hM (bp hM x s))| :=fun _ _=>yA _
 have c:∀(x y:Fin M),bp hM x ((y.val+M-x.val) % M)=y:=fun x y=>by
  ext;dsimp only[bp]
  rw[Nat.add_mod_mod,show x.val+(y.val+M-x.val)=y.val+M by
   have:=x.isLt;omega,wM,vQ y.isLt]
 rcases min_le_iff.mp hD with h1|h2
 · have hb:bp hM b ((a.val+M-b.val) % M)=a:=c b a
   have g:=(d b ((a.val+M-b.val) % M)).trans
    (vS (Finset.range_mono h1) fun s _ _=>e b s)
   rw[hb,abs_sub_comm] at g;exact le_add_of_nonneg_of_le (vN fun s _=>e a s) g
 · have ha:bp hM a ((b.val+M-a.val) % M)=b:=c a b
   have g:=(d a ((b.val+M-a.val) % M)).trans
    (vS (Finset.range_mono h2) fun s _ _=>e a s)
   rw[ha] at g;exact jZ g (vN fun s _=>e b s)⟩
def s9:pL (∀{M:ℕ}(hM:0< M)(h:Fin M→ℝ)(s:ℕ),(∑ a:Fin M,h (bp hM a s))=∑ a:Fin M,h a):=⟨fun {M} hM h s=>by
 induction s with
|zero=>
    refine vG rfl fun a _=>gW h ?_
    exact Fin.ext (by simp[bp,vQ a.isLt])
|succ s ih=>
    have h1:∀ a:Fin M,bp hM a (s+1)=bp hM (zJ hM a) s:=fun a=>Fin.ext (by
      dsimp only[bp,zJ];rw[Nat.mod_add_mod,g9,add_comm 1 s,←g9])
    simp_rw[h1]
    have i:(∑ a:Fin M,h (bp hM (zJ hM a) s))=∑ b:Fin M,h (bp hM b s):=Fintype.sum_equiv
      { toFun:=zJ hM
        invFun:=fun b=>⟨(b.val+(M-1)) % M,mod_lt _ hM⟩
        left_inv:=fun a=>Fin.ext (by
         have ha:=a.isLt;clear ih h1 h;dsimp only[zJ]
         by_cases hl:a.val+1=M
         · rw[hl,Nat.mod_self,gZ,vQ (Nat.sub_lt hM Nat.one_pos)];omega
         · rw[vQ (Nat.lt_of_le_of_ne ha hl),Nat.succ_eq_add_one,g9,Nat.add_comm 1,Nat.sub_add_cancel hM,wM,vQ ha])
        right_inv:=fun b=>Fin.ext (by
         have hb:=b.isLt;clear ih h1 h;dsimp only[zJ]
         by_cases h0:b.val=0
         · rw[h0,gZ,vQ (Nat.sub_lt hM Nat.one_pos),Nat.sub_add_cancel hM,Nat.mod_self]
         · have b1:1≤ b.val:=Nat.pos_of_ne_zero h0
           rw[←Nat.sub_add_cancel b1,g9,Nat.add_comm 1,Nat.sub_add_cancel hM,wM,vQ (uX (Nat.sub_le _ _) hb),Nat.sub_add_cancel b1,vQ hb]) }
      _ _ (fun _=>rfl)
    exact i.trans ih⟩
def s6:pL (∀(u:SR za 1),Summable (fun n:ℕ=>|zD u (n+1)|) → ∀(G:ℕ),(∑ g∈range G,((5:ℝ)^(g+1))⁻¹^2*∑ idx:Fin (4*7^g),|zl u g idx|)≤(|zD u 0| +∑' n:ℕ,|zD u (n+1)|)):=⟨fun u hs G=>by
 let A:ℕ→ℝ:=fun g=>((5:ℝ)^(g+1))⁻¹^2*∑ idx:Fin (4*7^g),|zl u g idx|
 let H:ℕ→ℝ:=fun g=>∑ idx:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd idx c)-zl u g idx|
 have e:∀ g,0≤ A g:=fun g=>uN (v8 _) (vN fun _ _=>yA _)
 have a:Summable (fun m:ℕ=>|zD u (m+4)|):=(summable_nat_add_iff 3).mpr hs;have s: |zD u 1| + |zD u 2| + |zD u 3| +(∑' m:ℕ,|zD u (m+4)|)=∑' n:ℕ,|zD u (n+1)| :=by
  have h:=hs.sum_add_tsum_nat_add 3;simp only[vR,ySZ,gZ] at h;exact h
 have v:A 0≤(4/25) * |zD u 0| +(1/25)*(|zD u 1| + |zD u 2| + |zD u 3|):=by
  change ((5:ℝ)^1)⁻¹^2*(∑ idx:Fin 4,|zl u 0 idx|)≤_;rw[Fin.sum_univ_four]
  have h1: |zl u 0 1| ≤ |zD u 1| + |zD u 0| :=by
   simpa only[zD,jR] using
    abs_add_le (zl u 0 1-zl u 0 0) (zl u 0 0)
  have h2: |zl u 0 2| ≤ |zD u 2| + |zD u 0| :=by
   simpa only[zD,jR] using
    abs_add_le (zl u 0 2-zl u 0 0) (zl u 0 0)
  have h3: |zl u 0 3| ≤ |zD u 3| + |zD u 0| :=by
   simpa only[zD,jR] using
    abs_add_le (zl u 0 3-zl u 0 0) (zl u 0 0)
  exact(yM (gX (gX (gX (le_refl |zD u 0|) h1) h2) h3) (v8 _)).trans (k1 (by rw[pow_one];ring))
 have f:∀ g:ℕ,A (g+1)≤(7/25)*A g+(1/25)*H g:=by
  intro g;simp only[A,H];rw[jg.1]
  calc
   ((5:ℝ)^(g+2))⁻¹^2*(∑ idx:Fin (4*7^g),∑ c:Fin 7,|zl u (g+1) (zd idx c)|)
   ≤((5:ℝ)^(g+2))⁻¹^2*(∑ idx:Fin (4*7^g),∑ c:Fin 7,(|zl u (g+1) (zd idx c)-zl u g idx| + |zl u g idx|)):=yM (wS fun idx _=>wS fun c _=>by
      simpa only[jR] using
       abs_add_le (zl u (g+1) (zd idx c)-zl u g idx)
        (zl u g idx)) (v8 _)
   _≤(7/25)*(((5:ℝ)^(g+1))⁻¹^2*∑ idx:Fin (4*7^g),|zl u g idx|)+(1/25)*∑ idx:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd idx c)-zl u g idx| :=by
    simp only[vD,vW,Finset.card_univ,Fintype.card_fin (n:=7),jB,mul_add];rw[add_comm];refine gX ?_ ?_
    · push_cast
      simp_rw[←mul_sum];apply k1;rw[gE (5:ℝ) (g+1),mul_inv];ring
    · rw[mul_sum,mul_sum]
      refine wS fun idx _=>?_
      rw[mul_sum,mul_sum];refine wS fun c _=>?_
      have q:((5:ℝ)^(g+2))⁻¹^2≤(1/25)*((5:ℝ)^(g+1))⁻¹:=by
       have h1:(1:ℝ)≤(5:ℝ)^(g+1):=uA cV;have h2:((5:ℝ)^(g+1))⁻¹≤1:=f8 h1;rw[gE (5:ℝ) (g+1),mul_inv,mul_pow,sq ((5:ℝ)^(g+1))⁻¹];exact gF (k1 (by ring)) (yM (jW bn h2) (by norm_num:(0:ℝ)≤1/25))
      rw[←gY];exact yN q (yA _)
 have d:(∑ g∈range G,H g)≤∑' m:ℕ,|zD u (m+4)| :=by
  let S:Finset (Σ g:ℕ,Fin (4*7^g)×Fin 7):=(range G).sigma (fun _=>yUV);have r:(∑ g∈range G,H g)=∑ m∈S.image cH,|zD u (m+4)| :=by
   rw[ySM (fun _ _ _ _ h=>cH.injective h),ySG];refine vG rfl fun g _=>?_
   rw[Fintype.sum_prod_type];refine vG rfl fun idx _=>vG rfl fun c _=>?_
   have hk:zD u (cH ⟨g,(idx,c)⟩+4)=((5:ℝ)^(g+1))⁻¹*(zl u (g+1) (zd idx c)-zl u g idx):=by
    dsimp only[zD];rw[Equiv.symm_apply_apply]
   rw[hk,abs_mul,uO (bz (ao (g+1)).le)]
  rw[r];exact a.sum_le_tsum _ (fun _ _=>yA _)
 cases G with
|zero=>
    simp only[ySZ];exact uT (yA _) db
|succ G=>
    have j:=ySR A G;have i:(∑ g∈range G,A (g+1))≤(7/25)*(∑ g∈range G,A g)+(1/25)*(∑ g∈range G,H g):=by
     calc
      (∑ g∈range G,A (g+1))
      ≤∑ g∈range G,((7/25)*A g+(1/25)*H g):=wS fun g _=>f g
      _=_:=by rw[vD,←mul_sum,←mul_sum]
    have k:(∑ g∈range G,A g)≤∑ g∈range (G+1),A g:=by rw[vR];exact u8 (e G)
    have t:(∑ g∈range G,H g)≤∑' m:ℕ,|zD u (m+4)| :=by
     have b:(∑ g∈range G,H g)≤∑ g∈range (G+1),H g:=by
      rw[vR];exact u8 (vN fun _ _=>vN fun _ _=>uN bn (yA _))
     exact b.trans d
    have p:0≤ |zD u 0| :=yA _;have o:0≤ |zD u 1| + |zD u 2| + |zD u 3| :=uT (uT (yA _) (yA _)) (yA _);have l:0≤∑' m:ℕ,|zD u (m+4)| :=db;change (∑ g∈range (G+1),A g)≤_;linarith⟩
lemma sd(u:SR za 1)
 (b:ℕ→ Finset (ℤ×ℤ))
 (d:(k:ℕ)→ℤ×ℤ→Fin (4*7^(k-1)))
 (e i:ℕ)
 (qd:∀ k,1≤ k→∀ idx:Fin (4*7^(k-1)),((b k).filter (fun p=>d k p=idx)).card≤ e)
 (o:∀ k p q,p∈b k→ q∈b k→(zb k p.1 p.2∩zb k q.1 q.2).Nonempty→ zy (d k p) (d k q)≤ i)
 (y:∀ g p q,p∈b (g+2)→ q∈b (g+1)→(zb (g+2) p.1 p.2∩zb (g+1) q.1 q.2).Nonempty→ zy (d (g+2) p) (zd (d (g+1) q) 3)≤ i):let Cg:ℕ→ℝ:=fun g=>((5:ℝ)^g)⁻¹*∑ idx:Fin (4*7^g),|zl u g idx-zl u g (zJ bJ idx)|
 let Hg:ℕ→ℝ:=fun g=>∑ idx:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd idx c)-zl u g idx|
 (∀ g:ℕ,((5:ℝ)^(g+1))⁻¹*(∑ p∈b (g+1),∑ q∈(b (g+1)).filter (fun q=>(q.1-p.1).natAbs≤1∧(q.2-p.2).natAbs≤1),if zy (d (g+1) p) (d (g+1) q)≤ i then
    |zl u g (d (g+1) p)-zl u g (d (g+1) q)|
   else 0)≤18*(e:ℝ)*(i:ℝ)*Cg g)∧(∀ g:ℕ,((5:ℝ)^(g+2))⁻¹*(∑ q∈b (g+1),∑ p∈(b (g+2)).filter (fun p=>p∈y3 (5*q.1-3) (5*q.1+7)×ˢy3 (5*q.2-3) (5*q.2+7)),if zy (d (g+2) p) (zd (d (g+1) q) 3)≤ i then
    |zl u (g+1) (d (g+2) p)-zl u g (d (g+1) q)|
   else 0)≤150*(e:ℝ)*((i:ℝ)+1)*(Cg (g+1)+Hg g)):=by
 have _:=o;have _:=y;intro Cg Hg;have l:∀(g:ℕ),((5:ℝ)^g)⁻¹*(∑ a:Fin (4*7^g),∑ s∈range i,|zl u g (bp bJ a s) -
    zl u g (zJ bJ (bp bJ a s))|)=(i:ℝ)*Cg g:=fun g=>by
  rw[ySC];have h1:∀ s∈range i,(∑ a:Fin (4*7^g),|zl u g (bp bJ a s) -
     zl u g (zJ bJ (bp bJ a s))|)=∑ a:Fin (4*7^g),|zl u g a-zl u g (zJ bJ a)| :=fun s _=>s9.1 bJ
    (fun a=>|zl u g a-zl u g (zJ bJ a)|) s
  rw[vG rfl h1,vW,Finset.card_range,jB];simp only[Cg];ring
 have j:∀(k:ℕ) (hk:1≤ k) (φ:Fin (4*7^(k-1))→ℝ),(∀ idx,0≤φ idx)→(∑ p∈b k,φ (d k p))≤(e:ℝ)*∑ idx:Fin (4*7^(k-1)),φ idx:=by
  intro k hk φ hφ
  rw[←ySF (t:=yUV)
   (g:=d k) (fun _ _=>fU _),mul_sum]
  refine wS fun idx _=>?_
  rw[vG rfl (fun p hp=>gW φ (fH.mp hp).2),vW,jB];exact yN (by exact_mod_cast qd k hk idx) (hφ idx)
 constructor
 · intro g
   let ψ:Fin (4*7^g)→ℝ:=fun a=>∑ s∈range i,|zl u g (bp bJ a s) -
      zl u g (zJ bJ (bp bJ a s))|
   have hψ_nn:∀ a,0≤ψ a:=fun _=>vN fun _ _=>yA _
   have qi:∀ p q:ℤ×ℤ,(if zy (d (g+1) p) (d (g+1) q)≤ i then
     |zl u g (d (g+1) p)-zl u g (d (g+1) q)| else 0)≤ψ (d (g+1) p)+ψ (d (g+1) q):=fun p q=>by
    split_ifs with h
    · exact oR.1 bJ (zl u g) _ _ i h
    · exact uT (hψ_nn _) (hψ_nn _)
   have x:(∑ p∈b (g+1),∑ q∈(b (g+1)).filter (fun q=>(q.1-p.1).natAbs≤1∧(q.2-p.2).natAbs≤1),(ψ (d (g+1) p)+ψ (d (g+1) q)))≤18*∑ p∈b (g+1),ψ (d (g+1) p):=by
    simp_rw[vD]
    have h1:(∑ p∈b (g+1),∑ _q∈(b (g+1)).filter (fun q=>(q.1-p.1).natAbs≤1∧(q.2-p.2).natAbs≤1),ψ (d (g+1) p))≤9*∑ p∈b (g+1),ψ (d (g+1) p):=by
     rw[mul_sum];refine wS fun p _=>?_
     rw[vW,jB];exact yN
      (by exact_mod_cast oL.1 b (g+1) p) (hψ_nn _)
    have h2:(∑ p∈b (g+1),∑ q∈(b (g+1)).filter (fun q=>(q.1-p.1).natAbs≤1∧(q.2-p.2).natAbs≤1),ψ (d (g+1) q))≤9*∑ q∈b (g+1),ψ (d (g+1) q):=by
     have qb:(∑ p∈b (g+1),∑ q∈(b (g+1)).filter (fun q=>(q.1-p.1).natAbs≤1∧(q.2-p.2).natAbs≤1),ψ (d (g+1) q))=∑ q∈b (g+1),∑ _p∈(b (g+1)).filter (fun p=>(p.1-q.1).natAbs≤1∧(p.2-q.2).natAbs≤1),ψ (d (g+1) q):=by
      simp_rw[sum_filter];rw[ySC]
      refine vG rfl fun q _=>vG rfl fun p _=>?_
      have e1:=lB q.1 p.1;have e2:=lB q.2 p.2;rw[e1,e2]
     rw[qb,mul_sum];refine wS fun q _=>?_
     rw[vW,jB];exact yN
      (by exact_mod_cast oL.1 b (g+1) q) (hψ_nn _)
    linarith
   have ql:=j (g+1) (Nat.le_add_left 1 g) ψ hψ_nn;have h1:=(wS fun p _=>wS fun q _=>qi p q).trans
    (x.trans (yM ql (by norm_num)))
   have hm:=yM h1 (bz (ao (g+1)).le);have qc:((5:ℝ)^(g+1))⁻¹=(1/5)*((5:ℝ)^g)⁻¹:=by rw[gE,mul_inv];ring
   have qm:0≤(e:ℝ)*((i:ℝ)*Cg g):=uN (wN _) (uN (wN _)
     (uN bn (vN fun _ _=>yA _)))
   have qh:((5:ℝ)^(g+1))⁻¹*(18*((e:ℝ)*∑ idx,ψ idx))=(18/5)*(e:ℝ)*((i:ℝ)*Cg g):=by
    rw[qc,←l g];simp only[ψ];ring
   have qe:((5:ℝ)^(g+1))⁻¹*(18*((e:ℝ)*∑ idx,ψ idx))≤18*(e:ℝ)*(i:ℝ)*Cg g:=by rw[qh,gY (18*(e:ℝ))];exact yN (yN (by norm_num) (wN e)) (uN (wN i) (uN bn (vN fun _ _=>yA _)))
   exact hm.trans qe
 · intro g
   let ψ:Fin (4*7^(g+1))→ℝ:=fun a=>∑ s∈range i,|zl u (g+1) (bp bJ a s) -
      zl u (g+1) (zJ bJ (bp bJ a s))|
   have hψ_nn:∀ a,0≤ψ a:=fun _=>vN fun _ _=>yA _
   have qi:∀ p q:ℤ×ℤ,(if zy (d (g+2) p) (zd (d (g+1) q) 3)≤ i then
     |zl u (g+1) (d (g+2) p)-zl u g (d (g+1) q)| else 0)≤ψ (d (g+2) p)+ψ (zd (d (g+1) q) 3)+ |zl u (g+1) (zd (d (g+1) q) 3)-zl u g (d (g+1) q)| :=by
    intro p q
    split_ifs with h
    · have t1:=uS (zl u (g+1) (d (g+2) p))
       (zl u (g+1) (zd (d (g+1) q) 3))
       (zl u g (d (g+1) q))
      exact t1.trans (bo (oR.1 bJ (zl u (g+1)) _ _ i h) _)
    · exact uT (uT (hψ_nn _) (hψ_nn _)) (yA _)
   have v:∀ q:ℤ×ℤ,((b (g+2)).filter (fun p=>p∈y3 (5*q.1-3) (5*q.1+7) ×ˢ
     y3 (5*q.2-3) (5*q.2+7))).card≤121:=fun q=>by
    calc
     _≤(y3 (5*q.1-3) (5*q.1+7) ×ˢ
      y3 (5*q.2-3) (5*q.2+7)).card:=fL (fun _ h=>(fH.mp h).2)
     _=121:=by
      rw[card_product,Int.card_Icc,Int.card_Icc,ex (5*q.1) 7 3,ex (5*q.2) 7 3];rfl
   have z:∀ p:ℤ×ℤ,((b (g+1)).filter (fun q=>p∈y3 (5*q.1-3) (5*q.1+7) ×ˢ
     y3 (5*q.2-3) (5*q.2+7))).card≤25:=fun p=>by
    have qf:(b (g+1)).filter (fun q=>p∈y3 (5*q.1-3) (5*q.1+7) ×ˢ
      y3 (5*q.2-3) (5*q.2+7))⊆
     y3 (p.1/5-2) (p.1/5+2)×ˢy3 (p.2/5-2) (p.2/5+2):=by
     rw[fF];intro q hq;have hm:=(fH.mp hq).2;rw[fQ,fJ,fJ] at hm ⊢;exact⟨(by omega),(by omega)⟩
    calc
     _≤(y3 (p.1/5-2) (p.1/5+2) ×ˢ
      y3 (p.2/5-2) (p.2/5+2)).card:=fL qf
     _=25:=by
      rw[card_product,Int.card_Icc,Int.card_Icc,ex (p.1/5) 2 2,ex (p.2/5) 2 2];rfl
   have qq:(∑ q∈b (g+1),∑ p∈(b (g+2)).filter (fun p=>p∈y3 (5*q.1-3) (5*q.1+7)×ˢy3 (5*q.2-3) (5*q.2+7)),ψ (d (g+2) p))≤25*(e:ℝ)*∑ a:Fin (4*7^(g+1)),ψ a:=by
    have qo:(∑ q∈b (g+1),∑ p∈(b (g+2)).filter (fun p=>p∈y3 (5*q.1-3) (5*q.1+7)×ˢy3 (5*q.2-3) (5*q.2+7)),ψ (d (g+2) p))=∑ p∈b (g+2),∑ _q∈(b (g+1)).filter (fun q=>p∈y3 (5*q.1-3) (5*q.1+7)×ˢy3 (5*q.2-3) (5*q.2+7)),ψ (d (g+2) p):=by
     simp_rw[sum_filter];exact ySC
    rw[qo];calc
     _≤25*∑ p∈b (g+2),ψ (d (g+2) p):=by
      rw[mul_sum];refine wS fun p _=>?_
      rw[vW,jB];exact yN (by exact_mod_cast z p) (hψ_nn _)
     _≤25*((e:ℝ)*∑ a:Fin (4*7^(g+1)),ψ a):=yM (j (g+2) (Nat.le_add_left 1 (g+1)) ψ hψ_nn) (by norm_num)
     _=_:=by ring
   have qp:(∑ q∈b (g+1),∑ _p∈(b (g+2)).filter (fun p=>p∈y3 (5*q.1-3) (5*q.1+7)×ˢy3 (5*q.2-3) (5*q.2+7)),ψ (zd (d (g+1) q) 3))≤121*(e:ℝ)*∑ a:Fin (4*7^(g+1)),ψ a:=by
    calc
     _≤121*∑ q∈b (g+1),ψ (zd (d (g+1) q) 3):=by
      rw[mul_sum];refine wS fun q _=>?_
      rw[vW,jB];exact yN (by exact_mod_cast v q) (hψ_nn _)
     _≤121*((e:ℝ)*∑ idx:Fin (4*7^g),ψ (zd idx 3)):=yM
       (j (g+1) (Nat.le_add_left 1 g) (fun idx=>ψ (zd idx 3)) (fun _=>hψ_nn _))
       (by norm_num)
     _≤121*((e:ℝ)*∑ a:Fin (4*7^(g+1)),ψ a):=by
      refine yM (yM ?_ (wN _))
       (by norm_num)
      rw[jg.1];exact wS fun idx _=>vL (s:=yUV) (f:=fun c:Fin 7=>ψ (zd idx c))
        (fun _ _=>hψ_nn _) (fU 3)
     _=_:=by ring
   have qr:((5:ℝ)^(g+2))⁻¹*(∑ q∈b (g+1),∑ _p∈(b (g+2)).filter (fun p=>p∈y3 (5*q.1-3) (5*q.1+7)×ˢy3 (5*q.2-3) (5*q.2+7)),|zl u (g+1) (zd (d (g+1) q) 3)-zl u g (d (g+1) q)|)≤121*(e:ℝ)*Hg g:=by
    have h1:(∑ q∈b (g+1),∑ _p∈(b (g+2)).filter (fun p=>p∈y3 (5*q.1-3) (5*q.1+7)×ˢy3 (5*q.2-3) (5*q.2+7)),|zl u (g+1) (zd (d (g+1) q) 3) -
      zl u g (d (g+1) q)|)≤121*((e:ℝ)*∑ idx:Fin (4*7^g),|zl u (g+1) (zd idx 3)-zl u g idx|):=by
     calc
      _≤121*∑ q∈b (g+1),|zl u (g+1) (zd (d (g+1) q) 3) -
        zl u g (d (g+1) q)| :=by
       rw[mul_sum];refine wS fun q _=>?_
       rw[vW,jB];exact yN (by exact_mod_cast v q) (yA _)
      _≤_:=yM
       (j (g+1) (Nat.le_add_left 1 g)
        (fun idx=>|zl u (g+1) (zd idx 3)-zl u g idx|)
        (fun _=>yA _)) (by norm_num)
    have h2:((5:ℝ)^(g+1))⁻¹*(∑ idx:Fin (4*7^g),|zl u (g+1) (zd idx 3)-zl u g idx|)≤ Hg g:=by
     rw[mul_sum];exact wS fun idx _=>vL (s:=yUV)
       (f:=fun c:Fin 7=>((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd idx c)-zl u g idx|) (fun _ _=>uN bn (yA _)) (fU 3)
    have hm:=yM h1 (bz (ao (g+2)).le);have qc:((5:ℝ)^(g+2))⁻¹=(1/5)*((5:ℝ)^(g+1))⁻¹:=by rw[show g+2=(g+1)+1 from rfl,gE,mul_inv];ring
    have n:0≤ Hg g:=vN fun _ _=>vN fun _ _=>uN bn (yA _)
    have qj:0≤(e:ℝ):=wN _;have qn:=yM h2 (uN (by norm_num:(0:ℝ)≤121/5) qj);have qs:((5:ℝ)^(g+2))⁻¹*(121*((e:ℝ)*∑ idx:Fin (4*7^g),|zl u (g+1) (zd idx 3)-zl u g idx|))=(121/5)*(e:ℝ)*(((5:ℝ)^(g+1))⁻¹*∑ idx:Fin (4*7^g),|zl u (g+1) (zd idx 3)-zl u g idx|):=by
     rw[qc];ring
    nlinarith
   have qa:=wS (s:=b (g+1)) fun q _=>wS (s:=(b (g+2)).filter (fun p=>p∈y3 (5*q.1-3) (5*q.1+7)×ˢy3 (5*q.2-3) (5*q.2+7))) fun p _=>qi p q
   simp_rw[vD] at qa
   have hm:=yM qa (bz (ao (g+2)).le);rw[mul_add,mul_add] at hm;have qc:((5:ℝ)^(g+2))⁻¹=(1/5)*((5:ℝ)^(g+1))⁻¹:=by rw[show g+2=(g+1)+1 from rfl,gE,mul_inv];ring
   have qg:((5:ℝ)^(g+2))⁻¹*((25*(e:ℝ)+121*(e:ℝ))*∑ a:Fin (4*7^(g+1)),ψ a)=(146/5)*(e:ℝ)*((i:ℝ)*Cg (g+1)):=by
    rw[qc,←l (g+1)];simp only[ψ];ring
   have qk:=yM (gX qq qp)
    (bz (ao (g+2)).le)
   rw[←add_mul,qg] at qk;have w:0≤ Cg (g+1):=uN bn (vN fun _ _=>yA _)
   have n:0≤ Hg g:=vN fun _ _=>vN fun _ _=>uN bn (yA _)
   have m:0≤(e:ℝ):=wN _;have r:0≤(i:ℝ):=wN _;linarith[uN m (uN r w),uN m w,uN m n,uN m (uN r n)]
section
variable
 (b:ℕ→ Finset (ℤ×ℤ))
 (l:(k:ℕ)→ℤ×ℤ→Fin (4*7^(k-1)))
 (qj:ℕ→ℤ×ℤ→ List (ℤ×ℤ))
 (e r:ℕ)(Kr ag ar:ℝ)
 (hw0:b 0=∅)
 (qc:∀ k p,p∈b k→1≤ k∧closure (zb k p.1 p.2)⊆za∧closure (ze k p.1 p.2)⊆za∧zb k p.1 p.2⊆zF k)
 (qD:∀ x∈za,∃ k,∃ p∈b k,x∈zb k p.1 p.2)
 (q8:∀ az aA al aQ,aA∈b az→ aQ∈b al →(zb az aA.1 aA.2∩zb al aQ.1 aQ.2).Nonempty→ az≤ al+1∧al≤ az+1)
 (q9:∀ k (x:E2),(∑ p∈b k,(zb k p.1 p.2).indicator (fun _=>(1:ℝ)) x)≤4)
 (qz:∀ k,1≤ k→∀ idx:Fin (4*7^(k-1)),((b k).filter (fun p=>l k p=idx)).card≤ e)
 (qi:∀ k p q,p∈b k→ q∈b k→(zb k p.1 p.2∩zb k q.1 q.2).Nonempty→ zy (l k p) (l k q)≤ r)
 (qf:∀ g p q,p∈b (g+2)→ q∈b (g+1)→(zb (g+2) p.1 p.2∩zb (g+1) q.1 q.2).Nonempty→ zy (l (g+2) p) (zd (l (g+1) q) 3)≤ r)
 (qao:∀ k p,p∈b k→(qj k p).head?=some p∧(qj k p).getLast?=some (zi (k-1) (l k p))∧(qj k p).length≤12∧zv (qj k p)∧∀ q∈qj k p,closure (ze k q.1 q.2)⊆za∧(q.1-p.1).natAbs≤15∧(q.2-p.2).natAbs≤15∧ze k q.1 q.2⊆zF k)
 (eZ:1≤ Kr)(ee:ag=61*Kr)
 (aH:ar=1+3*(e:ℝ)+6000*ag*((e:ℝ)+1)*((r:ℝ)+1))
 (u:SR za 1)
 (qs:Summable (fun n:ℕ=>|zD u (n+1)|))
 (qas:Summable (fun g:ℕ=>((5:ℝ)^g)⁻¹*∑ idx:Fin (4*7^g),|zl u g idx-zE u g idx|))
 (v:ℕ→ℤ×ℤ→E2→ℝ)
 (w:∀ k p,p∈b k→ IT za (v k p))
 (qb:∀ k p,p∈b k→∀ x∈za,0≤ v k p x∧v k p x≤1)
 (qe:∀ k p x,x∉zb k p.1 p.2→ v k p x=0)
 (qu:∀ k p,p∈b k→∀ x∈za,‖gV (v k p) x‖≤ ag*(5:ℝ)^k)
 (qk:∀ a7 a6,a6∈b a7→∀ y∈zb a7 a6.1 a6.2,(∑ k∈y3 (a7 - 1) (a7+1),∑ p∈b k,v k p y)=1)
 (qa:E2→ℝ)
 (qv:∀ a7 a6,a6∈b a7→∀ y∈zb a7 a6.1 a6.2,qa y=∑ k∈y3 (a7 - 1) (a7+1),∑ p∈b k,zl u (k-1) (l k p)*v k p y)
 (qt:ContDiffOn ℝ ∞ qa za)
include l e r Kr ag hw0 qc qD qz eZ ee aH qs v w qb qe qv qt in
lemma m8:yI qa za vV∧(∫ x in za,|qa x|)≤ ar*(|zD u 0| +∑' n:ℕ,|zD u (n+1)|):=by
 have br:1≤ ag:=ee▸(by norm_num:(1:ℝ)≤61*1).trans (yM eZ (by norm_num));let o:(k:ℕ)→ℤ×ℤ→ℝ:=fun k p=>zl u (k-1) (l k p)
 have qK:∀ k p,p∈b k→(∫ x in za,v k p x)≤(9/4:ℝ)*((5:ℝ)^k)⁻¹^2:=by
  intro k p hp
  have qg:MeasurableSet (zb k p.1 p.2):=(bG k p.1 p.2).measurableSet;have fE:∀ x∈za,v k p x≤(zb k p.1 p.2).indicator (fun _=>(1:ℝ)) x:=fun x hx=>by
   by_cases hm:x∈zb k p.1 p.2
   · simp[hm,(qb k p hp x hx).2]
   · simp[hm,qe k p x hm]
  have q6:vV (zb k p.1 p.2) < ⊤:=uX (measure_mono (yB.trans (qc k p hp).2.1))
    fX
  have qZ:yI ((zb k p.1 p.2).indicator (fun _=>(1:ℝ)))
   za vV:=(yIC (C:=(1:ℝ)) (hs:=fX.ne)).indicator qg
  have q0:yI (v k p) za vV:=((w k p hp).1.continuous.integrable_of_hasCompactSupport
    (w k p hp).2.1).integrableOn
  calc
   (∫ x in za,v k p x)
   ≤∫ x in za,(zb k p.1 p.2).indicator (fun _=>(1:ℝ)) x:=yMO q0 qZ zh.measurableSet fE
   _=(vV (zb k p.1 p.2)).toReal:=by rw[yII qg,setIntegral_one_eq_measureReal,measureReal_def,Measure.restrict_apply qg,inter_eq_left.mpr (yB.trans (qc k p hp).2.1)]
   _=(9/4:ℝ)*((5:ℝ)^k)⁻¹^2:=by rw[kK.1,uV,inv_pow]
 have qx:∀ K:ℕ,(∑ k∈range K,∑ p∈b k,|o k p| * ∫ x in za,v k p x)≤(9/4:ℝ)*(e:ℝ)*(|zD u 0| +∑' n:ℕ,|zD u (n+1)|):=by
  intro K
  calc
   _≤∑ k∈range K,∑ p∈b k,|o k p| * ((9/4:ℝ)*((5:ℝ)^k)⁻¹^2):=wS fun k _=>wS fun p hp=>yM (qK k p hp) (yA _)
   _≤(9/4:ℝ)*(e:ℝ)*∑ g∈range K,((5:ℝ)^(g+1))⁻¹^2*∑ idx:Fin (4*7^g),|zl u g idx| :=by
    cases K with
   |zero=>simp
   |succ K=>
       rw[ySR,hw0,ySE,v7];calc
        (∑ g∈range K,∑ p∈b (g+1),|zl u g (l (g+1) p)| * ((9/4:ℝ)*((5:ℝ)^(g+1))⁻¹^2))
        ≤∑ g∈range K,(9/4:ℝ)*(e:ℝ)*(((5:ℝ)^(g+1))⁻¹^2*∑ idx:Fin (4*7^g),|zl u g idx|):=by
          refine wS fun g _=>?_
          simp_rw[←sum_mul]
          have lM:(∑ p∈b (g+1),|zl u g (l (g+1) p)|)≤(e:ℝ)*∑ idx:Fin (4*7^g),|zl u g idx| :=by
           rw[←ySF (t:=yUV)
            (g:=l (g+1)) (fun _ _=>fU _),mul_sum]
           refine wS fun idx _=>?_
           rw[vG rfl fun p hp=>gW (fun j=>|zl u g j|) (fH.mp hp).2,vW,jB]
           exact yN
            (by exact_mod_cast qz (g+1) (Nat.succ_pos g) idx) (yA _)
          have hm:=yN lM
           (uN cm (v8 ((5:ℝ)^(g+1))⁻¹))
          linarith
        _≤_:=by
         rw[←mul_sum];refine yM ?_ (uN cm (wN _));rw[vR]
         linarith[show (0:ℝ)≤((5:ℝ)^(K+1))⁻¹^2*∑ idx:Fin (4*7^K),|zl u K idx| from
          uN (v8 _) (vN fun _ _=>yA _)]
   _≤_:=yM (s6.1 u qs K) (uN cm (wN e))
 have qo:yI qa za vV∧(∫ x in za,|qa x|)≤ ar*(|zD u 0| +∑' n:ℕ,|zD u (n+1)|):=by
  have qX:AEStronglyMeasurable qa (vV.restrict za):=qt.continuousOn.aestronglyMeasurable zh.measurableSet;have qC:∀ k:ℕ,yI (fun x=>∑ p∈b k,|o k p| * v k p x) za vV:=fun k=>yIF _ fun p hp=>(((w k p hp).1.continuous.integrable_of_hasCompactSupport
     (w k p hp).2.1).integrableOn).const_mul _
  have qI:∀ k,∀ x∈za,0≤∑ p∈b k,|o k p| * v k p x:=fun k x hx=>vN fun p hp=>uN (yA _) (qb k p hp x hx).1
  have qP:(∫⁻ x in za,‖qa x‖ₑ)≤ ofReal ((9/4:ℝ)*(e:ℝ)*(|zD u 0| +∑' n:ℕ,|zD u (n+1)|)):=by
   have hpt:∀ x∈za,‖qa x‖ₑ ≤∑' k:ℕ,ofReal (∑ p∈b k,|o k p| * v k p x):=by
    intro x hx;obtain⟨a7,a6,hp₀,hxf⟩:=qD x hx;rw[qv a7 a6 hp₀ x hxf,yEA]
    calc
     ofReal |∑ k∈y3 (a7 - 1) (a7+1),∑ p∈b k,o k p*v k p x|
     ≤ ofReal (∑ k∈y3 (a7 - 1) (a7+1),∑ p∈b k,|o k p| * v k p x):=gQ ((vB _ _).trans
        (wS fun k _=>(vB _ _).trans
         (wS fun p hp=>by
          rw[abs_mul,uO (qb k p hp x hx).1])))
     _=∑ k∈y3 (a7 - 1) (a7+1),ofReal (∑ p∈b k,|o k p| * v k p x):=gR fun k _=>qI k x hx
     _≤_:=sum_le_tsum _
   calc
    (∫⁻ x in za,‖qa x‖ₑ)
    ≤∫⁻ x in za,∑' k:ℕ,ofReal (∑ p∈b k,|o k p| * v k p x):=setLIntegral_mono' zh.measurableSet hpt
    _=∑' k:ℕ,∫⁻ x in za,ofReal (∑ p∈b k,|o k p| * v k p x):=lintegral_tsum fun k=>((qC k).aestronglyMeasurable.aemeasurable.ennreal_ofReal)
    _≤_:=yTR fun K=>by
     have qQ:∀ k:ℕ,(∫⁻ x in za,ofReal (∑ p∈b k,|o k p| * v k p x))=ofReal (∑ p∈b k,|o k p| * ∫ x in za,v k p x):=by
      intro k
      rw[←yOL (qC k)
       ((ae_restrict_iff' zh.measurableSet).mpr
        (vF (qI k))),yIS _ fun p hp=>(((w k p hp).1.continuous.integrable_of_hasCompactSupport
         (w k p hp).2.1).integrableOn).const_mul _]
      congr 1
      exact vG rfl fun p _=>vM _ _
     simp_rw[qQ]
     rw[←gR fun k _=>vN fun p hp=>uN (yA _) (wG zh.measurableSet
       fun x hx=>(qb k p hp x hx).1)]
     exact gQ (qx K)
  have qF:yI qa za vV:=⟨qX,uX qP ofReal_lt_top⟩
  refine⟨qF,?_⟩
  have h1:(∫ x in za,|qa x|)≤(9/4:ℝ)*(e:ℝ)*(|zD u 0| +∑' n:ℕ,|zD u (n+1)|):=by
   have qQ:ofReal (∫ x in za,|qa x|)=∫⁻ x in za,‖qa x‖ₑ:=by
    rw[yOL qF.abs
     (vF fun _=>yA _)]
    exact lintegral_congr fun _=>(yEA _).symm
   rw[←yOI (uN (uN cm (wN _))
    (uT (yA _) db)),qQ]
   exact qP
  have qV:0≤ |zD u 0| +∑' n:ℕ,|zD u (n+1)| :=uT (yA _) db;have hc:(9/4:ℝ)*(e:ℝ)≤ ar :=by
   rw[aH];exact jZ (le_add_of_nonneg_of_le uZ (yN (by norm_num:(9:ℝ)/4≤3) (wN e))) (du (uN (by norm_num) (bf br)) dt dt)
  exact h1.trans (yN hc qV)
 exact qo
include e r Kr hw0 qc qz qi qf eZ ee aH qs in
lemma m7:∃ d:ℕ→ℝ,(Summable d∧(∑' g:ℕ,d g)≤ ar*∑' n:ℕ,|zD u (n+1)|)∧∀ g:ℕ,(∑ a6∈b (g+1),∑ k∈y3 g (g+2),∑ p∈b k,(vV (zb (g+1) a6.1 a6.2∩zb k p.1 p.2)).toReal*(|zl u (k-1) (l k p)-zl u g (l (g+1) a6)| * (ag*(5:ℝ)^k)))≤ d g:=by
 have br:1≤ ag:=ee▸(by norm_num:(1:ℝ)≤61*1).trans (yM eZ (by norm_num));let o:(k:ℕ)→ℤ×ℤ→ℝ:=fun k p=>zl u (k-1) (l k p)
 obtain⟨qE,qB⟩:=s8.1 u qs
 obtain⟨qm,ql⟩:=sd u b l e r
  qz qi qf
 let Cg:ℕ→ℝ:=fun g=>((5:ℝ)^g)⁻¹*∑ idx:Fin (4*7^g),|zl u g idx-zl u g (zJ bJ idx)|
 let Hg:ℕ→ℝ:=fun g=>∑ idx:Fin (4*7^g),∑ c:Fin 7,((5:ℝ)^(g+1))⁻¹* |zl u (g+1) (zd idx c)-zl u g idx|
 have qA:Summable Hg∧(∑' g:ℕ,Hg g)≤∑' n:ℕ,|zD u (n+1)| :=by
  have qL:Summable (fun m:ℕ=>|zD u (m+4)|):=(summable_nat_add_iff 3).mpr qs;have hsp:=qs.sum_add_tsum_nat_add 3;simp only[vR,ySZ,gZ] at hsp;have q2:∀ G:ℕ,(∑ g∈range G,Hg g)≤∑' n:ℕ,|zD u (n+1)| :=by
   intro G
   let S:Finset (Σ g:ℕ,Fin (4*7^g)×Fin 7):=(range G).sigma (fun _=>yUV);have qQ:(∑ g∈range G,Hg g)=∑ m∈S.image cH,|zD u (m+4)| :=by
    rw[ySM (fun _ _ _ _ h=>cH.injective h),ySG];refine vG rfl fun g _=>?_
    rw[Fintype.sum_prod_type];refine vG rfl fun idx _=>vG rfl fun c _=>?_
    have hk:zD u (cH ⟨g,(idx,c)⟩+4)=((5:ℝ)^(g+1))⁻¹*(zl u (g+1) (zd idx c)-zl u g idx):=by
     dsimp only[zD];rw[Equiv.symm_apply_apply]
    rw[hk,abs_mul,uO (bz (ao (g+1)).le)]
   rw[qQ,←qs.sum_add_tsum_nat_add 3];simp only[vR,ySZ,gZ];exact le_add_of_nonneg_of_le (uT (uT (yA _) (yA _)) (yA _)) (qL.sum_le_tsum _ fun _ _=>yA _)
  have qV:∀ g,0≤ Hg g:=fun _=>vN fun _ _=>vN fun _ _=>uN bn (yA _)
  have hs:=summable_of_sum_range_le qV q2;exact⟨hs,hs.tsum_le_of_sum_range_le q2⟩
 let d:ℕ→ℝ:=fun g=>(9/4:ℝ)*ag*(18*(e:ℝ)*(r:ℝ)*Cg g+150*(e:ℝ)*((r:ℝ)+1)*(Cg (g+1)+Hg g)+(if g=0 then 0 else
    150*(e:ℝ)*((r:ℝ)+1)*(Cg g+Hg (g-1))))
 have qd:∀ g:ℕ,(∑ a6∈b (g+1),∑ k∈y3 g (g+2),∑ p∈b k,(vV (zb (g+1) a6.1 a6.2∩zb k p.1 p.2)).toReal*(|o k p-o (g+1) a6| * (ag*(5:ℝ)^k)))≤ d g:=by
  intro g
  have qN:y3 g (g+2)={g,g+1,g+2}:=by ext m;simp only[fJ,fI,fS];omega
  have lP:g∉({g+1,g+2}:Finset ℕ):=by simp only[fI,fS,not_or];exact⟨(Nat.lt_succ_self g).ne,(aM (zS1 g)).ne⟩
  have lQ:g+1∉({g+2}:Finset ℕ):=fS.not.mpr (Nat.lt_succ_self _).ne;simp_rw[qN,ySI lP,ySI lQ,ySS,vD];classical
  have qr:∀(az:ℕ) (aC:ℤ×ℤ) (al:ℕ) (bk:ℤ×ℤ),aC∈b az→ bk∈b al →(vV (zb az aC.1 aC.2∩zb al bk.1 bk.2)).toReal≤ if(zb az aC.1 aC.2∩zb al bk.1 bk.2).Nonempty then (9/4:ℝ)*((5:ℝ)^(max az al))⁻¹^2 else 0:=by
   intro az aC al bk hq₁ hq₂
   by_cases qw:(zb az aC.1 aC.2∩zb al bk.1 bk.2).Nonempty
   · rw[if_pos qw]
     by_cases bR:az≤ al
     · rw[Nat.max_eq_right bR]
       have qS:vV (zb al bk.1 bk.2)≠⊤:=ne_of_lt (uX (measure_mono (yB.trans (qc al bk hq₂).2.1))
         fX)
       calc
        _≤(vV (zb al bk.1 bk.2)).toReal:=yTM qS (measure_mono inter_subset_right)
        _=_:=by rw[kK.1,uV,inv_pow]
     · rw[Nat.max_eq_left (by omega)]
       have qS:vV (zb az aC.1 aC.2)≠⊤:=ne_of_lt (uX (measure_mono (yB.trans (qc az aC hq₁).2.1))
         fX)
       calc
        _≤(vV (zb az aC.1 aC.2)).toReal:=yTM qS (measure_mono inter_subset_left)
        _=_:=by rw[kK.1,uV,inv_pow]
   · rw[if_neg qw,Set.not_nonempty_iff_eq_empty.mp qw,measure_empty,ENNReal.toReal_zero]
  have rB:(∑ a6∈b (g+1),∑ p∈b (g+1),(vV (zb (g+1) a6.1 a6.2∩zb (g+1) p.1 p.2)).toReal*(|o (g+1) p-o (g+1) a6| * (ag*(5:ℝ)^(g+1))))≤(9/4:ℝ)*ag*(18*(e:ℝ)*(r:ℝ)*Cg g):=by
   calc
    _≤(9/4:ℝ)*ag*(((5:ℝ)^(g+1))⁻¹*∑ a6∈b (g+1),∑ p∈(b (g+1)).filter (fun q=>(q.1-a6.1).natAbs≤1∧(q.2-a6.2).natAbs≤1),if zy (l (g+1) a6) (l (g+1) p)≤ r then
      |zl u g (l (g+1) a6)-zl u g (l (g+1) p)| else 0):=by
     simp_rw[mul_sum,sum_filter]
     refine wS fun a6 hp₀=>wS fun p hp=>?_
     have hv:=qr (g+1) a6 (g+1) p hp₀ hp
     by_cases qw:(zb (g+1) a6.1 a6.2∩zb (g+1) p.1 p.2).Nonempty
     · rw[if_pos qw,max_self] at hv
       rw[if_pos (s5.1 qw),if_pos (qi _ a6 p hp₀ hp qw)];have hm:=yN hv (uN (yA (o (g+1) p-o (g+1) a6)) (uN (bf br) (ao (g+1)).le));have h5:(5:ℝ)^(g+1)≠0:=dZ (g+1);have qQ:(9/4:ℝ)*((5:ℝ)^(g+1))⁻¹^2*(|o (g+1) p-o (g+1) a6| * (ag*(5:ℝ)^(g+1)))=(9/4:ℝ)*ag*(((5:ℝ)^(g+1))⁻¹* |zl u g (l (g+1) a6)-zl u g (l (g+1) p)|):=by
        have q4:o (g+1) p=zl u g (l (g+1) p):=rfl;have q3:o (g+1) a6=zl u g (l (g+1) a6):=rfl;have hc:((5:ℝ)^(g+1))⁻¹*(5:ℝ)^(g+1)=1:=j8 h5;rw[q4,q3,abs_sub_comm]
        linear_combination (9/4:ℝ)*ag*((5:ℝ)^(g+1))⁻¹* |zl u g (l (g+1) a6)-zl u g (l (g+1) p)| * hc
       linarith
     · rw[if_neg qw] at hv
       have hv0:(vV (zb (g+1) a6.1 a6.2 ∩
        zb (g+1) p.1 p.2)).toReal=0:=gD hv wR
       rw[hv0,jF];have q0:0≤ ag:=uZ.trans br;split_ifs<;>first|exact uN (uN cm q0) (uN bn (yA _))|exact uN (uN cm q0) (uN bn le_rfl)|exact le_rfl
    _≤_:=yM (qm g) (uN cm (bf br))
  have s4:(∑ a6∈b (g+1),∑ p∈b (g+2),(vV (zb (g+1) a6.1 a6.2∩zb (g+2) p.1 p.2)).toReal*(|o (g+2) p-o (g+1) a6| * (ag*(5:ℝ)^(g+2))))≤(9/4:ℝ)*ag*(150*(e:ℝ)*((r:ℝ)+1)*(Cg (g+1)+Hg g)):=by
   calc
    _≤(9/4:ℝ)*ag*(((5:ℝ)^(g+2))⁻¹*∑ a6∈b (g+1),∑ p∈(b (g+2)).filter (fun p=>p∈y3 (5*a6.1-3) (5*a6.1+7) ×ˢ
       y3 (5*a6.2-3) (5*a6.2+7)),if zy (l (g+2) p) (zd (l (g+1) a6) 3)≤ r then
      |zl u (g+1) (l (g+2) p)-zl u g (l (g+1) a6)|
     else 0):=by
     simp_rw[mul_sum,sum_filter]
     refine wS fun a6 hp₀=>wS fun p hp=>?_
     have hv:=qr (g+1) a6 (g+2) p hp₀ hp
     by_cases qw:(zb (g+1) a6.1 a6.2∩zb (g+2) p.1 p.2).Nonempty
     · have qW:(zb (g+2) p.1 p.2∩zb (g+1) a6.1 a6.2).Nonempty:=by
        rwa[inter_comm]
       rw[if_pos qw,Nat.max_eq_right (Nat.le_add_right _ 1)] at hv;rw[if_pos (oM.1 qW).1,if_pos (qf g p a6 hp hp₀ qW)];have hm:=yN hv (uN (yA (o (g+2) p-o (g+1) a6)) (uN (bf br) (ao (g+2)).le));have h5:(5:ℝ)^(g+2)≠0:=dZ (g+2);have qQ:(9/4:ℝ)*((5:ℝ)^(g+2))⁻¹^2*(|o (g+2) p-o (g+1) a6| * (ag*(5:ℝ)^(g+2)))=(9/4:ℝ)*ag*(((5:ℝ)^(g+2))⁻¹* |zl u (g+1) (l (g+2) p)-zl u g (l (g+1) a6)|):=by
        have q4:o (g+2) p=zl u (g+1) (l (g+2) p):=rfl;have q3:o (g+1) a6=zl u g (l (g+1) a6):=rfl;have hc:((5:ℝ)^(g+2))⁻¹*(5:ℝ)^(g+2)=1:=j8 h5;rw[q4,q3]
        linear_combination (9/4:ℝ)*ag*((5:ℝ)^(g+2))⁻¹* |zl u (g+1) (l (g+2) p)-zl u g (l (g+1) a6)| * hc
       linarith
     · rw[if_neg qw] at hv
       rw[gD hv wR,jF];have q0:0≤ ag:=uZ.trans br;split_ifs<;>first|exact uN (uN cm q0) (uN bn (yA _))|exact uN (uN cm q0) (uN bn le_rfl)|exact le_rfl
    _≤_:=yM (ql g) (uN cm (bf br))
  have rZ:(∑ a6∈b (g+1),∑ p∈b g,(vV (zb (g+1) a6.1 a6.2∩zb g p.1 p.2)).toReal*(|o g p-o (g+1) a6| * (ag*(5:ℝ)^g)))≤(9/4:ℝ)*ag*(if g=0 then 0 else
    150*(e:ℝ)*((r:ℝ)+1)*(Cg g+Hg (g-1))):=by
   cases g with
  |zero=>simp[hw0]
  |succ m=>
      rw[if_neg (Nat.succ_ne_zero m),Nat.add_sub_cancel,ySC];calc
       _≤(9/4:ℝ)*ag*(((5:ℝ)^(m+2))⁻¹*∑ p∈b (m+1),∑ a6∈(b (m+2)).filter (fun q=>q∈y3 (5*p.1-3) (5*p.1+7) ×ˢ
          y3 (5*p.2-3) (5*p.2+7)),if zy (l (m+2) a6) (zd (l (m+1) p) 3)≤ r then
         |zl u (m+1) (l (m+2) a6)-zl u m (l (m+1) p)|
        else 0):=by
        simp_rw[mul_sum,sum_filter]
        refine wS fun p hp=>wS fun a6 hp₀=>?_
        have hv:=qr (m+2) a6 (m+1) p hp₀ hp
        by_cases qw:(zb (m+2) a6.1 a6.2∩zb (m+1) p.1 p.2).Nonempty
        · rw[if_pos qw,Nat.max_eq_left (Nat.le_add_right _ 1)] at hv
          rw[if_pos (oM.1 qw).1,if_pos (qf m a6 p hp₀ hp qw)];have rE:(5:ℝ)^(m+1)≤(5:ℝ)^(m+2):=uM cV (Nat.le_succ _);have hm1:=mul_le_mul hv
           (yM
            (yM rE (bf br))
            (yA (o (m+1) p-o (m+2) a6))) (uN (yA _) (uN (bf br) (ao _).le)) (uN cm (v8 _))
          have h5:(5:ℝ)^(m+2)≠0:=dZ (m+2);have qQ:(9/4:ℝ)*((5:ℝ)^(m+2))⁻¹^2*(|o (m+1) p-o (m+2) a6| * (ag*(5:ℝ)^(m+2)))=(9/4:ℝ)*ag*(((5:ℝ)^(m+2))⁻¹* |zl u (m+1) (l (m+2) a6) -
             zl u m (l (m+1) p)|):=by
           have q4:o (m+1) p=zl u m (l (m+1) p):=rfl;have q3:o (m+2) a6=zl u (m+1) (l (m+2) a6):=rfl;have hc:((5:ℝ)^(m+2))⁻¹*(5:ℝ)^(m+2)=1:=j8 h5;rw[q4,q3,abs_sub_comm]
           linear_combination (9/4:ℝ)*ag*((5:ℝ)^(m+2))⁻¹* |zl u (m+1) (l (m+2) a6)-zl u m (l (m+1) p)| * hc
          linarith
        · rw[if_neg qw] at hv
          rw[gD hv wR,jF];have q0:0≤ ag:=uZ.trans br;split_ifs<;>first|exact uN (uN cm q0) (uN bn (yA _))|exact uN (uN cm q0) (uN bn le_rfl)|exact le_rfl
       _≤_:=yM (ql m) (uN cm (bf br))
  dsimp only[d];exact(add_comm _ _).le.trans (gF (gX (gX rB s4) rZ) (k1 (by ring)))
 have qn:Summable d∧(∑' g:ℕ,d g)≤ ar*∑' n:ℕ,|zD u (n+1)| :=by
  clear qd qm ql
  have qh:∀ g,0≤ Cg g:=fun _=>uN bn (vN fun _ _=>yA _)
  have qy:∀ g,0≤ Hg g:=fun _=>vN fun _ _=>vN fun _ _=>uN bn (yA _)
  have qV:∀ g,0≤ d g:=fun g=>by
   dsimp only[d];have q0:=du (by norm_num:(0:ℝ)≤150) (wN e) (dt (n:=r));split_ifs<;>exact uN (uN cm (bf br)) (uT (uT (uN (du (by norm_num) (wN e) (wN r)) (qh _)) (uN q0 (uT (qh _) (qy _)))) (by first|exact le_rfl|exact uN q0 (uT (qh _) (qy _))))
  have q2:∀ G:ℕ,(∑ g∈range G,d g)≤ ar*∑' n:ℕ,|zD u (n+1)| :=by
   intro G
   have oX:(∑ g∈range G,Cg g)≤5*∑' n:ℕ,|zD u (n+1)| :=(qE.sum_le_tsum _ fun g _=>qh g).trans qB
   have sF:(∑ g∈range G,Cg (g+1))≤5*∑' n:ℕ,|zD u (n+1)| :=by
    have bN:(∑ g∈range G,Cg (g+1))≤∑ g∈range (G+1),Cg g:=by rw[ySR];exact u8 (qh 0)
    exact bN.trans ((qE.sum_le_tsum _ fun g _=>qh g).trans qB)
   have sE:(∑ g∈range G,Hg g)≤∑' n:ℕ,|zD u (n+1)| :=(qA.1.sum_le_tsum _ fun g _=>qy g).trans qA.2
   have qY:(∑ g∈range G,if g=0 then (0:ℝ) else Cg g+Hg (g-1))≤6*∑' n:ℕ,|zD u (n+1)| :=by
    cases G with
   |zero=>
       rw[ySZ];exact uN (by norm_num) db
   |succ m=>
       rw[ySR,if_pos rfl,v7];simp_rw[if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,vD];have hc':(∑ g∈range m,Cg (g+1))≤5*∑' n:ℕ,|zD u (n+1)| :=by
        have:(∑ g∈range m,Cg (g+1))≤∑ g∈range (m+1),Cg g:=by rw[ySR];exact u8 (qh 0)
        exact this.trans oX
       exact gF (gX hc' ((qA.1.sum_le_tsum _ fun g _=>qy g).trans qA.2)) (k1 (by ring))
   set S:=∑' n:ℕ,|zD u (n+1)|;have q5:0≤ S:=db;have rD:(∑ g∈range G,d g)≤(9/4:ℝ)*ag*(18*(e:ℝ)*(r:ℝ)*(5*S)+150*(e:ℝ)*((r:ℝ)+1)*(6*S)+150*(e:ℝ)*((r:ℝ)+1)*(6*S)):=by
    have lR:(∑ g∈range G,d g)=(9/4:ℝ)*ag*(18*(e:ℝ)*(r:ℝ)*(∑ g∈range G,Cg g)+150*(e:ℝ)*((r:ℝ)+1)*((∑ g∈range G,Cg (g+1))+∑ g∈range G,Hg g)+150*(e:ℝ)*((r:ℝ)+1)*∑ g∈range G,if g=0 then (0:ℝ) else Cg g+Hg (g-1)):=by
     have lN:∀(c:ℝ) (f:ℕ→ℝ),(∑ g∈range G,if g=0 then (0:ℝ) else c*f g)=c*∑ g∈range G,if g=0 then (0:ℝ) else f g:=by
      intro c f;rw[mul_sum]
      exact vG rfl fun g _=>by split_ifs<;>ring
     have oh:(∑ g∈range G,d g)=(9/4:ℝ)*ag*((∑ g∈range G,18*(e:ℝ)*(r:ℝ)*Cg g)+(∑ g∈range G,150*(e:ℝ)*((r:ℝ)+1)*(Cg (g+1)+Hg g))+(∑ g∈range G,if g=0 then (0:ℝ)
         else 150*(e:ℝ)*((r:ℝ)+1)*(Cg g+Hg (g-1)))):=by
      rw[←vD,←vD,mul_sum]
     rw[oh,lN];simp_rw[←mul_sum,vD]
    rw[lR];refine yM (gX (gX
     (yM oX (du (by norm_num) (wN e) (wN r))) (yM (gF (gX sF sE) (k1 (by ring))) (du (by norm_num) (wN _) dt))) (yM qY (du (by norm_num) (wN _) dt))) (uN cm (bf br))
   have q1:(9/4:ℝ)*ag*(18*(e:ℝ)*(r:ℝ)*5+150*(e:ℝ)*((r:ℝ)+1)*6+150*(e:ℝ)*((r:ℝ)+1)*6)≤ ar :=by
    rw[aH];have m4:(0:ℝ)≤ e:=wN _;have jf:(0:ℝ)≤ r:=wN _;have oe:0≤ ag:=uZ.trans br;calc
     (9/4:ℝ)*ag*(18*(e:ℝ)*(r:ℝ)*5+150*(e:ℝ)*((r:ℝ)+1)*6+150*(e:ℝ)*((r:ℝ)+1)*6)
     ≤6000*ag*((e:ℝ)+1)*((r:ℝ)+1):=by
       have lS:18*(e:ℝ)*(r:ℝ)*5+150*(e:ℝ)*((r:ℝ)+1)*6+150*(e:ℝ)*((r:ℝ)+1)*6≤2000*((e:ℝ)+1)*((r:ℝ)+1):=jP.mp (by rw[show 2000*((e:ℝ)+1)*((r:ℝ)+1)-(18*(e:ℝ)*(r:ℝ)*5+150*(e:ℝ)*((r:ℝ)+1)*6+150*(e:ℝ)*((r:ℝ)+1)*6)=110*(e:ℝ)*(r:ℝ)+200*(e:ℝ)+2000*(r:ℝ)+2000 by ring];exact uT (uT (uT (du (by norm_num:(0:ℝ)≤110) m4 jf) (uN (by norm_num:(0:ℝ)≤200) m4)) (uN (by norm_num:(0:ℝ)≤2000) jf)) (by norm_num:(0:ℝ)≤2000));have rC:0≤ ag*((e:ℝ)+1)*((r:ℝ)+1):=du oe dt dt;exact gF (by{have r1:=yM lS (uN cm oe);rwa[show (9/4:ℝ)*ag*(2000*((e:ℝ)+1)*((r:ℝ)+1))=4500*(ag*((e:ℝ)+1)*((r:ℝ)+1)) by ring] at r1}) (gF (yN (by norm_num:(4500:ℝ)≤6000) rC) (k1 (by ring)))
     _≤_:=u9 (uT uZ (uN dw.le m4))
   calc
    (∑ g∈range G,d g)
    ≤((9/4:ℝ)*ag*(18*(e:ℝ)*(r:ℝ)*5+150*(e:ℝ)*((r:ℝ)+1)*6+150*(e:ℝ)*((r:ℝ)+1)*6))*S:=gF rD (k1 (by ring))
    _≤ ar*S:=yN q1 q5
  have hs:=summable_of_sum_range_le qV q2;exact⟨hs,hs.tsum_le_of_sum_range_le q2⟩
 exact⟨d,qn,qd⟩
include b l e r Kr ag ar hw0 qc qD qz qi qf eZ ee aH u qs v w qb qe qu qk qa qv qt in
lemma sk:∃ E:SR za 1,E.val.1=qa∧(∫ x in za,|E.val.1 x|)≤ ar*(|zD u 0| +∑' n:ℕ,|zD u (n+1)|)∧(∫ x in za,‖E.val.2 x‖)≤ ar*∑' n:ℕ,|zD u (n+1)| ∧∃ d:ℕ→ℝ,Summable d∧∀ g:ℕ,(∑ a6∈b (g+1),∑ k∈y3 g (g+2),∑ p∈b k,(vV (zb (g+1) a6.1 a6.2∩zb k p.1 p.2)).toReal*(|zl u (k-1) (l k p)-zl u g (l (g+1) a6)| *(ag*(5:ℝ)^k)))≤ d g:=by
 have br:1≤ ag:=ee▸(by norm_num:(1:ℝ)≤61*1).trans (yM eZ (by norm_num));let o:(k:ℕ)→ℤ×ℤ→ℝ:=fun k p=>zl u (k-1) (l k p)
 have qo:=m8 b l e r Kr ag ar hw0 qc qD qz eZ ee aH u qs v w qb qe qa qv qt;obtain⟨d,qn,qd⟩:=m7 b l e r Kr ag ar hw0 qc qz qi qf eZ ee aH u qs;have qH:∀ a7 a6,a6∈b a7→∀ y∈zb a7 a6.1 a6.2,‖gV qa y‖ ≤∑ k∈y3 (a7 - 1) (a7+1),∑ p∈b k,(zb k p.1 p.2).indicator
     (fun _=>|o k p-o a7 a6| * (ag*(5:ℝ)^k)) y:=by
  intro a7 a6 hp₀ y hy;have hyS:y∈za:=yB.trans (qc a7 a6 hp₀).2.1 hy
  have lL:qa=ᶠ[nhds y] (fun z=>∑ k∈y3 (a7 - 1) (a7+1),∑ p∈b k,o k p*v k p z):=wE ((bG a7 a6.1 a6.2).mem_nhds hy)
    (qv a7 a6 hp₀)
  have og:(fun z=>o a7 a6+∑ k∈y3 (a7 - 1) (a7+1),∑ p∈b k,(o k p-o a7 a6)*v k p z)=ᶠ[nhds y] qa:=by
   filter_upwards [lL,(bG a7 a6.1 a6.2).mem_nhds hy] with z hz hzf
   rw[hz];simp_rw[sub_mul,ySD,←mul_sum,qk a7 a6 hp₀ z hzf,g8];ring
  have hgv:gV qa y=∑ k∈y3 (a7 - 1) (a7+1),∑ p∈b k,(o k p-o a7 a6)•gV (v k p) y:=by
   ext i
   have kB:(∑ k∈y3 (a7 - 1) (a7+1),∑ p∈b k,(o k p-o a7 a6)•gV (v k p) y) i=∑ k∈y3 (a7 - 1) (a7+1),∑ p∈b k,(o k p-o a7 a6)*fderiv ℝ (v k p) y (single 2 i 1):=by
    simp[gV]
   rw[kB];simp only[gV,←og.fderiv_eq];have hd:∀ k∈y3 (a7 - 1) (a7+1),DifferentiableAt ℝ (fun z=>∑ p∈b k,(o k p-o a7 a6)*v k p z) y:=fun k _=>DifferentiableAt.fun_sum fun p hp=>(((w k p hp).1.differentiable b8).differentiableAt).const_mul _
   rw[fderiv_const_add,fderiv_fun_sum hd,fT];refine vG rfl fun k _=>?_
   rw[fderiv_fun_sum fun p hp=>(((w k p hp).1.differentiable b8).differentiableAt).const_mul _,fT]
   refine vG rfl fun p hp=>?_
   rw[fderiv_const_mul (((w k p hp).1.differentiable b8).differentiableAt),smul_apply,jK]
  rw[hgv]
  refine((norm_sum_le _ _).trans (wS fun k _=>norm_sum_le _ _)).trans
   (wS fun k _=>wS fun p hp=>?_)
  by_cases q7:y∈zb k p.1 p.2
  · rw[y2 q7,jH,j9]
    exact yM (qu k p hp y hyS) (yA _)
  · rw[y1 q7,jH,j9]
    suffices gV (v k p) y=0 by simp[this]
    exact gj fun z=>by rw[qe k p y q7];by_cases hz:z∈za<;>[exact (qb k p hp z hz).1;exact (qe k p z fun m=>hz (yB.trans (qc k p hp).2.1 m)).symm.le]
 have qq:yI (gV qa) za vV∧(∫ x in za,‖gV qa x‖)≤ ar*∑' n:ℕ,|zD u (n+1)| :=by
  have qG:ContinuousOn (gV qa) za:=by
   intro x hx
   refine ContinuousAt.continuousWithinAt ?_
   have qU:=qt.contDiffAt (zh.mem_nhds hx);have hcf:=qU.continuousAt_fderiv b8
   refine(PiLp.continuous_toLp 2 _).continuousAt.comp (continuousAt_pi.mpr fun i=>?_)
   exact(ContinuousLinearMap.apply ℝ ℝ (single 2 i 1)).continuous.continuousAt.comp hcf
  have qM:∀ g:ℕ,(∑ a6∈b (g+1),∫⁻ x in zb (g+1) a6.1 a6.2,‖gV qa x‖ₑ)≤ ofReal (d g):=by
   intro g
   calc
    _≤∑ a6∈b (g+1),∑ k∈y3 g (g+2),∑ p∈b k,ofReal ((vV (zb (g+1) a6.1 a6.2 ∩
      zb k p.1 p.2)).toReal*(|o k p-o (g+1) a6| * (ag*(5:ℝ)^k))):=by
     refine wS fun a6 hp₀=>?_
     have hpt:∀ y∈zb (g+1) a6.1 a6.2,‖gV qa y‖ₑ ≤∑ k∈y3 g (g+2),∑ p∈b k,(zb k p.1 p.2).indicator (fun _=>ofReal (|o k p-o (g+1) a6| * (ag*(5:ℝ)^k))) y:=by
      intro y hy;rw[←enorm_norm,yER (yK _)]
      have h1:=gQ
       (by simpa only[Nat.add_sub_cancel] using qH (g+1) a6 hp₀ y hy)
      refine h1.trans (k1 ?_)
      rw[gR fun k _=>vN fun p _=>gP (fun _ _=>uN (yA _) (uN (bf br) (ao _).le)) y]
      refine vG rfl fun k _=>?_
      rw[gR fun p _=>gP (fun _ _=>uN (yA _) (uN (bf br) (ao _).le)) y]
      refine vG rfl fun p _=>?_
      by_cases hm:y∈zb k p.1 p.2<;>[rw[y2 hm,y2 hm];rw[y1 hm,y1 hm,ENNReal.ofReal_zero]]
     calc
      (∫⁻ y in zb (g+1) a6.1 a6.2,‖gV qa y‖ₑ)
      ≤∫⁻ y in zb (g+1) a6.1 a6.2,∑ k∈y3 g (g+2),∑ p∈b k,(zb k p.1 p.2).indicator (fun _=>ofReal
          (|o k p-o (g+1) a6| * (ag*(5:ℝ)^k))) y:=setLIntegral_mono' (bG _ _ _).measurableSet hpt
      _=_:=by
       rw[yLF _ fun k _=>Finset.measurable_sum _ fun p _=>measurable_const.indicator (bG _ _ _).measurableSet]
       refine vG rfl fun k _=>?_
       rw[yLF _ fun p _=>measurable_const.indicator (bG _ _ _).measurableSet]
       refine vG rfl fun p _=>?_
       rw[lintegral_indicator_const (bG _ _ _).measurableSet,Measure.restrict_apply (bG _ _ _).measurableSet,inter_comm,ofReal_mul wR,yOT,gG];exact ne_of_lt (uX (measure_mono (inter_subset_left.trans
        (yB.trans (qc (g+1) a6 hp₀).2.1)))
        fX)
    _=ofReal (∑ a6∈b (g+1),∑ k∈y3 g (g+2),∑ p∈b k,(vV (zb (g+1) a6.1 a6.2∩zb k p.1 p.2)).toReal*(|o k p-o (g+1) a6| * (ag*(5:ℝ)^k))):=by
     rw[gR fun _ _=>vN fun _ _=>vN fun _ _=>uN wR (uN (yA _) (uN (bf br) (ao _).le))]
     refine vG rfl fun _ _=>?_
     rw[gR fun _ _=>vN fun _ _=>uN wR (uN (yA _) (uN (bf br) (ao _).le))]
     exact vG rfl fun _ _=>(gR fun _ _=>uN wR (uN (yA _) (uN (bf br) (ao _).le))).symm
    _≤ ofReal (d g):=gQ (qd g)
  have qO:(∫⁻ x in za,‖gV qa x‖ₑ)≤∑' g:ℕ,∑ a6∈b (g+1),∫⁻ x in zb (g+1) a6.1 a6.2,‖gV qa x‖ₑ:=by
   have qR:za=⋃ g:ℕ,⋃ a6∈b (g+1),zb (g+1) a6.1 a6.2:=by
    ext x;constructor
    · intro hx
      obtain⟨k,p,hp,hxf⟩:=qD x hx;have hk1:=(qc k p hp).1
      exact yP.mpr ⟨k-1,vU.mpr
       ⟨p,by simpa[show k-1+1=k by omega] using hp, by simpa[show k-1+1=k by omega] using hxf⟩⟩
    · intro hx
      obtain⟨g,hg⟩:=yP.mp hx;obtain⟨p,hp,hxf⟩:=vU.mp hg;exact yB.trans (qc (g+1) p hp).2.1 hxf
   conv_lhs=>rw[qR]
   refine(lintegral_iUnion_le _ _).trans (yTT fun g=>?_)
   refine yIN (b (g+1)) (by simp) fun a s ha ih=>?_
   classical
   have hu:(⋃ a6∈insert a s,zb (g+1) a6.1 a6.2)=zb (g+1) a.1 a.2∪⋃ a6∈s,zb (g+1) a6.1 a6.2:=by
    ext x;simp
   rw[hu,ySI ha];exact(lintegral_union_le _ _ _).trans (add_le_add_right ih _)
  have qJ:∀ g,0≤ d g:=fun g=>(vN fun _ _=>vN fun _ _=>vN fun _ _=>uN wR (uN (yA _) (uN (bf br) (ao _).le))).trans
    (qd g)
  have qp:(∫⁻ x in za,‖gV qa x‖ₑ)≤ ofReal (ar*∑' n:ℕ,|zD u (n+1)|):=by
   refine qO.trans ((yTT qM).trans ?_)
   refine(yTR fun G=>?_).trans
    (gQ qn.2)
   rw[←gR fun g _=>qJ g];exact gQ (qn.1.sum_le_tsum _ fun g _=>qJ g)
  have qF:yI (gV qa) za vV:=⟨qG.aestronglyMeasurable zh.measurableSet,uX qp ofReal_lt_top⟩
  refine⟨qF,?_⟩
  rw[←yOI
   (uN (by rw[aH];exact uT (uT uZ (uN dw.le (wN _))) (du (uN (by norm_num) (bf br)) dt dt)) db),ofReal_integral_norm_eq_lintegral_enorm qF]
  exact qp
 let E:SR za 1:=pR za zh qa qt qo.1 qq.1
 exact⟨E,rfl,qo.2,qq.2,d,qn.1,qd⟩
end
def bh(k m:ℕ)(S:Finset ℕ):Finset ℕ:=(range (2^m)).filter (fun j=>j/2^(m-k)∈S)
lemma eP{k m j:ℕ}{S:Finset ℕ}(hj:j∈bh k m S):j<2^m:=fR.mp (fH.mp hj).1
lemma gm{k:ℕ}{S:Finset ℕ}(hS:∀ i∈S,i<2^k):bh k k S=S:=by
 ext j;simp only[bh,Nat.sub_self,pow_zero,Nat.div_one,fH,fR,and_iff_right_of_imp (fun h=>hS j h)]
def k7:pL (∀{k m n:ℕ},k≤ m → m≤ n → ∀(S:Finset ℕ),bh m n (bh k m S)=bh k n S):=⟨fun {k} {m} {n} _ _ _=>by
 ext j;simp only[bh,fH,fR];constructor
 · rintro⟨hjn,_,hjS⟩
   rw[Nat.div_div_eq_div_mul,←pow_add,show n-m+(m-k)=n-k by omega] at hjS
   exact⟨hjn,hjS⟩
 · rintro⟨hjn,hjS⟩
   refine⟨hjn,?_,?_⟩
   · rw[Nat.div_lt_iff_lt_mul (Nat.pow_pos (vK 1)),←pow_add,show m+(n-m)=n by omega]
     exact hjn
   · rwa[Nat.div_div_eq_div_mul,←pow_add,show n-m+(m-k)=n-k by omega]⟩
lemma pe(m n:ℕ)(A B:Finset ℕ):symmDiff (bh m n A) (bh m n B)=bh m n (symmDiff A B):=by
 ext j;simp only[bh,yMD,fH];exact⟨fun h=>h.elim (fun⟨⟨r,a⟩,b⟩=>⟨r,.inl ⟨a,fun c=>b ⟨r,c⟩⟩⟩) (fun⟨⟨r,a⟩,b⟩=>⟨r,.inr ⟨a,fun c=>b ⟨r,c⟩⟩⟩),fun⟨r,h⟩=>h.elim (fun⟨a,b⟩=>.inl ⟨⟨r,a⟩,fun c=>b c.2⟩) (fun⟨a,b⟩=>.inr ⟨⟨r,a⟩,fun c=>b c.2⟩)⟩
def nw:pL (∀(M d:ℕ),0< d → ∀(Q:Finset ℕ),(∀ q∈Q,q< M) → ((range (M*d)).filter (fun j=>j/d∈Q)).card=Q.card*d):=⟨fun M d hd Q hQ=>by
 have a:(Q×ˢrange d).card=((range (M*d)).filter (fun j=>j/d∈Q)).card:=by
  refine Finset.card_bij (fun p _=>p.1*d+p.2) ?_ ?_ ?_
  · rintro⟨q,r⟩ hp
    obtain⟨hq,hr⟩:=fQ.mp hp
    dsimp only at hq hr ⊢
    have c:q+1≤ M:=hQ q hq;have b:r< d:=fR.mp hr;rw[fH,fR]
    refine⟨?_,?_⟩
    · calc
       q*d+r< q*d+d:=by omega
       _=(q+1)*d:=by ring
       _≤ M*d:=Nat.mul_le_mul_right d c
    · rwa[Nat.mul_comm q d,Nat.mul_add_div hd,Nat.div_eq_of_lt b,v7]
  · rintro⟨aC,ap⟩ hp₁ ⟨bk,am⟩ hp₂ heq
    dsimp only at heq
    have hr₁:ap < d:=fR.mp (fQ.mp hp₁).2;have hr₂:am < d:=fR.mp (fQ.mp hp₂).2;have hq:aC=bk :=by
     have h1:(d*aC+ap)/d=(d*bk+am)/d:=by rw[Nat.mul_comm d aC,Nat.mul_comm d bk,heq]
     simpa only[Nat.mul_add_div hd,Nat.div_eq_of_lt hr₁,Nat.div_eq_of_lt hr₂,v7] using h1
    subst hq;exact Prod.ext rfl (Nat.add_left_cancel heq)
  · intro j hj
    obtain⟨_,hjQ⟩:=fH.mp hj
    refine⟨(j/d,j % d),fQ.mpr ⟨hjQ,fR.mpr (mod_lt j hd)⟩,?_⟩
    dsimp only
    rw[Nat.mul_comm (j/d) d,Nat.div_add_mod]
 rw[←a,card_product,Finset.card_range]⟩
lemma r6{m n:ℕ}(a:m≤ n){Q:Finset ℕ}(hQ:∀ q∈Q,q<2^m):(bh m n Q).card=Q.card*2^(n-m):=by
 unfold bh
 rw[show 2^n=2^m*2^(n-m) by rw[←pow_add,Nat.add_sub_of_le a]];exact nw.1 (2^m) (2^(n-m)) (Nat.pow_pos (vK 1)) Q hQ
lemma kr(s t:{s:ℕ×Finset ℕ // zr s}){n:ℕ}
 (hs:s.val.1≤ n)(ht:t.val.1≤ n):zs s t=((symmDiff (bh s.val.1 n s.val.2) (bh t.val.1 n t.val.2)).card:ℝ) /
   (2:ℝ)^n:=by
 set m:=max s.val.1 t.val.1;have d:s.val.1≤ m:=uF _ _;have c:t.val.1≤ m:=uR _ _;have a:m≤ n:=max_le hs ht;rw[←k7.1 d a,←k7.1 c a,pe,r6 a]
 · have b:(2:ℝ)^n=(2:ℝ)^m*(2:ℝ)^(n-m):=by
    rw[←pow_add,Nat.add_sub_of_le a]
   have e:(2:ℝ)^(n-m)≠0:=(bP (n-m)).ne';rw[Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,b,mul_div_mul_right _ _ e]
   rfl
 · intro q hq
   rcases yMD.mp hq with ⟨hq1,_⟩|⟨hq1,_⟩<;>exact eP hq1
lemma rm(s t:{s:ℕ×Finset ℕ // zr s}):0≤ zs s t:=div_nonneg (wN _) (bP _).le
lemma l5:zr (0,∅):=fun i hi=>absurd hi (Finset.notMem_empty i)
lemma l0:zr (0,{0}):=by
 intro i hi;rw[fS.mp hi];norm_num
lemma rb:zs ⟨(0,∅),l5⟩ ⟨(0,{0}),l0⟩=1:=by
 rw[kr _ _ (le_refl 0) (le_refl 0),gm l5,gm l0];have hs:symmDiff (∅:Finset ℕ) {0}={0}:=by ext x;simp[yMD]
 change ((symmDiff (∅:Finset ℕ) {0}).card:ℝ)/(2:ℝ)^0=1;simp[hs]
lemma r5(M:ℕ)(P Q:ℕ→Prop)
 [DecidablePred P] [DecidablePred Q]:2*((range (M*2)).filter (fun j=>P (j/2)∧(Q (j/2)↔ j % 2=0))).card=((range (M*2)).filter (fun j=>P (j/2))).card:=by
 set U:=(range (M*2)).filter (fun j=>P (j/2));set E:=U.filter (fun j=>Q (j/2)↔ j % 2=0);set O:=U.filter (fun j=>¬(Q (j/2)↔ j % 2=0));have hE:(range (M*2)).filter (fun j=>P (j/2)∧(Q (j/2)↔ j % 2=0))=E:=(Finset.filter_filter _ _ _).symm;have b:E.card+O.card=U.card:=Finset.card_filter_add_card_filter_not _;have d:E.card=O.card:=by
  let fl:=fun j:ℕ=>if j % 2=0 then j+1 else j-1
  have J:∀ j:ℕ,j< M*2→fl j< M*2∧(fl j)/2=j/2∧((fl j)%2=0↔j%2≠0)∧fl (fl j)=j:=fun j c=>by
   dsimp only[fl];by_cases h:j%2=0
   · have h1:(j+1)%2≠0:=by{omega};simp only[h,h1,↓reduceIte,add_tsub_cancel_right,ne_eq,not_true_eq_false];exact⟨by omega,by omega,trivial,trivial⟩
   · have h1:(j-1)%2=0:=by{omega};simp only[h,h1,↓reduceIte,ne_eq,not_false_eq_true];exact⟨by omega,by omega,trivial,by omega⟩
  refine Finset.card_bij (fun j _=>fl j) (fun j hj=>?_) (fun aw lX au lW e=>?_) (fun j hj=>?_)
  · obtain⟨hjU,hjQ⟩:=fH.mp hj;obtain⟨hjr,hjP⟩:=fH.mp hjU;obtain⟨c1,c2,c3,_⟩:=J j (fR.mp hjr)
    refine fH.mpr ⟨fH.mpr ⟨fR.mpr c1,c2.symm▸hjP⟩,fun h=>?_⟩;rw[c2,c3] at h;by_cases z:j%2=0;exacts[(h.mp (hjQ.mpr z)) z,z (hjQ.mp (h.mpr z))]
  · have r1:=(J aw (fR.mp (fH.mp (fH.mp lX).1).1)).2.2.2;have r2:=(J au (fR.mp (fH.mp (fH.mp lW).1).1)).2.2.2;exact r1.symm.trans ((gW fl e).trans r2)
  · obtain⟨hjU,hjQ⟩:=fH.mp hj;obtain⟨hjr,hjP⟩:=fH.mp hjU;obtain⟨c1,c2,c3,c4⟩:=J j (fR.mp hjr)
    refine⟨fl j,fH.mpr ⟨fH.mpr ⟨fR.mpr c1,c2.symm▸hjP⟩,?_⟩,c4⟩;rw[c2,c3];exact⟨fun hq h0=>hjQ (iff_of_true hq h0),fun hn=>Classical.byContradiction fun hq=>hjQ ⟨fun h=>absurd h hq,fun h0=>absurd h0 hn⟩⟩
 rw[hE,Nat.two_mul,←b,d]
def da(m:ℕ)(A B:Finset ℕ)(r:ℕ):Finset ℕ:=(range (2^(m+r+1))).filter
  (fun j=>if j % 2=0 then j/2^(r+1)∈B else j/2^(r+1)∈A)
lemma k6(m:ℕ)(A B:Finset ℕ)(r:ℕ):zr (m+r+1,da m A B r):=fun _ hi=>fR.mp (fH.mp hi).1
lemma lq(m r:ℕ)(Δ:Finset ℕ)(hΔ:∀ q∈Δ,q<2^m)
 (Q:ℕ→Prop)[DecidablePred Q]:((range (2^(m+r+1))).filter
  (fun j=>j/2^(r+1)∈Δ∧(Q (j/2)↔ j % 2=0))).card=Δ.card*2^r:=by
 have h1:(range (2^(m+r+1))).filter
  (fun j=>j/2^(r+1)∈Δ∧(Q (j/2)↔ j % 2=0))=(range (2^(m+r)*2)).filter
   (fun j=>(j/2)/2^r∈Δ∧(Q (j/2)↔ j % 2=0)):=by
  rw[←gE];refine Finset.filter_congr fun j _=>?_
  rw[Nat.div_div_eq_div_mul,gG 2 (2^r),←gE]
 have h2:=r5 (2^(m+r)) (fun u=>u/2^r∈Δ) Q;have h3:(range (2^(m+r)*2)).filter (fun j=>(j/2)/2^r∈Δ)=(range (2^m*2^(r+1))).filter (fun j=>j/2^(r+1)∈Δ):=by
  rw[←gE,←pow_add,g9];refine Finset.filter_congr fun j _=>?_
  rw[Nat.div_div_eq_div_mul,gG 2 (2^r),←gE]
 rw[h3,nw.1 (2^m) (2^(r+1)) (Nat.pow_pos (vK 1)) Δ hΔ,gE,←gY] at h2;rw[h1];omega
def cl(ad aj:{s:ℕ×Finset ℕ // zr s})(r:ℕ):{s:ℕ×Finset ℕ // zr s}:=let m:=max ad.val.1 aj.val.1
 ⟨(m+r+1,da m (bh ad.val.1 m ad.val.2) (bh aj.val.1 m aj.val.2) r),k6 m (bh ad.val.1 m ad.val.2) (bh aj.val.1 m aj.val.2) r⟩
def nK:pL (∀(ad aj:{s:ℕ×Finset ℕ // zr s})(r:ℕ),zs (cl ad aj r) ad=zs ad aj/2):=⟨fun ad aj r=>by
 set m:=max ad.val.1 aj.val.1;set A:=bh ad.val.1 m ad.val.2;set B:=bh aj.val.1 m aj.val.2;have b:ad.val.1≤ m:=uF _ _;have c:m≤ m+r+1:=by omega
 rw[kr (cl ad aj r) ad (n:=m+r+1) (le_refl _) (by omega),show (cl ad aj r).val.1=m+r+1 from rfl,show (cl ad aj r).val.2=da m A B r from rfl,gm (k6 m A B r),←k7.1 b c];have a:symmDiff (da m A B r) (bh m (m+r+1) A)=(range (2^(m+r+1))).filter
   (fun j=>j/2^(r+1)∈symmDiff A B∧(True↔ j % 2=0)):=by
  ext j
  simp only[da,bh,show m+r+1-m=r+1 by omega,yMD,fH]
  by_cases hA:j/2^(r+1)∈A<;>by_cases hB:j/2^(r+1)∈B<;>by_cases h2:j%2=0<;>simp[hA,hB,h2]
 have hΔ:∀ q∈symmDiff A B,q<2^m:=fun q hq=>(yMD.mp hq).elim (fun h=>eP h.1) (fun h=>eP h.1)
 rw[a,lq m r (symmDiff A B) hΔ (fun _=>True)];have hD:zs ad aj=((symmDiff A B).card:ℝ)/(2:ℝ)^m:=rfl;rw[hD,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,gE,pow_add,mul_right_comm ((2:ℝ)^m),mul_div_mul_right _ _ (bP r).ne',←div_div]⟩
def rk:pL (∀(ad aj:{s:ℕ×Finset ℕ // zr s})(r:ℕ),zs aj (cl ad aj r)=zs ad aj/2):=⟨fun ad aj r=>by
 set m:=max ad.val.1 aj.val.1;set A:=bh ad.val.1 m ad.val.2;set B:=bh aj.val.1 m aj.val.2;have b:aj.val.1≤ m:=uR _ _;have c:m≤ m+r+1:=by omega
 rw[kr aj (cl ad aj r) (n:=m+r+1) (by omega) (le_refl _),show (cl ad aj r).val.1=m+r+1 from rfl,show (cl ad aj r).val.2=da m A B r from rfl,gm (k6 m A B r),←k7.1 b c];have a:symmDiff (bh m (m+r+1) B) (da m A B r)=(range (2^(m+r+1))).filter
   (fun j=>j/2^(r+1)∈symmDiff A B∧(False↔ j % 2=0)):=by
  ext j
  simp only[da,bh,show m+r+1-m=r+1 by omega,yMD,fH]
  by_cases hA:j/2^(r+1)∈A<;>by_cases hB:j/2^(r+1)∈B<;>by_cases h2:j%2=0<;>simp[hA,hB,h2]
 have hΔ:∀ q∈symmDiff A B,q<2^m:=fun q hq=>(yMD.mp hq).elim (fun h=>eP h.1) (fun h=>eP h.1)
 rw[a,lq m r (symmDiff A B) hΔ (fun _=>False)];have hD:zs ad aj=((symmDiff A B).card:ℝ)/(2:ℝ)^m:=rfl;rw[hD,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,gE,pow_add,mul_right_comm ((2:ℝ)^m),mul_div_mul_right _ _ (bP r).ne',←div_div]⟩
def rl:pL (∀(ad aj:{s:ℕ×Finset ℕ // zr s}){ap am:ℕ},ap < am → zs (cl ad aj ap) (cl ad aj am)=zs ad aj/2):=⟨fun ad aj {ap} {am} _=>by
 set m:=max ad.val.1 aj.val.1;set A:=bh ad.val.1 m ad.val.2;set B:=bh aj.val.1 m aj.val.2;have f:(cl ad aj ap).val.1≤ m+am+1:=by
  change m+ap+1≤ m+am+1;omega
 rw[kr (cl ad aj ap) (cl ad aj am) (n:=m+am+1) f (le_refl _),show (cl ad aj ap).val.1=m+ap+1 from rfl,show (cl ad aj ap).val.2=da m A B ap from rfl,show (cl ad aj am).val.1=m+am+1 from rfl,show (cl ad aj am).val.2=da m A B am from rfl,gm (k6 m A B am)];set k:=am - ap - 1;have d:m+am+1-(m+ap+1)=k+1:=by omega
 have e:symmDiff (bh (m+ap+1) (m+am+1) (da m A B ap))
  (da m A B am)=(range (2^(m+am+1))).filter
   (fun j=>j/2^(am+1)∈symmDiff A B∧((j/2)/2^k % 2≠0↔ j % 2=0)):=by
  ext j;simp only[bh,da,d,yMD,fH,fR]
  have b:j/2^(k+1)/2^(ap+1)=j/2^(am+1):=by rw[Nat.div_div_eq_div_mul,←pow_add,show k+1+(ap+1)=am+1 by omega]
  have a:j/2/2^k=j/2^(k+1):=by rw[Nat.div_div_eq_div_mul,gG 2 (2^k),←gE]
  have c:j<2^(m+am+1)→ j/2^(k+1)<2^(m+ap+1):=by
   intro hj
   rw[Nat.div_lt_iff_lt_mul (Nat.pow_pos (vK 1)),←pow_add,show m+ap+1+(k+1)=m+am+1 by omega];exact hj
  rw[b,a];by_cases hj:j<2^(m+am+1)
  · simp only[hj,c hj,true_and];by_cases hA:j/2^(am+1)∈A<;>by_cases hB:j/2^(am+1)∈B<;>by_cases h1:j/2^(k+1)%2=0<;>by_cases h2:j%2=0<;>simp[hA,hB,h1,h2]
  · simp[hj]
 have hΔ:∀ q∈symmDiff A B,q<2^m:=by
  intro q hq
  rcases yMD.mp hq with ⟨hq1,_⟩|⟨hq1,_⟩<;>exact eP hq1
 rw[e,lq m am (symmDiff A B) hΔ (fun u=>u/2^k % 2≠0)];have hD:zs ad aj=((symmDiff A B).card:ℝ)/(2:ℝ)^m:=rfl;rw[hD,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,gE,pow_add,mul_right_comm ((2:ℝ)^m),mul_div_mul_right _ _ (bP am).ne',←div_div]⟩
def z3:pL (∀(G:{s:ℕ×Finset ℕ // zr s}→ℕ→ℝ)(c M:ℝ),0< c → (∀ s t,Summable (fun n:ℕ=>|G s n-G t n|)) → (∀ s t,c*zs s t≤∑' n:ℕ,|G s n-G t n|) → (∀ s t,(∑' n:ℕ,|G s n-G t n|)≤ M*zs s t) → False):=⟨fun G c M hc b w qd=>by
 let Qset:Set ℝ:={q:ℝ|∃ s t,0< zs s t∧q=(∑' n:ℕ,|G s n-G t n|)/zs s t};let ez:{s:ℕ×Finset ℕ // zr s}:=⟨(0,∅),l5⟩;let bC:{s:ℕ×Finset ℕ // zr s}:=⟨(0,{0}),l0⟩;have d:zs ez bC=1:=rb;have qk:Qset.Nonempty:=⟨_,ez,bC,by rw[d];norm_num,rfl⟩;have y:BddAbove Qset:=by
  refine⟨M,?_⟩
  rintro q ⟨s,t,hd,rfl⟩
  exact(jG hd).mpr (qd s t)
 set S:=sSup Qset;have m:∀ s t,(∑' n:ℕ,|G s n-G t n|)≤ S*zs s t:=by
  intro s t
  rcases lt_or_eq_of_le (rm s t) with hd|hd
  · exact(jG hd).mp (le_csSup y ⟨s,t,hd,rfl⟩)
  · have h0:(∑' n:ℕ,|G s n-G t n|)≤0:=by simpa[←hd] using qd s t
    have ql:0≤∑' n:ℕ,|G s n-G t n| :=db;rw[←hd,gU,gD h0 ql]
 set ε:=c/12;have hε:0 < ε:=div_pos hc (by norm_num);obtain⟨q,⟨ad,aj,hD,rfl⟩,hq⟩:=exists_lt_of_lt_csSup qk (sub_lt_self S hε);set D:=zs ad aj;have qo:(S - ε)*D<∑' n:ℕ,|G ad n-G aj n| :=(uH hD).mp hq;have u:=(b ad aj).hasSum.tendsto_sum_nat;have qm:=u.eventually (Ioi_mem_nhds (lt_trans (mul_lt_mul_of_pos_right (show S-2*ε< S-ε by rw[two_mul,sub_add_eq_sub_sub];exact sub_lt_self _ hε) hD) qo));obtain⟨N,hN⟩:=qm.exists;have o:(S-2*ε)*D≤∑ n∈range N,|G ad n-G aj n| :=le_of_lt hN;let a:ℕ→{s:ℕ×Finset ℕ // zr s}:=cl ad aj;have g:∀ r:ℕ,(∑' n:ℕ,|G (a r) (n+N)-G ad (n+N)|)≤2*ε*D:=by
  intro r
  have qq:(∑ n∈range N,|G (a r) n-G ad n|)+(∑' n:ℕ,|G (a r) (n+N)-G ad (n+N)|)≤ S*(D/2):=by
   rw[(b (a r) ad).sum_add_tsum_nat_add N,←nK.1 ad aj r];exact m (a r) ad
  have qp:(∑ n∈range N,|G aj n-G (a r) n|)+(∑' n:ℕ,|G aj (n+N)-G (a r) (n+N)|)≤ S*(D/2):=by
   rw[(b aj (a r)).sum_add_tsum_nat_add N,←rk.1 ad aj r];exact m aj (a r)
  have qr:0≤∑' n:ℕ,|G aj (n+N)-G (a r) (n+N)| :=db;have qh:(∑ n∈range N,|G ad n-G aj n|)≤(∑ n∈range N,|G (a r) n-G ad n|)+(∑ n∈range N,|G aj n-G (a r) n|):=by
   rw[←vD];refine wS fun n _=>?_
   rw[dH (G (a r) n) (G ad n),dH (G aj n) (G (a r) n)];exact uS (G ad n) (G (a r) n) (G aj n)
  exact le_of_add_le_add_right (a:=(S-2*ε)*D) ((jZ (bB (o.trans qh) _) qr).trans (gF (k1 (by ring)) ((gX qq qp).trans (k1 (by ring)))))
 have p:0≤ S:=by
  have h1:=le_csSup y ⟨ez,bC,d▸vX,rfl⟩;have h2:=w ez bC;rw[d,g8] at h2;rw[d,div_one] at h1;exact(hc.le.trans h2).trans h1
 let R:ℝ:=S*(D/2);let v:ℕ→Fin N→ℝ:=fun r i=>G (a r) i.val-G ad i.val
 have j:∀ r:ℕ,v r∈closedBall (0:Fin N→ℝ) R:=by
  intro r;rw[wB,dist_zero_right]
  refine(pi_norm_le_iff_of_nonneg (uN p (half_pos hD).le)).mpr fun i=>?_
  have qc: |G (a r) i.val-G ad i.val| ≤∑ n∈range N,|G (a r) n-G ad n| :=vL (f:=fun n=>|G (a r) n-G ad n|)
    (fun _ _=>yA _) (fR.mpr i.isLt)
  have qb:(∑ n∈range N,|G (a r) n-G ad n|)≤∑' n:ℕ,|G (a r) n-G ad n| :=by
   have ht:0≤∑' n:ℕ,|G (a r) (n+N)-G ad (n+N)| :=db;rw[←(b (a r) ad).sum_add_tsum_nat_add N];exact u8 ht
  have qa:(∑' n:ℕ,|G (a r) n-G ad n|)≤ R:=by
   change (∑' n:ℕ,|G (a r) n-G ad n|)≤ S*(D/2);rw[←nK.1 ad aj r];exact m (a r) ad
  exact gF qc (gF qb qa)
 obtain⟨x,_,φ,hφ,hφ_tend⟩:=(isCompact_closedBall (0:Fin N→ℝ) R).tendsto_subseq j
 have hδ:0 < ε*D/(2*((N:ℝ)+1)):=div_pos (mul_pos hε hD) (mul_pos aV ds);obtain⟨K,hK⟩:=Metric.tendsto_atTop.mp hφ_tend _ hδ;let ap :=φ K;let am :=φ (K+1);have hr:ap < am :=hφ (Nat.lt_succ_self K);have qv:dist (v ap) x < ε*D/(2*((N:ℝ)+1)):=hK K (le_refl K);have qu:dist (v am) x < ε*D/(2*((N:ℝ)+1)):=hK (K+1) (Nat.le_succ K);have l:(∑ n∈range N,|G (a ap) n-G (a am) n|) < ε*D:=by
  rw[←Fin.sum_univ_eq_sum_range];have qi:∀ i:Fin N,|G (a ap) i.val-G (a am) i.val| ≤ε*D/((N:ℝ)+1):=by
   intro i
   have qn:G (a ap) i.val-G (a am) i.val=v ap i-v am i:=by
    simp only[v];ring
   have qt: |v ap i-v am i| ≤ dist (v ap) (v am):=dist_le_pi_dist (v ap) (v am) i;have qs:dist (v ap) (v am)≤ dist (v ap) x+dist (v am) x:=dist_triangle_right _ _ _;have qg:ε*D/(2*((N:ℝ)+1))+ε*D/(2*((N:ℝ)+1))=ε*D/((N:ℝ)+1):=by
    rw[←add_div,←two_mul,mul_div_mul_left _ _ two_ne_zero]
   rw[qn];exact qt.trans (qs.trans (qg▸(add_lt_add qv qu).le))
  calc
   (∑ i:Fin N,|G (a ap) i.val-G (a am) i.val|)
   ≤∑ _i:Fin N,(ε*D/((N:ℝ)+1)):=wS fun i _=>qi i
   _=(N:ℝ)*(ε*D/((N:ℝ)+1)):=by simp
   _<((N:ℝ)+1)*(ε*D/((N:ℝ)+1)):=mul_lt_mul_of_pos_right (lt_add_one (N:ℝ)) (div_pos (mul_pos hε hD) ds)
   _=ε*D:=mul_div_cancel₀ _ ds.ne'
 have k:(∑' n:ℕ,|G (a ap) (n+N)-G (a am) (n+N)|)≤4*ε*D:=by
  have qf:Summable (fun n:ℕ=>|G (a ap) (n+N)-G ad (n+N)|):=(b (a ap) ad).comp_injective (add_left_injective N);have qe:Summable (fun n:ℕ=>|G (a am) (n+N)-G ad (n+N)|):=(b (a am) ad).comp_injective (add_left_injective N);have z:Summable (fun n:ℕ=>|G (a ap) (n+N)-G (a am) (n+N)|):=(b (a ap) (a am)).comp_injective (add_left_injective N);calc
   (∑' n:ℕ,|G (a ap) (n+N)-G (a am) (n+N)|)
   ≤∑' n:ℕ,(|G (a ap) (n+N)-G ad (n+N)| + |G (a am) (n+N)-G ad (n+N)|):=by
     refine z.tsum_le_tsum (fun n=>?_) (qf.add qe)
     rw[dH (G (a am) (n+N)) (G ad (n+N))];exact uS _ _ _
   _=(∑' n:ℕ,|G (a ap) (n+N)-G ad (n+N)|)+(∑' n:ℕ,|G (a am) (n+N)-G ad (n+N)|):=qf.tsum_add qe
   _≤2*ε*D+2*ε*D:=gX (g ap) (g am)
   _=4*ε*D:=by ring
 have e:c*(D/2)≤∑' n:ℕ,|G (a ap) n-G (a am) n| :=by
  rw[←rl.1 ad aj hr];exact w (a ap) (a am)
 rw[←(b (a ap) (a am)).sum_add_tsum_nat_add N] at e;exact not_le_of_gt (e.trans_lt (add_lt_add_of_lt_of_le l k)) (gF (k1 (by dsimp only[ε];ring)) (gF (yN (by norm_num:(5:ℝ)/12≤1/2) (mul_pos hc hD).le) (k1 (by ring))))⟩
lemma dr(x y:ℝ):zu x y 1=y:=rfl
lemma fg(p:E2):zu (p 0) (p 1)=p:=by
 ext i
 refine Fin.cases rfl (fun j=>?_) i
 exact Fin.cases rfl (fun k=>Fin.elim0 k) j
lemma kZ(v:E2):v=v 0•single 2 (0:Fin 2) (1:ℝ)+v 1•single 2 (1:Fin 2) (1:ℝ):=by
 ext i
 refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.elim0 k) j) i<;>simp
lemma nd(v:E2):‖v‖≤ |v 0| + |v 1| :=by
 conv_lhs=>rw[kZ v]
 calc
  ‖v 0•(single 2 (0:Fin 2) (1:ℝ):E2)+v 1•(single 2 (1:Fin 2) (1:ℝ):E2)‖
  ≤‖v 0•(single 2 (0:Fin 2) (1:ℝ):E2)‖ +‖v 1•(single 2 (1:Fin 2) (1:ℝ):E2)‖:=norm_add_le _ _
  _= |v 0| + |v 1| :=by simp[jH]
lemma kq(v:E2)(i:Fin 2): |v i| ≤‖v‖:=by simpa using PiLp.norm_apply_le v i
def bK(i:Fin 2):E2 →L[ℝ] ℝ:=wP i
lemma k5(x y:ℝ):HasDerivAt (fun t:ℝ=>zu t y) (single 2 0 1) x:=by
 let eB:E2:=single 2 (0:Fin 2) (1:ℝ);have a:(fun t:ℝ=>zu t y)=fun t:ℝ=>zu 0 y+t•eB :=by
  ext t i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.elim0 k) j) i<;>simp[zu,eB]
 rw[a];simpa[eB] using ((hasDerivAt_id x).smul_const eB).const_add (zu 0 y)
lemma fu(x y:ℝ):HasDerivAt (fun t:ℝ=>zu x t) (single 2 1 1) y:=by
 let aW:E2:=single 2 (1:Fin 2) (1:ℝ);have a:(fun t:ℝ=>zu x t)=fun t:ℝ=>zu x 0+t•aW :=by
  ext t i
  refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.elim0 k) j) i<;>simp[zu,aW]
 rw[a];simpa[aW] using ((hasDerivAt_id y).smul_const aW).const_add (zu x 0)
lemma nc{f:E2→ℝ}{x y:ℝ}
 (hf:DifferentiableAt ℝ f (zu x y)):(gV f (zu x y)) 0=deriv (fun t:ℝ=>f (zu t y)) x:=(hf.hasFDerivAt.comp_hasDerivAt x (k5 x y)).deriv.symm
lemma nb{f:E2→ℝ}{x y:ℝ}
 (hf:DifferentiableAt ℝ f (zu x y)):(gV f (zu x y)) 1=deriv (fun t:ℝ=>f (zu x t)) y:=(hf.hasFDerivAt.comp_hasDerivAt y (fu x y)).deriv.symm
def cJ:ℝ×ℝ ≃ᵐ E2:=MeasurableEquiv.finTwoArrow.symm.trans
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toHomeomorph.toMeasurableEquiv
lemma eK:MeasurePreserving cJ (vV.prod vV) vV:=(PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
lemma k4{f:E2→ℝ}(hf:yJ f vV):(∫ p,f p)=∫ y:ℝ,∫ x:ℝ,f (zu x y):=by
 have a:yJ (f∘cJ) (vV.prod vV):=(eK.integrable_comp_emb cJ.measurableEmbedding).mpr hf;rw[←eK.integral_comp cJ.measurableEmbedding f];exact integral_prod_symm (f∘cJ) a
lemma np{f:E2→ℝ}(hf:yJ f vV):(∫ p,f p)=∫ x:ℝ,∫ y:ℝ,f (zu x y):=by
 have a:yJ (f∘cJ) (vV.prod vV):=(eK.integrable_comp_emb cJ.measurableEmbedding).mpr hf;rw[←eK.integral_comp cJ.measurableEmbedding f];exact integral_prod (f∘cJ) a
lemma nn{E:Type*}[NormedAddCommGroup E]
 {f:E2→ E}(b:AEStronglyMeasurable f vV)
 {B:ℝ→ℝ}(hB:yJ B vV)
 (hx:∀ y:ℝ,yJ (fun x:ℝ=>f (zu x y)) vV)
 (d:∀ y:ℝ,(∫ x:ℝ,‖f (zu x y)‖)≤ B y):yJ f vV∧(∫ p,‖f p‖)≤∫ y:ℝ,B y:=by
 have c:AEStronglyMeasurable (f∘cJ) (vV.prod vV):=b.comp_quasiMeasurePreserving eK.quasiMeasurePreserving;have a:yJ (f∘cJ) (vV.prod vV):=by
  refine(integrable_prod_iff' c).mpr ⟨vF hx,?_⟩
  refine hB.mono' c.norm.prod_swap.integral_prod_right'
   (vF fun y=>?_)
  rw[Real.norm_of_nonneg dv];exact d y
 have hf:yJ f vV:=(eK.integrable_comp_emb cJ.measurableEmbedding).mp a
 refine⟨hf,?_⟩
 rw[k4 hf.norm];exact integral_mono a.norm.integral_prod_right hB d
lemma dG(a b r:ℝ):yJ ((Ioo a b).indicator (fun _:ℝ=>r)) vV:=(yIC (hs:=measure_Ioo_lt_top.ne)).integrable_indicator jC
lemma ff{a b:ℝ}(c:a≤ b)(r:ℝ):(∫ x:ℝ,(Ioo a b).indicator (fun _:ℝ=>r) x)=(b-a)*r:=by
 rw[yII jC,ySX,Measure.real,yVI,gT (jP.mpr c),jK]
lemma dq:IsOpen {p:E2|p 1<0}:=g5 (bK 1).continuous yC
def gl:pL (∀{f:E2→ℝ}{s:Set E2},IsOpen s → ContDiffOn ℝ ∞ f s → ContinuousOn (gV f) s):=⟨fun {f} {s} hs hf=>by
 have a:ContinuousOn (fderiv ℝ f) s:=by
  refine(hf.continuousOn_fderivWithin hs.uniqueDiffOn (by simp)).congr fun p hp=>?_
  exact(fderivWithin_of_isOpen hs hp).symm
 refine(PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr fun i=>?_)
 exact(ContinuousLinearMap.apply ℝ ℝ (single 2 i 1)).continuous.comp_continuousOn a⟩
lemma nm{E:Type*}[NormedAddCommGroup E]
 [NormedSpace ℝ E] {U:Set E2} (a:∀ x,x 1<0→ x∈U)
 {f:E2→ E}(hf:∀ x,¬ x 1<0→ f x=0):(∫ x in U,f x)=∫ x,f x:=uD fun x hx=>hf x fun h=>hx (a x h)
lemma kX{E:Type*}[NormedAddCommGroup E]
 {μ:Measure E2} {f:E2→ E}
 (hf:AEStronglyMeasurable f μ):(eLpNorm f 1 μ).toReal=∫ x,‖f x‖ ∂μ:=by
 rw[eLpNorm_one_eq_lintegral_enorm,integral_norm_eq_lintegral_enorm hf]
def et:pL (∀{t:ℝ},t∉Ioo (0:ℝ) 1 → deriv yS t=0):=⟨fun {t} ht=>by
 have a:Continuous (deriv yS):=(yS.contDiff (n:=(1:ℕ∞))).continuous_deriv le_rfl
 by_cases h0:t≤0
 · have b:t∈closure (Iio (0:ℝ)):=by
    rw[closure_Iio];exact h0
   refine g4 (fun x (hx:x<0)=>?_) (isClosed_eq a yC) b
   refine((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_).deriv
   filter_upwards [Iio_mem_nhds hx] with u (hu:u<0)
   exact yS.zero_of_nonpos (le_of_lt hu)
 · have h1:1≤ t:=by
    by_contra bb
    exact ht ⟨jL h0,jL bb⟩
   have b:t∈closure (Ioi (1:ℝ)):=by
    rw[closure_Ioi];exact h1
   refine g4 (fun x (hx:1< x)=>?_) (isClosed_eq a yC) b
   refine((hasDerivAt_const x (1:ℝ)).congr_of_eventuallyEq ?_).deriv
   filter_upwards [Ioi_mem_nhds hx] with u (hu:1< u)
   exact yS.one_of_one_le (le_of_lt hu)⟩
def k3:pL (∃ K:ℝ,1≤ K∧∀ t:ℝ,|deriv yS t| ≤ K):=⟨by
 have a:Continuous (deriv yS):=(yS.contDiff (n:=(1:ℕ∞))).continuous_deriv le_rfl;obtain⟨mm,jq⟩:=uQ.exists_bound_of_continuousOn
  (s:=Icc (0:ℝ) 1) a.continuousOn
 refine⟨max mm 1,uR _ _,fun t=>?_⟩
 by_cases ht:t∈Ioo (0:ℝ) 1
 · exact gF (jq t ⟨le_of_lt ht.1,le_of_lt ht.2⟩) (uF _ _)
 · rw[et.1 ht,abs_zero]
   exact gF uZ (uR _ _)⟩
lemma ft(t:ℝ):HasDerivAt yS (deriv yS t) t:=((yS.contDiff (n:=(1:ℕ∞))).differentiable one_ne_zero t).hasDerivAt
def cn(t:ℝ):ℝ:=yS (2*(t+1))
lemma nH:ContDiff ℝ ∞ cn:=yS.contDiff.comp (uE.mul (contDiff_id.add uE))
lemma lz(t:ℝ):0≤ cn t:=yS.nonneg _
lemma lA(t:ℝ):cn t≤1:=yS.le_one _
lemma nJ{t:ℝ}(ht:t≤ -1):cn t=0:=yS.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos aV.le (by simpa using bo ht 1))
lemma rj{t:ℝ}(ht: -1/2≤ t):cn t=1:=yS.one_of_one_le (by have r:=yM (bo ht 1) aV.le;rwa[show (2:ℝ)*(-1/2+1)=1 by norm_num] at r)
lemma nl(t:ℝ):HasDerivAt cn (deriv yS (2*(t+1))*2) t:=by
 have a:HasDerivAt (fun u:ℝ=>2*(u+1)) 2 t:=by simpa using ((hasDerivAt_id t).add_const (1:ℝ)).const_mul (2:ℝ)
 exact(ft (2*(t+1))).comp t a
lemma rg{t:ℝ}(ht:t≤ -1):deriv cn t=0:=by rw[(nl t).deriv,et.1 (fun h=>h.1.not_ge (mul_nonpos_of_nonneg_of_nonpos aV.le (by simpa using bo ht 1))),jF]
lemma ra{K:ℝ}(hK:∀ s,|deriv yS s| ≤ K)(t:ℝ): |deriv cn t| ≤2*K:=by
 rw[(nl t).deriv,abs_mul,uW aV,gG];exact yM (hK _) aV.le
def z2(a b x y:ℝ):ℝ:=if y<0 then
  yS ((x-a)/(-y))*yS ((b-x)/(-y))
 else 0
def zT(c a b:ℝ)(p:E2):ℝ:=cn (p 1/c)*z2 a b (p 0) (p 1)
def zX(c a b:ℝ)
 (p:E2):E2:=if p 1<0 then gV (zT c a b) p else 0
lemma kW(a b x y:ℝ):0≤ z2 a b x y:=by
 unfold z2
 split_ifs
 · exact uN (yS.nonneg _) (yS.nonneg _)
 · exact le_refl 0
lemma nk(a b x y:ℝ):z2 a b x y≤1:=by
 unfold z2
 split_ifs
 · exact mul_le_one₀ (yS.le_one _) (yS.nonneg _)
    (yS.le_one _)
 · exact uZ
lemma kV{a b x y:ℝ}(hx:x≤ a):z2 a b x y=0:=by
 unfold z2
 split_ifs with hy
 · rw[yS.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (neg_nonneg.mpr hy.le)),jF]
 · rfl
lemma kU{a b x y:ℝ}(hx:b≤ x):z2 a b x y=0:=by
 unfold z2
 split_ifs with hy
 · have h0:yS ((b-x)/(-y))=0:=yS.zero_of_nonpos
     (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (neg_nonneg.mpr hy.le))
   rw[h0,gU]
 · rfl
lemma lr(c a b:ℝ)(p:E2):0≤ zT c a b p:=uN (lz _) (kW _ _ _ _)
lemma nz(c a b:ℝ)(p:E2):zT c a b p≤1:=mul_le_one₀ (lA _) (kW _ _ _ _) (nk _ _ _ _)
lemma es{c a b:ℝ}{p:E2}
 (hp:¬ p 1<0):zT c a b p=0:=by
 simp[zT,z2,hp]
lemma eM{c a b:ℝ}(hc:0< c){p:E2}
 (hp:p 1≤ -c):zT c a b p=0:=by
 have d:p 1/c≤ -1:=(jG hc).mpr (by simpa only[neg_one_mul] using hp);simp[zT,nJ d]
lemma dK{c a b:ℝ}{p:E2}
 (hp:p 0≤ a):zT c a b p=0:=by
 simp[zT,kV hp]
lemma dJ{c a b:ℝ}{p:E2}
 (hp:b≤ p 0):zT c a b p=0:=by
 simp[zT,kU hp]
lemma nA{c a b:ℝ}{p:E2}(hy:p 1<0)
 (d: -1/2≤ p 1/c)(f:a-p 1≤ p 0)(e:p 0≤ b+p 1):zT c a b p=1:=by
 have hs:0 < -p 1:=neg_pos.mpr hy;have hu:1≤(p 0-a)/(-p 1):=(v0 hs).mpr (by rw[g7];exact le_sub_iff_add_le'.mpr (by rwa[jU] at f));have hv:1≤(b-p 0)/(-p 1):=(v0 hs).mpr (by rwa[g7,le_sub_comm,sub_neg_eq_add]);simp[zT,z2,hy,rj d,yS.one_of_one_le hu,yS.one_of_one_le hv]
lemma e8(c a b:ℝ){p:E2}(hp:p 1<0):ContDiffAt ℝ ∞ (zT c a b) p:=by
 have f:ContDiffAt ℝ ∞ (fun q:E2=>q 0) p:=(bK 0).contDiff.contDiffAt;have d:ContDiffAt ℝ ∞ (fun q:E2=>q 1) p:=(bK 1).contDiff.contDiffAt;have e: -p 1≠0:=ne_of_gt (neg_pos.mpr hp);have hu:ContDiffAt ℝ ∞ (fun q:E2=>
  yS ((q 0-a)/(-q 1))) p:=yS.contDiff.contDiffAt.comp p ((f.sub contDiffAt_const).div d.neg e)
 have hv:ContDiffAt ℝ ∞ (fun q:E2=>
  yS ((b-q 0)/(-q 1))) p:=yS.contDiff.contDiffAt.comp p ((contDiffAt_const.sub f).div d.neg e)
 have g:ContDiffAt ℝ ∞ (fun q:E2=>cn (q 1/c)) p:=nH.contDiffAt.comp p (d.div_const c)
 refine(g.mul (hu.mul hv)).congr_of_eventuallyEq ?_
 filter_upwards [dq.mem_nhds hp] with q (hq:q 1<0)
 simp[zT,z2,hq]
lemma eu(c a b:ℝ):ContDiffOn ℝ ∞ (zT c a b) {p:E2|p 1<0}:=fun _ hp=>(e8 c a b hp).contDiffWithinAt
lemma r9(c a b:ℝ):AEStronglyMeasurable (zT c a b) vV:=by
 set H:Set E2:={p|p 1<0};have d:zT c a b=H.indicator (zT c a b):=by
  ext p
  by_cases hp:p∈H
  · exact(y2 hp _).symm
  · rw[y1 hp,es hp]
 rw[d,aestronglyMeasurable_indicator_iff dq.measurableSet];exact(eu c a b).continuousOn.aestronglyMeasurable dq.measurableSet
lemma r8(c a b:ℝ):AEStronglyMeasurable (zX c a b) vV:=by
 have d:zX c a b={p:E2|p 1<0}.indicator (gV (zT c a b)):=by
  ext p;simp[zX,indicator]
 rw[d,aestronglyMeasurable_indicator_iff dq.measurableSet]
 exact(gl.1 dq (eu c a b)).aestronglyMeasurable
  dq.measurableSet
def kT:pL (∀(a b x:ℝ){y:ℝ},y<0 → HasDerivAt (fun t:ℝ=>z2 a b t y)
  (deriv yS ((x-a)/(-y))*(1/(-y))*yS ((b-x)/(-y))+yS ((x-a)/(-y))*(deriv yS ((b-x)/(-y))*(-(1/(-y))))) x):=⟨fun a b x {y} hy=>by
 have hu:HasDerivAt (fun t:ℝ=>yS ((t-a)/(-y)))
  (deriv yS ((x-a)/(-y))*(1/(-y))) x:=by
  refine(ft _).comp x ?_
  simpa[uV] using ((hasDerivAt_id x).sub_const a).div_const (-y)
 have hv:HasDerivAt (fun t:ℝ=>yS ((b-t)/(-y)))
  (deriv yS ((b-x)/(-y))*(-(1/(-y)))) x:=by
  refine(ft _).comp x ?_
  simpa[uV] using ((hasDerivAt_id x).const_sub b).div_const (-y)
 have c:(fun t:ℝ=>z2 a b t y)=fun t:ℝ=>
  yS ((t-a)/(-y))*yS ((b-t)/(-y)):=by
  ext t;simp[z2,hy]
 rw[c];exact hu.mul hv⟩
def nj:pL (∀(a b x:ℝ){y:ℝ},y<0 → HasDerivAt (fun t:ℝ=>z2 a b x t)
  (deriv yS ((x-a)/(-y))*((x-a)/(-y)^2)*yS ((b-x)/(-y))+yS ((x-a)/(-y))*(deriv yS ((b-x)/(-y))*((b-x)/(-y)^2))) y):=⟨fun a b x {y} hy=>by
 have c: -y≠0:=ne_of_gt (neg_pos.mpr hy);have hq:∀ r:ℝ,HasDerivAt (fun t:ℝ=>r/(-t)) (r/(-y)^2) y:=by
  intro r;have h1:=(hasDerivAt_const y r).div (hasDerivAt_id' y).neg c
  have h2:(0*-y-r*-1)/(-y)^2=r/(-y)^2:=by ring
  exact h2▸h1
 have hu:=(ft ((x-a)/(-y))).comp y (hq (x-a));have hv:=(ft ((b-x)/(-y))).comp y (hq (b-x))
 refine(hu.mul hv).congr_of_eventuallyEq ?_
 filter_upwards [Iio_mem_nhds hy] with t (ht:t<0)
 simp[z2,ht]⟩
def rd:pL (∀{K:ℝ},0≤ K → (∀ s,|deriv yS s| ≤ K) → ∀(a b x:ℝ){y:ℝ},y<0 → |deriv (fun t:ℝ=>z2 a b t y) x| ≤(Ioo a (a-y)).indicator (fun _:ℝ=>K/(-y)) x+(Ioo (b+y) b).indicator (fun _:ℝ=>K/(-y)) x):=⟨fun {K} _ hK a b x {y} hy=>by
 have hs:0 < -y:=neg_pos.mpr hy;rw[(kT.1 a b x hy).deriv];refine gF (abs_add_le _ _) (gX ?_ ?_)
 · by_cases hx:x∈Ioo a (a-y)
   · rw[y2 hx,abs_mul,abs_mul,uW (f6.mpr hs),uO (yS.nonneg _),uV,one_div]
     calc
      |deriv yS ((x-a)/ -y)| * (-y)⁻¹*yS ((b-x)/ -y)
      ≤ K*(-y)⁻¹*1:=mul_le_mul (yN (hK _) (bz hs.le))
        (yS.le_one _) (yS.nonneg _) (uN ((yA _).trans (hK 0)) (bz hs.le))
      _=K*(-y)⁻¹:=g8 _
   · have hu:(x-a)/(-y)∉Ioo (0:ℝ) 1:=by
      rintro⟨h1,h2⟩;exact hx ⟨jS.mp (by simpa only[jF] using (uH hs).mp h1),by have r:=cf ((uG hs).mp h2) a;rwa[g7,jR,add_comm] at r⟩
     rw[y1 hx,et.1 hu,jF,jF,abs_zero]
 · by_cases hx:x∈Ioo (b+y) b
   · rw[y2 hx,abs_mul,abs_mul,abs_neg,uW (f6.mpr hs),uO (yS.nonneg _),uV,one_div]
     calc
      yS ((x-a)/ -y)*(|deriv yS ((b-x)/ -y)| * (-y)⁻¹)
      ≤1*(K*(-y)⁻¹):=mul_le_mul (yS.le_one _)
        (yN (hK _) (bz hs.le)) (uN (yA _) (bz hs.le)) uZ
      _=K*(-y)⁻¹:=g7 _
   · have hv:(b-x)/(-y)∉Ioo (0:ℝ) 1:=by
      rintro⟨h1,h2⟩;exact hx ⟨by have r:=sub_lt_comm.mp ((uG hs).mp h2);rwa[g7,sub_neg_eq_add] at r,jS.mp (by simpa only[jF] using (uH hs).mp h1)⟩
     rw[y1 hx,et.1 hv,jF,gU,abs_zero]⟩
def rc:pL (∀{K:ℝ},0≤ K → (∀ s,|deriv yS s| ≤ K) → ∀(a b x:ℝ){y:ℝ},y<0 → |deriv (fun t:ℝ=>z2 a b x t) y| ≤(Ioo a (a-y)).indicator (fun _:ℝ=>K/(-y)) x+(Ioo (b+y) b).indicator (fun _:ℝ=>K/(-y)) x):=⟨fun {K} c hK a b x {y} hy=>by
 have hs:0 < -y:=neg_pos.mpr hy;rw[(nj.1 a b x hy).deriv];refine gF (abs_add_le _ _) (gX ?_ ?_)
 · by_cases hx:x∈Ioo a (a-y)
   · have hq: |(x-a)/(-y)^2| ≤(-y)⁻¹:=by
      rw[uW (div_pos (jS.mpr hx.1) (jD hs)),sq,div_mul_eq_div_div,jG hs,j8 hs.ne',div_le_one hs];exact sub_le_iff_le_add'.mpr hx.2.le
     rw[y2 hx,abs_mul,abs_mul,uO (yS.nonneg _),uV];calc
      |deriv yS ((x-a)/ -y)| * |(x-a)/(-y)^2| *yS ((b-x)/ -y)
      ≤ K*(-y)⁻¹*1:=mul_le_mul (mul_le_mul (hK _) hq (yA _) c)
        (yS.le_one _) (yS.nonneg _) (uN ((yA _).trans (hK 0)) (bz hs.le))
      _=K*(-y)⁻¹:=g8 _
   · have hu:(x-a)/(-y)∉Ioo (0:ℝ) 1:=by
      rintro⟨h1,h2⟩;exact hx ⟨jS.mp (by simpa only[jF] using (uH hs).mp h1),by have r:=cf ((uG hs).mp h2) a;rwa[g7,jR,add_comm] at r⟩
     rw[y1 hx,et.1 hu,jF,jF,abs_zero]
 · by_cases hx:x∈Ioo (b+y) b
   · have hq: |(b-x)/(-y)^2| ≤(-y)⁻¹:=by
      rw[uW (div_pos (jS.mpr hx.2) (jD hs)),sq,div_mul_eq_div_div,jG hs,j8 hs.ne',div_le_one hs,sub_le_comm,sub_neg_eq_add];exact hx.1.le
     rw[y2 hx,abs_mul,abs_mul,uO (yS.nonneg _),uV];calc
      yS ((x-a)/ -y)*(|deriv yS ((b-x)/ -y)| * |(b-x)/(-y)^2|)
      ≤1*(K*(-y)⁻¹):=mul_le_mul (yS.le_one _)
        (mul_le_mul (hK _) hq (yA _) c) (uN (yA _) (yA _)) uZ
      _=K*(-y)⁻¹:=g7 _
   · have hv:(b-x)/(-y)∉Ioo (0:ℝ) 1:=by
      rintro⟨h1,h2⟩;exact hx ⟨by have r:=sub_lt_comm.mp ((uG hs).mp h2);rwa[g7,sub_neg_eq_add] at r,jS.mp (by simpa only[jF] using (uH hs).mp h1)⟩
     rw[y1 hx,et.1 hv,jF,gU,abs_zero]⟩
lemma lu(c a b x:ℝ){y:ℝ}(hy:y<0):(zX c a b (zu x y)) 0=cn (y/c)*deriv (fun t:ℝ=>z2 a b t y) x:=by
 have d:DifferentiableAt ℝ (zT c a b) (zu x y):=(e8 c a b (p:=zu x y) hy).differentiableAt b8;have e:zX c a b (zu x y)=gV (zT c a b) (zu x y):=if_pos hy;have ht:=kT.1 a b x hy;rw[e,nc d,ht.deriv];exact((ht.const_mul (cn (y/c))).deriv)
def ls:pL (∀(c a b x:ℝ){y:ℝ},y<0 → (zX c a b (zu x y)) 1=(deriv cn (y/c)/c)*z2 a b x y+cn (y/c)*deriv (fun t:ℝ=>z2 a b x t) y):=⟨fun c a b x {y} hy=>by
 have d:DifferentiableAt ℝ (zT c a b) (zu x y):=(e8 c a b (p:=zu x y) hy).differentiableAt b8;have f:zX c a b (zu x y)=gV (zT c a b) (zu x y):=if_pos hy;have e:HasDerivAt (fun t:ℝ=>cn (t/c)) (deriv cn (y/c)/c) y:=by
  have h1:=(nH.differentiable b8 (y/c)).hasDerivAt.comp y
   ((hasDerivAt_id' y).div_const c)
  have h2:deriv cn (y/c)*(1/c)=deriv cn (y/c)/c:=by ring
  exact h2▸h1
 have ht:=nj.1 a b x hy;rw[f,nb d,ht.deriv];exact(e.mul ht).deriv⟩
lemma lv(a b x:ℝ){c y:ℝ}(hc:0< c)(hy:y≤ -c):zX c a b (zu x y)=0:=by
 have e:y<0:=uX hy (uB hc);have d:y/c≤ -1:=(jG hc).mpr (by simpa only[neg_one_mul] using hy);rw[kZ (zX c a b (zu x y)),lu c a b x e,ls.1 c a b x e,nJ d,rg d];simp
def lw:pL (∀(c a b:ℝ){x y:ℝ},x∉Ioo a b → zX c a b (zu x y)=0):=⟨fun c a b {x} {y} hx=>by
 by_cases hy:y<0
 · have hs:0 < -y:=neg_pos.mpr hy
   have d:x≤ a∨b≤ x:=by
    by_cases e:x≤ a
    · exact .inl e
    · exact .inr (vY fun m0=>hx ⟨jL e,m0⟩)
   have h:z2 a b x y=0:=d.elim kV kU;have k:deriv (fun t:ℝ=>z2 a b t y) x=0:=by
    rw[(kT.1 a b x hy).deriv];rcases d with e|m0
    · have f:(x-a)/(-y)≤0:=div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr e) hs.le
      have g:deriv yS ((x-a)/(-y))=0:=et.1 fun hm=>not_le_of_gt hm.1 f
      rw[yS.zero_of_nonpos f,g];ring
    · have f:(b-x)/(-y)≤0:=div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr m0) hs.le
      have g:deriv yS ((b-x)/(-y))=0:=et.1 fun hm=>not_le_of_gt hm.1 f
      rw[yS.zero_of_nonpos f,g];ring
   have j:deriv (fun t:ℝ=>z2 a b x t) y=0:=by
    have i:(fun t:ℝ=>z2 a b x t)=fun _:ℝ=>0:=funext fun _=>d.elim kV kU
    simp[i]
   rw[kZ (zX c a b (zu x y)),lu c a b x hy,ls.1 c a b x hy,h,k,j];simp
 · simp[zX,dr,hy]⟩
def nh:pL (∀{K:ℝ},0≤ K → (∀ s,|deriv yS s| ≤ K) → ∀{c:ℝ}(a b:ℝ),0< c → ∀(x:ℝ){y:ℝ},y<0 → ‖zX c a b (zu x y)‖ ≤(Ioo a b).indicator (fun _:ℝ=>2*K/c) x+(Ioo a (a-y)).indicator (fun _:ℝ=>2*K/(-y)) x+(Ioo (b+y) b).indicator (fun _:ℝ=>2*K/(-y)) x):=⟨fun {K} e hK {c} a b hc x {y} hy=>by
 by_cases hx:x∈Ioo a b
 · have h0: |(zX c a b (zu x y)) 0| ≤(Ioo a (a-y)).indicator (fun _:ℝ=>K/(-y)) x+(Ioo (b+y) b).indicator (fun _:ℝ=>K/(-y)) x:=by
    rw[lu c a b x hy,abs_mul,uO (lz _)];exact gF (jE (yA _) (lA _))
     (rd.1 e hK a b x hy)
   have h1: |(zX c a b (zu x y)) 1| ≤2*K/c+((Ioo a (a-y)).indicator (fun _:ℝ=>K/(-y)) x+(Ioo (b+y) b).indicator (fun _:ℝ=>K/(-y)) x):=by
    rw[ls.1 c a b x hy];refine gF (abs_add_le _ _) (gX ?_ ?_)
    · rw[abs_mul,abs_div,uW hc,uO (kW _ _ _ _)]
      exact gF (jW (div_nonneg (yA _) hc.le) (nk _ _ _ _))
       (yD (ra hK _) hc.le)
    · rw[abs_mul,uO (lz _)]
      exact gF (jE (yA _) (lA _))
       (rc.1 e hK a b x hy)
   have d:∀ s:Set ℝ,s.indicator (fun _:ℝ=>K/(-y)) x+s.indicator (fun _:ℝ=>K/(-y)) x=s.indicator (fun _:ℝ=>2*K/(-y)) x:=by
    intro s
    by_cases f:x∈s<;>simp[f,two_mul,add_div]
   rw[y2 hx,←d (Ioo a (a-y)),←d (Ioo (b+y) b)];linarith[nd (zX c a b (zu x y))]
 · rw[lw.1 c a b hx,norm_zero]
   have hs:0≤2*K/(-y):=div_nonneg (uN aV.le e) (neg_pos.mpr hy).le;refine uT (uT ?_ ?_) ?_
   · exact gP (fun _ _=>div_nonneg (uN aV.le e) hc.le) x
   · exact gP (fun _ _=>hs) x
   · exact gP (fun _ _=>hs) x⟩
lemma fj(y:ℝ):Continuous (fun x:ℝ=>zu x y):=(PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=>Fin.cases continuous_id (fun j=>Fin.cases yC (fun k=>Fin.elim0 k) j) i)
lemma fA(x:ℝ):Continuous (fun y:ℝ=>zu x y):=(PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=>Fin.cases yC (fun j=>Fin.cases continuous_id (fun k=>Fin.elim0 k) j) i)
def fe:pL (∀{c a b:ℝ},0< c → a< b → yJ (zT c a b) vV∧(∫ p,|zT c a b p|)≤ c*(b-a)):=⟨fun {c} {a} {b} hc j=>by
 have e:∀ x y:ℝ,‖zT c a b (zu x y)‖ ≤ if y∈Ioo (-c) 0 then (Ioo a b).indicator (fun _:ℝ=>(1:ℝ)) x else 0:=by
  intro x y;rw[Real.norm_of_nonneg (lr c a b _)]
  by_cases hy:y∈Ioo (-c) 0
  · rw[if_pos hy]
    by_cases hx:x∈Ioo a b
    · rw[y2 hx]
      exact nz c a b _
    · rw[y1 hx]
      by_cases g:x≤ a
      · exact k1 (dK g)
      · exact k1 (dJ (vY fun h=>hx ⟨jL g,h⟩))
  · rw[if_neg hy]
    by_cases f:y<0
    · exact k1 (eM hc (vY fun h=>hy ⟨h,f⟩))
    · exact k1 (es f)
 have d:∀ y:ℝ,AEStronglyMeasurable (fun x:ℝ=>zT c a b (zu x y)) vV:=by
  intro y
  by_cases hy:y<0
  · exact((eu c a b).continuousOn.comp_continuous
     (fj y) fun _=>hy).aestronglyMeasurable
  · have i:(fun x:ℝ=>zT c a b (zu x y))=fun _=>0:=funext fun _=>es hy
    rw[i];exact aestronglyMeasurable_const
 have h:=nn (r9 c a b)
  (dG (-c) 0 (b-a))
  (fun y=>(dG a b 1).mono' (d y)
   (vF fun x=>gF (e x y) (by
    split_ifs
    · exact le_refl _
    · exact gP (fun _ _=>uZ) x)))
  (fun y=>by
   by_cases hy:y∈Ioo (-c) 0
   · rw[y2 hy,←g8 (b-a),←ff j.le 1]
     refine integral_mono_of_nonneg (vF fun _=>yK _)
      (dG a b 1) (vF fun x=>?_)
     simpa only[if_pos hy] using e x y
   · rw[y1 hy]
     refine k1 (gB (vF fun x=>?_))
     have h0:=e x y;rw[if_neg hy] at h0;exact gD h0 (yK _))
 rw[ff (neg_nonpos.mpr hc.le) (b-a),zero_sub,neg_neg] at h;exact h⟩
def fd:pL (∀{K:ℝ},0≤ K → (∀ s,|deriv yS s| ≤ K) → ∀{c a b:ℝ},0< c → a< b → yJ (zX c a b) vV∧(∫ p,‖zX c a b p‖)≤2*K*(b-a)+4*K*c):=⟨fun {K} n hK {c} {a} {b} hc o=>by
 have d:∀ y:ℝ,AEStronglyMeasurable (fun x:ℝ=>zX c a b (zu x y)) vV:=by
  intro y
  by_cases hy:y<0
  · have g:Continuous (fun x:ℝ=>gV (zT c a b) (zu x y)):=(gl.1 dq (eu c a b)).comp_continuous
      (fj y) fun _=>hy
    exact(g.congr fun x=>by simp[zX,dr,hy]).aestronglyMeasurable
  · have j:(fun x:ℝ=>zX c a b (zu x y))=fun _=>0:=funext fun x=>by simp[zX,dr,hy]
    rw[j];exact aestronglyMeasurable_const
 have h:=nn (r8 c a b)
  (dG (-c) 0 ((b-a)*(2*K/c)+4*K))
  (fun y=>by
   by_cases hy:y∈Ioo (-c) 0
   · have i:yJ (fun x:ℝ=>
      (Ioo a b).indicator (fun _:ℝ=>2*K/c) x+(Ioo a (a-y)).indicator (fun _:ℝ=>2*K/(-y)) x+(Ioo (b+y) b).indicator (fun _:ℝ=>2*K/(-y)) x) vV:=((dG a b _).add (dG a (a-y) _)).add
       (dG (b+y) b _)
     exact i.mono' (d y)
      (vF fun x=>nh.1 n hK a b hc x hy.2)
   · have j:(fun x:ℝ=>zX c a b (zu x y))=fun _=>0:=by
      ext1 x
      by_cases e:y<0
      · exact lv a b x hc (vY fun h=>hy ⟨h,e⟩)
      · simp[zX,dr,e]
     rw[j];exact integrable_zero _ _ _)
  (fun y=>by
   by_cases hy:y∈Ioo (-c) 0
   · have hs:0 < -y:=neg_pos.mpr hy.2
     let f1:=(Ioo a b).indicator (fun _:ℝ=>2*K/c);let f2:=(Ioo a (a-y)).indicator (fun _:ℝ=>2*K/(-y));let f3:=(Ioo (b+y) b).indicator (fun _:ℝ=>2*K/(-y));have m:yJ f1 vV:=dG a b (2*K/c);have l:yJ f2 vV:=dG a (a-y) (2*K/(-y));have k:yJ f3 vV:=dG (b+y) b (2*K/(-y));have f:yJ (fun x=>f1 x+f2 x) vV:=m.add l;rw[y2 hy];calc
      (∫ x:ℝ,‖zX c a b (zu x y)‖)
      ≤∫ x:ℝ,(f1 x+f2 x+f3 x):=integral_mono_of_nonneg (vF fun _=>yK _)
         (f.add k)
         (vF fun x=>nh.1 n hK a b hc x hy.2)
      _=(b-a)*(2*K/c)+(-y)*(2*K/(-y))+(-y)*(2*K/(-y)):=by
       rw[vA f k,vA m l,ff o.le,ff (jU a y▸u8 (neg_nonneg.mpr hy.2.le)),ff (add_le_of_nonpos_right hy.2.le)];simp only[sub_sub_cancel_left,sub_add_cancel_left]
      _=(b-a)*(2*K/c)+4*K:=by
       rw[mul_div_cancel₀ _ (ne_of_gt hs)];ring
   · rw[y1 hy]
     refine k1 (gB (vF fun x=>?_))
     dsimp only
     by_cases e:y<0
     · rw[lv a b x hc (vY fun bb=>hy ⟨bb,e⟩)]
       exact norm_zero
     · simp[zX,dr,e])
 refine⟨h.1,gF h.2 (k1 ?_)⟩
 rw[ff (neg_nonpos.mpr hc.le),zero_sub,neg_neg,uV];linear_combination 2*K*(b-a)*j6 hc.ne'⟩
lemma ng{U:Set E2}
 (d:∀ t∈Icc (0:ℝ) 1,zu t 0∉U)
 {φ:E2→ℝ} (hφ:IT U φ):∃ δ:ℝ,0 < δ∧∀ x∈Icc (0:ℝ) 1,∀ y:ℝ,|y| < δ →φ (zu x y)=0∧fderiv ℝ φ (zu x y)=0:=by
 by_cases g:(tsupport φ).Nonempty
 · have c:ContinuousOn (fun t:ℝ=>Metric.infDist (zu t 0) (tsupport φ))
    (Icc (0:ℝ) 1):=((Metric.continuous_infDist_pt (tsupport φ)).comp (fj 0)).continuousOn
   obtain⟨bC,ht₀,hmin⟩:=uQ.exists_isMinOn
    (Set.nonempty_Icc.mpr uZ) c
   have e:zu bC 0∉tsupport φ:=fun hm=>d bC ht₀ (hφ.2.2 hm)
   have hδ:0< Metric.infDist (zu bC 0) (tsupport φ):=((uP φ).notMem_iff_infDist_pos g).mp e
   refine⟨Metric.infDist (zu bC 0) (tsupport φ),hδ,fun x hx y hy=>?_⟩
   have hd:dist (zu x 0) (zu x y)= |y| :=by
    have f:zu x 0-zu x y=(-y)•(single 2 (1:Fin 2) (1:ℝ):E2):=by
     ext i
     refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.elim0 k) j) i<;>simp[zu]
    rw[dist_eq_norm,f,jH];simp
   have l:dist (zu x 0) (zu x y)< Metric.infDist (zu x 0) (tsupport φ):=by
    rw[hd];exact uY hy (hmin hx)
   have a:zu x y∉tsupport φ:=fun hm=>not_le_of_gt l (Metric.infDist_le_dist_of_mem hm)
   have m:φ=ᶠ[nhds (zu x y)] 0:=by
    filter_upwards [(uP φ).isOpen_compl.mem_nhds a] with q hq
    exact uI hq
   exact⟨uI a,((hasFDerivAt_const (0:ℝ) (zu x y)).congr_of_eventuallyEq m).fderiv⟩
 · have b:∀ p,φ p=0:=fun p=>uI fun hm=>g ⟨p,hm⟩
   have f:φ=0:=funext b
   refine⟨1,vX,fun x _ y _=>?_⟩
   simp[f]
lemma nf{f:ℝ→ℝ}{a b:ℝ}(d:a≤ b)
 (c:∀ t:ℝ,t< a∨b< t→ f t=0):(∫ t:ℝ,f t)=∫ t in a..b,f t:=by
 rw[yIL d,←integral_Icc_eq_integral_Ioc];symm;refine uD fun t ht=>c t ?_
 by_cases ha:t< a
 · exact .inl ha
 · exact .inr (jL fun hb=>ht ⟨vY ha,hb⟩)
lemma eN{φ:E2→ℝ}(hφ:ContDiff ℝ ∞ φ)
 (i:Fin 2):Continuous (fun p=>fderiv ℝ φ p (single 2 i 1)):=(ContinuousLinearMap.apply ℝ ℝ (single 2 i 1)).continuous.comp
  (hφ.continuous_fderiv (by simp))
lemma kf{φ:E2→ℝ}
 {p:E2} (hp:p∉tsupport φ):fderiv ℝ φ p=0:=by
 refine((hasFDerivAt_const (0:ℝ) p).congr_of_eventuallyEq ?_).fderiv
 filter_upwards [(uP φ).isOpen_compl.mem_nhds hp] with q hq
 exact uI hq
lemma nx{U:Set E2}
 {φ:E2→ℝ} (hφ:IT U φ):∃ B:ℝ,0≤ B∧∀ p,|φ p| ≤ B∧∀ i:Fin 2,|fderiv ℝ φ p (single 2 i 1)| ≤ B:=by
 have a:∀ f:E2→ℝ,Continuous f→(∀ p,p∉tsupport φ→ f p=0)→∃ C:ℝ,0≤ C∧∀ p,|f p| ≤ C:=by
  intro f hf h0;obtain⟨C,hC⟩:=hφ.2.1.exists_bound_of_continuousOn hf.continuousOn
  refine⟨max C 0,uR _ _,fun p=>?_⟩
  by_cases hp:p∈tsupport φ
  · exact gF (hC p hp) (uF _ _)
  · rw[h0 p hp,abs_zero]
    exact uR _ _
 obtain⟨mq,fs,jt⟩:=a φ hφ.1.continuous fun _=>uI
 obtain⟨mo,_,js⟩:=a _ (eN hφ.1 0) fun p hp=>by
  simp[kf hp]
 obtain⟨mn,_,jr⟩:=a _ (eN hφ.1 1) fun p hp=>by
  simp[kf hp]
 refine⟨max mq (max mo mn),gF fs (uF _ _),fun p=>⟨gF (jt p) (uF _ _),fun i=>?_⟩⟩
 refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.elim0 k) j) i
 · exact gF (js p) (gF (uF _ _) (uR _ _))
 · exact gF (jr p) (gF (uR _ _) (uR _ _))
lemma r7{U:Set E2}
 (qa:∀ x,x 1<0→ x∈U)(qc:∀ t∈Icc (0:ℝ) 1,zu t 0∉U)
 {c a b:ℝ}(hc:0< c)(ha:0≤ a)(qj:a< b)(hb:b≤1)
 {φ:E2→ℝ} (hφ:IT U φ) (i:Fin 2):(∫ p in U,zT c a b p*fderiv ℝ φ p (single 2 i 1))= -(∫ p in U,(zX c a b p) i*φ p):=by
 obtain⟨K,fr,hK⟩:=k3.1
 have qp:0≤ K:=uZ.trans fr;obtain⟨B,_,hB⟩:=nx hφ;have f:=(fe.1 hc qj).1;have e:=(fd.1 qp hK hc qj).1;let g1:E2→ℝ:=fun p=>zT c a b p*fderiv ℝ φ p (single 2 i 1)
 let g2:E2→ℝ:=fun p=>(zX c a b p) i*φ p
 have n:yJ g1 vV:=by
  refine(f.norm.mul_const B).mono'
   (f.aestronglyMeasurable.mul (eN hφ.1 i).aestronglyMeasurable)
   (vF fun p=>?_)
  dsimp only[g1];rw[j9,abs_mul];exact yM ((hB p).2 i) (yA _)
 have m:yJ g2 vV:=by
  have l:AEStronglyMeasurable (fun p=>(zX c a b p) i) vV:=(bK i).continuous.comp_aestronglyMeasurable e.aestronglyMeasurable
  refine(e.norm.mul_const B).mono'
   (l.mul hφ.1.continuous.aestronglyMeasurable)
   (vF fun p=>?_)
  dsimp only[g2];rw[j9,abs_mul];exact mul_le_mul (kq _ i) (hB p).1 (yA _) (yK _)
 have d:yJ (fun p=>g1 p+g2 p) vV:=n.add m;rw[nm qa (fun p hp=>by
  rw[es hp,jF]),nm qa (fun p hp=>by simp[zX,hp])]
 suffices m2:(∫ p,(g1 p+g2 p))=0 by
  exact eq_neg_of_add_eq_zero_left ((vA n m).symm.trans m2)
 rw[k4 d]
 revert d m n g2 g1
 refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.elim0 k) j) i
 · intro g1 g2 _ _ _
   refine gB (vF fun y=>?_)
   by_cases hy:y<0
   · set F:ℝ→ℝ:=fun x=>zT c a b (zu x y)*φ (zu x y)
     set F':ℝ→ℝ:=fun x=>g1 (zu x y)+g2 (zu x y)
     have g:∀ x:ℝ,x< a∨b< x→ F' x=0:=by
      intro x hx
      have qd:x∉Ioo a b:=fun hm=>hx.elim (fun h=>not_lt.mpr hm.1.le h) (fun h=>not_lt.mpr hm.2.le h)
      have qh:zT c a b (zu x y)=0:=hx.elim (fun h=>dK h.le) (fun h=>dJ h.le);simp[F',g1,g2,qh,lw.1 c a b qd]
     have q:∀ x:ℝ,HasDerivAt F (F' x) x:=by
      intro x
      have qg:HasDerivAt (fun t=>zT c a b (zu t y))
       ((zX c a b (zu x y)) 0) x:=by
       have hd:=((e8 c a b (p:=zu x y) hy).differentiableAt b8).hasFDerivAt.comp_hasDerivAt x (k5 x y);have qe:fderiv ℝ (zT c a b) (zu x y) (single 2 0 1)=(zX c a b (zu x y)) 0:=by simp[zX,dr,hy,gV]
       exact qe▸hd
      have qf:HasDerivAt (fun t=>φ (zu t y))
       (fderiv ℝ φ (zu x y) (single 2 0 1)) x:=(hφ.1.differentiable b8 (zu x y)).hasFDerivAt.comp_hasDerivAt x
        (k5 x y)
      have hm:=qg.mul qf;dsimp only[F',g1,g2];rw[add_comm];exact hm
     have o:Continuous F':=by
      have s:Continuous (fun x=>zT c a b (zu x y)):=(eu c a b).continuousOn.comp_continuous (fj y) fun _=>hy
      have r:Continuous (fun x=>(zX c a b (zu x y)) 0):=by
       have h1:=((bK 0).continuous.comp_continuousOn
        (gl.1 dq (eu c a b))).comp_continuous
        (fj y) fun _=>hy
       exact h1.congr fun x=>by simp[bK,zX,dr,hy]
      exact(s.mul ((eN hφ.1 0).comp (fj y))).add
       (r.mul (hφ.1.continuous.comp (fj y)))
     change (∫ x:ℝ,F' x)=0
     rw[nf qj.le g,yID (fun x _=>q x)
       (o.intervalIntegrable a b)]
     simp[F,dK (p:=zu a y) (le_refl a),dJ (p:=zu b y) (le_refl b)]
   · refine gB (vF fun x=>?_)
     simp[g1,g2,es (p:=zu x y) hy,zX,dr,hy]
 · intro g1 g2 _ _ d
   rw[←k4 d,np d];obtain⟨δ,hδ,eA⟩:=ng qc hφ;refine gB (vF fun x=>?_)
   by_cases hx:x∈Ioo a b
   · have w:x∈Icc (0:ℝ) 1:=⟨gF ha hx.1.le,gF hx.2.le hb⟩
     set u:= -(δ/2);set L:=min (-c-1) (u-1);have qk:L≤ u:=(uU _ _).trans (jQ u uZ);have qb:u<0:=uB (half_pos hδ);set F:ℝ→ℝ:=fun y=>zT c a b (zu x y)*φ (zu x y);set F':ℝ→ℝ:=fun y=>g1 (zu x y)+g2 (zu x y)
     have g:∀ y:ℝ,y< L∨u< y→ F' y=0:=by
      intro y hy
      rcases hy with rV|rU
      · have ql:y≤ -c:=rV.le.trans ((g3 _ _).trans (jQ _ uZ))
        simp[F',g1,g2,eM hc (p:=zu x y) ql,lv a b x hc ql]
      · by_cases v:y<0
        · have qi: |y| < δ:=by
           rw[abs_of_neg v];exact(neg_lt.mp rU).trans (half_lt_self hδ)
          obtain⟨hp0,hfp0⟩:=eA x w y qi;simp[F',g1,g2,hp0,hfp0]
        · simp[F',g1,g2,es (p:=zu x y) v,zX,dr,v]
     have q:∀ y∈uIcc L u,HasDerivAt F (F' y) y:=by
      intro y hy;rw[Set.uIcc_of_le qk] at hy;have v:y<0:=uX hy.2 qb
      have qg:HasDerivAt (fun t=>zT c a b (zu x t))
       ((zX c a b (zu x y)) 1) y:=by
       have hd:=((e8 c a b (p:=zu x y) v).differentiableAt b8).hasFDerivAt.comp_hasDerivAt y (fu x y);have qe:fderiv ℝ (zT c a b) (zu x y) (single 2 1 1)=(zX c a b (zu x y)) 1:=by simp[zX,dr,v,gV]
       exact qe▸hd
      have qf:HasDerivAt (fun t=>φ (zu x t))
       (fderiv ℝ φ (zu x y) (single 2 1 1)) y:=(hφ.1.differentiable b8 (zu x y)).hasFDerivAt.comp_hasDerivAt y
        (fu x y)
      have hm:=qg.mul qf;dsimp only[F',g1,g2];rw[add_comm];exact hm
     have o:ContinuousOn F' (uIcc L u):=by
      rw[Set.uIcc_of_le qk];have z:MapsTo (fun y:ℝ=>zu x y) (Icc L u)
       {p:E2|p 1<0}:=fun y hy=>uX hy.2 qb
      have s:ContinuousOn (fun y=>zT c a b (zu x y)) (Icc L u):=(eu c a b).continuousOn.comp (fA x).continuousOn z;have r:ContinuousOn (fun y=>(zX c a b (zu x y)) 1) (Icc L u):=by
       have h1:=((bK 1).continuous.comp_continuousOn
        (gl.1 dq (eu c a b))).comp
        (fA x).continuousOn z
       exact h1.congr fun y hy=>by
        simp[bK,zX,dr,uX hy.2 qb]
      exact(s.mul ((eN hφ.1 1).comp
       (fA x)).continuousOn).add
       (r.mul (hφ.1.continuous.comp (fA x)).continuousOn)
     change (∫ y:ℝ,F' y)=0;rw[nf qk g,yID q o.intervalIntegrable]
     have qn:φ (zu x u)=0:=(eA x w u (by rw[abs_of_neg qb,neg_neg];exact half_lt_self hδ)).1;have qo:zT c a b (zu x L)=0:=eM hc (p:=zu x L) ((g3 _ _).trans (jQ _ uZ));simp[F,qn,qo]
   · refine gB (vF fun y=>?_)
     have qh:zT c a b (zu x y)=0:=by
      by_cases qm:x≤ a
      · exact dK qm
      · exact dJ (vY fun h=>hx ⟨jL qm,h⟩)
     simp[g1,g2,qh,lw.1 c a b hx]
def bg(s:{s:ℕ×Finset ℕ // zr s})
 (p:E2):ℝ:=∑ i∈s.val.2,zT 1 ((i:ℝ)/(2:ℝ)^s.val.1) (((i:ℝ)+1)/(2:ℝ)^s.val.1) p
def bL(s:{s:ℕ×Finset ℕ // zr s})
 (p:E2):E2:=∑ i∈s.val.2,zX 1 ((i:ℝ)/(2:ℝ)^s.val.1) (((i:ℝ)+1)/(2:ℝ)^s.val.1) p
lemma dF{k i:ℕ}(hi:i<2^k):0≤(i:ℝ)/(2:ℝ)^k∧(i:ℝ)/(2:ℝ)^k<((i:ℝ)+1)/(2:ℝ)^k∧((i:ℝ)+1)/(2:ℝ)^k≤1:=by
 have hp:(0:ℝ)<(2:ℝ)^k:=bP k;have a:(i:ℝ)+1≤(2:ℝ)^k:=by exact_mod_cast (show i+1≤2^k by omega)
 exact⟨div_nonneg (wN i) hp.le,gC (lt_add_one _) hp,(div_le_one hp).mpr a⟩
lemma kS(s:{s:ℕ×Finset ℕ // zr s}):yJ (bg s) vV:=yIF s.val.2 fun i hi=>(fe.1 vX (dF (s.property i hi)).2.1).1
lemma gh(s:{s:ℕ×Finset ℕ // zr s}):yJ (bL s) vV:=by
 obtain⟨K,fr,hK⟩:=k3.1
 exact yIF s.val.2 fun i hi=>(fd.1 (uZ.trans fr) hK vX
   (dF (s.property i hi)).2.1).1
def gg:pL (∀(U:Set E2),(∀ x,x 1<0→ x∈U) → (∀ t∈Icc (0:ℝ) 1,zu t 0∉U) → ∀(s:{s:ℕ×Finset ℕ // zr s}),MemLp (bg s) 1 (vV.restrict U)∧MemLp (bL s) 1 (vV.restrict U)∧∀(φ:E2→ℝ),IT U φ→∀ i:Fin 2,(∫ x in U,bg s x*fderiv ℝ φ x (single 2 i 1))= -(∫ x in U,(bL s x) i*φ x)):=⟨fun U c a s=>by
 refine⟨yL.mpr (kS s).restrict,yL.mpr (gh s).restrict,fun φ hφ idx=>?_⟩
 obtain⟨K,fr,hK⟩:=k3.1;obtain⟨B,_,hB⟩:=nx hφ
 have h1:∀ j∈s.val.2,yJ (fun x=>zT 1 ((j:ℝ)/(2:ℝ)^s.val.1) (((j:ℝ)+1)/(2:ℝ)^s.val.1) x*fderiv ℝ φ x (single 2 idx 1)) (vV.restrict U):=by
  intro j hj;have ha:=(fe.1 vX (dF (s.property j hj)).2.1).1
  refine((ha.norm.mul_const B).mono'
   (ha.aestronglyMeasurable.mul (eN hφ.1 idx).aestronglyMeasurable)
   (vF fun p=>?_)).restrict
  change |zT 1 _ _ p*fderiv ℝ φ p (single 2 idx 1)| ≤_;rw[abs_mul];exact yM ((hB p).2 idx) (yA _)
 have h2:∀ j∈s.val.2,yJ (fun x=>(zX 1 ((j:ℝ)/(2:ℝ)^s.val.1) (((j:ℝ)+1)/(2:ℝ)^s.val.1) x) idx*φ x) (vV.restrict U):=by
  intro j hj
  have hg:=(fd.1 (uZ.trans fr) hK vX
   (dF (s.property j hj)).2.1).1
  refine((hg.norm.mul_const B).mono'
   (((bK idx).continuous.comp_aestronglyMeasurable
    hg.aestronglyMeasurable).mul hφ.1.continuous.aestronglyMeasurable)
   (vF fun p=>?_)).restrict
  change |(zX 1 _ _ p) idx*φ p| ≤_;rw[abs_mul];exact mul_le_mul (kq _ idx) (hB p).1 (yA _) (yK _)
 have d:(fun x=>bg s x*fderiv ℝ φ x (single 2 idx 1))= fun x=>∑ j∈s.val.2,zT 1 ((j:ℝ)/(2:ℝ)^s.val.1) (((j:ℝ)+1)/(2:ℝ)^s.val.1) x*fderiv ℝ φ x (single 2 idx 1):=by
  ext x;simp[bg,sum_mul]
 have b:(fun x=>(bL s x) idx*φ x)= fun x=>∑ j∈s.val.2,(zX 1 ((j:ℝ)/(2:ℝ)^s.val.1)
    (((j:ℝ)+1)/(2:ℝ)^s.val.1) x) idx*φ x:=by
  ext x
  have e:(bL s x) idx=∑ j∈s.val.2,(zX 1 ((j:ℝ)/(2:ℝ)^s.val.1)
    (((j:ℝ)+1)/(2:ℝ)^s.val.1) x) idx:=map_sum (bK idx) _ s.val.2
  rw[e,sum_mul]
 rw[d,b,yIS s.val.2 h1,yIS s.val.2 h2,←ySN];refine vG rfl fun j hj=>?_
 obtain⟨ha,hab,hb⟩:=dF (s.property j hj);exact r7 c a vX ha hab hb hφ idx⟩
def ks:pL (∀(s:{s:ℕ×Finset ℕ // zr s}){m j:ℕ},s.val.1≤ m → j<2^m → ∀{x y:ℝ},-1/2≤ y → y<0 → (j:ℝ)/(2:ℝ)^m-y≤ x → x≤((j:ℝ)+1)/(2:ℝ)^m+y → bg s (zu x y)=if j∈bh s.val.1 m s.val.2 then 1 else 0):=⟨fun s {m} {j} u hj {x} {y} _ t qc qb=>by
 set k:=s.val.1;set d:=2^(m-k);have hd:0< d:=Nat.pow_pos (vK 1);set aP :=j/d;have n:d*aP≤ j:=Nat.mul_div_le j d;have l:j+1≤ d*(aP+1):=by
  have v:d*aP+j % d=j:=Nat.div_add_mod j d;have g:j % d+1≤ d:=mod_lt j hd;calc
   j+1=d*aP+(j % d+1):=by omega
   _≤ d*aP+d:=Nat.add_le_add_left g _
   _=d*(aP+1):=by ring
 have b:(2:ℝ)^m=(2:ℝ)^k*(d:ℝ):=by simp only[d,Nat.cast_pow,Nat.cast_ofNat,←pow_add,Nat.add_sub_of_le u]
 have f:(0:ℝ)<(2:ℝ)^k:=bP k;have r:(0:ℝ)<(2:ℝ)^m:=bP m;have z:(aP:ℝ)/(2:ℝ)^k≤(j:ℝ)/(2:ℝ)^m:=by
  rw[div_le_div_iff₀ f r,b];have e:(d:ℝ)*(aP:ℝ)≤(j:ℝ):=by exact_mod_cast n
  exact gF (k1 (by ring)) (yN e f.le)
 have w:((j:ℝ)+1)/(2:ℝ)^m≤((aP:ℝ)+1)/(2:ℝ)^k:=by
  rw[div_le_div_iff₀ r f,b];have e:(j:ℝ)+1≤(d:ℝ)*((aP:ℝ)+1):=by exact_mod_cast l
  exact gF (yN e f.le) (k1 (by ring))
 have a:∀ i:ℕ,i≠aP → zT 1 ((i:ℝ)/(2:ℝ)^k) (((i:ℝ)+1)/(2:ℝ)^k) (zu x y)=0:=by
  intro i hi
  rcases lt_or_gt_of_ne hi with bb|hgt
  · have q:(i:ℝ)+1≤(aP:ℝ):=by exact_mod_cast (show i+1≤ aP by omega)
    have o:((i:ℝ)+1)/(2:ℝ)^k≤ x:=(yD q f.le).trans ((z.trans (by{rw[jU];exact u8 (neg_nonneg.mpr t.le)})).trans qc);exact dJ o
  · have q:(aP:ℝ)+1≤(i:ℝ):=by exact_mod_cast (show aP+1≤ i by omega)
    have o:x≤(i:ℝ)/(2:ℝ)^k:=(qb.trans ((add_le_of_nonpos_right t.le).trans w)).trans (yD q f.le);exact dK o
 have c:j∈bh k m s.val.2↔ aP∈s.val.2:=by simp[bh,hj,aP,d]
 unfold bg
 by_cases hi₀:aP∈s.val.2
 · rw[if_pos (c.mpr hi₀),ySQ aP (fun i _ bm=>a i bm)
    (fun h=>absurd hi₀ h)]
   exact nA (p:=zu x y) t (by rwa[div_one]) ((u6 z y).trans qc) (qb.trans (bo w y))
 · rw[if_neg (fun hm=>hi₀ (c.mp hm))]
   exact vZ fun i hi=>a i fun heq=>hi₀ (heq▸hi)⟩
def nB:pL (∀(F:Finset ℕ)(w:ℕ→ℝ),(∀ i∈F,|w i| ≤1) → ∀(c:ℝ){r:ℝ},0< r → ∀(p:E2),|∑ i∈F,w i*zT c ((i:ℝ)*r) (((i:ℝ)+1)*r) p| ≤1):=⟨fun F _ hw _ {r} hr p=>by
 by_cases d:∃ i∈F,(i:ℝ)*r< p 0∧p 0<((i:ℝ)+1)*r
 · obtain⟨aP,hi₀,hl,hu⟩:=d
   rw[ySQ aP _ (fun h=>absurd hi₀ h),abs_mul,uO (lr _ _ _ _)]
   · exact mul_le_one₀ (hw aP hi₀) (lr _ _ _ _) (nz _ _ _ _)
   · intro i _ bm
     rcases lt_or_gt_of_ne bm with bb|hgt
     · have a:((i:ℝ)+1)*r≤(aP:ℝ)*r:=yN (by exact_mod_cast (show i+1≤ aP by omega)) hr.le
       rw[dJ (le_of_lt (uX a hl)),gU]
     · have a:((aP:ℝ)+1)*r≤(i:ℝ)*r:=yN (by exact_mod_cast (show aP+1≤ i by omega)) hr.le
       rw[dK (le_of_lt (uY hu a)),gU]
 · rw[vZ,abs_zero]
   · exact uZ
   · intro i hi
     by_cases b:p 0≤(i:ℝ)*r
     · rw[dK b,gU]
     · have e:((i:ℝ)+1)*r≤ p 0:=vY fun h=>d ⟨i,hi,jL b,h⟩
       rw[dJ e,gU]⟩
lemma pd(U:Set E2):IT U 0:=⟨uE,HasCompactSupport.zero,by simp⟩
def pc:pL (∀{U:Set E2}(w:∀ x,x 1<0→ x∈U)(o:∀ t∈Icc (0:ℝ) 1,zu t 0∉U)(s t:{s:ℕ×Finset ℕ // zr s}),zs s t≤ tD
  ⟨(bg s,bL s),gg.1 U w o s⟩
  ⟨(bg t,bL t),gg.1 U w o t⟩):=⟨fun {U} w o s t=>by
 refine le_csInf ⟨_,0,pd U,rfl⟩ ?_
 rintro r ⟨φ,hφ,rfl⟩
 have qh:0≤(eLpNorm (fun x=>bg s x-bg t x - φ x) 1
  (vV.restrict U)).toReal:=wR
 suffices hg_low:zs s t≤(eLpNorm
  (fun x=>bL s x-bL t x-gV φ x) 1
  (vV.restrict U)).toReal by linarith
 set g:E2→E2:=fun x=>bL s x-bL t x-gV φ x
 have qt:Continuous (gV φ):=(PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=>eN hφ.1 i)
 have qe:HasCompactSupport (gV φ):=by
  refine gS hφ.2.1 fun p hp=>?_
  by_contra bl
  exact hp (by ext idx;simp[gV,kf bl])
 have c:yJ g vV:=((gh s).sub (gh t)).sub
   (qt.integrable_of_hasCompactSupport qe)
 rw[kX c.restrict.aestronglyMeasurable];set H:Set E2:={p|p 1<0};have qc:(∫ p,H.indicator (fun q=>‖g q‖) p)≤∫ p in U,‖g p‖:=by
  rw[yII dq.measurableSet];exact g6 c.norm.integrableOn
   (vF fun _=>yK _)
   (vF fun p (hp:p 1<0)=>w p hp)
 have k:yJ (H.indicator (fun q=>‖g q‖)) vV:=c.norm.indicator dq.measurableSet;have a:yJ ((H.indicator (fun q=>‖g q‖))∘cJ) (vV.prod vV):=(eK.integrable_comp_emb cJ.measurableEmbedding).mpr k;have qf:∀ᵐ x:ℝ ∂vV,yJ (fun y:ℝ=>H.indicator (fun q=>‖g q‖) (zu x y)) vV:=a.prod_right_ae;obtain⟨δ₀,hδ₀,eA⟩:=ng o hφ;obtain⟨R,hR1,fq⟩:=hφ.2.1.isBounded.exists_pos_norm_le;set R':=max R 1+1;set m:=max s.val.1 t.val.1;set S':=bh s.val.1 m s.val.2;set T':=bh t.val.1 m t.val.2;set Δ:=symmDiff S' T';set h:ℝ:=1/(2:ℝ)^m;have hh:0< h:=f6.mpr (bP m);set E:Set ℝ:=⋃ j∈Δ,Ioo ((j:ℝ)*h) (((j:ℝ)+1)*h);have d:MeasurableSet E:=yMB Δ fun _ _=>jC
 have qu:∀ x∈E,yJ (fun y:ℝ=>H.indicator (fun q=>‖g q‖) (zu x y)) vV→1≤∫ y:ℝ,H.indicator (fun q=>‖g q‖) (zu x y):=by
  intro x hx hint_y;obtain⟨j,hjΔ,hxj⟩:=vU.mp hx
  have qk:j<2^m:=by rcases yMD.mp hjΔ with ⟨h1,_⟩|⟨h1,_⟩<;>exact eP h1
  have qi:x∈Icc (0:ℝ) 1:=by
   obtain⟨ha,_,hb⟩:=dF qk;simp only[h,one_div,←uV] at hxj;exact⟨gF ha hxj.1.le,gF hxj.2.le hb⟩
  set δ:=min (min (δ₀/2) (1/2)) (min (x-(j:ℝ)*h) (((j:ℝ)+1)*h-x));have hδ:0 < δ:=by
   refine lt_min (lt_min (half_pos hδ₀) cL) (lt_min ?_ ?_)
   · exact jS.mpr hxj.1
   · exact jS.mpr hxj.2
  have hδ_le_half:δ≤1/2:=gF (g3 _ _) (uU _ _);have hRδ: -R'≤ -δ:=by
   exact jT (hδ_le_half.trans ((by norm_num:(1:ℝ)/2≤1).trans ((uR R 1).trans (lt_add_one _).le)))
  set F:ℝ→ℝ:=fun y=>bg s (zu x y)-bg t (zu x y) - φ (zu x y)
  have qz:F (-R')=0:=by
   have l: -R'≤ -1:=by
    exact jT ((uR R 1).trans (lt_add_one _).le)
   have qn:bg s (zu x (-R'))=0:=vZ fun i _=>eM vX l
   have qm:bg t (zu x (-R'))=0:=vZ fun i _=>eM vX l
   have v:φ (zu x (-R'))=0:=by
    refine uI fun hm=>?_
    have h1:‖zu x (-R')‖≤ R:=fq _ hm;have h2: |-R'| ≤‖zu x (-R')‖:=kq (zu x (-R')) 1;have h3:R≤ max R 1:=uF _ _;have h4:0< R':=uY vX ((uR R 1).trans (lt_add_one _).le);rw[abs_neg,uW h4] at h2;exact(lt_add_one (max R 1)).not_ge ((h2.trans h1).trans h3)
   simp[F,qn,qm,v]
  have hFδ: |F (-δ)| =1:=by
   have qp:δ≤ x-(j:ℝ)*h:=gF (uU _ _) (g3 _ _);have qo:δ≤((j:ℝ)+1)*h-x:=gF (uU _ _) (uU _ _);have qy:δ≤δ₀/2:=gF (g3 _ _) (g3 _ _);have qs:(j:ℝ)/(2:ℝ)^m-(-δ)≤ x:=by
    rw[sub_neg_eq_add];exact le_sub_iff_add_le'.mp (by simpa only[h,mul_one_div] using qp)
   have qr:x≤((j:ℝ)+1)/(2:ℝ)^m+(-δ):=by
    rw[←jU];exact le_sub_comm.mp (by simpa only[h,mul_one_div] using qo)
   have d1:-(1:ℝ)/2≤ -δ:=by rw[neg_div];exact jT hδ_le_half
   have d2: -δ<0:=uB hδ;have qn:=ks.1 s (uF _ t.val.1) qk d1 d2 qs qr;have qm:=ks.1 t (uR s.val.1 _) qk d1 d2 qs qr;have v:φ (zu x (-δ))=0:=(eA x qi (-δ) (by rw[abs_neg,uW hδ];exact uX (gF (g3 _ _) (g3 _ _)) (half_lt_self hδ₀))).1;simp only[F,qn,qm,v,jJ];change |(if j∈S' then (1:ℝ) else 0)-(if j∈T' then 1 else 0)| =1;rcases yMD.mp hjΔ with ⟨h1,h2⟩|⟨h1,h2⟩<;>simp[h1,h2]
  have qq:∀ y∈uIcc (-R') (-δ),HasDerivAt F ((g (zu x y)) 1) y:=by
   intro y hy;rw[Set.uIcc_of_le hRδ] at hy
   have qa:y<0:=uX hy.2 (uB hδ);have f:∀ u:{s:ℕ×Finset ℕ // zr s},HasDerivAt (fun τ=>bg u (zu x τ)) ((bL u (zu x y)) 1) y:=by
    intro u
    have qw:(bL u (zu x y)) 1=∑ i∈u.val.2,(zX 1 ((i:ℝ)/(2:ℝ)^u.val.1) (((i:ℝ)+1)/(2:ℝ)^u.val.1)
      (zu x y)) 1:=map_sum (bK 1) _ u.val.2
    rw[qw];refine HasDerivAt.fun_sum fun i _=>?_
    have hd:=((e8 1 ((i:ℝ)/(2:ℝ)^u.val.1)
     (((i:ℝ)+1)/(2:ℝ)^u.val.1) (p:=zu x y) qa).differentiableAt b8).hasFDerivAt.comp_hasDerivAt y (fu x y)
    have qv:fderiv ℝ (zT 1 ((i:ℝ)/(2:ℝ)^u.val.1)
     (((i:ℝ)+1)/(2:ℝ)^u.val.1)) (zu x y) (single 2 1 1)=(zX 1 ((i:ℝ)/(2:ℝ)^u.val.1)
      (((i:ℝ)+1)/(2:ℝ)^u.val.1) (zu x y)) 1:=by
     simp[zX,dr,qa,gV]
    exact qv▸hd
   have qx:HasDerivAt (fun τ=>φ (zu x τ)) ((gV φ (zu x y)) 1) y:=(hφ.1.differentiable b8 (zu x y)).hasFDerivAt.comp_hasDerivAt y
     (fu x y)
   exact((f s).sub (f t)).sub qx
  have b:ContinuousOn (fun y=>(g (zu x y)) 1) (uIcc (-R') (-δ)):=by
   rw[Set.uIcc_of_le hRδ];have qj:MapsTo (fun y:ℝ=>zu x y) (Icc (-R') (-δ)) H:=fun y hy=>uX hy.2 (uB hδ)
   have n:∀ u:{s:ℕ×Finset ℕ // zr s},ContinuousOn (fun y=>bL u (zu x y)) (Icc (-R') (-δ)):=by
    intro u
    refine continuousOn_finsetSum u.val.2 fun i _=>?_
    refine((gl.1 dq
     (eu 1 ((i:ℝ)/(2:ℝ)^u.val.1)
      (((i:ℝ)+1)/(2:ℝ)^u.val.1))).comp
     (fA x).continuousOn qj).congr fun y hy=>?_
    have qa:y<0:=uX hy.2 (uB hδ);exact if_pos qa
   exact(bK 1).continuous.comp_continuousOn
    (((n s).sub (n t)).sub (qt.comp (fA x)).continuousOn)
  have ql:=yID qq b.intervalIntegrable;calc
   (1:ℝ)= |F (-δ)-F (-R')| :=by rw[qz,jJ,hFδ]
   _= |∫ y in (-R')..(-δ),(g (zu x y)) 1| :=by rw[ql]
   _≤∫ y in (-R')..(-δ),|(g (zu x y)) 1| :=yIA hRδ
   _=∫ y in Ioc (-R') (-δ),|(g (zu x y)) 1| :=yIL hRδ
   _≤∫ y in Ioc (-R') (-δ),H.indicator (fun q=>‖g q‖) (zu x y):=by
    refine yMO b.abs.intervalIntegrable.1 hint_y.integrableOn
     measurableSet_Ioc fun y hy=>?_
    have qa:zu x y∈H:=uX hy.2 (uB hδ);rw[y2 qa];exact kq (g (zu x y)) 1
   _≤∫ y:ℝ,H.indicator (fun q=>‖g q‖) (zu x y):=gA hint_y (vF fun y=>gP (fun _ _=>yK _) _)
 have e:vV E=(Δ.card:ℝ≥0∞)*ofReal h:=by
  have qd:(Δ:Set ℕ).PairwiseDisjoint
   (fun j:ℕ=>Ioo ((j:ℝ)*h) (((j:ℝ)+1)*h)):=by
   intro aw _ au _ bm
   refine vJ.mpr fun u hu1 hu2=>?_
   rcases lt_or_gt_of_ne bm with bb|hgt
   · have:((aw:ℝ)+1)*h≤(au:ℝ)*h:=yN (by exact_mod_cast (show aw+1≤ au by omega)) hh.le
     exact(uY hu1.2 this).not_gt hu2.1
   · have:((au:ℝ)+1)*h≤(aw:ℝ)*h:=yN (by exact_mod_cast (show au+1≤ aw by omega)) hh.le
     exact(uY hu2.2 this).not_gt hu1.1
  rw[measure_biUnion_finset qd (fun _ _=>jC)];have qb:∀ j:ℕ,vV (Ioo ((j:ℝ)*h) (((j:ℝ)+1)*h))=ofReal h:=by
   intro j
   rw[yVI,show ((j:ℝ)+1)*h-(j:ℝ)*h=h by ring]
  simp[qb]
 have z:yJ (E.indicator (fun _:ℝ=>(1:ℝ))) vV:=by
  refine(yIC (hs:=?_)).integrable_indicator d
  rw[e];exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ofReal_ne_top
 have qg:(∫ x:ℝ,E.indicator (fun _:ℝ=>(1:ℝ)) x)=zs s t:=by
  rw[yII d,ySX,Measure.real,e,yTU,yTN,gT hh.le,jK,g8];change (Δ.card:ℝ)*(1/(2:ℝ)^m)=(Δ.card:ℝ)/(2:ℝ)^m;ring
 rw[←qg];refine gF ?_ qc;rw[np k];refine wJ z a.integral_prod_left ?_
 filter_upwards [qf] with x hx_int
 by_cases hx:x∈E
 · rw[y2 hx]
   exact qu x hx hx_int
 · rw[y1 hx]
   exact integral_nonneg fun _=>gP (fun _ _=>yK _) _⟩
def bs(η y:ℝ):ℝ:=1-yS ((y+2*η)/η)
lemma lx(η:ℝ):ContDiff ℝ ∞ (bs η):=uE.sub (yS.contDiff.comp
  ((contDiff_id.add uE).div_const η))
lemma nD(η y:ℝ):0≤ bs η y:=jP.mpr (yS.le_one _)
lemma nE(η y:ℝ):bs η y≤1:=jQ 1 (yS.nonneg _)
lemma nG{η y:ℝ}(hη:0 < η)(hy:y≤ -2*η):bs η y=1:=by
 rw[bs,yS.zero_of_nonpos
  (div_nonpos_of_nonpos_of_nonneg (by rw[neg_mul] at hy;simpa only[neg_add_cancel] using bo hy (2*η)) hη.le),jJ]
lemma nF{η y:ℝ}(hη:0 < η)(hy: -η≤ y):bs η y=0:=by rw[bs,yS.one_of_one_le ((v0 hη).mpr (by rw[g7,two_mul,←g9];exact le_add_of_nonneg_of_le (neg_le_iff_add_nonneg.mp hy) le_rfl)),sub_self]
lemma mQ{η:ℝ}(y:ℝ):HasDerivAt (bs η) (-(deriv yS ((y+2*η)/η)/η)) y:=by
 have h1:=((hasDerivAt_id' y).add_const (2*η)).div_const η;have h2:=((ft ((y+2*η)/η)).comp y h1).const_sub 1;have a: -(deriv yS ((y+2*η)/η)*(1/η))= -(deriv yS ((y+2*η)/η)/η):=by ring
 exact a▸h2
lemma rf{η y:ℝ}(hη:0 < η)(hy:y∉Ioo (-2*η) (-η)):deriv (bs η) y=0:=by
 have a:(y+2*η)/η∉Ioo (0:ℝ) 1:=by
  rintro⟨h1,h2⟩;exact hy ⟨by rw[neg_mul];exact neg_lt_iff_pos_add.mpr (by simpa only[jF] using (uH hη).mp h1),lt_of_add_lt_add_right (a:=2*η) (by simpa only[g7,show -η+2*η=η by ring] using (uG hη).mp h2)⟩
 rw[(mQ y).deriv,et.1 a,zero_div,neg_zero]
lemma nC{K:ℝ}(hK:∀ s,|deriv yS s| ≤ K)
 {η:ℝ} (hη:0 < η) (y:ℝ): |deriv (bs η) y| ≤ K/η:=by
 rw[(mQ y).deriv,abs_neg,abs_div,uW hη];exact yD (hK _) hη.le
lemma rh{U:Set E2}
 (qx:∀ x,x 1<0→ x∈U){K:ℝ}
 (hK:∀ s,|deriv yS s| ≤ K)
 {u:E2→ℝ}{gu:E2→E2}
 {z:E2→ℝ}{gz:E2→E2}
 (qu:yJ u vV)(qi:yJ gu vV)
 (qt:yJ z vV)(qc:yJ gz vV)
 (qe:∀ p,¬ p 1<0→ u p-z p=0∧gu p-gz p=0)
 (qp:∀ p,u p-z p≠0→ p 0∈Icc (0:ℝ) 1∧-1≤ p 1)
 (o:∀ p,p 1<0→ ContDiffAt ℝ ∞ (fun q=>u q-z q) p∧gV (fun q=>u q-z q) p=gu p-gz p)
 (qy:∀ p,|u p-z p| ≤3){m:ℕ}{h η:ℝ}(qN:0≤ K)(hη:0 < η)
 (qk:∀ y∈Ioo (-2*η) 0,∀ x:ℝ,u (zu x y)-z (zu x y)≠0→ x∈⋃ j∈range (2^m+1),Icc ((j:ℝ)*h-2*η) ((j:ℝ)*h+2*η)):∃ φ:E2→ℝ,IT U φ ∧(eLpNorm (fun p=>u p - φ p) 1 (vV.restrict U)).toReal+(eLpNorm (fun p=>gu p-gV φ p) 1 (vV.restrict U)).toReal≤(∫ p,|z p|)+(∫ p,‖gz p‖)+(∫ p,{q:E2|-2*η < q 1}.indicator
    (fun q=>|u q-z q| +‖gu q-gz q‖) p)+12*K*((2:ℝ)^m+1)*η:=by
 set ψ:E2→ℝ:=fun p=>u p-z p;set gψ:E2→E2:=fun p=>gu p-gz p;have hint_ψ:yJ ψ vV:=qu.sub qt;have hint_gψ:yJ gψ vV:=qi.sub qc;let φ:E2→ℝ:=fun p=>bs η (p 1)*ψ p
 have hopen_η:IsOpen {q:E2|-η < q 1}:=g5 yC (bK 1).continuous;have hφ_ev_zero:∀ p:E2,¬ p 1<0→φ=ᶠ[nhds p] 0:=by
  intro p hp
  filter_upwards [hopen_η.mem_nhds (uY (uB hη) (not_lt.mp hp))] with q (hq: -η < q 1)
  simp[φ,nF hη hq.le]
 have qw:ContDiff ℝ ∞ φ:=by
  refine contDiff_iff_contDiffAt.mpr fun p=>?_
  by_cases hp:p 1<0
  · exact((lx η).contDiffAt.comp p
     (bK 1).contDiff.contDiffAt).mul (o p hp).1
  · exact(contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq (hφ_ev_zero p hp)
 let qC:Set E2:={p|p 0∈Icc (0:ℝ) 1∧p 1∈Icc (-1:ℝ) (-η)};have b:IsClosed qC:=(isClosed_Icc.preimage (bK 0).continuous).inter
   (isClosed_Icc.preimage (bK 1).continuous)
 have l:IsCompact qC:=by
  refine Metric.isCompact_of_isClosed_isBounded b
   (isBounded_iff_forall_norm_le.mpr ⟨2,fun p hp=>?_⟩)
  exact(nd p).trans (gr (abs_le.mpr ⟨(neg_nonpos.mpr uZ).trans hp.1.1,hp.1.2⟩) (abs_le.mpr ⟨hp.2.1,hp.2.2.trans ((uB hη).le.trans uZ)⟩) (by norm_num))
 have qa:tsupport φ⊆qC:=by
  refine g4 (fun p (hp:φ p≠0)=>?_) b
  have qD:=qp p (right_ne_zero_of_mul hp);have qn:p 1≤ -η :=vY fun hgt=>left_ne_zero_of_mul hp (nF hη hgt.le)
  exact⟨qD.1,qD.2,qn⟩
 have qb:IT U φ :=⟨qw,l.of_isClosed_subset (uP φ) qa,fun p hp=>qx p (uX (qa hp).2.2 (uB hη))⟩;let aW:E2:=single 2 (1:Fin 2) (1:ℝ);have hgrad_φ:∀ p:E2,gV φ p=bs η (p 1)•gψ p+(deriv (bs η) (p 1)*ψ p)•aW :=by
  intro p
  by_cases hp:p 1<0
  · obtain⟨hpc,hpg⟩:=o p hp
    have hdφ:DifferentiableAt ℝ φ (zu (p 0) (p 1)):=by rw[fg];exact qw.differentiable b8 p
    have hdψ:DifferentiableAt ℝ ψ (zu (p 0) (p 1)):=by rw[fg];exact hpc.differentiableAt b8
    have h0:(gV φ p) 0=bs η (p 1)*(gψ p) 0:=by
     conv_lhs=>rw[←fg p]
     rw[nc hdφ];have hd:=(hdψ.hasFDerivAt.comp_hasDerivAt (p 0)
      (k5 (p 0) (p 1))).const_mul (bs η (p 1))
     have qK:fderiv ℝ ψ (zu (p 0) (p 1)) (single 2 0 1)=(gψ p) 0:=by rw[fg];exact gW (fun v:E2=>v 0) hpg
     rw[qK] at hd;exact hd.deriv
    have h1:(gV φ p) 1=bs η (p 1)*(gψ p) 1+deriv (bs η) (p 1)*ψ p:=by
     conv_lhs=>rw[←fg p]
     rw[nb hdφ];have qM:HasDerivAt (bs η) (deriv (bs η) (p 1)) (p 1):=((lx η).differentiable b8 (p 1)).hasDerivAt;have qF:=hdψ.hasFDerivAt.comp_hasDerivAt (p 1) (fu (p 0) (p 1));have qJ:fderiv ℝ ψ (zu (p 0) (p 1)) (single 2 1 1)=(gψ p) 1:=by rw[fg];exact gW (fun v:E2=>v 1) hpg
     rw[qJ] at qF;have qf:HasDerivAt (fun t=>φ (zu (p 0) t))
      (deriv (bs η) (p 1)*ψ (zu (p 0) (p 1))+bs η (p 1)*(gψ p) 1) (p 1):=qM.mul qF
     rw[fg,add_comm] at qf;exact qf.deriv
    ext idx
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>Fin.elim0 k) j) idx
    · simp[h0,aW]
    · simp[h1,aW]
  · have qL:fderiv ℝ φ p=0:=((hasFDerivAt_const (0:ℝ) p).congr_of_eventuallyEq (hφ_ev_zero p hp)).fderiv
    obtain⟨h1,h2⟩:=qe p hp;ext idx;simp[gV,qL,ψ,gψ,h1,h2]
 set Sη:Set E2:={q|-2*η < q 1};have hm_Sη:MeasurableSet Sη :=(g5 yC (bK 1).continuous).measurableSet;have hint_φ:yJ φ vV:=qw.continuous.integrable_of_hasCompactSupport qb.2.1;have hcg_φ:Continuous (gV φ):=(PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=>eN qw i)
 have hint_gφ:yJ (gV φ) vV:=hcg_φ.integrable_of_hasCompactSupport
   (gS qb.2.1 fun p hp=>by
    by_contra bl
    exact hp (by ext idx;simp[gV,kf bl]))
 have f:yJ (fun p=>u p - φ p) vV:=qu.sub hint_φ;have d:yJ (fun p=>gu p-gV φ p) vV:=qi.sub hint_gφ;have a:yJ (fun p=>|deriv (bs η) (p 1)*ψ p|) vV:=by
  have qq:Continuous (fun p:E2=>deriv (bs η) (p 1)):=((lx η).continuous_deriv (by simp)).comp (bK 1).continuous
  refine(hint_ψ.norm.const_mul (K/η)).mono'
   (qq.aestronglyMeasurable.mul hint_ψ.aestronglyMeasurable).norm
   (vF fun p=>?_)
  dsimp only
  rw[Real.norm_of_nonneg (yA _),j9,abs_mul];exact yN (nC hK hη (p 1)) (yA _)
 have qv:(∫ p,|deriv (bs η) (p 1)*ψ p|)≤12*K*((2:ℝ)^m+1)*η:=by
  set W:Set ℝ:=⋃ j∈range (2^m+1),Icc ((j:ℝ)*h-2*η) ((j:ℝ)*h+2*η);have qr:MeasurableSet W:=yMB _ fun _ _=>measurableSet_Icc
  have w:vV W≤((2^m+1:ℕ):ℝ≥0∞)*ofReal (4*η):=by
   refine gF (measure_biUnion_finset_le _ _) ?_
   have qo:∀ j:ℕ,vV (Icc ((j:ℝ)*h-2*η) ((j:ℝ)*h+2*η))=ofReal (4*η):=fun j=>by
    rw[Real.volume_Icc,show (j:ℝ)*h+2*η - ((j:ℝ)*h-2*η)=4*η by ring]
   simp[qo]
  have qm:vV W≠⊤:=ne_of_lt (uX w
   (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ofReal_lt_top))
  have qd:(vV W).toReal≤((2:ℝ)^m+1)*(4*η):=by
   have h1:=yTM
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ofReal_ne_top) w
   rw[yTU,yTN,gT (uN cd.le hη.le)] at h1
   push_cast at h1
   exact h1
  have ql:yJ (W.indicator (fun _:ℝ=>3*K/η)) vV:=(yIC (hs:=qm)).integrable_indicator qr;have r:=(eK.integrable_comp_emb
   cJ.measurableEmbedding).mpr a
  rw[k4 a];calc
   (∫ y:ℝ,∫ x:ℝ,|deriv (bs η) y*ψ (zu x y)|)
   ≤∫ y:ℝ,(Ioo (-2*η) (-η)).indicator
     (fun _:ℝ=>12*K*((2:ℝ)^m+1)) y:=by
     refine integral_mono r.integral_prod_right
      (dG (-2*η) (-η) _) fun y=>?_
     by_cases hy:y∈Ioo (-2*η) (-η)
     · rw[y2 hy]
       have qG:y∈Ioo (-2*η) 0:=⟨hy.1,hy.2.trans (uB hη)⟩;calc
        (∫ x:ℝ,|deriv (bs η) y*ψ (zu x y)|)
        ≤∫ x:ℝ,W.indicator (fun _:ℝ=>3*K/η) x:=by
          refine integral_mono_of_nonneg
           (vF fun _=>yA _) ql
           (vF fun x=>?_)
          dsimp only
          by_cases qE:ψ (zu x y)=0
          · rw[qE,gU,abs_zero]
            exact gP (fun _ _=>div_nonneg (uN dw.le qN) hη.le) x
          · rw[y2 (qk y qG x qE),abs_mul]
            calc
             |deriv (bs η) y| * |ψ (zu x y)|
             ≤(K/η)*3:=mul_le_mul (nC hK hη y)
               (qy (zu x y)) (yA _) (div_nonneg qN hη.le)
             _=3*K/η:=by ring
        _=(vV W).toReal*(3*K/η):=by rw[yII qr,ySX,Measure.real,jK]
        _≤(((2:ℝ)^m+1)*(4*η))*(3*K/η):=yN qd (div_nonneg (uN dw.le qN) hη.le)
        _=12*K*((2:ℝ)^m+1):=by rw[uV];linear_combination 12*K*((2:ℝ)^m+1)*j6 hη.ne'
     · rw[y1 hy,rf hη hy]
       simp
   _=12*K*((2:ℝ)^m+1)*η:=by
    rw[ff (by rw[neg_mul,two_mul];exact jT (u9 hη.le))];ring
 have qB:(eLpNorm (fun p=>u p - φ p) 1 (vV.restrict U)).toReal≤(∫ p,|z p|)+∫ p,Sη.indicator (fun q=>|ψ q|) p:=by
  rw[kX f.restrict.aestronglyMeasurable];refine gF (gA f.norm
   (vF fun _=>yK _)) ?_
  have n:yJ (fun q=>|z q|) vV:=qt.norm;have qh:yJ (Sη.indicator (fun q=>|ψ q|)) vV:=hint_ψ.norm.indicator hm_Sη;rw[←vA n qh];refine integral_mono f.norm (n.add qh) fun p=>?_
  have qz:u p - φ p=z p+(1-bs η (p 1))*ψ p:=by simp only[φ,ψ];ring
  change |u p - φ p| ≤ |z p| +Sη.indicator (fun q=>|ψ q|) p;rw[qz]
  refine gF (abs_add_le _ _) (add_le_add_right ?_ _)
  by_cases hp:p∈Sη
  · rw[y2 hp,abs_mul,uO (jP.mpr (nE η (p 1)))]
    exact jE (yA _) (jQ 1 (nD η (p 1)))
  · rw[y1 hp,nG hη (vY hp),sub_self,jF,abs_zero]
 have qA:(eLpNorm (fun p=>gu p-gV φ p) 1 (vV.restrict U)).toReal≤(∫ p,‖gz p‖)+(∫ p,Sη.indicator (fun q=>‖gψ q‖) p)+∫ p,|deriv (bs η) (p 1)*ψ p| :=by
  rw[kX d.restrict.aestronglyMeasurable];refine gF (gA d.norm
   (vF fun _=>yK _)) ?_
  have qg:yJ (Sη.indicator (fun q=>‖gψ q‖)) vV:=hint_gψ.norm.indicator hm_Sη;have qj:yJ (fun p=>‖gz p‖+Sη.indicator (fun q=>‖gψ q‖) p) vV:=qc.norm.add qg;rw[←vA qc.norm qg,←vA qj a];refine integral_mono d.norm (qj.add a) fun p=>?_
  have qz:gu p-gV φ p=gz p+(1-bs η (p 1))•gψ p-(deriv (bs η) (p 1)*ψ p)•aW :=by
   rw[hgrad_φ p];ext i;simp only[gψ,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply,jK];ring
  change ‖gu p-gV φ p‖ ≤‖gz p‖+Sη.indicator (fun q=>‖gψ q‖) p+ |deriv (bs η) (p 1)*ψ p|
  rw[qz];refine gF (norm_sub_le _ _) (gX ?_ ?_)
  · refine gF (norm_add_le _ _) (add_le_add_right ?_ _)
    by_cases hp:p∈Sη
    · rw[y2 hp,jH,j9,uO (jP.mpr (nE η (p 1)))]
      exact jE (yK _) (jQ 1 (nD η (p 1)))
    · rw[y1 hp,nG hη (vY hp),sub_self,zero_smul,norm_zero]
  · simp[aW,jH]
 have qs:(∫ p,Sη.indicator (fun q=>|ψ q|) p)+(∫ p,Sη.indicator (fun q=>‖gψ q‖) p)=∫ p,Sη.indicator (fun q=>|ψ q| +‖gψ q‖) p:=by
  have qI:yJ (Sη.indicator (fun q=>|ψ q|)) vV:=hint_ψ.norm.indicator hm_Sη;have qH:yJ (Sη.indicator (fun q=>‖gψ q‖)) vV:=hint_gψ.norm.indicator hm_Sη;rw[←vA qI qH];refine wI (vF fun p=>?_)
  by_cases hp:p∈Sη<;>simp[hp]
 exact⟨φ,qb,by linarith⟩
def p9:pL (∀{U:Set E2}(qj:∀ x,x 1<0→ x∈U)(qn:∀ t∈Icc (0:ℝ) 1,zu t 0∉U){K:ℝ},1≤ K → (∀ s,|deriv yS s| ≤ K) → ∀(s t:{s:ℕ×Finset ℕ // zr s}),tD
  ⟨(bg s,bL s),gg.1 U qj qn s⟩
  ⟨(bg t,bL t),gg.1 U qj qn t⟩≤(1+6*K)*zs s t):=⟨fun {U} qj _ {K} q2 hK s t=>by
 have qp:0≤ K:=uZ.trans q2;set m:=max s.val.1 t.val.1;set S':=bh s.val.1 m s.val.2;set T':=bh t.val.1 m t.val.2;set Δ:=symmDiff S' T';set h:ℝ:=1/(2:ℝ)^m;have hh:0< h:=f6.mpr (bP m);have qV:h≤1:=jX (uA er) (bP m).le;have hD:zs s t=(Δ.card:ℝ)*h:=by
  change (Δ.card:ℝ)/(2:ℝ)^m=(Δ.card:ℝ)*(1/(2:ℝ)^m);ring
 let sgn:ℕ→ℝ:=fun j=>if j∈S' then 1 else -1
 have qi:∀ j:ℕ,|sgn j| =1:=fun j=>by dsimp only[sgn];split_ifs<;>norm_num
 let z:E2→ℝ:=fun p=>∑ j∈Δ,sgn j*zT h ((j:ℝ)*h) (((j:ℝ)+1)*h) p
 let gz:E2→E2:=fun p=>∑ j∈Δ,sgn j•zX h ((j:ℝ)*h) (((j:ℝ)+1)*h) p
 have d:∀ j:ℕ,(j:ℝ)*h<((j:ℝ)+1)*h:=fun j=>mul_lt_mul_of_pos_right (lt_add_one _) hh
 have g:yJ z vV:=yIF Δ fun j _=>(fe.1 hh (d j)).1.const_mul (sgn j)
 have e:yJ gz vV:=yIF Δ fun j _=>(fd.1 qp hK hh (d j)).1.smul (sgn j)
 have qm:(∫ p,|z p|)+(∫ p,‖gz p‖)≤(1+6*K)*zs s t:=by
  have q1:(∫ p,|z p|)≤(Δ.card:ℝ)*h:=by
   calc
    (∫ p,|z p|)
    ≤∫ p,∑ j∈Δ,|zT h ((j:ℝ)*h) (((j:ℝ)+1)*h) p| :=by
      refine integral_mono g.norm
       (yIF Δ fun j _=>(fe.1 hh (d j)).1.norm) fun p=>?_
      refine gF (vB _ _) (wS fun j _=>?_)
      rw[abs_mul,qi j,g7]
    _=∑ j∈Δ,∫ p,|zT h ((j:ℝ)*h) (((j:ℝ)+1)*h) p| :=yIS Δ fun j _=>(fe.1 hh (d j)).1.norm
    _≤∑ _j∈Δ,h:=wS fun j _=>gF (fe.1 hh (d j)).2 (by
      rw[show ((j:ℝ)+1)*h-(j:ℝ)*h=h by ring];exact jE hh.le qV)
    _=(Δ.card:ℝ)*h:=by rw[vW,jB]
  have qW:(∫ p,‖gz p‖)≤(Δ.card:ℝ)*(6*K*h):=by
   calc
    (∫ p,‖gz p‖)
    ≤∫ p,∑ j∈Δ,‖zX h ((j:ℝ)*h) (((j:ℝ)+1)*h) p‖:=by
      refine integral_mono e.norm
       (yIF Δ fun j _=>(fd.1 qp hK hh (d j)).1.norm) fun p=>?_
      refine gF (norm_sum_le _ _) (wS fun j _=>?_)
      rw[jH,j9,qi j,g7]
    _=∑ j∈Δ,∫ p,‖zX h ((j:ℝ)*h) (((j:ℝ)+1)*h) p‖ :=yIS Δ fun j _=>(fd.1 qp hK hh (d j)).1.norm
    _≤∑ _j∈Δ,(6*K*h):=wS fun j _=>gF (fd.1 qp hK hh (d j)).2 (k1 (by ring))
    _=(Δ.card:ℝ)*(6*K*h):=by rw[vW,jB]
  rw[hD];exact gF (gX q1 qW) (k1 (by dsimp only[h];ring))
 let u:E2→ℝ:=fun p=>bg s p-bg t p
 let gu:E2→E2:=fun p=>bL s p-bL t p
 have qo:yJ u vV:=(kS s).sub (kS t);have qc:yJ gu vV:=(gh s).sub (gh t);have k:∀ p:E2,¬ p 1<0→ u p-z p=0∧gu p-gz p=0:=by
  intro p hp;have qa:bg s p=0:=vZ fun _ _=>es hp;have v:bg t p=0:=vZ fun _ _=>es hp
  have qe:z p=0:=vZ fun _ _=>by rw[es hp,gU]
  have qw:bL s p=0:=vZ fun _ _=>by simp[zX,hp]
  have qd:bL t p=0:=vZ fun _ _=>by simp[zX,hp]
  have qk:gz p=0:=vZ fun _ _=>by simp[zX,hp]
  simp[u,gu,qa,v,qe,qw,qd,qk]
 have qb:∀ p:E2,u p-z p≠0→ p 0∈Icc (0:ℝ) 1∧-1≤ p 1:=by
  intro p hp
  have hΔ_lt:∀ j∈Δ,j<2^m:=fun j hj=>by
   rcases yMD.mp hj with ⟨h1,_⟩|⟨h1,_⟩<;>exact eP h1
  refine⟨⟨vY fun bb=>hp ?_,vY fun qd=>hp ?_⟩,vY fun bb=>hp ?_⟩
  · have qa:bg s p=0:=vZ fun i hi=>dK (gF bb.le (dF (s.property i hi)).1)
    have v:bg t p=0:=vZ fun i hi=>dK (gF bb.le (dF (t.property i hi)).1)
    have qe:z p=0:=vZ fun j _=>by
     rw[dK (bb.le.trans (uN (wN _) (one_div_nonneg.mpr (bP m).le))),gU]
    simp[u,qa,v,qe]
  · have qa:bg s p=0:=vZ fun i hi=>dJ (gF (dF (s.property i hi)).2.2 qd.le)
    have v:bg t p=0:=vZ fun i hi=>dJ (gF (dF (t.property i hi)).2.2 qd.le)
    have qe:z p=0:=vZ fun j hj=>by
     have qU:((j:ℝ)+1)*h≤1:=by simpa[h,uV] using (dF (hΔ_lt j hj)).2.2
     rw[dJ (gF qU qd.le),gU]
    simp[u,qa,v,qe]
  · have qa:bg s p=0:=vZ fun _ _=>eM vX bb.le
    have v:bg t p=0:=vZ fun _ _=>eM vX bb.le
    have qe:z p=0:=vZ fun _ _=>by
     rw[eM hh (bb.le.trans (jT (jX (uA er) (bP m).le))),gU]
    simp[u,qa,v,qe]
 have r:∀ p:E2,p 1<0→ ContDiffAt ℝ ∞ (fun q=>u q-z q) p∧gV (fun q=>u q-z q) p=gu p-gz p:=by
  intro p hp
  have qr:∀(c a b:ℝ),DifferentiableAt ℝ (zT c a b) p:=fun c a b=>(e8 c a b hp).differentiableAt b8
  have qF:ContDiffAt ℝ ∞ (bg s) p:=ContDiffAt.sum fun i _=>e8 1 _ _ hp
  have qE:ContDiffAt ℝ ∞ (bg t) p:=ContDiffAt.sum fun i _=>e8 1 _ _ hp
  have qP:ContDiffAt ℝ ∞ z p:=ContDiffAt.sum fun j _=>contDiffAt_const.mul (e8 h _ _ hp)
  refine⟨(qF.sub qE).sub qP,?_⟩
  have qz:fderiv ℝ (bg s) p=∑ i∈s.val.2,fderiv ℝ
   (zT 1 ((i:ℝ)/(2:ℝ)^s.val.1) (((i:ℝ)+1)/(2:ℝ)^s.val.1)) p:=fderiv_fun_sum fun i _=>qr 1 _ _
  have qy:fderiv ℝ (bg t) p=∑ i∈t.val.2,fderiv ℝ
   (zT 1 ((i:ℝ)/(2:ℝ)^t.val.1) (((i:ℝ)+1)/(2:ℝ)^t.val.1)) p:=fderiv_fun_sum fun i _=>qr 1 _ _
  have qx:fderiv ℝ z p=∑ j∈Δ,sgn j •
   fderiv ℝ (zT h ((j:ℝ)*h) (((j:ℝ)+1)*h)) p:=by
   have ql:z=fun q=>∑ j∈Δ,sgn j*zT h ((j:ℝ)*h) (((j:ℝ)+1)*h) q:=rfl;rw[ql,fderiv_fun_sum fun j _=>(qr h _ _).const_mul (sgn j)];exact vG rfl fun j _=>fderiv_const_mul (qr h _ _) (sgn j)
  have qX:fderiv ℝ (fun q=>u q-z q) p=fderiv ℝ (bg s) p-fderiv ℝ (bg t) p-fderiv ℝ z p:=by
   have h1:=fderiv_fun_sub (qF.differentiableAt b8) (qE.differentiableAt b8);have h2:=fderiv_fun_sub ((qF.sub qE).differentiableAt b8)
    (qP.differentiableAt b8)
   exact h2.trans (by rw[h1])
  ext idx
  have qw:(bL s p) idx=∑ i∈s.val.2,fderiv ℝ (zT 1 ((i:ℝ)/(2:ℝ)^s.val.1)
    (((i:ℝ)+1)/(2:ℝ)^s.val.1)) p (single 2 idx 1):=by
   rw[show (bL s p) idx=_ from map_sum (bK idx) _ s.val.2];exact vG rfl fun i _=>by simp[bK,zX,hp,gV]
  have qd:(bL t p) idx=∑ i∈t.val.2,fderiv ℝ (zT 1 ((i:ℝ)/(2:ℝ)^t.val.1)
    (((i:ℝ)+1)/(2:ℝ)^t.val.1)) p (single 2 idx 1):=by
   rw[show (bL t p) idx=_ from map_sum (bK idx) _ t.val.2];exact vG rfl fun i _=>by simp[bK,zX,hp,gV]
  have qk:(gz p) idx=∑ j∈Δ,sgn j*fderiv ℝ (zT h ((j:ℝ)*h) (((j:ℝ)+1)*h)) p (single 2 idx 1):=by
   rw[show (gz p) idx=_ from map_sum (bK idx) _ Δ];exact vG rfl fun j _=>by simp[bK,zX,hp,gV]
  simp[gV,qX,qz,qy,qx,gu,qw,qd,qk]
 have qu:∀ p:E2,|u p-z p| ≤3:=by
  intro p
  have qO:∀ w:{s:ℕ×Finset ℕ // zr s},|bg w p| ≤1:=fun w=>by
   have hr:(0:ℝ)<1/(2:ℝ)^w.val.1:=f6.mpr (bP _);simpa[bg,uV] using
    nB.1 w.val.2 (fun _=>1) (fun _ _=>abs_one.le) 1 hr p
  have q0: |z p| ≤1:=nB.1 Δ sgn (fun j _=>(qi j).le) h hh p
  exact(uS (u p) 0 (z p)).trans (by simpa only[jJ,zero_sub,abs_neg] using gr ((uS (bg s p) 0 (bg t p)).trans (by simpa only[jJ,zero_sub,abs_neg] using gX (qO s) (qO t))) q0 (by norm_num))
 have qg:∀ η:ℝ,0 < η→4*η < h→∀ y∈Ioo (-2*η) 0,∀ x:ℝ,u (zu x y)-z (zu x y)≠0→ x∈⋃ j∈range (2^m+1),Icc ((j:ℝ)*h-2*η) ((j:ℝ)*h+2*η):=by
  intro η hη h4 y hy x bm;have qf:x∈Icc (0:ℝ) 1:=(qb (zu x y) bm).1
  by_cases qK:x=1
  · refine vU.mpr ⟨2^m,fR.mpr (Nat.lt_succ_self _),?_⟩
    rw[qK,show ((2^m:ℕ):ℝ)*h=1 by dsimp only[h];rw[Nat.cast_pow,Nat.cast_ofNat,mul_one_div_cancel (bP m).ne']]
    exact⟨jQ 1 (uN aV.le hη.le),u8 (uN aV.le hη.le)⟩
  have qs:x<1:=lt_of_le_of_ne qf.2 qK;have qq:(0:ℝ)<(2:ℝ)^m:=bP m;set j:=Nat.floor (x*(2:ℝ)^m);have qM:j<2^m:=by
   rw[Nat.floor_lt (uN qf.1 qq.le),Nat.cast_pow,Nat.cast_ofNat];exact mul_lt_of_lt_one_left qq qs
  have qN:(j:ℝ)*h≤ x:=by
   simpa[h,uV] using
    (jG qq).mpr (Nat.floor_le (uN qf.1 qq.le))
  have qJ:x<((j:ℝ)+1)*h:=by simpa[h,uV] using (uH qq).mpr (Nat.lt_floor_add_one _)
  by_cases hl:x≤(j:ℝ)*h+2*η
  · exact vU.mpr ⟨j,fR.mpr (by omega),(jQ _ (uN aV.le hη.le)).trans qN,hl⟩
  by_cases hr:((j:ℝ)+1)*h-2*η≤ x
  · exact vU.mpr ⟨j+1,fR.mpr (by omega),by push_cast;exact hr,by push_cast;exact qJ.le.trans (u8 (uN aV.le hη.le))⟩
  exfalso
  refine bm ?_
  have ny: -y≤2*η:=neg_le.mp (by simpa only[neg_mul] using hy.1.le);have e2h:2*η≤(1/2)*h:=by{have r:=yM h4.le cL.le;rwa[show (1/2:ℝ)*(4*η)=2*η by ring] at r}
  have yh0:(-1/2:ℝ)*h≤ y:=gF (by rw[neg_div,neg_mul];exact jT e2h) (neg_le.mp ny);have yh:(-1:ℝ)/2≤ y/h:=(v0 hh).mpr yh0;have y1:(-1:ℝ)/2≤ y:=gF (by rw[neg_div,neg_mul];exact jT (jW (by norm_num) (jX (uA er) qq.le))) yh0;have qI0:(j:ℝ)*h-y≤ x:=gF (by rw[jU];exact bB ny _) (not_le.mp hl).le;have qH0:x≤((j:ℝ)+1)*h+y:=(not_le.mp hr).le.trans (by rw[jU];exact bB (neg_le.mp ny) _);have qI:(j:ℝ)/(2:ℝ)^m-y≤ x:=by simpa only[h,mul_one_div] using qI0
  have qH:x≤((j:ℝ)+1)/(2:ℝ)^m+y:=by simpa only[h,mul_one_div] using qH0
  have qa:=ks.1 s (uF _ t.val.1) qM y1 hy.2 qI qH;have v:=ks.1 t (uR s.val.1 _) qM y1 hy.2 qI qH;have l:∀ i:ℕ,i≠j→ zT h ((i:ℝ)*h) (((i:ℝ)+1)*h) (zu x y)=0:=fun i hi=>(lt_or_gt_of_ne hi).elim (fun bb=>dJ (p:=zu x y) ((yN (by exact_mod_cast bb:((i:ℝ)+1)≤ j) hh.le).trans qN)) (fun qd=>dK (p:=zu x y) (qJ.le.trans (yN (by exact_mod_cast qd:((j:ℝ)+1)≤ i) hh.le)))
  have qG:zT h ((j:ℝ)*h) (((j:ℝ)+1)*h) (zu x y)=1:=nA (p:=zu x y) hy.2 yh qI0 qH0;have qQ:z (zu x y)=(if j∈S' then (1:ℝ) else 0)-(if j∈T' then 1 else 0):=by
   by_cases hjΔ:j∈Δ
   · have qh:z (zu x y)=sgn j:=by
      dsimp only[z];rw[ySQ j (fun i _ hne'=>by rw[l i hne',gU])
       (fun hc=>absurd hjΔ hc),qG,g8]
     rw[qh];rcases yMD.mp hjΔ with ⟨h1,h2⟩|⟨h1,h2⟩<;>simp[sgn,h1,h2]
   · have qh:z (zu x y)=0:=vZ fun i hi=>by
      rw[l i (fun he=>hjΔ (he▸hi)),gU]
     rw[qh]
     by_cases h1:j∈S'<;>by_cases h2:j∈T'
     · simp[h1,h2]
     · exact absurd (yMD.mpr (.inl ⟨h1,h2⟩)) hjΔ
     · exact absurd (yMD.mpr (.inr ⟨h2,h1⟩)) hjΔ
     · simp[h1,h2]
  dsimp only[u];rw[qa,v,qQ]
  change (if j∈S' then (1:ℝ) else 0)-(if j∈T' then 1 else 0) -
   ((if j∈S' then 1 else 0)-(if j∈T' then 1 else 0))=0
  ring
 refine le_of_forall_pos_le_add fun ε hε=>?_
 let ηseq:ℕ→ℝ:=fun n=>1/((n:ℝ)+1)
 have hη_tend:Tendsto ηseq atTop (nhds 0):=tendsto_one_div_add_atTop_nhds_zero_nat;have o:yJ (fun q=>|u q-z q| +‖gu q-gz q‖) vV:=(qo.sub g).norm.add (qc.sub e).norm;let Fseq:ℕ→E2→ℝ:=fun n p=>{q:E2|-2*ηseq n< q 1}.indicator
   (fun q=>|u q-z q| +‖gu q-gz q‖) p
 have qD:Tendsto (fun n=>∫ p,Fseq n p) atTop (nhds 0):=by
  have qS:∀ n:ℕ,AEStronglyMeasurable (Fseq n) vV:=fun n=>o.aestronglyMeasurable.indicator
    (g5 yC (bK 1).continuous).measurableSet
  have qZ:∀ n:ℕ,∀ᵐ p ∂vV,‖Fseq n p‖≤ |u p-z p| +‖gu p-gz p‖ :=fun _=>vF fun p=>by
    dsimp only[Fseq];rw[Real.norm_of_nonneg (gP (fun _ _=>uT (yA _) (yK _)) p)];exact Set.indicator_le_self' (fun _ _=>uT (yA _) (yK _)) p
  have qT:∀ᵐ p ∂vV,Tendsto (fun n=>Fseq n p) atTop (nhds (0:ℝ)):=by
   refine vF fun p=>?_
   by_cases hp:p 1<0
   · refine jM.congr' ?_
     have qY:=(hη_tend.const_mul (-2)).eventually (Ioi_mem_nhds (by simpa using hp))
     filter_upwards [qY] with n (hn:p 1 < -2*ηseq n)
     have qt:p∉{q:E2|-2*ηseq n< q 1}:=not_lt.mpr hn.le
     exact(y1 qt _).symm
   · obtain⟨h1,h2⟩:=k p hp
     have h0:∀ n:ℕ,Fseq n p=0:=fun n=>by{simp[Fseq,indicator,h1,h2]};simp_rw[h0];exact jM
  simpa only[integral_zero] using
   yDC (F:=Fseq) (f:=fun _=>(0:ℝ))
    (fun q=>|u q-z q| +‖gu q-gz q‖) qS o qZ qT
 have qC:∀ᶠ n:ℕ in atTop,4*ηseq n< h:=(hη_tend.const_mul 4).eventually (Iio_mem_nhds (by simpa using hh));have qB:∀ᶠ n:ℕ in atTop,(∫ p,Fseq n p) < ε/2:=qD.eventually (Iio_mem_nhds (half_pos hε));have qA:∀ᶠ n:ℕ in atTop,12*K*((2:ℝ)^m+1)*ηseq n < ε/2:=(hη_tend.const_mul (12*K*((2:ℝ)^m+1))).eventually
   (Iio_mem_nhds (by simpa using half_pos hε))
 obtain⟨n,hn1,hn2,hn3⟩:=(qC.and (qB.and qA)).exists
 have hηn:0 < ηseq n:=f6.mpr ds;obtain⟨φ,hφ,qL⟩:=rh qj hK qo qc g e
  k qb r qu qp hηn (qg (ηseq n) hηn hn1)
 have qv:(eLpNorm (fun p=>u p - φ p) 1 (vV.restrict U)).toReal+(eLpNorm (fun p=>gu p-gV φ p) 1 (vV.restrict U)).toReal≤(1+6*K)*zs s t+ε:=by
  change (∫ p,Fseq n p) < ε/2 at hn2;linarith
 refine gF (csInf_le ⟨0,?_⟩ ⟨φ,hφ,rfl⟩) qv
 rintro _ ⟨_,_,rfl⟩
 exact uT wR wR⟩
def zU:pL (∀(U:Set E2),IsOpen U → (∀ x:E2,x 1<0→ x∈U) → (∀ t:ℝ,t∈Icc (0:ℝ) 1→ zu t 0∉U) → ∃(W:{s:ℕ×Finset ℕ // zr s}→ SR U 1) (dp:ℝ),1≤ dp ∧∀ s t,zs s t≤ tD (W s) (W t)∧tD (W s) (W t)≤ dp*zs s t):=⟨fun U hU b a=>by
 have _:=hU.measurableSet;obtain⟨K,fr,hK⟩:=k3.1
 refine⟨fun s=>⟨(bg s,bL s),gg.1 U b a s⟩,1+6*K,by linarith,fun s t=>⟨pc.1 b a s t,p9.1 b a fr hK s t⟩⟩⟩
section
variable
 (b:ℕ→ Finset (ℤ×ℤ))
 (d:(k:ℕ)→ℤ×ℤ→Fin (4*7^(k-1)))
 (v:ℕ→ℤ×ℤ→ List (ℤ×ℤ))
 (qg:ℕ)(o:ℝ)
 (hF0:b 0=∅)
 (qc:∀ k p,p∈b k→1≤ k∧closure (zb k p.1 p.2)⊆za∧closure (ze k p.1 p.2)⊆za∧zb k p.1 p.2⊆zF k)
 (ql:∀ x∈za,∃ k,∃ p∈b k,x∈zb k p.1 p.2)
 (qk:∀ az aA al aQ,aA∈b az→ aQ∈b al →(zb az aA.1 aA.2∩zb al aQ.1 aQ.2).Nonempty→ az≤ al+1∧al≤ az+1)
 (qD:∀ k (x:E2),(∑ p∈b k,(zb k p.1 p.2).indicator (fun _=>(1:ℝ)) x)≤4)
 (qK:∀ k,1≤ k→∀ idx:Fin (4*7^(k-1)),((b k).filter (fun p=>d k p=idx)).card≤ qg)
 (qu:∀ k p,p∈b k→(v k p).head?=some p∧(v k p).getLast?=some (zi (k-1) (d k p))∧(v k p).length≤12∧zv (v k p)∧∀ q∈v k p,closure (ze k q.1 q.2)⊆za∧(q.1-p.1).natAbs≤15∧(q.2-p.2).natAbs≤15∧ze k q.1 q.2⊆zF k)
 (br:1≤ o)
 (u E:SR za 1)
 (fE:Summable (fun g:ℕ=>((5:ℝ)^g)⁻¹*∑ idx:Fin (4*7^g),|zl u g idx-zE u g idx|))
 (qa:ℕ→ℝ)(qY:Summable qa)
 (qq:∀ g:ℕ,(∑ a6∈b (g+1),∑ k∈y3 g (g+2),∑ p∈b k,(vV (zb (g+1) a6.1 a6.2∩zb k p.1 p.2)).toReal*(|zl u (k-1) (d k p)-zl u g (d (g+1) a6)| *(o*(5:ℝ)^k)))≤ qa g)
 (c:ℕ→ℤ×ℤ→E2→ℝ)
 (m:∀ k p,p∈b k→ IT za (c k p))
 (w:∀ k p,p∈b k→∀ x∈za,0≤ c k p x∧c k p x≤1)
 (l:∀ k p x,x∉zb k p.1 p.2→ c k p x=0)
 (qm:∀ k p,p∈b k→∀ x∈za,‖gV (c k p) x‖≤ o*(5:ℝ)^k)
 (z:∀ a7 a6,a6∈b a7→∀ y∈zb a7 a6.1 a6.2,(∑ k∈y3 (a7 - 1) (a7+1),∑ p∈b k,c k p y)=1)
 (qb:E2→ℝ)
 (qU:E.val.1=qb)
 (qH:∀ a7 a6,a6∈b a7→∀ y∈zb a7 a6.1 a6.2,qb y=∑ k∈y3 (a7 - 1) (a7+1),∑ p∈b k,zl u (k-1) (d k p)*c k p y)
include qc qu c w l z qU qH in
lemma ma (qe:yI (fun x=>|u.val.1 x-E.val.1 x|) za vV) (g:ℕ):∀ a6∈b (g+1),(5:ℝ)^(g+1)*(∫ x in zb (g+1) a6.1 a6.2,|u.val.1 x-qb x|)≤8*(∫ x in zb (g+1) a6.1 a6.2,‖u.val.2 x‖)+9*(∑ q∈(v (g+1) a6).toFinset,∫ x in ze (g+1) q.1 q.2,‖u.val.2 x‖)+(9/4:ℝ)*((5:ℝ)^(g+1))⁻¹ * |zE u g (d (g+1) a6)-zl u (g+1-1) (d (g+1) a6)| +5*(∑ k∈y3 g (g+2),∑ p∈b k,(vV (zb (g+1) a6.1 a6.2∩zb k p.1 p.2)).toReal*(|zl u (k-1) (d k p)-zl u (g+1-1) (d (g+1) a6)| * (5:ℝ)^k)):=by
 let e:ℕ→ℤ×ℤ→ℝ:=fun k p=>zl u (k-1) (d k p)
 intro a6 hp₀
 have h5:(0:ℝ)<(5:ℝ)^(g+1):=ao (g+1);have hpt:∀ x∈zb (g+1) a6.1 a6.2,|u.val.1 x-qb x| ≤ |u.val.1 x-zm (g+1) a6.1 a6.2 u.val.1| +(|zm (g+1) a6.1 a6.2 u.val.1-zE u g (d (g+1) a6)| + |zE u g (d (g+1) a6)-e (g+1) a6|)+∑ k∈y3 g (g+2),∑ p∈b k,(zb k p.1 p.2).indicator (fun _=>|e k p-e (g+1) a6|) x:=by
  intro x hxf;have hxS:x∈za:=yB.trans (qc (g+1) a6 hp₀).2.1 hxf
  have q7: |e (g+1) a6 - qb x| ≤∑ k∈y3 g (g+2),∑ p∈b k,(zb k p.1 p.2).indicator (fun _=>|e k p-e (g+1) a6|) x:=by
   have he:=qH (g+1) a6 hp₀ x hxf;have h1:=z (g+1) a6 hp₀ x hxf;simp only[Nat.add_sub_cancel] at he h1;have lR:e (g+1) a6 - qb x=∑ k∈y3 g (g+2),∑ p∈b k,(e (g+1) a6 - e k p)*c k p x:=by
    have qL:(∑ k∈y3 g (g+2),∑ p∈b k,e (g+1) a6*c k p x)=e (g+1) a6 :=by simp_rw[←mul_sum];rw[h1,g8]
    simp_rw[sub_mul,ySD];rw[qL,he]
   rw[lR]
   refine((vB _ _).trans
    (wS fun k _=>vB _ _)).trans
    (wS fun k _=>wS fun p hp=>?_)
   by_cases hm:x∈zb k p.1 p.2
   · rw[y2 hm,abs_mul,abs_sub_comm,uO (w k p hp x hxS).1]
     exact jW (yA _) (w k p hp x hxS).2
   · rw[y1 hm,l k p x hm,gU,abs_zero]
  have t1:=uS (u.val.1 x) (zm (g+1) a6.1 a6.2 u.val.1) (qb x);have t2:=uS (zm (g+1) a6.1 a6.2 u.val.1)
   (zE u g (d (g+1) a6)) (qb x)
  have t3:=uS (zE u g (d (g+1) a6)) (e (g+1) a6) (qb x);linarith
 have qs:zb (g+1) a6.1 a6.2⊆za:=yB.trans (qc (g+1) a6 hp₀).2.1;have qQ:vV (zb (g+1) a6.1 a6.2) < ⊤:=uX (measure_mono qs) fX;have hi1:yI (fun x=>|u.val.1 x-zm (g+1) a6.1 a6.2 u.val.1|)
  (zb (g+1) a6.1 a6.2) vV:=((IntegrableOn.mono_set (yL.mp u.property.1) qs).sub
   (yIC (hs:=qQ.ne))).norm
 have hi2:yI (fun _:E2=>
  |zm (g+1) a6.1 a6.2 u.val.1-zE u g (d (g+1) a6)| + |zE u g (d (g+1) a6)-e (g+1) a6|)
  (zb (g+1) a6.1 a6.2) vV:=yIC (hs:=qQ.ne)
 have hi3:yI (fun x=>∑ k∈y3 g (g+2),∑ p∈b k,(zb k p.1 p.2).indicator (fun _=>|e k p-e (g+1) a6|) x)
  (zb (g+1) a6.1 a6.2) vV:=yIF _ fun k _=>yIF _ fun p _=>(yIC (hs:=qQ.ne)).indicator (bG _ _ _).measurableSet
 have qR:yI (fun x=>|u.val.1 x-qb x|)
  (zb (g+1) a6.1 a6.2) vV:=by
  rw[←qU];exact qe.mono_set qs
 have qO:(∫ x in zb (g+1) a6.1 a6.2,|u.val.1 x-qb x|)≤(∫ x in zb (g+1) a6.1 a6.2,|u.val.1 x-zm (g+1) a6.1 a6.2 u.val.1|)+((9/4:ℝ)/((5:ℝ)^(g+1))^2)*(|zm (g+1) a6.1 a6.2 u.val.1-zE u g (d (g+1) a6)| + |zE u g (d (g+1) a6)-e (g+1) a6|)+∫ x in zb (g+1) a6.1 a6.2,∑ k∈y3 g (g+2),∑ p∈b k,(zb k p.1 p.2).indicator (fun _=>|e k p-e (g+1) a6|) x:=by
  refine(yMO qR ((hi1.add hi2).add hi3)
   (bG _ _ _).measurableSet hpt).trans_eq ?_
  have e1:=vA (hi1.add hi2) hi3;have e2:=vA hi1 hi2;have e3:(∫ _x in zb (g+1) a6.1 a6.2,|zm (g+1) a6.1 a6.2 u.val.1-zE u g (d (g+1) a6)| + |zE u g (d (g+1) a6)-e (g+1) a6|)=((9/4:ℝ)/((5:ℝ)^(g+1))^2)*(|zm (g+1) a6.1 a6.2 u.val.1-zE u g (d (g+1) a6)| + |zE u g (d (g+1) a6)-e (g+1) a6|):=by
   rw[ySX,jK,Measure.real,kK.1]
  rw[←e3];exact e1.trans (gW (·+_) e2)
 have q6:=pV zh u (g+1) a6.1 a6.2
  (qc (g+1) a6 hp₀).2.1
 obtain⟨hh,hl,_,bM,q1⟩:=qu (g+1) a6 hp₀
 have og:=oS zh u (g+1) (v (g+1) a6)
  a6 (zi g (d (g+1) a6)) hh (by simpa using hl) bM (fun q hq=>(q1 q hq).1)
 have oh:(5:ℝ)^(g+1)*(∫ x in zb (g+1) a6.1 a6.2,∑ k∈y3 g (g+2),∑ p∈b k,(zb k p.1 p.2).indicator (fun _=>|e k p-e (g+1) a6|) x)≤5*∑ k∈y3 g (g+2),∑ p∈b k,(vV (zb (g+1) a6.1 a6.2∩zb k p.1 p.2)).toReal*(|e k p-e (g+1) a6| * (5:ℝ)^k):=by
  have hfi:∀(k:ℕ) (p:ℤ×ℤ),yI
   ((zb k p.1 p.2).indicator (fun _=>|e k p-e (g+1) a6|))
   (zb (g+1) a6.1 a6.2) vV:=fun k p=>(yIC (C:= |e k p-e (g+1) a6|) (hs:=qQ.ne)).indicator
    (bG k p.1 p.2).measurableSet
  rw[yIS _ fun k _=>yIF _ fun p _=>hfi k p,mul_sum,mul_sum]
  refine wS fun k hk=>?_
  rw[yIS _ fun p _=>hfi k p,mul_sum,mul_sum]
  refine wS fun p _=>?_
  rw[yII (bG _ _ _).measurableSet,ySX,jK,measureReal_def,Measure.restrict_apply
   (bG _ _ _).measurableSet,inter_comm]
  have hk1:g≤ k:=(fJ.mp hk).1;have mc:(5:ℝ)^(g+1)≤5*(5:ℝ)^k:=calc
    (5:ℝ)^(g+1)=5*(5:ℝ)^g:=by rw[gE,gG]
    _≤5*(5:ℝ)^k:=yM
     (uM cV hk1) aB.le
  have hnn:=uN (wR (a:=vV (zb (g+1) a6.1 a6.2∩zb k p.1 p.2)))
   (yA (e k p-e (g+1) a6))
  calc
   (5:ℝ)^(g+1)*((vV _).toReal * |e k p-e (g+1) a6|)
   ≤(5*(5:ℝ)^k)*((vV _).toReal * |e k p-e (g+1) a6|):=yN mc hnn
   _=_:=by ring
 have qZ:=yM qO h5.le;have lL:(5:ℝ)^(g+1)≠0:=h5.ne';have qIv:(5:ℝ)^(g+1)*((5:ℝ)^(g+1))⁻¹=1:=j6 lL;have hp1:(5:ℝ)^(g+1)*(8*((5:ℝ)^(g+1))⁻¹*∫ x in zb (g+1) a6.1 a6.2,‖u.val.2 x‖)=8*∫ x in zb (g+1) a6.1 a6.2,‖u.val.2 x‖:=by rw[←gY,mul_left_comm ((5:ℝ)^(g+1)) 8,qIv,g8]
 have hp2:(5:ℝ)^(g+1)*((9/4:ℝ)/((5:ℝ)^(g+1))^2*(|zm (g+1) a6.1 a6.2 u.val.1-zE u g (d (g+1) a6)| + |zE u g (d (g+1) a6)-e (g+1) a6|))=(9/4:ℝ)*(((5:ℝ)^(g+1))⁻¹ * |zm (g+1) a6.1 a6.2 u.val.1-zE u g (d (g+1) a6)|)+(9/4:ℝ)*((5:ℝ)^(g+1))⁻¹ * |zE u g (d (g+1) a6)-e (g+1) a6| :=by rw[uV,←inv_pow,sq ((5:ℝ)^(g+1))⁻¹];set A:= |zm (g+1) a6.1 a6.2 u.val.1-zE u g (d (g+1) a6)|;set B:= |zE u g (d (g+1) a6)-e (g+1) a6|;calc _=((5:ℝ)^(g+1)*((5:ℝ)^(g+1))⁻¹)*((9/4:ℝ)*(((5:ℝ)^(g+1))⁻¹*A)+(9/4:ℝ)*((5:ℝ)^(g+1))⁻¹*B):=by{ring}
  _=_:=by rw[qIv,g7]
 have qM:=yM q6 h5.le;rw[hp1] at qM;dsimp only[zE] at qZ hp2 ⊢;linarith
include d v qg qc qD qK qu br fE qa qY qq qb qU in
lemma m9 (qo:∀(g:ℕ),∀ a6∈b (g+1),(5:ℝ)^(g+1)*(∫ x in zb (g+1) a6.1 a6.2,|u.val.1 x-qb x|)≤8*(∫ x in zb (g+1) a6.1 a6.2,‖u.val.2 x‖)+9*(∑ q∈(v (g+1) a6).toFinset,∫ x in ze (g+1) q.1 q.2,‖u.val.2 x‖)+(9/4:ℝ)*((5:ℝ)^(g+1))⁻¹ * |zE u g (d (g+1) a6)-zl u (g+1-1) (d (g+1) a6)|+5*(∑ k∈y3 g (g+2),∑ p∈b k,(vV (zb (g+1) a6.1 a6.2∩zb k p.1 p.2)).toReal*(|zl u (k-1) (d k p)-zl u (g+1-1) (d (g+1) a6)| * (5:ℝ)^k))) (n:ℕ→E2→ℝ) (qd:∀ N:ℕ,IT za (n N)) (qe:yI (fun x=>|u.val.1 x-E.val.1 x|) za vV) (qf:∀(g:ℕ),∀ x∈za,‖gV (n (g+1)) x‖ ≤(∑ a6∈b (g+1),(zb (g+1) a6.1 a6.2).indicator (fun _=>(1:ℝ)) x)*(8*o*(5:ℝ)^(g+1))) (qT:yI (fun x=>‖u.val.2 x‖) za vV) (qj:∀ k:ℕ,zF k⊆thickening (50/(5:ℝ)^k) zaᶜ) (qr:Tendsto (fun k:ℕ=>∫ x in za,(thickening (50/(5:ℝ)^k) zaᶜ).indicator (fun y=>‖u.val.2 y‖) x) atTop (nhds 0)):Tendsto (fun g:ℕ=>∫ x in za,|u.val.1 x-E.val.1 x| * ‖gV (n (g+1)) x‖) atTop (nhds 0):=by
 let e:ℕ→ℤ×ℤ→ℝ:=fun k p=>zl u (k-1) (d k p)
 have ht3:Tendsto
  (fun g:ℕ=>∫ x in za,|u.val.1 x-E.val.1 x| * ‖gV (n (g+1)) x‖) atTop (nhds 0):=by
  let bd:ℕ→ℝ:=fun g=>(8*o)*((32+9*961)*(∫ x in za,(thickening (50/(5:ℝ)^(g+1)) zaᶜ).indicator
     (fun y=>‖u.val.2 y‖) x)+(9/4:ℝ)*(qg:ℝ)*(((5:ℝ)^g)⁻¹*∑ idx:Fin (4*7^g),|zl u g idx-zE u g idx|)+5*(qa g/o))
  have qp:Tendsto bd atTop (nhds 0):=by
   have ha:Tendsto (fun g=>∫ x in za,(thickening (50/(5:ℝ)^(g+1)) zaᶜ).indicator
     (fun y=>‖u.val.2 y‖) x) atTop (nhds 0):=qr.comp (Filter.tendsto_add_atTop_nat 1)
   have hb:=fE.tendsto_atTop_zero;have hc:=qY.tendsto_atTop_zero;have kB:=(((ha.const_mul (32+9*961)).add
    (hb.const_mul ((9/4:ℝ)*(qg:ℝ)))).add ((hc.div_const o).const_mul 5)).const_mul (8*o)
   simpa using kB
  refine squeeze_zero (fun g=>wG zh.measurableSet
   fun _ _=>uN (yA _) (yK _)) (fun g=>?_) qp
  have qn:yI (fun x=>(∑ a6∈b (g+1),(zb (g+1) a6.1 a6.2).indicator (fun y=>|u.val.1 y-E.val.1 y|) x)*(8*o*(5:ℝ)^(g+1))) za vV:=(yIF _ fun a6 _=>qe.indicator (bG _ _ _).measurableSet).mul_const _
  have qI:Continuous (fun x=>‖gV (n (g+1)) x‖):=by
   have hcf:=((qd (g+1)).1.continuous_fderiv (by simp));refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i=>?_))
   exact(ContinuousLinearMap.apply ℝ ℝ (single 2 i 1)).continuous.comp hcf
  have qF:yI (fun x=>|u.val.1 x-E.val.1 x| * ‖gV (n (g+1)) x‖) za vV:=by
   refine Integrable.mono' qn (qe.aestronglyMeasurable.mul
    qI.aestronglyMeasurable)
    ((ae_restrict_iff' zh.measurableSet).mpr
     (vF fun x hx=>?_))
   rw[j9,uO (uN (yA _) (yK _))];calc
    |u.val.1 x-E.val.1 x| * ‖gV (n (g+1)) x‖
    ≤ |u.val.1 x-E.val.1 x| * ((∑ a6∈b (g+1),(zb (g+1) a6.1 a6.2).indicator (fun _=>(1:ℝ)) x)*(8*o*(5:ℝ)^(g+1))):=yM (qf g x hx) (yA _)
    _=_:=by
     rw[←gY,mul_sum]
     congr 1;refine vG rfl fun a6 _=>?_
     by_cases hm:x∈zb (g+1) a6.1 a6.2<;>[rw[y2 hm,y2 hm,g8];rw[y1 hm,y1 hm,gU]]
  have qV:(∫ x in za,|u.val.1 x-E.val.1 x| * ‖gV (n (g+1)) x‖)≤(8*o)*((5:ℝ)^(g+1)*∑ a6∈b (g+1),∫ x in zb (g+1) a6.1 a6.2,|u.val.1 x-qb x|):=by
   calc
    _≤∫ x in za,(∑ a6∈b (g+1),(zb (g+1) a6.1 a6.2).indicator (fun y=>|u.val.1 y-E.val.1 y|) x)*(8*o*(5:ℝ)^(g+1)):=yMO qF qn zh.measurableSet fun x hx=>by
      calc
       _≤ |u.val.1 x-E.val.1 x| * ((∑ a6∈b (g+1),(zb (g+1) a6.1 a6.2).indicator (fun _=>(1:ℝ)) x)*(8*o*(5:ℝ)^(g+1))):=yM (qf g x hx) (yA _)
       _=_:=by
        rw[←gY,gG (|u.val.1 x-E.val.1 x|),sum_mul]
        congr 1;refine vG rfl fun a6 _=>?_
        by_cases hm:x∈zb (g+1) a6.1 a6.2<;>[rw[y2 hm,y2 hm,g7];rw[y1 hm,y1 hm,jF]]
    _=_:=by
     rw[integral_mul_const,yIS (b (g+1)) fun a6 _=>qe.indicator (bG _ _ _).measurableSet]
     have h1:∀ a6∈b (g+1),(∫ x in za,(zb (g+1) a6.1 a6.2).indicator
       (fun y=>|u.val.1 y-E.val.1 y|) x)=∫ x in zb (g+1) a6.1 a6.2,|u.val.1 x-qb x| :=fun a6 hp₀=>by
      rw[yII (bG _ _ _).measurableSet,Measure.restrict_restrict (bG _ _ _).measurableSet,inter_eq_left.mpr (yB.trans (qc (g+1) a6 hp₀).2.1),qU]
     rw[vG rfl h1];ring
  set I_th:=∫ x in za,(thickening (50/(5:ℝ)^(g+1)) zaᶜ).indicator
    (fun y=>‖u.val.2 y‖) x
  have qv:yI
   ((thickening (50/(5:ℝ)^(g+1)) zaᶜ).indicator
    (fun y=>‖u.val.2 y‖)) za vV:=qT.indicator Metric.isOpen_thickening.measurableSet
  have hsA:(∑ a6∈b (g+1),8*∫ x in zb (g+1) a6.1 a6.2,‖u.val.2 x‖)≤32*I_th:=by
   rw[←mul_sum,show (32:ℝ)*I_th=8*(4*I_th) by ring];refine yM ?_ (by norm_num);have hrw:∀ a6∈b (g+1),(∫ x in zb (g+1) a6.1 a6.2,‖u.val.2 x‖)=∫ x in za,(zb (g+1) a6.1 a6.2).indicator (fun y=>‖u.val.2 y‖) x:=fun a6 hp₀=>by
     rw[yII (bG _ _ _).measurableSet,Measure.restrict_restrict (bG _ _ _).measurableSet,inter_eq_left.mpr (yB.trans (qc (g+1) a6 hp₀).2.1)]
   rw[vG rfl hrw,←yIS _ fun a6 _=>qT.indicator (bG _ _ _).measurableSet,←vM]
   refine yMO (yIF _ fun a6 _=>qT.indicator (bG _ _ _).measurableSet) (qv.const_mul 4)
    zh.measurableSet fun x _=>?_
   by_cases qC:∃ a6∈b (g+1),x∈zb (g+1) a6.1 a6.2
   · obtain⟨a6,hp₀,hxf⟩:=qC
     have q9:x∈thickening (50/(5:ℝ)^(g+1)) zaᶜ :=qj (g+1) ((qc (g+1) a6 hp₀).2.2.2 hxf);rw[y2 q9];calc
      (∑ p∈b (g+1),(zb (g+1) p.1 p.2).indicator (fun y=>‖u.val.2 y‖) x)
      =(∑ p∈b (g+1),(zb (g+1) p.1 p.2).indicator (fun _=>(1:ℝ)) x)*‖u.val.2 x‖:=by
        rw[sum_mul];refine vG rfl fun p _=>?_
        by_cases hm:x∈zb (g+1) p.1 p.2<;>[rw[y2 hm,y2 hm,g7];rw[y1 hm,y1 hm,jF]]
      _≤4*‖u.val.2 x‖:=yN (qD (g+1) x) (yK _)
   · push Not at qC
     rw[vZ fun p hp=>y1 (qC p hp) _];exact uN (by norm_num) (gP (fun _ _=>yK _) x)
  clear qp qf
  have hsB:(∑ a6∈b (g+1),9*∑ q∈(v (g+1) a6).toFinset,∫ x in ze (g+1) q.1 q.2,‖u.val.2 x‖)≤(9*961)*I_th:=by
   rw[←mul_sum,gY];refine yM ?_ (by norm_num);have qE:∀ q:ℤ×ℤ,MeasurableSet (ze (g+1) q.1 q.2):=fun q=>by
    have jf:Continuous (fun x:E2=>x 0):=(wP (𝕜:=ℝ) (0:Fin 2)).continuous;have hc1:Continuous (fun x:E2=>x 1):=(wP (𝕜:=ℝ) (1:Fin 2)).continuous
    exact((g5 yC jf).inter ((g5 jf yC).inter
     ((g5 yC hc1).inter (g5 hc1 yC)))).measurableSet
   have hrw:(∑ a6∈b (g+1),∑ q∈(v (g+1) a6).toFinset,∫ x in ze (g+1) q.1 q.2,‖u.val.2 x‖)=∫ x in za,∑ a6∈b (g+1),∑ q∈(v (g+1) a6).toFinset,(ze (g+1) q.1 q.2).indicator (fun y=>‖u.val.2 y‖) x:=by
    rw[yIS _ fun a6 _=>yIF _ fun q _=>qT.indicator (qE q)]
    refine vG rfl fun a6 hp₀=>?_
    rw[yIS _ fun q _=>qT.indicator (qE q)]
    refine vG rfl fun q hq=>?_
    have q1:=(qu (g+1) a6 hp₀).2.2.2.2 q (List.mem_toFinset.mp hq);rw[yII (qE q),Measure.restrict_restrict (qE q),inter_eq_left.mpr (yB.trans q1.1)]
   rw[hrw,←vM];refine yMO (yIF _ fun a6 _=>yIF _ fun q _=>qT.indicator (qE q)) (qv.const_mul 961)
    zh.measurableSet fun x _=>?_
   by_cases qC:∃ a6∈b (g+1),∃ q∈(v (g+1) a6).toFinset,x∈ze (g+1) q.1 q.2
   · obtain⟨aA,hp₁,aC,hq₁,hxq₁⟩:=qC
     have hqs₁ :=(qu (g+1) aA hp₁).2.2.2.2 aC (List.mem_toFinset.mp hq₁);rw[y2 (qj (g+1) (hqs₁.2.2.2 hxq₁))];have qw:∀ q:ℤ×ℤ,x∈ze (g+1) q.1 q.2→ q=aC :=by
      intro q eW
      have h5:(0:ℝ)<(5:ℝ)^(g+1):=ao (g+1);have a1:=(uG h5).mp eW.1;have a2:=(uH h5).mp eW.2.1;have b1:=(uG h5).mp hxq₁.1;have b2:=(uH h5).mp hxq₁.2.1;have c1:=(uG h5).mp eW.2.2.1;have c2:=(uH h5).mp eW.2.2.2;have d1:=(uG h5).mp hxq₁.2.2.1;have d2:=(uH h5).mp hxq₁.2.2.2;have W{u v w:ℝ}(p:u< w)(q:w< v+1):(-1:ℝ)< v-u:=by{have r:=u7 (p.trans q) (u+1);rwa[show u-(u+1)= -1 by ring,show v+1-(u+1)=v-u by ring] at r};have R{u v:ℝ}(h:(-1:ℝ)< u-v):v-u<1:=by{have r:=neg_lt_neg h;rwa[neg_sub,neg_neg] at r}
      have bW:(-1:ℤ)< q.1-aC.1∧q.1-aC.1<1:=⟨by exact_mod_cast W b1 a2,by exact_mod_cast R (W a1 b2)⟩;have dk:(-1:ℤ)< q.2-aC.2∧q.2-aC.2<1:=⟨by exact_mod_cast W d1 c2,by exact_mod_cast R (W c1 d2)⟩;exact Prod.ext (by omega) (by omega)
     have lM:(∑ a6∈b (g+1),∑ q∈(v (g+1) a6).toFinset,(ze (g+1) q.1 q.2).indicator (fun _=>(1:ℝ)) x)≤961:=by
      let q3:=y3 (aC.1-15) (aC.1+15)×ˢy3 (aC.2-15) (aC.2+15);have qN:∀ a6∈b (g+1),(∑ q∈(v (g+1) a6).toFinset,(ze (g+1) q.1 q.2).indicator (fun _=>(1:ℝ)) x)≤ if a6∈q3 then 1 else 0:=fun a6 hp₀=>by
       by_cases qX:aC∈(v (g+1) a6).toFinset
       · have q1:=(qu (g+1) a6 hp₀).2.2.2.2 aC (List.mem_toFinset.mp qX)
         have W {u v:ℤ}(h:(u-v).natAbs≤15):u-15≤ v∧v≤ u+15:=fk 15 rfl ((lB v u).trans_le h);have hpb:a6∈q3:=fQ.mpr ⟨fJ.mpr (W q1.2.1),fJ.mpr (W q1.2.2.1)⟩;rw[if_pos hpb,ySQ aC
          (fun q _ bm=>y1 (fun hm=>bm (qw q hm)) _)
          (fun hn=>absurd qX hn),y2 hxq₁]
       · rw[vZ fun q hq=>y1
          (fun hm=>qX (qw q hm▸hq)) _]
         split_ifs<;>norm_num
      calc
       _≤∑ a6∈b (g+1),(if a6∈q3 then (1:ℝ) else 0):=wS qN
       _=(((b (g+1)).filter (·∈q3)).card:ℝ):=by rw[←sum_filter,vW,jB,g8]
       _≤(q3.card:ℝ):=by exact_mod_cast fL (fun _ h=>(fH.mp h).2)
       _=961:=by
        have:q3.card=961:=by
         rw[card_product,Int.card_Icc,Int.card_Icc,ex aC.1 15 15,ex aC.2 15 15];rfl
        exact_mod_cast this
     have lN:(∑ a6∈b (g+1),∑ q∈(v (g+1) a6).toFinset,(ze (g+1) q.1 q.2).indicator (fun y=>‖u.val.2 y‖) x)=(∑ a6∈b (g+1),∑ q∈(v (g+1) a6).toFinset,(ze (g+1) q.1 q.2).indicator (fun _=>(1:ℝ)) x)*‖u.val.2 x‖:=by
      simp_rw[sum_mul]
      refine vG rfl fun a6 _=>vG rfl fun q _=>?_
      by_cases hm:x∈ze (g+1) q.1 q.2<;>[rw[y2 hm,y2 hm,g7];rw[y1 hm,y1 hm,jF]]
     rw[lN];exact yN lM (yK _)
   · push Not at qC
     rw[vZ fun a6 hp₀=>vZ fun q hq=>y1 (qC a6 hp₀ q hq) _]
     exact uN (by norm_num) (gP (fun _ _=>yK _) x)
  have hsC:(∑ a6∈b (g+1),(9/4:ℝ)*((5:ℝ)^(g+1))⁻¹* |zE u g (d (g+1) a6)-e (g+1) a6|)≤(9/4:ℝ)*(qg:ℝ)*(((5:ℝ)^g)⁻¹*∑ idx:Fin (4*7^g),|zl u g idx-zE u g idx|):=by
   have rF:(∑ a6∈b (g+1),|zl u g (d (g+1) a6) -
    zE u g (d (g+1) a6)|)≤(qg:ℝ)*∑ idx:Fin (4*7^g),|zl u g idx-zE u g idx| :=by
    rw[←ySF (t:=yUV)
     (g:=d (g+1)) (fun _ _=>fU _),mul_sum]
    refine wS fun idx _=>?_
    rw[vG rfl (fun p hp=>gW (fun j=>|zl u g j-zE u g j|) (fH.mp hp).2),vW,jB];exact yN (by exact_mod_cast qK (g+1) (Nat.succ_pos g) idx)
     (yA _)
   have lQ:((5:ℝ)^(g+1))⁻¹≤((5:ℝ)^g)⁻¹:=inv_anti₀ (ao g) (uM cV (Nat.le_succ g));calc
    _=(9/4:ℝ)*((5:ℝ)^(g+1))⁻¹*∑ a6∈b (g+1),|zl u g (d (g+1) a6) -
      zE u g (d (g+1) a6)| :=by
     rw[mul_sum];refine vG rfl fun a6 _=>?_
     have hb:e (g+1) a6=zl u g (d (g+1) a6):=rfl;rw[hb,abs_sub_comm]
    _≤(9/4:ℝ)*((5:ℝ)^g)⁻¹*((qg:ℝ)*∑ idx:Fin (4*7^g),|zl u g idx-zE u g idx|):=mul_le_mul (yM lQ (by norm_num)) rF
      (vN fun _ _=>yA _) (uN cm (bn (k:=g)))
    _=_:=by ring
  have hsD:(∑ a6∈b (g+1),5*∑ k∈y3 g (g+2),∑ p∈b k,(vV (zb (g+1) a6.1 a6.2∩zb k p.1 p.2)).toReal*(|e k p-e (g+1) a6| * (5:ℝ)^k))≤5*(qa g/o):=by
   rw[←mul_sum];refine yM ?_ aB.le;rw[v0 (vX.trans_le br)];have q2:(∑ a6∈b (g+1),∑ k∈y3 g (g+2),∑ p∈b k,(vV (zb (g+1) a6.1 a6.2∩zb k p.1 p.2)).toReal*(|e k p-e (g+1) a6| * (5:ℝ)^k))*o=∑ a6∈b (g+1),∑ k∈y3 g (g+2),∑ p∈b k,(vV (zb (g+1) a6.1 a6.2∩zb k p.1 p.2)).toReal*(|e k p-e (g+1) a6| * (o*(5:ℝ)^k)):=by
    simp_rw[sum_mul];refine vG rfl fun _ _=>vG rfl fun _ _=>vG rfl fun _ _=>by ring
   rw[q2];exact qq g
  have qh:=wS (s:=b (g+1)) (qo g);rw[←mul_sum] at qh;simp only[vD] at qh;refine qV.trans (yM ?_ (uN (by norm_num) (bf br)));dsimp only[bd];linarith
 exact ht3
include b d v qg o qc ql qk qD qK qu br u E fE qa qY qq c m w l qm z qb qU qH in
lemma sl:tD u E=0:=by
 refine z4 zh u E fun ε hε=>?_
 let n:ℕ→E2→ℝ:=fun N x=>∑ k∈range (N+1),∑ p∈b k,c k p x
 have qd:∀ N:ℕ,IT za (n N):=by
  intro N
  have hcd:ContDiff ℝ ∞ (n N):=ContDiff.sum fun k _=>ContDiff.sum fun p hp=>(m k p hp).1
  let U:Set E2:=⋃ k∈range (N+1),⋃ p∈b k,tsupport (c k p);have qz:IsCompact U:=(range (N+1)).isCompact_biUnion fun k _=>(b k).isCompact_biUnion fun p hp=>(m k p hp).2.1
  have q0:U⊆za:=Set.iUnion₂_subset fun k _=>Set.iUnion₂_subset fun p hp=>(m k p hp).2.2
  have hts:tsupport (n N)⊆U:=g4 (fun x hx=>by
    by_contra hnU
    apply Function.mem_support.mp hx
    refine vZ fun k hk=>vZ fun p hp=>?_
    exact Function.notMem_support.mp fun hs=>hnU (vU.mpr ⟨k,hk,vU.mpr ⟨p,hp,subset_tsupport _ hs⟩⟩))
    qz.isClosed
  exact⟨hcd,qz.of_isClosed_subset (uP _) hts,hts.trans q0⟩
 have qy:∀ N,∀ x∈za,0≤ n N x∧n N x≤1:=by
  intro N x hx
  refine⟨vN fun k _=>vN fun p hp=>(w k p hp x hx).1,?_⟩
  obtain⟨a7,a6,hp₀,hxf⟩:=ql x hx;rw[←z a7 a6 hp₀ x hxf]
  calc
   (∑ k∈range (N+1),∑ p∈b k,c k p x)
   =∑ k∈(range (N+1)).filter (fun k=>k∈y3 (a7 - 1) (a7+1)),∑ p∈b k,c k p x:=by
     rw[sum_filter];refine vG rfl fun k _=>?_
     split_ifs with h
     · rfl
     · refine vZ fun p hp=>l k p x fun hxk=>h ?_
       have hs:=qk k p a7 a6 hp hp₀ ⟨x,hxk,hxf⟩;exact fJ.mpr (by omega)
   _≤_:=vS
    (fun k hk=>(fH.mp hk).2)
    (fun k _ _=>vN fun p hp=>(w k p hp x hx).1)
 have qi:∀ x∈za,∀ a7 a6,a6∈b a7→ x∈zb a7 a6.1 a6.2→∀ N,a7+1≤ N→ n N x=1:=by
  intro x _ a7 a6 hp₀ hxf N hN;rw[←z a7 a6 hp₀ x hxf]
  have lS:y3 (a7 - 1) (a7+1)⊆range (N+1):=fun k hk=>fR.mpr (by have:=(fJ.mp hk).2;omega)
  refine(ySB lS fun k _ hk=>vZ fun p hp=>?_).symm
  refine l k p x fun hxk=>hk ?_
  have hs:=qk k p a7 a6 hp hp₀ ⟨x,hxk,hxf⟩;exact fJ.mpr (by omega)
 have qf:∀(g:ℕ),∀ x∈za,‖gV (n (g+1)) x‖ ≤(∑ a6∈b (g+1),(zb (g+1) a6.1 a6.2).indicator (fun _=>(1:ℝ)) x)*(8*o*(5:ℝ)^(g+1)):=by
  intro g x hx
  by_cases qC:∃ a6∈b (g+1),x∈zb (g+1) a6.1 a6.2
  · obtain⟨a6,hp₀,hxf⟩:=qC
    have lP:(1:ℝ)≤∑ p∈b (g+1),(zb (g+1) p.1 p.2).indicator (fun _=>(1:ℝ)) x:=calc
      (1:ℝ)=(zb (g+1) a6.1 a6.2).indicator (fun _=>(1:ℝ)) x:=(y2 hxf fun _=>(1:ℝ)).symm
      _≤∑ p∈b (g+1),(zb (g+1) p.1 p.2).indicator (fun _=>(1:ℝ)) x:=vL
        (f:=fun p=>(zb (g+1) p.1 p.2).indicator (fun _=>(1:ℝ)) x)
        (fun p _=>gP (fun _ _=>uZ) x) hp₀
    have q8:n (g+1)=ᶠ[nhds x] (fun y=>(∑ p∈b g,c g p y)+∑ p∈b (g+1),c (g+1) p y):=by
     filter_upwards [(bG (g+1) a6.1 a6.2).mem_nhds hxf] with y hy
     simp only[n,vR];have hz:(∑ k∈range g,∑ p∈b k,c k p y)=0:=vZ fun k hk=>vZ fun p hp=>l k p y fun hyk=>by
        have hs:=qk k p (g+1) a6 hp hp₀ ⟨y,hyk,hy⟩
        have:=fR.mp hk;omega
     rw[hz,gZ]
    have qG:∀ k:ℕ,‖gV (fun y=>∑ p∈b k,c k p y) x‖ ≤4*(o*(5:ℝ)^k):=by
     intro k
     have hgv:gV (fun y=>∑ p∈b k,c k p y) x=∑ p∈b k,gV (c k p) x:=by
      ext i
      have hv:(∑ p∈b k,gV (c k p) x) i=∑ p∈b k,fderiv ℝ (c k p) x (single 2 i 1):=by simp[gV]
      rw[hv];dsimp only[gV];rw[fderiv_fun_sum fun p hp=>((m k p hp).1.differentiable b8).differentiableAt]
      exact fT _ _ _
     rw[hgv];calc
      ‖∑ p∈b k,gV (c k p) x‖
      ≤∑ p∈b k,‖gV (c k p) x‖:=norm_sum_le _ _
      _≤(∑ p∈b k,(zb k p.1 p.2).indicator (fun _=>(1:ℝ)) x)*(o*(5:ℝ)^k):=by
       rw[sum_mul];refine wS fun p hp=>?_
       by_cases hm:x∈zb k p.1 p.2
       · rw[y2 hm,g7];exact qm k p hp x hx
       · simp only[y1 hm,jF]
         suffices gV (c k p) x=0 by rw[this,norm_zero]
         exact gj fun z=>by rw[l k p x hm];by_cases hz:z∈za<;>[exact (w k p hp z hz).1;exact (l k p z fun q=>hz (yB.trans (qc k p hp).2.1 q)).symm.le]
      _≤4*(o*(5:ℝ)^k):=yN (qD k x) (uN (bf br) (ao k).le)
    have qP:gV (n (g+1)) x=gV (fun y=>∑ p∈b g,c g p y) x+gV (fun y=>∑ p∈b (g+1),c (g+1) p y) x:=by
     ext i;simp only[gV,q8.fderiv_eq,PiLp.add_apply]
     rw[fderiv_fun_add
      (DifferentiableAt.fun_sum fun p hp=>((m g p hp).1.differentiable b8).differentiableAt)
      (DifferentiableAt.fun_sum fun p hp=>((m (g+1) p hp).1.differentiable b8).differentiableAt),add_apply]
    rw[qP];have ee:(5:ℝ)^g≤(5:ℝ)^(g+1):=uM cV (Nat.le_succ g);have q5:‖gV (fun y=>∑ p∈b g,c g p y) x+gV (fun y=>∑ p∈b (g+1),c (g+1) p y) x‖ ≤8*o*(5:ℝ)^(g+1):=calc
      _≤_:=norm_add_le _ _
      _≤4*(o*(5:ℝ)^g)+4*(o*(5:ℝ)^(g+1)):=gX (qG g) (qG (g+1))
      _≤_:=gF (bo (yM (yM ee (bf br)) cd.le) _) (k1 (by ring))
    calc
     _≤1*(8*o*(5:ℝ)^(g+1)):=by rw[g7];exact q5
     _≤_:=yN lP (du (by norm_num) (bf br) (ao _).le)
  · push Not at qC
    have h0:gV (n (g+1)) x=0:=by
     obtain⟨a7,a6,hp₀,hxf⟩:=ql x hx;have bm:a7≠g+1:=fun q2=>qC a6 (q2▸hp₀) (q2▸hxf)
     by_cases bb:a7≤ g
     · have q8:n (g+1)=ᶠ[nhds x] (fun _=>(1:ℝ)):=wE ((bG a7 a6.1 a6.2).mem_nhds hxf) fun y hy=>qi y (yB.trans (qc a7 a6 hp₀).2.1 hy)
          a7 a6 hp₀ hy (g+1) (by omega)
       ext i;simp[gV,q8.fderiv_eq]
     · have q8:n (g+1)=ᶠ[nhds x]
        (fun y=>∑ p∈b (g+1),c (g+1) p y):=wE ((bG a7 a6.1 a6.2).mem_nhds hxf) fun y hy=>by
          dsimp only[n];rw[vR];have hz:(∑ k∈range (g+1),∑ p∈b k,c k p y)=0:=vZ fun k hk=>vZ fun p hp=>l k p y fun hyk=>by
             have hs:a7≤ k+1:=(qk k p a7 a6 hp hp₀ ⟨y,hyk,hy⟩).2;have hkr:k< g+1:=fR.mp hk;clear*- bm bb hs hkr;omega
          rw[hz,gZ]
       ext i;simp only[gV,q8.fderiv_eq,PiLp.zero_apply]
       rw[fderiv_fun_sum fun p hp=>((m (g+1) p hp).1.differentiable b8).differentiableAt,fT]
       refine vZ fun p hp=>?_
       exact gW (fun v:E2=>v i) (gj (f:=c (g+1) p) fun z=>by rw[l (g+1) p x (qC p hp)];by_cases hz:z∈za<;>[exact (w (g+1) p hp z hz).1;exact (l (g+1) p z fun q=>hz (yB.trans (qc (g+1) p hp).2.1 q)).symm.le])
    rw[h0,norm_zero];exact uN (vN fun _ _=>gP (fun _ _=>uZ) x) (du (by norm_num) (bf br) (ao _).le)
 have qA:yI E.val.1 za vV:=yL.mp E.property.1;have qS:yI E.val.2 za vV:=yL.mp E.property.2.1;have qe:yI (fun x=>|u.val.1 x-E.val.1 x|) za vV:=((yL.mp u.property.1).sub qA).norm;have qx:yI (fun x=>‖u.val.2 x-E.val.2 x‖) za vV:=((yL.mp u.property.2.1).sub qS).norm;have ht1:Tendsto
  (fun g:ℕ=>∫ x in za,|(1-n (g+1) x)*(u.val.1 x-E.val.1 x)|) atTop (nhds 0):=by
  have h:=yDC
   (F:=fun g x=>|(1-n (g+1) x)*(u.val.1 x-E.val.1 x)|)
   (f:=fun _=>(0:ℝ))
   (fun x=>|u.val.1 x-E.val.1 x|)
   (fun g=>(((uE.sub (qd (g+1)).1).continuous.aestronglyMeasurable.mul
    ((yL.mp u.property.1).sub qA).aestronglyMeasurable).norm))
   qe
   (fun g=>(ae_restrict_iff' zh.measurableSet).mpr
    (vF fun x hx=>by
     have qJ:=qy (g+1) x hx;have h1: |1-n (g+1) x| ≤1:=by rw[uO (jP.mpr qJ.2)];exact jQ 1 qJ.1
     simpa only[j9,abs_abs,abs_mul] using
      jE (yA (u.val.1 x-E.val.1 x)) h1))
   ((ae_restrict_iff' zh.measurableSet).mpr
    (vF fun x hx=>by
     obtain⟨a7,a6,hp₀,hxf⟩:=ql x hx
     exact jM.congr' (vT.mpr ⟨a7,fun g hg=>by
      dsimp only;symm;rw[qi x hx a7 a6 hp₀ hxf (g+1) (by omega),sub_self,jF,abs_zero]⟩)))
  simpa only[integral_zero] using h
 have ht2:Tendsto
  (fun g:ℕ=>∫ x in za,|1-n (g+1) x| * ‖u.val.2 x-E.val.2 x‖) atTop (nhds 0):=by
  have h:=yDC
   (F:=fun g x=>|1-n (g+1) x| * ‖u.val.2 x-E.val.2 x‖)
   (f:=fun _=>(0:ℝ))
   (fun x=>‖u.val.2 x-E.val.2 x‖)
   (fun g=>((uE.sub (qd (g+1)).1).continuous.abs.aestronglyMeasurable.mul
    qx.aestronglyMeasurable))
   qx
   (fun g=>(ae_restrict_iff' zh.measurableSet).mpr
    (vF fun x hx=>by
     have qJ:=qy (g+1) x hx;have h1: |1-n (g+1) x| ≤1:=by rw[uO (jP.mpr qJ.2)];exact jQ 1 qJ.1
     rw[j9,uO (uN (yA _) (yK _))];exact jE (yK _) h1))
   ((ae_restrict_iff' zh.measurableSet).mpr
    (vF fun x hx=>by
     obtain⟨a7,a6,hp₀,hxf⟩:=ql x hx
     exact jM.congr' (vT.mpr ⟨a7,fun g hg=>by
      dsimp only;symm;rw[qi x hx a7 a6 hp₀ hxf (g+1) (by omega),sub_self,abs_zero,jF]⟩)))
  simpa only[integral_zero] using h
 have qT:yI (fun x=>‖u.val.2 x‖) za vV:=(yL.mp u.property.2.1).norm;have qr:Tendsto
  (fun k:ℕ=>∫ x in za,(thickening (50/(5:ℝ)^k) zaᶜ).indicator (fun y=>‖u.val.2 y‖) x) atTop (nhds 0):=by
  have h:=yDC
   (F:=fun k x=>(thickening (50/(5:ℝ)^k) zaᶜ).indicator
    (fun y=>‖u.val.2 y‖) x)
   (f:=fun _=>(0:ℝ))
   (fun x=>‖u.val.2 x‖)
   (fun k=>qT.aestronglyMeasurable.indicator Metric.isOpen_thickening.measurableSet)
   qT
   (fun k=>(ae_restrict_iff' zh.measurableSet).mpr
    (vF fun x _=>by
     rw[j9,uO (gP (fun _ _=>yK _) x)];exact Set.indicator_le_self' (fun _ _=>yK _) x))
   ((ae_restrict_iff' zh.measurableSet).mpr
    (vF fun x hx=>by
     obtain⟨r,hr,ba⟩:=Metric.isOpen_iff.mp zh x hx
     have ht:Tendsto (fun k:ℕ=>50/(5:ℝ)^k) atTop (nhds 0):=by
      have h1:=(tendsto_inv_atTop_zero.comp
       (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<5))).const_mul 50
      rw[gU] at h1;exact h1.congr fun _=>(uV _ _).symm
     obtain⟨K,hK⟩:=vT.mp ((tendsto_order.mp ht).2 r hr)
     refine jM.congr' (vT.mpr ⟨K,fun k hk=>?_⟩)
     have hnm:x∉thickening (50/(5:ℝ)^k) zaᶜ:=fun hm=>by
      obtain⟨y,hy,fP⟩:=Metric.mem_thickening_iff.mp hm;exact hy (ba (by rw[mem_ball,dist_comm];exact lt_trans fP (hK k hk)))
     exact(y1 hnm _).symm))
  simpa only[integral_zero] using h
 have qj:∀ k:ℕ,zF k⊆thickening (50/(5:ℝ)^k) zaᶜ:=by
  intro k x ⟨_,y,hy,fP⟩
  refine Metric.mem_thickening_iff.mpr ⟨y,hy,?_⟩
  rw[EuclideanSpace.dist_eq,Fin.sum_univ_two,dist_eq,dist_eq,sq_abs,sq_abs];have h0: |x 0-y 0| ≤25/(5:ℝ)^k:=(uF _ _).trans fP;have h1: |x 1-y 1| ≤25/(5:ℝ)^k:=(uR _ _).trans fP;have hd:(0:ℝ)<25/(5:ℝ)^k:=div_pos (by norm_num) (ao k);calc
   sqrt ((x 0-y 0)^2+(x 1-y 1)^2)
   ≤ sqrt (2*(25/(5:ℝ)^k)^2):=yQL (lC h0 h1)
   _< sqrt ((50/(5:ℝ)^k)^2):=Real.sqrt_lt_sqrt (uN aV.le (v8 _)) (by
    rw[show (50/(5:ℝ)^k)^2=4*(25/(5:ℝ)^k)^2 by ring];exact mul_lt_mul_of_pos_right (by norm_num) (jD hd))
   _=50/(5:ℝ)^k:=sqrt_sq (div_nonneg (by norm_num) (ao k).le)
 have ht3:=m9 b d v qg o qc qD qK qu br u E fE qa qY qq qb qU (ma b d v qc qu u E c w l z qb qU qH qe) n qd qe qf qT qj qr;have qB:Tendsto (fun g:ℕ=>
  (∫ x in za,|(1-n (g+1) x)*(u.val.1 x-E.val.1 x)|)+(∫ x in za,|1-n (g+1) x| * ‖u.val.2 x-E.val.2 x‖)+(∫ x in za,|u.val.1 x-E.val.1 x| * ‖gV (n (g+1)) x‖)) atTop (nhds 0):=by
  simpa using (ht1.add ht2).add ht3
 obtain⟨g,hg⟩:=((tendsto_order.mp qB).2 ε hε).exists;exact⟨n (g+1),qd (g+1),hg⟩
end
def sj:pL (∃ ar:ℝ,1≤ ar∧∀ u:SR za 1,∃ E:SR za 1,tD u E=0∧(∫ x in za,|E.val.1 x|)≤ ar*(|zD u 0| +∑' n:ℕ,|zD u (n+1)|)∧(∫ x in za,‖E.val.2 x‖)≤ ar*∑' n:ℕ,|zD u (n+1)|):=⟨by
 obtain⟨a,qs,qt,v,qq,qX,qe,qd,qa,qn,qp,qi,qr,qA⟩:=z0.1;obtain⟨Kr,q3,s,m,qg,d,qJ,qk⟩:=sg.1;obtain⟨_,_,_,hhaar_pos⟩:=oT.1;obtain⟨_,_,hdev_all⟩:=oN.1;set qc:ℝ:=61*Kr;set ar:ℝ:=1+3*(v:ℝ)+6000*qc*((v:ℝ)+1)*((qq:ℝ)+1);have q9:(0:ℝ)≤(v:ℝ):=wN _;have kB:(0:ℝ)≤(qq:ℝ):=wN _
 have dU:1≤ ar :=by
  exact jZ (jZ le_rfl (uN dw.le (wN v))) (du (uN (by norm_num:(0:ℝ)≤6000) (uN (by norm_num:(0:ℝ)≤61) (bf q3))) dt dt)
 refine⟨ar,dU,fun u=>?_⟩
 have qB:Summable (fun n:ℕ=>|zD u (n+1)|):=(hhaar_pos u).1;have qf:∀ x∈za,∃ k,∃ p∈a k,x∈zb k p.1 p.2:=by
  intro x hx;obtain⟨k,p,hp,ch⟩:=qd x hx
  refine⟨k,p,hp,?_⟩
  by_contra qw
  exact vX.not_ge (d k p x qw▸qg k p x ch).symm.le
 let q:ℕ→E2→ℝ:=fun k x=>∑ p∈a k,zL k p x
 let c:E2→ℝ:=fun x=>∑' k:ℕ,q k x
 have qN:∀ x∈za,∀ a7 a6,a6∈a a7→ x∈zb a7 a6.1 a6.2→∀ y∈zb a7 a6.1 a6.2,∀ k,¬(k≤ a7+1∧a7≤ k+1)→∀ p∈a k,zL k p y=0:=by
  intro x _ a7 a6 hp₀ _ y hy k hk p hp
  refine d k p y fun hyk=>hk (qa k p a7 a6 hp hp₀ ⟨y,hyk,hy⟩)
 have l:∀ a7 a6,a6∈a a7→∀ y∈zb a7 a6.1 a6.2,c y=∑ k∈y3 (a7 - 1) (a7+1),q k y:=by
  intro a7 a6 hp₀ y hy
  refine tsum_eq_sum fun k hk=>vZ fun p hp=>?_
  refine d k p y fun hyk=>hk ?_
  have hs:=qa k p a7 a6 hp hp₀ ⟨y,hyk,hy⟩;exact fJ.mpr (by omega)
 have o:∀ x∈za,1≤ c x:=by
  intro x hx;obtain⟨a7,a6,hp₀,ch⟩:=qd x hx
  have qz:x∈zb a7 a6.1 a6.2:=by by_contra qw;exact vX.not_ge (d a7 a6 x qw▸qg a7 a6 x ch).symm.le
  rw[l a7 a6 hp₀ x qz];have qR:a7∈y3 (a7 - 1) (a7+1):=fJ.mpr ⟨Nat.sub_le a7 1,Nat.le_succ a7⟩;calc
   (1:ℝ)=zL a7 a6 x:=(qg a7 a6 x ch).symm
   _≤ q a7 x:=vL (fun p _=>(m a7 p x).1) hp₀
   _≤_:=vL
    (fun k _=>vN fun p _=>(m k p x).1) qR
 have qj:ContDiffOn ℝ ∞ c za:=by
  intro x hx;obtain⟨a7,a6,hp₀,qz⟩:=qf x hx
  have qy:ContDiff ℝ ∞
   (fun y=>∑ k∈y3 (a7 - 1) (a7+1),q k y):=ContDiff.sum fun k _=>ContDiff.sum fun p _=>s k p
  have qv:c=ᶠ[nhds x] (fun y=>∑ k∈y3 (a7 - 1) (a7+1),q k y):=wE ((bG a7 a6.1 a6.2).mem_nhds qz)
    (l a7 a6 hp₀)
  exact(qy.contDiffAt.congr_of_eventuallyEq qv).contDiffWithinAt
 have qo:∀ a7 a6,a6∈a a7→∀ y∈zb a7 a6.1 a6.2,‖gV c y‖≤60*Kr*(5:ℝ)^a7 :=by
  intro a7 a6 hp₀ y hy
  have qv:c=ᶠ[nhds y] (fun z=>∑ k∈y3 (a7 - 1) (a7+1),q k z):=wE ((bG a7 a6.1 a6.2).mem_nhds hy)
    (l a7 a6 hp₀)
  have qT:gV c y=∑ k∈y3 (a7 - 1) (a7+1),∑ p∈a k,gV (zL k p) y:=by
   ext i
   have hv:(∑ k∈y3 (a7 - 1) (a7+1),∑ p∈a k,gV (zL k p) y) i=∑ k∈y3 (a7 - 1) (a7+1),∑ p∈a k,fderiv ℝ (zL k p) y (single 2 i 1):=by
    simp[gV]
   rw[hv];simp only[gV,qv.fderiv_eq];change fderiv ℝ (fun z=>∑ k∈y3 (a7 - 1) (a7+1),∑ p∈a k,zL k p z) y (single 2 i 1)=_;have q7:∀ k,DifferentiableAt ℝ (fun z=>∑ p∈a k,zL k p z) y:=fun k=>DifferentiableAt.fun_sum fun p _=>((s k p).differentiable b8).differentiableAt
   rw[fderiv_fun_sum fun k _=>q7 k,fT]
   refine vG rfl fun k _=>?_
   rw[fderiv_fun_sum fun p _=>((s k p).differentiable b8).differentiableAt,fT]
  have ql:∀ k p,‖gV (zL k p) y‖ ≤(zb k p.1 p.2).indicator (fun _=>(1:ℝ)) y*(Kr*(5:ℝ)^k):=by
   intro k p
   by_cases qO:y∈zb k p.1 p.2
   · simp[qO,qk k p y]
   · simp only[y1 qO,jF]
     suffices gV (zL k p) y=0 by simp[this]
     exact gj fun z=>(d k p y qO).symm▸(m k p z).1
  rw[qT];calc
   ‖∑ k∈y3 (a7 - 1) (a7+1),∑ p∈a k,gV (zL k p) y‖
   ≤∑ k∈y3 (a7 - 1) (a7+1),∑ p∈a k,‖gV (zL k p) y‖ :=(norm_sum_le _ _).trans (wS fun k _=>norm_sum_le _ _)
   _≤∑ k∈y3 (a7 - 1) (a7+1),4*(Kr*(5:ℝ)^k):=by
    refine wS fun k _=>?_
    calc
     (∑ p∈a k,‖gV (zL k p) y‖)
     ≤(∑ p∈a k,(zb k p.1 p.2).indicator (fun _=>(1:ℝ)) y)*(Kr*(5:ℝ)^k):=by
       rw[sum_mul];exact wS fun p _=>ql k p
     _≤4*(Kr*(5:ℝ)^k):=yN (qn k y) (uN (bf q3) (ao k).le)
   _≤60*Kr*(5:ℝ)^a7 :=by
    have qM:(y3 (a7 - 1) (a7+1)).card≤3:=by rw[Nat.card_Icc];omega
    have mc:∀ k∈y3 (a7 - 1) (a7+1),(5:ℝ)^k≤5*(5:ℝ)^a7 :=by
     intro k hk
     calc
      (5:ℝ)^k≤(5:ℝ)^(a7+1):=uM cV (fJ.mp hk).2
      _=5*(5:ℝ)^a7 :=by rw[gE,gG]
    calc
     (∑ k∈y3 (a7 - 1) (a7+1),4*(Kr*(5:ℝ)^k))
     ≤∑ _k∈y3 (a7 - 1) (a7+1),20*Kr*(5:ℝ)^a7 :=wS fun k hk=>by
        rw[←gY];exact(yM (mc k hk) (uN cd.le (bf q3))).trans (k1 (by ring))
     _=((y3 (a7 - 1) (a7+1)).card:ℝ)*(20*Kr*(5:ℝ)^a7):=by rw[vW,jB]
     _≤3*(20*Kr*(5:ℝ)^a7):=yN (by exact_mod_cast qM) (uN (uN (by norm_num) (bf q3)) (ao a7).le)
     _=60*Kr*(5:ℝ)^a7 :=by ring
 let b:ℕ→ℤ×ℤ→E2→ℝ:=fun k p x=>@ite ℝ (x∈za) (Classical.propDecidable _) (zL k p x/c x) 0
 have f:∀ k p,p∈a k→ IT za (b k p):=by
  intro k p hp;have qh:closure (zb k p.1 p.2)⊆za:=(qe k p hp).2.1
  have qY:tsupport (b k p)⊆closure (zb k p.1 p.2):=g4 (fun x hx=>yB (by
    by_contra qw
    apply Function.mem_support.mp hx;dsimp only[b];rw[d k p x qw,zero_div,ite_self])) jN
  have q8:ContDiff ℝ ∞ (b k p):=by
   rw[contDiff_iff_contDiffAt];intro x
   by_cases hx:x∈za
   · have qH:ContDiffOn ℝ ∞ (fun y=>zL k p y/c y) za:=(s k p).contDiffOn.div qj fun y hy=>(vX.trans_le (o y hy)).ne'
     have qv:b k p=ᶠ[nhds x] (fun y=>zL k p y/c y):=wE (zh.mem_nhds hx) fun y hy=>by
       dsimp only[b];exact if_pos hy
     exact(qH.contDiffAt (zh.mem_nhds hx)).congr_of_eventuallyEq qv
   · have qP:x∉closure (zb k p.1 p.2):=fun hm=>hx (qh hm)
     have qv:b k p=ᶠ[nhds x] 0:=wE (jN.isOpen_compl.mem_nhds qP) fun y hy=>by
       have qw:y∉zb k p.1 p.2:=fun hm=>hy (yB hm);dsimp only[b];rw[d k p y qw,zero_div,ite_self];rfl
     exact contDiffAt_const.congr_of_eventuallyEq qv
  have qK:IsCompact (tsupport (b k p)):=IsCompact.of_isClosed_subset
    (zQ.isCompact_closure.of_isClosed_subset jN
     (qh.trans yB))
    (uP _) qY
  exact⟨q8,qK,qY.trans qh⟩
 have r:∀ k p,p∈a k→∀ x∈za,0≤ b k p x∧b k p x≤1:=by
  intro k p _ x hx;dsimp only[b];rw[if_pos hx];have qQ:=o x hx;have c0:0< c x:=vX.trans_le qQ;exact⟨div_nonneg (m k p x).1 c0.le,jX ((m k p x).2.trans qQ) c0.le⟩
 have e:∀ k p x,x∉zb k p.1 p.2→ b k p x=0:=by intro k p x hx;dsimp only[b];rw[d k p x hx,zero_div,ite_self]
 have w:∀ k p,p∈a k→∀ x∈za,‖gV (b k p) x‖≤ qc*(5:ℝ)^k:=by
  intro k p hp x hx
  by_cases qz:x∈zb k p.1 p.2
  · have qQ:=o x hx
    have qv:b k p=ᶠ[nhds x] (fun y=>zL k p y/c y):=wE (zh.mem_nhds hx) fun y hy=>by
      dsimp only[b];exact if_pos hy
    have q2:DifferentiableAt ℝ (zL k p) x:=((s k p).differentiable b8).differentiableAt;have q1:DifferentiableAt ℝ c x:=(qj.contDiffAt (zh.mem_nhds hx)).differentiableAt b8;have qT:gV (b k p) x=(c x)⁻¹•gV (zL k p) x -
     (zL k p x/(c x)^2)•gV c x:=by
     ext i;simp only[gV,qv.fderiv_eq,uV,PiLp.sub_apply,PiLp.smul_apply,jK]
     have q0:c x≠0:=(vX.trans_le qQ).ne';have g0:HasDerivAt (fun t:ℝ=>x+t•single 2 i (1:ℝ)) (single 2 i (1:ℝ)) 0:=by simpa using ((hasDerivAt_id (0:ℝ)).smul_const (single 2 i (1:ℝ))).const_add x
     have D{h:E2→ℝ}(dh:DifferentiableAt ℝ h x):HasDerivAt (fun t:ℝ=>h (x+t•single 2 i (1:ℝ))) (fderiv ℝ h x (single 2 i 1)) 0:=(show HasFDerivAt h (fderiv ℝ h x) (x+(0:ℝ)•single 2 i (1:ℝ)) by simpa using dh.hasFDerivAt).comp_hasDerivAt 0 g0;have qZ:=(D q2).mul ((D q1).inv (by simpa using q0));change (fderiv ℝ (zL k p*c⁻¹) x) (single 2 i 1)=_;rw[(D (q2.mul (q1.inv q0))).unique qZ];simp only[Pi.inv_apply,zero_smul,v7,uV];ring
    rw[qT];have h1:‖(c x)⁻¹•gV (zL k p) x‖≤ Kr*(5:ℝ)^k:=by
     rw[jH,j9,uO (bz (uZ.trans qQ))];calc
      (c x)⁻¹*‖gV (zL k p) x‖
      ≤1*(Kr*(5:ℝ)^k):=mul_le_mul (f8 qQ)
        (qk k p x) (yK _) uZ
      _=_:=g7 _
    have qC:0≤ zL k p x:=(m k p x).1;have h2:‖(zL k p x/(c x)^2)•gV c x‖ ≤60*Kr*(5:ℝ)^k:=by
     rw[jH,j9,uO (div_nonneg qC (v8 _))];have hq:zL k p x/(c x)^2≤1:=jX ((m k p x).2.trans (uA qQ)) (v8 _);calc
      (zL k p x/(c x)^2)*‖gV c x‖
      ≤1*(60*Kr*(5:ℝ)^k):=mul_le_mul hq (qo k p hp x qz) (yK _) uZ
      _=_:=g7 _
    calc
     ‖(c x)⁻¹•gV (zL k p) x -
      (zL k p x/(c x)^2)•gV c x‖
     ≤_:=norm_sub_le _ _
     _≤ Kr*(5:ℝ)^k+60*Kr*(5:ℝ)^k:=gX h1 h2
     _=qc*(5:ℝ)^k:=by simp only[qc];ring
  · suffices gV (b k p) x=0 by
     rw[this,norm_zero];exact uN (uN (by norm_num) (bf q3)) (ao k).le
    exact gj fun z=>by rw[e k p x qz];by_cases hz:z∈za<;>[exact (r k p hp z hz).1;simp only[b,if_neg hz,le_rfl]]
 have g:∀ a7 a6,a6∈a a7→∀ y∈zb a7 a6.1 a6.2,(∑ k∈y3 (a7 - 1) (a7+1),∑ p∈a k,b k p y)=1:=by
  intro a7 a6 hp₀ y hy;have qW:y∈za:=yB.trans (qe a7 a6 hp₀).2.1 hy
  have qE:(∑ k∈y3 (a7 - 1) (a7+1),∑ p∈a k,b k p y)=(∑ k∈y3 (a7 - 1) (a7+1),∑ p∈a k,zL k p y)/c y:=by
   simp_rw[ySV]
   exact vG rfl fun k _=>vG rfl fun p _=>by
    dsimp only[b];exact if_pos qW
  rw[qE];have hw:c y=∑ k∈y3 (a7 - 1) (a7+1),∑ p∈a k,zL k p y:=l a7 a6 hp₀ y hy;rw[←hw];exact div_self (vX.trans_le (o y qW)).ne'
 let qI:(k:ℕ)→ℤ×ℤ→ℝ:=fun k p=>zl u (k-1) (qs k p)
 let qm:E2→ℝ:=fun x=>∑' k:ℕ,∑ p∈a k,qI k p*b k p x
 have qb:∀ a7 a6,a6∈a a7→∀ y∈zb a7 a6.1 a6.2,qm y=∑ k∈y3 (a7 - 1) (a7+1),∑ p∈a k,qI k p*b k p y:=by
  intro a7 a6 hp₀ y hy
  refine tsum_eq_sum fun k hk=>vZ fun p hp=>?_
  have qw:y∉zb k p.1 p.2:=fun hyk=>hk (by
   have hs:=qa k p a7 a6 hp hp₀ ⟨y,hyk,hy⟩;exact fJ.mpr (by omega))
  rw[e k p y qw,gU]
 have qx:ContDiffOn ℝ ∞ qm za:=by
  intro x hx;obtain⟨a7,a6,hp₀,qz⟩:=qf x hx
  have qL:ContDiff ℝ ∞ (fun y=>∑ k∈y3 (a7 - 1) (a7+1),∑ p∈a k,qI k p*b k p y):=ContDiff.sum fun k _=>ContDiff.sum fun p hp=>uE.mul (f k p hp).1
  have qv:qm=ᶠ[nhds x] _:=wE ((bG a7 a6.1 a6.2).mem_nhds qz)
    (qb a7 a6 hp₀)
  exact(qL.contDiffAt.congr_of_eventuallyEq qv).contDiffWithinAt
 obtain⟨E,jp,jm,jo,cellGradMaj,hmaj_s,hpair_step⟩:=sk a qs v qq
  Kr qc ar qX qe qf qp qi qr
  q3 rfl rfl u qB b f r e
  w g qm qb qx
 refine⟨E,sl a qs qt v qc qe qf qa
  qn qp qA ((by norm_num:(1:ℝ)≤61*1).trans (yM q3 (by norm_num))) u E (hdev_all u).1 cellGradMaj hmaj_s hpair_step b f r
  e w g qm jp qb,jm,jo⟩⟩
def se:pL (IsOpen zj∧IsBounded zj∧zj.Nonempty∧frontier zj=frontier ((closure zj)ᶜ)∧∃(Ψ:SR zj 1→ℕ→ℝ) (K:ℝ),1≤ K∧∀ U V:SR zj 1,Summable (fun n:ℕ=>|Ψ U n - Ψ V n|)∧tD U V/K≤(∑' n:ℕ,|Ψ U n - Ψ V n|)∧(∑' n:ℕ,|Ψ U n - Ψ V n|)≤ K*tD U V):=⟨by
 obtain⟨cZ,fp,bm,m5,_,_,cx,cy,r,isoBox,hr,heq,hiso⟩:=zH.1
 refine⟨cZ,fp,bm,m5,?_⟩
 obtain⟨aE,bj,h0,hpos⟩:=oT.1;obtain⟨ar,aH,hext⟩:=sj.1
 obtain⟨Ψ,_,_,hΨ⟩:=z5 zh zQ
  zD aE ar bj aH oU sh h0 hpos hext
  cx cy r hr zj heq isoBox hiso
 set K:=max (2*aE) (2*ar);have hK:1≤ K:=(gF bj (le_mul_of_one_le_left (uZ.trans bj) er)).trans (uF _ _)
 refine⟨Ψ,K,hK,fun U V=>?_⟩
 obtain⟨hs,b,c⟩:=hΨ U V;have a:0≤ tD U V:=ns cZ U V
 refine⟨hs,?_,c.trans (yN (uF _ _) a)⟩
 exact(div_le_div_of_nonneg_left a (mul_pos aV (vX.trans_le aH)) (uR _ _)).trans b⟩
def sf:pL (¬ ∃(H:SR ((closure zj)ᶜ) 1→ SR zj 1) (L:ℝ),1≤ L∧∀ bu bt:SR ((closure zj)ᶜ) 1,tD bu bt/L≤ tD (H bu) (H bt)∧tD (H bu) (H bt)≤ L*tD bu bt):=⟨by
 rintro⟨H,L,hL,hH⟩;obtain⟨_,_,_,_,hlow_half,hseg_disj,_⟩:=zH.1;obtain⟨_,_,_,_,Ψ,K,hK,hΨ⟩:=se.1
 obtain⟨W,dp,oV,hW⟩:=zU.1 ((closure zj)ᶜ)
   jN.isOpen_compl hlow_half hseg_disj
 refine z3.1 (fun s=>Ψ (H (W s))) ((K*L)⁻¹) (K*L*dp)
  (inv_pos.mpr (mul_pos (vX.trans_le hK) (vX.trans_le hL))) (fun s t=>(hΨ (H (W s)) (H (W t))).1) (fun s t=>?_) (fun s t=>?_)
 · have h1:=(hW s t).1
   have h2:=(hH (W s) (W t)).1;have h3:=(hΨ (H (W s)) (H (W t))).2.1;calc
    (K*L)⁻¹*zs s t
    =(zs s t/L)/K:=by rw[div_div,gG L K,uV,gG]
    _≤(tD (W s) (W t)/L)/K:=yD (yD h1 (bf hL)) (bf hK)
    _≤ tD (H (W s)) (H (W t))/K:=yD h2 (bf hK)
    _≤_:=h3
 · calc
    (∑' n:ℕ,|Ψ (H (W s)) n - Ψ (H (W t)) n|)
    ≤ K*tD (H (W s)) (H (W t)):=(hΨ (H (W s)) (H (W t))).2.2
    _≤ K*(L*tD (W s) (W t)):=yM (hH (W s) (W t)).2 (bf hK)
    _≤ K*(L*(dp*zs s t)):=yM (yM (hW s t).2 (bf hL)) (bf hK)
    _=K*L*dp*zs s t:=by ring⟩
lemma zbl:¬(∀(n:ℕ) (p:ℝ≥0∞) (Ω:Set (EuclideanSpace ℝ (Fin n))),0< n→1≤ p→ p < ⊤→ IsOpen Ω→ IsBounded Ω → frontier Ω=frontier ((closure Ω)ᶜ)→∃(F:SR Ω p→ SR ((closure Ω)ᶜ) p) (L:ℝ),1≤ L∧(∀ u v,tD u v/L≤ tD (F u) (F v)∧tD (F u) (F v)≤ L*tD u v)∧(∀ w,∃ u,tD (F u) w=0)):=by
 intro jd
 obtain⟨cZ,fp,_,m5,_⟩:=zH.1;have a:IsOpen ((closure zj)ᶜ):=jN.isOpen_compl
 obtain⟨F,L,hL,hF,cu⟩:=jd 2 1 zj (vK 1) le_rfl ENNReal.one_lt_top cZ fp m5
 refine sf.1
  ⟨fun w=>Classical.choose (cu w),L,hL,fun bu bt=>?_⟩
 set b9 :=Classical.choose (cu bu);set aN :=Classical.choose (cu bt);have hz₁:tD (F b9) bu=0:=Classical.choose_spec (cu bu);have hz₂:tD (F aN) bt=0:=Classical.choose_spec (cu bt);have b:tD (F b9) (F aN)=tD bu bt :=by
  have h1:tD (F b9) (F aN)≤ tD bu bt:=(zM a le_rfl ENNReal.one_lt_top (F b9) bu (F aN)).trans (by rw[hz₁,gZ];exact(zM a le_rfl ENNReal.one_lt_top bu bt (F aN)).trans (by rw[nq a bt (F aN),hz₂,v7]));have h2:tD bu bt≤ tD (F b9) (F aN):=(zM a le_rfl ENNReal.one_lt_top bu (F b9) bt).trans (by rw[nq a bu (F b9),hz₁,gZ];exact(zM a le_rfl ENNReal.one_lt_top (F b9) (F aN) bt).trans (by rw[hz₂,v7]));exact gD h1 h2
 constructor
 · rw[jG (vX.trans_le hL),←b]
   have h:=(hF b9 aN).2;rwa[gG] at h
 · have h:=(hF b9 aN).1
   rw[b,jG (vX.trans_le hL),gG] at h;exact h
end
end MP
theorem OMA.disproof:¬ (type_of% @OMA.S_mo_216128.main) := MP.zbl
