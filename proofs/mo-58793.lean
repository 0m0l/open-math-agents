import OMAStatements.S_mo_58793
open scoped ComplexConjugate
open Real (pi sqrt cos sin smoothTransition)
open Complex (normSq exp)
namespace P
noncomputable section
open scoped ContDiff
abbrev cK:=@continuous_const
abbrev cF:=@continuous_fst
abbrev cS:=@continuous_snd
abbrev cI:=@continuous_id
abbrev cU:=@continuous_pi
abbrev cQ:=@Real.continuous_sqrt
abbrev dK:=@contDiff_const
abbrev dI:=@contDiff_id
abbrev dP:=@contDiff_pi
abbrev dA:=@contDiff_iff_contDiffAt
abbrev aK:=@contDiffAt_const
abbrev aI:=@contDiffAt_id
abbrev cD:=@ContDiffAt.comp
abbrev mA:=@Matrix.mul_apply
abbrev mT:=@Matrix.transpose_apply
abbrev mD:=@Matrix.add_apply
abbrev mS:=@Matrix.sub_apply
abbrev mM:=@Matrix.smul_apply
abbrev mC:=@Matrix.mul_assoc
abbrev mX:=@Matrix.transpose_mul
abbrev mO:=@Matrix.one_apply
abbrev mDM:=@Matrix.det_mul
abbrev mDT:=@Matrix.det_transpose
abbrev mTA:=@Matrix.trace_add
abbrev mTS:=@Matrix.trace_sub
abbrev mTM:=@Matrix.trace_smul
abbrev mTT:=@Matrix.trace_transpose
abbrev mTO:=@Matrix.trace_one
abbrev m2T:=@Matrix.transpose_transpose
abbrev m1R:=@Matrix.mul_one
abbrev m1L:=@Matrix.one_mul
abbrev mSM:=@Matrix.smul_mul
abbrev mMS:=@Matrix.mul_smul
abbrev mVV:=@Matrix.mulVec_mulVec
abbrev m1V:=@Matrix.one_mulVec
abbrev f3:=@Fin.sum_univ_three
abbrev f4:=@Fin.sum_univ_four
abbrev f8:=@Fin.sum_univ_eight
abbrev cZ:=@Matrix.cons_val_zero
abbrev cO:=@Matrix.cons_val_one
abbrev cW:=@Matrix.cons_val_two
abbrev cH:=@Matrix.head_cons
abbrev cL:=@Matrix.tail_cons
abbrev sP:=@Real.sqrt_pos
abbrev sN:=@Real.sqrt_nonneg
abbrev sQ:=@Real.sq_sqrt
abbrev sM:=@Real.mul_self_sqrt
abbrev pP:=@Real.pi_pos
abbrev cQ2:=@Real.cos_sq_add_sin_sq
abbrev cF4:=@Real.cos_pi_div_four
abbrev sF4:=@Real.sin_pi_div_four
abbrev sT1:=@Real.smoothTransition.one_of_one_le
abbrev sT0:=@Real.smoothTransition.zero_of_nonpos
abbrev nC:=@Complex.normSq_conj
abbrev cN:=@Complex.normSq_apply
abbrev nR:=@Complex.normSq_ofReal
abbrev nN:=@Complex.normSq_nonneg
abbrev mJ:=@Complex.mul_conj
abbrev eR:=@Complex.exp_ofReal_mul_I_re
abbrev eI:=@Complex.exp_ofReal_mul_I_im
abbrev eA:=@Complex.exp_add
abbrev oRe:=@Complex.ofReal_re
abbrev oIm:=@Complex.ofReal_im
abbrev cSt:=@Complex.conj_ofReal
abbrev nM:=@Nat.mul_mod_right
abbrev pE:=@Prod.ext
abbrev pN:=@Pi.single_eq_of_ne
abbrev gA:=@congr_arg
abbrev gF:=@congr_fun
abbrev cP:=@continuous_apply
abbrev sE:=@Finset.sum_eq_single
abbrev mU:=@Finset.mem_univ
abbrev sG:=@Finset.sum_congr
abbrev sL:=@Finset.single_le_sum
abbrev eM:=@Filter.eventually_of_mem
abbrev iD:=@intervalIntegral.integral_eq_sub_of_hasDerivAt
abbrev cSum:=@ContDiffAt.sum
abbrev dSum:=@ContDiff.sum
abbrev oR1:=@Complex.ofReal_one
abbrev cP2:=@Real.cos_pi_div_two
abbrev sP2:=@Real.sin_pi_div_two
abbrev mTC:=@Matrix.trace_mul_cycle
abbrev fUN:=@Function.update_of_ne
abbrev fIS:=@Function.iterate_succ_apply'
abbrev fIA:=@Function.iterate_add_apply
abbrev rAS:=@Real.contDiffAt_sqrt
abbrev mD3:=@Matrix.det_fin_three
abbrev fMS:=@Finset.mem_singleton
abbrev fMR:=@Finset.mem_range
abbrev fMI:=@Finset.mem_image
abbrev fMU:=@Finset.mem_union
abbrev eNM:=@Complex.exp_nat_mul
abbrev e2P:=@Complex.exp_two_pi_mul_I
abbrev uIC:=@Set.uIcc_of_le
abbrev fML:=@Finset.mul_sum
abbrev cMR:=@Complex.mul_re
abbrev cMI:=@Complex.mul_im
abbrev cCS:=@Classical.choose_spec
abbrev cJ (x:ℂ):=Complex.conjCLE.contDiff.contDiffAt (n:=∞) (x:=x)
abbrev oR:=Complex.ofRealCLM.contDiff (n:=∞)
abbrev rM:=Complex.reCLM.contDiff (n:=∞)
abbrev iM:=Complex.imCLM.contDiff (n:=∞)
abbrev rK:=Real.contDiff_cos (n:=∞)
abbrev rS:=Real.contDiff_sin (n:=∞)
abbrev nT:=Complex.continuous_normSq
abbrev p3 (i:Fin 3):=ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) i
abbrev pC (i:Fin 2):=ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 2=>ℂ) i
end
end P
noncomputable section
namespace P.L
open P
open scoped Manifold ContDiff Topology Classical
open Set hiding pi
open OMA.S_mo_58793
def ζ : ℂ:=exp (2*pi*Complex.I/7)
def qhk (m:ℕ):ℂ:=ζ ^ m
lemma qeU:qhk 0=1:=pow_zero ζ
lemma qfw (a b:ℕ):qhk (a+b)=qhk a*qhk b:=
 pow_add ζ a b
lemma qfx (a b:ℕ):qhk (a*b)=(qhk a)^b:=
 pow_mul ζ a b
lemma qdI (m:ℕ) :
 qhk m=exp ((2*pi*(m:ℝ)/7:ℝ)*Complex.I):=by
 unfold qhk ζ;rw[<- eNM];congr 1;push_cast;ring
lemma qed:qhk 7=1:=by
 rw[qdI];have h:((2*pi*((7:ℕ):ℝ)/7:ℝ):ℂ)*Complex.I=2*pi*Complex.I:=by push_cast;ring
 rw[h];exact e2P
lemma qfy (m:ℕ):qhk (m % 7)=qhk m:=by
 conv_rhs=>rw[<- Nat.div_add_mod m 7]
 rw[qfw,qfx,qed,one_pow,one_mul]
lemma qE (θ : ℝ) :
 normSq (exp ((θ : ℂ)*Complex.I))=1:=by
 rw[cN,eR,eI,<- sq,<- sq,cQ2]
lemma qdJ (m:ℕ):normSq (qhk m)=1:=by
 rw[qdI];exact qE (2*pi*(m:ℝ)/7)
lemma qeV (m:ℕ) : ‖qhk m‖ = 1:=by
 have h1 : ‖qhk m‖ ^ 2=1:=by rw[<- Complex.normSq_eq_norm_sq,qdJ]
 have h2:0 <= ‖qhk m‖:=norm_nonneg _;nlinarith
lemma qdh (m:ℕ):qhk m≠0:=by
 intro h
 have:=qeV m
 rw[h,norm_zero] at this;norm_num at this
lemma qf5 (m:ℕ):(qhk m).re=cos (2*pi*(m:ℝ)/7):=by rw[qdI,eR]
lemma qck {m:ℕ} (hm:m % 7≠0) :
 (qhk m).re<=cos (2*pi/7):=by
 rw[<- qfy m,qf5];have hpi:0 < pi:=pP;have hlt:m % 7 < 7:=Nat.mod_lt m (by omega)
 interval_cases h:m % 7
 {exact absurd rfl hm}
 {have h1:(2*pi*((1:ℕ):ℝ)/7)=2*pi/7:=by push_cast;ring
  rw[h1]}
 {exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by push_cast;linarith) (by push_cast;linarith)}
 {exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by push_cast;linarith) (by push_cast;linarith)}
 {have h4:(2*pi*((4:ℕ):ℝ)/7)=2*pi-6*pi/7:=by push_cast;ring
  rw[h4,Real.cos_two_pi_sub];exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)}
 {have h5:(2*pi*((5:ℕ):ℝ)/7)=2*pi-4*pi/7:=by push_cast;ring
  rw[h5,Real.cos_two_pi_sub];exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)}
 {have h6:(2*pi*((6:ℕ):ℝ)/7)=2*pi-2*pi/7:=by push_cast;ring
  rw[h6,Real.cos_two_pi_sub]}
lemma qbR {m:ℕ}:qhk m=1↔m % 7=0:=by
 constructor
 {intro h
  by_contra hne
  have hle:=qck hne;rw[h,Complex.one_re] at hle
  have hlt:cos (2*pi/7) < cos 0:=
   Real.strictAntiOn_cos ⟨le_refl 0,by linarith [pP]⟩
    ⟨by linarith [pP],by linarith [pP]⟩ (by linarith [pP])
  rw[Real.cos_zero] at hlt;linarith}
 {intro h;rw[<- qfy m,h,qeU]}
lemma qc {u:ℂ} (hu:u^7=1) :
    ∃ r:Fin 7,u=qhk r.val:=by
  have hne:u≠0:=by intro h0;rw[h0,zero_pow (by norm_num)] at hu;exact zero_ne_one hu
  have hdh : ‖u‖ = 1:=by
    have h7 : ‖u‖ ^ 7=1:=by rw[<- norm_pow,hu,norm_one]
    have hnn:0 <= ‖u‖:=norm_nonneg u
    by_contra hjv
    rcases lt_or_gt_of_ne hjv with hlt | hgt
    {have : ‖u‖ ^ 7 < 1^7:=pow_lt_pow_left₀ hlt hnn (by norm_num);linarith}
    {have:1^7 < ‖u‖ ^ 7:=pow_lt_pow_left₀ hgt zero_le_one (by norm_num)
     linarith}
  have hbN:u=exp (u.arg*Complex.I):=by
    have h:=Complex.norm_mul_exp_arg_mul_I u;rw[hdh,oR1,one_mul] at h;exact h.symm
  have hmM:exp ((7*u.arg:ℝ)*Complex.I)=1:=by
    calc exp ((7*u.arg:ℝ)*Complex.I)
        = exp ((7:ℕ)*(u.arg*Complex.I)):=by congr 1;push_cast;ring
      _=(exp (u.arg*Complex.I))^7:=eNM _ 7
      _=u^7:=by rw[<- hbN]
      _=1:=hu
  rw[Complex.exp_eq_one_iff] at hmM;rcases hmM with ⟨k,hk⟩
  have hcP:7*u.arg=(k:ℝ)*(2*pi):=by
    have him:=gA Complex.im hk;simp[cMI,cMR] at him;linarith
  have huo:(k % 7).toNat < 7:=by
    have h1:0<=k % 7:=Int.emod_nonneg k (by omega);have h2:k % 7 < 7:=Int.emod_lt_of_pos k (by omega);omega
  refine ⟨⟨(k % 7).toNat,huo⟩,?_⟩
  rw[hbN,qdI];rw[Complex.exp_eq_exp_iff_exists_int]
  refine ⟨k/7,?_⟩
  have hsZ:(k:ℝ)=7*((k/7:ℤ):ℝ)+((k % 7).toNat:ℝ):=by
    have h1:0<=k % 7:=Int.emod_nonneg k (by omega);have h3:((k % 7).toNat:ℤ)=k % 7:=Int.toNat_of_nonneg h1;have h2:k=7*(k/7)+((k % 7).toNat:ℤ):=by omega
    exact_mod_cast h2
  have harg':u.arg=2*pi*((k % 7).toNat:ℝ)/7+((k/7:ℤ):ℝ)*(2*pi):=by
    have hbb:7*u.arg=(7*((k/7:ℤ):ℝ)+((k % 7).toNat:ℝ))*(2*pi):=by rw[<- hsZ];exact hcP
    linarith
  have hC:(u.arg:ℂ)=((2*pi*((k % 7).toNat:ℝ)/7:ℝ):ℂ) + ((k/7:ℤ):ℂ)*(2*pi:ℂ):=by exact_mod_cast harg'
  rw[hC];ring
abbrev S5:={ z:Fin 3->ℂ // ∑ k:Fin 3,normSq (z k)=1 }
abbrev qhC:=S5 × ℂ × ℝ
def wt:Fin 3->ℕ:=![1,2,4]
def qie:Fin 3->ℕ:=![1,4,2]
lemma qeW (k:Fin 3):(wt k*qie k) % 7=1:=by fin_cases k<;>rfl
lemma qdK {k:Fin 3} {a:ℕ} (h:(a*wt k) % 7=0):a % 7=0:=by fin_cases k<;>simp[wt] at h ⊢<;>omega
def qif (m:ℕ) (z:Fin 3->ℂ):Fin 3->ℂ:=
 fun k=>qhk (m*wt k)*z k
lemma qf6 (z:Fin 3->ℂ):qif 0 z=z:=by ext k;simp[qif,qeU]
lemma qgu (a b:ℕ) (z:Fin 3->ℂ) :
 qif (a+b) z=qif a (qif b z):=by
 ext k;simp only[qif,add_mul,qfw,mul_assoc]
lemma qgv (m:ℕ) (z:Fin 3->ℂ):qif (m % 7) z=qif m z:=by
 ext k;simp only[qif];have h:(m % 7*wt k) % 7=(m*wt k) % 7:=by rw[Nat.mul_mod,Nat.mod_mod,<- Nat.mul_mod]
 rw[<- qfy (m % 7*wt k),h,qfy]
lemma qeX (m:ℕ) (z:Fin 3->ℂ) (k:Fin 3) :
 normSq (qif m z k)=normSq (z k):=by
 simp[qif,map_mul,qdJ]
def qig (m:ℕ) (z:S5):S5:=
 ⟨qif m z.1,by
  simpa[qeX] using z.2⟩
def qih (m:ℕ) (p:qhC):qhC:=
 (qig m p.1,qhk m*p.2.1,p.2.2)
lemma qf7 (p:qhC):qih 0 p=p:=by
 rcases p with ⟨z,v,t⟩;simp only[qih,qig,qf6,qeU,one_mul]
lemma qgw (a b:ℕ) (p:qhC):qih (a+b) p=qih a (qih b p):=by
 rcases p with ⟨z,v,t⟩;simp only[qih,qig,qgu,qfw,mul_assoc]
lemma qgx (m:ℕ) (p:qhC):qih (m % 7) p=qih m p:=by
 rcases p with ⟨z,v,t⟩;simp only[qih,qig,qgv,qfy]
lemma qgy (m:ℕ) (p:qhC):qih (7-m % 7) (qih m p)=p:=by
 rw[<- qgw,<- qgx];have hlt:m % 7 < 7:=Nat.mod_lt m (by omega);have h:(7-m % 7+m) % 7=0:=by omega
 rw[h,qf7]
lemma qcM (m:ℕ):Continuous (qif m):=by
 rw[continuous_pi_iff];intro k;exact cK.mul (cP k)
lemma qcN (m:ℕ):Continuous (qig m):=
 ((qcM m).comp continuous_subtype_val).subtype_mk _
lemma qcO (m:ℕ):Continuous (qih m):=
 ((qcN m).comp cF).prodMk
  ((cK.mul (cF.comp cS)).prodMk (cS.comp cS))
def qf8 (m:ℕ):qhC ≃ₜ qhC where
 toFun:=qih m
 invFun:=qih (7-m % 7)
 left_inv:=qgy m
 right_inv p:=by
  rw[<- qgw,<- qgx];have hlt:m % 7 < 7:=Nat.mod_lt m (by omega);have h:(m+(7-m % 7)) % 7=0:=by omega
  rw[h,qf7]
 continuous_toFun:=qcO m
 continuous_invFun:=qcO (7-m % 7)
lemma qf9 {m:ℕ} {z:S5} (h:qig m z=z):m % 7=0:=by
 have hbv : ∑ k:Fin 3,normSq (z.1 k)=1:=z.2
 have hex:∃ k:Fin 3,z.1 k≠0:=by
  by_contra hall
  push Not at hall;have : ∑ k:Fin 3,normSq (z.1 k)=0:=by apply Finset.sum_eq_zero;intro k _;simp[hall k]
  linarith
 rcases hex with ⟨k,hk⟩
 have hzk:qhk (m*wt k)*z.1 k=z.1 k:=by
  have:=gF (gA Subtype.val h) k
  simpa[qig,qif] using this
 have hzp:qhk (m*wt k)=1:=
  mul_right_cancel₀ hk (by simpa[one_mul] using hzk)
 rw[qbR] at hzp;exact qdK hzp
def qii (p q:qhC):Prop:=∃ m:Fin 7,qih m.val p=q
def qg1:Setoid qhC where
 r:=qii
 iseqv:=
  {refl:=fun p=>⟨⟨0,by omega⟩,qf7 p⟩
   symm:=fun {p q} ⟨m,hm⟩ =>
    ⟨⟨(7-m.val) % 7,Nat.mod_lt _ (by omega)⟩,by
     rw[qgx,<- hm,<- qgw,<- qgx]
     have:(7-m.val+m.val) % 7=0:=by omega
     rw[this,qf7]⟩
   trans:=fun {p q r} ⟨m₁,hm₁⟩ ⟨m₂,hm₂⟩ =>
    ⟨⟨(m₂.val+m₁.val) % 7,Nat.mod_lt _ (by omega)⟩,by
     rw[qgx,qgw,hm₁,hm₂]⟩ }
def M:Type:=Quotient qg1
instance instTopologicalSpaceM:TopologicalSpace M:=
 instTopologicalSpaceQuotient
def qM:qhC->M:=Quotient.mk qg1
lemma qgz (p q:qhC):qM p=qM q↔∃ m:Fin 7,qih m.val p=q:=
 Quotient.eq
lemma qg2 (m:ℕ) (p:qhC):qM (qih m p)=qM p:=by
 symm
 rw[qgz];exact ⟨⟨m % 7,Nat.mod_lt m (by omega)⟩,qgx m p⟩
lemma qee:Continuous qM:=continuous_quot_mk
lemma qef:Function.Surjective qM:=Quot.exists_rep
lemma qcl (U:Set qhC) :
 qM ⁻¹' (qM '' U) = ⋃ m:Fin 7,qih m.val '' U:=by
 ext p;simp only[mem_preimage,mem_image,mem_iUnion];constructor
 {rintro ⟨q,hqU,hqp⟩;rw[qgz] at hqp;rcases hqp with ⟨m,hm⟩;exact ⟨m,q,hqU,hm⟩}
 {rintro ⟨m,q,hqU,hm⟩
  refine ⟨q,hqU,?_⟩
  rw[<- hm,qg2]}
lemma qeY:IsOpenMap qM:=by
 intro U hU;change IsOpen (qM ⁻¹' (qM '' U));rw[qcl];exact isOpen_iUnion fun m=>(qf8 m.val).isOpenMap U hU
lemma t2Space_M:T2Space M:=by
 refine ⟨fun x y hxy=>?_⟩
 rcases qef x with ⟨p,rfl⟩;rcases qef y with ⟨q,rfl⟩
 have hne:∀ m:Fin 7,qih m.val p≠q:=by
  intro m hm;apply hxy;rw[qgz];exact ⟨m,hm⟩
 have hxk:∀ m:Fin 7,∃ U V:Set qhC,IsOpen U/\IsOpen V/\qih m.val p∈U/\q∈V/\Disjoint U V:=
  fun m=>t2_separation (hne m)
 choose U V hUo hVo hpU hqV hdisj using hxk;let W₁ : Set qhC:=⋂ m:Fin 7,qih m.val ⁻¹' U m;let W₂ : Set qhC:=⋂ m:Fin 7,V m;have hW₁o:IsOpen W₁:=isOpen_iInter_of_finite fun m=>(hUo m).preimage (qcO m.val);have hW₂o:IsOpen W₂:=isOpen_iInter_of_finite hVo;have hpW₁ : p∈W₁:=mem_iInter.mpr fun m=>hpU m;have hqW₂ : q∈W₂:=mem_iInter.mpr fun m=>hqV m
 refine ⟨qM '' W₁,qM '' W₂,qeY _ hW₁o,qeY _ hW₂o,⟨p,hpW₁,rfl⟩,⟨q,hqW₂,rfl⟩,?_⟩
 rw[Set.disjoint_left];rintro _ ⟨p',hp',rfl⟩ ⟨q',hq',hqp⟩;have hqp':qM p'=qM q':=hqp.symm;rw[qgz] at hqp';rcases hqp' with ⟨m,hm⟩;have h1:qih m.val p'∈U m:=(mem_iInter.mp hp' m);have h2:q'∈V m:=(mem_iInter.mp hq' m);rw[hm] at h1;exact Set.disjoint_left.mp (hdisj m) h1 h2
lemma secondCountable_M:SecondCountableTopology M:=by
 have hiY:=TopologicalSpace.exists_countable_basis qhC;rcases hiY with ⟨B,hBc,_,hl0⟩
 have hpO:TopologicalSpace.IsTopologicalBasis (image qM '' B):=by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  {rintro _ ⟨b,hb,rfl⟩;exact qeY _ (hl0.isOpen hb)}
  {intro x U hxU hUo
   rcases qef x with ⟨p,rfl⟩;have heN:IsOpen (qM ⁻¹' U):=hUo.preimage qee;rcases hl0.exists_subset_of_mem_open hxU heN with ⟨b,hbB,hpb,hwB⟩
   refine ⟨qM '' b,⟨b,hbB,rfl⟩,⟨p,hpb,rfl⟩,?_⟩
   rintro _ ⟨r,hrb,rfl⟩;exact hwB hrb}
 exact ⟨⟨image qM '' B,hBc.image _,hpO.eq_generateFrom⟩⟩
def α0 (b:Bool):ℝ:=if b then 0 else pi/7
def qg3 (b:Bool) (z:ℂ):ℂ:=
 z*exp (-(α0 b:ℂ)*Complex.I)
lemma qdi (b:Bool) (z:ℂ):normSq (qg3 b z)=normSq z:=by
 simp only[qg3,map_mul]
 have h:normSq (exp (-(α0 b:ℂ)*Complex.I))=1:=by
  have:(-(α0 b:ℂ)*Complex.I)=((-α0 b:ℝ):ℂ)*Complex.I:=by push_cast;ring
  rw[this,qE]
 rw[h,mul_one]
lemma qeg (b:Bool) (z:ℂ) : ‖qg3 b z‖ = ‖z‖:=by
 have h1 : ‖qg3 b z‖ ^ 2 = ‖z‖ ^ 2:=by rw[<- Complex.normSq_eq_norm_sq,<- Complex.normSq_eq_norm_sq,qdi]
 nlinarith [norm_nonneg (qg3 b z),norm_nonneg z]
def qgA (w:ℂ):Prop:=
 0 < w.re/\-(pi/7) < Real.arctan (w.im/w.re)/\Real.arctan (w.im/w.re) < pi/7
def qg4 (k:Fin 3) (b:Bool) (z:Fin 3->ℂ):Prop:=
 qgA (qg3 b (z k))
lemma qcP:IsOpen { w:ℂ | qgA w }:=by
 have h1:IsOpen { w:ℂ | 0 < w.re }:=isOpen_lt cK Complex.continuous_re
 have h2:ContinuousOn (fun w:ℂ=>Real.arctan (w.im/w.re)) { w:ℂ | 0 < w.re }:=by
  refine Real.continuous_arctan.comp_continuousOn ?_
  exact Complex.continuous_im.continuousOn.div Complex.continuous_re.continuousOn
   (fun w hw=>ne_of_gt hw)
 have h3:IsOpen ({ w:ℂ | 0 < w.re } ∩ (fun w:ℂ=>Real.arctan (w.im/w.re)) ⁻¹' Ioo (-(pi/7)) (pi/7)):=
  h2.isOpen_inter_preimage h1 isOpen_Ioo
 convert h3 using 1
 ext w;simp[qgA,mem_Ioo]
lemma qdj (k:Fin 3) (b:Bool):IsOpen { p:qhC | qg4 k b p.1.1 }:=by
 have hcf:Continuous (fun p:qhC=>qg3 b (p.1.1 k)):=
  ((cP k).comp (continuous_subtype_val.comp cF)).mul cK
 exact qcP.preimage hcf
lemma qO {w:ℂ} (hre:0 < w.re) :
 w=(‖w‖ : ℂ)*exp ((Real.arctan (w.im/w.re):ℝ)*Complex.I):=by
 have hZ:1+(w.im/w.re)^2=(‖w‖ / w.re)^2:=by
  have hg8:w.re≠0:=ne_of_gt hre;have hns:normSq w = ‖w‖ ^ 2:=Complex.normSq_eq_norm_sq w;rw[cN] at hns;field_simp [hg8];nlinarith
 have hes:sqrt (1+(w.im/w.re)^2) = ‖w‖ / w.re:=by rw[hZ,Real.sqrt_sq (div_nonneg (norm_nonneg w) (le_of_lt hre))]
 apply Complex.ext
 {rw[cMR,oRe,oIm,zero_mul,sub_zero,
   eR,Real.cos_arctan,hes]
  have hne : ‖w‖≠0:=by intro h0;have:=norm_eq_zero.mp h0;rw[this,Complex.zero_re] at hre;linarith
  field_simp [hne,ne_of_gt hre]}
 {rw[cMI,oRe,oIm,zero_mul,add_zero,
   eI,Real.sin_arctan,hes]
  have hne : ‖w‖≠0:=by intro h0;have:=norm_eq_zero.mp h0;rw[this,Complex.zero_re] at hre;linarith
  field_simp [hne,ne_of_gt hre]}
lemma qbS {r θ : ℝ} (hr:0 < r)
 (hθ1 : -(pi/7) < θ) (hθ2 : θ < pi/7) :
 qgA ((r:ℂ)*exp ((θ : ℂ)*Complex.I)) ∧
 Real.arctan (((r:ℂ)*exp ((θ : ℂ)*Complex.I)).im / ((r:ℂ)*exp ((θ : ℂ)*Complex.I)).re) = θ:=by
 have hpi:0 < pi:=pP
 have hfM:0 < cos θ:=
  Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
 have hre:((r:ℂ)*exp ((θ : ℂ)*Complex.I)).re=r*cos θ:=by rw[cMR,oRe,oIm,zero_mul,sub_zero,eR]
 have him:((r:ℂ)*exp ((θ : ℂ)*Complex.I)).im=r*sin θ:=by rw[cMI,oRe,oIm,zero_mul,add_zero,eI]
 have hkd:(r*sin θ)/(r*cos θ)=Real.tan θ:=by rw[mul_div_mul_left _ _ (ne_of_gt hr),Real.tan_eq_sin_div_cos]
 have hat:Real.arctan (Real.tan θ) = θ:=
  Real.arctan_tan (by linarith) (by linarith)
 rw[qgA,hre,him,hkd,hat];exact ⟨⟨mul_pos hr hfM,hθ1,hθ2⟩,rfl⟩
lemma qdk {k:Fin 3} {b:Bool} {z:Fin 3->ℂ} {m₁ m₂ : Fin 7}
    (h1:qg4 k b (qif m₁.val z)) (h2:qg4 k b (qif m₂.val z)):m₁ = m₂:=by
  set vc:=qg3 b (qif m₁.val z k);set vd:=qg3 b (qif m₂.val z k);set vt:=Real.arctan (vc.im/vc.re);set vu:=Real.arctan (vd.im/vd.re);have hw1:vc=(‖vc‖ : ℂ)*exp ((vt:ℂ)*Complex.I):=qO h1.1;have hw2:vd=(‖vd‖ : ℂ)*exp ((vu:ℂ)*Complex.I):=qO h2.1;have huX : ‖vc‖ = ‖vd‖:=by simp only[vc,vd,qeg,qif,norm_mul,qeV,one_mul]
  have hq3:(‖vc‖ : ℂ)≠0:=by
    intro h0;have hn0 : ‖vc‖ = 0:=Complex.ofReal_eq_zero.mp h0;have hpI:vc=0:=norm_eq_zero.mp hn0;have hq1:0 < vc.re:=h1.1;rw[hpI,Complex.zero_re] at hq1;linarith
  set d:ℕ:=(m₂.val+(7-m₁.val))*wt k
  have hcC:vd=qhk d*vc:=by
    simp only[vc,vd,qg3,qif]
    have hbb:qhk d*qhk (m₁.val*wt k)=qhk (m₂.val*wt k):=by
      rw[<- qfw,<- qfy (d+m₁.val*wt k),<- qfy (m₂.val*wt k)];congr 1;have hwA:m₁.val < 7:=m₁.2
      have:d+m₁.val*wt k=m₂.val*wt k+7*wt k:=by dsimp only[d];zify [Nat.le_of_lt hwA];ring
      rw[this,Nat.add_mul_mod_self_left]
    calc (qhk (m₂.val*wt k)*z k)*exp (-(α0 b:ℂ)*Complex.I)
        = (qhk d*qhk (m₁.val*wt k)*z k)*exp (-(α0 b:ℂ)*Complex.I):=by rw[hbb]
      _=qhk d*((qhk (m₁.val*wt k)*z k)*exp (-(α0 b:ℂ)*Complex.I)):=by ring
  have hqw:exp (((vu-vt:ℝ):ℂ)*Complex.I)=qhk d:=by
    have hA:(‖vc‖ : ℂ)*exp ((vu:ℂ)*Complex.I) = qhk d*((‖vc‖ : ℂ)*exp ((vt:ℂ)*Complex.I)):=by rw[<- hw1,huX,<- hw2,hcC]
    have hB:exp ((vu:ℂ)*Complex.I)=qhk d*exp ((vt:ℂ)*Complex.I):=
      mul_left_cancel₀ hq3 (by simpa[mul_left_comm] using hA)
    have hC:exp (((vu-vt:ℝ):ℂ)*Complex.I)*exp ((vt:ℂ)*Complex.I) = exp ((vu:ℂ)*Complex.I):=by rw[<- eA];congr 1;push_cast;ring
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hC.trans hB)
  have hd0:d % 7=0:=by
    by_contra hdne
    have hle:=qck hdne;rw[<- hqw,eR] at hle
    have hdB : |vu-vt| < 2*pi/7:=by
      rw[abs_lt];constructor<;>linarith [h1.2.1,h1.2.2,h2.2.1,h2.2.2]
    have hx4:cos (2*pi/7) < cos (vu-vt):=by
      rw[<- Real.cos_abs (vu-vt)]
      exact Real.strictAntiOn_cos ⟨abs_nonneg _,by linarith [pP]⟩
        ⟨by linarith [pP],by linarith [pP]⟩ hdB
    linarith
  have hyt:(m₂.val+(7-m₁.val)) % 7=0:=qdK hd0
  ext
  omega
lemma qbv (z:S5) :
    ∃ (k:Fin 3) (b:Bool) (m:Fin 7),qg4 k b (qif m.val z.1):=by
  have hex:∃ k:Fin 3,z.1 k≠0:=by
    by_contra hall
    push Not at hall;have h0 : ∑ k:Fin 3,normSq (z.1 k)=0:=by apply Finset.sum_eq_zero;intro k _;simp[hall k]
    linarith [z.2]
  rcases hex with ⟨k,hk⟩;have hf0:0 < ‖z.1 k‖:=norm_pos_iff.mpr hk;set u:ℂ:=z.1 k/(‖z.1 k‖ : ℂ);have htQ : ‖u‖ = 1:=by simp[u,Complex.norm_real,ne_of_gt hf0]
  have hf4 : ‖u^7‖ = 1:=by rw[norm_pow,htQ,one_pow]
  have huY:u^7≠0:=by intro h;rw[h,norm_zero] at hf4;norm_num at hf4
  by_cases hre:0<=(u^7).re
  ·
    set φ : ℝ:=(u^7).arg
    have hφ_mem : φ∈Icc (-(pi/2)) (pi/2):=by
      have h1:=Complex.arg_mem_Ioc (u^7)
      have hfM:0<=cos φ:=by
        have:=Complex.cos_arg huY
        rw[hf4,div_one] at this;linarith
      constructor
      {by_contra hlt;push Not at hlt
       have hbO:cos (-φ) < 0:=
         Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [h1.1])
       rw[Real.cos_neg] at hbO;linarith}
      {by_contra hgt;push Not at hgt
       have:cos φ < 0:=Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [h1.2])
       linarith}
    set θ : ℝ:=φ / 7;have hθ1 : -(pi/7) < θ:=by dsimp only[θ];linarith [hφ_mem.1,pP]
    have hθ2 : θ < pi/7:=by dsimp only[θ];linarith [hφ_mem.2,pP]
    have hjn:(u*exp (-(θ : ℂ)*Complex.I))^7=1:=by
      rw[mul_pow,<- eNM];have h1:(7:ℕ)*(-(θ : ℂ)*Complex.I)=-(φ : ℂ)*Complex.I:=by dsimp only[θ];push_cast;ring
      rw[h1]
      have h2:u^7=exp ((φ : ℂ)*Complex.I):=by
        have:=Complex.norm_mul_exp_arg_mul_I (u^7)
        rw[hf4,oR1,one_mul] at this;exact this.symm
      rw[h2,<- eA]
      have:(φ : ℂ)*Complex.I+-(φ : ℂ)*Complex.I=0:=by ring
      rw[this,Complex.exp_zero]
    rcases qc hjn with ⟨r,hr⟩;set hbM:ℕ:=((7-r.val)*qie k) % 7
    refine ⟨k,true,⟨hbM,Nat.mod_lt _ (by omega)⟩,?_⟩
    have hjr:(hbM*wt k+r.val) % 7=0:=by
      have h1:(hbM*wt k) % 7=((7-r.val)*(qie k*wt k)) % 7:=by
        dsimp only[hbM];rw[Nat.mul_mod,Nat.mod_mod,<- Nat.mul_mod,mul_assoc]
      have h2:(qie k*wt k) % 7=1:=by rw[mul_comm];exact qeW k
      have h3:(hbM*wt k) % 7=(7-r.val) % 7:=by rw[h1,Nat.mul_mod,h2,mul_one,Nat.mod_mod]
      have htp:r.val < 7:=r.2;omega
    have hdS:qg3 true (qif hbM z.1 k)=(‖z.1 k‖ : ℂ)*exp ((θ : ℂ)*Complex.I):=by
      simp only[qg3,α0,↓reduceIte,Complex.ofReal_zero,neg_zero,zero_mul,Complex.exp_zero,mul_one,qif];have hzk:z.1 k=(‖z.1 k‖ : ℂ)*u:=by dsimp only[u];field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hf0)]
      have hfU:u=qhk r.val*exp ((θ : ℂ)*Complex.I):=by
        calc u=u*exp (-(θ : ℂ)*Complex.I)*exp ((θ : ℂ)*Complex.I):=by
              rw[mul_assoc,<- eA];simp
          _=qhk r.val*exp ((θ : ℂ)*Complex.I):=by rw[hr]
      have hzz:qhk (hbM*wt k)*qhk r.val=1:=by rw[<- qfw,qbR];exact hjr
      calc qhk (hbM*wt k)*z.1 k
          = qhk (hbM*wt k)*((‖z.1 k‖ : ℂ)*u):=by conv_lhs=>rw[hzk]
        _=qhk (hbM*wt k)*((‖z.1 k‖ : ℂ)*(qhk r.val*exp ((θ : ℂ)*Complex.I))):=by rw[hfU]
        _=(qhk (hbM*wt k)*qhk r.val)*((‖z.1 k‖ : ℂ)*exp ((θ : ℂ)*Complex.I)):=by ring
        _=(‖z.1 k‖ : ℂ)*exp ((θ : ℂ)*Complex.I):=by rw[hzz,one_mul]
    rw[qg4,hdS];exact (qbS hf0 hθ1 hθ2).1
  ·
    push Not at hre;set u':ℂ:=qg3 false u
    have hl4:u'^7=-(u^7):=by
      simp only[u',qg3,α0,Bool.false_eq_true,↓reduceIte,mul_pow,<- eNM];have h1:(7:ℕ)*(-((pi/7:ℝ):ℂ)*Complex.I)=-(pi*Complex.I):=by push_cast;ring
      rw[h1,Complex.exp_neg,Complex.exp_pi_mul_I];ring
    have hyo:0 < (u'^7).re:=by rw[hl4,Complex.neg_re];linarith
    have hhB : ‖u'^7‖ = 1:=by rw[hl4,norm_neg,hf4]
    have hqJ:u'^7≠0:=by intro h;rw[h,norm_zero] at hhB;norm_num at hhB
    set φ : ℝ:=(u'^7).arg
    have hφ_mem : φ∈Icc (-(pi/2)) (pi/2):=by
      have h1:=Complex.arg_mem_Ioc (u'^7)
      have hfM:0<=cos φ:=by
        have:=Complex.cos_arg hqJ
        rw[hhB,div_one] at this;linarith
      constructor
      {by_contra hlt;push Not at hlt
       have hbO:cos (-φ) < 0:=
         Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [h1.1])
       rw[Real.cos_neg] at hbO;linarith}
      {by_contra hgt;push Not at hgt
       have:cos φ < 0:=Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [h1.2])
       linarith}
    set θ : ℝ:=φ / 7;have hθ1 : -(pi/7) < θ:=by dsimp only[θ];linarith [hφ_mem.1,pP]
    have hθ2 : θ < pi/7:=by dsimp only[θ];linarith [hφ_mem.2,pP]
    have hjn:(u'*exp (-(θ : ℂ)*Complex.I))^7=1:=by
      rw[mul_pow,<- eNM];have h1:(7:ℕ)*(-(θ : ℂ)*Complex.I)=-(φ : ℂ)*Complex.I:=by dsimp only[θ];push_cast;ring
      rw[h1]
      have h2:u'^7=exp ((φ : ℂ)*Complex.I):=by
        have:=Complex.norm_mul_exp_arg_mul_I (u'^7)
        rw[hhB,oR1,one_mul] at this;exact this.symm
      rw[h2,<- eA]
      have:(φ : ℂ)*Complex.I+-(φ : ℂ)*Complex.I=0:=by ring
      rw[this,Complex.exp_zero]
    rcases qc hjn with ⟨r,hr⟩;set hbM:ℕ:=((7-r.val)*qie k) % 7
    refine ⟨k,false,⟨hbM,Nat.mod_lt _ (by omega)⟩,?_⟩
    have hjr:(hbM*wt k+r.val) % 7=0:=by
      have h1:(hbM*wt k) % 7=((7-r.val)*(qie k*wt k)) % 7:=by
        dsimp only[hbM];rw[Nat.mul_mod,Nat.mod_mod,<- Nat.mul_mod,mul_assoc]
      have h2:(qie k*wt k) % 7=1:=by rw[mul_comm];exact qeW k
      have h3:(hbM*wt k) % 7=(7-r.val) % 7:=by rw[h1,Nat.mul_mod,h2,mul_one,Nat.mod_mod]
      have htp:r.val < 7:=r.2;omega
    have hdS:qg3 false (qif hbM z.1 k)=(‖z.1 k‖ : ℂ)*exp ((θ : ℂ)*Complex.I):=by
      have hzk:qg3 false (z.1 k)=(‖z.1 k‖ : ℂ)*u':=by
        simp only[u',qg3,u];field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hf0)]
      have hoN:u'=qhk r.val*exp ((θ : ℂ)*Complex.I):=by
        calc u'=u'*exp (-(θ : ℂ)*Complex.I)*exp ((θ : ℂ)*Complex.I):=by
              rw[mul_assoc,<- eA];simp
          _=qhk r.val*exp ((θ : ℂ)*Complex.I):=by rw[hr]
      have hzz:qhk (hbM*wt k)*qhk r.val=1:=by rw[<- qfw,qbR];exact hjr
      calc qg3 false (qif hbM z.1 k)
          = qhk (hbM*wt k)*qg3 false (z.1 k):=by simp[qg3,qif,mul_assoc]
        _=qhk (hbM*wt k)*((‖z.1 k‖ : ℂ)*(qhk r.val*exp ((θ : ℂ)*Complex.I))):=by rw[hzk,hoN]
        _=(qhk (hbM*wt k)*qhk r.val)*((‖z.1 k‖ : ℂ)*exp ((θ : ℂ)*Complex.I)):=by ring
        _=(‖z.1 k‖ : ℂ)*exp ((θ : ℂ)*Complex.I):=by rw[hzz,one_mul]
    rw[qg4,hdS];exact (qbS hf0 hθ1 hθ2).1
def qg5:Set (Space 8):=
 { x | (x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2 < 1 ∧
  -(pi/7) < x 4/\x 4 < pi/7 }
lemma qdl:IsOpen qg5:=by
 have hc:∀ i:Fin 8,Continuous (fun x:Space 8=>x i):=
  fun i=>PiLp.continuous_apply 2 (fun _:Fin 8=>ℝ) i
 have h1:IsOpen { x:Space 8 | (x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2 < 1 }:=
  isOpen_lt ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2) |>.add ((hc 3).pow 2))
   cK
 have h2:IsOpen { x:Space 8 | -(pi/7) < x 4 }:=isOpen_lt cK (hc 4);have h3:IsOpen { x:Space 8 | x 4 < pi/7 }:=isOpen_lt (hc 4) cK;exact h1.inter (h2.inter h3)
def qiE (x:Space 8):ℝ:=
 sqrt (1-((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2))
def qhD (k:Fin 3) (b:Bool) (x:Space 8):Fin 3->ℂ:=fun j =>
 if j=k then
  (qiE x:ℂ)*exp (((x 4 + α0 b:ℝ):ℂ)*Complex.I)
 else if j=k+1 then
  ⟨x 0,x 1⟩
 else
  ⟨x 2,x 3⟩
lemma qeh (k:Fin 3) (f:Fin 3->ℝ) :
 ∑ j:Fin 3,f j=f k+f (k+1)+f (k+2):=by
 fin_cases k<;>simp[f3]<;>ring
lemma qfz (k:Fin 3) (b:Bool) (x:Space 8) :
 qhD k b x k=(qiE x:ℂ)*exp (((x 4 + α0 b:ℝ):ℂ)*Complex.I):=by
 simp[qhD]
lemma qeZ (k:Fin 3) (b:Bool) (x:Space 8) :
 qhD k b x (k+1)=⟨x 0,x 1⟩:=by
 have h:k+1≠k:=by fin_cases k<;>decide
 simp[qhD,h]
lemma qe0 (k:Fin 3) (b:Bool) (x:Space 8) :
 qhD k b x (k+2)=⟨x 2,x 3⟩:=by
 have h1:k+2≠k:=by fin_cases k<;>decide
 have h2:k+2≠k+1:=by fin_cases k<;>decide
 simp[qhD,h1,h2]
lemma qcm (k:Fin 3) (b:Bool) {x:Space 8} (hx:x∈qg5) :
 ∑ j:Fin 3,normSq (qhD k b x j)=1:=by
 rw[qeh k,qfz,qeZ,qe0];have hns:normSq ((qiE x:ℂ)*exp (((x 4 + α0 b:ℝ):ℂ)*Complex.I)) = 1-((x 0)^2+(x 1)^2+(x 2)^2+(x 3)^2):=by rw[map_mul,nR,qE,mul_one,<- sq,qiE,sQ (by linarith [hx.1])]
 rw[hns];simp only[Complex.normSq_mk];ring
def qhl (k:Fin 3) (b:Bool) (x:Space 8):(Fin 3->ℂ) × ℂ × ℝ:=
 (qhD k b x,⟨x 5,x 6⟩,x 7)
def qhE (k:Fin 3) (b:Bool) (x:Space 8):S5:=
 if hx:x∈qg5 then
  ⟨qhD k b x,qcm k b hx⟩
 else
  ⟨fun j=>if j=0 then 1 else 0,by simp⟩
def qgB (k:Fin 3) (b:Bool) (x:Space 8):qhC:=
 (qhE k b x,⟨x 5,x 6⟩,x 7)
lemma qei (k:Fin 3) (b:Bool) {x:Space 8} (hx:x∈qg5) :
 (qgB k b x).1.1=qhD k b x:=by
 simp[qgB,qhE,hx]
lemma qbT (k:Fin 3) (b:Bool) {x:Space 8} (hx:x∈qg5) :
 qg4 k b (qgB k b x).1.1:=by
 rw[qei k b hx,qg4,qfz]
 have hiO:qg3 b ((qiE x:ℂ)*exp (((x 4 + α0 b:ℝ):ℂ)*Complex.I)) = (qiE x:ℂ)*exp ((x 4:ℂ)*Complex.I):=by
  simp only[qg3,mul_assoc,<- eA];congr 2;push_cast;ring
 rw[hiO];have hr:0 < qiE x:=sP.mpr (by linarith [hx.1]);exact (qbS hr hx.2.1 hx.2.2).1
lemma qbU (k:Fin 3) (b:Bool) :
 ContDiffOn ℝ ∞ (qhl k b) qg5:=by
 have hc:∀ i:Fin 8,ContDiff ℝ ∞ (fun x:Space 8=>x i):=
  fun i=>(EuclideanSpace.proj i:Space 8 →L[ℝ] ℝ).contDiff
 have hk4:ContDiffOn ℝ ∞ qiE qg5:=by
  refine ContDiffOn.sqrt ?_ (fun x hx=>by linarith [hx.1])
  exact (dK.sub (((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)).add ((hc 3).pow 2))).contDiffOn
 have hlA:∀ i j:Fin 8,ContDiff ℝ ∞ (fun x:Space 8=>(⟨x i,x j⟩:ℂ)):=by
  intro i j
  have:(fun x:Space 8=>(⟨x i,x j⟩:ℂ)) = fun x=>(x i:ℂ)+(x j:ℂ)*Complex.I:=by ext x;apply Complex.ext<;>simp
  rw[this]
  exact (oR.comp (hc i)).add
   ((oR.comp (hc j)).mul dK)
 have hC3:ContDiffOn ℝ ∞ (qhD k b) qg5:=by
  rw[contDiffOn_pi];intro j
  by_cases hjk:j=k
  {subst hjk
   have hE:(fun x=>qhD j b x j) = fun x=>(qiE x:ℂ)*exp (((x 4 + α0 b:ℝ):ℂ)*Complex.I):=by ext x;simp[qhD]
   rw[hE]
   refine (oR.comp_contDiffOn hk4).mul ?_
   refine Complex.contDiff_exp.comp_contDiffOn ?_
   exact ((oR.comp ((hc 4).add dK)).mul dK).contDiffOn}
  {by_cases hhH:j=k+1
   {have hE:(fun x=>qhD k b x j)=fun x=>(⟨x 0,x 1⟩:ℂ):=by
     ext x;simp[qhD,hhH]
    rw[hE];exact (hlA 0 1).contDiffOn}
   {have hE:(fun x=>qhD k b x j)=fun x=>(⟨x 2,x 3⟩:ℂ):=by
     ext x;simp[qhD,hjk,hhH]
    rw[hE];exact (hlA 2 3).contDiffOn}}
 exact hC3.prodMk (((hlA 5 6).contDiffOn).prodMk (hc 7).contDiffOn)
lemma qP (k:Fin 3) (b:Bool) :
 ContinuousOn (qgB k b) qg5:=by
 have hcf:=(qbU k b).continuousOn
 have h1:ContinuousOn (qhE k b) qg5:=by
  rw[continuousOn_iff_continuous_domRestrict]
  have hY:Continuous (fun x:qg5=>(qhE k b x.1).1):=by
   have hgj:(fun x:qg5=>(qhE k b x.1).1) = fun x:qg5=>(qhl k b x.1).1:=by ext x j;simp[qhE,qhl,x.2]
   rw[hgj];exact cF.comp (continuousOn_iff_continuous_domRestrict.mp hcf)
  exact hY.subtype_mk _
 exact h1.prodMk ((cF.comp cS |>.comp_continuousOn hcf).prodMk (cS.comp cS |>.comp_continuousOn hcf))
def qg6 (k:Fin 3) (b:Bool) (p:(Fin 3->ℂ) × ℂ × ℝ):Space 8:=
 let w:=qg3 b (p.1 k)
 WithLp.toLp 2 ![(p.1 (k+1)).re,(p.1 (k+1)).im,(p.1 (k+2)).re,(p.1 (k+2)).im,Real.arctan (w.im/w.re),p.2.1.re,p.2.1.im,p.2.2
 ]
def qhm (k:Fin 3) (b:Bool) (p:qhC):Space 8:=
 qg6 k b (p.1.1,p.2.1,p.2.2)
lemma qbw (k:Fin 3) (b:Bool) :
 ContDiffOn ℝ ∞ (qg6 k b) { p:(Fin 3->ℂ) × ℂ × ℝ | 0 < (qg3 b (p.1 k)).re }:=by
 let S:={ p:(Fin 3->ℂ) × ℂ × ℝ | 0 < (qg3 b (p.1 k)).re }
 have hz:∀ j:Fin 3,ContDiff ℝ ∞ (fun p:(Fin 3->ℂ) × ℂ × ℝ=>p.1 j):=
  fun j=>(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).contDiff.comp contDiff_fst
 have hv:ContDiff ℝ ∞ (fun p:(Fin 3->ℂ) × ℂ × ℝ=>p.2.1):=
  contDiff_fst.comp contDiff_snd
 have ht:ContDiff ℝ ∞ (fun p:(Fin 3->ℂ) × ℂ × ℝ=>p.2.2):=
  contDiff_snd.comp contDiff_snd
 have hw:ContDiff ℝ ∞ (fun p:(Fin 3->ℂ) × ℂ × ℝ=>qg3 b (p.1 k)):=
  (hz k).mul dK
 have hre:ContDiff ℝ ∞ (fun p:(Fin 3->ℂ) × ℂ × ℝ=>(qg3 b (p.1 k)).re):=
  rM.comp hw
 have him:ContDiff ℝ ∞ (fun p:(Fin 3->ℂ) × ℂ × ℝ=>(qg3 b (p.1 k)).im):=
  iM.comp hw
 have hat:ContDiffOn ℝ ∞ (fun p:(Fin 3->ℂ) × ℂ × ℝ =>
  Real.arctan ((qg3 b (p.1 k)).im/(qg3 b (p.1 k)).re)) S:=
  Real.contDiff_arctan.comp_contDiffOn (him.contDiffOn.div hre.contDiffOn (fun p hp=>ne_of_gt hp))
 have hpi:ContDiffOn ℝ ∞ (fun p:(Fin 3->ℂ) × ℂ × ℝ =>
  (![(p.1 (k+1)).re,(p.1 (k+1)).im,(p.1 (k+2)).re,(p.1 (k+2)).im,Real.arctan ((qg3 b (p.1 k)).im/(qg3 b (p.1 k)).re),p.2.1.re,p.2.1.im,p.2.2]:Fin 8->ℝ)) S:=by
  rw[contDiffOn_pi];intro i;fin_cases i
  {exact (rM.comp (hz (k+1))).contDiffOn}
  {exact (iM.comp (hz (k+1))).contDiffOn}
  {exact (rM.comp (hz (k+2))).contDiffOn}
  {exact (iM.comp (hz (k+2))).contDiffOn}
  {exact hat}
  {exact (rM.comp hv).contDiffOn}
  {exact (iM.comp hv).contDiffOn}
  {exact ht.contDiffOn}
 exact (EuclideanSpace.equiv (Fin 8) ℝ).symm.toContinuousLinearMap.contDiff.comp_contDiffOn hpi
lemma qbb {k:Fin 3} {b:Bool} {p:qhC} (hp:qg4 k b p.1.1) :
 qhm k b p∈qg5:=by
 have hwH:p.1.1 k≠0:=by
  intro h0
  have:=hp.1
  simp[qg3,h0] at this
 have hsr:0 < normSq (p.1.1 k):=Complex.normSq_pos.mpr hwH;have hbv:normSq (p.1.1 k)+normSq (p.1.1 (k+1)) + normSq (p.1.1 (k+2))=1:=by rw[<- qeh k (fun j=>normSq (p.1.1 j))];exact p.1.2
 refine ⟨?_,hp.2.1,hp.2.2⟩
 change (p.1.1 (k+1)).re^2+(p.1.1 (k+1)).im^2 + (p.1.1 (k+2)).re^2+(p.1.1 (k+2)).im^2 < 1;simp only[cN] at hbv hsr;nlinarith
lemma qcn {k:Fin 3} {b:Bool} {p:qhC} (hp:qg4 k b p.1.1) :
 qgB k b (qhm k b p)=p:=by
 have hgF:qhm k b p∈qg5:=qbb hp;rcases p with ⟨⟨z,hz⟩,v,t⟩
 refine pE (Subtype.ext ?_) (pE ?_ rfl)
 {rw[qei k b hgF]
  ext j
  by_cases hjk:j=k
  {subst hjk
   rw[qfz];have hbv:normSq (z j)+normSq (z (j+1)) + normSq (z (j+2))=1:=by rw[<- qeh j (fun l=>normSq (z l))];exact hz
   have hk4:qiE (qhm j b (⟨z,hz⟩,v,t)) = ‖z j‖:=by
    dsimp only[qiE,qhm,qg6]
    have h1:1-((z (j+1)).re^2+(z (j+1)).im^2 + (z (j+2)).re^2+(z (j+2)).im^2) = ‖z j‖ ^ 2:=by
     rw[<- Complex.normSq_eq_norm_sq];simp only[cN] at hbv ⊢;linarith
    change sqrt (1-((z (j+1)).re^2+(z (j+1)).im^2 + (z (j+2)).re^2+(z (j+2)).im^2)) = ‖z j‖;rw[h1,Real.sqrt_sq (norm_nonneg _)]
   have hpj:=qO hp.1;have hqW : ‖qg3 b (z j)‖ = ‖z j‖:=qeg b (z j);rw[hk4];change ((‖z j‖ : ℂ)*exp (((Real.arctan ((qg3 b (z j)).im / (qg3 b (z j)).re) + α0 b:ℝ):ℂ)*Complex.I))=z j;have hvo:exp (((Real.arctan ((qg3 b (z j)).im / (qg3 b (z j)).re) + α0 b:ℝ):ℂ)*Complex.I) = exp ((Real.arctan ((qg3 b (z j)).im/(qg3 b (z j)).re):ℝ)*Complex.I) * exp ((α0 b:ℂ)*Complex.I):=by rw[<- eA];congr 1;push_cast;ring
   rw[hvo,<- mul_assoc,<- hqW,<- hpj];simp only[qg3,mul_assoc,<- eA];have : -(α0 b:ℂ)*Complex.I+(α0 b:ℂ)*Complex.I=0:=by ring
   rw[this,Complex.exp_zero,mul_one]}
  {by_cases hhH:j=k+1
   {subst hhH;rw[qeZ];apply Complex.ext<;>rfl}
   {have hrf:j=k+2:=by fin_cases k<;>fin_cases j<;>simp_all
    subst hrf;rw[qe0];apply Complex.ext<;>rfl}}}
 {apply Complex.ext<;>rfl}
lemma qco {k:Fin 3} {b:Bool} {x:Space 8} (hx:x∈qg5) :
 qhm k b (qgB k b x)=x:=by
 ext i;have hY:=qei k b hx;have hr:0 < qiE x:=sP.mpr (by linarith [hx.1])
 have hiO:qg3 b (qhD k b x k)=(qiE x:ℂ)*exp ((x 4:ℂ)*Complex.I):=by
  rw[qfz];simp only[qg3,mul_assoc,<- eA];congr 2;push_cast;ring
 have hat:=(qbS hr hx.2.1 hx.2.2).2;fin_cases i
 {change ((qgB k b x).1.1 (k+1)).re=x 0;rw[hY,qeZ]}
 {change ((qgB k b x).1.1 (k+1)).im=x 1;rw[hY,qeZ]}
 {change ((qgB k b x).1.1 (k+2)).re=x 2;rw[hY,qe0]}
 {change ((qgB k b x).1.1 (k+2)).im=x 3;rw[hY,qe0]}
 {change Real.arctan ((qg3 b ((qgB k b x).1.1 k)).im /
   (qg3 b ((qgB k b x).1.1 k)).re)=x 4
  rw[hY,hiO,hat]}
 {rfl}
 {rfl}
 {rfl}
def qg7 (k:Fin 3) (b:Bool):Set M:=
 qM '' { p:qhC | qg4 k b p.1.1 }
lemma qdm (k:Fin 3) (b:Bool):IsOpen (qg7 k b):=
 qeY _ (qdj k b)
def qfA (k:Fin 3) (b:Bool) (q:M):Space 8:=
 if hq:q∈qg7 k b then
  qhm k b (Classical.choose hq)
 else
  0
lemma qdL {k:Fin 3} {b:Bool} {p:qhC} (hp:qg4 k b p.1.1) :
 qfA k b (qM p)=qhm k b p:=by
 have hbD:qM p∈qg7 k b:=⟨p,hp,rfl⟩;rw[qfA,dif_pos hbD];have hgM:=cCS hbD
 generalize Classical.choose hbD=p' at hgM ⊢
 have hcC:qM p'=qM p:=hgM.2;rw[qgz] at hcC;rcases hcC with ⟨m,hm⟩;have h1:qg4 k b (qif (⟨0,by omega⟩:Fin 7).val p'.1.1):=by simpa[qf6] using hgM.1
 have h2:qg4 k b (qif m.val p'.1.1):=by
  have:qif m.val p'.1.1=p.1.1:=by
   have:=gA (fun r:qhC=>r.1.1) hm
   simpa[qih,qig] using this
  rw[this];exact hp
 have hm0:m=⟨0,by omega⟩:=(qdk h1 h2).symm;have hqg:m.val=0:=gA Fin.val hm0;have hpV:p'=p:=by rw[<- hm,hqg,qf7]
 rw[hpV]
lemma qz (k:Fin 3) (b:Bool) :
 ContinuousOn (qfA k b) (qg7 k b):=by
 intro q hq;rw[ContinuousWithinAt,nhdsWithin_eq_nhds.mpr ((qdm k b).mem_nhds hq)];rcases hq with ⟨p,hp,rfl⟩;rw[Filter.tendsto_iff_forall_eventually_mem];intro U hU
 have hqH:ContinuousAt (qhm k b) p:=by
  have htD:ContinuousOn (qg6 k b) { r:(Fin 3->ℂ) × ℂ × ℝ | 0 < (qg3 b (r.1 k)).re }:=
   (qbw k b).continuousOn
  have hbz:IsOpen { r:(Fin 3->ℂ) × ℂ × ℝ | 0 < (qg3 b (r.1 k)).re }:=
   isOpen_lt cK (Complex.continuous_re.comp (((cP k).comp cF).mul cK))
  have hca:ContinuousAt (qg6 k b) (p.1.1,p.2.1,p.2.2):=
   htD.continuousAt (hbz.mem_nhds hp.1)
  have hvg:Continuous (fun r:qhC=>(r.1.1,r.2.1,r.2.2)):=
   (continuous_subtype_val.comp cF).prodMk
    ((cF.comp cS).prodMk (cS.comp cS))
  exact hca.comp (f:=fun r:qhC=>(r.1.1,r.2.1,r.2.2)) hvg.continuousAt
 rw[qdL hp] at hU
 have hV:{ r:qhC | qg4 k b r.1.1 }∩qhm k b ⁻¹' U∈𝓝 p:=
  Filter.inter_mem ((qdj k b).mem_nhds hp) (hqH hU)
 rcases mem_nhds_iff.mp hV with ⟨W,htt,hWo,hpW⟩
 refine Filter.mem_of_superset ((qeY _ hWo).mem_nhds ⟨p,hpW,rfl⟩) ?_
 rintro _ ⟨r,hrW,rfl⟩;have hr:=htt hrW
 show qfA k b (qM r)∈U
 rw[qdL hr.1];exact hr.2
def qhF (k:Fin 3) (b:Bool):OpenPartialHomeomorph M (Space 8) where
 toFun:=qfA k b
 invFun:=fun x=>qM (qgB k b x)
 source:=qg7 k b
 target:=qg5
 map_source':=by
  rintro _ ⟨p,hp,rfl⟩;rw[qdL hp];exact qbb hp
 map_target':=by
  intro x hx;exact ⟨qgB k b x,qbT k b hx,rfl⟩
 left_inv':=by
  rintro _ ⟨p,hp,rfl⟩;rw[qdL hp,qcn hp]
 right_inv':=by
  intro x hx;rw[qdL (qbT k b hx),qco hx]
 open_source:=qdm k b
 open_target:=qdl
 continuousOn_toFun:=qz k b
 continuousOn_invFun:=qee.comp_continuousOn (qP k b)
lemma qF (k₁ k₂ : Fin 3) (b₁ b₂ : Bool) :
 ContDiffOn ℝ ∞ ((qhF k₂ b₂) ∘ (qhF k₁ b₁).symm)
  ((qhF k₁ b₁).symm ⁻¹' (qhF k₂ b₂).source∩(qhF k₁ b₁).target):=by
 intro x hx;have hvF:x∈qg5:=hx.2;have hpn:qM (qgB k₁ b₁ x)∈qg7 k₂ b₂:=hx.1;rcases hpn with ⟨vm,hp₂,hp₂eq⟩;rw[qgz] at hp₂eq;rcases hp₂eq with ⟨m,hm⟩;set m':ℕ:=(7-m.val) % 7
 have hpA:qih m' (qgB k₁ b₁ x)=vm:=by
  dsimp only[m'];rw[qgx,<- hm,<- qgw,<- qgx];have hx9:m.val < 7:=m.2
  have:(7-m.val+m.val) % 7=0:=by omega
  rw[this,qf7]
 let g:Space 8->qhC:=fun y=>qih m' (qgB k₁ b₁ y)
 have heP:ContinuousOn g qg5:=
  (qcO m').comp_continuousOn (qP k₁ b₁)
 have hfy:IsOpen (qg5∩g ⁻¹' { r:qhC | qg4 k₂ b₂ r.1.1 }):=
  heP.isOpen_inter_preimage qdl (qdj k₂ b₂)
 have hxV:x∈qg5∩g ⁻¹' { r:qhC | qg4 k₂ b₂ r.1.1 }:=
  ⟨hvF,by show qg4 k₂ b₂ (g x).1.1;dsimp only[g];rw[hpA];exact hp₂⟩
 let heh:(Fin 3->ℂ) × ℂ × ℝ->(Fin 3->ℂ) × ℂ × ℝ:=
  fun r=>(qif m' r.1,qhk m'*r.2.1,r.2.2)
 have hrO:ContDiff ℝ ∞ heh:=by
  have h1:ContDiff ℝ ∞ (qif m'):=by
   rw[dP];intro j;exact dK.mul (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).contDiff
  exact (h1.comp contDiff_fst).prodMk
   ((dK.mul (contDiff_fst.comp contDiff_snd)).prodMk (contDiff_snd.comp contDiff_snd))
 have htP:ContDiffOn ℝ ∞ (qg6 k₂ b₂ ∘ heh ∘ qhl k₁ b₁)
  (qg5∩g ⁻¹' { r:qhC | qg4 k₂ b₂ r.1.1 }):=by
  refine (qbw k₂ b₂).comp (hrO.comp_contDiffOn ((qbU k₁ b₁).mono inter_subset_left)) ?_
  intro y hy;have hgy:qg4 k₂ b₂ (g y).1.1:=hy.2;have hE:(heh (qhl k₁ b₁ y)).1=(g y).1.1:=by simp only[heh,qhl,g,qih,qig,qei k₁ b₁ hy.1]
  show 0 < (qg3 b₂ ((heh (qhl k₁ b₁ y)).1 k₂)).re
  rw[hE];exact hgy.1
 have hkv:ContDiffAt ℝ ∞ (qg6 k₂ b₂ ∘ heh ∘ qhl k₁ b₁) x:=
  htP.contDiffAt (hfy.mem_nhds hxV)
 refine (hkv.congr_of_eventuallyEq ?_).contDiffWithinAt
 filter_upwards [hfy.mem_nhds hxV] with y hy;have hgy:qg4 k₂ b₂ (g y).1.1:=hy.2;change qfA k₂ b₂ (qM (qgB k₁ b₁ y))=qg6 k₂ b₂ (heh (qhl k₁ b₁ y));rw[<- qg2 m' (qgB k₁ b₁ y),qdL hgy];simp only[qhm,g,qih,qig,heh,qhl,qei k₁ b₁ hy.1];rfl
def qe1 (q:M):Fin 3 × Bool:=
 let p:=Quotient.out q;let h:=qbv p.1
 (Classical.choose h,Classical.choose (cCS h))
lemma qej (q:M):q∈(qhF (qe1 q).1 (qe1 q).2).source:=by
 set p:=Quotient.out q;have hq:qM p=q:=Quotient.out_eq q;have hgM:=cCS (cCS (qbv p.1));rcases hgM with ⟨m,hm⟩
 refine ⟨qih m.val p,hm,?_⟩
 rw[qg2,hq]
instance instChartedSpaceM:ChartedSpace (Space 8) M where
 atlas:=Set.range (fun idx:Fin 3 × Bool=>qhF idx.1 idx.2)
 chartAt q:=qhF (qe1 q).1 (qe1 q).2
 mem_chart_source q:=qej q
 chart_mem_atlas q:=⟨qe1 q,rfl⟩
instance instIsManifoldM:IsManifold (Model 8) ∞ M where
 compatible:=by
  rintro e₁ e₂ ⟨⟨k₁,b₁⟩,rfl⟩ ⟨⟨k₂,b₂⟩,rfl⟩;have h1:=qF k₁ k₂ b₁ b₂;have h2:=qF k₂ k₁ b₂ b₁
  exact ⟨by simpa[contDiffPregroupoid,OpenPartialHomeomorph.trans_source,OpenPartialHomeomorph.symm_source,Set.inter_comm] using h1,
   by simpa[contDiffPregroupoid,OpenPartialHomeomorph.trans_target,OpenPartialHomeomorph.symm_target,Set.inter_comm] using h2⟩
end P.L
noncomputable section
namespace P.B
open P
open scoped ContDiff Topology Matrix
open Set hiding pi
open P.L
abbrev qiF:=Matrix (Fin 3) (Fin 3) ℂ
def qij (a b c:ℂ):qiF:=Matrix.diagonal ![a,b,c]
lemma qgC (a₁ b₁ vp a₂ b₂ vq:ℂ) :
 qij a₁ b₁ vp*qij a₂ b₂ vq=qij (a₁ * a₂) (b₁ * b₂) (vp*vq):=by
 ext i j;fin_cases i<;>fin_cases j<;>simp[qij,mA,f3]
lemma qgD:qij 1 1 1=1:=by
 ext i j;fin_cases i<;>fin_cases j<;>simp[qij]
lemma qbx (a b c:ℂ) :
 (qij a b c)ᴴ=qij (conj a) (conj b) (conj c):=by
 ext i j;fin_cases i<;>fin_cases j<;>simp[qij]
lemma qbc {a:ℂ} (ha:normSq a=1) :
 conj a*a=1:=by
 rw[mul_comm,mJ,ha,oR1]
lemma qbd {a:ℂ} (ha:normSq a=1) :
 a*conj a=1:=by
 rw[mJ,ha,oR1]
lemma qek {a b c:ℂ}
 (ha:normSq a=1) (hb:normSq b=1) (hc:normSq c=1) :
 (qij a b c)ᴴ*qij a b c=1:=by
 rw[qbx,qgC,<- qgD];rw[qbc ha,qbc hb,qbc hc]
lemma qfB {A B:qiF} (hA:Aᴴ*A=1) (hB:Bᴴ*B=1) :
 (A*B)ᴴ*(A*B)=1:=by
 rw[Matrix.conjTranspose_mul,mC,<- mC Aᴴ A B,hA,m1L,hB]
lemma qY {A:qiF} (hA:Aᴴ*A=1):A*Aᴴ=1:=
 mul_eq_one_comm.mp hA
lemma qZ {A:qiF} (hA:Aᴴ*A=1):(Aᴴ)ᴴ*Aᴴ=1:=by
 rw[Matrix.conjTranspose_conjTranspose];exact qY hA
def qhG (a b:ℂ):qiF:=
 let r:ℂ:=(sqrt (normSq a+normSq b):ℂ)
 !![a/r,b/r,0;-(conj b)/r,(conj a)/r,0;0,0,1]
def qhH (a b:ℂ):qiF:=
 let r:ℂ:=(sqrt (normSq a+normSq b):ℂ)
 !![1,0,0;0,a/r,b/r;0,-(conj b)/r,(conj a)/r]
def qhI (a b:ℂ):qiF:=
 let r:ℂ:=(sqrt (normSq a+normSq b):ℂ)
 !![a/r,0,b/r;0,1,0;-(conj b)/r,0,(conj a)/r]
lemma qbV {a b:ℂ} (h:0 < normSq a+normSq b) :
 ((sqrt (normSq a+normSq b):ℂ))^2 = ((normSq a+normSq b:ℝ):ℂ):=by
 norm_cast
 exact sQ (le_of_lt h)
lemma qdM {a b:ℂ} (h:0 < normSq a+normSq b) :
 (qhG a b)ᴴ*qhG a b=1:=by
 have hr:(sqrt (normSq a+normSq b):ℂ)≠0:=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (sP.mpr h))
 have hr2:(sqrt (normSq a+normSq b):ℂ)^2 = (normSq a:ℂ)+(normSq b:ℂ):=by have:=qbV h;push_cast at this;exact this
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[mA,qhG,f3]
 {field_simp [hr];rw[mul_comm (conj a) a,mJ,mJ,<- hr2]}
 {field_simp [hr];ring}
 {field_simp [hr];ring}
 {field_simp [hr];rw[mul_comm (conj b) b,mJ,mJ,add_comm,<- hr2]}
lemma qdN {a b:ℂ} (h:0 < normSq a+normSq b) :
 (qhH a b)ᴴ*qhH a b=1:=by
 have hr:(sqrt (normSq a+normSq b):ℂ)≠0:=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (sP.mpr h))
 have hr2:(sqrt (normSq a+normSq b):ℂ)^2 = (normSq a:ℂ)+(normSq b:ℂ):=by have:=qbV h;push_cast at this;exact this
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[mA,qhH,f3]
 {field_simp [hr];rw[mul_comm (conj a) a,mJ,mJ,<- hr2]}
 {field_simp [hr];ring}
 {field_simp [hr];ring}
 {field_simp [hr];rw[mul_comm (conj b) b,mJ,mJ,add_comm,<- hr2]}
lemma qdO {a b:ℂ} (h:0 < normSq a+normSq b) :
 (qhI a b)ᴴ*qhI a b=1:=by
 have hr:(sqrt (normSq a+normSq b):ℂ)≠0:=
  Complex.ofReal_ne_zero.mpr (ne_of_gt (sP.mpr h))
 have hr2:(sqrt (normSq a+normSq b):ℂ)^2 = (normSq a:ℂ)+(normSq b:ℂ):=by have:=qbV h;push_cast at this;exact this
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[mA,qhI,f3]
 {field_simp [hr];rw[mul_comm (conj a) a,mJ,mJ,<- hr2]}
 {field_simp [hr];ring}
 {field_simp [hr];ring}
 {field_simp [hr];rw[mul_comm (conj b) b,mJ,mJ,add_comm,<- hr2]}
def R12 (θ : ℝ):qiF:=
 !![(cos θ : ℂ),-(sin θ : ℂ),0;(sin θ : ℂ),(cos θ : ℂ),0;0,0,1]
def R13 (θ : ℝ):qiF:=
 !![(cos θ : ℂ),0,-(sin θ : ℂ);0,1,0;(sin θ : ℂ),0,(cos θ : ℂ)]
def R23 (θ : ℝ):qiF:=
 !![1,0,0;0,(cos θ : ℂ),-(sin θ : ℂ);0,(sin θ : ℂ),(cos θ : ℂ)]
lemma qfC (θ : ℝ):(R12 θ)ᴴ*R12 θ = 1:=by
 have hcs:((cos θ : ℂ)^2+(sin θ : ℂ)^2)=1:=by norm_cast;exact cQ2 θ
 unfold R12
 generalize cos θ = c at hcs ⊢
 generalize sin θ = s at hcs ⊢
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[mA,f3]
 {linear_combination hcs}
 {ring}
 {ring}
 {linear_combination hcs}
lemma qfD (θ : ℝ):(R13 θ)ᴴ*R13 θ = 1:=by
 have hcs:((cos θ : ℂ)^2+(sin θ : ℂ)^2)=1:=by norm_cast;exact cQ2 θ
 unfold R13
 generalize cos θ = c at hcs ⊢
 generalize sin θ = s at hcs ⊢
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[mA,f3]
 {linear_combination hcs}
 {ring}
 {ring}
 {linear_combination hcs}
lemma qfE (θ : ℝ):(R23 θ)ᴴ*R23 θ = 1:=by
 have hcs:((cos θ : ℂ)^2+(sin θ : ℂ)^2)=1:=by norm_cast;exact cQ2 θ
 unfold R23
 generalize cos θ = c at hcs ⊢
 generalize sin θ = s at hcs ⊢
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[mA,f3]
 {linear_combination hcs}
 {ring}
 {ring}
 {linear_combination hcs}
def SmoothMat3At {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (f:E->qiF) (x:E):Prop:=
 ∀ i j:Fin 3,ContDiffAt ℝ ∞ (fun y=>f y i j) x
lemma SmoothMat3At.congr_of_eventuallyEq {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {f g:E->qiF} {x:E} (hf:SmoothMat3At f x) (hfg:g =ᶠ[𝓝 x] f) :
 SmoothMat3At g x:=
 fun i j=>(hf i j).congr_of_eventuallyEq (hfg.mono fun y hy=>gF (gF hy i) j)
lemma SmoothMat3At.mul {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {f g:E->qiF} {x:E} (hf:SmoothMat3At f x) (hg:SmoothMat3At g x) :
 SmoothMat3At (fun y=>f y*g y) x:=by
 intro i j;have hE:(fun y=>(f y*g y) i j)=fun y=>∑ k:Fin 3,f y i k*g y k j:=by ext y;simp[mA]
 rw[hE];exact cSum fun k _=>(hf i k).mul (hg k j)
lemma SmoothMat3At.conjTranspose {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {f:E->qiF} {x:E} (hf:SmoothMat3At f x) :
 SmoothMat3At (fun y=>(f y)ᴴ) x:=by
 intro i j;exact (cJ _).comp x (hf j i)
lemma q0 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {a:E->ℂ} {r:E->ℝ} {x:E}
 (ha:ContDiffAt ℝ ∞ a x) (hr:ContDiffAt ℝ ∞ r x) (hr0:r x≠0) :
 ContDiffAt ℝ ∞ (fun y=>a y/(r y:ℂ)) x:=by
 have hE:(fun y=>a y/(r y:ℂ))=fun y=>a y*(((r y)⁻¹ : ℝ):ℂ):=by ext y;rw[div_eq_mul_inv,Complex.ofReal_inv]
 rw[hE];exact ha.mul (oR.contDiffAt.comp x (hr.inv hr0))
lemma qbW {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {a b c:E->ℂ} {x:E}
 (ha:ContDiffAt ℝ ∞ a x) (hb:ContDiffAt ℝ ∞ b x) (hc:ContDiffAt ℝ ∞ c x) :
 SmoothMat3At (fun y=>qij (a y) (b y) (c y)) x:=by
 intro i j;fin_cases i<;>fin_cases j<;>simp[qij,ha,hb,hc,aK]
lemma qcp {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {a:E->ℂ} {x:E} (ha:ContDiffAt ℝ ∞ a x) :
 ContDiffAt ℝ ∞ (fun y=>normSq (a y)) x:=by
 have hE:(fun y=>normSq (a y))=fun y=>(a y).re*(a y).re+(a y).im*(a y).im:=by ext y;simp[cN]
 rw[hE]
 exact ((rM.contDiffAt.comp x ha).mul (rM.contDiffAt.comp x ha)).add
  ((iM.contDiffAt.comp x ha).mul
  (iM.contDiffAt.comp x ha))
lemma qby {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {a b:E->ℂ} {x:E}
 (ha:ContDiffAt ℝ ∞ a x) (hb:ContDiffAt ℝ ∞ b x)
 (hX:0 < normSq (a x)+normSq (b x)) :
 SmoothMat3At (fun y=>qhG (a y) (b y)) x:=by
 have hr:ContDiffAt ℝ ∞ (fun y=>sqrt (normSq (a y)+normSq (b y))) x:=
  ((qcp ha).add (qcp hb)).sqrt (ne_of_gt hX)
 have hr0:sqrt (normSq (a x)+normSq (b x))≠0:=
  ne_of_gt (sP.mpr hX)
 have ha':ContDiffAt ℝ ∞ (fun y=>conj (a y)) x:=
  (cJ _).comp x ha
 have hb':ContDiffAt ℝ ∞ (fun y=>conj (b y)) x:=
  (cJ _).comp x hb
 intro i j;fin_cases i<;>fin_cases j<;>simp only[qhG,Matrix.of_apply,cZ,cO,cW,Matrix.vecHead,Matrix.vecTail,Fin.isValue]
 {exact q0 ha hr hr0}
 {exact q0 hb hr hr0}
 {exact aK}
 {exact q0 hb'.neg hr hr0}
 {exact q0 ha' hr hr0}
 {exact aK}
 {exact aK}
 {exact aK}
 {exact aK}
lemma qbz {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {a b:E->ℂ} {x:E}
 (ha:ContDiffAt ℝ ∞ a x) (hb:ContDiffAt ℝ ∞ b x)
 (hX:0 < normSq (a x)+normSq (b x)) :
 SmoothMat3At (fun y=>qhH (a y) (b y)) x:=by
 have hr:ContDiffAt ℝ ∞ (fun y=>sqrt (normSq (a y)+normSq (b y))) x:=
  ((qcp ha).add (qcp hb)).sqrt (ne_of_gt hX)
 have hr0:sqrt (normSq (a x)+normSq (b x))≠0:=
  ne_of_gt (sP.mpr hX)
 have ha':ContDiffAt ℝ ∞ (fun y=>conj (a y)) x:=
  (cJ _).comp x ha
 have hb':ContDiffAt ℝ ∞ (fun y=>conj (b y)) x:=
  (cJ _).comp x hb
 intro i j;fin_cases i<;>fin_cases j<;>simp only[qhH,Matrix.of_apply,cZ,cO,cW,Matrix.vecHead,Matrix.vecTail,Fin.isValue]
 {exact aK}
 {exact aK}
 {exact aK}
 {exact aK}
 {exact q0 ha hr hr0}
 {exact q0 hb hr hr0}
 {exact aK}
 {exact q0 hb'.neg hr hr0}
 {exact q0 ha' hr hr0}
lemma qbA {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {a b:E->ℂ} {x:E}
 (ha:ContDiffAt ℝ ∞ a x) (hb:ContDiffAt ℝ ∞ b x)
 (hX:0 < normSq (a x)+normSq (b x)) :
 SmoothMat3At (fun y=>qhI (a y) (b y)) x:=by
 have hr:ContDiffAt ℝ ∞ (fun y=>sqrt (normSq (a y)+normSq (b y))) x:=
  ((qcp ha).add (qcp hb)).sqrt (ne_of_gt hX)
 have hr0:sqrt (normSq (a x)+normSq (b x))≠0:=
  ne_of_gt (sP.mpr hX)
 have ha':ContDiffAt ℝ ∞ (fun y=>conj (a y)) x:=
  (cJ _).comp x ha
 have hb':ContDiffAt ℝ ∞ (fun y=>conj (b y)) x:=
  (cJ _).comp x hb
 intro i j;fin_cases i<;>fin_cases j<;>simp only[qhI,Matrix.of_apply,cZ,cO,cW,Matrix.vecHead,Matrix.vecTail,Fin.isValue]
 {exact q0 ha hr hr0}
 {exact aK}
 {exact q0 hb hr hr0}
 {exact aK}
 {exact aK}
 {exact aK}
 {exact q0 hb'.neg hr hr0}
 {exact aK}
 {exact q0 ha' hr hr0}
lemma qcQ {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {θ : E->ℝ} {x:E} (hθ : ContDiffAt ℝ ∞ θ x) :
 SmoothMat3At (fun y=>R12 (θ y)) x:=by
 have hc:ContDiffAt ℝ ∞ (fun y=>(cos (θ y):ℂ)) x:=
  oR.contDiffAt.comp x (rK.contDiffAt.comp x hθ)
 have hs:ContDiffAt ℝ ∞ (fun y=>(sin (θ y):ℂ)) x:=
  oR.contDiffAt.comp x (rS.contDiffAt.comp x hθ)
 intro i j
 fin_cases i<;>fin_cases j <;>
  simp only[R12,Matrix.of_apply,cZ,cO,cW,Matrix.vecHead,Matrix.vecTail,Fin.isValue]
 {exact hc}
 {exact hs.neg}
 {exact aK}
 {exact hs}
 {exact hc}
 {exact aK}
 {exact aK}
 {exact aK}
 {exact aK}
lemma qcR {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {θ : E->ℝ} {x:E} (hθ : ContDiffAt ℝ ∞ θ x) :
 SmoothMat3At (fun y=>R13 (θ y)) x:=by
 have hc:ContDiffAt ℝ ∞ (fun y=>(cos (θ y):ℂ)) x:=
  oR.contDiffAt.comp x (rK.contDiffAt.comp x hθ)
 have hs:ContDiffAt ℝ ∞ (fun y=>(sin (θ y):ℂ)) x:=
  oR.contDiffAt.comp x (rS.contDiffAt.comp x hθ)
 intro i j
 fin_cases i<;>fin_cases j <;>
  simp only[R13,Matrix.of_apply,cZ,cO,cW,Matrix.vecHead,Matrix.vecTail,Fin.isValue]
 {exact hc}
 {exact aK}
 {exact hs.neg}
 {exact aK}
 {exact aK}
 {exact aK}
 {exact hs}
 {exact aK}
 {exact hc}
lemma qcS {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {θ : E->ℝ} {x:E} (hθ : ContDiffAt ℝ ∞ θ x) :
 SmoothMat3At (fun y=>R23 (θ y)) x:=by
 have hc:ContDiffAt ℝ ∞ (fun y=>(cos (θ y):ℂ)) x:=
  oR.contDiffAt.comp x (rK.contDiffAt.comp x hθ)
 have hs:ContDiffAt ℝ ∞ (fun y=>(sin (θ y):ℂ)) x:=
  oR.contDiffAt.comp x (rS.contDiffAt.comp x hθ)
 intro i j
 fin_cases i<;>fin_cases j <;>
  simp only[R23,Matrix.of_apply,cZ,cO,cW,Matrix.vecHead,Matrix.vecTail,Fin.isValue]
 {exact aK}
 {exact aK}
 {exact aK}
 {exact aK}
 {exact hc}
 {exact hs.neg}
 {exact aK}
 {exact hs}
 {exact hc}
def qiG (a b x:ℝ):ℝ:=smoothTransition ((x-a)/(b-a))
lemma qel (a b:ℝ):ContDiff ℝ ∞ (qiG a b):=by
 have hst:ContDiff ℝ ∞ smoothTransition:=Real.smoothTransition.contDiff (n:=⊤);exact hst.comp ((dI.sub dK).div_const (b-a))
lemma qgE {a b x:ℝ} (hab:a < b) (hx:x<=a):qiG a b x=0:=
 sT0 (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
lemma qg8 {a b x:ℝ} (hab:a < b) (hx:b<=x):qiG a b x=1:=
 sT1 (by rw[one_le_div (by linarith)];linarith)
lemma qe2 (a b x:ℝ):0<=qiG a b x/\qiG a b x<=1:=
 ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
lemma qdn {a:ℂ} (ha:0 < normSq a) :
 normSq (a/(sqrt (normSq a):ℂ))=1:=by
 rw[map_div₀,nR,<- sq,sQ (le_of_lt ha),div_self (ne_of_gt ha)]
lemma qbe {a b:ℂ} (h:0 < normSq a+normSq b) :
 normSq (a/(sqrt (normSq a+normSq b):ℂ)) + normSq (b/(sqrt (normSq a+normSq b):ℂ))=1:=by
 rw[map_div₀,map_div₀,nR,<- sq,sQ (le_of_lt h),<- add_div,div_self (ne_of_gt h)]
def A1 (ve vf:ℂ):qiF:=qhI vf (conj ve)
def B1 (ve vf:ℂ):qiF:=qhH vf ve
def qhJ (s:ℝ) (v:ℂ):qiF:=
 qhI (((1-s:ℝ):ℂ)*conj v+(s:ℂ)) ((sin (pi*s):ℝ):ℂ)
lemma qga {s:ℝ} (hs0:0<=s) (hs1:s<=1) {v:ℂ} (hv:normSq v=1) :
 0 < normSq (((1-s:ℝ):ℂ)*conj v+(s:ℂ)) + normSq ((sin (pi*s):ℝ):ℂ):=by
 by_cases h0:s=0
 {subst h0;simp[hv]}
 {by_cases h1:s=1
  {subst h1;simp}
  {have hhF:0 < sin (pi*s):=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos pP (lt_of_le_of_ne hs0 (Ne.symm h0)))
     (by nlinarith [pP,lt_of_le_of_ne hs1 h1])
   have hZ:0 < normSq ((sin (pi*s):ℝ):ℂ):=by rw[nR];exact mul_pos hhF hhF
   linarith [nN (((1-s:ℝ):ℂ)*conj v+(s:ℂ))]}}
lemma qfF {v:ℂ} (hv:normSq v=1) :
 qhJ 0 v=qij (conj v) 1 v:=by
 have hns:normSq (conj v)=1:=by rw[nC,hv]
 ext i j;fin_cases i<;>fin_cases j<;>simp[qhJ,qhI,qij,hns]
lemma qgb (v:ℂ):qhJ 1 v=1:=by
 ext i j;fin_cases i<;>fin_cases j<;>simp[qhJ,qhI,Real.sin_pi]
lemma qbf {vc vd:ℂ} (hw:normSq vc+normSq vd=1) :
 (R13 (pi/2)*R12 (pi/2))*B1 vc vd * (R13 (pi/2)*R12 (pi/2))ᴴ=(A1 vc vd)ᴴ:=by
 have hr:sqrt (normSq vd+normSq vc)=1:=by rw[add_comm,hw,Real.sqrt_one]
 have hr':sqrt (normSq vd+normSq (conj vc))=1:=by rw[nC,add_comm,hw,Real.sqrt_one]
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[R13,R12,B1,A1,qhH,qhI,hr,hr',cP2,sP2,mA,f3]
def qik (t:ℝ) (vc vd v:ℂ):qiF:=
 let s1:=qiG 0 (1/3) t;let s2:=qiG (1/3) (2/3) t;let s3:=qiG (2/3) 1 t;let P:=R13 (pi/2*s2)*R12 (pi/2*s2);let Q:=R13 (pi/2*s3)
 (Q*qij v 1 1*Qᴴ)*(P*B1 vc vd*Pᴴ)*qhJ s1 v*A1 vc vd
lemma qgc {vc vd v:ℂ} (hv:normSq v=1) :
    qik 0 vc vd v=B1 vc vd*qij 1 1 v*A1 vc vd:=by
  have hs1:qiG 0 (1/3) 0=0:=qgE (by norm_num) (le_refl 0);have hs2:qiG (1/3) (2/3) 0=0:=qgE (by norm_num) (by norm_num);have hs3:qiG (2/3) 1 0=0:=qgE (by norm_num) (by norm_num);have hlP:R12 0=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[R12]
  have hgJ:R13 0=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[R13]
  unfold qik;simp only[hs1,hs2,hs3,mul_zero,hlP,hgJ,m1R,m1L,Matrix.conjTranspose_one,qfF hv]
  have hfV:qij v 1 1*B1 vc vd=B1 vc vd*qij v 1 1:=by
    ext i j;fin_cases i<;>fin_cases j <;>
      simp[qij,B1,qhH,mA,f3]
  have hoc:qij v 1 1*qij (conj v) 1 v=qij 1 1 v:=by rw[qgC,qbd hv,one_mul,one_mul]
  calc qij v 1 1*B1 vc vd*qij (conj v) 1 v*A1 vc vd
      = B1 vc vd*(qij v 1 1*qij (conj v) 1 v)*A1 vc vd:=by rw[hfV];simp only[mC]
    _=B1 vc vd*qij 1 1 v*A1 vc vd:=by rw[hoc]
lemma qgF {vc vd v:ℂ} (hw:normSq vc+normSq vd=1) :
 qik 1 vc vd v=qij 1 1 v:=by
 have hs1:qiG 0 (1/3) 1=1:=qg8 (by norm_num) (by norm_num);have hs2:qiG (1/3) (2/3) 1=1:=qg8 (by norm_num) (by norm_num);have hs3:qiG (2/3) 1 1=1:=qg8 (by norm_num) (le_refl 1);unfold qik;simp only[hs1,hs2,hs3,mul_one,qgb,m1R];rw[qbf hw,mC];have hA:(A1 vc vd)ᴴ*A1 vc vd=1:=by apply qdO;rw[nC,add_comm,hw];norm_num
 rw[hA,m1R];have hrm:R13 (pi/2)=!![0,0,-1;0,1,0;1,0,0]:=by unfold R13;rw[cP2,sP2];simp
 rw[hrm];ext i j
 fin_cases i<;>fin_cases j <;>
  simp[qij,mA,Matrix.vecMul,dotProduct,f3]
lemma qem (t:ℝ) {vc vd v:ℂ}
 (hw:normSq vc+normSq vd=1) (hv:normSq v=1) :
 (qik t vc vd v)ᴴ*qik t vc vd v=1:=by
 unfold qik;have hA:(A1 vc vd)ᴴ*A1 vc vd=1:=by apply qdO;rw[nC,add_comm,hw];norm_num
 have hB:(B1 vc vd)ᴴ*B1 vc vd=1:=by apply qdN;rw[add_comm,hw];norm_num
 have hD:(qij v 1 1)ᴴ*qij v 1 1=1:=qek hv (by simp) (by simp)
 have hP:(R13 (pi/2*qiG (1/3) (2/3) t) * R12 (pi/2*qiG (1/3) (2/3) t))ᴴ * (R13 (pi/2*qiG (1/3) (2/3) t) * R12 (pi/2*qiG (1/3) (2/3) t))=1:=
  qfB (qfD _) (qfC _)
 have hQ:(R13 (pi/2*qiG (2/3) 1 t))ᴴ * R13 (pi/2*qiG (2/3) 1 t)=1:=qfD _
 have hL:(qhJ (qiG 0 (1/3) t) v)ᴴ*qhJ (qiG 0 (1/3) t) v=1:=by
  apply qdO;have hbD:=qe2 0 (1/3) t;exact qga hbD.1 hbD.2 hv
 exact qfB
  (qfB (qfB (qfB (qfB hQ hD) (qZ hQ)) (qfB (qfB hP hB) (qZ hP))) hL)
  hA
lemma qe3 {vc vd u:ℂ} (hw:normSq vc+normSq vd=1)
    (hu:normSq u=1) :
    B1 (vc*u^2) (vd*(conj u)^3)*A1 (vc*u^2) (vd*(conj u)^3) = qij ((conj u)^3) ((conj u)^3) ((conj u)^2) * (B1 vc vd*qij 1 1 (u^7)*A1 vc vd)*qij 1 1 u:=by
  have hw':normSq vd+normSq vc=1:=by linarith
  have hb5:conj u*u=1:=qbc hu
  have hp2:(conj u)^2*u^2=1:=by
    calc (conj u)^2*u^2=(conj u*u)^2:=by ring
      _=1:=by rw[hb5];ring
  have hp3:(conj u)^3*u^3=1:=by
    calc (conj u)^3*u^3=(conj u*u)^3:=by ring
      _=1:=by rw[hb5];ring
  ext i j
  fin_cases i<;>fin_cases j <;>
    simp[B1,A1,qhH,qhI,qij,hu,hw',mA,Matrix.vecMul,dotProduct,f3]
  {ring}
  {linear_combination -conj vc*(conj u)^2*hb5}
  {linear_combination -vc^2*u^4*hp3}
  {ring}
  {linear_combination -vc*conj vd*u^5*hp3}
  {linear_combination -conj vd*vc*u^5*hp2}
  {ring}
  {linear_combination -conj vd^2*u^6*hp2}
def F1 (z:Fin 3->ℂ):qiF:=
 let hbx:=normSq (z 2);let hcT:=normSq (z 0)+normSq (z 1)
 if hbx<=1/16 then
  let r12:ℂ:=(sqrt hcT:ℂ)
  B1 (z 0/r12) (z 1/r12)*A1 (z 0/r12) (z 1/r12)
 else if 3/4<=hbx then
  let u:=z 2/(sqrt hbx:ℂ)
  qij ((conj u)^3) ((conj u)^3) (u^6)
 else
  let r12:ℂ:=(sqrt hcT:ℂ);let u:=z 2/(sqrt hbx:ℂ);let vc:=(z 0/r12)*(conj u)^2;let vd:=(z 1/r12)*u^3;let v:=u^7;let t:=qiG (1/16) (3/4) hbx
  qij ((conj u)^3) ((conj u)^3) ((conj u)^2) * qik t vc vd v*qij 1 1 u
def qil (z:Fin 3->ℂ):qiF:=
 let hbx:=normSq (z 2);let hcT:=normSq (z 0)+normSq (z 1);let r12:ℂ:=(sqrt hcT:ℂ);let u:=z 2/(sqrt hbx:ℂ);let vc:=(z 0/r12)*(conj u)^2;let vd:=(z 1/r12)*u^3;let v:=u^7;let t:=qiG (1/16) (3/4) hbx
 qij ((conj u)^3) ((conj u)^3) ((conj u)^2) * qik t vc vd v*qij 1 1 u
lemma qfG {z:Fin 3->ℂ} (h3:0 < normSq (z 2))
    (h12:0 < normSq (z 0)+normSq (z 1)) :
    F1 z=qil z:=by
  set hbx:=normSq (z 2);set hcT:=normSq (z 0)+normSq (z 1);set r12:ℂ:=(sqrt hcT:ℂ);set u:=z 2/(sqrt hbx:ℂ);have hu:normSq u=1:=qdn h3;have huc:normSq (conj u)=1:=by rw[nC,hu]
  have hb5:conj u*u=1:=qbc hu;set vc:=(z 0/r12)*(conj u)^2;set vd:=(z 1/r12)*u^3
  have hw:normSq vc+normSq vd=1:=by
    simp only[vc,vd,map_mul,map_pow,hu,huc,one_pow,mul_one];exact qbe h12
  have hv:normSq (u^7)=1:=by rw[map_pow,hu,one_pow]
  have hz0:vc*u^2=z 0/r12:=by
    dsimp only[vc]
    calc (z 0/r12)*(conj u)^2*u^2
        = (z 0/r12)*(conj u*u)^2:=by ring
      _=z 0/r12:=by rw[hb5];ring
  have hz1:vd*(conj u)^3=z 1/r12:=by
    dsimp only[vd]
    calc (z 1/r12)*u^3*(conj u)^3
        = (z 1/r12)*(conj u*u)^3:=by ring
      _=z 1/r12:=by rw[hb5];ring
  unfold F1 qil;dsimp only;split_ifs with hcy hcu
  {have ht0:qiG (1/16) (3/4) hbx=0:=qgE (by norm_num) hcy;change B1 (z 0/r12) (z 1/r12)*A1 (z 0/r12) (z 1/r12) = qij ((conj u)^3) ((conj u)^3) ((conj u)^2) * qik (qiG (1/16) (3/4) hbx) vc vd (u^7)*qij 1 1 u;rw[ht0,qgc hv,<- qe3 hw hu,hz0,hz1]}
  {have ht1:qiG (1/16) (3/4) hbx=1:=qg8 (by norm_num) hcu
   change qij ((conj u)^3) ((conj u)^3) (u^6) = qij ((conj u)^3) ((conj u)^3) ((conj u)^2) * qik (qiG (1/16) (3/4) hbx) vc vd (u^7)*qij 1 1 u;rw[ht1,qgF hw,qgC,qgC];congr 1;ring;ring
   calc u^6=(conj u*u)^2*u^6:=by rw[hb5];ring
     _=(conj u)^2*u^7*u:=by ring}
  {rfl}
lemma qgd {z:Fin 3->ℂ} (hz : ∑ k:Fin 3,normSq (z k)=1) :
 (F1 z)ᴴ*F1 z=1/\F1 z*(F1 z)ᴴ=1:=by
 have hbv:normSq (z 0)+normSq (z 1)+normSq (z 2)=1:=by simpa[f3] using hz
 have hgG:(F1 z)ᴴ*F1 z=1:=by
  unfold F1;dsimp only;split_ifs with hcy hcu
  {have h12:0 < normSq (z 0)+normSq (z 1):=by linarith
   have hp:=qbe h12
   refine qfB ?_ ?_
   {apply qdN;rw[add_comm,hp];norm_num}
   {apply qdO;rw[nC,add_comm,hp];norm_num}}
  {have h3:0 < normSq (z 2):=by linarith
   have hu:=qdn h3;have huc:normSq (conj (z 2/(sqrt (normSq (z 2)):ℂ)))=1:=by rw[nC,hu]
   exact qek (by rw[map_pow,huc,one_pow]) (by rw[map_pow,huc,one_pow])
    (by rw[map_pow,hu,one_pow])}
  {push Not at hcy hcu
   have h3:0 < normSq (z 2):=by linarith
   have h12:0 < normSq (z 0)+normSq (z 1):=by linarith
   have hu:=qdn h3;have huc:normSq (conj (z 2/(sqrt (normSq (z 2)):ℂ)))=1:=by rw[nC,hu]
   have hw:normSq ((z 0/(sqrt (normSq (z 0)+normSq (z 1)):ℂ)) * (conj (z 2/(sqrt (normSq (z 2)):ℂ)))^2) + normSq ((z 1/(sqrt (normSq (z 0)+normSq (z 1)):ℂ)) * (z 2/(sqrt (normSq (z 2)):ℂ))^3)=1:=by
    simp only[map_mul,map_pow,hu,huc,one_pow,mul_one];exact qbe h12
   refine qfB (qfB ?_ (qem _ hw (by rw[map_pow,hu,one_pow]))) ?_
   {exact qek (by rw[map_pow,huc,one_pow]) (by rw[map_pow,huc,one_pow])
     (by rw[map_pow,huc,one_pow])}
   {exact qek (by simp) (by simp) hu}}
 exact ⟨hgG,qY hgG⟩
lemma qfH (m:ℕ) {ve vf:ℂ} (h:normSq ve+normSq vf=1) :
 B1 (qhk m*ve) (qhk (2*m)*vf)*A1 (qhk m*ve) (qhk (2*m)*vf) * qij (qhk m) (qhk m) (qhk (4*m)) =
 qij (qhk (3*m)) (qhk (3*m)) 1*(B1 ve vf*A1 ve vf):=by
 have h':normSq vf+normSq ve=1:=by linarith
 have hnY:conj (qhk m)*qhk m=1:=qbc (qdJ m)
 have hjT:conj (qhk (2*m))*qhk (2*m)=1:=
  qbc (qdJ (2*m))
 have hhg:qhk (2*m)*qhk m=qhk (3*m):=by rw[<- qfw];congr 1;ring
 have hmw:qhk m*qhk m=qhk (2*m):=by rw[<- qfw];congr 1;ring
 have hrw:qhk (4*m)*conj (qhk m)=qhk (3*m):=by
  have h43:qhk (4*m)=qhk (3*m)*qhk m:=by rw[<- qfw];congr 1;ring
  rw[h43];linear_combination qhk (3*m)*hnY
 have hm9:qhk (4*m)*conj (qhk (2*m))=qhk (2*m):=by
  have h42:qhk (4*m)=qhk (2*m)*qhk (2*m):=by rw[<- qfw];congr 1;ring
  rw[h42];linear_combination qhk (2*m)*hjT
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[B1,A1,qhH,qhI,qij,qdJ,h',mA,f3]
 {linear_combination vf*hhg}
 {linear_combination conj ve*hrw}
 {linear_combination ve^2*(qhk m*hmw+hhg)}
 {linear_combination vf*hhg}
 {linear_combination ve*conj vf*(qhk m*hm9+hhg)}
 {linear_combination ve*conj vf*(conj (qhk (2*m))*hmw+hjT)}
 {linear_combination conj ve*hnY}
 {linear_combination conj vf^2*(conj (qhk (2*m))*hm9+hjT)}
lemma qdP (m:ℕ) {z:Fin 3->ℂ} (hz : ∑ k:Fin 3,normSq (z k)=1) :
    F1 (qif m z)*qij (qhk m) (qhk m) (qhk (4*m)) = qij (qhk (3*m)) (qhk (3*m)) 1*F1 z:=by
  have hbv:normSq (z 0)+normSq (z 1)+normSq (z 2)=1:=by simpa[f3] using hz
  have hlE:normSq (qif m z 0)=normSq (z 0):=qeX m z 0;have hg5:normSq (qif m z 1)=normSq (z 1):=qeX m z 1;have hiC:normSq (qif m z 2)=normSq (z 2):=qeX m z 2;have hdn:m*wt 0=m:=by simp[wt]
  have hcO:m*wt 1=2*m:=by simp[wt];ring
  have hdM:m*wt 2=4*m:=by simp[wt];ring
  have hc4:conj (qhk (4*m))=qhk (3*m):=by
    have hbb:qhk (4*m)*qhk (3*m)=1:=by
      rw[<- qfw,qbR]
      have:4*m+3*m=7*m:=by ring
      rw[this,nM]
    exact mul_left_cancel₀ (qdh _) ((qbd (qdJ _)).trans hbb.symm)
  unfold F1;dsimp only;rw[hlE,hg5,hiC];split_ifs with hcy hcu
  {have h12:0 < normSq (z 0)+normSq (z 1):=by linarith
   have hp:=qbe h12;have ha0:qif m z 0/(sqrt (normSq (z 0)+normSq (z 1)):ℂ) = qhk m*(z 0/(sqrt (normSq (z 0)+normSq (z 1)):ℂ)):=by simp[qif,hdn,mul_div_assoc]
   have ha1:qif m z 1/(sqrt (normSq (z 0)+normSq (z 1)):ℂ) = qhk (2*m)*(z 1/(sqrt (normSq (z 0)+normSq (z 1)):ℂ)):=by simp[qif,hcO,mul_div_assoc]
   rw[ha0,ha1];exact qfH m hp}
  {have heT:qif m z 2/(sqrt (normSq (z 2)):ℂ) =
       qhk (4*m)*(z 2/(sqrt (normSq (z 2)):ℂ)):=by
     simp[qif,hdM,mul_div_assoc]
   rw[heT,map_mul,hc4,mul_pow,mul_pow,qgC,qgC]
   have h1:qhk (3*m)^3*qhk m=qhk (3*m):=by
     rw[<- qfx,<- qfw,<- qfy (3*m*3+m),<- qfy (3*m)];congr 1;omega
   have h2:qhk (4*m)^6*qhk (4*m)=1:=by
     rw[<- qfx,<- qfw,qbR]
     have:4*m*6+4*m=7*(4*m):=by ring
     rw[this,nM]
   congr 1
   {linear_combination ((conj (z 2 / ↑√(normSq (z 2))))^3)*h1}
   {linear_combination ((conj (z 2 / ↑√(normSq (z 2))))^3)*h1}
   {linear_combination ((z 2 / ↑√(normSq (z 2)))^6)*h2}}
  {set u:=z 2/(sqrt (normSq (z 2)):ℂ)
   set r12:ℂ:=(sqrt (normSq (z 0)+normSq (z 1)):ℂ);have heT:qif m z 2/(sqrt (normSq (z 2)):ℂ)=qhk (4*m)*u:=by simp[u,qif,hdM,mul_div_assoc]
   have hke:(qif m z 0/r12)*(conj (qhk (4*m)*u))^2 = (z 0/r12)*(conj u)^2:=by
     rw[map_mul,hc4,mul_pow];have ha0:qif m z 0/r12=qhk m*(z 0/r12):=by simp[qif,hdn,mul_div_assoc]
     rw[ha0]
     have h7:qhk m*qhk (3*m)^2=1:=by
       rw[<- qfx,<- qfw,qbR]
       have:m+3*m*2=7*m:=by ring
       rw[this,nM]
     linear_combination ((z 0/r12)*(conj u)^2)*h7
   have hj5:(qif m z 1/r12)*(qhk (4*m)*u)^3=(z 1/r12)*u^3:=by
     rw[mul_pow];have ha1:qif m z 1/r12=qhk (2*m)*(z 1/r12):=by simp[qif,hcO,mul_div_assoc]
     rw[ha1]
     have h7:qhk (2*m)*qhk (4*m)^3=1:=by
       rw[<- qfx,<- qfw,qbR]
       have:2*m+4*m*3=7*(2*m):=by ring
       rw[this,nM]
     linear_combination ((z 1/r12)*u^3)*h7
   have hiW:(qhk (4*m)*u)^7=u^7:=by rw[mul_pow,<- qfx,qbR.mpr (by rw[mul_comm];exact nM _ _),one_mul]
   rw[heT,hke,hj5,hiW,map_mul,hc4,mul_pow,mul_pow]
   set M:=qik (qiG (1/16) (3/4) (normSq (z 2)))
     ((z 0/r12)*(conj u)^2) ((z 1/r12)*u^3) (u^7)
   have hDL:qij (qhk (3*m)^3*(conj u)^3)
       (qhk (3*m)^3*(conj u)^3)
       (qhk (3*m)^2*(conj u)^2) =
       qij (qhk (3*m)) (qhk (3*m)) 1 *
       qij (qhk (6*m)) (qhk (6*m)) (qhk (6*m)) *
       qij ((conj u)^3) ((conj u)^3) ((conj u)^2):=by
     rw[qgC,qgC];have h1:qhk (3*m)^3=qhk (3*m)*qhk (6*m):=by rw[<- qfx,<- qfw];congr 1;ring
     have h2:qhk (3*m)^2=1*qhk (6*m):=by rw[one_mul,<- qfx];congr 1;ring
     rw[h1,h2]
   have hDR:qij 1 1 (qhk (4*m)*u)*qij (qhk m) (qhk m) (qhk (4*m)) = qij (qhk m) (qhk m) (qhk m)*qij 1 1 u:=by
     rw[qgC,qgC]
     have h8:qhk (4*m)*qhk (4*m)=qhk m:=by
       rw[<- qfw,<- qfy (4*m+4*m),<- qfy m];congr 1;omega
     congr 1
     {ring}
     {ring}
     {linear_combination u*h8}
   have hxh:∀ (a b:ℂ) (X:qiF),qij a a a*X*qij b b b=qij (a*b) (a*b) (a*b)*X:=by
     intro a b X
     ext i j;fin_cases i<;>fin_cases j <;>
       simp[qij,mA,f3]<;>ring
   have h61:qhk (6*m)*qhk m=1:=by
     rw[<- qfw,qbR]
     have:6*m+m=7*m:=by ring
     rw[this,nM]
   calc qij (qhk (3*m)^3*(conj u)^3)
           (qhk (3*m)^3*(conj u)^3)
           (qhk (3*m)^2*(conj u)^2)*M *
           qij 1 1 (qhk (4*m)*u)*qij (qhk m) (qhk m) (qhk (4*m))
       = qij (qhk (3*m)) (qhk (3*m)) 1 * (qij (qhk (6*m)) (qhk (6*m)) (qhk (6*m)) * (qij ((conj u)^3) ((conj u)^3) ((conj u)^2)*M) * qij (qhk m) (qhk m) (qhk m))*qij 1 1 u:=by
         rw[hDL,mC,mC,hDR];simp only[mC]
     _=qij (qhk (3*m)) (qhk (3*m)) 1 * (qij (qhk (6*m)*qhk m) (qhk (6*m)*qhk m) (qhk (6*m)*qhk m) * (qij ((conj u)^3) ((conj u)^3) ((conj u)^2)*M)) * qij 1 1 u:=by rw[hxh]
     _=qij (qhk (3*m)) (qhk (3*m)) 1 * (qij ((conj u)^3) ((conj u)^3) ((conj u)^2)*M * qij 1 1 u):=by
         rw[h61,qgD,m1L,mC,mC]}
lemma qdo {z:Fin 3->ℂ} (hz : ∑ k:Fin 3,normSq (z k)=1) :
 SmoothMat3At F1 z:=by
 have hbv:normSq (z 0)+normSq (z 1)+normSq (z 2)=1:=by simpa[f3] using hz
 have hzj:∀ j:Fin 3,ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ=>y j) z:=
  fun j=>(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).contDiff.contDiffAt
 have hns:∀ j:Fin 3,ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ=>normSq (y j)) z:=
  fun j=>qcp (hzj j)
 by_cases hcy:normSq (z 2) < 1/16
 {have h12:0 < normSq (z 0)+normSq (z 1):=by linarith
  have hdk:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
   sqrt (normSq (y 0)+normSq (y 1))) z:=
   ((hns 0).add (hns 1)).sqrt (ne_of_gt h12)
  have hdi:sqrt (normSq (z 0)+normSq (z 1))≠0:=
   ne_of_gt (sP.mpr h12)
  have hgS:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
   y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) z:=
   q0 (hzj 0) hdk hdi
  have hhI:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
   y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) z:=
   q0 (hzj 1) hdk hdi
  have hp:=qbe h12
  have hcd:SmoothMat3At (fun y:Fin 3->ℂ =>
   let r12:ℂ:=(sqrt (normSq (y 0)+normSq (y 1)):ℂ)
   B1 (y 0/r12) (y 1/r12)*A1 (y 0/r12) (y 1/r12)) z:=by
   refine SmoothMat3At.mul ?_ ?_
   {exact qbz hhI hgS (by rw[add_comm,hp];norm_num)}
   {exact qbA hhI ((cJ _).comp z hgS)
     (by rw[nC,add_comm,hp];norm_num)}
  refine hcd.congr_of_eventuallyEq ?_
  have hbz:IsOpen { y:Fin 3->ℂ | normSq (y 2) < 1/16 }:=
   isOpen_lt (nT.comp (cP 2)) cK
  filter_upwards [hbz.mem_nhds hcy] with y hy;unfold F1;dsimp only;rw[if_pos (le_of_lt hy)]}
 {push Not at hcy
  by_cases hcu:3/4 < normSq (z 2)
  {have h3:0 < normSq (z 2):=by linarith
   have hr3:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ=>sqrt (normSq (y 2))) z:=
    (hns 2).sqrt (ne_of_gt h3)
   have heC:sqrt (normSq (z 2))≠0:=ne_of_gt (sP.mpr h3)
   have hu:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ=>y 2/(sqrt (normSq (y 2)):ℂ)) z:=
    q0 (hzj 2) hr3 heC
   have huc:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    conj (y 2/(sqrt (normSq (y 2)):ℂ))) z:=
    (cJ _).comp z hu
   have hcd:SmoothMat3At (fun y:Fin 3->ℂ =>
    let u:=y 2/(sqrt (normSq (y 2)):ℂ)
    qij ((conj u)^3) ((conj u)^3) (u^6)) z:=
    qbW (huc.pow 3) (huc.pow 3) (hu.pow 6)
   refine hcd.congr_of_eventuallyEq ?_
   have hbz:IsOpen { y:Fin 3->ℂ | 3/4 < normSq (y 2) }:=
    isOpen_lt cK (nT.comp (cP 2))
   filter_upwards [hbz.mem_nhds hcu] with y hy;unfold F1;dsimp only;rw[if_neg (by linarith:¬ normSq (y 2)<=1/16),if_pos (le_of_lt hy)]}
  {push Not at hcu
   have h3:0 < normSq (z 2):=by linarith
   have h12:0 < normSq (z 0)+normSq (z 1):=by linarith
   have hr3:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ=>sqrt (normSq (y 2))) z:=
    (hns 2).sqrt (ne_of_gt h3)
   have heC:sqrt (normSq (z 2))≠0:=ne_of_gt (sP.mpr h3)
   have hdk:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    sqrt (normSq (y 0)+normSq (y 1))) z:=
    ((hns 0).add (hns 1)).sqrt (ne_of_gt h12)
   have hdi:sqrt (normSq (z 0)+normSq (z 1))≠0:=
    ne_of_gt (sP.mpr h12)
   have hu:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ=>y 2/(sqrt (normSq (y 2)):ℂ)) z:=
    q0 (hzj 2) hr3 heC
   have huc:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    conj (y 2/(sqrt (normSq (y 2)):ℂ))) z:=
    (cJ _).comp z hu
   have hw1:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    (y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2) z:=
    (q0 (hzj 0) hdk hdi).mul (huc.pow 2)
   have hw2:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    (y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3) z:=
    (q0 (hzj 1) hdk hdi).mul (hu.pow 3)
   have hv:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    (y 2/(sqrt (normSq (y 2)):ℂ))^7) z:=hu.pow 7
   have ht:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ=>qiG (1/16) (3/4) (normSq (y 2))) z:=
    (qel (1/16) (3/4)).contDiffAt.comp z (hns 2)
   have hs1:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    qiG 0 (1/3) (qiG (1/16) (3/4) (normSq (y 2)))) z:=
    (qel 0 (1/3)).contDiffAt.comp z ht
   have hs2:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    qiG (1/3) (2/3) (qiG (1/16) (3/4) (normSq (y 2)))) z:=
    (qel (1/3) (2/3)).contDiffAt.comp z ht
   have hs3:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    qiG (2/3) 1 (qiG (1/16) (3/4) (normSq (y 2)))) z:=
    (qel (2/3) 1).contDiffAt.comp z ht
   have hfm:normSq (z 2/(sqrt (normSq (z 2)):ℂ))=1:=qdn h3;have hls:normSq (conj (z 2/(sqrt (normSq (z 2)):ℂ)))=1:=by rw[nC,hfm]
   have heA:normSq ((z 0/(sqrt (normSq (z 0)+normSq (z 1)):ℂ)) * (conj (z 2/(sqrt (normSq (z 2)):ℂ)))^2) + normSq ((z 1/(sqrt (normSq (z 0)+normSq (z 1)):ℂ)) * (z 2/(sqrt (normSq (z 2)):ℂ))^3)=1:=by
    simp only[map_mul,map_pow,hfm,hls,one_pow,mul_one];exact qbe h12
   have hu3:normSq ((z 2/(sqrt (normSq (z 2)):ℂ))^7)=1:=by rw[map_pow,hfm,one_pow]
   have hA1:SmoothMat3At (fun y:Fin 3->ℂ =>
    A1 ((y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2)
     ((y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3)) z:=
    qbA hw2 ((cJ _).comp z hw1)
     (by rw[nC,add_comm,heA];norm_num)
   have hB1:SmoothMat3At (fun y:Fin 3->ℂ =>
    B1 ((y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2)
     ((y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3)) z:=
    qbz hw2 hw1 (by rw[add_comm,heA];norm_num)
   have ht5:SmoothMat3At (fun y:Fin 3->ℂ =>
    qhJ (qiG 0 (1/3) (qiG (1/16) (3/4) (normSq (y 2))))
     ((y 2/(sqrt (normSq (y 2)):ℂ))^7)) z:=by
    refine qbA ?_ ?_ ?_
    {exact ((oR.contDiffAt.comp z (aK.sub hs1)).mul
      ((cJ _).comp z hv)).add
      (oR.contDiffAt.comp z hs1)}
    {exact oR.contDiffAt.comp z
      (rS.contDiffAt.comp z (aK.mul hs1))}
    {have hm:=qe2 0 (1/3) (qiG (1/16) (3/4) (normSq (z 2)));exact qga hm.1 hm.2 hu3}
   have hP:SmoothMat3At (fun y:Fin 3->ℂ =>
    R13 (pi/2*qiG (1/3) (2/3) (qiG (1/16) (3/4) (normSq (y 2)))) *
    R12 (pi/2*qiG (1/3) (2/3) (qiG (1/16) (3/4) (normSq (y 2))))) z:=
    (qcR (aK.mul hs2)).mul
     (qcQ (aK.mul hs2))
   have hQ:SmoothMat3At (fun y:Fin 3->ℂ =>
    R13 (pi/2*qiG (2/3) 1 (qiG (1/16) (3/4) (normSq (y 2))))) z:=
    qcR (aK.mul hs3)
   have hM1:SmoothMat3At (fun y:Fin 3->ℂ =>
    qik (qiG (1/16) (3/4) (normSq (y 2)))
     ((y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2)
     ((y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3)
     ((y 2/(sqrt (normSq (y 2)):ℂ))^7)) z:=by
    unfold qik;exact (((((hQ.mul (qbW hv aK aK)).mul hQ.conjTranspose).mul ((hP.mul hB1).mul hP.conjTranspose)).mul ht5).mul hA1)
   have hrK:SmoothMat3At qil z:=
    ((qbW (huc.pow 3) (huc.pow 3) (huc.pow 2)).mul hM1).mul
     (qbW aK aK hu)
   refine hrK.congr_of_eventuallyEq ?_
   have hbz:IsOpen { y:Fin 3->ℂ | 0 < normSq (y 2) ∧
    0 < normSq (y 0)+normSq (y 1) }:=
    (isOpen_lt cK (nT.comp (cP 2))).inter
     (isOpen_lt cK ((nT.comp (cP 0)).add (nT.comp (cP 1))))
   filter_upwards [hbz.mem_nhds ⟨h3,h12⟩] with y hy;exact qfG hy.1 hy.2}}
end P.B
noncomputable section
namespace P.B2
open scoped ContDiff Topology Matrix
open Set hiding pi
open P.L P.B
def A2 (ve vf:ℂ):qiF:=qhG (conj ve) (conj vf)
def B2 (ve vf:ℂ):qiF:=qhH (conj ve) (conj vf)
def C2 (ve vf:ℂ):qiF:=qhH (conj vf) (ve^2)
lemma qe4 {vc vd:ℂ} (hw:normSq vc+normSq vd=1) :
 0 < normSq (conj vd)+normSq (vc^2):=by
 rw[nC,map_pow];have h1:0<=normSq vc:=nN vc;have h2:0<=normSq vd:=nN vd
 by_cases h:normSq vd=0
 {have:normSq vc=1:=by linarith
  rw[h,this];norm_num}
 {have:0 < normSq vd:=lt_of_le_of_ne h2 (Ne.symm h)
  nlinarith}
lemma qcT {vc vd:ℂ} (hw:normSq vc+normSq vd=1) :
 (R23 (-(pi/2))*R13 (-(pi/2)))*A2 vc vd * (R23 (-(pi/2))*R13 (-(pi/2)))ᴴ=B2 vc vd:=by
 have he2:R23 (-(pi/2))=!![1,0,0;0,0,1;0,-1,0]:=by unfold R23;rw[Real.cos_neg,Real.sin_neg,cP2,sP2];simp
 have hgJ:R13 (-(pi/2))=!![0,0,1;0,1,0;-1,0,0]:=by unfold R13;rw[Real.cos_neg,Real.sin_neg,cP2,sP2];simp
 rw[he2,hgJ];ext i j
 fin_cases i<;>fin_cases j <;>
  simp[A2,B2,qhG,qhH,hw,mA,Matrix.vecMul,dotProduct,f3]
lemma qe5 {vc vd:ℂ} (hw:normSq vc+normSq vd=1) :
 B2 vc vd*B2 vc vd = qhH ((conj vc)^2-(normSq vd:ℂ))
   (((2*vc.re:ℝ):ℂ)*conj vd):=by
 have hmG:(2:ℂ)*(vc.re:ℂ)=vc+conj vc:=by apply Complex.ext<;>simp[two_mul]
 have h1:normSq ((conj vc)^2-(normSq vd:ℂ)) = (vc.re^2-vc.im^2-normSq vd)^2+(2*vc.re*vc.im)^2:=by simp[cN,sq];ring
 have h3:vc.re^2+vc.im^2+normSq vd=1:=by linarith [show normSq vc=vc.re^2+vc.im^2 by rw[cN];ring]
 have hns':normSq ((conj vc)^2-(normSq vd:ℂ)) + 2*2*(vc.re*vc.re)*normSq vd=1:=by rw[h1];nlinarith [sq_nonneg (vc.re^2+vc.im^2+normSq vd-1)]
 have hns'':normSq ((conj vc)^2-(normSq vd:ℂ)) + 2*2*vc.re*vc.re*normSq vd=1:=by linarith
 have hml:conj vd*vd=(normSq vd:ℂ):=by rw[mul_comm,mJ]
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[B2,qhH,hw,hns',hns'',mA,f3]
 {linear_combination -hml}
 {rw[hmG];ring}
 {rw[map_ofNat,hmG];ring}
 {linear_combination -hml}
lemma qcq {vc vd:ℂ} (hw:normSq vc+normSq vd=1) :
    C2 vc vd*R23 (pi/2)*qhH ((conj vc)^2) (conj vd)=1:=by
  have hX:0 < normSq vd+normSq vc^2:=by simpa[nC,map_pow] using qe4 hw
  have hpos':normSq vc^2+normSq vd=normSq vd+normSq vc^2:=
    add_comm _ _
  have hr:(sqrt (normSq vd+normSq vc^2):ℂ)≠0:=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (sP.mpr hX))
  have hr2:(sqrt (normSq vd+normSq vc^2):ℂ)^2 = (normSq vd:ℂ)+(normSq vc:ℂ)^2:=by
    have:sqrt (normSq vd+normSq vc^2)^2 = normSq vd+normSq vc^2:=sQ (le_of_lt hX)
    exact_mod_cast this
  have he2:R23 (pi/2)=!![1,0,0;0,0,-1;0,1,0]:=by unfold R23;rw[cP2,sP2];simp
  have h1:conj vd*vd=(normSq vd:ℂ):=by rw[mul_comm,mJ]
  have h2:vc^2*(conj vc)^2=(normSq vc:ℂ)^2:=by
    calc vc^2*(conj vc)^2=(vc*conj vc)^2:=by ring
      _=(normSq vc:ℂ)^2:=by rw[mJ]
  rw[he2];ext i j
  fin_cases i<;>fin_cases j <;>
    simp[C2,qhH,hpos',mA,Matrix.vecMul,dotProduct,f3]
  {field_simp [hr];linear_combination h1+h2-hr2}
  {field_simp [hr];ring}
  {field_simp [hr];ring}
  {field_simp [hr];linear_combination h1+h2-hr2}
lemma qdQ {t:ℝ} {vc vd:ℂ} (hw:normSq vc+normSq vd=1) :
 let s2:=qiG (11/20) (14/20) t;let s3:=qiG (14/20) (17/20) t;let a:=(conj vc)^2-(((1-s2:ℝ):ℂ)*(normSq vd:ℂ));let ph:=exp (((pi/2*(1-s3):ℝ):ℂ)*Complex.I);let b:=(((2*(1-s2)*vc.re:ℝ):ℂ)+ph*(s2:ℂ))*conj vd
 0 < normSq a+normSq b:=by
 dsimp only;set s2:=qiG (11/20) (14/20) t;set s3:=qiG (14/20) (17/20) t;set a:=(conj vc)^2-(((1-s2:ℝ):ℂ)*(normSq vd:ℂ));set ph:=exp (((pi/2*(1-s3):ℝ):ℂ)*Complex.I);set heE:=((2*(1-s2)*vc.re:ℝ):ℂ)+ph*(s2:ℂ);set b:=heE*conj vd
 by_contra hle
 push Not at hle;have ha0:a=0:=Complex.normSq_eq_zero.mp (by linarith [nN a,nN b]);have hb0:b=0:=Complex.normSq_eq_zero.mp (by linarith [nN a,nN b])
 by_cases hw2:vd=0
 {have htc:normSq vc=1:=by simp[hw2] at hw;exact hw
  have hkw:(conj vc)^2=0:=by simpa[a,hw2] using ha0
  have hvm:vc=0:=by
   have:conj vc=0:=eq_zero_of_pow_eq_zero hkw
   simpa using gA (conj) this
  simp[hvm] at htc}
 {have hlo:heE=0:=by
   have hqf:conj vd≠0:=by intro h;apply hw2;simpa using gA (conj) h
   exact (mul_eq_zero.mp hb0).resolve_right hqf
  by_cases hmP:t<=14/20
  {have huZ:s3=0:=qgE (by norm_num) (by linarith)
   have hph:ph=Complex.I:=by dsimp only[ph];rw[huZ];simp[Complex.exp_pi_div_two_mul_I]
   have him:heE.im=s2:=by dsimp only[heE];rw[hph];simp
   have hl6:s2=0:=by rw[<- him,hlo];simp
   have hg5:normSq a+normSq b=1:=by
    have hkw:a=(conj vc)^2-(normSq vd:ℂ):=by dsimp only[a];rw[hl6];simp
    have hvz:b=((2*vc.re:ℝ):ℂ)*conj vd:=by dsimp only[b,heE];rw[hl6];simp
    rw[hkw,hvz];have h1:normSq ((conj vc)^2-(normSq vd:ℂ)) = (vc.re^2-vc.im^2-normSq vd)^2+(2*vc.re*vc.im)^2:=by simp[cN,sq];ring
    have h2:normSq (((2*vc.re:ℝ):ℂ)*conj vd) = 4*vc.re^2*normSq vd:=by rw[map_mul,nR,nC];ring
    have h3:vc.re^2+vc.im^2+normSq vd=1:=by linarith [show normSq vc=vc.re^2+vc.im^2 by rw[cN];ring]
    rw[h1,h2];nlinarith [sq_nonneg (vc.re^2+vc.im^2+normSq vd-1)]
   linarith}
  {push Not at hmP
   have hwn:s2=1:=qg8 (by norm_num) (le_of_lt hmP);have hwu:heE=ph:=by dsimp only[heE];rw[hwn];simp
   rw[hwu] at hlo;exact Complex.exp_ne_zero _ hlo}}
def qhK (t:ℝ) (vc vd:ℂ):qiF:=
 let s1:=qiG (1/20) (9/20) t;let Q:=R23 (-(pi/2)*s1)*R13 (-(pi/2)*s1)
 C2 vc vd*B2 vc vd*(Q*A2 vc vd*Qᴴ)
def qhn (t:ℝ) (vc vd:ℂ):qiF:=
 let s2:=qiG (11/20) (14/20) t;let s3:=qiG (14/20) (17/20) t;let s4:=qiG (17/20) (19/20) t;let a:=(conj vc)^2-(((1-s2:ℝ):ℂ)*(normSq vd:ℂ));let ph:=exp (((pi/2*(1-s3):ℝ):ℂ)*Complex.I);let b:=(((2*(1-s2)*vc.re:ℝ):ℂ)+ph*(s2:ℂ))*conj vd
 C2 vc vd*R23 (pi/2*s4)*qhH a b
def H2 (t:ℝ) (vc vd:ℂ):qiF:=
 if t<=1/2 then qhK t vc vd else qhn t vc vd
lemma q3 {t:ℝ} (ht1:9/20<=t) (ht2:t<=11/20)
 {vc vd:ℂ} (hw:normSq vc+normSq vd=1) :
 qhK t vc vd=qhn t vc vd:=by
 have hs1:qiG (1/20) (9/20) t=1:=qg8 (by norm_num) ht1;have hs2:qiG (11/20) (14/20) t=0:=qgE (by norm_num) ht2;have hs4:qiG (17/20) (19/20) t=0:=qgE (by norm_num) (by linarith);have he2:R23 0=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[R23]
 unfold qhK qhn;dsimp only;rw[hs1,hs2,hs4,mul_one,mul_zero,he2,m1R,qcT hw,mC,qe5 hw];simp
lemma qe6 {t:ℝ} (ht:t<=11/20) {vc vd:ℂ}
 (hw:normSq vc+normSq vd=1) :
 H2 t vc vd=qhK t vc vd:=by
 unfold H2;split_ifs with h
 {rfl}
 {push Not at h;exact (q3 (by linarith) ht hw).symm}
lemma qen {t:ℝ} (ht:9/20<=t) {vc vd:ℂ}
 (hw:normSq vc+normSq vd=1) :
 H2 t vc vd=qhn t vc vd:=by
 unfold H2;split_ifs with h
 {exact q3 ht (by linarith) hw}
 {rfl}
lemma qho {vc vd:ℂ} :
 H2 0 vc vd=C2 vc vd*B2 vc vd*A2 vc vd:=by
 have hs1:qiG (1/20) (9/20) 0=0:=qgE (by norm_num) (by norm_num);have hgJ:R13 0=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[R13]
 have he2:R23 0=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[R23]
 unfold H2 qhK;rw[if_pos (by norm_num:(0:ℝ)<=1/2)];dsimp only;rw[hs1,mul_zero,hgJ,he2,m1R,m1L,Matrix.conjTranspose_one,m1R]
lemma qhL {vc vd:ℂ} (hw:normSq vc+normSq vd=1) :
 H2 1 vc vd=1:=by
 have hs2:qiG (11/20) (14/20) 1=1:=qg8 (by norm_num) (by norm_num);have hs3:qiG (14/20) (17/20) 1=1:=qg8 (by norm_num) (by norm_num);have hs4:qiG (17/20) (19/20) 1=1:=qg8 (by norm_num) (by norm_num);unfold H2 qhn;rw[if_neg (by norm_num:¬ (1:ℝ)<=1/2)];dsimp only;rw[hs2,hs3,hs4];simp only[sub_self,mul_zero,Complex.ofReal_zero,zero_mul,sub_zero,zero_add,Complex.exp_zero,oR1,one_mul,mul_one];exact qcq hw
lemma qge (t:ℝ) {vc vd:ℂ} (hw:normSq vc+normSq vd=1) :
 (H2 t vc vd)ᴴ*H2 t vc vd=1:=by
 have hA:(A2 vc vd)ᴴ*A2 vc vd=1:=by apply qdM;rw[nC,nC,hw];norm_num
 have hB:(B2 vc vd)ᴴ*B2 vc vd=1:=by apply qdN;rw[nC,nC,hw];norm_num
 have hC:(C2 vc vd)ᴴ*C2 vc vd=1:=qdN (qe4 hw);unfold H2;split_ifs
 {unfold qhK;dsimp only
  have hQ:(R23 (-(pi/2)*qiG (1/20) (9/20) t) * R13 (-(pi/2)*qiG (1/20) (9/20) t))ᴴ * (R23 (-(pi/2)*qiG (1/20) (9/20) t) * R13 (-(pi/2)*qiG (1/20) (9/20) t))=1:=
   qfB (qfE _) (qfD _)
  exact qfB (qfB hC hB)
   (qfB (qfB hQ hA) (qZ hQ))}
 {unfold qhn;dsimp only;exact qfB (qfB hC (qfE _)) (qdN (qdQ hw))}
lemma qdp {vc vd u:ℂ} (hw:normSq vc+normSq vd=1)
    (hu:normSq u=1) :
    C2 (vc*u^2) (vd*(conj u)^3)*B2 (vc*u^2) (vd*(conj u)^3) * A2 (vc*u^2) (vd*(conj u)^3) =
    qij 1 1 ((conj u)^7)*(C2 vc vd*B2 vc vd*A2 vc vd) * qij 1 1 (u^7)*qij ((conj u)^2) (u^3) (conj u):=by
  have huc:normSq (conj u)=1:=by rw[nC,hu]
  have hb5:conj u*u=1:=qbc hu
  have hA:A2 (vc*u^2) (vd*(conj u)^3) = qij 1 (conj u) 1*A2 vc vd*qij ((conj u)^2) (u^3) 1:=by
    ext i j;fin_cases i<;>fin_cases j <;>
      simp[A2,qhG,qij,hu,hw,mA,f3]
    {ring}
    {linear_combination -vc*u^2*hb5}
  have hB:B2 (vc*u^2) (vd*(conj u)^3) = qij 1 1 (conj u)*B2 vc vd*qij 1 ((conj u)^2) (u^3):=by
    ext i j;fin_cases i<;>fin_cases j <;>
      simp[B2,qhH,qij,hu,hw,mA,f3]
    {ring}
    {linear_combination -vc*u^2*hb5}
  have hC:C2 (vc*u^2) (vd*(conj u)^3) = qij 1 1 ((conj u)^7)*C2 vc vd*qij 1 (u^3) (u^4):=by
    have hX:0 < normSq vd+normSq vc^2:=by simpa[nC,map_pow] using qe4 hw
    have hr:(sqrt (normSq vd+normSq vc^2):ℂ)≠0:=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (sP.mpr hX))
    have hp3:(conj u)^3*u^3=1:=by
      calc (conj u)^3*u^3=(conj u*u)^3:=by ring
        _=1:=by rw[hb5];ring
    have hp4:(conj u)^4*u^4=1:=by
      calc (conj u)^4*u^4=(conj u*u)^4:=by ring
        _=1:=by rw[hb5];ring
    ext i j;fin_cases i<;>fin_cases j <;>
      simp[C2,qhH,qij,hu,mA,Matrix.vecMul,dotProduct,f3]
    {ring}
    {ring}
    {field_simp [hr];linear_combination (conj vc)^2*(conj u)^4*hp3}
    {field_simp [hr];linear_combination -vd*(conj u)^3*hp4}
  rw[hC,hB,hA]
  have htG:qij 1 (u^3) (u^3)*B2 vc vd=B2 vc vd*qij 1 (u^3) (u^3):=by
    ext i j;fin_cases i<;>fin_cases j <;>
      simp[B2,qhH,qij,mA,f3]<;>ring
  have hpa:qij 1 1 (u^6)*A2 vc vd=A2 vc vd*qij 1 1 (u^6):=by
    ext i j;fin_cases i<;>fin_cases j <;>
      simp[A2,qhG,qij,mA,f3]
  have hd1:qij 1 (u^3) (u^4)*qij 1 1 (conj u)=qij 1 (u^3) (u^3):=by
    rw[qgC];congr 1
    {ring}
    {ring}
    {linear_combination u^3*hb5}
  have hd2:qij 1 (u^3) (u^3)*qij 1 ((conj u)^2) (u^3) * qij 1 (conj u) 1=qij 1 1 (u^6):=by
    rw[qgC,qgC];congr 1
    {ring}
    {calc u^3*(conj u)^2*conj u=(conj u*u)^3:=by ring
       _=1:=by rw[hb5];ring}
    {ring}
  have hd3:qij 1 1 (u^6)*qij ((conj u)^2) (u^3) 1 = qij 1 1 (u^7)*qij ((conj u)^2) (u^3) (conj u):=by
    rw[qgC,qgC];simp only[one_mul,mul_one];congr 1;linear_combination -u^6*hb5
  calc qij 1 1 ((conj u)^7)*C2 vc vd*qij 1 (u^3) (u^4) *
          (qij 1 1 (conj u)*B2 vc vd*qij 1 ((conj u)^2) (u^3)) *
          (qij 1 (conj u) 1*A2 vc vd*qij ((conj u)^2) (u^3) 1)
      = qij 1 1 ((conj u)^7)*C2 vc vd * ((qij 1 (u^3) (u^4)*qij 1 1 (conj u))*B2 vc vd) * (qij 1 ((conj u)^2) (u^3)*qij 1 (conj u) 1) * A2 vc vd*qij ((conj u)^2) (u^3) 1:=by simp only[mC]
    _=qij 1 1 ((conj u)^7)*C2 vc vd*B2 vc vd * (qij 1 (u^3) (u^3)*qij 1 ((conj u)^2) (u^3) * qij 1 (conj u) 1) * A2 vc vd*qij ((conj u)^2) (u^3) 1:=by rw[hd1,htG];simp only[mC]
    _=qij 1 1 ((conj u)^7)*C2 vc vd*B2 vc vd * (qij 1 1 (u^6)*A2 vc vd)*qij ((conj u)^2) (u^3) 1:=by rw[hd2];simp only[mC]
    _=qij 1 1 ((conj u)^7)*(C2 vc vd*B2 vc vd*A2 vc vd) * (qij 1 1 (u^6)*qij ((conj u)^2) (u^3) 1):=by rw[hpa];simp only[mC]
    _=qij 1 1 ((conj u)^7)*(C2 vc vd*B2 vc vd*A2 vc vd) * qij 1 1 (u^7)*qij ((conj u)^2) (u^3) (conj u):=by rw[hd3];simp only[mC]
def F2 (z:Fin 3->ℂ):qiF:=
 let hbx:=normSq (z 2);let hcT:=normSq (z 0)+normSq (z 1)
 if hbx<=1/16 then
  let r12:ℂ:=(sqrt hcT:ℂ)
  C2 (z 0/r12) (z 1/r12)*B2 (z 0/r12) (z 1/r12)*A2 (z 0/r12) (z 1/r12)
 else if 3/4<=hbx then
  let u:=z 2/(sqrt hbx:ℂ)
  qij ((conj u)^2) (u^3) (conj u)
 else
  let r12:ℂ:=(sqrt hcT:ℂ);let u:=z 2/(sqrt hbx:ℂ);let vc:=(z 0/r12)*(conj u)^2;let vd:=(z 1/r12)*u^3;let v:=u^7;let t:=qiG (1/16) (3/4) hbx
  qij 1 1 (conj v)*H2 t vc vd*qij 1 1 v * qij ((conj u)^2) (u^3) (conj u)
def qim (z:Fin 3->ℂ):qiF:=
 let hbx:=normSq (z 2);let hcT:=normSq (z 0)+normSq (z 1);let r12:ℂ:=(sqrt hcT:ℂ);let u:=z 2/(sqrt hbx:ℂ);let vc:=(z 0/r12)*(conj u)^2;let vd:=(z 1/r12)*u^3;let v:=u^7;let t:=qiG (1/16) (3/4) hbx
 qij 1 1 (conj v)*H2 t vc vd*qij 1 1 v * qij ((conj u)^2) (u^3) (conj u)
lemma qfI {z:Fin 3->ℂ} (h3:0 < normSq (z 2))
    (h12:0 < normSq (z 0)+normSq (z 1)) :
    F2 z=qim z:=by
  set hbx:=normSq (z 2);set hcT:=normSq (z 0)+normSq (z 1);set r12:ℂ:=(sqrt hcT:ℂ);set u:=z 2/(sqrt hbx:ℂ);have hu:normSq u=1:=qdn h3;have huc:normSq (conj u)=1:=by rw[nC,hu]
  have hb5:conj u*u=1:=qbc hu;set vc:=(z 0/r12)*(conj u)^2;set vd:=(z 1/r12)*u^3
  have hw:normSq vc+normSq vd=1:=by
    simp only[vc,vd,map_mul,map_pow,hu,huc,one_pow,mul_one];exact qbe h12
  have hz0:vc*u^2=z 0/r12:=by
    dsimp only[vc]
    calc (z 0/r12)*(conj u)^2*u^2
        = (z 0/r12)*(conj u*u)^2:=by ring
      _=z 0/r12:=by rw[hb5];ring
  have hz1:vd*(conj u)^3=z 1/r12:=by
    dsimp only[vd]
    calc (z 1/r12)*u^3*(conj u)^3
        = (z 1/r12)*(conj u*u)^3:=by ring
      _=z 1/r12:=by rw[hb5];ring
  unfold F2 qim;dsimp only;split_ifs with hcy hcu
  {have ht0:qiG (1/16) (3/4) hbx=0:=qgE (by norm_num) hcy;change C2 (z 0/r12) (z 1/r12)*B2 (z 0/r12) (z 1/r12)*A2 (z 0/r12) (z 1/r12) = qij 1 1 (conj (u^7))*H2 (qiG (1/16) (3/4) hbx) vc vd * qij 1 1 (u^7)*qij ((conj u)^2) (u^3) (conj u);rw[ht0,qho,map_pow,<- qdp hw hu,hz0,hz1]}
  {have ht1:qiG (1/16) (3/4) hbx=1:=qg8 (by norm_num) hcu;change qij ((conj u)^2) (u^3) (conj u) = qij 1 1 (conj (u^7))*H2 (qiG (1/16) (3/4) hbx) vc vd * qij 1 1 (u^7)*qij ((conj u)^2) (u^3) (conj u);rw[ht1,qhL hw,m1R,qgC];simp only[one_mul];rw[qbc (by rw[map_pow,hu,one_pow]),qgD,m1L]}
  {rfl}
lemma qgf {z:Fin 3->ℂ} (hz : ∑ k:Fin 3,normSq (z k)=1) :
 (F2 z)ᴴ*F2 z=1/\F2 z*(F2 z)ᴴ=1:=by
 have hbv:normSq (z 0)+normSq (z 1)+normSq (z 2)=1:=by simpa[f3] using hz
 have hgG:(F2 z)ᴴ*F2 z=1:=by
  unfold F2;dsimp only;split_ifs with hcy hcu
  {have h12:0 < normSq (z 0)+normSq (z 1):=by linarith
   have hp:=qbe h12
   refine qfB (qfB (qdN (qe4 hp)) ?_) ?_
   {apply qdN;rw[nC,nC,hp];norm_num}
   {apply qdM;rw[nC,nC,hp];norm_num}}
  {have h3:0 < normSq (z 2):=by linarith
   have hu:=qdn h3;have huc:normSq (conj (z 2/(sqrt (normSq (z 2)):ℂ)))=1:=by rw[nC,hu]
   exact qek (by rw[map_pow,huc,one_pow]) (by rw[map_pow,hu,one_pow]) huc}
  {push Not at hcy hcu
   have h3:0 < normSq (z 2):=by linarith
   have h12:0 < normSq (z 0)+normSq (z 1):=by linarith
   have hu:=qdn h3;have huc:normSq (conj (z 2/(sqrt (normSq (z 2)):ℂ)))=1:=by rw[nC,hu]
   have hv:normSq ((z 2/(sqrt (normSq (z 2)):ℂ))^7)=1:=by rw[map_pow,hu,one_pow]
   have hw:normSq ((z 0/(sqrt (normSq (z 0)+normSq (z 1)):ℂ)) * (conj (z 2/(sqrt (normSq (z 2)):ℂ)))^2) + normSq ((z 1/(sqrt (normSq (z 0)+normSq (z 1)):ℂ)) * (z 2/(sqrt (normSq (z 2)):ℂ))^3)=1:=by
    simp only[map_mul,map_pow,hu,huc,one_pow,mul_one];exact qbe h12
   refine qfB (qfB (qfB ?_ (qge _ hw)) ?_) ?_
   {exact qek (by simp) (by simp) (by rw[nC,hv])}
   {exact qek (by simp) (by simp) hv}
   {exact qek (by rw[map_pow,huc,one_pow]) (by rw[map_pow,hu,one_pow]) huc}}
 exact ⟨hgG,qY hgG⟩
lemma qdR (m:ℕ) {ve vf:ℂ} (h:normSq ve+normSq vf=1) :
    C2 (qhk m*ve) (qhk (2*m)*vf)*B2 (qhk m*ve) (qhk (2*m)*vf) * A2 (qhk m*ve) (qhk (2*m)*vf) * qij (qhk m) (qhk (2*m)) (qhk (4*m)) =
    C2 ve vf*B2 ve vf*A2 ve vf:=by
  have hc1:conj (qhk m)*qhk m=1:=qbc (qdJ m)
  have hc2:conj (qhk (2*m))*qhk (2*m)=1:=
    qbc (qdJ (2*m))
  have hc4:conj (qhk (4*m))*qhk (4*m)=1:=
    qbc (qdJ (4*m))
  have h12:qhk m*qhk (2*m)=qhk (3*m):=by rw[<- qfw];congr 1;ring
  have h11:qhk m*qhk m=qhk (2*m):=by rw[<- qfw];congr 1;ring
  have h25:qhk (2*m)*qhk (5*m)=1:=by
    rw[<- qfw,qbR];have:2*m+5*m=7*m:=by ring
    rw[this,nM]
  have h34:qhk (3*m)*qhk (4*m)=1:=by
    rw[<- qfw,qbR];have:3*m+4*m=7*m:=by ring
    rw[this,nM]
  have hA:A2 (qhk m*ve) (qhk (2*m)*vf) * qij (qhk m) (qhk (2*m)) (qhk (4*m)) = qij 1 (qhk (3*m)) (qhk (4*m))*A2 ve vf:=by
    ext i j;fin_cases i<;>fin_cases j <;>
      simp[A2,qhG,qij,qdJ,h,mA,f3]
    {linear_combination conj ve*hc1}
    {linear_combination conj vf*hc2}
    {linear_combination vf*h12}
    {linear_combination ve*h12}
  have hB:B2 (qhk m*ve) (qhk (2*m)*vf) * qij 1 (qhk (3*m)) (qhk (4*m)) = qij 1 (qhk (2*m)) (qhk (5*m))*B2 ve vf:=by
    have hqY:conj (qhk m)*qhk (3*m)=qhk (2*m):=by rw[<- h12];linear_combination qhk (2*m)*hc1
    have hwD:conj (qhk (2*m))*qhk (4*m)=qhk (2*m):=by
      have h22:qhk (4*m)=qhk (2*m)*qhk (2*m):=by rw[<- qfw];congr 1;ring
      rw[h22];linear_combination qhk (2*m)*hc2
    have h23:qhk (2*m)*qhk (3*m)=qhk (5*m):=by rw[<- qfw];congr 1;ring
    have h14:qhk m*qhk (4*m)=qhk (5*m):=by rw[<- qfw];congr 1;ring
    ext i j;fin_cases i<;>fin_cases j <;>
      simp[B2,qhH,qij,qdJ,h,mA,f3]
    {linear_combination conj ve*hqY}
    {linear_combination conj vf*hwD}
    {linear_combination vf*h23}
    {linear_combination ve*h14}
  have hC:C2 (qhk m*ve) (qhk (2*m)*vf) * qij 1 (qhk (2*m)) (qhk (5*m))=C2 ve vf:=by
    have hX:0 < normSq vf+normSq ve^2:=by simpa[nC,map_pow] using qe4 h
    have hr:(sqrt (normSq vf+normSq ve^2):ℂ)≠0:=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (sP.mpr hX))
    have h25':qhk m^2*qhk (5*m)=1:=by rw[sq,h11];exact h25
    have hug:(conj (qhk m))^2*qhk (2*m)=1:=by rw[<- h11];linear_combination (conj (qhk m)*qhk m+1)*hc1
    ext i j;fin_cases i<;>fin_cases j <;>
      simp[C2,qhH,qij,qdJ,mA,f3]
    {field_simp [hr];linear_combination conj vf*hc2}
    {field_simp [hr];linear_combination ve^2*h25'}
    {field_simp [hr];linear_combination -(conj ve)^2*hug}
    {field_simp [hr];linear_combination vf*h25}
  calc C2 (qhk m*ve) (qhk (2*m)*vf)*B2 (qhk m*ve) (qhk (2*m)*vf) *
          A2 (qhk m*ve) (qhk (2*m)*vf) *
          qij (qhk m) (qhk (2*m)) (qhk (4*m))
      = C2 (qhk m*ve) (qhk (2*m)*vf) * (B2 (qhk m*ve) (qhk (2*m)*vf) * (A2 (qhk m*ve) (qhk (2*m)*vf) * qij (qhk m) (qhk (2*m)) (qhk (4*m)))):=by simp only[mC]
    _=(C2 (qhk m*ve) (qhk (2*m)*vf) * qij 1 (qhk (2*m)) (qhk (5*m)))*B2 ve vf*A2 ve vf:=by rw[hA,<- mC (B2 _ _),hB];simp only[mC]
    _=C2 ve vf*B2 ve vf*A2 ve vf:=by rw[hC]
lemma qdS (m:ℕ) {z:Fin 3->ℂ} (hz : ∑ k:Fin 3,normSq (z k)=1) :
 F2 (qif m z)*qij (qhk m) (qhk (2*m)) (qhk (4*m))=F2 z:=by
 have hbv:normSq (z 0)+normSq (z 1)+normSq (z 2)=1:=by simpa[f3] using hz
 have hlE:normSq (qif m z 0)=normSq (z 0):=qeX m z 0;have hg5:normSq (qif m z 1)=normSq (z 1):=qeX m z 1;have hiC:normSq (qif m z 2)=normSq (z 2):=qeX m z 2;have hdn:m*wt 0=m:=by simp[wt]
 have hcO:m*wt 1=2*m:=by simp[wt];ring
 have hdM:m*wt 2=4*m:=by simp[wt];ring
 have hc4:conj (qhk (4*m))=qhk (3*m):=by
  have hbb:qhk (4*m)*qhk (3*m)=1:=by
   rw[<- qfw,qbR];have:4*m+3*m=7*m:=by ring
   rw[this,nM]
  exact mul_left_cancel₀ (qdh _) ((qbd (qdJ _)).trans hbb.symm)
 have hms:∀ u:ℂ,qij ((conj (qhk (4*m)*u))^2) ((qhk (4*m)*u)^3)
   (conj (qhk (4*m)*u)) *
   qij (qhk m) (qhk (2*m)) (qhk (4*m)) =
  qij ((conj u)^2) (u^3) (conj u):=by
  intro u;rw[map_mul,hc4,mul_pow,mul_pow,qgC]
  have h1:qhk (3*m)^2*qhk m=1:=by
   rw[<- qfx,<- qfw,qbR];have:3*m*2+m=7*m:=by ring
   rw[this,nM]
  have h2:qhk (4*m)^3*qhk (2*m)=1:=by
   rw[<- qfx,<- qfw,qbR]
   have:4*m*3+2*m=7*(2*m):=by ring
   rw[this,nM]
  have h3:qhk (3*m)*qhk (4*m)=1:=by
   rw[<- qfw,qbR];have:3*m+4*m=7*m:=by ring
   rw[this,nM]
  congr 1
  {linear_combination (conj u)^2*h1}
  {linear_combination u^3*h2}
  {linear_combination conj u*h3}
 unfold F2;dsimp only;rw[hlE,hg5,hiC];split_ifs with hcy hcu
 {have h12:0 < normSq (z 0)+normSq (z 1):=by linarith
  have hp:=qbe h12;have ha0:qif m z 0/(sqrt (normSq (z 0)+normSq (z 1)):ℂ) = qhk m*(z 0/(sqrt (normSq (z 0)+normSq (z 1)):ℂ)):=by simp[qif,hdn,mul_div_assoc]
  have ha1:qif m z 1/(sqrt (normSq (z 0)+normSq (z 1)):ℂ) = qhk (2*m)*(z 1/(sqrt (normSq (z 0)+normSq (z 1)):ℂ)):=by simp[qif,hcO,mul_div_assoc]
  rw[ha0,ha1];exact qdR m hp}
 {have heT:qif m z 2/(sqrt (normSq (z 2)):ℂ) =
   qhk (4*m)*(z 2/(sqrt (normSq (z 2)):ℂ)):=by
   simp[qif,hdM,mul_div_assoc]
  rw[heT];exact hms _}
 {set u:=z 2/(sqrt (normSq (z 2)):ℂ)
  set r12:ℂ:=(sqrt (normSq (z 0)+normSq (z 1)):ℂ);have heT:qif m z 2/(sqrt (normSq (z 2)):ℂ)=qhk (4*m)*u:=by simp[u,qif,hdM,mul_div_assoc]
  have hke:(qif m z 0/r12)*(conj (qhk (4*m)*u))^2 = (z 0/r12)*(conj u)^2:=by
   rw[map_mul,hc4,mul_pow];have ha0:qif m z 0/r12=qhk m*(z 0/r12):=by simp[qif,hdn,mul_div_assoc]
   rw[ha0]
   have h7:qhk m*qhk (3*m)^2=1:=by
    rw[<- qfx,<- qfw,qbR]
    have:m+3*m*2=7*m:=by ring
    rw[this,nM]
   linear_combination ((z 0/r12)*(conj u)^2)*h7
  have hj5:(qif m z 1/r12)*(qhk (4*m)*u)^3=(z 1/r12)*u^3:=by
   rw[mul_pow];have ha1:qif m z 1/r12=qhk (2*m)*(z 1/r12):=by simp[qif,hcO,mul_div_assoc]
   rw[ha1]
   have h7:qhk (2*m)*qhk (4*m)^3=1:=by
    rw[<- qfx,<- qfw,qbR]
    have:2*m+4*m*3=7*(2*m):=by ring
    rw[this,nM]
   linear_combination ((z 1/r12)*u^3)*h7
  have hiW:(qhk (4*m)*u)^7=u^7:=by rw[mul_pow,<- qfx,qbR.mpr (by rw[mul_comm];exact nM _ _),one_mul]
  rw[heT,hke,hj5,hiW,mC,hms u]}
lemma qdq {z:Fin 3->ℂ} (hz : ∑ k:Fin 3,normSq (z k)=1) :
 SmoothMat3At F2 z:=by
 have hbv:normSq (z 0)+normSq (z 1)+normSq (z 2)=1:=by simpa[f3] using hz
 have hzj:∀ j:Fin 3,ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ=>y j) z:=
  fun j=>(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).contDiff.contDiffAt
 have hns:∀ j:Fin 3,ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ=>normSq (y j)) z:=
  fun j=>qcp (hzj j)
 by_cases hcy:normSq (z 2) < 1/16
 {have h12:0 < normSq (z 0)+normSq (z 1):=by linarith
  have hdk:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
   sqrt (normSq (y 0)+normSq (y 1))) z:=
   ((hns 0).add (hns 1)).sqrt (ne_of_gt h12)
  have hdi:sqrt (normSq (z 0)+normSq (z 1))≠0:=
   ne_of_gt (sP.mpr h12)
  have hgS:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
   y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) z:=
   q0 (hzj 0) hdk hdi
  have hhI:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
   y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) z:=
   q0 (hzj 1) hdk hdi
  have hp:=qbe h12;have hnQ:=(cJ _).comp z hgS;have hlp:=(cJ _).comp z hhI
  have hcd:SmoothMat3At (fun y:Fin 3->ℂ =>
   let r12:ℂ:=(sqrt (normSq (y 0)+normSq (y 1)):ℂ)
   C2 (y 0/r12) (y 1/r12)*B2 (y 0/r12) (y 1/r12)*A2 (y 0/r12) (y 1/r12)) z:=by
   refine (SmoothMat3At.mul ?_ ?_).mul ?_
   {exact qbz hlp (hgS.pow 2) (qe4 hp)}
   {exact qbz hnQ hlp (by rw[nC,nC,hp];norm_num)}
   {exact qby hnQ hlp (by rw[nC,nC,hp];norm_num)}
  refine hcd.congr_of_eventuallyEq ?_
  have hbz:IsOpen { y:Fin 3->ℂ | normSq (y 2) < 1/16 }:=
   isOpen_lt (nT.comp (cP 2)) cK
  filter_upwards [hbz.mem_nhds hcy] with y hy;unfold F2;dsimp only;rw[if_pos (le_of_lt hy)]}
 {push Not at hcy
  by_cases hcu:3/4 < normSq (z 2)
  {have h3:0 < normSq (z 2):=by linarith
   have hr3:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ=>sqrt (normSq (y 2))) z:=
    (hns 2).sqrt (ne_of_gt h3)
   have heC:sqrt (normSq (z 2))≠0:=ne_of_gt (sP.mpr h3)
   have hu:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ=>y 2/(sqrt (normSq (y 2)):ℂ)) z:=
    q0 (hzj 2) hr3 heC
   have huc:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    conj (y 2/(sqrt (normSq (y 2)):ℂ))) z:=
    (cJ _).comp z hu
   have hcd:SmoothMat3At (fun y:Fin 3->ℂ =>
    let u:=y 2/(sqrt (normSq (y 2)):ℂ)
    qij ((conj u)^2) (u^3) (conj u)) z:=
    qbW (huc.pow 2) (hu.pow 3) huc
   refine hcd.congr_of_eventuallyEq ?_
   have hbz:IsOpen { y:Fin 3->ℂ | 3/4 < normSq (y 2) }:=
    isOpen_lt cK (nT.comp (cP 2))
   filter_upwards [hbz.mem_nhds hcu] with y hy;unfold F2;dsimp only;rw[if_neg (by linarith:¬ normSq (y 2)<=1/16),if_pos (le_of_lt hy)]}
  {push Not at hcu
   have h3:0 < normSq (z 2):=by linarith
   have h12:0 < normSq (z 0)+normSq (z 1):=by linarith
   have hr3:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ=>sqrt (normSq (y 2))) z:=
    (hns 2).sqrt (ne_of_gt h3)
   have heC:sqrt (normSq (z 2))≠0:=ne_of_gt (sP.mpr h3)
   have hdk:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    sqrt (normSq (y 0)+normSq (y 1))) z:=
    ((hns 0).add (hns 1)).sqrt (ne_of_gt h12)
   have hdi:sqrt (normSq (z 0)+normSq (z 1))≠0:=
    ne_of_gt (sP.mpr h12)
   have hu:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ=>y 2/(sqrt (normSq (y 2)):ℂ)) z:=
    q0 (hzj 2) hr3 heC
   have huc:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    conj (y 2/(sqrt (normSq (y 2)):ℂ))) z:=
    (cJ _).comp z hu
   have hw1:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    (y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2) z:=
    (q0 (hzj 0) hdk hdi).mul (huc.pow 2)
   have hw2:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    (y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3) z:=
    (q0 (hzj 1) hdk hdi).mul (hu.pow 3)
   have hih:=(cJ _).comp z hw1;have hhp:=(cJ _).comp z hw2
   have hv:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
    (y 2/(sqrt (normSq (y 2)):ℂ))^7) z:=hu.pow 7
   have hvc:=(cJ _).comp z hv
   have ht:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ=>qiG (1/16) (3/4) (normSq (y 2))) z:=
    (qel (1/16) (3/4)).contDiffAt.comp z (hns 2)
   have hfm:normSq (z 2/(sqrt (normSq (z 2)):ℂ))=1:=qdn h3;have hls:normSq (conj (z 2/(sqrt (normSq (z 2)):ℂ)))=1:=by rw[nC,hfm]
   have heA:normSq ((z 0/(sqrt (normSq (z 0)+normSq (z 1)):ℂ)) * (conj (z 2/(sqrt (normSq (z 2)):ℂ)))^2) + normSq ((z 1/(sqrt (normSq (z 0)+normSq (z 1)):ℂ)) * (z 2/(sqrt (normSq (z 2)):ℂ))^3)=1:=by
    simp only[map_mul,map_pow,hfm,hls,one_pow,mul_one];exact qbe h12
   have hA2:SmoothMat3At (fun y:Fin 3->ℂ =>
    A2 ((y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2)
     ((y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3)) z:=
    qby hih hhp (by rw[nC,nC,heA];norm_num)
   have hB2:SmoothMat3At (fun y:Fin 3->ℂ =>
    B2 ((y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2)
     ((y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3)) z:=
    qbz hih hhp (by rw[nC,nC,heA];norm_num)
   have hC2:SmoothMat3At (fun y:Fin 3->ℂ =>
    C2 ((y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2)
     ((y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3)) z:=
    qbz hhp (hw1.pow 2) (qe4 heA)
   have hH2:SmoothMat3At (fun y:Fin 3->ℂ =>
    H2 (qiG (1/16) (3/4) (normSq (y 2)))
     ((y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2)
     ((y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3)) z:=by
    have hmS:IsOpen { y:Fin 3->ℂ | 0 < normSq (y 2) ∧
     0 < normSq (y 0)+normSq (y 1) }:=
     (isOpen_lt cK (nT.comp (cP 2))).inter
      (isOpen_lt cK ((nT.comp (cP 0)).add (nT.comp (cP 1))))
    by_cases hnD:qiG (1/16) (3/4) (normSq (z 2)) < 11/20
    {have hs1:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
      qiG (1/20) (9/20) (qiG (1/16) (3/4) (normSq (y 2)))) z:=
      (qel (1/20) (9/20)).contDiffAt.comp z ht
     have hQ:SmoothMat3At (fun y:Fin 3->ℂ =>
      R23 (-(pi/2)*qiG (1/20) (9/20) (qiG (1/16) (3/4) (normSq (y 2)))) *
      R13 (-(pi/2)*qiG (1/20) (9/20) (qiG (1/16) (3/4) (normSq (y 2))))) z:=
      (qcS (aK.mul hs1)).mul
       (qcR (aK.mul hs1))
     have hsN:SmoothMat3At (fun y:Fin 3->ℂ =>
      qhK (qiG (1/16) (3/4) (normSq (y 2)))
       ((y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2)
       ((y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3)) z:=by
      unfold qhK;exact (hC2.mul hB2).mul ((hQ.mul hA2).mul hQ.conjTranspose)
     refine hsN.congr_of_eventuallyEq ?_
     have hiS:IsOpen { y:Fin 3->ℂ | qiG (1/16) (3/4) (normSq (y 2)) < 11/20 }:=
      isOpen_lt ((qel (1/16) (3/4)).continuous.comp (nT.comp (cP 2))) cK
     filter_upwards [(hmS.inter hiS).mem_nhds ⟨⟨h3,h12⟩,hnD⟩] with y hy;have huy:=qdn hy.1.1
     have hwy:normSq ((y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2) + normSq ((y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3)=1:=by
      simp only[map_mul,map_pow,huy,nC,one_pow,mul_one];exact qbe hy.1.2
     exact qe6 (le_of_lt hy.2) hwy}
    {push Not at hnD
     have hrP:9/20 < qiG (1/16) (3/4) (normSq (z 2)):=by linarith
     have hs2:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
      qiG (11/20) (14/20) (qiG (1/16) (3/4) (normSq (y 2)))) z:=
      (qel (11/20) (14/20)).contDiffAt.comp z ht
     have hs3:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
      qiG (14/20) (17/20) (qiG (1/16) (3/4) (normSq (y 2)))) z:=
      (qel (14/20) (17/20)).contDiffAt.comp z ht
     have hs4:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
      qiG (17/20) (19/20) (qiG (1/16) (3/4) (normSq (y 2)))) z:=
      (qel (17/20) (19/20)).contDiffAt.comp z ht
     have hpy:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
      (conj ((y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2))^2 -
      (((1-qiG (11/20) (14/20) (qiG (1/16) (3/4) (normSq (y 2))):ℝ):ℂ) * (normSq ((y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3):ℂ))) z:=
      (hih.pow 2).sub
       ((oR.contDiffAt.comp z (aK.sub hs2)).mul (oR.contDiffAt.comp z (qcp hw2)))
     have hp8:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
      exp (((pi/2 * (1-qiG (14/20) (17/20) (qiG (1/16) (3/4) (normSq (y 2)))):ℝ):ℂ) * Complex.I)) z:=
      Complex.contDiff_exp.contDiffAt.comp z
       ((oR.contDiffAt.comp z (aK.mul (aK.sub hs3))).mul aK)
     have hvd:ContDiffAt ℝ ∞ (fun y:Fin 3->ℂ =>
      (((2*(1-qiG (11/20) (14/20) (qiG (1/16) (3/4) (normSq (y 2)))) * ((y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2).re:ℝ):ℂ) + exp (((pi/2 * (1-qiG (14/20) (17/20) (qiG (1/16) (3/4) (normSq (y 2)))):ℝ):ℂ) * Complex.I) * (qiG (11/20) (14/20) (qiG (1/16) (3/4) (normSq (y 2))):ℂ)) * conj ((y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3)) z:=
      ((oR.contDiffAt.comp z ((aK.mul (aK.sub hs2)).mul (rM.contDiffAt.comp z hw1))).add (hp8.mul (oR.contDiffAt.comp z hs2))).mul hhp
     have hs7:SmoothMat3At (fun y:Fin 3->ℂ =>
      qhn (qiG (1/16) (3/4) (normSq (y 2)))
       ((y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2)
       ((y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3)) z:=by
      unfold qhn
      exact (hC2.mul (qcS (aK.mul hs4))).mul
       (qbz hpy hvd (qdQ heA))
     refine hs7.congr_of_eventuallyEq ?_
     have hiS:IsOpen { y:Fin 3->ℂ | 9/20 < qiG (1/16) (3/4) (normSq (y 2)) }:=
      isOpen_lt cK ((qel (1/16) (3/4)).continuous.comp (nT.comp (cP 2)))
     filter_upwards [(hmS.inter hiS).mem_nhds ⟨⟨h3,h12⟩,hrP⟩] with y hy;have huy:=qdn hy.1.1
     have hwy:normSq ((y 0/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (conj (y 2/(sqrt (normSq (y 2)):ℂ)))^2) + normSq ((y 1/(sqrt (normSq (y 0)+normSq (y 1)):ℂ)) * (y 2/(sqrt (normSq (y 2)):ℂ))^3)=1:=by
      simp only[map_mul,map_pow,huy,nC,one_pow,mul_one];exact qbe hy.1.2
     exact qen (le_of_lt hy.2) hwy}
   have hqm:SmoothMat3At qim z:=
    (((qbW aK aK hvc).mul hH2).mul (qbW aK aK hv)).mul
     (qbW (huc.pow 2) (hu.pow 3) huc)
   refine hqm.congr_of_eventuallyEq ?_
   have hbz:IsOpen { y:Fin 3->ℂ | 0 < normSq (y 2) ∧
    0 < normSq (y 0)+normSq (y 1) }:=
    (isOpen_lt cK (nT.comp (cP 2))).inter
     (isOpen_lt cK ((nT.comp (cP 0)).add (nT.comp (cP 1))))
   filter_upwards [hbz.mem_nhds ⟨h3,h12⟩] with y hy;exact qfI hy.1 hy.2}}
end P.B2
noncomputable section
namespace P.T
open P
open scoped Manifold ContDiff Topology Classical
open Set hiding pi
open OMA.S_mo_58793 P.L
abbrev Amb:=(Fin 3->ℂ) × ℂ × ℝ
abbrev qhM:=(Fin 3->ℂ) × ℂ
def qhp (z w:Fin 3->ℂ):ℝ:=
 ∑ j:Fin 3,((z j).re*(w j).re+(z j).im*(w j).im)
lemma qe7 (z:Fin 3->ℂ):qhp z z = ∑ j:Fin 3,normSq (z j):=by simp only[qhp,cN]
lemma qcr (z vc vd:Fin 3->ℂ) :
 qhp z (vc+vd)=qhp z vc+qhp z vd:=by
 simp only[qhp,Pi.add_apply,Complex.add_re,Complex.add_im,<- Finset.sum_add_distrib]
 refine sG rfl fun j _=>by ring
lemma qbX (z w:Fin 3->ℂ) (c:ℝ) :
 qhp z (c•w)=c*qhp z w:=by
 simp only[qhp,Pi.smul_apply,Complex.real_smul,cMR,cMI,oRe,oIm,zero_mul,sub_zero,add_zero,fML]
 refine sG rfl fun j _=>by ring
lemma qbY (z:Fin 3->ℂ) (t:ℝ) :
 qhp z (fun j=>(t:ℂ)*z j)=t*qhp z z:=by
 simp only[qhp,cMR,cMI,oRe,oIm,zero_mul,sub_zero,add_zero,fML]
 refine sG rfl fun j _=>by ring
def qgg (z:Fin 3->ℂ) (dw:Amb):qhM:=
 (fun j=>dw.1 j+(dw.2.2:ℂ)*z j,dw.2.1)
def qfJ (z:Fin 3->ℂ) (ξ : qhM):Amb:=
 let dt:=qhp z ξ.1
 (fun j=>ξ.1 j-(dt:ℂ)*z j,ξ.2,dt)
lemma qQ {z:Fin 3->ℂ} (hz : ∑ j:Fin 3,normSq (z j)=1)
 {dw:Amb} (hbF:qhp z dw.1=0) :
 qfJ z (qgg z dw)=dw:=by
 have hdt:qhp z (fun j=>dw.1 j+(dw.2.2:ℂ)*z j)=dw.2.2:=by
  have hcN:(fun j=>dw.1 j+(dw.2.2:ℂ)*z j)=dw.1+(fun j=>(dw.2.2:ℂ)*z j):=rfl;rw[hcN,qcr,hbF,zero_add,qbY,qe7,hz,mul_one]
 rcases dw with ⟨w,dv,dt⟩
 refine pE ?_ (pE rfl hdt)
 ext j;simp only[qfJ,qgg,hdt,add_sub_cancel_right]
lemma qR {z:Fin 3->ℂ} (ξ : qhM) :
 qgg z (qfJ z ξ) = ξ:=by
 rcases ξ with ⟨v,dv⟩
 refine pE ?_ rfl
 ext j;simp[qgg,qfJ]
lemma qbB {z:Fin 3->ℂ} (hz : ∑ j:Fin 3,normSq (z j)=1)
 (ξ : qhM):qhp z (qfJ z ξ).1=0:=by
 have hbd:(qfJ z ξ).1 = ξ.1+(-(qhp z ξ.1))•z:=by ext j;simp[qfJ,Complex.real_smul,sub_eq_add_neg]
 rw[hbd,qcr,qbX,qe7,hz,mul_one];ring
def qgG (m:ℕ):Amb →L[ℝ] Amb:=
 {toFun:=fun r=>(qif m r.1,qhk m*r.2.1,r.2.2)
  map_add':=fun vn vo=>by
   refine pE (funext fun j=>by simp[qif,mul_add]) (pE (by simp[mul_add]) rfl)
  map_smul':=fun c r=>by
   refine pE (funext fun j=>by simp[qif,Complex.real_smul];ring)
    (pE (by simp[Complex.real_smul];ring) rfl)
  cont:=by
   refine ((qcM m).comp cF).prodMk ?_
   exact (cK.mul (cF.comp cS)).prodMk
    (cS.comp cS) }
def qg9 (m:ℕ) (ξ : qhM):qhM:=
 (qif m ξ.1,qhk m * ξ.2)
lemma qeo (ξ : qhM):qg9 0 ξ = ξ:=by rcases ξ with ⟨v,dv⟩;simp[qg9,qf6,qeU]
lemma qe8 (a b:ℕ) (ξ : qhM):qg9 (a+b) ξ = qg9 a (qg9 b ξ):=by rcases ξ with ⟨v,dv⟩;simp[qg9,qgu,qfw,mul_assoc]
lemma qe9 (m:ℕ) (ξ : qhM):qg9 (m % 7) ξ = qg9 m ξ:=by rcases ξ with ⟨v,dv⟩;simp[qg9,qgv,qfy]
lemma qcs (m:ℕ) (z:Fin 3->ℂ) (dw:Amb) :
 qgg (qif m z) (qgG m dw)=qg9 m (qgg z dw):=by
 refine pE (funext fun j=>?_) rfl
 simp only[qgg,qgG,qg9,qif,ContinuousLinearMap.coe_mk',LinearMap.coe_mk,AddHom.coe_mk];ring
def qha (k:Fin 3) (b:Bool) (x:Space 8):Space 8 →L[ℝ] Amb:=
 fderiv ℝ (qhl k b) x
def qgH (k:Fin 3) (b:Bool) (p:Amb):Amb →L[ℝ] Space 8:=
 fderiv ℝ (qg6 k b) p
lemma qbC (k:Fin 3) (b:Bool) {x:Space 8} (hx:x∈qg5) :
 HasFDerivAt (qhl k b) (qha k b x) x:=
 ((qbU k b).contDiffAt (qdl.mem_nhds hx)).differentiableAt
  (by simp) |>.hasFDerivAt
lemma qbg (k:Fin 3) (b:Bool) {p:Amb}
 (hp:0 < (qg3 b (p.1 k)).re) :
 HasFDerivAt (qg6 k b) (qgH k b p) p:=by
 have hbz:IsOpen { r:Amb | 0 < (qg3 b (r.1 k)).re }:=
  isOpen_lt cK (Complex.continuous_re.comp (((cP k).comp cF).mul cK))
 exact ((qbw k b).contDiffAt (hbz.mem_nhds hp)).differentiableAt
  (by simp) |>.hasFDerivAt
lemma qG (k:Fin 3) (b:Bool) {x:Space 8} (hx:x∈qg5)
 (u:Space 8) :
 qgH k b (qhl k b x) (qha k b x u)=u:=by
 have hed:=qbT k b hx
 have hre:0 < (qg3 b ((qhl k b x).1 k)).re:=by
  have hY:=qei k b hx;simpa[qhl,hY] using hed.1
 have h1:=qbC k b hx;have h2:=qbg k b hre
 have hbh:HasFDerivAt (qg6 k b ∘ qhl k b)
  ((qgH k b (qhl k b x)).comp (qha k b x)) x:=h2.comp x h1
 have hev:(qg6 k b ∘ qhl k b) =ᶠ[𝓝 x] id:=by
  filter_upwards [qdl.mem_nhds hx] with y hy;have hY:=qei k b hy;have hcl:=qco (k:=k) (b:=b) hy;change qg6 k b (qhD k b y,⟨y 5,y 6⟩,y 7)=y;rw[<- hY];exact hcl
 have hid:HasFDerivAt (qg6 k b ∘ qhl k b) (ContinuousLinearMap.id ℝ (Space 8)) x:=
  (hasFDerivAt_id x).congr_of_eventuallyEq hev
 have hE:=hbh.unique hid;exact gF (gA DFunLike.coe hE) u
lemma qcU (k:Fin 3) (b:Bool) {x:Space 8} (hx:x∈qg5) (u:Space 8) :
 qhp (qhD k b x) (qha k b x u).1=0:=by
 let γ : ℝ->Space 8:=fun s=>x+s•u
 have hγ : HasDerivAt γ u 0:=by
  have h1:HasDerivAt (fun s:ℝ=>s•u) u 0:=by simpa using (hasDerivAt_id (0:ℝ)).smul_const u
  exact h1.const_add x
 have hγ0 : γ 0=x:=by simp[γ]
 have hL:HasDerivAt (fun s=>qhl k b (γ s)) (qha k b x u) 0:=by
  have hf:HasFDerivAt (qhl k b) (qha k b x) (γ 0):=by rw[hγ0];exact qbC k b hx
  exact hf.comp_hasDerivAt 0 hγ
 have hC:∀ j:Fin 3,HasDerivAt (fun s=>(qhl k b (γ s)).1 j) ((qha k b x u).1 j) 0:=
  fun j=>((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).comp (ContinuousLinearMap.fst ℝ (Fin 3->ℂ) (ℂ × ℝ))).hasFDerivAt.comp_hasDerivAt 0 hL
 have hns:∀ j:Fin 3,HasDerivAt (fun s=>normSq ((qhl k b (γ s)).1 j))
  (2*((qhD k b x j).re*((qha k b x u).1 j).re + (qhD k b x j).im*((qha k b x u).1 j).im)) 0:=by
  intro j;have hre:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (hC j);have him:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (hC j);have hE:(fun s=>normSq ((qhl k b (γ s)).1 j)) = fun s=>((qhl k b (γ s)).1 j).re*((qhl k b (γ s)).1 j).re + ((qhl k b (γ s)).1 j).im*((qhl k b (γ s)).1 j).im:=by ext s;simp[cN]
  rw[hE]
  have hd:HasDerivAt (fun s=>((qhl k b (γ s)).1 j).re*((qhl k b (γ s)).1 j).re + ((qhl k b (γ s)).1 j).im*((qhl k b (γ s)).1 j).im)
   (((qha k b x u).1 j).re*((qhl k b (γ 0)).1 j).re + ((qhl k b (γ 0)).1 j).re*((qha k b x u).1 j).re + (((qha k b x u).1 j).im*((qhl k b (γ 0)).1 j).im + ((qhl k b (γ 0)).1 j).im*((qha k b x u).1 j).im)) 0:=
   (hre.mul hre).add (him.mul him)
  have hY:((qha k b x u).1 j).re*((qhl k b (γ 0)).1 j).re + ((qhl k b (γ 0)).1 j).re*((qha k b x u).1 j).re + (((qha k b x u).1 j).im*((qhl k b (γ 0)).1 j).im + ((qhl k b (γ 0)).1 j).im*((qha k b x u).1 j).im) = 2*((qhD k b x j).re*((qha k b x u).1 j).re + (qhD k b x j).im*((qha k b x u).1 j).im):=by rw[hγ0];simp only[qhl];ring
  rw[hY] at hd;exact hd
 have hbv:HasDerivAt (fun s=>∑ j:Fin 3,normSq ((qhl k b (γ s)).1 j))
  (2*qhp (qhD k b x) (qha k b x u).1) 0:=by
  have hd:=HasDerivAt.fun_sum fun j (_:j∈Finset.univ)=>hns j;have hY:(∑ j:Fin 3,2*((qhD k b x j).re*((qha k b x u).1 j).re + (qhD k b x j).im*((qha k b x u).1 j).im)) = 2*qhp (qhD k b x) (qha k b x u).1:=by simp only[qhp,fML]
  rw[hY] at hd;exact hd
 have hev:(fun s=>∑ j:Fin 3,normSq ((qhl k b (γ s)).1 j)) =ᶠ[𝓝 (0:ℝ)]
  fun _=>(1:ℝ):=by
  have hcf:Continuous γ:=cK.add (cI.smul cK)
  filter_upwards [(qdl.preimage hcf).mem_nhds (by show γ 0∈qg5;rw[hγ0];exact hx)]
   with s hs
  exact qcm k b hs
 have hdq:HasDerivAt (fun s=>∑ j:Fin 3,normSq ((qhl k b (γ s)).1 j)) 0 0:=
  (hasDerivAt_const (0:ℝ) (1:ℝ)).congr_of_eventuallyEq hev
 have hE:=hbv.unique hdq;linarith
lemma qH (k:Fin 3) (b:Bool) {p:qhC} (hp:qg4 k b p.1.1)
 {dw:Amb} (hbF:qhp p.1.1 dw.1=0) :
 qha k b (qhm k b p) (qgH k b (p.1.1,p.2.1,p.2.2) dw)=dw:=by
 set z:=p.1.1;set v:=p.2.1;set t:=p.2.2;set hhz:Amb:=(z,v,t);let Nsq:ℝ->ℝ:=fun s=>∑ j:Fin 3,normSq (z j+(s:ℂ)*dw.1 j)
 have hhn:Nsq 0=1:=by
  simp only[Nsq,Complex.ofReal_zero,zero_mul,add_zero];exact p.1.2
 have hrk:HasDerivAt Nsq 0 0:=by
  have heF:∀ j:Fin 3,HasDerivAt (fun s:ℝ=>normSq (z j+(s:ℂ)*dw.1 j))
   (2*((z j).re*(dw.1 j).re+(z j).im*(dw.1 j).im)) 0:=by
   intro j
   have hre:HasDerivAt (fun s:ℝ=>(z j+(s:ℂ)*dw.1 j).re) (dw.1 j).re 0:=by
    have h1:(fun s:ℝ=>(z j+(s:ℂ)*dw.1 j).re)=fun s=>(z j).re+s*(dw.1 j).re:=by ext s;simp
    rw[h1];have hm:=(hasDerivAt_id (0:ℝ)).mul_const (dw.1 j).re;rw[one_mul] at hm;exact hm.const_add (z j).re
   have him:HasDerivAt (fun s:ℝ=>(z j+(s:ℂ)*dw.1 j).im) (dw.1 j).im 0:=by
    have h1:(fun s:ℝ=>(z j+(s:ℂ)*dw.1 j).im)=fun s=>(z j).im+s*(dw.1 j).im:=by ext s;simp
    rw[h1];have hm:=(hasDerivAt_id (0:ℝ)).mul_const (dw.1 j).im;rw[one_mul] at hm;exact hm.const_add (z j).im
   have hE:(fun s:ℝ=>normSq (z j+(s:ℂ)*dw.1 j)) = fun s:ℝ=>(z j+(s:ℂ)*dw.1 j).re*(z j+(s:ℂ)*dw.1 j).re + (z j+(s:ℂ)*dw.1 j).im*(z j+(s:ℂ)*dw.1 j).im:=by ext s;simp[cN]
   rw[hE];have hd:=(hre.mul hre).add (him.mul him);have hY:(dw.1 j).re*(z j+((0:ℝ):ℂ)*dw.1 j).re + (z j+((0:ℝ):ℂ)*dw.1 j).re*(dw.1 j).re + ((dw.1 j).im*(z j+((0:ℝ):ℂ)*dw.1 j).im + (z j+((0:ℝ):ℂ)*dw.1 j).im*(dw.1 j).im) = 2*((z j).re*(dw.1 j).re+(z j).im*(dw.1 j).im):=by simp;ring
   rw[hY] at hd;exact hd
  have hd:=HasDerivAt.fun_sum fun j (_:j∈Finset.univ)=>heF j
  have hY:(∑ j:Fin 3,2*((z j).re*(dw.1 j).re+(z j).im*(dw.1 j).im))=0:=by
   have:(∑ j:Fin 3,2*((z j).re*(dw.1 j).re+(z j).im*(dw.1 j).im)) = 2*qhp z dw.1:=by simp only[qhp,fML]
   rw[this,hbF,mul_zero]
  rw[hY] at hd;exact hd
 let hd4:ℝ->ℝ:=fun s=>(sqrt (Nsq s))⁻¹;have hmR:hd4 0=1:=by simp[hd4,hhn]
 have hxq:HasDerivAt hd4 0 0:=by
  have hZ:HasDerivAt (fun s=>sqrt (Nsq s)) 0 0:=by
   have h1:=hrk.sqrt (by rw[hhn];norm_num);have h0:0/(2*sqrt (Nsq 0))=0:=zero_div _;rw[h0] at h1;exact h1
  have h2:=hZ.inv (by rw[hhn,Real.sqrt_one];norm_num);have h0 : -0/sqrt (Nsq 0)^2=0:=by simp
  rw[h0] at h2;exact h2
 let γ : ℝ->Amb:=fun s =>
  (fun j=>(hd4 s:ℂ)*(z j+(s:ℂ)*dw.1 j),v+(s:ℂ)*dw.2.1,t+s*dw.2.2)
 have hγ0 : γ 0=hhz:=by
  refine pE (funext fun j=>?_) (pE ?_ ?_)
  {change (hd4 0:ℂ)*(z j+((0:ℝ):ℂ)*dw.1 j)=z j;rw[hmR];simp}
  {change v+((0:ℝ):ℂ)*dw.2.1=v;simp}
  {change t+0*dw.2.2=t;ring}
 have hγ_deriv:HasDerivAt γ dw 0:=by
  have hsC:HasDerivAt (fun s:ℝ=>(s:ℂ)) 1 0:=by simpa using (hasDerivAt_id (0:ℝ)).ofReal_comp
  have h1:HasDerivAt (fun s=>(γ s).1) dw.1 0:=by
   rw[hasDerivAt_pi];intro j;have ha:HasDerivAt (fun s:ℝ=>(hd4 s:ℂ)) 0 0:=by simpa using hxq.ofReal_comp
   have hb:HasDerivAt (fun s:ℝ=>z j+(s:ℂ)*dw.1 j) (dw.1 j) 0:=by
    have hbb:HasDerivAt (fun s:ℝ=>(s:ℂ)*dw.1 j) (dw.1 j) 0:=by have:=hsC.mul_const (dw.1 j);rwa [one_mul] at this
    exact hbb.const_add (z j)
   have hm:=ha.mul hb;have hY:0*(z j+((0:ℝ):ℂ)*dw.1 j)+(hd4 0:ℂ)*dw.1 j=dw.1 j:=by rw[hmR];simp
   rw[hY] at hm;exact hm
  have h2:HasDerivAt (fun s=>(γ s).2.1) dw.2.1 0:=by
   have hbb:HasDerivAt (fun s:ℝ=>(s:ℂ)*dw.2.1) dw.2.1 0:=by have:=hsC.mul_const dw.2.1;rwa [one_mul] at this
   exact hbb.const_add v
  have h3:HasDerivAt (fun s=>(γ s).2.2) dw.2.2 0:=by
   have hbb:HasDerivAt (fun s:ℝ=>s*dw.2.2) dw.2.2 0:=by have:=(hasDerivAt_id (0:ℝ)).mul_const dw.2.2;rwa [one_mul] at this
   exact hbb.const_add t
  exact h1.prodMk (h2.prodMk h3)
 have hwg:Continuous Nsq:=by
  refine continuous_finsetSum _ fun j _=>nT.comp ?_
  exact cK.add (Complex.continuous_ofReal.mul cK)
 have hγ_cont:ContinuousAt γ 0:=hγ_deriv.continuousAt
 have hri:∀ᶠ s in 𝓝 (0:ℝ),0 < Nsq s:=
  (isOpen_lt cK hwg).mem_nhds (by show 0 < Nsq 0;rw[hhn];norm_num)
 have hvA:∀ᶠ s in 𝓝 (0:ℝ),qg4 k b (γ s).1:=by
  have hbz:IsOpen { r:Amb | qg4 k b r.1 }:=
   qcP.preimage
    (show Continuous (fun r:Amb=>qg3 b (r.1 k)) from ((cP k).comp cF).mul cK)
  exact hγ_cont.eventually (hbz.mem_nhds (by show qg4 k b (γ 0).1;rw[hγ0];exact hp))
 have hev:(fun s=>qhl k b (qg6 k b (γ s))) =ᶠ[𝓝 (0:ℝ)] γ:=by
  filter_upwards [hri,hvA] with s hNs hed
  have hun : ∑ j:Fin 3,normSq ((γ s).1 j)=1:=by
   have : ∑ j:Fin 3,normSq ((γ s).1 j)=(hd4 s)^2*Nsq s:=by simp only[γ,Nsq,map_mul,nR,<- sq,fML]
   rw[this];dsimp only[hd4];rw[inv_pow,sQ (le_of_lt hNs),inv_mul_cancel₀ (ne_of_gt hNs)]
  let ps:qhC:=(⟨(γ s).1,hun⟩,(γ s).2.1,(γ s).2.2);have hlc:=qcn (k:=k) (b:=b) (p:=ps) hed;have hgF:=qbb (k:=k) (b:=b) (p:=ps) hed;have hY:=qei k b hgF
  have h1:(qhl k b (qg6 k b (γ s))).1=(γ s).1:=by
   have hbd:=gA (fun r:qhC=>r.1.1) hlc;change qhD k b (qhm k b ps)=ps.1.1;rw[<- hY];exact hbd
  have h2:(qhl k b (qg6 k b (γ s))).2=(γ s).2:=by
   have:=gA Prod.snd hlc
   simpa[qhl,qgB,qhm,ps] using this
  exact pE h1 h2
 have hp0:HasDerivAt (fun s=>qhl k b (qg6 k b (γ s)))
  (qha k b (qhm k b p) (qgH k b hhz dw)) 0:=by
  have hg8:0 < (qg3 b ((γ 0).1 k)).re:=by rw[hγ0];exact hp.1
  have hc:HasDerivAt (fun s=>qg6 k b (γ s)) (qgH k b hhz dw) 0:=by
   have hfc:HasFDerivAt (qg6 k b) (qgH k b hhz) (γ 0):=by rw[hγ0];exact qbg k b hp.1
   exact hfc.comp_hasDerivAt 0 hγ_deriv
  have hfl:HasFDerivAt (qhl k b) (qha k b (qhm k b p)) (qg6 k b (γ 0)):=by rw[hγ0];exact qbC k b (qbb hp)
  exact hfl.comp_hasDerivAt 0 hc
 exact hp0.unique (hγ_deriv.congr_of_eventuallyEq hev)
lemma qr (k:Fin 3) (b:Bool) :
 ContDiffOn ℝ ∞ (fun xu:Space 8 × Space 8=>qha k b xu.1 xu.2) (qg5 ×ˢ univ):=by
 have hf:ContDiffOn ℝ ∞ (fderiv ℝ (qhl k b)) qg5:=by
  intro x hx
  exact ((qbU k b).contDiffAt (qdl.mem_nhds hx)).fderiv_right
   (by simp) |>.contDiffWithinAt
 have h1:ContDiffOn ℝ ∞ (fun xu:Space 8 × Space 8=>qha k b xu.1) (qg5 ×ˢ univ):=
  hf.comp contDiff_fst.contDiffOn (fun xu hxu=>hxu.1)
 exact h1.clm_apply contDiff_snd.contDiffOn
lemma ql (k:Fin 3) (b:Bool) :
 ContDiffOn ℝ ∞ (fun pw:Amb × Amb=>qgH k b pw.1 pw.2)
  ({ p:Amb | 0 < (qg3 b (p.1 k)).re } ×ˢ univ):=by
 have hbz:IsOpen { p:Amb | 0 < (qg3 b (p.1 k)).re }:=
  isOpen_lt cK (Complex.continuous_re.comp (((cP k).comp cF).mul cK))
 have hf:ContDiffOn ℝ ∞ (fderiv ℝ (qg6 k b)) { p:Amb | 0 < (qg3 b (p.1 k)).re }:=by
  intro p hp
  exact ((qbw k b).contDiffAt (hbz.mem_nhds hp)).fderiv_right
   (by simp) |>.contDiffWithinAt
 have h1:ContDiffOn ℝ ∞ (fun pw:Amb × Amb=>qgH k b pw.1)
  ({ p:Amb | 0 < (qg3 b (p.1 k)).re } ×ˢ univ):=
  hf.comp contDiff_fst.contDiffOn (fun pw hpw=>hpw.1)
 exact h1.clm_apply contDiff_snd.contDiffOn
lemma qbD {k₁ k₂ : Fin 3} {b₁ b₂ : Bool} {x:Space 8}
 (hx:x∈qg5) {m':ℕ}
 (hed:qg4 k₂ b₂ (qif m' (qhD k₁ b₁ x))) (u:Space 8) :
 qha k₂ b₂ ((qhF k₂ b₂) ((qhF k₁ b₁).symm x))
  (fderiv ℝ ((qhF k₂ b₂) ∘ (qhF k₁ b₁).symm) x u) =
 qgG m' (qha k₁ b₁ x u):=by
 let g:Space 8->qhC:=fun y=>qih m' (qgB k₁ b₁ y)
 have heP:ContinuousOn g qg5:=
  (qcO m').comp_continuousOn (qP k₁ b₁)
 have hfy:IsOpen (qg5∩g ⁻¹' { r:qhC | qg4 k₂ b₂ r.1.1 }):=
  heP.isOpen_inter_preimage qdl (qdj k₂ b₂)
 have hxV:x∈qg5∩g ⁻¹' { r:qhC | qg4 k₂ b₂ r.1.1 }:=by
  refine ⟨hx,?_⟩
  show qg4 k₂ b₂ (qih m' (qgB k₁ b₁ x)).1.1
  simp[qih,qig,qei k₁ b₁ hx,hed]
 have hvU:(qhl k₂ b₂ ∘ ((qhF k₂ b₂) ∘ (qhF k₁ b₁).symm)) =ᶠ[𝓝 x]
  (qgG m' ∘ qhl k₁ b₁):=by
  filter_upwards [hfy.mem_nhds hxV] with y hy
  have hty:(qhF k₂ b₂) ((qhF k₁ b₁).symm y)=qhm k₂ b₂ (g y):=by
   change qfA k₂ b₂ (qM (qgB k₁ b₁ y))=qhm k₂ b₂ (g y);rw[<- qg2 m' (qgB k₁ b₁ y),qdL hy.2]
  change qhl k₂ b₂ ((qhF k₂ b₂) ((qhF k₁ b₁).symm y))=qgG m' (qhl k₁ b₁ y);rw[hty];have hlc:=qcn (k:=k₂) (b:=b₂) hy.2;have hgF:=qbb (k:=k₂) (b:=b₂) hy.2;have hY:=qei k₂ b₂ hgF
  have h1:(qhl k₂ b₂ (qhm k₂ b₂ (g y))).1=(g y).1.1:=by
   have hbd:=gA (fun r:qhC=>r.1.1) hlc;change qhD k₂ b₂ (qhm k₂ b₂ (g y))=(g y).1.1;rw[<- hY];exact hbd
  have h2:(qhl k₂ b₂ (qhm k₂ b₂ (g y))).2=(g y).2:=by
   have:=gA Prod.snd hlc
   simpa[qhl,qgB] using this
  refine pE ?_ ?_
  {rw[h1];simp[g,qih,qig,qgG,qhl,qei k₁ b₁ hy.1]}
  {rw[h2];simp[g,qih,qgG,qhl,qgB]}
 have hvr:HasFDerivAt ((qhF k₂ b₂) ∘ (qhF k₁ b₁).symm)
  (fderiv ℝ ((qhF k₂ b₂) ∘ (qhF k₁ b₁).symm) x) x:=by
  have hbD:x∈(qhF k₁ b₁).symm ⁻¹' (qhF k₂ b₂).source∩(qhF k₁ b₁).target:=by
   refine ⟨?_,hx⟩
   show qM (qgB k₁ b₁ x)∈qg7 k₂ b₂
   rw[<- qg2 m' (qgB k₁ b₁ x)];exact ⟨g x,hxV.2,rfl⟩
  have hbz:IsOpen ((qhF k₁ b₁).symm ⁻¹' (qhF k₂ b₂).source∩(qhF k₁ b₁).target):=by
   rw[Set.inter_comm];exact (qhF k₁ b₁).continuousOn_invFun.isOpen_inter_preimage qdl (qdm k₂ b₂)
  exact ((qF k₁ k₂ b₁ b₂).contDiffAt (hbz.mem_nhds hbD)).differentiableAt
   (by simp) |>.hasFDerivAt
 have hwr:(qhF k₂ b₂) ((qhF k₁ b₁).symm x)∈qg5:=by
  have hbD:qM (qgB k₁ b₁ x)∈(qhF k₂ b₂).source:=by rw[<- qg2 m' (qgB k₁ b₁ x)];exact ⟨g x,hxV.2,rfl⟩
  exact (qhF k₂ b₂).map_source hbD
 have hs9:HasFDerivAt (qhl k₂ b₂ ∘ ((qhF k₂ b₂) ∘ (qhF k₁ b₁).symm))
  ((qha k₂ b₂ ((qhF k₂ b₂) ((qhF k₁ b₁).symm x))).comp (fderiv ℝ ((qhF k₂ b₂) ∘ (qhF k₁ b₁).symm) x)) x:=
  (qbC k₂ b₂ hwr).comp x hvr
 have hvn:HasFDerivAt (qgG m' ∘ qhl k₁ b₁)
  ((qgG m').comp (qha k₁ b₁ x)) x:=
  (qgG m').hasFDerivAt.comp x (qbC k₁ b₁ hx)
 have hE:=hs9.unique (hvn.congr_of_eventuallyEq hvU);exact gF (gA DFunLike.coe hE) u
def qhq (q:M):qhC:=Classical.choose (qej q)
lemma qcV (q:M) :
 qg4 (qe1 q).1 (qe1 q).2 (qhq q).1.1:=
 (cCS (qej q)).1
lemma qgh (q:M):qM (qhq q)=q:=
 (cCS (qej q)).2
def qgi (p:qhC):Fin 7:=
 Classical.choose ((qgz (qhq (qM p)) p).mp (qgh (qM p)))
lemma qcW (p:qhC):qih (qgi p).val (qhq (qM p))=p:=
 cCS ((qgz (qhq (qM p)) p).mp (qgh (qM p)))
def qgI (p:qhC) (v:Space 8):qhM:=
 qg9 (qgi p).val
  (qgg (qhq (qM p)).1.1 (qha (qe1 (qM p)).1 (qe1 (qM p)).2 (qhm (qe1 (qM p)).1 (qe1 (qM p)).2 (qhq (qM p))) v))
def qhr (p:qhC) (ξ : qhM):Space 8:=
 let p':=qhq (qM p);let idx:=qe1 (qM p)
 qgH idx.1 idx.2 (p'.1.1,p'.2.1,p'.2.2)
  (qfJ p'.1.1 (qg9 (7-(qgi p).val) ξ))
lemma qbZ {k:Fin 3} {b:Bool} {p:qhC} (hp:qg4 k b p.1.1)
 (v:Space 8) :
 qgI p v = qgg p.1.1 (qha k b (qhm k b p) (fderiv ℝ ((qhF k b) ∘ (chartAt (Space 8) (qM p)).symm) (chartAt (Space 8) (qM p) (qM p)) v)):=by
 set idx:=qe1 (qM p);set p':=qhq (qM p);set m:=qgi p;have hp':qg4 idx.1 idx.2 p'.1.1:=qcV (qM p);have hqp':qM p'=qM p:=qgh (qM p);have hm:qih m.val p'=p:=qcW p;have hx':qhm idx.1 idx.2 p'∈qg5:=qbb hp'
 have hoD:chartAt (Space 8) (qM p) (qM p)=qhm idx.1 idx.2 p':=by
  change qfA idx.1 idx.2 (qM p)=qhm idx.1 idx.2 p';rw[<- hqp',qdL hp']
 have hlift_p':qhD idx.1 idx.2 (qhm idx.1 idx.2 p')=p'.1.1:=by
  have hlc:=qcn (k:=idx.1) (b:=idx.2) hp';have hY:=qei idx.1 idx.2 hx';have hbd:=gA (fun r:qhC=>r.1.1) hlc;rw[<- hY];exact hbd
 have hnw:p.1.1=qif m.val p'.1.1:=by
  have:=gA (fun r:qhC=>r.1.1) hm
  simpa[qih,qig] using this.symm
 have hsM:qg4 k b (qif m.val (qhD idx.1 idx.2 (qhm idx.1 idx.2 p'))):=by rw[hlift_p',<- hnw];exact hp
 have hpB:(qhF k b) ((qhF idx.1 idx.2).symm (qhm idx.1 idx.2 p'))=qhm k b p:=by
  change qfA k b (qM (qgB idx.1 idx.2 (qhm idx.1 idx.2 p')))=qhm k b p;rw[qcn hp',hqp',qdL hp]
 have hn8:=qbD (k₁:=idx.1) (k₂:=k) (b₁:=idx.2) (b₂:=b)
  hx' hsM v
 rw[hpB] at hn8;rw[hoD]
 show qg9 m.val (qgg p'.1.1 (qha idx.1 idx.2 (qhm idx.1 idx.2 p') v)) = qgg p.1.1 (qha k b (qhm k b p) (fderiv ℝ (qhF k b ∘ (qhF idx.1 idx.2).symm) (qhm idx.1 idx.2 p') v))
 rw[hn8,hnw,qcs]
lemma qdr (m:ℕ) (p:qhC) (v:Space 8) :
 qgI (qih m p) v=qg9 m (qgI p v):=by
 unfold qgI;simp only[qg2];set p':=qhq (qM p);set vn:=qgi (qih m p);set vo:=qgi p;have hr₁ : qih vn.val p'=qih m p:=by have:=qcW (qih m p);simpa[p',vn,qg2] using this
 have hr₂ : qih vo.val p'=p:=qcW p;have hcC:qih (m+vo.val) p'=qih vn.val p':=by rw[qgw,hr₂,hr₁]
 have hx8:((m+vo.val)+(7-vn.val)) % 7=0:=by
  have htm:qih ((m+vo.val)+(7-vn.val)) p'=p':=by
   rw[Nat.add_comm (m+vo.val),qgw,hcC,<- qgw,<- qgx];have hyg:vn.val < 7:=vn.2
   have:(7-vn.val+vn.val) % 7=0:=by omega
   rw[this,qf7]
  exact qf9 (gA Prod.fst htm)
 have hwJ:vn.val % 7=(m+vo.val) % 7:=by omega
 rw[<- qe8,<- qe9 (m+vo.val),<- hwJ,qe9]
lemma qI {k:Fin 3} {b:Bool} {x:Space 8} (hx:x∈qg5)
 (u:Space 8) :
 qgI (qgB k b x)
  (fderiv ℝ ((chartAt (Space 8) (qM (qgB k b x))) ∘ (qhF k b).symm) x u) =
 qgg (qhD k b x) (qha k b x u):=by
 set p:=qgB k b x;set q:=qM p;have hp:qg4 k b p.1.1:=qbT k b hx;rw[qbZ hp];have hfD:qhm k b p=x:=qco hx;have hY:p.1.1=qhD k b x:=qei k b hx;rw[hfD,hY];set idx:=qe1 q;have ho7:q∈(qhF k b).source:=⟨p,hp,rfl⟩;have hho:q∈(qhF idx.1 idx.2).source:=qej q
 have h1:HasFDerivAt ((qhF idx.1 idx.2) ∘ (qhF k b).symm)
  (fderiv ℝ ((qhF idx.1 idx.2) ∘ (qhF k b).symm) x) x:=by
  have hbD:x∈(qhF k b).symm ⁻¹' (qhF idx.1 idx.2).source∩(qhF k b).target:=
   ⟨hho,hx⟩
  have hbz:IsOpen ((qhF k b).symm ⁻¹' (qhF idx.1 idx.2).source∩(qhF k b).target):=by
   rw[Set.inter_comm];exact (qhF k b).continuousOn_invFun.isOpen_inter_preimage qdl (qdm idx.1 idx.2)
  exact ((qF k idx.1 b idx.2).contDiffAt (hbz.mem_nhds hbD)).differentiableAt
   (by simp) |>.hasFDerivAt
 have h2:HasFDerivAt ((qhF k b) ∘ (qhF idx.1 idx.2).symm)
  (fderiv ℝ ((qhF k b) ∘ (qhF idx.1 idx.2).symm) (qhF idx.1 idx.2 q))
  (qhF idx.1 idx.2 q):=by
  have hbD:qhF idx.1 idx.2 q ∈ (qhF idx.1 idx.2).symm ⁻¹' (qhF k b).source∩(qhF idx.1 idx.2).target:=
   ⟨by simpa[(qhF idx.1 idx.2).left_inv hho] using ho7,(qhF idx.1 idx.2).map_source hho⟩
  have hbz:IsOpen ((qhF idx.1 idx.2).symm ⁻¹' (qhF k b).source∩(qhF idx.1 idx.2).target):=by
   rw[Set.inter_comm];exact (qhF idx.1 idx.2).continuousOn_invFun.isOpen_inter_preimage qdl (qdm k b)
  exact ((qF idx.1 k idx.2 b).contDiffAt (hbz.mem_nhds hbD)).differentiableAt
   (by simp) |>.hasFDerivAt
 have hbh:HasFDerivAt (((qhF k b) ∘ (qhF idx.1 idx.2).symm) ∘ ((qhF idx.1 idx.2) ∘ (qhF k b).symm))
  ((fderiv ℝ ((qhF k b) ∘ (qhF idx.1 idx.2).symm) (qhF idx.1 idx.2 q)).comp (fderiv ℝ ((qhF idx.1 idx.2) ∘ (qhF k b).symm) x)) x:=
  h2.comp x h1
 have hev:(((qhF k b) ∘ (qhF idx.1 idx.2).symm) ∘ ((qhF idx.1 idx.2) ∘ (qhF k b).symm)) =ᶠ[𝓝 x] id:=by
  have hbz:IsOpen ((qhF k b).symm ⁻¹' (qhF idx.1 idx.2).source∩qg5):=by
   rw[Set.inter_comm];exact (qhF k b).continuousOn_invFun.isOpen_inter_preimage qdl (qdm idx.1 idx.2)
  filter_upwards [hbz.mem_nhds ⟨hho,hx⟩] with y hy;simp only[Function.comp_apply,id_eq];rw[(qhF idx.1 idx.2).left_inv hy.1,(qhF k b).right_inv hy.2]
 have hid:HasFDerivAt (((qhF k b) ∘ (qhF idx.1 idx.2).symm) ∘ ((qhF idx.1 idx.2) ∘ (qhF k b).symm)) (ContinuousLinearMap.id ℝ (Space 8)) x:=
  (hasFDerivAt_id x).congr_of_eventuallyEq hev
 have hE:=gF (gA DFunLike.coe (hbh.unique hid)) u;change qgg (qhD k b x) (qha k b x ((fderiv ℝ (qhF k b ∘ (qhF idx.1 idx.2).symm) (qhF idx.1 idx.2 q)) ((fderiv ℝ (qhF idx.1 idx.2 ∘ (qhF k b).symm) x) u))) = qgg (qhD k b x) (qha k b x u);rw[show (fderiv ℝ (qhF k b ∘ (qhF idx.1 idx.2).symm) (qhF idx.1 idx.2 q)) ((fderiv ℝ (qhF idx.1 idx.2 ∘ (qhF k b).symm) x) u)=u from hE]
lemma qct (p:qhC) (v:Space 8) :
 qhr p (qgI p v)=v:=by
 unfold qhr qgI;set p':=qhq (qM p);set idx:=qe1 (qM p);set m:=qgi p;have hp':qg4 idx.1 idx.2 p'.1.1:=qcV (qM p);have hx':qhm idx.1 idx.2 p'∈qg5:=qbb hp';have hko:(7-m.val+m.val) % 7=0:=by have:=m.2;omega
 dsimp only;rw[<- qe8,<- qe9,hko,qeo];have hlc:=qcn (k:=idx.1) (b:=idx.2) hp';have hY:=qei idx.1 idx.2 hx'
 have hgn:qhl idx.1 idx.2 (qhm idx.1 idx.2 p')=(p'.1.1,p'.2.1,p'.2.2):=by
  refine pE ?_ ?_
  {have hbd:=gA (fun r:qhC=>r.1.1) hlc;change qhD idx.1 idx.2 (qhm idx.1 idx.2 p')=p'.1.1;rw[<- hY];exact hbd}
  {have:=gA Prod.snd hlc;simpa[qhl,qgB] using this}
 have hbF:qhp p'.1.1 (qha idx.1 idx.2 (qhm idx.1 idx.2 p') v).1=0:=by
  have hzp:qhD idx.1 idx.2 (qhm idx.1 idx.2 p')=p'.1.1:=by have:=gA Prod.fst hgn;simpa[qhl] using this
  rw[<- hzp];exact qcU idx.1 idx.2 hx' v
 rw[qQ p'.1.2 hbF,<- hgn];exact qG idx.1 idx.2 hx' v
lemma qcu (p:qhC) (ξ : qhM) :
 qgI p (qhr p ξ) = ξ:=by
 unfold qgI qhr;set p':=qhq (qM p);set idx:=qe1 (qM p);set m:=qgi p;have hp':qg4 idx.1 idx.2 p'.1.1:=qcV (qM p);have hko:(m.val+(7-m.val)) % 7=0:=by have:=m.2;omega
 have hbF:qhp p'.1.1 (qfJ p'.1.1 (qg9 (7-m.val) ξ)).1=0:=
  qbB p'.1.2 _
 dsimp only;rw[qH idx.1 idx.2 hp' hbF,qR,<- qe8,<- qe9,hko,qeo]
lemma qep (m:ℕ) (p:qhC) (ξ : qhM) :
 qhr (qih m p) (qg9 m ξ)=qhr p ξ:=by
 have h1:=qcu (qih m p) (qg9 m ξ);have h2:=qdr m p (qhr p ξ);rw[qcu] at h2;have h3:qgI (qih m p) (qhr (qih m p) (qg9 m ξ)) = qgI (qih m p) (qhr p ξ):=h1.trans h2.symm;have h4:=gA (qhr (qih m p)) h3;simpa[qct] using h4
lemma qcX {k:Fin 3} {b:Bool} {p:qhC} (hp:qg4 k b p.1.1) (ξ : qhM) :
 fderiv ℝ ((qhF k b) ∘ (chartAt (Space 8) (qM p)).symm)
  (chartAt (Space 8) (qM p) (qM p)) (qhr p ξ) =
 qgH k b (p.1.1,p.2.1,p.2.2) (qfJ p.1.1 ξ):=by
 have h1:=qbZ hp (qhr p ξ);rw[qcu] at h1;have hx:=qbb hp;have hlc:=qcn (k:=k) (b:=b) hp;have hY:=qei k b hx
 have hgn:qhl k b (qhm k b p)=(p.1.1,p.2.1,p.2.2):=by
  refine pE ?_ ?_
  {have hbd:=gA (fun r:qhC=>r.1.1) hlc;change qhD k b (qhm k b p)=p.1.1;rw[<- hY];exact hbd}
  {have:=gA Prod.snd hlc;simpa[qhl,qgB] using this}
 have hbF:qhp p.1.1 (qha k b (qhm k b p) (fderiv ℝ (qhF k b ∘ (chartAt (Space 8) (qM p)).symm) (chartAt (Space 8) (qM p) (qM p)) (qhr p ξ))).1=0:=by
  have hzp:qhD k b (qhm k b p)=p.1.1:=by have:=gA Prod.fst hgn;simpa[qhl] using this
  rw[<- hzp];exact qcU k b hx _
 have h2:=gA (fun y=>qgH k b (p.1.1,p.2.1,p.2.2) (qfJ p.1.1 y)) h1.symm;rw[qQ p.1.2 hbF] at h2
 conv_lhs at h2=>rw[<- hgn]
 rw[qG k b hx] at h2;exact h2
lemma qeq (p:qhC) (v₁ v₂ : Space 8) :
 qgI p (v₁ + v₂)=qgI p v₁ + qgI p v₂:=by
 unfold qgI;rw[ContinuousLinearMap.map_add]
 refine pE (funext fun j=>?_) ?_
 {simp[qg9,qif,qgg];ring}
 {simp[qg9,qgg];ring}
lemma qdT (p:qhC) (c:ℝ) (v:Space 8) :
 qgI p (c•v)=c•qgI p v:=by
 unfold qgI
 have hsm:(qha (qe1 (qM p)).1 (qe1 (qM p)).2 (qhm (qe1 (qM p)).1 (qe1 (qM p)).2 (qhq (qM p)))) (c•v) = c•(qha (qe1 (qM p)).1 (qe1 (qM p)).2 (qhm (qe1 (qM p)).1 (qe1 (qM p)).2 (qhq (qM p)))) v:=
  ContinuousLinearMap.map_smul _ c v
 rw[hsm]
 refine pE (funext fun j=>?_) ?_
 {simp[qg9,qif,qgg,Complex.real_smul];ring}
 {simp[qg9,qgg,Complex.real_smul];ring}
def qfa (p:qhC):TangentSpace (Model 8) (qM p) ≃ₗ[ℝ] qhM where
 toFun:=fun v=>qgI p v
 invFun:=fun ξ=>qhr p ξ
 left_inv:=fun v=>qct p v
 right_inv:=fun ξ=>qcu p ξ
 map_add':=fun v₁ v₂=>qeq p v₁ v₂
 map_smul':=fun c v=>qdT p c v
end P.T
noncomputable section
namespace P.D
open P
open scoped Manifold ContDiff Topology Matrix Classical
open Set hiding pi
open OMA.S_mo_58793 P.L P.B P.B2
 P.T
def qhN (z:Fin 3->ℂ):Fin 3->ℂ:=![z 2,z 0,z 1]
def tau (z:Fin 3->ℂ):Fin 3->ℂ:=![z 1,z 2,z 0]
lemma qgj (z:Fin 3->ℂ):tau (qhN z)=z:=by ext j;fin_cases j<;>rfl
lemma qgk (z:Fin 3->ℂ):qhN (tau z)=z:=by ext j;fin_cases j<;>rfl
lemma qcv (z:Fin 3->ℂ) :
 ∑ k:Fin 3,normSq (qhN z k) = ∑ k:Fin 3,normSq (z k):=by
 simp[f3,qhN];ring
lemma qdU (z:Fin 3->ℂ) :
 ∑ k:Fin 3,normSq (tau z k) = ∑ k:Fin 3,normSq (z k):=by
 simp[f3,tau];ring
lemma qfb (m:ℕ) (z:Fin 3->ℂ) :
 qhN (qif m z)=qif (4*m) (qhN z):=by
 ext j;fin_cases j
 {simp[qhN,qif,wt];left;congr 1;ring}
 {change qhk (m*1)*z 0=qhk (4*m*2)*z 0;congr 1;rw[<- qfy (m*1),<- qfy (4*m*2)];congr 1;omega}
 {change qhk (m*2)*z 1=qhk (4*m*4)*z 1;congr 1;rw[<- qfy (m*2),<- qfy (4*m*4)];congr 1;omega}
def qhO (u:Fin 4->ℂ):Space 8:=
 WithLp.toLp 2 ![(u 0).re,(u 0).im,(u 1).re,(u 1).im,(u 2).re,(u 2).im,(u 3).re,(u 3).im
 ]
def qhP (x:Space 8):Fin 4->ℂ:=
 ![⟨x 0,x 1⟩,⟨x 2,x 3⟩,⟨x 4,x 5⟩,⟨x 6,x 7⟩]
lemma qer (u:Fin 4->ℂ):qhP (qhO u)=u:=by ext j;fin_cases j<;>(apply Complex.ext<;>rfl)
lemma qes (x:Space 8):qhO (qhP x)=x:=by ext i;fin_cases i<;>rfl
lemma qds:ContDiff ℝ ∞ qhO:=by
 have hpi:ContDiff ℝ ∞ (fun u:Fin 4->ℂ =>
  (![(u 0).re,(u 0).im,(u 1).re,(u 1).im,(u 2).re,(u 2).im,(u 3).re,(u 3).im]:Fin 8->ℝ)):=by
  rw[dP];intro i
  have hu:∀ j:Fin 4,ContDiff ℝ ∞ (fun u:Fin 4->ℂ=>u j):=
   fun j=>(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℂ) j).contDiff
  fin_cases i
  {exact rM.comp (hu 0)}
  {exact iM.comp (hu 0)}
  {exact rM.comp (hu 1)}
  {exact iM.comp (hu 1)}
  {exact rM.comp (hu 2)}
  {exact iM.comp (hu 2)}
  {exact rM.comp (hu 3)}
  {exact iM.comp (hu 3)}
 exact (EuclideanSpace.equiv (Fin 8) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi
lemma qdt:ContDiff ℝ ∞ qhP:=by
 have hx:∀ i:Fin 8,ContDiff ℝ ∞ (fun x:Space 8=>x i):=
  fun i=>(EuclideanSpace.proj i:Space 8 →L[ℝ] ℝ).contDiff
 have hmk:∀ i j:Fin 8,ContDiff ℝ ∞ (fun x:Space 8=>(⟨x i,x j⟩:ℂ)):=by
  intro i j
  have:(fun x:Space 8=>(⟨x i,x j⟩:ℂ))=fun x=>(x i:ℂ)+(x j:ℂ)*Complex.I:=by ext x;apply Complex.ext<;>simp
  rw[this]
  exact (oR.comp (hx i)).add
   ((oR.comp (hx j)).mul dK)
 rw[dP];intro j;fin_cases j
 {exact hmk 0 1}
 {exact hmk 2 3}
 {exact hmk 4 5}
 {exact hmk 6 7}
def qhQ (p:Amb) (ξ : qhM):Amb × Space 8:=
 let hbu:=F1 p.1 *ᵥ ![p.2.1,ξ.2,ξ.1 2];let hbn:=F2 p.1 *ᵥ ![ξ.1 0,ξ.1 1,conj (hbu 1)]
 ((qhN p.1,conj (hbu 0),p.2.2),qhO ![hbu 2,hbn 0,hbn 1,hbn 2])
def qhR (p':Amb) (vec:Space 8):Amb × qhM:=
 let z:=tau p'.1;let u4:=qhP vec;let hby:=(F2 z)ᴴ *ᵥ ![u4 1,u4 2,u4 3];let hN:=(F1 z)ᴴ *ᵥ ![conj p'.2.1,conj (hby 2),u4 0]
 ((z,hN 0,p'.2.2),(![hby 0,hby 1,hN 2],hN 1))
def qhS (p:qhC) (ξ : qhM):qhC × Space 8:=
 let r:=qhQ (p.1.1,p.2.1,p.2.2) ξ
 ((⟨r.1.1,by dsimp only[r,qhQ];rw[qcv];exact p.1.2⟩,r.1.2.1,r.1.2.2),r.2)
def qhT (p':qhC) (vec:Space 8):qhC × qhM:=
 let r:=qhR (p'.1.1,p'.2.1,p'.2.2) vec
 ((⟨r.1.1,by dsimp only[r,qhR];rw[qdU];exact p'.1.2⟩,r.1.2.1,r.1.2.2),r.2)
lemma qet {p:Amb} (hz : ∑ j:Fin 3,normSq (p.1 j)=1) (ξ : qhM) :
 qhR (qhQ p ξ).1 (qhQ p ξ).2=(p,ξ):=by
 have hF1:=(qgd hz).1;have hF2:=(qgf hz).1;unfold qhR qhQ;dsimp only;rw[qgj,qer];set hbu:=F1 p.1 *ᵥ ![p.2.1,ξ.2,ξ.1 2];set hbn:=F2 p.1 *ᵥ ![ξ.1 0,ξ.1 1,conj (hbu 1)];have hu : ![hbu 2,hbn 0,hbn 1,hbn 2] 0=hbu 2:=rfl
 have hjh:(F2 p.1)ᴴ *ᵥ ![hbn 0,hbn 1,hbn 2]=![ξ.1 0,ξ.1 1,conj (hbu 1)]:=by
  have hcV : ![hbn 0,hbn 1,hbn 2]=hbn:=by ext j;fin_cases j<;>rfl
  rw[hcV];dsimp only[hbn];rw[mVV,hF2,m1V]
 have hx0:((F2 p.1)ᴴ *ᵥ ![hbn 0,hbn 1,hbn 2]) 0 = ξ.1 0:=by rw[hjh];rfl
 have hx1:((F2 p.1)ᴴ *ᵥ ![hbn 0,hbn 1,hbn 2]) 1 = ξ.1 1:=by rw[hjh];rfl
 have hx2:((F2 p.1)ᴴ *ᵥ ![hbn 0,hbn 1,hbn 2]) 2=conj (hbu 1):=by rw[hjh];rfl
 have hh0:(F1 p.1)ᴴ *ᵥ ![conj (conj (hbu 0)),conj (((F2 p.1)ᴴ *ᵥ ![hbn 0,hbn 1,hbn 2]) 2),hbu 2] = ![p.2.1,ξ.2,ξ.1 2]:=by
  rw[hx2,Complex.conj_conj,Complex.conj_conj];have hcV : ![hbu 0,hbu 1,hbu 2]=hbu:=by ext j;fin_cases j<;>rfl
  rw[hcV];dsimp only[hbu];rw[mVV,hF1,m1V]
 have hw0:((F1 p.1)ᴴ *ᵥ ![conj (conj (hbu 0)),conj (((F2 p.1)ᴴ *ᵥ ![hbn 0,hbn 1,hbn 2]) 2),hbu 2]) 0=p.2.1:=by rw[hh0];rfl
 have hw1:((F1 p.1)ᴴ *ᵥ ![conj (conj (hbu 0)),conj (((F2 p.1)ᴴ *ᵥ ![hbn 0,hbn 1,hbn 2]) 2),hbu 2]) 1 = ξ.2:=by rw[hh0];rfl
 have hw2:((F1 p.1)ᴴ *ᵥ ![conj (conj (hbu 0)),conj (((F2 p.1)ᴴ *ᵥ ![hbn 0,hbn 1,hbn 2]) 2),hbu 2]) 2 = ξ.1 2:=by rw[hh0];rfl
 refine pE (pE rfl (pE hw0 rfl)) (pE ?_ hw1)
 ext j;fin_cases j
 {exact hx0}
 {exact hx1}
 {exact hw2}
lemma qeu {p':Amb} (hz' : ∑ j:Fin 3,normSq (p'.1 j)=1) (vec:Space 8) :
 qhQ (qhR p' vec).1 (qhR p' vec).2=(p',vec):=by
 have hz : ∑ j:Fin 3,normSq (tau p'.1 j)=1:=by rw[qdU];exact hz'
 have hF1:=(qgd hz).2;have hF2:=(qgf hz).2;unfold qhQ qhR;dsimp only;rw[qgk];set z:=tau p'.1;set u4:=qhP vec;set hby:=(F2 z)ᴴ *ᵥ ![u4 1,u4 2,u4 3];set hN:=(F1 z)ᴴ *ᵥ ![conj p'.2.1,conj (hby 2),u4 0]
 have hjq:F1 z *ᵥ ![hN 0,hN 1,hN 2]=![conj p'.2.1,conj (hby 2),u4 0]:=by
  have hcV : ![hN 0,hN 1,hN 2]=hN:=by ext j;fin_cases j<;>rfl
  rw[hcV];dsimp only[hN];rw[mVV,hF1,m1V]
 have hy0:(F1 z *ᵥ ![hN 0,hN 1,hN 2]) 0=conj p'.2.1:=by rw[hjq];rfl
 have hy1:(F1 z *ᵥ ![hN 0,hN 1,hN 2]) 1=conj (hby 2):=by rw[hjq];rfl
 have hy2:(F1 z *ᵥ ![hN 0,hN 1,hN 2]) 2=u4 0:=by rw[hjq];rfl
 have hla:F2 z *ᵥ ![hby 0,hby 1,conj ((F1 z *ᵥ ![hN 0,hN 1,hN 2]) 1)] = ![u4 1,u4 2,u4 3]:=by
  rw[hy1,Complex.conj_conj];have hcV : ![hby 0,hby 1,hby 2]=hby:=by ext j;fin_cases j<;>rfl
  rw[hcV];dsimp only[hby];rw[mVV,hF2,m1V]
 have hu0:(F2 z *ᵥ ![hby 0,hby 1,conj ((F1 z *ᵥ ![hN 0,hN 1,hN 2]) 1)]) 0=u4 1:=by rw[hla];rfl
 have hu1:(F2 z *ᵥ ![hby 0,hby 1,conj ((F1 z *ᵥ ![hN 0,hN 1,hN 2]) 1)]) 1=u4 2:=by rw[hla];rfl
 have hu2:(F2 z *ᵥ ![hby 0,hby 1,conj ((F1 z *ᵥ ![hN 0,hN 1,hN 2]) 1)]) 2=u4 3:=by rw[hla];rfl
 have hxf : ![hby 0,hby 1,hN 2] 0=hby 0:=rfl;have hqS : ![hby 0,hby 1,hN 2] 1=hby 1:=rfl;have htR : ![hby 0,hby 1,hN 2] 2=hN 2:=rfl;rw[hxf,hqS,htR]
 refine pE (pE rfl (pE ?_ rfl)) ?_
 {rw[hy0,Complex.conj_conj]}
 {rw[hy2,hu0,hu1,hu2]
  have h4 : ![u4 0,u4 1,u4 2,u4 3]=u4:=by ext j;fin_cases j<;>rfl
  rw[h4];exact qes vec}
lemma qev (p:qhC) (ξ : qhM) :
 qhT (qhS p ξ).1 (qhS p ξ).2=(p,ξ):=by
 have h:=qet (p:=(p.1.1,p.2.1,p.2.2)) p.1.2 ξ;rcases p with ⟨⟨z,hz⟩,v,t⟩
 refine pE (pE (Subtype.ext ?_) (pE ?_ ?_)) ?_
 {exact gA (fun r:Amb × qhM=>r.1.1) h}
 {exact gA (fun r:Amb × qhM=>r.1.2.1) h}
 {exact gA (fun r:Amb × qhM=>r.1.2.2) h}
 {exact gA (fun r:Amb × qhM=>r.2) h}
lemma qew (p':qhC) (vec:Space 8) :
 qhS (qhT p' vec).1 (qhT p' vec).2=(p',vec):=by
 have h:=qeu (p':=(p'.1.1,p'.2.1,p'.2.2)) p'.1.2 vec;rcases p' with ⟨⟨z',hz'⟩,y',t'⟩
 refine pE (pE (Subtype.ext ?_) (pE ?_ ?_)) ?_
 {exact gA (fun r:Amb × Space 8=>r.1.1) h}
 {exact gA (fun r:Amb × Space 8=>r.1.2.1) h}
 {exact gA (fun r:Amb × Space 8=>r.1.2.2) h}
 {exact gA (fun r:Amb × Space 8=>r.2) h}
lemma qfc (a b c x y z:ℂ) :
 qij a b c *ᵥ ![x,y,z]=![a*x,b*y,c*z]:=by
 ext i;fin_cases i<;>simp[qij,Matrix.mulVec,dotProduct,f3]
lemma qex (m:ℕ) {p:Amb} (hz : ∑ j:Fin 3,normSq (p.1 j)=1) (ξ : qhM) :
 qhQ (qgG m p) (qg9 m ξ) = (qgG (4*m) (qhQ p ξ).1,(qhQ p ξ).2):=by
 have hF1:=qdP m hz;have hF2:=qdS m hz
 have hc3:conj (qhk (3*m))=qhk (4*m):=by
  have hbb:qhk (3*m)*qhk (4*m)=1:=by
   rw[<- qfw,qbR]
   have:3*m+4*m=7*m:=by ring
   rw[this,nM]
  exact mul_left_cancel₀ (qdh _) ((qbd (qdJ _)).trans hbb.symm)
 have hdn:m*wt 0=m:=by simp[wt]
 have hcO:m*wt 1=2*m:=by simp[wt];ring
 have hdM:m*wt 2=4*m:=by simp[wt];ring
 unfold qhQ;dsimp only[qgG,qg9,ContinuousLinearMap.coe_mk',LinearMap.coe_mk,AddHom.coe_mk]
 have hfZ:F1 (qif m p.1) *ᵥ ![qhk m*p.2.1,qhk m * ξ.2,qif m ξ.1 2] = qij (qhk (3*m)) (qhk (3*m)) 1 *ᵥ (F1 p.1 *ᵥ ![p.2.1,ξ.2,ξ.1 2]):=by
  have hv : ![qhk m*p.2.1,qhk m * ξ.2,qif m ξ.1 2] = qij (qhk m) (qhk m) (qhk (4*m)) *ᵥ ![p.2.1,ξ.2,ξ.1 2]:=by rw[qfc];simp[qif,hdM]
  rw[hv,mVV,hF1,<- mVV]
 set hbu:=F1 p.1 *ᵥ ![p.2.1,ξ.2,ξ.1 2];have hy0:(F1 (qif m p.1) *ᵥ ![qhk m*p.2.1,qhk m * ξ.2,qif m ξ.1 2]) 0 = qhk (3*m)*hbu 0:=by rw[hfZ];simp[qij,Matrix.mulVec,dotProduct,f3]
 have hy1:(F1 (qif m p.1) *ᵥ ![qhk m*p.2.1,qhk m * ξ.2,qif m ξ.1 2]) 1 = qhk (3*m)*hbu 1:=by rw[hfZ];simp[qij,Matrix.mulVec,dotProduct,f3]
 have hy2:(F1 (qif m p.1) *ᵥ ![qhk m*p.2.1,qhk m * ξ.2,qif m ξ.1 2]) 2 = hbu 2:=by rw[hfZ];simp[qij,Matrix.mulVec,dotProduct,f3]
 have hfU:F2 (qif m p.1) *ᵥ ![qif m ξ.1 0,qif m ξ.1 1,conj ((F1 (qif m p.1) *ᵥ ![qhk m*p.2.1,qhk m * ξ.2,qif m ξ.1 2]) 1)] = F2 p.1 *ᵥ ![ξ.1 0,ξ.1 1,conj (hbu 1)]:=by
  rw[hy1,map_mul,hc3];have hv : ![qif m ξ.1 0,qif m ξ.1 1,qhk (4*m)*conj (hbu 1)] = qij (qhk m) (qhk (2*m)) (qhk (4*m)) *ᵥ ![ξ.1 0,ξ.1 1,conj (hbu 1)]:=by rw[qfc];simp[qif,hdn,hcO]
  rw[hv,mVV,hF2]
 refine pE (pE (qfb m p.1) (pE ?_ rfl)) ?_
 {rw[hy0,map_mul,hc3]}
 {rw[hy2,hfU]}
lemma qfd (m:ℕ) (p:qhC) (ξ : qhM) :
 qhS (qih m p) (qg9 m ξ)=(qih (4*m) (qhS p ξ).1,(qhS p ξ).2):=by
 have h:=qex m (p:=(p.1.1,p.2.1,p.2.2)) p.1.2 ξ;have h1:(qhQ (qgG m (p.1.1,p.2.1,p.2.2)) (qg9 m ξ)).1.1 = (qgG (4*m) (qhQ (p.1.1,p.2.1,p.2.2) ξ).1).1:=gA (fun r=>r.1.1) h;have h2:(qhQ (qgG m (p.1.1,p.2.1,p.2.2)) (qg9 m ξ)).1.2.1 = (qgG (4*m) (qhQ (p.1.1,p.2.1,p.2.2) ξ).1).2.1:=gA (fun r=>r.1.2.1) h;have h3:(qhQ (qgG m (p.1.1,p.2.1,p.2.2)) (qg9 m ξ)).1.2.2 = (qgG (4*m) (qhQ (p.1.1,p.2.1,p.2.2) ξ).1).2.2:=gA (fun r=>r.1.2.2) h;have h4:(qhQ (qgG m (p.1.1,p.2.1,p.2.2)) (qg9 m ξ)).2 = (qhQ (p.1.1,p.2.1,p.2.2) ξ).2:=gA (fun r=>r.2) h;exact pE (pE (Subtype.ext h1) (pE h2 h3)) h4
lemma qfe (m:ℕ) (p':qhC) (vec:Space 8) :
 qhT (qih m p') vec=(qih (2*m) (qhT p' vec).1,qg9 (2*m) (qhT p' vec).2):=by
 set p:=(qhT p' vec).1;set ξ:=(qhT p' vec).2;have hlW:=qew p' vec;have h1:=qfd (2*m) p ξ
 have h8:qih (4*(2*m)) (qhS p ξ).1=qih m p':=by
  rw[hlW,<- qgx (4*(2*m)),<- qgx m];congr 1;omega
 rw[h8,hlW] at h1;have h2:=gA (fun r:qhC × Space 8=>qhT r.1 r.2) h1;simpa[qev] using h2.symm
def qhs (tv:TangentBundle (Model 8) M):M × Space 8:=
 let p:=qhq tv.proj;let r:=qhS p (qgI p tv.snd)
 (qM r.1,r.2)
def qhb (qv:M × Space 8):TangentBundle (Model 8) M:=
 let p':=qhq qv.1;let r:=qhT p' qv.2
 ⟨qM r.1,qhr r.1 r.2⟩
lemma qgl (p:qhC) (v:Space 8) :
 qhs ⟨qM p,v⟩=(qM (qhS p (qgI p v)).1,(qhS p (qgI p v)).2):=by
 unfold qhs;dsimp only;set p₀:=qhq (qM p);set m:=qgi p;have hm:qih m.val p₀ = p:=qcW p
 have h1:qhS p (qgI p v) = (qih (4*m.val) (qhS p₀ (qgI p₀ v)).1,(qhS p₀ (qgI p₀ v)).2):=by
  conv_lhs=>rw[<- hm]
  rw[qdr,qfd]
 rw[h1,qg2]
lemma qey (p:qhC) (v:TangentSpace (Model 8) (qM p)) :
 qhs ⟨qM p,v⟩=(qM (qhS p (qgI p v)).1,(qhS p (qgI p v)).2):=
 qgl p v
lemma qfK (p':qhC) (vec:Space 8) :
 qhb (qM p',vec)=⟨qM (qhT p' vec).1,qhr (qhT p' vec).1 (qhT p' vec).2⟩:=by
 unfold qhb;dsimp only;set p'₀:=qhq (qM p');set m:=qgi p';have hm:qih m.val p'₀ = p':=qcW p'
 have h1:qhT p' vec = (qih (2*m.val) (qhT p'₀ vec).1,qg9 (2*m.val) (qhT p'₀ vec).2):=by
  conv_lhs=>rw[<- hm]
  exact qfe m.val p'₀ vec
 rw[h1]
 refine Bundle.TotalSpace.ext (qg2 (2*m.val) _).symm ?_
 have hE:qhr (qih (2*m.val) (qhT p'₀ vec).1)
  (qg9 (2*m.val) (qhT p'₀ vec).2) =
  qhr (qhT p'₀ vec).1 (qhT p'₀ vec).2:=
  qep (2*m.val) _ _
 exact heq_of_eq hE.symm
def qht:TangentBundle (Model 8) M ≃ M × Space 8 where
 toFun:=qhs
 invFun:=qhb
 left_inv tv:=by
  rcases tv with ⟨q,v⟩;rcases qef q with ⟨p,rfl⟩;rw[qey,qfK,qev];exact Bundle.TotalSpace.ext rfl (heq_of_eq (qct p v))
 right_inv qv:=by
  rcases qv with ⟨q',vec⟩;rcases qef q' with ⟨p',rfl⟩;rw[qfK,qgl,qcu,qew]
lemma qcw {p:Amb} (hz : ∑ j:Fin 3,normSq (p.1 j)=1) (ξ : qhM) :
 ContDiffAt ℝ ∞ (fun q:Amb × qhM=>qhQ q.1 q.2) (p,ξ):=by
 have hmr:ContDiffAt ℝ ∞ (fun q:Amb × qhM=>q.1.1) (p,ξ):=
  (contDiff_fst.comp contDiff_fst).contDiffAt
 have hem:ContDiffAt ℝ ∞ (fun q:Amb × qhM=>q.1.2.1) (p,ξ):=
  (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffAt
 have huO:ContDiffAt ℝ ∞ (fun q:Amb × qhM=>q.1.2.2) (p,ξ):=
  (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).contDiffAt
 have hξ1:∀ j:Fin 3,ContDiffAt ℝ ∞ (fun q:Amb × qhM=>q.2.1 j) (p,ξ):=
  fun j=>((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).contDiff.comp (contDiff_fst.comp contDiff_snd)).contDiffAt
 have hξ2:ContDiffAt ℝ ∞ (fun q:Amb × qhM=>q.2.2) (p,ξ):=
  (contDiff_snd.comp contDiff_snd).contDiffAt
 have hF1:SmoothMat3At (fun q:Amb × qhM=>F1 q.1.1) (p,ξ):=fun i j =>
  cD (g:=fun y:Fin 3->ℂ=>F1 y i j) (f:=fun q:Amb × qhM=>q.1.1)
   (p,ξ) ((qdo hz) i j) hmr
 have hF2:SmoothMat3At (fun q:Amb × qhM=>F2 q.1.1) (p,ξ):=fun i j =>
  cD (g:=fun y:Fin 3->ℂ=>F2 y i j) (f:=fun q:Amb × qhM=>q.1.1)
   (p,ξ) ((qdq hz) i j) hmr
 have hgV:∀ {Mfn:Amb × qhM->qiF} {v0 v1 v2:Amb × qhM->ℂ},SmoothMat3At Mfn (p,ξ) →
  ContDiffAt ℝ ∞ v0 (p,ξ)->ContDiffAt ℝ ∞ v1 (p,ξ)->ContDiffAt ℝ ∞ v2 (p,ξ) →
  ∀ i:Fin 3,ContDiffAt ℝ ∞ (fun q=>(Mfn q *ᵥ ![v0 q,v1 q,v2 q]) i) (p,ξ):=by
  intro Mfn v0 v1 v2 hM hv0 hv1 hv2 i;have hE:(fun q=>(Mfn q *ᵥ ![v0 q,v1 q,v2 q]) i) = fun q=>Mfn q i 0*v0 q+Mfn q i 1*v1 q+Mfn q i 2*v2 q:=by ext q;simp[Matrix.mulVec,dotProduct,f3]
  rw[hE];exact (((hM i 0).mul hv0).add ((hM i 1).mul hv1)).add ((hM i 2).mul hv2)
 have hy:=hgV hF1 hem hξ2 (hξ1 2);have hu:=hgV hF2 (hξ1 0) (hξ1 1) ((cJ _).comp (p,ξ) (hy 1))
 have htE:ContDiffAt ℝ ∞ (fun q:Amb × qhM=>qhN q.1.1) (p,ξ):=by
  rw[contDiffAt_pi];intro j
  have he7:∀ l:Fin 3,ContDiffAt ℝ ∞ (fun q:Amb × qhM=>q.1.1 l) (p,ξ):=
   fun l=>((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) l).contDiff.comp (contDiff_fst.comp contDiff_fst)).contDiffAt
  fin_cases j
  {exact he7 2}
  {exact he7 0}
  {exact he7 1}
 have hu4:ContDiffAt ℝ ∞ (fun q:Amb × qhM =>
  (![((F1 q.1.1 *ᵥ ![q.1.2.1,q.2.2,q.2.1 2]) 2),((F2 q.1.1 *ᵥ ![q.2.1 0,q.2.1 1,conj ((F1 q.1.1 *ᵥ ![q.1.2.1,q.2.2,q.2.1 2]) 1)]) 0),((F2 q.1.1 *ᵥ ![q.2.1 0,q.2.1 1,conj ((F1 q.1.1 *ᵥ ![q.1.2.1,q.2.2,q.2.1 2]) 1)]) 1),((F2 q.1.1 *ᵥ ![q.2.1 0,q.2.1 1,conj ((F1 q.1.1 *ᵥ ![q.1.2.1,q.2.2,q.2.1 2]) 1)]) 2)] : Fin 4->ℂ)) (p,ξ):=by
  rw[contDiffAt_pi];intro j;fin_cases j
  {exact hy 2}
  {exact hu 0}
  {exact hu 1}
  {exact hu 2}
 exact (htE.prodMk (((cJ _).comp (p,ξ) (hy 0)).prodMk huO)).prodMk
  (qds.contDiffAt.comp (p,ξ) hu4)
lemma qcx {p':Amb} (hz' : ∑ j:Fin 3,normSq (p'.1 j)=1) (vec:Space 8) :
 ContDiffAt ℝ ∞ (fun q:Amb × Space 8=>qhR q.1 q.2) (p',vec):=by
 have hz : ∑ j:Fin 3,normSq (tau p'.1 j)=1:=by rw[qdU];exact hz'
 have hjz:ContDiffAt ℝ ∞ (fun q:Amb × Space 8=>tau q.1.1) (p',vec):=by
  rw[contDiffAt_pi];intro j
  have he7:∀ l:Fin 3,ContDiffAt ℝ ∞ (fun q:Amb × Space 8=>q.1.1 l) (p',vec):=
   fun l=>((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) l).contDiff.comp (contDiff_fst.comp contDiff_fst)).contDiffAt
  fin_cases j
  {exact he7 1}
  {exact he7 2}
  {exact he7 0}
 have hwE:ContDiffAt ℝ ∞ (fun q:Amb × Space 8=>q.1.2.1) (p',vec):=
  (contDiff_fst.comp (contDiff_snd.comp contDiff_fst)).contDiffAt
 have hqG:ContDiffAt ℝ ∞ (fun q:Amb × Space 8=>q.1.2.2) (p',vec):=
  (contDiff_snd.comp (contDiff_snd.comp contDiff_fst)).contDiffAt
 have hu4:∀ j:Fin 4,ContDiffAt ℝ ∞ (fun q:Amb × Space 8=>qhP q.2 j) (p',vec):=
  fun j=>((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℂ) j).contDiff.comp (qdt.comp contDiff_snd)).contDiffAt
 have hrA:SmoothMat3At (fun q:Amb × Space 8=>(F1 (tau q.1.1))ᴴ) (p',vec):=
  SmoothMat3At.conjTranspose (fun i j =>
   cD (g:=fun y:Fin 3->ℂ=>F1 y i j) (f:=fun q:Amb × Space 8=>tau q.1.1)
    (p',vec) ((qdo hz) i j) hjz)
 have hoE:SmoothMat3At (fun q:Amb × Space 8=>(F2 (tau q.1.1))ᴴ) (p',vec):=
  SmoothMat3At.conjTranspose (fun i j =>
   cD (g:=fun y:Fin 3->ℂ=>F2 y i j) (f:=fun q:Amb × Space 8=>tau q.1.1)
    (p',vec) ((qdq hz) i j) hjz)
 have hgV:∀ {Mfn:Amb × Space 8->qiF} {v0 v1 v2:Amb × Space 8->ℂ},SmoothMat3At Mfn (p',vec) →
  ContDiffAt ℝ ∞ v0 (p',vec)->ContDiffAt ℝ ∞ v1 (p',vec)->ContDiffAt ℝ ∞ v2 (p',vec) →
  ∀ i:Fin 3,ContDiffAt ℝ ∞ (fun q=>(Mfn q *ᵥ ![v0 q,v1 q,v2 q]) i) (p',vec):=by
  intro Mfn v0 v1 v2 hM hv0 hv1 hv2 i;have hE:(fun q=>(Mfn q *ᵥ ![v0 q,v1 q,v2 q]) i) = fun q=>Mfn q i 0*v0 q+Mfn q i 1*v1 q+Mfn q i 2*v2 q:=by ext q;simp[Matrix.mulVec,dotProduct,f3]
  rw[hE];exact (((hM i 0).mul hv0).add ((hM i 1).mul hv1)).add ((hM i 2).mul hv2)
 have hx:=hgV hoE (hu4 1) (hu4 2) (hu4 3)
 have hw:=hgV hrA
  ((cJ _).comp (p',vec) hwE)
  ((cJ _).comp (p',vec) (hx 2))
  (hu4 0)
 have hξ1:ContDiffAt ℝ ∞ (fun q:Amb × Space 8 =>
  (![((F2 (tau q.1.1))ᴴ *ᵥ ![qhP q.2 1,qhP q.2 2,qhP q.2 3]) 0,((F2 (tau q.1.1))ᴴ *ᵥ ![qhP q.2 1,qhP q.2 2,qhP q.2 3]) 1,((F1 (tau q.1.1))ᴴ *ᵥ ![conj q.1.2.1,conj (((F2 (tau q.1.1))ᴴ *ᵥ ![qhP q.2 1,qhP q.2 2,qhP q.2 3]) 2),qhP q.2 0]) 2]:Fin 3->ℂ)) (p',vec):=by
  rw[contDiffAt_pi];intro j;fin_cases j
  {exact hx 0}
  {exact hx 1}
  {exact hw 2}
 exact (hjz.prodMk ((hw 0).prodMk hqG)).prodMk (hξ1.prodMk (hw 1))
lemma qb0 (tv:TangentBundle (Model 8) M) {xu:Space 8 × Space 8}
 (hxu:xu.1∈qg5) :
 let idx:=qe1 tv.proj;let q:=qM (qgB idx.1 idx.2 xu.1)
 (chartAt (ModelProd (Space 8) (Space 8)) tv).symm xu = ⟨q,fderiv ℝ ((chartAt (Space 8) q) ∘ (qhF idx.1 idx.2).symm) xu.1 xu.2⟩:=by
 dsimp only;set idx:=qe1 tv.proj;set q:=qM (qgB idx.1 idx.2 xu.1);have hch:=gA (fun e:OpenPartialHomeomorph (TangentBundle (Model 8) M) (ModelProd (Space 8) (Space 8))=>e.symm xu) (TangentBundle.chartAt tv);rw[hch]
 have hfP:=(tangentBundleCore (Model 8) M).toFiberBundleCore.localTriv_symm_apply
  (i:=achart (Space 8) tv.proj) (p:=(q,xu.2))
 change ((tangentBundleCore (Model 8) M).toFiberBundleCore.localTriv (achart (Space 8) tv.proj)).toOpenPartialHomeomorph.symm (q,xu.2)=_;rw[hfP]
 refine Bundle.TotalSpace.ext rfl ?_
 have hcc:(tangentBundleCore (Model 8) M).coordChange (achart (Space 8) tv.proj)
  (achart (Space 8) q) q xu.2 =
  fderiv ℝ ((chartAt (Space 8) q) ∘ (qhF idx.1 idx.2).symm) xu.1 xu.2:=by
  rw[tangentBundleCore_coordChange_achart]
  have h1:(extChartAt (Model 8) tv.proj) q=xu.1:=by
   change qfA idx.1 idx.2 q=xu.1;exact (qhF idx.1 idx.2).right_inv hxu
  rw[h1];simp only[extChartAt,Model,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,Set.range_id,fderivWithin_univ,Function.comp_id,Function.id_comp];rfl
 exact heq_of_eq hcc
lemma qcY (tv0 tv:TangentBundle (Model 8) M) :
 let idx:=qe1 tv0.proj
 (chartAt (ModelProd (Space 8) (Space 8)) tv0 tv:Space 8 × Space 8) = (qhF idx.1 idx.2 tv.proj,fderiv ℝ ((qhF idx.1 idx.2) ∘ (chartAt (Space 8) tv.proj).symm) (chartAt (Space 8) tv.proj tv.proj) tv.snd):=by
 dsimp only;set idx:=qe1 tv0.proj;have hch:=gA (fun e:OpenPartialHomeomorph (TangentBundle (Model 8) M) (ModelProd (Space 8) (Space 8))=>(e tv:Space 8 × Space 8)) (TangentBundle.chartAt tv0);rw[hch]
 have hfP:=(tangentBundleCore (Model 8) M).toFiberBundleCore.localTriv_apply
  (i:=achart (Space 8) tv0.proj) (p:=tv)
 change ((qhF idx.1 idx.2) (((tangentBundleCore (Model 8) M).toFiberBundleCore.localTriv (achart (Space 8) tv0.proj)) tv).1,(((tangentBundleCore (Model 8) M).toFiberBundleCore.localTriv (achart (Space 8) tv0.proj)) tv).2)=_;rw[hfP]
 refine pE rfl ?_
 change (tangentBundleCore (Model 8) M).coordChange (achart (Space 8) tv.proj)
  (achart (Space 8) tv0.proj) tv.proj tv.snd=_
 rw[tangentBundleCore_coordChange_achart];simp only[extChartAt,Model,modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,Set.range_id,fderivWithin_univ,Function.comp_id,Function.id_comp];rfl
lemma q4 :
 ContDiffOn ℝ ∞ (fun q:(Fin 3->ℂ) × Amb=>qgg q.1 q.2) univ:=by
 have hz:∀ j:Fin 3,ContDiff ℝ ∞ (fun q:(Fin 3->ℂ) × Amb=>q.1 j):=
  fun j=>(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).contDiff.comp contDiff_fst
 have hw:∀ j:Fin 3,ContDiff ℝ ∞ (fun q:(Fin 3->ℂ) × Amb=>q.2.1 j):=
  fun j=>(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).contDiff.comp
   (contDiff_fst.comp contDiff_snd)
 have hdv:ContDiff ℝ ∞ (fun q:(Fin 3->ℂ) × Amb=>q.2.2.1):=
  contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
 have hdt:ContDiff ℝ ∞ (fun q:(Fin 3->ℂ) × Amb=>q.2.2.2):=
  contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
 have h1:ContDiff ℝ ∞ (fun q:(Fin 3->ℂ) × Amb=>fun j=>q.2.1 j+(q.2.2.2:ℂ)*q.1 j):=by
  rw[dP];intro j;exact (hw j).add ((oR.comp hdt).mul (hz j))
 exact (h1.prodMk hdv).contDiffOn
lemma qS :
 ContDiffOn ℝ ∞ (fun q:(Fin 3->ℂ) × qhM=>qfJ q.1 q.2) univ:=by
 have hz:∀ j:Fin 3,ContDiff ℝ ∞ (fun q:(Fin 3->ℂ) × qhM=>q.1 j):=
  fun j=>(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).contDiff.comp contDiff_fst
 have hξ1:∀ j:Fin 3,ContDiff ℝ ∞ (fun q:(Fin 3->ℂ) × qhM=>q.2.1 j):=
  fun j=>(ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).contDiff.comp
   (contDiff_fst.comp contDiff_snd)
 have hξ2:ContDiff ℝ ∞ (fun q:(Fin 3->ℂ) × qhM=>q.2.2):=
  contDiff_snd.comp contDiff_snd
 have hdt:ContDiff ℝ ∞ (fun q:(Fin 3->ℂ) × qhM=>qhp q.1 q.2.1):=by
  unfold qhp
  refine dSum fun j _=>?_
  exact ((rM.comp (hz j)).mul (rM.comp (hξ1 j))).add
   ((iM.comp (hz j)).mul (iM.comp (hξ1 j)))
 have h1:ContDiff ℝ ∞ (fun q:(Fin 3->ℂ) × qhM =>
  fun j=>q.2.1 j-(qhp q.1 q.2.1:ℂ)*q.1 j):=by
  rw[dP];intro j;exact (hξ1 j).sub ((oR.comp hdt).mul (hz j))
 exact (h1.prodMk (hξ2.prodMk hdt)).contDiffOn
def qgJ (k:Fin 3) (b:Bool) (xu:Space 8 × Space 8):Amb × Space 8:=
 qhQ (qhl k b xu.1) (qgg (qhD k b xu.1) (qha k b xu.1 xu.2))
lemma qbh (k:Fin 3) (b:Bool) {x0:Space 8 × Space 8} (hx0:x0.1∈qg5) :
 ContDiffAt ℝ ∞ (qgJ k b) x0:=by
 have hL:ContDiffAt ℝ ∞ (fun xu:Space 8 × Space 8=>qhl k b xu.1) x0:=
  ((qbU k b).contDiffAt (qdl.mem_nhds hx0)).comp x0
   contDiff_fst.contDiffAt
 have hdL:ContDiffAt ℝ ∞ (fun xu:Space 8 × Space 8=>qha k b xu.1 xu.2) x0:=
  (qr k b).contDiffAt
   ((qdl.prod isOpen_univ).mem_nhds ⟨hx0,mem_univ _⟩)
 have hRJ:ContDiffAt ℝ ∞ (fun xu:Space 8 × Space 8 =>
  qgg (qhD k b xu.1) (qha k b xu.1 xu.2)) x0:=
  (q4.contDiffAt Filter.univ_mem).comp x0
   ((contDiff_fst.contDiffAt.comp x0 hL).prodMk hdL)
 exact (qcw (qcm k b hx0) _).comp x0 (hL.prodMk hRJ)
def qgK (k:Fin 3) (b:Bool) (xv:Space 8 × Space 8):Amb × qhM:=
 qhR (qhl k b xv.1) xv.2
lemma qbi (k:Fin 3) (b:Bool) {x0:Space 8 × Space 8} (hx0:x0.1∈qg5) :
 ContDiffAt ℝ ∞ (qgK k b) x0:=by
 have hL:ContDiffAt ℝ ∞ (fun xv:Space 8 × Space 8=>qhl k b xv.1) x0:=
  ((qbU k b).contDiffAt (qdl.mem_nhds hx0)).comp x0
   contDiff_fst.contDiffAt
 exact (qcx (qcm k b hx0) x0.2).comp x0
  (hL.prodMk contDiff_snd.contDiffAt)
def qfL (idx hI:Fin 3 × Bool) (m:ℕ) (xu:Space 8 × Space 8):Space 8 × Space 8:=
 (qg6 hI.1 hI.2 (qgG m (qgJ idx.1 idx.2 xu).1),(qgJ idx.1 idx.2 xu).2)
lemma qT (idx hI:Fin 3 × Bool) (m:ℕ) {x0:Space 8 × Space 8}
 (hx0:x0.1∈qg5)
 (hre:0 < (qg3 hI.2 (qif m (qgJ idx.1 idx.2 x0).1.1 hI.1)).re) :
 ContDiffAt ℝ ∞ (qfL idx hI m) x0:=by
 have hgx:=qbh idx.1 idx.2 hx0
 have hsj:ContDiffAt ℝ ∞ (fun xu:Space 8 × Space 8 =>
  qgG m (qgJ idx.1 idx.2 xu).1) x0:=
  (qgG m).contDiff.contDiffAt.comp x0 (contDiff_fst.contDiffAt.comp x0 hgx)
 have hfs:IsOpen { r:Amb | 0 < (qg3 hI.2 (r.1 hI.1)).re }:=
  isOpen_lt cK (Complex.continuous_re.comp (((cP hI.1).comp cF).mul cK))
 have hbD:qgG m (qgJ idx.1 idx.2 x0).1 ∈
  { r:Amb | 0 < (qg3 hI.2 (r.1 hI.1)).re }:=hre
 have h1:ContDiffAt ℝ ∞ (fun xu:Space 8 × Space 8 =>
  qg6 hI.1 hI.2 (qgG m (qgJ idx.1 idx.2 xu).1)) x0:=
  cD (g:=qg6 hI.1 hI.2)
   (f:=fun xu:Space 8 × Space 8=>qgG m (qgJ idx.1 idx.2 xu).1) x0
   ((qbw hI.1 hI.2).contDiffAt (hfs.mem_nhds hbD)) hsj
 have h2:ContDiffAt ℝ ∞ (fun xu:Space 8 × Space 8=>(qgJ idx.1 idx.2 xu).2) x0:=
  contDiff_snd.contDiffAt.comp x0 hgx
 exact h1.prodMk h2
def qfM (idx hI:Fin 3 × Bool) (m:ℕ) (xv:Space 8 × Space 8):Space 8 × Space 8:=
 let pS:=qgG m (qgK idx.1 idx.2 xv).1;let ξS:=qg9 m (qgK idx.1 idx.2 xv).2
 (qg6 hI.1 hI.2 pS,qgH hI.1 hI.2 pS (qfJ pS.1 ξS))
lemma qU (idx hI:Fin 3 × Bool) (m:ℕ) {x0:Space 8 × Space 8}
 (hx0:x0.1∈qg5)
 (hre:0 < (qg3 hI.2 (qif m (qgK idx.1 idx.2 x0).1.1 hI.1)).re) :
 ContDiffAt ℝ ∞ (qfM idx hI m) x0:=by
 have hgx:=qbi idx.1 idx.2 hx0
 have hpS:ContDiffAt ℝ ∞ (fun xv:Space 8 × Space 8 =>
  qgG m (qgK idx.1 idx.2 xv).1) x0:=
  (qgG m).contDiff.contDiffAt.comp x0 (contDiff_fst.contDiffAt.comp x0 hgx)
 have hqs:ContDiff ℝ ∞ (qg9 m):=by
  have h1:ContDiff ℝ ∞ (qif m):=by
   rw[dP];intro j;exact dK.mul (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).contDiff
  exact (h1.comp contDiff_fst).prodMk (dK.mul contDiff_snd)
 have hξS:ContDiffAt ℝ ∞ (fun xv:Space 8 × Space 8 =>
  qg9 m (qgK idx.1 idx.2 xv).2) x0:=
  hqs.contDiffAt.comp x0 (contDiff_snd.contDiffAt.comp x0 hgx)
 have hRS:ContDiffAt ℝ ∞ (fun xv:Space 8 × Space 8 =>
  qfJ (qgG m (qgK idx.1 idx.2 xv).1).1
   (qg9 m (qgK idx.1 idx.2 xv).2)) x0:=
  (qS.contDiffAt Filter.univ_mem).comp x0
   ((contDiff_fst.contDiffAt.comp x0 hpS).prodMk hξS)
 have hfs:IsOpen { r:Amb | 0 < (qg3 hI.2 (r.1 hI.1)).re }:=
  isOpen_lt cK (Complex.continuous_re.comp (((cP hI.1).comp cF).mul cK))
 have hbD:qgG m (qgK idx.1 idx.2 x0).1 ∈
  { r:Amb | 0 < (qg3 hI.2 (r.1 hI.1)).re }:=hre
 have hiy:(qgG m (qgK idx.1 idx.2 x0).1,qfJ (qgG m (qgK idx.1 idx.2 x0).1).1 (qg9 m (qgK idx.1 idx.2 x0).2)) ∈
  { r:Amb | 0 < (qg3 hI.2 (r.1 hI.1)).re } ×ˢ (univ:Set Amb):=
  ⟨hre,mem_univ _⟩
 have h1:ContDiffAt ℝ ∞ (fun xv:Space 8 × Space 8 =>
  qg6 hI.1 hI.2 (qgG m (qgK idx.1 idx.2 xv).1)) x0:=
  cD (g:=qg6 hI.1 hI.2)
   (f:=fun xv:Space 8 × Space 8=>qgG m (qgK idx.1 idx.2 xv).1) x0
   ((qbw hI.1 hI.2).contDiffAt (hfs.mem_nhds hbD)) hpS
 have h2:ContDiffAt ℝ ∞ (fun xv:Space 8 × Space 8 =>
  qgH hI.1 hI.2 (qgG m (qgK idx.1 idx.2 xv).1)
   (qfJ (qgG m (qgK idx.1 idx.2 xv).1).1 (qg9 m (qgK idx.1 idx.2 xv).2))) x0:=
  cD (g:=fun pw:Amb × Amb=>qgH hI.1 hI.2 pw.1 pw.2)
   (f:=fun xv:Space 8 × Space 8 =>
    (qgG m (qgK idx.1 idx.2 xv).1,qfJ (qgG m (qgK idx.1 idx.2 xv).1).1 (qg9 m (qgK idx.1 idx.2 xv).2))) x0
   ((ql hI.1 hI.2).contDiffAt ((hfs.prod isOpen_univ).mem_nhds hiy)) (hpS.prodMk hRS)
 exact h1.prodMk h2
lemma qcZ (k:Fin 3) (b:Bool) {xu:Space 8 × Space 8} (hxu:xu.1∈qg5) :
 ∑ j:Fin 3,normSq ((qgJ k b xu).1.1 j)=1:=by
 dsimp only[qgJ,qhQ];rw[qcv];exact qcm k b hxu
lemma qc0 (k:Fin 3) (b:Bool) {xv:Space 8 × Space 8} (hxv:xv.1∈qg5) :
 ∑ j:Fin 3,normSq ((qgK k b xv).1.1 j)=1:=by
 dsimp only[qgK,qhR];rw[qdU];exact qcm k b hxv
lemma qez (tv:TangentBundle (Model 8) M) {xu:Space 8 × Space 8}
 (hxu:xu.1∈qg5) :
 let idx:=qe1 tv.proj
 qhs ((chartAt (ModelProd (Space 8) (Space 8)) tv).symm xu) = (qM (⟨(qgJ idx.1 idx.2 xu).1.1,qcZ idx.1 idx.2 hxu⟩,(qgJ idx.1 idx.2 xu).1.2.1,(qgJ idx.1 idx.2 xu).1.2.2),(qgJ idx.1 idx.2 xu).2):=by
 dsimp only;set idx:=qe1 tv.proj;rw[qb0 tv hxu,qgl,qI hxu];have hY:=qei idx.1 idx.2 hxu
 have hk6:((qgB idx.1 idx.2 xu.1).1.1,(qgB idx.1 idx.2 xu.1).2.1,(qgB idx.1 idx.2 xu.1).2.2)=qhl idx.1 idx.2 xu.1:=
  pE hY (pE rfl rfl)
 have hhG:qhQ ((qgB idx.1 idx.2 xu.1).1.1,(qgB idx.1 idx.2 xu.1).2.1,(qgB idx.1 idx.2 xu.1).2.2)
  (qgg (qhD idx.1 idx.2 xu.1) (qha idx.1 idx.2 xu.1 xu.2)) =
  qgJ idx.1 idx.2 xu:=by
  rw[hk6];rfl
 refine pE (gA qM ?_) ?_
 {refine pE (Subtype.ext ?_) (pE ?_ ?_)
  {exact gA (fun r:Amb × Space 8=>r.1.1) hhG}
  {exact gA (fun r:Amb × Space 8=>r.1.2.1) hhG}
  {exact gA (fun r:Amb × Space 8=>r.1.2.2) hhG}}
 {exact gA (fun r:Amb × Space 8=>r.2) hhG}
lemma qdV (qv:M × Space 8) {xv:Space 8 × Space 8} (hxv:xv.1∈qg5) :
 let idx:=qe1 qv.1;let hb9:qhC:=(⟨(qgK idx.1 idx.2 xv).1.1,qc0 idx.1 idx.2 hxv⟩,(qgK idx.1 idx.2 xv).1.2.1,(qgK idx.1 idx.2 xv).1.2.2)
 qhb ((chartAt (ModelProd (Space 8) (Space 8)) qv).symm xv) = ⟨qM hb9,qhr hb9 (qgK idx.1 idx.2 xv).2⟩:=by
 dsimp only;set idx:=qe1 qv.1;change qhb (qM (qgB idx.1 idx.2 xv.1),xv.2)=_;rw[qfK];have hY:=qei idx.1 idx.2 hxv
 have hk6:((qgB idx.1 idx.2 xv.1).1.1,(qgB idx.1 idx.2 xv.1).2.1,(qgB idx.1 idx.2 xv.1).2.2)=qhl idx.1 idx.2 xv.1:=
  pE hY (pE rfl rfl)
 have hhq:qhR ((qgB idx.1 idx.2 xv.1).1.1,(qgB idx.1 idx.2 xv.1).2.1,(qgB idx.1 idx.2 xv.1).2.2) xv.2=qgK idx.1 idx.2 xv:=by rw[hk6];rfl
 have hrz:(qhT (qgB idx.1 idx.2 xv.1) xv.2).1 = (⟨(qgK idx.1 idx.2 xv).1.1,qc0 idx.1 idx.2 hxv⟩,(qgK idx.1 idx.2 xv).1.2.1,(qgK idx.1 idx.2 xv).1.2.2):=by
  refine pE (Subtype.ext ?_) (pE ?_ ?_)
  {exact gA (fun r:Amb × qhM=>r.1.1) hhq}
  {exact gA (fun r:Amb × qhM=>r.1.2.1) hhq}
  {exact gA (fun r:Amb × qhM=>r.1.2.2) hhq}
 have hξ_eq:(qhT (qgB idx.1 idx.2 xv.1) xv.2).2=(qgK idx.1 idx.2 xv).2:=
  gA (fun r:Amb × qhM=>r.2) hhq
 rw[hrz,hξ_eq]
lemma qcy :
 ContMDiff (Model 8).tangent ((Model 8).prod (Model 8)) ∞ qhs:=by
 intro tv;rw[contMDiffAt_iff];set idx:=qe1 tv.proj;set x0:Space 8 × Space 8:=chartAt (ModelProd (Space 8) (Space 8)) tv tv;have hcD:x0.1∈qg5:=(qhF idx.1 idx.2).map_source (qej tv.proj);have hfH:ContDiffAt ℝ ∞ (qgJ idx.1 idx.2) x0:=qbh idx.1 idx.2 hcD;set hcr:=qhs tv;set hI:=qe1 hcr.1
 have hfT:(chartAt (ModelProd (Space 8) (Space 8)) tv).symm x0=tv:=
  (chartAt (ModelProd (Space 8) (Space 8)) tv).left_inv
   (mem_chart_source (ModelProd (Space 8) (Space 8)) tv)
 have hhM:qM (⟨(qgJ idx.1 idx.2 x0).1.1,qcZ idx.1 idx.2 hcD⟩,(qgJ idx.1 idx.2 x0).1.2.1,(qgJ idx.1 idx.2 x0).1.2.2)=hcr.1:=by
  have:=gA Prod.fst (qez tv hcD)
  rw[hfT] at this;exact this.symm
 rcases qej hcr.1 with ⟨pOut,hlD,hip⟩
 have hcC:qM (⟨(qgJ idx.1 idx.2 x0).1.1,qcZ idx.1 idx.2 hcD⟩,(qgJ idx.1 idx.2 x0).1.2.1,(qgJ idx.1 idx.2 x0).1.2.2)=qM pOut:=
  hhM.trans hip.symm
 rw[qgz] at hcC;rcases hcC with ⟨m,hm⟩
 have hdJ:qg4 hI.1 hI.2 (qif m.val (qgJ idx.1 idx.2 x0).1.1):=by
  have:qif m.val (qgJ idx.1 idx.2 x0).1.1=pOut.1.1:=by
   have:=gA (fun r:qhC=>r.1.1) hm
   simpa[qih,qig] using this
  rw[this];exact hlD
 have hf9:IsOpen { r:Amb × Space 8 | qg4 hI.1 hI.2 (qif m.val r.1.1) }:=
  qcP.preimage
   (show Continuous (fun r:Amb × Space 8=>qg3 hI.2 (qif m.val r.1.1 hI.1)) from (((cP hI.1).comp ((qcM m.val).comp (cF.comp cF))).mul cK))
 have hfK:∀ᶠ xu:Space 8 × Space 8 in 𝓝 x0,xu.1∈qg5/\qg4 hI.1 hI.2 (qif m.val (qgJ idx.1 idx.2 xu).1.1):=
  Filter.Eventually.and
   ((qdl.preimage cF).mem_nhds hcD)
   (hfH.continuousAt.eventually (hf9.mem_nhds hdJ))
 have hgf:ContDiffAt ℝ ∞ (qfL idx hI m.val) x0:=
  qT idx hI m.val hcD hdJ.1
 have hfO:(fun xu:Space 8 × Space 8 =>
  (chartAt (ModelProd (Space 8) (Space 8)) hcr (qhs ((chartAt (ModelProd (Space 8) (Space 8)) tv).symm xu)):Space 8 × Space 8)) =ᶠ[𝓝 x0]
  qfL idx hI m.val:=by
  filter_upwards [hfK] with xu hxu;rw[qez tv hxu.1];set hel:qhC:=(⟨(qgJ idx.1 idx.2 xu).1.1,qcZ idx.1 idx.2 hxu.1⟩,(qgJ idx.1 idx.2 xu).1.2.1,(qgJ idx.1 idx.2 xu).1.2.2);change (qfA hI.1 hI.2 (qM hel),(qgJ idx.1 idx.2 xu).2) = (qg6 hI.1 hI.2 (qgG m.val (qgJ idx.1 idx.2 xu).1),(qgJ idx.1 idx.2 xu).2);rw[<- qg2 m.val hel,qdL hxu.2];rfl
 have hcf:ContinuousAt qhs tv:=by
  let hcx:TangentBundle (Model 8) M->Space 8 × Space 8:=
   fun y=>chartAt (ModelProd (Space 8) (Space 8)) tv y
  have hgw:ContinuousAt hcx tv:=
   (chartAt (ModelProd (Space 8) (Space 8)) tv).continuousAt (mem_chart_source _ tv)
  have hjU:ContinuousAt (fun z:Space 8 × Space 8 =>
   (chartAt (ModelProd (Space 8) (Space 8)) hcr).symm z) (qfL idx hI m.val x0):=by
   have hhW:qfL idx hI m.val x0 ∈ (chartAt (ModelProd (Space 8) (Space 8)) hcr).target:=by
    have h1:qfL idx hI m.val x0 = chartAt (ModelProd (Space 8) (Space 8)) hcr hcr:=by
     have heQ:=hfO.self_of_nhds;dsimp only at heQ;rw[hfT] at heQ;exact heQ.symm
    rw[h1];exact (chartAt (ModelProd (Space 8) (Space 8)) hcr).map_source (mem_chart_source _ hcr)
   exact (chartAt (ModelProd (Space 8) (Space 8)) hcr).symm.continuousAt hhW
  have hbh:ContinuousAt (fun y =>
   (chartAt (ModelProd (Space 8) (Space 8)) hcr).symm
    (qfL idx hI m.val (hcx y))) tv:=
   ContinuousAt.comp (g:=fun z:Space 8 × Space 8 =>
    (chartAt (ModelProd (Space 8) (Space 8)) hcr).symm z)
    (f:=fun y=>qfL idx hI m.val (hcx y)) hjU
    (ContinuousAt.comp (g:=qfL idx hI m.val) (f:=hcx) hgf.continuousAt hgw)
  refine hbh.congr ?_
  have huq:∀ᶠ y in 𝓝 tv,y∈(chartAt (ModelProd (Space 8) (Space 8)) tv).source ∧ (hcx y).1∈qg5 ∧ qg4 hI.1 hI.2 (qif m.val (qgJ idx.1 idx.2 (hcx y)).1.1):=
   Filter.Eventually.and
    ((chartAt (ModelProd (Space 8) (Space 8)) tv).open_source.mem_nhds (mem_chart_source _ tv))
    (hgw.eventually hfK)
  filter_upwards [huq] with y hy;set xu:Space 8 × Space 8:=hcx y
  have hys:(chartAt (ModelProd (Space 8) (Space 8)) tv).symm xu=y:=
   (chartAt (ModelProd (Space 8) (Space 8)) tv).left_inv hy.1
  have hiB:=qez tv hy.2.1;rw[hys] at hiB;set hel:qhC:=(⟨(qgJ idx.1 idx.2 xu).1.1,qcZ idx.1 idx.2 hy.2.1⟩,(qgJ idx.1 idx.2 xu).1.2.1,(qgJ idx.1 idx.2 xu).1.2.2)
  have hqL:qhs y∈(chartAt (ModelProd (Space 8) (Space 8)) hcr).source:=by
   rw[hiB]
   refine ⟨?_,mem_univ _⟩
   show qM hel∈qg7 hI.1 hI.2
   rw[<- qg2 m.val hel];exact ⟨qih m.val hel,hy.2.2,rfl⟩
  have hog:(chartAt (ModelProd (Space 8) (Space 8)) hcr (qhs y):Space 8 × Space 8) = qfL idx hI m.val xu:=by
   rw[hiB];change (qfA hI.1 hI.2 (qM hel),(qgJ idx.1 idx.2 xu).2) = (qg6 hI.1 hI.2 (qgG m.val (qgJ idx.1 idx.2 xu).1),(qgJ idx.1 idx.2 xu).2);rw[<- qg2 m.val hel,qdL hy.2.2];rfl
  rw[<- hog];exact (chartAt (ModelProd (Space 8) (Space 8)) hcr).left_inv hqL
 refine ⟨hcf,?_⟩
 have hiP:ContDiffAt ℝ ∞
  (writtenInExtChartAt (Model 8).tangent ((Model 8).prod (Model 8)) tv qhs) x0:=
  hgf.congr_of_eventuallyEq hfO
 exact hiP.contDiffWithinAt
lemma qb1 :
 ContMDiff ((Model 8).prod (Model 8)) (Model 8).tangent ∞ qhb:=by
 intro qv;rw[contMDiffAt_iff];set idx:=qe1 qv.1;set x0:Space 8 × Space 8:=chartAt (ModelProd (Space 8) (Space 8)) qv qv;have hcD:x0.1∈qg5:=(qhF idx.1 idx.2).map_source (qej qv.1);have hfH:ContDiffAt ℝ ∞ (qgK idx.1 idx.2) x0:=qbi idx.1 idx.2 hcD;set hbK:=qhb qv;set hI:=qe1 hbK.proj
 have hfT:(chartAt (ModelProd (Space 8) (Space 8)) qv).symm x0=qv:=
  (chartAt (ModelProd (Space 8) (Space 8)) qv).left_inv
   (mem_chart_source (ModelProd (Space 8) (Space 8)) qv)
 have hhM:qM (⟨(qgK idx.1 idx.2 x0).1.1,qc0 idx.1 idx.2 hcD⟩,(qgK idx.1 idx.2 x0).1.2.1,(qgK idx.1 idx.2 x0).1.2.2)=hbK.proj:=by
  have:=gA Bundle.TotalSpace.proj (qdV qv hcD)
  rw[hfT] at this;exact this.symm
 rcases qej hbK.proj with ⟨pOut,hlD,hip⟩
 have hcC:qM (⟨(qgK idx.1 idx.2 x0).1.1,qc0 idx.1 idx.2 hcD⟩,(qgK idx.1 idx.2 x0).1.2.1,(qgK idx.1 idx.2 x0).1.2.2)=qM pOut:=
  hhM.trans hip.symm
 rw[qgz] at hcC;rcases hcC with ⟨m,hm⟩
 have hdJ:qg4 hI.1 hI.2 (qif m.val (qgK idx.1 idx.2 x0).1.1):=by
  have:qif m.val (qgK idx.1 idx.2 x0).1.1=pOut.1.1:=by
   have:=gA (fun r:qhC=>r.1.1) hm
   simpa[qih,qig] using this
  rw[this];exact hlD
 have hf9:IsOpen { r:Amb × qhM | qg4 hI.1 hI.2 (qif m.val r.1.1) }:=
  qcP.preimage
   (show Continuous (fun r:Amb × qhM=>qg3 hI.2 (qif m.val r.1.1 hI.1)) from (((cP hI.1).comp ((qcM m.val).comp (cF.comp cF))).mul cK))
 have hfK:∀ᶠ xv:Space 8 × Space 8 in 𝓝 x0,xv.1∈qg5/\qg4 hI.1 hI.2 (qif m.val (qgK idx.1 idx.2 xv).1.1):=
  Filter.Eventually.and
   ((qdl.preimage cF).mem_nhds hcD)
   (hfH.continuousAt.eventually (hf9.mem_nhds hdJ))
 have hgf:ContDiffAt ℝ ∞ (qfM idx hI m.val) x0:=
  qU idx hI m.val hcD hdJ.1
 have hmN:∀ xv:Space 8 × Space 8,xv.1∈qg5->qg4 hI.1 hI.2 (qif m.val (qgK idx.1 idx.2 xv).1.1) →
  qhb ((chartAt (ModelProd (Space 8) (Space 8)) qv).symm xv) ∈ (chartAt (ModelProd (Space 8) (Space 8)) hbK).source ∧
  (chartAt (ModelProd (Space 8) (Space 8)) hbK (qhb ((chartAt (ModelProd (Space 8) (Space 8)) qv).symm xv)):Space 8 × Space 8) = qfM idx hI m.val xv:=by
  intro xv hxv hed;rw[qdV qv hxv];set hb9:qhC:=(⟨(qgK idx.1 idx.2 xv).1.1,qc0 idx.1 idx.2 hxv⟩,(qgK idx.1 idx.2 xv).1.2.1,(qgK idx.1 idx.2 xv).1.2.2);set pS:qhC:=qih m.val hb9;have hkM:qg4 hI.1 hI.2 pS.1.1:=hed;have hjN:qM hb9=qM pS:=(qg2 m.val hb9).symm;have hlN:qM hb9∈(chartAt (Space 8) hbK.proj).source:=by rw[hjN];exact ⟨pS,hkM,rfl⟩
  have huM:(⟨qM hb9,qhr hb9 (qgK idx.1 idx.2 xv).2⟩:TangentBundle (Model 8) M) ∈ (chartAt (ModelProd (Space 8) (Space 8)) hbK).source:=by
   rw[TangentBundle.chartAt hbK]
   change (⟨qM hb9,qhr hb9 (qgK idx.1 idx.2 xv).2⟩:TangentBundle (Model 8) M) ∈ ((tangentBundleCore (Model 8) M).toFiberBundleCore.localTriv (achart (Space 8) hbK.proj)).source ∩ ((tangentBundleCore (Model 8) M).toFiberBundleCore.localTriv (achart (Space 8) hbK.proj)) ⁻¹'
     ((chartAt (Space 8) hbK.proj).source ×ˢ univ)
   refine ⟨hlN,?_,mem_univ _⟩
   have hfP:=(tangentBundleCore (Model 8) M).toFiberBundleCore.localTriv_apply
    (i:=achart (Space 8) hbK.proj)
    (p:=(⟨qM hb9,qhr hb9 (qgK idx.1 idx.2 xv).2⟩:TangentBundle (Model 8) M))
   rw[hfP];exact hlN
  refine ⟨huM,?_⟩
  rw[qcY hbK _]
  have hiY:qhF hI.1 hI.2 (qM hb9) = qg6 hI.1 hI.2 (qgG m.val (qgK idx.1 idx.2 xv).1):=by
   rw[hjN];change qfA hI.1 hI.2 (qM pS)=_;rw[qdL hkM];rfl
  have hxa:fderiv ℝ (qhF hI.1 hI.2 ∘ (chartAt (Space 8) (qM hb9)).symm)
   (chartAt (Space 8) (qM hb9) (qM hb9)) (qhr hb9 (qgK idx.1 idx.2 xv).2) =
   qgH hI.1 hI.2 (qgG m.val (qgK idx.1 idx.2 xv).1)
    (qfJ (qgG m.val (qgK idx.1 idx.2 xv).1).1 (qg9 m.val (qgK idx.1 idx.2 xv).2)):=by
   have h1:=qcX hkM (qg9 m.val (qgK idx.1 idx.2 xv).2);rw[qep] at h1;simpa[pS,hjN,qih,qig,qgG] using h1
  exact pE hiY hxa
 have hfO:(fun xv:Space 8 × Space 8 =>
  (chartAt (ModelProd (Space 8) (Space 8)) hbK (qhb ((chartAt (ModelProd (Space 8) (Space 8)) qv).symm xv)):Space 8 × Space 8)) =ᶠ[𝓝 x0]
  qfM idx hI m.val:=
  hfK.mono fun xv hxv=>(hmN xv hxv.1 hxv.2).2
 have hcf:ContinuousAt qhb qv:=by
  let hcx:M × Space 8->Space 8 × Space 8:=
   fun y=>chartAt (ModelProd (Space 8) (Space 8)) qv y
  have hgw:ContinuousAt hcx qv:=
   (chartAt (ModelProd (Space 8) (Space 8)) qv).continuousAt (mem_chart_source _ qv)
  have hjU:ContinuousAt (fun z:Space 8 × Space 8 =>
   (chartAt (ModelProd (Space 8) (Space 8)) hbK).symm z) (qfM idx hI m.val x0):=by
   have hhW:qfM idx hI m.val x0 ∈ (chartAt (ModelProd (Space 8) (Space 8)) hbK).target:=by
    have h1:qfM idx hI m.val x0 = chartAt (ModelProd (Space 8) (Space 8)) hbK hbK:=by
     have heQ:=hfO.self_of_nhds;dsimp only at heQ;rw[hfT] at heQ;exact heQ.symm
    rw[h1];exact (chartAt (ModelProd (Space 8) (Space 8)) hbK).map_source (mem_chart_source _ hbK)
   exact (chartAt (ModelProd (Space 8) (Space 8)) hbK).symm.continuousAt hhW
  have hbh:ContinuousAt (fun y =>
   (chartAt (ModelProd (Space 8) (Space 8)) hbK).symm
    (qfM idx hI m.val (hcx y))) qv:=
   ContinuousAt.comp (g:=fun z:Space 8 × Space 8 =>
    (chartAt (ModelProd (Space 8) (Space 8)) hbK).symm z)
    (f:=fun y=>qfM idx hI m.val (hcx y)) hjU
    (ContinuousAt.comp (g:=qfM idx hI m.val) (f:=hcx) hgf.continuousAt hgw)
  refine hbh.congr ?_
  have htl:∀ᶠ y in 𝓝 qv,y∈(chartAt (ModelProd (Space 8) (Space 8)) qv).source ∧ (hcx y).1∈qg5 ∧ qg4 hI.1 hI.2 (qif m.val (qgK idx.1 idx.2 (hcx y)).1.1):=
   Filter.Eventually.and
    ((chartAt (ModelProd (Space 8) (Space 8)) qv).open_source.mem_nhds (mem_chart_source _ qv))
    (hgw.eventually hfK)
  filter_upwards [htl] with y hy;set xv:Space 8 × Space 8:=hcx y
  have hys:(chartAt (ModelProd (Space 8) (Space 8)) qv).symm xv=y:=
   (chartAt (ModelProd (Space 8) (Space 8)) qv).left_inv hy.1
  have he5:=hmN xv hy.2.1 hy.2.2;rw[hys] at he5;rw[<- he5.2];exact (chartAt (ModelProd (Space 8) (Space 8)) hbK).left_inv he5.1
 refine ⟨hcf,?_⟩
 have hiP:ContDiffAt ℝ ∞
  (writtenInExtChartAt ((Model 8).prod (Model 8)) (Model 8).tangent qv qhb) x0:=
  hgf.congr_of_eventuallyEq hfO
 exact hiP.contDiffWithinAt
def tmDiffeo :
 TangentBundle (Model 8) M ≃ₘ⟮(Model 8).tangent,(Model 8).prod (Model 8)⟯ (M × Space 8):=
 ⟨qht,qcy,qb1⟩
end P.D
noncomputable section
namespace P.C
open P
open scoped ContDiff Matrix Topology
open Set hiding pi
open MeasureTheory
abbrev Mat (m:ℕ):=Matrix (Fin m) (Fin m) ℝ
abbrev qiH:=Mat 8
abbrev qin:=Matrix (Fin 4) (Fin 4) ℂ
def pd {n:ℕ} (k:Fin n) (g:(Fin n->ℝ)->ℝ) (x:Fin n->ℝ):ℝ:=
 fderiv ℝ g x (Pi.single k 1)
lemma qfN {n:ℕ} (k:Fin n) {g:(Fin n->ℝ)->ℝ} (hg:ContDiff ℝ ∞ g) :
 ContDiff ℝ ∞ (pd k g):=
 (hg.fderiv_right (by simp)).clm_apply dK
lemma qbj {n:ℕ} (k:Fin n) {g:(Fin n->ℝ)->ℝ}
 {L:(Fin n->ℝ) →L[ℝ] ℝ} {x:Fin n->ℝ} (h:HasFDerivAt g L x) :
 pd k g x=L (Pi.single k 1):=by
 unfold pd;rw[h.fderiv]
lemma qhc {n:ℕ} (k:Fin n) (c:ℝ) (x:Fin n->ℝ) :
 pd k (fun _=>c) x=0:=
 qbj k (hasFDerivAt_const c x)
lemma qhU {n:ℕ} (k:Fin n) {g h:(Fin n->ℝ)->ℝ}
 (hg:ContDiff ℝ ∞ g) (hh:ContDiff ℝ ∞ h) (x:Fin n->ℝ) :
 pd k (fun y=>g y+h y) x=pd k g x+pd k h x:=by
 have h1:=(hg.differentiable (by simp) x).hasFDerivAt;have h2:=(hh.differentiable (by simp) x).hasFDerivAt;exact qbj k (h1.add h2)
lemma qhV {n:ℕ} (k:Fin n) {g h:(Fin n->ℝ)->ℝ}
 (hg:ContDiff ℝ ∞ g) (hh:ContDiff ℝ ∞ h) (x:Fin n->ℝ) :
 pd k (fun y=>g y-h y) x=pd k g x-pd k h x:=by
 have h1:=(hg.differentiable (by simp) x).hasFDerivAt;have h2:=(hh.differentiable (by simp) x).hasFDerivAt;exact qbj k (h1.sub h2)
lemma qhW {n:ℕ} (k:Fin n) {g:(Fin n->ℝ)->ℝ}
 (hg:ContDiff ℝ ∞ g) (x:Fin n->ℝ) :
 pd k (fun y=>-g y) x=-pd k g x:=by
 have h1:=(hg.differentiable (by simp) x).hasFDerivAt;exact qbj k h1.neg
lemma qhX {n:ℕ} (k:Fin n) {g h:(Fin n->ℝ)->ℝ}
 (hg:ContDiff ℝ ∞ g) (hh:ContDiff ℝ ∞ h) (x:Fin n->ℝ) :
 pd k (fun y=>g y*h y) x=pd k g x*h x+g x*pd k h x:=by
 have h1:=(hg.differentiable (by simp) x).hasFDerivAt;have h2:=(hh.differentiable (by simp) x).hasFDerivAt;have hm:=h1.mul h2;change pd k (g*h) x=_;rw[qbj k hm];simp only[add_apply,smul_apply,smul_eq_mul,pd];ring
lemma qff {n:ℕ} (k:Fin n) (c:ℝ) {g:(Fin n->ℝ)->ℝ}
 (hg:ContDiff ℝ ∞ g) (x:Fin n->ℝ) :
 pd k (fun y=>c*g y) x=c*pd k g x:=by
 rw[qhX k dK hg x,qhc];ring
lemma qhY {n:ℕ} {ι : Type*} (s:Finset ι) (k:Fin n)
 (g : ι->(Fin n->ℝ)->ℝ) (hg:∀ i∈s,ContDiff ℝ ∞ (g i)) (x:Fin n->ℝ) :
 pd k (fun y=>∑ i∈s,g i y) x = ∑ i∈s,pd k (g i) x:=by
 have h:HasFDerivAt (fun y=>∑ i∈s,g i y) (∑ i∈s,fderiv ℝ (g i) x) x:=
  HasFDerivAt.fun_sum fun i hi=>((hg i hi).differentiable (by simp) x).hasFDerivAt
 rw[qbj k h];simp[pd]
lemma qhu {n:ℕ} (a b:Fin n) {g:(Fin n->ℝ)->ℝ} (hg:ContDiff ℝ ∞ g) (x:Fin n->ℝ) :
 pd a (pd b g) x=pd b (pd a g) x:=by
 have hef:∀ u v:Fin n,pd u (pd v g) x = (fderiv ℝ (fderiv ℝ g) x (Pi.single u 1)) (Pi.single v 1):=by
  intro u v;let ev:((Fin n->ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ:=ContinuousLinearMap.apply ℝ ℝ (Pi.single v 1);have hwz:ContDiff ℝ ∞ (fderiv ℝ g):=hg.fderiv_right (m:=∞) (by simp)
  have hfd:HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) x) x:=
   (hwz.differentiable (by simp) x).hasFDerivAt
  have hbh:HasFDerivAt (ev ∘ fderiv ℝ g) (ev.comp (fderiv ℝ (fderiv ℝ g) x)) x:=
   ev.hasFDerivAt.comp x hfd
  exact qbj u hbh
 rw[hef a b,hef b a]
 exact hg.contDiffAt.isSymmSndFDerivAt
  (by simp;exact WithTop.coe_le_coe.mpr (le_top:(2:ℕ∞) <= ⊤))
  (Pi.single a 1) (Pi.single b 1)
lemma qcz {n:ℕ} (k:Fin n) {g:(Fin n->ℝ)->ℝ}
 (hg:ContDiff ℝ ∞ g) (x:Fin n->ℝ) (s:ℝ) :
 HasDerivAt (fun t=>g (Function.update x k t)) (pd k g (Function.update x k s)) s:=by
 have hjI:(fun t:ℝ=>Function.update x k t) = fun t=>x+(t-x k)•(Pi.single k 1:Fin n->ℝ):=by
  ext t j
  by_cases hjk:j=k
  {subst hjk;simp}
  {simp[fUN hjk,pN hjk]}
 have hγ : HasDerivAt (fun t:ℝ=>Function.update x k t) (Pi.single k 1) s:=by
  rw[hjI];have h1:HasDerivAt (fun t:ℝ=>t-x k) 1 s:=(hasDerivAt_id s).sub_const (x k)
  have h2:HasDerivAt (fun t:ℝ=>(t-x k)•(Pi.single k 1:Fin n->ℝ))
   ((1:ℝ)•Pi.single k 1) s:=h1.smul_const (Pi.single k 1)
  rw[one_smul] at h2;exact h2.const_add x
 exact ((hg.differentiable (by simp) (Function.update x k s)).hasFDerivAt).comp_hasDerivAt s hγ
lemma qb2 {n:ℕ} (k:Fin n) {g:(Fin n->ℝ)->ℝ}
 (hg:ContDiff ℝ ∞ g) (x:Fin n->ℝ) :
 pd k g x=deriv (fun t=>g (Function.update x k t)) (x k):=by
 have h:=qcz k hg x (x k);rw[Function.update_eq_self] at h;exact h.deriv.symm
lemma qfO {n:ℕ} (k j:Fin n) (T:ℝ) {g:(Fin n->ℝ)->ℝ}
 (hg:ContDiff ℝ ∞ g)
 (hdV:∀ x:Fin n->ℝ,g (x+T•Pi.single j 1)=g x)
 (x:Fin n->ℝ) :
 pd k g (x+T•Pi.single j 1)=pd k g x:=by
 have h1:HasFDerivAt (fun y:Fin n->ℝ=>y+T•Pi.single j 1)
  (ContinuousLinearMap.id ℝ (Fin n->ℝ)) x:=
  (hasFDerivAt_id x).add_const (T•Pi.single j 1)
 have h2:=((hg.differentiable (by simp) (x+T•Pi.single j 1)).hasFDerivAt).comp x h1;have hE:(g ∘ fun y:Fin n->ℝ=>y+T•Pi.single j 1)=g:=funext hdV;rw[hE] at h2;have hfd:=h2.unique ((hg.differentiable (by simp) x).hasFDerivAt);exact gA (fun L:(Fin n->ℝ) →L[ℝ] ℝ=>L (Pi.single k 1)) hfd
def SmoothMat {n m:ℕ} (F:(Fin n->ℝ)->Mat m):Prop:=
 ∀ i j,ContDiff ℝ ∞ (fun x=>F x i j)
def pdMat {n m:ℕ} (k:Fin n) (F:(Fin n->ℝ)->Mat m) (x:Fin n->ℝ):Mat m:=
 fun i j=>pd k (fun y=>F y i j) x
def qio {m:ℕ} (A B:Mat m):Mat m:=A*B-B*A
def mcL {n m:ℕ} (F:(Fin n->ℝ)->Mat m) (k:Fin n) (x:Fin n->ℝ):Mat m:=
 (F x)ᵀ*pdMat k F x
def mcR {n m:ℕ} (F:(Fin n->ℝ)->Mat m) (k:Fin n) (x:Fin n->ℝ):Mat m:=
 pdMat k F x*(F x)ᵀ
lemma SmoothMat.pdMat {n m:ℕ} (k:Fin n) {F:(Fin n->ℝ)->Mat m} (hF:SmoothMat F) :
 SmoothMat (pdMat k F):=
 fun i j=>qfN k (hF i j)
lemma SmoothMat.transpose {n m:ℕ} {F:(Fin n->ℝ)->Mat m} (hF:SmoothMat F) :
 SmoothMat (fun x=>(F x)ᵀ):=
 fun i j=>hF j i
lemma SmoothMat.mul {n m:ℕ} {F G:(Fin n->ℝ)->Mat m}
 (hF:SmoothMat F) (hG:SmoothMat G) :
 SmoothMat (fun x=>F x*G x):=by
 intro i j;have hE:(fun x=>(F x*G x) i j)=fun x=>∑ l:Fin m,F x i l*G x l j:=by ext x;simp[mA]
 rw[hE];exact dSum fun l _=>(hF i l).mul (hG l j)
lemma SmoothMat.add {n m:ℕ} {F G:(Fin n->ℝ)->Mat m}
 (hF:SmoothMat F) (hG:SmoothMat G) :
 SmoothMat (fun x=>F x+G x):=
 fun i j=>(hF i j).add (hG i j)
lemma SmoothMat.sub {n m:ℕ} {F G:(Fin n->ℝ)->Mat m}
 (hF:SmoothMat F) (hG:SmoothMat G) :
 SmoothMat (fun x=>F x-G x):=
 fun i j=>(hF i j).sub (hG i j)
lemma SmoothMat.mcL {n m:ℕ} (k:Fin n) {F:(Fin n->ℝ)->Mat m} (hF:SmoothMat F) :
 SmoothMat (mcL F k):=
 hF.transpose.mul (hF.pdMat k)
lemma SmoothMat.mcR {n m:ℕ} (k:Fin n) {F:(Fin n->ℝ)->Mat m} (hF:SmoothMat F) :
 SmoothMat (mcR F k):=
 (hF.pdMat k).mul hF.transpose
lemma SmoothMat.trace {n m:ℕ} {F:(Fin n->ℝ)->Mat m} (hF:SmoothMat F) :
 ContDiff ℝ ∞ (fun x=>(F x).trace):=
 dSum fun i _=>hF i i
lemma qgm {n m:ℕ} (a b:Fin n) {F:(Fin n->ℝ)->Mat m}
 (hF:SmoothMat F) (x:Fin n->ℝ) :
 pdMat a (pdMat b F) x=pdMat b (pdMat a F) x:=by
 ext i j;exact qhu a b (hF i j) x
lemma qdu {n m:ℕ} (k:Fin n) (F:(Fin n->ℝ)->Mat m) (x:Fin n->ℝ) :
 pdMat k (fun y=>(F y)ᵀ) x=(pdMat k F x)ᵀ:=rfl
lemma qfP {n m:ℕ} (k:Fin n) (C:Mat m) (x:Fin n->ℝ) :
 pdMat k (fun _=>C) x=0:=by
 ext i j;exact qhc k (C i j) x
lemma qgL {n m:ℕ} (k:Fin n) {F G:(Fin n->ℝ)->Mat m}
 (hF:SmoothMat F) (hG:SmoothMat G) (x:Fin n->ℝ) :
 pdMat k (fun y=>F y-G y) x=pdMat k F x-pdMat k G x:=by
 ext i j;exact qhV k (hF i j) (hG i j) x
lemma qgM {n m:ℕ} (k:Fin n) {F G:(Fin n->ℝ)->Mat m}
 (hF:SmoothMat F) (hG:SmoothMat G) (x:Fin n->ℝ) :
 pdMat k (fun y=>F y*G y) x=pdMat k F x*G x+F x*pdMat k G x:=by
 ext i j;simp only[pdMat,mD,mA];rw[qhY Finset.univ k (fun l y=>F y i l*G y l j) (fun l _=>(hF i l).mul (hG l j)) x];rw[<- Finset.sum_add_distrib]
 refine sG rfl fun l _=>?_
 exact qhX k (hF i l) (hG l j) x
lemma qhd {n m:ℕ} (k:Fin n) {F:(Fin n->ℝ)->Mat m}
 (hF:SmoothMat F) (x:Fin n->ℝ) :
 pd k (fun y=>(F y).trace) x=(pdMat k F x).trace:=
 qhY Finset.univ k (fun i y=>F y i i) (fun i _=>hF i i) x
lemma qb3 {m:ℕ} {A:Mat m} (hA:Aᵀ*A=1):A*Aᵀ=1:=
 mul_eq_one_comm.mp hA
lemma qhe {n m:ℕ} (k:Fin n) {F:(Fin n->ℝ)->Mat m}
 (hF:SmoothMat F) (hO:∀ y,(F y)ᵀ*F y=1) (x:Fin n->ℝ) :
 (mcL F k x)ᵀ=-mcL F k x:=by
 have h0:pdMat k (fun y=>(F y)ᵀ*F y) x=0:=by
  have hE:(fun y=>(F y)ᵀ*F y)=fun _=>(1:Mat m):=funext hO;rw[hE,qfP]
 rw[qgM k hF.transpose hF x,qdu] at h0;have htr:(mcL F k x)ᵀ=(pdMat k F x)ᵀ*F x:=by simp[mcL,mX]
 rw[htr];exact eq_neg_of_add_eq_zero_left h0
lemma qhf {n m:ℕ} (k:Fin n) {F:(Fin n->ℝ)->Mat m}
 (hF:SmoothMat F) (hO:∀ y,(F y)ᵀ*F y=1) (x:Fin n->ℝ) :
 (mcR F k x)ᵀ=-mcR F k x:=by
 have h0:pdMat k (fun y=>F y*(F y)ᵀ) x=0:=by
  have hE:(fun y=>F y*(F y)ᵀ)=fun _=>(1:Mat m):=funext fun y=>qb3 (hO y);rw[hE,qfP]
 rw[qgM k hF hF.transpose x,qdu] at h0;have htr:(mcR F k x)ᵀ=F x*(pdMat k F x)ᵀ:=by simp[mcR,mX]
 rw[htr];exact eq_neg_of_add_eq_zero_right h0
lemma qeA {n m:ℕ} (a b:Fin n) {F:(Fin n->ℝ)->Mat m}
    (hF:SmoothMat F) (hO:∀ y,(F y)ᵀ*F y=1) (x:Fin n->ℝ) :
    pdMat a (mcL F b) x-pdMat b (mcL F a) x=-qio (mcL F a x) (mcL F b x):=by
  have h1:pdMat a (mcL F b) x=(pdMat a F x)ᵀ*pdMat b F x+(F x)ᵀ*pdMat a (pdMat b F) x:=by
    change pdMat a (fun y=>(F y)ᵀ*pdMat b F y) x=_;rw[qgM a hF.transpose (hF.pdMat b) x,qdu]
  have h2:pdMat b (mcL F a) x=(pdMat b F x)ᵀ*pdMat a F x+(F x)ᵀ*pdMat b (pdMat a F) x:=by
    change pdMat b (fun y=>(F y)ᵀ*pdMat a F y) x=_;rw[qgM b hF.transpose (hF.pdMat a) x,qdu]
  have hcB:∀ u v:Fin n,(pdMat u F x)ᵀ*pdMat v F x=-mcL F u x*mcL F v x:=by
    intro u v;have hbb:=qb3 (hO x)
    calc (pdMat u F x)ᵀ*pdMat v F x
        = (pdMat u F x)ᵀ*(F x*(F x)ᵀ)*pdMat v F x:=by rw[hbb,m1R]
      _=((pdMat u F x)ᵀ*F x)*((F x)ᵀ*pdMat v F x):=by simp[mC]
      _=(mcL F u x)ᵀ*mcL F v x:=by simp[mcL,mX]
      _=(-mcL F u x)*mcL F v x:=by rw[qhe u hF hO x]
      _=-mcL F u x*mcL F v x:=by simp
  rw[h1,h2,qgm a b hF x,hcB a b,hcB b a];simp only[qio]
  noncomm_ring
lemma qeB {n m:ℕ} (a b:Fin n) {F:(Fin n->ℝ)->Mat m}
    (hF:SmoothMat F) (hO:∀ y,(F y)ᵀ*F y=1) (x:Fin n->ℝ) :
    pdMat a (mcR F b) x-pdMat b (mcR F a) x=qio (mcR F a x) (mcR F b x):=by
  have h1:pdMat a (mcR F b) x=pdMat a (pdMat b F) x*(F x)ᵀ+pdMat b F x*(pdMat a F x)ᵀ:=by
    change pdMat a (fun y=>pdMat b F y*(F y)ᵀ) x=_;rw[qgM a (hF.pdMat b) hF.transpose x,qdu]
  have h2:pdMat b (mcR F a) x=pdMat b (pdMat a F) x*(F x)ᵀ+pdMat a F x*(pdMat b F x)ᵀ:=by
    change pdMat b (fun y=>pdMat a F y*(F y)ᵀ) x=_;rw[qgM b (hF.pdMat a) hF.transpose x,qdu]
  have hcB:∀ u v:Fin n,pdMat u F x*(pdMat v F x)ᵀ=-mcR F u x*mcR F v x:=by
    intro u v
    calc pdMat u F x*(pdMat v F x)ᵀ
        = pdMat u F x*((F x)ᵀ*F x)*(pdMat v F x)ᵀ:=by rw[hO x,m1R]
      _=(pdMat u F x*(F x)ᵀ)*(F x*(pdMat v F x)ᵀ):=by simp[mC]
      _=mcR F u x*(mcR F v x)ᵀ:=by simp[mcR,mX]
      _=mcR F u x*(-mcR F v x):=by rw[qhf v hF hO x]
      _=-mcR F u x*mcR F v x:=by simp
  rw[h1,h2,qgm a b hF x,hcB b a,hcB a b];simp only[qio]
  noncomm_ring
lemma qdv {m:ℕ} (A B C:Mat m) :
 (qio A B*C).trace=(qio B C*A).trace:=by
 simp only[qio,Matrix.sub_mul,mTS];rw[mTC A B C,mTC C A B,mTC B A C,mTC C B A]
lemma qc1 {m:ℕ} (A B C:Mat m) :
 (qio B A*C).trace=-(qio A B*C).trace:=by
 have:qio B A=-qio A B:=by simp[qio]
 rw[this,Matrix.neg_mul,Matrix.trace_neg]
lemma qfg {m:ℕ} (A B C:Mat m) :
 qio (qio A B) C+qio (qio B C) A+qio (qio C A) B=0:=by
 simp only[qio]
 noncomm_ring
lemma qb4 {m:ℕ} {H:(Fin 4->ℝ)->Mat m}
 (hH:SmoothMat H) (hO:∀ y,(H y)ᵀ*H y=1) (x:Fin 4->ℝ) :
 pd 0 (fun y=>(qio (mcL H 1 y) (mcL H 2 y)*mcL H 3 y).trace) x = pd 1 (fun y=>(qio (mcL H 2 y) (mcL H 3 y)*mcL H 0 y).trace) x + pd 2 (fun y=>(qio (mcL H 3 y) (mcL H 1 y)*mcL H 0 y).trace) x + pd 3 (fun y=>(qio (mcL H 1 y) (mcL H 2 y)*mcL H 0 y).trace) x:=by
 have hL:∀ k:Fin 4,SmoothMat (mcL H k):=fun k=>hH.mcL k
 have hhb:∀ (k a b c:Fin 4),pd k (fun y=>(qio (mcL H a y) (mcL H b y)*mcL H c y).trace) x = (qio (pdMat k (mcL H a) x) (mcL H b x)*mcL H c x).trace + (qio (mcL H a x) (pdMat k (mcL H b) x)*mcL H c x).trace + (qio (mcL H a x) (mcL H b x)*pdMat k (mcL H c) x).trace:=by
  intro k a b c
  have hmc:SmoothMat (fun y=>qio (mcL H a y) (mcL H b y)):=
   ((hL a).mul (hL b)).sub ((hL b).mul (hL a))
  rw[qhd k (hmc.mul (hL c)) x,qgM k hmc (hL c) x]
  have hdm:pdMat k (fun y=>qio (mcL H a y) (mcL H b y)) x = qio (pdMat k (mcL H a) x) (mcL H b x)+qio (mcL H a x) (pdMat k (mcL H b) x):=by
   simp only[qio];rw[qgL k ((hL a).mul (hL b)) ((hL b).mul (hL a)) x,qgM k (hL a) (hL b) x,qgM k (hL b) (hL a) x];abel
  rw[hdm,Matrix.add_mul,mTA,mTA]
 rw[hhb 0 1 2 3,hhb 1 2 3 0,hhb 2 3 1 0,hhb 3 1 2 0]
 have hl1:(qio (pdMat 0 (mcL H 1) x) (mcL H 2 x)*mcL H 3 x).trace = (qio (mcL H 2 x) (mcL H 3 x)*pdMat 0 (mcL H 1) x).trace:=
  qdv _ _ _
 have hl2:(qio (mcL H 1 x) (pdMat 0 (mcL H 2) x)*mcL H 3 x).trace = (qio (mcL H 3 x) (mcL H 1 x)*pdMat 0 (mcL H 2) x).trace:=by rw[qdv,qdv]
 have hj7:∀ k:Fin 4,pdMat k (mcL H 0) x = pdMat 0 (mcL H k) x-qio (mcL H k x) (mcL H 0 x):=by
  intro k
  have:=qeA k 0 hH hO x
  exact eq_add_of_sub_eq this |> fun h=>by rw[h];abel
 have hiG:∀ (a b c:Fin 4),(qio (pdMat a (mcL H b) x) (mcL H c x)*mcL H 0 x).trace + (qio (mcL H c x) (pdMat b (mcL H a) x)*mcL H 0 x).trace = -(qio (qio (mcL H a x) (mcL H b x)) (mcL H c x)*mcL H 0 x).trace:=by
  intro a b c;rw[qc1 (pdMat b (mcL H a) x) (mcL H c x),<- Matrix.trace_neg];rw[<- mTA];have hbd:qio (pdMat a (mcL H b) x) (mcL H c x)*mcL H 0 x + -(qio (pdMat b (mcL H a) x) (mcL H c x)*mcL H 0 x) = qio (pdMat a (mcL H b) x-pdMat b (mcL H a) x) (mcL H c x)*mcL H 0 x:=by simp only[qio];noncomm_ring
  rw[hbd,qeA a b hH hO x];have hbO:qio (-qio (mcL H a x) (mcL H b x)) (mcL H c x)*mcL H 0 x = -(qio (qio (mcL H a x) (mcL H b x)) (mcL H c x)*mcL H 0 x):=by simp only[qio];noncomm_ring
  rw[hbO,Matrix.trace_neg]
 have hvb :
  (qio (qio (mcL H 1 x) (mcL H 2 x)) (mcL H 3 x)*mcL H 0 x).trace +
  (qio (qio (mcL H 2 x) (mcL H 3 x)) (mcL H 1 x)*mcL H 0 x).trace +
  (qio (qio (mcL H 3 x) (mcL H 1 x)) (mcL H 2 x)*mcL H 0 x).trace=0:=by
  rw[<- mTA,<- mTA,<- Matrix.add_mul,<- Matrix.add_mul,qfg,Matrix.zero_mul,Matrix.trace_zero]
 have hlH:∀ (A B C:Mat m),(qio A B*qio C (mcL H 0 x)).trace = (qio (qio A B) C*mcL H 0 x).trace:=by
  intro A B C;simp only[qio,Matrix.mul_sub,Matrix.sub_mul,mTS,mC];have h1:=mTC (A*B) (mcL H 0 x) C;have h2:=mTC (B*A) (mcL H 0 x) C;simp only[mC] at h1 h2;linarith
 have hxN :
  (qio (mcL H 2 x) (mcL H 3 x)*qio (mcL H 1 x) (mcL H 0 x)).trace +
  (qio (mcL H 3 x) (mcL H 1 x)*qio (mcL H 2 x) (mcL H 0 x)).trace +
  (qio (mcL H 1 x) (mcL H 2 x)*qio (mcL H 3 x) (mcL H 0 x)).trace=0:=by
  rw[hlH,hlH,hlH];linarith [hvb]
 have h12:=hiG 1 2 3;have h23:=hiG 2 3 1;have h31:=hiG 3 1 2;rw[hl1,hl2,hj7 1,hj7 2,hj7 3];simp only[Matrix.mul_sub,mTS];linarith
lemma qeC {m:ℕ} {F G:(Fin 3->ℝ)->Mat m}
    (hF:SmoothMat F) (hG:SmoothMat G)
    (hOF:∀ y,(F y)ᵀ*F y=1) (hOG:∀ y,(G y)ᵀ*G y=1) (x:Fin 3->ℝ) :
    (qio (mcL (fun y=>F y*G y) 0 x) (mcL (fun y=>F y*G y) 1 x) * mcL (fun y=>F y*G y) 2 x).trace -
    (qio (mcL F 0 x) (mcL F 1 x)*mcL F 2 x).trace -
    (qio (mcL G 0 x) (mcL G 1 x)*mcL G 2 x).trace = -(pd 0 (fun y=>(mcL F 1 y*mcR G 2 y-mcL F 2 y*mcR G 1 y).trace) x + pd 1 (fun y=>(mcL F 2 y*mcR G 0 y-mcL F 0 y*mcR G 2 y).trace) x + pd 2 (fun y=>(mcL F 0 y*mcR G 1 y-mcL F 1 y*mcR G 0 y).trace) x):=by
  have hA:∀ k:Fin 3,SmoothMat (mcL F k):=fun k=>hF.mcL k;have hR:∀ k:Fin 3,SmoothMat (mcR G k):=fun k=>hG.mcR k
  have hkc:∀ k:Fin 3,mcL (fun y=>F y*G y) k x=(G x)ᵀ*(mcL F k x+mcR G k x)*G x:=by
    intro k;unfold mcL mcR;rw[qgM k hF hG x,mX];have hFF:(F x)ᵀ*F x=1:=hOF x;have hGG:G x*(G x)ᵀ=1:=qb3 (hOG x)
    calc (G x)ᵀ*(F x)ᵀ*(pdMat k F x*G x+F x*pdMat k G x)
        = (G x)ᵀ*((F x)ᵀ*pdMat k F x)*G x+(G x)ᵀ*((F x)ᵀ*F x)*pdMat k G x:=by noncomm_ring
      _=(G x)ᵀ*((F x)ᵀ*pdMat k F x)*G x+(G x)ᵀ*(pdMat k G x*(G x)ᵀ)*G x:=by
          rw[hFF,m1R];congr 1
          calc (G x)ᵀ*pdMat k G x=(G x)ᵀ*pdMat k G x*(G x*(G x)ᵀ):=by
                rw[hGG,m1R]
            _=(G x)ᵀ*(pdMat k G x*(G x)ᵀ)*G x:=by
                have hGG':(G x)ᵀ*G x=1:=hOG x
                calc (G x)ᵀ*pdMat k G x*(G x*(G x)ᵀ)
                    = (G x)ᵀ*pdMat k G x:=by rw[hGG,m1R]
                  _=(G x)ᵀ*(pdMat k G x*((G x)ᵀ*G x)):=by rw[hGG',m1R]
                  _=(G x)ᵀ*(pdMat k G x*(G x)ᵀ)*G x:=by simp[mC]
      _=(G x)ᵀ*((F x)ᵀ*pdMat k F x+pdMat k G x*(G x)ᵀ)*G x:=by noncomm_ring
  have hm6:∀ (X Y Z:Mat m),(qio ((G x)ᵀ*X*G x) ((G x)ᵀ*Y*G x)*((G x)ᵀ*Z*G x)).trace = (qio X Y*Z).trace:=by
    intro X Y Z;have hGG:G x*(G x)ᵀ=1:=qb3 (hOG x)
    have hbb:∀ U V:Mat m,((G x)ᵀ*U*G x)*((G x)ᵀ*V*G x)=(G x)ᵀ*(U*V)*G x:=by
      intro U V
      calc (G x)ᵀ*U*G x*((G x)ᵀ*V*G x)
          = (G x)ᵀ*U*(G x*(G x)ᵀ)*V*G x:=by simp[mC]
        _=(G x)ᵀ*(U*V)*G x:=by rw[hGG,m1R];simp[mC]
    have hbd:qio ((G x)ᵀ*X*G x) ((G x)ᵀ*Y*G x)=(G x)ᵀ*qio X Y*G x:=by simp only[qio,hbb];noncomm_ring
    rw[hbd,hbb,mTC,hGG,m1L]
  have hjJ:∀ k:Fin 3,mcL G k x=(G x)ᵀ*mcR G k x*G x:=by
    intro k;unfold mcL mcR
    calc (G x)ᵀ*pdMat k G x
        = (G x)ᵀ*pdMat k G x*((G x)ᵀ*G x):=by rw[hOG x,m1R]
      _=(G x)ᵀ*(pdMat k G x*(G x)ᵀ)*G x:=by simp[mC]
  rw[hkc 0,hkc 1,hkc 2,hm6];have hvL:(qio (mcL G 0 x) (mcL G 1 x)*mcL G 2 x).trace = (qio (mcR G 0 x) (mcR G 1 x)*mcR G 2 x).trace:=by rw[hjJ 0,hjJ 1,hjJ 2,hm6]
  rw[hvL]
  have hjR:∀ (k a b:Fin 3),pd k (fun y=>(mcL F a y*mcR G b y-mcL F b y*mcR G a y).trace) x = (pdMat k (mcL F a) x*mcR G b x).trace+(mcL F a x*pdMat k (mcR G b) x).trace - (pdMat k (mcL F b) x*mcR G a x).trace-(mcL F b x*pdMat k (mcR G a) x).trace:=by
    intro k a b
    have hs:SmoothMat (fun y=>mcL F a y*mcR G b y-mcL F b y*mcR G a y):=
      ((hA a).mul (hR b)).sub ((hA b).mul (hR a))
    rw[qhd k hs x,qgL k ((hA a).mul (hR b)) ((hA b).mul (hR a)) x,qgM k (hA a) (hR b) x,qgM k (hA b) (hR a) x];simp only[mTS,mTA];ring
  rw[hjR 0 1 2,hjR 1 2 0,hjR 2 0 1]
  have hkH:∀ (a b c:Fin 3),(pdMat a (mcL F b) x*mcR G c x).trace-(pdMat b (mcL F a) x*mcR G c x).trace = -(qio (mcL F a x) (mcL F b x)*mcR G c x).trace:=by
    intro a b c;rw[<- mTS,<- Matrix.sub_mul,qeA a b hF hOF x,Matrix.neg_mul,Matrix.trace_neg]
  have hlg:∀ (a b c:Fin 3),(mcL F c x*pdMat a (mcR G b) x).trace-(mcL F c x*pdMat b (mcR G a) x).trace = (mcL F c x*qio (mcR G a x) (mcR G b x)).trace:=by
    intro a b c;rw[<- mTS,<- Matrix.mul_sub,qeB a b hG hOG x]
  set A0:=mcL F 0 x;set A1:=mcL F 1 x;set A2:=mcL F 2 x;set R0:=mcR G 0 x;set R1:=mcR G 1 x;set R2:=mcR G 2 x
  have hbN :
      (qio (A0+R0) (A1+R1)*(A2+R2)).trace -
      (qio A0 A1*A2).trace-(qio R0 R1*R2).trace =
      (qio A0 A1*R2).trace+(qio A1 A2*R0).trace+(qio A2 A0*R1).trace +
      (A0*qio R1 R2).trace+(A1*qio R2 R0).trace+(A2*qio R0 R1).trace:=by
    have hcq:qio (A0+R0) (A1+R1)*(A2+R2) = qio A0 A1*A2+qio A0 A1*R2 + qio A0 R1*A2+qio A0 R1*R2 + qio R0 A1*A2+qio R0 A1*R2 + qio R0 R1*A2+qio R0 R1*R2:=by simp only[qio];noncomm_ring
    rw[hcq];simp only[mTA];have hc1:(qio A0 R1*A2).trace=(qio A2 A0*R1).trace:=by rw[qdv,qdv]
    have hc2:(qio R0 A1*A2).trace=(qio A1 A2*R0).trace:=
      qdv _ _ _
    have hc3:(qio A0 R1*R2).trace=(A0*qio R1 R2).trace:=by rw[qdv,Matrix.trace_mul_comm]
    have hc4:(qio R0 A1*R2).trace=(A1*qio R2 R0).trace:=by rw[qdv,qdv,Matrix.trace_mul_comm]
    have hc5:(qio R0 R1*A2).trace=(A2*qio R0 R1).trace:=
      Matrix.trace_mul_comm _ _
    linarith
  rw[hbN];have hxL:=hkH 0 1 2;have hya:=hkH 1 2 0;have hyq:=hkH 2 0 1;have hlP:=hlg 2 1 0;have hxY:=hlg 0 2 1;have hyv:=hlg 1 0 2
  have hxJ:(A0*qio R2 R1).trace=-(A0*qio R1 R2).trace:=by
    have:qio R2 R1=-qio R1 R2:=by simp[qio]
    rw[this,Matrix.mul_neg,Matrix.trace_neg]
  have hyy:(A1*qio R0 R2).trace=-(A1*qio R2 R0).trace:=by
    have:qio R0 R2=-qio R2 R0:=by simp[qio]
    rw[this,Matrix.mul_neg,Matrix.trace_neg]
  have hyu:(A2*qio R1 R0).trace=-(A2*qio R0 R1).trace:=by
    have:qio R1 R0=-qio R0 R1:=by simp[qio]
    rw[this,Matrix.mul_neg,Matrix.trace_neg]
  linarith
def qhv {m:ℕ} (F:(Fin 3->ℝ)->Mat m) (x:Fin 3->ℝ):ℝ:=
 (qio (mcL F 0 x) (mcL F 1 x)*mcL F 2 x).trace
def qip {m:ℕ} (F:(Fin 3->ℝ)->Mat m):ℝ:=
 ∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),qhv F ![θ,va,vb]
lemma q5 {a b c d:ℝ} (hab:a<=b) (hcd:c<=d)
 {g:ℝ->ℝ->ℝ} (hg:Continuous (fun p:ℝ × ℝ=>g p.1 p.2)) :
 (∫ x in a..b,∫ y in c..d,g x y) = ∫ y in c..d,∫ x in a..b,g x y:=by
 simp only[intervalIntegral.integral_of_le hab,intervalIntegral.integral_of_le hcd]
 have hgX:Integrable (Function.uncurry g)
  ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))):=by
  rw[Measure.prod_restrict]
  exact (hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
   (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
 exact MeasureTheory.integral_integral_swap hgX
lemma qh {α : Type*} [TopologicalSpace α] {a b:ℝ}
 {g : α->ℝ->ℝ} (hg:Continuous (Function.uncurry g)) :
 Continuous (fun t=>∫ s in a..b,g t s):=
 intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg a b
lemma qJ {vs P₁ P₂ : (Fin 3->ℝ)->ℝ}
 (h0:ContDiff ℝ ∞ vs) (h1:ContDiff ℝ ∞ P₁) (h2:ContDiff ℝ ∞ P₂)
 (hb0:∀ va vb,vs ![0,va,vb]=0/\vs ![pi/2,va,vb]=0)
 (hb1:∀ θ vb,P₁ ![θ,2*pi,vb]=P₁ ![θ,0,vb])
 (hb2:∀ θ va,P₂ ![θ,va,2*pi]=P₂ ![θ,va,0]) :
 (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),(pd 0 vs ![θ,va,vb]+pd 1 P₁ ![θ,va,vb]+pd 2 P₂ ![θ,va,vb]))=0:=by
 have hpi:Continuous (fun p:ℝ × ℝ × ℝ=>(![p.1,p.2.1,p.2.2]:Fin 3->ℝ)):=by
  refine cU fun i=>?_;fin_cases i
  {exact cF}
  {exact cF.comp cS}
  {exact cS.comp cS}
 have hc0:Continuous (fun p:ℝ × ℝ × ℝ=>pd 0 vs ![p.1,p.2.1,p.2.2]):=
  (qfN 0 h0).continuous.comp hpi
 have hc1:Continuous (fun p:ℝ × ℝ × ℝ=>pd 1 P₁ ![p.1,p.2.1,p.2.2]):=
  (qfN 1 h1).continuous.comp hpi
 have hc2:Continuous (fun p:ℝ × ℝ × ℝ=>pd 2 P₂ ![p.1,p.2.1,p.2.2]):=
  (qfN 2 h2).continuous.comp hpi
 have heU:(0:ℝ)<=pi/2:=by positivity
 have hdl:(0:ℝ)<=2*pi:=by positivity
 have hd8:∀ {f:ℝ × ℝ × ℝ->ℝ},Continuous f →
  Continuous (fun p:ℝ × ℝ=>∫ vb in (0:ℝ)..(2*pi),f (p.1,p.2,vb)):=fun {f} hf =>
  qh (g:=fun (p:ℝ × ℝ) (vb:ℝ)=>f (p.1,p.2,vb))
   (hf.comp (cF.fst.prodMk (cF.snd.prodMk cS)))
 have hfL:∀ {f:ℝ × ℝ × ℝ->ℝ},Continuous f →
  Continuous (fun θ : ℝ=>∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)):=fun {f} hf =>
  qh (g:=fun θ va=>∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb))
   (hd8 hf)
 have hdT:∀ {f g:ℝ × ℝ × ℝ->ℝ},Continuous f->Continuous g →
  (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),(f (θ,va,vb)+g (θ,va,vb))) =
  (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) +
  (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)):=by
  intro f g hf hg
  have hgT:∀ θ va,(∫ vb in (0:ℝ)..(2*pi),(f (θ,va,vb)+g (θ,va,vb))) = (∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) + (∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)):=fun θ va =>
   intervalIntegral.integral_add
    ((hf.comp (cK.prodMk (cK.prodMk cI))).intervalIntegrable _ _)
    ((hg.comp (cK.prodMk (cK.prodMk cI))).intervalIntegrable _ _)
  simp_rw [hgT]
  have heZ:∀ θ,(∫ va in (0:ℝ)..(2*pi),((∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) + (∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)))) = (∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) + (∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)):=fun θ =>
   intervalIntegral.integral_add
    (((hd8 hf).comp (cK.prodMk cI)).intervalIntegrable _ _)
    (((hd8 hg).comp (cK.prodMk cI)).intervalIntegrable _ _)
  simp_rw [heZ]
  exact intervalIntegral.integral_add
   ((hfL hf).intervalIntegrable _ _)
   ((hfL hg).intervalIntegrable _ _)
 rw[hdT (f:=fun p=>pd 0 vs ![p.1,p.2.1,p.2.2]+pd 1 P₁ ![p.1,p.2.1,p.2.2]) (g:=fun p=>pd 2 P₂ ![p.1,p.2.1,p.2.2]) (hc0.add hc1) hc2,hdT (f:=fun p=>pd 0 vs ![p.1,p.2.1,p.2.2]) (g:=fun p=>pd 1 P₁ ![p.1,p.2.1,p.2.2]) hc0 hc1]
 have hI2:(∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),pd 2 P₂ ![θ,va,vb])=0:=by
  have hin:∀ θ va,(∫ vb in (0:ℝ)..(2*pi),pd 2 P₂ ![θ,va,vb])=0:=by
   intro θ va
   have hd:∀ s∈uIcc (0:ℝ) (2*pi),HasDerivAt (fun t=>P₂ ![θ,va,t]) (pd 2 P₂ ![θ,va,s]) s:=by
    intro s _;have h:=qcz (2:Fin 3) h2 ![θ,va,0] s;have hE:∀ t:ℝ,Function.update (![θ,va,0]:Fin 3->ℝ) 2 t=![θ,va,t]:=by intro t;ext i;fin_cases i<;>simp
    simp_rw [hE] at h;exact h
   rw[iD hd ((hc2.comp (cK.prodMk (cK.prodMk cI))).intervalIntegrable _ _)];rw[hb2 θ va,sub_self]
  simp[hin]
 have hI1:(∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),pd 1 P₁ ![θ,va,vb])=0:=by
  have hin:∀ θ,(∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),pd 1 P₁ ![θ,va,vb])=0:=by
   intro θ;rw[q5 hdl hdl (hc1.comp (cK.prodMk (cF.prodMk cS)))]
   have hcK:∀ vb,(∫ va in (0:ℝ)..(2*pi),pd 1 P₁ ![θ,va,vb])=0:=by
    intro vb
    have hd:∀ s∈uIcc (0:ℝ) (2*pi),HasDerivAt (fun t=>P₁ ![θ,t,vb]) (pd 1 P₁ ![θ,s,vb]) s:=by
     intro s _;have h:=qcz (1:Fin 3) h1 ![θ,0,vb] s;have hE:∀ t:ℝ,Function.update (![θ,0,vb]:Fin 3->ℝ) 1 t=![θ,t,vb]:=by intro t;ext i;fin_cases i<;>simp
     simp_rw [hE] at h;exact h
    rw[iD hd ((hc1.comp (cK.prodMk (cI.prodMk cK))).intervalIntegrable _ _)];rw[hb1 θ vb,sub_self]
   simp[hcK]
  simp[hin]
 have hI0:(∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),pd 0 vs ![θ,va,vb])=0:=by
  rw[q5 heU hdl (hd8 hc0)]
  have heZ:∀ va,(∫ θ in (0:ℝ)..(pi/2),∫ vb in (0:ℝ)..(2*pi),pd 0 vs ![θ,va,vb])=0:=by
   intro va;rw[q5 heU hdl (hc0.comp (cF.prodMk (cK.prodMk cS)))]
   have hcK:∀ vb,(∫ θ in (0:ℝ)..(pi/2),pd 0 vs ![θ,va,vb])=0:=by
    intro vb
    have hd:∀ s∈uIcc (0:ℝ) (pi/2),HasDerivAt (fun t=>vs ![t,va,vb]) (pd 0 vs ![s,va,vb]) s:=by
     intro s _;have h:=qcz (0:Fin 3) h0 ![0,va,vb] s;have hE:∀ t:ℝ,Function.update (![0,va,vb]:Fin 3->ℝ) 0 t=![t,va,vb]:=by intro t;ext i;fin_cases i<;>simp
     simp_rw [hE] at h;exact h
    rw[iD hd ((hc0.comp (cI.prodMk (cK.prodMk cK))).intervalIntegrable _ _)];rw[(hb0 va vb).1,(hb0 va vb).2,sub_self]
   simp[hcK]
  simp[heZ]
 rw[hI0,hI1,hI2];ring
structure IsHopfMat {m:ℕ} (F:(Fin 3->ℝ)->Mat m):Prop where
 smooth:SmoothMat F
 orth:∀ x,(F x)ᵀ*F x=1
 per1:∀ x,F (x+(2*pi)•Pi.single 1 1)=F x
 per2:∀ x,F (x+(2*pi)•Pi.single 2 1)=F x
 pole0:∀ va vb,pdMat 2 F ![0,va,vb]=0
 polePi2:∀ va vb,pdMat 1 F ![pi/2,va,vb]=0
structure IsHopfHomotopy {m:ℕ} (H:(Fin 4->ℝ)->Mat m):Prop where
 smooth:SmoothMat H
 orth:∀ x,(H x)ᵀ*H x=1
 per1:∀ x,H (x+(2*pi)•Pi.single 2 1)=H x
 per2:∀ x,H (x+(2*pi)•Pi.single 3 1)=H x
 pole0:∀ t va vb,pdMat 3 H ![t,0,va,vb]=0
 polePi2:∀ t va vb,pdMat 2 H ![t,pi/2,va,vb]=0
lemma qdW {n m:ℕ} (k j:Fin n) (T:ℝ) {F:(Fin n->ℝ)->Mat m}
 (hF:SmoothMat F) (hdV:∀ x,F (x+T•Pi.single j 1)=F x) (x:Fin n->ℝ) :
 pdMat k F (x+T•Pi.single j 1)=pdMat k F x:=by
 ext r c;exact qfO k j T (hF r c) (fun y=>gF (gF (hdV y) r) c) x
lemma qfh {n m:ℕ} (k j:Fin n) (T:ℝ) {F:(Fin n->ℝ)->Mat m}
 (hF:SmoothMat F) (hdV:∀ x,F (x+T•Pi.single j 1)=F x) (x:Fin n->ℝ) :
 mcL F k (x+T•Pi.single j 1)=mcL F k x:=by
 simp only[mcL,hdV,qdW k j T hF hdV]
lemma qfi {n m:ℕ} (k j:Fin n) (T:ℝ) {F:(Fin n->ℝ)->Mat m}
 (hF:SmoothMat F) (hdV:∀ x,F (x+T•Pi.single j 1)=F x) (x:Fin n->ℝ) :
 mcR F k (x+T•Pi.single j 1)=mcR F k x:=by
 simp only[mcR,hdV,qdW k j T hF hdV]
lemma qgN {m:ℕ} (k:Fin 3) {H:(Fin 4->ℝ)->Mat m} (hH:SmoothMat H) (t:ℝ)
 (x:Fin 3->ℝ) :
 pdMat k (fun y:Fin 3->ℝ=>H (Fin.cons (α:=fun _=>ℝ) t y)) x = pdMat k.succ H (Fin.cons (α:=fun _=>ℝ) t x):=by
 ext r c
 let hdN:(Fin 3->ℝ) →L[ℝ] (Fin 4->ℝ):=
  LinearMap.toContinuousLinearMap
   {toFun:=fun v:Fin 3->ℝ=>Fin.cons (α:=fun _=>ℝ) (0:ℝ) v
    map_add':=fun u v=>by ext i;refine Fin.cases ?_ ?_ i<;>simp
    map_smul':=fun a v=>by ext i;refine Fin.cases ?_ ?_ i<;>simp }
 have hf:HasFDerivAt (fun y:Fin 3->ℝ=>Fin.cons (α:=fun _=>ℝ) t y) hdN x:=by
  have hdB:∀ y:Fin 3->ℝ,Fin.cons (α:=fun _=>ℝ) t y=Fin.cons (α:=fun _=>ℝ) t 0+hdN y:=by intro y;ext i;refine Fin.cases ?_ ?_ i<;>simp[hdN]
  have hcN:=(hdN.hasFDerivAt (x:=x)).const_add (Fin.cons (α:=fun _=>ℝ) t (0:Fin 3->ℝ));have hE:(fun y:Fin 3->ℝ=>Fin.cons (α:=fun _=>ℝ) t 0+hdN y) = fun y=>Fin.cons (α:=fun _=>ℝ) t y:=funext fun y=>(hdB y).symm
  rwa [hE] at hcN
 have hbh:=((hH r c).differentiable (by simp) (Fin.cons (α:=fun _=>ℝ) t x)).hasFDerivAt.comp x hf;change pd k ((fun z=>H z r c) ∘ fun y=>Fin.cons (α:=fun _=>ℝ) t y) x=_;rw[qbj k hbh]
 have hqI:hdN (Pi.single k (1:ℝ))=Pi.single k.succ (1:ℝ):=by
  ext i
  refine Fin.cases ?_ ?_ i
  {simp[hdN]}
  {intro j
   by_cases hjk:j=k
   {subst hjk;simp[hdN]}
   {simp[hdN,pN hjk,pN (Fin.succ_injective _ |>.ne hjk)]}}
 simp only[ContinuousLinearMap.comp_apply,hqI];rfl
lemma qdX {m:ℕ} {H:(Fin 4->ℝ)->Mat m} (hH:SmoothMat H) (t:ℝ)
 (x:Fin 3->ℝ) :
 qhv (fun y:Fin 3->ℝ=>H (Fin.cons t y)) x = (qio (mcL H 1 (Fin.cons t x)) (mcL H 2 (Fin.cons t x))*mcL H 3 (Fin.cons t x)).trace:=by
 simp only[qhv,mcL,qgN _ hH t x];rfl
lemma qc2 {f g:ℝ × ℝ × ℝ->ℝ} (hf:Continuous f) (hg:Continuous g) :
 (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),(f (θ,va,vb)-g (θ,va,vb))) =
 (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) -
 (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)):=by
 have hci:∀ {u:ℝ × ℝ × ℝ->ℝ},Continuous u →
  Continuous (fun p:ℝ × ℝ=>∫ vb in (0:ℝ)..(2*pi),u (p.1,p.2,vb)):=fun {u} hu =>
  qh (g:=fun (p:ℝ × ℝ) (vb:ℝ)=>u (p.1,p.2,vb))
   (hu.comp (cF.fst.prodMk (cF.snd.prodMk cS)))
 have hcm:∀ {u:ℝ × ℝ × ℝ->ℝ},Continuous u →
  Continuous (fun θ : ℝ=>∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),u (θ,va,vb)):=fun {u} hu =>
  qh (g:=fun θ va=>∫ vb in (0:ℝ)..(2*pi),u (θ,va,vb))
   (hci hu)
 have h1:∀ θ va,(∫ vb in (0:ℝ)..(2*pi),(f (θ,va,vb)-g (θ,va,vb))) = (∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) - (∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)):=fun θ va =>
  intervalIntegral.integral_sub
   ((hf.comp (cK.prodMk (cK.prodMk cI))).intervalIntegrable _ _)
   ((hg.comp (cK.prodMk (cK.prodMk cI))).intervalIntegrable _ _)
 simp_rw [h1]
 have h2:∀ θ,(∫ va in (0:ℝ)..(2*pi),((∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) - (∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)))) = (∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) - (∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)):=fun θ =>
  intervalIntegral.integral_sub
   (((hci hf).comp (cK.prodMk cI)).intervalIntegrable _ _)
   (((hci hg).comp (cK.prodMk cI)).intervalIntegrable _ _)
 simp_rw [h2]
 exact intervalIntegral.integral_sub
  ((hcm hf).intervalIntegrable _ _) ((hcm hg).intervalIntegrable _ _)
lemma qdY {m:ℕ} {H:(Fin 4->ℝ)->Mat m} (hH:IsHopfHomotopy H) :
 qip (fun y=>H (Fin.cons 1 y))=qip (fun y=>H (Fin.cons 0 y)):=by
 set ΩH:(Fin 4->ℝ)->ℝ:=fun z =>
  (qio (mcL H 1 z) (mcL H 2 z)*mcL H 3 z).trace
 have hΩH_cd:ContDiff ℝ ∞ ΩH:=
  ((((hH.smooth.mcL 1).mul (hH.smooth.mcL 2)).sub ((hH.smooth.mcL 2).mul (hH.smooth.mcL 1))).mul (hH.smooth.mcL 3)).trace
 have hwT:∀ t θ va vb,qhv (fun y=>H (Fin.cons t y)) ![θ,va,vb] = ΩH ![t,θ,va,vb]:=by
  intro t θ va vb;rw[qdX hH.smooth];have hdX:Fin.cons t (![θ,va,vb]:Fin 3->ℝ)=![t,θ,va,vb]:=by ext i;fin_cases i<;>rfl
  rw[hdX]
 have hsW:∀ t:ℝ,(∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),pd 0 ΩH ![t,θ,va,vb])=0:=by
  intro t
  let vs:(Fin 3->ℝ)->ℝ:=fun y =>
   (qio (mcL H 2 (Fin.cons t y)) (mcL H 3 (Fin.cons t y))*mcL H 0 (Fin.cons t y)).trace
  let P₁ : (Fin 3->ℝ)->ℝ:=fun y =>
   (qio (mcL H 3 (Fin.cons t y)) (mcL H 1 (Fin.cons t y))*mcL H 0 (Fin.cons t y)).trace
  let P₂ : (Fin 3->ℝ)->ℝ:=fun y =>
   (qio (mcL H 1 (Fin.cons t y)) (mcL H 2 (Fin.cons t y))*mcL H 0 (Fin.cons t y)).trace
  have hnS:ContDiff ℝ ∞ (fun y:Fin 3->ℝ=>Fin.cons (α:=fun _=>ℝ) t y):=by
   rw[dP];intro i;refine Fin.cases ?_ ?_ i
   {exact dK}
   {intro j;exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℝ) j).contDiff}
  have heO:∀ a b:Fin 4,ContDiff ℝ ∞ (fun y:Fin 3->ℝ =>
   (qio (mcL H a (Fin.cons t y)) (mcL H b (Fin.cons t y))*mcL H 0 (Fin.cons t y)).trace):=by
   intro a b;exact (((((hH.smooth.mcL a).mul (hH.smooth.mcL b)).sub ((hH.smooth.mcL b).mul (hH.smooth.mcL a))).mul (hH.smooth.mcL 0)).trace).comp hnS
  have hkp:∀ (k:Fin 3) (g:(Fin 4->ℝ)->ℝ),ContDiff ℝ ∞ g →
   ∀ y:Fin 3->ℝ,pd k (fun z=>g (Fin.cons t z)) y=pd k.succ g (Fin.cons t y):=by
   intro k g hg y;have h1:=qcz k (hg.comp hnS) y (y k);rw[Function.update_eq_self] at h1;have h2:=qcz k.succ hg (Fin.cons (α:=fun _=>ℝ) t y) (y k)
   have htY:(fun s=>(g ∘ fun z=>Fin.cons (α:=fun _=>ℝ) t z) (Function.update y k s)) = fun s=>g (Function.update (Fin.cons (α:=fun _=>ℝ) t y) k.succ s):=by
    ext s;dsimp only[Function.comp_apply];congr 1;ext i;refine Fin.cases ?_ ?_ i
    {rw[fUN (Fin.succ_ne_zero k).symm];simp}
    {intro j;by_cases hjk:j=k
     {subst hjk;simp}
     {simp[fUN hjk,fUN (Fin.succ_injective _ |>.ne hjk)]}}
   have hY:Function.update (Fin.cons (α:=fun _=>ℝ) t y) k.succ (y k) = Fin.cons (α:=fun _=>ℝ) t y:=by simp
   rw[hY] at h2;rw[htY] at h1;exact h1.unique h2
  have hwx:∀ θ va vb,pd 0 ΩH ![t,θ,va,vb] = pd 0 vs ![θ,va,vb]+pd 1 P₁ ![θ,va,vb]+pd 2 P₂ ![θ,va,vb]:=by
   intro θ va vb;have hdX:Fin.cons t (![θ,va,vb]:Fin 3->ℝ)=![t,θ,va,vb]:=by ext i;fin_cases i<;>rfl
   have hG:∀ a b:Fin 4,ContDiff ℝ ∞ (fun z:Fin 4->ℝ =>
    (qio (mcL H a z) (mcL H b z)*mcL H 0 z).trace):=fun a b =>
    ((((hH.smooth.mcL a).mul (hH.smooth.mcL b)).sub ((hH.smooth.mcL b).mul (hH.smooth.mcL a))).mul (hH.smooth.mcL 0)).trace
   rw[hkp 0 _ (hG 2 3),hkp 1 _ (hG 3 1),hkp 2 _ (hG 1 2),hdX];exact qb4 hH.smooth hH.orth ![t,θ,va,vb]
  simp_rw [hwx]
  refine qJ (heO 2 3) (heO 3 1) (heO 1 2) ?_ ?_ ?_
  {intro va vb
   constructor
   {have hdX:Fin.cons t (![0,va,vb]:Fin 3->ℝ)=![t,0,va,vb]:=by
     ext i;fin_cases i<;>rfl
    simp only[vs,hdX,mcL,hH.pole0,Matrix.mul_zero,qio,Matrix.zero_mul,sub_self,Matrix.trace_zero]}
   {have hdX:Fin.cons t (![pi/2,va,vb]:Fin 3->ℝ)=![t,pi/2,va,vb]:=by
     ext i;fin_cases i<;>rfl
    simp only[vs,hdX,mcL,hH.polePi2,Matrix.mul_zero,qio,Matrix.zero_mul,sub_self,Matrix.trace_zero]}}
  {intro θ vb
   have hjg:Fin.cons t (![θ,2*pi,vb]:Fin 3->ℝ) = Fin.cons t ![θ,0,vb]+(2*pi)•Pi.single 2 1:=by ext i;fin_cases i<;>simp
   simp only[P₁,hjg,qfh _ 2 (2*pi) hH.smooth hH.per1]}
  {intro θ va
   have hjg:Fin.cons t (![θ,va,2*pi]:Fin 3->ℝ) = Fin.cons t ![θ,va,0]+(2*pi)•Pi.single 3 1:=by ext i;fin_cases i<;>simp
   simp only[P₂,hjg,qfh _ 3 (2*pi) hH.smooth hH.per2]}
 have hmZ:Continuous (fun p:ℝ × ℝ × ℝ × ℝ=>(![p.1,p.2.1,p.2.2.1,p.2.2.2]:Fin 4->ℝ)):=by
  refine cU fun i=>?_;fin_cases i
  {exact cF}
  {exact cF.comp cS}
  {exact cF.comp (cS.comp cS)}
  {exact cS.comp (cS.comp cS)}
 have hjw:Continuous (fun p:ℝ × ℝ × ℝ × ℝ=>pd 0 ΩH ![p.1,p.2.1,p.2.2.1,p.2.2.2]):=
  (qfN 0 hΩH_cd).continuous.comp hmZ
 have h01:(0:ℝ)<=1:=zero_le_one;have hrr:(0:ℝ)<=pi/2:=by positivity
 have hnR:(0:ℝ)<=2*pi:=by positivity
 have hhr:(∫ t in (0:ℝ)..1,∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),pd 0 ΩH ![t,θ,va,vb])=0:=by simp[hsW]
 have hlO:Continuous (fun p:(ℝ × ℝ) × ℝ =>
  ∫ vb in (0:ℝ)..(2*pi),pd 0 ΩH ![p.1.1,p.1.2,p.2,vb]):=
  qh (g:=fun (p:(ℝ × ℝ) × ℝ) (vb:ℝ)=>pd 0 ΩH ![p.1.1,p.1.2,p.2,vb])
   (hjw.comp (cF.fst.fst.prodMk (cF.fst.snd.prodMk (cF.snd.prodMk cS))))
 have hxF:Continuous (fun p:ℝ × ℝ =>
  ∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),pd 0 ΩH ![p.1,p.2,va,vb]):=
  qh (g:=fun (p:ℝ × ℝ) (va:ℝ) =>
   ∫ vb in (0:ℝ)..(2*pi),pd 0 ΩH ![p.1,p.2,va,vb])
   hlO
 rw[q5 h01 hrr hxF] at hhr
 have ho1:∀ θ,(∫ t in (0:ℝ)..1,∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),pd 0 ΩH ![t,θ,va,vb]) = ∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),(ΩH ![1,θ,va,vb] - ΩH ![0,θ,va,vb]):=by
  intro θ;rw[q5 h01 hnR (hlO.comp ((cF.prodMk cK).prodMk cS))]
  refine intervalIntegral.integral_congr fun va _=>?_
  rw[q5 h01 hnR (hjw.comp (cF.prodMk (cK.prodMk (cK.prodMk cS))))]
  refine intervalIntegral.integral_congr fun vb _=>?_
  have hd:∀ s∈uIcc (0:ℝ) 1,HasDerivAt (fun t=>ΩH ![t,θ,va,vb]) (pd 0 ΩH ![s,θ,va,vb]) s:=by
   intro s _;have h:=qcz (0:Fin 4) hΩH_cd ![0,θ,va,vb] s;have hE:∀ t:ℝ,Function.update (![0,θ,va,vb]:Fin 4->ℝ) 0 t=![t,θ,va,vb]:=by intro t;ext i;fin_cases i<;>simp
   simp_rw [hE] at h;exact h
  exact iD hd
   ((hjw.comp (cI.prodMk (cK.prodMk (cK.prodMk cK)))).intervalIntegrable _ _)
 simp_rw [ho1] at hhr
 have hcΩ : ∀ t:ℝ,Continuous (fun p:ℝ × ℝ × ℝ=>ΩH ![t,p.1,p.2.1,p.2.2]):=fun t =>
  hΩH_cd.continuous.comp (hmZ.comp (cK.prodMk cI))
 rw[qc2 (hcΩ 1) (hcΩ 0)] at hhr;unfold qip;simp_rw [hwT];exact sub_eq_zero.mp hhr
lemma qgO {m:ℕ} {F G:(Fin 3->ℝ)->Mat m}
 (hF:IsHopfMat F) (hG:IsHopfMat G) :
 qip (fun x=>F x*G x)=qip F+qip G:=by
 have heO:∀ a b:Fin 3,ContDiff ℝ ∞ (fun y:Fin 3->ℝ =>
  (mcL F a y*mcR G b y-mcL F b y*mcR G a y).trace):=fun a b =>
  (((hF.smooth.mcL a).mul (hG.smooth.mcR b)).sub ((hF.smooth.mcL b).mul (hG.smooth.mcR a))).trace
 have hky:(∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),(pd 0 (fun y=>(mcL F 1 y*mcR G 2 y-mcL F 2 y*mcR G 1 y).trace) ![θ,va,vb] + pd 1 (fun y=>(mcL F 2 y*mcR G 0 y-mcL F 0 y*mcR G 2 y).trace) ![θ,va,vb] + pd 2 (fun y=>(mcL F 0 y*mcR G 1 y-mcL F 1 y*mcR G 0 y).trace) ![θ,va,vb]))=0:=by
  refine qJ (heO 1 2) (heO 2 0) (heO 0 1) ?_ ?_ ?_
  {intro va vb
   constructor
   {simp only[mcL,mcR,hF.pole0,hG.pole0,Matrix.mul_zero,Matrix.zero_mul,sub_self,
     Matrix.trace_zero]}
   {simp only[mcL,mcR,hF.polePi2,hG.polePi2,Matrix.mul_zero,Matrix.zero_mul,sub_self,
     Matrix.trace_zero]}}
  {intro θ vb
   have hsh:(![θ,2*pi,vb]:Fin 3->ℝ)=![θ,0,vb]+(2*pi)•Pi.single 1 1:=by ext i;fin_cases i<;>simp
   simp only[hsh,qfh _ 1 (2*pi) hF.smooth hF.per1,qfi _ 1 (2*pi) hG.smooth hG.per1]}
  {intro θ va
   have hsh:(![θ,va,2*pi]:Fin 3->ℝ)=![θ,va,0]+(2*pi)•Pi.single 2 1:=by ext i;fin_cases i<;>simp
   simp only[hsh,qfh _ 2 (2*pi) hF.smooth hF.per2,qfi _ 2 (2*pi) hG.smooth hG.per2]}
 have hpi:Continuous (fun p:ℝ × ℝ × ℝ=>(![p.1,p.2.1,p.2.2]:Fin 3->ℝ)):=by
  refine cU fun i=>?_;fin_cases i
  {exact cF}
  {exact cF.comp cS}
  {exact cS.comp cS}
 have hcΩ : ∀ {K:(Fin 3->ℝ)->Mat m},SmoothMat K →
  Continuous (fun p:ℝ × ℝ × ℝ=>qhv K ![p.1,p.2.1,p.2.2]):=fun hK =>
  (((((hK.mcL 0).mul (hK.mcL 1)).sub ((hK.mcL 1).mul (hK.mcL 0))).mul (hK.mcL 2)).trace).continuous.comp hpi
 have hlS:=hcΩ (hF.smooth.mul hG.smooth);have hen:=hcΩ hF.smooth;have hoI:=hcΩ hG.smooth
 have hdB:(∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),(qhv (fun y=>F y*G y) ![θ,va,vb]-qhv F ![θ,va,vb]-qhv G ![θ,va,vb]))=0:=by
  have hE:∀ θ va vb,qhv (fun y=>F y*G y) ![θ,va,vb]-qhv F ![θ,va,vb]-qhv G ![θ,va,vb] = -(pd 0 (fun y=>(mcL F 1 y*mcR G 2 y-mcL F 2 y*mcR G 1 y).trace) ![θ,va,vb] + pd 1 (fun y=>(mcL F 2 y*mcR G 0 y-mcL F 0 y*mcR G 2 y).trace) ![θ,va,vb] + pd 2 (fun y=>(mcL F 0 y*mcR G 1 y-mcL F 1 y*mcR G 0 y).trace) ![θ,va,vb]):=
   fun θ va vb=>qeC hF.smooth hG.smooth hF.orth hG.orth ![θ,va,vb]
  simp_rw [hE,intervalIntegral.integral_neg];rw[hky,neg_zero]
 have hl5:∀ {f g:ℝ × ℝ × ℝ->ℝ},Continuous f->Continuous g →
  (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),(f (θ,va,vb)-g (θ,va,vb))) =
  (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) -
  (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)):=by
  intro f g hf hg
  have hci:∀ {u:ℝ × ℝ × ℝ->ℝ},Continuous u →
   Continuous (fun p:ℝ × ℝ=>∫ vb in (0:ℝ)..(2*pi),u (p.1,p.2,vb)):=fun {u} hu =>
   qh (g:=fun (p:ℝ × ℝ) (vb:ℝ)=>u (p.1,p.2,vb))
    (hu.comp (cF.fst.prodMk (cF.snd.prodMk cS)))
  have hcm:∀ {u:ℝ × ℝ × ℝ->ℝ},Continuous u →
   Continuous (fun θ : ℝ=>∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),u (θ,va,vb)):=fun {u} hu =>
   qh (g:=fun θ va=>∫ vb in (0:ℝ)..(2*pi),u (θ,va,vb))
    (hci hu)
  have h1:∀ θ va,(∫ vb in (0:ℝ)..(2*pi),(f (θ,va,vb)-g (θ,va,vb))) = (∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) - (∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)):=fun θ va =>
   intervalIntegral.integral_sub
    ((hf.comp (cK.prodMk (cK.prodMk cI))).intervalIntegrable _ _)
    ((hg.comp (cK.prodMk (cK.prodMk cI))).intervalIntegrable _ _)
  simp_rw [h1]
  have h2:∀ θ,(∫ va in (0:ℝ)..(2*pi),((∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) - (∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)))) = (∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) - (∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)):=fun θ =>
   intervalIntegral.integral_sub
    (((hci hf).comp (cK.prodMk cI)).intervalIntegrable _ _)
    (((hci hg).comp (cK.prodMk cI)).intervalIntegrable _ _)
  simp_rw [h2]
  exact intervalIntegral.integral_sub
   ((hcm hf).intervalIntegrable _ _) ((hcm hg).intervalIntegrable _ _)
 rw[hl5 (f:=fun p=>qhv (fun y=>F y*G y) ![p.1,p.2.1,p.2.2]-qhv F ![p.1,p.2.1,p.2.2]) (g:=fun p=>qhv G ![p.1,p.2.1,p.2.2]) (hlS.sub hen) hoI,hl5 (f:=fun p=>qhv (fun y=>F y*G y) ![p.1,p.2.1,p.2.2]) (g:=fun p=>qhv F ![p.1,p.2.1,p.2.2]) hlS hen] at hdB;unfold qip;linarith
lemma qV {m:ℕ} (C:Mat m) (hC:Cᵀ*C=1)
    {F:(Fin 3->ℝ)->Mat m} (hF:SmoothMat F) (x:Fin 3->ℝ) :
    qhv (fun y=>C*F y) x=qhv F x:=by
  have hL:∀ k:Fin 3,mcL (fun y=>C*F y) k x=mcL F k x:=by
    intro k;unfold mcL;rw[qgM k (F:=fun _=>C) (fun _ _=>dK) hF x,qfP,Matrix.zero_mul,zero_add,mX]
    calc (F x)ᵀ*Cᵀ*(C*pdMat k F x)
        = (F x)ᵀ*(Cᵀ*C)*pdMat k F x:=by simp[mC]
      _=(F x)ᵀ*pdMat k F x:=by rw[hC,m1R]
  simp only[qhv,hL]
lemma qbk {m:ℕ} (C:Mat m) (hC:Cᵀ*C=1)
 {F:(Fin 3->ℝ)->Mat m} (hF:SmoothMat F) :
 qip (fun y=>C*F y)=qip F:=by
 unfold qip;simp_rw [qV C hC hF]
lemma qK {m:ℕ} (C:Mat m) (hC:Cᵀ*C=1)
    {F:(Fin 3->ℝ)->Mat m} (hF:SmoothMat F) (x:Fin 3->ℝ) :
    qhv (fun y=>F y*C) x=qhv F x:=by
  have hCC:C*Cᵀ=1:=qb3 hC
  have hL:∀ k:Fin 3,mcL (fun y=>F y*C) k x=Cᵀ*mcL F k x*C:=by
    intro k;unfold mcL;rw[qgM k hF (G:=fun _=>C) (fun _ _=>dK) x,qfP,Matrix.mul_zero,add_zero,mX];simp[mC]
  have hbb:∀ U V:Mat m,(Cᵀ*U*C)*(Cᵀ*V*C)=Cᵀ*(U*V)*C:=by
    intro U V
    calc Cᵀ*U*C*(Cᵀ*V*C)=Cᵀ*U*(C*Cᵀ)*V*C:=by simp[mC]
      _=Cᵀ*(U*V)*C:=by rw[hCC,m1R];simp[mC]
  unfold qhv;rw[hL 0,hL 1,hL 2];have hbd:qio (Cᵀ*mcL F 0 x*C) (Cᵀ*mcL F 1 x*C) = Cᵀ*qio (mcL F 0 x) (mcL F 1 x)*C:=by simp only[qio,hbb];noncomm_ring
  rw[hbd,hbb,mTC,hCC,m1L]
lemma q6 {m:ℕ} (C:Mat m) (hC:Cᵀ*C=1)
 {F:(Fin 3->ℝ)->Mat m} (hF:SmoothMat F) :
 qip (fun y=>F y*C)=qip F:=by
 unfold qip;simp_rw [qK C hC hF]
lemma qfQ {m:ℕ} (C:Mat m):qip (fun _=>C)=0:=by
 unfold qip qhv mcL;simp[qfP,qio]
def qhZ (M:qin):qiH:=
 fun i j =>
  let z:=M ⟨i.val/2,by omega⟩ ⟨j.val/2,by omega⟩
  match i.val % 2,j.val % 2 with
  | 0,0=>z.re
  | 0,1=>-z.im
  | 1,0=>z.im
  | _,_=>z.re
lemma qgn:qhZ 1=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[qhZ,mO]
lemma qc3 (M:qin):(qhZ M)ᵀ=qhZ Mᴴ:=by ext i j;fin_cases i<;>fin_cases j<;>simp[qhZ,Matrix.conjTranspose_apply]
lemma qdZ (f:Fin 8->ℝ) :
 ∑ l:Fin 8,f l = ∑ k:Fin 4,(f ⟨2*k.val,by omega⟩+f ⟨2*k.val+1,by omega⟩):=by
 simp[f8,f4];ring
lemma qgo (A B:qin):qhZ (A*B)=qhZ A*qhZ B:=by
 ext i j;rw[mA,qdZ];have hky:∀ k:Fin 4,(⟨2*k.val/2,by omega⟩:Fin 4)=k:=fun k=>by ext;dsimp only;omega
 have htZ:∀ k:Fin 4,(⟨(2*k.val+1)/2,by omega⟩:Fin 4)=k:=fun k=>by ext;dsimp only;omega
 have huJ:∀ k:Fin 4,2*k.val % 2=0:=fun k=>by omega
 have hs6:∀ k:Fin 4,(2*k.val+1) % 2=1:=fun k=>by omega
 unfold qhZ;simp only[hky,htZ,huJ,hs6,mA,Complex.re_sum,Complex.im_sum,<- Finset.sum_neg_distrib]
 rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi <;>
  rcases Nat.mod_two_eq_zero_or_one j.val with hj | hj <;>
  simp only[hi,hj] <;>
  refine sG rfl fun k _=>?_ <;>
  simp only[cMR,cMI]<;>ring
lemma qgp (A B:qin):qhZ (A-B)=qhZ A-qhZ B:=by ext i j;fin_cases i<;>fin_cases j<;>simp[qhZ]<;>ring
lemma qfj (M:qin):(qhZ M).trace=2*(M.trace).re:=by
 simp[Matrix.trace,Matrix.diag,f8,f4,qhZ];ring
lemma qfR {M:qin} (hM:Mᴴ*M=1):(qhZ M)ᵀ*qhZ M=1:=by rw[qc3,<- qgo,hM,qgn]
def qgP (a b:Fin 4) (u v:ℂ):qin:=
 fun i j =>
  if i=a/\j=a then u
  else if i=a/\j=b then -conj v
  else if i=b/\j=a then v
  else if i=b/\j=b then conj u
  else if i=j then 1
  else 0
lemma qcA {a b:Fin 4} (hab:a≠b) {u v:ℂ}
 (huv:normSq u+normSq v=1) :
 (qgP a b u v)ᴴ*qgP a b u v=1:=by
 have h1:conj u*u=(normSq u:ℂ):=by rw[mul_comm,mJ]
 have h2:conj v*v=(normSq v:ℂ):=by rw[mul_comm,mJ]
 have h1':u*conj u=(normSq u:ℂ):=mJ u;have h2':v*conj v=(normSq v:ℂ):=mJ v;have hbv:(normSq u:ℂ)+(normSq v:ℂ)=1:=by exact_mod_cast huv
 ext i j;simp only[mA,Matrix.conjTranspose_apply,mO];fin_cases a<;>fin_cases b
 all_goals first | contradiction | (
  fin_cases i<;>fin_cases j <;>
  simp[qgP,f4,h1,h2,h1',h2'] <;>
  (first | ring1 | linear_combination hbv))
lemma qfk {n:ℕ} (k:Fin n) (M dM:(Fin n->ℝ)->qin) (x:Fin n->ℝ)
 (hd:∀ r c,HasFDerivAt (fun y=>M y r c) (fderiv ℝ (fun y=>M y r c) x) x ∧ fderiv ℝ (fun y=>M y r c) x (Pi.single k 1)=dM x r c) :
 pdMat k (fun y=>qhZ (M y)) x=qhZ (dM x):=by
 have hre:∀ r c,pd k (fun y=>(M y r c).re) x=(dM x r c).re:=by
  intro r c;have h:=Complex.reCLM.hasFDerivAt.comp x (hd r c).1;change pd k (Complex.reCLM ∘ fun y=>M y r c) x=_;rw[qbj k h];simp[(hd r c).2]
 have him:∀ r c,pd k (fun y=>(M y r c).im) x=(dM x r c).im:=by
  intro r c;have h:=Complex.imCLM.hasFDerivAt.comp x (hd r c).1;change pd k (Complex.imCLM ∘ fun y=>M y r c) x=_;rw[qbj k h];simp[(hd r c).2]
 have hwa:∀ r c,pd k (fun y=>-(M y r c).im) x=-(dM x r c).im:=by
  intro r c;have h:=(Complex.imCLM.hasFDerivAt.comp x (hd r c).1).neg;change pd k (-(Complex.imCLM ∘ fun y=>M y r c)) x=_;rw[qbj k h];simp[(hd r c).2]
 ext i j;fin_cases i<;>fin_cases j<;>dsimp only[pdMat,qhZ]
 all_goals first | exact hre _ _ | exact him _ _ | exact hwa _ _
lemma qbl (a b:Fin 4) (hab:a≠b)
    (Ru Rv:ℝ->ℝ) (hRu:ContDiff ℝ ∞ Ru) (hRv:ContDiff ℝ ∞ Rv)
    (hZ:∀ θ,(Ru θ)^2+(Rv θ)^2=1)
    (vl vm q₁ q₂ : ℤ) (x:Fin 3->ℝ) :
    let u:(Fin 3->ℝ)->ℂ:=fun y =>
      (Ru (y 0):ℂ)*exp (Complex.I*((vl:ℝ)*y 1+(vm:ℝ)*y 2))
    let v:(Fin 3->ℝ)->ℂ:=fun y =>
      (Rv (y 0):ℂ)*exp (Complex.I*((q₁ : ℝ)*y 1+(q₂ : ℝ)*y 2))
    qhv (fun y=>qhZ (qgP a b (u y) (v y))) x = 4*((vl*q₂ - vm*q₁ : ℤ):ℝ)*(2*Ru (x 0)*deriv Ru (x 0)):=by
  dsimp only
  set u:(Fin 3->ℝ)->ℂ:=fun y =>
    (Ru (y 0):ℂ)*exp (Complex.I*((vl:ℝ)*y 1+(vm:ℝ)*y 2))
  set v:(Fin 3->ℝ)->ℂ:=fun y =>
    (Rv (y 0):ℂ)*exp (Complex.I*((q₁ : ℝ)*y 1+(q₂ : ℝ)*y 2))
  set ep:=exp (Complex.I*((vl:ℝ)*x 1+(vm:ℝ)*x 2));set eq:=exp (Complex.I*((q₁ : ℝ)*x 1+(q₂ : ℝ)*x 2))
  have hhe:conj ep*ep=1:=by
    have hdh:normSq ep=1:=by
      have:Complex.I*((vl:ℝ)*x 1+(vm:ℝ)*x 2) = (((vl:ℝ)*x 1+(vm:ℝ)*x 2:ℝ):ℂ)*Complex.I:=by push_cast;ring
      rw[show ep=exp _ from rfl,this,cN];rw[eR,eI];simpa[sq] using cQ2 ((vl:ℝ)*x 1+(vm:ℝ)*x 2)
    rw[mul_comm,mJ,hdh,oR1]
  have hg2:conj eq*eq=1:=by
    have hdh:normSq eq=1:=by
      have:Complex.I*((q₁ : ℝ)*x 1+(q₂ : ℝ)*x 2) = (((q₁ : ℝ)*x 1+(q₂ : ℝ)*x 2:ℝ):ℂ)*Complex.I:=by push_cast;ring
      rw[show eq=exp _ from rfl,this,cN];rw[eR,eI];simpa[sq] using cQ2 ((q₁ : ℝ)*x 1+(q₂ : ℝ)*x 2)
    rw[mul_comm,mJ,hdh,oR1]
  have hep_norm':ep*conj ep=1:=by rw[mul_comm];exact hhe
  have heq_norm':eq*conj eq=1:=by rw[mul_comm];exact hg2
  have hbH:∀ k:Fin 3,ContDiff ℝ ∞ (fun y:Fin 3->ℝ=>y k):=
    fun k=>(p3 k).contDiff
  have hbX:ContDiff ℝ ∞ u:=
    (oR.comp (hRu.comp (hbH 0))).mul
      (Complex.contDiff_exp.comp (dK.mul ((dK.mul (oR.comp (hbH 1))).add (dK.mul (oR.comp (hbH 2))))))
  have hem:ContDiff ℝ ∞ v:=
    (oR.comp (hRv.comp (hbH 0))).mul
      (Complex.contDiff_exp.comp (dK.mul ((dK.mul (oR.comp (hbH 1))).add (dK.mul (oR.comp (hbH 2))))))
  have hoa:∀ (R:ℝ->ℝ) (hR:ContDiff ℝ ∞ R) (vp vq:ℤ),
      let f:(Fin 3->ℝ)->ℂ:=fun y =>
        (R (y 0):ℂ)*exp (Complex.I*((vp:ℝ)*y 1+(vq:ℝ)*y 2))
      fderiv ℝ f x (Pi.single 0 1)=Complex.ofReal (deriv R (x 0)) * exp (Complex.I*((vp:ℝ)*x 1+(vq:ℝ)*x 2)) ∧
      fderiv ℝ f x (Pi.single 1 1)=Complex.I*(vp:ℂ)*f x ∧
      fderiv ℝ f x (Pi.single 2 1)=Complex.I*(vq:ℂ)*f x:=by
    intro R hR vp vq f
    have hqj:ContDiff ℝ ∞ f:=
      (oR.comp (hR.comp (hbH 0))).mul
        (Complex.contDiff_exp.comp (dK.mul ((dK.mul (oR.comp (hbH 1))).add (dK.mul (oR.comp (hbH 2))))))
    have hiI:∀ k:Fin 3,HasDerivAt (fun t=>f (Function.update x k t))
        (fderiv ℝ f x (Pi.single k 1)) (x k):=by
      intro k
      have hjI:(fun t:ℝ=>Function.update x k t) = fun t=>x+(t-x k)•(Pi.single k 1:Fin 3->ℝ):=by
        ext t j;by_cases hjk:j=k
        {subst hjk;simp}
        {simp[fUN hjk,pN hjk]}
      have hγ : HasDerivAt (fun t:ℝ=>Function.update x k t) (Pi.single k 1) (x k):=by
        rw[hjI];have h1:=((hasDerivAt_id (x k)).sub_const (x k)).smul_const (Pi.single k 1:Fin 3->ℝ);rw[one_smul] at h1;exact h1.const_add x
      have hff:=(hqj.differentiable (by simp) x).hasFDerivAt;have hff':HasFDerivAt f (fderiv ℝ f (Function.update x k (x k))) (Function.update x k (x k)):=by rw[Function.update_eq_self];exact hff
      have hbh:=hff'.comp_hasDerivAt (x k) hγ
      rwa [Function.update_eq_self] at hbh
    refine ⟨?_,?_,?_⟩
    {have hd0:HasDerivAt (fun t=>f (Function.update x 0 t))
         (Complex.ofReal (deriv R (x 0))*exp (Complex.I*((vp:ℝ)*x 1+(vq:ℝ)*x 2))) (x 0):=by
       have hR':HasDerivAt (fun t=>(R t:ℂ)) (Complex.ofReal (deriv R (x 0))) (x 0):=
         ((hR.differentiable (by simp) (x 0)).hasDerivAt).ofReal_comp
       have hE:(fun t=>f (Function.update x 0 t))=fun t =>
           (R t:ℂ)*exp (Complex.I*((vp:ℝ)*x 1+(vq:ℝ)*x 2)):=by
         ext t;simp[f]
       rw[hE];exact hR'.mul_const _
     exact (hiI 0).unique hd0}
    {have hd1:HasDerivAt (fun t=>f (Function.update x 1 t))
         (Complex.I*(vp:ℂ)*f x) (x 1):=by
       have hE:(fun t=>f (Function.update x 1 t))=fun t:ℝ =>
           (R (x 0):ℂ)*exp (Complex.I*((vp:ℝ)*(t:ℂ)+(vq:ℝ)*(x 2:ℂ))):=by
         ext t;simp[f]
       rw[hE];have ht:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 (x 1):=by simpa using (hasDerivAt_id (x 1)).ofReal_comp
       have hcP:HasDerivAt (fun t:ℝ=>Complex.I*((vp:ℝ)*(t:ℂ)+(vq:ℝ)*(x 2:ℂ)))
           (Complex.I*(vp:ℂ)) (x 1):=by
         have h1:=((ht.const_mul (vp:ℂ)).add_const ((vq:ℝ)*(x 2:ℂ))).const_mul Complex.I;simpa[mul_one] using h1
       have hbN:=hcP.cexp;have hbb:=hbN.const_mul (R (x 0):ℂ);have hY:(R (x 0):ℂ)*(exp (Complex.I*((vp:ℝ)*(x 1:ℂ) + (vq:ℝ)*(x 2:ℂ)))*(Complex.I*(vp:ℂ)))=Complex.I*(vp:ℂ)*f x:=by simp only[f];push_cast;ring
       rwa [hY] at hbb
     exact (hiI 1).unique hd1}
    {have hd2:HasDerivAt (fun t=>f (Function.update x 2 t))
         (Complex.I*(vq:ℂ)*f x) (x 2):=by
       have hE:(fun t=>f (Function.update x 2 t))=fun t:ℝ =>
           (R (x 0):ℂ)*exp (Complex.I*((vp:ℝ)*(x 1:ℂ)+(vq:ℝ)*(t:ℂ))):=by
         ext t;simp[f]
       rw[hE];have ht:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 (x 2):=by simpa using (hasDerivAt_id (x 2)).ofReal_comp
       have hcP:HasDerivAt (fun t:ℝ=>Complex.I*((vp:ℝ)*(x 1:ℂ)+(vq:ℝ)*(t:ℂ)))
           (Complex.I*(vq:ℂ)) (x 2):=by
         have h1:=((ht.const_mul (vq:ℂ)).const_add ((vp:ℝ)*(x 1:ℂ))).const_mul Complex.I;simpa[mul_one] using h1
       have hbN:=hcP.cexp;have hbb:=hbN.const_mul (R (x 0):ℂ);have hY:(R (x 0):ℂ)*(exp (Complex.I*((vp:ℝ)*(x 1:ℂ) + (vq:ℝ)*(x 2:ℂ)))*(Complex.I*(vq:ℂ)))=Complex.I*(vq:ℂ)*f x:=by simp only[f];push_cast;ring
       rwa [hY] at hbb
     exact (hiI 2).unique hd2}
  have hdu:=hoa Ru hRu vl vm;have hdv:=hoa Rv hRv q₁ q₂
  let dBlock (du dv:ℂ):qin:=fun i j =>
    if i=a/\j=a then du
    else if i=a/\j=b then -conj dv
    else if i=b/\j=a then dv
    else if i=b/\j=b then conj du
    else 0
  have hjQ:∀ (k:Fin 3) (du dv:ℂ),fderiv ℝ u x (Pi.single k 1)=du->fderiv ℝ v x (Pi.single k 1)=dv →
      pdMat k (fun y=>qhZ (qgP a b (u y) (v y))) x=qhZ (dBlock du dv):=by
    intro k du dv hduk hdvk
    refine qfk k (fun y=>qgP a b (u y) (v y)) (fun _=>dBlock du dv) x fun r c=>?_
    by_cases h1:r=a/\c=a
    {simp only[qgP,dBlock,h1,and_self,↓reduceIte];exact ⟨(hbX.differentiable (by simp) x).hasFDerivAt,hduk⟩}
    {by_cases h2:r=a/\c=b
     {simp only[qgP,dBlock,h2,hab.symm,and_self,and_false,↓reduceIte]
      have hfc:HasFDerivAt (fun y=>-conj (v y))
          ((-Complex.conjCLE.toContinuousLinearMap).comp (fderiv ℝ v x)) x:=
        (Complex.conjCLE.hasFDerivAt.comp x (hem.differentiable (by simp) x).hasFDerivAt).neg
      refine ⟨hfc.differentiableAt.hasFDerivAt,?_⟩
      rw[hfc.fderiv];simp[hdvk]}
     {by_cases h3:r=b/\c=a
      {simp only[qgP,dBlock,h3,hab.symm,and_self,false_and,↓reduceIte];exact ⟨(hem.differentiable (by simp) x).hasFDerivAt,hdvk⟩}
      {by_cases h4:r=b/\c=b
       {simp only[qgP,dBlock,h4,hab.symm,and_self,and_false,false_and,↓reduceIte]
        have hfc:HasFDerivAt (fun y=>conj (u y))
            (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ u x)) x:=
          Complex.conjCLE.hasFDerivAt.comp x (hbX.differentiable (by simp) x).hasFDerivAt
        refine ⟨hfc.differentiableAt.hasFDerivAt,?_⟩
        rw[hfc.fderiv];simp[hduk]}
       {simp only[qgP,dBlock,h1,h2,h3,h4,↓reduceIte]
        refine ⟨(hasFDerivAt_const _ x).differentiableAt.hasFDerivAt,?_⟩
        rw[(hasFDerivAt_const _ x).fderiv];simp}}}}
  set du0:ℂ:=Complex.ofReal (deriv Ru (x 0))*ep;set dv0:ℂ:=Complex.ofReal (deriv Rv (x 0))*eq;set du1:ℂ:=Complex.I*(vl:ℂ)*u x;set dv1:ℂ:=Complex.I*(q₁ : ℂ)*v x;set du2:ℂ:=Complex.I*(vm:ℂ)*u x;set dv2:ℂ:=Complex.I*(q₂ : ℂ)*v x;have hL0:mcL (fun y=>qhZ (qgP a b (u y) (v y))) 0 x = qhZ ((qgP a b (u x) (v x))ᴴ*dBlock du0 dv0):=by rw[mcL,hjQ 0 du0 dv0 hdu.1 hdv.1,qc3,<- qgo]
  have hL1:mcL (fun y=>qhZ (qgP a b (u y) (v y))) 1 x = qhZ ((qgP a b (u x) (v x))ᴴ*dBlock du1 dv1):=by rw[mcL,hjQ 1 du1 dv1 hdu.2.1 hdv.2.1,qc3,<- qgo]
  have hL2:mcL (fun y=>qhZ (qgP a b (u y) (v y))) 2 x = qhZ ((qgP a b (u x) (v x))ᴴ*dBlock du2 dv2):=by rw[mcL,hjQ 2 du2 dv2 hdu.2.2 hdv.2.2,qc3,<- qgo]
  unfold qhv;rw[hL0,hL1,hL2];simp only[qio];rw[<- qgo,<- qgo,<- qgp,<- qgo,qfj]
  have htX:∀ (U V hcX hc8 hc9 hcY hcZ hc7:ℂ),
      let M0:=(qgP a b U V)ᴴ*dBlock hcX hc8;let M1:=(qgP a b U V)ᴴ*dBlock hc9 hcY;let M2:=(qgP a b U V)ᴴ*dBlock hcZ hc7
      ((M0*M1-M1*M0)*M2).trace =
      let a0:=conj U*hcX+conj V*hc8;let b0:=-(conj U*conj hc8)+conj V*conj hcX;let c0:=-(V*hcX)+U*hc8;let d0:=V*conj hc8+U*conj hcX;let a1:=conj U*hc9+conj V*hcY;let b1:=-(conj U*conj hcY)+conj V*conj hc9;let c1:=-(V*hc9)+U*hcY;let d1:=V*conj hcY+U*conj hc9;let a2:=conj U*hcZ+conj V*hc7;let b2:=-(conj U*conj hc7)+conj V*conj hcZ;let c2:=-(V*hcZ)+U*hc7;let d2:=V*conj hc7+U*conj hcZ
      ((a0*a1+b0*c1-(a1*a0+b1*c0))*a2 + (a0*b1+b0*d1-(a1*b0+b1*d0))*c2) +
      ((c0*a1+d0*c1-(c1*a0+d1*c0))*b2 + (c0*b1+d0*d1-(c1*b0+d1*d0))*d2):=by
    intro U V hcX hc8 hc9 hcY hcZ hc7
    let blk (p q r s:ℂ):qin:=fun i j =>
      if i=a/\j=a then p
      else if i=a/\j=b then q
      else if i=b/\j=a then r
      else if i=b/\j=b then s
      else 0
    have hje:∀ f:Fin 4->ℂ,(∀ k:Fin 4,k≠a->k≠b->f k=0) →
        ∑ k:Fin 4,f k=f a+f b:=by
      intro f hf
      rw[<- Finset.sum_subset (Finset.subset_univ ({a,b}:Finset (Fin 4))) (fun k _ hk=>by
        simp only[Finset.mem_insert,fMS,not_or] at hk
        exact hf k hk.1 hk.2)]
      rw[Finset.sum_pair hab]
    have hM:∀ du' dv':ℂ,(qgP a b U V)ᴴ*dBlock du' dv' = blk (conj U*du'+conj V*dv')
            (-(conj U*conj dv')+conj V*conj du')
            (-(V*du')+U*dv')
            (V*conj dv'+U*conj du'):=by
      intro du' dv';ext i j
      rw[mA,hje _ (fun k hka hkb=>by
        simp[dBlock,hka,hkb])]
      by_cases hia:i=a<;>by_cases hib:i=b <;>
        by_cases hja:j=a<;>by_cases hjb:j=b <;>
        simp[qgP,dBlock,blk,Matrix.conjTranspose_apply,hia,hib,hja,hjb,Ne.symm,hab,hab.symm]<;>try ring
    have hj3:∀ p1 q1 r1 s1 p2 q2 r2 s2:ℂ,blk p1 q1 r1 s1*blk p2 q2 r2 s2 = blk (p1*p2+q1*r2) (p1*q2+q1*s2)
            (r1*p2+s1*r2) (r1*q2+s1*s2):=by
      intro p1 q1 r1 s1 p2 q2 r2 s2;ext i j;rw[mA,hje _ (fun k hka hkb=>by simp[blk,hka,hkb])]
      by_cases hia:i=a<;>by_cases hib:i=b <;>
        by_cases hja:j=a<;>by_cases hjb:j=b <;>
        simp[blk,hia,hib,hja,hjb,hab,hab.symm]
    have htL:∀ p1 q1 r1 s1 p2 q2 r2 s2:ℂ,blk p1 q1 r1 s1-blk p2 q2 r2 s2=blk (p1-p2) (q1-q2) (r1-r2) (s1-s2):=by
      intro p1 q1 r1 s1 p2 q2 r2 s2;ext i j;rw[mS]
      by_cases hia:i=a<;>by_cases hib:i=b <;>
        by_cases hja:j=a<;>by_cases hjb:j=b <;>
        simp[blk,hia,hib,hja,hjb,hab,hab.symm]
    have huU:∀ p q r s:ℂ,(blk p q r s).trace=p+s:=by
      intro p q r s;simp only[Matrix.trace,Matrix.diag];rw[hje _ (fun k hka hkb=>by simp[blk,hka,hkb])];simp[blk,hab.symm]
    dsimp only;rw[hM hcX hc8,hM hc9 hcY,hM hcZ hc7,hj3,hj3,htL,hj3,huU]
  rw[htX]
  have hsq':Ru (x 0)*deriv Ru (x 0)+Rv (x 0)*deriv Rv (x 0)=0:=by
    have h1:=((hRu.differentiable (by simp) (x 0)).hasDerivAt.pow 2).add
      ((hRv.differentiable (by simp) (x 0)).hasDerivAt.pow 2)
    have hcS:(Ru^2+Rv^2)=fun _=>(1:ℝ):=funext hZ;rw[hcS] at h1;have h0:=h1.unique (hasDerivAt_const (x 0) (1:ℝ));norm_num at h0;linarith
  have htF:=hZ (x 0);have hfU:u x=(Ru (x 0):ℂ)*ep:=rfl;have hjj:v x=(Rv (x 0):ℂ)*eq:=rfl;set r1:=Ru (x 0);set r2:=Rv (x 0);set dr1:=deriv Ru (x 0);set dr2:=deriv Rv (x 0)
  have hov :
      let U:=(r1:ℂ)*ep;let V:=(r2:ℂ)*eq;let hcX:=(dr1:ℂ)*ep;let hc8:=(dr2:ℂ)*eq;let hc9:=Complex.I*(vl:ℂ)*U;let hcY:=Complex.I*(q₁ : ℂ)*V;let hcZ:=Complex.I*(vm:ℂ)*U;let hc7:=Complex.I*(q₂ : ℂ)*V;let a0:=conj U*hcX+conj V*hc8;let b0:=-(conj U*conj hc8)+conj V*conj hcX;let c0:=-(V*hcX)+U*hc8;let d0:=V*conj hc8+U*conj hcX;let a1:=conj U*hc9+conj V*hcY;let b1:=-(conj U*conj hcY)+conj V*conj hc9;let c1:=-(V*hc9)+U*hcY;let d1:=V*conj hcY+U*conj hc9;let a2:=conj U*hcZ+conj V*hc7;let b2:=-(conj U*conj hc7)+conj V*conj hcZ;let c2:=-(V*hcZ)+U*hc7;let d2:=V*conj hc7+U*conj hcZ
      (((a0*a1+b0*c1-(a1*a0+b1*c0))*a2 + (a0*b1+b0*d1-(a1*b0+b1*d0))*c2) + ((c0*a1+d0*c1-(c1*a0+d1*c0))*b2 + (c0*b1+d0*d1-(c1*b0+d1*d0))*d2)) =
      (2*((vl*q₂ - vm*q₁ : ℤ):ℝ)*(2*r1*dr1):ℂ):=by
    dsimp only;simp only[map_mul,cSt,Complex.conj_I,map_intCast];have hI2:Complex.I^2=-1:=Complex.I_sq;have hhv:(r1:ℂ)^2+(r2:ℂ)^2=1:=by exact_mod_cast htF
    have hsqC':(r1:ℂ)*(dr1:ℂ)+(r2:ℂ)*(dr2:ℂ)=0:=by exact_mod_cast hsq'
    set α : ℂ:=ep*eq;set αc:ℂ:=conj ep*conj eq
    have hα : α * αc=1:=by
      calc ep*eq*(conj ep*conj eq)
          = (ep*conj ep)*(eq*conj eq):=by ring
        _=1*1:=by rw[hep_norm',heq_norm']
        _=1:=one_mul 1
    set s:ℂ:=(r1:ℂ)*(dr2:ℂ)-(r2:ℂ)*(dr1:ℂ);set A1:ℂ:=(vl:ℂ)*(r1:ℂ)^2+(q₁ : ℂ)*(r2:ℂ)^2;set B1:ℂ:=(q₁ : ℂ)-(vl:ℂ);set A2:ℂ:=(vm:ℂ)*(r1:ℂ)^2+(q₂ : ℂ)*(r2:ℂ)^2;set B2:ℂ:=(q₂ : ℂ)-(vm:ℂ);have ha0:(r1:ℂ)*conj ep*((dr1:ℂ)*ep) + (r2:ℂ)*conj eq*((dr2:ℂ)*eq)=0:=by linear_combination hsqC'+(r1:ℂ)*(dr1:ℂ)*hhe+(r2:ℂ)*(dr2:ℂ)*hg2
    have hd0:(r2:ℂ)*eq*((dr2:ℂ)*conj eq) + (r1:ℂ)*ep*((dr1:ℂ)*conj ep)=0:=by linear_combination hsqC'+(r1:ℂ)*(dr1:ℂ)*hep_norm'+(r2:ℂ)*(dr2:ℂ)*heq_norm'
    have hb0 : -((r1:ℂ)*conj ep*((dr2:ℂ)*conj eq)) + (r2:ℂ)*conj eq*((dr1:ℂ)*conj ep)=-s * αc:=by simp only[s,αc];ring
    have hc0 : -((r2:ℂ)*eq*((dr1:ℂ)*ep)) + (r1:ℂ)*ep*((dr2:ℂ)*eq)=s * α:=by simp only[s,α];ring
    have ha1:(r1:ℂ)*conj ep*(Complex.I*(vl:ℂ)*((r1:ℂ)*ep)) + (r2:ℂ)*conj eq*(Complex.I*(q₁ : ℂ)*((r2:ℂ)*eq))=Complex.I*A1:=by
      simp only[A1];linear_combination Complex.I*(vl:ℂ)*(r1:ℂ)^2*hhe + Complex.I*(q₁ : ℂ)*(r2:ℂ)^2*hg2
    have hd1:(r2:ℂ)*eq*(-Complex.I*(q₁ : ℂ)*((r2:ℂ)*conj eq)) + (r1:ℂ)*ep*(-Complex.I*(vl:ℂ)*((r1:ℂ)*conj ep))=-(Complex.I*A1):=by
      simp only[A1];linear_combination -Complex.I*(vl:ℂ)*(r1:ℂ)^2*hep_norm' - Complex.I*(q₁ : ℂ)*(r2:ℂ)^2*heq_norm'
    have hb1 : -((r1:ℂ)*conj ep*(-Complex.I*(q₁ : ℂ)*((r2:ℂ)*conj eq))) + (r2:ℂ)*conj eq*(-Complex.I*(vl:ℂ)*((r1:ℂ)*conj ep)) = Complex.I*B1*(r1:ℂ)*(r2:ℂ) * αc:=by simp only[B1,αc];ring
    have hc1 : -((r2:ℂ)*eq*(Complex.I*(vl:ℂ)*((r1:ℂ)*ep))) + (r1:ℂ)*ep*(Complex.I*(q₁ : ℂ)*((r2:ℂ)*eq)) = Complex.I*B1*(r1:ℂ)*(r2:ℂ) * α:=by simp only[B1,α];ring
    have ha2:(r1:ℂ)*conj ep*(Complex.I*(vm:ℂ)*((r1:ℂ)*ep)) + (r2:ℂ)*conj eq*(Complex.I*(q₂ : ℂ)*((r2:ℂ)*eq))=Complex.I*A2:=by
      simp only[A2];linear_combination Complex.I*(vm:ℂ)*(r1:ℂ)^2*hhe + Complex.I*(q₂ : ℂ)*(r2:ℂ)^2*hg2
    have hd2:(r2:ℂ)*eq*(-Complex.I*(q₂ : ℂ)*((r2:ℂ)*conj eq)) + (r1:ℂ)*ep*(-Complex.I*(vm:ℂ)*((r1:ℂ)*conj ep))=-(Complex.I*A2):=by
      simp only[A2];linear_combination -Complex.I*(vm:ℂ)*(r1:ℂ)^2*hep_norm' - Complex.I*(q₂ : ℂ)*(r2:ℂ)^2*heq_norm'
    have hb2 : -((r1:ℂ)*conj ep*(-Complex.I*(q₂ : ℂ)*((r2:ℂ)*conj eq))) + (r2:ℂ)*conj eq*(-Complex.I*(vm:ℂ)*((r1:ℂ)*conj ep)) = Complex.I*B2*(r1:ℂ)*(r2:ℂ) * αc:=by simp only[B2,αc];ring
    have hc2 : -((r2:ℂ)*eq*(Complex.I*(vm:ℂ)*((r1:ℂ)*ep))) + (r1:ℂ)*ep*(Complex.I*(q₂ : ℂ)*((r2:ℂ)*eq)) = Complex.I*B2*(r1:ℂ)*(r2:ℂ) * α:=by simp only[B2,α];ring
    rw[ha0,hb0,hc0,hd0,ha1,hb1,hc1,hd1,ha2,hb2,hc2,hd2]
    have hBA:B1*A2-A1*B2=-(((vl:ℂ)*(q₂ : ℂ)-(vm:ℂ)*(q₁ : ℂ))):=by
      simp only[A1,B1,A2,B2];linear_combination ((vm:ℂ)*(q₁ : ℂ)-(vl:ℂ)*(q₂ : ℂ))*hhv
    have hoJ:s*(r1:ℂ)*(r2:ℂ)=-((r1:ℂ)*(dr1:ℂ)):=by
      simp only[s];linear_combination (r1:ℂ)^2*hsqC'-(r1:ℂ)*(dr1:ℂ)*hhv
    have hef :
        ((-s * αc*(Complex.I*B1*(r1:ℂ)*(r2:ℂ) * α) - (0*0+Complex.I*B1*(r1:ℂ)*(r2:ℂ) * αc*(s * α)))*(Complex.I*A2) + (0*(Complex.I*B1*(r1:ℂ)*(r2:ℂ) * αc)+-s * αc*-(Complex.I*A1) - (Complex.I*A1*(-s * αc)+Complex.I*B1*(r1:ℂ)*(r2:ℂ) * αc*0)) * (Complex.I*B2*(r1:ℂ)*(r2:ℂ) * α)) +
        ((s * α * (Complex.I*A1)+0*(Complex.I*B1*(r1:ℂ)*(r2:ℂ) * α) - (Complex.I*B1*(r1:ℂ)*(r2:ℂ) * α * 0+-(Complex.I*A1)*(s * α))) * (Complex.I*B2*(r1:ℂ)*(r2:ℂ) * αc) + (s * α * (Complex.I*B1*(r1:ℂ)*(r2:ℂ) * αc)+0*-(Complex.I*A1) - (Complex.I*B1*(r1:ℂ)*(r2:ℂ) * α * (-s * αc)+-(Complex.I*A1)*0)) * -(Complex.I*A2)) =
        4*(s*(r1:ℂ)*(r2:ℂ))*(B1*A2-A1*B2):=by
      linear_combination (4*s*(r1:ℂ)*(r2:ℂ)*(A1*B2-B1*A2) * α * αc)*hI2 - 4*s*(r1:ℂ)*(r2:ℂ)*(A1*B2-B1*A2)*hα
    have hvJ :
        ((0*(Complex.I*A1)+-s * αc*(Complex.I*B1*(r1:ℂ)*(r2:ℂ) * α) - (Complex.I*A1*0+Complex.I*B1*(r1:ℂ)*(r2:ℂ) * αc*(s * α)))*(Complex.I*A2) + (0*(Complex.I*B1*(r1:ℂ)*(r2:ℂ) * αc)+-s * αc*-(Complex.I*A1) - (Complex.I*A1*(-s * αc)+Complex.I*B1*(r1:ℂ)*(r2:ℂ) * αc*0)) * (Complex.I*B2*(r1:ℂ)*(r2:ℂ) * α)) +
        ((s * α * (Complex.I*A1)+0*(Complex.I*B1*(r1:ℂ)*(r2:ℂ) * α) - (Complex.I*B1*(r1:ℂ)*(r2:ℂ) * α * 0+-(Complex.I*A1)*(s * α))) * (Complex.I*B2*(r1:ℂ)*(r2:ℂ) * αc) + (s * α * (Complex.I*B1*(r1:ℂ)*(r2:ℂ) * αc)+0*-(Complex.I*A1) - (Complex.I*B1*(r1:ℂ)*(r2:ℂ) * α * (-s * αc)+-(Complex.I*A1)*0)) * -(Complex.I*A2)) =
        4*(s*(r1:ℂ)*(r2:ℂ))*(B1*A2-A1*B2):=by
      linear_combination hef
    rw[hvJ,hoJ,hBA];push_cast;ring
  dsimp only[du0,dv0,du1,dv1,du2,dv2];rw[show u x=(r1:ℂ)*ep from hfU,show v x=(r2:ℂ)*eq from hjj,hov];simp[oRe];ring
lemma qdw (a b:Fin 4) (hab:a≠b)
 (Ru Rv:ℝ->ℝ) (hRu:ContDiff ℝ ∞ Ru) (hRv:ContDiff ℝ ∞ Rv)
 (hZ:∀ θ,(Ru θ)^2+(Rv θ)^2=1)
 (vl vm q₁ q₂ : ℤ) :
 qip (fun x=>qhZ (qgP a b ((Ru (x 0):ℂ)*exp (Complex.I*((vl:ℝ)*x 1+(vm:ℝ)*x 2))) ((Rv (x 0):ℂ)*exp (Complex.I*((q₁ : ℝ)*x 1+(q₂ : ℝ)*x 2))))) =
 ((vl*q₂ - vm*q₁ : ℤ):ℝ)*((Ru (pi/2))^2-(Ru 0)^2)*(16*pi^2):=by
 unfold qip
 have hpt:∀ θ va vb:ℝ,qhv (fun x=>qhZ (qgP a b ((Ru (x 0):ℂ)*exp (Complex.I*((vl:ℝ)*x 1+(vm:ℝ)*x 2))) ((Rv (x 0):ℂ)*exp (Complex.I*((q₁ : ℝ)*x 1+(q₂ : ℝ)*x 2))))) ![θ,va,vb] = 4*((vl*q₂ - vm*q₁ : ℤ):ℝ)*(2*Ru θ * deriv Ru θ):=fun θ va vb =>
  qbl a b hab Ru Rv hRu hRv hZ vl vm q₁ q₂ ![θ,va,vb]
 simp_rw [hpt,intervalIntegral.integral_const,sub_zero,smul_eq_mul];have hvI:∀ θ : ℝ,(2*pi)*((2*pi)*(4*((vl*q₂ - vm*q₁ : ℤ):ℝ)*(2*Ru θ * deriv Ru θ))) = (((vl*q₂ - vm*q₁ : ℤ):ℝ)*(16*pi^2))*(2*Ru θ * deriv Ru θ):=by intro θ;ring
 simp_rw [hvI,intervalIntegral.integral_const_mul]
 have hd:∀ θ∈uIcc (0:ℝ) (pi/2),HasDerivAt (fun t=>Ru t^2) (2*Ru θ * deriv Ru θ) θ:=by
  intro θ _;have h1:=(hRu.differentiable (by simp) θ).hasDerivAt
  have h:HasDerivAt (fun t=>Ru t*Ru t) (deriv Ru θ * Ru θ + Ru θ * deriv Ru θ) θ:=
   h1.mul h1
  have hE:(fun t=>Ru t*Ru t)=fun t=>Ru t^2:=by ext t;ring
  rw[hE] at h;have hY:deriv Ru θ * Ru θ + Ru θ * deriv Ru θ = 2*Ru θ * deriv Ru θ:=by ring
  rwa [hY] at h
 have hgX:IntervalIntegrable (fun θ=>2*Ru θ * deriv Ru θ) volume 0 (pi/2):=
  ((cK.mul hRu.continuous).mul (hRu.continuous_deriv (by simp))).intervalIntegrable _ _
 rw[iD hd hgX];ring
def qiI (x:Fin 3->ℝ):Fin 2->ℂ:=
 ![(cos (x 0):ℂ)*exp (Complex.I*(x 1:ℂ)),(sin (x 0):ℂ)*exp (Complex.I*(x 2:ℂ))]
def qh0 (x:Fin 3->ℝ):Fin 4->ℝ:=
 ![cos (x 0)*cos (x 1),cos (x 0)*sin (x 1),sin (x 0)*cos (x 2),sin (x 0)*sin (x 2)]
lemma qfS (x:Fin 3->ℝ) :
 normSq (qiI x 0)+normSq (qiI x 1)=1:=by
 have hbN:∀ φ : ℝ,normSq (exp (Complex.I*(φ : ℂ)))=1:=by
  intro φ;rw[mul_comm,cN,eR,eI];simpa[sq] using cQ2 φ
 simp only[qiI,cZ,cO,map_mul,nR,hbN,mul_one];simpa[sq] using cQ2 (x 0)
lemma qeD:ContDiff ℝ ∞ qiI:=by
 have hbH:∀ k:Fin 3,ContDiff ℝ ∞ (fun y:Fin 3->ℝ=>y k):=
  fun k=>(p3 k).contDiff
 rw[dP];intro i;fin_cases i
 {exact (oR.comp (rK.comp (hbH 0))).mul
   (Complex.contDiff_exp.comp (dK.mul (oR.comp (hbH 1))))}
 {exact (oR.comp (rS.comp (hbH 0))).mul
   (Complex.contDiff_exp.comp (dK.mul (oR.comp (hbH 2))))}
lemma hopf_per1 (x:Fin 3->ℝ):qiI (x+(2*pi)•Pi.single 1 1)=qiI x:=by
 have h0:(x+(2*pi)•(Pi.single 1 1:Fin 3->ℝ)) 0=x 0:=by simp
 have h1:(x+(2*pi)•(Pi.single 1 1:Fin 3->ℝ)) 1=x 1+2*pi:=by simp
 have h2:(x+(2*pi)•(Pi.single 1 1:Fin 3->ℝ)) 2=x 2:=by simp
 ext i
 match i with
 | ⟨0,_⟩ =>
  change (cos ((x+(2*pi)•(Pi.single 1 1:Fin 3->ℝ)) 0):ℂ) * exp (Complex.I*(((x+(2*pi)•(Pi.single 1 1:Fin 3->ℝ)) 1:ℝ):ℂ)) = (cos (x 0):ℂ)*exp (Complex.I*(x 1:ℂ));rw[h0,h1,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_add,eA]
  have hjC:exp (Complex.I*(2*(pi:ℂ)))=1:=by
   have:Complex.I*(2*(pi:ℂ))=2*(pi:ℂ)*Complex.I:=by ring
   rw[this];exact e2P
  rw[hjC,mul_one]
 | ⟨1,_⟩ =>
  change (sin ((x+(2*pi)•(Pi.single 1 1:Fin 3->ℝ)) 0):ℂ) * exp (Complex.I*(((x+(2*pi)•(Pi.single 1 1:Fin 3->ℝ)) 2:ℝ):ℂ)) = (sin (x 0):ℂ)*exp (Complex.I*(x 2:ℂ));rw[h0,h2]
lemma hopf_per2 (x:Fin 3->ℝ):qiI (x+(2*pi)•Pi.single 2 1)=qiI x:=by
 have h0:(x+(2*pi)•(Pi.single 2 1:Fin 3->ℝ)) 0=x 0:=by simp
 have h1:(x+(2*pi)•(Pi.single 2 1:Fin 3->ℝ)) 1=x 1:=by simp
 have h2:(x+(2*pi)•(Pi.single 2 1:Fin 3->ℝ)) 2=x 2+2*pi:=by simp
 ext i
 match i with
 | ⟨0,_⟩ =>
  change (cos ((x+(2*pi)•(Pi.single 2 1:Fin 3->ℝ)) 0):ℂ) * exp (Complex.I*(((x+(2*pi)•(Pi.single 2 1:Fin 3->ℝ)) 1:ℝ):ℂ)) = (cos (x 0):ℂ)*exp (Complex.I*(x 1:ℂ));rw[h0,h1]
 | ⟨1,_⟩ =>
  change (sin ((x+(2*pi)•(Pi.single 2 1:Fin 3->ℝ)) 0):ℂ) * exp (Complex.I*(((x+(2*pi)•(Pi.single 2 1:Fin 3->ℝ)) 2:ℝ):ℂ)) = (sin (x 0):ℂ)*exp (Complex.I*(x 2:ℂ));rw[h0,h2,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_add,eA]
  have hjC:exp (Complex.I*(2*(pi:ℂ)))=1:=by
   have:Complex.I*(2*(pi:ℂ))=2*(pi:ℂ)*Complex.I:=by ring
   rw[this];exact e2P
  rw[hjC,mul_one]
lemma qbE {m:ℕ} {F:(Fin 2->ℂ)->Mat m}
 (hcd:∀ z:Fin 2->ℂ,normSq (z 0)+normSq (z 1)=1 → ∀ r c,ContDiffAt ℝ ∞ (fun w=>F w r c) z)
 (hbF:∀ z:Fin 2->ℂ,normSq (z 0)+normSq (z 1)=1->(F z)ᵀ*F z=1) :
 IsHopfMat (fun x=>F (qiI x)) where
 smooth r c:=dA.mpr fun x =>
  (hcd (qiI x) (qfS x) r c).comp x qeD.contDiffAt
 orth x:=hbF (qiI x) (qfS x)
 per1 x:=by rw[hopf_per1]
 per2 x:=by rw[hopf_per2]
 pole0 va vb:=by
  ext r c
  have hsm:ContDiff ℝ ∞ (fun y=>F (qiI y) r c):=dA.mpr fun x =>
   (hcd (qiI x) (qfS x) r c).comp x qeD.contDiffAt
  rw[pdMat,qb2 2 hsm ![0,va,vb]];have hcS:(fun t:ℝ=>F (qiI (Function.update (![0,va,vb]:Fin 3->ℝ) 2 t)) r c) = fun _=>F ![(1:ℂ)*exp (Complex.I*(va:ℂ)),0] r c:=by ext t;congr 2;ext i;fin_cases i<;>simp[qiI]
  rw[hcS,deriv_const];rfl
 polePi2 va vb:=by
  ext r c
  have hsm:ContDiff ℝ ∞ (fun y=>F (qiI y) r c):=dA.mpr fun x =>
   (hcd (qiI x) (qfS x) r c).comp x qeD.contDiffAt
  rw[pdMat,qb2 1 hsm ![pi/2,va,vb]];have hcS:(fun t:ℝ=>F (qiI (Function.update (![pi/2,va,vb]:Fin 3->ℝ) 1 t)) r c) = fun _=>F ![0,(1:ℂ)*exp (Complex.I*(vb:ℂ))] r c:=by ext t;congr 2;ext i;fin_cases i<;>simp[qiI]
  rw[hcS,deriv_const];rfl
lemma qA {m:ℕ} {H:ℝ × (Fin 2->ℂ)->Mat m}
 (hcd:∀ t:ℝ,∀ z:Fin 2->ℂ,normSq (z 0)+normSq (z 1)=1 → ∀ r c,ContDiffAt ℝ ∞ (fun p:ℝ × (Fin 2->ℂ)=>H p r c) (t,z))
 (hbF:∀ t:ℝ,∀ z:Fin 2->ℂ,normSq (z 0)+normSq (z 1)=1 → (H (t,z))ᵀ*H (t,z)=1) :
 IsHopfHomotopy (fun x:Fin 4->ℝ=>H (x 0,qiI (Fin.tail x))):=by
 have hrd:ContDiff ℝ ∞ (fun x:Fin 4->ℝ=>(x 0,qiI (Fin.tail x))):=by
  have h0:ContDiff ℝ ∞ (fun x:Fin 4->ℝ=>x 0):=
   (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) 0).contDiff
  have ht:ContDiff ℝ ∞ (fun x:Fin 4->ℝ=>Fin.tail x):=by
   rw[dP];intro i;exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 4=>ℝ) i.succ).contDiff
  exact h0.prodMk (qeD.comp ht)
 have hsm:SmoothMat (fun x:Fin 4->ℝ=>H (x 0,qiI (Fin.tail x))):=fun r c =>
  dA.mpr fun x =>
   cD (g:=fun p:ℝ × (Fin 2->ℂ)=>H p r c)
    (f:=fun y:Fin 4->ℝ=>(y 0,qiI (Fin.tail y))) x
    (hcd (x 0) (qiI (Fin.tail x)) (qfS _) r c) hrd.contDiffAt
 refine ⟨hsm,fun x=>hbF (x 0) (qiI (Fin.tail x)) (qfS _),?_,?_,?_,?_⟩
 {intro x
  have h1:(x+(2*pi)•(Pi.single 2 1:Fin 4->ℝ)) 0=x 0:=by simp
  have h2:Fin.tail (x+(2*pi)•(Pi.single 2 1:Fin 4->ℝ)) = Fin.tail x+(2*pi)•(Pi.single 1 1:Fin 3->ℝ):=by ext i;fin_cases i<;>simp[Fin.tail]
  rw[h1,h2,hopf_per1]}
 {intro x
  have h1:(x+(2*pi)•(Pi.single 3 1:Fin 4->ℝ)) 0=x 0:=by simp
  have h2:Fin.tail (x+(2*pi)•(Pi.single 3 1:Fin 4->ℝ)) = Fin.tail x+(2*pi)•(Pi.single 2 1:Fin 3->ℝ):=by ext i;fin_cases i<;>simp[Fin.tail]
  rw[h1,h2,hopf_per2]}
 {intro t va vb
  ext r c;rw[pdMat,qb2 3 (hsm r c) ![t,0,va,vb]];have hcS:(fun s:ℝ=>H ((Function.update (![t,0,va,vb]:Fin 4->ℝ) 3 s) 0,qiI (Fin.tail (Function.update (![t,0,va,vb]:Fin 4->ℝ) 3 s))) r c) = fun _=>H (t,![(1:ℂ)*exp (Complex.I*(va:ℂ)),0]) r c:=by ext s;congr 2;ext i;fin_cases i<;>simp[qiI,Fin.tail]
  rw[hcS,deriv_const];rfl}
 {intro t va vb
  ext r c;rw[pdMat,qb2 2 (hsm r c) ![t,pi/2,va,vb]];have hcS:(fun s:ℝ=>H ((Function.update (![t,pi/2,va,vb]:Fin 4->ℝ) 2 s) 0,qiI (Fin.tail (Function.update (![t,pi/2,va,vb]:Fin 4->ℝ) 2 s))) r c) = fun _=>H (t,![0,(1:ℂ)*exp (Complex.I*(vb:ℂ))]) r c:=by ext s;congr 2;ext i;fin_cases i<;>simp[qiI,Fin.tail]
  rw[hcS,deriv_const];rfl}
def qgQ (q:Fin 4->ℝ):Mat 4:=
 !![q 0,-q 1,-q 2,-q 3;q 1,q 0,-q 3,q 2;q 2,q 3,q 0,-q 1;q 3,-q 2,q 1,q 0]
def qgq (q:Fin 4->ℝ):Mat 4:=
 !![q 0,-q 1,-q 2,-q 3;q 1,q 0,q 3,-q 2;q 2,-q 3,q 0,q 1;q 3,q 2,-q 1,q 0]
def qiq (q:Fin 4->ℝ):Fin 4->ℝ:=![q 0,-q 1,-q 2,-q 3]
def qhw (q:Fin 4->ℝ):Mat 3:=
 fun i j=>(qgQ q*qgq (qiq q)) i.succ j.succ
def embed4to8 (M:Mat 4):qiH:=
 fun i j =>
  if hi:i.val < 4 then
   if hj:j.val < 4 then M ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0
  else if i=j then 1 else 0
def qgR (M:Mat 3):qiH:=
 fun i j =>
  if hi:1<=i.val/\i.val < 4 then
   if hj:1<=j.val/\j.val < 4 then M ⟨i.val-1,by omega⟩ ⟨j.val-1,by omega⟩ else 0
  else if i=j then 1 else 0
lemma qeE (A B:Mat 4):embed4to8 (A*B)=embed4to8 A*embed4to8 B:=by
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[embed4to8,mA,f4,f8]
lemma qbF (A:Mat 4):(embed4to8 A)ᵀ=embed4to8 Aᵀ:=by ext i j;fin_cases i<;>fin_cases j<;>simp[embed4to8]
lemma qeF:embed4to8 1=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[embed4to8]
lemma qd {q:Fin 4->ℝ} (hq : ∑ i:Fin 4,(q i)^2=1) :
 qgR (qhw q)=embed4to8 (qgQ q*qgq (qiq q)):=by
 have hbv:q 0^2+q 1^2+q 2^2+q 3^2=1:=by simpa[f4] using hq
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[qgR,embed4to8,qhw,qgQ,qgq,qiq,mA,f4]<;>(first | ring1 | linarith)
lemma qd0 {q:Fin 4->ℝ} (hq : ∑ i:Fin 4,(q i)^2=1) :
 (qgQ q)ᵀ*qgQ q=1:=by
 have hbv:q 0^2+q 1^2+q 2^2+q 3^2=1:=by simpa[f4] using hq
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[qgQ,mA,f4]<;>(first | ring1 | linarith)
lemma qdx {q:Fin 4->ℝ} (hq : ∑ i:Fin 4,(q i)^2=1) :
 (qgq q)ᵀ*qgq q=1:=by
 have hbv:q 0^2+q 1^2+q 2^2+q 3^2=1:=by simpa[f4] using hq
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[qgq,mA,f4]<;>(first | ring1 | linarith)
lemma qi (u v:ℂ) :
 embed4to8 (qgq ![u.re,u.im,v.re,v.im])=qhZ (qgP 0 1 u v):=by
 ext i j;fin_cases i<;>fin_cases j<;>simp[embed4to8,qgq,qhZ,qgP]
def qiJ:qiH:=embed4to8 (Matrix.diagonal ![1,-1,-1,-1])
lemma qgS:qiJᵀ*qiJ=1:=by
 ext i j;fin_cases i<;>fin_cases j <;>
  simp[qiJ,embed4to8,mA,f8]
lemma qg (q:Fin 4->ℝ) :
 embed4to8 (qgQ q)=qiJ*embed4to8 (qgq (qiq q))*qiJ:=by
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[qiJ,embed4to8,qgQ,qgq,qiq,mA,f8]
lemma qcB {F:(Fin 3->ℝ)->Mat 4} (x:Fin 3->ℝ) :
 qhv (fun y=>embed4to8 (F y)) x=qhv F x:=by
 let pad4 (A:Mat 4):qiH:=fun i j =>
  if hi:i.val < 4 then if hj:j.val < 4 then A ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0 else 0
 have hiD:∀ A B:Mat 4,pad4 A*pad4 B=pad4 (A*B):=by
  intro A B;ext i j;rw[mA]
  by_cases hi:i.val < 4<;>by_cases hj:j.val < 4 <;>
   simp[pad4,hi,hj,mA,f8,f4]
 have hjm:∀ A B:Mat 4,pad4 A-pad4 B=pad4 (A-B):=by
  intro A B;ext i j;rw[mS]
  by_cases hi:i.val < 4<;>by_cases hj:j.val < 4<;>simp[pad4,hi,hj]
 have hpd:∀ k:Fin 3,pdMat k (fun y=>embed4to8 (F y)) x=pad4 (pdMat k F x):=by
  intro k;ext i j
  by_cases hi:i.val < 4<;>by_cases hj:j.val < 4 <;>
   simp[pdMat,embed4to8,pad4,hi,hj,qhc]
 have hL:∀ k:Fin 3,mcL (fun y=>embed4to8 (F y)) k x=pad4 (mcL F k x):=by
  intro k;ext i j;unfold mcL;rw[hpd,mA]
  by_cases hi:i.val < 4<;>by_cases hj:j.val < 4 <;>
   simp[mA,mT,pad4,embed4to8,hi,hj,f8,f4]
 unfold qhv;rw[hL 0,hL 1,hL 2];simp only[qio,hiD,hjm];simp[Matrix.trace,Matrix.diag,f8,f4,pad4]
lemma qcC {F:(Fin 3->ℝ)->Mat 3} (x:Fin 3->ℝ) :
 qhv (fun y=>qgR (F y)) x=qhv F x:=by
 let pad3 (A:Mat 3):qiH:=fun i j =>
  if hi:1<=i.val/\i.val < 4 then
   if hj:1<=j.val/\j.val < 4 then A ⟨i.val-1,by omega⟩ ⟨j.val-1,by omega⟩ else 0
  else 0
 have hiD:∀ A B:Mat 3,pad3 A*pad3 B=pad3 (A*B):=by
  intro A B;ext i j;rw[mA]
  by_cases hi:1<=i.val/\i.val < 4<;>by_cases hj:1<=j.val/\j.val < 4 <;>
   simp[pad3,hi,hj,mA,f8,f3]
 have hjm:∀ A B:Mat 3,pad3 A-pad3 B=pad3 (A-B):=by
  intro A B;ext i j;rw[mS]
  by_cases hi:1<=i.val/\i.val < 4<;>by_cases hj:1<=j.val/\j.val < 4<;>simp[pad3,hi,hj]
 have hpd:∀ k:Fin 3,pdMat k (fun y=>qgR (F y)) x=pad3 (pdMat k F x):=by
  intro k;ext i j
  by_cases hi:1<=i.val/\i.val < 4<;>by_cases hj:1<=j.val/\j.val < 4 <;>
   simp[pdMat,qgR,pad3,hi,hj,qhc]
 have hL:∀ k:Fin 3,mcL (fun y=>qgR (F y)) k x=pad3 (mcL F k x):=by
  intro k;ext i j;unfold mcL;rw[hpd,mA]
  by_cases hi:1<=i.val/\i.val < 4<;>by_cases hj:1<=j.val/\j.val < 4 <;>
   simp[mA,mT,pad3,qgR,hi,hj,f8,f3]
 unfold qhv;rw[hL 0,hL 1,hL 2];simp only[qio,hiD,hjm];simp[Matrix.trace,Matrix.diag,f8,f3,pad3]
lemma qeG (x:Fin 3->ℝ) : ∑ i:Fin 4,(qh0 x i)^2=1:=by
 simp[qh0,f4];have h0:=cQ2 (x 0);have h1:=cQ2 (x 1);have h2:=cQ2 (x 2);nlinarith
lemma qd1 (x:Fin 3->ℝ) :
 qh0 x=![(qiI x 0).re,(qiI x 0).im,(qiI x 1).re,(qiI x 1).im]:=by
 have hre:∀ a:ℝ,(exp (Complex.I*(a:ℂ))).re=cos a:=by intro a;rw[mul_comm,eR]
 have him:∀ a:ℝ,(exp (Complex.I*(a:ℂ))).im=sin a:=by intro a;rw[mul_comm,eI]
 ext i;fin_cases i
 {change cos (x 0)*cos (x 1) =
   ((cos (x 0):ℂ)*exp (Complex.I*(x 1:ℂ))).re
  rw[cMR,oRe,oIm,hre];ring}
 {change cos (x 0)*sin (x 1) =
   ((cos (x 0):ℂ)*exp (Complex.I*(x 1:ℂ))).im
  rw[cMI,oRe,oIm,him];ring}
 {change sin (x 0)*cos (x 2) =
   ((sin (x 0):ℂ)*exp (Complex.I*(x 2:ℂ))).re
  rw[cMR,oRe,oIm,hre];ring}
 {change sin (x 0)*sin (x 2) =
   ((sin (x 0):ℂ)*exp (Complex.I*(x 2:ℂ))).im
  rw[cMI,oRe,oIm,him];ring}
lemma qB :
 qip (fun x=>embed4to8 (qgq (qiq (qh0 x))))=16*pi^2:=by
 have hE:(fun x:Fin 3->ℝ=>embed4to8 (qgq (qiq (qh0 x)))) = fun x=>qhZ (qgP 0 1 ((cos (x 0):ℂ)*exp (Complex.I*(((-1:ℤ):ℝ)*(x 1:ℂ)+((0:ℤ):ℝ)*(x 2:ℂ)))) (((-sin (x 0):ℝ):ℂ)*exp (Complex.I*(((0:ℤ):ℝ)*(x 1:ℂ)+((1:ℤ):ℝ)*(x 2:ℂ))))):=by
  ext x;rw[<- qi];congr 2;ext i;have hre:∀ a:ℝ,(exp (Complex.I*(a:ℂ))).re=cos a:=by intro a;rw[mul_comm,eR]
  have him:∀ a:ℝ,(exp (Complex.I*(a:ℂ))).im=sin a:=by intro a;rw[mul_comm,eI]
  have hmD:Complex.I*(((-1:ℤ):ℝ)*(x 1:ℂ)+((0:ℤ):ℝ)*(x 2:ℂ)) = Complex.I*((-x 1:ℝ):ℂ):=by push_cast;ring
  have hng:Complex.I*(((0:ℤ):ℝ)*(x 1:ℂ)+((1:ℤ):ℝ)*(x 2:ℂ)) = Complex.I*(x 2:ℂ):=by push_cast;ring
  fin_cases i
  {change cos (x 0)*cos (x 1) =
    ((cos (x 0):ℂ)*exp _).re
   rw[hmD,cMR,oRe,oIm,hre,Real.cos_neg];ring}
  {change -(cos (x 0)*sin (x 1)) =
    ((cos (x 0):ℂ)*exp _).im
   rw[hmD,cMI,oRe,oIm,him,Real.sin_neg];ring}
  {change -(sin (x 0)*cos (x 2)) =
    (((-sin (x 0):ℝ):ℂ)*exp _).re
   rw[hng,cMR,oRe,oIm,hre];ring}
  {change -(sin (x 0)*sin (x 2)) =
    (((-sin (x 0):ℝ):ℂ)*exp _).im
   rw[hng,cMI,oRe,oIm,him];ring}
 rw[hE]
 have h:=qdw 0 1 (by decide) cos (fun θ=>-sin θ)
  rK rS.neg
  (fun θ=>by simp[cQ2]) (-1) 0 0 1
 rw[cP2,Real.cos_zero] at h;rw[h];push_cast;ring
lemma SmoothMat.embed4to8 {n:ℕ} {F:(Fin n->ℝ)->Mat 4} (hF:SmoothMat F) :
 SmoothMat (fun x=>P.C.embed4to8 (F x)):=by
 intro i j
 by_cases hi:i.val < 4<;>by_cases hj:j.val < 4
 {simp only[P.C.embed4to8,hi,hj,↓reduceDIte];exact hF ⟨i.val,hi⟩ ⟨j.val,hj⟩}
 {simp only[P.C.embed4to8,hi,hj,↓reduceDIte];exact dK}
 {simp only[P.C.embed4to8,hi,↓reduceDIte];exact dK}
 {simp only[P.C.embed4to8,hi,↓reduceDIte];exact dK}
lemma qb5 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {q:E->Fin 4->ℝ} (hq:∀ i:Fin 4,ContDiff ℝ ∞ (fun x=>q x i)) (r c:Fin 4) :
 ContDiff ℝ ∞ (fun x=>qgQ (q x) r c):=by
 fin_cases r<;>fin_cases c
 {exact hq 0}
 {exact (hq 1).neg}
 {exact (hq 2).neg}
 {exact (hq 3).neg}
 {exact hq 1}
 {exact hq 0}
 {exact (hq 3).neg}
 {exact hq 2}
 {exact hq 2}
 {exact hq 3}
 {exact hq 0}
 {exact (hq 1).neg}
 {exact hq 3}
 {exact (hq 2).neg}
 {exact hq 1}
 {exact hq 0}
lemma qbG {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {q:E->Fin 4->ℝ} (hq:∀ i:Fin 4,ContDiff ℝ ∞ (fun x=>q x i)) (r c:Fin 4) :
 ContDiff ℝ ∞ (fun x=>qgq (q x) r c):=by
 fin_cases r<;>fin_cases c
 {exact hq 0}
 {exact (hq 1).neg}
 {exact (hq 2).neg}
 {exact (hq 3).neg}
 {exact hq 1}
 {exact hq 0}
 {exact hq 3}
 {exact (hq 2).neg}
 {exact hq 2}
 {exact (hq 3).neg}
 {exact hq 0}
 {exact hq 1}
 {exact hq 3}
 {exact hq 2}
 {exact (hq 1).neg}
 {exact hq 0}
lemma qd2 {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {q:E->Fin 4->ℝ} (hq:∀ i:Fin 4,ContDiff ℝ ∞ (fun x=>q x i)) (i:Fin 4) :
 ContDiff ℝ ∞ (fun x=>qiq (q x) i):=by
 fin_cases i
 {exact hq 0}
 {exact (hq 1).neg}
 {exact (hq 2).neg}
 {exact (hq 3).neg}
lemma qgr :
 qip (fun x=>embed4to8 (qgQ (qh0 x)))=16*pi^2:=by
 have hq:∀ i:Fin 4,ContDiff ℝ ∞ (fun x:Fin 3->ℝ=>qh0 x i):=by
  have hbH:∀ k:Fin 3,ContDiff ℝ ∞ (fun y:Fin 3->ℝ=>y k):=
   fun k=>(p3 k).contDiff
  intro i;fin_cases i
  {exact (rK.comp (hbH 0)).mul (rK.comp (hbH 1))}
  {exact (rK.comp (hbH 0)).mul (rS.comp (hbH 1))}
  {exact (rS.comp (hbH 0)).mul (rK.comp (hbH 2))}
  {exact (rS.comp (hbH 0)).mul (rS.comp (hbH 2))}
 have htg:SmoothMat (fun x=>qgq (qiq (qh0 x))):=
  qbG (qd2 hq)
 have hmA:SmoothMat (fun x=>embed4to8 (qgq (qiq (qh0 x)))):=
  htg.embed4to8
 have hE:(fun x=>embed4to8 (qgQ (qh0 x))) = fun x=>qiJ*(embed4to8 (qgq (qiq (qh0 x)))*qiJ):=by ext x;rw[qg,mC]
 rw[hE,qbk qiJ qgS (F:=fun x=>embed4to8 (qgq (qiq (qh0 x)))*qiJ) (hmA.mul (fun _ _=>dK)),q6 qiJ qgS hmA,qB]
lemma qfT :
 qip (fun x=>qgR (qhw (qh0 x)))=32*pi^2:=by
 have hE:(fun x=>qgR (qhw (qh0 x))) = fun x=>embed4to8 (qgQ (qh0 x))*embed4to8 (qgq (qiq (qh0 x))):=by
  ext x;rw[qd (qeG x),qeE]
 rw[hE]
 have hz0:ContDiff ℝ ∞ (fun w:Fin 2->ℂ=>w 0):=
  (pC 0).contDiff
 have hz1:ContDiff ℝ ∞ (fun w:Fin 2->ℂ=>w 1):=
  (pC 1).contDiff
 have hqC:∀ i:Fin 4,ContDiff ℝ ∞ (fun w:Fin 2->ℂ=>![(w 0).re,(w 0).im,(w 1).re,(w 1).im] i):=by
  intro i;fin_cases i
  {exact rM.comp hz0}
  {exact iM.comp hz0}
  {exact rM.comp hz1}
  {exact iM.comp hz1}
 have hxG:IsHopfMat (fun x=>embed4to8 (qgQ ![(qiI x 0).re,(qiI x 0).im,(qiI x 1).re,(qiI x 1).im])):=by
  refine qbE
   (F:=fun z:Fin 2->ℂ=>embed4to8 (qgQ ![(z 0).re,(z 0).im,(z 1).re,(z 1).im])) ?_ ?_
  {intro z _ r c
   by_cases hr:r.val < 4<;>by_cases hc:c.val < 4 <;>
    simp only[embed4to8,hr,hc,↓reduceDIte]
   {exact (qb5 hqC ⟨r.val,hr⟩ ⟨c.val,hc⟩).contDiffAt}
   {exact dK.contDiffAt}
   {exact dK.contDiffAt}
   {exact dK.contDiffAt}}
  {intro z hz;rw[qbF,<- qeE,qd0,qeF];simp[f4];simp only[cN] at hz;nlinarith}
 have hts:IsHopfMat (fun x=>embed4to8 (qgq (qiq ![(qiI x 0).re,(qiI x 0).im,(qiI x 1).re,(qiI x 1).im]))):=by
  refine qbE
   (F:=fun z:Fin 2->ℂ=>embed4to8 (qgq (qiq ![(z 0).re,(z 0).im,(z 1).re,(z 1).im]))) ?_ ?_
  {intro z _ r c
   by_cases hr:r.val < 4<;>by_cases hc:c.val < 4 <;>
    simp only[embed4to8,hr,hc,↓reduceDIte]
   {exact (qbG (qd2 hqC) ⟨r.val,hr⟩ ⟨c.val,hc⟩).contDiffAt}
   {exact dK.contDiffAt}
   {exact dK.contDiffAt}
   {exact dK.contDiffAt}}
  {intro z hz;rw[qbF,<- qeE,qdx,qeF];simp[f4,qiq];simp only[cN] at hz;nlinarith}
 have hqr:IsHopfMat (fun x=>embed4to8 (qgQ (qh0 x))):=by simpa[qd1] using hxG
 have hrS:IsHopfMat (fun x=>embed4to8 (qgq (qiq (qh0 x)))):=by simpa[qd1] using hts
 rw[qgO hqr hrS,qgr,qB];ring
end P.C
noncomputable section
namespace P.R
open P
open scoped Manifold ContDiff Topology Matrix Classical
open Set hiding pi
open MeasureTheory OMA.S_mo_58793 P.L P.B
 P.T P.D P.C
def qiK (u v:Fin 8->ℝ):ℝ:=∑ i:Fin 8,u i*v i
lemma qgT (u v:Fin 8->ℝ):qiK u v=qiK v u:=by simp only[qiK,mul_comm]
lemma qeH (vj vk v:Fin 8->ℝ):qiK (vj+vk) v=qiK vj v+qiK vk v:=by simp only[qiK,Pi.add_apply,add_mul,Finset.sum_add_distrib]
lemma qd3 (u v₁ v₂ : Fin 8->ℝ):qiK u (v₁ + v₂)=qiK u v₁ + qiK u v₂:=by rw[qgT,qeH,qgT v₁,qgT v₂]
lemma qeI (vj vk v:Fin 8->ℝ):qiK (vj-vk) v=qiK vj v-qiK vk v:=by simp only[qiK,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]
lemma qd4 (c:ℝ) (u v:Fin 8->ℝ):qiK (c•u) v=c*qiK u v:=by simp only[qiK,Pi.smul_apply,smul_eq_mul,mul_assoc,fML]
lemma qdy (c:ℝ) (u v:Fin 8->ℝ):qiK u (c•v)=c*qiK u v:=by rw[qgT,qd4,qgT]
lemma qeJ {ι : Type*} (s:Finset ι) (f : ι->Fin 8->ℝ) (v:Fin 8->ℝ) :
 qiK (∑ j∈s,f j) v = ∑ j∈s,qiK (f j) v:=by
 induction s using Finset.cons_induction with
 | empty=>simp[qiK]
 | cons a s ha ih=>rw[Finset.sum_cons,qeH,ih,Finset.sum_cons]
lemma qc4 (u:Fin 8->ℝ):0<=qiK u u:=
 Finset.sum_nonneg fun _ _=>mul_self_nonneg _
lemma q7 (u:Fin 8->ℝ):qiK u u=0↔u=0:=by
 constructor
 {intro h
  funext i
  have hge:∀ j∈(Finset.univ:Finset (Fin 8)),0<=u j*u j:=fun j _=>mul_self_nonneg _;have hi:=(Finset.sum_eq_zero_iff_of_nonneg hge).mp h i (mU i);exact mul_self_eq_zero.mp hi}
 {rintro rfl;simp[qiK]}
lemma qc5 {Q:qiH} (hQ:Qᵀ*Q=1) (u v:Fin 8->ℝ) :
 qiK (Q.mulVec u) (Q.mulVec v)=qiK u v:=by
 have h1:qiK (Q.mulVec u) (Q.mulVec v)=dotProduct (Q.mulVec u) (Q.mulVec v):=rfl;rw[h1,Matrix.dotProduct_mulVec,Matrix.vecMul_mulVec,hQ,Matrix.vecMul_one];rfl
def qh1 (v:Fin 8->Fin 8->ℝ):ℕ->Fin 8->ℝ
 | 0=>(sqrt (qiK (v 0) (v 0)))⁻¹•v 0
 | k+1 =>
  if hk:k+1 < 8 then
   let w:=v ⟨k+1,hk⟩ - ∑ j:Fin (k+1),qiK (v ⟨k+1,hk⟩) (qh1 v j.1)•qh1 v j.1
   (sqrt (qiK w w))⁻¹•w
  else 0
def qh2 (v:Fin 8->Fin 8->ℝ):(k:ℕ)->k < 8->Fin 8->ℝ
 | 0,_=>v 0
 | k+1,hk =>
  v ⟨k+1,hk⟩ - ∑ j:Fin (k+1),qiK (v ⟨k+1,hk⟩) (qh1 v j.1)•qh1 v j.1
lemma qbH (v:Fin 8->Fin 8->ℝ) (k:ℕ) (hk:k < 8) :
 qh1 v k=(sqrt (qiK (qh2 v k hk) (qh2 v k hk)))⁻¹•qh2 v k hk:=by
 cases k with
 | zero=>simp[qh1,qh2]
 | succ k=>simp[qh1,qh2,hk]
def qh3 (B:qiH):qiH:=
 Matrix.of fun i j=>qh1 (fun c r=>B r c) j.1 i
lemma qdz (v:Fin 8->Fin 8->ℝ) (k:ℕ) (hk:k < 8) :
 qh1 v k∈Submodule.span ℝ (Set.image v { j:Fin 8 | j.1<=k }):=by
 induction k using Nat.strong_induction_on with
 | _ k ih =>
  rw[qbH v k hk]
  refine Submodule.smul_mem _ _ ?_
  cases k with
  | zero =>
   exact Submodule.subset_span ⟨0,show (0:Fin 8).1<=0 from le_rfl,rfl⟩
  | succ k =>
   simp only[qh2]
   refine Submodule.sub_mem _
    (Submodule.subset_span ⟨⟨k+1,hk⟩,show (⟨k+1,hk⟩:Fin 8).1<=k+1 from le_rfl,rfl⟩) ?_
   refine Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ ?_
   have hkT:j.1 < 8:=lt_trans j.2 hk
   have hbd:Set.image v { i:Fin 8 | i.1<=j.1 }⊆Set.image v { i:Fin 8 | i.1<=k+1 }:=
    Set.image_mono fun i hi=>le_trans hi (Nat.le_of_lt j.2)
   exact Submodule.span_mono hbd (ih j.1 j.2 hkT)
lemma qm {v:Fin 8->Fin 8->ℝ} (hv:LinearIndependent ℝ v)
 (k:ℕ) (hk:k < 8):qh2 v k hk≠0:=by
 cases k with
 | zero=>exact hv.ne_zero 0
 | succ k =>
  intro h0;simp only[qh2,sub_eq_zero] at h0
  have hbD:v ⟨k+1,hk⟩∈Submodule.span ℝ (v '' { j:Fin 8 | j.1 < k+1 }):=by
   rw[h0]
   refine Submodule.sum_mem _ fun j _=>Submodule.smul_mem _ _ ?_
   have hkT:j.1 < 8:=lt_trans j.2 hk
   have hbd:v '' { i:Fin 8 | i.1<=j.1 }⊆v '' { i:Fin 8 | i.1 < k+1 }:=
    Set.image_mono fun i hi=>lt_of_le_of_lt hi j.2
   exact Submodule.span_mono hbd (qdz v j.1 hkT)
  have hoT:({ j:Fin 8 | j.1 < k+1 }:Set (Fin 8))⊆(Set.univ \ {⟨k+1,hk⟩}):=by
   intro j hj
   refine ⟨Set.mem_univ j,?_⟩
   intro hE;rw[Set.mem_singleton_iff] at hE;subst hE;exact lt_irrefl (k+1) (show k+1 < k+1 from hj)
  have hiy:v ⟨k+1,hk⟩∈Submodule.span ℝ (v '' (Set.univ \ {⟨k+1,hk⟩})):=
   Submodule.span_mono (Set.image_mono hoT) hbD
  exact linearIndependent_iff_notMem_span.mp hv ⟨k+1,hk⟩ hiy
lemma qb6 {v:Fin 8->Fin 8->ℝ} (hv:LinearIndependent ℝ v) :
    ∀ k,k < 8->qiK (qh1 v k) (qh1 v k)=1 ∧ ∀ j,j < k->qiK (qh1 v k) (qh1 v j)=0:=by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk;have hne:qh2 v k hk≠0:=qm hv k hk
    have hX:0 < qiK (qh2 v k hk) (qh2 v k hk):=
      lt_of_le_of_ne (qc4 _) (Ne.symm (mt (q7 _).mp hne))
    have hdh:qiK (qh1 v k) (qh1 v k)=1:=by
      rw[qbH v k hk,qd4,qdy];have hZ:sqrt (qiK (qh2 v k hk) (qh2 v k hk)) * sqrt (qiK (qh2 v k hk) (qh2 v k hk)) = qiK (qh2 v k hk) (qh2 v k hk):=sM hX.le;have hqN:sqrt (qiK (qh2 v k hk) (qh2 v k hk))≠0:=(sP.mpr hX).ne'
      calc (sqrt (qiK (qh2 v k hk) (qh2 v k hk)))⁻¹ *
            ((sqrt (qiK (qh2 v k hk) (qh2 v k hk)))⁻¹ * qiK (qh2 v k hk) (qh2 v k hk))
          = (sqrt (qiK (qh2 v k hk) (qh2 v k hk)))⁻¹ * ((sqrt (qiK (qh2 v k hk) (qh2 v k hk)))⁻¹ * (sqrt (qiK (qh2 v k hk) (qh2 v k hk)) * sqrt (qiK (qh2 v k hk) (qh2 v k hk)))):=by rw[hZ]
        _=1:=by field_simp [hqN]
    refine ⟨hdh,fun j hj=>?_⟩
    cases k with
    | zero=>omega
    | succ k =>
      rw[qbH v (k+1) hk,qd4]
      suffices h0:qiK (qh2 v (k+1) hk) (qh1 v j)=0 by rw[h0,mul_zero]
      simp only[qh2,qeI,qeJ]
      have hbv : ∑ i:Fin (k+1),qiK (qiK (v ⟨k+1,hk⟩) (qh1 v i.1)•qh1 v i.1) (qh1 v j) = qiK (v ⟨k+1,hk⟩) (qh1 v j):=by
        rw[sE (⟨j,hj⟩:Fin (k+1))]
        {rw[qd4,(ih j hj (lt_trans hj hk)).1,mul_one]}
        {intro i _ hine
         rw[qd4];have hww:i.1≠j:=fun h=>hine (Fin.ext h)
         have hbF:qiK (qh1 v i.1) (qh1 v j)=0:=by
           rcases lt_or_gt_of_ne hww with hlt | hgt
           {rw[qgT];exact (ih j hj (lt_trans hj hk)).2 i.1 hlt}
           {exact (ih i.1 i.2 (lt_trans i.2 hk)).2 j hgt}
         rw[hbF,mul_zero]}
        {intro hbD;exact absurd (mU _) hbD}
      rw[hbv,sub_self]
lemma qfU {B:qiH} (hli:LinearIndependent ℝ (fun c r:Fin 8=>B r c)) :
 (qh3 B)ᵀ*qh3 B=1:=by
 have hbF:=qb6 hli;ext i j;simp only[mA,mT,qh3,Matrix.of_apply,mO];change qiK (qh1 (fun c r=>B r c) i.1) (qh1 (fun c r=>B r c) j.1)=_
 by_cases hij:i=j
 {subst hij;simp[(hbF i.1 i.2).1]}
 {simp only[hij,↓reduceIte]
  have hne:i.1≠j.1:=fun h=>hij (Fin.ext h);rcases lt_or_gt_of_ne hne with hlt | hgt
  {rw[qgT];exact (hbF j.1 j.2).2 i.1 hlt}
  {exact (hbF i.1 i.2).2 j.1 hgt}}
lemma qb7 {Q:qiH} (hQ:Qᵀ*Q=1) (v:Fin 8->Fin 8->ℝ) (k:ℕ) :
 qh1 (fun c=>Q.mulVec (v c)) k=Q.mulVec (qh1 v k):=by
 induction k using Nat.strong_induction_on with
 | _ k ih =>
  cases k with
  | zero =>
   simp only[qh1,qc5 hQ,Matrix.mulVec_smul]
  | succ k =>
   simp only[qh1];split_ifs with hk
   {have hbv : ∑ j:Fin (k+1),
     qiK (Q.mulVec (v ⟨k+1,hk⟩)) (qh1 (fun c=>Q.mulVec (v c)) j.1) • qh1 (fun c=>Q.mulVec (v c)) j.1 =
     Q.mulVec (∑ j:Fin (k+1),qiK (v ⟨k+1,hk⟩) (qh1 v j.1)•qh1 v j.1):=by
     rw[Matrix.mulVec_sum]
     refine sG rfl fun j _=>?_
     rw[ih j.1 j.2,qc5 hQ,Matrix.mulVec_smul]
    have hw:Q.mulVec (v ⟨k+1,hk⟩) - ∑ j:Fin (k+1),qiK (Q.mulVec (v ⟨k+1,hk⟩)) (qh1 (fun c=>Q.mulVec (v c)) j.1) • qh1 (fun c=>Q.mulVec (v c)) j.1 = Q.mulVec (v ⟨k+1,hk⟩ - ∑ j:Fin (k+1),qiK (v ⟨k+1,hk⟩) (qh1 v j.1)•qh1 v j.1):=by rw[hbv,Matrix.mulVec_sub]
    rw[hw,qc5 hQ,Matrix.mulVec_smul]}
   {simp[Matrix.mulVec_zero]}
lemma qbm {Q:qiH} (hQ:Qᵀ*Q=1) (B:qiH) :
 qh3 (Q*B)=Q*qh3 B:=by
 ext i j;have hr6:(fun c r:Fin 8=>(Q*B) r c)=fun c=>Q.mulVec (fun r=>B r c):=by funext c r;simp[mA,Matrix.mulVec,dotProduct]
 simp only[qh3,Matrix.of_apply,hr6,qb7 hQ];rfl
lemma qcD {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {B:E->qiH} {vg:E}
 (hB:∀ r c:Fin 8,ContDiffAt ℝ ∞ (fun x=>B x r c) vg)
 (hli:LinearIndependent ℝ (fun c r:Fin 8=>B vg r c)) :
 ∀ r c:Fin 8,ContDiffAt ℝ ∞ (fun x=>qh3 (B x) r c) vg:=by
 let v:E->Fin 8->Fin 8->ℝ:=fun x c r=>B x r c
 have hea:∀ {u w:E->Fin 8->ℝ},(∀ i,ContDiffAt ℝ ∞ (fun x=>u x i) vg) →
  (∀ i,ContDiffAt ℝ ∞ (fun x=>w x i) vg) →
  ContDiffAt ℝ ∞ (fun x=>qiK (u x) (w x)) vg:=by
  intro u w hu hw;exact cSum fun i _=>(hu i).mul (hw i)
 have hcV:∀ k:ℕ,k < 8->∀ r:Fin 8,ContDiffAt ℝ ∞ (fun x=>qh1 (v x) k r) vg:=by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
   intro hk
   have heN:∀ r:Fin 8,ContDiffAt ℝ ∞ (fun x=>qh2 (v x) k hk r) vg:=by
    cases k with
    | zero=>intro r;exact hB r 0
    | succ k =>
     intro r
     have hE:(fun x=>qh2 (v x) (k+1) hk r)=fun x =>
      v x ⟨k+1,hk⟩ r - ∑ j:Fin (k+1),qiK (v x ⟨k+1,hk⟩) (qh1 (v x) j.1)*qh1 (v x) j.1 r:=by
      ext x;simp[qh2,Finset.sum_apply]
     rw[hE]
     refine (hB r ⟨k+1,hk⟩).sub (cSum fun j _=>?_)
     exact (hea (fun i=>hB i ⟨k+1,hk⟩) (ih j.1 j.2 (lt_trans j.2 hk))).mul
      (ih j.1 j.2 (lt_trans j.2 hk) r)
   have hne:qh2 (v vg) k hk≠0:=qm hli k hk
   have hX:0 < qiK (qh2 (v vg) k hk) (qh2 (v vg) k hk):=
    lt_of_le_of_ne (qc4 _) (Ne.symm (mt (q7 _).mp hne))
   have hZ:ContDiffAt ℝ ∞ (fun x=>sqrt (qiK (qh2 (v x) k hk) (qh2 (v x) k hk))) vg:=
    (rAS (ne_of_gt hX)).comp vg (hea heN heN)
   have hdf:ContDiffAt ℝ ∞
    (fun x=>(sqrt (qiK (qh2 (v x) k hk) (qh2 (v x) k hk)))⁻¹) vg:=
    hZ.inv (sP.mpr hX).ne'
   intro r
   have hE:(fun x=>qh1 (v x) k r)=fun x =>
    (sqrt (qiK (qh2 (v x) k hk) (qh2 (v x) k hk)))⁻¹ * qh2 (v x) k hk r:=by
    ext x;rw[qbH (v x) k hk];rfl
   rw[hE];exact hdf.mul (heN r)
 intro r c;exact hcV c.1 c.2 r
def qgU (ξ : qhM):Fin 8->ℝ:=
 ![(ξ.1 0).re,(ξ.1 0).im,(ξ.1 1).re,(ξ.1 1).im,(ξ.1 2).re,-(ξ.1 2).im,ξ.2.re,ξ.2.im]
def qgV (v:Fin 8->ℝ):qhM:=
 (![⟨v 0,v 1⟩,⟨v 2,v 3⟩,⟨v 4,-v 5⟩],⟨v 6,v 7⟩)
def qfV:qhM ≃ₗ[ℝ] (Fin 8->ℝ) where
 toFun:=qgU
 invFun:=qgV
 map_add' ξ η:=by ext i;fin_cases i<;>simp[qgU,add_comm]
 map_smul' a ξ:=by ext i;fin_cases i<;>simp[qgU]
 left_inv ξ:=by
  refine pE (funext fun j=>?_) (Complex.ext rfl rfl)
  fin_cases j<;>apply Complex.ext<;>simp[qgU,qgV]
 right_inv v:=by ext i;fin_cases i<;>simp[qgU,qgV]
lemma qb8 (i:Fin 8):ContDiff ℝ ∞ (fun ξ : qhM=>qgU ξ i):=by
 have h1:∀ j:Fin 3,ContDiff ℝ ∞ (fun ξ : qhM=>ξ.1 j):=fun j =>
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).contDiff.comp contDiff_fst
 have h2:ContDiff ℝ ∞ (fun ξ : qhM=>ξ.2):=contDiff_snd;fin_cases i
 {exact rM.comp (h1 0)}
 {exact iM.comp (h1 0)}
 {exact rM.comp (h1 1)}
 {exact iM.comp (h1 1)}
 {exact rM.comp (h1 2)}
 {exact (iM.comp (h1 2)).neg}
 {exact rM.comp h2}
 {exact iM.comp h2}
def qh4 (m:ℕ):qin:=
 Matrix.diagonal ![qhk m,qhk (2*m),qhk (3*m),qhk m]
def qir (m:ℕ):qiH:=qhZ (qh4 m)
lemma qd5 (m:ℕ):(qh4 m)ᴴ*qh4 m=1:=by
 have hkL:∀ k:ℕ,conj (qhk k)*qhk k=1:=fun k=>by
  rw[mul_comm,mJ,qdJ,oR1]
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[qh4,mA,f4,hkL]
lemma qgs (m:ℕ):(qir m)ᵀ*qir m=1:=
 qfR (qd5 m)
lemma qd6 (m:ℕ):conj (qhk (4*m))=qhk (3*m):=by
 have hbb:qhk (4*m)*qhk (3*m)=1:=by
  rw[<- qfw,qbR]
  have:4*m+3*m=7*m:=by ring
  rw[this,nM]
 exact mul_left_cancel₀ (qdh _)
  ((qbd (qdJ _)).trans hbb.symm)
lemma qb9 (m:ℕ) (ξ : qhM) :
 qgU (qg9 m ξ)=(qir m).mulVec (qgU ξ):=by
 have hdn:m*wt 0=m:=by simp[wt]
 have hcO:m*wt 1=2*m:=by simp[wt];ring
 have hdM:m*wt 2=4*m:=by simp[wt];ring
 have hc4:(qhk (4*m)).re=(qhk (3*m)).re ∧ (qhk (4*m)).im=-(qhk (3*m)).im:=by
  have h:=qd6 m
  exact ⟨by simpa using gA Complex.re h,
   by have:=gA Complex.im h;simp at this;linarith⟩
 ext i
 fin_cases i <;>
  simp[qgU,qg9,qif,hdn,hcO,hdM,qir,qh4,qhZ,Matrix.mulVec,dotProduct,f8,cMR,cMI,hc4.1,hc4.2]<;>ring
def qh5 (z:Fin 3->ℂ):ℝ:=∑ j:Fin 3,normSq (z j)
lemma qdA:ContDiff ℝ ∞ qh5:=by
 unfold qh5
 refine dSum fun j _=>?_
 have hj:ContDiff ℝ ∞ (fun z:Fin 3->ℂ=>z j):=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).contDiff
 have hE:(fun z:Fin 3->ℂ=>normSq (z j)) = fun z=>(z j).re*(z j).re+(z j).im*(z j).im:=by ext z;simp[cN]
 rw[hE]
 exact ((rM.comp hj).mul (rM.comp hj)).add
  ((iM.comp hj).mul (iM.comp hj))
def qh6 (z:Fin 3->ℂ):Fin 3->ℂ:=
 fun j=>((sqrt (qh5 z))⁻¹ : ℂ)*z j
lemma qd7 {z:Fin 3->ℂ} (hz:qh5 z=1):qh6 z=z:=by ext j;simp[qh6,hz]
lemma qeK {z:Fin 3->ℂ} (hz:0 < qh5 z):qh5 (qh6 z)=1:=by
  unfold qh5 qh6;simp only[map_mul,<- Complex.ofReal_inv,nR,<- fML];have hZ:sqrt (qh5 z)≠0:=(sP.mpr hz).ne';have hbb:sqrt (qh5 z)*sqrt (qh5 z)=qh5 z:=sM hz.le;change (sqrt (qh5 z))⁻¹ * (sqrt (qh5 z))⁻¹ * qh5 z=1
  calc (sqrt (qh5 z))⁻¹ * (sqrt (qh5 z))⁻¹ * qh5 z
      = (sqrt (qh5 z))⁻¹ * (sqrt (qh5 z))⁻¹ * (sqrt (qh5 z)*sqrt (qh5 z)):=by rw[hbb]
    _=1:=by field_simp [hZ]
lemma qcE {z₀ : Fin 3->ℂ} (hz:0 < qh5 z₀) :
 ContDiffAt ℝ ∞ qh6 z₀:=by
 rw[contDiffAt_pi];intro j
 have hZ:ContDiffAt ℝ ∞ (fun z=>sqrt (qh5 z)) z₀:=
  (rAS (ne_of_gt hz)).comp z₀ qdA.contDiffAt
 have hdf:ContDiffAt ℝ ∞ (fun z=>(sqrt (qh5 z))⁻¹) z₀:=
  hZ.inv (sP.mpr hz).ne'
 have hE:(fun z=>qh6 z j)=fun z=>Complex.ofRealCLM ((sqrt (qh5 z))⁻¹)*z j:=by ext z;simp[qh6]
 rw[hE]
 exact (cD (g:=Complex.ofRealCLM) (f:=fun z=>(sqrt (qh5 z))⁻¹) z₀ oR.contDiffAt hdf).mul
  ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).contDiff.contDiffAt)
lemma qfl (m:ℕ) (z:Fin 3->ℂ):qh5 (qif m z)=qh5 z:=by
 unfold qh5 qif
 refine sG rfl fun j _=>?_
 rw[map_mul,qdJ,one_mul]
lemma qfm (m:ℕ) (z:Fin 3->ℂ):qh6 (qif m z)=qif m (qh6 z):=by ext j;simp only[qh6,qif,qfl];ring
lemma qn {m:ℕ} {A:Mat m} (hA:Aᵀ*A=1) :
 A.det=1\/A.det=-1:=by
 have hZ:A.det*A.det=1:=by
  have:=gA Matrix.det hA
  rw[mDM,mDT,Matrix.det_one] at this;exact this
 exact mul_self_eq_one_iff.mp hZ
lemma qj {α : Type*} [TopologicalSpace α] [PreconnectedSpace α]
 {m:ℕ} {A : α->Mat m}
 (hcf:∀ r c,Continuous (fun a=>A a r c))
 (hbF:∀ a,(A a)ᵀ*A a=1) (a₀ a₁ : α) :
 (A a₀).det=(A a₁).det:=by
 have hfz:Continuous (fun a=>(A a).det):=by
  have hE:(fun a=>(A a).det) = fun a=>∑ σ : Equiv.Perm (Fin m),(Equiv.Perm.sign σ : ℝ) * ∏ i:Fin m,A a (σ i) i:=by
   ext a;rw[Matrix.det_apply]
   refine sG rfl fun σ _=>?_
   simp[Units.smul_def,zsmul_eq_mul]
  rw[hE]
  exact continuous_finsetSum _ fun σ _ =>
   cK.mul (continuous_finsetProd _ fun i _=>hcf (σ i) i)
 have hbd:Set.range (fun a=>(A a).det)⊆({(1:ℝ),-1}:Set ℝ):=by
  rintro _ ⟨a,rfl⟩;exact qn (hbF a)
 have hik:IsPreconnected (Set.range (fun a=>(A a).det)):=by
  rw[<- Set.image_univ];exact isPreconnected_univ.image (fun a=>(A a).det) hfz.continuousOn
 by_contra hne
 have h1:(1:ℝ)∈Set.range (fun a=>(A a).det)/\(-1:ℝ)∈Set.range (fun a=>(A a).det):=by
  rcases qn (hbF a₀) with h0 | h0 <;>
   rcases qn (hbF a₁) with h1' | h1'
  {exact absurd (h0.trans h1'.symm) hne}
  {exact ⟨⟨a₀,h0⟩,⟨a₁,h1'⟩⟩}
  {exact ⟨⟨a₁,h1'⟩,⟨a₀,h0⟩⟩}
  {exact absurd (h0.trans h1'.symm) hne}
 have hlB:(0:ℝ)∈Set.range (fun a=>(A a).det):=by
  have hiv:=hik.intermediate_value h1.2 h1.1 continuousOn_id
   (show (0:ℝ)∈Set.Icc (-1) 1 by constructor<;>norm_num)
  simpa using hiv
 have hwV:=hbd hlB;simp at hwV
lemma qbI (hkA:HasSmoothFrame (n:=8) M) :
    ∃ F:(Fin 3->ℂ)->qiH,(∀ z,qh5 z=1->∀ r c,ContDiffAt ℝ ∞ (fun w=>F w r c) z) ∧ (∀ z,qh5 z=1->(F z)ᵀ*F z=1) ∧ (∀ m z,qh5 z=1->F (qif m z)=qir m*F z) ∧ (∀ z:Fin 2->ℂ,normSq (z 0)+normSq (z 1)=1 → (F ![z 0,z 1,0]).det=1) ∧ qip (fun x=>F ![qiI x 0,qiI x 1,0])=0:=by
  rcases hkA with ⟨frame,hli,hsm⟩
  let hcG:(Fin 3->ℂ)->qiH:=fun z =>
    if hz:0 < qh5 z then
      let p:qhC:=(⟨qh6 z,qeK hz⟩,0,0)
      fun r c=>qgU (qgI p (frame (qM p) c)) r
    else 0
  have hoY:∀ (z:Fin 3->ℂ) (hz:qh5 z=1) (r c:Fin 8),hcG z r c=qgU (qgI (⟨z,hz⟩,0,0) (frame (qM (⟨z,hz⟩,0,0)) c)) r:=by
    intro z hz r c;have hX:0 < qh5 z:=by rw[hz];norm_num
    simp only[hcG,hX,↓reduceDIte]
    have hp:(⟨qh6 z,qeK hX⟩,(0:ℂ),(0:ℝ))=((⟨z,hz⟩,0,0):qhC):=
      pE (Subtype.ext (qd7 hz)) rfl
    rw[hp]
  have hkV:∀ (z:Fin 3->ℂ),qh5 z=1 →
      LinearIndependent ℝ (fun c r:Fin 8=>hcG z r c):=by
    intro z hz;have hE:(fun c r:Fin 8=>hcG z r c) = fun c=>qfV (qfa (⟨z,hz⟩,0,0) (frame (qM (⟨z,hz⟩,0,0)) c)):=by ext c r;exact hoY z hz r c
    rw[hE];exact (((qfa (⟨z,hz⟩,0,0)).trans qfV).toLinearMap.linearIndependent_iff (LinearEquiv.ker _)).mpr (hli _)
  have hna:∀ (m:ℕ) (z:Fin 3->ℂ),0 < qh5 z →
      hcG (qif m z)=qir m*hcG z:=by
    intro m z hz;have hpos':0 < qh5 (qif m z):=by rwa [qfl]
    ext r c;simp only[hcG,hz,hpos',↓reduceDIte];set p:qhC:=(⟨qh6 z,qeK hz⟩,0,0)
    have hwF:((⟨qh6 (qif m z),qeK hpos'⟩,0,0):qhC)=qih m p:=by
      refine pE (Subtype.ext (qfm m z)) (pE ?_ rfl)
      simp[qih,p]
    rw[hwF,qg2]
    have htb:qgI (qih m p) (frame (qM p) c)=qg9 m (qgI p (frame (qM p) c)):=
      qdr m p (frame (qM p) c)
    rw[htb,qb9];rfl
  have hru:∀ (z₀ : Fin 3->ℂ),qh5 z₀ = 1 →
      ∀ r c:Fin 8,ContDiffAt ℝ ∞ (fun z=>hcG z r c) z₀:=by
    intro z₀ hz₀;set p₀ : qhC:=(⟨z₀,hz₀⟩,0,0);set vi:M:=qM p₀;set idx:=qe1 vi;rcases qej vi with ⟨pChart,htO,hv3⟩;have hcC:qM p₀ = qM pChart:=hv3.symm;rw[qgz] at hcC;rcases hcC with ⟨m,hm⟩
    have hdJ:qg4 idx.1 idx.2 (qif m.val z₀):=by
      have:qif m.val z₀ = pChart.1.1:=by simpa[qih,qig,p₀] using gA (fun r:qhC=>r.1.1) hm
      rw[this];exact htO
    set vg:Space 8:=chartAt (Space 8) vi vi
    have hth:∀ c:Fin 8,ContDiffAt ℝ ∞ (fun x:Space 8 =>
        (chartAt (ModelProd (Space 8) (Space 8)) (⟨vi,frame vi c⟩:TangentBundle (Model 8) M) (⟨(qhF idx.1 idx.2).symm x,frame ((qhF idx.1 idx.2).symm x) c⟩ : TangentBundle (Model 8) M):Space 8 × Space 8).2) vg:=by
      intro c;have hmd:=(contMDiffAt_iff.mp (hsm c vi)).2;have hpx:Set.range (Model 8)=Set.univ:=by ext x;exact ⟨fun _=>trivial,fun _=>⟨x,rfl⟩⟩
      rw[hpx] at hmd
      have hkv:ContDiffAt ℝ ∞
          (writtenInExtChartAt (Model 8) (Model 8).tangent vi (fun q=>(⟨q,frame q c⟩:TangentBundle (Model 8) M))) vg:=
        hmd.contDiffAt Filter.univ_mem
      exact contDiff_snd.contDiffAt.comp vg hkv
    have hl7:0 < qh5 z₀:=by rw[hz₀];norm_num
    let hbA:(Fin 3->ℂ)->Amb:=fun z=>(qif m.val (qh6 z),0,0)
    have hmK:ContDiffAt ℝ ∞ hbA z₀:=by
      have hdS:ContDiff ℝ ∞ (qif m.val):=by
        rw[dP];intro j;exact dK.mul (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 3=>ℂ) j).contDiff
      exact ((hdS.contDiffAt.comp z₀ (qcE hl7)).prodMk (dK.contDiffAt.prodMk dK.contDiffAt))
    have hfs:IsOpen { a:Amb | 0 < (qg3 idx.2 (a.1 idx.1)).re }:=
      isOpen_lt cK (Complex.continuous_re.comp (((cP idx.1).comp cF).mul cK))
    have hg8:hbA z₀∈{ a:Amb | 0 < (qg3 idx.2 (a.1 idx.1)).re }:=by simpa[hbA,qd7 hz₀] using hdJ.1
    have hnK:ContDiffAt ℝ ∞ (fun z=>qg6 idx.1 idx.2 (hbA z)) z₀:=
      cD (g:=qg6 idx.1 idx.2) (f:=hbA) z₀
        ((qbw idx.1 idx.2).contDiffAt (hfs.mem_nhds hg8)) hmK
    have hnZ:qg6 idx.1 idx.2 (hbA z₀)=vg:=by
      have hsec0':qg4 idx.1 idx.2 (qih m.val p₀).1.1:=hdJ;have hvP:qM (qih m.val p₀)=vi:=qg2 m.val p₀
      have:=qdL hsec0'
      rw[hvP] at this;change qg6 idx.1 idx.2 (hbA z₀)=qfA idx.1 idx.2 vi;simpa[hbA,qd7 hz₀,qhm,qih,qig,p₀] using this.symm
    have hcD:vg∈qg5:=(qhF idx.1 idx.2).map_source (qej vi)
    let locCol (c:Fin 8) (z:Fin 3->ℂ):Fin 8->ℝ:=
      let x:=qg6 idx.1 idx.2 (hbA z);let v:=(chartAt (ModelProd (Space 8) (Space 8)) (⟨vi,frame vi c⟩:TangentBundle (Model 8) M) (⟨(qhF idx.1 idx.2).symm x,frame ((qhF idx.1 idx.2).symm x) c⟩ : TangentBundle (Model 8) M):Space 8 × Space 8).2
      qgU (qgg (hbA z).1 (qha idx.1 idx.2 x v))
    have hfH:∀ r c:Fin 8,ContDiffAt ℝ ∞ (fun z=>locCol c z r) z₀:=by
      intro r c
      have hem:ContDiffAt ℝ ∞ (fun z =>
          (chartAt (ModelProd (Space 8) (Space 8)) (⟨vi,frame vi c⟩:TangentBundle (Model 8) M) (⟨(qhF idx.1 idx.2).symm (qg6 idx.1 idx.2 (hbA z)),frame ((qhF idx.1 idx.2).symm (qg6 idx.1 idx.2 (hbA z))) c⟩ : TangentBundle (Model 8) M):Space 8 × Space 8).2) z₀:=by
        have h1:=hth c;rw[<- hnZ] at h1
        exact cD (g:=fun x:Space 8 =>
            (chartAt (ModelProd (Space 8) (Space 8)) (⟨vi,frame vi c⟩:TangentBundle (Model 8) M) (⟨(qhF idx.1 idx.2).symm x,frame ((qhF idx.1 idx.2).symm x) c⟩ : TangentBundle (Model 8) M):Space 8 × Space 8).2)
          (f:=fun z=>qg6 idx.1 idx.2 (hbA z)) z₀ h1 hnK
      have htv:ContDiffAt ℝ ∞ (fun z=>qha idx.1 idx.2 (qg6 idx.1 idx.2 (hbA z)) (chartAt (ModelProd (Space 8) (Space 8)) (⟨vi,frame vi c⟩:TangentBundle (Model 8) M) (⟨(qhF idx.1 idx.2).symm (qg6 idx.1 idx.2 (hbA z)),frame ((qhF idx.1 idx.2).symm (qg6 idx.1 idx.2 (hbA z))) c⟩ : TangentBundle (Model 8) M):Space 8 × Space 8).2) z₀:=by
        have hwQ:(qg6 idx.1 idx.2 (hbA z₀),(chartAt (ModelProd (Space 8) (Space 8)) (⟨vi,frame vi c⟩:TangentBundle (Model 8) M) (⟨(qhF idx.1 idx.2).symm (qg6 idx.1 idx.2 (hbA z₀)),frame ((qhF idx.1 idx.2).symm (qg6 idx.1 idx.2 (hbA z₀))) c⟩ : TangentBundle (Model 8) M):Space 8 × Space 8).2) ∈ qg5 ×ˢ (univ:Set (Space 8)):=⟨by rw[hnZ];exact hcD,mem_univ _⟩
        exact cD (g:=fun xu:Space 8 × Space 8=>qha idx.1 idx.2 xu.1 xu.2)
          (f:=fun z=>(qg6 idx.1 idx.2 (hbA z),_)) z₀
          ((qr idx.1 idx.2).contDiffAt ((qdl.prod isOpen_univ).mem_nhds hwQ))
          (hnK.prodMk hem)
      have hsv:ContDiffAt ℝ ∞ (fun z=>qgg (hbA z).1 (qha idx.1 idx.2 (qg6 idx.1 idx.2 (hbA z)) _)) z₀:=
        cD (g:=fun q:(Fin 3->ℂ) × Amb=>qgg q.1 q.2)
          (f:=fun z=>((hbA z).1,_)) z₀
          (q4.contDiffAt Filter.univ_mem)
          ((contDiff_fst.contDiffAt.comp z₀ hmK).prodMk htv)
      exact (qb8 r).contDiffAt.comp z₀ hsv
    have hf9:IsOpen { z:Fin 3->ℂ | 0 < qh5 z/\qg4 idx.1 idx.2 (qif m.val (qh6 z)) }:=by
      have h1:IsOpen { z:Fin 3->ℂ | 0 < qh5 z }:=
        isOpen_lt cK qdA.continuous
      have h2:ContinuousOn (fun z:Fin 3->ℂ=>qg3 idx.2 (qif m.val (qh6 z) idx.1))
          { z | 0 < qh5 z }:=by
        intro z hz;have huc:=(qcE hz).continuousAt
        have hdS:Continuous (fun w:Fin 3->ℂ=>qg3 idx.2 (qif m.val w idx.1)):=
          ((cP idx.1).comp (qcM m.val)).mul cK
        exact (hdS.continuousAt.comp huc).continuousWithinAt
      exact h2.isOpen_inter_preimage h1 qcP
    have how:z₀∈{ z:Fin 3->ℂ | 0 < qh5 z/\qg4 idx.1 idx.2 (qif m.val (qh6 z)) }:=
      ⟨hl7,by simpa[qd7 hz₀] using hdJ⟩
    have hev:∀ᶠ z in 𝓝 z₀,∀ r c:Fin 8,hcG z r c=((qir m.val)ᵀ*Matrix.of (fun i j=>locCol j z i)) r c:=by
      filter_upwards [hf9.mem_nhds how] with z hz r c;have hdS:=hna m.val z hz.1;have hbb:hcG z=(qir m.val)ᵀ*hcG (qif m.val z):=by rw[hdS,<- mC,qgs,m1L]
      have hrJ:hcG (qif m.val z)=Matrix.of (fun i j=>locCol j z i):=by
        ext i j;have hpos':0 < qh5 (qif m.val z):=by rw[qfl];exact hz.1
        simp only[hcG,hpos',↓reduceDIte,Matrix.of_apply];set pm:qhC:=(⟨qh6 (qif m.val z),qeK hpos'⟩,0,0);have hmB:pm.1.1=(hbA z).1:=qfm m.val z;have hif:qg4 idx.1 idx.2 pm.1.1:=by rw[hmB];exact hz.2
        have hnN:qhm idx.1 idx.2 pm=qg6 idx.1 idx.2 (hbA z):=by simp only[qhm,hbA,pm,qfm]
        have htS:(qhF idx.1 idx.2).symm (qg6 idx.1 idx.2 (hbA z))=qM pm:=by
          rw[<- hnN,<- qdL hif];exact (qhF idx.1 idx.2).left_inv ⟨pm,hif,rfl⟩
        have htb:=qbZ hif (frame (qM pm) j);have hr1:=gA Prod.snd (qcY ⟨vi,frame vi j⟩ ⟨qM pm,frame (qM pm) j⟩);dsimp only[locCol];rw[htb,hmB,hnN,htS];congr 3;exact hr1.symm
      rw[hbb,hrJ]
    intro r c
    have hoG:ContDiffAt ℝ ∞ (fun z =>
        ((qir m.val)ᵀ*Matrix.of (fun i j=>locCol j z i)) r c) z₀:=by
      have hE:(fun z=>((qir m.val)ᵀ*Matrix.of (fun i j=>locCol j z i)) r c) = fun z=>∑ l:Fin 8,(qir m.val)ᵀ r l*locCol c z l:=by ext z;simp[mA]
      rw[hE];exact cSum fun l _=>aK.mul (hfH l c)
    exact hoG.congr_of_eventuallyEq (hev.mono fun z hz=>hz r c)
  let F0:(Fin 3->ℂ)->qiH:=fun z=>qh3 (hcG z);let hcv:qiH:=Matrix.diagonal ![1,1,1,1,1,1,1,-1];have hrT:hcvᵀ*hcv=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[hcv,mA,f8]
  have hpk:hcv.det=-1:=by simp[hcv,Matrix.det_diagonal,Fin.prod_univ_eight]
  let F:(Fin 3->ℂ)->qiH:=fun z =>
    if (F0 ![0,0,1]).det < 0 then F0 z*hcv else F0 z
  have hen:∀ z,qh5 z=1->∀ r c,ContDiffAt ℝ ∞ (fun w=>F w r c) z:=by
    intro z hz r c;have h0:=qcD (hru z hz) (hkV z hz)
    by_cases hbO:(F0 ![0,0,1]).det < 0
    {simp only[F,hbO,↓reduceIte]
     have hE:(fun w=>(F0 w*hcv) r c)=fun w=>∑ l:Fin 8,F0 w r l*hcv l c:=by ext w;simp[mA]
     rw[hE];exact cSum fun l _=>(h0 r l).mul aK}
    {simp only[F,hbO,↓reduceIte];exact h0 r c}
  have hfB:∀ z,qh5 z=1->(F z)ᵀ*F z=1:=by
    intro z hz;have h0:(F0 z)ᵀ*F0 z=1:=qfU (hkV z hz)
    by_cases hbO:(F0 ![0,0,1]).det < 0
    {simp only[F,hbO,↓reduceIte,mX]
     calc hcvᵀ*(F0 z)ᵀ*(F0 z*hcv)
         = hcvᵀ*((F0 z)ᵀ*F0 z)*hcv:=by simp[mC]
       _=hcvᵀ*hcv:=by rw[h0,m1R]
       _=1:=hrT}
    {simp only[F,hbO,↓reduceIte];exact h0}
  have hjM:∀ m z,qh5 z=1->F (qif m z)=qir m*F z:=by
    intro m z hz;have hX:0 < qh5 z:=by rw[hz];norm_num
    have h0:F0 (qif m z)=qir m*F0 z:=by simp only[F0,hna m z hX,qbm (qgs m)]
    by_cases hbO:(F0 ![0,0,1]).det < 0
    {simp only[F,hbO,↓reduceIte,h0,mC]}
    {simp only[F,hbO,↓reduceIte,h0]}
  have hro:qh5 ![0,0,1]=1:=by simp[qh5,f3]
  have hqo:(F ![0,0,1]).det=1:=by
    rcases qn (qfU (hkV ![0,0,1] hro)) with h1 | hm1
    {have h1':(F0 ![0,0,1]).det=1:=h1
     have hnn:¬ (F0 ![0,0,1]).det < 0:=by rw[h1'];norm_num
     have hkO:F ![0,0,1]=F0 ![0,0,1]:=if_neg hnn;rw[hkO,h1']}
    {have hm1':(F0 ![0,0,1]).det=-1:=hm1
     have hbO:(F0 ![0,0,1]).det < 0:=by rw[hm1'];norm_num
     have hkO:F ![0,0,1]=F0 ![0,0,1]*hcv:=if_pos hbO;rw[hkO,mDM,hm1',hpk];ring}
  let γ : ℝ × (Fin 2->ℂ)->Fin 3->ℂ:=fun p =>
    ![(cos (pi/2*p.1):ℂ)*p.2 0,(cos (pi/2*p.1):ℂ)*p.2 1,(sin (pi/2*p.1):ℂ)]
  have hγ_norm:∀ t:ℝ,∀ z:Fin 2->ℂ,normSq (z 0)+normSq (z 1)=1->qh5 (γ (t,z))=1:=by
    intro t z hz;simp only[qh5,γ,f3,cZ,cO,cW,cH,cL,map_mul,nR];have hcs:=cQ2 (pi/2*t);nlinarith
  have hγ_cd:ContDiff ℝ ∞ γ:=by
    rw[dP];intro i
    have ht:ContDiff ℝ ∞ (fun p:ℝ × (Fin 2->ℂ)=>pi/2*p.1):=
      dK.mul contDiff_fst
    have hz:∀ j:Fin 2,ContDiff ℝ ∞ (fun p:ℝ × (Fin 2->ℂ)=>p.2 j):=fun j =>
      (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin 2=>ℂ) j).contDiff.comp contDiff_snd
    fin_cases i
    {exact (oR.comp (rK.comp ht)).mul (hz 0)}
    {exact (oR.comp (rK.comp ht)).mul (hz 1)}
    {exact oR.comp (rS.comp ht)}
  have hpX:∀ z:Fin 2->ℂ,normSq (z 0)+normSq (z 1)=1 →
      (F ![z 0,z 1,0]).det=1:=by
    intro z hz
    have hjK:∀ r c:Fin 8,Continuous (fun t:ℝ=>F (γ (t,z)) r c):=fun r c =>
      continuous_iff_continuousAt.mpr fun t =>
        (cD (g:=fun w=>F w r c) (f:=fun s:ℝ=>γ (s,z)) t (hen (γ (t,z)) (hγ_norm t z hz) r c) (hγ_cd.comp (dI.prodMk dK)).contDiffAt).continuousAt
    have heL:=qj hjK (fun t=>hfB _ (hγ_norm t z hz)) 0 1;have hγ0 : γ (0,z)=![z 0,z 1,0]:=by ext i;fin_cases i<;>simp[γ]
    have hγ1 : γ (1,z)=![0,0,1]:=by ext i;fin_cases i<;>simp[γ]
    rw[hγ0,hγ1,hqo] at heL;exact heL
  have hh5:qip (fun x=>F ![qiI x 0,qiI x 1,0])=0:=by
    have hHH:IsHopfHomotopy (fun x:Fin 4->ℝ=>F (γ (x 0,qiI (Fin.tail x)))):=
      qA (H:=fun p=>F (γ p))
        (fun t z hz r c=>cD (g:=fun w=>F w r c) (f:=γ) (t,z) (hen (γ (t,z)) (hγ_norm t z hz) r c) hγ_cd.contDiffAt)
        (fun t z hz=>hfB (γ (t,z)) (hγ_norm t z hz))
    have hgb:=qdY hHH;have h0:(fun y:Fin 3->ℝ=>F (γ (Fin.cons (α:=fun _=>ℝ) (0:ℝ) y 0,qiI (Fin.tail (Fin.cons (α:=fun _=>ℝ) (0:ℝ) y))))) = fun x=>F ![qiI x 0,qiI x 1,0]:=by ext x;congr 1;ext i;fin_cases i<;>simp[γ]
    have h1:(fun y:Fin 3->ℝ=>F (γ (Fin.cons (α:=fun _=>ℝ) (1:ℝ) y 0,qiI (Fin.tail (Fin.cons (α:=fun _=>ℝ) (1:ℝ) y))))) = fun _=>F ![0,0,1]:=by ext x;congr 1;ext i;fin_cases i<;>simp[γ]
    rw[h0,h1,qfQ] at hgb;exact hgb.symm
  exact ⟨F,hen,hfB,hjM,hpX,hh5⟩
def qhx (a b:Fin 4) (u v:ℂ):qin:=
 let r:=sqrt (normSq u+normSq v)
 qgP a b (u*((r⁻¹ : ℝ):ℂ)) (v*((r⁻¹ : ℝ):ℂ))
lemma qdB {a b:Fin 4} (hab:a≠b) {u v:ℂ}
    (hX:0 < normSq u+normSq v) :
    (qhx a b u v)ᴴ*qhx a b u v=1:=by
  refine qcA hab ?_
  simp only[map_mul,nR];have hZ:sqrt (normSq u+normSq v)≠0:=(sP.mpr hX).ne'
  have hbb:sqrt (normSq u+normSq v) * sqrt (normSq u+normSq v)=normSq u+normSq v:=
    sM hX.le
  calc normSq u*((sqrt (normSq u+normSq v))⁻¹ *
        (sqrt (normSq u+normSq v))⁻¹) +
      normSq v*((sqrt (normSq u+normSq v))⁻¹ * (sqrt (normSq u+normSq v))⁻¹)
      = (sqrt (normSq u+normSq v) * sqrt (normSq u+normSq v)) * ((sqrt (normSq u+normSq v))⁻¹ * (sqrt (normSq u+normSq v))⁻¹):=by rw[hbb];ring
    _=1:=by field_simp [hZ]
lemma qcF {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 {M:E->qin} {vg:E}
 (hM:∀ r c:Fin 4,ContDiffAt ℝ ∞ (fun x=>M x r c) vg) :
 ∀ r c:Fin 8,ContDiffAt ℝ ∞ (fun x=>qhZ (M x) r c) vg:=by
 intro r c;unfold qhZ
 rcases Nat.mod_two_eq_zero_or_one r.val with hr | hr <;>
  rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc <;>
  simp only[hr,hc]
 {exact rM.contDiffAt.comp vg (hM _ _)}
 {exact (iM.contDiffAt.comp vg (hM _ _)).neg}
 {exact iM.contDiffAt.comp vg (hM _ _)}
 {exact rM.contDiffAt.comp vg (hM _ _)}
lemma qca {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
 (a b:Fin 4) (hab:a≠b) {u v:E->ℂ} {vg:E}
 (hu:ContDiffAt ℝ ∞ u vg) (hv:ContDiffAt ℝ ∞ v vg)
 (hX:0 < normSq (u vg)+normSq (v vg)) :
 ∀ r c:Fin 4,ContDiffAt ℝ ∞ (fun x=>qhx a b (u x) (v x) r c) vg:=by
 have hns:∀ {w:E->ℂ},ContDiffAt ℝ ∞ w vg →
  ContDiffAt ℝ ∞ (fun x=>normSq (w x)) vg:=fun {w} hw=>by
  have hE:(fun x=>normSq (w x)) = fun x=>(w x).re*(w x).re+(w x).im*(w x).im:=by ext x;simp[cN]
  rw[hE]
  exact ((rM.contDiffAt.comp vg hw).mul (rM.contDiffAt.comp vg hw)).add
   ((iM.contDiffAt.comp vg hw).mul
   (iM.contDiffAt.comp vg hw))
 have hbv:ContDiffAt ℝ ∞ (fun x=>normSq (u x)+normSq (v x)) vg:=
  (hns hu).add (hns hv)
 have hdf:ContDiffAt ℝ ∞ (fun x=>(sqrt (normSq (u x)+normSq (v x)))⁻¹) vg:=
  ((rAS (ne_of_gt hX)).comp vg hbv).inv (sP.mpr hX).ne'
 have hu':ContDiffAt ℝ ∞ (fun x=>u x*(((sqrt (normSq (u x)+normSq (v x)))⁻¹ : ℝ):ℂ)) vg:=
  hu.mul (oR.contDiffAt.comp vg hdf)
 have hv':ContDiffAt ℝ ∞ (fun x=>v x*(((sqrt (normSq (u x)+normSq (v x)))⁻¹ : ℝ):ℂ)) vg:=
  hv.mul (oR.contDiffAt.comp vg hdf)
 intro r c;unfold qhx qgP
 by_cases h1:r=a/\c=a
 {simp only[h1,and_self,↓reduceIte];exact hu'}
 {by_cases h2:r=a/\c=b
  {simp only[h2,hab.symm,and_self,and_false,↓reduceIte];exact ((cJ _).comp vg hv').neg}
  {by_cases h3:r=b/\c=a
   {simp only[h3,hab.symm,and_self,false_and,↓reduceIte];exact hv'}
   {by_cases h4:r=b/\c=b
    {simp only[h4,hab.symm,and_self,and_false,false_and,↓reduceIte];exact (cJ _).comp vg hu'}
    {simp only[h1,h2,h3,h4,↓reduceIte];exact aK}}}}
def GA4 (z:Fin 2->ℂ):qin:=qhx 0 1 (conj (z 0)) (z 1)
def GB4 (z:Fin 2->ℂ):qin:=qhx 2 3 ((z 1)^2) (z 0)
def GC4 (z:Fin 2->ℂ):qin:=qhx 1 3 ((z 1)^2) ((conj (z 0))^3)
def GA (z:Fin 2->ℂ):qiH:=qhZ (GA4 z)
def GB (z:Fin 2->ℂ):qiH:=qhZ (GB4 z)
def GC (z:Fin 2->ℂ):qiH:=qhZ (GC4 z)
def G8 (z:Fin 2->ℂ):qiH:=GC z*GB z*GA z
lemma qfn {z:Fin 2->ℂ} (hz:normSq (z 0)+normSq (z 1)=1) :
 0 < normSq (conj (z 0))+normSq (z 1):=by
 rw[nC,hz];norm_num
lemma qfo {z:Fin 2->ℂ} (hz:normSq (z 0)+normSq (z 1)=1) :
 0 < normSq ((z 1)^2)+normSq (z 0):=by
 rw[map_pow];have h0:0<=normSq (z 0):=nN _;have h1:0<=normSq (z 1):=nN _;nlinarith [sq_nonneg (normSq (z 1)-1/2)]
lemma qfp {z:Fin 2->ℂ} (hz:normSq (z 0)+normSq (z 1)=1) :
 0 < normSq ((z 1)^2)+normSq ((conj (z 0))^3):=by
 rw[map_pow,map_pow,nC];have h0:0<=normSq (z 0):=nN _;have h1:0<=normSq (z 1):=nN _
 by_cases h:normSq (z 0)<=1/2
 {have:1/2<=normSq (z 1):=by linarith
  have:0 < normSq (z 1)^2:=by nlinarith
  have:0<=normSq (z 0)^3:=pow_nonneg h0 3
  linarith}
 {push Not at h
  have:0 < normSq (z 0)^3:=pow_pos (by linarith) 3
  have:0<=normSq (z 1)^2:=sq_nonneg _
  linarith}
lemma qbn {a b:Fin 4} (hab:a≠b) (u v:ℂ) (l m:Fin 4->ℂ)
    (hl:∀ i,normSq (l i)=1) (hm:∀ i,normSq (m i)=1)
    (hkI:∀ i,i≠a->i≠b->l i=m i)
    (hcB:l a*l b=m a*m b) :
    qgP a b (m a*conj (l a)*u) (m b*conj (l a)*v) * Matrix.diagonal l=Matrix.diagonal m*qgP a b u v:=by
  have hkJ:∀ i,conj (l i)*l i=1:=fun i=>by
    rw[mul_comm,mJ,hl i,oR1]
  have hlinv':∀ i,l i*conj (l i)=1:=fun i=>by rw[mul_comm];exact hkJ i
  have hk1:∀ i,conj (m i)*m i=1:=fun i=>by
    rw[mul_comm,mJ,hm i,oR1]
  have hminv':∀ i,m i*conj (m i)=1:=fun i=>by rw[mul_comm];exact hk1 i
  have hcb:conj (m b)*l a*l b=m a:=by
    calc conj (m b)*l a*l b=conj (m b)*(m a*m b):=by
          rw[mul_assoc,hcB]
      _=m a*(conj (m b)*m b):=by ring
      _=m a:=by rw[hk1 b,mul_one]
  have hca:conj (m a)*l a*l b=m b:=by
    calc conj (m a)*l a*l b=conj (m a)*(m a*m b):=by
          rw[mul_assoc,hcB]
      _=(conj (m a)*m a)*m b:=by ring
      _=m b:=by rw[hk1 a,one_mul]
  ext i j;rw[Matrix.mul_diagonal,Matrix.diagonal_mul]
  by_cases hia:i=a<;>by_cases hib:i=b <;>
    by_cases hja:j=a<;>by_cases hjb:j=b
  all_goals first
    | exact absurd (hia.symm.trans hib) hab
    | exact absurd (hja.symm.trans hjb) hab
    | (simp only[qgP,hia,hib,hja,hjb,hab,hab.symm,and_self,and_false,false_and,↓reduceIte,map_mul,Complex.conj_conj,mul_zero,zero_mul]
       try (rw[if_neg (Ne.symm hja)];simp)
       try (rw[if_neg (Ne.symm hjb)];simp)
       try (by_cases hij:i=j<;>simp[hij,hkI j hja hjb])
       try (rw[mul_assoc,mul_assoc];linear_combination (m a*u)*hkJ a)
       try (linear_combination (m b*v)*hkJ a)
       try (linear_combination -(conj v)*hcb)
       try (linear_combination (conj u)*hca))
lemma qd8 {z:Fin 2->ℂ} (_hz:normSq (z 0)+normSq (z 1)=1) :
    G8 ![qhk 1*z 0,qhk 2*z 1]*qir 1=G8 z:=by
  have hfp:∀ k r:ℕ,(k+r) % 7=0->conj (qhk k)=qhk r:=by
    intro k r hkr;have hbb:qhk k*qhk r=1:=by rw[<- qfw,qbR];exact hkr
    exact mul_left_cancel₀ (qdh k)
      ((qbd (qdJ k)).trans hbb.symm)
  have hfv:∀ a b c:ℕ,(a+b) % 7=c % 7->qhk a*qhk b=qhk c:=by
    intro a b c hab;rw[<- qfw,<- qfy (a+b),<- qfy c,hab]
  have hiZ:∀ (a b:Fin 4) (α β u v:ℂ),normSq α = 1->normSq β = 1 →
      qhx a b (α * u) (β * v) = qgP a b (α * (u*(((sqrt (normSq u+normSq v))⁻¹ : ℝ):ℂ)))
          (β * (v*(((sqrt (normSq u+normSq v))⁻¹ : ℝ):ℂ))):=by
    intro a b α β u v hα hβ;unfold qhx;simp only[map_mul,hα,hβ,one_mul,mul_assoc]
  set z':Fin 2->ℂ:=![qhk 1*z 0,qhk 2*z 1];have hly:z' 0=qhk 1*z 0:=rfl;have hkY:z' 1=qhk 2*z 1:=rfl
  have hA4:GA4 z'*qh4 1=Matrix.diagonal ![1,qhk 3,qhk 3,qhk 1]*GA4 z:=by
    have hD1:qh4 1=Matrix.diagonal ![qhk 1,qhk 2,qhk 3,qhk 1]:=by simp[qh4]
    rw[hD1];have h1:conj (z' 0)=(1*conj (qhk 1))*conj (z 0):=by rw[hly];simp[map_mul]
    have h2:z' 1=(qhk 3*conj (qhk 1))*z 1:=by rw[hkY,hfp 1 6 (by decide),hfv 3 6 2 (by decide)]
    unfold GA4;rw[h1,h2,hiZ 0 1 _ _ _ _ (by simp[qdJ]) (by simp[map_mul,qdJ])]
    exact qbn (a:=0) (b:=1) (by decide) _ _
      ![qhk 1,qhk 2,qhk 3,qhk 1] ![1,qhk 3,qhk 3,qhk 1]
      (fun i=>by fin_cases i<;>simp[qdJ])
      (fun i=>by fin_cases i<;>simp[qdJ])
      (fun i hi0 hi1=>by fin_cases i<;>simp_all)
      (by change qhk 1*qhk 2=1*qhk 3;rw[one_mul];exact hfv 1 2 3 (by decide))
  have hB4:GB4 z'*Matrix.diagonal ![1,qhk 3,qhk 3,qhk 1] = Matrix.diagonal ![1,qhk 3,1,qhk 4]*GB4 z:=by
    have h1:(z' 1)^2=(1*conj (qhk 3))*((z 1)^2):=by
      rw[hkY,mul_pow,one_mul,hfp 3 4 (by decide)]
      have:qhk 2^2=qhk 4:=by rw[sq,<- qfw]
      rw[this]
    have h2:z' 0=(qhk 4*conj (qhk 3))*z 0:=by rw[hly,hfp 3 4 (by decide),hfv 4 4 1 (by decide)]
    unfold GB4;rw[h1,h2,hiZ 2 3 _ _ _ _ (by simp[qdJ]) (by simp[map_mul,qdJ])]
    exact qbn (a:=2) (b:=3) (by decide) _ _
      ![1,qhk 3,qhk 3,qhk 1] ![1,qhk 3,1,qhk 4]
      (fun i=>by fin_cases i<;>simp[qdJ])
      (fun i=>by fin_cases i<;>simp[qdJ])
      (fun i hi2 hi3=>by fin_cases i<;>simp_all)
      (by change qhk 3*qhk 1=1*qhk 4;rw[one_mul];exact hfv 3 1 4 (by decide))
  have hC4:GC4 z'*Matrix.diagonal ![1,qhk 3,1,qhk 4]=GC4 z:=by
    have h1:(z' 1)^2=(1*conj (qhk 3))*((z 1)^2):=by
      rw[hkY,mul_pow,one_mul,hfp 3 4 (by decide)]
      have:qhk 2^2=qhk 4:=by rw[sq,<- qfw]
      rw[this]
    have h2:(conj (z' 0))^3=(1*conj (qhk 3))*((conj (z 0))^3):=by
      rw[hly,map_mul,mul_pow,one_mul,hfp 1 6 (by decide),hfp 3 4 (by decide)];congr 1
      calc qhk 6^3=qhk 6*qhk 6*qhk 6:=by ring
        _=qhk 4:=by rw[hfv 6 6 5 (by decide),hfv 5 6 4 (by decide)]
    unfold GC4;rw[h1,h2,hiZ 1 3 _ _ _ _ (by simp[qdJ]) (by simp[qdJ])];have hpQ:Matrix.diagonal (![1,1,1,1]:Fin 4->ℂ)=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp
    rw[<- m1L (qhx _ _ _ _),<- hpQ]
    exact qbn (a:=1) (b:=3) (by decide) _ _
      ![1,qhk 3,1,qhk 4] ![1,1,1,1]
      (fun i=>by fin_cases i<;>simp[qdJ])
      (fun i=>by fin_cases i<;>simp)
      (fun i hi1 hi3=>by fin_cases i<;>simp_all)
      (by change qhk 3*qhk 4=1*1;rw[mul_one,<- qfw,qbR])
  unfold G8 GC GB GA qir;rw[<- qgo,<- qgo,<- qgo,<- qgo,<- qgo];congr 1
  calc GC4 z'*GB4 z'*GA4 z'*qh4 1
      = GC4 z'*GB4 z'*(GA4 z'*qh4 1):=by simp[mC]
    _=GC4 z'*(GB4 z'*Matrix.diagonal ![1,qhk 3,qhk 3,qhk 1])*GA4 z:=by rw[hA4];simp[mC]
    _=(GC4 z'*Matrix.diagonal ![1,qhk 3,1,qhk 4])*GB4 z*GA4 z:=by rw[hB4];simp[mC]
    _=GC4 z*GB4 z*GA4 z:=by rw[hC4]
lemma qhg:qip (fun x=>G8 (qiI x))=5*(16*pi^2):=by
  have hdd:ContDiff ℝ ∞ (fun w:Fin 2->ℂ=>w 0):=
    (pC 0).contDiff
  have hdb:ContDiff ℝ ∞ (fun w:Fin 2->ℂ=>w 1):=
    (pC 1).contDiff
  have hsT:IsHopfMat (fun x=>GA (qiI x)):=
    qbE (F:=GA)
      (fun z hz=>qcF (qca 0 1 (by decide) (Complex.conjCLE.contDiff.comp hdd).contDiffAt hdb.contDiffAt (qfn hz)))
      (fun z hz=>qfR (qdB (by decide) (qfn hz)))
  have hdP:IsHopfMat (fun x=>GB (qiI x)):=
    qbE (F:=GB)
      (fun z hz=>qcF (qca 2 3 (by decide) (hdb.pow 2).contDiffAt hdd.contDiffAt (qfo hz)))
      (fun z hz=>qfR (qdB (by decide) (qfo hz)))
  have hdO:IsHopfMat (fun x=>GC (qiI x)):=
    qbE (F:=GC)
      (fun z hz=>qcF (qca 1 3 (by decide) (hdb.pow 2).contDiffAt ((Complex.conjCLE.contDiff.comp hdd).pow 3).contDiffAt (qfp hz)))
      (fun z hz=>qfR (qdB (by decide) (qfp hz)))
  have hod:IsHopfMat (fun x=>GC (qiI x)*GB (qiI x)):=
    { smooth:=hdO.smooth.mul hdP.smooth
      orth:=fun x=>by
        rw[mX]
        calc (GB (qiI x))ᵀ*(GC (qiI x))ᵀ*(GC (qiI x)*GB (qiI x))
            = (GB (qiI x))ᵀ*((GC (qiI x))ᵀ*GC (qiI x))*GB (qiI x):=by simp[mC]
          _=1:=by rw[hdO.orth,m1R,hdP.orth]
      per1:=fun x=>by rw[hdO.per1,hdP.per1]
      per2:=fun x=>by rw[hdO.per2,hdP.per2]
      pole0:=fun va vb=>by
        rw[qgM 2 hdO.smooth hdP.smooth,hdO.pole0,hdP.pole0];simp
      polePi2:=fun va vb=>by
        rw[qgM 1 hdO.smooth hdP.smooth,hdO.polePi2,hdP.polePi2];simp }
  have hmu:∀ φ : ℝ,conj (exp (Complex.I*(φ : ℂ))) = exp (Complex.I*((-φ : ℝ):ℂ)):=by
    intro φ;rw[mul_comm,<- Complex.exp_conj,map_mul,cSt,Complex.conj_I];congr 1;push_cast;ring
  have hmt:∀ φ : ℝ,normSq (exp (Complex.I*(φ : ℂ)))=1:=by
    intro φ;rw[mul_comm,cN,eR,eI];simpa[sq] using cQ2 φ
  have hIA:qip (fun x=>GA (qiI x))=1*(16*pi^2):=by
    have hE:(fun x=>GA (qiI x))=fun x=>qhZ (qgP 0 1 ((cos (x 0):ℂ)*exp (Complex.I*(((-1:ℤ):ℝ)*(x 1:ℂ)+((0:ℤ):ℝ)*(x 2:ℂ)))) ((sin (x 0):ℂ)*exp (Complex.I*(((0:ℤ):ℝ)*(x 1:ℂ)+((1:ℤ):ℝ)*(x 2:ℂ))))):=by
      funext x;unfold GA GA4 qhx
      have hns:normSq (conj (qiI x 0))+normSq (qiI x 1)=1:=by rw[nC];exact qfS x
      dsimp only;rw[hns,Real.sqrt_one,inv_one,oR1,mul_one,mul_one];congr 2
      {simp only[qiI,cZ,map_mul,cSt,hmu];congr 2;push_cast;ring}
      {simp only[qiI,cO,cZ];congr 2;push_cast;ring}
    rw[hE]
    have h:=qdw 0 1 (by decide) cos sin rK rS
      (fun θ=>cQ2 θ) (-1) 0 0 1
    rw[cP2,Real.cos_zero] at h;rw[h];push_cast;ring
  have hIB:qip (fun x=>GB (qiI x))=(-2)*(16*pi^2):=by
    let rB:ℝ->ℝ:=fun θ=>sqrt (sin θ ^ 4+cos θ ^ 2)
    have hga:∀ θ,0 < sin θ ^ 4+cos θ ^ 2:=fun θ=>by
      have hcs:=cQ2 θ;nlinarith [sq_nonneg (sin θ ^ 2-1/2)]
    have hmV:ContDiff ℝ ∞ rB:=dA.mpr fun θ =>
      (rAS (ne_of_gt (hga θ))).comp θ
        ((rS.pow 4).add (rK.pow 2)).contDiffAt
    let RuB:ℝ->ℝ:=fun θ=>sin θ ^ 2/rB θ;let RvB:ℝ->ℝ:=fun θ=>cos θ / rB θ
    have hqQ:ContDiff ℝ ∞ RuB:=(rS.pow 2).div hmV
      (fun θ=>(sP.mpr (hga θ)).ne')
    have hsX:ContDiff ℝ ∞ RvB:=rK.div hmV
      (fun θ=>(sP.mpr (hga θ)).ne')
    have hsw:∀ θ,RuB θ ^ 2+RvB θ ^ 2=1:=fun θ=>by
      have hne:rB θ≠0:=(sP.mpr (hga θ)).ne';have hZ:rB θ ^ 2=sin θ ^ 4+cos θ ^ 2:=sQ (hga θ).le;simp only[RuB,RvB,div_pow,<- add_div];rw[div_eq_one_iff_eq (pow_ne_zero 2 hne),hZ];ring
    have hE:(fun x=>GB (qiI x))=fun x=>qhZ (qgP 2 3 ((RuB (x 0):ℂ)*exp (Complex.I*(((0:ℤ):ℝ)*(x 1:ℂ)+((2:ℤ):ℝ)*(x 2:ℂ)))) ((RvB (x 0):ℂ)*exp (Complex.I*(((1:ℤ):ℝ)*(x 1:ℂ)+((0:ℤ):ℝ)*(x 2:ℂ))))):=by
      funext x;unfold GB GB4 qhx
      have hns:normSq ((qiI x 1)^2)+normSq (qiI x 0) = sin (x 0)^4+cos (x 0)^2:=by
        simp only[qiI,cZ,cO,map_pow,map_mul,nR,hmt,mul_one];ring
      dsimp only;rw[hns];congr 2
      {simp only[qiI,cO,cZ,mul_pow,RuB,rB,div_eq_mul_inv,
         Complex.ofReal_mul,Complex.ofReal_pow,<- eNM]
       have hcP:(2:ℕ)*(Complex.I*(x 2:ℂ)) = Complex.I*(((0:ℤ):ℝ)*(x 1:ℂ)+((2:ℤ):ℝ)*(x 2:ℂ)):=by push_cast;ring
       rw[hcP];ring}
      {simp only[qiI,cZ,RvB,rB,div_eq_mul_inv,Complex.ofReal_mul]
       have hcP:Complex.I*(x 1:ℂ) = Complex.I*(((1:ℤ):ℝ)*(x 1:ℂ)+((0:ℤ):ℝ)*(x 2:ℂ)):=by push_cast;ring
       rw[hcP];ring}
    rw[hE];have h:=qdw 2 3 (by decide) RuB RvB hqQ hsX hsw 0 2 1 0;have h0:RuB 0=0:=by simp[RuB,rB]
    have hpi:RuB (pi/2)=1:=by simp[RuB,rB]
    rw[h0,hpi] at h;rw[h];push_cast;ring
  have hIC:qip (fun x=>GC (qiI x))=6*(16*pi^2):=by
    let rC:ℝ->ℝ:=fun θ=>sqrt (sin θ ^ 4+cos θ ^ 6)
    have hgm:∀ θ,0 < sin θ ^ 4+cos θ ^ 6:=fun θ=>by
      have hcs:=cQ2 θ
      by_cases h:cos θ ^ 2<=1/2
      {have:1/2<=sin θ ^ 2:=by linarith
       have:0 < sin θ ^ 4:=by nlinarith
       have:0<=cos θ ^ 6:=by positivity
       linarith}
      {push Not at h
       have:0 < cos θ ^ 6:=by
         have:0 < cos θ ^ 2:=by linarith
         calc cos θ ^ 6=(cos θ ^ 2)^3:=by ring
           _>0:=pow_pos this 3
       have:0<=sin θ ^ 4:=by positivity
       linarith}
    have hnc:ContDiff ℝ ∞ rC:=dA.mpr fun θ =>
      (rAS (ne_of_gt (hgm θ))).comp θ
        ((rS.pow 4).add (rK.pow 6)).contDiffAt
    let RuC:ℝ->ℝ:=fun θ=>sin θ ^ 2/rC θ;let RvC:ℝ->ℝ:=fun θ=>cos θ ^ 3/rC θ
    have hw3:ContDiff ℝ ∞ RuC:=(rS.pow 2).div hnc
      (fun θ=>(sP.mpr (hgm θ)).ne')
    have hvw:ContDiff ℝ ∞ RvC:=(rK.pow 3).div hnc
      (fun θ=>(sP.mpr (hgm θ)).ne')
    have hhv:∀ θ,RuC θ ^ 2+RvC θ ^ 2=1:=fun θ=>by
      have hne:rC θ≠0:=(sP.mpr (hgm θ)).ne';have hZ:rC θ ^ 2=sin θ ^ 4+cos θ ^ 6:=sQ (hgm θ).le;simp only[RuC,RvC,div_pow,<- add_div];rw[div_eq_one_iff_eq (pow_ne_zero 2 hne),hZ];ring
    have hE:(fun x=>GC (qiI x))=fun x=>qhZ (qgP 1 3 ((RuC (x 0):ℂ)*exp (Complex.I*(((0:ℤ):ℝ)*(x 1:ℂ)+((2:ℤ):ℝ)*(x 2:ℂ)))) ((RvC (x 0):ℂ)*exp (Complex.I*(((-3:ℤ):ℝ)*(x 1:ℂ)+((0:ℤ):ℝ)*(x 2:ℂ))))):=by
      funext x;unfold GC GC4 qhx
      have hns:normSq ((qiI x 1)^2)+normSq ((conj (qiI x 0))^3) = sin (x 0)^4+cos (x 0)^6:=by
        simp only[qiI,cZ,cO,map_pow,map_mul,nC,nR,hmt,mul_one];ring
      dsimp only;rw[hns];congr 2
      {simp only[qiI,cO,cZ,mul_pow,RuC,rC,div_eq_mul_inv,
         Complex.ofReal_mul,Complex.ofReal_pow,<- eNM]
       have hcP:(2:ℕ)*(Complex.I*(x 2:ℂ)) = Complex.I*(((0:ℤ):ℝ)*(x 1:ℂ)+((2:ℤ):ℝ)*(x 2:ℂ)):=by push_cast;ring
       rw[hcP];ring}
      {simp only[qiI,cZ,map_mul,cSt,hmu,mul_pow,
         RvC,rC,div_eq_mul_inv,Complex.ofReal_mul,Complex.ofReal_pow,<- eNM]
       have hcP:(3:ℕ)*(Complex.I*((-x 1:ℝ):ℂ)) = Complex.I*(((-3:ℤ):ℝ)*(x 1:ℂ)+((0:ℤ):ℝ)*(x 2:ℂ)):=by push_cast;ring
       rw[hcP];ring}
    rw[hE];have h:=qdw 1 3 (by decide) RuC RvC hw3 hvw hhv 0 2 (-3) 0;have h0:RuC 0=0:=by simp[RuC,rC]
    have hpi:RuC (pi/2)=1:=by simp[RuC,rC]
    rw[h0,hpi] at h;rw[h];push_cast;ring
  show qip (fun x=>(GC (qiI x)*GB (qiI x))*GA (qiI x))=5*(16*pi^2)
  rw[qgO hod hsT,qgO hdO hdP,hIC,hIB,hIA];ring
lemma qgW {z:Fin 2->ℂ} (hz:normSq (z 0)+normSq (z 1)=1) :
 ∃ x:Fin 3->ℝ,qiI x=z:=by
 set a:=sqrt (normSq (z 0));set b:=sqrt (normSq (z 1));have ha0:0<=a:=sN _;have hb0:0<=b:=sN _;have hab:a^2+b^2=1:=by rw[sQ (nN _),sQ (nN _),hz]
 have hrH:a<=1:=by nlinarith
 set θ:=Real.arccos a;have hfM:cos θ = a:=Real.cos_arccos (by linarith) hrH
 have hhF:sin θ = b:=by
  have h1:sin θ = sqrt (1-a^2):=Real.sin_arccos a;rw[h1,show 1-a^2=b^2 by linarith,Real.sqrt_sq hb0]
 refine ⟨![θ,Complex.arg (z 0),Complex.arg (z 1)],?_⟩
 ext j;fin_cases j
 {change (cos θ : ℂ)*exp (Complex.I*((z 0).arg:ℂ))=z 0;have hdh : ‖z 0‖ = a:=Complex.norm_def (z 0);rw[hfM,<- hdh,mul_comm Complex.I,Complex.norm_mul_exp_arg_mul_I]}
 {change (sin θ : ℂ)*exp (Complex.I*((z 1).arg:ℂ))=z 1;have hdh : ‖z 1‖ = b:=Complex.norm_def (z 1);rw[hhF,<- hdh,mul_comm Complex.I,Complex.norm_mul_exp_arg_mul_I]}
def qis (k:ℕ) (A:qiH):Prop:=
 Aᵀ*A=1/\A.det=1 ∧
 ∀ i j:Fin 8,(k<=i.val\/k<=j.val)->A i j=if i=j then 1 else 0
lemma qo {k:ℕ} (hk5:5<=k) (hk8:k<=8)
 {H:(Fin 2->ℂ)->qiH}
 (hcd:∀ z,normSq (z 0)+normSq (z 1)=1 → ∀ r c,ContDiffAt ℝ ∞ (fun w=>H w r c) z)
 (_hin:∀ z,normSq (z 0)+normSq (z 1)=1->qis k (H z)) :
 ∃ p:Fin k->ℝ,(∑ i:Fin k,(p i)^2=1) ∧ ∀ z:Fin 2->ℂ,normSq (z 0)+normSq (z 1)=1 →
   (fun i:Fin k=>H z ⟨i.val,by omega⟩ ⟨k-1,by omega⟩)≠p:=by
 let v:(Fin 3->ℝ)->(Fin k->ℝ):=fun x i =>
  H (qiI x) ⟨i.val,by omega⟩ ⟨k-1,by omega⟩
 have hem:ContDiff ℝ ∞ v:=by
  rw[dP];intro i
  exact dA.mpr fun x =>
   cD (g:=fun w=>H w ⟨i.val,by omega⟩ ⟨k-1,by omega⟩) (f:=qiI) x
    (hcd (qiI x) (qfS x) _ _) qeD.contDiffAt
 let Ψ : (Fin k->ℝ)->(Fin k->ℝ):=fun y =>
  y ⟨3,by omega⟩•v ![y ⟨0,by omega⟩,y ⟨1,by omega⟩,y ⟨2,by omega⟩]
 have hΨ_cd:ContDiff ℝ ∞ Ψ:=by
  have hp:∀ j:Fin k,ContDiff ℝ ∞ (fun y:Fin k->ℝ=>y j):=fun j =>
   (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _:Fin k=>ℝ) j).contDiff
  have hf8:ContDiff ℝ ∞ (fun y:Fin k->ℝ =>
   (![y ⟨0,by omega⟩,y ⟨1,by omega⟩,y ⟨2,by omega⟩]:Fin 3->ℝ)):=by
   rw[dP];intro j;fin_cases j
   {exact hp ⟨0,by omega⟩}
   {exact hp ⟨1,by omega⟩}
   {exact hp ⟨2,by omega⟩}
  exact (hp ⟨3,by omega⟩).smul (hem.comp hf8)
 have hdZ:∀ y:Fin k->ℝ,(fderiv ℝ Ψ y).det=0:=by
  intro y;set hdw:Fin k->ℝ:=Pi.single ⟨k-1,by omega⟩ 1
  have hvT:hdw≠0:=by
   intro h0
   have:=gF h0 ⟨k-1,by omega⟩
   simp[hdw] at this
  have hiN:(fderiv ℝ Ψ y) hdw=0:=by
   have hhK:(fun t:ℝ=>Ψ (y+t•hdw))=fun _=>Ψ y:=by
    ext t i
    have hfD:∀ j:Fin k,j.val < 4->(y+t•hdw) j=y j:=by
     intro j hj
     have hne:j≠⟨k-1,by omega⟩:=fun h=>by
      have:=gA Fin.val h;dsimp only at this;omega
     simp[hdw,pN hne]
    simp only[Ψ,Pi.smul_apply,smul_eq_mul,hfD ⟨0,by omega⟩ (by dsimp;omega),hfD ⟨1,by omega⟩ (by dsimp;omega),hfD ⟨2,by omega⟩ (by dsimp;omega),hfD ⟨3,by omega⟩ (by dsimp;omega)]
   have hγ : HasDerivAt (fun t:ℝ=>y+t•hdw) hdw 0:=by simpa using ((hasDerivAt_id (0:ℝ)).smul_const hdw).const_add y
   have hf:=(hΨ_cd.differentiable (by simp) y).hasFDerivAt;have h0':y+(0:ℝ)•hdw=y:=by simp
   rw[<- h0'] at hf;have h1:=hf.comp_hasDerivAt 0 hγ;simp only[zero_smul,add_zero] at h1;have hrg:(Ψ ∘ fun t:ℝ=>y+t•hdw)=fun _=>Ψ y:=hhK;rw[hrg] at h1;exact h1.unique (hasDerivAt_const 0 (Ψ y))
  change LinearMap.det (fderiv ℝ Ψ y).toLinearMap=0
  by_contra hne
  have hlr:IsUnit (fderiv ℝ Ψ y).toLinearMap:=
   (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne)
  rcases hlr with ⟨u,hu⟩
  have hvp:Function.Injective (fderiv ℝ Ψ y).toLinearMap:=by
   intro a b hab
   have hbh:∀ v,(↑u⁻¹ : Module.End ℝ (Fin k->ℝ)) ((fderiv ℝ Ψ y).toLinearMap v)=v:=by
    intro v;rw[<- hu];exact LinearMap.congr_fun (show (↑u⁻¹ : Module.End ℝ (Fin k->ℝ)) * ↑u=1 from u.inv_mul) v
   have:=gA (fun w=>(↑u⁻¹ : Module.End ℝ (Fin k->ℝ)) w) hab
   rw[hbh a,hbh b] at this;exact this
  exact hvT (hvp (by simpa using hiN))
 have hvj:volume (Ψ '' univ)=0:=by
  have hle:=MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv volume MeasurableSet.univ
   (fun y _=>(hΨ_cd.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
  simp only[hdZ,abs_zero,ENNReal.ofReal_zero,MeasureTheory.lintegral_zero,nonpos_iff_eq_zero] at hle;exact hle
 let hfW:Set (Fin k->ℝ):={ w | 1 < ∑ i:Fin k,(w i)^2/\∑ i:Fin k,(w i)^2 < 4 }
 have hqz:IsOpen hfW:=by
  have hn4:Continuous (fun w:Fin k->ℝ=>∑ i:Fin k,(w i)^2):=
   continuous_finsetSum _ fun i _=>(cP i).pow 2
  exact (isOpen_lt cK hn4).inter (isOpen_lt hn4 cK)
 have hxw:hfW.Nonempty:=by
  refine ⟨Pi.single (M:=fun _:Fin k=>ℝ) ⟨0,by omega⟩ (3/2:ℝ),?_,?_⟩
  {show 1 < ∑ i:Fin k,(Pi.single (M:=fun _:Fin k=>ℝ) ⟨0,by omega⟩ (3/2:ℝ) i)^2
   rw[sE (⟨0,by omega⟩:Fin k) (fun j _ hj=>by simp[pN hj]) (fun h=>absurd (mU _) h)];simp;norm_num}
  {show ∑ i:Fin k,(Pi.single (M:=fun _:Fin k=>ℝ) ⟨0,by omega⟩ (3/2:ℝ) i)^2 < 4
   rw[sE (⟨0,by omega⟩:Fin k) (fun j _ hj=>by simp[pN hj]) (fun h=>absurd (mU _) h)];simp;norm_num}
 have hpF:0 < volume hfW:=hqz.measure_pos volume hxw
 have hgR:¬ hfW⊆Ψ '' univ:=by
  intro hbd;have hle:volume hfW<=volume (Ψ '' univ):=measure_mono hbd;rw[hvj] at hle;exact (ne_of_gt hpF) (le_antisymm hle bot_le)
 rw[Set.not_subset] at hgR;rcases hgR with ⟨w,htC,hsR⟩;have hmX:0 < ∑ i:Fin k,(w i)^2:=by linarith [htC.1]
 set r:=sqrt (∑ i:Fin k,(w i)^2);have hn3:0 < r:=sP.mpr hmX
 refine ⟨r⁻¹•w,?_,?_⟩
 {simp only[Pi.smul_apply,smul_eq_mul,mul_pow,<- fML];have hZ:r^2 = ∑ i:Fin k,(w i)^2:=sQ hmX.le;rw[<- hZ];field_simp [hn3.ne']}
 {intro z hz hjL
  rcases qgW hz with ⟨x,hx⟩
  let y:Fin k->ℝ:=fun j =>
   if j.val=0 then x 0
   else if j.val=1 then x 1
   else if j.val=2 then x 2
   else if j.val=3 then r
   else 0
  apply hsR
  refine ⟨y,mem_univ _,?_⟩
  have hf8:(![y ⟨0,by omega⟩,y ⟨1,by omega⟩,y ⟨2,by omega⟩]:Fin 3->ℝ)=x:=by ext j;fin_cases j<;>simp[y]
  have hy3:y ⟨3,by omega⟩=r:=by simp[y]
  simp only[Ψ,hf8,hy3];have hjj:v x=r⁻¹•w:=by simpa[v,hx] using hjL
  rw[hjj,smul_smul,mul_inv_cancel₀ hn3.ne',one_smul]}
def qfq (u:Fin 8->ℝ):qiH:=
 fun i j=>(if i=j then 1 else 0)-2/qiK u u*(u i*u j)
lemma qcG (u:Fin 8->ℝ):(qfq u)ᵀ=qfq u:=by ext i j;simp[qfq,mul_comm,eq_comm]
lemma qcH {u:Fin 8->ℝ} (hu:qiK u u≠0) :
 (qfq u)ᵀ*qfq u=1:=by
 rw[qcG];ext i j;rw[mA]
 have hE : ∑ l:Fin 8,qfq u i l*qfq u l j = (if i=j then 1 else 0)-4/qiK u u*(u i*u j) + (4/(qiK u u)^2*(u i*u j))*qiK u u:=by
  simp only[qfq,sub_mul,mul_sub,Finset.sum_sub_distrib]
  have h1 : ∑ l:Fin 8,(if i=l then (1:ℝ) else 0)*(if l=j then 1 else 0) = if i=j then 1 else 0:=by
   rw[sE i]
   {simp}
   {intro l _ hli;simp[Ne.symm hli]}
   {intro h;exact absurd (mU _) h}
  have h2 : ∑ l:Fin 8,(if i=l then (1:ℝ) else 0)*(2/qiK u u*(u l*u j)) = 2/qiK u u*(u i*u j):=by
   rw[sE i]
   {simp}
   {intro l _ hli;simp[Ne.symm hli]}
   {intro h;exact absurd (mU _) h}
  have h3 : ∑ l:Fin 8,(2/qiK u u*(u i*u l))*(if l=j then 1 else 0) = 2/qiK u u*(u i*u j):=by
   rw[sE j]
   {simp}
   {intro l _ hlj;simp[hlj]}
   {intro h;exact absurd (mU _) h}
  have h4 : ∑ l:Fin 8,(2/qiK u u*(u i*u l))*(2/qiK u u*(u l*u j)) = (4/(qiK u u)^2*(u i*u j))*qiK u u:=by
   simp only[qiK,fML]
   refine sG rfl fun l _=>?_
   ring
  rw[h1,h2,h3,h4];ring
 rw[hE];simp only[mO];field_simp [hu];ring
lemma qC {w e:Fin 8->ℝ} (hw:qiK w w=1) (he:qiK e e=1)
 (hne:qiK (w+e) (w+e)≠0) :
 (qfq (w+e)).mulVec w=-e:=by
 have hmj:qiK (w+e) (w+e)=2*(1+qiK w e):=by rw[qeH,qd3,qd3,hw,he,qgT e w];ring
 have hvQ:qiK (w+e) w=1+qiK w e:=by rw[qeH,hw,qgT e w]
 ext i;simp only[Matrix.mulVec,dotProduct,qfq,sub_mul,Finset.sum_sub_distrib,Pi.neg_apply]
 have h1 : ∑ j:Fin 8,(if i=j then (1:ℝ) else 0)*w j=w i:=by
  rw[sE i]
  {simp}
  {intro j _ hji;simp[Ne.symm hji]}
  {intro h;exact absurd (mU _) h}
 have h2 : ∑ j:Fin 8,(2/qiK (w+e) (w+e)*((w+e) i*(w+e) j))*w j = (2/qiK (w+e) (w+e)*(w+e) i)*qiK (w+e) w:=by
  simp only[qiK,fML]
  refine sG rfl fun j _=>?_
  ring
 rw[h1,h2,hvQ,hmj];have hne':1+qiK w e≠0:=by intro h;apply hne;rw[hmj,h];ring
 simp only[Pi.add_apply];field_simp [hne'];ring
lemma qdC {k:ℕ} (hk5:5<=k) (hk8:k<=8)
    {H:(Fin 2->ℂ)->qiH}
    (hcd:∀ z,normSq (z 0)+normSq (z 1)=1 → ∀ r c,ContDiffAt ℝ ∞ (fun w=>H w r c) z)
    (hin:∀ z,normSq (z 0)+normSq (z 1)=1->qis k (H z))
    (hdf:∀ z,normSq (z 0)+normSq (z 1)=1 → H ![qhk 1*z 0,qhk 2*z 1]=H z) :
    ∃ H':(Fin 2->ℂ)->qiH,(∀ z,normSq (z 0)+normSq (z 1)=1 → ∀ r c,ContDiffAt ℝ ∞ (fun w=>H' w r c) z) ∧ (∀ z,normSq (z 0)+normSq (z 1)=1->qis (k-1) (H' z)) ∧ (∀ z,normSq (z 0)+normSq (z 1)=1 → H' ![qhk 1*z 0,qhk 2*z 1]=H' z) ∧ qip (fun x=>H' (qiI x))=qip (fun x=>H (qiI x)):=by
  rcases qo hk5 hk8 hcd hin with ⟨p,hoH,hrL⟩;set hW:Fin 8:=⟨k-1,by omega⟩;let e8:Fin 8->ℝ:=Pi.single hW 1;let p8:Fin 8->ℝ:=fun i=>if hi:i.val < k then p ⟨i.val,hi⟩ else 0
  have hfh:qiK e8 e8=1:=by
    simp only[qiK,e8];rw[sE hW]
    {simp}
    {intro j _ hj;simp[pN hj]}
    {intro h;exact absurd (mU _) h}
  have hsH:qiK p8 p8=1:=by
    have hE:qiK p8 p8 = ∑ i:Fin k,(p i)^2:=by
      unfold qiK;rw[<- Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fun i:Fin k=>(⟨i.val,by omega⟩:Fin 8))))]
      {rw[Finset.sum_image (f:=fun x=>p8 x*p8 x)
         (g:=fun i:Fin k=>(⟨i.val,by omega⟩:Fin 8))
         (fun a _ b _ h=>Fin.ext (by simpa using gA Fin.val h))]
       refine sG rfl fun i _=>?_
       simp[p8,i.2,sq]}
      {intro j _ hj
       have hge:¬ j.val < k:=by
         intro hlt;apply hj;rw[fMI];exact ⟨⟨j.val,hlt⟩,mU _,Fin.ext rfl⟩
       simp[p8,hge]}
    rw[hE,hoH]
  have hqt:∃ vr:qiH,qis k vr/\vr.mulVec p8=-e8:=by
    let hej:qiH:=Matrix.diagonal fun i:Fin 8 =>
      if i=0\/i=hW then (-1:ℝ) else 1
    have hwb:qis k hej:=by
      refine ⟨?_,?_,?_⟩
      {ext i j
       rw[mA,sE i]
       {by_cases hij:i=j
        {subst hij;simp only[hej,mT,Matrix.diagonal_apply_eq,
           Matrix.one_apply_eq];split_ifs<;>norm_num}
        {simp[hej,mT,hij]}}
       {intro l _ hli;simp[hej,mT,hli]}
       {intro h;exact absurd (mU _) h}}
      {rw[Matrix.det_diagonal]
       have hne:(0:Fin 8)≠hW:=by intro h;have:=gA Fin.val h;simp[hW] at this;omega
       rw[<- Finset.prod_subset (Finset.subset_univ ({0,hW}:Finset (Fin 8)))]
       {rw[Finset.prod_pair hne];simp}
       {intro j _ hj
        simp only[Finset.mem_insert,fMS,not_or] at hj;simp[hj.1,hj.2]}}
      {intro i j hij
       by_cases h:i=j
       {subst h
        have h1:i≠0:=by intro h0;subst h0;omega
        have h2:i≠hW:=by intro hl;subst hl;simp[hW] at hij;omega
        simp[hej,h1,h2]}
       {simp[hej,h]}}
    by_cases hpm:p8=-e8
    {refine ⟨1,⟨by simp,by simp,fun i j _=>by simp[mO]⟩,by simp[hpm]⟩}
    {by_cases hpp:p8=e8
     {refine ⟨hej,hwb,?_⟩
      rw[hpp];ext i;simp only[hej,Matrix.mulVec_diagonal,e8,Pi.neg_apply]
      by_cases hi:i=hW
      {subst hi;simp}
      {simp[pN hi]}}
     ·
       have hjt:qiK (p8+e8) (p8+e8)≠0:=by
         intro h0;have hpe:p8+e8=0:=(q7 _).mp h0;exact hpm (eq_neg_of_add_eq_zero_left hpe)
       let S0:qiH:=Matrix.diagonal fun i:Fin 8=>if i=0 then (-1:ℝ) else 1;let vr:qiH:=S0*qfq (p8+e8)
       have htN:S0ᵀ*S0=1:=by
         ext i j;rw[mA,sE i]
         {by_cases hij:i=j
          {subst hij;simp only[S0,mT,Matrix.diagonal_apply_eq,
             Matrix.one_apply_eq];split_ifs<;>norm_num}
          {simp[S0,mT,hij]}}
         {intro l _ hli;simp[S0,mT,hli]}
         {intro h;exact absurd (mU _) h}
       have hop:S0.det=-1:=by
         rw[Matrix.det_diagonal];rw[<- Finset.prod_subset (Finset.subset_univ ({0}:Finset (Fin 8)))]
         {simp}
         {intro j _ hj;simp only[fMS] at hj;simp[hj]}
       have htA:(qfq (p8+e8)).det=-1:=by
         have hqA:∃ m:Fin 8,(p8+e8) m≠0:=by
           by_contra hall;push Not at hall
           exact hjt ((q7 _).mpr (funext hall))
         rcases hqA with ⟨m,hm⟩;let s:ℝ:=if 0 < (p8+e8) m then 1 else -1;let em:Fin 8->ℝ:=s•Pi.single m 1;let γu:ℝ->Fin 8->ℝ:=fun t=>(1-smoothTransition t)•(p8+e8) + smoothTransition t•em
         have hγu_ne:∀ t:ℝ,qiK (γu t) (γu t)≠0:=by
           intro t h0;have hcV:=(q7 _).mp h0;have hcm:=gF hcV m;simp only[γu,em,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_eq_same,mul_one,Pi.zero_apply] at hcm;have hτ0:=Real.smoothTransition.nonneg t;have hτ1:=Real.smoothTransition.le_one t;have hm':p8 m+e8 m≠0:=hm
           by_cases hX:0 < (p8+e8) m
           {have hpos':0 < p8 m+e8 m:=hX
            simp only[s,if_pos hX] at hcm
            by_cases ht0:smoothTransition t=0
            {rw[ht0] at hcm;linarith}
            {have:0 < smoothTransition t:=lt_of_le_of_ne hτ0 (Ne.symm ht0)
             have:0<=(1-smoothTransition t)*(p8 m+e8 m):=by nlinarith
             linarith}}
           {have hneg':p8 m+e8 m < 0:=lt_of_le_of_ne (not_lt.mp hX) hm'
            simp only[s,if_neg hX] at hcm
            by_cases ht0:smoothTransition t=0
            {rw[ht0] at hcm;linarith}
            {have:0 < smoothTransition t:=lt_of_le_of_ne hτ0 (Ne.symm ht0)
             have:(1-smoothTransition t)*(p8 m+e8 m)<=0:=by nlinarith
             linarith}}
         have hγu_cont:∀ r c:Fin 8,Continuous (fun t=>qfq (γu t) r c):=by
           intro r c
           have hγc:∀ i:Fin 8,Continuous (fun t=>γu t i):=fun i =>
             ((cK.sub Real.smoothTransition.continuous).mul cK).add
               (Real.smoothTransition.continuous.mul cK)
           have hdc:Continuous (fun t=>qiK (γu t) (γu t)):=
             continuous_finsetSum _ fun i _=>(hγc i).mul (hγc i)
           exact cK.sub ((cK.div hdc hγu_ne).mul ((hγc r).mul (hγc c)))
         have heL:=qj hγu_cont
           (fun t=>qcH (hγu_ne t)) 0 1
         have h0 : γu 0=p8+e8:=by simp[γu,sT0 le_rfl]
         have h1 : γu 1=em:=by simp[γu,sT1 le_rfl]
         rw[h0,h1] at heL;rw[heL]
         have hoV:qfq em=Matrix.diagonal (fun i:Fin 8=>if i=m then (-1:ℝ) else 1):=by
           have hs2:s*s=1:=by
             by_cases h:0 < (p8+e8) m
             {simp only[s,if_pos h];norm_num}
             {simp only[s,if_neg h];norm_num}
           have huB:qiK em em=1:=by
             simp only[qiK,em,Pi.smul_apply,smul_eq_mul];rw[sE m]
             {simp[hs2]}
             {intro j _ hj;simp[pN hj]}
             {intro h;exact absurd (mU _) h}
           ext i j;simp only[qfq,huB,div_one,Matrix.diagonal_apply,em,Pi.smul_apply,smul_eq_mul]
           by_cases hi:i=m<;>by_cases hj:j=m<;>by_cases hij:i=j
           all_goals simp_all [pN]
           nlinarith
         rw[hoV,Matrix.det_diagonal];rw[<- Finset.prod_subset (Finset.subset_univ ({m}:Finset (Fin 8)))]
         {simp}
         {intro j _ hj;simp only[fMS] at hj;simp[hj]}
       refine ⟨vr,⟨?_,?_,?_⟩,?_⟩
       {simp only[vr,mX]
        calc (qfq (p8+e8))ᵀ*S0ᵀ*(S0*qfq (p8+e8))
            = (qfq (p8+e8))ᵀ*(S0ᵀ*S0)*qfq (p8+e8):=by simp[mC]
          _=1:=by rw[htN,m1R,qcH hjt]}
       {simp only[vr,mDM,hop,htA];ring}
       {intro i j hij
        have hnr:∀ l:Fin 8,k<=l.val->(p8+e8) l=0:=by
          intro l hl;have hne:l≠hW:=by intro h;subst h;simp[hW] at hl;omega
          have hlt:¬ l.val < k:=by omega
          simp[p8,e8,hlt,pN hne]
        simp only[vr,S0,Matrix.diagonal_mul];rcases hij with hi | hj
        {have hi0:i≠0:=by intro h;subst h;omega
         simp only[if_neg hi0,one_mul,qfq,hnr i hi,zero_mul,mul_zero,sub_zero]}
        {have hhi:qfq (p8+e8) i j=if i=j then 1 else 0:=by
           simp[qfq,hnr j hj]
         rw[hhi]
         by_cases hij':i=j
         {subst hij'
          have hi0:i≠0:=by intro h;subst h;omega
          simp[hi0]}
         {simp[hij']}}}
       {simp only[vr,<- mVV,qC hsH hfh hjt]
        ext i;simp only[S0,Matrix.mulVec_diagonal,Pi.neg_apply,e8]
        by_cases hi:i=hW
        {subst hi
         have hrs:hW≠0:=by intro h;have:=gA Fin.val h;simp[hW] at this;omega
         simp[hrs]}
        {simp[pN hi]}}}
  rcases hqt with ⟨vr,heR,hwL⟩;let H₁ : (Fin 2->ℂ)->qiH:=fun z=>vr*H z
  have hmL:∀ z,normSq (z 0)+normSq (z 1)=1 →
      ∀ r c,ContDiffAt ℝ ∞ (fun w=>H₁ w r c) z:=by
    intro z hz r c;have hE:(fun w=>H₁ w r c)=fun w=>∑ l:Fin 8,vr r l*H w l c:=by ext w;simp[H₁,mA]
    rw[hE];exact cSum fun l _=>aK.mul (hcd z hz l c)
  have heY:∀ z,normSq (z 0)+normSq (z 1)=1->qis k (H₁ z):=by
    intro z hz;have hH:=hin z hz
    refine ⟨?_,?_,?_⟩
    {simp only[H₁,mX]
     calc (H z)ᵀ*vrᵀ*(vr*H z)=(H z)ᵀ*(vrᵀ*vr)*H z:=by simp[mC]
       _=1:=by rw[heR.1,m1R,hH.1]}
    {simp[H₁,mDM,heR.2.1,hH.2.1]}
    {intro i j hij
     simp only[H₁];rw[mA];rcases hij with hi | hj
     {rw[sE i]
      {rw[heR.2.2 i i (Or.inl hi),if_pos rfl,one_mul,hH.2.2 i j (Or.inl hi)]}
      {intro l _ hli;rw[heR.2.2 i l (Or.inl hi),if_neg (Ne.symm hli),zero_mul]}
      {intro h;exact absurd (mU _) h}}
     {rw[sE j]
      {rw[hH.2.2 j j (Or.inr hj),if_pos rfl,mul_one,heR.2.2 i j (Or.inr hj)]}
      {intro l _ hlj;rw[hH.2.2 l j (Or.inr hj),if_neg hlj,mul_zero]}
      {intro h;exact absurd (mU _) h}}}
  have hlV:∀ z,normSq (z 0)+normSq (z 1)=1 →
      H₁ ![qhk 1*z 0,qhk 2*z 1]=H₁ z:=fun z hz=>by simp[H₁,hdf z hz]
  let hN:(Fin 2->ℂ)->Fin 8->ℝ:=fun z i=>H₁ z i hW
  have hgW:∀ z,normSq (z 0)+normSq (z 1)=1 →
      qiK (hN z) (hN z)=1:=by
    intro z hz;have hbF:=(heY z hz).1;have h1:=gF (gF hbF hW) hW;simpa[qiK,hN,mA,mT] using h1
  have hpM:∀ z,normSq (z 0)+normSq (z 1)=1 →
      hN z≠-e8:=by
    intro z hz hE;have htJ:hN z=vr.mulVec (fun i=>H z i hW):=by ext i;simp[hN,H₁,mA,Matrix.mulVec,dotProduct]
    have hvX:vr.mulVec (fun i=>H z i hW)=vr.mulVec p8:=by rw[<- htJ,hE,hwL]
    have hsY:(fun i=>H z i hW)=p8:=by
      have:=gA (fun v=>vrᵀ.mulVec v) hvX
      simpa[mVV,heR.1] using this
    apply hrL z hz;ext i
    have:=gF hsY ⟨i.val,by omega⟩
    simpa[p8,i.2] using this
  have hlJ:∀ z,normSq (z 0)+normSq (z 1)=1->-1 < hN z hW:=by
    intro z hz;have hea:=hgW z hz
    have hle:(hN z hW)^2<=1:=by
      rw[<- hea,qiK];have hbD:hW∈(Finset.univ:Finset (Fin 8)):=mU _
      have:=sL (f:=fun i:Fin 8=>hN z i*hN z i)
        (fun i _=>mul_self_nonneg _) hbD
      simpa[sq] using this
    have hge : -1<=hN z hW:=by nlinarith
    refine lt_of_le_of_ne hge fun hE=>hpM z hz ?_
    ext i
    by_cases hi:i=hW
    {subst hi;simp[e8,<- hE]}
    {have hkI : ∑ j∈Finset.univ.erase hW,hN z j*hN z j=0:=by
       have hcN:=Finset.add_sum_erase Finset.univ (fun j:Fin 8=>hN z j*hN z j)
         (mU hW)
       rw[show ∑ j:Fin 8,hN z j*hN z j=1 from hea,<- hE] at hcN;linarith
     have h0:=(Finset.sum_eq_zero_iff_of_nonneg (fun j _=>mul_self_nonneg _)).mp hkI i
       (Finset.mem_erase.mpr ⟨hi,mU _⟩)
     simp[e8,pN hi,mul_self_eq_zero.mp h0]}
  let hck:qiH:=Matrix.diagonal fun i:Fin 8=>if i=hW then (-1:ℝ) else 1
  have hoM:hckᵀ*hck=1:=by
    ext i j;rw[mA,sE i]
    {by_cases hij:i=j
     {subst hij;simp only[hck,mT,Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq];split_ifs<;>norm_num}
     {simp[hck,mT,hij]}}
    {intro l _ hli;simp[hck,mT,hli]}
    {intro h;exact absurd (mU _) h}
  let hba:ℝ × (Fin 2->ℂ)->Fin 8->ℝ:=fun p =>
    smoothTransition p.1•hN p.2+(1-smoothTransition p.1)•e8
  have hkB:∀ t:ℝ,∀ z:Fin 2->ℂ,normSq (z 0)+normSq (z 1)=1 →
      0 < qiK (hba (t,z)) (hba (t,z)):=by
    intro t z hz;set τ:=smoothTransition t;have hτ0:0 <= τ:=Real.smoothTransition.nonneg t;have hτ1 : τ <= 1:=Real.smoothTransition.le_one t
    have hgk:qiK (hN z) e8=hN z hW:=by
      simp only[qiK,e8];rw[sE hW]
      {simp}
      {intro j _ hj;simp[pN hj]}
      {intro h;exact absurd (mU _) h}
    have hbN:qiK (hba (t,z)) (hba (t,z)) = (2 * τ - 1)^2+2 * τ * (1 - τ)*(1+hN z hW):=by
      simp only[hba,qeH,qd3,qd4,qdy,hgW z hz,hfh,qgT e8 (hN z),hgk];ring
    rw[hbN];have hgt:=hlJ z hz
    by_cases hnM : τ = 1/2
    {rw[hnM];nlinarith}
    {have h1:0 < (2 * τ - 1)^2:=sq_pos_of_ne_zero (by intro h;apply hnM;linarith)
     have h2:0<=1 - τ:=by linarith
     have h3:0<=1+hN z hW:=by linarith
     have h4:0<=2 * τ * (1 - τ)*(1+hN z hW):=by positivity
     linarith}
  let hbt:ℝ × (Fin 2->ℂ)->Fin 8->ℝ:=fun p =>
    (sqrt (qiK (hba p) (hba p)))⁻¹•hba p
  have hrl:∀ t:ℝ,∀ z:Fin 2->ℂ,normSq (z 0)+normSq (z 1)=1 →
      qiK (hbt (t,z)) (hbt (t,z))=1:=by
    intro t z hz;have hX:=hkB t z hz;have hne:sqrt (qiK (hba (t,z)) (hba (t,z)))≠0:=(sP.mpr hX).ne';have hdf:(sqrt (qiK (hba (t,z)) (hba (t,z))))⁻¹ * ((sqrt (qiK (hba (t,z)) (hba (t,z))))⁻¹ * (sqrt (qiK (hba (t,z)) (hba (t,z))) * sqrt (qiK (hba (t,z)) (hba (t,z)))))=1:=by field_simp [hne]
    rw[sM hX.le] at hdf;simpa[hbt,qd4,qdy] using hdf
  have hkm:∀ t:ℝ,∀ z:Fin 2->ℂ,normSq (z 0)+normSq (z 1)=1 →
      0 < qiK (hbt (t,z)+e8) (hbt (t,z)+e8):=by
    intro t z hz;have hX:=hkB t z hz;have hτ0:0<=smoothTransition t:=Real.smoothTransition.nonneg t;have hτ1:smoothTransition t<=1:=Real.smoothTransition.le_one t;have hgt:=hlJ z hz
    have htk : -sqrt (qiK (hba (t,z)) (hba (t,z))) < hba (t,z) hW:=by
      have hrp:=sP.mpr hX
      by_cases hnn:0<=hba (t,z) hW
      {linarith}
      {push Not at hnn
       have hiM:hba (t,z) hW = smoothTransition t*hN z hW+(1-smoothTransition t):=by simp[hba,e8]
       have hgk:qiK (hN z) e8=hN z hW:=by
         simp only[qiK,e8];rw[sE hW]
         {simp}
         {intro j _ hj;simp[pN hj]}
         {intro h;exact absurd (mU _) h}
       have hdB:qiK (hba (t,z)) (hba (t,z))-(hba (t,z) hW)^2 = (smoothTransition t)^2*(1-(hN z hW)^2):=by
         rw[hiM];simp only[hba,qeH,qd3,qd4,qdy,hgW z hz,hfh,qgT e8 (hN z),hgk];ring
       have hτp:0 < smoothTransition t:=by
         by_contra hle;push Not at hle
         have h0:smoothTransition t=0:=le_antisymm hle hτ0;rw[hiM,h0] at hnn;linarith
       have hxP:hN z hW < 0:=by
         by_contra hge;push Not at hge
         rw[hiM] at hnn;nlinarith
       have hyA:0 < 1-(hN z hW)^2:=by nlinarith
       have hxO:(hba (t,z) hW)^2 < qiK (hba (t,z)) (hba (t,z)):=by
         have:0 < (smoothTransition t)^2*(1-(hN z hW)^2):=by positivity
         linarith
       have hyk:(sqrt (qiK (hba (t,z)) (hba (t,z))))^2 = qiK (hba (t,z)) (hba (t,z)):=sQ hX.le;nlinarith}
    have hgk:qiK (hbt (t,z)) e8=hbt (t,z) hW:=by
      simp only[qiK,e8];rw[sE hW]
      {simp}
      {intro j _ hj;simp[pN hj]}
      {intro h;exact absurd (mU _) h}
    have hbN:qiK (hbt (t,z)+e8) (hbt (t,z)+e8)=2*(1+hbt (t,z) hW):=by
      rw[qeH,qd3,qd3,hrl t z hz,hfh,qgT e8 (hbt (t,z)),hgk];ring
    rw[hbN];have hrp:=sP.mpr hX
    have hxX : -1 < hbt (t,z) hW:=by
      simp only[hbt,Pi.smul_apply,smul_eq_mul];rw[<- mul_lt_mul_iff_right₀ hrp]
      calc sqrt (qiK (hba (t,z)) (hba (t,z)))*(-1:ℝ)
          = -sqrt (qiK (hba (t,z)) (hba (t,z))):=by ring
        _ < hba (t,z) hW:=htk
        _=sqrt (qiK (hba (t,z)) (hba (t,z))) * ((sqrt (qiK (hba (t,z)) (hba (t,z))))⁻¹ * hba (t,z) hW):=by field_simp [hrp.ne']
    linarith
  let hb6:ℝ × (Fin 2->ℂ)->qiH:=fun p =>
    hck*qfq (hbt p+e8)*H₁ p.2
  have hic:∀ t:ℝ,∀ z:Fin 2->ℂ,normSq (z 0)+normSq (z 1)=1 →
      ∀ r c:Fin 8,ContDiffAt ℝ ∞ (fun p=>hb6 p r c) (t,z):=by
    intro t z hz
    have hτ : ContDiffAt ℝ ∞ (fun p:ℝ × (Fin 2->ℂ)=>smoothTransition p.1) (t,z):=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffAt
    have hoh:∀ i:Fin 8,ContDiffAt ℝ ∞ (fun p:ℝ × (Fin 2->ℂ)=>hN p.2 i) (t,z):=fun i =>
      (hmL z hz i hW).comp (t,z) contDiff_snd.contDiffAt
    have hkg:∀ i:Fin 8,ContDiffAt ℝ ∞ (fun p:ℝ × (Fin 2->ℂ)=>hba p i) (t,z):=fun i =>
      (hτ.mul (hoh i)).add ((aK.sub hτ).mul aK)
    have ho0:ContDiffAt ℝ ∞ (fun p:ℝ × (Fin 2->ℂ)=>qiK (hba p) (hba p)) (t,z):=
      cSum fun i _=>(hkg i).mul (hkg i)
    have hX:=hkB t z hz
    have hlb:ContDiffAt ℝ ∞
        (fun p:ℝ × (Fin 2->ℂ)=>(sqrt (qiK (hba p) (hba p)))⁻¹) (t,z):=
      ((rAS (ne_of_gt hX)).comp (t,z) ho0).inv (sP.mpr hX).ne'
    have hbX:∀ i:Fin 8,ContDiffAt ℝ ∞ (fun p:ℝ × (Fin 2->ℂ)=>(hbt p+e8) i) (t,z):=fun i =>
      (hlb.mul (hkg i)).add aK
    have hpv:ContDiffAt ℝ ∞
        (fun p:ℝ × (Fin 2->ℂ)=>qiK (hbt p+e8) (hbt p+e8)) (t,z):=
      cSum fun i _=>(hbX i).mul (hbX i)
    have hsz:∀ r c:Fin 8,ContDiffAt ℝ ∞
        (fun p:ℝ × (Fin 2->ℂ)=>qfq (hbt p+e8) r c) (t,z):=fun r c =>
      aK.sub ((aK.div hpv (ne_of_gt (hkm t z hz))).mul ((hbX r).mul (hbX c)))
    intro r c;have hE:(fun p=>hb6 p r c) = fun p=>∑ l:Fin 8,(∑ s:Fin 8,hck r s*qfq (hbt p+e8) s l)*H₁ p.2 l c:=by ext p;simp[hb6,mA]
    rw[hE]
    exact cSum fun l _ =>
      (cSum fun s _=>aK.mul (hsz s l)).mul
        ((hmL z hz l c).comp (t,z) contDiff_snd.contDiffAt)
  have hkW:∀ t:ℝ,∀ z:Fin 2->ℂ,normSq (z 0)+normSq (z 1)=1 →
      (hb6 (t,z))ᵀ*hb6 (t,z)=1:=by
    intro t z hz;have hhh:=qcH (ne_of_gt (hkm t z hz));have h1:=(heY z hz).1;simp only[hb6,mX]
    calc (H₁ z)ᵀ*((qfq (hbt (t,z)+e8))ᵀ*hckᵀ) *
          (hck*qfq (hbt (t,z)+e8)*H₁ z)
        = (H₁ z)ᵀ*((qfq (hbt (t,z)+e8))ᵀ*(hckᵀ*hck) * qfq (hbt (t,z)+e8))*H₁ z:=by simp[mC]
      _=1:=by rw[hoM,m1R,hhh,m1R,h1]
  have hnj:∀ z,normSq (z 0)+normSq (z 1)=1->hb6 (0,z)=H₁ z:=by
    intro z hz;have hqF:hba (0,z)=e8:=by ext i;simp[hba,sT0 le_rfl]
    have hdn:hbt (0,z)=e8:=by simp[hbt,hqF,hfh]
    have hwR:hck*qfq (e8+e8)=1:=by
      have hur:qiK (e8+e8) (e8+e8)=4:=by rw[qeH,qd3,hfh];ring
      ext i j;simp only[Matrix.diagonal_mul,hck,qfq,hur,e8,Pi.add_apply,mO]
      by_cases hi:i=hW<;>by_cases hj:j=hW<;>by_cases hij:i=j
      all_goals simp_all [pN]<;>ring
    simp only[hb6,hdn,hwR,m1L]
  let H':(Fin 2->ℂ)->qiH:=fun z=>hb6 (1,z)
  have hrF:qip (fun x=>H' (qiI x))=qip (fun x=>H (qiI x)):=by
    have hHH:IsHopfHomotopy (fun x:Fin 4->ℝ=>hb6 (x 0,qiI (Fin.tail x))):=
      qA hic hkW
    have hgb:=qdY hHH;have hqO:(fun y:Fin 3->ℝ=>hb6 (Fin.cons (α:=fun _=>ℝ) (1:ℝ) y 0,qiI (Fin.tail (Fin.cons (α:=fun _=>ℝ) (1:ℝ) y))))=fun x=>H' (qiI x):=rfl;have hwZ:(fun y:Fin 3->ℝ=>hb6 (Fin.cons (α:=fun _=>ℝ) (0:ℝ) y 0,qiI (Fin.tail (Fin.cons (α:=fun _=>ℝ) (0:ℝ) y))))=fun x=>H₁ (qiI x):=by funext x;exact hnj (qiI x) (qfS x)
    rw[hqO,hwZ] at hgb
    have hot:SmoothMat (fun x=>H (qiI x)):=fun r c =>
      dA.mpr fun x =>
        cD (g:=fun w=>H w r c) (f:=qiI) x
          (hcd (qiI x) (qfS x) r c) qeD.contDiffAt
    rw[hgb];exact qbk vr heR.1 hot
  refine ⟨H',fun z hz r c=>(hic 1 z hz r c).comp z (dK.prodMk dI).contDiffAt,?_,?_,hrF⟩
  ·
    intro z hz;have horth':=hkW 1 z hz
    have hdet':(H' z).det=1:=by
      have hjK:∀ r c:Fin 8,Continuous (fun t:ℝ=>hb6 (t,z) r c):=fun r c =>
        continuous_iff_continuousAt.mpr fun t =>
          (cD (g:=fun p=>hb6 p r c) (f:=fun s:ℝ=>(s,z)) t (hic t z hz r c) (dI.prodMk dK).contDiffAt).continuousAt
      have hE:=qj hjK (fun t=>hkW t z hz) 1 0;rw[hnj z hz,(heY z hz).2.1] at hE;exact hE
    have hu8:hba (1,z)=hN z:=by ext i;simp[hba,sT1 le_rfl]
    have hcO:hbt (1,z)=hN z:=by simp[hbt,hu8,hgW z hz]
    have hlT:∀ i:Fin 8,H' z i hW=if i=hW then 1 else 0:=by
      intro i
      have hbb:(H' z).mulVec e8=e8:=by
        have hrB:(H₁ z).mulVec e8=hN z:=by
          ext r;simp only[Matrix.mulVec,dotProduct,e8,hN];rw[sE hW]
          {simp}
          {intro j _ hj;simp[pN hj]}
          {intro h;exact absurd (mU _) h}
        simp only[H',hb6,mC,<- mVV,hrB,hcO];rw[qC (hgW z hz) hfh (by rw[<- hcO];exact ne_of_gt (hkm 1 z hz))];ext r;simp only[Matrix.mulVec_diagonal,hck,Pi.neg_apply,e8]
        by_cases hr:r=hW
        {subst hr;simp}
        {simp[pN hr]}
      have hi:=gF hbb i
      have htd:(H' z).mulVec e8 i=H' z i hW:=by
        simp only[Matrix.mulVec,dotProduct,e8];rw[sE hW]
        {simp}
        {intro j _ hj;simp[pN hj]}
        {intro h;exact absurd (mU _) h}
      rw[htd] at hi;rw[hi]
      by_cases h:i=hW
      {subst h;simp[e8]}
      {simp[e8,h]}
    have hut:∀ j:Fin 8,H' z hW j=if hW=j then 1 else 0:=by
      intro j;have hbb:=gF (gF horth' hW) j;have hmf:∀ i:Fin 8,hb6 (1,z) i hW=if i=hW then 1 else 0:=hlT;rw[mA,sE hW] at hbb
      {simpa[H',mT,hmf hW,mO] using hbb}
      {intro l _ hl;simp[mT,hmf l,hl]}
      {intro h;exact absurd (mU _) h}
    have hmT:∀ l:Fin 8,k<=l.val->(hN z+e8) l=0:=by
      intro l hl;have hne:l≠hW:=by intro h;subst h;simp[hW] at hl;omega
      simp[hN,e8,(heY z hz).2.2 l hW (Or.inl hl),hne]
    have hjO:∀ i j:Fin 8,(k<=i.val\/k<=j.val) →
        (hck*qfq (hN z+e8)) i j=if i=j then 1 else 0:=by
      intro i j hij;simp only[Matrix.diagonal_mul,hck,qfq];rcases hij with hi | hj
      {have hne:i≠hW:=by intro h;subst h;simp[hW] at hi;omega
       simp[hne,hmT i hi]}
      {have hhh:(if i=j then (1:ℝ) else 0)-2/qiK (hN z+e8) (hN z+e8) *
           ((hN z+e8) i*(hN z+e8) j)=if i=j then 1 else 0:=by
         simp[hmT j hj]
       rw[hhh]
       by_cases hij':i=j
       {subst hij'
        have hne:i≠hW:=by intro h;subst h;simp[hW] at hj;omega
        simp[hne]}
       {simp[hij']}}
    refine ⟨horth',hdet',fun i j hij=>?_⟩
    by_cases hnm:i=hW
    {subst hnm;exact hut j}
    {by_cases hlX:j=hW
     {subst hlX;exact hlT i}
     {have hqB:k<=i.val\/k<=j.val:=by
        rcases hij with hi | hj
        {left;have:i.val≠k-1:=fun h=>hnm (Fin.ext h);omega}
        {right;have:j.val≠k-1:=fun h=>hlX (Fin.ext h);omega}
      simp only[H',hb6,hcO];rw[mA];rcases hqB with hi | hj
      {rw[sE i]
       {rw[hjO i i (Or.inl hi),if_pos rfl,one_mul,(heY z hz).2.2 i j (Or.inl hi)]}
       {intro l _ hli;rw[hjO i l (Or.inl hi),if_neg (Ne.symm hli),zero_mul]}
       {intro h;exact absurd (mU _) h}}
      {rw[sE j]
       {rw[(heY z hz).2.2 j j (Or.inr hj),if_pos rfl,mul_one,hjO i j (Or.inr hj)]}
       {intro l _ hlj;rw[(heY z hz).2.2 l j (Or.inr hj),if_neg hlj,mul_zero]}
       {intro h;exact absurd (mU _) h}}}}
  ·
    intro z hz;have hpE:hN ![qhk 1*z 0,qhk 2*z 1]=hN z:=by ext i;simp[hN,hlV z hz]
    have hqP:hba (1,![qhk 1*z 0,qhk 2*z 1])=hba (1,z):=by simp[hba,hpE]
    have huL:hbt (1,![qhk 1*z 0,qhk 2*z 1])=hbt (1,z):=by simp[hbt,hqP]
    simp only[H',hb6,huL,hlV z hz]
lemma qbo {q:Fin 4->ℝ} (hq : ∑ i:Fin 4,(q i)^2=1) :
 (qgQ q).det=1:=by
 let z:Fin 2->ℂ:=![⟨q 0,q 1⟩,⟨q 2,q 3⟩]
 have hz:normSq (z 0)+normSq (z 1)=1:=by
  simp only[z,cZ,cO,cN];simp only[f4,sq] at hq;linarith
 rcases qgW hz with ⟨x,hx⟩
 have hqx:qh0 x=q:=by
  rw[qd1,hx];ext i;fin_cases i<;>rfl
 have hee:∀ i:Fin 4,ContDiff ℝ ∞ (fun y:Fin 3->ℝ=>qh0 y i):=by
  intro i
  have hp:∀ k:Fin 3,ContDiff ℝ ∞ (fun y:Fin 3->ℝ=>y k):=fun k =>
   (p3 k).contDiff
  fin_cases i
  {exact (rK.comp (hp 0)).mul (rK.comp (hp 1))}
  {exact (rK.comp (hp 0)).mul (rS.comp (hp 1))}
  {exact (rS.comp (hp 0)).mul (rK.comp (hp 2))}
  {exact (rS.comp (hp 0)).mul (rS.comp (hp 2))}
 have hcf:∀ r c:Fin 4,Continuous (fun y:Fin 3->ℝ=>qgQ (qh0 y) r c):=fun r c =>
  (qb5 hee r c).continuous
 have hn6:=qj hcf (fun y=>qd0 (qeG y)) x ![0,0,0]
 have h0:qgQ (qh0 ![0,0,0])=1:=by
  have hq0:qh0 ![0,0,0]=![1,0,0,0]:=by ext i;fin_cases i<;>simp[qh0]
  rw[hq0];ext i j;fin_cases i<;>fin_cases j<;>simp[qgQ]
 rw[hqx,h0,Matrix.det_one] at hn6;exact hn6
lemma qeL (A:Mat 4):(embed4to8 A).det=A.det:=by
 let e:Fin 4 ⊕ Fin 4 ≃ Fin 8:=
  {toFun:=Sum.elim (fun i=>⟨i.val,by omega⟩) (fun i=>⟨i.val+4,by omega⟩)
   invFun:=fun i=>if hi:i.val < 4 then Sum.inl ⟨i.val,hi⟩ else Sum.inr ⟨i.val-4,by omega⟩
   left_inv:=fun s=>by rcases s with i | i<;>simp[i.2]
   right_inv:=fun i=>by by_cases hi:i.val < 4<;>simp[hi];ext;dsimp;omega }
 have hh3:Matrix.reindex e.symm e.symm (embed4to8 A)=Matrix.fromBlocks A 0 0 1:=by
  ext s t
  rcases s with i | i<;>rcases t with j | j <;>
   simp[e,embed4to8,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.fromBlocks,mO,i.2,j.2,Fin.ext_iff]
  omega
 rw[<- Matrix.det_reindex_self e.symm (embed4to8 A),hh3,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
lemma qeM (K:Mat 3):(qgR K).det=K.det:=by
 let e:Fin 3 ⊕ Fin 5 ≃ Fin 8:=
  {toFun:=Sum.elim (fun i=>⟨i.val+1,by omega⟩)
    (fun i=>if i.val=0 then ⟨0,by omega⟩ else ⟨i.val+3,by omega⟩)
   invFun:=fun i =>
    if hi:1<=i.val/\i.val < 4 then Sum.inl ⟨i.val-1,by omega⟩
    else if i.val=0 then Sum.inr ⟨0,by omega⟩
    else Sum.inr ⟨i.val-3,by omega⟩
   left_inv:=fun s=>by rcases s with i | i<;>fin_cases i<;>decide
   right_inv:=fun i=>by fin_cases i<;>decide }
 have hh3:Matrix.reindex e.symm e.symm (qgR K)=Matrix.fromBlocks K 0 0 1:=by
  ext s t;rcases s with i | i<;>rcases t with j | j
  {have hi:1<=i.val+1/\i.val+1 < 4:=by omega
   have hj:1<=j.val+1/\j.val+1 < 4:=by omega
   simp[e,qgR,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.fromBlocks,hi,hj]}
  {fin_cases i<;>fin_cases j<;>simp[e,qgR]}
  {fin_cases i<;>fin_cases j<;>simp[e,qgR]}
  {fin_cases i<;>fin_cases j<;>simp[e,qgR]}
 rw[<- Matrix.det_reindex_self e.symm (qgR K),hh3,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
theorem qL (hkA:HasSmoothFrame (n:=8) M) :
    ∃ (q:(Fin 2->ℂ)->(Fin 4->ℝ)) (K:(Fin 2->ℂ)->Mat 3),(∀ z,normSq (z 0)+normSq (z 1)=1 → ∀ i:Fin 4,ContDiffAt ℝ ∞ (fun w=>q w i) z) ∧ (∀ z,normSq (z 0)+normSq (z 1)=1 → ∑ i:Fin 4,(q z i)^2=1) ∧ (∀ z,normSq (z 0)+normSq (z 1)=1 → q ![qhk 1*z 0,qhk 2*z 1]=q z) ∧ (∀ z,normSq (z 0)+normSq (z 1)=1 → ∀ r c:Fin 3,ContDiffAt ℝ ∞ (fun w=>K w r c) z) ∧ (∀ z,normSq (z 0)+normSq (z 1)=1 → (K z)ᵀ*K z=1/\(K z).det=1) ∧ (∀ z,normSq (z 0)+normSq (z 1)=1 → K ![qhk 1*z 0,qhk 2*z 1]=K z) ∧ qip (fun x=>embed4to8 (qgQ (q (qiI x)))) + qip (fun x=>qgR (K (qiI x)))=5*(16*pi^2):=by
  rcases qbI hkA with ⟨F,hen,hfB,hjM,hoi,hh5⟩
  have hg4:∀ z:Fin 2->ℂ,normSq (z 0)+normSq (z 1)=1 →
      qh5 ![z 0,z 1,0]=1:=fun z hz=>by
    simp[qh5,f3,hz]
  have hdd:ContDiff ℝ ∞ (fun w:Fin 2->ℂ=>w 0):=
    (pC 0).contDiff
  have hdb:ContDiff ℝ ∞ (fun w:Fin 2->ℂ=>w 1):=
    (pC 1).contDiff
  have hn7:∀ z,normSq (z 0)+normSq (z 1)=1 →
      ∀ r c:Fin 8,ContDiffAt ℝ ∞ (fun w=>G8 w r c) z:=by
    have hfN:∀ {A B:(Fin 2->ℂ)->qiH} {z},(∀ r c,ContDiffAt ℝ ∞ (fun w=>A w r c) z) →
        (∀ r c,ContDiffAt ℝ ∞ (fun w=>B w r c) z) →
        ∀ r c,ContDiffAt ℝ ∞ (fun w=>(A w*B w) r c) z:=by
      intro A B z hA hB r c;have hE:(fun w=>(A w*B w) r c)=fun w=>∑ l:Fin 8,A w r l*B w l c:=by ext w;simp[mA]
      rw[hE];exact cSum fun l _=>(hA r l).mul (hB l c)
    intro z hz
    have hA:∀ r c,ContDiffAt ℝ ∞ (fun w=>GA w r c) z:=
      qcF (qca 0 1 (by decide) (Complex.conjCLE.contDiff.comp hdd).contDiffAt hdb.contDiffAt (qfn hz))
    have hB:∀ r c,ContDiffAt ℝ ∞ (fun w=>GB w r c) z:=
      qcF (qca 2 3 (by decide) (hdb.pow 2).contDiffAt hdd.contDiffAt (qfo hz))
    have hC:∀ r c,ContDiffAt ℝ ∞ (fun w=>GC w r c) z:=
      qcF (qca 1 3 (by decide) (hdb.pow 2).contDiffAt ((Complex.conjCLE.contDiff.comp hdd).pow 3).contDiffAt (qfp hz))
    exact hfN (hfN hC hB) hA
  have hmC:∀ z,normSq (z 0)+normSq (z 1)=1->(G8 z)ᵀ*G8 z=1:=by
    intro z hz;have hA:(GA z)ᵀ*GA z=1:=qfR (qdB (a:=0) (b:=1) (by decide) (qfn hz));have hB:(GB z)ᵀ*GB z=1:=qfR (qdB (a:=2) (b:=3) (by decide) (qfo hz));have hC:(GC z)ᵀ*GC z=1:=qfR (qdB (a:=1) (b:=3) (by decide) (qfp hz));simp only[G8,mX]
    calc (GA z)ᵀ*((GB z)ᵀ*(GC z)ᵀ)*(GC z*GB z*GA z)
        = (GA z)ᵀ*((GB z)ᵀ*((GC z)ᵀ*GC z)*GB z)*GA z:=by simp[mC]
      _=1:=by rw[hC,m1R,hB,m1R,hA]
  have hvM:∀ z,normSq (z 0)+normSq (z 1)=1->(G8 z).det=1:=by
    have his:∀ (M:(Fin 2->ℂ)->qiH) (vg:Fin 3->ℝ),(∀ z,normSq (z 0)+normSq (z 1)=1 → ∀ r c,ContDiffAt ℝ ∞ (fun w=>M w r c) z) →
        (∀ z,normSq (z 0)+normSq (z 1)=1->(M z)ᵀ*M z=1) →
        M (qiI vg)=1 →
        ∀ z,normSq (z 0)+normSq (z 1)=1->(M z).det=1:=by
      intro M vg hMc hMo hM1 z hz;rcases qgW hz with ⟨x,rfl⟩
      have hcf:∀ r c,Continuous (fun y:Fin 3->ℝ=>M (qiI y) r c):=fun r c =>
        continuous_iff_continuousAt.mpr fun y =>
          (cD (g:=fun w=>M w r c) (f:=qiI) y (hMc (qiI y) (qfS y) r c) qeD.contDiffAt).continuousAt
      have hE:=qj hcf (fun y=>hMo _ (qfS y)) x vg;rw[hM1,Matrix.det_one] at hE;exact hE
    have hA1:GA (qiI ![0,0,0])=1:=by
      have h0:qiI ![0,0,0]=![1,0]:=by ext j;fin_cases j<;>simp[qiI]
      rw[h0];unfold GA GA4 qhx;have hsu:qgP 0 1 1 0=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[qgP]
      simp[hsu,qgn]
    have hB1:GB (qiI ![pi/2,0,0])=1:=by
      have h0:qiI ![pi/2,0,0]=![0,1]:=by ext j;fin_cases j<;>simp[qiI,cP2,sP2]
      rw[h0];unfold GB GB4 qhx;have hsu:qgP 2 3 1 0=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[qgP]
      simp[hsu,qgn]
    have hC1:GC (qiI ![pi/2,0,0])=1:=by
      have h0:qiI ![pi/2,0,0]=![0,1]:=by ext j;fin_cases j<;>simp[qiI,cP2,sP2]
      rw[h0];unfold GC GC4 qhx;have hsu:qgP 1 3 1 0=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[qgP]
      simp[hsu,qgn]
    intro z hz
    have hum:=his GA ![0,0,0]
      (fun w hw=>qcF (qca 0 1 (by decide) (Complex.conjCLE.contDiff.comp hdd).contDiffAt hdb.contDiffAt (qfn hw)))
      (fun w hw=>qfR (qdB (by decide) (qfn hw))) hA1 z hz
    have hxn:=his GB ![pi/2,0,0]
      (fun w hw=>qcF (qca 2 3 (by decide) (hdb.pow 2).contDiffAt hdd.contDiffAt (qfo hw)))
      (fun w hw=>qfR (qdB (by decide) (qfo hw))) hB1 z hz
    have hpZ:=his GC ![pi/2,0,0]
      (fun w hw=>qcF (qca 1 3 (by decide) (hdb.pow 2).contDiffAt ((Complex.conjCLE.contDiff.comp hdd).pow 3).contDiffAt (qfp hw)))
      (fun w hw=>qfR (qdB (by decide) (qfp hw))) hC1 z hz
    simp[G8,mDM,hum,hxn,hpZ]
  let hcg:(Fin 2->ℂ)->(Fin 3->ℂ):=fun z=>![z 0,z 1,0]
  have hwY:ContDiff ℝ ∞ hcg:=by
    rw[dP];intro i;fin_cases i
    {exact hdd}
    {exact hdb}
    {exact dK}
  let H8:(Fin 2->ℂ)->qiH:=fun z=>G8 z*F (hcg z)
  have hnu:∀ z,normSq (z 0)+normSq (z 1)=1 →
      ∀ r c,ContDiffAt ℝ ∞ (fun w=>F (hcg w) r c) z:=fun z hz r c =>
    cD (g:=fun w=>F w r c) (f:=hcg) z
      (hen (hcg z) (hg4 z hz) r c) hwY.contDiffAt
  have hq4:∀ z,normSq (z 0)+normSq (z 1)=1 →
      ∀ r c,ContDiffAt ℝ ∞ (fun w=>H8 w r c) z:=by
    intro z hz r c;have hE:(fun w=>H8 w r c)=fun w=>∑ l:Fin 8,G8 w r l*F (hcg w) l c:=by ext w;simp[H8,mA]
    rw[hE];exact cSum fun l _=>(hn7 z hz r l).mul (hnu z hz l c)
  have hvD:∀ z,normSq (z 0)+normSq (z 1)=1->qis 8 (H8 z):=by
    intro z hz
    refine ⟨?_,?_,fun i j hij=>by omega⟩
    {simp only[H8,mX]
     calc (F (hcg z))ᵀ*(G8 z)ᵀ*(G8 z*F (hcg z))
         = (F (hcg z))ᵀ*((G8 z)ᵀ*G8 z)*F (hcg z):=by simp[mC]
       _=1:=by rw[hmC z hz,m1R,hfB _ (hg4 z hz)]}
    {simp[H8,hcg,mDM,hvM z hz,hoi z hz]}
  have hrC:∀ z,normSq (z 0)+normSq (z 1)=1 →
      H8 ![qhk 1*z 0,qhk 2*z 1]=H8 z:=by
    intro z hz;have huu:hcg ![qhk 1*z 0,qhk 2*z 1]=qif 1 (hcg z):=by ext i;fin_cases i<;>simp[hcg,qif,wt]
    simp only[H8,huu,hjM 1 (hcg z) (hg4 z hz),<- mC,qd8 hz]
  have hvN:qip (fun x=>H8 (qiI x))=5*(16*pi^2):=by
    have ho6:IsHopfMat (fun x=>G8 (qiI x)):=qbE hn7 hmC
    have hrN:IsHopfMat (fun x=>F (hcg (qiI x))):=
      qbE hnu (fun z hz=>hfB _ (hg4 z hz))
    show qip (fun x=>G8 (qiI x)*F (hcg (qiI x)))=5*(16*pi^2)
    rw[qgO ho6 hrN,qhg,hh5,add_zero]
  rcases qdC (k:=8) (by decide) (by decide) hq4 hvD hrC with
    ⟨H7,hwN,hxj,hwG,hxd⟩
  rcases qdC (k:=7) (by decide) (by decide) hwN hxj hwG with
    ⟨H6,hqZ,hv9,ho9,htT⟩
  rcases qdC (k:=6) (by decide) (by decide) hqZ hv9 ho9 with
    ⟨H5,htu,hpG,hwf,htM⟩
  rcases qdC (k:=5) (by decide) (by decide) htu hpG hwf with
    ⟨H4,hmz,hg1,hiJ,hpT⟩
  have hta:qip (fun x=>H4 (qiI x))=5*(16*pi^2):=by rw[hpT,htM,htT,hxd,hvN]
  let A4:(Fin 2->ℂ)->Mat 4:=fun z i j=>H4 z ⟨i.val,by omega⟩ ⟨j.val,by omega⟩
  have hkz:∀ z,normSq (z 0)+normSq (z 1)=1 →
      H4 z=embed4to8 (A4 z):=by
    intro z hz;ext i j
    by_cases hi:i.val < 4<;>by_cases hj:j.val < 4
    {simp[embed4to8,A4,hi,hj]}
    {simp[embed4to8,hi,hj,(hg1 z hz).2.2 i j (Or.inr (by omega)),show i≠j by intro h;subst h;omega]}
    {simp[embed4to8,hi,(hg1 z hz).2.2 i j (Or.inl (by omega)),show i≠j by intro h;subst h;omega]}
    {simp[embed4to8,hi,(hg1 z hz).2.2 i j (Or.inl (by omega))]}
  have hm8:∀ z,normSq (z 0)+normSq (z 1)=1->(A4 z)ᵀ*A4 z=1:=by
    intro z hz;have h8:=(hg1 z hz).1;rw[hkz z hz,qbF,<- qeE] at h8;ext i j;have hij:=gF (gF h8 ⟨i.val,by omega⟩) ⟨j.val,by omega⟩;simpa[embed4to8,i.2,j.2,mO,Fin.ext_iff] using hij
  have hxx:∀ z,normSq (z 0)+normSq (z 1)=1->(A4 z).det=1:=by
    intro z hz;have h8:=(hg1 z hz).2.1;rw[hkz z hz,qeL] at h8;exact h8
  let q:(Fin 2->ℂ)->Fin 4->ℝ:=fun z i=>A4 z i 0;let B4:(Fin 2->ℂ)->Mat 4:=fun z=>(qgQ (q z))ᵀ*A4 z;let K:(Fin 2->ℂ)->Mat 3:=fun z i j=>B4 z i.succ j.succ
  have hbQ:∀ z,normSq (z 0)+normSq (z 1)=1->∑ i:Fin 4,(q z i)^2=1:=by
    intro z hz;have h00:=gF (gF (hm8 z hz) 0) 0;simpa[q,mA,mT,sq] using h00
  have hhR:∀ z,normSq (z 0)+normSq (z 1)=1->(B4 z)ᵀ*B4 z=1:=by
    intro z hz;simp only[B4,mX,m2T]
    calc (A4 z)ᵀ*qgQ (q z)*((qgQ (q z))ᵀ*A4 z)
        = (A4 z)ᵀ*(qgQ (q z)*(qgQ (q z))ᵀ)*A4 z:=by simp[mC]
      _=1:=by rw[qb3 (qd0 (hbQ z hz)),m1R,hm8 z hz]
  have hj8:∀ z,normSq (z 0)+normSq (z 1)=1 →
      ∀ i:Fin 4,B4 z i 0=if i=0 then 1 else 0:=by
    intro z hz i;have hoj:∀ r:Fin 4,qgQ (q z) r 0=q z r:=by intro r;fin_cases r<;>rfl
    have h00:=gF (gF (qd0 (hbQ z hz)) i) 0;simpa[B4,q,mA,mT,hoj,mO] using h00
  have hjs:∀ z,normSq (z 0)+normSq (z 1)=1 →
      ∀ j:Fin 4,B4 z 0 j=if 0=j then 1 else 0:=by
    intro z hz j;have h0j:=gF (gF (hhR z hz) 0) j;rw[mA,sE 0] at h0j
    {simpa[mT,hj8 z hz 0,mO] using h0j}
    {intro l _ hl;simp[mT,hj8 z hz l,hl]}
    {intro h;exact absurd (mU _) h}
  have hjD:∀ z,normSq (z 0)+normSq (z 1)=1 →
      embed4to8 (B4 z)=qgR (K z):=by
    intro z hz;ext i j
    fin_cases i<;>fin_cases j <;>
      simp[embed4to8,qgR,K,hj8 z hz,hjs z hz]
  have hrX:∀ z,normSq (z 0)+normSq (z 1)=1 →
      H4 z=embed4to8 (qgQ (q z))*qgR (K z):=by
    intro z hz;rw[hkz z hz,<- hjD z hz,<- qeE];congr 1;simp only[B4,<- mC,qb3 (qd0 (hbQ z hz)),m1L]
  have h9:∀ z,normSq (z 0)+normSq (z 1)=1 →
      ∀ i:Fin 4,ContDiffAt ℝ ∞ (fun w=>q w i) z:=fun z hz i =>
    hmz z hz ⟨i.val,by omega⟩ 0
  have hmU:∀ z,normSq (z 0)+normSq (z 1)=1 →
      ∀ a b:Fin 4,ContDiffAt ℝ ∞ (fun w=>qgQ (q w) a b) z:=fun z hz a b=>by
    fin_cases a<;>fin_cases b
    {exact h9 z hz 0}
    {exact (h9 z hz 1).neg}
    {exact (h9 z hz 2).neg}
    {exact (h9 z hz 3).neg}
    {exact h9 z hz 1}
    {exact h9 z hz 0}
    {exact (h9 z hz 3).neg}
    {exact h9 z hz 2}
    {exact h9 z hz 2}
    {exact h9 z hz 3}
    {exact h9 z hz 0}
    {exact (h9 z hz 1).neg}
    {exact h9 z hz 3}
    {exact (h9 z hz 2).neg}
    {exact h9 z hz 1}
    {exact h9 z hz 0}
  have heB:∀ z,normSq (z 0)+normSq (z 1)=1 →
      ∀ r c:Fin 3,ContDiffAt ℝ ∞ (fun w=>K w r c) z:=by
    intro z hz r c;have hE:(fun w=>K w r c) = fun w=>∑ l:Fin 4,qgQ (q w) l r.succ*A4 w l c.succ:=by ext w;simp[K,B4,mA,mT]
    rw[hE];exact cSum fun l _=>(hmU z hz l r.succ).mul (hmz z hz ⟨l.val,by omega⟩ ⟨c.succ.val,by omega⟩)
  have hhw:∀ z,normSq (z 0)+normSq (z 1)=1 →
      (K z)ᵀ*K z=1/\(K z).det=1:=by
    intro z hz;constructor
    {ext i j;have hij:=gF (gF (hhR z hz) i.succ) j.succ;rw[mA,Fin.sum_univ_succ] at hij;simp only[mT,hjs z hz i.succ,hjs z hz j.succ,if_neg (Fin.succ_ne_zero _).symm,zero_mul,zero_add,mO,Fin.succ_inj] at hij;rw[mA];simp only[K,mO];exact hij}
    {have hwP:(B4 z).det=1:=by
       simp only[B4,mDM,mDT,qbo (hbQ z hz),hxx z hz,mul_one]
     have hnd:(qgR (K z)).det=(embed4to8 (B4 z)).det:=by rw[hjD z hz]
     rw[qeM,qeL,hwP] at hnd;exact hnd}
  have hxH:IsHopfMat (fun x=>embed4to8 (qgQ (q (qiI x)))):=by
    refine qbE (F:=fun z=>embed4to8 (qgQ (q z))) ?_ ?_
    {intro z hz r c
     by_cases hr:r.val < 4<;>by_cases hc:c.val < 4 <;>
       simp only[embed4to8,hr,hc,↓reduceDIte]
     {exact hmU z hz ⟨r.val,hr⟩ ⟨c.val,hc⟩}
     {exact aK}
     {exact aK}
     {exact aK}}
    {intro z hz;rw[qbF,<- qeE,qd0 (hbQ z hz),qeF]}
  have hv7:IsHopfMat (fun x=>qgR (K (qiI x))):=by
    refine qbE (F:=fun z=>qgR (K z)) ?_ ?_
    {intro z hz r c
     by_cases hr:1<=r.val/\r.val < 4<;>by_cases hc:1<=c.val/\c.val < 4 <;>
       simp only[qgR,hr,hc,↓reduceDIte]
     {exact heB z hz ⟨r.val-1,by omega⟩ ⟨c.val-1,by omega⟩}
     {exact aK}
     {exact aK}
     {exact aK}}
    {intro z hz;rw[<- hjD z hz,qbF,<- qeE,hhR z hz,qeF]}
  refine ⟨q,K,h9,hbQ,?_,heB,hhw,?_,?_⟩
  {intro z hz;ext i;simp[q,A4,hiJ z hz]}
  {intro z hz;ext r c
   have hgl:q ![qhk 1*z 0,qhk 2*z 1]=q z:=by ext i;simp[q,A4,hiJ z hz]
   simp[K,B4,A4,hiJ z hz,hgl]}
  {rw[<- qgO hxH hv7]
   have hE:(fun x=>embed4to8 (qgQ (q (qiI x)))*qgR (K (qiI x))) = fun x=>H4 (qiI x):=by funext x;exact (hrX (qiI x) (qfS x)).symm
   rw[hE,hta]}
end P.R
open scoped Manifold ContDiff Matrix
open Set hiding pi
open Filter hiding pi
open Topology MeasureTheory
open P.C P.R
namespace P.G
open P
def qiL:Set (Fin 3->ℝ):=
 { x | (0 < x 0/\x 0 < pi/2)/\(0 < x 1/\x 1 < 2*pi)/\(0 < x 2/\x 2 < 2*pi) }
def qh7:Set (Fin 3->ℝ):=
 { x | (0<=x 0/\x 0<=pi/2)/\(0<=x 1/\x 1<=2*pi)/\(0<=x 2/\x 2<=2*pi) }
lemma qfW:IsOpen qiL:=by
 have hc:∀ i:Fin 3,Continuous (fun x:Fin 3->ℝ=>x i):=fun i=>cP i
 exact ((isOpen_lt cK (hc 0)).inter (isOpen_lt (hc 0) cK)).inter
  (((isOpen_lt cK (hc 1)).inter (isOpen_lt (hc 1) cK)).inter ((isOpen_lt cK (hc 2)).inter (isOpen_lt (hc 2) cK)))
lemma qc6:IsCompact qh7:=by
 have hE:qh7=Set.univ.pi ![Icc (0:ℝ) (pi/2),Icc 0 (2*pi),Icc 0 (2*pi)]:=by
  ext x;constructor
  {intro hx i _;fin_cases i
   {exact hx.1}
   {exact hx.2.1}
   {exact hx.2.2}}
  {intro hx;exact ⟨by simpa using hx 0 trivial,by simpa using hx 1 trivial,by simpa using hx 2 trivial⟩}
 rw[hE];exact isCompact_univ_pi fun i=>by fin_cases i<;>exact isCompact_Icc
lemma qcb:qiL⊆qh7:=by
 intro x hx;exact ⟨⟨hx.1.1.le,hx.1.2.le⟩,⟨hx.2.1.1.le,hx.2.1.2.le⟩,⟨hx.2.2.1.le,hx.2.2.2.le⟩⟩
lemma qa {f:(Fin 3->ℝ)->ℝ} (hf:Continuous f) :
 (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),f ![θ,va,vb]) =
 ∫ x in qiL,f x:=by
 let e1:(Fin 3->ℝ) ≃ᵐ ℝ × (Fin 2->ℝ):=MeasurableEquiv.piFinSuccAbove (fun _:Fin 3=>ℝ) 0;let e2:ℝ × (Fin 2->ℝ) ≃ᵐ ℝ × (ℝ × ℝ):=(MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow;let e:(Fin 3->ℝ) ≃ᵐ ℝ × (ℝ × ℝ):=e1.trans e2
 have hrh:MeasurePreserving e1 volume volume:=
  MeasureTheory.volume_preserving_piFinSuccAbove (fun _:Fin 3=>ℝ) 0
 have huK:MeasurePreserving e2 volume volume:=
  (MeasurePreserving.id volume).prod (MeasureTheory.volume_preserving_finTwoArrow ℝ)
 have hmp:MeasurePreserving e volume volume:=huK.comp hrh
 let hfA:Set (ℝ × (ℝ × ℝ)):=
  Ioo (0:ℝ) (pi/2) ×ˢ (Ioo (0:ℝ) (2*pi) ×ˢ Ioo (0:ℝ) (2*pi))
 have hnl:∀ x:Fin 3->ℝ,e x=(x 0,(x 1,x 2)):=fun x=>rfl
 have heN:e ⁻¹' hfA=qiL:=by
  ext x;simp only[Set.mem_preimage,hnl,hfA,qiL,Set.mem_prod,Set.mem_Ioo,Set.mem_ofPred_eq]
 have hw8:∀ p:ℝ × (ℝ × ℝ),e.symm p=![p.1,p.2.1,p.2.2]:=fun p =>
  (e.symm_apply_eq).mpr (by rw[hnl];rfl)
 have hpK : ∫ x in qiL,f x = ∫ p in hfA,f ![p.1,p.2.1,p.2.2]:=by
  have h1:=hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p=>f (e.symm p)) hfA;rw[heN] at h1;have h2:(fun x=>f (e.symm (e x)))=f:=by ext x;simp
  rw[h2] at h1;rw[h1]
  refine setIntegral_congr_fun (by measurability) fun p _=>by rw[hw8]
 rw[hpK]
 have hpi:Continuous (fun p:ℝ × (ℝ × ℝ)=>(![p.1,p.2.1,p.2.2]:Fin 3->ℝ)):=by
  refine cU fun i=>?_;fin_cases i
  {exact cF}
  {exact cF.comp cS}
  {exact cS.comp cS}
 have hnA:IntegrableOn (fun p:ℝ × (ℝ × ℝ)=>f ![p.1,p.2.1,p.2.2]) hfA volume:=by
  have hbh:IsCompact (Icc (0:ℝ) (pi/2) ×ˢ (Icc (0:ℝ) (2*pi) ×ˢ Icc (0:ℝ) (2*pi))):=
   isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  exact ((hf.comp hpi).continuousOn.integrableOn_compact hbh).mono_set
   (Set.prod_mono Ioo_subset_Icc_self (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self))
 dsimp only[hfA] at hnA ⊢
 have htw:(∫ p in Ioo (0:ℝ) (pi/2) ×ˢ (Ioo (0:ℝ) (2*pi) ×ˢ Ioo (0:ℝ) (2*pi)),f ![p.1,p.2.1,p.2.2]) = ∫ θ in Ioo (0:ℝ) (pi/2),∫ q in Ioo (0:ℝ) (2*pi) ×ˢ Ioo (0:ℝ) (2*pi),f ![θ,q.1,q.2]:=
  MeasureTheory.setIntegral_prod _ hnA
 rw[htw]
 have hgT:∀ θ∈Ioo (0:ℝ) (pi/2),(∫ q in Ioo (0:ℝ) (2*pi) ×ˢ Ioo (0:ℝ) (2*pi),f ![θ,q.1,q.2]) = ∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),f ![θ,va,vb]:=by
  intro θ _
  have heX:IntegrableOn (fun q:ℝ × ℝ=>f ![θ,q.1,q.2])
   (Ioo (0:ℝ) (2*pi) ×ˢ Ioo (0:ℝ) (2*pi)) volume:=by
   have hc2:Continuous (fun q:ℝ × ℝ=>f ![θ,q.1,q.2]):=
    (hf.comp hpi).comp (cK.prodMk cI)
   exact (hc2.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have hpD:(∫ q in Ioo (0:ℝ) (2*pi) ×ˢ Ioo (0:ℝ) (2*pi),f ![θ,q.1,q.2]) = ∫ va in Ioo (0:ℝ) (2*pi),∫ vb in Ioo (0:ℝ) (2*pi),f ![θ,va,vb]:=
   MeasureTheory.setIntegral_prod _ heX
  rw[hpD];have hdl:(0:ℝ)<=2*pi:=by positivity
  simp only[intervalIntegral.integral_of_le hdl,MeasureTheory.integral_Ioc_eq_integral_Ioo]
 rw[setIntegral_congr_fun measurableSet_Ioo hgT];have heU:(0:ℝ)<=pi/2:=by positivity
 rw[intervalIntegral.integral_of_le heU,MeasureTheory.integral_Ioc_eq_integral_Ioo]
lemma qp {vs P₁ P₂ D₀ D₁ D₂ : (Fin 3->ℝ)->ℝ}
 (hD0:Continuous D₀) (hD1:Continuous D₁) (hD2:Continuous D₂)
 (hd0:∀ θ va vb,HasDerivAt (fun t=>vs ![t,va,vb]) (D₀ ![θ,va,vb]) θ)
 (hd1:∀ θ va vb,HasDerivAt (fun t=>P₁ ![θ,t,vb]) (D₁ ![θ,va,vb]) va)
 (hd2:∀ θ va vb,HasDerivAt (fun t=>P₂ ![θ,va,t]) (D₂ ![θ,va,vb]) vb)
 (hb0:∀ va vb,vs ![0,va,vb]=0/\vs ![pi/2,va,vb]=0)
 (hb1:∀ θ vb,P₁ ![θ,2*pi,vb]=P₁ ![θ,0,vb])
 (hb2:∀ θ va,P₂ ![θ,va,2*pi]=P₂ ![θ,va,0]) :
 (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),(D₀ ![θ,va,vb]+D₁ ![θ,va,vb]+D₂ ![θ,va,vb]))=0:=by
 have hpi:Continuous (fun p:ℝ × ℝ × ℝ=>(![p.1,p.2.1,p.2.2]:Fin 3->ℝ)):=by
  refine cU fun i=>?_;fin_cases i
  {exact cF}
  {exact cF.comp cS}
  {exact cS.comp cS}
 have hc0:Continuous (fun p:ℝ × ℝ × ℝ=>D₀ ![p.1,p.2.1,p.2.2]):=hD0.comp hpi;have hc1:Continuous (fun p:ℝ × ℝ × ℝ=>D₁ ![p.1,p.2.1,p.2.2]):=hD1.comp hpi;have hc2:Continuous (fun p:ℝ × ℝ × ℝ=>D₂ ![p.1,p.2.1,p.2.2]):=hD2.comp hpi;have heU:(0:ℝ)<=pi/2:=by positivity
 have hdl:(0:ℝ)<=2*pi:=by positivity
 have hd8:∀ {f:ℝ × ℝ × ℝ->ℝ},Continuous f →
  Continuous (fun p:ℝ × ℝ=>∫ vb in (0:ℝ)..(2*pi),f (p.1,p.2,vb)):=fun {f} hf =>
  qh (g:=fun (p:ℝ × ℝ) (vb:ℝ)=>f (p.1,p.2,vb))
   (hf.comp (cF.fst.prodMk (cF.snd.prodMk cS)))
 have hfL:∀ {f:ℝ × ℝ × ℝ->ℝ},Continuous f →
  Continuous (fun θ : ℝ=>∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)):=fun {f} hf =>
  qh (g:=fun θ va=>∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb))
   (hd8 hf)
 have hdT:∀ {f g:ℝ × ℝ × ℝ->ℝ},Continuous f->Continuous g →
  (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),(f (θ,va,vb)+g (θ,va,vb))) =
  (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) +
  (∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)):=by
  intro f g hf hg
  have hgT:∀ θ va,(∫ vb in (0:ℝ)..(2*pi),(f (θ,va,vb)+g (θ,va,vb))) = (∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) + (∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)):=fun θ va =>
   intervalIntegral.integral_add
    ((hf.comp (cK.prodMk (cK.prodMk cI))).intervalIntegrable _ _)
    ((hg.comp (cK.prodMk (cK.prodMk cI))).intervalIntegrable _ _)
  simp_rw [hgT]
  have heZ:∀ θ,(∫ va in (0:ℝ)..(2*pi),((∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) + (∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)))) = (∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),f (θ,va,vb)) + (∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),g (θ,va,vb)):=fun θ =>
   intervalIntegral.integral_add
    (((hd8 hf).comp (cK.prodMk cI)).intervalIntegrable _ _)
    (((hd8 hg).comp (cK.prodMk cI)).intervalIntegrable _ _)
  simp_rw [heZ]
  exact intervalIntegral.integral_add
   ((hfL hf).intervalIntegrable _ _)
   ((hfL hg).intervalIntegrable _ _)
 rw[hdT (f:=fun p=>D₀ ![p.1,p.2.1,p.2.2]+D₁ ![p.1,p.2.1,p.2.2]) (g:=fun p=>D₂ ![p.1,p.2.1,p.2.2]) (hc0.add hc1) hc2,hdT (f:=fun p=>D₀ ![p.1,p.2.1,p.2.2]) (g:=fun p=>D₁ ![p.1,p.2.1,p.2.2]) hc0 hc1]
 have hI2:(∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),D₂ ![θ,va,vb])=0:=by
  have hin:∀ θ va,(∫ vb in (0:ℝ)..(2*pi),D₂ ![θ,va,vb])=0:=fun θ va=>by
   rw[iD (fun s _=>hd2 θ va s) ((hc2.comp (cK.prodMk (cK.prodMk cI))).intervalIntegrable _ _)];rw[hb2 θ va,sub_self]
  simp[hin]
 have hI1:(∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),D₁ ![θ,va,vb])=0:=by
  have hin:∀ θ,(∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),D₁ ![θ,va,vb])=0:=fun θ=>by
   rw[q5 hdl hdl (hc1.comp (cK.prodMk (cF.prodMk cS)))]
   have hcK:∀ vb,(∫ va in (0:ℝ)..(2*pi),D₁ ![θ,va,vb])=0:=fun vb=>by
    rw[iD (fun s _=>hd1 θ s vb) ((hc1.comp (cK.prodMk (cI.prodMk cK))).intervalIntegrable _ _)];rw[hb1 θ vb,sub_self]
   simp[hcK]
  simp[hin]
 have hI0:(∫ θ in (0:ℝ)..(pi/2),∫ va in (0:ℝ)..(2*pi),∫ vb in (0:ℝ)..(2*pi),D₀ ![θ,va,vb])=0:=by
  rw[q5 heU hdl (hd8 hc0)]
  have heZ:∀ va,(∫ θ in (0:ℝ)..(pi/2),∫ vb in (0:ℝ)..(2*pi),D₀ ![θ,va,vb])=0:=fun va=>by
   rw[q5 heU hdl (hc0.comp (cF.prodMk (cK.prodMk cS)))]
   have hcK:∀ vb,(∫ θ in (0:ℝ)..(pi/2),D₀ ![θ,va,vb])=0:=fun vb=>by
    rw[iD (fun s _=>hd0 s va vb) ((hc0.comp (cI.prodMk (cK.prodMk cK))).intervalIntegrable _ _)];rw[(hb0 va vb).1,(hb0 va vb).2,sub_self]
   simp[hcK]
  simp[heZ]
 rw[hI0,hI1,hI2];ring
lemma qbJ {m:ℕ} (J:Mat 3) (L:Fin 3->Mat m) :
 (qio (∑ a:Fin 3,J a 0•L a) (∑ b:Fin 3,J b 1•L b) * (∑ c:Fin 3,J c 2•L c)).trace =
 J.det*(qio (L 0) (L 1)*L 2).trace:=by
 let T:Mat m->Mat m->Mat m->ℝ:=fun A B C=>(qio A B*C).trace
 have hoF:∀ A₁ A₂ B C,T (A₁ + A₂) B C=T A₁ B C+T A₂ B C:=fun A₁ A₂ B C=>by
  simp only[T,qio,add_mul,mul_add,sub_mul,mTA,mTS];ring
 have hvy:∀ A B₁ B₂ C,T A (B₁ + B₂) C=T A B₁ C+T A B₂ C:=fun A B₁ B₂ C=>by
  simp only[T,qio,add_mul,mul_add,sub_mul,mTA,mTS];ring
 have hpP:∀ A B C₁ C₂,T A B (C₁ + C₂)=T A B C₁ + T A B C₂:=fun A B C₁ C₂=>by
  simp only[T,qio,mul_add,mTA]
 have hsd:∀ (r:ℝ) A B C,T (r•A) B C=r*T A B C:=fun r A B C=>by
  simp only[T,qio,mSM,mMS,<- smul_sub,mTM,smul_eq_mul]
 have hxI:∀ (r:ℝ) A B C,T A (r•B) C=r*T A B C:=fun r A B C=>by
  simp only[T,qio,mSM,mMS,<- smul_sub,mTM,smul_eq_mul]
 have huz:∀ (r:ℝ) A B C,T A B (r•C)=r*T A B C:=fun r A B C=>by
  simp only[T,mMS,mTM,smul_eq_mul]
 have hhP:∀ A C,T A A C=0:=fun A C=>by simp[T,qio]
 have hhL:∀ A B C,T B A C=-T A B C:=fun A B C=>qc1 A B C;have hdW:∀ A B C,T B C A=T A B C:=fun A B C=>(qdv A B C).symm;have hps:∀ A B,T A B A=0:=fun A B=>by rw[<- hdW,<- hdW,hhP]
 have hu5:∀ A B,T A B B=0:=fun A B=>by rw[<- hdW,hhP]
 change T (∑ a:Fin 3,J a 0•L a) (∑ b:Fin 3,J b 1•L b) (∑ c:Fin 3,J c 2•L c) = J.det*T (L 0) (L 1) (L 2);simp only[f3,hoF,hvy,hpP,hsd,hxI,huz,hhP,hps,hu5,mul_zero,add_zero,zero_add];have huF:T (L 0) (L 2) (L 1)=-T (L 0) (L 1) (L 2):=by rw[<- hdW,hhL,hdW,hdW]
 have hqK:T (L 1) (L 0) (L 2)=-T (L 0) (L 1) (L 2):=hhL (L 0) (L 1) (L 2);have huw:T (L 1) (L 2) (L 0)=T (L 0) (L 1) (L 2):=hdW (L 0) (L 1) (L 2);have hvG:T (L 2) (L 0) (L 1)=T (L 0) (L 1) (L 2):=by rw[<- hdW]
 have hpJ:T (L 2) (L 1) (L 0)=-T (L 0) (L 1) (L 2):=by rw[hhL,hdW]
 rw[huF,hqK,huw,hvG,hpJ,mD3];ring
lemma qdD {m:ℕ} {Φ : (Fin 3->ℝ)->Mat m} {u:(Fin 3->ℝ)->(Fin 3->ℝ)} {x:Fin 3->ℝ}
 (hΦ : ∀ r c,ContDiffAt ℝ ∞ (fun w=>Φ w r c) (u x))
 (hu:ContDiffAt ℝ ∞ u x) :
 qhv (fun y=>Φ (u y)) x=(fderiv ℝ u x).det*qhv Φ (u x):=by
 let J:Mat 3:=LinearMap.toMatrix' (fderiv ℝ u x).toLinearMap;have hoA:J.det=(fderiv ℝ u x).det:=LinearMap.det_toMatrix' (fderiv ℝ u x).toLinearMap
 have huP:∀ k:Fin 3,pdMat k (fun y=>Φ (u y)) x = ∑ j:Fin 3,J j k•pdMat j Φ (u x):=by
  intro k;ext r c;have hf1:DifferentiableAt ℝ (fun w=>Φ w r c) (u x):=(hΦ r c).differentiableAt (by simp);have hf2:DifferentiableAt ℝ u x:=hu.differentiableAt (by simp)
  have hbh:HasFDerivAt (fun y=>Φ (u y) r c)
   ((fderiv ℝ (fun w=>Φ w r c) (u x)).comp (fderiv ℝ u x)) x:=
   hf1.hasFDerivAt.comp x hf2.hasFDerivAt
  have hcV:(fderiv ℝ u x) (Pi.single k 1) = ∑ j:Fin 3,J j k•Pi.single j (1:ℝ):=by
   ext i;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul];rw[sE i]
   {simp[J,LinearMap.toMatrix'_apply]}
   {intro j _ hji;simp[pN (Ne.symm hji)]}
   {intro h;exact absurd (mU _) h}
  simp only[pdMat,pd,hbh.fderiv,ContinuousLinearMap.comp_apply,hcV,map_sum,map_smul,Matrix.sum_apply,mM,smul_eq_mul]
 have hi5:∀ k:Fin 3,mcL (fun y=>Φ (u y)) k x = ∑ j:Fin 3,J j k•mcL Φ j (u x):=by
  intro k;simp only[mcL,huP k,Matrix.mul_sum,mMS]
 unfold qhv;rw[hi5 0,hi5 1,hi5 2,qbJ J (fun j=>mcL Φ j (u x)),hoA]
lemma qcc {m:ℕ} {F G:(Fin 3->ℝ)->Mat m} {x:Fin 3->ℝ}
 (h:F =ᶠ[𝓝 x] G):qhv F x=qhv G x:=by
 have hx:F x=G x:=h.eq_of_nhds
 have hpd:∀ k:Fin 3,pdMat k F x=pdMat k G x:=fun k=>by
  ext r c
  have hev:(fun y=>F y r c) =ᶠ[𝓝 x] (fun y=>G y r c):=
   h.mono fun y hy=>gF (gF hy r) c
  simp only[pdMat,pd,hev.fderiv_eq]
 simp only[qhv,mcL,hx,hpd]
noncomputable def qit (y:ℝ):ℝ:=
 ∫ t in (0:ℝ)..(1:ℝ),t^2*sqrt (2-y*t^2)
noncomputable def qh8 (y:ℝ):ℝ:=
 ∫ t in (0:ℝ)..(1:ℝ),-(t^4)/(2*sqrt (2-y*t^2))
lemma qcd {y t:ℝ} (hy:y < 2) (ht0:0<=t) (ht1:t<=1) :
 0 < 2-y*t^2:=by
 have ht2:0<=t^2:=sq_nonneg t;have hxK:t^2<=1:=by nlinarith
 by_cases hy0:0<=y
 {nlinarith}
 {nlinarith}
lemma qc7 {y:ℝ} (hy:y < 2):HasDerivAt qit (qh8 y) y:=by
  let c:=min (1:ℝ) ((2-y)/2);have hc:0 < c:=lt_min zero_lt_one (by linarith);have hc1:c<=1:=min_le_left _ _;have hc2:c<=(2-y)/2:=min_le_right _ _;let s:Set ℝ:=Iio (y+c);have hys:y∈s:=show y < y+c by linarith
  have hs:s∈𝓝 y:=isOpen_Iio.mem_nhds hys
  have hlF:∀ x∈s,∀ t∈uIcc (0:ℝ) 1,c<=2-x*t^2:=by
    intro x hx t ht;rw[uIC zero_le_one] at ht;have hu9:0<=t^2:=sq_nonneg t;have hh6:t^2<=1:=by nlinarith [ht.1,ht.2]
    have ht9:x < y+c:=hx
    by_cases hx0:0<=x
    {have:x*t^2<=x*1:=mul_le_mul_of_nonneg_left hh6 hx0
     linarith}
    {have:x*t^2<=0:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx0) hu9
     linarith}
  have hgK:∀ x∈s,ContinuousOn (fun t:ℝ=>t^2*sqrt (2-x*t^2)) (uIcc 0 1):=
    fun x _=>((continuous_pow 2).mul (cQ.comp (cK.sub (cK.mul (continuous_pow 2))))).continuousOn
  have hcont_F':∀ x∈s,ContinuousOn (fun t:ℝ=>-(t^4)/(2*sqrt (2-x*t^2))) (uIcc 0 1):=by
    intro x hx
    refine (continuous_pow 4).neg.continuousOn.div ?_ ?_
    {exact (cK.mul (cQ.comp (cK.sub (cK.mul (continuous_pow 2))))).continuousOn}
    {intro t ht;have hge:=hlF x hx t ht;have hsp:0 < sqrt (2-x*t^2):=sP.mpr (lt_of_lt_of_le hc hge);linarith}
  have he5:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (a:=(0:ℝ)) (b:=(1:ℝ))
    (F:=fun x t=>t^2*sqrt (2-x*t^2))
    (F':=fun x t=>-(t^4)/(2*sqrt (2-x*t^2)))
    (bound:=fun _=>(2*sqrt c)⁻¹)
    hs
    (eM hs fun x hx =>
      ((hgK x hx).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hgK y hys).intervalIntegrable)
    (((hcont_F' y hys).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun t ht x hx=>by
      have ht':t∈Icc (0:ℝ) 1:=by rw[Set.uIoc_of_le zero_le_one] at ht;exact ⟨ht.1.le,ht.2⟩
      have hh9:t∈uIcc (0:ℝ) 1:=by rw[uIC zero_le_one];exact ht'
      have hge:=hlF x hx t hh9;have hsc:0 < sqrt c:=sP.mpr hc;have hst:sqrt c<=sqrt (2-x*t^2):=Real.sqrt_le_sqrt hge
      have hoW : |-(t^4)| <= 1:=by
        rw[abs_neg,abs_of_nonneg (by positivity)]
        have:t^2<=1:=by nlinarith [ht'.1,ht'.2]
        nlinarith
      rw[Real.norm_eq_abs,abs_div,abs_of_pos (by linarith:0 < 2*sqrt (2-x*t^2))]
      calc |-(t^4)| / (2*sqrt (2-x*t^2))
          ≤ 1/(2*sqrt (2-x*t^2)):=
            div_le_div_of_nonneg_right hoW (by linarith)
        _<=1/(2*sqrt c):=
            one_div_le_one_div_of_le (by linarith) (by linarith)
        _=(2*sqrt c)⁻¹:=one_div _)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht x hx=>by
      have hh9:t∈uIcc (0:ℝ) 1:=Set.uIoc_subset_uIcc ht;have hX:0 < 2-x*t^2:=lt_of_lt_of_le hc (hlF x hx t hh9)
      have h1:HasDerivAt (fun z:ℝ=>2-z*t^2) (-(t^2)) x:=
        ((hasDerivAt_const x (2:ℝ)).sub ((hasDerivAt_id x).mul_const (t^2))).congr_deriv (by ring)
      have h2:=(h1.sqrt (ne_of_gt hX)).const_mul (t^2)
      exact h2.congr_deriv (by ring))
  exact he5.2
lemma qbK {y:ℝ} (hy:y < 2):ContinuousAt qh8 y:=by
 let c:=min (1:ℝ) ((2-y)/2);have hc:0 < c:=lt_min zero_lt_one (by linarith);have hc1:c<=1:=min_le_left _ _;have hc2:c<=(2-y)/2:=min_le_right _ _;let U:Set ℝ:=Iio (y+c);have hU:IsOpen U:=isOpen_Iio;have hyU:y∈U:=show y < y+c by linarith
 let g:U->ℝ->ℝ:=fun x t=>-(t^4)/(2*sqrt (max c (2-x.1*t^2)))
 have heP:Continuous (Function.uncurry g):=by
  refine ((continuous_pow 4).comp cS).neg.div ?_ ?_
  {exact cK.mul (cQ.comp
    (cK.max (cK.sub ((continuous_subtype_val.comp cF).mul ((continuous_pow 2).comp cS)))))}
  {intro p
   have hX:0 < sqrt (max c (2-p.1.1*p.2^2)):=
    sP.mpr (lt_of_lt_of_le hc (le_max_left _ _))
   linarith}
 have hlC:Continuous (fun x:U=>∫ t in (0:ℝ)..(1:ℝ),g x t):=
  qh heP
 have hiA:∀ x:U,∫ t in (0:ℝ)..(1:ℝ),g x t=qh8 x.1:=by
  intro x
  refine intervalIntegral.integral_congr fun t ht=>?_
  rw[uIC zero_le_one] at ht;have hh6:t^2<=1:=by nlinarith [ht.1,ht.2]
  have ht9:x.1 < y+c:=x.2
  have hge:c<=2-x.1*t^2:=by
   by_cases hx0:0<=x.1
   {have:x.1*t^2<=x.1*1:=mul_le_mul_of_nonneg_left hh6 hx0
    linarith}
   {have:x.1*t^2<=0:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hx0) (sq_nonneg t)
    linarith}
  simp[g,max_eq_right hge]
 have hrE:ContinuousOn qh8 U:=
  continuousOn_iff_continuous_domRestrict.mpr (by
   have hjd:U.domRestrict qh8=fun x:U=>∫ t in (0:ℝ)..(1:ℝ),g x t:=by ext x;exact (hiA x).symm
   rw[hjd];exact hlC)
 exact hrE.continuousAt (hU.mem_nhds hyU)
lemma qgX {y:ℝ} (hy:y < 2) :
 3*qit y+2*y*qh8 y=sqrt (2-y):=by
 have hd:∀ t∈uIcc (0:ℝ) 1,HasDerivAt (fun s=>s^3*sqrt (2-y*s^2))
   (3*(t^2*sqrt (2-y*t^2))+2*y*(-(t^4)/(2*sqrt (2-y*t^2)))) t:=by
  intro t ht;rw[uIC zero_le_one] at ht;have hX:=qcd hy ht.1 ht.2
  have h1:HasDerivAt (fun s:ℝ=>s^3) (3*t^2) t:=
   (hasDerivAt_pow 3 t).congr_deriv (by ring)
  have h2:HasDerivAt (fun s:ℝ=>2-y*s^2) (-(2*y*t)) t:=
   ((hasDerivAt_const t (2:ℝ)).sub ((hasDerivAt_pow 2 t).const_mul y)).congr_deriv (by ring)
  have hcB:=h1.mul (h2.sqrt (ne_of_gt hX));exact hcB.congr_deriv (by ring)
 have hfJ:IntervalIntegrable (fun t=>t^2*sqrt (2-y*t^2)) volume 0 1:=
  ((continuous_pow 2).mul (cQ.comp (cK.sub (cK.mul (continuous_pow 2))))).intervalIntegrable _ _
 have heX:IntervalIntegrable (fun t=>-(t^4)/(2*sqrt (2-y*t^2))) volume 0 1:=by
  refine ContinuousOn.intervalIntegrable ?_
  refine (continuous_pow 4).neg.continuousOn.div ?_ ?_
  {exact (cK.mul (cQ.comp (cK.sub (cK.mul (continuous_pow 2))))).continuousOn}
  {intro t ht;rw[uIC zero_le_one] at ht;have hsp:=sP.mpr (qcd hy ht.1 ht.2);linarith}
 have hcK:=iD hd ((hfJ.const_mul 3).add (heX.const_mul (2*y)));rw[intervalIntegral.integral_add (hfJ.const_mul 3) (heX.const_mul (2*y)),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at hcK;simpa[qit,qh8] using hcK
noncomputable def h₀ (s:ℝ):ℝ:=
 -2/((1-s)*sqrt (1-s))*qit (1+s)
noncomputable def h₀' (s:ℝ):ℝ:=
 -3/((1-s)^2*sqrt (1-s))*qit (1+s) - 2/((1-s)*sqrt (1-s))*qh8 (1+s)
lemma qfr₀ {s:ℝ} (hs:s < 1):HasDerivAt h₀ (h₀' s) s:=by
 have hds:0 < 1-s:=by linarith
 have hZ:0 < sqrt (1-s):=sP.mpr hds;have hbb:sqrt (1-s)*sqrt (1-s)=1-s:=sM hds.le
 have h1:HasDerivAt (fun x:ℝ=>1-x) (-1) s:=
  ((hasDerivAt_const s (1:ℝ)).sub (hasDerivAt_id s)).congr_deriv (by ring)
 have h3:HasDerivAt (fun x:ℝ=>(1-x)*sqrt (1-x))
  (-(3/2)*sqrt (1-s)) s:=
  (h1.mul (h1.sqrt (ne_of_gt hds))).congr_deriv (by field_simp [hZ.ne'];nlinarith)
 have h4:HasDerivAt (fun x:ℝ=>-2/((1-x)*sqrt (1-x)))
  (-3/((1-s)^2*sqrt (1-s))) s:=
  ((hasDerivAt_const s (-2:ℝ)).div h3 (ne_of_gt (by positivity))).congr_deriv
   (by field_simp [hds.ne',hZ.ne'];nlinarith)
 have hcN:HasDerivAt (fun x:ℝ=>1+x) 1 s:=
  ((hasDerivAt_const s (1:ℝ)).add (hasDerivAt_id s)).congr_deriv (by ring)
 have h5:HasDerivAt (fun x:ℝ=>qit (1+x)) (qh8 (1+s)) s:=
  ((qc7 (y:=1+s) (by linarith)).comp s hcN).congr_deriv (by ring)
 exact (h4.mul h5).congr_deriv (by simp only[h₀'];ring)
lemma h₀_ode {s:ℝ} (hs:s < 1) :
 3*s*h₀ s-(1-s^2)*h₀' s=1:=by
 have hds:0 < 1-s:=by linarith
 have hZ:0 < sqrt (1-s):=sP.mpr hds;have hgD:=qgX (y:=1+s) (by linarith);have h2m:2-(1+s)=1-s:=by ring
 rw[h2m] at hgD;simp only[h₀,h₀']
 have h1:3*s*(-2/((1-s)*sqrt (1-s))*qit (1+s)) - (1-s^2)*(-3/((1-s)^2*sqrt (1-s))*qit (1+s) - 2/((1-s)*sqrt (1-s))*qh8 (1+s)) = (3*qit (1+s)+2*(1+s)*qh8 (1+s))/sqrt (1-s):=by
  field_simp [hds.ne',hZ.ne'];ring
 rw[h1,hgD,div_self hZ.ne']
lemma qd9₀' {s:ℝ} (hs:s < 1):ContinuousAt h₀' s:=by
 have hds:0 < 1-s:=by linarith
 have hZ:0 < sqrt (1-s):=sP.mpr hds
 have hK:ContinuousAt (fun x=>qit (1+x)) s:=
  (qc7 (by linarith)).continuousAt.comp (continuousAt_const.add continuousAt_id)
 have hK':ContinuousAt (fun x=>qh8 (1+x)) s:=
  (qbK (by linarith)).comp (continuousAt_const.add continuousAt_id)
 have hbd:ContinuousAt (fun x=>1-x) s:=continuousAt_const.sub continuousAt_id;have hes:ContinuousAt (fun x=>sqrt (1-x)) s:=cQ.continuousAt.comp hbd;have hks:(1-s)^2*sqrt (1-s)≠0:=ne_of_gt (mul_pos (sq_pos_of_pos hds) hZ);have hkf:(1-s)*sqrt (1-s)≠0:=ne_of_gt (mul_pos hds hZ)
 exact ((continuousAt_const.div ((hbd.pow 2).mul hes) hks).mul hK).sub
  ((continuousAt_const.div (hbd.mul hes) hkf).mul hK')
noncomputable def qiM (δ s:ℝ):ℝ:=
 if s < 1 then (1-smoothTransition ((s-(1-2 * δ)) / δ))*h₀ s else 0
noncomputable def qiu (δ s:ℝ):ℝ:=
 if s < 1 then
  -(deriv smoothTransition ((s-(1-2 * δ)) / δ) / δ)*h₀ s + (1-smoothTransition ((s-(1-2 * δ)) / δ))*h₀' s
 else 0
noncomputable def qh9 (δ s:ℝ):ℝ:=
 1-(3*s*qiM δ s-(1-s^2)*qiu δ s)
lemma qdE {δ : ℝ} (hδ : 0 < δ) (s:ℝ):HasDerivAt (qiM δ) (qiu δ s) s:=by
 by_cases hs:s < 1
 {have hcq:HasDerivAt (fun x:ℝ=>(x-(1-2 * δ)) / δ) (1 / δ) s:=
   (((hasDerivAt_id s).sub_const (1-2 * δ)).div_const δ).congr_deriv (by ring)
  have hst:HasDerivAt (fun x:ℝ=>1-smoothTransition ((x-(1-2 * δ)) / δ))
   (-(deriv smoothTransition ((s-(1-2 * δ)) / δ) / δ)) s:=by
   have hfX:ContDiff ℝ 2 smoothTransition:=Real.smoothTransition.contDiff (n:=2);have hd:=(hfX.differentiable (by norm_num) ((s-(1-2 * δ)) / δ)).hasDerivAt;have hbh:=hd.comp s hcq
   have hbd:HasDerivAt (fun x:ℝ=>1-smoothTransition ((x-(1-2 * δ)) / δ))
    (0-deriv smoothTransition ((s-(1-2 * δ)) / δ)*(1 / δ)) s:=
    (hasDerivAt_const s (1:ℝ)).sub hbh
   exact hbd.congr_deriv (by ring)
  have hcB:=hst.mul (qfr₀ hs)
  have hev:qiM δ =ᶠ[𝓝 s] fun x=>(1-smoothTransition ((x-(1-2 * δ)) / δ))*h₀ x:=
   eM (isOpen_Iio.mem_nhds hs) fun x hx=>if_pos hx
  have heq':qiu δ s=-(deriv smoothTransition ((s-(1-2 * δ)) / δ) / δ)*h₀ s + (1-smoothTransition ((s-(1-2 * δ)) / δ))*h₀' s:=if_pos hs;rw[heq'];exact hcB.congr_of_eventuallyEq hev}
 {push Not at hs
  have hev:qiM δ =ᶠ[𝓝 s] fun _=>(0:ℝ):=by
   refine eM (isOpen_Ioi.mem_nhds (show 1 - δ < s by linarith)) fun x hx=>?_
   rw[Set.mem_Ioi] at hx
   by_cases hx1:x < 1
   {simp only[qiM,if_pos hx1]
    have hge:1<=(x-(1-2 * δ)) / δ:=by rw[le_div_iff₀ hδ];linarith
    simp[sT1 hge]}
   {exact if_neg hx1}
  have h0:qiu δ s=0:=if_neg (not_lt.mpr hs);rw[h0];exact (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq hev}
lemma qc8 {δ : ℝ} (hδ : 0 < δ):Continuous (qiu δ):=by
 rw[continuous_iff_continuousAt];intro s
 by_cases hs:s < 1
 {have hcq:Continuous (fun x=>(x-(1-2 * δ)) / δ):=
   (cI.sub cK).div_const δ
  have hst:Continuous (fun x=>smoothTransition ((x-(1-2 * δ)) / δ)):=
   Real.smoothTransition.continuous.comp hcq
  have hfX:ContDiff ℝ 2 smoothTransition:=Real.smoothTransition.contDiff (n:=2)
  have hst':Continuous (fun x=>deriv smoothTransition ((x-(1-2 * δ)) / δ)):=
   (hfX.continuous_deriv (by norm_num)).comp hcq
  have hca:ContinuousAt (fun x =>
   -(deriv smoothTransition ((x-(1-2 * δ)) / δ) / δ)*h₀ x + (1-smoothTransition ((x-(1-2 * δ)) / δ))*h₀' x) s:=
   (((hst'.div_const δ).neg.continuousAt).mul (qfr₀ hs).continuousAt).add
    ((cK.sub hst).continuousAt.mul (qd9₀' hs))
  exact hca.congr (eM (isOpen_Iio.mem_nhds hs) fun x hx=>(if_pos hx).symm)}
 {push Not at hs
  have hev:qiu δ =ᶠ[𝓝 s] fun _=>(0:ℝ):=by
   refine eM (isOpen_Ioi.mem_nhds (show 1 - δ < s by linarith)) fun x hx=>?_
   rw[Set.mem_Ioi] at hx
   by_cases hx1:x < 1
   {simp only[qiu,if_pos hx1]
    have hgt:1 < (x-(1-2 * δ)) / δ:=by rw[lt_div_iff₀ hδ];linarith
    have h1:smoothTransition ((x-(1-2 * δ)) / δ)=1:=
     sT1 hgt.le
    have h1':deriv smoothTransition ((x-(1-2 * δ)) / δ)=0:=by
     have hjc:smoothTransition =ᶠ[𝓝 ((x-(1-2 * δ)) / δ)] fun _=>(1:ℝ):=
      eM (isOpen_Ioi.mem_nhds hgt) fun t ht =>
       sT1 ht.le
     rw[hjc.deriv_eq,deriv_const]
    simp[h1,h1']}
   {exact if_neg hx1}
  exact continuousAt_const.congr hev.symm}
lemma qcI {δ : ℝ} (hδ : 0 < δ):Continuous (qh9 δ):=by
 have hc:Continuous (qiM δ):=
  continuous_iff_continuousAt.mpr fun s=>(qdE hδ s).continuousAt
 exact cK.sub
  (((cK.mul cI).mul hc).sub ((cK.sub (continuous_pow 2)).mul (qc8 hδ)))
lemma qbp {δ s:ℝ} (hδ : 0 < δ) (hs:s<=1-2 * δ) :
 qh9 δ s=0:=by
 have hlt:∀ t < 1-2 * δ,qh9 δ t=0:=by
  intro t ht;have ht1:t < 1:=by linarith
  have hgh:(t-(1-2 * δ)) / δ < 0:=div_neg_of_neg_of_pos (by linarith) hδ
  have h0:smoothTransition ((t-(1-2 * δ)) / δ)=0:=
   sT0 hgh.le
  have h0':deriv smoothTransition ((t-(1-2 * δ)) / δ)=0:=by
   have hev:smoothTransition =ᶠ[𝓝 ((t-(1-2 * δ)) / δ)] fun _=>(0:ℝ):=
    eM (isOpen_Iio.mem_nhds hgh) fun r hr =>
     sT0 hr.le
   rw[hev.deriv_eq,deriv_const]
  have hhc:qiM δ t=h₀ t:=by simp[qiM,if_pos ht1,h0]
  have hhc':qiu δ t=h₀' t:=by simp[qiu,if_pos ht1,h0,h0']
  simp only[qh9,hhc,hhc',h₀_ode ht1,sub_self]
 rcases eq_or_lt_of_le hs with rfl | hst
 {have hiV:Tendsto (fun n:ℕ=>(1-2 * δ)-1/((n:ℝ)+1)) atTop (𝓝 (1-2 * δ)):=by
   have h0:Tendsto (fun n:ℕ=>(1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0):=
    tendsto_one_div_add_atTop_nhds_zero_nat
   simpa using tendsto_const_nhds.sub h0
  have hY:Tendsto (fun n:ℕ=>qh9 δ ((1-2 * δ)-1/((n:ℝ)+1))) atTop (𝓝 (qh9 δ (1-2 * δ))):=
   (qcI hδ).continuousAt.tendsto.comp hiV
  have hdq:(fun n:ℕ=>qh9 δ ((1-2 * δ)-1/((n:ℝ)+1)))=fun _=>0:=by ext n;exact hlt _ (sub_lt_self _ (by positivity))
  rw[hdq] at hY;exact tendsto_nhds_unique hY tendsto_const_nhds}
 {exact hlt s hst}
noncomputable def qiv (x:ℝ):ℝ:=
 ∫ u in (0:ℝ)..(1:ℝ),(sqrt (1-x*u^2))⁻¹
noncomputable def qia (x:ℝ):ℝ:=
 ∫ u in (0:ℝ)..(1:ℝ),u^2/(2*(1-x*u^2)*sqrt (1-x*u^2))
lemma qce {x u:ℝ} (hx:x < 1) (hu0:0<=u) (hu1:u<=1) :
 0 < 1-x*u^2:=by
 have hhs:u^2<=1:=by nlinarith
 by_cases hx0:0<=x
 {nlinarith}
 {nlinarith [sq_nonneg u]}
lemma qc9 {x:ℝ} (hx:x < 1):HasDerivAt qiv (qia x) x:=by
  let c:=min (1/2:ℝ) ((1-x)/2);have hc:0 < c:=lt_min (by norm_num) (by linarith);have hc1:c<=1/2:=min_le_left _ _;have hc2:c<=(1-x)/2:=min_le_right _ _;let s:Set ℝ:=Iio (x+c);have hxs:x∈s:=show x < x+c by linarith
  have hs:s∈𝓝 x:=isOpen_Iio.mem_nhds hxs
  have hhl:∀ z∈s,∀ u∈uIcc (0:ℝ) 1,c<=1-z*u^2:=by
    intro z hz u hu;rw[uIC zero_le_one] at hu;have hhs:u^2<=1:=by nlinarith [hu.1,hu.2]
    have hsU:z < x+c:=hz
    by_cases hz0:0<=z
    {have:z*u^2<=z*1:=mul_le_mul_of_nonneg_left hhs hz0
     linarith}
    {have:z*u^2<=0:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz0) (sq_nonneg u)
     linarith}
  have hgK:∀ z∈s,ContinuousOn (fun u:ℝ=>(sqrt (1-z*u^2))⁻¹) (uIcc 0 1):=by
    intro z hz
    refine (cQ.comp (cK.sub (cK.mul (continuous_pow 2)))).continuousOn.inv₀ ?_
    intro u hu;exact (sP.mpr (lt_of_lt_of_le hc (hhl z hz u hu))).ne'
  have hcont_F':∀ z∈s,ContinuousOn
      (fun u:ℝ=>u^2/(2*(1-z*u^2)*sqrt (1-z*u^2))) (uIcc 0 1):=by
    intro z hz
    refine (continuous_pow 2).continuousOn.div ?_ ?_
    {exact ((cK.mul (cK.sub (cK.mul (continuous_pow 2)))).mul
       (cQ.comp (cK.sub (cK.mul (continuous_pow 2))))).continuousOn}
    {intro u hu;have hge:=hhl z hz u hu;have hX:0 < 1-z*u^2:=lt_of_lt_of_le hc hge;have hsp:=sP.mpr hX;positivity}
  have he5:=intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (a:=(0:ℝ)) (b:=(1:ℝ))
    (F:=fun z u=>(sqrt (1-z*u^2))⁻¹)
    (F':=fun z u=>u^2/(2*(1-z*u^2)*sqrt (1-z*u^2)))
    (bound:=fun _=>(2*c*sqrt c)⁻¹)
    hs
    (eM hs fun z hz =>
      ((hgK z hz).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    ((hgK x hxs).intervalIntegrable)
    (((hcont_F' x hxs).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun u hu z hz=>by
      have hu':u∈Icc (0:ℝ) 1:=by rw[Set.uIoc_of_le zero_le_one] at hu;exact ⟨hu.1.le,hu.2⟩
      have hku:u∈uIcc (0:ℝ) 1:=by rw[uIC zero_le_one];exact hu'
      have hge:=hhl z hz u hku;have hX:0 < 1-z*u^2:=lt_of_lt_of_le hc hge;have hsc:0 < sqrt c:=sP.mpr hc;have hsu:sqrt c<=sqrt (1-z*u^2):=Real.sqrt_le_sqrt hge
      have htq:2*c*sqrt c<=2*(1-z*u^2)*sqrt (1-z*u^2):=by
        have h1:2*c<=2*(1-z*u^2):=by linarith
        exact mul_le_mul h1 hsu hsc.le (by positivity)
      have hxC:u^2<=1:=by nlinarith [hu'.1,hu'.2]
      rw[Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      calc u^2/(2*(1-z*u^2)*sqrt (1-z*u^2))
          ≤ 1/(2*(1-z*u^2)*sqrt (1-z*u^2)):=
            div_le_div_of_nonneg_right hxC (by positivity)
        _<=1/(2*c*sqrt c):=one_div_le_one_div_of_le (by positivity) htq
        _=(2*c*sqrt c)⁻¹:=one_div _)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun u hu z hz=>by
      have hku:u∈uIcc (0:ℝ) 1:=Set.uIoc_subset_uIcc hu;have hX:0 < 1-z*u^2:=lt_of_lt_of_le hc (hhl z hz u hku);have hsp:=sP.mpr hX
      have hbb:sqrt (1-z*u^2)*sqrt (1-z*u^2)=1-z*u^2:=
        sM hX.le
      have h1:HasDerivAt (fun w:ℝ=>1-w*u^2) (-(u^2)) z:=
        ((hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id z).mul_const (u^2))).congr_deriv (by ring)
      exact ((h1.sqrt (ne_of_gt hX)).inv hsp.ne').congr_deriv
        (by simp only[sQ hX.le];field_simp [hX.ne',hsp.ne']))
  exact he5.2
lemma qbL {x:ℝ} (hx:x < 1):ContinuousAt qia x:=by
 let c:=min (1/2:ℝ) ((1-x)/2);have hc:0 < c:=lt_min (by norm_num) (by linarith);have hc1:c<=1/2:=min_le_left _ _;have hc2:c<=(1-x)/2:=min_le_right _ _;let U:Set ℝ:=Iio (x+c);have hU:IsOpen U:=isOpen_Iio;have hxU:x∈U:=show x < x+c by linarith
 let g:U->ℝ->ℝ:=fun z u =>
  u^2/(2*max c (1-z.1*u^2)*sqrt (max c (1-z.1*u^2)))
 have heP:Continuous (Function.uncurry g):=by
  refine ((continuous_pow 2).comp cS).div ?_ ?_
  {have hm:Continuous (fun p:U × ℝ=>max c (1-p.1.1*p.2^2)):=
    cK.max (cK.sub ((continuous_subtype_val.comp cF).mul ((continuous_pow 2).comp cS)))
   exact (cK.mul hm).mul (cQ.comp hm)}
  {intro p;have hX:0 < max c (1-p.1.1*p.2^2):=lt_of_lt_of_le hc (le_max_left _ _);have hsp:=sP.mpr hX;positivity}
 have hlC:Continuous (fun z:U=>∫ u in (0:ℝ)..(1:ℝ),g z u):=
  qh heP
 have hiA:∀ z:U,∫ u in (0:ℝ)..(1:ℝ),g z u=qia z.1:=by
  intro z
  refine intervalIntegral.integral_congr fun u hu=>?_
  rw[uIC zero_le_one] at hu;have hhs:u^2<=1:=by nlinarith [hu.1,hu.2]
  have hsU:z.1 < x+c:=z.2
  have hge:c<=1-z.1*u^2:=by
   by_cases hz0:0<=z.1
   {have:z.1*u^2<=z.1*1:=mul_le_mul_of_nonneg_left hhs hz0
    linarith}
   {have:z.1*u^2<=0:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz0) (sq_nonneg u)
    linarith}
  simp[g,max_eq_right hge]
 have hva:ContinuousOn qia U:=
  continuousOn_iff_continuous_domRestrict.mpr (by
   have hjd:U.domRestrict qia=fun z:U=>∫ u in (0:ℝ)..(1:ℝ),g z u:=by ext z;exact (hiA z).symm
   rw[hjd];exact hlC)
 exact hva.continuousAt (hU.mem_nhds hxU)
lemma qgY {x:ℝ} (hx:x < 1) :
 qiv x+2*x*qia x=(sqrt (1-x))⁻¹:=by
 have hd:∀ u∈uIcc (0:ℝ) 1,HasDerivAt (fun s=>s*(sqrt (1-x*s^2))⁻¹)
   ((sqrt (1-x*u^2))⁻¹ + 2*x*(u^2/(2*(1-x*u^2)*sqrt (1-x*u^2)))) u:=by
  intro u hu;rw[uIC zero_le_one] at hu;have hX:=qce hx hu.1 hu.2;have hsp:=sP.mpr hX
  have hbb:sqrt (1-x*u^2)*sqrt (1-x*u^2)=1-x*u^2:=
   sM hX.le
  have h1:HasDerivAt (fun s:ℝ=>1-x*s^2) (-(2*x*u)) u:=
   ((hasDerivAt_const u (1:ℝ)).sub ((hasDerivAt_pow 2 u).const_mul x)).congr_deriv (by ring)
  exact ((hasDerivAt_id u).mul ((h1.sqrt (ne_of_gt hX)).inv hsp.ne')).congr_deriv
   (by simp only[Pi.inv_apply,id_eq,sQ hX.le];field_simp [hX.ne',hsp.ne'])
 have hfJ:IntervalIntegrable (fun u=>(sqrt (1-x*u^2))⁻¹) volume 0 1:=by
  refine ContinuousOn.intervalIntegrable ?_
  refine (cQ.comp (cK.sub (cK.mul (continuous_pow 2)))).continuousOn.inv₀ ?_
  intro u hu;rw[uIC zero_le_one] at hu;exact (sP.mpr (qce hx hu.1 hu.2)).ne'
 have heX:IntervalIntegrable (fun u=>u^2/(2*(1-x*u^2)*sqrt (1-x*u^2))) volume 0 1:=by
  refine ContinuousOn.intervalIntegrable ?_
  refine (continuous_pow 2).continuousOn.div ?_ ?_
  {exact ((cK.mul (cK.sub (cK.mul (continuous_pow 2)))).mul
    (cQ.comp (cK.sub (cK.mul (continuous_pow 2))))).continuousOn}
  {intro u hu;rw[uIC zero_le_one] at hu;have hX:=qce hx hu.1 hu.2;have hsp:=sP.mpr hX;positivity}
 have hcK:=iD hd (hfJ.add (heX.const_mul (2*x)));rw[intervalIntegral.integral_add hfJ (heX.const_mul (2*x)),intervalIntegral.integral_const_mul] at hcK;simpa[qiv,qia] using hcK
noncomputable def phi₀ (τ : ℝ):ℝ:=
 -(3 - τ)⁻¹ - 2/((3 - τ)*sqrt (3 - τ))*qiv ((τ + 1)/4)
noncomputable def phi₀' (τ : ℝ):ℝ:=
 -(3 - τ)⁻¹ ^ 2-3/((3 - τ)^2*sqrt (3 - τ))*qiv ((τ + 1)/4) - 1/(2*(3 - τ)*sqrt (3 - τ))*qia ((τ + 1)/4)
lemma qea₀ {τ : ℝ} (hτ : τ < 3):HasDerivAt phi₀ (phi₀' τ) τ:=by
 have h3m:0 < 3 - τ:=by linarith
 have hZ:0 < sqrt (3 - τ):=sP.mpr h3m;have hbb:sqrt (3 - τ)*sqrt (3 - τ)=3 - τ:=sM h3m.le
 have h1:HasDerivAt (fun x:ℝ=>3-x) (-1) τ:=
  ((hasDerivAt_const τ (3:ℝ)).sub (hasDerivAt_id τ)).congr_deriv (by ring)
 have hA:HasDerivAt (fun x:ℝ=>-(3-x)⁻¹) (-(3 - τ)⁻¹ ^ 2) τ:=
  ((h1.inv h3m.ne').neg).congr_deriv (by field_simp [h3m.ne'])
 have h3:HasDerivAt (fun x:ℝ=>(3-x)*sqrt (3-x))
  (-(3/2)*sqrt (3 - τ)) τ:=
  (h1.mul (h1.sqrt h3m.ne')).congr_deriv (by field_simp [hZ.ne'];nlinarith)
 have h4:HasDerivAt (fun x:ℝ=>2/((3-x)*sqrt (3-x)))
  (3/((3 - τ)^2*sqrt (3 - τ))) τ:=
  ((hasDerivAt_const τ (2:ℝ)).div h3 (ne_of_gt (by positivity))).congr_deriv
   (by field_simp [h3m.ne',hZ.ne'];nlinarith)
 have hcq:HasDerivAt (fun x:ℝ=>(x+1)/4) (1/4) τ:=
  (((hasDerivAt_id τ).add_const (1:ℝ)).div_const 4).congr_deriv (by ring)
 have h5:HasDerivAt (fun x:ℝ=>qiv ((x+1)/4)) (qia ((τ + 1)/4)*(1/4)) τ:=
  (qc9 (by linarith)).comp τ hcq
 exact (hA.sub (h4.mul h5)).congr_deriv (by simp only[phi₀'];field_simp [h3m.ne',hZ.ne'];ring)
lemma phi₀_ode {τ : ℝ} (hτ : τ < 3) :
 2 * τ * phi₀ τ - (τ + 1)*(3 - τ)*phi₀' τ = 1:=by
 have h3m:0 < 3 - τ:=by linarith
 have hZ:0 < sqrt (3 - τ):=sP.mpr h3m;have hgD:=qgY (x:=(τ + 1)/4) (by linarith)
 have h1m:sqrt (1-(τ + 1)/4)=sqrt (3 - τ)/2:=by
  have hE:1-(τ + 1)/4=(3 - τ)/4:=by ring
  rw[hE,Real.sqrt_div h3m.le,show sqrt 4=2 by norm_num]
 rw[h1m] at hgD;have hode':qiv ((τ + 1)/4)+2*((τ + 1)/4)*qia ((τ + 1)/4)=2/sqrt (3 - τ):=by rw[hgD];field_simp [hZ.ne']
 simp only[phi₀,phi₀']
 have h1:2 * τ * (-(3 - τ)⁻¹ - 2/((3 - τ)*sqrt (3 - τ))*qiv ((τ + 1)/4)) - (τ + 1)*(3 - τ)*(-(3 - τ)⁻¹ ^ 2-3/((3 - τ)^2*sqrt (3 - τ))*qiv ((τ + 1)/4) - 1/(2*(3 - τ)*sqrt (3 - τ))*qia ((τ + 1)/4)) = (1 - τ)/(3 - τ) + (qiv ((τ + 1)/4)+2*((τ + 1)/4)*qia ((τ + 1)/4))/sqrt (3 - τ):=by
  field_simp [h3m.ne',hZ.ne'];ring
 rw[h1,hode'];have hbb:sqrt (3 - τ)*sqrt (3 - τ)=3 - τ:=sM h3m.le;field_simp [h3m.ne',hZ.ne'];nlinarith
lemma qda₀' {τ : ℝ} (hτ : τ < 3):ContinuousAt phi₀' τ:=by
 have h3m:0 < 3 - τ:=by linarith
 have hZ:0 < sqrt (3 - τ):=sP.mpr h3m;have hcq:Continuous (fun x:ℝ=>(x+1)/4):=(cI.add cK).div_const 4
 have hJ:ContinuousAt (fun x=>qiv ((x+1)/4)) τ:=
  (qc9 (by linarith)).continuousAt.comp hcq.continuousAt
 have hJ':ContinuousAt (fun x=>qia ((x+1)/4)) τ:=
  (qbL (by linarith)).comp hcq.continuousAt
 have hbd:ContinuousAt (fun x=>3-x) τ:=continuousAt_const.sub continuousAt_id;have hes:ContinuousAt (fun x=>sqrt (3-x)) τ:=cQ.continuousAt.comp hbd;have hks:(3 - τ)^2*sqrt (3 - τ)≠0:=ne_of_gt (mul_pos (sq_pos_of_pos h3m) hZ);have hkf:2*(3 - τ)*sqrt (3 - τ)≠0:=ne_of_gt (mul_pos (mul_pos (by norm_num) h3m) hZ)
 exact (((hbd.inv₀ h3m.ne').pow 2).neg.sub ((continuousAt_const.div ((hbd.pow 2).mul hes) hks).mul hJ)).sub
  ((continuousAt_const.div ((continuousAt_const.mul hbd).mul hes) hkf).mul hJ')
noncomputable def qib (δ τ : ℝ):ℝ:=
 if τ < 3 then (1-smoothTransition ((τ - (3-2 * δ)) / δ))*phi₀ τ else 0
noncomputable def qhy (δ τ : ℝ):ℝ:=
 if τ < 3 then
  -(deriv smoothTransition ((τ - (3-2 * δ)) / δ) / δ)*phi₀ τ + (1-smoothTransition ((τ - (3-2 * δ)) / δ))*phi₀' τ
 else 0
noncomputable def qhz (δ τ : ℝ):ℝ:=
 1-(2 * τ * qib δ τ - (τ + 1)*(3 - τ)*qhy δ τ)
lemma qcJ {δ : ℝ} (hδ : 0 < δ) (τ : ℝ):HasDerivAt (qib δ) (qhy δ τ) τ:=by
 by_cases hτ : τ < 3
 {have hcq:HasDerivAt (fun x:ℝ=>(x-(3-2 * δ)) / δ) (1 / δ) τ:=
   (((hasDerivAt_id τ).sub_const (3-2 * δ)).div_const δ).congr_deriv (by ring)
  have hst:HasDerivAt (fun x:ℝ=>1-smoothTransition ((x-(3-2 * δ)) / δ))
   (-(deriv smoothTransition ((τ - (3-2 * δ)) / δ) / δ)) τ:=by
   have hfX:ContDiff ℝ 2 smoothTransition:=Real.smoothTransition.contDiff (n:=2);have hd:=(hfX.differentiable (by norm_num) ((τ - (3-2 * δ)) / δ)).hasDerivAt;have hbh:=hd.comp τ hcq
   have hbd:HasDerivAt (fun x:ℝ=>1-smoothTransition ((x-(3-2 * δ)) / δ))
    (0-deriv smoothTransition ((τ - (3-2 * δ)) / δ)*(1 / δ)) τ:=
    (hasDerivAt_const τ (1:ℝ)).sub hbh
   exact hbd.congr_deriv (by ring)
  have hcB:=hst.mul (qea₀ hτ)
  have hev:qib δ =ᶠ[𝓝 τ] fun x=>(1-smoothTransition ((x-(3-2 * δ)) / δ))*phi₀ x:=
   eM (isOpen_Iio.mem_nhds hτ) fun x hx=>if_pos hx
  have heq':qhy δ τ = -(deriv smoothTransition ((τ - (3-2 * δ)) / δ) / δ)*phi₀ τ + (1-smoothTransition ((τ - (3-2 * δ)) / δ))*phi₀' τ:=if_pos hτ;rw[heq'];exact hcB.congr_of_eventuallyEq hev}
 {push Not at hτ
  have hev:qib δ =ᶠ[𝓝 τ] fun _=>(0:ℝ):=by
   refine eM (isOpen_Ioi.mem_nhds (show 3 - δ < τ by linarith)) fun x hx=>?_
   rw[Set.mem_Ioi] at hx
   by_cases hx3:x < 3
   {simp only[qib,if_pos hx3]
    have hge:1<=(x-(3-2 * δ)) / δ:=by rw[le_div_iff₀ hδ];linarith
    simp[sT1 hge]}
   {exact if_neg hx3}
  have h0:qhy δ τ = 0:=if_neg (not_lt.mpr hτ);rw[h0];exact (hasDerivAt_const τ (0:ℝ)).congr_of_eventuallyEq hev}
lemma qcf {δ : ℝ} (hδ : 0 < δ):Continuous (qhy δ):=by
 rw[continuous_iff_continuousAt];intro τ
 by_cases hτ : τ < 3
 {have hcq:Continuous (fun x=>(x-(3-2 * δ)) / δ):=
   (cI.sub cK).div_const δ
  have hst:Continuous (fun x=>smoothTransition ((x-(3-2 * δ)) / δ)):=
   Real.smoothTransition.continuous.comp hcq
  have hst':Continuous (fun x=>deriv smoothTransition ((x-(3-2 * δ)) / δ)):=
   ((Real.smoothTransition.contDiff (n:=2)).continuous_deriv (by norm_num)).comp hcq
  have hca:ContinuousAt (fun x =>
   -(deriv smoothTransition ((x-(3-2 * δ)) / δ) / δ)*phi₀ x + (1-smoothTransition ((x-(3-2 * δ)) / δ))*phi₀' x) τ:=
   (((hst'.div_const δ).neg.continuousAt).mul (qea₀ hτ).continuousAt).add
    ((cK.sub hst).continuousAt.mul (qda₀' hτ))
  exact hca.congr (eM (isOpen_Iio.mem_nhds hτ) fun x hx=>(if_pos hx).symm)}
 {push Not at hτ
  have hev:qhy δ =ᶠ[𝓝 τ] fun _=>(0:ℝ):=by
   refine eM (isOpen_Ioi.mem_nhds (show 3 - δ < τ by linarith)) fun x hx=>?_
   rw[Set.mem_Ioi] at hx
   by_cases hx3:x < 3
   {simp only[qhy,if_pos hx3]
    have hgt:1 < (x-(3-2 * δ)) / δ:=by rw[lt_div_iff₀ hδ];linarith
    have h1:smoothTransition ((x-(3-2 * δ)) / δ)=1:=
     sT1 hgt.le
    have h1':deriv smoothTransition ((x-(3-2 * δ)) / δ)=0:=by
     have hjc:smoothTransition =ᶠ[𝓝 ((x-(3-2 * δ)) / δ)] fun _=>(1:ℝ):=
      eM (isOpen_Ioi.mem_nhds hgt) fun t ht =>
       sT1 ht.le
     rw[hjc.deriv_eq,deriv_const]
    simp[h1,h1']}
   {exact if_neg hx3}
  exact continuousAt_const.congr hev.symm}
lemma qcg {δ : ℝ} (hδ : 0 < δ):Continuous (qhz δ):=by
 have hc:Continuous (qib δ):=
  continuous_iff_continuousAt.mpr fun τ=>(qcJ hδ τ).continuousAt
 exact cK.sub
  (((cK.mul cI).mul hc).sub (((cI.add cK).mul (cK.sub cI)).mul (qcf hδ)))
lemma q8 {δ τ : ℝ} (hδ : 0 < δ) (hτ : τ <= 3-2 * δ) :
 qhz δ τ = 0:=by
 have hlt:∀ t < 3-2 * δ,qhz δ t=0:=by
  intro t ht;have ht3:t < 3:=by linarith
  have hgh:(t-(3-2 * δ)) / δ < 0:=div_neg_of_neg_of_pos (by linarith) hδ
  have h0:smoothTransition ((t-(3-2 * δ)) / δ)=0:=
   sT0 hgh.le
  have h0':deriv smoothTransition ((t-(3-2 * δ)) / δ)=0:=by
   have hev:smoothTransition =ᶠ[𝓝 ((t-(3-2 * δ)) / δ)] fun _=>(0:ℝ):=
    eM (isOpen_Iio.mem_nhds hgh) fun r hr =>
     sT0 hr.le
   rw[hev.deriv_eq,deriv_const]
  have hpc:qib δ t=phi₀ t:=by simp[qib,if_pos ht3,h0]
  have hpc':qhy δ t=phi₀' t:=by simp[qhy,if_pos ht3,h0,h0']
  simp only[qhz,hpc,hpc',phi₀_ode ht3,sub_self]
 rcases eq_or_lt_of_le hτ with rfl | hst
 {have hiV:Tendsto (fun n:ℕ=>(3-2 * δ)-1/((n:ℝ)+1)) atTop (𝓝 (3-2 * δ)):=by
   have h0:Tendsto (fun n:ℕ=>(1:ℝ)/((n:ℝ)+1)) atTop (𝓝 0):=
    tendsto_one_div_add_atTop_nhds_zero_nat
   simpa using tendsto_const_nhds.sub h0
  have hY:Tendsto (fun n:ℕ=>qhz δ ((3-2 * δ)-1/((n:ℝ)+1))) atTop (𝓝 (qhz δ (3-2 * δ))):=
   (qcg hδ).continuousAt.tendsto.comp hiV
  have hdq:(fun n:ℕ=>qhz δ ((3-2 * δ)-1/((n:ℝ)+1)))=fun _=>0:=by ext n;exact hlt _ (sub_lt_self _ (by positivity))
  rw[hdq] at hY;exact tendsto_nhds_unique hY tendsto_const_nhds}
 {exact hlt τ hst}
def qiw (a b c:Fin 3->ℝ):ℝ:=
 a 0*(b 1*c 2-b 2*c 1)-a 1*(b 0*c 2-b 2*c 0)+a 2*(b 0*c 1-b 1*c 0)
def qix (q a b c:Fin 4->ℝ):ℝ:=
 q 0*qiw ![a 1,a 2,a 3] ![b 1,b 2,b 3] ![c 1,c 2,c 3] -
 a 0*qiw ![q 1,q 2,q 3] ![b 1,b 2,b 3] ![c 1,c 2,c 3] +
 b 0*qiw ![q 1,q 2,q 3] ![a 1,a 2,a 3] ![c 1,c 2,c 3] -
 c 0*qiw ![q 1,q 2,q 3] ![a 1,a 2,a 3] ![b 1,b 2,b 3]
lemma qfX (q a b c:Fin 4->ℝ)
 (hqq:q 0^2+q 1^2+q 2^2+q 3^2=1)
 (hqa:q 0*a 0+q 1*a 1+q 2*a 2+q 3*a 3=0)
 (hqb:q 0*b 0+q 1*b 1+q 2*b 2+q 3*b 3=0)
 (hqc:q 0*c 0+q 1*c 1+q 2*c 2+q 3*c 3=0) :
 qiw ![a 1,a 2,a 3] ![b 1,b 2,b 3] ![c 1,c 2,c 3]=q 0*qix q a b c:=by
 simp only[qix,qiw,cZ,cO,cW,cH,cL]
 linear_combination
  -(a 1*(b 2*c 3-b 3*c 2)-a 2*(b 1*c 3-b 3*c 1)+a 3*(b 1*c 2-b 2*c 1))*hqq +
  (q 1*(b 2*c 3-b 3*c 2)-q 2*(b 1*c 3-b 3*c 1)+q 3*(b 1*c 2-b 2*c 1))*hqa -
  (q 1*(a 2*c 3-a 3*c 2)-q 2*(a 1*c 3-a 3*c 1)+q 3*(a 1*c 2-a 2*c 1))*hqb +
  (q 1*(a 2*b 3-a 3*b 2)-q 2*(a 1*b 3-a 3*b 1)+q 3*(a 1*b 2-a 2*b 1))*hqc
lemma qdb (q a b c:Fin 4->ℝ)
 (hqq:q 0^2+q 1^2+q 2^2+q 3^2=1)
 (hqa:q 0*a 0+q 1*a 1+q 2*a 2+q 3*a 3=0)
 (hqb:q 0*b 0+q 1*b 1+q 2*b 2+q 3*b 3=0)
 (hqc:q 0*c 0+q 1*c 1+q 2*c 2+q 3*c 3=0) :
 a 0*qiw ![q 1,q 2,q 3] ![b 1,b 2,b 3] ![c 1,c 2,c 3] +
 b 0*qiw ![q 1,q 2,q 3] ![c 1,c 2,c 3] ![a 1,a 2,a 3] +
 c 0*qiw ![q 1,q 2,q 3] ![a 1,a 2,a 3] ![b 1,b 2,b 3] =
 -(1-q 0^2)*qix q a b c:=by
 have h1:=qfX q a b c hqq hqa hqb hqc;have h2:qiw ![q 1,q 2,q 3] ![c 1,c 2,c 3] ![a 1,a 2,a 3] = -qiw ![q 1,q 2,q 3] ![a 1,a 2,a 3] ![c 1,c 2,c 3]:=by simp[qiw];ring
 have h3:qix q a b c=q 0*qiw ![a 1,a 2,a 3] ![b 1,b 2,b 3] ![c 1,c 2,c 3] - (a 0*qiw ![q 1,q 2,q 3] ![b 1,b 2,b 3] ![c 1,c 2,c 3] - b 0*qiw ![q 1,q 2,q 3] ![a 1,a 2,a 3] ![c 1,c 2,c 3] + c 0*qiw ![q 1,q 2,q 3] ![a 1,a 2,a 3] ![b 1,b 2,b 3]):=by simp only[qix];ring
 rw[h2];rw[h1] at h3;linear_combination h3
lemma qs {q:(Fin 3->ℝ)->Fin 4->ℝ}
 (h9:∀ i:Fin 4,ContDiff ℝ ∞ (fun x=>q x i))
 (hbQ:∀ x,∑ i:Fin 4,(q x i)^2=1) (x:Fin 3->ℝ) :
 qhv (fun y=>qgQ (q y)) x = -8*qix (q x) (fun i=>pd 0 (fun y=>q y i) x)
   (fun i=>pd 1 (fun y=>q y i) x) (fun i=>pd 2 (fun y=>q y i) x):=by
 have hqq:q x 0^2+q x 1^2+q x 2^2+q x 3^2=1:=by simpa[f4] using hbQ x
 have hqd:∀ k:Fin 3,q x 0*pd k (fun y=>q y 0) x+q x 1*pd k (fun y=>q y 1) x + q x 2*pd k (fun y=>q y 2) x+q x 3*pd k (fun y=>q y 3) x=0:=by
  intro k
  have h0:pd k (fun y=>∑ i:Fin 4,q y i*q y i) x=0:=by
   have hE:(fun y=>∑ i:Fin 4,q y i*q y i)=fun _=>(1:ℝ):=by ext y;simpa[sq] using hbQ y
   rw[hE];exact qhc k 1 x
  rw[qhY Finset.univ k (fun i y=>q y i*q y i) (fun i _=>(h9 i).mul (h9 i)) x] at h0;have heF:∀ i:Fin 4,pd k (fun y=>q y i*q y i) x=2*(q x i*pd k (fun y=>q y i) x):=by intro i;rw[qhX k (h9 i) (h9 i) x];ring
  simp_rw [heF] at h0;simp only[f4] at h0;linarith
 have hqv:∀ k:Fin 3,pdMat k (fun y=>qgQ (q y)) x = qgQ (fun i=>pd k (fun y=>q y i) x):=by
  intro k;ext r c
  fin_cases r<;>fin_cases c <;>
   simp[pdMat,qgQ,qhW k (h9 _)]
 let dq:Fin 3->Fin 4->ℝ:=fun k i=>pd k (fun y=>q y i) x
 let w:Fin 3->Fin 3->ℝ:=fun k =>
  ![q x 0*dq k 1-q x 1*dq k 0-q x 2*dq k 3+q x 3*dq k 2,q x 0*dq k 2+q x 1*dq k 3-q x 2*dq k 0-q x 3*dq k 1,q x 0*dq k 3-q x 1*dq k 2+q x 2*dq k 1-q x 3*dq k 0]
 have hh2:∀ k:Fin 3,mcL (fun y=>qgQ (q y)) k x = qgQ ![0,w k 0,w k 1,w k 2]:=by
  intro k;simp only[mcL,hqv k];have hk:=hqd k;ext r c
  fin_cases r<;>fin_cases c <;>
   simp[qgQ,mA,mT,f4,w,dq] <;>
   linarith
 have hpo:(qio (qgQ ![0,w 0 0,w 0 1,w 0 2]) (qgQ ![0,w 1 0,w 1 1,w 1 2]) * qgQ ![0,w 2 0,w 2 1,w 2 2]).trace=-8*qiw (w 0) (w 1) (w 2):=by
  simp[qio,Matrix.trace,Matrix.diag,mA,qgQ,f4,qiw];ring
 have htx:qiw (w 0) (w 1) (w 2)=qix (q x) (dq 0) (dq 1) (dq 2):=by
  have h0:=hqd 0;have h1:=hqd 1;have h2:=hqd 2;let M:Mat 4:=!![q x 0,dq 0 0,dq 1 0,dq 2 0;q x 1,dq 0 1,dq 1 1,dq 2 1;q x 2,dq 0 2,dq 1 2,dq 2 2;q x 3,dq 0 3,dq 1 3,dq 2 3];let N:Mat 4:=(qgQ (q x))ᵀ*M
  have hoe:N=!![1,0,0,0;0,w 0 0,w 1 0,w 2 0;0,w 0 1,w 1 1,w 2 1;0,w 0 2,w 1 2,w 2 2]:=by
   ext r c;fin_cases r<;>fin_cases c <;>
    simp[N,M,qgQ,mA,mT,f4,w,dq] <;>
    first | ring1 | linear_combination hqq | linear_combination h0 | linear_combination h1 | linear_combination h2
  have hwm:M.det=qix (q x) (dq 0) (dq 1) (dq 2):=by
   rw[Matrix.det_succ_row_zero];simp[M,qix,qiw,f4,mD3,Matrix.submatrix_apply,Fin.succAbove];ring
  have hry:N.det=qiw (w 0) (w 1) (w 2):=by
   rw[hoe,Matrix.det_succ_row_zero];simp[qiw,f4,mD3,Matrix.submatrix_apply,Fin.succAbove];ring
  have hsA:(qgQ (q x))ᵀ.det=1:=by rw[mDT];exact qbo (hbQ x)
  have hmW:N.det=(qgQ (q x))ᵀ.det*M.det:=mDM _ _;rw[hry,hsA,one_mul,hwm] at hmW;exact hmW
 unfold qhv;rw[hh2 0,hh2 1,hh2 2,hpo,htx]
lemma qt {q:(Fin 3->ℝ)->Fin 4->ℝ}
    (h9:∀ i:Fin 4,ContDiff ℝ ∞ (fun x=>q x i))
    (hbQ:∀ x,∑ i:Fin 4,(q x i)^2=1)
    (hgg:∀ x,q (x+(2*pi)•Pi.single 1 1)=q x)
    (hgZ:∀ x,q (x+(2*pi)•Pi.single 2 1)=q x)
    (hkN:∀ va vb i,pd 2 (fun y=>q y i) ![0,va,vb]=0)
    (hjx:∀ va vb i,pd 1 (fun y=>q y i) ![pi/2,va,vb]=0)
    {δ : ℝ} (hδ : 0 < δ) :
    qip (fun x=>embed4to8 (qgQ (q x))) = ∫ x in qiL,qh9 δ (q x 0)*qhv (fun y=>qgQ (q y)) x:=by
  let qv:(Fin 3->ℝ)->Fin 3->ℝ:=fun x=>![q x 1,q x 2,q x 3]
  let dqv:Fin 3->(Fin 3->ℝ)->Fin 3->ℝ:=fun k x =>
    ![pd k (fun y=>q y 1) x,pd k (fun y=>q y 2) x,pd k (fun y=>q y 3) x]
  let S0:(Fin 3->ℝ)->ℝ:=fun x=>qiw (qv x) (dqv 1 x) (dqv 2 x);let S1:(Fin 3->ℝ)->ℝ:=fun x=>qiw (qv x) (dqv 2 x) (dqv 0 x);let S2:(Fin 3->ℝ)->ℝ:=fun x=>qiw (qv x) (dqv 0 x) (dqv 1 x)
  have hd9:ContDiff ℝ ∞ S0/\ContDiff ℝ ∞ S1/\ContDiff ℝ ∞ S2:=by
    have heH:∀ j:Fin 3,ContDiff ℝ ∞ (fun x=>qv x j):=fun j=>by
      fin_cases j<;>exact h9 _
    have hcQ:∀ k j:Fin 3,ContDiff ℝ ∞ (fun x=>dqv k x j):=fun k j=>by
      fin_cases j<;>exact qfN k (h9 _)
    have hj9:∀ {A B C:(Fin 3->ℝ)->Fin 3->ℝ},(∀ j,ContDiff ℝ ∞ (fun x=>A x j))->(∀ j,ContDiff ℝ ∞ (fun x=>B x j)) →
        (∀ j,ContDiff ℝ ∞ (fun x=>C x j))->ContDiff ℝ ∞ (fun x=>qiw (A x) (B x) (C x)):=
      fun hA hB hC =>
        (((hA 0).mul (((hB 1).mul (hC 2)).sub ((hB 2).mul (hC 1)))).sub ((hA 1).mul (((hB 0).mul (hC 2)).sub ((hB 2).mul (hC 0))))).add
          ((hA 2).mul (((hB 0).mul (hC 1)).sub ((hB 1).mul (hC 0))))
    exact ⟨hj9 heH (hcQ 1) (hcQ 2),hj9 heH (hcQ 2) (hcQ 0),hj9 heH (hcQ 0) (hcQ 1)⟩
  have hkx:∀ x,pd 0 S0 x+pd 1 S1 x+pd 2 S2 x=3*qiw (dqv 0 x) (dqv 1 x) (dqv 2 x):=by
    intro x
    have hhY:∀ (k:Fin 3) {A B C:(Fin 3->ℝ)->Fin 3->ℝ},(∀ j,ContDiff ℝ ∞ (fun y=>A y j))->(∀ j,ContDiff ℝ ∞ (fun y=>B y j)) →
        (∀ j,ContDiff ℝ ∞ (fun y=>C y j)) →
        pd k (fun y=>qiw (A y) (B y) (C y)) x = qiw (fun j=>pd k (fun y=>A y j) x) (B x) (C x) + qiw (A x) (fun j=>pd k (fun y=>B y j) x) (C x) + qiw (A x) (B x) (fun j=>pd k (fun y=>C y j) x):=by
      intro k A B C hA hB hC;simp only[qiw];rw[qhU k (((hA 0).mul (((hB 1).mul (hC 2)).sub ((hB 2).mul (hC 1)))).sub ((hA 1).mul (((hB 0).mul (hC 2)).sub ((hB 2).mul (hC 0))))) ((hA 2).mul (((hB 0).mul (hC 1)).sub ((hB 1).mul (hC 0)))) x,qhV k ((hA 0).mul (((hB 1).mul (hC 2)).sub ((hB 2).mul (hC 1)))) ((hA 1).mul (((hB 0).mul (hC 2)).sub ((hB 2).mul (hC 0)))) x,qhX k (hA 0) (((hB 1).mul (hC 2)).sub ((hB 2).mul (hC 1))) x,qhX k (hA 1) (((hB 0).mul (hC 2)).sub ((hB 2).mul (hC 0))) x,qhX k (hA 2) (((hB 0).mul (hC 1)).sub ((hB 1).mul (hC 0))) x,qhV k ((hB 1).mul (hC 2)) ((hB 2).mul (hC 1)) x,qhV k ((hB 0).mul (hC 2)) ((hB 2).mul (hC 0)) x,qhV k ((hB 0).mul (hC 1)) ((hB 1).mul (hC 0)) x,qhX k (hB 1) (hC 2) x,qhX k (hB 2) (hC 1) x,qhX k (hB 0) (hC 2) x,qhX k (hB 2) (hC 0) x,qhX k (hB 0) (hC 1) x,qhX k (hB 1) (hC 0) x];ring
    have heH:∀ j:Fin 3,ContDiff ℝ ∞ (fun y=>qv y j):=fun j=>by fin_cases j<;>exact h9 _
    have hcQ:∀ k j:Fin 3,ContDiff ℝ ∞ (fun y=>dqv k y j):=fun k j=>by
      fin_cases j<;>exact qfN k (h9 _)
    have hiz:∀ k:Fin 3,(fun j=>pd k (fun y=>qv y j) x)=dqv k x:=fun k=>by
      ext j;fin_cases j<;>rfl
    have hfV:∀ (a b:Fin 3),(fun j=>pd a (fun y=>dqv b y j) x) = (fun j=>pd b (fun y=>dqv a y j) x):=fun a b=>by
      ext j;fin_cases j<;>exact qhu a b (h9 _) x
    rw[hhY 0 heH (hcQ 1) (hcQ 2),hhY 1 heH (hcQ 2) (hcQ 0),hhY 2 heH (hcQ 0) (hcQ 1),hiz 0,hiz 1,hiz 2,hfV 1 0,hfV 2 0,hfV 2 1];simp only[qiw];ring
  let P0:(Fin 3->ℝ)->ℝ:=fun x=>-8*qiM δ (q x 0)*S0 x;let P1:(Fin 3->ℝ)->ℝ:=fun x=>-8*qiM δ (q x 0)*S1 x;let P2:(Fin 3->ℝ)->ℝ:=fun x=>-8*qiM δ (q x 0)*S2 x
  let D0:(Fin 3->ℝ)->ℝ:=fun x =>
    -8*(qiu δ (q x 0)*pd 0 (fun y=>q y 0) x*S0 x+qiM δ (q x 0)*pd 0 S0 x)
  let D1:(Fin 3->ℝ)->ℝ:=fun x =>
    -8*(qiu δ (q x 0)*pd 1 (fun y=>q y 0) x*S1 x+qiM δ (q x 0)*pd 1 S1 x)
  let D2:(Fin 3->ℝ)->ℝ:=fun x =>
    -8*(qiu δ (q x 0)*pd 2 (fun y=>q y 0) x*S2 x+qiM δ (q x 0)*pd 2 S2 x)
  have hhO:∀ x,D0 x+D1 x+D2 x=(1-qh9 δ (q x 0))*qhv (fun y=>qgQ (q y)) x:=by
    intro x;rw[qs h9 hbQ x];have hqq:q x 0^2+q x 1^2+q x 2^2+q x 3^2=1:=by simpa[f4] using hbQ x
    have hqd:∀ k:Fin 3,q x 0*pd k (fun y=>q y 0) x+q x 1*pd k (fun y=>q y 1) x + q x 2*pd k (fun y=>q y 2) x+q x 3*pd k (fun y=>q y 3) x=0:=by
      intro k
      have h0:pd k (fun y=>∑ i:Fin 4,q y i*q y i) x=0:=by
        have hE:(fun y=>∑ i:Fin 4,q y i*q y i)=fun _=>(1:ℝ):=by ext y;simpa[sq] using hbQ y
        rw[hE];exact qhc k 1 x
      rw[qhY Finset.univ k (fun i y=>q y i*q y i) (fun i _=>(h9 i).mul (h9 i)) x] at h0;have heF:∀ i:Fin 4,pd k (fun y=>q y i*q y i) x=2*(q x i*pd k (fun y=>q y i) x):=by intro i;rw[qhX k (h9 i) (h9 i) x];ring
      simp_rw [heF] at h0;simp only[f4] at h0;linarith
    have hA:=qfX (q x) (fun i=>pd 0 (fun y=>q y i) x)
      (fun i=>pd 1 (fun y=>q y i) x) (fun i=>pd 2 (fun y=>q y i) x) hqq (hqd 0) (hqd 1) (hqd 2)
    have hB:=qdb (q x) (fun i=>pd 0 (fun y=>q y i) x)
      (fun i=>pd 1 (fun y=>q y i) x) (fun i=>pd 2 (fun y=>q y i) x) hqq (hqd 0) (hqd 1) (hqd 2)
    have hkd:=hkx x
    have hS0:S0 x=qiw ![q x 1,q x 2,q x 3] ![pd 1 (fun y=>q y 1) x,pd 1 (fun y=>q y 2) x,pd 1 (fun y=>q y 3) x]
        ![pd 2 (fun y=>q y 1) x,pd 2 (fun y=>q y 2) x,pd 2 (fun y=>q y 3) x]:=rfl
    have hS1:S1 x=qiw ![q x 1,q x 2,q x 3] ![pd 2 (fun y=>q y 1) x,pd 2 (fun y=>q y 2) x,pd 2 (fun y=>q y 3) x]
        ![pd 0 (fun y=>q y 1) x,pd 0 (fun y=>q y 2) x,pd 0 (fun y=>q y 3) x]:=rfl
    have hS2:S2 x=qiw ![q x 1,q x 2,q x 3] ![pd 0 (fun y=>q y 1) x,pd 0 (fun y=>q y 2) x,pd 0 (fun y=>q y 3) x]
        ![pd 1 (fun y=>q y 1) x,pd 1 (fun y=>q y 2) x,pd 1 (fun y=>q y 3) x]:=rfl
    simp only[D0,D1,D2,qh9]
    calc -8*(qiu δ (q x 0)*pd 0 (fun y=>q y 0) x*S0 x+qiM δ (q x 0)*pd 0 S0 x) +
          -8*(qiu δ (q x 0)*pd 1 (fun y=>q y 0) x*S1 x+qiM δ (q x 0)*pd 1 S1 x) +
          -8*(qiu δ (q x 0)*pd 2 (fun y=>q y 0) x*S2 x+qiM δ (q x 0)*pd 2 S2 x)
        = -8*(qiu δ (q x 0)*(pd 0 (fun y=>q y 0) x*S0 x+pd 1 (fun y=>q y 0) x*S1 x + pd 2 (fun y=>q y 0) x*S2 x)+qiM δ (q x 0)*(pd 0 S0 x+pd 1 S1 x+pd 2 S2 x)):=by ring
      _=-8*(qiu δ (q x 0)*(-(1-q x 0^2)*qix (q x) (fun i=>pd 0 (fun y=>q y i) x) (fun i=>pd 1 (fun y=>q y i) x) (fun i=>pd 2 (fun y=>q y i) x)) + qiM δ (q x 0)*(3*(q x 0*qix (q x) (fun i=>pd 0 (fun y=>q y i) x) (fun i=>pd 1 (fun y=>q y i) x) (fun i=>pd 2 (fun y=>q y i) x)))):=by rw[hkd,hS0,hS1,hS2,hB];congr 4
      _=(1-(1-(3*q x 0*qiM δ (q x 0)-(1-q x 0^2)*qiu δ (q x 0)))) * (-8*qix (q x) (fun i=>pd 0 (fun y=>q y i) x) (fun i=>pd 1 (fun y=>q y i) x) (fun i=>pd 2 (fun y=>q y i) x)):=by ring
  have hh8:Continuous (qiM δ):=
    continuous_iff_continuousAt.mpr fun s=>(qdE hδ s).continuousAt
  have hew:Continuous D0/\Continuous D1/\Continuous D2:=by
    refine ⟨?_,?_,?_⟩
    {exact cK.mul ((((qc8 hδ).comp (h9 0).continuous).mul
       (qfN 0 (h9 0)).continuous).mul hd9.1.continuous |>.add
       ((hh8.comp (h9 0).continuous).mul (qfN 0 hd9.1).continuous))}
    {exact cK.mul ((((qc8 hδ).comp (h9 0).continuous).mul
       (qfN 1 (h9 0)).continuous).mul hd9.2.1.continuous |>.add
       ((hh8.comp (h9 0).continuous).mul (qfN 1 hd9.2.1).continuous))}
    {exact cK.mul ((((qc8 hδ).comp (h9 0).continuous).mul
       (qfN 2 (h9 0)).continuous).mul hd9.2.2.continuous |>.add
       ((hh8.comp (h9 0).continuous).mul (qfN 2 hd9.2.2).continuous))}
  have heW:(∀ θ va vb,HasDerivAt (fun t=>P0 ![t,va,vb]) (D0 ![θ,va,vb]) θ) ∧ (∀ θ va vb,HasDerivAt (fun t=>P1 ![θ,t,vb]) (D1 ![θ,va,vb]) va) ∧ (∀ θ va vb,HasDerivAt (fun t=>P2 ![θ,va,t]) (D2 ![θ,va,vb]) vb):=by
    refine ⟨fun θ va vb=>?_,fun θ va vb=>?_,fun θ va vb=>?_⟩
    {have hq0:=qcz (0:Fin 3) (h9 0) ![0,va,vb] θ
     have hS:=qcz (0:Fin 3) hd9.1 ![0,va,vb] θ
     have hE:∀ t:ℝ,Function.update (![0,va,vb]:Fin 3->ℝ) 0 t=![t,va,vb]:=fun t=>by
       ext i;fin_cases i<;>simp
     simp_rw [hE] at hq0 hS;have hh:=(qdE hδ (q ![θ,va,vb] 0)).comp θ hq0;exact ((hh.const_mul (-8)).mul hS).congr_deriv (by dsimp only[D0,Function.comp_apply];ring)}
    {have hq0:=qcz (1:Fin 3) (h9 0) ![θ,0,vb] va
     have hS:=qcz (1:Fin 3) hd9.2.1 ![θ,0,vb] va
     have hE:∀ t:ℝ,Function.update (![θ,0,vb]:Fin 3->ℝ) 1 t=![θ,t,vb]:=fun t=>by
       ext i;fin_cases i<;>simp
     simp_rw [hE] at hq0 hS;have hh:=(qdE hδ (q ![θ,va,vb] 0)).comp va hq0;exact ((hh.const_mul (-8)).mul hS).congr_deriv (by dsimp only[D1,Function.comp_apply];ring)}
    {have hq0:=qcz (2:Fin 3) (h9 0) ![θ,va,0] vb
     have hS:=qcz (2:Fin 3) hd9.2.2 ![θ,va,0] vb
     have hE:∀ t:ℝ,Function.update (![θ,va,0]:Fin 3->ℝ) 2 t=![θ,va,t]:=fun t=>by
       ext i;fin_cases i<;>simp
     simp_rw [hE] at hq0 hS;have hh:=(qdE hδ (q ![θ,va,vb] 0)).comp vb hq0;exact ((hh.const_mul (-8)).mul hS).congr_deriv (by dsimp only[D2,Function.comp_apply];ring)}
  have hdq:=qp hew.1 hew.2.1 hew.2.2
    heW.1 heW.2.1 heW.2.2
    (fun va vb=>⟨by
        have h2:dqv 2 ![0,va,vb]=![0,0,0]:=by ext j;fin_cases j<;>simp[dqv,hkN]
        simp[P0,S0,h2,qiw],
      by
        have h1:dqv 1 ![pi/2,va,vb]=![0,0,0]:=by ext j;fin_cases j<;>simp[dqv,hjx]
        simp[P0,S0,h1,qiw]⟩)
    (fun θ vb=>by
      have hsh:(![θ,2*pi,vb]:Fin 3->ℝ)=![θ,0,vb]+(2*pi)•Pi.single 1 1:=by ext i;fin_cases i<;>simp
      have hhX:∀ i,q (![θ,0,vb]+(2*pi)•Pi.single 1 1) i=q ![θ,0,vb] i:=fun i =>
        gF (hgg _) i
      have heD:∀ k i,pd k (fun y=>q y i) (![θ,0,vb]+(2*pi)•Pi.single 1 1) = pd k (fun y=>q y i) ![θ,0,vb]:=fun k i =>
        qfO k 1 (2*pi) (h9 i) (fun y=>gF (hgg y) i) _
      rw[hsh];simp only[P1,S1,qv,dqv,hhX,heD])
    (fun θ va=>by
      have hsh:(![θ,va,2*pi]:Fin 3->ℝ)=![θ,va,0]+(2*pi)•Pi.single 2 1:=by ext i;fin_cases i<;>simp
      have hhX:∀ i,q (![θ,va,0]+(2*pi)•Pi.single 2 1) i=q ![θ,va,0] i:=fun i =>
        gF (hgZ _) i
      have heD:∀ k i,pd k (fun y=>q y i) (![θ,va,0]+(2*pi)•Pi.single 2 1) = pd k (fun y=>q y i) ![θ,va,0]:=fun k i =>
        qfO k 2 (2*pi) (h9 i) (fun y=>gF (hgZ y) i) _
      rw[hsh];simp only[P2,S2,qv,dqv,hhX,heD])
  have hgo:SmoothMat (fun y=>qgQ (q y)):=qb5 h9
  have hdK:Continuous (fun y=>qhv (fun z=>qgQ (q z)) y):=
    (((hgo.mcL 0).mul (hgo.mcL 1)).sub ((hgo.mcL 1).mul (hgo.mcL 0))).mul (hgo.mcL 2)
      |>.trace.continuous
  have hβ_cont:Continuous (fun y=>qh9 δ (q y 0)*qhv (fun z=>qgQ (q z)) y):=
    ((qcI hδ).comp (h9 0).continuous).mul hdK
  have hlk:qip (fun x=>embed4to8 (qgQ (q x))) = ∫ x in qiL,qhv (fun y=>qgQ (q y)) x:=by
    have hE:(fun x=>qhv (fun y=>embed4to8 (qgQ (q y))) x) = fun x=>qhv (fun y=>qgQ (q y)) x:=by ext x;exact qcB x
    simp only[qip,hE];exact qa hdK
  have huT : ∫ x in qiL,(1-qh9 δ (q x 0))*qhv (fun y=>qgQ (q y)) x=0:=by
    have hjH:Continuous (fun x=>(1-qh9 δ (q x 0))*qhv (fun y=>qgQ (q y)) x):=
      (cK.sub ((qcI hδ).comp (h9 0).continuous)).mul hdK
    rw[<- qa hjH];simp_rw [<- hhO];exact hdq
  rw[hlk]
  have hjP:IntegrableOn (fun x=>qhv (fun y=>qgQ (q y)) x) qiL volume:=
    (hdK.continuousOn.integrableOn_compact qc6).mono_set qcb
  have hint_β : IntegrableOn (fun x=>qh9 δ (q x 0)*qhv (fun y=>qgQ (q y)) x) qiL volume:=
    (hβ_cont.continuousOn.integrableOn_compact qc6).mono_set qcb
  have hbd:(∫ x in qiL,(1-qh9 δ (q x 0))*qhv (fun y=>qgQ (q y)) x) = (∫ x in qiL,qhv (fun y=>qgQ (q y)) x) - (∫ x in qiL,qh9 δ (q x 0)*qhv (fun y=>qgQ (q y)) x):=by
    have hE:(fun x=>(1-qh9 δ (q x 0))*qhv (fun y=>qgQ (q y)) x) = fun x=>qhv (fun y=>qgQ (q y)) x - qh9 δ (q x 0)*qhv (fun y=>qgQ (q y)) x:=by ext x;ring
    rw[hE,integral_sub hjP hint_β]
  linarith
def qiy (v:Fin 3->ℝ):Mat 3:=
 !![0,-v 2,v 1;v 2,0,-v 0;-v 1,v 0,0]
noncomputable def qhh (R:Mat 3):Fin 3->ℝ:=
 ![(R 2 1-R 1 2)/2,(R 0 2-R 2 0)/2,(R 1 0-R 0 1)/2]
lemma qW (R:Mat 3):2•qiy (qhh R)=R-Rᵀ:=by
 ext i j;fin_cases i<;>fin_cases j <;>
  simp[qiy,qhh,mT]<;>ring
lemma qeN {A:Mat 3} (hA:Aᵀ=-A) :
 A=qiy ![A 2 1,A 0 2,A 1 0]:=by
 have h00:A 0 0=0:=by have:=gF (gF hA 0) 0;simp at this;linarith
 have h11:A 1 1=0:=by have:=gF (gF hA 1) 1;simp at this;linarith
 have h22:A 2 2=0:=by have:=gF (gF hA 2) 2;simp at this;linarith
 have h01:A 0 1=-A 1 0:=by have:=gF (gF hA 1) 0;simp at this;linarith
 have h12:A 1 2=-A 2 1:=by have:=gF (gF hA 2) 1;simp at this;linarith
 have h20:A 2 0=-A 0 2:=by have:=gF (gF hA 0) 2;simp at this;linarith
 ext i j;fin_cases i<;>fin_cases j <;>
  simp[qiy,h00,h11,h22,h01,h12,h20]
lemma qch (A:Mat 3) :
 A*A-A.trace•A+A.adjugate.trace•(1:Mat 3)=A.adjugate:=by
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[mA,Matrix.trace,Matrix.diag,Matrix.adjugate_fin_three,f3]<;>ring
lemma qu {R:Mat 3} (hO:Rᵀ*R=1) (hD:R.det=1) :
    R.adjugate=Rᵀ:=by
  have h1:R*R.adjugate=1:=by rw[Matrix.mul_adjugate,hD,one_smul]
  calc R.adjugate=(Rᵀ*R)*R.adjugate:=by rw[hO,m1L]
    _=Rᵀ*(R*R.adjugate):=mC _ _ _
    _=Rᵀ:=by rw[h1,m1R]
lemma qeO {R:Mat 3} (hO:Rᵀ*R=1) (hD:R.det=1) :
 4•(qiy (qhh R)*qiy (qhh R)) = (R.trace+1)•(R+Rᵀ-2•(1:Mat 3)):=by
 have hsI:=qu hO hD;have hq:=qch R;rw[hsI,mTT] at hq
 have hqT:Rᵀ*Rᵀ-R.trace•Rᵀ+R.trace•(1:Mat 3)=R:=by
  have:=gA Matrix.transpose hq
  simpa[mX,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_smul,Matrix.transpose_one] using this
 have h2K:=qW R;have h4K:4•(qiy (qhh R)*qiy (qhh R))=(R-Rᵀ)*(R-Rᵀ):=by rw[<- h2K,mSM,mMS,smul_smul];norm_num
 have hwd:R*Rᵀ=1:=qb3 hO;rw[h4K]
 have hbN:(R-Rᵀ)*(R-Rᵀ)=R*R+Rᵀ*Rᵀ-2•(1:Mat 3):=by
  rw[sub_mul,mul_sub,mul_sub,hwd,hO,two_smul];abel
 rw[hbN]
 have hbv:R*R+Rᵀ*Rᵀ=(R.trace+1)•(R+Rᵀ)-(2*R.trace)•(1:Mat 3):=by
  ext i j;have h1:=gF (gF hq i) j;have h2:=gF (gF hqT i) j;simp only[mD,mS,mM,smul_eq_mul] at h1 h2 ⊢;linarith
 rw[hbv];ext i j;simp only[mD,mS,mM,smul_eq_mul];ring
lemma qdc {R:Mat 3} (hO:Rᵀ*R=1) (hD:R.det=1) :
 4*(∑ i:Fin 3,(qhh R i)^2)=(R.trace+1)*(3-R.trace):=by
 have h:=gA Matrix.trace (qeO hO hD)
 have hL:(4•(qiy (qhh R)*qiy (qhh R))).trace = -8 * ∑ i:Fin 3,(qhh R i)^2:=by
  rw[mTM,nsmul_eq_mul,Nat.cast_ofNat];simp[Matrix.trace,Matrix.diag,mA,qiy,f3];ring
 have hR:((R.trace+1)•(R+Rᵀ-2•(1:Mat 3))).trace = (R.trace+1)*(2*R.trace-6):=by
  simp only[mTM,mTS,mTA,mTT,mTO,Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul];ring
 rw[hL,hR] at h;linarith
lemma qcK (w0 w1 w2:Fin 3->ℝ) :
 let L0:=qiy w0;let L1:=qiy w1;let L2:=qiy w2
 L0*qio L1 L2+L1*qio L2 L0+L2*qio L0 L1 =
 (qio L0 L1*L2).trace•(1:Mat 3):=by
 intro L0 L1 L2;ext i j
 fin_cases i<;>fin_cases j <;>
  simp[L0,L1,L2,qiy,qio,Matrix.trace,Matrix.diag,mA,f3]<;>ring
lemma qdF (a b:Fin 3->ℝ) :
 (qiy a*qiy b).trace=-2*(a 0*b 0+a 1*b 1+a 2*b 2):=by
 simp[qiy,Matrix.trace,Matrix.diag,mA,f3];ring
lemma qfY (a b:Fin 3->ℝ) :
 qio (qiy a) (qiy b) = qiy ![a 1*b 2-a 2*b 1,a 2*b 0-a 0*b 2,a 0*b 1-a 1*b 0]:=by
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[qiy,qio]<;>ring
lemma qX (v w0 w1 w2:Fin 3->ℝ) :
 let L0:=qiy w0;let L1:=qiy w1;let L2:=qiy w2;let K:=qiy v
 (K*L0).trace*((2•K)*qio L1 L2).trace +
 (K*L1).trace*((2•K)*qio L2 L0).trace +
 (K*L2).trace*((2•K)*qio L0 L1).trace =
 -(4*(v 0^2+v 1^2+v 2^2))*(qio L0 L1*L2).trace:=by
 intro L0 L1 L2 K;simp only[L0,L1,L2,K,mSM,mTM];simp only[nsmul_eq_mul,Nat.cast_ofNat,qfY,qdF,cZ,cO,cW,cH,cL];ring
lemma qbM {R:(Fin 3->ℝ)->Mat 3}
    (hbg:SmoothMat R)
    (hc6:∀ x,(R x)ᵀ*R x=1) (hue:∀ x,(R x).det=1)
    (hgg:∀ x,R (x+(2*pi)•Pi.single 1 1)=R x)
    (hgZ:∀ x,R (x+(2*pi)•Pi.single 2 1)=R x)
    (hkN:∀ va vb,pdMat 2 R ![0,va,vb]=0)
    (hjx:∀ va vb,pdMat 1 R ![pi/2,va,vb]=0)
    {δ : ℝ} (hδ : 0 < δ) :
    qip (fun x=>qgR (R x)) = ∫ x in qiL,qhz δ (R x).trace*qhv R x:=by
  let S:Fin 3->(Fin 3->ℝ)->ℝ:=fun k x =>
    match k with
    | ⟨0,_⟩=>((R x-(R x)ᵀ)*qio (mcL R 1 x) (mcL R 2 x)).trace
    | ⟨1,_⟩=>((R x-(R x)ᵀ)*qio (mcL R 2 x) (mcL R 0 x)).trace
    | ⟨2,_⟩=>((R x-(R x)ᵀ)*qio (mcL R 0 x) (mcL R 1 x)).trace
  have hdQ:∀ k:Fin 3,ContDiff ℝ ∞ (S k):=fun k=>by
    have hRR:SmoothMat (fun x=>R x-(R x)ᵀ):=hbg.sub hbg.transpose
    have hcm:∀ a b:Fin 3,SmoothMat (fun x=>qio (mcL R a x) (mcL R b x)):=fun a b =>
      ((hbg.mcL a).mul (hbg.mcL b)).sub ((hbg.mcL b).mul (hbg.mcL a))
    fin_cases k
    {exact (hRR.mul (hcm 1 2)).trace}
    {exact (hRR.mul (hcm 2 0)).trace}
    {exact (hRR.mul (hcm 0 1)).trace}
  have hcH:ContDiff ℝ ∞ (fun x=>(R x).trace):=hbg.trace
  have hkx:∀ x,pd 0 (S 0) x+pd 1 (S 1) x+pd 2 (S 2) x = 2*(R x).trace*qhv R x:=by
    intro x
    have hmH:∀ a b:Fin 3,SmoothMat (fun y=>qio (mcL R a y) (mcL R b y)):=fun a b =>
      ((hbg.mcL a).mul (hbg.mcL b)).sub ((hbg.mcL b).mul (hbg.mcL a))
    have hlM:SmoothMat (fun y=>R y-(R y)ᵀ):=hbg.sub hbg.transpose
    have hiR:∀ (a b c:Fin 3),pd a (fun y=>((R y-(R y)ᵀ)*qio (mcL R b y) (mcL R c y)).trace) x = ((pdMat a R x-(pdMat a R x)ᵀ)*qio (mcL R b x) (mcL R c x)).trace + ((R x-(R x)ᵀ)*(qio (pdMat a (mcL R b) x) (mcL R c x) + qio (mcL R b x) (pdMat a (mcL R c) x))).trace:=by
      intro a b c;rw[qhd a (hlM.mul (hmH b c)) x,qgM a hlM (hmH b c) x,qgL a hbg hbg.transpose x,qdu,mTA];congr 2
      have h1:pdMat a (fun y=>qio (mcL R b y) (mcL R c y)) x = qio (pdMat a (mcL R b) x) (mcL R c x)+qio (mcL R b x) (pdMat a (mcL R c) x):=by
        simp only[qio];rw[qgL a ((hbg.mcL b).mul (hbg.mcL c)) ((hbg.mcL c).mul (hbg.mcL b)) x,qgM a (hbg.mcL b) (hbg.mcL c) x,qgM a (hbg.mcL c) (hbg.mcL b) x];ext i j;simp;ring
      rw[h1]
    have hwC:(qio (pdMat 0 (mcL R 1) x) (mcL R 2 x)+qio (mcL R 1 x) (pdMat 0 (mcL R 2) x)) + (qio (pdMat 1 (mcL R 2) x) (mcL R 0 x)+qio (mcL R 2 x) (pdMat 1 (mcL R 0) x)) + (qio (pdMat 2 (mcL R 0) x) (mcL R 1 x)+qio (mcL R 0 x) (pdMat 2 (mcL R 1) x))=0:=by
      have h01:=qeA 0 1 hbg hc6 x;have h12:=qeA 1 2 hbg hc6 x;have h20:=qeA 2 0 hbg hc6 x;have hJ:=qfg (mcL R 0 x) (mcL R 1 x) (mcL R 2 x);have hre:(qio (pdMat 0 (mcL R 1) x) (mcL R 2 x)+qio (mcL R 1 x) (pdMat 0 (mcL R 2) x)) + (qio (pdMat 1 (mcL R 2) x) (mcL R 0 x)+qio (mcL R 2 x) (pdMat 1 (mcL R 0) x)) + (qio (pdMat 2 (mcL R 0) x) (mcL R 1 x)+qio (mcL R 0 x) (pdMat 2 (mcL R 1) x)) = qio (pdMat 0 (mcL R 1) x-pdMat 1 (mcL R 0) x) (mcL R 2 x) + qio (pdMat 1 (mcL R 2) x-pdMat 2 (mcL R 1) x) (mcL R 0 x) + qio (pdMat 2 (mcL R 0) x-pdMat 0 (mcL R 2) x) (mcL R 1 x):=by simp only[qio,sub_mul,mul_sub];ext i j;simp;ring
      rw[hre,h01,h12,h20]
      have hbO:∀ A B:Mat 3,qio (-A) B=-qio A B:=fun A B=>by
        simp only[qio,neg_mul,mul_neg];ext i j;simp;ring
      rw[hbO,hbO,hbO];ext i j
      have:=gF (gF hJ i) j
      simp only[mD,Matrix.neg_apply,Matrix.zero_apply] at this ⊢;linarith
    have hrU:pd 0 (S 0) x+pd 1 (S 1) x+pd 2 (S 2) x = ((pdMat 0 R x-(pdMat 0 R x)ᵀ)*qio (mcL R 1 x) (mcL R 2 x)).trace + ((pdMat 1 R x-(pdMat 1 R x)ᵀ)*qio (mcL R 2 x) (mcL R 0 x)).trace + ((pdMat 2 R x-(pdMat 2 R x)ᵀ)*qio (mcL R 0 x) (mcL R 1 x)).trace:=by
      have h0:=hiR 0 1 2;have h1:=hiR 1 2 0;have h2:=hiR 2 0 1;change pd 0 (fun y=>((R y-(R y)ᵀ)*qio (mcL R 1 y) (mcL R 2 y)).trace) x + pd 1 (fun y=>((R y-(R y)ᵀ)*qio (mcL R 2 y) (mcL R 0 y)).trace) x + pd 2 (fun y=>((R y-(R y)ᵀ)*qio (mcL R 0 y) (mcL R 1 y)).trace) x=_;rw[h0,h1,h2];have hx7:((R x-(R x)ᵀ)*(qio (pdMat 0 (mcL R 1) x) (mcL R 2 x) + qio (mcL R 1 x) (pdMat 0 (mcL R 2) x))).trace + ((R x-(R x)ᵀ)*(qio (pdMat 1 (mcL R 2) x) (mcL R 0 x) + qio (mcL R 2 x) (pdMat 1 (mcL R 0) x))).trace + ((R x-(R x)ᵀ)*(qio (pdMat 2 (mcL R 0) x) (mcL R 1 x) + qio (mcL R 0 x) (pdMat 2 (mcL R 1) x))).trace=0:=by rw[<- mTA,<- mTA,<- mul_add,<- mul_add,hwC,mul_zero,Matrix.trace_zero]
      linarith
    rw[hrU]
    have hdR:∀ k:Fin 3,pdMat k R x=R x*mcL R k x:=fun k=>by
      simp only[mcL,<- mC,qb3 (hc6 x),m1L]
    have hll:∀ a b c:Fin 3,((pdMat a R x-(pdMat a R x)ᵀ)*qio (mcL R b x) (mcL R c x)).trace = 2*(R x*(mcL R a x*qio (mcL R b x) (mcL R c x))).trace:=by
      intro a b c;have hm5:(mcL R a x)ᵀ=-mcL R a x:=qhe a hbg hc6 x
      have huQ:(qio (mcL R b x) (mcL R c x))ᵀ=-qio (mcL R b x) (mcL R c x):=by
        have hsb:=qhe b hbg hc6 x;have hsc:=qhe c hbg hc6 x;simp only[qio,Matrix.transpose_sub,mX,hsb,hsc,neg_mul,mul_neg,neg_neg];ext i j;simp
      rw[hdR a,mX,hm5,neg_mul,sub_neg_eq_add,add_mul,mTA]
      have h2:(mcL R a x*(R x)ᵀ*qio (mcL R b x) (mcL R c x)).trace = (R x*(mcL R a x*qio (mcL R b x) (mcL R c x))).trace:=by
        rw[<- mTT,mX,mX,m2T,hm5,huQ];simp only[mul_neg,neg_mul,neg_neg];rw[Matrix.trace_mul_comm,mC]
      rw[h2,mC];ring
    rw[hll 0 1 2,hll 1 2 0,hll 2 0 1];have hn5:(R x*(mcL R 0 x*qio (mcL R 1 x) (mcL R 2 x))).trace + (R x*(mcL R 1 x*qio (mcL R 2 x) (mcL R 0 x))).trace + (R x*(mcL R 2 x*qio (mcL R 0 x) (mcL R 1 x))).trace = (R x*(mcL R 0 x*qio (mcL R 1 x) (mcL R 2 x) + mcL R 1 x*qio (mcL R 2 x) (mcL R 0 x) + mcL R 2 x*qio (mcL R 0 x) (mcL R 1 x))).trace:=by rw[<- mTA,<- mTA,<- mul_add,<- mul_add]
    have hfe:∀ k:Fin 3,mcL R k x=qiy ![mcL R k x 2 1,mcL R k x 0 2,mcL R k x 1 0]:=fun k =>
      qeN (qhe k hbg hc6 x)
    have hln:=qcK
      ![mcL R 0 x 2 1,mcL R 0 x 0 2,mcL R 0 x 1 0]
      ![mcL R 1 x 2 1,mcL R 1 x 0 2,mcL R 1 x 1 0]
      ![mcL R 2 x 2 1,mcL R 2 x 0 2,mcL R 2 x 1 0]
    dsimp only at hln;rw[<- hfe 0,<- hfe 1,<- hfe 2] at hln;rw[hln,mMS,m1R,mTM,smul_eq_mul] at hn5;simp only[qhv] at hn5 ⊢;linarith
  have huE:∀ x,pd 0 (fun y=>(R y).trace) x*S 0 x + pd 1 (fun y=>(R y).trace) x*S 1 x+pd 2 (fun y=>(R y).trace) x*S 2 x = -((R x).trace+1)*(3-(R x).trace)*qhv R x:=by
    intro x
    have hjW:∀ k:Fin 3,pd k (fun y=>(R y).trace) x = (qiy (qhh (R x))*mcL R k x).trace:=by
      intro k;have hdR:pdMat k R x=R x*mcL R k x:=by simp only[mcL,<- mC,qb3 (hc6 x),m1L]
      rw[qhd k hbg x,hdR];have hsk:=qhe k hbg hc6 x;have hT:((R x)ᵀ*mcL R k x).trace=-(R x*mcL R k x).trace:=by rw[<- mTT,mX,m2T,hsk,neg_mul,Matrix.trace_neg,Matrix.trace_mul_comm]
      have h2K:(2•qiy (qhh (R x))*mcL R k x).trace=2*(R x*mcL R k x).trace:=by rw[qW,sub_mul,mTS,hT];ring
      rw[mSM,mTM,nsmul_eq_mul,Nat.cast_ofNat] at h2K;linarith
    have hfe:∀ k:Fin 3,mcL R k x=qiy ![mcL R k x 2 1,mcL R k x 0 2,mcL R k x 1 0]:=fun k =>
      qeN (qhe k hbg hc6 x)
    have h2K:=qW (R x)
    have hea:=qX (qhh (R x))
      ![mcL R 0 x 2 1,mcL R 0 x 0 2,mcL R 0 x 1 0]
      ![mcL R 1 x 2 1,mcL R 1 x 0 2,mcL R 1 x 1 0]
      ![mcL R 2 x 2 1,mcL R 2 x 0 2,mcL R 2 x 1 0]
    dsimp only at hea;rw[<- hfe 0,<- hfe 1,<- hfe 2] at hea;have hkn:=qdc (hc6 x) (hue x);simp only[f3] at hkn;rw[hjW 0,hjW 1,hjW 2];change (qiy (qhh (R x))*mcL R 0 x).trace*((R x-(R x)ᵀ)*qio (mcL R 1 x) (mcL R 2 x)).trace + (qiy (qhh (R x))*mcL R 1 x).trace*((R x-(R x)ᵀ)*qio (mcL R 2 x) (mcL R 0 x)).trace + (qiy (qhh (R x))*mcL R 2 x).trace*((R x-(R x)ᵀ)*qio (mcL R 0 x) (mcL R 1 x)).trace=_;rw[<- h2K,hea,hkn];simp only[qhv];ring
  let P0:(Fin 3->ℝ)->ℝ:=fun x=>qib δ (R x).trace*S 0 x;let P1:(Fin 3->ℝ)->ℝ:=fun x=>qib δ (R x).trace*S 1 x;let P2:(Fin 3->ℝ)->ℝ:=fun x=>qib δ (R x).trace*S 2 x
  let D0:(Fin 3->ℝ)->ℝ:=fun x =>
    qhy δ (R x).trace*pd 0 (fun y=>(R y).trace) x*S 0 x+qib δ (R x).trace*pd 0 (S 0) x
  let D1:(Fin 3->ℝ)->ℝ:=fun x =>
    qhy δ (R x).trace*pd 1 (fun y=>(R y).trace) x*S 1 x+qib δ (R x).trace*pd 1 (S 1) x
  let D2:(Fin 3->ℝ)->ℝ:=fun x =>
    qhy δ (R x).trace*pd 2 (fun y=>(R y).trace) x*S 2 x+qib δ (R x).trace*pd 2 (S 2) x
  have hhO:∀ x,D0 x+D1 x+D2 x=(1-qhz δ (R x).trace)*qhv R x:=by
    intro x;simp only[D0,D1,D2,qhz]
    calc (qhy δ (R x).trace*pd 0 (fun y=>(R y).trace) x*S 0 x+qib δ (R x).trace*pd 0 (S 0) x) +
          (qhy δ (R x).trace*pd 1 (fun y=>(R y).trace) x*S 1 x+qib δ (R x).trace*pd 1 (S 1) x) +
          (qhy δ (R x).trace*pd 2 (fun y=>(R y).trace) x*S 2 x+qib δ (R x).trace*pd 2 (S 2) x)
        = qhy δ (R x).trace*(pd 0 (fun y=>(R y).trace) x*S 0 x + pd 1 (fun y=>(R y).trace) x*S 1 x+pd 2 (fun y=>(R y).trace) x*S 2 x) + qib δ (R x).trace*(pd 0 (S 0) x+pd 1 (S 1) x+pd 2 (S 2) x):=by ring
      _=qhy δ (R x).trace*(-((R x).trace+1)*(3-(R x).trace)*qhv R x) + qib δ (R x).trace*(2*(R x).trace*qhv R x):=by rw[huE x,hkx x]
      _=(1-(1-(2*(R x).trace*qib δ (R x).trace - ((R x).trace+1)*(3-(R x).trace)*qhy δ (R x).trace)))*qhv R x:=by ring
  have hiU:Continuous (qib δ):=
    continuous_iff_continuousAt.mpr fun τ=>(qcJ hδ τ).continuousAt
  have hew:Continuous D0/\Continuous D1/\Continuous D2:=by
    refine ⟨?_,?_,?_⟩
    {exact ((((qcf hδ).comp hcH.continuous).mul (qfN 0 hcH).continuous).mul
       (hdQ 0).continuous).add ((hiU.comp hcH.continuous).mul (qfN 0 (hdQ 0)).continuous)}
    {exact ((((qcf hδ).comp hcH.continuous).mul (qfN 1 hcH).continuous).mul
       (hdQ 1).continuous).add ((hiU.comp hcH.continuous).mul (qfN 1 (hdQ 1)).continuous)}
    {exact ((((qcf hδ).comp hcH.continuous).mul (qfN 2 hcH).continuous).mul
       (hdQ 2).continuous).add ((hiU.comp hcH.continuous).mul (qfN 2 (hdQ 2)).continuous)}
  have heW:(∀ θ va vb,HasDerivAt (fun t=>P0 ![t,va,vb]) (D0 ![θ,va,vb]) θ) ∧ (∀ θ va vb,HasDerivAt (fun t=>P1 ![θ,t,vb]) (D1 ![θ,va,vb]) va) ∧ (∀ θ va vb,HasDerivAt (fun t=>P2 ![θ,va,t]) (D2 ![θ,va,vb]) vb):=by
    refine ⟨fun θ va vb=>?_,fun θ va vb=>?_,fun θ va vb=>?_⟩
    {have htr:=qcz (0:Fin 3) hcH ![0,va,vb] θ
     have hS:=qcz (0:Fin 3) (hdQ 0) ![0,va,vb] θ
     have hE:∀ t:ℝ,Function.update (![0,va,vb]:Fin 3->ℝ) 0 t=![t,va,vb]:=fun t=>by
       ext i;fin_cases i<;>simp
     simp_rw [hE] at htr hS
     exact (((qcJ hδ (R ![θ,va,vb]).trace).comp θ htr).mul hS).congr_deriv
       (by dsimp only[D0,Function.comp_apply])}
    {have htr:=qcz (1:Fin 3) hcH ![θ,0,vb] va
     have hS:=qcz (1:Fin 3) (hdQ 1) ![θ,0,vb] va
     have hE:∀ t:ℝ,Function.update (![θ,0,vb]:Fin 3->ℝ) 1 t=![θ,t,vb]:=fun t=>by
       ext i;fin_cases i<;>simp
     simp_rw [hE] at htr hS
     exact (((qcJ hδ (R ![θ,va,vb]).trace).comp va htr).mul hS).congr_deriv
       (by dsimp only[D1,Function.comp_apply])}
    {have htr:=qcz (2:Fin 3) hcH ![θ,va,0] vb
     have hS:=qcz (2:Fin 3) (hdQ 2) ![θ,va,0] vb
     have hE:∀ t:ℝ,Function.update (![θ,va,0]:Fin 3->ℝ) 2 t=![θ,va,t]:=fun t=>by
       ext i;fin_cases i<;>simp
     simp_rw [hE] at htr hS
     exact (((qcJ hδ (R ![θ,va,vb]).trace).comp vb htr).mul hS).congr_deriv
       (by dsimp only[D2,Function.comp_apply])}
  have hdq:=qp hew.1 hew.2.1 hew.2.2
    heW.1 heW.2.1 heW.2.2
    (fun va vb=>⟨by simp[P0,S,mcL,hkN,qio],by simp[P0,S,mcL,hjx,qio]⟩)
    (fun θ vb=>by
      have hsh:(![θ,2*pi,vb]:Fin 3->ℝ)=![θ,0,vb]+(2*pi)•Pi.single 1 1:=by ext i;fin_cases i<;>simp
      have heD:∀ k,pdMat k R (![θ,0,vb]+(2*pi)•Pi.single 1 1)=pdMat k R ![θ,0,vb]:=fun k =>
        qdW k 1 (2*pi) hbg hgg _
      rw[hsh];simp only[P1,S,mcL,hgg,heD])
    (fun θ va=>by
      have hsh:(![θ,va,2*pi]:Fin 3->ℝ)=![θ,va,0]+(2*pi)•Pi.single 2 1:=by ext i;fin_cases i<;>simp
      have heD:∀ k,pdMat k R (![θ,va,0]+(2*pi)•Pi.single 2 1)=pdMat k R ![θ,va,0]:=fun k =>
        qdW k 2 (2*pi) hbg hgZ _
      rw[hsh];simp only[P2,S,mcL,hgZ,heD])
  have hdK:Continuous (qhv R):=
    ((((hbg.mcL 0).mul (hbg.mcL 1)).sub ((hbg.mcL 1).mul (hbg.mcL 0))).mul (hbg.mcL 2)).trace.continuous
  have hβ_cont:Continuous (fun y=>qhz δ (R y).trace*qhv R y):=
    ((qcg hδ).comp hcH.continuous).mul hdK
  have hlk:qip (fun x=>qgR (R x)) = ∫ x in qiL,qhv R x:=by
    have hE:(fun x=>qhv (fun y=>qgR (R y)) x)=qhv R:=by ext x;exact qcC x
    simp only[qip,hE];exact qa hdK
  have huT : ∫ x in qiL,(1-qhz δ (R x).trace)*qhv R x=0:=by
    have hjH:Continuous (fun x=>(1-qhz δ (R x).trace)*qhv R x):=
      (cK.sub ((qcg hδ).comp hcH.continuous)).mul hdK
    rw[<- qa hjH];simp_rw [<- hhO];exact hdq
  rw[hlk]
  have hjP:IntegrableOn (qhv R) qiL volume:=
    (hdK.continuousOn.integrableOn_compact qc6).mono_set qcb
  have hint_β : IntegrableOn (fun x=>qhz δ (R x).trace*qhv R x) qiL volume:=
    (hβ_cont.continuousOn.integrableOn_compact qc6).mono_set qcb
  have hbd:(∫ x in qiL,(1-qhz δ (R x).trace)*qhv R x) = (∫ x in qiL,qhv R x)-(∫ x in qiL,qhz δ (R x).trace*qhv R x):=by
    have hE:(fun x=>(1-qhz δ (R x).trace)*qhv R x) = fun x=>qhv R x-qhz δ (R x).trace*qhv R x:=by ext x;ring
    rw[hE,integral_sub hjP hint_β]
  linarith
def B3 (r:ℝ):Set (Fin 3->ℝ):={ v | ∑ i:Fin 3,(v i)^2 < r^2 }
lemma qgZ (r:ℝ):IsOpen (B3 r):=
 isOpen_lt (continuous_finsetSum _ fun i _=>(cP i).pow 2) cK
lemma qfZ {r:ℝ} (hr:0 < r):(0:Fin 3->ℝ)∈B3 r:=by simp[B3,sq_pos_of_pos hr]
noncomputable def qhA (L:(Fin 3->ℝ) →L[ℝ] (Fin 3->ℝ)):ℤ:=
 if 0 < L.det then 1 else -1
lemma qci (L:(Fin 3->ℝ) →L[ℝ] (Fin 3->ℝ)) (h:L.det≠0) :
 ∃ e:(Fin 3->ℝ) ≃L[ℝ] (Fin 3->ℝ),(e:(Fin 3->ℝ) →L[ℝ] (Fin 3->ℝ))=L:=by
 have hlr:IsUnit L.toLinearMap:=
  (LinearMap.isUnit_iff_isUnit_det L.toLinearMap).mpr (isUnit_iff_ne_zero.mpr h)
 rcases hlr with ⟨u,hu⟩
 let leq:(Fin 3->ℝ) ≃ₗ[ℝ] (Fin 3->ℝ):=
  {toLinearMap:=L.toLinearMap
   invFun:=(↑u⁻¹ : Module.End ℝ (Fin 3->ℝ))
   left_inv:=fun v=>by
    rw[<- hu];exact LinearMap.congr_fun (show (↑u⁻¹ : Module.End ℝ (Fin 3->ℝ)) * ↑u=1 from u.inv_mul) v
   right_inv:=fun v=>by
    rw[<- hu];exact LinearMap.congr_fun (show (↑u:Module.End ℝ (Fin 3->ℝ)) * ↑u⁻¹ = 1 from u.mul_inv) v }
 refine ⟨leq.toContinuousLinearEquiv,?_⟩
 ext v;rfl
lemma qbq {m:ℕ}
 {Φ : (Fin 3->ℝ)->Mat m} {F:(Fin 3->ℝ)->Mat m}
 {u:(Fin 3->ℝ)->(Fin 3->ℝ)} {distFn:(Fin 3->ℝ)->ℝ}
 {S:Finset (Fin 3->ℝ)}
 (hΦ_cd:∀ v∈B3 (1/2),∀ r c,ContDiffAt ℝ ∞ (fun w=>Φ w r c) v)
 (hgi:SmoothMat F) (hbX:ContDiff ℝ ∞ u) (hgu:Continuous distFn)
 (hwI:∀ x∈qh7,0<=distFn x)
 (hmi:∀ x∈S,x∈qiL)
 (hmO:∀ x∈qh7,distFn x=0↔x∈S)
 (hkS:∀ x∈S,u x=0/\(fderiv ℝ u x).det≠0)
 (hmh:∀ x,distFn x < 1/4->F x = Φ (u x)/\u x∈B3 (1/2)) :
 ∃ rV>0,rV<=1/2 ∧ ∃ δ₀ > 0,δ₀ < 1/8 ∧ ∀ (w:(Fin 3->ℝ)->ℝ) (ρ : (Fin 3->ℝ)->ℝ),Continuous w->Continuous ρ →
    (∀ x∈qh7,2 * δ₀ <= distFn x->w x=0) →
    (∀ x∈qh7,distFn x < 1/4->w x = ρ (u x)) →
    (∀ v∈B3 (1/2),v∉B3 rV->ρ v=0) →
    (∫ x in qiL,w x*qhv F x) = ((∑ x∈S,qhA (fderiv ℝ u x):ℤ):ℝ) * (∫ v in B3 (1/2),ρ v*qhv Φ v):=by
 have hhT:Continuous (fun x=>fderiv ℝ u x):=
  hbX.continuous_fderiv (by simp)
 have hfz:Continuous (fun x=>(fderiv ℝ u x).det):=by
  have hE:(fun x=>(fderiv ℝ u x).det) = fun x=>(LinearMap.toMatrix' (fderiv ℝ u x).toLinearMap).det:=funext fun x =>
   (LinearMap.det_toMatrix' _).symm
  rw[hE]
  have hbj:∀ i j:Fin 3,Continuous (fun x=>LinearMap.toMatrix' (fderiv ℝ u x).toLinearMap i j):=by
   intro i j;have h1:(fun x=>LinearMap.toMatrix' (fderiv ℝ u x).toLinearMap i j) = fun x=>(fderiv ℝ u x (Pi.single j 1)) i:=funext fun x=>by simp[LinearMap.toMatrix'_apply]
   rw[h1];exact (cP i).comp ((ContinuousLinearMap.apply ℝ (Fin 3->ℝ) (Pi.single j 1)).continuous.comp hhT)
  simp_rw [mD3]
  exact (((((hbj 0 0).mul (hbj 1 1)).mul (hbj 2 2)).sub (((hbj 0 0).mul (hbj 1 2)).mul (hbj 2 1))).sub (((hbj 0 1).mul (hbj 1 0)).mul (hbj 2 2))).add (((hbj 0 1).mul (hbj 1 2)).mul (hbj 2 0)) |>.add
   (((hbj 0 2).mul (hbj 1 0)).mul (hbj 2 1)) |>.sub (((hbj 0 2).mul (hbj 1 1)).mul (hbj 2 0))
 have hrG:∀ x∈S,∃ U:Set (Fin 3->ℝ),IsOpen U/\x∈U/\U⊆qiL/\(∀ y∈U,distFn y < 1/4) ∧ Set.InjOn u U/\IsOpen (u '' U) ∧ (∀ y∈U,(fderiv ℝ u y).det=(qhA (fderiv ℝ u x):ℝ) * |(fderiv ℝ u y).det|) ∧ (∀ z∈S,z≠x->U⊆Metric.ball x (dist x z/2)):=by
  intro x hx;rcases hkS x hx with ⟨hmm,hg7⟩;rcases qci (fderiv ℝ u x) hg7 with ⟨e,he⟩;have hd5:HasStrictFDerivAt u (e:(Fin 3->ℝ) →L[ℝ] (Fin 3->ℝ)) x:=by rw[he];exact (hbX.contDiffAt.hasStrictFDerivAt (by simp))
  let ph:=hd5.toOpenPartialHomeomorph u;have hoO:x∈ph.source:=hd5.mem_toOpenPartialHomeomorph_source;have hie:(ph:(Fin 3->ℝ)->(Fin 3->ℝ))=u:=hd5.toOpenPartialHomeomorph_coe
  let hfn:Set (Fin 3->ℝ):=
   if 0 < (fderiv ℝ u x).det then { y | 0 < (fderiv ℝ u y).det } else { y | (fderiv ℝ u y).det < 0 }
  have ho5:IsOpen hfn:=by
   dsimp only[hfn];split_ifs
   {exact isOpen_lt cK hfz}
   {exact isOpen_lt hfz cK}
  have hvO:x∈hfn:=by
   dsimp only[hfn];split_ifs with hp
   {exact hp}
   {exact lt_of_le_of_ne (not_lt.mp hp) hg7}
  let hfQ:Set (Fin 3->ℝ):=⋂ z∈S.erase x,Metric.ball x (dist x z/2)
  have hwS:IsOpen hfQ:=
   isOpen_biInter_finset fun z _=>Metric.isOpen_ball
  have hpC:x∈hfQ:=by
   simp only[hfQ,Set.mem_iInter];intro z hz;have hne:x≠z:=(Finset.mem_erase.mp hz).1.symm;exact Metric.mem_ball_self (half_pos (dist_pos.mpr hne))
  let U:Set (Fin 3->ℝ):=ph.source∩qiL∩{ y | distFn y < 1/4 }∩hfn∩hfQ
  have hfC:IsOpen U:=
   (((ph.open_source.inter qfW).inter (isOpen_lt hgu cK)).inter ho5).inter hwS
  have ht4:distFn x < 1/4:=by rw[(hmO x (qcb (hmi x hx))).mpr hx];norm_num
  have hfu:x∈U:=⟨⟨⟨⟨hoO,hmi x hx⟩,ht4⟩,hvO⟩,hpC⟩;have hhU:U⊆ph.source:=fun y hy=>hy.1.1.1.1;have hkE:Set.InjOn u U:=by rw[<- hie];exact ph.injOn.mono hhU
  have hjV:IsOpen (u '' U):=by
   have hE:u '' U=ph.target∩ph.symm ⁻¹' U:=by
    ext v;constructor
    {rintro ⟨y,hy,rfl⟩;rw[<- hie];exact ⟨ph.map_source (hhU hy),by simpa[ph.left_inv (hhU hy)] using hy⟩}
    {rintro ⟨hv,hsy⟩
     refine ⟨ph.symm v,hsy,?_⟩
     rw[<- hie];exact ph.right_inv hv}
   rw[hE];exact ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hfC
  refine ⟨U,hfC,hfu,fun y hy=>hy.1.1.1.2,fun y hy=>hy.1.1.2,hkE,hjV,?_,?_⟩
  {intro y hy
   have hfx:=hy.1.2;dsimp only[hfn] at hfx;simp only[qhA];split_ifs at hfx ⊢ with hp
   {simp only[Set.mem_ofPred_eq] at hfx;simp[abs_of_pos hfx]}
   {simp only[Set.mem_ofPred_eq] at hfx
    simp[abs_of_neg hfx]}}
  {intro z hz hzx y hyU
   have:=hyU.2;simp only[hfQ,Set.mem_iInter] at this
   exact this z (Finset.mem_erase.mpr ⟨hzx,hz⟩)}
 choose U hfC hfu hU_Q hU_dist hkE hjV hU_sgn hU_ball using hrG;let U0:(Fin 3->ℝ)->Set (Fin 3->ℝ):=fun x=>if hx:x∈S then U x hx else ∅;have hdY:∀ x (hx:x∈S),U0 x=U x hx:=fun x hx=>dif_pos hx
 have hws:(S:Set (Fin 3->ℝ)).Pairwise (Function.onFun Disjoint U0):=by
  intro x hx z hz hxz;change Disjoint (U0 x) (U0 z);rw[hdY x hx,hdY z hz,Set.disjoint_left];intro y hyx hyz;have h1:y∈Metric.ball x (dist x z/2):=hU_ball x hx z hz hxz.symm hyx;have h2:y∈Metric.ball z (dist z x/2):=hU_ball z hz x hx hxz hyz;rw[Metric.mem_ball] at h1 h2;have hf8:=dist_triangle x y z;rw[dist_comm x y] at hf8;rw[dist_comm z x] at h2;linarith
 let V:Set (Fin 3->ℝ):=(⋂ x∈S,u '' U0 x)∩B3 (1/4)
 have hfy:IsOpen V:=
  (isOpen_biInter_finset fun x hx=>by rw[hdY x hx];exact hjV x hx).inter (qgZ _)
 have hr8:(0:Fin 3->ℝ)∈V:=by
  refine ⟨?_,qfZ (by norm_num)⟩
  simp only[Set.mem_iInter];intro x hx;rw[hdY x hx];exact ⟨x,hfu x hx,(hkS x hx).1⟩
 rcases Metric.isOpen_iff.mp hfy 0 hr8 with ⟨ε,hε_pos,hti⟩;let rV:ℝ:=min (1/4) (ε / 2);have hnO:0 < rV:=lt_min (by norm_num) (half_pos hε_pos);have hoC:rV<=1/4:=min_le_left _ _;have hmb:rV<=1/2:=le_trans hoC (by norm_num)
 have hpR:B3 rV⊆V:=by
  intro v hv;apply hti;rw[Metric.mem_ball,dist_zero_right,pi_norm_lt_iff hε_pos];intro i
  have hZ:(v i)^2 <= ∑ j:Fin 3,(v j)^2:=
   sL (f:=fun j:Fin 3=>(v j)^2) (fun j _=>sq_nonneg _) (mU i)
  have hlt:(v i)^2 < rV^2:=lt_of_le_of_lt hZ hv
  have hjG : |v i| < rV:=by
   have : |v i| ^ 2 < rV^2:=by simpa[sq_abs] using hlt
   nlinarith [abs_nonneg (v i)]
  have hvk:rV < ε:=lt_of_le_of_lt (min_le_right _ _) (by linarith);exact lt_trans hjG hvk
 have hrM:B3 rV⊆B3 (1/2):=fun v hv=>by
  have:rV^2<=(1/2:ℝ)^2:=sq_le_sq' (by linarith) hmb
  exact lt_of_lt_of_le hv this
 let W:(Fin 3->ℝ)->Set (Fin 3->ℝ):=fun x=>U0 x∩u ⁻¹' B3 rV
 have hhj:∀ x∈S,IsOpen (W x):=fun x hx =>
  IsOpen.inter (by rw[hdY x hx];exact hfC x hx) ((qgZ rV).preimage hbX.continuous)
 have hvx:∀ x∈S,x∈W x:=fun x hx =>
  ⟨by rw[hdY x hx];exact hfu x hx,by simp[(hkS x hx).1,qfZ hnO]⟩
 have hiX:∀ x∈S,W x⊆qiL:=fun x hx y hy=>by
  dsimp only[W] at hy;rw[hdY x hx] at hy;exact hU_Q x hx hy.1
 have hvl:(S:Set (Fin 3->ℝ)).Pairwise (Function.onFun Disjoint W):=fun x hx z hz hxz =>
  (hws hx hz hxz).mono Set.inter_subset_left Set.inter_subset_left
 have hvY:∀ x∈S,Set.InjOn u (W x):=fun x hx =>
  Set.InjOn.mono Set.inter_subset_left (by rw[hdY x hx];exact hkE x hx)
 have hsf:∀ x∈S,u '' W x=B3 rV:=by
  intro x hx;ext v;constructor
  {rintro ⟨y,hy,rfl⟩;exact hy.2}
  {intro hv;have hvV:v∈⋂ z∈S,u '' U0 z:=(hpR hv).1;simp only[Set.mem_iInter] at hvV;rcases hvV x hx with ⟨y,hyU,rfl⟩;exact ⟨y,⟨hyU,hv⟩,rfl⟩}
 let heu:Set (Fin 3->ℝ):=⋃ x∈S,W x;have hmY:IsOpen heu:=isOpen_biUnion fun x hx=>hhj x hx;let hgq:Set (Fin 3->ℝ):=qh7 \ heu;have hwt:IsCompact hgq:=qc6.diff hmY
 have hpr:∀ y∈hgq,0 < distFn y:=by
  intro y hy;have hnn:=hwI y hy.1
  refine lt_of_le_of_ne hnn fun h0=>hy.2 ?_
  have hyS:y∈S:=(hmO y hy.1).mp h0.symm;exact Set.mem_biUnion hyS (hvx y hyS)
 have hex_δ₀ : ∃ δ₀ > 0,δ₀ < 1/8/\∀ y∈hgq,2 * δ₀ <= distFn y:=by
  by_cases hne:hgq.Nonempty
  {rcases hwt.exists_isMinOn hne hgu.continuousOn with ⟨ym,hym,hou⟩
   have hyf:=hpr ym hym
   refine ⟨min (1/16) (distFn ym/4),lt_min (by norm_num) (by linarith),lt_of_le_of_lt (min_le_left _ _) (by norm_num),fun y hy=>?_⟩
   have hle:distFn ym<=distFn y:=hou hy;have h1:2*min (1/16) (distFn ym/4)<=distFn ym/2:=by linarith [min_le_right (1/16:ℝ) (distFn ym/4)]
   linarith}
  {rw[Set.not_nonempty_iff_eq_empty] at hne;exact ⟨1/16,by norm_num,by norm_num,fun y hy=>by rw[hne] at hy;exact absurd hy (Set.notMem_empty _)⟩}
 rcases hex_δ₀ with ⟨δ₀,hδ₀_pos,hδ₀_lt,hδ₀_Kout⟩
 refine ⟨rV,hnO,hmb,δ₀,hδ₀_pos,hδ₀_lt,?_⟩
 intro w ρ hw_cont hρ_cont hw_zero hw_loc hρ_zero
 have hvv:Continuous (qhv F):=
  ((((hgi.mcL 0).mul (hgi.mcL 1)).sub ((hgi.mcL 1).mul (hgi.mcL 0))).mul (hgi.mcL 2)).trace.continuous
 have hir:IntegrableOn (fun x=>w x*qhv F x) qiL volume:=
  ((hw_cont.mul hvv).continuousOn.integrableOn_compact qc6).mono_set qcb
 have hnL:heu⊆qiL:=by intro y hy;rcases Set.mem_iUnion₂.mp hy with ⟨x,hx,hyW⟩;exact hiX x hx hyW
 have hsF : ∫ x in qiL,w x*qhv F x = ∫ x in heu,w x*qhv F x:=by
  have hdT:qiL=heu∪(qiL \ heu):=(Set.union_sdiff_cancel hnL).symm
  have hjX : ∫ x in qiL \ heu,w x*qhv F x=0:=by
   refine setIntegral_eq_zero_of_forall_eq_zero fun y hy=>?_
   have hyK:y∈hgq:=⟨qcb hy.1,hy.2⟩;simp[hw_zero y hyK.1 (hδ₀_Kout y hyK)]
  rw[hdT,MeasureTheory.setIntegral_union disjoint_sdiff_self_right (qfW.measurableSet.diff hmY.measurableSet) (hir.mono_set hnL) (hir.mono_set Set.sdiff_subset),hjX,add_zero]
 have hua : ∫ y in heu,w y*qhv F y = ∑ x∈S,∫ y in W x,w y*qhv F y:=
  MeasureTheory.integral_biUnion_finset S (fun x hx=>(hhj x hx).measurableSet) hvl
   (fun x hx=>hir.mono_set (hiX x hx))
 have heF:∀ x∈S,(∫ y in W x,w y*qhv F y) = (qhA (fderiv ℝ u x):ℝ) * ∫ v in B3 rV,ρ v*qhv Φ v:=by
  intro x hx
  have hgj:∀ y∈W x,w y*qhv F y = (qhA (fderiv ℝ u x):ℝ)*(|(fderiv ℝ u y).det|•(ρ (u y)*qhv Φ (u y))):=by
   intro y hy;have hyU:y∈U x hx:=by dsimp only[W] at hy;rw[hdY x hx] at hy;exact hy.1
   have hiq:distFn y < 1/4:=hU_dist x hx y hyU;have hto:y∈qh7:=qcb (hiX x hx hy);have hwy:w y = ρ (u y):=hw_loc y hto hiq
   have huH:F =ᶠ[𝓝 y] fun z=>Φ (u z):=
    eM ((isOpen_lt hgu cK).mem_nhds hiq)
     fun z hz=>(hmh z hz).1
   have hOm:qhv F y=(fderiv ℝ u y).det*qhv Φ (u y):=by
    rw[qcc huH];exact qdD (hΦ_cd (u y) (hmh y hiq).2) hbX.contDiffAt
   rw[hwy,hOm,smul_eq_mul];nth_rw 1 [hU_sgn x hx y hyU];ring
  rw[setIntegral_congr_fun (hhj x hx).measurableSet hgj,integral_const_mul];congr 1
  have hhk:=MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
   (hhj x hx).measurableSet
   (fun y _=>(hbX.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
   (hvY x hx) (fun v=>ρ v*qhv Φ v)
  rw[hsf x hx] at hhk;exact hhk.symm
 have hxE:ContinuousOn (qhv Φ) (B3 (1/2)):=by
  intro v hv
  have hoR:∀ k:Fin 3,∀ r c,ContDiffAt ℝ ∞ (fun w=>pdMat k Φ w r c) v:=by
   intro k r c
   have hrx:ContDiffAt ℝ ∞ (fun w=>fderiv ℝ (fun z=>Φ z r c) w) v:=
    (hΦ_cd v hv r c).fderiv_right (by simp)
   have hE:(fun w=>pdMat k Φ w r c)=fun w=>fderiv ℝ (fun z=>Φ z r c) w (Pi.single k 1):=rfl;rw[hE];exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single k 1)).contDiff.contDiffAt).comp v hrx
  have hgd:∀ k:Fin 3,∀ r c,ContDiffAt ℝ ∞ (fun w=>mcL Φ k w r c) v:=by
   intro k r c;have hE:(fun w=>mcL Φ k w r c)=fun w=>∑ l:Fin m,Φ w l r*pdMat k Φ w l c:=by ext w;simp[mcL,mA,mT]
   rw[hE];exact cSum fun l _=>(hΦ_cd v hv l r).mul (hoR k l c)
  have hwo:∀ r c,ContDiffAt ℝ ∞ (fun w=>qio (mcL Φ 0 w) (mcL Φ 1 w) r c) v:=by
   intro r c;have hE:(fun w=>qio (mcL Φ 0 w) (mcL Φ 1 w) r c) = fun w=>(∑ l:Fin m,mcL Φ 0 w r l*mcL Φ 1 w l c) - (∑ l:Fin m,mcL Φ 1 w r l*mcL Φ 0 w l c):=by ext w;simp[qio,mA]
   rw[hE]
   exact (cSum fun l _=>(hgd 0 r l).mul (hgd 1 l c)).sub
    (cSum fun l _=>(hgd 1 r l).mul (hgd 0 l c))
  have hw6:ContDiffAt ℝ ∞ (qhv Φ) v:=by
   have hE:qhv Φ = fun w=>∑ r:Fin m,∑ l:Fin m,qio (mcL Φ 0 w) (mcL Φ 1 w) r l*mcL Φ 2 w l r:=by ext w;simp[qhv,Matrix.trace,Matrix.diag,mA]
   rw[hE];exact cSum fun r _=>cSum fun l _=>(hwo r l).mul (hgd 2 l r)
  exact hw6.continuousAt.continuousWithinAt
 have hui:IsCompact { v:Fin 3->ℝ | ∑ i:Fin 3,(v i)^2<=rV^2 }:=by
  have hbd:{ v:Fin 3->ℝ | ∑ i:Fin 3,(v i)^2<=rV^2 } ⊆
   Set.univ.pi fun _:Fin 3=>Icc (-rV) rV:=by
   intro v hv i _
   have hZ:(v i)^2<=rV^2:=
    le_trans (sL (fun j _=>sq_nonneg (v j)) (mU i)) hv
   have hjG : |v i| <= rV:=by
    have : |v i| ^ 2<=rV^2:=by simpa[sq_abs] using hZ
    nlinarith [abs_nonneg (v i)]
   exact abs_le.mp hjG
  have hcl:IsClosed { v:Fin 3->ℝ | ∑ i:Fin 3,(v i)^2<=rV^2 }:=
   isClosed_le (continuous_finsetSum _ fun i _=>(cP i).pow 2) cK
  exact (isCompact_univ_pi fun _=>isCompact_Icc).of_isClosed_subset hcl hbd
 have hvS:{ v:Fin 3->ℝ | ∑ i:Fin 3,(v i)^2<=rV^2 }⊆B3 (1/2):=by
  intro v hv
  have:rV^2 < (1/2:ℝ)^2:=by nlinarith
  exact lt_of_le_of_lt hv this
 have hρOm_int_rV:IntegrableOn (fun v=>ρ v*qhv Φ v) (B3 rV) volume:=by
  have huA:IntegrableOn (fun v=>ρ v*qhv Φ v) { v:Fin 3->ℝ | ∑ i:Fin 3,(v i)^2<=rV^2 } volume:=
   ((hρ_cont.continuousOn.mul hxE).mono hvS).integrableOn_compact hui
  exact huA.mono_set fun v hv=>show ∑ i:Fin 3,(v i)^2<=rV^2 from le_of_lt hv
 have hρOm_int_diff:IntegrableOn (fun v=>ρ v*qhv Φ v) (B3 (1/2) \ B3 rV) volume:=by
  have hsE:Set.EqOn (fun _=>(0:ℝ)) (fun v=>ρ v*qhv Φ v) (B3 (1/2) \ B3 rV):=fun v hv=>by
   simp[hρ_zero v hv.1 hv.2]
  exact (integrableOn_zero).congr_fun hsE ((qgZ _).measurableSet.diff (qgZ _).measurableSet)
 have hoq : ∫ v in B3 rV,ρ v*qhv Φ v = ∫ v in B3 (1/2),ρ v*qhv Φ v:=by
  have hdT:B3 (1/2)=B3 rV∪(B3 (1/2) \ B3 rV):=(Set.union_sdiff_cancel hrM).symm
  have hjX : ∫ v in B3 (1/2) \ B3 rV,ρ v*qhv Φ v=0:=
   setIntegral_eq_zero_of_forall_eq_zero fun v hv=>by simp[hρ_zero v hv.1 hv.2]
  rw[hdT,MeasureTheory.setIntegral_union disjoint_sdiff_self_right ((qgZ _).measurableSet.diff (qgZ _).measurableSet) hρOm_int_rV hρOm_int_diff,hjX,add_zero]
 rw[hsF,hua,sG rfl heF,<- Finset.sum_mul,hoq];push_cast;rfl
lemma qb {u:(Fin 3->ℝ)->(Fin 3->ℝ)}
 (hbX:ContDiff ℝ ∞ u) (planes:Finset (Fin 3 × ℝ)) :
 ∃ vh∈B3 (1/8),∀ x:Fin 3->ℝ,u x=vh →
  (fderiv ℝ u x).det≠0/\∀ p∈planes,x p.1≠p.2:=by
 have hhT:Continuous (fun x=>fderiv ℝ u x):=hbX.continuous_fderiv (by simp)
 have hfz:Continuous (fun x=>(fderiv ℝ u x).det):=by
  have hE:(fun x=>(fderiv ℝ u x).det) = fun x=>(LinearMap.toMatrix' (fderiv ℝ u x).toLinearMap).det:=funext fun x =>
   (LinearMap.det_toMatrix' _).symm
  rw[hE]
  have hbj:∀ i j:Fin 3,Continuous (fun x=>LinearMap.toMatrix' (fderiv ℝ u x).toLinearMap i j):=by
   intro i j;have h1:(fun x=>LinearMap.toMatrix' (fderiv ℝ u x).toLinearMap i j) = fun x=>(fderiv ℝ u x (Pi.single j 1)) i:=funext fun x=>by simp[LinearMap.toMatrix'_apply]
   rw[h1];exact (cP i).comp ((ContinuousLinearMap.apply ℝ (Fin 3->ℝ) (Pi.single j 1)).continuous.comp hhT)
  simp_rw [mD3]
  exact (((((hbj 0 0).mul (hbj 1 1)).mul (hbj 2 2)).sub (((hbj 0 0).mul (hbj 1 2)).mul (hbj 2 1))).sub (((hbj 0 1).mul (hbj 1 0)).mul (hbj 2 2))).add (((hbj 0 1).mul (hbj 1 2)).mul (hbj 2 0)) |>.add
   (((hbj 0 2).mul (hbj 1 0)).mul (hbj 2 1)) |>.sub (((hbj 0 2).mul (hbj 1 1)).mul (hbj 2 0))
 let hfr:Set (Fin 3->ℝ):={ x | (fderiv ℝ u x).det=0 }
 have hmx:MeasurableSet hfr:=(isClosed_eq hfz cK).measurableSet
 have hpY:volume (u '' hfr)=0:=by
  have hle:=MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv volume hmx
   (fun x _=>(hbX.differentiable (by simp) x).hasFDerivAt.hasFDerivWithinAt)
  have hdq : ∫⁻ x in hfr,ENNReal.ofReal |(fderiv ℝ u x).det| = 0:=by
   have hgj : ∫⁻ x in hfr,ENNReal.ofReal |(fderiv ℝ u x).det| = ∫⁻ _ in hfr,(0:ENNReal):=
    MeasureTheory.setLIntegral_congr_fun hmx fun x hx=>by
     have h0:(fderiv ℝ u x).det=0:=hx;simp[h0]
   rw[hgj,MeasureTheory.lintegral_zero]
  rw[hdq] at hle;exact le_antisymm hle bot_le
 let hcA:(Fin 3 × ℝ)->(Fin 3->ℝ)->(Fin 3->ℝ):=fun p y=>u (Function.update y p.1 p.2)
 have hss:∀ p:Fin 3 × ℝ,volume (hcA p '' Set.univ)=0:=by
  intro p
  have hwX:ContDiff ℝ ∞ (fun y:Fin 3->ℝ=>Function.update y p.1 p.2):=by
   rw[dP];intro i
   by_cases hi:i=p.1
   {subst hi;simp[Function.update_self];exact dK}
   {simp[fUN hi];exact (p3 i).contDiff}
  have hnF:ContDiff ℝ ∞ (hcA p):=hbX.comp hwX
  have hdZ:∀ y:Fin 3->ℝ,(fderiv ℝ (hcA p) y).det=0:=by
   intro y;set eP:Fin 3->ℝ:=Pi.single p.1 1;have huN:eP≠0:=by intro h0;have:=gF h0 p.1;simp[eP] at this
   have hhK:(hcA p ∘ fun t:ℝ=>y+t•eP)=fun _=>hcA p y:=by
    ext t j
    have hup:Function.update (y+t•eP) p.1 p.2=Function.update y p.1 p.2:=by
     ext i
     by_cases hi:i=p.1
     {subst hi;simp}
     {simp[fUN hi,eP,pN hi]}
    simp[hcA,hup]
   have hγ : HasDerivAt (fun t:ℝ=>y+t•eP) eP 0:=by simpa using ((hasDerivAt_id (0:ℝ)).smul_const eP).const_add y
   have hf:=(hnF.differentiable (by simp) y).hasFDerivAt;have h0':y+(0:ℝ)•eP=y:=by simp
   rw[<- h0'] at hf;have h1:=hf.comp_hasDerivAt 0 hγ;simp only[zero_smul,add_zero] at h1;rw[hhK] at h1;have hiN:(fderiv ℝ (hcA p) y) eP=0:=h1.unique (hasDerivAt_const 0 (hcA p y))
   by_contra hne
   rcases qci (fderiv ℝ (hcA p) y) hne with ⟨e,he⟩
   have he0:e eP=0:=by
    change e.toContinuousLinearMap eP=0;rw[he];exact hiN
   exact huN (e.injective (by simpa using he0))
  have hle:=MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv volume MeasurableSet.univ
   (fun y _=>(hnF.differentiable (by simp) y).hasFDerivAt.hasFDerivWithinAt)
  simp only[hdZ,abs_zero,ENNReal.ofReal_zero,MeasureTheory.lintegral_zero,nonpos_iff_eq_zero] at hle;exact hle
 let Bad:Set (Fin 3->ℝ):=(u '' hfr)∪⋃ p∈planes,hcA p '' Set.univ
 have htK:volume Bad=0:=by
  refine measure_union_null hpY ?_
  have hbi:∀ s:Finset (Fin 3 × ℝ),volume (⋃ p∈s,hcA p '' Set.univ)=0:=by
   intro s
   induction s using Finset.cons_induction with
   | empty=>simp
   | cons a s ha ih =>
    have hdX:(⋃ p∈Finset.cons a s ha,hcA p '' Set.univ) = hcA a '' Set.univ∪⋃ p∈s,hcA p '' Set.univ:=by ext y;simp
    rw[hdX];exact measure_union_null (hss a) ih
  exact hbi planes
 have hvH:0 < volume (B3 (1/8)):=
  (qgZ (1/8)).measure_pos volume ⟨0,qfZ (by norm_num)⟩
 have hgR:¬ B3 (1/8)⊆Bad:=by
  intro hbd;have hle:volume (B3 (1/8))<=volume Bad:=measure_mono hbd;rw[htK] at hle;exact (ne_of_gt hvH) (le_antisymm hle bot_le)
 rw[Set.not_subset] at hgR;rcases hgR with ⟨vh,hv₀_B,hv₀_not⟩
 refine ⟨vh,hv₀_B,fun x hux=>⟨?_,fun p hp hxp=>?_⟩⟩
 {intro hdZ;apply hv₀_not;exact Or.inl ⟨x,hdZ,hux⟩}
 {apply hv₀_not
  refine Or.inr (Set.mem_biUnion hp ⟨x,Set.mem_univ _,?_⟩)
  have hup:Function.update x p.1 p.2=x:=by
   ext i;by_cases hi:i=p.1
   {subst hi;simp[hxp]}
   {simp[fUN hi]}
  simp[hcA,hup,hux]}
end P.G
open scoped Manifold ContDiff Matrix
open Set hiding pi
open Filter hiding pi
open Topology MeasureTheory
open P.L P.C P.R P.G
namespace P.M
open P
lemma qD {α : Type*} [DecidableEq α] (S:Finset α)
 (T : α->α) (w : α->ℤ)
 (hnx:∀ x∈S,T x∈S)
 (hnU:∀ x∈S,w (T x)=w x)
 (hg3:∀ x∈S,T^[7] x=x)
 (hnI:∀ x∈S,∀ m,0 < m->m < 7->T^[m] x≠x) :
 (7:ℤ) ∣ ∑ x∈S,w x:=by
 induction S using Finset.strongInduction with
 | H S ih =>
  by_cases hne:S.Nonempty
  {rcases hne with ⟨x,hx⟩
   have hmv:∀ m:ℕ,T^[m] x∈S:=by
    intro m;induction m with
    | zero=>simpa using hx
    | succ m hm=>rw[fIS];exact hnx _ hm
   have hoX:∀ m:ℕ,w (T^[m] x)=w x:=by
    intro m;induction m with
    | zero=>rfl
    | succ m hm=>rw[fIS,hnU _ (hmv m),hm]
   have hsL:Set.InjOn (fun m:ℕ=>T^[m] x) (Finset.range 7:Set ℕ):=by
    have hmg:∀ u v:ℕ,u < 7->v < 7->T^[u] x=T^[v] x->u < v->False:=by
     intro u v hu hv huv hlt;have hef:T^[7-u] (T^[u] x)=T^[7-u] (T^[v] x):=gA (T^[7-u]) huv;rw[<- fIA,<- fIA] at hef;have h1:7-u+u=7:=Nat.sub_add_cancel hu.le;have h2:7-u+v=(v-u)+7:=by omega
     rw[h1,h2,fIA,hg3 x hx] at hef;exact hnI x hx (v-u) (by omega) (by omega) hef.symm
    intro a ha b hb hab;simp only[Finset.coe_range,Set.mem_Iio] at ha hb
    by_contra hne_ab
    rcases lt_or_gt_of_ne hne_ab with hlt | hlt
    {exact hmg a b ha hb hab hlt}
    {exact hmg b a hb ha hab.symm hlt}
   let O:Finset α:=(Finset.range 7).image (fun m=>T^[m] x);have hoZ:O⊆S:=by intro y hy;rcases fMI.mp hy with ⟨m,_,rfl⟩;exact hmv m
   have hwq : ∑ y∈O,w y=7*w x:=by
    rw[Finset.sum_image (fun a ha b hb h=>hsL ha hb h)];simp[hoX]
   have hsl:x∈O:=fMI.mpr ⟨0,by simp,rfl⟩
   have hw4:S \ O ⊂ S:=by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset,fun hE=>?_⟩
    have:x∈S \ O:=by rw[hE];exact hx
    exact (Finset.mem_sdiff.mp this).2 hsl
   have hq5:∀ y∈S \ O,T y∈S \ O:=by
    intro y hy;rcases Finset.mem_sdiff.mp hy with ⟨hyS,hyO⟩
    refine Finset.mem_sdiff.mpr ⟨hnx y hyS,fun hTyO=>hyO ?_⟩
    rcases fMI.mp hTyO with ⟨m,hm,hmy⟩;simp only[fMR] at hm
    have hfZ:y=T^[6] (T y):=by
     have:=(hg3 y hyS).symm
     rwa [show (7:ℕ)=6+1 by rfl,fIA,Function.iterate_one] at this
    rw[hfZ,<- hmy,<- fIA]
    by_cases hm0:m=0
    {subst hm0;exact fMI.mpr ⟨6,by simp,rfl⟩}
    {have h6m:6+m=(m-1)+7:=by omega
     rw[h6m,fIA,hg3 x hx];exact fMI.mpr ⟨m-1,fMR.mpr (by omega),rfl⟩}
   have hwk:(7:ℤ) ∣ ∑ y∈S \ O,w y:=
    ih (S \ O) hw4 hq5 (fun y hy=>hnU y (Finset.sdiff_subset hy))
     (fun y hy=>hg3 y (Finset.sdiff_subset hy))
     (fun y hy=>hnI y (Finset.sdiff_subset hy))
   rw[<- Finset.sum_sdiff hoZ,hwq];exact dvd_add hwk ⟨w x,rfl⟩}
  {rw[Finset.not_nonempty_iff_eq_empty.mp hne];simp}
noncomputable def qhi:Finset (Fin 3 × ℝ):=
 ({((0:Fin 3),(0:ℝ)),((0:Fin 3),pi/2)}:Finset (Fin 3 × ℝ)) ∪ ((Finset.range 8).image (fun k:ℕ=>((1:Fin 3),(k:ℝ)*(2*pi/7)))) ∪ ((Finset.range 8).image (fun k:ℕ=>((2:Fin 3),(k:ℝ)*(2*pi/7))))
noncomputable def qf0 (c a:ℝ):ℝ:=
 if a+c < 2*pi then a+c else a+c-2*pi
noncomputable def qic (x:Fin 3->ℝ):Fin 3->ℝ:=
 ![x 0,qf0 (2*pi/7) (x 1),qf0 (4*pi/7) (x 2)]
lemma qk {x:Fin 3->ℝ} (hx:x∈qh7)
 (hav:∀ p∈qhi,x p.1≠p.2):x∈qiL:=by
 have hom:((0:Fin 3),(0:ℝ))∈qhi:=by simp[qhi]
 have hw7:((0:Fin 3),pi/2)∈qhi:=by simp[qhi]
 have hoz:((1:Fin 3),(0:ℝ))∈qhi:=by
  simp only[qhi,fMU,fMI,fMR];left;right;exact ⟨0,by omega,by simp⟩
 have hwi:((1:Fin 3),2*pi)∈qhi:=by
  simp only[qhi,fMU,fMI,fMR];left;right;refine ⟨7,by omega,?_⟩;push_cast;ring_nf
 have hqM:((2:Fin 3),(0:ℝ))∈qhi:=by
  simp only[qhi,fMU,fMI,fMR];right;exact ⟨0,by omega,by simp⟩
 have hsG:((2:Fin 3),2*pi)∈qhi:=by
  simp only[qhi,fMU,fMI,fMR];right;refine ⟨7,by omega,?_⟩;push_cast;ring_nf
 refine ⟨⟨lt_of_le_of_ne hx.1.1 (hav _ hom).symm,lt_of_le_of_ne hx.1.2 (hav _ hw7)⟩,⟨lt_of_le_of_ne hx.2.1.1 (hav _ hoz).symm,lt_of_le_of_ne hx.2.1.2 (hav _ hwi)⟩,⟨lt_of_le_of_ne hx.2.2.1 (hav _ hqM).symm,lt_of_le_of_ne hx.2.2.2 (hav _ hsG)⟩⟩
lemma q9 {a:ℝ} {j:ℕ} (hj1:1<=j) (hj2:j<=2)
 (ha0:0 < a) (ha2:a < 2*pi)
 (hav:∀ k:ℕ,k < 8->a≠(k:ℝ)*(2*pi/7)) :
 0 < qf0 ((j:ℝ)*(2*pi/7)) a ∧
 qf0 ((j:ℝ)*(2*pi/7)) a < 2*pi ∧
 (∀ k:ℕ,k < 8->qf0 ((j:ℝ)*(2*pi/7)) a≠(k:ℝ)*(2*pi/7)):=by
 have hpi:0 < pi:=pP;have hxT:0 < (j:ℝ)*(2*pi/7):=by positivity
 have hyd:(j:ℝ)*(2*pi/7) < 2*pi:=by
  have:(j:ℝ)<=2:=by exact_mod_cast hj2
  nlinarith
 have hw9:a+(j:ℝ)*(2*pi/7)≠2*pi:=by
  intro hE;apply hav (7-j) (by omega);have h7j:((7-j:ℕ):ℝ)=7-(j:ℝ):=by rw[Nat.cast_sub (by omega)];norm_num
  rw[h7j];linarith
 unfold qf0;split_ifs with hlt
 {refine ⟨by linarith,hlt,fun k hk hE=>?_⟩
  by_cases hkj:j<=k
  {apply hav (k-j) (by omega);have hbd:((k-j:ℕ):ℝ)=(k:ℝ)-(j:ℝ):=Nat.cast_sub hkj;rw[hbd];linarith}
  {have:(k:ℝ) < (j:ℝ):=by exact_mod_cast (not_le.mp hkj)
   have:(k:ℝ)*(2*pi/7) < (j:ℝ)*(2*pi/7):=by nlinarith
   linarith}}
 {push Not at hlt
  have hgt:2*pi < a+(j:ℝ)*(2*pi/7):=lt_of_le_of_ne hlt hw9.symm
  refine ⟨by linarith,by linarith,fun k hk hE=>?_⟩
  by_cases hk2:k+7-j < 8
  {apply hav (k+7-j) hk2
   have hbd:((k+7-j:ℕ):ℝ)=(k:ℝ)+7-(j:ℝ):=by rw[Nat.cast_sub (by omega),Nat.cast_add];norm_num
   rw[hbd];linarith}
  {have:7-(j:ℝ)+(k:ℝ)>=8:=by
    have:8<=k+7-j:=not_lt.mp hk2
    have hbd:((k+7-j:ℕ):ℝ)=(k:ℝ)+7-(j:ℝ):=by rw[Nat.cast_sub (by omega),Nat.cast_add];norm_num
    have h8:(8:ℝ)<=((k+7-j:ℕ):ℝ):=by exact_mod_cast this
    linarith
   have:a>=8*(2*pi/7):=by nlinarith
   nlinarith}}
lemma qdd {x:Fin 3->ℝ} (hx:x∈qh7)
 (hav:∀ p∈qhi,x p.1≠p.2) :
 qic x∈qh7/\∀ p∈qhi,qic x p.1≠p.2:=by
 have hq:=qk hx hav
 have hpg:∀ k:ℕ,k < 8->x 1≠(k:ℝ)*(2*pi/7):=fun k hk =>
  hav ((1:Fin 3),(k:ℝ)*(2*pi/7)) (by
   simp only[qhi,fMU,fMI,fMR]
   left;right;exact ⟨k,hk,rfl⟩)
 have hxe:∀ k:ℕ,k < 8->x 2≠(k:ℝ)*(2*pi/7):=fun k hk =>
  hav ((2:Fin 3),(k:ℝ)*(2*pi/7)) (by
   simp only[qhi,fMU,fMI,fMR]
   right;exact ⟨k,hk,rfl⟩)
 have h1:=q9 (j:=1) (by omega) (by omega) hq.2.1.1 hq.2.1.2 hpg;have h2:=q9 (j:=2) (by omega) (by omega) hq.2.2.1 hq.2.2.2 hxe;simp only[Nat.cast_one,one_mul,Nat.cast_ofNat] at h1 h2;have hq9:(2:ℝ)*(2*pi/7)=4*pi/7:=by ring
 rw[hq9] at h2
 refine ⟨⟨hx.1,⟨h1.1.le,h1.2.1.le⟩,⟨h2.1.le,h2.2.1.le⟩⟩,?_⟩
 intro p hp;simp only[qhi,fMU,Finset.mem_insert,fMS,fMI,fMR] at hp;rcases hp with ((rfl | rfl) | ⟨k,hk,rfl⟩) | ⟨k,hk,rfl⟩
 {simpa[qic] using hav ((0:Fin 3),(0:ℝ)) (by simp[qhi])}
 {simpa[qic] using hav ((0:Fin 3),pi/2) (by simp[qhi])}
 {simpa[qic] using h1.2.2 k hk}
 {simpa[qic] using h2.2.2 k hk}
lemma qba {x:Fin 3->ℝ} (hav:∀ p∈qhi,x p.1≠p.2) :
 ∃ c:Fin 3->ℝ,qic =ᶠ[𝓝 x] fun y=>y+c:=by
 have hjv:x 1+2*pi/7≠2*pi:=by
  intro hE
  apply hav ((1:Fin 3),(6:ℝ)*(2*pi/7)) (by
   simp only[qhi,fMU,fMI,fMR]
   left;right;exact ⟨6,by omega,by push_cast;rfl⟩)
  linarith
 have hs8:x 2+4*pi/7≠2*pi:=by
  intro hE
  apply hav ((2:Fin 3),(5:ℝ)*(2*pi/7)) (by
   simp only[qhi,fMU,fMI,fMR]
   right;exact ⟨5,by omega,by push_cast;rfl⟩)
  linarith
 let c1:ℝ:=if x 1+2*pi/7 < 2*pi then 2*pi/7 else 2*pi/7-2*pi;let c2:ℝ:=if x 2+4*pi/7 < 2*pi then 4*pi/7 else 4*pi/7-2*pi
 refine ⟨![0,c1,c2],?_⟩
 have h1:∀ᶠ y:Fin 3->ℝ in 𝓝 x,qf0 (2*pi/7) (y 1)=y 1+c1:=by
  by_cases h:x 1+2*pi/7 < 2*pi
  {have ho:IsOpen { y:Fin 3->ℝ | y 1+2*pi/7 < 2*pi }:=
    isOpen_lt ((cP 1).add cK) cK
   refine eM (ho.mem_nhds h) fun y hy=>?_
   have hy':y 1+2*pi/7 < 2*pi:=hy;simp[qf0,c1,if_pos h,if_pos hy']}
  {have hgt:2*pi < x 1+2*pi/7:=lt_of_le_of_ne (not_lt.mp h) hjv.symm
   have ho:IsOpen { y:Fin 3->ℝ | 2*pi < y 1+2*pi/7 }:=
    isOpen_lt cK ((cP 1).add cK)
   refine eM (ho.mem_nhds hgt) fun y hy=>?_
   have hny:¬ y 1+2*pi/7 < 2*pi:=not_lt.mpr (le_of_lt hy);simp[qf0,c1,if_neg h,if_neg hny];ring}
 have h2:∀ᶠ y:Fin 3->ℝ in 𝓝 x,qf0 (4*pi/7) (y 2)=y 2+c2:=by
  by_cases h:x 2+4*pi/7 < 2*pi
  {have ho:IsOpen { y:Fin 3->ℝ | y 2+4*pi/7 < 2*pi }:=
    isOpen_lt ((cP 2).add cK) cK
   refine eM (ho.mem_nhds h) fun y hy=>?_
   have hy':y 2+4*pi/7 < 2*pi:=hy;simp[qf0,c2,if_pos h,if_pos hy']}
  {have hgt:2*pi < x 2+4*pi/7:=lt_of_le_of_ne (not_lt.mp h) hs8.symm
   have ho:IsOpen { y:Fin 3->ℝ | 2*pi < y 2+4*pi/7 }:=
    isOpen_lt cK ((cP 2).add cK)
   refine eM (ho.mem_nhds hgt) fun y hy=>?_
   have hny:¬ y 2+4*pi/7 < 2*pi:=not_lt.mpr (le_of_lt hy);simp[qf0,c2,if_neg h,if_neg hny];ring}
 filter_upwards [h1,h2] with y hy1 hy2;ext i;fin_cases i
 {simp[qic]}
 {simpa[qic] using hy1}
 {simpa[qic] using hy2}
lemma qf1 (x:Fin 3->ℝ) :
 qiI (qic x)=![qhk 1*qiI x 0,qhk 2*qiI x 1]:=by
 have hnV:∀ c a:ℝ,exp (Complex.I*(qf0 c a:ℂ)) = exp (Complex.I*(c:ℂ))*exp (Complex.I*(a:ℂ)):=by
  intro c a;unfold qf0;split_ifs
  {rw[<- eA];congr 1;push_cast;ring}
  {rw[<- eA]
   have hdB:Complex.I*((a+c-2*pi:ℝ):ℂ) = (Complex.I*(c:ℂ)+Complex.I*(a:ℂ))+(-(2*pi*Complex.I)):=by push_cast;ring
   rw[hdB,eA,Complex.exp_neg,e2P,inv_one,mul_one]}
 have hz1:exp (Complex.I*((2*pi/7:ℝ):ℂ))=qhk 1:=by simp only[qhk,pow_one,ζ];congr 1;push_cast;ring
 have hz2:exp (Complex.I*((4*pi/7:ℝ):ℂ))=qhk 2:=by simp only[qhk,sq,ζ,<- eA];congr 1;push_cast;ring
 ext i;fin_cases i
 {change (cos (x 0):ℂ)*exp (Complex.I*(qf0 (2*pi/7) (x 1):ℂ)) =
   qhk 1*((cos (x 0):ℂ)*exp (Complex.I*(x 1:ℂ)))
  rw[hnV,hz1];ring}
 {change (sin (x 0):ℂ)*exp (Complex.I*(qf0 (4*pi/7) (x 2):ℂ)) =
   qhk 2*((sin (x 0):ℂ)*exp (Complex.I*(x 2:ℂ)))
  rw[hnV,hz2];ring}
lemma qbr (c a:ℝ) (m:ℕ) :
 ∃ n:ℤ,(qf0 c)^[m] a=a+(m:ℝ)*c-(n:ℝ)*(2*pi):=by
 induction m with
 | zero=>exact ⟨0,by simp⟩
 | succ m ih =>
  rcases ih with ⟨n,hn⟩;rw[fIS,hn];unfold qf0;split_ifs
  {exact ⟨n,by push_cast;ring⟩}
  {exact ⟨n+1,by push_cast;ring⟩}
lemma qcL (x:Fin 3->ℝ) (m:ℕ) :
 qic^[m] x=![x 0,(qf0 (2*pi/7))^[m] (x 1),(qf0 (4*pi/7))^[m] (x 2)]:=by
 induction m with
 | zero=>ext i;fin_cases i<;>rfl
 | succ m ih =>
  rw[fIS,ih];ext i;fin_cases i<;>simp[qic,fIS]
lemma qbs {x:Fin 3->ℝ} (hx:x∈qh7)
 (hav:∀ p∈qhi,x p.1≠p.2) :
 qic^[7] x=x/\∀ m,0 < m->m < 7->qic^[m] x≠x:=by
 have hm4:∀ m:ℕ,qic^[m] x∈qiL:=by
  have hlR:∀ m:ℕ,qic^[m] x∈qh7/\∀ p∈qhi,qic^[m] x p.1≠p.2:=by
   intro m;induction m with
   | zero=>exact ⟨hx,hav⟩
   | succ m ih =>
    rw[fIS];exact qdd ih.1 ih.2
  exact fun m=>qk (hlR m).1 (hlR m).2
 have hq0:=hm4 0;have hq7:=hm4 7;have hpi:0 < pi:=pP;constructor
 {rw[qcL]
  ext i;fin_cases i
  {rfl}
  {rcases qbr (2*pi/7) (x 1) 7 with ⟨n,hn⟩
   have hb0:0 < x 1/\x 1 < 2*pi:=hq0.2.1;have hb7:0 < (qf0 (2*pi/7))^[7] (x 1) ∧ (qf0 (2*pi/7))^[7] (x 1) < 2*pi:=by simpa[qcL] using hq7.2.1
   have hdB:(qf0 (2*pi/7))^[7] (x 1)-x 1=((1-n:ℤ):ℝ)*(2*pi):=by rw[hn];push_cast;ring
   have hk9:((1-n:ℤ):ℝ) < 1:=by nlinarith
   have hkU:(-1:ℝ) < ((1-n:ℤ):ℝ):=by nlinarith
   have hx6:(1-n:ℤ) < 1:=by exact_mod_cast hk9
   have hyh:(-1:ℤ) < 1-n:=by exact_mod_cast hkU
   have hn1:n=1:=by omega
   simp[hn,hn1];ring}
  {rcases qbr (4*pi/7) (x 2) 7 with ⟨n,hn⟩
   have hb0:0 < x 2/\x 2 < 2*pi:=hq0.2.2;have hb7:0 < (qf0 (4*pi/7))^[7] (x 2) ∧ (qf0 (4*pi/7))^[7] (x 2) < 2*pi:=by simpa[qcL] using hq7.2.2
   have hdB:(qf0 (4*pi/7))^[7] (x 2)-x 2=((2-n:ℤ):ℝ)*(2*pi):=by rw[hn];push_cast;ring
   have hk9:((2-n:ℤ):ℝ) < 1:=by nlinarith
   have hkU:(-1:ℝ) < ((2-n:ℤ):ℝ):=by nlinarith
   have hyn:(2-n:ℤ) < 1:=by exact_mod_cast hk9
   have hyp:(-1:ℤ) < 2-n:=by exact_mod_cast hkU
   have hn2:n=2:=by omega
   simp[hn,hn2];ring}}
 {intro m hm0 hm7 hE
  have h1:=gF hE 1;rw[qcL] at h1;simp only[cO,cZ] at h1;rcases qbr (2*pi/7) (x 1) m with ⟨n,hn⟩;rw[hn] at h1
  have hio:((m:ℤ):ℝ)=((7*n:ℤ):ℝ):=by
   have:(m:ℝ)*(2*pi/7)=(n:ℝ)*(2*pi):=by linarith
   push_cast;nlinarith
  have hgX:(m:ℤ)=7*n:=Int.cast_injective hio;omega}
lemma hopf_per1 (x:Fin 3->ℝ):qiI (x+(2*pi)•Pi.single 1 1)=qiI x:=by
 have h0:(x+(2*pi)•(Pi.single 1 1:Fin 3->ℝ)) 0=x 0:=by simp
 have h1:(x+(2*pi)•(Pi.single 1 1:Fin 3->ℝ)) 1=x 1+2*pi:=by simp
 have h2:(x+(2*pi)•(Pi.single 1 1:Fin 3->ℝ)) 2=x 2:=by simp
 have hbN:exp (Complex.I*((x 1+2*pi:ℝ):ℂ))=exp (Complex.I*(x 1:ℂ)):=by
  rw[show Complex.I*((x 1+2*pi:ℝ):ℂ)=Complex.I*(x 1:ℂ)+2*pi*Complex.I by push_cast;ring,eA,e2P,mul_one]
 simp only[qiI,h0,h1,h2,hbN]
lemma hopf_per2 (x:Fin 3->ℝ):qiI (x+(2*pi)•Pi.single 2 1)=qiI x:=by
 have h0:(x+(2*pi)•(Pi.single 2 1:Fin 3->ℝ)) 0=x 0:=by simp
 have h1:(x+(2*pi)•(Pi.single 2 1:Fin 3->ℝ)) 1=x 1:=by simp
 have h2:(x+(2*pi)•(Pi.single 2 1:Fin 3->ℝ)) 2=x 2+2*pi:=by simp
 have hbN:exp (Complex.I*((x 2+2*pi:ℝ):ℂ))=exp (Complex.I*(x 2:ℂ)):=by
  rw[show Complex.I*((x 2+2*pi:ℝ):ℂ)=Complex.I*(x 2:ℂ)+2*pi*Complex.I by push_cast;ring,eA,e2P,mul_one]
 simp only[qiI,h0,h1,h2,hbN]
lemma qcj {g:(Fin 2->ℂ)->ℝ}
 (hg:∀ z,normSq (z 0)+normSq (z 1)=1->ContDiffAt ℝ ∞ g z)
 (va vb:ℝ):pd 2 (fun y=>g (qiI y)) ![0,va,vb]=0:=by
 have hsm:ContDiff ℝ ∞ (fun y=>g (qiI y)):=
  dA.mpr fun y=>(hg (qiI y) (qfS y)).comp y qeD.contDiffAt
 have hd:=qcz (2:Fin 3) hsm ![0,va,0] vb
 have hE:∀ t:ℝ,Function.update (![0,va,0]:Fin 3->ℝ) 2 t=![0,va,t]:=fun t=>by
  ext i;fin_cases i<;>simp
 simp_rw [hE] at hd;have hcS:(fun t:ℝ=>g (qiI ![0,va,t]))=fun _=>g ![exp (Complex.I*(va:ℂ)),0]:=by ext t;congr 1;ext i;fin_cases i<;>simp[qiI]
 rw[hcS] at hd;exact hd.unique (hasDerivAt_const vb _)
lemma qbt {g:(Fin 2->ℂ)->ℝ}
 (hg:∀ z,normSq (z 0)+normSq (z 1)=1->ContDiffAt ℝ ∞ g z)
 (va vb:ℝ):pd 1 (fun y=>g (qiI y)) ![pi/2,va,vb]=0:=by
 have hsm:ContDiff ℝ ∞ (fun y=>g (qiI y)):=
  dA.mpr fun y=>(hg (qiI y) (qfS y)).comp y qeD.contDiffAt
 have hd:=qcz (1:Fin 3) hsm ![pi/2,0,vb] va
 have hE:∀ t:ℝ,Function.update (![pi/2,0,vb]:Fin 3->ℝ) 1 t=![pi/2,t,vb]:=fun t=>by
  ext i;fin_cases i<;>simp
 simp_rw [hE] at hd;have hcS:(fun t:ℝ=>g (qiI ![pi/2,t,vb])) = fun _=>g ![0,exp (Complex.I*(vb:ℂ))]:=by ext t;congr 1;ext i;fin_cases i<;>simp[qiI,cP2,sP2]
 rw[hcS] at hd;exact hd.unique (hasDerivAt_const va _)
lemma qe {u:(Fin 3->ℝ)->(Fin 3->ℝ)} {distFn:(Fin 3->ℝ)->ℝ}
 (hbX:ContDiff ℝ ∞ u) (hgu:Continuous distFn)
 (hnq:∀ x∈qh7,distFn x=0->u x=0/\(fderiv ℝ u x).det≠0) :
 { x∈qh7 | distFn x=0 }.Finite:=by
 let Z:Set (Fin 3->ℝ):={ x∈qh7 | distFn x=0 }
 have hqi:IsCompact Z:=qc6.inter_right (isClosed_eq hgu cK)
 have ht8:∀ x∈Z,∃ U:Set (Fin 3->ℝ),IsOpen U/\x∈U/\U∩Z={x}:=by
  intro x hx;rcases hnq x hx.1 hx.2 with ⟨hmm,hg7⟩;rcases qci (fderiv ℝ u x) hg7 with ⟨e,he⟩;have hd5:HasStrictFDerivAt u (e:(Fin 3->ℝ) →L[ℝ] (Fin 3->ℝ)) x:=by rw[he];exact hbX.contDiffAt.hasStrictFDerivAt (by simp)
  let ph:=hd5.toOpenPartialHomeomorph u
  refine ⟨ph.source,ph.open_source,hd5.mem_toOpenPartialHomeomorph_source,?_⟩
  ext y;simp only[Set.mem_inter_iff,Set.mem_singleton_iff];constructor
  {rintro ⟨hy_src,hyZ⟩;have hxo:u y=0:=(hnq y hyZ.1 hyZ.2).1;have huG:(ph:(Fin 3->ℝ)->(Fin 3->ℝ))=u:=hd5.toOpenPartialHomeomorph_coe;exact ph.injOn hy_src hd5.mem_toOpenPartialHomeomorph_source (by rw[huG,hxo,hmm])}
  {rintro rfl;exact ⟨hd5.mem_toOpenPartialHomeomorph_source,hx⟩}
 classical
 choose U hfC hfu hU_inter using ht8
 have hhk:Z⊆⋃ x∈Z,if hx:x∈Z then U x hx else ∅:=fun x hx =>
  Set.mem_biUnion hx (by rw[dif_pos hx];exact hfu x hx)
 rcases hqi.elim_finite_subcover_image
  (fun x hx=>by rw[dif_pos hx];exact hfC x hx) hhk with ⟨t,ht_sub,ht_fin,ht_cov⟩
 have hvf:Z⊆t:=by
  intro y hy;rcases Set.mem_iUnion₂.mp (ht_cov hy) with ⟨x,hxt,hyU⟩;have hxZ:x∈Z:=ht_sub hxt;rw[dif_pos hxZ] at hyU;have hyx:y∈({x}:Set (Fin 3->ℝ)):=by rw[<- hU_inter x hxZ];exact ⟨hyU,hy⟩
  rw[Set.mem_singleton_iff.mp hyx];exact hxt
 exact ht_fin.subset hvf
def qhB (q:Fin 4->ℝ):Fin 3->ℝ:=![q 1,q 2,q 3]
noncomputable def qiN (v:Fin 3->ℝ):Fin 4->ℝ:=
 ![sqrt (1 - ∑ i:Fin 3,(v i)^2),v 0,v 1,v 2]
noncomputable def qiz (v:Fin 3->ℝ):Mat 4:=qgQ (qiN v)
lemma qf2 {v:Fin 3->ℝ} (hv : ∑ i:Fin 3,(v i)^2<=1) :
 ∑ i:Fin 4,(qiN v i)^2=1:=by
 simp[qiN,f4,f3] at hv ⊢;rw[sQ (by linarith)];ring
lemma qfs (v:Fin 3->ℝ):qhB (qiN v)=v:=by ext i;fin_cases i<;>rfl
lemma qft {q:Fin 4->ℝ} (hq : ∑ i:Fin 4,(q i)^2=1) (h0:0<=q 0) :
 qiN (qhB q)=q:=by
 ext i;fin_cases i
 {change sqrt (1 - ∑ j:Fin 3,(qhB q j)^2)=q 0;simp only[qhB,f3,Fin.isValue,cZ,cO,cW,cH,cL];simp only[f4] at hq;rw[show 1-(q 1^2+q 2^2+q 3^2)=q 0^2 by linarith,Real.sqrt_sq h0]}
 {rfl}
 {rfl}
 {rfl}
lemma qdG {v:Fin 3->ℝ} (hv:v∈B3 (1/2)) (i:Fin 4) :
 ContDiffAt ℝ ∞ (fun w=>qiN w i) v:=by
 have hhV:0 < 1 - ∑ k:Fin 3,(v k)^2:=by
  have : ∑ k:Fin 3,(v k)^2 < (1/2:ℝ)^2:=hv;linarith
 have hjA:ContDiff ℝ ∞ (fun w:Fin 3->ℝ=>1 - ∑ k:Fin 3,(w k)^2):=
  dK.sub (dSum fun k _ =>
   ((p3 k).contDiff).pow 2)
 fin_cases i
 {change ContDiffAt ℝ ∞ (fun w=>sqrt (1 - ∑ k:Fin 3,(w k)^2)) v;exact (rAS (ne_of_gt hhV)).comp v hjA.contDiffAt}
 {exact (p3 0).contDiff.contDiffAt}
 {exact (p3 1).contDiff.contDiffAt}
 {exact (p3 2).contDiff.contDiffAt}
lemma qde {v:Fin 3->ℝ} (hv:v∈B3 (1/2)) (r c:Fin 4) :
 ContDiffAt ℝ ∞ (fun w=>qiz w r c) v:=by
 fin_cases r<;>fin_cases c
 {exact qdG hv 0}
 {exact (qdG hv 1).neg}
 {exact (qdG hv 2).neg}
 {exact (qdG hv 3).neg}
 {exact qdG hv 1}
 {exact qdG hv 0}
 {exact (qdG hv 3).neg}
 {exact qdG hv 2}
 {exact qdG hv 2}
 {exact qdG hv 3}
 {exact qdG hv 0}
 {exact (qdG hv 1).neg}
 {exact qdG hv 3}
 {exact (qdG hv 2).neg}
 {exact qdG hv 1}
 {exact qdG hv 0}
lemma qbN (p r:Fin 4->ℝ) :
 qgQ ((qgQ p)ᵀ.mulVec r)=(qgQ p)ᵀ*qgQ r:=by
 ext i j;fin_cases i<;>fin_cases j <;>
  simp[qgQ,Matrix.mulVec,dotProduct,mA,mT,f4]<;>ring
lemma qbu {p r:Fin 4->ℝ}
    (hp : ∑ i:Fin 4,(p i)^2=1) (hr : ∑ i:Fin 4,(r i)^2=1) :
    ∑ i:Fin 4,((qgQ p)ᵀ.mulVec r i)^2=1:=by
  have h1:=qd0 hp;have h2:=qd0 hr
  have h3:((qgQ p)ᵀ*qgQ r)ᵀ*((qgQ p)ᵀ*qgQ r)=1:=by
    rw[mX,m2T]
    calc (qgQ r)ᵀ*qgQ p*((qgQ p)ᵀ*qgQ r)
        = (qgQ r)ᵀ*(qgQ p*(qgQ p)ᵀ)*qgQ r:=by simp[mC]
      _=1:=by rw[qb3 h1,m1R,h2]
  rw[<- qbN] at h3;have h00:=gF (gF h3 0) 0;simpa[qgQ,mA,mT,f4,sq] using h00
lemma qeb {q:Fin 4->ℝ} (hq : ∑ i:Fin 4,(q i)^2=1) :
 2*(1-q 0)=0↔q=![1,0,0,0]:=by
 simp only[f4] at hq;constructor
 {intro h
  have h0:q 0=1:=by linarith
  have hwW:q 1^2+q 2^2+q 3^2=0:=by nlinarith
  have h1:q 1=0:=by nlinarith [sq_nonneg (q 1),sq_nonneg (q 2),sq_nonneg (q 3)]
  have h2:q 2=0:=by nlinarith [sq_nonneg (q 1),sq_nonneg (q 2),sq_nonneg (q 3)]
  have h3:q 3=0:=by nlinarith [sq_nonneg (q 1),sq_nonneg (q 2),sq_nonneg (q 3)]
  ext i;fin_cases i<;>simp[h0,h1,h2,h3]}
 {rintro rfl;simp}
noncomputable def qiA:Fin 4->ℝ:=![1/2,1/2,1/2,1/2]
noncomputable def qiB:Fin 3->ℝ:=![pi/4,pi/4,pi/4]
lemma qfu : ∑ i:Fin 4,(qiA i)^2=1:=by simp[qiA,f4];norm_num
lemma qbO {x:Fin 3->ℝ} (hx:x∈qh7) :
 qh0 x=qiA↔x=qiB:=by
 constructor
 {intro hE
  have h0:cos (x 0)*cos (x 1)=1/2:=gF hE 0;have h1:cos (x 0)*sin (x 1)=1/2:=gF hE 1;have h2:sin (x 0)*cos (x 2)=1/2:=gF hE 2;have h3:sin (x 0)*sin (x 2)=1/2:=gF hE 3
  have hlu:cos (x 0)^2=1/2:=by
   have hof:=cQ2 (x 1);nlinarith
  have hsS:0<=cos (x 0):=Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1.1,pP],hx.1.2⟩;have hx5:0<=sin (x 0):=Real.sin_nonneg_of_mem_Icc ⟨hx.1.1,by linarith [hx.1.2,pP]⟩
  have hc0:cos (x 0)=sqrt 2/2:=by
   have:cos (x 0)^2=(sqrt 2/2)^2:=by rw[hlu,div_pow,sQ (by norm_num)];norm_num
   nlinarith [sN 2]
  have hx0:x 0=pi/4:=by
   rw[<- cF4] at hc0
   exact Real.injOn_cos ⟨hx.1.1,by linarith [hx.1.2,pP]⟩
    ⟨by positivity,by linarith [pP]⟩ hc0
  have hs0:sin (x 0)=sqrt 2/2:=by rw[hx0,sF4]
  have hgU:∀ φ∈Icc (0:ℝ) (2*pi),cos φ = sqrt 2/2->sin φ = sqrt 2/2->φ = pi/4:=by
   intro φ hφ hc hs
   by_cases hle : φ <= pi
   {rw[<- cF4] at hc;exact Real.injOn_cos ⟨hφ.1,hle⟩ ⟨by positivity,by linarith [pP]⟩ hc}
   {push Not at hle
    have hyl:sin φ <= 0:=by
     have:=Real.sin_nonneg_of_mem_Icc (x:=2*pi - φ) ⟨by linarith [hφ.2],by linarith⟩
     rw[Real.sin_two_pi_sub] at this;linarith
    have:0 < sqrt 2/2:=by positivity
    linarith}
  have heS:(sqrt 2/2)*(sqrt 2/2)=1/2:=by
   have:sqrt 2*sqrt 2=2:=sM (by norm_num)
   nlinarith
  have hdU:sqrt 2/2≠0:=by positivity
  have hx1:x 1=pi/4:=hgU (x 1) hx.2.1
   (mul_left_cancel₀ hdU (by rw[hc0] at h0;rw[h0,heS]))
   (mul_left_cancel₀ hdU (by rw[hc0] at h1;rw[h1,heS]))
  have hx2:x 2=pi/4:=hgU (x 2) hx.2.2
   (mul_left_cancel₀ hdU (by rw[hs0] at h2;rw[h2,heS]))
   (mul_left_cancel₀ hdU (by rw[hs0] at h3;rw[h3,heS]))
  ext i;fin_cases i<;>simp[qiB,hx0,hx1,hx2]}
 {rintro rfl
  ext i;fin_cases i <;>
   simp[qh0,qiB,qiA,cF4,sF4] <;>
   ring_nf<;>norm_num}
noncomputable def qiC (x:Fin 3->ℝ):Fin 4->ℝ:=(qgQ qiA)ᵀ.mulVec (qh0 x)
lemma qf :
 (fderiv ℝ (fun x=>qhB (qiC x)) qiB).det=-(1/2:ℝ):=by
 have hfj:∀ i:Fin 4,ContDiff ℝ ∞ (fun x=>qh0 x i):=by
  intro i
  have hp:∀ k:Fin 3,ContDiff ℝ ∞ (fun x:Fin 3->ℝ=>x k):=fun k =>
   (p3 k).contDiff
  fin_cases i
  {exact (rK.comp (hp 0)).mul (rK.comp (hp 1))}
  {exact (rK.comp (hp 0)).mul (rS.comp (hp 1))}
  {exact (rS.comp (hp 0)).mul (rK.comp (hp 2))}
  {exact (rS.comp (hp 0)).mul (rS.comp (hp 2))}
 have hf3:ContDiff ℝ ∞ (fun x=>qhB (qiC x)):=by
  rw[dP];intro i
  have h9:∀ j:Fin 4,ContDiff ℝ ∞ (fun x=>qiC x j):=fun j=>by
   have hE:(fun x=>qiC x j)=fun x=>∑ l:Fin 4,(qgQ qiA)ᵀ j l*qh0 x l:=by ext x;simp[qiC,Matrix.mulVec,dotProduct]
   rw[hE];exact dSum fun l _=>dK.mul (hfj l)
  fin_cases i<;>exact h9 _
 have hJ:LinearMap.toMatrix' (fderiv ℝ (fun x=>qhB (qiC x)) qiB).toLinearMap = !![0,1/2,-(1/2);1,0,0;0,1/2,1/2]:=by
  have hjL:∀ (k:Fin 3) (i:Fin 3),LinearMap.toMatrix' (fderiv ℝ (fun x=>qhB (qiC x)) qiB).toLinearMap i k = pd k (fun x=>qhB (qiC x) i) qiB:=by
   intro k i;have hf:=(hf3.differentiable (by simp) qiB).hasFDerivAt
   have hbH:HasFDerivAt (fun x=>qhB (qiC x) i)
    ((p3 i).comp (fderiv ℝ (fun x=>qhB (qiC x)) qiB)) qiB:=
    (p3 i).hasFDerivAt.comp qiB hf
   simp[LinearMap.toMatrix'_apply,pd,hbH.fderiv]
  have hoU:∀ (k:Fin 3) (j:Fin 4),pd k (fun x=>qh0 x j) qiB = (!![-(1/2),-(1/2),0;-(1/2),1/2,0;1/2,0,-(1/2);1/2,0,1/2] : Matrix (Fin 4) (Fin 3) ℝ) j k:=by
   intro k j;have hjY:=qcz k (hfj j) qiB (qiB k);have hpu:Function.update qiB k (qiB k)=qiB:=Function.update_eq_self k qiB;rw[hpu] at hjY
   have hY:∀ (f:ℝ->ℝ) (d:ℝ),HasDerivAt f d (qiB k) →
    (∀ t,f t=qh0 (Function.update qiB k t) j) →
    pd k (fun x=>qh0 x j) qiB=d:=by
    intro f d hfd hfeq;have h1:(fun t=>qh0 (Function.update qiB k t) j)=f:=funext fun t=>(hfeq t).symm;rw[h1] at hjY;exact hjY.unique hfd
   have heS:sqrt 2/2*(sqrt 2/2)=1/2:=by have:=sM (show (0:ℝ)<=2 by norm_num);nlinarith
   fin_cases k<;>fin_cases j
   {exact hY (fun t=>cos t*cos (pi/4)) (-(1/2))
     (((Real.hasDerivAt_cos _).mul_const _).congr_deriv (by simp[qiB,sF4,cF4];linarith))
     (fun t=>by simp[qh0,qiB])}
   {exact hY (fun t=>cos t*sin (pi/4)) (-(1/2))
     (((Real.hasDerivAt_cos _).mul_const _).congr_deriv (by simp[qiB,sF4];linarith))
     (fun t=>by simp[qh0,qiB])}
   {exact hY (fun t=>sin t*cos (pi/4)) (1/2)
     (((Real.hasDerivAt_sin _).mul_const _).congr_deriv (by simp[qiB,cF4];linarith))
     (fun t=>by simp[qh0,qiB])}
   {exact hY (fun t=>sin t*sin (pi/4)) (1/2)
     (((Real.hasDerivAt_sin _).mul_const _).congr_deriv (by simp[qiB,cF4,sF4];linarith))
     (fun t=>by simp[qh0,qiB])}
   {exact hY (fun t=>cos (pi/4)*cos t) (-(1/2))
     (((Real.hasDerivAt_cos _).const_mul _).congr_deriv (by simp[qiB,cF4,sF4];linarith))
     (fun t=>by simp[qh0,qiB])}
   {exact hY (fun t=>cos (pi/4)*sin t) (1/2)
     (((Real.hasDerivAt_sin _).const_mul _).congr_deriv (by simp[qiB,cF4];linarith))
     (fun t=>by simp[qh0,qiB])}
   {exact hY (fun _=>sin (pi/4)*cos (pi/4)) 0
     (hasDerivAt_const _ _) (fun t=>by simp[qh0,qiB])}
   {exact hY (fun _=>sin (pi/4)*sin (pi/4)) 0
     (hasDerivAt_const _ _) (fun t=>by simp[qh0,qiB])}
   {exact hY (fun _=>cos (pi/4)*cos (pi/4)) 0
     (hasDerivAt_const _ _) (fun t=>by simp[qh0,qiB])}
   {exact hY (fun _=>cos (pi/4)*sin (pi/4)) 0
     (hasDerivAt_const _ _) (fun t=>by simp[qh0,qiB])}
   {exact hY (fun t=>sin (pi/4)*cos t) (-(1/2))
     (((Real.hasDerivAt_cos _).const_mul _).congr_deriv (by simp[qiB,sF4];linarith))
     (fun t=>by simp[qh0,qiB])}
   {exact hY (fun t=>sin (pi/4)*sin t) (1/2)
     (((Real.hasDerivAt_sin _).const_mul _).congr_deriv (by simp[qiB,sF4,cF4];linarith))
     (fun t=>by simp[qh0,qiB])}
  have hsD:∀ (k:Fin 3) (j:Fin 4),pd k (fun x=>qiC x j) qiB = ∑ l:Fin 4,(qgQ qiA)ᵀ j l*pd k (fun x=>qh0 x l) qiB:=by
   intro k j;have hE:(fun x=>qiC x j)=fun x=>∑ l:Fin 4,(qgQ qiA)ᵀ j l*qh0 x l:=by ext x;simp[qiC,Matrix.mulVec,dotProduct]
   rw[hE,qhY Finset.univ k (fun l x=>(qgQ qiA)ᵀ j l*qh0 x l) (fun l _=>dK.mul (hfj l)) qiB]
   refine sG rfl fun l _=>qff k _ (hfj l) qiB
  ext i k;rw[hjL k i]
  fin_cases i<;>fin_cases k <;>
   simp[qhB,hsD,hoU,qgQ,qiA,f4]<;>norm_num
 change LinearMap.det (fderiv ℝ (fun x=>qhB (qiC x)) qiB).toLinearMap=-(1/2:ℝ);rw[<- LinearMap.det_toMatrix',hJ,mD3];simp;norm_num
lemma qw {q:(Fin 2->ℂ)->Fin 4->ℝ}
    (h9:∀ z,normSq (z 0)+normSq (z 1)=1 → ∀ i:Fin 4,ContDiffAt ℝ ∞ (fun w=>q w i) z)
    (hbQ:∀ z,normSq (z 0)+normSq (z 1)=1->∑ i:Fin 4,(q z i)^2=1)
    (hgl:∀ z,normSq (z 0)+normSq (z 1)=1 → q ![qhk 1*z 0,qhk 2*z 1]=q z) :
    ∃ m:ℤ,qip (fun x=>embed4to8 (qgQ (q (qiI x))))=(7*m:ℝ)*(16*pi^2):=by
  let u₀ : (Fin 3->ℝ)->(Fin 3->ℝ):=fun x=>qhB (q (qiI x))
  have hkD:∀ i:Fin 4,ContDiff ℝ ∞ (fun x=>q (qiI x) i):=fun i =>
    dA.mpr fun x=>(h9 (qiI x) (qfS x) i).comp x qeD.contDiffAt
  have hu₀_cd:ContDiff ℝ ∞ u₀:=by rw[dP];intro i;fin_cases i<;>exact hkD _
  rcases qb hu₀_cd qhi with ⟨vh,hv₀_B,hv₀_reg⟩;let vi:Fin 4->ℝ:=qiN vh
  have hv₀_sq : ∑ i:Fin 3,(vh i)^2 < 1/64:=by
    have : ∑ i:Fin 3,(vh i)^2 < (1/8:ℝ)^2:=hv₀_B;linarith
  have hq₀_norm : ∑ i:Fin 4,(vi i)^2=1:=qf2 (by linarith);have hq₀_pos:0 < vi 0:=sP.mpr (by linarith);let q':(Fin 2->ℂ)->Fin 4->ℝ:=fun z=>(qgQ vi)ᵀ.mulVec (q z)
  have hlG:∀ z,normSq (z 0)+normSq (z 1)=1 →
      ∀ i:Fin 4,ContDiffAt ℝ ∞ (fun w=>q' w i) z:=fun z hz i=>by
    have hE:(fun w=>q' w i)=fun w=>∑ l:Fin 4,(qgQ vi)ᵀ i l*q w l:=by ext w;simp[q',Matrix.mulVec,dotProduct]
    rw[hE];exact cSum fun l _=>aK.mul (h9 z hz l)
  have hgA:∀ i:Fin 4,ContDiff ℝ ∞ (fun x=>q' (qiI x) i):=fun i =>
    dA.mpr fun x=>(hlG (qiI x) (qfS x) i).comp x qeD.contDiffAt
  have hgp:∀ z,normSq (z 0)+normSq (z 1)=1->∑ i:Fin 4,(q' z i)^2=1:=
    fun z hz=>qbu hq₀_norm (hbQ z hz)
  have hme:∀ z,normSq (z 0)+normSq (z 1)=1 →
      q' ![qhk 1*z 0,qhk 2*z 1]=q' z:=fun z hz=>by simp[q',hgl z hz]
  have hit:qip (fun x=>embed4to8 (qgQ (q' (qiI x)))) = qip (fun x=>embed4to8 (qgQ (q (qiI x)))):=by
    have hE:(fun x=>embed4to8 (qgQ (q' (qiI x)))) = fun x=>embed4to8 (qgQ vi)ᵀ*embed4to8 (qgQ (q (qiI x))):=by
      funext x
      rw[<- qeE,<- qbN]
    rw[hE];have hrq:(embed4to8 (qgQ vi)ᵀ)ᵀ*embed4to8 (qgQ vi)ᵀ=1:=by rw[qbF,m2T,<- qeE,qb3 (qd0 hq₀_norm),qeF]
    have hii:SmoothMat (fun x=>embed4to8 (qgQ (q (qiI x)))):=fun r c=>by
      by_cases hr:r.val < 4<;>by_cases hc:c.val < 4 <;>
        simp only[embed4to8,hr,hc,↓reduceDIte]
      {exact qb5 hkD ⟨r.val,hr⟩ ⟨c.val,hc⟩}
      {exact dK}
      {exact dK}
      {exact dK}
    exact qbk _ hrq hii
  let u':(Fin 3->ℝ)->(Fin 3->ℝ):=fun x=>qhB (q' (qiI x));have heM:ContDiff ℝ ∞ u':=by rw[dP];intro i;fin_cases i<;>exact hgA _
  let hbI:(Fin 3->ℝ)->ℝ:=fun x=>2*(1-q' (qiI x) 0);have hfF:Continuous hbI:=cK.mul (cK.sub (hgA 0).continuous)
  have hlh:∀ x∈qh7,0<=hbI x:=fun x _=>by
    have hn:=hgp (qiI x) (qfS x);simp only[f4] at hn
    have:q' (qiI x) 0<=1:=by nlinarith [sq_nonneg (q' (qiI x) 1),sq_nonneg (q' (qiI x) 2),sq_nonneg (q' (qiI x) 3)]
    dsimp[hbI];linarith
  have hbV:∀ x,hbI x=0 →
      q (qiI x)=vi/\u' x=0/\(fderiv ℝ u' x).det≠0/\∀ p∈qhi,x p.1≠p.2:=by
    intro x h0;have hjF:q' (qiI x)=![1,0,0,0]:=(qeb (hgp (qiI x) (qfS x))).mp h0
    have hhu:q (qiI x)=vi:=by
      have h1:=gA (fun v=>(qgQ vi).mulVec v) hjF;have hL:=qb3 (qd0 hq₀_norm);simp only[q',mVV,hL,m1V] at h1;rw[h1];ext i;fin_cases i<;>simp[qgQ,Matrix.mulVec,dotProduct,f4]
    have hfS:u₀ x=vh:=by simp[u₀,hhu,vi,qfs]
    rcases hv₀_reg x hfS with ⟨hdZ,hav⟩;have hjl:u' x=0:=by ext i;fin_cases i<;>simp[u',qhB,hjF]
    let ψ : (Fin 3->ℝ)->(Fin 3->ℝ):=fun v=>qhB ((qgQ vi)ᵀ.mulVec (qiN v));let ψinv:(Fin 3->ℝ)->(Fin 3->ℝ):=fun w=>qhB ((qgQ vi).mulVec (qiN w));have hv₀_B2:vh∈B3 (1/2):=by change ∑ i:Fin 3,(vh i)^2 < (1/2:ℝ)^2;linarith
    have hψ_cd:ContDiffAt ℝ ∞ ψ vh:=by
      rw[contDiffAt_pi];intro i
      have hm:∀ r:Fin 4,ContDiffAt ℝ ∞ (fun w=>(qgQ vi)ᵀ.mulVec (qiN w) r) vh:=fun r=>by
        have hE:(fun w=>(qgQ vi)ᵀ.mulVec (qiN w) r) = fun w=>∑ l:Fin 4,(qgQ vi)ᵀ r l*qiN w l:=by ext w;simp[Matrix.mulVec,dotProduct]
        rw[hE];exact cSum fun l _=>aK.mul (qdG hv₀_B2 l)
      fin_cases i<;>exact hm _
    have hψinv_cd:ContDiffAt ℝ ∞ ψinv 0:=by
      rw[contDiffAt_pi];intro i
      have hm:∀ r:Fin 4,ContDiffAt ℝ ∞ (fun w=>(qgQ vi).mulVec (qiN w) r) 0:=fun r=>by
        have hE:(fun w=>(qgQ vi).mulVec (qiN w) r) = fun w=>∑ l:Fin 4,qgQ vi r l*qiN w l:=by ext w;simp[Matrix.mulVec,dotProduct]
        rw[hE];exact cSum fun l _=>aK.mul (qdG (qfZ (by norm_num)) l)
      fin_cases i<;>exact hm _
    have hmE:(qgQ vi)ᵀ.mulVec vi=![1,0,0,0]:=by
      calc (qgQ vi)ᵀ.mulVec vi=(qgQ vi)ᵀ.mulVec (q (qiI x)):=by rw[hhu]
        _=![1,0,0,0]:=hjF
    have hψ_v0 : ψ vh=0:=by ext i;fin_cases i<;>simp[ψ,qhB,vi,hmE]
    have hψ_left:(ψinv ∘ ψ) =ᶠ[𝓝 vh] id:=by
      have hrt:0 < ((qgQ vi)ᵀ.mulVec (qiN vh)) 0:=by simp[vi,hmE]
      have hc0:ContinuousAt (fun v=>((qgQ vi)ᵀ.mulVec (qiN v)) 0) vh:=by
        have hE:(fun v=>((qgQ vi)ᵀ.mulVec (qiN v)) 0) = fun v=>∑ l:Fin 4,(qgQ vi)ᵀ 0 l*qiN v l:=by ext v;simp[Matrix.mulVec,dotProduct]
        rw[hE];exact (cSum fun l _=>aK.mul (qdG hv₀_B2 l)).continuousAt
      filter_upwards [(qgZ (1/2)).mem_nhds hv₀_B2,hc0.eventually (isOpen_Ioi.mem_nhds hrt)] with v hvB hvpos
      have hqn : ∑ i:Fin 4,(qiN v i)^2=1:=qf2 (by
        have : ∑ i:Fin 3,(v i)^2 < (1/2:ℝ)^2:=hvB;linarith)
      have hmn : ∑ i:Fin 4,((qgQ vi)ᵀ.mulVec (qiN v) i)^2=1:=
        qbu hq₀_norm hqn
      have hvi:qiN (ψ v)=(qgQ vi)ᵀ.mulVec (qiN v):=qft hmn (le_of_lt hvpos);simp only[Function.comp_apply,ψinv,hvi,mVV,qb3 (qd0 hq₀_norm),m1V,qfs,id_eq]
    have hdet_ψ : (fderiv ℝ ψ vh).det≠0:=by
      have hψinv_at:HasFDerivAt ψinv (fderiv ℝ ψinv 0) (ψ vh):=by rw[hψ_v0];exact (hψinv_cd.differentiableAt (by simp)).hasFDerivAt
      have hbh:=hψinv_at.comp vh (hψ_cd.differentiableAt (by simp)).hasFDerivAt;have hid:fderiv ℝ (ψinv ∘ ψ) vh=ContinuousLinearMap.id ℝ (Fin 3->ℝ):=by rw[hψ_left.fderiv_eq];exact fderiv_id
      have hbb:(fderiv ℝ ψinv 0).comp (fderiv ℝ ψ vh)=ContinuousLinearMap.id ℝ (Fin 3->ℝ):=by rw[<- hbh.fderiv,hid]
      have hgB:(fderiv ℝ ψinv 0).det*(fderiv ℝ ψ vh).det=1:=by
        have:=gA ContinuousLinearMap.det hbb
        simpa[ContinuousLinearMap.det] using this
      intro h0';rw[h0',mul_zero] at hgB;norm_num at hgB
    have hiw:u' =ᶠ[𝓝 x] fun y=>ψ (u₀ y):=by
      have hX:0 < q (qiI x) 0:=by rw[hhu];exact hq₀_pos
      filter_upwards [(hkD 0).continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds hX)] with y hy;have hqy:qiN (u₀ y)=q (qiI y):=qft (hbQ (qiI y) (qfS y)) (le_of_lt hy);simp[u',ψ,q',hqy]
    have hcomp_u':fderiv ℝ u' x=(fderiv ℝ ψ vh).comp (fderiv ℝ u₀ x):=by
      rw[hiw.fderiv_eq];have hψ_at:HasFDerivAt ψ (fderiv ℝ ψ vh) (u₀ x):=by rw[hfS];exact (hψ_cd.differentiableAt (by simp)).hasFDerivAt
      exact (hψ_at.comp x (hu₀_cd.differentiable (by simp) x).hasFDerivAt).fderiv
    have hdet':(fderiv ℝ u' x).det≠0:=by
      rw[hcomp_u'];change LinearMap.det ((fderiv ℝ ψ vh).toLinearMap.comp (fderiv ℝ u₀ x).toLinearMap)≠0;rw[LinearMap.det_comp];exact mul_ne_zero hdet_ψ hdZ
    exact ⟨hhu,hjl,hdet',hav⟩
  have hgP:{ x∈qh7 | hbI x=0 }.Finite:=
    qe heM hfF (fun x _ h0=>⟨(hbV x h0).2.1,(hbV x h0).2.2.1⟩)
  let S:Finset (Fin 3->ℝ):=hgP.toFinset;have hbL:∀ x,x∈S↔x∈qh7/\hbI x=0:=fun x=>hgP.mem_toFinset
  have hdeg_q':=qbq (Φ:=qiz) (F:=fun x=>qgQ (q' (qiI x)))
    (u:=u') (distFn:=hbI) (S:=S)
    (fun v hv=>qde hv)
    (qb5 hgA) heM hfF hlh
    (fun x hx=>qk ((hbL x).mp hx).1 (hbV x ((hbL x).mp hx).2).2.2.2)
    (fun x hx=>⟨fun h0=>(hbL x).mpr ⟨hx,h0⟩,fun hxS=>((hbL x).mp hxS).2⟩)
    (fun x hx=>⟨(hbV x ((hbL x).mp hx).2).2.1,(hbV x ((hbL x).mp hx).2).2.2.1⟩)
    (fun x hx=>by
      have hye:7/8 < q' (qiI x) 0:=by dsimp[hbI] at hx;linarith
      have hn:=hgp (qiI x) (qfS x)
      refine ⟨by rw[qiz,qft hn (by linarith)],?_⟩
      change ∑ i:Fin 3,(u' x i)^2 < (1/2:ℝ)^2;simp[u',qhB,f3];simp only[f4] at hn
      nlinarith)
  rcases hdeg_q' with ⟨rVq,hg9,_,δq,hδq_pos,hδq_lt,hwc⟩
  have hee:∀ i:Fin 4,ContDiff ℝ ∞ (fun x=>qh0 x i):=fun i=>by
    have hp:∀ k:Fin 3,ContDiff ℝ ∞ (fun x:Fin 3->ℝ=>x k):=fun k =>
      (p3 k).contDiff
    fin_cases i
    {exact (rK.comp (hp 0)).mul (rK.comp (hp 1))}
    {exact (rK.comp (hp 0)).mul (rS.comp (hp 1))}
    {exact (rS.comp (hp 0)).mul (rK.comp (hp 2))}
    {exact (rS.comp (hp 0)).mul (rS.comp (hp 2))}
  have heo:∀ i:Fin 4,ContDiff ℝ ∞ (fun x=>qiC x i):=fun i=>by
    have hE:(fun x=>qiC x i)=fun x=>∑ l:Fin 4,(qgQ qiA)ᵀ i l*qh0 x l:=by ext x;simp[qiC,Matrix.mulVec,dotProduct]
    rw[hE];exact dSum fun l _=>dK.mul (hee l)
  have hcJ:∀ x,∑ i:Fin 4,(qiC x i)^2=1:=fun x =>
    qbu qfu (qeG x)
  have hfw:qiB∈qiL:=by
    simp only[qiL,qiB,Set.mem_ofPred_eq,cZ,cO,cW,cH,cL]
    have:=pP;constructor<;>[constructor<;>linarith;constructor<;>constructor<;>linarith]
  have hma:∀ x∈qh7,2*(1-qiC x 0)=0↔x=qiB:=fun x hx=>by
    rw[qeb (hcJ x)];constructor
    {intro h
     have h1:=gA (fun v=>(qgQ qiA).mulVec v) h;simp only[qiC,mVV,qb3 (qd0 qfu),m1V] at h1;have h2:qh0 x=qiA:=by rw[h1];ext i;fin_cases i<;>simp[qgQ,Matrix.mulVec,dotProduct,f4]
     exact (qbO hx).mp h2}
    {rintro rfl;have h2:qh0 qiB=qiA:=(qbO (qcb hfw)).mpr rfl;simp only[qiC,h2];ext i;fin_cases i<;>(simp[qgQ,qiA,Matrix.mulVec,dotProduct,f4];try norm_num)}
  have hiK:=qbq (Φ:=qiz) (F:=fun x=>qgQ (qiC x))
    (u:=fun x=>qhB (qiC x)) (distFn:=fun x=>2*(1-qiC x 0)) (S:={qiB})
    (fun v hv=>qde hv)
    (qb5 heo)
    (by rw[dP];intro i;fin_cases i<;>exact heo _)
    (cK.mul (cK.sub (heo 0).continuous))
    (fun x _=>by
      have hn:=hcJ x;simp only[f4] at hn
      have:qiC x 0<=1:=by nlinarith [sq_nonneg (qiC x 1),sq_nonneg (qiC x 2),sq_nonneg (qiC x 3)]
      linarith)
    (fun x hx=>by rw[fMS.mp hx];exact hfw)
    (fun x hx=>by rw[hma x hx,fMS])
    (fun x hx=>by
      rw[fMS.mp hx]
      refine ⟨?_,by rw[qf];norm_num⟩
      have h0:qiC qiB=![1,0,0,0]:=
        (qeb (hcJ qiB)).mp ((hma qiB (qcb hfw)).mpr rfl)
      ext i;fin_cases i<;>simp[qhB,h0])
    (fun x hx=>by
      have hyb:7/8 < qiC x 0:=by linarith
      have hn:=hcJ x
      refine ⟨by rw[qiz,qft hn (by linarith)],?_⟩
      change ∑ i:Fin 3,(qhB (qiC x) i)^2 < (1/2:ℝ)^2;simp[qhB,f3];simp only[f4] at hn
      nlinarith)
  rcases hiK with ⟨rVt,hdH,_,δt,hδt_pos,_,hiu⟩;let δ : ℝ:=min (min δq δt/2) ((min rVq rVt)^2/4)
  have hδ_pos:0 < δ:=lt_min (half_pos (lt_min hδq_pos hδt_pos))
    (by have:0 < min rVq rVt:=lt_min hg9 hdH;positivity)
  have hδ_le_q:2 * δ <= δq:=by
    have:=min_le_left (min δq δt/2) ((min rVq rVt)^2/4)
    have:=min_le_left δq δt
    linarith
  have hδ_le_t:2 * δ <= δt:=by
    have:=min_le_left (min δq δt/2) ((min rVq rVt)^2/4)
    have:=min_le_right δq δt
    linarith
  have hδ_le_rq:4 * δ <= rVq^2:=by
    have h1 : δ <= (min rVq rVt)^2/4:=min_le_right _ _;have h2:(min rVq rVt)^2<=rVq^2:=sq_le_sq' (by linarith [lt_min hg9 hdH]) (min_le_left _ _);linarith
  have hδ_le_rt:4 * δ <= rVt^2:=by
    have h1 : δ <= (min rVq rVt)^2/4:=min_le_right _ _;have h2:(min rVq rVt)^2<=rVt^2:=sq_le_sq' (by linarith [lt_min hg9 hdH]) (min_le_right _ _);linarith
  let ρ : (Fin 3->ℝ)->ℝ:=fun v=>qh9 δ (sqrt (1 - ∑ i:Fin 3,(v i)^2))
  have hρ_cont:Continuous ρ:=
    (qcI hδ_pos).comp (cQ.comp (cK.sub (continuous_finsetSum _ fun i _=>(cP i).pow 2)))
  have hρ_van:∀ r>0,4 * δ <= r^2->∀ v∈B3 (1/2),v∉B3 r->ρ v=0:=by
    intro r hr h4δ v hvB hvnot;apply qbp hδ_pos;have hge:r^2 <= ∑ i:Fin 3,(v i)^2:=not_lt.mp hvnot;have hle:1 - ∑ i:Fin 3,(v i)^2<=(1-2 * δ)^2:=by nlinarith
    calc sqrt (1 - ∑ i:Fin 3,(v i)^2)
        ≤ sqrt ((1-2 * δ)^2):=Real.sqrt_le_sqrt hle
      _=1-2 * δ:=Real.sqrt_sq (by linarith)
  have hloc_q' : ∫ x in qiL,qh9 δ (q' (qiI x) 0)*qhv (fun y=>qgQ (q' (qiI y))) x = ((∑ x∈S,qhA (fderiv ℝ u' x):ℤ):ℝ) * ∫ v in B3 (1/2),ρ v*qhv qiz v:=by
    refine hwc (fun x=>qh9 δ (q' (qiI x) 0)) ρ
      ((qcI hδ_pos).comp (hgA 0).continuous) hρ_cont ?_ ?_ (hρ_van rVq hg9 hδ_le_rq)
    {intro x _ hdist;apply qbp hδ_pos;dsimp[hbI] at hdist;linarith}
    {intro x _ hdist
     have hhZ:0<=q' (qiI x) 0:=by dsimp[hbI] at hdist;linarith
     have hn:=hgp (qiI x) (qfS x)
     have hZ:q' (qiI x) 0=sqrt (1 - ∑ i:Fin 3,(u' x i)^2):=by
       simp only[u',qhB,f3,cZ,cO,cW,cH,cL];simp only[f4] at hn;rw[show 1-(q' (qiI x) 1^2+q' (qiI x) 2^2+q' (qiI x) 3^2)=q' (qiI x) 0^2 by linarith,Real.sqrt_sq hhZ]
     simp only[ρ,hZ]}
  have ho2:qip (fun x=>embed4to8 (qgQ (q' (qiI x)))) = ∫ x in qiL,qh9 δ (q' (qiI x) 0)*qhv (fun y=>qgQ (q' (qiI y))) x:=
    qt hgA (fun x=>hgp (qiI x) (qfS x))
      (fun x=>by rw[hopf_per1]) (fun x=>by rw[hopf_per2])
      (fun va vb i=>qcj (fun z hz=>hlG z hz i) va vb)
      (fun va vb i=>qbt (fun z hz=>hlG z hz i) va vb) hδ_pos
  have hg0 : ∫ x in qiL,qh9 δ (qiC x 0)*qhv (fun y=>qgQ (qiC y)) x = ((∑ x∈({qiB}:Finset (Fin 3->ℝ)),qhA (fderiv ℝ (fun y=>qhB (qiC y)) x):ℤ):ℝ) * ∫ v in B3 (1/2),ρ v*qhv qiz v:=by
    refine hiu (fun x=>qh9 δ (qiC x 0)) ρ
      ((qcI hδ_pos).comp (heo 0).continuous) hρ_cont ?_ ?_ (hρ_van rVt hdH hδ_le_rt)
    {intro x _ hdist;apply qbp hδ_pos;linarith}
    {intro x _ hdist
     have hhZ:0<=qiC x 0:=by linarith
     have hn:=hcJ x
     have hZ:qiC x 0=sqrt (1 - ∑ i:Fin 3,(qhB (qiC x) i)^2):=by
       simp only[qhB,f3,cZ,cO,cW,cH,cL];simp only[f4] at hn;rw[show 1-(qiC x 1^2+qiC x 2^2+qiC x 3^2)=qiC x 0^2 by linarith,Real.sqrt_sq hhZ]
     simp only[ρ,hZ]}
  have hfo:∀ x,qiC x = (qgQ qiA)ᵀ.mulVec ![(qiI x 0).re,(qiI x 0).im,(qiI x 1).re,(qiI x 1).im]:=fun x=>by
    simp only[qiC,<- qd1]
  have hnX:∀ i:Fin 4,ContDiff ℝ ∞ (fun z:Fin 2->ℂ =>
      ((qgQ qiA)ᵀ.mulVec ![(z 0).re,(z 0).im,(z 1).re,(z 1).im]) i):=by
    have hz0:ContDiff ℝ ∞ (fun w:Fin 2->ℂ=>w 0):=
      (pC 0).contDiff
    have hz1:ContDiff ℝ ∞ (fun w:Fin 2->ℂ=>w 1):=
      (pC 1).contDiff
    have hbh:∀ l:Fin 4,ContDiff ℝ ∞ (fun z:Fin 2->ℂ =>
        (![(z 0).re,(z 0).im,(z 1).re,(z 1).im]:Fin 4->ℝ) l):=fun l=>by
      fin_cases l
      {exact rM.comp hz0}
      {exact iM.comp hz0}
      {exact rM.comp hz1}
      {exact iM.comp hz1}
    intro i;have hE:(fun z:Fin 2->ℂ=>((qgQ qiA)ᵀ.mulVec ![(z 0).re,(z 0).im,(z 1).re,(z 1).im]) i) = fun z=>∑ l:Fin 4,(qgQ qiA)ᵀ i l*![(z 0).re,(z 0).im,(z 1).re,(z 1).im] l:=by ext z;simp[Matrix.mulVec,dotProduct]
    rw[hE];exact dSum fun l _=>dK.mul (hbh l)
  have hj4:qip (fun x=>embed4to8 (qgQ (qiC x))) = ∫ x in qiL,qh9 δ (qiC x 0)*qhv (fun y=>qgQ (qiC y)) x:=
    qt heo hcJ
      (fun x=>by rw[hfo,hfo,hopf_per1])
      (fun x=>by rw[hfo,hfo,hopf_per2])
      (fun va vb i=>by
        have hE:(fun y=>qiC y i)=fun y =>
            ((qgQ qiA)ᵀ.mulVec ![(qiI y 0).re,(qiI y 0).im,(qiI y 1).re,(qiI y 1).im]) i:=
          funext fun y=>gF (hfo y) i
        rw[hE];exact qcj (fun z _=>(hnX i).contDiffAt) va vb)
      (fun va vb i=>by
        have hE:(fun y=>qiC y i)=fun y =>
            ((qgQ qiA)ᵀ.mulVec ![(qiI y 0).re,(qiI y 0).im,(qiI y 1).re,(qiI y 1).im]) i:=
          funext fun y=>gF (hfo y) i
        rw[hE];exact qbt (fun z _=>(hnX i).contDiffAt) va vb) hδ_pos
  have hiQ:qip (fun x=>embed4to8 (qgQ (qiC x)))=16*pi^2:=by
    have hE:(fun x=>embed4to8 (qgQ (qiC x))) = fun x=>embed4to8 (qgQ qiA)ᵀ*embed4to8 (qgQ (qh0 x)):=by
      funext x
      rw[<- qeE,<- qbN];rfl
    rw[hE];have hr7:(embed4to8 (qgQ qiA)ᵀ)ᵀ*embed4to8 (qgQ qiA)ᵀ=1:=by rw[qbF,m2T,<- qeE,qb3 (qd0 qfu),qeF]
    have hlI:SmoothMat (fun x=>embed4to8 (qgQ (qh0 x))):=
      SmoothMat.embed4to8 (qb5 hee)
    rw[qbk _ hr7 hlI,qgr]
  have hld:(∑ x∈({qiB}:Finset (Fin 3->ℝ)),qhA (fderiv ℝ (fun y=>qhB (qiC y)) x):ℤ)=-1:=by
    simp only[Finset.sum_singleton,qhA,qf];norm_num
  have hhJ : ∫ v in B3 (1/2),ρ v*qhv qiz v=-(16*pi^2):=by
    rw[<- hj4,hiQ,hld] at hg0;push_cast at hg0;linarith
  have hh7:(7:ℤ) ∣ ∑ x∈S,qhA (fderiv ℝ u' x):=by
    refine qD S qic (fun x=>qhA (fderiv ℝ u' x)) ?_ ?_ ?_ ?_
    {intro x hx
     rcases (hbL x).mp hx with ⟨hxQ,hx0⟩;have hav:=(hbV x hx0).2.2.2;have hj6:=qdd hxQ hav;have hd0:hbI (qic x)=0:=by simpa[hbI,qf1,hme (qiI x) (qfS x)] using hx0
     exact (hbL _).mpr ⟨hj6.1,hd0⟩}
    {intro x hx
     rcases (hbL x).mp hx with ⟨_,hx0⟩;rcases qba (hbV x hx0).2.2.2 with ⟨c,hc⟩;have hxc:qic x=x+c:=hc.self_of_nhds
     have hlq:∀ y,u' (qic y)=u' y:=fun y=>by
       simp only[u',qf1,hme (qiI y) (qfS y)]
     have hev:u' =ᶠ[𝓝 x] u' ∘ fun y=>y+c:=by
       filter_upwards [hc] with y hy;simp only[Function.comp_apply,<- hy,hlq y]
     have hfd:fderiv ℝ u' x=fderiv ℝ u' (qic x):=by
       rw[hev.fderiv_eq,hxc]
       have hcN:HasFDerivAt (fun y:Fin 3->ℝ=>y+c) (ContinuousLinearMap.id ℝ (Fin 3->ℝ)) x:=
         (hasFDerivAt_id x).add_const c
       have hbh:=(heM.differentiable (by simp) (x+c)).hasFDerivAt.comp x hcN;simpa using hbh.fderiv
     rw[hfd]}
    {intro x hx;rcases (hbL x).mp hx with ⟨hxQ,hx0⟩;exact (qbs hxQ (hbV x hx0).2.2.2).1}
    {intro x hx k hk0 hk7;rcases (hbL x).mp hx with ⟨hxQ,hx0⟩;exact (qbs hxQ (hbV x hx0).2.2.2).2 k hk0 hk7}
  rcases hh7 with ⟨m,hm⟩
  refine ⟨-m,?_⟩
  rw[<- hit,ho2,hloc_q',hhJ,hm];push_cast;ring
lemma qeP (A B:Mat 3):qgR (A*B)=qgR A*qgR B:=by
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[qgR,mA,f3,f8]
lemma qbP (A:Mat 3):(qgR A)ᵀ=qgR Aᵀ:=by ext i j;fin_cases i<;>fin_cases j<;>simp[qgR]
lemma qeQ:qgR 1=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[qgR]
lemma qbQ {F:(Fin 3->ℝ)->Mat 3} (hF:SmoothMat F) :
 SmoothMat (fun x=>qgR (F x)):=by
 intro r c
 by_cases hr:1<=r.val/\r.val < 4
 {by_cases hc:1<=c.val/\c.val < 4
  {have hE:(fun x=>qgR (F x) r c)=fun x=>F x ⟨r.val-1,by omega⟩ ⟨c.val-1,by omega⟩:=
    funext fun x=>by simp only[qgR,dif_pos hr,dif_pos hc]
   rw[hE];exact hF _ _}
  {have hE:(fun x=>qgR (F x) r c)=fun _=>0:=
    funext fun x=>by simp only[qgR,dif_pos hr,dif_neg hc]
   rw[hE];exact dK}}
 {have hE:(fun x=>qgR (F x) r c)=fun _=>if r=c then 1 else 0:=
   funext fun x=>by simp only[qgR,dif_neg hr]
  rw[hE];exact dK}
noncomputable def qiO (v:Fin 3->ℝ):Mat 3:=
 (1:Mat 3)+qiy v+(1+sqrt (1 - ∑ i:Fin 3,(v i)^2))⁻¹•(qiy v*qiy v)
lemma qeR (v:Fin 3->ℝ):qhh (qiO v)=v:=by
 ext i;fin_cases i <;>
  simp[qhh,qiO,qiy,f3]<;>ring
lemma qeS {R:Mat 3} (hO:Rᵀ*R=1) (hD:R.det=1) (htr:1<=R.trace) :
 qiO (qhh R)=R:=by
 have hkn:=qdc hO hD;have h4K:=qeO hO hD;rw[two_smul] at h4K;have h2K:=qW R;have h1m:1 - ∑ i:Fin 3,(qhh R i)^2=((R.trace-1)/2)^2:=by linarith
 have hZ:sqrt (1 - ∑ i:Fin 3,(qhh R i)^2)=(R.trace-1)/2:=by rw[h1m,Real.sqrt_sq (by linarith)]
 have hrZ:1+sqrt (1 - ∑ i:Fin 3,(qhh R i)^2)=(R.trace+1)/2:=by rw[hZ];ring
 have hwO:0 < R.trace+1:=by linarith
 ext i j;have hpl:=gF (gF h4K i) j;have hxr:=gF (gF h2K i) j;simp only[qiO,hrZ,mD,mS,mM,smul_eq_mul,nsmul_eq_mul,Nat.cast_ofNat] at hpl hxr ⊢;field_simp [hwO.ne'];nlinarith
lemma qg0 {v:Fin 3->ℝ} (hv : ∑ i:Fin 3,(v i)^2 < 1) :
 (qiO v)ᵀ*qiO v=1:=by
 set K:Mat 3:=qiy v;set s:ℝ:=sqrt (1 - ∑ i:Fin 3,(v i)^2);set c:ℝ:=(1+s)⁻¹;set r2:ℝ:=v 0^2+v 1^2+v 2^2;have hsB:0<=s:=sN _;have hs1:1+s≠0:=by linarith
 have hub:s^2=1-r2:=by simpa[s,r2,f3] using sQ (show 0<=1 - ∑ i:Fin 3,(v i)^2 by linarith)
 have hKT:Kᵀ=-K:=by ext i j;fin_cases i<;>fin_cases j<;>simp[K,qiy]
 have htn:(K*K)ᵀ=K*K:=by rw[mX,hKT,neg_mul_neg]
 have hK3:K*(K*K)=(-r2)•K:=by
  ext i j;fin_cases i<;>fin_cases j <;>
   simp[K,qiy,r2,mA,f3]<;>ring
 have hK3':(K*K)*K=(-r2)•K:=by rw[mC,hK3]
 have hK4:(K*K)*(K*K)=(-r2)•(K*K):=by rw[mC,hK3,mMS]
 have hvq:2*c-1-c^2*r2=0:=by dsimp[c];field_simp [hs1];nlinarith
 have hRT:(qiO v)ᵀ=(1:Mat 3)-K+c•(K*K):=by
  change ((1:Mat 3)+K+c•(K*K))ᵀ=_;rw[Matrix.transpose_add,Matrix.transpose_add,Matrix.transpose_one,hKT,Matrix.transpose_smul,htn,<- sub_eq_add_neg]
 rw[hRT];change ((1:Mat 3)-K+c•(K*K))*((1:Mat 3)+K+c•(K*K))=1
 have hbN:((1:Mat 3)-K+c•(K*K))*((1:Mat 3)+K+c•(K*K)) = (1:Mat 3)+(2*c-1-c^2*r2)•(K*K):=by
  simp only[add_mul,sub_mul,mul_add,m1L,m1R,mSM,mMS,smul_smul,hK3,hK3',hK4];ext i j;simp only[mD,mS,mM,smul_eq_mul];ring
 rw[hbN,hvq,zero_smul,add_zero]
lemma qgt {v:Fin 3->ℝ} (hv : ∑ i:Fin 3,(v i)^2<=1) :
 (qiO v).trace=1+2*sqrt (1 - ∑ i:Fin 3,(v i)^2):=by
 set s:=sqrt (1 - ∑ i:Fin 3,(v i)^2);have hsB:0<=s:=sN _;have hs1:1+s≠0:=by linarith
 have hub:s^2=1-(v 0^2+v 1^2+v 2^2):=by simpa[s,f3] using sQ (show 0<=1 - ∑ i:Fin 3,(v i)^2 by linarith)
 have hK2:(qiy v*qiy v).trace=-2*(v 0^2+v 1^2+v 2^2):=by simpa[sq] using qdF v v
 have hK1:(qiy v).trace=0:=by simp[qiy,Matrix.trace,Matrix.diag,f3]
 simp only[qiO,mTA,mTM,mTO,hK1,hK2,Fintype.card_fin,Nat.cast_ofNat,smul_eq_mul];change 3+0+(1+s)⁻¹ * (-2*(v 0^2+v 1^2+v 2^2))=1+2*s;field_simp [hs1];nlinarith
lemma qdH {v:Fin 3->ℝ} (hv:v∈B3 (1/2)) (r c:Fin 3) :
 ContDiffAt ℝ ∞ (fun w=>qiO w r c) v:=by
 have hhV:0 < 1 - ∑ i:Fin 3,(v i)^2:=by have : ∑ i:Fin 3,(v i)^2 < (1/2:ℝ)^2:=hv;linarith
 have hjA:ContDiff ℝ ∞ (fun w:Fin 3->ℝ=>1 - ∑ i:Fin 3,(w i)^2):=
  dK.sub (dSum fun i _ =>
   ((p3 i).contDiff).pow 2)
 have hol:ContDiffAt ℝ ∞ (fun w:Fin 3->ℝ=>sqrt (1 - ∑ i:Fin 3,(w i)^2)) v:=
  (rAS (ne_of_gt hhV)).comp v hjA.contDiffAt
 have htU:1+sqrt (1 - ∑ i:Fin 3,(v i)^2)≠0:=by linarith [sN (1 - ∑ i:Fin 3,(v i)^2)]
 have hlb:ContDiffAt ℝ ∞ (fun w:Fin 3->ℝ=>(1+sqrt (1 - ∑ i:Fin 3,(w i)^2))⁻¹) v:=
  (aK.add hol).inv htU
 have hlm:∀ i j:Fin 3,ContDiff ℝ ∞ (fun w:Fin 3->ℝ=>qiy w i j):=fun i j=>by
  have hp:∀ k:Fin 3,ContDiff ℝ ∞ (fun w:Fin 3->ℝ=>w k):=fun k =>
   (p3 k).contDiff
  fin_cases i<;>fin_cases j <;>
   first | exact dK | exact hp _ | exact (hp _).neg
 have htI:ContDiff ℝ ∞ (fun w:Fin 3->ℝ=>(qiy w*qiy w) r c):=by
  have hE:(fun w:Fin 3->ℝ=>(qiy w*qiy w) r c) = fun w=>∑ l:Fin 3,qiy w r l*qiy w l c:=by ext w;simp[mA]
  rw[hE];exact dSum fun l _=>(hlm r l).mul (hlm l c)
 have hE:(fun w=>qiO w r c)=fun w =>
  (1:Mat 3) r c+qiy w r c+(1+sqrt (1 - ∑ i:Fin 3,(w i)^2))⁻¹ * (qiy w*qiy w) r c:=by
  ext w;simp[qiO]
 rw[hE];exact (aK.add (hlm r c).contDiffAt).add (hlb.mul htI.contDiffAt)
lemma qhj {v:Fin 3->ℝ} (hv : ∑ i:Fin 3,(v i)^2 < 1) :
 (qiO v).det=1:=by
 let γ : ℝ->ℝ:=fun t=>(qiO (t•v)).det
 have hZ:∀ t∈Icc (0:ℝ) 1,∑ i:Fin 3,((t•v) i)^2 < 1:=by
  intro t ht;have ht2:t^2<=1:=by nlinarith [ht.1,ht.2]
  have hE : ∑ i:Fin 3,((t•v) i)^2=t^2 * ∑ i:Fin 3,(v i)^2:=by simp[fML,mul_pow]
  rw[hE];have hnn:0 <= ∑ i:Fin 3,(v i)^2:=Finset.sum_nonneg fun i _=>sq_nonneg _;nlinarith
 have hmF:∀ t∈Icc (0:ℝ) 1,(γ t)^2=1:=fun t ht=>by
  have hO:=qg0 (hZ t ht);have hd:=gA Matrix.det hO;rw[mDM,mDT,Matrix.det_one] at hd;dsimp[γ];nlinarith
 have hb3:∀ r c:Fin 3,ContinuousOn (fun t:ℝ=>qiO (t•v) r c) (Icc 0 1):=by
  intro r c
  have h1:ContinuousOn (fun t:ℝ=>(1+sqrt (1 - ∑ i:Fin 3,((t•v) i)^2))⁻¹) (Icc 0 1):=by
   refine (cK.add (cQ.comp (cK.sub (continuous_finsetSum _ fun i _=>(cI.mul cK).pow 2)))).continuousOn.inv₀ ?_
   intro t _;change 1+sqrt (1 - ∑ i:Fin 3,(t*v i)^2)≠0;exact ne_of_gt (by linarith [sN (1 - ∑ i:Fin 3,(t*v i)^2)])
  have hsk:∀ i j:Fin 3,Continuous (fun t:ℝ=>qiy (t•v) i j):=fun i j=>by
   fin_cases i<;>fin_cases j <;>
    simp[qiy] <;>
    first | exact cK | exact cI.mul cK | exact (cI.mul cK).neg
  have hxA:Continuous (fun t:ℝ=>(qiy (t•v)*qiy (t•v)) r c):=by
   have hE:(fun t:ℝ=>(qiy (t•v)*qiy (t•v)) r c) = fun t=>∑ l:Fin 3,qiy (t•v) r l*qiy (t•v) l c:=by ext t;simp[mA]
   rw[hE];exact continuous_finsetSum _ fun l _=>(hsk r l).mul (hsk l c)
  have hE:(fun t:ℝ=>qiO (t•v) r c)=fun t =>
   (1:Mat 3) r c+qiy (t•v) r c + (1+sqrt (1 - ∑ i:Fin 3,((t•v) i)^2))⁻¹ * (qiy (t•v)*qiy (t•v)) r c:=by
   ext t;simp[qiO]
  rw[hE];exact (continuousOn_const.add (hsk r c).continuousOn).add (h1.mul hxA.continuousOn)
 have hγ_cont:ContinuousOn γ (Icc 0 1):=by
  have hE : γ = fun t =>
   qiO (t•v) 0 0*qiO (t•v) 1 1*qiO (t•v) 2 2 -
   qiO (t•v) 0 0*qiO (t•v) 1 2*qiO (t•v) 2 1 -
   qiO (t•v) 0 1*qiO (t•v) 1 0*qiO (t•v) 2 2 +
   qiO (t•v) 0 1*qiO (t•v) 1 2*qiO (t•v) 2 0 +
   qiO (t•v) 0 2*qiO (t•v) 1 0*qiO (t•v) 2 1 -
   qiO (t•v) 0 2*qiO (t•v) 1 1*qiO (t•v) 2 0:=by
   ext t;simp only[γ,mD3]
  rw[hE]
  exact ((((((hb3 0 0).mul (hb3 1 1)).mul (hb3 2 2)).sub (((hb3 0 0).mul (hb3 1 2)).mul (hb3 2 1))).sub (((hb3 0 1).mul (hb3 1 0)).mul (hb3 2 2))).add (((hb3 0 1).mul (hb3 1 2)).mul (hb3 2 0))).add
   (((hb3 0 2).mul (hb3 1 0)).mul (hb3 2 1)) |>.sub
   (((hb3 0 2).mul (hb3 1 1)).mul (hb3 2 0))
 have hγ0 : γ 0=1:=by
  have h0:qiO 0=1:=by ext i j;fin_cases i<;>fin_cases j<;>simp[qiO,qiy]
  simp[γ,h0]
 have hγ1_or : γ 1=1\/γ 1=-1:=by
  have h1:=hmF 1 ⟨zero_le_one,le_refl 1⟩
  have:(γ 1-1)*(γ 1+1)=0:=by nlinarith
  rcases mul_eq_zero.mp this with h | h<;>[left;right]<;>linarith
 rcases hγ1_or with h1 | hm1
 {simpa[γ] using h1}
 {exfalso
  have hbD:(0:ℝ)∈γ '' Icc 0 1:=by
   have hik:=isPreconnected_Icc.image γ hγ_cont;have hlB:(1:ℝ)∈γ '' Icc 0 1:=⟨0,⟨le_refl 0,zero_le_one⟩,hγ0⟩;have ho4:(-1:ℝ)∈γ '' Icc 0 1:=⟨1,⟨zero_le_one,le_refl 1⟩,hm1⟩;exact hik.Icc_subset ho4 hlB ⟨by norm_num,by norm_num⟩
  rcases hbD with ⟨t,ht,ht0⟩
  have:=hmF t ht
  rw[ht0] at this;norm_num at this}
lemma qec {R:Mat 3} (hO:Rᵀ*R=1) :
 3-R.trace=0↔R=1:=by
 constructor
 {intro h0
  have hbv : ∑ i:Fin 3,∑ j:Fin 3,(R i j-(1:Mat 3) i j)^2=2*(3-R.trace):=by
   have hZ : ∑ i:Fin 3,∑ j:Fin 3,(R i j)^2=3:=by
    have htr:=gA Matrix.trace hO;simp only[mTO,Fintype.card_fin,Nat.cast_ofNat] at htr;rw[<- htr];simp only[Matrix.trace,Matrix.diag,mA,mT,f3,sq];ring
   simp only[Matrix.trace,Matrix.diag,mO,f3,Fin.isValue,Fin.reduceEq,↓reduceIte] at hZ ⊢;linarith
  rw[h0,mul_zero] at hbv
  have hqE:∀ i j:Fin 3,R i j-(1:Mat 3) i j=0:=by
   intro i j
   have hhy:(R i j-(1:Mat 3) i j)^2 <= ∑ k:Fin 3,(R i k-(1:Mat 3) i k)^2:=
    sL (f:=fun k:Fin 3=>(R i k-(1:Mat 3) i k)^2) (fun k _=>sq_nonneg _) (mU j)
   have hxM : ∑ k:Fin 3,(R i k-(1:Mat 3) i k)^2 ≤ ∑ l:Fin 3,∑ k:Fin 3,(R l k-(1:Mat 3) l k)^2:=
    sL (f:=fun l:Fin 3=>∑ k:Fin 3,(R l k-(1:Mat 3) l k)^2)
     (fun l _=>Finset.sum_nonneg fun k _=>sq_nonneg _) (mU i)
   have hqR:(R i j-(1:Mat 3) i j)^2=0:=le_antisymm (by linarith) (sq_nonneg _);exact sq_eq_zero_iff.mp hqR
  ext i j;linarith [hqE i j]}
 {rintro rfl;simp[mTO]}
lemma qfv {q:Fin 4->ℝ} (hq : ∑ i:Fin 4,(q i)^2=1) :
 (qhw q)ᵀ*qhw q=1:=by
 have h1:(qgR (qhw q))ᵀ*qgR (qhw q)=1:=by rw[qd hq,qbF,<- qeE,mX,mC,<- mC (qgQ q)ᵀ,qd0 hq,m1L,qdx (by simpa[qiq,f4] using hq),qeF]
 rw[qbP,<- qeP] at h1;ext i j;have hij:=gF (gF h1 ⟨i.val+1,by omega⟩) ⟨j.val+1,by omega⟩;have hi:1<=i.val+1/\i.val+1 < 4:=⟨by omega,by omega⟩;have hj:1<=j.val+1/\j.val+1 < 4:=⟨by omega,by omega⟩;simp only[qgR,dif_pos hi,dif_pos hj,mO,Fin.ext_iff] at hij;simpa[mO,Fin.ext_iff] using hij
lemma qf3 {q:Fin 4->ℝ} (hq : ∑ i:Fin 4,(q i)^2=1) :
 (qhw q).det=1:=by
 have h1:(qgR (qhw q)).det=1:=by
  rw[qd hq,qeL,mDM,qbo hq]
  have hr4:(qgq (qiq q)).det=1:=by
   have hJ:qiJ=embed4to8 !![1,0,0,0;0,-1,0,0;0,0,-1,0;0,0,0,-1]:=by ext i j;fin_cases i<;>fin_cases j<;>simp[qiJ,embed4to8]
   have hkL:=qg q;have heL:=gA Matrix.det hkL
   have hus:qiJ.det=-1:=by
    rw[hJ,qeL,Matrix.det_succ_row_zero];simp[f4,mD3,Matrix.submatrix_apply,Fin.succAbove]
   rw[mDM,mDM,hus,qeL,qeL,qbo hq] at heL;linarith
  rw[hr4,mul_one]
 rw[qeM] at h1;exact h1
lemma qdf (p r:Fin 4->ℝ) :
 qhw ((qgQ p)ᵀ.mulVec r)=(qhw p)ᵀ*qhw r:=by
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[qhw,qgQ,qgq,qiq,Matrix.mulVec,dotProduct,mA,mT,f4,f3]<;>ring
lemma qf4 (q:Fin 4->ℝ):qhw (-q)=qhw q:=by
 ext i j
 fin_cases i<;>fin_cases j <;>
  simp[qhw,qgQ,qgq,qiq,mA,f4]
lemma qeT {q:Fin 4->ℝ} (hq : ∑ i:Fin 4,(q i)^2=1) :
 (qhw q).trace=4*(q 0)^2-1:=by
 simp only[f4] at hq;simp[qhw,qgQ,qgq,qiq,Matrix.trace,Matrix.diag,mA,f4,f3];nlinarith
lemma qdg (q:Fin 4->ℝ) :
 qhh (qhw q)=(2*q 0)•qhB q:=by
 ext i;fin_cases i <;>
  simp[qhh,qhw,qhB,qgQ,qgq,qiq,mA,f4]<;>ring
noncomputable def qid:Fin 3->ℝ:=![pi/4,5*pi/4,5*pi/4]
noncomputable def qiD (x:Fin 3->ℝ):Mat 3:=qhw (qiC x)
lemma qN {x:Fin 3->ℝ} (hx:x∈qh7) :
 qh0 x=-qiA↔x=qid:=by
 constructor
 {intro hE
  have h0:cos (x 0)*cos (x 1)=-(1/2):=by have:=gF hE 0;simpa[qh0,qiA] using this
  have h1:cos (x 0)*sin (x 1)=-(1/2):=by have:=gF hE 1;simpa[qh0,qiA] using this
  have h2:sin (x 0)*cos (x 2)=-(1/2):=by have:=gF hE 2;simpa[qh0,qiA] using this
  have h3:sin (x 0)*sin (x 2)=-(1/2):=by have:=gF hE 3;simpa[qh0,qiA] using this
  have hlu:cos (x 0)^2=1/2:=by have hof:=cQ2 (x 1);nlinarith
  have hsS:0<=cos (x 0):=Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1.1,pP],hx.1.2⟩
  have hc0:cos (x 0)=sqrt 2/2:=by
   have:cos (x 0)^2=(sqrt 2/2)^2:=by rw[hlu,div_pow,sQ (by norm_num)];norm_num
   nlinarith [sN 2]
  have hx0:x 0=pi/4:=by
   rw[<- cF4] at hc0
   exact Real.injOn_cos ⟨hx.1.1,by linarith [hx.1.2,pP]⟩
    ⟨by positivity,by linarith [pP]⟩ hc0
  have hs0:sin (x 0)=sqrt 2/2:=by rw[hx0,sF4]
  have hgU:∀ φ∈Icc (0:ℝ) (2*pi),cos φ = -(sqrt 2/2)->sin φ = -(sqrt 2/2)->φ = 5*pi/4:=by
   intro φ hφ hc hs
   have hgt:pi < φ:=by
    by_contra hle;push Not at hle
    have hsn:0<=sin φ:=Real.sin_nonneg_of_mem_Icc ⟨hφ.1,hle⟩
    have:0 < sqrt 2/2:=by positivity
    linarith
   have htW : φ - pi∈Icc (0:ℝ) pi:=⟨by linarith,by linarith [hφ.2]⟩;have hv6:cos (φ - pi)=cos (pi/4):=by rw[Real.cos_sub_pi,hc,cF4];ring
   have hyc : φ - pi=pi/4:=
    Real.injOn_cos htW ⟨by positivity,by linarith [pP]⟩ hv6
   linarith
  have heS:(sqrt 2/2)*(sqrt 2/2)=1/2:=by have:sqrt 2*sqrt 2=2:=sM (by norm_num);nlinarith
  have hdU:sqrt 2/2≠0:=by positivity
  have hx1:x 1=5*pi/4:=hgU (x 1) hx.2.1
   (mul_left_cancel₀ hdU (by rw[hc0] at h0;linarith))
   (mul_left_cancel₀ hdU (by rw[hc0] at h1;linarith))
  have hx2:x 2=5*pi/4:=hgU (x 2) hx.2.2
   (mul_left_cancel₀ hdU (by rw[hs0] at h2;linarith))
   (mul_left_cancel₀ hdU (by rw[hs0] at h3;linarith))
  ext i;fin_cases i<;>simp[qid,hx0,hx1,hx2]}
 {rintro rfl
  have hc5:cos (5*pi/4)=-(sqrt 2/2):=by rw[show 5*pi/4=pi/4+pi by ring,Real.cos_add_pi,cF4]
  have hs5:sin (5*pi/4)=-(sqrt 2/2):=by rw[show 5*pi/4=pi/4+pi by ring,Real.sin_add_pi,sF4]
  have heS:(sqrt 2/2)*(sqrt 2/2)=1/2:=by have:sqrt 2*sqrt 2=2:=sM (by norm_num);nlinarith
  ext i;fin_cases i <;>
   simp[qh0,qid,qiA,cF4,sF4,hc5,hs5] <;>
   linarith}
lemma qx :
 (fderiv ℝ (fun x=>qhh (qiD x)) qiB).det=-4 ∧
 (fderiv ℝ (fun x=>qhh (qiD x)) qid).det=-4:=by
 have hfj:∀ i:Fin 4,ContDiff ℝ ∞ (fun x=>qh0 x i):=fun i=>by
  have hp:∀ k:Fin 3,ContDiff ℝ ∞ (fun x:Fin 3->ℝ=>x k):=fun k =>
   (p3 k).contDiff
  fin_cases i
  {exact (rK.comp (hp 0)).mul (rK.comp (hp 1))}
  {exact (rK.comp (hp 0)).mul (rS.comp (hp 1))}
  {exact (rS.comp (hp 0)).mul (rK.comp (hp 2))}
  {exact (rS.comp (hp 0)).mul (rS.comp (hp 2))}
 have hf3:∀ j:Fin 4,ContDiff ℝ ∞ (fun x=>qiC x j):=fun j=>by
  have hE:(fun x=>qiC x j)=fun x=>∑ l:Fin 4,(qgQ qiA)ᵀ j l*qh0 x l:=by ext x;simp[qiC,Matrix.mulVec,dotProduct]
  rw[hE];exact dSum fun l _=>dK.mul (hfj l)
 have hnC:ContDiff ℝ ∞ (fun x=>qhB (qiC x)):=by rw[dP];intro i;fin_cases i<;>exact hf3 _
 have hnH:qiC qiB=![1,0,0,0]:=by
  have h2:qh0 qiB=qiA:=by
   ext i;fin_cases i <;>
    simp[qh0,qiB,qiA,cF4,sF4] <;>
    ring_nf<;>norm_num
  simp only[qiC,h2];ext i;fin_cases i<;>(simp[qgQ,qiA,Matrix.mulVec,dotProduct,f4];try norm_num)
 have hte:fderiv ℝ (fun x=>qhh (qiD x)) qiB = (2:ℝ)•fderiv ℝ (fun x=>qhB (qiC x)) qiB:=by
  have hE:(fun x=>qhh (qiD x))=fun x=>(2*qiC x 0)•qhB (qiC x):=
   funext fun x=>qdg (qiC x)
  rw[hE]
  have h1:HasFDerivAt (fun x=>2*qiC x 0) (fderiv ℝ (fun x=>2*qiC x 0) qiB) qiB:=
   ((dK.mul (hf3 0)).differentiable (by simp) qiB).hasFDerivAt
  have h2:HasFDerivAt (fun x=>qhB (qiC x)) (fderiv ℝ (fun x=>qhB (qiC x)) qiB) qiB:=
   (hnC.differentiable (by simp) qiB).hasFDerivAt
  have hsm:HasFDerivAt (fun x=>(2*qiC x 0)•qhB (qiC x)) _ qiB:=h1.smul h2;have hs0:qhB (qiC qiB)=0:=by ext i;fin_cases i<;>simp[qhB,hnH]
  have hq0:qiC qiB 0=1:=by simp[hnH]
  rw[hsm.fderiv,hs0,hq0];ext v i;simp
 have hni:(fderiv ℝ (fun x=>qhh (qiD x)) qiB).det=-4:=by
  rw[hte];change LinearMap.det ((2:ℝ)•(fderiv ℝ (fun x=>qhB (qiC x)) qiB).toLinearMap)=-4;rw[LinearMap.det_smul,Module.finrank_fin_fun];change (2:ℝ)^3*(fderiv ℝ (fun x=>qhB (qiC x)) qiB).det=-4;rw[qf];norm_num
 have hrY:∀ y:Fin 3->ℝ,qhh (qiD (y+![0,pi,pi]))=qhh (qiD y):=by
  intro y;have hbO:qh0 (y+![0,pi,pi])=-qh0 y:=by ext i;fin_cases i<;>simp[qh0,Real.cos_add_pi,Real.sin_add_pi]
  have hqn:qiC (y+![0,pi,pi])=-qiC y:=by rw[qiC,hbO,Matrix.mulVec_neg];rfl
  rw[qiD,qiD,hqn,qf4]
 have hvh:fderiv ℝ (fun x=>qhh (qiD x)) qid = fderiv ℝ (fun x=>qhh (qiD x)) qiB:=by
  have hxm:qid=qiB+![0,pi,pi]:=by ext i;fin_cases i<;>simp[qid,qiB]<;>ring
  have hso:ContDiff ℝ ∞ (fun x=>qhh (qiD x)):=by
   have hE:(fun x=>qhh (qiD x))=fun x=>(2*qiC x 0)•qhB (qiC x):=
    funext fun x=>qdg (qiC x)
   rw[hE];exact (dK.mul (hf3 0)).smul hnC
  have hcN:HasFDerivAt (fun y:Fin 3->ℝ=>y+![0,pi,pi])
   (ContinuousLinearMap.id ℝ (Fin 3->ℝ)) qiB:=(hasFDerivAt_id qiB).add_const _
  have hbh:=(hso.differentiable (by simp) (qiB+![0,pi,pi])).hasFDerivAt.comp qiB hcN;have huh:((fun x=>qhh (qiD x)) ∘ fun y=>y+![0,pi,pi]) = fun x=>qhh (qiD x):=funext hrY;rw[huh] at hbh;rw[hxm];simpa using hbh.fderiv.symm
 exact ⟨hni,by rw[hvh,hni]⟩
lemma qy :
    ∃ rVt>0,∃ δt>0,δt < 1/8/\∀ δ > 0,2 * δ <= δt->4 * δ <= rVt^2 →
      ∫ v in B3 (1/2),qhz δ (1+2*sqrt (1 - ∑ i:Fin 3,(v i)^2))*qhv qiO v = -(16*pi^2):=by
  have hee:∀ i:Fin 4,ContDiff ℝ ∞ (fun x=>qh0 x i):=fun i=>by
    have hp:∀ k:Fin 3,ContDiff ℝ ∞ (fun x:Fin 3->ℝ=>x k):=fun k =>
      (p3 k).contDiff
    fin_cases i
    {exact (rK.comp (hp 0)).mul (rK.comp (hp 1))}
    {exact (rK.comp (hp 0)).mul (rS.comp (hp 1))}
    {exact (rS.comp (hp 0)).mul (rK.comp (hp 2))}
    {exact (rS.comp (hp 0)).mul (rS.comp (hp 2))}
  have heo:∀ i:Fin 4,ContDiff ℝ ∞ (fun x=>qiC x i):=fun i=>by
    have hE:(fun x=>qiC x i)=fun x=>∑ l:Fin 4,(qgQ qiA)ᵀ i l*qh0 x l:=by ext x;simp[qiC,Matrix.mulVec,dotProduct]
    rw[hE];exact dSum fun l _=>dK.mul (hee l)
  have hcJ:∀ x,∑ i:Fin 4,(qiC x i)^2=1:=fun x =>
    qbu qfu (qeG x)
  have hdz:SmoothMat qiD:=fun r c=>by
    have hE:(fun x=>qiD x r c) = fun x=>∑ l:Fin 4,qgQ (qiC x) r.succ l*qgq (qiq (qiC x)) l c.succ:=by ext x;simp[qiD,qhw,mA]
    rw[hE]
    exact dSum fun l _ =>
      (qb5 heo r.succ l).mul (qbG (qd2 heo) l c.succ)
  have hf7:∀ x,(qiD x)ᵀ*qiD x=1:=fun x=>qfv (hcJ x);have hil:∀ x,(qiD x).det=1:=fun x=>qf3 (hcJ x)
  have hfw:qiB∈qiL:=by
    simp only[qiL,qiB,Set.mem_ofPred_eq,cZ,cO,cW,cH,cL]
    have:=pP;constructor<;>[constructor<;>linarith;constructor<;>constructor<;>linarith]
  have hmq:qid∈qiL:=by
    simp only[qiL,qid,Set.mem_ofPred_eq,cZ,cO,cW,cH,cL]
    have:=pP;constructor<;>[constructor<;>linarith;constructor<;>constructor<;>linarith]
  have hvC:qiB≠qid:=by
    intro h;have h1:=gF h 1;simp only[qiB,qid,cO,cZ] at h1;linarith [pP]
  have hhQ:∀ x∈qh7,3-(qiD x).trace=0↔x=qiB\/x=qid:=fun x hx=>by
    rw[qiD,qeT (hcJ x)];have hbQ:=hcJ x;simp only[f4] at hbQ;constructor
    {intro h0
     have hyi:qiC x 0^2=1:=by linarith
     have hwW:qiC x 1^2+qiC x 2^2+qiC x 3^2=0:=by linarith
     have h1:qiC x 1=0:=by nlinarith [sq_nonneg (qiC x 1),sq_nonneg (qiC x 2),sq_nonneg (qiC x 3)]
     have h2:qiC x 2=0:=by nlinarith [sq_nonneg (qiC x 1),sq_nonneg (qiC x 2),sq_nonneg (qiC x 3)]
     have h3:qiC x 3=0:=by nlinarith [sq_nonneg (qiC x 1),sq_nonneg (qiC x 2),sq_nonneg (qiC x 3)]
     have hor:qiC x 0=1\/qiC x 0=-1:=by
       have:(qiC x 0-1)*(qiC x 0+1)=0:=by nlinarith
       rcases mul_eq_zero.mp this with h | h<;>[left;right]<;>linarith
     rcases hor with hp1 | hm1
     {left
      have hqe:qiC x=![1,0,0,0]:=by ext i;fin_cases i<;>simp[hp1,h1,h2,h3]
      have hL:=gA (fun v=>(qgQ qiA).mulVec v) hqe;simp only[qiC,mVV,qb3 (qd0 qfu),m1V] at hL;have hi4:qh0 x=qiA:=by rw[hL];ext i;fin_cases i<;>simp[qgQ,Matrix.mulVec,dotProduct,f4]
      exact (qbO hx).mp hi4}
     {right
      have hqe:qiC x=![-1,0,0,0]:=by ext i;fin_cases i<;>simp[hm1,h1,h2,h3]
      have hL:=gA (fun v=>(qgQ qiA).mulVec v) hqe;simp only[qiC,mVV,qb3 (qd0 qfu),m1V] at hL;have hi4:qh0 x=-qiA:=by rw[hL];ext i;fin_cases i<;>simp[qgQ,Matrix.mulVec,dotProduct,f4]
      exact (qN hx).mp hi4}}
    {rintro (rfl | rfl)
     {have h2:qh0 qiB=qiA:=(qbO (qcb hfw)).mpr rfl
      have hq0:qiC qiB 0=1:=by simp[qiC,h2,qgQ,qiA,Matrix.mulVec,dotProduct,f4];norm_num
      rw[hq0];norm_num}
     {have h2:qh0 qid=-qiA:=(qN (qcb hmq)).mpr rfl
      have hq0:qiC qid 0=-1:=by simp[qiC,h2,qgQ,qiA,Matrix.mulVec,dotProduct,f4];norm_num
      rw[hq0];norm_num}}
  let St:Finset (Fin 3->ℝ):={qiB,qid}
  have hiK:=qbq (Φ:=qiO) (F:=qiD)
    (u:=fun x=>qhh (qiD x)) (distFn:=fun x=>3-(qiD x).trace) (S:=St)
    (fun v hv=>qdH hv)
    hdz
    (by
      rw[dP];intro i;fin_cases i
      {exact ((hdz 2 1).sub (hdz 1 2)).div_const 2}
      {exact ((hdz 0 2).sub (hdz 2 0)).div_const 2}
      {exact ((hdz 1 0).sub (hdz 0 1)).div_const 2})
    (cK.sub hdz.trace.continuous)
    (fun x _=>by
      rw[qiD,qeT (hcJ x)];have hn:=hcJ x;simp only[f4] at hn
      nlinarith [sq_nonneg (qiC x 1),sq_nonneg (qiC x 2),sq_nonneg (qiC x 3)])
    (fun x hx=>by
      simp only[St,Finset.mem_insert,fMS] at hx
      rcases hx with rfl | rfl<;>assumption)
    (fun x hx=>by
      rw[hhQ x hx];simp[St])
    (fun x hx=>by
      simp only[St,Finset.mem_insert,fMS] at hx;rcases hx with rfl | rfl
      {refine ⟨?_,by rw[qx.1];norm_num⟩
       have h1:qiD qiB=1:=(qec (hf7 qiB)).mp
         ((hhQ qiB (qcb hfw)).mpr (Or.inl rfl))
       ext i;fin_cases i<;>simp[qhh,h1]}
      {refine ⟨?_,by rw[qx.2];norm_num⟩
       have h1:qiD qid=1:=(qec (hf7 qid)).mp
         ((hhQ qid (qcb hmq)).mpr (Or.inr rfl))
       ext i;fin_cases i<;>simp[qhh,h1]})
    (fun x hx=>by
      have hjo:11/4 < (qiD x).trace:=by linarith
      have hO:=hf7 x;have hD:=hil x
      refine ⟨(qeS hO hD (by linarith)).symm,?_⟩
      have hkn:=qdc hO hD
      have htz:(qiD x).trace<=3:=by
        have hnn:0<=4 * ∑ i:Fin 3,(qhh (qiD x) i)^2:=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>sq_nonneg _)
        nlinarith
      change ∑ i:Fin 3,(qhh (qiD x) i)^2 < (1/2:ℝ)^2
      nlinarith)
  rcases hiK with ⟨rVt,hdH,_,δt,hδt_pos,hδt_lt,hiu⟩
  have hfq:∀ x,qiD x = qhw ((qgQ qiA)ᵀ.mulVec ![(qiI x 0).re,(qiI x 0).im,(qiI x 1).re,(qiI x 1).im]):=fun x=>by
    simp only[qiD,qiC,<- qd1]
  have hm3:∀ r c:Fin 3,ContDiff ℝ ∞ (fun z:Fin 2->ℂ =>
      qhw ((qgQ qiA)ᵀ.mulVec ![(z 0).re,(z 0).im,(z 1).re,(z 1).im]) r c):=by
    have hz0:ContDiff ℝ ∞ (fun w:Fin 2->ℂ=>w 0):=
      (pC 0).contDiff
    have hz1:ContDiff ℝ ∞ (fun w:Fin 2->ℂ=>w 1):=
      (pC 1).contDiff
    have hbh:∀ l:Fin 4,ContDiff ℝ ∞ (fun z:Fin 2->ℂ =>
        (![(z 0).re,(z 0).im,(z 1).re,(z 1).im]:Fin 4->ℝ) l):=fun l=>by
      fin_cases l
      {exact rM.comp hz0}
      {exact iM.comp hz0}
      {exact rM.comp hz1}
      {exact iM.comp hz1}
    have hqC:∀ i:Fin 4,ContDiff ℝ ∞ (fun z:Fin 2->ℂ =>
        ((qgQ qiA)ᵀ.mulVec ![(z 0).re,(z 0).im,(z 1).re,(z 1).im]) i):=fun i=>by
      have hE:(fun z:Fin 2->ℂ=>((qgQ qiA)ᵀ.mulVec ![(z 0).re,(z 0).im,(z 1).re,(z 1).im]) i) = fun z=>∑ l:Fin 4,(qgQ qiA)ᵀ i l*![(z 0).re,(z 0).im,(z 1).re,(z 1).im] l:=by ext z;simp[Matrix.mulVec,dotProduct]
      rw[hE];exact dSum fun l _=>dK.mul (hbh l)
    intro r c
    have hE:(fun z:Fin 2->ℂ =>
        qhw ((qgQ qiA)ᵀ.mulVec ![(z 0).re,(z 0).im,(z 1).re,(z 1).im]) r c) =
        fun z=>∑ l:Fin 4,qgQ ((qgQ qiA)ᵀ.mulVec ![(z 0).re,(z 0).im,(z 1).re,(z 1).im]) r.succ l * qgq (qiq ((qgQ qiA)ᵀ.mulVec ![(z 0).re,(z 0).im,(z 1).re,(z 1).im])) l c.succ:=by
      ext z;simp[qhw,mA]
    rw[hE]
    exact dSum fun l _ =>
      (qb5 hqC r.succ l).mul (qbG (qd2 hqC) l c.succ)
  have hiQ:qip (fun x=>qgR (qiD x))=32*pi^2:=by
    have hE:(fun x=>qgR (qiD x)) = fun x=>qgR (qhw qiA)ᵀ*qgR (qhw (qh0 x)):=by
      funext x
      rw[<- qeP,qiD,qiC,qdf]
    rw[hE];have hoP:(qgR (qhw qiA)ᵀ)ᵀ*qgR (qhw qiA)ᵀ=1:=by rw[qbP,m2T,<- qeP,qb3 (qfv qfu),qeQ]
    have hlI:SmoothMat (fun x=>qgR (qhw (qh0 x))):=by
      refine qbQ (fun r c=>?_)
      have hpL:(fun x=>qhw (qh0 x) r c) = fun x=>∑ l:Fin 4,qgQ (qh0 x) r.succ l * qgq (qiq (qh0 x)) l c.succ:=by ext x;simp[qhw,mA]
      rw[hpL]
      exact dSum fun l _ =>
        (qb5 hee _ l).mul (qbG (qd2 hee) l _)
    rw[qbk _ hoP hlI,qfT]
  have hld:(∑ x∈St,qhA (fderiv ℝ (fun y=>qhh (qiD y)) x):ℤ)=-2:=by
    rw[Finset.sum_pair hvC];simp only[qhA,qx.1,qx.2];norm_num
  refine ⟨rVt,hdH,δt,hδt_pos,hδt_lt,fun δ hδ_pos hδ_le_t hδ_le_rt=>?_⟩
  let ρ : (Fin 3->ℝ)->ℝ:=fun v=>qhz δ (1+2*sqrt (1 - ∑ i:Fin 3,(v i)^2))
  have hρ_cont:Continuous ρ:=
    (qcg hδ_pos).comp (cK.add (cK.mul (cQ.comp (cK.sub (continuous_finsetSum _ fun i _=>(cP i).pow 2)))))
  have hg0 : ∫ x in qiL,qhz δ (qiD x).trace*qhv qiD x = ((∑ x∈St,qhA (fderiv ℝ (fun y=>qhh (qiD y)) x):ℤ):ℝ) * ∫ v in B3 (1/2),ρ v*qhv qiO v:=by
    refine hiu (fun x=>qhz δ (qiD x).trace) ρ
      ((qcg hδ_pos).comp hdz.trace.continuous) hρ_cont ?_ ?_ ?_
    {intro x _ hdist;apply q8 hδ_pos;linarith}
    {intro x _ hdist
     have hjo:11/4 < (qiD x).trace:=by linarith
     have hO:=hf7 x;have hD:=hil x;have hR:=qeS hO hD (by linarith);have hkn:=qdc hO hD
     have hhy : ∑ i:Fin 3,(qhh (qiD x) i)^2<=1:=by
       have hnn:0<=4 * ∑ i:Fin 3,(qhh (qiD x) i)^2:=
         mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>sq_nonneg _)
       nlinarith
     have hjf:(qiD x).trace=1+2*sqrt (1 - ∑ i:Fin 3,(qhh (qiD x) i)^2):=by
       calc (qiD x).trace=(qiO (qhh (qiD x))).trace:=by rw[hR]
         _=1+2*sqrt (1 - ∑ i:Fin 3,(qhh (qiD x) i)^2):=qgt hhy
     simp only[ρ,hjf]}
    {intro v _ hvnot
     apply q8 hδ_pos;have hge:rVt^2 <= ∑ i:Fin 3,(v i)^2:=not_lt.mp hvnot;have hle:1 - ∑ i:Fin 3,(v i)^2<=(1 - δ)^2:=by nlinarith
     have huD:sqrt (1 - ∑ i:Fin 3,(v i)^2)<=1 - δ:=by
       calc sqrt (1 - ∑ i:Fin 3,(v i)^2)
           ≤ sqrt ((1 - δ)^2):=Real.sqrt_le_sqrt hle
         _=1 - δ:=Real.sqrt_sq (by linarith)
     linarith}
  have hj4:qip (fun x=>qgR (qiD x)) = ∫ x in qiL,qhz δ (qiD x).trace*qhv qiD x:=
    qbM hdz hf7 hil
      (fun x=>by rw[hfq,hfq,hopf_per1])
      (fun x=>by rw[hfq,hfq,hopf_per2])
      (fun va vb=>by
        ext r c
        have hE:(fun y=>qiD y r c)=fun y =>
            qhw ((qgQ qiA)ᵀ.mulVec ![(qiI y 0).re,(qiI y 0).im,(qiI y 1).re,(qiI y 1).im]) r c:=
          funext fun y=>gF (gF (hfq y) r) c
        change pd 2 (fun y=>qiD y r c) ![0,va,vb]=0
        rw[hE];exact qcj (fun z _=>(hm3 r c).contDiffAt) va vb)
      (fun va vb=>by
        ext r c
        have hE:(fun y=>qiD y r c)=fun y =>
            qhw ((qgQ qiA)ᵀ.mulVec ![(qiI y 0).re,(qiI y 0).im,(qiI y 1).re,(qiI y 1).im]) r c:=
          funext fun y=>gF (gF (hfq y) r) c
        change pd 1 (fun y=>qiD y r c) ![pi/2,va,vb]=0
        rw[hE];exact qbt (fun z _=>(hm3 r c).contDiffAt) va vb) hδ_pos
  rw[<- hj4,hiQ,hld] at hg0;push_cast at hg0;linarith
lemma qq {K:(Fin 2->ℂ)->Mat 3}
    (heB:∀ z,normSq (z 0)+normSq (z 1)=1 → ∀ r c:Fin 3,ContDiffAt ℝ ∞ (fun w=>K w r c) z)
    (hlK:∀ z,normSq (z 0)+normSq (z 1)=1->(K z)ᵀ*K z=1)
    (hn9:∀ z,normSq (z 0)+normSq (z 1)=1->(K z).det=1)
    (hkR:∀ z,normSq (z 0)+normSq (z 1)=1 → K ![qhk 1*z 0,qhk 2*z 1]=K z) :
    ∃ m:ℤ,qip (fun x=>qgR (K (qiI x)))=(7*m:ℝ)*(16*pi^2):=by
  let u₀ : (Fin 3->ℝ)->(Fin 3->ℝ):=fun x=>qhh (K (qiI x))
  have heg:SmoothMat (fun x=>K (qiI x)):=fun r c =>
    dA.mpr fun x=>(heB (qiI x) (qfS x) r c).comp x qeD.contDiffAt
  have hu₀_cd:ContDiff ℝ ∞ u₀:=by
    rw[dP];intro i;fin_cases i
    {exact ((heg 2 1).sub (heg 1 2)).div_const 2}
    {exact ((heg 0 2).sub (heg 2 0)).div_const 2}
    {exact ((heg 1 0).sub (heg 0 1)).div_const 2}
  rcases qb hu₀_cd qhi with ⟨vh,hv₀_B,hv₀_reg⟩;have hv₀_sq : ∑ i:Fin 3,(vh i)^2 < 1/64:=by have : ∑ i:Fin 3,(vh i)^2 < (1/8:ℝ)^2:=hv₀_B;linarith
  let vr:Mat 3:=qiO vh;have hR₀_orth:vrᵀ*vr=1:=qg0 (by linarith);have hR₀_det:vr.det=1:=qhj (by linarith)
  have hR₀_tr:1 < vr.trace:=by
    rw[qgt (by linarith)];linarith [sP.mpr (show 0 < 1 - ∑ i:Fin 3,(vh i)^2 by linarith)]
  let K':(Fin 2->ℂ)->Mat 3:=fun z=>vrᵀ*K z
  have hi6:∀ z,normSq (z 0)+normSq (z 1)=1 →
      ∀ r c:Fin 3,ContDiffAt ℝ ∞ (fun w=>K' w r c) z:=fun z hz r c=>by
    have hE:(fun w=>K' w r c)=fun w=>∑ l:Fin 3,vrᵀ r l*K w l c:=by ext w;simp[K',mA]
    rw[hE];exact cSum fun l _=>aK.mul (heB z hz l c)
  have hdG:SmoothMat (fun x=>K' (qiI x)):=fun r c =>
    dA.mpr fun x=>(hi6 (qiI x) (qfS x) r c).comp x qeD.contDiffAt
  have hfR:∀ z,normSq (z 0)+normSq (z 1)=1->(K' z)ᵀ*K' z=1:=fun z hz=>by
    simp only[K',mX,m2T]
    calc (K z)ᵀ*vr*(vrᵀ*K z)=(K z)ᵀ*(vr*vrᵀ)*K z:=by simp[mC]
      _=1:=by rw[qb3 hR₀_orth,m1R,hlK z hz]
  have hhA:∀ z,normSq (z 0)+normSq (z 1)=1->(K' z).det=1:=fun z hz=>by
    simp[K',mDM,mDT,hR₀_det,hn9 z hz]
  have hlQ:∀ z,normSq (z 0)+normSq (z 1)=1 →
      K' ![qhk 1*z 0,qhk 2*z 1]=K' z:=fun z hz=>by simp[K',hkR z hz]
  have hit:qip (fun x=>qgR (K' (qiI x)))=qip (fun x=>qgR (K (qiI x))):=by
    have hE:(fun x=>qgR (K' (qiI x))) = fun x=>qgR vrᵀ*qgR (K (qiI x)):=by funext x;rw[<- qeP]
    rw[hE];have hoL:(qgR vrᵀ)ᵀ*qgR vrᵀ=1:=by rw[qbP,m2T,<- qeP,qb3 hR₀_orth,qeQ]
    have hii:SmoothMat (fun x=>qgR (K (qiI x))):=fun r c=>by
      by_cases hr:1<=r.val/\r.val < 4<;>by_cases hc:1<=c.val/\c.val < 4 <;>
        simp only[qgR,hr,hc,↓reduceDIte]
      {exact heg ⟨r.val-1,by omega⟩ ⟨c.val-1,by omega⟩}
      {exact dK}
      {exact dK}
      {exact dK}
    exact qbk _ hoL hii
  let u':(Fin 3->ℝ)->(Fin 3->ℝ):=fun x=>qhh (K' (qiI x))
  have heM:ContDiff ℝ ∞ u':=by
    rw[dP];intro i;fin_cases i
    {exact ((hdG 2 1).sub (hdG 1 2)).div_const 2}
    {exact ((hdG 0 2).sub (hdG 2 0)).div_const 2}
    {exact ((hdG 1 0).sub (hdG 0 1)).div_const 2}
  let hbI:(Fin 3->ℝ)->ℝ:=fun x=>3-(K' (qiI x)).trace;have hfF:Continuous hbI:=cK.sub hdG.trace.continuous
  have hlh:∀ x∈qh7,0<=hbI x:=fun x _=>by
    have hkn:=qdc (hfR (qiI x) (qfS x)) (hhA (qiI x) (qfS x))
    have hnn:0<=4 * ∑ i:Fin 3,(qhh (K' (qiI x)) i)^2:=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>sq_nonneg _)
    have hxR:(K' (qiI x)).trace<=3:=by
      have hcB:0<=((K' (qiI x)).trace+1)*(3-(K' (qiI x)).trace):=by linarith
      nlinarith
    dsimp[hbI];linarith
  have hbV:∀ x,hbI x=0 →
      K (qiI x)=vr/\u' x=0/\(fderiv ℝ u' x).det≠0/\∀ p∈qhi,x p.1≠p.2:=by
    intro x h0;have hnk:K' (qiI x)=1:=(qec (hfR (qiI x) (qfS x))).mp h0
    have hh1:K (qiI x)=vr:=by
      have h1:=gA (fun M=>vr*M) hnk;simp only[K',<- mC,qb3 hR₀_orth,m1L,m1R] at h1;exact h1
    have hfS:u₀ x=vh:=by simp[u₀,hh1,vr,qeR]
    rcases hv₀_reg x hfS with ⟨hdZ,hav⟩;have hjl:u' x=0:=by ext i;fin_cases i<;>simp[u',qhh,hnk]
    let ψ : (Fin 3->ℝ)->(Fin 3->ℝ):=fun v=>qhh (vrᵀ*qiO v);let ψinv:(Fin 3->ℝ)->(Fin 3->ℝ):=fun w=>qhh (vr*qiO w)
    have hfN:∀ (A:Mat 3) {w₀ : Fin 3->ℝ},w₀∈B3 (1/2) →
        ContDiffAt ℝ ∞ (fun w=>qhh (A*qiO w)) w₀:=by
      intro A w₀ hw₀
      have hM:∀ r c:Fin 3,ContDiffAt ℝ ∞ (fun w=>(A*qiO w) r c) w₀:=fun r c=>by
        have hE:(fun w=>(A*qiO w) r c)=fun w=>∑ l:Fin 3,A r l*qiO w l c:=by ext w;simp[mA]
        rw[hE];exact cSum fun l _=>aK.mul (qdH hw₀ l c)
      rw[contDiffAt_pi];intro i;fin_cases i
      {exact ((hM 2 1).sub (hM 1 2)).div_const 2}
      {exact ((hM 0 2).sub (hM 2 0)).div_const 2}
      {exact ((hM 1 0).sub (hM 0 1)).div_const 2}
    have hv₀_B2:vh∈B3 (1/2):=by change ∑ i:Fin 3,(vh i)^2 < (1/2:ℝ)^2;linarith
    have hψ_cd:ContDiffAt ℝ ∞ ψ vh:=hfN vrᵀ hv₀_B2;have hψinv_cd:ContDiffAt ℝ ∞ ψinv 0:=hfN vr (qfZ (by norm_num))
    have hψ_v0 : ψ vh=0:=by
      have h1:vrᵀ*vr=1:=hR₀_orth;ext i;fin_cases i<;>simp[ψ,vr,h1,qhh]
    have hψ_left:(ψinv ∘ ψ) =ᶠ[𝓝 vh] id:=by
      have hv5:ContinuousAt (fun v=>(vrᵀ*qiO v).trace) vh:=by
        have hM:∀ r:Fin 3,ContDiffAt ℝ ∞ (fun w=>(vrᵀ*qiO w) r r) vh:=fun r=>by
          have hE:(fun w=>(vrᵀ*qiO w) r r)=fun w=>∑ l:Fin 3,vrᵀ r l*qiO w l r:=by ext w;simp[mA]
          rw[hE];exact cSum fun l _=>aK.mul (qdH hv₀_B2 l r)
        have hE:(fun v=>(vrᵀ*qiO v).trace)=fun v=>∑ r:Fin 3,(vrᵀ*qiO v) r r:=rfl;rw[hE];exact (cSum fun r _=>hM r).continuousAt
      have hxi:1 < (vrᵀ*qiO vh).trace:=by change 1 < (vrᵀ*vr).trace;rw[hR₀_orth,mTO];norm_num
      filter_upwards [(qgZ (1/2)).mem_nhds hv₀_B2,hv5.eventually (isOpen_Ioi.mem_nhds hxi)] with v hvB hvtr;have hlY : ∑ i:Fin 3,(v i)^2 < 1:=by have : ∑ i:Fin 3,(v i)^2 < (1/2:ℝ)^2:=hvB;linarith
      have hvu:(vrᵀ*qiO v)ᵀ*(vrᵀ*qiO v)=1:=by
        rw[mX,m2T]
        calc (qiO v)ᵀ*vr*(vrᵀ*qiO v)=(qiO v)ᵀ*(vr*vrᵀ)*qiO v:=by simp[mC]
          _=1:=by rw[qb3 hR₀_orth,m1R,qg0 hlY]
      have hvE:(vrᵀ*qiO v).det=1:=by rw[mDM,mDT,hR₀_det,qhj hlY,one_mul]
      have huj:qiO (ψ v)=vrᵀ*qiO v:=qeS hvu hvE (le_of_lt hvtr);simp only[Function.comp_apply,ψinv,huj,<- mC,qb3 hR₀_orth,m1L,qeR,id_eq]
    have hdet_ψ : (fderiv ℝ ψ vh).det≠0:=by
      have hψinv_at:HasFDerivAt ψinv (fderiv ℝ ψinv 0) (ψ vh):=by rw[hψ_v0];exact (hψinv_cd.differentiableAt (by simp)).hasFDerivAt
      have hbh:=hψinv_at.comp vh (hψ_cd.differentiableAt (by simp)).hasFDerivAt;have hid:fderiv ℝ (ψinv ∘ ψ) vh=ContinuousLinearMap.id ℝ (Fin 3->ℝ):=by rw[hψ_left.fderiv_eq];exact fderiv_id
      have hbb:(fderiv ℝ ψinv 0).comp (fderiv ℝ ψ vh)=ContinuousLinearMap.id ℝ (Fin 3->ℝ):=by rw[<- hbh.fderiv,hid]
      have hgB:(fderiv ℝ ψinv 0).det*(fderiv ℝ ψ vh).det=1:=by
        have:=gA ContinuousLinearMap.det hbb
        simpa[ContinuousLinearMap.det] using this
      intro h0';rw[h0',mul_zero] at hgB;norm_num at hgB
    have hiw:u' =ᶠ[𝓝 x] fun y=>ψ (u₀ y):=by
      have hoK:1 < (K (qiI x)).trace:=by rw[hh1];exact hR₀_tr
      filter_upwards [heg.trace.continuous.continuousAt.eventually (isOpen_Ioi.mem_nhds hoK)] with y hy
      have hKy:qiO (u₀ y)=K (qiI y):=
        qeS (hlK (qiI y) (qfS y)) (hn9 (qiI y) (qfS y)) (le_of_lt hy)
      simp[u',ψ,K',hKy]
    have hcomp_u':fderiv ℝ u' x=(fderiv ℝ ψ vh).comp (fderiv ℝ u₀ x):=by
      rw[hiw.fderiv_eq];have hψ_at:HasFDerivAt ψ (fderiv ℝ ψ vh) (u₀ x):=by rw[hfS];exact (hψ_cd.differentiableAt (by simp)).hasFDerivAt
      exact (hψ_at.comp x (hu₀_cd.differentiable (by simp) x).hasFDerivAt).fderiv
    have hdet':(fderiv ℝ u' x).det≠0:=by
      rw[hcomp_u'];change LinearMap.det ((fderiv ℝ ψ vh).toLinearMap.comp (fderiv ℝ u₀ x).toLinearMap)≠0;rw[LinearMap.det_comp];exact mul_ne_zero hdet_ψ hdZ
    exact ⟨hh1,hjl,hdet',hav⟩
  have hgP:{ x∈qh7 | hbI x=0 }.Finite:=
    qe heM hfF (fun x _ h0=>⟨(hbV x h0).2.1,(hbV x h0).2.2.1⟩)
  let S:Finset (Fin 3->ℝ):=hgP.toFinset;have hbL:∀ x,x∈S↔x∈qh7/\hbI x=0:=fun x=>hgP.mem_toFinset
  have hdeg_K':=qbq (Φ:=qiO) (F:=fun x=>K' (qiI x))
    (u:=u') (distFn:=hbI) (S:=S)
    (fun v hv=>qdH hv)
    hdG heM hfF hlh
    (fun x hx=>qk ((hbL x).mp hx).1 (hbV x ((hbL x).mp hx).2).2.2.2)
    (fun x hx=>⟨fun h0=>(hbL x).mpr ⟨hx,h0⟩,fun hxS=>((hbL x).mp hxS).2⟩)
    (fun x hx=>⟨(hbV x ((hbL x).mp hx).2).2.1,(hbV x ((hbL x).mp hx).2).2.2.1⟩)
    (fun x hx=>by
      have hjo:11/4 < (K' (qiI x)).trace:=by dsimp[hbI] at hx;linarith
      have hO:=hfR (qiI x) (qfS x);have hD:=hhA (qiI x) (qfS x)
      refine ⟨(qeS hO hD (by linarith)).symm,?_⟩
      have hkn:=qdc hO hD
      have htz:(K' (qiI x)).trace<=3:=by
        have hnn:0<=4 * ∑ i:Fin 3,(qhh (K' (qiI x)) i)^2:=
          mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>sq_nonneg _)
        nlinarith
      change ∑ i:Fin 3,(u' x i)^2 < (1/2:ℝ)^2
      dsimp[u'];nlinarith)
  rcases hdeg_K' with ⟨rVk,hjy,_,δk,hδk_pos,hδk_lt,hra⟩;rcases qy with ⟨rVt,hdH,δt,hδt_pos,_,htf⟩;let δ : ℝ:=min (min δk δt/2) ((min rVk rVt)^2/4)
  have hδ_pos:0 < δ:=lt_min (half_pos (lt_min hδk_pos hδt_pos))
    (by have:0 < min rVk rVt:=lt_min hjy hdH;positivity)
  have hδ_le_k:2 * δ <= δk:=by
    have:=min_le_left (min δk δt/2) ((min rVk rVt)^2/4)
    have:=min_le_left δk δt;linarith
  have hδ_le_t:2 * δ <= δt:=by
    have:=min_le_left (min δk δt/2) ((min rVk rVt)^2/4)
    have:=min_le_right δk δt;linarith
  have hδ_le_rk:4 * δ <= rVk^2:=by
    have h1 : δ <= (min rVk rVt)^2/4:=min_le_right _ _;have h2:(min rVk rVt)^2<=rVk^2:=sq_le_sq' (by linarith [lt_min hjy hdH]) (min_le_left _ _);linarith
  have hδ_le_rt:4 * δ <= rVt^2:=by
    have h1 : δ <= (min rVk rVt)^2/4:=min_le_right _ _;have h2:(min rVk rVt)^2<=rVt^2:=sq_le_sq' (by linarith [lt_min hjy hdH]) (min_le_right _ _);linarith
  let ρ : (Fin 3->ℝ)->ℝ:=fun v=>qhz δ (1+2*sqrt (1 - ∑ i:Fin 3,(v i)^2))
  have hρ_cont:Continuous ρ:=
    (qcg hδ_pos).comp (cK.add (cK.mul (cQ.comp (cK.sub (continuous_finsetSum _ fun i _=>(cP i).pow 2)))))
  have hρ_van:∀ v∈B3 (1/2),v∉B3 rVk->ρ v=0:=by
    intro v _ hvnot;apply q8 hδ_pos;have hge:rVk^2 <= ∑ i:Fin 3,(v i)^2:=not_lt.mp hvnot;have hle:1 - ∑ i:Fin 3,(v i)^2<=(1 - δ)^2:=by nlinarith
    have huD:sqrt (1 - ∑ i:Fin 3,(v i)^2)<=1 - δ:=by
      calc sqrt (1 - ∑ i:Fin 3,(v i)^2)
          ≤ sqrt ((1 - δ)^2):=Real.sqrt_le_sqrt hle
        _=1 - δ:=Real.sqrt_sq (by linarith)
    linarith
  have hloc_K' : ∫ x in qiL,qhz δ (K' (qiI x)).trace*qhv (fun y=>K' (qiI y)) x = ((∑ x∈S,qhA (fderiv ℝ u' x):ℤ):ℝ) * ∫ v in B3 (1/2),ρ v*qhv qiO v:=by
    refine hra (fun x=>qhz δ (K' (qiI x)).trace) ρ
      ((qcg hδ_pos).comp hdG.trace.continuous) hρ_cont ?_ ?_ hρ_van
    {intro x _ hdist;apply q8 hδ_pos;dsimp[hbI] at hdist;linarith}
    {intro x _ hdist
     have hjo:11/4 < (K' (qiI x)).trace:=by dsimp[hbI] at hdist;linarith
     have hO:=hfR (qiI x) (qfS x);have hD:=hhA (qiI x) (qfS x);have hR:=qeS hO hD (by linarith);have hkn:=qdc hO hD
     have hhy : ∑ i:Fin 3,(u' x i)^2<=1:=by
       have hnn:0<=4 * ∑ i:Fin 3,(qhh (K' (qiI x)) i)^2:=
         mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>sq_nonneg _)
       dsimp[u'];nlinarith
     have hjf:(K' (qiI x)).trace=1+2*sqrt (1 - ∑ i:Fin 3,(u' x i)^2):=by
       calc (K' (qiI x)).trace=(qiO (u' x)).trace:=gA Matrix.trace hR.symm
         _=1+2*sqrt (1 - ∑ i:Fin 3,(u' x i)^2):=qgt hhy
     simp only[ρ,hjf]}
  have hp7:qip (fun x=>qgR (K' (qiI x))) = ∫ x in qiL,qhz δ (K' (qiI x)).trace*qhv (fun y=>K' (qiI y)) x:=
    qbM hdG
      (fun x=>hfR (qiI x) (qfS x)) (fun x=>hhA (qiI x) (qfS x))
      (fun x=>by rw[hopf_per1]) (fun x=>by rw[hopf_per2])
      (fun va vb=>by ext r c;exact qcj (fun z hz=>hi6 z hz r c) va vb)
      (fun va vb=>by ext r c;exact qbt (fun z hz=>hi6 z hz r c) va vb) hδ_pos
  have hhJ : ∫ v in B3 (1/2),ρ v*qhv qiO v=-(16*pi^2):=
    htf δ hδ_pos hδ_le_t hδ_le_rt
  have hh7:(7:ℤ) ∣ ∑ x∈S,qhA (fderiv ℝ u' x):=by
    refine qD S qic (fun x=>qhA (fderiv ℝ u' x)) ?_ ?_ ?_ ?_
    {intro x hx
     rcases (hbL x).mp hx with ⟨hxQ,hx0⟩;have hav:=(hbV x hx0).2.2.2;have hj6:=qdd hxQ hav;have hd0:hbI (qic x)=0:=by simpa[hbI,qf1,hlQ (qiI x) (qfS x)] using hx0
     exact (hbL _).mpr ⟨hj6.1,hd0⟩}
    {intro x hx
     rcases (hbL x).mp hx with ⟨_,hx0⟩;rcases qba (hbV x hx0).2.2.2 with ⟨c,hc⟩;have hxc:qic x=x+c:=hc.self_of_nhds
     have hlq:∀ y,u' (qic y)=u' y:=fun y=>by
       simp only[u',qf1,hlQ (qiI y) (qfS y)]
     have hev:u' =ᶠ[𝓝 x] u' ∘ fun y=>y+c:=by
       filter_upwards [hc] with y hy;simp only[Function.comp_apply,<- hy,hlq y]
     have hfd:fderiv ℝ u' x=fderiv ℝ u' (qic x):=by
       rw[hev.fderiv_eq,hxc]
       have hcN:HasFDerivAt (fun y:Fin 3->ℝ=>y+c) (ContinuousLinearMap.id ℝ (Fin 3->ℝ)) x:=
         (hasFDerivAt_id x).add_const c
       have hbh:=(heM.differentiable (by simp) (x+c)).hasFDerivAt.comp x hcN;simpa using hbh.fderiv
     rw[hfd]}
    {intro x hx;rcases (hbL x).mp hx with ⟨hxQ,hx0⟩;exact (qbs hxQ (hbV x hx0).2.2.2).1}
    {intro x hx k hk0 hk7;rcases (hbL x).mp hx with ⟨hxQ,hx0⟩;exact (qbs hxQ (hbV x hx0).2.2.2).2 k hk0 hk7}
  rcases hh7 with ⟨m,hm⟩
  refine ⟨-m,?_⟩
  rw[<- hit,hp7,hloc_K',hhJ,hm];push_cast;ring
theorem not_hasSmoothFrame_M:¬ OMA.S_mo_58793.HasSmoothFrame (n:=8) M:=by
 intro hF;rcases qL hF with ⟨q,K,h9,hbQ,hgl,heB,hhw,hkR,hbv⟩;rcases qw h9 hbQ hgl with ⟨m1,hm1⟩;rcases qq heB (fun z hz=>(hhw z hz).1) (fun z hz=>(hhw z hz).2) hkR with ⟨m2,hm2⟩;rw[hm1,hm2] at hbv;have hpi:(16*pi^2:ℝ)≠0:=by positivity
 have hio:((7*(m1+m2):ℤ):ℝ)=((5:ℤ):ℝ):=by
  apply mul_right_cancel₀ hpi;push_cast;linarith
 have hgX:7*(m1+m2)=5:=Int.cast_injective hio;omega
end P.M
theorem OMA.solution : type_of% @OMA.S_mo_58793.main :=
  ⟨8, P.L.M, inferInstance, inferInstance, P.L.t2Space_M, P.L.secondCountable_M, inferInstance, P.M.not_hasSmoothFrame_M, ⟨P.D.tmDiffeo⟩⟩
