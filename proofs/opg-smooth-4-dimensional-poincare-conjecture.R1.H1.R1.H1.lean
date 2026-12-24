import OMAReductions.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H1_R1
import Mathlib
-- Proof of opg-smooth-4-dimensional-poincare-conjecture.R1.H1.R1.H1:
-- Any connected noncompact Hausdorff second-countable topological 4-manifold has H₄(M; ℤ) = 0.
-- Credit: @longvvy
namespace NoncompactH4
open CategoryTheory AlgebraicTopology Metric Set Topology
open scoped Classical Simplicial
noncomputable section
open Quotient (inductionOn' inductionOn₂' inductionOn₃' mk'')
abbrev TS:=@TopologicalSpace
abbrev CR:=@CommRing
abbrev AG:=@AddCommGroup
abbrev CS:=@ChartedSpace
abbrev IC:=@IsCompact
abbrev Ip:=@IsOpen
abbrev Sb:=@Subsingleton
abbrev uI:=@unitInterval
abbrev iS:=@interior_subset
abbrev OH:=@OpenPartialHomeomorph
abbrev qSd:=@Quotient.sound
abbrev sZ:=@Submodule.zero_mem
abbrev sA:=@Submodule.add_mem
abbrev sSb:=@Submodule.sub_mem
abbrev sSm:=@Submodule.smul_mem
abbrev sN:=@Submodule.neg_mem
abbrev sSp:=@Submodule.subset_span
abbrev sMn:=@Submodule.span_mono
abbrev sQz:=@Submodule.Quotient.mk_eq_zero
abbrev sQe:=@Submodule.Quotient.eq
abbrev sQm:=@Submodule.Quotient.mk
abbrev mIS:=@Submodule.mem_iSup_of_mem
abbrev sMl:=@Submodule.mem_sup_left
abbrev sMr:=@Submodule.mem_sup_right
abbrev sSm2:=@Submodule.sum_mem
abbrev sQsm:=@Submodule.Quotient.mk_smul
abbrev sQsb:=@Submodule.Quotient.mk_sub
abbrev sQad:=@Submodule.Quotient.mk_add
abbrev uL:=@subset_union_left
abbrev uR:=@subset_union_right
abbrev iL:=@inter_subset_left
abbrev iR:=@inter_subset_right
abbrev uS:=@union_subset
abbrev uSU:=@union_subset_union
abbrev iSI:=@inter_subset_inter
abbrev sUL:=@Set.subset_union_left
abbrev sUR:=@Set.subset_union_right
abbrev sRf:=@subset_rfl
abbrev sE:=@Subsingleton.elim
abbrev lC:=@LinearMap.comp_apply
abbrev lI:=@LinearMap.id_apply
abbrev lE:=@LinearMap.ext
abbrev lF:=@LinearMap.congr_fun
abbrev lOB:=@LinearEquiv.ofBijective
abbrev lO:=@LinearEquiv.ofLinearMap
abbrev cE:=@ContinuousMap.ext
abbrev cCA:=@ContinuousMap.comp_assoc
abbrev cPM:=@ContinuousMap.prodMap
abbrev cCt:=@ContinuousMap.const
abbrev cCs:=@continuous_const
abbrev fSA:=@Finsupp.single_apply
abbrev fSm:=@Finsupp.smul_apply
abbrev fAd:=@Finsupp.add_apply
abbrev fLC:=@Finsupp.linearCombination
abbrev fLA:=@Finsupp.linearCombination_apply
abbrev fIL:=@Finsupp.induction_linear
abbrev fC:=@Finset.sum_congr
abbrev fU:=@Finset.mem_univ
abbrev fSA2:=@Fin.exists_succAbove_eq
abbrev fVC:=@Fin.val_castSucc
abbrev fB:=@Function.Bijective
abbrev mS1:=@map_smul
abbrev mA1:=@map_add
abbrev mZ:=@map_zero
abbrev mSb:=@map_sub
abbrev mSm:=@map_sum
abbrev sSf:=@sub_self
abbrev sEN:=@sub_eq_add_neg
abbrev sEM:=@smul_eq_mul
abbrev rNA:=@Real.norm_eq_abs
abbrev mOB:=@Metric.isOpen_ball
abbrev mBS:=@Metric.mem_ball_self
abbrev mCB:=@Metric.closedBall_subset_ball
abbrev zS:=@zero_smul
abbrev oS:=@one_smul
abbrev aZ:=@add_zero
abbrev zA:=@zero_add
abbrev sZ0:=@sub_zero
abbrev nZ:=@neg_zero
abbrev mZ0:=@mul_zero
abbrev zM1:=@zero_mul
abbrev cG:=@congrArg
abbrev eM:=@Filter.eventually_of_mem
abbrev cSM:=@Continuous.subtype_mk
abbrev fSS:=@Fin.sum_univ_succ
abbrev mBO:=@Metric.ball_subset_closedBall
abbrev mMS:=@Metric.mem_closedBall_self
abbrev fMA:=@Finset.sum_add_distrib
abbrev fMS2:=@Finset.mul_sum
abbrev fSS2:=@Finset.smul_sum
abbrev fSm2:=@Finset.sum_smul
abbrev sNS:=@norm_smul
abbrev sAA:=@add_assoc
abbrev sAN:=@add_neg_cancel
abbrev mAs:=@mul_assoc
abbrev mCm:=@mul_comm
abbrev sMO:=@mul_one
abbrev sOM:=@one_mul
abbrev sSA:=@smul_add
abbrev sAS:=@add_smul
abbrev sSL:=@smul_smul
abbrev sMS:=@mul_smul
abbrev sSZ:=@smul_zero
abbrev sOS:=@pow_succ
abbrev sPA:=@pow_add
abbrev sPO:=@one_pow
abbrev lSA:=@LinearMap.smul_apply
abbrev lZA:=@LinearMap.zero_apply
abbrev cSA:=@congrFun
abbrev iFS:=@inferInstance
abbrev eS1:=@EuclideanSpace
abbrev iM {α:Type*} [TS α] {p:α -> Prop}:C(Subtype p,α):=⟨Subtype.val,continuous_subtype_val⟩
abbrev cCm {α:Type*} {A B:Set α} (h:A ⊆ B):Bᶜ ⊆ Aᶜ:=compl_subset_compl.mpr h
abbrev sSs {α:Type*} {a:α} {s:Set α} (h:a ∈ s):{a} ⊆ s:=singleton_subset_iff.mpr h
abbrev fMp {α β:Type*} [Zero β] {f:α →₀ β} {a:α} (h:a ∈ f.support):f a ≠ 0:=Finsupp.mem_support_iff.mp h
abbrev E4:=eS1 ℝ (Fin 4)
abbrev zR (α:Type*)[TS α]:C(α,α):=ContinuousMap.id α
abbrev csv {α:Type*}[TS α]{p:α->Prop}:Continuous (Subtype.val:Subtype p->α):=continuous_subtype_val
abbrev cc {α:Sort*}{p:α->Prop} (h:∃ x,p x):α:=Classical.choose h
abbrev zP {α:Sort*}{p:α->Prop} (h:∃ x,p x):p (Classical.choose h):=Classical.choose_spec h
abbrev cA {α b:Sort*}{a₁ a₂:α} (f:α->b) (h:a₁=a₂):f a₁=f a₂:=cG f h
abbrev zN {α:Sort*}{p:α->Prop}{a₁ a₂:Subtype p} (h:a₁.1=a₂.1):a₁=a₂:=Subtype.ext h
abbrev zD {R M:Type*}[Ring R][AG M][Module R M]{p:Submodule R M} (x:M):M ⧸ p:=sQm x
lemma xt {R M α:Type*}[CR R][AG M][Module R M]
 {f g:(α →₀ R) →ₗ[R] M} (h:∀ a,f (Finsupp.single a 1)=g (Finsupp.single a 1)) :
 f=g:= by
 apply Finsupp.lhom_ext'
 intro a;apply lE
 intro r;change f (Finsupp.single a r)=g (Finsupp.single a r)
 rw[show Finsupp.single a r=r•Finsupp.single a 1 by simp,mS1,mS1,h a]
abbrev z7 (n:ℕ):=stdSimplex ℝ (Fin (n+1))
abbrev SS (n:ℕ) (X:Type*)[TS X]:=C(z7 n,X)
def sV {n:ℕ} (i:Fin (n+1)):z7 n:=
 stdSimplex.vertex i
def xX {k:ℕ}{E:Type*}[AG E][Module ℝ E]
 (v:Fin (k+1)->E) (t:z7 k):E:=
 ∑ i:Fin (k+1),t.1 i•v i
lemma wy {k:ℕ}{E:Type*}[AG E][Module ℝ E]
 (v:Fin (k+1)->E) (i:Fin (k+1)) :
 xX v (sV i)=v i:= by
 simp[xX,sV,stdSimplex.vertex]
lemma j2 {k:ℕ}{E:Type*}[AG E][Module ℝ E]
 [TS E][ContinuousAdd E][ContinuousSMul ℝ E]
 (v:Fin (k+1)->E):Continuous (xX v):= by
 unfold xX;apply continuous_finsetSum
 intro i _;exact ((continuous_apply i).comp csv).smul cCs
lemma w5 {k m:ℕ} (v:Fin (k+1)->z7 m) (t:z7 k) :
 xX (λ i=>(v i).1) t∈stdSimplex ℝ (Fin (m+1)):= by
 constructor
 · intro j
   simp only[xX,Finset.sum_apply,Pi.smul_apply,smul_eq_mul];exact Finset.sum_nonneg λ i _=>mul_nonneg (t.2.1 i) ((v i).2.1 j)
 · simp only[xX,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   rw[Finset.sum_comm]
   calc ∑ i,∑ j,t.1 i*(v i).1 j
    = ∑ i,t.1 i*∑ j,(v i).1 j:= by congr 1;ext i;rw[fMS2]
    _= ∑ i,t.1 i*1:= by congr 1;ext i;rw[(v i).2.2]
    _= 1:= by simp[t.2.2]
def a6 {k m:ℕ} (v:Fin (k+1)->z7 m) :
 C(z7 k,z7 m):=
 ⟨λ t=>⟨xX (λ i=>(v i).1) t,w5 v t⟩,
  (j2 (λ i=>(v i).1)).subtype_mk _⟩
lemma wG {k l m:ℕ} (v:Fin (l+1)->z7 m) (w:Fin (k+1)->z7 l) :
 (a6 v).comp (a6 w)=a6 (λ i=>a6 v (w i)):= by
 ext t j
 change xX (λ r=>(v r).1) (a6 w t) j =
  xX (λ i=>(a6 v (w i)).1) t j
 simp only[xX,a6,ContinuousMap.coe_mk,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
 calc ∑ r,(∑ i,t.1 i*(w i).1 r)*(v r).1 j
  = ∑ r,∑ i,t.1 i*((w i).1 r*(v r).1 j):= by congr 1;ext r;rw[Finset.sum_mul];congr 1;ext i;ring
  _= ∑ i,∑ r,t.1 i*((w i).1 r*(v r).1 j):=Finset.sum_comm
  _= ∑ i,t.1 i*∑ r,(w i).1 r*(v r).1 j:= by congr 1;ext i;rw[fMS2]
lemma wz {k:ℕ} :
 a6 (sV (n:=k))=zR (z7 k):= by
 ext t j
 show (∑ i,t.1 i•(sV i).1) j=t.1 j
 simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sV,stdSimplex.vertex];rw[Finset.sum_eq_single j]
 · simp
 · intro i _ hij;simp[Pi.single_eq_of_ne (Ne.symm hij)]
 · intro hj;exact absurd (fU j) hj
def zn {n:ℕ} (i:Fin (n+2)):C(z7 n,z7 (n+1)):=
 a6 (λ j=>sV (i.succAbove j))
lemma x3 {n:ℕ} (i:Fin (n+2)) (t:z7 n) :
 (zn i t).1=Fin.insertNth i (0:ℝ) t.1:= by
 ext r
 simp only[zn,a6,ContinuousMap.coe_mk,xX,sV,
  Finset.sum_apply,Pi.smul_apply,smul_eq_mul,stdSimplex.vertex]
 by_cases h:r=i
 · subst r
   simp only[Fin.insertNth_apply_same];apply Finset.sum_eq_zero
   intro j _;simp
 · obtain ⟨j,rfl⟩:=fSA2 h
   rw[Fin.insertNth_apply_succAbove,Finset.sum_eq_single j]
   · simp
   · intro k _ hkj
     have:i.succAbove j ≠ i.succAbove k:=λ he=>hkj (i.succAbove_right_injective he).symm
     simp[Pi.single_eq_of_ne this]
   · intro hj;exact absurd (fU j) hj
lemma xT {k m:ℕ} (v:Fin (k+2)->z7 m) (i:Fin (k+2)) :
 (a6 v).comp (zn i)=a6 (v ∘ i.succAbove):= by
 rw[zn,wG];congr 1;ext j;simp[a6,wy]
lemma j3 {n:ℕ}{i j:Fin (n+2)} (h:i<=j) :
 (zn (n:=n+1) i.castSucc).comp (zn j) =
  (zn (n:=n+1) j.succ).comp (zn i):= by
 rw[zn,xT,zn,xT];congr 1;ext k r
 have hk:i.castSucc.succAbove (j.succAbove k)=j.succ.succAbove (i.succAbove k):= by
  ext;simp only[Fin.succAbove,Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> simp_all <;> omega
 exact cSA (cA (λ x=>(sV x).1) hk) r
def z8 {n:ℕ}{X:Type*}[TS X]
 (i:Fin (n+2)) (J:SS (n+1) X):SS n X:=
 J.comp (zn i)
lemma f6 {n:ℕ}{X:Type*}[TS X]
 {i j:Fin (n+2)} (h:i<=j) (J:SS (n+2) X) :
 z8 j (z8 i.castSucc J)=z8 i (z8 j.succ J):= by
 unfold z8;rw[cCA,cCA,j3 h]
abbrev SC (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]:=
 SS n X →₀ R
def sG {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 (J:SS n X):SC R n X:=
 Finsupp.single J 1
def sM (R:Type*)[CR R] (n:ℕ)
 {X Y:Type*}[TS X][TS Y] (f:C(X,Y)) :
 SC R n X →ₗ[R] SC R n Y:=
 Finsupp.lmapDomain R R (λ J=>f.comp J)
@[simp]
lemma sMg {R:Type*}[CR R]{n:ℕ}
 {X Y:Type*}[TS X][TS Y]
 (f:C(X,Y)) (J:SS n X) :
 sM R n f (sG J)=sG (f.comp J):= by
 simp[sM,sG]
@[simp]
lemma sMi (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X] :
 sM R n (zR X)=LinearMap.id:= by
 ext J;simp[sM]
lemma yR (R:Type*)[CR R] (n:ℕ)
 {X Y Z:Type*}[TS X][TS Y][TS Z]
 (f:C(X,Y)) (g:C(Y,Z)) :
 sM R n (g.comp f)=(sM R n g).comp (sM R n f):= by
 ext J;simp[sM,ContinuousMap.comp_assoc]
def sB (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X] :
 SC R (n+1) X →ₗ[R] SC R n X:=
 fLC R (λ J=>∑ i:Fin (n+2),(-1:R) ^ i.1•sG (z8 i J))
@[simp]
lemma sBg {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 (J:SS (n+1) X) :
 sB R n X (sG J)=∑ i:Fin (n+2),(-1:R) ^ i.1•sG (z8 i J):= by
 simp[sB,sG]
lemma vg {R:Type*}[CR R]{M:Type*}[AG M][Module R M]
 (n:ℕ) (F:Fin (n+3)->Fin (n+2)->M)
 (h:∀ (i j:Fin (n+2)),i<=j->F i.castSucc j=F j.succ i) :
 ∑ a:Fin (n+3),∑ b:Fin (n+2),(-1:R) ^ (a.1+b.1)•F a b=0:= by
 let S:=Fin (n+2) × Fin (n+2);let e:(Fin (n+3) × Fin (n+2)) ≃
  ({p:S // p.1<=p.2} ⊕ {p:S // p.1<=p.2}):=
  { toFun:=λ ⟨a,b⟩=>
     if hab:a.1<=b.1 then
      Sum.inl ⟨(⟨a.1,by omega⟩,b),hab⟩
     else
      Sum.inr ⟨(b,⟨a.1-1,by omega⟩),by change b.1<=a.1-1;omega⟩
    invFun:=λ s=>match s with
     | Sum.inl ⟨(i,j),_⟩=>(i.castSucc,j)
     | Sum.inr ⟨(i,j),_⟩=>(j.succ,i)
    left_inv:=λ ⟨a,b⟩=> by
     by_cases hab:a.1<=b.1
     · simp[hab]
     · simp only[hab,↓reduceDIte]
       ext
       · dsimp;omega
       · rfl
    right_inv:=λ s=> by
     cases s with
     | inl p=>
      rcases p with ⟨⟨i,j⟩,hij⟩
      have:i.castSucc.1<=j.1:=hij
      simp only[this,↓reduceDIte];apply cA Sum.inl;apply zN;ext <;> simp
     | inr p=>
      rcases p with ⟨⟨i,j⟩,hij⟩
      have:¬ j.succ.1<=i.1:= by
       have:i.1<=j.1:=hij
       rw[Fin.val_succ];omega
      simp only[this,↓reduceDIte]
      apply cA Sum.inr;apply zN;ext <;> simp }
 rw[<- Fintype.sum_prod_type'];rw[<- Equiv.sum_comp e.symm];rw[Fintype.sum_sum_type,<- fMA];apply Finset.sum_eq_zero
 rintro ⟨⟨i,j⟩,hij⟩ _
 change (-1:R) ^ (i.castSucc.1+j.1)•F i.castSucc j +
  (-1:R) ^ (j.succ.1+i.1)•F j.succ i=0
 rw[h i j hij,fVC,Fin.val_succ,
  show j.1+1+i.1=(i.1+j.1)+1 by omega,sOS]
 rw[<- sAS]
 have:(-1:R) ^ (i.1+j.1)+(-1:R) ^ (i.1+j.1)*(-1:R)=0:= by ring
 rw[this,zS]
lemma wE (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X] :
 (sB R n X).comp (sB R (n+1) X)=0:= by
 apply Finsupp.lhom_ext'
 intro J;ext a
 have ty:sB R n X (sB R (n+1) X (sG J))=0:= by
  rw[sBg,mSm];simp_rw[mS1,sBg,fSS2,sSL,<- sPA];exact vg n (λ a b=>sG (z8 b (z8 a J)))
   (λ i j hij=>cA sG (f6 hij J))
 have:=cA (λ c:SC R n X=>c a) ty
 simpa [sG] using this
lemma x9 (R:Type*)[CR R] (n:ℕ)
 {X Y:Type*}[TS X][TS Y] (f:C(X,Y)) :
 (sB R n Y).comp (sM R (n+1) f)=(sM R n f).comp (sB R n X):= by
 apply Finsupp.lhom_ext'
 intro J;ext a
 have ty:sB R n Y (sM R (n+1) f (sG J))=sM R n f (sB R n X (sG J)):= by rw[sMg,sBg,sBg,mSm];congr 1;ext i;rw[mS1,sMg];rfl
 have:=cA (λ c:SC R n Y=>c a) ty
 simpa [sG] using this
def yf (R:Type*)[CR R] (X:Type*)[TS X] :
 SC R 0 X →ₗ[R] R:=
 fLC R (λ _=>(1:R))
@[simp]
lemma sAug_sGen {R:Type*}[CR R]{X:Type*}[TS X]
 (J:SS 0 X):yf R X (sG J)=1:= by
 simp[yf,sG]
lemma j4 (R:Type*)[CR R] (X:Type*)[TS X] :
 (yf R X).comp (sB R 0 X)=0:= by
 ext J;simp only[LinearMap.comp_apply,LinearMap.zero_apply,Finsupp.lsingle_apply];change yf R X (sB R 0 X (sG J))=0;rw[sBg,Fin.sum_univ_two];simp[map_add]
def y2 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X] :
 Submodule R (SC R n X):=
 match n with
 | 0=>⊤
 | n+1=>LinearMap.ker (sB R n X)
def wT (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X] :
 Submodule R (SC R n X):=
 LinearMap.range (sB R n X)
abbrev SH (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]:Type _:=
 letI:=(y2 R n X).addCommGroup
 letI:=(y2 R n X).module
 @HasQuotient.Quotient (↥(y2 R n X)) (Submodule R ↥(y2 R n X))
  Submodule.hasQuotient (Submodule.comap (y2 R n X).subtype (wT R n X))
lemma yD (M:Type)[TS M]
 (hex:∀ z:SC ℤ 4 M,sB ℤ 3 M z=0->∃ w:SC ℤ 5 M,sB ℤ 4 M w=z) :
 CategoryTheory.Limits.IsZero
  (((singularHomologyFunctor (ModuleCat ℤ) 4).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)):= by
 let S:SSet.{0}:=TopCat.toSSet.obj (TopCat.of M);let K:ChainComplex (ModuleCat ℤ) ℕ:=S.chainComplex (ModuleCat.of ℤ ℤ)
 let eSimp (n:ℕ):S _⦋n⦌ ≃ SS n M:=
  { toFun:=λ s=>
     ⟨λ t=>s.down.hom (ULift.up t),s.down.hom.continuous.comp continuous_uliftUp⟩
    invFun:=λ J=>
     ULift.up (TopCat.ofHom ⟨λ t=>J t.down,J.continuous.comp continuous_uliftDown⟩)
    left_inv:=λ s=> by cases s;rfl
    right_inv:=λ J=>rfl }
 let toK (n:ℕ):SC ℤ n M →ₗ[ℤ] (K.X n):=
  fLC ℤ (λ J=>(S.ιChainComplex (R:=ModuleCat.of ℤ ℤ) ((eSimp n).symm J)).hom (1:ℤ))
 let fromKHom (n:ℕ):K.X n ⟶ ModuleCat.of ℤ (SC ℤ n M):=
  (S.isColimitChainComplexXCofan (ModuleCat.of ℤ ℤ) n).desc
   (Limits.Cofan.mk (ModuleCat.of ℤ (SC ℤ n M)) λ s=>
    ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (SC ℤ n M) (sG (R:=ℤ) (eSimp n s))))
 have jeι (n:ℕ) (s:S _⦋n⦌) (a:ℤ) :
  (fromKHom n).hom ((S.ιChainComplex (R:=ModuleCat.of ℤ ℤ) s).hom a)=a•sG (eSimp n s):= by
  have hcomp:S.ιChainComplex (R:=ModuleCat.of ℤ ℤ) s ≫ fromKHom n =
   ModuleCat.ofHom (LinearMap.toSpanSingleton ℤ (SC ℤ n M) (sG (R:=ℤ) (eSimp n s))):=
   (S.isColimitChainComplexXCofan (ModuleCat.of ℤ ℤ) n).fac _ ⟨s⟩
  exact cA (λ f=>f.hom a) hcomp
 have kt (n:ℕ) (J:SS n M) :
  toK n (sG J)=(S.ιChainComplex (R:=ModuleCat.of ℤ ℤ) ((eSimp n).symm J)).hom (1:ℤ):= by
  simp only[toK,sG,Finsupp.linearCombination_single];exact (K.X n).isModule.one_smul _
 have kY (n:ℕ) (x:K.X n):toK n ((fromKHom n).hom x)=x:= by
  let g:K.X n ⟶ K.X n:=fromKHom n ≫ ModuleCat.ofHom (toK n)
  have hg:g=𝟙 (K.X n):= by
   apply S.chainComplex_hom_ext
   intro s;apply ModuleCat.hom_ext
   apply lE
   intro a
   change toK n ((fromKHom n).hom ((S.ιChainComplex (R:=ModuleCat.of ℤ ℤ) s).hom a)) =
    (S.ιChainComplex (R:=ModuleCat.of ℤ ℤ) s).hom a
   rw[jeι,map_zsmul,kt,Equiv.symm_apply_apply]
   have hsm:a•(S.ιChainComplex (R:=ModuleCat.of ℤ ℤ) s).hom (1:ℤ) =
    (S.ιChainComplex (R:=ModuleCat.of ℤ ℤ) s).hom (a•(1:ℤ)):=
    (map_zsmul (S.ιChainComplex (R:=ModuleCat.of ℤ ℤ) s).hom a (1:ℤ)).symm
   rw[show a•(S.ιChainComplex (R:=ModuleCat.of ℤ ℤ) s).hom (1:ℤ) =
    (S.ιChainComplex (R:=ModuleCat.of ℤ ℤ) s).hom (a•(1:ℤ)) from hsm]
   simp
  exact cA (λ f=>f.hom x) hg
 have h_from_to (n:ℕ) (c:SC ℤ n M):(fromKHom n).hom (toK n c)=c:= by
  have hcomp:(fromKHom n).hom.comp (toK n)=LinearMap.id:= by
   apply xt;intro J
   change (fromKHom n).hom (toK n (sG J))=sG J;rw[kt,jeι,oS,Equiv.apply_symm_apply]
  exact cA (λ f=>f c) hcomp
 have h_eSimp_δ (n:ℕ) (i:Fin (n+2)) (J:SS (n+1) M) :
  eSimp n (S.δ i ((eSimp (n+1)).symm J))=z8 i J:= by
  ext t;change J (stdSimplex.map (SimplexCategory.δ i) t)=J (zn i t);congr 1;ext r;change (stdSimplex.map (SimplexCategory.δ i) t).1 r=(zn i t).1 r;rw[x3];simp only[stdSimplex.map,FunOnFinite.linearMap_apply_apply]
  change ∑ j∈Finset.univ.filter (λ j=>(SimplexCategory.δ i) j=r),t.1 j =
   Fin.insertNth (α:=λ _=>ℝ) i (0:ℝ) t.1 r
  by_cases h:r=i
  · subst r
    rw[Fin.insertNth_apply_same];apply Finset.sum_eq_zero
    intro j hj;have hne:(SimplexCategory.δ i) j ≠ i:=Fin.succAbove_ne i j;exact absurd (Finset.mem_filter.mp hj).2 hne
  · obtain ⟨j,rfl⟩:=fSA2 h
    rw[Fin.insertNth_apply_succAbove];rw[Finset.sum_eq_single j]
    · intro k hk hkj
      exact absurd (i.succAbove_right_injective (Finset.mem_filter.mp hk).2) hkj
    · intro hj
      exact absurd (Finset.mem_filter.mpr ⟨fU j,by change i.succAbove j=i.succAbove j;rfl⟩) hj
 have gA (n:ℕ) (c:SC ℤ (n+1) M) :
  (fromKHom n).hom ((K.d (n+1) n).hom (toK (n+1) c))=sB ℤ n M c:= by
  have hcomp:((fromKHom n).hom.comp (K.d (n+1) n).hom).comp (toK (n+1))=sB ℤ n M:= by
   apply xt;intro J
   change (fromKHom n).hom ((K.d (n+1) n).hom (toK (n+1) (sG J)))=sB ℤ n M (sG J);rw[kt,sBg];have hd:=cA (λ f=>f.hom (1:ℤ))
    (S.ιChainComplex_d (R:=ModuleCat.of ℤ ℤ) ((eSimp (n+1)).symm J))
   simp only[ModuleCat.hom_comp,LinearMap.comp_apply,ModuleCat.hom_sum,
    LinearMap.sum_apply,ModuleCat.hom_smul,LinearMap.smul_apply] at hd
   rw[hd,mSm];apply fC rfl;intro i _
   have hsm:(fromKHom n).hom ((-1:ℤ) ^ i.1 •
    (S.ιChainComplex (R:=ModuleCat.of ℤ ℤ) (S.δ i ((eSimp (n+1)).symm J))).hom 1) =
    (-1:ℤ) ^ i.1•(fromKHom n).hom
    ((S.ιChainComplex (R:=ModuleCat.of ℤ ℤ) (S.δ i ((eSimp (n+1)).symm J))).hom 1):=
    map_zsmul (fromKHom n).hom _ _
   rw[hsm,jeι,oS,h_eSimp_δ]
  exact cA (λ f=>f c) hcomp
 have h_d_comm_rev (n:ℕ) (x:K.X (n+1)) :
  (K.d (n+1) n).hom x=toK n (sB ℤ n M ((fromKHom (n+1)).hom x)):= by
  rw[<- gA n ((fromKHom (n+1)).hom x),kY,kY]
 change Limits.IsZero (K.homology 4)
 have hEx:K.ExactAt 4:= by
  rw[HomologicalComplex.exactAt_iff' K 5 4 3 (by simp) (by simp)];rw[ShortComplex.moduleCat_exact_iff]
  intro x hx;change (K.d 4 3).hom x=0 at hx
  have hz:sB ℤ 3 M ((fromKHom 4).hom x)=0:= by
   have h:=gA 3 ((fromKHom 4).hom x);rw[kY 4 x] at h;rw[<- h,hx,mZ]
  obtain ⟨w,hw⟩:=hex ((fromKHom 4).hom x) hz;refine ⟨toK 5 w,?_⟩
  change (K.d 5 4).hom (toK 5 w)=x;rw[h_d_comm_rev 4 (toK 5 w),h_from_to 5 w,hw,kY 4 x]
 exact hEx.isZero_homology
abbrev b7 (k:ℕ) (V:Type*):=(Fin (k+1)->V) →₀ ℤ
def a0 {k:ℕ}{V:Type*} (v:Fin (k+1)->V):b7 k V:=
 Finsupp.single v 1
def a8 {k:ℕ}{V:Type*} (i:Fin (k+2)) (v:Fin (k+2)->V):Fin (k+1)->V:=
 v ∘ i.succAbove
def a1 (k:ℕ) (V:Type*):b7 (k+1) V →ₗ[ℤ] b7 k V:=
 fLC ℤ (λ v=>∑ i:Fin (k+2),(-1:ℤ) ^ i.1•a0 (a8 i v))
@[simp]
lemma q_24 {k:ℕ}{V:Type*} (v:Fin (k+2)->V) :
 a1 k V (a0 v)=∑ i:Fin (k+2),(-1:ℤ) ^ i.1•a0 (a8 i v):= by
 simp[a1,a0]
lemma g5 (k:ℕ) (V:Type*) :
 (a1 k V).comp (a1 (k+1) V)=0:= by
 apply Finsupp.lhom_ext'
 intro v;ext a
 have ty:a1 k V (a1 (k+1) V (a0 v))=0:= by
  rw[q_24,mSm];simp_rw[mS1,q_24,fSS2,sSL,<- sPA];apply vg k (λ a b=>a0 (a8 b (a8 a v)))
  intro i j hij;congr 1;ext r;change v (i.castSucc.succAbove (j.succAbove r))=v (j.succ.succAbove (i.succAbove r));congr 1;ext;simp only[Fin.succAbove,Fin.lt_def,Fin.val_castSucc,Fin.val_succ]
  split_ifs <;> simp_all <;> omega
 have:=cA (λ c:b7 k V=>c a) ty
 simpa [a0] using this
def d6 (V:Type*):b7 0 V →ₗ[ℤ] ℤ:=
 fLC ℤ (λ _=>(1:ℤ))
@[simp]
lemma j5 {V:Type*} (v:Fin 1->V):d6 V (a0 v)=1:= by simp[d6,a0]
lemma j6 (V:Type*):(d6 V).comp (a1 0 V)=0:= by ext v;simp only[LinearMap.comp_apply,LinearMap.zero_apply,Finsupp.lsingle_apply];change d6 V (a1 0 V (a0 v))=0;rw[q_24,Fin.sum_univ_two];simp[map_add]
def b4 {k:ℕ}{V:Type*} (b:V):b7 k V →ₗ[ℤ] b7 (k+1) V:=
 fLC ℤ (λ v=>a0 (Fin.cons b v))
@[simp]
lemma q_58 {k:ℕ}{V:Type*} (b:V) (v:Fin (k+1)->V) :
 b4 b (a0 v)=a0 (Fin.cons b v):= by
 simp[b4,a0]
lemma j7 {V:Type*} (b:V) (c:b7 0 V) :
 a1 0 V (b4 b c)=c-d6 V c•a0 (λ _:Fin 1=>b):= by
 have:(a1 0 V).comp (b4 b) =
  LinearMap.id-(LinearMap.smulRight (d6 V) (a0 (λ _:Fin 1=>b))):= by
  apply xt;intro v
  change a1 0 V (b4 b (a0 v))=a0 v-d6 V (a0 v)•a0 (λ _=>b);rw[q_58,q_24,Fin.sum_univ_two,j5,oS];simp only[Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_smul]
  have h0:a8 0 (Fin.cons b v)=v:= by ext i;simp[a8]
  have h1:a8 1 (Fin.cons b v)=λ _=>b:= by ext i;fin_cases i;simp[a8]
  rw[h0,h1,sEN]
 exact cA (λ f=>f c) this
lemma uC {k:ℕ}{V:Type*} (b:V) (c:b7 (k+1) V) :
 a1 (k+1) V (b4 b c)=c-b4 b (a1 k V c):= by
 have:(a1 (k+1) V).comp (b4 b)=LinearMap.id-(b4 b).comp (a1 k V):= by
  apply xt;intro v
  change a1 (k+1) V (b4 b (a0 v))=a0 v-b4 b (a1 k V (a0 v));rw[q_58,q_24,fSS,q_24,mSm]
  have h0:a8 0 (Fin.cons b v)=v:= by ext i;simp[a8]
  rw[h0];simp only[Fin.val_zero,pow_zero,one_smul,sub_eq_add_neg,<- Finset.sum_neg_distrib];congr 1;congr 1;ext j;rw[mS1,q_58,Fin.val_succ,sOS]
  have hj:a8 j.succ (Fin.cons b v)=Fin.cons b (a8 j v):= by
   ext r
   cases r using Fin.cases with
   | zero=>simp[a8]
   | succ s=>simp[a8]
  rw[hj,mul_neg_one,neg_smul]
 exact cA (λ f=>f c) this
def a7 {k:ℕ}{V:Type*}[AG V][Module ℝ V]
 (v:Fin (k+1)->V):V:=
 ((k+1:ℝ)⁻¹)•∑ i:Fin (k+1),v i
def ya (k:ℕ) (V:Type*)[AG V][Module ℝ V] :
 b7 k V →ₗ[ℤ] b7 k V:=
 match k with
 | 0=>LinearMap.id
 | k+1=>
  fLC ℤ (λ v=>b4 (a7 v) (ya k V (a1 k V (a0 v))))
@[simp]
lemma f1 (V:Type*)[AG V][Module ℝ V] :
 ya 0 V=LinearMap.id:=rfl
lemma wc {k:ℕ}{V:Type*}[AG V][Module ℝ V]
 (v:Fin (k+2)->V) :
 ya (k+1) V (a0 v)=b4 (a7 v) (ya k V (a1 k V (a0 v))):= by
 simp[ya,a0]
lemma vP (k:ℕ) (V:Type*)[AG V][Module ℝ V] :
 (a1 k V).comp (ya (k+1) V)=(ya k V).comp (a1 k V):= by
 induction k with
 | zero=>
  apply xt;intro v
  change a1 0 V (ya 1 V (a0 v))=ya 0 V (a1 0 V (a0 v));rw[wc,f1,lI,j7]
  have qs:d6 V (a1 0 V (a0 v))=0:=
   cA (λ f=>f (a0 v)) (j6 V)
  rw[qs,zS,sZ0]
 | succ k ih=>
  apply xt;intro v
  change a1 (k+1) V (ya (k+2) V (a0 v)) =
   ya (k+1) V (a1 (k+1) V (a0 v))
  rw[wc,uC]
  have h0:a1 k V (ya (k+1) V (a1 (k+1) V (a0 v)))=0:= by
   rw[show a1 k V (ya (k+1) V (a1 (k+1) V (a0 v))) =
    ((a1 k V).comp (ya (k+1) V)) (a1 (k+1) V (a0 v)) from rfl]
   rw[ih];change ya k V (((a1 k V).comp (a1 (k+1) V)) (a0 v))=0;rw[g5,lZA,mZ]
  rw[h0,mZ,sZ0]
def yJ (k:ℕ) (V:Type*)[AG V][Module ℝ V] :
 b7 k V →ₗ[ℤ] b7 (k+1) V:=
 match k with
 | 0=>0
 | k+1=>
  fLC ℤ (λ v=>
   b4 (a7 v) (a0 v-ya (k+1) V (a0 v)-yJ k V (a1 k V (a0 v))))
@[simp]
lemma g6 (V:Type*)[AG V][Module ℝ V]:yJ 0 V=0:=rfl
lemma vd {k:ℕ}{V:Type*}[AG V][Module ℝ V]
 (v:Fin (k+2)->V) :
 yJ (k+1) V (a0 v) =
  b4 (a7 v)
   (a0 v-ya (k+1) V (a0 v)-yJ k V (a1 k V (a0 v))):= by
 simp[yJ,a0]
lemma j8 (k:ℕ) (V:Type*)[AG V][Module ℝ V] :
 (a1 (k+1) V).comp (yJ (k+1) V)+(yJ k V).comp (a1 k V) =
  LinearMap.id-ya (k+1) V:= by
 induction k with
 | zero=>
  apply xt;intro v
  change a1 1 V (yJ 1 V (a0 v))+yJ 0 V (a1 0 V (a0 v)) =
   a0 v-ya 1 V (a0 v)
  rw[g6,lZA,aZ,vd,g6,
   lZA,sZ0,uC,mSb]
  have hbd:a1 0 V (a0 v)-a1 0 V (ya 1 V (a0 v))=0:= by
   have:=cA (λ f=>f (a0 v)) (vP 0 V)
   simp only[LinearMap.comp_apply,f1,LinearMap.id_apply] at this;rw[this,sSf]
  rw[hbd,mZ,sZ0]
 | succ k ih=>
  apply xt;intro v
  change a1 (k+2) V (yJ (k+2) V (a0 v))+yJ (k+1) V (a1 (k+1) V (a0 v)) =
   a0 v-ya (k+2) V (a0 v)
  rw[vd,uC];have hzero:a1 (k+1) V
   (a0 v-ya (k+2) V (a0 v)-yJ (k+1) V (a1 (k+1) V (a0 v)))=0:= by
   rw[mSb,mSb];have h1:=cA (λ f=>f (a0 v)) (vP (k+1) V);simp only[LinearMap.comp_apply] at h1;rw[h1];have h2:=cA (λ f=>f (a1 (k+1) V (a0 v))) ih
   simp only[LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
    LinearMap.id_apply] at h2
   have hdd:a1 k V (a1 (k+1) V (a0 v))=0:=
    cA (λ f=>f (a0 v)) (g5 k V)
   rw[hdd,mZ,aZ] at h2;rw[h2,sSf]
  rw[hzero,mZ,sZ0,sub_add_cancel]
def b5 (k:ℕ) {V W:Type*} (f:V->W) :
 b7 k V →ₗ[ℤ] b7 k W:=
 Finsupp.lmapDomain ℤ ℤ (λ v=>f ∘ v)
@[simp]
lemma q_6 {k:ℕ}{V W:Type*} (f:V->W) (v:Fin (k+1)->V) :
 b5 k f (a0 v)=a0 (f ∘ v):= by
 simp[b5,a0]
lemma ug (k:ℕ) {V W:Type*} (f:V->W) :
 (b5 k f).comp (a1 k V)=(a1 k W).comp (b5 (k+1) f):= by
 apply xt;intro v
 change b5 k f (a1 k V (a0 v))=a1 k W (b5 (k+1) f (a0 v));rw[q_24,mSm,q_6,q_24];congr 1;ext i;rw[mS1,q_6];rfl
lemma uh {k:ℕ}{V W:Type*} (f:V->W) (b:V) (c:b7 k V) :
 b5 (k+1) f (b4 b c)=b4 (f b) (b5 k f c):= by
 have:(b5 (k+1) f).comp (b4 b)=(b4 (f b)).comp (b5 k f):= by
  apply xt;intro v
  change b5 (k+1) f (b4 b (a0 v))=b4 (f b) (b5 k f (a0 v));rw[q_58,q_6,q_6,q_58];congr 1;ext r;cases r using Fin.cases <;> simp
 exact cA (λ g=>g c) this
lemma u7 (k:ℕ) {V W:Type*}[AG V][Module ℝ V]
 [AG W][Module ℝ W] (f:V →ₗ[ℝ] W) :
 (b5 k f).comp (ya k V)=(ya k W).comp (b5 k f):= by
 induction k with
 | zero=>simp[ya]
 | succ k ih=>
  apply xt;intro v
  change b5 (k+1) f (ya (k+1) V (a0 v)) =
   ya (k+1) W (b5 (k+1) f (a0 v))
  rw[wc,uh,q_6,wc]
  have hb:f (a7 v)=a7 (f ∘ v):= by simp[a7,map_smul,map_sum]
  rw[hb];congr 1;have h1:=cA (λ g=>g (a1 k V (a0 v))) ih;simp only[LinearMap.comp_apply] at h1;rw[h1];have h2:=cA (λ g=>g (a0 v)) (ug k f);simp only[LinearMap.comp_apply,q_6] at h2;rw[h2]
lemma j9 (k:ℕ) {V W:Type*}[AG V][Module ℝ V]
 [AG W][Module ℝ W] (f:V →ₗ[ℝ] W) :
 (b5 (k+1) f).comp (yJ k V)=(yJ k W).comp (b5 k f):= by
 induction k with
 | zero=>simp[yJ]
 | succ k ih=>
  apply xt;intro v
  change b5 (k+2) f (yJ (k+1) V (a0 v)) =
   yJ (k+1) W (b5 (k+1) f (a0 v))
  rw[vd,uh,q_6,vd]
  have hb:f (a7 v)=a7 (f ∘ v):= by simp[a7,map_smul,map_sum]
  rw[hb];congr 1;rw[mSb,mSb,q_6];congr 1
  · congr 1
    have:=cA (λ g=>g (a0 v)) (u7 (k+1) f)
    simpa only [lC,q_6] using this
  · have h1:=cA (λ g=>g (a1 k V (a0 v))) ih
    simp only[LinearMap.comp_apply] at h1;rw[h1];have h2:=cA (λ g=>g (a0 v)) (ug k f);simp only[LinearMap.comp_apply,q_6] at h2;rw[h2]
lemma uB {k:ℕ}{V:Type*}[AG V][Module ℝ V]
 (S:Set V) (hS:Convex ℝ S) :
 (∀ c:b7 k V,(∀ w∈c.support,∀ i,w i∈S) ->
  ∀ w∈(ya k V c).support,∀ i,w i∈S) /\
 (∀ c:b7 k V,(∀ w∈c.support,∀ i,w i∈S) ->
  ∀ w∈(yJ k V c).support,∀ i,w i∈S):= by
 have kp:∀ {m:ℕ} (b:V),b∈S->∀ c:b7 m V,
  (∀ w∈c.support,∀ i,w i∈S) ->
  ∀ w∈(b4 b c).support,∀ i,w i∈S:= by
  intro m b hb c hc w hw i;rw[b4,fLA] at hw;obtain ⟨u,hu,hwu⟩:=Finset.mem_biUnion.mp (Finsupp.support_sum hw)
  have:w=Fin.cons b u:= by
   have hne:=fMp hwu;rw[fSm,a0,fSA] at hne
   split_ifs at hne with heq
   · exact heq.symm
   · simp at hne
  subst this
  cases i using Fin.cases with
  | zero=>exact hb
  | succ j=>exact hc u hu j
 have kr:∀ {m:ℕ} (v:Fin (m+1)->V),(∀ i,v i∈S)->a7 v∈S:= by
  intro m v hv;unfold a7
  have hpos:(0:ℝ) < (m+1:ℝ):= by positivity
  rw[fSS2];refine hS.sum_mem (λ _ _=>inv_nonneg.mpr hpos.le) ?_ (λ i _=>hv i)
  simp[hpos.ne']
 have kq:∀ {m:ℕ} (c:b7 (m+1) V),
  (∀ w∈c.support,∀ i,w i∈S) ->
  ∀ w∈(a1 m V c).support,∀ i,w i∈S:= by
  intro m c hc w hw i;rw[a1,fLA] at hw;obtain ⟨u,hu,hwu⟩:=Finset.mem_biUnion.mp (Finsupp.support_sum hw);have hwu':=fMp hwu;rw[fSm] at hwu'
  have tw:w∈(∑ r:Fin (m+2),(-1:ℤ) ^ r.1•a0 (a8 r u)).support:= by
   rw[Finsupp.mem_support_iff]
   intro h0;exact hwu' (by simp[h0])
  obtain ⟨r,_,hwr⟩:=Finset.mem_biUnion.mp (Finsupp.support_finsetSum tw);have hne:=fMp hwr;rw[fSm,a0,fSA] at hne
  split_ifs at hne with heq
  · subst heq;exact hc u hu (r.succAbove i)
  · simp at hne
 have jt:∀ {m:ℕ} (c₁ c₂:b7 m V),
  (∀ w∈c₁.support,∀ i,w i∈S)->(∀ w∈c₂.support,∀ i,w i∈S) ->
  ∀ w∈(c₁ - c₂).support,∀ i,w i∈S:= by
  intro m c₁ c₂ h1 h2 w hw i;rcases Finset.mem_union.mp (Finsupp.support_sub hw) with h|h
  · exact h1 w h i
  · exact h2 w h i
 induction k with
 | zero=>
  constructor
  · intro c hc;simpa [ya] using hc
  · intro c _ w hw;simp[yJ] at hw
 | succ k ih=>
  constructor
  · intro c hc w hw i
    rw[ya,fLA] at hw;obtain ⟨v,hv,hwv⟩:=Finset.mem_biUnion.mp (Finsupp.support_sum hw);have hne:=fMp hwv;rw[fSm] at hne
    have kO:w∈(b4 (a7 v) (ya k V (a1 k V (a0 v)))).support:= by rw[Finsupp.mem_support_iff];intro h0;exact hne (by change c v•_=0;rw[h0,sSZ])
    refine kp (a7 v) (kr v (hc v hv)) _ ?_ w kO i
    exact ih.1 _ (kq (a0 v) λ u hu j=> by
     have:=Finsupp.support_single_subset hu
     rw[Finset.mem_singleton] at this;rw[this];exact hc v hv j)
  · intro c hc w hw i
    rw[yJ,fLA] at hw;obtain ⟨v,hv,hwv⟩:=Finset.mem_biUnion.mp (Finsupp.support_sum hw);have hne:=fMp hwv;rw[fSm] at hne
    have kO:w∈(b4 (a7 v)
     (a0 v-ya (k+1) V (a0 v)-yJ k V (a1 k V (a0 v)))).support:= by
     rw[Finsupp.mem_support_iff];intro h0;exact hne (by change c v•_=0;rw[h0,sSZ])
    have gG:∀ u∈(a0 v).support,∀ j,u j∈S:=λ u hu j=> by
     have:=Finsupp.support_single_subset hu
     rw[Finset.mem_singleton] at this;rw[this];exact hc v hv j
    have hsd_gen:∀ u∈(ya (k+1) V (a0 v)).support,∀ j,u j∈S:= by
     intro u hu j;rw[wc] at hu;exact kp (a7 v) (kr v (hc v hv)) _
      (ih.1 _ (kq (a0 v) gG)) u hu j
    refine kp (a7 v) (kr v (hc v hv)) _
     (jt _ _ (jt _ _ gG hsd_gen)
      (ih.2 _ (kq (a0 v) gG))) w kO i
def b1 {k:ℕ}{V:Type*}[SeminormedAddCommGroup V]
 (v:Fin (k+1)->V):ℝ:=
 Finset.univ.sup' Finset.univ_nonempty (λ p:Fin (k+1) × Fin (k+1)=>‖v p.1-v p.2‖)
lemma vO {k:ℕ}{V:Type*}[SeminormedAddCommGroup V]
 (v:Fin (k+1)->V) (i j:Fin (k+1)):‖v i-v j‖<=b1 v:=
 Finset.le_sup' (f:=λ p:Fin (k+1) × Fin (k+1)=>‖v p.1-v p.2‖) (fU (i,j))
lemma vc {k:ℕ}{V:Type*}[SeminormedAddCommGroup V]
 (v:Fin (k+1)->V):0<=b1 v:=
 le_trans (norm_nonneg _) (vO v 0 0)
lemma k0 {k:ℕ}{V:Type*}[SeminormedAddCommGroup V]
 (i:Fin (k+2)) (v:Fin (k+2)->V):b1 (a8 i v)<=b1 v:= by
 apply Finset.sup'_le
 intro p _;exact vO v (i.succAbove p.1) (i.succAbove p.2)
lemma tE {k:ℕ}{V:Type*}[SeminormedAddCommGroup V][NormedSpace ℝ V]
 (v:Fin (k+1)->V) (c:Fin (k+1)) :
 ‖a7 v-v c‖<=(k:ℝ) / (k+1:ℝ)*b1 v:= by
 have hpos:(0:ℝ) < (k+1:ℝ):= by positivity
 have hrewrite:a7 v-v c=(k+1:ℝ)⁻¹•∑ i:Fin (k+1),(v i-v c):= by
  rw[a7,Finset.sum_sub_distrib,smul_sub,Finset.sum_const,Finset.card_univ,
   Fintype.card_fin,<- Nat.cast_smul_eq_nsmul ℝ,sSL,Nat.cast_add,Nat.cast_one,
   inv_mul_cancel₀ hpos.ne',oS]
 rw[hrewrite,sNS,rNA,abs_of_pos (inv_pos.mpr hpos)]
 calc (k+1:ℝ)⁻¹*‖∑ i:Fin (k+1),(v i-v c)‖
  <= (k+1:ℝ)⁻¹*∑ i:Fin (k+1),‖v i-v c‖:=
     mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hpos.le)
  _= (k+1:ℝ)⁻¹*∑ i∈Finset.univ.erase c,‖v i-v c‖:= by
      congr 1;rw[<- Finset.add_sum_erase _ _ (fU c)];simp
  _<= (k+1:ℝ)⁻¹*∑ _i∈Finset.univ.erase c,b1 v:=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum λ i _=>vO v i c)
       (inv_nonneg.mpr hpos.le)
  _= (k+1:ℝ)⁻¹*((k:ℝ)*b1 v):= by
      rw[Finset.sum_const,Finset.card_erase_of_mem (fU c),
       Finset.card_univ,Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul]
  _= (k:ℝ) / (k+1:ℝ)*b1 v:= by ring
lemma uy {k:ℕ}{V:Type*}[SeminormedAddCommGroup V]
 [NormedSpace ℝ V] (v:Fin (k+1)->V) {x:V} (hx:x∈convexHull ℝ (range v)) :
 ‖a7 v-x‖<=(k:ℝ) / (k+1:ℝ)*b1 v:= by
 have hconv:Convex ℝ (closedBall (a7 v) ((k:ℝ) / (k+1:ℝ)*b1 v)):=
  convex_closedBall _ _
 have hsub:range v⊆closedBall (a7 v) ((k:ℝ) / (k+1:ℝ)*b1 v):= by
  rintro _ ⟨c,rfl⟩
  rw[Metric.mem_closedBall,dist_comm,dist_eq_norm];exact tE v c
 have hmem:=convexHull_min hsub hconv hx;rw[Metric.mem_closedBall,dist_comm,dist_eq_norm] at hmem;exact hmem
def aI (m k:ℕ) (V:Type*)[AG V][Module ℝ V] :
 b7 k V →ₗ[ℤ] b7 k V:=
 match m with
 | 0=>LinearMap.id
 | m+1=>(ya k V).comp (aI m k V)
def a2 (k:ℕ):Fin (k+1)->(Fin (k+1)->ℝ):=
 λ i=>(sV i).1
def b3 {R:Type*}[CR R]{k m:ℕ}
 {X:Type*}[TS X] (J:SS m X) :
 b7 k (Fin (m+1)->ℝ) →ₗ[ℤ] SC R k X:=
 fLC ℤ (λ v=>
  if h:∀ i,v i∈stdSimplex ℝ (Fin (m+1)) then
   sG (J.comp (a6 (λ i=>⟨v i,h i⟩)))
  else 0)
lemma w4 {R:Type*}[CR R]{k m:ℕ}
 {X:Type*}[TS X] (J:SS m X)
 (v:Fin (k+1)->(Fin (m+1)->ℝ))
 (hv:∀ i,v i∈stdSimplex ℝ (Fin (m+1))) :
 b3 (R:=R) J (a0 v)=sG (J.comp (a6 (λ i=>⟨v i,hv i⟩))):= by
 simp[b3,a0,hv]
lemma g7 {R:Type*}[CR R]{k m:ℕ}
 {X:Type*}[TS X] (J:SS m X)
 (c:b7 (k+1) (Fin (m+1)->ℝ))
 (hc:∀ v∈c.support,∀ i,v i∈stdSimplex ℝ (Fin (m+1))) :
 sB R k X (b3 (R:=R) J c)=b3 (R:=R) J (a1 k _ c):= by
 rw[<- Finsupp.sum_single c];rw[Finsupp.sum,mSm,mSm,mSm,mSm];congr 1;ext v
 by_cases hv:v∈c.support
 · have hmem:=hc v hv
   have:Finsupp.single v (c v)=c v•a0 v:= by simp[a0]
   rw[this,map_zsmul,map_zsmul,map_zsmul,map_zsmul];congr 1;congr 1;rw[w4 J v hmem,sBg,q_24,mSm];apply fC rfl;intro i _
   have hfi:∀ j,a8 i v j∈stdSimplex ℝ (Fin (m+1)):=λ j=>hmem (i.succAbove j);rw[map_zsmul,w4 J (a8 i v) hfi,<- Int.cast_smul_eq_zsmul R];simp only[Int.cast_pow,Int.cast_neg,Int.cast_one];congr 1;unfold z8;rw[cCA,xT];rfl
 · have:c v=0:=Finsupp.notMem_support_iff.mp hv
   simp[this]
lemma uv {R:Type*}[CR R]{k m:ℕ}
 {X:Type*}[TS X] (J:SS (m+1) X) (i:Fin (m+2))
 (c:b7 k (Fin (m+1)->ℝ)) :
 b3 (R:=R) (z8 i J) c =
  b3 (R:=R) J (b5 k (Fin.insertNth i (0:ℝ)) c):= by
 let L:(Fin (m+1)->ℝ) →ₗ[ℝ] (Fin (m+2)->ℝ):=
  { toFun:=λ x=>Fin.insertNth i (0:ℝ) x
    map_add':=λ x y=> by
     ext r;by_cases hr:r=i
     · subst r;simp
     · obtain ⟨j,rfl⟩:=fSA2 hr;simp
    map_smul':=λ a x=> by
     ext r;by_cases hr:r=i
     · subst r;simp
     · obtain ⟨j,rfl⟩:=fSA2 hr;simp }
 have hcomp:b3 (R:=R) (z8 i J)=(b3 (R:=R) J).comp (b5 k L):= by
  apply xt;intro v
  change b3 (R:=R) (z8 i J) (a0 v)=b3 (R:=R) J (b5 k L (a0 v));rw[q_6]
  have hiff:(∀ j,v j∈stdSimplex ℝ (Fin (m+1))) <->
   (∀ j,(L ∘ v) j∈stdSimplex ℝ (Fin (m+2))):= by
   constructor
   · intro hv j
     have hEq:L (v j)=(zn i ⟨v j,hv j⟩).1:=(x3 i ⟨v j,hv j⟩).symm;change L (v j)∈_;rw[hEq];exact (zn i ⟨v j,hv j⟩).2
   · intro hLv j
     have hmem:=hLv j;constructor
     · intro r
       have:=hmem.1 (i.succAbove r)
       simpa [L] using this
     · have tw:=hmem.2
       rw[Fin.sum_univ_succAbove _ i] at tw;simpa [L] using tw
  by_cases hv:∀ j,v j∈stdSimplex ℝ (Fin (m+1))
  · rw[w4 _ v hv,w4 _ (L ∘ v) (hiff.mp hv)]
    congr 1;unfold z8;rw[cCA];congr 1;ext t r;simp only[ContinuousMap.comp_apply,a6,ContinuousMap.coe_mk,Function.comp_apply];have hfa:=cSA (x3 i ⟨xX (λ i=>v i) t,w5 (λ i=>⟨v i,hv i⟩) t⟩) r;change ((zn i) ⟨xX (λ i=>v i) t,_⟩).1 r=xX (λ i=>L (v i)) t r;rw[hfa]
    change Fin.insertNth (α:=λ _=>ℝ) i (0:ℝ) (∑ j,t.1 j•v j) r =
     (∑ j,t.1 j•L (v j)) r
    have:=cSA (mSm L (λ j=>t.1 j•v j) Finset.univ) r
    simp only[map_smul] at this;exact this
  · have hLv:¬ ∀ j,(L ∘ v) j∈stdSimplex ℝ (Fin (m+2)):=mt hiff.mpr hv
    rw[b3,b3,fLA,fLA];unfold a0
    rw[Finsupp.sum_single_index (by simp),Finsupp.sum_single_index (by simp)];simp only[one_smul,dif_neg hv];rw[dif_neg hLv]
 exact cA (λ g=>g c) hcomp
def wR (R:Type*)[CR R] (k:ℕ) (X:Type*)[TS X] :
 SC R k X →ₗ[R] SC R k X:=
 fLC R (λ J=>b3 (R:=R) J (ya k _ (a0 (a2 k))))
def sT (R:Type*)[CR R] (k:ℕ) (X:Type*)[TS X] :
 SC R k X →ₗ[R] SC R (k+1) X:=
 fLC R (λ J=>b3 (R:=R) J (yJ k _ (a0 (a2 k))))
lemma xA (k:ℕ) (i:Fin (k+1)) :
 a2 k i∈stdSimplex ℝ (Fin (k+1)):=(sV i).2
lemma uD (k:ℕ) :
 ∀ w∈(ya k _ (a0 (a2 k))).support,∀ i,w i∈stdSimplex ℝ (Fin (k+1)):=
 (uB _ (convex_stdSimplex ℝ (Fin (k+1)))).1 (a0 (a2 k))
  (λ u hu i=> by
   have:=Finsupp.support_single_subset hu
   rw[Finset.mem_singleton] at this;subst this;exact xA k i)
lemma ui (k:ℕ) :
 ∀ w∈(yJ k _ (a0 (a2 k))).support,∀ i,w i∈stdSimplex ℝ (Fin (k+1)):=
 (uB _ (convex_stdSimplex ℝ (Fin (k+1)))).2 (a0 (a2 k))
  (λ u hu i=> by
   have:=Finsupp.support_single_subset hu
   rw[Finset.mem_singleton] at this;subst this;exact xA k i)
lemma e7 {R:Type*}[CR R]{k:ℕ}{X:Type*}[TS X]
 (J:SS k X) :
 wR R k X (sG J)=b3 (R:=R) J (ya k _ (a0 (a2 k))):= by
 simp[wR,sG]
lemma f7 {R:Type*}[CR R]{k:ℕ}{X:Type*}[TS X]
 (J:SS k X) :
 sT R k X (sG J)=b3 (R:=R) J (yJ k _ (a0 (a2 k))):= by
 simp[sT,sG]
lemma uF {k:ℕ} (i:Fin (k+2)) :
 (Fin.insertNth i (0:ℝ)) ∘ a2 k=a8 i (a2 (k+1)):= by
 ext j r
 have:=cSA (x3 i (sV j)) r
 simpa [a2,a8,zn,a6,wy] using this.symm
lemma k1 (R:Type*)[CR R] (k:ℕ) (X:Type*)[TS X] :
 (sB R k X).comp (wR R (k+1) X)=(wR R k X).comp (sB R k X):= by
 apply xt;intro J
 change sB R k X (wR R (k+1) X (sG J))=wR R k X (sB R k X (sG J));rw[e7,g7 J _ (uD (k+1))];have h1:=cA (λ g=>g (a0 (a2 (k+1)))) (vP k _);simp only[LinearMap.comp_apply] at h1;rw[h1,q_24,mSm,mSm,sBg,mSm];apply fC rfl;intro i _
 rw[mS1 (wR R k X),e7,uv];rw[show (-1:R) ^ i.1•b3 (R:=R) J (b5 k (Fin.insertNth i (0:ℝ))
  (ya k (Fin (k+1)->ℝ) (a0 (a2 k)))) =
  b3 (R:=R) J ((-1:ℤ) ^ i.1•b5 k (Fin.insertNth i (0:ℝ))
   (ya k (Fin (k+1)->ℝ) (a0 (a2 k)))) by
  rw[map_zsmul,<- Int.cast_smul_eq_zsmul R];simp]
 congr 1;rw[map_zsmul];congr 1
 let L:(Fin (k+1)->ℝ) →ₗ[ℝ] (Fin (k+2)->ℝ):=
  { toFun:=λ x=>Fin.insertNth i (0:ℝ) x
    map_add':=λ x y=> by
     ext r;by_cases hr:r=i
     · subst r;simp
     · obtain ⟨j,rfl⟩:=fSA2 hr;simp
    map_smul':=λ a x=> by
     ext r;by_cases hr:r=i
     · subst r;simp
     · obtain ⟨j,rfl⟩:=fSA2 hr;simp }
 have jN:=cA (λ g=>g (a0 (a2 k))) (u7 k L);simp only[LinearMap.comp_apply,q_6] at jN;have qw:(Fin.insertNth (α:=λ _=>ℝ) i (0:ℝ))=⇑L:=rfl;rw[qw,jN];congr 2;exact (uF i).symm
lemma k2 (R:Type*)[CR R] (k:ℕ) (X:Type*)[TS X] :
 (sB R (k+1) X).comp (sT R (k+1) X)+(sT R k X).comp (sB R k X) =
  LinearMap.id-wR R (k+1) X:= by
 apply xt;intro J
 change sB R (k+1) X (sT R (k+1) X (sG J))+sT R k X (sB R k X (sG J)) =
  sG J-wR R (k+1) X (sG J)
 rw[f7,g7 J _ (ui (k+1)),e7]
 have hT_bdry:sT R k X (sB R k X (sG J)) =
  b3 (R:=R) J (yJ k _ (a1 k _ (a0 (a2 (k+1))))):= by
  rw[sBg,mSm,q_24,mSm,mSm];apply fC rfl;intro i _
  rw[mS1,f7,uv];rw[show (-1:R) ^ i.1•b3 (R:=R) J (b5 (k+1) (Fin.insertNth i (0:ℝ))
   (yJ k (Fin (k+1)->ℝ) (a0 (a2 k)))) =
   b3 (R:=R) J ((-1:ℤ) ^ i.1•b5 (k+1) (Fin.insertNth i (0:ℝ))
    (yJ k (Fin (k+1)->ℝ) (a0 (a2 k)))) by
   rw[map_zsmul,<- Int.cast_smul_eq_zsmul R];simp]
  congr 1;rw[map_zsmul];congr 1
  let L:(Fin (k+1)->ℝ) →ₗ[ℝ] (Fin (k+2)->ℝ):=
   { toFun:=λ x=>Fin.insertNth i (0:ℝ) x
     map_add':=λ x y=> by
      ext r;by_cases hr:r=i
      · subst r;simp
      · obtain ⟨j,rfl⟩:=fSA2 hr;simp
     map_smul':=λ a x=> by
      ext r;by_cases hr:r=i
      · subst r;simp
      · obtain ⟨j,rfl⟩:=fSA2 hr;simp }
  have jN:=cA (λ g=>g (a0 (a2 k))) (j9 k L);simp only[LinearMap.comp_apply,q_6] at jN;have qw:(Fin.insertNth (α:=λ _=>ℝ) i (0:ℝ))=⇑L:=rfl;rw[qw,jN];congr 2;exact uF i
 rw[hT_bdry,<- mA1];have gp:=cA (λ g=>g (a0 (a2 (k+1)))) (j8 k _)
 simp only[LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
  LinearMap.id_apply] at gp
 rw[gp,mSb];congr 1;rw[w4 J (a2 (k+1)) (xA (k+1))]
 have:a6 (λ i=>⟨a2 (k+1) i,xA (k+1) i⟩) =
  zR (z7 (k+1)):=wz
 rw[this,ContinuousMap.comp_id]
def sc (R:Type*)[CR R] (k:ℕ)
 (X:Type*)[TS X] (A:Set X):Submodule R (SC R k X):=
 Submodule.span R {c|∃ J:SS k X,range J⊆A/\c=sG J}
lemma msI {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X]{A:Set X}{c:SC R k X} :
 c∈sc R k X A<->∀ J∈c.support,range J⊆A:= by
 constructor
 · intro hc
   induction hc using Submodule.span_induction with
   | mem x hx=>
    obtain ⟨J,hσ,rfl⟩:=hx;intro b hτ
    have:=Finsupp.support_single_subset hτ
    rw[Finset.mem_singleton] at this;subst this;exact hσ
   | zero=>intro J hσ;simp at hσ
   | add x y _ _ hx hy=>
    intro J hσ;rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h|h
    · exact hx J h
    · exact hy J h
   | smul a x _ hx=>
    intro J hσ;exact hx J (Finsupp.support_smul hσ)
 · intro h
   rw[<- Finsupp.sum_single c,Finsupp.sum];apply sSm2
   intro J hσ
   have:Finsupp.single J (c J)=c J•sG J:= by simp[sG]
   rw[this];exact sSm _ _ (sSp ⟨J,h J hσ,rfl⟩)
lemma xi {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X]{A:Set X}{J:SS k X}
 (h:range J⊆A):sG (R:=R) J∈sc R k X A:=
 sSp ⟨J,h,rfl⟩
lemma ys {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X]{A:Set X}{c:SC R (k+1) X}
 (hc:c∈sc R (k+1) X A):sB R k X c∈sc R k X A:= by
 induction hc using Submodule.span_induction with
 | mem x hx=>
  obtain ⟨J,hσ,rfl⟩:=hx;rw[sBg];apply sSm2
  intro i _
  exact sSm _ _ (xi λ y ⟨t,ht⟩=>
   hσ ⟨zn i t,ht⟩)
 | zero=>simp
 | add _ _ _ _ hx hy=>rw[mA1];exact sA _ hx hy
 | smul _ _ _ hx=>rw[mS1];exact sSm _ _ hx
lemma k3 {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X]{A:Set X}{c:SC R k X}
 (hc:c∈sc R k X A):wR R k X c∈sc R k X A:= by
 induction hc using Submodule.span_induction with
 | mem x hx=>
  obtain ⟨J,hσ,rfl⟩:=hx;rw[e7,msI];intro a hτ;rw[b3,fLA] at hτ;obtain ⟨v,hv,hτv⟩:=Finset.mem_biUnion.mp (Finsupp.support_sum hτ);have hmem:=uD k v hv;have hne:=fMp hτv;rw[fSm] at hne;rw[dif_pos hmem] at hne;unfold sG at hne;rw[fSA] at hne
  split_ifs at hne with heq
  · subst heq;rintro _ ⟨t,rfl⟩;exact hσ ⟨_,rfl⟩
  · simp at hne
 | zero=>simp
 | add _ _ _ _ hx hy=>rw[mA1];exact sA _ hx hy
 | smul _ _ _ hx=>rw[mS1];exact sSm _ _ hx
lemma g8 {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X]{A:Set X}{c:SC R k X}
 (hc:c∈sc R k X A):sT R k X c∈sc R (k+1) X A:= by
 induction hc using Submodule.span_induction with
 | mem x hx=>
  obtain ⟨J,hσ,rfl⟩:=hx;rw[f7,msI];intro a hτ;rw[b3,fLA] at hτ;obtain ⟨v,hv,hτv⟩:=Finset.mem_biUnion.mp (Finsupp.support_sum hτ);have hmem:=ui k v hv;have hne:=fMp hτv;rw[fSm] at hne;rw[dif_pos hmem] at hne;unfold sG at hne;rw[fSA] at hne
  split_ifs at hne with heq
  · subst heq;rintro _ ⟨t,rfl⟩;exact hσ ⟨_,rfl⟩
  · simp at hne
 | zero=>simp
 | add _ _ _ _ hx hy=>rw[mA1];exact sA _ hx hy
 | smul _ _ _ hx=>rw[mS1];exact sSm _ _ hx
def a5 (R:Type*)[CR R] (m k:ℕ)
 (X:Type*)[TS X]:SC R k X →ₗ[R] SC R k X:=
 match m with
 | 0=>LinearMap.id
 | m+1=>(wR R k X).comp (a5 R m k X)
lemma k4 {R:Type*}[CR R] (m k:ℕ)
 {X:Type*}[TS X] (J:SS k X) :
 a5 R m k X (sG J)=b3 (R:=R) J (aI m k _ (a0 (a2 k))):= by
 induction m with
 | zero=>
  simp only[a5,LinearMap.id_apply,aI]
  rw[w4 J (a2 k) (xA k)];rw[show a6 (λ i=>⟨a2 k i,xA k i⟩) =
   zR (z7 k) from wz,ContinuousMap.comp_id]
 | succ m ih=>
  change wR R k X (a5 R m k X (sG J)) =
   b3 (R:=R) J (ya k _ (aI m k _ (a0 (a2 k))))
  rw[ih]
  have hmem:∀ w∈(aI m k _ (a0 (a2 k))).support,
   ∀ i,w i∈stdSimplex ℝ (Fin (k+1)):= by
   clear ih
   induction m with
   | zero=>
    intro w hw i;simp only[aI,LinearMap.id_apply,a0] at hw
    have:=Finsupp.support_single_subset hw
    rw[Finset.mem_singleton] at this;subst this;exact xA k i
   | succ m ihm=>
    exact (uB _ (convex_stdSimplex ℝ (Fin (k+1)))).1 _ ihm
  let c:=aI m k _ (a0 (a2 k));change wR R k X (b3 (R:=R) J c)=b3 (R:=R) J (ya k _ c);rw[<- Finsupp.sum_single c,Finsupp.sum,mSm,mSm,mSm,mSm];congr 1;ext v
  by_cases hv:v∈c.support
  · have hmv:=hmem v hv
    have:Finsupp.single v (c v)=c v•a0 v:= by simp[a0]
    rw[this,map_zsmul,map_zsmul,map_zsmul,map_zsmul];congr 1;rw[w4 J v hmv,e7]
    let L:(Fin (k+1)->ℝ) →ₗ[ℝ] (Fin (k+1)->ℝ):=
     { toFun:=λ t=>∑ i:Fin (k+1),t i•v i
       map_add':=λ x y=> by simp[add_smul,Finset.sum_add_distrib]
       map_smul':=λ a x=> by simp[mul_smul,Finset.smul_sum] }
    have hLv:L ∘ a2 k=v:= by
     ext i r
     simp only[Function.comp_apply,L,LinearMap.coe_mk,AddHom.coe_mk,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,a2,sV,stdSimplex.vertex]
     rw[Finset.sum_eq_single i]
     · simp
     · intro x _ hxi;simp[Pi.single_eq_of_ne hxi]
     · intro hi;exact absurd (fU i) hi
    have jN:=cA (λ g=>g (a0 (a2 k))) (u7 k L);simp only[LinearMap.comp_apply,q_6,hLv] at jN;rw[<- jN]
    have q7:∀ d:b7 k (Fin (k+1)->ℝ),
     (∀ u∈d.support,∀ i,u i∈stdSimplex ℝ (Fin (k+1))) ->
     b3 (R:=R) (J.comp (a6 (λ i=>⟨v i,hmv i⟩))) d =
     b3 (R:=R) J (b5 k L d):= by
     intro d hd;rw[<- Finsupp.sum_single d,Finsupp.sum,mSm,mSm,mSm];congr 1;ext u
     by_cases hu:u∈d.support
     · have hmu:=hd u hu
       have:Finsupp.single u (d u)=d u•a0 u:= by simp[a0]
       rw[this,map_zsmul,map_zsmul,map_zsmul];congr 1;rw[q_6]
       have hLu:∀ i,(L ∘ u) i∈stdSimplex ℝ (Fin (k+1)):=λ i=>
        w5 (λ j=>⟨v j,hmv j⟩) ⟨u i,hmu i⟩
       rw[w4 _ u hmu,w4 _ (L ∘ u) hLu];congr 1;rw[cCA,wG];rfl
     · have:d u=0:=Finsupp.notMem_support_iff.mp hu
       simp[this]
    congr 1;exact q7 _ (uD k)
  · have:c v=0:=Finsupp.notMem_support_iff.mp hv
    simp[this]
def yn (R:Type*)[CR R]{a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (k:ℕ):Submodule R (SC R k X):=
 ⨆ i:a,sc R k X (cU i)
lemma k5 {R:Type*}[CR R]{a:Type*}{X:Type*}[TS X]
 {cU:a->Set X}{k:ℕ}{c:SC R k X}
 (hc:c∈yn R cU k):sT R k X c∈yn R cU (k+1):= by
 have hle:Submodule.map (sT R k X) (yn R cU k)<=yn R cU (k+1):= by
  rw[yn,Submodule.map_iSup];exact iSup_le λ i _ h=> by
   obtain ⟨x,hx,rfl⟩:=h;exact mIS i (g8 hx)
 exact hle ⟨c,hc,rfl⟩
def aS (k:ℕ) {V:Type*}[AG V][Module ℝ V]
 (v:Fin (k+1)->V):Set (Fin (k+1)->V):=
 match k with
 | 0=>{v}
 | k+1=>
  ⋃ r:Fin (k+2),Fin.cons (a7 v) '' aS k (a8 r v)
lemma tH (k:ℕ) {V:Type*}[AG V][Module ℝ V]
 (v:Fin (k+1)->V) :
 ((ya k V (a0 v)).support:Set _)⊆aS k v:= by
 induction k with
 | zero=>
  intro w hw;simp only[Finset.mem_coe,f1,LinearMap.id_apply,a0] at hw
  have:=Finsupp.support_single_subset hw
  rw[Finset.mem_singleton] at this;subst this;simp[aS]
 | succ k ih=>
  intro w hw;simp only[Finset.mem_coe] at hw;rw[wc,q_24,mSm,mSm] at hw;obtain ⟨r,_,hwr⟩:=Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw);rw[mS1,mS1] at hwr;have hne:=fMp hwr;rw[fSm] at hne
  have kO:w∈(b4 (a7 v) (ya k V (a0 (a8 r v)))).support:= by rw[Finsupp.mem_support_iff];intro h0;exact hne (by simp[h0])
  rw[b4,fLA] at kO;obtain ⟨u,hu,hwu⟩:=Finset.mem_biUnion.mp (Finsupp.support_sum kO)
  have hweq:w=Fin.cons (a7 v) u:= by
   have hne':=fMp hwu;rw[fSm] at hne';unfold a0 at hne';rw[fSA] at hne'
   split_ifs at hne' with heq
   · exact heq.symm
   · simp at hne'
  subst hweq;exact Set.mem_iUnion.mpr ⟨r,u,ih (a8 r v) hu,rfl⟩
lemma uA {k:ℕ}{V:Type*}[AG V][Module ℝ V]
 (S:Set V) (hS:Convex ℝ S) (v:Fin (k+1)->V) (hv:∀ i,v i∈S) :
 ∀ w∈aS k v,∀ i,w i∈S:= by
 induction k with
 | zero=>
  intro w hw i;rw[aS,Set.mem_singleton_iff] at hw;subst hw;exact hv i
 | succ k ih=>
  intro w hw i;rw[aS] at hw;obtain ⟨r,u,hu,rfl⟩:=Set.mem_iUnion.mp hw
  cases i using Fin.cases with
  | zero=>
   change a7 v∈S;unfold a7
   have hpos:(0:ℝ) < ((k+1:ℕ):ℝ)+1:= by positivity
   rw[fSS2];refine hS.sum_mem (λ _ _=>inv_nonneg.mpr hpos.le) ?_ (λ j _=>hv j)
   simp only[Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_add,Nat.cast_one]
   have hpos':(k:ℝ)+1+1 ≠ 0:= by positivity
   rw[mul_inv_cancel₀ hpos']
  | succ j=>exact ih (a8 r v) (λ s=>hv (r.succAbove s)) u hu j
lemma k6 {k:ℕ}{V:Type*}[SeminormedAddCommGroup V][NormedSpace ℝ V]
 (v:Fin (k+1)->V) :
 ∀ w∈aS k v,b1 w<=(k:ℝ) / (k+1:ℝ)*b1 v:= by
 induction k with
 | zero=>
  intro w hw;rw[aS,Set.mem_singleton_iff] at hw;subst hw
  have hd0:b1 w=0:= by
   apply le_antisymm _ (vc w)
   apply Finset.sup'_le;intro p _
   have:p.1=p.2:=(Fin.eq_zero p.1).trans (Fin.eq_zero p.2).symm
   simp[this]
  simp[hd0]
 | succ k ih=>
  intro w hw;rw[aS] at hw;obtain ⟨r,u,hu,rfl⟩:=Set.mem_iUnion.mp hw
  have jV:∀ j,u j∈convexHull ℝ (range v):=λ j=>
   uA (convexHull ℝ (range v)) (convex_convexHull ℝ _) (a8 r v)
    (λ s=>subset_convexHull ℝ _ ⟨r.succAbove s,rfl⟩) u hu j
  have h1:=k0 r v
  have h2:(k:ℝ) / (k+1:ℝ)*b1 (a8 r v) <=
   (k:ℝ) / (k+1:ℝ)*b1 v:=
   mul_le_mul_of_nonneg_left h1 (by positivity)
  apply Finset.sup'_le
  intro ⟨a,b⟩ _
  cases a using Fin.cases with
  | zero=>
   cases b using Fin.cases with
   | zero=>simp;exact mul_nonneg (by positivity) (vc v)
   | succ j=>
    simpa [Nat.cast_add,Nat.cast_one,sAA] using uy v (jV j)
  | succ i=>
   cases b using Fin.cases with
   | zero=>
    rw[norm_sub_rev];simpa [Nat.cast_add,Nat.cast_one,sAA] using uy v (jV i)
   | succ j=>
    calc ‖u i-u j‖
     <= b1 u:=vO u i j
     _<= (k:ℝ) / (k+1:ℝ)*b1 (a8 r v):=ih (a8 r v) u hu
     _<= ((k+1:ℕ):ℝ) / (((k+1:ℕ):ℝ)+1)*b1 v:= by
         push_cast
         have hr':(k:ℝ) / (k+1:ℝ)<=(k+1:ℝ) / ((k+1:ℝ)+1):= by rw[div_le_div_iff₀ (by positivity) (by positivity)];nlinarith
         exact le_trans h2 (mul_le_mul_of_nonneg_right hr' (vc v))
def xc (m k:ℕ) {V:Type*}[AG V][Module ℝ V]
 (v:Fin (k+1)->V):Set (Fin (k+1)->V):=
 match m with
 | 0=>{v}
 | m+1=>⋃ u∈xc m k v,aS k u
lemma tN (m k:ℕ) {V:Type*}[AG V][Module ℝ V]
 (v:Fin (k+1)->V) :
 ((aI m k V (a0 v)).support:Set _)⊆xc m k v:= by
 induction m with
 | zero=>
  intro w hw;simp only[Finset.mem_coe,aI,LinearMap.id_apply,a0] at hw
  have:=Finsupp.support_single_subset hw
  rw[Finset.mem_singleton] at this;subst this;simp[xc]
 | succ m ih=>
  intro w hw;simp only[Finset.mem_coe] at hw;change w∈(ya k V (aI m k V (a0 v))).support at hw
  cases k with
  | zero=>
   simp only[f1,LinearMap.id_apply] at hw
   exact Set.mem_iUnion₂.mpr ⟨w,ih hw,by simp[aS]⟩
  | succ k=>
   rw[ya,fLA] at hw;obtain ⟨u,hu,hwu⟩:=Finset.mem_biUnion.mp (Finsupp.support_sum hw);have hne:=fMp hwu;rw[fSm] at hne
   have kO:w∈(ya (k+1) V (a0 u)).support:= by
    rw[Finsupp.mem_support_iff];intro h0
    exact hne (by
     rw[wc] at h0;change ((aI m (k+1) V) (a0 v)) u •
      (b4 (a7 u) (ya k V (a1 k V (a0 u)))) w=0
     rw[h0,sSZ])
   exact Set.mem_iUnion₂.mpr ⟨u,ih hu,tH (k+1) u kO⟩
lemma wH (m k:ℕ) {V:Type*}[AG V][Module ℝ V]
 (S:Set V) (hS:Convex ℝ S) (v:Fin (k+1)->V) (hv:∀ i,v i∈S) :
 ∀ w∈xc m k v,∀ i,w i∈S:= by
 induction m with
 | zero=>
  intro w hw i;rw[xc,Set.mem_singleton_iff] at hw;subst hw;exact hv i
 | succ m ih=>
  intro w hw i;rw[xc] at hw;obtain ⟨u,hu,hwu⟩:=Set.mem_iUnion₂.mp hw;exact uA S hS u (ih u hu) w hwu i
lemma t2 (m k:ℕ) {V:Type*}[SeminormedAddCommGroup V][NormedSpace ℝ V]
 (v:Fin (k+1)->V) :
 ∀ w∈xc m k v,b1 w<=((k:ℝ) / (k+1:ℝ)) ^ m*b1 v:= by
 induction m with
 | zero=>
  intro w hw;rw[xc,Set.mem_singleton_iff] at hw;subst hw;simp
 | succ m ih=>
  intro w hw;rw[xc] at hw;obtain ⟨u,hu,hwu⟩:=Set.mem_iUnion₂.mp hw
  calc b1 w
   <= (k:ℝ) / (k+1:ℝ)*b1 u:=k6 u w hwu
   _<= (k:ℝ) / (k+1:ℝ)*(((k:ℝ) / (k+1:ℝ)) ^ m*b1 v):=
       mul_le_mul_of_nonneg_left (ih u hu) (by positivity)
   _= ((k:ℝ) / (k+1:ℝ)) ^ (m+1)*b1 v:= by rw[sOS];ring
lemma g9 (k:ℕ) {V:Type*}[AG V][Module ℝ V]
 (v:Fin (k+1)->V) (J:Equiv.Perm (Fin (k+1))) :
 ∀ u∈aS k (v ∘ J),∃ w∈aS k v,∃ c:Equiv.Perm (Fin (k+1)),u=w ∘ c:= by
 induction k with
 | zero=>
  intro u hu;rw[aS,Set.mem_singleton_iff] at hu;subst hu
  exact ⟨v,by simp[aS],J,rfl⟩
 | succ k ih=>
  intro u hu;rw[aS] at hu;obtain ⟨r,u',hu',rfl⟩:=Set.mem_iUnion.mp hu
  have hne:∀ j:Fin (k+1),J (r.succAbove j) ≠ J r:=λ j h=>
   Fin.succAbove_ne r j (J.injective h)
  let eFin:Fin (k+1)->Fin (k+1):=λ j=>
   cc (fSA2 (hne j))
  have qE:∀ j,(J r).succAbove (eFin j)=J (r.succAbove j):=λ j=>
   zP (fSA2 (hne j))
  have heInj:Function.Injective eFin:=λ a b hab=>
   r.succAbove_right_injective (J.injective (by rw[<- qE a,<- qE b,hab]))
  let π:Equiv.Perm (Fin (k+1)):=Equiv.ofBijective eFin (Finite.injective_iff_bijective.mp heInj)
  have hface:a8 r (v ∘ J)=a8 (J r) v ∘ π:= by ext j;change v (J (r.succAbove j))=v ((J r).succAbove (eFin j));rw[qE]
  rw[hface] at hu';obtain ⟨w',hw',τ',rfl⟩:=ih (a8 (J r) v) π u' hu'
  have hbary:a7 (v ∘ J)=a7 v:= by unfold a7;congr 1;exact Equiv.sum_comp J v
  rw[hbary]
  let c:Equiv.Perm (Fin (k+2)):=
   { toFun:=Fin.cases 0 (λ j=>(τ' j).succ)
     invFun:=Fin.cases 0 (λ j=>(τ'.symm j).succ)
     left_inv:=λ i=> by cases i using Fin.cases <;> simp
     right_inv:=λ i=> by cases i using Fin.cases <;> simp }
  refine ⟨Fin.cons (a7 v) w',
   Set.mem_iUnion.mpr ⟨J r,w',hw',rfl⟩,
   c,?_⟩
  ext i;cases i using Fin.cases <;> simp[c]
lemma k7 {a b:ℕ}{V:Type*}[AG V][Module ℝ V]
 (v:Fin (b+1)->V) (e:Fin (a+1)->Fin (b+1)) (he:Function.Injective e) :
 ∀ u∈aS a (v ∘ e),∃ w∈aS b v,∃ f:Fin (a+1)->Fin (b+1),
  Function.Injective f/\u=w ∘ f:= by
 induction b with
 | zero=>
  have ha:a=0:= by
   have:=Fintype.card_le_of_injective e he
   simp only[Fintype.card_fin] at this;omega
  subst ha;let J:Equiv.Perm (Fin 1):=Equiv.ofBijective e (Finite.injective_iff_bijective.mp he);intro u hu;obtain ⟨w,hw,c,h⟩:=g9 0 v J u hu;exact ⟨w,hw,c,c.injective,h⟩
 | succ b ih=>
  by_cases hcard:a=b+1
  · subst hcard
    let J:Equiv.Perm (Fin (b+2)):=Equiv.ofBijective e (Finite.injective_iff_bijective.mp he);intro u hu;obtain ⟨w,hw,c,h⟩:=g9 (b+1) v J u hu;exact ⟨w,hw,c,c.injective,h⟩
  · have hlt:a+1 < b+2:= by
     have:=Fintype.card_le_of_injective e he
     simp only[Fintype.card_fin] at this;omega
    have hnsurj:¬ Function.Surjective e:= by
     intro gx
     have:=Fintype.card_le_of_surjective e gx
     simp only[Fintype.card_fin] at this;omega
    have hex_miss:∃ r:Fin (b+2),∀ j,e j ≠ r:= by
     by_contra qR
     push Not at qR
     exact hnsurj qR
    obtain ⟨r,hr⟩:=hex_miss
    let e':Fin (a+1)->Fin (b+1):=λ j=>
     cc (fSA2 (λ h=>hr j h))
    have he':∀ j,r.succAbove (e' j)=e j:=λ j=>
     zP (fSA2 (λ h=>hr j h))
    have he'Inj:Function.Injective e':=λ x y hxy=>
     he (by rw[<- he' x,<- he' y,hxy])
    have hcomp:v ∘ e=a8 r v ∘ e':= by ext j;change v (e j)=v (r.succAbove (e' j));rw[he']
    intro u hu;rw[hcomp] at hu;obtain ⟨w',hw',f',hf'Inj,rfl⟩:=ih (a8 r v) e' he'Inj u hu
    refine ⟨Fin.cons (a7 v) w',
     Set.mem_iUnion.mpr ⟨r,w',hw',rfl⟩,
     Fin.succ ∘ f',(Fin.succ_injective _).comp hf'Inj,?_⟩
    ext j;simp
lemma t0 (m:ℕ) {a b:ℕ}{V:Type*}[AG V][Module ℝ V]
 (v:Fin (b+1)->V) (e:Fin (a+1)->Fin (b+1)) (he:Function.Injective e) :
 ∀ u∈xc m a (v ∘ e),∃ w∈xc m b v,∃ f:Fin (a+1)->Fin (b+1),
  Function.Injective f/\u=w ∘ f:= by
 induction m with
 | zero=>
  intro u hu;rw[xc,Set.mem_singleton_iff] at hu;subst hu
  exact ⟨v,by simp[xc],e,he,rfl⟩
 | succ m ih=>
  intro u hu;rw[xc] at hu;obtain ⟨u',hu',huu'⟩:=Set.mem_iUnion₂.mp hu;obtain ⟨w',hw',f',hf'Inj,rfl⟩:=ih u' hu';obtain ⟨w,hw,f,hfInj,rfl⟩:=k7 w' f' hf'Inj u huu';exact ⟨w,Set.mem_iUnion₂.mpr ⟨w',hw',hw⟩,f,hfInj,rfl⟩
def d1 {a:Type*}{X:Type*}[TS X] (cU:a->Set X)
 (m k:ℕ) (J:SS k X):Prop:=
 ∀ (w:Fin (k+1)->(Fin (k+1)->ℝ)) (hw:w∈xc m k (a2 k)),
  ∃ i:a,∀ t:z7 k,
   J ⟨xX w t,w5 (λ j=>⟨w j,
    wH m k _ (convex_stdSimplex ℝ (Fin (k+1)))
     (a2 k) (xA k) w hw j⟩) t⟩∈cU i
lemma k8 {a:Type*}{X:Type*}[TS X] (cU:a->Set X)
 (k:ℕ) (J:SS k X) :
 d1 cU 0 k J<->∃ i:a,range J⊆cU i:= by
 constructor
 · intro h
   obtain ⟨i,hi⟩:=h (a2 k) (by simp[xc])
   refine ⟨i,?_⟩
   rintro _ ⟨t,rfl⟩
   have:=hi t
   have heq:(⟨xX (a2 k) t,w5 (λ j=>⟨a2 k j,
    wH 0 k _ (convex_stdSimplex ℝ (Fin (k+1)))
     (a2 k) (xA k) (a2 k) (by simp[xc]) j⟩) t⟩:z7 k)=t:= by
    have:=cA (λ f:C(z7 k,z7 k)=>f t) (wz (k:=k))
    exact this
   rwa [heq] at this
 · rintro ⟨i,hi⟩ w hw
   rw[xc,Set.mem_singleton_iff] at hw;subst hw;exact ⟨i,λ t=>hi ⟨_,rfl⟩⟩
lemma k9 {c:Type*}{X:Type*}[TS X]{cU:c->Set X}
 {m k:ℕ}{J:SS k X} (h:d1 cU m k J):d1 cU (m+1) k J:= by
 intro w hw;have hw':=hw;rw[xc] at hw';obtain ⟨u,hu,hwu⟩:=Set.mem_iUnion₂.mp hw';obtain ⟨i,hi⟩:=h u hu;refine ⟨i,λ t=>?_⟩
 have jV:∀ j,u j∈stdSimplex ℝ (Fin (k+1)):=
  wH m k _ (convex_stdSimplex ℝ _) (a2 k) (xA k) u hu
 have hconv_u:Convex ℝ (convexHull ℝ (range u)):=convex_convexHull ℝ _
 have hw_conv:∀ j,w j∈convexHull ℝ (range u):=
  uA _ hconv_u u (λ j=>subset_convexHull ℝ _ ⟨j,rfl⟩) w hwu
 have hpt_conv:xX w t∈convexHull ℝ (range u):=
  hconv_u.sum_mem (λ j _=>t.2.1 j) t.2.2 (λ j _=>hw_conv j)
 have hrange:convexHull ℝ (range u) ⊆
  (λ s:z7 k=>xX u s) '' univ:= by
  apply convexHull_min
  · rintro _ ⟨j,rfl⟩
    exact ⟨sV j,mem_univ _,wy u j⟩
  · intro x ⟨s1,_,hx1⟩ y ⟨s2,_,hx2⟩ a b ha hb hab
    have hs_mem:a•s1.1+b•s2.1∈stdSimplex ℝ (Fin (k+1)):=
     convex_stdSimplex ℝ _ s1.2 s2.2 ha hb hab
    refine ⟨⟨a•s1.1+b•s2.1,hs_mem⟩,mem_univ _,?_⟩
    change ∑ j,(a*s1.1 j+b*s2.1 j)•u j=a•x+b•y;rw[<- hx1,<- hx2];simp_rw[sAS,fMA,sMS,<- fSS2];rfl
 obtain ⟨s,_,hs⟩:=hrange hpt_conv
 have jC:∀ j,w j∈stdSimplex ℝ (Fin (k+1)):=
  wH (m+1) k _ (convex_stdSimplex ℝ _) (a2 k) (xA k) w hw
 have heq:(⟨xX w t,w5 (λ j=>⟨w j,jC j⟩) t⟩:z7 k) =
  ⟨xX u s,w5 (λ j=>⟨u j,jV j⟩) s⟩:=
  zN hs.symm
 rw[heq];exact hi s
lemma l0 {a:Type*}{X:Type*}[TS X]{cU:a->Set X}
 {m₁ m₂ k:ℕ}{J:SS k X} (hle:m₁<=m₂) (h:d1 cU m₁ k J) :
 d1 cU m₂ k J:= by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact k9 ih
lemma l1 {b:Type*}{X:Type*}[TS X]{cU:b->Set X}
 {m k:ℕ}{J:SS (k+1) X} (r:Fin (k+2))
 (h:d1 cU m (k+1) J):d1 cU m k (z8 r J):= by
 intro u hu
 let L:(Fin (k+1)->ℝ) →ₗ[ℝ] (Fin (k+2)->ℝ):=
  { toFun:=λ x=>Fin.insertNth r (0:ℝ) x
    map_add':=λ x y=> by
     ext q;by_cases hq:q=r
     · subst q;simp
     · obtain ⟨j,rfl⟩:=fSA2 hq;simp
    map_smul':=λ a x=> by
     ext q;by_cases hq:q=r
     · subst q;simp
     · obtain ⟨j,rfl⟩:=fSA2 hq;simp }
 have hL_image:∀ {n:ℕ} (v:Fin (n+1)->(Fin (k+1)->ℝ)),
  ∀ x∈aS n v,L ∘ x∈aS n (L ∘ v):= by
  intro n v x hx
  induction n with
  | zero=>
   rw[aS,Set.mem_singleton_iff] at hx;subst hx;simp[aS]
  | succ n ihn=>
   rw[aS] at hx;obtain ⟨q,y,hy,rfl⟩:=Set.mem_iUnion.mp hx
   have hb:L (a7 v)=a7 (L ∘ v):= by simp[a7,map_smul,map_sum]
   refine Set.mem_iUnion.mpr ⟨q,L ∘ y,ihn (a8 q v) y hy,?_⟩
   ext s;cases s using Fin.cases <;> simp[hb]
 have hL_iter:∀ x∈xc m k (a2 k),L ∘ x∈xc m k (L ∘ a2 k):= by
  clear hu h
  induction m with
  | zero=>
   intro x hx;rw[xc,Set.mem_singleton_iff] at hx;subst hx;simp[xc]
  | succ m ihm=>
   intro x hx;rw[xc] at hx;obtain ⟨y,hy,hyx⟩:=Set.mem_iUnion₂.mp hx;exact Set.mem_iUnion₂.mpr ⟨L ∘ y,ihm y hy,hL_image y x hyx⟩
 have hLu:=hL_iter u hu;have hLv:L ∘ a2 k=a2 (k+1) ∘ r.succAbove:=uF r;rw[hLv] at hLu;obtain ⟨w,hw,f,_,huf⟩:=t0 m (a2 (k+1)) r.succAbove
  r.succAbove_right_injective (L ∘ u) hLu
 obtain ⟨i,hi⟩:=h w hw;refine ⟨i,λ t=>?_⟩
 have jC:∀ j,w j∈stdSimplex ℝ (Fin (k+2)):=
  wH m (k+1) _ (convex_stdSimplex ℝ _) (a2 (k+1)) (xA (k+1)) w hw
 have hmem_u:∀ j,u j∈stdSimplex ℝ (Fin (k+1)):=
  wH m k _ (convex_stdSimplex ℝ _) (a2 k) (xA k) u hu
 let s:z7 (k+1):=a6 (λ j=>sV (f j)) t
 have hpt:(zn r ⟨xX u t,w5 (λ j=>⟨u j,hmem_u j⟩) t⟩) =
  ⟨xX w s,w5 (λ j=>⟨w j,jC j⟩) s⟩:= by
  apply zN;ext q
  rw[x3];change L (∑ j,t.1 j•u j) q=(∑ a,s.1 a•w a) q;rw[mSm];simp_rw[mS1];change (∑ j,t.1 j•(L ∘ u) j) q=(∑ a,s.1 a•w a) q;rw[huf];simp only[Function.comp_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have hsval:∀ a,s.1 a=∑ j∈Finset.univ.filter (λ j=>f j=a),t.1 j:= by
   intro a;change (∑ j,t.1 j•(sV (f j)).1) a=_;simp only[Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sV,stdSimplex.vertex]
   calc ∑ x,t.1 x*Pi.single (M:=λ _=>ℝ) (f x) 1 a
    = ∑ x,if f x=a then t.1 x else 0:= by apply fC rfl;intro x _;by_cases hfx:f x=a <;> simp[hfx]
    _= ∑ j∈Finset.univ.filter (λ j=>f j=a),t.1 j:= by rw[Finset.sum_filter]
  simp_rw[hsval,Finset.sum_mul]
  rw[<- Finset.sum_fiberwise_of_maps_to (g:=f) (λ _ _=>fU _)
   (λ j=>t.1 j*w (f j) q)]
  apply fC rfl;intro a _
  apply fC rfl;intro j hj
  rw[(Finset.mem_filter.mp hj).2]
 change J (zn r ⟨xX u t,_⟩)∈cU i;rw[hpt];exact hi s
lemma vs {a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (tt:∀ i,Ip (cU i)) (hcov:∀ x,∃ i,x∈cU i)
 (k:ℕ) (J:SS k X):∃ m:ℕ,d1 cU m k J:= by
 have hsub:(univ:Set (z7 k))⊆⋃ i,J ⁻¹' cU i:= by
  intro t _;obtain ⟨i,hi⟩:=hcov (J t);exact Set.mem_iUnion.mpr ⟨i,hi⟩
 obtain ⟨δ,hδ,hleb⟩:=lebesgue_number_lemma_of_metric isCompact_univ
  (λ i=>(tt i).preimage J.continuous) hsub
 have hrat_lt:(k:ℝ) / (k+1:ℝ) < 1:= by rw[div_lt_one (by positivity)];linarith
 have hrat_nn:0<=(k:ℝ) / (k+1:ℝ):= by positivity
 have hdiam_nn:0<=b1 (a2 k):=vc _
 obtain ⟨m,hm⟩:∃ m:ℕ,((k:ℝ) / (k+1:ℝ)) ^ m*b1 (a2 k) < δ:= by
  by_cases hd0:b1 (a2 k)=0
  · exact ⟨0,by simp[hd0,hδ]⟩
  · have hdp:0 < b1 (a2 k):=lt_of_le_of_ne hdiam_nn (Ne.symm hd0)
    obtain ⟨m,hm⟩:=exists_pow_lt_of_lt_one (div_pos hδ hdp) hrat_lt
    exact ⟨m,by rwa [lt_div_iff₀ hdp] at hm⟩
 refine ⟨m,λ w hw=>?_⟩
 have jC:∀ j,w j∈stdSimplex ℝ (Fin (k+1)):=
  wH m k _ (convex_stdSimplex ℝ _) (a2 k) (xA k) w hw
 have hdw:b1 w < δ:=lt_of_le_of_lt (t2 m k (a2 k) w hw) hm;obtain ⟨i,hi⟩:=hleb ⟨w 0,jC 0⟩ (mem_univ _);refine ⟨i,λ t=>hi ?_⟩
 rw[Metric.mem_ball];change dist (xX w t) (w 0) < δ;rw[dist_eq_norm]
 have kn:xX w t-w 0=∑ j,t.1 j•(w j-w 0):= by simp only[xX,Finset.sum_sub_distrib,smul_sub,<- Finset.sum_smul,t.2.2,one_smul]
 rw[kn]
 calc ‖∑ j,t.1 j•(w j-w 0)‖
  <= ∑ j,‖t.1 j•(w j-w 0)‖:=norm_sum_le _ _
  _= ∑ j,t.1 j*‖w j-w 0‖:= by
      apply fC rfl;intro j _
      rw[sNS,rNA,abs_of_nonneg (t.2.1 j)]
  _<= ∑ j,t.1 j*b1 w:=
      Finset.sum_le_sum λ j _=>mul_le_mul_of_nonneg_left (vO w j 0) (t.2.1 j)
  _= b1 w:= by rw[<- Finset.sum_mul,t.2.2,sOM]
  _ < δ:=hdw
def wv {a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (tt:∀ i,Ip (cU i)) (hcov:∀ x,∃ i,x∈cU i)
 {k:ℕ} (J:SS k X):ℕ:=
 Nat.find (vs cU tt hcov k J)
lemma u6 {a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (tt:∀ i,Ip (cU i)) (hcov:∀ x,∃ i,x∈cU i)
 {k:ℕ} (J:SS k X) :
 d1 cU (wv cU tt hcov J) k J:=
 Nat.find_spec (vs cU tt hcov k J)
lemma vj {a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (tt:∀ i,Ip (cU i)) (hcov:∀ x,∃ i,x∈cU i)
 {k:ℕ}{J:SS k X} (h:∃ i,range J⊆cU i) :
 wv cU tt hcov J=0:=
 Nat.eq_zero_of_le_zero (Nat.find_min' _ ((k8 cU k J).mpr h))
lemma l2 {a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (tt:∀ i,Ip (cU i)) (hcov:∀ x,∃ i,x∈cU i)
 {k:ℕ} (r:Fin (k+2)) (J:SS (k+1) X) :
 wv cU tt hcov (z8 r J)<=wv cU tt hcov J:=
 Nat.find_min' _ (l1 r (u6 cU tt hcov J))
lemma uz {R:Type*}[CR R]
 {a:Type*}{X:Type*}[TS X]{cU:a->Set X}
 {m k:ℕ}{J:SS k X} (h:d1 cU m k J) :
 a5 R m k X (sG J)∈yn R cU k:= by
 rw[k4];rw[b3,fLA];apply sSm2
 intro w hw
 have hws:w∈xc m k (a2 k):=
  tN m k (a2 k) hw
 have hmem:=wH m k _ (convex_stdSimplex ℝ _) (a2 k) (xA k) w hws;obtain ⟨i,hi⟩:=h w hws;dsimp only
 rw[dif_pos hmem];rw[show (aI m k (Fin (k+1)->ℝ) (a0 (a2 k))) w •
  sG (R:=R) (J.comp (a6 λ j=>⟨w j,hmem j⟩)) =
  ((aI m k (Fin (k+1)->ℝ) (a0 (a2 k))) w:R) •
   sG (R:=R) (J.comp (a6 λ j=>⟨w j,hmem j⟩)) from
  (Int.cast_smul_eq_zsmul R _ _).symm]
 apply sSm
 apply mIS i
 apply xi
 rintro _ ⟨t,rfl⟩
 exact hi t
lemma l3 (R:Type*)[CR R] (m k:ℕ) (X:Type*)[TS X] :
 (sB R k X).comp (a5 R m (k+1) X)=(a5 R m k X).comp (sB R k X):= by
 induction m with
 | zero=>simp[a5]
 | succ m ih=>
  change (sB R k X).comp ((wR R (k+1) X).comp (a5 R m (k+1) X)) =
   (wR R k X).comp ((a5 R m k X).comp (sB R k X))
  rw[<- LinearMap.comp_assoc,k1,LinearMap.comp_assoc,ih]
def zw (R:Type*)[CR R] (m k:ℕ) (X:Type*)[TS X] :
 SC R k X →ₗ[R] SC R (k+1) X:=
 ∑ j∈Finset.range m,(sT R k X).comp (a5 R j k X)
lemma l4 (R:Type*)[CR R] (m k:ℕ) (X:Type*)[TS X] :
 (sB R (k+1) X).comp (zw R m (k+1) X)+(zw R m k X).comp (sB R k X) =
  LinearMap.id-a5 R m (k+1) X:= by
 induction m with
 | zero=>
  apply lE;intro c;simp[zw,a5]
 | succ m ih=>
  have hsplit1:zw R (m+1) (k+1) X=zw R m (k+1) X+(sT R (k+1) X).comp (a5 R m (k+1) X):= by simp[zw,Finset.sum_range_succ]
  have hsplit2:zw R (m+1) k X=zw R m k X+(sT R k X).comp (a5 R m k X):= by simp[zw,Finset.sum_range_succ]
  rw[hsplit1,hsplit2,LinearMap.comp_add,LinearMap.add_comp];have hcomm:=l3 R m k X
  have qp:(sB R (k+1) X).comp ((sT R (k+1) X).comp (a5 R m (k+1) X)) +
   ((sT R k X).comp (a5 R m k X)).comp (sB R k X) =
   a5 R m (k+1) X-a5 R (m+1) (k+1) X:= by
   apply lE;intro c
   have h1:(sB R (k+1) X) ((sT R (k+1) X) ((a5 R m (k+1) X) c)) +
    (sT R k X) ((sB R k X) ((a5 R m (k+1) X) c)) =
    (a5 R m (k+1) X) c-(wR R (k+1) X) ((a5 R m (k+1) X) c):=
    cA (λ f=>f ((a5 R m (k+1) X) c)) (k2 R k X)
   have h2:=cA (λ f=>f c) hcomm;simp only[LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply] at h2 ⊢;rw[<- h2];exact h1
  calc ((sB R (k+1) X).comp (zw R m (k+1) X) +
        (sB R (k+1) X).comp ((sT R (k+1) X).comp (a5 R m (k+1) X))) +
        ((zw R m k X).comp (sB R k X) +
         ((sT R k X).comp (a5 R m k X)).comp (sB R k X))
   = ((sB R (k+1) X).comp (zw R m (k+1) X)+(zw R m k X).comp (sB R k X)) +
       ((sB R (k+1) X).comp ((sT R (k+1) X).comp (a5 R m (k+1) X)) +
        ((sT R k X).comp (a5 R m k X)).comp (sB R k X)):= by abel
   _= (LinearMap.id-a5 R m (k+1) X)+(a5 R m (k+1) X-a5 R (m+1) (k+1) X):= by rw[ih,qp]
   _= LinearMap.id-a5 R (m+1) (k+1) X:= by abel
def sD (R:Type*)[CR R]{a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (tt:∀ i,Ip (cU i)) (hcov:∀ x,∃ i,x∈cU i) (k:ℕ) :
 SC R k X →ₗ[R] SC R (k+1) X:=
 fLC R (λ J=>zw R (wv cU tt hcov J) k X (sG J))
lemma d7 {R:Type*}[CR R]{a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (tt:∀ i,Ip (cU i)) (hcov:∀ x,∃ i,x∈cU i)
 {k:ℕ} (J:SS k X) :
 sD R cU tt hcov k (sG J)=zw R (wv cU tt hcov J) k X (sG J):= by
 simp[sD,sG]
def zM (R:Type*)[CR R]{a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (tt:∀ i,Ip (cU i)) (hcov:∀ x,∃ i,x∈cU i) (k:ℕ) :
 SC R k X →ₗ[R] SC R k X:=
 match k with
 | 0=>LinearMap.id
 | k+1=>
  LinearMap.id-(sB R (k+1) X).comp (sD R cU tt hcov (k+1)) -
  (sD R cU tt hcov k).comp (sB R k X)
lemma yF {R:Type*}[CR R]{a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (tt:∀ i,Ip (cU i)) (hcov:∀ x,∃ i,x∈cU i)
 (k:ℕ) (c:SC R k X):zM R cU tt hcov k c∈yn R cU k:= by
 have ty:∀ J:SS k X,zM R cU tt hcov k (sG J)∈yn R cU k:= by
  intro J
  cases k with
  | zero=>
   obtain ⟨i,hi⟩:=hcov (J (sV 0))
   have hsub:range J⊆cU i:= by
    rintro _ ⟨t,rfl⟩
    have ht:t=sV 0:=zN (by ext j;have:=Fin.eq_zero j;subst j;have:=t.2.2;simpa [sV,stdSimplex.vertex] using this)
    rwa [ht]
   exact mIS i (xi hsub)
  | succ k=>
   let m:=wv cU tt hcov J
   have qm:zM R cU tt hcov (k+1) (sG J) =
    sG J-sB R (k+1) X (zw R m (k+1) X (sG J)) -
    sD R cU tt hcov k (sB R k X (sG J)):= by
    show sG J-sB R (k+1) X (sD R cU tt hcov (k+1) (sG J)) -
     sD R cU tt hcov k (sB R k X (sG J))=_
    rw[d7]
   rw[qm];have jA:=cA (λ f=>f (sG J)) (l4 R m k X)
   simp only[LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,
    LinearMap.id_apply] at jA
   have hrew:sG J-sB R (k+1) X (zw R m (k+1) X (sG J)) -
    sD R cU tt hcov k (sB R k X (sG J)) =
    a5 R m (k+1) X (sG J) +
    (zw R m k X (sB R k X (sG J))-sD R cU tt hcov k (sB R k X (sG J))):= by
    calc sG J-sB R (k+1) X (zw R m (k+1) X (sG J)) - sD R cU tt hcov k (sB R k X (sG J))
     = a5 R m (k+1) X (sG J)+(sG J-a5 R m (k+1) X (sG J)) - sB R (k+1) X (zw R m (k+1) X (sG J)) -
         sD R cU tt hcov k (sB R k X (sG J)):= by abel
     _= a5 R m (k+1) X (sG J) +
          (zw R m k X (sB R k X (sG J)) -
           sD R cU tt hcov k (sB R k X (sG J))):= by
          rw[<- jA];abel
   rw[hrew];apply sA
   · exact uz (u6 cU tt hcov J)
   · rw[sBg,mSm,mSm,<- Finset.sum_sub_distrib]
     apply sSm2
     intro r _;rw[mS1,mS1,<- smul_sub];apply sSm
     rw[d7];have hle:wv cU tt hcov (z8 r J)<=m:=l2 cU tt hcov r J;unfold zw;simp only[LinearMap.sum_apply,LinearMap.comp_apply]
     have kH:∑ j∈Finset.range m,sT R k X (a5 R j k X (sG (z8 r J))) -
      ∑ j∈Finset.range (wv cU tt hcov (z8 r J)),sT R k X (a5 R j k X (sG (z8 r J))) =
      ∑ j∈Finset.Ico (wv cU tt hcov (z8 r J)) m,sT R k X (a5 R j k X (sG (z8 r J))):=
      sub_eq_of_eq_add' (Finset.sum_range_add_sum_Ico _ hle).symm
     rw[kH];apply sSm2
     intro j hj;apply k5
     exact uz
      (l0 (Finset.mem_Ico.mp hj).1 (u6 cU tt hcov (z8 r J)))
 rw[<- Finsupp.sum_single c,Finsupp.sum,mSm];apply sSm2
 intro J _
 rw[show Finsupp.single J (c J)=c J•sG J by simp[sG],mS1];exact sSm _ _ (ty J)
lemma xs {R:Type*}[CR R]{a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (tt:∀ i,Ip (cU i)) (hcov:∀ x,∃ i,x∈cU i)
 {k:ℕ}{c:SC R k X} (hc:c∈yn R cU k) :
 zM R cU tt hcov k c=c:= by
 have hle:yn R cU k<=LinearMap.ker (zM R cU tt hcov k-LinearMap.id):= by
  rw[yn];refine iSup_le λ i=>Submodule.span_le.mpr ?_
  rintro _ ⟨J,hσ,rfl⟩
  change zM R cU tt hcov k (sG J)-sG J=0;rw[sub_eq_zero]
  cases k with
  | zero=>rfl
  | succ k=>
   have hm0:wv cU tt hcov J=0:=vj cU tt hcov ⟨i,hσ⟩
   have hfm0:∀ r:Fin (k+2),wv cU tt hcov (z8 r J)=0:=λ r=>
    vj cU tt hcov ⟨i,λ y ⟨t,ht⟩=>hσ ⟨zn r t,ht⟩⟩
   change sG J-sB R (k+1) X (sD R cU tt hcov (k+1) (sG J)) -
    sD R cU tt hcov k (sB R k X (sG J))=sG J
   rw[d7,hm0,sBg,mSm]
   have h0:zw R 0 (k+1) X (sG J)=0:= by simp[zw]
   have gy:∑ r:Fin (k+2),sD R cU tt hcov k ((-1:R) ^ r.1•sG (z8 r J))=0:= by
    apply Finset.sum_eq_zero;intro r _
    rw[mS1,d7,hfm0 r];simp[zw]
   rw[h0,mZ,gy,sZ0,sZ0]
 have:=hle hc
 simpa [sub_eq_zero] using this
lemma yt {R:Type*}[CR R]{a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (tt:∀ i,Ip (cU i)) (hcov:∀ x,∃ i,x∈cU i)
 (k:ℕ) (c:SC R (k+1) X) :
 sB R k X (zM R cU tt hcov (k+1) c)=zM R cU tt hcov k (sB R k X c):= by
 cases k with
 | zero=>
  change sB R 0 X (c-sB R 1 X (sD R cU tt hcov 1 c)-sD R cU tt hcov 0 (sB R 0 X c)) =
   sB R 0 X c
  rw[mSb,mSb]
  have h1:sB R 0 X (sB R 1 X (sD R cU tt hcov 1 c))=0:=
   cA (λ f:SC R 2 X →ₗ[R] SC R 0 X=>f (sD R cU tt hcov 1 c)) (wE R 0 X)
  have h2:sD R cU tt hcov 0 (sB R 0 X c)=0:= by
   rw[show sD R cU tt hcov 0=0 by
    apply xt;intro J
    rw[show Finsupp.single J (1:R)=sG J from rfl,d7,lZA]
    have hm0:wv cU tt hcov J=0:= by
     obtain ⟨i,hi⟩:=hcov (J (sV 0));refine vj cU tt hcov ⟨i,?_⟩
     rintro _ ⟨t,rfl⟩
     have ht:t=sV 0:=zN (by ext j;have:=Fin.eq_zero j;subst j;have:=t.2.2;simpa [sV,stdSimplex.vertex] using this)
     rwa [ht]
    rw[hm0];simp[zw]]
   simp
  rw[h1,h2,mZ,sZ0,sZ0]
 | succ k=>
  change sB R (k+1) X (c-sB R (k+2) X (sD R cU tt hcov (k+2) c) -
   sD R cU tt hcov (k+1) (sB R (k+1) X c)) =
   sB R (k+1) X c-sB R (k+1) X (sD R cU tt hcov (k+1) (sB R (k+1) X c)) -
    sD R cU tt hcov k (sB R k X (sB R (k+1) X c))
  rw[mSb,mSb]
  have h1:sB R (k+1) X (sB R (k+2) X (sD R cU tt hcov (k+2) c))=0:=
   cA (λ f:SC R (k+3) X →ₗ[R] SC R (k+1) X=>f (sD R cU tt hcov (k+2) c)) (wE R (k+1) X)
  have h2:sB R k X (sB R (k+1) X c)=0:=
   cA (λ f:SC R (k+2) X →ₗ[R] SC R k X=>f c) (wE R k X)
  rw[h1,h2,mZ,sZ0,sZ0]
lemma zy {R:Type*}[CR R]{a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (tt:∀ i,Ip (cU i)) (hcov:∀ x,∃ i,x∈cU i)
 {k:ℕ}{A:Set X}{c:SC R k X} (hc:c∈sc R k X A) :
 sD R cU tt hcov k c∈sc R (k+1) X A:= by
 induction hc using Submodule.span_induction with
 | mem x hx=>
  obtain ⟨J,hσ,rfl⟩:=hx;rw[d7,zw,LinearMap.sum_apply];apply sSm2;intro j _
  apply g8
  have hiter:∀ j:ℕ,a5 R j k X (sG J)∈sc R k X A:= by
   intro j
   induction j with
   | zero=>exact xi hσ
   | succ j ih=>exact k3 ih
  exact hiter j
 | zero=>simp
 | add _ _ _ _ hx hy=>rw[mA1];exact sA _ hx hy
 | smul _ _ _ hx=>rw[mS1];exact sSm _ _ hx
lemma zp {R:Type*}[CR R]{a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (tt:∀ i,Ip (cU i)) (hcov:∀ x,∃ i,x∈cU i)
 {k:ℕ}{A:Set X}{c:SC R k X} (hc:c∈sc R k X A) :
 zM R cU tt hcov k c∈sc R k X A:= by
 cases k with
 | zero=>exact hc
 | succ k=>
  exact sSb _
   (sSb _ hc (ys (zy cU tt hcov hc)))
   (zy cU tt hcov (ys hc))
lemma f2 (R:Type*)[CR R]{a:Type*}{X:Type*}[TS X]
 (cU:a->Set X) (tt:∀ i,Ip (cU i)) (hcov:∀ x,∃ i,x∈cU i)
 (k:ℕ) (c:SC R (k+1) X) :
 sB R (k+1) X (sD R cU tt hcov (k+1) c)+sD R cU tt hcov k (sB R k X c) =
  c-zM R cU tt hcov (k+1) c:= by
 change _=c-(c-sB R (k+1) X (sD R cU tt hcov (k+1) c) -
  sD R cU tt hcov k (sB R k X c))
 abel
def l5 {n:ℕ} (j:Fin (n+1)) (t:z7 (n+1)):unitInterval:=
 ⟨∑ r:Fin (n+2),if j.1 < r.1 then t.1 r else 0,by
  constructor
  · exact Finset.sum_nonneg λ r _=> by split_ifs <;> [exact t.2.1 r;exact le_rfl]
  · calc ∑ r:Fin (n+2),(if j.1 < r.1 then t.1 r else 0)
     <= ∑ r:Fin (n+2),t.1 r:=Finset.sum_le_sum λ r _=> by split_ifs <;> [exact le_rfl;exact t.2.1 r]
     _= 1:=t.2.2⟩
def a9 {n:ℕ} (j:Fin (n+1)) (r:Fin (n+2)):Fin (n+1):=
 if h:r.1<=j.1 then ⟨r.1,by omega⟩ else ⟨r.1-1,by omega⟩
def c4 {n:ℕ} (j:Fin (n+1)):C(z7 (n+1),uI × z7 n):=
 ⟨λ t=>(l5 j t,a6 (λ r=>sV (a9 j r)) t),by
  refine Continuous.prodMk ?_ (a6 _).continuous
  apply cSM
  apply continuous_finsetSum;intro r _
  split_ifs
  · exact (continuous_apply r).comp csv
  · exact cCs⟩
def c3 (R:Type*)[CR R]{X Y:Type*}[TS X]
 [TS Y] (H:C(uI × X,Y)) (n:ℕ) :
 SC R n X →ₗ[R] SC R (n+1) Y:=
 fLC R (λ J=>
  ∑ j:Fin (n+1),(-1:R) ^ j.1•sG (H.comp ((cPM (zR uI) J).comp (c4 j))))
lemma f3 {R:Type*}[CR R]{X Y:Type*}[TS X][TS Y]
 (H:C(uI × X,Y)) {n:ℕ} (J:SS n X) :
 c3 R H n (sG J) =
  ∑ j:Fin (n+1),(-1:R) ^ j.1 •
   sG (H.comp ((cPM (zR uI) J).comp (c4 j))):= by
 simp[c3,sG]
lemma ur {n:ℕ} :
 (c4 (n:=n) 0).comp (zn 0) =
  ⟨λ t=>(1,t),continuous_const.prodMk continuous_id⟩:= by
 ext t
 · change ∑ r:Fin (n+2),(if 0 < r.1 then (zn 0 t).1 r else 0)=1
   have h0:(zn 0 t).1 0=0:= by rw[x3];simp
   have:∑ r:Fin (n+2),(if 0 < r.1 then (zn 0 t).1 r else 0) =
    ∑ r:Fin (n+2),(zn 0 t).1 r:= by
    apply fC rfl;intro r _
    by_cases hr:r=0
    · subst r;simp[h0]
    · have:0 < r.1:=Nat.pos_of_ne_zero (λ h=>hr (Fin.ext h))
      simp[this]
   rw[this];exact (zn 0 t).2.2
 · rename_i q
   have hcomp:(a6 (λ r=>sV (a9 (n:=n) 0 r))).comp (zn 0) =
    zR (z7 n):= by
    rw[xT]
    have:(λ r=>sV (a9 (n:=n) 0 r)) ∘ Fin.succAbove 0=sV:= by ext j;simp[a9,Fin.succAbove_zero]
    rw[this,wz]
   exact cA (λ f:C(z7 n,z7 n)=>(f t).1 q) hcomp
lemma uq {n:ℕ} :
 (c4 (n:=n) (Fin.last n)).comp (zn (Fin.last (n+1))) =
  ⟨λ t=>(0,t),continuous_const.prodMk continuous_id⟩:= by
 ext t
 · change ∑ r:Fin (n+2),(if n < r.1 then (zn (Fin.last (n+1)) t).1 r else 0)=0
   apply Finset.sum_eq_zero;intro r _
   by_cases hr:r=Fin.last (n+1)
   · subst r;rw[x3];simp
   · have:¬ n < r.1:= by
      have:r.1 ≠ n+1:=λ h=>hr (Fin.ext h)
      omega
     simp[this]
 · rename_i q
   have hcomp:(a6 (λ r=>sV (a9 (n:=n) (Fin.last n) r))).comp
    (zn (Fin.last (n+1)))=zR (z7 n):= by
    rw[xT]
    have:(λ r=>sV (a9 (n:=n) (Fin.last n) r)) ∘
     Fin.succAbove (Fin.last (n+1))=sV:= by
     ext j;simp[a9,Fin.succAbove_last,Fin.is_le]
    rw[this,wz]
   exact cA (λ f:C(z7 n,z7 n)=>(f t).1 q) hcomp
lemma t1 {n:ℕ} (j:Fin n) :
 (c4 (n:=n) j.succ).comp (zn j.succ.castSucc) =
  (c4 (n:=n) j.castSucc).comp (zn j.succ.castSucc):= by
 ext t
 · change ∑ r:Fin (n+2),(if j.1+1 < r.1 then (zn j.succ.castSucc t).1 r else 0) =
    ∑ r:Fin (n+2),(if j.1 < r.1 then (zn j.succ.castSucc t).1 r else 0)
   apply fC rfl;intro r _
   by_cases hr:r=j.succ.castSucc
   · subst r;rw[x3];simp
   · have:r.1 ≠ j.1+1:=λ h=>hr (Fin.ext h)
     have hiff:(j.1+1 < r.1)<->(j.1 < r.1):= by omega
     simp[hiff]
 · rename_i q
   have hidx:(λ r=>sV (a9 (n:=n) j.succ r)) ∘ j.succ.castSucc.succAbove =
    (λ r=>sV (a9 (n:=n) j.castSucc r)) ∘ j.succ.castSucc.succAbove:= by
    ext r s
    have hne:(j.succ.castSucc.succAbove r).1 ≠ j.1+1:=λ h=>
     Fin.succAbove_ne j.succ.castSucc r (Fin.ext h)
    have hp:a9 j.succ (j.succ.castSucc.succAbove r) =
     a9 j.castSucc (j.succ.castSucc.succAbove r):= by
     ext;have hr_ne:(j.succ.castSucc.succAbove r).1 ≠ j.1+1:=hne;unfold a9
     by_cases h:(j.succ.castSucc.succAbove r).1<=j.1
     · have h1:(j.succ.castSucc.succAbove r).1<=j.succ.1:= by rw[Fin.val_succ];omega
       have h2:(j.succ.castSucc.succAbove r).1<=j.castSucc.1:=h;rw[dif_pos h1,dif_pos h2]
     · have h1:¬ (j.succ.castSucc.succAbove r).1<=j.succ.1:= by rw[Fin.val_succ];omega
       have h2:¬ (j.succ.castSucc.succAbove r).1<=j.castSucc.1:=h;rw[dif_neg h1,dif_neg h2]
    exact cSA (cA (λ x=>(sV x).1) hp) s
   have:=cA (λ f:C(z7 n,z7 n)=>(f t).1 q)
    (by rw[xT,xT,hidx] :
     (a6 (λ r=>sV (a9 j.succ r))).comp (zn j.succ.castSucc) =
     (a6 (λ r=>sV (a9 j.castSucc r))).comp (zn j.succ.castSucc))
   exact this
lemma xK {m:ℕ} (a:Fin (m+1)) (r:Fin m) :
 (a.succAbove r).1=if r.1 < a.1 then r.1 else r.1+1:= by
 unfold Fin.succAbove
 by_cases h:r.1 < a.1
 · have h':r.castSucc < a:=h
   rw[if_pos h',if_pos h];rfl
 · have h':¬ r.castSucc < a:=h
   rw[if_neg h',if_neg h];rfl
lemma l6 {n:ℕ}{a:Fin (n+2)}{b:Fin (n+1)} (h:a.1<=b.1) :
 (c4 (n:=n+1) b.succ).comp (zn a.castSucc) =
  (⟨Prod.map id (zn a),continuous_id.prodMap (zn a).continuous⟩ :
   C(uI × z7 n,uI × z7 (n+1))).comp (c4 b):= by
 ext t
 · change ∑ r:Fin (n+3),(if b.1+1 < r.1 then (zn a.castSucc t).1 r else 0) =
    ∑ r:Fin (n+2),(if b.1 < r.1 then t.1 r else 0)
   rw[Fin.sum_univ_succAbove _ a.castSucc]
   have h0:(zn a.castSucc t).1 a.castSucc=0:= by rw[x3];simp
   simp only[h0,ite_self,zero_add];apply fC rfl;intro r _
   have kl:(zn a.castSucc t).1 (a.castSucc.succAbove r)=t.1 r:= by rw[x3];simp
   rw[kl]
   have hiff:(b.1+1 < (a.castSucc.succAbove r).1)<->(b.1 < r.1):= by rw[xK];simp only[Fin.val_castSucc];split_ifs <;> omega
   simp[hiff]
 · rename_i q
   have hcomp:(a6 (λ r=>sV (a9 (n:=n+1) b.succ r))).comp (zn a.castSucc) =
    (zn a).comp (a6 (λ r=>sV (a9 (n:=n) b r))):= by
    rw[xT,zn,wG];congr 1;ext r s
    have hp:a9 (n:=n+1) b.succ (a.castSucc.succAbove r) =
     a.succAbove (a9 (n:=n) b r):= by
     ext
     by_cases h1:r.1<=b.1
     · have h2:(a.castSucc.succAbove r).1<=b.1+1:= by rw[xK];simp only[Fin.val_castSucc];split_ifs <;> omega
       simp only[a9,Fin.val_succ,h1,h2,↓reduceDIte];rw[xK,xK]
       by_cases h3:r.1 < a.1 <;> simp[h3]
     · have h2:¬ (a.castSucc.succAbove r).1<=b.1+1:= by rw[xK];simp only[Fin.val_castSucc];split_ifs <;> omega
       simp only[a9,Fin.val_succ,h1,h2,↓reduceDIte];rw[xK,xK];simp only[Fin.val_castSucc];split_ifs <;> omega
    have hrv:a6 (λ j=>sV (a.succAbove j)) (sV (a9 (n:=n) b r)) =
     sV (a.succAbove (a9 (n:=n) b r)):= by
     apply zN;exact wy _ _
    change (sV (a9 (n:=n+1) b.succ (a.castSucc.succAbove r))).1 s =
     (a6 (λ j=>sV (a.succAbove j)) (sV (a9 (n:=n) b r))).1 s
    rw[hrv,hp]
   exact cA (λ f:C(z7 (n+1),z7 (n+1))=>(f t).1 q) hcomp
lemma l7 {n:ℕ}{a:Fin (n+2)}{b:Fin (n+1)} (h:b.1 < a.1) :
 (c4 (n:=n+1) b.castSucc).comp (zn a.succ) =
  (⟨Prod.map id (zn a),continuous_id.prodMap (zn a).continuous⟩ :
   C(uI × z7 n,uI × z7 (n+1))).comp (c4 b):= by
 ext t
 · change ∑ r:Fin (n+3),(if b.1 < r.1 then (zn a.succ t).1 r else 0) =
    ∑ r:Fin (n+2),(if b.1 < r.1 then t.1 r else 0)
   rw[Fin.sum_univ_succAbove _ a.succ]
   have h0:(zn a.succ t).1 a.succ=0:= by rw[x3];simp
   simp only[h0,ite_self,zero_add];apply fC rfl;intro r _
   have kl:(zn a.succ t).1 (a.succ.succAbove r)=t.1 r:= by rw[x3];simp
   rw[kl]
   have hiff:(b.1 < (a.succ.succAbove r).1)<->(b.1 < r.1):= by rw[xK];simp only[Fin.val_succ];split_ifs <;> omega
   simp[hiff]
 · rename_i q
   have hcomp:(a6 (λ r=>sV (a9 (n:=n+1) b.castSucc r))).comp (zn a.succ) =
    (zn a).comp (a6 (λ r=>sV (a9 (n:=n) b r))):= by
    rw[xT,zn,wG];congr 1;ext r s
    have hp:a9 (n:=n+1) b.castSucc (a.succ.succAbove r) =
     a.succAbove (a9 (n:=n) b r):= by
     ext
     by_cases h1:r.1<=b.1
     · have h2:(a.succ.succAbove r).1<=b.1:= by rw[xK];simp only[Fin.val_succ];split_ifs <;> omega
       simp only[a9,Fin.val_castSucc,h1,h2,↓reduceDIte];rw[xK,xK];simp only[Fin.val_succ];split_ifs <;> omega
     · have h2:¬ (a.succ.succAbove r).1<=b.1:= by rw[xK];simp only[Fin.val_succ];split_ifs <;> omega
       simp only[a9,Fin.val_castSucc,h1,h2,↓reduceDIte];rw[xK,xK];simp only[Fin.val_succ];split_ifs <;> omega
    have hrv:a6 (λ j=>sV (a.succAbove j)) (sV (a9 (n:=n) b r)) =
     sV (a.succAbove (a9 (n:=n) b r)):= by
     apply zN;exact wy _ _
    change (sV (a9 (n:=n+1) b.castSucc (a.succ.succAbove r))).1 s =
     (a6 (λ j=>sV (a.succAbove j)) (sV (a9 (n:=n) b r))).1 s
    rw[hrv,hp]
   exact cA (λ f:C(z7 (n+1),z7 (n+1))=>(f t).1 q) hcomp
lemma vt (R:Type*)[CR R]{X Y:Type*}[TS X]
 [TS Y] (H:C(uI × X,Y))
 (f g:C(X,Y)) (hf:∀ x,H (0,x)=f x) (hg:∀ x,H (1,x)=g x) (n:ℕ) :
 (sB R (n+1) Y).comp (c3 R H (n+1))+(c3 R H n).comp (sB R n X) =
  sM R (n+1) g-sM R (n+1) f:= by
 apply xt;intro J
 change sB R (n+1) Y (c3 R H (n+1) (sG J))+c3 R H n (sB R n X (sG J)) =
  sM R (n+1) g (sG J)-sM R (n+1) f (sG J)
 rw[f3,sBg,mSm,mSm,sMg,sMg];simp_rw[mS1,sBg,f3,fSS2,sSL,<- sPA]
 let term:Fin (n+3)->Fin (n+2)->SC R (n+1) Y:=λ i j=>
  (-1:R) ^ (j.1+i.1)•sG (H.comp ((cPM (zR uI) J).comp
   ((c4 j).comp (zn i))))
 have h1:∑ j:Fin (n+2),∑ i:Fin (n+3),
  (-1:R) ^ (j.1+i.1) •
   sG (z8 i (H.comp ((cPM (zR uI) J).comp (c4 j)))) =
  ∑ p:Fin (n+3) × Fin (n+2),term p.1 p.2:= by
  rw[Fintype.sum_prod_type_right];rfl
 rw[h1];let fTop:Fin (n+3) × Fin (n+2):=(0,0);let fBot:Fin (n+3) × Fin (n+2):=(Fin.last (n+2),Fin.last (n+1));let diagA:Fin (n+1)->Fin (n+3) × Fin (n+2):=λ k=>(k.succ.castSucc,k.succ);let diagB:Fin (n+1)->Fin (n+3) × Fin (n+2):=λ k=>(k.succ.castSucc,k.castSucc)
 let off:Fin (n+2) × Fin (n+1)->Fin (n+3) × Fin (n+2):=λ ⟨a,b⟩=>
  if a.1<=b.1 then (a.castSucc,b.succ) else (a.succ,b.castSucc)
 let Idx:=(Unit ⊕ Unit) ⊕ (Fin (n+1) ⊕ Fin (n+1)) ⊕ (Fin (n+2) × Fin (n+1))
 let invF:Idx->Fin (n+3) × Fin (n+2):=λ s=>match s with
  | Sum.inl (Sum.inl ())=>fTop
  | Sum.inl (Sum.inr ())=>fBot
  | Sum.inr (Sum.inl (Sum.inl k))=>diagA k
  | Sum.inr (Sum.inl (Sum.inr k))=>diagB k
  | Sum.inr (Sum.inr p)=>off p
 have hinvF_inj:Function.Injective invF:= by
  intro s1 s2 heq;have h1:=cA Prod.fst heq;have h2:=cA Prod.snd heq;have hfv:=cA Fin.val h1;have hgv:=cA Fin.val h2
  cases s1 with
  | inl u₁=>
   cases u₁ <;> cases s2 with
   | inl u₂=>cases u₂ <;> simp[invF,fTop,fBot] at hfv hgv ⊢
   | inr v₂=>
    cases v₂ with
    | inl d₂=>cases d₂ <;> simp[invF,fTop,fBot,diagA,diagB] at hfv hgv <;> omega
    | inr p2=>
     rcases p2 with ⟨a,b⟩;have ha:=a.isLt;have hb:=b.isLt;simp only[invF,fTop,fBot,off,Fin.val_zero,Fin.val_last] at hfv hgv
     split_ifs at hfv hgv <;>
      simp only[Fin.val_castSucc,Fin.val_succ] at hfv hgv <;> omega
  | inr v₁=>
   cases v₁ with
   | inl d₁=>
    cases d₁ with
    | inl k₁=>
     cases s2 with
     | inl u₂=>cases u₂ <;> simp[invF,fTop,fBot,diagA] at hfv hgv;omega
     | inr v₂=>
      cases v₂ with
      | inl d₂=>
       cases d₂ with
       | inl k₂=>simp only[invF,diagA,Fin.val_castSucc,Fin.val_succ] at hfv hgv;congr 3;ext;omega
       | inr k₂=>simp only[invF,diagA,diagB,Fin.val_castSucc,Fin.val_succ] at hfv hgv;omega
      | inr p2=>rcases p2 with ⟨a,b⟩;simp only[invF,diagA,off] at hfv hgv;split_ifs at hfv hgv <;> (simp only[Fin.val_castSucc,Fin.val_succ] at hfv hgv;omega)
    | inr k₁=>
     cases s2 with
     | inl u₂=>cases u₂ <;> simp[invF,fTop,fBot,diagB] at hfv hgv;omega
     | inr v₂=>
      cases v₂ with
      | inl d₂=>
       cases d₂ with
       | inl k₂=>simp only[invF,diagA,diagB,Fin.val_castSucc,Fin.val_succ] at hfv hgv;omega
       | inr k₂=>simp only[invF,diagB,Fin.val_castSucc,Fin.val_succ] at hfv hgv;congr 3;ext;omega
      | inr p2=>rcases p2 with ⟨a,b⟩;simp only[invF,diagB,off] at hfv hgv;split_ifs at hfv hgv <;> (simp only[Fin.val_castSucc,Fin.val_succ] at hfv hgv;omega)
   | inr p1=>
    rcases p1 with ⟨a₁,b₁⟩;cases s2 with
    | inl u₂=>cases u₂ <;> simp only[invF,fTop,fBot,off] at hfv hgv <;> split_ifs at hfv hgv <;> simp_all
    | inr v₂=>
     cases v₂ with
     | inl d₂=>cases d₂ <;> simp only[invF,diagA,diagB,off] at hfv hgv <;> split_ifs at hfv hgv <;> (simp only[Fin.val_castSucc,Fin.val_succ] at hfv hgv;omega)
     | inr p2=>rcases p2 with ⟨a₂,b₂⟩;simp only[invF,off] at hfv hgv;split_ifs at hfv hgv <;> simp_all <;> (congr 2;ext <;> omega)
 have hcard_eq:Fintype.card Idx=Fintype.card (Fin (n+3) × Fin (n+2)):= by simp only[Idx,Fintype.card_sum,Fintype.card_unit,Fintype.card_prod,Fintype.card_fin];ring
 let e:Idx ≃ Fin (n+3) × Fin (n+2):=
  Equiv.ofBijective invF ((Fintype.bijective_iff_injective_and_card invF).mpr ⟨hinvF_inj,hcard_eq⟩)
 rw[<- Equiv.sum_comp e]
 have hsum_e:∑ s:Idx,term (e s).1 (e s).2 =
  (term fTop.1 fTop.2+term fBot.1 fBot.2) +
   ((∑ k:Fin (n+1),term (diagA k).1 (diagA k).2 +
    ∑ k:Fin (n+1),term (diagB k).1 (diagB k).2) +
    ∑ p:Fin (n+2) × Fin (n+1),term (off p).1 (off p).2):= by
  simp only[e,Idx]
  rw[Fintype.sum_sum_type,Fintype.sum_sum_type,Fintype.sum_sum_type,
   Fintype.sum_sum_type,Fintype.sum_unique,Fintype.sum_unique]
  rfl
 rw[hsum_e]
 have hdiag:∑ k:Fin (n+1),term (diagA k).1 (diagA k).2 +
  ∑ k:Fin (n+1),term (diagB k).1 (diagB k).2=0:= by
  rw[<- fMA];apply Finset.sum_eq_zero;intro k _
  dsimp[term,diagA,diagB]
  rw[show k.castSucc.succ=k.succ.castSucc from Fin.ext rfl,t1 k];rw[show k.1+1+(k.1+1)=(k.1+(k.1+1))+1 by omega,sOS,<- sAS]
  have:(-1:R) ^ (k.1+(k.1+1))*(-1)+(-1:R) ^ (k.1+(k.1+1))=0:= by ring
  rw[this,zS]
 have hoff:∑ p:Fin (n+2) × Fin (n+1),term (off p).1 (off p).2 +
  ∑ a:Fin (n+2),∑ b:Fin (n+1),
   (-1:R) ^ (a.1+b.1)•sG (H.comp ((cPM (zR uI)
    (z8 a J)).comp (c4 b)))=0:= by
  rw[Fintype.sum_prod_type];simp_rw[<- fMA];apply Finset.sum_eq_zero;intro a _
  apply Finset.sum_eq_zero;intro b _
  dsimp[term,off]
  by_cases hab:a.1<=b.1
  · simp only[hab,↓reduceIte]
    rw[l6 hab,Fin.val_succ,fVC,
     show b.1+1+a.1=(a.1+b.1)+1 by omega,sOS]
    have jG:(cPM (zR uI) J).comp
     (⟨Prod.map id (zn a),continuous_id.prodMap (zn a).continuous⟩ :
      C(uI × z7 n,uI × z7 (n+1))) =
     cPM (zR uI) (z8 a J):=rfl
    rw[<- cCA (cPM _ _),jG,<- sAS]
    have:(-1:R) ^ (a.1+b.1)*(-1)+(-1:R) ^ (a.1+b.1)=0:= by ring
    rw[this,zS]
  · simp only[hab,↓reduceIte]
    have hba:b.1 < a.1:=Nat.lt_of_not_ge hab
    rw[l7 hba,fVC,Fin.val_succ,
     show b.1+(a.1+1)=(a.1+b.1)+1 by omega,sOS]
    have jG:(cPM (zR uI) J).comp
     (⟨Prod.map id (zn a),continuous_id.prodMap (zn a).continuous⟩ :
      C(uI × z7 n,uI × z7 (n+1))) =
     cPM (zR uI) (z8 a J):=rfl
    rw[<- cCA (cPM _ _),jG,<- sAS]
    have:(-1:R) ^ (a.1+b.1)*(-1)+(-1:R) ^ (a.1+b.1)=0:= by ring
    rw[this,zS]
 have htop_eq:term fTop.1 fTop.2=sG (g.comp J):= by dsimp[term,fTop];simp only[pow_zero,one_smul];congr 1;ext t;rw[ContinuousMap.comp_apply,ContinuousMap.comp_apply,ur];exact hg (J t)
 have hbot_eq:term fBot.1 fBot.2=-sG (f.comp J):= by
  dsimp[term,fBot]
  rw[show n+1+(n+2)=2*(n+1)+1 by omega,sOS,
   pow_mul,neg_one_sq,sPO,sOM,neg_one_smul]
  congr 1;congr 1;ext t;rw[ContinuousMap.comp_apply,ContinuousMap.comp_apply,uq];exact hf (J t)
 calc (term fTop.1 fTop.2+term fBot.1 fBot.2) +
       ((∑ k:Fin (n+1),term (diagA k).1 (diagA k).2 +
        ∑ k:Fin (n+1),term (diagB k).1 (diagB k).2) +
        ∑ p:Fin (n+2) × Fin (n+1),term (off p).1 (off p).2) +
       ∑ a:Fin (n+2),∑ b:Fin (n+1),(-1:R) ^ (a.1+b.1) •
        sG (H.comp ((cPM (zR uI) (z8 a J)).comp (c4 b)))
  = (term fTop.1 fTop.2+term fBot.1 fBot.2) +
      (∑ k:Fin (n+1),term (diagA k).1 (diagA k).2 +
       ∑ k:Fin (n+1),term (diagB k).1 (diagB k).2) +
      (∑ p:Fin (n+2) × Fin (n+1),term (off p).1 (off p).2 +
       ∑ a:Fin (n+2),∑ b:Fin (n+1),(-1:R) ^ (a.1+b.1) •
        sG (H.comp ((cPM (zR uI) (z8 a J)).comp (c4 b)))):= by abel
  _= sG (g.comp J)-sG (f.comp J):= by rw[htop_eq,hbot_eq,hdiag,hoff,aZ,aZ,sEN]
lemma vu (R:Type*)[CR R]{X Y:Type*}[TS X]
 [TS Y] (H:C(uI × X,Y))
 (f g:C(X,Y)) (hf:∀ x,H (0,x)=f x) (hg:∀ x,H (1,x)=g x) :
 (sB R 0 Y).comp (c3 R H 0)=sM R 0 g-sM R 0 f:= by
 apply xt;intro J
 change sB R 0 Y (c3 R H 0 (sG J))=sM R 0 g (sG J)-sM R 0 f (sG J)
 rw[f3,Fin.sum_univ_one,Fin.val_zero,pow_zero,oS,sBg,
  Fin.sum_univ_two,sMg,sMg]
 simp only[Fin.val_zero,pow_zero,one_smul,Fin.val_one,pow_one,neg_one_smul,sub_eq_add_neg];congr 1
 · congr 1;ext t;simp only[z8,ContinuousMap.comp_assoc]
   change H ((cPM (zR uI) J) ((c4 0).comp (zn 0) t))=g (J t);rw[ur];exact hg (J t)
 · congr 1;congr 1;ext t;simp only[z8,ContinuousMap.comp_assoc]
   change H ((cPM (zR uI) J) ((c4 (Fin.last 0)).comp (zn (Fin.last 1)) t))=f (J t);rw[uq];exact hf (J t)
def zv (R:Type*)[CR R] (n:ℕ)
 {X Y:Type*}[TS X][TS Y] (f:C(X,Y)) :
 SH R n X →ₗ[R] SH R n Y:=
 Submodule.mapQ _ _
  { toFun:=λ z=>⟨sM R n f z.1,by
     cases n with
     | zero=>trivial
     | succ n=>
      change sB R n Y (sM R (n+1) f z.1)=0
      have:=cA (λ g=>g z.1) (x9 R n f)
      simp only[LinearMap.comp_apply] at this
      rw[this,show sB R n X z.1=0 from z.2,mZ]⟩
    map_add':=λ a b=>zN (mA1 _ _ _)
    map_smul':=λ r a=>zN (mS1 _ _ _) }
  (by
   intro z hz;change sM R n f z.1∈wT R n Y;obtain ⟨w,hw⟩:=hz;refine ⟨sM R (n+1) f w,?_⟩
   have:=cA (λ g=>g w) (x9 R n f)
   simp only[LinearMap.comp_apply] at this
   rw[this,hw];rfl)
lemma w0 {R:Type*}[CR R]{n:ℕ}
 {X Y:Type*}[TS X][TS Y]
 {A:Set X}{B:Set Y} (f:C(X,Y)) (hf:∀ x∈A,f x∈B)
 {c:SC R n X} (hc:c∈sc R n X A) :
 sM R n f c∈sc R n Y B:= by
 induction hc using Submodule.span_induction with
 | mem x hx=>
  obtain ⟨J,hσ,rfl⟩:=hx
  rw[sMg];exact xi (by rintro _ ⟨t,rfl⟩;exact hf _ (hσ ⟨t,rfl⟩))
 | zero=>simp
 | add _ _ _ _ hx hy=>rw[mA1];exact sA _ hx hy
 | smul _ _ _ hx=>rw[mS1];exact sSm _ _ hx
lemma uw {R:Type*}[CR R] (n:ℕ)
 {X Y:Type*}[TS X][TS Y]
 {f g:C(X,Y)} (H:C(uI × X,Y))
 (hf:∀ x,H (0,x)=f x) (hg:∀ x,H (1,x)=g x) :
 zv R n f=zv R n g:= by
 apply lE;intro c
 refine inductionOn' c λ z=>?_
 change zD _=zD _;rw[sQe];change sM R n f z.1-sM R n g z.1∈wT R n Y
 suffices h:sM R n g z.1-sM R n f z.1∈wT R n Y by
  have:=sN _ h
  simpa [neg_sub] using this
 cases n with
 | zero=>
  refine ⟨c3 R H 0 z.1,?_⟩
  have:=cA (λ φ=>φ z.1) (vu R H f g hf hg)
  simpa only [lC,LinearMap.sub_apply] using this
 | succ n=>
  refine ⟨c3 R H (n+1) z.1,?_⟩
  have:=cA (λ φ=>φ z.1) (vt R H f g hf hg n)
  simp only[LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply] at this;rw[show sB R n X z.1=0 from z.2,mZ,aZ] at this;exact this
def y6 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X):Submodule R (SC R n X):=
 match n with
 | 0=>⊤
 | n+1=>(sc R n X A).comap (sB R n X)
def w1 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X):Submodule R (SC R n X):=
 wT R n X⊔sc R n X A
abbrev RH (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X] (A:Set X) :
 Type _:=
 letI:=(y6 R n X A).addCommGroup
 letI:=(y6 R n X A).module
 @HasQuotient.Quotient (↥(y6 R n X A)) (Submodule R ↥(y6 R n X A))
  Submodule.hasQuotient (Submodule.comap (y6 R n X A).subtype (w1 R n X A))
lemma mem_rIm_iff {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 {A:Set X}{c:SC R n X} :
 c∈w1 R n X A<->∃ w:SC R (n+1) X,∃ a∈sc R n X A,c=sB R n X w+a:= by
 constructor
 · intro hc
   obtain ⟨b,hb,a,ha,rfl⟩:=Submodule.mem_sup.mp hc;obtain ⟨w,rfl⟩:=hb;exact ⟨w,a,ha,rfl⟩
 · rintro ⟨w,a,ha,rfl⟩
   exact Submodule.add_mem_sup ⟨w,rfl⟩ ha
def ub {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 {A:Set X} (z:SC R n X) (hz:z∈y6 R n X A):RH R n X A:=
 zD ⟨z,hz⟩
lemma l8 {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 {A:Set X} (z:SC R n X) (hz:z∈y6 R n X A) :
 ub z hz=0<->z∈w1 R n X A:=
 sQz _
def wS {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 (z:SC R n X) (hz:z∈y2 R n X):SH R n X:=
 zD ⟨z,hz⟩
def zu (R:Type*)[CR R] (n:ℕ)
 {X Y:Type*}[TS X][TS Y]
 {A:Set X}{B:Set Y} (f:C(X,Y)) (hf:∀ x∈A,f x∈B) :
 RH R n X A →ₗ[R] RH R n Y B:=
 Submodule.mapQ _ _
  { toFun:=λ z=>⟨sM R n f z.1,by
     cases n with
     | zero=>trivial
     | succ n=>
      change sB R n Y (sM R (n+1) f z.1)∈sc R n Y B
      have:=cA (λ g=>g z.1) (x9 R n f)
      simp only[LinearMap.comp_apply] at this
      rw[this];exact w0 f hf z.2⟩
    map_add':=λ a b=>zN (mA1 _ _ _)
    map_smul':=λ r a=>zN (mS1 _ _ _) }
  (by
   intro z hz;obtain ⟨w,a,ha,hwa⟩:=mem_rIm_iff.mp hz;change sM R n f z.1∈w1 R n Y B;rw[show z.1=sB R n X w+a from hwa,mA1];refine mem_rIm_iff.mpr ⟨sM R (n+1) f w,sM R n f a,w0 f hf ha,?_⟩
   congr 1
   have:=cA (λ g=>g w) (x9 R n f)
   simp only[LinearMap.comp_apply] at this
   exact this.symm)
@[simp]
def f4 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X):SH R n X →ₗ[R] RH R n X A:=
 Submodule.mapQ _ _
  { toFun:=λ z=>⟨z.1,by
     cases n with
     | zero=>trivial
     | succ n=>
      change sB R n X z.1∈sc R n X A
      rw[show sB R n X z.1=0 from z.2];exact sZ _⟩
    map_add':=λ _ _=>rfl
    map_smul':=λ _ _=>rfl }
  (λ z hz=>sMl hz)
def zY {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X]{A:Set X} (c:SC R k X)
 (_hc:c∈sc R k X A):SC R k A:=
 Finsupp.sum c λ J a=>
  if h:range J⊆A then
   a•sG ⟨λ t=>⟨J t,h ⟨t,rfl⟩⟩,J.continuous.subtype_mk _⟩
  else 0
lemma v3 {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X] (A:Set X) (c:SC R k ↥A) :
 sM R k (iM:C(↥A,X)) c∈sc R k X A:=
 w0 (A:=univ) _ (λ x _=>x.2)
  (msI.mpr λ _ _ _ _=>mem_univ _)
lemma ux {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X]{A B:Set X} (hAB:A⊆B) (c:SC R k ↥A) :
 sM R k (iM:C(↥A,X)) c∈sc R k X B:=
 w0 (A:=univ) _ (λ x _=>hAB x.2)
  (msI.mpr λ _ _ _ _=>mem_univ _)
lemma y1 {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X]{A:Set X} (c:SC R k X)
 (hc:c∈sc R k X A) :
 sM R k (iM:C(A,X)) (zY c hc)=c:= by
 rw[zY,Finsupp.sum,mSm]
 conv_rhs=>rw[<- Finsupp.sum_single c,Finsupp.sum]
 apply fC rfl;intro J hσ
 have hmem:=(msI.mp hc) J hσ;rw[dif_pos hmem,mS1,sMg]
 have:(iM:C(A,X)).comp
  ⟨λ t=>⟨J t,hmem ⟨t,rfl⟩⟩,J.continuous.subtype_mk _⟩=J:=rfl
 rw[this];simp[sG]
lemma xJ {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X]{A:Set X} :
 Function.Injective (sM R k (iM:C(A,X))):= by
 intro a b hab
 have kT:Function.Injective (λ J:SS k A=>
  (iM:C(A,X)).comp J):= by
  intro J₁ J₂ h;ext t;exact cA (λ f:SS k X=>f t) h
 ext J
 have h1:=cA (λ c:SC R k X=>
  c ((iM:C(A,X)).comp J)) hab
 change Finsupp.mapDomain _ a _=Finsupp.mapDomain _ b _ at h1
 rwa [Finsupp.mapDomain_apply kT,Finsupp.mapDomain_apply kT] at h1
def rC (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X):RH R (n+1) X A →ₗ[R] SH R n A:=
 let toKer:↥(y6 R (n+1) X A) →ₗ[R] ↥(y2 R n A):=
  { toFun:=λ z=>⟨zY (sB R n X z.1) z.2,by
     cases n with
     | zero=>trivial
     | succ n=>
      change sB R n A (zY (sB R (n+1) X z.1) z.2)=0;apply xJ
      rw[mZ]
      have:=cA (λ g=>g (zY (sB R (n+1) X z.1) z.2))
       (x9 R n (iM:C(A,X)))
      simp only[LinearMap.comp_apply] at this;rw[<- this,y1 (sB R (n+1) X z.1) z.2];exact cA (λ g:SC R (n+2) X →ₗ[R] SC R n X=>g z.1)
       (wE R n X)⟩
    map_add':=λ z₁ z₂=>zN (xJ (by
     have h1:(z₁+z₂).1=z₁.1+z₂.1:=rfl
     show sM R n _ (zY (sB R n X (z₁+z₂).1) (z₁+z₂).2) =
      sM R n _ (zY (sB R n X z₁.1) z₁.property +
       zY (sB R n X z₂.1) z₂.property)
     rw[y1 (sB R n X (z₁+z₂).1) (z₁+z₂).2,mA1,
      y1 (sB R n X z₁.1) z₁.property,
      y1 (sB R n X z₂.1) z₂.property,h1,mA1]))
    map_smul':=λ r z=>zN (xJ (by
     have h1:(r•z).1=r•z.1:=rfl
     show sM R n _ (zY (sB R n X (r•z).1) (r•z).2) =
      sM R n _ (r•zY (sB R n X z.1) z.2)
     rw[y1 (sB R n X (r•z).1) (r•z).2,mS1,
      y1 (sB R n X z.1) z.2,h1,mS1])) }
 Submodule.mapQ _ _ toKer (by
  intro z hz;obtain ⟨w,a,ha,hwa⟩:=mem_rIm_iff.mp hz
  have gm:sB R n X z.1=sB R n X a:= by
   rw[show z.1=sB R (n+1) X w+a from hwa,mA1]
   have hw0:sB R n X (sB R (n+1) X w)=0:=
    cA (λ f:SC R (n+2) X →ₗ[R] SC R n X=>f w) (wE R n X)
   rw[hw0,zA]
  change zY (sB R n X z.1) z.2∈wT R n A;refine ⟨zY a ha,xJ ?_⟩
  have:=cA (λ g=>g (zY a ha))
   (x9 R n (iM:C(A,X)))
  simp only[LinearMap.comp_apply] at this
  rw[<- this,y1 a ha,y1 (sB R n X z.1) z.2,gm])
def z6 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X] (A:Set X) :
 Submodule R (SS n X->R) where
 carrier:={φ|∀ J:SS n X,range J⊆A->φ J=0}
 add_mem':=λ {φ a} h₁ h₂ J hσ=> by change φ J+a J=0;rw[h₁ J hσ,h₂ J hσ,aZ]
 zero_mem':=λ _ _=>rfl
 smul_mem':=λ r φ hφ J hσ=> by change r*φ J=0;rw[hφ J hσ,mZ0]
def z5 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X] :
 (SS n X->R) →ₗ[R] (SS (n+1) X->R) where
 toFun φ J:=∑ i:Fin (n+2),(-1:R) ^ i.1*φ (z8 i J)
 map_add' φ a:= by ext J;simp[mul_add,Finset.sum_add_distrib]
 map_smul' r φ:= by ext J;simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum];apply fC rfl;intro i _;ring
lemma zf (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X] :
 (z5 R (n+1) X).comp (z5 R n X)=0:= by
 apply lE;intro φ;ext J
 change ∑ a:Fin (n+3),(-1:R) ^ a.1*∑ b:Fin (n+2),(-1:R) ^ b.1*φ (z8 b (z8 a J))=0;simp_rw[fMS2,<- mAs,<- sPA];exact vg (R:=R) (M:=R) n (λ a b=>φ (z8 b (z8 a J)))
  (λ i j hij=>cA φ (f6 hij J))
lemma zE {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 {A:Set X}{φ:SS n X->R} (hφ:φ∈z6 R n X A) :
 z5 R n X φ∈z6 R (n+1) X A:= by
 change ∀ J:SS (n+1) X,range J⊆A->(z5 R n X φ) J=0;intro J hσ;change ∑ i:Fin (n+2),(-1:R) ^ i.1*φ (z8 i J)=0;apply Finset.sum_eq_zero;intro i _
 rw[hφ (z8 i J) (λ y ⟨t,ht⟩=>hσ ⟨zn i t,ht⟩),mZ0]
def yB (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X):Submodule R (SS n X->R):=
 z6 R n X A⊓LinearMap.ker (z5 R n X)
def xF (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X):Submodule R (SS n X->R):=
 match n with
 | 0=>⊥
 | n+1=>Submodule.map (z5 R n X) (z6 R n X A)
abbrev RC (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X] (A:Set X) :
 Type _:=
 letI:=(yB R n X A).addCommGroup
 letI:=(yB R n X A).module
 @HasQuotient.Quotient (↥(yB R n X A)) (Submodule R ↥(yB R n X A))
  Submodule.hasQuotient (Submodule.comap (yB R n X A).subtype (xF R n X A))
def yp (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 {A B:Set X} (hBA:B⊆A):RC R n X A →ₗ[R] RC R n X B:=
 Submodule.mapQ _ _
  { toFun:=λ φ=>⟨φ.1,⟨λ J hσ=>(φ.property.1:∀ b,_->_) J (hσ.trans hBA),φ.property.2⟩⟩
    map_add':=λ _ _=>rfl
    map_smul':=λ _ _=>rfl }
  (by
   intro φ hφ
   cases n with
   | zero=>exact hφ
   | succ n=>
    obtain ⟨a,hψ,heq⟩:=hφ
    exact ⟨a,λ J hσ=>(hψ:∀ b,_->_) J (hσ.trans hBA),heq⟩)
lemma xy {R A1 A2 A3 A4 A5 B1 B2 B3 B4 B5:Type*}[CR R]
 [AG A1][Module R A1][AG A2][Module R A2]
 [AG A3][Module R A3][AG A4][Module R A4]
 [AG A5][Module R A5]
 [AG B1][Module R B1][AG B2][Module R B2]
 [AG B3][Module R B3][AG B4][Module R B4]
 [AG B5][Module R B5]
 (a₁:A1 →ₗ[R] A2) (a₂:A2 →ₗ[R] A3) (a₃:A3 →ₗ[R] A4) (a₄:A4 →ₗ[R] A5)
 (b₁:B1 →ₗ[R] B2) (b₂:B2 →ₗ[R] B3) (b₃:B3 →ₗ[R] B4) (b₄:B4 →ₗ[R] B5)
 (f₁:A1 →ₗ[R] B1) (f₂:A2 →ₗ[R] B2) (f₃:A3 →ₗ[R] B3) (f₄:A4 →ₗ[R] B4) (f₅:A5 →ₗ[R] B5)
 (hc₁:∀ x,f₂ (a₁ x)=b₁ (f₁ x))
 (hc₂:∀ x,f₃ (a₂ x)=b₂ (f₂ x))
 (hc₃:∀ x,f₄ (a₃ x)=b₃ (f₃ x))
 (hc₄:∀ x,f₅ (a₄ x)=b₄ (f₄ x))
 (hA1:∀ y,a₂ (a₁ y)=0)
 (hA3:∀ x,a₃ x=0->∃ y,a₂ y=x)
 (hA4:∀ x,a₄ x=0->∃ y,a₃ y=x)
 (hB₂:∀ x,b₂ x=0->∃ y,b₁ y=x)
 (hB₃:∀ x,b₃ x=0->∃ y,b₂ y=x)
 (hB₃₀:∀ y,b₄ (b₃ y)=0)
 (hs₁:Function.Surjective f₁)
 (hb₂:fB f₂)
 (hb4:fB f₄)
 (hi5:Function.Injective f₅) :
 fB f₃:= by
 constructor
 · rw[injective_iff_map_eq_zero]
   intro x hx
   have h4:f₄ (a₃ x)=0:= by rw[hc₃,hx,mZ]
   have ha3:a₃ x=0:=hb4.1 (by rwa [mZ])
   obtain ⟨y,hy⟩:=hA3 x ha3
   have hb2:b₂ (f₂ y)=0:= by rw[<- hc₂,hy,hx]
   obtain ⟨z,hz⟩:=hB₂ (f₂ y) hb2;obtain ⟨w,hw⟩:=hs₁ z
   have hy':y-a₁ w=0:=hb₂.1 (by rw[mSb,hc₁,hw,hz,sSf,mZ])
   rw[<- hy,sub_eq_zero.mp hy',hA1 w]
 · intro y
   obtain ⟨x₄,hx4⟩:=hb4.2 (b₃ y)
   have h5:f₅ (a₄ x₄)=0:= by rw[hc₄,hx4,hB₃₀ y]
   have ha4:a₄ x₄=0:=hi5 (by rwa [mZ])
   obtain ⟨x₃,hx3⟩:=hA4 x₄ ha4
   have h3:b₃ (y-f₃ x₃)=0:= by rw[mSb,<- hc₃,hx3,hx4,sSf]
   obtain ⟨y₂,hy₂⟩:=hB₃ (y-f₃ x₃) h3;obtain ⟨x₂,hx2⟩:=hb₂.2 y₂;refine ⟨x₃+a₂ x₂,?_⟩
   rw[mA1,hc₂,hx2,hy₂];abel
def zJ {X:Type*} (U V:Set X):Bool->Set X:=λ b=>if b then U else V
def zj {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X] (U:Set X):SC R k X →ₗ[R] SC R k X:=
 fLC R λ J=>if range J⊆U then sG J else 0
lemma zx {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X] (U:Set X) (c:SC R k X) :
 zj U c∈sc R k X U:= by
 rw[zj,fLA];apply sSm2;intro J _
 by_cases h:range J⊆U
 · dsimp only;rw[if_pos h];exact sSm _ _ (xi h)
 · dsimp only;rw[if_neg h];simp
lemma ye {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X]{U V:Set X}{c:SC R k X}
 (hc:c∈yn R (zJ U V) k) :
 c-zj U c∈sc R k X V:= by
 have hsub:yn R (zJ U V) k <=
  (sc R k X V).comap (LinearMap.id-zj U):= by
  rw[yn];refine iSup_le λ b=>Submodule.span_le.mpr ?_
  rintro _ ⟨J,hσ,rfl⟩
  change sG J-zj U (sG J)∈sc R k X V
  have hsf:zj (R:=R) U (sG J)=if range J⊆U then sG J else 0:= by simp[zj,sG]
  rw[hsf]
  cases b with
  | true=>
   have hU:range J⊆U:=hσ;rw[if_pos hU,sSf];exact sZ _
  | false=>
   have hV:range J⊆V:=hσ
   by_cases hU:range J⊆U
   · rw[if_pos hU,sSf];exact sZ _
   · rw[if_neg hU,sZ0];exact xi hV
 exact hsub hc
lemma wp {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X] (U V:Set X) :
 sc R k X U⊓sc R k X V=sc R k X (U∩V):= by
 ext c;simp only[Submodule.mem_inf,msI,Set.subset_inter_iff,forall_and]
def yW (R:Type*)[CR R] (n:ℕ)
 {X:Type*}[TS X] (U K:Set X)
 (hU:Ip U) (hKopen:Ip Kᶜ) (hKU:K⊆U) :
 RH R n U (Subtype.val ⁻¹' Kᶜ) ≃ₗ[R] RH R n X Kᶜ:= by
 let cU:=zJ U Kᶜ
 have tt:∀ b:Bool,Ip (cU b):=λ b=> by cases b <;> [exact hKopen;exact hU]
 have hcov:∀ x:X,∃ b:Bool,x∈cU b:=λ x=> by
  by_cases hx:x∈K
  · exact ⟨true,hKU hx⟩
  · exact ⟨false,hx⟩
 let e:C(U,X):=iM
 let toFun:RH R n U (Subtype.val ⁻¹' Kᶜ) →ₗ[R] RH R n X Kᶜ:=
  zu R n e (λ _ hx=>hx)
 let i (k:ℕ):=zM R cU tt hcov k;let D (k:ℕ):=sD R cU tt hcov k
 have hU_part_bdry:∀ z:↥(y6 R n X Kᶜ),
  zY (zj U (i n z.1)) (zx U _) ∈
   y6 R n U (Subtype.val ⁻¹' Kᶜ):= by
  intro z
  cases n with
  | zero=>trivial
  | succ n=>
   change sB R n U (zY (zj U (i (n+1) z.1)) _) ∈
    sc R n U (Subtype.val ⁻¹' Kᶜ)
   rw[msI];intro J hσ
   rintro _ ⟨t,rfl⟩
   have hbd:sB R n X (zj U (i (n+1) z.1))∈sc R n X Kᶜ:= by
    have h1:sB R n X (i (n+1) z.1)∈sc R n X Kᶜ:= by rw[yt];exact zp cU tt hcov z.2
    have h2:sB R n X (i (n+1) z.1-zj U (i (n+1) z.1))∈sc R n X Kᶜ:=
     ys (ye (yF cU tt hcov (n+1) z.1))
    have:=sSb _ h1 h2
    simpa [mSb] using this
   have hmap':=cA (λ g=>g (zY (zj U (i (n+1) z.1)) (zx U _)))
    (x9 R n e)
   simp only[LinearMap.comp_apply] at hmap';rw[y1] at hmap';have hmem_map:sM R n e (sB R n U (zY (zj U (i (n+1) z.1)) (zx U _))) ∈
    sc R n X Kᶜ:= by rw[<- hmap'];exact hbd
   have kT:Function.Injective (λ d:SS n U=>e.comp d):=λ d₁ d₂ h=> by ext s;exact cA (λ f:SS n X=>f s) h
   have kO:e.comp J∈(sM R n e (sB R n U (zY (zj U (i (n+1) z.1)) (zx U _)))).support:= by rw[Finsupp.mem_support_iff];change Finsupp.mapDomain _ _ _ ≠ 0;rw[Finsupp.mapDomain_apply kT];exact fMp hσ
   exact (msI.mp hmem_map) (e.comp J) kO ⟨t,rfl⟩
 let invToKer:↥(y6 R n X Kᶜ) →ₗ[R] ↥(y6 R n U (Subtype.val ⁻¹' Kᶜ)):=
  { toFun:=λ z=>⟨zY (zj U (i n z.1)) (zx U _),hU_part_bdry z⟩
    map_add':=λ z₁ z₂=>zN (xJ (by
     have h1:(z₁+z₂).1=z₁.1+z₂.1:=rfl
     show sM R n e (zY (zj U (i n (z₁+z₂).1)) (zx U _)) =
      sM R n e (zY (zj U (i n z₁.1)) (zx U _) +
       zY (zj U (i n z₂.1)) (zx U _))
     rw[y1 (zj U (i n (z₁+z₂).1)) (zx U _),
      mA1,y1 (zj U (i n z₁.1)) (zx U _),
      y1 (zj U (i n z₂.1)) (zx U _),
      h1,mA1,mA1]))
    map_smul':=λ r z=>zN (xJ (by
     have h1:(r•z).1=r•z.1:=rfl
     show sM R n e (zY (zj U (i n (r•z).1)) (zx U _)) =
      sM R n e (r•zY (zj U (i n z.1)) (zx U _))
     rw[y1 (zj U (i n (r•z).1)) (zx U _),
      mS1,y1 (zj U (i n z.1)) (zx U _),
      h1,mS1,mS1])) }
 let invFun:RH R n X Kᶜ →ₗ[R] RH R n U (Subtype.val ⁻¹' Kᶜ):=
  Submodule.mapQ _ _ invToKer (by
   intro z hz;obtain ⟨w,a,ha,hwa⟩:=mem_rIm_iff.mp hz
   have hrw:i n z.1=sB R n X (i (n+1) w)+i n a:= by rw[show z.1=sB R n X w+a from hwa,mA1,<- yt]
   have hsub_K:zj U (i n z.1)-sB R n X (zj U (i (n+1) w)) ∈
    sc R n X Kᶜ:= by
    have h1:i n z.1-zj U (i n z.1)∈sc R n X Kᶜ:=
     ye (yF cU tt hcov n z.1)
    have h2:sB R n X (i (n+1) w-zj U (i (n+1) w))∈sc R n X Kᶜ:=
     ys (ye (yF cU tt hcov (n+1) w))
    have h3:i n a∈sc R n X Kᶜ:=zp cU tt hcov ha
    have:=sA _ (sSb _ h2 h1) h3
    convert this using 1
    rw[hrw,mSb];abel
   change zY (zj U (i n z.1)) (zx U _) ∈
    w1 R n U (Subtype.val ⁻¹' Kᶜ)
   let wU:=zY (zj U (i (n+1) w)) (zx U _);let rem:=zY (zj U (i n z.1)) (zx U _)-sB R n U wU
   refine mem_rIm_iff.mpr ⟨wU,rem,?_,by simp[rem]⟩
   rw[msI];intro J hσ;rintro _ ⟨t,rfl⟩
   have hmap_rem:sM R n e rem=zj U (i n z.1)-sB R n X (zj U (i (n+1) w)):= by
    have hbn:=cA (λ g=>g wU) (x9 R n e);simp only[LinearMap.comp_apply] at hbn;rw[mSb,y1,<- hbn,y1]
   have kT:Function.Injective (λ d:SS n U=>e.comp d):=λ d₁ d₂ h=> by ext s;exact cA (λ f:SS n X=>f s) h
   have kO:e.comp J∈(sM R n e rem).support:= by rw[Finsupp.mem_support_iff];change Finsupp.mapDomain _ _ _ ≠ 0;rw[Finsupp.mapDomain_apply kT];exact fMp hσ
   rw[hmap_rem] at kO
   exact (msI.mp hsub_K) (e.comp J) kO ⟨t,rfl⟩)
 refine lO toFun invFun ?_ ?_
 ·
  apply lE;intro c
  refine inductionOn' c λ z=>?_
  change zD _=zD _;rw[sQe];change sM R n e (zY (zj U (i n z.1)) (zx U _))-z.1∈w1 R n X Kᶜ;rw[y1]
  have hsplit:zj U (i n z.1)-i n z.1∈sc R n X Kᶜ:= by
   have:=sN _ (ye (yF cU tt hcov n z.1))
   simpa [neg_sub] using this
  have hrho_diff:i n z.1-z.1∈w1 R n X Kᶜ:= by
   suffices h:z.1-i n z.1∈w1 R n X Kᶜ by
    have:=sN _ h;simpa [neg_sub] using this
   cases n with
   | zero=>
    change z.1-z.1∈w1 R 0 X Kᶜ;rw[sSf];exact sZ _
   | succ n=>
    refine mem_rIm_iff.mpr ⟨D (n+1) z.1,D n (sB R n X z.1),
     zy cU tt hcov z.2,(f2 R cU tt hcov n z.1).symm⟩
  have tw:=sA _ (sMr hsplit) hrho_diff;change (zj U (i n z.1)-i n z.1)+(i n z.1-z.1)∈w1 R n X Kᶜ at tw;simpa [sub_add_sub_cancel] using tw
 ·
  apply lE;intro c
  refine inductionOn' c λ z=>?_
  change zD _=zD _;rw[sQe];change zY (zj U (i n (sM R n e z.1))) (zx U _)-z.1 ∈
   w1 R n U (Subtype.val ⁻¹' Kᶜ)
  have hsmall:sM R n e z.1∈yn R cU n:=
   mIS true (v3 U z.1)
  have hrho_eq:i n (sM R n e z.1)=sM R n e z.1:=
   xs cU tt hcov hsmall
  have gJ:zj U (sM R n e z.1)=sM R n e z.1:= by
   have jO:sM R n e z.1∈sc R n X U:=v3 U z.1;rw[msI] at jO;rw[zj,fLA]
   conv_rhs=>rw[<- Finsupp.sum_single (sM R n e z.1),Finsupp.sum]
   apply fC rfl;intro J hσ
   dsimp only;rw[if_pos (jO J hσ)];simp[sG]
  have hpull_eq:zY (zj U (i n (sM R n e z.1)))
   (zx U _)=z.1:= by
   apply xJ
   rw[y1,hrho_eq,gJ]
  rw[hpull_eq,sSf];exact sZ _
lemma vG (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X) (α:RH R (n+1) X A) (hα:rC R n X A α=0) :
 ∃ a:SH R (n+1) X,f4 R (n+1) X A a=α:= by
 refine inductionOn' α (λ z hz=>?_) hα
 change zD _=0 at hz;rw[sQz] at hz;obtain ⟨u,hu⟩:=hz;let uX:SC R (n+1) X:=sM R (n+1) iM u;have huX_mem:uX∈sc R (n+1) X A:=v3 A u
 have kk:z.1-uX∈y2 R (n+1) X:= by
  change sB R n X (z.1-uX)=0;rw[mSb];have hbn:=cA (λ g=>g u)
   (x9 R n (iM:C(A,X)))
  simp only[LinearMap.comp_apply] at hbn;change sB R n A u=zY (sB R n X z.1) z.2 at hu;rw[hbn,hu,y1 (sB R n X z.1) z.2,sSf]
 refine ⟨wS (z.1-uX) kk,?_⟩
 change zD _=zD _;rw[sQe];change (z.1-uX)-z.1∈w1 R (n+1) X A
 have:(z.1-uX)-z.1=-uX:= by abel
 rw[this];exact sMr (sN _ huX_mem)
lemma vQ (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X) (α:SH R n A)
 (hα:zv R n iM α=0) :
 ∃ a:RH R (n+1) X A,rC R n X A a=α:= by
 refine inductionOn' α (λ z hz=>?_) hα
 change zD _=0 at hz;rw[sQz] at hz;obtain ⟨w,hw⟩:=hz
 have jU:w∈y6 R (n+1) X A:= by
  change sB R n X w∈sc R n X A;rw[show sB R n X w=sM R n iM z.1 from hw];exact v3 A z.1
 refine ⟨ub w jU,?_⟩
 change zD _=zD _;rw[sQe];change zY (sB R n X w) jU-z.1∈wT R n A
 have hpeq:zY (sB R n X w) jU=z.1:=
  xJ (by
   rw[y1 (sB R n X w) jU];exact hw)
 rw[hpeq,sSf];exact sZ _
lemma m0 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X) (a:SH R n A) :
 f4 R n X A (zv R n iM a)=0:= by
 refine inductionOn' a λ z=>?_
 change ub _ _=0;rw[l8];exact sMr (v3 A z.1)
lemma m1 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X) (a:RH R (n+1) X A) :
 zv R n iM (rC R n X A a)=0:= by
 refine inductionOn' a λ z=>?_
 change zD _=0;rw[sQz];exact ⟨z.1,(y1 (sB R n X z.1) z.2).symm⟩
def xe (R:Type*)[CR R] (n:ℕ)
 {X:Type*}[TS X] (U V:Set X)
 (hU:Ip U) (hV:Ip V) (hUV:U∪V=univ) :
 SH R (n+1) X →ₗ[R] SH R n ↥(U∩V):= by
 let cU:=zJ U V
 have tt:∀ b:Bool,Ip (cU b):=λ b=> by cases b <;> [exact hV;exact hU]
 have hcov:∀ x:X,∃ b:Bool,x∈cU b:=λ x=> by
  have:x∈U∪V:= by rw[hUV];trivial
  rcases this with hx|hx <;> [exact ⟨true,hx⟩;exact ⟨false,hx⟩]
 let a (k:ℕ):=zM R cU tt hcov k
 have tu:∀ z:↥(y2 R (n+1) X),
  sB R n X (zj U (a (n+1) z.1))∈sc R n X (U∩V):= by
  intro z;rw[<- wp];refine ⟨ys (zx U _),?_⟩
  have kd:sB R n X (a (n+1) z.1)=0:= by rw[yt,show sB R n X z.1=0 from z.2,mZ]
  have hsub:=ys (ye (yF cU tt hcov (n+1) z.1))
  have heq:sB R n X (zj U (a (n+1) z.1)) =
   -sB R n X (a (n+1) z.1-zj U (a (n+1) z.1)):= by
   rw[mSb,kd];abel
  rw[heq];exact sN _ hsub
 let toKer:↥(y2 R (n+1) X) →ₗ[R] ↥(y2 R n ↥(U∩V)):=
  { toFun:=λ z=>⟨zY (sB R n X (zj U (a (n+1) z.1))) (tu z),by
     cases n with
     | zero=>trivial
     | succ n=>
      change sB R n ↥(U∩V) (zY _ _)=0;apply xJ
      rw[mZ];have hbn:=cA (λ g=>g (zY (sB R (n+1) X (zj U (a (n+2) z.1))) (tu z)))
       (x9 R n (iM:C(↥(U∩V),X)))
      simp only[LinearMap.comp_apply] at hbn
      rw[<- hbn,y1 (sB R (n+1) X (zj U (a (n+2) z.1))) (tu z)];exact cA (λ f:SC R (n+2) X →ₗ[R] SC R n X=>f _) (wE R n X)⟩
    map_add':=λ z₁ z₂=>zN (xJ (by
     change sM R n _ (zY _ (tu (z₁+z₂))) =
      sM R n _ (zY _ (tu z₁)+zY _ (tu z₂))
     rw[y1 _ (tu (z₁+z₂)),mA1,
      y1 _ (tu z₁),y1 _ (tu z₂),
      show (z₁+z₂).1=z₁.1+z₂.1 from rfl,mA1,mA1,mA1]))
    map_smul':=λ r z=>zN (xJ (by
     change sM R n _ (zY _ (tu (r•z))) =
      sM R n _ (r•zY _ (tu z))
     rw[y1 _ (tu (r•z)),mS1,
      y1 _ (tu z),
      show (r•z).1=r•z.1 from rfl,mS1,mS1,mS1])) }
 exact Submodule.mapQ _ _ toKer (by
  intro z hz;obtain ⟨w,hw⟩:=hz;have hw':sB R (n+1) X w=z.1:=hw
  have hrw:a (n+1) z.1=sB R (n+1) X (a (n+2) w):= by rw[<- hw',<- yt]
  let wU:=zj U (a (n+2) w);let wV:=a (n+2) w-wU
  have jY:zj U (a (n+1) z.1)-sB R (n+1) X wU∈sc R (n+1) X (U∩V):= by
   rw[<- wp];refine ⟨sSb _ (zx U _) (ys (zx U _)),?_⟩
   have h1:a (n+1) z.1-zj U (a (n+1) z.1)∈sc R (n+1) X V:=
    ye (yF cU tt hcov (n+1) z.1)
   have h2:sB R (n+1) X wV∈sc R (n+1) X V:=
    ys (ye (yF cU tt hcov (n+2) w))
   have kH:sB R (n+1) X wV-(a (n+1) z.1-zj U (a (n+1) z.1))∈sc R (n+1) X V:=
    sSb _ h2 h1
   have heq:zj U (a (n+1) z.1)-sB R (n+1) X wU =
    sB R (n+1) X wV-(a (n+1) z.1-zj U (a (n+1) z.1)):= by
    dsimp only[wV,wU];rw[hrw,mSb];abel
   rw[heq];exact kH
  change zY (sB R n X (zj U (a (n+1) z.1))) (tu z)∈wT R n ↥(U∩V);refine ⟨zY _ jY,xJ ?_⟩
  have hbn:=cA (λ g=>g (zY (zj U (a (n+1) z.1)-sB R (n+1) X wU) jY))
   (x9 R n (iM:C(↥(U∩V),X)))
  simp only[LinearMap.comp_apply] at hbn;rw[<- hbn,y1 _ jY,y1 _ (tu z),mSb]
  have hw0:sB R n X (sB R (n+1) X wU)=0:=
   cA (λ f:SC R (n+2) X →ₗ[R] SC R n X=>f wU) (wE R n X)
  rw[hw0,sZ0])
def y4 (R:Type*)[CR R] (n:ℕ)
 {X:Type*}[TS X] (U V:Set X) :
 SH R n ↥(U∩V) →ₗ[R] SH R n ↥U × SH R n ↥V:=
 LinearMap.prod
  (zv R n ⟨λ x=>⟨x.1,x.2.1⟩,csv.subtype_mk _⟩)
  (-zv R n ⟨λ x=>⟨x.1,x.2.2⟩,csv.subtype_mk _⟩)
def xM (R:Type*)[CR R] (n:ℕ)
 {X:Type*}[TS X] (U V:Set X) :
 SH R n ↥U × SH R n ↥V →ₗ[R] SH R n X:=
 (zv R n iM).coprod
  (zv R n iM)
lemma xD (R:Type*)[CR R] (n:ℕ)
 {X:Type*}[TS X] (U V:Set X)
 (hU:Ip U) (hV:Ip V) (hUV:U∪V=univ)
 (α:SH R (n+1) X) (hα:xe R n U V hU hV hUV α=0) :
 ∃ p:SH R (n+1) ↥U × SH R (n+1) ↥V,xM R (n+1) U V p=α:= by
 let cU:=zJ U V
 have tt:∀ b:Bool,Ip (cU b):=λ b=> by cases b <;> [exact hV;exact hU]
 have hcov:∀ x:X,∃ b:Bool,x∈cU b:=λ x=> by
  have:x∈U∪V:= by rw[hUV];trivial
  rcases this with hx|hx <;> [exact ⟨true,hx⟩;exact ⟨false,hx⟩]
 refine inductionOn' α (λ z hz=>?_) hα
 change zD _=0 at hz;rw[sQz] at hz;obtain ⟨u,hu⟩:=hz;let uX:SC R (n+1) X:=sM R (n+1) iM u;have huU:uX∈sc R (n+1) X U:=ux iL u;have huV:uX∈sc R (n+1) X V:=ux iR u;let aX:=zj U (zM R cU tt hcov (n+1) z.1)-uX;let bX:=zM R cU tt hcov (n+1) z.1-zj U (zM R cU tt hcov (n+1) z.1)+uX;have haU:aX∈sc R (n+1) X U:=sSb _ (zx U _) huU
 have hbV:bX∈sc R (n+1) X V:=
  sA _ (ye (yF cU tt hcov (n+1) z.1)) huV
 have hdu:sB R n X uX=sB R n X (zj U (zM R cU tt hcov (n+1) z.1)):= by
  have hbn:=cA (λ g=>g u) (x9 R n (iM:C(↥(U∩V),X)));simp only[LinearMap.comp_apply] at hbn;have hu':sB R n ↥(U∩V) u=zY (sB R n X (zj U (zM R cU tt hcov (n+1) z.1)))
   (by
    rw[<- wp];refine ⟨ys (zx U _),?_⟩
    have kd:sB R n X (zM R cU tt hcov (n+1) z.1)=0:= by rw[yt,show sB R n X z.1=0 from z.2,mZ]
    have hsub:=ys (ye (yF cU tt hcov (n+1) z.1))
    have heq:sB R n X (zj U (zM R cU tt hcov (n+1) z.1)) =
     -sB R n X (zM R cU tt hcov (n+1) z.1-zj U (zM R cU tt hcov (n+1) z.1)):= by
     rw[mSb,kd];abel
    rw[heq];exact sN _ hsub):=hu
  rw[hbn,hu',y1]
 have ha_ker:zY aX haU∈y2 R (n+1) ↥U:= by
  change sB R n ↥U (zY aX haU)=0;apply xJ;rw[mZ]
  have hbn:=cA (λ g=>g (zY aX haU)) (x9 R n (iM:C(↥U,X)));simp only[LinearMap.comp_apply] at hbn;rw[<- hbn,y1 aX haU];change sB R n X (zj _ _-uX)=0;rw[mSb,hdu,sSf]
 have hb_ker:zY bX hbV∈y2 R (n+1) ↥V:= by
  change sB R n ↥V (zY bX hbV)=0;apply xJ;rw[mZ]
  have hbn:=cA (λ g=>g (zY bX hbV)) (x9 R n (iM:C(↥V,X)));simp only[LinearMap.comp_apply] at hbn;rw[<- hbn,y1 bX hbV]
  have kd:sB R n X (zM R cU tt hcov (n+1) z.1)=0:= by rw[yt,show sB R n X z.1=0 from z.2,mZ]
  dsimp only[bX];rw[mA1,mSb,kd,hdu];abel
 refine ⟨(wS (zY aX haU) ha_ker,wS (zY bX hbV) hb_ker),?_⟩
 change zD _=zD _;rw[sQe];change (sM R (n+1) _ (zY aX haU)+sM R (n+1) _ (zY bX hbV))-z.1∈wT R (n+1) X;rw[y1 aX haU,y1 bX hbV]
 have tw:aX+bX=zM R cU tt hcov (n+1) z.1:= by dsimp[aX,bX];abel
 rw[tw];refine ⟨-sD R cU tt hcov (n+1) z.1,?_⟩
 rw[map_neg];have jA:=f2 R cU tt hcov n z.1;rw[show sB R n X z.1=0 from z.2,mZ,aZ] at jA;rw[jA];abel
lemma xZ (R:Type*)[CR R] (n:ℕ)
 {X:Type*}[TS X] (U V:Set X)
 (hU:Ip U) (hV:Ip V) (hUV:U∪V=univ)
 (p:SH R n ↥U × SH R n ↥V) (hp:xM R n U V p=0) :
 ∃ α:SH R n ↥(U∩V),y4 R n U V α=p:= by
 rcases p with ⟨α,c⟩;refine inductionOn' α (λ a=>?_) hp
 refine inductionOn' c λ b hab=>?_
 change zD _=0 at hab;rw[sQz] at hab;obtain ⟨w,hw⟩:=hab;let cU:=zJ U V
 have tt:∀ t:Bool,Ip (cU t):=λ t=> by cases t <;> [exact hV;exact hU]
 have hcov:∀ x:X,∃ t:Bool,x∈cU t:=λ x=> by
  have:x∈U∪V:= by rw[hUV];trivial
  rcases this with hx|hx <;> [exact ⟨true,hx⟩;exact ⟨false,hx⟩]
 let aX:=sM R n iM a.1;let bX:=sM R n iM b.1;let wU:=zj U (zM R cU tt hcov (n+1) w);let wV:=zM R cU tt hcov (n+1) w-wU
 have hrw:sB R n X (zM R cU tt hcov (n+1) w)=aX+bX:= by
  have hsm:aX+bX∈yn R cU n:=
   sA _
    (mIS true (v3 U a.1))
    (mIS false (v3 V b.1))
  rw[yt,show sB R n X w=aX+bX from hw,xs cU tt hcov hsm]
 let cX:=aX-sB R n X wU
 have jT:cX=-(bX-sB R n X wV):= by dsimp only[cX,wV];rw[mSb,hrw];abel
 have tv:cX∈sc R n X (U∩V):= by
  rw[<- wp]
  refine ⟨sSb _
   (v3 U a.1)
   (ys (zx U _)),?_⟩
  rw[jT];exact sN _ (sSb _
   (v3 V b.1)
   (ys (ye (yF cU tt hcov (n+1) w))))
 have qH:zY cX tv∈y2 R n ↥(U∩V):= by
  cases n with
  | zero=>trivial
  | succ n=>
   change sB R n ↥(U∩V) (zY cX tv)=0;apply xJ;rw[mZ]
   have hbn:=cA (λ g=>g (zY cX tv))
    (x9 R n (iM:C(↥(U∩V),X)))
   simp only[LinearMap.comp_apply] at hbn;rw[<- hbn,y1 cX tv];dsimp only[cX];rw[mSb]
   have ha0:sB R n X aX=0:= by
    have hbna:=cA (λ g=>g a.1) (x9 R n (iM:C(↥U,X)));simp only[LinearMap.comp_apply] at hbna;rw[hbna,show sB R n ↥U a.1=0 from a.2,mZ]
   have hw0:sB R n X (sB R (n+1) X wU)=0:=
    cA (λ f:SC R (n+2) X →ₗ[R] SC R n X=>f wU) (wE R n X)
   rw[ha0,hw0,sSf]
 refine ⟨wS (zY cX tv) qH,?_⟩
 apply Prod.ext
 · change zD _=zD _
   rw[sQe];refine ⟨-zY wU (zx U _),xJ ?_⟩
   have hbn:=cA (λ g=>g (-zY wU (zx U _)))
    (x9 R n (iM:C(↥U,X)))
   simp only[LinearMap.comp_apply] at hbn;rw[<- hbn,map_neg,y1 wU (zx U _),mSb];have hcomp:sM R n (iM:C(↥U,X))
    (sM R n ⟨λ x:↥(U∩V)=>⟨x.1,x.2.1⟩,csv.subtype_mk _⟩
     (zY cX tv))=cX:= by
    rw[<- lC,<- yR];exact y1 cX tv
   change sB R n X (-wU)=sM R n _ (sM R n _ (zY cX tv)-a.1);rw[mSb,hcomp];dsimp only[cX,aX];rw[map_neg];abel
 · change -(zD _:SH R n ↥V)=zD b
   rw[show -(zD _:SH R n ↥V)=zD (-_) from rfl,
    sQe]
   refine ⟨-zY wV (ye (yF cU tt hcov (n+1) w)),
    xJ ?_⟩
   have hbn:=cA (λ g=>g (-zY wV (ye (yF cU tt hcov (n+1) w))))
    (x9 R n (iM:C(↥V,X)))
   simp only[LinearMap.comp_apply] at hbn;rw[<- hbn,map_neg,y1 wV _,mSb,map_neg];have hcomp:sM R n (iM:C(↥V,X))
    (sM R n ⟨λ x:↥(U∩V)=>⟨x.1,x.2.2⟩,csv.subtype_mk _⟩
     (zY cX tv))=cX:= by
    rw[<- lC,<- yR];exact y1 cX tv
   let iV_X:C(↥V,X):=iM;let iUV_V:C(↥(U∩V),↥V):=⟨λ x=>⟨x.1,x.2.2⟩,csv.subtype_mk _⟩;let cV:SC R n ↥V:=sM R n iUV_V (zY cX tv)
   have qK:cV∈y2 R n ↥V:= by
    cases n with
    | zero=>trivial
    | succ n=>
     change sB R n ↥V cV=0;have hb':=cA (λ g=>g (zY cX tv)) (x9 R n iUV_V);simp only[LinearMap.comp_apply] at hb';rw[hb',show sB R n ↥(U∩V) (zY cX tv)=0 from qH,mZ]
   have jW:(-(⟨cV,qK⟩:↥(y2 R n ↥V))-b).1=-cV-b.1:=rfl
   have hneg_rhs:sM R n iV_X (-(⟨cV,qK⟩:↥(y2 R n ↥V))-b).1=-(sB R n X wV):= by rw[jW,mSb,map_neg,hcomp,jT];dsimp only[bX];abel
   exact hneg_rhs.symm
lemma u3 (R:Type*)[CR R] (n:ℕ)
 {X:Type*}[TS X] (U V:Set X)
 (hU:Ip U) (hV:Ip V) (hUV:U∪V=univ)
 (α:SH R n ↥(U∩V)) (hα:y4 R n U V α=0) :
 ∃ a:SH R (n+1) X,xe R n U V hU hV hUV a=α:= by
 refine inductionOn' α (λ c hc=>?_) hα
 have h1:zD _=(0:SH R n ↥U):=cA Prod.fst hc;have h2:-(zD _:SH R n ↥V)=0:=cA Prod.snd hc;rw[sQz] at h1;rw[neg_eq_zero,sQz] at h2;obtain ⟨u,hu⟩:=h1;obtain ⟨v,hv⟩:=h2;let cX:=sM R n iM c.1;let uX:=sM R (n+1) iM u;let vX:=sM R (n+1) iM v
 have hdu:sB R n X uX=cX:= by
  have hbn:=cA (λ g=>g u) (x9 R n (iM:C(↥U,X)));simp only[LinearMap.comp_apply] at hbn;rw[hbn,hu];change sM R n (iM:C(↥U,X))
   (sM R n ⟨λ x:↥(U∩V)=>⟨x.1,x.2.1⟩,csv.subtype_mk _⟩ c.1)=cX
  rw[<- lC,<- yR];rfl
 have hdv:sB R n X vX=cX:= by
  have hbn:=cA (λ g=>g v) (x9 R n (iM:C(↥V,X)));simp only[LinearMap.comp_apply] at hbn;rw[hbn,hv];change sM R n (iM:C(↥V,X))
   (sM R n ⟨λ x:↥(U∩V)=>⟨x.1,x.2.2⟩,csv.subtype_mk _⟩ c.1)=cX
  rw[<- lC,<- yR];rfl
 have kk:uX-vX∈y2 R (n+1) X:= by change sB R n X (uX-vX)=0;rw[mSb,hdu,hdv,sSf]
 let cU:=zJ U V
 have tt:∀ t:Bool,Ip (cU t):=λ t=> by cases t <;> [exact hV;exact hU]
 have hcov:∀ x:X,∃ t:Bool,x∈cU t:=λ x=> by
  have:x∈U∪V:= by rw[hUV];trivial
  rcases this with hx|hx <;> [exact ⟨true,hx⟩;exact ⟨false,hx⟩]
 have hsm:uX-vX∈yn R cU (n+1):=
  sSb _
   (mIS true (v3 U u))
   (mIS false (v3 V v))
 have qm:zM R cU tt hcov (n+1) (uX-vX)=uX-vX:=
  xs cU tt hcov hsm
 refine ⟨wS (uX-vX) kk,?_⟩
 change zD _=zD _;rw[sQe]
 have gz:zj U uX=uX:= by
  have jO:uX∈sc R (n+1) X U:=v3 U u;rw[msI] at jO;rw[zj,fLA]
  conv_rhs=>rw[<- Finsupp.sum_single uX,Finsupp.sum]
  apply fC rfl;intro J hσ
  dsimp only;rw[if_pos (jO J hσ)];simp[sG]
 have jY:zj U (uX-vX)-uX∈sc R (n+1) X (U∩V):= by
  rw[<- wp]
  have gJ:zj U (uX-vX)-uX=-zj U vX:= by rw[mSb,gz];abel
  rw[gJ];refine ⟨sN _ (zx U _),?_⟩
  have hvV:vX∈sc R (n+1) X V:=v3 V v
  have hsfv:zj U vX∈sc R (n+1) X V:= by
   rw[msI];intro J hσ;rw[zj,fLA] at hσ;obtain ⟨b,hτ,hσb⟩:=Finset.mem_biUnion.mp (Finsupp.support_sum hσ);have hτV:=(msI.mp hvV) b hτ;have hne:=fMp hσb;rw[fSm] at hne
   by_cases hU':range b⊆U
   · rw[if_pos hU'] at hne
     unfold sG at hne;rw[fSA] at hne
     split_ifs at hne with heq
     · rwa [<- heq]
     · simp at hne
   · rw[if_neg hU'] at hne;simp at hne
  exact sN _ hsfv
 refine ⟨zY _ jY,xJ ?_⟩
 have hbn:=cA (λ g=>g (zY (zj U (uX-vX)-uX) jY))
  (x9 R n (iM:C(↥(U∩V),X)))
 simp only[LinearMap.comp_apply] at hbn
 have kM:sB R n X (zj U (zM R cU tt hcov (n+1) (uX-vX)))∈sc R n X (U∩V):= by
  rw[<- wp];refine ⟨ys (zx U _),?_⟩
  have kd:sB R n X (zM R cU tt hcov (n+1) (uX-vX))=0:= by rw[yt,show sB R n X (uX-vX)=0 from kk,mZ]
  have hsub:=ys (ye (yF cU tt hcov (n+1) (uX-vX)))
  have heq:sB R n X (zj U (zM R cU tt hcov (n+1) (uX-vX))) =
   -sB R n X (zM R cU tt hcov (n+1) (uX-vX)-zj U (zM R cU tt hcov (n+1) (uX-vX))):= by
   have:=cA (sB R n X) (show zj U (zM R cU tt hcov (n+1) (uX-vX)) =
    zM R cU tt hcov (n+1) (uX-vX)-(zM R cU tt hcov (n+1) (uX-vX) -
     zj U (zM R cU tt hcov (n+1) (uX-vX))) by abel)
   rw[this,mSb,kd,zero_sub]
  rw[heq];exact sN _ hsub
 rw[<- hbn,y1 _ jY]
 change sB R n X (zj U (uX-vX)-uX) =
  sM R n iM
   (zY (sB R n X (zj U (zM R cU tt hcov (n+1) (uX-vX)))) kM-c.1)
 rw[mSb (sM R n _),y1 _ kM,qm,mSb,hdu]
def yQ (R:Type*)[CR R] (n:ℕ)
 {X Y:Type*}[TS X][TS Y] (f:C(X,Y)) :
 (SS n Y->R) →ₗ[R] (SS n X->R) where
 toFun φ J:=φ (f.comp J)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
lemma vH (R:Type*)[CR R] (n:ℕ)
 {X Y:Type*}[TS X][TS Y] (f:C(X,Y)) :
 (z5 R n X).comp (yQ R n f)=(yQ R (n+1) f).comp (z5 R n Y):= by
 ext φ J;rfl
def z4 (R:Type*)[CR R] (n:ℕ)
 {X:Type*}[TS X] (φ:SS n X->R) (c:SC R n X):R:=
 Finsupp.sum c λ J a=>a*φ J
@[simp] lemma evalChain_zero_right {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 (φ:SS n X->R):z4 R n φ 0=0:= by simp[z4]
lemma wW {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 (φ:SS n X->R) (c₁ c₂:SC R n X) :
 z4 R n φ (c₁+c₂)=z4 R n φ c₁+z4 R n φ c₂:=
 Finsupp.sum_add_index' (λ _=>zM1 _) (λ _ _ _=>add_mul _ _ _)
lemma zc {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 (φ₁ φ₂:SS n X->R) (c:SC R n X) :
 z4 R n (φ₁+φ₂) c=z4 R n φ₁ c+z4 R n φ₂ c:= by
 simp only[z4,Finsupp.sum,Pi.add_apply,mul_add,Finset.sum_add_distrib]
lemma wt {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 (φ:SS n X->R) (r:R) (c:SC R n X) :
 z4 R n φ (r•c)=r*z4 R n φ c:= by
 rw[z4,z4,Finsupp.sum_smul_index' (λ _=>zM1 _),Finsupp.mul_sum];congr 1;ext J;simp[mul_assoc]
lemma zZ {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 (r:R) (φ:SS n X->R) (c:SC R n X) :
 z4 R n (r•φ) c=r*z4 R n φ c:= by
 simp only[z4,Finsupp.sum,Pi.smul_apply,smul_eq_mul,Finset.mul_sum];congr 1;ext J;ring
@[simp]
lemma q_36 {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 (c:SC R n X):z4 R n 0 c=0:= by
 simp[z4]
lemma xS {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 (φ:SS n X->R) (J:SS n X) :
 z4 R n φ (sG J)=φ J:= by
 simp[z4,sG]
lemma vR {R:Type*}[CR R]{n:ℕ}
 {X Y:Type*}[TS X][TS Y]
 (f:C(X,Y)) (φ:SS n Y->R) (c:SC R n X) :
 z4 R n φ (sM R n f c)=z4 R n (yQ R n f φ) c:= by
 induction c using fIL with
 | zero=>simp
 | add a b ha hb=>rw[mA1,wW,wW,ha,hb]
 | single J r=>
  rw[show Finsupp.single J r=r•sG J by simp[sG],
   mS1,wt,wt,sMg,xS,xS]
  rfl
lemma v0 {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 (φ:SS n X->R) (c:SC R (n+1) X) :
 z4 R (n+1) (z5 R n X φ) c=z4 R n φ (sB R n X c):= by
 induction c using fIL with
 | zero=>simp
 | add a b ha hb=>rw[mA1,wW,wW,ha,hb]
 | single J r=>
  rw[show Finsupp.single J r=r•sG J by simp[sG],
   mS1,wt,wt,xS,sBg]
  congr 1;change ∑ i:Fin (n+2),(-1:R) ^ i.1*φ (z8 i J)=_
  have tw:∀ (s:Finset (Fin (n+2))) (g:Fin (n+2)->SC R n X),
   z4 R n φ (∑ i∈s,g i)=∑ i∈s,z4 R n φ (g i):= by
   intro s g;induction s using Finset.induction_on with
   | empty=>simp
   | insert a s ha ih=>rw[Finset.sum_insert ha,Finset.sum_insert ha,wW,ih]
  rw[tw];apply fC rfl;intro i _
  rw[wt,xS]
lemma uG {R:Type*}[CR R]{n:ℕ}
 {X:Type*}[TS X]{A:Set X}
 {φ:SS n X->R} (hφ:φ∈z6 R n X A)
 {c:SC R n X} (hc:c∈sc R n X A) :
 z4 R n φ c=0:= by
 rw[z4,Finsupp.sum];apply Finset.sum_eq_zero;intro J hσ
 rw[hφ J ((msI.mp hc) J hσ),mZ0]
def c8 (R:Type*)[CR R] (n:ℕ)
 {X Y:Type*}[TS X][TS Y]
 {A:Set X}{B:Set Y} (f:C(X,Y)) (hf:∀ x∈A,f x∈B) :
 RC R n Y B →ₗ[R] RC R n X A:=
 Submodule.mapQ _ _
  { toFun:=λ φ=>⟨yQ R n f φ.1,
     ⟨λ J hσ=>φ.property.1 (f.comp J) (λ y ⟨t,ht⟩=>ht ▸ hf (J t) (hσ ⟨t,rfl⟩)),
      by
       change z5 R n X (yQ R n f φ.1)=0
       have:=cA (λ g=>g φ.1) (vH R n f)
       simp only[LinearMap.comp_apply] at this
       rw[this,show z5 R n Y φ.1=0 from φ.property.2,mZ]⟩⟩
    map_add':=λ _ _=>rfl
    map_smul':=λ _ _=>rfl }
  (by
   intro φ hφ
   cases n with
   | zero=>
    change yQ R 0 f φ.1=0;rw[show φ.1=0 from hφ,mZ]
   | succ n=>
    obtain ⟨a,hψ,heq⟩:=hφ
    refine ⟨yQ R n f a,
     λ J hσ=>hψ (f.comp J) (λ y ⟨t,ht⟩=>ht ▸ hf (J t) (hσ ⟨t,rfl⟩)),?_⟩
    have:=cA (λ g=>g a) (vH R n f)
    simp only[LinearMap.comp_apply] at this
    rw[this,show z5 R n Y a=φ.1 from heq];rfl)
lemma h6 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X] (A:Set X) :
 c8 R n (A:=A) (B:=A) (zR X) (λ _ h=>h)=LinearMap.id:= by
 apply lE;intro c
 refine inductionOn' c λ φ=>rfl
lemma h7 (R:Type*)[CR R] (n:ℕ)
 {X Y Z:Type*}[TS X][TS Y][TS Z]
 {A:Set X}{B:Set Y}{C:Set Z}
 (f:C(X,Y)) (hf:∀ x∈A,f x∈B)
 (g:C(Y,Z)) (hg:∀ y∈B,g y∈C) :
 c8 R n (g.comp f) (λ x hx=>hg (f x) (hf x hx)) =
  (c8 R n f hf).comp (c8 R n g hg):= by
 apply lE;intro c
 refine inductionOn' c λ φ=>rfl
lemma um (R:Type*)[CR R] (n:ℕ)
 {X Y:Type*}[TS X][TS Y]
 {A:Set X}{B:Set Y}
 (f g:C(X,Y)) (hf:∀ x∈A,f x∈B) (hg:∀ x∈A,g x∈B)
 (H:C(uI × X,Y))
 (hH0:∀ x,H (0,x)=f x) (hH1:∀ x,H (1,x)=g x)
 (hAB:∀ (t:uI) x,x∈A->H (t,x)∈B) :
 c8 R n f hf=c8 R n g hg:= by
 have hP_rel:∀ (k:ℕ) (φ:SS (k+1) Y->R),φ∈z6 R (k+1) Y B ->
  (λ J=>z4 R (k+1) φ (c3 R H k (sG J)))∈z6 R k X A:= by
  intro k φ hφ J hσ;apply uG hφ
  rw[f3];apply sSm2;intro j _
  apply sSm
  apply xi
  rintro _ ⟨t,rfl⟩
  exact hAB _ _ (hσ ⟨_,rfl⟩)
 apply lE;intro c
 refine inductionOn' c λ φ=>?_
 change zD _=zD _;rw[sQe];change yQ R n f φ.1-yQ R n g φ.1∈xF R n X A
 suffices h:yQ R n g φ.1-yQ R n f φ.1∈xF R n X A by
  have:=sN _ h;simpa [neg_sub] using this
 cases n with
 | zero=>
  ext J;have hpr:=cA (λ p=>p (sG J)) (vu R H f g hH0 hH1);simp only[LinearMap.comp_apply,LinearMap.sub_apply,sMg] at hpr;have hev:=v0 φ.1 (c3 R H 0 (sG J));rw[show z5 R 0 Y φ.1=0 from φ.property.2,q_36] at hev;rw[hpr] at hev;change φ.1 (g.comp J) - φ.1 (f.comp J)=0
  have hsub:sG (R:=R) (g.comp J)-sG (R:=R) (f.comp J) =
   sG (R:=R) (g.comp J)+(-1:R)•sG (R:=R) (f.comp J):= by
   simp[sub_eq_add_neg]
  rw[hsub,wW,wt,xS,xS] at hev;simpa [sEN] using hev.symm
 | succ n=>
  refine ⟨λ J=>z4 R (n+1) φ.1 (c3 R H n (sG J)),hP_rel n φ.1 φ.property.1,?_⟩
  ext J;have hpr:=cA (λ p=>p (sG J)) (vt R H f g hH0 hH1 n);simp only[LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,sMg] at hpr
  have kJ:z4 R (n+2) (z5 R (n+1) Y φ.1) (c3 R H (n+1) (sG J))=0:= by rw[show z5 R (n+1) Y φ.1=0 from φ.property.2,q_36]
  rw[v0] at kJ
  have kS:z4 R (n+1) φ.1 (c3 R H n (sB R n X (sG J))) =
   (z5 R n X (λ b=>z4 R (n+1) φ.1 (c3 R H n (sG b)))) J:= by
   rw[sBg]
   have tw:∀ (s:Finset (Fin (n+2))) (t:Fin (n+2)->SC R (n+1) Y),
    z4 R (n+1) φ.1 (∑ i∈s,t i)=∑ i∈s,z4 R (n+1) φ.1 (t i):= by
    intro s t;induction s using Finset.induction_on with
    | empty=>simp
    | insert a s ha ih=>rw[Finset.sum_insert ha,Finset.sum_insert ha,wW,ih]
   rw[mSm,tw];change _=∑ i:Fin (n+2),(-1:R) ^ i.1*z4 R (n+1) φ.1 (c3 R H n (sG (z8 i J)));apply fC rfl;intro i _
   rw[mS1,wt]
  have gH:=cA (z4 R (n+1) φ.1) hpr;rw[wW,kJ,zA,kS] at gH
  have hsub:sG (R:=R) (g.comp J)-sG (R:=R) (f.comp J) =
   sG (R:=R) (g.comp J)+(-1:R)•sG (R:=R) (f.comp J):= by
   simp[sub_eq_add_neg]
  rw[hsub,wW,wt,xS,xS] at gH
  change (z5 R n X (λ b=>z4 R (n+1) φ.1 (c3 R H n (sG b)))) J =
   φ.1 (g.comp J) - φ.1 (f.comp J)
  rw[gH];ring
lemma h8 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X] :
 zv R n (zR X)=LinearMap.id:= by
 apply lE;intro c
 refine inductionOn' c λ z=>?_
 change zD _=zD _;congr 1;apply zN;change sM R n (zR X) z.1=z.1;rw[sMi];rfl
lemma u5 (R:Type*)[CR R] (n:ℕ)
 {X Y Z:Type*}[TS X][TS Y][TS Z]
 (f:C(X,Y)) (g:C(Y,Z)) :
 zv R n (g.comp f)=(zv R n g).comp (zv R n f):= by
 apply lE;intro c
 refine inductionOn' c λ z=>?_
 change zD _=zD _;congr 1;apply zN;change sM R n (g.comp f) z.1=sM R n g (sM R n f z.1);rw[yR];rfl
def zW (R:Type*)[CR R] (n:ℕ)
 {X Y:Type*}[TS X][TS Y]
 (f:C(X,Y)) (g:C(Y,X))
 (Hfg:C(uI × X,X)) (gO:∀ x,Hfg (0,x)=g (f x)) (gN:∀ x,Hfg (1,x)=x)
 (Hgf:C(uI × Y,Y)) (gr:∀ y,Hgf (0,y)=f (g y)) (gq:∀ y,Hgf (1,y)=y) :
 SH R n X ≃ₗ[R] SH R n Y:=
 lO (zv R n f) (zv R n g)
  (by
   rw[<- u5,uw (R:=R) (g:=zR Y) n Hgf gr gq,
    h8])
  (by
   rw[<- u5,uw (R:=R) (g:=zR X) n Hfg gO gN,
    h8])
def zh (R:Type*)[CR R] (n:ℕ)
 {X Y:Type*}[TS X][TS Y]
 {A:Set X}{B:Set Y}
 (f:C(X,Y)) (hf:∀ x∈A,f x∈B)
 (g:C(Y,X)) (hg:∀ y∈B,g y∈A)
 (Hfg:C(uI × X,X)) (gO:∀ x,Hfg (0,x)=g (f x)) (gN:∀ x,Hfg (1,x)=x)
 (hfgA:∀ t x,x∈A->Hfg (t,x)∈A)
 (Hgf:C(uI × Y,Y)) (gr:∀ y,Hgf (0,y)=f (g y)) (gq:∀ y,Hgf (1,y)=y)
 (hgfB:∀ t y,y∈B->Hgf (t,y)∈B) :
 RC R n Y B ≃ₗ[R] RC R n X A:=
 lO (c8 R n f hf) (c8 R n g hg)
  (by
   rw[<- h7,
    um R n (g.comp f) (zR X) _ (λ _ h=>h) Hfg gO gN hfgA,
    h6])
  (by
   rw[<- h7,
    um R n (f.comp g) (zR Y) _ (λ _ h=>h) Hgf gr gq hgfB,
    h6])
lemma e3 (R:Type*)[CR R] (k:ℕ) :
 ∑ i:Fin (k+2),(-1:R) ^ i.1=if Even k then 0 else 1:= by
 induction k with
 | zero=>simp
 | succ k ih=>
  rw[fSS];simp only[Fin.val_zero,pow_zero,Fin.val_succ,pow_succ,mul_neg,mul_one,
   Finset.sum_neg_distrib,ih]
  by_cases hk:Even k
  · have hne:¬ Even (k+1):= by simpa [Nat.even_add_one] using hk
    simp[hk,hne]
  · have he:Even (k+1):= by simpa [Nat.even_add_one] using hk
    simp[hk,he]
lemma tJ (R:Type*)[CR R] (n:ℕ) :
 Sb (SH R (n+1) PUnit):= by
 let c (k:ℕ):SS k PUnit:=cCt (z7 k) PUnit.unit
 have tz:∀ {k:ℕ} (J:SS k PUnit),J=c k:=λ J=> by ext t
 have kc:∀ {k:ℕ} (x:SC R k PUnit),x=(x (c k))•sG (c k):=λ {k} x=> by ext J;rw[tz J];simp[sG]
 have gm:∀ (k:ℕ),sB R k PUnit (sG (c (k+1))) =
  (if Even k then (0:R) else 1)•sG (c k):= by
  intro k;rw[sBg];simp_rw[show ∀ i:Fin (k+2),z8 i (c (k+1))=c k from λ i=>tz _];rw[<- fSm2,e3]
 refine ⟨λ a b=>?_⟩
 refine inductionOn' a λ za=>?_
 refine inductionOn' b λ zb=>?_
 change zD _=zD _;rw[sQe]
 suffices h0:∀ z:↥(y2 R (n+1) PUnit),z.1∈wT R (n+1) PUnit by exact sSb _ (h0 za) (h0 zb)
 intro z
 by_cases hn:Even n
 · have hno:¬ Even (n+1):= by simpa [Nat.even_add_one] using hn
   refine ⟨(z.1 (c (n+1)))•sG (c (n+2)),?_⟩
   rw[mS1,gm (n+1),if_neg hno,oS,<- kc z.1]
 · have hz:sB R n PUnit z.1=0:=z.2
   rw[kc z.1,mS1,gm n,if_neg hn,oS] at hz
   have hc0:z.1 (c (n+1))=0:= by
    have:=cA (λ x:SC R n PUnit=>x (c n)) hz
    simp[sG] at this;exact this
   rw[kc z.1,hc0,zS];exact sZ _
lemma tK (R:Type*)[CR R] (n:ℕ) :
 Sb (RC R (n+1) PUnit ∅):= by
 let c (k:ℕ):SS k PUnit:=cCt (z7 k) PUnit.unit
 have tz:∀ {k:ℕ} (J:SS k PUnit),J=c k:=λ J=> by ext t
 have kJ:∀ (k:ℕ) (φ:SS k PUnit->R) (J:SS (k+1) PUnit),
  z5 R k PUnit φ J=(if Even k then (0:R) else 1)*φ (c k):= by
  intro k φ J;change ∑ i:Fin (k+2),(-1:R) ^ i.1*φ (z8 i J)=_;simp_rw[show ∀ i:Fin (k+2),z8 i J=c k from λ i=>tz _];rw[<- Finset.sum_mul,e3]
 refine ⟨λ a b=>?_⟩
 refine inductionOn' a λ φa=>?_
 refine inductionOn' b λ φb=>?_
 change zD _=zD _;rw[sQe]
 suffices h0:∀ φ:↥(yB R (n+1) PUnit ∅),φ.1∈xF R (n+1) PUnit ∅ by exact sSb _ (h0 φa) (h0 φb)
 intro φ
 by_cases hn:Even n
 · have hno:¬ Even (n+1):= by simpa [Nat.even_add_one] using hn
   have qQ:=cSA (show z5 R (n+1) PUnit φ.1=0 from φ.property.2) (c (n+2));rw[kJ (n+1),if_neg hno,sOM] at qQ
   have hz:φ.1=0:= by ext J;rw[tz J,qQ];rfl
   rw[hz];exact sZ _
 · refine ⟨λ _=>φ.1 (c (n+1)),λ _ h=>False.elim (h ⟨sV 0,rfl⟩),?_⟩
   ext J;rw[kJ n,if_neg hn,sOM,tz J]
lemma zG (R:Type*)[CR R]{X:Type*}[TS X]
 (x₀:X) (H:C(uI × X,X))
 (hH0:∀ x,H (0,x)=x₀) (hH1:∀ x,H (1,x)=x) (n:ℕ) :
 Sb (SH R (n+1) X):=
 let e:=zW R (n+1)
  (cCt X (PUnit.unit:PUnit.{1})) (cCt PUnit.{1} x₀)
  H hH0 hH1
  (cCt (uI × PUnit.{1}) PUnit.unit) (λ _=>rfl) (λ _=>rfl)
 letI:=tJ (R:=R) n
 e.injective.subsingleton
lemma uH (R:Type*)[CR R]{X:Type*}[TS X]
 (x₀:X) (H:C(uI × X,X))
 (hH0:∀ x,H (0,x)=x₀) (hH1:∀ x,H (1,x)=x) (n:ℕ) :
 Sb (RC R (n+1) X ∅):=
 let e:=zh R (n+1) (A:=(∅:Set PUnit.{1})) (B:=(∅:Set X))
  (cCt PUnit.{1} x₀) (λ _ h=>h.elim)
  (cCt X PUnit.unit) (λ _ h=>h.elim)
  (cCt (uI × PUnit.{1}) PUnit.unit) (λ _=>rfl) (λ _=>rfl) (λ _ _ h=>h.elim)
  H hH0 hH1 (λ _ _ h=>h.elim)
 letI:=tK (R:=R) n
 e.injective.subsingleton
abbrev zX (n:ℕ):=↥(Metric.sphere (0:eS1 ℝ (Fin (n+1))) 1)
lemma c6 {n:ℕ} (x:zX n):‖x.1‖=1:= by simpa only [Metric.mem_sphere,dist_zero_right] using x.2
lemma wb {n:ℕ} (v:eS1 ℝ (Fin (n+2))) :
 ‖v‖ ^ 2=(v 0) ^ 2+‖(WithLp.toLp 2 (λ i:Fin (n+1)=>v i.succ) :
  eS1 ℝ (Fin (n+1)))‖ ^ 2:= by
 rw[EuclideanSpace.norm_sq_eq,fSS,EuclideanSpace.norm_sq_eq];simp only[Real.norm_eq_abs,sq_abs]
def zK (n:ℕ):Set (zX (n+1)):={x|-(1:ℝ) / 2 < x.1 0}
def zL (n:ℕ):Set (zX (n+1)):={x|x.1 0 < (1:ℝ) / 2}
lemma b8 (n:ℕ):Ip (zK n):=
 isOpen_lt cCs ((PiLp.continuous_apply 2 _ 0).comp csv)
lemma b9 (n:ℕ):Ip (zL n):=
 isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp csv) cCs
lemma xO (n:ℕ):zK n∪zL n=univ:= by
 ext x;simp only[Set.mem_union,zK,zL,Set.mem_ofPred_eq,mem_univ,iff_true]
 by_cases h:x.1 0 < 1 / 2 <;> [exact Or.inr h;exact Or.inl (by linarith)]
lemma ve (n:ℕ) (s:ℝ) (hs:s=1\/s=-1)
 (U:Set (zX (n+1))) (hU:∀ x,x∈U<->-(1:ℝ) / 2 < s*x.1 0) :
 ∃ (p:↥U) (H:C(uI × ↥U,↥U)),
  (∀ x,H (0,x)=p)/\(∀ x,H (1,x)=x):= by
 let pVec:eS1 ℝ (Fin (n+2)):=PiLp.single 2 (0:Fin (n+2)) s
 have hp_norm:‖pVec‖=1:= by simp only[pVec,PiLp.norm_single,Real.norm_eq_abs];rcases hs with rfl|rfl <;> norm_num
 have hp_mem:(⟨pVec,by rw[Metric.mem_sphere,dist_zero_right];exact hp_norm⟩:zX (n+1))∈U:=
  (hU _).mpr (by simp only[pVec,PiLp.single_apply,↓reduceIte];rcases hs with rfl|rfl <;> norm_num)
 let p:↥U:=⟨⟨pVec,by rw[Metric.mem_sphere,dist_zero_right];exact hp_norm⟩,hp_mem⟩
 have jP:∀ (t:uI) (x:↥U),
  let v:=(1-(t:ℝ))•pVec+(t:ℝ)•x.1.1
  0 < ‖v‖/\-(1:ℝ) / 2 < s*(‖v‖⁻¹•v) 0:= by
  intro t x
  set v:eS1 ℝ (Fin (n+2)):=(1-(t:ℝ))•pVec+(t:ℝ)•x.1.1
  have ht0:0<=(t:ℝ):=t.2.1;have ht1:(t:ℝ)<=1:=t.2.2;have hx0:-(1:ℝ) / 2 < s*x.1.1 0:=(hU x.1).mp x.2
  have hsp:s*pVec 0=1:= by simp only[pVec,PiLp.single_apply,↓reduceIte];rcases hs with rfl|rfl <;> norm_num
  have qk:s*v 0=(1-(t:ℝ))*(s*pVec 0)+(t:ℝ)*(s*x.1.1 0):= by simp[v];ring
  rw[hsp,sMO] at qk
  have hv_ne:v ≠ 0:= by
   intro hv0
   have ht_pos:(t:ℝ) ≠ 0:= by
    intro h;dsimp only[v] at hv0;rw[h,sZ0,oS,zS,aZ] at hv0;rw[hv0,norm_zero] at hp_norm;norm_num at hp_norm
   have h1:x.1.1=(-(1-(t:ℝ)) / (t:ℝ))•pVec:= by
    have qt:(t:ℝ)•x.1.1=-((1-(t:ℝ))•pVec):=eq_neg_of_add_eq_zero_right hv0;ext i;have hi:=cA (λ w:eS1 ℝ (Fin (n+2))=>w i) qt;change (t:ℝ)*x.1.1 i=-((1-(t:ℝ))*pVec i) at hi;change x.1.1 i=(-(1-(t:ℝ)) / (t:ℝ))*pVec i
    field_simp[ht_pos];linarith
   have hxn:‖x.1.1‖=1:=c6 x.1
   have gg:abs (-(1-(t:ℝ)) / (t:ℝ))=1:= by rw[h1,sNS,rNA,hp_norm,sMO] at hxn;exact hxn
   have hneg:-(1-(t:ℝ)) / (t:ℝ)<=0:=
    div_nonpos_of_nonpos_of_nonneg (by linarith) ht0
   have kl:-(1-(t:ℝ)) / (t:ℝ)=-1:= by rw[abs_of_nonpos hneg] at gg;linarith
   rw[kl] at h1
   have:s*x.1.1 0=-1:= by simp[h1,pVec];rcases hs with rfl|rfl <;> norm_num
   linarith
  have km:0 < ‖v‖:=norm_pos_iff.mpr hv_ne
  have hv_le:‖v‖<=1:= by
   calc ‖v‖<=‖(1-(t:ℝ))•pVec‖+‖(t:ℝ)•x.1.1‖:=norm_add_le _ _
    _= (1-(t:ℝ))*1+(t:ℝ)*1:= by
     rw[sNS,sNS,rNA,rNA,
      abs_of_nonneg (by linarith),abs_of_nonneg ht0,hp_norm,c6 x.1]
    _= 1:= by ring
  refine ⟨km,?_⟩
  change -(1:ℝ) / 2 < s*(‖v‖⁻¹*v 0)
  rw[show s*(‖v‖⁻¹*v 0)=(s*v 0) / ‖v‖ by ring];rw[lt_div_iff₀ km]
  have hsv_gt:-(1:ℝ) / 2 < s*v 0:= by
   by_cases ht1':(t:ℝ)=1
   · rw[qk,ht1'];linarith
   · have:0 < 1-(t:ℝ):= by linarith [lt_of_le_of_ne ht1 ht1']
     have:-(1:ℝ) / 2*(t:ℝ)<=(t:ℝ)*(s*x.1.1 0):= by nlinarith
     linarith
  by_cases hsign:0<=s*v 0
  · linarith
  · push Not at hsign
    have hx0_neg:s*x.1.1 0 < 0:= by by_contra h;push Not at h;nlinarith
    have hsq_x:(x.1.1 0) ^ 2 < 1 / 4:= by
     have hss:s ^ 2=1:= by rcases hs with rfl|rfl <;> norm_num
     have h1:(s*x.1.1 0) ^ 2=(x.1.1 0) ^ 2:= by rw[mul_pow,hss,sOM]
     nlinarith
    have htail_x:=wb x.1.1;rw[c6 x.1,sPO] at htail_x;have gb:=wb v
    have hp0:∀ i:Fin (n+1),pVec i.succ=0:=λ i=> by simp[pVec,Fin.succ_ne_zero]
    have hvt:(WithLp.toLp 2 (λ i:Fin (n+1)=>v i.succ):eS1 ℝ (Fin (n+1))) =
     (t:ℝ)•WithLp.toLp 2 (λ i:Fin (n+1)=>x.1.1 i.succ):= by
     ext i;change (1-(t:ℝ))*pVec i.succ+(t:ℝ)*x.1.1 i.succ=(t:ℝ)*x.1.1 i.succ;rw[hp0 i,mZ0,zA]
    rw[hvt,sNS,rNA,abs_of_nonneg ht0] at gb
    have hsv_sq:(s*v 0) ^ 2=(v 0) ^ 2:= by
     have hss:s ^ 2=1:= by rcases hs with rfl|rfl <;> norm_num
     rw[mul_pow,hss,sOM]
    have hsv_ge_t:(t:ℝ)*(s*x.1.1 0)<=s*v 0:= by linarith
    have ht_pos:0 < (t:ℝ):= by
     by_contra h;push Not at h
     have ht0':(t:ℝ)=0:=le_antisymm h ht0;rw[ht0'] at qk;linarith
    have h4:4*(s*v 0) ^ 2 < ‖v‖ ^ 2:= by
     have hlt1:(s*v 0) ^ 2 < (t:ℝ) ^ 2 / 4:= by nlinarith
     have hlt2:3 / 4*(t:ℝ) ^ 2 < (t:ℝ) ^ 2*‖(WithLp.toLp 2 (λ i:Fin (n+1)=>x.1.1 i.succ):eS1 ℝ (Fin (n+1)))‖ ^ 2:= by
      have:3 / 4 < ‖(WithLp.toLp 2 (λ i:Fin (n+1)=>x.1.1 i.succ):eS1 ℝ (Fin (n+1)))‖ ^ 2:= by linarith
      nlinarith [sq_pos_of_pos ht_pos]
     have htv:‖v‖ ^ 2=(s*v 0) ^ 2+(t:ℝ) ^ 2*‖(WithLp.toLp 2 (λ i:Fin (n+1)=>x.1.1 i.succ):eS1 ℝ (Fin (n+1)))‖ ^ 2:= by rw[gb,mul_pow,hsv_sq]
     linarith
    nlinarith
 let vFun:uI × ↥U->eS1 ℝ (Fin (n+2)):=
  λ ⟨t,x⟩=>(1-(t:ℝ))•pVec+(t:ℝ)•x.1.1
 have hv_cont:Continuous vFun:=
  ((continuous_const.sub (csv.comp continuous_fst)).smul cCs).add
   ((csv.comp continuous_fst).smul
    (csv.comp (csv.comp continuous_snd)))
 let H:C(uI × ↥U,↥U):=
  ⟨λ q=>⟨⟨‖vFun q‖⁻¹•vFun q,by
   rw[Metric.mem_sphere,dist_zero_right,sNS,rNA,
    abs_of_pos (inv_pos.mpr (jP q.1 q.2).1),inv_mul_cancel₀ (jP q.1 q.2).1.ne']⟩,
   (hU _).mpr (jP q.1 q.2).2⟩,
   by
    have hc:Continuous (λ q:uI × ↥U=>‖vFun q‖⁻¹•vFun q):=
     (hv_cont.norm.inv₀ (λ q=>(jP q.1 q.2).1.ne')).smul hv_cont
    exact (hc.subtype_mk (λ q=> by
     rw[Metric.mem_sphere,dist_zero_right,sNS,rNA,
      abs_of_pos (inv_pos.mpr (jP q.1 q.2).1),inv_mul_cancel₀ (jP q.1 q.2).1.ne'])).subtype_mk _⟩
 refine ⟨p,H,?_,?_⟩
 · intro x;apply zN;apply zN
   change ‖(1-(0:ℝ))•pVec+(0:ℝ)•x.1.1‖⁻¹•((1-(0:ℝ))•pVec+(0:ℝ)•x.1.1)=pVec;simp[hp_norm]
 · intro x;apply zN;apply zN
   change ‖(1-(1:ℝ))•pVec+(1:ℝ)•x.1.1‖⁻¹•((1-(1:ℝ))•pVec+(1:ℝ)•x.1.1)=x.1.1;simp[c6 x.1]
def yY (n:ℕ):C(zX n,zX (n+1)):=
 ⟨λ x=>⟨WithLp.toLp 2 (Fin.cons (α:=λ _=>ℝ) 0 x.1.ofLp),by
  rw[Metric.mem_sphere,dist_zero_right]
  have h:=wb (WithLp.toLp 2 (Fin.cons (α:=λ _=>ℝ) 0 x.1.ofLp) :
   eS1 ℝ (Fin (n+2)))
  simp only[Fin.cons_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
   zero_add,Fin.cons_succ] at h
  have hx:=c6 x
  have heq:(WithLp.toLp 2 (λ i:Fin (n+1)=>x.1.ofLp i) :
   eS1 ℝ (Fin (n+1)))=x.1:=rfl
  rw[heq,hx,sPO] at h
  nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (α:=λ _=>ℝ) 0 x.1.ofLp) :
   eS1 ℝ (Fin (n+2)))]⟩,
  cSM ((PiLp.continuous_toLp 2 _).comp (continuous_pi λ i=> by
   cases i using Fin.cases with
   | zero=>simp[continuous_const]
   | succ j=>exact (PiLp.continuous_apply 2 _ j).comp csv)) _⟩
lemma h9 (n:ℕ) (x:zX n):yY n x∈zK n∩zL n:= by simp[zK,zL,yY];norm_num
def d2 (n:ℕ):C(zX n,↥(zK n∩zL n)):=
 ⟨λ x=>⟨yY n x,h9 n x⟩,(yY n).continuous.subtype_mk _⟩
def yX (n:ℕ):C(↥(zK n∩zL n),zX n):=
 ⟨λ x=>
  let tail:eS1 ℝ (Fin (n+1)):=WithLp.toLp 2 (λ i:Fin (n+1)=>x.1.1 i.succ)
  have ht_pos:0 < ‖tail‖:= by
   have h:=wb x.1.1;rw[c6,sPO] at h;have h1:-(1:ℝ) / 2 < x.1.1 0:=x.2.1;have h2:x.1.1 0 < (1:ℝ) / 2:=x.2.2
   nlinarith [norm_nonneg tail]
  ⟨‖tail‖⁻¹•tail,by
   rw[Metric.mem_sphere,dist_zero_right,sNS,rNA,
    abs_of_pos (inv_pos.mpr ht_pos),inv_mul_cancel₀ ht_pos.ne']⟩,
  by
   let tailFun:↥(zK n∩zL n)->eS1 ℝ (Fin (n+1)):=
    λ x=>WithLp.toLp 2 (λ i:Fin (n+1)=>x.1.1 i.succ)
   have htail_cont:Continuous tailFun:=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi λ i=>
     (PiLp.continuous_apply 2 _ i.succ).comp (csv.comp csv))
   have htail_ne:∀ x,‖tailFun x‖ ≠ 0:=λ x=> by
    have h:=wb x.1.1;rw[c6,sPO] at h;have h1:-(1:ℝ) / 2 < x.1.1 0:=x.2.1;have h2:x.1.1 0 < (1:ℝ) / 2:=x.2.2
    nlinarith [norm_nonneg (tailFun x)]
   exact ((htail_cont.norm.inv₀ htail_ne).smul htail_cont).subtype_mk _⟩
lemma xb (n:ℕ) :
 ∃ (Hfg:C(uI × zX n,zX n))
  (Hgf:C(uI × ↥(zK n∩zL n),↥(zK n∩zL n))),
  (∀ x,Hfg (0,x)=yX n (d2 n x)) /\
  (∀ x,Hfg (1,x)=x) /\
  (∀ y,Hgf (0,y)=d2 n (yX n y)) /\
  (∀ y,Hgf (1,y)=y):= by
 have hret:∀ x:zX n,yX n (d2 n x)=x:=λ x=> by
  apply zN
  change ‖(WithLp.toLp 2 (λ i:Fin (n+1)=>x.1.ofLp i):eS1 ℝ (Fin (n+1)))‖⁻¹•x.1=x.1
  have heq:(WithLp.toLp 2 (λ i:Fin (n+1)=>x.1.ofLp i) :
   eS1 ℝ (Fin (n+1)))=x.1:=rfl
  rw[heq,c6,inv_one,oS]
 have jK:∀ (t:uI) (y:↥(zK n∩zL n)),
  let v:=(1-(t:ℝ))•(yY n (yX n y)).1+(t:ℝ)•y.1.1
  0 < ‖v‖/\-(1:ℝ) / 2 < (‖v‖⁻¹•v) 0/\(‖v‖⁻¹•v) 0 < (1:ℝ) / 2:= by
  intro t y
  set tail:eS1 ℝ (Fin (n+1)):=WithLp.toLp 2 (λ i:Fin (n+1)=>y.1.1 i.succ)
  have hsplit:=wb y.1.1;rw[c6,sPO] at hsplit;have hy1:-(1:ℝ) / 2 < y.1.1 0:=y.2.1;have hy2:y.1.1 0 < (1:ℝ) / 2:=y.2.2
  have htail_pos:0 < ‖tail‖:= by nlinarith [norm_nonneg tail]
  have htail_le:‖tail‖<=1:= by nlinarith [norm_nonneg tail]
  set v:eS1 ℝ (Fin (n+2)):=
   (1-(t:ℝ))•(yY n (yX n y)).1+(t:ℝ)•y.1.1
  have hv_tail:(WithLp.toLp 2 (λ i:Fin (n+1)=>v i.succ):eS1 ℝ (Fin (n+1))) =
   ((1-(t:ℝ)) / ‖tail‖+(t:ℝ))•tail:= by
   ext i
   change (1-(t:ℝ))*(‖tail‖⁻¹*tail i)+(t:ℝ)*tail i =
    ((1-(t:ℝ)) / ‖tail‖+(t:ℝ))*tail i
   ring
  have hv0:v 0=(t:ℝ)*y.1.1 0:= by change (1-(t:ℝ))*0+(t:ℝ)*y.1.1 0=(t:ℝ)*y.1.1 0;ring
  have hc_ge:(t:ℝ)<=(1-(t:ℝ)) / ‖tail‖+(t:ℝ):= by
   have:0<=(1-(t:ℝ)) / ‖tail‖:=div_nonneg (by linarith [t.2.2]) htail_pos.le
   linarith
  have qG:0 < (1-(t:ℝ)) / ‖tail‖+(t:ℝ):= by
   by_cases ht0:(t:ℝ)=0
   · rw[ht0,sZ0,aZ,one_div];exact inv_pos.mpr htail_pos
   · have:0 < (t:ℝ):=lt_of_le_of_ne t.2.1 (Ne.symm ht0)
     linarith
  have jq:=wb v;rw[hv_tail,sNS,rNA,abs_of_pos qG,hv0] at jq
  have km:0 < ‖v‖:= by
   have hsq:0 < ‖v‖ ^ 2:= by rw[jq];exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos qG htail_pos))
   nlinarith [norm_nonneg v]
  have hv_ge:(t:ℝ)<=‖v‖:= by
   have h1:((t:ℝ)*‖tail‖) ^ 2<=(((1-(t:ℝ)) / ‖tail‖+(t:ℝ))*‖tail‖) ^ 2:=
    pow_le_pow_left₀ (mul_nonneg t.2.1 htail_pos.le) (mul_le_mul_of_nonneg_right hc_ge htail_pos.le) 2
   have ht_sq:((t:ℝ)*y.1.1 0) ^ 2+((t:ℝ)*‖tail‖) ^ 2=(t:ℝ) ^ 2:= by
    have:(y.1.1 0) ^ 2+‖tail‖ ^ 2=1:=hsplit.symm
    nlinarith
   nlinarith [t.2.1,norm_nonneg v]
  refine ⟨km,?_,?_⟩
  · change -(1:ℝ) / 2 < ‖v‖⁻¹*v 0
    rw[hv0,show ‖v‖⁻¹*((t:ℝ)*y.1.1 0)=((t:ℝ)*y.1.1 0) / ‖v‖ by ring,
     lt_div_iff₀ km]
    nlinarith [t.2.1]
  · change ‖v‖⁻¹*v 0 < (1:ℝ) / 2
    rw[hv0,show ‖v‖⁻¹*((t:ℝ)*y.1.1 0)=((t:ℝ)*y.1.1 0) / ‖v‖ by ring,
     div_lt_iff₀ km]
    nlinarith [t.2.1]
 let vFun:uI × ↥(zK n∩zL n)->eS1 ℝ (Fin (n+2)):=
  λ ⟨t,y⟩=>(1-(t:ℝ))•(yY n (yX n y)).1+(t:ℝ)•y.1.1
 have hv_cont:Continuous vFun:=
  ((continuous_const.sub (csv.comp continuous_fst)).smul
   (csv.comp ((yY n).continuous.comp ((yX n).continuous.comp continuous_snd)))).add
   ((csv.comp continuous_fst).smul
    (csv.comp (csv.comp continuous_snd)))
 let Hgf:C(uI × ↥(zK n∩zL n),↥(zK n∩zL n)):=
  ⟨λ q=>⟨⟨‖vFun q‖⁻¹•vFun q,by
   rw[Metric.mem_sphere,dist_zero_right,sNS,rNA,
    abs_of_pos (inv_pos.mpr (jK q.1 q.2).1),inv_mul_cancel₀ (jK q.1 q.2).1.ne']⟩,
   ⟨(jK q.1 q.2).2.1,(jK q.1 q.2).2.2⟩⟩,
   by
    have hc:Continuous (λ q:uI × ↥(zK n∩zL n)=>‖vFun q‖⁻¹•vFun q):=
     (hv_cont.norm.inv₀ (λ q=>(jK q.1 q.2).1.ne')).smul hv_cont
    exact (hc.subtype_mk (λ q=> by
     rw[Metric.mem_sphere,dist_zero_right,sNS,rNA,
      abs_of_pos (inv_pos.mpr (jK q.1 q.2).1),inv_mul_cancel₀ (jK q.1 q.2).1.ne'])).subtype_mk _⟩
 refine ⟨ContinuousMap.snd,Hgf,λ x=>(hret x).symm,λ _=>rfl,?_,?_⟩
 · intro y;apply zN;apply zN
   change ‖(1-(0:ℝ))•(yY n (yX n y)).1+(0:ℝ)•y.1.1‖⁻¹ •
    ((1-(0:ℝ))•(yY n (yX n y)).1+(0:ℝ)•y.1.1)=(yY n (yX n y)).1
   simp[c6 (yY n (yX n y))]
 · intro y;apply zN;apply zN
   change ‖(1-(1:ℝ))•(yY n (yX n y)).1+(1:ℝ)•y.1.1‖⁻¹ •
    ((1-(1:ℝ))•(yY n (yX n y)).1+(1:ℝ)•y.1.1)=y.1.1
   simp[c6 y.1]
lemma ua
 (x:E4) (K:Set (E4))
 (hKx:x∈K) (hconv:Convex ℝ K)
 {R0 R₁:ℝ} (hR0:0 < R0) (hR0₁:R0 < R₁) (qS:K⊆ball x R0) :
 ∃ (f:C(↥(ball x R₁ \ K),zX 3))
  (g:C(zX 3,↥(ball x R₁ \ K)))
  (Hfg:C(uI × ↥(ball x R₁ \ K),↥(ball x R₁ \ K)))
  (Hgf:C(uI × zX 3,zX 3)),
  (∀ y,Hfg (0,y)=g (f y))/\(∀ y,Hfg (1,y)=y) /\
  (∀ u,Hgf (0,u)=f (g u))/\(∀ u,Hgf (1,u)=u) /\
  (∀ y,(f y).1=‖y.1-x‖⁻¹•(y.1-x)):= by
 have hne:∀ y:↥(ball x R₁ \ K),‖y.1-x‖ ≠ 0:= by
  intro y h0;have:y.1=x:=sub_eq_zero.mp (norm_eq_zero.mp h0)
  exact y.2.2 (by rwa [this])
 let f:C(↥(ball x R₁ \ K),zX 3):=
  ⟨λ y=>⟨‖y.1-x‖⁻¹•(y.1-x),by
   rw[Metric.mem_sphere,dist_zero_right,sNS,rNA,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (norm_ne_zero_iff.mp (hne y)))),
    inv_mul_cancel₀ (hne y)]⟩,
   by
    have hc:Continuous (λ y:↥(ball x R₁ \ K)=>y.1-x):=
     csv.sub cCs
    exact ((hc.norm.inv₀ hne).smul hc).subtype_mk _⟩
 let g:C(zX 3,↥(ball x R₁ \ K)):=
  ⟨λ u=>⟨x+R0•u.1,
   ⟨by rw[Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sNS,rNA,
        abs_of_pos hR0,c6 u,sMO];exact hR0₁,
    λ hK=> by
     have hb:=qS hK
     rw[Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sNS,rNA,
      abs_of_pos hR0,c6 u,sMO] at hb
     linarith⟩⟩,
   by
    have hc:Continuous (λ u:zX 3=>x+R0•u.1):=
     continuous_const.add (Continuous.smul (f:=λ _:zX 3=>R0) cCs csv)
    exact hc.subtype_mk _⟩
 have hray:∀ (t:uI) (y:↥(ball x R₁ \ K)),
  x+((1-(t:ℝ))*(R0 / ‖y.1-x‖)+(t:ℝ))•(y.1-x)∈ball x R₁ \ K:= by
  intro t y
  set d:=‖y.1-x‖
  have gQ:0 < d:=norm_pos_iff.mpr (norm_ne_zero_iff.mp (hne y))
  have hd_lt:d < R₁:= by have:=y.2.1;rwa [Metric.mem_ball,dist_eq_norm] at this
  set s:=(1-(t:ℝ))*(R0 / d)+(t:ℝ)
  have hs_pos:0 < s:= by
   dsimp only[s]
   by_cases ht0:(t:ℝ)=0
   · rw[ht0,sZ0,sOM,aZ];exact div_pos hR0 gQ
   · have:0 < (t:ℝ):=lt_of_le_of_ne t.2.1 (Ne.symm ht0)
     have:0<=(1-(t:ℝ))*(R0 / d):=
      mul_nonneg (by linarith [t.2.2]) (div_pos hR0 gQ).le
     linarith
  have gg:‖x+s•(y.1-x)-x‖=(1-(t:ℝ))*R0+(t:ℝ)*d:= by
   rw[add_sub_cancel_left,sNS,rNA,abs_of_pos hs_pos];change ((1-(t:ℝ))*(R0 / d)+(t:ℝ))*d=_
   field_simp
  refine ⟨?_,?_⟩
  · rw[Metric.mem_ball,dist_eq_norm,gg]
    have h1:(1-(t:ℝ))*R0+(t:ℝ)*d < (1-(t:ℝ))*R₁+(t:ℝ)*R₁:= by
     have hlt1:(1-(t:ℝ))*R0<=(1-(t:ℝ))*R₁:=
      mul_le_mul_of_nonneg_left hR0₁.le (by linarith [t.2.2])
     have hlt2:(t:ℝ)*d<=(t:ℝ)*R₁:=
      mul_le_mul_of_nonneg_left hd_lt.le t.2.1
     by_cases ht0:(t:ℝ)=0
     · rw[ht0];linarith
     · have:0 < (t:ℝ):=lt_of_le_of_ne t.2.1 (Ne.symm ht0)
       nlinarith
    linarith
  · intro hmem
    by_cases hge:R0<=d
    · have:=qS hmem
      rw[Metric.mem_ball,dist_eq_norm,gg] at this
      nlinarith [t.2.1,t.2.2]
    · have hlt:d < R0:=lt_of_not_ge hge
      have hs_ge:1<=s:= by
       have:1<=R0 / d:=(one_le_div gQ).mpr hlt.le
       nlinarith [t.2.1,t.2.2]
      have hcomb:y.1=(1-s⁻¹)•x+s⁻¹•(x+s•(y.1-x)):= by
       rw[sSA,sSL,inv_mul_cancel₀ hs_pos.ne',oS]
       module
      exact y.2.2 (hcomb ▸ hconv hKx hmem
       (by linarith [inv_le_one_of_one_le₀ hs_ge]) (inv_nonneg.mpr hs_pos.le) (by ring))
 let Hfg:C(uI × ↥(ball x R₁ \ K),↥(ball x R₁ \ K)):=
  ⟨λ ⟨t,y⟩=>⟨x+((1-(t:ℝ))*(R0 / ‖y.1-x‖)+(t:ℝ))•(y.1-x),hray t y⟩,
   by
    have hd:Continuous (λ q:uI × ↥(ball x R₁ \ K)=>q.2.1-x):=
     (csv.comp continuous_snd).sub cCs
    have ht:Continuous (λ q:uI × ↥(ball x R₁ \ K)=>(q.1:ℝ)):=
     csv.comp continuous_fst
    exact (continuous_const.add
     ((((continuous_const.sub ht).mul (continuous_const.div hd.norm (λ q=>hne q.2))).add ht).smul hd)).subtype_mk _⟩
 refine ⟨f,g,Hfg,ContinuousMap.snd,?_,?_,?_,λ _=>rfl,λ _=>rfl⟩
 · intro y;apply zN
   change x+((1-(0:ℝ))*(R0 / ‖y.1-x‖)+(0:ℝ))•(y.1-x) =
    x+R0•(‖y.1-x‖⁻¹•(y.1-x))
   simp[div_eq_mul_inv,mul_smul]
 · intro y;apply zN
   change x+((1-(1:ℝ))*(R0 / ‖y.1-x‖)+(1:ℝ))•(y.1-x)=y.1;simp
 · intro u;apply zN
   symm
   change ‖x+R0•u.1-x‖⁻¹•(x+R0•u.1-x)=u.1
   rw[add_sub_cancel_left,sNS,rNA,abs_of_pos hR0,c6 u,sMO,
    sSL,inv_mul_cancel₀ hR0.ne',oS]
abbrev b2 {a:Type*} (cU:a->Set X)[TS X] (n:ℕ):=
 {J:SS n X // ∃ i,range J⊆cU i}
lemma c1 {a:Type*}{X:Type*}[TS X]{cU:a->Set X}{n:ℕ}
 (i:Fin (n+2)) (J:b2 cU (n+1)) :
 ∃ j,range (z8 i J.1)⊆cU j:= by
 obtain ⟨j,hj⟩:=J.2;exact ⟨j,λ y ⟨t,ht⟩=>hj ⟨zn i t,ht⟩⟩
def a4 (R:Type*)[CR R]{b:Type*}{X:Type*}
 [TS X] (cU:b->Set X) (n:ℕ) :
 (b2 cU n->R) →ₗ[R] (b2 cU (n+1)->R) where
 toFun a J:=∑ i:Fin (n+2),(-1:R) ^ i.1*a ⟨z8 i J.1,c1 i J⟩
 map_add' a₁ a₂:= by ext J;simp[mul_add,Finset.sum_add_distrib]
 map_smul' r a:= by ext J;simp only[Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum];apply fC rfl;intro i _;ring
lemma un (R:Type*)[CR R]{d:Type*}{X:Type*}
 [TS X] (cU:d->Set X) (n:ℕ) :
 (a4 R cU (n+1)).comp (a4 R cU n)=0:= by
 apply lE;intro c;ext J
 change ∑ a:Fin (n+3),(-1:R) ^ a.1 *
  ∑ b:Fin (n+2),(-1:R) ^ b.1 *
   c ⟨z8 b (z8 a J.1),c1 b ⟨z8 a J.1,c1 a J⟩⟩=0
 simp_rw[fMS2,<- mAs,<- sPA];exact vg (R:=R) (M:=R) n
  (λ a b=>c ⟨z8 b (z8 a J.1),c1 b ⟨z8 a J.1,c1 a J⟩⟩)
  (λ i j hij=>cA c (zN (f6 hij J.1)))
def e4 (R:Type*)[CR R]{a:Type*}{X:Type*}
 [TS X] (cU:a->Set X) (n:ℕ):Submodule R (b2 cU n->R):=
 LinearMap.ker (a4 R cU n)
def m2 (R:Type*)[CR R]{a:Type*}{X:Type*}
 [TS X] (cU:a->Set X) (n:ℕ):Submodule R (b2 cU n->R):=
 match n with
 | 0=>⊥
 | n+1=>LinearMap.range (a4 R cU n)
abbrev f8 (R:Type*)[CR R]{a:Type*}{X:Type*}
 [TS X] (cU:a->Set X) (n:ℕ):Type _:=
 letI:=(e4 R cU n).addCommGroup
 letI:=(e4 R cU n).module
 @HasQuotient.Quotient (↥(e4 R cU n)) (Submodule R ↥(e4 R cU n))
  Submodule.hasQuotient (Submodule.comap (e4 R cU n).subtype (m2 R cU n))
def a3 (R:Type*)[CR R]{d:Type*}{X:Type*}
 [TS X] (cU:d->Set X) (n:ℕ)
 (b:b2 cU n->R) (c:SC R n X):R:=
 Finsupp.sum c λ J a=>if h:∃ i,range J⊆cU i then a*b ⟨J,h⟩ else 0
lemma vN {R:Type*}[CR R]{b:Type*}{X:Type*}
 [TS X]{cU:b->Set X}{n:ℕ}
 (a:b2 cU n->R) (c₁ c₂:SC R n X) :
 a3 R cU n a (c₁+c₂)=a3 R cU n a c₁+a3 R cU n a c₂:=
 Finsupp.sum_add_index' (λ J=> by split_ifs <;> simp) (λ J _ _=> by split_ifs <;> ring)
lemma vi {R:Type*}[CR R]{b:Type*}{X:Type*}
 [TS X]{cU:b->Set X}{n:ℕ}
 (a:b2 cU n->R) (r:R) (c:SC R n X) :
 a3 R cU n a (r•c)=r*a3 R cU n a c:= by
 rw[a3,a3,Finsupp.sum_smul_index' (λ J=> by split_ifs <;> simp),Finsupp.mul_sum];congr 1;ext J;split_ifs <;> ring
lemma va {R:Type*}[CR R]{b:Type*}{X:Type*}
 [TS X]{cU:b->Set X}{n:ℕ}
 (a:b2 cU n->R) (J:SS n X) (h:∃ i,range J⊆cU i) :
 a3 R cU n a (sG J)=a ⟨J,h⟩:= by
 simp[a3,sG,h]
lemma uE {R:Type*}[CR R]{a:Type*}{X:Type*}
 [TS X]{cU:a->Set X}{n:ℕ}{c:SC R n X}
 (hc:c∈yn R cU n):∀ J∈c.support,∃ i,range J⊆cU i:= by
 induction hc using Submodule.iSup_induction' with
 | mem i x hx=>
  intro J hσ;exact ⟨i,(msI.mp hx) J hσ⟩
 | zero=>intro J hσ;simp at hσ
 | add x y _ _ hx hy=>
  intro J hσ;rcases Finset.mem_union.mp (Finsupp.support_add hσ) with h|h
  · exact hx J h
  · exact hy J h
lemma m3 {R:Type*}[CR R]{a:Type*}{X:Type*}
 [TS X]{cU:a->Set X}{n:ℕ}
 (φ:SS n X->R) {c:SC R n X} (hc:c∈yn R cU n) :
 a3 R cU n (λ J=>φ J.1) c=z4 R n φ c:= by
 rw[a3,z4,Finsupp.sum,Finsupp.sum];apply fC rfl;intro J hσ
 rw[dif_pos (uE hc J hσ)]
lemma uo {R:Type*}[CR R]{d:Type*}{X:Type*}
 [TS X]{cU:d->Set X}{n:ℕ}
 (b:b2 cU n->R) {c:SC R (n+1) X} (hc:c∈yn R cU (n+1)) :
 a3 R cU (n+1) (a4 R cU n b) c=a3 R cU n b (sB R n X c):= by
 rw[a3,Finsupp.sum]
 have tw:∀ (s:Finset (SS (n+1) X)) (g:SS (n+1) X->SC R n X),
  a3 R cU n b (∑ J∈s,g J)=∑ J∈s,a3 R cU n b (g J):= by
  intro s g;induction s using Finset.induction_on with
  | empty=>simp[a3]
  | insert a s ha ih=>rw[Finset.sum_insert ha,Finset.sum_insert ha,vN,ih]
 have jT:c=∑ J∈c.support,c J•sG J:= by simpa [sG,Finsupp.sum] using (Finsupp.sum_single c).symm
 conv_rhs=>rw[jT,mSm,tw]
 apply fC rfl;intro J hσ
 have hsm:=uE hc J hσ;rw[dif_pos hsm,mS1,vi,sBg];congr 1
 have hsum2:∀ (s:Finset (Fin (n+2))) (g:Fin (n+2)->SC R n X),
  a3 R cU n b (∑ i∈s,g i)=∑ i∈s,a3 R cU n b (g i):= by
  intro s g;induction s using Finset.induction_on with
  | empty=>simp[a3]
  | insert a s ha ih=>rw[Finset.sum_insert ha,Finset.sum_insert ha,vN,ih]
 rw[hsum2];change ∑ i:Fin (n+2),(-1:R) ^ i.1*b ⟨z8 i J,c1 i ⟨J,hsm⟩⟩=_;apply fC rfl;intro i _
 rw[vi,va _ _ (c1 i ⟨J,hsm⟩)]
lemma m4 {R:Type*}[CR R]{c:Type*}{X:Type*}
 [TS X]{cU:c->Set X}{n m:ℕ}
 (b:b2 cU n->R) (s:Finset (Fin m)) (g:Fin m->SC R n X) :
 a3 R cU n b (∑ i∈s,g i)=∑ i∈s,a3 R cU n b (g i):= by
 induction s using Finset.induction_on with
 | empty=>simp[a3]
 | insert a s ha ih=>rw[Finset.sum_insert ha,Finset.sum_insert ha,vN,ih]
lemma us {R:Type*}[CR R]{b:Type*}{X:Type*}
 [TS X] (cU:b->Set X) (tt:∀ i,Ip (cU i))
 (hcov:∀ x,∃ i,x∈cU i) (n:ℕ) (a:b2 cU n->R) :
 z5 R n X (λ J=>a3 R cU n a (zM R cU tt hcov n (sG J))) =
  λ J=>a3 R cU (n+1) (a4 R cU n a) (zM R cU tt hcov (n+1) (sG J)):= by
 ext J;change ∑ i:Fin (n+2),(-1:R) ^ i.1*a3 R cU n a (zM R cU tt hcov n (sG (z8 i J)))=_
 have h1:∑ i:Fin (n+2),(-1:R) ^ i.1*a3 R cU n a (zM R cU tt hcov n (sG (z8 i J))) =
  a3 R cU n a (zM R cU tt hcov n (sB R n X (sG J))):= by
  rw[sBg,mSm,m4];apply fC rfl;intro i _
  rw[mS1,vi]
 rw[h1,<- yt,
  <- uo a (yF cU tt hcov (n+1) (sG J))]
lemma m5 {R:Type*}[CR R]{c:Type*}{X:Type*}
 [TS X] (cU:c->Set X) (tt:∀ i,Ip (cU i))
 (hcov:∀ x,∃ i,x∈cU i) (n:ℕ) (a₁ a₂:b2 cU n->R) (J:SS n X) :
 a3 R cU n (a₁+a₂) (zM R cU tt hcov n (sG J)) =
  a3 R cU n a₁ (zM R cU tt hcov n (sG J)) +
  a3 R cU n a₂ (zM R cU tt hcov n (sG J)):= by
 simp only[a3,Finsupp.sum,Pi.add_apply];rw[<- fMA];apply fC rfl;intro b _;split_ifs <;> ring
lemma m6 {R:Type*}[CR R]{c:Type*}{X:Type*}
 [TS X] (cU:c->Set X) (tt:∀ i,Ip (cU i))
 (hcov:∀ x,∃ i,x∈cU i) (n:ℕ) (r:R) (a:b2 cU n->R) (J:SS n X) :
 a3 R cU n (r•a) (zM R cU tt hcov n (sG J)) =
  r*a3 R cU n a (zM R cU tt hcov n (sG J)):= by
 simp only[a3,Finsupp.sum,Pi.smul_apply,smul_eq_mul,Finset.mul_sum];apply fC rfl;intro b _;split_ifs <;> ring
lemma uj {R:Type*}[CR R]{a:Type*}{X:Type*}
 [TS X] (cU:a->Set X) (tt:∀ i,Ip (cU i))
 (hcov:∀ x,∃ i,x∈cU i) (n:ℕ) (J:SS n X) :
 a3 R cU n 0 (zM R cU tt hcov n (sG J))=0:= by
 simp[a3]
def vB (R:Type*)[CR R]{e:Type*}{X:Type*}
 [TS X] (cU:e->Set X) (tt:∀ i,Ip (cU i))
 (hcov:∀ x,∃ i,x∈cU i) (n:ℕ) :
 RC R n X ∅ ≃ₗ[R] f8 R cU n:= by
 let toFun:RC R n X ∅ →ₗ[R] f8 R cU n:=
  Submodule.mapQ _ _
   { toFun:=λ φ=>⟨λ J=>φ.1 J.1,by
      ext J;exact cSA (show z5 R n X φ.1=0 from φ.property.2) J.1⟩
     map_add':=λ _ _=>rfl
     map_smul':=λ _ _=>rfl }
   (by
    intro φ hφ
    cases n with
    | zero=>
     change (λ J:b2 cU 0=>φ.1 J.1)=0;ext J;rw[show φ.1=0 from hφ];rfl
    | succ n=>
     obtain ⟨b,_,heq⟩:=hφ;refine ⟨λ J=>b J.1,?_⟩
     ext J;exact cSA heq J.1)
 let invFun:f8 R cU n →ₗ[R] RC R n X ∅:=
  Submodule.mapQ _ _
   { toFun:=λ b=>⟨λ J=>a3 R cU n b.1 (zM R cU tt hcov n (sG J)),
      ⟨λ _ h=>False.elim (h ⟨sV 0,rfl⟩),by
       change z5 R n X (λ J=>a3 R cU n b.1 (zM R cU tt hcov n (sG J)))=0
       rw[us cU tt hcov n b.1,
        show a4 R cU n b.1=0 from b.property]
       ext J;exact uj cU tt hcov (n+1) J⟩⟩
     map_add':=λ b₁ b₂=>zN (funext λ J=>m5 cU tt hcov n b₁.1 b₂.1 J)
     map_smul':=λ r b=>zN (funext λ J=>m6 cU tt hcov n r b.1 J) }
   (by
    intro b hψ
    cases n with
    | zero=>
     change (λ J=>a3 R cU 0 b.1 (zM R cU tt hcov 0 (sG J)))=0;ext J;rw[show b.1=0 from hψ];exact uj cU tt hcov 0 J
    | succ n=>
     obtain ⟨η,hη⟩:=hψ
     refine ⟨λ J=>a3 R cU n η (zM R cU tt hcov n (sG J)),
      λ _ h=>False.elim (h ⟨sV 0,rfl⟩),?_⟩
     rw[us cU tt hcov n η,hη];rfl)
 refine lO toFun invFun ?_ ?_
 · apply lE;intro c
   refine inductionOn' c λ b=>?_
   change zD _=zD _;congr 1;apply zN;ext J;change a3 R cU n b.1 (zM R cU tt hcov n (sG J.1))=b.1 J
   have hsm:sG (R:=R) J.1∈yn R cU n:= by
    obtain ⟨i,hi⟩:=J.2;exact mIS i (xi hi)
   rw[xs cU tt hcov hsm,va _ _ J.2]
 · apply lE;intro c
   refine inductionOn' c λ φ=>?_
   change zD _=zD _;rw[sQe]
   have hsimp:(λ J:SS n X=>a3 R cU n (λ d=>φ.1 d.1) (zM R cU tt hcov n (sG J))) =
    (λ J=>z4 R n φ.1 (zM R cU tt hcov n (sG J))):= by
    ext J;exact m3 φ.1 (yF cU tt hcov n _)
   change (λ J=>a3 R cU n (λ d=>φ.1 d.1) (zM R cU tt hcov n (sG J))) - φ.1∈xF R n X ∅;rw[hsimp]
   cases n with
   | zero=>
    ext J;change z4 R 0 φ.1 (zM R cU tt hcov 0 (sG J)) - φ.1 J=0;obtain ⟨i,hi⟩:=hcov (J (sV 0))
    have hsm:sG (R:=R) J∈yn R cU 0:= by
     apply mIS i
     apply xi
     rintro _ ⟨t,rfl⟩
     have ht:t=sV 0:= by ext j;fin_cases j;simp[sV,stdSimplex.vertex]
     rwa [ht]
    rw[xs cU tt hcov hsm,xS,sSf]
   | succ n=>
    refine ⟨λ J=>-z4 R (n+1) φ.1 (sD R cU tt hcov n (sG J)),
     λ _ h=>False.elim (h ⟨sV 0,rfl⟩),?_⟩
    ext J;have jA:=f2 R cU tt hcov n (sG J)
    have kJ:z4 R (n+2) (z5 R (n+1) X φ.1) (sD R cU tt hcov (n+1) (sG J))=0:= by rw[show z5 R (n+1) X φ.1=0 from φ.property.2,q_36]
    rw[v0] at kJ
    have kS:z4 R (n+1) φ.1 (sD R cU tt hcov n (sB R n X (sG J))) =
     (z5 R n X (λ d=>z4 R (n+1) φ.1 (sD R cU tt hcov n (sG d)))) J:= by
     have tw:∀ (s:Finset (Fin (n+2))) (g:Fin (n+2)->SC R (n+1) X),
      z4 R (n+1) φ.1 (∑ i∈s,g i)=∑ i∈s,z4 R (n+1) φ.1 (g i):= by
      intro s g;induction s using Finset.induction_on with
      | empty=>simp
      | insert a s ha ih=>rw[Finset.sum_insert ha,Finset.sum_insert ha,wW,ih]
     rw[sBg,mSm,tw];change _=∑ i:Fin (n+2),(-1:R) ^ i.1*z4 R (n+1) φ.1 (sD R cU tt hcov n (sG (z8 i J)));apply fC rfl;intro i _
     rw[mS1,wt]
    have gH:=cA (z4 R (n+1) φ.1) jA;rw[wW,kJ,zA,kS] at gH
    have jW:sG (R:=R) J-zM R cU tt hcov (n+1) (sG J) =
     sG (R:=R) J+(-1:R)•zM R cU tt hcov (n+1) (sG J):= by
     simp[sub_eq_add_neg]
    rw[jW,wW,wt,xS] at gH
    have hneg:(z5 R n X (λ d=>-z4 R (n+1) φ.1 (sD R cU tt hcov n (sG d)))) J =
     -(z5 R n X (λ d=>z4 R (n+1) φ.1 (sD R cU tt hcov n (sG d)))) J:= by
     exact cSA (map_neg (z5 R n X) _) J
    change (z5 R n X (λ d=>-z4 R (n+1) φ.1 (sD R cU tt hcov n (sG d)))) J =
     z4 R (n+1) φ.1 (zM R cU tt hcov (n+1) (sG J)) - φ.1 J
    rw[hneg,gH];ring
def d8 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X):RC R n X A →ₗ[R] RC R n X ∅:=
 yp R n X (Set.empty_subset A)
def d0 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X):RC R n X ∅ →ₗ[R] RC R n ↥A ∅:=
 c8 R n iM (λ _ h=>h.elim)
def yO {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 {A:Set X} (a:SS n ↥A->R) (J:SS n X):R:=
 if h:range J⊆A then a ⟨λ t=>⟨J t,h ⟨t,rfl⟩⟩,J.continuous.subtype_mk _⟩ else 0
lemma ut {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 {A:Set X} (a:SS n ↥A->R) :
 yQ R n (iM:C(↥A,X)) (yO a)=a:= by
 ext J;change yO a ((iM:C(↥A,X)).comp J)=a J
 have hmem:range ((iM:C(↥A,X)).comp J)⊆A:= by rintro _ ⟨t,rfl⟩;exact (J t).2
 rw[yO,dif_pos hmem];rfl
lemma vI {R:Type*}[CR R]{n:ℕ}{X:Type*}[TS X]
 {A:Set X} (a:SS n ↥A->R) {J:SS n X} (hσ:range J⊆A) :
 yO a J=a ⟨λ t=>⟨J t,hσ ⟨t,rfl⟩⟩,J.continuous.subtype_mk _⟩:=
 dif_pos hσ
lemma wa {n:ℕ}{X:Type*}[TS X]{A:Set X}
 {J:SS (n+1) X} (hσ:range J⊆A) (i:Fin (n+2)) :
 range (z8 i J)⊆A:= by
 rintro _ ⟨t,rfl⟩;exact hσ ⟨zn i t,rfl⟩
def d3 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X):RC R n ↥A ∅ →ₗ[R] RC R (n+1) X A:=
 let toKer:↥(yB R n ↥A ∅) →ₗ[R] ↥(yB R (n+1) X A):=
  { toFun:=λ a=>⟨z5 R n X (yO a.1),
     ⟨λ J hσ=> by
      change ∑ i:Fin (n+2),(-1:R) ^ i.1*yO a.1 (z8 i J)=0;let σA:SS (n+1) ↥A:=⟨λ t=>⟨J t,hσ ⟨t,rfl⟩⟩,J.continuous.subtype_mk _⟩
      have heq:∑ i:Fin (n+2),(-1:R) ^ i.1*yO a.1 (z8 i J) =
       (z5 R n ↥A a.1) σA:= by
       change _=∑ i:Fin (n+2),(-1:R) ^ i.1*a.1 (z8 i σA);apply fC rfl;intro i _
       rw[vI a.1 (wa hσ i)];rfl
      rw[heq,show z5 R n ↥A a.1=0 from a.property.2];rfl,
      by
       change z5 R (n+1) X (z5 R n X (yO a.1))=0
       exact cA (λ g=>g (yO a.1)) (zf R n X)⟩⟩
    map_add':=λ a₁ a₂=>zN (by
     have he:yO (a₁+a₂).1=yO a₁.1+yO a₂.1:= by ext J;simp only[yO,Pi.add_apply,Submodule.coe_add];split_ifs <;> simp
     change z5 R n X (yO (a₁+a₂).1) =
      z5 R n X (yO a₁.1)+z5 R n X (yO a₂.1)
     rw[he,mA1])
    map_smul':=λ r a=>zN (by
     have he:yO (r•a).1=r•yO a.1:= by
      ext J;simp only[yO,Pi.smul_apply,smul_eq_mul,Submodule.coe_smul_of_tower]
      split_ifs <;> simp
     change z5 R n X (yO (r•a).1)=r•z5 R n X (yO a.1)
     rw[he,mS1]) }
 Submodule.mapQ _ _ toKer (by
  intro a hψ
  cases n with
  | zero=>
   change z5 R 0 X (yO a.1)∈xF R 1 X A
   have h0:yO a.1=0:= by ext J;simp only[yO,show a.1=0 from hψ,Pi.zero_apply];split_ifs <;> rfl
   rw[h0,mZ];exact sZ _
  | succ n=>
   obtain ⟨η,_,hη⟩:=hψ
   have kH:yO a.1-z5 R n X (yO η)∈z6 R (n+1) X A:= by
    intro J hσ;let σA:SS (n+1) ↥A:=⟨λ t=>⟨J t,hσ ⟨t,rfl⟩⟩,J.continuous.subtype_mk _⟩;have h1:yO a.1 J=a.1 σA:=vI a.1 hσ
    have h2:z5 R n X (yO η) J=(z5 R n ↥A η) σA:= by
     change ∑ i:Fin (n+2),(-1:R) ^ i.1*yO η (z8 i J) =
      ∑ i:Fin (n+2),(-1:R) ^ i.1*η (z8 i σA)
     apply fC rfl;intro i _
     rw[vI η (wa hσ i)];rfl
    change yO a.1 J-z5 R n X (yO η) J=0;rw[h1,h2,show a.1=z5 R n ↥A η from hη.symm,sSf]
   refine ⟨yO a.1-z5 R n X (yO η),kH,?_⟩
   change z5 R (n+1) X (yO a.1-z5 R n X (yO η)) =
    z5 R (n+1) X (yO a.1)
   rw[mSb,show z5 R (n+1) X (z5 R n X (yO η))=0 from
    cA (λ g=>g (yO η)) (zf R n X),sZ0])
lemma m7 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X) (α:RC R n ↥A ∅) (hα:d3 R n X A α=0) :
 ∃ b:RC R n X ∅,d0 R n X A b=α:= by
 refine inductionOn' α (λ a hψ=>?_) hα
 change zD _=0 at hψ;rw[sQz] at hψ;obtain ⟨η,hη,hδ⟩:=hψ
 have qQ:z5 R n X (yO a.1 - η)=0:= by rw[mSb,show z5 R n X η=z5 R n X (yO a.1) from hδ,sSf]
 refine ⟨zD ⟨yO a.1 - η,⟨λ _ h=>False.elim (h ⟨sV 0,rfl⟩),qQ⟩⟩,?_⟩
 change zD _=zD _;congr 1;apply zN;change yQ R n (iM:C(↥A,X)) (yO a.1 - η)=a.1;rw[mSb,ut]
 have h0:yQ R n (iM:C(↥A,X)) η=0:= by ext J;exact hη ((iM:C(↥A,X)).comp J) (by rintro _ ⟨t,rfl⟩;exact (J t).2)
 rw[h0,sZ0]
lemma u4 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X) (α:RC R (n+1) X A) (hα:d8 R (n+1) X A α=0) :
 ∃ b:RC R n ↥A ∅,d3 R n X A b=α:= by
 refine inductionOn' α (λ φ hφ=>?_) hα
 change zD _=0 at hφ;rw[sQz] at hφ;obtain ⟨η,_,hη⟩:=hφ;let a:SS n ↥A->R:=yQ R n (iM:C(↥A,X)) η
 have hψ_ker:z5 R n ↥A a=0:= by
  have:=cA (λ g=>g η) (vH R n (iM:C(↥A,X)))
  simp only[LinearMap.comp_apply] at this;rw[this,show z5 R n X η=φ.1 from hη]
  ext J;exact φ.property.1 _ (by rintro _ ⟨t,rfl⟩;exact (J t).2)
 refine ⟨zD ⟨a,⟨λ _ h=>False.elim (h ⟨sV 0,rfl⟩),hψ_ker⟩⟩,?_⟩
 change zD _=zD _;rw[sQe]
 have gp:yO a - η∈z6 R n X A:= by
  intro J hσ;change yO a J - η J=0;rw[vI a hσ];exact sSf (η J)
 refine ⟨yO a - η,gp,?_⟩
 change z5 R n X (yO a - η)=z5 R n X (yO a) - φ.1;rw[mSb,show z5 R n X η=φ.1 from hη]
lemma m8 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X) (a:RC R n X A) :
 d0 R n X A (d8 R n X A a)=0:= by
 refine inductionOn' a λ φ=>?_
 change zD _=0;rw[sQz]
 have h0:yQ R n (iM:C(↥A,X)) φ.1=0:= by ext J;exact φ.property.1 _ (by rintro _ ⟨t,rfl⟩;exact (J t).2)
 change yQ R n (iM:C(↥A,X)) φ.1∈xF R n ↥A ∅;rw[h0];exact sZ _
lemma m9 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X) (a:RC R n X ∅) :
 d3 R n X A (d0 R n X A a)=0:= by
 refine inductionOn' a λ φ=>?_
 change zD _=0;rw[sQz]
 have gp:yO (yQ R n (iM:C(↥A,X)) φ.1) - φ.1∈z6 R n X A:= by
  intro J hσ;change yO _ J - φ.1 J=0;rw[vI _ hσ];exact sSf (φ.1 J)
 refine ⟨yO (yQ R n (iM:C(↥A,X)) φ.1) - φ.1,gp,?_⟩
 change z5 R n X _=z5 R n X _;rw[mSb,show z5 R n X φ.1=0 from φ.property.2,sZ0];rfl
def vn (R:Type*)[CR R] (n:ℕ)
 {X:Type*}[TS X] (U V:Set X) :
 RC R n X ∅ →ₗ[R] RC R n ↥U ∅ × RC R n ↥V ∅:=
 LinearMap.prod (d0 R n X U) (d0 R n X V)
def e5 (R:Type*)[CR R] (n:ℕ)
 {X:Type*}[TS X] (U V:Set X) :
 RC R n ↥U ∅ × RC R n ↥V ∅ →ₗ[R] RC R n ↥(U∩V) ∅:=
 (c8 R n ⟨λ x=>⟨x.1,x.2.1⟩,csv.subtype_mk _⟩ (λ _ h=>h.elim)).coprod
  (-c8 R n ⟨λ x=>⟨x.1,x.2.2⟩,csv.subtype_mk _⟩ (λ _ h=>h.elim))
def wB (R:Type*)[CR R] (n:ℕ)
 {X:Type*}[TS X] (U V:Set X)
 (hU:Ip U) (hV:Ip V) (hUV:U∪V=univ) :
 RC R n ↥(U∩V) ∅ →ₗ[R] RC R (n+1) X ∅:= by
 let cU:=zJ U V
 have tt:∀ b:Bool,Ip (cU b):=λ b=> by cases b <;> [exact hV;exact hU]
 have hcov:∀ x:X,∃ b:Bool,x∈cU b:=λ x=> by
  have:x∈U∪V:= by rw[hUV];trivial
  rcases this with hx|hx <;> [exact ⟨true,hx⟩;exact ⟨false,hx⟩]
 let e:=vB R cU tt hcov (n+1)
 let extU {k:ℕ} (f:SS k ↥(U∩V)->R):b2 cU k->R:=λ J=>
  if h:range J.1⊆U∩V then
   f ⟨λ t=>⟨J.1 t,h ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk _⟩
  else 0
 have extU_eq:∀ {k:ℕ} (f:SS k ↥(U∩V)->R) (J:b2 cU k)
  (h:range J.1⊆U∩V),
  extU f J=f ⟨λ t=>⟨J.1 t,h ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk _⟩:=
  λ f J h=>dif_pos h
 let mkA:↥(yB R n ↥(U∩V) ∅) →ₗ[R] ↥(e4 R cU (n+1)):=
  { toFun:=λ a=>
     ⟨λ J=>if range J.1⊆U then a4 R cU n (extU a.1) J else 0,by
      ext J;rcases J.2 with ⟨b,hb⟩;cases b
      · have hVσ:range J.1⊆V:=hb
        change ∑ i:Fin (n+3),(-1:R) ^ i.1 *
         (if range (z8 i J.1)⊆U then
          a4 R cU n (extU a.1) ⟨z8 i J.1,c1 i J⟩
         else 0)=0
        apply Finset.sum_eq_zero;intro i _
        split_ifs with hU'
        · have hUV':range (z8 i J.1)⊆U∩V:=λ y hy=>⟨hU' hy,hVσ (by
           obtain ⟨t,rfl⟩:=hy;exact ⟨zn i t,rfl⟩)⟩
          let d:SS (n+1) ↥(U∩V):=
           ⟨λ t=>⟨z8 i J.1 t,hUV' ⟨t,rfl⟩⟩,(z8 i J.1).continuous.subtype_mk _⟩
          have heq:a4 R cU n (extU a.1) ⟨z8 i J.1,c1 i J⟩ =
           (z5 R n ↥(U∩V) a.1) d:= by
           change ∑ j:Fin (n+2),(-1:R) ^ j.1*extU a.1 _ =
            ∑ j:Fin (n+2),(-1:R) ^ j.1*a.1 (z8 j d)
           apply fC rfl;intro j _
           rw[extU_eq a.1 _ (wa hUV' j)];rfl
          rw[heq,show z5 R n ↥(U∩V) a.1=0 from a.property.2];simp
        · simp
      · have hUσ:range J.1⊆U:=hb
        have heq:∑ i:Fin (n+3),(-1:R) ^ i.1 *
         (if range (z8 i J.1)⊆U then
          a4 R cU n (extU a.1) ⟨z8 i J.1,c1 i J⟩
         else 0) =
         (a4 R cU (n+1) (a4 R cU n (extU a.1))) J:= by
         change _=∑ i:Fin (n+3),(-1:R) ^ i.1*_;apply fC rfl;intro i _
         rw[if_pos (wa hUσ i)]
        change ∑ i:Fin (n+3),(-1:R) ^ i.1*_=0
        rw[heq];exact cSA (cA (λ g=>g (extU a.1)) (un R cU n)) J⟩
    map_add':=λ a₁ a₂=> by
     apply zN;ext J
     change (if range J.1⊆U then a4 R cU n (extU (a₁.1+a₂.1)) J else 0) =
      (if range J.1⊆U then a4 R cU n (extU a₁.1) J else 0) +
      (if range J.1⊆U then a4 R cU n (extU a₂.1) J else 0)
     have he:extU (a₁.1+a₂.1)=extU a₁.1+extU a₂.1:= by ext d;dsimp only[extU,Pi.add_apply];split_ifs <;> simp
     rw[he,mA1];split_ifs <;> simp
    map_smul':=λ r a=> by
     apply zN;ext J
     change (if range J.1⊆U then a4 R cU n (extU (r•a.1)) J else 0) =
      r*(if range J.1⊆U then a4 R cU n (extU a.1) J else 0)
     have he:extU (r•a.1)=r•extU a.1:= by ext d;dsimp only[extU,Pi.smul_apply,smul_eq_mul];split_ifs <;> simp
     rw[he,mS1];split_ifs <;> simp }
 exact e.symm.toLinearMap.comp (Submodule.mapQ _ _ mkA (by
  intro a hψ
  cases n with
  | zero=>
   refine ⟨λ _=>0,?_⟩;ext J
   change (a4 R cU 0 0) J=if range J.1⊆U then a4 R cU 0 (extU a.1) J else 0;rw[mZ]
   have h0:extU a.1=0:= by
    ext d;dsimp only[extU];split_ifs
    · exact cSA (show a.1=0 from hψ) _
    · rfl
   rw[h0,mZ];split_ifs <;> rfl
  | succ n=>
   obtain ⟨η,_,hη⟩:=hψ
   let c:b2 cU (n+1)->R:=λ J=>
    if range J.1⊆U then extU a.1 J-a4 R cU n (extU η) J else 0
   refine ⟨c,?_⟩
   ext J;rcases J.2 with ⟨b,hb⟩;cases b
   · have hVσ:range J.1⊆V:=hb
     change ∑ i:Fin (n+3),(-1:R) ^ i.1*c ⟨z8 i J.1,c1 i J⟩ =
      if range J.1⊆U then a4 R cU (n+1) (extU a.1) J else 0
     have qL:∑ i:Fin (n+3),(-1:R) ^ i.1*c ⟨z8 i J.1,c1 i J⟩=0:= by
      apply Finset.sum_eq_zero;intro i _
      have hβ0:c ⟨z8 i J.1,c1 i J⟩=0:= by
       dsimp only[c];split_ifs with hU'
       · have hUV':range (z8 i J.1)⊆U∩V:=λ y hy=>⟨hU' hy,hVσ (by
          obtain ⟨t,rfl⟩:=hy;exact ⟨zn i t,rfl⟩)⟩
         let d:SS (n+1) ↥(U∩V):=
          ⟨λ t=>⟨z8 i J.1 t,hUV' ⟨t,rfl⟩⟩,(z8 i J.1).continuous.subtype_mk _⟩
         have h1:extU a.1 ⟨z8 i J.1,c1 i J⟩=a.1 d:=extU_eq a.1 _ hUV'
         have h2:a4 R cU n (extU η) ⟨z8 i J.1,c1 i J⟩ =
          (z5 R n ↥(U∩V) η) d:= by
          change ∑ j:Fin (n+2),(-1:R) ^ j.1*extU η _ =
           ∑ j:Fin (n+2),(-1:R) ^ j.1*η (z8 j d)
          apply fC rfl;intro j _
          rw[extU_eq η _ (wa hUV' j)];rfl
         rw[h1,h2,show a.1 d=(z5 R n ↥(U∩V) η) d from (cSA hη d).symm,sSf]
       · rfl
      rw[hβ0,mZ0]
     rw[qL]
     split_ifs with hUσ
     · symm
       have hUVσ:range J.1⊆U∩V:=λ y hy=>⟨hUσ hy,hVσ hy⟩
       let d:SS (n+2) ↥(U∩V):=
        ⟨λ t=>⟨J.1 t,hUVσ ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk _⟩
       have heq:a4 R cU (n+1) (extU a.1) J=(z5 R (n+1) ↥(U∩V) a.1) d:= by
        change ∑ j:Fin (n+3),(-1:R) ^ j.1*extU a.1 _ =
         ∑ j:Fin (n+3),(-1:R) ^ j.1*a.1 (z8 j d)
        apply fC rfl;intro j _
        rw[extU_eq a.1 _ (wa hUVσ j)];rfl
       rw[heq,show z5 R (n+1) ↥(U∩V) a.1=0 from a.property.2];rfl
     · rfl
   · have hUσ:range J.1⊆U:=hb
     change ∑ i:Fin (n+3),(-1:R) ^ i.1*c ⟨z8 i J.1,c1 i J⟩ =
      if range J.1⊆U then a4 R cU (n+1) (extU a.1) J else 0
     rw[if_pos hUσ]
     have heq:∑ i:Fin (n+3),(-1:R) ^ i.1*c ⟨z8 i J.1,c1 i J⟩ =
      (a4 R cU (n+1) (extU a.1-a4 R cU n (extU η))) J:= by
      change _=∑ i:Fin (n+3),(-1:R) ^ i.1*_;apply fC rfl;intro i _
      have hfi:range (z8 i J.1)⊆U:=wa hUσ i;change (-1:R) ^ i.1*(if range (z8 i J.1)⊆U then _ else 0)=_;rw[if_pos hfi];rfl
     rw[heq,mSb,
      show a4 R cU (n+1) (a4 R cU n (extU η))=0 from
       cA (λ g=>g (extU η)) (un R cU n),sZ0]))
lemma i0 (R:Type*)[CR R] (n:ℕ) {X:Type*}[TS X]
 (U V:Set X) (hU:Ip U) (hV:Ip V) (hUV:U∪V=univ)
 (a:RC R n ↥(U∩V) ∅) (hψ:wB R n U V hU hV hUV a=0) :
 ∃ p:RC R n ↥U ∅ × RC R n ↥V ∅,e5 R n U V p=a:= by
 let cU:=zJ U V
 have tt:∀ b:Bool,Ip (cU b):=λ b=> by cases b <;> [exact hV;exact hU]
 have hcov:∀ x:X,∃ b:Bool,x∈cU b:=λ x=> by
  have:x∈U∪V:= by rw[hUV];trivial
  rcases this with hx|hx <;> [exact ⟨true,hx⟩;exact ⟨false,hx⟩]
 refine inductionOn' a (λ c hc=>?_) hψ
 have hc':(vB R cU tt hcov (n+1)) (wB R n U V hU hV hUV (mk'' c))=0:= by rw[hc,mZ]
 rw[show (vB R cU tt hcov (n+1)) (wB R n U V hU hV hUV (mk'' c)) =
  zD _ from (vB R cU tt hcov (n+1)).apply_symm_apply _] at hc'
 change zD _=0 at hc';rw[sQz] at hc';obtain ⟨d,hβ⟩:=hc'
 let extU:b2 cU n->R:=λ J=>
  if h:range J.1⊆U∩V then
   c.1 ⟨λ t=>⟨J.1 t,h ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk _⟩
  else 0
 have hβ_eq:∀ J:b2 cU (n+1),
  a4 R cU n d J=if range J.1⊆U then a4 R cU n extU J else 0:=
  λ J=>cSA hβ J
 let aU:SS n ↥U->R:=λ J=>
  extU ⟨(iM:C(↥U,X)).comp J,⟨true,by rintro _ ⟨t,rfl⟩;exact (J t).2⟩⟩ -
  d ⟨(iM:C(↥U,X)).comp J,⟨true,by rintro _ ⟨t,rfl⟩;exact (J t).2⟩⟩
 let aV:SS n ↥V->R:=λ J=>
  -d ⟨(iM:C(↥V,X)).comp J,⟨false,by rintro _ ⟨t,rfl⟩;exact (J t).2⟩⟩
 have haU_ker:z5 R n ↥U aU=0:= by
  ext J
  let σX:b2 cU (n+1):=
   ⟨(iM:C(↥U,X)).comp J,⟨true,by rintro _ ⟨t,rfl⟩;exact (J t).2⟩⟩
  have hUσ:range σX.1⊆U:= by rintro _ ⟨t,rfl⟩;exact (J t).2
  have kF:=hβ_eq σX;rw[if_pos hUσ] at kF;change (a4 R cU n (extU-d)) σX=0;rw[mSb];change (a4 R cU n extU) σX-(a4 R cU n d) σX=0;rw[kF,sSf]
 have haV_ker:z5 R n ↥V aV=0:= by
  ext J
  let σX:b2 cU (n+1):=
   ⟨(iM:C(↥V,X)).comp J,⟨false,by rintro _ ⟨t,rfl⟩;exact (J t).2⟩⟩
  have hVσ:range σX.1⊆V:= by rintro _ ⟨t,rfl⟩;exact (J t).2
  have h0:a4 R cU n d σX=0:= by
   rw[hβ_eq σX];split_ifs with hUσ
   · have hUVσ:range σX.1⊆U∩V:=λ y hy=>⟨hUσ hy,hVσ hy⟩
     let e:SS (n+1) ↥(U∩V):=⟨λ t=>⟨σX.1 t,hUVσ ⟨t,rfl⟩⟩,σX.1.continuous.subtype_mk _⟩
     have heq:a4 R cU n extU σX=(z5 R n ↥(U∩V) c.1) e:= by
      change ∑ j:Fin (n+2),(-1:R) ^ j.1*extU _ =
       ∑ j:Fin (n+2),(-1:R) ^ j.1*c.1 (z8 j e)
      apply fC rfl;intro j _
      have hfj:=wa hUVσ j;exact cA ((-1:R) ^ j.1*·) (dif_pos hfj)
     rw[heq,show z5 R n ↥(U∩V) c.1=0 from c.2.2];rfl
   · rfl
  change (a4 R cU n (-d)) σX=0;rw[map_neg];change -(a4 R cU n d σX)=0;rw[h0,nZ]
 refine ⟨(zD ⟨aU,⟨λ _ h=>False.elim (h ⟨sV 0,rfl⟩),haU_ker⟩⟩,
  zD ⟨aV,⟨λ _ h=>False.elim (h ⟨sV 0,rfl⟩),haV_ker⟩⟩),?_⟩
 change zD _=zD _;congr 1;apply zN;ext J;let σX:SS n X:=(iM:C(↥(U∩V),X)).comp J
 have hmem:range σX⊆U∩V:= by rintro _ ⟨t,rfl⟩;exact (J t).2
 change (extU ⟨σX,⟨true,λ y hy=>(hmem hy).1⟩⟩-d ⟨σX,⟨true,λ y hy=>(hmem hy).1⟩⟩) +
  -(-d ⟨σX,⟨false,λ y hy=>(hmem hy).2⟩⟩)=c.1 J
 have hβ_eq':d ⟨σX,⟨true,λ y hy=>(hmem hy).1⟩⟩=d ⟨σX,⟨false,λ y hy=>(hmem hy).2⟩⟩:=rfl;rw[hβ_eq'];ring_nf;exact dif_pos hmem
lemma n0 (R:Type*)[CR R] (n:ℕ) {X:Type*}[TS X]
 (U V:Set X) (hU:Ip U) (hV:Ip V) (hUV:U∪V=univ)
 (α:RC R (n+1) X ∅) (hα:vn R (n+1) U V α=0) :
 ∃ a:RC R n ↥(U∩V) ∅,wB R n U V hU hV hUV a=α:= by
 let cU:=zJ U V
 have tt:∀ b:Bool,Ip (cU b):=λ b=> by cases b <;> [exact hV;exact hU]
 have hcov:∀ x:X,∃ b:Bool,x∈cU b:=λ x=> by
  have:x∈U∪V:= by rw[hUV];trivial
  rcases this with hx|hx <;> [exact ⟨true,hx⟩;exact ⟨false,hx⟩]
 refine inductionOn' α (λ φ hφ=>?_) hα
 have h1:d0 R (n+1) X U (mk'' φ)=0:=cA Prod.fst hφ;have h2:d0 R (n+1) X V (mk'' φ)=0:=cA Prod.snd hφ;change zD _=0 at h1 h2;rw[sQz] at h1 h2;obtain ⟨ηU,_,hηU⟩:=h1;obtain ⟨ηV,_,hηV⟩:=h2;let iUV_U:C(↥(U∩V),↥U):=⟨λ x=>⟨x.1,x.2.1⟩,csv.subtype_mk _⟩;let iUV_V:C(↥(U∩V),↥V):=⟨λ x=>⟨x.1,x.2.2⟩,csv.subtype_mk _⟩;let a:SS n ↥(U∩V)->R:=yQ R n iUV_U ηU-yQ R n iUV_V ηV
 have hψ_ker:z5 R n ↥(U∩V) a=0:= by
  rw[mSb];have hU':=cA (λ g=>g ηU) (vH R n iUV_U);have hV':=cA (λ g=>g ηV) (vH R n iUV_V);simp only[LinearMap.comp_apply] at hU' hV'
  rw[hU',hV',show z5 R n ↥U ηU=yQ R (n+1) iM φ.1 from hηU,
   show z5 R n ↥V ηV=yQ R (n+1) iM φ.1 from hηV]
  ext J;exact sSf (φ.1 _)
 let ψK:↥(yB R n ↥(U∩V) ∅):=⟨a,⟨λ J h=>False.elim (h ⟨sV 0,rfl⟩),hψ_ker⟩⟩;refine ⟨zD ψK,?_⟩
 apply (vB R cU tt hcov (n+1)).injective
 change (vB R cU tt hcov (n+1)) ((vB R cU tt hcov (n+1)).symm _)=_;rw[(vB R cU tt hcov (n+1)).apply_symm_apply];change zD _=zD _;rw[sQe]
 let extU:b2 cU n->R:=λ J=>
  if h:range J.1⊆U∩V then
   a ⟨λ t=>⟨J.1 t,h ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk _⟩
  else 0
 have jv:∀ (J:b2 cU n),¬ range J.1⊆U->∀ t:z7 n,J.1 t∈V:=
  λ J h t=> by
   rcases J.2 with ⟨c,hc⟩;cases c
   · exact hc ⟨t,rfl⟩
   · exact absurd hc h
 let d:b2 cU n->R:=λ J=>
  if h:range J.1⊆U then
   extU J - ηU ⟨λ t=>⟨J.1 t,h ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk (λ t=>h ⟨t,rfl⟩)⟩
  else
   -ηV ⟨λ t=>⟨J.1 t,jv J h t⟩,J.1.continuous.subtype_mk (jv J h)⟩
 have hβ_face_U:∀ (e:b2 cU n) (hU':range e.1⊆U),
  d e=extU e - ηU ⟨λ t=>⟨e.1 t,hU' ⟨t,rfl⟩⟩,e.1.continuous.subtype_mk _⟩:=
  λ e hU'=> by dsimp only[d];rw[dif_pos hU']
 have hβ_face_notU:∀ (e:b2 cU n) (hU':¬ range e.1⊆U) (hV':range e.1⊆V),
  d e=-ηV ⟨λ t=>⟨e.1 t,hV' ⟨t,rfl⟩⟩,e.1.continuous.subtype_mk _⟩:=
  λ e hU' _=> by dsimp only[d];rw[dif_neg hU']
 refine ⟨d,?_⟩
 ext J;rcases J.2 with ⟨b,hb⟩;cases b
 · have hVσ:range J.1⊆V:=hb
   let σV:SS (n+1) ↥V:=⟨λ t=>⟨J.1 t,hVσ ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk _⟩
   have hβ_face:∀ i:Fin (n+2),d ⟨z8 i J.1,c1 i J⟩=-ηV (z8 i σV):= by
    intro i
    by_cases hU':range (z8 i J.1)⊆U
    · rw[hβ_face_U _ hU']
      have hUV':range (z8 i J.1)⊆U∩V:=λ y hy=>⟨hU' hy,hVσ (by
       obtain ⟨t,rfl⟩:=hy;exact ⟨zn i t,rfl⟩)⟩
      have h1:extU ⟨z8 i J.1,c1 i J⟩ =
       ηU ⟨λ t=>⟨z8 i J.1 t,hU' ⟨t,rfl⟩⟩,(z8 i J.1).continuous.subtype_mk _⟩ -
       ηV (z8 i σV):=dif_pos hUV'
      rw[h1];ring
    · exact hβ_face_notU _ hU' (wa hVσ i)
   have ji:a4 R cU n d J=-(z5 R n ↥V ηV) σV:= by
    change ∑ i:Fin (n+2),(-1:R) ^ i.1*d ⟨z8 i J.1,c1 i J⟩ =
     -(∑ i:Fin (n+2),(-1:R) ^ i.1*ηV (z8 i σV))
    rw[<- Finset.sum_neg_distrib];apply fC rfl;intro i _
    rw[hβ_face i];ring
   change a4 R cU n d J =
    (if range J.1⊆U then a4 R cU n extU J else 0) - φ.1 J.1
   rw[ji,show (z5 R n ↥V ηV) σV=φ.1 J.1 from cSA hηV σV]
   split_ifs with hUσ
   · have hUVσ:range J.1⊆U∩V:=λ y hy=>⟨hUσ hy,hVσ hy⟩
     let e:SS (n+1) ↥(U∩V):=⟨λ t=>⟨J.1 t,hUVσ ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk _⟩
     have heq:a4 R cU n extU J=(z5 R n ↥(U∩V) a) e:= by
      change ∑ j:Fin (n+2),(-1:R) ^ j.1*extU _ =
       ∑ j:Fin (n+2),(-1:R) ^ j.1*a (z8 j e)
      apply fC rfl;intro j _
      exact cA ((-1:R) ^ j.1*·) (dif_pos (wa hUVσ j))
     rw[heq,show z5 R n ↥(U∩V) a=0 from hψ_ker];simp
   · simp
 · have hUσ:range J.1⊆U:=hb
   let σU:SS (n+1) ↥U:=⟨λ t=>⟨J.1 t,hUσ ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk _⟩
   have ji:a4 R cU n d J=a4 R cU n extU J-(z5 R n ↥U ηU) σU:= by
    change ∑ i:Fin (n+2),(-1:R) ^ i.1*d ⟨z8 i J.1,c1 i J⟩ =
     ∑ i:Fin (n+2),(-1:R) ^ i.1*extU _ -
     ∑ i:Fin (n+2),(-1:R) ^ i.1*ηU (z8 i σU)
    rw[<- Finset.sum_sub_distrib];apply fC rfl;intro i _
    rw[hβ_face_U _ (wa hUσ i)];ring_nf;rfl
   change a4 R cU n d J =
    (if range J.1⊆U then a4 R cU n extU J else 0) - φ.1 J.1
   rw[ji,show (z5 R n ↥U ηU) σU=φ.1 J.1 from cSA hηU σU,if_pos hUσ]
lemma yK (R:Type*)[CR R] (n:ℕ) {X:Type*}[TS X]
 (U V:Set X) (hU:Ip U) (hV:Ip V) (hUV:U∪V=univ)
 (α:SH R (n+1) X) :
 y4 R n U V (xe R n U V hU hV hUV α)=0:= by
 let cU:=zJ U V
 have tt:∀ b:Bool,Ip (cU b):=λ b=> by cases b <;> [exact hV;exact hU]
 have hcov:∀ x:X,∃ b:Bool,x∈cU b:=λ x=> by
  have:x∈U∪V:= by rw[hUV];trivial
  rcases this with hx|hx <;> [exact ⟨true,hx⟩;exact ⟨false,hx⟩]
 refine inductionOn' α λ z=>?_
 let wU:=zj U (zM R cU tt hcov (n+1) z.1);let wV:=zM R cU tt hcov (n+1) z.1-wU;have kE:wU∈sc R (n+1) X U:=zx U _
 have kK:wV∈sc R (n+1) X V:=
  ye (yF cU tt hcov (n+1) z.1)
 have kR:sB R n X wU=-sB R n X wV:= by
  have kd:sB R n X (zM R cU tt hcov (n+1) z.1)=0:= by rw[yt,show sB R n X z.1=0 from z.2,mZ]
  have:=cA (sB R n X) (show wU=zM R cU tt hcov (n+1) z.1-wV by dsimp[wV];abel)
  rw[this,mSb,kd,zero_sub]
 have tx:sB R n X wU∈sc R n X (U∩V):= by rw[<- wp];refine ⟨ys kE,?_⟩;rw[kR];exact sN _ (ys kK)
 apply Prod.ext
 · change zD _=0
   rw[sQz];refine ⟨zY wU kE,xJ ?_⟩
   have hbn:=cA (λ g=>g (zY wU kE))
    (x9 R n (iM:C(↥U,X)))
   simp only[LinearMap.comp_apply] at hbn;rw[<- hbn,y1 wU kE];have hcompU:sM R n (iM:C(↥U,X))
    (sM R n ⟨λ x:↥(U∩V)=>⟨x.1,x.2.1⟩,csv.subtype_mk _⟩
     (zY (sB R n X wU) tx))=sB R n X wU:= by
    rw[<- lC,<- yR];exact y1 (sB R n X wU) tx
   exact hcompU.symm
 · change -(zD _:SH R n ↥V)=0
   rw[neg_eq_zero,sQz];refine ⟨-zY wV kK,xJ ?_⟩
   have hbn:=cA (λ g=>g (-zY wV kK))
    (x9 R n (iM:C(↥V,X)))
   simp only[LinearMap.comp_apply] at hbn;rw[<- hbn,map_neg,y1 wV kK,map_neg (sB R n X)];have hcompV:sM R n (iM:C(↥V,X))
    (sM R n ⟨λ x:↥(U∩V)=>⟨x.1,x.2.2⟩,csv.subtype_mk _⟩
     (zY (sB R n X wU) tx))=sB R n X wU:= by
    rw[<- lC,<- yR];exact y1 (sB R n X wU) tx
   exact (by rw[hcompV,kR] :
    sM R n (iM:C(↥V,X))
     (sM R n ⟨λ x:↥(U∩V)=>⟨x.1,x.2.2⟩,csv.subtype_mk _⟩
      (zY (sB R n X wU) tx))=-sB R n X wV).symm
lemma i1 (R:Type*)[CR R] (n:ℕ) {X:Type*}[TS X]
 (U V:Set X) (hU:Ip U) (hV:Ip V) (hUV:U∪V=univ)
 (p:RC R n ↥U ∅ × RC R n ↥V ∅) :
 wB R n U V hU hV hUV (e5 R n U V p)=0:= by
 let cU:=zJ U V
 have tt:∀ b:Bool,Ip (cU b):=λ b=> by cases b <;> [exact hV;exact hU]
 have hcov:∀ x:X,∃ b:Bool,x∈cU b:=λ x=> by
  have:x∈U∪V:= by rw[hUV];trivial
  rcases this with hx|hx <;> [exact ⟨true,hx⟩;exact ⟨false,hx⟩]
 rcases p with ⟨αU,αV⟩;refine inductionOn' αU λ a=>?_
 refine inductionOn' αV λ b=>?_
 apply (vB R cU tt hcov (n+1)).injective
 rw[mZ];change (vB R cU tt hcov (n+1)) ((vB R cU tt hcov (n+1)).symm _)=0;rw[(vB R cU tt hcov (n+1)).apply_symm_apply];change zD _=0;rw[sQz]
 have jv:∀ (d:b2 cU n),¬ range d.1⊆U->∀ t,d.1 t∈V:=
  λ d hU' t=> by
   rcases d.property with ⟨c,hc⟩;cases c
   · exact hc ⟨t,rfl⟩
   · exact absurd hc hU'
 let γ:b2 cU n->R:=λ J=>
  if hU':range J.1⊆U then
   (if hUV':range J.1⊆U∩V then
    a.1 ⟨λ t=>⟨J.1 t,(hUV' ⟨t,rfl⟩).1⟩,J.1.continuous.subtype_mk _⟩ -
    b.1 ⟨λ t=>⟨J.1 t,(hUV' ⟨t,rfl⟩).2⟩,J.1.continuous.subtype_mk _⟩
   else 0) -
   a.1 ⟨λ t=>⟨J.1 t,hU' ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk _⟩
  else
   -b.1 ⟨λ t=>⟨J.1 t,jv J hU' t⟩,J.1.continuous.subtype_mk (jv J hU')⟩
 refine ⟨γ,?_⟩
 ext J;rcases J.2 with ⟨c,hc⟩;cases c
 · have hVσ:range J.1⊆V:=hc
   let σV:SS (n+1) ↥V:=⟨λ t=>⟨J.1 t,hVσ ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk _⟩
   have hγ_face:∀ i:Fin (n+2),γ ⟨z8 i J.1,c1 i J⟩=-b.1 (z8 i σV):= by
    intro i;dsimp only[γ]
    split_ifs with hU' hUV'
    · change (a.1 _-b.1 (z8 i σV))-a.1 _=-b.1 (z8 i σV)
      ring
    · exact absurd (λ y hy=>⟨hU' hy,hVσ (by obtain ⟨t,rfl⟩:=hy;exact ⟨zn i t,rfl⟩)⟩) hUV'
    · rfl
   have qL:a4 R cU n γ J=-(z5 R n ↥V b.1) σV:= by
    change ∑ i:Fin (n+2),(-1:R) ^ i.1*γ ⟨z8 i J.1,c1 i J⟩ =
     -(∑ i:Fin (n+2),(-1:R) ^ i.1*b.1 (z8 i σV))
    rw[<- Finset.sum_neg_distrib];apply fC rfl;intro i _;rw[hγ_face i];ring
   change a4 R cU n γ J=if range J.1⊆U then a4 R cU n _ J else 0;rw[qL,show z5 R n ↥V b.1=0 from b.2.2];simp only[Pi.zero_apply,neg_zero]
   split_ifs with hUσ
   · symm
     have hUVσ:range J.1⊆U∩V:=λ y hy=>⟨hUσ hy,hVσ hy⟩;let τU:SS (n+1) ↥U:=⟨λ t=>⟨J.1 t,hUσ ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk _⟩;let τV:SS (n+1) ↥V:=⟨λ t=>⟨J.1 t,hVσ ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk _⟩
     have hsum_eq:∑ i:Fin (n+2),(-1:R) ^ i.1 *
      (if h:range (z8 i J.1)⊆U∩V then
       a.1 ⟨λ t=>⟨z8 i J.1 t,(h ⟨t,rfl⟩).1⟩,(z8 i J.1).continuous.subtype_mk _⟩ -
       b.1 ⟨λ t=>⟨z8 i J.1 t,(h ⟨t,rfl⟩).2⟩,(z8 i J.1).continuous.subtype_mk _⟩
      else 0) =
      (z5 R n ↥U a.1) τU-(z5 R n ↥V b.1) τV:= by
      change _=∑ i:Fin (n+2),(-1:R) ^ i.1*a.1 (z8 i τU) -
       ∑ i:Fin (n+2),(-1:R) ^ i.1*b.1 (z8 i τV)
      rw[<- Finset.sum_sub_distrib];apply fC rfl;intro i _
      rw[dif_pos (wa hUVσ i)]
      change (-1:R) ^ i.1*(a.1 (z8 i τU)-b.1 (z8 i τV)) =
       (-1:R) ^ i.1*a.1 (z8 i τU)-(-1:R) ^ i.1*b.1 (z8 i τV)
      ring
     change ∑ i:Fin (n+2),(-1:R) ^ i.1 *
      (if h:range (z8 i J.1)⊆U∩V then _ else 0)=0
     trans ∑ i:Fin (n+2),(-1:R) ^ i.1 *
      (a.1 (z8 i τU)-b.1 (z8 i τV))
     · apply fC rfl;intro i _
       dsimp only;rw[dif_pos (wa hUVσ i)]
       change (-1:R) ^ i.1*(a.1 (z8 i τU)+-(b.1 (z8 i τV))) =
        (-1:R) ^ i.1*(a.1 (z8 i τU)-b.1 (z8 i τV))
       ring
     · have heq:∑ i:Fin (n+2),(-1:R) ^ i.1*(a.1 (z8 i τU)-b.1 (z8 i τV)) =
        (z5 R n ↥U a.1) τU-(z5 R n ↥V b.1) τV:= by
        change _=∑ i:Fin (n+2),(-1:R) ^ i.1*a.1 (z8 i τU) -
         ∑ i:Fin (n+2),(-1:R) ^ i.1*b.1 (z8 i τV)
        rw[<- Finset.sum_sub_distrib];apply fC rfl;intro i _;ring
       rw[heq,show z5 R n ↥U a.1=0 from a.2.2,
        show z5 R n ↥V b.1=0 from b.2.2];simp
   · rfl
 · have hUσ:range J.1⊆U:=hc
   let σU:SS (n+1) ↥U:=⟨λ t=>⟨J.1 t,hUσ ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk _⟩
   let extUV:b2 cU n->R:=λ d=>
    if h:range d.1⊆U∩V then
     a.1 ⟨λ t=>⟨d.1 t,(h ⟨t,rfl⟩).1⟩,d.1.continuous.subtype_mk _⟩ +
     -(b.1 ⟨λ t=>⟨d.1 t,(h ⟨t,rfl⟩).2⟩,d.1.continuous.subtype_mk _⟩)
    else 0
   have qL:a4 R cU n γ J=a4 R cU n extUV J-(z5 R n ↥U a.1) σU:= by
    change ∑ i:Fin (n+2),(-1:R) ^ i.1*γ ⟨z8 i J.1,c1 i J⟩ =
     ∑ i:Fin (n+2),(-1:R) ^ i.1*extUV ⟨z8 i J.1,c1 i J⟩ -
     ∑ i:Fin (n+2),(-1:R) ^ i.1*a.1 (z8 i σU)
    rw[<- Finset.sum_sub_distrib];apply fC rfl;intro i _
    have hfi:range (z8 i J.1)⊆U:=wa hUσ i
    have kl:γ ⟨z8 i J.1,c1 i J⟩ =
     extUV ⟨z8 i J.1,c1 i J⟩-a.1 (z8 i σU):= by
     dsimp only[γ,extUV];rw[dif_pos hfi]
     by_cases hUV':range (z8 i J.1)⊆U∩V
     · rw[dif_pos hUV',dif_pos hUV']
       change (a.1 (z8 i σU)-b.1 _)-a.1 (z8 i σU) =
        (a.1 (z8 i σU)+-b.1 _)-a.1 (z8 i σU);ring
     · rw[dif_neg hUV',dif_neg hUV'];rfl
    rw[kl];ring
   change a4 R cU n γ J =
    if range J.1⊆U then a4 R cU n extUV J else 0
   rw[if_pos hUσ,qL,show z5 R n ↥U a.1=0 from a.2.2];simp
def y3 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X):RC R n X A →ₗ[R] RH R n X A →ₗ[R] R:=
 Submodule.liftQ _
  { toFun:=λ φ=>
     Submodule.liftQ _
      { toFun:=λ z=>z4 R n φ.1 z.1
        map_add':=λ z₁ z₂=>wW φ.1 z₁.1 z₂.1
        map_smul':=λ r z=>wt φ.1 r z.1 }
      (by
       intro z hz;obtain ⟨w,a,ha,hwa⟩:=mem_rIm_iff.mp hz;change z4 R n φ.1 z.1=0
       rw[show z.1=sB R n X w+a from hwa,wW,
        uG φ.property.1 ha,aZ,
        <- v0,show z5 R n X φ.1=0 from φ.property.2,q_36])
    map_add':=λ φ₁ φ₂=> by
     apply lE;intro c;refine inductionOn' c λ z=>?_
     exact zc φ₁.1 φ₂.1 z.1
    map_smul':=λ r φ=> by
     apply lE;intro c;refine inductionOn' c λ z=>?_
     exact zZ r φ.1 z.1 }
  (by
   intro φ hφ;apply lE;intro c;refine inductionOn' c λ z=>?_
   change z4 R n φ.1 z.1=0
   cases n with
   | zero=>rw[show φ.1=0 from hφ,q_36]
   | succ n=>
    obtain ⟨η,hη,heq⟩:=hφ
    rw[show φ.1=z5 R n X η from heq.symm,v0];exact uG hη z.2)
def c5 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X] :
 RC R n X ∅ →ₗ[R] SH R n X →ₗ[R] R:=
 { toFun:=λ φ=>(y3 R n X ∅ φ).comp (f4 R n X ∅)
   map_add':=λ φ₁ φ₂=> by apply lE;intro α;simp[map_add]
   map_smul':=λ r φ=> by apply lE;intro α;simp[map_smul] }
lemma ul (R:Type*)[CR R] (n:ℕ) {X:Type*}[TS X]
 (U V:Set X) (hU:Ip U) (hV:Ip V) (hUV:U∪V=univ)
 (d:RC R n ↥(U∩V) ∅) (α:SH R (n+1) X) :
 c5 R (n+1) X (wB R n U V hU hV hUV d) α =
  c5 R n ↥(U∩V) d (xe R n U V hU hV hUV α):= by
 let cU:=zJ U V
 have tt:∀ b:Bool,Ip (cU b):=λ b=> by cases b <;> [exact hV;exact hU]
 have hcov:∀ x:X,∃ b:Bool,x∈cU b:=λ x=> by
  have:x∈U∪V:= by rw[hUV];trivial
  rcases this with hx|hx <;> [exact ⟨true,hx⟩;exact ⟨false,hx⟩]
 refine inductionOn' d λ c=>?_
 refine inductionOn' α λ z=>?_
 let ρz:=zM R cU tt hcov (n+1) z.1
 have hρz_ker:ρz∈y2 R (n+1) X:= by
  change sB R n X ρz=0;rw[yt,show sB R n X z.1=0 from z.2,mZ]
 have hrho_eq:(zD ⟨ρz,hρz_ker⟩:SH R (n+1) X) =
  zD z:= by
  rw[sQe];refine ⟨-sD R cU tt hcov (n+1) z.1,?_⟩
  have jA:=f2 R cU tt hcov n z.1;rw[show sB R n X z.1=0 from z.2,mZ,aZ] at jA;change sB R (n+1) X (-sD R cU tt hcov (n+1) z.1)=ρz-z.1;rw[map_neg,jA];abel
 let wU:=zj U ρz;let wV:=ρz-wU;have kE:wU∈sc R (n+1) X U:=zx U ρz
 have kK:wV∈sc R (n+1) X V:=
  ye (yF cU tt hcov (n+1) z.1)
 have tx:sB R n X wU∈sc R n X (U∩V):= by
  rw[<- wp];refine ⟨ys kE,?_⟩;have kd:sB R n X ρz=0:=hρz_ker
  have heq:sB R n X wU=-sB R n X wV:= by
   have:=cA (sB R n X) (show wU=ρz-wV by dsimp[wV];abel)
   rw[this,mSb,kd,zero_sub]
  rw[heq];exact sN _ (ys kK)
 let extU:b2 cU n->R:=λ J=>
  if h:range J.1⊆U∩V then
   c.1 ⟨λ t=>⟨J.1 t,h ⟨t,rfl⟩⟩,J.1.continuous.subtype_mk _⟩
  else 0
 let φS:b2 cU (n+1)->R:=λ J=>
  if range J.1⊆U then a4 R cU n extU J else 0
 have hlhs_congr:c5 R (n+1) X (wB R n U V hU hV hUV (mk'' c)) (mk'' z) =
  c5 R (n+1) X (wB R n U V hU hV hUV (mk'' c)) (zD ⟨ρz,hρz_ker⟩):=
  cA _ hrho_eq.symm
 rw[hlhs_congr];have hval_lhs:c5 R (n+1) X (wB R n U V hU hV hUV (mk'' c))
  (zD ⟨ρz,hρz_ker⟩) =
  z4 R (n+1) (λ J=>a3 R cU (n+1) φS (zM R cU tt hcov (n+1) (sG J))) ρz:=rfl
 have hval_rhs:c5 R n ↥(U∩V) (mk'' c) (xe R n U V hU hV hUV (mk'' z)) =
  z4 R n c.1 (zY (sB R n X wU) tx):=rfl
 rw[hval_lhs,hval_rhs]
 have hrho_lin:z4 R (n+1) (λ J=>a3 R cU (n+1) φS (zM R cU tt hcov (n+1) (sG J))) ρz =
  a3 R cU (n+1) φS ρz:= by
  have hsm:ρz∈yn R cU (n+1):=yF cU tt hcov (n+1) z.1;rw[z4,Finsupp.sum,a3,Finsupp.sum];apply fC rfl;intro J hσ
  have hsmσ:=uE hsm J hσ
  have hsgen_sm:sG (R:=R) J∈yn R cU (n+1):= by obtain ⟨b,hb⟩:=hsmσ;exact mIS b (xi hb)
  rw[xs cU tt hcov hsgen_sm,va _ _ hsmσ,dif_pos hsmσ]
 rw[hrho_lin,show ρz=wU+wV by dsimp[wV];abel,vN]
 have hwV_zero:a3 R cU (n+1) φS wV=0:= by
  rw[a3,Finsupp.sum];apply Finset.sum_eq_zero;intro J hσ;have hVσ:=(msI.mp kK) J hσ;rw[dif_pos ⟨false,hVσ⟩];dsimp only[φS];split_ifs with hUσ
  · have hUVσ:range J⊆U∩V:=λ y hy=>⟨hUσ hy,hVσ hy⟩
    let e:SS (n+1) ↥(U∩V):=⟨λ t=>⟨J t,hUVσ ⟨t,rfl⟩⟩,J.continuous.subtype_mk _⟩
    have heq:a4 R cU n extU ⟨J,⟨false,hVσ⟩⟩=(z5 R n ↥(U∩V) c.1) e:= by
     change ∑ j:Fin (n+2),(-1:R) ^ j.1*extU _ =
      ∑ j:Fin (n+2),(-1:R) ^ j.1*c.1 (z8 j e)
     apply fC rfl;intro j _
     exact cA ((-1:R) ^ j.1*·) (dif_pos (wa hUVσ j))
    rw[heq,show z5 R n ↥(U∩V) c.1=0 from c.2.2];simp
  · simp
 rw[hwV_zero,aZ];have hwU_sm:wU∈yn R cU (n+1):=mIS true kE
 have hwU_eq:a3 R cU (n+1) φS wU=a3 R cU (n+1) (a4 R cU n extU) wU:= by
  rw[a3,a3,Finsupp.sum,Finsupp.sum];apply fC rfl;intro J hσ
  have hUσ:=(msI.mp kE) J hσ;rw[dif_pos ⟨true,hUσ⟩,dif_pos ⟨true,hUσ⟩];dsimp only[φS];rw[if_pos hUσ]
 rw[hwU_eq,uo extU hwU_sm]
 have tx:sB R n X wU∈sc R n X (U∩V):= by
  rw[<- wp];refine ⟨ys kE,?_⟩
  have kd:sB R n X ρz=0:= by rw[yt,show sB R n X z.1=0 from z.2,mZ]
  have heq:sB R n X wU=-sB R n X wV:= by
   have:=cA (sB R n X) (show wU=ρz-wV by dsimp[wV];abel)
   rw[this,mSb,kd,zero_sub]
  rw[heq];exact sN _ (ys kK)
 let p:=zY (sB R n X wU) tx
 have hp_eq:sM R n (iM:C(↥(U∩V),X)) p=sB R n X wU:=
  y1 (sB R n X wU) tx
 have hcomp:∀ x:SC R n ↥(U∩V),
  a3 R cU n extU (sM R n (iM:C(↥(U∩V),X)) x) =
  z4 R n c.1 x:= by
  intro x;induction x using fIL with
  | zero=>simp[a3,z4]
  | add a b ha hb=>rw[mA1,vN,wW,ha,hb]
  | single J r=>
   rw[show Finsupp.single J r=r•sG J by simp[sG],mS1,vi,
    wt,sMg,xS]
   have hmem:range ((iM:C(↥(U∩V),X)).comp J)⊆U∩V:= by rintro _ ⟨t,rfl⟩;exact (J t).2
   rw[va extU _ ⟨true,λ y hy=>(hmem hy).1⟩];exact cA (r*·) (dif_pos hmem)
 change a3 R cU n extU (sB R n X wU)=z4 R n c.1 p;rw[<- hp_eq];exact hcomp p
lemma n1 (R:Type*)[CR R] (n:ℕ) (X:Type*)[TS X]
 (A:Set X) (a:RC R n ↥A ∅) (α:RH R (n+1) X A) :
 y3 R (n+1) X A (d3 R n X A a) α =
  c5 R n ↥A a (rC R n X A α):= by
 refine inductionOn' a λ c=>?_
 refine inductionOn' α λ z=>?_
 change z4 R (n+1) (z5 R n X (yO c.1)) z.1 =
  z4 R n c.1 (zY (sB R n X z.1) z.2)
 rw[v0]
 have hcomp:∀ x:SC R n ↥A,
  z4 R n (yO c.1) (sM R n (iM:C(↥A,X)) x) =
  z4 R n c.1 x:=λ x=> by
  rw[vR,ut]
 have hp:=hcomp (zY (sB R n X z.1) z.2)
 rwa [y1 (sB R n X z.1) z.2] at hp
lemma vf (x:zX 0):x.1 0=1\/x.1 0=-1:= by
 have h:=c6 x;rw[EuclideanSpace.norm_eq] at h;simp only[Real.norm_eq_abs,sq_abs] at h
 have hsq:(x.1 0) ^ 2=1:= by have:=cA (· ^ 2) h;simpa [Real.sq_sqrt (sq_nonneg _)] using this
 exact sq_eq_one_iff.mp hsq
lemma xh {k:ℕ} (J:SS k (zX 0)) (s t:z7 k):J s=J t:= by
 have hne:∀ u:z7 k,(J u).1 0 ≠ 0:=λ u h0=> by
  rcases vf (J u) with h|h <;> linarith
 have qd:Continuous (λ u:z7 k=>(J u).1 0):=
  (PiLp.continuous_apply 2 _ 0).comp (csv.comp J.continuous)
 have hopen_pos:Ip ((λ u:z7 k=>(J u).1 0) ⁻¹' Set.Ioi 0):=
  isOpen_Ioi.preimage qd
 have hopen_neg:Ip ((λ u:z7 k=>(J u).1 0) ⁻¹' Set.Iio 0):=
  isOpen_Iio.preimage qd
 have hcompl:((λ u:z7 k=>(J u).1 0) ⁻¹' Set.Ioi 0)ᶜ =
  ((λ u:z7 k=>(J u).1 0) ⁻¹' Set.Iio 0):= by
  ext u;simp only[Set.mem_compl_iff,mem_preimage,Set.mem_Ioi,Set.mem_Iio,not_lt];exact ⟨λ h=>lt_of_le_of_ne h (hne u),le_of_lt⟩
 have ja:IsClopen ((λ u:z7 k=>(J u).1 0) ⁻¹' Set.Ioi 0):=
  ⟨isOpen_compl_iff.mp (hcompl ▸ hopen_neg),hopen_pos⟩
 have ka:ConnectedSpace (z7 k):= by
  have hconv:Convex ℝ (stdSimplex ℝ (Fin (k+1))):=convex_stdSimplex ℝ (Fin (k+1));exact isConnected_iff_connectedSpace.mp (hconv.isConnected ⟨sV 0,(sV 0).2⟩)
 have hsame:(0 < (J s).1 0)<->(0 < (J t).1 0):= by
  rcases isClopen_iff.mp ja with hemp|huniv
  · constructor <;> intro h <;> exact ((Set.eq_empty_iff_forall_notMem.mp hemp _) h).elim
  · constructor <;> intro _ <;> exact Set.eq_univ_iff_forall.mp huniv _
 apply zN;ext i;fin_cases i
 change (J s).1 0=(J t).1 0;rcases vf (J s) with hs|hs <;> rcases vf (J t) with ht|ht
 · rw[hs,ht]
 · exfalso;have:=hsame.mp (by rw[hs];norm_num);rw[ht] at this;norm_num at this
 · exfalso;have:=hsame.mpr (by rw[ht];norm_num);rw[hs] at this;norm_num at this
 · rw[hs,ht]
def s0Pos:zX 0:=
 ⟨PiLp.single 2 (0:Fin 1) 1,by rw[Metric.mem_sphere,dist_zero_right,PiLp.norm_single];norm_num⟩
def s0Neg:zX 0:=
 ⟨PiLp.single 2 (0:Fin 1) (-1),by rw[Metric.mem_sphere,dist_zero_right,PiLp.norm_single];norm_num⟩
lemma vh (x:zX 0):x=s0Pos\/x=s0Neg:= by
 rcases vf x with h|h
 · left;apply zN;ext i;fin_cases i;simp[s0Pos,h]
 · right;apply zN;ext i;fin_cases i;simp[s0Neg,h]
def c2 (R:Type*)[CR R]:SH R 0 (zX 0) ≃ₗ[R] R × R:= by
 let augP:SC R 0 (zX 0) →ₗ[R] R:=
  fLC R λ J=>if 0 < (J (sV 0)).1 0 then 1 else 0
 let augN:SC R 0 (zX 0) →ₗ[R] R:=
  fLC R λ J=>if 0 < (J (sV 0)).1 0 then 0 else 1
 let cP:SS 0 (zX 0):=cCt (z7 0) s0Pos;let cN:SS 0 (zX 0):=cCt (z7 0) s0Neg
 have hface_same:∀ (J:SS 1 (zX 0)) (i:Fin 2),
  (0 < (z8 i J (sV 0)).1 0)<->(0 < (J (sV 0)).1 0):=λ J i=> by
  change (0 < (J (zn i (sV 0))).1 0)<->(0 < (J (sV 0)).1 0);rw[xh J (zn i (sV 0)) (sV 0)]
 let toFun:SH R 0 (zX 0) →ₗ[R] R × R:=
  Submodule.liftQ _ ((LinearMap.prod augP augN).comp (y2 R 0 (zX 0)).subtype) (by
   intro z hz;obtain ⟨w,hw⟩:=hz;change (augP z.1,augN z.1)=(0,0);rw[show z.1=sB R 0 (zX 0) w from hw.symm]
   have hzeroP:(augP.comp (sB R 0 (zX 0)))=0:= by
    apply xt;intro J
    change augP (sB R 0 (zX 0) (sG J))=0;rw[sBg,Fin.sum_univ_two];simp[augP,sG,hface_same J 0,hface_same J 1]
   have hzeroN:(augN.comp (sB R 0 (zX 0)))=0:= by
    apply xt;intro J
    change augN (sB R 0 (zX 0) (sG J))=0;rw[sBg,Fin.sum_univ_two];simp[augN,sG,hface_same J 0,hface_same J 1]
   exact Prod.ext (cA (λ f=>f w) hzeroP) (cA (λ f=>f w) hzeroN))
 let invFun:R × R →ₗ[R] SH R 0 (zX 0):=
  { toFun:=λ ⟨p,q⟩=>wS (p•sG cP+q•sG cN) trivial
    map_add':=λ ⟨p1,q1⟩ ⟨p2,q2⟩=> by
     change zD _=zD _+zD _;rw[<- sQad];congr 1;apply zN
     change (p1+p2)•sG cP+(q1+q2)•sG cN =
      (p1•sG cP+q1•sG cN)+(p2•sG cP+q2•sG cN)
     simp only[add_smul];abel
    map_smul':=λ r ⟨p,q⟩=> by
     change zD _=r•zD _;rw[<- sQsm];congr 1;apply zN;change (r*p)•sG cP+(r*q)•sG cN=r•(p•sG cP+q•sG cN)
     simp only[smul_add,mul_smul] }
 refine lO toFun invFun ?_ ?_
 · apply lE;rintro ⟨p,q⟩
   have hpos:0 < s0Pos.1 0:= by simp[s0Pos]
   have hneg:¬ 0 < s0Neg.1 0:= by simp[s0Neg]
   apply Prod.ext
   · change augP (p•sG cP+q•sG cN)=p
     simp[augP,sG,cP,cN,hpos,hneg]
   · change augN (p•sG cP+q•sG cN)=q
     simp[augN,sG,cP,cN,hpos,hneg]
 · apply lE;intro c
   refine inductionOn' c λ z=>?_
   change zD _=zD _;rw[sQe]
   have heq:(augP z.1)•sG cP+(augN z.1)•sG cN=z.1:= by
    have hz:z.1=Finsupp.sum z.1 (λ J a=>a•sG J):= by simp[sG,Finsupp.sum_single]
    rw[hz,Finsupp.sum,mSm,mSm,fSm2,fSm2,<- fMA];apply fC rfl;intro J _
    rcases vh (J (sV 0)) with hp|hn
    · have hσ:J=cP:= by ext t;exact cA (λ y:zX 0=>y.1 _) ((xh J t (sV 0)).trans hp)
      have hpos:0 < s0Pos.1 0:= by simp[s0Pos]
      subst hσ;simp[augP,augN,sG,cP,hpos]
    · have hσ:J=cN:= by ext t;exact cA (λ y:zX 0=>y.1 _) ((xh J t (sV 0)).trans hn)
      have hneg:¬ 0 < s0Neg.1 0:= by simp[s0Neg]
      subst hσ;simp[augP,augN,sG,cN,hneg]
   change (augP z.1)•sG cP+(augN z.1)•sG cN-z.1∈wT R 0 (zX 0);rw[heq,sSf];exact sZ _
lemma tG (R:Type*)[CR R] (n:ℕ) :
 Sb (SH R (n+1) (zX 0)):= by
 let cP (k:ℕ):SS k (zX 0):=cCt (z7 k) s0Pos;let cN (k:ℕ):SS k (zX 0):=cCt (z7 k) s0Neg
 have tz:∀ {k:ℕ} (J:SS k (zX 0)),J=cP k\/J=cN k:=λ J=> by
  rcases vh (J (sV 0)) with hp|hn
  · left;ext t;exact cA (λ y:zX 0=>y.1 _) ((xh J t (sV 0)).trans hp)
  · right;ext t;exact cA (λ y:zX 0=>y.1 _) ((xh J t (sV 0)).trans hn)
 have hne:∀ k:ℕ,cP k ≠ cN k:=λ k h=> by
  have:=cA (λ f:SS k (zX 0)=>(f (sV 0)).1 0) h
  simp[cP,cN,s0Pos,s0Neg] at this;norm_num at this
 have kc:∀ {k:ℕ} (x:SC R k (zX 0)),
  x=(x (cP k))•sG (cP k)+(x (cN k))•sG (cN k):=λ {k} x=> by
  ext J;rcases tz J with rfl|rfl <;> simp[sG,hne k,(hne k).symm]
 have qI:∀ k:ℕ,sB R k (zX 0) (sG (cP (k+1))) =
  (if Even k then (0:R) else 1)•sG (cP k):=λ k=> by
  rw[sBg]
  have:∀ i:Fin (k+2),z8 i (cP (k+1))=cP k:=λ i=>rfl
  simp_rw[this];rw[<- fSm2,e3]
 have qJ:∀ k:ℕ,sB R k (zX 0) (sG (cN (k+1))) =
  (if Even k then (0:R) else 1)•sG (cN k):=λ k=> by
  rw[sBg]
  have:∀ i:Fin (k+2),z8 i (cN (k+1))=cN k:=λ i=>rfl
  simp_rw[this];rw[<- fSm2,e3]
 refine ⟨λ a b=>?_⟩
 refine inductionOn' a λ za=>?_
 refine inductionOn' b λ zb=>?_
 change zD _=zD _;rw[sQe]
 suffices h0:∀ z:↥(y2 R (n+1) (zX 0)),z.1∈wT R (n+1) (zX 0) from
  sSb _ (h0 za) (h0 zb)
 intro z
 by_cases hn:Even n
 · have hno:¬ Even (n+1):= by simpa [Nat.even_add_one] using hn
   refine ⟨(z.1 (cP (n+1)))•sG (cP (n+2))+(z.1 (cN (n+1)))•sG (cN (n+2)),?_⟩
   rw[mA1,mS1,mS1,qI (n+1),qJ (n+1),if_neg hno,oS,oS,<- kc z.1]
 · have hz:sB R n (zX 0) z.1=0:=z.2
   rw[kc z.1,mA1,mS1,mS1,qI n,qJ n,if_neg hn,oS,oS] at hz
   have h1:z.1 (cP (n+1))=0:= by have:=cA (λ x:SC R n (zX 0)=>x (cP n)) hz;simpa [sG,hne n,(hne n).symm] using this
   have h2:z.1 (cN (n+1))=0:= by have:=cA (λ x:SC R n (zX 0)=>x (cN n)) hz;simpa [sG,hne n,(hne n).symm] using this
   rw[kc z.1,h1,h2,zS,zS,aZ];exact sZ _
def c7 (R:Type*)[CR R]:RC R 0 (zX 0) ∅ ≃ₗ[R] R × R:= by
 let cP:SS 0 (zX 0):=cCt (z7 0) s0Pos;let cN:SS 0 (zX 0):=cCt (z7 0) s0Neg
 have tz:∀ J:SS 0 (zX 0),J=cP\/J=cN:=λ J=> by
  rcases vh (J (sV 0)) with hp|hn
  · left;ext t;exact cA (λ y:zX 0=>y.1 _) ((xh J t (sV 0)).trans hp)
  · right;ext t;exact cA (λ y:zX 0=>y.1 _) ((xh J t (sV 0)).trans hn)
 let toFun:RC R 0 (zX 0) ∅ →ₗ[R] R × R:=
  Submodule.liftQ _
   { toFun:=λ φ=>(φ.1 cP,φ.1 cN)
     map_add':=λ _ _=>rfl
     map_smul':=λ _ _=>rfl }
   (λ φ hφ=> by change (φ.1 cP,φ.1 cN)=(0,0);rw[show φ.1=0 from hφ];rfl)
 let invFun:R × R →ₗ[R] RC R 0 (zX 0) ∅:=
  { toFun:=λ ⟨p,q⟩=>zD ⟨λ J=>if 0 < (J (sV 0)).1 0 then p else q,
     ⟨λ _ h=>False.elim (h ⟨sV 0,rfl⟩),by
      ext J;change ∑ i:Fin 2,(-1:R) ^ i.1 *
       (if 0 < (z8 i J (sV 0)).1 0 then p else q)=0
      rw[Fin.sum_univ_two];have h0:(z8 0 J (sV 0))=J (sV 0):=xh J _ _;have h1:(z8 1 J (sV 0))=J (sV 0):=xh J _ _;simp only[Fin.val_zero,pow_zero,one_mul,Fin.val_one,pow_one,neg_mul,h0,h1]
      ring⟩⟩
    map_add':=λ ⟨p1,q1⟩ ⟨p2,q2⟩=> by
     dsimp only[Prod.mk_add_mk];rw[<- sQad];congr 1;apply zN;ext J
     change (if 0 < (J (sV 0)).1 0 then p1+p2 else q1+q2) =
      (if 0 < (J (sV 0)).1 0 then p1 else q1)+(if 0 < (J (sV 0)).1 0 then p2 else q2)
     split_ifs <;> rfl
    map_smul':=λ r ⟨p,q⟩=> by
     dsimp only[Prod.smul_mk];rw[<- sQsm];congr 1;apply zN;ext J
     change (if 0 < (J (sV 0)).1 0 then r*p else r*q) =
      r*(if 0 < (J (sV 0)).1 0 then p else q)
     split_ifs <;> rfl }
 refine lO toFun invFun ?_ ?_
 · apply lE;rintro ⟨p,q⟩
   have hpos:0 < s0Pos.1 0:= by simp[s0Pos]
   have hneg:¬ 0 < s0Neg.1 0:= by simp[s0Neg]
   apply Prod.ext <;> simp[toFun,invFun,cP,cN,hpos,hneg]
 · apply lE;intro c
   refine inductionOn' c λ φ=>?_
   change zD _=zD _;rw[sQe];change (λ J=>if 0 < (J (sV 0)).1 0 then φ.1 cP else φ.1 cN) - φ.1=0;ext J;rcases tz J with rfl|rfl
   · have hpos:0 < s0Pos.1 0:= by simp[s0Pos]
     change (if 0 < s0Pos.1 0 then φ.1 cP else φ.1 cN) - φ.1 cP=0;simp[hpos]
   · have hneg:¬ 0 < s0Neg.1 0:= by simp[s0Neg]
     change (if 0 < s0Neg.1 0 then φ.1 cP else φ.1 cN) - φ.1 cN=0;simp[hneg]
lemma tI (R:Type*)[CR R] (n:ℕ) :
 Sb (RC R (n+1) (zX 0) ∅):= by
 let cP (k:ℕ):SS k (zX 0):=cCt (z7 k) s0Pos;let cN (k:ℕ):SS k (zX 0):=cCt (z7 k) s0Neg
 have tz:∀ {k:ℕ} (J:SS k (zX 0)),J=cP k\/J=cN k:=λ J=> by
  rcases vh (J (sV 0)) with hp|hn
  · left;ext t;exact cA (λ y:zX 0=>y.1 _) ((xh J t (sV 0)).trans hp)
  · right;ext t;exact cA (λ y:zX 0=>y.1 _) ((xh J t (sV 0)).trans hn)
 have kJ:∀ (k:ℕ) (φ:SS k (zX 0)->R) (J:SS (k+1) (zX 0)),
  z5 R k (zX 0) φ J=(if Even k then (0:R) else 1) *
   (if 0 < (J (sV 0)).1 0 then φ (cP k) else φ (cN k)):=λ k φ J=> by
  change ∑ i:Fin (k+2),(-1:R) ^ i.1*φ (z8 i J)=_;rcases tz J with rfl|rfl
  · have hpos:0 < s0Pos.1 0:= by simp[s0Pos]
    have hf:∀ i:Fin (k+2),z8 i (cP (k+1))=cP k:=λ _=>rfl;simp_rw[hf];rw[<- Finset.sum_mul,e3];simp[cP,hpos]
  · have hneg:¬ 0 < s0Neg.1 0:= by simp[s0Neg]
    have hf:∀ i:Fin (k+2),z8 i (cN (k+1))=cN k:=λ _=>rfl;simp_rw[hf];rw[<- Finset.sum_mul,e3];simp[cN,hneg]
 refine ⟨λ a b=>?_⟩
 refine inductionOn' a λ φa=>?_
 refine inductionOn' b λ φb=>?_
 change zD _=zD _;rw[sQe]
 suffices h0:∀ φ:↥(yB R (n+1) (zX 0) ∅),φ.1∈xF R (n+1) (zX 0) ∅ from
  sSb _ (h0 φa) (h0 φb)
 intro φ
 by_cases hn:Even n
 · have hno:¬ Even (n+1):= by simpa [Nat.even_add_one] using hn
   have hP:=cSA (show z5 R (n+1) (zX 0) φ.1=0 from φ.property.2) (cP (n+2));have hN:=cSA (show z5 R (n+1) (zX 0) φ.1=0 from φ.property.2) (cN (n+2));rw[kJ (n+1),if_neg hno,sOM] at hP hN
   have hpos:0 < s0Pos.1 0:= by simp[s0Pos]
   have hneg:¬ 0 < s0Neg.1 0:= by simp[s0Neg]
   simp[cP,hpos] at hP;simp[cN,hneg] at hN
   have hz:φ.1=0:= by ext J;rcases tz J with rfl|rfl <;> [exact hP;exact hN]
   rw[hz];exact sZ _
 · refine ⟨λ J=>if 0 < (J (sV 0)).1 0 then φ.1 (cP (n+1)) else φ.1 (cN (n+1)),
    λ _ h=>False.elim (h ⟨sV 0,rfl⟩),?_⟩
   ext J;rw[kJ n,if_neg hn,sOM];rcases tz J with rfl|rfl
   · have hpos:0 < s0Pos.1 0:= by simp[s0Pos]
     simp[cP,hpos]
   · have hneg:¬ 0 < s0Neg.1 0:= by simp[s0Neg]
     simp[cN,hneg]
def zO (R:Type*)[CR R] (X:Type*)[TS X] :
 SH R 0 X →ₗ[R] R:=
 Submodule.liftQ _ ((yf R X).comp (y2 R 0 X).subtype) (by
  intro z hz;obtain ⟨w,hw⟩:=hz;change yf R X z.1=0
  rw[show z.1=sB R 0 X w from hw.symm];exact cA (λ g=>g w) (j4 R X))
lemma v1 (R:Type*)[CR R]{X Y:Type*}[TS X][TS Y]
 (f:C(X,Y)) (α:SH R 0 X) :
 zO R Y (zv R 0 f α)=zO R X α:= by
 refine inductionOn' α λ z=>?_
 change yf R Y (sM R 0 f z.1)=yf R X z.1
 have h:(yf R Y).comp (sM R 0 f)=yf R X:= by
  apply xt;intro J
  change yf R Y (sM R 0 f (sG J))=yf R X (sG J);rw[sMg,sAug_sGen,sAug_sGen]
 exact cA (λ g=>g z.1) h
def zg {X:Type*}[TS X] (x:X):SS 0 X:=
 cCt (z7 0) x
def d4 {X:Type*}[TS X] (γ:C(uI,X)):SS 1 X:=
 γ.comp ⟨λ t=>⟨t.1 1,⟨t.2.1 1,by
  have hs:=t.2.2;rw[Fin.sum_univ_two] at hs;linarith [t.2.1 0]⟩⟩,
  ((continuous_apply 1).comp csv).subtype_mk _⟩
lemma n2 (R:Type*)[CR R]{X:Type*}[TS X]
 (γ:C(uI,X)) :
 sB R 0 X (sG (d4 γ))=sG (zg (γ 1))-sG (zg (γ 0)):= by
 rw[sBg,Fin.sum_univ_two]
 have hf0:z8 0 (d4 γ)=zg (γ 1):= by ext t;change γ ⟨(zn 0 t).1 1,_⟩=γ 1;congr 1;apply zN;change (zn 0 t).1 1=1;rw[x3];have h1:(1:Fin 2)=(0:Fin 2).succAbove 0:=rfl;rw[h1,Fin.insertNth_apply_succAbove];have hs:=t.2.2;rw[Fin.sum_univ_one] at hs;exact hs
 have hf1:z8 1 (d4 γ)=zg (γ 0):= by ext t;change γ ⟨(zn 1 t).1 1,_⟩=γ 0;congr 1;apply zN;change (zn 1 t).1 1=0;rw[x3,Fin.insertNth_apply_same]
 rw[hf0,hf1];simp[sub_eq_add_neg]
lemma tD (R:Type*)[CR R]{X:Type*}[TS X]
 {x y:X} (γ:C(uI,X)) (h0:γ 0=x) (h1:γ 1=y) :
 (wS (sG (R:=R) (zg y)) trivial:SH R 0 X) =
  wS (sG (R:=R) (zg x)) trivial:= by
 change zD _=zD _;rw[sQe];refine ⟨sG (R:=R) (d4 γ),?_⟩
 change sB R 0 X (sG (R:=R) (d4 γ))=sG (R:=R) (zg y)-sG (R:=R) (zg x);rw[n2,h0,h1]
lemma uk {X:Type*}[TS X] (J:SS 0 X) :
 J=zg (J (sV 0)):= by
 apply cE;intro t
 change J t=J (sV 0)
 have ht:t=sV 0:= by
  apply zN;funext i;fin_cases i
  have h1:=t.2.2;rw[Fin.sum_univ_one] at h1;have h2:=(sV (n:=0) 0).2.2;rw[Fin.sum_univ_one] at h2;exact h1.trans h2.symm
 rw[ht]
def ze (R:Type*)[CR R]{X:Type*}[TS X]
 (x₀:X) (ka:∀ x:X,∃ γ:C(uI,X),γ 0=x₀/\γ 1=x) :
 SH R 0 X ≃ₗ[R] R:= by
 let invFun:R →ₗ[R] SH R 0 X:=
  { toFun:=λ r=>r•wS (sG (R:=R) (zg x₀)) trivial
    map_add':=λ r1 r2=>sAS r1 r2 _
    map_smul':=λ r s=> by simp[mul_smul] }
 refine lO (zO R X) invFun ?_ ?_
 · apply lE;intro r
   change yf R X (r•sG (R:=R) (zg x₀))=r;rw[mS1,sAug_sGen,sEM,sMO]
 · apply lE;intro c
   refine inductionOn' c λ z=>?_
   change (yf R X z.1)•wS (sG (R:=R) (zg x₀)) trivial=zD z
   have tw:(yf R X z.1)•wS (sG (R:=R) (zg x₀)) trivial =
    ∑ J∈z.1.support,z.1 J•wS (sG (R:=R) (zg x₀)) trivial:= by
    have ha:yf R X z.1=∑ J∈z.1.support,z.1 J:= by rw[yf,fLA,Finsupp.sum];apply fC rfl;intro J _;simp
    rw[ha,fSm2]
   rw[tw]
   have hterm:∀ J:SS 0 X,(wS (sG (R:=R) (zg x₀)) trivial:SH R 0 X) =
    wS (sG (R:=R) J) trivial:=λ J=> by
    obtain ⟨γ,h0,h1⟩:=ka (J (sV 0));rw[uk J];exact (tD R γ h0 h1).symm
   have heq:(∑ J∈z.1.support,z.1 J•wS (sG (R:=R) (zg x₀)) trivial) =
    Submodule.mkQ _ (∑ J∈z.1.support,(⟨z.1 J•sG J,trivial⟩:↥(y2 R 0 X))):= by
    rw[mSm];apply fC rfl;intro J _
    rw[hterm J];rfl
   rw[heq];change zD _=zD _;congr 1;apply zN;simpa only [Submodule.coe_sum,sG,Finsupp.smul_single,sEM,sMO,Finsupp.sum] using
    Finsupp.sum_single z.1
def xg (R:Type*)[CR R] (X:Type*)[TS X]
 (x₀:X):RC R 0 X ∅ →ₗ[R] R:=
 Submodule.liftQ _
  { toFun:=λ φ=>φ.1 (zg x₀)
    map_add':=λ _ _=>rfl
    map_smul':=λ _ _=>rfl }
  (λ φ hφ=> by change φ.1 (zg x₀)=0;rw[show φ.1=0 from hφ];rfl)
lemma zt (R:Type*)[CR R]{X:Type*}[TS X]
 {x y:X} (γ:C(uI,X)) (h0:γ 0=x) (h1:γ 1=y)
 (φ:RC R 0 X ∅) :
 xg R X y φ=xg R X x φ:= by
 refine inductionOn' φ λ f=>?_
 have kJ:=cSA (show z5 R 0 X f.1=0 from f.2.2) (d4 γ);change ∑ i:Fin 2,(-1:R) ^ i.1*f.1 (z8 i (d4 γ))=0 at kJ;rw[Fin.sum_univ_two] at kJ
 have hf0:z8 0 (d4 γ)=zg y:= by ext t;change γ ⟨(zn 0 t).1 1,_⟩=y;rw[<- h1];congr 1;apply zN;change (zn 0 t).1 1=1;rw[x3];have h1':(1:Fin 2)=(0:Fin 2).succAbove 0:=rfl;rw[h1',Fin.insertNth_apply_succAbove];have hs:=t.2.2;rw[Fin.sum_univ_one] at hs;exact hs
 have hf1:z8 1 (d4 γ)=zg x:= by ext t;change γ ⟨(zn 1 t).1 1,_⟩=x;rw[<- h0];congr 1;apply zN;change (zn 1 t).1 1=0;rw[x3];simp only[Fin.insertNth_apply_same]
 rw[hf0,hf1] at kJ;simp only[Fin.val_zero,pow_zero,one_mul,Fin.val_one,pow_one,neg_mul] at kJ
 have:f.1 (zg y)-f.1 (zg x)=0:= by rw[sEN];exact kJ
 exact eq_of_sub_eq_zero this
def zQ (R:Type*)[CR R]{X:Type*}[TS X]
 (x₀:X) (ka:∀ x:X,∃ γ:C(uI,X),γ 0=x₀/\γ 1=x) :
 RC R 0 X ∅ ≃ₗ[R] R:= by
 let invFun:R →ₗ[R] RC R 0 X ∅:=
  { toFun:=λ r=>zD ⟨λ _=>r,
     ⟨λ _ h=>False.elim (h ⟨sV 0,rfl⟩),
      by ext J;change ∑ i:Fin 2,(-1:R) ^ i.1*r=0;simp[Fin.sum_univ_two]⟩⟩
    map_add':=λ _ _=> by rw[<- sQad];congr 1
    map_smul':=λ _ _=> by rw[<- sQsm];congr 1 }
 refine lO (xg R X x₀) invFun ?_ ?_
 · apply lE;intro r;rfl
 · apply lE;intro c
   refine inductionOn' c λ φ=>?_
   change zD _=zD _;rw[sQe];change (λ _=>φ.1 (zg x₀)) - φ.1=0;ext J;change φ.1 (zg x₀) - φ.1 J=0;obtain ⟨γ,h0,h1⟩:=ka (J (sV 0));have heq:=zt R γ h0 h1 (zD φ);rw[uk J];exact sub_eq_zero.mpr heq.symm
def yl (R:Type*)[CR R] (X:Type*)[TS X]
 (s:R):RC R 0 X ∅:=
 zD ⟨λ _=>s,
  ⟨λ _ h=>False.elim (h ⟨sV 0,rfl⟩),
   by ext J;change ∑ i:Fin 2,(-1:R) ^ i.1*s=0;simp[Fin.sum_univ_two]⟩⟩
lemma tF (R:Type*)[CR R] (X:Type*)[TS X]
 (x₀:X) (s:R) :
 xg R X x₀ (yl R X s)=s:=rfl
lemma n3 (R:Type*)[CR R]{X Y:Type*}
 [TS X][TS Y] (g:C(X,Y)) (s:R) :
 c8 R 0 g (λ _ h=>h.elim) (yl R Y s)=yl R X s:=rfl
lemma uu (R:Type*)[CR R]{X:Type*}[TS X]
 (x₀:X) (ka:∀ x:X,∃ γ:C(uI,X),γ 0=x₀/\γ 1=x) (s:R) :
 (zQ R x₀ ka).symm s=yl R X s:=
 (zQ R x₀ ka).injective (by
  rw[(zQ R x₀ ka).apply_symm_apply];rfl)
lemma wd {X:Type*}[TS X]
 (x₀:X) (H:C(uI × X,X))
 (hH0:∀ x,H (0,x)=x₀) (hH1:∀ x,H (1,x)=x) :
 ∀ x:X,∃ γ:C(uI,X),γ 0=x₀/\γ 1=x:=λ x=>
 ⟨⟨λ t=>H (t,x),H.continuous.comp (continuous_id.prodMk cCs)⟩,hH0 x,hH1 x⟩
lemma v2 (n:ℕ) :
 ∃ x₀:zX (n+1),∀ x:zX (n+1),∃ γ:C(uI,zX (n+1)),γ 0=x₀/\γ 1=x:= by
 obtain ⟨pP,HP,hpP0,hpP1⟩:=ve n 1 (Or.inl rfl) (zK n) (by
  intro x;simp[zK])
 obtain ⟨pN,HN,hpN0,hpN1⟩:=ve n (-1) (Or.inr rfl) (zL n) (by
  intro x;simp[zL];constructor <;> intro h <;> linarith)
 let eqPt:zX (n+1):=yY n ⟨PiLp.single 2 (0:Fin (n+1)) 1,by
  rw[Metric.mem_sphere,dist_zero_right,PiLp.norm_single];norm_num⟩
 have heq_mem:eqPt∈zK n∩zL n:=h9 n _
 have q9:∀ x∈zK n,∃ γ:C(uI,zX (n+1)),γ 0=pP.1/\γ 1=x:= by
  intro x hx
  exact ⟨⟨λ t=>(HP (t,⟨x,hx⟩)).1,
   csv.comp (HP.continuous.comp (continuous_id.prodMk cCs))⟩,
   cA Subtype.val (hpP0 ⟨x,hx⟩),cA Subtype.val (hpP1 ⟨x,hx⟩)⟩
 have qA:∀ x∈zL n,∃ γ:C(uI,zX (n+1)),γ 0=pN.1/\γ 1=x:= by
  intro x hx
  exact ⟨⟨λ t=>(HN (t,⟨x,hx⟩)).1,
   csv.comp (HN.continuous.comp (continuous_id.prodMk cCs))⟩,
   cA Subtype.val (hpN0 ⟨x,hx⟩),cA Subtype.val (hpN1 ⟨x,hx⟩)⟩
 have gk:∀ {a b c:zX (n+1)} (γ₁ γ₂:C(uI,zX (n+1))),
  γ₁ 0=a->γ₁ 1=b->γ₂ 0=b->γ₂ 1=c ->
  ∃ γ:C(uI,zX (n+1)),γ 0=a/\γ 1=c:= by
  intro a b c γ₁ γ₂ h10 h11 h20 h21;let p:Path a c:=(⟨γ₁,h10,h11⟩:Path a b).trans (⟨γ₂,h20,h21⟩:Path b c);exact ⟨p.toContinuousMap,p.source,p.target⟩
 have hrev:∀ {a b:zX (n+1)} (γ:C(uI,zX (n+1))),
  γ 0=a->γ 1=b->∃ γ':C(uI,zX (n+1)),γ' 0=b/\γ' 1=a:= by
  intro a b γ h0 h1;let p:Path b a:=(⟨γ,h0,h1⟩:Path a b).symm;exact ⟨p.toContinuousMap,p.source,p.target⟩
 obtain ⟨γP,hγP0,hγP1⟩:=q9 eqPt heq_mem.1;obtain ⟨γN,hγN0,hγN1⟩:=qA eqPt heq_mem.2;obtain ⟨γNr,hγNr0,hγNr1⟩:=hrev γN hγN0 hγN1;obtain ⟨γPN,hγPN0,hγPN1⟩:=gk γP γNr hγP0 hγP1 hγNr0 hγNr1;refine ⟨pP.1,λ x=>?_⟩
 have hmem:x∈zK n∪zL n:= by rw[xO];trivial
 rcases hmem with hx|hx
 · exact q9 x hx
 · obtain ⟨γx,hγx0,hγx1⟩:=qA x hx
   exact gk γPN γx hγPN0 hγPN1 hγx0 hγx1
structure e8 (R:Type*)[CR R] (n:ℕ) where
 h0:SH R 0 (zX n) ≃ₗ[R] R
 h0_eq:∀ α,h0 α=zO R (zX n) α
 c0:RC R 0 (zX n) ∅ ≃ₗ[R] R
 diagH:SH R n (zX n) ≃ₗ[R] R
 diagC:RC R n (zX n) ∅ ≃ₗ[R] R
 zeroH:∀ k:ℕ,k ≠ 0->k ≠ n->Sb (SH R k (zX n))
 zeroC:∀ k:ℕ,k ≠ 0->k ≠ n->Sb (RC R k (zX n) ∅)
 kron_diag:∀ (φ:RC R n (zX n) ∅) (α:SH R n (zX n)),
  c5 R n (zX n) φ α=diagC φ*diagH α
lemma vk (R:Type*)[CR R] (k:ℕ)
 {X:Type*}[TS X] (U V:Set X) (hU:Ip U) (hV:Ip V) (hUV:U∪V=univ)
 (h1:Sb (SH R (k+1) ↥U)) (h2:Sb (SH R (k+1) ↥V)) :
 Function.Injective (xe R k U V hU hV hUV):= by
 rw[injective_iff_map_eq_zero];intro α hα;obtain ⟨⟨u,v⟩,huv⟩:=xD R k U V hU hV hUV α hα;rw[h1.elim u 0,h2.elim v 0] at huv;rw[<- huv];exact mZ _
lemma vl (R:Type*)[CR R] (k:ℕ)
 {X:Type*}[TS X] (U V:Set X) (hU:Ip U) (hV:Ip V) (hUV:U∪V=univ)
 (h1:Sb (RC R (k+1) ↥U ∅)) (h2:Sb (RC R (k+1) ↥V ∅)) :
 Function.Surjective (wB R k U V hU hV hUV):=λ α=>
 n0 R k U V hU hV hUV α (Prod.ext (h1.elim _ _) (h2.elim _ _))
lemma tL (R:Type*)[CR R] (k:ℕ)
 {X:Type*}[TS X] (U V:Set X) (hU:Ip U) (hV:Ip V) (hUV:U∪V=univ)
 (h1:Sb (SH R (k+1) ↥U)) (h2:Sb (SH R (k+1) ↥V))
 (h3:Sb (SH R k ↥U)) (h4:Sb (SH R k ↥V)) :
 fB (xe R k U V hU hV hUV):=
 ⟨vk R k U V hU hV hUV h1 h2,
  λ a=>u3 R k U V hU hV hUV a (Prod.ext (h3.elim _ _) (h4.elim _ _))⟩
lemma tM (R:Type*)[CR R] (k:ℕ)
 {X:Type*}[TS X] (U V:Set X) (hU:Ip U) (hV:Ip V) (hUV:U∪V=univ)
 (h1:Sb (RC R (k+1) ↥U ∅)) (h2:Sb (RC R (k+1) ↥V ∅))
 (h3:Sb (RC R k ↥U ∅)) (h4:Sb (RC R k ↥V ∅)) :
 fB (wB R k U V hU hV hUV):=
 ⟨by rw[injective_iff_map_eq_zero];intro a hψ
     obtain ⟨⟨u,v⟩,huv⟩:=i0 R k U V hU hV hUV a hψ
     rw[h3.elim u 0,h4.elim v 0] at huv;rw[<- huv];exact mZ _,
  vl R k U V hU hV hUV h1 h2⟩
def b0 (R:Type*)[CR R] (n k:ℕ) :
 SH R k (zX n) ≃ₗ[R] SH R k ↥(zK n∩zL n):=
 zW R k (d2 n) (yX n)
  (cc (xb n))
  (zP (zP (xb n))).1
  (zP (zP (xb n))).2.1
  (cc (zP (xb n)))
  (zP (zP (xb n))).2.2.1
  (zP (zP (xb n))).2.2.2
def b6 (R:Type*)[CR R] (n k:ℕ) :
 RC R k ↥(zK n∩zL n) ∅ ≃ₗ[R] RC R k (zX n) ∅:=
 zh R k (A:=∅) (B:=∅)
  (d2 n) (λ _ h=>h.elim) (yX n) (λ _ h=>h.elim)
  (cc (xb n))
  (zP (zP (xb n))).1
  (zP (zP (xb n))).2.1
  (λ _ _ h=>h.elim)
  (cc (zP (xb n)))
  (zP (zP (xb n))).2.2.1
  (zP (zP (xb n))).2.2.2
  (λ _ _ h=>h.elim)
lemma vv (R:Type*)[CR R] (n k:ℕ)
 (a:RC R k ↥(zK n∩zL n) ∅) (b:SH R k (zX n)) :
 c5 R k ↥(zK n∩zL n) a (b0 R n k b) =
  c5 R k (zX n) (b6 R n k a) b:= by
 refine inductionOn' a λ f=>?_
 refine inductionOn' b λ z=>?_
 change z4 R k f.1 (sM R k (d2 n) z.1) =
  z4 R k (yQ R k (d2 n) f.1) z.1
 exact vR (d2 n) f.1 z.1
lemma n4 (R:Type*)[CR R] (n k:ℕ)
 (φ:RC R k (zX n) ∅) (a:SH R k (zX n)) :
 c5 R k ↥(zK n∩zL n) ((b6 R n k).symm φ) (b0 R n k a) =
  c5 R k (zX n) φ a:= by
 have h:=vv R n k ((b6 R n k).symm φ) a
 rwa [(b6 R n k).apply_symm_apply] at h
lemma u8 (R:Type*)[CR R] (n:ℕ)
 (a:SH R 0 ↥(zK n∩zL n)) :
 zO R (zX n) ((b0 R n 0).symm a)=zO R ↥(zK n∩zL n) a:= by
 have h:=v1 R (d2 n) ((b0 R n 0).symm a)
 have h2:zv R 0 (d2 n) ((b0 R n 0).symm a)=a:=
  (b0 R n 0).apply_symm_apply a
 rw[h2] at h;exact h.symm
lemma ws (n:ℕ) :
 ∃ (p:↥(zK n)) (H:C(uI × ↥(zK n),↥(zK n))),
  (∀ x,H (0,x)=p)/\(∀ x,H (1,x)=x):=
 ve n 1 (Or.inl rfl) (zK n) (by intro x;simp[zK])
lemma wr (n:ℕ) :
 ∃ (p:↥(zL n)) (H:C(uI × ↥(zL n),↥(zL n))),
  (∀ x,H (0,x)=p)/\(∀ x,H (1,x)=x):=
 ve n (-1) (Or.inr rfl) (zL n) (by
  intro x;simp[zL];constructor <;> intro h <;> linarith)
lemma vM (R:Type*)[CR R] (n k:ℕ) :
 Sb (SH R (k+1) ↥(zK n)):=
 zG R
  (cc (ws n))
  (cc (zP (ws n)))
  (zP (zP (ws n))).1
  (zP (zP (ws n))).2 k
lemma vK (R:Type*)[CR R] (n k:ℕ) :
 Sb (SH R (k+1) ↥(zL n)):=
 zG R
  (cc (wr n))
  (cc (zP (wr n)))
  (zP (zP (wr n))).1
  (zP (zP (wr n))).2 k
lemma vL (R:Type*)[CR R] (n k:ℕ) :
 Sb (RC R (k+1) ↥(zK n) ∅):=
 uH R
  (cc (ws n))
  (cc (zP (ws n)))
  (zP (zP (ws n))).1
  (zP (zP (ws n))).2 k
lemma vJ (R:Type*)[CR R] (n k:ℕ) :
 Sb (RC R (k+1) ↥(zL n) ∅):=
 uH R
  (cc (wr n))
  (cc (zP (wr n)))
  (zP (zP (wr n))).1
  (zP (zP (wr n))).2 k
def i2 (R:Type*)[CR R] (n:ℕ) :
 SH R 0 (zX (n+1)) ≃ₗ[R] R:=
 ze R (cc (v2 n))
  (zP (v2 n))
def i3 (R:Type*)[CR R] (n:ℕ) :
 RC R 0 (zX (n+1)) ∅ ≃ₗ[R] R:=
 zQ R (cc (v2 n))
  (zP (v2 n))
def c9 (R:Type*)[CR R] (n:ℕ) :
 RC R 0 ↥(zK n) ∅ ≃ₗ[R] R:=
 zQ R (cc (ws n))
  (wd _ _
   (zP (zP (ws n))).1
   (zP (zP (ws n))).2)
def d5 (R:Type*)[CR R] (n:ℕ) :
 RC R 0 ↥(zL n) ∅ ≃ₗ[R] R:=
 zQ R (cc (wr n))
  (wd _ _
   (zP (zP (wr n))).1
   (zP (zP (wr n))).2)
def f5 (R:Type*)[CR R] (n:ℕ) :
 SH R 0 ↥(zK n) ≃ₗ[R] R:=
 ze R (cc (ws n))
  (wd _ _
   (zP (zP (ws n))).1
   (zP (zP (ws n))).2)
def f9 (R:Type*)[CR R] (n:ℕ) :
 SH R 0 ↥(zL n) ≃ₗ[R] R:=
 ze R (cc (wr n))
  (wd _ _
   (zP (zP (wr n))).1
   (zP (zP (wr n))).2)
lemma i4 (R:Type*)[CR R] (n:ℕ) (α:SH R 0 ↥(zK n)) :
 f5 R n α=zO R ↥(zK n) α:=rfl
lemma n5 (R:Type*)[CR R] (n:ℕ) (α:SH R 0 ↥(zL n)) :
 f9 R n α=zO R ↥(zL n) α:=rfl
lemma i5 (R:Type*)[CR R] (n:ℕ) (r:R) :
 (c9 R n).symm r=yl R ↥(zK n) r:=
 uu R _ _ r
lemma n6 (R:Type*)[CR R] (n:ℕ) (r:R) :
 (d5 R n).symm r=yl R ↥(zL n) r:=
 uu R _ _ r
lemma i6 (R:Type*)[CR R] (α:SH R 0 ↥(zK 0∩zL 0)) :
 (f5 R 0 (y4 R 0 (zK 0) (zL 0) α).1,
  f9 R 0 (y4 R 0 (zK 0) (zL 0) α).2) =
 ((c2 R ((b0 R 0 0).symm α)).1+(c2 R ((b0 R 0 0).symm α)).2,
  -((c2 R ((b0 R 0 0).symm α)).1+(c2 R ((b0 R 0 0).symm α)).2)):= by
 have gn:∀ a:SH R 0 (zX 0),
  zO R (zX 0) a=(c2 R a).1+(c2 R a).2:=λ a=> by
  refine inductionOn' a λ z=>?_
  change yf R (zX 0) z.1=_;rw[yf,fLA,Finsupp.sum]
  change ∑ J∈z.1.support,z.1 J•(1:R) =
   (∑ J∈z.1.support,z.1 J•if 0 < (J (sV 0)).1 0 then (1:R) else 0) +
   (∑ J∈z.1.support,z.1 J•if 0 < (J (sV 0)).1 0 then (0:R) else 1)
  rw[<- fMA];apply fC rfl;intro J _;rw[<- sSA];split_ifs <;> simp
 apply Prod.ext
 · rw[i4]
   change zO R ↥(zK 0) (zv R 0 _ α)=_;rw[v1,<- gn,u8]
 · rw[n5]
   change zO R ↥(zL 0) (-zv R 0 _ α)=_;rw[map_neg,v1,<- gn,u8]
lemma i7 (R:Type*)[CR R]
 (p:RC R 0 ↥(zK 0) ∅ × RC R 0 ↥(zL 0) ∅) :
 c7 R (b6 R 0 0 (e5 R 0 (zK 0) (zL 0) p)) =
  (c9 R 0 p.1-d5 R 0 p.2,c9 R 0 p.1-d5 R 0 p.2):= by
 rcases p with ⟨a,b⟩;let pa:=c9 R 0 a;let qb:=d5 R 0 b
 have ha:a=yl R ↥(zK 0) pa:=
  ((c9 R 0).symm_apply_apply a).symm.trans (i5 R 0 pa)
 have hb:b=yl R ↥(zL 0) qb:=
  ((d5 R 0).symm_apply_apply b).symm.trans (n6 R 0 qb)
 rw[ha,hb]
 have kH:e5 R 0 (zK 0) (zL 0) (yl R ↥(zK 0) pa,yl R ↥(zL 0) qb) =
  yl R ↥(zK 0∩zL 0) (pa-qb):= by
  change zD _=zD _;congr 1;apply zN;ext J;exact (sEN pa qb).symm
 rw[kH]
 have hint:b6 R 0 0 (yl R ↥(zK 0∩zL 0) (pa-qb)) =
  yl R (zX 0) (pa-qb):=rfl
 rw[hint]
 change (pa-qb,pa-qb) =
  (c9 R 0 (yl R ↥(zK 0) pa)-d5 R 0 (yl R ↥(zL 0) qb),
   c9 R 0 (yl R ↥(zK 0) pa)-d5 R 0 (yl R ↥(zL 0) qb))
 rfl
lemma i8 (R:Type*)[CR R] (r:R) :
 y4 R 0 (zK 0) (zL 0) (b0 R 0 0 ((c2 R).symm (r,-r)))=0:= by
 have hp:=i6 R (b0 R 0 0 ((c2 R).symm (r,-r)));rw[(b0 R 0 0).symm_apply_apply,(c2 R).apply_symm_apply] at hp;exact Prod.ext
  ((f5 R 0).injective (((cA Prod.fst hp).trans (sAN r)).trans (mZ _).symm))
  ((f9 R 0).injective (((cA Prod.snd hp).trans (by rw[sAN,nZ])).trans (mZ _).symm))
def d9 (R:Type*)[CR R] (r:R):SH R 1 (zX 1):=
 cc
  (u3 R 0 (zK 0) (zL 0) (b8 0) (b9 0) (xO 0) _ (i8 R r))
lemma n7 (R:Type*)[CR R] (r:R) :
 xe R 0 (zK 0) (zL 0) (b8 0) (b9 0) (xO 0) (d9 R r) =
  b0 R 0 0 ((c2 R).symm (r,-r)):=
 zP
  (u3 R 0 (zK 0) (zL 0) (b8 0) (b9 0) (xO 0) _ (i8 R r))
lemma n8 {R A B:Type*}[CR R][AG A][Module R A]
 [AG B][Module R B] (f:A →ₗ[R] B) (hf:Function.Injective f)
 (g:R->A) (h:R →ₗ[R] B) (kG:∀ r,f (g r)=h r) (r1 r2:R) :
 g (r1+r2)=g r1+g r2:=
 hf (by rw[mA1,kG,kG,kG,mA1])
lemma n9 {R A B:Type*}[CR R][AG A][Module R A]
 [AG B][Module R B] (f:A →ₗ[R] B) (hf:Function.Injective f)
 (g:R->A) (h:R →ₗ[R] B) (kG:∀ r,f (g r)=h r) (s r:R) :
 g (s*r)=s•g r:=
 hf (by rw[kG,mS1,kG,<- mS1];rfl)
def g1 (R:Type*)[CR R] :
 R →ₗ[R] SH R 0 ↥(zK 0∩zL 0):=
 (b0 R 0 0).toLinearMap.comp
  ((c2 R).symm.toLinearMap.comp ((LinearMap.id (R:=R)).prod (-LinearMap.id (R:=R))))
def i9 (R:Type*)[CR R]:SH R 1 (zX 1) ≃ₗ[R] R:= by
 let δH:SH R 1 (zX 1) →ₗ[R] SH R 0 ↥(zK 0∩zL 0):=
  xe R 0 (zK 0) (zL 0) (b8 0) (b9 0) (xO 0)
 have hδH_inj:Function.Injective δH:=
  vk R 0 (zK 0) (zL 0) (b8 0) (b9 0) (xO 0)
   (vM R 0 0) (vK R 0 0)
 have kG:∀ r,δH (d9 R r)=g1 R r:=λ r=>n7 R r
 let toH1:SH R 1 (zX 1) →ₗ[R] R:=
  (LinearMap.fst R R R).comp ((c2 R).toLinearMap.comp ((b0 R 0 0).symm.toLinearMap.comp δH))
 let toH1_inv:R →ₗ[R] SH R 1 (zX 1):=
  { toFun:=d9 R
    map_add':=n8 δH hδH_inj (d9 R) (g1 R) kG
    map_smul':=n9 δH hδH_inj (d9 R) (g1 R) kG }
 refine lO toH1 toH1_inv
  (lE λ r=> by
   change (c2 R ((b0 R 0 0).symm (δH (d9 R r)))).1=r;rw[kG r];change (c2 R ((b0 R 0 0).symm (b0 R 0 0 ((c2 R).symm (r,-r))))).1=r
   rw[LinearEquiv.symm_apply_apply (b0 R 0 0),LinearEquiv.apply_symm_apply (c2 R)])
  (lE λ α=>hδH_inj (by
   change δH (d9 R (toH1 α))=δH α;rw[kG (toH1 α)];apply (b0 R 0 0).symm.injective;apply (c2 R).injective
   change c2 R ((b0 R 0 0).symm (b0 R 0 0 ((c2 R).symm (toH1 α,-toH1 α))))=_;rw[LinearEquiv.symm_apply_apply (b0 R 0 0),LinearEquiv.apply_symm_apply (c2 R)];have hp:=i6 R (δH α);rw[yK R 0 (zK 0) (zL 0) (b8 0) (b9 0) (xO 0) α] at hp
   have gy:(c2 R ((b0 R 0 0).symm (δH α))).1 +
    (c2 R ((b0 R 0 0).symm (δH α))).2=0:=
    ((cA Prod.fst hp).symm).trans (mZ _)
   exact Prod.ext rfl (eq_neg_of_add_eq_zero_right gy).symm))
def e6 (R:Type*)[CR R]:R →ₗ[R] RC R 1 (zX 1) ∅:=
 (wB R 0 (zK 0) (zL 0) (b8 0) (b9 0) (xO 0)).comp
  ((b6 R 0 0).symm.toLinearMap.comp ((c7 R).symm.toLinearMap.comp (LinearMap.inl R R R)))
lemma vb (R:Type*)[CR R]:fB (e6 R):= by
 refine ⟨?_,?_⟩
 · rw[injective_iff_map_eq_zero];intro r hr
   obtain ⟨p,hp⟩:=i0 R 0 (zK 0) (zL 0) (b8 0) (b9 0) (xO 0) _ hr;have h1:=cA (λ x=>c7 R (b6 R 0 0 x)) hp;rw[i7] at h1
   change ((c9 R 0) p.1-(d5 R 0) p.2,(c9 R 0) p.1-(d5 R 0) p.2) =
    c7 R (b6 R 0 0 ((b6 R 0 0).symm ((c7 R).symm (r,0)))) at h1
   rw[(b6 R 0 0).apply_symm_apply,(c7 R).apply_symm_apply] at h1;have ha:=cA Prod.fst h1;have hb:=cA Prod.snd h1;exact ha.symm.trans hb
 · intro φ
   obtain ⟨a,hψ⟩:=vl R 0 (zK 0) (zL 0)
    (b8 0) (b9 0) (xO 0)
    (vL R 0 0) (vJ R 0 0) φ
   let pq:=c7 R (b6 R 0 0 a);refine ⟨pq.1-pq.2,?_⟩
   have jQ:(b6 R 0 0).symm ((c7 R).symm (pq.1-pq.2,0))-a =
    e5 R 0 (zK 0) (zL 0) ((c9 R 0).symm (-pq.2),0):= by
    apply (b6 R 0 0).injective;apply (c7 R).injective
    rw[mSb,(b6 R 0 0).apply_symm_apply,mSb,
     (c7 R).apply_symm_apply,
     i7,(c9 R 0).apply_symm_apply,mZ]
    exact Prod.ext (by change (pq.1-pq.2)-pq.1=-pq.2-0;ring)
     (by change 0-pq.2=-pq.2-0;ring)
   have kH:e6 R (pq.1-pq.2) -
    wB R 0 (zK 0) (zL 0) (b8 0) (b9 0) (xO 0) a=0:= by
    change wB R 0 (zK 0) (zL 0) (b8 0) (b9 0) (xO 0)
     ((b6 R 0 0).symm ((c7 R).symm (pq.1-pq.2,0))) -
     wB R 0 (zK 0) (zL 0) (b8 0) (b9 0) (xO 0) a=0
    rw[<- mSb,jQ];exact i1 R 0 (zK 0) (zL 0) (b8 0) (b9 0) (xO 0) _
   exact (sub_eq_zero.mp kH).trans hψ
def o0 (R:Type*)[CR R]:e8 R 1:=
 { h0:=i2 R 0
   h0_eq:=λ _=>rfl
   c0:=i3 R 0
   diagH:=i9 R
   diagC:=(lOB (e6 R) (vb R)).symm
   zeroH:=λ k hk0 hk1=> by
    match k with
    | 0=>exact absurd rfl hk0
    | 1=>exact absurd rfl hk1
    | m+2=>
     refine ⟨λ a b=>?_⟩
     have kT:=vk R (m+1) (zK 0) (zL 0)
      (b8 0) (b9 0) (xO 0)
      (vM R 0 (m+1)) (vK R 0 (m+1))
     have:=tG R m
     exact kT ((b0 R 0 (m+1)).symm.injective (sE _ _))
   zeroC:=λ k hk0 hk1=> by
    match k with
    | 0=>exact absurd rfl hk0
    | 1=>exact absurd rfl hk1
    | m+2=>
     refine ⟨λ a b=>?_⟩
     have h0:∀ x:RC R (m+2) (zX 1) ∅,x=0:=λ x=> by
      obtain ⟨c,hψ⟩:=vl R (m+1) (zK 0) (zL 0)
       (b8 0) (b9 0) (xO 0)
       (vL R 0 (m+1)) (vJ R 0 (m+1)) x
      have:=tI R m
      rw[<- hψ,(b6 R 0 (m+1)).injective
       (sE _ _:b6 R 0 (m+1) c=b6 R 0 (m+1) 0),mZ]
     rw[h0 a,h0 b]
   kron_diag:=λ φ α=> by
    obtain ⟨r,rfl⟩:=(vb R).2 φ
    have hcr:(lOB (e6 R) (vb R)).symm (e6 R r)=r:=
     (lOB (e6 R) (vb R)).symm_apply_apply r
    rw[hcr];change c5 R 1 (zX 1)
     (wB R 0 (zK 0) (zL 0) (b8 0) (b9 0) (xO 0)
      ((b6 R 0 0).symm ((c7 R).symm (r,0)))) α=r*i9 R α
    rw[ul];have kF:=n4 R 0 0 ((c7 R).symm (r,0))
     ((b0 R 0 0).symm (xe R 0 (zK 0) (zL 0) (b8 0) (b9 0) (xO 0) α))
    rw[(b0 R 0 0).apply_symm_apply] at kF;rw[kF]
    have hpair0:∀ (p q:R) (d:SH R 0 (zX 0)),
     c5 R 0 (zX 0) ((c7 R).symm (p,q)) d =
      p*(c2 R d).1+q*(c2 R d).2:= by
     intro p q d;have hβ:=((c2 R).symm_apply_apply d).symm;rw[hβ];change z4 R 0 (λ J=>if 0 < (J (sV 0)).1 0 then p else q)
      ((c2 R d).1•sG (cCt (z7 0) s0Pos) +
       (c2 R d).2•sG (cCt (z7 0) s0Neg))=_
     have hpos:0 < s0Pos.1 0:= by simp[s0Pos]
     have hneg:¬ 0 < s0Neg.1 0:= by simp[s0Neg]
     rw[wW,wt,wt,
      xS,xS]
     simp[hpos,hneg];ring
    rw[hpair0];simp only[zero_mul,add_zero];rfl }
lemma o1 (R:Type*)[CR R] (n k:ℕ) (hk:1<=k) :
 fB (xe R k (zK n) (zL n) (b8 n) (b9 n) (xO n)):= by
 cases k with
 | zero=>omega
 | succ m=>
  exact tL R (m+1) (zK n) (zL n)
   (b8 n) (b9 n) (xO n)
   (vM R n (m+1)) (vK R n (m+1))
   (vM R n m) (vK R n m)
lemma u9 (R:Type*)[CR R] (n k:ℕ) (hk:1<=k) :
 fB (wB R k (zK n) (zL n) (b8 n) (b9 n) (xO n)):= by
 cases k with
 | zero=>omega
 | succ m=>
  exact tM R (m+1) (zK n) (zL n)
   (b8 n) (b9 n) (xO n)
   (vL R n (m+1)) (vJ R n (m+1))
   (vL R n m) (vJ R n m)
def g2 (R:Type*)[CR R] (n k:ℕ) (hk:1<=k) :
 SH R (k+1) (zX (n+1)) ≃ₗ[R] SH R k (zX n):=
 (lOB _ (o1 R n k hk)).trans (b0 R n k).symm
def e9 (R:Type*)[CR R] (n k:ℕ) (hk:1<=k) :
 RC R (k+1) (zX (n+1)) ∅ ≃ₗ[R] RC R k (zX n) ∅:=
 (lOB _ (u9 R n k hk)).symm.trans (b6 R n k)
lemma o2 (R:Type*)[CR R]{n:ℕ} (hn:1<=n)
 (D:e8 R n)
 (φ:RC R (n+1) (zX (n+1)) ∅) (α:SH R (n+1) (zX (n+1))) :
 c5 R (n+1) (zX (n+1)) φ α =
  ((e9 R n n hn).trans D.diagC) φ*((g2 R n n hn).trans D.diagH) α:= by
 obtain ⟨a,rfl⟩:=(u9 R n n hn).2 φ;rw[ul];have kF:=vv R n n a
  ((b0 R n n).symm (xe R n (zK n) (zL n) (b8 n) (b9 n) (xO n) α))
 rw[(b0 R n n).apply_symm_apply] at kF;rw[kF,D.kron_diag];have hc:(e9 R n n hn)
  (wB R n (zK n) (zL n) (b8 n) (b9 n) (xO n) a) =
  b6 R n n a:=
  cA (b6 R n n)
   ((lOB _ (u9 R n n hn)).symm_apply_apply a)
 change D.diagC (b6 R n n a)*_=D.diagC ((e9 R n n hn) _)*_;rw[hc];rfl
def vw (R:Type*)[CR R]{n:ℕ} (hn:1<=n)
 (D:e8 R n):e8 R (n+1):=
 { h0:=i2 R n
   h0_eq:=λ _=>rfl
   c0:=i3 R n
   diagH:=(g2 R n n hn).trans D.diagH
   diagC:=(e9 R n n hn).trans D.diagC
   zeroH:=λ k hk0 hkn=> by
    match k with
    | 0=>exact absurd rfl hk0
    | 1=>
     refine ⟨λ a b=>?_⟩
     have h0:∀ x:SH R 1 (zX (n+1)),x=0:=λ x=> by
      have hcomp:=yK R 0 (zK n) (zL n) (b8 n) (b9 n) (xO n) x;let δx:=xe R 0 (zK n) (zL n) (b8 n) (b9 n) (xO n) x
      have haug0:zO R (zX n) ((b0 R n 0).symm δx)=0:= by
       have h1:=cA (λ p=>f5 R n p.1) hcomp;rw[i4] at h1;change zO R ↥(zK n) (zv R 0 _ δx)=0 at h1;rw[v1] at h1;exact (u8 R n δx).trans h1
      have hδ0:δx=0:=(b0 R n 0).symm.injective (by
       rw[mZ];exact D.h0.injective (by rw[D.h0_eq,haug0,mZ]))
      have kT:=vk R 0 (zK n) (zL n)
       (b8 n) (b9 n) (xO n)
       (vM R n 0) (vK R n 0)
      exact kT (hδ0.trans (mZ _).symm)
     rw[h0 a,h0 b]
    | m+2=>
     have:=D.zeroH (m+1) (by omega) (by omega)
     exact (g2 R n (m+1) (by omega)).injective.subsingleton
   zeroC:=λ k hk0 hkn=> by
    match k with
    | 0=>exact absurd rfl hk0
    | 1=>
     refine ⟨λ a b=>?_⟩
     have h0:∀ x:RC R 1 (zX (n+1)) ∅,x=0:=λ x=> by
      obtain ⟨c,hψ⟩:=vl R 0 (zK n) (zL n)
       (b8 n) (b9 n) (xO n)
       (vL R n 0) (vJ R n 0) x
      have hconn_n:∃ p0:zX n,∀ y:zX n,∃ γ:C(uI,zX n),γ 0=p0/\γ 1=y:= by
       cases n with
       | zero=>omega
       | succ m=>exact v2 m
      obtain ⟨p0,hp₀⟩:=hconn_n;let eC_n:=zQ R p0 hp₀;let r:=eC_n (b6 R n 0 c)
      have hψ_im:e5 R 0 (zK n) (zL n) ((c9 R n).symm r,0)=c:= by
       apply (b6 R n 0).injective;apply eC_n.injective
       change xg R (zX n) p0
        (b6 R n 0 (c8 R 0 (⟨λ y=>⟨y.1,y.2.1⟩,csv.subtype_mk _⟩ :
         C(↥(zK n∩zL n),↥(zK n))) (λ _ h=>h.elim) ((c9 R n).symm r)+-0))=r
       rw[nZ,aZ,i5,n3];have h2:b6 R n 0 (yl R ↥(zK n∩zL n) r)=yl R (zX n) r:=rfl;rw[h2];exact tF R (zX n) p0 r
      rw[<- hψ,<- hψ_im];exact i1 R 0 _ _ _ _ _ _
     rw[h0 a,h0 b]
    | m+2=>
     have:=D.zeroC (m+1) (by omega) (by omega)
     exact (e9 R n (m+1) (by omega)).injective.subsingleton
   kron_diag:=o2 R hn D }
def o3 (R:Type*)[CR R]:e8 R 3:=
 vw R (by norm_num) (vw R (by norm_num) (o0 R))
lemma yI {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
 (x:E) {R₁:ℝ} (hR1:0 < R₁) :
 ∃ (p:↥(ball x R₁)) (H:C(uI × ↥(ball x R₁),↥(ball x R₁))),
  (∀ y,H (0,y)=p)/\(∀ y,H (1,y)=y):= by
 let p:↥(ball x R₁):=⟨x,mBS hR1⟩
 let H:C(uI × ↥(ball x R₁),↥(ball x R₁)):=
  ⟨λ ⟨t,y⟩=>⟨x+(t:ℝ)•(y.1-x),by
   rw[Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sNS,rNA,
    abs_of_nonneg t.2.1]
   have hy:‖y.1-x‖ < R₁:= by have:=y.2;rwa [Metric.mem_ball,dist_eq_norm] at this
   calc (t:ℝ)*‖y.1-x‖<=1*‖y.1-x‖:=
         mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg _)
    _ < R₁:= by linarith⟩,
   (continuous_const.add
    ((csv.comp continuous_fst).smul
     ((csv.comp continuous_snd).sub cCs))).subtype_mk _⟩
 exact ⟨p,H,λ y=>zN (by change x+(0:ℝ)•(y.1-x)=x;simp),
  λ y=>zN (by change x+(1:ℝ)•(y.1-x)=y.1;simp)⟩
structure LocalConvexData (R:Type*)[CR R]
 (x:E4) (K:Set (E4)) (R₁:ℝ) where
 subH:∀ k:ℕ,k ≠ 4->Sb (RH R k ↥(ball x R₁) {y|y.1∉K})
 subC:∀ k:ℕ,k ≠ 4->Sb (RC R k ↥(ball x R₁) {y|y.1∉K})
 diagH:RH R 4 ↥(ball x R₁) {y|y.1∉K} ≃ₗ[R] R
 diagC:RC R 4 ↥(ball x R₁) {y|y.1∉K} ≃ₗ[R] R
 kron_diag:∀ (φ:RC R 4 ↥(ball x R₁) {y|y.1∉K})
  (α:RH R 4 ↥(ball x R₁) {y|y.1∉K}),
  y3 R 4 ↥(ball x R₁) {y|y.1∉K} φ α=diagC φ*diagH α
def uK (R:Type*)[CR R]
 (x:E4) (K:Set (E4))
 (hKx:x∈K) (hconv:Convex ℝ K)
 {R0 R₁:ℝ} (hR0:0 < R0) (hR0₁:R0 < R₁) (qS:K⊆ball x R0) :
 LocalConvexData R x K R₁:= by
 let B:=↥(ball x R₁);let A:Set B:={y|y.1∉K};have hR1:0 < R₁:=lt_trans hR0 hR0₁;have qT:=yI x hR1;let pB:=cc qT;let HB:=cc (zP qT);have gM:=(zP (zP qT)).1;have gL:=(zP (zP qT)).2
 haveI hB_zero:∀ k:ℕ,Sb (SH R (k+1) B):=
  zG R pB HB gM gL
 haveI hBc_zero:∀ k:ℕ,Sb (RC R (k+1) B ∅):=
  uH R pB HB gM gL
 let eB0H:=ze R pB (wd pB HB gM gL);let eB0C:=zQ R pB (wd pB HB gM gL)
 let toDiff:C(↥A,↥(ball x R₁ \ K)):=
  ⟨λ y=>⟨y.1.1,⟨y.1.2,y.2⟩⟩,
   (csv.comp csv).subtype_mk _⟩
 let ofDiff:C(↥(ball x R₁ \ K),↥A):=
  ⟨λ y=>⟨⟨y.1,y.2.1⟩,y.2.2⟩,
   (csv.subtype_mk _).subtype_mk _⟩
 have gD:=ua x K hKx hconv hR0 hR0₁ qS;let f0:=cc gD;let g0:=cc (zP gD);let Hfg0:=cc (zP (zP gD));let Hgf0:=cc (zP (zP (zP gD)));have gO:=(zP (zP (zP (zP gD)))).1;have gN:=(zP (zP (zP (zP gD)))).2.1;have gr:=(zP (zP (zP (zP gD)))).2.2.1;have gq:=(zP (zP (zP (zP gD)))).2.2.2.1;let f:C(↥A,zX 3):=f0.comp toDiff;let g:C(zX 3,↥A):=ofDiff.comp g0
 let Hfg:C(uI × ↥A,↥A):=
  ofDiff.comp (Hfg0.comp (cPM (zR uI) toDiff))
 let eAH (k:ℕ):SH R k ↥A ≃ₗ[R] SH R k (zX 3):=
  zW R k f g Hfg
   (λ y=> by change ofDiff (Hfg0 (0,toDiff y))=ofDiff (g0 (f0 (toDiff y)));rw[gO])
   (λ y=> by change ofDiff (Hfg0 (1,toDiff y))=y;rw[gN];rfl)
   Hgf0 gr gq
 let eAC (k:ℕ):RC R k (zX 3) ∅ ≃ₗ[R] RC R k ↥A ∅:=
  zh R k (A:=∅) (B:=∅) f (λ _ h=>h.elim) g (λ _ h=>h.elim)
   Hfg (λ y=> by change ofDiff (Hfg0 (0,toDiff y))=ofDiff (g0 (f0 (toDiff y)));rw[gO])
   (λ y=> by change ofDiff (Hfg0 (1,toDiff y))=y;rw[gN];rfl) (λ _ _ h=>h.elim)
   Hgf0 gr gq (λ _ _ h=>h.elim)
 let S3:=o3 R
 have go:∃ a₀:↥A,∀ a:↥A,∃ γ:C(uI,↥A),γ 0=a₀/\γ 1=a:= by
  obtain ⟨u₀,hu0⟩:=v2 2;refine ⟨g u₀,λ a=>?_⟩
  obtain ⟨γ,hγ0,hγ1⟩:=hu0 (f a);let p1:Path (g u₀) (g (f a)):=⟨g.comp γ,cA g hγ0,cA g hγ1⟩
  let p2:Path (g (f a)) a:=
   ⟨⟨λ t=>Hfg (t,a),Hfg.continuous.comp (continuous_id.prodMk cCs)⟩,
    by change ofDiff (Hfg0 (0,toDiff a))=ofDiff (g0 (f0 (toDiff a)));rw[gO],
    by change ofDiff (Hfg0 (1,toDiff a))=a;rw[gN];rfl⟩
  let p:=p1.trans p2;exact ⟨p.toContinuousMap,p.source,p.target⟩
 let a₀:=cc go;have ha₀:=zP go
 have hbd_bij:fB (rC R 3 B A):= by
  refine ⟨?_,?_⟩
  · rw[injective_iff_map_eq_zero];intro d hβ
    obtain ⟨α,hα⟩:=vG R 3 B A d hβ;rw[sE α 0,mZ] at hα;exact hα.symm
  · intro α
    exact vQ R 3 B A α (sE _ _)
 have hcob_bij:fB (d3 R 3 B A):= by
  refine ⟨?_,?_⟩
  · rw[injective_iff_map_eq_zero];intro c hψ
    obtain ⟨φ,hφ⟩:=m7 R 3 B A c hψ;rw[sE φ 0,mZ] at hφ;exact hφ.symm
  · intro d
    exact u4 R 3 B A d (sE _ _)
 let diagH:RH R 4 B A ≃ₗ[R] R:=
  (lOB (rC R 3 B A) hbd_bij).trans ((eAH 3).trans S3.diagH)
 let diagC:RC R 4 B A ≃ₗ[R] R:=
  (lOB (d3 R 3 B A) hcob_bij).symm.trans ((eAC 3).symm.trans S3.diagC)
 refine ⟨?_,?_,diagH,diagC,?_⟩
 · intro k hk4
   match k with
   | 0=>
    refine ⟨λ a b=>?_⟩
    have h0:∀ z:RH R 0 B A,z=0:=λ z=> by
     have hsurj_abs:∃ α:SH R 0 B,f4 R 0 B A α=z:=
      inductionOn' z λ w=>⟨wS w.1 trivial,rfl⟩
     obtain ⟨α,hα⟩:=hsurj_abs;have gx:zv R 0 (iM:C(↥A,B))
      ((ze R a₀ ha₀).symm (eB0H α))=α:= by
      apply eB0H.injective
      change zO R B (zv R 0 _ _)=zO R B α;rw[v1];exact (ze R a₀ ha₀).apply_symm_apply _
     rw[<- hα,<- gx];exact m0 R 0 B A _
    rw[h0 a,h0 b]
   | 1=>
    refine ⟨λ a b=>?_⟩
    have h0:∀ z:RH R 1 B A,z=0:=λ z=> by
     have kT:zv R 0 (iM:C(↥A,B)) (rC R 0 B A z)=0:=
      m1 R 0 B A z
     have qs:zO R ↥A (rC R 0 B A z)=0:= by
      have:=cA (zO R B) kT
      rwa [v1,mZ] at this
     have hc0:rC R 0 B A z=0:=
      (ze R a₀ ha₀).injective (by rw[mZ];exact qs)
     obtain ⟨α,hα⟩:=vG R 0 B A z hc0;rw[sE α 0,mZ] at hα;exact hα.symm
    rw[h0 a,h0 b]
   | m+2=>
    by_cases hm:m=2
    · subst hm;exact absurd rfl hk4
    · refine ⟨λ a b=>?_⟩
      have h0:∀ z:RH R (m+2) B A,z=0:=λ z=> by
       have:=S3.zeroH (m+1) (by omega) (by omega)
       have hc0:rC R (m+1) B A z=0:=(eAH (m+1)).injective (sE _ _);obtain ⟨α,hα⟩:=vG R (m+1) B A z hc0;rw[sE α 0,mZ] at hα;exact hα.symm
      rw[h0 a,h0 b]
 · intro k hk4
   match k with
   | 0=>
    refine ⟨λ a b=>?_⟩
    have h0:∀ z:RC R 0 B A,z=0:=λ z=> by
     have kT:d0 R 0 B A (d8 R 0 B A z)=0:=m8 R 0 B A z
     have hev:xg R B a₀.1 (d8 R 0 B A z)=0:= by
      have h1:=cA (xg R ↥A a₀) kT;rw[mZ] at h1
      have h2:xg R ↥A a₀ (d0 R 0 B A (d8 R 0 B A z)) =
       xg R B a₀.1 (d8 R 0 B A z):=
       inductionOn' z λ _=>rfl
      exact h2.symm.trans h1
     have habs0:d8 R 0 B A z=0:= by
      apply eB0C.injective;rw[mZ]
      obtain ⟨γ,hγ0,hγ1⟩:=wd pB HB gM gL a₀.1;exact (zt R γ hγ0 hγ1 _).symm.trans hev
     refine inductionOn' z (λ φ hφ=>?_) habs0
     change zD _=0 at hφ;rw[sQz] at hφ;change zD φ=0;rw[sQz];exact hφ
    rw[h0 a,h0 b]
   | 1=>
    refine ⟨λ a b=>?_⟩
    have h0:∀ z:RC R 1 B A,z=0:=λ z=> by
     obtain ⟨c,hψ⟩:=u4 R 0 B A z (sE _ _);let r:=xg R ↥A a₀ c
     have jQ:d0 R 0 B A (eB0C.symm r)=c:= by
      apply (zQ R a₀ ha₀).injective
      change xg R ↥A a₀ (d0 R 0 B A (eB0C.symm r))=r
      have heq_const:eB0C.symm r=zD ⟨λ _=>r,
       ⟨λ _ h=>False.elim (h ⟨sV 0,rfl⟩),
        by ext J;change ∑ i:Fin 2,(-1:R) ^ i.1*r=0;simp[Fin.sum_univ_two]⟩⟩:= by
       apply eB0C.injective;rw[eB0C.apply_symm_apply];rfl
      rw[heq_const];rfl
     rw[<- hψ,<- jQ];exact m9 R 0 B A _
    rw[h0 a,h0 b]
   | m+2=>
    by_cases hm:m=2
    · subst hm;exact absurd rfl hk4
    · refine ⟨λ a b=>?_⟩
      have h0:∀ z:RC R (m+2) B A,z=0:=λ z=> by
       obtain ⟨c,hψ⟩:=u4 R (m+1) B A z (sE _ _)
       have:=S3.zeroC (m+1) (by omega) (by omega)
       have hψ0:c=0:=(eAC (m+1)).symm.injective (sE _ _);rw[<- hψ,hψ0,mZ]
      rw[h0 a,h0 b]
 · intro φ α
   obtain ⟨c,rfl⟩:=hcob_bij.2 φ;rw[n1]
   have jN:∀ (φs:RC R 3 (zX 3) ∅) (d:SH R 3 ↥A),
    c5 R 3 ↥A (eAC 3 φs) d=c5 R 3 (zX 3) φs (eAH 3 d):= by
    intro φs d;refine inductionOn' φs λ f'=>?_
    refine inductionOn' d λ z=>?_
    change z4 R 3 (yQ R 3 f f'.1) z.1=z4 R 3 f'.1 (sM R 3 f z.1);exact (vR f f'.1 z.1).symm
   have kF:=jN ((eAC 3).symm c) (rC R 3 B A α);rw[(eAC 3).apply_symm_apply] at kF;rw[kF,S3.kron_diag]
   have hc:diagC (d3 R 3 B A c)=S3.diagC ((eAC 3).symm c):= by
    change S3.diagC ((eAC 3).symm ((lOB (d3 R 3 B A) hcob_bij).symm (d3 R 3 B A c)))=_;congr 2;exact (lOB (d3 R 3 B A) hcob_bij).symm_apply_apply c
   rw[hc];rfl
lemma xQ {R:Type*}[CR R]{k:ℕ}{X:Type*}[TS X]
 {A B:Set X} (hAB:A⊆B):sc R k X A<=sc R k X B:=λ _ hc=>
 msI.mpr λ J hσ=>(msI.mp hc J hσ).trans hAB
def g3 (R:Type*)[CR R] (n:ℕ) {X:Type*}[TS X]
 (U V:Set X):RH R n X (U∩V) →ₗ[R] RH R n X U × RH R n X V:=
 LinearMap.prod
  (zu R n (zR X) λ _ hx=>hx.1)
  (-zu R n (zR X) λ _ hx=>hx.2)
lemma vm {R:Type*}[CR R]{k:ℕ}
 {X:Type*}[TS X]{A B:Set X} (hAB:A⊆B)
 (c:SC R k X) (hc:c∈sc R k X A) :
 zY c (xQ hAB hc)∈sc R k ↥B (Subtype.val ⁻¹' A):= by
 rw[zY,Finsupp.sum];apply sSm2
 intro J hσ;have hA:=(msI.mp hc) J hσ;rw[dif_pos (hA.trans hAB)];apply sSm
 rw[msI];intro a hτ;have hne:=fMp hτ;unfold sG at hne;rw[fSA] at hne
 split_ifs at hne with heq
 · rw[<- heq];rintro _ ⟨t,rfl⟩;exact hA ⟨t,rfl⟩
 · simp at hne
def tk (R:Type*)[CR R] (n:ℕ) {X:Type*}[TS X]
 (U V:Set X) (hU:Ip U) (hV:Ip V) :
 RH R (n+1) X (U∪V) →ₗ[R] RH R n X (U∩V):= by
 let W:=↥(U∪V);let UW:Set W:=Subtype.val ⁻¹' U;let VW:Set W:=Subtype.val ⁻¹' V;let cU:=zJ UW VW
 have tt:∀ t:Bool,Ip (cU t):=λ t=> by
  cases t <;> [exact hV.preimage csv;exact hU.preimage csv]
 have hcov:∀ x:W,∃ t:Bool,x∈cU t:=λ x=> by
  rcases x.2 with hx|hx <;> [exact ⟨true,hx⟩;exact ⟨false,hx⟩]
 let a:C(W,X):=iM
 let f (z:↥(y6 R (n+1) X (U∪V))):SC R n X:=
  sM R n a (zj UW (zM R cU tt hcov n (zY (sB R n X z.1) z.2)))
 have hf_mem:∀ z,f z∈y6 R n X (U∩V):=λ z=> by
  cases n with
  | zero=>trivial
  | succ m=>
   change sB R m X (f z)∈sc R m X (U∩V);rw[<- wp];let uW:=zY (sB R (m+1) X z.1) z.2;let ρu:=zM R cU tt hcov (m+1) uW
   have kd:sB R m W ρu=0:= by
    have h0:sB R m W uW=0:= by
     apply xJ;rw[mZ]
     have hbn:=cA (λ g=>g uW) (x9 R m a);simp only[LinearMap.comp_apply] at hbn;rw[<- hbn,y1 _ z.2];exact cA (λ g:SC R (m+2) X →ₗ[R] SC R m X=>g z.1) (wE R m X)
    rw[yt,h0,mZ]
   have haU:f z∈sc R (m+1) X U:=
    w0 a (λ _ hx=>hx) (zx UW ρu)
   have hbV:sM R (m+1) a (ρu-zj UW ρu)∈sc R (m+1) X V:=
    w0 a (λ _ hx=>hx)
     (ye (yF cU tt hcov (m+1) uW))
   refine ⟨ys haU,?_⟩
   have heq:sB R m X (f z)=-sB R m X (sM R (m+1) a (ρu-zj UW ρu)):= by
    have hbn:=cA (λ g=>g ρu) (x9 R m a);simp only[LinearMap.comp_apply] at hbn
    have tw:sB R m X (sM R (m+1) a ρu)=0:= by rw[hbn,kd,mZ]
    have hsp:f z+sM R (m+1) a (ρu-zj UW ρu)=sM R (m+1) a ρu:= by dsimp only[f];rw[<- mA1];congr 1;abel
    have:=cA (sB R m X) hsp;rw[mA1,tw] at this
    exact eq_neg_of_add_eq_zero_left this
   rw[heq];exact sN _ (ys hbV)
 let toKer:↥(y6 R (n+1) X (U∪V)) →ₗ[R] ↥(y6 R n X (U∩V)):=
  { toFun:=λ z=>⟨f z,hf_mem z⟩
    map_add':=λ z₁ z₂=>zN (by
     have hp:zY (sB R n X (z₁+z₂).1) (z₁+z₂).2 =
      zY (sB R n X z₁.1) z₁.property+zY (sB R n X z₂.1) z₂.property:=
      xJ (by
       rw[y1 _ (z₁+z₂).2,mA1,
        y1 _ z₁.property,y1 _ z₂.property]
       exact mA1 _ _ _)
     dsimp only[f];rw[hp,mA1,mA1,mA1];rfl)
    map_smul':=λ r z=>zN (by
     have hp:zY (sB R n X (r•z).1) (r•z).2 =
      r•zY (sB R n X z.1) z.2:=
      xJ (by
       rw[y1 _ (r•z).2,mS1,
        y1 _ z.2]
       exact mS1 _ _ _)
     dsimp only[f];rw[hp,mS1,mS1,mS1];rfl) }
 exact Submodule.mapQ _ _ toKer (by
  intro z hz;obtain ⟨w,u,hu,hwu⟩:=mem_rIm_iff.mp hz;let uW:=zY u hu
  have kR:zY (sB R n X z.1) z.2=sB R n W uW:=
   xJ (by
    rw[y1 _ z.2];have hbn:=cA (λ g=>g uW) (x9 R n a);simp only[LinearMap.comp_apply] at hbn
    rw[<- hbn,y1 _ hu,show z.1=sB R (n+1) X w+u from hwu,mA1,
     show sB R n X (sB R (n+1) X w)=0 from
      cA (λ g:SC R (n+2) X →ₗ[R] SC R n X=>g w) (wE R n X),
     zA])
  let ρu:=zM R cU tt hcov (n+1) uW;let uU:=zj UW ρu;let uV:=ρu-uU
  have jY:f z-sB R n X (sM R (n+1) a uU)∈sc R n X (U∩V):= by
   rw[<- wp]
   have h1:f z∈sc R n X U:=
    w0 a (λ _ hx=>hx) (zx UW _)
   have h2:sB R n X (sM R (n+1) a uU)∈sc R n X U:=
    ys (w0 a (λ _ hx=>hx) (zx UW _))
   refine ⟨sSb _ h1 h2,?_⟩
   have hρbd:zM R cU tt hcov n (zY (sB R n X z.1) z.2)=sB R n W ρu:= by rw[kR,yt]
   have hV1:sM R n a (zM R cU tt hcov n (zY (sB R n X z.1) z.2) -
    zj UW (zM R cU tt hcov n (zY (sB R n X z.1) z.2))) ∈
    sc R n X V:=
    w0 a (λ _ hx=>hx)
     (ye (yF cU tt hcov n _))
   have hV2:sB R n X (sM R (n+1) a uV)∈sc R n X V:=
    ys (w0 a (λ _ hx=>hx)
     (ye (yF cU tt hcov (n+1) uW)))
   have heq:f z-sB R n X (sM R (n+1) a uU) =
    sB R n X (sM R (n+1) a uV) -
    sM R n a (zM R cU tt hcov n (zY (sB R n X z.1) z.2) -
     zj UW (zM R cU tt hcov n (zY (sB R n X z.1) z.2))):= by
    have hbn:=cA (λ g=>g ρu) (x9 R n a);simp only[LinearMap.comp_apply] at hbn
    have hsum1:sM R n a (sB R n W ρu)=sB R n X (sM R (n+1) a uU)+sB R n X (sM R (n+1) a uV):= by rw[<- hbn,<- mA1 (sB R n X),<- mA1 (sM R (n+1) a)];congr 2;dsimp only[uV];abel
    dsimp only[f];rw[hρbd,mSb (sM R n a),hsum1];abel
   rw[heq];exact sSb _ hV2 hV1
  change f z∈w1 R n X (U∩V)
  rw[mem_rIm_iff];exact ⟨sM R (n+1) a uU,f z-sB R n X (sM R (n+1) a uU),jY,by abel⟩)
lemma j0 (R:Type*)[CR R] (n:ℕ) {X:Type*}[TS X]
 (U V:Set X) (hU:Ip U) (hV:Ip V)
 (α:RH R n X (U∩V)) (hα:g3 R n U V α=0) :
 ∃ a:RH R (n+1) X (U∪V),tk R n U V hU hV a=α:= by
 refine inductionOn' α (λ z hz=>?_) hα
 have h1:zu R n (zR X) (λ _ hx=>hx.1) (mk'' z)=0:=cA Prod.fst hz;have h2:-(zu R n (zR X) (λ _ hx=>hx.2) (mk'' z))=0:=cA Prod.snd hz;rw[neg_eq_zero] at h2;change zD _=0 at h1 h2;rw[sQz] at h1 h2;obtain ⟨wU,u,hu,hwu⟩:=mem_rIm_iff.mp h1;obtain ⟨wV,v,hv,hwv⟩:=mem_rIm_iff.mp h2
 have hwu':sB R n X wU+u=z.1:=
  hwu.symm.trans (by change sM R n (zR X) z.1=z.1;rw[sMi];rfl)
 have hwv':sB R n X wV+v=z.1:=
  hwv.symm.trans (by change sM R n (zR X) z.1=z.1;rw[sMi];rfl)
 have jd:sB R n X (wV-wU)=u-v:= by rw[mSb];have e1:sB R n X wU=z.1-u:=eq_sub_of_add_eq hwu';have e2:sB R n X wV=z.1-v:=eq_sub_of_add_eq hwv';rw[e1,e2];abel
 have kC:wV-wU∈y6 R (n+1) X (U∪V):= by
  change sB R n X (wV-wU)∈sc R n X (U∪V);rw[jd];exact sSb _ (xQ sUL hu) (xQ sUR hv)
 refine ⟨ub (wV-wU) kC,?_⟩
 change zD _=zD _;rw[sQe];let W:=↥(U∪V);let UW:Set W:=Subtype.val ⁻¹' U;let VW:Set W:=Subtype.val ⁻¹' V;let cU:=zJ UW VW
 have tt:∀ t:Bool,Ip (cU t):=λ t=> by
  cases t <;> [exact hV.preimage csv;exact hU.preimage csv]
 have hcov:∀ x:W,∃ t:Bool,x∈cU t:=λ x=> by
  rcases x.2 with hx|hx <;> [exact ⟨true,hx⟩;exact ⟨false,hx⟩]
 let c:C(W,X):=iM
 have qW:zY u (xQ sUL hu)∈sc R n W UW:=
  vm sUL u hu
 have qV:zY v (xQ sUR hv)∈sc R n W VW:=
  vm sUR v hv
 have hsm_tot:zY (sB R n X (wV-wU)) kC∈yn R cU n:= by
  have hp:zY (sB R n X (wV-wU)) kC =
   zY u (xQ sUL hu) -
   zY v (xQ sUR hv):=
   xJ (by
    rw[mSb (sM R n c)]
    calc sM R n c (zY (sB R n X (wV-wU)) kC)
     = sB R n X (wV-wU):=y1 _ kC
     _= u-v:=jd
     _= sM R n c (zY u (xQ sUL hu)) - sM R n c (zY v (xQ sUR hv)):= by
         rw[y1 u _,y1 v _])
  rw[hp];exact sSb _ (mIS true qW) (mIS false qV)
 have gz:zj UW (zY u (xQ sUL hu)) =
  zY u (xQ sUL hu):= by
  rw[zj,fLA]
  conv_rhs=>rw[<- Finsupp.sum_single (zY u (xQ sUL hu)),Finsupp.sum]
  apply fC rfl;intro J hσ;dsimp only
  rw[if_pos ((msI.mp qW) J hσ)];simp[sG]
 have hsf_v_mem:sM R n c (zj UW (zY v (xQ sUR hv))) ∈
  sc R n X (U∩V):= by
  rw[<- wp];refine ⟨w0 c (λ _ hx=>hx) (zx UW _),?_⟩
  have hV':zj UW (zY v (xQ sUR hv))∈sc R n W VW:= by
   rw[msI];intro J hσ;rw[zj,fLA] at hσ;obtain ⟨b,hτ,hσb⟩:=Finset.mem_biUnion.mp (Finsupp.support_sum hσ);have hτV:=(msI.mp qV) b hτ;have hne:=fMp hσb;rw[fSm] at hne
   by_cases hU':range b⊆UW
   · rw[if_pos hU'] at hne;unfold sG at hne;rw[fSA] at hne
     split_ifs at hne with heq <;> [rwa [<- heq];simp at hne]
   · rw[if_neg hU'] at hne;simp at hne
  exact w0 c (λ _ hx=>hx) hV'
 have kl:sM R n c (zj UW (zM R cU tt hcov n (zY (sB R n X (wV-wU)) kC))) =
  u-sM R n c (zj UW (zY v (xQ sUR hv))):= by
  rw[xs cU tt hcov hsm_tot]
  have hp:zY (sB R n X (wV-wU)) kC =
   zY u (xQ sUL hu) -
   zY v (xQ sUR hv):=
   xJ (by
    rw[mSb (sM R n c)]
    calc sM R n c (zY (sB R n X (wV-wU)) kC)
     = sB R n X (wV-wU):=y1 _ kC
     _= u-v:=jd
     _= sM R n c (zY u (xQ sUL hu)) - sM R n c (zY v (xQ sUR hv)):= by
         rw[y1 u _,y1 v _])
  rw[hp,mSb,gz,mSb,y1 u _]
 change sM R n c (zj UW (zM R cU tt hcov n (zY (sB R n X (wV-wU)) kC))) -
  z.1∈w1 R n X (U∩V)
 rw[kl,mem_rIm_iff]
 refine ⟨-wU,-sM R n c (zj UW (zY v (xQ sUR hv))),
  sN _ hsf_v_mem,?_⟩
 rw[map_neg];rw[<- hwu'];abel
lemma o4 (R:Type*)[CR R] (n:ℕ)
 {X:Type*}[TS X]{A B:Set X} (hAB:A⊆B)
 (α:RH R (n+1) X A) :
 rC R n X B (zu R (n+1) (zR X) (λ _ hx=>hAB hx) α) =
 zv R n ⟨λ y=>⟨y.1,hAB y.2⟩,csv.subtype_mk _⟩
  (rC R n X A α):= by
 let incl:C(↥A,↥B):=⟨λ y=>⟨y.1,hAB y.2⟩,csv.subtype_mk _⟩;refine inductionOn' α λ z=>?_
 change zD _=zD _;congr 1;apply zN;apply xJ
 have hz1:sB R n X (sM R (n+1) (zR X) z.1)∈sc R n X B:= by rw[sMi,lI];exact xQ hAB z.2
 change sM R n (iM:C(↥B,X))
  (zY (sB R n X (sM R (n+1) (zR X) z.1)) hz1) =
  sM R n (iM:C(↥B,X))
   (sM R n incl (zY (sB R n X z.1) z.2))
 rw[y1 _ hz1,sMi,lI,<- lC,<- yR]
 have hcomp_val:(iM:C(↥B,X)).comp incl =
  (iM:C(↥A,X)):=rfl
 rw[hcomp_val,y1 _ z.2]
lemma wk (R:Type*)[CR R]
 {M:Type*}[TS M][T2Space M]
 (e:OH M (E4))
 {x:M} (hx:x∈e.source) {C:Set (E4)}
 (hCcomp:IC C) (jm:Convex ℝ C) (hxC:e x∈C)
 {R0 R₁:ℝ} (hR0:0 < R0) (hR0₁:R0 < R₁)
 (hCR0:C⊆ball (e x) R0) (hR1t:ball (e x) R₁⊆e.target) :
 let K:Set M:=e.source∩e ⁻¹' C
 (∀ i:ℕ,i ≠ 4->Sb (RH R i M Kᶜ)) /\
 fB (zu R 4 (zR M)
  (Set.compl_subset_compl.mpr (sSs ⟨hx,hxC⟩)) :
  RH R 4 M Kᶜ →ₗ[R] RH R 4 M {x}ᶜ):= by
 intro K
 have hKeq:K=e.symm '' C:= by
  ext y;constructor
  · rintro ⟨hy,hCy⟩;exact ⟨e y,hCy,e.left_inv hy⟩
  · rintro ⟨z,hz,rfl⟩;have hzt:=hR1t (Metric.ball_subset_ball hR0₁.le (hCR0 hz))
    exact ⟨e.map_target hzt,by simpa [e.right_inv hzt] using hz⟩
 have hKcomp:IC K:= by rw[hKeq];exact hCcomp.image_of_continuousOn (e.continuousOn_symm.mono (hCR0.trans (Metric.ball_subset_ball hR0₁.le |>.trans hR1t)))
 let U:Set M:=e.source∩e ⁻¹' ball (e x) R₁;have hUopen:Ip U:=e.isOpen_inter_preimage mOB;have hKU:K⊆U:=λ y ⟨hy,hCy⟩=>⟨hy,Metric.ball_subset_ball hR0₁.le (hCR0 hCy)⟩;let B:=↥(ball (e x) R₁)
 let toB:C(↥U,B):=⟨λ y=>⟨e y.1,y.2.2⟩,
  (e.continuousOn.comp_continuous csv (λ y=>y.2.1)).subtype_mk _⟩
 let fromB:C(B,↥U):=⟨λ z=>⟨e.symm z.1,⟨e.map_target (hR1t z.2),
  by simp[e.right_inv (hR1t z.2),z.2]⟩⟩,
  (e.continuousOn_symm.comp_continuous csv (λ z=>hR1t z.2)).subtype_mk _⟩
 have hfb:∀ y:↥U,fromB (toB y)=y:=λ y=>zN (e.left_inv y.2.1);have hbf:∀ z:B,toB (fromB z)=z:=λ z=>zN (e.right_inv (hR1t z.2))
 let eHom (S:Set (E4)) (hSC:S⊆ball (e x) R₁) (i:ℕ) :
  RH R i ↥U (Subtype.val ⁻¹' (e.source∩e ⁻¹' S)ᶜ) ≃ₗ[R]
   RH R i B {z|z.1∉S}:=
  lO
   (zu R i toB (λ y hy=> by intro hS;exact hy ⟨y.2.1,hS⟩))
   (zu R i fromB (λ z hz=> by
    intro hmem;exact hz (by rw[<- e.right_inv (hR1t z.2)];exact hmem.2)))
   (by apply lE;intro α;refine inductionOn' α λ z=>?_
       change zD _=zD _;congr 1;apply zN;change sM R i toB (sM R i fromB z.1)=z.1
       rw[<- lC,<- yR,
        show toB.comp fromB=zR B from cE hbf,sMi];rfl)
   (by apply lE;intro α;refine inductionOn' α λ z=>?_
       change zD _=zD _;congr 1;apply zN;change sM R i fromB (sM R i toB z.1)=z.1
       rw[<- lC,<- yR,
        show fromB.comp toB=zR ↥U from cE hfb,sMi];rfl)
 let eExcK (i:ℕ):=yW R i U K hUopen hKcomp.isClosed.isOpen_compl hKU;let eExcx (i:ℕ):=yW R i U {x} hUopen isClosed_singleton.isOpen_compl
  (sSs ⟨hx,mBS (lt_trans hR0 hR0₁)⟩)
 let LK:=uK R (e x) C hxC jm hR0 hR0₁ hCR0;refine ⟨λ i hi=>?_,?_⟩
 · have:=LK.subH i hi
   exact ((eExcK i).symm.trans (eHom C (hCR0.trans (Metric.ball_subset_ball hR0₁.le)) i)).injective.subsingleton
 ·
  let incl_ball:RH R 4 B {z|z.1∉C} →ₗ[R] RH R 4 B {z|z.1 ≠ e x}:=
   zu R 4 (zR B)
    (λ z (hz:z.1∉C) (heq:z.1=e x)=>hz (by rwa [heq]))
  have hball_bij:fB incl_ball:= by
   have gC:=ua (e x) C hxC jm hR0 hR0₁ hCR0;have gB:=ua (e x) {e x} rfl (convex_singleton _) hR0 hR0₁
    (sSs (mBS hR0))
   let fC0:=cc gC;let gC0:=cc (zP gC);let HfgC0:=cc (zP (zP gC));let HgfC0:=cc (zP (zP (zP gC)));have hCsp:=zP (zP (zP (zP gC)));let fx0:=cc gB;let gx0:=cc (zP gB);let Hfgx0:=cc (zP (zP gB));let Hgfx0:=cc (zP (zP (zP gB)));have hxsp:=zP (zP (zP (zP gB)));let AC:Set B:={z|z.1∉C};let Ax:Set B:={z|z.1 ≠ e x}
   let incl:C(↥AC,↥Ax):=⟨λ y=>⟨y.1,λ heq=>y.2 (by rwa [heq])⟩,
    csv.subtype_mk _⟩
   let toC:C(↥AC,↥(ball (e x) R₁ \ C)):=
    ⟨λ y=>⟨y.1.1,⟨y.1.2,y.2⟩⟩,(csv.comp csv).subtype_mk _⟩
   let ofC:C(↥(ball (e x) R₁ \ C),↥AC):=
    ⟨λ y=>⟨⟨y.1,y.2.1⟩,y.2.2⟩,(csv.subtype_mk _).subtype_mk _⟩
   let tox:C(↥Ax,↥(ball (e x) R₁ \ {e x})):=
    ⟨λ y=>⟨y.1.1,⟨y.1.2,y.2⟩⟩,(csv.comp csv).subtype_mk _⟩
   let ofx:C(↥(ball (e x) R₁ \ {e x}),↥Ax):=
    ⟨λ y=>⟨⟨y.1,y.2.1⟩,y.2.2⟩,(csv.subtype_mk _).subtype_mk _⟩
   have hcomm_f:(fx0.comp tox).comp incl=fC0.comp toC:=
    cE λ y=>zN
     ((hxsp.2.2.2.2 (tox (incl y))).trans (hCsp.2.2.2.2 (toC y)).symm)
   have jp:∀ k:ℕ,Sb (SH R (k+1) B):= by
    obtain ⟨pB,HB,gM,gL⟩:=yI (e x) (lt_trans hR0 hR0₁);exact zG R pB HB gM gL
   have hbdC_bij:fB (rC R 3 B AC):=
    ⟨by rw[injective_iff_map_eq_zero];intro a hβ
        obtain ⟨α,hα⟩:=vG R 3 B AC a hβ
        have:=jp 3;rw[sE α 0,mZ] at hα;exact hα.symm,
     λ α=>vQ R 3 B AC α (have:=jp 2;sE _ _)⟩
   have hbdx_bij:fB (rC R 3 B Ax):=
    ⟨by rw[injective_iff_map_eq_zero];intro a hβ
        obtain ⟨α,hα⟩:=vG R 3 B Ax a hβ
        have:=jp 3;rw[sE α 0,mZ] at hα;exact hα.symm,
     λ α=>vQ R 3 B Ax α (have:=jp 2;sE _ _)⟩
   have hcomm_bd:∀ α:RH R 4 B AC,
    rC R 3 B Ax (incl_ball α)=zv R 3 incl (rC R 3 B AC α):=
    o4 R 3 (show AC⊆Ax from λ z hz heq=>hz (by rwa [heq]))
   let eC:=zW R 3 (fC0.comp toC) (ofC.comp gC0)
    (ofC.comp (HfgC0.comp (cPM (zR uI) toC)))
    (λ y=> by change ofC (HfgC0 (0,toC y))=ofC (gC0 (fC0 (toC y)));rw[hCsp.1])
    (λ y=> by change ofC (HfgC0 (1,toC y))=y;rw[hCsp.2.1];rfl)
    HgfC0 hCsp.2.2.1 hCsp.2.2.2.1
   let ex:=zW R 3 (fx0.comp tox) (ofx.comp gx0)
    (ofx.comp (Hfgx0.comp (cPM (zR uI) tox)))
    (λ y=> by change ofx (Hfgx0 (0,tox y))=ofx (gx0 (fx0 (tox y)));rw[hxsp.1])
    (λ y=> by change ofx (Hfgx0 (1,tox y))=y;rw[hxsp.2.1];rfl)
    Hgfx0 hxsp.2.2.1 hxsp.2.2.2.1
   have hincl_bij:fB (zv R 3 incl):= by
    have:⇑ex ∘ ⇑(zv R 3 incl)=⇑eC:=funext λ a=> by
     change (zv R 3 (fx0.comp tox)).comp (zv R 3 incl) a=zv R 3 (fC0.comp toC) a;rw[<- u5,hcomm_f]
    exact (ex.bijective.of_comp_iff' (zv R 3 incl)).mp (by rw[this];exact eC.bijective)
   exact (hbdx_bij.of_comp_iff' incl_ball).mp (by
    rw[show ⇑(rC R 3 B Ax) ∘ ⇑incl_ball=⇑(zv R 3 incl) ∘ ⇑(rC R 3 B AC) from funext hcomm_bd];exact hincl_bij.comp hbdC_bij)
  let hxK:x∈K:=⟨hx,hxC⟩
  let incl_M:RH R 4 M Kᶜ →ₗ[R] RH R 4 M {x}ᶜ:=
   zu R 4 (zR M)
    (Set.compl_subset_compl.mpr (sSs hxK))
  have htoB_x:∀ y∈Subtype.val ⁻¹' ({x}:Set M)ᶜ,toB y∈({z|z.1 ≠ e x}:Set B):=
   λ y hy heq=>hy (e.injOn y.2.1 hx heq)
  have hfromB_x:∀ z∈({z|z.1 ≠ e x}:Set B),fromB z∈Subtype.val ⁻¹' ({x}:Set M)ᶜ:=
   λ z hz heq=>hz (by
    have h1:e (e.symm z.1)=e x:=cA e heq
    rwa [e.right_inv (hR1t z.2)] at h1)
  let eHomx:RH R 4 ↥U (Subtype.val ⁻¹' ({x}:Set M)ᶜ) ≃ₗ[R]
   RH R 4 B {z|z.1 ≠ e x}:=
   lO
    (zu R 4 toB htoB_x) (zu R 4 fromB hfromB_x)
    (lE λ α=>inductionOn' α λ z=>
     cA zD (zN (by
      change sM R 4 toB (sM R 4 fromB z.1)=z.1
      rw[<- lC,<- yR,
       show toB.comp fromB=zR B from cE hbf,sMi];rfl)))
    (lE λ α=>inductionOn' α λ z=>
     cA zD (zN (by
      change sM R 4 fromB (sM R 4 toB z.1)=z.1
      rw[<- lC,<- yR,
       show fromB.comp toB=zR ↥U from cE hfb,sMi];rfl)))
  let eHomK:=eHom C (hCR0.trans (Metric.ball_subset_ball hR0₁.le)) 4
  have hsq:∀ α,eHomx ((eExcx 4).symm (incl_M α))=incl_ball (eHomK ((eExcK 4).symm α)):= by
   intro α;let α':=(eExcK 4).symm α;have hα:α=eExcK 4 α':=((eExcK 4).apply_symm_apply α).symm;rw[hα]
   have hcomm1:incl_M (eExcK 4 α') =
    eExcx 4 ((zu R 4 (zR ↥U)
     (λ y (hy:y.1∉K) (heq:y.1=x)=>hy (by rw[heq];exact hxK)) :
     RH R 4 ↥U (Subtype.val ⁻¹' Kᶜ) →ₗ[R]
      RH R 4 ↥U (Subtype.val ⁻¹' ({x}:Set M)ᶜ)) α'):=
    inductionOn' α' λ z=>cA zD (zN (by
     change sM R 4 (zR M) (sM R 4 iM z.1) =
      sM R 4 iM (sM R 4 (zR ↥U) z.1)
     rw[sMi,sMi];rfl))
   rw[hcomm1,(eExcx 4).symm_apply_apply,(eExcK 4).symm_apply_apply α'];exact inductionOn' α' λ z=>cA zD (zN (by
    change sM R 4 toB (sM R 4 (zR ↥U) z.1) =
     sM R 4 (zR B) (sM R 4 toB z.1)
    rw[sMi,sMi];rfl))
  have hbij_rhs:fB (λ α=>incl_ball (eHomK ((eExcK 4).symm α))):=
   hball_bij.comp (eHomK.bijective.comp (eExcK 4).symm.bijective)
  have hbij_l:=eHomx.bijective.comp (eExcx 4).symm.bijective
  exact (hbij_l.of_comp_iff' incl_M).mp (by
   have heq_fn:(⇑eHomx ∘ ⇑(eExcx 4).symm) ∘ ⇑incl_M =
    λ α=>incl_ball (eHomK ((eExcK 4).symm α)):=funext hsq
   rw[heq_fn];exact hbij_rhs)
def xd (R:Type*)[CR R] (i:ℕ)
 {M:Type*}[TS M]{S T:Set M} (h:S=T) :
 RH R i M S ≃ₗ[R] RH R i M T:= by
 subst h;exact LinearEquiv.refl R _
lemma uf (R:Type*)[CR R] (i:ℕ)
 {M:Type*}[TS M]{P Q S:Set M} (h:P=Q)
 (h1:∀ y∈Q,y∈S) (h2:∀ y∈P,y∈S) (x:RH R i M P) :
 zu R i (zR M) h1 (xd R i h x) =
 zu R i (zR M) h2 x:= by
 subst h;rfl
def LP (R:Type*)[CR R]{M:Type*}[TS M] (K:Set M):Prop:=
 (∀ i:ℕ,4 < i->Sb (RH R i M Kᶜ)) /\
 (∀ α:RH R 4 M Kᶜ,
  (∀ (x:M) (hx:x∈K),
   (zu R 4 (zR M)
    (λ y (hy:y∈Kᶜ) (heq:(zR M) y∈({x}:Set M))=>
     hy (by have:y=x:=heq;rwa [this])) :
    RH R 4 M Kᶜ →ₗ[R] RH R 4 M {x}ᶜ) α=0)->α=0)
lemma ta (R:Type*)[CR R]{M:Type*}[TS M] :
 LP R (∅:Set M):= by
 have hsub:∀ i:ℕ,Sb (RH R i M (∅:Set M)ᶜ):=λ i=>
  ⟨λ a b=> by
   have hz:∀ α:RH R i M (∅:Set M)ᶜ,α=0:=λ α=>
    inductionOn' α λ z=> by
     change zD z=0;rw[sQz];change z.1∈w1 R i M (∅:Set M)ᶜ
     exact mem_rIm_iff.mpr ⟨0,z.1,msI.mpr λ _ _ _ _=>Set.notMem_empty _,by simp⟩
   rw[hz a,hz b]⟩
 exact ⟨λ i _=>hsub i,λ α _=>(hsub 4).elim α 0⟩
lemma tb (R:Type*)[CR R]
 {M:Type*}[TS M][T2Space M]
 (e:OH M (E4))
 {x₀:M} (_hx0:x₀∈e.source) {C:Set (E4)}
 (hCcomp:IC C) (jm:Convex ℝ C)
 {R0 R₁:ℝ} (hR0:0 < R0) (h4:4*R0<=R₁)
 (hCR0:C⊆ball (e x₀) R0) (hR1t:ball (e x₀) R₁⊆e.target) :
 LP R (e.source∩e ⁻¹' C):= by
 by_cases hne:C.Nonempty
 · obtain ⟨c,hc⟩:=hne
   have hct:c∈e.target:=hR1t (Metric.ball_subset_ball (by linarith) (hCR0 hc))
   have ki:dist c (e x₀) < R0:=hCR0 hc
   have hC2:C⊆ball c (2*R0):=λ y hy=> by
    calc dist y c<=dist y (e x₀)+dist (e x₀) c:=dist_triangle _ _ _
     _ < R0+R0:=add_lt_add (hCR0 hy) (by rwa [dist_comm])
     _= 2*R0:= by ring
   have hB3:ball c (3*R0)⊆e.target:=λ y hy=>hR1t (by
    calc dist y (e x₀)<=dist y c+dist c (e x₀):=dist_triangle _ _ _
     _ < 3*R0+R0:=add_lt_add hy ki
     _<= R₁:= by linarith)
   have hx:e.symm c∈e.source:=e.map_target hct;have hex:e (e.symm c)=c:=e.right_inv hct
   have hxC:e (e.symm c)∈C:= by rwa [hex]
   have h:=wk R e hx hCcomp jm hxC
    (by linarith:0 < 2*R0) (by linarith:2*R0 < 3*R0) (by rwa [hex]) (by rwa [hex])
   refine ⟨λ i hi=>h.1 i (Nat.ne_of_gt hi),λ α hα=>?_⟩
   exact h.2.1 ((hα (e.symm c) ⟨hx,hxC⟩).trans (mZ _).symm)
 · rw[Set.not_nonempty_iff_eq_empty.mp hne]
   simp only[Set.preimage_empty,Set.inter_empty];exact ta R
lemma ti (R:Type*)[CR R]
 {M:Type*}[TS M]{A B:Set M}
 (hA:IsClosed A) (hB:IsClosed B)
 (hLA:LP R A) (hLB:LP R B) (hLAB:LP R (A∩B)) :
 LP R (A∪B):= by
 have kZ:(A∪B)ᶜ=Aᶜ∩Bᶜ:=Set.compl_union A B;have jR:(A∩B)ᶜ=Aᶜ∪Bᶜ:=Set.compl_inter A B;refine ⟨λ i hi=>⟨λ a b=>?_⟩,λ α hα=>?_⟩
 · match i with
   | 0=>omega
   | m+1=>
    have h0:∀ γ:RH R (m+1) M (A∪B)ᶜ,γ=0:=λ γ=> by
     let eU:=xd R (m+1) kZ;let eI:=xd R (m+2) jR
     have qq:g3 R (m+1) Aᶜ Bᶜ (eU γ)=0:=
      Prod.ext ((hLA.1 (m+1) hi).elim _ _) ((hLB.1 (m+1) hi).elim _ _)
     obtain ⟨c,hβ⟩:=j0 R (m+1) Aᶜ Bᶜ hA.isOpen_compl hB.isOpen_compl (eU γ) qq
     have:=hLAB.1 (m+2) (by omega)
     have hsub:Sb (RH R (m+2) M (Aᶜ∪Bᶜ)):=eI.symm.injective.subsingleton;apply eU.injective;rw[mZ,<- hβ,hsub.elim c 0,mZ]
    rw[h0 a,h0 b]
 · let eU:=xd R 4 kZ
   let eI:=xd R 5 jR;have qX:∀ {C:Set M} (hCA:C⊆A∪B) (hLC:LP R C)
    (hsub:∀ y∈(A∪B)ᶜ,(zR M) y∈Cᶜ),
    zu R 4 (zR M) hsub α=0:=λ {C} hCA hLC hsub=>
    hLC.2 _ λ x hx=> by
     have hcomp:(zu R 4 (zR M)
      (λ y (hy:y∈Cᶜ) (heq:(zR M) y∈({x}:Set M))=>
       hy (by have:y=x:=heq;rwa [this])) :
      RH R 4 M Cᶜ →ₗ[R] RH R 4 M {x}ᶜ)
      (zu R 4 (zR M) hsub α) =
      (zu R 4 (zR M)
       (λ y (hy:y∈(A∪B)ᶜ) (heq:(zR M) y∈({x}:Set M))=>
        hy (by have:y=x:=heq;rw[this];exact hCA hx)) :
       RH R 4 M (A∪B)ᶜ →ₗ[R] RH R 4 M {x}ᶜ) α:=
      inductionOn' α λ z=> by
       change zD _=zD _;congr 1;apply zN
       change sM R 4 (zR M) (sM R 4 (zR M) z.1) =
        sM R 4 (zR M) z.1
       rw[sMi];rfl
     rw[hcomp];exact hα x (hCA hx)
   have qq:g3 R 4 Aᶜ Bᶜ (eU α)=0:= by
    have ha:=qX sUL hLA (λ _ hy h=>hy (Or.inl h));have hb:=qX sUR hLB (λ _ hy h=>hy (Or.inr h));apply Prod.ext
    · change zu R 4 (zR M) (λ _ hy=>hy.1) (eU α)=0
      rw[uf R 4 kZ (λ _ hy=>hy.1) (λ _ hy h=>hy (Or.inl h)) α,ha]
    · change -(zu R 4 (zR M) (λ _ hy=>hy.2) (eU α))=0
      rw[uf R 4 kZ (λ _ hy=>hy.2) (λ _ hy h=>hy (Or.inr h)) α,hb,nZ]
   obtain ⟨c,hβ⟩:=j0 R 4 Aᶜ Bᶜ hA.isOpen_compl hB.isOpen_compl (eU α) qq
   have:=hLAB.1 5 (by omega)
   have hsub:Sb (RH R 5 M (Aᶜ∪Bᶜ)):=eI.symm.injective.subsingleton;apply eU.injective;rw[mZ,<- hβ,hsub.elim c 0,mZ]
lemma tA (R:Type*)[CR R]
 {M:Type*}[TS M][T2Space M]
 (e:OH M (E4))
 {x₀:M} (hx₀:x₀∈e.source) {R0 R₁:ℝ} (hR0:0 < R0) (h4:4*R0<=R₁)
 (hR1t:ball (e x₀) R₁⊆e.target)
 {b:Type*} (s:Finset b) (C:b->Set (E4))
 (hcomp:∀ j∈s,IC (C j)) (hconv:∀ j∈s,Convex ℝ (C j))
 (hsub:∀ j∈s,C j⊆ball (e x₀) R0) :
 LP R (e.source∩e ⁻¹' (⋃ j∈s,C j)):= by
 classical
 have kx:∀ (D:Set (E4)),IC D ->
  D⊆ball (e x₀) R0->IsClosed (e.source∩e ⁻¹' D):=λ D hDc hDs=> by
  have heq:e.source∩e ⁻¹' D=e.symm '' D:= by
   ext y;constructor
   · rintro ⟨hy,hDy⟩;exact ⟨e y,hDy,e.left_inv hy⟩
   · rintro ⟨z,hz,rfl⟩;have hzt:=hR1t (Metric.ball_subset_ball (by linarith) (hDs hz))
     exact ⟨e.map_target hzt,by rw[mem_preimage,e.right_inv hzt];exact hz⟩
  rw[heq];exact (hDc.image_of_continuousOn
   (e.continuousOn_symm.mono (hDs.trans ((Metric.ball_subset_ball (by linarith)).trans hR1t)))).isClosed
 induction s using Finset.induction_on generalizing C with
 | empty=>
  simp only[Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,Set.preimage_empty,Set.inter_empty];exact ta R
 | @insert a t hat ih=>
  have hCa_comp:=hcomp a (Finset.mem_insert_self a t);have hCa_conv:=hconv a (Finset.mem_insert_self a t);have jo:=hsub a (Finset.mem_insert_self a t)
  have hsplit:e.source∩e ⁻¹' (⋃ j∈insert a t,C j) =
   (e.source∩e ⁻¹' C a)∪(e.source∩e ⁻¹' (⋃ j∈t,C j)):= by
   ext y;simp[Finset.mem_insert];tauto
  have hinter:(e.source∩e ⁻¹' C a)∩(e.source∩e ⁻¹' (⋃ j∈t,C j)) =
   e.source∩e ⁻¹' (⋃ j∈t,(C a∩C j)):= by
   ext y;simp only[Set.mem_inter_iff,mem_preimage,Set.mem_iUnion];tauto
  rw[hsplit];refine ti R (kx (C a) hCa_comp jo)
   (kx (⋃ j∈t,C j) (t.isCompact_biUnion λ j hj=>hcomp j (Finset.mem_insert_of_mem hj))
    (Set.iUnion₂_subset λ j hj=>hsub j (Finset.mem_insert_of_mem hj)))
   (tb R e hx₀ hCa_comp hCa_conv hR0 h4 jo hR1t)
   (ih C (λ j hj=>hcomp j (Finset.mem_insert_of_mem hj))
    (λ j hj=>hconv j (Finset.mem_insert_of_mem hj))
    (λ j hj=>hsub j (Finset.mem_insert_of_mem hj))) ?_
  rw[hinter];exact ih (λ j=>C a∩C j)
   (λ j hj=>hCa_comp.inter_right (hcomp j (Finset.mem_insert_of_mem hj)).isClosed)
   (λ j hj=>hCa_conv.inter (hconv j (Finset.mem_insert_of_mem hj)))
   (λ j hj=>inter_subset_left.trans jo)
lemma ts (R:Type*)[CR R]
 {M:Type*}[TS M][T2Space M]
 (e:OH M (E4))
 {x₀:M} (hx₀:x₀∈e.source) {R0 R₁:ℝ} (hR0:0 < R0) (h4:4*R0<=R₁)
 (hR1t:ball (e x₀) R₁⊆e.target)
 {A:Set M} (hAcomp:IC A) (gF:A⊆e.source∩e ⁻¹' ball (e x₀) R0) :
 LP R A:= by
 have jQ:∀ (i:ℕ) (α:RH R (i+1) M Aᶜ),
  ∃ (d:Type) (s:Finset d) (c:d->E4) (δ:d->ℝ)
   (αK:RH R (i+1) M (e.source∩e ⁻¹' (⋃ j∈s,closedBall (c j) (δ j)))ᶜ)
   (hAK:A⊆e.source∩e ⁻¹' (⋃ j∈s,closedBall (c j) (δ j))),
   (∀ j∈s,0 < δ j/\e.symm (c j)∈A /\
    closedBall (c j) (δ j)⊆ball (e x₀) R0) /\
   (zu R (i+1) (zR M)
    (Set.compl_subset_compl.mpr hAK) αK=α):= by
  intro i α;refine inductionOn' α λ z=>?_
  let S:Set M:=⋃ J∈(sB R i M z.1).support,range J;have hScomp:IC S:=Finset.isCompact_biUnion _ λ J _=>isCompact_range J.continuous;have hSA:S⊆Aᶜ:=Set.iUnion₂_subset λ J hσ=>(msI.mp z.2) J hσ;let U':Set M:=(e.source∩e ⁻¹' ball (e x₀) R0) \ S;have hU'open:Ip U':=(e.isOpen_inter_preimage mOB).sdiff hScomp.isClosed;have hAU':A⊆U':=λ y hy=>⟨gF hy,λ hS=>hSA hS hy⟩;let C:Set (E4):=e '' A;have hCcomp:IC C:=hAcomp.image_of_continuousOn (e.continuousOn.mono λ y hy=>(gF hy).1);have hCeU:C⊆e '' U':=image_mono hAU'
  have heU_open:Ip (e '' U'):= by
   have:e '' U'=e.target∩e.symm ⁻¹' U':= by
    ext p;constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨e.map_source hy.1.1,by rw[mem_preimage,e.left_inv hy.1.1];exact hy⟩
    · rintro ⟨hp,hUp⟩;exact ⟨e.symm p,hUp,e.right_inv hp⟩
   rw[this];exact e.isOpen_inter_preimage_symm hU'open
  have hrad:∀ p:C,∃ r:ℝ,0 < r/\closedBall p.1 r⊆e '' U':=λ p=> by
   obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp heU_open p.1 (hCeU p.2);exact ⟨ε / 2,half_pos hε,(mCB (half_lt_self hε)).trans hball⟩
  choose r q5 q4 using hrad
  obtain ⟨s,hs⟩:=hCcomp.elim_finite_subcover (λ p:C=>ball p.1 (r p))
   (λ _=>mOB)
   (λ p hp=>Set.mem_iUnion.mpr ⟨⟨p,hp⟩,mBS (q5 ⟨p,hp⟩)⟩)
  let K:Set M:=e.source∩e ⁻¹' (⋃ p∈s,closedBall p.1 (r p))
  have hAK:A⊆K:=λ y hy=>
   ⟨(gF hy).1,by
    obtain ⟨p,hp,hball⟩:=Set.mem_iUnion₂.mp (hs ⟨y,hy,rfl⟩)
    exact Set.mem_iUnion₂.mpr ⟨p,hp,mBO hball⟩⟩
  have hSK:S⊆Kᶜ:=λ y hSy hKy=> by
   obtain ⟨p,hp,hcb⟩:=Set.mem_iUnion₂.mp hKy.2;obtain ⟨u,hu,heu⟩:=q4 p hcb
   have:u=y:= by rw[<- e.left_inv hu.1.1,heu,e.left_inv hKy.1]
   exact hu.2 (this ▸ hSy)
  have hzK:z.1∈y6 R (i+1) M Kᶜ:=
   msI.mpr λ J hσ=>
    (Set.subset_iUnion₂ (s:=λ J (_:J∈(sB R i M z.1).support)=>range J) J hσ).trans hSK
  refine ⟨C,s,Subtype.val,r,ub z.1 hzK,hAK,?_,?_⟩
  · intro p hp
    obtain ⟨yA,hyA,hyAe⟩:=p.2
    have kn:closedBall p.1 (r p)⊆ball (e x₀) R0:=λ q hq=> by
     obtain ⟨u,hu,rfl⟩:=q4 p hq;exact hu.1.2
    exact ⟨q5 p,by rw[<- hyAe,e.left_inv (gF hyA).1];exact hyA,kn⟩
  · change zD _=zD z
    congr 1;apply zN;change sM R (i+1) (zR M) z.1=z.1;rw[sMi];rfl
 refine ⟨λ i hi=>⟨λ a b=>?_⟩,λ α hα=>?_⟩
 · match i with
   | 0=>omega
   | m+1=>
    have h0:∀ γ:RH R (m+1) M Aᶜ,γ=0:=λ γ=> by
     obtain ⟨d,s,c,δ,αK,hAK,kh,jG⟩:=jQ m γ;have hLK:=tA R e hx₀ hR0 h4 hR1t s
      (λ j=>closedBall (c j) (δ j))
      (λ _ _=>isCompact_closedBall _ _)
      (λ _ _=>convex_closedBall _ _)
      (λ j hj=>(kh j hj).2.2)
     have h0K:αK=0:=(hLK.1 (m+1) hi).elim αK 0;rw[<- jG,h0K,mZ]
    rw[h0 a,h0 b]
 · obtain ⟨d,s,c,δ,αK,hAK,kh,jG⟩:=jQ 3 α
   let K:Set M:=e.source∩e ⁻¹' (⋃ j∈s,closedBall (c j) (δ j));have hLK:=tA R e hx₀ hR0 h4 hR1t s
    (λ j=>closedBall (c j) (δ j))
    (λ _ _=>isCompact_closedBall _ _)
    (λ _ _=>convex_closedBall _ _)
    (λ j hj=>(kh j hj).2.2)
   have hαK0:αK=0:=hLK.2 αK λ y hy=> by
    obtain ⟨j,hj,hyj⟩:=Set.mem_iUnion₂.mp hy.2;let Dj:Set M:=e.source∩e ⁻¹' closedBall (c j) (δ j);have qj:e.symm (c j)∈A:=(kh j hj).2.1;have ga:e.symm (c j)∈e.source:=(gF qj).1;have gl:c j∈ball (e x₀) R0:=(kh j hj).2.2 (mMS (kh j hj).1.le)
    have jb:e (e.symm (c j))=c j:=e.right_inv (hR1t (Metric.ball_subset_ball (by linarith) gl))
    have hxjDj:e.symm (c j)∈Dj:=⟨ga,by rw[mem_preimage,jb];exact mMS (kh j hj).1.le⟩
    have hDjK:Dj⊆K:=λ w hw=>⟨hw.1,Set.mem_iUnion₂.mpr ⟨j,hj,hw.2⟩⟩;have ki:dist (c j) (e x₀) < R0:=gl
    have hC2:closedBall (c j) (δ j)⊆ball (c j) (2*R0):=λ q hq=> by
     calc dist q (c j)<=dist q (e x₀)+dist (e x₀) (c j):=dist_triangle _ _ _
      _ < R0+R0:=add_lt_add ((kh j hj).2.2 hq) (by rwa [dist_comm])
      _= 2*R0:= by ring
    have hB3:ball (c j) (3*R0)⊆e.target:=λ q hq=>hR1t (by
     calc dist q (e x₀)<=dist q (c j)+dist (c j) (e x₀):=dist_triangle _ _ _
      _ < 3*R0+R0:=add_lt_add hq ki
      _<= R₁:= by linarith)
    have hchart:=wk R e ga (isCompact_closedBall _ _) (convex_closedBall _ _)
     (by rw[jb];exact mMS (kh j hj).1.le)
     (by linarith:0 < 2*R0) (by linarith:2*R0 < 3*R0)
     (by rwa [jb]) (by rwa [jb])
    have hDj0:zu R 4 (zR M) (Set.compl_subset_compl.mpr hDjK) αK=0:= by
     apply hchart.2.1;rw[mZ]
     have h1:(zu R 4 (zR M)
      (Set.compl_subset_compl.mpr (sSs hxjDj)) :
       RH R 4 M Djᶜ →ₗ[R] RH R 4 M {e.symm (c j)}ᶜ)
      (zu R 4 (zR M) (Set.compl_subset_compl.mpr hDjK) αK) =
      (zu R 4 (zR M)
       (λ w (hw:w∈Aᶜ) (heq:(zR M) w∈({e.symm (c j)}:Set M))=>
        hw (by have:w=e.symm (c j):=heq;rw[this];exact qj)) :
       RH R 4 M Aᶜ →ₗ[R] RH R 4 M {e.symm (c j)}ᶜ) α:= by
      rw[<- jG];refine inductionOn' αK λ z=>
       cA zD (zN (by
        change sM R 4 (zR M) (sM R 4 (zR M) z.1) =
         sM R 4 (zR M) (sM R 4 (zR M) z.1)
        rfl))
     rw[h1];exact hα _ qj
    have h2:(zu R 4 (zR M)
     (λ w (hw:w∈Kᶜ) (heq:(zR M) w∈({y}:Set M))=>
      hw (by have:w=y:=heq;rwa [this])) :
     RH R 4 M Kᶜ →ₗ[R] RH R 4 M {y}ᶜ) αK =
     (zu R 4 (zR M)
      (Set.compl_subset_compl.mpr (sSs (⟨hy.1,hyj⟩:y∈Dj))) :
       RH R 4 M Djᶜ →ₗ[R] RH R 4 M {y}ᶜ)
      (zu R 4 (zR M) (Set.compl_subset_compl.mpr hDjK) αK):=
     inductionOn' αK λ z=> by
      change zD _=zD _;congr 1;apply zN
      change sM R 4 (zR M) z.1 =
       sM R 4 (zR M) (sM R 4 (zR M) z.1)
      rw[sMi];rfl
    rw[h2,hDj0,mZ]
   rw[<- jG,hαK0,mZ]
theorem tY (R:Type*)[CR R]
 {M:Type*}[TS M][T2Space M]
 [CS (E4) M]
 {A:Set M} (hA:IC A) :
 LP R A:= by
 have hchart_rad:∀ x:M,∃ R0 R₁:ℝ,0 < R0/\4*R0<=R₁ /\
  ball (chartAt (E4) x x) R₁ ⊆
   (chartAt (E4) x).target:=λ x=> by
  let e:=chartAt (E4) x;obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp e.open_target (e x)
   (e.map_source (mem_chart_source _ x))
  exact ⟨ε / 4,ε,by linarith,by linarith,hball⟩
 choose R0 R₁ hR0 h4 hR1t using hchart_rad
 let W:M->Set M:=λ x=>
  (chartAt (E4) x).source ∩
   (chartAt (E4) x) ⁻¹' ball (chartAt (E4) x x) (R0 x)
 have kN:∀ x:M,Ip (W x):=λ x=>
  (chartAt (E4) x).isOpen_inter_preimage mOB
 have hmemW:∀ x:M,x∈W x:=λ x=>
  ⟨mem_chart_source _ x,mBS (hR0 x)⟩
 have qa:∀ {K:Set M} (x:M),IC K->K⊆W x->LP R K:=
  λ x hKc hKW=>ts R (chartAt _ x) (mem_chart_source _ x)
   (hR0 x) (h4 x) (hR1t x) hKc hKW
 have hloc_fin:∀ (s:Finset M) (K:Set M),IC K->K⊆⋃ x∈s,W x->LP R K:= by
  intro s;induction s using Finset.induction_on with
  | empty=>
   intro K _ hK;simp only[Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,
    Set.subset_empty_iff] at hK;rw[hK];exact ta R
  | @insert a t hat ih=>
   intro K hKc hKsub;let U:=W a;let V:=⋃ x∈t,W x;have hUopen:Ip U:=kN a;have gS:Ip V:=isOpen_biUnion λ x _=>kN x
   have jr:∀ (p:M) (G:Set M),Ip G->p∈G ->
    ∃ O:Set M,Ip O/\p∈O/\IC (closure O)/\closure O⊆G:=λ p G hG hpG=> by
    let ep:=chartAt (E4) p;have qB:=mem_chart_source (E4) p;obtain ⟨δ,hδ,hδsub⟩:=Metric.isOpen_iff.mp
     (ep.isOpen_image_of_subset_source (hG.inter ep.open_source) iR)
     (ep p) ⟨p,⟨hpG,qB⟩,rfl⟩
    let O:=ep.source∩ep ⁻¹' ball (ep p) (δ / 2)
    have kD:closedBall (ep p) (δ / 2)⊆ep.target:=λ z hz=> by
     obtain ⟨w,hw,rfl⟩:=hδsub (mCB (half_lt_self hδ) hz);exact ep.map_source hw.2
    have hcl_eq:ep.source∩ep ⁻¹' closedBall (ep p) (δ / 2) =
     ep.symm '' closedBall (ep p) (δ / 2):= by
     ext y;constructor
     · rintro ⟨hy,hby⟩;exact ⟨ep y,hby,ep.left_inv hy⟩
     · rintro ⟨z,hz,rfl⟩
       exact ⟨ep.map_target (kD hz),by rw[mem_preimage,ep.right_inv (kD hz)];exact hz⟩
    have hKcl_comp:IC (ep.source∩ep ⁻¹' closedBall (ep p) (δ / 2)):= by rw[hcl_eq];exact (isCompact_closedBall _ _).image_of_continuousOn (ep.continuousOn_symm.mono kD)
    have hO_cl:closure O⊆ep.source∩ep ⁻¹' closedBall (ep p) (δ / 2):=
     closure_minimal (λ y ⟨hy,hby⟩=>⟨hy,mBO hby⟩) hKcl_comp.isClosed
    exact ⟨O,ep.isOpen_inter_preimage mOB,
     ⟨qB,mBS (half_pos hδ)⟩,
     hKcl_comp.of_isClosed_subset isClosed_closure hO_cl,
     hO_cl.trans λ y ⟨hy,hby⟩=> by
      obtain ⟨w,hw,hew⟩:=hδsub (mCB (half_lt_self hδ) hby)
      have:w=y:= by rw[<- ep.left_inv hw.2,hew,ep.left_inv hy]
      exact this ▸ hw.1⟩
   have qo:∀ p:K,∃ O:Set M,Ip O/\p.1∈O/\IC (closure O) /\
    (closure O⊆U\/closure O⊆V):=λ p=> by
    have hpUV:p.1∈U∪V:= by have:=hKsub p.2;simpa [U,V,Finset.mem_insert] using this
    rcases hpUV with hpU|hpV
    · obtain ⟨O,h1,h2,h3,h4⟩:=jr p.1 U hUopen hpU;exact ⟨O,h1,h2,h3,Or.inl h4⟩
    · obtain ⟨O,h1,h2,h3,h4⟩:=jr p.1 V gS hpV;exact ⟨O,h1,h2,h3,Or.inr h4⟩
   choose O jh gU hO_cl gT using qo
   obtain ⟨r,hr⟩:=hKc.elim_finite_subcover O jh
    (λ y hy=>Set.mem_iUnion.mpr ⟨⟨y,hy⟩,gU ⟨y,hy⟩⟩)
   classical
   let rU:=r.filter λ p=>closure (O p)⊆U;let rV:=r.filter λ p=>¬ closure (O p)⊆U;let K1:=K∩⋃ p∈rU,closure (O p);let K2:=K∩⋃ p∈rV,closure (O p);have qM:IsClosed K1:=hKc.isClosed.inter (isClosed_biUnion_finset λ _ _=>isClosed_closure);have gW:IsClosed K2:=hKc.isClosed.inter (isClosed_biUnion_finset λ _ _=>isClosed_closure);have hK1_comp:IC K1:=hKc.of_isClosed_subset qM iL;have hK2_comp:IC K2:=hKc.of_isClosed_subset gW iL
   have qg:K1⊆U:=λ y hy=> by
    obtain ⟨p,hp,hpy⟩:=Set.mem_iUnion₂.mp hy.2;exact (Finset.mem_filter.mp hp).2 hpy
   have hK2_V:K2⊆V:=λ y hy=> by
    obtain ⟨p,hp,hpy⟩:=Set.mem_iUnion₂.mp hy.2;exact (gT p).resolve_left (Finset.mem_filter.mp hp).2 hpy
   have hK_eq:K=K1∪K2:= by
    ext y;constructor
    · intro hy
      obtain ⟨p,hp,hpy⟩:=Set.mem_iUnion₂.mp (hr hy)
      by_cases hU':closure (O p)⊆U
      · exact Or.inl ⟨hy,Set.mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hU'⟩,subset_closure hpy⟩⟩
      · exact Or.inr ⟨hy,Set.mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hU'⟩,subset_closure hpy⟩⟩
    · rintro (⟨hy,_⟩|⟨hy,_⟩) <;> exact hy
   rw[hK_eq];exact ti R qM gW
    (qa a hK1_comp qg) (ih K2 hK2_comp hK2_V)
    (qa a (hK1_comp.inter_right gW) (inter_subset_left.trans qg))
 obtain ⟨s,hs⟩:=hA.elim_finite_subcover W kN (λ x _=>Set.mem_iUnion.mpr ⟨x,hmemW x⟩);exact hloc_fin s A hA hs
lemma tc {R:Type*}[CR R]{b:Type*}{X:Type*}
 [TS X] (cU:b->Set X) (tt:∀ i,Ip (cU i))
 (hcov:∀ x,∃ i,x∈cU i) {k:ℕ}{c:SC R k X}
 (hc:c∈yn R cU k):sD R cU tt hcov k c=0:= by
 have ty:∀ J:SS k X,(∃ i,range J⊆cU i)->sD R cU tt hcov k (sG J)=0:= by intro J hσ;rw[d7,vj cU tt hcov hσ];rfl
 have hmem:∀ (i:b) (x:SC R k X),x∈sc R k X (cU i)->sD R cU tt hcov k x=0:= by
  intro i x hx
  rw[<- Finsupp.sum_single x,Finsupp.sum,mSm];exact Finset.sum_eq_zero λ J hσ=> by
   have hs:Finsupp.single J (x J)=x J•sG J:= by ext a;simp[sG,Finsupp.single_apply]
   rw[hs,LinearMap.map_smul,ty J ⟨i,(msI.mp hx) J hσ⟩,sSZ]
 exact Submodule.iSup_induction (p:=λ i=>sc R k X (cU i))
  (motive:=λ x=>sD R cU tt hcov k x=0) hc hmem (mZ _)
  (λ _ _ h₁ h₂=> by rw[mA1,h₁,h₂,aZ])
lemma o5 (R:Type*)[CR R]{X:Type*}[TS X]
 (U V:Set X) (hU:Ip U) (hV:Ip V)
 (αU:RH R 4 X U) (αV:RH R 4 X V)
 (heq:(zu R 4 (zR X) (λ _ hx=>Or.inl hx):RH R 4 X U →ₗ[R] RH R 4 X (U∪V)) αU =
  (zu R 4 (zR X) (λ _ hx=>Or.inr hx):RH R 4 X V →ₗ[R] RH R 4 X (U∪V)) αV) :
 ∃ α:RH R 4 X (U∩V),
  (zu R 4 (zR X) (λ _ hx=>hx.1):RH R 4 X (U∩V) →ₗ[R] RH R 4 X U) α=αU /\
  (zu R 4 (zR X) (λ _ hx=>hx.2):RH R 4 X (U∩V) →ₗ[R] RH R 4 X V) α=αV:= by
 refine inductionOn' αU (λ zU=>inductionOn' αV (λ zV h=>?_)) heq
 have kH:zU.1-zV.1∈w1 R 4 X (U∪V):= by
  have h0:zD
   (⟨zU.1-zV.1,
    sSb _ (xQ sUL zU.2)
     (xQ sUR zV.2)⟩ :
    ↥(y6 R 4 X (U∪V)))=(0:RH R 4 X (U∪V)):= by
   have h1:(zD
    (⟨zU.1-zV.1,
     sSb _ (xQ sUL zU.2)
      (xQ sUR zV.2)⟩ :
     ↥(y6 R 4 X (U∪V))):RH R 4 X (U∪V)) =
    (zu R 4 (zR X) (λ _ hx=>Or.inl hx):RH R 4 X U →ₗ[R] RH R 4 X (U∪V)) (mk'' zU) -
    (zu R 4 (zR X) (λ _ hx=>Or.inr hx):RH R 4 X V →ₗ[R] RH R 4 X (U∪V)) (mk'' zV):=
    cA zD (zN (by
     change zU.1-zV.1=sM R 4 (zR X) zU.1-sM R 4 (zR X) zV.1
     rw[sMi];rfl))
   rw[h1,sub_eq_zero];exact h
  rw[sQz] at h0;exact h0
 obtain ⟨w,u,hu,hwu⟩:=mem_rIm_iff.mp kH;let W:=↥(U∪V);let UW:Set W:=Subtype.val ⁻¹' U;let VW:Set W:=Subtype.val ⁻¹' V;let cU:=zJ UW VW
 have tt:∀ t:Bool,Ip (cU t):=λ t=> by
  cases t <;> [exact hV.preimage csv;exact hU.preimage csv]
 have hcov:∀ x:W,∃ t:Bool,x∈cU t:=λ x=> by
  rcases x.2 with hx|hx <;> [exact ⟨true,hx⟩;exact ⟨false,hx⟩]
 let c:C(W,X):=iM;let uW:=zY u hu
 have jy:sB R 3 W uW∈yn R cU 3:= by
  have kR:sB R 3 W uW =
   zY (sB R 3 X zU.1) (xQ sUL zU.2) -
   zY (sB R 3 X zV.1) (xQ sUR zV.2):=
   xJ (by
    have hbn:=cA (λ g=>g uW) (x9 R 3 c);simp only[LinearMap.comp_apply] at hbn
    rw[<- hbn,mSb (sM R 3 c),y1 u hu,
     y1 _ _,y1 _ _]
    have h1:=cA (sB R 3 X) hwu
    rw[mSb,mA1,
     show sB R 3 X (sB R 4 X w)=0 from
      cA (λ g:SC R 5 X →ₗ[R] SC R 3 X=>g w) (wE R 3 X),
     zA] at h1
    exact h1.symm)
  rw[kR];exact sSb _
   (mIS true (vm sUL _ zU.2))
   (mIS false (vm sUR _ zV.2))
 let ρu:=zM R cU tt hcov 4 uW;let d:=sM R 5 c (sD R cU tt hcov 4 uW);let a:=sM R 4 c (zj UW ρu);let b:=sM R 4 c (ρu-zj UW ρu);have haU:a∈sc R 4 X U:=w0 c (λ _ hx=>hx) (zx UW ρu)
 have hbV:b∈sc R 4 X V:=
  w0 c (λ _ hx=>hx) (ye (yF cU tt hcov 4 uW))
 have hρ_eq:a+b=u-sB R 4 X d:= by
  have hsp:a+b=sM R 4 c ρu:= by dsimp only[a,b];rw[<- mA1];congr 1;abel
  have hρW:ρu=uW-sB R 4 W (sD R cU tt hcov 4 uW):= by
   change uW-sB R 4 W (sD R cU tt hcov 4 uW)-sD R cU tt hcov 3 (sB R 3 W uW)=_;rw[tc cU tt hcov jy,sZ0]
  rw[hsp,hρW,mSb];have hbn:=cA (λ g=>g (sD R cU tt hcov 4 uW)) (x9 R 4 c);simp only[LinearMap.comp_apply] at hbn;rw[y1 u hu,<- hbn]
 have gs:zU.1-a=zV.1+b+sB R 4 X (w+d):= by
  rw[mA1]
  have:zU.1-zV.1=sB R 4 X w+(a+b+sB R 4 X d):= by rw[hρ_eq];rw[hwu];abel
  calc zU.1-a=(zU.1-zV.1)+zV.1-a:= by abel
   _= zV.1+b+(sB R 4 X w+sB R 4 X d):= by rw[this];abel
 have kk:zU.1-a∈y6 R 4 X (U∩V):= by
  change sB R 3 X (zU.1-a)∈sc R 3 X (U∩V);rw[<- wp];refine ⟨sSb _ zU.2 (ys haU),?_⟩
  rw[gs,mA1,mA1,
   show sB R 3 X (sB R 4 X (w+d))=0 from
    cA (λ g:SC R 5 X →ₗ[R] SC R 3 X=>g (w+d)) (wE R 3 X),
   aZ]
  exact sA _ zV.2 (ys hbV)
 refine ⟨ub (zU.1-a) kk,?_,?_⟩
 · change zD _=zD zU;rw[sQe]
   change sM R 4 (zR X) (zU.1-a)-zU.1∈w1 R 4 X U
   rw[sMi,lI,mem_rIm_iff];exact ⟨0,-a,sN _ haU,by simp⟩
 · change zD _=zD zV;rw[sQe]
   change sM R 4 (zR X) (zU.1-a)-zV.1∈w1 R 4 X V
   rw[sMi,lI,mem_rIm_iff];exact ⟨w+d,b,hbV,by rw[gs];abel⟩
def v7 (R:Type*)[CR R]{M:Type*}[TS M] (x:M)
 (o:RH R 4 M {x}ᶜ):Prop:=
 ∀ a:RH R 4 M {x}ᶜ,∃! r:R,r•o=a
def yj (R:Type*)[CR R]{M:Type*}[TS M]
 {K:Set M}{x:M} (hx:x∈K):RH R 4 M Kᶜ →ₗ[R] RH R 4 M {x}ᶜ:=
 zu R 4 (zR M)
  (λ y (hy:y∈Kᶜ) (heq:(zR M) y∈({x}:Set M))=>
   hy (by change y=x at heq;rwa [heq]))
def xa (R:Type*)[CR R]{M:Type*}[TS M]
 {K L:Set M} (hLK:L⊆K):RH R 4 M Kᶜ →ₗ[R] RH R 4 M Lᶜ:=
 zu R 4 (zR M) (λ _ hy hL=>hy (hLK hL))
lemma yb (R:Type*)[CR R]{M:Type*}[TS M]
 {K L:Set M}{x:M} (hLK:L⊆K) (hx:x∈L) (α:RH R 4 M Kᶜ) :
 yj R hx (xa R hLK α)=yj R (hLK hx) α:=
 inductionOn' α λ z=>cA zD (zN (by
  change sM R 4 (zR M) (sM R 4 (zR M) z.1) =
   sM R 4 (zR M) z.1
  rw[sMi];rfl))
structure ROr (R:Type*)[CR R] (M:Type*)[TS M] where
 loc:∀ x:M,RH R 4 M {x}ᶜ
 isGen:∀ x:M,v7 R x (loc x)
 compat:∀ x:M,∃ (K:Set M) (a:RH R 4 M Kᶜ),
  IC K/\x∈interior K/\∀ (y:M) (hy:y∈K),yj R hy a=loc y
lemma tW (R:Type*)[CR R]{M:Type*}[TS M][T2Space M]
 [CS (E4) M] (x:M) :
 Nonempty (RH R 4 M {x}ᶜ ≃ₗ[R] R):= by
 let e:=chartAt (E4) x;have hx:=mem_chart_source (E4) x;obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx);let U:Set M:=e.source∩e ⁻¹' ball (e x) ε;have hUopen:Ip U:=e.isOpen_inter_preimage mOB;let B:=↥(ball (e x) ε)
 let toB:C(↥U,B):=⟨λ y=>⟨e y.1,y.2.2⟩,
  (e.continuousOn.comp_continuous csv (λ y=>y.2.1)).subtype_mk _⟩
 let fromB:C(B,↥U):=⟨λ z=>⟨e.symm z.1,⟨e.map_target (hball z.2),
  by simp[e.right_inv (hball z.2),z.2]⟩⟩,
  (e.continuousOn_symm.comp_continuous csv (λ z=>hball z.2)).subtype_mk _⟩
 have htoB:∀ y∈Subtype.val ⁻¹' ({x}:Set M)ᶜ,toB y∈({z|z.1 ≠ e x}:Set B):=
  λ y hy heq=>hy (e.injOn y.2.1 hx heq)
 have hfromB:∀ z∈({z|z.1 ≠ e x}:Set B),fromB z∈Subtype.val ⁻¹' ({x}:Set M)ᶜ:=
  λ z hz heq=>hz (by
   have h1:e (e.symm z.1)=e x:=cA e heq
   rwa [e.right_inv (hball z.2)] at h1)
 let eHom:RH R 4 ↥U (Subtype.val ⁻¹' ({x}:Set M)ᶜ) ≃ₗ[R] RH R 4 B {z|z.1 ≠ e x}:=
  lO (zu R 4 toB htoB) (zu R 4 fromB hfromB)
   (lE λ α=>inductionOn' α λ z=>cA zD (zN (by
    change sM R 4 toB (sM R 4 fromB z.1)=z.1
    rw[<- lC,<- yR,
     show toB.comp fromB=zR B from cE λ w=>zN (e.right_inv (hball w.2)),
     sMi];rfl)))
   (lE λ α=>inductionOn' α λ z=>cA zD (zN (by
    change sM R 4 fromB (sM R 4 toB z.1)=z.1
    rw[<- lC,<- yR,
     show fromB.comp toB=zR ↥U from cE λ w=>zN (e.left_inv w.2.1),
     sMi];rfl)))
 let ex:=yW R 4 U {x} hUopen isClosed_singleton.isOpen_compl
  (sSs ⟨hx,mBS hε⟩)
 let L:=uK R (e x) {e x} rfl (convex_singleton _) (half_pos hε) (half_lt_self hε)
  (sSs (mBS (half_pos hε)))
 exact ⟨ex.symm.trans (eHom.trans L.diagH)⟩
lemma wl {M:Type*}[TS M][T2Space M]
 [CS (E4) M]{x:M}{G:Set M} (hG:Ip G) (hxG:x∈G) :
 ∃ (e:OH M (E4)) (r:ℝ),
  x∈e.source/\0 < r/\ball (e x) (4*r)⊆e.target /\
  IC (e.source∩e ⁻¹' closedBall (e x) r) /\
  x∈interior (e.source∩e ⁻¹' closedBall (e x) r) /\
  (e.source∩e ⁻¹' closedBall (e x) r)⊆G:= by
 let e:=chartAt (E4) x;have hx:=mem_chart_source (E4) x;obtain ⟨δ,hδ,hδsub⟩:=Metric.isOpen_iff.mp
  (e.isOpen_image_of_subset_source (hG.inter e.open_source) iR)
  (e x) ⟨x,⟨hxG,hx⟩,rfl⟩
 let r:=δ / 4
 have kD:closedBall (e x) r⊆e.target:=λ z hz=> by
  obtain ⟨w,hw,rfl⟩:=hδsub (mCB (by dsimp[r];linarith) hz)
  exact e.map_source hw.2
 have heq:e.source∩e ⁻¹' closedBall (e x) r=e.symm '' closedBall (e x) r:= by
  ext y;constructor
  · rintro ⟨hy,hby⟩;exact ⟨e y,hby,e.left_inv hy⟩
  · rintro ⟨z,hz,rfl⟩;exact ⟨e.map_target (kD hz),by rw[mem_preimage,e.right_inv (kD hz)];exact hz⟩
 refine ⟨e,r,hx,by dsimp[r];linarith,?_,?_,?_,?_⟩
 · intro z hz;obtain ⟨w,hw,rfl⟩:=hδsub (by change dist z (e x) < δ;have:dist z (e x) < 4*r:=hz;dsimp[r] at this;linarith)
   exact e.map_source hw.2
 · rw[heq];exact (isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono kD)
 · exact mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset ((e.isOpen_inter_preimage mOB).mem_nhds ⟨hx,mBS (by dsimp[r];linarith)⟩)
     (λ y ⟨hy,hby⟩=>⟨hy,mBO hby⟩))
 · rintro y ⟨hy,hby⟩
   obtain ⟨w,hw,hew⟩:=hδsub (mCB (by dsimp[r];linarith) hby)
   have:w=y:= by rw[<- e.left_inv hw.2,hew,e.left_inv hy]
   exact this ▸ hw.1
def tj (M:Type*)[TS M][T2Space M]
 [CS (E4) M]:ROr (ZMod 2) M:= by
 let loc:∀ x:M,RH (ZMod 2) 4 M {x}ᶜ:=λ x=>
  (Classical.choice (tW (ZMod 2) x)).symm 1
 have ty:∀ x:M,v7 (ZMod 2) x (loc x):=λ x a=> by
  let φ:=Classical.choice (tW (ZMod 2) x);refine ⟨φ a,?_,λ r hr=>?_⟩
  · apply φ.injective;rw[mS1,show φ (loc x)=1 from φ.apply_symm_apply 1,sEM,sMO]
  · have:=cA φ hr;rw[mS1,show φ (loc x)=1 from φ.apply_symm_apply 1,sEM,sMO] at this;exact this
 have tz:∀ x (a:RH (ZMod 2) 4 M {x}ᶜ),a ≠ 0->a=loc x:=λ x a hne=> by
  obtain ⟨r,hr,_⟩:=ty x a
  fin_cases r
  · change (0:ZMod 2)•loc x=a at hr;rw[zS] at hr;exact absurd hr.symm hne
  · change (1:ZMod 2)•loc x=a at hr;rw[oS] at hr;exact hr.symm
 refine ⟨loc,ty,λ x=>?_⟩
 obtain ⟨e,r,hx,hr,h4r,hKcomp,hint,_⟩:=wl isOpen_univ (mem_univ x);let K:Set M:=e.source∩e ⁻¹' closedBall (e x) r;have hcx:=wk (ZMod 2) e hx (isCompact_closedBall _ _) (convex_closedBall _ _)
  (mMS hr.le) (by linarith:0 < 2*r) (by linarith:2*r < 4*r)
  (λ z hz=>mCB (by linarith) hz) h4r
 let b:RH (ZMod 2) 4 M Kᶜ:=(Equiv.ofBijective _ hcx.2).symm (loc x);refine ⟨K,b,hKcomp,hint,λ y hy=>tz y _ ?_⟩
 let hxK:x∈K:=⟨hx,mMS hr.le⟩
 have hμne:b ≠ 0:=λ h0=> by
  have hloc0:loc x=0:= by
   have:=(Equiv.ofBijective _ hcx.2).apply_symm_apply (loc x)
   change yj (ZMod 2) hxK b=loc x at this;rw[h0,mZ] at this;exact this.symm
  obtain ⟨_,_,hu⟩:=ty x 0
  exact zero_ne_one ((hu 0 (by simp)).trans (hu 1 (by simp[hloc0])).symm)
 have ki:dist (e y) (e x)<=r:=hy.2
 have qF:closedBall (e x) r⊆ball (e y) (2.5*r):=λ z hz=> by
  calc dist z (e y)<=dist z (e x)+dist (e x) (e y):=dist_triangle _ _ _
   _<= r+r:=add_le_add hz (by rwa [dist_comm])
   _ < 2.5*r:= by linarith
 have qN:ball (e y) (3*r)⊆e.target:=λ z hz=>h4r (by
  calc dist z (e x)<=dist z (e y)+dist (e y) (e x):=dist_triangle _ _ _
   _ < 3*r+r:=add_lt_add_of_lt_of_le hz ki
   _= 4*r:= by ring)
 have hcy:=wk (ZMod 2) e hy.1 (isCompact_closedBall _ _) (convex_closedBall _ _)
  hy.2 (by linarith:0 < 2.5*r) (by linarith:2.5*r < 3*r) qF qN
 exact λ hy0=>hμne (hcy.2.1 (hy0.trans (mZ _).symm))
lemma u0 (R:Type*)[CR R] (i:ℕ)
 {M:Type*}[TS M]{S P Q:Set M} (h:P=Q)
 (h1:∀ y∈S,y∈P) (h2:∀ y∈S,y∈Q) (w:RH R i M S) :
 zu R i (zR M) h2 w =
 xd R i h (zu R i (zR M) h1 w):= by
 subst h;rfl
lemma vE (R:Type*)[CR R]
 {M:Type*}[TS M]{P Q S:Set M}{x:M} (h:P=Q)
 (hP:∀ y∈P,(zR M) y∈({x}:Set M)ᶜ)
 (hQ:∀ y∈Q,(zR M) y∈S)
 (hS:∀ y∈S,(zR M) y∈({x}:Set M)ᶜ) (w:RH R 4 M Q) :
 zu R 4 (zR M) hP ((xd R 4 h).symm w) =
 zu R 4 (zR M) hS (zu R 4 (zR M) hQ w):= by
 subst h
 exact inductionOn' w λ z=>cA zD (zN (by
  change sM R 4 (zR M) z.1 =
   sM R 4 (zR M) (sM R 4 (zR M) z.1)
  rw[sMi];rfl))
theorem uQ (R:Type*)[CR R]
 {M:Type*}[TS M][T2Space M]
 [CS (E4) M]
 (ori:ROr R M) {A:Set M} (hA:IC A) :
 ∃! b:RH R 4 M Aᶜ,∀ (x:M) (hx:x∈A),yj R hx b=ori.loc x:= by
 have tz:∀ {K:Set M},IC K->∀ b₁ b₂:RH R 4 M Kᶜ,
  (∀ (x:M) (hx:x∈K),yj R hx b₁=ori.loc x) ->
  (∀ (x:M) (hx:x∈K),yj R hx b₂=ori.loc x)->b₁=b₂:=
  λ hK b₁ b₂ h1 h2=>sub_eq_zero.mp ((tY R hK).2 (b₁ - b₂) λ x hx=> by
   change yj R hx (b₁ - b₂)=0;rw[mSb,h1 x hx,h2 x hx,sSf])
 have hunion:∀ {A B:Set M},IC A->IC B ->
  (∃ b:RH R 4 M Aᶜ,∀ (x:M) (hx:x∈A),yj R hx b=ori.loc x) ->
  (∃ b:RH R 4 M Bᶜ,∀ (x:M) (hx:x∈B),yj R hx b=ori.loc x) ->
  ∃ b:RH R 4 M (A∪B)ᶜ,∀ (x:M) (hx:x∈A∪B),yj R hx b=ori.loc x:= by
  intro A B hAc hBc ⟨μA,hμA⟩ ⟨μB,hμB⟩
  have hAB_eq:xa R (iL:A∩B⊆A) μA =
   xa R (iR:A∩B⊆B) μB:=
   tz (hAc.inter_right hBc.isClosed) _ _
    (λ x hx=> by rw[yb];exact hμA x hx.1)
    (λ x hx=> by rw[yb];exact hμB x hx.2)
  have kZ:(A∪B)ᶜ=Aᶜ∩Bᶜ:=Set.compl_union A B;have jR:(A∩B)ᶜ=Aᶜ∪Bᶜ:=Set.compl_inter A B
  have hmv:(zu R 4 (zR M) (λ _ hy=>Or.inl hy):RH R 4 M Aᶜ →ₗ[R] RH R 4 M (Aᶜ∪Bᶜ)) μA =
   (zu R 4 (zR M) (λ _ hy=>Or.inr hy):RH R 4 M Bᶜ →ₗ[R] RH R 4 M (Aᶜ∪Bᶜ)) μB:= by
   rw[u0 R 4 jR (λ _ (hy:_∈Aᶜ) h=>hy h.1) (λ _ (hy:_∈Aᶜ)=>Or.inl hy) μA,
    u0 R 4 jR (λ _ (hy:_∈Bᶜ) h=>hy h.2) (λ _ (hy:_∈Bᶜ)=>Or.inr hy) μB]
   exact cA (xd R 4 jR) hAB_eq
  obtain ⟨μ',hμ'A,hμ'B⟩:=o5 R Aᶜ Bᶜ hAc.isClosed.isOpen_compl hBc.isClosed.isOpen_compl μA μB hmv;refine ⟨(xd R 4 kZ).symm μ',λ x hx=>?_⟩
  rcases hx with hxA|hxB
  · change zu R 4 (zR M) _ ((xd R 4 kZ).symm μ')=_
    rw[vE R kZ _ (λ _ h=>h.1) _ μ',hμ'A];exact hμA x hxA
  · change zu R 4 (zR M) _ ((xd R 4 kZ).symm μ')=_
    rw[vE R kZ _ (λ _ h=>h.2) _ μ',hμ'B];exact hμB x hxB
 choose Kx μx hKx_comp hKx_int hμx using ori.compat
 have qr:∀ (s:Finset M) (B:Set M),IC B->B⊆⋃ x∈s,interior (Kx x) ->
  ∃ b:RH R 4 M Bᶜ,∀ (y:M) (hy:y∈B),yj R hy b=ori.loc y:= by
  intro s;induction s using Finset.induction_on with
  | empty=>
   intro B _ hB;simp only[Finset.notMem_empty,Set.iUnion_of_empty,Set.iUnion_empty,Set.subset_empty_iff] at hB;subst hB;exact ⟨0,λ _ h=>False.elim h⟩
  | @insert a t hat ih=>
   intro B hBc hBsub;let U:=interior (Kx a);let V:=⋃ x∈t,interior (Kx x);have hUopen:Ip U:=isOpen_interior;have gS:Ip V:=isOpen_biUnion λ _ _=>isOpen_interior
   have qo:∀ p:B,∃ O:Set M,Ip O/\p.1∈O/\IC (closure O) /\
    (closure O⊆U\/closure O⊆V):=λ p=> by
    have hp:p.1∈U∪V:= by have:=hBsub p.2;simpa [U,V,Finset.mem_insert] using this
    rcases hp with hpU|hpV
    · obtain ⟨e,r,hx,hr,h2r,hcomp,_,hsub⟩:=wl hUopen hpU
      exact ⟨e.source∩e ⁻¹' ball (e p.1) r,e.isOpen_inter_preimage mOB,
       ⟨hx,mBS hr⟩,
       hcomp.of_isClosed_subset isClosed_closure (closure_minimal (λ y (hy:y∈e.source∩e ⁻¹' ball (e p.1) r)=>(⟨hy.1,mBO hy.2⟩:y∈e.source∩e ⁻¹' closedBall (e p.1) r)) hcomp.isClosed),
       Or.inl ((closure_minimal (λ y (hy:y∈e.source∩e ⁻¹' ball (e p.1) r)=>(⟨hy.1,mBO hy.2⟩:y∈e.source∩e ⁻¹' closedBall (e p.1) r)) hcomp.isClosed).trans hsub)⟩
    · obtain ⟨e,r,hx,hr,h2r,hcomp,_,hsub⟩:=wl gS hpV
      exact ⟨e.source∩e ⁻¹' ball (e p.1) r,e.isOpen_inter_preimage mOB,
       ⟨hx,mBS hr⟩,
       hcomp.of_isClosed_subset isClosed_closure (closure_minimal (λ y (hy:y∈e.source∩e ⁻¹' ball (e p.1) r)=>(⟨hy.1,mBO hy.2⟩:y∈e.source∩e ⁻¹' closedBall (e p.1) r)) hcomp.isClosed),
       Or.inr ((closure_minimal (λ y (hy:y∈e.source∩e ⁻¹' ball (e p.1) r)=>(⟨hy.1,mBO hy.2⟩:y∈e.source∩e ⁻¹' closedBall (e p.1) r)) hcomp.isClosed).trans hsub)⟩
   choose O jh gU _ gT using qo
   obtain ⟨r,hr⟩:=hBc.elim_finite_subcover O jh (λ y hy=>Set.mem_iUnion.mpr ⟨⟨y,hy⟩,gU ⟨y,hy⟩⟩)
   classical
   let rU:=r.filter λ p=>closure (O p)⊆U;let rV:=r.filter λ p=>¬ closure (O p)⊆U;let B1:=B∩⋃ p∈rU,closure (O p);let B2:=B∩⋃ p∈rV,closure (O p);have hB1_cl:IsClosed B1:=hBc.isClosed.inter (isClosed_biUnion_finset λ _ _=>isClosed_closure);have qO:IsClosed B2:=hBc.isClosed.inter (isClosed_biUnion_finset λ _ _=>isClosed_closure)
   have qi:B1⊆Kx a:=λ y hy=> by
    obtain ⟨p,hp,hpy⟩:=Set.mem_iUnion₂.mp hy.2;exact iS ((Finset.mem_filter.mp hp).2 hpy)
   have hB2_V:B2⊆V:=λ y hy=> by
    obtain ⟨p,hp,hpy⟩:=Set.mem_iUnion₂.mp hy.2;exact (gT p).resolve_left (Finset.mem_filter.mp hp).2 hpy
   have hBeq:B=B1∪B2:= by
    ext y;constructor
    · intro hy;obtain ⟨p,hp,hpy⟩:=Set.mem_iUnion₂.mp (hr hy)
      by_cases hU':closure (O p)⊆U
      · exact Or.inl ⟨hy,Set.mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hU'⟩,subset_closure hpy⟩⟩
      · exact Or.inr ⟨hy,Set.mem_iUnion₂.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hU'⟩,subset_closure hpy⟩⟩
    · rintro (⟨hy,_⟩|⟨hy,_⟩) <;> exact hy
   rw[hBeq];exact hunion (hBc.of_isClosed_subset hB1_cl iL) (hBc.of_isClosed_subset qO iL)
    ⟨xa R qi (μx a),λ y hy=> by rw[yb];exact hμx a y (qi hy)⟩
    (ih B2 (hBc.of_isClosed_subset qO iL) hB2_V)
 obtain ⟨s,hs⟩:=hA.elim_finite_subcover (λ x=>interior (Kx x)) (λ _=>isOpen_interior)
  (λ x _=>Set.mem_iUnion.mpr ⟨x,hKx_int x⟩)
 obtain ⟨b,hμ⟩:=qr s A hA hs;exact ⟨b,hμ,λ μ' hμ'=>tz hA μ' b hμ' hμ⟩
lemma tq {X:Type*}[TS X]
 (hmod2:Sb (SH (ZMod 2) 4 X)) (α:SH ℤ 4 X) :
 ∃ b:SH ℤ 4 X,(2:ℤ)•b=α:= by
 let mod2C (n:ℕ):SC ℤ n X →ₗ[ℤ] SC (ZMod 2) n X:=
  Finsupp.mapRange.linearMap (Int.castAddHom (ZMod 2)).toIntLinearMap
 have js (n:ℕ) (c:SC ℤ (n+1) X) :
  mod2C n (sB ℤ n X c)=sB (ZMod 2) n X (mod2C (n+1) c):= by
  refine Finsupp.induction c (by simp) (λ J a f _ _ ih=>?_)
  rw[mA1,mA1,mA1,mA1,ih];congr 1
  have hsm:Finsupp.single J a=a•sG J:= by ext d;simp[sG,Finsupp.single_apply]
  have hcast:∀ (r:ℤ) (d:SS n X),mod2C n (r•sG d)=(r:ZMod 2)•sG d:= by intro r d;ext e;simp[mod2C,sG,Finsupp.single_apply]
  have hcast1:mod2C (n+1) (a•sG J)=(a:ZMod 2)•sG J:= by ext e;simp[mod2C,sG,Finsupp.single_apply]
  rw[hsm,LinearMap.map_smul,sBg,hcast1,LinearMap.map_smul (sB (ZMod 2) n X),sBg];ext d
  simp only[Finsupp.coe_finsetSum,Finset.sum_apply,LinearMap.map_smul,map_sum,
   Finsupp.smul_apply,hcast,zsmul_eq_mul,smul_eq_mul,Int.cast_pow,Int.cast_neg,
   Int.cast_one]
 refine inductionOn' α λ z=>?_
 have hz0:sB ℤ 3 X z.1=0:=z.2
 have hz2:mod2C 4 z.val∈y2 (ZMod 2) 4 X:= by
  change sB (ZMod 2) 3 X (mod2C 4 z.val)=0;rw[<- js 3 z.1,hz0,mZ]
 have h0:(zD ⟨mod2C 4 z.val,hz2⟩:SH (ZMod 2) 4 X)=0:=hmod2.elim _ _;rw[sQz] at h0;obtain ⟨w₂,hwu⟩:=h0
 let w:SC ℤ 5 X:=Finsupp.mapRange (λ a:ZMod 2=>(a.val:ℤ)) (by simp) w₂
 have hmw:mod2C 5 w=w₂:= by ext J;simp[mod2C,w]
 have hdiv:∀ J:SS 4 X,(2:ℤ) ∣ (z.1-sB ℤ 4 X w) J:=λ J=> by
  have h2:mod2C 4 (z.1-sB ℤ 4 X w)=0:= by rw[mSb,js 4 w,hmw,hwu];change mod2C 4 z.1-mod2C 4 z.1=0;exact sSf _
  have hσ:=cA (λ c:SC (ZMod 2) 4 X=>c J) h2
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simpa [mod2C] using hσ)
 let y:SC ℤ 4 X:=Finsupp.mapRange (λ a:ℤ=>a / 2) (by simp) (z.1-sB ℤ 4 X w)
 have h2y:(2:ℤ)•y=z.1-sB ℤ 4 X w:= by ext J;simp only[Finsupp.smul_apply,y,Finsupp.mapRange_apply,zsmul_eq_mul,Int.cast_id];exact Int.mul_ediv_cancel' (hdiv J)
 have hby:sB ℤ 3 X y=0:= by
  have h2by:(2:ℤ)•sB ℤ 3 X y=0:= by
   rw[<- mS1,h2y,mSb,hz0,
    show sB ℤ 3 X (sB ℤ 4 X w)=0 from
     cA (λ g:SC ℤ 5 X →ₗ[ℤ] SC ℤ 3 X=>g w) (wE ℤ 3 X),
    sSf]
  ext J;have:=cA (λ c:SC ℤ 3 X=>c J) h2by
  simp only[Finsupp.smul_apply,Finsupp.zero_apply,zsmul_eq_mul,Int.cast_id] at this
  exact (mul_eq_zero.mp this).resolve_left (by norm_num)
 refine ⟨zD ⟨y,hby⟩,?_⟩
 change zD ⟨(2:ℤ)•y,_⟩=zD z;rw[sQe];change (2:ℤ)•y-z.1∈wT ℤ 4 X
 exact ⟨-w,by rw[h2y,map_neg];abel⟩
lemma wN (n:ℕ):SimplyConnectedSpace (stdSimplex ℝ (Fin (n+1))):= by
 have:ContractibleSpace (stdSimplex ℝ (Fin (n+1))):=
  (convex_stdSimplex ℝ (Fin (n+1))).contractibleSpace ⟨(sV 0).1,(sV 0).2⟩
 exact SimplyConnectedSpace.ofContractible _
lemma wO (n:ℕ):LocallyPathConnectedSpace (stdSimplex ℝ (Fin (n+1))):= by
 refine ⟨λ t=>(Filter.hasBasis_iff.mpr λ s=>?_)⟩
 constructor
 · intro hs
   obtain ⟨U,hUs,hUopen,htU⟩:=_root_.mem_nhds_iff.mp hs;obtain ⟨G,hGopen,hGU⟩:=isOpen_induced_iff.mp hUopen
   have htG:t.1∈G:= by rw[<- hGU] at htU;exact htU
   have hGs:∀ y:stdSimplex ℝ (Fin (n+1)),y.1∈G->y∈s:=
    λ y hy=>hUs (by rw[<- hGU];exact hy)
   obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hGopen t.1 htG;let B:Set (stdSimplex ℝ (Fin (n+1))):=Subtype.val ⁻¹' ball t.1 ε;have hB_open:Ip B:=Metric.isOpen_ball.preimage csv
   have hB_conn:IsPathConnected B:= by
    refine ⟨t,mBS hε,λ y hy=>?_⟩
    have hseg:∀ s:uI,(1-(s:ℝ))•t.1+(s:ℝ)•y.1∈stdSimplex ℝ (Fin (n+1)):=
     λ s=>convex_stdSimplex ℝ (Fin (n+1)) t.2 y.2
      (by linarith [s.2.2]) s.2.1 (by ring)
    refine ⟨⟨⟨λ s=>⟨(1-(s:ℝ))•t.1+(s:ℝ)•y.1,hseg s⟩,
     ((continuous_const.sub csv).smul cCs |>.add
      (csv.smul cCs)).subtype_mk _⟩,
     by ext;simp,by ext;simp⟩,λ s=>?_⟩
    change dist ((1-(s:ℝ))•t.1+(s:ℝ)•y.1) t.1 < ε
    have hdist:dist ((1-(s:ℝ))•t.1+(s:ℝ)•y.1) t.1=(s:ℝ)*dist y.1 t.1:= by
     rw[dist_eq_norm,dist_eq_norm,
      show (1-(s:ℝ))•t.1+(s:ℝ)•y.1-t.1=(s:ℝ)•(y.1-t.1) by module,
      sNS,rNA,abs_of_nonneg s.2.1]
    rw[hdist]
    calc (s:ℝ)*dist y.1 t.1<=1*dist y.1 t.1:=mul_le_mul_of_nonneg_right s.2.2 dist_nonneg
     _= dist y.1 t.1:=sOM _
     _ < ε:=hy
   exact ⟨B,⟨hB_open.mem_nhds (mBS hε),hB_conn⟩,λ y hy=>hGs y (hball hy)⟩
 · rintro ⟨B,⟨hBn,_⟩,hBs⟩;exact Filter.mem_of_superset hBn hBs
lemma tg {M:Type*}[TS M]{x:M}{o:RH ℤ 4 M {x}ᶜ}
 (ho:v7 ℤ x o):v7 ℤ x (-o):=λ a=> by
 obtain ⟨r,hr,hu⟩:=ho a
 exact ⟨-r,by simpa [neg_smul,smul_neg] using hr,λ s hs=> by
  have:=hu (-s) (by simpa [neg_smul,smul_neg] using hs);omega⟩
lemma t6 {M:Type*}[TS M]{x:M}
 {o₁ o₂:RH ℤ 4 M {x}ᶜ} (h₁:v7 ℤ x o₁) (h₂:v7 ℤ x o₂) :
 o₂=o₁\/o₂=-o₁:= by
 obtain ⟨r1,hr₁,_⟩:=h₁ o₂;obtain ⟨r2,hr2,_⟩:=h₂ o₁;obtain ⟨_,_,hu⟩:=h₁ o₁
 have hmul:r2*r1=1:=
  (hu (r2*r1) (by change (r2*r1)•o₁=o₁;rw[sMS,hr₁,hr2])).trans
   (hu 1 (oS ℤ o₁)).symm
 rcases Int.eq_one_or_neg_one_of_mul_eq_one hmul with h|h
 · left;rw[<- hr₁,show r1=1 by nlinarith,oS]
 · right;rw[<- hr₁,show r1=-1 by nlinarith,neg_one_smul]
lemma t5 {M:Type*}[TS M]{x:M}
 {o:RH ℤ 4 M {x}ᶜ} (ho:v7 ℤ x o):-o ≠ o:=λ h=> by
 obtain ⟨_,_,hu⟩:=ho 0
 have h2:(2:ℤ)•o=0:= by rw[two_smul];calc o+o=-o+o:= by rw[h]
  _= 0:=neg_add_cancel o
 have h02:(2:ℤ)=0:=(hu 2 h2).trans (hu 0 (zS ℤ o)).symm
 norm_num at h02
abbrev vZ (M:Type)[TS M]:=
 Σ x:M,{o:RH ℤ 4 M {x}ᶜ // v7 ℤ x o}
def t4 {M:Type}[TS M] (q:vZ M):vZ M:=
 ⟨q.1,-q.2.1,tg q.2.2⟩
lemma tS {M:Type}[TS M] (q:vZ M) :
 t4 (t4 q)=q:= by
 rcases q with ⟨x,o,ho⟩;change (⟨x,⟨- -o,_⟩⟩:vZ M)=⟨x,⟨o,ho⟩⟩;congr 1;exact zN (neg_neg o)
lemma tB {M:Type}[TS M]{q1 q2:vZ M}
 (h:q1.1=q2.1):q2=q1\/q2=t4 q1:= by
 rcases q1 with ⟨x₁,o₁,h₁⟩;rcases q2 with ⟨x₂,o₂,h₂⟩;dsimp only at h;subst h;rcases t6 h₁ h₂ with rfl|rfl
 · exact Or.inl rfl
 · exact Or.inr rfl
lemma wX {M:Type}[TS M][T2Space M]
 [CS (E4) M]{x:M}{G:Set M} (hG:Ip G) (hxG:x∈G)
 (o:RH ℤ 4 M {x}ᶜ) (ho:v7 ℤ x o) :
 ∃ (K:Set M) (b:RH ℤ 4 M Kᶜ),
  IC K/\x∈interior K/\K⊆G /\
  (∀ hxK:x∈K,yj ℤ hxK b=o) /\
  (∀ (y:M) (hy:y∈K),v7 ℤ y (yj ℤ hy b)) /\
  (∀ hxK:x∈K,fB (yj ℤ hxK:RH ℤ 4 M Kᶜ →ₗ[ℤ] RH ℤ 4 M {x}ᶜ)):= by
 obtain ⟨e,r,hx,hr,h4r,hKcomp,hint,hKG⟩:=wl hG hxG;let K:Set M:=e.source∩e ⁻¹' closedBall (e x) r;have hcx:=wk ℤ e hx (isCompact_closedBall _ _) (convex_closedBall _ _)
  (mMS hr.le) (by linarith:0 < 2*r) (by linarith:2*r < 4*r)
  (λ z hz=>mCB (by linarith) hz) h4r
 let b:RH ℤ 4 M Kᶜ:=(Equiv.ofBijective _ hcx.2).symm o;have hxK:x∈K:=⟨hx,mMS hr.le⟩;refine ⟨K,b,hKcomp,hint,hKG,λ _=>(Equiv.ofBijective _ hcx.2).apply_symm_apply o,λ y hy=>?_,λ _=>hcx.2⟩
 have qF:closedBall (e x) r⊆ball (e y) (2.5*r):=λ z hz=> by
  have hyx:dist (e y) (e x)<=r:=hy.2
  calc dist z (e y)<=dist z (e x)+dist (e x) (e y):=dist_triangle _ _ _
   _<= r+r:=add_le_add hz (dist_comm (e x) (e y) ▸ hyx)
   _ < 2.5*r:= by linarith
 have qN:ball (e y) (3*r)⊆e.target:=λ z hz=>h4r (by
  calc dist z (e x)<=dist z (e y)+dist (e y) (e x):=dist_triangle _ _ _
   _ < 3*r+r:=add_lt_add_of_lt_of_le hz hy.2
   _= 4*r:= by ring)
 have hcy:=wk ℤ e hy.1 (isCompact_closedBall _ _) (convex_closedBall _ _)
  hy.2 (by linarith:0 < 2.5*r) (by linarith:2.5*r < 3*r) qF qN
 let e_x:RH ℤ 4 M Kᶜ ≃ₗ[ℤ] RH ℤ 4 M {x}ᶜ:=lOB _ hcx.2;let e_y:RH ℤ 4 M Kᶜ ≃ₗ[ℤ] RH ℤ 4 M {y}ᶜ:=lOB _ hcy.2;have heμ:e_x b=o:=(Equiv.ofBijective _ hcx.2).apply_symm_apply o;intro a;obtain ⟨s,hs,hu⟩:=ho (e_x (e_y.symm a));refine ⟨s,?_,λ t ht=>hu t ?_⟩
 · apply e_y.symm.injective;rw[mS1]
   apply e_x.injective;rw[mS1]
   change s•e_x (e_y.symm (e_y b))=e_x (e_y.symm a);rw[e_y.symm_apply_apply,heμ];exact hs
 · have:=cA (λ w=>e_x (e_y.symm w)) ht
   rw[mS1,mS1] at this;change t•e_x (e_y.symm (e_y b))=e_x (e_y.symm a) at this;rw[e_y.symm_apply_apply,heμ] at this;exact this
def xq (M:Type)[TS M] (K:Set M) (a:RH ℤ 4 M Kᶜ):Prop:=
 IC K/\∀ (x:M) (hx:x∈K),v7 ℤ x (yj ℤ hx a)
def yS {M:Type}[TS M] (K:Set M) (a:RH ℤ 4 M Kᶜ) :
 Set (vZ M):=
 {q|∃ h:q.1∈interior K,yj ℤ (iS h) a=q.2.1}
def te (M:Type)[TS M]:Set (Set (vZ M)):=
 {S|∃ K a,xq M K a/\S=yS K a}
abbrev g4 (M:Type)[TS M]:TS (vZ M):=
 TopologicalSpace.generateFrom (te M)
abbrev OC (M:Type)[TS M]:Type:=vZ M
instance (M:Type)[TS M]:TS (vZ M):=
 g4 M
def yE {M:Type}[TS M] (q:OC M):M:=q.1
def xG {M:Type}[TS M] (q:OC M):OC M:=
 t4 q
lemma v6 {M:Type}[TS M]{K:Set M}{a:RH ℤ 4 M Kᶜ}
 (h:xq M K a):xq M K (-a):=
 ⟨h.1,λ x hx=> by rw[map_neg];exact tg (h.2 x hx)⟩
lemma t3 {M:Type}[TS M]{K:Set M}{a:RH ℤ 4 M Kᶜ}
 (_h:xq M K a):Disjoint (yS K a) (yS K (-a)):=
 Set.disjoint_left.mpr λ q ⟨_,he1⟩ ⟨_,he2⟩=> by rw[map_neg,he1] at he2;exact t5 q.2.2 he2
lemma oBB {M:Type}[TS M][T2Space M]
 [CS (E4) M] :
 @TopologicalSpace.IsTopologicalBasis (OC M) (g4 M) (te M):= by
 refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
 · rintro _ ⟨K,a,hK,rfl⟩;exact TopologicalSpace.isOpen_generateFrom_of_mem ⟨K,a,hK,rfl⟩
 · intro q U hqU hU
   induction hU generalizing q with
   | basic S hS=>exact ⟨S,hS,hqU,Subset.rfl⟩
   | univ=>
    obtain ⟨K,a,hKc,hint,_,hμq,ty,_⟩:=
     wX isOpen_univ (mem_univ q.1) q.2.1 q.2.2
    exact ⟨yS K a,⟨K,a,⟨hKc,ty⟩,rfl⟩,⟨hint,hμq (iS hint)⟩,Set.subset_univ _⟩
   | inter A B _ _ ihA ihB=>
    obtain ⟨S1,⟨K1,a₁,hK₁,rfl⟩,⟨h1,he1⟩,hS1A⟩:=ihA q hqU.1;obtain ⟨S2,⟨K2,a₂,hK₂,rfl⟩,⟨h2,he2⟩,hS2B⟩:=ihB q hqU.2
    obtain ⟨K,a,hKc,hint,hKsub,hμq,ty,hbij⟩:=
     wX (isOpen_interior.inter isOpen_interior) ⟨h1,h2⟩ q.2.1 q.2.2
    have hK1:K⊆K1:=hKsub.trans (inter_subset_left.trans iS);have hK2:K⊆K2:=hKsub.trans (inter_subset_right.trans iS)
    have hres1:xa ℤ hK1 a₁=a:=(hbij (iS hint)).1 (by
     rw[yb,he1,hμq (iS hint)])
    have hres2:xa ℤ hK2 a₂=a:=(hbij (iS hint)).1 (by
     rw[yb,he2,hμq (iS hint)])
    refine ⟨yS K a,⟨K,a,⟨hKc,ty⟩,rfl⟩,⟨hint,hμq (iS hint)⟩,?_⟩
    rintro p ⟨hp,hpe⟩
    exact ⟨hS1A ⟨(hKsub (iS hp)).1,by rw[<- hpe,<- hres1,yb]⟩,
     hS2B ⟨(hKsub (iS hp)).2,by rw[<- hpe,<- hres2,yb]⟩⟩
   | sUnion 𝒮 _ ih=>
    obtain ⟨S,hS𝒮,hqS⟩:=hqU;obtain ⟨B,hB,hqB,hBS⟩:=ih S hS𝒮 q hqS;exact ⟨B,hB,hqB,hBS.trans (Set.subset_sUnion_of_mem hS𝒮)⟩
lemma oPC {M:Type}[TS M][T2Space M]
 [CS (E4) M] :
 Continuous (yE:OC M->M):= by
 refine continuous_iff_continuousAt.mpr λ q V hV=>?_
 rw[Filter.mem_map];obtain ⟨U,hUV,hUopen,hqU⟩:=_root_.mem_nhds_iff.mp hV
 obtain ⟨K,a,hKc,hint,hKU,hμq,ty,_⟩:=
  wX hUopen hqU q.2.1 q.2.2
 exact Filter.mem_of_superset
  ((oBB.isOpen ⟨K,a,⟨hKc,ty⟩,rfl⟩).mem_nhds ⟨hint,hμq (iS hint)⟩)
  (λ _ ⟨hp,_⟩=>hUV (hKU (iS hp)))
lemma vT {M:Type}[TS M][T2Space M]
 [CS (E4) M]{K:Set M}{a:RH ℤ 4 M Kᶜ}
 (hK:xq M K a) :
 ∃ h:↥(yS K a:Set (OC M)) ≃ₜ ↥(interior K),
  ∀ q,(h q).1=q.1.1:= by
 let toF:C(↥(yS K a:Set (OC M)),↥(interior K)):=
  ⟨λ q=>⟨q.1.1,q.2.choose⟩,
   (oPC.comp csv).subtype_mk _⟩
 let invF:↥(interior K)->↥(yS K a:Set (OC M)):=
  λ y=>⟨⟨y.1,yj ℤ (iS y.2) a,hK.2 y.1 (iS y.2)⟩,
   ⟨y.2,rfl⟩⟩
 have hinv_cont:Continuous invF:= by
  refine cSM ?_ _
  refine oBB.continuous_iff.mpr ?_
  rintro _ ⟨K',μ',_,rfl⟩
  refine isOpen_iff_forall_mem_open.mpr λ y ⟨hy',hye⟩=>?_
  obtain ⟨D,ν,_,kA,hDsub,hνy,_,ky⟩:=
   wX (isOpen_interior.inter isOpen_interior) ⟨y.2,hy'⟩
    (invF y).1.2.1 (invF y).1.2.2
  have hDK:D⊆K:=hDsub.trans (inter_subset_left.trans iS);have hDK':D⊆K':=hDsub.trans (inter_subset_right.trans iS)
  have he1:xa ℤ hDK a=ν:=(ky (iS kA)).1 (by
   rw[yb,hνy (iS kA)])
  have he2:xa ℤ hDK' μ'=ν:=(ky (iS kA)).1 (by
   rw[yb,hye,hνy (iS kA)])
  refine ⟨Subtype.val ⁻¹' interior D,λ z hz=>⟨(hDsub (iS hz)).2,?_⟩,
   isOpen_interior.preimage csv,kA⟩
  change yj ℤ _ μ'=yj ℤ _ a
  rw[<- yb ℤ hDK' (iS hz) μ',
   <- yb ℤ hDK (iS hz) a,he1,he2]
 exact ⟨⟨⟨toF,invF,
  λ ⟨⟨x,o,ho⟩,_,he⟩=>zN (by
   change (⟨x,yj ℤ _ a,_⟩:OC M)=⟨x,o,ho⟩
   congr 1;exact zN he),
  λ _=>zN rfl⟩,toF.continuous,hinv_cont⟩,λ _=>rfl⟩
lemma oPS {M:Type}[TS M][T2Space M]
 [CS (E4) M] :
 Function.Surjective (yE:OC M->M):=λ x=> by
 let e0:=Classical.choice (tW ℤ x)
 exact ⟨⟨x,e0.symm 1,λ a=>⟨e0 a,
  e0.injective (by rw[mS1,show e0 (e0.symm 1)=1 from e0.apply_symm_apply 1,sEM,sMO]),
  λ s hs=> by have:=cA e0 hs;rw[mS1,show e0 (e0.symm 1)=1 from e0.apply_symm_apply 1,sEM,sMO] at this;exact this⟩⟩,rfl⟩
lemma oPCM {M:Type}[TS M][T2Space M]
 [CS (E4) M] :
 IsCoveringMap (yE:OC M->M):= by
 intro x;obtain ⟨q0,hq₀⟩:=oPS x;subst hq₀
 obtain ⟨K,d,hKc,hint,_,_,ty,_⟩:=
  wX isOpen_univ (mem_univ q0.1) q0.2.1 q0.2.2
 have hK:xq M K d:=⟨hKc,ty⟩;have hKn:xq M K (-d):=v6 hK
 have hS1_open:Ip (yS K d:Set (OC M)):=
  oBB.isOpen ⟨K,d,hK,rfl⟩
 have hS2_open:Ip (yS K (-d):Set (OC M)):=
  oBB.isOpen ⟨K,-d,hKn,rfl⟩
 have hdisj:=t3 hK
 have ql:yE ⁻¹' interior K=yS K d∪yS K (-d):= by
  ext q;constructor
  · intro hq
    rcases t6 (ty q.1 (iS hq)) q.2.2 with he|he
    · exact Or.inl ⟨hq,he.symm⟩
    · exact Or.inr ⟨hq,by rw[map_neg];exact he.symm⟩
  · rintro (⟨hq,_⟩|⟨hq,_⟩) <;> exact hq
 obtain ⟨h1,hh1⟩:=vT hK;obtain ⟨h2,hh2⟩:=vT hKn
 let φ:↥(yE ⁻¹' interior K)->↥(interior K) × Bool:=λ q=>
  if h:q.1∈yS K d then (⟨q.1.1,h.1⟩,true)
  else (⟨q.1.1,(Or.resolve_left (show q.1∈yS K d\/q.1∈yS K (-d) from
   (Set.ext_iff.mp ql q.1).mp q.2) h).1⟩,false)
 let a:↥(interior K) × Bool->↥(yE ⁻¹' interior K):=λ ⟨y,b⟩=>
  if b then ⟨(h1.symm y).1,(h1.symm y).2.1⟩
  else ⟨(h2.symm y).1,(h2.symm y).2.1⟩
 have hψ_cont:Continuous a:=continuous_iff_continuousAt.mpr λ ⟨y,b⟩=> by
  cases b
  · have hc:Continuous (λ z:↥(interior K) × Bool=>(⟨(h2.symm z.1).1,(h2.symm z.1).2.1⟩:↥(yE ⁻¹' interior K))):=
     (csv.comp (h2.symm.continuous.comp continuous_fst)).subtype_mk _
    exact hc.continuousAt.congr (Filter.mem_of_superset
     ((isOpen_univ.prod (isOpen_discrete {false})).mem_nhds ⟨trivial,rfl⟩)
     (λ ⟨_,c⟩ ⟨_,hc'⟩=> by simp only[Set.mem_singleton_iff] at hc';subst hc';rfl))
  · have hc:Continuous (λ z:↥(interior K) × Bool=>(⟨(h1.symm z.1).1,(h1.symm z.1).2.1⟩:↥(yE ⁻¹' interior K))):=
     (csv.comp (h1.symm.continuous.comp continuous_fst)).subtype_mk _
    exact hc.continuousAt.congr (Filter.mem_of_superset
     ((isOpen_univ.prod (isOpen_discrete {true})).mem_nhds ⟨trivial,rfl⟩)
     (λ ⟨_,c⟩ ⟨_,hc'⟩=> by simp only[Set.mem_singleton_iff] at hc';subst hc';rfl))
 have hφ_cont:Continuous φ:=continuous_iff_continuousAt.mpr λ q=> by
  rcases (Set.ext_iff.mp ql q.1).mp q.2 with hq1|hq2
  · exact (((oPC.comp csv).subtype_mk (λ x=>x.2)).prodMk (cCs (y:=true))).continuousAt.congr
     (Filter.mem_of_superset ((hS1_open.preimage csv).mem_nhds hq1)
      (λ p hp=> by
       change _=φ p;dsimp only[φ]
       rw[dif_pos (show p.1∈yS K d from hp)];exact Prod.ext (zN rfl) rfl))
  · exact (((oPC.comp csv).subtype_mk (λ x=>x.2)).prodMk (cCs (y:=false))).continuousAt.congr
     (Filter.mem_of_superset ((hS2_open.preimage csv).mem_nhds hq2)
      (λ p hp=> by
       change _=φ p;dsimp only[φ]
       rw[dif_neg (Set.disjoint_right.mp hdisj (show p.1∈yS K (-d) from hp))];exact Prod.ext (zN rfl) rfl))
 let H:↥(yE ⁻¹' interior K) ≃ₜ ↥(interior K) × Bool:=
  ⟨⟨φ,a,
   λ q=> by
    dsimp only[φ]
    by_cases h1q:q.1∈yS K d
    · rw[dif_pos h1q];dsimp only[a];rw[if_pos rfl]
      have heq:(⟨q.1.1,h1q.1⟩:↥(interior K))=h1 ⟨q.1,h1q⟩:=zN (hh1 ⟨q.1,h1q⟩).symm;apply zN;change (h1.symm ⟨q.1.1,h1q.1⟩).1=q.1
      rw[heq];exact cA Subtype.val (h1.symm_apply_apply ⟨q.1,h1q⟩)
    · rw[dif_neg h1q];dsimp only[a];rw[if_neg (by decide)]
      have h2q:q.1∈yS K (-d):=((Set.ext_iff.mp ql q.1).mp q.2).resolve_left h1q;have heq:(⟨q.1.1,h2q.1⟩:↥(interior K))=h2 ⟨q.1,h2q⟩:=zN (hh2 ⟨q.1,h2q⟩).symm;apply zN;change (h2.symm ⟨q.1.1,_⟩).1=q.1
      rw[show (⟨q.1.1,_⟩:↥(interior K))=h2 ⟨q.1,h2q⟩ from heq];exact cA Subtype.val (h2.symm_apply_apply ⟨q.1,h2q⟩),
   λ ⟨y,b⟩=> by
    cases b
    · have h2m:(h2.symm y).1∈yS K (-d):=(h2.symm y).2
      dsimp only[φ,a];rw[if_neg (by decide),dif_neg (Set.disjoint_right.mp hdisj h2m)]
      exact Prod.ext (zN ((hh2 (h2.symm y)).symm.trans (cA Subtype.val (h2.apply_symm_apply y)))) rfl
    · have h1m:(h1.symm y).1∈yS K d:=(h1.symm y).2
      dsimp only[φ,a];rw[if_pos rfl,dif_pos h1m]
      exact Prod.ext (zN ((hh1 (h1.symm y)).symm.trans (cA Subtype.val (h1.apply_symm_apply y)))) rfl⟩,
   hφ_cont,hψ_cont⟩
 exact IsEvenlyCovered.to_isEvenlyCovered_preimage
  ⟨iFS,interior K,hint,isOpen_interior,isOpen_interior.preimage oPC,
   H,λ q=> by dsimp only[H,φ];by_cases h:q.1∈yS K d <;> simp[h,yE]⟩
lemma uJ {M:Type}[TS M][T2Space M]
 [CS (E4) M]:T2Space (OC M):=
 ⟨λ q1 q2 hne=> by
  by_cases hx:q1.1=q2.1
  · have ks:q2=t4 q1:=(tB hx).resolve_left hne.symm
    obtain ⟨K,a,hKc,hint,_,hμq,ty,_⟩:=
     wX isOpen_univ (mem_univ q1.1) q1.2.1 q1.2.2
    have hK:xq M K a:=⟨hKc,ty⟩
    refine ⟨yS K a,yS K (-a),
     oBB.isOpen ⟨K,a,hK,rfl⟩,
     oBB.isOpen ⟨K,-a,v6 hK,rfl⟩,
     ⟨hint,hμq (iS hint)⟩,?_,t3 hK⟩
    rw[ks];exact ⟨hint,by
     change yj ℤ (iS hint) (-a)=-(q1.2.1)
     rw[map_neg,hμq (iS hint)]⟩
  · obtain ⟨U,V,hU,hV,h1,h2,hdisj⟩:=t2_separation hx
    exact ⟨yE ⁻¹' U,yE ⁻¹' V,
     hU.preimage oPC,hV.preimage oPC,
     h1,h2,hdisj.preimage yE⟩⟩
lemma tn {M:Type}[TS M][T2Space M]
 [CS (E4) M] (hnc:¬ CompactSpace M) :
 ¬ CompactSpace (OC M):=λ hc=>hnc <|
 ⟨by rw[<- oPS.range_eq];exact isCompact_range oPC⟩
lemma td {M:Type}[TS M][T2Space M]
 [CS (E4) M]{K1 K2 B:Set M}
 {a₁:RH ℤ 4 M K1ᶜ}{a₂:RH ℤ 4 M K2ᶜ}
 (hK₁:xq M K1 a₁) (hK₂:xq M K2 a₂)
 (kv:IsPreconnected B) (hB1:B⊆interior K1) (hB2:B⊆interior K2)
 {x₀:M} (hx₀:x₀∈B)
 (heq:yj ℤ (iS (hB1 hx₀)) a₁=yj ℤ (iS (hB2 hx₀)) a₂) :
 ∀ (y:M) (hy:y∈B),
  yj ℤ (iS (hB1 hy)) a₁=yj ℤ (iS (hB2 hy)) a₂:= by
 let S:Set M:={y|y∈B/\∀ h1:y∈K1,∀ h2:y∈K2,yj ℤ h1 a₁=yj ℤ h2 a₂}
 have hS_open:Ip (Subtype.val ⁻¹' S:Set ↥B):= by
  refine isOpen_iff_forall_mem_open.mpr λ y hy=>?_
  obtain ⟨D,ν,_,kA,hDsub,hνy,_,ky⟩:=
   wX (isOpen_interior.inter isOpen_interior) ⟨hB1 y.2,hB2 y.2⟩
    (yj ℤ (iS (hB1 y.2)) a₁) (hK₁.2 y.1 (iS (hB1 y.2)))
  have hD1:D⊆K1:=hDsub.trans (inter_subset_left.trans iS);have hD2:D⊆K2:=hDsub.trans (inter_subset_right.trans iS)
  have he1:xa ℤ hD1 a₁=ν:=(ky (iS kA)).1 (by rw[yb,hνy (iS kA)])
  have he2:xa ℤ hD2 a₂=ν:=(ky (iS kA)).1 (by
   rw[yb,<- hy.2 _ _,hνy (iS kA)])
  refine ⟨Subtype.val ⁻¹' interior D,λ z hz=>⟨z.2,λ _ _=>?_⟩,
   isOpen_interior.preimage csv,kA⟩
  rw[<- yb ℤ hD1 (iS hz) a₁,
   <- yb ℤ hD2 (iS hz) a₂,he1,he2]
 have hSc_open:Ip ((Subtype.val ⁻¹' S:Set ↥B)ᶜ):= by
  refine isOpen_iff_forall_mem_open.mpr λ y hy=>?_
  have hneg:yj ℤ (iS (hB1 y.2)) a₁ =
   yj ℤ (iS (hB2 y.2)) (-a₂):= by
   rw[map_neg];rcases t6 (hK₂.2 y.1 (iS (hB2 y.2)))
    (hK₁.2 y.1 (iS (hB1 y.2))) with hp|hn
   · exact absurd ⟨y.2,λ _ _=>hp⟩ hy
   · exact hn
  obtain ⟨D,ν,_,kA,hDsub,hνy,_,ky⟩:=
   wX (isOpen_interior.inter isOpen_interior) ⟨hB1 y.2,hB2 y.2⟩
    (yj ℤ (iS (hB1 y.2)) a₁) (hK₁.2 y.1 (iS (hB1 y.2)))
  have hD1:D⊆K1:=hDsub.trans (inter_subset_left.trans iS);have hD2:D⊆K2:=hDsub.trans (inter_subset_right.trans iS)
  have he1:xa ℤ hD1 a₁=ν:=(ky (iS kA)).1 (by rw[yb,hνy (iS kA)])
  have he2:xa ℤ hD2 (-a₂)=ν:=(ky (iS kA)).1 (by
   rw[yb,<- hneg,hνy (iS kA)])
  refine ⟨Subtype.val ⁻¹' interior D,λ z hz hmem=>?_,
   isOpen_interior.preimage csv,kA⟩
  have h1:=hmem.2 (iS (hB1 z.2)) (iS (hB2 z.2));rw[<- yb ℤ hD1 (iS hz) a₁,he1] at h1
  have h2:yj ℤ (iS (hB2 z.2)) (-a₂)=yj ℤ (iS hz) ν:= by rw[<- he2,yb]
  rw[map_neg,h1] at h2;exact t5 (hK₂.2 z.1 (iS (hB2 z.2))) h2
 have:PreconnectedSpace ↥B:=isPreconnected_iff_preconnectedSpace.mp kv
 have hcl:IsClopen (Subtype.val ⁻¹' S:Set ↥B):=⟨isOpen_compl_iff.mp hSc_open,hS_open⟩;have hne:(Subtype.val ⁻¹' S:Set ↥B).Nonempty:=⟨⟨x₀,hx₀⟩,⟨hx₀,λ _ _=>heq⟩⟩;have qR:(Subtype.val ⁻¹' S:Set ↥B)=univ:=hcl.eq_univ hne;intro y hy;exact (Set.eq_univ_iff_forall.mp qR ⟨y,hy⟩).2 _ _
def vC {M:Type}[TS M][T2Space M]
 [CS (E4) M] (n:ℕ) :
 SC ℤ n M →ₗ[ℤ] SC ℤ n (OC M):=
 letI:=wN n
 letI:=wO n
 let hcov:=oPCM (M:=M)
 fLC ℤ λ J=>
  let q0:=cc (oPS (J (sV 0)));let hq₀:=zP (oPS (J (sV 0)))
  sG (cc (hcov.existsUnique_continuousMap_lifts J (sV 0) q0 hq₀)) +
  sG (cc (hcov.existsUnique_continuousMap_lifts J (sV 0) (xG q0) hq₀))
lemma tP {M:Type}[TS M][T2Space M]
 [CS (E4) M] (n:ℕ) :
 (sM ℤ n ⟨yE,oPC⟩).comp (vC (M:=M) n)=(2:ℤ)•LinearMap.id:= by
 let:=wN n
 let:=wO n
 let hcov:=oPCM (M:=M);apply Finsupp.lhom_ext;intro J a
 have hs:Finsupp.single J a=a•sG J:= by ext b;simp[sG,Finsupp.single_apply]
 rw[hs,LinearMap.map_smul,LinearMap.map_smul,lC,lSA,lI];congr 1;let q0:=cc (oPS (J (sV 0)));let hq₀:=zP (oPS (J (sV 0)));have h1:=(zP (hcov.existsUnique_continuousMap_lifts J (sV 0) q0 hq₀)).1.2;have h2:=(zP (hcov.existsUnique_continuousMap_lifts J (sV 0) (xG q0) hq₀)).1.2;have hc1:(⟨yE,oPC⟩:C(OC M,M)).comp
  (cc (hcov.existsUnique_continuousMap_lifts J (sV 0) q0 hq₀))=J:=
  cE λ t=>cSA h1 t
 have hc2:(⟨yE,oPC⟩:C(OC M,M)).comp
  (cc (hcov.existsUnique_continuousMap_lifts J (sV 0) (xG q0) hq₀))=J:=
  cE λ t=>cSA h2 t
 simp only[vC,Finsupp.linearCombination_apply,sG,Finsupp.sum_single_index,
  zero_smul,one_smul,map_add]
 change sM ℤ n ⟨yE,oPC⟩ (sG _) +
  sM ℤ n ⟨yE,oPC⟩ (sG _)=(2:ℤ)•sG J
 rw[sMg,sMg,hc1,hc2,two_smul]
lemma o6 {M:Type}[TS M] (q:OC M) :
 xG (xG q)=q:=tS q
lemma orientInv_continuous {M:Type}[TS M][T2Space M]
 [CS (E4) M] :
 Continuous (xG:OC M->OC M):= by
 refine oBB.continuous_iff.mpr ?_
 rintro _ ⟨K,a,hK,rfl⟩
 have heq:xG ⁻¹' yS K a=yS K (-a):= by
  ext q;constructor
  · rintro ⟨hq,he⟩;exact ⟨hq,by rw[map_neg];exact (cA Neg.neg he).trans (neg_neg _)⟩
  · rintro ⟨hq,he⟩;exact ⟨hq,by change yj ℤ _ a=-(q.2.1);rw[map_neg] at he;exact neg_eq_iff_eq_neg.mp he⟩
 rw[heq];exact oBB.isOpen ⟨K,-a,v6 hK,rfl⟩
lemma tC {M:Type}[TS M]
 [CS (E4) M]:LocallyConnectedSpace M:= by
 refine ⟨λ x=>Filter.hasBasis_iff.mpr λ s=>⟨λ hs=>?_,λ ⟨U,⟨hUopen,hxU,_⟩,hUs⟩=>Filter.mem_of_superset (hUopen.mem_nhds hxU) hUs⟩⟩
 obtain ⟨G,hGs,hGopen,hxG⟩:=_root_.mem_nhds_iff.mp hs;let e:=chartAt (E4) x;have hx:=mem_chart_source (E4) x;obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp
  (e.isOpen_image_of_subset_source (hGopen.inter e.open_source) iR) (e x) ⟨x,⟨hxG,hx⟩,rfl⟩
 let B:Set M:=e.source∩e ⁻¹' ball (e x) ε;have gX:Ip B:=e.isOpen_inter_preimage mOB
 have hBsub:B⊆G:=λ y ⟨hy,hby⟩=> by
  obtain ⟨w,hw,hew⟩:=hball hby
  have:w=y:= by rw[<- e.left_inv hw.2,hew,e.left_inv hy]
  exact this ▸ hw.1
 have kv:IsConnected B:= by
  have heq:B=e.symm '' ball (e x) ε:= by
   ext y;constructor
   · rintro ⟨hy,hby⟩;exact ⟨e y,hby,e.left_inv hy⟩
   · rintro ⟨z,hz,rfl⟩;obtain ⟨w,hw,hwz⟩:=hball hz
     have hzt:z∈e.target:=hwz ▸ e.map_source hw.2
     exact ⟨e.map_target hzt,by rw[mem_preimage,e.right_inv hzt];exact hz⟩
  rw[heq];exact (convex_ball (e x) ε |>.isConnected ⟨e x,mBS hε⟩).image _
   (e.continuousOn_symm.mono λ z hz=> by obtain ⟨w,hw,rfl⟩:=hball hz;exact e.map_source hw.2)
 exact ⟨B,⟨gX,⟨hx,mBS hε⟩,kv⟩,hBsub.trans hGs⟩
lemma tl {M:Type}[TS M][T2Space M]
 [SecondCountableTopology M][CS (E4) M] :
 SecondCountableTopology (OC M):= by
 have:=tC (M:=M)
 let ℬ:=TopologicalSpace.countableBasis M;have hℬ_cnt:=TopologicalSpace.countable_countableBasis M;have hℬ_bas:=TopologicalSpace.isBasis_countableBasis M;obtain ⟨𝒟,h𝒟_cnt,h𝒟_dense⟩:=TopologicalSpace.exists_countable_dense M;let idx:={p:ℬ × 𝒟 // p.2.1∈p.1.1/\∃ K a,xq M K a/\connectedComponentIn p.1.1 p.2.1⊆interior K}
 have:Countable ℬ:=hℬ_cnt.to_subtype
 have:Countable 𝒟:=h𝒟_cnt.to_subtype
 have:Countable idx:=iFS
 choose Ki μi kj jj using λ i:idx=>i.2.2
 let C (i:idx):Set M:=connectedComponentIn i.1.1.1 i.1.2.1;let Spos (i:idx):Set (OC M):=yE ⁻¹' C i∩yS (Ki i) (μi i);let Sneg (i:idx):Set (OC M):=yE ⁻¹' C i∩yS (Ki i) (-(μi i));have jl:∀ i:idx,Ip (C i):=λ i=>(hℬ_bas.isOpen i.1.1.2).connectedComponentIn;refine ⟨⟨range Spos∪range Sneg,(Set.countable_range _).union (Set.countable_range _),?_⟩⟩
 change g4 M=TopologicalSpace.generateFrom (range Spos∪range Sneg);rw[(oBB (M:=M)).eq_generateFrom];refine le_antisymm ?_ ?_
 · refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
   rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
   · exact ((jl i).preimage oPC).inter (oBB.isOpen ⟨Ki i,μi i,kj i,rfl⟩)
   · exact ((jl i).preimage oPC).inter (oBB.isOpen ⟨Ki i,-(μi i),v6 (kj i),rfl⟩)
 · refine TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr ?_
   rintro _ ⟨K,a,hK,rfl⟩
   refine (@isOpen_iff_forall_mem_open (OC M) (TopologicalSpace.generateFrom (range Spos∪range Sneg)) (yS K a)).mpr
    λ (q:OC M) (hqm:q∈yS K a)=>?_
   obtain ⟨hq,he⟩:=hqm;obtain ⟨B,hBℬ,hqB,hBK⟩:=hℬ_bas.mem_nhds_iff.mp (isOpen_interior.mem_nhds hq);have hcomp_open:Ip (connectedComponentIn B q.1):=(hℬ_bas.isOpen hBℬ).connectedComponentIn;obtain ⟨d,hdC,hd𝒟⟩:=h𝒟_dense.inter_open_nonempty _ hcomp_open ⟨q.1,mem_connectedComponentIn hqB⟩;have hdB:d∈B:=connectedComponentIn_subset B q.1 hdC;have hceq:connectedComponentIn B d=connectedComponentIn B q.1:=(connectedComponentIn_eq hdC).symm;have gE:connectedComponentIn B d⊆interior K:=hceq.symm ▸ (connectedComponentIn_subset B q.1).trans hBK;let i:idx:=⟨(⟨B,hBℬ⟩,⟨d,hd𝒟⟩),⟨hdB,K,a,hK,gE⟩⟩
   have q6:q.1∈C i:= by dsimp[C,i];rw[hceq];exact mem_connectedComponentIn hqB
   have qn:q.1∈interior (Ki i):=jj i q6;rcases t6 ((kj i).2 q.1 (iS qn)) q.2.2 with hp|hn
   · refine ⟨Spos i,?_,TopologicalSpace.isOpen_generateFrom_of_mem (Or.inl ⟨i,rfl⟩),⟨q6,qn,hp.symm⟩⟩
     rintro p ⟨hpC,hpK,hpe⟩
     have hag:=td (kj i) hK isPreconnected_connectedComponentIn
      (jj i) gE q6 (by rw[hp.symm,he]) p.1 hpC
     exact ⟨gE hpC,by rw[<- hpe,<- hag]⟩
   · refine ⟨Sneg i,?_,TopologicalSpace.isOpen_generateFrom_of_mem (Or.inr ⟨i,rfl⟩),⟨q6,qn,by rw[map_neg];exact hn.symm⟩⟩
     rintro p ⟨hpC,hpK,hpe⟩
     have hag:=td (v6 (kj i)) hK isPreconnected_connectedComponentIn
      (jj i) gE q6 (by rw[map_neg,hn.symm,he]) p.1 hpC
     exact ⟨gE hpC,by rw[<- hpe,<- hag]⟩
def tU {M:Type}[TS M][T2Space M]
 [CS (E4) M] (q:OC M) :
 OH (OC M) (E4):= by
 let e:=chartAt (E4) q.1;have kG:=wX e.open_source (mem_chart_source (E4) q.1) q.2.1 q.2.2;let K:=cc kG;let a:=cc (zP kG);have hs:=zP (zP kG);have hK:xq M K a:=⟨hs.1,hs.2.2.2.2.1⟩;have hsub:interior K⊆e.source:=interior_subset.trans hs.2.2.1;let hh:=cc (vT hK);have hhh:=zP (vT hK)
 have kf:∀ z,z∈e '' interior K->e.symm z∈interior K:= by rintro z ⟨y,hy,rfl⟩;rwa [e.left_inv (hsub hy)]
 let invF:E4->OC M:=λ z=>if hz:z∈e '' interior K then (hh.symm ⟨e.symm z,kf z hz⟩).1 else q
 exact {
  toFun:=λ p=>e p.1
  invFun:=invF
  source:=yS K a
  target:=e '' interior K
  map_source':=λ p hp=>⟨p.1,hp.1,rfl⟩
  map_target':=λ z hz=> by dsimp only[invF];rw[dif_pos hz];exact (hh.symm _).2
  left_inv':=λ p hp=> by
   have hz:e p.1∈e '' interior K:=⟨p.1,hp.1,rfl⟩;dsimp only[invF];rw[dif_pos hz]
   have heq:(⟨e.symm (e p.1),kf (e p.1) hz⟩:↥(interior K))=hh ⟨p,hp⟩:=
    zN ((e.left_inv (hsub hp.1)).trans (hhh ⟨p,hp⟩).symm)
   exact (cA (λ u=>(hh.symm u).1) heq).trans (cA Subtype.val (hh.symm_apply_apply ⟨p,hp⟩))
  right_inv':=λ z hz=> by
   dsimp only[invF];rw[dif_pos hz]
   have h1:(hh.symm ⟨e.symm z,kf z hz⟩).1.1=e.symm z:=
    (hhh (hh.symm _)).symm.trans (cA Subtype.val (hh.apply_symm_apply _))
   rw[h1];obtain ⟨y,hy,rfl⟩:=hz;exact e.right_inv (e.map_source (hsub hy))
  open_source:=oBB.isOpen ⟨K,a,hK,rfl⟩
  open_target:=e.isOpen_image_of_subset_source isOpen_interior hsub
  continuousOn_toFun:=e.continuousOn.comp oPC.continuousOn (λ _ hp=>hsub hp.1)
  continuousOn_invFun:= by
   refine continuousOn_iff_continuous_domRestrict.mpr ?_
   let g:↥(e '' interior K)->↥(interior K):=λ z=>⟨e.symm z.1,kf z.1 z.2⟩
   have hg:Continuous g:=(e.continuousOn_symm.comp_continuous csv
    (λ z=> by obtain ⟨y,hy,hy'⟩:=z.2;rw[<- hy'];exact e.map_source (hsub hy))).subtype_mk _
   have hfn:(e '' interior K).domRestrict invF=λ z=>(hh.symm (g z)).1:=
    funext λ z=>dif_pos z.2
   rw[hfn];exact csv.comp (hh.symm.continuous.comp hg) }
instance oCS {M:Type}[TS M][T2Space M]
 [CS (E4) M] :
 CS (E4) (OC M) where
 atlas:=range (tU (M:=M))
 chartAt:=tU
 mem_chart_source q:= by dsimp only[tU];have hs:=zP (zP (wX (chartAt (E4) q.1).open_source (mem_chart_source (E4) q.1) q.2.1 q.2.2));exact ⟨hs.2.1,hs.2.2.2.1 (iS hs.2.1)⟩
 chart_mem_atlas q:=⟨q,rfl⟩
def vW {M:Type}[TS M][T2Space M]
 [CS (E4) M]{K:Set M}{a:RH ℤ 4 M Kᶜ}
 (hK:xq M K a) {A:Set (OC M)} (hAc:IC A) (hAS:A⊆yS K a) :
 RH ℤ 4 (OC M) Aᶜ ≃ₗ[ℤ] RH ℤ 4 M (yE '' A)ᶜ:= by
 have:=uJ (M:=M)
 let S:Set (OC M):=yS K a;let U:Set M:=interior K;have ku:Ip S:=oBB.isOpen ⟨K,a,hK,rfl⟩;have hBcomp:IC (yE '' A):=hAc.image oPC
 have hBU:yE '' A⊆U:= by rintro _ ⟨p,hp,rfl⟩;exact (hAS hp).1
 let hh:=cc (vT hK);have hhh:=zP (vT hK);let hhCM:C(↥S,↥U):=⟨hh,hh.continuous⟩;let hhInv:C(↥U,↥S):=⟨hh.symm,hh.symm.continuous⟩
 have hto:∀ p∈Subtype.val ⁻¹' Aᶜ,hhCM p∈Subtype.val ⁻¹' (yE '' A)ᶜ:=λ p hp hmem=> by
  obtain ⟨r,hrA,hrp⟩:=hmem
  have heq:hh p=hh ⟨r,hAS hrA⟩:=zN (by rw[hhh ⟨r,hAS hrA⟩];exact hrp.symm)
  have:p.1=r:=cA Subtype.val (hh.injective heq)
  exact hp (this ▸ hrA)
 have ks:∀ y∈Subtype.val ⁻¹' (yE '' A)ᶜ,hhInv y∈Subtype.val ⁻¹' Aᶜ:=λ y hy hmem=>
  hy ⟨(hh.symm y).1,hmem,(hhh (hh.symm y)).symm.trans (cA Subtype.val (hh.apply_symm_apply y))⟩
 let eMid:RH ℤ 4 ↥S (Subtype.val ⁻¹' Aᶜ) ≃ₗ[ℤ] RH ℤ 4 ↥U (Subtype.val ⁻¹' (yE '' A)ᶜ):=
  lO (zu ℤ 4 hhCM hto) (zu ℤ 4 hhInv ks)
   (lE λ α=>inductionOn' α λ z=>cA zD (zN (by
    change sM ℤ 4 hhCM (sM ℤ 4 hhInv z.1)=z.1
    rw[<- lC,<- yR,show hhCM.comp hhInv=zR ↥U from cE hh.apply_symm_apply,sMi];rfl)))
   (lE λ α=>inductionOn' α λ z=>cA zD (zN (by
    change sM ℤ 4 hhInv (sM ℤ 4 hhCM z.1)=z.1
    rw[<- lC,<- yR,show hhInv.comp hhCM=zR ↥S from cE hh.symm_apply_apply,sMi];rfl)))
 exact (yW ℤ 4 S A ku hAc.isClosed.isOpen_compl hAS).symm.trans
  (eMid.trans (yW ℤ 4 U (yE '' A) isOpen_interior hBcomp.isClosed.isOpen_compl hBU))
lemma tO {M:Type}[TS M][T2Space M]
 [CS (E4) M]{K:Set M}{a:RH ℤ 4 M Kᶜ}
 (hK:xq M K a) {A B:Set (OC M)}
 (hAc:IC A) (hBc:IC B) (hBA:B⊆A) (hAS:A⊆yS K a)
 (α:RH ℤ 4 (OC M) Aᶜ) :
 vW hK hBc (hBA.trans hAS) (xa ℤ hBA α) =
 xa ℤ (image_mono hBA) (vW hK hAc hAS α):= by
 have:=uJ (M:=M)
 let S:Set (OC M):=yS K a;let U:Set M:=interior K;have ku:Ip S:=oBB.isOpen ⟨K,a,hK,rfl⟩;have hAC_comp:IC (yE '' A):=hAc.image oPC;have hBC_comp:IC (yE '' B):=hBc.image oPC
 have hAU:yE '' A⊆U:= by rintro _ ⟨p,hp,rfl⟩;exact (hAS hp).1
 have hBU:yE '' B⊆U:=(image_mono hBA).trans hAU;let eA:=yW ℤ 4 S A ku hAc.isClosed.isOpen_compl hAS;let eB:=yW ℤ 4 S B ku hBc.isClosed.isOpen_compl (hBA.trans hAS);let α':=eA.symm α;have hα:α=eA α':=(eA.apply_symm_apply α).symm;rw[hα]
 have h1:xa ℤ hBA (eA α')=eB (zu ℤ 4 (zR ↥S) (λ _ (hp:_∈Subtype.val ⁻¹' Aᶜ)=>show _∈Subtype.val ⁻¹' Bᶜ from λ hB=>hp (hBA hB)) α'):=
  inductionOn' α' λ z=>cA zD (zN (by
   change sM ℤ 4 (zR _) (sM ℤ 4 iM z.1) =
    sM ℤ 4 iM (sM ℤ 4 (zR ↥S) z.1)
   rw[sMi,sMi];rfl))
 dsimp only[vW];simp only[LinearEquiv.trans_apply];rw[h1,eB.symm_apply_apply,eA.symm_apply_apply]
 refine inductionOn' α' λ z=>cA zD (zN (by
  change sM ℤ 4 iM (sM ℤ 4 _ (sM ℤ 4 (zR ↥S) z.1)) =
   sM ℤ 4 (zR M) (sM ℤ 4 iM (sM ℤ 4 _ z.1))
  rw[sMi,sMi];rfl))
def vx {M:Type}[TS M][T2Space M]
 [CS (E4) M] (q:OC M) :
 RH ℤ 4 (OC M) {q}ᶜ ≃ₗ[ℤ] RH ℤ 4 M {q.1}ᶜ:= by
 have hsp:=wX isOpen_univ (mem_univ q.1) q.2.1 q.2.2;let K:=cc hsp;let a:=cc (zP hsp);have hs:=zP (zP hsp);have hK:xq M K a:=⟨hs.1,hs.2.2.2.2.1⟩
 have hqS:({q}:Set (OC M))⊆yS K a:=
  sSs ⟨hs.2.1,hs.2.2.2.1 (iS hs.2.1)⟩
 exact (vW hK isCompact_singleton hqS).trans
  (xd ℤ 4 (by simp[yE]))
lemma j1 {M:Type}[TS M][T2Space M]
 [CS (E4) M]{K:Set M}{a:RH ℤ 4 M Kᶜ}
 (hK:xq M K a) {W:Set (OC M)} (kN:Ip W)
 {q:OC M} (hqW:q∈W) (hWS:W⊆yS K a)
 (hqc:IsClosed ({q}:Set (OC M)))
 (hf:∀ p∈Subtype.val ⁻¹' ({q}:Set (OC M))ᶜ,p.1.1∈({q.1}:Set M)ᶜ)
 (α:RH ℤ 4 ↥W (Subtype.val ⁻¹' ({q}:Set (OC M))ᶜ)) :
 xd ℤ 4 (by simp[yE])
  (vW hK isCompact_singleton (sSs (hWS hqW))
   (yW ℤ 4 W {q} kN hqc.isOpen_compl (sSs hqW) α)) =
 zu ℤ 4 ⟨λ p=>p.1.1,oPC.comp csv⟩ hf α:= by
 have:=uJ (M:=M)
 let S:Set (OC M):=yS K a;have ku:Ip S:=oBB.isOpen ⟨K,a,hK,rfl⟩;let inclWS:C(↥W,↥S):=⟨λ p=>⟨p.1,hWS p.2⟩,csv.subtype_mk _⟩;let eS:=yW ℤ 4 S {q} ku hqc.isOpen_compl (sSs (hWS hqW))
 have kF:yW ℤ 4 W {q} kN hqc.isOpen_compl (sSs hqW) α =
  eS (zu ℤ 4 inclWS (λ _ hp=>hp) α):=
  inductionOn' α λ z=>cA zD (zN (by
   change sM ℤ 4 iM z.1=sM ℤ 4 iM (sM ℤ 4 inclWS z.1)
   rw[<- lC,<- yR];rfl))
 rw[kF];dsimp only[vW];simp only[LinearEquiv.trans_apply];rw[eS.symm_apply_apply];let hh:=cc (vT hK);have hhh:=zP (vT hK);let hhCM:C(↥S,↥(interior K)):=⟨hh,hh.continuous⟩
 have hcomp:((iM:C(↥(interior K),M)).comp
  (hhCM.comp inclWS)) =
  ⟨λ p=>p.1.1,oPC.comp csv⟩:=
  cE λ p=>hhh (inclWS p)
 have ty:∀ {P Q:Set M} (he:P=Q) (h1:∀ p∈Subtype.val ⁻¹' ({q}:Set (OC M))ᶜ,((iM:C(↥(interior K),M)).comp (hhCM.comp inclWS)) p∈P)
  (h2:∀ p∈Subtype.val ⁻¹' ({q}:Set (OC M))ᶜ,(⟨λ p=>p.1.1,oPC.comp csv⟩:C(↥W,M)) p∈Q)
  (z:↥(y6 ℤ 4 ↥W (Subtype.val ⁻¹' ({q}:Set (OC M))ᶜ))),
  xd ℤ 4 he (zu ℤ 4 ((iM:C(↥(interior K),M)).comp (hhCM.comp inclWS)) h1 (mk'' z)) =
  zu ℤ 4 ⟨λ p=>p.1.1,oPC.comp csv⟩ h2 (mk'' z):= by
  rintro _ _ rfl _ _ z
  exact cA zD (zN (by
   change sM ℤ 4 _ z.1=sM ℤ 4 _ z.1;rw[hcomp]))
 refine inductionOn' α λ z=>?_
 have hgen1:xd ℤ 4 (show (yE '' ({q}:Set (OC M)))ᶜ={q.1}ᶜ by simp[yE])
  (zu ℤ 4 ((iM:C(↥(interior K),M)).comp (hhCM.comp inclWS))
   (λ p hp=> by
    have:((iM:C(↥(interior K),M)).comp (hhCM.comp inclWS)) p=p.1.1:=hhh (inclWS p)
    rw[this];simpa [yE] using hf p hp) (mk'' z)) =
  zu ℤ 4 ⟨λ p=>p.1.1,oPC.comp csv⟩ hf (mk'' z):=
  ty (by simp[yE]) _ hf z
 refine (cA (xd ℤ 4 (by simp[yE])) (cA zD (zN ?_))).trans hgen1
 change sM ℤ 4 iM (sM ℤ 4 hhCM (sM ℤ 4 inclWS z.1)) =
  sM ℤ 4 ((iM:C(↥(interior K),M)).comp (hhCM.comp inclWS)) z.1
 rw[<- lC,<- lC,<- yR,<- yR];rfl
lemma tR {M:Type}[TS M][T2Space M]
 [CS (E4) M]{K:Set M}{b:RH ℤ 4 M Kᶜ}
 (hK:xq M K b) {q:OC M} (hqS:q∈yS K b) :
 ∀ α,vx q α =
  xd ℤ 4 (by simp[yE])
   (vW hK isCompact_singleton (sSs hqS) α):= by
 have:=uJ (M:=M)
 intro α;have hsp:=wX isOpen_univ (mem_univ q.1) q.2.1 q.2.2;let K₀:=cc hsp;let b₀:=cc (zP hsp);have hs₀:=zP (zP hsp);have hK0:xq M K₀ b₀:=⟨hs₀.1,hs₀.2.2.2.2.1⟩;have hq0:q∈yS K₀ b₀:=⟨hs₀.2.1,hs₀.2.2.2.1 (iS hs₀.2.1)⟩;let W:Set (OC M):=yS K₀ b₀∩yS K b;have kN:Ip W:=(oBB.isOpen ⟨K₀,b₀,hK0,rfl⟩).inter
  (oBB.isOpen ⟨K,b,hK,rfl⟩)
 let eW:=yW ℤ 4 W {q} kN isClosed_singleton.isOpen_compl (sSs ⟨hq0,hqS⟩);let a:=eW.symm α;have hα:α=eW a:=(eW.apply_symm_apply α).symm;rw[hα]
 have hWf:∀ p:↥W,p∈Subtype.val ⁻¹' ({q}:Set (OC M))ᶜ->p.1.1∈({q.1}:Set M)ᶜ:=
  λ p (hp:p.1 ≠ q) (heq:p.1.1=q.1)=> by
   obtain ⟨hh,hhh⟩:=vT hK
   have h1:(⟨p.1,p.2.2⟩:↥(yS K b))=⟨q,hqS⟩:=
    hh.injective (zN ((hhh ⟨p.1,p.2.2⟩).trans (heq.trans (hhh ⟨q,hqS⟩).symm)))
   exact hp (cA Subtype.val h1)
 exact (j1 hK0 kN ⟨hq0,hqS⟩ iL isClosed_singleton hWf a).trans
  (j1 hK kN ⟨hq0,hqS⟩ iR isClosed_singleton hWf a).symm
def tm {M:Type}[TS M][T2Space M]
 [CS (E4) M]:ROr ℤ (OC M):= by
 have:=uJ (M:=M)
 let loc:∀ q:OC M,RH ℤ 4 (OC M) {q}ᶜ:=λ q=>
  (vx q).symm q.2.1
 have ty:∀ q:OC M,v7 ℤ q (loc q):=λ q a=> by
  let e:=vx q;obtain ⟨r,hr,hu⟩:=q.2.2 (e a)
  refine ⟨r,e.injective (by rw[mS1];change r•e (e.symm q.2.1)=e a;rw[e.apply_symm_apply];exact hr),
   λ s hs=>hu s (by have:=cA e hs;rw[mS1] at this;change s•e (e.symm q.2.1)=e a at this;rwa [e.apply_symm_apply] at this)⟩
 refine ⟨loc,ty,λ q=>?_⟩
 obtain ⟨K,b,hKc,hint,_,hμq,hgenK,_⟩:=
  wX isOpen_univ (mem_univ q.1) q.2.1 q.2.2
 have hK:xq M K b:=⟨hKc,hgenK⟩
 obtain ⟨D,ν,hDc,kA,hDK_int,hνq,_,_⟩:=
  wX isOpen_interior hint q.2.1 q.2.2
 obtain ⟨hh,hhh⟩:=vT hK;let A:Set (OC M):=Subtype.val '' (hh.symm '' (Subtype.val ⁻¹' D:Set ↥(interior K)))
 have hAc:IC A:= by
  have hD_sub:IC (Subtype.val ⁻¹' D:Set ↥(interior K)):=
   IsInducing.subtypeVal.isCompact_iff.mpr (by rwa [Set.image_preimage_eq_of_subset (by rwa [Subtype.range_coe])])
  exact (hD_sub.image hh.symm.continuous).image csv
 have hAS:A⊆yS K b:= by rintro _ ⟨p,_,rfl⟩;exact p.2
 have hImg:yE '' A=D:= by
  ext y;constructor
  · rintro ⟨_,⟨_,⟨z,hzD,rfl⟩,rfl⟩,rfl⟩
    have heq:(hh.symm z).1.1=z.1:=(hhh (hh.symm z)).symm.trans (cA Subtype.val (hh.apply_symm_apply z));rw[yE,heq];exact hzD
  · intro hyD
    let z:↥(interior K):=⟨y,hDK_int hyD⟩
    exact ⟨(hh.symm z).1,⟨hh.symm z,⟨z,hyD,rfl⟩,rfl⟩,
     (hhh (hh.symm z)).symm.trans (cA Subtype.val (hh.apply_symm_apply z))⟩
 have hqint:q∈interior A:= by
  let O:Set (OC M):=yE ⁻¹' interior D∩yS K b;have hOopen:Ip O:=(isOpen_interior.preimage oPC).inter
   (oBB.isOpen ⟨K,b,hK,rfl⟩)
  have hqO:q∈O:=⟨kA,hint,hμq (iS hint)⟩
  have hOA:O⊆A:=λ p ⟨hpD,hpS⟩=> by
   have hpD':p.1∈D:=iS (by exact hpD:p.1∈interior D)
   let z:↥(interior K):=⟨p.1,hDK_int hpD'⟩;refine ⟨⟨p,hpS⟩,⟨z,hpD',?_⟩,rfl⟩
   apply hh.injective;rw[hh.apply_symm_apply];exact zN (hhh ⟨p,hpS⟩).symm
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (hOopen.mem_nhds hqO) hOA)
 let eImg:=xd ℤ 4 (cA compl hImg);let μD:RH ℤ 4 M Dᶜ:=xa ℤ (hDK_int.trans iS) b;let μA:RH ℤ 4 (OC M) Aᶜ:=(vW hK hAc hAS).symm (eImg.symm μD);refine ⟨A,μA,hAc,hqint,λ p hp=>?_⟩
 apply (vx p).injective
 change vx p (xa ℤ (sSs hp) μA) =
  vx p ((vx p).symm p.2.1)
 rw[(vx p).apply_symm_apply,tR hK (hAS hp)];rw[tO hK hAc isCompact_singleton (sSs hp) hAS];have hμA':vW hK hAc hAS μA=eImg.symm μD:=(vW hK hAc hAS).apply_symm_apply _;rw[hμA'];have hpD:p.1∈D:=hImg ▸ ⟨p,hp,rfl⟩
 have kF:xd ℤ 4 (by simp[yE]) (xa ℤ (image_mono (sSs hp)) (eImg.symm μD)) =
  yj ℤ hpD μD:= by
  have hS:∀ y∈Dᶜ,(zR M) y∈({p.1}:Set M)ᶜ:=λ y hy h=>hy (by rw[show y=p.1 from h];exact hpD)
  have hQ:∀ y∈(yE '' A)ᶜ,(zR M) y∈({p.1}:Set M)ᶜ:=λ y hy h=>hy (by rw[show y=p.1 from h];exact ⟨p,hp,rfl⟩)
  have hQ1:∀ y∈(yE '' A)ᶜ,(zR M) y∈(yE '' ({p}:Set (OC M)))ᶜ:=
   λ y hy h=>hy (image_mono (sSs hp) h)
  have he:xd ℤ 4 (show (yE '' ({p}:Set (OC M)))ᶜ=({p.1}:Set M)ᶜ by simp[yE])
   (xa ℤ (image_mono (sSs hp)) (eImg.symm μD)) =
   zu ℤ 4 (zR M) hQ (eImg.symm μD):=
   (u0 ℤ 4 (show (yE '' ({p}:Set (OC M)))ᶜ=({p.1}:Set M)ᶜ by simp[yE]) hQ1 hQ (eImg.symm μD)).symm
  rw[he];have hS0:∀ y∈Dᶜ,(zR M) y∈Dᶜ:=λ _ hy=>hy;have qp:=vE ℤ (cA compl hImg) hQ hS0 hS μD
  have hid:zu ℤ 4 (zR M) hS0 μD=μD:=inductionOn' μD λ z=>cA zD (zN (by
   change sM ℤ 4 (zR M) z.1=z.1;rw[sMi];rfl))
  rw[qp,hid];rfl
 rw[kF,yb];exact (hAS hp).2
lemma tT {M:Type}[TS M][T2Space M]
 [CS (E4) M][ConnectedSpace M]
 (hdisc:¬ ConnectedSpace (OC M)):Nonempty (ROr ℤ M):= by
 have:=uJ (M:=M)
 have:LocallyConnectedSpace (OC M):=tC
 have:LocallyConnectedSpace M:=tC
 obtain ⟨x₀⟩:=(iFS:Nonempty M);obtain ⟨q0,_⟩:=oPS x₀;let C:Set (OC M):=connectedComponent q0;have jl:Ip C:=isOpen_connectedComponent;have hCcl:IsClosed C:=isClosed_connectedComponent;have hCne:C.Nonempty:=⟨q0,mem_connectedComponent⟩;have hproj_open:Ip (yE '' C):=oPCM.isLocalHomeomorph.isOpenMap C jl
 have ko:∀ {K:Set M}{d:RH ℤ 4 M Kᶜ} (hK:xq M K d) {B:Set M},
  IsConnected B->B⊆interior K->∀ {p:OC M},p∈yS K d->p.1∈B->p∈C ->
  ∀ y∈B,∃ r∈C,r.1=y/\r∈yS K d:= by
  intro K d hK B hBc hBK p hpS hpB hpC y hyB;obtain ⟨hh,hhh⟩:=vT hK;let S:Set (OC M):=Subtype.val '' (hh.symm '' (Subtype.val ⁻¹' B:Set ↥(interior K)))
  have hBsub_conn:IsConnected (Subtype.val ⁻¹' B:Set ↥(interior K)):= by
   refine ⟨⟨⟨p.1,hBK hpB⟩,hpB⟩,λ u v hu hv hcov hnu hnv=>?_⟩
   obtain ⟨w,hw⟩:=hBc.isPreconnected (Subtype.val '' u) (Subtype.val '' v)
    (isOpen_interior.isOpenMap_subtype_val u hu) (isOpen_interior.isOpenMap_subtype_val v hv)
    (λ z hz=> by
     rcases hcov (show (⟨z,hBK hz⟩:↥(interior K))∈Subtype.val ⁻¹' B from hz) with hzu|hzv
     · exact Or.inl ⟨⟨z,hBK hz⟩,hzu,rfl⟩
     · exact Or.inr ⟨⟨z,hBK hz⟩,hzv,rfl⟩)
    (by obtain ⟨a,haB,hau⟩:=hnu;exact ⟨a.1,haB,a,hau,rfl⟩)
    (by obtain ⟨a,haB,hav⟩:=hnv;exact ⟨a.1,haB,a,hav,rfl⟩)
   rcases hw.2 with ⟨⟨a,hau,haw⟩,⟨b,hbv,hbw⟩⟩;have hwK:w∈interior K:=hBK hw.1;exact ⟨⟨w,hwK⟩,hw.1,(zN (a₁:=a) (a₂:=⟨w,hwK⟩) haw) ▸ hau,(zN (a₁:=b) (a₂:=⟨w,hwK⟩) hbw) ▸ hbv⟩
  have hSconn:IsConnected S:=(hBsub_conn.image hh.symm hh.symm.continuous.continuousOn).image Subtype.val csv.continuousOn
  have hp_in_S:p∈S:=⟨⟨p,hpS⟩,⟨⟨p.1,hBK hpB⟩,hpB,hh.injective (by rw[hh.apply_symm_apply];exact zN (hhh ⟨p,hpS⟩).symm)⟩,rfl⟩
  have hSC:S⊆C:= by
   have h1:S⊆connectedComponent p:=hSconn.isPreconnected.subset_connectedComponent hp_in_S;have hceq:C=connectedComponent p:=connectedComponent_eq hpC;exact hceq.symm ▸ h1
  let r:=(hh.symm ⟨y,hBK hyB⟩).1;have hrS:r∈S:=⟨hh.symm ⟨y,hBK hyB⟩,⟨⟨y,hBK hyB⟩,hyB,rfl⟩,rfl⟩;exact ⟨r,hSC hrS,(hhh (hh.symm ⟨y,hBK hyB⟩)).symm.trans (cA Subtype.val (hh.apply_symm_apply ⟨y,hBK hyB⟩)),(hh.symm ⟨y,hBK hyB⟩).2⟩
 have hproj_cl:IsClosed (yE '' C):= by
  rw[<- isOpen_compl_iff];refine isOpen_iff_forall_mem_open.mpr λ x hx=>?_
  obtain ⟨qx,hqx⟩:=oPS x;subst hqx;obtain ⟨K,d,hKc,hint,_,_,ty,_⟩:=wX isOpen_univ (mem_univ qx.1) qx.2.1 qx.2.2;have hK:xq M K d:=⟨hKc,ty⟩;let B:Set M:=connectedComponentIn (interior K) qx.1;have gX:Ip B:=isOpen_interior.connectedComponentIn;have hBsub:B⊆interior K:=connectedComponentIn_subset _ _;have kv:IsConnected B:=isConnected_connectedComponentIn_iff.mpr hint;refine ⟨B,λ y hyB ⟨p,hpC,hpy⟩=>?_,gX,mem_connectedComponentIn hint⟩
  have hp1:p.1=y:=hpy;have hpB:p.1∈B:=hp1.symm ▸ hyB;have hpt:p.1∈interior K:=hBsub hpB;rcases t6 (ty p.1 (iS hpt)) p.2.2 with hp|hn
  · obtain ⟨r,hrC,hrx,_⟩:=ko hK kv hBsub ⟨hpt,hp.symm⟩ hpB hpC qx.1 (mem_connectedComponentIn hint)
    exact hx ⟨r,hrC,hrx⟩
  · obtain ⟨r,hrC,hrx,_⟩:=ko (v6 hK) kv hBsub ⟨hpt,by rw[map_neg];exact hn.symm⟩ hpB hpC qx.1 (mem_connectedComponentIn hint)
    exact hx ⟨r,hrC,hrx⟩
 have jE:yE '' C=univ:=
  IsClopen.eq_univ ⟨hproj_cl,hproj_open⟩ (hCne.image yE)
 have huniq_fib:∀ x:M,∃! q:OC M,q∈C/\q.1=x:=λ x=> by
  obtain ⟨q,hqC,hqx⟩:=(Set.eq_univ_iff_forall.mp jE) x;refine ⟨q,⟨hqC,hqx⟩,λ q' ⟨hq'C,hq'x⟩=>?_⟩
  by_contra hne
  have ks:q'=xG q:=(tB (hqx.trans hq'x.symm)).resolve_left hne
  have hinvC:∀ p∈C,xG p∈C:=λ p hp=> by
   have h1:IsConnected (xG '' C):=isConnected_connectedComponent.image xG orientInv_continuous.continuousOn;have hsub:xG '' C⊆connectedComponent (xG q):=h1.isPreconnected.subset_connectedComponent ⟨q,hqC,rfl⟩;have hceq:C=connectedComponent (xG q):=connectedComponent_eq (show xG q∈C from ks ▸ hq'C);exact (hceq.symm ▸ hsub) ⟨p,hp,rfl⟩
  have hCuniv:C=univ:=Set.eq_univ_iff_forall.mpr λ p=> by
   obtain ⟨r,hrC,hrx⟩:=(Set.eq_univ_iff_forall.mp jE) p.1;rcases tB hrx with rfl|rfl
   · exact hrC
   · exact hinvC r hrC
  have jF:PreconnectedSpace (OC M):=
   ⟨by rw[<- hCuniv];exact isPreconnected_connectedComponent⟩
  exact hdisc { toPreconnectedSpace:=jF,toNonempty:=⟨q0⟩ }
 choose sec jD using huniq_fib
 let locSec:∀ x:M,RH ℤ 4 M {x}ᶜ:=λ x=>xd ℤ 4 (cA (λ z=>({z}:Set M)ᶜ) (jD x).1.2) (sec x).2.1
 have gh:∀ x:M,v7 ℤ x (locSec x):=λ x c=> by
  let e:=xd ℤ 4 (cA (λ z=>({z}:Set M)ᶜ) (jD x).1.2);obtain ⟨r,hr,hu⟩:=(sec x).2.2 (e.symm c)
  refine ⟨r,e.symm.injective (by rw[mS1];change r•e.symm (e (sec x).2.1)=e.symm c;rw[e.symm_apply_apply];exact hr),
   λ s hs=>hu s (by have:=cA e.symm hs;rw[mS1] at this;change s•e.symm (e (sec x).2.1)=e.symm c at this;rwa [e.symm_apply_apply] at this)⟩
 refine ⟨⟨locSec,gh,λ x=>?_⟩⟩
 obtain ⟨K,d,hKc,hint,_,hμx,ty,_⟩:=wX isOpen_univ (mem_univ x) (locSec x) (gh x);have hK:xq M K d:=⟨hKc,ty⟩;obtain ⟨e,r,hx,hr,h4r,hDcomp,qh,hDK⟩:=wl isOpen_interior hint;let D:Set M:=e.source∩e ⁻¹' closedBall (e x) r
 have kD:closedBall (e x) r⊆e.target:=
  (mCB (by linarith:r < 4*r)).trans h4r
 have hDconn:IsConnected D:= by
  have heq:D=e.symm '' closedBall (e x) r:= by
   ext y;constructor
   · rintro ⟨hy,hby⟩;exact ⟨e y,hby,e.left_inv hy⟩
   · rintro ⟨z,hz,rfl⟩
     have hzt:z∈e.target:=kD hz
     exact ⟨e.map_target hzt,by rw[mem_preimage,e.right_inv hzt];exact hz⟩
  rw[heq];exact (convex_closedBall (e x) r |>.isConnected ⟨e x,mMS hr.le⟩).image
   e.symm (e.continuousOn_symm.mono kD)
 have q3:∀ {y z:M} (hyz:y=z) (hyK:y∈K) (hzK:z∈K) (ω:RH ℤ 4 M Kᶜ),
  xd ℤ 4 (cA (λ t=>({t}:Set M)ᶜ) hyz) (yj ℤ hyK ω)=yj ℤ hzK ω:= by
  rintro _ _ rfl _ _ _;rfl
 have hx_in_S:sec x∈yS K d:= by
  have hxK:x∈K:=iS hint;refine ⟨(jD x).1.2.symm ▸ hint,?_⟩
  have h1:=hμx hxK
  have h2:=q3 (jD x).1.2 (by rw[(jD x).1.2];exact hxK) hxK d
  apply (xd ℤ 4 (cA (λ t=>({t}:Set M)ᶜ) (jD x).1.2)).injective
  exact h2.trans h1
 refine ⟨D,xa ℤ (hDK.trans iS) d,hDcomp,qh,λ y hy=>?_⟩
 have hxB:(sec x).1∈D:=(jD x).1.2.symm ▸ iS qh;obtain ⟨q,hqC,hqx,hqS⟩:=ko hK hDconn hDK hx_in_S hxB (jD x).1.1 y hy;have hqeq:q=sec y:=(jD y).2 q ⟨hqC,hqx⟩;rw[yb];rw[hqeq] at hqS
 have h2:=q3 (jD y).1.2 (by rw[(jD y).1.2];exact hDK.trans iS hy) (hDK.trans iS hy) d
 rw[hqS.2] at h2;exact h2.symm
lemma th {M:Type}[TS M][T2Space M]
 [CS (E4) M]{n:ℕ} (J:SS n M)
 (q:OC M) (hq:yE q=J (sV 0)) :
 letI:=wN n
 letI:=wO n
 let hcov:=oPCM (M:=M)
 cc (hcov.existsUnique_continuousMap_lifts J (sV 0) (xG q) hq) =
 (⟨xG,orientInv_continuous⟩:C(OC M,OC M)).comp
  (cc (hcov.existsUnique_continuousMap_lifts J (sV 0) q hq)):= by
 let:=wN n
 let:=wO n
 let hcov:=oPCM (M:=M);have hsp:=zP (hcov.existsUnique_continuousMap_lifts J (sV 0) q hq);have hsp2:=zP (hcov.existsUnique_continuousMap_lifts J (sV 0) (xG q) hq)
 exact (hsp2.2 ((⟨xG,orientInv_continuous⟩:C(OC M,OC M)).comp
  (cc (hcov.existsUnique_continuousMap_lifts J (sV 0) q hq)))
  ⟨cA xG hsp.1.1,funext λ t=>cSA hsp.1.2 t⟩).symm
lemma ud {M:Type}[TS M][T2Space M]
 [CS (E4) M]{n:ℕ} (J:SS n M)
 (q:OC M) (hq:yE q=J (sV 0)) :
 letI:=wN n
 letI:=wO n
 let hcov:=oPCM (M:=M)
 vC (M:=M) n (sG J) =
  sG (cc (hcov.existsUnique_continuousMap_lifts J (sV 0) q hq)) +
  sG (cc (hcov.existsUnique_continuousMap_lifts J (sV 0) (xG q) hq)):= by
 let:=wN n
 let:=wO n
 let hcov:=oPCM (M:=M);let q0:=cc (oPS (J (sV 0)));let hq₀:=zP (oPS (J (sV 0)));simp only[vC,Finsupp.linearCombination_apply,sG,Finsupp.sum_single_index,zero_smul,one_smul];rcases tB (hq₀.trans hq.symm) with rfl|ks
 · rfl
 · have heq:q=xG q0:=ks
   subst heq
   rw[show cc (hcov.existsUnique_continuousMap_lifts J (sV 0) (xG (xG q0)) hq₀) =
    cc (hcov.existsUnique_continuousMap_lifts J (sV 0) q0 hq₀) by
    have h1:=zP (hcov.existsUnique_continuousMap_lifts J (sV 0) q0 hq₀);have h2:=zP (hcov.existsUnique_continuousMap_lifts J (sV 0) (xG (xG q0)) hq₀)
    exact (h2.2 _ ⟨h1.1.1.trans (o6 q0).symm,h1.1.2⟩).symm]
   exact add_comm _ _
lemma ue {M:Type}[TS M][T2Space M]
 [CS (E4) M] (n:ℕ) :
 (sB ℤ n (OC M)).comp (vC (M:=M) (n+1)) =
 (vC (M:=M) n).comp (sB ℤ n M):= by
 let:=wN n
 let:=wO n
 let:=wN (n+1)
 let:=wO (n+1)
 let hcov:=oPCM (M:=M);apply Finsupp.lhom_ext;intro J a
 have hs:Finsupp.single J a=a•sG J:= by ext b;simp[sG,Finsupp.single_apply]
 rw[hs,LinearMap.map_smul,LinearMap.map_smul,lC,lC];congr 1;let q0:=cc (oPS (J (sV 0)));let hq₀:=zP (oPS (J (sV 0)));let J₁:=cc (hcov.existsUnique_continuousMap_lifts J (sV 0) q0 hq₀);let J₂:=cc (hcov.existsUnique_continuousMap_lifts J (sV 0) (xG q0) hq₀);have hσ₁:=zP (hcov.existsUnique_continuousMap_lifts J (sV 0) q0 hq₀)
 have hσ₂:J₂=(⟨xG,orientInv_continuous⟩:C(OC M,OC M)).comp J₁:=
  th J q0 hq₀
 rw[ud J q0 hq₀,mA1,sBg,sBg,sBg,mSm,
  <- fMA]
 apply fC rfl;intro i _
 rw[mS1,<- sSA];congr 1;let q':=z8 i J₁ (sV 0);have hq':yE q'=z8 i J (sV 0):=cSA hσ₁.1.2 (zn i (sV 0));rw[ud (z8 i J) q' hq']
 have hf1:z8 i J₁=cc (hcov.existsUnique_continuousMap_lifts (z8 i J) (sV 0) q' hq'):=
  (zP (hcov.existsUnique_continuousMap_lifts (z8 i J) (sV 0) q' hq')).2 (z8 i J₁)
   ⟨rfl,funext λ t=>cSA hσ₁.1.2 (zn i t)⟩
 have hf2:z8 i J₂=cc (hcov.existsUnique_continuousMap_lifts (z8 i J) (sV 0) (xG q') hq'):= by
  have heq:z8 i J₂=(⟨xG,orientInv_continuous⟩:C(OC M,OC M)).comp (z8 i J₁):= by rw[hσ₂];exact cE λ _=>rfl
  rw[heq,hf1,th (z8 i J) q' hq']
 rw[hf1,hf2]
def uc {M:Type}[TS M][T2Space M]
 [CS (E4) M] :
 SH ℤ 4 M →ₗ[ℤ] SH ℤ 4 (OC M):=
 Submodule.mapQ _ _
  { toFun:=λ z=>⟨vC (M:=M) 4 z.1,by
     change sB ℤ 3 (OC M) (vC (M:=M) 4 z.1)=0;have h:=lF (ue (M:=M) 3) z.1;simp only[LinearMap.comp_apply] at h
     rw[h,show sB ℤ 3 M z.1=0 from z.2,mZ]⟩
    map_add':=λ a b=>zN (mA1 _ _ _)
    map_smul':=λ r a=>zN (mS1 _ _ _) }
  (λ z hz=> by
   obtain ⟨w,hw⟩:=hz
   exact ⟨vC (M:=M) 5 w,by
    have h:=lF (ue (M:=M) 4) w;simp only[LinearMap.comp_apply] at h
    exact h.trans (cA (vC (M:=M) 4) hw)⟩)
lemma tQ {M:Type}[TS M][T2Space M]
 [CS (E4) M] (α:SH ℤ 4 M) :
 zv ℤ 4 ⟨yE,oPC⟩ (uc α)=(2:ℤ)•α:= by
 refine inductionOn' α λ z=>?_
 apply cA zD;apply zN
 change sM ℤ 4 ⟨yE,oPC⟩ (vC (M:=M) 4 z.1)=(2:ℤ)•z.1;have h:=lF (tP (M:=M) 4) z.1;simpa only [lC,lSA,lI] using h
section S11
variable {R:Type*}[CR R]
lemma yM {k:ℕ}{X:Type*}[TS X] (φ:SS k X->R) (a b:SC R k X) :
 z4 R k φ (a+b)=z4 R k φ a+z4 R k φ b:=
 Finsupp.sum_add_index' (λ _=>zM1 _) (λ _ _ _=>add_mul _ _ _)
lemma y0 {k:ℕ}{X:Type*}[TS X] (φ:SS k X->R) (r:R) (a:SC R k X) :
 z4 R k φ (r•a)=r*z4 R k φ a:= by
 rw[z4,z4,Finsupp.sum_smul_index' (λ _=>zM1 _),Finsupp.mul_sum];exact fC rfl λ _ _=>mAs _ _ _
lemma zk {k:ℕ}{X:Type*}[TS X] (φ:SS k X->R) (J:SS k X) :
 z4 R k φ (sG J)=φ J:= by simp[z4,sG]
lemma zl {k:ℕ}{X b:Type*}[TS X] (φ:SS k X->R)
 (s:Finset b) (f:b->SC R k X) :
 z4 R k φ (∑ i∈s,f i)=∑ i∈s,z4 R k φ (f i):= by
 induction s using Finset.cons_induction with
 | empty=>simp
 | cons a s _ ih=>rw[Finset.sum_cons,Finset.sum_cons,yM,ih]
lemma y7 {k:ℕ}{X:Type*}[TS X] (φ:SS k X->R) (c:SC R (k+1) X) :
 z4 R k φ (sB R k X c)=z4 R (k+1) (z5 R k X φ) c:= by
 induction c using fIL with
 | zero=>simp
 | add _ _ ha hb=>rw[mA1,yM,yM,ha,hb]
 | single J r=>
  rw[show Finsupp.single J r=r•sG J by ext;simp[sG,Finsupp.single_apply],
   mS1,y0,y0,zk,sBg,zl]
  congr 1;exact fC rfl λ i _=> by rw[y0,zk]
lemma yh {k:ℕ}{X:Type*}[TS X]{A:Set X}{φ:SS k X->R}
 (hφ:φ∈z6 R k X A) {c:SC R k X} (hc:c∈sc R k X A):z4 R k φ c=0:= by
 unfold sc at hc
 induction hc using Submodule.span_induction with
 | mem x hx=>obtain ⟨J,hσ,rfl⟩:=hx;rw[zk];exact hφ J hσ
 | zero=>simp
 | add _ _ _ _ ha hb=>rw[yM,ha,hb,aZ]
 | smul _ _ _ ha=>rw[y0,ha,mZ0]
lemma vV {k:ℕ}{X Y:Type*}[TS X][TS Y]
 (f:C(X,Y)) (φ:SS k Y->R) (c:SC R k X) :
 z4 R k φ (sM R k f c)=z4 R k (λ J=>φ (f.comp J)) c:= by
 induction c using fIL with
 | zero=>simp
 | add _ _ ha hb=>rw[mA1,yM,yM,ha,hb]
 | single J r=>
  rw[show Finsupp.single J r=r•sG J by ext;simp[sG,Finsupp.single_apply],
   mS1,sMg,y0,y0,zk,zk]
lemma xV {k:ℕ}{X:Type*}[TS X] (c:SC R k X) :
 z4 R k (0:SS k X->R) c=0:= by simp[z4]
lemma yP {k:ℕ}{X:Type*}[TS X] (φ:SS k X->R) (a b:SC R k X) :
 z4 R k φ (a-b)=z4 R k φ a-z4 R k φ b:= by
 rw[sEN,yM,show -b=(-1:R)•b by simp,y0];ring
lemma yo {k:ℕ}{X Y:Type*}[TS X][TS Y]
 (f:C(X,Y)) (c:SC R (k+1) X):sM R k f (sB R k X c)=sB R k Y (sM R (k+1) f c):=
 (lF (x9 R k f) c).symm
def vz (k l:ℕ):C(z7 k,z7 (k+l)):=a6 λ i=>sV ⟨i.1,by omega⟩
def vY (k l:ℕ):C(z7 l,z7 (k+l)):=a6 λ i=>sV ⟨k+i.1,by omega⟩
abbrev vy {X:Type*}[TS X] (k l:ℕ) (J:SS (k+l) X):SS k X:=J.comp (vz k l)
abbrev vA {X:Type*}[TS X] (k l:ℕ) (J:SS (k+l) X):SS l X:=J.comp (vY k l)
lemma vr {k m:ℕ} (v:Fin (k+1)->z7 m) (i:Fin (k+1)) :
 a6 v (sV i)=v i:=zN (wy (λ j=>(v j).1) i)
lemma uO {k l:ℕ} (i:Fin (k+1)) :
 (zn (⟨i.1,by omega⟩:Fin (k+l+2))).comp (vz k l) =
 ((a6 λ m:Fin (k+2)=>sV ⟨m.1,by omega⟩):C(z7 (k+1),z7 (k+l+1))).comp (zn i.castSucc):= by
 rw[zn,vz,wG,xT];congr 1;funext j;simp only[Function.comp_apply,vr];congr 1;apply Fin.ext;dsimp[Fin.succAbove]
 by_cases h1:j.1 < i.1 <;> simp[Fin.lt_def,h1]
lemma uT {k l:ℕ} (i:Fin (k+1)) :
 (zn (⟨i.1,by omega⟩:Fin (k+l+2))).comp (vY k l) =
 (a6 λ m:Fin (l+1)=>sV ⟨k+1+m.1,by omega⟩:C(z7 l,z7 (k+l+1))):= by
 rw[zn,vY,wG];congr 1;funext j;simp only[vr];congr 1;ext;dsimp[Fin.succAbove];split_ifs with h1
 · simp only[Fin.lt_def] at h1;omega
 · change k+j.1+1=k+1+j.1;omega
lemma uP {k l:ℕ} (j:Fin (l+1)) :
 (zn (⟨k+1+j.1,by omega⟩:Fin (k+l+2))).comp (vz k l) =
 (a6 λ m:Fin (k+1)=>sV ⟨m.1,by omega⟩:C(z7 k,z7 (k+l+1))):= by
 rw[zn,vz,wG];congr 1;funext m;simp only[vr];congr 1;ext;dsimp[Fin.succAbove];split_ifs with h1
 · rfl
 · simp only[Fin.lt_def] at h1;omega
lemma uY {k l:ℕ} (j:Fin (l+1)) :
 (zn (⟨k+1+j.1,by omega⟩:Fin (k+l+2))).comp (vY k l)=(vY k (l+1)).comp (zn j.succ):= by
 rw[zn,vY,wG,vY,xT];congr 1;funext m;simp only[Function.comp_apply,vr];congr 1;apply Fin.ext;dsimp[Fin.succAbove]
 by_cases h1:m.1 < j.1+1
 · have h1':k+m.1 < k+1+j.1:= by omega
   simp[Fin.lt_def,h1,h1']
 · have h1':¬ k+m.1 < k+1+j.1:= by omega
   simp[Fin.lt_def,h1,h1'];omega
lemma v9 {k l:ℕ} :
 ((a6 λ m:Fin (k+2)=>sV ⟨m.1,by omega⟩):C(z7 (k+1),z7 (k+l+1))).comp (zn (Fin.last (k+1))) =
 (a6 λ m:Fin (k+1)=>sV ⟨m.1,by omega⟩:C(z7 k,z7 (k+l+1))):= by
 rw[xT];congr 1;funext m;simp only[Function.comp_apply];congr 1;ext;dsimp[Fin.succAbove];split_ifs with h1
 · rfl
 · simp only[Fin.lt_def,Fin.val_castSucc,Fin.val_last] at h1;omega
lemma uZ {k l:ℕ} :
 (vY k (l+1)).comp (zn 0) =
 (a6 λ m:Fin (l+1)=>sV ⟨k+1+m.1,by omega⟩:C(z7 l,z7 (k+l+1))):= by
 rw[vY,xT];congr 1;funext m;simp only[Function.comp_apply];congr 1;ext;dsimp[Fin.succAbove];change (if m.castSucc < (0:Fin (l+2)) then k+m.1 else k+(m.1+1))=k+1+m.1
 rw[if_neg (by simp)];omega
def zI (R:Type*)[CR R] (k l:ℕ) {X:Type*}[TS X]
 (φ:SS k X->R):SC R (k+l) X →ₗ[R] SC R l X:=
 fLC R λ J=>φ (vy k l J)•sG (vA k l J)
lemma y9 {k l:ℕ}{X:Type*}[TS X] (φ:SS k X->R) (J:SS (k+l) X) :
 zI R k l φ (sG J)=φ (vy k l J)•sG (vA k l J):= by simp[zI,sG]
lemma xR {k l:ℕ}{X:Type*}[TS X] (φ a:SS k X->R) (c:SC R (k+l) X) :
 zI R k l (φ+a) c=zI R k l φ c+zI R k l a c:= by
 induction c using fIL with
 | zero=>simp
 | add _ _ ha hb=>rw[mA1,mA1,mA1,ha,hb,add_add_add_comm]
 | single J r=>
  rw[show Finsupp.single J r=r•sG J by ext;simp[sG,Finsupp.single_apply],
   mS1,mS1,mS1,y9,y9,y9,Pi.add_apply,sAS,sSA]
lemma x8 {k l:ℕ}{X:Type*}[TS X] (r:R) (φ:SS k X->R) (c:SC R (k+l) X) :
 zI R k l (r•φ) c=r•zI R k l φ c:= by
 induction c using fIL with
 | zero=>simp
 | add _ _ ha hb=>rw[mA1,mA1,sSA,ha,hb]
 | single J s=>
  rw[show Finsupp.single J s=s•sG J by ext;simp[sG,Finsupp.single_apply],
   mS1,mS1,y9,y9,Pi.smul_apply,sEM,sMS,smul_comm]
lemma yT {k l:ℕ}{X:Type*}[TS X] (c:SC R (k+l) X) :
 zI R k l (0:SS k X->R) c=0:= by
 induction c using fIL with
 | zero=>simp
 | add _ _ ha hb=>rw[mA1,ha,hb,aZ]
 | single J s=>
  rw[show Finsupp.single J s=s•sG J by ext;simp[sG,Finsupp.single_apply],
   mS1,y9,Pi.zero_apply,zS,sSZ]
lemma zz {k l:ℕ}{X:Type*}[TS X]{A:Set X}{φ:SS k X->R}
 (hφ:φ∈z6 R k X A) {c:SC R (k+l) X} (hc:c∈sc R (k+l) X A) :
 zI R k l φ c=0:= by
 unfold sc at hc
 induction hc using Submodule.span_induction with
 | mem x hx=>obtain ⟨J,hσ,rfl⟩:=hx;rw[y9,hφ _ λ y ⟨t,ht⟩=>hσ ⟨vz k l t,ht⟩,zS]
 | zero=>simp
 | add _ _ _ _ ha hb=>rw[mA1,ha,hb,aZ]
 | smul _ _ _ ha=>rw[mS1,ha,sSZ]
lemma wD {k l:ℕ}{X:Type*}[TS X]{A:Set X} (φ:SS k X->R)
 {c:SC R (k+l) X} (hc:c∈sc R (k+l) X A):zI R k l φ c∈sc R l X A:= by
 unfold sc at hc
 induction hc using Submodule.span_induction with
 | mem x hx=>
  obtain ⟨J,hσ,rfl⟩:=hx;rw[y9];exact sSm _ _ (sSp ⟨vA k l J,λ y ⟨t,ht⟩=>hσ ⟨vY k l t,ht⟩,rfl⟩)
 | zero=>simp
 | add _ _ _ _ ha hb=>rw[mA1];exact sA _ ha hb
 | smul _ _ _ ha=>rw[mS1];exact sSm _ _ ha
lemma wq {k l:ℕ}{X Y:Type*}[TS X][TS Y]
 (f:C(X,Y)) (φ:SS k Y->R) (c:SC R (k+l) X) :
 sM R l f (zI R k l (λ J=>φ (f.comp J)) c)=zI R k l φ (sM R (k+l) f c):= by
 induction c using fIL with
 | zero=>simp
 | add _ _ ha hb=>rw[mA1,mA1,mA1,mA1,ha,hb]
 | single J r=>
  rw[show Finsupp.single J r=r•sG J by ext;simp[sG,Finsupp.single_apply],
   mS1,mS1,mS1,mS1,y9,mS1,sMg,sMg,y9];rfl
lemma xu {X:Type*}[TS X]{k n m:ℕ} (h:n=m) (J:SS n X)
 (f:Fin (k+1)->Fin (n+1)) (g:Fin (k+1)->Fin (m+1)) (hfg:∀ i,(f i).1=(g i).1) :
 (h ▸ J:SS m X).comp (a6 λ i=>sV (g i))=J.comp (a6 λ i=>sV (f i)):= by
 subst h;congr 1;congr 1;funext i;exact cA sV (Fin.ext (hfg i).symm)
lemma tZ {X:Type*}[TS X]{n m:ℕ} (h:n=m) :
 (h ▸ (0:SC R n X):SC R m X)=0:= by subst h;rfl
lemma t8 {X:Type*}[TS X]{n m:ℕ} (h:n=m) (a b:SC R n X) :
 (h ▸ (a+b):SC R m X)=(h ▸ a)+(h ▸ b):= by subst h;rfl
lemma t7 {X:Type*}[TS X]{n m:ℕ} (h:n=m) (r:R) (J:SS n X) :
 (h ▸ (r•sG J):SC R m X)=r•sG (h ▸ J):= by subst h;rfl
lemma yi {k l:ℕ}{X:Type*}[TS X] (φ:SS k X->R) (c:SC R (k+l+1) X) :
 zI R k l φ (sB R (k+l) X c) =
  zI R (k+1) l (z5 R k X φ) ((Nat.add_right_comm k 1 l).symm ▸ c)+(-1:R) ^ k•sB R l X (zI R k (l+1) φ c):= by
 induction c using fIL with
 | zero=>simp[tZ]
 | add a b ha hb=>
  rw[mA1,mA1,t8,mA1,mA1,mA1,sSA,ha,hb];abel
 | single J r=>
  rw[show Finsupp.single J r=r•sG J by ext;simp[sG,Finsupp.single_apply],
   mS1,mS1,t7,mS1,mS1,mS1,
   show (-1:R) ^ k•(r•sB R l X (zI R k (l+1) φ (sG J)))=r•((-1:R) ^ k•sB R l X (zI R k (l+1) φ (sG J))) from smul_comm _ _ _,
   ← sSA]
  congr 1;rw[sBg,mSm,y9,y9,mS1,sBg,fSS2,
   show vy (k+1) l ((Nat.add_right_comm k 1 l).symm ▸ J)=J.comp (a6 λ m:Fin (k+2)=>sV ⟨m.1,by omega⟩) from
    xu (Nat.add_right_comm k 1 l).symm J (λ m=>⟨m.1,by omega⟩) (λ m=>⟨m.1,by omega⟩) (λ _=>rfl),
   show vA (k+1) l ((Nat.add_right_comm k 1 l).symm ▸ J)=J.comp (a6 λ m:Fin (l+1)=>sV ⟨k+1+m.1,by omega⟩) from
    xu (Nat.add_right_comm k 1 l).symm J (λ m=>⟨k+1+m.1,by omega⟩) (λ m=>⟨k+1+m.1,by omega⟩) (λ _=>rfl)]
  let fσ:=J.comp (a6 λ m:Fin (k+2)=>sV ⟨m.1,by omega⟩)
  let bσ:=J.comp (a6 λ m:Fin (l+1)=>sV ⟨k+1+m.1,by omega⟩)
  let f0:=J.comp (a6 λ m:Fin (k+1)=>sV ⟨m.1,by omega⟩)
  rw[show ∑ i:Fin (k+l+2),zI R k l φ ((-1:R) ^ i.1•sG (z8 i J)) =
   ∑ i:Fin (k+1),zI R k l φ ((-1:R) ^ i.1•sG (z8 ⟨i.1,by omega⟩ J)) +
   ∑ j:Fin (l+1),zI R k l φ ((-1:R) ^ (k+1+j.1)•sG (z8 ⟨k+1+j.1,by omega⟩ J)) from by
   rw[show (Finset.univ:Finset (Fin (k+l+2))) =
    Finset.univ.filter (λ i:Fin (k+l+2)=>i.1 < k+1) ∪
    Finset.univ.filter (λ i:Fin (k+l+2)=>¬ i.1 < k+1) by
     ext i;simp only[Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and]
     exact ⟨λ _=>Classical.em _,λ _=>trivial⟩,
    Finset.sum_union (Finset.disjoint_filter.mpr λ _ _ h1 h2=>h2 h1)]
   congr 1
   · exact Finset.sum_bij (λ i hi=>⟨i.1,(Finset.mem_filter.mp hi).2⟩)
      (λ _ _=>fU _) (λ _ _ _ _ h=>Fin.ext (by simpa using cG Fin.val h))
      (λ i _=>⟨⟨i.1,by omega⟩,Finset.mem_filter.mpr ⟨fU _,i.isLt⟩,rfl⟩) (λ _ _=>rfl)
   · exact Finset.sum_bij (λ i hi=>⟨i.1-(k+1),by have:=(Finset.mem_filter.mp hi).2;omega⟩)
      (λ _ _=>fU _) (λ a ha b hb h=>Fin.ext (by
       have:=(Finset.mem_filter.mp ha).2;have:=(Finset.mem_filter.mp hb).2
       have:=cG Fin.val h;dsimp at this;omega))
      (λ j _=>⟨⟨k+1+j.1,by have:=j.isLt;omega⟩,
       Finset.mem_filter.mpr ⟨fU _,by change ¬ k+1+j.1 < k+1;omega⟩,
       Fin.ext (by change k+1+j.1-(k+1)=j.1;omega)⟩)
      (λ i hi=> by
       have hi2:=(Finset.mem_filter.mp hi).2
       have heq:k+1+(i.1-(k+1))=i.1:= by omega
       exact cG (λ m:Fin (k+l+2)=>zI R k l φ ((-1:R) ^ m.1•sG (z8 m J))) (Fin.ext heq.symm))]
  rw[show z5 R k X φ fσ =
   ∑ i:Fin (k+1),(-1:R) ^ i.1*φ (z8 i.castSucc fσ) +
   (-1:R) ^ (k+1)*φ f0 from by
   change ∑ i:Fin (k+2),(-1:R) ^ i.1*φ (z8 i fσ)=_
   rw[Fin.sum_univ_castSucc,Fin.val_last,show z8 (Fin.last (k+1)) fσ=f0 from by
    dsimp[z8,fσ,f0];rw[v9]];rfl]
  have hbk0:z8 0 (vA k (l+1) J)=bσ:= by dsimp[z8,vA,bσ];rw[uZ]
  rw[fSS (n:=l+1),sAS,fSm2,sSA,fSS2,
   show vy k (l+1) J=f0 from rfl,hbk0,Fin.val_zero,pow_zero,oS]
  rw[show (∑ i:Fin (k+1),((-1:R) ^ i.1*φ (z8 i.castSucc fσ))•sG bσ+((-1:R) ^ (k+1)*φ f0)•sG bσ) +
   ((-1:R) ^ k•(φ f0•sG bσ)+∑ x:Fin (l+1),(-1:R) ^ k•(φ f0•((-1:R) ^ x.succ.1•sG (z8 x.succ (vA k (l+1) J))))) =
   ∑ i:Fin (k+1),((-1:R) ^ i.1*φ (z8 i.castSucc fσ))•sG bσ +
    ∑ x:Fin (l+1),(-1:R) ^ k•(φ f0•((-1:R) ^ x.succ.1•sG (z8 x.succ (vA k (l+1) J)))) from by
   have hz:((-1:R) ^ (k+1)*φ f0)•(sG bσ:SC R l X)+(-1:R) ^ k•(φ f0•(sG bσ:SC R l X))=0:= by ext d;simp only[Finsupp.add_apply,Finsupp.smul_apply,Finsupp.zero_apply,smul_eq_mul,pow_succ];ring
   rw[sAA,<- sAA (((-1:R) ^ (k+1)*φ f0)•(sG bσ:SC R l X)),hz,zA]]
  congr 1
  · exact fC rfl λ i _=> by
     rw[mS1,y9,
      show vy k l (z8 ⟨i.1,by omega⟩ J)=z8 i.castSucc fσ from by dsimp[vy,z8,fσ];rw[uO i],
      show vA k l (z8 ⟨i.1,by omega⟩ J)=bσ from by dsimp[vA,z8,bσ];rw[uT i],
      sSL]
  · exact fC rfl λ j _=> by
     rw[mS1,y9,
      show vy k l (z8 ⟨k+1+j.1,by omega⟩ J)=f0 from by dsimp[vy,z8,f0];rw[uP j],
      show vA k l (z8 ⟨k+1+j.1,by omega⟩ J)=z8 j.succ (vA k (l+1) J) from by dsimp[vA,z8];rw[uY j],
      sSL,sSL,sSL]
     congr 1;rw[Fin.val_succ,sPA,sOS,sOS];ring
lemma ww {k:ℕ}{X:Type*}[TS X] (φ:SS k X->R) (c:SC R (k+0) X) :
 yf R X (zI R k 0 φ c)=z4 R k φ c:= by
 induction c using fIL with
 | zero=>simp
 | add _ _ ha hb=>rw[mA1,mA1,yM,ha,hb]
 | single J r=>
  rw[show Finsupp.single J r=r•sG J by ext;simp[sG,Finsupp.single_apply],
   mS1,mS1,y9,mS1,sAug_sGen,sEM,sEM,sMO,y0,zk]
  exact cA (r*·) (cA φ (cE λ t=>cA J (zN (by rw[show vz k 0=zR _ from by rw[vz];exact wz];rfl))))
lemma w3 {k l:ℕ}{X:Type*}[TS X]{A:Set X}
 (c:SS k X->R) (hψ:c∈z6 R k X A)
 (z:SC R (k+1+l) X) (hz:sB R (k+l) X (Nat.add_right_comm k 1 l ▸ z)∈sc R (k+l) X A) :
 zI R (k+1) l (z5 R k X c) z∈wT R l X:= by
 have heq:k+1+l=k+l+1:=Nat.add_right_comm k 1 l
 have ks:∀ {a b:ℕ} (h:a=b) (x:SC R a X),(h.symm ▸ (h ▸ x):SC R a X)=x:=λ h _=> by subst h;rfl
 have h:=yi (R:=R) (k:=k) (l:=l) c (heq ▸ z);rw[ks heq z,zz (R:=R) hψ hz] at h;refine ⟨-((-1:R) ^ k•zI R k (l+1) c (heq ▸ z)),?_⟩
 rw[map_neg,mS1];exact (eq_neg_of_add_eq_zero_left h.symm).symm
end S11
def tV (R:Type*)[CR R] (l:ℕ) (X:Type*)[TS X] :
 ↥(y2 R l X) →ₗ[R] SH R l X:=
 { toFun:=sQm
   map_add':=λ a b=>show (sQm (a+b):SH R l X)=sQm a+sQm b from rfl
   map_smul':=λ r a=>show (sQm (r•a):SH R l X)=r•sQm a from rfl }
def yc (R:Type*)[CR R] (k l:ℕ) (X:Type*)[TS X]
 (A:Set X):RC R k X A →ₗ[R] RH R (k+l) X A →ₗ[R] SH R l X:=
 let mkS:=tV R l X
 Submodule.liftQ _
  { toFun:=λ φ=>Submodule.liftQ _
     { toFun:=λ z=>mkS ⟨zI R k l φ.1 z.1,by
        cases l with
        | zero=>trivial
        | succ l=>
         change sB R l X (zI R k (l+1) φ.1 z.1)=0;have h:=yi (k:=k) (l:=l) φ.1 z.1;rw[show z5 R k X φ.1=0 from φ.property.2,yT,zA] at h;have hz0:zI R k l φ.1 (sB R (k+l) X z.1)=0:=zz φ.property.1 z.2;rw[hz0] at h;have h1:=cA ((-1:R) ^ k•·) h.symm
         rw[sSL,<- sPA,show k+k=2*k by ring,pow_mul,neg_one_sq,sPO,oS,sSZ] at h1
         exact h1⟩
       map_add':=λ a b=> by rw[<- mA1 mkS];exact cA mkS (zN (mA1 _ a.1 b.1))
       map_smul':=λ r a=> by
        simp only[RingHom.id_apply];rw[<- mS1 mkS];exact cA mkS (zN (mS1 _ r a.1)) }
     (λ z hz=> by
      obtain ⟨w,a,ha,hwa⟩:=mem_rIm_iff.mp hz;change sQm _=0
      exact (sQz _).mpr (by
       have h2:=yi (R:=R) (k:=k) (l:=l) φ.1 w;change zI R k l φ.1 (sB R (k+l) X w)=_ at h2;rw[show z5 R k X φ.1=0 from φ.property.2,yT,zA] at h2
       exact ⟨(-1:R) ^ k•zI R k (l+1) φ.1 w,by
        have hwa':sB R (k+l) X w+a=z.1:=hwa.symm;change sB R l X ((-1:R) ^ k•zI R k (l+1) φ.1 w)=zI R k l φ.1 z.1
        rw[mS1,<- h2,← hwa',mA1,zz (R:=R) φ.property.1 ha,aZ]⟩))
    map_add':=λ φ₁ φ₂=>lE λ α=>inductionOn' α λ z=> by
     change mkS _=mkS _+mkS _;rw[<- mA1 mkS];exact cA mkS (zN (xR (R:=R) φ₁.1 φ₂.1 z.1))
    map_smul':=λ r φ=>lE λ α=>inductionOn' α λ z=> by
     change mkS _=r•mkS _;rw[<- mS1 mkS];exact cA mkS (zN (x8 (R:=R) r φ.1 z.1)) }
  (λ φ hφ=>lE λ α=>inductionOn' α λ z=> by
   change mkS _=0;change sQm _=0;rw[sQz]
   cases k with
   | zero=>
    change zI R 0 l φ.1 z.1∈wT R l X;rw[show φ.1=0 from hφ,yT (R:=R)];exact sZ _
   | succ k=>
    obtain ⟨c,hψ,heq⟩:=hφ;change zI R (k+1) l φ.1 z.1∈wT R l X;rw[show φ.1=z5 R k X c from heq.symm]
    exact w3 (R:=R) c hψ z.1 (by
     have hbd:∀ {a b:ℕ} (e:a=b+1) (x:SC R a X),
      x∈y6 R a X A->sB R b X (e ▸ x)∈sc R b X A:=λ e _ hx=> by subst e;exact hx
     exact hbd (Nat.add_right_comm k 1 l) z.1 z.2))
section S11B
variable {R:Type*}[CR R]
lemma vD {k l:ℕ}{X:Type*}[TS X]{A:Set X}
 (f₀:yB R k X A) (z:y6 R (k+l) X A):zI R k l f₀.1 z.1∈y2 R l X:= by
 cases l with
 | zero=>trivial
 | succ l=>
  change sB R l X (zI R k (l+1) f₀.1 z.1)=0;have h:=yi (R:=R) (k:=k) (l:=l) f₀.1 z.1;rw[show z5 R k X f₀.1=0 from f₀.property.2,yT,zA] at h;have hz0:zI R k l f₀.1 (sB R (k+l) X z.1)=0:=zz (R:=R) f₀.property.1 z.2;rw[hz0] at h;have h1:=cA ((-1:R) ^ k•·) h.symm
  rw[sSL,<- sPA,show k+k=2*k by ring,pow_mul,neg_one_sq,sPO,oS,sSZ] at h1
  exact h1
lemma yy {k l:ℕ}{X:Type*}[TS X]{A:Set X}
 (f₀:yB R k X A) (z:y6 R (k+l) X A) :
 yc R k l X A (zD f₀) (zD z)=(zD ⟨zI R k l f₀.1 z.1,vD f₀ z⟩:SH R l X):= by
 unfold yc;rfl
lemma wF {k l:ℕ}{X Y:Type*}[TS X][TS Y]
 {A:Set X}{B:Set Y} (f:C(X,Y)) (hf:∀ x∈A,f x∈B) (φ:RC R k Y B) (α:RH R (k+l) X A) :
 zv R l f (yc R k l X A (c8 R k f hf φ) α)=yc R k l Y B φ (zu R (k+l) f hf α):=
 inductionOn' φ λ f₀=>inductionOn' α λ z=> by
  change zv R l f (yc R k l X A (zD ⟨λ J=>f₀.1 (f.comp J),_⟩) (zD z)) =
   yc R k l Y B (zD f₀) (zD ⟨sM R (k+l) f z.1,_⟩)
  rw[yy,yy];exact cA zD (zN (wq f f₀.1 z.1))
lemma yk {k l:ℕ}{X:Type*}[TS X]{A B:Set X} (hBA:B⊆A)
 (φ:RC R k X A) (α:RH R (k+l) X B) :
 yc R k l X B (yp R k X hBA φ) α=yc R k l X A φ (zu R (k+l) (zR X) (λ _ h=>hBA h) α):=
 inductionOn' φ λ f₀=>inductionOn' α λ z=> by
  change yc R k l X B (zD ⟨f₀.1,_⟩) (zD z) =
   yc R k l X A (zD f₀) (zD ⟨sM R (k+l) (zR X) z.1,_⟩)
  rw[yy,yy]
  exact cA zD (zN (by
   change zI R k l f₀.1 z.1=zI R k l f₀.1 (sM R (k+l) (zR X) z.1);simp only[sMi,LinearMap.id_apply]))
lemma wx {k:ℕ}{X:Type*}[TS X] (A:Set X) (φ:RC R k X A) (α:RH R (k+0) X A) :
 zO R X (yc R k 0 X A φ α)=y3 R k X A φ α:=
 inductionOn' φ λ f₀=>inductionOn' α λ z=> by
  change zO R X (yc R k 0 X A (zD f₀) (zD z))=z4 R k f₀.1 z.1;rw[yy];exact ww f₀.1 z.1
lemma xo {n:ℕ}{X:Type*}[TS X]{A B:Set X} (hBA:B⊆A) :
 xF R n X A<=xF R n X B:= by
 cases n with
 | zero=>exact le_rfl
 | succ n=>rintro _ ⟨a,hψ,rfl⟩;exact ⟨a,λ J hσ=>hψ J (hσ.trans hBA),rfl⟩
lemma xf {n:ℕ}{X:Type*}[TS X]{A B:Set X} (hBA:B⊆A) :
 yB R n X A<=yB R n X B:=λ _ ⟨h1,h2⟩=>⟨λ J hσ=>h1 J (hσ.trans hBA),h2⟩
structure HcR (R:Type*)[CR R] (n:ℕ) {M:Type*}[TS M] (U:Set M) where
 K:Set M
 hK:IC K
 hKU:K⊆U
 φ:SS n M->R
 hφ:φ∈yB R n M Kᶜ
def wg (R:Type*)[CR R] (n:ℕ) {M:Type*}[TS M] (U:Set M):Setoid (HcR R n U) where
 r a b:=∃ N:Set M,IC N/\N⊆U/\a.K⊆N/\b.K⊆N/\a.φ - b.φ∈xF R n M Nᶜ
 iseqv:=
  { refl:=λ a=>⟨a.K,a.hK,a.hKU,sRf,sRf,by rw[sSf];exact sZ _⟩
    symm:=λ ⟨N,hN,hNU,h1,h2,hm⟩=>⟨N,hN,hNU,h2,h1,by simpa [neg_sub] using sN _ hm⟩
    trans:=λ ⟨N₁,h1,hu1,ha,hb1,m1⟩ ⟨N2,h2,hu2,hb2,hc,m2⟩=>
     ⟨N₁∪N2,h1.union h2,uS hu1 hu2,ha.trans uL,hc.trans uR,by
      simpa using sA _ (xo (cCm uL) m1)
       (xo (cCm uR) m2)⟩ }
abbrev y8 (R:Type*)[CR R] (n:ℕ) {M:Type*}[TS M] (U:Set M):Type _:=
 Quotient (wg R n U)
lemma vU {n:ℕ}{M:Type*}[TS M]{U:Set M} (a b:HcR R n U) :
 a.φ+b.φ∈yB R n M (a.K∪b.K)ᶜ:=
 ⟨λ J hσ=> by
  change a.φ J+b.φ J=0
  rw[a.hφ.1 J (hσ.trans (cCm uL)),
   b.hφ.1 J (hσ.trans (cCm uR)),aZ],
  by change z5 R n M (a.φ+b.φ)=0;rw[mA1,a.hφ.2,b.hφ.2,aZ]⟩
def tp {n:ℕ}{M:Type*}[TS M]{U:Set M}:y8 R n U:=
 Quotient.mk (wg R n U) ⟨∅,isCompact_empty,empty_subset _,0,sZ _⟩
def t9 {n:ℕ}{M:Type*}[TS M]{U:Set M}:y8 R n U->y8 R n U->y8 R n U:=
 Quotient.lift₂ (λ (a b:HcR R n U)=>Quotient.mk (wg R n U) ⟨a.K∪b.K,a.hK.union b.hK,uS a.hKU b.hKU,a.φ+b.φ,vU a b⟩)
  (λ _ _ _ _ ⟨N₁,h1,u1,a1,a2,m1⟩ ⟨N2,h2,u2,b1,b2,m2⟩=>
   qSd ⟨N₁∪N2,h1.union h2,uS u1 u2,uSU a1 b1,uSU a2 b2,by
    dsimp only;simpa [add_sub_add_comm] using sA _ (xo (cCm uL) m1)
     (xo (cCm uR) m2)⟩)
def tX {n:ℕ}{M:Type*}[TS M]{U:Set M} (r:R):y8 R n U->y8 R n U:=
 Quotient.lift (λ (a:HcR R n U)=>Quotient.mk (wg R n U) ⟨a.K,a.hK,a.hKU,r•a.φ,sSm _ r a.hφ⟩)
  (λ _ _ ⟨N,hN,hU,h1,h2,hm⟩=>qSd ⟨N,hN,hU,h1,h2,by
   dsimp only;simpa [smul_sub] using sSm _ r hm⟩)
instance hc'Zero {n:ℕ}{M:Type*}[TS M]{U:Set M}:Zero (y8 R n U):=⟨tp⟩
instance hc'Add {n:ℕ}{M:Type*}[TS M]{U:Set M}:Add (y8 R n U):=⟨t9⟩
instance hc'Neg {n:ℕ}{M:Type*}[TS M]{U:Set M}:Neg (y8 R n U):=⟨Quotient.lift
 (λ (a:HcR R n U)=>Quotient.mk (wg R n U) ⟨a.K,a.hK,a.hKU,-a.φ,sN _ a.hφ⟩)
 (λ _ _ ⟨N,hN,hU,h1,h2,hm⟩=>qSd ⟨N,hN,hU,h1,h2,by
  dsimp only;simpa [sEN,add_comm] using sN _ hm⟩)⟩
instance hc'SMul {n:ℕ}{M:Type*}[TS M]{U:Set M}:SMul R (y8 R n U):=⟨tX⟩
instance hc'ACG {n:ℕ}{M:Type*}[TS M]{U:Set M}:AG (y8 R n U) where
 add_assoc a b c:=inductionOn₃' a b c λ x y z=>
  qSd ⟨x.K∪y.K∪z.K,(x.hK.union y.hK).union z.hK,uS (uS x.hKU y.hKU) z.hKU,
   sRf,by dsimp only;rw[union_assoc],by dsimp only;rw[sAA,sSf];exact sZ _⟩
 zero_add a:=inductionOn' a λ x=>
  qSd ⟨x.K,x.hK,x.hKU,by simp,sRf,by dsimp only;rw[zA,sSf];exact sZ _⟩
 add_zero a:=inductionOn' a λ x=>
  qSd ⟨x.K,x.hK,x.hKU,by simp,sRf,by dsimp only;rw[aZ,sSf];exact sZ _⟩
 neg_add_cancel a:=inductionOn' a λ x=>
  qSd ⟨x.K,x.hK,x.hKU,by simp,empty_subset _,by dsimp only;simp⟩
 add_comm a b:=inductionOn₂' a b λ x y=>
  qSd ⟨x.K∪y.K,x.hK.union y.hK,uS x.hKU y.hKU,sRf,by dsimp only;rw[union_comm],
   by dsimp only;rw[add_comm,sSf];exact sZ _⟩
 nsmul:=nsmulRec
 zsmul:=zsmulRec
 nsmul_zero _:=rfl
 nsmul_succ _ _:=rfl
 zsmul_zero' _:=rfl
 zsmul_succ' _ _:=rfl
 zsmul_neg' _ _:=rfl
instance hc'Mod {n:ℕ}{M:Type*}[TS M]{U:Set M}:Module R (y8 R n U) where
 one_smul a:=inductionOn' a λ x=>
  qSd ⟨x.K,x.hK,x.hKU,sRf,sRf,by dsimp only;rw[oS,sSf];exact sZ _⟩
 mul_smul r s a:=inductionOn' a λ x=>
  qSd ⟨x.K,x.hK,x.hKU,sRf,sRf,by dsimp only;rw[sMS,sSf];exact sZ _⟩
 smul_zero _:=qSd ⟨∅,isCompact_empty,empty_subset _,sRf,sRf,by dsimp only;simp⟩
 smul_add r a b:=inductionOn₂' a b λ x y=>
  qSd ⟨x.K∪y.K,x.hK.union y.hK,uS x.hKU y.hKU,sRf,sRf,
   by dsimp only;rw[sSA,sSf];exact sZ _⟩
 add_smul r s a:=inductionOn' a λ x=>
  qSd ⟨x.K,x.hK,x.hKU,sRf,by simp,by dsimp only;rw[sAS,sSf];exact sZ _⟩
 zero_smul a:=inductionOn' a λ x=>
  qSd ⟨x.K,x.hK,x.hKU,sRf,empty_subset _,by dsimp only;simp⟩
def yL {n:ℕ}{M:Type*}[TS M]{U:Set M}
 (K:Set M) (hK:IC K) (hKU:K⊆U) (φ:RC R n M Kᶜ):y8 R n U:=
 Quotient.lift (λ f:yB R n M Kᶜ=>Quotient.mk (wg R n U) ⟨K,hK,hKU,f.1,f.2⟩)
  (λ _ _ h=>qSd ⟨K,hK,hKU,sRf,sRf,
   (Submodule.quotientRel_def (Submodule.comap (yB R n M Kᶜ).subtype (xF R n M Kᶜ))).mp h⟩) φ
lemma v8 {n:ℕ}{M:Type*}[TS M]{U:Set M}
 (K:Set M) (hK:IC K) (hKU:K⊆U):yL (R:=R) (n:=n) K hK hKU 0=0:=
 qSd ⟨K,hK,hKU,sRf,empty_subset _,by dsimp only;simp⟩
lemma vp {n:ℕ}{M:Type*}[TS M]{U:Set M}
 {K L:Set M} (hK:IC K) (hL:IC L) (hLU:L⊆U) (hKL:K⊆L) (φ:RC R n M Kᶜ) :
 yL L hL hLU (yp R n M (cCm hKL) φ)=yL K hK (hKL.trans hLU) φ:=
 inductionOn' φ λ f=>qSd ⟨L,hL,hLU,sRf,hKL,by
  change f.1-f.1∈xF R n M Lᶜ;rw[sSf];exact sZ _⟩
def zi {n:ℕ}{M:Type*}[TS M]{U V:Set M} (hUV:U⊆V) :
 y8 R n U →ₗ[R] y8 R n V where
 toFun:=Quotient.lift (λ a:HcR R n U=>Quotient.mk (wg R n V) ⟨a.K,a.hK,a.hKU.trans hUV,a.φ,a.hφ⟩)
  (λ _ _ ⟨N,hN,hNU,h1,h2,hm⟩=>qSd ⟨N,hN,hNU.trans hUV,h1,h2,hm⟩)
 map_add' x y:=inductionOn₂' x y λ (a b:HcR R n U)=>
  qSd ⟨a.K∪b.K,a.hK.union b.hK,uS (a.hKU.trans hUV) (b.hKU.trans hUV),sRf,sRf,by dsimp only;rw[sSf];exact sZ _⟩
 map_smul' _ x:=inductionOn' x λ _=>rfl
lemma xU {n:ℕ}{M:Type*}[TS M]{U V:Set M} (hUV:U⊆V)
 (K:Set M) (hK:IC K) (hKU:K⊆U) (φ:RC R n M Kᶜ) :
 zi hUV (yL K hK hKU φ)=yL K hK (hKU.trans hUV) φ:=inductionOn' φ λ _=>rfl
lemma yu {n:ℕ}{M:Type*}[TS M]{U V W:Set M}
 (h1:U⊆V) (h2:V⊆W) (x:y8 R n U) :
 zi h2 (zi h1 x)=zi (h1.trans h2) x:=inductionOn' x λ _=>rfl
def vq (k:ℕ) {M:Type*}[TS M]
 (U K:Set M) (hU:Ip U) (hKc:Ip Kᶜ) (hKU:K⊆U) :
 RC R k M Kᶜ ≃ₗ[R] RC R k ↥U (Subtype.val ⁻¹' Kᶜ):= by
 let e:C(↥U,M):=iM;let cU:=zJ U Kᶜ
 have tt:∀ b:Bool,Ip (cU b):=λ b=> by cases b <;> [exact hKc;exact hU]
 have hcov:∀ x:M,∃ b:Bool,x∈cU b:=λ x=>if hx:x∈K then ⟨true,hKU hx⟩ else ⟨false,hx⟩;let g (n:ℕ):=zM R cU tt hcov n;let D (n:ℕ):=sD R cU tt hcov n
 let extF (n:ℕ) (φ:SS n ↥U->R) (J:SS n M):R:=
  if h:∀ t,J t∈U then φ ⟨λ t=>⟨J t,h t⟩,J.continuous.subtype_mk _⟩ else 0
 have jH (n:ℕ) (φ:SS n ↥U->R) (J:SS n ↥U):extF n φ (e.comp J)=φ J:= by dsimp[extF,e];rw[dif_pos (λ t=>(J t).2)];rfl
 have gP (n:ℕ) {φ:SS n ↥U->R} (hφ:φ∈z6 R n ↥U (Subtype.val ⁻¹' Kᶜ))
  {c:SC R n M} (hc:c∈sc R n M Kᶜ):z4 R n (extF n φ) c=0:= by
  unfold sc at hc
  induction hc using Submodule.span_induction with
  | mem x hx=>
   obtain ⟨J,hσ,rfl⟩:=hx;rw[zk];dsimp[extF]
   split_ifs with hUσ;exact hφ _ λ _ ⟨t,ht⟩=>ht ▸ hσ ⟨t,rfl⟩;rfl
  | zero=>simp
  | add _ _ _ _ ha hb=>rw[yM,ha,hb,aZ]
  | smul _ _ _ ha=>rw[y0,ha,mZ0]
 have jw (n:ℕ) {φ:SS n ↥U->R} (hφ:φ∈z6 R n ↥U (Subtype.val ⁻¹' Kᶜ))
  {c:SC R (n+1) M} (hc:c∈yn R cU (n+1)) :
  z4 R n (extF n φ) (sB R n M c)=z4 R (n+1) (extF (n+1) (z5 R n ↥U φ)) c:= by
  unfold yn at hc
  refine Submodule.iSup_induction (λ b=>sc R (n+1) M (cU b)) (motive:=λ c=>
   z4 R n (extF n φ) (sB R n M c)=z4 R (n+1) (extF (n+1) (z5 R n ↥U φ)) c)
   hc (λ b x hx=>?_) (by simp) (λ _ _ ha hb=> by rw[mA1,yM,yM,ha,hb])
  unfold sc at hx
  induction hx using Submodule.span_induction with
  | mem y hy=>
   obtain ⟨J,hb,rfl⟩:=hy;cases b
   · rw[gP n hφ (ys (sSp ⟨J,hb,rfl⟩)),zk]
     dsimp[extF];split_ifs with hUσ
     · exact (zE hφ _ λ _ ⟨t,ht⟩=>ht ▸ hb ⟨t,rfl⟩).symm
     · rfl
   · let σU:SS (n+1) ↥U:=⟨λ t=>⟨J t,hb ⟨t,rfl⟩⟩,J.continuous.subtype_mk _⟩
     have hbd:sB R n M (sG J)=sM R n e (sB R n ↥U (sG σU)):= by
      rw[sBg,sBg,mSm];exact fC rfl λ i _=> by rw[mS1,sMg];rfl
     rw[hbd,vV,zk,show J=e.comp σU from rfl,jH (n+1) _ σU,
      show (λ d=>extF n φ (e.comp d))=φ from funext (jH n φ),y7,zk]
  | zero=>simp
  | add _ _ _ _ ha hb=>rw[mA1,yM,yM,ha,hb]
  | smul _ _ _ ha=>rw[mS1,y0,y0,ha]
 have qC:∀ (n:ℕ) (f:SS n M->R) (J:SS (n+1) M),
  z5 R n M (λ d=>z4 R n f (g n (sG d))) J=z4 R n f (g n (sB R n M (sG J))):=λ n f J=> by
  rw[<- zk (z5 R n M _) J,← y7,sBg,zl,mSm,zl]
  exact fC rfl λ i _=> by rw[y0,mS1,y0,zk]
 let invF:RC R k ↥U (Subtype.val ⁻¹' Kᶜ) →ₗ[R] RC R k M Kᶜ:=
  Submodule.mapQ _ _
   { toFun:=λ φ=>⟨λ J=>z4 R k (extF k φ.1) (g k (sG J)),
      ⟨λ J hσ=>gP k φ.property.1 (zp cU tt hcov (sSp ⟨J,hσ,rfl⟩)),
       funext λ J=> by
        rw[qC,Pi.zero_apply,<- yt,jw k φ.property.1 (yF cU tt hcov (k+1) (sG J)),
         show z5 R k ↥U φ.1=0 from φ.property.2,
         show extF (k+1) 0=0 by ext d;dsimp[extF];split_ifs <;> rfl,xV]⟩⟩
     map_add':=λ φ a=>zN (funext λ J=> by
      change z4 R k (extF k (φ.1+a.1)) _=_+_
      have:extF k (φ.1+a.1)=extF k φ.1+extF k a.1:= by ext d;dsimp[extF];split_ifs <;> simp
      rw[this,zc])
     map_smul':=λ r φ=>zN (funext λ J=> by
      change z4 R k (extF k (r•φ.1)) _=r*_
      have:extF k (r•φ.1)=r•extF k φ.1:= by ext d;dsimp[extF];split_ifs <;> simp
      rw[this,zZ]) }
   (λ φ hφ=> by
    cases k with
    | zero=>
     show (λ J=>z4 R 0 (extF 0 φ.1) (g 0 (sG J)))=0
     funext J;rw[show φ.1=0 from hφ,show extF 0 0=0 by ext d;dsimp[extF];split_ifs <;> rfl,xV];rfl
    | succ k=>
     obtain ⟨a,hψ,heq⟩:=hφ
     have hmemψ:∀ J:SS k M,range J⊆Kᶜ->z4 R k (extF k a) (g k (sG J))=0:=
      λ J hσ=>gP k hψ (zp cU tt hcov (sSp ⟨J,hσ,rfl⟩))
     have kJψ:z5 R k M (λ J=>z4 R k (extF k a) (g k (sG J))) =
      λ J=>z4 R (k+1) (extF (k+1) φ.1) (g (k+1) (sG J)):=funext λ J=> by
      rw[qC k (extF k a) J,<- yt cU tt hcov k (sG J)];rw[jw k hψ (yF cU tt hcov (k+1) (sG J))];rw[show z5 R k ↥U a=φ.1 from heq]
     exact ⟨λ J=>z4 R k (extF k a) (g k (sG J)),hmemψ,kJψ⟩)
 refine lO (c8 R k e (λ _ h=>h)) invF ?_ ?_
 · exact lE λ α=>inductionOn' α λ φ=>cA zD (zN (funext λ J=> by
    change z4 R k (extF k φ.1) (g k (sG (e.comp J)))=φ.1 J
    rw[xs cU tt hcov (mIS true (sSp ⟨e.comp J,λ _ ⟨t,ht⟩=>ht ▸ (J t).2,rfl⟩)),
     zk,jH]))
 · exact lE λ α=>inductionOn' α λ φ=> by
    change zD _=zD φ;rw[<- sub_eq_zero,← sQsb,sQz]
    have hsm:∀ (n:ℕ) (a:SS n M->R) (_:∀ J:SS n M,range J⊆Kᶜ->a J=0) {c:SC R n M},c∈yn R cU n ->
     z4 R n (extF n (λ J=>a (e.comp J))) c=z4 R n a c:=λ n a hψ {c} hc=> by
     unfold yn at hc
     refine Submodule.iSup_induction (λ b=>sc R n M (cU b)) (motive:=λ c=>
      z4 R n (extF n (λ J=>a (e.comp J))) c=z4 R n a c)
      hc (λ b x hx=>?_) (by simp) (λ _ _ ha hb=> by rw[yM,yM,ha,hb])
     unfold sc at hx
     induction hx using Submodule.span_induction with
     | mem y hy=>
      obtain ⟨J,hb,rfl⟩:=hy;rw[zk,zk];cases b
      · have hb':range J⊆Kᶜ:=hb
        dsimp[extF];split_ifs with hUσ
        · exact (cA a (cE λ _=>rfl)).symm
        · exact (hψ J hb').symm
      · have hb':∀ t,J t∈U:=λ t=>hb ⟨t,rfl⟩
        dsimp[extF];rw[dif_pos hb'];rfl
     | zero=>simp
     | add _ _ _ _ ha hb=>rw[yM,yM,ha,hb]
     | smul _ _ _ ha=>rw[y0,y0,ha]
    cases k with
    | zero=>
     change (λ J=>z4 R 0 (extF 0 (λ d=>φ.1 (e.comp d))) (g 0 (sG J))) - φ.1=0;ext J;rw[Pi.sub_apply,hsm 0 φ.1 φ.property.1 (yF cU tt hcov 0 (sG J))];change z4 R 0 φ.1 (sG J) - φ.1 J=0;rw[zk,sSf]
    | succ k=>
     refine ⟨λ J=>-z4 R (k+1) φ.1 (D k (sG J)),
      λ J hσ=>neg_eq_zero.mpr (yh φ.property.1 (zy cU tt hcov (sSp ⟨J,hσ,rfl⟩))),
      funext λ J=> by
       rw[<- zk (z5 R k M _) J,← y7]
       change z4 R k (λ d=>-z4 R (k+1) φ.1 (D k (sG d))) (sB R k M (sG J)) =
        z4 R (k+1) (extF (k+1) (λ d=>φ.1 (e.comp d))) (g (k+1) (sG J)) - φ.1 J
       rw[hsm (k+1) φ.1 φ.property.1 (yF cU tt hcov (k+1) (sG J))]
       have hD:z4 R k (λ d=>-z4 R (k+1) φ.1 (D k (sG d))) (sB R k M (sG J)) =
        -z4 R (k+1) φ.1 (D k (sB R k M (sG J))):= by
        rw[sBg,zl,mSm,zl,<- Finset.sum_neg_distrib]
        exact fC rfl λ i _=> by rw[y0,zk,mS1,y0];ring
       have hρ:g (k+1) (sG J)=sG J-sB R (k+1) M (D (k+1) (sG J))-D k (sB R k M (sG J)):=rfl;rw[hρ,yP,yP,zk,y7 φ.1,show z5 R (k+1) M φ.1=0 from φ.property.2,xV,sZ0,hD]
       ring⟩
end S11B
section S11M
variable {M:Type*}[TS M][T2Space M][CS E4 M]
def ym (R:Type*)[CR R] (ori:ROr R M) {K:Set M} (hK:IC K) :
 RH R 4 M Kᶜ:=cc (uQ R ori hK)
lemma xw {R:Type*}[CR R] (ori:ROr R M) {K:Set M} (hK:IC K) (x:M) (hx:x∈K) :
 yj R hx (ym R ori hK)=ori.loc x:=(zP (uQ R ori hK)).1 x hx
lemma xx {R:Type*}[CR R] (ori:ROr R M) {K L:Set M} (hK:IC K) (hL:IC L) (hKL:K⊆L) :
 xa R hKL (ym R ori hL)=ym R ori hK:=
 (zP (uQ R ori hK)).2 _ λ x hx=> by rw[yb];exact xw ori hL x (hKL hx)
def zo (R:Type*)[CR R] (ori:ROr R M) {U K:Set M}
 (hU:Ip U) (hK:IC K) (hKU:K⊆U):RH R 4 ↥U (Subtype.val ⁻¹' Kᶜ):=
 (yW R 4 U K hU hK.isClosed.isOpen_compl hKU).symm (ym R ori hK)
lemma wi {R:Type*}[CR R] (ori:ROr R M) {U K L:Set M} (hU:Ip U)
 (hK:IC K) (hL:IC L) (hLU:L⊆U) (hKL:K⊆L) :
 zu R 4 (zR ↥U) (λ _ h=>cCm hKL h) (zo R ori hU hL hLU) =
 zo R ori hU hK (hKL.trans hLU):= by
 let eK:=yW R 4 U K hU hK.isClosed.isOpen_compl (hKL.trans hLU);let eL:=yW R 4 U L hU hL.isClosed.isOpen_compl hLU;apply eK.injective;rw[show eK (zo R ori hU hK (hKL.trans hLU))=ym R ori hK from eK.apply_symm_apply _,<- xx ori hK hL hKL]
 have h1:∀ α:RH R 4 ↥U (Subtype.val ⁻¹' Lᶜ),
  eK (zu R 4 (zR ↥U) (λ _ h=>cCm hKL h) α)=xa R hKL (eL α):=
  λ α=>inductionOn' α λ z=>cA zD (zN (by
   change sM R 4 iM (sM R 4 (zR ↥U) z.1)=sM R 4 (zR M) (sM R 4 iM z.1)
   simp only[sMi,LinearMap.id_apply]))
 exact (h1 _).trans (cA (xa R hKL) (eL.apply_symm_apply _))
lemma wj {R:Type*}[CR R] (ori:ROr R M) {U V K:Set M} (hU:Ip U) (hV:Ip V)
 (hUV:U⊆V) (hK:IC K) (hKU:K⊆U) :
 let ιUV:C(↥U,↥V):=⟨λ x=>⟨x.1,hUV x.2⟩,continuous_subtype_val.subtype_mk (λ x=>hUV x.2)⟩
 zu R 4 (A:=Subtype.val ⁻¹' Kᶜ) (B:=Subtype.val ⁻¹' Kᶜ) ιUV (λ _ h=>h) (zo R ori hU hK hKU) =
 zo R ori hV hK (hKU.trans hUV):= by
 intro ιUV;let eU:=yW R 4 U K hU hK.isClosed.isOpen_compl hKU;let eV:=yW R 4 V K hV hK.isClosed.isOpen_compl (hKU.trans hUV);apply eV.injective;rw[show eV (zo R ori hV hK (hKU.trans hUV))=ym R ori hK from eV.apply_symm_apply _]
 have h1:∀ α:RH R 4 ↥U (Subtype.val ⁻¹' Kᶜ),eV (zu R 4 (A:=Subtype.val ⁻¹' Kᶜ) (B:=Subtype.val ⁻¹' Kᶜ) ιUV (λ _ h=>h) α)=eU α:=
  λ α=>inductionOn' α λ z=>cA zD (zN (by
   change sM R 4 iM (sM R 4 ιUV z.1)=sM R 4 iM z.1
   rw[<- lC,← yR];rfl))
 exact (h1 _).trans (eU.apply_symm_apply _)
lemma vF {R M:Type*}[CR R][TS M]{U:Set M}{n m:ℕ} (h:n=m)
 {A B:Set ↥U} (hAB:∀ x∈A,x∈B) (α:RH R m ↥U A) (a:RH R m ↥U B)
 (hαa:zu R m (zR ↥U) hAB α=a) :
 zu R n (zR ↥U) hAB (h.symm ▸ α)=h.symm ▸ a:= by subst h;exact hαa
lemma w2 {R M:Type*}[CR R][TS M]{U V:Set M}{n m:ℕ} (h:n=m)
 (f:C(↥U,↥V)) {A:Set ↥U}{B:Set ↥V} (hf:∀ x∈A,f x∈B) (α:RH R m ↥U A) (a:RH R m ↥V B)
 (hαa:zu R m f hf α=a) :
 zu R n f hf (h.symm ▸ α)=h.symm ▸ a:= by subst h;exact hαa
def zB (R:Type*)[CR R] (ori:ROr R M) {U:Set M} (hU:Ip U)
 (k:ℕ) (hk:k<=4):y8 R k U →ₗ[R] SH R (4-k) ↥U:= by
 have heq:k+(4-k)=4:= by omega
 let capK (K:Set M) (hK:IC K) (hKU:K⊆U):RC R k M Kᶜ →ₗ[R] SH R (4-k) ↥U:=
  (yc R k (4-k) ↥U (Subtype.val ⁻¹' Kᶜ)).flip (heq.symm ▸ zo R ori hU hK hKU) |>.comp
   (c8 R k iM (λ _ h=>h))
 have hmu:∀ {K N:Set M} (hK:IC K) (hN:IC N) (hNU:N⊆U) (hKN:K⊆N),
  zu R (k+(4-k)) (zR ↥U) (λ _ h=>cCm hKN h) (heq.symm ▸ zo R ori hU hN hNU) =
  heq.symm ▸ zo R ori hU hK (hKN.trans hNU):=λ hK hN hNU hKN=>
  vF heq _ _ _ (wi ori hU hK hN hNU hKN)
 let tf:y8 R k U->SH R (4-k) ↥U:=Quotient.lift (λ a:HcR R k U=>capK a.K a.hK a.hKU (zD ⟨a.φ,a.hφ⟩))
  (λ a b ⟨N,hN,hNU,haN,hbN,hm⟩=> by
   dsimp only[capK,LinearMap.comp_apply,LinearMap.flip_apply]
   rw[<- hmu a.hK hN hNU haN,← yk (X:=↥U) (A:=Subtype.val ⁻¹' a.Kᶜ) (B:=Subtype.val ⁻¹' Nᶜ) (λ _ h=>cCm haN h),
    ← hmu b.hK hN hNU hbN,← yk (X:=↥U) (A:=Subtype.val ⁻¹' b.Kᶜ) (B:=Subtype.val ⁻¹' Nᶜ) (λ _ h=>cCm hbN h)]
   have hpa:yp R k ↥U (λ _ h=>cCm haN h) (c8 R k iM (λ _ h=>h) (sQm ⟨a.φ,a.hφ⟩)) =
    c8 R k iM (λ _ h=>h) (yp R k M (cCm haN) (sQm ⟨a.φ,a.hφ⟩)):=rfl
   have hpb:yp R k ↥U (λ _ h=>cCm hbN h) (c8 R k iM (λ _ h=>h) (sQm ⟨b.φ,b.hφ⟩)) =
    c8 R k iM (λ _ h=>h) (yp R k M (cCm hbN) (sQm ⟨b.φ,b.hφ⟩)):=rfl
   rw[hpa,hpb,show yp R k M (cCm haN) (sQm ⟨a.φ,a.hφ⟩) =
    yp R k M (cCm hbN) (sQm ⟨b.φ,b.hφ⟩) from (sQe _).mpr hm])
 exact
  { toFun:=tf
    map_add':=λ x y=>inductionOn₂' x y λ a b=> by
     change capK (a.K∪b.K) (a.hK.union b.hK) (uS a.hKU b.hKU) (zD ⟨a.φ+b.φ,vU a b⟩) =
      capK a.K a.hK a.hKU (zD ⟨a.φ,a.hφ⟩)+capK b.K b.hK b.hKU (zD ⟨b.φ,b.hφ⟩)
     dsimp only[capK,LinearMap.comp_apply,LinearMap.flip_apply]
     rw[<- hmu a.hK (a.hK.union b.hK) (uS a.hKU b.hKU) uL,
      ← yk (X:=↥U) (A:=Subtype.val ⁻¹' a.Kᶜ) (B:=Subtype.val ⁻¹' (a.K∪b.K)ᶜ) (λ _ h=>cCm uL h),
      ← hmu b.hK (a.hK.union b.hK) (uS a.hKU b.hKU) uR,
      ← yk (X:=↥U) (A:=Subtype.val ⁻¹' b.Kᶜ) (B:=Subtype.val ⁻¹' (a.K∪b.K)ᶜ) (λ _ h=>cCm uR h),
      ← LinearMap.add_apply,← mA1]
     rfl
    map_smul':=λ r x=>inductionOn' x λ a=> by
     change capK a.K a.hK a.hKU (zD ⟨r•a.φ,sSm _ r a.hφ⟩)=r•capK a.K a.hK a.hKU (zD ⟨a.φ,a.hφ⟩);dsimp only[capK,LinearMap.comp_apply,LinearMap.flip_apply];rw[<- lSA,← mS1,← mS1]
     rfl }
lemma yZ {R:Type*}[CR R] (ori:ROr R M) {U K:Set M} (hU:Ip U) (hK:IC K) (hKU:K⊆U)
 (k:ℕ) (hk:k<=4) (φ:RC R k M Kᶜ) :
 zB R ori hU k hk (yL K hK hKU φ) =
 yc R k (4-k) ↥U (Subtype.val ⁻¹' Kᶜ) (c8 R k iM (λ _ h=>h) φ)
  ((show k+(4-k)=4 by omega).symm ▸ zo R ori hU hK hKU):=inductionOn' φ λ _=>rfl
lemma zq {R:Type*}[CR R] (ori:ROr R M) {U V:Set M} (hU:Ip U) (hV:Ip V) (hUV:U⊆V)
 (k:ℕ) (hk:k<=4) (x:y8 R k U) :
 zv R (4-k) ⟨λ p=>⟨p.1,hUV p.2⟩,csv.subtype_mk _⟩ (zB R ori hU k hk x) =
 zB R ori hV k hk (zi hUV x):= by
 refine inductionOn' x λ a=>?_
 change zv R (4-k) _ (zB R ori hU k hk (yL a.K a.hK a.hKU (zD ⟨a.φ,a.hφ⟩))) =
  zB R ori hV k hk (yL a.K a.hK (a.hKU.trans hUV) (zD ⟨a.φ,a.hφ⟩))
 rw[yZ,yZ];let b:C(↥U,↥V):=⟨λ p=>⟨p.1,hUV p.2⟩,csv.subtype_mk _⟩
 have heq:k+(4-k)=4:= by omega
 change zv R (4-k) b _=_
 rw[show c8 R k iM (λ _ h=>h) (zD ⟨a.φ,a.hφ⟩) =
  c8 R k b (λ _ h=>h) (c8 R k iM (λ _ h=>h) (zD ⟨a.φ,a.hφ⟩)) from rfl,
  wF b (A:=Subtype.val ⁻¹' a.Kᶜ) (B:=Subtype.val ⁻¹' a.Kᶜ) (λ _ h=>h)]
 congr 1;exact w2 heq b _ _ _ (wj ori hU hV hUV a.hK a.hKU)
def zF (R:Type*)[CR R] (ori:ROr R M) (U:Set M) (hU:Ip U):Prop:=
 (∀ k:ℕ,(hk:k<=4)->fB (zB R ori hU k hk)) /\
 (∀ k:ℕ,4 < k->Sb (y8 R k U)) /\
 (∀ m:ℕ,4 < m->Sb (SH R m ↥U))
lemma v5 {R:Type*}[CR R] (ori:ROr R M) (e:OH M E4) {x₀:E4}{R₁:ℝ}
 (hR1:0 < R₁) (hsub:ball x₀ R₁⊆e.target) :
 zF R ori (e.source∩e ⁻¹' ball x₀ R₁) (e.isOpen_inter_preimage mOB):= by
 let B:Set M:=e.source∩e ⁻¹' ball x₀ R₁;have hBo:Ip B:=e.isOpen_inter_preimage mOB
 let toE:C(↥B,↥(ball x₀ R₁)):=⟨λ p=>⟨e p.1,p.2.2⟩,
  (e.continuousOn.comp_continuous csv λ p=>p.2.1).subtype_mk _⟩
 let ofE:C(↥(ball x₀ R₁),↥B):=⟨λ z=>⟨e.symm z.1,e.map_target (hsub z.2),
  by rw[mem_preimage,e.right_inv (hsub z.2)];exact z.2⟩,
  (e.continuousOn_symm.comp_continuous csv λ z=>hsub z.2).subtype_mk _⟩
 have gw:∀ z,toE (ofE z)=z:=λ z=>zN (e.right_inv (hsub z.2));have jZ:∀ p,ofE (toE p)=p:=λ p=>zN (e.left_inv p.2.1);obtain ⟨z₀,H0,h0,h1⟩:=yI x₀ hR1;let p0:↥B:=ofE z₀;let HB:C(uI × ↥B,↥B):=ofE.comp (H0.comp (cPM (zR uI) toE))
 have hHB0:∀ p,HB (0,p)=p0:=λ p=> by change ofE (H0 (0,toE p))=ofE z₀;rw[h0]
 have hHB1:∀ p,HB (1,p)=p:=λ p=> by change ofE (H0 (1,toE p))=p;rw[h1,jZ]
 have hHp:∀ m:ℕ,Sb (SH R (m+1) ↥B):=λ m=>
  zG R p0 HB hHB0 hHB1 m
 let Kr (r:ℝ):Set M:=e.source∩e ⁻¹' closedBall x₀ r;have ke:∀ {r:ℝ},r < R₁->Kr r⊆B:=λ hr _ ⟨hs,hb⟩=>⟨hs,mCB hr hb⟩
 have kW:∀ {r:ℝ},0 < r->r < R₁->IC (Kr r):=λ {r} hr hr1=> by
  have heq:Kr r=e.symm '' closedBall x₀ r:= by
   ext y;constructor
   · rintro ⟨hs,hb⟩;exact ⟨e y,hb,e.left_inv hs⟩
   · rintro ⟨z,hz,rfl⟩
     have hzt:=hsub (mCB hr1 hz)
     exact ⟨e.map_target hzt,by rw[mem_preimage,e.right_inv hzt];exact hz⟩
  rw[heq];exact (isCompact_closedBall x₀ r).image_of_continuousOn
   (e.continuousOn_symm.mono ((mCB hr1).trans hsub))
 have hCof:∀ K:Set M,IC K->K⊆B->∃ r:ℝ,0 < r/\r < R₁/\K⊆Kr r:=λ K hK hKB=> by
  by_cases hne:K.Nonempty
  · obtain ⟨y,hy,hmx⟩:=(hK.image_of_continuousOn (e.continuousOn.mono λ p hp=>(hKB hp).1)).exists_isMaxOn
     (hne.image _) (continuous_id.dist cCs).continuousOn
    obtain ⟨w,hw,rfl⟩:=hy
    exact ⟨max (dist (e w) x₀) (R₁ / 2),lt_max_of_lt_right (by linarith),max_lt (hKB hw).2 (by linarith),
     λ p hp=>⟨(hKB hp).1,show dist (e p) x₀<=max (dist (e w) x₀) (R₁ / 2) from le_trans (hmx ⟨p,hp,rfl⟩) (le_max_left _ _)⟩⟩
  · rw[Set.not_nonempty_iff_eq_empty.mp hne];exact ⟨R₁ / 2,by linarith,by linarith,empty_subset _⟩
 have jL:∀ {r:ℝ},0 < r->r < R₁->LocalConvexData R x₀ (closedBall x₀ r) R₁:=λ {r} hr hr1=>
  uK R x₀ (closedBall x₀ r) (mMS hr.le) (convex_closedBall x₀ r)
   (by linarith:0 < (r+R₁) / 2) (by linarith:(r+R₁) / 2 < R₁) (mCB (by linarith))
 let kz:∀ {r:ℝ} (k:ℕ),0 < r->r < R₁ ->
  RC R k M (Kr r)ᶜ ≃ₗ[R] RC R k ↥(ball x₀ R₁) {y|y.1∉closedBall x₀ r}:=λ {r} k hr hr1=> by
  let e1:RC R k M (Kr r)ᶜ ≃ₗ[R] RC R k ↥B (Subtype.val ⁻¹' (Kr r)ᶜ):=
   vq k B (Kr r) hBo (kW hr hr1).isClosed.isOpen_compl (ke hr1)
  let e2:RC R k ↥B (Subtype.val ⁻¹' (Kr r)ᶜ) ≃ₗ[R] RC R k ↥(ball x₀ R₁) {y|y.1∉closedBall x₀ r}:=
   lO (R:=R)
    (c8 R k ofE λ z hz ⟨hs,hb⟩=>hz (by change e (e.symm z.1)∈closedBall x₀ r at hb;rwa [e.right_inv (hsub z.2)] at hb))
    (c8 R k toE λ p hp hb=>hp ⟨p.2.1,hb⟩)
    (lE λ α=>inductionOn' α λ φ=>cA zD (zN (funext λ J=>
     cA φ.1 (cE λ t=>gw (J t)))))
    (lE λ α=>inductionOn' α λ φ=>cA zD (zN (funext λ J=>
     cA φ.1 (cE λ t=>jZ (J t)))))
  exact e1.trans e2
 let jM:∀ {r:ℝ},0 < r->r < R₁ ->
  RH R 4 ↥B (Subtype.val ⁻¹' (Kr r)ᶜ) ≃ₗ[R] RH R 4 ↥(ball x₀ R₁) {y|y.1∉closedBall x₀ r}:=λ {r} hr hr1=>
  lO
   (zu R 4 toE λ p hp hb=>hp ⟨p.2.1,hb⟩)
   (zu R 4 ofE λ z hz ⟨hs,hb⟩=>hz (by change e (e.symm z.1)∈closedBall x₀ r at hb;rwa [e.right_inv (hsub z.2)] at hb))
   (lE λ α=>inductionOn' α λ z=>cA zD (zN (by
    change sM R 4 toE (sM R 4 ofE z.1)=z.1
    rw[<- lC,← yR,show toE.comp ofE=zR _ from cE gw,sMi];rfl)))
   (lE λ α=>inductionOn' α λ z=>cA zD (zN (by
    change sM R 4 ofE (sM R 4 toE z.1)=z.1
    rw[<- lC,← yR,show ofE.comp toE=zR _ from cE jZ,sMi];rfl)))
 have qe:∀ {r:ℝ} (hr:0 < r) (hr1:r < R₁),
  IsUnit ((jL hr hr1).diagH (jM hr hr1 (zo R ori hBo (kW hr hr1) (ke hr1)))):=λ {r} hr hr1=> by
  let x:M:=e.symm x₀;have hxs:x∈e.source:=e.map_target (hsub (mBS hR1))
  have hxK:x∈Kr r:=⟨hxs,by rw[mem_preimage,e.right_inv (hsub (mBS hR1))];exact mMS hr.le⟩
  have hcx:=wk R e hxs (isCompact_closedBall x₀ r) (convex_closedBall x₀ r)
   (by rw[e.right_inv (hsub (mBS hR1))];exact mMS hr.le)
   (by linarith:0 < (r+R₁) / 2) (by linarith:(r+R₁) / 2 < R₁)
   (by rw[e.right_inv (hsub (mBS hR1))];exact mCB (by linarith))
   (by rwa [e.right_inv (hsub (mBS hR1))])
  let eAll:RH R 4 M {x}ᶜ ≃ₗ[R] R:=
   (lOB _ hcx.2).symm.trans
    ((yW R 4 B (Kr r) hBo (kW hr hr1).isClosed.isOpen_compl (ke hr1)).symm.trans
     ((jM hr hr1).trans (jL hr hr1).diagH))
  obtain ⟨v,hv,_⟩:=ori.isGen x (eAll.symm 1);refine isUnit_iff_exists_inv.mpr ⟨v,?_⟩
  have:=cA eAll hv;rw[mS1,eAll.apply_symm_apply] at this
  have kl:eAll (ori.loc x)=(jL hr hr1).diagH (jM hr hr1 (zo R ori hBo (kW hr hr1) (ke hr1))):= by
   rw[<- xw ori (kW hr hr1) x hxK];exact cG (λ u=>(jL hr hr1).diagH (jM hr hr1 ((yW R 4 B (Kr r) hBo (kW hr hr1).isClosed.isOpen_compl (ke hr1)).symm u)))
    ((lOB _ hcx.2).symm_apply_apply (ym R ori (kW hr hr1)))
  rw[<- kl,← this,sEM,mCm]
 have qf:∀ k:ℕ,k ≠ 4->Sb (y8 R k B):=λ k hk=>
  ⟨λ a b=>inductionOn₂' a b λ x y=> by
   obtain ⟨r,hr,hr1,gc⟩:=hCof (x.K∪y.K) (x.hK.union y.hK) (uS x.hKU y.hKU)
   have:=(jL hr hr1).subC k hk
   have he:yp R k M (cCm (subset_union_left.trans gc)) (zD ⟨x.φ,x.hφ⟩) =
    yp R k M (cCm (subset_union_right.trans gc)) (zD ⟨y.φ,y.hφ⟩):=
    (kz k hr hr1).injective (sE _ _)
   exact qSd ⟨Kr r,kW hr hr1,ke hr1,subset_union_left.trans gc,subset_union_right.trans gc,
    by change zD _=zD _ at he;rw[<- sub_eq_zero,← sQsb,sQz] at he;exact he⟩⟩
 refine ⟨?_,λ k hk=>qf k (by omega),λ m hm=> by have:=hHp (m-1);rwa [show m-1+1=m by omega] at this⟩
 intro k hk;by_cases hk4:k=4
 · subst hk4
   let eH0:SH R 0 ↥B ≃ₗ[R] R:=ze R p0 λ p=>
    ⟨HB.comp ⟨λ t=>(t,p),continuous_id.prodMk cCs⟩,hHB0 p,hHB1 p⟩
   have hkr:∀ {r:ℝ} (hr:0 < r) (hr1:r < R₁) (φ:RC R 4 M (Kr r)ᶜ),
    eH0 (zB R ori hBo 4 le_rfl (yL (Kr r) (kW hr hr1) (ke hr1) φ)) =
    (jL hr hr1).diagC (kz 4 hr hr1 φ) *
     (jL hr hr1).diagH (jM hr hr1 (zo R ori hBo (kW hr hr1) (ke hr1))):=λ {r} hr hr1 φ=> by
    change zO R ↥B _=_;rw[yZ,wx,<- (jL hr hr1).kron_diag]
    have hkr_aux:∀ (φ':RC R 4 M (Kr r)ᶜ) (α:RH R 4 ↥B (Subtype.val ⁻¹' (Kr r)ᶜ)),
     y3 R 4 ↥B (Subtype.val ⁻¹' (Kr r)ᶜ) (c8 R 4 iM (λ _ h=>h) φ') α =
     y3 R 4 ↥(ball x₀ R₁) {y|↑y∉closedBall x₀ r} (kz 4 hr hr1 φ') (jM hr hr1 α):=λ φ' α=>
     inductionOn' φ' λ f=>inductionOn' α λ z=> by
      have hl:y3 R 4 ↥B (Subtype.val ⁻¹' (Kr r)ᶜ) (c8 R 4 iM (λ _ h=>h) (mk'' f)) (mk'' z) =
       z4 R 4 (λ J=>f.1 ((iM:C(↥B,M)).comp J)) z.1:=rfl
      have hr':y3 R 4 ↥(ball x₀ R₁) {y|↑y∉closedBall x₀ r} (kz 4 hr hr1 (mk'' f)) (jM hr hr1 (mk'' z)) =
       z4 R 4 (λ J=>f.1 ((iM:C(↥B,M)).comp (ofE.comp J))) (sM R 4 toE z.1):= by
       have he1:vq (R:=R) 4 B (Kr r) hBo (kW hr hr1).isClosed.isOpen_compl (ke hr1) (mk'' f) =
        c8 R 4 iM (λ _ h=>h) (mk'' f):= by unfold vq;rfl
       rw[show kz 4 hr hr1 (mk'' f) =
        c8 R 4 ofE (λ z hz=> by rintro ⟨hs,hb⟩;exact hz (by change e (e.symm z.1)∈closedBall x₀ r at hb;rwa [e.right_inv (hsub z.2)] at hb))
         (vq (R:=R) 4 B (Kr r) hBo (kW hr hr1).isClosed.isOpen_compl (ke hr1) (mk'' f)) from rfl,he1]
       rfl
      refine hl.trans (Eq.trans ?_ hr'.symm)
      rw[vV]
      exact cA (λ g=>z4 R 4 g z.1) (funext λ J=>cA f.1 (cE λ t=> by
       change (J t).1=(ofE (toE (J t))).1;rw[jZ]))
    exact hkr_aux φ (zo R ori hBo (kW hr hr1) (ke hr1))
   constructor
   · rw[injective_iff_map_eq_zero];intro α hα
     refine inductionOn' α (λ a ha=>?_) hα
     obtain ⟨r,hr,hr1,hKa⟩:=hCof a.K a.hK a.hKU;let φ:=yp R 4 M (cCm hKa) (zD ⟨a.φ,a.hφ⟩);have heq:(mk'' a:y8 R 4 B)=yL (Kr r) (kW hr hr1) (ke hr1) φ:=(vp a.hK (kW hr hr1) (ke hr1) hKa (zD ⟨a.φ,a.hφ⟩)).symm
     have h0:eH0 (zB R ori hBo 4 le_rfl (yL (Kr r) (kW hr hr1) (ke hr1) φ))=0:= by rw[<- heq,ha,mZ]
     rw[hkr hr hr1 φ] at h0;have hu:=qe hr hr1
     have hφ0:φ=0:=(kz 4 hr hr1).injective ((jL hr hr1).diagC.injective (by
      rw[mZ];exact hu.mul_left_cancel (by rw[mCm,h0,mZ,mZ0])))
     rw[heq,hφ0,v8]
   · intro c
     let r:=R₁ / 2;have hr:0 < r:=half_pos hR1;have hr1:r < R₁:=half_lt_self hR1;obtain ⟨u,hu⟩:=qe hr hr1;let φ:=(kz 4 hr hr1).symm ((jL hr hr1).diagC.symm (eH0 c*↑u⁻¹));refine ⟨yL (Kr r) (kW hr hr1) (ke hr1) φ,eH0.injective ?_⟩
     rw[hkr hr hr1 φ,(kz 4 hr hr1).apply_symm_apply,(jL hr hr1).diagC.apply_symm_apply,
      <- hu,mAs,Units.inv_mul,sMO]
 · have:=qf k hk4
   have:Sb (SH R (4-k) ↥B):= by have:=hHp (3-k);rwa [show 3-k+1=4-k by omega] at this
   exact ⟨λ _ _ _=>sE _ _,λ _=>⟨0,sE _ _⟩⟩
end S11M
section S11MV
variable {R:Type*}[CR R]{M:Type*}[TS M]
def yG (A B:Set M) (hA:Ip A) (hB:Ip B) (k:ℕ) :
 SC R k M →ₗ[R] SC R (k+1) M:=
 let cW:=zJ (Subtype.val ⁻¹' A:Set ↥(A∪B)) (Subtype.val ⁻¹' B)
 let hWo:∀ b:Bool,Ip (cW b):=λ b=> by cases b <;> [exact hB.preimage csv;exact hA.preimage csv]
 let hWc:∀ x:↥(A∪B),∃ b:Bool,x∈cW b:=λ x=>
  x.2.elim (λ h=>⟨true,h⟩) (λ h=>⟨false,h⟩)
 fLC R λ J=>
  if h:∀ t,J t∈A∪B then
   sM R (k+1) iM (sD R cW hWo hWc k (sG ⟨λ t=>⟨J t,h t⟩,J.continuous.subtype_mk _⟩))
  else 0
lemma wA (A B:Set M) (hA:Ip A) (hB:Ip B) (k:ℕ) (J:SS k M)
 (h:∀ t,J t∈A∪B) :
 yG (R:=R) A B hA hB k (sG J) =
  sM R (k+1) iM
   (sD R (zJ (Subtype.val ⁻¹' A:Set ↥(A∪B)) (Subtype.val ⁻¹' B))
    (λ b=> by cases b <;> [exact hB.preimage csv;exact hA.preimage csv])
    (λ x=>x.2.elim (λ hx=>⟨true,hx⟩) (λ hx=>⟨false,hx⟩)) k
    (sG ⟨λ t=>⟨J t,h t⟩,J.continuous.subtype_mk _⟩)):= by
 simp only[yG,sG,Finsupp.linearCombination_single,one_smul];rw[dif_pos h]
lemma yC (A B:Set M) (hA:Ip A) (hB:Ip B) (k:ℕ) {c:SC R k M}
 (hc:c∈sc R k M A\/c∈sc R k M B):yG (R:=R) A B hA hB k c=0:= by
 have hg:∀ J:SS k M,(range J⊆A\/range J⊆B)->yG (R:=R) A B hA hB k (sG J)=0:= by
  intro J hσ;have hAB:∀ t,J t∈A∪B:=λ t=>hσ.elim (λ h=>Or.inl (h ⟨t,rfl⟩)) (λ h=>Or.inr (h ⟨t,rfl⟩));rw[wA A B hA hB k J hAB];have hsm:sG (R:=R) (⟨λ t=>⟨J t,hAB t⟩,J.continuous.subtype_mk _⟩:SS k ↥(A∪B)) ∈
   yn R (zJ (Subtype.val ⁻¹' A:Set ↥(A∪B)) (Subtype.val ⁻¹' B)) k:= by
   rcases hσ with h|h
   · exact mIS true (sSp ⟨_,λ _ ⟨t,ht⟩=>ht ▸ h ⟨t,rfl⟩,rfl⟩)
   · exact mIS false (sSp ⟨_,λ _ ⟨t,ht⟩=>ht ▸ h ⟨t,rfl⟩,rfl⟩)
  rw[tc _ _ _ hsm,mZ]
 rcases hc with hc|hc <;> (unfold sc at hc;induction hc using Submodule.span_induction with
 | mem x hx=>obtain ⟨J,hσ,rfl⟩:=hx;exact hg J (by tauto)
 | zero=>simp
 | add _ _ _ _ ha hb=>rw[mA1,ha,hb,aZ]
 | smul _ _ _ ha=>rw[mS1,ha,sSZ])
lemma wQ (A B:Set M) (hA:Ip A) (hB:Ip B) (k:ℕ) {c:SC R k M}
 (hc:c∈sc R k M (A∪B)):yG (R:=R) A B hA hB k c∈sc R (k+1) M (A∪B):= by
 unfold sc at hc
 induction hc using Submodule.span_induction with
 | mem x hx=>
  obtain ⟨J,hσ,rfl⟩:=hx;rw[wA A B hA hB k J (λ t=>hσ ⟨t,rfl⟩)];exact w0 (A:=univ) _ (λ x _=>x.2) (msI.mpr λ _ _ _ _=>mem_univ _)
 | zero=>simp
 | add _ _ _ _ ha hb=>rw[mA1];exact sA _ ha hb
 | smul _ _ _ ha=>rw[mS1];exact sSm _ _ ha
def xE (A B:Set M) (hA:Ip A) (hB:Ip B) (k:ℕ) :
 SC R k M →ₗ[R] SC R k M:=
 match k with
 | 0=>LinearMap.id
 | k+1=>LinearMap.id-(sB R (k+1) M).comp (yG A B hA hB (k+1))-(yG A B hA hB k).comp (sB R k M)
lemma yv (A B:Set M) (hA:Ip A) (hB:Ip B) (k:ℕ) (c:SC R (k+1) M) :
 sB R k M (xE (R:=R) A B hA hB (k+1) c)=xE (R:=R) A B hA hB k (sB R k M c):= by
 cases k with
 | zero=>
  change sB R 0 M (c-sB R 1 M (yG A B hA hB 1 c)-yG A B hA hB 0 (sB R 0 M c))=sB R 0 M c;rw[mSb,mSb,show sB R 0 M (sB R 1 M (yG A B hA hB 1 c))=0 from lF (wE R 0 M) _,sZ0]
  have hD0:∀ a:SS 0 M,yG (R:=R) A B hA hB 0 (sG a)=0:=λ a=> by
   by_cases hAB:∀ t,a t∈A∪B
   · have ht0:∀ t:z7 0,t=sV 0:=λ t=>zN (by
      ext j;have:=Fin.eq_zero j;subst j;have:=t.2.2;simpa [sV,stdSimplex.vertex] using this)
     refine yC A B hA hB 0 ((hAB (sV 0)).imp
      (λ h=>sSp ⟨a,λ y ⟨t,ht⟩=> by rw[ht0 t] at ht;exact ht ▸ h,rfl⟩)
      (λ h=>sSp ⟨a,λ y ⟨t,ht⟩=> by rw[ht0 t] at ht;exact ht ▸ h,rfl⟩))
   · simp only[yG,sG,Finsupp.linearCombination_single,one_smul];rw[dif_neg hAB]
  have hD0_all:∀ x:SC R 0 M,yG (R:=R) A B hA hB 0 x=0:=λ x=> by
   induction x using fIL with
   | zero=>simp
   | add _ _ ha hb=>rw[mA1,ha,hb,aZ]
   | single a r=>rw[show Finsupp.single a r=r•sG a by ext;simp[sG,Finsupp.single_apply],mS1,hD0,sSZ]
  rw[hD0_all,mZ,sZ0]
 | succ k=>
  change sB R (k+1) M (c-sB R (k+2) M (yG A B hA hB (k+2) c)-yG A B hA hB (k+1) (sB R (k+1) M c)) =
   sB R (k+1) M c-sB R (k+1) M (yG A B hA hB (k+1) (sB R (k+1) M c))-yG A B hA hB k (sB R k M (sB R (k+1) M c))
  rw[mSb,mSb,show sB R (k+1) M (sB R (k+2) M _)=0 from lF (wE R (k+1) M) _,sZ0,
   show sB R k M (sB R (k+1) M c)=0 from lF (wE R k M) c,mZ,sZ0]
lemma yg (A B:Set M) (hA:Ip A) (hB:Ip B) (k:ℕ) {c:SC R k M}
 (hc:c∈sc R k M A\/c∈sc R k M B):xE (R:=R) A B hA hB k c=c:= by
 cases k with
 | zero=>rfl
 | succ k=>
  change c-sB R (k+1) M (yG A B hA hB (k+1) c)-yG A B hA hB k (sB R k M c)=c
  rw[yC A B hA hB (k+1) hc,mZ,sZ0,
   yC A B hA hB k (hc.imp ys ys),sZ0]
lemma x2 (A B:Set M) (hA:Ip A) (hB:Ip B) (k:ℕ) {c:SC R k M}
 (hc:c∈sc R k M (A∪B)):xE (R:=R) A B hA hB k c∈sc R k M A⊔sc R k M B:= by
 let cW:=zJ (Subtype.val ⁻¹' A:Set ↥(A∪B)) (Subtype.val ⁻¹' B)
 let hWo:∀ b:Bool,Ip (cW b):=λ b=> by cases b <;> [exact hB.preimage csv;exact hA.preimage csv]
 let hWc:∀ x:↥(A∪B),∃ b:Bool,x∈cW b:=λ x=>x.2.elim (λ h=>⟨true,h⟩) (λ h=>⟨false,h⟩)
 have hsm:∀ (c':SC R k ↥(A∪B)),c'∈yn R cW k->sM R k iM c'∈sc R k M A⊔sc R k M B:= by
  intro c' hc';unfold yn at hc'
  refine Submodule.iSup_induction (λ b=>sc R k ↥(A∪B) (cW b)) (motive:=λ c'=>
   sM R k iM c'∈sc R k M A⊔sc R k M B)
   hc' (λ b x hx=>?_) (by simp) (λ _ _ ha hb=> by rw[mA1];exact sA _ ha hb)
  unfold sc at hx
  induction hx using Submodule.span_induction with
  | mem y hy=>
   obtain ⟨J,hb,rfl⟩:=hy;rw[sMg];cases b
   · exact sMr (sSp ⟨_,λ _ ⟨t,ht⟩=>ht ▸ hb ⟨t,rfl⟩,rfl⟩)
   · exact sMl (sSp ⟨_,λ _ ⟨t,ht⟩=>ht ▸ hb ⟨t,rfl⟩,rfl⟩)
  | zero=>simp
  | add _ _ _ _ ha hb=>rw[mA1];exact sA _ ha hb
  | smul _ _ _ ha=>rw[mS1];exact sSm _ _ ha
 unfold sc at hc
 induction hc using Submodule.span_induction with
 | mem x hx=>
  obtain ⟨J,hσ,rfl⟩:=hx;let σ':SS k ↥(A∪B):=⟨λ t=>⟨J t,hσ ⟨t,rfl⟩⟩,J.continuous.subtype_mk _⟩
  have hfeq:xE (R:=R) A B hA hB k (sG J)=sM R k iM (zM R cW hWo hWc k (sG σ')):= by
   cases k with
   | zero=>change sG J=_;rw[xs cW hWo hWc (by
    rcases (σ' (sV 0)).2 with h|h
    · exact mIS true (sSp ⟨σ',λ _ ⟨t,ht⟩=> by rw[show t=sV 0 from zN (by ext j;have:=Fin.eq_zero j;subst j;simpa [sV,stdSimplex.vertex] using t.2.2)] at ht;exact ht ▸ h,rfl⟩)
    · exact mIS false (sSp ⟨σ',λ _ ⟨t,ht⟩=> by rw[show t=sV 0 from zN (by ext j;have:=Fin.eq_zero j;subst j;simpa [sV,stdSimplex.vertex] using t.2.2)] at ht;exact ht ▸ h,rfl⟩)),sMg];rfl
   | succ k=>
    change sG J-sB R (k+1) M (yG A B hA hB (k+1) (sG J))-yG A B hA hB k (sB R k M (sG J))=_
    rw[wA A B hA hB (k+1) J (λ t=>hσ ⟨t,rfl⟩),sBg,mSm,
     show sM R (k+1) iM (zM R cW hWo hWc (k+1) (sG σ')) =
      sG J-sB R (k+1) M (sM R (k+2) iM (sD R cW hWo hWc (k+1) (sG σ'))) -
      sM R (k+1) iM (sD R cW hWo hWc k (sB R k ↥(A∪B) (sG σ'))) by
      change sM R (k+1) iM (sG σ'-sB R (k+1) _ (sD R cW hWo hWc (k+1) (sG σ')) -
       sD R cW hWo hWc k (sB R k _ (sG σ')))=_
      rw[mSb,mSb,sMg,yo];rfl]
    congr 1;rw[sBg,mSm,mSm]
    exact fC rfl λ i _=> by
     rw[mS1,wA A B hA hB k _ (λ t=>hσ ⟨zn i t,rfl⟩)]
     have hfe:(⟨λ t=>⟨(z8 i J) t,hσ ⟨zn i t,rfl⟩⟩,(z8 i J).continuous.subtype_mk _⟩:SS k ↥(A∪B))=z8 i σ':=
      cE λ _=>rfl
     rw[hfe,mS1 (sD R cW hWo hWc k)];exact (mS1 (sM R (k+1) (iM:C(↥(A∪B),M))) _ _).symm
  rw[hfeq];exact hsm _ (yF cW hWo hWc k (sG σ'))
 | zero=>simp
 | add _ _ _ _ ha hb=>rw[mA1];exact sA _ ha hb
 | smul _ _ _ ha=>rw[mS1];exact sSm _ _ ha
def zC (A:Set M) {k:ℕ} (θ:SS k M->R) (J:SS k M):R:=
 if range J⊆A then 0 else θ J
def zT (A:Set M) {k:ℕ} (θ:SS k M->R) (J:SS k M):R:=
 if range J⊆A then -θ J else 0
lemma zd (A:Set M) {k:ℕ} (θ:SS k M->R):zC A θ - zT A θ=θ:= by ext J;dsimp[zC,zT];split_ifs <;> ring
lemma zr (A:Set M) {k:ℕ} (θ:SS k M->R):zC A θ∈z6 R k M A:=
 λ J hσ=> by dsimp[zC];rw[if_pos hσ]
lemma zm (A B:Set M) {k:ℕ}{θ:SS k M->R} (hθ:θ∈z6 R k M (A∩B)) :
 zT A θ∈z6 R k M B:=λ J hσ=> by
 dsimp[zT];split_ifs with hA;rw[hθ J (subset_inter hA hσ),nZ];rfl
lemma yz (K L:Set M) (hK:IC K) (hL:IC L)[T2Space M]
 {k:ℕ} (θ:SS k M->R) (hθ:θ∈yB R k M (K∪L)ᶜ) :
 (λ J=>z4 R (k+1) (z5 R k M (zC Kᶜ θ))
  (xE (R:=R) Kᶜ Lᶜ hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl (k+1) (sG J))) ∈
  yB R (k+1) M (K∩L)ᶜ:= by
 have hθ':θ∈z6 R k M (Kᶜ∩Lᶜ):= by rw[<- Set.compl_union];exact hθ.1
 have hδeq:z5 R k M (zC Kᶜ θ)=z5 R k M (zT Kᶜ θ):=
  sub_eq_zero.mp (by rw[<- mSb,zd,show z5 R k M θ=0 from hθ.2])
 have hδA:=zE (zr Kᶜ θ)
 have hδB:z5 R k M (zC Kᶜ θ)∈z6 R (k+1) M Lᶜ:=
  hδeq ▸ zE (zm Kᶜ Lᶜ hθ')
 refine ⟨λ J hσ=>?_,funext λ J=>?_⟩
 · have hsub:sG (R:=R) J∈sc R (k+1) M (Kᶜ∪Lᶜ):=
    sSp ⟨J,by rwa [← Set.compl_inter],rfl⟩
   have hfm:=x2 (R:=R) Kᶜ Lᶜ hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl (k+1) hsub;obtain ⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp hfm;change z4 R (k+1) (z5 R k M (zC Kᶜ θ)) (xE Kᶜ Lᶜ _ _ (k+1) (sG J))=0;rw[<- hab,yM,yh hδA ha,yh hδB hb,aZ]
 · rw[<- zk (z5 R (k+1) M _) J,← y7]
   have kS:∀ (F:SC R (k+1) M →ₗ[R] SC R (k+1) M) (h:SS (k+1) M->R),
    z4 R (k+1) (λ c=>z4 R (k+1) h (F (sG c))) (sB R (k+1) M (sG J)) =
    z4 R (k+1) h (F (sB R (k+1) M (sG J))):=λ F h=> by
    rw[sBg,zl,mSm,zl]
    exact fC rfl λ i _=> by rw[y0,mS1,y0,zk]
   rw[kS (xE Kᶜ Lᶜ _ _ (k+1)) (z5 R k M (zC Kᶜ θ)),
    <- yv,y7,show z5 R (k+1) M (z5 R k M (zC Kᶜ θ))=0 from
     lF (zf R k M) _,xV,Pi.zero_apply]
end S11MV
lemma zH {M:Type*}[TS M][T2Space M][CS E4 M]
 {U V C:Set M} (hU:Ip U) (hV:Ip V) (hC:IC C) (hCUV:C⊆U∪V) :
 ∃ K L:Set M,IC K/\IC L/\K⊆U/\L⊆V/\C=K∪L:= by
 have hloc:∀ x∈C,∃ D:Set M,IC D/\x∈interior D/\(D⊆U\/D⊆V):=λ x hx=> by
  rcases hCUV hx with h|h
  · obtain ⟨e,r,_,_,_,hc,hi,hs⟩:=wl hU h;exact ⟨_,hc,hi,Or.inl hs⟩
  · obtain ⟨e,r,_,_,_,hc,hi,hs⟩:=wl hV h;exact ⟨_,hc,hi,Or.inr hs⟩
 choose D hDc hDi hDsub using λ x:↥C=>hloc x.1 x.2
 obtain ⟨s,hs⟩:=hC.elim_finite_subcover (λ x:↥C=>interior (D x)) (λ _=>isOpen_interior)
  (λ y hy=>Set.mem_iUnion.mpr ⟨⟨y,hy⟩,hDi ⟨y,hy⟩⟩)
 let sU:=s.filter (λ x=>D x⊆U);let sV:=s.filter (λ x=>¬ D x⊆U);let K:=C∩⋃ x∈sU,D x;let L:=C∩⋃ x∈sV,D x
 refine ⟨K,L,hC.of_isClosed_subset (hC.isClosed.inter (isClosed_biUnion_finset λ x _=>(hDc x).isClosed)) iL,
  hC.of_isClosed_subset (hC.isClosed.inter (isClosed_biUnion_finset λ x _=>(hDc x).isClosed)) iL,
  λ y ⟨_,hy⟩=> by obtain ⟨x,hx,hxy⟩:=Set.mem_iUnion₂.mp hy;exact (Finset.mem_filter.mp hx).2 hxy,
  λ y ⟨_,hy⟩=> by
   obtain ⟨x,hx,hxy⟩:=Set.mem_iUnion₂.mp hy
   exact (hDsub x).resolve_left (Finset.mem_filter.mp hx).2 hxy,?_⟩
 ext y;constructor
 · intro hy
   obtain ⟨x,hx,hyx⟩:=Set.mem_iUnion₂.mp (hs hy)
   by_cases hU':D x⊆U
   · exact Or.inl ⟨hy,Set.mem_iUnion₂.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hU'⟩,iS hyx⟩⟩
   · exact Or.inr ⟨hy,Set.mem_iUnion₂.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,hU'⟩,iS hyx⟩⟩
 · rintro (⟨hy,_⟩|⟨hy,_⟩) <;> exact hy
def z9 {R:Type*}[CR R]{M:Type*}[TS M][T2Space M]
 (K L:Set M) (hK:IC K) (hL:IC L) {k:ℕ} (θ:SS k M->R):SS (k+1) M->R:=
 λ J=>z4 R (k+1) (z5 R k M (zC Kᶜ θ))
  (xE (R:=R) Kᶜ Lᶜ hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl (k+1) (sG J))
lemma yH {R:Type*}[CR R]{M:Type*}[TS M][T2Space M]
 {K1 L1 K2 L2:Set M} (hK1:IC K1) (hL1:IC L1) (hK2:IC K2) (hL2:IC L2)
 (hKK:K1⊆K2) (hLL:L1⊆L2) {k:ℕ} (θ:SS k M->R) (hθ:θ∈yB R k M (K1∪L1)ᶜ) :
 z9 K1 L1 hK1 hL1 θ - z9 K2 L2 hK2 hL2 θ∈xF R (k+1) M (K2∩L2)ᶜ:= by
 have hθ1:θ∈z6 R k M (K1ᶜ∩L1ᶜ):= by rw[<- Set.compl_union];exact hθ.1
 have hθ2:θ∈z6 R k M (K2ᶜ∩L2ᶜ):=λ J hσ=>hθ1 J (hσ.trans (iSI
  (cCm hKK) (cCm hLL)))
 have hδ1:=zE (zr K1ᶜ θ)
 have hδ1B:z5 R k M (zC K1ᶜ θ)∈z6 R (k+1) M L1ᶜ:= by
  have heq:z5 R k M (zC K1ᶜ θ)=z5 R k M (zT K1ᶜ θ):=
   sub_eq_zero.mp (by rw[<- mSb,zd,show z5 R k M θ=0 from hθ.2])
  exact heq ▸ zE (zm K1ᶜ L1ᶜ hθ1)
 have hη:zC K1ᶜ θ - zC K2ᶜ θ∈z6 R k M K2ᶜ⊓z6 R k M L2ᶜ:= by
  have h1:zC K1ᶜ θ - zC K2ᶜ θ=zT K1ᶜ θ - zT K2ᶜ θ:= by
   ext J;have ha:zC K1ᶜ θ J-zT K1ᶜ θ J=θ J:=cSA (zd K1ᶜ θ) J;have hb:zC K2ᶜ θ J-zT K2ᶜ θ J=θ J:=cSA (zd K2ᶜ θ) J;change zC K1ᶜ θ J-zC K2ᶜ θ J=zT K1ᶜ θ J-zT K2ᶜ θ J
   have:(zC K1ᶜ θ J-zT K1ᶜ θ J)-(zC K2ᶜ θ J-zT K2ᶜ θ J)=0:= by rw[ha,hb,sSf]
   have hre:zC K1ᶜ θ J-zC K2ᶜ θ J-(zT K1ᶜ θ J-zT K2ᶜ θ J)=0:= by rw[<- this];abel
   exact sub_eq_zero.mp hre
  refine ⟨λ J hσ=> by
   change zC K1ᶜ θ J-zC K2ᶜ θ J=0
   rw[zr K1ᶜ θ J (hσ.trans (cCm hKK)),zr K2ᶜ θ J hσ,sSf],
   λ J hσ=> by
    rw[h1];change zT K1ᶜ θ J-zT K2ᶜ θ J=0
    rw[zm K1ᶜ L1ᶜ hθ1 J (hσ.trans (cCm hLL)),
     zm K2ᶜ L2ᶜ hθ2 J hσ,sSf]⟩
 have hdiff_ab:z9 K1 L1 hK1 hL1 θ - z9 K2 L2 hK2 hL2 θ =
  (z9 K1 L1 hK1 hL1 θ - (λ J=>z4 R (k+1) (z5 R k M (zC K1ᶜ θ))
   (xE (R:=R) K2ᶜ L2ᶜ hK2.isClosed.isOpen_compl hL2.isClosed.isOpen_compl (k+1) (sG J)))) +
  (λ J=>z4 R (k+1) (z5 R k M (zC K1ᶜ θ - zC K2ᶜ θ))
   (xE (R:=R) K2ᶜ L2ᶜ hK2.isClosed.isOpen_compl hL2.isClosed.isOpen_compl (k+1) (sG J))):= by
  ext J;dsimp[z9];rw[mSb (z5 R k M),show ∀ g h:SS (k+1) M->R,
   z4 R (k+1) (g-h) _=z4 R (k+1) g _-z4 R (k+1) h _ from λ g h=> by
   rw[sEN,zc,show -h=(-1:R)•h by simp,zZ];ring];ring
 rw[hdiff_ab];refine sA _ ?_ ?_
 · let δ₁:=z5 R k M (zC K1ᶜ θ)
   have hδ1K2:δ₁∈z6 R (k+1) M K2ᶜ:=λ J hσ=>hδ1 J (hσ.trans (cCm hKK));have hδ1L2:δ₁∈z6 R (k+1) M L2ᶜ:=λ J hσ=>hδ1B J (hσ.trans (cCm hLL));let f₁:=xE (R:=R) K1ᶜ L1ᶜ hK1.isClosed.isOpen_compl hL1.isClosed.isOpen_compl;let f₂:=xE (R:=R) K2ᶜ L2ᶜ hK2.isClosed.isOpen_compl hL2.isClosed.isOpen_compl;let D2:=yG (R:=R) K2ᶜ L2ᶜ hK2.isClosed.isOpen_compl hL2.isClosed.isOpen_compl;let g₁:SS (k+1) M->R:=λ J=>z4 R (k+1) δ₁ (f₁ (k+1) (sG J))
   have kg:∀ c:SC R (k+1) M,z4 R (k+1) g₁ c=z4 R (k+1) δ₁ (f₁ (k+1) c):=λ c=> by
    induction c using fIL with
    | zero=>simp
    | add _ _ ha hb=>rw[yM,mA1,yM,ha,hb]
    | single d r=>rw[show Finsupp.single d r=r•sG d by ext;simp[sG,Finsupp.single_apply],y0,mS1,y0,zk]
   have hg1_mem:g₁∈z6 R (k+1) M (K2∩L2)ᶜ:=λ J hσ=> by
    have hsub:sG (R:=R) J∈sc R (k+1) M (K1ᶜ∪L1ᶜ):=
     sSp ⟨J,(by rwa [← Set.compl_inter]:range J⊆K2ᶜ∪L2ᶜ).trans
      (uSU (cCm hKK) (cCm hLL)),rfl⟩
    obtain ⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp (x2 K1ᶜ L1ᶜ _ _ (k+1) hsub);change z4 R (k+1) δ₁ (f₁ (k+1) (sG J))=0;rw[<- hab,yM,yh hδ1 ha,yh hδ1B hb,aZ]
   have hg1_cob:z5 R (k+1) M g₁=0:=funext λ J=> by
    rw[<- zk (z5 R (k+1) M g₁) J,← y7,kg,← yv,y7,show z5 R (k+1) M δ₁=0 from
     lF (zf R k M) _,xV,Pi.zero_apply]
   have hg1_eq_δ1:∀ c:SC R (k+1) M,c∈sc R (k+1) M K2ᶜ⊔sc R (k+1) M L2ᶜ ->
    z4 R (k+1) g₁ c=z4 R (k+1) δ₁ c:=λ c hc=> by
    have hsm:∀ {P Q:Set M},P⊆Q->sc R (k+1) M P<=sc R (k+1) M Q:=
     λ hPQ=>sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,hσ.trans hPQ,rfl⟩)
    obtain ⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp hc
    rw[<- hab,yM,yM,kg,kg,
     yg K1ᶜ L1ᶜ _ _ (k+1) (Or.inl (hsm (cCm hKK) ha)),
     yg K1ᶜ L1ᶜ _ _ (k+1) (Or.inr (hsm (cCm hLL) hb))]
   let D1:=yG (R:=R) K1ᶜ L1ᶜ hK1.isClosed.isOpen_compl hL1.isClosed.isOpen_compl
   refine ⟨λ J=>z4 R (k+1) g₁ (D2 k (sG J))-z4 R (k+1) δ₁ (D1 k (f₂ k (sG J))),
    λ J hσ=> by
     have hs2:range J⊆K2ᶜ∪L2ᶜ:= by rwa [← Set.compl_inter]
     have hmem1:D2 k (sG J)∈sc R (k+1) M (K2∩L2)ᶜ:= by rw[Set.compl_inter];exact wQ K2ᶜ L2ᶜ hK2.isClosed.isOpen_compl hL2.isClosed.isOpen_compl k (sSp ⟨J,hs2,rfl⟩)
     have h1:=yh hg1_mem hmem1
     have h2:D1 k (f₂ k (sG J))=0:= by
      have hsm:∀ {P Q:Set M},P⊆Q->sc R k M P<=sc R k M Q:=
       λ hPQ=>sMn (λ x hx=> by obtain ⟨d,hτ,rfl⟩:=hx;exact ⟨d,hτ.trans hPQ,rfl⟩)
      obtain ⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp (x2 (R:=R) K2ᶜ L2ᶜ hK2.isClosed.isOpen_compl hL2.isClosed.isOpen_compl k (sSp ⟨J,hs2,rfl⟩))
      rw[<- hab,mA1,yC K1ᶜ L1ᶜ _ _ k (Or.inl (hsm (cCm hKK) ha)),
       yC K1ᶜ L1ᶜ _ _ k (Or.inr (hsm (cCm hLL) hb)),aZ]
     change z4 R (k+1) g₁ (D2 k (sG J))-z4 R (k+1) δ₁ (D1 k (f₂ k (sG J)))=0
     rw[show D2 k (sG J)=yG K2ᶜ L2ᶜ hK2.isClosed.isOpen_compl hL2.isClosed.isOpen_compl k (sG J) from rfl,h1,h2,show z4 R (k+1) δ₁ 0=0 from by simp[z4],sZ0],
    funext λ J=> by
     rw[<- zk (z5 R k M _) J,← y7]
     change z4 R k (λ d=>z4 R (k+1) g₁ (D2 k (sG d))-z4 R (k+1) δ₁ (D1 k (f₂ k (sG d)))) (sB R k M (sG J)) =
      z4 R (k+1) δ₁ (f₁ (k+1) (sG J))-z4 R (k+1) δ₁ (f₂ (k+1) (sG J))
     have kS:∀ (F:SC R k M →ₗ[R] SC R (k+1) M) (h:SS (k+1) M->R),
      z4 R k (λ d=>z4 R (k+1) h (F (sG d))) (sB R k M (sG J)) =
      z4 R (k+1) h (F (sB R k M (sG J))):=λ F h=> by
      rw[sBg,zl,mSm,zl]
      exact fC rfl λ i _=> by rw[y0,mS1,y0,zk]
     have hsub_l:z4 R k (λ d=>z4 R (k+1) g₁ (D2 k (sG d))-z4 R (k+1) δ₁ (D1 k (f₂ k (sG d)))) (sB R k M (sG J)) =
      z4 R (k+1) g₁ (D2 k (sB R k M (sG J)))-z4 R (k+1) δ₁ (D1 k (f₂ k (sB R k M (sG J)))):= by
      have hsub:=show (λ d=>z4 R (k+1) g₁ (D2 k (sG d))-z4 R (k+1) δ₁ (D1 k (f₂ k (sG d)))) =
       (λ d=>z4 R (k+1) g₁ (D2 k (sG d)))-(λ d=>z4 R (k+1) δ₁ (D1 k (f₂ k (sG d)))) from rfl
      have hadd_e:∀ (u v:SS k M->R) (c:SC R k M),z4 R k (u-v) c=z4 R k u c-z4 R k v c:=λ u v c=> by
       rw[show u-v=u+(-1:R)•v by ext;simp[sub_eq_add_neg],zc,zZ];ring
      rw[hsub,hadd_e,kS (D2 k) g₁]
      change z4 R (k+1) g₁ (D2 k (sB R k M (sG J))) -
       z4 R k (λ d=>z4 R (k+1) δ₁ ((D1 k).comp (f₂ k) (sG d))) (sB R k M (sG J))=_
      rw[kS ((D1 k).comp (f₂ k)) δ₁];rfl
     rw[hsub_l,show f₂ k (sB R k M (sG J))=sB R k M (f₂ (k+1) (sG J)) from (yv K2ᶜ L2ᶜ hK2.isClosed.isOpen_compl hL2.isClosed.isOpen_compl k (sG J)).symm]
     have h1:z4 R (k+1) g₁ (D2 k (sB R k M (sG J))) =
      z4 R (k+1) g₁ (sG J)-z4 R (k+1) g₁ (f₂ (k+1) (sG J)):= by
      have hf2:=show f₂ (k+1) (sG J)=sG J-sB R (k+1) M (D2 (k+1) (sG J))-D2 k (sB R k M (sG J)) from rfl;rw[hf2,yP,yP,y7,hg1_cob,xV,sZ0];ring
     have h2:z4 R (k+1) δ₁ (D1 k (sB R k M (f₂ (k+1) (sG J)))) =
      z4 R (k+1) δ₁ (f₂ (k+1) (sG J))-z4 R (k+1) δ₁ (f₁ (k+1) (f₂ (k+1) (sG J))):= by
      have hf1:=show f₁ (k+1) (f₂ (k+1) (sG J))=f₂ (k+1) (sG J)-sB R (k+1) M (D1 (k+1) (f₂ (k+1) (sG J)))-D1 k (sB R k M (f₂ (k+1) (sG J))) from rfl;rw[hf1,yP,yP,y7,show z5 R (k+1) M δ₁=0 from lF (zf R k M) _,xV,sZ0];ring
     rw[h1,h2,kg (sG J),kg (f₂ (k+1) (sG J))];ring⟩
 · refine ⟨λ J=>z4 R k (zC K1ᶜ θ - zC K2ᶜ θ)
    (xE (R:=R) K2ᶜ L2ᶜ hK2.isClosed.isOpen_compl hL2.isClosed.isOpen_compl k (sG J)),
    λ J hσ=> by
     have hfm:=x2 (R:=R) K2ᶜ L2ᶜ hK2.isClosed.isOpen_compl hL2.isClosed.isOpen_compl k
      (sSp ⟨J,by rwa [← Set.compl_inter],rfl⟩)
     obtain ⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp hfm;change z4 R k (zC K1ᶜ θ - zC K2ᶜ θ) (xE K2ᶜ L2ᶜ _ _ k (sG J))=0
     rw[<- hab,yM,yh hη.1 ha,yh hη.2 hb,aZ],
    funext λ J=> by
     rw[<- zk (z5 R k M _) J,← y7]
     have kS:∀ (F:SC R k M →ₗ[R] SC R k M) (h:SS k M->R),
      z4 R k (λ d=>z4 R k h (F (sG d))) (sB R k M (sG J)) =
      z4 R k h (F (sB R k M (sG J))):=λ F h=> by
      rw[sBg,zl,mSm,zl]
      exact fC rfl λ i _=> by rw[y0,mS1,y0,zk]
     rw[kS (xE K2ᶜ L2ᶜ _ _ k) (zC K1ᶜ θ - zC K2ᶜ θ),<- yv,y7]⟩
section S11MV2
section S11MV2a
variable {R:Type*}[CR R]{M:Type*}[TS M][T2Space M][CS E4 M]
omit [CS E4 M] in
lemma wu (K L:Set M) (hK:IC K) (hL:IC L) {k:ℕ} (θ₁ θ₂:SS k M->R) :
 z9 K L hK hL (θ₁+θ₂)=z9 K L hK hL θ₁+z9 K L hK hL θ₂:= by
 ext J;dsimp[z9]
 have hs:zC Kᶜ (θ₁+θ₂)=zC Kᶜ θ₁+zC Kᶜ θ₂:= by ext a;dsimp[zC];split_ifs <;> simp
 rw[hs,mA1,zc]
omit [CS E4 M] in
lemma wM (K L:Set M) (hK:IC K) (hL:IC L) {k:ℕ} (r:R) (θ:SS k M->R) :
 z9 K L hK hL (r•θ)=r•z9 K L hK hL θ:= by
 ext J;dsimp[z9]
 have hs:zC Kᶜ (r•θ)=r•zC Kᶜ θ:= by ext a;dsimp[zC];split_ifs <;> simp
 rw[hs,mS1,zZ]
omit [CS E4 M] in
lemma uM (K L:Set M) (hK:IC K) (hL:IC L) {k:ℕ}{θ:SS k M->R}
 (hθ:θ∈xF R k M (K∪L)ᶜ):z9 K L hK hL θ∈xF R (k+1) M (K∩L)ᶜ:= by
 cases k with
 | zero=>
  have h0:θ=0:=hθ;subst h0
  have:z9 K L hK hL (0:SS 0 M->R)=0:= by
   ext J;dsimp[z9]
   have:zC Kᶜ (0:SS 0 M->R)=0:= by ext c;dsimp[zC];split_ifs <;> rfl
   rw[this,mZ,xV]
  rw[this];exact sZ _
 | succ k=>
  obtain ⟨ω,hω,rfl⟩:=hθ
  have hω':ω∈z6 R k M (Kᶜ∩Lᶜ):= by rwa [← Set.compl_union]
  let η:=zC Kᶜ (z5 R k M ω)-z5 R k M (zC Kᶜ ω)
  have hηA:η∈z6 R (k+1) M Kᶜ:=λ J hσ=> by
   change zC Kᶜ _ J-z5 R k M (zC Kᶜ ω) J=0;rw[zr Kᶜ _ J hσ,zE (zr Kᶜ ω) J hσ,sSf]
  have hηB:η∈z6 R (k+1) M Lᶜ:=λ J hσ=> by
   have heq:η=zT Kᶜ (z5 R k M ω)-z5 R k M (zT Kᶜ ω):= by
    ext c
    have h1:zC Kᶜ (z5 R k M ω) c-zT Kᶜ (z5 R k M ω) c=z5 R k M ω c:=
     cSA (zd Kᶜ (z5 R k M ω)) c
    have h2:z5 R k M (zC Kᶜ ω) c-z5 R k M (zT Kᶜ ω) c=z5 R k M ω c:= by
     have:=cSA (cA (z5 R k M) (zd Kᶜ ω)) c;rwa [mSb] at this
    change zC Kᶜ (z5 R k M ω) c-z5 R k M (zC Kᶜ ω) c =
     zT Kᶜ (z5 R k M ω) c-z5 R k M (zT Kᶜ ω) c
    exact sub_eq_zero.mp (by rw[show zC Kᶜ (z5 R k M ω) c-z5 R k M (zC Kᶜ ω) c -
     (zT Kᶜ (z5 R k M ω) c-z5 R k M (zT Kᶜ ω) c) =
     (zC Kᶜ (z5 R k M ω) c-zT Kᶜ (z5 R k M ω) c) -
     (z5 R k M (zC Kᶜ ω) c-z5 R k M (zT Kᶜ ω) c) by abel,h1,h2,sSf])
   rw[heq];change zT Kᶜ _ J-z5 R k M (zT Kᶜ ω) J=0
   rw[zm Kᶜ Lᶜ (zE hω') J hσ,
    zE (zm Kᶜ Lᶜ hω') J hσ,sSf]
  refine ⟨λ J=>z4 R (k+1) η
   (xE (R:=R) Kᶜ Lᶜ hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl (k+1) (sG J)),
   λ J hσ=> by
    obtain ⟨a,ha,b,hb,hab⟩:=Submodule.mem_sup.mp (x2 Kᶜ Lᶜ _ _ (k+1)
     (sSp ⟨J,by rwa [← Set.compl_inter],rfl⟩:sG (R:=R) J∈sc R (k+1) M (Kᶜ∪Lᶜ)))
    change z4 R (k+1) η (xE Kᶜ Lᶜ _ _ (k+1) (sG J))=0
    rw[<- hab,yM,yh hηA ha,yh hηB hb,aZ],
   funext λ J=> by
    rw[<- zk (z5 R (k+1) M _) J,← y7]
    have kS:z4 R (k+1) (λ c=>z4 R (k+1) η (xE Kᶜ Lᶜ hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl (k+1) (sG c))) (sB R (k+1) M (sG J)) =
     z4 R (k+1) η (xE Kᶜ Lᶜ hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl (k+1) (sB R (k+1) M (sG J))):= by
     rw[sBg,zl,mSm,zl];exact fC rfl λ i _=> by rw[y0,mS1,y0,zk]
    rw[kS,<- yv,y7];dsimp[z9,η]
    rw[mSb,show z5 R (k+1) M (z5 R k M (zC Kᶜ ω))=0 from
     lF (zf R k M) _,sZ0]⟩
end S11MV2a
section S11MV2b
variable {M:Type*}[TS M][T2Space M][CS E4 M]
def y5 (R:Type*)[CR R] (k:ℕ) (U V:Set M) :
 y8 R k (U∩V) →ₗ[R] y8 R k U × y8 R k V:=
 LinearMap.prod (zi iL) (-zi iR)
def xm (R:Type*)[CR R] (k:ℕ) (U V:Set M) :
 y8 R k U × y8 R k V →ₗ[R] y8 R k (U∪V):=
 (zi uL).coprod (zi uR)
def uN (R:Type*)[CR R] (k:ℕ) {U V:Set M}
 (hU:Ip U) (hV:Ip V):y8 R k (U∪V) →ₗ[R] y8 R (k+1) (U∩V):= by
 have gv:∀ (a b:HcR R k (U∪V)) (K1 L1 K2 L2:Set M)
  (hK1:IC K1) (hL1:IC L1) (hK1U:K1⊆U) (qz:L1⊆V) (h1:a.K=K1∪L1)
  (hK2:IC K2) (hL2:IC L2) (hK2U:K2⊆U) (qy:L2⊆V) (h2:b.K=K2∪L2),
  wg R k (U∪V) a b ->
  (mk'' ⟨K1∩L1,hK1.inter_right hL1.isClosed,iSI hK1U qz,
   z9 K1 L1 hK1 hL1 a.φ,yz K1 L1 hK1 hL1 a.φ (h1 ▸ a.hφ)⟩:y8 R (k+1) (U∩V)) =
  mk'' ⟨K2∩L2,hK2.inter_right hL2.isClosed,iSI hK2U qy,
   z9 K2 L2 hK2 hL2 b.φ,yz K2 L2 hK2 hL2 b.φ (h2 ▸ b.hφ)⟩:= by
  intro a b K1 L1 K2 L2 hK1 hL1 hK1U qz h1 hK2 hL2 hK2U qy h2 ⟨N,hNc,hNUV,haN,hbN,hm⟩;obtain ⟨KN,LN,hKNc,hLNc,hKNU,hLNV,hNeq⟩:=zH hU hV hNc hNUV;let K:=K1∪K2∪KN;let L:=L1∪L2∪LN;have hKc:IC K:=(hK1.union hK2).union hKNc;have hLc:IC L:=(hL1.union hL2).union hLNc;have hKL:K∩L⊆U∩V:=iSI
   (uS (uS hK1U hK2U) hKNU) (uS (uS qz qy) hLNV)
  have hNKL:N⊆K∪L:= by rw[hNeq];exact uSU uR uR
  refine qSd ⟨K∩L,hKc.inter_right hLc.isClosed,hKL,
   iSI (subset_union_left.trans uL) (subset_union_left.trans uL),
   iSI (subset_union_right.trans uL) (subset_union_right.trans uL),?_⟩
  have hm':a.φ - b.φ∈xF R k M (K∪L)ᶜ:=xo (cCm hNKL) hm;have hstep1:=yH hK1 hL1 hKc hLc (subset_union_left.trans uL)
   (subset_union_left.trans uL) a.φ (h1 ▸ a.hφ)
  have hstep2:=yH hK2 hL2 hKc hLc (subset_union_right.trans uL)
   (subset_union_right.trans uL) b.φ (h2 ▸ b.hφ)
  have hstep3:z9 K L hKc hLc a.φ - z9 K L hKc hLc b.φ∈xF R (k+1) M (K∩L)ᶜ:= by
   rw[show z9 K L hKc hLc a.φ - z9 K L hKc hLc b.φ=z9 K L hKc hLc (a.φ - b.φ) by
    rw[sEN,sEN,wu,show -b.φ=(-1:R)•b.φ by simp,wM];simp]
   exact uM K L hKc hLc hm'
  have hst:=sA _ (sSb _ hstep1 hstep2) hstep3
  have jA:(z9 K1 L1 hK1 hL1 a.φ - z9 K L hKc hLc a.φ) -
   (z9 K2 L2 hK2 hL2 b.φ - z9 K L hKc hLc b.φ) +
   (z9 K L hKc hLc a.φ - z9 K L hKc hLc b.φ) =
   z9 K1 L1 hK1 hL1 a.φ - z9 K2 L2 hK2 hL2 b.φ:= by abel
  rw[jA] at hst;exact hst
 let f (a:HcR R k (U∪V)):y8 R (k+1) (U∩V):=
  let h:=zH hU hV a.hK a.hKU;let K:=cc h;let L:=cc (zP h);let hs:=zP (zP h)
  mk'' ⟨K∩L,hs.1.inter_right hs.2.1.isClosed,iSI hs.2.2.1 hs.2.2.2.1,
   z9 K L hs.1 hs.2.1 a.φ,yz K L hs.1 hs.2.1 a.φ (hs.2.2.2.2 ▸ a.hφ)⟩
 let tf:y8 R k (U∪V)->y8 R (k+1) (U∩V):=Quotient.lift f λ a b hab=>
  let ha:=zP (zP (zH hU hV a.hK a.hKU));let hb:=zP (zP (zH hU hV b.hK b.hKU))
  gv a b _ _ _ _ ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 hab
 exact
  { toFun:=tf
    map_add':=λ x y=>inductionOn₂' x y λ a b=> by
     have ha:=zP (zP (zH hU hV a.hK a.hKU));have hb:=zP (zP (zH hU hV b.hK b.hKU));let Ka:=cc (zH hU hV a.hK a.hKU);let La:=cc (zP (zH hU hV a.hK a.hKU));let Kb:=cc (zH hU hV b.hK b.hKU);let Lb:=cc (zP (zH hU hV b.hK b.hKU))
     have qD:a.K∪b.K=(Ka∪Kb)∪(La∪Lb):= by rw[ha.2.2.2.2,hb.2.2.2.2];ext z;simp only[Set.mem_union];tauto
     have h1:=gv ⟨a.K∪b.K,a.hK.union b.hK,uS a.hKU b.hKU,a.φ+b.φ,vU a b⟩
      ⟨a.K∪b.K,a.hK.union b.hK,uS a.hKU b.hKU,a.φ+b.φ,vU a b⟩
      (cc (zH hU hV (a.hK.union b.hK) (uS a.hKU b.hKU)))
      (cc (zP (zH hU hV (a.hK.union b.hK) (uS a.hKU b.hKU))))
      (Ka∪Kb) (La∪Lb)
      (zP (zP (zH hU hV (a.hK.union b.hK) (uS a.hKU b.hKU)))).1
      (zP (zP (zH hU hV (a.hK.union b.hK) (uS a.hKU b.hKU)))).2.1
      (zP (zP (zH hU hV (a.hK.union b.hK) (uS a.hKU b.hKU)))).2.2.1
      (zP (zP (zH hU hV (a.hK.union b.hK) (uS a.hKU b.hKU)))).2.2.2.1
      (zP (zP (zH hU hV (a.hK.union b.hK) (uS a.hKU b.hKU)))).2.2.2.2
      (ha.1.union hb.1) (ha.2.1.union hb.2.1)
      (uS ha.2.2.1 hb.2.2.1) (uS ha.2.2.2.1 hb.2.2.2.1) qD ((wg R k (U∪V)).refl _)
     change f ⟨a.K∪b.K,_,_,a.φ+b.φ,_⟩=f a+f b
     rw[show f ⟨a.K∪b.K,_,_,a.φ+b.φ,_⟩=Quotient.mk (wg R (k+1) (U∩V)) ⟨(Ka∪Kb)∩(La∪Lb),(ha.1.union hb.1).inter_right (ha.2.1.union hb.2.1).isClosed,
      iSI (uS ha.2.2.1 hb.2.2.1) (uS ha.2.2.2.1 hb.2.2.2.1),
      z9 (Ka∪Kb) (La∪Lb) (ha.1.union hb.1) (ha.2.1.union hb.2.1) (a.φ+b.φ),
      yz (Ka∪Kb) (La∪Lb) (ha.1.union hb.1) (ha.2.1.union hb.2.1) (a.φ+b.φ) (qD ▸ vU a b)⟩ from h1]
     refine qSd ⟨(Ka∪Kb)∩(La∪Lb),(ha.1.union hb.1).inter_right (ha.2.1.union hb.2.1).isClosed,
      iSI (uS ha.2.2.1 hb.2.2.1) (uS ha.2.2.2.1 hb.2.2.2.1),sRf,
      uS (iSI uL uL) (iSI uR uR),?_⟩
     dsimp only;rw[wu];have hia:=yH ha.1 ha.2.1 (ha.1.union hb.1) (ha.2.1.union hb.2.1) uL uL a.φ (ha.2.2.2.2 ▸ a.hφ);have hib:=yH hb.1 hb.2.1 (ha.1.union hb.1) (ha.2.1.union hb.2.1) uR uR b.φ (hb.2.2.2.2 ▸ b.hφ);have qt:=sA (xF R (k+1) M ((Ka∪Kb)∩(La∪Lb))ᶜ) hia hib
     rw[show (z9 (Ka∪Kb) (La∪Lb) (ha.1.union hb.1) (ha.2.1.union hb.2.1) a.φ +
      z9 (Ka∪Kb) (La∪Lb) (ha.1.union hb.1) (ha.2.1.union hb.2.1) b.φ) -
      (z9 Ka La ha.1 ha.2.1 a.φ+z9 Kb Lb hb.1 hb.2.1 b.φ) =
      -((z9 Ka La ha.1 ha.2.1 a.φ - z9 (Ka∪Kb) (La∪Lb) (ha.1.union hb.1) (ha.2.1.union hb.2.1) a.φ) +
       (z9 Kb Lb hb.1 hb.2.1 b.φ - z9 (Ka∪Kb) (La∪Lb) (ha.1.union hb.1) (ha.2.1.union hb.2.1) b.φ)) by abel]
     exact sN _ qt
    map_smul':=λ r x=>inductionOn' x λ a=> by
     have ha:=zP (zP (zH hU hV a.hK a.hKU));let Ka:=cc (zH hU hV a.hK a.hKU);let La:=cc (zP (zH hU hV a.hK a.hKU));change f ⟨a.K,a.hK,a.hKU,r•a.φ,sSm _ r a.hφ⟩=r•f a;have h1:=gv ⟨a.K,a.hK,a.hKU,r•a.φ,sSm _ r a.hφ⟩ ⟨a.K,a.hK,a.hKU,r•a.φ,sSm _ r a.hφ⟩
      Ka La Ka La ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 ha.2.2.2.2 ((wg R k (U∪V)).refl _)
     exact h1.trans (by dsimp[f];exact qSd ⟨Ka∩La,ha.1.inter_right ha.2.1.isClosed,
      iSI ha.2.2.1 ha.2.2.2.1,sRf,sRf,by dsimp only;rw[wM,sSf];exact sZ _⟩) }
end S11MV2b
section S11MV2c
variable {R:Type*}[CR R]{M:Type*}[TS M][T2Space M][CS E4 M]
lemma wh (k:ℕ) {U V K L:Set M} (hU:Ip U) (hV:Ip V)
 (hK:IC K) (hL:IC L) (hKU:K⊆U) (hLV:L⊆V)
 (θ:SS k M->R) (hθ:θ∈yB R k M (K∪L)ᶜ) :
 uN R k hU hV (yL (K∪L) (hK.union hL) (uSU hKU hLV) (zD ⟨θ,hθ⟩)) =
 yL (K∩L) (hK.inter_right hL.isClosed) (iSI hKU hLV) (zD ⟨z9 K L hK hL θ,yz K L hK hL θ hθ⟩):= by
 let a:HcR R k (U∪V):=⟨K∪L,hK.union hL,uSU hKU hLV,θ,hθ⟩;have ha:=zP (zP (zH hU hV a.hK a.hKU));let Ka:=cc (zH hU hV a.hK a.hKU);let La:=cc (zP (zH hU hV a.hK a.hKU))
 change Quotient.mk (wg R (k+1) (U∩V)) ⟨Ka∩La,_,_,z9 Ka La ha.1 ha.2.1 θ,_⟩ =
  Quotient.mk (wg R (k+1) (U∩V)) ⟨K∩L,_,_,z9 K L hK hL θ,_⟩
 let K':=Ka∪K;let L':=La∪L
 refine qSd ⟨K'∩L',(ha.1.union hK).inter_right (ha.2.1.union hL).isClosed,
  iSI (uS ha.2.2.1 hKU) (uS ha.2.2.2.1 hLV),
  iSI uL uL,
  iSI uR uR,?_⟩
 have h1:=yH ha.1 ha.2.1 (ha.1.union hK) (ha.2.1.union hL) uL uL θ (ha.2.2.2.2 ▸ hθ);have h2:=yH hK hL (ha.1.union hK) (ha.2.1.union hL) uR uR θ hθ;change z9 Ka La ha.1 ha.2.1 θ - z9 K L hK hL θ∈xF R (k+1) M (K'∩L')ᶜ;have hsub:=sSb (xF R (k+1) M (K'∩L')ᶜ) h1 h2
 rwa [sub_sub_sub_cancel_right] at hsub
omit [T2Space M][CS E4 M] in
lemma xv (k:ℕ) (U V:Set M) (x:y8 R k (U∩V)) :
 xm R k U V (y5 R k U V x)=0:= by
 change zi uL (zi iL x) +
  zi uR (-zi iR x)=0
 rw[map_neg,yu,yu,sAN]
end S11MV2c
end S11MV2
section S11MV3
variable {R:Type*}[CR R]{M:Type*}[TS M][T2Space M][CS E4 M]
omit [CS E4 M] in
lemma w8 {K L:Set M} (hK:IC K) (hL:IC L) {k:ℕ}
 {S:Set M} (hSD:∀ (c:SC R (k-1) M),c∈sc R (k-1) M S->yG (R:=R) Kᶜ Lᶜ hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl (k-1) c=0)
 (η:SS k M->R) (hη:η∈yB R k M S) :
 (λ J=>z4 R k η (xE Kᶜ Lᶜ hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl k (sG J))) - η∈xF R k M S:= by
 let D:=yG (R:=R) Kᶜ Lᶜ hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl
 cases k with
 | zero=>
  have h0:(λ J=>z4 R 0 η (xE Kᶜ Lᶜ hK.isClosed.isOpen_compl hL.isClosed.isOpen_compl 0 (sG J))) - η=0:= by
   funext J;change z4 R 0 η (sG J) - η J=0;rw[zk,sSf]
  rw[h0];exact sZ _
 | succ k=>
  refine ⟨λ J=>-z4 R (k+1) η (D k (sG J)),
   λ J hσ=>neg_eq_zero.mpr (by
    have h0:D k (sG J)=0:=hSD (sG J) (sSp ⟨J,hσ,rfl⟩)
    rw[h0];simp[z4]),
   funext λ J=> by
    rw[<- zk (z5 R k M _) J,← y7]
    change z4 R k (λ a=>-z4 R (k+1) η (D k (sG a))) (sB R k M (sG J)) =
     z4 R (k+1) η (xE Kᶜ Lᶜ _ _ (k+1) (sG J)) - η J
    have hf:xE Kᶜ Lᶜ _ _ (k+1) (sG J)=sG J-sB R (k+1) M (D (k+1) (sG J))-D k (sB R k M (sG J)):=rfl
    rw[hf,yP,yP,zk,y7 η,show z5 R (k+1) M η=0 from hη.2,xV,sZ0,
     sBg,zl,mSm,zl]
    rw[show η J - ∑ i:Fin (k+2),z4 R (k+1) η (D k ((-1:R) ^ i.1•sG (z8 i J))) - η J =
     -∑ i:Fin (k+2),z4 R (k+1) η (D k ((-1:R) ^ i.1•sG (z8 i J))) by ring,<- Finset.sum_neg_distrib]
    have:∀ i:Fin (k+2),z4 R k (λ a=>-z4 R (k+1) η (D k (sG a))) ((-1:R) ^ i.1•sG (z8 i J)) =
     -z4 R (k+1) η (D k ((-1:R) ^ i.1•sG (z8 i J))):=λ i=> by rw[y0,zk,mS1,y0];ring
    exact fC rfl λ i _=>this i⟩
omit [T2Space M][CS E4 M] in
lemma vo {U V:Set M} (z:y8 R 0 (U∩V)) (hz:y5 R 0 U V z=0):z=0:= by
 refine inductionOn' z (λ a ha=>?_) hz
 obtain ⟨_,_,_,_,_,hm⟩:=Quotient.exact (cA Prod.fst ha:zi iL _=0)
 have h0:a.φ=0:= by simpa [xF] using hm
 exact qSd ⟨a.K,a.hK,a.hKU,sRf,empty_subset _,by rw[h0,sSf];exact sZ _⟩
lemma xl (k:ℕ) {U V:Set M} (hU:Ip U) (hV:Ip V)
 (z:y8 R (k+1) (U∩V)) (hz:y5 R (k+1) U V z=0) :
 ∃ w:y8 R k (U∪V),uN R k hU hV w=z:= by
 refine inductionOn' z (λ a ha=>?_) hz
 obtain ⟨N₁,hN1,qv,haN1,_,hm1⟩:=Quotient.exact (cA Prod.fst ha:zi iL _=0)
 obtain ⟨N2,hN2,qu,haN2,_,hm2⟩:=Quotient.exact (show zi iR _=0 by
  have:=cA Prod.snd ha;simpa [y5] using this)
 obtain ⟨ω₁,hω1,h1eq⟩:=(by simpa using hm1:a.φ∈xF R (k+1) M N₁ᶜ)
 obtain ⟨ω₂,hω2,h2eq⟩:=(by simpa using hm2:a.φ∈xF R (k+1) M N2ᶜ)
 let θ:=ω₁ - ω₂
 have hθm:θ∈yB R k M (N₁∪N2)ᶜ:=
  ⟨λ J hσ=> by
   change ω₁ J - ω₂ J=0
   rw[hω1 J (hσ.trans (cCm uL)),
    hω2 J (hσ.trans (cCm uR)),sSf],
   by change z5 R k M (ω₁ - ω₂)=0;rw[mSb,h1eq,h2eq,sSf]⟩
 refine ⟨yL (N₁∪N2) (hN1.union hN2) (uSU qv qu) (zD ⟨θ,hθm⟩),?_⟩
 rw[wh k hU hV hN1 hN2 qv qu θ hθm]
 refine qSd ⟨N₁∩N2,hN1.inter_right hN2.isClosed,iSI qv qu,
  sRf,subset_inter haN1 haN2,?_⟩
 let η:=zC N₁ᶜ θ - ω₁
 have hηA:η∈z6 R k M N₁ᶜ:=λ J hσ=> by
  change zC N₁ᶜ θ J - ω₁ J=0;rw[zr N₁ᶜ θ J hσ,hω1 J hσ,sSf]
 have hηB:η∈z6 R k M N2ᶜ:=λ J hσ=> by
  have hθ':θ∈z6 R k M (N₁ᶜ∩N2ᶜ):=λ J hσ=>hθm.1 J (by rwa [Set.compl_union])
  have heq:η=zT N₁ᶜ θ - ω₂:= by
   ext b;have h1:zC N₁ᶜ θ b-zT N₁ᶜ θ b=ω₁ b - ω₂ b:=cSA (zd N₁ᶜ θ) b;change zC N₁ᶜ θ b - ω₁ b=zT N₁ᶜ θ b - ω₂ b
   exact sub_eq_zero.mp (by rw[show zC N₁ᶜ θ b - ω₁ b-(zT N₁ᶜ θ b - ω₂ b) =
    (zC N₁ᶜ θ b-zT N₁ᶜ θ b)-(ω₁ b - ω₂ b) by abel,h1,sSf])
  rw[heq];change zT N₁ᶜ θ J - ω₂ J=0;rw[zm N₁ᶜ N2ᶜ hθ' J hσ,hω2 J hσ,sSf]
 let f:=xE (R:=R) N₁ᶜ N2ᶜ hN1.isClosed.isOpen_compl hN2.isClosed.isOpen_compl;have hd1:z9 N₁ N2 hN1 hN2 θ - (λ J=>z4 R (k+1) a.φ (f (k+1) (sG J))) ∈
  xF R (k+1) M (N₁∩N2)ᶜ:=
  ⟨λ J=>z4 R k η (f k (sG J)),
   λ J hσ=> by
    obtain ⟨u,hu,v,hv,huv⟩:=Submodule.mem_sup.mp (x2 (R:=R) N₁ᶜ N2ᶜ hN1.isClosed.isOpen_compl hN2.isClosed.isOpen_compl k (sSp ⟨J,by rwa [← Set.compl_inter],rfl⟩))
    change z4 R k η (xE (R:=R) N₁ᶜ N2ᶜ hN1.isClosed.isOpen_compl hN2.isClosed.isOpen_compl k (sG J))=0
    rw[<- huv,yM,yh hηA hu,yh hηB hv,aZ],
   funext λ J=> by
    rw[<- zk (z5 R k M _) J,← y7];change z4 R k (λ b=>z4 R k η (f k (sG b))) (sB R k M (sG J))=_
    rw[sBg,zl,show ∑ i:Fin (k+2),_=z4 R k η (f k (sB R k M (sG J))) from by
     rw[sBg,mSm,zl];exact fC rfl λ i _=> by rw[y0,mS1,y0,zk]]
    rw[<- yv,y7];dsimp[z9,η]
    have gI:∀ (u v:SS (k+1) M->R) (c:SC R (k+1) M),z4 R (k+1) (u-v) c=z4 R (k+1) u c-z4 R (k+1) v c:=λ u v c=> by
     rw[sEN,zc,show -v=(-1:R)•v by simp,zZ];ring
    rw[mSb,h1eq,gI]⟩
 have haKL:a.φ∈yB R (k+1) M (N₁∩N2)ᶜ:=xf (cCm (subset_inter haN1 haN2)) a.hφ
 have hd2:(λ J=>z4 R (k+1) a.φ (f (k+1) (sG J)))-a.φ∈xF R (k+1) M (N₁∩N2)ᶜ:=
  let D:=yG (R:=R) N₁ᶜ N2ᶜ hN1.isClosed.isOpen_compl hN2.isClosed.isOpen_compl
  ⟨λ J=>-z4 R (k+1) a.φ (D k (sG J)),
   λ J hσ=>neg_eq_zero.mpr (yh haKL.1 (by rw[Set.compl_inter];exact wQ N₁ᶜ N2ᶜ hN1.isClosed.isOpen_compl hN2.isClosed.isOpen_compl k (sSp ⟨J,by rwa [← Set.compl_inter],rfl⟩))),
   funext λ J=> by
    rw[<- zk (z5 R k M _) J,← y7]
    change z4 R k (λ b=>-z4 R (k+1) a.φ (D k (sG b))) (sB R k M (sG J)) =
     z4 R (k+1) a.φ (f (k+1) (sG J))-a.φ J
    have hf:f (k+1) (sG J)=sG J-sB R (k+1) M (D (k+1) (sG J))-D k (sB R k M (sG J)):=rfl
    rw[hf,yP,yP,zk,y7 a.φ,show z5 R (k+1) M a.φ=0 from haKL.2,xV,sZ0,
     sBg,zl,mSm,zl]
    rw[show a.φ J - ∑ i:Fin (k+2),z4 R (k+1) a.φ (D k ((-1:R) ^ i.1•sG (z8 i J)))-a.φ J =
     -∑ i:Fin (k+2),z4 R (k+1) a.φ (D k ((-1:R) ^ i.1•sG (z8 i J))) by ring,<- Finset.sum_neg_distrib]
    have:∀ i:Fin (k+2),z4 R k (λ b=>-z4 R (k+1) a.φ (D k (sG b))) ((-1:R) ^ i.1•sG (z8 i J)) =
     -z4 R (k+1) a.φ (D k ((-1:R) ^ i.1•sG (z8 i J))):=λ i=> by rw[y0,zk,mS1,y0];ring
    exact fC rfl λ i _=>this i⟩
 simpa [sub_add_sub_cancel] using sA _ hd1 hd2
lemma yV (k:ℕ) {U V:Set M} (hU:Ip U) (hV:Ip V)
 (x:y8 R k (U∪V)) (hx:uN R k hU hV x=0) :
 ∃ p:y8 R k U × y8 R k V,xm R k U V p=x:= by
 refine inductionOn' x (λ a ha=>?_) hx
 obtain ⟨K,L,hKc,hLc,hKU,hLV,hEq⟩:=zH hU hV a.hK a.hKU
 have hx':(mk'' a:y8 R k (U∪V))=yL (K∪L) (hKc.union hLc) (uSU hKU hLV) (zD ⟨a.φ,hEq ▸ a.hφ⟩):=
  qSd ⟨K∪L,hKc.union hLc,uSU hKU hLV,by rw[hEq],sRf,by rw[sSf];exact sZ _⟩
 rw[hx',wh k hU hV hKc hLc hKU hLV a.φ (hEq ▸ a.hφ)] at ha;obtain ⟨N,hNc,hNUV,hKLN,_,hm⟩:=Quotient.exact ha;let K':=K∪N;let L':=L∪N;have hK'c:IC K':=hKc.union hNc;have hL'c:IC L':=hLc.union hNc;have hK'U:K'⊆U:=uS hKU (hNUV.trans iL);have hL'V:L'⊆V:=uS hLV (hNUV.trans iR)
 have hKL'N:K'∩L'=N:= by ext z;constructor;rintro ⟨h1|h1,h2|h2⟩;exact hKLN ⟨h1,h2⟩;exact h2;exact h1;exact h1;intro hz;exact ⟨Or.inr hz,Or.inr hz⟩
 have hm':z9 K' L' hK'c hL'c a.φ∈xF R (k+1) M (K'∩L')ᶜ:= by
  have hi:=yH hKc hLc hK'c hL'c uL uL a.φ (hEq ▸ a.hφ)
  have hm0:z9 K L hKc hLc a.φ∈xF R (k+1) M (K'∩L')ᶜ:= by rw[hKL'N];simpa using hm
  simpa [sub_sub_cancel] using sSb _ hm0 hi
 obtain ⟨ω,hω,hωeq⟩:=hm';let f:=xE (R:=R) K'ᶜ L'ᶜ hK'c.isClosed.isOpen_compl hL'c.isClosed.isOpen_compl k;let φA:=zC K'ᶜ a.φ;let φB:=zT K'ᶜ a.φ
 have hθ':a.φ∈z6 R k M (K'ᶜ∩L'ᶜ):= by rw[<- Set.compl_union];exact λ J hσ=>(hEq ▸ a.hφ).1 J (hσ.trans (cCm (uSU uL uL)))
 have hδeq:z5 R k M φA=z5 R k M φB:=
  sub_eq_zero.mp (by rw[<- mSb,zd,show z5 R k M a.φ=0 from a.hφ.2])
 let η:SS k M->R:=λ J=>z4 R k φA (f (sG J)) - ω J;let ξ:SS k M->R:=λ J=>z4 R k φB (f (sG J)) - ω J
 have hηc:z5 R k M η=0:=funext λ J=> by
  have h1:z5 R k M (λ b=>z4 R k φA (f (sG b)))=z9 K' L' hK'c hL'c a.φ:=funext λ b=> by
   rw[<- zk (z5 R k M _) b,← y7]
   have kS:z4 R k (λ τ'=>z4 R k φA (f (sG τ'))) (sB R k M (sG b)) =
    z4 R k φA (f (sB R k M (sG b))):= by
    rw[sBg,zl,mSm,zl];exact fC rfl λ i _=> by rw[y0,mS1,y0,zk]
   rw[kS,<- yv,y7];rfl
  change z5 R k M ((λ b=>z4 R k φA (f (sG b))) - ω) J=0;rw[mSb,h1,hωeq,sSf,Pi.zero_apply]
 have hξc:z5 R k M ξ=0:=funext λ J=> by
  have h1:z5 R k M (λ b=>z4 R k φB (f (sG b)))=z9 K' L' hK'c hL'c a.φ:=funext λ b=> by
   rw[<- zk (z5 R k M _) b,← y7]
   have kS:z4 R k (λ τ'=>z4 R k φB (f (sG τ'))) (sB R k M (sG b)) =
    z4 R k φB (f (sB R k M (sG b))):= by
    rw[sBg,zl,mSm,zl];exact fC rfl λ i _=> by rw[y0,mS1,y0,zk]
   rw[kS,<- yv,y7,← hδeq];rfl
  change z5 R k M ((λ b=>z4 R k φB (f (sG b))) - ω) J=0;rw[mSb,h1,hωeq,sSf,Pi.zero_apply]
 have hηm:η∈yB R k M K'ᶜ:=⟨λ J hσ=> by
  dsimp[η,φA];rw[yg K'ᶜ L'ᶜ _ _ k (Or.inl (sSp ⟨J,hσ,rfl⟩)),zk,
   zr K'ᶜ a.φ J hσ,hω J (hσ.trans (cCm iL)),sSf],hηc⟩
 have hξm:ξ∈yB R k M L'ᶜ:=⟨λ J hσ=> by
  dsimp[ξ,φB];rw[yg K'ᶜ L'ᶜ _ _ k (Or.inr (sSp ⟨J,hσ,rfl⟩)),zk,
   zm K'ᶜ L'ᶜ hθ' J hσ,hω J (hσ.trans (cCm iR)),sSf],hξc⟩
 refine ⟨(yL K' hK'c hK'U (zD ⟨η,hηm⟩),-yL L' hL'c hL'V (zD ⟨ξ,hξm⟩)),?_⟩
 have tw:xm R k U V (yL K' hK'c hK'U (zD ⟨η,hηm⟩),-yL L' hL'c hL'V (zD ⟨ξ,hξm⟩)) =
  yL (K'∪L') (hK'c.union hL'c) (uSU hK'U hL'V) (zD ⟨η - ξ,sSb _ (xf (cCm uL) hηm) (xf (cCm uR) hξm)⟩):= by
  change Quotient.mk (wg R k (U∪V)) ⟨K'∪L',_,_,η+(-ξ),_⟩=Quotient.mk (wg R k (U∪V)) ⟨K'∪L',_,_,η - ξ,_⟩
  exact qSd ⟨K'∪L',hK'c.union hL'c,uSU hK'U hL'V,sRf,sRf,by
   change (η+-ξ)-(η - ξ)∈xF R k M (K'∪L')ᶜ
   rw[show (η+-ξ)-(η - ξ)=0 by ext b;simp[sub_eq_add_neg]];exact sZ _⟩
 rw[tw]
 have kH:η - ξ=λ J=>z4 R k a.φ (f (sG J)):=funext λ J=> by
  dsimp[η,ξ]
  have gI:∀ (u v:SS k M->R) (c:SC R k M),z4 R k u c-z4 R k v c=z4 R k (u-v) c:=λ u v c=> by
   rw[show u-v=u+(-1:R)•v by ext;simp[sub_eq_add_neg],zc,zZ];ring
  rw[show z4 R k φA (f (sG J)) - ω J-(z4 R k φB (f (sG J)) - ω J) =
   z4 R k φA (f (sG J))-z4 R k φB (f (sG J)) by ring,gI,zd]
 refine qSd ⟨K'∪L',hK'c.union hL'c,uSU hK'U hL'V,sRf,
  by rw[hEq];exact uSU uL uL,?_⟩
 change (η - ξ)-a.φ∈xF R k M (K'∪L')ᶜ;rw[kH]
 exact w8 hK'c hL'c (λ (c:SC R (k-1) M) hc=>yC K'ᶜ L'ᶜ hK'c.isClosed.isOpen_compl hL'c.isClosed.isOpen_compl (k-1)
  (Or.inl (sMn (λ x hx=> by obtain ⟨b,hτ,rfl⟩:=hx;exact ⟨b,hτ.trans (cCm uL),rfl⟩) hc)))
  a.φ (xf (cCm (by rw[hEq];exact uSU uL uL)) a.hφ)
end S11MV3
section S11MV4
variable {R:Type*}[CR R]{M:Type*}[TS M][T2Space M][CS E4 M]
lemma yx {R:Type*}[CR R]{X:Type*}[TS X]{a b:ℕ} (h:a=b) (x y:SC R b X) :
 cast (cG (SC R · X) h.symm) (x+y)=cast (cG (SC R · X) h.symm) x+cast (cG (SC R · X) h.symm) y:= by subst h;rfl
lemma yN {R:Type*}[CR R]{X:Type*}[TS X]{a b:ℕ} (h:a=b) {A:Set X}{x:SC R b X} (hx:x∈sc R b X A) :
 cast (cG (SC R · X) h.symm) x∈sc R a X A:= by subst h;exact hx
lemma wo {R:Type*}[CR R]{X:Type*}[TS X]{a b:ℕ} (h:a+1=b+1) {A:Set X}{x:SC R (b+1) X} (hx:sB R b X x∈sc R b X A) :
 sB R a X (cast (cG (SC R · X) h.symm) x)∈sc R a X A:= by
 have:a=b:=Nat.succ.inj h;subst this;exact hx
lemma yw {R:Type*}[CR R]{X:Type*}[TS X]{a b:ℕ} (h:a+1=b+1) {A B:Set X}{x:SC R (b+1) X}
 (hx:sB R b X x∈sc R b X A⊔sc R b X B) :
 sB R a X (cast (cG (SC R · X) h.symm) x)∈sc R a X A⊔sc R a X B:= by
 have:a=b:=Nat.succ.inj h;subst this;exact hx
lemma wn {R:Type*}[CR R]{X:Type*}[TS X]{a b c:ℕ} (h1:a=c) (h2:b=c) (h3:a=b) (x:SC R c X) :
 (h3 ▸ cast (cG (SC R · X) h1.symm) x:SC R b X)=cast (cG (SC R · X) h2.symm) x:= by subst h1;subst h2;rfl
lemma wm {R:Type*}[CR R]{X Y:Type*}[TS X][TS Y]{a b:ℕ} (h:a=b) (f:C(X,Y)) (x:SC R b X) :
 sM R a f (cast (cG (SC R · X) h.symm) x)=cast (cG (SC R · Y) h.symm) (sM R b f x):= by subst h;rfl
lemma xn {R:Type*}[CR R]{X Y:Type*}[TS X][TS Y]{a b:ℕ} (h:a+1=b) (f:C(X,Y)) (x:SC R b X) :
 sM R a f (sB R a X (cast (cG (SC R · X) h.symm) x))=sB R a Y (cast (cG (SC R · Y) h.symm) (sM R b f x)):= by subst h;exact yo f x
lemma wC {R:Type*}[CR R]{X:Type*}[TS X] (W:Fin 3->Set X)
 {k:ℕ}{x:SC R k X} (hx:x∈yn R W k) :
 ∃ z₁ z₂ z₃:SC R k X,z₁∈sc R k X (W 0)/\z₂∈sc R k X (W 1)/\z₃∈sc R k X (W 2)/\z₁+z₂+z₃=x:= by
 have:(⨆ i:Fin 3,sc R k X (W i))<=sc R k X (W 0)⊔sc R k X (W 1)⊔sc R k X (W 2):=
  iSup_le λ i=> by fin_cases i;exact le_sup_left.trans le_sup_left;exact le_sup_right.trans le_sup_left;exact le_sup_right
 obtain ⟨z12,hz12,z3,hz3,rfl⟩:=Submodule.mem_sup.mp (this hx);obtain ⟨z1,hz1,z2,hz2,rfl⟩:=Submodule.mem_sup.mp hz12;exact ⟨z1,z2,z3,hz1,hz2,hz3,rfl⟩
def zs {R:Type*}[CR R]{X:Type*}[TS X]{a b:ℕ} (h:a=b) :
 SH R a X →ₗ[R] SH R b X:=
 { toFun:=λ x=>h ▸ x
   map_add':=λ _ _=> by subst h;rfl
   map_smul':=λ _ _=> by subst h;rfl }
lemma x7 {R:Type*}[CR R]{X:Type*}[TS X]{a b:ℕ} (h:a=b) :
 fB (zs (R:=R) (X:=X) h):= by
 subst h;exact ⟨λ _ _ h=>h,λ x=>⟨x,rfl⟩⟩
lemma xP {R:Type*}[CR R]{X:Type*}[TS X]{a b:ℕ} (h:a=b) (x:SH R b X) :
 zs h (zs h.symm x)=x:= by subst h;rfl
def wY {R:Type*}[CR R]{X:Type*}[TS X]{U V:Set X}{a b:ℕ} (h:a=b) :
 (SH R a ↥U × SH R a ↥V) →ₗ[R] (SH R b ↥U × SH R b ↥V):=
 { toFun:=λ p=>(zs h p.1,zs h p.2)
   map_add':=λ _ _=> by subst h;rfl
   map_smul':=λ _ _=> by subst h;rfl }
lemma xr {R:Type*}[CR R]{X:Type*}[TS X]{a b:ℕ} (h:a=b) (U V:Set X) (x:SH R a ↥(U∩V)) :
 (zs h (y4 R a U V x).1,zs h (y4 R a U V x).2)=y4 R b U V (zs h x):= by subst h;rfl
lemma xz {R:Type*}[CR R]{X:Type*}[TS X]{a b:ℕ} (h:a=b) (U V:Set X) (p:SH R a ↥U × SH R a ↥V) :
 xM R b U V (zs h p.1,zs h p.2)=zs h (xM R a U V p):= by subst h;rfl
lemma wZ {R:Type*}[CR R]{X Y:Type*}[TS X][TS Y]{a b:ℕ} (h:a=b) (f:C(X,Y)) (x:SH R a X) :
 zs h (zv R a f x)=zv R b f (zs h x):= by subst h;rfl
lemma xI {R:Type*}[CR R]{X:Type*}[TS X]{a b:ℕ} (h:a=b) (hs:Sb (SH R b X)) :
 Sb (SH R a X):= by subst h;exact hs
lemma xj {R:Type*}[CR R]{M:Type*}[TS M]{U V:Set M}
 {K L:Set M}{n:ℕ} (c:SC R n ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)))
 (hc:sM R n (iM:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),↥(U∪V))) c ∈
  sc R n ↥(U∪V) (Subtype.val ⁻¹' Kᶜ)⊔sc R n ↥(U∪V) (Subtype.val ⁻¹' Lᶜ)) :
 c∈sc R n _ ((⟨λ p=>p.1.1,csv.comp csv⟩:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),M)) ⁻¹' Kᶜ) ⊔
  sc R n _ ((⟨λ p=>p.1.1,csv.comp csv⟩:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),M)) ⁻¹' Lᶜ):= by
 let X:=↥(U∪V);let ιI:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set X),X):=iM;let ιX:C(X,M):=iM;let ιIM:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set X),M):=ιX.comp ιI
 have kl:∀ (d:SC R n ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set X)) a,(sM R n ιI d) (ιI.comp a)=d a:=λ d a=> by
  induction d using fIL with
  | zero=>simp
  | add _ _ ha hb=>rw[mA1,fAd,fAd,ha,hb]
  | single b r=>
   rw[show Finsupp.single b r=r•sG b by ext;simp[sG,Finsupp.single_apply],mS1,sMg]
   simp only[sG,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
   by_cases h:b=a
   · subst h;simp
   · rw[if_neg (λ he=>h (cE λ t=>zN (zN (cG (λ f:SS n X=>(f t).1) he)))),if_neg h]
 obtain ⟨u,hu,v,hv,huv⟩:=Submodule.mem_sup.mp hc
 have jT:c=∑ a∈c.support,c a•sG a:= by ext a;simp[sG,Finsupp.single_apply,Finsupp.finsetSum_apply]
 rw[jT];refine sSm2 _ λ a hτ=>sSm _ _ ?_
 have hne:(u+v) (ιI.comp a) ≠ 0:= by rw[huv,kl c];exact fMp hτ
 rw[fAd] at hne
 by_cases h1:u (ιI.comp a) ≠ 0
 · exact sMl (sSp ⟨a,λ y ⟨t,ht⟩=>
    ht ▸ msI.mp hu (ιI.comp a) (Finsupp.mem_support_iff.mpr h1) ⟨t,rfl⟩,rfl⟩)
 · have h2:v (ιI.comp a) ≠ 0:=λ h0=>hne (by rw[not_not.mp h1,h0,aZ])
   exact sMr (sSp ⟨a,λ y ⟨t,ht⟩=>
    ht ▸ msI.mp hv (ιI.comp a) (Finsupp.mem_support_iff.mpr h2) ⟨t,rfl⟩,rfl⟩)
lemma wJ {R:Type*}[CR R]{X:Type*}[TS X]
 {U' V':Set X} (hU'o:Ip U') (hV'o:Ip V') (hUV':U'∪V'=univ)
 {m:ℕ} (u v:SC R (m+1) X) (hu:u∈sc R (m+1) X U') (hv:v∈sc R (m+1) X V')
 (hbuv:u+v∈y2 R (m+1) X) (wI:SC R m ↥(U'∩V'))
 (hwI:sM R m iM wI=sB R m X u) (qU:wI∈y2 R m ↥(U'∩V')) :
 xe R m U' V' hU'o hV'o hUV' (zD ⟨u+v,hbuv⟩)=zD ⟨wI,qU⟩:= by
 have hsm:u+v∈yn R (zJ U' V') (m+1):=
  sA _ (mIS true hu) (mIS false hv)
 have hρ:zM R (zJ U' V') (λ b=> by cases b <;> [exact hV'o;exact hU'o])
  (λ p=> by have hp:p∈U'∪V':=hUV' ▸ trivial;exact hp.elim (λ h=>⟨true,h⟩) (λ h=>⟨false,h⟩)) (m+1) (u+v)=u+v:=
  xs _ _ _ hsm
 have gi:zj U' (u+v)-u∈sc R (m+1) X (U'∩V'):= by
  rw[<- wp];refine ⟨sSb _ (zx U' _) hu,?_⟩
  rw[show zj U' (u+v)-u=v-((u+v)-zj U' (u+v)) by abel]
  exact sSb _ hv (ye (U:=U') (V:=V') hsm)
 let dI:=zY (zj U' (u+v)-u) gi;have hdI:sM R (m+1) iM dI=zj U' (u+v)-u:=y1 _ gi
 have kR:sB R m X (zj U' (zM R (zJ U' V') (λ b=> by cases b <;> [exact hV'o;exact hU'o])
  (λ p=> by have hp:p∈U'∪V':=hUV' ▸ trivial;exact hp.elim (λ h=>⟨true,h⟩) (λ h=>⟨false,h⟩)) (m+1) (u+v))) =
  sM R m iM (sB R m _ dI+wI):= by
  rw[hρ,mA1 (sM R m _),yo,hdI,mSb,hwI,sub_add_cancel]
 have kM:sB R m X (zj U' (zM R (zJ U' V') (λ b=> by cases b <;> [exact hV'o;exact hU'o])
  (λ p=> by have hp:p∈U'∪V':=hUV' ▸ trivial;exact hp.elim (λ h=>⟨true,h⟩) (λ h=>⟨false,h⟩)) (m+1) (u+v)))∈sc R m X (U'∩V'):= by
  rw[kR,msI];intro J hσ
  have:∀ d:SC R m ↥(U'∩V'),∀ c:SS m X,(sM R m (iM:C(↥(U'∩V'),X)) d) c ≠ 0->range c⊆U'∩V':=λ d=> by
   induction d using fIL with
   | zero=>intro c h;simp at h
   | add a b ha hb=>
    intro c h;rw[mA1,fAd] at h
    by_cases h0:(sM R m (iM:C(↥(U'∩V'),X)) a) c ≠ 0
    · exact ha c h0
    · exact hb c (λ h1=>h (by rw[not_not.mp h0,h1,aZ]))
   | single e r=>
    intro c h;rw[show Finsupp.single e r=r•sG e by ext;simp[sG,Finsupp.single_apply],mS1,sMg] at h
    have heq:(iM:C(↥(U'∩V'),X)).comp e=c:= by by_contra hne;exact h (by simp[sG,hne])
    subst heq;intro z ⟨t,ht⟩;exact ht ▸ (e t).2
  exact this _ J (fMp hσ)
 have gf:zY _ kM=sB R m ↥(U'∩V') dI+wI:= by
  apply (show Function.Injective (sM R m (iM:C(↥(U'∩V'),X))) from by
   rw[injective_iff_map_eq_zero];intro d hd;ext c
   have tw:∀ d:SC R m ↥(U'∩V'),(sM R m iM d) ((iM:C(↥(U'∩V'),X)).comp c)=d c:=λ d=> by
    induction d using fIL with
    | zero=>simp
    | add _ _ ha hb=>rw[mA1];simp[ha,hb]
    | single J r=>
     rw[show Finsupp.single J r=r•sG J by ext;simp[sG,Finsupp.single_apply],mS1,sMg]
     simp only[sG,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
     by_cases h:J=c
     · subst h;simp
     · rw[if_neg (λ he=>h (cE λ t=>zN (cG (λ f:SS m X=>f t) he))),if_neg h]
   have:=tw d;rw[hd] at this;exact this.symm)
  rw[y1 _ kM,kR]
 have hker_eq:zY _ kM∈y2 R m ↥(U'∩V'):= by
  rw[gf];cases m with
  | zero=>trivial
  | succ m=>change sB R m _ (sB R (m+1) _ dI+wI)=0;rw[mA1,<- lC,lF (wE R m _) dI,lZA,zA];exact qU
 rw[show xe R m U' V' hU'o hV'o hUV' (zD ⟨u+v,hbuv⟩)=zD ⟨zY _ kM,hker_eq⟩ from by unfold xe;rfl]
 rw[<- sub_eq_zero,← sQsb,sQz]
 exact ⟨dI,by change sB R m _ dI=zY _ kM-wI;rw[gf];abel⟩
lemma xB {R:Type*}[CR R]{X:Type*}[TS X]
 {k:ℕ} (hk:k < 4) {A B:Set X}
 (φ:SS k X->R) (hφA:φ∈z6 R k X A) (hδB:z5 R k X φ∈z6 R (k+1) X B)
 (z1 z3:SC R 4 X) (hz1B:z1∈sc R 4 X B) (hbdA:sB R 3 X (z1+z3)∈sc R 3 X A) :
 sB R (3-k) X (zI R k (3-k+1) φ (cast (cG (SC R · X) (show k+(3-k+1)=4 by omega).symm) (z1+z3))) =
 (-1:R) ^ (k+1)•zI R (k+1) (3-k) (z5 R k X φ) (cast (cG (SC R · X) (show k+1+(3-k)=4 by omega).symm) z3):= by
 have heq3:k+(3-k)+1=4:= by omega
 have heq3':k+1+(3-k)=4:= by omega
 have h1:=yi (k:=k) (l:=3-k) φ (cast (cG (SC R · X) heq3.symm) (z1+z3));rw[zz hφA (wo heq3 hbdA)] at h1
 have hcast_eq:(Nat.add_right_comm k 1 (3-k)).symm ▸ cast (cG (SC R · X) heq3.symm) (z1+z3) =
  cast (cG (SC R · X) heq3'.symm) z1+cast (cG (SC R · X) heq3'.symm) z3:= by
  rw[wn heq3 heq3' (Nat.add_right_comm k 1 (3-k)).symm (z1+z3)];exact yx heq3' z1 z3
 rw[hcast_eq,mA1,zz hδB (yN heq3' hz1B),zA] at h1;have hneg:=eq_neg_of_add_eq_zero_right h1.symm
 calc sB R (3-k) X _=(-1:R) ^ k•((-1:R) ^ k•sB R (3-k) X _):= by
       rw[sSL,<- sPA,show k+k=2*k by ring,pow_mul,neg_one_sq,sPO,oS]
  _= (-1:R) ^ k•(-zI R (k+1) (3-k) _ _):= by rw[hneg]
  _= (-1:R) ^ (k+1)•zI R (k+1) (3-k) _ _:= by rw[smul_neg,sOS,mul_neg,sMO,neg_smul]
lemma wP {R:Type*}[CR R]{X:Type*}[TS X]{a b:ℕ} (h:a=b) (x:SC R a X) :
 x=cast (cG (SC R · X) h.symm) (cast (cG (SC R · X) h) x):= by subst h;rfl
lemma w9 {R:Type*}[CR R]{X:Type*}[TS X]{a b c:ℕ}
 (hab:a=b) (hac:a=c) (hbc:b=c) (x:SC R b X) :
 cast (cG (SC R · X) hab.symm) x=cast (cG (SC R · X) hac.symm) (cast (cG (SC R · X) hbc) x):= by
 subst hab;subst hbc;rfl
lemma xW {R:Type*}[CR R]{X:Type*}[TS X]{a b:ℕ}
 (h1:a=b) (c:SC R b X) :
 h1 ▸ cast (cG (SC R · X) h1.symm) c=c:= by subst h1;rfl
lemma x6 {R:Type*}[CR R]{X:Type*}[TS X]{A:Set X}{a b:ℕ}
 (h:a=b) (w:y6 R b X A) :
 ∃ hb:cast (cG (SC R · X) h.symm) w.1∈y6 R a X A,
 (zD ⟨cast (cG (SC R · X) h.symm) w.1,hb⟩:RH R a X A)=h.symm ▸ zD w:= by
 subst h;exact ⟨w.2,rfl⟩
lemma xp {R:Type*}[CR R]{X Y:Type*}[TS X][TS Y]
 {A:Set X}{B:Set Y}{k l:ℕ} (f:C(X,Y)) (hf:∀ x∈A,f x∈B)
 (φ:SS k Y->R) (hφ:φ∈yB R k Y B) (z:y6 R (k+l) X A)
 (hs:zI R k l (λ J=>φ (f.comp J)) z.1∈y2 R l X) :
 yc R k l X A (c8 R k f hf (zD ⟨φ,hφ⟩)) (zD z)=zD ⟨zI R k l (λ J=>φ (f.comp J)) z.1,hs⟩:=
 yy ⟨λ J=>φ (f.comp J),⟨λ J hσ=>hφ.1 _ λ y ⟨t,ht⟩=>ht ▸ hf _ (hσ ⟨t,rfl⟩),
  funext λ J=> by rw[<- zk (φ:=z5 R k X _),← y7,← vV,yo,y7,show z5 R k Y φ=0 from hφ.2,xV];rfl⟩⟩ z
lemma x5 {R:Type*}[CR R]{X Y:Type*}[TS X][TS Y]{a b:ℕ} (h:a=b) (f:C(X,Y))
 (c:SC R a X) (z:SC R b Y) (hc:sM R a f c=cast (cG (SC R · Y) h.symm) z) :
 sM R b f (cast (cG (SC R · X) h) c)=z:= by subst h;exact hc
lemma xY {R:Type*}[CR R]{M:Type*}[TS M]
 {U V:Set M}{K L:Set M}{k m:ℕ} (heq:k+1+m=4)
 (z3:SC R 4 ↥(U∪V))
 (kI:sB R 3 ↥(U∪V) z3∈sc R 3 ↥(U∪V) (Subtype.val ⁻¹' Kᶜ)⊔sc R 3 ↥(U∪V) (Subtype.val ⁻¹' Lᶜ))
 (φ:SS (k+1) M->R) (hφK:φ∈z6 R (k+1) M Kᶜ)
 (hφL:φ∈z6 R (k+1) M Lᶜ) (hφc:z5 R (k+1) M φ=0)
 (cI:SC R (k+1+m) ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)))
 (hcI:sM R (k+1+m) (iM:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),↥(U∪V))) cI=cast (cG (SC R · ↥(U∪V)) heq.symm) z3) :
 zI R (k+1) m (λ J=>φ ((⟨λ p=>p.1.1,csv.comp csv⟩:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),M)).comp J)) cI ∈
  y2 R m ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)):= by
 let X:=↥(U∪V);let U':Set X:=Subtype.val ⁻¹' U;let V':Set X:=Subtype.val ⁻¹' V;let ιI:C(↥(U'∩V'),X):=iM;let ιIM:C(↥(U'∩V'),M):=⟨λ p=>p.1.1,csv.comp csv⟩
 cases m with
 | zero=>trivial
 | succ l=>
  change sB R l ↥(U'∩V') (zI R (k+1) (l+1) (λ J=>φ (ιIM.comp J)) cI)=0;have hsb:=yi (k:=k+1) (l:=l) (λ J=>φ (ιIM.comp J)) cI
  have hcob0:z5 R (k+1) ↥(U'∩V') (λ J=>φ (ιIM.comp J))=0:=funext λ J=> by rw[<- zk (φ:=z5 R (k+1) ↥(U'∩V') _),← y7,← vV,yo,y7,hφc,xV];rfl
  rw[hcob0,yT,zA] at hsb;have gR:sB R (k+1+l) ↥(U'∩V') cI ∈
   sc R (k+1+l) ↥(U'∩V') (ιIM ⁻¹' Kᶜ)⊔sc R (k+1+l) ↥(U'∩V') (ιIM ⁻¹' Lᶜ):= by
   refine xj _ ?_
   have jx:k+1+l+1=4:=heq
   have hmc:sM R 4 ιI (cast (cG (SC R · ↥(U'∩V')) jx) cI)=z3:=
    x5 jx ιI cI z3 hcI
   rw[wP jx cI,xn jx ιI,hmc];exact yw jx kI
  obtain ⟨u,hu,v,hv,huv⟩:=Submodule.mem_sup.mp gR;have hφK':(λ J=>φ (ιIM.comp J))∈z6 R (k+1) ↥(U'∩V') (ιIM ⁻¹' Kᶜ):=λ J hσ=>hφK _ λ y ⟨t,ht⟩=>ht ▸ hσ ⟨t,rfl⟩;have hφL':(λ J=>φ (ιIM.comp J))∈z6 R (k+1) ↥(U'∩V') (ιIM ⁻¹' Lᶜ):=λ J hσ=>hφL _ λ y ⟨t,ht⟩=>ht ▸ hσ ⟨t,rfl⟩;rw[<- huv,mA1,zz hφK' hu,zz hφL' hv,aZ] at hsb;have h1:=cA ((-1:R) ^ (k+1)•·) hsb.symm
  rwa [sSL,← sPA,show (k+1)+(k+1)=2*(k+1) by ring,pow_mul,neg_one_sq,sPO,oS,sSZ] at h1
lemma vS {R:Type*}[CR R]{M:Type*}[TS M]
 {U V:Set M}{K L:Set M}{k:ℕ} (hk:k < 4)
 (z3:SC R 4 ↥(U∪V))
 (kI:sB R 3 ↥(U∪V) z3∈sc R 3 ↥(U∪V) (Subtype.val ⁻¹' Kᶜ)⊔sc R 3 ↥(U∪V) (Subtype.val ⁻¹' Lᶜ))
 (φ1 φ2:SS (k+1) M->R) (a:SS k M->R)
 (hψK:a∈z6 R k M Kᶜ) (hψL:a∈z6 R k M Lᶜ)
 (kH:φ1 - φ2=z5 R k M a)
 (cI:SC R (k+1+(3-k)) ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)))
 (hcI:sM R (k+1+(3-k)) (iM:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),↥(U∪V))) cI=cast (cG (SC R · ↥(U∪V)) (show k+1+(3-k)=4 by omega).symm) z3)
 (h1:zI R (k+1) (3-k) (λ J=>φ1 ((⟨λ p=>p.1.1,csv.comp csv⟩:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),M)).comp J)) cI∈y2 R (3-k) ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)))
 (h2:zI R (k+1) (3-k) (λ J=>φ2 ((⟨λ p=>p.1.1,csv.comp csv⟩:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),M)).comp J)) cI∈y2 R (3-k) ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V))) :
 (zD ⟨zI R (k+1) (3-k) (λ J=>φ1 ((⟨λ p=>p.1.1,csv.comp csv⟩:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),M)).comp J)) cI,h1⟩:SH R (3-k) ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V))) =
 zD ⟨zI R (k+1) (3-k) (λ J=>φ2 ((⟨λ p=>p.1.1,csv.comp csv⟩:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),M)).comp J)) cI,h2⟩:= by
 let X:=↥(U∪V);let U':Set X:=Subtype.val ⁻¹' U;let V':Set X:=Subtype.val ⁻¹' V;let ιI:C(↥(U'∩V'),X):=iM;let ιIM:C(↥(U'∩V'),M):=⟨λ p=>p.1.1,csv.comp csv⟩
 have heq3:k+(3-k)+1=4:= by omega
 have heq3':k+1+(3-k)=4:= by omega
 rw[<- sub_eq_zero,← sQsb,sQz]
 have hdiff_eq:(λ J=>φ1 (ιIM.comp J))-(λ J=>φ2 (ιIM.comp J)) =
  z5 R k ↥(U'∩V') (λ J=>a (ιIM.comp J)):=funext λ J=> by
  rw[Pi.sub_apply,<- zk (φ:=z5 R k ↥(U'∩V') _),← y7,← vV,yo,y7,sMg,zk];exact cSA kH (ιIM.comp J)
 have hcap_d:zI R (k+1) (3-k) (λ J=>φ1 (ιIM.comp J)) cI -
  zI R (k+1) (3-k) (λ J=>φ2 (ιIM.comp J)) cI =
  zI R (k+1) (3-k) (z5 R k ↥(U'∩V') (λ J=>a (ιIM.comp J))) cI:= by
  have hs:zI R (k+1) (3-k) ((λ J=>φ1 (ιIM.comp J))-(λ J=>φ2 (ιIM.comp J))) cI =
   zI R (k+1) (3-k) (λ J=>φ1 (ιIM.comp J)) cI-zI R (k+1) (3-k) (λ J=>φ2 (ιIM.comp J)) cI:= by
   rw[sEN,xR,show -(λ J=>φ2 (ιIM.comp J))=(-1:R)•(λ J=>φ2 (ιIM.comp J)) by simp,x8]
   simp[sub_eq_add_neg]
  rw[<- hdiff_eq,hs]
 have hsb:=yi (k:=k) (l:=3-k) (λ J=>a (ιIM.comp J)) (cast (cG (SC R · ↥(U'∩V')) (by omega:k+(3-k)+1=k+1+(3-k)).symm) cI)
 have hcast_id:(Nat.add_right_comm k 1 (3-k)).symm ▸ cast (cG (SC R · ↥(U'∩V')) (by omega:k+(3-k)+1=k+1+(3-k)).symm) cI=cI:=
  xW (Nat.add_right_comm k 1 (3-k)).symm cI
 rw[hcast_id] at hsb
 have gR:sB R (k+(3-k)) ↥(U'∩V') (cast (cG (SC R · ↥(U'∩V')) (by omega:k+(3-k)+1=k+1+(3-k)).symm) cI) ∈
  sc R (k+(3-k)) ↥(U'∩V') (ιIM ⁻¹' Kᶜ)⊔sc R (k+(3-k)) ↥(U'∩V') (ιIM ⁻¹' Lᶜ):= by
  refine xj _ ?_
  have hmc:sM R 4 ιI (cast (cG (SC R · ↥(U'∩V')) heq3') cI)=z3:=
   x5 heq3' ιI cI z3 hcI
  have hsm:sM R (k+(3-k)) ιI (sB R (k+(3-k)) _ (cast (cG (SC R · ↥(U'∩V')) heq3.symm) (cast (cG (SC R · ↥(U'∩V')) heq3') cI))) =
   sB R (k+(3-k)) X (cast (cG (SC R · X) heq3.symm) z3):= by
   rw[xn heq3 ιI,hmc]
  have heqc:=w9 (by omega:k+(3-k)+1=k+1+(3-k)) heq3 heq3' cI
  rw[heqc,hsm];exact yw heq3 kI
 obtain ⟨u,hu,v,hv,huv⟩:=Submodule.mem_sup.mp gR;have hψK':(λ J=>a (ιIM.comp J))∈z6 R k ↥(U'∩V') (ιIM ⁻¹' Kᶜ):=λ J hσ=>hψK _ λ y ⟨t,ht⟩=>ht ▸ hσ ⟨t,rfl⟩;have hψL':(λ J=>a (ιIM.comp J))∈z6 R k ↥(U'∩V') (ιIM ⁻¹' Lᶜ):=λ J hσ=>hψL _ λ y ⟨t,ht⟩=>ht ▸ hσ ⟨t,rfl⟩;rw[<- huv,mA1,zz hψK' hu,zz hψL' hv,aZ] at hsb
 refine ⟨-((-1:R) ^ k•zI R k (3-k+1) (λ J=>a (ιIM.comp J)) (cast (cG (SC R · ↥(U'∩V')) (by omega:k+(3-k)+1=k+1+(3-k)).symm) cI)),?_⟩
 rw[map_neg,mS1];change _=zI R (k+1) (3-k) _ cI-zI R (k+1) (3-k) _ cI;rw[hcap_d];exact (eq_neg_of_add_eq_zero_left hsb.symm).symm
lemma wK {R:Type*}[CR R]{M:Type*}[TS M]
 {U V:Set M}{K L:Set M}{k m:ℕ} (hkm:k+1+m=4)
 (eI:↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)) ≃ₜ ↥(U∩V))
 (ιIM:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),M))
 (hιIM:∀ p,ιIM p=(eI p).1)
 (jF:∀ p:↥(U∩V),p∈Subtype.val ⁻¹' (K∩L)ᶜ->eI.symm p∈ιIM ⁻¹' (K∩L)ᶜ)
 (η:RC R (k+1) M (K∩L)ᶜ)
 (α:RH R 4 ↥(U∩V) (Subtype.val ⁻¹' (K∩L)ᶜ)) :
 zv R m ⟨eI.symm,eI.symm.continuous⟩
  (yc R (k+1) m ↥(U∩V) (Subtype.val ⁻¹' (K∩L)ᶜ)
   (c8 R (k+1) iM (λ _ h=>h) η) (hkm.symm ▸ α)) =
 yc R (k+1) m ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)) (ιIM ⁻¹' (K∩L)ᶜ)
  (c8 R (k+1) ιIM (λ _ h=>h) η)
  (hkm.symm ▸ zu R 4 ⟨eI.symm,eI.symm.continuous⟩ jF α):= by
 have kw:∀ p:↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),p∈ιIM ⁻¹' (K∩L)ᶜ->eI p∈Subtype.val ⁻¹' (K∩L)ᶜ:=λ p hp=> by
  show (eI p).1∈(K∩L)ᶜ;rw[<- hιIM p];exact hp
 let eIc:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),↥(U∩V)):=⟨eI,eI.continuous⟩;have hcomp:(iM:C(↥(U∩V),M)).comp eIc=ιIM:=cE λ p=>(hιIM p).symm
 have hc8:c8 R (k+1) eIc kw (c8 R (k+1) iM (λ _ h=>h) η) =
  c8 R (k+1) ιIM (λ _ h=>h) η:=
  inductionOn' η λ θ=>cA zD (zN (funext λ J=> by
   change θ.1 ((iM:C(↥(U∩V),M)).comp (eIc.comp J))=θ.1 (ιIM.comp J)
   rw[<- cCA,hcomp]))
 have ks:∀ a:SH R m ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),
  zv R m ⟨eI.symm,eI.symm.continuous⟩ (zv R m ⟨eI,eI.continuous⟩ a)=a:=
  λ a=>inductionOn' a λ w=>cA zD (zN (by
   change sM R m _ (sM R m _ w.1)=w.1
   rw[<- lC,← yR,show (⟨eI.symm,eI.symm.continuous⟩:C(↥(U∩V),_)).comp ⟨eI,eI.continuous⟩=zR _ from cE λ p=>eI.symm_apply_apply p,sMi];rfl))
 have qZ:=wF (R:=R) (k:=k+1) (l:=m) ⟨eI,eI.continuous⟩ kw
  (c8 R (k+1) iM (λ _ h=>h) η)
  (hkm.symm ▸ zu R 4 ⟨eI.symm,eI.symm.continuous⟩ jF α)
 rw[hc8] at qZ;have h1:=cA (zv R m ⟨eI.symm,eI.symm.continuous⟩) qZ;rw[ks] at h1;refine Eq.trans ?_ h1.symm
 congr 1
 have hcast_rHM:∀ {p q:ℕ} (h:p=q) (x:RH R q ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)) (ιIM ⁻¹' (K∩L)ᶜ)),
  zu R p ⟨eI,eI.continuous⟩ kw (h.symm ▸ x)=h.symm ▸ zu R q ⟨eI,eI.continuous⟩ kw x:=
  λ h _=> by subst h;rfl
 have hrr:zu R 4 ⟨eI,eI.continuous⟩ kw (zu R 4 ⟨eI.symm,eI.symm.continuous⟩ jF α)=α:=
  inductionOn' α λ w=>cA zD (zN (by
   change sM R 4 _ (sM R 4 _ w.1)=w.1
   rw[<- lC,← yR,show (⟨eI,eI.continuous⟩:C(_,↥(U∩V))).comp ⟨eI.symm,eI.symm.continuous⟩=zR _ from cE λ p=>eI.apply_symm_apply p,sMi];rfl))
 rw[hcast_rHM hkm,hrr]
lemma w7 {R:Type*}[CR R]{M:Type*}[TS M]
 {U V:Set M}{K L:Set M}{k n m:ℕ} (hnm:n=m) (hkm:k+1+m=4) (hkn:k+1+n=4)
 (eI:↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)) ≃ₜ ↥(U∩V))
 (ιIM:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),M))
 (hιIM:∀ p,ιIM p=(eI p).1)
 (jF:∀ p:↥(U∩V),p∈Subtype.val ⁻¹' (K∩L)ᶜ->eI.symm p∈ιIM ⁻¹' (K∩L)ᶜ)
 (η:RC R (k+1) M (K∩L)ᶜ)
 (α:RH R 4 ↥(U∩V) (Subtype.val ⁻¹' (K∩L)ᶜ)) :
 zv R m ⟨eI.symm,eI.symm.continuous⟩ (hnm ▸
  yc R (k+1) n ↥(U∩V) (Subtype.val ⁻¹' (K∩L)ᶜ)
   (c8 R (k+1) iM (λ _ h=>h) η) (hkn.symm ▸ α)) =
 yc R (k+1) m ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)) (ιIM ⁻¹' (K∩L)ᶜ)
  (c8 R (k+1) ιIM (λ _ h=>h) η)
  (hkm.symm ▸ zu R 4 ⟨eI.symm,eI.symm.continuous⟩ jF α):= by
 subst hnm;exact wK hkm eI ιIM hιIM jF η α
lemma we {R:Type*}[CR R]{M:Type*}[TS M][T2Space M][CS E4 M]
 (ori:ROr R M) {U V K L:Set M} (hU:Ip U) (hV:Ip V)
 (hKc:IC K) (hLc:IC L) (hKU:K⊆U) (hLV:L⊆V)
 (eI:↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)) ≃ₜ ↥(U∩V))
 (heI:∀ p,(eI p).1=p.1.1)
 (z' z₁ z₂ z₃:SC R 4 ↥(U∪V)) (tw:z₁+z₂+z₃=z')
 (hz1:z₁∈sc R 4 ↥(U∪V) (Subtype.val ⁻¹' (U \ L)))
 (hz2:z₂∈sc R 4 ↥(U∪V) (Subtype.val ⁻¹' (V \ K)))
 (hbd_z':sB R 3 ↥(U∪V) z'∈sc R 3 ↥(U∪V) (Subtype.val ⁻¹' (K∪L)ᶜ))
 (kX:sB R 3 ↥(U∪V) z₃∈sc R 3 ↥(U∪V) (Subtype.val ⁻¹' (K∩L)ᶜ))
 (hz:(zD ⟨z',hbd_z'⟩:RH R 4 ↥(U∪V) (Subtype.val ⁻¹' (K∪L)ᶜ))=zo R ori (hU.union hV) (hKc.union hLc) (uSU hKU hLV))
 (z3I:SC R 4 ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)))
 (gu:sM R 4 iM z3I=z₃)
 (kQ:z3I∈y6 R 4 ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)) (Subtype.val ⁻¹' (Subtype.val ⁻¹' (K∩L)ᶜ))) :
 zu R 4 ⟨eI.symm,eI.symm.continuous⟩ (λ p hp=> by show (eI.symm p).1.1∈(K∩L)ᶜ;rw[<- heI (eI.symm p),eI.apply_symm_apply];exact hp)
  (zo R ori (hU.inter hV) (hKc.inter_right hLc.isClosed) (iSI hKU hLV)) =
 zD ⟨z3I,kQ⟩:= by
 have jF:∀ p:↥(U∩V),p∈Subtype.val ⁻¹' (K∩L)ᶜ->eI.symm p∈(Subtype.val ⁻¹' (Subtype.val ⁻¹' (K∩L)ᶜ):Set ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V))):=λ p hp=> by
  show (eI.symm p).1.1∈(K∩L)ᶜ;rw[<- heI (eI.symm p),eI.apply_symm_apply];exact hp
 have kw:∀ p:↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),p∈(Subtype.val ⁻¹' (Subtype.val ⁻¹' (K∩L)ᶜ):Set _)->eI p∈Subtype.val ⁻¹' (K∩L)ᶜ:=λ p hp=> by
  show (eI p).1∈(K∩L)ᶜ;rw[heI p];exact hp
 let heI_sym:=yW R 4 (U∩V) (K∩L) (hU.inter hV) (hKc.inter_right hLc.isClosed).isClosed.isOpen_compl (iSI hKU hLV)
 have q7:zu R 4 ⟨eI,eI.continuous⟩ kw (zD ⟨z3I,kQ⟩) =
  (yW R 4 (U∩V) (K∩L) (hU.inter hV) (hKc.inter_right hLc.isClosed).isClosed.isOpen_compl (iSI hKU hLV)).symm (ym R ori (hKc.inter_right hLc.isClosed)):= by
  apply heI_sym.injective;rw[heI_sym.apply_symm_apply,<- xx ori (hKc.inter_right hLc.isClosed) (hKc.union hLc) (inter_subset_left.trans uL)]
  let hX:=yW R 4 (U∪V) (K∪L) (hU.union hV) (hKc.union hLc).isClosed.isOpen_compl (uSU hKU hLV)
  have h1:hX (zD ⟨z',hbd_z'⟩)=ym R ori (hKc.union hLc):= by rw[hz];exact hX.apply_symm_apply _
  rw[<- h1]
  have hsub:xa R (inter_subset_left.trans uL) (hX (zD ⟨z',hbd_z'⟩)) =
   yW R 4 (U∪V) (K∩L) (hU.union hV) (hKc.inter_right hLc.isClosed).isClosed.isOpen_compl (inter_subset_left.trans (hKU.trans uL)) (zD ⟨z₃,kX⟩):= by
   have:z'-z₃=z₁+z₂:= by rw[<- tw];abel
   have hz'_m:sM R 4 (zR M) (sM R 4 iM z')∈y6 R 4 M (K∩L)ᶜ:= by
    change sB R 3 M _∈sc R 3 M (K∩L)ᶜ;rw[sMi,lI,<- yo]
    exact sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,λ y hy hKL=>hσ hy (Or.inl hKL.1),rfl⟩) (w0 (A:=Subtype.val ⁻¹' (K∪L)ᶜ) _ (λ _ h=>h) hbd_z')
   have hz3_m:sM R 4 iM z₃∈y6 R 4 M (K∩L)ᶜ:= by
    change sB R 3 M _∈sc R 3 M (K∩L)ᶜ;rw[<- yo];exact w0 (A:=Subtype.val ⁻¹' (K∩L)ᶜ) _ (λ _ h=>h) kX
   have hl:xa R (inter_subset_left.trans uL) (hX (zD ⟨z',hbd_z'⟩))=sQm ⟨sM R 4 (zR M) (sM R 4 iM z'),hz'_m⟩:=rfl;have hr:yW R 4 (U∪V) (K∩L) (hU.union hV) (hKc.inter_right hLc.isClosed).isClosed.isOpen_compl (inter_subset_left.trans (hKU.trans uL)) (zD ⟨z₃,kX⟩)=sQm ⟨sM R 4 iM z₃,hz3_m⟩:=rfl;rw[hl,hr,<- sub_eq_zero,← sQsb,sQz];refine sMr ?_
   change sM R 4 (zR M) (sM R 4 iM z')-sM R 4 iM z₃∈_;rw[sMi,lI,<- mSb,this,mA1];have hW0:Subtype.val ⁻¹' (U \ L)⊆(Subtype.val ⁻¹' (K∩L)ᶜ:Set ↥(U∪V)):=λ _ hp hKL=>hp.2 hKL.2;have hW1:Subtype.val ⁻¹' (V \ K)⊆(Subtype.val ⁻¹' (K∩L)ᶜ:Set ↥(U∪V)):=λ _ hp hKL=>hp.2 hKL.1
   exact sA _ (w0 (A:=Subtype.val ⁻¹' (K∩L)ᶜ) _ (λ _ h=>h) (sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,hσ.trans hW0,rfl⟩) hz1))
    (w0 (A:=Subtype.val ⁻¹' (K∩L)ᶜ) _ (λ _ h=>h) (sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,hσ.trans hW1,rfl⟩) hz2))
  rw[hsub];exact cA zD (zN (by
   change sM R 4 iM (sM R 4 ⟨eI,eI.continuous⟩ z3I)=sM R 4 iM z₃;rw[<- gu,← lC,← lC,← yR,← yR]
   exact cG (λ f:C(↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)),M)=>sM R 4 f z3I) (cE λ p=>heI p)))
 have h1:=cA (zu R 4 ⟨eI.symm,eI.symm.continuous⟩ jF) q7
 have ks:zu R 4 ⟨eI.symm,eI.symm.continuous⟩ jF (zu R 4 ⟨eI,eI.continuous⟩ kw (zD ⟨z3I,kQ⟩))=zD ⟨z3I,kQ⟩:=
  cA zD (zN (by change sM R 4 _ (sM R 4 _ z3I)=z3I;rw[<- lC,← yR,show (⟨eI.symm,eI.symm.continuous⟩:C(↥(U∩V),_)).comp ⟨eI,eI.continuous⟩=zR _ from cE λ p=>eI.symm_apply_apply p,sMi];rfl))
 rw[ks] at h1;exact h1.symm
lemma x4 (ori:ROr R M) {U V:Set M} (hU:Ip U) (hV:Ip V)
 (k:ℕ) (hk:k < 4) (x:y8 R k (U∪V)) :
 (-1:R) ^ (k+1)•xe R (3-k) (Subtype.val ⁻¹' U:Set ↥(U∪V)) (Subtype.val ⁻¹' V:Set ↥(U∪V))
  (hU.preimage csv) (hV.preimage csv) (Set.eq_univ_iff_forall.mpr λ p=>p.2)
  (zs (show 4-k=(3-k)+1 by omega) (zB R ori (hU.union hV) k (by omega) x)) =
 zv R (3-k) ⟨λ p=>⟨⟨p.1,Or.inl p.2.1⟩,p.2⟩,(csv.subtype_mk _).subtype_mk _⟩
  (zs (show 4-(k+1)=3-k by omega) (zB R ori (hU.inter hV) (k+1) (by omega) (uN R k hU hV x))):= by
 let X:=↥(U∪V);let U':Set X:=Subtype.val ⁻¹' U;let V':Set X:=Subtype.val ⁻¹' V;have hU'o:Ip U':=hU.preimage csv;have hV'o:Ip V':=hV.preimage csv;have hUV':U'∪V'=univ:=Set.eq_univ_iff_forall.mpr λ p=>p.2
 let eI:↥(U'∩V') ≃ₜ ↥(U∩V):=⟨⟨λ p=>⟨p.1.1,p.2⟩,λ p=>⟨⟨p.1,Or.inl p.2.1⟩,p.2⟩,λ _=>rfl,λ _=>rfl⟩,
  (csv.comp csv).subtype_mk _,(csv.subtype_mk _).subtype_mk _⟩
 let kU (m:ℕ):=zv R m ⟨eI.symm,eI.symm.continuous⟩;change (-1:R) ^ (k+1)•xe R (3-k) U' V' hU'o hV'o hUV'
  ((show (3-k)+1=4-k by omega) ▸ zB R ori (hU.union hV) k (by omega) x) =
  kU (3-k) ((show 4-(k+1)=3-k by omega) ▸ zB R ori (hU.inter hV) (k+1) (by omega) (uN R k hU hV x))
 refine inductionOn' x λ a=>?_
 obtain ⟨K,L,hKc,hLc,hKU,hLV,hEq⟩:=zH hU hV a.hK a.hKU
 have hx':(mk'' a:y8 R k (U∪V))=yL (K∪L) (hKc.union hLc) (uSU hKU hLV) (zD ⟨a.φ,hEq ▸ a.hφ⟩):=
  qSd ⟨K∪L,hKc.union hLc,uSU hKU hLV,by rw[hEq],sRf,by rw[sSf];exact sZ _⟩
 rw[hx',wh k hU hV hKc hLc hKU hLV a.φ (hEq ▸ a.hφ)];let W:Fin 3->Set X:=![Subtype.val ⁻¹' (U \ L),Subtype.val ⁻¹' (V \ K),U'∩V']
 have hWo:∀ i:Fin 3,Ip (W i):=λ i=> by
  fin_cases i
  · exact (hU.sdiff hLc.isClosed).preimage csv
  · exact (hV.sdiff hKc.isClosed).preimage csv
  · exact hU'o.inter hV'o
 have hWc:∀ p:X,∃ i:Fin 3,p∈W i:=λ p=> by
  rcases p.2 with hpU|hpV
  · by_cases hpV:p.1∈V;exact ⟨2,hpU,hpV⟩;exact ⟨0,hpU,λ h=>hpV (hLV h)⟩
  · by_cases hpU:p.1∈U;exact ⟨2,hpU,hpV⟩;exact ⟨1,hpV,λ h=>hpU (hKU h)⟩
 let z0:=(zo R ori (hU.union hV) (hKc.union hLc) (uSU hKU hLV));obtain ⟨z,hz0⟩:∃ z:y6 R 4 X (Subtype.val ⁻¹' (K∪L)ᶜ),zD z=z0:=inductionOn' z0 λ z=>⟨z,rfl⟩;let z':=zM R W hWo hWc 4 z.1
 have hdec:∃ z₁ z₂ z₃:SC R 4 X,z₁∈sc R 4 X (W 0)/\z₂∈sc R 4 X (W 1)/\z₃∈sc R 4 X (W 2)/\z₁+z₂+z₃=z':=
  wC W (yF W hWo hWc 4 z.1)
 obtain ⟨z₁,z₂,z₃,hz1,hz2,hz3,tw⟩:=hdec
 have hbd_z':sB R 3 X z'∈sc R 3 X (Subtype.val ⁻¹' (K∪L)ᶜ):= by dsimp only[z'];rw[yt];exact zp W hWo hWc z.2
 have hrel_z':(zD ⟨z',hbd_z'⟩:RH R 4 X (Subtype.val ⁻¹' (K∪L)ᶜ))=zD z:= by
  rw[<- sub_eq_zero,← sQsb]
  exact (sQz _).mpr (by
   change z'-z.1∈w1 R 4 X (Subtype.val ⁻¹' (K∪L)ᶜ)
   refine Submodule.mem_sup.mpr ⟨-sB R 4 X (sD R W hWo hWc 4 z.1),
    ⟨-sD R W hWo hWc 4 z.1,by rw[map_neg]⟩,
    -sD R W hWo hWc 3 (sB R 3 X z.1),
    sN _ (zy W hWo hWc z.2),?_⟩
   have hz'_eq:z'=z.1-sB R 4 X (sD R W hWo hWc 4 z.1)-sD R W hWo hWc 3 (sB R 3 X z.1):=rfl
   rw[hz'_eq];abel)
 have gZ:z₁∈sc R 4 X (Subtype.val ⁻¹' Lᶜ):=
  sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,λ _ ⟨t,ht⟩=>(hσ ⟨t,ht⟩).2,rfl⟩) hz1
 have gY:z₂∈sc R 4 X (Subtype.val ⁻¹' Kᶜ):=
  sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,λ _ ⟨t,ht⟩=>(hσ ⟨t,ht⟩).2,rfl⟩) hz2
 have hz1_U:z₁∈sc R 4 X U':=
  sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,λ _ ⟨t,ht⟩=>(hσ ⟨t,ht⟩).1,rfl⟩) hz1
 have hz2_V:z₂∈sc R 4 X V':=
  sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,λ _ ⟨t,ht⟩=>(hσ ⟨t,ht⟩).1,rfl⟩) hz2
 have hz3_U:z₃∈sc R 4 X U':=
  sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,λ _ ⟨t,ht⟩=>(hσ ⟨t,ht⟩).1,rfl⟩) hz3
 have hz3_V:z₃∈sc R 4 X V':=
  sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,λ _ ⟨t,ht⟩=>(hσ ⟨t,ht⟩).2,rfl⟩) hz3
 let ιX:C(X,M):=iM;let φA:=zC Kᶜ a.φ;let φB:=zT Kᶜ a.φ
 have hθ':a.φ∈z6 R k M (Kᶜ∩Lᶜ):= by rw[<- Set.compl_union,← hEq];exact a.hφ.1
 have hδeq:z5 R k M φA=z5 R k M φB:=
  sub_eq_zero.mp (by rw[<- mSb,zd,show z5 R k M a.φ=0 from a.hφ.2])
 have hφA_K:(λ J=>φA (ιX.comp J))∈z6 R k X (Subtype.val ⁻¹' Kᶜ):=
  λ J hσ=>zr Kᶜ a.φ _ λ y ⟨t,ht⟩=>ht ▸ hσ ⟨t,rfl⟩
 have hφB_L:(λ J=>φB (ιX.comp J))∈z6 R k X (Subtype.val ⁻¹' Lᶜ):=
  λ J hσ=>zm Kᶜ Lᶜ hθ' _ λ y ⟨t,ht⟩=>ht ▸ hσ ⟨t,rfl⟩
 have hk4:k+(4-k)=4:= by omega
 have jJ:zI R k (4-k) (λ J=>a.φ (ιX.comp J)) (cast (cG (SC R · X) hk4.symm) z') =
  zI R k (4-k) (λ J=>φA (ιX.comp J)) (cast (cG (SC R · X) hk4.symm) (z₁+z₃)) +
  (-zI R k (4-k) (λ J=>φB (ιX.comp J)) (cast (cG (SC R · X) hk4.symm) (z₂+z₃))):= by
  have h1:(λ J=>a.φ (ιX.comp J))=(λ J=>φA (ιX.comp J))-(λ J=>φB (ιX.comp J)):= by ext J;exact (cSA (zd Kᶜ a.φ) _).symm
  rw[h1,show ∀ (f g:SS k X->R) c,zI R k (4-k) (f-g) c=zI R k (4-k) f c-zI R k (4-k) g c from λ f g c=> by
   rw[sEN,xR,show -g=(-1:R)•g by simp,x8];simp[sub_eq_add_neg]]
  have hs1:cast (cG (SC R · X) hk4.symm) z'=cast (cG (SC R · X) hk4.symm) (z₁+z₃)+cast (cG (SC R · X) hk4.symm) z₂:= by
   rw[show z'=(z₁+z₃)+z₂ by rw[<- tw];abel];exact yx hk4 (z₁+z₃) z₂
  have hs2:cast (cG (SC R · X) hk4.symm) z'=cast (cG (SC R · X) hk4.symm) (z₂+z₃)+cast (cG (SC R · X) hk4.symm) z₁:= by
   rw[show z'=(z₂+z₃)+z₁ by rw[<- tw];abel];exact yx hk4 (z₂+z₃) z₁
  calc zI R k (4-k) (λ J=>φA (ιX.comp J)) (cast (cG (SC R · X) hk4.symm) z') - zI R k (4-k) (λ J=>φB (ιX.comp J)) (cast (cG (SC R · X) hk4.symm) z')
   = zI R k (4-k) (λ J=>φA (ιX.comp J)) (cast (cG (SC R · X) hk4.symm) (z₁+z₃)+cast (cG (SC R · X) hk4.symm) z₂) - zI R k (4-k) (λ J=>φB (ιX.comp J)) (cast (cG (SC R · X) hk4.symm) (z₂+z₃)+cast (cG (SC R · X) hk4.symm) z₁):= by rw[<- hs1,← hs2]
   _= _:= by rw[mA1,mA1,zz hφA_K (yN hk4 gY),zz hφB_L (yN hk4 gZ)];simp[sub_eq_add_neg]
 have kP:∀ θ:SS k M->R,z5 R k X (λ J=>θ (ιX.comp J))=λ J=>z5 R k M θ (ιX.comp J):=λ _=>rfl
 have heq3:k+(3-k)+1=4:= by omega
 have heq3':k+1+(3-k)=4:= by omega
 have heq3s:k+(3-k+1)=4:= by omega
 have jy:sB R (3-k) X (zI R k (3-k+1) (λ J=>φA (ιX.comp J)) (cast (cG (SC R · X) heq3s.symm) (z₁+z₃))) =
  (-1:R) ^ (k+1)•zI R (k+1) (3-k) (λ J=>z5 R k M φA (ιX.comp J)) (cast (cG (SC R · X) heq3'.symm) z₃):= by
  have hK_sub:Subtype.val ⁻¹' (K∪L)ᶜ⊆(Subtype.val ⁻¹' Kᶜ:Set X):=λ _ h=>(cCm uL) h
  have h2:sB R 3 X (z₁+z₃)∈sc R 3 X (Subtype.val ⁻¹' Kᶜ):= by
   rw[show z₁+z₃=z'-z₂ by rw[<- tw];abel,mSb]
   exact sSb _ (sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,hσ.trans hK_sub,rfl⟩) hbd_z') (ys gY)
  have hδL:(λ J=>z5 R k M φA (ιX.comp J))∈z6 R (k+1) X (Subtype.val ⁻¹' Lᶜ):= by rw[hδeq];exact λ J hσ=>zE (zm Kᶜ Lᶜ hθ') _ λ y ⟨t,ht⟩=>ht ▸ hσ ⟨t,rfl⟩
  exact xB hk (λ J=>φA (ιX.comp J)) hφA_K (by rw[kP];exact hδL) z₁ z₃ gZ h2
 have kX:sB R 3 X z₃∈sc R 3 X (Subtype.val ⁻¹' (K∩L)ᶜ):= by
  have heq:z₃=z'-z₁ - z₂:= by rw[<- tw];abel
  rw[heq,mSb,mSb];have h0:Subtype.val ⁻¹' (K∪L)ᶜ⊆(Subtype.val ⁻¹' (K∩L)ᶜ:Set X):=λ _ h=>(cCm (inter_subset_left.trans uL)) h;have h1:W 0⊆Subtype.val ⁻¹' (K∩L)ᶜ:=λ _ hp hKL=>hp.2 hKL.2;have h2:W 1⊆Subtype.val ⁻¹' (K∩L)ᶜ:=λ _ hp hKL=>hp.2 hKL.1
  exact sSb _ (sSb _
   (sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,hσ.trans h0,rfl⟩) hbd_z')
   (sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,hσ.trans h1,rfl⟩) (ys hz1)))
   (sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,hσ.trans h2,rfl⟩) (ys hz2))
 let z3I:SC R 4 ↥(U'∩V'):=zY z₃ hz3;have gu:sM R 4 iM z3I=z₃:=y1 z₃ hz3
 have kQ:sB R 3 ↥(U'∩V') z3I∈sc R 3 ↥(U'∩V') (Subtype.val ⁻¹' (Subtype.val ⁻¹' (K∩L)ᶜ)):= by
  rw[msI];intro J hσ
  have hne:(sM R 3 iM (sB R 3 ↥(U'∩V') z3I)) ((iM:C(↥(U'∩V'),X)).comp J) ≠ 0:= by
   have hsum':∀ d:SC R 3 ↥(U'∩V'),(sM R 3 iM d) ((iM:C(↥(U'∩V'),X)).comp J)=d J:=λ d=> by
    induction d using fIL with
    | zero=>simp
    | add _ _ ha hb=>rw[mA1];simp[ha,hb]
    | single n r=>
     rw[show Finsupp.single n r=r•sG n by ext;simp[sG,Finsupp.single_apply],mS1,sMg]
     simp only[sG,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
     by_cases h:n=J
     · subst h;simp
     · rw[if_neg (λ he=>h (cE λ t=>zN (zN (cG (λ f:SS 3 X=>(f t).1) he)))),if_neg h]
   rw[hsum' (sB R 3 ↥(U'∩V') z3I)];exact fMp hσ
  have hmb:sM R 3 (iM:C(↥(U'∩V'),X)) (sB R 3 ↥(U'∩V') z3I)=sB R 3 X z₃:= by rw[yo (R:=R) (k:=3) (iM:C(↥(U'∩V'),X)) z3I];exact cG (sB R 3 X) gu
  rw[hmb] at hne;intro y ⟨t,ht⟩;exact ht ▸ msI.mp kX ((iM:C(↥(U'∩V'),X)).comp J) (Finsupp.mem_support_iff.mpr hne) ⟨t,rfl⟩
 have hz3I_eq:=we ori hU hV hKc hLc hKU hLV eI (λ _=>rfl) z' z₁ z₂ z₃ tw hz1 hz2 hbd_z' kX (hrel_z'.trans hz0) z3I gu kQ;let δφA:=z5 R k M φA;have hδφA_c:z5 R (k+1) M δφA=0:=lF (zf R k M) _;have hδφA_K:δφA∈z6 R (k+1) M Kᶜ:=zE (zr Kᶜ a.φ)
 have hδφA_L:δφA∈z6 R (k+1) M Lᶜ:= by
  change z5 R k M φA∈_;rw[hδeq];exact zE (zm Kᶜ Lᶜ hθ')
 have kI:sB R 3 X z₃∈sc R 3 X (Subtype.val ⁻¹' Kᶜ)⊔sc R 3 X (Subtype.val ⁻¹' Lᶜ):= by
  have heq:z₃=z'-z₁ - z₂:= by rw[<- tw];abel
  rw[heq,mSb,mSb];refine sSb _ (sSb _ (sMl ?_) (sMr ?_)) (sMl ?_)
  · exact sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,λ _ ⟨t,ht⟩ hK=>hσ ⟨t,ht⟩ (Or.inl hK),rfl⟩) hbd_z'
  · exact sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,λ _ ⟨t,ht⟩=>(hσ ⟨t,ht⟩).2,rfl⟩) (ys hz1)
  · exact sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,λ _ ⟨t,ht⟩=>(hσ ⟨t,ht⟩).2,rfl⟩) (ys hz2)
 let D_KL:=yG (R:=R) Kᶜ Lᶜ hKc.isClosed.isOpen_compl hLc.isClosed.isOpen_compl;let e:SS k M->R:=λ j=>z4 R (k+1) δφA (D_KL k (sG j))
 have hψ_K:e∈z6 R k M Kᶜ:=λ j hτ=> by
  change z4 R (k+1) δφA (D_KL k (sG j))=0;rw[yC Kᶜ Lᶜ _ _ k (Or.inl (sSp ⟨j,hτ,rfl⟩)),evalChain_zero_right]
 have hψ_L:e∈z6 R k M Lᶜ:=λ j hτ=> by
  change z4 R (k+1) δφA (D_KL k (sG j))=0;rw[yC Kᶜ Lᶜ _ _ k (Or.inr (sSp ⟨j,hτ,rfl⟩)),evalChain_zero_right]
 let ιI:C(↥(U'∩V'),X):=iM;let ιIM:C(↥(U'∩V'),M):=ιX.comp ιI
 have gd:z9 K L hKc hLc a.φ=δφA-z5 R k M e:=funext λ J=> by
  change z4 R (k+1) δφA (xE Kᶜ Lᶜ _ _ (k+1) (sG J))=δφA J-z5 R k M e J
  have hf:xE (R:=R) Kᶜ Lᶜ hKc.isClosed.isOpen_compl hLc.isClosed.isOpen_compl (k+1) (sG J) =
   sG J-sB R (k+1) M (D_KL (k+1) (sG J))-D_KL k (sB R k M (sG J)):=rfl
  rw[hf,yP,yP,zk,y7,hδφA_c,xV,sZ0]
  have kS:z4 R (k+1) δφA (D_KL k (sB R k M (sG J)))=z5 R k M e J:= by
   have hl:z4 R (k+1) δφA (D_KL k (sB R k M (sG J)))=∑ i:Fin (k+2),(-1:R) ^ i.1*e (z8 i J):= by
    rw[sBg,mSm,zl]
    exact fC rfl λ i _=> by rw[mS1,y0]
   rw[hl];rfl
  rw[kS]
 have hraw_K:z9 K L hKc hLc a.φ∈z6 R (k+1) M Kᶜ:=λ J hσ=> by
  change z4 R (k+1) δφA (xE Kᶜ Lᶜ _ _ (k+1) (sG J))=0;rw[yg Kᶜ Lᶜ _ _ (k+1) (Or.inl (sSp ⟨J,hσ,rfl⟩)),zk];exact hδφA_K J hσ
 have hraw_L:z9 K L hKc hLc a.φ∈z6 R (k+1) M Lᶜ:=λ J hσ=> by
  change z4 R (k+1) δφA (xE Kᶜ Lᶜ _ _ (k+1) (sG J))=0;rw[yg Kᶜ Lᶜ _ _ (k+1) (Or.inr (sSp ⟨J,hσ,rfl⟩)),zk];exact hδφA_L J hσ
 have hraw_c:z5 R (k+1) M (z9 K L hKc hLc a.φ)=0:= by rw[gd,mSb,hδφA_c,show z5 R (k+1) M (z5 R k M e)=0 from lF (zf R k M) e,sSf]
 have hcap_u:zI R k (3-k+1) (λ J=>φA (ιX.comp J)) (cast (cG (SC R · X) heq3s.symm) (z₁+z₃))∈sc R (3-k+1) X U':=
  wD _ (yN heq3s (sA _ hz1_U hz3_U))
 have hcap_v:-zI R k (3-k+1) (λ J=>φB (ιX.comp J)) (cast (cG (SC R · X) heq3s.symm) (z₂+z₃))∈sc R (3-k+1) X V':=
  sN _ (wD _ (yN heq3s (sA _ hz2_V hz3_V)))
 have jc:sM R (k+1+(3-k)) ιI (cast (cG (SC R · ↥(U'∩V')) heq3'.symm) z3I)=cast (cG (SC R · X) heq3'.symm) z₃:=
  (wm heq3' ιI z3I).trans (cG _ gu)
 have gj:=xY heq3' z₃ kI δφA hδφA_K hδφA_L hδφA_c _ jc;have qc:=xY heq3' z₃ kI (z9 K L hKc hLc a.φ) hraw_K hraw_L hraw_c _ jc
 have hdual_eq:(show (3-k)+1=4-k by omega) ▸ zB R ori (hU.union hV) k (by omega)
  (yL (K∪L) (hKc.union hLc) (uSU hKU hLV) (zD ⟨a.φ,hEq ▸ a.hφ⟩)) =
  zD ⟨zI R k (3-k+1) (λ J=>φA (ιX.comp J)) (cast (cG (SC R · X) heq3s.symm) (z₁+z₃)) +
   (-zI R k (3-k+1) (λ J=>φB (ιX.comp J)) (cast (cG (SC R · X) heq3s.symm) (z₂+z₃))),
   by
    change sB R (3-k) X _=0;rw[mA1,map_neg,jy]
    have hbd_v:sB R (3-k) X (zI R k (3-k+1) (λ J=>φB (ιX.comp J)) (cast (cG (SC R · X) heq3s.symm) (z₂+z₃))) =
     (-1:R) ^ (k+1)•zI R (k+1) (3-k) (λ J=>δφA (ιX.comp J)) (cast (cG (SC R · X) heq3'.symm) z₃):= by
     have gV:Subtype.val ⁻¹' (K∪L)ᶜ⊆(Subtype.val ⁻¹' Lᶜ:Set X):=λ _ h=>(cCm uR) h
     have h2:sB R 3 X (z₂+z₃)∈sc R 3 X (Subtype.val ⁻¹' Lᶜ):= by
      rw[show z₂+z₃=z'-z₁ by rw[<- tw];abel,mSb]
      exact sSb _ (sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,hσ.trans gV,rfl⟩) hbd_z') (ys gZ)
     have hδK:(λ J=>z5 R k M φB (ιX.comp J))∈z6 R (k+1) X (Subtype.val ⁻¹' Kᶜ):= by rw[<- hδeq];exact λ J hσ=>hδφA_K _ λ y ⟨t,ht⟩=>ht ▸ hσ ⟨t,rfl⟩
     have h:=xB hk (λ J=>φB (ιX.comp J)) hφB_L (by rw[kP];exact hδK) z₂ z₃ gY h2
     rwa [kP,← hδeq] at h
    rw[hbd_v];exact sAN _⟩:= by
  rw[yZ]
  change ((show (3-k)+1=4-k by omega) ▸ yc R k (4-k) X _ _ ((show k+(4-k)=4 by omega) ▸ z0))=_
  rw[show z0=zD ⟨z',hbd_z'⟩ from (hrel_z'.trans hz0).symm];have hcast_rcap:∀ {a b:ℕ} (hab:a=b) (hka:k+a=4) (hkb:k+b=4)
   (η:RC R k X (Subtype.val ⁻¹' (K∪L)ᶜ)) (w:y6 R 4 X (Subtype.val ⁻¹' (K∪L)ᶜ)),
   (hab ▸ yc R k b X (Subtype.val ⁻¹' (K∪L)ᶜ) η (hkb.symm ▸ zD w):SH R a X) =
   yc R k a X (Subtype.val ⁻¹' (K∪L)ᶜ) η (hka.symm ▸ zD w):=λ hab _ _ _ _=> by subst hab;rfl
  rw[hcast_rcap (show (3-k)+1=4-k by omega) heq3s hk4]
  obtain ⟨hbz,hqz⟩:=x6 heq3s ⟨z',hbd_z'⟩;rw[<- hqz]
  have hs0:zI R k (3-k+1) (λ J=>a.φ (ιX.comp J)) (cast (cG (SC R · X) heq3s.symm) z')∈y2 R (3-k+1) X:= by
   have hcs:∀ {a b:ℕ} (ha:k+a=4) (hb:k+b=4) (hab:a=b)
    (f:SS k X->R) (g1 g2:SS k X->R) (c1 c2:SC R 4 X),
    zI R k b f (cast (cG (SC R · X) hb.symm) z') =
     zI R k b g1 (cast (cG (SC R · X) hb.symm) c1)+-zI R k b g2 (cast (cG (SC R · X) hb.symm) c2) ->
    zI R k a f (cast (cG (SC R · X) ha.symm) z') =
     zI R k a g1 (cast (cG (SC R · X) ha.symm) c1)+-zI R k a g2 (cast (cG (SC R · X) ha.symm) c2):= by
    rintro a b ha hb rfl;exact λ _ _ _ _ _ h=>h
   rw[hcs heq3s hk4 (by omega) _ _ _ _ _ jJ]
   change sB R (3-k) X _=0;rw[mA1,map_neg,jy];have gV:Subtype.val ⁻¹' (K∪L)ᶜ⊆(Subtype.val ⁻¹' Lᶜ:Set X):=λ _ h=>(cCm uR) h
   have h2:sB R 3 X (z₂+z₃)∈sc R 3 X (Subtype.val ⁻¹' Lᶜ):= by
    rw[show z₂+z₃=z'-z₁ by rw[<- tw];abel,mSb]
    exact sSb _ (sMn (by rintro _ ⟨J,hσ,rfl⟩;exact ⟨J,hσ.trans gV,rfl⟩) hbd_z') (ys gZ)
   have hδK:(λ J=>z5 R k M φB (ιX.comp J))∈z6 R (k+1) X (Subtype.val ⁻¹' Kᶜ):= by rw[<- hδeq];exact λ J hσ=>hδφA_K _ λ y ⟨t,ht⟩=>ht ▸ hσ ⟨t,rfl⟩
   have h:=xB hk (λ J=>φB (ιX.comp J)) hφB_L (by rw[kP];exact hδK) z₂ z₃ gY h2
   rw[kP,<- hδeq] at h;rw[h];exact sAN _
  refine (xp ιX (λ _ h=>h) a.φ (show a.φ∈yB R k M (K∪L)ᶜ from hEq ▸ a.hφ) ⟨cast (cG (SC R · X) heq3s.symm) z',hbz⟩ hs0).trans (cA zD (zN ?_))
  have hcs:∀ {a b:ℕ} (ha:k+a=4) (hb:k+b=4) (hab:a=b)
   (f:SS k X->R) (g1 g2:SS k X->R) (c1 c2:SC R 4 X),
   zI R k b f (cast (cG (SC R · X) hb.symm) z') =
    zI R k b g1 (cast (cG (SC R · X) hb.symm) c1)+-zI R k b g2 (cast (cG (SC R · X) hb.symm) c2) ->
   zI R k a f (cast (cG (SC R · X) ha.symm) z') =
    zI R k a g1 (cast (cG (SC R · X) ha.symm) c1)+-zI R k a g2 (cast (cG (SC R · X) ha.symm) c2):= by
   rintro a b ha hb rfl;exact λ _ _ _ _ _ h=>h
  exact hcs heq3s hk4 (by omega) _ _ _ _ _ jJ
 rw[hdual_eq]
 rw[wJ hU'o hV'o hUV' _ _ hcap_u hcap_v _ ((-1:R) ^ (k+1)•zI R (k+1) (3-k) (λ J=>δφA (ιIM.comp J)) (cast (cG (SC R · ↥(U'∩V')) heq3'.symm) z3I))
  (by
   rw[jy,mS1]
   have hsm:sM R (3-k) ιI (zI R (k+1) (3-k) (λ J=>δφA (ιIM.comp J)) (cast (cG (SC R · ↥(U'∩V')) heq3'.symm) z3I)) =
    zI R (k+1) (3-k) (λ J=>δφA (ιX.comp J)) (cast (cG (SC R · X) heq3'.symm) z₃):= by
    have:=wq (R:=R) (k:=k+1) (l:=3-k) ιI (λ j=>δφA (ιX.comp j)) (cast (cG (SC R · ↥(U'∩V')) heq3'.symm) z3I)
    rw[jc] at this;exact this
   exact cG ((-1:R) ^ (k+1)•·) hsm)
  (sSm _ _ gj)]
 rw[show (zD ⟨(-1:R) ^ (k+1)•zI R (k+1) (3-k) (λ J=>δφA (ιIM.comp J)) (cast (cG (SC R · ↥(U'∩V')) heq3'.symm) z3I),sSm _ _ gj⟩:SH R (3-k) ↥(U'∩V')) =
  (-1:R) ^ (k+1)•zD ⟨zI R (k+1) (3-k) (λ J=>δφA (ιIM.comp J)) (cast (cG (SC R · ↥(U'∩V')) heq3'.symm) z3I),gj⟩ from rfl]
 rw[sSL,<- sPA,show (k+1)+(k+1)=2*(k+1) by ring,pow_mul,neg_one_sq,sPO,oS]
 have hheq:=vS hk z₃ kI δφA (z9 K L hKc hLc a.φ) e hψ_K hψ_L (by rw[gd];abel) _ jc gj qc
 refine (hheq.trans ?_)
 refine Eq.symm (by
  rw[yZ];obtain ⟨hbq,hq⟩:=x6 heq3' ⟨z3I,kQ⟩
  have ju:z9 K L hKc hLc a.φ∈yB R (k+1) M (K∩L)ᶜ:= by
   unfold z9;exact yz K L hKc hLc a.φ (hEq ▸ a.hφ)
  have h1:=w7 (show 4-(k+1)=3-k by omega) heq3' (by omega) eI ιIM (λ _=>rfl) (λ _ hp=>hp) (zD ⟨z9 K L hKc hLc a.φ,ju⟩) (zo R ori (hU.inter hV) (hKc.inter_right hLc.isClosed) (iSI hKU hLV))
  rw[h1,hz3I_eq,<- hq]
  exact xp ιIM (λ _ h=>h) (z9 K L hKc hLc a.φ) ju ⟨cast (cG (SC R · ↥(U'∩V')) heq3'.symm) z3I,hbq⟩ qc)
lemma xL (ori:ROr R M) {U V:Set M} (hU:Ip U) (hV:Ip V)
 (hpiU:zF R ori U hU) (hpiV:zF R ori V hV) (hpiI:zF R ori (U∩V) (hU.inter hV))
 (k:ℕ) (hklt:k < 4)
 (kU:∀ m:ℕ,SH R m ↥(U∩V) ≃ₗ[R] SH R m ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)))
 (hhToI:∀ m x,kU m x=zv R m ⟨λ p=>⟨⟨p.1,Or.inl p.2.1⟩,p.2⟩,(csv.subtype_mk _).subtype_mk _⟩ x)
 (kB:∀ m:ℕ,(SH R m ↥U × SH R m ↥V) ≃ₗ[R] (SH R m ↥(Subtype.val ⁻¹' U:Set ↥(U∪V)) × SH R m ↥(Subtype.val ⁻¹' V:Set ↥(U∪V))))
 (kV:∀ (j:ℕ) (hj:j<=4) (x:y8 R j (U∩V)),
  kB (4-j) (zB R ori hU j hj (y5 R j U V x).1,zB R ori hV j hj (y5 R j U V x).2) =
  y4 R (4-j) (Subtype.val ⁻¹' U:Set ↥(U∪V)) (Subtype.val ⁻¹' V:Set ↥(U∪V)) (kU (4-j) (zB R ori (hU.inter hV) j hj x)))
 (jB:∀ (j:ℕ) (hj:j<=4) (p:y8 R j U × y8 R j V),
  zB R ori (hU.union hV) j hj (xm R j U V p) =
  xM R (4-j) (Subtype.val ⁻¹' U:Set ↥(U∪V)) (Subtype.val ⁻¹' V:Set ↥(U∪V)) (kB (4-j) (zB R ori hU j hj p.1,zB R ori hV j hj p.2))) :
 fB (zB R ori (hU.union hV) k (by omega)):= by
 let X:=↥(U∪V);let U':Set X:=Subtype.val ⁻¹' U;let V':Set X:=Subtype.val ⁻¹' V;have hU'o:Ip U':=hU.preimage csv;have hV'o:Ip V':=hV.preimage csv;have hUV':U'∪V'=univ:=Set.eq_univ_iff_forall.mpr λ p=>p.2
 have hk:k<=4:= by omega
 let sgn:R:=(-1:R) ^ (k+1)
 have eq4:4-(k+1)=3-k:= by omega
 have eq3:(3-k)+1=4-k:= by omega
 let dI (j:ℕ) (hj:j<=4):y8 R j (U∩V) →ₗ[R] SH R (4-j) ↥(U'∩V'):=(kU (4-j)).toLinearMap.comp (zB R ori (hU.inter hV) j hj)
 let dP (j:ℕ) (hj:j<=4):y8 R j U × y8 R j V →ₗ[R] SH R (4-j) ↥U' × SH R (4-j) ↥V':=
  (kB (4-j)).toLinearMap.comp (LinearMap.prodMap (zB R ori hU j hj) (zB R ori hV j hj))
 let cX:SH R (4-k) X →ₗ[R] SH R ((3-k)+1) X:=zs eq3.symm;let cI:SH R (4-(k+1)) ↥(U'∩V') →ₗ[R] SH R (3-k) ↥(U'∩V'):=zs eq4
 let cP:(SH R (4-(k+1)) ↥U' × SH R (4-(k+1)) ↥V') →ₗ[R] (SH R (3-k) ↥U' × SH R (3-k) ↥V'):=
  wY eq4
 have hc1:=λ x=>kV k hk x;have hc2:=λ p=>jB k hk p
 have hc3:∀ x,(cI.comp (dI (k+1) (by omega))) (uN R k hU hV x) =
  (sgn•(xe R (3-k) U' V' hU'o hV'o hUV').comp cX) (zB R ori (hU.union hV) k hk x):=λ x=> by
  have h:=(x4 ori hU hV k hklt x).symm;rw[<- wZ eq4,← hhToI (4-(k+1))] at h;exact h
 have hc4:∀ x,(cP.comp (dP (k+1) (by omega))) (y5 R (k+1) U V x) =
  y4 R (3-k) U' V' ((cI.comp (dI (k+1) (by omega))) x):=λ x=> by
  have h:=kV (k+1) (by omega) x
  exact (cG (λ q=>(zs eq4 q.1,zs eq4 q.2)) h).trans (xr eq4 U' V' _)
 have hB4:∀ y,(sgn•(xe R (3-k) U' V' hU'o hV'o hUV').comp cX) y=0->∃ p,xM R (4-k) U' V' p=y:=λ y hy=> by
  have hy0:xe R (3-k) U' V' hU'o hV'o hUV' (cX y)=0:= by
   have h1:=cA ((-1:R) ^ (k+1)•·) hy;change (-1:R) ^ (k+1)•((-1:R) ^ (k+1)•xe R (3-k) U' V' hU'o hV'o hUV' (cX y))=(-1:R) ^ (k+1)•0 at h1
   rwa [sSL,← sPA,show (k+1)+(k+1)=2*(k+1) by ring,pow_mul,neg_one_sq,sPO,oS,sSZ] at h1
  obtain ⟨p,hp⟩:=xD R (3-k) U' V' hU'o hV'o hUV' (cX y) hy0
  exact ⟨(zs eq3 p.1,zs eq3 p.2),by
   rw[xz eq3 U' V' p,hp];exact xP eq3 y⟩
 exact xy (y5 R k U V) (xm R k U V) (uN R k hU hV) (y5 R (k+1) U V)
  (y4 R (4-k) U' V') (xM R (4-k) U' V')
  (sgn•(xe R (3-k) U' V' hU'o hV'o hUV').comp cX)
  (y4 R (3-k) U' V')
  (dI k hk) (dP k hk) (zB R ori (hU.union hV) k hk)
  (cI.comp (dI (k+1) (by omega))) (cP.comp (dP (k+1) (by omega)))
  hc1 hc2 hc3 hc4
  (xv k U V)
  (λ x hx=>yV k hU hV x hx)
  (λ x hx=>xl k hU hV x hx)
  (λ p hp=>xZ R (4-k) U' V' hU'o hV'o hUV' p hp)
  hB4
  (λ y=> by simp[map_smul,yK])
  ((kU (4-k)).bijective.comp (hpiI.1 k hk) |>.2)
  ((kB (4-k)).bijective.comp (Function.Bijective.prodMap (hpiU.1 k hk) (hpiV.1 k hk)))
  ((x7 eq4).comp ((kU (4-(k+1))).bijective.comp (hpiI.1 (k+1) (by omega))))
  (((Function.Bijective.prodMap (x7 eq4) (x7 eq4)).comp
   ((kB (4-(k+1))).bijective.comp (Function.Bijective.prodMap (hpiU.1 (k+1) (by omega)) (hpiV.1 (k+1) (by omega))))).1)
lemma wf {R:Type*}[CR R]{M:Type*}[TS M][T2Space M][CS E4 M]
 (ori:ROr R M) {U V:Set M} (hU:Ip U) (hV:Ip V)
 (hpiU:zF R ori U hU) (hpiV:zF R ori V hV) (hpiI:zF R ori (U∩V) (hU.inter hV))
 (eU:↥(Subtype.val ⁻¹' U:Set ↥(U∪V)) ≃ₜ ↥U) (heU:∀ p,(eU p).1=p.1.1)
 (eV:↥(Subtype.val ⁻¹' V:Set ↥(U∪V)) ≃ₜ ↥V) (heV:∀ p,(eV p).1=p.1.1)
 (eI:↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)) ≃ₜ ↥(U∩V)) (heI:∀ p,(eI p).1=p.1.1)
 (hToU4:SH R 4 ↥U ≃ₗ[R] SH R 4 ↥(Subtype.val ⁻¹' U:Set ↥(U∪V)))
 (hhU:∀ y,hToU4 y=zv R 4 ⟨eU.symm,eU.symm.continuous⟩ y)
 (hToV4:SH R 4 ↥V ≃ₗ[R] SH R 4 ↥(Subtype.val ⁻¹' V:Set ↥(U∪V)))
 (hhV:∀ y,hToV4 y=zv R 4 ⟨eV.symm,eV.symm.continuous⟩ y)
 (hToI4:SH R 4 ↥(U∩V) ≃ₗ[R] SH R 4 ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)))
 (hhI:∀ y,hToI4 y=zv R 4 ⟨eI.symm,eI.symm.continuous⟩ y)
 (α:SH R 4 ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)))
 (hα:y4 R 4 (Subtype.val ⁻¹' U:Set ↥(U∪V)) (Subtype.val ⁻¹' V:Set ↥(U∪V)) α=0):α=0:= by
 let X:=↥(U∪V);let U':Set X:=Subtype.val ⁻¹' U;let V':Set X:=Subtype.val ⁻¹' V;let ιU':C(↥(U'∩V'),↥U'):=⟨λ p=>⟨p.1,p.2.1⟩,csv.subtype_mk _⟩;let ιV':C(↥(U'∩V'),↥V'):=⟨λ p=>⟨p.1,p.2.2⟩,csv.subtype_mk _⟩
 have hinj0:Function.Injective (y5 R 0 U V):=λ a b h=>sub_eq_zero.mp (vo (a-b) (by rw[mSb,h,sSf]))
 obtain ⟨x,hx⟩:=(hToI4.bijective.comp (hpiI.1 0 (by omega))).2 α
 have h1U:zB R ori hU 0 (by omega) ((y5 R 0 U V x).1)=0:= by
  have hf:zv R 4 ιU' α=0:=cG Prod.fst hα
  have h0U:hToU4 (zB R ori hU 0 (by omega) ((y5 R 0 U V x).1)) =
   zv R 4 ιU' (hToI4 (zB R ori (hU.inter hV) 0 (by omega) x)):= by
   rw[hhU,hhI]
   have hd:=zq ori (hU.inter hV) hU iL 0 (by omega) x
   change zv R 4 ⟨eU.symm,eU.symm.continuous⟩ (zB R ori hU 0 (by omega) (zi iL x))=_
   rw[<- hd]
   exact inductionOn' (zB R ori (hU.inter hV) 0 (by omega) x) λ z=>cA zD (zN (by
    change sM R 4 _ (sM R 4 _ z.1)=sM R 4 _ (sM R 4 _ z.1);rw[<- lC,← lC,← yR,← yR]
    exact cG (λ f:C(↥(U∩V),↥U')=>sM R 4 f z.1) (cE λ p=>Subtype.ext (Subtype.ext (by
     have h1:(eU (eU.symm ⟨p.1,p.2.1⟩)).1=p.1:=cG Subtype.val (eU.apply_symm_apply ⟨p.1,p.2.1⟩);have h2:(eI (eI.symm p)).1=p.1:=cG Subtype.val (eI.apply_symm_apply p)
     rw[heU] at h1;rw[heI] at h2;exact h1.trans h2.symm)))))
  exact hToU4.injective (h0U.trans (by rw[show hToI4 _=α from hx,hf];exact hToU4.map_zero.symm))
 have h1V:zB R ori hV 0 (by omega) ((y5 R 0 U V x).2)=0:= by
  have hs:-zv R 4 ιV' α=0:=cG Prod.snd hα
  have h0V:hToV4 (zB R ori hV 0 (by omega) ((y5 R 0 U V x).2)) =
   -zv R 4 ιV' (hToI4 (zB R ori (hU.inter hV) 0 (by omega) x)):= by
   rw[hhV,hhI]
   have hd:=zq ori (hU.inter hV) hV iR 0 (by omega) x
   change zv R 4 ⟨eV.symm,eV.symm.continuous⟩ (zB R ori hV 0 (by omega) (-zi iR x))=_
   rw[map_neg,map_neg,<- hd];congr 1
   exact inductionOn' (zB R ori (hU.inter hV) 0 (by omega) x) λ z=>cA zD (zN (by
    change sM R 4 _ (sM R 4 _ z.1)=sM R 4 _ (sM R 4 _ z.1);rw[<- lC,← lC,← yR,← yR]
    exact cG (λ f:C(↥(U∩V),↥V')=>sM R 4 f z.1) (cE λ p=>Subtype.ext (Subtype.ext (by
     have h1:(eV (eV.symm ⟨p.1,p.2.2⟩)).1=p.1:=cG Subtype.val (eV.apply_symm_apply ⟨p.1,p.2.2⟩);have h2:(eI (eI.symm p)).1=p.1:=cG Subtype.val (eI.apply_symm_apply p)
     rw[heV] at h1;rw[heI] at h2;exact h1.trans h2.symm)))))
  exact hToV4.injective (h0V.trans (by rw[show hToI4 _=α from hx,hs];exact hToV4.map_zero.symm))
 have hx0:x=0:=hinj0 (by
  rw[mZ];exact Prod.ext
   ((hpiU.1 0 (by omega)).1 (h1U.trans (mZ _).symm))
   ((hpiV.1 0 (by omega)).1 (h1V.trans (mZ _).symm)))
 rw[<- hx,hx0];simp[Function.comp_apply]
lemma w6 {R:Type*}[CR R]{M:Type*}[TS M][T2Space M][CS E4 M]
 (ori:ROr R M) {U V:Set M} (hU:Ip U) (hV:Ip V)
 (hpiU:zF R ori U hU) (hpiV:zF R ori V hV) (hpiI:zF R ori (U∩V) (hU.inter hV))
 (eU:↥(Subtype.val ⁻¹' U:Set ↥(U∪V)) ≃ₜ ↥U) (heU:∀ p,(eU p).1=p.1.1)
 (eV:↥(Subtype.val ⁻¹' V:Set ↥(U∪V)) ≃ₜ ↥V) (heV:∀ p,(eV p).1=p.1.1)
 (eI:↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)) ≃ₜ ↥(U∩V)) (heI:∀ p,(eI p).1=p.1.1)
 (jg:∀ m:ℕ,SH R m ↥U ≃ₗ[R] SH R m ↥(Subtype.val ⁻¹' U:Set ↥(U∪V)))
 (hhU:∀ m y,jg m y=zv R m ⟨eU.symm,eU.symm.continuous⟩ y)
 (jf:∀ m:ℕ,SH R m ↥V ≃ₗ[R] SH R m ↥(Subtype.val ⁻¹' V:Set ↥(U∪V)))
 (hhV:∀ m y,jf m y=zv R m ⟨eV.symm,eV.symm.continuous⟩ y)
 (kU:∀ m:ℕ,SH R m ↥(U∩V) ≃ₗ[R] SH R m ↥(Subtype.val ⁻¹' U∩Subtype.val ⁻¹' V:Set ↥(U∪V)))
 (hhI:∀ m y,kU m y=zv R m ⟨eI.symm,eI.symm.continuous⟩ y)
 (m:ℕ) (hm:4 < m):Sb (SH R m ↥(U∪V)):= by
 let X:=↥(U∪V);let U':Set X:=Subtype.val ⁻¹' U;let V':Set X:=Subtype.val ⁻¹' V;have hU'o:Ip U':=hU.preimage csv;have hV'o:Ip V':=hV.preimage csv;have hUV':U'∪V'=univ:=Set.eq_univ_iff_forall.mpr λ x=>x.2;have hU's:=hpiU.2.2 m hm;have hV's:=hpiV.2.2 m hm
 have hmv_inj:∀ (α:SH R (m-1) ↥(U'∩V')),y4 R (m-1) U' V' α=0->α=0:= by
  by_cases hm5:m=5
  · subst hm5;intro α hα
    exact wf ori hU hV hpiU hpiV hpiI eU heU eV heV eI heI (jg 4) (hhU 4) (jf 4) (hhV 4) (kU 4) (hhI 4) α hα
  · have hI's:=hpiI.2.2 (m-1) (by omega)
    intro α _;have hmz:=(kU (m-1)).symm.map_zero;exact (kU (m-1)).symm.injective (by rw[hmz];exact hI's.elim _ _)
 refine ⟨λ a b=>?_⟩
 suffices ∀ x:SH R m X,x=0 by rw[this a,this b]
 intro x
 have heq:m-1+1=m:= by omega
 have hc0:xe R (m-1) U' V' hU'o hV'o hUV' (heq.symm ▸ x)=0:=
  hmv_inj _ (yK R (m-1) U' V' hU'o hV'o hUV' _)
 obtain ⟨p,hp⟩:=xD R (m-1) U' V' hU'o hV'o hUV' (heq.symm ▸ x) hc0;have hU''s:Sb (SH R m ↥U'):=⟨λ a b=>(jg m).symm.injective (hU's.elim _ _)⟩;have hV''s:Sb (SH R m ↥V'):=⟨λ a b=>(jf m).symm.injective (hV's.elim _ _)⟩;have hp0:p=0:=Prod.ext ((xI heq hU''s).elim _ _) ((xI heq hV''s).elim _ _);rw[hp0,mZ] at hp
 have hz:∀ {a b:ℕ} (h:a=b) (y:SH R b X),(0:SH R a X)=h.symm ▸ y->y=0:= by rintro a _ rfl y hy;exact hy.symm
 exact hz heq x hp
lemma xk (ori:ROr R M) {U V:Set M} (hU:Ip U) (hV:Ip V)
 (hpiU:zF R ori U hU) (hpiV:zF R ori V hV) (hpiI:zF R ori (U∩V) (hU.inter hV)) :
 zF R ori (U∪V) (hU.union hV):= by
 let X:=↥(U∪V);let U':Set X:=Subtype.val ⁻¹' U;let V':Set X:=Subtype.val ⁻¹' V;have hU'o:Ip U':=hU.preimage csv;have hV'o:Ip V':=hV.preimage csv;have hUV':U'∪V'=univ:=Set.eq_univ_iff_forall.mpr λ x=>x.2
 let eU:↥U' ≃ₜ ↥U:=⟨⟨λ x=>⟨x.1.1,x.2⟩,λ x=>⟨⟨x.1,Or.inl x.2⟩,x.2⟩,λ _=>rfl,λ _=>rfl⟩,
  (csv.comp csv).subtype_mk _,(csv.subtype_mk _).subtype_mk _⟩
 let eV:↥V' ≃ₜ ↥V:=⟨⟨λ x=>⟨x.1.1,x.2⟩,λ x=>⟨⟨x.1,Or.inr x.2⟩,x.2⟩,λ _=>rfl,λ _=>rfl⟩,
  (csv.comp csv).subtype_mk _,(csv.subtype_mk _).subtype_mk _⟩
 let eI:↥(U'∩V') ≃ₜ ↥(U∩V):=⟨⟨λ x=>⟨x.1.1,x.2⟩,λ x=>⟨⟨x.1,Or.inl x.2.1⟩,x.2⟩,λ _=>rfl,λ _=>rfl⟩,
  (csv.comp csv).subtype_mk _,(csv.subtype_mk _).subtype_mk _⟩
 let jg (m:ℕ):SH R m ↥U ≃ₗ[R] SH R m ↥U':=lO
  (zv R m ⟨eU.symm,eU.symm.continuous⟩) (zv R m ⟨eU,eU.continuous⟩)
  (lE λ α=>inductionOn' α λ z=>cA zD (zN (by
   change sM R m _ (sM R m _ z.1)=z.1;rw[<- lC,← yR,show (⟨eU.symm,eU.symm.continuous⟩:C(↥U,↥U')).comp ⟨eU,eU.continuous⟩=zR _ from cE λ _=>rfl,sMi];rfl)))
  (lE λ α=>inductionOn' α λ z=>cA zD (zN (by
   change sM R m _ (sM R m _ z.1)=z.1;rw[<- lC,← yR,show (⟨eU,eU.continuous⟩:C(↥U',↥U)).comp ⟨eU.symm,eU.symm.continuous⟩=zR _ from cE λ _=>rfl,sMi];rfl)))
 let jf (m:ℕ):SH R m ↥V ≃ₗ[R] SH R m ↥V':=lO
  (zv R m ⟨eV.symm,eV.symm.continuous⟩) (zv R m ⟨eV,eV.continuous⟩)
  (lE λ α=>inductionOn' α λ z=>cA zD (zN (by
   change sM R m _ (sM R m _ z.1)=z.1;rw[<- lC,← yR,show (⟨eV.symm,eV.symm.continuous⟩:C(↥V,↥V')).comp ⟨eV,eV.continuous⟩=zR _ from cE λ _=>rfl,sMi];rfl)))
  (lE λ α=>inductionOn' α λ z=>cA zD (zN (by
   change sM R m _ (sM R m _ z.1)=z.1;rw[<- lC,← yR,show (⟨eV,eV.continuous⟩:C(↥V',↥V)).comp ⟨eV.symm,eV.symm.continuous⟩=zR _ from cE λ _=>rfl,sMi];rfl)))
 let kU (m:ℕ):SH R m ↥(U∩V) ≃ₗ[R] SH R m ↥(U'∩V'):=lO
  (zv R m ⟨eI.symm,eI.symm.continuous⟩) (zv R m ⟨eI,eI.continuous⟩)
  (lE λ α=>inductionOn' α λ z=>cA zD (zN (by
   change sM R m _ (sM R m _ z.1)=z.1;rw[<- lC,← yR,show (⟨eI.symm,eI.symm.continuous⟩:C(↥(U∩V),↥(U'∩V'))).comp ⟨eI,eI.continuous⟩=zR _ from cE λ _=>rfl,sMi];rfl)))
  (lE λ α=>inductionOn' α λ z=>cA zD (zN (by
   change sM R m _ (sM R m _ z.1)=z.1;rw[<- lC,← yR,show (⟨eI,eI.continuous⟩:C(↥(U'∩V'),↥(U∩V))).comp ⟨eI.symm,eI.symm.continuous⟩=zR _ from cE λ _=>rfl,sMi];rfl)))
 let kB (m:ℕ):(SH R m ↥U × SH R m ↥V) ≃ₗ[R] (SH R m ↥U' × SH R m ↥V'):=
  lO
   (LinearMap.prodMap (jg m).toLinearMap (jf m).toLinearMap)
   (LinearMap.prodMap (jg m).symm.toLinearMap (jf m).symm.toLinearMap)
   (lE λ p=>Prod.ext ((jg m).apply_symm_apply _) ((jf m).apply_symm_apply _))
   (lE λ p=>Prod.ext ((jg m).symm_apply_apply _) ((jf m).symm_apply_apply _))
 have kV:∀ (k:ℕ) (hk:k<=4) (x:y8 R k (U∩V)),
  kB (4-k) (zB R ori hU k hk (y5 R k U V x).1,zB R ori hV k hk (y5 R k U V x).2) =
  y4 R (4-k) U' V' (kU (4-k) (zB R ori (hU.inter hV) k hk x)):=λ k hk x=> by
  refine Prod.ext ?_ ?_
  · change zv R (4-k) ⟨eU.symm,eU.symm.continuous⟩ (zB R ori hU k hk (zi iL x)) =
     zv R (4-k) _ (zv R (4-k) ⟨eI.symm,eI.symm.continuous⟩ (zB R ori (hU.inter hV) k hk x))
    rw[<- zq ori (hU.inter hV) hU iL k hk x]
    exact inductionOn' (zB R ori (hU.inter hV) k hk x) λ z=>cA zD (zN (by
     change sM R _ _ (sM R _ _ z.1)=sM R _ _ (sM R _ _ z.1)
     rw[<- lC,← lC,← yR,← yR];rfl))
  · change zv R (4-k) ⟨eV.symm,eV.symm.continuous⟩ (zB R ori hV k hk (-zi iR x)) =
     -zv R (4-k) _ (zv R (4-k) ⟨eI.symm,eI.symm.continuous⟩ (zB R ori (hU.inter hV) k hk x))
    rw[map_neg,map_neg,<- zq ori (hU.inter hV) hV iR k hk x]
    congr 1;exact inductionOn' (zB R ori (hU.inter hV) k hk x) λ z=>cA zD (zN (by
     change sM R _ _ (sM R _ _ z.1)=sM R _ _ (sM R _ _ z.1)
     rw[<- lC,← lC,← yR,← yR];rfl))
 have jB:∀ (k:ℕ) (hk:k<=4) (p:y8 R k U × y8 R k V),
  zB R ori (hU.union hV) k hk (xm R k U V p) =
  xM R (4-k) U' V' (kB (4-k) (zB R ori hU k hk p.1,zB R ori hV k hk p.2)):=λ k hk ⟨x,y⟩=> by
  change zB R ori (hU.union hV) k hk (zi uL x+zi uR y) =
   zv R (4-k) iM (zv R (4-k) ⟨eU.symm,eU.symm.continuous⟩ (zB R ori hU k hk x)) +
   zv R (4-k) iM (zv R (4-k) ⟨eV.symm,eV.symm.continuous⟩ (zB R ori hV k hk y))
  rw[mA1,<- zq ori hU (hU.union hV) uL k hk x,
   ← zq ori hV (hU.union hV) uR k hk y]
  congr 1
  · exact inductionOn' (zB R ori hU k hk x) λ z=>cA zD (zN (by
     change sM R _ _ z.1=sM R _ _ (sM R _ _ z.1);rw[<- lC,← yR];rfl))
  · exact inductionOn' (zB R ori hV k hk y) λ z=>cA zD (zN (by
     change sM R _ _ z.1=sM R _ _ (sM R _ _ z.1);rw[<- lC,← yR];rfl))
 refine ⟨λ k hk=>?_,λ k hk=>?_,λ m hm=>?_⟩
 ·
  let dI (j:ℕ) (hj:j<=4):y8 R j (U∩V) →ₗ[R] SH R (4-j) ↥(U'∩V'):=(kU (4-j)).toLinearMap.comp (zB R ori (hU.inter hV) j hj)
  let dP (j:ℕ) (hj:j<=4):y8 R j U × y8 R j V →ₗ[R] SH R (4-j) ↥U' × SH R (4-j) ↥V':=
   (kB (4-j)).toLinearMap.comp (LinearMap.prodMap (zB R ori hU j hj) (zB R ori hV j hj))
  by_cases hk4:k=4
  · subst hk4
    exact xy (y5 R 4 U V) (xm R 4 U V) (0:y8 R 4 (U∪V) →ₗ[R] PUnit.{1}) (0:PUnit.{1} →ₗ[R] PUnit.{1})
     (y4 R 0 U' V') (xM R 0 U' V') (0:SH R 0 X →ₗ[R] PUnit.{1}) (0:PUnit.{1} →ₗ[R] PUnit.{1})
     (dI 4 le_rfl) (dP 4 le_rfl) (zB R ori (hU.union hV) 4 le_rfl) (0:PUnit.{1} →ₗ[R] PUnit.{1}) (0:PUnit.{1} →ₗ[R] PUnit.{1})
     (λ x=>kV 4 le_rfl x) (λ p=>jB 4 le_rfl p) (λ _=>rfl) (λ _=>rfl)
     (xv 4 U V)
     (λ x _=>haveI:=hpiI.2.1 5 (by omega);yV 4 hU hV x (sE _ _))
     (λ _ _=>⟨0,rfl⟩)
     (λ p hp=>xZ R 0 U' V' hU'o hV'o hUV' p hp)
     (λ y _=> by
      refine inductionOn' y λ z=>?_
      let cU0:=zJ U' V'
      have hopen0:∀ b:Bool,Ip (cU0 b):=λ b=> by cases b <;> [exact hV'o;exact hU'o]
      have hcov0:∀ p:X,∃ b:Bool,p∈cU0 b:=λ p=>p.2.elim (λ h=>⟨true,h⟩) (λ h=>⟨false,h⟩)
      have hsm0:z.1∈yn R cU0 0:= by
       induction z.1 using fIL with
       | zero=>exact sZ _
       | add _ _ ha hb=>exact sA _ ha hb
       | single J r=>
        have ht0:∀ t:z7 0,t=sV 0:=λ t=>zN (by ext j;have:=Fin.eq_zero j;subst j;have:=t.2.2;simpa [sV,stdSimplex.vertex] using this)
        rw[show Finsupp.single J r=r•sG J by ext;simp[sG,Finsupp.single_apply]]
        exact sSm _ r (by
         rcases (J (sV 0)).2 with h|h
         · exact mIS true (sSp ⟨J,λ _ ⟨t,ht⟩=> by rw[ht0 t] at ht;exact ht ▸ h,rfl⟩)
         · exact mIS false (sSp ⟨J,λ _ ⟨t,ht⟩=> by rw[ht0 t] at ht;exact ht ▸ h,rfl⟩))
      have hdec0:∃ u v:SC R 0 X,u∈sc R 0 X U'/\v∈sc R 0 X V'/\u+v=z.1:= by
       have hle:(⨆ b:Bool,sc R 0 X (cU0 b))<=sc R 0 X U'⊔sc R 0 X V':=
        iSup_le λ b=> by cases b;exact le_sup_right;exact le_sup_left
       obtain ⟨u,hu,v,hv,huv⟩:=Submodule.mem_sup.mp (hle hsm0);exact ⟨u,v,hu,hv,huv⟩
      obtain ⟨u,v,hu,hv,huv⟩:=hdec0
      exact ⟨(zD ⟨zY u hu,trivial⟩,zD ⟨zY v hv,trivial⟩),cA zD (zN (by
       change sM R 0 iM (zY u hu)+sM R 0 iM (zY v hv)=z.1
       rw[y1 u hu,y1 v hv,huv]))⟩)
     (λ _=>rfl)
     ((kU 0).bijective.comp (hpiI.1 4 le_rfl) |>.2)
     ((kB 0).bijective.comp (Function.Bijective.prodMap (hpiU.1 4 le_rfl) (hpiV.1 4 le_rfl)))
     ⟨λ _ _ _=>rfl,λ _=>⟨PUnit.unit,rfl⟩⟩ (λ _ _ _=>rfl)
  · exact xL ori hU hV hpiU hpiV hpiI k (by omega) kU (λ _ _=>rfl) kB kV jB
 · have hU's:=hpiU.2.1 k hk;have hV's:=hpiV.2.1 k hk;have hI's:=hpiI.2.1 (k+1) (by omega)
   refine ⟨λ a b=>?_⟩
   suffices ∀ x:y8 R k (U∪V),x=0 by rw[this a,this b]
   intro x;obtain ⟨p,hp⟩:=yV k hU hV x (hI's.elim _ _);rw[<- hp,show p=0 from Prod.ext (hU's.elim _ _) (hV's.elim _ _),mZ]
 · exact w6 ori hU hV hpiU hpiV hpiI eU (λ _=>rfl) eV (λ _=>rfl) eI (λ _=>rfl) jg (λ _ _=>rfl) jf (λ _ _=>rfl) kU (λ _ _=>rfl) m hm
end S11MV4
section S11E
variable {R:Type*}[CR R]{M:Type}[TS M][T2Space M][CS E4 M]
lemma yU (ori:ROr R M):zF R ori ∅ isOpen_empty:= by
 have hC:∀ k,Sb (y8 R k (∅:Set M)):=λ k=>⟨λ a b=>inductionOn₂' a b λ x y=> by
  have hx:x.K=∅:=subset_empty_iff.mp x.hKU;have hy:y.K=∅:=subset_empty_iff.mp y.hKU
  have h0:∀ (a:HcR R k (∅:Set M)),a.φ=0:=λ a=>funext λ J=>
   a.hφ.1 J (by rw[subset_empty_iff.mp a.hKU,compl_empty];exact subset_univ _)
  exact qSd ⟨∅,isCompact_empty,sRf,by rw[hx],by rw[hy],by rw[h0 x,h0 y,sSf];exact sZ _⟩⟩
 have hH:∀ m,Sb (SH R m ↥(∅:Set M)):=λ m=>⟨λ a b=>inductionOn₂' a b λ x y=> by
  have h0:∀ c:SC R m ↥(∅:Set M),c=0:=λ c=> by ext J;exact (J (sV 0)).2.elim
  exact cA zD (zN ((h0 x.1).trans (h0 y.1).symm))⟩
 exact ⟨λ k _=>⟨λ _ _ _=>(hC k).elim _ _,λ _=>⟨0,(hH _).elim _ _⟩⟩,λ k _=>hC k,λ m _=>hH m⟩
lemma yr (ori:ROr R M) (U:ℕ->Set M)
 (hUo:∀ n,Ip (U n)) (kL:Monotone U) (hpi:∀ n,zF R ori (U n) (hUo n)) :
 zF R ori (⋃ n,U n) (isOpen_iUnion hUo):= by
 let V:=⋃ n,U n;have hVo:Ip V:=isOpen_iUnion hUo;let l (n:ℕ):C(↥(U n),↥V):=⟨λ x=>⟨x.1,Set.mem_iUnion.mpr ⟨n,x.2⟩⟩,csv.subtype_mk _⟩
 have jI:∀ K:Set M,IC K->K⊆V->∃ n,K⊆U n:=λ K hK hKV=> by
  obtain ⟨s,hs⟩:=hK.elim_finite_subcover U hUo hKV
  by_cases hne:s.Nonempty
  · exact ⟨s.sup' hne id,λ x hx=> by
     obtain ⟨i,hi,hxi⟩:=Set.mem_iUnion₂.mp (hs hx)
     exact kL (Finset.le_sup' id hi) hxi⟩
  · exact ⟨0,λ x hx=> by rw[Finset.not_nonempty_iff_eq_empty.mp hne] at hs;simp at hs;rw[hs] at hx;exact hx.elim⟩
 have jS:∀ (m:ℕ) (c:SC R m ↥V),∃ (n:ℕ) (c':SC R m ↥(U n)),sM R m (l n) c'=c:=λ m c=> by
  induction c using fIL with
  | zero=>exact ⟨0,0,mZ _⟩
  | add a b ha hb=>
   obtain ⟨n₁,a',ha'⟩:=ha;obtain ⟨n₂,b',hb'⟩:=hb;let n:=max n₁ n₂;let j1:C(↥(U n₁),↥(U n)):=⟨λ x=>⟨x.1,kL (le_max_left _ _) x.2⟩,csv.subtype_mk _⟩;let j2:C(↥(U n₂),↥(U n)):=⟨λ x=>⟨x.1,kL (le_max_right _ _) x.2⟩,csv.subtype_mk _⟩;refine ⟨n,sM R m j1 a'+sM R m j2 b',?_⟩
   rw[mA1,<- lC,← lC,← yR,← yR];exact congrArg₂ (·+·) ha' hb'
  | single J r=>
   have hKc:IC (range (λ t=>(J t).1)):=isCompact_range (csv.comp J.continuous)
   obtain ⟨n,hn⟩:=jI _ hKc (by rintro _ ⟨t,rfl⟩;exact (J t).2)
   let σ':SS m ↥(U n):=⟨λ t=>⟨(J t).1,hn ⟨t,rfl⟩⟩,(csv.comp J.continuous).subtype_mk _⟩
   exact ⟨n,Finsupp.single σ' r,by
    rw[show Finsupp.single σ' r=r•sG σ' by ext;simp[sG,Finsupp.single_apply],
     show Finsupp.single J r=r•sG J by ext;simp[sG,Finsupp.single_apply],mS1,sMg];rfl⟩
 have kb:∀ (m:ℕ) (e:SH R m ↥V),∃ (n:ℕ) (β':SH R m ↥(U n)),zv R m (l n) β'=e:=λ m e=>
  inductionOn' e λ z=> by
   obtain ⟨n,c',hc'⟩:=jS m z.1
   cases m with
   | zero=>exact ⟨n,zD ⟨c',trivial⟩,cA zD (zN hc')⟩
   | succ m=>
    have kT:Function.Injective (sM R m (l n)):=λ a b h=>
     xJ (A:=U n) (by
      have h1:=cA (sM R m iM) h
      have hcomp:∀ x:SC R m ↥(U n),sM R m iM (sM R m (l n) x)=sM R m iM x:=
       λ x=> by rw[<- lC,← yR];rfl
      rwa [hcomp,hcomp] at h1)
    have hcy:sB R m ↥(U n) c'=0:=kT (by rw[yo,hc',z.2,mZ])
    exact ⟨n,zD ⟨c',hcy⟩,cA zD (zN hc')⟩
 have hsubH_inj:∀ (m n:ℕ) (α:SH R m ↥(U n)),zv R m (l n) α=0 ->
  ∃ k,∃ hnk:n<=k,zv R m (⟨λ x=>⟨x.1,kL hnk x.2⟩,csv.subtype_mk _⟩:C(↥(U n),↥(U k))) α=0:=λ m n α hα=>
  inductionOn' α (λ z hz=> by
   change zD _=0 at hz;rw[sQz] at hz;obtain ⟨w,hw⟩:=hz;obtain ⟨k0,w',hw'⟩:=jS (m+1) w;let k:=max n k0;have hnk:n<=k:=le_max_left _ _;have hk0:k0<=k:=le_max_right _ _;let jk:C(↥(U k0),↥(U k)):=⟨λ x=>⟨x.1,kL hk0 x.2⟩,csv.subtype_mk _⟩;let jn:C(↥(U n),↥(U k)):=⟨λ x=>⟨x.1,kL hnk x.2⟩,csv.subtype_mk _⟩
   have hinj_σ:Function.Injective (λ J:SS m ↥(U k)=>(l k).comp J):=λ a b h=>
    cE λ t=>zN (show (a t).1=(b t).1 from cG (λ f:SS m ↥V=>(f t).1) h)
   have kT:Function.Injective (sM R m (l k)):= by
    rw[injective_iff_map_eq_zero];intro d hd;ext g
    have tw:∀ d:SC R m ↥(U k),(sM R m (l k) d) ((l k).comp g)=d g:=λ d=> by
     induction d using fIL with
     | zero=>simp
     | add a b ha hb=>rw[mA1];simp[ha,hb]
     | single J r=>
      rw[show Finsupp.single J r=r•sG J by ext;simp[sG,Finsupp.single_apply],mS1,sMg]
      simp only[sG,Finsupp.smul_apply,smul_eq_mul,Finsupp.single_apply]
      by_cases h:J=g
      · subst h;simp
      · rw[if_neg (λ he=>h (hinj_σ he)),if_neg h]
    have:=tw d;rw[hd] at this;exact this.symm
   refine ⟨k,hnk,?_⟩;change zD _=0;rw[sQz]
   refine ⟨sM R (m+1) jk w',kT ?_⟩
   change sM R m (l k) (sB R m ↥(U k) (sM R (m+1) jk w'))=sM R m (l k) (sM R m jn z.1);rw[<- yo,← lC,← yR,show (l k).comp jk=l k0 from rfl,yo,hw',hw];change sM R m (l n) z.1=sM R m (l k) (sM R m jn z.1)
   rw[<- lC,← yR];rfl) hα
 refine ⟨λ k hk=>⟨?_,?_⟩,λ k hk=>⟨λ a b=>inductionOn₂' a b λ x y=> by
  obtain ⟨n,hn⟩:=jI (x.K∪y.K) (x.hK.union y.hK) (uS x.hKU y.hKU)
  have:=(hpi n).2.1 k hk
  have he:yL x.K x.hK (subset_union_left.trans hn) (zD ⟨x.φ,x.hφ⟩) =
   yL y.K y.hK (subset_union_right.trans hn) (zD ⟨y.φ,y.hφ⟩):=sE _ _
  have jG:=cA (zi (Set.subset_iUnion U n)) he
  rw[xU,xU] at jG;exact jG⟩,
  λ m hm=>⟨λ a b=> by
   obtain ⟨n₁,a',ha'⟩:=kb m a;obtain ⟨n₂,b',hb'⟩:=kb m b;have h1:=(hpi n₁).2.2 m hm;have h2:=(hpi n₂).2.2 m hm
   rw[<- ha',← hb',sE a' 0,sE b' 0,mZ,mZ]⟩⟩
 · rw[injective_iff_map_eq_zero];intro α hα
   refine inductionOn' α (λ a ha=>?_) hα
   obtain ⟨n,hn⟩:=jI a.K a.hK a.hKU;let αn:y8 R k (U n):=yL a.K a.hK hn (zD ⟨a.φ,a.hφ⟩)
   have h0:zv R (4-k) (l n) (zB R ori (hUo n) k hk αn)=0:= by rw[zq ori (hUo n) hVo (Set.subset_iUnion U n) k hk αn,xU];exact ha
   obtain ⟨j,hnj,hj0⟩:=hsubH_inj (4-k) n _ h0;let αj:y8 R k (U j):=zi (kL hnj) αn
   have hd0:zB R ori (hUo j) k hk αj=0:= by rw[<- zq ori (hUo n) (hUo j) (kL hnj) k hk αn];exact hj0
   have hαj0:αj=0:=((hpi j).1 k hk).1 (by rwa [mZ])
   change zi (Set.subset_iUnion U n) αn=0;rw[<- yu (kL hnj) (Set.subset_iUnion U j),show zi (kL hnj) αn=αj from rfl,hαj0,mZ]
 · intro e;obtain ⟨n,β',hβ'⟩:=kb (4-k) e
   obtain ⟨α',hα'⟩:=((hpi n).1 k hk).2 β'
   exact ⟨zi (Set.subset_iUnion U n) α',by rw[<- zq ori (hUo n) hVo (Set.subset_iUnion U n) k hk α',hα',hβ']⟩
lemma xN {C:Set E4} (hCo:Ip C) (hCc:Convex ℝ C) (hCb:Bornology.IsBounded C)
 {x₀:E4} (hx₀:x₀∈C):∃ _:↥C ≃ₜ ↥(ball (0:E4) 1),True:= by
 let s:Set E4:=(λ v=>x₀+v) ⁻¹' C;have hso:Ip s:=hCo.preimage (continuous_const.add continuous_id)
 have hs0:(0:E4)∈s:= by simpa [s] using hx₀
 have hsc:Convex ℝ s:=hCc.translate_preimage_right x₀;have jX:s∈𝓝 0:=hso.mem_nhds hs0;obtain ⟨δ,hδ,hδs⟩:=Metric.mem_nhds_iff.mp jX;obtain ⟨Rb,hRb⟩:=hCb.subset_ball x₀;let R:=max Rb 1;have hR:0 < R:=lt_max_of_lt_right one_pos
 have hsR:s⊆ball (0:E4) R:=λ v hv=> by
  have:dist (x₀+v) x₀ < Rb:=hRb hv
  rw[mem_ball_zero_iff]
  exact lt_of_lt_of_le (by simpa [dist_eq_norm] using this) (le_max_left _ _)
 let p:=gauge s;have hpc:Continuous p:=continuous_gauge hsc jX
 have hplt:∀ v,p v < 1<->v∈s:=λ v=> by
  simpa [hso.interior_eq] using gauge_lt_one_iff_mem_interior hsc jX
 have qY:∀ v,R⁻¹*‖v‖<=p v:=λ v=> by
  have h1:=gauge_mono (absorbent_nhds_zero jX) hsR v
  have hball_g:gauge (ball (0:E4) R) v=R⁻¹*‖v‖:= by
   by_cases hv:v=0
   · subst hv;simp[gauge_zero]
   · have hnv:0 < ‖v‖:=norm_pos_iff.mpr hv
     have hpos_b:0 < R⁻¹*‖v‖:= by positivity
     refine le_antisymm ?_ ?_
     · refine le_of_forall_pos_le_add λ ε hε=>?_
       let c:=R⁻¹*‖v‖+ε;have hc:0 < c:= by positivity
       refine gauge_le_of_mem hc.le ((Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne' (ball (0:E4) R) v).mpr ?_)
       rw[mem_ball_zero_iff,sNS,Real.norm_of_nonneg (inv_pos.mpr hc).le,inv_mul_lt_iff₀ hc]
       calc ‖v‖=R*(R⁻¹*‖v‖):= by field_simp
        _ < R*c:=mul_lt_mul_of_pos_left (by linarith) hR
        _= c*R:=mCm _ _
     · refine le_csInf ⟨R⁻¹*‖v‖+1,by positivity,(Set.mem_smul_set_iff_inv_smul_mem₀ (show (0:ℝ) < R⁻¹*‖v‖+1 by positivity).ne' (ball (0:E4) R) v).mpr ?_⟩ λ c ⟨hc,hmem⟩=>?_
       · rw[mem_ball_zero_iff,sNS,Real.norm_of_nonneg (by positivity),inv_mul_lt_iff₀ (by positivity)]
         calc ‖v‖=R*(R⁻¹*‖v‖):= by field_simp
          _ < R*(R⁻¹*‖v‖+1):=mul_lt_mul_of_pos_left (by linarith) hR
          _= (R⁻¹*‖v‖+1)*R:=mCm _ _
       · rcases eq_or_lt_of_le hc.le with rfl|hcp
         · rw[Set.zero_smul_set (Metric.nonempty_ball.mpr hR)] at hmem;exfalso;exact hv (Set.mem_singleton_iff.mp hmem)
         · have hsm:c⁻¹•v∈ball (0:E4) R:= by
            have:=Set.mem_smul_set_iff_inv_smul_mem₀ hcp.ne' (ball (0:E4) R) v |>.mp hmem;exact this
           rw[mem_ball_zero_iff,sNS,Real.norm_of_nonneg (inv_pos.mpr hcp).le,inv_mul_lt_iff₀ hcp] at hsm;rw[inv_mul_le_iff₀ hR];linarith
  rwa [hball_g] at h1
 have hpos:∀ {v},v ≠ 0->0 < p v:=λ {v} hv=>
  lt_of_lt_of_le (mul_pos (inv_pos.mpr hR) (norm_pos_iff.mpr hv)) (qY v)
 have hp_le:∀ v,p v<=δ⁻¹*‖v‖:=λ v=> by
  by_cases hv:v=0
  · subst hv;simp[p,gauge_zero]
  · refine le_of_forall_pos_le_add λ ε hε=>?_
    let c:ℝ:=δ⁻¹*‖v‖+ε
    have hc:0 < c:= by positivity
    have hmem:c⁻¹•v∈s:=hδs (by
     rw[mem_ball_zero_iff,sNS,Real.norm_of_nonneg (inv_pos.mpr hc).le,inv_mul_lt_iff₀ hc]
     have:δ⁻¹*‖v‖ < c:= by linarith
     calc ‖v‖=δ*(δ⁻¹*‖v‖):= by field_simp[hδ.ne']
      _ < δ*c:=mul_lt_mul_of_pos_left this hδ
      _= c*δ:=mCm _ _)
    exact gauge_le_of_mem hc.le ((Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne' s v).mpr hmem)
 let f:↥s->↥(ball (0:E4) 1):=λ v=>
  ⟨if v.1=0 then 0 else (p v.1 / ‖v.1‖)•v.1,by
   rw[mem_ball_zero_iff];split_ifs with hv
   · simp
   · rw[sNS,Real.norm_of_nonneg (div_nonneg (hpos hv).le (norm_nonneg _)),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
     exact (hplt v.1).mpr v.2⟩
 let g:↥(ball (0:E4) 1)->↥s:=λ w=>
  ⟨if w.1=0 then 0 else (‖w.1‖ / p w.1)•w.1,by
   rw[<- hplt];split_ifs with hw
   · simp[p,gauge_zero]
   · dsimp[p];rw[gauge_smul_of_nonneg (div_nonneg (norm_nonneg _) (hpos hw).le),sEM,div_mul_cancel₀ _ (hpos hw).ne']
     exact mem_ball_zero_iff.mp w.2⟩
 have hgf:∀ v,g (f v)=v:=λ v=>zN (by
  by_cases hv:v.1=0
  · change (if (if v.1=0 then (0:E4) else (p v.1 / ‖v.1‖)•v.1)=0 then 0 else _)=v.1
    rw[if_pos hv,if_pos rfl,hv]
  · have hne:(p v.1 / ‖v.1‖)•v.1 ≠ 0:=smul_ne_zero (div_ne_zero (hpos hv).ne' (norm_ne_zero_iff.mpr hv)) hv
    change (if (if v.1=0 then (0:E4) else (p v.1 / ‖v.1‖)•v.1)=0 then 0 else
     (‖if v.1=0 then (0:E4) else (p v.1 / ‖v.1‖)•v.1‖ / p (if v.1=0 then (0:E4) else (p v.1 / ‖v.1‖)•v.1)) •
      (if v.1=0 then (0:E4) else (p v.1 / ‖v.1‖)•v.1))=v.1
    rw[if_neg hv,if_neg hne]
    have h1:‖(p v.1 / ‖v.1‖)•v.1‖=p v.1:= by rw[sNS,Real.norm_of_nonneg (div_nonneg (hpos hv).le (norm_nonneg _)),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
    have h2:p ((p v.1 / ‖v.1‖)•v.1)=p v.1 / ‖v.1‖*p v.1:= by dsimp[p];exact gauge_smul_of_nonneg (div_nonneg (hpos hv).le (norm_nonneg _)) _
    rw[h1,h2,sSL];field_simp[(hpos hv).ne',norm_ne_zero_iff.mpr hv];simp)
 have hfg:∀ w,f (g w)=w:=λ w=>zN (by
  by_cases hw:w.1=0
  · change (if (if w.1=0 then (0:E4) else (‖w.1‖ / p w.1)•w.1)=0 then 0 else _)=w.1
    rw[if_pos hw,if_pos rfl,hw]
  · have hne:(‖w.1‖ / p w.1)•w.1 ≠ 0:=smul_ne_zero (div_ne_zero (norm_ne_zero_iff.mpr hw) (hpos hw).ne') hw
    change (if (if w.1=0 then (0:E4) else (‖w.1‖ / p w.1)•w.1)=0 then 0 else
     (p (if w.1=0 then (0:E4) else (‖w.1‖ / p w.1)•w.1) / ‖if w.1=0 then (0:E4) else (‖w.1‖ / p w.1)•w.1‖) •
      (if w.1=0 then (0:E4) else (‖w.1‖ / p w.1)•w.1))=w.1
    rw[if_neg hw,if_neg hne]
    have h1:p ((‖w.1‖ / p w.1)•w.1)=‖w.1‖:= by dsimp[p];rw[gauge_smul_of_nonneg (div_nonneg (norm_nonneg _) (hpos hw).le),sEM,div_mul_cancel₀ _ (hpos hw).ne']
    have h2:‖(‖w.1‖ / p w.1)•w.1‖=‖w.1‖ / p w.1*‖w.1‖:= by rw[sNS,Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (hpos hw).le)]
    rw[h1,h2,sSL,show ‖w.1‖ / (‖w.1‖ / p w.1*‖w.1‖)*(‖w.1‖ / p w.1)=1 by
     field_simp[(hpos hw).ne',norm_ne_zero_iff.mpr hw],oS])
 have hfc:Continuous f:=continuous_iff_continuousAt.mpr λ v=> by
  by_cases hv:v.1=0
  · rw[Metric.continuousAt_iff];intro ε hε;refine ⟨δ*ε,mul_pos hδ hε,λ u hu=>?_⟩
    have hnu:‖u.1‖ < δ*ε:= by simpa [Subtype.dist_eq,hv,dist_eq_norm] using hu
    change dist (f u).1 (f v).1 < ε;dsimp[f];rw[if_pos hv,dist_zero_right];split_ifs with h0
    · simpa using hε
    · rw[sNS,Real.norm_of_nonneg (div_nonneg (hpos h0).le (norm_nonneg _)),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h0)]
      calc p u.1<=δ⁻¹*‖u.1‖:=hp_le u.1
       _ < δ⁻¹*(δ*ε):=mul_lt_mul_of_pos_left hnu (inv_pos.mpr hδ)
       _= ε:= by field_simp
  · have hev:(λ u:↥s=>(f u).1)=ᶠ[𝓝 v] λ u=>(p u.1 / ‖u.1‖)•u.1:=
     eM ((isOpen_ne.preimage csv).mem_nhds hv) λ u hu=> by dsimp[f];rw[if_neg hu]
    exact (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr (ContinuousAt.congr
     (((hpc.continuousAt.comp continuous_subtype_val.continuousAt).div
      (continuous_norm.continuousAt.comp continuous_subtype_val.continuousAt) (norm_ne_zero_iff.mpr hv)).smul
      continuous_subtype_val.continuousAt) hev.symm)
 have hgc:Continuous g:=continuous_iff_continuousAt.mpr λ w=> by
  by_cases hw:w.1=0
  · rw[Metric.continuousAt_iff];intro ε hε;refine ⟨ε / R,div_pos hε hR,λ u hu=>?_⟩
    have hnu:‖u.1‖ < ε / R:= by simpa [Subtype.dist_eq,hw,dist_eq_norm] using hu
    change dist (g u).1 (g w).1 < ε;dsimp[g];rw[if_pos hw,dist_zero_right];split_ifs with h0
    · simpa using hε
    · rw[sNS,Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (hpos h0).le)]
      have:‖u.1‖ / p u.1*‖u.1‖<=R*‖u.1‖:= by
       rw[div_mul_eq_mul_div,div_le_iff₀ (hpos h0)]
       calc ‖u.1‖*‖u.1‖=R*‖u.1‖*(R⁻¹*‖u.1‖):= by field_simp
        _<= R*‖u.1‖*p u.1:=mul_le_mul_of_nonneg_left (qY u.1) (by positivity)
      calc _<=R*‖u.1‖:=this
       _ < R*(ε / R):=mul_lt_mul_of_pos_left hnu hR
       _= ε:= by field_simp
  · have hev:(λ u:↥(ball (0:E4) 1)=>(g u).1)=ᶠ[𝓝 w] λ u=>(‖u.1‖ / p u.1)•u.1:=
     eM ((isOpen_ne.preimage csv).mem_nhds hw) λ u hu=> by dsimp[g];rw[if_neg hu]
    exact (Topology.IsInducing.subtypeVal.continuousAt_iff).mpr (ContinuousAt.congr
     (((continuous_norm.continuousAt.comp continuous_subtype_val.continuousAt).div
      (hpc.continuousAt.comp continuous_subtype_val.continuousAt) (hpos hw).ne').smul
      continuous_subtype_val.continuousAt) hev.symm)
 let tr:↥C ≃ₜ ↥s:=⟨⟨λ y=>⟨y.1-x₀,by change x₀+(y.1-x₀)∈C;rw[add_sub_cancel];exact y.2⟩,
  λ v=>⟨x₀+v.1,v.2⟩,λ y=>zN (add_sub_cancel x₀ y.1),λ v=>zN (add_sub_cancel_left x₀ v.1)⟩,
  (csv.sub cCs).subtype_mk (λ y=> by change x₀+(y.1-x₀)∈C;rw[add_sub_cancel];exact y.2),
  (continuous_const.add csv).subtype_mk (λ v=>v.2)⟩
 exact ⟨tr.trans ⟨⟨f,g,hgf,hfg⟩,hfc,hgc⟩,trivial⟩
lemma wL (ori:ROr R M) (e:OH M E4) {C:Set E4}
 (hCo:Ip C) (hCc:Convex ℝ C) (hCb:Bornology.IsBounded C) (hCe:C⊆e.target) :
 zF R ori (e.source∩e ⁻¹' C) (e.isOpen_inter_preimage hCo):= by
 by_cases hne:C.Nonempty
 · obtain ⟨x₀,hx₀⟩:=hne
   obtain ⟨h,_⟩:=xN hCo hCc hCb hx₀
   let e':OH M E4:=
    { toFun:=λ p=>if hp:e p∈C then (h ⟨e p,hp⟩).1 else 0
      invFun:=λ w=>if hw:w∈ball (0:E4) 1 then e.symm (h.symm ⟨w,hw⟩).1 else e.symm x₀
      source:=e.source∩e ⁻¹' C
      target:=ball (0:E4) 1
      map_source':=λ p hp=> by have hpc:e p∈C:=hp.2;rw[dif_pos hpc];exact (h ⟨e p,hpc⟩).2
      map_target':=λ w hw=> by rw[dif_pos hw];exact ⟨e.map_target (hCe (h.symm ⟨w,hw⟩).2),by rw[mem_preimage,e.right_inv (hCe (h.symm ⟨w,hw⟩).2)];exact (h.symm ⟨w,hw⟩).2⟩
      left_inv':=λ p hp=> by
       have hpc:e p∈C:=hp.2;rw[dif_pos hpc,dif_pos (h ⟨e p,hpc⟩).2]
       have:=cA Subtype.val (h.symm_apply_apply ⟨e p,hpc⟩);dsimp at this;rw[this,e.left_inv hp.1]
      right_inv':=λ w hw=> by
       rw[dif_pos hw,dif_pos (by rw[e.right_inv (hCe (h.symm ⟨w,hw⟩).2)];exact (h.symm ⟨w,hw⟩).2)]
       have hmem':e (e.symm (h.symm ⟨w,hw⟩).1)∈C:= by rw[e.right_inv (hCe (h.symm ⟨w,hw⟩).2)];exact (h.symm ⟨w,hw⟩).2
       have heq:(⟨e (e.symm (h.symm ⟨w,hw⟩).1),hmem'⟩:↥C)=h.symm ⟨w,hw⟩:=
        zN (e.right_inv (hCe (h.symm ⟨w,hw⟩).2))
       rw[heq];exact cA Subtype.val (h.apply_symm_apply ⟨w,hw⟩)
      open_source:=e.isOpen_inter_preimage hCo
      open_target:=mOB
      continuousOn_toFun:=continuousOn_iff_continuous_domRestrict.mpr (by
       have hf:(e.source∩e ⁻¹' C).domRestrict (λ p=>if hp:e p∈C then (h ⟨e p,hp⟩).1 else 0) =
        λ p=>(h ⟨e p.1,p.2.2⟩).1:=funext λ p=>dif_pos p.2.2
       rw[hf];exact csv.comp (h.continuous.comp ((e.continuousOn.comp_continuous csv λ p=>p.2.1).subtype_mk _)))
      continuousOn_invFun:=continuousOn_iff_continuous_domRestrict.mpr (by
       have hg:(ball (0:E4) 1).domRestrict (λ w=>if hw:w∈ball (0:E4) 1 then e.symm (h.symm ⟨w,hw⟩).1 else e.symm x₀) =
        λ w=>e.symm (h.symm w).1:=funext λ w=>dif_pos w.2
       rw[hg];exact e.continuousOn_symm.comp_continuous (csv.comp h.symm.continuous) λ w=>hCe (h.symm w).2) }
   have hb:=v5 ori e' one_pos sRf
   have heq:e'.source∩e' ⁻¹' ball (0:E4) 1=e.source∩e ⁻¹' C:= by ext p;constructor;exact λ hp=>hp.1;exact λ hp=>⟨hp,e'.map_source hp⟩
   exact by convert hb using 1;exact heq.symm
 · have hE:e.source∩e ⁻¹' C=∅:= by ext p;simp[Set.not_nonempty_iff_eq_empty.mp hne]
   have:=yU ori;convert this using 1
omit [T2Space M] in
lemma xH [ConnectedSpace M] (hnc:¬ CompactSpace M):Sb (y8 R 0 (univ:Set M)):= by
 have:=tC (M:=M)
 have hpc:∀ x y:M,∃ γ:C(uI,M),γ 0=x/\γ 1=y:=λ x y=> by
  have jz:∀ z:M,∃ U:Set M,Ip U/\z∈U/\IsPathConnected U:=λ z=> by
   let e:=chartAt E4 z;have hz:=mem_chart_source E4 z;obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp (e.isOpen_image_of_subset_source e.open_source sRf) (e z) ⟨z,hz,rfl⟩;refine ⟨e.source∩e ⁻¹' ball (e z) ε,e.isOpen_inter_preimage mOB,⟨hz,mBS hε⟩,?_⟩
   have hpcE:IsPathConnected (ball (e z) ε):=(convex_ball (e z) ε).isPathConnected ⟨e z,mBS hε⟩
   have heq:e.source∩e ⁻¹' ball (e z) ε=e.symm '' ball (e z) ε:= by
    ext w;constructor;rintro ⟨hw,hb⟩;exact ⟨e w,hb,e.left_inv hw⟩
    rintro ⟨u,hu,rfl⟩;obtain ⟨w,hw,hwu⟩:=hball hu
    exact ⟨e.map_target (hwu ▸ e.map_source hw),by rw[mem_preimage,e.right_inv (hwu ▸ e.map_source hw)];exact hu⟩
   rw[heq];exact hpcE.image' (e.continuousOn_symm.mono λ u hu=> by obtain ⟨w,hw,hwu⟩:=hball hu;exact hwu ▸ e.map_source hw)
  have ja:IsClopen (pathComponent x):=⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr λ z hz=> by
   obtain ⟨U,hUo,hzU,hUpc⟩:=jz z
   exact ⟨U,λ w hw hwx=>hz (hwx.trans (hUpc.joinedIn w hw z hzU).joined),hUo,hzU⟩),
   isOpen_iff_forall_mem_open.mpr λ z hz=> by
    obtain ⟨U,hUo,hzU,hUpc⟩:=jz z
    exact ⟨U,λ w hw=>hz.trans (hUpc.joinedIn z hzU w hw).joined,hUo,hzU⟩⟩
  have hEq:pathComponent x=univ:=(isClopen_iff.mp ja).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨x,mem_pathComponent_self x⟩);have hy:y∈pathComponent x:=hEq.symm ▸ mem_univ y;obtain ⟨γ⟩:=hy;exact ⟨γ.toContinuousMap,γ.source,γ.target⟩
 refine ⟨λ a b=>?_⟩
 suffices ∀ x:y8 R 0 (univ:Set M),x=0 by rw[this a,this b]
 intro x;refine inductionOn' x λ a=>?_
 have hne:a.Kᶜ.Nonempty:= by
  by_contra he;rw[Set.not_nonempty_iff_eq_empty,compl_empty_iff] at he
  exact hnc ⟨he ▸ a.hK⟩
 obtain ⟨x₀,hx₀⟩:=hne
 have hφ0:a.φ=0:=funext λ J=> by
  obtain ⟨γ,h0,h1⟩:=hpc x₀ (J (sV 0));have kJ:=zt R γ h0 h1 (zD ⟨a.φ,⟨λ _ h=>False.elim (h ⟨sV 0,rfl⟩),a.hφ.2⟩⟩);change a.φ (zg (J (sV 0)))=a.φ (zg x₀) at kJ
  have hσeq:J=zg (J (sV 0)):=cE λ t=> by
   change J t=J (sV 0);congr 1
   exact zN (funext λ j=> by
    have hj:j=0:=Fin.eq_zero j;subst hj;have ht:∑ i:Fin 1,t.1 i=1:=t.2.2;have hv:∑ i:Fin 1,(sV 0).1 i=1:=(sV 0).2.2
    rw[Fin.sum_univ_one] at ht hv;exact ht.trans hv.symm)
  rw[hσeq,kJ];exact a.hφ.1 (zg x₀) (λ _ ⟨_,ht⟩=>ht ▸ hx₀)
 exact qSd ⟨a.K,a.hK,subset_univ _,sRf,empty_subset _,by rw[hφ0,sSf];exact sZ _⟩
end S11E
section S11Fin
variable {R:Type*}[CR R]{M:Type}[TS M][T2Space M][CS E4 M]
lemma xC (ori:ROr R M) (e:OH M E4) :
 ∀ (n:ℕ) (L:List (Set E4)),L.length=n ->
 (hL:∀ C∈L,Ip C/\Convex ℝ C/\Bornology.IsBounded C/\C⊆e.target) ->
 zF R ori (e.source∩e ⁻¹' ⋃ C∈L,C)
  (e.isOpen_inter_preimage (isOpen_biUnion λ C hC=>(hL C hC).1)):= by
 intro n;induction n with
 | zero=>
  intro L qP _;obtain rfl:L=[]:=List.eq_nil_of_length_eq_zero qP
  convert yU ori using 1;ext p;simp
 | succ n ih=>
  intro L qP hL
  cases L with
  | nil=>simp at qP
  | cons C L=>
   have hln:L.length=n:= by simpa using qP
   have hC:=hL C (by simp)
   have hL':∀ D∈L,Ip D/\Convex ℝ D/\Bornology.IsBounded D/\D⊆e.target:=
    λ D hD=>hL D (by simp[hD])
   let U:=e.source∩e ⁻¹' C;let V:=e.source∩e ⁻¹' ⋃ D∈L,D
   have hEq:e.source∩e ⁻¹' ⋃ D∈C:: L,D=U∪V:= by ext p;simp[U,V];tauto
   have hI_eq:U∩V=e.source∩e ⁻¹' ⋃ D∈L.map (C∩·),D:= by ext p;simp[U,V];tauto
   have hpiU:=wL ori e hC.1 hC.2.1 hC.2.2.1 hC.2.2.2;have hpiV:=ih L hln hL'
   have hpiI':=ih (L.map (C∩·)) (by simp[hln]) λ E hE=> by
    obtain ⟨D,hD,rfl⟩:=List.mem_map.mp hE;have hDm:=hL' D hD;exact ⟨hC.1.inter hDm.1,hC.2.1.inter hDm.2.1,hC.2.2.1.subset iL,inter_subset_left.trans hC.2.2.2⟩
   have hpiI:zF R ori (U∩V) ((e.isOpen_inter_preimage hC.1).inter (e.isOpen_inter_preimage (isOpen_biUnion λ D hD=>(hL' D hD).1))):= by convert hpiI' using 1
   have gK:=xk ori (e.isOpen_inter_preimage hC.1) _ hpiU hpiV hpiI
   convert gK using 1
lemma yq (ori:ROr R M) (e:OH M E4) {W:Set M}
 (hWo:Ip W) (hWe:W⊆e.source):zF R ori W hWo:= by
 let Q4:=Fin 4->ℚ;let d:={p:Q4 × ℚ // 0 < p.2/\ball (WithLp.equiv 2 (Fin 4->ℝ) |>.symm λ i=>(p.1 i:ℝ)) (p.2:ℝ)⊆e '' W};let B (p:d):Set E4:=ball (WithLp.equiv 2 (Fin 4->ℝ) |>.symm λ i=>(p.1.1 i:ℝ)) (p.1.2:ℝ);have hcnt:Countable d:=iFS
 have hBcov:(⋃ p:d,B p)=e '' W:= by
  ext z;constructor
  · rintro ⟨_,⟨p,rfl⟩,hz⟩;exact p.2.2 hz
  · intro hz
    have hEo:Ip (e '' W):=e.isOpen_image_of_subset_source hWo hWe;obtain ⟨ε,hε,hball⟩:=Metric.isOpen_iff.mp hEo z hz
    obtain ⟨r,hr0,hr1⟩:=exists_rat_btwn (show (0:ℝ) < ε / 3 by linarith)
    have hq:∀ i:Fin 4,∃ q:ℚ,|((q:ℝ)-(WithLp.equiv 2 (Fin 4->ℝ) z) i)| < r / 4:=λ i=> by
     obtain ⟨q,hq1,hq2⟩:=exists_rat_btwn (show (WithLp.equiv 2 (Fin 4->ℝ) z) i-r / 4 < (WithLp.equiv 2 (Fin 4->ℝ) z) i+r / 4 by linarith)
     exact ⟨q,abs_lt.mpr ⟨by linarith,by linarith⟩⟩
    choose q hq_dist using hq
    let c:E4:=(WithLp.equiv 2 (Fin 4->ℝ)).symm λ i=>(q i:ℝ)
    have hdz:dist z c < r:= by
     have hr0':(0:ℝ) < r:=hr0
     have hsum_lt:(∑ i:Fin 4,((WithLp.equiv 2 (Fin 4->ℝ) z) i-(q i:ℝ)) ^ 2) < ∑ i:Fin 4,((r:ℝ) / 2) ^ 2:=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty λ i _=> by
       have hqi:|((WithLp.equiv 2 (Fin 4->ℝ) z) i-(q i:ℝ))| < (r:ℝ) / 4:= by rw[abs_sub_comm];exact hq_dist i
       have hab:=abs_lt.mp hqi
       nlinarith [hab.1,hab.2,hr0']
     rw[EuclideanSpace.dist_eq]
     have hdist_sq:(∑ i:Fin 4,dist (z.ofLp i) (c.ofLp i) ^ 2) =
      ∑ i:Fin 4,((WithLp.equiv 2 (Fin 4->ℝ) z) i-(q i:ℝ)) ^ 2:=
      fC rfl λ i _=> by simp only[Real.dist_eq,sq_abs];rfl
     rw[hdist_sq]
     calc Real.sqrt (∑ i:Fin 4,((WithLp.equiv 2 (Fin 4->ℝ) z) i-(q i:ℝ)) ^ 2)
      < Real.sqrt (∑ i:Fin 4,((r:ℝ) / 2) ^ 2):=Real.sqrt_lt_sqrt (Finset.sum_nonneg λ _ _=>sq_nonneg _) hsum_lt
      _= r:= by
       rw[show (∑ i:Fin 4,((r:ℝ) / 2) ^ 2)=(r:ℝ) ^ 2 by simp;ring,Real.sqrt_sq hr0'.le]
    have hsub:ball c (r:ℝ)⊆e '' W:=λ w hw=>hball (by
     calc dist w z<=dist w c+dist c z:=dist_triangle _ _ _
      _ < r+r:=add_lt_add hw (by rwa [dist_comm])
      _ < ε:= by linarith)
    exact Set.mem_iUnion.mpr ⟨⟨(q,r),by exact_mod_cast hr0,hsub⟩,by rwa [Metric.mem_ball]⟩
 by_cases hne:Nonempty d
 · obtain ⟨f,hf⟩:=exists_surjective_nat d
   let U (n:ℕ):Set M:=e.source∩e ⁻¹' ⋃ k∈Finset.range n,B (f k);have hUo:∀ n,Ip (U n):=λ n=>e.isOpen_inter_preimage (isOpen_biUnion λ _ _=>mOB)
   have kL:Monotone U:=λ a b hab p ⟨hs,hp⟩=>⟨hs,by
    obtain ⟨k,hk,hpk⟩:=Set.mem_iUnion₂.mp hp
    exact Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hab),hpk⟩⟩
   have hEqW:(⋃ n,U n)=W:= by
    ext p;constructor
    · rintro ⟨_,⟨n,rfl⟩,hs,hp⟩
      obtain ⟨k,_,hpk⟩:=Set.mem_iUnion₂.mp hp;obtain ⟨w,hw,hwe⟩:=(f k).2.2 hpk
      have:w=p:= by rw[<- e.left_inv (hWe hw),hwe,e.left_inv hs]
      exact this ▸ hw
    · intro hpW
      have hep:e p∈⋃ q:d,B q:=hBcov.symm ▸ ⟨p,hpW,rfl⟩;obtain ⟨q,hq⟩:=Set.mem_iUnion.mp hep;obtain ⟨k,rfl⟩:=hf q;exact Set.mem_iUnion.mpr ⟨k+1,hWe hpW,Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_self k),hq⟩⟩
   have q8:∀ n,zF R ori (U n) (hUo n):=λ n=> by
    let Ln:=(Finset.range n).toList.map λ k=>B (f k)
    have qr:=xC ori e Ln.length Ln rfl λ C hC=> by
     obtain ⟨k,_,rfl⟩:=List.mem_map.mp hC;exact ⟨mOB,convex_ball _ _,Metric.isBounded_ball,(f k).2.2.trans (image_subset_iff.mpr λ p hp=>e.map_source (hWe hp))⟩
    convert qr using 1;ext p;simp[U,Ln]
   have gK:=yr ori U hUo kL q8
   convert gK using 1;exact hEqW.symm
 · have hWe_empty:W=∅:= by
    by_contra hneW;obtain ⟨p,hp⟩:=Set.nonempty_iff_ne_empty.mpr hneW
    have:e p∈⋃ q:d,B q:=hBcov.symm ▸ ⟨p,hp,rfl⟩
    obtain ⟨q,_⟩:=Set.mem_iUnion.mp this;exact hne ⟨q⟩
   have:=yU ori;convert this using 1
lemma v4 [SecondCountableTopology M] (ori:ROr R M) :
 zF R ori (univ:Set M) isOpen_univ:= by
 let ℬ:=TopologicalSpace.countableBasis M;have hcnt:=TopologicalSpace.countable_countableBasis M;have hbas:=TopologicalSpace.isBasis_countableBasis M;let c:={V:ℬ // ∃ x:M,V.1⊆(chartAt E4 x).source}
 have:Countable ℬ:=hcnt.to_subtype
 have:Countable c:=iFS
 have hcov:(⋃ V:c,V.1.1)=univ:=Set.eq_univ_iff_forall.mpr λ x=> by
  obtain ⟨V,hVℬ,hxV,hVs⟩:=hbas.mem_nhds_iff.mp ((chartAt E4 x).open_source.mem_nhds (mem_chart_source E4 x));exact Set.mem_iUnion.mpr ⟨⟨⟨V,hVℬ⟩,x,hVs⟩,hxV⟩
 by_cases hne:Nonempty c
 · obtain ⟨f,hf⟩:=exists_surjective_nat c
   let U (n:ℕ):Set M:=⋃ k∈Finset.range n,(f k).1.1;have hUo:∀ n,Ip (U n):=λ n=>isOpen_biUnion λ k _=>hbas.isOpen (f k).1.2
   have kL:Monotone U:=λ a b hab x hx=> by
    obtain ⟨k,hk,hxk⟩:=Set.mem_iUnion₂.mp hx;exact Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hab),hxk⟩
   have q8:∀ n,zF R ori (U n) (hUo n):=λ n=> by
    induction n with
    | zero=>convert yU ori using 1;ext x;simp[U]
    | succ n ih=>
     obtain ⟨x,hx⟩:=(f n).2
     have hEq:U (n+1)=U n∪(f n).1.1:= by
      ext y;simp only[U,Set.mem_iUnion,Finset.mem_range,Set.mem_union];constructor
      · rintro ⟨k,hk,hyk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt|rfl
        · exact Or.inl ⟨k,hlt,hyk⟩
        · exact Or.inr hyk
      · rintro (⟨k,hk,hyk⟩|hyn)
        · exact ⟨k,Nat.lt_succ_of_lt hk,hyk⟩
        · exact ⟨n,Nat.lt_succ_self n,hyn⟩
     have hpiV:=yq ori (chartAt E4 x) (hbas.isOpen (f n).1.2) hx;have hpiI:=yq ori (chartAt E4 x) ((hUo n).inter (hbas.isOpen (f n).1.2)) (inter_subset_right.trans hx);have gK:=xk ori (hUo n) (hbas.isOpen (f n).1.2) ih hpiV hpiI
     convert gK using 1
   have hEqU:(⋃ n,U n)=univ:=Set.eq_univ_iff_forall.mpr λ x=> by
    have:=Set.eq_univ_iff_forall.mp hcov x
    obtain ⟨V,hV⟩:=Set.mem_iUnion.mp this;obtain ⟨k,rfl⟩:=hf V;exact Set.mem_iUnion.mpr ⟨k+1,Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_self k),hV⟩⟩
   have gK:=yr ori U hUo kL q8
   convert gK using 1;exact hEqU.symm
 · have:IsEmpty M:=⟨λ x=> by
    have:=Set.eq_univ_iff_forall.mp hcov x
    obtain ⟨V,_⟩:=Set.mem_iUnion.mp this;exact hne ⟨V⟩⟩
   have:=yU ori;convert this using 1;exact Set.eq_empty_of_isEmpty _
lemma yd [SecondCountableTopology M][ConnectedSpace M]
 (ori:ROr R M) (hnc:¬ CompactSpace M):Sb (SH R 4 M):= by
 have hpi:=v4 ori;have h0:Sb (y8 R 0 (univ:Set M)):=xH hnc;let eU:↥(univ:Set M) ≃ₜ M:=Homeomorph.Set.univ M
 have hbij:=hpi.1 0 (by omega)
 have jO:Sb (SH R 4 ↥(univ:Set M)):=⟨λ a b=> by
  obtain ⟨x,hx⟩:=hbij.2 a;obtain ⟨y,hy⟩:=hbij.2 b
  rw[<- hx,← hy,sE x y]⟩
 exact ⟨λ a b=> by
  let f:C(↥(univ:Set M),M):=⟨eU,eU.continuous⟩;let g:C(M,↥(univ:Set M)):=⟨eU.symm,eU.symm.continuous⟩
  have hfg:∀ α:SH R 4 M,zv R 4 f (zv R 4 g α)=α:=λ α=>inductionOn' α λ z=>
   cA zD (zN (by change sM R 4 f (sM R 4 g z.1)=z.1;rw[<- lC,← yR,show f.comp g=zR M from cE λ _=>rfl,sMi];rfl))
  rw[<- hfg a,← hfg b,sE (zv R 4 g a) (zv R 4 g b)]⟩
end S11Fin
lemma noncompact_H4_zero (M:Type)[TS M][T2Space M]
 [SecondCountableTopology M][CS E4 M][ConnectedSpace M]
 (hnc:¬ CompactSpace M) :
 CategoryTheory.Limits.IsZero
  (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℤ) 4).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of M)):= by
 have hsub:Sb (SH ℤ 4 M):= by
  by_cases ka:ConnectedSpace (OC M)
  · have:T2Space (OC M):=uJ;have:SecondCountableTopology (OC M):=tl
    have hcov_sub:Sb (SH ℤ 4 (OC M)):=yd tm (tn hnc);have hmod2:Sb (SH (ZMod 2) 4 M):=yd (tj M) hnc
    exact ⟨λ a b=> by
     suffices ∀ x:SH ℤ 4 M,x=0 by rw[this a,this b]
     intro x;obtain ⟨c,hβ⟩:=tq (X:=M) hmod2 x
     rw[<- hβ,← tQ c,sE (uc c) 0,mZ]⟩
  · obtain ⟨ori⟩:=tT ka
    exact yd ori hnc
 refine yD M λ z hz=>?_
 have h0:(zD ⟨z,hz⟩:SH ℤ 4 M)=0:=sE _ _;rw[sQz] at h0;exact h0
end
end NoncompactH4
theorem OMA.solution : OMA.R_opg_smooth_4_dimensional_poincare_conjecture_R1_H1_R1.H1 := by
 intro M _ _ _ _ _ hnc
 exact NoncompactH4.noncompact_H4_zero M hnc
