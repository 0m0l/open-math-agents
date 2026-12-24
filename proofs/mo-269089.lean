-- Credit: @dynamicwebpaige
import OMAStatements.S_mo_269089
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Injective
import Mathlib.Algebra.Module.Projective
import Mathlib.Data.Rat.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
open scoped TensorProduct
open CategoryTheory CategoryTheory.Abelian
open AddHom renaming coe_mk->bb
open AlgEquiv renaming apply_symm_apply->dJ,symm_apply_apply->dK,coe_mk->dL
open Algebra renaming smul_def->dM,commutes->dN,smul_mul_assoc->dO,algebraMap_eq_smul_one->dP,lsmul->dS,mul_smul_comm->dT,lsmul_apply->dU
open Algebra.TensorProduct renaming tmul_mul_tmul->bL,lift->bM
open CategoryTheory renaming Projective->c1
open Classical renaming choose->cG,choose_spec->cH,choice->cI
open DFunLike renaming coe->dV,ext->dW
open Equiv renaming addCommGroup->dX,symm_apply_apply->dY,coe_fn_mk->dZ
open Ext renaming mk₀->ea,mk₀_comp_mk₀->eb,homEquiv₀->ec,eq_zero_of_projective->ed,contravariant_sequence_exact₃->ef,contravariant_sequence_exact₁->eg,mk₀_homEquiv₀_apply->eh,comp_assoc->ei,zero_comp->ej,comp_zero->ek
open Fin renaming ext->dt
open Finset renaming sum_congr->dd,sum_eq_zero->de,sum_apply->df,sum_add_distrib->dg,sum_sub_distrib->dh,sum_eq_single->di,mem_univ->dj,smul_sum->dk,sum_cons->dl,sum_mul->dm,mul_sum->dn,sum_comm->dp,mem_filter->dq,sum_insert->dr,induction_on->ds
open Finsupp renaming add_apply->dC,smul_apply->dD,zero_apply->dE,mem_span_iff_linearCombination->dF,linearCombination_apply->dG,sum_fintype->dH
open Function renaming Injective->c8,Surjective->c9,Bijective->da
open Function.RightInverse renaming surjective->dc
open Int renaming ofNat_eq_natCast->d6,negSucc_eq->d7
open LinearEquiv renaming coe_toLinearMap->bc,apply_symm_apply->bd,symm_apply_apply->bg,ofLinearMap->bh,refl->bi,ofBijective->bj,ofInjective->bk,ofEq->bl
open LinearMap renaming ext->U,comp_apply->ab,range->ac,ker->ad,id->ae,id_apply->ag,comp_id->ah,id_comp->ai,add_apply->aj,sub_apply->ak,zero_apply->al,smul_apply->am,comp_assoc->ao,comp_zero->aq,zero_comp->ar,comp_add->aw,add_comp->ax,comp_sub->ay,sub_comp->az,comp_smul->aA,smul_comp->aB,proj->aC,inl->aD,inr->aE,fst->aG,snd->aH,fst_apply->aI,inl_apply->aJ,inr_apply->aK,rangeRestrict->aL,mem_ker->aM,mem_range->aN,map_smul_of_tower->aO,mulLeft->aP,mulRight->aQ,lTensor->aR,rTensor->aS,single->aT,sum_apply->aU,coe_mk->aV,neg_comp->aW,neg_apply->aX,restrictScalars->aZ,restrictScalars_apply->a2,quotKerEquivOfSurjective->a4,flip->a5,injective_iff_surjective_of_finrank_eq_finrank->a6,mulRight_apply->a7,range_eq_top->a8,rTensor_tmul->a9,lTensor_tmul->ba,comp->D
open Module renaming projective_lifting_property->cJ,Finite->cK,Projective->cM,Injective->cN,finBasis->cO,finrank->cP,Dual->cS,End->cT,evalEquiv->cU
open Module.Finite renaming of_surjective->cV,equiv->cW
open ModuleCat renaming of->cX,ofHom->cY,hom_ext->cZ,projective_of_categoryTheory_projective->c0
open MulOpposite renaming op->w,unop->bO,op_surjective->bP,op_add->bQ,op_mul->bR,op_smul->bS,op_zero->bT,unop_add->bU,unop_mul->bV,unop_smul->bW,unop_op->bX,op_unop->bY,unop_injective->bZ,opLinearEquiv->b2,unop_zero->b4,unop_one->b5
open Nat renaming add_sub_cancel->d8,mul_div_cancel_left->d9
open OMA.S_mo_269089 renaming rightMulHom->d0,Nakayama->d4,homKModule->d5
open RingHom renaming id_apply->dI
open Submodule renaming mkQ->cg,liftQ->ch,mkQ_apply->ci,mkQ_surjective->ck,coe_add->cl,coe_sub->cm,coe_neg->cn,coe_smul->co,coe_smul_of_tower->cp,neg_mem->cq,projectionOnto->cr,projectionOnto_apply_left->cs,projectionOnto_apply_right->cu,mem_sup->cv,exists_isCompl->cw,map->cA,ext->cB,span->cC,eq_bot_iff->cD,coe_zero->cE
open Submodule.Quotient renaming mk_eq_zero->b6,mk_surjective->b7,induction_on->b8,mk->b9,eq->cc,mk_add->cd,mk_sub->cf
open Subtype renaming ext->c2,val->c3,val_injective->c4
open TensorProduct renaming induction_on->bm,tmul_add->bo,add_tmul->bp,tmul_zero->bq,zero_tmul->br,smul_tmul->bs,smul_tmul'->bt,tmul_smul->bw,lift->bx,mk->bz,sum_tmul->bA,tmul_sum->bB,sub_tmul->bC,neg_tmul->bD,map->bG,map_tmul->bH,ext'->bI,assoc->bJ,congr->bK,tmul->G
open _root_ renaming AddCommGroup->L,AddCommMonoid->en,SMulCommClass->eo,IsScalarTower->ep,Algebra->er,Field->es,Ring->et,Module->I,Fin->ev,Submodule->ew,ModuleCat->ex,congrArg->o,congrFun->ez,congrArg₂->eE,algebraMap->eG,algebraMap_smul->eH,map_add->S,map_smul->eJ,map_zero->eL,map_sub->eO,map_mul->eT,map_one->eU,map_sum->eV,map_neg->eW,map_zsmul->eZ,add_zero->e7,zero_add->e8,sub_self->e9,sub_zero->fa,zero_sub->fb,one_mul->fc,mul_one->fd,mul_assoc->fe,add_mul->ff,mul_add->fg,add_smul->fh,smul_add->fj,smul_zero->fk,zero_smul->fl,one_smul->fo,mul_smul->fp,smul_smul->fq,smul_sub->fr,sub_smul->fs,smul_comm->ft,smul_assoc->fu,smul_eq_mul->fv,smul_mul_assoc->fw,mul_smul_comm->fx,zero_mul->fy,mul_zero->fz,sub_eq_zero->fA,add_comm->fB,add_assoc->fD,mul_comm->fE,neg_zero->fF,neg_neg->fG,neg_add_cancel->fH,sub_eq_add_neg->fI,sub_add_cancel->fJ,add_sub_cancel->fN,add_sub_cancel_right->fO,sub_ne_zero->fP,inv_mul_cancel₀->fQ,inv_ne_zero->fS,inferInstance->fT,finProdFinEquiv->fU,nsmulRec->fV,zsmulRec->fW,injective_iff_map_eq_zero->fY,hasExt_of_enoughProjectives->fZ,neg_one_smul->f5,smul_eq_zero->f6,mul_neg->f7,dif_neg->f8,dif_pos->f9,if_neg->gc,eq_sub_of_add_eq->gd,neg_eq_iff_add_eq_zero->gf,neg_eq_zero->gg,mul_sub->gh,sub_mul->gi,left_distrib->gj,right_distrib->gk,neg_smul->gl,smul_neg->gm,pow_succ->gn,pow_add->gp,pow_zero->gq,MulOpposite->Mo,Rat->C,Int->T,Nat->NN
open _root_.Pi renaming single->du,single_apply->dv,single_eq_same->dw,single_eq_of_ne->dx,add_apply->dy,smul_apply->dz,sub_apply->dA,zero_apply->dB
open _root_.Prod renaming ext->c5,fst_add->c6,snd_add->c7
noncomputable section
namespace OMA_mo_269089
abbrev r:=Type
abbrev AN{r0 a0 b0:r}[Semiring r0][en a0][en b0][I r0 a0][I r0 b0](f0:a0->b0)(ha0:∀x0 y0,f0 (x0+y0)=f0 x0+f0 y0)(hs0:∀(s0:r0)x0,f0 (s0•x0)=RingHom.id r0 s0•f0 x0):a0→ₗ[r0]b0:=⟨⟨f0,ha0⟩,hs0⟩
abbrev AO{r0 a0 b0:r}[Semiring r0][en a0][en b0][I r0 a0][I r0 b0](f0:a0->b0)(g0:b0->a0)(hl0:∀x0,g0 (f0 x0)=x0)(hr0:∀y0,f0 (g0 y0)=y0)(ha0:∀x0 y0,f0 (x0+y0)=f0 x0+f0 y0)(hs0:∀(s0:r0)x0,f0 (s0•x0)=RingHom.id r0 s0•f0 x0):a0≃ₗ[r0]b0:={toFun:=f0,invFun:=g0,left_inv:=hl0,right_inv:=hr0,map_add':=ha0,map_smul':=hs0}
abbrev J(a0 b0:r)[en a0][en b0][I C a0][I C b0]:=a0⊗[C]b0
abbrev AL(a0 b0:r)[en a0][en b0][I C a0][I C b0]:=a0→ₗ[C]b0
abbrev O(r0 a0 b0:r)[Semiring r0][en a0][en b0][I r0 a0][I r0 b0]:=a0→ₗ[r0]b0
abbrev AM(r0 a0 b0:r)[Semiring r0][en a0][en b0][I r0 a0][I r0 b0]:=a0≃ₗ[r0]b0
lemma ap{R M a:r}[Semiring R][en M][en a][I R M][I R a]{f g:O R M a}(h:f=g)(x:M):f x=g x:=ez (o dV h) x
section ExtResolutions
variable {A:r}[et A]
structure gM(A:r)[et A](X:r)[L X][I A X] where
 P:NN->r
 instAdd:∀n,L (P n)
 instMod:∀n,I A (P n)
 instProj:∀n,cM A (P n)
 d:∀n,P (n+1)→ₗ[A]P n
 ε:O A (P 0) X
 ε_surj:c9 ε
 AJ:∀x,ε x=0↔∃y,d 0 y=x
 exact_succ:∀n x,d n x=0↔∃y,d (n+1) y=x
section
variable {X:r}[L X][I A X]
instance(R:gM A X)(n:NN):L (R.P n):=R.instAdd n
instance(R:gM A X)(n:NN):I A (R.P n):=R.instMod n
instance(R:gM A X)(n:NN):cM A (R.P n):=R.instProj n
end
section
variable {X Y:r}[L X][I A X][L Y][I A Y]
def gM.zX(R:gM A X)(n:NN):AddSubgroup (O A (R.P n) Y) where
 carrier:={f | D f (R.d n)=0}
 zero_mem':=by simp
 add_mem':=λ{f g} a b=>by show(D (f+g) (R.d n))=0;rw[ax,show D f (R.d n)=0 from a,show D g (R.d n)=0 from b,e7]
 neg_mem':=λ{f} a=>by show(D (-f) (R.d n))=0;rw[aW,show D f (R.d n)=0 from a,fF]
def gM.zY(R:gM A X)(n:NN):AddSubgroup (R.zX (Y:=Y) (n+1)) where
 carrier:={f | ∃g:O A (R.P n) Y,D g (R.d n)=f.1}
 zero_mem':=⟨0,by simp⟩
 add_mem':=λ{f₁ f₂} ⟨c,b⟩ ⟨e,a⟩=>
  ⟨c+e,by rw[ax,b,a];rfl⟩
 neg_mem':=λ{f} ⟨g,h⟩=>
  ⟨-g,by rw[aW,h];rfl⟩
abbrev gM.cohom(R:gM A X)(n:NN):r:=R.zX (Y:=Y) (n+1) ⧸ R.zY (Y:=Y) n
end
def gM.shift{X:r}[L X][I A X](R:gM A X):gM A (ad R.ε) where
 P n:=R.P (n+1)
 instAdd n:=R.instAdd (n+1)
 instMod n:=R.instMod (n+1)
 instProj n:=R.instProj (n+1)
 d n:=R.d (n+1)
 ε:=(R.d 0).codRestrict (ad R.ε) (λy=>(R.AJ _).mpr ⟨y,rfl⟩)
 ε_surj:=λ⟨x,a⟩=>by obtain⟨y,b⟩:=(R.AJ x).mp a;exact⟨y,c2 b⟩
 AJ:=λx=>by
  constructor
  . intro h;have a:R.d 0 x=0:=o c3 h;exact(R.exact_succ 0 x).mp a
  . rintro⟨y,rfl⟩;apply c2;exact(R.exact_succ 0 _).mpr ⟨y,rfl⟩
 exact_succ n:=R.exact_succ (n+1)
section
variable {P X:r}[L P][I A P][L X][I A X]
abbrev oH(g:O A P X):ShortComplex (ModuleCat.{0} A):=ShortComplex.mk (cY (ad g).subtype) (cY g)
 (cZ (by ext ⟨x,hx⟩;exact hx))
lemma lT(g:O A P X)(b:c9 g):(oH g).ShortExact where
 exact:=by rw[ShortComplex.moduleCat_exact_iff];intro x a;exact⟨⟨x,a⟩,rfl⟩
 mono_f:=(ModuleCat.mono_iff_injective _).mpr c4
 epi_g:=(ModuleCat.epi_iff_surjective _).mpr b
end
def nh{P X Y:r}[L P][I A P][cM A P][L X][I A X][L Y][I A Y](g:O A P X)(h:c9 g)(n:NN) :
  letI:HasExt.{0} (ModuleCat.{0} A):=fZ.{0} (ModuleCat.{0} A)
  Ext.{0} (cX A (ad g)) (cX A Y) (n+1) ≃+ Ext.{0} (cX A X) (cX A Y) (n+2):=by
 letI:HasExt.{0} (ModuleCat.{0} A):=fZ.{0} (ModuleCat.{0} A);have d:(oH g).ShortExact:=lT g h
 haveI:c1 (cX A P):=c0 (cX A P);refine AddEquiv.ofBijective (d.extClass.precomp (cX A Y) (by omega)) ⟨?_,?_⟩
 . rw[fY];intro x f;obtain⟨b,a⟩:=eg d (cX A Y) x (by omega) f;have c:b=0:=ed b;rw[c,ek] at a;exact a.symm
 . intro y;have e:(ea (oH g).g).comp y (e8 (n+2))=0:=ed _;exact ef d (cX A Y) y e (by omega)
def nV{X Y:r}[L X][I A X][L Y][I A Y](R:gM A X) :
  letI:HasExt.{0} (ModuleCat.{0} A):=fZ.{0} (ModuleCat.{0} A)
  R.cohom (Y:=Y) 0 ≃+ Ext.{0} (cX A X) (cX A Y) 1:=by
 letI:HasExt.{0} (ModuleCat.{0} A):=fZ.{0} (ModuleCat.{0} A);have hS:(oH R.ε).ShortExact:=lT R.ε R.ε_surj
 haveI:c1 (cX A (R.P 0)):=c0 (cX A (R.P 0));let j:R.P 1→ₗ[A]ad R.ε:=(R.d 0).codRestrict (ad R.ε) λy=>aM.mpr ((R.AJ _).mpr ⟨y,rfl⟩);have b:c9 j:=λ⟨x,hx⟩=>by obtain⟨y,hy⟩:=(R.AJ x).mp (aM.mp hx);exact⟨y,c2 hy⟩
 let eQ:=a4 j b;have v:∀f:R.zX (Y:=Y) 1,ad j<=ad f.1:=λf x hx=>by obtain⟨z,rfl⟩:=(R.exact_succ 0 x).mp (o c3 (aM.mp hx));exact aM.mpr (ap f.2 z)
 let n (f:R.zX (Y:=Y) 1):O A (ad R.ε) Y:=D (ch (ad j) f.1 (v f)) eQ.symm.1;have a:∀(f:R.zX (Y:=Y) 1) (y:R.P 1),n f (j y)=f.1 y:=λf y=>by show ch (ad j) f.1 (v f) (eQ.symm (eQ (b9 y)))=f.1 y;rw[eQ.symm_apply_apply];rfl
 let c:R.zX (Y:=Y) 1 →+ (O A (ad R.ε) Y):=
  {
    toFun:=n
    map_zero':=U λx=>by obtain⟨y,rfl⟩:=b x;exact(a 0 y).trans rfl
    map_add':=λf g=>U λx=>by obtain⟨y,rfl⟩:=b x;rw[aj,a,a,a];rfl}
 have k:da c:=⟨λM K h=>c2 (U λy=>by rw[<-a M y,<-a K y];exact o (λg=>g (j y)) h),
   λφ=>
    ⟨⟨D φ j,U λz=>by
       show φ (j (R.d 1 z))=0;rw[show j (R.d 1 z)=0 from c2 ((R.exact_succ 0 _).mpr ⟨z,rfl⟩),eL]⟩,
     U λx=>by obtain⟨y,rfl⟩:=b x;exact a _ y⟩⟩
 let δ:R.zX (Y:=Y) 1 →+ Ext.{0} (cX A X) (cX A Y) 1:=(hS.extClass.precomp (cX A Y) (e7 1)).comp
    ((Ext.addEquiv₀ (X:=cX A (ad R.ε)) (Y:=cX A Y)).symm.toAddMonoidHom.comp ((⟨⟨cY,rfl⟩,λ_ _=>rfl⟩:(O A (ad R.ε) Y) →+ _).comp c))
 have i:∀f:R.zX (Y:=Y) 1,δ f=hS.extClass.comp (ea (cY (c f))) (e7 1):=λ_=>rfl;have t:δ.ker=R.zY (Y:=Y) 0:=by
  ext f;constructor
  . intro hf;rw[AddMonoidHom.mem_ker,i] at hf;obtain⟨u,B⟩:=eg hS (cX A Y) _ (e7 1) hf;refine⟨(ec u).hom,U λy=>?_⟩;have m:(oH R.ε).f ≫ ec u=cY (c f):=ec.symm.injective (by show ea _=ea _;rw[<-eb,eh];exact B);rw[<-a f y];exact ap (o ModuleCat.Hom.hom m) (j y)
  .
    rintro⟨g,hg⟩;rw[AddMonoidHom.mem_ker,i];have m:(ea (oH R.ε).f).comp (ea (cY g)) (e8 0)=ea (cY (c f)):=by rw[eb];congr 1;apply cZ;ext x;obtain⟨y,rfl⟩:=b x;show g (R.d 0 y)=n f (j y);rw[a];exact ap hg y
    rw[<-m,<-ei (a₁₂:=1) (a₂₃:=0) _ _ _ (e7 1) (e8 0) (by omega),
      hS.extClass_comp,ej]
 have q:c9 δ:=λe=>by obtain⟨p,F⟩:=ef hS (cX A Y) e (ed _) (e7 1);obtain⟨f,hf⟩:=k.2 (ec p).hom;exact⟨f,by rw[i,hf,show ea (cY (ec p).hom)=p from eh p];exact F⟩
 exact(QuotientAddGroup.quotientAddEquivOfEq t.symm).trans
  (QuotientAddGroup.quotientKerEquivOfSurjective δ q)
def qQ{X Y:r}[L X][I A X][L Y][I A Y](R:gM A X):∀n:NN,
   letI:HasExt.{0} (ModuleCat.{0} A):=fZ.{0} (ModuleCat.{0} A)
   R.cohom (Y:=Y) n ≃+ Ext.{0} (cX A X) (cX A Y) (n+1)
 | 0=>nV R
 | n+1=>(qQ R.shift n).trans (nh R.ε R.ε_surj n)
end ExtResolutions
section FGProjAndFrobenius
abbrev ww(K R M b:r)[es K][et R][er K R][L M][I R M][L b][I R b][I K b][ep K R b]:I K (O R M b) where
 smul c f:=
  AN (λm=>c•f m) (λx y=>by rw[S,fj]) (λa x=>by
    show c•f (a•x)=a•(c•f x)
    rw[f.map_smul,<-eH R c,<-eH R c,fq,fq,dN])
 one_smul f:=by ext m;exact fo K _
 mul_smul e d f:=by ext m;exact fp e d _
 smul_zero c:=by ext m;exact fk c
 smul_add c f g:=by ext m;exact fj c _ _
 add_smul e d f:=by ext m;exact fh e d _
 zero_smul f:=by ext m;exact fl K _
structure gT(R:r)[et R](P:r)[L P][I R P] where
 F:NN
 AH:O R P (ev F->R)
 AI:O R (ev F->R) P
 i:∀x,AI (AH x)=x
section
variable {R P:r}[et R][L P][I R P]
lemma gT.zI(h:gT R P):cM R P:=by
 refine cM.of_lifting_property ?_;intro M c _ _ _ _ f g m;let e:ev h.F->M:=λi=>cG (m (g (h.AI (du i 1))));have n:∀i,f (e i)=g (h.AI (du i 1)):=λi=>cH (m (g (h.AI (du i 1))));let d:O R (ev h.F->R) M:=AN (λv=>∑i,v i•e i) (λv a=>by simp[fh,dg]) (λb v=>by simp[dk,fq])
 refine⟨D d h.AH,?_⟩;ext x;show f (∑i,h.AH x i•e i)=g x;rw[eV]
 simp_rw[eJ,n,<-eJ,<-eV];have k:∑i:ev h.F,h.AH x i•du i (1:R)=h.AH x:=by ext j;simp[df,dv]
 rw[k,h.i]
lemma gT.toModuleFinite(a:gT R P):cK R P:=cV a.AI (dc a.i)
lemma gT.AB(a:gT R P)(p:P):p=∑i:ev a.F,a.AH p i•a.AI (du i 1):=by
 have b:a.AH p=∑i:ev a.F,a.AH p i•du i (1:R):=by ext j;simp[df,dv]
 conv_lhs=>rw[<-a.i p,b]
 rw[eV];exact dd rfl λi _=>eJ a.AI _ _
end
def gT.prod{R P c:r}[et R][L P][I R P][L c][I R c](d:gT R P)(e:gT R c):gT R (P × c) where
 F:=d.F+e.F
 AH:=
  AN (λx i=>
    if h:i.1 < d.F then d.AH x.1 ⟨i.1,h⟩
    else e.AH x.2 ⟨i.1-d.F,by omega⟩) (λx y=>by ext i;by_cases h:i.1 < d.F <;> simp[h]) (λa x=>by ext i;by_cases h:i.1 < d.F <;> simp[h])
 AI:=
  AN (λv=>
    (d.AI (λi=>v ⟨i.1,by omega⟩),e.AI (λj=>v ⟨d.F+j.1,by omega⟩))) (λv b=>by
    ext
    . show d.AI _=d.AI _+d.AI _;rw[<-S];rfl
    . show e.AI _=e.AI _+e.AI _;rw[<-S];rfl) (λa v=>by
    ext
    . show d.AI _=a•d.AI _;rw[<-eJ];rfl
    . show e.AI _=a•e.AI _;rw[<-eJ];rfl)
 i:=λ⟨x,y⟩=>by
  ext
  . have:(λi:ev d.F=>if h:i.1 < d.F then d.AH x ⟨i.1,h⟩ else e.AH y ⟨i.1-d.F,by omega⟩)=d.AH x:=(by ext i;simp[i.2]);exact(o d.AI this).trans (d.i x)
  . have:(λj:ev e.F=>if h:d.F+j.1 < d.F then d.AH x ⟨d.F+j.1,h⟩ else e.AH y ⟨d.F+j.1-d.F,by omega⟩)=e.AH y:=(by ext j;have f:¬(d.F+j.1 < d.F):=(by omega);simp[f]);exact(o e.AI this).trans (e.i y)
def la(R:r)[et R]:gT R R where
 F:=1
 AH:=AN (λa _=>a) (λ_ _=>rfl) (λ_ _=>rfl)
 AI:=aC 0
 i:=λ_=>rfl
def i5{R P a:r}[et R][L P][I R P][L a][I R a](b:gT R a)(i:O R P a)(p:O R a P)(c:∀x,p (i x)=x):gT R P where
 F:=b.F
 AH:=D b.AH i
 AI:=D p b.AI
 i:=λx=>by simp[b.i,c]
def hO{R P:r}[et R][L P][I R P][cK R P][cM R P]:gT R P:=
 let g:=cK.fg_top (R:=R) (M:=P)
 let a:Finset P:=cG g
 have j:cC R (a:Set P)=⊤:=cH g
 let e:=a.equivFin
 let p:O R (ev a.card->R) P:=AN (λv=>∑i:ev a.card,v i•(e.symm i).1) (λv d=>by simp[fh,dg]) (λb v=>by simp[dk,fq])
 have k:c9 p:=λx=>by have h:x ∈ cC R (a:Set P):=(by rw[j];trivial);rw[dF] at h;obtain⟨c,m⟩:=h;refine⟨λi=>c (e.symm i),?_⟩;show ∑i:ev a.card,c (e.symm i)•(e.symm i).1=x;rw[<-m,dG,dH _ _ (by simp)];exact Fintype.sum_equiv e.symm _ _ (λ_=>rfl)
 let f:=cJ p ae k
 let i:O R P (ev a.card->R):=cG f
 have hi:D p i=ae:=cH f
 ⟨a.card,i,p,λx=>ap (hi) x⟩
structure gv(K A:r)[es K][et A][er K A] where
 Au:O K A K
 nak:A ≃ₐ[K] A
 At:∀a b:A,Au (a*b)=Au (b*nak a)
 nondeg:∀a:A,(∀b:A,Au (b*a)=0)->a=0
structure gx(K A:r)[es K][et A][er K A] where
 val:O K A K
section
variable {K A:r}[es K][et A][er K A]{x y:gx K A}
lemma lD(h:x.1=y.1):x=y:=by cases x;cases y;congr
lemma gx.V(h:∀a,x.1 a=y.1 a):x=y:=lD (U h)
end
instance(K A:r)[es K][et A][er K A]:L (gx K A):=dX
 {toFun:=gx.val,invFun:=gx.mk,left_inv:=λ_=>rfl,right_inv:=λ_=>rfl}
instance(K A:r)[es K][et A][er K A]:I K (gx K A) where
 smul c f:=⟨c•f.1⟩
 one_smul f:=by refine gx.V λx=>?_;exact fo K _
 mul_smul a b f:=by refine gx.V λx=>?_;exact fp a b _
 smul_zero c:=by refine gx.V λx=>?_;exact fk c
 smul_add c f g:=by refine gx.V λx=>?_;exact fj c _ _
 add_smul a b f:=by refine gx.V λx=>?_;exact fh a b _
 zero_smul f:=by refine gx.V λx=>?_;exact fl K _
instance(K A:r)[es K][et A][er K A]:I A (gx K A) where
 smul a f:=⟨AN (λb=>f.1 (b*a)) (λx y=>by rw[ff,S]) (λc x=>by rw[dO,eJ];rfl)⟩
 one_smul f:=by refine gx.V λb=>?_;show f.1 (b*1)=f.1 b;rw[fd]
 mul_smul e d f:=by refine gx.V λb=>?_;show f.1 (b*(e*d))=f.1 ((b*e)*d);rw[fe]
 smul_zero a:=by refine gx.V λb=>?_;rfl
 smul_add a f g:=by refine gx.V λb=>?_;rfl
 add_smul e d f:=by refine gx.V λb=>?_;show f.1 (b*(e+d))=f.1 (b*e)+f.1 (b*d);rw[fg,S]
 zero_smul f:=by refine gx.V λb=>?_;show f.1 (b*0)=0;rw[fz,eL]
lemma l6{K X Y:r}[es K][L X][I K X][L Y][I K Y](f:O K X Y)(h:c8 f)(c:O K X K):∃g:O K Y K,∀x,g (f x)=c x:=by obtain⟨a,i⟩:=cw (ac f);let e:AM K (ac f) X:=(bk f h).symm;let b:O K (ac f) K:=D c e.1;let p:O K Y (ac f):=cr _ _ i;refine⟨D b p,λx=>?_⟩;show c (e (p (f x)))=c x;have d:p (f x)=⟨f x,⟨x,rfl⟩⟩:=cs i ⟨f x,⟨x,rfl⟩⟩;rw[d];have j:e ⟨f x,⟨x,rfl⟩⟩=x:=bg (bk f h) x;rw[j]
lemma lS{K Y:r}[es K][L Y][I K Y](a:ew K Y)(c:O K a K):∃d:O K Y K,∀x:a,d x.1=c x:=by obtain⟨b,e⟩:=cw a;exact⟨D c (cr a b e),λx=>by show c (cr a b e x.1)=c x;rw[cs e x]⟩
lemma nK{K A B:r}[es K][L A][I K A][L B][I K B](d:O K A B)(e:O K A K)(h:∀a,d a=0->e a=0):∃c:O K B K,∀a,c (d a)=e a:=by let b:O K (ac d) K:=D (ch (ad d) e (λa g=>h a g)) d.quotKerEquivRange.symm.1;obtain⟨c,f⟩:=lS (ac d) b;refine⟨c,λa=>?_⟩;have i:c (d a)=b ⟨d a,a,rfl⟩:=f ⟨d a,a,rfl⟩;have j:d.quotKerEquivRange.symm ⟨d a,a,rfl⟩=b9 a:=d.quotKerEquivRange.injective (by rw[bd];rfl);rw[i];dsimp only[b,ab,bc];rw[j];rfl
lemma nQ{R A B b:r}[et R][L A][I R A][L B][I R B][L b][I R b][cN R b](d:O R A B)(f:O R A b)(h:∀a,d a=0->f a=0):∃g:O R B b,D g d=f:=by let c:O R (ac d) b:=D (ch (ad d) f (λa e=>h a e)) d.quotKerEquivRange.symm.1;obtain⟨g,j⟩:=cN.out (ac d).subtype c4 c;refine⟨g,U λa=>?_⟩;have i:g (d a)=c ⟨d a,a,rfl⟩:=j ⟨d a,a,rfl⟩;have k:d.quotKerEquivRange.symm ⟨d a,a,rfl⟩=b9 a:=d.quotKerEquivRange.injective (by rw[bd];rfl);show g (d a)=f a;rw[i];dsimp only[c,ab,bc];rw[k];rfl
lemma mZ{K V:r}[es K][L V][I K V]{v:V}(j:v≠0):∃d:cS K V,d v≠0:=by
 let f:O K K V:=AN (λc=>c•v) (λb a=>fh b a v) (λb a=>by simp[fq])
 have k:c8 f:=by intro b a h;have i:(b-a)•v=0:=(by rw[fs];exact fA.mpr h);exact fA.mp ((f6.mp i).resolve_right j)
 obtain⟨d,e⟩:=l6 f k ae;refine⟨d,?_⟩;have g:=e 1;change d ((1:K)•v)=1 at g;rw[fo] at g;rw[g];exact one_ne_zero
lemma mn(K A:r)[es K][et A][er K A]:cN A (gx K A):=by
 refine⟨λ{X Y} _ _ _ _ f z g=>?_⟩;let _:I K X:=Module.compHom X (eG K A);let _:I K Y:=Module.compHom Y (eG K A);have i:∀(c:K) (x:X),c•x=eG K A c•x:=λ_ _=>rfl;have e:∀(c:K) (y:Y),c•y=eG K A c•y:=λ_ _=>rfl;let q:O K X Y:=AN f f.map_add (λc x=>by rw[i,e,f.map_smul];rfl)
 let u:O K X K:=
  AN (λx=>(g x).1 1) (λn m=>by show(g (n+m)).1 1=(g n).1 1+(g m).1 1;rw[S];rfl) (λc x=>by
    show(g (eG K A c•x)).1 1=c•(g x).1 1;rw[g.map_smul];show(g x).1 (1*eG K A c)=c•(g x).1 1
    rw[fc,<-fd (eG K A c),<-dM,eJ])
 obtain⟨d,p⟩:=l6 q z u;let h:O A Y (gx K A):=
  AN (λy=>
    ⟨AN (λa=>d (a•y)) (λv t=>by rw[fh,S]) (λc a=>by rw[dM,fp,<-e,eJ];rfl)⟩) (λk j=>by refine gx.V λa=>?_;show d (a•(k+j))=d (a•k)+d (a•j);rw[fj,S]) (λb y=>by
    refine gx.V λa=>?_;show d (a•(b•y))=d ((a*b)•y)
    rw[fp])
 refine⟨h,λx=>?_⟩;refine gx.V λa=>?_;show d (a•f x)=(g x).1 a;rw[<-f.map_smul];have B:d (q (a•x))=u (a•x):=p (a•x);show d (f (a•x))=(g x).1 a;rw[show f (a•x)=q (a•x) from rfl,B];show(g (a•x)).1 1=(g x).1 a;rw[g.map_smul];show(g x).1 (1*a)=(g x).1 a;rw[fc]
section
variable {K A:r}[es K][et A][er K A][cK K A]
def gv.zS(F:gv K A):AM A A (gx K A):=by
 let m:O A A (gx K A):=
  AN (λa=>
    ⟨AN (λb=>F.Au (b*a)) (λx y=>by rw[ff,S]) (λc x=>by rw[dO,eJ];rfl)⟩) (λg f=>by refine gx.V λb=>?_;show F.Au (b*(g+f))=F.Au (b*g)+F.Au (b*f);rw[fg,S]) (λd a=>by
    refine gx.V λb=>?_;show F.Au (b*(d*a))=F.Au ((b*d)*a)
    rw[fe])
 let j:O K A (cS K A):=
  AN (λa=>(m a).1) (λg f=>o gx.val (m.map_add g f)) (λc a=>by
    ext b;show F.Au (b*(c•a))=c*F.Au (b*a)
    rw[dT,eJ,fv])
 have e:c8 j:=by rw[fY];intro a k;exact F.nondeg a (λb=>ap (k) b)
 have i:c9 j:=(a6 (Subspace.dual_finrank_eq (K:=K) (V:=A)).symm).mp e;refine bj m ⟨?_,?_⟩
 . intro g f h;exact e (o gx.val h)
 . intro n;obtain⟨a,k⟩:=i n.1;exact⟨a,lD k⟩
lemma gv.zU(F:gv K A):cN A A:=by have a:cN A (gx K A):=mn K A;let e:=F.zS;refine⟨λ{X Y} _ _ _ _ f c g=>?_⟩;obtain⟨h,b⟩:=a.out f c (D e.1 g);refine⟨D e.symm.1 h,λx=>?_⟩;show e.symm (h (f x))=g x;rw[b x];exact e.symm_apply_apply (g x)
end
structure gA{K A:r}[es K][et A][er K A]
  (σ:A ≃ₐ[K] A) (M:r) where
 val:M
section
variable {K A:r}
lemma lf[es K][et A][er K A]{a:A ≃ₐ[K] A}{M:r}{x y:gA a M}(h:x.1=y.1):x=y:=by cases x;cases y;congr
instance{M:r}[es K][et A][er K A](a:A ≃ₐ[K] A)[L M]:L (gA a M):=dX
 {toFun:=gA.val,invFun:=gA.mk,left_inv:=λ_=>rfl,right_inv:=λ_=>rfl}
instance{M:r}[es K][et A][er K A](c:A ≃ₐ[K] A)[L M][I A M]:I A (gA c M) where
 smul a x:=⟨c a•x.1⟩
 one_smul x:=by apply lf;show c 1•x.1=x.1;rw[eU,fo]
 mul_smul a b x:=by apply lf;show c (a*b)•x.1=c a•(c b•x.1);rw[eT,fp]
 smul_zero a:=by apply lf;exact fk _
 smul_add a x y:=by apply lf;exact fj _ _ _
 add_smul a b x:=by apply lf;show c (a+b)•x.1=c a•x.1+c b•x.1;rw[S,fh]
 zero_smul x:=by apply lf;show c 0•x.1=0;rw[eL,fl]
def gv.nakayamaEquivTwist{M:r}[es K][et A][er K A][cK K A][L M][I A M][I K M][ep K A M][cK K M](F:gv K A):gA F.nak.symm M≃ₗ[A]d4 K A M:=by
 letI:I K (O A M A):=d5 K A M;let X:gA F.nak.symm M→ₗ[A]d4 K A M:=
  AN (λm=>
    AN (λf=>F.Au (f m.1)) (λf g=>by show F.Au (f m.1+g m.1)=_;rw[S]) (λc f=>by
      show F.Au (f m.1*eG K A c)=c*F.Au (f m.1)
      rw[<-dN,<-dM,eJ,fv])) (λe d=>by ext f;show F.Au (f (e.1+d.1))=F.Au (f e.1)+F.Au (f d.1);rw[S,S]) (λa m=>by
    ext f;show F.Au (f (F.nak.symm a•m.1))=F.Au (f m.1*a)
    rw[f.map_smul,fv,F.At,dJ])
 let R:O K (O A M A) (cS K M):=
  AN (λf=>
    AN (λm=>F.Au (f m)) (λe d=>by rw[S,S]) (λc m=>by
      rw[<-eH A c m,f.map_smul,fv,<-dM,eJ]
      rfl)) (λf g=>by ext m;show F.Au (f m+g m)=F.Au (f m)+F.Au (g m);rw[S]) (λc f=>by
    ext m;show F.Au (f m*eG K A c)=c*F.Au (f m)
    rw[<-dN,<-dM,eJ,fv])
 have i:da R:=by
  constructor
  . rw[fY];intro f z;ext m;refine F.nondeg (f m) (λb=>?_);have Y:F.Au (f (b•m))=0:=ap (z) (b•m);simpa[f.map_smul,fv] using Y
  .
   intro k;let n:=F.zS;let f:O A M A:=
    AN (λm=>
      n.symm ⟨AN (λb=>k (b•m)) (λy x=>by rw[fh,S]) (λc b=>by rw[dM,fp,eH,eJ];rfl)⟩) (λe d=>by apply n.injective;rw[n.apply_symm_apply,S,n.apply_symm_apply,n.apply_symm_apply];refine gx.V λb=>?_;show k (b•(e+d))=k (b•e)+k (b•d);rw[fj,S]) (λa m=>by
      apply n.injective;rw[n.apply_symm_apply,eJ,n.apply_symm_apply];refine gx.V λb=>?_;show k (b•(a•m))=k ((b*a)•m)
      rw[fp])
   refine⟨f,?_⟩;ext m;show F.Au (f m)=k m;have P:(n (f m)).1 1=F.Au (1*f m):=rfl;rw[<-fc (f m),<-P]
   have B:n (f m)=⟨AN (λb=>k (b•m)) (λy x=>by rw[fh,S]) (λc b=>by rw[dM,fp,eH,eJ];rfl)⟩:=
    n.apply_symm_apply _
   rw[B];show k ((1:A)•m)=k m;rw[fo]
 let j:AM K (O A M A) (cS K M):=bj R i;refine bj X ⟨?_,?_⟩
 . intro e d h;apply lf;apply(cU K M).injective;ext k;obtain⟨f,z⟩:=i.2 k;have q:=ap (h) f;change F.Au (f e.1)=F.Au (f d.1) at q;have P:k e.1=F.Au (f e.1):=(by rw[<-z];rfl);have B:k d.1=F.Au (f d.1):=(by rw[<-z];rfl);show k e.1=k d.1;rw[P,B,q]
 . intro v;let u:cS K (cS K M):=D v j.symm.1;let m:M:=(cU K M).symm u;refine⟨⟨m⟩,?_⟩;ext f;show F.Au (f m)=v f;have hm:(cU K M) m (j f)=u (j f):=(by rw[bd]);have t:(cU K M) m (j f)=F.Au (f m):=rfl;have p:u (j f)=v f:=(by show v (j.symm (j f))=v f;rw[j.symm_apply_apply]);rw[<-t,hm,p]
end
structure gu(K R:r)[es K][et R][er K R] where
 Au:O K R K
 At:∀a b:R,Au (a*b)=Au (b*a)
 nondeg:∀a:R,(∀b:R,Au (b*a)=0)->a=0
def gu.zT{K R:r}[es K][et R][er K R](a:gu K R):gv K R where
 Au:=a.Au
 nak:=AlgEquiv.refl
 At:=a.At
 nondeg:=a.nondeg
def yI(R:r)[et R](M e:r)[L M][I R M][L e][I R e]:AddSubgroup (O R M e) where
 carrier:={f | ∃(n:NN) (a:O R M (ev n->R)) (b:O R (ev n->R) e),D b a=f}
 zero_mem':=⟨0,0,0,by simp⟩
 add_mem':=λ{f₁ f₂} ⟨g,u,p,A⟩ ⟨t,q,k,z⟩=>by
  let a:O R M (ev (g+t)->R):=
   AN (λm i=>
     if h:i.1 < g then u m ⟨i.1,h⟩ else q m ⟨i.1-g,by omega⟩) (λx y=>by ext i;by_cases h:i.1 < g <;> simp[h]) (λc x=>by ext i;by_cases h:i.1 < g <;> simp[h])
  let b:O R (ev (g+t)->R) e:=
   AN (λv=>
     p (λi=>v ⟨i.1,by omega⟩)+k (λj=>v ⟨g+j.1,by omega⟩)) (λv d=>by
     have P:p (λi=>(v+d) ⟨i.1,by omega⟩) =
       p (λi=>v ⟨i.1,by omega⟩)+p (λi=>d ⟨i.1,by omega⟩):=by
      rw[<-S];rfl
     have F:k (λj=>(v+d) ⟨g+j.1,by omega⟩) =
       k (λj=>v ⟨g+j.1,by omega⟩)+k (λj=>d ⟨g+j.1,by omega⟩):=by
      rw[<-S];rfl
     rw[P,F];abel) (λc v=>by
     have P:p (λi=>(c•v) ⟨i.1,by omega⟩) =
       c•p (λi=>v ⟨i.1,by omega⟩):=by rw[<-eJ];rfl
     have F:k (λj=>(c•v) ⟨g+j.1,by omega⟩) =
       c•k (λj=>v ⟨g+j.1,by omega⟩):=by rw[<-eJ];rfl
     rw[P,F,fj];rfl)
  refine⟨g+t,a,b,?_⟩;ext m;have B:(λi:ev g=>a m ⟨i.1,by omega⟩)=u m:=(by ext i;simp[a,i.2]);have K:(λj:ev t=>a m ⟨g+j.1,by omega⟩)=q m:=(by ext j;show(if h:g+j.1 < g then u m ⟨g+j.1,h⟩ else q m ⟨g+j.1-g,by omega⟩)=q m j;have X:¬(g+j.1 < g):=(by omega);rw[f8 X];exact o (q m) (dt (by simp)));show p (λi=>a m ⟨i.1,by omega⟩)+k (λj=>a m ⟨g+j.1,by omega⟩)=f₁ m+f₂ m;rw[B,K,<-ap (A) m,<-ap (z) m];rfl
 neg_mem':=λ{f} ⟨n,a,b,h⟩=>⟨n,a,-b,by rw[aW,h]⟩
lemma ng{R M d c:r}[et R][L M][I R M][L d][I R d][L c][I R c](e:gT R c)(a:O R M c)(b:O R c d):D b a ∈ yI R M d:=by refine⟨e.F,D e.AH a,D b e.AI,?_⟩;ext m;show b (e.AI (e.AH (a m)))=b (a m);rw[e.i]
section
variable {K R:r}
def pt{a:r}[es K][et R][er K R][L a][I R a](b:gu K R)(n:NN)(f:O R (ev n->R) a)(g:O R a (ev n->R)):K:=∑i:ev n,b.Au (g (f (du i 1)) i)
lemma mg{c b:r}[es K][et R][er K R][L c][I R c][L b][I R b](a:gu K R)(n:NN)(f:O R (ev n->R) c)(h:O R c b)(g:O R b (ev n->R)):pt a n (D h f) g=pt a n f (D g h):=rfl
lemma mO[es K][et R][er K R](a:gu K R)(n m:NN)(f:O R (ev n->R) (ev m->R))(g:O R (ev m->R) (ev n->R)):pt a n f g=pt a m g f:=by
 unfold pt;have b:∀i:ev n,f (du i 1)=∑j:ev m,f (du i 1) j•du j 1:=by intro i;ext k;simp[df,dv]
 have c:∀j:ev m,g (du j 1)=∑i:ev n,g (du j 1) i•du i 1:=by intro j;ext k;simp[df,dv]
 calc
  ∑i:ev n,a.Au (g (f (du i 1)) i)=∑i:ev n,∑j:ev m,a.Au (f (du i 1) j*g (du j 1) i):=by
   refine dd rfl λi _=>?_;conv_lhs=>rw[b i]
   rw[eV,df,eV];refine dd rfl λj _=>?_;rw[eJ];rfl
  _=∑j:ev m,∑i:ev n,a.Au (g (du j 1) i*f (du i 1) j):=by rw[dp];refine dd rfl λj _=>dd rfl λi _=>a.At _ _
  _=∑j:ev m,a.Au (f (g (du j 1)) j):=by
   refine dd rfl λj _=>?_;conv_rhs=>rw[c j]
   rw[eV,df,eV];refine dd rfl λi _=>?_;rw[eJ];rfl
def n9{k:r}[es K][et R][er K R][cK K R][L k][I R k][I K k][ep K R k][cK K k](a:gu K R)(n:NN) :
  letI:=ww K R (ev n->R) k
  letI:=ww K R k (ev n->R)
  AM K (O R (ev n->R) k) (cS K (O R k (ev n->R))):=by
 letI:=ww K R (ev n->R) k
 letI:=ww K R k (ev n->R);let Ψ:O K (O R (ev n->R) k) (cS K (O R k (ev n->R))):=
  AN (λf=>
    AN (λg=>pt a n f g) (λd2 d3=>by simp[pt,S,dg]) (λc g=>by
      simp only[pt,fv,dn];refine dd rfl λi _=>?_;show a.Au (c•g (f (du i 1)) i)=c*a.Au (g (f (du i 1)) i)
      rw[eJ,fv])) (λb3 b1=>by ext g;simp[pt,S,dg]) (λc f=>by
    ext g;simp only[aV,bb,pt,am,fv,dn];refine dd rfl λi _=>?_;have Y:g (c•f (du i 1))=c•g (f (du i 1)):=(by rw[<-eH R c,<-eH R c,g.map_smul]);show a.Au (g (c•f (du i 1)) i)=c*a.Au (g (f (du i 1)) i)
    rw[Y,dz,eJ,fv])
 let q:=a.zT.zS;let m:cS K k->O R k R:=λt=>
  AN (λx=>
    q.symm ⟨AN (λb=>t (b•x)) (λd1 b0=>by rw[fh,S]) (λc b=>by rw[dM,fp,eH,eJ];rfl)⟩) (λB A=>by apply q.injective;rw[q.apply_symm_apply,S,q.apply_symm_apply,q.apply_symm_apply];refine gx.V λb=>?_;show t (b•(B+A))=t (b•B)+t (b•A);rw[fj,S]) (λd x=>by
    apply q.injective;rw[q.apply_symm_apply,eJ,q.apply_symm_apply];refine gx.V λb=>?_;show t (b•(d•x))=t ((b*d)•x)
    rw[fp])
 have y:da Ψ:=by
  let p:ev n->O K (cS K k) (O R k (ev n->R)):=λi=>
   AN (λt=>
     AN (λx j=>if j=i then m t x else 0) (λ_ _=>funext λj=>by by_cases h:j=i <;> simp[h]) (λ_ _=>funext λj=>by by_cases h:j=i <;> simp[h])) (λa3 X=>U λx=>funext λj=>by
     by_cases h:j=i
     . simp only[aV,bb,aj,dy,h,↓reduceIte];apply q.injective;rw[S];show q (q.symm _)=q (q.symm _)+q (q.symm _);rw[q.apply_symm_apply,q.apply_symm_apply,q.apply_symm_apply];exact gx.V λ_=>rfl
     . simp[h]) (λc t=>U λx=>funext λj=>by
     by_cases h:j=i
     .
      simp only[aV,bb,am,dz,dI,h,↓reduceIte];apply q.injective
      rw[show q (c•m t x)=c•q (m t x) by
       rw[<-eH R c,eJ];refine gx.V λb=>?_;show a.Au ((b*eG K R c)*m t x)=c*a.Au (b*m t x);rw[<-dN,fe,<-dM,eJ,fv]]
      show q (q.symm _)=c•q (q.symm _);rw[q.apply_symm_apply,q.apply_symm_apply];exact gx.V λ_=>rfl
     . simp[h])
  constructor
  .
   rw[fY];intro f hf;refine U λe=>?_;rw[show e=∑i:ev n,e i•du i 1 from funext λj=>by simp[df,dv],eV];refine de λi _=>?_;rw[eJ];suffices hfi:f (du i 1)=0 by rw[hfi,fk]
   by_contra hne;obtain⟨t,a0⟩:=mZ (K:=K) hne;have F:pt a n f (p i t)=0:=ap hf (p i t);unfold pt at F;rw[di i (λj _ a1=>by simp[p,a1]) (λhi=>absurd (dj i) hi)] at F;simp only[p,aV,bb,↓reduceIte] at F;have h1:(q (m t (f (du i 1)))).1 1=a.Au (m t (f (du i 1))):=(by show a.Au (1*_)=_;rw[fc]);rw[<-h1,show q (m t (f (du i 1)))=_ from q.apply_symm_apply _] at F;change t ((1:R)•f (du i 1))=0 at F;rw[fo] at F;exact a0 F
  .
   intro M;let v:ev n->k:=λi=>(cU K k).symm (D M (p i));let f:O R (ev n->R) k:=AN (λe=>∑i:ev n,e i•v i) (λ_ _=>by simp[fh,dg]) (λ_ _=>by simp[dk,fq])
   refine⟨f,U λg=>?_⟩;let z:ev n->cS K k:=λi=>
    AN (λx=>a.Au (g x i)) (λ_ _=>by simp[S]) (λc x=>by rw[<-eH R c x,g.map_smul,dz,fv,<-dM,eJ];rfl)
   have u:g=∑i:ev n,p i (z i):=U λx=>funext λj=>by rw[aU,df,di j (λi _ P=>by simp[p,Ne.symm P]) (λhj=>absurd (dj j) hj)];simp only[p,aV,bb,↓reduceIte];apply q.injective;show q (g x j)=q (q.symm _);rw[q.apply_symm_apply];refine gx.V λb=>?_;show a.Au (b*g x j)=a.Au (g (b•x) j);rw[g.map_smul,dz,fv]
   show pt a n f g=M g;conv_rhs=>rw[u,eV]
   exact dd rfl λi _=>by rw[show f (du i 1)=v i by simp[f,dv]];exact ap ((cU K k).apply_symm_apply (D M (p i))) (z i)
 exact bj Ψ y
lemma mJ{M j:r}[es K][et R][er K R][cK K R][L M][I R M][I K M][ep K R M][cK K M][L j][I R j][I K j][ep K R j][cK K j](a:gu K R)(n:NN)(y:O R (ev n->R) M)(a0:c9 y)(ψ:O R j (ad y))(e3:ψ ∉ yI R j (ad y)):∃g:O R M j,pt a n (D g y) (D (ad y).subtype ψ)≠0:=by
 by_contra hnone
 push Not at hnone;have _:cK K (ad y):=cK.of_injective ((ad y).subtype.restrictScalars K) c4;have _:cK R (ad y):=cK.of_restrictScalars_finite K R (ad y);obtain⟨k,hs⟩:=cK.fg_top (R:=R) (M:=ad y);let e:=k.equivFin
 let q:O R (ev k.card->R) (ad y):=AN (λv=>∑i:ev k.card,v i•(e.symm i).1) (λv d=>by simp[fh,dg]) (λb v=>by simp[dk,fq])
 have hq:c9 q:=by intro x;have hx:x ∈ cC R (k:Set (ad y)):=(by rw[hs];trivial);rw[dF] at hx;obtain⟨c,hc⟩:=hx;refine⟨λi=>c (e.symm i),?_⟩;show ∑i:ev k.card,c (e.symm i)•(e.symm i).1=x;rw[<-hc,dG,dH _ _ (by simp)];exact Fintype.sum_equiv e.symm _ _ (λ_=>rfl)
 let _:=ww K R j (ev n->R);let _:=ww K R j (ev k.card->R);let P:O R (ev k.card->R) (ev n->R):=D (ad y).subtype q;let p:O K (O R j (ev k.card->R)) (O R j (ev n->R)):=
  AN (λh=>D P h) (λf1 f0=>by ext x;simp[S]) (λc h=>by
    ext x i;show P (c•h x) i=c•P (h x) i
    rw[<-eH R c,<-eH R c,P.map_smul];rfl)
 let t:O R j (ev n->R):=D (ad y).subtype ψ;have Y:t ∉ ac p:=by rintro⟨h,hh⟩;apply e3;refine⟨k.card,h,q,?_⟩;refine U λx=>c2 ?_;exact ap (hh) x
 obtain⟨m,hW⟩:=cw (ac p);let pW:=cr _ _ hW.symm;have a1:pW t≠(0:m):=by intro hz;have d2:t ∈ ac p:=(by have a3:t ∈ ac p ⊔ m:=(by rw[hW.sup_eq_top];trivial);obtain⟨u,hu,d,hw,b3⟩:=cv.mp a3;have e2:pW u=0:=cu hW.symm ⟨u,hu⟩;have e5:pW d=⟨d,hw⟩:=cs hW.symm ⟨d,hw⟩;have e6:pW t=⟨d,hw⟩:=(by rw[<-b3,S,e2,e5,e8]);have e1:d=0:=o c3 (e6.symm.trans hz);rw[<-b3,e1,e7];exact hu);exact Y d2
 obtain⟨d3,e0⟩:=mZ (K:=K) (V:=m) (by convert a1);let φ:cS K (O R j (ev n->R)):=D d3 pW;have B:φ t≠0:=e0;have F:∀h:O R j (ev k.card->R),φ (D P h)=0:=by intro h;show d3 (pW (p h))=0;have h0:pW (p h)=0:=cu hW.symm ⟨p h,⟨h,rfl⟩⟩;rw[h0,eL]
 let f:O R (ev n->R) j:=(n9 a n).symm φ;have z:∀h:O R j (ev n->R),pt a n f h=φ h:=by intro h;exact ap (((n9 a n).apply_symm_apply φ)) h
 have b0:D f P=0:=by
  apply(n9 a k.card).injective;rw[eL];ext h;show pt a k.card (D f P) h=0
  calc
   pt a k.card (D f P) h=pt a k.card P (D h f):=mg a k.card P f h
   _=pt a n (D h f) P:=mO a k.card n P (D h f)
   _=pt a n f (D P h):=rfl
   _=0:=by rw[z];exact F h
 have X:∀v,y v=0->f v=0:=by intro v hv;obtain⟨d,hw⟩:=hq ⟨v,hv⟩;have e4:P d=v:=o c3 hw;rw[<-e4];exact ap (b0) d
 let g:O R M j:=D (ch (ad y) f X) (y.quotKerEquivOfSurjective a0).symm.1;have b1:D g y=f:=U λv=>by show ch _ f X ((y.quotKerEquivOfSurjective a0).symm (y v))=f v;rw[show(y.quotKerEquivOfSurjective a0).symm (y v)=b9 v from (y.quotKerEquivOfSurjective a0).injective (by rw[bd];rfl)];rfl
 have A:=hnone g;rw[b1,z] at A;exact B A
end
end FGProjAndFrobenius
section CompleteResAndT2
structure gy(K a:r)[es K][et a][er K a] where
 Q:T->r
 instAdd:∀n,L (Q n)
 instMod:∀n,I a (Q n)
 instModK:∀n,I K (Q n)
 instTower:∀n,ep K a (Q n)
 c:∀n,gT a (Q n)
 d:∀n:T,Q (n+1)→ₗ[a]Q n
 exact:∀(n:T) (x:Q (n+1)),d n x=0↔∃y:Q (n+1+1),d (n+1) y=x
 hom_exact:∀(n:T) (f:O a (Q (n+1)) a),D f (d (n+1))=0->∃g:O a (Q n) a,D g (d n)=f
section
variable {K e:r}[es K][et e][er K e]
instance(a:gy K e)(n:T):L (a.Q n):=a.instAdd n
instance(a:gy K e)(n:T):I e (a.Q n):=a.instMod n
instance(a:gy K e)(n:T):I K (a.Q n):=a.instModK n
instance(a:gy K e)(n:T):ep K e (a.Q n):=a.instTower n
def gy.A(c:gy K e){a b:T}(h:a=b):c.Q a≃ₗ[e]c.Q b:=h ▸ bi e (c.Q a)
@[simp] lemma iX(b:gy K e)(a:T)(x:b.Q a):b.A rfl x=x:=rfl
@[simp] lemma gy.h(b:gy K e){a:T}(h:a=a)(x:b.Q a):b.A h x=x:=rfl
lemma gy.M(d:gy K e){a b c:T}(g:a=b)(f:b=c)(x:d.Q a):d.A f (d.A g x)=d.A (g.trans f) x:=by subst g;subst f;rfl
lemma gy.X(c:gy K e){a b:T}(h:a=b)(x:c.Q (a+1)):c.A h (c.d a x)=c.d b (c.A (by rw[h]) x):=by subst h;rfl
lemma gy.zP(a:gy K e)(n:T):D (a.d n) (a.d (n+1))=0:=by ext x;exact(a.exact n (a.d (n+1) x)).mpr ⟨x,rfl⟩
end
lemma gy.zV{K a P:r}[es K][et a][er K a][L P][I a P](b:gy K a)(j:gT a P)(n:T)(f:O a (b.Q (n+1)) P)(q:D f (b.d (n+1))=0):∃g:O a (b.Q n) P,D g (b.d n)=f:=by
 have h:∀i:ev j.F,∃g:O a (b.Q n) a,D g (b.d n)=D (D (aC i) j.AH) f:=by intro i;refine b.hom_exact n (D (D (aC i) j.AH) f) ?_;rw[ao,q,aq]
 let k:ev j.F->O a (b.Q n) a:=λi=>cG (h i);have m:∀i,D (k i) (b.d n)=D (D (aC i) j.AH) f:=λi=>cH (h i);let e:O a (b.Q n) (ev j.F->a):=AN (λx i=>k i x) (λx y=>by ext i;exact(k i).map_add x y) (λc x=>by ext i;exact(k i).map_smul c x)
 refine⟨D j.AI e,?_⟩;ext x;have p:e (b.d n x)=j.AH (f x):=by ext i;exact ap ((m i)) x
 show j.AI (e (b.d n x))=f x;rw[p,j.i]
structure gC{K b:r}[es K][et b][er K b]
  (a:gy K b) (k:T) where
 f:∀n:T,a.Q (n+k)→ₗ[b]a.Q n
 comm:∀n:T,D (a.d n) (f (n+1))=D (f n) (D (a.d (n+k)) (a.A (by ring:(n+1)+k=(n+k)+1)).1)
section
variable {K e:r}[es K][et e][er K e]
lemma gC.zG{c:gy K e}{k:T}(d:gC c k){a b:T}(h:a=b)(x:c.Q (a+k)):c.A h (d.f a x)=d.f b (c.A (by rw[h]) x):=by subst h;rfl
def gC.id(a:gy K e):gC a 0 where
 f n:=(a.A (e7 n)).1
 comm n:=by ext x;show a.d n (a.A (e7 (n+1)) x)=a.A (e7 n) (a.d (n+0) (a.A _ x));rw[a.X (e7 n),a.M]
def gC.sub{a:gy K e}{k:T}(b c:gC a k):gC a k where
 f n:=b.f n-c.f n
 comm n:=by rw[ay,az,b.comm n,c.comm n]
def gC.Y{a:gy K e}{k:T}(b:gC a k):Prop:=∃h:∀n:T,a.Q (n+k)→ₗ[e]a.Q (n+1),∀n:T,b.f n=D (a.d n) (h n)+(D (a.A (by ring:(n-1)+1=n)).1 (h (n-1))).comp
 (D (a.d (n-1+k)) (a.A (by ring:n+k=(n-1+k)+1)).1)
abbrev gy.Z(a:gy K e):r:=a.Q 0 ⧸ ac (a.d 0)
end
structure gr(e:r)[et e] where
 Q:T->r
 instAdd:∀n,L (Q n)
 instMod:∀n,I e (Q n)
 c:∀n,gT e (Q n)
 d:∀n:T,Q (n+1)→ₗ[e]Q n
 exact:∀(n:T) (x:Q (n+1)),d n x=0↔∃y:Q (n+1+1),d (n+1) y=x
section
variable {e:r}[et e]
instance(a:gr e)(n:T):L (a.Q n):=a.instAdd n
instance(a:gr e)(n:T):I e (a.Q n):=a.instMod n
def gr.A(c:gr e){a b:T}(h:a=b):c.Q a≃ₗ[e]c.Q b:=h ▸ bi e (c.Q a)
@[simp] lemma gr.h(b:gr e){a:T}(h:a=a)(x:b.Q a):b.A h x=x:=rfl
lemma gr.M(d:gr e){a b c:T}(g:a=b)(f:b=c)(x:d.Q a):d.A f (d.A g x)=d.A (g.trans f) x:=by subst g;subst f;rfl
lemma gr.X(c:gr e){a b:T}(h:a=b)(x:c.Q (a+1)):c.A h (c.d a x)=c.d b (c.A (by rw[h]) x):=by subst h;rfl
lemma gr.zP(a:gr e)(n:T):D (a.d n) (a.d (n+1))=0:=U λx=>(a.exact n (a.d (n+1) x)).mpr ⟨x,rfl⟩
end
section
variable {K e:r}[es K][et e][er K e]
def gy.toAcyclic(a:gy K e):gr e where
 Q:=a.Q;instAdd:=a.instAdd;instMod:=a.instMod;c:=a.c;d:=a.d;exact:=a.exact
lemma mv(g:gy K e)(i:gr e)(k j:T)(f:∀n:T,g.Q (n+k)→ₗ[e]i.Q n)(b0:∀n:T,D (i.d n) (f (n+1))=D (f n) (D (g.d (n+k)) (g.A (by ring:(n+1)+k=(n+k)+1)).1))(s0:g.Q (j+k)→ₗ[e]i.Q (j+1))(b3:g.Q ((j-1)+k)→ₗ[e]i.Q ((j-1)+1))(e3:f j=D (i.d j) s0+D (D (i.A (by ring:(j-1)+1=j)).1 b3) (D (g.d (j-1+k)) (g.A (by ring:j+k=(j-1+k)+1)).1)):∃c:∀n:T,g.Q (n+k)→ₗ[e]i.Q (n+1),∀n:T,f n=D (i.d n) (c n)+D (D (i.A (by ring:(n-1)+1=n)).1 (c (n-1))) (D (g.d (n-1+k)) (g.A (by ring:n+k=(n-1+k)+1)).1):=by
 let e1 {a b:T} (h:a=b):=(g.A h).1;let e2 {a b:T} (h:a=b):=(i.A h).1;have e4:∀{a b:T} (h:a=b) (z:g.Q (a+k)),i.A h (f a z)=f b (g.A (by rw[h]) z):=by rintro a _ rfl z;rfl
 let St (p:T):=
  {u:(g.Q (p+k)→ₗ[e]i.Q (p+1)) × (g.Q ((p-1)+k)→ₗ[e]i.Q p) //
   f p=D (i.d p) u.1+D u.2 (D (g.d (p-1+k)) (e1 (by ring)))}
 let q {a b:T} (h:a=b) (u:St a):St b:=by subst h;exact u
 have a1:∀{a b:T} (h:a=b) (u:St a) z,(q h u).1.1 z=i.A (by rw[h]) (u.1.1 (g.A (by rw[h]) z)):=by rintro a _ rfl u z;rfl
 have B:∀{a b:T} (h:a=b) (u:St a) z,(q h u).1.2 z=i.A h (u.1.2 (g.A (by rw[h]) z)):=by rintro a _ rfl u z;rfl
 have e5:∀(p:T) (u:St p),∃s1:g.Q ((p+1)+k)→ₗ[e]i.Q ((p+1)+1),f (p+1)=D (i.d (p+1)) s1+D (D u.1.1 (e1 (by ring))) (D (g.d (p+1-1+k)) (e1 (by ring))):=λp u=>by
  let M:=f (p+1)-D (D u.1.1 (e1 (by ring))) (D (g.d (p+1-1+k)) (e1 (by ring)));have e0:∀x,M x ∈ ac (i.d (p+1)):=λx=>(i.exact p _).mp<|by
   have a3:=ap (b0 p) x;dsimp only[M,e1,ak,ab,bc] at a3 ⊢;rw[eO,a3,g.X (by ring:p+1-1+k=p+k),g.M];have hu:=ap u.2 (g.d (p+k) (g.A (by ring) x));dsimp only[e1,aj,ab,bc] at hu
   rw[hu,g.X (by ring:p+k=(p-1+k)+1),
    show g.d (p-1+k) (g.d (p-1+k+1) _)=0 from ap (g.zP (p-1+k)) _,eL,e7,e9]
  have _:cM e (g.Q ((p+1)+k)):=(g.c _).zI;obtain⟨s1,e6⟩:=cJ (aL (i.d (p+1)))
   (M.codRestrict _ e0) (λ⟨_,y,hy⟩=>⟨y,c2 hy⟩)
  exact⟨s1,U λx=>by show f (p+1) x=i.d (p+1) (s1 x)+_;rw[show i.d (p+1) (s1 x)=M x from o c3 (ap e6 x)];exact(fJ _ _).symm⟩
 let F (p:T) (u:St p):St (p+1):=⟨(cG (e5 p u),D u.1.1 (e1 (by ring))),cH (e5 p u)⟩;have b1:∀(p:T) (u:St p),∃X:g.Q ((p-1-1)+k)→ₗ[e]i.Q (p-1),f (p-1)=D (i.d (p-1)) (D (e2 (by ring)) u.1.2)+D X (D (g.d (p-1-1+k)) (e1 (by ring))):=λp u=>by
  let a0:g.Q ((p-1)+k)→ₗ[e]i.Q ((p-1)+1):=D (e2 (by ring)) u.1.2;let M:g.Q ((p-1-1+k)+1)→ₗ[e]i.Q (p-1):=D (f (p-1)-D (i.d (p-1)) a0) (e1 (by ring));have d3:D M (g.d ((p-1-1+k)+1))=0:=U λx=>by dsimp only[M,a0,e1,e2,ab,ak,bc,al];have a3:=ap (b0 (p-1)) (g.A (by ring:((p-1-1+k)+1)+1=((p-1)+1)+k) x);dsimp only[ab,bc] at a3;rw[g.M] at a3;rw[g.X (by ring:(p-1-1+k)+1=(p-1)+k),<-a3,<-eO];have hq:f ((p-1)+1) (g.A (by ring) x)=i.A (by ring:p=(p-1)+1) (f p (g.A (by ring) x)):=(by rw[e4 (by ring:p=(p-1)+1),g.M]);have hu:=ap u.2 (g.A (by ring:((p-1-1+k)+1)+1=p+k) x);dsimp only[e1,aj,ab,bc] at hu;rw[hq,hu,S,g.M,fO,i.X (by ring:p=(p-1)+1)];exact ap (i.zP (p-1)) _
  obtain⟨X,d2⟩:=g.zV (i.c (p-1)) (p-1-1+k) M d3;exact⟨X,U λx=>by have h1:=ap d2 (g.A (by ring) x);dsimp only[M,a0,e1,e2,aj,ab,ak,bc] at h1 ⊢;rw[g.M,g.h] at h1;rw[h1,fN]⟩
 let t (p:T) (u:St p):St (p-1):=⟨(D (e2 (by ring)) u.1.2,cG (b1 p u)),cH (b1 p u)⟩;let d1:St j:=⟨(s0,D (e2 (by ring)) b3),e3⟩;let Y:(m:NN)->St (j+m):=Nat.rec (q (by simp) d1) λm u=>q (by push_cast;ring) (F (j+m) u);let A:(m:NN)->St (j-m):=Nat.rec (q (by simp) d1) λm u=>q (by push_cast;ring) (t (j-m) u)
 let st (n:T):St n:=match h:n-j with
  | Int.ofNat m=>q (by rw[d6] at h;omega) (Y m)
  | Int.negSucc m=>q (by rw[d7] at h;push_cast at h ⊢;omega) (A (m+1))
 have P:∀m:NN,st (j+m)=Y m:=λm=>by
  dsimp only[st];split
  . next m' hm'=>rw[d6] at hm';obtain rfl:m'=m:=(by omega);rfl
  . next m' hm'=>rw[d7] at hm';omega
 have v:∀m:NN,st (j-(m+1:NN))=A (m+1):=λm=>by
  dsimp only[st];split
  . next m' hm'=>rw[d6] at hm';omega
  . next m' hm'=>rw[d7] at hm';obtain rfl:m'=m:=(by push_cast at hm';omega);rfl
 have R:∀{a b:T} (h:a=b) (z:g.Q (a+k)),i.A (by rw[h]) ((st a).1.1 z)=(st b).1.1 (g.A (by rw[h]) z):=by rintro a _ rfl z;rfl
 refine⟨λn=>(st n).1.1,λn=>?_⟩;suffices hsp:D (e2 (by ring:(n-1)+1=n)) (st (n-1)).1.1=(st n).1.2 by rw[hsp];exact(st n).2
 rcases h:n-j with m | m
 .
  rw[d6] at h;obtain rfl:n=j+m:=by omega
  cases m with
  | zero=>
   refine U λx=>?_;have h1:=o (i.A (by omega:(j-((1:NN):T))+1=j+((0:NN):T)))
    (R (by omega:(j+((0:NN):T))-1=j-((1:NN):T)) x)
   rw[i.M,v 0] at h1;show i.A _ ((st _).1.1 x)=_;rw[h1,P 0];show i.A _ ((q _ (t _ (q _ d1))).1.1 _)=(q _ d1).1.2 x;rw[a1,B];dsimp only[t,e2,ab,bc];rw[B];simp only[i.M,g.M]
  | succ m=>
   refine U λx=>?_;have h1:=o (i.A (by push_cast;omega:(j+(m:T))+1=j+((m+1:NN):T)))
    (R (by push_cast;omega:(j+((m+1:NN):T))-1=j+(m:T)) x)
   rw[i.M,P m] at h1;show i.A _ ((st _).1.1 x)=_;rw[h1,P (m+1)];show _=(q _ (F _ (Y m))).1.2 x;rw[B];dsimp only[F,e1,ab,bc];rw[g.M]
 .
  rw[d7] at h;obtain rfl:n=j-((m+1:NN):T):=(by push_cast at h ⊢;omega);refine U λx=>?_;have h1:=o (i.A (by push_cast;omega:(j-((m+2:NN):T))+1=j-((m+1:NN):T)))
   (R (by push_cast;omega:(j-((m+1:NN):T))-1=j-((m+2:NN):T)) x)
  rw[i.M,v (m+1)] at h1;show i.A _ ((st _).1.1 x)=_;rw[h1,v m];show i.A _ ((q _ (t _ (A (m+1)))).1.1 _)=_;rw[a1];dsimp only[t,e2,ab,bc];rw[i.M,i.M,i.h,g.M,g.h]
lemma lP(b:gy K e)(c:gr e)(k:T)(f:∀n:T,b.Q (n+k)→ₗ[e]c.Q n)(m:∀n:T,D (c.d n) (f (n+1))=D (f n) (D (b.d (n+k)) (b.A (by ring:(n+1)+k=(n+k)+1)).1))(z:b.Q (k-1)→ₗ[e]c.Q 0 ⧸ ac (c.d 0))(u:D (cg _) (D (f 0) (b.A (e8 k).symm).1)=D z (D (b.d (k-1)) (b.A (by ring:k=(k-1)+1)).1)):∃a:∀n:T,b.Q (n+k)→ₗ[e]c.Q (n+1),∀n:T,f n=D (c.d n) (a n)+D (D (c.A (by ring:(n-1)+1=n)).1 (a (n-1))) (D (b.d (n-1+k)) (b.A (by ring:n+k=(n-1+k)+1)).1):=by
 have _:cM e (b.Q (k-1)):=(b.c (k-1)).zI;obtain⟨j,i⟩:=cJ
  (cg (ac (c.d 0))) z (ck _)
 let h:b.Q ((0-1:T)+k)→ₗ[e]c.Q ((0-1:T)+1):=D (c.A (by ring)).1 (D j (b.A (by ring)).1);let g:b.Q (0+k)→ₗ[e]c.Q 0:=f 0-(D (c.A (by ring)).1 h).comp
   (D (b.d (0-1+k)) (b.A (by ring)).1)
 have p:∀x,g x ∈ ac (c.d 0):=λx=>(b6 _).mp<|by
  show cg _ (g x)=0;dsimp only[g,h,ak,ab,bc];rw[eO,c.M,c.h];have A:=ap i (b.A (by ring:0-1+k=k-1) (b.d (0-1+k) (b.A (by ring) x)));have t:=ap u (b.A (e8 k) x);dsimp only[ab,bc] at A t;rw[b.M,b.h,b.M] at t;rw[A,t,b.X (by ring:(0-1:T)+k=k-1),b.M,e9]
 have _:cM e (b.Q (0+k)):=(b.c (0+k)).zI;obtain⟨v,q⟩:=cJ (aL (c.d 0))
  (g.codRestrict _ p) (λ⟨_,y,B⟩=>⟨y,c2 B⟩)
 exact mv b c k 0 f m v h (U λx=>by show f 0 x=c.d 0 (v x)+_;rw[show c.d 0 (v x)=g x from o c3 (ap q x)];exact(fJ _ _).symm)
end
lemma g7{K a:r}[es K][et a][er K a](b:gy K a){k:T}(c:gC b k)(e:D (cg (ac (b.d 0))) (c.f 0)=0):c.Y:=lP b b.toAcyclic k c.f c.comm 0 (by
 rw[ar];refine U λx=>ap e _)
lemma oh{K c:r}[es K][et c][er K c](e:gy K c)(i:gr c)(k:T)(α:e.Q k→ₗ[c]i.Q 0 ⧸ ac (i.d 0))(d2:D α (e.d k)=0):∃f:∀n:T,e.Q (n+k)→ₗ[c]i.Q n,(∀n:T,D (i.d n) (f (n+1))=D (f n) (D (e.d (n+k)) (e.A (by ring:(n+1)+k=(n+k)+1)).1))/\(D (cg _) (D (f 0) (e.A (e8 k).symm).1))=α:=by
 let B {a b:T} (h:a=b):=(e.A h).1;have _:cM c (e.Q (0+k)):=(e.c (0+k)).zI;obtain⟨f0,b1⟩:=cJ
  (cg (ac (i.d 0))) (D α (B (e8 k))) (ck _)
 let R (p:T):={fm:e.Q (p+k)→ₗ[c]i.Q p //
  ∀x,i.d (p-1) (i.A (by ring) (fm (e.d (p+k) x)))=0}
 let j {a b:T} (h:a=b) (u:R a):R b:=by subst h;exact u
 have A:∀{a b:T} (h:a=b) (u:R a) x,(j h u).1 x=i.A h (u.1 (e.A (by rw[h]) x)):=by rintro a _ rfl u x;rfl
 have z:∀x,i.d ((0:T)-1) (i.A (by ring) (f0 (e.d (0+k) x)))=0:=λx=>by
  obtain⟨y,hy⟩:=(b6 _).mp<|show cg _ (f0 (e.d (0+k) x))=0 by
   have v:=ap b1 (e.d (0+k) x);dsimp only[B,ab,bc] at v;rw[v,e.X (e8 k)];exact ap d2 _
  rw[<-hy,i.X (by ring:(0:T)=(0-1)+1)];exact ap (i.zP (0-1)) _
 have X:∀(p:T) (u:R p),∃u1:R (p+1),D (i.d p) u1.1=D u.1 (D (e.d (p+k)) (B (by ring))):=λp u=>by
  let P:=D u.1 (D (e.d (p+k)) (B (by ring:(p+1)+k=(p+k)+1)));have b0:∀x,P x ∈ ac (i.d p):=λx=>by obtain⟨y,hy⟩:=(i.exact (p-1) _).mp (u.2 (e.A (by ring) x));refine⟨i.A (by ring) y,?_⟩;have v:=o (i.A (by ring:(p-1)+1=p)) hy;rw[i.M,i.h,i.X (by ring:(p-1)+1=p)] at v;exact v
  have _:cM c (e.Q ((p+1)+k)):=(e.c _).zI;obtain⟨f1,a3⟩:=cJ (aL (i.d p))
   (P.codRestrict _ b0) (λ⟨_,y,hy⟩=>⟨y,c2 hy⟩)
  have F:D (i.d p) f1=P:=U λx=>o c3 (ap a3 x);refine⟨⟨f1,λx=>?_⟩,F⟩;have hc:=ap F (e.d ((p+1)+k) x);dsimp only[P,B,ab,bc] at hc
  rw[e.X (by ring:(p+1)+k=(p+k)+1),
   show e.d (p+k) (e.d (p+k+1) _)=0 from ap (e.zP (p+k)) _,eL] at hc
  have hq:=o (i.A (by ring:p=(p+1)-1)) hc;rw[eL,i.X (by ring:p=(p+1)-1)] at hq;exact hq
 have M:∀(p:T) (u:R (p+1)),∃u0:R p,D (i.d p) u.1=D u0.1 (D (e.d (p+k)) (B (by ring))):=λp u=>by
  let g:=D (i.d p) (D u.1 (B (by ring:(p+k)+1=(p+1)+k)));have b3:D g (e.d ((p+k)+1))=0:=U λx=>by dsimp only[g,B,ab,bc,al];rw[e.X (by ring:(p+k)+1=(p+1)+k)];have hq:=o (i.A (by ring:(p+1)-1=p)) (u.2 (e.A (by ring) x));rw[eL,i.X (by ring:(p+1)-1=p),i.M,i.h] at hq;exact hq
  obtain⟨f1,a3⟩:=e.zV (i.c p) (p+k) g b3;have F:D (i.d p) u.1=D f1 (D (e.d (p+k)) (B (by ring))):=U λx=>by have v:=ap a3 (e.A (by ring) x);dsimp only[g,B,ab,bc] at v ⊢;rw[e.M,e.h] at v;exact v.symm
  refine⟨⟨f1,λx=>?_⟩,F⟩;have hc:=ap F (e.A (by ring:(p+k)+1=(p+1)+k) x);dsimp only[B,ab,bc] at hc;rw[e.M,e.h] at hc;rw[<-hc,i.X (by ring:p=(p-1)+1)];exact ap (i.zP (p-1)) _
 let t:(m:NN)->R (m:T):=Nat.rec ⟨f0,z⟩ λm u=>j (by push_cast;ring) (cG (X m u));let q:(m:NN)->R (-(m:T)):=Nat.rec ⟨f0,z⟩ λm u=>cG (M (-((m+1:NN):T)) (j (by push_cast;ring) u));let f:∀n:T,e.Q (n+k)→ₗ[c]i.Q n:=λn=>
  match n with | Int.ofNat m=>(t m).1 | Int.negSucc m=>(q (m+1)).1
 have a1:∀{a b:T} (h:a=b) (x:e.Q (a+k)),i.A h (f a x)=f b (e.A (by rw[h]) x):=by rintro a _ rfl x;rfl
 refine⟨f,λn=>?_,U λx=>by have v:=ap b1 (e.A (e8 k).symm x);dsimp only[B,f,t,ab,bc] at v ⊢;rw[e.M,e.h] at v;exact v⟩
 cases n with
 | ofNat m=>refine U λx=>?_;have v:=ap (cH (X m (t m))) x;let x':e.Q (((m+1:NN):T)+k):=e.A (by simp only[d6];omega) x;have d1:e.A (by simp only[d6];omega:((m+1:NN):T)+k=(Int.ofNat m+1)+k) x'=x:=(by dsimp only[x'];rw[e.M,e.h]);have Y:=a1 (by simp only[d6];omega:((m+1:NN):T)=Int.ofNat m+1) x';rw[d1] at Y;have d3:=A (by push_cast;ring:(m:T)+1=((m+1:NN):T)) (cG (X m (t m))) x';show i.d (m:T) (f (Int.ofNat m+1) x)=_;rw[<-Y];show i.d (m:T) (i.A _ ((j (by push_cast;ring:(m:T)+1=((m+1:NN):T)) (cG (X m (t m)))).1 x'))=_;rw[d3,i.M,i.h];dsimp only[x'];rw[e.M,e.h];exact v
 | negSucc m=>
  refine U λx=>?_;have v:=ap (cH (M (-((m+1:NN):T)) (j (by push_cast;ring) (q m))))
   (e.A (by omega:(Int.negSucc m+1)+k=(-((m+1:NN):T)+1)+k) x)
  dsimp only[B,ab,bc] at v;rw[A,e.M] at v;have a0:i.A (by omega:-(m:T)=Int.negSucc m+1)
    ((q m).1 (e.A (by omega:(Int.negSucc m+1)+k=-(m:T)+k) x))=f (Int.negSucc m+1) x:=by
   cases m with
   | zero=>have Y:=a1 (by omega:(0:T)=Int.negSucc 0+1) (e.A (by omega) x);rw[e.M,e.h] at Y;exact Y
   | succ m'=>have Y:=a1 (by omega:-((m'+1:NN):T)=Int.negSucc (m'+1)+1) (e.A (by omega) x);rw[e.M,e.h] at Y;exact Y
  show i.d (-((m+1:NN):T)) (f (Int.negSucc m+1) x)=_;rw[<-a0];rw[e.M] at v;exact v
structure T2(K d:r)[es K][et d][er K d] where
 a:d
 φ:cS K d
 ψ:cS K d
 b:d
section
variable {K d:r}[es K][et d][er K d]
lemma lz{x y:T2 K d}(f:x.a=y.a)(e:x.φ=y.φ)(c:x.ψ=y.ψ)(g:x.b=y.b):x=y:=by cases x;cases y;congr
lemma T2.V{x y:T2 K d}(g:x.a=y.a)(f:∀c,x.φ c=y.φ c)(e:∀c,x.ψ c=y.ψ c)(h:x.b=y.b):x=y:=lz g (U f) (U e) h
def vh(a:d)(b:cS K d):cS K d where
 toFun x:=b (x*a)
 map_add' x y:=by rw[ff,S]
 map_smul' c x:=by rw[dO,eJ];rfl
def uY(b:cS K d)(a:d):cS K d where
 toFun x:=b (a*x)
 map_add' x y:=by rw[fg,S]
 map_smul' c x:=by rw[dT,eJ];rfl
@[simp] lemma p2(a x:d)(b:cS K d):vh a b x=b (x*a):=rfl
@[simp] lemma pO(a x:d)(b:cS K d):uY b a x=b (a*x):=rfl
instance:L (T2 K d):=dX
 {toFun:=λx=>(x.a,x.φ,x.ψ,x.b),invFun:=λt=>⟨t.1,t.2.1,t.2.2.1,t.2.2.2⟩,left_inv:=λ_=>rfl,right_inv:=λ_=>rfl}
@[simp] lemma T2.zero_a:(0:T2 K d).a=0:=rfl
@[simp] lemma T2.zero_φ:(0:T2 K d).φ=0:=rfl
@[simp] lemma kg:(0:T2 K d).ψ=0:=rfl
@[simp] lemma T2.zero_b:(0:T2 K d).b=0:=rfl
@[simp] lemma T2.add_a(x y:T2 K d):(x+y).a=x.a+y.a:=rfl
@[simp] lemma T2.add_φ(x y:T2 K d):(x+y).φ=x.φ+y.φ:=rfl
@[simp] lemma kE(x y:T2 K d):(x+y).ψ=x.ψ+y.ψ:=rfl
@[simp] lemma T2.add_b(x y:T2 K d):(x+y).b=x.b+y.b:=rfl
instance:et (T2 K d) where
 mul x y:=⟨x.a*y.a,vh x.a y.φ+uY x.φ y.b,uY x.ψ y.a+vh x.b y.ψ,x.b*y.b⟩
 one:=⟨1,0,0,1⟩
 mul_assoc x y z:=T2.V (fe _ _ _)
  (λc=>by show z.φ (c*(x.a*y.a))+(y.φ (z.b*c*x.a)+x.φ (y.b*(z.b*c)))=(z.φ (c*x.a*y.a)+y.φ (z.b*(c*x.a)))+x.φ (y.b*z.b*c);simp only[fe,fD])
  (λc=>by show(x.ψ (y.a*(z.a*c))+y.ψ (z.a*c*x.b))+z.ψ (c*(x.b*y.b))=x.ψ (y.a*z.a*c)+(y.ψ (z.a*(c*x.b))+z.ψ (c*x.b*y.b));simp only[fe,fD])
  (fe _ _ _)
 one_mul x:=T2.V (fc _) (λc=>by show x.φ (c*1)+0=_;rw[fd,e7])
  (λc=>by show 0+x.ψ (c*1)=_;rw[fd,e8]) (fc _)
 mul_one x:=T2.V (fd _) (λc=>by show 0+x.φ (1*c)=_;rw[fc,e8])
  (λc=>by show x.ψ (1*c)+0=_;rw[fc,e7]) (fd _)
 left_distrib x y z:=T2.V (gj _ _ _)
  (λc=>by show(y.φ (c*x.a)+z.φ (c*x.a))+x.φ ((y.b+z.b)*c)=_;rw[ff,S];show _=(y.φ _+x.φ _)+(z.φ _+x.φ _);ring)
  (λc=>by show x.ψ ((y.a+z.a)*c)+(y.ψ (c*x.b)+z.ψ (c*x.b))=_;rw[ff,S];show _=(x.ψ _+y.ψ _)+(x.ψ _+z.ψ _);ring)
  (gj _ _ _)
 right_distrib x y z:=T2.V (gk _ _ _)
  (λc=>by show z.φ (c*(x.a+y.a))+(x.φ (z.b*c)+y.φ (z.b*c))=_;rw[fg,S];show _=(z.φ _+x.φ _)+(z.φ _+y.φ _);ring)
  (λc=>by show(x.ψ (z.a*c)+y.ψ (z.a*c))+z.ψ (c*(x.b+y.b))=_;rw[fg,S];show _=(x.ψ _+z.ψ _)+(y.ψ _+z.ψ _);ring)
  (gk _ _ _)
 zero_mul x:=T2.V (fy _) (λc=>by show x.φ (c*0)+0=0;rw[fz,eL,e7])
  (λc=>by show 0+x.ψ (c*0)=0;rw[fz,eL,e8]) (fy _)
 mul_zero x:=T2.V (fz _) (λc=>by show 0+x.φ (0*c)=0;rw[fy,eL,e8])
  (λc=>by show x.ψ (0*c)+0=0;rw[fy,eL,e7]) (fz _)
@[simp] lemma T2.one_a:(1:T2 K d).a=1:=rfl
@[simp] lemma T2.one_φ:(1:T2 K d).φ=0:=rfl
@[simp] lemma k5:(1:T2 K d).ψ=0:=rfl
@[simp] lemma T2.one_b:(1:T2 K d).b=1:=rfl
@[simp] lemma T2.mul_a(x y:T2 K d):(x*y).a=x.a*y.a:=rfl
@[simp] lemma T2.zZ(x y:T2 K d):(x*y).φ=vh x.a y.φ+uY x.φ y.b:=rfl
@[simp] lemma k6(x y:T2 K d):(x*y).ψ=uY x.ψ y.a+vh x.b y.ψ:=rfl
@[simp] lemma T2.mul_b(x y:T2 K d):(x*y).b=x.b*y.b:=rfl
instance:er K (T2 K d) where
 smul c x:=⟨c•x.a,c•x.φ,c•x.ψ,c•x.b⟩
 algebraMap:=
  {
   toFun:=λc=>⟨eG K d c,0,0,eG K d c⟩
   map_one':=by refine T2.V ?_ (λe=>?_) (λe=>?_) ?_ <;> simp
   map_mul':=λg f=>by refine T2.V ?_ (λe=>?_) (λe=>?_) ?_ <;> simp
   map_zero':=by refine T2.V ?_ (λe=>?_) (λe=>?_) ?_ <;> simp
   map_add':=λg f=>by refine T2.V ?_ (λe=>?_) (λe=>?_) ?_ <;> simp}
 commutes' c x:=by
  refine T2.V ?_ (λe=>?_) (λe=>?_) ?_
  . exact dN c x.a
  . show x.φ (e*eG K d c)+0=0+x.φ (eG K d c*e);rw[e7,e8,dN]
  . show 0+x.ψ (e*eG K d c)=x.ψ (eG K d c*e)+0;rw[e7,e8,dN]
  . exact dN c x.b
 smul_def' c x:=by
  refine T2.V ?_ (λe=>?_) (λe=>?_) ?_
  . exact dM c x.a
  . show c*x.φ e=x.φ (e*eG K d c)+0;rw[e7,<-dN,<-dM,eJ,fv]
  . show c*x.ψ e=0+x.ψ (e*eG K d c);rw[e8,<-dN,<-dM,eJ,fv]
  . exact dM c x.b
instance[cK K d]:cK K (T2 K d):=by
 let e:AM K (T2 K d) (d × cS K d × cS K d × d):=AO (λx=>(x.a,x.φ,x.ψ,x.b)) (λt=>⟨t.1,t.2.1,t.2.2.1,t.2.2.2⟩) (λ_=>rfl) (λ_=>rfl) (λ_ _=>rfl) (λ_ _=>rfl)
 exact cW e.symm
end
def jb(K d:r)[es K][et d][er K d]:gv K (T2 K d) where
 Au:=AN (λx=>x.φ 1+x.ψ 1) (λx y=>by show(x.φ 1+y.φ 1)+(x.ψ 1+y.ψ 1)=_;ring) (λc x=>by show c*x.φ 1+c*x.ψ 1=c*(x.φ 1+x.ψ 1);ring)
 nak:=
  {
   toFun:=λx=>⟨x.b,x.ψ,x.φ,x.a⟩
   invFun:=λx=>⟨x.b,x.ψ,x.φ,x.a⟩
   left_inv:=λ_=>rfl
   right_inv:=λ_=>rfl
   map_mul':=λx y=>by
    refine T2.V ?_ (λe=>?_) (λe=>?_) ?_
    . simp
    . simp[fB]
    . simp[fB]
    . simp
   map_add':=λ_ _=>rfl
   commutes':=λ_=>rfl}
 At x y:=by show(y.φ (1*x.a)+x.φ (y.b*1))+(x.ψ (y.a*1)+y.ψ (1*x.b))=(x.ψ (1*y.a)+y.φ (x.a*1))+(y.ψ (x.b*1)+x.φ (1*y.b));simp only[fc,fd];ring
 nondeg x i:=T2.V
  (by
    by_contra hne;obtain⟨h,g⟩:=mZ (K:=K) hne;have f:=i ⟨0,0,h,0⟩;change(x.φ (1*0)+0)+(h (x.a*1)+x.ψ (1*0))=0 at f;simp only[fz,eL,fd,e7,e8] at f;exact g f)
  (λe=>by have f:=i ⟨e,0,0,0⟩;change(x.φ (1*e)+0)+(0+x.ψ (1*0))=0 at f;simp only[fc,fz,eL,e7] at f;exact f)
  (λe=>by have f:=i ⟨0,0,0,e⟩;change(x.φ (1*0)+0)+(0+x.ψ (1*e))=0 at f;simp only[fc,fz,eL,e7,e8] at f;exact f)
  (by
    by_contra hne;obtain⟨h,g⟩:=mZ (K:=K) hne;have f:=i ⟨0,h,0,0⟩;change(x.φ (1*0)+h (x.b*1))+(0+x.ψ (1*0))=0 at f;simp only[fz,eL,fd,e7,e8] at f;exact g f)
structure gS(K a P:r)[es K][et a][er K a]
  [L P] [I a P] where
 fst:P
 snd:d4 K a P
section
variable {K a P:r}[es K][et a][er K a][L P][I a P]
lemma lv{x y:gS K a P}(b:x.1=y.1)(c:x.2=y.2):x=y:=by cases x;cases y;congr
lemma gS.V{x y:gS K a P}(b:x.1=y.1)(c:∀f,x.2 f=y.2 f):x=y:=lv b (by let _:=d5 K a P;exact U c)
instance:L (gS K a P):=
 letI:=d5 K a P
 dX
  {toFun:=λx=>(x.1,x.2),invFun:=λt=>⟨t.1,t.2⟩,left_inv:=λ_=>rfl,right_inv:=λ_=>rfl}
@[simp] lemma gS.zero_fst:(0:gS K a P).1=0:=rfl
@[simp] lemma gS.zero_snd:(0:gS K a P).2=0:=rfl
@[simp] lemma gS.add_fst(x y:gS K a P):(x+y).1=x.1+y.1:=rfl
@[simp] lemma gS.add_snd(x y:gS K a P):(x+y).2=x.2+y.2:=rfl
end
section
variable {K A M:r}[es K][et A][er K A][L M][I A M]
lemma rg{b a:d4 K A M}(h:∀f:O A M A,b f=a f):b=a:=dW b a h
def pG(a:d4 K A M):cS K (O A M A):=by
 have b:∀f g:O A M A,a (f+g)=a f+a g:=by let _:=d5 K A M;intro f g;exact S a f g
 have d:∀(c:K) (f:O A M A),a (d0 A M (eG K A c) f)=c*a f:=by let _:=d5 K A M;intro c f;exact a.map_smul c f
 exact
  AN (λf=>a f) b (λc f=>by
    have h:c•f=d0 A M (eG K A c) f:=by ext m;show c•f m=f m*eG K A c;rw[dM,dN]
    rw[h];exact d c f)
def pY(a:cS K (O A M A)):d4 K A M:=by
 have b:∀f g:O A M A,a (f+g)=a f+a g:=λf g=>S a f g;have d:∀(c:K) (f:O A M A),a (d0 A M (eG K A c) f)=c*a f:=λc f=>by have h:d0 A M (eG K A c) f=c•f:=(by ext m;show f m*eG K A c=c•f m;rw[dM,dN]);rw[h,a.map_smul,fv]
 letI:=d5 K A M;exact
  AN (λf=>a f) b d
end
section
variable {K d P:r}[es K][et d][er K d][L P][I d P]
instance[I K P][ep K d P]:I K (gS K d P):=
 letI:=d5 K d P
 {
  smul:=λc x=>⟨c•x.1,c•x.2⟩
  one_smul:=λx=>by apply lv;exact fo K _;exact fo K _
  mul_smul:=λb a x=>by apply lv;exact fp b a _;exact fp b a _
  smul_zero:=λc=>by apply lv;exact fk c;exact fk c
  smul_add:=λc x y=>by apply lv;exact fj c _ _;exact fj c _ _
  add_smul:=λb a x=>by apply lv;exact fh b a _;exact fh b a _
  zero_smul:=λx=>by apply lv;exact fl K _;exact fl K _}
instance:I (T2 K d) (gS K d P):=
 letI:=d5 K d P
 let i:=d0 d P
 {
  smul:=λh x=>
   ⟨h.a•x.1,AN (λf=>x.2 (i h.b f)+h.ψ (f x.1)) (λf g=>by rw[show i h.b (f+g)=i h.b f+i h.b g from U λp=>by simp[i,d0,ff],S];show _+h.ψ (f x.1+g x.1)=_;rw[S];ring) (λc f=>by
      show x.2 (i h.b (i (eG K d c) f))+h.ψ (f x.1*eG K d c)=c*(x.2 (i h.b f)+h.ψ (f x.1))
      rw[show i h.b (i (eG K d c) f)=i (eG K d c) (i h.b f) from U λp=>by show f p*eG K d c*h.b=f p*h.b*eG K d c;rw[fe,dN,<-fe],
       show x.2 (i (eG K d c) (i h.b f))=c*x.2 (i h.b f) from x.2.map_smul c (i h.b f),
       <-dN,<-dM,eJ,fv];ring)⟩
  one_smul:=λx=>gS.V (fo d _) λf=>by show x.2 (i 1 f)+0=x.2 f;rw[show i 1 f=f from U λp=>by simp[i,d0],e7]
  mul_smul:=λh e x=>gS.V (fp h.a e.a _) λf=>by
   show x.2 (i (h.b*e.b) f)+(h.ψ (e.a*f x.1)+e.ψ (f x.1*h.b))=x.2 (i e.b (i h.b f))+e.ψ (f x.1*h.b)+h.ψ (f (e.a•x.1))
   rw[show i (h.b*e.b) f=i e.b (i h.b f) from U λp=>by simp[i,d0,fe],
    f.map_smul,fv];ring
  smul_zero:=λh=>gS.V (fk _) λf=>by show 0+h.ψ (f 0)=0;rw[eL,eL,e8]
  smul_add:=λh x y=>gS.V (fj h.a _ _) λf=>by show(x.2 (i h.b f)+y.2 (i h.b f))+h.ψ (f (x.1+y.1))=(x.2 (i h.b f)+h.ψ (f x.1))+(y.2 (i h.b f)+h.ψ (f y.1));rw[S,S];ring
  add_smul:=λh e x=>gS.V (fh h.a e.a _) λf=>by show x.2 (i (h.b+e.b) f)+(h.ψ (f x.1)+e.ψ (f x.1))=(x.2 (i h.b f)+h.ψ (f x.1))+(x.2 (i e.b f)+e.ψ (f x.1));rw[show i (h.b+e.b) f=i h.b f+i e.b f from U λp=>by simp[i,d0,fg],S];ring
  zero_smul:=λx=>gS.V (fl d _) λf=>by
   show x.2 (i 0 f)+0=0
   rw[show i 0 f=0 from U λp=>by simp[i,d0],eL,e7]}
instance[I K P][ep K d P]:ep K (T2 K d) (gS K d P):=by
 let _:=d5 K d P;refine⟨λc e x=>?_⟩;refine gS.V ?_ λf=>?_
 . show(c•e.a)•x.1=c•(e.a•x.1);rw[fu]
 . show x.2 (d0 d P (c•e.b) f)+c*e.ψ (f x.1)=c*(x.2 (d0 d P e.b f)+e.ψ (f x.1));have g:d0 d P (c•e.b) f=d0 d P (eG K d c) (d0 d P e.b f):=(by ext p;show f p*(c•e.b)=f p*e.b*eG K d c;rw[dM,dN,fe]);rw[g];have h:x.2 (d0 d P (eG K d c) (d0 d P e.b f))=c*x.2 (d0 d P e.b f):=x.2.map_smul c (d0 d P e.b f);rw[h];ring
end
def gS.map{K d P h:r}[es K][et d][er K d][L P][I d P][L h][I d h](g:O d P h):gS K d P→ₗ[T2 K d]gS K d h:=
 letI:=d5 K d P
 letI:=d5 K d h
 (AN (λx=>
   ⟨g x.1,AN (λf=>x.2 (D f g)) (λj k=>by rw[ax,S]) (λc f=>by
      have i:D (d0 d h (eG K d c) f) g=d0 d P (eG K d c) (D f g):=by ext p;rfl
      exact(o x.2 i).trans (x.2.map_smul c (D f g)))⟩) (λx y=>by refine gS.V ?_ λf=>?_;exact S g x.1 y.1;rfl) (λe x=>by
   refine gS.V ?_ λf=>?_
   . exact eJ g e.a x.1
   .
    have i:D (d0 d h e.b f) g=d0 d P e.b (D f g):=(by ext p;rfl);show x.2 (d0 d P e.b (D f g))+e.ψ (f (g x.1))=x.2 (D (d0 d h e.b f) g)+e.ψ (f (g x.1))
    rw[i]))
def k9(K a:r)[es K][et a][er K a]:gS K a a→ₗ[T2 K a]T2 K a:=
 letI:=d5 K a a
 (AN (λx=>
   ⟨x.1,0,AN (λe=>x.2 (aQ a e)) (λf g=>by have h:aQ a (f+g)=aQ a f+aQ a g:=U λu=>fg u f g;rw[h,S]) (λc e=>by
      have h:aQ a (c•e)=d0 a a (eG K a c) (aQ a e):=U λu=>by show u*(c•e)=(u*e)*eG K a c;rw[dM,dN,fe]
      exact(o x.2 h).trans (x.2.map_smul c _)),0⟩) (λx y=>by refine T2.V ?_ (λe=>?_) (λe=>?_) ?_ <;> simp) (λe x=>by
   refine T2.V ?_ (λd=>?_) (λd=>?_) ?_
   . rfl
   . simp
   .
    show x.2 (d0 a a e.b (aQ a d))+e.ψ (x.1*d)=e.ψ (x.1*d)+x.2 (aQ a (d*e.b));have h:d0 a a e.b (aQ a d)=aQ a (d*e.b):=U λu=>by simp[d0,fe]
    rw[h];ring
   . show(0:a)=e.b*0;rw[fz]))
def kj(K d:r)[es K][et d][er K d]:T2 K d→ₗ[T2 K d]gS K d d:=
 letI:=d5 K d d
 (AN (λh=>
   ⟨h.a,AN (λf=>h.ψ (f 1)) (λf g=>by show h.ψ (f 1+g 1)=_;rw[S]) (λc f=>by
       show h.ψ (f 1*eG K d c)=c*h.ψ (f 1)
       rw[<-dN,<-dM,eJ,fv])⟩) (λh e=>by refine gS.V ?_ λf=>?_;rfl;rfl) (λh e=>by
   refine gS.V ?_ λf=>?_
   . rfl
   .
    show h.ψ (e.a*f 1)+e.ψ (f 1*h.b)=e.ψ (f 1*h.b)+h.ψ (f e.a);have i:f e.a=e.a*f 1:=by have:=f.map_smul e.a 1;simpa using this
    rw[i];ring))
section
variable {K:r}
lemma iJ{a:r}[es K][et a][er K a](x:gS K a a):kj K a (k9 K a x)=x:=by refine lv rfl (rg λf=>?_);show x.2 (aQ a (f 1))=x.2 f;congr 1;refine U λu=>?_;show u*f 1=f u;have:=f.map_smul u 1;simpa using this.symm
lemma gS.sum_fst{a P c:r}[es K][et a][er K a][L P][I a P](b:Finset c)(g:c->gS K a P):(∑i ∈ b,g i).1=∑i ∈ b,(g i).1:=by let p:gS K a P →+ P:=⟨⟨gS.fst,rfl⟩,λ_ _=>rfl⟩;exact eV p g b
lemma gS.sum_snd{a P c:r}[es K][et a][er K a][L P][I a P](b:Finset c)(g:c->gS K a P)(f:O a P a):(∑i ∈ b,g i).2 f=∑i ∈ b,(g i).2 f:=by let p:gS K a P →+ K:=⟨⟨λx=>x.2 f,rfl⟩,λ_ _=>rfl⟩;exact eV p g b
def gS.c{a P:r}[es K][et a][er K a][L P][I a P](e:gT a P):gT (T2 K a) (gS K a P):=by
 letI:=d5 K a P
 letI:=d5 K a (ev e.F->a);let h:gT (T2 K a) (ev e.F->gS K a a):=
  {F:=e.F,AH:=AN (λv i=>k9 K a (v i)) (λv c=>funext λi=>S (k9 K a) (v i) (c i)) (λb v=>funext λi=>eJ (k9 K a) b (v i)),AI:=AN (λc i=>kj K a (c i)) (λm n=>funext λi=>S (kj K a) (m i) (n i)) (λb c=>funext λi=>eJ (kj K a) b (c i)),i:=λv=>funext λi=>iJ (v i)}
 let k:gS K a (ev e.F->a)→ₗ[T2 K a](ev e.F->gS K a a):=AN (λx i=>gS.map (aC i) x) (λx y=>funext λi=>S (gS.map (aC i)) x y) (λb x=>funext λi=>eJ (gS.map (aC i)) b x)
 let g:(ev e.F->gS K a a)→ₗ[T2 K a]gS K a (ev e.F->a):=AN (λv=>∑i:ev e.F,gS.map (aT a (λ_=>a) i) (v i)) (λv c=>by simp[S,dg]) (λb v=>by simp[eJ,dk])
 refine i5 h (D k (gS.map e.AH))
  (D (gS.map e.AI) g) (λx=>?_)
 have q:g (k (gS.map e.AH x))=gS.map e.AH x:=by
  let y:=gS.map e.AH x;show ∑i:ev e.F,gS.map (aT a (λ_=>a) i) (gS.map (aC i) y)=y;refine gS.V ?_ λf=>?_
  . funext f;rw[gS.sum_fst];show(∑i:ev e.F,du i (y.1 i)) f=y.1 f;simp[df,dv]
  . rw[gS.sum_snd];show(∑i:ev e.F,y.2 (D (D f (aT a (λ_=>a) i)) (aC i)))=y.2 f;rw[<-eV];congr 1;refine U λv=>?_;rw[aU];show ∑d:ev e.F,f (du d (v d))=f v;rw[<-eV];congr 1;ext j;simp[df,dv]
 show gS.map e.AI (g (k (gS.map e.AH x)))=x;rw[q];refine gS.V ?_ λf=>?_
 . exact e.i x.1
 . show x.2 (D (D f e.AI) e.AH)=x.2 f;congr 1;refine U λp=>?_;exact o f (e.i p)
def gA.c{A P:r}[es K][et A][er K A](d:A ≃ₐ[K] A)[L P][I A P](c:gT A P):gT A (gA d P) where
 F:=c.F
 AH:=
  AN (λx i=>d.symm (c.AH x.1 i)) (λx y=>funext λi=>by show d.symm (c.AH (x.1+y.1) i)=d.symm (c.AH x.1 i)+d.symm (c.AH y.1 i);rw[S,dy,S]) (λb x=>funext λi=>by
    show d.symm (c.AH (d b•x.1) i)=b*d.symm (c.AH x.1 i)
    rw[c.AH.map_smul,dz,fv,eT,d.symm_apply_apply])
 AI:=AN (λv=>⟨c.AI (λi=>d (v i))⟩) (λv a=>by apply lf;show c.AI _=c.AI _+c.AI _;rw[<-S];congr 1;ext i;exact S d _ _) (λb v=>by apply lf;show c.AI _=d b•c.AI _;rw[<-eJ];congr 1;ext i;exact eT d _ _)
 i:=λx=>by apply lf;have e:(λi=>d (d.symm (c.AH x.1 i)))=c.AH x.1:=(by ext i;exact d.apply_symm_apply _);exact(o c.AI e).trans (c.i x.1)
lemma gS.exact{a:r}[es K][et a][er K a](b:gy K a)(n:T)(x:gS K a (b.Q (n+1))):gS.map (b.d n) x=0↔∃y:gS K a (b.Q (n+1+1)),gS.map (b.d (n+1)) y=x:=by
 constructor
 .
  intro k;obtain⟨j,h⟩:=(b.exact n x.1).mp (o gS.fst k);let p:cS K (O a (b.Q (n+1)) a):=pG x.2;let c:O K (O a (b.Q (n+1)) a) (O a (b.Q (n+1+1)) a):=AN (λf=>D f (b.d (n+1))) (λ_ _=>ax _ _ _) (λ_ _=>U λ_=>rfl)
  obtain⟨i,e⟩:=nK c p λf m=>
   let⟨g,hg⟩:=b.hom_exact n f m;hg ▸ ez (o dV (o gS.snd k)) g
  exact⟨⟨j,pY i⟩,lv h (rg λf=>e f)⟩
 . rintro⟨y,rfl⟩;exact lv (ap (b.zP n) y.1) (rg λf=>by show y.2 (D (D f (b.d n)) (b.d (n+1)))=0;rw[ao,b.zP n,aq,eL])
abbrev lG{a:r}[es K][et a][er K a](b:gy K a):r:=gS K a (b.Q 0) ⧸ ac (gS.map (b.d 0))
instance{a:r}[es K][et a][er K a][cK K a](b:gy K a):cK (T2 K a) (lG b):=
 have _:cK (T2 K a) (gS K a (b.Q 0)):=(gS.c (b.c 0)).toModuleFinite
 cV (cg _) (ck _)
instance{a:r}[es K][et a][er K a][cK K a](b:gy K a):cK K (lG b):=cK.trans (T2 K a) (lG b)
def gS.A{c:r}[es K][et c][er K c](d:gy K c){a b:T}(h:a=b):gS K c (d.Q a)≃ₗ[T2 K c]gS K c (d.Q b):=h ▸ bi (T2 K c) (gS K c (d.Q a))
lemma i7{c:r}[es K][et c][er K c](e:gy K c){a b:T}(h:a=b)(x:gS K c (e.Q (a+1))):gS.A e h (gS.map (e.d a) x)=gS.map (e.d b) (gS.A e (by rw[h]) x):=by subst h;rfl
lemma gS.M{d:r}[es K][et d][er K d](e:gy K d){a b c:T}(g:a=b)(f:b=c)(x:gS K d (e.Q a)):gS.A e f (gS.A e g x)=gS.A e (g.trans f) x:=by subst g;subst f;rfl
lemma iC{c:r}[es K][et c][er K c](d:gy K c){a b:T}(h:a=b)(p:d.Q a):gS.A d h ⟨p,0⟩=⟨d.A h p,0⟩:=by subst h;rfl
abbrev i0{a:r}[es K][et a][er K a](b:gy K a):gM (T2 K a) (lG b) where
 P n:=gS K a (b.Q (n:T))
 instAdd _:=fT
 instMod _:=fT
 instProj n:=(gS.c (b.c (n:T))).zI
 d n:=(gS.map (b.d (n:T))).comp
  (gS.A b (by push_cast;ring:((n+1:NN):T)=(n:T)+1)).1
 ε:=cg (ac (gS.map (b.d 0)))
 ε_surj:=ck _
 AJ x:=by
  rw[ci,b6];constructor
  . rintro⟨y,rfl⟩;exact⟨gS.A b (by norm_num) y,by simp[gS.A]⟩
  . rintro⟨y,rfl⟩;exact⟨gS.A b (by norm_num) y,rfl⟩
 exact_succ n x:=by
  have c:=gS.exact b (n:T)
   (gS.A b (by push_cast;ring:((n+1:NN):T)=(n:T)+1) x)
  constructor
  .
   intro f;obtain⟨y,e⟩:=c.mp f;refine⟨gS.A b (by push_cast;ring:(n:T)+1+1=((n+2:NN):T)) y,?_⟩;apply(gS.A b (by push_cast;ring:((n+1:NN):T)=(n:T)+1)).injective;dsimp only[ab,bc]
   rw[i7 b (by push_cast;ring:((n+1:NN):T)=(n:T)+1),
    gS.M,gS.M]
   exact e
  . rintro⟨y,rfl⟩;dsimp only[ab,bc];rw[i7 b (by push_cast;ring:((n+1:NN):T)=(n:T)+1)];exact(gS.exact b (n:T) _).mpr ⟨_,rfl⟩
def gA.map{A M b:r}[es K][et A][er K A](c:A ≃ₐ[K] A)[L M][I A M][L b][I A b](f:O A M b):gA c M→ₗ[A]gA c b:=AN (λx=>⟨f x.1⟩) (λx y=>by apply lf;exact S f x.1 y.1) (λa x=>by apply lf;exact eJ f (c a) x.1)
abbrev iu{a:r}[es K][et a][er K a](b:gy K a):gM (T2 K a) (gA (jb K a).nak (lG b)) where
 P n:=gA (jb K a).nak (gS K a (b.Q (n:T)))
 instAdd _:=fT
 instMod _:=fT
 instProj n:=(gA.c (jb K a).nak (gS.c (b.c (n:T)))).zI
 d n:=gA.map (jb K a).nak ((i0 b).d n)
 ε:=gA.map (jb K a).nak (i0 b).ε
 ε_surj:=λ⟨m⟩=>by obtain⟨x,e⟩:=(i0 b).ε_surj m;exact⟨⟨x⟩,lf e⟩
 AJ:=λ⟨x⟩=>by
  constructor
  . intro e;obtain⟨y,c⟩:=((i0 b).AJ x).mp (o gA.val e);exact⟨⟨y⟩,lf c⟩
  . rintro⟨⟨y⟩,c⟩;exact lf (((i0 b).AJ x).mpr ⟨y,o gA.val c⟩)
 exact_succ n:=λ⟨x⟩=>by
  constructor
  . intro e;obtain⟨y,c⟩:=((i0 b).exact_succ n x).mp (o gA.val e);exact⟨⟨y⟩,lf c⟩
  . rintro⟨⟨y⟩,c⟩;exact lf (((i0 b).exact_succ n x).mpr ⟨y,o gA.val c⟩)
end
def lF(K a:r)[es K][et a][er K a]:T2 K a:=⟨1,0,0,0⟩
def lE(K a:r)[es K][et a][er K a]:T2 K a:=⟨0,0,0,1⟩
section
variable {K t:r}
def i3{P:r}[es K][et t][er K t][L P][I t P](e:gT t P)(f:d4 K t P)(i:ev e.F):cS K t:=
 letI:=d5 K t P
 (AN (λa=>f (d0 t P a (D (aC i) e.AH))) (λb d=>by rw[show d0 t P (b+d) (D (aC i) e.AH)=d0 t P b (D (aC i) e.AH)+d0 t P d (D (aC i) e.AH) from U λp=>by simp[d0,fg],S]) (λc a=>
   (o f (U λp=>by
    show e.AH p i*(c•a)=e.AH p i*a*eG K t c
    rw[dM,dN,fe])).trans (f.map_smul c _)))
lemma iV{P:r}[es K][et t][er K t][L P][I t P](a:gT t P)(b:d4 K t P) :
  letI:=d5 K t P
  (⟨0,b⟩:gS K t P)=∑i:ev a.F,(⟨0,0,i3 a b i,0⟩:T2 K t)•(⟨a.AI (du i 1),0⟩:gS K t P):=by
 let _:=d5 K t P;refine lv (by rw[gS.sum_fst];show(0:P)=∑i,(0:t)•_;simp) (U λg=>?_);rw[gS.sum_snd];show b g=∑i,(0+b (d0 t P (g (a.AI (du i 1))) (D (aC i) a.AH)));simp only[e8,<-eV];congr 1;refine U λp=>?_;rw[aU];show g p=∑i,a.AH p i*g (a.AI (du i 1));conv_lhs=>rw[a.AB p,eV]
 exact dd rfl λi _=>by rw[eJ,fv]
def jX{P e:r}[es K][et t][er K t][L P][I t P][L e][I (T2 K t) e](k:gT t P)(f:P->e)(j:∀x y,f (x+y)=f x+f y)(g:∀(a:t) (x:P),f (a•x)=(⟨a,0,0,0⟩:T2 K t)•f x):gS K t P→ₗ[T2 K t]e:=by
 letI:=d5 K t P;let h:=i3 (K:=K) k;have n:∀p,(lF K t)•f p=f p:=λp=>by have:=g 1 p;rw[fo] at this;exact this.symm
 refine
  AN (λx=>f x.1+∑i:ev k.F,(⟨0,0,h x.2 i,0⟩:T2 K t)•f (k.AI (du i 1))) (λx y=>by
    rw[gS.add_fst,gS.add_snd,j,show(∑i,(⟨0,0,h (x.2+y.2) i,0⟩:T2 K t)•f (k.AI (du i 1)))=(∑i,(⟨0,0,h x.2 i,0⟩:T2 K t)•f (k.AI (du i 1)))+(∑i,(⟨0,0,h y.2 i,0⟩:T2 K t)•f (k.AI (du i 1))) by
      rw[<-dg];exact dd rfl λi _=>by rw[<-fh];congr 1;exact T2.V (by simp) (λ_=>by simp) (λ_=>by simp[h,i3]) (by simp)];abel) (λd x=>by
    simp only[dI];rw[fj,dk];have v:d•f x.1=f (d.a•x.1)+(⟨0,0,d.ψ,0⟩:T2 K t)•f x.1:=by
     conv_lhs=>rw[<-n x.1,<-fp]
     rw[show d*lF K t=⟨d.a,0,0,0⟩+⟨0,0,d.ψ,0⟩ from T2.V (by simp[lF]) (λ_=>by simp[lF]) (λ_=>by simp[lF]) (by simp[lF]),fh,<-g d.a x.1]
    have q:(⟨0,0,d.ψ,0⟩:T2 K t)•f x.1=∑i,(⟨0,0,uY d.ψ (k.AH x.1 i),0⟩:T2 K t)•f (k.AI (du i 1)):=by
     let u:P →+ e:=⟨⟨f,by have:=j 0 0;rw[e7] at this;exact add_eq_left.mp this.symm⟩,j⟩;conv_lhs=>rw[k.AB x.1,show f (∑i,_)=∑i,f _ from eV u _ _]
     rw[dk];exact dd rfl λi _=>by rw[g,<-fp];congr 1;exact T2.V (by simp) (λ_=>by simp) (λ_=>by simp) (by simp)
    have m:∑i,d•((⟨0,0,h x.2 i,0⟩:T2 K t)•f (k.AI (du i 1)))=∑i,(⟨0,0,vh d.b (h x.2 i),0⟩:T2 K t)•f (k.AI (du i 1)):=dd rfl λi _=>by rw[<-fp];congr 1;exact T2.V (by simp) (λ_=>by simp) (λ_=>by simp) (by simp)
    rw[m,v,q,fD,<-dg];congr 1;refine dd rfl λi _=>by
     rw[<-fh];congr 1;refine T2.V (by simp) (λ_=>by simp) (λc=>?_) (by simp);show x.2 (d0 t P d.b (d0 t P c (D (aC i) k.AH)))+d.ψ (k.AH x.1 i*c)=d.ψ (k.AH x.1 i*c)+x.2 (d0 t P (c*d.b) (D (aC i) k.AH))
     rw[show d0 t P (c*d.b) (D (aC i) k.AH)=d0 t P d.b (d0 t P c (D (aC i) k.AH)) from U λp=>by simp[d0,fe]];ring)
lemma ie{P b:r}[es K][et t][er K t][L P][I t P][L b][I (T2 K t) b](e:gT t P)(f:P->b)(d:∀x y,f (x+y)=f x+f y)(c:∀(a:t) (x:P),f (a•x)=(⟨a,0,0,0⟩:T2 K t)•f x)(p:P):jX e f d c ⟨p,0⟩=f p:=by show f p+∑i:ev e.F,(⟨0,0,i3 (K:=K) e 0 i,0⟩:T2 K t)•f (e.AI (du i 1))=f p;simp[show ∀i,(⟨0,0,i3 (K:=K) e 0 i,0⟩:T2 K t)=0 from λ_=>T2.V rfl (λ_=>rfl) (λ_=>rfl) rfl]
lemma gS.zW{P b:r}[es K][et t][er K t][L P][I t P][L b][I (T2 K t) b](e:gT t P)(F a:gS K t P→ₗ[T2 K t]b)(h:∀p:P,F ⟨p,0⟩=a ⟨p,0⟩):F=a:=by
 refine U λ⟨p,d⟩=>?_;have c:(⟨p,d⟩:gS K t P)=⟨p,0⟩+⟨0,d⟩:=by apply lv <;> simp
 rw[c,S,S,h p,iV e d,eV,eV];congr 1;refine dd rfl λi _=>by rw[eJ,eJ,h]
def kc[es K][et t][er K t](a:gy K t):lG a →+ a.Z:=QuotientAddGroup.lift (ac (gS.map (a.d 0))).toAddSubgroup
 ((cg (ac (a.d 0))).toAddMonoidHom.comp ⟨⟨gS.fst,rfl⟩,λ_ _=>rfl⟩)
 (by
  intro x b;obtain⟨y,rfl⟩:=b;show b9 (a.d 0 y.1)=(0:a.Z);exact(b6 _).mpr ⟨y.1,rfl⟩)
lemma iN[es K][et t][er K t](b:gy K t)(c:T2 K t)(m:lG b):kc b (c•m)=c.a•kc b m:=by
 induction m using b8 with
 | _ x=>rfl
def j5[es K][et t][er K t](a:gy K t):a.Z →+ lG a:=QuotientAddGroup.lift (ac (a.d 0)).toAddSubgroup
 ((cg (ac (gS.map (a.d 0)))).toAddMonoidHom.comp ⟨⟨λp=>⟨p,0⟩,rfl⟩,λ_ _=>by apply lv <;> simp⟩)
 (by
  intro x b;obtain⟨y,rfl⟩:=b;show(b9 (⟨a.d 0 y,0⟩:gS K t (a.Q 0)):lG a)=0;rw[b6];exact⟨⟨y,0⟩,lv rfl (rg λ_=>rfl)⟩)
lemma iL[es K][et t][er K t](b:gy K t)(a:t)(z:b.Z):j5 b (a•z)=(⟨a,0,0,0⟩:T2 K t)•j5 b z:=by
 induction z using b8 with
 | _ p=>change(b9 (⟨a•p,0⟩:gS K t (b.Q 0)):lG b)=b9 ((⟨a,0,0,0⟩:T2 K t)•(⟨p,0⟩:gS K t (b.Q 0)));congr 1;refine lv rfl (rg λ_=>by show(0:K)=(0:K)+(0:K);simp)
lemma iS[es K][et t][er K t](a:gy K t)(m:lG a):lF K t•m=j5 a (kc a m):=by
 induction m using b8 with
 | _ x=>change(b9 (lF K t•x):lG a)=b9 (⟨x.1,0⟩:gS K t (a.Q 0));congr 1;refine lv (fo t x.1) (rg λf=>?_);show x.2 (d0 t (a.Q 0) 0 f)+(0:K)=0;have b:d0 t (a.Q 0) 0 f=0:=(by ext p;simp[d0]);rw[b,eL,e7]
lemma gy.lift_to_chainMap[es K][et t][er K t](a:gy K t)(k:T)(f:O t (a.Q k) a.Z)(h:D f (D (a.d k) (a.A (by ring:k+1=k+1)).1)=0):∃c:gC a k,∀x:a.Q k,cg (ac (a.d 0)) (c.f 0 (a.A (by ring:k=0+k) x))=f x:=by obtain⟨g,b,e⟩:=oh a a.toAcyclic k f (U λx=>ap h x);exact⟨⟨g,b⟩,λx=>ap e x⟩
lemma iv[es K][et t][er K t](e:gy K t)(P:∀(k:NN) (R:gC e ((k+1:NN):T)),R.Y) :
  letI:HasExt.{0} (ModuleCat.{0} (T2 K t)):=fZ.{0} (ModuleCat.{0} (T2 K t))
  ∀j:NN,Subsingleton (Ext.{0} (cX (T2 K t) (lG e)) (cX (T2 K t) (lG e)) (j+1)):=by
 let _:HasExt.{0} (ModuleCat.{0} (T2 K t)):=fZ.{0} (ModuleCat.{0} (T2 K t));intro j;refine(qQ (i0 e) j).symm.subsingleton_congr.mpr ?_;refine⟨λa b=>?_⟩
 induction a using QuotientAddGroup.induction_on with
 | H n=>
  induction b using QuotientAddGroup.induction_on with
  | H q=>
   have z:∀B:(i0 e).zX (Y:=lG e) (j+1),B ∈ (i0 e).zY (Y:=lG e) j:=by
    intro B;let m:T:=(j+1:NN);let f:O t (e.Q m) e.Z:=
     AN (λp=>kc e (B.1 ⟨p,0⟩)) (λu y=>by have F:(⟨u+y,0⟩:gS K t (e.Q m))=⟨u,0⟩+⟨y,0⟩:=(by apply lv <;> simp);rw[F,S,S]) (λg p=>by
       have a0:(⟨g•p,0⟩:gS K t (e.Q m))=(⟨g,0,0,0⟩:T2 K t)•⟨p,0⟩:=lv rfl (rg λ_=>by show(0:K)=(0:K)+(0:K);simp)
       rw[a0,eJ,iN];rfl)
    have hf:D f (D (e.d m) (e.A (by ring:m+1=m+1)).1)=0:=by
     ext x;have v:=ap (B.2)
      ⟨e.A (by dsimp only[m];push_cast;ring:m+1=((j+2:NN):T)) x,0⟩
     change B.1 (gS.map (e.d m) (gS.A e _ ⟨e.A _ x,0⟩))=0 at v;rw[iC,e.M,iX] at v;show kc e (B.1 ⟨e.d m x,0⟩)=0;have A:(⟨e.d m x,0⟩:gS K t (e.Q m))=gS.map (e.d m) ⟨x,0⟩:=lv rfl (rg λ_=>rfl);rw[A,v,eL]
    obtain⟨R,X⟩:=e.lift_to_chainMap m f hf;obtain⟨h,hh⟩:=P j R;let i:O t (e.Q (j:T)) e.Z:=(D (cg (ac (e.d 0))) (D (e.A (by omega:(-1:T)+1=0)).1 (h (-1)))).comp
      (e.A (by dsimp only[m];push_cast;ring:(j:T)=(-1:T)+m)).1
    let c:gS K t (e.Q (j:T))→ₗ[T2 K t]lG e:=jX (e.c (j:T)) (λp=>j5 e (i p))
      (λu y=>by rw[S,S])
      (λa p=>by rw[eJ,iL])
    refine⟨c,?_⟩;refine gS.zW (e.c m) _ _ (λp=>?_);show c (gS.map (e.d (j:T)) (gS.A e (by dsimp only[m];push_cast;ring:m=(j:T)+1) ⟨p,0⟩))=B.1 ⟨p,0⟩;rw[iC];have A:gS.map (K:=K) (e.d (j:T)) ⟨e.A (by dsimp only[m];push_cast;ring:m=(j:T)+1) p,0⟩ =
      ⟨e.d (j:T) (e.A (by dsimp only[m];push_cast;ring:m=(j:T)+1) p),0⟩:=by
     refine lv rfl (rg (K:=K) λ_=>rfl)
    rw[A,ie];have a3:i (e.d (j:T) (e.A (by dsimp only[m];push_cast;ring:m=(j:T)+1) p))=f p:=by
     rw[<-X p];have h0:=ap ((hh 0)) (e.A (by ring:m=0+m) p);dsimp only[aj,ab,bc] at h0;rw[h0,S];have a1:cg (ac (e.d 0)) (e.d 0 (h 0 (e.A (by ring:m=0+m) p)))=0:=
      (b6 _).mpr ⟨_,rfl⟩
     rw[a1,e8 (M:=e.Z)];dsimp only[i,ab,bc];congr 3
     rw[e.X (by dsimp only[m];push_cast;ring:(j:T)=(-1:T)+m),
      e.M,e.M]
     rfl
    rw[a3];show j5 e (kc e (B.1 ⟨p,0⟩))=B.1 ⟨p,0⟩;rw[<-iS,<-eJ];congr 1;refine lv (fo t p) (rg λ_=>by show(0:K)+(0:K)=0;simp)
   have h1:(QuotientAddGroup.mk n:(i0 e).cohom j)=0:=(QuotientAddGroup.eq_zero_iff n).mpr (z n);have h2:(QuotientAddGroup.mk q:(i0 e).cohom j)=0:=(QuotientAddGroup.eq_zero_iff q).mpr (z q);rw[h1,h2]
def gC.smul[es K][et t][er K t]{a:gy K t}{k:T}(c:K)(e:gC a k):gC a k where
 f n:=
  AN (λx=>c•e.f n x) (λx y=>by rw[S,fj]) (λb x=>by
    rw[eJ,dI]
    rw[<-eH t c (e.f n x),<-eH t c (b•e.f n x),fq,fq,dN])
 comm n:=by ext x;show a.d n (c•e.f (n+1) x)=c•e.f n (a.d (n+k) (a.A _ x));rw[<-eH t c,eJ,eH];congr 1;exact ap ((e.comm n)) x
lemma ib[es K][et t][er K t](g:gy K t)(h0:∀X:gC g 0,∃c:K,(X.sub (gC.smul c (gC.id g))).Y)(b3:¬cM (T2 K t) (lG g))(e:lG g→ₗ[T2 K t]lG g)(he:D e e=e):cM (T2 K t) (ac e)\/cM (T2 K t) (ad e):=by
 let ψ:gS K t (g.Q 0)→ₗ[T2 K t]lG g:=D e (cg (ac (gS.map (g.d 0))));let f:O t (g.Q 0) g.Z:=
  AN (λp=>kc g (ψ ⟨p,0⟩)) (λv z=>by have Y:(⟨v+z,0⟩:gS K t (g.Q 0))=⟨v,0⟩+⟨z,0⟩:=(by apply lv <;> simp);rw[Y,S,S]) (λi p=>by
    have e0:(⟨i•p,0⟩:gS K t (g.Q 0))=(⟨i,0,0,0⟩:T2 K t)•⟨p,0⟩:=lv rfl (rg λ_=>by show(0:K)=(0:K)+(0:K);simp)
    rw[e0,eJ,iN];rfl)
 have hf:D f (D (g.d 0) (g.A (by ring:(0:T)+1=0+1)).1)=0:=by ext x;show kc g (e (b9 ⟨g.d 0 x,0⟩))=0;have A:(b9 ⟨g.d 0 x,0⟩:lG g)=0:=(b6 _).mpr ⟨⟨x,0⟩,lv rfl (rg λ_=>rfl)⟩;rw[A,eL,eL]
 obtain⟨X,d1⟩:=g.lift_to_chainMap 0 f hf;obtain⟨c,h,hh⟩:=h0 X;let n:K->(lG g→ₗ[T2 K t]lG g):=λi=>
  AN (λm=>eG K (T2 K t) i•m) (λ_ _=>fj _ _ _) (λa m=>by
    simp only[dI]
    rw[fq,fq,dN])
 let u:lG g→ₗ[T2 K t]lG g:=e-n c;let k:lG g→ₗ[T2 K t]gS K t (g.Q (-1)):=ch (ac (gS.map (g.d 0)))
   (D (gS.map (g.d (-1))) (gS.A g (by omega:(0:T)=(-1:T)+1)).1)
   (by
    rintro _ ⟨y,rfl⟩;rw[aM];dsimp only[ab,bc];rw[i7 g (by omega:(0:T)=(-1:T)+1)];exact(gS.exact g (-1) _).mpr ⟨_,rfl⟩)
 let j:O t (g.Q (-1)) g.Z:=(cg (ac (g.d 0))).comp
   ((g.A (by omega:(-1:T)+1=0)).1.comp
    (D (h (-1)) (g.A (by ring:(-1:T)=(-1:T)+0)).1))
 let b:gS K t (g.Q (-1))→ₗ[T2 K t]lG g:=jX (g.c (-1)) (λp=>j5 g (j p))
   (λv z=>by rw[S,S])
   (λa p=>by rw[eJ,iL])
 have q:D b k=u:=by
  have F:D (D b k) (cg (ac (gS.map (g.d 0))))=D u (cg (ac (gS.map (g.d 0)))):=by
   refine gS.zW (g.c 0) _ _ (λp=>?_);show b (gS.map (g.d (-1)) (gS.A g _ ⟨p,0⟩))=e (b9 ⟨p,0⟩)-(eG K (T2 K t) c)•b9 ⟨p,0⟩;rw[iC];have a0:gS.map (K:=K) (g.d (-1)) ⟨g.A (by omega:(0:T)=(-1:T)+1) p,0⟩ =
     ⟨g.d (-1) (g.A (by omega:(0:T)=(-1:T)+1) p),0⟩:=
    lv rfl (rg (K:=K) λ_=>rfl)
   rw[a0,ie];have d3:j (g.d (-1) (g.A (by omega:(0:T)=(-1:T)+1) p)) =
     f p-eG K t c•b9 p:=by
    have A:=o (cg (ac (g.d 0))) (ap (hh 0) (g.A (by ring:(0:T)=0+0) p));change cg _ (X.f 0 p-c•p)=cg _ (g.d 0 (h 0 p)+g.A (by omega) (h (-1) (g.d (0-1+0) (g.A (by omega) p)))) at A;rw[eO,S,show cg (ac (g.d 0)) (g.d 0 (h 0 p))=0 from (b6 _).mpr ⟨_,rfl⟩,e8 (M:=g.Z),show cg (ac (g.d 0)) (X.f 0 p)=f p from d1 p,<-eH t c p,eJ] at A;exact A.symm
   rw[d3,eO];have P:j5 g (f p)=e (b9 ⟨p,0⟩):=(by show j5 g (kc g (e (b9 ⟨p,0⟩)))=_;rw[<-iS,<-eJ];congr 1;exact o b9 (lv (fo t p) (rg λ_=>by show(0:K)+(0:K)=(0:K);simp)));have R:j5 g (eG K t c•b9 p)=(eG K (T2 K t) c)•b9 ⟨p,0⟩:=(by rw[iL];exact o b9 (lv rfl (rg λ_=>by show(0:K)+0=0+0;rfl)));rw[P,R]
  exact U λm=>let⟨x,hx⟩:=ck _ m;hx ▸ ap F x
 have a1:c=0\/c=1:=by
  by_contra hne;push Not at hne;have a3:c-c*c≠0:=λb1=>
   (mul_eq_zero.mp (by rw[gh,fd];exact b1)).elim hne.1 (λh1=>hne.2 (fA.mp h1).symm)
  have B:n (c-c*c)=D (D (e+n (c-1)) b) k:=by rw[ao,q];refine U λm=>?_;show eG K (T2 K t) (c-c*c)•m=e (e m-eG K (T2 K t) c•m)+eG K (T2 K t) (c-1)•(e m-eG K (T2 K t) c•m);simp only[eO,eT,eU,eJ,show e (e m)=e m from ap he m,fr,fs,fp,fo];abel
  exact b3 (i5 (gS.c (g.c (-1))) k (D (n (c-c*c)⁻¹) (D (e+n (c-1)) b)) λm=>by
    show eG K (T2 K t) (c-c*c)⁻¹•(D (D (e+n (c-1)) b) k) m=m;rw[<-B];show eG K (T2 K t) _•(eG K (T2 K t) _•m)=m
    rw[<-fp,<-eT,fQ a3,eU,fo]).zI
 rcases a1 with rfl | rfl
 .
  left;have b0:e=D b k:=by rw[q];exact U λm=>by show e m=e m-eG K (T2 K t) 0•m;simp
  exact(i5 (gS.c (g.c (-1))) (D k (ac e).subtype) ((D e b).codRestrict (ac e) λx=>⟨b x,rfl⟩) λ⟨_,⟨m,rfl⟩⟩=>c2<|by
    show e (b (k (e m)))=e m;rw[show b (k (e m))=e (e m) from ap b0.symm (e m),show e (e m)=e m from ap he m,show e (e m)=e m from ap he m]).zI
 .
  right;have d2:ae-e=D (-b) k:=by rw[aW,q];exact U λm=>by show m-e m=-(e m-eG K (T2 K t) 1•m);simp[neg_sub]
  exact(i5 (gS.c (g.c (-1))) (D k (ad e).subtype) ((D (ae-e) (-b)).codRestrict (ad e) λx=>aM.mpr (by show e ((-b x)-e (-b x))=0;rw[eO,show e (e (-b x))=e (-b x) from ap he _,e9]))
   λ⟨m,hm⟩=>c2<|by
    show(-b) (k m)-e ((-b) (k m))=m;rw[show(-b) (k m)=m-e m from ap d2.symm m,aM.mp hm,fa,aM.mp hm,fa]).zI
end
def tl{a P b:r}[et a][L P][I a P][L b][I a b](f:O a P a)(q:b):O a P b:=AN (λp=>f p•q) (λe d=>by rw[S,fh]) (λc p=>by rw[eJ,fv,fp];rfl)
section
variable {K e:r}[es K][et e][er K e]
lemma iz(a:gy K e)(m:gC a (-2))(u:¬m.Y)(h:a.Q 0→ₗ[e]a.Q 2)(A:D h (a.d 0)=0)(B:D (D (a.d 1) (a.A (by omega:(2:T)=1+1)).1) h=D (m.f 1) (D (a.A (by omega:(-1:T)=1+(-2))).1 (D (a.d (-1)) (a.A (by omega:(0:T)=(-1:T)+1)).1))):False:=by
 let q:a.Q ((-1:T)+1)→ₗ[e]a.Q 2:=D h (a.A (by omega:(-1:T)+1=0)).1;have t:D q (a.d ((-1:T)+1))=0:=U λx=>by show h (a.A _ (a.d ((-1:T)+1) x))=0;rw[a.X (by omega:(-1:T)+1=0)];exact ap A _
 obtain⟨c,k⟩:=a.zV (a.c 2) (-1) q t;let p:a.Q (1+(-2))→ₗ[e]a.Q (1+1):=(a.A (by omega:(2:T)=1+1)).1.comp
   (D c (a.A (by omega:(1:T)+(-2)=-1)).1)
 let b:a.Q ((-2:T)+1)→ₗ[e]a.Q 1:=D (m.f 1-D (a.d 1) p) (a.A (by omega:(-2:T)+1=1+(-2))).1;have j:D b (a.d ((-2:T)+1))=0:=U λx=>by dsimp only[b,p,ab,ak,bc,al];rw[a.M,a.X (by omega:(-2:T)+1=-1)];have F:c (a.d (-1) (a.A (by omega) x))=h (a.A (by omega) x):=(by simpa[q,a.M] using ap k (a.A (by omega) x));have z:=ap B (a.A (by omega) x);dsimp only[ab,bc] at z;rw[F,z,a.M];simp only[a.h,e9]
 obtain⟨g,i⟩:=a.zV (a.c 1) (-2) b j;let y:a.Q ((1-1:T)+(-2))→ₗ[e]a.Q ((1-1:T)+1):=(a.A (by omega:(1:T)=(1-1)+1)).1.comp
   (D g (a.A (by omega:((1-1:T)+(-2))=-2)).1)
 have n:m.f 1=D (a.d 1) p+(D (a.A (by ring:((1:T)-1)+1=1)).1 y).comp
    (D (a.d ((1:T)-1+(-2))) (a.A (by ring:(1:T)+(-2)=((1:T)-1+(-2))+1)).1):=
  U λx=>by have v:=ap i (a.A (by omega) x);change g (a.d (-2) (a.A _ x))=m.f 1 (a.A _ (a.A _ x))-a.d 1 (p (a.A _ (a.A _ x))) at v;rw[a.M,iX] at v;dsimp only[aj,ab,bc,y];rw[a.M,a.h,a.X (by omega:((1:T)-1)+(-2)=-2),a.M,a.h,v];abel
 exact u (mv a a.toAcyclic (-2) 1 m.f m.comm p y n)
lemma g9(k:gy K e)(φ:gC k (-2))(s3:¬φ.Y) :
  letI:HasExt.{0} (ModuleCat.{0} (T2 K e)):=fZ.{0} (ModuleCat.{0} (T2 K e))
  Nontrivial (Ext.{0} (cX (T2 K e) (gA (jb K e).nak (lG k))) (cX (T2 K e) (lG k)) 1):=by
 let _:HasExt.{0} (ModuleCat.{0} (T2 K e)):=fZ.{0} (ModuleCat.{0} (T2 K e));let _:I K (k.Q 0→ₗ[e]k.Q 1):=ww K e (k.Q 0) (k.Q 1);let _:I K (k.Q 0→ₗ[e]k.Q 2):=ww K e (k.Q 0) (k.Q 2);refine(nV (Y:=lG k) (iu k)).symm.nontrivial_congr.mpr ?_;let g0:k.Q 0→ₗ[e]k.Q 1:=(φ.f 1).comp ((k.A (by omega)).1.comp ((k.d (-1)).comp (k.A (by omega)).1));have z:g0.comp (k.d 0)=0:=U λx=>by dsimp only[g0,ab,bc,al];rw[k.X (by omega:(0:T)=(-1:T)+1),show k.d (-1) (k.d (-1+1) _)=0 from ap (k.zP (-1)) _,eL,eL]
 have d3:D (k.d 0) g0=0:=U λx=>by
  dsimp only[g0,ab,bc,al];have b3:=ap (φ.comm 0) (k.A (by omega) (k.d (-1) (k.A (by omega) x)));dsimp only[ab,bc] at b3;rw[k.M] at b3
  rw[show k.d 0 (φ.f 1 _)=φ.f 0 (k.d (0+(-2)) (k.A (by omega) (k.d (-1) (k.A (by omega) x)))) from b3,
   k.X (by omega:(-1:T)=(0+(-2))+1),show k.d (0+(-2)) (k.d (0+(-2)+1) _)=0 from ap (k.zP (0+(-2))) _,eL]
 let K0:ew K (k.Q 0→ₗ[e]k.Q 1):=
  {
   carrier:={g | D g (k.d 0)=0}
   add_mem':=λ{a b} ha hb=>by show(D (a+b) (k.d 0))=0;rw[ax,ha,hb,e7]
   zero_mem':=ar _
   smul_mem':=λc a ha=>U λx=>by show c•a (k.d 0 x)=0;rw[show a (k.d 0 x)=0 from ap ha x,fk]}
 let B0:ew K K0:=
  {
   carrier:={g | ∃h:k.Q 0→ₗ[e]k.Q 2,D h (k.d 0)=0/\(D (D (k.d 1) (k.A (by omega:(2:T)=1+1)).1) h)=g.1}
   add_mem':=λ⟨i4,h0,h1⟩ ⟨h2,g4,f4⟩=>
    ⟨i4+h2,by rw[ax,h0,g4,e7],by rw[aw,h1,f4];rfl⟩
   zero_mem':=⟨0,by simp,by simp⟩
   smul_mem':=λc a ⟨h,hh,he⟩=>
    ⟨c•h,U λx=>by show c•h (k.d 0 x)=0;rw[show h (k.d 0 x)=0 from ap hh x,fk],
     U λx=>by
       show k.d 1 (k.A _ (c•h x))=c•a.1 x
       rw[<-eH e c,eJ,eJ,eH];exact o (c•·) (ap he x)⟩}
 have P:(⟨g0,z⟩:K0) ∉ B0:=λ⟨h,hh,he⟩=>iz k φ s3 h hh he;obtain⟨h6,u2⟩:=mZ (K:=K) (v:=(b9 ⟨g0,z⟩:K0 ⧸ B0))
  λr0=>P ((b6 B0).mp r0)
 let p6:O K K0 K:=D h6 (cg B0);have e0:∀b ∈ B0,p6 b=0:=λb hb=>by show h6 (b9 b)=0;rw[(b6 B0).mpr hb,eL]
 obtain⟨η,a0⟩:=lS K0 p6;have e5:η g0≠0:=by rwa [a0 ⟨g0,z⟩]
 let Φ:k.Q 1→ₗ[e]d4 K e (k.Q 0):=
  AN (λq1=>pY
    (AN (λf=>η (tl f q1)) (λf0 f1=>by rw[show tl (f0+f1) q1=tl f0 q1+tl f1 q1 from U λp=>by simp[tl,fh],S]) (λc f=>(o η (U λp=>by show(c•f p)•q1=c•(f p•q1);rw[dM,fp,eH])).trans (η.map_smul c _)))) (λd1 d2=>rg λf=>
    (o η (U λp=>by simp[tl,fj])).trans (S η _ _)) (λb q1=>rg λf=>
    o η (U λp=>by simp[tl,d0,fp]))
 let A:gS K e (k.Q 1)→ₗ[T2 K e]gA (jb K e).nak (lG k):=jX (k.c 1) (λq1=>⟨b9 ⟨0,Φ q1⟩⟩)
   (λd1 d2=>lf<|by
    show(b9 ⟨0,Φ (d1+d2)⟩:lG k)=b9 ⟨0,Φ d1⟩+b9 ⟨0,Φ d2⟩;rw[<-cd];congr 1;exact lv (by simp) (S Φ d1 d2))
   (λa q1=>lf<|by
    show(b9 ⟨0,Φ (a•q1)⟩:lG k)=b9 _;congr 1;refine lv (by show(0:k.Q 0)=(0:e)•(0:k.Q 0);simp) (rg λf=>?_);show(Φ (a•q1)) f=(Φ q1) (d0 e (k.Q 0) a f)+0;rw[e7,eJ];rfl)
 let Ψ:gA (jb K e).nak (gS K e (k.Q ((1:NN):T)))→ₗ[T2 K e]lG k:=AN (λx=>(A x.1).1) (λx y=>o gA.val (A.map_add x.1 y.1)) (λm x=>o gA.val (A.map_smul ((jb K e).nak m) x.1))
 have u:Ψ ∈ (iu k).zX (Y:=lG k) 1:=by
  have j1:D A ((i0 k).d 1)=0:=gS.zW (k.c ((2:NN):T)) _ _ λy=>by
    show A (gS.map (k.d 1) (gS.A k (by norm_num:((2:NN):T)=1+1) ⟨y,0⟩))=0
    rw[iC,show gS.map (K:=K) (k.d 1) ⟨k.A (by norm_num:((2:NN):T)=((1:NN):T)+1) y,0⟩ =
      ⟨k.d 1 (k.A _ y),0⟩ from lv rfl (rg λ_=>rfl),ie]
    apply lf;show(b9 ⟨0,Φ (k.d 1 (k.A _ y))⟩:lG k)=0;rw[b6];let y':=k.d 1 (k.A (by omega:(2:T)=1+1) y);let g1:O K (O e (k.Q 0) e) (O e (k.Q 1) e):=AN (λf=>D f (k.d 0)) (λ_ _=>ax _ _ _) (λ_ _=>U λ_=>rfl)
    obtain⟨q3,h5⟩:=nK g1 (pG (Φ y')) λf hf=>by
      have hh:D (tl f y) (k.d 0)=0:=U λp=>by show f (k.d 0 p)•y=0;rw[show f (k.d 0 p)=0 from ap hf p,fl]
      have e1:D (D (k.d 1) (k.A (by omega:(2:T)=1+1)).1) (tl f y)=tl f y':=
        U λp=>by show k.d 1 (k.A _ (f p•y))=f p•y';rw[eJ,eJ]
      have f2:tl f y' ∈ K0:=(by show(D (tl f y') (k.d 0))=0;rw[<-e1,ao,hh,aq]);exact(a0 ⟨tl f y',f2⟩).trans (e0 _ ⟨tl f y,hh,e1⟩)
    exact⟨⟨0,pY q3⟩,lv (eL (k.d 0)) (rg λf=>h5 f)⟩
  exact U λ⟨x⟩=>o gA.val (ap j1 x)
 have R:(⟨Ψ,u⟩:(iu k).zX 1) ∉ (iu k).zY 0:=by
  rintro⟨n,hS⟩;let N1:r:=d4 K e (k.Q 0);have M:∀{ι:r} (t:Finset ι) (g:ι->N1) (f:O e (k.Q 0) e),(∑j ∈ t,g j) f=∑j ∈ t,g j f:=λt g f=>eV (⟨⟨λα:N1=>α f,rfl⟩,λ_ _=>rfl⟩:N1 →+ K) g t;let q:=k.c 0;let B:=k.c 1;let b0 (j:ev q.F):=q.AI (du j 1);let F (i:ev B.F):=B.AI (du i 1);let fi (i:ev B.F):=((aC i).comp B.AH).comp g0;have X:∀j:ev q.F,∃α:N1,(b9 ⟨0,α⟩:lG k)=n ⟨⟨b0 j,0⟩⟩:=λj=>by obtain⟨x,hx⟩:=ck (ac (gS.map (k.d 0))) (n ⟨⟨b0 j,0⟩⟩);refine⟨x.2,?_⟩;have s2:lE K e•n ⟨⟨b0 j,0⟩⟩=n ⟨⟨b0 j,0⟩⟩:=(by rw[<-eJ];congr 1;exact lf (lv (fo e _) (rg λ_=>by show(0:K)+0=0;simp)));rw[<-s2,<-hx];show(b9 ⟨0,x.2⟩:lG k)=b9 (lE K e•x);congr 1;refine lv (fl e x.1).symm (rg λf=>?_);show x.2 f=x.2 (d0 e (k.Q 0) 1 f)+0;rw[show d0 e (k.Q 0) 1 f=f from U λp=>by simp[d0],e7]
  let a1 (j:ev q.F):N1:=cG (X j);have h4:∀j,(b9 ⟨0,a1 j⟩:lG k)=n ⟨⟨b0 j,0⟩⟩:=λj=>cH (X j);let s0:O e (k.Q 0) N1:=
   AN (λp=>∑j,q.AH p j•a1 j) (λu0 u1=>by simp_rw[S,dy,fh,dg]) (λm p=>by
      simp only[dI];rw[dk]
      exact dd rfl λj _=>by rw[eJ,dz,fv,fp])
  have e4:∀p:k.Q 0,(b9 ⟨0,s0 p⟩:lG k)=n ⟨⟨p,0⟩⟩:=λp=>by
   have q0:(⟨0,s0 p⟩:gS K e (k.Q 0))=∑j,(⟨0,0,0,q.AH p j⟩:T2 K e)•(⟨0,a1 j⟩:gS K e (k.Q 0)):=lv (by rw[gS.sum_fst];show(0:k.Q 0)=∑j,(0:e)•(0:k.Q 0);simp)
      (rg λf=>by rw[gS.sum_snd,show s0 p f=∑j,(q.AH p j•a1 j) f from M _ _ _];exact dd rfl λj _=>by show(q.AH p j•a1 j) f=(q.AH p j•a1 j) f+(0:K);rw[e7])
   have e2:(b9 ⟨0,s0 p⟩:lG k)=∑j,(⟨0,0,0,q.AH p j⟩:T2 K e)•b9 ⟨0,a1 j⟩:=(by rw[q0];show(cg _) _=_;rw[eV];exact dd rfl λj _=>eJ _ _ _);rw[e2];simp_rw[h4,<-eJ];rw[<-eV];congr 1;apply lf;show(⟨⟨gA.val,rfl⟩,λ_ _=>rfl⟩:gA (jb K e).nak (gS K e (k.Q 0)) →+ _) (∑j,_)=_;rw[eV];exact lv (by rw[gS.sum_fst];exact(q.AB p).symm)
    (rg λ_=>by rw[gS.sum_snd];exact de λ_ _=>by show(0:K)+0=0;simp)
  have g2:∀i:ev B.F,∃β:d4 K e (k.Q 1),∀f:O e (k.Q 0) e,Φ (F i) f-s0 (k.d 0 (F i)) f=β (D f (k.d 0)):=λi=>by
   have g3:=ap hS ⟨⟨F i,0⟩⟩;change n ⟨gS.map (k.d 0) ⟨F i,0⟩⟩=(A ⟨F i,0⟩).1 at g3;rw[show gS.map (K:=K) (k.d 0) ⟨F i,0⟩=⟨k.d 0 (F i),0⟩ from lv rfl (rg λ_=>rfl),<-e4 (k.d 0 (F i)),ie] at g3;obtain⟨⟨y,β⟩,h3⟩:=(b6 _).mp<|show(b9 ⟨0,Φ (F i)-s0 (k.d 0 (F i))⟩:lG k)=0 by
      rw[show(⟨0,Φ (F i)-s0 (k.d 0 (F i))⟩:gS K e (k.Q 0))=⟨0,Φ (F i)⟩-⟨0,s0 (k.d 0 (F i))⟩ from lv (e9 _).symm rfl,cf,g3,e9]
   exact⟨β,λf=>(ez (o dV (o gS.snd h3)) f).symm⟩
  have e6:η g0=∑i:ev B.F,Φ (F i) (fi i):=by
   have p5:g0=∑i,tl (fi i) (F i):=U λp=>by rw[aU];exact B.AB (g0 p)
   conv_lhs=>rw[p5,eV]
   rfl
  have a3:(∑i:ev B.F,Φ (F i) (fi i))=0:=by
   have f3:∀i,Φ (F i) (fi i)=∑j,a1 j (d0 e (k.Q 0) (q.AH (k.d 0 (F i)) j) (fi i)):=λi=>by obtain⟨β,s1⟩:=g2 i;have e3:=s1 (fi i);rw[show(D (fi i) (k.d 0))=0 by rw[ao,z,aq],eL] at e3;rw[fA.mp e3];exact M _ _ _
   simp_rw[f3];rw[dp];refine de λj _=>by
    rw[<-eV,show(∑i,d0 e (k.Q 0) (q.AH (k.d 0 (F i)) j) (fi i))=0 from U λp=>by
        rw[aU];show ∑i,B.AH (g0 p) i*q.AH (k.d 0 (F i)) j=0;have q2:(∑i,B.AH (g0 p) i*q.AH (k.d 0 (F i)) j)=q.AH (k.d 0 (g0 p)) j:=by
         conv_rhs=>rw[B.AB (g0 p),eV,eV,df]
         exact dd rfl λi _=>by rw[eJ,eJ,dz,fv]
        rw[q2,show k.d 0 (g0 p)=0 from ap d3 p,eL,dB],eL]
  exact e5 (e6.trans a3)
 exact⟨⟨QuotientAddGroup.mk ⟨Ψ,u⟩,0,λt0=>R ((QuotientAddGroup.eq_zero_iff _).mp t0)⟩⟩
end
lemma lH{A X a:r}[et A][L X][I A X][L a][I A a][cN A a] :
  letI:HasExt.{0} (ModuleCat.{0} A):=fZ.{0} (ModuleCat.{0} A)
  ∀e:Ext.{0} (cX A X) (cX A a) 1,e=0:=by
 let _:HasExt.{0} (ModuleCat.{0} A):=fZ.{0} (ModuleCat.{0} A);intro e;let g:O A (X →₀ A) X:=Finsupp.linearCombination A id;have k:c9 g:=λx=>⟨Finsupp.single x 1,by simp[g]⟩;have j:(oH g).ShortExact:=lT g k;have _:c1 (cX A (X →₀ A)):=c0 (cX A (X →₀ A));have n:(ea (oH g).g).comp e (e8 1)=0:=ed _;obtain⟨b,d⟩:=ef j (cX A a) e n (e7 1);obtain⟨h,m⟩:=cN.out (ad g).subtype c4 (ec b).hom;have c:(oH g).f ≫ cY h=ec b:=by apply cZ;ext ⟨v,hv⟩;exact m ⟨v,hv⟩
 have i:(ea (oH g).f).comp (ea (cY h)) (e8 0)=b:=by rw[eb,c,eh]
 rw[<-d,<-i,<-ei (a₁₂:=1) (a₂₃:=0) _ _ _ (e7 1) (e8 0) (by omega),
  j.extClass_comp,ej]
lemma lQ{K A P:r}[es K][et A][er K A][cK K A](F:gv K A)[L P][I A P](d:gT A P):cN A P:=by
 have _:cN A A:=F.zU;refine⟨λ{X Y} _ _ _ _ f m g=>?_⟩;have c:∀i:ev d.F,∃hi:O A Y A,∀x:X,hi (f x)=d.AH (g x) i:=λi=>
  cN.out f m (D (D (aC i) d.AH) g)
 let j:ev d.F->O A Y A:=λi=>cG (c i);let b:O A Y (ev d.F->A):=AN (λy i=>j i y) (λh e=>by ext i;exact(j i).map_add h e) (λa y=>by ext i;exact(j i).map_smul a y)
 refine⟨D d.AI b,λx=>?_⟩;have k:b (f x)=d.AH (g x):=by ext i;exact cH (c i) x
 show d.AI (b (f x))=g x;rw[k,d.i]
lemma lM{K A:r}[es K][et A][er K A][cK K A](F:gv K A):∀(d:NN) (M:r) [L M] [I A M] [I K M] [ep K A M] [cK A M] [cK K M],cP K M<=d ->
   (letI:HasExt.{0} (ModuleCat.{0} A):=fZ.{0} (ModuleCat.{0} A)
    ∀j:NN,Subsingleton (Ext.{0} (cX A M) (cX A M) (j+1))) ->
   (letI:HasExt.{0} (ModuleCat.{0} A):=fZ.{0} (ModuleCat.{0} A)
    Nontrivial (Ext.{0} (cX A (gA F.nak.symm M)) (cX A M) 1)) ->
   (∀e:O A M M,D e e=e->cM A (ac e)\/cM A (ad e)) ->
   ∃(v:r) (_:L v) (_:I A v) (_:cK A v),OMA.S_mo_269089.IsIndecomposable A v/\¬cM A v /\
     (letI:HasExt.{0} (ModuleCat.{0} A):=fZ.{0} (ModuleCat.{0} A)
      Nontrivial (Ext.{0} (cX A (d4 K A v)) (cX A v) 1)) /\
     (letI:HasExt.{0} (ModuleCat.{0} A):=fZ.{0} (ModuleCat.{0} A)
      ∀j:NN,Subsingleton (Ext.{0} (cX A v) (cX A v) (j+1))):=by
 let _:HasExt.{0} (ModuleCat.{0} A):=fZ.{0} (ModuleCat.{0} A)
 let cL {X Y i:r} [L X] [I A X] [L Y] [I A Y] [L i] [I A i]
   {n:NN} (f:O A X Y) (e:Ext.{0} (cX A Y) (cX A i) n):=
  (ea (cY f)).comp e (e8 n)
 let cR {X Y i:r} [L X] [I A X] [L Y] [I A Y] [L i] [I A i]
   {n:NN} (e:Ext.{0} (cX A X) (cX A Y) n) (g:O A Y i):=
  e.comp (ea (cY g)) (e7 n)
 have a0:∀{h X Y i:r} [L h] [I A h] [L X] [I A X]
   [L Y] [I A Y] [L i] [I A i] {n:NN}
   (f:O A h X) (g:O A X Y) (e:Ext.{0} (cX A Y) (cX A i) n),
   cL f (cL g e)=cL (D g f) e:=λ{h X Y i} _ _ _ _ _ _ _ _ {n} f g e=>by
  dsimp only[cL];rw[<-ei (a₁₂:=0) (a₂₃:=n) _ _ _ (e8 0) (e8 n) (e8 n),eb];rfl
 have d2:∀{h X Y i:r} [L h] [I A h] [L X] [I A X]
   [L Y] [I A Y] [L i] [I A i] {n:NN}
   (e:Ext.{0} (cX A h) (cX A X) n) (f:O A X Y) (g:O A Y i),
   cR (cR e f) g=cR e (D g f):=λ{h X Y i} _ _ _ _ _ _ _ _ {n} e f g=>by
  dsimp only[cR];rw[ei (a₁₂:=n) (a₂₃:=0) _ _ _ (e7 n) (e7 0) (e7 n),eb];rfl
 have e5:∀{h X Y i:r} [L h] [I A h] [L X] [I A X]
   [L Y] [I A Y] [L i] [I A i] {n:NN}
   (f:O A h X) (e:Ext.{0} (cX A X) (cX A Y) n) (g:O A Y i),
   cL f (cR e g)=cR (cL f e) g:=λ{h X Y i} _ _ _ _ _ _ _ _ {n} f e g=>
  (ei (a₁₂:=n) (a₂₃:=n) _ _ _ (e8 n) (e7 n) (e8 n)).symm
 have b3:∀{X Y:r} [L X] [I A X] [L Y] [I A Y] {n:NN}
   (e:Ext.{0} (cX A X) (cX A Y) n),cL ae e=e:=λe=>Ext.mk₀_id_comp e
 have i4:∀{X Y:r} [L X] [I A X] [L Y] [I A Y] {n:NN}
   (e:Ext.{0} (cX A X) (cX A Y) n),cR e ae=e:=λe=>Ext.comp_mk₀_id e
 intro d
 induction d using Nat.strong_induction_on with
 | _ d ih=>
  intro M _ _ _ _ _ _ u0 h6 d1 f2
  have p5:¬cM A M:=λq3=>
   have _:cN A M:=lQ F (hO (R:=A) (P:=M))
   let⟨b0,b1,f0⟩:=d1;f0 ((lH b0).trans (lH b1).symm)
  have s1:Nontrivial M:=by by_contra hsub;rw[not_nontrivial_iff_subsingleton] at hsub;exact p5 (i5 (la A) 0 0 λ_=>Subsingleton.elim _ _).zI
  by_cases g4:OMA.S_mo_269089.IsIndecomposable A M
  .
   let eN:=F.nakayamaEquivTwist (M:=M)
   obtain⟨b0,b1,f0⟩:=d1
   refine⟨M,fT,fT,fT,g4,p5,⟨cL eN.symm.1 b0,cL eN.symm.1 b1,λs3=>f0 ?_⟩,h6⟩
   have hL:=o (cL eN.1) s3
   rwa [a0,a0,show D eN.symm.1 eN.1=ae from U eN.symm_apply_apply,b3,b3] at hL
  .
   obtain⟨P,k,a1,h3,h4⟩:∃P k:ew A M,IsCompl P k/\P≠⊥/\k≠⊥:=by by_contra hall;push Not at hall;exact g4 ⟨s1,λP k a1=>by by_cases hP:P=⊥;exact Or.inl hP;exact Or.inr (hall P k a1 hP)⟩
   let pP:=cr P k a1
   let eP:O A M M:=D P.subtype pP
   have e2:D eP eP=eP:=U λm=>o c3 (cs a1 (pP m))
   have d3:ac eP=P:=cB λm=>
     ⟨λ⟨x,hx⟩=>hx ▸ (pP x).2,λhm=>⟨m,o c3 (cs a1 ⟨m,hm⟩)⟩⟩
   have e3:ad eP=k:=cB λm=>
     ⟨λhm=>by
       obtain⟨p,hp,q,hq,rfl⟩:=cv.mp (show m ∈ P ⊔ k by rw[a1.sup_eq_top];trivial);have p6:pP (p+q)=0:=c2 (aM.mp hm);rw[S,cs a1 ⟨p,hp⟩,cu a1 ⟨q,hq⟩,e7] at p6;rw[show p=0 from o c3 p6,e8];exact hq,
      λhm=>o c3 (cu a1 ⟨m,hm⟩)⟩
   obtain⟨B,Q',t,s2,h5,q1⟩:∃B Q':ew A M,IsCompl B Q'/\B≠⊥/\Q'≠⊥/\cM A Q':=(f2 eP e2).elim
       (λ_=>⟨k,P,a1.symm,h4,h3,cM.of_equiv (bl _ _ d3)⟩)
       (λ_=>⟨P,k,a1,h3,h4,cM.of_equiv (bl _ _ e3)⟩)
   let iP:=B.subtype;let u:=cr B Q' t
   let iQ:=Q'.subtype;let e0:=cr Q' B t.symm
   have j1:D u iP=ae:=U (cs t)
   have a3:D iP u+D iQ e0=ae:=U λm=>by obtain⟨p,hp,q,hq,rfl⟩:=cv.mp (show m ∈ B ⊔ Q' by rw[t.sup_eq_top];trivial);show(u (p+q):M)+(e0 (p+q):M)=p+q;rw[S,S,cs t ⟨p,hp⟩,cu t ⟨q,hq⟩,cu t.symm ⟨p,hp⟩,cs t.symm ⟨q,hq⟩];simp
   have _:cK A B:=cV u λx=>⟨x.1,cs t x⟩
   have _:cK A Q':=cV e0 λx=>⟨x.1,cs t.symm x⟩
   have _:cK K B:=cK.trans A B
   have _:cK K Q':=cK.trans A Q'
   have e6:cP K B < d:=by
     let PK:=B.restrictScalars K;let QK:=Q'.restrictScalars K
     have f3:IsCompl PK QK:=⟨by rw[disjoint_iff];ext m;exact show m ∈ B ⊓ Q'↔m=0 by rw[t.inf_eq_bot];rfl,
       by
         rw[codisjoint_iff];ext m;simp only[Submodule.mem_top,iff_true];obtain⟨p,hp,q,hq,rfl⟩:=cv.mp (show m ∈ B ⊔ Q' by rw[t.sup_eq_top];trivial);exact Submodule.add_mem_sup hp hq⟩
     have t0:=Submodule.finrank_add_eq_of_isCompl f3;have _:Nontrivial QK:=(by by_contra hsub;rw[not_nontrivial_iff_subsingleton] at hsub;apply h5;ext m;exact⟨λhm=>o c3 (Subsingleton.elim (⟨m,hm⟩:QK) 0),λhm=>by rw[(Submodule.mem_bot A).mp hm];exact Q'.zero_mem⟩);have r0:0 < cP K QK:=Module.finrank_pos;show cP K PK < d;omega
   have g3:∀j:NN,Subsingleton (Ext.{0} (cX A B) (cX A B) (j+1)):=λj=>
     ⟨λa b=>
       have hz:∀x:Ext.{0} (cX A B) (cX A B) (j+1),x=0:=λx=>by have hL:=o (λz=>cR (cL iP z) u) (Subsingleton.elim (cR (cL u x) iP) 0);rw[e5,a0,d2,j1,b3,i4] at hL;exact hL.trans (by dsimp only[cL,cR];rw[ek,ej])
       (hz a).trans (hz b).symm⟩
   have g0:Nontrivial (Ext.{0} (cX A (gA F.nak.symm B)) (cX A B) 1):=by
     have e4:gT A Q':=hO;have _:cN A Q':=lQ F e4;have _:cM A (gA F.nak.symm Q'):=(gA.c F.nak.symm e4).zI;have _:c1 (cX A (gA F.nak.symm Q')):=c0 _;obtain⟨b0,b1,f0⟩:=d1;let e:=b0-b1;let e1:=gA.map F.nak.symm iP;let f1:=gA.map F.nak.symm u;let g1:=gA.map F.nak.symm iQ;let f4:=gA.map F.nak.symm e0;have q0:D e1 f1+D g1 f4=ae:=U λ⟨m⟩=>lf (ap a3 m);refine⟨cR (cL e1 e) u,0,λq2=>fP.mpr f0 ?_⟩;have h1:e=cL (D e1 f1) e:=by
       have h0:ea (𝟙 (cX A (gA F.nak.symm M)))=ea (cY (e1.comp f1))+ea (cY (g1.comp f4)):=(by rw[<-Ext.mk₀_add];congr 1;apply cZ;exact q0.symm);conv_lhs=>rw[<-Ext.mk₀_id_comp e,h0,Ext.add_comp]
       show _+cL (D g1 f4) e=_;rw[<-a0,ed (cL g1 e),show cL f4 (0:Ext _ _ 1)=0 from ek _ _ _ _ _,e7]
     have h2:e=cR e (D iP u):=by
       have h0:ea (𝟙 (cX A M))=ea (cY (iP.comp u))+ea (cY (iQ.comp e0)):=(by rw[<-Ext.mk₀_add];congr 1;apply cZ;exact a3.symm);conv_lhs=>rw[<-Ext.comp_mk₀_id e,h0,Ext.comp_add]
       show _+cR e (D iQ e0)=_;rw[<-d2,lH (cR e e0),show cR (0:Ext _ _ 1) iQ=0 from ej _ _ _ _ _,e7]
     calc
       e=cR (cL (D e1 f1) e) (D iP u):=by conv_lhs=>rw[h2,h1]
       _=cR (cL f1 (cR (cL e1 e) u)) iP:=by rw[<-a0,<-d2,e5]
       _=0:=by rw[q2];dsimp only[cL,cR];rw[ek,ej]
   have g2:∀e:O A B B,D e e=e->cM A (ac e)\/cM A (ad e):=λe he=>by
     let eM:O A M M:=D (D iP e) u;have s0:D eM eM=eM:=U λm=>by show(e (u (e (u m):M)):M)=_;rw[cs t];exact o c3 (ap he (u m))
     rcases f2 eM s0 with hR | hK
     .
       left;exact cM.of_equiv
        (AO (λ⟨m,hm⟩=>⟨u m,let⟨x,hx⟩:=hm;⟨u x,hx ▸ (cs t (e (u x))).symm⟩⟩) (λ⟨y,hy⟩=>⟨iP y,let⟨x,hx⟩:=hy;⟨iP x,hx ▸ o c3 (o e (cs t x))⟩⟩) (λ⟨_,⟨x,rfl⟩⟩=>c2 (by show(u (e (u x):M):M)=(e (u x):M);rw[cs t])) (λ⟨y,_⟩=>c2 (cs t y)) (λ_ _=>c2 (S u _ _)) (λc _=>c2 (eJ u c _)) :
          AM A (ac eM) (ac e))
     .
       right;exact cM.of_split
        ((D iP (ad e).subtype).codRestrict (ad eM) λ⟨x,hx⟩=>by rw[aM];show(e (u (x:M)):M)=0;rw[cs t x,aM.mp hx];rfl)
        ((D u (ad eM).subtype).codRestrict (ad e) λ⟨m,hm⟩=>c2 (aM.mp hm))
        (U λ⟨x,_⟩=>c2 (cs t x))
   exact ih (cP K B) e6 B le_rfl g3 g0 g2
theorem ho{K d:r}[es K][et d][er K d][cK K d](e:gy K d)(y:∀(k:NN) (i:gC e ((k+1:NN):T)),i.Y)(R:∀i:gC e 0,∃c:K,(i.sub (gC.smul c (gC.id e))).Y)(t:∃i:gC e (-2),¬i.Y):¬(type_of% @OMA.S_mo_269089.main):=by
 intro p;let _:cN (T2 K d) (T2 K d):=(jb K d).zU;have q:=iv e y;obtain⟨i,M⟩:=t;have f:=g9 e i M;have F:¬cM (T2 K d) (lG e):=by intro B;have P:cN (T2 K d) (lG e):=lQ (jb K d) hO;obtain⟨z,x,n⟩:=f;exact n ((lH z).trans (lH x).symm)
 have m:=ib e R F;obtain⟨A,_,_,_,u,v,h,g⟩:=lM (jb K d) (cP K (lG e)) (lG e)
   le_rfl q f m
 have⟨j,hjpos,hnt⟩:=p K (T2 K d) A u v ⟨1,Nat.one_pos,h⟩;obtain⟨X,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hjpos);obtain⟨a,b,n⟩:=hnt;exact n ((g X).elim a b)
end CompleteResAndT2
section TriMatAndCone
def vZ(n:T):T:=if n % 2=0 then 1 else -1
lemma oU(n:T):vZ (n+1)=- vZ n:=by unfold vZ;split_ifs <;> omega
lemma o1(n:T):vZ (n-1)=- vZ n:=by unfold vZ;split_ifs <;> omega
lemma nR(n:T):vZ n*vZ n=1:=by unfold vZ;split_ifs <;> decide
abbrev sM(a F P:r)[et a][L F][I (Mo a) F][L P][I a P]:r:=O (Mo a) (O a P a) F
instance smulCommClassOpOfLeft{a F:r}[et a][L F][I a F][I (Mo a) F][eo a (Mo a) F]:eo (Mo a) a F:=SMulCommClass.symm a (Mo a) F
instance smulCommClassOpK{K a F:r}[es K][et a][er K a][L F][I (Mo a) F][I K F][ep K (Mo a) F]:eo (Mo a) K F where
 smul_comm b k m:=by rw[<-eH (Mo a) k (b•m),<-eH (Mo a) k m,fq,fq];congr 1;exact bZ (by simp[dN])
section
variable {e:r}
def uH{P a:r}[et e][L P][I e P][L a][I e a](g:O e P a):O (Mo e) (O e a e) (O e P e):=AN (λf=>D f g) (λ_ _=>ax _ _ _) (λ_ _=>U λ_=>rfl)
def iH{F P a:r}[et e][L F][I e F][I (Mo e) F][eo e (Mo e) F][L P][I e P][L a][I e a](g:O e P a):sM e F P→ₗ[e]sM e F a:=AN (λt=>D t (uH g)) (λ_ _=>U λ_=>rfl) (λ_ _=>U λ_=>rfl)
@[simp] lemma h7{F P a:r}[et e][L F][I e F][I (Mo e) F][eo e (Mo e) F][L P][I e P][L a][I e a](g:O e P a)(t:sM e F P)(f:O e a e):iH g t f=t (D f g):=rfl
lemma ip{F P:r}[et e][L F][I e F][I (Mo e) F][eo e (Mo e) F][L P][I e P]:iH (F:=F) (ae:O e P P)=ae:=U λ_=>U λ_=>rfl
lemma ic{F P a R:r}[et e][L F][I e F][I (Mo e) F][eo e (Mo e) F][L P][I e P][L a][I e a][L R][I e R](g:O e a R)(h:O e P a):iH (F:=F) (D g h)=D (iH (F:=F) g) (iH (F:=F) h):=U λ_=>U λ_=>rfl
lemma ik{F P a:r}[et e][L F][I e F][I (Mo e) F][eo e (Mo e) F][L P][I e P][L a][I e a](b c:O e P a):iH (F:=F) (b+c)=iH (F:=F) b+iH (F:=F) c:=by refine U λt=>U λf=>?_;show t (D f (b+c))=t (D f b)+t (D f c);rw[aw,S]
lemma h8{F P a:r}[et e][L F][I e F][I (Mo e) F][eo e (Mo e) F][L P][I e P][L a][I e a](z:T)(g:O e P a):iH (F:=F) (z•g)=z•iH (F:=F) g:=by
 refine U λt=>U λf=>?_;show t (D f (z•g))=z•t (D f g);have h:D f (z•g)=z•(D f g):=U λp=>by simp
 rw[h,eZ]
def iG{F P:r}[et e][L F][I (Mo e) F][L P][I e P](m:F)(p:P):sM e F P where
 toFun f:=w (f p)•m
 map_add' b c:=by show w (b p+c p)•m=_;rw[bQ,fh]
 map_smul' a f:=by show w (f p*a.unop)•m=a•(w (f p)•m);have d:w (f p*a.unop)=a*w (f p):=bZ (by simp);rw[d,fp]
lemma ia{F P a:r}[et e][L F][I e F][I (Mo e) F][eo e (Mo e) F][L P][I e P][L a][I e a](g:O e P a)(m:F)(p:P):iH g (iG m p)=iG m (g p):=U λ_=>rfl
lemma sM.AB{F P:r}[et e][L F][I (Mo e) F][L P][I e P](a:gT e P)(t:sM e F P):t=∑i:ev a.F,iG (t (D (aC i) a.AH)) (a.AI (du i 1)):=by
 refine U λf=>?_;rw[aU];have b:f=∑i:ev a.F,w (f (a.AI (du i 1)))•(D (aC i) a.AH):=by
  refine U λp=>?_;rw[aU];show f p=∑i:ev a.F,a.AH p i*f (a.AI (du i 1));conv_lhs=>rw[a.AB p,eV]
  refine dd rfl λi _=>by rw[eJ,fv]
 conv_lhs=>rw[b,eV]
 refine dd rfl λi _=>eJ t _ _
def iy{F:r}[et e][L F][I e F][I (Mo e) F][eo e (Mo e) F]:AM e (sM e F e) F where
 toFun t:=t ae
 invFun m:=iG m (1:e)
 left_inv t:=by
  refine U λf=>?_;have b:f=w (f 1)•(ae:O e e e):=(by refine U λa=>?_;show f a=a*f 1;have:=f.map_smul a (1:e);simpa using this);conv_rhs=>rw[b,eJ]
  rfl
 right_inv m:=by show w (1:e)•m=m;simp
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def sM.c{F P:r}[et e][L F][I e F][I (Mo e) F][eo e (Mo e) F][L P][I e P](c:gT e P)(zq:gT e F):gT e (sM e F P):=by
 let d:gT e (ev c.F->F):=
  {
   F:=c.F*zq.F
   AH:=AN (λv k=>zq.AH (v (fU.symm k).1) (fU.symm k).2) (λv b=>funext λk=>by simp[S]) (λa v=>funext λk=>by simp[eJ])
   AI:=
    AN (λb i=>zq.AI (λj=>b (fU (i,j)))) (λg h=>funext λi=>by show zq.AI _=zq.AI _+zq.AI _;rw[<-S];rfl) (λa b=>funext λi=>by
      show zq.AI _=a•zq.AI _
      rw[<-eJ];rfl)
   i:=λv=>funext λi=>by
    have n:(λj=>zq.AH (v (fU.symm (fU (i,j))).1) (fU.symm (fU (i,j))).2)=zq.AH (v i):=by ext j;simp only[fU.symm_apply_apply]
    exact(o zq.AI n).trans (zq.i (v i))}
 let p:O e (sM e F P) (ev c.F->F):=AN (λt i=>t (D (aC i) c.AH)) (λ_ _=>rfl) (λ_ _=>rfl)
 let m:O e (ev c.F->F) (sM e F P):=
  AN (λv=>∑i:ev c.F,iG (v i) (c.AI (du i 1))) (λv b=>by refine U λf=>?_;simp only[aj,aU,dy,<-dg];refine dd rfl λi _=>fj _ _ _) (λa v=>by
    refine U λf=>?_;simp only[am,aU,dz,dk]
    refine dd rfl λi _=>(ft a _ _).symm)
 refine i5 d p m (λt=>(sM.AB c t).symm)
end
lemma uW{R c:Type*}[en R](b:Finset c)(g:c->(Mo R)):bO (∑i ∈ b,g i)=∑i ∈ b,bO (g i):=by
 classical
 induction b using ds with
 | empty=>simp
 | @insert a b d e=>simp[dr d,e]
lemma wM{R c:Type*}[en R](b:Finset c)(g:c->R):w (∑i ∈ b,g i)=∑i ∈ b,w (g i):=by
 classical
 induction b using ds with
 | empty=>simp
 | @insert a b d e=>simp[dr d,e]
lemma sM.exact{K c F:r}[es K][et c][er K c][L F][I c F][I (Mo c) F][eo c (Mo c) F](ze:gT (Mo c) F)(b:gy K c)(n:T)(t:sM c F (b.Q (n+1))):iH (b.d n) t=0↔∃a:sM c F (b.Q (n+1+1)),iH (b.d (n+1)) a=t:=by
 constructor
 .
  intro P;let g:=b.c (n+1);let e:ev ze.F->b.Q (n+1):=λi=>
   ∑j:ev g.F,(ze.AH (t (D (aC j) g.AH)) i).unop•g.AI (du j 1)
  have m:∀i:ev ze.F,b.d n (e i)=0:=by
   intro i;have z:∀f:O c (b.Q n) c,f (b.d n (e i))=0:=by
    intro f;have R:f (b.d n (e i))=(ze.AH (t (D f (b.d n))) i).unop:=by
     have h:=sM.AB g t;have u:t (D f (b.d n))=∑j:ev g.F,w (f (b.d n (g.AI (du j 1))))•t (D (aC j) g.AH):=by
      conv_lhs=>rw[h]
      rw[aU];rfl
     conv_rhs=>rw[u,eV,df,uW]
     conv_lhs=>dsimp only[e];rw[eV,eV]
     refine dd rfl λj _=>?_;rw[eJ,eJ,fv,eJ,dz,fv,bV,bX]
    rw[R];have B:t (D f (b.d n))=0:=ap (P) f;rw[B,eL,dB,b4]
   let x:=b.c n;rw[<-x.i (b.d n (e i))];have B:x.AH (b.d n (e i))=0:=(by ext k;exact z (D (aC k) x.AH));rw[B,eL]
  have v:∀i:ev ze.F,∃q:b.Q (n+1+1),b.d (n+1) q=e i:=λi=>(b.exact n (e i)).mp (m i);let A:ev ze.F->b.Q (n+1+1):=λi=>cG (v i);have M:∀i,b.d (n+1) (A i)=e i:=λi=>cH (v i);let a:sM c F (b.Q (n+1+1)):=∑i:ev ze.F,iG (ze.AI (du i 1)) (A i);refine⟨a,?_⟩;refine U λf=>?_;show(∑i:ev ze.F,iG (ze.AI (du i 1)) (A i)) (D f (b.d (n+1)))=t f;rw[aU];have y:∀i:ev ze.F,iG (ze.AI (du i 1)) (A i) (D f (b.d (n+1)))=w (f (e i))•ze.AI (du i 1):=λi=>by show w (f (b.d (n+1) (A i)))•ze.AI (du i 1)=_;rw[M i]
  simp_rw[y];have p:∀i:ev ze.F,w (f (e i))=ze.AH (t f) i:=by
   intro i;have h:=sM.AB g t;have u:t f=∑j:ev g.F,w (f (g.AI (du j 1)))•t (D (aC j) g.AH):=by
    conv_lhs=>rw[h]
    rw[aU];rfl
   conv_rhs=>rw[u,eV,df]
   conv_lhs=>dsimp only[e];rw[eV,wM]
   refine dd rfl λj _=>?_;rw[eJ,fv,eJ,dz,fv,bR,bY]
  simp_rw[p];exact(ze.AB (t f)).symm
 . rintro⟨a,rfl⟩;rw[<-ab,<-ic,b.zP n];refine U λf=>?_;show a (D f 0)=0;rw[aq,eL]
structure gU(K e F:r)[es K][et e][er K e]
  [L F] [I e F] [I (Mo e) F] [eo e (Mo e) F] where
 a:e
 m:F
 b:e
section
variable {K e F:r}[es K][et e][er K e][L F][I e F][I (Mo e) F][eo e (Mo e) F]
lemma ln{x y:gU K e F}(c:x.a=y.a)(f:x.m=y.m)(d:x.b=y.b):x=y:=by cases x;cases y;congr
instance:L (gU K e F):=dX
 {toFun:=λx=>(x.a,x.m,x.b),invFun:=λt=>⟨t.1,t.2.1,t.2.2⟩,left_inv:=λ_=>rfl,right_inv:=λ_=>rfl}
@[simp] lemma gU.zero_a:(0:gU K e F).a=0:=rfl
@[simp] lemma j0:(0:gU K e F).m=0:=rfl
@[simp] lemma gU.zero_b:(0:gU K e F).b=0:=rfl
@[simp] lemma gU.add_a(x y:gU K e F):(x+y).a=x.a+y.a:=rfl
@[simp] lemma kY(x y:gU K e F):(x+y).m=x.m+y.m:=rfl
@[simp] lemma gU.add_b(x y:gU K e F):(x+y).b=x.b+y.b:=rfl
instance:et (gU K e F) where
 one:=⟨1,0,1⟩
 mul x y:=⟨x.a*y.a,w y.a•x.m+x.b•y.m,x.b*y.b⟩
 one_mul x:=by
  apply ln
  . exact fc x.a
  . show w x.a•(0:F)+(1:e)•x.m=x.m;simp
  . exact fc x.b
 mul_one x:=by
  apply ln
  . exact fd x.a
  . show w (1:e)•x.m+x.b•(0:F)=x.m;simp
  . exact fd x.b
 mul_assoc x y z:=by
  apply ln
  . exact fe x.a y.a z.a
  . show w z.a•(w y.a•x.m+x.b•y.m)+(x.b*y.b)•z.m=w (y.a*z.a)•x.m+x.b•(w z.a•y.m+y.b•z.m);rw[fj,fj,bR,fp,fp,ft (w z.a) x.b];abel
  . exact fe x.b y.b z.b
 left_distrib x y z:=by
  apply ln
  . exact fg x.a y.a z.a
  . show w (y.a+z.a)•x.m+x.b•(y.m+z.m)=(w y.a•x.m+x.b•y.m)+(w z.a•x.m+x.b•z.m);rw[bQ,fh,fj];abel
  . exact fg x.b y.b z.b
 right_distrib x y z:=by
  apply ln
  . exact ff x.a y.a z.a
  . show w z.a•(x.m+y.m)+(x.b+y.b)•z.m=(w z.a•x.m+x.b•z.m)+(w z.a•y.m+y.b•z.m);rw[fj,fh];abel
  . exact ff x.b y.b z.b
 zero_mul x:=by
  apply ln
  . exact fy x.a
  . show w x.a•(0:F)+(0:e)•x.m=0;simp
  . exact fy x.b
 mul_zero x:=by
  apply ln
  . exact fz x.a
  . show w (0:e)•x.m+x.b•(0:F)=0;simp
  . exact fz x.b
@[simp] lemma gU.one_a:(1:gU K e F).a=1:=rfl
@[simp] lemma kZ:(1:gU K e F).m=0:=rfl
@[simp] lemma gU.one_b:(1:gU K e F).b=1:=rfl
@[simp] lemma gU.mul_a(x y:gU K e F):(x*y).a=x.a*y.a:=rfl
@[simp] lemma kL(x y:gU K e F):(x*y).m=w y.a•x.m+x.b•y.m:=rfl
@[simp] lemma gU.mul_b(x y:gU K e F):(x*y).b=x.b*y.b:=rfl
instance[I K F][ep K e F][ep K (Mo e) F]:er K (gU K e F) where
 smul c x:=⟨c•x.a,c•x.m,c•x.b⟩
 algebraMap:=
  {
   toFun:=λc=>⟨eG K e c,0,eG K e c⟩
   map_one':=by apply ln <;> simp
   map_mul':=λf d=>by apply ln <;> simp
   map_zero':=by apply ln <;> simp
   map_add':=λf d=>by apply ln <;> simp}
 commutes' c x:=by
  apply ln
  . exact dN c x.a
  . show w x.a•(0:F)+eG K e c•x.m=w (eG K e c)•x.m+x.b•(0:F);rw[fk,fk,e8,e7,eH];have g:w (eG K e c)•x.m=c•x.m:=(by rw[<-eH (Mo e) c x.m];rfl);exact g.symm
  . exact dN c x.b
 smul_def' c x:=by
  apply ln
  . exact dM c x.a
  . show c•x.m=w x.a•(0:F)+eG K e c•x.m;rw[fk,e8,eH]
  . exact dM c x.b
end
instance{K c F:r}[es K][et c][er K c][cK K c][L F][I c F][I (Mo c) F][eo c (Mo c) F][I K F][ep K c F][ep K (Mo c) F][cK K F]:cK K (gU K c F):=by
 let e:AM K (gU K c F) (c × F × c):=AO (λx=>(x.a,x.m,x.b)) (λt=>⟨t.1,t.2.1,t.2.2⟩) (λ_=>rfl) (λ_=>rfl) (λ_ _=>rfl) (λ_ _=>rfl)
 exact cW e.symm
structure gH(K e F P:r)[es K][et e][er K e]
  [L F] [I e F] [I (Mo e) F] [eo e (Mo e) F]
  [L P] [I e P] where
 fst:P
 snd:sM e F P
section
variable {K e F P:r}[es K][et e][er K e][L F][I e F][I (Mo e) F][eo e (Mo e) F]
lemma lh[L P][I e P]{x y:gH K e F P}(a:x.1=y.1)(b:x.2=y.2):x=y:=by cases x;cases y;congr
lemma gH.V[L P][I e P]{x y:gH K e F P}(a:x.1=y.1)(b:∀f,x.2 f=y.2 f):x=y:=lh a (U b)
instance[L P][I e P]:L (gH K e F P):=dX
 {toFun:=λx=>(x.1,x.2),invFun:=λt=>⟨t.1,t.2⟩,left_inv:=λ_=>rfl,right_inv:=λ_=>rfl}
@[simp] lemma gH.zero_fst[L P][I e P]:(0:gH K e F P).1=0:=rfl
@[simp] lemma gH.zero_snd[L P][I e P]:(0:gH K e F P).2=0:=rfl
@[simp] lemma gH.add_fst[L P][I e P](x y:gH K e F P):(x+y).1=x.1+y.1:=rfl
@[simp] lemma gH.add_snd[L P][I e P](x y:gH K e F P):(x+y).2=x.2+y.2:=rfl
instance[L P][I e P]:I (gU K e F) (gH K e F P) where
 smul g x:=⟨g.a•x.1,g.b•x.2+iG g.m x.1⟩
 one_smul x:=gH.V (fo e _) λf=>by show(1:e)•x.2 f+w (f x.1)•(0:F)=_;simp
 mul_smul g d x:=gH.V (fp g.a d.a _) λf=>by show(g.b*d.b)•x.2 f+w (f x.1)•(w d.a•g.m+g.b•d.m)=g.b•(d.b•x.2 f+w (f x.1)•d.m)+w (f (d.a•x.1))•g.m;rw[fj,fj,fp,ft (w (f x.1)) g.b,f.map_smul,fv,bR,fp];abel
 smul_zero g:=gH.V (fk _) λf=>by show g.b•(0:F)+w (f 0)•g.m=0;simp
 smul_add g x y:=gH.V (fj g.a _ _) λf=>by show g.b•(x.2 f+y.2 f)+w (f (x.1+y.1))•g.m=(g.b•x.2 f+w (f x.1)•g.m)+(g.b•y.2 f+w (f y.1)•g.m);rw[fj,S,bQ,fh];abel
 add_smul g d x:=gH.V (fh g.a d.a _) λf=>by show(g.b+d.b)•x.2 f+w (f x.1)•(g.m+d.m)=(g.b•x.2 f+w (f x.1)•g.m)+(d.b•x.2 f+w (f x.1)•d.m);rw[fh,fj];abel
 zero_smul x:=gH.V (fl e _) λf=>by show(0:e)•x.2 f+w (f x.1)•(0:F)=0;simp
instance[I K F][ep K e F][ep K (Mo e) F][L P][I e P][I K P][ep K e P]:I K (gH K e F P):=Module.compHom (gH K e F P) (eG K (gU K e F))
instance[I K F][ep K e F][ep K (Mo e) F][L P][I e P][I K P][ep K e P]:ep K (gU K e F) (gH K e F P) where
 smul_assoc c g x:=by rw[dM c g];exact fp (eG K (gU K e F) c) g x
end
structure gN(K e F P:r)[es K][et e][er K e]
  [L F] [I e F] [I (Mo e) F] [eo e (Mo e) F]
  [L P] [I e P] where
 val:P
section
variable {K e F P:r}[es K][et e][er K e][L F][I e F][I (Mo e) F][eo e (Mo e) F]
lemma ld[L P][I e P]{x y:gN K e F P}(h:x.1=y.1):x=y:=by cases x;cases y;congr
instance[L P][I e P]:L (gN K e F P):=dX
 {toFun:=gN.val,invFun:=gN.mk,left_inv:=λ_=>rfl,right_inv:=λ_=>rfl}
instance[L P][I e P]:I (gU K e F) (gN K e F P) where
 smul d x:=⟨d.b•x.1⟩
 one_smul x:=by apply ld;exact fo e x.1
 mul_smul d a x:=by apply ld;exact fp d.b a.b x.1
 smul_zero d:=by apply ld;exact fk d.b
 smul_add d x y:=by apply ld;exact fj d.b x.1 y.1
 add_smul d a x:=by apply ld;exact fh d.b a.b x.1
 zero_smul x:=by apply ld;exact fl e x.1
instance[I K F][ep K e F][ep K (Mo e) F][L P][I e P][I K P][ep K e P]:I K (gN K e F P):=Module.compHom (gN K e F P) (eG K (gU K e F))
instance[I K F][ep K e F][ep K (Mo e) F][L P][I e P][I K P][ep K e P]:ep K (gU K e F) (gN K e F P) where
 smul_assoc c d x:=by rw[dM c d];exact fp (eG K (gU K e F) c) d x
@[simp] lemma jp[L P][I e P]:(0:gN K e F P).1=0:=rfl
@[simp] lemma jW[L P][I e P](x y:gN K e F P):(x+y).1=x.1+y.1:=rfl
end
section
variable {K e F P Q:r}[es K][et e][er K e][L F][I e F][I (Mo e) F][eo e (Mo e) F][L P][I e P][L Q][I e Q]
def gH.map(g:O e P Q):gH K e F P→ₗ[gU K e F]gH K e F Q:=AN (λx=>⟨g x.1,iH g x.2⟩) (λ_ _=>gH.V (S g _ _) λ_=>rfl) (λb _=>gH.V (eJ g b.a _) λ_=>rfl)
@[simp] lemma i9(g:O e P Q)(x:gH K e F P):gH.map (K:=K) (F:=F) g x=⟨g x.1,iH g x.2⟩:=rfl
def gN.map(g:O e P Q):gN K e F P→ₗ[gU K e F]gN K e F Q:=AN (λx=>⟨g x.1⟩) (λ_ _=>ld (S g _ _)) (λa _=>ld (eJ g a.b _))
end
section
variable {K e F P ι:r}[es K][et e][er K e][L F][I e F][I (Mo e) F][eo e (Mo e) F][L P][I e P]
lemma gH.sum_fst(a:Finset ι)(u:ι->gH K e F P):(∑i ∈ a,u i).1=∑i ∈ a,(u i).1:=eV (⟨⟨gH.fst,rfl⟩,λ_ _=>rfl⟩:gH K e F P →+ P) u a
lemma gH.sum_snd(a:Finset ι)(u:ι->gH K e F P):(∑i ∈ a,u i).2=∑i ∈ a,(u i).2:=eV (⟨⟨gH.snd,rfl⟩,λ_ _=>rfl⟩:gH K e F P →+ sM e F P) u a
end
section
variable {K e F P:r}[es K][et e][er K e][L F][I e F][I (Mo e) F][eo e (Mo e) F][L P][I e P]
def gH.c(n:gT e P):gT (gU K e F) (gH K e F P):=by
 let t:gH K e F e→ₗ[gU K e F]gU K e F:=AN (λx=>⟨x.1,x.2 ae,0⟩) (λ_ _=>by apply ln <;> simp) (λd x=>by apply ln;rfl;exact fB _ _;simp)
 let h:gU K e F→ₗ[gU K e F]gH K e F e:=
  AN (λd=>⟨d.a,iG d.m (1:e)⟩) (λ_ _=>gH.V rfl λ_=>fj _ _ _) (λd c=>gH.V rfl λf=>by
    show w (f 1)•(w c.a•d.m+d.b•c.m)=d.b•(w (f 1)•c.m)+w (f c.a)•d.m;have A:f c.a=c.a*f 1:=by simpa using f.map_smul c.a (1:e)
    rw[fj,A,bR,fp,ft d.b];abel)
 let u:gT (gU K e F) (ev n.F->gH K e F e):=
  {F:=n.F,AH:=AN (λv i=>t (v i)) (λ_ _=>funext λ_=>S t _ _) (λd _=>funext λ_=>eJ t d _),AI:=AN (λg i=>h (g i)) (λ_ _=>funext λ_=>S h _ _) (λd _=>funext λ_=>eJ h d _),i:=λv=>funext λi=>gH.V rfl λf=>ap (iy.left_inv (v i).2) f}
 let q:gH K e F (ev n.F->e)→ₗ[gU K e F](ev n.F->gH K e F e):=AN (λx i=>gH.map (aC i) x) (λ_ _=>funext λ_=>S (gH.map _) _ _) (λd _=>funext λ_=>eJ (gH.map _) d _)
 let k:(ev n.F->gH K e F e)→ₗ[gU K e F]gH K e F (ev n.F->e):=AN (λv=>∑i,gH.map (aT e (λ_=>e) i) (v i)) (λ_ _=>by simp[S,dg]) (λ_ _=>by simp[eJ,dk])
 refine i5 u (D q (gH.map n.AH)) (D (gH.map n.AI) k) λx=>?_;have z:k (q (gH.map n.AH x))=gH.map n.AH x:=by
  let y:=gH.map n.AH x;refine lh (by show(∑i:ev n.F,gH.map (aT e (λ_=>e) i) (gH.map (aC i) y)).1=y.1;rw[gH.sum_fst];ext j;simp[df,dv,gH.map])
   (U λf=>by show(∑i:ev n.F,gH.map (aT e (λ_=>e) i) (gH.map (aC i) y)).2 f=y.2 f;rw[gH.sum_snd,aU];show ∑i,y.2 (D (D f (aT e (λ_=>e) i)) (aC i))=y.2 f;rw[<-eV];congr 1;refine U λv=>by rw[aU];show ∑i,f (du i (v i))=f v;rw[<-eV];congr 1;ext j;simp[df,dv])
 show gH.map n.AI (k (q (gH.map n.AH x)))=x;rw[z];exact lh (n.i x.1) (U λf=>o x.2 (U λp=>o f (n.i p)))
def gN.c(c:gT e P):gT (gU K e F) (gN K e F P) where
 F:=c.F
 AH:=AN (λx i=>⟨0,0,c.AH x.1 i⟩) (λx y=>funext λi=>ln (by simp) (by simp) (ez (c.AH.map_add x.1 y.1) i)) (λa x=>funext λi=>ln (by simp) (by simp) (ez (c.AH.map_smul a.b x.1) i))
 AI:=AN (λv=>⟨c.AI λi=>(v i).b⟩) (λ_ _=>ld (S c.AI _ _)) (λa _=>ld (eJ c.AI a.b _))
 i:=λx=>ld (c.i x.1)
end
lemma gH.zW{K b F P c:r}[es K][et b][er K b][L F][I b F][I (Mo b) F][eo b (Mo b) F][L P][I b P][L c][I (gU K b F) c](d:gT b P)(f g:gH K b F P→ₗ[gU K b F]c)(h:∀p:P,f ⟨p,0⟩=g ⟨p,0⟩):f=g:=U λ⟨p,t⟩=>by
 let a:gH K b F P:=∑i,(⟨0,t (D (aC i) d.AH),0⟩:gU K b F)•(⟨d.AI (du i 1),0⟩:gH K b F P);have e:(⟨p,t⟩:gH K b F P)=⟨p,0⟩+a:=lh
  (by show p=p+a.1;dsimp only[a];rw[gH.sum_fst];simp[show ∀i:ev d.F,((⟨0,t (D (aC i) d.AH),0⟩:gU K b F)•(⟨d.AI (du i 1),0⟩:gH K b F P)).1=0 from λ_=>fl b _])
  (by
   show t=0+a.2;dsimp only[a];rw[e8,gH.sum_snd];conv_lhs=>rw[sM.AB d t]
   exact dd rfl λi _=>U λj=>by show w (j (d.AI (du i 1)))•t (D (aC i) d.AH)=(0:b)•(0:F)+w (j (d.AI (du i 1)))•t (D (aC i) d.AH);simp)
 rw[e,S,S,h p];dsimp only[a];rw[eV,eV];congr 1;exact dd rfl λi _=>by rw[eJ,eJ,h]
structure gZ{K e F:r}[es K][et e][er K e]
  [L F] [I e F] [I (Mo e) F] [eo e (Mo e) F]
  (a:gy K e) (k:T) where
 f:∀n:T,a.Q (n+k)→ₗ[e]sM e F (a.Q n)
 comm:∀n:T,D (iH (a.d n)) (f (n+1))=D (f n) (D (a.d (n+k)) (a.A (by ring:(n+1)+k=(n+k)+1)).1)
section
variable {K e F:r}[es K][et e][er K e][L F][I e F][I (Mo e) F][eo e (Mo e) F]
def gZ.Y{a:gy K e}{k:T}(b:gZ (F:=F) a k):Prop:=∃h:∀n:T,a.Q (n+k)→ₗ[e]sM e F (a.Q (n+1)),∀n:T,b.f n=D (iH (a.d n)) (h n)+(D (iH (a.A (by ring:(n-1)+1=n)).1) (h (n-1))).comp
 (D (a.d (n-1+k)) (a.A (by ring:n+k=(n-1+k)+1)).1)
def gZ.sub{a:gy K e}{k:T}(c b:gZ (F:=F) a k):gZ (F:=F) a k where
 f n:=c.f n-b.f n
 comm n:=by rw[ay,az,c.comm n,b.comm n]
def gZ.smul[I K F][ep K e F][ep K (Mo e) F]{a:gy K e}{k:T}(c:K)(h:gZ (F:=F) a k):gZ (F:=F) a k where
 f n:=
  AN (λx=>c•h.f n x) (λx y=>by rw[S,fj]) (λb x=>by
    rw[eJ,dI];refine U λg=>?_;show c•(b•(h.f n x) g)=b•(c•(h.f n x) g)
    rw[<-eH e c,<-eH e c,fq,fq,dN])
 comm n:=by refine U λx=>U λg=>?_;show c•(h.f (n+1) x) (D g (a.d n))=c•(h.f n (a.d (n+k) (a.A _ x))) g;congr 1;exact ap ((ap ((h.comm n)) x)) g
def yp{c:gy K e}(u:gZ (F:=F) c 0) {k:T} (a b:gC c k):gZ (F:=F) c k where
 f n:=D (iH (a.f n)) (D (u.f (n+k)) (c.A (e7 (n+k)).symm).1) -
  D (D (u.f n) (c.A (e7 n).symm).1) (b.f n)
 comm n:=by
  refine U λx=>U λg=>?_;simp only[ab,ak,bc,h7,eO];have B:D (D g (c.d n)) (a.f (n+1))=D (D (D g (a.f n)) (c.d (n+k))) (c.A (by ring:(n+1)+k=(n+k)+1)).1:=(by rw[ao,a.comm n,ao,ao]);have v:(u.f ((n+1)+k) (c.A (e7 ((n+1)+k)).symm x)) (D (D g (c.d n)) (a.f (n+1)))=(u.f (n+k) (c.A (e7 (n+k)).symm (c.d (n+k) (c.A (by ring:(n+1)+k=(n+k)+1) x))))
     (D g (a.f n)):=by
   rw[B];have m:=ap ((ap ((u.comm (n+k))) (c.A (by ring:(n+1)+k=((n+k)+1)+0) x))) (D g (a.f n));simp only[ab,bc,h7] at m;have j:u.f ((n+1)+k) (c.A (e7 ((n+1)+k)).symm x)=iH (c.A (by ring:((n+k)+1)=(n+1)+k)).1
      (u.f ((n+k)+1) (c.A (by ring:(n+1)+k=((n+k)+1)+0) x)):=by
    have y:∀{p q:T} (h:p=q) (z:c.Q (p+0)),u.f q (c.A (by rw[h]) z)=iH (c.A h).1 (u.f p z):=(by intro p q h z;subst h;exact(ap (ip) _).symm);have:=y (by ring:(n+k)+1=(n+1)+k) (c.A (by ring:(n+1)+k=((n+k)+1)+0) x);rw[c.M] at this;exact this
   rw[j,h7];have i:(D (D (D g (a.f n)) (c.d (n+k))) (c.A (by ring:(n+1)+k=(n+k)+1)).1).comp
     (c.A (by ring:(n+k)+1=(n+1)+k)).1=D (D g (a.f n)) (c.d (n+k)):=by
    ext z;dsimp only[ab,bc];rw[c.M,c.h]
   rw[i,m,c.X (e7 (n+k)).symm,c.M,c.M]
  have t:(u.f (n+1) (c.A (e7 (n+1)).symm (b.f (n+1) x))) (D g (c.d n))=(u.f n (c.A (e7 n).symm (b.f n (c.d (n+k) (c.A (by ring) x))))) g:=(by have m:=ap ((ap ((u.comm n)) (c.A (e7 (n+1)).symm (b.f (n+1) x)))) g;simp only[ab,bc,h7] at m;rw[m];congr 2;rw[c.M,<-c.X (e7 n).symm];congr 1;have A:=ap ((b.comm n)) x;dsimp only[ab,bc] at A;exact A);rw[v,t]
def xJ(c:gy K e)(u:gZ (F:=F) c 0) (n:T) :
  (gN K e F (c.Q ((n+1)-1)) × gH K e F (c.Q (n+1)))→ₗ[gU K e F]
  (gN K e F (c.Q (n-1)) × gH K e F (c.Q n)) where
 toFun p:=((⟨- c.d (n-1) (c.A (by ring:(n+1)-1=(n-1)+1) p.1.1)⟩:gN K e F (c.Q (n-1))),
   gH.map (c.d n) p.2+(⟨0,u.f n (c.A (by ring:(n+1)-1=n+0) p.1.1)⟩:gH K e F (c.Q n)))
 map_add':=λ⟨i,j⟩ ⟨k,h⟩=>
  c5 (ld (by show -c.d (n-1) (c.A _ (i.1+k.1))=_;rw[S,S,neg_add];rfl))
    (lh (by show c.d n (j.1+h.1)+0=_;rw[S];show _=(_+0)+(_+0);abel)
     (U λt=>by show(iH (F:=F) (c.d n) (j.2+h.2)+u.f n (c.A _ (i.1+k.1))) t=(iH (F:=F) (c.d n) j.2+u.f n (c.A _ i.1)) t+(iH (F:=F) (c.d n) h.2+u.f n (c.A _ k.1)) t;simp only[S,aj];abel))
 map_smul':=λg ⟨q,x⟩=>
  c5 (ld (by show -c.d (n-1) (c.A _ (g.b•q.1))=g.b•-c.d (n-1) (c.A _ q.1);rw[eJ,eJ,gm]))
    (lh (by show c.d n (g.a•x.1)+0=g.a•(c.d n x.1+0);simp[eJ])
     (U λt=>by show(iH (F:=F) (c.d n) (g.b•x.2+iG g.m x.1)+u.f n (c.A _ (g.b•q.1))) t=g.b•(iH (F:=F) (c.d n) x.2+u.f n (c.A _ q.1)) t+w (t (c.d n x.1+0))•g.m;simp only[S,eJ,aj,am,e7,fj];show g.b•_+w (t (c.d n x.1))•g.m+g.b•_=_;abel))
@[simp] lemma sj(a:gy K e)(u:gZ (F:=F) a 0) (n:T)
 (p:gN K e F (a.Q ((n+1)-1)) × gH K e F (a.Q (n+1))) :
 xJ a u n p=((⟨- a.d (n-1) (a.A (by ring:(n+1)-1=(n-1)+1) p.1.1)⟩:gN K e F (a.Q (n-1))),
  gH.map (a.d n) p.2+(⟨0,u.f n (a.A (by ring:(n+1)-1=n+0) p.1.1)⟩:gH K e F (a.Q n))):=rfl
lemma rL(ze:gT (Mo e) F)(a:gy K e)(u:gZ (F:=F) a 0) (n:T)
  (z:gN K e F (a.Q ((n+1)-1)) × gH K e F (a.Q (n+1))) :
  xJ a u n z=0↔∃b,xJ a u (n+1) b=z:=by
 rcases z with ⟨q,x⟩
 constructor
 .
  intro X
  have M:a.d (n-1) (a.A (by ring:(n+1)-1=(n-1)+1) q.1)=0:=
   gg.mp (o gN.val (o Prod.fst X))
  obtain⟨k,h⟩:=(a.exact (n-1) _).mp M
  let g:gN K e F (a.Q ((n+1+1)-1)):=⟨- a.A (by ring:(n-1)+1+1=(n+1+1)-1) k⟩
  have c:- a.d ((n+1)-1) (a.A (by ring:((n+1+1)-1)=((n+1)-1)+1) g.1)=q.1:=by apply(a.A (by ring:(n+1)-1=(n-1)+1)).injective;rw[eW,a.X (by ring:(n+1)-1=(n-1)+1)];dsimp only[g];rw[eW,eW,eW,fG,a.M,a.M,a.h];exact h
  have t:gH.map (a.d n) x+⟨0,u.f n (a.A (by ring:(n+1)-1=n+0) q.1)⟩=0:=
   o Prod.snd X
  have i:a.d n x.1=0:=by have:=o gH.fst t;change a.d n x.1+0=0 at this;simpa using this
  obtain⟨R,B⟩:=(a.exact n x.1).mp i
  have j:iH (a.d n) (x.2-u.f (n+1) (a.A (by ring:(n+1+1)-1=(n+1)+0) g.1))=0:=by
   rw[eO];have m:=ap ((u.comm n))
    (a.A (by ring:(n+1+1)-1=(n+1)+0) g.1)
   dsimp only[ab,bc] at m;rw[m];have v:u.f n (a.d (n+0) (a.A (by ring) (a.A (by ring:(n+1+1)-1=(n+1)+0) g.1))) =
     - u.f n (a.A (by ring:(n+1)-1=n+0) q.1):=by
    rw[<-eW];congr 1;rw[a.M];conv_rhs=>rw[<-c,eW,fG,a.X (by ring:(n+1)-1=n+0),a.M]
   rw[v,sub_neg_eq_add];exact o gH.snd t
  obtain⟨P,y⟩:=(sM.exact ze a n _).mp j
  refine⟨(g,⟨R,P⟩),c5 (ld c) (lh ?_ ?_)⟩
  . show a.d (n+1) R+0=x.1;rw[e7,B]
  .
   show iH (a.d (n+1)) P+u.f (n+1) (a.A _ g.1)=x.2
   rw[y,fJ]
 .
  rintro⟨⟨g,p⟩,A⟩
  rw[<-A]
  refine c5 (ld ?_) (lh ?_ ?_)
  .
   change-a.d (n-1) (a.A _ (- a.d ((n+1)-1) (a.A _ g.1)))=0
   rw[eW,eW,fG,a.X (by ring:(n+1)-1=(n-1)+1)]
   exact ap ((a.zP (n-1))) _
  .
   show a.d n (a.d (n+1) p.1+0)+0=0
   rw[e7,e7]
   exact ap ((a.zP n)) p.1
  .
   show iH (a.d n) (iH (a.d (n+1)) p.2+u.f (n+1) (a.A _ g.1))+u.f n (a.A _ (- a.d ((n+1)-1) (a.A _ g.1)))=0
   rw[S,<-ab,<-ic,a.zP n]
   have Y:iH (F:=F) (0:a.Q (n+1+1)→ₗ[e]a.Q n) p.2=0:=U λα=>by show p.2 (D α 0)=0;rw[aq,eL]
   rw[Y,e8,eW,eW]
   have m:=ap ((u.comm n))
    (a.A (by ring:(n+1+1)-1=(n+1)+0) g.1)
   dsimp only[ab,bc] at m
   rw[m,a.X (by ring:(n+1)-1=n+0),a.M,a.M,add_neg_cancel]
lemma pc(zq:gT e F)(c:gy K e)(u:gZ (F:=F) c 0) (n:T)
 (f:(gN K e F (c.Q ((n+1)-1)) × gH K e F (c.Q (n+1)))→ₗ[gU K e F]gU K e F)
 (hf:D f (xJ c u (n+1))=0) :
 ∃g:(gN K e F (c.Q (n-1)) × gH K e F (c.Q n))→ₗ[gU K e F]gU K e F,D g (xJ c u n)=f:=by
 let e0:gU K e F:=⟨1,0,0⟩
 let e1:gU K e F:=⟨0,0,1⟩
 let T1:=gN K e F (c.Q ((n+1)-1))
 let X:=gH K e F (c.Q (n+1))
 let y:O e (c.Q (n+1)) e:=AN (λp=>(f (0,⟨p,0⟩)).a) (λe6 f0=>by rw[show((0,⟨e6+f0,0⟩):T1 × X)=(0,⟨e6,0⟩)+(0,⟨f0,0⟩) from c5 (by simp) (lh rfl (e7 (0:sM e F _)).symm),S];rfl) (λh p=>by rw[show((0,⟨h•p,0⟩):T1 × X)=(⟨h,0,0⟩:gU K e F)•(0,⟨p,0⟩) from c5 (ld (by simp)) (lh rfl (U λk=>by show(0:F)=(0:e)•(0:F)+w (k p)•(0:F);simp)),eJ];rfl)
 have A:∀x:X,f (0,x)=⟨y x.1,x.2 y,0⟩:=by
  let G0:X→ₗ[gU K e F]gU K e F:=
   AN (λx=>⟨y x.1,x.2 y,0⟩) (λ_ _=>by apply ln;exact S y _ _;rfl;simp) (λh x=>by
     apply ln;exact eJ y h.a x.1
     exact fB _ _;simp)
  exact λx=>ap (gH.zW (c.c (n+1)) (D f (aE (gU K e F) T1 X)) G0 (λp=>by
   have h2:f (0,⟨p,0⟩)=e0*f (0,⟨p,0⟩):=by
    conv_lhs=>rw[show((0,⟨p,0⟩):T1 × X)=e0•(0,⟨p,0⟩) from c5 (ld (by simp[e0])) (lh (fo e p).symm (U λk=>by show(0:F)=(0:e)•(0:F)+w (k p)•(0:F);simp)),eJ]
    rfl
   show f (0,⟨p,0⟩)=G0 ⟨p,0⟩;rw[h2];apply ln <;> simp[e0,y,G0])) x
 have M:∀j t:c.Q n,f (⟨c.A (by ring:n=(n+1)-1) (j+t)⟩,0) =
   f (⟨c.A (by ring) j⟩,0)+f (⟨c.A (by ring) t⟩,0):=λj t=>by
  rw[show((⟨c.A (by ring:n=(n+1)-1) (j+t)⟩,0):T1 × X) =
   (⟨c.A (by ring) j⟩,0)+(⟨c.A (by ring) t⟩,0) from c5 (ld (S _ _ _)) (by simp),S]
 have z:∀(h:e) (q:c.Q n),f (⟨c.A (by ring:n=(n+1)-1) (h•q)⟩,0) =
   (⟨0,0,h⟩:gU K e F)*f (⟨c.A (by ring) q⟩,0):=λh q=>by
  rw[show((⟨c.A (by ring:n=(n+1)-1) (h•q)⟩,0):T1 × X) =
   (⟨0,0,h⟩:gU K e F)•(⟨c.A (by ring) q⟩,0) from c5 (ld (eJ _ _ _)) (by simp),eJ];rfl
 let b1:O e (c.Q n) F:=AN (λq=>(f (⟨c.A (by ring:n=(n+1)-1) q⟩,0)).m) (λj t=>by rw[M];rfl) (λh q=>by rw[z];simp)
 let g4:O e (c.Q n) e:=AN (λq=>(f (⟨c.A (by ring:n=(n+1)-1) q⟩,0)).b) (λj t=>by rw[M];rfl) (λh q=>by rw[z];rfl)
 have f1:∀q:c.Q ((n+1)-1),(f (⟨q⟩,0)).a=0:=λq=>by
  have h4:f (⟨q⟩,0)=e1*f (⟨q⟩,0):=by
   conv_lhs=>rw[show((⟨q⟩,0):T1 × X)=e1•(⟨q⟩,0) from c5 (ld (fo e q).symm) (by simp[e1]),eJ]
   rfl
  rw[h4];simp[e1]
 have g3:D y (c.d (n+1))=0:=by
  ext p';have P:=o gU.a (ap (hf) (0,⟨p',0⟩));simp only[ab,sj] at P
  rw[show(({val:=-c.d ((n+1)-1) (c.A (by ring:(n+1+1)-1=((n+1)-1)+1) (gN.val 0))},
    gH.map (c.d (n+1)) ⟨p',0⟩+⟨0,u.f (n+1) (c.A (by ring:(n+1+1)-1=(n+1)+0) (gN.val 0))⟩):T1 × X) =
    (0,⟨c.d (n+1) p',0⟩) from c5 (ld (by show -c.d _ (c.A _ 0)=0;simp))
     (lh (e7 _) (by show iH (c.d (n+1)) 0+u.f _ (c.A _ 0)=0;simp))] at P
  exact P
 obtain⟨i,d2⟩:=c.hom_exact n y g3
 have Y:∀R:c.Q ((n-1)+1+1),- f (⟨c.A (by ring:n=(n+1)-1) (c.A (by ring:(n-1)+1=n) (c.d ((n-1)+1) R))⟩,0) +
   ⟨0,(u.f (n+1) (c.A (by ring:(n+1+1)-1=(n+1)+0)
     (c.A (by ring:((n-1)+1+1)=(n+1+1)-1) R))) y,0⟩=0:=λR=>by
  have P:=ap (hf) (⟨c.A (by ring:((n-1)+1+1)=(n+1+1)-1) R⟩,0)
  simp only[ab,sj,eL,e8] at P
  set a1:T1:=⟨- c.d ((n+1)-1) (c.A (by ring:(n+1+1)-1=((n+1)-1)+1)
    (c.A (by ring:((n-1)+1+1)=(n+1+1)-1) R))⟩
  set a0:X:=⟨0,u.f (n+1) (c.A (by ring:(n+1+1)-1=(n+1)+0)
    (c.A (by ring:((n-1)+1+1)=(n+1+1)-1) R))⟩
  have h3:((a1,a0):T1 × X)=(a1,0)+(0,a0):=c5 (by simp) (by simp)
  have f4:((a1,(0:X)):T1 × X)=- (⟨c.A (by ring:n=(n+1)-1) (c.A (by ring:(n-1)+1=n) (c.d ((n-1)+1) R))⟩,0):=by refine c5 (ld ?_) (by simp);change-c.d ((n+1)-1) (c.A _ (c.A _ R))=- c.A _ (c.A _ (c.d ((n-1)+1) R));rw[c.X (by ring:(n-1)+1=n),c.X (by ring:n=(n+1)-1),c.M,c.M]
  change f (a1,a0)=0 at P
  rw[h3,S,f4,eW,A] at P
  simpa[a0] using P
 have g2:D (D g4 (c.A (by ring:(n-1)+1=n)).1) (c.d ((n-1)+1))=0:=by ext R;have P:=o gU.b (Y R);change -(f _).b+0=0 at P;rw[e7] at P;exact gg.mp P
 obtain⟨e4,d1⟩:=c.hom_exact (n-1) (D g4 (c.A (by ring:(n-1)+1=n)).1) g2
 let d3:O e (c.Q (n-1)) e:=- e4
 let v:O e (c.Q n) F:=AN (λq=>(u.f n (c.A (e7 n).symm q)) i) (λ_ _=>by rw[S,S,aj]) (λ_ _=>by rw[eJ,eJ];rfl)
 have g1:D (D (b1-v) (c.A (by ring:(n-1)+1=n)).1) (c.d ((n-1)+1))=0:=by
  ext R;have P:=o gU.m (Y R);change -(f _).m+_=0 at P
  have e5:(u.f (n+1) (c.A (by ring:(n+1+1)-1=(n+1)+0)
    (c.A (by ring:(n-1)+1+1=(n+1+1)-1) R))) y =
    v (c.A (by ring:(n-1)+1=n) (c.d ((n-1)+1) R)):=by
   rw[<-d2];have hu:=ap ((ap ((u.comm n)) (c.A (by ring:(n-1)+1+1=(n+1)+0) R))) i;simp only[ab,bc,h7] at hu;rw[c.M,hu];dsimp only[v,aV,bb];congr 2;rw[c.X (by ring:(n-1)+1=n),c.X (e7 n).symm,c.M,c.M]
  rw[e5] at P;exact fA.mpr (neg_add_eq_zero.mp P)
 obtain⟨e3,b3⟩:=c.zV zq (n-1)
  (D (b1-v) (c.A (by ring:(n-1)+1=n)).1) g1
 let B:O e (c.Q (n-1)) F:=- e3
 let g:(gN K e F (c.Q (n-1)) × gH K e F (c.Q n))→ₗ[gU K e F]gU K e F:=
  AN (λ⟨q,x⟩=>⟨i x.1,B q.1+x.2 i,d3 q.1⟩) (λ⟨j,e2⟩ ⟨t,b0⟩=>by apply ln;exact S i e2.1 b0.1;show B (j.1+t.1)+(e2.2 i+b0.2 i)=(B j.1+e2.2 i)+(B t.1+b0.2 i);rw[S];abel;exact S d3 j.1 t.1) (λh ⟨q,x⟩=>by
    apply ln;exact eJ i h.a x.1;show B (h.b•q.1)+(h.b•x.2 i+w (i x.1)•h.m)=w (i x.1)•h.m+h.b•(B q.1+x.2 i);rw[eJ,fj];abel
    exact eJ d3 h.b q.1)
 refine⟨g,U λ⟨q,x⟩=>?_⟩
 rw[show f (q,x)=f (q,0)+f (0,x) from by conv_lhs=>rw[show(q,x)=(q,(0:X))+(0,x) from c5 (by simp) (by simp),S],A x]
 have a3:q=⟨c.A (by ring:n=(n+1)-1) (c.A (by ring:(n+1)-1=n) q.1)⟩:=
  ld (by rw[c.M,c.h])
 apply ln
 .
  show i (c.d n x.1+0)=(f (q,0)).a+y x.1
  rw[e7,f1 q.1,e8];exact ap (d2) x.1
 .
  show B (- c.d (n-1) (c.A _ q.1))+(iH (c.d n) x.2+u.f n (c.A _ q.1)) i=(f (q,0)).m+x.2 y
  rw[aj,eW]
  have h1:- B (c.d (n-1) (c.A (by ring:(n+1)-1=(n-1)+1) q.1)) =
    b1 (c.A (by ring:(n+1)-1=n) q.1)-v (c.A (by ring:(n+1)-1=n) q.1):=by
   dsimp only[B];rw[aX,fG]
   have:=ap (b3) (c.A (by ring:(n+1)-1=(n-1)+1) q.1)
   dsimp only[ab,ak,bc] at this
   rw[c.M] at this;exact this
  have f2:b1 (c.A (by ring:(n+1)-1=n) q.1)=(f (q,0)).m:=by dsimp only[b1,aV,bb];congr 1;exact o f (c5 a3.symm rfl)
  have f3:v (c.A (by ring:(n+1)-1=n) q.1)=(u.f n (c.A (by ring:(n+1)-1=n+0) q.1)) i:=by dsimp only[v,aV,bb];rw[c.M]
  have g0:(iH (c.d n) x.2) i=x.2 y:=by show x.2 (D i (c.d n))=_;rw[d2]
  rw[h1,f2,f3,g0];abel
 .
  show d3 (- c.d (n-1) (c.A _ q.1))=(f (q,0)).b+0
  rw[e7 (a:=(f (q,0)).b),eW];dsimp only[d3];rw[aX,fG]
  have:=ap (d1) (c.A (by ring:(n+1)-1=(n-1)+1) q.1)
  dsimp only[ab,bc] at this
  rw[c.M] at this;rw[this]
  exact o gU.b (o f (c5 a3.symm rfl))
abbrev wz[I K F][ep K e F][ep K (Mo e) F](zq:gT e F)(ze:gT (Mo e) F)(a:gy K e)(u:gZ (F:=F) a 0):gy K (gU K e F) where
 Q n:=gN K e F (a.Q (n-1)) × gH K e F (a.Q n)
 instAdd _:=fT
 instMod _:=fT
 instModK _:=fT
 instTower _:=fT
 c n:=gT.prod (gN.c (a.c (n-1))) (gH.c (a.c n))
 d n:=xJ a u n
 exact n:=rL ze a u n
 hom_exact n:=pc zq a u n
@[simp] lemma ja[I K F][ep K e F][ep K (Mo e) F](zq:gT e F)(ze:gT (Mo e) F)(a:gy K e)(u:gZ (F:=F) a 0) (n:T) :
 (wz zq ze a u).d n=xJ a u n:=rfl
@[simp] lemma ii[I K F][ep K e F][ep K (Mo e) F](zq:gT e F)(ze:gT (Mo e) F)(a:gy K e)(u:gZ (F:=F) a 0) {p₁ p₂:T} (h:p₁=p₂)
  (z:(wz zq ze a u).Q p₁) :
  (wz zq ze a u).A h z=(⟨a.A (by rw[h]:p₁-1=p₂-1) z.1.1⟩,
   ⟨a.A h z.2.1,iH (a.A h).1 z.2.2⟩):=by
 subst h
 exact c5 rfl (lh rfl (ap (ip) z.2.2).symm)
end
section
variable {K e F P₁ Q₁ P₀ Q₀:r}[es K][et e][er K e][L F][I e F][I (Mo e) F][eo e (Mo e) F][L P₁][I e P₁][L Q₁][I e Q₁][L P₀][I e P₀][L Q₀][I e Q₀]
lemma iq(z:gT e P₀)(f:O (gU K e F) (gN K e F P₁ × gH K e F P₀) (gN K e F Q₁ × gH K e F Q₀)):∃(a:O e P₀ Q₀) (b:O e P₁ Q₁) (c:O e P₁ (sM e F Q₀)),∀(q:gN K e F P₁) (x:gH K e F P₀),f (q,x)=(⟨b q.1⟩,⟨a x.1,iH a x.2+c q.1⟩):=by
 let P:gU K e F:=⟨1,0,0⟩;let M:gU K e F:=⟨0,0,1⟩;let a:O e P₀ Q₀:=
  AN (λp=>(f (0,⟨p,0⟩)).2.1) (λt u=>by have:((0,⟨t+u,0⟩):gN K e F P₁ × gH K e F P₀)=(0,⟨t,0⟩)+(0,⟨u,0⟩):=c5 (by simp) (lh rfl (by simp));rw[this,S];rfl) (λd p=>by
    have:((0,⟨d•p,0⟩):gN K e F P₁ × gH K e F P₀)=(⟨d,0,0⟩:gU K e F)•(0,⟨p,0⟩):=c5 (ld (by simp)) (lh rfl (U λj=>by show(0:F)=(0:e)•(0:F)+w (j p)•(0:F);simp))
    rw[this,eJ];rfl)
 let b:O e P₁ Q₁:=
  AN (λq=>(f (⟨q⟩,0)).1.1) (λg h=>by have:((⟨g+h⟩,0):gN K e F P₁ × gH K e F P₀)=(⟨g⟩,0)+(⟨h⟩,0):=c5 rfl (by simp);rw[this,S];rfl) (λd q=>by
    have:((⟨d•q⟩,0):gN K e F P₁ × gH K e F P₀)=(⟨0,0,d⟩:gU K e F)•(⟨q⟩,0):=c5 rfl (by simp)
    rw[this,eJ];rfl)
 let c:O e P₁ (sM e F Q₀):=
  AN (λq=>(f (⟨q⟩,0)).2.2) (λg h=>by have:((⟨g+h⟩,0):gN K e F P₁ × gH K e F P₀)=(⟨g⟩,0)+(⟨h⟩,0):=c5 rfl (by simp);rw[this,S];rfl) (λd q=>by
    have:((⟨d•q⟩,0):gN K e F P₁ × gH K e F P₀)=(⟨0,0,d⟩:gU K e F)•(⟨q⟩,0):=c5 rfl (by simp);rw[this,eJ];refine U λj=>?_;show d•(f (⟨q⟩,0)).2.2 j+w (j (f (⟨q⟩,0)).2.1)•(0:F)=d•(f (⟨q⟩,0)).2.2 j
    simp)
 refine⟨a,b,c,λq x=>?_⟩;have k:f (q,x)=f (q,0)+f (0,x):=by have:(q,x)=(q,(0:gH K e F P₀))+(0,x):=c5 (by simp) (by simp);conv_lhs=>rw[this,S]
 have m:(f (q,0)).2.1=0:=by
  have R:f (q,0)=M•f (q,0):=by have:(q,(0:gH K e F P₀))=M•(q,0):=c5 (ld (fo e q.1).symm) (by simp[M]);conv_lhs=>rw[this,eJ]
  rw[R];exact fl e _
 have i:f (0,x)=(0,⟨a x.1,iH a x.2⟩):=by
  let F0:gH K e F P₀→ₗ[gU K e F](gN K e F Q₁ × gH K e F Q₀):=
   AN (λy=>f (0,y)) (λv n=>by have:((0,v+n):gN K e F P₁ × gH K e F P₀)=(0,v)+(0,n):=c5 (by simp) rfl;rw[this,S]) (λd y=>by
     have:((0,d•y):gN K e F P₁ × gH K e F P₀)=d•(0,y):=c5 (by simp) rfl
     rw[this,eJ];rfl)
  let B:gH K e F P₀→ₗ[gU K e F](gN K e F Q₁ × gH K e F Q₀):=AN (λy=>(0,gH.map a y)) (λ_ _=>c5 (by simp) (S (gH.map a) _ _)) (λd _=>c5 (by simp) (eJ (gH.map a) d _))
  have X:F0=B:=gH.zW z F0 B (λp=>by
   have A:f (0,⟨p,0⟩)=P•f (0,⟨p,0⟩):=by have:((0,⟨p,0⟩):gN K e F P₁ × gH K e F P₀)=P•(0,⟨p,0⟩):=c5 (ld (by simp[P])) (lh (fo e p).symm (U λj=>by show(0:F)=(0:e)•(0:F)+w (j p)•(0:F);simp));conv_lhs=>rw[this,eJ]
   show f (0,⟨p,0⟩)=B ⟨p,0⟩;rw[A];refine c5 (ld (fl e _)) (lh (fo e _) (U λj=>by show(0:e)•(f (0,⟨p,0⟩)).2.2 j+w (j (f (0,⟨p,0⟩)).2.1)•(0:F)=0;simp)))
  exact ap (X) x
 rw[k,i];refine c5 (ld (by simp[b])) (lh (by simp[m]) (by simp[c,fB]))
def iR(a:O e P₀ Q₀)(b:O e P₁ Q₁)(c:O e P₁ (sM e F Q₀)):O (gU K e F) (gN K e F P₁ × gH K e F P₀) (gN K e F Q₁ × gH K e F Q₀):=AN (λp=>(⟨b p.1.1⟩,⟨a p.2.1,iH a p.2.2+c p.1.1⟩)) (λg f=>by refine c5 (ld (S b _ _)) (lh (S a _ _) ?_);show iH a (g.2.2+f.2.2)+c (g.1.1+f.1.1)=(iH a g.2.2+c g.1.1)+(iH a f.2.2+c f.1.1);rw[S,S];abel) (λd p=>by refine c5 (ld (eJ b d.b _)) (lh (eJ a d.a _) (U λh=>?_));show(iH (F:=F) a (d.b•p.2.2+iG d.m p.2.1)+c (d.b•p.1.1)) h=d.b•(iH (F:=F) a p.2.2+c p.1.1) h+w (h (a p.2.1))•d.m;simp only[S,eJ,aj,am,fj];show d.b•_+w (h (a p.2.1))•d.m+d.b•_=_;abel)
@[simp] lemma il(a:O e P₀ Q₀)(b:O e P₁ Q₁)(c:O e P₁ (sM e F Q₀))(p:gN K e F P₁ × gH K e F P₀):iR (K:=K) a b c p=(⟨b p.1.1⟩,⟨a p.2.1,iH a p.2.2+c p.1.1⟩):=rfl
end
section
variable {K e F:r}[es K][et e][er K e][L F][I e F][I (Mo e) F][eo e (Mo e) F]
lemma gZ.zG{a:gy K e}{k:T}(u:gZ (F:=F) a k) {p₁ p₂:T} (h:p₁=p₂) (z:a.Q (p₁+k)) :
  iH (a.A h).1 (u.f p₁ z)=u.f p₂ (a.A (by rw[h]) z):=by
 subst h;exact ap ip (u.f p₁ z)
lemma pZ{b:gy K e}{k:T}{a:T->T}(g:∀p:T,b.Q (p+k)→ₗ[e]b.Q (a p)){c d:T}(h:c=d)(y:sM e F (b.Q (c+k))):iH (D (b.A (by rw[h]:a c=a d)).1 (g c)) y=iH (g d) (iH (b.A (by rw[h])).1 y):=by subst h;exact(o (iH (g c)) (ap ip y)).symm
lemma iF[I K F][ep K e F][ep K (Mo e) F](zq:gT e F)(ze:gT (Mo e) F)(g:gy K e)(u:gZ (F:=F) g 0) (k:T)
  (Φ:gC (wz zq ze g u) k) (a b:gC g k)
  (c:∀n:T,g.Q ((n+k)-1)→ₗ[e]sM e F (g.Q n))
  (hΦ:∀n q x,Φ.f n (q,x)=(⟨g.A (by ring:(n-1)=(n-1)) (b.f (n-1)
   (g.A (by ring:(n+k)-1=(n-1)+k) q.1))⟩,
   ⟨a.f n x.1,iH (a.f n) x.2+c n q.1⟩))
  (haMap hbMap:∀n:T,g.Q (n+k)→ₗ[e]g.Q (n+1))
  (hha:∀n,a.f n=D (g.d n) (haMap n)+(D (g.A (by ring:(n-1)+1=n)).1 (haMap (n-1))).comp
    (D (g.d (n-1+k)) (g.A (by ring:n+k=(n-1+k)+1)).1))
  (hhb:∀n,b.f n=D (g.d n) (hbMap n)+(D (g.A (by ring:(n-1)+1=n)).1 (hbMap (n-1))).comp
    (D (g.d (n-1+k)) (g.A (by ring:n+k=(n-1+k)+1)).1)) :
  let c':∀n:T,g.Q (n+(k-1))→ₗ[e]sM e F (g.Q n):=λn=>
   (vZ n)•(D (c n) (g.A (by ring:n+(k-1)=(n+k)-1)).1 -
     (iH (D (g.A (by ring:(n-1)+1=n)).1 (haMap (n-1)))).comp
      (D (u.f ((n-1)+k)) (g.A (by ring:n+(k-1)=((n-1)+k)+0)).1) +
     (D (u.f n) (g.A (e7 n).symm).1).comp
      ((g.A (by ring:(n-1)+1=n)).1.comp
       (D (hbMap (n-1)) (g.A (by ring:n+(k-1)=(n-1)+k)).1)))
  ∀n:T,D (iH (g.d n)) (c' (n+1))=D (c' n) (D (g.d (n+(k-1))) (g.A (by ring:(n+1)+(k-1)=(n+(k-1))+1)).1):=by
 intro c' n
 have X:∀q:g.Q ((n+1+k)-1),iH (g.d n) (c (n+1) q)+c n (g.d ((n+k)-1) (g.A (by ring:(n+1+k)-1=((n+k)-1)+1) q)) =
   iH (a.f n) (u.f (n+k) (g.A (by ring:(n+1+k)-1=(n+k)+0) q)) -
    u.f n (g.A (by ring:n=n+0) (b.f n (g.A (by ring:(n+1+k)-1=n+k) q))):=λq=>by
  have B:=o (λp=>p.2.2) (ap (Φ.comm n) (⟨g.A (by ring:(n+1+k)-1=((n+1)+k)-1) q⟩,0))
  simp only[ab,bc,sj,ii zq ze g u,hΦ (n+1),hΦ n,i9,gH.add_snd,gH.zero_snd,eL,e8,eW,g.M,g.h] at B
  rw[<-g.M (by ring:(n+1)-1=n) (by ring:n=n+0),
   b.zG (by ring:(n+1)-1=n),g.M] at B
  have v:=o (·+c n (g.d ((n+k)-1) (g.A (by ring:(n+1+k)-1=((n+k)-1)+1) q))) B
  simp only[fD,fH,e7] at v
  exact gd (by rw[<-v];abel)
 refine U λq=>?_
 dsimp only[c',ab,am,ak,aj,bc]
 rw[oU n,gl,eW,eZ,S,eO]
 have j:=X (g.A (by ring:(n+1)+(k-1)=(n+1+k)-1) q)
 rw[hha n,hhb n] at j
 have R:iH (g.d n) (iH ((g.A (by ring:((n+1)-1)+1=n+1)).1.comp
    (haMap ((n+1)-1))) (u.f (((n+1)-1)+k) (g.A (by ring) q))) =
   iH (D (g.d n) (haMap n)) (u.f (n+k) (g.A (by ring) q)):=by
  rw[pZ haMap (by ring:(n+1)-1=n),u.zG (by ring:((n+1)-1)+k=n+k),
   g.M,<-ab,<-ic]
 have A:iH (g.d n) (u.f (n+1) (g.A (e7 (n+1)).symm (g.A (by ring:((n+1)-1)+1=n+1) (hbMap ((n+1)-1) (g.A (by ring) q))))) =
   u.f n (g.A (e7 n).symm (g.d n (hbMap n (g.A (by ring) q)))):=by
  have hu:=ap (u.comm n) (g.A (e7 (n+1)).symm (g.A (by ring:((n+1)-1)+1=n+1) (hbMap ((n+1)-1) (g.A (by ring) q))))
  dsimp only[ab,bc] at hu
  rw[hu,g.X (e7 n).symm,g.M];congr 3
  have a0:∀{m t:T} (h:m=t) (z:g.Q (m+k)),g.A (by rw[h]:m+1=t+1) (hbMap m z)=hbMap t (g.A (by rw[h]) z):=
   λh z=>by subst h;rfl
  rw[a0 (by ring:(n+1)-1=n),g.M]
 have P:iH (D (g.A (by ring:(n-1)+1=n)).1 (haMap (n-1)))
    (u.f ((n-1)+k) (g.A (by ring) (g.d (n+(k-1)) (g.A (by ring) q)))) =
   iH ((D (g.A (by ring:(n-1)+1=n)).1 (haMap (n-1))).comp
    (D (g.d (n-1+k)) (g.A (by ring:n+k=(n-1+k)+1)).1))
    (u.f (n+k) (g.A (by ring) q)):=by
  conv_rhs=>rw[ic,ab]
  congr 1;rw[ic,ab,u.zG (by ring:n+k=(n-1+k)+1),g.M]
  have hu:=ap (u.comm (n-1+k)) (g.A (by ring:(n+1)+(k-1)=((n-1+k)+1)+0) q)
  dsimp only[ab,bc] at hu
  rw[hu];congr 1;rw[g.X (by ring:n+(k-1)=(n-1+k)+0),g.M,g.M]
 have M:u.f n (g.A (e7 n).symm (g.A (by ring:(n-1)+1=n)
    (hbMap (n-1) (g.A (by ring) (g.d (n+(k-1)) (g.A (by ring) q)))))) =
   u.f n (g.A (e7 n).symm (g.A (by ring:(n-1)+1=n)
    (hbMap (n-1) (g.d (n-1+k) (g.A (by ring) q))))):=by
  congr 3;rw[g.X (by ring:n+(k-1)=n-1+k),g.M]
 rw[R,A,P,M]
 rw[ik,aj,aj,S,S] at j
 dsimp only[ab,bc] at j
 simp only[g.M] at j
 conv_rhs=>rw[g.X (by ring:n+(k-1)=(n+k)-1),g.M]
 rw[show iH (g.d n) (c (n+1) (g.A (by ring) q)) -
   iH (D (g.d n) (haMap n)) (u.f (n+k) (g.A (by ring) q)) +
   u.f n (g.A (e7 n).symm (g.d n (hbMap n (g.A (by ring) q)))) =
   - (c n (g.d ((n+k)-1) (g.A (by ring) q)) -
     iH ((D (g.A (by ring:(n-1)+1=n)).1 (haMap (n-1))).comp
      (D (g.d (n-1+k)) (g.A (by ring:n+k=(n-1+k)+1)).1))
      (u.f (n+k) (g.A (by ring) q)) +
     u.f n (g.A (e7 n).symm (g.A (by ring:(n-1)+1=n)
      (hbMap (n-1) (g.d (n-1+k) (g.A (by ring) q)))))) from
  eq_neg_of_add_eq_zero_left (by
   have Y:∀x y z i:sM e F (g.Q n),x+y=z-i->(x-z)+(y+i)=0:=λx y z i h=>by rw[show(x-z)+(y+i)=(x+y)-(z-i) by abel,h,e9]
   have:=Y _ _ _ _ j;simp only[g.M] at this ⊢;rw[<-this];abel),
  gm,fG]
lemma g5[I K F][ep K e F][ep K (Mo e) F](zq:gT e F)(ze:gT (Mo e) F)(i:gy K e)(u:gZ (F:=F) i 0) (k:T)
  (hsurj:∀ψ:gZ (F:=F) i (k-1),∃(a' b':gC i (k-1)),(ψ.sub (yp u a' b')).Y)
  (Φ:gC (wz zq ze i u) k) (a b:gC i k)
  (c:∀n:T,i.Q ((n+k)-1)→ₗ[e]sM e F (i.Q n))
  (hΦ:∀n q x,Φ.f n (q,x)=(⟨i.A (by ring:(n-1)=(n-1)) (b.f (n-1)
   (i.A (by ring:(n+k)-1=(n-1)+k) q.1))⟩,
   ⟨a.f n x.1,iH (a.f n) x.2+c n q.1⟩))
  (ha:a.Y) (hb:b.Y):Φ.Y:=by
 obtain⟨t,b1⟩:=ha;obtain⟨m,d3⟩:=hb
 let c':∀n:T,i.Q (n+(k-1))→ₗ[e]sM e F (i.Q n):=λn=>
  (vZ n)•(D (c n) (i.A (by ring:n+(k-1)=(n+k)-1)).1 -
    (iH (D (i.A (by ring:(n-1)+1=n)).1 (t (n-1)))).comp
      (D (u.f ((n-1)+k)) (i.A (by ring:n+(k-1)=((n-1)+k)+0)).1) +
    (D (u.f n) (i.A (e7 n).symm).1).comp
      ((i.A (by ring:(n-1)+1=n)).1.comp
        (D (m (n-1)) (i.A (by ring:n+(k-1)=(n-1)+k)).1)))
 let ψ:gZ (F:=F) i (k-1):=⟨c',iF zq ze i u k Φ a b c hΦ t m b1 d3⟩
 obtain⟨a',b',d1,b0⟩:=hsurj ψ
 let y:∀n:T,i.Q (n+k)→ₗ[e]i.Q (n+1):=λn=>
  t n+(vZ (n+1))•(D (a'.f (n+1)) (i.A (by ring:n+k=(n+1)+(k-1))).1)
 let hB:∀n:T,i.Q ((n+k)-1)→ₗ[e]i.Q ((n+1)-1):=λn=>
  - (i.A (by ring:(n-1)+1=(n+1)-1)).1.comp
   (D (m (n-1)) (i.A (by ring:(n+k)-1=(n-1)+k)).1) -
   (vZ n)•((i.A (by ring:n=(n+1)-1)).1.comp
     (D (b'.f n) (i.A (by ring:(n+k)-1=n+(k-1))).1))
 let hC:∀n:T,i.Q ((n+k)-1)→ₗ[e]sM e F (i.Q (n+1)):=λn=>
  (vZ n)•(D (d1 n) (i.A (by ring:(n+k)-1=n+(k-1))).1)
 have X:∀n:T,D (i.d n) (y n)+(D (i.A (by ring:(n-1)+1=n)).1 (y (n-1))).comp
     (D (i.d (n-1+k)) (i.A (by ring:n+k=(n-1+k)+1)).1)=a.f n:=λn=>U λp=>by
  dsimp only[y,aj,ab,am,bc]
  simp only[oU n,show vZ (n-1+1)=vZ n by congr 1;ring,gl,S,eW,eZ]
  have d2:=ap (b1 n) p;dsimp only[aj,ab,bc] at d2
  have Y:=ap (a'.comm n) (i.A (by ring:n+k=(n+1)+(k-1)) p)
  dsimp only[ab,bc] at Y;rw[i.M] at Y
  rw[d2,Y,a'.zG (by ring:(n-1)+1=n),i.M,
   i.X (by ring:n-1+k=n+(k-1)),i.M];abel
 refine⟨λn=>iR (y n) (hB n) (hC n),λn=>U λ⟨q,x⟩=>?_⟩
 rw[hΦ n q x]
 simp only[aj,ab,bc,ii zq ze i u,il,sj,i9,gH.add_fst,gH.add_snd]
 refine c5 (ld ?_) (lh ?_ ?_)
 .
  simp only[c6,jW]
  dsimp only[hB,ak,aX,am,ab,bc]
  simp only[i.M,i.h,eW,eO,eZ,o1 n,gl,gm,fG]
  have a3:=ap (d3 (n-1)) (i.A (by ring:(n+k)-1=(n-1)+k) q.1)
  dsimp only[aj,ab,bc] at a3;simp only[i.M] at a3
  have M:=ap (b'.comm (n-1)) (i.A (by ring:(n+k)-1=((n-1)+1)+(k-1)) q.1)
  dsimp only[ab,bc] at M;rw[i.M] at M
  rw[a3,show i.d (n-1) (i.A (by ring) (b'.f n (i.A (by ring) q.1))) =
     b'.f (n-1) (i.d ((n-1)+(k-1)) (i.A (by ring) q.1)) by rw[b'.zG (by ring:n=(n-1)+1),i.M];exact M,
   i.X (by ring:n-1+k-1=n-1-1+k),i.X (by ring:n-1+k-1=(n-1)+(k-1)),i.M,i.M];abel
 . simpa only[c7,gH.add_fst,e7,aj,ab,bc] using (ap (X n) x.1).symm
 .
  simp only[c7,gH.add_snd]
  have P:iH (i.d n) (iH (y n) x.2)+iH (i.A (by ring:(n-1)+1=n)).1
       (iH (y (n-1)) (iH (i.d (n-1+k)) (iH (i.A (by ring)).1 x.2))) =
     iH (a.f n) x.2:=by
   simp only[<-ab,<-ic]
   rw[<-aj,<-ik,<-ao _ (y (n-1)),X n]
  have R:iH (i.d n) (hC n q.1)+u.f n (i.A (by ring:(n+1)-1=n+0) (hB n q.1)) +
     iH (i.A (by ring:(n-1)+1=n)).1
       (iH (y (n-1)) (u.f (n-1+k) (i.A (by ring) q.1)) +
        hC (n-1) (- i.d ((n-1+k)-1) (i.A (by ring) q.1)))=c n q.1:=by
   have a0:=o (λv=>(vZ n)•v) (ap (b0 n) (i.A (by ring:(n+k)-1=n+(k-1)) q.1))
   dsimp only[gZ.sub,yp,ψ,c',ak,aj,ab,am,bc] at a0
   rw[fr,<-fp,nR n,fo,fj,fr] at a0
   simp only[ic,ab,i.M,i.h] at a0
   dsimp only[y,hB,hC,aj,ak,aX,am,ab,bc]
   simp only[S,eO,eW,eZ,ik,h8,ic,aj,am,ab,o1 n,show vZ (n-1+1)=vZ n by congr 1;ring,gl,gm,fG,i.M]
   have h1:iH (i.A (by ring:(n-1)+1=n)).1
       (iH (a'.f ((n-1)+1)) (iH (i.A (by ring)).1
         (u.f (n-1+k) (i.A (by ring) q.1)))) =
       iH (a'.f n) (u.f (n+(k-1)) (i.A (by ring) q.1)):=by
     rw[<-ab,<-ic,pZ (a:=id) a'.f (by ring:(n-1)+1=n)]
     congr 1;rw[<-ab,<-ic,show(i.A (by ring:((n-1)+1)+(k-1)=n+(k-1))).1.comp
         (i.A (by ring:n-1+k=((n-1)+1)+(k-1))).1 =
         (i.A (by ring:n-1+k=n+(k-1))).1 from U λz=>i.M _ _ z,
       u.zG (by ring:n-1+k=n+(k-1)),i.M]
   rw[h1,i.X (by ring:(n-1+k)-1=n-1+(k-1)),i.M]
   have a1:∀A B C' j E' F' g:sM e F (i.Q n),A-B+C'-(j-E')=F'+g->F'+(- C'-E')+(B+j+g)=A:=λA B C' j E' F' g h=>by rw[show F'+(- C'-E')+(B+j+g)=(F'+g)+(- C'-E'+B+j) by abel,<-h];abel
   exact a1 _ _ _ _ _ _ _ a0
  have b3:iH (i.d n) (iH (y n) x.2)+iH (i.d n) (hC n q.1)+u.f n (i.A (by ring:(n+1)-1=n+0) (hB n q.1)) +
     (iH (i.A (by ring:(n-1)+1=n)).1
       (iH (y (n-1)) (iH (i.d (n-1+k)) (iH (i.A (by ring)).1 x.2))) +
      iH (i.A (by ring:(n-1)+1=n)).1
       (iH (y (n-1)) (u.f (n-1+k) (i.A (by ring) q.1)) +
        hC (n-1) (- i.d ((n-1+k)-1) (i.A (by ring) q.1))))=iH (a.f n) x.2+c n q.1:=by
   rw[<-P,<-R];abel
  simpa only[S,ab,bc,ic,i.M,fD] using b3.symm
lemma hJ[I K F][ep K e F][ep K (Mo e) F](zq:gT e F)(ze:gT (Mo e) F)(g:gy K e)(u:gZ (F:=F) g 0)
  (hCneg3:∀a:gC g (-3),a.Y)
  (hFneg3:∃ψ:gZ (F:=F) g (-3),¬ψ.Y) :
  ∃Φ:gC (wz zq ze g u) (-2),¬Φ.Y:=by
 let Γ:=wz zq ze g u
 obtain⟨ψ,e0⟩:=hFneg3
 let Φ:gC Γ (-2):=
  {
   f:=λn=>iR 0 0 ((vZ n)•(D (ψ.f n) (g.A (by ring:(n+(-2))-1=n+(-3))).1))
   comm:=λn=>U λ⟨q,x⟩=>by
    dsimp only[Γ];simp only[ab,bc,sj,ii zq ze g u,il,i9,gH.add_fst,gH.add_snd,al,eL,e7];refine c5 (ld (by simp)) (lh (by simp) ?_);have a1:∀(P i:r) [L P] [I e P] [L i] [I e i] (t:sM e F P),iH (F:=F) (0:O e P i) t=0:=λ_ _ _ _ _ _ t=>U λ_=>by rw[h7,aq,eL];rfl
    simp only[gH.add_snd,a1,e8,e7,am,ab,bc,oU n,gl,aX,eW,eZ];have b0:=ap (ψ.comm n) (g.A (by ring:((n+1)+(-2))-1=(n+1)+(-3)) q.1);dsimp only[ab,bc] at b0
    rw[b0];congr 2;rw[g.X (by ring:(n+(-2))-1=n+(-3)),g.M,g.M,g.M]}
 refine⟨Φ,λ⟨j,hH⟩=>e0 ?_⟩
 have B:∀n:T,∃(a:g.Q (n+(-2))→ₗ[e]g.Q (n+1)) (b:g.Q ((n+(-2))-1)→ₗ[e]g.Q ((n+1)-1))
   (c:g.Q ((n+(-2))-1)→ₗ[e]sM e F (g.Q (n+1))),
   ∀q x,j n (q,x)=(⟨b q.1⟩,⟨a x.1,iH a x.2+c q.1⟩):=
  λn=>iq (g.c (n+(-2))) (j n)
 let hA:=λn=>cG (B n)
 let hB:=λn=>cG (cH (B n))
 let hC:=λn=>cG (cH (cH (B n)))
 have m:∀n q x,j n (q,x)=(⟨hB n q.1⟩,⟨hA n x.1,iH (hA n) x.2+hC n q.1⟩):=λn=>cH (cH (cH (B n)))
 let a3:gC g (-3):=
  {
   f:=λn=>(vZ n)•((g.A (by ring:(n-1)+1=n)).1.comp
    (D (hA (n-1)) (g.A (by ring:n+(-3)=(n-1)+(-2))).1))
   comm:=λn=>U λp=>by
    have M:=o (λz=>z.2.1) (ap (hH n) (0,⟨g.A (by ring:(n+1)+(-3)=n+(-2)) p,0⟩));dsimp only[Φ,Γ] at M;simp only[aj,ab,bc,ii zq ze g u,il,sj,m n,m (n-1),i9,gH.add_fst,jp,c7,al,eL,e7,g.M] at M;dsimp only[ab,am,bc]
    rw[oU n,gl,eW,eZ,show g.d n (g.A (by ring:((n+1)-1)+1=n+1) (hA ((n+1)-1) (g.A (by ring) p)))=g.d n (hA n (g.A (by ring) p)) by
      have e2:∀{k y:T} (h:k=y) (z:g.Q (k+(-2))),g.A (by rw[h]:k+1=y+1) (hA k z)=hA y (g.A (by rw[h]) z):=
       λh z=>by subst h;rfl
      rw[e2 (by ring:(n+1)-1=n),g.M],
     eq_neg_of_add_eq_zero_left M.symm,gm,fG]
    congr 2;rw[g.X (by ring:n+(-3)=n-1+(-2)),g.M]}
 let b3:gC g (-3):=
  {
   f:=λn=>(- vZ n)•((g.A (by ring:(n+1)-1=n)).1.comp
    (D (hB n) (g.A (by ring:n+(-3)=(n+(-2))-1)).1))
   comm:=λn=>U λq=>by
    have M:=o (λz=>z.1.1) (ap (hH (n+1)) (⟨g.A (by ring:(n+1)+(-3)=((n+1)+(-2))-1) q⟩,0));dsimp only[Φ,Γ] at M;simp only[aj,ab,bc,ii zq ze g u,il,sj,m (n+1),m ((n+1)-1),c6,jW,al,eW,g.M] at M;have b1:g.d n (g.A (by ring:((n+1)+1)-1=n+1) (hB (n+1) (g.A (by ring) q))) +
      g.A (by ring:(n+1)-1=n) (hB n (g.d ((n+(-2))-1) (g.A (by ring) q)))=0:=by
     have d2:∀{k y:T} (h:k=y) (z:g.Q ((k+(-2))-1)),g.A (by rw[h]:(k+1)-1=(y+1)-1) (hB k z)=hB y (g.A (by rw[h]) z):=
      λh z=>by subst h;rfl
     have a0:=o (g.A (by ring:(n+1)-1=n)) M.symm
     rw[eL,S,eW,g.X (by ring:(n+1)-1=n),g.M,
      eW,d2 (by ring:(n+1)-1=n),g.X (by ring:((n+1)-1+(-2))-1=(n+(-2))-1),g.M] at a0
     exact gg.mp (by rw[neg_add];exact a0)
    dsimp only[ab,am,bc];rw[oU n,fG,eZ,gl,eq_neg_of_add_eq_zero_left b1,gm]
    congr 2;rw[g.X (by ring:n+(-3)=(n+(-2))-1),g.M]}
 obtain⟨sa,e1⟩:=hCneg3 a3;obtain⟨sb,d3⟩:=hCneg3 b3
 refine⟨λn=>(vZ n)•(D (hC n) (g.A (by ring:n+(-3)=(n+(-2))-1)).1) +
  D (iH (sa n)) (D (u.f (n+(-3))) (g.A (e7 _).symm).1) -
  D (D (u.f (n+1)) (g.A (e7 _).symm).1) (sb n),λn=>U λq=>?_⟩
 have M:=o (λz=>(vZ n)•z.2.2) (ap (hH n) (⟨g.A (by ring:n+(-3)=(n+(-2))-1) q⟩,0))
 dsimp only[Φ,Γ] at M
 simp only[aj,ab,am,bc,ii zq ze g u,il,sj,m n,m (n-1),i9,gH.add_snd,gH.zero_snd,c7,eL,e8,S,eW,g.M,g.h,<-fp,nR n,fo] at M
 rw[M]
 have Y:(vZ n)•iH (g.A (by ring:(n-1)+1=n)).1
   (iH (hA (n-1)) (u.f (n-1+(-2)) (g.A (by ring) q))) =
   iH (g.d n) (iH (sa n) (u.f (n+(-3)) (g.A (e7 _).symm q))) +
   iH (g.A (by ring:(n-1)+1=n)).1
    (iH (sa (n-1)) (u.f (n-1+(-3)) (g.A (e7 _).symm (g.d (n-1+(-3)) (g.A (by ring) q))))):=by
  rw[show u.f (n-1+(-3)) (g.A (e7 _).symm (g.d (n-1+(-3)) (g.A (by ring) q))) =
    iH (g.d (n-1+(-3))) (iH (g.A (by ring:n+(-3)=(n-1+(-3))+1)).1
     (u.f (n+(-3)) (g.A (e7 _).symm q))) by
   rw[u.zG (by ring:n+(-3)=(n-1+(-3))+1),g.M]
   have:=ap (u.comm (n-1+(-3))) (g.A (by ring:n+(-3)=((n-1+(-3))+1)+0) q)
   dsimp only[ab,bc] at this
   rw[this,g.X (e7 _).symm,g.M,g.M],
   show(vZ n)•iH (g.A (by ring:(n-1)+1=n)).1
    (iH (hA (n-1)) (u.f (n-1+(-2)) (g.A (by ring) q))) =
    iH (a3.f n) (u.f (n+(-3)) (g.A (e7 _).symm q)) by
    dsimp only[a3];rw[h8,am,ic,ic,ab,ab];congr 3;rw[u.zG (by ring:n+(-3)=(n-1)+(-2)),g.M],
   e1 n,ik,aj,ic,ic,
   ic,ic,ab,ab,ab,ab]
 have R:(vZ n)•u.f n (g.A (by ring:(n+1)-1=n+0) (hB n (g.A (by ring) q))) =
   - iH (g.d n) (u.f (n+1) (g.A (e7 _).symm (sb n q))) -
   iH (g.A (by ring:(n-1)+1=n)).1
    (u.f ((n-1)+1) (g.A (e7 _).symm (sb (n-1) (g.d (n-1+(-3)) (g.A (by ring) q))))):=by
  have d1:iH (g.d n) (u.f (n+1) (g.A (e7 _).symm (sb n q)))=u.f n (g.A (e7 n).symm (g.d n (sb n q))):=by have:=ap (u.comm n) (g.A (e7 (n+1)).symm (sb n q));dsimp only[ab,bc] at this;rw[this,g.X (e7 n).symm,g.M]
  rw[d1,u.zG (by ring:(n-1)+1=n),g.M]
  have A:=o (λv=>- u.f n (g.A (e7 n).symm v)) (ap (d3 n) q)
  dsimp only[b3,aj,ab,am,bc] at A
  rw[eZ,eZ,gl,fG,S,S,neg_add] at A;simp only[g.M] at A
  exact A.trans (fI _ _).symm
 have X:(vZ n)•(- iH (g.A (by ring:(n-1)+1=n)).1
   (hC (n-1) (g.d ((n-1+(-2))-1) (g.A (by ring) q)))) =
   iH (g.A (by ring:(n-1)+1=n)).1
    ((vZ (n-1))•hC (n-1) (g.A (by ring) (g.d (n-1+(-3)) (g.A (by ring) q)))):=by
  rw[o1 n,gl,eW,eZ,gm];congr 2
  conv_rhs=>rw[g.X (by ring:n-1+(-3)=(n-1+(-2))-1),g.M]
 dsimp only[aj,ak,ab,am,bc]
 simp only[fj,S,eO,eZ,Y,R,X];abel
end
theorem hF{K j F:r}[es K][et j][er K j][cK K j][L F][I j F][I (Mo j) F][eo j (Mo j) F][I K F][ep K j F][ep K (Mo j) F][cK K F](zq:gT j F)(ze:gT (Mo j) F)(e:gy K j)(u:gZ (F:=F) e 0)
  (hinj_pos:∀(k:NN) (a b:gC e ((k+1:NN):T)),(yp u a b).Y->a.Y/\b.Y)
  (hsurj_ge:∀(k:T),-1<=k->∀ψ:gZ (F:=F) e k,∃(a b:gC e k),(ψ.sub (yp u a b)).Y)
  (hC0:∀a:gC e 0,∃c:K,(a.sub (gC.smul c (gC.id e))).Y)
  (hu_ne:¬u.Y)
  (hCneg3:∀a:gC e (-3),a.Y)
  (hFneg3:∃ψ:gZ (F:=F) e (-3),¬ψ.Y) :
  ¬(type_of% @OMA.S_mo_269089.main):=by
 let Γ:=wz zq ze e u
 let M {a b:T} (h:a=b):=(e.A h).1
 have v:∀{m A:T} (h:m=A) (z:Γ.Q m),Γ.A h z=(⟨e.A (by rw[h]) z.1.1⟩,⟨e.A h z.2.1,iH (M h) z.2.2⟩):=
  λh z=>ii zq ze e u h z
 have a3:∀(n:T) (i:K) (R:O j (e.Q n) j),D R ((gC.smul i (gC.id e)).f n)=w (eG K j i)•(D R (M (e7 n))):=λn i R=>U λp=>by show R (i•e.A (e7 n) p)=R (e.A (e7 n) p)*eG K j i;rw[<-eH j i,eJ,fv,dN]
 have Y:∀(k:T) (Φ:gC Γ k),∃(a b:gC e k) (c:∀n:T,e.Q ((n+k)-1)→ₗ[j]sM j F (e.Q n)),(∀n q x,Φ.f n (q,x)=(⟨b.f (n-1) (e.A (by ring:(n+k)-1=(n-1)+k) q.1)⟩,
     ⟨a.f n x.1,iH (a.f n) x.2+c n q.1⟩)) /\
    (yp u a b).Y:=λk Φ=>by
  have a1:=λn=>iq (e.c (n+k)) (Φ.f n)
  let aF n:=cG (a1 n)
  let bRaw n:=cG (cH (a1 n))
  let cF n:=cG (cH (cH (a1 n)))
  have P:∀n q x,Φ.f n (q,x)=(⟨bRaw n q.1⟩,⟨aF n x.1,iH (aF n) x.2+cF n q.1⟩):=λn=>cH (cH (cH (a1 n)))
  let bF (n:T):e.Q (n+k)→ₗ[j]e.Q n:=D (M (by ring)) (D (bRaw (n+1)) (M (by ring)))
  have b3:∀n:T,D (e.d n) (aF (n+1))=D (aF n) (D (e.d (n+k)) (M (by ring))):=λn=>
   U λp=>by have X:=o (λz=>z.2.1) (ap (Φ.comm n) (0,⟨p,0⟩));simp only[Γ,M,ab,bc,sj,v,P (n+1),P n,i9,gH.add_fst,e7] at X;exact X
  have b1:∀n:T,D (e.d n) (bF (n+1))=D (bF n) (D (e.d (n+k)) (M (by ring))):=λn=>
   U λq=>by have X:=o (λz=>z.1.1) (ap (Φ.comm (n+1)) (⟨e.A (by ring) q⟩,0));simp only[Γ,M,ab,bc,sj,v,P (n+1+1),P (n+1),eW] at X;dsimp only[bF,M,ab,bc];apply(e.A (by ring:n=(n+1)-1)).injective;rw[e.X (by ring:n=(n+1)-1),e.M,e.M,e.h,neg_inj.mp X];congr 1;rw[e.X (by ring:n+k=((n+1)+k)-1),e.M,e.M,e.M]
  refine⟨⟨aF,b3⟩,⟨bF,b1⟩,cF,λn q x=>by
   rw[P n q x];refine c5 (ld ?_) rfl;dsimp only[bF,M,ab,bc];have b0:∀{m A:T} (h:m=A) (z:e.Q ((m+k)-1)),e.A (by rw[h]) (bRaw m z)=bRaw A (e.A (by rw[h]) z):=(by rintro m _ rfl z;rfl);rw[b0 (by ring:(n-1)+1=n),e.M,e.M,e.h],
   ⟨λn=>D (cF (n+1)) (M (by ring)),λn=>U λq=>by have X:=o (λz=>z.2.2) (ap (Φ.comm n) (⟨e.A (by ring) q⟩,0));simp only[Γ,M,ab,bc,sj,v,P (n+1),P n,i9,gH.add_snd,gH.zero_snd,eL,e8,eW,e.M] at X;dsimp only[yp,bF,M,ak,aj,ab,bc];have g1:∀{m A:T} (h:m=A) (z:e.Q ((m+k)-1)),iH (M h) (cF m z)=cF A (e.A (by rw[h]) z):=(by rintro m _ rfl z;exact ap ip (cF m z));rw[g1 (by ring:(n-1)+1=n)];simp only[e.M];rw[e.X (by ring:n-1+k=(n+k)-1),e.M];have d3:=o (·+cF n (e.d ((n+k)-1) (e.A (by ring:n+k=((n+k)-1)+1) q))) X;simp only[fD,fH,e7] at d3;exact(gd (by rw[<-d3];abel)).symm⟩⟩
 refine ho Γ (λk Φ=>by
  obtain⟨a,b,c,P,a0⟩:=Y ((k+1:NN):T) Φ;obtain⟨ha,hb⟩:=hinj_pos k a b a0;exact g5 zq ze e u _ (hsurj_ge _ (by omega)) Φ a b c
   (λn q x=>by simpa[e.h] using P n q x) ha hb)
  (λΦ=>by
   obtain⟨a,b,c,P,a0⟩:=Y 0 Φ;obtain⟨B,g0⟩:=hC0 a;obtain⟨cb,f2⟩:=hC0 b;have f4:B=cb:=by
    by_contra hne;have e1:=fP.mpr hne;obtain⟨sa,h0⟩:=g0;obtain⟨sb,h4⟩:=f2;obtain⟨e5,f3⟩:=a0;have b0:∀{m A:T} (h:m=A) (z:e.Q (m+0)),iH (M h) (u.f m z)=u.f A (e.A (by rw[h]) z):=(by rintro m _ rfl z;exact ap ip (u.f m z));let y (n:T):=D (u.f n) (M (e7 n).symm);refine hu_ne ⟨λn=>(B-cb)⁻¹•(e5 n-D (iH (sa n)) (y (n+0))+D (y (n+1)) (sb n)),λn=>U λq=>?_⟩;have e4:(B-cb)•u.f n q=iH (e.d n) (e5 n q-iH (sa n) (y (n+0) q)+y (n+1) (sb n q))+iH (M (by ring:(n-1)+1=n))
       (e5 (n-1) (e.d (n-1+0) (e.A (by ring) q)) -
        iH (sa (n-1)) (y (n-1+0) (e.d (n-1+0) (e.A (by ring) q))) +
        y ((n-1)+1) (sb (n-1) (e.d (n-1+0) (e.A (by ring) q)))):=by
     have h1:=ap (f3 n) q;have f0:=ap (h4 n) q;dsimp only[yp,gC.sub,gC.smul,gC.id,ak,aj,ab,bc] at h1 f0;have g3:iH (e.d n) (y (n+1) (sb n q))=y n (e.d n (sb n q)):=(by have:=ap (u.comm n) (e.A (e7 (n+1)).symm (sb n q));dsimp only[y,M,ab,bc] at this ⊢;rw[this,e.X (e7 n).symm,e.M]);have g4:iH (M (by ring:(n-1)+1=n))
       (y ((n-1)+1) (sb (n-1) (e.d (n-1+0) (e.A (by ring) q)))) =
       y n (e.A (by ring:(n-1)+1=n) (sb (n-1) (e.d (n-1+0) (e.A (by ring) q)))):=by
      dsimp only[y,M,ab,bc];rw[b0 (by ring:(n-1)+1=n),e.M,e.M]
     have h2:iH (a.f n) (y (n+0) q)-B•u.f n q=iH (e.d n) (iH (sa n) (y (n+0) q))+iH (M (by ring:(n-1)+1=n))
         (iH (sa (n-1)) (y (n-1+0) (e.d (n-1+0) (e.A (by ring) q)))):=by
      have g2:y (n-1+0) (e.d (n-1+0) (e.A (by ring) q)) =
         iH (e.d (n-1+0)) (iH (M (by ring:n+0=(n-1+0)+1)) (y (n+0) q)):=by
       dsimp only[y,M,ab,bc];rw[b0 (by ring:n+0=(n-1+0)+1),e.M];have:=ap (u.comm (n-1+0)) (e.A (by ring:n+0=((n-1+0)+1)+0) q);dsimp only[ab,bc] at this;rw[this,e.X (e7 _).symm,e.M,e.M]
      rw[g2];refine U λR=>?_;have e3:=o (λg=>y (n+0) q (D R g)) (h0 n);simp only[gC.sub,ay,aw,eO,S] at e3;have e6:y (n+0) q (D R ((gC.smul B (gC.id e)).f n))=B•(u.f n q) R:=(by rw[a3 n B R,eJ,show w (eG K j B)•_=B•_ from by rw[<-eH (Mo j) B];rfl];congr 1;have f1:=ap (b0 (e7 n) (e.A (e7 (n+0)).symm q)) R;simp only[y,M,h7,ab,bc] at f1 ⊢;rw[f1,e.M,e.h]);rw[e6] at e3;simpa only[ak,aj,ab,am,h7,bc,ao] using e3
     have h3:y n (b.f n q)-cb•u.f n q=y n (e.d n (sb n q))+y n (e.A (by ring:(n-1)+1=n) (sb (n-1) (e.d (n-1+0) (e.A (by ring) q)))):=(by have e2:=o (y n) f0;dsimp only[aV,bb] at e2;rw[eO,S] at e2;have e6:y n (cb•e.A (e7 n) q)=cb•u.f n q:=(by dsimp only[y,M,ab,bc];rw[<-eH j cb,eJ,eJ,e.M,e.h];exact U λR=>eH j cb _);rwa [e6] at e2);simp only[S,eO,g3,g4];rw[fs];change iH (a.f n) (y (n+0) q)-y n (b.f n q)=_ at h1;have e0:B•u.f n q-cb•u.f n q=(iH (a.f n) (y (n+0) q)-y n (b.f n q)) -
       (iH (a.f n) (y (n+0) q)-B•u.f n q)+(y n (b.f n q)-cb•u.f n q):=by abel
     rw[e0,h1,h2,h3];abel
    have d2:=o ((B-cb)⁻¹•·) e4;rwa [<-fp,fQ e1,fo,fj] at d2
   subst f4
   refine⟨B,g5 zq ze e u 0 (hsurj_ge (0-1) (by omega))
    (Φ.sub (gC.smul B (gC.id Γ))) (a.sub (gC.smul B (gC.id e)))
    (b.sub (gC.smul B (gC.id e))) c (λn q x=>?_) g0 f2⟩
   dsimp only[gC.sub,gC.smul,gC.id,ak,aV,bb,bc];rw[P n q x];have d1:(B•Γ.A (e7 n) (q,x)).2.2=iH ((gC.smul B (gC.id e)).f n) x.2:=U λR=>by show eG K j B•(Γ.A (e7 n) (q,x)).2.2 R+w (R _)•(0:F)=x.2 (D R ((gC.smul B (gC.id e)).f n));rw[fk,e7,v (e7 n),eH,a3 n B R,eJ,<-eH (Mo j) B];rfl
   refine c5 (ld ?_) (lh ?_ ?_)
   . show b.f (n-1) (e.A _ q.1)-eG K j B•(Γ.A (e7 n) (q,x)).1.1=_;rw[v (e7 n),eH,e.M,e.h]
   . show a.f n x.1-eG K j B•(Γ.A (e7 n) (q,x)).2.1=_;rw[v (e7 n),eH]
   .
    show(iH (a.f n) x.2+c n q.1)-(B•Γ.A (e7 n) (q,x)).2.2=iH (a.f n-(gC.smul B (gC.id e)).f n) x.2+c n q.1
    rw[d1,show iH (F:=F) (a.f n-(gC.smul B (gC.id e)).f n)=iH (F:=F) (a.f n)-iH (F:=F) ((gC.smul B (gC.id e)).f n) from U λt=>U λR=>by simp[h7,ay],
     ak];abel)
  (hJ (F:=F) zq ze e u hCneg3 hFneg3)
end TriMatAndCone
structure gQ(R:r) where
 e:R
 f:R
 x:R
 y:R
 z:R
 u:R
 v:R
 t:R
 j:R
 n:R
lemma lk{R:r}{a b:gQ R}(p:a.e=b.e)(A:a.f=b.f)(m:a.x=b.x)(d:a.y=b.y)(c:a.z=b.z)(g:a.u=b.u)(q:a.v=b.v)(i:a.t=b.t)(k:a.j=b.j)(h:a.n=b.n):a=b:=by cases a;cases b;simp only[gQ.mk.injEq];exact⟨p,A,m,d,c,g,q,i,k,h⟩
def kz{R:r}(a:gQ R):ev 10->R
 | ⟨0,_⟩=>a.e
 | ⟨1,_⟩=>a.f
 | ⟨2,_⟩=>a.x
 | ⟨3,_⟩=>a.y
 | ⟨4,_⟩=>a.z
 | ⟨5,_⟩=>a.u
 | ⟨6,_⟩=>a.v
 | ⟨7,_⟩=>a.t
 | ⟨8,_⟩=>a.j
 | ⟨9,_⟩=>a.n
def jV{R:r}(c:ev 10->R):gQ R:=⟨c 0,c 1,c 2,c 3,c 4,c 5,c 6,c 7,c 8,c 9⟩
instance{R:r}[L R]:L (gQ R):=dX
 {
  toFun:=kz
  invFun:=jV
  left_inv:=λ_=>by apply lk <;> rfl
  right_inv:=λv=>funext λi=>by fin_cases i <;> rfl}
section AddLemmas
variable {R:r}[L R]
@[simp] lemma kh:(0:gQ R).e=0:=rfl
@[simp] lemma j6:(0:gQ R).f=0:=rfl
@[simp] lemma ka:(0:gQ R).x=0:=rfl
@[simp] lemma ki:(0:gQ R).y=0:=rfl
@[simp] lemma ks:(0:gQ R).z=0:=rfl
@[simp] lemma kf:(0:gQ R).u=0:=rfl
@[simp] lemma j9:(0:gQ R).v=0:=rfl
@[simp] lemma kq:(0:gQ R).t=0:=rfl
@[simp] lemma kp:(0:gQ R).j=0:=rfl
@[simp] lemma kn:(0:gQ R).n=0:=rfl
@[simp] lemma kV(a b:gQ R):(a+b).e=a.e+b.e:=rfl
@[simp] lemma kt(a b:gQ R):(a+b).f=a.f+b.f:=rfl
@[simp] lemma k7(a b:gQ R):(a+b).x=a.x+b.x:=rfl
@[simp] lemma k4(a b:gQ R):(a+b).y=a.y+b.y:=rfl
@[simp] lemma kF(a b:gQ R):(a+b).z=a.z+b.z:=rfl
@[simp] lemma ku(a b:gQ R):(a+b).u=a.u+b.u:=rfl
@[simp] lemma kM(a b:gQ R):(a+b).v=a.v+b.v:=rfl
@[simp] lemma k3(a b:gQ R):(a+b).t=a.t+b.t:=rfl
@[simp] lemma kG(a b:gQ R):(a+b).j=a.j+b.j:=rfl
@[simp] lemma kS(a b:gQ R):(a+b).n=a.n+b.n:=rfl
@[simp] lemma kT(a:gQ R):(-a).e=-a.e:=rfl
@[simp] lemma kK(a:gQ R):(-a).f=-a.f:=rfl
@[simp] lemma ky(a:gQ R):(-a).x=-a.x:=rfl
@[simp] lemma kB(a:gQ R):(-a).y=-a.y:=rfl
@[simp] lemma k8(a:gQ R):(-a).z=-a.z:=rfl
@[simp] lemma k1(a:gQ R):(-a).u=-a.u:=rfl
@[simp] lemma kW(a:gQ R):(-a).v=-a.v:=rfl
@[simp] lemma kA(a:gQ R):(-a).t=-a.t:=rfl
@[simp] lemma kR(a:gQ R):(-a).j=-a.j:=rfl
@[simp] lemma k2(a:gQ R):(-a).n=-a.n:=rfl
@[simp] lemma kw(a b:gQ R):(a-b).e=a.e-b.e:=rfl
@[simp] lemma k0(a b:gQ R):(a-b).f=a.f-b.f:=rfl
@[simp] lemma kO(a b:gQ R):(a-b).x=a.x-b.x:=rfl
@[simp] lemma kX(a b:gQ R):(a-b).y=a.y-b.y:=rfl
@[simp] lemma kP(a b:gQ R):(a-b).z=a.z-b.z:=rfl
@[simp] lemma kx(a b:gQ R):(a-b).u=a.u-b.u:=rfl
@[simp] lemma kD(a b:gQ R):(a-b).v=a.v-b.v:=rfl
@[simp] lemma kU(a b:gQ R):(a-b).t=a.t-b.t:=rfl
@[simp] lemma kH(a b:gQ R):(a-b).j=a.j-b.j:=rfl
@[simp] lemma kN(a b:gQ R):(a-b).n=a.n-b.n:=rfl
end AddLemmas
section
variable {R:r}
def vn[L R][I C R](q:C)(a:gQ R):gQ R:=⟨q•a.e,q•a.f,q•a.x,q•a.y,q•a.z,q•a.u,q•a.v,q•a.t,q•a.j,q•a.n⟩
def vK[et R]:gQ R:=⟨1,1,0,0,0,0,0,0,0,0⟩
def v4[et R][er C R](a b:gQ R):gQ R where
 e:=a.e*b.e
 f:=a.f*b.f
 x:=a.e*b.x+a.x*b.e+a.u*b.t
 y:=a.e*b.y+a.y*b.e+(1 / 2:C)•(a.u*b.t)
 z:=a.e*b.z+a.z*b.e-(1 / 2:C)•(a.x*b.y)+a.y*b.x -
  (1 / 2:C)•(a.u*b.j)+a.v*b.t
 u:=a.e*b.u+a.u*b.f
 v:=a.e*b.v+a.v*b.f-(1 / 4:C)•(a.x*b.u)+a.y*b.u -
  (1 / 2:C)•(a.u*b.n)
 t:=a.f*b.t+a.t*b.e
 j:=a.f*b.j+a.j*b.e-a.t*b.x+a.t*b.y+a.n*b.t
 n:=a.f*b.n+a.n*b.f-(1 / 2:C)•(a.t*b.u)
lemma qn[et R][er C R](a b c:gQ R):v4 (v4 a b) c=v4 a (v4 b c):=by apply lk <;> simp only[v4,ff,fg,gi,gh,fw,fx,fj,fr,fq,fe] <;> module
lemma o6[et R][er C R](a:gQ R):v4 vK a=a:=by apply lk <;> simp only[v4,vK,fc,fy,fk,e7,fa]
lemma oX[et R][er C R](a:gQ R):v4 a vK=a:=by apply lk <;> simp only[v4,vK,fd,fz,fk,e7,e8,fa]
lemma mA[et R][er C R](a b c:gQ R):v4 a (b+c)=v4 a b+v4 a c:=by apply lk <;> simp only[v4,kV,kt,k7,k4,kF,ku,kM,k3,kG,kS,fg,fj] <;> module
lemma mx[et R][er C R](a b c:gQ R):v4 (a+b) c=v4 a c+v4 b c:=by apply lk <;> simp only[v4,kV,kt,k7,k4,kF,ku,kM,k3,kG,kS,ff,fj] <;> module
lemma oC[et R][er C R](a:gQ R):v4 0 a=0:=by apply lk <;> simp only[v4,kh,j6,ka,ki,ks,kf,j9,kq,kp,kn,fy,fk,e7,fa]
lemma oo[et R][er C R](a:gQ R):v4 a 0=0:=by apply lk <;> simp only[v4,kh,j6,ka,ki,ks,kf,j9,kq,kp,kn,fz,fk,e7,fa]
instance[et R][er C R]:et (gQ R) where
 one:=vK
 mul:=v4
 one_mul:=o6
 mul_one:=oX
 mul_assoc:=qn
 left_distrib:=mA
 right_distrib:=mx
 zero_mul:=oC
 mul_zero:=oo
@[simp] lemma j2[et R][er C R](a b:gQ R):a*b=v4 a b:=rfl
@[simp] lemma ke[et R][er C R]:(1:gQ R)=vK:=rfl
instance[et R][er C R]:er C (gQ R) where
 smul:=vn
 algebraMap:=
  {
   toFun:=λq=>⟨eG C R q,eG C R q,0,0,0,0,0,0,0,0⟩
   map_one':=by apply lk <;> simp[vK]
   map_mul':=λp q=>by apply lk <;> simp[v4,eT]
   map_zero':=by apply lk <;> simp
   map_add':=λp q=>by apply lk <;> simp[S]}
 commutes' q a:=by apply lk <;> simp only[j2,v4,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,fy,fz,e7,e8,fa,fk,dN]
 smul_def' q a:=by
  apply lk <;>
  . simp only[j2,v4,RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk,fy,e7,fa,fk];exact dM q _
end
section AlgLemmas
variable {R:r}[et R][er C R]
@[simp] lemma jZ(q:C)(a:gQ R):(q•a).e=q•a.e:=rfl
@[simp] lemma kl(q:C)(a:gQ R):(q•a).f=q•a.f:=rfl
@[simp] lemma kb(q:C)(a:gQ R):(q•a).x=q•a.x:=rfl
@[simp] lemma j7(q:C)(a:gQ R):(q•a).y=q•a.y:=rfl
@[simp] lemma km(q:C)(a:gQ R):(q•a).z=q•a.z:=rfl
@[simp] lemma kd(q:C)(a:gQ R):(q•a).u=q•a.u:=rfl
@[simp] lemma kr(q:C)(a:gQ R):(q•a).v=q•a.v:=rfl
@[simp] lemma ko(q:C)(a:gQ R):(q•a).t=q•a.t:=rfl
@[simp] lemma j3(q:C)(a:gQ R):(q•a).j=q•a.j:=rfl
@[simp] lemma j4(q:C)(a:gQ R):(q•a).n=q•a.n:=rfl
@[simp] lemma jq(q:C):(eG C (gQ R) q).e=eG C R q:=rfl
@[simp] lemma jj(q:C):(eG C (gQ R) q).f=eG C R q:=rfl
@[simp] lemma jf(q:C):(eG C (gQ R) q).x=0:=rfl
@[simp] lemma jg(q:C):(eG C (gQ R) q).y=0:=rfl
@[simp] lemma ju(q:C):(eG C (gQ R) q).z=0:=rfl
@[simp] lemma jw(q:C):(eG C (gQ R) q).u=0:=rfl
@[simp] lemma jm(q:C):(eG C (gQ R) q).v=0:=rfl
@[simp] lemma js(q:C):(eG C (gQ R) q).t=0:=rfl
@[simp] lemma jv(q:C):(eG C (gQ R) q).j=0:=rfl
@[simp] lemma jn(q:C):(eG C (gQ R) q).n=0:=rfl
def gQ.equivFin:AM C (gQ R) (ev 10->R) where
 toFun:=kz
 invFun:=jV
 left_inv _:=by apply lk <;> rfl
 right_inv _:=funext λi=>by fin_cases i <;> rfl
 map_add' _ _:=funext λi=>by fin_cases i <;> rfl
 map_smul' _ _:=funext λi=>by fin_cases i <;> rfl
instance[cK C R]:cK C (gQ R):=cW gQ.equivFin.symm
end AlgLemmas
structure gE(R:r)[et R][er C R] where
 As:R->R->C
 H:R->R->R
 B:R->R->R
 Ap:∀φ ψ x,As (φ+ψ) x=As φ x+As ψ x
 pair_add_right:∀φ x y,As φ (x+y)=As φ x+As φ y
 Ao:∀φ ψ x,As (φ-ψ) x=As φ x-As ψ x
 pair_sub_right:∀φ x y,As φ (x-y)=As φ x-As φ y
 pair_neg_left:∀φ x,As (-φ) x=-As φ x
 pair_neg_right:∀φ x,As φ (-x)=-As φ x
 Aq:∀(a:C) φ x,As (a•φ) x=a*As φ x
 Ar:∀(a:C) φ x,As φ (a•x)=a*As φ x
 An:∀a φ x,As (H a φ) x=As φ (x*a)
 Am:∀φ a x,As (B φ a) x=As φ (a*x)
 zM:∀φ,(∀x,As φ x=0)->φ=0
 zN:∀x,(∀φ,As φ x=0)->x=0
def sy:gE C where
 As a b:=a*b
 H c d:=d*c
 B d c:=d*c
 Ap:=ff
 pair_add_right:=fg
 Ao:=gi
 pair_sub_right:=gh
 pair_neg_left:=neg_mul
 pair_neg_right:=f7
 Aq q d x:=by simp[fe]
 Ar q d x:=by simp[mul_left_comm]
 An c d x:=by ring
 Am d c x:=by ring
 zM d h:=by simpa using h 1
 zN x h:=by simpa using h 1
section
variable {R:r}[et R][er C R]
def wf(a:gE R)(b x:gQ R):C:=a.As b.e x.e+a.As b.f x.f+a.As b.x x.x+a.As b.y x.y+a.As b.z x.z+a.As b.u x.u+a.As b.v x.v+a.As b.t x.t+a.As b.j x.j+a.As b.n x.n
def wd(a:gE R)(b c:gQ R):gQ R where
 e:=a.H b.e c.e+a.H b.x c.x+a.H b.y c.y+a.H b.z c.z+a.H b.u c.u+a.H b.v c.v
 f:=a.H b.f c.f+a.H b.t c.t+a.H b.j c.j+a.H b.n c.n
 x:=a.H b.e c.x-(1 / 2:C)•a.H b.y c.z-(1 / 4:C)•a.H b.u c.v
 y:=a.H b.e c.y+a.H b.x c.z+a.H b.u c.v
 z:=a.H b.e c.z
 u:=a.H b.t c.x+(1 / 2:C)•a.H b.t c.y-(1 / 2:C)•a.H b.j c.z+a.H b.f c.u-(1 / 2:C)•a.H b.n c.v
 v:=a.H b.t c.z+a.H b.f c.v
 t:=a.H b.e c.t-a.H b.x c.j+a.H b.y c.j-(1 / 2:C)•a.H b.u c.n
 j:=a.H b.e c.j
 n:=a.H b.t c.j+a.H b.f c.n
def wu(a:gE R)(c b:gQ R):gQ R where
 e:=a.B c.e b.e+a.B c.x b.x+a.B c.y b.y+a.B c.z b.z+a.B c.t b.t+a.B c.j b.j
 f:=a.B c.f b.f+a.B c.u b.u+a.B c.v b.v+a.B c.n b.n
 x:=a.B c.x b.e+a.B c.z b.y-a.B c.j b.t
 y:=a.B c.y b.e-(1 / 2:C)•a.B c.z b.x+a.B c.j b.t
 z:=a.B c.z b.e
 u:=a.B c.u b.e-(1 / 4:C)•a.B c.v b.x+a.B c.v b.y-(1 / 2:C)•a.B c.n b.t
 v:=a.B c.v b.e
 t:=a.B c.x b.u+(1 / 2:C)•a.B c.y b.u+a.B c.z b.v+a.B c.t b.f+a.B c.j b.n
 j:=-(1 / 2:C)•a.B c.z b.u+a.B c.j b.f
 n:=-(1 / 2:C)•a.B c.v b.u+a.B c.n b.f
lemma pw(a:gE R)(x:R):a.As 0 x=0:=by have:=a.Aq 0 0 x;simpa using this
lemma oI(a:gE R)(b:R):a.As b 0=0:=by have:=a.Ar 0 b 0;simpa using this
def q5(a:gE R):gE (gQ R) where
 As:=wf a
 H:=wd a
 B:=wu a
 Ap d e x:=by simp only[wf,kV,kt,k7,k4,kF,ku,kM,k3,kG,kS,a.Ap];ring
 pair_add_right d x y:=by simp only[wf,kV,kt,k7,k4,kF,ku,kM,k3,kG,kS,a.pair_add_right];ring
 Ao d e x:=by simp only[wf,kw,k0,kO,kX,kP,kx,kD,kU,kH,kN,a.Ao];ring
 pair_sub_right d x y:=by simp only[wf,kw,k0,kO,kX,kP,kx,kD,kU,kH,kN,a.pair_sub_right];ring
 pair_neg_left d x:=by simp only[wf,kT,kK,ky,kB,k8,k1,kW,kA,kR,k2,a.pair_neg_left];ring
 pair_neg_right d x:=by simp only[wf,kT,kK,ky,kB,k8,k1,kW,kA,kR,k2,a.pair_neg_right];ring
 Aq q d x:=by simp only[wf,jZ,kl,kb,j7,km,kd,kr,ko,j3,j4,a.Aq];ring
 Ar q d x:=by simp only[wf,jZ,kl,kb,j7,km,kd,kr,ko,j3,j4,a.Ar];ring
 An b d x:=by simp only[wf,wd,j2,v4,a.Ap,a.Ao,a.Aq,a.pair_add_right,a.pair_sub_right,a.Ar,a.An];ring
 Am d b x:=by simp only[wf,wu,j2,v4,a.Ap,a.Ao,a.Aq,a.pair_add_right,a.pair_sub_right,a.Ar,a.Am];ring
 zM d h:=by
  apply lk
  . exact a.zM _ λc=>by simpa[wf,oI] using h ⟨c,0,0,0,0,0,0,0,0,0⟩
  . exact a.zM _ λc=>by simpa[wf,oI] using h ⟨0,c,0,0,0,0,0,0,0,0⟩
  . exact a.zM _ λc=>by simpa[wf,oI] using h ⟨0,0,c,0,0,0,0,0,0,0⟩
  . exact a.zM _ λc=>by simpa[wf,oI] using h ⟨0,0,0,c,0,0,0,0,0,0⟩
  . exact a.zM _ λc=>by simpa[wf,oI] using h ⟨0,0,0,0,c,0,0,0,0,0⟩
  . exact a.zM _ λc=>by simpa[wf,oI] using h ⟨0,0,0,0,0,c,0,0,0,0⟩
  . exact a.zM _ λc=>by simpa[wf,oI] using h ⟨0,0,0,0,0,0,c,0,0,0⟩
  . exact a.zM _ λc=>by simpa[wf,oI] using h ⟨0,0,0,0,0,0,0,c,0,0⟩
  . exact a.zM _ λc=>by simpa[wf,oI] using h ⟨0,0,0,0,0,0,0,0,c,0⟩
  . exact a.zM _ λc=>by simpa[wf,oI] using h ⟨0,0,0,0,0,0,0,0,0,c⟩
 zN x h:=by
  apply lk
  . exact a.zN _ λc=>by simpa[wf,pw] using h ⟨c,0,0,0,0,0,0,0,0,0⟩
  . exact a.zN _ λc=>by simpa[wf,pw] using h ⟨0,c,0,0,0,0,0,0,0,0⟩
  . exact a.zN _ λc=>by simpa[wf,pw] using h ⟨0,0,c,0,0,0,0,0,0,0⟩
  . exact a.zN _ λc=>by simpa[wf,pw] using h ⟨0,0,0,c,0,0,0,0,0,0⟩
  . exact a.zN _ λc=>by simpa[wf,pw] using h ⟨0,0,0,0,c,0,0,0,0,0⟩
  . exact a.zN _ λc=>by simpa[wf,pw] using h ⟨0,0,0,0,0,c,0,0,0,0⟩
  . exact a.zN _ λc=>by simpa[wf,pw] using h ⟨0,0,0,0,0,0,c,0,0,0⟩
  . exact a.zN _ λc=>by simpa[wf,pw] using h ⟨0,0,0,0,0,0,0,c,0,0⟩
  . exact a.zN _ λc=>by simpa[wf,pw] using h ⟨0,0,0,0,0,0,0,0,c,0⟩
  . exact a.zN _ λc=>by simpa[wf,pw] using h ⟨0,0,0,0,0,0,0,0,0,c⟩
end
section DualDataLaws
variable {R:r}[et R][er C R](d:gE R)
lemma gE.Ag(a b c:R):d.H (a*b) c=d.H a (d.H b c):=fA.mp<|d.zM _ λx=>by rw[d.Ao,d.An,d.An,d.An,fe,e9]
lemma gE.Ah(c a b:R):d.B c (a*b)=d.B (d.B c a) b:=fA.mp<|d.zM _ λx=>by rw[d.Ao,d.Am,d.Am,d.Am,fe,e9]
lemma gE.lAct_rAct(a c b:R):d.H a (d.B c b)=d.B (d.H a c) b:=fA.mp<|d.zM _ λx=>by rw[d.Ao,d.An,d.Am,d.Am,d.An,fe,e9]
lemma gE.Ai(a:R):d.H 1 a=a:=fA.mp<|d.zM _ λx=>by rw[d.Ao,d.An,fd,e9]
lemma gE.Aj(a:R):d.B a 1=a:=fA.mp<|d.zM _ λx=>by rw[d.Ao,d.Am,fc,e9]
lemma gE.z8(a b c:R):d.H (a+b) c=d.H a c+d.H b c:=fA.mp<|d.zM _ λx=>by rw[d.Ao,d.Ap,d.An,d.An,d.An,fg,d.pair_add_right,e9]
lemma gE.Aa(a b c:R):d.H a (b+c)=d.H a b+d.H a c:=fA.mp<|d.zM _ λx=>by rw[d.Ao,d.Ap,d.An,d.An,d.An,d.Ap,e9]
lemma gE.z9(a c b:R):d.B (a+c) b=d.B a b+d.B c b:=fA.mp<|d.zM _ λx=>by rw[d.Ao,d.Ap,d.Am,d.Am,d.Am,d.Ap,e9]
lemma gE.Ab(c a b:R):d.B c (a+b)=d.B c a+d.B c b:=fA.mp<|d.zM _ λx=>by rw[d.Ao,d.Ap,d.Am,d.Am,d.Am,ff,d.pair_add_right,e9]
lemma gE.z5(a:R):d.H 0 a=0:=d.zM _ λx=>by rw[d.An,fz,oI]
lemma gE.k(a:R):d.H a 0=0:=d.zM _ λx=>by rw[d.An,pw]
lemma gE.z4(b:R):d.B 0 b=0:=d.zM _ λx=>by rw[d.Am,pw]
lemma gE.z7(a:R):d.B a 0=0:=d.zM _ λx=>by rw[d.Am,fy,oI]
lemma gE.Ac(q:C)(a b:R):d.H (q•a) b=q•d.H a b:=fA.mp<|d.zM _ λx=>by rw[d.Ao,d.Aq,d.An,d.An,fx,d.Ar,e9]
lemma gE.Ae(q:C)(a b:R):d.H a (q•b)=q•d.H a b:=fA.mp<|d.zM _ λx=>by rw[d.Ao,d.Aq,d.An,d.An,d.Aq,e9]
lemma gE.Ad(q:C)(a b:R):d.B (q•a) b=q•d.B a b:=fA.mp<|d.zM _ λx=>by rw[d.Ao,d.Aq,d.Am,d.Am,d.Aq,e9]
lemma gE.Af(q:C)(a b:R):d.B a (q•b)=q•d.B a b:=fA.mp<|d.zM _ λx=>by rw[d.Ao,d.Aq,d.Am,d.Am,fw,d.Ar,e9]
end DualDataLaws
abbrev xt:=gQ C
abbrev s:=gQ xt
def xW:gE xt:=q5 sy
def Z:gE s:=q5 xW
def eC:xt:=⟨1,0,0,0,0,0,0,0,0,0⟩
def fC:xt:=⟨0,1,0,0,0,0,0,0,0,0⟩
def xC:xt:=⟨0,0,1,0,0,0,0,0,0,0⟩
def yC:xt:=⟨0,0,0,1,0,0,0,0,0,0⟩
def zC:xt:=⟨0,0,0,0,1,0,0,0,0,0⟩
def uC:xt:=⟨0,0,0,0,0,1,0,0,0,0⟩
def vC:xt:=⟨0,0,0,0,0,0,1,0,0,0⟩
def tC:xt:=⟨0,0,0,0,0,0,0,1,0,0⟩
def jC:xt:=⟨0,0,0,0,0,0,0,0,1,0⟩
def nC:xt:=⟨0,0,0,0,0,0,0,0,0,1⟩
def l(a b:xt):s:=⟨a.e•b,a.f•b,a.x•b,a.y•b,a.z•b,a.u•b,a.v•b,a.t•b,a.j•b,a.n•b⟩
lemma tW(d c a b:xt):l d c*l a b=l (d*a) (c*b):=by apply lk <;> simp only[l,j2,v4,fw,fx,fq,fh,fs] <;> module
lemma sN(d c b a:xt):Z.H (l d c) (l b a)=l (xW.H d b) (xW.H c a):=by
 have h:∀(v:xt),xW.H c a=v->Z.H (l d c) (l b a)=l (xW.H d b) v:=by
  intro v e;apply lk <;>
  .
   simp only[l,Z,q5,wd,xW.Ac,xW.Ae,e,fq];simp only[xW,q5,sy,wd,fv]
   try module
 exact h _ rfl
lemma tz(b a d c:xt):Z.B (l b a) (l d c)=l (xW.B b d) (xW.B a c):=by
 have h:∀(v:xt),xW.B a c=v->Z.B (l b a) (l d c)=l (xW.B b d) v:=by
  intro v e;apply lk <;>
  .
   simp only[l,Z,q5,wu,xW.Ad,xW.Af,e,fq];simp only[xW,q5,sy,wu,fv]
   try module
 exact h _ rfl
def wK:xt ≃ₐ[C] xt where
 toFun a:=⟨a.e,a.f,-a.x,-a.y,a.z,-a.u,a.v,a.t,-a.j,-a.n⟩
 invFun a:=⟨a.e,a.f,-a.x,-a.y,a.z,-a.u,a.v,a.t,-a.j,-a.n⟩
 left_inv a:=by apply lk <;> simp
 right_inv a:=by apply lk <;> simp
 map_mul' a b:=by apply lk <;> simp only[j2,v4] <;> ring
 map_add' a b:=by apply lk <;> simp <;> ring
 commutes' q:=by apply lk <;> simp
lemma rf(a x:xt):xW.As (wK a) x=xW.As a (wK x):=by simp only[xW,q5,sy,wf,wK,dL,dZ];ring
def wU:s ≃ₐ[C] s where
 toFun b:=⟨wK b.e,wK b.f,wK b.x,wK b.y,wK b.z,wK b.u,wK b.v,wK b.t,wK b.j,wK b.n⟩
 invFun b:=⟨wK b.e,wK b.f,wK b.x,wK b.y,wK b.z,wK b.u,wK b.v,wK b.t,wK b.j,wK b.n⟩
 left_inv b:=by apply lk <;> exact wK.left_inv _
 right_inv b:=by apply lk <;> exact wK.right_inv _
 map_mul' a b:=by rw[j2 (R:=xt),j2 (R:=xt)];apply lk <;> simp only[v4,S,eO,eJ,eT]
 map_add' a b:=by apply lk <;> exact S wK _ _
 commutes' q:=by apply lk <;> simp only[jq,jj,jf,jg,ju,jw,jm,js,jv,jn,AlgEquiv.commutes,eL]
lemma rs(b:s):wU (wU b)=b:=wU.left_inv b
lemma rk(a x:s):Z.As (wU a) x=Z.As a (wU x):=by simp only[Z,q5,wf,wU,dL,dZ,rf]
lemma ry(a b:s):Z.H (wU a) (wU b)=wU (Z.H a b):=fA.mp<|Z.zM _ λx=>by rw[Z.Ao,Z.An,rk,rk,Z.An,eT,rs,e9]
lemma rh(a b:s):Z.B (wU a) (wU b)=wU (Z.B a b):=fA.mp<|Z.zM _ λx=>by rw[Z.Ao,Z.Am,rk,rk,Z.Am,eT,rs,e9]
def wF:AL xt xt:=AN (λa=>⟨a.e,a.f,2*a.y,(1/2:C)*a.x,a.z,a.t,-(1/2:C)*a.j,a.u,-2*a.v,a.n⟩) (λa b=>by apply lk <;> simp <;> ring) (λq a=>by apply lk <;> simp <;> ring)
def vE:AL xt xt:=AN (λc=>⟨c.e,c.f,(1/2:C)*c.y,2*c.x,c.z,c.t,-2*c.j,c.u,-(1/2:C)*c.v,c.n⟩) (λa b=>by apply lk <;> simp <;> ring) (λq a=>by apply lk <;> simp <;> ring)
lemma qV(a:xt):wF (wF a)=a:=by apply lk <;> simp[wF]
lemma sS(a b:xt):wF (a*b)=wF b*wF a:=by apply lk <;> simp only[j2,v4,wF,aV,bb] <;> ring
lemma sK:wF (1:xt)=1:=by apply lk <;> simp[vK,wF]
lemma qy(a x:xt):xW.As (vE a) x=xW.As a (wF x):=by simp only[xW,q5,sy,wf,vE,wF,aV,bb];ring
lemma qD(a:xt):vE (vE a)=a:=by apply lk <;> simp[vE]
def xo:AL s s:=AN (λb=>⟨wF b.e,wF b.f,(2:C)•wF b.y,(1/2:C)•wF b.x,wF b.z,wF b.t,(-(1/2:C))•wF b.j,wF b.u,(-2:C)•wF b.v,wF b.n⟩) (λa b=>by apply lk <;> simp only[kV,kt,k7,k4,kF,ku,kM,k3,kG,kS,S,fj]) (λq a=>by
  apply lk <;>
  .
   dsimp only[dI];simp only[jZ,kl,kb,j7,km,kd,kr,ko,j3,j4,eJ]
   try exact ft _ _ _)
def vM:AL s s:=AN (λc=>⟨vE c.e,vE c.f,(1/2:C)•vE c.y,(2:C)•vE c.x,vE c.z,vE c.t,(-2:C)•vE c.j,vE c.u,(-(1/2:C))•vE c.v,vE c.n⟩) (λa b=>by apply lk <;> simp only[kV,kt,k7,k4,kF,ku,kM,k3,kG,kS,S,fj]) (λq a=>by
  apply lk <;>
  .
   dsimp only[dI];simp only[jZ,kl,kb,j7,km,kd,kr,ko,j3,j4,eJ]
   try exact ft _ _ _)
lemma rB(b:s):xo (xo b)=b:=by apply lk <;> simp only[xo,aV,bb,eJ,qV,fq] <;> module
lemma tA:xo (1:s)=1:=by show xo vK=vK;apply lk <;> simp only[vK,xo,aV,bb,sK,eL,fk]
lemma sL(a b:s):xo (a*b)=xo b*xo a:=by show xo (v4 a b)=v4 (xo b) (xo a);apply lk <;> simp only[v4,xo,aV,bb,S,eO,eJ,sS,fw,fx,fq] <;> module
lemma qU(a x:s):Z.As (vM a) x=Z.As a (xo x):=by simp only[Z,q5,wf,vM,xo,aV,bb,xW.Aq,xW.Ar,qy];ring
lemma qv(a:s):vM (vM a)=a:=by apply lk <;> simp only[vM,aV,bb,eJ,qD,fq] <;> module
lemma rA(a b:s):vM (Z.H a b)=Z.B (vM b) (xo a):=fA.mp<|Z.zM _ λx=>by rw[Z.Ao,qU,Z.An,Z.Am,qU,sL,rB,e9]
lemma qW(a b:s):vM (Z.B a b)=Z.H (xo b) (vM a):=fA.mp<|Z.zM _ λx=>by rw[Z.Ao,qU,Z.Am,Z.An,qU,sL,rB,e9]
structure gG(R:r) where
 b:R
 φ:R
section
variable {R:r}
lemma lC{x y:gG R}(c:x.b=y.b)(a:x.φ=y.φ):x=y:=by cases x;cases y;simp only[gG.mk.injEq];exact⟨c,a⟩
instance[L R]:L (gG R):=dX
 {toFun:=λx=>(x.b,x.φ),invFun:=λp=>⟨p.1,p.2⟩,left_inv:=λ_=>rfl,right_inv:=λ_=>rfl}
@[simp] lemma gG.zero_b[L R]:(0:gG R).b=0:=rfl
@[simp] lemma gG.zero_φ[L R]:(0:gG R).φ=0:=rfl
@[simp] lemma gG.add_b[L R](x y:gG R):(x+y).b=x.b+y.b:=rfl
@[simp] lemma gG.add_φ[L R](x y:gG R):(x+y).φ=x.φ+y.φ:=rfl
@[simp] lemma kv[L R](x:gG R):(-x).b=-x.b:=rfl
@[simp] lemma kJ[L R](x:gG R):(-x).φ=-x.φ:=rfl
@[simp] lemma kC[L R](x y:gG R):(x-y).b=x.b-y.b:=rfl
@[simp] lemma kQ[L R](x y:gG R):(x-y).φ=x.φ-y.φ:=rfl
end
abbrev E:=gG s
abbrev Eo:=Eᵐᵒᵖ
instance:et E where
 one:=⟨1,0⟩
 mul x y:=⟨x.b*y.b,Z.H x.b y.φ+Z.B x.φ y.b⟩
 one_mul x:=by apply lC;exact fc x.b;exact(by rw[Z.Ai,Z.z4,e7]:Z.H 1 x.φ+Z.B 0 x.b=x.φ)
 mul_one x:=by apply lC;exact fd x.b;exact(by rw[Z.k,Z.Aj,e8]:Z.H x.b 0+Z.B x.φ 1=x.φ)
 mul_assoc x y z:=by
  apply lC
  . exact fe x.b y.b z.b
  . show Z.H (x.b*y.b) z.φ+Z.B (Z.H x.b y.φ+Z.B x.φ y.b) z.b=Z.H x.b (Z.H y.b z.φ+Z.B y.φ z.b)+Z.B x.φ (y.b*z.b);rw[Z.Aa,Z.z9,Z.Ag,Z.Ah,Z.lAct_rAct];abel
 left_distrib x y z:=by
  apply lC
  . exact gj x.b y.b z.b
  . show Z.H x.b (y.φ+z.φ)+Z.B x.φ (y.b+z.b)=(Z.H x.b y.φ+Z.B x.φ y.b)+(Z.H x.b z.φ+Z.B x.φ z.b);rw[Z.Aa,Z.Ab];abel
 right_distrib x y z:=by
  apply lC
  . exact gk x.b y.b z.b
  . show Z.H (x.b+y.b) z.φ+Z.B (x.φ+y.φ) z.b=(Z.H x.b z.φ+Z.B x.φ z.b)+(Z.H y.b z.φ+Z.B y.φ z.b);rw[Z.z8,Z.z9];abel
 zero_mul x:=by apply lC;exact fy x.b;exact(by rw[Z.z5,Z.z4,e7]:Z.H 0 x.φ+Z.B 0 x.b=0)
 mul_zero x:=by apply lC;exact fz x.b;exact(by rw[Z.k,Z.z7,e7]:Z.H x.b 0+Z.B x.φ 0=0)
instance:er C E where
 smul q x:=⟨q•x.b,q•x.φ⟩
 algebraMap:=
  {
   toFun:=λq=>⟨eG C s q,0⟩
   map_one':=by apply lC;exact eU _;rfl
   map_mul':=λp q=>by apply lC;exact eT _ p q;show(0:s)=Z.H _ 0+Z.B 0 _;simp only[Z.k,Z.z4,e7]
   map_zero':=by apply lC;exact eL _;rfl
   map_add':=λp q=>by apply lC;exact S _ p q;exact(e7 0).symm}
 commutes' q x:=by
  apply lC
  . exact dN q x.b
  .
   show Z.H (eG C s q) x.φ+Z.B 0 x.b=Z.H x.b 0+Z.B x.φ (eG C s q);simp only[Z.z4,Z.k,e7,e8]
   rw[show eG C s q=q•(1:s) from by rw[dM,fd],
    Z.Ac,Z.Af,Z.Ai,Z.Aj]
 smul_def' q x:=by
  apply lC
  . exact dM q x.b
  .
   show q•x.φ=Z.H (eG C s q) x.φ+Z.B 0 x.b;simp only[Z.z4,e7]
   rw[show eG C s q=q•(1:s) from by rw[dM,fd],
    Z.Ac,Z.Ai]
@[simp] lemma E.one_b:(1:E).b=1:=rfl
@[simp] lemma E.one_φ:(1:E).φ=0:=rfl
@[simp] lemma E.mul_b(x y:E):(x*y).b=x.b*y.b:=rfl
@[simp] lemma E.zZ(x y:E):(x*y).φ=Z.H x.b y.φ+Z.B x.φ y.b:=rfl
@[simp] lemma E.smul_b(q:C)(x:E):(q•x).b=q•x.b:=rfl
@[simp] lemma jo(q:C)(x:E):(q•x).φ=q•x.φ:=rfl
def iK:AM C E (ev 2->s) where
 toFun x i:=if i=0 then x.b else x.φ
 invFun f:=⟨f 0,f 1⟩
 left_inv _:=rfl
 right_inv f:=funext λi=>by fin_cases i <;> rfl
 map_add' x y:=funext λi=>by fin_cases i <;> rfl
 map_smul' q x:=funext λi=>by fin_cases i <;> rfl
instance:cK C E:=cW iK.symm
def xE:AL E C:=AN (λx=>Z.As x.φ 1) (λx y=>Z.Ap x.φ y.φ 1) (λq x=>Z.Aq q x.φ 1)
lemma pp(x y:E):xE (x*y)=xE (y*x):=by show Z.As (Z.H x.b y.φ+Z.B x.φ y.b) 1=Z.As (Z.H y.b x.φ+Z.B y.φ x.b) 1;rw[Z.Ap,Z.Ap,Z.An,Z.Am,Z.An,Z.Am,fc,fd,fc,fd,fB]
lemma qX(x:E)(h:∀y:E,xE (x*y)=0):x=0:=by
 apply lC
 . refine Z.zN x.b λc=>?_;have a:=h ⟨0,c⟩;change Z.As (Z.H x.b c+Z.B x.φ 0) 1=0 at a;rw[Z.z7,e7,Z.An,fc] at a;exact a
 . refine Z.zM x.φ λb=>?_;have a:=h ⟨b,0⟩;change Z.As (Z.H x.b 0+Z.B x.φ b) 1=0 at a;rw[Z.k,e8,Z.Am,fd] at a;exact a
def w1(c:C)(a:c≠0):E ≃ₐ[C] E where
 toFun x:=⟨wU x.b,c•wU x.φ⟩
 invFun x:=⟨wU x.b,c⁻¹•wU x.φ⟩
 left_inv x:=by apply lC;exact rs x.b;simp[eJ,rs,fq,fQ a]
 right_inv x:=by apply lC;exact rs x.b;simp[eJ,rs,fq,mul_inv_cancel₀ a]
 map_mul' x y:=by
  apply lC
  . exact eT wU x.b y.b
  . simp only[E.zZ,S,fj,Z.Ae,Z.Ad,ry,rh]
 map_add' x y:=by
  apply lC
  . exact S wU x.b y.b
  . show c•wU (x.φ+y.φ)=c•wU x.φ+c•wU y.φ;rw[S,fj]
 commutes' q:=by
  apply lC
  . exact AlgEquiv.commutes wU q
  . show c•wU 0=0;rw[eL,fk]
def xd:AL E E:=AN (λx=>⟨xo x.b,vM x.φ⟩) (λx y=>by
  apply lC
  . exact S xo x.b y.b
  . exact S vM x.φ y.φ) (λq x=>by
  apply lC
  . exact eJ xo q x.b
  . exact eJ vM q x.φ)
lemma rn(x:E):xd (xd x)=x:=by apply lC;exact rB x.b;exact qv x.φ
lemma tm:xd (1:E)=1:=by apply lC;exact tA;exact eL vM
lemma tq(x y:E):xd (x*y)=xd y*xd x:=by
 apply lC
 . exact sL x.b y.b
 . simp only[xd,aV,bb,E.zZ,S,rA,qW,fB]
lemma l4(n:NN)(c:1<=n):(1:C)-(2:C)^n≠0:=by
 have h:(2:C)<=(2:C)^n:=by
  rcases Nat.exists_eq_add_of_le c with ⟨m,rfl⟩
  induction m with
  | zero=>norm_num
  | succ m b=>
   have a:1<=1+m:=(by omega);rw[show 1+(m+1)=(1+m)+1 by omega,gn]
   linarith [b a]
 linarith
def wY:NN->xt
 | 0=>fC
 | _+1=>eC
def rC:NN->xt
 | 0=>0
 | 1=>uC
 | k+2=>((2:C)^(k+2))•xC+yC
def wC:NN->xt
 | 0=>vC
 | k+1=>(((-1:C)^(k+1)) / ((2:C)^(k+2)))•zC
lemma oJ(k:NN):wY k*wY k=wY k:=by cases k <;> apply lk <;> simp[wY,eC,fC,j2,v4]
lemma qF(k:NN):wY (k+1)*rC (k+1)=rC (k+1):=by cases k <;> apply lk <;> simp[wY,rC,eC,uC,xC,yC,j2,v4]
lemma qc(k:NN):rC (k+1)*wY k=rC (k+1):=by cases k <;> apply lk <;> simp[wY,rC,eC,fC,uC,xC,yC,j2,v4]
lemma ui(k:NN):rC (k+2)*rC (k+1)=0:=by
 cases k with
 | zero=>apply lk <;> (simp[rC,uC,xC,yC,j2,v4];try norm_num)
 | succ k=>apply lk <;> simp[rC,xC,yC,j2,v4];rw[gn];ring
lemma p3(k:NN):xW.H (wY k) (wC k)=wC k:=by cases k <;> apply lk <;> simp[wY,wC,eC,fC,vC,zC,xW,q5,sy,wd]
lemma pV(k:NN):xW.B (wC k) (wY (k+2))=wC k:=by cases k <;> apply lk <;> simp[wY,wC,eC,vC,zC,xW,q5,sy,wu]
lemma oy:xW.B (wC 0) (rC 2)=0:=by apply lk <;> (simp[wC,rC,vC,xC,yC,xW,q5,sy,wu];try norm_num)
lemma sT(k:NN):xW.H (rC (k+1)) (wC k)=xW.B (wC (k+1)) (rC (k+3)):=by
 cases k with
 | zero=>apply lk <;> simp[rC,wC,uC,vC,zC,xC,yC,xW,q5,sy,wd,wu] <;> norm_num
 | succ k=>
  have a:(2:C)^(k+2)≠0:=pow_ne_zero _ (by norm_num);apply lk <;> simp[rC,wC,zC,xC,yC,xW,q5,sy,wd,wu]
  . rw[gn (-1:C),gn (2:C)];field_simp;ring
  . rw[gn (-1:C),gn (2:C),gn (2:C) (k+3),gn (2:C) (k+2)];field_simp;ring
lemma qJ(k:NN):wK (wY k)=wY k:=by cases k <;> apply lk <;> simp[wK,wY,eC,fC]
lemma tR(k:NN):wK (rC (k+1))=- rC (k+1):=by cases k <;> apply lk <;> simp[wK,rC,uC,xC,yC]
lemma uz(k:NN):wK (wC k)=wC k:=by cases k <;> apply lk <;> simp[wK,wC,vC,zC]
lemma sk:xW.H (rC 1) fC=0:=by apply lk <;> simp[rC,uC,fC,xW,q5,sy,wd]
lemma t1(c:xt):xW.H c fC=c.f•fC:=by apply lk <;> simp[fC,xW,q5,sy,wd]
def tP{R:r}[L R][I C R](a:gQ R)(c:xt):gQ R where
 e:=c.e•a.e
 f:=c.f•a.f
 x:=c.x•a.e+c.e•a.x+c.t•a.u
 y:=c.y•a.e+c.e•a.y+(1/2:C)•(c.t•a.u)
 z:=c.z•a.e+c.e•a.z-(1/2:C)•(c.y•a.x)+c.x•a.y-(1/2:C)•(c.j•a.u)+c.t•a.v
 u:=c.u•a.e+c.f•a.u
 v:=c.v•a.e+c.f•a.v-(1/4:C)•(c.u•a.x)+c.u•a.y-(1/2:C)•(c.n•a.u)
 t:=c.t•a.f+c.e•a.t
 j:=c.j•a.f+c.e•a.j-c.x•a.t+c.y•a.t+c.t•a.n
 n:=c.n•a.f+c.f•a.n-(1/2:C)•(c.u•a.t)
def sR{R:r}[L R][I C R](a:gQ R)(c:xt):gQ R where
 e:=c.e•a.e+c.x•a.x+c.y•a.y+c.z•a.z+c.t•a.t+c.j•a.j
 f:=c.f•a.f+c.u•a.u+c.v•a.v+c.n•a.n
 x:=c.e•a.x+c.y•a.z-c.t•a.j
 y:=c.e•a.y-(1 / 2:C)•(c.x•a.z)+c.t•a.j
 z:=c.e•a.z
 u:=c.e•a.u-(1 / 4:C)•(c.x•a.v)+c.y•a.v-(1 / 2:C)•(c.t•a.n)
 v:=c.e•a.v
 t:=c.u•a.x+(1 / 2:C)•(c.u•a.y)+c.v•a.z+c.f•a.t+c.n•a.j
 j:=-(1 / 2:C)•(c.u•a.z)+c.f•a.j
 n:=-(1 / 2:C)•(c.u•a.v)+c.f•a.n
lemma qf(a c:xt):tP a c=a*c:=by apply lk <;> simp only[tP,j2,v4,fv] <;> ring
lemma pL(a c:xt):sR a c=xW.B a c:=by apply lk <;> simp only[sR,xW,q5,sy,wu,fv] <;> ring
lemma pu(a:s)(c:xt):a*l c 1=tP a c:=by
 apply lk <;>
 .
  simp only[tP,l,j2 (R:=xt),v4,fx,fd,fq]
  try module
lemma pb(a:s)(c:xt):Z.B a (l c 1)=sR a c:=by
 apply lk <;>
 .
  simp only[sR,l,Z,q5,wu,xW.Af,xW.Aj,fq]
  try module
def tX{R:r}[L R][I C R](f:AL R R)(a:gQ R):gQ R:=⟨f a.e,f a.f,f a.x,f a.y,f a.z,f a.u,f a.v,f a.t,f a.j,f a.n⟩
lemma qI(a:s)(c:xt):a*l 1 c=tX (aQ C c) a:=by
 apply lk <;>
 . simp only[l,tX,a7,j2 (R:=xt),v4,ke (R:=C),vK,fo,fl,fz,e7,e8,fa,fk]
def vb(c:xt):AL xt xt:=AN (λa=>xW.B a c) (λa b=>xW.z9 a b c) (λq a=>xW.Ad q a c)
lemma ps(a:s)(c:xt):Z.B a (l 1 c)=tX (vb c) a:=by
 apply lk <;>
 . simp only[l,tX,vb,aV,bb,Z,q5,wu,ke (R:=C),vK,fo,fl,xW.z7,e7,e8,fa,fk]
section
variable {R:r}
def zl[L R][I C R]:NN->gQ R->gQ R
 | 0,a=>⟨a.u,0,(-4:C)•a.v,0,0,0,0,(-2:C)•a.n,0,0⟩
 | k+1,a=>⟨a.y,0,(-2:C)•a.z,0,0,0,0,((1:C)-(2:C)^(k+2))⁻¹•a.j,0,0⟩
def yL[L R][I C R]:NN->gQ R->gQ R
 | 0,y=>⟨0,0,0,(2:C)•y.t,(-2:C)•y.j,y.f,(-2:C)•y.n,0,0,0⟩
 | 1,y=>⟨0,0,0,y.e,y.x,0,0,0,0,0⟩
 | k+2,y=>⟨0,0,0,y.e,y.x,0,((1:C)-(2:C)^(k+1))⁻¹•y.u,0,0,0⟩
lemma qi[L R][I C R](f:AL R R)(k:NN)(a:gQ R):zl k (tX f a)=tX f (zl k a):=by cases k <;> apply lk <;> simp[zl,tX,eJ,eL]
lemma qk[L R][I C R](f:AL R R)(k:NN)(y:gQ R):yL k (tX f y)=tX f (yL k y):=by
 match k with
 | 0 | 1 | _+2=>apply lk <;> simp[yL,tX,eJ,eL]
lemma vl[et R][er C R](k:NN)(q:C)(a:gQ R):zl k (q•a)=q•zl k a:=by cases k <;> apply lk <;> (simp[zl];try exact ft _ _ _)
lemma uV[et R][er C R](k:NN)(q:C)(a:gQ R):yL k (q•a)=q•yL k a:=by
 match k with
 | 0 | 1 | _+2=>apply lk <;> (simp[yL];try exact ft _ _ _)
lemma tM[L R][I C R](k:NN)(a:gQ R):tP (zl k a) eC=zl k a:=by cases k <;> apply lk <;> simp[tP,zl,eC]
lemma tL[L R][I C R](k:NN)(y:gQ R):sR (yL k y) eC=yL k y:=by
 match k with
 | 0 | 1 | _+2=>apply lk <;> simp[sR,yL,eC]
lemma nv[L R][I C R](a:gQ R)(b:tP a fC=a):tP (zl 0 a) (rC 1)=a-⟨0,a.f,0,0,0,0,0,0,0,0⟩:=by
 have k:a.e=0:=by simpa[tP,fC] using (o gQ.e b).symm
 have i:a.x=0:=by simpa[tP,fC] using (o gQ.x b).symm
 have d:a.y=0:=by simpa[tP,fC] using (o gQ.y b).symm
 have c:a.z=0:=by simpa[tP,fC] using (o gQ.z b).symm
 have g:a.t=0:=by simpa[tP,fC] using (o gQ.t b).symm
 have h:a.j=0:=by simpa[tP,fC] using (o gQ.j b).symm
 apply lk <;> (simp[tP,zl,rC,uC,k,i,d,c,g,h];try module)
lemma nn[L R][I C R](k:NN)(a:gQ R)(b:tP a eC=a):tP (zl (k+1) a) (rC (k+2))+zl k (tP a (rC (k+1)))=a:=by
 have g:a.f=0:=by simpa[tP,eC] using (o gQ.f b).symm
 have c:a.u=0:=by simpa[tP,eC] using (o gQ.u b).symm
 have h:a.v=0:=by simpa[tP,eC] using (o gQ.v b).symm
 have d:a.n=0:=by simpa[tP,eC] using (o gQ.n b).symm
 cases k with
 | zero=>apply lk <;> (simp[tP,zl,rC,uC,xC,yC,g,c,h,d];try module)
 | succ k=>
  have i:(1:C)-(2:C)^(k+2)≠0:=l4 (k+2) (by omega);have e:(1:C)-(2:C)^(k+3)≠0:=l4 (k+3) (by omega);apply lk <;> (simp[tP,zl,rC,xC,yC,g,c,h,d];try module)
  .
   rw[fq,<-gl,<-fh,
    (by field_simp;ring:-((1-(2:C)^(k+2))⁻¹*(2:C)^(k+2))+(1-(2:C)^(k+2))⁻¹=1),
    fo]
  .
   rw[fq,<-gl,<-fh,
    (by field_simp;ring:-((2:C)^(k+3)*(1-(2:C)^(k+3))⁻¹)+(1-(2:C)^(k+3))⁻¹=1),
    fo]
lemma nA[L R][I C R](y:gQ R)(a:sR y fC=y):sR (yL 0 y) (rC 1)=y:=by
 have g:y.e=0:=by simpa[sR,fC] using (o gQ.e a).symm
 have f:y.x=0:=by simpa[sR,fC] using (o gQ.x a).symm
 have b:y.y=0:=by simpa[sR,fC] using (o gQ.y a).symm
 have c:y.z=0:=by simpa[sR,fC] using (o gQ.z a).symm
 have d:y.u=0:=by simpa[sR,fC] using (o gQ.u a).symm
 have h:y.v=0:=by simpa[sR,fC] using (o gQ.v a).symm
 apply lk <;> (simp[sR,yL,rC,uC,g,f,b,c,d,h];try module)
lemma od[L R][I C R](y:gQ R)(a:sR y eC=y):sR (yL 1 y) (rC 2)+yL 0 (sR y (rC 1))=y:=by
 have e:y.f=0:=by simpa[sR,eC] using (o gQ.f a).symm
 have c:y.t=0:=by simpa[sR,eC] using (o gQ.t a).symm
 have d:y.j=0:=by simpa[sR,eC] using (o gQ.j a).symm
 have b:y.n=0:=by simpa[sR,eC] using (o gQ.n a).symm
 apply lk <;> (simp[sR,yL,rC,uC,xC,yC,e,c,d,b];try module)
lemma n2[L R][I C R](y:gQ R)(a:sR y eC=y):sR (yL 2 y) (rC 3)+yL 1 (sR y (rC 2))=y-⟨0,0,0,0,0,0,y.v,0,0,0⟩:=by
 have e:y.f=0:=by simpa[sR,eC] using (o gQ.f a).symm
 have c:y.t=0:=by simpa[sR,eC] using (o gQ.t a).symm
 have d:y.j=0:=by simpa[sR,eC] using (o gQ.j a).symm
 have b:y.n=0:=by simpa[sR,eC] using (o gQ.n a).symm
 apply lk <;> (simp[sR,yL,rC,xC,yC,e,c,d,b];try module)
lemma n1[L R][I C R](k:NN)(y:gQ R)(a:sR y eC=y):sR (yL (k+3) y) (rC (k+4))+yL (k+2) (sR y (rC (k+3)))=y:=by
 have m:y.f=0:=by simpa[sR,eC] using (o gQ.f a).symm
 have e:y.t=0:=by simpa[sR,eC] using (o gQ.t a).symm
 have h:y.j=0:=by simpa[sR,eC] using (o gQ.j a).symm
 have d:y.n=0:=by simpa[sR,eC] using (o gQ.n a).symm
 have c:(1:C)-(2:C)^(k+1)≠0:=l4 (k+1) (by omega);have b:(1:C)-(2:C)^(k+2)≠0:=l4 (k+2) (by omega);apply lk <;> (simp[sR,yL,rC,xC,yC,m,e,h,d];try module)
 .
  rw[<-gl,fq,fq,<-fh,
   (by
     have i:(2:C)^(k+4)=4*(2:C)^(k+2):=(by rw[gn,gn];ring);rw[show k+2+2=k+4 by omega,show k+1+1=k+2 by omega,i];field_simp;ring :
    -(4⁻¹)*(2:C)^(k+2+2)*(1-(2:C)^(k+1+1))⁻¹+(1-(2:C)^(k+1+1))⁻¹=1),
   fo]
 .
  rw[fq,fq,<-gl,<-fh,
   (by
     have g:(2:C)^(k+3)=4*(2:C)^(k+1):=(by rw[gn,gn];ring);rw[show k+1+2=k+3 by omega,g];field_simp;ring :
    -((1-(2:C)^(k+1))⁻¹*4⁻¹*(2:C)^(k+1+2))+(1-(2:C)^(k+1))⁻¹=1),
   fo]
end
lemma vj(b:xt)(g:xW.B b eC=b):∃! a:xt,a*eC=a/\xW.H a zC=b:=by
 have A:b.f=0:=by simpa[xW,q5,sy,wu,eC] using (o gQ.f g).symm
 have k:b.t=0:=by simpa[xW,q5,sy,wu,eC] using (o gQ.t g).symm
 have q:b.j=0:=by simpa[xW,q5,sy,wu,eC] using (o gQ.j g).symm
 have K:b.n=0:=by simpa[xW,q5,sy,wu,eC] using (o gQ.n g).symm
 refine⟨⟨b.z,0,b.y,-2*b.x,b.e,0,0,b.v,-2*b.u,0⟩,⟨?_,?_⟩,?_⟩
 . apply lk <;> simp[eC,j2,v4]
 . apply lk <;> (simp[zC,xW,q5,sy,wd,A,k,q,K];try ring)
 . rintro a ⟨d,c⟩;have X:a.f=0:=(by simpa[eC,j2,v4] using (o gQ.f d).symm);have R:a.u=0:=(by simpa[eC,j2,v4] using (o gQ.u d).symm);have m:a.v=0:=(by simpa[eC,j2,v4] using (o gQ.v d).symm);have F:a.n=0:=(by simpa[eC,j2,v4] using (o gQ.n d).symm);have i:=o gQ.e c;have B:=o gQ.x c;have p:=o gQ.y c;have P:=o gQ.z c;have M:=o gQ.u c;have h:=o gQ.v c;simp[zC,xW,q5,sy,wd] at i B p P M h;apply lk <;> (simp[X,R,m,F];try linarith)
lemma t5(b:xt)(c:xW.B b fC=b):∃a:xt,a*eC=a/\xW.H a jC=b:=by
 have k:b.e=0:=by simpa[xW,q5,sy,wu,fC] using (o gQ.e c).symm
 have i:b.x=0:=by simpa[xW,q5,sy,wu,fC] using (o gQ.x c).symm
 have g:b.y=0:=by simpa[xW,q5,sy,wu,fC] using (o gQ.y c).symm
 have d:b.z=0:=by simpa[xW,q5,sy,wu,fC] using (o gQ.z c).symm
 have h:b.u=0:=by simpa[xW,q5,sy,wu,fC] using (o gQ.u c).symm
 have m:b.v=0:=by simpa[xW,q5,sy,wu,fC] using (o gQ.v c).symm
 refine⟨⟨b.j,0,0,b.t,0,0,0,b.n,b.f,0⟩,?_,?_⟩
 . apply lk <;> simp[eC,j2,v4]
 . apply lk <;> simp[jC,xW,q5,sy,wd,k,i,g,d,h,m]
lemma sz(a:xt)(c:a*eC=a)(d:xW.H a jC=0):∃b:xt,b*eC=b/\b*(xC+yC)=a:=by
 have q:a.f=0:=by simpa[eC,j2,v4] using (o gQ.f c).symm
 have p:a.u=0:=by simpa[eC,j2,v4] using (o gQ.u c).symm
 have m:a.v=0:=by simpa[eC,j2,v4] using (o gQ.v c).symm
 have i:a.n=0:=by simpa[eC,j2,v4] using (o gQ.n c).symm
 have h:=o gQ.f d;have k:=o gQ.t d;have g:=o gQ.j d;have e:=o gQ.n d;simp[jC,xW,q5,sy,wd] at h k g e;refine⟨⟨a.x,0,0,a.z,0,0,0,0,0,0⟩,?_,?_⟩
 . apply lk <;> simp[eC,j2,v4]
 . apply lk <;> (simp[xC,yC,j2,v4,q,p,m,i,h,g,e];try linarith)
lemma sB(b:xt)(a:b*eC=b)(d:b*(xC+yC)=0):∃c:xt,c*fC=c/\c*tC=b:=by
 have k:b.f=0:=by simpa[eC,j2,v4] using (o gQ.f a).symm
 have i:b.u=0:=by simpa[eC,j2,v4] using (o gQ.u a).symm
 have h:b.v=0:=by simpa[eC,j2,v4] using (o gQ.v a).symm
 have m:b.n=0:=by simpa[eC,j2,v4] using (o gQ.n a).symm
 have e:=o gQ.x d;have g:=o gQ.z d;simp[xC,yC,j2,v4] at e g;refine⟨⟨0,b.t,0,0,0,b.x,b.z,0,0,b.j⟩,?_,?_⟩
 . apply lk <;> simp[fC,j2,v4]
 . apply lk <;> (simp[tC,j2,v4,k,i,h,m,e];try linarith)
lemma vq(c:xt)(a:c*fC=c)(b:c*tC=0):c=0:=by
 have n:c.e=0:=by simpa[fC,j2,v4] using (o gQ.e a).symm
 have k:c.x=0:=by simpa[fC,j2,v4] using (o gQ.x a).symm
 have p:c.y=0:=by simpa[fC,j2,v4] using (o gQ.y a).symm
 have i:c.z=0:=by simpa[fC,j2,v4] using (o gQ.z a).symm
 have q:c.t=0:=by simpa[fC,j2,v4] using (o gQ.t a).symm
 have m:c.j=0:=by simpa[fC,j2,v4] using (o gQ.j a).symm
 have h:=o gQ.x b;have d:=o gQ.z b;have f:=o gQ.t b;have g:=o gQ.j b;simp[tC,j2,v4] at h d f g;apply lk <;> simp[n,k,p,i,q,m,h,d,f,g]
abbrev xb(i j:NN):s:=l (wY i) (wY j)
abbrev xf(i j:NN):E:=⟨xb i j,0⟩
lemma oZ(i j:NN):xb i j*xb i j=xb i j:=by rw[tW,oJ,oJ]
lemma oR(i j:NN):xf i j*xf i j=xf i j:=by apply lC;exact oZ i j;simp only[E.zZ,Z.k,Z.z4,e7]
lemma qa(i j:NN):xd (xf i j)=xf i j:=by
 apply lC
 . show xo (l (wY i) (wY j))=l (wY i) (wY j);cases i <;> cases j <;> apply lk <;> (simp[l,wY,eC,fC,xo,wF];try rfl)
 . exact eL vM
def un(e:E):ew E E where
 carrier:={x | x*e=x}
 add_mem' c d:=by show _*e=_;rw[ff,c,d]
 zero_mem':=by show(0:E)*e=0;simp
 smul_mem' a x b:=by show(a*x)*e=a*x;rw[fe,b]
section
variable {i j:NN}
lemma ij(x:un (xf i j)):x.1.b*xb i j=x.1.b/\Z.B x.1.φ (xb i j)=x.1.φ:=by have c:=x.2;refine⟨o gG.b c,?_⟩;have a:=o gG.φ c;simpa only[E.zZ,Z.k,e8] using a
lemma it(x:un (xf i j)):tP x.1.b (wY i)=x.1.b:=by
 rw[<-pu];have a:=(ij x).1
 calc
  x.1.b*l (wY i) 1=(x.1.b*xb i j)*l (wY i) 1:=by rw[a]
  _=x.1.b*(xb i j*l (wY i) 1):=fe _ _ _
  _=x.1.b*xb i j:=by rw[tW,oJ,fd]
  _=x.1.b:=a
lemma ix(x:un (xf i j)):x.1.b*l 1 (wY j)=x.1.b:=by
 have a:=(ij x).1
 calc
  x.1.b*l 1 (wY j)=(x.1.b*xb i j)*l 1 (wY j):=by rw[a]
  _=x.1.b*(xb i j*l 1 (wY j)):=fe _ _ _
  _=x.1.b*xb i j:=by rw[tW,fd,oJ]
  _=x.1.b:=a
lemma iw(x:un (xf i j)):sR x.1.φ (wY i)=x.1.φ:=by
 rw[<-pb];have a:=(ij x).2
 calc
  Z.B x.1.φ (l (wY i) 1)=Z.B (Z.B x.1.φ (xb i j)) (l (wY i) 1):=by rw[a]
  _=Z.B x.1.φ (xb i j*l (wY i) 1):=(Z.Ah _ _ _).symm
  _=Z.B x.1.φ (xb i j):=by rw[tW,oJ,fd]
  _=x.1.φ:=a
lemma ir(x:un (xf i j)):Z.B x.1.φ (l 1 (wY j))=x.1.φ:=by
 have a:=(ij x).2
 calc
  Z.B x.1.φ (l 1 (wY j))=Z.B (Z.B x.1.φ (xb i j)) (l 1 (wY j)):=by rw[a]
  _=Z.B x.1.φ (xb i j*l 1 (wY j)):=(Z.Ah _ _ _).symm
  _=Z.B x.1.φ (xb i j):=by rw[tW,fd,oJ]
  _=x.1.φ:=a
end
abbrev wQ(n:NN):={t:ev (n+1) × ev (n+1) × ev (n+1) // 5*t.1.1+t.2.1.1+t.2.2.1=n}
def xM{n:NN}(m i j:NN)(h:5*m+i+j=n):wQ n:=⟨(⟨m,by omega⟩,⟨i,by omega⟩,⟨j,by omega⟩),h⟩
section
variable {n m i j:NN}
@[simp] lemma wr(h:5*m+i+j=n):(xM m i j h).1.1.1=m:=rfl
@[simp] lemma vX(h:5*m+i+j=n):(xM m i j h).1.2.1.1=i:=rfl
@[simp] lemma wo(h:5*m+i+j=n):(xM m i j h).1.2.2.1=j:=rfl
end
lemma jB{n:NN}{a b:wQ n}(c:a.1.1.1=b.1.1.1)(hi:a.1.2.1.1=b.1.2.1.1)(d:a.1.2.2.1=b.1.2.2.1):a=b:=by apply c2;apply c5;exact dt c;apply c5;exact dt hi;exact dt d
abbrev PE(n:NN):=(t:wQ n)->un (xf t.1.2.1.1 t.1.2.2.1)
def wZ(i j:NN):E:=⟨l (rC (i+1)) (wY j),0⟩
def w9(i j:NN):E:=((-1:C)^i)•⟨l (wY i) (rC (j+1)),0⟩
def xa(a b:NN):E:=((-1:C)^(a+b))•⟨0,l (wC a) (wC b)⟩
lemma nE(i j:NN):xf (i+1) j*wZ i j=wZ i j:=by
 apply lC
 . show l (wY (i+1)) (wY j)*l (rC (i+1)) (wY j)=l (rC (i+1)) (wY j);rw[tW,qF,oJ]
 . simp[wZ,Z.k,Z.z4]
lemma nJ(i j:NN):wZ i j*xf i j=wZ i j:=by
 apply lC
 . show l (rC (i+1)) (wY j)*l (wY i) (wY j)=l (rC (i+1)) (wY j);rw[tW,qc,oJ]
 . simp[wZ,Z.k,Z.z4]
lemma nw(i j:NN):xf i (j+1)*w9 i j=w9 i j:=by
 simp only[w9,fx];congr 1;apply lC
 . show l (wY i) (wY (j+1))*l (wY i) (rC (j+1))=l (wY i) (rC (j+1));rw[tW,oJ,qF]
 . simp[Z.k,Z.z4]
lemma nN(i j:NN):w9 i j*xf i j=w9 i j:=by
 simp only[w9,fw];congr 1;apply lC
 . show l (wY i) (rC (j+1))*l (wY i) (wY j)=l (wY i) (rC (j+1));rw[tW,oJ,qc]
 . simp[Z.k,Z.z4]
lemma nM(a b:NN):xf a b*xa a b=xa a b:=by
 simp only[xa,fx];congr 1;apply lC
 . simp
 . simp only[E.zZ,Z.z4,e7,sN,p3]
lemma nL(a b:NN):xa a b*xf (a+2) (b+2)=xa a b:=by
 simp only[xa,fw];congr 1;apply lC
 . simp
 . simp only[E.zZ,Z.k,e8,tz,pV]
lemma nI(i j:NN):wZ (i+1) j*wZ i j=0:=by
 apply lC
 . show l (rC (i+2)) (wY j)*l (rC (i+1)) (wY j)=0;rw[tW,ui];apply lk <;> simp[l]
 . simp[wZ,Z.k,Z.z4]
lemma nz(i j:NN):w9 i (j+1)*w9 i j=0:=by
 simp only[w9,fw,fx]
 rw[show(⟨l (wY i) (rC (j+2)),0⟩:E)*⟨l (wY i) (rC (j+1)),0⟩=0 by
  apply lC
  . show l (wY i) (rC (j+2))*l (wY i) (rC (j+1))=0;rw[tW,ui];apply lk <;> simp[l]
  . simp[Z.k,Z.z4]]
 simp
lemma r8(i j:NN):w9 (i+1) j*wZ i j+wZ i (j+1)*w9 i j=0:=by
 simp only[wZ,w9,fx,gn,mul_neg_one,gl,neg_mul,fw];rw[neg_add_eq_zero];congr 1;apply lC
 . show l (wY (i+1)) (rC (j+1))*l (rC (i+1)) (wY j)=l (rC (i+1)) (wY (j+1))*l (wY i) (rC (j+1));rw[tW,tW,qc,qF,qF,qc]
 . simp[Z.k,Z.z4]
lemma nB(d b c a:NN):xa d b*xa c a=0:=by
 simp only[xa,fw,fx]
 rw[show(⟨0,l (wC d) (wC b)⟩:E)*⟨0,l (wC c) (wC a)⟩=0 by
  apply lC <;> simp[Z.z5,Z.z7]]
 simp
lemma l8(a:NN):xa 0 a*wZ 1 (a+2)=0:=by
 simp only[xa,wZ,fw]
 rw[show(⟨0,l (wC 0) (wC a)⟩:E)*⟨l (rC 2) (wY (a+2)),0⟩=0 by
  apply lC;simp;simp only[E.zZ,Z.z5,e8,tz,oy];apply lk <;> simp[l]]
 simp
lemma l9(a:NN):xa a 0*w9 (a+2) 1=0:=by
 simp only[xa,w9,fw,fx]
 rw[show(⟨0,l (wC a) (wC 0)⟩:E)*⟨l (wY (a+2)) (rC 2),0⟩=0 by
  apply lC;simp;simp only[E.zZ,Z.z5,e8,tz,oy];apply lk <;> simp[l]]
 simp
lemma sI(a b:NN):wZ a b*xa a b+xa (a+1) b*wZ (a+2) (b+2)=0:=by
 simp only[wZ,xa,fw,fx];have c:(-1:C)^(a+1+b)=- ((-1:C)^(a+b)):=by rw[show a+1+b=(a+b)+1 by omega,gn];ring
 rw[c,gl,<-fI,fA];congr 1;apply lC;simp;simp only[E.zZ,Z.z4,Z.z5,e7,e8,sN,tz,sT,p3,pV]
lemma rT(a b:NN):w9 a b*xa a b+xa a (b+1)*w9 (a+2) (b+2)=0:=by
 simp only[w9,xa,fw,fx,fq];have c:(-1:C)^(a+2)*(-1:C)^(a+(b+1))=- ((-1:C)^(a+b)*(-1:C)^a):=by have d:(-1:C)^(a+2)=(-1:C)^a:=(by rw[gp];norm_num);rw[d,show a+(b+1)=(a+b)+1 by omega,gn];ring
 rw[c,gl,<-fI,fA];congr 1;apply lC;simp;simp only[E.zZ,Z.z4,Z.z5,e7,e8,sN,tz,sT,p3,pV]
abbrev AK(a0 b0:r)[en a0][en b0][I E a0][I E b0]:=a0→ₗ[E]b0
def xw(n:NN):AK (PE (n+1)) (PE n):=AN (λu t=>
  let m:=t.1.1.1;let i:=t.1.2.1.1;let j:=t.1.2.2.1;let d:=t.2
  ⟨(u (xM m (i+1) j (by omega))).1*wZ i j +
   (u (xM m i (j+1) (by omega))).1*w9 i j +
   (if h:2<=i/\2<=j then (u (xM (m+1) (i-2) (j-2) (by omega))).1*xa (i-2) (j-2)
    else 0),by
    show _*xf i j=_
    rw[ff,ff,fe,nJ,fe,nN]
    congr 1
    split_ifs with h
    .
     have b:xa (i-2) (j-2)*xf i j=xa (i-2) (j-2):=by
      have hi:i=(i-2)+2:=(by omega);have c:j=(j-2)+2:=(by omega);conv_lhs=>rw[hi,c]
      exact nL (i-2) (j-2)
     rw[fe,b]
    . simp⟩) (λu v=>funext λt=>c2<|by
  dsimp only[dy,cl];split_ifs with h <;> simp only[ff,e7] <;> abel) (λa u=>funext λt=>c2<|by
  dsimp only[dz,co,dI,fv];split_ifs with h <;> simp only[fg,fe,fz])
lemma r6(n:NN)(u:PE (n+1))(t:wQ n):((xw n u) t).1=(u (xM t.1.1.1 (t.1.2.1.1+1) t.1.2.2.1 (by have:=t.2;omega))).1 *
   wZ t.1.2.1.1 t.1.2.2.1 +
 (u (xM t.1.1.1 t.1.2.1.1 (t.1.2.2.1+1) (by have:=t.2;omega))).1 *
   w9 t.1.2.1.1 t.1.2.2.1 +
 (if h:2<=t.1.2.1.1/\2<=t.1.2.2.1 then (u (xM (t.1.1.1+1) (t.1.2.1.1-2) (t.1.2.2.1-2) (by have:=t.2;omega))).1 *
    xa (t.1.2.1.1-2) (t.1.2.2.1-2)
  else 0):=rfl
lemma sq(n:NN)(u:PE (n+1))(m i j:NN)(h:5*m+i+j=n):((xw n u) (xM m i j h)).1=(u (xM m (i+1) j (by omega))).1*wZ i j+(u (xM m i (j+1) (by omega))).1*w9 i j+(if a:2<=i/\2<=j then (u (xM (m+1) (i-2) (j-2) (by omega))).1*xa (i-2) (j-2) else 0):=rfl
lemma ou(n:NN):D (xw n) (xw (n+1))=0:=by
 refine U λu=>funext λt=>c2 ?_;rcases t with ⟨⟨⟨m,hm⟩,⟨i,hi⟩,⟨j,hj⟩⟩,B⟩;dsimp only at B ⊢;have b0:(⟨(⟨m,hm⟩,⟨i,hi⟩,⟨j,hj⟩),B⟩:wQ n)=xM m i j B:=rfl;show((xw n (xw (n+1) u)) (xM m i j B)).1=0;rw[sq];have a0:((xw (n+1) u) (xM m (i+1) j (by omega))).1*wZ i j =
   (u (xM m (i+1) (j+1) (by omega))).1*(w9 (i+1) j*wZ i j) +
   (if h:2<=i+1/\2<=j then (u (xM (m+1) (i+1-2) (j-2) (by omega))).1*(xa (i+1-2) (j-2)*wZ i j)
    else 0):=by
  rw[sq,ff,ff,fe,nI,fz,e8,fe];congr 1;split_ifs with h <;> simp[fe]
 have X:((xw (n+1) u) (xM m i (j+1) (by omega))).1*w9 i j =
   (u (xM m (i+1) (j+1) (by omega))).1*(wZ i (j+1)*w9 i j) +
   (if h:2<=i/\2<=j+1 then (u (xM (m+1) (i-2) (j+1-2) (by omega))).1*(xa (i-2) (j+1-2)*w9 i j)
    else 0):=by
  rw[sq,ff,ff,fe,fe,nz,fz,e7];congr 1;split_ifs with h <;> simp[fe]
 have a3:∀h:2<=i/\2<=j,((xw (n+1) u) (xM (m+1) (i-2) (j-2) (by omega))).1*xa (i-2) (j-2) =
   (u (xM (m+1) ((i-2)+1) (j-2) (by omega))).1*(wZ (i-2) (j-2)*xa (i-2) (j-2)) +
   (u (xM (m+1) (i-2) ((j-2)+1) (by omega))).1*(w9 (i-2) (j-2)*xa (i-2) (j-2)):=by
  intro h;rw[sq,ff,ff,fe,fe]
  have g:(if h':2<=i-2/\2<=j-2 then (u (xM ((m+1)+1) (i-2-2) (j-2-2) (by omega))).1*xa (i-2-2) (j-2-2)
   else 0)*xa (i-2) (j-2)=0:=by
   split_ifs with h' <;> simp[fe,nB]
  rw[g,e7]
 rw[a0,X];have k:(u (xM m (i+1) (j+1) (by omega))).1*(w9 (i+1) j*wZ i j) +
   (u (xM m (i+1) (j+1) (by omega))).1*(wZ i (j+1)*w9 i j)=0:=by
  rw[<-fg,r8,fz]
 by_cases q:2<=i <;> by_cases x:2<=j
 .
  have A:2<=i+1/\2<=j:=⟨by omega,x⟩;have z:2<=i/\2<=j+1:=⟨q,by omega⟩;have y:2<=i/\2<=j:=⟨q,x⟩;rw[f9 A,f9 z,f9 y,a3 y];have a1:xM (n:=n+2) (m+1) (i+1-2) (j-2) (by omega) =
     xM (m+1) ((i-2)+1) (j-2) (by omega):=jB rfl (by dsimp[xM];omega) rfl
  have b3:xM (n:=n+2) (m+1) (i-2) (j+1-2) (by omega) =
     xM (m+1) (i-2) ((j-2)+1) (by omega):=jB rfl rfl (by dsimp[xM];omega)
  rw[a1,b3];have b1:xa (i+1-2) (j-2)*wZ i j+wZ (i-2) (j-2)*xa (i-2) (j-2)=0:=by have p:i=(i-2)+2:=(by omega);have v:j=(j-2)+2:=(by omega);have R:i+1-2=(i-2)+1:=(by omega);rw[R];conv_lhs=>rw[p,v];rw[fB];exact sI (i-2) (j-2)
  have Y:xa (i-2) (j+1-2)*w9 i j+w9 (i-2) (j-2)*xa (i-2) (j-2)=0:=by have p:i=(i-2)+2:=(by omega);have v:j=(j-2)+2:=(by omega);have M:j+1-2=(j-2)+1:=(by omega);rw[M];conv_lhs=>rw[p,v];rw[fB];exact rT (i-2) (j-2)
  have P:∀a b c d e f:E,(a+b)+(c+d)+(e+f)=(a+c)+(b+e)+(d+f):=λ_ _ _ _ _ _=>by abel
  rw[P,k,<-fg,b1,fz,<-fg,Y,fz,e8,e8]
 .
  have A:¬(2<=i+1/\2<=j):=(by omega);have y:¬(2<=i/\2<=j):=(by omega);rw[f8 A,f8 y,e7,e7];by_cases F:j=1
  .
   have z:2<=i/\2<=j+1:=⟨q,by omega⟩;rw[f9 z];have g:xa (i-2) (j+1-2)*w9 i j=0:=by
     rw[show j+1-2=0 by omega];conv_lhs=>rw[show i=(i-2)+2 by omega,F]
     exact l9 (i-2)
   rw[g,fz,e7];exact k
  . rw[f8 (by omega),e7];exact k
 .
  have z:¬(2<=i/\2<=j+1):=(by omega);have y:¬(2<=i/\2<=j):=(by omega);rw[f8 z,f8 y,e7,e7];by_cases K:i=1
  .
   have A:2<=i+1/\2<=j:=⟨by omega,x⟩;rw[f9 A];have g:xa (i+1-2) (j-2)*wZ i j=0:=by
     rw[show i+1-2=0 by omega];conv_lhs=>rw[show j=(j-2)+2 by omega,K]
     exact l8 (j-2)
   rw[g,fz,e7];exact k
  . rw[f8 (by omega),e7];exact k
 . rw[f8 (by omega),f8 (by omega),f8 (by omega),e7,e7,e7];exact k
def wJ(k:NN)(u v:PE k):C:=∑t:wQ k,xE (xd (u t).1*(v t).1)
lemma p9(k:NN)(v:PE k)(h:∀u:PE k,wJ k u v=0):v=0:=by
 funext t;apply c2;refine qX (v t).1 λa=>?_;let u:PE k:=λb=>
  if e:b=t then e ▸ ⟨xd a*xf t.1.2.1.1 t.1.2.2.1,by
   show(xd a*xf _ _)*xf _ _=_;rw[fe,oR]⟩ else 0
 have c:=h u;unfold wJ at c;rw[di t] at c
 . simp only[u,f9 rfl] at c;rw[tq,qa,rn,fe,pp,fe,(v t).2,pp] at c;exact c
 . intro b _ d;simp[u,f8 d]
 . intro f;exact absurd (dj t) f
def xK(k:NN):AK (PE k) (PE (k+1)):=AN (λv a=>
  let m:=a.1.1.1;let i:=a.1.2.1.1;let j:=a.1.2.2.1;let e:=a.2
  ⟨(if h:1<=i then (v (xM m (i-1) j (by omega))).1*xd (wZ (i-1) j) else 0) +
   (if h:1<=j then (v (xM m i (j-1) (by omega))).1*xd (w9 i (j-1)) else 0) +
   (if h:1<=m then (v (xM (m-1) (i+2) (j+2) (by omega))).1*xd (xa i j) else 0),by
    show _*xf i j=_;rw[ff,ff];congr 1
    .
     congr 1
     .
      split_ifs with h
      .
       have c:xd (wZ (i-1) j)*xf i j=xd (wZ (i-1) j):=by
        rw[<-qa i j,<-tq];congr 1;conv_lhs=>rw[show i=(i-1)+1 by omega]
        exact nE (i-1) j
       rw[fe,c]
      . simp
     .
      split_ifs with h
      .
       have d:xd (w9 i (j-1))*xf i j=xd (w9 i (j-1)):=by
        rw[<-qa i j,<-tq];congr 1;conv_lhs=>rw[show j=(j-1)+1 by omega]
        exact nw i (j-1)
       rw[fe,d]
      . simp
    .
     split_ifs with h
     . rw[fe,<-qa i j,<-tq,nM]
     . simp⟩) (λu v=>funext λa=>c2<|by
  dsimp only[dy,cl];split_ifs <;> simp only[ff,e7,e8] <;> abel) (λb u=>funext λa=>c2<|by
  dsimp only[dz,co,dI,fv];split_ifs <;> simp only[fg,fe,fz])
lemma tD(k:NN)(u:PE (k+1))(v:PE k):wJ k (xw k u) v=wJ (k+1) u (xK k v):=by
 have B:∀x a y:E,xE (xd (x*a)*y)=xE (xd x*(y*xd a)):=λx a y=>by rw[tq,fe,pp,<-fe,pp]
 have c:∀(p:wQ k->Prop) [DecidablePred p] (q:wQ (k+1)->Prop) [DecidablePred q]
   (i:∀t,p t->wQ (k+1)) (g:∀b,q b->wQ k) (arr:wQ k->E)
   (R:∀t e,q (i t e)) (Y:∀b d,p (g b d))
   (j:∀t e,g (i t e) (R t e)=t) (A:∀b d,i (g b d) (Y b d)=b),
   ∑t:wQ k,xE (xd (if e:p t then (u (i t e)).1*arr t else 0)*(v t).1) =
   ∑b:wQ (k+1),xE (xd (u b).1*if d:q b then (v (g b d)).1*xd (arr (g b d)) else 0):=by
  intro p _ q _ i g arr R Y j A;have hL:∀{X:r} [Fintype X] (P:X->Prop) [DecidablePred P] (f:X->C),(∀x,¬P x->f x=0)->∑x:X,f x=∑x ∈ Finset.univ.filter P,f x:=λP _ f h0=>by rw[Finset.sum_filter];exact dd rfl λx _=>by split_ifs with hx;rfl;exact h0 x hx
  rw[hL p _ (λt e=>by rw[f8 e];simp),hL q _ (λb d=>by rw[f8 d];simp)];exact Finset.sum_bij (λt e=>i t (dq.mp e).2)
   (λt e=>dq.mpr ⟨dj _,R t (dq.mp e).2⟩)
   (λF z K n h=>by have m:=(dq.mp z).2;have M:=(dq.mp n).2;rw[<-j F m,<-j K M];congr 1)
   (λb d=>⟨g b (dq.mp d).2,dq.mpr ⟨dj _,Y b (dq.mp d).2⟩,A b _⟩)
   (λt e=>by have m:=(dq.mp e).2;rw[f9 m,f9 (R t m),B,j t m])
 unfold wJ;simp only[xw,xK,aV,bb,S,ff,fg,dg];have m:=c (λ_=>True) (λb=>1<=b.1.2.1.1)
  (λt _=>xM t.1.1.1 (t.1.2.1.1+1) t.1.2.2.1 (by have:=t.2;omega))
  (λb d=>xM b.1.1.1 (b.1.2.1.1-1) b.1.2.2.1 (by have:=b.2;omega))
  (λt=>wZ t.1.2.1.1 t.1.2.2.1) (λ_ _=>by simp) (λ_ _=>trivial)
  (λ_ _=>jB rfl (by simp) rfl) (λ_ d=>jB rfl (by simp;omega) rfl)
 have M:=c (λ_=>True) (λb=>1<=b.1.2.2.1)
  (λt _=>xM t.1.1.1 t.1.2.1.1 (t.1.2.2.1+1) (by have:=t.2;omega))
  (λb d=>xM b.1.1.1 b.1.2.1.1 (b.1.2.2.1-1) (by have:=b.2;omega))
  (λt=>w9 t.1.2.1.1 t.1.2.2.1) (λ_ _=>by simp) (λ_ _=>trivial)
  (λ_ _=>jB rfl rfl (by simp)) (λ_ d=>jB rfl rfl (by simp;omega))
 have h3:=c (λt=>2<=t.1.2.1.1/\2<=t.1.2.2.1) (λb=>1<=b.1.1.1)
  (λt e=>xM (t.1.1.1+1) (t.1.2.1.1-2) (t.1.2.2.1-2) (by have:=t.2;omega))
  (λb d=>xM (b.1.1.1-1) (b.1.2.1.1+2) (b.1.2.2.1+2) (by have:=b.2;omega))
  (λt=>xa (t.1.2.1.1-2) (t.1.2.2.1-2)) (λ_ _=>by simp) (λ_ _=>by simp)
  (λ_ e=>jB (by simp) (by simp;omega) (by simp;omega))
  (λ_ d=>jB (by simp;omega) (by simp) (by simp))
 simp only[↓reduceDIte,vX,wo,d8] at m M h3;rw[m,M,h3]
lemma nT(k:NN):D (xK (k+1)) (xK k)=0:=by refine U λv=>p9 (k+2) _ λu=>?_;show wJ (k+2) u (xK (k+1) (xK k v))=0;rw[<-tD,<-tD];have a:=ap ((ou k)) u;dsimp only[ab,al] at a;rw[a];simp[wJ]
def sO:E:=⟨0,l fC fC⟩
lemma nu:xd sO=sO:=by
 apply lC
 . exact eL xo
 . show vM (l fC fC)=l fC fC;apply lk <;> (simp[l,fC,vM,vE];try rfl)
def vA:AK (PE 0) (PE 0):=AN (λu t=>⟨(u t).1*sO,by
  show((u t).1*sO)*xf t.1.2.1.1 t.1.2.2.1=(u t).1*sO;rw[fe];congr 1;have hi:t.1.2.1.1=0:=(by have:=t.2;omega);have b:t.1.2.2.1=0:=(by have:=t.2;omega);rw[hi,b];apply lC;simp[sO];simp only[sO,E.zZ,Z.k,e8,tz,wY];apply lk <;> (simp[l,fC,xW,q5,sy,wu];try rfl)⟩) (λu v=>funext λt=>c2 (ff (u t).1 (v t).1 sO)) (λa u=>funext λt=>c2 (fe a (u t).1 sO))
lemma qx(u v:PE 0):wJ 0 (vA u) v=wJ 0 u (vA v):=by unfold wJ;refine dd rfl λt _=>?_;show xE (xd ((u t).1*sO)*(v t).1)=xE (xd (u t).1*((v t).1*sO));rw[tq,nu,fe,pp,<-fe,pp]
lemma mR:D vA (xw 0)=0:=by
 refine U λu=>funext λt=>c2 ?_;have hi:t.1.2.1.1=0:=by have:=t.2;omega
 have b:t.1.2.2.1=0:=by have:=t.2;omega
 show((xw 0 u) t).1*sO=0;rw[r6];have a:¬(2<=t.1.2.1.1/\2<=t.1.2.2.1):=by omega
 rw[f8 a,e7,ff,fe,fe];have c:wZ t.1.2.1.1 t.1.2.2.1*sO=0:=by rw[hi,b];apply lC;simp[wZ,sO];show Z.H (l (rC 1) (wY 0)) (l fC fC)+Z.B 0 _=0;rw[Z.z4,e7,sN,sk];apply lk <;> simp[l]
 have d:w9 t.1.2.1.1 t.1.2.2.1*sO=0:=by rw[hi,b];simp only[w9,gq,fo];apply lC;simp[sO];show Z.H (l (wY 0) (rC 1)) (l fC fC)+Z.B 0 _=0;rw[Z.z4,e7,sN,sk];apply lk <;> simp[l]
 rw[c,d,fz,fz,e7]
lemma mV:D (xK 0) vA=0:=by refine U λv=>p9 1 _ λu=>?_;show wJ 1 u (xK 0 (vA v))=0;rw[<-tD,<-qx];have a:=ap (mR) u;dsimp only[ab,al] at a;rw[a];simp[wJ]
lemma m5{b:s}{i j:NN}(a:b*l 1 (wY j)=b):b*l (rC (i+1)) (wY j)=tP b (rC (i+1)):=by
 rw[<-pu]
 calc
  b*l (rC (i+1)) (wY j)=b*(l 1 (wY j)*l (rC (i+1)) 1):=by rw[tW,fc,fd]
  _=(b*l 1 (wY j))*l (rC (i+1)) 1:=(fe _ _ _).symm
  _=b*l (rC (i+1)) 1:=by rw[a]
lemma nm{b:s}{i j:NN}(a:tP b (wY i)=b):b*l (wY i) (rC (j+1))=tX (aQ C (rC (j+1))) b:=by
 rw[<-qI]
 calc
  b*l (wY i) (rC (j+1))=b*(l (wY i) 1*l 1 (rC (j+1))):=by rw[tW,fd,fc]
  _=(b*l (wY i) 1)*l 1 (rC (j+1)):=(fe _ _ _).symm
  _=b*l 1 (rC (j+1)):=by rw[pu,a]
lemma mM{a:s}{i j:NN}(b:Z.B a (l 1 (wY j))=a):Z.B a (l (rC (i+1)) (wY j))=sR a (rC (i+1)):=by
 rw[<-pb]
 calc
  Z.B a (l (rC (i+1)) (wY j))=Z.B a (l 1 (wY j)*l (rC (i+1)) 1):=by rw[tW,fc,fd]
  _=Z.B (Z.B a (l 1 (wY j))) (l (rC (i+1)) 1):=Z.Ah _ _ _
  _=Z.B a (l (rC (i+1)) 1):=by rw[b]
lemma mN{a:s}{i j:NN}(b:sR a (wY i)=a):Z.B a (l (wY i) (rC (j+1)))=tX (vb (rC (j+1))) a:=by
 rw[<-ps]
 calc
  Z.B a (l (wY i) (rC (j+1)))=Z.B a (l (wY i) 1*l 1 (rC (j+1))):=by rw[tW,fd,fc]
  _=Z.B (Z.B a (l (wY i) 1)) (l 1 (rC (j+1))):=Z.Ah _ _ _
  _=Z.B a (l 1 (rC (j+1))):=by rw[pb,b]
lemma o3(a:s):(tP a (rC 1)).f=0:=by simp[tP,rC,uC]
lemma mY{R:r}[L R][I C R](k:NN)(a:gQ R):(sR a (rC (k+2))).v=0:=by simp[sR,rC,xC,yC]
lemma r3(b:s):Z.H b (l fC fC)=(b.f.f)•l fC fC:=by
 apply lk
 . simp[l,Z,q5,wd,fC,xW.k]
 . show xW.H b.f ((1:C)•fC)+xW.H b.t ((0:C)•fC)+xW.H b.j ((0:C)•fC)+xW.H b.n ((0:C)•fC)=b.f.f•((1:C)•fC);simp only[fo,fl,xW.k,e7];exact t1 b.f
 . simp[l,Z,q5,wd,fC,xW.k]
 . simp[l,Z,q5,wd,fC,xW.k]
 . simp[l,Z,q5,wd,fC,xW.k]
 . simp[l,Z,q5,wd,fC,xW.k]
 . simp[l,Z,q5,wd,fC,xW.k]
 . simp[l,Z,q5,wd,fC,xW.k]
 . simp[l,Z,q5,wd,fC,xW.k]
 . simp[l,Z,q5,wd,fC,xW.k]
lemma pl(b:s):(Z.H b (l vC vC)).v.v=b.f.f:=by simp only[l,Z,q5,wd,vC,fo,fl,xW.k,e8];simp[xW,q5,sy,wd]
lemma rR(c:xt):l fC c=⟨0,c,0,0,0,0,0,0,0,0⟩:=by apply lk <;> simp[l,fC]
lemma r9(c:xt):l vC c=⟨0,0,0,0,0,0,c,0,0,0⟩:=by apply lk <;> simp[l,vC]
lemma o7(q:C)(a b:xt):l (q•a) b=q•l a b:=by apply lk <;> simp[l,fq]
lemma oq(q:C)(a b:xt):l a (q•b)=q•l a b:=by apply lk <;> (simp[l];try exact ft _ _ _)
lemma tg{b:s}{i j:NN}(a:b*l 1 (wY j)=b):zl i b*xb (i+1) j=zl i b:=by
 calc
  zl i b*l eC (wY j)=(zl i b*l eC 1)*l 1 (wY j):=by rw[fe,tW,fd,fc]
  _=zl i b*l 1 (wY j):=by rw[pu,tM]
  _=tX (aQ C (wY j)) (zl i b):=qI _ _
  _=zl i (tX (aQ C (wY j)) b):=(qi _ _ _).symm
  _=zl i (b*l 1 (wY j)):=by rw[qI]
  _=zl i b:=by rw[a]
lemma s6{a:s}{i j:NN}(b:Z.B a (l 1 (wY j))=a):Z.B (yL i a) (xb (i+1) j)=yL i a:=by
 calc
  Z.B (yL i a) (l eC (wY j))=Z.B (Z.B (yL i a) (l eC 1)) (l 1 (wY j)):=by rw[<-Z.Ah,tW,fd,fc]
  _=Z.B (yL i a) (l 1 (wY j)):=by rw[pb,tL]
  _=tX (vb (wY j)) (yL i a):=ps _ _
  _=yL i (tX (vb (wY j)) a):=(qk _ _ _).symm
  _=yL i (Z.B a (l 1 (wY j))):=by rw[ps]
  _=yL i a:=by rw[b]
lemma rv(k:NN)(u:PE k)(d2:∀m (h:5*m+0+0=k),(u (xM m 0 0 h)).1.b.f.f=0)(a1:∀m i j (h:5*m+i+j+1=k),(u (xM m (i+1) j (by omega))).1.b*l (rC (i+1)) (wY j)+((-1:C)^i)•((u (xM m i (j+1) (by omega))).1.b*l (wY i) (rC (j+1)))=0):∃v0:PE (k+1),∀t:wQ k,((xw k v0) t).1.b=(u t).1.b:=by
 let v:(c:wQ (k+1))->s:=λc=>
  let m:=c.1.1.1;let i:=c.1.2.1.1;let j:=c.1.2.2.1;let hs:=c.2
  if hi:1<=i then
   zl (i-1) (u (xM m (i-1) j (by omega))).1.b
  else if B:1<=j then
   l fC (zl (j-1) (u (xM m 0 (j-1) (by omega))).1.b.f)
  else 0
 have y:∀c:wQ (k+1),v c*xb c.1.2.1.1 c.1.2.2.1=v c:=by
  intro c;rcases c with ⟨⟨⟨m,R⟩,⟨i,hi⟩,⟨j,B⟩⟩,hs⟩;dsimp only at hs ⊢;dsimp only[v];split_ifs with e1 hj1
  . have X:xb i j=xb ((i-1)+1) j:=(by congr 1;omega);rw[X];exact tg (ix (u (xM m (i-1) j (by omega))))
  . have X:xb i j=l fC eC:=(by rw[xb,show i=0 by omega,show j=(j-1)+1 by omega];rfl);rw[X,tW,show fC*fC=fC from oJ 0];congr 1;rw[<-qf];exact tM (j-1) _
  . exact fy _
 let v0:PE (k+1):=λc=>⟨⟨v c,0⟩,by
  show(⟨v c,0⟩:E)*xf _ _=⟨v c,0⟩;apply lC;exact y c;simp[Z.k,Z.z4]⟩
 refine⟨v0,λt=>?_⟩;rcases t with ⟨⟨⟨m,R⟩,⟨i,hi⟩,⟨j,B⟩⟩,A⟩;dsimp only at A ⊢;have e0:((xw k v0) ⟨(⟨m,R⟩,⟨i,hi⟩,⟨j,B⟩),A⟩).1.b=v (xM m (i+1) j (by omega))*l (rC (i+1)) (wY j) +
   ((-1:C)^i)•(v (xM m i (j+1) (by omega))*l (wY i) (rC (j+1))):=by
  rw[r6];dsimp only[v0,wZ,w9,xa];split_ifs with h <;> simp[E.mul_b,E.smul_b]
 rw[e0]
 cases i with
 | zero=>
  have h1:v (xM m 1 j (by omega))=zl 0 (u (xM m 0 j (by omega))).1.b:=(by simp only[v,xM,le_refl,↓reduceDIte,Nat.sub_self]);have h2:v (xM m 0 (j+1) (by omega))=l fC (zl j (u (xM m 0 j (by omega))).1.b.f):=(by dsimp only[v];rw[f8 (by simp),f9 (by simp)];simp only[wr,wo,d8];exact o (λp=>l fC (zl j (u p).1.b.f)) (jB rfl rfl (by simp)));have z:xM (n:=k) m 0 j (by omega)=⟨(⟨m,R⟩,⟨0,hi⟩,⟨j,B⟩),A⟩:=jB rfl rfl rfl;rw[h1,h2,z,gq,fo];set a:=(u ⟨(⟨m,R⟩,⟨0,hi⟩,⟨j,B⟩),A⟩).1.b;have e:tP a fC=a:=it _;have g:a*l 1 (wY j)=a:=ix _;have a0:zl 0 a*l (rC 1) (wY j)=a-l fC a.f:=(by have K:zl 0 a*l 1 (wY j)=zl 0 a:=(by rw[qI,<-qi,<-qI,g]);rw[m5 K,nv a e,rR]);have Y:l fC (zl j a.f)*l (wY 0) (rC (j+1))=l fC a.f:=by
   rw[wY,tW,show fC*fC=fC from oJ 0];congr 1;rw[<-qf];have q:tP a.f (wY j)=a.f:=by rw[qf];have:=o gQ.f g;rw[qI] at this;exact this
   cases j with
   | zero=>rw[nv a.f q];have d1:a.f.f=0:=(by have:=d2 m A;rwa [show xM m 0 0 A=⟨(⟨m,R⟩,⟨0,hi⟩,⟨0,B⟩),A⟩ from jB rfl rfl rfl] at this);rw[d1];apply lk <;> simp
   | succ x=>
    have b1:tP a.f (rC (x+1))=0:=by
     have hc:=o gQ.f (a1 m 0 x (by omega));simp only[kt,gq,fo,j6] at hc;have F:((u (xM m 1 x (by omega))).1.b*l (rC 1) (wY x)).f=0:=by
      have d3:(u (xM m 1 x (by omega))).1.b*l 1 (wY x)=(u (xM m 1 x (by omega))).1.b:=
       ix (u (xM m 1 x (by omega)))
      rw[m5 (i:=0) d3,o3]
     have M:((u (xM m 0 (x+1) (by omega))).1.b*l (wY 0) (rC (x+1))).f=a.f*rC (x+1):=by
      rw[show xM m 0 (x+1) (by omega)=⟨(⟨m,R⟩,⟨0,hi⟩,⟨x+1,B⟩),A⟩ from jB rfl rfl rfl,
       nm (i:=0) e];rfl
     rw[F,e8,M,<-qf] at hc;exact hc
    have b3:=nn x a.f q;rw[b1,show zl x (0:xt)=0 by cases x <;> apply lk <;> simp[zl],e7] at b3;exact b3
  rw[a0,Y,fJ]
 | succ d=>
  have h1:v (xM m (d+2) j (by omega))=zl (d+1) (u (xM m (d+1) j (by omega))).1.b:=(by dsimp only[v];rw[f9 (by simp)];simp only[wr,vX,wo,show d+2-1=d+1 by omega];exact o (λp=>zl (d+1) (u p).1.b) (jB rfl (by simp) rfl));have h2:v (xM m (d+1) (j+1) (by omega))=zl d (u (xM m d (j+1) (by omega))).1.b:=(by dsimp only[v];rw[f9 (by simp)];simp only[wr,vX,wo,d8];exact o (λp=>zl d (u p).1.b) (jB rfl (by simp) rfl));have z:xM (n:=k) m (d+1) j (by omega)=⟨(⟨m,R⟩,⟨d+1,hi⟩,⟨j,B⟩),A⟩:=jB rfl rfl rfl;rw[h1,h2,z];set a:=(u ⟨(⟨m,R⟩,⟨d+1,hi⟩,⟨j,B⟩),A⟩).1.b;have e:tP a eC=a:=it _;have g:a*l 1 (wY j)=a:=ix _;have a0:zl (d+1) a*l (rC (d+2)) (wY j)=tP (zl (d+1) a) (rC (d+2)):=(by apply m5;rw[qI,<-qi,<-qI,g]);have Y:((-1:C)^(d+1))•(zl d (u (xM m d (j+1) (by omega))).1.b*l (wY (d+1)) (rC (j+1))) =
    zl d (tP a (rC (d+1))):=by
   have P:=a1 m d j (by omega);rw[z] at P;have b0:((-1:C)^(d+1))•((u (xM m d (j+1) (by omega))).1.b*l (wY d) (rC (j+1))) =
     tP a (rC (d+1)):=by
    rw[gn,mul_neg_one,gl,gf,fB,<-m5 g];exact P
   have a3:tP (u (xM m d (j+1) (by omega))).1.b (wY d)=(u (xM m d (j+1) (by omega))).1.b:=
    it (u (xM m d (j+1) (by omega)))
   rw[nm (i:=d+1) (tM d _),<-qi,<-vl,<-nm (i:=d) a3,b0]
  rw[a0,Y];exact nn d a e
lemma pk(k:NN)(f:PE k)(g0:∀t:wQ k,(f t).1.b=0)(e0:∀m i j (h:5*m+i+j+1=k),Z.B (f (xM m (i+1) j (by omega))).1.φ (l (rC (i+1)) (wY j))+((-1:C)^i)•Z.B (f (xM m i (j+1) (by omega))).1.φ (l (wY i) (rC (j+1)))=0):∃v1:PE (k+1),xw k v1=f:=by
 let d:(c:wQ (k+1))->s:=λc=>
  let m:=c.1.1.1;let i:=c.1.2.1.1;let j:=c.1.2.2.1;let hs:=c.2
  if f3:i=0 then 0
  else if d3:i=1 then yL 0 (f (xM m 0 j (by omega))).1.φ
  else if b3:i=2 then
   yL 1 (f (xM m 1 j (by omega))).1.φ +
   (if X:1<=j then l vC (yL (j-1) (f (xM m 2 (j-1) (by omega))).1.φ.v) else 0)
  else yL (i-1) (f (xM m (i-1) j (by omega))).1.φ
 let e:(c:wQ (k+1))->s:=λc=>
  let m:=c.1.1.1;let i:=c.1.2.1.1;let j:=c.1.2.2.1;let hs:=c.2
  if h:i=0/\j=0/\1<=m then
   ((f (xM (m-1) 2 2 (by omega))).1.φ.v.v)•l fC fC
  else 0
 have u:∀c:wQ (k+1),Z.B (d c) (xb c.1.2.1.1 c.1.2.2.1)=d c:=by
  intro c;rcases c with ⟨⟨⟨m,Y⟩,⟨i,hi⟩,⟨j,X⟩⟩,hs⟩;dsimp only at hs ⊢;dsimp only[d];split_ifs with f3 d3 b3 d2
  . exact Z.z4 _
  . have q:xb i j=xb 1 j:=(by rw[d3]);rw[q];exact s6 (ir (f (xM m 0 j (by omega))))
  .
   have q:xb i j=xb 2 j:=(by rw[b3]);rw[q,Z.z9];congr 1
   . exact s6 (ir (f (xM m 1 j (by omega))))
   .
    have f0:xb 2 j=l eC eC:=by rw[xb,show j=(j-1)+1 by omega];rfl
    rw[f0,tz,show xW.B vC eC=vC by apply lk <;> simp[vC,eC,xW,q5,sy,wu],
      <-pL,tL]
  . have q:xb i j=xb 2 j:=(by rw[b3]);rw[e7,q];exact s6 (ir (f (xM m 1 j (by omega))))
  . have q:xb i j=xb ((i-1)+1) j:=(by congr 1;omega);rw[q];exact s6 (ir (f (xM m (i-1) j (by omega))))
 have z:∀c:wQ (k+1),e c*xb c.1.2.1.1 c.1.2.2.1=e c:=by
  intro c;rcases c with ⟨⟨⟨m,Y⟩,⟨i,hi⟩,⟨j,X⟩⟩,hs⟩;dsimp only at hs ⊢;dsimp only[e];split_ifs with h
  . have q:xb i j=xb 0 0:=(by rw[h.1,h.2.1]);rw[q,fw,show l fC fC=xb 0 0 from rfl,oZ]
  . exact fy _
 let v1:PE (k+1):=λc=>⟨⟨e c,d c⟩,by
  show(⟨e c,d c⟩:E)*xf _ _=⟨e c,d c⟩;apply lC;exact z c;simp only[E.zZ,Z.k,e8];exact u c⟩
 refine⟨v1,funext λt=>c2<|lC ?_ ?_⟩
 . rcases t with ⟨⟨⟨m,Y⟩,⟨i,hi⟩,⟨j,X⟩⟩,A⟩;dsimp only at A ⊢;rw[g0,r6];have g1:e (xM m (i+1) j (by omega))=0:=(by dsimp only[e];rw[f8 (by dsimp[xM];omega)]);have f4:e (xM m i (j+1) (by omega))=0:=(by dsimp only[e];rw[f8 (by dsimp[xM];omega)]);dsimp only[v1,wZ,w9,xa];split_ifs <;> simp[g1,f4,E.mul_b,E.smul_b]
 .
  rcases t with ⟨⟨⟨m,Y⟩,⟨i,hi⟩,⟨j,X⟩⟩,A⟩;dsimp only at A ⊢;have e5:((xw k v1) ⟨(⟨m,Y⟩,⟨i,hi⟩,⟨j,X⟩),A⟩).1.φ=Z.B (d (xM m (i+1) j (by omega))) (l (rC (i+1)) (wY j)) +
    ((-1:C)^i)•Z.B (d (xM m i (j+1) (by omega))) (l (wY i) (rC (j+1))) +
    (if h:2<=i/\2<=j then ((-1:C)^((i-2)+(j-2)))•Z.H (e (xM (m+1) (i-2) (j-2) (by omega))) (l (wC (i-2)) (wC (j-2)))
     else 0):=by
   rw[r6];dsimp only[v1,wZ,w9,xa];split_ifs with h <;>
    simp[E.zZ,jo,Z.k,Z.z7]
  rw[e5];have M:∀(a:NN) (b1:5*m+(a+1)+j=k),
    let y:=(f (xM m (a+1) j b1)).1.φ
    Z.B (yL (a+1) y) (l (rC (a+2)) (wY j))=sR (yL (a+1) y) (rC (a+2)) /\
    ((-1:C)^(a+1))•Z.B (yL a (f (xM m a (j+1) (by omega))).1.φ) (l (wY (a+1)) (rC (j+1))) =
      yL a (sR y (rC (a+1))):=λa b1=>by
   set y:=(f (xM m (a+1) j b1)).1.φ;have x:Z.B y (l 1 (wY j))=y:=ir _;refine⟨mM (by rw[ps,<-qk,<-ps,x]),?_⟩;have e2:=e0 m a j (by omega);have e1:((-1:C)^(a+1))•Z.B (f (xM m a (j+1) (by omega))).1.φ (l (wY a) (rC (j+1))) =
      sR y (rC (a+1)):=by
    rw[gn,mul_neg_one,gl,gf,fB,<-mM x];exact e2
   rw[mN (i:=a+1) (tL a _),<-qk,<-uV,<-mN (i:=a) (iw (f (xM m a (j+1) (by omega)))),e1]
  have P:∀n:NN,yL n (0:xt)=0:=λn=>by match n with | 0 | 1 | _+2=>apply lk <;> simp[yL]
  rcases i with _ | _ | _ | i'
  .
   set y:=(f ⟨(⟨m,Y⟩,⟨0,hi⟩,⟨j,X⟩),A⟩).1.φ;have h1:d (xM m 1 j (by omega))=yL 0 y:=(by dsimp only[d];rw[f8 (by simp),f9 (by simp)];exact o (λp=>yL 0 (f p).1.φ) (jB rfl rfl rfl));have h2:d (xM m 0 (j+1) (by omega))=0:=by dsimp only[d];rw[f9 (by simp)]
   rw[h1,h2,f8 (by omega),Z.z4,fk,e7,e7,
    mM (by rw[ps,<-qk,<-ps,ir]),
    nA y (iw _)]
  .
   set y:=(f ⟨(⟨m,Y⟩,⟨1,hi⟩,⟨j,X⟩),A⟩).1.φ;have F:xM (n:=k) m 1 j A=⟨(⟨m,Y⟩,⟨1,hi⟩,⟨j,X⟩),A⟩:=jB rfl rfl rfl;have h1:d (xM m 2 j (by omega))=yL 1 y +
      (if d2:1<=j then l vC (yL (j-1) (f (xM m 2 (j-1) (by omega))).1.φ.v) else 0):=by
    dsimp only[d];rw[f8 (by simp),f8 (by simp),f9 (by simp)];simp only[wr,wo];rfl
   have h2:d (xM m 1 (j+1) (by omega))=yL 0 (f (xM m 0 (j+1) (by omega))).1.φ:=(by dsimp only[d];rw[f8 (by simp),f9 (by simp)];simp only[wr,wo]);rw[f8 (by omega),e7,h1,h2,Z.z9];have b0:Z.B (if d2:1<=j then l vC (yL (j-1) (f (xM m 2 (j-1) (by omega))).1.φ.v) else 0)
      (l (rC 2) (wY j))=0:=by
    split_ifs
    . rw[tz,show xW.B vC (rC 2)=0 from oy];apply lk <;> simp[l]
    . exact Z.z4 _
   obtain⟨B,a1⟩:=M 0 A;rw[F] at B a1;rw[b0,e7,B,a1];exact od y (iw _)
  .
   set y:=(f ⟨(⟨m,Y⟩,⟨2,hi⟩,⟨j,X⟩),A⟩).1.φ;have R:sR y (wY 2)=y:=iw _;have x:Z.B y (l 1 (wY j))=y:=ir _;have F:xM (n:=k) m 2 j A=⟨(⟨m,Y⟩,⟨2,hi⟩,⟨j,X⟩),A⟩:=jB rfl rfl rfl;have h1:d (xM m 3 j (by omega))=yL 2 y:=(by dsimp only[d];rw[f8 (by simp),f8 (by simp),f8 (by simp)];simp only[wr,vX,wo];exact o (λp=>yL 2 (f p).1.φ) (jB rfl rfl rfl));have h2:d (xM m 2 (j+1) (by omega)) =
      yL 1 (f (xM m 1 (j+1) (by omega))).1.φ+l vC (yL j y.v):=by
    dsimp only[d];rw[f8 (by simp),f8 (by simp),f9 (by simp),f9 (by simp)];simp only[wr,wo,d8];congr 1
   obtain⟨B,a3⟩:=M 1 A;rw[F] at B a3;have e3:((-1:C)^2)•Z.B (l vC (yL j y.v)) (l (wY 2) (rC (j+1)))=l vC (sR (yL j y.v) (rC (j+1))):=by
    rw[show(-1:C)^2=1 by norm_num,fo,wY,tz,
      show xW.B vC eC=vC by apply lk <;> simp[vC,eC,xW,q5,sy,wu],pL]
   have g:sR y.v (wY j)=y.v:=(by rw[pL];have:=o gQ.v x;rw[ps] at this;exact this);have a0:∀K:NN,j=K+1->sR y.v (rC (K+1))=0:=λK g2=>by
    have hc:=o gQ.v (e0 m 2 K (by omega));simp only[kM,kr,j9] at hc;have h3:(Z.B (f (xM m (2+1) K (by omega))).1.φ (l (rC (2+1)) (wY K))).v=0:=(by have e4:Z.B (f (xM m (2+1) K (by omega))).1.φ (l 1 (wY K))=_:=ir _;rw[mM e4,mY 1]);have h4:(Z.B (f (xM m 2 (K+1) (by omega))).1.φ (l (wY 2) (rC (K+1)))).v=xW.B y.v (rC (K+1)):=by
      rw[show xM (n:=k) m 2 (K+1) (by omega)=⟨(⟨m,Y⟩,⟨2,hi⟩,⟨j,X⟩),A⟩ from jB rfl rfl (by simp;omega),
       mN R];rfl
    rw[h3,e8,show(-1:C)^2=1 by norm_num,fo,h4,<-pL] at hc;exact hc
   rw[h1,h2,Z.z9,fj,B,<-fD,a3,n2 y R,e3,<-r9];rcases j with _ | _ | _ | K
   . rw[f8 (by omega),e7,nA y.v g,fJ]
   . have f1:=od y.v g;rw[a0 0 rfl,P,e7] at f1;rw[f8 (by omega),e7,f1,fJ]
   .
    have yT:=n2 y.v g;rw[a0 1 rfl,P,e7] at yT;rw[f9 ⟨le_refl 2,le_refl 2⟩,yT];have e6:((-1:C)^(2-2+(2-2)))•Z.H (e (xM (m+1) 0 0 (by omega))) (l (wC 0) (wC 0)) =
       l vC ⟨0,0,0,0,0,0,y.v.v,0,0,0⟩:=by
      have hv:e (xM (m+1) 0 0 (by omega))=y.v.v•l fC fC:=(by dsimp only[e];rw[f9 (by simp)];simp only[wr];exact o (λp=>(f p).1.φ.v.v•l fC fC) (jB (by simp) rfl rfl));rw[hv,show(2-2+(2-2):NN)=0 by rfl,gq,fo,Z.Ac,sN];show y.v.v•l (xW.H (wY 0) (wC 0)) (xW.H (wY 0) (wC 0))=_;rw[p3 0,wC,<-oq];congr 1;apply lk <;> simp[vC]
    rw[e6,fD,show l vC (y.v-⟨0,0,0,0,0,0,y.v.v,0,0,0⟩)+l vC ⟨0,0,0,0,0,0,y.v.v,0,0,0⟩=l vC y.v by
      apply lk <;> simp[l,vC],fJ]
   . have f2:e (xM (m+1) 0 (K+3-2) (by omega))=0:=(by dsimp only[e];rw[f8 (by simp)]);have y1:=n1 K y.v g;rw[a0 (K+2) rfl,P,e7] at y1;rw[f9 ⟨le_refl 2,by omega⟩,f2,Z.z5,fk,e7,y1,fJ]
  .
   set y:=(f ⟨(⟨m,Y⟩,⟨i'+3,hi⟩,⟨j,X⟩),A⟩).1.φ;have F:xM (n:=k) m (i'+3) j A=⟨(⟨m,Y⟩,⟨i'+3,hi⟩,⟨j,X⟩),A⟩:=jB rfl rfl rfl;have h1:d (xM m (i'+4) j (by omega))=yL (i'+3) y:=(by dsimp only[d];rw[f8 (by simp),f8 (by simp),f8 (by simp)];simp only[wr,vX,wo,show i'+4-1=i'+3 by omega];exact o (λp=>yL (i'+3) (f p).1.φ) (jB rfl (by simp) rfl));have h2:d (xM m (i'+3) (j+1) (by omega))=yL (i'+2) (f (xM m (i'+2) (j+1) (by omega))).1.φ:=(by dsimp only[d];rw[f8 (by simp),f8 (by simp),f8 (by simp)];simp only[wr,vX,wo,show i'+3-1=i'+2 by omega];exact o (λp=>yL (i'+2) (f p).1.φ) (jB rfl (by simp) rfl));have d1:(if h:2<=i'+3/\2<=j then ((-1:C)^((i'+3-2)+(j-2)))•Z.H (e (xM (m+1) (i'+3-2) (j-2) (by omega))) (l (wC (i'+3-2)) (wC (j-2))) else 0)=0:=by
    split_ifs
    . rw[show e (xM (m+1) (i'+3-2) (j-2) (by omega))=0 by dsimp only[e];rw[f8 (by simp)],Z.z5,fk]
    . rfl
   obtain⟨B,a1⟩:=M (i'+2) A;rw[F] at B a1;rw[h1,h2,d1,e7,B,a1];exact n1 i' y (iw _)
lemma n6(u:PE 0)(k:vA u=0):∃v:PE 1,xw 0 v=u:=by
 have j:∀m (h:5*m+0+0=0),(u (xM m 0 0 h)).1.b.f.f=0:=by intro m h;have a:=o (λx=>(x (xM m 0 0 h)).1.φ) k;change(Z.H (u (xM m 0 0 h)).1.b (l fC fC)+Z.B _ 0)=0 at a;rw[Z.z7,e7,r3] at a;have:=o (λb:s=>b.f.f) a;simpa[l,fC] using this
 obtain⟨i,g⟩:=rv 0 u j (λ_ _ _ h=>by omega);let d:=u-xw 0 i;have c:∀t:wQ 0,(d t).1.b=0:=λt=>by show(u t).1.b-((xw 0 i) t).1.b=0;rw[g t,e9]
 obtain⟨n,e⟩:=pk 0 d c (λ_ _ _ h=>by omega);exact⟨i+n,by rw[S,e];simp[d]⟩
lemma rV(n:NN)(u:PE (n+1))(X:xw n u=0):∃v:PE (n+2),xw (n+1) v=u:=by
 have a0:∀m (h:5*m+0+0=n+1),(u (xM m 0 0 h)).1.b.f.f=0:=by
  intro m h;have a3:1<=m:=(by omega);have a:=o (λx=>(x (xM (m-1) 2 2 (by omega))).1.φ.v.v) X;rw[r6] at a;have y:2<=(xM (n:=n) (m-1) 2 2 (by omega)).1.2.1.1 /\
    2<=(xM (n:=n) (m-1) 2 2 (by omega)).1.2.2.1:=⟨le_refl 2,le_refl 2⟩
  rw[f9 y] at a
  change(((u (xM (m-1) 3 2 (by omega))).1*wZ 2 2 +
    (u (xM (m-1) 2 3 (by omega))).1*w9 2 2 +
    (u (xM ((m-1)+1) 0 0 (by omega))).1*xa 0 0).φ.v.v)=0 at a
  simp only[wZ,w9,xa,E.zZ,E.smul_b,jo,gG.add_φ,kM,kr,Z.k,Z.z7,e8,e7,Z.Ae,Z.Af,gq,fo] at a;have Y:(Z.B (u (xM (m-1) 3 2 (by omega))).1.φ (l (rC 3) (wY 2))).v=0:=by
   have K:Z.B (u (xM (m-1) 3 2 (by omega))).1.φ (l 1 (wY 2)) =
     (u (xM (m-1) 3 2 (by omega))).1.φ:=ir (u (xM (m-1) 3 2 (by omega)))
   rw[mM (i:=2) K,mY 1]
  have R:(Z.B (u (xM (m-1) 2 3 (by omega))).1.φ (l (wY 2) (rC 3))).v.v=0:=by
   have A:sR (u (xM (m-1) 2 3 (by omega))).1.φ (wY 2) =
     (u (xM (m-1) 2 3 (by omega))).1.φ:=iw (u (xM (m-1) 2 3 (by omega)))
   rw[mN (i:=2) A];show(xW.B _ (rC 3)).v=0;rw[<-pL,mY 1]
  rw[show(2+1:NN)=3 from rfl] at a;rw[Y,R] at a;simp only[j9,e8,fk,e7,wC,pl] at a
  rw[show xM (n:=n+1) ((m-1)+1) 0 0 (by omega)=xM m 0 0 h from
   jB (by simp;omega) rfl rfl] at a
  exact a
 have k:∀m i j (h:5*m+i+j+1=n+1),(u (xM m (i+1) j (by omega))).1.b*l (rC (i+1)) (wY j) +
   ((-1:C)^i)•((u (xM m i (j+1) (by omega))).1.b*l (wY i) (rC (j+1)))=0:=by
  intro m i j h;have F:=o (λx=>(x (xM m i j (by omega))).1.b) X;rw[r6] at F
  change(((u (xM m (i+1) j (by omega))).1*wZ i j +
    (u (xM m i (j+1) (by omega))).1*w9 i j +
    (if q:2<=i/\2<=j then (u (xM (m+1) (i-2) (j-2) (by omega))).1*xa (i-2) (j-2) else 0)).b)=0 at F
  have z:(if q:2<=i/\2<=j then (u (xM (m+1) (i-2) (j-2) (by omega))).1*xa (i-2) (j-2) else 0).b=0:=(by split_ifs with q <;> simp[xa,E.mul_b,E.smul_b]);rw[gG.add_b,gG.add_b,z,e7] at F;simpa only[wZ,w9,E.mul_b,E.smul_b,fx] using F
 obtain⟨B,P⟩:=rv (n+1) u a0 k;let d:=u-xw (n+1) B;have a1:xw n d=0:=by rw[eO,X,show xw n (xw (n+1) B)=0 from ap ((ou n)) B,fa]
 have p:∀t:wQ (n+1),(d t).1.b=0:=λt=>by show(u t).1.b-((xw (n+1) B) t).1.b=0;rw[P t,e9]
 have c:∀m i j (h:5*m+i+j+1=n+1),Z.B (d (xM m (i+1) j (by omega))).1.φ (l (rC (i+1)) (wY j)) +
   ((-1:C)^i)•Z.B (d (xM m i (j+1) (by omega))).1.φ (l (wY i) (rC (j+1)))=0:=by
  intro m i j h;have e:=o (λx=>(x (xM m i j (by omega))).1.φ) a1;rw[r6] at e
  change(((d (xM m (i+1) j (by omega))).1*wZ i j +
    (d (xM m i (j+1) (by omega))).1*w9 i j +
    (if q:2<=i/\2<=j then (d (xM (m+1) (i-2) (j-2) (by omega))).1*xa (i-2) (j-2) else 0)).φ)=0 at e
  have g:(if q:2<=i/\2<=j then (d (xM (m+1) (i-2) (j-2) (by omega))).1*xa (i-2) (j-2) else 0).φ=0:=by
   split_ifs with q
   . simp only[xa,E.zZ,E.smul_b,jo,p,Z.z5,fk,Z.z7,e7]
   . rfl
  rw[gG.add_φ,gG.add_φ,g,e7] at e;simpa only[wZ,w9,E.zZ,E.smul_b,jo,fk,Z.k,e8,Z.Af] using e
 obtain⟨v1,M⟩:=pk (n+1) d p c;exact⟨B+v1,by rw[S,M];simp[d]⟩
lemma po(v:PE 0)(hv:xK 0 v=0):∃u:PE 0,vA u=v:=by
 let d:wQ 0:=xM 0 0 0 rfl;have j:∀t:wQ 0,t=d:=λt=>jB (by have:=t.2;omega)
  (by have:=t.2;omega) (by have:=t.2;omega)
 let e:PE 0:=λt=>⟨xf 0 0,by
  have hi:t.1.2.1.1=0:=(by have:=t.2;omega);have Y:t.1.2.2.1=0:=(by have:=t.2;omega);show xf 0 0*xf t.1.2.1.1 t.1.2.2.1=xf 0 0;rw[hi,Y,oR]⟩
 let c:C:=(v d).1.φ.f.f;refine⟨c•e,fA.mp<|p9 0 (vA (c•e)-v) λu=>?_⟩;have B:∀g i:PE 0,wJ 0 u (g-i)=wJ 0 u g-wJ 0 u i:=λg i=>by unfold wJ;simp only[dA,cm,gh,eO,dh]
 rw[B,fA];let a:C:=(u d).1.b.f.f;let F:PE 0:=u-a•e;have R:vA F=0:=by funext t;apply c2;rw[j t];show(u d-a•e d).1*sO=0;apply lC;simp[sO];show Z.H (u d-a•e d).1.b (l fC fC)+Z.B _ 0=0;rw[Z.z7,e7,r3];have m:(u d-a•e d).1.b.f.f=0:=(by rw[cm,cp,kC,E.smul_b];simp[a,e,l,wY,fC]);rw[m,fl]
 obtain⟨z,X⟩:=n6 F R;have p:wJ 0 F v=0:=by rw[<-X,tD,hv];simp[wJ]
 have k:∀x y:PE 0,wJ 0 (x-y) v=wJ 0 x v-wJ 0 y v:=λx y=>by unfold wJ;simp only[dA,cm,eO,gi,dh]
 have M:wJ 0 u v=a*wJ 0 e v:=by have K:=p;unfold F at K;rw[k,fA] at K;rw[K];unfold wJ;rw[dn];refine dd rfl λt _=>?_;show xE (xd (a•e t).1*(v t).1)=a*xE (xd (e t).1*(v t).1);rw[cp,xd.map_smul,fw,xE.map_smul,fv]
 have A:wJ 0 e v=c:=by
  unfold wJ;rw[di d]
  . simp only[e,qa];show Z.As (Z.H (l fC fC) (v d).1.φ+Z.B 0 _) 1=(v d).1.φ.f.f;rw[Z.z4,e7,Z.An,fc];simp[Z,xW,q5,sy,wf,l,fC]
  . intro t _ n;exact absurd (j t) n
  . intro h;exact absurd (dj d) h
 have q:wJ 0 u (vA (c•e))=a*c:=by
  unfold wJ;rw[di d]
  . show xE (xd (u d).1*((c•xf 0 0)*sO))=a*c;rw[fw,fx,xE.map_smul,fv,fE c];congr 1;have h1:xf 0 0*sO=sO:=(by apply lC;simp[sO];show Z.H (l fC fC) (l fC fC)+Z.B 0 _=l fC fC;rw[Z.z4,e7,sN,t1];simp[fC]);rw[h1];show Z.As (Z.H (xo (u d).1.b) (l fC fC)+Z.B _ 0) 1=(u d).1.b.f.f;rw[Z.z7,e7,r3,Z.Aq];have m:(xo (u d).1.b).f.f=(u d).1.b.f.f:=rfl;have P:Z.As (l fC fC) 1=1:=(by simp[Z,xW,q5,sy,wf,l,fC,ke,vK]);rw[m,P,fd]
  . intro t _ n;exact absurd (j t) n
  . intro h;exact absurd (dj d) h
 rw[M,A,q]
lemma ov(k:NN)(m:AL (PE k) C):∃a:PE k,∀u:PE k,wJ k u a=m u:=by
 have:cK C (PE k):=by
  let e:AL (PE k) (wQ k->E):=AN (λu t=>(u t).1) (λ_ _=>rfl) (λ_ _=>rfl)
  have c:c8 e:=λu v h=>funext λt=>c2 (ez h t);exact cK.of_injective e c
 let b:AL (PE k) (cS C (PE k)):=
  AN (λa=>
    AN (λu=>wJ k u a) (λn p=>by unfold wJ;simp only[dy,cl,S,ff,dg]) (λq u=>by
      unfold wJ;simp only[dz,dI,fv];rw[dn];refine dd rfl λt _=>?_;have i:xd (q•u t).1*(a t).1=q•(xd (u t).1*(a t).1):=by rw[cp,xd.map_smul,fw]
      rw[i,xE.map_smul,fv])) (λd f=>U λu=>by show wJ k u (d+f)=wJ k u d+wJ k u f;unfold wJ;simp only[dy,cl,fg,S,dg]) (λq a=>U λu=>by
    show wJ k u (q•a)=q*wJ k u a;unfold wJ;rw[dn];refine dd rfl λt _=>?_;have i:xd (u t).1*(q•a t).1=q•(xd (u t).1*(a t).1):=by rw[cp,fx]
    exact(by rw[i,xE.map_smul,fv] :
     xE (xd (u t).1*(q•a t).1)=q*xE (xd (u t).1*(a t).1)))
 have c:c8 b:=by rw[fY];intro a j;exact p9 k a λu=>ap (j) u
 have g:c9 b:=(a6 Subspace.dual_finrank_eq.symm).mp c;obtain⟨a,j⟩:=g m;exact⟨a,λu=>ap (j) u⟩
lemma rH(k:NN)(v:PE (k+1))(P:xK (k+1) v=0):∃a:PE k,xK k a=v:=by
 let m:AL (PE (k+1)) C:=
  AN (λu=>wJ (k+1) u v) (λB K=>by unfold wJ;simp only[dy,cl,S,ff,dg]) (λq u=>by
    unfold wJ;simp only[dz,dI,fv];rw[dn];refine dd rfl λt _=>?_;have n:xd (q•u t).1*(v t).1=q•(xd (u t).1*(v t).1):=by rw[cp,xd.map_smul,fw]
    rw[n,xE.map_smul,fv])
 let e:AL (PE (k+1)) (PE k):=(aZ C (xw k));have f:ad e<=ad m:=by intro u F;rw[aM] at F ⊢;obtain⟨z,M⟩:=rV k u F;show wJ (k+1) u v=0;rw[<-M,tD,P];simp[wJ]
 let g:AL (ac e) C:=
  AN (λy=>m (cG y.2)) (λd c=>by
    have A:=cH d.2;have R:=cH c.2;have j:=cH (d+c).2;have b:cG (d+c).2-(cG d.2+cG c.2) ∈
      ad e:=by
     rw[aM,eO,S,j,A,R,cl,e9]
    have:=f b;rw[aM,eO,S,fA] at this;exact this) (λq y=>by
    have A:=cH y.2;have n:=cH (q•y).2;have b:cG (q•y).2-q•cG y.2 ∈ ad e:=(by rw[aM,eO,eJ,n,A,co,e9]);have:=f b;rw[aM,eO,eJ,fA] at this
    exact this)
 obtain⟨p,x⟩:=LinearMap.exists_extend g;obtain⟨a,X⟩:=ov k p;refine⟨a,fA.mp<|p9 (k+1) (xK k a-v) λu=>?_⟩;have i:wJ (k+1) u (xK k a-v)=wJ (k+1) u (xK k a)-wJ (k+1) u v:=by unfold wJ;simp only[dA,cm,gh,eO,dh]
 rw[i,fA,<-tD,X];have h:p (e u)=g ⟨e u,⟨u,rfl⟩⟩:=ap (x) ⟨e u,⟨u,rfl⟩⟩;show p (e u)=m u;rw[h];dsimp only[g,aV,bb];have b:cG (⟨u,rfl⟩:e u ∈ ac e)-u ∈ ad e:=by rw[aM,eO,cH (⟨u,rfl⟩:e u ∈ ac e),e9]
 exact fA.mp (by simpa[aM,eO] using f b)
def yc:E →ₐ[C] C where
 toFun x:=x.b.f.f
 map_one':=rfl
 map_mul' _ _:=rfl
 map_zero':=rfl
 map_add' _ _:=rfl
 commutes' _:=rfl
@[simp] lemma tb(x:E):yc x=x.b.f.f:=rfl
lemma sh(i j:NN):yc (xf i j)=if i=0/\j=0 then 1 else 0:=by cases i <;> cases j <;> simp[xf,xb,l,wY,eC,fC]
lemma sc(i j:NN):yc (wZ i j)=0:=by rcases i with _ | _ | i' <;> simp[wZ,l,rC,uC,xC,yC]
lemma r1(i j:NN):yc (w9 i j)=0:=by rcases j with _ | _ | j' <;> simp[w9,l,rC,uC,xC,yC]
lemma r5(i j:NN):yc (xa i j)=0:=by simp[xa]
lemma o4:yc sO=0:=rfl
lemma qZ(a b:xt):xo (l a b)=l (wF a) (wF b):=by apply lk <;> (apply lk <;> simp only[xo,l,wF,aV,bb,jZ,kl,kb,j7,km,kd,kr,ko,j3,j4,fv] <;> ring)
lemma qL(a b:xt):vM (l a b)=l (vE a) (vE b):=by apply lk <;> (apply lk <;> simp only[vM,l,vE,aV,bb,jZ,kl,kb,j7,km,kd,kr,ko,j3,j4,fv] <;> ring)
lemma m2(i j:NN):yc (xd (xa i j))=0:=by simp[xd,xa]
lemma sp(c:C)(a:c≠0)(x:E):yc (w1 c a x)=yc x:=rfl
structure gJ where val:C
lemma lx{a b:gJ}(h:a.1=b.1):a=b:=by cases a;cases b;congr
instance:L gJ:=dX ⟨gJ.val,gJ.mk,λ_=>rfl,λ_=>rfl⟩
instance:I C gJ where
 smul q a:=⟨q*a.1⟩
 one_smul _:=lx (fc _)
 mul_smul _ _ _:=lx (fe _ _ _)
 smul_zero _:=lx (fz _)
 smul_add _ _ _:=lx (fg _ _ _)
 add_smul _ _ _:=lx (ff _ _ _)
 zero_smul _:=lx (fy _)
instance:I E gJ where
 smul x a:=⟨yc x*a.1⟩
 one_smul _:=lx (fc _)
 mul_smul x y a:=lx (by show yc (x*y)*a.1=yc x*(yc y*a.1);rw[eT,fe])
 smul_zero _:=lx (fz _)
 smul_add _ _ _:=lx (fg _ _ _)
 add_smul x y a:=lx (by show yc (x+y)*a.1=yc x*a.1+yc y*a.1;rw[S,ff])
 zero_smul _:=lx (fy _)
instance:ep C E gJ where
 smul_assoc q x a:=lx (by
  show yc (q•x)*a.1=q*(yc x*a.1);rw[eJ,fv,fe])
def zA:AK (PE 0) gJ:=AN (λu=>⟨yc (u (xM 0 0 0 rfl)).1⟩) (λ_ _=>rfl) (λ_ _=>rfl)
def xV(m:NN):PE (5*m):=λt=>
 if h:t=xM m 0 0 (by omega) then
  h ▸ ⟨xf 0 0,by show xf 0 0*xf 0 0=xf 0 0;exact oR 0 0⟩
 else 0
lemma vx:zA (xV 0)=⟨1⟩:=by apply lx;show yc (xV 0 (xM 0 0 0 rfl)).1=1;simp[xV,xf,xb,l,wY,fC]
lemma wj:c9 zA:=λa=>
 ⟨a.1•xV 0,lx<|by
  show yc ((a.1•xV 0) (xM 0 0 0 rfl)).1=a.1;rw[dz,cp,eJ,fv];simp[xV,xf,xb,l,wY,fC]⟩
lemma me(u:PE 0):zA u=0↔vA u=0:=by
 let a:wQ 0:=xM 0 0 0 rfl;have c:∀t:wQ 0,t=a:=λt=>jB (by have:=t.2;omega)
  (by have:=t.2;omega) (by have:=t.2;omega)
 constructor
 .
  intro h;funext t;apply c2;rw[c t];apply lC
  . simp[vA,sO]
  . show Z.H (u a).1.b (l fC fC)+Z.B _ 0=0;rw[Z.z7,e7,r3];have e:(u a).1.b.f.f=0:=o gJ.val h;rw[e,fl]
 . intro h;apply lx;have d:=o (λv:PE 0=>(v a).1.φ.f.f) h;change(Z.H (u a).1.b (l fC fC)+Z.B _ 0).f.f=0 at d;rw[Z.z7,e7,r3] at d;show(u a).1.b.f.f=0;simpa[l,fC] using d
lemma ms(u:PE 0):zA u=0↔∃v:PE 1,xw 0 v=u:=by rw[me];exact⟨n6 u,λ⟨v,a⟩=>by rw[<-a];exact ap (mR) v⟩
lemma mF(n:NN)(f:AK (PE n) gJ)(u:PE n):f u=∑t:wQ n,if t.1.2.1.1=0/\t.1.2.2.1=0 then (yc (u t).1)•f (λa=>if c:a=t then c ▸ ⟨xf t.1.2.1.1 t.1.2.2.1,oR _ _⟩ else 0) else 0:=by
 let b:∀t:wQ n,PE n:=λt a=>
  if c:a=t then c ▸ ⟨xf t.1.2.1.1 t.1.2.2.1,oR _ _⟩ else 0
 have j:u=∑t:wQ n,(u t).1•b t:=by
  funext a;apply c2;rw[df,AddSubmonoidClass.coe_finsetSum,di a]
  . simp only[b,dz,co,fv];exact(u a).2.symm
  . intro t _ i;simp[b,f8 (Ne.symm i)]
  . intro c;exact absurd (dj a) c
 conv_lhs=>rw[j]
 rw[eV];refine dd rfl λt _=>?_;rw[eJ];have g:xf t.1.2.1.1 t.1.2.2.1•b t=b t:=by
  funext a;apply c2;dsimp only[b,dz];split_ifs with c
  . subst c;simp[oR]
  . simp
 have d:xf t.1.2.1.1 t.1.2.2.1•f (b t)=f (b t):=by rw[<-eJ,g]
 split_ifs with h
 . apply lx;rfl
 . have e:f (b t)=0:=(by rw[<-d];apply lx;show yc (xf t.1.2.1.1 t.1.2.2.1)*(f (b t)).1=0;rw[sh,gc h,fy]);rw[e,fk]
lemma lJ(n:NN)(b:¬5 ∣ n)(a:AK (PE n) gJ):a=0:=by
 refine U λu=>?_;rw[mF];refine de λt _=>?_;split_ifs with h
 . exfalso;exact b ⟨t.1.1.1,by have:=t.2;omega⟩
 . rfl
lemma lW(m:NN)(b:AK (PE (5*m)) gJ)(u:PE (5*m)):b u=(yc (u (xM m 0 0 (by omega))).1)•b (xV m):=by
 rw[mF,di (xM m 0 0 (by omega))]
 . rw[if_pos ⟨rfl,rfl⟩];congr 1
 .
  intro t _ a;split_ifs with h
  . exfalso;apply a;exact jB (by have:=t.2;simp[xM];omega) h.1 h.2
  . rfl
 . intro h;exact absurd (dj _) h
def sw(m:NN):AK (PE (5*m)) gJ:=AN (λu=>⟨yc (u (xM m 0 0 (by omega))).1⟩) (λ_ _=>rfl) (λ_ _=>rfl)
lemma ns(m:NN):sw m (xV m)=⟨1⟩:=by apply lx;show yc (xV m (xM m 0 0 (by omega))).1=1;simp[xV,xf,xb,l,wY,fC]
lemma lZ(n:NN)(a:AK (PE n) gJ):D a (xw n)=0:=by
 refine U λu=>?_;show a (xw n u)=0;rw[mF];refine de λt _=>?_;split_ifs with h
 .
  have b:yc ((xw n u) t).1=0:=by
   rw[r6,S,S,eT,eT,sc,r1,fz,fz,e8,e8];split_ifs with c
   . rw[eT,r5,fz]
   . exact eL yc
  rw[b,fl]
 . rfl
lemma lR(a:AK (PE 0) gJ):D a vA=0:=by
 refine U λu=>?_;show a (vA u)=0;rw[mF];refine de λt _=>?_;split_ifs with h
 . have b:yc ((vA u) t).1=0:=(by show yc ((u t).1*sO)=0;rw[eT,o4,fz]);rw[b,fl]
 . rfl
lemma lX(n:NN)(a:AK (PE (n+1)) gJ):D a (xK n)=0:=by
 refine U λu=>?_;show a (xK n u)=0;rw[mF];refine de λt _=>?_;split_ifs with h
 .
  have b:yc ((xK n u) t).1=0:=by
   show yc ((if _:1<=t.1.2.1.1 then _ else 0)+(if _:1<=t.1.2.2.1 then _ else 0)+(if _:1<=t.1.1.1 then _ else 0))=0;rw[f8 (by omega),f8 (by omega),e8,e8];split_ifs with c
   . rw[eT,m2,fz]
   . exact eL yc
  rw[b,fl]
 . rfl
lemma q8(a b:xt):wU (l a b)=l a (wK b):=by apply lk <;> simp only[wU,dL,dZ,l,eJ]
lemma mD(j:NN):wK (wF (wY j))=wF (wY j):=by cases j <;> apply lk <;> simp[wK,wF,wY,eC,fC]
lemma mC:wK (wF (rC 1))=wF (rC 1):=by apply lk <;> simp[wK,wF,rC,uC]
lemma mH(k:NN):wK (wF (rC (k+2)))=-wF (rC (k+2)):=by cases k <;> apply lk <;> simp[wK,wF,rC,xC,yC]
lemma mi:wK (vE (wC 0))=-vE (wC 0):=by apply lk <;> simp[wK,vE,wC,vC]
lemma mj(k:NN):wK (vE (wC (k+1)))=vE (wC (k+1)):=by apply lk <;> simp[wK,vE,wC,zC]
section
variable (c:C)(a:c≠0)
lemma qb(i j:NN):w1 c a (xf i j)=xf i j:=by
 apply lC
 . show wU (l (wY i) (wY j))=l (wY i) (wY j);rw[q8,qJ]
 . show c•wU 0=0;rw[eL,fk]
lemma qq(i j:NN):w1 c a (wZ i j)=wZ i j:=by
 apply lC
 . show wU (l (rC (i+1)) (wY j))=l (rC (i+1)) (wY j);rw[q8,qJ]
 . show c•wU 0=0;rw[eL,fk]
lemma p7(i j:NN):w1 c a (w9 i j)=-w9 i j:=by
 unfold w9;rw[eJ,<-gm];congr 1;apply lC
 . show wU (l (wY i) (rC (j+1)))=-l (wY i) (rC (j+1));rw[q8,tR];apply lk <;> simp[l]
 . show c•wU 0=-0;rw[eL,fk,fF]
lemma qp(i j:NN):w1 c a (xa i j)=c•xa i j:=by
 unfold xa;rw[eJ,ft];congr 1;apply lC
 . show wU 0=c•(0:s);rw[eL,fk]
 . show c•wU (l (wC i) (wC j))=c•l (wC i) (wC j);rw[q8,uz]
lemma nt:w1 c a sO=c•sO:=by
 apply lC
 . show wU 0=c•(0:s);rw[eL,fk]
 . show c•wU (l fC fC)=c•l fC fC;rw[q8,show wK fC=fC from qJ 0]
lemma mI(i j:NN):w1 c a (xd (wZ i j))=xd (wZ i j):=by
 apply lC
 . show wU (xo (l (rC (i+1)) (wY j)))=xo (l (rC (i+1)) (wY j));rw[qZ,q8,mD]
 . show c•wU (vM 0)=vM 0;rw[eL,eL,fk]
lemma lV(i:NN):w1 c a (xd (w9 i 0))=xd (w9 i 0):=by
 unfold w9;rw[eJ,eJ];congr 1;apply lC
 . show wU (xo (l (wY i) (rC 1)))=xo (l (wY i) (rC 1));rw[qZ,q8,mC]
 . show c•wU (vM 0)=vM 0;rw[eL,eL,fk]
lemma l0(i j:NN):w1 c a (xd (w9 i (j+1)))=-xd (w9 i (j+1)):=by
 unfold w9;rw[eJ,eJ,<-gm];congr 1;apply lC
 . show wU (xo (l (wY i) (rC (j+2))))=-xo (l (wY i) (rC (j+2)));rw[qZ,q8,mH];apply lk <;> simp[l]
 . show c•wU (vM 0)=-vM 0;rw[eL,eL,fk,fF]
lemma lU(i:NN):w1 c a (xd (xa i 0))=(-c)•xd (xa i 0):=by
 unfold xa;rw[eJ,eJ,ft];congr 1;apply lC
 . show wU (xo 0)=(-c)•xo 0;rw[eL,eL,fk]
 .
  show c•wU (vM (l (wC i) (wC 0)))=(-c)•vM (l (wC i) (wC 0));rw[qL,q8,mi]
  rw[show l (vE (wC i)) (-vE (wC 0))=-l (vE (wC i)) (vE (wC 0)) by
   apply lk <;> simp[l],gm,gl]
lemma lY(i j:NN):w1 c a (xd (xa i (j+1)))=c•xd (xa i (j+1)):=by
 unfold xa;rw[eJ,eJ,ft];congr 1;apply lC
 . show wU (xo 0)=c•xo 0;rw[eL,eL,fk]
 . show c•wU (vM (l (wC i) (wC (j+1))))=c•vM (l (wC i) (wC (j+1)));rw[qL,q8,mj]
end
def wb:NN->C
 | 0=>1
 | j+1=>(-1:C)^j
lemma oe(j:NN):wb j*wb j=1:=by
 cases j with
 | zero=>norm_num [wb]
 | succ a=>simp only[wb,<-mul_pow];norm_num
section
variable (c:C)
def xl(a:c≠0)(n:NN)(u:PE n):PE n:=λt=>
 ⟨((-1:C)^t.1.2.2.1*c^t.1.1.1)•w1 c a (u t).1,by
  show(((-1:C)^t.1.2.2.1*c^t.1.1.1)•w1 c a (u t).1)*xf t.1.2.1.1 t.1.2.2.1=_;have b:w1 c a (u t).1*xf t.1.2.1.1 t.1.2.2.1=w1 c a (u t).1:=
   calc
    w1 c a (u t).1*xf t.1.2.1.1 t.1.2.2.1=w1 c a (u t).1*w1 c a (xf t.1.2.1.1 t.1.2.2.1):=by rw[qb]
    _=w1 c a ((u t).1*xf t.1.2.1.1 t.1.2.2.1):=(eT _ _ _).symm
    _=w1 c a (u t).1:=by rw[(u t).2]
  rw[fw,b]⟩
def xh(a:c≠0)(n:NN)(v:PE n):PE n:=λt=>
 ⟨(wb t.1.2.2.1*(c⁻¹)^(t.1.1.1+1))•w1 c a (v t).1,by
  show((wb t.1.2.2.1*(c⁻¹)^(t.1.1.1+1))•w1 c a (v t).1)*xf t.1.2.1.1 t.1.2.2.1=_;have b:w1 c a (v t).1*xf t.1.2.1.1 t.1.2.2.1=w1 c a (v t).1:=
   calc
    w1 c a (v t).1*xf t.1.2.1.1 t.1.2.2.1=w1 c a (v t).1*w1 c a (xf t.1.2.1.1 t.1.2.2.1):=by rw[qb]
    _=w1 c a ((v t).1*xf t.1.2.1.1 t.1.2.2.1):=(eT _ _ _).symm
    _=w1 c a (v t).1:=by rw[(v t).2]
  rw[fw,b]⟩
lemma tB(a:c≠0)(n:NN)(u v:PE n):xl c a n (u+v)=xl c a n u+xl c a n v:=funext λt=>c2<|by dsimp only[xl,dy,cl];rw[S,fj]
lemma sZ(a:c≠0)(n:NN)(u v:PE n):xh c a n (u+v)=xh c a n u+xh c a n v:=funext λt=>c2<|by dsimp only[xh,dy,cl];rw[S,fj]
lemma rP(b:c≠0)(n:NN)(a:E)(u:PE n):xl c b n (a•u)=w1 c b a•xl c b n u:=funext λt=>c2<|by
 dsimp only[xl,dz,co,fv];rw[eT,fx]
lemma sl(b:c≠0)(n:NN)(a:E)(u:PE n):xh c b n (a•u)=w1 c b a•xh c b n u:=funext λt=>c2<|by
 dsimp only[xh,dz,co,fv];rw[eT,fx]
lemma oV(a:c≠0)(x:E):w1 c a (w1 c⁻¹ (fS a) x)=x:=by
 apply lC
 . exact rs x.b
 . show c•wU (c⁻¹•wU x.φ)=x.φ;rw[eJ,rs,fq,mul_inv_cancel₀ a,fo]
lemma te(a:c≠0)(n:NN)(u:PE n):xl c a n (xl c⁻¹ (fS a) n u)=u:=by
 funext t;apply c2;show((-1:C)^t.1.2.2.1*c^t.1.1.1)•w1 c a (((-1:C)^t.1.2.2.1*(c⁻¹)^t.1.1.1)•w1 c⁻¹ (fS a) (u t).1)=(u t).1;rw[eJ,oV,fq];have b:((-1:C)^t.1.2.2.1*c^t.1.1.1)*((-1:C)^t.1.2.2.1*(c⁻¹)^t.1.1.1)=1:=by
  calc
   _=((-1:C)^t.1.2.2.1*(-1:C)^t.1.2.2.1)*(c^t.1.1.1*(c⁻¹)^t.1.1.1):=by ring
   _=((-1:C)*(-1))^t.1.2.2.1*(c*c⁻¹)^t.1.1.1:=by rw[<-mul_pow,<-mul_pow]
   _=1:=by rw[mul_inv_cancel₀ a];norm_num
 rw[b,fo]
lemma tH(a:c≠0)(n:NN)(u:PE n):xh c a n (xh c⁻¹ (fS a) n u)=u:=by
 funext t;apply c2;show(wb t.1.2.2.1*(c⁻¹)^(t.1.1.1+1))•w1 c a ((wb t.1.2.2.1*((c⁻¹)⁻¹)^(t.1.1.1+1))•w1 c⁻¹ (fS a) (u t).1)=(u t).1;rw[eJ,oV,fq,inv_inv];have b:(wb t.1.2.2.1*(c⁻¹)^(t.1.1.1+1))*(wb t.1.2.2.1*c^(t.1.1.1+1))=1:=by
  calc
   _=(wb t.1.2.2.1*wb t.1.2.2.1)*((c⁻¹)^(t.1.1.1+1)*c^(t.1.1.1+1)):=by ring
   _=1*(c⁻¹*c)^(t.1.1.1+1):=by rw[oe,<-mul_pow]
   _=1:=by rw[fQ a];norm_num
 rw[b,fo]
lemma nG(a:c≠0)(n:NN)(u:PE (n+1)):xl c a n (xw n u)=xw n (xl c a (n+1) u):=by
 funext t;apply c2;rcases t with ⟨⟨⟨m,g⟩,⟨i,hi⟩,⟨j,f⟩⟩,d⟩;dsimp only at d ⊢;change((-1:C)^j*c^m)•w1 c a
    ((u (xM m (i+1) j (by omega))).1*wZ i j +
     (u (xM m i (j+1) (by omega))).1*w9 i j +
     (if h:2<=i/\2<=j then (u (xM (m+1) (i-2) (j-2) (by omega))).1*xa (i-2) (j-2) else 0)) =
  (((-1:C)^j*c^m)•w1 c a (u (xM m (i+1) j (by omega))).1)*wZ i j +
  (((-1:C)^(j+1)*c^m)•w1 c a (u (xM m i (j+1) (by omega))).1)*w9 i j +
  (if h:2<=i/\2<=j then (((-1:C)^(j-2)*c^(m+1))•w1 c a (u (xM (m+1) (i-2) (j-2) (by omega))).1)*xa (i-2) (j-2)
   else 0)
 rw[S,S,eT,eT,qq,p7,fj,fj];congr 1
 .
  congr 1
  . rw[fw]
  . rw[f7,gm,fw,<-gl];congr 2;rw[gn];ring
 .
  split_ifs with h
  .
    rw[eT,qp,fx,fq,fw];congr 1;have b:(-1:C)^(j-2)=(-1:C)^j:=by have e:j=(j-2)+2:=(by omega);conv_rhs=>rw[e,gp];norm_num
    rw[b,gn];ring
  . rw[eL,fk]
lemma mE(a:c≠0)(u:PE 0):xh c a 0 (vA u)=vA (xl c a 0 u):=by
 funext t;apply c2;have d:t.1.1.1=0:=by have:=t.2;omega
 have b:t.1.2.2.1=0:=by have:=t.2;omega
 show(wb t.1.2.2.1*(c⁻¹)^(t.1.1.1+1))•w1 c a ((u t).1*sO)=(((-1:C)^t.1.2.2.1*c^t.1.1.1)•w1 c a (u t).1)*sO;rw[eT,nt,fx,fw,fq];congr 1;rw[d,b];simp[wb,fQ a]
lemma nD(b:c≠0)(n:NN)(v:PE n):xh c b (n+1) (xK n v)=xK n (xh c b n v):=by
 funext a;apply c2;rcases a with ⟨⟨⟨m,q⟩,⟨i,hi⟩,⟨j,p⟩⟩,g⟩;dsimp only at g ⊢;change(wb j*(c⁻¹)^(m+1))•w1 c b
   ((if h:1<=i then (v (xM m (i-1) j (by omega))).1*xd (wZ (i-1) j) else 0) +
    (if h:1<=j then (v (xM m i (j-1) (by omega))).1*xd (w9 i (j-1)) else 0) +
    (if h:1<=m then (v (xM (m-1) (i+2) (j+2) (by omega))).1*xd (xa i j) else 0)) =
  (if h:1<=i then ((wb j*(c⁻¹)^(m+1))•w1 c b (v (xM m (i-1) j (by omega))).1)*xd (wZ (i-1) j) else 0) +
  (if h:1<=j then ((wb (j-1)*(c⁻¹)^(m+1))•w1 c b (v (xM m i (j-1) (by omega))).1)*xd (w9 i (j-1)) else 0) +
  (if h:1<=m then ((wb (j+2)*(c⁻¹)^((m-1)+1))•w1 c b (v (xM (m-1) (i+2) (j+2) (by omega))).1)*xd (xa i j) else 0)
 rw[S,S,fj,fj];congr 1
 .
  congr 1
  .
   split_ifs with h
   . rw[eT,mI,fw]
   . rw[eL,fk]
  .
   split_ifs with h
   .
     cases j with
     | zero=>omega
     | succ d=>
      cases d with
      | zero=>simp only[d8,wb];rw[eT,lV,fw];norm_num
      | succ k=>simp only[d8];rw[eT,l0,f7,gm,fw,<-gl];congr 2;simp only[wb,gn];ring
   . rw[eL,fk]
 .
  split_ifs with h
  .
   have e:m-1+1=m:=(by omega);rw[e]
   cases j with
   | zero=>rw[eT,lU,fx,fq,fw];congr 1;simp only[wb,gn];field_simp
   | succ d=>rw[eT,lY,fx,fq,fw];congr 1;have f:wb (d+1+2)=wb (d+1):=(by simp only[wb,gp];norm_num);rw[f,gn];field_simp
  . rw[eL,fk]
lemma rj(i:c≠0)(m:NN):xl c i (5*m) (xV m)=(c^m)•xV m:=by
 have e:∀{a b:wQ (5*m)} (d:a=b) (x:un (xf b.1.2.1.1 b.1.2.2.1)),(d ▸ x:un (xf a.1.2.1.1 a.1.2.2.1)).1=x.1:=λd x=>by subst d;rfl
 funext t;apply c2;dsimp only[xl,xV,dz];split_ifs with h
 . rw[cp,e h,qb];have g:t.1.1.1=m:=(by rw[h];rfl);have f:t.1.2.2.1=0:=(by rw[h];rfl);rw[g,f,gq,fc]
 . rw[cE,eL,fk,fk];rfl
lemma rb(i:c≠0)(m:NN):xh c i (5*m) (xV m)=((c⁻¹)^(m+1))•xV m:=by
 have e:∀{a b:wQ (5*m)} (d:a=b) (x:un (xf b.1.2.1.1 b.1.2.2.1)),(d ▸ x:un (xf a.1.2.1.1 a.1.2.2.1)).1=x.1:=λd x=>by subst d;rfl
 funext t;apply c2;dsimp only[xh,xV,dz];split_ifs with h
 . rw[cp,e h,qb];have g:t.1.1.1=m:=(by rw[h];rfl);have f:t.1.2.2.1=0:=(by rw[h];rfl);rw[g,f];simp[wb]
 . rw[cE,eL,fk,fk];rfl
lemma pI(a:c≠0)(u:PE 0):zA (xl c a 0 u)=zA u:=by apply lx;show yc (((-1:C)^0*c^0)•w1 c a (u (xM 0 0 0 rfl)).1)=yc (u (xM 0 0 0 rfl)).1;simp[tb];rfl
end
def v8:gu C E where
 Au:=xE
 At:=pp
 nondeg a h:=qX a λb=>by rw[pp];exact h b
def uq(n:NN):gT E (PE n):=
 let e:=Fintype.equivFin (wQ n)
 {
  F:=Fintype.card (wQ n)
  AH:=AN (λu i=>(u (e.symm i)).1) (λ_ _=>rfl) (λ_ _=>rfl)
  AI:=
   AN (λg t=>⟨g (e t)*xf t.1.2.1.1 t.1.2.2.1,by
     show(g (e t)*xf _ _)*xf _ _=_;rw[fe,oR]⟩) (λ_ _=>funext λt=>c2 (ff _ _ _)) (λ_ _=>funext λt=>c2 (fe _ _ _))
  i:=λu=>funext λt=>c2<|by
   show(u (e.symm (e t))).1*xf t.1.2.1.1 t.1.2.2.1=(u t).1
   rw[e.symm_apply_apply];exact(u t).2}
def xn:T->NN
 | Int.ofNat n=>n
 | Int.negSucc n=>n
def yG:∀n:T,AK (PE (xn (n+1))) (PE (xn n))
 | Int.ofNat m=>xw m
 | Int.negSucc 0=>vA
 | Int.negSucc (m+1)=>xK m
lemma uR(n:T)(x:PE (xn (n+1))):yG n x=0↔∃y:PE (xn (n+1+1)),yG (n+1) y=x:=by
 cases n with
 | ofNat m=>exact⟨rV m x,λ⟨y,a⟩=>by rw[<-a];exact ap (ou m) y⟩
 | negSucc m=>
  cases m with
  | zero=>exact⟨n6 x,λ⟨y,a⟩=>by rw[<-a];exact ap mR y⟩
  | succ c=>
   cases c with
   | zero=>exact⟨po x,λ⟨y,a⟩=>by rw[<-a];exact ap mV y⟩
   | succ b=>exact⟨rH b x,λ⟨y,a⟩=>by rw[<-a];exact ap (nT b) y⟩
def N:gy C E where
 Q n:=PE (xn n)
 instAdd _:=fT
 instMod _:=fT
 instModK _:=fT
 instTower _:=fT
 c n:=uq (xn n)
 d:=yG
 exact:=uR
 hom_exact n f b:=
  letI:cN E E:=v8.zT.zU
  nQ (yG n) f (λx a=>let⟨y,hy⟩:=(uR n x).mp a;hy ▸ ap b y)
def s7(n:T):N.Q n≃ₗ[E]PE (xn n) where
 toFun:=id
 invFun:=id
 left_inv _:=rfl
 right_inv _:=rfl
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
def xI:AK (N.Q 0) gJ:=D zA (s7 0).1
def ti:AM E N.Z gJ:=
 let f:AK N.Z gJ:=ch (ac (N.d 0)) xI (by
  rintro u ⟨v,rfl⟩;exact(ms (xw 0 v)).mpr ⟨v,rfl⟩)
 bj f
  ⟨LinearMap.ker_eq_bot.mp ((cD _).mpr λz b=>by
    obtain⟨u,rfl⟩:=b7 _ z;exact(b6 _).mpr ((ms (s7 0 u)).mp b)),
   λa=>let⟨u,hu⟩:=wj a;⟨b9 ((s7 0).symm u),hu⟩⟩
lemma mr(n:T)(b:AK (N.Q n) gJ):D b (N.d n)=0:=by
 let a:AK (PE (xn n)) gJ:=D b (s7 n).symm.1;have e:D a (yG n)=0:=by
  cases n with
  | ofNat m=>exact lZ m a
  | negSucc m=>
   cases m with
   | zero=>exact lR a
   | succ c=>exact lX c a
 exact U λx=>ap (e) x
def x5(k:T)(a:gC N k):AK (N.Q k) gJ:=D xI (D (a.f 0) (N.A (e8 k).symm).1)
lemma lL(k:T)(c:gC N k):x5 k c=0↔c.Y:=by
 constructor
 . intro h;refine g7 N c (U λx=>?_);have b:=ap (h) (N.A (e8 k) x);dsimp only[x5,ab,bc,al] at b;rw[N.M,N.h] at b;exact(b6 _).mpr ((ms _).mp b)
 .
  rintro⟨a,f⟩;refine U λx=>?_;have e:=ap ((f 0)) (N.A (e8 k).symm x);dsimp only[x5,ab,aj,bc,al] at e ⊢;rw[e,S];have b:xI (N.d 0 (a 0 (N.A (e8 k).symm x)))=0:=ap ((mr 0 xI)) _
  have g:xI (N.A (by ring:(0-1:T)+1=0)
    (a (0-1) (N.d (0-1+k) (N.A (by ring:0+k=(0-1+k)+1) (N.A (e8 k).symm x)))))=0:=
   ap ((mr (0-1+k) (D xI (D (N.A (by ring:(0-1:T)+1=0)).1 (a (0-1))))))
    (N.A (by ring:0+k=(0-1+k)+1) (N.A (e8 k).symm x))
  rw[b,g,e7]
lemma tt(k:T)(a:AK (N.Q k) gJ):∃b:gC N k,x5 k b=a:=by
 have g:(D ti.symm.1 a).comp
   (D (N.d k) (N.A (by ring:k+1=k+1)).1)=0:=by
  refine U λx=>?_;dsimp only[ab,bc,al];have f:=ap ((mr k a)) (N.A rfl x);dsimp only[ab,al] at f;rw[f,eL]
 obtain⟨b,c⟩:=N.lift_to_chainMap k (D ti.symm.1 a) g;refine⟨b,U λx=>?_⟩;have e:=o ti (c x);dsimp only[ab,bc] at e;rw[bd] at e;exact e
lemma xy(a:gC N 0):∃c:C,(a.sub (gC.smul c (gC.id N))).Y:=by
 let c:C:=(x5 0 a ((s7 0).symm (xV 0))).1;refine⟨c,(lL 0 _).mp (U λu=>?_)⟩;let b:AK (PE 0) gJ:=D (x5 0 (a.sub (gC.smul c (gC.id N)))) (s7 0).symm.1;show b (s7 0 u)=0;rw[lW 0 b (s7 0 u)];have d:b (xV 0)=0:=by apply lx;show(x5 0 a ((s7 0).symm (xV 0))).1-c*(zA (xV 0)).1=0;rw[vx];dsimp[c];ring
 rw[d,fk]
lemma l7(k:T)(d:¬5 ∣ xn k)(a:gC N k):a.Y:=by refine(lL k a).mp (U λu=>?_);let b:AK (PE (xn k)) gJ:=D (x5 k a) (s7 k).symm.1;have c:b=0:=lJ (xn k) d b;exact ap (c) (s7 k u)
section
variable (c:C)
def xP(hc:c≠0):∀n:T,N.Q n->N.Q n
 | Int.ofNat m=>xl c hc m
 | Int.negSucc m=>xh c hc m
lemma uj(a:c≠0)(n:T)(u v:N.Q n):xP c a n (u+v)=xP c a n u+xP c a n v:=by
 cases n with
 | ofNat m=>exact tB c a m u v
 | negSucc m=>exact sZ c a m u v
lemma th(b:c≠0)(n:T)(a:E)(u:N.Q n):xP c b n (a•u)=w1 c b a•xP c b n u:=by
 cases n with
 | ofNat m=>exact rP c b m a u
 | negSucc m=>exact sl c b m a u
lemma ul(a:c≠0)(n:T)(u:N.Q n):xP c a n (xP c⁻¹ (fS a) n u)=u:=by
 cases n with
 | ofNat m=>exact te c a m u
 | negSucc m=>exact tH c a m u
lemma rl(a:c≠0)(n:T)(u:N.Q (n+1)):xP c a n (N.d n u)=N.d n (xP c a (n+1) u):=by
 cases n with
 | ofNat m=>exact nG c a m u
 | negSucc m=>
  cases m with
  | zero=>exact mE c a u
  | succ b=>exact nD c a b u
lemma rN(d:c≠0){a b:T}(h:a=b)(u:N.Q a):xP c d b (N.A h u)=N.A h (xP c d a u):=by subst h;rfl
def vN(d:c≠0){k:T}(a:gC N k):gC N k where
 f n:=AN (λu=>xP c d n (a.f n (xP c⁻¹ (fS d) (n+k) u))) (λu v=>by rw[uj,S,uj]) (λb u=>by rw[th,eJ,th,dI,oV])
 comm n:=U λu=>by dsimp only[ab,aV,bb,bc];rw[<-rl c d n];have e:=ap ((a.comm n)) (xP c⁻¹ (fS d) ((n+1)+k) u);dsimp only[ab,bc] at e;rw[e,<-rN c⁻¹ (fS d),<-rl c⁻¹ (fS d)]
end
def vk(c:C):T->C
 | Int.ofNat n=>(c⁻¹)^(n / 5)
 | Int.negSucc n=>c^(n / 5+1)
lemma rU(c:C)(a:c≠0)(u:N.Q 0):xI (xP c a 0 u)=xI u:=pI c a u
lemma ql(c:C)(d:c≠0)(k:T)(a:gC N k):x5 k (vN c d a)=vk c k•x5 k a:=by
 by_cases h:5 ∣ xn k
 .
  obtain⟨m,g⟩:=h
  cases k with
  | ofNat n=>
   dsimp only[xn] at g;subst g;refine U λu=>?_;let b:AK (PE (5*m)) gJ:=D (x5 (Int.ofNat (5*m)) (vN c d a)) (s7 (Int.ofNat (5*m))).symm.1;let R:AK (PE (5*m)) gJ:=D (x5 (Int.ofNat (5*m)) a) (s7 (Int.ofNat (5*m))).symm.1;let e:PE (5*m):=s7 (Int.ofNat (5*m)) u;show b e=vk c (Int.ofNat (5*m))•R e;rw[lW m b e,lW m R e,ft];congr 1;show xI (xP c d 0 (a.f 0 (xP c⁻¹ (fS d) (0+Int.ofNat (5*m)) (N.A (e8 (Int.ofNat (5*m))).symm ((s7 (Int.ofNat (5*m))).symm (xV m))))))=vk c (Int.ofNat (5*m))•xI (a.f 0 (N.A (e8 (Int.ofNat (5*m))).symm ((s7 (Int.ofNat (5*m))).symm (xV m))));have i:xP c⁻¹ (fS d) (0+Int.ofNat (5*m))
     (N.A (e8 (Int.ofNat (5*m))).symm ((s7 (Int.ofNat (5*m))).symm (xV m))) =
     ((c⁻¹)^m)•N.A (e8 (Int.ofNat (5*m))).symm ((s7 (Int.ofNat (5*m))).symm (xV m)):=by
    rw[rN,show xP c⁻¹ (fS d) (Int.ofNat (5*m)) ((s7 (Int.ofNat (5*m))).symm (xV m))=((c⁻¹)^m)•(s7 (Int.ofNat (5*m))).symm (xV m) from rj c⁻¹ (fS d) m,<-eH E ((c⁻¹)^m),eJ,eH]
   rw[i,<-eH E ((c⁻¹)^m),eJ,th,AlgEquiv.commutes,eJ,rU,eH];show((c⁻¹)^m)•_=(c⁻¹)^(5*m / 5)•_;rw[d9 m (by omega)]
  | negSucc n=>
   dsimp only[xn] at g;subst g;refine U λu=>?_;let b:AK (PE (5*m)) gJ:=D (x5 (Int.negSucc (5*m)) (vN c d a)) (s7 (Int.negSucc (5*m))).symm.1;let R:AK (PE (5*m)) gJ:=D (x5 (Int.negSucc (5*m)) a) (s7 (Int.negSucc (5*m))).symm.1;let e:PE (5*m):=s7 (Int.negSucc (5*m)) u;show b e=vk c (Int.negSucc (5*m))•R e;rw[lW m b e,lW m R e,ft];congr 1;show xI (xP c d 0 (a.f 0 (xP c⁻¹ (fS d) (0+Int.negSucc (5*m)) (N.A (e8 (Int.negSucc (5*m))).symm ((s7 (Int.negSucc (5*m))).symm (xV m))))))=vk c (Int.negSucc (5*m))•xI (a.f 0 (N.A (e8 (Int.negSucc (5*m))).symm ((s7 (Int.negSucc (5*m))).symm (xV m))));have i:xP c⁻¹ (fS d) (0+Int.negSucc (5*m))
     (N.A (e8 (Int.negSucc (5*m))).symm ((s7 (Int.negSucc (5*m))).symm (xV m))) =
     (c^(m+1))•N.A (e8 (Int.negSucc (5*m))).symm ((s7 (Int.negSucc (5*m))).symm (xV m)):=by
    rw[rN,show xP c⁻¹ (fS d) (Int.negSucc (5*m)) ((s7 (Int.negSucc (5*m))).symm (xV m))=(((c⁻¹)⁻¹)^(m+1))•(s7 (Int.negSucc (5*m))).symm (xV m) from rb c⁻¹ (fS d) m,inv_inv,<-eH E (c^(m+1)),eJ,eH]
   rw[i,<-eH E (c^(m+1)),eJ,th,AlgEquiv.commutes,eJ,rU,eH];show(c^(m+1))•_=c^(5*m / 5+1)•_;rw[d9 m (by omega)]
 . refine U λu=>?_;have j:x5 k (vN c d a)=0:=(lL k _).mpr (l7 k h _);have p:x5 k a=0:=(lL k _).mpr (l7 k h _);rw[j,p,fk]
lemma mt(k:T)(d:k≠0)(c:5 ∣ xn k):vk 2 k≠vk 3 k:=by
 obtain⟨m,a⟩:=c
 cases k with
 | ofNat n=>dsimp only[xn] at a;subst a;have b:m≠0:=λh=>d (by simp[h]);dsimp only[vk];rw[d9 m (by omega)];exact ne_of_gt (pow_lt_pow_left₀ (by norm_num) (by norm_num) b)
 | negSucc n=>dsimp only[xn] at a;subst a;dsimp only[vk];rw[d9 m (by omega)];exact ne_of_lt (pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero m))
def sM.R{b F₁ F₂ P:r}[et b][L F₁][I b F₁][I (Mo b) F₁][eo b (Mo b) F₁][L F₂][I b F₂][I (Mo b) F₂][eo b (Mo b) F₂][L P][I b P](g:O b F₁ F₂)(c:∀(a:(Mo b)) (m:F₁),g (a•m)=a•g m):sM b F₁ P→ₗ[b]sM b F₂ P where
 toFun t:=AN (λf=>g (t f)) (λd e=>by rw[S,S]) (λa f=>by rw[eJ,c];rfl)
 map_add' _ _:=U λ_=>S g _ _
 map_smul' a _:=U λ_=>eJ g a _
lemma h9{a F₁ F₂ P b:r}[et a][L F₁][I a F₁][I (Mo a) F₁][eo a (Mo a) F₁][L F₂][I a F₂][I (Mo a) F₂][eo a (Mo a) F₂][L P][I a P][L b][I a b](g:O a F₁ F₂)(d:∀(c:(Mo a)) (m:F₁),g (c•m)=c•g m)(h:O a P b):D (sM.R g d) (iH h)=D (iH h) (sM.R g d):=rfl
section
variable {K e F₁ F₂:r}[es K][et e][er K e][L F₁][I e F₁][I (Mo e) F₁][eo e (Mo e) F₁][L F₂][I e F₂][I (Mo e) F₂][eo e (Mo e) F₂]{a:gy K e}{k:T}
def gZ.R(g:O e F₁ F₂)(c:∀(b:(Mo e)) (m:F₁),g (b•m)=b•g m)(d:gZ (F:=F₁) a k):gZ (F:=F₂) a k where
 f n:=D (sM.R g c) (d.f n)
 comm n:=by rw[<-ao,<-h9,ao,d.comm n,<-ao]
lemma hZ(g:O e F₁ F₂)(d:∀(c:(Mo e)) (m:F₁),g (c•m)=c•g m){i:gZ (F:=F₁) a k} (h:i.Y):(i.R g d).Y:=by obtain⟨b,j⟩:=h;refine⟨λn=>D (sM.R g d) (b n),λn=>U λx=>?_⟩;have p:=ap ((j n)) x;show sM.R g d (i.f n x)=_;rw[p,aj,S];rfl
end
def tG(M:r)[L M][I E M](k:T)(a:AK (N.Q k) M):Prop:=D a (N.d k)=0
def qH(M:r)[L M][I E M](k:T)(b:AK (N.Q k) M):Prop:=∃a:AK (N.Q (k-1)) M,b=D a (D (N.d (k-1)) (N.A (by ring:k=(k-1)+1)).1)
section
variable {M:r}[L M][I E M]
lemma mc(h:gT E M)(k:T)(c:AK (N.Q k) M)(e:tG M k c):qH M k c:=by
 let a:AK (N.Q ((k-1)+1)) M:=D c (N.A (by ring:(k-1)+1=k)).1;have b:D a (N.d ((k-1)+1))=0:=by refine U λx=>?_;dsimp only[a,ab,bc];rw[N.X (by ring:(k-1)+1=k)];exact ap (e) _
 obtain⟨i,f⟩:=N.zV h (k-1) a b;refine⟨i,U λx=>?_⟩;have g:=ap (f) (N.A (by ring:k=(k-1)+1) x);dsimp only[a,ab,bc] at g ⊢;rw[N.M,N.h] at g;exact g.symm
lemma nO{k:T}{a b:AK (N.Q k) M}(f:qH M k a)(e:qH M k b):qH M k (a+b):=by obtain⟨c,rfl⟩:=f;obtain⟨d,rfl⟩:=e;exact⟨c+d,by rw[ax]⟩
lemma np{k:T}{a b:AK (N.Q k) M}(f:qH M k a)(e:qH M k b):qH M k (a-b):=by obtain⟨c,rfl⟩:=f;obtain⟨d,rfl⟩:=e;exact⟨c-d,by rw[az]⟩
end
lemma nH{M a:r}[L M][I E M][L a][I E a](f:AK M a){k:T}{b:AK (N.Q k) M}(h:qH M k b):qH a k (D f b):=by obtain⟨c,rfl⟩:=h;exact⟨D f c,by rw[ao]⟩
lemma ma{M:r}[L M][I E M]{k:T}{a:AK (N.Q k) M}(h:qH M k a):tG M k a:=by obtain⟨c,rfl⟩:=h;refine U λx=>?_;dsimp only[ab,bc,al];rw[N.X (by ring:k=(k-1)+1)];have b:=ap ((N.zP (k-1))) (N.A (by ring) x);dsimp only[ab,al] at b;rw[b,eL]
lemma rD{A B:r}[L A][I E A][L B][I E B](i:AK A B){m:T}(f:AK (N.Q m) B)(c:∀x,f x ∈ ac i):∃g:AK (N.Q m) A,D i g=f:=
 have _:=(N.c m).zI
 let⟨g,hg⟩:=cJ (aL i)
  (f.codRestrict (ac i) c) (λ⟨_,a,b⟩=>⟨a,c2 b⟩)
 ⟨g,U λx=>o c3 (ap hg x)⟩
lemma t7{B a:r}[L B][I E B][L a][I E a](p:AK B a)(j:c9 p){k:T}{i:AK (N.Q k) a}(f:qH a k i):∃h:AK (N.Q k) B,tG B k h/\(D p h)=i/\qH B k h:=by
 obtain⟨g,e⟩:=f;have _:=(N.c (k-1)).zI;obtain⟨b,c⟩:=cJ p g j
 exact⟨D b (D (N.d (k-1)) (N.A (by ring)).1),
  ma ⟨b,rfl⟩,by rw[e,<-ao,c],⟨b,rfl⟩⟩
section
variable {A B e:r}[L A][I E A][L B][I E B][L e][I E e]
lemma ot(i:AK A B)(hi:c8 i)(p:AK B e)(q:∀b:B,p b=0->∃a:A,i a=b)(y:c9 p)(k:T)(m:AK (N.Q k) B)(u:tG B k m)(t:qH e k (D p m)):∃n:AK (N.Q k) A,tG A k n/\qH B k (m-D i n):=by
 obtain⟨j,h,g,c⟩:=t7 p y t;obtain⟨n,f⟩:=rD i (m-j) λx=>q _<|by
  rw[ak,eO,show p (j x)=p (m x) from ap g x,e9]
 refine⟨n,U λx=>hi ?_,by rw[f,sub_sub_cancel];exact c⟩;have v:=ap f (N.d k x);rw[ab,ak,show m (N.d k x)=0 from ap u x,show j (N.d k x)=0 from ap h x,e9] at v;exact v.trans (eL i).symm
lemma nf(i:AK A B)(hi:c8 i)(p:AK B e)(hp:c9 p)(u:∀b:B,p b=0->∃a:A,i a=b)(Y:D p i=0)(k:T)(t:AK (N.Q k) e)(X:tG e k t):∃j:AK (N.Q (k+1)) A,tG A (k+1) j/\(∀(c:AK (N.Q k) B),D p c=t->∀h:AK (N.Q (k+1)) A,D i h=D c (N.d k)->qH A (k+1) (j-h))/\(qH A (k+1) j↔∃P:AK (N.Q k) B,tG B k P/\(D p P)=t):=by
 have _:=(N.c k).zI;obtain⟨c,g⟩:=cJ p t hp;obtain⟨j,m⟩:=rD i (D c (N.d k)) λx=>u _<|(ap g (N.d k x)).trans (ap X x);have v:tG A (k+1) j:=U λx=>hi<|by
  have h1:=ap m (N.d (k+1) x);dsimp only[ab,al] at h1 ⊢;rw[h1,show N.d k (N.d (k+1) x)=0 from ap (N.zP k) x,eL,eL]
 have q:∀(f:AK (N.Q k) B),D p f=t->∀h:AK (N.Q (k+1)) A,D i h=D f (N.d k)->qH A (k+1) (j-h):=λf n h y=>by
   obtain⟨z,F⟩:=rD i (c-f) λx=>u _<|by
    rw[ak,eO,show p (c x)=t x from ap g x,show p (f x)=t x from ap n x,e9]
   refine⟨D z (N.A (by ring:(k+1)-1=k)).1,U λx=>hi ?_⟩;show i (j x-h x)=i (z (N.A _ (N.d ((k+1)-1) (N.A _ x))));rw[eO,show i (j x)=c (N.d k x) from ap m x,show i (h x)=f (N.d k x) from ap y x,show i (z _)=(c-f) _ from ap F _,N.X (by ring:(k+1)-1=k),N.M,N.h];rfl
 refine⟨j,v,q,⟨λ⟨z,R⟩=>⟨c-D i (D z (N.A (by ring:k=(k+1)-1)).1),
  U λx=>by
   dsimp only[ab,ak,bc,al]
   rw[<-show i (j x)=c (N.d k x) from ap m x,show j x=_ from ap R x,N.X (by ring:k=(k+1)-1),ab,ab,
    bc,e9],
  U λx=>by dsimp only[ab,ak];rw[eO,show p (c x)=t x from ap g x,show p (i _)=0 from ap Y _,fa]⟩,
  λ⟨P,M,K⟩=>by simpa using q P K 0 (by rw[aq,M])⟩⟩
lemma nq(i:AK A B)(p:AK B e)(j:D p i=0)(k:T)(g:AK (N.Q (k+1)) A)(f:qH B (k+1) (D i g)):∃(m:AK (N.Q k) e) (a:AK (N.Q k) B),tG e k m/\(D p a)=m/\(D i g)=D a (N.d k):=by
 obtain⟨c,b⟩:=f;let a:AK (N.Q k) B:=D c (N.A (by ring:k=(k+1)-1)).1;have n:D i g=D a (N.d k):=by refine U λx=>?_;have h:=ap (b) x;dsimp only[a,ab,bc] at h ⊢;rw[h,N.X (by ring:k=(k+1)-1)]
 refine⟨D p a,a,?_,rfl,n⟩;rw[tG,ao,<-n,<-ao,j,ar]
end
section
variable {K e F:r}[es K][et e][er K e][L F][I e F][I (Mo e) F][eo e (Mo e) F]
def sM.toAcyclic(zq:gT e F)(ze:gT (Mo e) F)(a:gy K e):gr e where
 Q n:=sM e F (a.Q n)
 instAdd _:=fT
 instMod _:=fT
 c n:=sM.c (a.c n) zq
 d n:=iH (a.d n)
 exact n:=sM.exact ze a n
lemma hl(zq:gT e F)(ze:gT (Mo e) F)(c:gy K e){a b:T}(h:a=b):((sM.toAcyclic zq ze c).A h).1=iH (c.A h).1:=by subst h;exact U λ_=>rfl
end
abbrev xX(F:r)[L F][I E F][I Eo F][eo E Eo F]:r:=sM E F (N.Q 0) ⧸ ac (iH (F:=F) (N.d 0))
section
variable {F:r}[L F][I E F][I Eo F][eo E Eo F]
lemma sM.M{a b c:T}(d:a=b)(e:b=c)(t:sM E F (N.Q a)):iH (N.A e).1 (iH (N.A d).1 t)=iH (N.A (d.trans e)).1 t:=by subst d;subst e;rfl
lemma sM.h{a:T}(h:a=a)(t:sM E F (N.Q a)):iH (N.A h).1 t=t:=rfl
lemma sM.X{a b:T}(h:a=b)(t:sM E F (N.Q (a+1))):iH (N.A h).1 (iH (N.d a) t)=iH (N.d b) (iH (N.A (by rw[h])).1 t):=by subst h;rfl
def kI{k:T}(a:gZ (F:=F) N k):AK (N.Q k) (xX F):=D (cg _) (D (a.f 0) (N.A (e8 k).symm).1)
lemma iD{k:T}(b:gZ (F:=F) N k) :
  tG (xX F) k (kI b):=by
 refine U λx=>?_
 dsimp only[kI,ab,bc,al]
 have a:=ap ((b.comm 0)) (N.A (by ring:k+1=(0+1)+k) x)
 dsimp only[ab,bc] at a
 rw[N.M] at a
 rw[N.X (e8 k).symm,<-a]
 exact(b6 _).mpr ⟨_,rfl⟩
lemma g6(zq:gT E F)(ze:gT Eo F){k:T}(b:gZ (F:=F) N k) :
  b.Y↔qH (xX F) k (kI b):=by
 constructor
 .
  rintro⟨a,c⟩
  refine⟨(cg _).comp ((iH (N.A (by ring:(0-1:T)+1=0)).1).comp
   (D (a (0-1)) (N.A (by ring:k-1=(0-1)+k)).1)),U λx=>?_⟩
  have h:=ap ((c 0)) (N.A (e8 k).symm x)
  dsimp only[kI,ab,aj,bc] at h ⊢
  rw[h,S]
  have g:cg (ac (iH (F:=F) (N.d 0)))
    (iH (N.d 0) (a 0 (N.A (e8 k).symm x)))=0:=
   (b6 _).mpr ⟨_,rfl⟩
  rw[g,e8];congr 3
  rw[N.X (by ring:k-1=(0-1)+k),N.M,N.M]
 .
  rintro⟨i,e⟩
  obtain⟨a,c⟩:=lP N (sM.toAcyclic zq ze N) k b.f b.comm i e
  refine⟨a,λn=>?_⟩
  rw[c n,hl zq ze N];rfl
lemma iO(zq:gT E F)(ze:gT Eo F){k:T}(b:AK (N.Q k) (xX F))(c:tG (xX F) k b):∃e:gZ (F:=F) N k,kI e=b:=by obtain⟨f,a,d⟩:=oh N (sM.toAcyclic zq ze N) k b c;exact⟨⟨f,a⟩,d⟩
end
def ua(F:r)[L F][I E F][I Eo F][eo E Eo F]:AK F F:=AN (λm=>w sO•m) (λ_ _=>fj _ _ _) (λa m=>by simp only[dI];exact(ft a (w sO) m).symm)
abbrev um(F:r)[L F][I E F][I Eo F][eo E Eo F]:r:=ac (ua F)
lemma ut(c:xt):xW.B fC c=c.f•fC:=by apply lk <;> simp[xW,q5,sy,wu,fC]
lemma rX(b:s):Z.B (l fC fC) b=b.f.f•l fC fC:=by
 apply lk <;>
  first
  | (simp only[l,Z,q5,wu,fC,fo,fl,xW.z4,e7,e8];exact ut b.f)
  | simp[l,Z,q5,wu,fC,xW.z4]
lemma mU(x:E):sO*x=yc x•sO:=by
 apply lC
 . simp[sO]
 . show Z.H 0 x.φ+Z.B (l fC fC) x.b=x.b.f.f•l fC fC;rw[Z.z5,e8,rX]
lemma mS(x:E):x*sO=yc x•sO:=by
 apply lC
 . simp[sO]
 . show Z.H x.b (l fC fC)+Z.B x.φ 0=x.b.f.f•l fC fC;rw[Z.z7,e7,r3]
def na(F:r)[L F][I E F][I Eo F][eo E Eo F](ze:gT Eo F):xX F≃ₗ[E]um F:=by
 let c:AK (N.Q 0) E:=D (D (un (xf 0 0)).subtype (aC (xM 0 0 0 rfl))) (s7 0).1;let n:AK (sM E F (N.Q 0)) F:=AN (λt=>t c) (λ_ _=>rfl) (λ_ _=>rfl)
 let b:AK (sM E F (N.Q 0)) F:=D (ua F) n;let x:N.Q 0:=(s7 0).symm (xV 0);let f:N.Q (-1):=(s7 (-1)).symm (xV 0);have k:∀t:wQ 0,t=xM 0 0 0 rfl:=λt=>jB (by have:=t.2;omega)
  (by have:=t.2;omega) (by have:=t.2;omega)
 have v:∀(u:N.Q 0),u=c u•x:=λu=>
  (s7 0).injective<|funext λt=>c2<|by
   rw[k t];show(s7 0 u (xM 0 0 0 rfl)).1=(s7 0 u (xM 0 0 0 rfl)).1*xf 0 0;exact(s7 0 u (xM 0 0 0 rfl)).2.symm
 have g:ad b=ac (iH (F:=F) (N.d 0)):=by
  ext t;rw[aM];have A:b t=0↔iH (F:=F) (N.d (-1)) (iH (N.A (by ring:(0:T)=(-1)+1)).1 t)=0:=by
   have q:N.d (-1) (N.A (by ring:(0:T)=(-1)+1) x)=sO•f:=
    (s7 (-1)).injective<|funext λa=>c2<|by
     rw[k a];show xf 0 0*sO=sO*xf 0 0;rw[mS,mU]
   constructor
   .
    intro y;refine U λi=>?_;have B:D (D i (N.d (-1))) (N.A (by ring:(0:T)=(-1)+1)).1 =
      w (sO*i f)•c:=by
     refine U λu=>?_;conv_lhs=>rw[v u]
     show i (N.d (-1) (N.A (by ring) (c u•x)))=c u*(sO*i f);rw[eJ,eJ,eJ,q,eJ,fv,fv]
    show t (D (D i (N.d (-1))) (N.A (by ring:(0:T)=(-1)+1)).1)=0;rw[B,eJ,bR,fp];show w (i f)•b t=0;rw[y,fk]
   .
    intro y;let e:AK (N.Q (-1)) E:=D (D (un (xf 0 0)).subtype (aC (xM 0 0 0 rfl))) (s7 (-1)).1;have j:=ap (y) e;have h:D (D e (N.d (-1))) (N.A (by ring:(0:T)=(-1)+1)).1 =
      w sO•c:=U λu=>rfl
    change t (D (D e (N.d (-1))) (N.A (by ring:(0:T)=(-1)+1)).1)=0 at j;rw[h,eJ] at j;exact j
  rw[A,sM.exact ze N (-1)];constructor
  . rintro⟨a,M⟩;refine⟨iH (N.A (by ring:(-1:T)+1+1=1)).1 a,?_⟩;have j:=o (iH (N.A (by ring:(-1:T)+1=0)).1) M;rw[sM.X (by ring:(-1:T)+1=0),sM.M,sM.h] at j;exact j
  .
   rintro⟨a,rfl⟩
   exact⟨iH (N.A (by ring:(1:T)=(-1)+1+1)).1 a,
    (sM.X (by ring:(0:T)=(-1)+1) a).symm⟩
 let p:AK (xX F) (um F):=ch (ac (iH (F:=F) (N.d 0)))
   (b.codRestrict (ac (ua F)) (λt=>⟨n t,rfl⟩))
   (λt P=>by rw[aM];apply c2;exact aM.mp (g ▸ P))
 refine bj p ⟨?_,?_⟩
 . rw[<-LinearMap.ker_eq_bot,cD];intro z K;obtain⟨t,rfl⟩:=b7 _ z;exact(b6 _).mpr (g ▸ aM.mpr (o c3 K))
 . rintro⟨_,m,rfl⟩;refine⟨b9 (iG m x),c2 ?_⟩;show w sO•(w (xf 0 0)•m)=w sO•m;rw[<-fp,<-bR,mS,sh];simp
abbrev W:r:=J E Eo
instance:cK C W:=cK.of_basis ((cO C E).tensorProduct ((cO C E).map (b2 C)))
def xm:AL W C:=bx
 (AN (λa=>
   AN (λb=>xE a*xE (bO b)) (λ_ _=>by simp[S,fg]) (λq _=>by simp[eJ,mul_left_comm])) (λ_ _=>U λ_=>by simp[S,ff]) (λq _=>U λ_=>by simp[eJ,fe]))
lemma sJ(a:E)(b:Eo):xm (G C a b)=xE a*xE (bO b):=rfl
lemma uw(d:W):∃c:ev (cP C E)->E,d=∑i,c i⊗ₜ[C]w (cO C E i):=by
 let b:=cO C E;let e:=b.map (b2 C)
 induction d using bm with
 | zero=>exact⟨λ_=>0,by simp⟩
 | tmul a y=>
  refine⟨λi=>e.repr y i•a,?_⟩;conv_lhs=>rw[<-e.sum_repr y]
  rw[bB];refine dd rfl λi _=>?_;show G C a (e.repr y i•e i)=G C (e.repr y i•a) (e i);rw[bs]
 | add k m j f=>obtain⟨h,rfl⟩:=j;obtain⟨g,rfl⟩:=f;refine⟨λi=>h i+g i,?_⟩;rw[<-dg];exact dd rfl λi _=>(bp _ _ _).symm
lemma qm(z:W)(m:∀y:W,xm (z*y)=0):z=0:=by
 let b:=cO C E;obtain⟨c,rfl⟩:=uw z;have h:∀i,c i=0:=λi=>qX (c i) λx=>by
  let v:E:=∑j,xE (c j*x)•b j;have g:v=0:=qX v λy=>by have k:=m (G C x (w y));rw[dm,eV] at k;have n:xE (v*y)=∑j,xE (c j*x)*xE (b j*y):=(by dsimp only[v];rw[dm,eV];refine dd rfl λj _=>?_;rw[fw,xE.map_smul,fv]);rw[n,<-k];refine dd rfl λj _=>?_;rw[bL,sJ,bV];show xE (c j*x)*xE (b j*y)=xE (c j*x)*xE (y*b j);rw[pp (b j) y]
  have d:=o (λa=>b.repr a i) g;rw[eL,dE] at d;have e:b.repr v i=xE (c i*x):=by
   dsimp only[v];rw[eV,Finsupp.coe_finsetSum,df];rw[di i]
   . rw[eJ,dD,b.repr_self,Finsupp.single_eq_same,fv,fd]
   . intro j _ f;rw[eJ,dD,b.repr_self,Finsupp.single_apply,gc f,fv,fz]
   . intro hi;exact absurd (dj i) hi
  rw[<-e,d]
 simp[h]
lemma oS(x y:W):xm (x*y)=xm (y*x):=by
 induction x using bm with
 | zero=>simp
 | tmul g m=>
  induction y using bm with
  | zero=>simp
  | tmul e f=>rw[bL,bL,sJ,sJ,bV,bV,pp g e,pp (bO f)]
  | add j h c a=>rw[fg,ff,S,S,c,a]
 | add k i d b=>rw[ff,fg,S,S,d,b]
def xN:gu C W where
 Au:=xm
 At:=oS
 nondeg a h:=qm a λb=>by rw[oS];exact h b
abbrev uE{M:r}[L M][I E M][I Eo M][eo E Eo M][I C M][ep C E M][ep C Eo M]:I W M:=Module.compHom M (bM (dS C C M) (dS C C M:Eo →ₐ[C] cT C M) (λa b=>U λm=>ft a b m)).toRingHom
def nd{R b:r}[et R][L b][I W b][I R b](d:NN)(A:R->W)(B:∀(a:R) (q:b),A a•q=a•q)(m:W->ev d->R)(c:(ev d->R)->W)(h:∀t u,m (t+u)=m t+m u)(g:∀a z,m (A a*z)=a•m z)(f:∀p n,c (p+n)=c p+c n)(e:∀a v,c (a•v)=A a*c v)(y:∀z,c (m z)=z)(x:gT W b):gT R b where
 F:=x.F*d
 AH:=
  AN (λq k=>m (x.AH q (fU.symm k).1) (fU.symm k).2) (λ_ _=>funext λk=>by dsimp only[dy];rw[S,dy,h];rfl) (λa q=>funext λk=>by
    show m (x.AH (a•q) _) _=a*_
    rw[<-B a q,eJ];exact ez (g a _) _)
 AI:=AN (λv=>x.AI λi=>c λj=>v (fU (i,j))) (λ_ _=>by rw[<-S];congr 1;funext i;exact f _ _) (λa _=>by simp only[dI];rw[<-B a,<-eJ];congr 1;funext i;exact e a _)
 i:=λq=>(o x.AI (funext λi=>by
  show c (λj=>m (x.AH q (fU.symm (fU (i,j))).1) (fU.symm (fU (i,j))).2)=x.AH q i
  simp only[dY];exact y _)).trans (x.i q)
section
variable {Q:r}[L Q][I W Q][I E Q][I Eo Q][eo E Eo Q]
def pX(h:∀(a:E) (q:Q),(G C a (1:Eo))•q=a•q)(j:gT W Q):gT E Q:=
 let b:=(cO C E).map (b2 C)
 let d:=cP C E
 let e (i:ev d):AL W E:=bx
  (AN (λa=>(AN (λy=>b.repr y i•a) (λ_ _=>by rw[S,dC,fh]) (λq _=>by rw[eJ,dD,fv,fp];rfl))) (λ_ _=>U λ_=>fj _ _ _) (λq _=>U λ_=>ft _ q _))
 nd d (·⊗ₜ[C](1:Eo)) h (λz i=>e i z) (λv=>∑i,v i⊗ₜ[C]b i)
  (λ_ _=>funext λi=>S (e i) _ _)
  (λc z=>funext λi=>by
   induction z using bm with
   | zero=>simp
   | tmul a y=>rw[bL,fc];show b.repr y i•(c*a)=c*(b.repr y i•a);exact(fx (b.repr y i) c a).symm
   | add _ _ g f=>change e i (_*(_+_))=c*e i _;rw[fg,S,S,fg];exact eE (·+·) g f)
  (λ_ _=>by rw[<-dg];exact dd rfl λ_ _=>bp _ _ _)
  (λc v=>by rw[dn];exact dd rfl λ_ _=>by rw[bL,fc];rfl)
  (λz=>by
   induction z using bm with
   | zero=>simp
   | tmul a y=>
    conv_rhs=>rw[<-b.sum_repr y]
    rw[bB];exact dd rfl λi _=>bs (b.repr y i) a (b i)
   | add _ _ g f=>simp only[S,bp,dg,g,f]) j
def n0(j:∀(b:Eo) (q:Q),(G C (1:E) b)•q=b•q)(h:gT W Q):gT Eo Q:=
 let b:=cO C E
 let d:=cP C E
 let e (i:ev d):AL W Eo:=bx
  (AN (λa=>(AN (λy=>b.repr a i•y) (λ_ _=>fj _ _ _) (λq _=>ft _ q _))) (λ_ _=>U λy=>by show b.repr (_+_) i•y=b.repr _ i•y+b.repr _ i•y;rw[S,dC,fh]) (λq _=>U λy=>by show b.repr (q•_) i•y=q•(b.repr _ i•y);rw[eJ,dD,fv,fp]))
 nd d ((1:E)⊗ₜ[C]·) j (λz i=>e i z) (λv=>∑i,b i⊗ₜ[C]v i)
  (λ_ _=>funext λi=>S (e i) _ _)
  (λc z=>funext λi=>by
   induction z using bm with
   | zero=>simp
   | tmul a y=>rw[bL,fc];show b.repr a i•(c*y)=c*(b.repr a i•y);exact(fx (b.repr a i) c y).symm
   | add _ _ g f=>change e i (_*(_+_))=c*e i _;rw[fg,S,S,fg];exact eE (·+·) g f)
  (λ_ _=>by rw[<-dg];exact dd rfl λ_ _=>bo _ _ _)
  (λc v=>by rw[dn];exact dd rfl λ_ _=>by rw[bL,fc];rfl)
  (λz=>by
   induction z using bm with
   | zero=>simp
   | tmul a y=>
    conv_rhs=>rw[<-b.sum_repr a]
    rw[bA];exact dd rfl λi _=>(bs (b.repr a i) (b i) y).symm
   | add _ _ g f=>simp only[S,bo,dg,g,f]) h
end
structure gw(c:C)(a:c≠0) where val:E
lemma li{c:C}{a:c≠0}{x y:gw c a}(h:x.1=y.1):x=y:=by cases x;cases y;congr
section
variable (c:C)(d:c≠0)
instance:Zero (gw c d):=⟨⟨0⟩⟩
instance:Add (gw c d):=⟨λx y=>⟨x.1+y.1⟩⟩
instance:Neg (gw c d):=⟨λx=>⟨-x.1⟩⟩
instance:Sub (gw c d):=⟨λx y=>⟨x.1-y.1⟩⟩
instance:L (gw c d) where
 nsmul:=fV;zsmul:=fW
 add_assoc _ _ _:=li (fD _ _ _);zero_add _:=li (e8 _)
 add_zero _:=li (e7 _)
 neg_add_cancel _:=li (fH _);sub_eq_add_neg _ _:=li (fI _ _)
 add_comm _ _:=li (fB _ _)
instance:I C (gw c d) where
 smul q x:=⟨q•x.1⟩
 one_smul _:=li (fo _ _)
 mul_smul _ _ _:=li (fp _ _ _)
 smul_zero _:=li (fk _)
 smul_add _ _ _:=li (fj _ _ _)
 add_smul _ _ _:=li (fh _ _ _)
 zero_smul _:=li (fl _ _)
instance:I E (gw c d) where
 smul a x:=⟨a*x.1⟩
 one_smul _:=li (fc _)
 mul_smul _ _ _:=li (fe _ _ _)
 smul_zero _:=li (fz _)
 smul_add _ _ _:=li (fg _ _ _)
 add_smul _ _ _:=li (ff _ _ _)
 zero_smul _:=li (fy _)
instance:I Eo (gw c d) where
 smul b x:=⟨x.1*w1 c d (bO b)⟩
 one_smul x:=li (by show x.1*w1 c d 1=x.1;rw[eU,fd])
 mul_smul b a x:=li (by
  show x.1*w1 c d (bO a*bO b)=(x.1*w1 c d (bO a))*w1 c d (bO b);rw[eT,fe])
 smul_zero _:=li (fy _)
 smul_add _ _ _:=li (ff _ _ _)
 add_smul b a x:=li (by
  show x.1*w1 c d (bO b+bO a)=x.1*w1 c d (bO b)+x.1*w1 c d (bO a);rw[S,fg])
 zero_smul _:=li (by show _*w1 c d 0=0;rw[eL,fz])
instance:eo E Eo (gw c d) where
 smul_comm _ _ _:=li (fe _ _ _).symm
instance:ep C E (gw c d) where
 smul_assoc _ _ _:=li (fw _ _ _)
instance:ep C Eo (gw c d) where
 smul_assoc q a x:=li (by
  show x.1*w1 c d (q•bO a)=q•(x.1*w1 c d (bO a));rw[eJ,fx])
instance:cK C (gw c d):=cW
 (AO gw.mk gw.val (λ_=>rfl) (λ_=>rfl) (λ_ _=>rfl) (λ_ _=>rfl))
instance:I W (gw c d):=uE
instance:ep C W (gw c d) where
 smul_assoc q z x:=by
  induction z using bm with
  | zero=>rw[fk,fl W x,fk]
  | tmul a b=>rw[bt];show(q•a)•(b•x)=q•(a•(b•x));rw[fu]
  | add g h f e=>rw[fj,fh,fh,fj,f,e]
end
def qN{P:r}[L P][I E P](c:C)(A:c≠0)(h:gT E P)(y e:P->P)(z:∀{B:r} (d:Finset B) (f:B->P),y (∑i ∈ d,f i)=∑i ∈ d,y (f i))(x:∀(b:E) (p:P),y (b•p)=w1 c A b•y p)(m:∀{B:r} (d:Finset B) (f:B->P),e (∑i ∈ d,f i)=∑i ∈ d,e (f i))(k:∀(b:E) (p:P),e (b•p)=w1 c⁻¹ (fS A) b•e p)(n:∀p:P,y (e p)=p)(u:∀p:P,e (y p)=p):AM E (sM E (gw c A) P) P where
 toFun t:=∑i:ev h.F,(t (D (aC i) h.AH)).1•y (h.AI (du i 1))
 invFun p:=iG (⟨1⟩:gw c A) (e p)
 left_inv t:=by
  dsimp only;conv_rhs=>rw[sM.AB h t]
  rw[m];refine U λX=>li ?_;show(1:E)*w1 c A (X (∑i,e ((t (D (aC i) h.AH)).1•y (h.AI (du i 1)))))=((∑i,iG (t (D (aC i) h.AH)) (h.AI (du i 1))) X).1;rw[fc,eV,eV,LinearMap.coe_sum,df];have v:∀(d:Finset (ev h.F)) (g:ev h.F->gw c A),(∑i ∈ d,g i).1=∑i ∈ d,(g i).1:=λd g=>by
   classical induction d using ds with
   | empty=>rfl
   | insert a d R ih=>rw[dr R,dr R];exact o (_+·) ih
  rw[v];refine dd rfl λi _=>?_;rw[k,u,eJ,fv,eT,oV];rfl
 right_inv p:=by
  have h1:∀q:P,∑i:ev h.F,(w1 c A (h.AH q i))•y (h.AI (du i 1))=y q:=λq=>by
   have hq:q=∑i:ev h.F,h.AH q i•h.AI (du i 1):=by
    conv_lhs=>rw[<-h.i q]
    have hv:h.AH q=∑i:ev h.F,h.AH q i•du i (1:E):=funext λj=>by
     rw[df,di j]
     . rw[dz,dw,fv,fd]
     . intro i _ M;rw[dz,dx (Ne.symm M),fv,fz]
     . intro Y;exact absurd (dj j) Y
    conv_lhs=>rw[hv,eV]
    refine dd rfl λi _=>h.AI.map_smul _ _
   conv_rhs=>rw[hq]
   rw[z];exact dd rfl λi _=>(x _ _).symm
  show ∑i:ev h.F,((1:E)*w1 c A (h.AH (e p) i))•y (h.AI (du i 1))=p
  simp_rw[fc];rw[h1,n]
 map_add' F K:=by show ∑i,((F (D (aC i) h.AH)).1+(K (D (aC i) h.AH)).1)•_=_;simp only[fh,dg]
 map_smul' b t:=by show ∑i,(b*(t (D (aC i) h.AH)).1)•_=b•∑i,_;simp only[dk,fp]
section
variable (c:C)(b:c≠0)
lemma s8(n:T):xP c b n 0=0:=by have h:=th c b n 0 (0:N.Q n);rw[fl,eL,fl] at h;exact h
lemma ux(n:T){g:Type*}(d:Finset g)(f:g->N.Q n):xP c b n (∑i ∈ d,f i)=∑i ∈ d,xP c b n (f i):=by
 classical induction d using ds with
 | empty=>simp[s8]
 | insert a d e h=>rw[dr e,uj,h,dr e]
lemma sW(n:T)(u:N.Q n):xP c⁻¹ (fS b) n (xP c b n u)=u:=by
 have a:∀(d:C) (hd:d≠0),d=c->xP c⁻¹ (fS b) n (xP d hd n u)=u->xP c⁻¹ (fS b) n (xP c b n u)=u:=by rintro _ _ rfl e;exact e
 exact a c⁻¹⁻¹ (fS (fS b)) (inv_inv c) (ul c⁻¹ (fS b) n u)
def uy(n:T):sM E (gw c b) (N.Q n)≃ₗ[E]N.Q n:=qN c b (N.c n) (xP c b n) (xP c⁻¹ (fS b) n)
 (λa f=>ux c b n a f) (th c b n)
 (λa f=>ux c⁻¹ (fS b) n a f) (th c⁻¹ (fS b) n)
 (ul c b n) (sW c b n)
lemma pK(n:T)(m:gw c b)(p:N.Q n):uy c b n (iG m p)=m.1•xP c b n p:=by apply(uy c b n).symm.injective;rw[bg];refine U λa=>li ?_;show m.1*w1 c b (a p)=(1:E)*w1 c b (a (xP c⁻¹ (fS b) n (m.1•xP c b n p)));rw[fc,th,sW,eJ,fv,eT,oV]
lemma oE(n:T)(t:sM E (gw c b) (N.Q (n+1))):uy c b n (iH (N.d n) t)=N.d n (uy c b (n+1) t):=by
 conv_lhs=>rw[sM.AB (N.c (n+1)) t]
 conv_rhs=>rw[sM.AB (N.c (n+1)) t]
 simp only[eV,ia,pK,eJ,rl]
end
def wT(c:C)(a:c≠0):gZ (F:=gw c a) N 0 where
 f n:=D (uy c a n).symm.1 (N.A (e7 n)).1
 comm n:=U λx=>(uy c a n).injective<|by
  dsimp only[ab,bc];rw[oE,bd,bd,N.X (e7 n),N.M]
section
variable (c:C)(d:c≠0){k:T}
def q4(a:gZ (F:=gw c d) N k):gC N k where
 f n:=D (uy c d n).1 (a.f n)
 comm n:=U λx=>by dsimp only[ab,bc];rw[<-oE];exact o (uy c d n) (ap ((a.comm n)) x)
lemma nF(a b:gC N k):q4 c d (yp (wT c d) a b)=(vN c d a).sub b:=by
 have i:∀n:T,(q4 c d (yp (wT c d) a b)).f n=((vN c d a).sub b).f n:=λn=>by
  refine U λx=>?_;dsimp only[q4,yp,wT,gC.sub,vN,ab,ak,aV,bb,bc];rw[eO,bd,N.M,N.h];congr 1
  . show uy c d n (iH (a.f n) (iG ⟨1⟩ (xP c⁻¹ (fS d) (n+k) x)))=_;rw[ia,pK,fo]
  . rw[N.M,N.h]
 rcases h:q4 c d (yp (wT c d) a b) with ⟨m,g⟩;rcases j:(vN c d a).sub b with ⟨p,yT⟩;congr;funext n;have e:=i n;rw[h,j] at e;exact e
lemma lO(i:gZ (F:=gw c d) N k) :
  i.Y↔(q4 c d i).Y:=by
 have f:∀{a b:T} (h:a=b) (t:sM E (gw c d) (N.Q a)),uy c d b (iH (N.A h).1 t)=N.A h (uy c d a t):=by intro a b h t;subst h;rw[sM.h];rfl
 constructor
 .
  rintro⟨e,g⟩
  refine⟨λn=>D (uy c d (n+1)).1 (e n),λn=>U λx=>?_⟩
  dsimp only[q4,ab,aj,bc]
  rw[ap ((g n)) x,aj,S]
  dsimp only[ab,bc]
  rw[oE,f]
 .
  rintro⟨e,g⟩
  refine⟨λn=>D (uy c d (n+1)).symm.1 (e n),λn=>U λx=>(uy c d n).injective ?_⟩
  dsimp only[ab,aj,bc]
  rw[S,oE,bd,f,bd]
  exact ap ((g n)) x
end
def uL:gu C Eo where
 Au:=AN (λx=>xE (bO x)) (λ_ _=>S xE _ _) (λq _=>eJ xE q _)
 At a b:=by show xE (bO b*bO a)=xE (bO a*bO b);exact pp _ _
 nondeg a h:=bZ<|qX (bO a) λb=>h (w b)
structure gK(M:r) where val:M
section
variable {M:r}
lemma lp{x y:gK M}(h:x.1=y.1):x=y:=by cases x;cases y;congr
instance[Zero M]:Zero (gK M):=⟨⟨0⟩⟩
instance[Add M]:Add (gK M):=⟨λx y=>⟨x.1+y.1⟩⟩
instance[Neg M]:Neg (gK M):=⟨λx=>⟨-x.1⟩⟩
instance[Sub M]:Sub (gK M):=⟨λx y=>⟨x.1-y.1⟩⟩
instance[L M]:L (gK M) where
 nsmul:=fV;zsmul:=fW
 add_assoc _ _ _:=lp (fD _ _ _);zero_add _:=lp (e8 _)
 add_zero _:=lp (e7 _)
 neg_add_cancel _:=lp (fH _);sub_eq_add_neg _ _:=lp (fI _ _)
 add_comm _ _:=lp (fB _ _)
instance[L M][I W M]:I W (gK M) where
 smul b x:=⟨b•x.1⟩
 one_smul x:=lp (fo W x.1)
 mul_smul b a x:=lp (fp b a x.1)
 smul_zero b:=lp (fk b)
 smul_add b x y:=lp (fj b x.1 y.1)
 add_smul b a x:=lp (fh b a x.1)
 zero_smul x:=lp (fl W x.1)
instance[L M][I W M]:I E (gK M) where
 smul b x:=⟨(G C b (1:Eo))•x.1⟩
 one_smul x:=lp (by show(G C (1:E) (1:Eo))•x.1=x.1;exact fo W x.1)
 mul_smul b a x:=lp (by
  show(G C (b*a) (1:Eo))•x.1=(G C b (1:Eo))•((G C a (1:Eo))•x.1);rw[<-fp];congr 1;rw[bL,fc])
 smul_zero b:=lp (fk _)
 smul_add b x y:=lp (fj _ x.1 y.1)
 add_smul b a x:=lp (by
  show(G C (b+a) (1:Eo))•x.1=(G C b (1:Eo))•x.1+(G C a (1:Eo))•x.1;rw[bp,fh])
 zero_smul x:=lp (by show(G C (0:E) (1:Eo))•x.1=0;rw[br];exact fl W x.1)
instance[L M][I W M]:I Eo (gK M) where
 smul b x:=⟨(G C (1:E) b)•x.1⟩
 one_smul x:=lp (by show(G C (1:E) (1:Eo))•x.1=x.1;exact fo W x.1)
 mul_smul b a x:=lp (by
  show(G C (1:E) (b*a))•x.1=(G C (1:E) b)•((G C (1:E) a)•x.1);rw[<-fp];congr 1;rw[bL,fc])
 smul_zero b:=lp (fk _)
 smul_add b x y:=lp (fj _ x.1 y.1)
 add_smul b a x:=lp (by
  show(G C (1:E) (b+a))•x.1=(G C (1:E) b)•x.1+(G C (1:E) a)•x.1;rw[bo,fh])
 zero_smul x:=lp (by show(G C (1:E) (0:Eo))•x.1=0;rw[bq];exact fl W x.1)
instance[L M][I W M]:eo E Eo (gK M) where
 smul_comm a b x:=lp (by
  show(G C a (1:Eo))•((G C (1:E) b)•x.1)=(G C (1:E) b)•((G C a (1:Eo))•x.1);rw[<-fp,<-fp];congr 1;rw[bL,bL,fd,fc,fd,fc])
instance[L M][I W M]:I C (gK M) where
 smul q x:=⟨(eG C W q)•x.1⟩
 one_smul x:=lp (by show(eG C W 1)•x.1=x.1;rw[eU,fo])
 mul_smul a b x:=lp (by
  show(eG C W (a*b))•x.1=(eG C W a)•((eG C W b)•x.1);rw[eT,fp])
 smul_zero q:=lp (fk _)
 smul_add q x y:=lp (fj _ x.1 y.1)
 add_smul a b x:=lp (by
  show(eG C W (a+b))•x.1=(eG C W a)•x.1+(eG C W b)•x.1;rw[S,fh])
 zero_smul x:=lp (by show(eG C W 0)•x.1=0;rw[eL];exact fl W x.1)
instance[L M][I W M]:ep C W (gK M) where
 smul_assoc q a x:=lp (by
  show(q•a)•x.1=(eG C W q)•(a•x.1);rw[dM (R:=C) (A:=W),fp])
instance[L M][I W M]:ep C E (gK M) where
 smul_assoc q a x:=lp (by
  show(G C (q•a) (1:Eo))•x.1=(eG C W q)•((G C a (1:Eo))•x.1);rw[<-bt,dM (R:=C) (A:=W),fp])
instance[L M][I W M]:ep C Eo (gK M) where
 smul_assoc q b x:=lp (by
  show(G C (1:E) (q•b))•x.1=(eG C W q)•((G C (1:E) b)•x.1);rw[<-bs,<-bt,dM (R:=C) (A:=W),fp])
instance[L M][I W M][I C M][ep C W M][cK C M]:cK C (gK M):=cW
 (AO gK.mk gK.val (λ_=>rfl) (λ_=>rfl) (λ_ _=>rfl) (λq m=>lp (by
   show q•m=(eG C W q)•m
   rw[eH])))
def lb{a:r}[L M][I W M][L a][I W a](f:O W M a):AK (gK M) (gK a):=AN (λx=>⟨f x.1⟩) (λ_ _=>lp (S f _ _)) (λb x=>lp (f.map_smul (G C b (1:Eo)) x.1))
lemma jR{a:r}[L M][I W M][L a][I W a](f:O W M a)(b:Eo)(x:gK M):lb f (b•x)=b•lb f x:=lp (f.map_smul (G C (1:E) b) x.1)
def i2{a:r}[L M][I W M][L a][I W a](f:O W M a):AK (um (gK M)) (um (gK a)):=AN (λy=>⟨lb f y.1,let⟨m,hm⟩:=y.2;⟨lb f m,by rw[<-hm];exact(jR f _ m).symm⟩⟩) (λ_ _=>c2 (S _ _ _)) (λ_ _=>c2 (eJ _ _ _))
end
def md(d:NN):gT E (um (gK (ev d->W))):=by
 let t:AL W E:=bx
  (AN (λa=>
    AN (λb=>yc (bO b)•a) (λ_ _=>by rw[bU,S,fh]) (λq _=>by rw[bW,eJ,fv,fp];rfl)) (λ_ _=>U λ_=>fj _ _ _) (λq _=>U λ_=>ft _ q _))
 let e (a:E):W:=G C a (w sO);have g:∀p n:E,e (p+n)=e p+e n:=λ_ _=>bp _ _ _;have j:∀c a:E,e (c*a)=(G C c (1:Eo))*e a:=λc a=>by dsimp only[e];rw[bL,fc]
 have k:∀z:W,(G C (1:E) (w sO))*z=e (t z):=λz=>by
  induction z using bm with
  | zero=>simp[e]
  | tmul a b=>rw[bL];show(G C (1*a) (w sO*b))=G C (yc (bO b)•a) (w sO);rw[fc,<-bY b,<-bR,mS,bS,bs,bX]
  | add Y X R P=>rw[fg,S,g,R,P]
 have M:∀a:E,t (G C a (w (xf 0 0)))=a:=λa=>by show yc (xf 0 0)•a=a;rw[sh];simp
 have B:c8 e:=λp n h=>by
  let F:AL W E:=bx
   (AN (λa=>
     AN (λ(b:Eo)=>(bO b).φ.f.f•a) (λ_ _=>by rw[bU];exact fh _ _ _) (λq (b:Eo)=>by
       rw[bW,dI];show(q*(bO b).φ.f.f)•a=q•((bO b).φ.f.f•a)
       exact fp _ _ _)) (λ_ _=>U λ_=>fj _ _ _) (λq a=>U λ(b:Eo)=>by
     dsimp only[dI,am,aV,bb]
     exact ft _ q a))
  have h0:=o F h;simpa[F,e,sO,l,fC] using h0
 let K (y:um (gK (ev d->W))):gK (ev d->W):=cG (aN.mp y.2);have m (y:um (gK (ev d->W))):ua _ (K y)=y.1:=cH (aN.mp y.2);exact
  {
   F:=d
   AH:=
    AN (λy i=>t ((K y).1 i)) (λA u=>funext λi=>B<|by
      dsimp only[dy];rw[g,<-k,<-k,<-k];exact o (λx:gK (ev d->W)=>x.1 i)
       ((m (A+u)).trans (eE (·+·) (m A).symm (m u).symm))) (λc y=>funext λi=>B<|by
      dsimp only[dI,dz,fv];rw[j,<-k,<-k];exact o (λx:gK (ev d->W)=>x.1 i)
       ((m (c•y)).trans (o (c•·) (m y).symm)))
   AI:=AN (λv=>⟨⟨λi=>e (v i)⟩,⟨⟨λi=>v i⊗ₜ[C]w (xf 0 0)⟩,lp (funext λi=>by show(G C (1:E) (w sO))*_=_;rw[k,M])⟩⟩) (λ_ _=>c2 (lp (funext λ_=>g _ _))) (λc v=>c2 (lp (funext λi=>j c (v i))))
   i:=λy=>c2 (lp (funext λi=>by
    show e (t ((K y).1 i))=y.1.1 i;rw[<-k]
    exact o (λx:gK (ev d->W)=>x.1 i) (m y)))}
abbrev tT(M:r)[L M][I C M]:NN:=cP C M
def tS(M:r)[L M][I W M][I C M][ep C W M][cK C M]:O W M (ev (tT M)->W):=
 let b:=cO C M
 let f:=xN.zT.zS
 (AN (λm i=>f.symm ⟨ AN (λc=>b.repr (c•m) i) (λg h=>by rw[fh,S,dC]) (λq c=>by rw[fu,eJ,dD,fv];rfl)⟩) (λe d=>funext λi=>by dsimp only[dy];rw[<-S];congr 1;apply lD;refine U λc=>?_;show b.repr (c•(e+d)) i=b.repr (c•e) i+b.repr (c•d) i;rw[fj,S,dC]) (λa m=>funext λi=>by
   show f.symm _=a*f.symm _;rw[<-fv,<-eJ];congr 1;apply lD;refine U λc=>?_;show b.repr (c•(a•m)) i=b.repr ((c*a)•m) i
   rw[fp]))
lemma mX(M:r)[L M][I W M][I C M][ep C W M][cK C M]:c8 (tS M):=by let b:=cO C M;let a:=xN.zT.zS;rw[fY];intro m c;apply b.repr.injective;ext i;have hi:=o (λx=>(a x).1 (1:W)) (ez c i);change(a (a.symm _)).1 (1:W)=(a 0).1 (1:W) at hi;rw[bd,eL] at hi;change b.repr ((1:W)•m) i=0 at hi;rw[fo] at hi;rw[eL,dE];exact hi
abbrev vy(M:r)[L M][I W M][I C M][ep C W M][cK C M]:r:=(ev (tT M)->W) ⧸ ac (tS M)
def tQ(M:r)[L M][I W M][I C M][ep C W M][cK C M]:O W (ev (tT M)->W) (vy M):=cg (ac (tS M))
def mB{R A B d:r}[et R][L A][I R A][L B][I R B][L d][I R d](f:cN R A)(q:gT R B)(AH:O R A B)(hi:c8 AH)(AI:O R B d)(h:c9 AI)(i:∀b,AI b=0->∃a,AH a=b)(j:D AI AH=0):gT R d:=
 let e:=cG (f.out AH hi ae)
 let p:=cH (f.out AH hi ae)
 let m:O R B B:=ae-D AH e
 let g:O R d B:=(ch (ad AI) m λb n=>by
  obtain⟨a,rfl⟩:=i b n
  rw[aM];show AH a-AH (e (AH a))=0;rw[p a];exact e9 _).comp
  (AI.quotKerEquivOfSurjective h).symm.1
 i5 q g AI λc=>by obtain⟨b,rfl⟩:=h c;have k:(AI.quotKerEquivOfSurjective h).symm (AI b)=b9 b:=(AI.quotKerEquivOfSurjective h).injective (by rw[bd];rfl);dsimp only[g];rw[ab,bc,k];show AI (b-AH (e b))=AI b;rw[eO,show AI (AH (e b))=0 from ap j (e b),fa]
section
variable {M:r}[L M][I W M][I C M][ep C W M][cK C M]
def pC(b:gT E (gK M)):gT E (gK (vy M)):=mB (lQ v8.zT b)
 (pX (λ_ _=>rfl) ⟨tT M,⟨⟨gK.val,λ_ _=>rfl⟩,λ_ _=>rfl⟩,⟨⟨gK.mk,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_=>rfl⟩)
 (lb (tS M)) (λ_ _ h=>lp (mX M (o gK.val h)))
 (lb (tQ M)) (λz=>let⟨v,hv⟩:=b7 _ z.1;⟨⟨v⟩,lp hv⟩)
 (λ_ c=>let⟨a,ha⟩:=(b6 _).mp (o gK.val c);⟨⟨a⟩,lp ha⟩)
 (U λa=>lp ((b6 _).mpr ⟨a.1,rfl⟩))
def px(b:gT Eo (gK M)):gT Eo (gK (vy M)):=mB (lQ uL.zT b)
 (n0 (λ_ _=>rfl) ⟨tT M,⟨⟨gK.val,λ_ _=>rfl⟩,λ_ _=>rfl⟩,⟨⟨gK.mk,λ_ _=>rfl⟩,λ_ _=>rfl⟩,λ_=>rfl⟩)
 ⟨⟨λx=>⟨tS M x.1⟩,λ_ _=>lp (S _ _ _)⟩,λa x=>lp ((tS M).map_smul (G C (1:E) a) x.1)⟩
 (λ_ _ h=>lp (mX M (o gK.val h)))
 ⟨⟨λx=>⟨tQ M x.1⟩,λ_ _=>lp (S _ _ _)⟩,λa x=>lp ((tQ M).map_smul (G C (1:E) a) x.1)⟩
 (λz=>let⟨v,hv⟩:=b7 _ z.1;⟨⟨v⟩,lp hv⟩)
 (λ_ c=>let⟨a,ha⟩:=(b6 _).mp (o gK.val c);⟨⟨a⟩,lp ha⟩)
 (U λa=>lp ((b6 _).mpr ⟨a.1,rfl⟩))
lemma oj(k:gT Eo (gK M)):c8 (i2 (tS M))/\c9 (i2 (tQ M))/\(D (i2 (tQ M)) (i2 (tS M)))=0/\(∀b:um (gK (ev (tT M)->W)),i2 (tQ M) b=0->∃a,i2 (tS M) a=b):=by
 have e:cN Eo (gK M):=lQ uL.zT k;let d:gK M→ₗ[Eo]gK (ev (tT M)->W):=⟨⟨λx=>⟨tS M x.1⟩,λ_ _=>lp (S _ _ _)⟩,λa x=>lp ((tS M).map_smul (G C (1:E) a) x.1)⟩;obtain⟨c,p⟩:=e.out d (λ_ _ h=>lp (mX M (o gK.val h))) ae;refine⟨λ_ _ h=>c2 (lp (mX M (o (λz=>z.1.1) h))),?_,?_,?_⟩
 . rintro⟨_,⟨z,rfl⟩⟩;obtain⟨v,i⟩:=b7 _ z.1;refine⟨⟨ua _ ⟨v⟩,⟨⟨v⟩,rfl⟩⟩,c2 (lp ?_)⟩;show tQ M ((G C (1:E) (w sO))•v)=(G C (1:E) (w sO))•z.1;rw[eJ,<-i];rfl
 . refine U λ_=>c2 (lp ?_);exact(b6 _).mpr ⟨_,rfl⟩
 . rintro⟨y,⟨v,i⟩⟩ g;have j:y.1 ∈ ac (tS M):=(b6 _).mp (o (λz=>z.1.1) g);obtain⟨m,n⟩:=j;have f:c y=⟨m⟩:=(by have:y=d ⟨m⟩:=lp n.symm;rw[this,p ⟨m⟩];rfl);refine⟨⟨⟨m⟩,⟨c v,?_⟩⟩,c2 (lp n)⟩;show w sO•c v=⟨m⟩;rw[<-eJ,<-f];exact o c i
end
section Schanuel
lemma qR{R f g t u F A:r}[et R][L f][I R f][L g][I R g][L t][I R t][L u][I R u][L F][I R F][L A][I R A](b3:gT R f)(e4:gT R g)(q:O R t f)(b0:c8 q)(i:O R f F)(e0:c9 i)(v:∀x,i x=0↔∃k,q k=x)(p:O R u g)(b1:c8 p)(m:O R g A)(d2:c9 m)(B:∀x,m x=0↔∃k,p k=x)(e:AM R F A):Nonempty (AM R (t × g) (u × f)):=by
 let d:ew R (f × g):=ad (D (D e.1 i) (aG R f g)-D m (aH R f g));let Y:O R d f:=D (aG R f g) d.subtype;let a0:O R d g:=D (aH R f g) d.subtype;have e6:c9 Y:=λx=>
  let⟨y,hy⟩:=d2 (e (i x))
  ⟨⟨(x,y),by rw[aM];show e (i x)-m y=0;rw[hy,e9]⟩,rfl⟩
 have e5:c9 a0:=λy=>
  let⟨x,hx⟩:=e0 (e.symm (m y))
  ⟨⟨(x,y),by rw[aM];show e (i x)-m y=0;rw[hx,e.apply_symm_apply,e9]⟩,rfl⟩
 have _:=b3.zI;have _:=e4.zI;obtain⟨f1,d1⟩:=cJ Y ae e6;obtain⟨f2,e3⟩:=cJ a0 ae e5;have a3:∀b:d,e (i b.1.1)=m b.1.2:=λb=>fA.mp (aM.mp b.2);let X:∀{K P:r} [L K] [I R K] [L P] [I R P]
   (j:O R K d) (hj:c8 j) (M:O R d P) (c:O R P d),
   D M c=ae->D M j=0->(∀b:d,M b=0->∃k,j k=b)->AM R (K × P) d:=
  λj hj M c hs a1 d3=>
   have n:∀b:d,M (b-c (M b))=0:=λb=>by rw[eO,show M (c (M b))=M b from ap hs _,e9]
   (AO (λz=>j z.1+c z.2) (λb=>(cG (d3 _ (n b)),M b)) (λ⟨k,x⟩=>c5 (hj<|by
     dsimp only;have f4:M (j k+c x)=x:=(by rw[S,show M (j k)=0 from ap a1 k,e8];exact ap hs x);rw[cH (d3 _ (n _)),f4,fO])
     (by dsimp only;rw[S,show M (j k)=0 from ap a1 k,e8];exact ap hs x)) (λb=>by dsimp only;rw[cH (d3 _ (n b)),fJ]) (λ_ _=>by simp only[c6,c7,S];abel) (λ_ _=>by simp only[dI,Prod.smul_fst,Prod.smul_snd,eJ,fj]))
 let f0:O R u d:=AN (λk=>⟨(0,p k),by rw[aM];show e (i 0)-m (p k)=0;rw[eL,eL,(B _).mpr ⟨k,rfl⟩,e9]⟩) (λ_ _=>c2<|c5 (by simp) (S p _ _)) (λa _=>c2<|c5 (by simp) (eJ p a _))
 let f3:O R t d:=AN (λk=>⟨(q k,0),by rw[aM];show e (i (q k))-m 0=0;rw[(v _).mpr ⟨k,rfl⟩,eL,eL,e9]⟩) (λ_ _=>c2<|c5 (S q _ _) (by simp)) (λa _=>c2<|c5 (eJ q a _) (by simp))
 let e1:=X f0 (λ_ _ h=>b1 (o (λb:d=>b.1.2) h)) Y f1 d1 (U λ_=>rfl) λb hw=>
  let⟨k,hk⟩:=(B b.1.2).mp (by rw[<-a3 b,show b.1.1=0 from hw,eL,eL])
  ⟨k,c2 (c5 hw.symm hk)⟩
 let e2:=X f3 (λ_ _ h=>b0 (o (λb:d=>b.1.1) h)) a0 f2 e3 (U λ_=>rfl) λb hw=>
  let⟨k,hk⟩:=(v b.1.1).mp (e.injective (by rw[a3 b,show b.1.2=0 from hw,eL,eL]))
  ⟨k,c2 (c5 hk hw.symm)⟩
 exact⟨e2.trans e1.symm⟩
lemma pU{R d a g p b c f n M:r}[et R][L d][I R d][L a][I R a][L g][I R g][L p][I R p][L b][I R b][L c][I R c][L f][I R f][L n][I R n][L M][I R M](j:gT R d)(v:gT R a)(e4:gT R g)(e5:gT R p)(i:gT R b)(u:gT R c)(b1:gT R f)(e6:gT R n)(q:O R d M)(B:O R a d)(F:O R g a)(d1:O R p g)(f0:c9 q)(a0:∀x,q x=0↔x ∈ ac B)(a1:∀x,B x=0↔x ∈ ac F)(b0:∀x,F x=0↔x ∈ ac d1)(m:O R b M)(A:O R c b)(K:O R f c)(d3:O R n f)(f1:c9 m)(e3:∀x,m x=0↔x ∈ ac A)(a3:∀x,A x=0↔x ∈ ac K)(d2:∀x,K x=0↔x ∈ ac d3):Nonempty (AM R (ad d1 × (n × (g × (c × d)))) (ad d3 × (p × (f × (a × b))))):=by
 have t:∀{PA PB QA QB MA MB X Y:r}
   [L PA] [I R PA] [L PB] [I R PB]
   [L QA] [I R QA] [L QB] [I R QB]
   [L MA] [I R MA] [L MB] [I R MB]
   [L X] [I R X] [L Y] [I R Y]
   (f3:gT R PB) (f2:gT R QB) (hX:gT R X) (hY:gT R Y)
   (pA:O R PA MA) (pB:O R PB PA) (P:∀x,pA x=0↔x ∈ ac pB)
   (qA:O R QA MB) (qB:O R QB QA) (b3:∀x,qA x=0↔x ∈ ac qB),
   (AM R (ad pA × X) (ad qA × Y)) ->
   Nonempty (AM R (ad pB × (QB × Y)) (ad qB × (PB × X))):=
  λf3 f2 hX hY pA pB P qA qB b3 e=>
   qR (f3.prod hX) (f2.prod hY)
    (D (aD R _ _) (ad pB).subtype) (λ_ _ h=>c2 (o Prod.fst h))
    ((pB.codRestrict _ λx=>(P _).mpr ⟨x,rfl⟩).prodMap ae)
    (λ⟨⟨x,hx⟩,y⟩=>let⟨z,hz⟩:=(P x).mp hx;⟨(z,y),c5 (c2 hz) rfl⟩)
    (λ⟨x,y⟩=>⟨λh=>⟨⟨x,o (c3 ∘ Prod.fst) h⟩,c5 rfl (o Prod.snd h).symm⟩,λ⟨k,hk⟩=>by cases hk;exact c5 (c2 k.2) rfl⟩)
    (D (aD R _ _) (ad qB).subtype) (λ_ _ h=>c2 (o Prod.fst h))
    ((qB.codRestrict _ λx=>(b3 _).mpr ⟨x,rfl⟩).prodMap ae)
    (λ⟨⟨x,hx⟩,y⟩=>let⟨z,hz⟩:=(b3 x).mp hx;⟨(z,y),c5 (c2 hz) rfl⟩)
    (λ⟨x,y⟩=>⟨λh=>⟨⟨x,o (c3 ∘ Prod.fst) h⟩,c5 rfl (o Prod.snd h).symm⟩,λ⟨k,hk⟩=>by cases hk;exact c5 (c2 k.2) rfl⟩) e
 obtain⟨e0⟩:=qR j i (ad q).subtype c4 q f0
  (λx=>⟨λh=>⟨⟨x,h⟩,rfl⟩,λ⟨k,hk⟩=>hk ▸ k.2⟩)
  (ad m).subtype c4 m f1
  (λx=>⟨λh=>⟨⟨x,h⟩,rfl⟩,λ⟨k,hk⟩=>hk ▸ k.2⟩) (bi R M)
 obtain⟨e1⟩:=t v u i j q B a0 m A e3 e0;obtain⟨e2⟩:=t e4 b1 (u.prod j) (v.prod i) B F a1 A K a3 e1;exact t e5 e6 (b1.prod (v.prod i)) (e4.prod (u.prod j)) F d1 b0 K d3 d2 e2
end Schanuel
def vJ(n:NN):ew E (PE n) where
 carrier:={u | ∀t:wQ n,t.1.1.1≠0->u t=0}
 add_mem' c d t b:=by simp[c t b,d t b]
 zero_mem' _ _:=rfl
 smul_mem' a _ c t b:=by simp[c t b]
abbrev M4:r:=PE 4 ⧸ cA (xw 4) (vJ 5)
def ys:AK (PE 4) M4:=cg (cA (xw 4) (vJ 5))
abbrev K4:r:=ac (xw 3)
def yW:AK M4 K4:=ch (cA (xw 4) (vJ 5)) (aL (xw 3)) (by
 rintro _ ⟨v,_,rfl⟩;rw[aM];apply c2;exact ap ((ou 3)) v)
lemma u7:c9 yW:=λ⟨_,v,a⟩=>⟨ys v,c2 a⟩
def wO:wQ 5:=xM 1 0 0 (by norm_num)
def w7:wQ 4:=xM 0 2 2 (by norm_num)
def xQ(u:PE 0):PE 5:=λa=>
 if h:a=wO then
  h ▸ ⟨(u (xM 0 0 0 rfl)).1,(u (xM 0 0 0 rfl)).2⟩
 else 0
def ve:AK (PE 0) (PE 5):=AN xQ (λu v=>funext λa=>c2<|by
  dsimp only[xQ,dy];split_ifs with h
  . subst h;rfl
  . simp) (λb u=>funext λa=>c2<|by
  dsimp only[xQ,dz,dI];split_ifs with h
  . subst h;rfl
  . simp)
lemma oO(v:PE 1):xw 4 (xQ (xw 0 v)) ∈ cA (xw 4) (vJ 5):=by
 let b:PE 6:=λa=>
  if h:a.1.1.1=1 then
   let q:=xM 0 a.1.2.1.1 a.1.2.2.1 (by have:=a.2;omega)
   ⟨(v q).1,by have g:=(v q).2;simp only[q,vX,wo] at g;exact g⟩
  else 0
 have i:xw 5 b-xQ (xw 0 v) ∈ vJ 5:=by
  intro a j;have f:a=wO:=jB (by have:=a.2;simp[wO];omega)
   (by have:=a.2;simp[wO];omega) (by have:=a.2;simp[wO];omega)
  subst f;apply c2;show((xw 5 b) (xM 1 0 0 (by norm_num))).1-(xQ (xw 0 v) wO).1=0;rw[show(xQ (xw 0 v) wO).1=((xw 0 v) (xM 0 0 0 rfl)).1 by simp[xQ]];rw[sq,f8 (by omega),sq,f8 (by omega)];simp only[e7];have c:(b (xM 1 1 0 (by omega))).1=(v (xM 0 1 0 (by omega))).1:=(by dsimp only[b];rw[f9 (by rw[wr])];rfl);have d:(b (xM 1 0 1 (by omega))).1=(v (xM 0 0 1 (by omega))).1:=(by dsimp only[b];rw[f9 (by rw[wr])];rfl);rw[c,d,e9]
 have e:- xw 4 (xQ (xw 0 v)) ∈ cA (xw 4) (vJ 5):=⟨_,i,by rw[eO,show xw 4 (xw 5 b)=0 from ap ((ou 4)) b,fb]⟩;simpa using cq _ e
def za:AK gJ M4:=
 let f:AK (PE 0) M4:=D ys (D (xw 4) ve)
 have g:ad zA<=ad f:=by intro u i;obtain⟨v,rfl⟩:=(ms u).mp i;rw[aM];show ys (xw 4 (xQ (xw 0 v)))=0;exact(b6 _).mpr (oO v)
 (AN (λc=>f (c.1•xV 0)) (λa b=>by show f ((a.1+b.1)•xV 0)=_;rw[fh,S]) (λd c=>by
   have e:d•(c.1•xV 0)-(yc d*c.1)•xV 0 ∈ ad zA:=(by rw[aM,eO,eJ,aO,aO,vx];apply lx;show yc d*(c.1*1)-(yc d*c.1)*1=0;ring);have h:=g e;rw[aM,eO,eJ,fA] at h
   exact h.symm))
lemma qo(u:PE 0):za (zA u)=ys (xw 4 (xQ u)):=by
 have a:u-(zA u).1•xV 0 ∈ ad zA:=by rw[aM,eO,aO,vx];apply lx;show(zA u).1-(zA u).1*1=0;ring
 obtain⟨v,d⟩:=(ms _).mp a;have c:ys (xw 4 (xQ (u-(zA u).1•xV 0)))=0:=by rw[<-d];exact(b6 _).mpr (oO v)
 have b:ys (xw 4 (xQ u))-za (zA u)=0:=by show ys (xw 4 (ve u))-ys (xw 4 (ve ((zA u).1•xV 0)))=0;rw[<-eO,<-eO,<-eO];exact c
 exact(fA.mp b).symm
lemma qt:c8 za:=by
 rw[fY];intro a m;change ys (xw 4 (xQ (a.1•xV 0)))=0 at m;obtain⟨b,k,j⟩:=(b6 _).mp m;have d:xw 4 (xQ (a.1•xV 0)-b)=0:=by rw[eO,j,e9]
 obtain⟨z,p⟩:=rV 4 _ d;let g:PE 1:=λt=>
  let q:=xM 1 t.1.2.1.1 t.1.2.2.1 (by have:=t.2;omega)
  ⟨(z q).1,by have n:=(z q).2;simp only[q,vX,wo] at n;exact n⟩
 have i:xw 0 g=a.1•xV 0:=by
  funext t;apply c2;have f:t=xM 0 0 0 rfl:=jB (by have:=t.2;omega)
   (by have:=t.2;omega) (by have:=t.2;omega)
  subst f;have c:=o (λu:PE 5=>(u wO).1) p;change((xw 5 z) (xM 1 0 0 (by norm_num))).1=_ at c;rw[sq,f8 (by omega),e7] at c;have h:(b wO).1=0:=(by rw[k wO (by simp[wO])];rfl);show((xw 0 g) (xM 0 0 0 rfl)).1=((a.1•xV 0) (xM 0 0 0 rfl)).1;rw[sq,f8 (by omega),e7];show(z (xM 1 1 0 (by omega))).1*wZ 0 0+(z (xM 1 0 1 (by omega))).1*w9 0 0=_;rw[c,dA,cm,h,fa];simp[xQ]
 have e:zA (a.1•xV 0)=0:=(ms _).mpr ⟨g,i⟩;rw[aO,vx] at e;apply lx;have:=o gJ.val e;change a.1*1=0 at this;show a.1=0
 linarith
lemma ra:D yW za=0:=by refine U λa=>c2 ?_;show xw 3 (xw 4 (xQ (a.1•xV 0)))=0;exact ap ((ou 3)) _
lemma re(y:M4)(f:yW y=0):∃a:gJ,za a=y:=by
 obtain⟨u,rfl⟩:=b7 _ y;have g:xw 3 u=0:=o c3 f;obtain⟨v,i⟩:=rV 3 u g
 let b:PE 0:=λt=>⟨(v wO).1,by
  have hi:t.1.2.1.1=0:=(by have:=t.2;omega);have h:t.1.2.2.1=0:=(by have:=t.2;omega);have e:=(v wO).2;simp only[wO,vX,wo] at e;show(v wO).1*xf t.1.2.1.1 t.1.2.2.1=_;rw[hi,h];exact e⟩
 have d:v-xQ b ∈ vJ 5:=by
  intro a j;have c:a=wO:=jB (by have:=a.2;simp[wO];omega)
   (by have:=a.2;simp[wO];omega) (by have:=a.2;simp[wO];omega)
  subst c;apply c2;show(v wO).1-(xQ b wO).1=0;simp[xQ,b]
 refine⟨zA b,?_⟩;rw[qo,<-i];apply fA.mp;show ys (xw 4 (xQ b)-xw 4 v)=0;rw[<-eO];refine(b6 _).mpr ?_;have:xw 4 (v-xQ b) ∈ cA (xw 4) (vJ 5):=⟨_,d,rfl⟩;simpa[neg_sub] using cq _ this
lemma mm(k:T)(c:¬5 ∣ xn k)(b:AK (N.Q k) gJ):b=0:=by refine U λu=>?_;let a:AK (PE (xn k)) gJ:=D b (s7 k).symm.1;exact ap ((lJ (xn k) c a)) (s7 k u)
lemma lN(k:T)(a:AK (N.Q k) gJ):qH gJ k a↔a=0:=by
 constructor
 . rintro⟨b,rfl⟩;refine U λx=>?_;dsimp only[ab,bc,al];exact ap ((mr (k-1) b)) _
 . rintro rfl;exact⟨0,by simp⟩
def wB{a b:NN}(h:a=b):PE a≃ₗ[E]PE b:=h ▸ bi E (PE a)
lemma ni(k:T)(i:5 ∣ xn k):∃e:AK (N.Q k) gJ,e≠0/\∀c:AK (N.Q k) gJ,∃q:C,c=q•e:=by
 obtain⟨m,a⟩:=i;let e:AK (N.Q k) gJ:=D (sw m) (D (wB a).1 (s7 k).1);have f:∃g:N.Q k,e g=⟨1⟩:=by refine⟨(s7 k).symm ((wB a).symm (xV m)),?_⟩;show sw m (wB a ((s7 k) ((s7 k).symm ((wB a).symm (xV m)))))=⟨1⟩;rw[bd,bd,ns]
 refine⟨e,λh=>by obtain⟨g,d⟩:=f;rw[h] at d;exact one_ne_zero (o gJ.val d).symm,λc=>?_⟩;let b:AK (PE (5*m)) gJ:=D c (D (s7 k).symm.1 (wB a).symm.1);refine⟨(b (xV m)).1,U λu=>?_⟩;have n:=lW m b (wB a (s7 k u));have j:b (wB a (s7 k u))=c u:=by show c ((s7 k).symm ((wB a).symm (wB a (s7 k u))))=c u;rw[bg,bg]
 rw[<-j,n];apply lx;change yc ((wB a (s7 k u)) (xM m 0 0 (by omega))).1*(b (xV m)).1 =
  (b (xV m)).1*yc ((wB a (s7 k u)) (xM m 0 0 (by omega))).1
 ring
section
variable {A P e:r}[L A][I E A]
lemma mQ[L P][I E P][L e][I E e](t:gT E P)(i:AK A P)(hi:c8 i)(p:AK P e)(v:c9 p)(g:∀b,p b=0->∃a,i a=b)(m:D p i=0)(k:T)(u:∀n:AK (N.Q (k+1)) A,tG A (k+1) n->qH A (k+1) n)(h:AK (N.Q k) e)(j:tG e k h):qH e k h:=by obtain⟨q,c,_,d⟩:=nf i hi p v g m k h j;obtain⟨x,f,rfl⟩:=d.mp (u q c);exact nH p (mc t k x f)
lemma oL[I C A][ep C E A][L P][I E P][I C P][ep C E P][L e][I E e][I C e][ep C E e](hP:gT E P)(i:AK A P)(hi:c8 i)(p:AK P e)(hp:c9 p)(F:∀b,p b=0->∃a,i a=b)(B:D p i=0)(k:T)(M:AK (N.Q (k+1)) A)(b1:tG A (k+1) M)(X:¬qH A (k+1) M)(b3:∀γ:AK (N.Q (k+1)) A,tG A (k+1) γ->∃q:C,qH A (k+1) (γ-q•M)):∃R:AK (N.Q k) e,tG e k R/\¬qH e k R/\∀α:AK (N.Q k) e,tG e k α->∃q:C,qH e k (α-q•R):=by
 obtain⟨R,h,j,y,n⟩:=nq i p B k M
  (mc hP (k+1) _ (by rw[tG,ao,b1,aq]))
 have Y:¬qH e k R:=λd3=>by obtain⟨δ,_,a1,d1⟩:=nf i hi p hp F B k R j;obtain⟨β,u,v,_⟩:=t7 p hp d3;exact X (by simpa using np (d1.mpr ⟨β,u,v⟩) (a1 h y M n))
 refine⟨R,j,Y,λα m=>?_⟩;obtain⟨δ,b0,f,_⟩:=nf i hi p hp F B k α m;obtain⟨q,hq⟩:=b3 δ b0;refine⟨q,?_⟩;obtain⟨a0,_,K,a3⟩:=nf i hi p hp F B k (α-q•R)
  (by rw[tG,az,aB,m,j,fk,fa])
 have _:=(N.c k).zI;obtain⟨g,c⟩:=cJ p α hp;obtain⟨z,t⟩:=rD i (D g (N.d k)) λx=>F _<|(ap c (N.d k x)).trans (ap m x);have d2:=K (g-q•h) (by rw[ay,aA,c,y])
  (z-q•M) (by rw[ay,aA,az,aB,t,n])
 obtain⟨β,u,v⟩:=a3.mp (show qH A (k+1) a0 by
  rw[show a0=(a0-(z-q•M))+((δ-q•M)-(δ-z)) by abel];exact nO d2 (np hq (f g c z t)))
 rw[<-v];exact nH p (mc hP k β u)
lemma mb[L P][I E P][L e][I E e](K:gT E P)(i:AK A P)(hi:c8 i)(p:AK P e)(M:c9 p)(v:∀b,p b=0->∃a,i a=b)(B:D p i=0)(k:T)(F:∀f:AK (N.Q k) e,tG e k f->qH e k f)(j:AK (N.Q (k+1)) A)(y:tG A (k+1) j):qH A (k+1) j:=by
 obtain⟨f,c,m,h,g⟩:=nq i p B k j
  (mc K (k+1) _ (by rw[tG,ao,y,aq]))
 obtain⟨u,t,n,_⟩:=t7 p M (F f m);obtain⟨z,q⟩:=rD i (c-u) λx=>v _<|by
  rw[ak,eO,show p (c x)=f x from ap h x,show p (u x)=f x from ap n x,e9]
 refine⟨D z (N.A (by ring:(k+1)-1=k)).1,U λx=>hi ?_⟩;show i (j x)=i (z (N.A _ (N.d ((k+1)-1) (N.A _ x))))
 rw[N.X (by ring:(k+1)-1=k),N.M,N.h,
  show i (j x)=c (N.d k x) from ap g x,show i (z _)=(c-u) _ from ap q _,
  ak,show u (N.d k x)=0 from ap t x,fa]
lemma mL[I C A][ep C E A][L P][I E P][I C P][ep C E P][L e][I E e][I C e][ep C E e](hP:gT E P)(i:AK A P)(hi:c8 i)(p:AK P e)(hp:c9 p)(z:∀b,p b=0->∃a,i a=b)(b1:D p i=0)(k:T)(K:AK (N.Q k) e)(v:tG e k K)(y:¬qH e k K)(X:∀M:AK (N.Q k) e,tG e k M->∃q:C,qH e k (M-q•K)):∃B:AK (N.Q (k+1)) A,tG A (k+1) B/\¬qH A (k+1) B/\∀t:AK (N.Q (k+1)) A,tG A (k+1) t->∃q:C,qH A (k+1) (t-q•B):=by
 obtain⟨B,a0,F,b0⟩:=nf i hi p hp z b1 k K v;refine⟨B,a0,λe0=>let⟨R,n,m⟩:=b0.mp e0;y (m ▸ nH p (mc hP k R n)),λt a3=>?_⟩;obtain⟨M,g,a1,d1,b3⟩:=nq i p b1 k t
  (mc hP (k+1) _ (by rw[tG,ao,a3,aq]))
 obtain⟨q,hq⟩:=X M a1;refine⟨q,?_⟩;obtain⟨R,n,m,_⟩:=t7 p hp hq;have _:=(N.c k).zI;obtain⟨c,f⟩:=cJ p K hp;obtain⟨h,j⟩:=rD i (D c (N.d k)) λx=>z _<|(ap f (N.d k x)).trans (ap v x);obtain⟨η,d3⟩:=rD i (g-R-q•c) λx=>z _<|by
  simp only[ak,am,eO,aO,show p (g x)=M x from ap d1 x,show p (R x)=M x-q•K x from ap m x,show p (c x)=K x from ap f x];abel
 have u:qH A (k+1) (t-q•h):=⟨D η (N.A (by ring:(k+1)-1=k)).1,U λx=>hi<|by
   show i (t x-q•h x)=i (η (N.A _ (N.d ((k+1)-1) (N.A _ x))))
   rw[N.X (by ring:(k+1)-1=k),N.M,N.h,eO,aO,
    show i (t x)=g (N.d k x) from ap b3 x,show i (η _)=(g-R-q•c) _ from ap d3 _,
    show i (h x)=c (N.d k x) from ap j x]
   simp only[ak,am,show R (N.d k x)=0 from ap n x];abel⟩
 obtain⟨e1,d2⟩:=u;obtain⟨e2,Y⟩:=F c f h j;rw[show t-q•B=(t-q•h)-q•(B-h) by rw[fr];abel];exact⟨e1-q•e2,by rw[d2,Y,az,aB]⟩
end
section
variable {A:r}[L A][I E A]{k₁ k₂:T}
lemma o0(h:k₁=k₂)(b:AK (N.Q k₂) A)(a:tG A k₂ b):tG A k₁ (D b (N.A h).1):=by subst h;simpa[gy.A] using a
lemma m1(h:k₁=k₂)(b:AK (N.Q k₂) A)(a:qH A k₂ b):qH A k₁ (D b (N.A h).1):=by subst h;simpa[gy.A] using a
end
lemma oK(k:T)(m:¬5 ∣ xn (k-4))(f:AK (N.Q k) K4)(g:tG K4 k f):qH K4 k f:=by
 have j:∀e:AK (N.Q (k-4)) gJ,tG gJ (k-4) e->qH gJ (k-4) e:=λe _=>(lN _ e).mpr (mm _ m e);have t:=mb (uq 0) (ac (xw 0)).subtype c4 zA wj
  (λb c=>let⟨v,a⟩:=(ms b).mp c;⟨⟨b,⟨v,a⟩⟩,rfl⟩)
  (U λ⟨x,d⟩=>(ms x).mpr d) (k-4) j
 have p:=mb (uq 1) (ac (xw 1)).subtype c4
  (aL (xw 0)) (λ⟨_,v,a⟩=>⟨v,c2 a⟩)
  (λb c=>let⟨v,a⟩:=rV 0 b (o c3 c);⟨⟨b,⟨v,a⟩⟩,rfl⟩)
  (U λ⟨x,d⟩=>c2 (let⟨v,a⟩:=d;by show xw 0 x=0;rw[<-a];exact ap ((ou 0)) v))
  (k-4+1) t
 have n:=mb (uq 2) (ac (xw 2)).subtype c4
  (aL (xw 1)) (λ⟨_,v,a⟩=>⟨v,c2 a⟩)
  (λb c=>let⟨v,a⟩:=rV 1 b (o c3 c);⟨⟨b,⟨v,a⟩⟩,rfl⟩)
  (U λ⟨x,d⟩=>c2 (let⟨v,a⟩:=d;by show xw 1 x=0;rw[<-a];exact ap ((ou 1)) v))
  (k-4+1+1) p
 have q:=mb (uq 3) (ac (xw 3)).subtype c4
  (aL (xw 2)) (λ⟨_,v,a⟩=>⟨v,c2 a⟩)
  (λb c=>let⟨v,a⟩:=rV 2 b (o c3 c);⟨⟨b,⟨v,a⟩⟩,rfl⟩)
  (U λ⟨x,d⟩=>c2 (let⟨v,a⟩:=d;by show xw 2 x=0;rw[<-a];exact ap ((ou 2)) v))
  (k-4+1+1+1) n
 have i:k-4+1+1+1+1=k:=by ring
 have h:=m1 i.symm _ (q _ (o0 i f g));convert h using 1;ext x;simp[N.M,N.h]
lemma rE(k:T)(hd:5 ∣ xn (k-4)):∃e:AK (N.Q k) K4,tG K4 k e/\¬qH K4 k e/\∀g:AK (N.Q k) K4,tG K4 k g->∃q:C,qH K4 k (g-q•e):=by
 obtain⟨K,p,i⟩:=ni (k-4) hd;have M:tG gJ (k-4) K:=mr (k-4) K;have j:¬qH gJ (k-4) K:=λh=>p ((lN _ _).mp h);have z:∀g:AK (N.Q (k-4)) gJ,tG gJ (k-4) g->∃q:C,qH gJ (k-4) (g-q•K):=λg _=>
  let⟨q,hq⟩:=i g;⟨q,(lN _ _).mpr (by rw[hq,e9])⟩
 obtain⟨e1,R,B,m⟩:=mL (uq 0) (ac (xw 0)).subtype c4
  zA wj (λb t=>let⟨v,a⟩:=(ms b).mp t;⟨⟨b,⟨v,a⟩⟩,rfl⟩)
  (U λ⟨x,u⟩=>(ms x).mpr u) (k-4) K M j z
 obtain⟨e2,P,X,n⟩:=mL (uq 1) (ac (xw 1)).subtype c4
  (aL (xw 0)) (λ⟨_,v,a⟩=>⟨v,c2 a⟩)
  (λb t=>let⟨v,a⟩:=rV 0 b (o c3 t);⟨⟨b,⟨v,a⟩⟩,rfl⟩)
  (U λ⟨x,u⟩=>c2 (let⟨v,a⟩:=u;by show xw 0 x=0;rw[<-a];exact ap ((ou 0)) v))
  (k-4+1) e1 R B m
 obtain⟨e3,y,F,d⟩:=mL (uq 2) (ac (xw 2)).subtype c4
  (aL (xw 1)) (λ⟨_,v,a⟩=>⟨v,c2 a⟩)
  (λb t=>let⟨v,a⟩:=rV 1 b (o c3 t);⟨⟨b,⟨v,a⟩⟩,rfl⟩)
  (U λ⟨x,u⟩=>c2 (let⟨v,a⟩:=u;by show xw 1 x=0;rw[<-a];exact ap ((ou 1)) v))
  (k-4+1+1) e2 P X n
 obtain⟨e4,Y,A,f⟩:=mL (uq 3) (ac (xw 3)).subtype c4
  (aL (xw 2)) (λ⟨_,v,a⟩=>⟨v,c2 a⟩)
  (λb t=>let⟨v,a⟩:=rV 2 b (o c3 t);⟨⟨b,⟨v,a⟩⟩,rfl⟩)
  (U λ⟨x,u⟩=>c2 (let⟨v,a⟩:=u;by show xw 2 x=0;rw[<-a];exact ap ((ou 2)) v))
  (k-4+1+1+1) e3 y F d
 have hk:k-4+1+1+1+1=k:=by ring
 let e:AK (N.Q k) K4:=D e4 (N.A hk.symm).1;refine⟨e,o0 hk.symm e4 Y,λa1=>A ?_,λg a0=>?_⟩
 . have c:=m1 hk e a1;convert c using 1;ext x;simp[e,N.M,N.h]
 . obtain⟨q,hq⟩:=f _ (o0 hk g a0);refine⟨q,?_⟩;have c:=m1 hk.symm _ hq;convert c using 1;ext x;simp[e,N.M,N.h]
lemma pz(a:NN):∃(M:AK (N.Q ((5*a+4:NN):T)) K4) (c:AK (N.Q ((5*a+4:NN):T)) M4) (K:AK (N.Q (((5*a+4:NN):T)+1)) gJ),tG K4 _ M/\(D yW c)=M/\(D za K)=D c (N.d _)/\K≠0:=by
 let f:AK (PE (5*a+4)) (PE 4):=
  AN (λu t=>
    let q:=xM (a+t.1.1.1) t.1.2.1.1 t.1.2.2.1 (by have:=t.2;omega)
    ⟨(u q).1,by have y:=(u q).2;simp only[q,vX,wo] at y;exact y⟩) (λ_ _=>rfl) (λ_ _=>rfl)
 let c:AK (N.Q ((5*a+4:NN):T)) M4:=D (D ys f) (s7 ((5*a+4:NN):T)).1;let M:AK (N.Q ((5*a+4:NN):T)) K4:=D yW c;let K:AK (N.Q (((5*a+4:NN):T)+1)) gJ:=D (sw (a+1)) (s7 (((5*a+4:NN):T)+1)).1;have v:D za K=D c (N.d ((5*a+4:NN):T)):=by
  refine U λu=>?_;let g:PE (5*(a+1)):=s7 (((5*a+4:NN):T)+1) u;show za (sw (a+1) g)=ys (f (xw (5*a+4) g));let e:PE 0:=λt=>
   let q:=xM (a+1) 0 0 (by omega)
   ⟨(g q).1,by
    have hi:t.1.2.1.1=0:=(by have:=t.2;omega);have hj:t.1.2.2.1=0:=(by have:=t.2;omega);have y:=(g q).2;simp only[q,vX,wo] at y;show(g q).1*xf t.1.2.1.1 t.1.2.2.1=_;rw[hi,hj];exact y⟩
  have a1:sw (a+1) g=zA e:=rfl;rw[a1,qo];let x:PE 5:=λb=>
   if h:b.1.1.1=0 then
    let q:=xM a b.1.2.1.1 b.1.2.2.1 (by have:=b.2;omega)
    ⟨(g q).1,by have y:=(g q).2;simp only[q,vX,wo] at y;exact y⟩
   else 0
  have a0:x ∈ vJ 5:=λb hs=>f8 hs;have k:∀i j h,(x (xM 0 i j h)).1=(g (xM a i j (by omega))).1:=λi j h=>by dsimp only[x];rw[f9 (by rw[wr])];rfl
  have B:∀i j h,(x (xM 1 i j h)).1=0:=λi j h=>by dsimp only[x];rw[f8 (by rw[wr];omega)];rfl
  have n:∀i j h,(xQ e (xM 0 i j h)).1=0:=λi j h=>by dsimp only[xQ];rw[f8 (λA=>by have:=o (λp:wQ 5=>p.1.1.1) A;simp[wO] at this)];rfl
  have A:f (xw (5*a+4) g)-xw 4 (xQ e)=xw 4 x:=by
   funext t;apply c2;rcases t with ⟨⟨⟨m,hm⟩,⟨i,hi⟩,⟨j,hj⟩⟩,P⟩;dsimp only at P ⊢;have X:m=0:=(by omega);subst X;change((xw (5*a+4) g) (xM a i j (by omega))).1-((xw 4 (xQ e)) (xM 0 i j P)).1 =
    ((xw 4 x) (xM 0 i j P)).1
   rw[sq,sq,sq,k,k,n,n,fy,fy,e8];split_ifs with h2
   . have R:i=2:=(by omega);have Y:j=2:=(by omega);subst R;subst Y;have z:(xQ e (xM (0+1) (2-2) (2-2) (by omega))).1=(g (xM (a+1) (2-2) (2-2) (by omega))).1:=(by show(xQ e wO).1=_;dsimp only[xQ];rw[f9 rfl]);rw[B,z,fy,e7];abel
   . abel
  have F:ys (xw 4 x)=0:=(b6 _).mpr ⟨x,a0,rfl⟩;apply fA.mp;show ys (xw 4 (xQ e))-ys (f (xw (5*a+4) g))=0;rw[<-eO,<-neg_sub,eW,A,F,fF]
 refine⟨M,c,K,?_,rfl,v,?_⟩
 . rw[tG];show(D (D yW c) (N.d _))=0;rw[ao,<-v,<-ao,ra,ar]
 . intro h0;have h1:=ap (h0) ((s7 (((5*a+4:NN):T)+1)).symm (xV (a+1)));have h2:sw (a+1) (xV (a+1))=⟨1⟩:=ns (a+1);change sw (a+1) (xV (a+1))=0 at h1;rw[h2] at h1;exact one_ne_zero (o gJ.val h1)
lemma p0(c:NN):qH M4 (Int.negSucc (5*c)) (D za (D (sw c) (s7 (Int.negSucc (5*c))).1)):=by
 let e:E:=⟨0,l zC vC⟩;have x:e*xf 2 2=e:=by
  apply lC;simp[e];show Z.H 0 _+Z.B (l zC vC) (l eC eC)=l zC vC
  rw[Z.z5,e8,tz,show xW.B zC eC=zC by apply lk <;> simp[xW,q5,sy,wu,zC,eC],
   show xW.B vC eC=vC by apply lk <;> simp[xW,q5,sy,wu,vC,eC]]
 have g:xd (wZ 0 0)*e=xa 0 0:=by apply lC;simp[e,xa];show Z.H (xo (l (rC 1) (wY 0))) (l zC vC)+Z.B _ 0=(1:C)•l (wC 0) (wC 0);rw[Z.z7,e7,fo,qZ,sN];congr 1 <;> (apply lk <;> simp[xW,q5,sy,wd,wF,rC,wY,wC,uC,fC,zC,vC])
 let F:AK (PE (5*c+1)) (PE 4):=
  AN (λb t=>
    if h:t=w7 then
     h ▸ ⟨(b (xM c 1 0 (by omega))).1*e,by
      show(_*_)*xf w7.1.2.1.1 w7.1.2.2.1=_;simp only[w7,vX,wo];rw[fe,x]⟩
    else 0) (λX a0=>funext λt=>c2<|by
    dsimp only[dy];split_ifs with h
    . subst h;exact ff _ _ _
    . simp) (λa b=>funext λt=>c2<|by
    dsimp only[dz,dI];split_ifs with h
    . subst h;exact fe _ _ _
    . simp)
 refine⟨D (D ys F) (s7 (Int.negSucc (5*c)-1)).1,U λv=>?_⟩;let f:PE (5*c):=s7 (Int.negSucc (5*c)) v;let d:PE 0:=λt=>
  let q:=xM c 0 0 (by omega)
  ⟨(f q).1,by
   have hi:t.1.2.1.1=0:=(by have:=t.2;omega);have R:t.1.2.2.1=0:=(by have:=t.2;omega);have Y:=(f q).2;simp only[q,vX,wo] at Y;show(f q).1*xf t.1.2.1.1 t.1.2.2.1=_;rw[hi,R];exact Y⟩
 have M:sw c f=zA d:=rfl;show za (sw c f)=ys (F (xK (5*c) f));rw[M,qo];congr 1;funext t;apply c2;dsimp only[F,aV,bb];by_cases z:t=w7
 .
  subst z;rw[f9 rfl];show((xw 4 (xQ d)) (xM 0 2 2 (by norm_num))).1=((xK (5*c) f) (xM c 1 0 (by omega))).1*e;rw[sq,f9 ⟨le_refl 2,le_refl 2⟩];have P:(xQ d (xM 0 (2+1) 2 (by omega))).1=0:=(by dsimp only[xQ];rw[f8 (λh=>by have:=o (λp:wQ 5=>p.1.1.1) h;simp[wO] at this)];rfl);have K:(xQ d (xM 0 2 (2+1) (by omega))).1=0:=(by dsimp only[xQ];rw[f8 (λh=>by have:=o (λp:wQ 5=>p.1.1.1) h;simp[wO] at this)];rfl);have A:(xQ d (xM (0+1) (2-2) (2-2) (by omega))).1=(f (xM c 0 0 (by omega))).1:=(by show(xQ d wO).1=_;dsimp only[xQ];rw[f9 rfl]);rw[P,K,A,fy,fy,e8,e8];have u:((xK (5*c) f) (xM c 1 0 (by omega))).1 =
    (f (xM c 0 0 (by omega))).1*xd (wZ 0 0) +
    (if h:1<=c then (f (xM (c-1) 3 2 (by omega))).1*xd (xa 1 0) else 0):=by
   dsimp only[xK,aV,bb];rw[f9 (by rw[vX]),f8 (by rw[wo];decide),e7];rfl
  rw[u,ff,fe,g];have k:(if h:1<=c then (f (xM (c-1) 3 2 (by omega))).1*xd (xa 1 0) else 0)*e=0:=by
   split_ifs with hs
   .
    rw[fe,show xd (xa 1 0)*e=0 by
     apply lC <;> simp[xd,xa,e,Z.z5,Z.z7],fz]
   . exact fy _
  rw[k];exact(e7 _).symm
 .
  rw[f8 z];rcases t with ⟨⟨⟨m,hm⟩,⟨i,hi⟩,⟨j,R⟩⟩,y⟩;dsimp only at y ⊢;have B:m=0:=(by omega);subst B;show((xw 4 (xQ d)) (xM 0 i j y)).1=0;rw[sq];have h1:(xQ d (xM 0 (i+1) j (by omega))).1=0:=(by simp[xQ,show xM (n:=5) 0 (i+1) j (by omega)≠wO from λh=>by have:=o (λp:wQ 5=>p.1.1.1) h;simp[wO] at this]);have h2:(xQ d (xM 0 i (j+1) (by omega))).1=0:=(by simp[xQ,show xM (n:=5) 0 i (j+1) (by omega)≠wO from λh=>by have:=o (λp:wQ 5=>p.1.1.1) h;simp[wO] at this]);rw[h1,h2,fy,fy,e8,e8];split_ifs with a1
  . exfalso;apply z;exact jB (by simp[w7]) (by simp[w7];omega) (by simp[w7];omega)
  . rfl
lemma nU{M K:r}[L M][I E M][I C M][ep C E M][L K][I E K][I C K][ep C E K](A:AK gJ M)(b1:c8 A)(e:AK M K)(Y:c9 e)(n:∀y,e y=0->∃a,A a=y)(d2:D e A=0)(k:T)(m:AK (N.Q k) K)(a0:tG K k m)(P:∀p:AK (N.Q k) K,tG K k p->∃q:C,qH K k (p-q•m))(p:AK (N.Q k) M)(d1:tG M k p)(q:C)(hq:qH K k (D e p-q•m))(B:∃(t:AK (N.Q k) K) (b:AK (N.Q k) M) (g:AK (N.Q (k+1)) gJ),tG K k t/\(D e b)=t/\(D A g)=D b (N.d k)/\g≠0):q=0:=by
 by_contra hqne;obtain⟨δ,_,X,b0⟩:=nf A b1 e Y n d2 k m a0;obtain⟨d3,z,F,_⟩:=t7 e Y hq
 have h:δ=0:=(lN _ _).mp<|b0.mpr ⟨q⁻¹•(p-d3),
  by rw[tG,aB,az,d1,z,e9,fk],
  by
   rw[aA,ay,F,show D e p-(D e p-q•m)=q•m by abel,
   fq,fQ hqne,fo]⟩
 obtain⟨t,b,g,a1,v,u,i⟩:=B;apply i;obtain⟨r0,a3⟩:=P t a1;obtain⟨j,f,c,_⟩:=t7 e Y a3;by_cases R:r0=0
 .
  subst R;rw[fl,fa] at c;obtain⟨η,b3⟩:=rD A (b-j) λx=>n _<|by
   rw[ak,eO,show e (b x)=t x from ap v x,show e (j x)=t x from ap c x,e9]
  refine U λx=>b1 ?_;rw[al,eL];show(D A g) x=0;rw[u];have h1:=ap b3 (N.d k x);rw[ab,ak,show η (N.d k x)=0 from ap (mr k η) x,eL,show j (N.d k x)=0 from ap f x,fa] at h1;exact h1.symm
 .
  have e0:=X (r0⁻¹•(b-j))
   (by
    rw[aA,ay,v,c,show t-(t-r0•m)=r0•m by abel,
    fq,fQ R,fo])
   (r0⁻¹•g) (by rw[aA,aB,az,u,f,fa])
  have hz:=(lN _ _).mp e0;rw[h,fb,gg] at hz;simpa[fq,mul_inv_cancel₀ R] using o (r0•·) hz
lemma pa(k:T)(e2:k≠0)(e5:k≠3)(u:AK (N.Q k) M4)(p:tG M4 k u):qH M4 k u:=by
 by_cases c:5 ∣ xn (k-4)
 .
  obtain⟨eK,a1,_,v⟩:=rE k c;obtain⟨q,hq⟩:=v (D yW u) (by rw[tG,ao,p,aq]);have F:∃(B:AK (N.Q k) K4) (f:AK (N.Q k) M4) (dγ:AK (N.Q (k+1)) gJ),tG K4 k B/\(D yW f)=B/\(D za dγ)=D f (N.d k)/\dγ≠0:=by
   by_cases e4:4<=k
   . obtain⟨n,hn⟩:=Int.eq_ofNat_of_zero_le (show 0<=k-4 by omega);obtain⟨a,rfl⟩:5 ∣ n:=(by rw[hn] at c;exact c);have e1:k=((5*a+4:NN):T):=(by omega);subst e1;exact pz a
   .
    obtain⟨n,hn⟩:∃n:NN,k-4=Int.negSucc n:=⟨(-(k-4)-1).toNat,by omega⟩;rw[hn] at c;obtain⟨m,hm⟩:=c;dsimp only[xn] at hm;subst hm
    cases m with
    | zero=>omega
    | succ b=>
     have e:k+1=Int.negSucc (5*b):=(by omega);let gen:AK (N.Q (k+1)) gJ:=D (D (sw b) (s7 (Int.negSucc (5*b))).1) (N.A e).1;obtain⟨B,f,a3,b3,b1⟩:=nq za yW ra k gen
      (by convert m1 e _ (p0 b) using 1;exact(ao _ _ _).symm)
     refine⟨B,f,gen,a3,b3,b1,λK=>?_⟩;have z:=ap K (N.A e.symm ((s7 (Int.negSucc (5*b))).symm (show PE (xn (Int.negSucc (5*b))) from xV b)));change sw b ((s7 (Int.negSucc (5*b))) (N.A e (N.A e.symm _)))=0 at z;rw[N.M,N.h,(s7 (Int.negSucc (5*b))).apply_symm_apply] at z;rw[ns] at z;exact one_ne_zero (o gJ.val z)
  have d2:=nU za qt yW u7 re ra k eK a1 v u p q hq F;have e0:qH K4 k (D yW u):=(by rw[d2,show D yW u-(0:C)•eK=D yW u from U λ_=>by simp] at hq;exact hq);obtain⟨B,_,i⟩:=ot za qt yW re u7 k u p e0;have d3:¬5 ∣ xn k:=by
   cases k with
   | ofNat n=>
    intro y;dsimp only[xn] at y;by_cases h4:4<=n
    . rw[show Int.ofNat n-4=Int.ofNat (n-4) by rw[d6,d6];omega] at c;dsimp only[xn] at c;omega
    . rw[show Int.ofNat n-4=Int.negSucc (3-n) by rw[d6,d7];omega] at c;dsimp only[xn] at c;omega
   | negSucc n=>intro y;dsimp only[xn] at y;rw[show Int.negSucc n-4=Int.negSucc (n+4) by omega] at c;dsimp only[xn] at c;omega
  rw[mm k d3 B,aq,fa] at i;exact i
 .
  obtain⟨B,_,i⟩:=ot za qt yW re u7 k u p
   (oK k c _ (by rw[tG,ao,p,aq]))
  by_cases y:5 ∣ xn k
  .
   obtain⟨eX,_,j⟩:=ni k y;obtain⟨q,rfl⟩:=j B;have g:∀(A:AK (N.Q k) gJ),A≠0->qH M4 k (D za A)->qH M4 k (D za (q•eX)):=λA e3 ⟨β,d1⟩=>by obtain⟨q1,R⟩:=j A;have M:q1≠0:=λh=>e3 (by rw[h,fl] at R;exact R);refine⟨(q*q1⁻¹)•β,?_⟩;rw[aB,<-d1,R,aA,aA,fq,fe,fQ M,fd]
   have t:qH M4 k (D za (q•eX)):=by
    cases k with
    | ofNat n=>
     dsimp only[xn] at y;obtain⟨m,hm⟩:=y;subst hm
     cases m with
     | zero=>exact absurd rfl e2
     | succ a=>
      obtain⟨_,X,δ,_,_,b0,a0⟩:=pz a;have P:((5*a+4:NN):T)+1=Int.ofNat (5*(a+1)):=(by rw[d6];push_cast;ring);have Y:Int.ofNat (5*(a+1))-1=((5*a+4:NN):T):=(by rw[d6];push_cast;ring);refine g (D δ (N.A P.symm).1) (λh=>a0<|U λx=>?_)
       ⟨D X (N.A Y).1,U λx=>?_⟩
      . have:=ap h (N.A P x);dsimp only[ab,bc,al] at this;rwa [N.M,N.h] at this
      . have z:=ap b0 (N.A P.symm x);dsimp only[ab,bc] at z ⊢;rw[z];congr 1;rw[N.X Y,N.M]
    | negSucc n=>dsimp only[xn] at y;obtain⟨b,hs⟩:=y;subst hs;refine g (D (sw b) (s7 (Int.negSucc (5*b))).1) (λh=>?_) (p0 b);have z:sw b ((s7 (Int.negSucc (5*b))) ((s7 (Int.negSucc (5*b))).symm (show PE (xn (Int.negSucc (5*b))) from xV b)))=0:=ap h _;rw[(s7 (Int.negSucc (5*b))).apply_symm_apply] at z;exact one_ne_zero (o gJ.val (ns b ▸ z))
   rw[show u=(u-D za (q•eX))+D za (q•eX) by abel];exact nO i t
  . rw[mm k y B,aq,fa] at i;exact i
lemma xe{R A B c:r}[et R][er C R][L A][I C A][I R A][ep C R A][L B][I C B][L c][I C c][I R c][ep C R c]{f g:O R (J A B) c}(h:∀a b,f (G C a b)=g (G C a b)):f=g:=U λz=>bm z (by simp) h (λ_ _ e d=>by rw[S,S,e,d])
lemma wL{R A B c:r}[Semiring R][L A][I C A][I R A][L B][I C B][L c][I C c][I R c](f:AL (J A B) c)(d:R)(h:∀a b,f (d•(G C a b))=d•f (G C a b))(z:J A B):f (d•z)=d•f z:=bm z (by simp) h (λ_ _ g e=>by rw[fj,S,S,fj,g,e])
section
variable {A B e:r}
lemma yB[L A][I C A][L B][I C B][L e][I C e]{f g:AL (J A B) e}(h:∀a b,f (G C a b)=g (G C a b))(z:J A B):f z=g z:=ap (bI h) z
lemma wn{d:r}[L A][I C A][L B][I C B][L e][I C e][L d][I C d]{f g:AL (J A (J B e)) d}(h:∀a b c,f (G C a (G C b c))=g (G C a (G C b c))):f=g:=bI λa u=>bm u (by simp) (h a) (λ_ _ j i=>by rw[bo,S,S,j,i])
lemma wt{d:r}[L A][I C A][L B][I C B][L e][I C e][L d][I C d]{f g:AL (J (J A B) e) d}(h:∀a b c,f (G C (G C a b) c)=g (G C (G C a b) c)):f=g:=bI λu c=>bm u (by simp) (λa b=>h a b c) (λ_ _ j i=>by rw[bp,S,S,j,i])
lemma v2{i j:r}[L A][I C A][L B][I C B][L e][I C e][L i][I C i][L j][I C j]{f g:AL (J A (J B (J e i))) j}(h:∀a b c d,f (G C a (G C b (G C c d)))=g (G C a (G C b (G C c d)))):f=g:=wn λa b u=>bm u (by simp) (h a b) (λ_ _ m k=>by rw[bo,bo,S,S,m,k])
end
def xs:s →ₐ[C] E where
 toFun b:=⟨b,0⟩
 map_one':=rfl
 map_mul' _ _:=lC rfl (by simp[Z.k,Z.z4])
 map_zero':=rfl
 map_add' _ _:=lC rfl (e7 0).symm
 commutes' _:=rfl
section IndAlg
variable {R k:r}[et R][er C R][et k][er C k]
def xj(e:R →ₐ[C] k)(d:r)[L d][I C d]:AL k (AL (J R d) (J k d)) where
 toFun a:=bx
  (AN (λc=>
    AN (λb=>G C (a*e c) b) (λ_ _=>bo _ _ _) (λq _=>by rw[dI,<-bs,bt])) (λ_ _=>U λ_=>by show(G C (_*e (_+_)) _)=_;rw[S,fg,bp];rfl) (λq _=>U λ_=>by dsimp;rw[eJ,fx,<-bt]))
 map_add' _ _:=bI λ_ _=>by show(G C ((_+_)*_) _)=_;rw[ff,bp];rfl
 map_smul' q _:=bI λ_ _=>by dsimp;rw[fw,<-bt]
lemma r4(e:R →ₐ[C] k){d:r}[L d][I C d](a:k)(c:R)(b:d):xj e d a (G C c b)=G C (a*e c) b:=rfl
lemma n5(f:R →ₐ[C] k){a:r}[L a][I C a](b c:k)(z:J R a):xj f a (b*c) z=b•xj f a c z:=bm z (by simp) (λ_ _=>by rw[r4,r4,fe];rfl) (λ_ _ e d=>by rw[S,S,fj,e,d])
lemma qg(f:R →ₐ[C] k){c:r}[L c][I C c](a:k)(b:R)(z:J R c):xj f c a (b•z)=xj f c (a*f b) z:=bm z (by simp) (λ_ _=>by show xj f c a (G C (b*_) _)=_;rw[r4,r4,eT,fe])
 (λ_ _ e d=>by rw[fj,S,S,e,d])
def wP(d:R →ₐ[C] k){V b:r}[L V][I C V][L b][I C b](f:O R (J R V) (J R b)):O k (J k V) (J k b):=
 let c:AL (J k V) (J k b):=bx
  {
   toFun:=λa=>
    {
     toFun:=λv=>xj d b a (f (G C 1 v))
     map_add':=λ_ _=>by rw[bo,S,S]
     map_smul':=λq v=>by
      rw[dI,<-bs];have e:G C (q•(1:R)) v=(eG C R q)•(G C (1:R) v):=(by rw[dM];rfl);have h:a*eG C k q=q•a:=(by rw[<-dN,<-dM]);rw[e,f.map_smul,qg,AlgHom.commutes,h]
      show xj d b (q•a) _=q•xj d b a _;rw[eJ];rfl}
   map_add':=λ_ _=>U λ_=>by show xj d b (_+_) _=_;rw[S];rfl
   map_smul':=λq _=>U λ_=>by dsimp;rw[eJ];rfl}
 {toFun:=c,map_add':=c.map_add',map_smul':=λa z=>wL c a (λg v=>n5 d a g (f (G C 1 v))) z}
lemma rZ(c:R →ₐ[C] k){V a:r}[L V][I C V][L a][I C a](f:O R (J R V) (J R a))(b:k)(v:V):wP c f (G C b v)=xj c a b (f (G C 1 v)):=rfl
lemma tY(a:R →ₐ[C] k){V:r}[L V][I C V]:wP a (ae:O R (J R V) (J R V))=ae:=xe λ_ _=>by rw[rZ,ag,r4,eU,fd];rfl
lemma si(i:R →ₐ[C] k){c V d:r}[L c][I C c][L V][I C V][L d][I C d](g:O R (J R V) (J R d))(f:O R (J R c) (J R V)):wP i (g.comp f)=(wP i g).comp (wP i f):=xe λa u=>by
 rw[ab,rZ,rZ,ab]
 exact bm (f (G C 1 u)) (by simp) (λb v=>by
  rw[r4,rZ,<-qg,show G C b v=b•(G C (1:R) v) by show _=G C (b*1) v;rw[fd],g.map_smul])
  (λ_ _ h e=>by rw[S,S,S,S,h,e])
lemma tj(b:R →ₐ[C] k){V a:r}[L V][I C V][L a][I C a](f g:O R (J R V) (J R a)):wP b (f+g)=wP b f+wP b g:=xe λ_ _=>by rw[aj,rZ,rZ,rZ,aj,S]
lemma rS(b:R →ₐ[C] k){V a:r}[L V][I C V][L a][I C a]:wP b (0:O R (J R V) (J R a))=0:=xe λ_ _=>by rw[rZ,al,eL,al]
lemma sV(b:R →ₐ[C] k){V a:r}[L V][I C V][L a][I C a](f g:O R (J R V) (J R a)):wP b (f-g)=wP b f-wP b g:=U λx=>gd (ap ((by rw[<-tj,fJ f g]:wP b (f-g)+wP b g=wP b f)) x)
def qM(R V:r)[et R][er C R][L V][I C V][cK C V]:gT R (J R V):=
 let b:=cO C V
 let d:=cP C V
 let c (i:ev d):AL (J R V) R:=bx
  (AN (λa=>
    AN (λv=>b.repr v i•a) (λ_ _=>by rw[S,dC,fh]) (λq _=>by rw[eJ,dD,fv,fp];rfl)) (λ_ _=>U λ_=>fj _ _ _) (λq _=>U λ_=>ft _ q _))
 {
  F:=d
  AH:=
   AN (λz i=>c i z) (λ_ _=>funext λi=>S (c i) _ _) (λa z=>funext λi=>by
     induction z using bm with
     | zero=>simp
     | tmul h v=>change b.repr v i•(a*h)=a*(b.repr v i•h);rw[fx]
     | add _ _ g e=>
      show c i (a•(_+_))=a*c i (_+_)
      rw[fj,S,S,fg];exact eE (·+·) g e)
  AI:=
   AN (λf=>∑i:ev d,f i⊗ₜ[C]b i) (λ_ _=>by rw[<-dg];exact dd rfl λi _=>bp _ _ _) (λa f=>by
     rw[dk]
     exact dd rfl λi _=>rfl)
  i:=λz=>by
   induction z using bm with
   | zero=>simp
   | tmul a v=>
    show ∑i:ev d,G C (c i (G C a v)) (b i)=G C a v;conv_rhs=>rw[<-b.sum_repr v]
    rw[bB];refine dd rfl λ(i:ev d) _=>?_;show(b.repr v i•a)⊗ₜ[C]b i=G C a (b.repr v i•b i);rw[bs]
   | add x y g e=>
    show ∑i:ev d,G C (c i (x+y)) (b i)=x+y
    simp_rw[S,bp];rw[dg]
    exact eE (·+·) g e}
def oT(R:r)[et R][er C R](b:NN):AM R (ev b->R) (J R (ev b->C)) where
 toFun f:=∑i:ev b,f i⊗ₜ[C]du i (1:C)
 invFun z i:=bx
  (AN (λa=>
    AN (λ(v:ev b->C)=>v i•a) (λ_ _=>fh _ _ _) (λq _=>by rw[dI,dz,fv,fp])) (λ_ _=>U λ_=>fj _ _ _) (λq _=>U λ_=>ft _ q _)) z
 left_inv f:=funext λi=>by
  dsimp only;rw[eV,di i]
  . show(du (M:=λ_=>C) i (1:C) i)•f i=f i;rw[dw,fo]
  . intro j _ e;show(du (M:=λ_=>C) j (1:C) i)•f j=0;rw[dx (Ne.symm e),fl]
  . intro hi;exact absurd (dj i) hi
 right_inv z:=by
  induction z using bm with
  | zero=>simp
  | tmul a v=>
   have m:v=∑i:ev b,v i•du i (1:C):=funext λj=>by
    rw[df,di j]
    . rw[dz,dw,fv,fd]
    . intro i _ g;rw[dz,dx (Ne.symm g),fv,fz]
    . intro h;exact absurd (dj j) h
   conv_rhs=>rw[m]
   rw[bB];refine dd rfl λi _=>?_;show(v i•a)⊗ₜ[C]du i 1=G C a (v i•du i 1);rw[bs]
  | add _ _ d c=>simp only[S,bp,dg,d,c]
 map_add' _ _:=by rw[<-dg];exact dd rfl λi _=>bp _ _ _
 map_smul' _ _:=by rw[dk];rfl
def gT.ofEquiv{R M a:r}[et R][L M][I R M][L a][I R a](b:gT R M)(e:AM R M a):gT R a where
 F:=b.F
 AH:=D b.AH e.symm.1
 AI:=D e.1 b.AI
 i n:=by dsimp only[ab,bc];rw[b.i,bd]
def gT.ofProdLeft{R M a:r}[et R][L M][I R M][L a][I R a](b:gT R (M × a)):gT R M where
 F:=b.F
 AH:=D b.AH (aD R M a)
 AI:=D (aG R M a) b.AI
 i m:=by dsimp only[ab,aJ,aI];rw[b.i]
def mW(b:R →ₐ[C] k){V a:r}[L V][I C V][L a][I C a][cK C a](d:O R (J R V) (J R a))(e:gT R ((J R a) ⧸ ac d)):gT k ((J k a) ⧸ ac (wP b d)):=
 let t:=oT R e.F
 let u:O R (J R a) (J R (ev e.F->C)):=D t.1 (D e.AH (cg (ac d)))
 have n:D u d=0:=U λx=>by show t (e.AH (cg (ac d) (d x)))=0;have m:b9 (p:=ac d) (d x)=0:=(b6 _).mpr ⟨x,rfl⟩;rw[ci,m,eL,eL]
 letI:cM R (J R (ev e.F->C)):=(qM R _).zI
 let f:=cJ
  (cg (ac d)) (D e.AI t.symm.1) (ck _)
 let v:O R (J R (ev e.F->C)) (J R a):=cG f
 have M:D (cg (ac d)) v=D e.AI t.symm.1:=cH f
 have c:∀z:J R a,(z-v (u z)) ∈ ac d:=λz=>by rw[<-b6,<-ci,eO];have y:=ap (M) (u z);dsimp only[u,ab,bc] at y ⊢;rw[y,bg,e.i,e9]
 letI:cM R (J R a):=(qM R a).zI
 let g:=cJ
  (aL d) ((ae-D v u).codRestrict (ac d) c)
  (λ⟨_,x,P⟩=>⟨x,c2 P⟩)
 let h:O R (J R a) (J R V):=cG g
 have A:D d h=ae-D v u:=U λz=>o c3 (ez (o dV (cH g)) z)
 let j:O k ((J k a) ⧸ ac (wP b d)) (J k (ev e.F->C)):=ch (ac (wP b d)) (wP b u) (by
   rintro _ ⟨x,rfl⟩;rw[aM];have F:D (wP b u) (wP b d)=0:=(by rw[<-si,n,rS]);exact ap (F) x)
 let i:O k (J k (ev e.F->C)) ((J k a) ⧸ ac (wP b d)):=D (cg (ac (wP b d))) (wP b v)
 i5 (qM k (ev e.F->C)) j i (λq=>by obtain⟨z,rfl⟩:=b7 _ q;show cg (ac (wP b d)) ((wP b v) ((wP b u) z))=b9 z;have y:D (wP b d) (wP b h)=ae-D (wP b v) (wP b u):=(by rw[<-si,A,sV,tY,si]);have B:=ap (y) z;dsimp only[ab,ak,ag] at B;have K:(wP b v) ((wP b u) z)=z-(wP b d) ((wP b h) z):=(by rw[B];abel);have m:b9 (p:=ac (wP b d)) ((wP b d) ((wP b h) z))=0:=(b6 _).mpr ⟨_,rfl⟩;rw[K,eO,ci,ci,m,fa])
lemma nl(F:R →ₐ[C] k){a3 X a1 Y:r}[L a3][I C a3][cK C a3][L X][I C X][cK C X][L a1][I C a1][cK C a1][L Y][I C Y][cK C Y](t:O R (J R a3) (J R X))(v:O R (J R a1) (J R Y))(e:AM R ((J R X) ⧸ ac t) ((J R Y) ⧸ ac v)):Nonempty (AM k ((J k X) ⧸ ac (wP F t)) ((J k Y) ⧸ ac (wP F v))):=by
 have a0:∀{j i u p:r} [L j] [I C j] [cK C j]
   [L i] [I C i] [cK C i] [L u] [I C u]
   [L p] [I C p]
   (m:O R (J R j) (J R i)) (n:O R (J R u) (J R p))
   (g:O R ((J R i) ⧸ ac m) ((J R p) ⧸ ac n)),
   ∃(d:O R (J R i) (J R p)) (b:O R (J R j) (J R u)),D (cg _) d=D g (cg _)/\(D n b)=D d m:=by
  intro j i u p _ _ _ _ _ _ _ _ _ _ m n g;have _:cM R (J R i):=(qM R i).zI;have _:cM R (J R j):=(qM R j).zI;obtain⟨d,hU⟩:=cJ (cg (ac n)) (D g (cg _)) (ck _);have e0:∀x,d (m x) ∈ ac n:=λx=>by rw[<-b6,<-ci];have h:=ap (hU) (m x);dsimp only[ab] at h;rw[h,ci,(b6 (ac m)).mpr ⟨x,rfl⟩,eL]
  obtain⟨b,hH⟩:=cJ (aL n)
   ((D d m).codRestrict (ac n) e0) (λ⟨_,y,hy⟩=>⟨y,c2 hy⟩)
  exact⟨d,b,hU,U λx=>o c3 (ap (hH) x)⟩
 obtain⟨d,d1,hU,h1⟩:=a0 t v e.1;obtain⟨c,b3,hV,h2⟩:=a0 v t e.symm.1;have b0:∀{A B:r} [L A] [I C A] [L B] [I C B] [cK C B]
   (f:O R (J R A) (J R B)) (P:O R (J R B) (J R B))
   (hP:∀z,(z-P z) ∈ ac f),
   ∀z:J k B,cg (ac (wP F f)) (wP F P z)=b9 z:=by
  intro A B _ _ _ _ _ f P hP;have _:cM R (J R B):=(qM R B).zI;obtain⟨K,hK⟩:=cJ (aL f)
   ((ae-P).codRestrict (ac f) hP) (λ⟨_,y,hy⟩=>⟨y,c2 hy⟩)
  have hk:D (wP F f) (wP F K)=ae-wP F P:=(by rw[<-si,show D f K=ae-P from U λx=>o c3 (ap (hK) x),sV,tY]);intro z;have h:=ap (hk) z;dsimp only[ab,ak,ag] at h
  rw[show wP F P z=z-wP F f (wP F K z) by rw[h];abel,eO,ci,ci,
   (b6 (ac (wP F f))).mpr ⟨_,rfl⟩,fa]
 let b1:∀{j i u p:r} [L j] [I C j] [L i] [I C i]
   [L u] [I C u] [L p] [I C p]
   (m:O R (J R j) (J R i)) (n:O R (J R u) (J R p))
   (M:O R (J R i) (J R p)) (b:O R (J R j) (J R u)),
   D n b=D M m ->
   O k ((J k i) ⧸ ac (wP F m)) ((J k p) ⧸ ac (wP F n)):=
  λm n M b e3=>ch _ (D (cg _) (wP F M)) (by
   rintro _ ⟨x,rfl⟩;rw[aM];have h:=ap ((by rw[<-si,<-e3,si]:D (wP F M) (wP F m)=D (wP F n) (wP F b))) x;show cg _ ((wP F M) ((wP F m) x))=0;dsimp only[ab] at h;rw[h,ci];exact(b6 _).mpr ⟨_,rfl⟩)
 let e2:=b1 t v d d1 h1;let e1:=b1 v t c b3 h2;refine⟨bh e2 e1 (U λq=>?_) (U λq=>?_)⟩
 .
  obtain⟨z,rfl⟩:=b7 _ q;have d2:∀a,(a-(D d c) a) ∈ ac v:=λa=>by rw[<-b6,<-ci,eO];have ha:=ap (hU) (c a);have hb:=ap (hV) a;dsimp only[ab,bc] at ha hb ⊢;rw[ha,hb,bd,e9]
  show(wP F v).range.mkQ ((wP F d) ((wP F c) z))=b9 z;exact(o (wP F v).range.mkQ (ap (si F d c).symm z)).trans (b0 v (D d c) d2 z)
 .
  obtain⟨z,rfl⟩:=b7 _ q;have d3:∀a,(a-(D c d) a) ∈ ac t:=λa=>by rw[<-b6,<-ci,eO];have ha:=ap (hV) (d a);have hb:=ap (hU) a;dsimp only[ab,bc] at ha hb ⊢;rw[ha,hb,bg,e9]
  show(wP F t).range.mkQ ((wP F c) ((wP F d) z))=b9 z;exact(o (wP F t).range.mkQ (ap (si F c d).symm z)).trans (b0 t (D c d) d3 z)
def ph(R A B:r)[et R][er C R][L A][I C A][L B][I C B]:AM R (J R (A × B)) ((J R A) × (J R B)):=
 let d:AL (J R (A × B)) ((J R A) × (J R B)):=bx
  (AN (λc=>
    AN (λp=>(G C c p.1,G C c p.2)) (λ_ _=>c5 (bo _ _ _) (bo _ _ _)) (λq p=>c5 (bw _ _ _) (bw _ _ _))) (λ_ _=>U λ_=>c5 (bp _ _ _) (bp _ _ _)) (λq c=>U λp=>c5 (bt _ _ _).symm (bt _ _ _).symm))
 let e:AL ((J R A) × (J R B)) (J R (A × B)):=(aR R (aD C A B)).coprod (aR R (aE C A B))
 {
  toFun:=d
  invFun:=e
  left_inv:=yB (f:=D e d) (g:=ae) λc p=>by show G C c (p.1,(0:B))+G C c ((0:A),p.2)=G C c p;rw[<-bo];congr 1;exact c5 (e7 _) (e8 _)
  right_inv:=λ⟨a,b⟩=>by
   have h:=yB (f:=D d (aR R (aD C A B))) (g:=aD C _ _)
    (λ_ _=>c5 rfl (bq _ _)) a
   have i:=yB (f:=D d (aR R (aE C A B))) (g:=aE C _ _)
    (λ_ _=>c5 (bq _ _) rfl) b
   show d ((aR R (aD C A B)) a+(aR R (aE C A B)) b)=(a,b);rw[S,show d ((aR R (aD C A B)) a)=(a,0) from h,show d ((aR R (aE C A B)) b)=(0,b) from i,Prod.mk_add_mk,e7,e8]
  map_add':=d.map_add'
  map_smul':=λc z=>wL d c (λ_ _=>c5 rfl rfl) z}
lemma p1(h:R →ₐ[C] k){d b e c:r}[L d][I C d][L b][I C b][L e][I C e][L c][I C c](i:O R (J R d) (J R b))(j:O R (J R e) (J R c)):wP h ((ph R b c).symm.1.comp ((i.prodMap j).comp (ph R d e).1))=(ph k b c).symm.1.comp (((wP h i).prodMap (wP h j)).comp (ph k d e).1):=xe λa p=>(ph k b c).injective<|by
 dsimp only[ab,bc];rw[rZ,bd];have m:=yB (f:=D ((aZ C (ph k b c).1)) (D (xj h (b × c) a) (aR R (aD C b c))))
  (g:=D (aD C _ _) (xj h b a)) (λ_ _=>c5 rfl (bq _ _))
 have n:=yB (f:=D ((aZ C (ph k b c).1)) (D (xj h (b × c) a) (aR R (aE C b c))))
  (g:=D (aE C _ _) (xj h c a)) (λ_ _=>c5 (bq _ _) rfl)
 show ph k b c (xj h (b × c) a (_+_))=_;rw[S,S];dsimp only[ab,a2,bc,aJ,aK] at m n ⊢;rw[m,n,Prod.mk_add_mk,e7,e8];rfl
def pH{R g d h c:r}[et R][L g][I R g][L d][I R d][L h][I R h][L c][I R c](a:O R g d)(b:O R h c):AM R ((d × c) ⧸ ac (a.prodMap b)) ((d ⧸ ac a) × (c ⧸ ac b)):=
 let t:O R ((d × c) ⧸ ac (a.prodMap b)) ((d ⧸ ac a) × (c ⧸ ac b)):=ch _ ((cg _).prodMap (cg _)) (by
   rintro _ ⟨⟨j,i⟩,rfl⟩;rw[aM];exact c5 ((b6 _).mpr ⟨j,rfl⟩) ((b6 _).mpr ⟨i,rfl⟩))
 let p:O R ((d ⧸ ac a) × (c ⧸ ac b)) ((d × c) ⧸ ac (a.prodMap b)):=(ch _ (D (cg _) (aD R d c)) (by
   rintro _ ⟨j,rfl⟩;rw[aM]
   exact(b6 _).mpr ⟨(j,0),c5 rfl (eL b)⟩)).coprod
  (ch _ (D (cg _) (aE R d c)) (by
   rintro _ ⟨i,rfl⟩;rw[aM];exact(b6 _).mpr ⟨(0,i),c5 (eL a) rfl⟩))
 bh t p
  (U λ⟨m,n⟩=>by obtain⟨f,rfl⟩:=b7 _ m;obtain⟨e,rfl⟩:=b7 _ n;show(cg (ac a) f+0,0+cg (ac b) e)=(cg (ac a) f,cg (ac b) e);rw[e7,e8])
  (U λq=>by obtain⟨⟨f,e⟩,rfl⟩:=b7 _ q;show cg (ac (a.prodMap b)) (f,(0:c))+cg (ac (a.prodMap b)) ((0:d),e)=cg (ac (a.prodMap b)) (f,e);rw[<-S];congr 1;exact c5 (e7 _) (e8 _))
lemma nk(M:R →ₐ[C] k){K h F i X a3:r}[L K][I C K][cK C K][L h][I C h][cK C h][L F][I C F][cK C F][L i][I C i][cK C i][L X][I R X][L a3][I R a3](t:gT R X)(x:gT R a3)(n:O R (J R K) (J R h))(v:O R (J R F) (J R i))(e:AM R (((J R h) ⧸ ac n) × X) (((J R i) ⧸ ac v) × a3)):∃(a0 a1:r) (_:L a0) (_:I k a0) (_:L a1) (_:I k a1),Nonempty (gT k a0)/\Nonempty (gT k a1)/\Nonempty (AM k (((J k h) ⧸ ac (wP M n)) × a0) (((J k i) ⧸ ac (wP M v)) × a1)):=by
 let d:=λ{P:r} [L P] [I R P] (j:gT R P)=>
  ae-D (oT R j.F).1 (D j.AH (D j.AI (oT R j.F).symm.1))
 have y:∀{P:r} [L P] [I R P] (j:gT R P),Nonempty (AM R ((J R (ev j.F->C)) ⧸ ac (d j)) P):=λ{P} _ _ j=>by
  let f3:O R ((J R (ev j.F->C)) ⧸ ac (d j)) P:=ch _ (D j.AI (oT R j.F).symm.1) (by
    rintro _ ⟨z,rfl⟩;rw[aM];dsimp only[d,ab,ak,ag,bc];rw[eO,eO,bg,j.i,e9])
  let f2:O R P ((J R (ev j.F->C)) ⧸ ac (d j)):=D (cg _) (D (oT R j.F).1 j.AH);refine⟨bh f3 f2 (U λp=>?_) (U λq=>?_)⟩
  . dsimp only[f3,f2,ab,bc,ag];rw[ci,Submodule.liftQ_apply,ab,bc,bg,j.i]
  . obtain⟨z,rfl⟩:=b7 _ q;show cg _ ((oT R j.F) (j.AH (j.AI ((oT R j.F).symm z))))=b9 z;have f1:z-(oT R j.F) (j.AH (j.AI ((oT R j.F).symm z)))=d j z:=rfl;rw[<-fA,<-ci,<-eO,ci,<-neg_sub,f1];exact(b6 _).mpr ⟨-z,eW _ _⟩
 obtain⟨b3⟩:=y t;obtain⟨d1⟩:=y x;let m:=d t;let u:=d x;let b0:=D (ph R h _).symm.1 (D (n.prodMap m) (ph R K _).1);let b1:=D (ph R i _).symm.1 (D (v.prodMap u) (ph R F _).1);have Y:∀{a A c B b:r} [et a] [er C a]
   [L A] [I C A] [L c] [I C c]
   [L B] [I C B] [L b] [I C b]
   (g:O a (J a A) (J a c)) (f:O a (J a B) (J a b)),
   Nonempty (AM a ((J a (c × b)) ⧸ ac (D (ph a c b).symm.1 (D (g.prodMap f) (ph a A B).1))) (((J a c) ⧸ ac g) × ((J a b) ⧸ ac f))):=λ{a A c B b} _ _ _ _ _ _ _ _ _ _ g f=>by
  let eB:=ph a c b;let eA:=ph a A B;let fM:=D eB.symm.1 (D (g.prodMap f) eA.1)
  let f0:O a ((J a (c × b)) ⧸ ac fM) (((J a c) × (J a b)) ⧸ ac (g.prodMap f)):=ch _ (D (cg _) eB.1) (by
    rintro _ ⟨z,rfl⟩;rw[aM];show cg _ (eB (eB.symm ((g.prodMap f) (eA z))))=0;rw[bd];exact(b6 _).mpr ⟨_,rfl⟩)
  let e6:O a (((J a c) × (J a b)) ⧸ ac (g.prodMap f)) ((J a (c × b)) ⧸ ac fM):=ch _ (D (cg _) eB.symm.1) (by
    rintro _ ⟨p,rfl⟩;rw[aM];show cg _ (eB.symm ((g.prodMap f) p))=0
    exact(b6 _).mpr ⟨eA.symm p,by
     dsimp only[fM,ab,bc];rw[bd]⟩)
  have eQ:AM a ((J a (c × b)) ⧸ ac fM) (((J a c) × (J a b)) ⧸ ac (g.prodMap f)):=bh f0 e6
    (U λq=>by obtain⟨p,rfl⟩:=b7 _ q;show b9 (eB (eB.symm p))=b9 p;rw[bd])
    (U λq=>by obtain⟨z,rfl⟩:=b7 _ q;show b9 (eB.symm (eB z))=b9 z;rw[bg])
  exact⟨eQ.trans (pH g f)⟩
 obtain⟨e0⟩:=Y n m;obtain⟨e4⟩:=Y v u;have eR:((J R (h × (ev t.F->C))) ⧸ ac b0)≃ₗ[R]
   ((J R (i × (ev x.F->C))) ⧸ ac b1):=
  e0.trans (((bi R _).prodCongr b3).trans (e.trans (((bi R _).prodCongr d1.symm).trans e4.symm)))
 obtain⟨eS⟩:=nl M b0 b1 eR;obtain⟨d3⟩:=Y (wP M n) (wP M m);obtain⟨d2⟩:=Y (wP M v) (wP M u);have e1:wP M b0=D (ph k h _).symm.1 (D ((wP M n).prodMap (wP M m)) (ph k K _).1):=p1 M n m;have e2:wP M b1=D (ph k i _).symm.1 (D ((wP M v).prodMap (wP M u)) (ph k F _).1):=p1 M v u;have e3:gT k ((J k (ev t.F->C)) ⧸ ac (wP M m)):=mW M m (gT.ofEquiv t b3.symm);have e5:gT k ((J k (ev x.F->C)) ⧸ ac (wP M u)):=mW M u (gT.ofEquiv x d1.symm);refine⟨_,_,fT,fT,fT,fT,⟨e3⟩,⟨e5⟩,?_⟩;rw[e1,e2] at eS;exact⟨d3.symm.trans (eS.trans d2)⟩
end IndAlg
structure gX where val:xt
lemma lj{x y:gX}(h:x.1=y.1):x=y:=by cases x;cases y;congr
instance:L gX:=dX ⟨gX.val,gX.mk,λ_=>rfl,λ_=>rfl⟩
instance:I C gX where
 smul q x:=⟨q•x.1⟩
 one_smul _:=lj (fo _ _)
 mul_smul _ _ _:=lj (fp _ _ _)
 smul_zero _:=lj (fk _)
 smul_add _ _ _:=lj (fj _ _ _)
 add_smul _ _ _:=lj (fh _ _ _)
 zero_smul _:=lj (fl _ _)
instance:I xt gX where
 smul a x:=⟨xW.H a x.1⟩
 one_smul x:=lj (xW.Ai x.1)
 mul_smul a b x:=lj (xW.Ag a b x.1)
 smul_zero a:=lj (xW.k a)
 smul_add a x y:=lj (xW.Aa a x.1 y.1)
 add_smul a b x:=lj (xW.z8 a b x.1)
 zero_smul x:=lj (xW.z5 x.1)
instance:ep C xt gX where
 smul_assoc q a x:=lj (xW.Ac q a x.1)
def t9(e:xt):ew xt xt where
 carrier:={a:xt | a*e=a}
 add_mem' {a b} d hb:=by show(a+b)*e=a+b;rw[ff,d,hb]
 zero_mem':=fy e
 smul_mem' c a d:=by show(c*a)*e=c*a;rw[fe,d]
def om(e:xt)(b:e*e=e):gT xt (t9 e) where
 F:=1
 AH:=⟨⟨λx _=>x.1,λ_ _=>rfl⟩,λ_ _=>rfl⟩
 AI:=⟨⟨λv=>⟨v 0*e,by show v 0*e*e=v 0*e;rw[fe,b]⟩,
  λ_ _=>c2 (ff _ _ e)⟩,
  λa _=>c2 (fe a _ e)⟩
 i x:=c2 x.2
lemma qu:eC+fC=(1:xt):=by apply lk <;> simp[eC,fC,ke,vK]
lemma qP:eC*eC=eC:=by apply lk <;> simp[eC,j2,v4]
lemma p4:fC*fC=fC:=by apply lk <;> simp[fC,j2,v4]
lemma oB:xW.B zC eC=zC:=by apply lk <;> simp[xW,q5,sy,wu,zC,eC]
lemma os:xW.B jC eC=0:=by apply lk <;> simp[xW,q5,sy,wu,jC,eC]
lemma pq:(xC+yC)*eC=xC+yC:=by apply lk <;> simp[xC,yC,eC,j2,v4]
lemma qC:tC*eC=tC:=by apply lk <;> simp[tC,eC,j2,v4]
lemma pm:tC*(xC+yC)=0:=by apply lk <;> simp[tC,xC,yC,j2,v4]
lemma nX:xW.H (xC+yC) jC=0:=by apply lk <;> simp[xW,q5,sy,wd,xC,yC,jC]
abbrev zv:r:=t9 eC × t9 eC
abbrev zj:r:=t9 eC
abbrev zg:r:=t9 fC
def xS:O xt zv gX:=AN (λp=>⟨xW.H p.1.1 zC+xW.H p.2.1 jC⟩) (λp q=>lj (by
  show xW.H (p.1.1+q.1.1) zC+xW.H (p.2.1+q.2.1) jC=(xW.H p.1.1 zC+xW.H p.2.1 jC)+(xW.H q.1.1 zC+xW.H q.2.1 jC);rw[xW.z8,xW.z8];abel)) (λa p=>lj (by
  show xW.H (a*p.1.1) zC+xW.H (a*p.2.1) jC=xW.H a (xW.H p.1.1 zC+xW.H p.2.1 jC);rw[xW.Aa,xW.Ag,xW.Ag]))
def yx:O xt zj zv:=AN (λb=>(0,⟨b.1*(xC+yC),by show b.1*(xC+yC)*eC=_;rw[fe,pq]⟩)) (λ_ _=>c5 (by simp) (c2 (ff _ _ _))) (λa _=>c5 (by simp) (c2 (fe a _ _)))
def yk:O xt zg zj:=AN (λc=>⟨c.1*tC,by show c.1*tC*eC=_;rw[fe,qC]⟩) (λ_ _=>c2 (ff _ _ _)) (λa _=>c2 (fe a _ _))
lemma tI:c9 xS:=λ⟨g⟩=>by
 have h:xW.B (xW.B g eC) eC=xW.B g eC:=by rw[<-xW.Ah,qP]
 have i:xW.B (xW.B g fC) fC=xW.B g fC:=by rw[<-xW.Ah,p4]
 obtain⟨f,⟨d,c⟩,_⟩:=vj (xW.B g eC) h;obtain⟨e,b,a⟩:=t5 (xW.B g fC) i;refine⟨(⟨f,d⟩,⟨e,b⟩),lj ?_⟩;show xW.H f zC+xW.H e jC=g;rw[c,a,<-xW.Ab,qu,xW.Aj]
lemma rW(p:zv):xS p=0↔p ∈ ac yx:=by
 constructor
 . intro h;have c:xW.H p.1.1 zC+xW.H p.2.1 jC=0:=o gX.val h;have i:xW.H p.1.1 zC=0:=(by have g:=o (λx=>xW.B x eC) c;rw[xW.z9,xW.z4,<-xW.lAct_rAct,<-xW.lAct_rAct,oB,os,xW.k,e7] at g;exact g);have m:xW.H p.2.1 jC=0:=(by rw[i,e8] at c;exact c);have e:p.1.1=0:=(by obtain⟨_,_,a⟩:=vj 0 (xW.z4 eC);have j:=a p.1.1 ⟨p.1.2,i⟩;have k:=a 0 ⟨fy eC,xW.z5 zC⟩;exact j.trans k.symm);obtain⟨b,d,f⟩:=sz p.2.1 p.2.2 m;exact⟨⟨b,d⟩,c5 (c2 e.symm) (c2 f)⟩
 . rintro⟨b,rfl⟩;apply lj;show xW.H 0 zC+xW.H (b.1*(xC+yC)) jC=0;rw[xW.z5,e8,xW.Ag,nX,xW.k]
lemma tp(b:zj):yx b=0↔b ∈ ac yk:=by
 constructor
 . intro h;obtain⟨c,a,d⟩:=sB b.1 b.2 (o (λp:zv=>p.2.1) h);exact⟨⟨c,a⟩,c2 d⟩
 . rintro⟨c,rfl⟩;refine c5 rfl (c2 ?_);show c.1*tC*(xC+yC)=0;rw[fe,pm,fz]
lemma uP:c8 yk:=λb a h=>
 c2<|fA.mp<|vq (b.1-a.1)
  (by rw[gi,b.2,a.2]) (by rw[gi,fA];exact o c3 h)
lemma ro(a:xt):a=a.e•eC+a.f•fC+a.x•xC+a.y•yC+a.z•zC+a.u•uC+a.v•vC+a.t•tC+a.j•jC+a.n•nC:=by apply lk <;> simp[eC,fC,xC,yC,zC,uC,vC,tC,jC,nC]
lemma pj(c a b:xt):l (c+a) b=l c b+l a b:=by apply lk <;> simp[l,fh]
lemma pf(a b c:xt):l a (b+c)=l a b+l a c:=by apply lk <;> simp[l,fj]
def sg:(J xt xt) ≃ₐ[C] s:=
 let h:AM C (J xt xt) s:=bh
   (bx (AN (λa=>(AN (λb=>l a b) (λ_ _=>pf a _ _) (λq _=>oq q a _))) (λ_ _=>U λ_=>pj _ _ _) (λq _=>U λ_=>o7 q _ _)))
   (AN (λx=>
     G C eC x.e+G C fC x.f+G C xC x.x+G C yC x.y+G C zC x.z +
     G C uC x.u+G C vC x.v+G C tC x.t+G C jC x.j+G C nC x.n) (λ_ _=>by simp only[kV,kt,k7,k4,kF,ku,kM,k3,kG,kS,bo];abel) (λq _=>by simp only[dI,jZ,kl,kb,j7,km,kd,kr,ko,j3,j4,<-bs,fj,bt]))
   (U λx=>by dsimp only[ab,ag,aV,bb];simp only[S,bx.tmul,aV,bb];apply lk <;> simp[l,eC,fC,xC,yC,zC,uC,vC,tC,jC,nC])
   (U λz=>by
    induction z using bm with
    | zero=>simp
    | tmul a b=>
     dsimp only[ab,ag,bx.tmul,aV,bb];conv_rhs=>rw[ro a]
     simp only[l,bp,bs]
    | add _ _ g d=>rw[S,S,g,d])
 have c:∀a b:xt,h (G C a b)=l a b:=λ_ _=>rfl
 AlgEquiv.ofLinearEquiv h
  (by
   show h (G C (1:xt) (1:xt))=1;rw[c];apply lk <;> simp[l,ke,vK])
  (λi k=>by
   induction i using bm with
   | zero=>simp
   | tmul A B=>
    induction k using bm with
    | zero=>simp
    | tmul p m=>rw[bL,c,c,c,tW]
    | add _ _ g d=>rw[fg,S,S,fg,g,d]
   | add _ _ g d=>rw[ff,S,S,ff,g,d])
structure gO(M n:r)[L M][I C M][L n][I C n] where
 val:J M n
section
variable {M n:r}[L M][I C M][L n][I C n]
lemma ll{x y:gO M n}(h:x.1=y.1):x=y:=by cases x;cases y;congr
instance:L (gO M n):=dX ⟨gO.val,gO.mk,λ_=>rfl,λ_=>rfl⟩
instance:I C (gO M n) where
 smul q x:=⟨q•x.1⟩
 one_smul _:=ll (fo _ _)
 mul_smul _ _ _:=ll (fp _ _ _)
 smul_zero _:=ll (fk _)
 smul_add _ _ _:=ll (fj _ _ _)
 add_smul _ _ _:=ll (fh _ _ _)
 zero_smul _:=ll (fl _ _)
end
def qK(M c:r)[L M][I C M][I xt M][ep C xt M][L c][I C c][I xt c][ep C xt c]:s →ₐ[C] cT C (J M c):=(bM {
  toFun:=λa=>aS c (dS C C M a)
  map_one':=by ext m n;show(G C ((1:xt)•m) n)=G C m n;rw[fo]
  map_mul':=λa b=>by ext m n;show(G C ((a*b)•m) n)=G C (a•(b•m)) n;rw[fp]
  map_zero':=by ext m n;show(G C ((0:xt)•m) n)=0;rw[fl,br]
  map_add':=λa b=>by ext m n;show(G C ((a+b)•m) n)=G C (a•m) n+G C (b•m) n;rw[fh,bp]
  commutes':=λq=>by ext m n;show(G C ((eG C xt q)•m) n)=q•(G C m n);rw[eH,bt]}
 {
  toFun:=λb=>aR M (dS C C c b)
  map_one':=by ext m n;show G C m ((1:xt)•n)=G C m n;rw[fo]
  map_mul':=λa b=>by ext m n;show G C m ((a*b)•n)=G C m (a•(b•n));rw[fp]
  map_zero':=by ext m n;show G C m ((0:xt)•n)=0;rw[fl,bq]
  map_add':=λa b=>by ext m n;show G C m ((a+b)•n)=G C m (a•n)+G C m (b•n);rw[fh,bo]
  commutes':=λq=>by ext m n;show G C m ((eG C xt q)•n)=q•(G C m n);rw[eH,bw]}
 (λa b=>by ext m n;rfl)).comp sg.symm.toAlgHom
section
variable {M d:r}[L M][I C M][I xt M][ep C xt M][L d][I C d][I xt d][ep C xt d]
instance:I s (gO M d):=
 let c:s →+* cT T (gO M d):=
  {
   toFun:=λb=>
    AN (λx=>⟨qK M d b x.1⟩) (λ_ _=>ll (S _ _ _)) (λn x=>ll (eZ _ n x.1))
   map_one':=U λx=>ll (by
    show(qK M d 1) x.1=x.1;rw[eU];rfl)
   map_mul':=λa b=>U λx=>ll (by
    show(qK M d (a*b)) x.1=(qK M d a) ((qK M d b) x.1);rw[eT];rfl)
   map_zero':=U λx=>ll (by
    show(qK M d 0) x.1=0;rw[eL];rfl)
   map_add':=λa b=>U λx=>ll (by
    show(qK M d (a+b)) x.1=(qK M d a) x.1+(qK M d b) x.1
    rw[S];rfl)}
 Module.compHom (gO M d) c
lemma nb(a b:xt)(m:M)(n:d):(l a b)•(⟨G C m n⟩:gO M d)=⟨G C (a•m) (b•n)⟩:=by apply ll;show(qK M d (sg (G C a b))) (G C m n)=G C (a•m) (b•n);unfold qK;rw[AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,dK];rfl
end
lemma o5{M d P:r}[L M][I C M][I xt M][ep C xt M][L d][I C d][I xt d][ep C xt d][L P][I C P][I s P](f:AL (gO M d) P)(h:∀a b m n,f ⟨G C (a•m) (b•n)⟩=l a b•f ⟨G C m n⟩)(c:s)(x:gO M d):f (c•x)=c•f x:=by
 have p:∀z:J xt xt,f (sg z•x)=sg z•f x:=λz=>
  bm z (by simp) (λa b=>by
   rcases x with ⟨v⟩;exact bm v (by show f (sg (G C a b)•(0:gO M d))=sg (G C a b)•f (0:gO M d);simp)
    (λm n=>by have k:=o gO.val (nb a b m n);show f ⟨(l a b•(⟨G C m n⟩:gO M d)).1⟩=l a b•f ⟨G C m n⟩;rw[k];exact h a b m n)
    (λj i g e=>by show f (sg (G C a b)•(⟨j⟩+⟨i⟩))=sg (G C a b)•f (⟨j⟩+⟨i⟩);rw[fj,S,g,e,S,fj]))
   (λ_ _ g e=>by rw[S,fh,S,fh,g,e])
 simpa only[dJ] using p (sg.symm c)
def gO.map{e d h c:r}[L e][I C e][I xt e][ep C xt e][L d][I C d][I xt d][ep C xt d][L h][I C h][I xt h][ep C xt h][L c][I C c][I xt c][ep C xt c](f:O xt e d)(g:O xt h c):gO e h→ₗ[s]gO d c:=
 let i:AL (gO e h) (gO d c):=AN (λx=>⟨bG ((aZ C f)) ((aZ C g)) x.1⟩) (λ_ _=>ll (S _ _ _)) (λq _=>ll (eJ _ q _))
 {
  toFun:=i
  map_add':=i.map_add'
  map_smul':=o5 i λa b m n=>by
   show(⟨f (a•m)⊗ₜ[C]g (b•n)⟩:gO d c)=l a b•⟨f m⊗ₜ[C]g n⟩
   rw[f.map_smul,g.map_smul,nb]}
def py{M d:r}[L M][I C M][I xt M][ep C xt M][L d][I C d][I xt d][ep C xt d](e:gT xt M)(t:gT xt d):gT s (gO M d):=
 let A:AM s (gO (ev e.F->xt) (ev t.F->xt)) (ev (e.F*t.F)->s):=
  let y (k:ev (e.F*t.F)) :
    AL (J (ev e.F->xt) (ev t.F->xt)) s:=
   let p:=fU.symm k
   bx
    (AN (λu=>
      AN (λv=>l (u p.1) (v p.2)) (λ_ _=>pf _ _ _) (λq _=>oq q _ _)) (λ_ _=>U λ_=>pj _ _ _) (λq _=>U λ_=>o7 q _ _))
  let F:AL (gO (ev e.F->xt) (ev t.F->xt)) (ev (e.F*t.F)->s):=AN (λx k=>y k x.1) (λ_ _=>funext λk=>S (y k) _ _) (λq _=>funext λk=>eJ (y k) q _)
  let B:AL (ev (e.F*t.F)->s) (gO (ev e.F->xt) (ev t.F->xt)):=AN (λc=>⟨∑i:ev e.F,∑j:ev t.F,bG (aT C (λ_:ev e.F=>xt) i) (aT C (λ_:ev t.F=>xt) j) (sg.symm (c (fU (i,j))))⟩) (λb1 b3=>ll<|by simp_rw[dy,S,dg];rfl) (λq c=>ll<|by simp_rw[dz,eJ,<-dk];rfl)
  {
   toFun:=F
   invFun:=B
   map_add':=F.map_add'
   map_smul':=o5 F λa b u c=>funext λk=>(tW a b _ _).symm
   left_inv:=λ⟨v⟩=>ll<|bm v (by simp[B,F])
    (λu c=>by
     have hs:∀{n:NN} (f:ev n->xt),f=∑i:ev n,du i (f i):=λf=>funext λi'=>by
      rw[df,di i']
      . simp[dw]
      . intro i _ hi;simp[dx (Ne.symm hi)]
      . intro hi;exact absurd (dj i') hi
     show ∑i:ev e.F,∑j:ev t.F,bG _ _ (sg.symm (l (u (fU.symm (fU (i,j))).1) (c (fU.symm (fU (i,j))).2)))=G C u c;conv_rhs=>rw[hs u,hs c,bA]
     refine dd rfl λi _=>?_;rw[bB];refine dd rfl λj _=>?_;simp only[dY];show bG _ _ (sg.symm (sg (u i⊗ₜ[C]c j)))=_;rw[sg.symm_apply_apply (u i⊗ₜ[C]c j),bH];rfl)
    (λR P X Y=>by show(B (F (⟨R⟩+⟨P⟩))).1=R+P;rw[S,S];exact eE (·+·) X Y)
   right_inv:=λc=>funext λk=>by
    let p:=fU.symm k;have h1:F (B c) k=∑i:ev e.F,∑j:ev t.F,y k (bG (aT C (λ_:ev e.F=>xt) i) (aT C (λ_:ev t.F=>xt) j) (sg.symm (c (fU (i,j))))):=(by dsimp only[B,F,aV,bb];simp only[eV]);have K:∀i j (z:J xt xt),y k (bG (aT C (λ_:ev e.F=>xt) i) (aT C (λ_:ev t.F=>xt) j) z)=if i=p.1/\j=p.2 then sg z else 0:=λi j z=>
     bm z (by simp) (λa b=>by
      show l ((du i a:ev e.F->xt) p.1) ((du j b:ev t.F->xt) p.2)=_;split_ifs with h
      . rcases h with ⟨rfl,rfl⟩;simp[dw];rfl
      .
       by_cases hi:i=p.1
       . have hj:j≠p.2:=λh2=>h ⟨hi,h2⟩;rw[dx (Ne.symm hj)];apply lk <;> exact fk _
       . rw[dx (Ne.symm hi)];apply lk <;> exact fl C _)
      (λ_ _ a1 a0=>by rw[S,S,a1,a0];split_ifs <;> simp[S])
    rw[h1,di p.1]
    .
     rw[di p.2]
     . rw[K,if_pos ⟨rfl,rfl⟩,dJ,Equiv.apply_symm_apply]
     . intro j _ b0;rw[K,gc (λh=>b0 h.2)]
     . intro hp;exact absurd (dj p.2) hp
    . intro i _ a3;exact de λj _=>by rw[K,gc (λh=>a3 h.1)]
    . intro hp;exact absurd (dj p.1) hp}
 {
  F:=e.F*t.F
  AH:=D A.1 (gO.map e.AH t.AH)
  AI:=D (gO.map e.AI t.AI) A.symm.1
  i:=λ⟨v⟩=>ll<|by
   change bG (e.AI.restrictScalars C) (t.AI.restrictScalars C)
    (A.symm (A ⟨bG (e.AH.restrictScalars C) (t.AH.restrictScalars C) v⟩)).1=v
   rw[bg];exact yB (f:=D (bG (e.AI.restrictScalars C) (t.AI.restrictScalars C)) (bG (e.AH.restrictScalars C) (t.AH.restrictScalars C))) (g:=ae)
    (λm n=>by show e.AI (e.AH m)⊗ₜ[C]t.AI (t.AH n)=_;rw[e.i,t.i];rfl) v}
structure gW where val:s
lemma ly{x y:gW}(h:x.1=y.1):x=y:=by cases x;cases y;congr
instance:L gW:=dX ⟨gW.val,gW.mk,λ_=>rfl,λ_=>rfl⟩
instance:I C gW where
 smul q x:=⟨q•x.1⟩
 one_smul _:=ly (fo _ _)
 mul_smul _ _ _:=ly (fp _ _ _)
 smul_zero _:=ly (fk _)
 smul_add _ _ _:=ly (fj _ _ _)
 add_smul _ _ _:=ly (fh _ _ _)
 zero_smul _:=ly (fl _ _)
instance:I s gW where
 smul a x:=⟨Z.H a x.1⟩
 one_smul x:=ly (Z.Ai x.1)
 mul_smul a b x:=ly (Z.Ag a b x.1)
 smul_zero a:=ly (Z.k a)
 smul_add a x y:=ly (Z.Aa a x.1 y.1)
 add_smul a b x:=ly (Z.z8 a b x.1)
 zero_smul x:=ly (Z.z5 x.1)
def wX:AM s (gO gX gX) gW:=
 let d:AL gX xt:=⟨⟨gX.val,λ_ _=>rfl⟩,λ_ _=>rfl⟩
 let c:AL xt gX:=⟨⟨gX.mk,λ_ _=>rfl⟩,λ_ _=>rfl⟩
 let h:AL (gO gX gX) gW:=AN (λx=>⟨sg (bG d d x.1)⟩) (λ_ _=>ly (by show sg (bG d d (_+_))=_;rw[S,S];rfl)) (λ_ _=>ly (by show sg (bG d d (_•_))=_;rw[eJ,eJ];rfl))
 let e:AL gW (gO gX gX):=AN (λx=>⟨bG c c (sg.symm x.1)⟩) (λ_ _=>ll (by show bG c c (sg.symm (_+_))=_;rw[S,S];rfl)) (λ_ _=>ll (by show bG c c (sg.symm (_•_))=_;rw[eJ,eJ];rfl))
 {
  toFun:=h
  invFun:=e
  map_add':=h.map_add'
  map_smul':=o5 h λa b m n=>ly (sN a b m.1 n.1).symm
  left_inv:=λ⟨v⟩=>ll<|bm v (by simp[e,h])
   (λm n=>by show bG _ _ (sg.symm (sg (G C m.1 n.1)))=_;rw[dK];rfl)
   (λj i k p=>by show(e (h (⟨j⟩+⟨i⟩))).1=j+i;rw[S,S];exact eE (·+·) k p)
  right_inv:=λ⟨x⟩=>ly<|by
   show sg (bG d d (bG c c (sg.symm x)))=x
   rw[show bG d d (bG c c (sg.symm x))=sg.symm x from yB (f:=D (bG d d) (bG c c)) (g:=ae) (λ_ _=>rfl) (sg.symm x),dJ]}
lemma mT{j d g M:r}[L j][I C j][L d][I C d][L g][I C g][L M][I C M](c:AL j d)(a:AL d g)(h:AL g M)(a1:c9 h)(p:∀x,h x=0↔x ∈ ac a)(K:∀x,a x=0↔x ∈ ac c)(u:c8 c):∃(e:AL M g) (b:AL g d) (i:AL d j),D h e=ae/\(D e h)+D a b=ae/\(D b a)+D c i=ae/\(D i c)=ae:=by
 obtain⟨e,m⟩:=h.exists_rightInverse_of_surjective (a8.mpr a1);have v:∀x:g,(x-e (h x)) ∈ ad h:=λx=>by have k:=ap (m) (h x);dsimp only[ab,ag] at k;rw[aM,eO,k,e9]
 let F:AL d (ad h):=a.codRestrict (ad h) (λy=>(p (a y)).mpr ⟨y,rfl⟩);have P:ac F=⊤:=a8.mpr λ⟨x,hx⟩=>by obtain⟨y,hy⟩:=(p x).mp hx;exact⟨y,c2 hy⟩
 obtain⟨X,R⟩:=F.exists_rightInverse_of_surjective P;let b:AL g d:=D X ((ae-D e h).codRestrict (ad h) v);have n:D e h+D a b=ae:=U λx=>by have k:=o c3 (ez (o (λf:AL (ad h) (ad h)=>(f:ad h->ad h)) R) ⟨x-e (h x),v x⟩);show e (h x)+a (b x)=x;change a (b x)=x-e (h x) at k;rw[k,fN]
 have q:∀y:d,(y-b (a y)) ∈ ac c:=λy=>(K _).mp<|by
  rw[eO];have k:=ap (n) (a y);have Y:h (a y)=0:=(p _).mpr ⟨y,rfl⟩;dsimp only[aj,ab,ag] at k;rw[Y,eL,e8] at k;rw[k,e9]
 let A:=bk c u;let i:AL d j:=D A.symm.1 ((ae-D b a).codRestrict (ac c) q);have t:D b a+D c i=ae:=U λy=>by show b (a y)+(A (A.symm ⟨y-b (a y),q y⟩)).1=y;rw[bd,fN]
 have B:D i c=ae:=U λz=>u<|by
  have k:=ap (t) (c z);have a0:a (c z)=0:=(K _).mpr ⟨z,rfl⟩;dsimp only[aj,ab,ag] at k ⊢;rw[a0,eL,e8] at k;exact k
 exact⟨e,b,i,m,n,t,B⟩
abbrev y8:r:=gO zv zv
abbrev zh:r:=gO zj zv × gO zv zj
abbrev yP:r:=gO zg zv × gO zj zj × gO zv zg
abbrev zu:r:=gO zg zj × gO zj zg
abbrev yQ:r:=gO zg zg
def xB:O s y8 (gO gX gX):=gO.map xS xS
def yE:O s zh y8:=(gO.map yx ae).coprod (gO.map ae yx)
def yA:O s yP zh:=
 AN (λ⟨c,b,d⟩=>
   (gO.map yk ae c-gO.map ae yx b,gO.map yx ae b+gO.map ae yk d)) (λ_ _=>c5 (by simp[S];abel) (by simp[S];abel)) (λa _=>c5 (by simp[eJ,fr]) (by simp[eJ,fj]))
def yu:O s zu yP:=
 AN (λ⟨c,b⟩=>
   (gO.map ae yx c,gO.map yk ae c-gO.map ae yk b,gO.map yx ae b)) (λ_ _=>c5 (S _ _ _) (c5 (by simp[S];abel) (S _ _ _))) (λa _=>c5 (eJ _ a _) (c5 (by simp[eJ,fr]) (eJ _ a _)))
def yK:O s yQ zu:=(gO.map ae yk).prod (gO.map yk ae)
section
variable {A₁ A₂:r}
def lc{b a:r}[L A₁][I C A₁][L A₂][I C A₂][L b][I C b][L a][I C a](f:AL A₁ A₂)(g:AL b a):AL (gO A₁ b) (gO A₂ a):=AN (λx=>⟨bG f g x.1⟩) (λ_ _=>ll (S _ _ _)) (λq _=>ll (eJ _ q _))
lemma iZ{h f e g:r}[L A₁][I C A₁][L A₂][I C A₂][L h][I C h][L f][I C f][L e][I C e][L g][I C g](c:AL A₂ h)(a:AL A₁ A₂)(d:AL e g)(b:AL f e)(x:gO A₁ f):lc c d (lc a b x)=lc (D c a) (D d b) x:=ll (by
 show bG c d (bG a b x.1)=bG (D c a) (D d b) x.1;exact(ap ((TensorProduct.map_comp c d a b)) x.1).symm)
lemma jc{c d:r}[L A₁][I C A₁][L A₂][I C A₂][L c][I C c][L d][I C d](a b:AL A₁ A₂)(g:AL c d)(x:gO A₁ c):lc a g x+lc b g x=lc (a+b) g x:=ll (yB (f:=bG a g+bG b g) (g:=bG (a+b) g) (λ_ _=>(bp _ _ _).symm) x.1)
lemma i8{c d:r}[L A₁][I C A₁][L A₂][I C A₂][L c][I C c][L d][I C d](f:AL A₁ A₂)(a b:AL c d)(x:gO A₁ c):lc f a x+lc f b x=lc f (a+b) x:=ll (yB (f:=bG f a+bG f b) (g:=bG f (a+b)) (λ_ _=>(bo _ _ _).symm) x.1)
end
lemma jI{A B:r}[L A][I C A][L B][I C B](x:gO A B):lc ae ae x=x:=ll (by show bG ae ae x.1=x.1;rw[TensorProduct.map_id];rfl)
section
variable {A₁ A₂ B₁ B₂:r}[L A₁][I C A₁][L A₂][I C A₂][L B₁][I C B₁][L B₂][I C B₂]
lemma iW(g:AL B₁ B₂)(x:gO A₁ B₁):lc (0:AL A₁ A₂) g x=0:=ll (yB (f:=bG (0:AL A₁ A₂) g) (g:=(0:AL (J A₁ B₁) (J A₂ B₂))) (λ_ _=>br _ _) x.1)
lemma iU(f:AL A₁ A₂)(x:gO A₁ B₁):lc f (0:AL B₁ B₂) x=0:=ll (yB (f:=bG f (0:AL B₁ B₂)) (g:=(0:AL (J A₁ B₁) (J A₂ B₂))) (λ_ _=>bq _ _) x.1)
end
lemma vg(x:y8):xB x=lc ((aZ C xS)) ((aZ C xS)) x:=rfl
lemma vG(x:zh):yE x=lc ((aZ C yx)) ae x.1+lc ae ((aZ C yx)) x.2:=rfl
lemma wA(x:yP):yA x=(lc ((aZ C yk)) ae x.1-lc ae ((aZ C yx)) x.2.1,lc ((aZ C yx)) ae x.2.1+lc ae ((aZ C yk)) x.2.2):=rfl
lemma vV(x:zu):yu x=(lc ae ((aZ C yx)) x.1,lc ((aZ C yk)) ae x.1-lc ae ((aZ C yk)) x.2,lc ((aZ C yx)) ae x.2):=rfl
lemma vT(x:yQ):yK x=(lc ae ((aZ C yk)) x,lc ((aZ C yk)) ae x):=rfl
lemma q7:c9 xB/\(∀x,xB x=0↔x ∈ ac yE)/\(∀x,yE x=0↔x ∈ ac yA):=by
 let a:=(aZ C yx);let d:=(aZ C yk);let t:=(aZ C xS);obtain⟨f,c,g,q,j,m,_⟩:=mT d a t tI rW tp uP;let b:=D f t;have i:D t a=0:=U λy=>(rW _).mpr ⟨y,rfl⟩;have k:D a d=0:=U λz=>(tp _).mpr ⟨z,rfl⟩;have n:D b a=0:=by rw[ao,i,aq]
 have M:∀y,xB (lc f f y)=y:=λy=>by rw[vg,iZ,q,jI]
 have v:∀x:y8,lc f f (xB x)+yE (lc c ae x,lc b c x)=x:=λx=>by rw[vg,vG,iZ,iZ,iZ];simp only[ah,ai];have p:lc b b x+(lc (D a c) ae x+lc b (D a c) x)=(lc b b x+lc b (D a c) x)+lc (D a c) ae x:=(by abel);dsimp only[a,t] at p ⊢;rw[p,i8,j,jc,j,jI]
 have B:∀x:zh,(lc c ae (yE x),lc b c (yE x))+yA (lc g ae x.1,lc c ae x.2,lc b g x.2)=x:=λ⟨h,e⟩=>by
  rw[vG,wA];refine c5 ?_ ?_
  . show lc c ae _+(lc d ae _-lc ae a _)=h;rw[S,iZ,iZ,iZ,iZ];simp only[ah,ai];have p:lc (D c a) ae h+lc c a e+(lc (D d g) ae h-lc c a e)=lc (D c a) ae h+lc (D d g) ae h:=(by abel);dsimp only[a,d] at p ⊢;rw[p,jc,m,jI]
  . show lc b c _+(lc a ae _+lc ae d _)=e;rw[S,iZ,iZ,iZ,iZ,n,iW,e8];simp only[ah,ai];have p:lc b (D c a) e+(lc (D a c) ae e+lc b (D d g) e)=(lc b (D c a) e+lc b (D d g) e)+lc (D a c) ae e:=(by abel);dsimp only[a,d] at p ⊢;rw[p,i8,m,jc,j,jI]
 refine⟨λy=>⟨lc f f y,M y⟩,λx=>⟨λu=>by have:=v x;rw[u,eL,e8] at this;exact⟨_,this⟩,
   by rintro⟨⟨h,e⟩,rfl⟩;rw[vG,vg,S,iZ,iZ,i,iW,iU,e7]⟩,
  λx=>⟨λu=>by have:=B x;rw[u,eL,eL,show((0:gO zj zv),(0:gO zv zj))=0 from rfl,e8] at this;exact⟨_,this⟩,
   by rintro⟨⟨F,A,K⟩,rfl⟩;rw[wA,vG,eO,S,iZ,iZ,iZ,iZ,k,iW,iU];simp only[ah,ai,fb,e7,fH]⟩⟩
lemma rI:(∀x,yA x=0↔x ∈ ac yu)/\(∀x,yu x=0↔x ∈ ac yK)/\c8 yK:=by
 let f:=(aZ C yx);let c:=(aZ C yk);let F:=(aZ C xS);obtain⟨u,d,a,_,t,k,e⟩:=mT c f F tI rW tp uP;let g:=D u F;have j:D F f=0:=U λy=>(rW _).mpr ⟨y,rfl⟩;have b:D f c=0:=U λz=>(tp _).mpr ⟨z,rfl⟩;have p:D g f=0:=by rw[ao,j,aq]
 have R:∀x:yP,(lc a ae (yA x).1,lc d ae (yA x).2,lc g a (yA x).2)+yu (lc a ae x.2.1,lc d ae x.2.2)=x:=λ⟨B,m,q⟩=>by
  rw[wA,vV];refine c5 ?_ (c5 ?_ ?_)
  . show lc a ae _+lc ae ((aZ C yx)) _=B;rw[eO,iZ,iZ,iZ,e];simp only[ah,ai,jI,fJ]
  . show lc d ae _+(lc c ae _-lc ae c _)=m;rw[S,iZ,iZ,iZ,iZ];simp only[ah,ai];have M:lc (D d f) ae m+lc d c q+(lc (D c a) ae m-lc d c q)=lc (D d f) ae m+lc (D c a) ae m:=(by abel);dsimp only[f,c] at M ⊢;rw[M,jc,k,jI]
  . show lc g a _+lc ((aZ C yx)) ae _=q;rw[S,iZ,iZ,iZ,p,iW,e8,e];simp only[ah];rw[jc,t,jI]
 have X:∀x:zu,(lc a ae (yu x).2.1,lc d ae (yu x).2.2)+yK (lc a ae x.2)=x:=λ⟨i,n⟩=>by
  rw[vV,vT];refine c5 ?_ ?_
  . show lc a ae _+lc ae ((aZ C yk)) _=i;rw[eO,iZ,iZ,iZ,e];simp only[ah,ai,jI,fJ]
  . show lc d ae _+lc ((aZ C yk)) ae _=n;rw[iZ,iZ];simp only[ah];rw[jc,k,jI]
 have P:∀x:yQ,lc a ae (yK x).2=x:=λx=>by rw[vT,iZ,e,ah,jI]
 refine⟨λx=>⟨λK=>by have:=R x;rw[K,Prod.fst_zero,Prod.snd_zero,eL,eL,eL,show((0:gO zg zv),(0:gO zj zj),(0:gO zv zg))=0 from rfl,e8] at this;exact⟨_,this⟩,
   by
    rintro⟨⟨i,n⟩,rfl⟩;rw[vV,wA];refine c5 ?_ ?_
    . show lc ((aZ C yk)) ae (lc ae ((aZ C yx)) i)-lc ae ((aZ C yx)) (lc ((aZ C yk)) ae i-lc ae ((aZ C yk)) n)=0;rw[eO,iZ,iZ,iZ,b,iU,fa];simp only[ah,ai,e9]
    . show lc ((aZ C yx)) ae (lc ((aZ C yk)) ae i-lc ae ((aZ C yk)) n)+lc ae ((aZ C yk)) (lc ((aZ C yx)) ae n)=0;rw[eO,iZ,iZ,iZ,b,iW,fb];simp only[ah,ai,fH]⟩,
  λx=>⟨λK=>by have:=X x;rw[K,Prod.snd_zero,Prod.fst_zero,Prod.snd_zero,eL,eL,show((0:gO zg zj),(0:gO zj zg))=0 from rfl,e8] at this;exact⟨_,this⟩,
   by
    rintro⟨x,rfl⟩;rw[vT,vV];refine c5 ?_ (c5 ?_ ?_)
    . show lc ae ((aZ C yx)) (lc ae ((aZ C yk)) x)=0;rw[iZ,b,iU]
    . show lc ((aZ C yk)) ae (lc ae ((aZ C yk)) x)-lc ae ((aZ C yk)) (lc ((aZ C yk)) ae x)=0;rw[iZ,iZ];simp only[ah,ai,e9]
    . show lc ((aZ C yx)) ae (lc ((aZ C yk)) ae x)=0;rw[iZ,b,iW]⟩,
  λA v h=>by rw[<-P A,<-P v,h]⟩
lemma vt:c9 xB/\(∀x,xB x=0↔x ∈ ac yE)/\(∀x,yE x=0↔x ∈ ac yA)/\(∀x,yA x=0↔x ∈ ac yu)/\(∀x,yu x=0↔x ∈ ac yK)/\c8 yK:=
 let⟨a,b,c⟩:=q7;let⟨d,e,f⟩:=rI;⟨a,b,c,d,e,f⟩
structure gz where val:E
lemma lr{x y:gz}(h:x.1=y.1):x=y:=by cases x;cases y;congr
instance:L gz:=dX ⟨gz.val,gz.mk,λ_=>rfl,λ_=>rfl⟩
instance:I C gz where
 smul q x:=⟨q•x.1⟩
 one_smul _:=lr (fo _ _)
 mul_smul _ _ _:=lr (fp _ _ _)
 smul_zero _:=lr (fk _)
 smul_add _ _ _:=lr (fj _ _ _)
 add_smul _ _ _:=lr (fh _ _ _)
 zero_smul _:=lr (fl _ _)
instance:I s gz where
 smul b x:=⟨xs b*x.1⟩
 one_smul x:=lr (fc x.1)
 mul_smul a b x:=lr (by show xs (a*b)*x.1=xs a*(xs b*x.1);rw[eT,fe])
 smul_zero _:=lr (fz _)
 smul_add _ _ _:=lr (fg _ _ _)
 add_smul a b x:=lr (by show xs (a+b)*x.1=xs a*x.1+xs b*x.1;rw[S,ff])
 zero_smul _:=lr (fy _)
instance:ep C s gz where
 smul_assoc q b x:=lr (by show xs (q•b)*x.1=q•(xs b*x.1);rw[eJ,fw])
def tK:gT s y8:=py ((om eC qP).prod (om eC qP))
 ((om eC qP).prod (om eC qP))
def tr:gT s zh:=(py (om eC qP) ((om eC qP).prod (om eC qP))).prod
 (py ((om eC qP).prod (om eC qP)) (om eC qP))
def td:gT s yP:=(py (om fC p4) ((om eC qP).prod (om eC qP))).prod
 ((py (om eC qP) (om eC qP)).prod (py ((om eC qP).prod (om eC qP)) (om fC p4)))
def tc:gT s zu:=(py (om fC p4) (om eC qP)).prod
 (py (om eC qP) (om fC p4))
def tk:gT s yQ:=py (om fC p4) (om fC p4)
def wi:O s (s × y8) gz:=AN (λp=>⟨⟨p.1,(wX (xB p.2)).1⟩⟩) (λx y=>lr (lC rfl (by
  show(wX (xB (x.2+y.2))).1=(wX (xB x.2)).1+(wX (xB y.2)).1;rw[S,S];rfl))) (λb p=>lr (lC rfl (by
  show(wX (xB (b•p.2))).1=Z.H b (wX (xB p.2)).1+Z.B 0 p.1;rw[Z.z4,e7,eJ,eJ];rfl)))
def wG:O s zh (s × y8):=D (aE s s y8) yE
lemma mK:c9 wi/\(∀x,wi x=0↔x ∈ ac wG)/\(∀x,wG x=0↔x ∈ ac yA)/\(∀x,yA x=0↔x ∈ ac yu)/\(∀x,yu x=0↔x ∈ ac yK)/\c8 yK:=by
 obtain⟨j,g,i,m,k,hi⟩:=vt;refine⟨λ⟨⟨b,c⟩⟩=>?_,λ⟨b,t⟩=>?_,λx=>?_,m,k,hi⟩
 . obtain⟨t,e⟩:=j (wX.symm ⟨c⟩);exact⟨(b,t),lr (lC rfl (by show(wX (xB t)).1=c;rw[e,bd]))⟩
 .
  constructor
  . intro h;have f:b=0:=o (λx:gz=>x.1.b) h;have d:xB t=0:=wX.injective (ly (o (λx:gz=>x.1.φ) h));obtain⟨y,a⟩:=(g t).mp d;exact⟨y,c5 f.symm a⟩
  . rintro⟨y,a⟩;have f:b=0:=(o Prod.fst a).symm;have e:t=yE y:=(o Prod.snd a).symm;subst f;subst e;exact lr (lC rfl (by show(wX (xB (yE y))).1=0;rw[(g _).mpr ⟨y,rfl⟩,eL];rfl))
 .
  constructor
  . intro h;exact(i x).mp (o Prod.snd h)
  . rintro⟨y,rfl⟩;exact c5 rfl ((i _).mpr ⟨y,rfl⟩)
structure gD where
 ty:r
 add:L ty
 mod:I C ty
 fin:cK C ty
abbrev uZ:NN->gD
 | 0=>⟨C,fT,fT,fT⟩
 | n+1=>
  letI:=(uZ n).add
  letI:=(uZ n).mod
  letI:=(uZ n).fin
  ⟨J s (uZ n).ty,fT,fT,cK.of_basis ((cO C s).tensorProduct (cO C (uZ n).ty))⟩
abbrev yn(n:NN):r:=(uZ n).ty
instance instAddPowB(n:NN):L (yn n):=(uZ n).add
instance instModPowB(n:NN):I C (yn n):=(uZ n).mod
instance instFinPowB(n:NN):cK C (yn n):=(uZ n).fin
structure gV(A:r)[L A][I C A] where
 Az:AL A (AL s A)
 AA:AL A (AL s A)
 Av:∀a b₁ b₂,Az (Az a b₁) b₂=Az a (b₁*b₂)
 Aw:∀a b₁ b₂,AA (AA a b₁) b₂=AA a (b₂*b₁)
 actLR_comm:∀a b₁ b₂,Az (AA a b₁) b₂=AA (Az a b₂) b₁
 Ax:∀a,Az a 1=a
 Ay:∀a,AA a 1=a
section
variable {A:r}[L A][I C A]
def yy(n:NN):AL s (AL (J A (yn n)) (J A (yn (n+1)))):=AN (λb=>aR A (bz C s (yn n) b)) (λ_ _=>bI λ_ _=>by show G C _ (G C (_+_) _)=_;rw[bp,bo];rfl) (λ_ _=>bI λ_ _=>by dsimp;show G C _ (G C (_•_) _)=_;rw[<-bt,bw];rfl)
lemma uA(n:NN)(b:s)(a:A)(c:yn n):yy n b (G C a c)=G C a (G C b c):=rfl
def vm(n:NN):AL s (AL (J A (yn (n+1))) (J A (yn (n+1)))):=AN (λd=>aR A (aS (yn n) (aP C d))) (λf e=>wn λa b c=>by show G C a (G C ((f+e)*b) c)=G C a (G C (f*b) c)+G C a (G C (e*b) c);rw[ff,bp,bo]) (λq d=>wn λa b c=>by show G C a (G C ((q•d)*b) c)=q•(G C a (G C (d*b) c));rw[fw,<-bt,bw])
lemma qd(n:NN)(c:s)(a:A)(d:s)(b:yn n):vm n c (G C a (G C d b))=G C a (G C (c*d) b):=rfl
def xG(c:gV A)(n:NN):AL (J A (yn (n+1))) (J A (yn n)):=bx
 (AN (λa=>bx
   (AN (λb=>bz C A (yn n) (c.Az a b)) (λ_ _=>U λ_=>by show G C (c.Az a (_+_)) _=_;rw[S,bp];rfl) (λ_ _=>U λ_=>by dsimp;rw[eJ,<-bt]))) (λ_ _=>bI λ_ _=>by show G C (c.Az (_+_) _) _=_;rw[S,aj,bp];rfl) (λ_ _=>bI λ_ _=>by dsimp;show G C (c.Az (_•_) _) _=_;rw[eJ,am,<-bt]))
lemma tJ(d:gV A)(n:NN)(a:A)(b:s)(c:yn n):xG d n (G C a (G C b c))=G C (d.Az a b) c:=rfl
end
def w0{A:r}[L A][I C A](AA:AL A (AL s A)):∀n:NN,AL (J A (yn (n+1))) (J A (yn n))
 | 0=>bx
  (AN (λa=>bx
    (AN (λb=>-(bz C A C (AA a b))) (λ_ _=>U λ_=>by show -(G C (AA a (_+_)) _)=_;rw[S,bp,neg_add];rfl) (λ_ _=>U λ_=>by dsimp;rw[eJ,<-bt,gm]))) (λ_ _=>bI λ_ _=>by show -(G C (AA (_+_) _) _)=_;rw[S,aj,bp,neg_add];rfl) (λ_ _=>bI λ_ _=>by dsimp;show -(G C (AA (_•_) _) _)=_;rw[eJ,am,<-bt,gm]))
 | n+1=>
  let d:=w0 AA n
  bx
   (AN (λa=>bx
     (AN (λc=>
       D (-(vm n c)-D (yy n c) d) (bz C A (yn (n+1)) a)) (λh f=>U λu=>by show -vm n (h+f) (G C a u)-yy n (h+f) (d (G C a u))=(-vm n h (G C a u)-yy n h (d (G C a u)))+(-vm n f (G C a u)-yy n f (d (G C a u)));rw[S,S,aj,aj];abel) (λ_ _=>U λ_=>by dsimp;rw[eJ,eJ,am,am,fr,gm]))) (λg e=>bI λc u=>by show -vm n c (G C (g+e) u)-yy n c (d (G C (g+e) u))=(-vm n c (G C g u)-yy n c (d (G C g u)))+(-vm n c (G C e u)-yy n c (d (G C e u)));rw[bp,S,S,S];abel) (λq a=>bI λc u=>by
     show -vm n c (G C (q•a) u)-yy n c (d (G C (q•a) u))=q•(-vm n c (G C a u)-yy n c (d (G C a u)))
     rw[<-bt,eJ,eJ,eJ,fr,gm]))
section
variable {A:r}[L A][I C A]
abbrev xv(a:gV A):∀n:NN,AL (J A (yn (n+1))) (J A (yn n)):=w0 a.AA
lemma oY(c:gV A)(a:A)(b:s)(q:C):xv c 0 (G C a (G C b q))=-(G C (c.AA a b) q):=rfl
lemma oP(c:gV A)(n:NN)(a:A)(b:s)(u:yn (n+1)):xv c (n+1) (G C a (G C b u))=-vm n b (G C a u)-yy n b (xv c n (G C a u)):=rfl
def yt(a:gV A)(n:NN):AL (J A (yn (n+1))) (J A (yn n)):=xG a n+xv a n
end
lemma sY{A e:r}[L A][I C A][L e][I C e](AA:AL A (AL s A))(d:AL e (AL s e))(f:AL A e)(k:∀a b,f (AA a b)=d (f a) b)(n:NN):D (w0 d n) (aS (yn (n+1)) f)=D (aS (yn n) f) (w0 AA n):=by
 induction n with
 | zero=>exact wn λa b q=>by show -(G C (d (f a) b) q)=(aS (yn 0) f) (-(G C (AA a b) q));rw[eW,<-k];rfl
 | succ n j=>have i:∀c y,vm n c ((aS (yn (n+1)) f) y)=(aS (yn (n+1)) f) (vm n c y):=λc=>ap (wn (f:=D (vm n c) (aS (yn (n+1)) f)) (g:=D (aS (yn (n+1)) f) (vm n c)) λ_ _ _=>rfl);have hi:∀c y,yy n c ((aS (yn n) f) y)=(aS (yn (n+1)) f) (yy n c y):=λc=>yB (f:=D (yy n c) (aS (yn n) f)) (g:=D (aS (yn (n+1)) f) (yy n c)) λ_ _=>rfl;exact wn λa c v=>by show -vm n c (G C (f a) v)-yy n c (w0 d n (G C (f a) v))=(aS (yn (n+1)) f) (-vm n c (G C a v)-yy n c (w0 AA n (G C a v)));rw[eO,eW,<-hi,<-i];have h:=ap j (G C a v);change w0 d n (G C (f a) v)=(aS (yn n) f) (w0 AA n (G C a v)) at h;rw[h];rfl
lemma nZ{A:r}[L A][I C A](e:gV A)(n:NN):D (xv e n) (xv e (n+1))=0:=by
 induction n with
 | zero=>exact v2 λa d c q=>by show xv e 0 (xv e 1 (G C a (G C d (G C c q))))=0;rw[oP,qd,oY,eW,uA,sub_neg_eq_add,S,eW,oY,oY,e.Aw,fG,add_neg_cancel]
 | succ n t=>
  exact v2 λa d c b=>by
   show xv e (n+1) (xv e (n+2) (G C a (G C d (G C c b))))=0;rw[oP,qd,oP,eO,eW,eO,eW];have z:xv e (n+1) (yy (n+1) d (vm n c (G C a b)))=-vm n (d*c) (G C a b)-yy n d (xv e n (vm n c (G C a b))):=bm b (by simp)
     (λp k=>by rw[qd,uA,oP,qd,qd,fe])
     (λ_ _ h i=>by rw[bo,S,S,S,S,S,S,h,i];abel)
   have u:∀y:J A (yn n),xv e (n+1) (yy (n+1) d (yy n c y))=-yy n (d*c) y-yy n d (xv e n (yy n c y)):=yB (f:=D (xv e (n+1)) (D (yy (n+1) d) (yy n c)))
     (g:=-(yy n (d*c))-D (yy n d) (D (xv e n) (yy n c)))
     (λm k=>by show xv e (n+1) (yy (n+1) d (yy n c (G C m k)))=-yy n (d*c) (G C m k)-yy n d (xv e n (yy n c (G C m k)));rw[uA,uA,oP,qd];rfl)
   have j:=ap t (G C a (G C c b));change xv e n (xv e (n+1) (G C a (G C c b)))=0 at j;rw[oP,eO,eW] at j;rw[oP,eO,eW,z,u];have x:yy n d (xv e n (vm n c (G C a b)))+yy n d (xv e n (yy n c (xv e n (G C a b))))=0:=(by rw[<-S,show xv e n (vm n c (G C a b))+xv e n (yy n c (xv e n (G C a b)))=0 by rw[<-gg,<-j];abel,eL]);have v:-(-vm n (d*c) (G C a b)-yy n (d*c) (xv e n (G C a b))) -
      (-(-vm n (d*c) (G C a b)-yy n d (xv e n (vm n c (G C a b))))-(-yy n (d*c) (xv e n (G C a b))-yy n d (xv e n (yy n c (xv e n (G C a b))))))
     = -(yy n d (xv e n (vm n c (G C a b)))+yy n d (xv e n (yy n c (xv e n (G C a b))))):=by abel
   rw[v,x,fF]
lemma pF{A:r}[L A][I C A](d:gV A)(n:NN):D (yt d n) (yt d (n+1))=0:=wn λa c v=>by
 show(xG d n+xv d n) (xG d (n+1) (G C a (G C c v))+xv d (n+1) (G C a (G C c v)))=0;have j:=yB (f:=D (D (xG d n) (vm n c)) (bz C A _ a))
  (g:=D (xG d n) (bz C A _ (d.Az a c)))
  (λe b=>by show xG d n (vm n c (G C a (G C e b)))=xG d n (G C (d.Az a c) (G C e b));rw[qd,tJ,tJ,d.Av]) v
 have i:∀y:J A (yn n),xG d n (yy n c y)=(aS (yn n) (a5 d.Az c)) y:=yB (f:=D (xG d n) (yy n c)) (g:=aS (yn n) (a5 d.Az c)) λ_ _=>rfl;have h:=ap (sY d.AA d.AA (a5 d.Az c) (λm k=>d.actLR_comm m k c) n) (G C a v);change xv d n (G C (d.Az a c) v)=(aS (yn n) (a5 d.Az c)) (xv d n (G C a v)) at h;rw[aj,S,S,show xv d n (xv d (n+1) _)=0 from ap (nZ d n) _,e7,tJ,oP,eO,eW,show xG d n (vm n c (G C a v))=xG d n (G C (d.Az a c) v) from j,i,<-h];abel
section BarL
variable (M:r)[L M][I C M][I s M][ep C s M]
def vQ:gV (J s M):=
 let h (c:s):AL (J s M) (J s M):=aS M (aQ C c)
 let e (c:s):AL (J s M) (J s M):=aR s (dS C C M c)
 let j:AL (J s M) (AL s (J s M)):=a5
   (AN h (λ_ _=>bI λ_ _=>by simp only[h,aj,a9,a7,fg,bp]) (λ_ _=>bI λ_ _=>by simp only[h,dI,am,a9,a7,fx,<-bt]))
 let i:AL (J s M) (AL s (J s M)):=a5
   (AN e (λ_ _=>bI λ_ _=>by simp only[e,aj,ba,dU,fh,bo]) (λ_ _=>bI λ_ _=>by simp only[e,dI,am,ba,dU,fu,bw]))
 {
  Az:=j,AA:=i
  Av:=λz d b=>yB (f:=D (h b) (h d)) (g:=h (d*b)) (λa m=>by show(G C (a*d*b) m)=G C (a*(d*b)) m;rw[fe]) z
  Aw:=λz d b=>yB (f:=D (e b) (e d)) (g:=e (b*d)) (λa m=>by show G C a (b•(d•m))=G C a ((b*d)•m);rw[fp]) z
  actLR_comm:=λz d b=>yB (f:=D (h b) (e d)) (g:=D (e d) (h b)) (λ_ _=>rfl) z
  Ax:=yB (f:=h 1) (g:=ae) λa m=>by show(G C (a*1) m)=G C a m;rw[fd]
  Ay:=yB (f:=e 1) (g:=ae) λa m=>by show G C a ((1:s)•m)=G C a m;rw[fo]}
def vY:AL (J (J s M) (yn 0)) M:=
 let c:AL (J s M) M:=bx
  (AN (λa=>(AN (λm=>a•m) (λ_ _=>fj _ _ _) (λb _=>ft _ b _))) (λ_ _=>U λ_=>fh _ _ _) (λb a=>U λm=>fu b a m):AL s (AL M M))
 bx
  (AN (λz=>
     AN (λ(q:C)=>q•c z) (λ_ _=>fh _ _ _) (λb _=>by rw[dI,fv,fp])) (λd e=>U λq=>by show q•c (d+e)=q•c d+q•c e;rw[S,fj]) (λb z=>U λq=>by show q•c (b•z)=b•(q•c z);rw[eJ,ft]))
def xq(n:NN):AL (J (J s M) (yn n)) (J (J s M) (yn (n+1))):=bx
 (AN (λz=>
   bx
    (AN (λa=>(AN (λm=>D (bz C (J s M) (yn (n+1)) (G C (1:s) m)) (bz C s (yn n) a)) (λf d=>U λb=>by show(G C (G C (1:s) (f+d)) (G C a b))=G C (G C (1:s) f) (G C a b)+G C (G C (1:s) d) (G C a b);rw[bo,bp]) (λq m=>U λb=>by
         show(G C (G C (1:s) (q•m)) (G C a b))=q•(G C (G C (1:s) m) (G C a b))
         rw[bw,<-bt]))) (λe c=>U λm=>U λb=>by show(G C (G C (1:s) m) (G C (e+c) b))=G C (G C (1:s) m) (G C e b)+G C (G C (1:s) m) (G C c b);rw[bp,bo]) (λq a=>U λm=>U λb=>by
       show(G C (G C (1:s) m) (G C (q•a) b))=q•(G C (G C (1:s) m) (G C a b))
       rw[<-bt,bw]) :
     AL s (AL M (AL (yn n) (J (J s M) (yn (n+1)))))) z) (λ_ _=>U λ_=>by dsimp;rw[S];rfl) (λ_ _=>U λ_=>by dsimp;rw[eJ];rfl))
lemma tn:c9 (vY M)/\(∀z,vY M z=0↔z ∈ ac (yt (vQ M) 0))/\(∀n z,yt (vQ M) n z=0↔z ∈ ac (yt (vQ M) (n+1))):=by
 let B:AL M (J (J s M) (yn 0)):=(bz C (J s M) C).flip (1:C) |>.comp (bz C s M 1);have d:∀n a m c,xq M n (G C (G C a m) c)=G C (G C (1:s) m) (G C a c):=λ_ _ _ _=>rfl;let t:AL M (AL s M):=a5 (dS C C M).toLinearMap;let h (a:s) (n:NN):AL (J M (yn n)) (J (J s M) (yn n)):=aS (yn n) (bz C s M a);have j:∀n a m u,xv (vQ M) n (G C (G C a m) u)=h a n (w0 t n (G C m u)):=λn a m u=>
  ap (sY t (vQ M).AA (bz C s M a) (λ_ _=>rfl) n) (G C m u)
 have k:∀n a y,yy n a (h 1 n y)=xq M n (h a n y):=λn a=>
  yB (f:=D (yy n a) (h 1 n)) (g:=D (xq M n) (h a n)) λm c=>(d n a m c).symm
 have p:∀n a m u,yy n a (xv (vQ M) n (G C (G C (1:s) m) u))=xq M n (xv (vQ M) n (G C (G C a m) u)):=λn a m u=>by rw[j,j,k]
 have v:∀z,yt (vQ M) 0 (xq M 0 z)+B (vY M z)=z:=λz=>by
  induction z using bm with
  | zero=>simp
  | tmul K q=>
   induction K using bm with
   | zero=>simp
   | tmul a m=>
    rw[d,yt,aj,tJ,oY];show(G C (G C (1*a) m) q)+-(G C (G C (1:s) (a•m)) q)+G C (G C (1:s) (q•(a•m))) (1:C)=G C (G C a m) q
    rw[fc,show(G C (G C (1:s) (q•(a•m))) (1:C))=(G C (G C (1:s) (a•m)) q) by
     rw[bw,<-bt,<-bw,fv,fd]];abel
   | add _ _ i e=>rw[bp,S,S,S,S,add_add_add_comm,i,e]
  | add _ _ i e=>rw[S,S,S,S,add_add_add_comm,i,e]
 have x:D (vY M) (yt (vQ M) 0)=0:=wt λa m u=>yB (f:=D (D (vY M) (yt (vQ M) 0)) (bz C _ _ (G C a m))) (g:=0)
   (λb q=>by
    show vY M ((xG (vQ M) 0+xv (vQ M) 0) (G C (G C a m) (G C b q)))=0;rw[aj,tJ,oY,S,eW]
    show q•((a*b)•m)+-(q•(a•(b•m)))=0;rw[fp,add_neg_cancel]) u
 have A:∀n z,yt (vQ M) (n+1) (xq M (n+1) z)+xq M n (yt (vQ M) n z)=z:=λn z=>by
  induction z using bm with
  | zero=>simp
  | tmul K u=>
   induction K using bm with
   | zero=>simp
   | tmul a m=>
    rw[d,yt,aj,tJ,oP,yt,aj,S];have R:(vQ M).Az (G C (1:s) m) a=G C a m:=(by show(G C (1*a) m)=_;rw[fc]);have P:vm n a (G C (G C (1:s) m) u)=xq M n (xG (vQ M) n (G C (G C a m) u)):=by
     induction u using bm with
     | zero=>simp
     | tmul b c=>change(G C (G C (1:s) m) (G C (a*b) c))=xq M n (xG (vQ M) n (G C (G C a m) (G C b c)));rw[tJ];exact(d n (a*b) m c).symm
     | add _ _ i e=>rw[bo,bo,S,S,S,i,e]
    rw[R,P,p];abel
   | add _ _ i e=>rw[bp,S,S,S,S,add_add_add_comm,i,e]
  | add _ _ i e=>rw[S,S,S,S,add_add_add_comm,i,e]
 refine⟨λm=>⟨B m,by show(1:C)•((1:s)•m)=m;rw[fo,fo]⟩,
  λz=>⟨λF=>by have:=v z;rw[F,eL,e7] at this;exact⟨xq M 0 z,this⟩,λ⟨c,X⟩=>X ▸ ap x c⟩,
  λn z=>⟨λF=>by have:=A n z;rw[F,eL,e7] at this;exact⟨xq M (n+1) z,this⟩,
   λ⟨c,X⟩=>X ▸ ap (pF (vQ M) n) c⟩⟩
end BarL
lemma vs{A g:r}[L A][I C A][L g][I C g](e:gV A)(d:gV g)(f:AL A g)(h:∀a b,f (e.Az a b)=d.Az (f a) b)(j:∀a b,f (e.AA a b)=d.AA (f a) b)(n:NN):D (yt d n) (aS (yn (n+1)) f)=D (aS (yn n) f) (yt e n):=by
 have i:D (xG d n) (aS (yn (n+1)) f)=D (aS (yn n) f) (xG e n):=wn λa b c=>by show xG d n (G C (f a) (G C b c))=(aS (yn n) f) (xG e n (G C a (G C b c)));rw[tJ,tJ,<-h];rfl
 have k:=sY e.AA d.AA f j n;exact U λz=>by show xG d n _+xv d n _=(aS (yn n) f) (xG e n z+xv e n z);rw[S,show xG d n _=_ from ap i z,show xv d n _=_ from ap k z];rfl
def xi(R M V:r)[et R][er C R][L M][I C M][L V][I C V]:AM R (J (J R M) V) (J R (J M V)):=
 {(bJ C R M V).1 with
  invFun:=(bJ C R M V).symm
  left_inv:=(bJ C R M V).left_inv
  right_inv:=(bJ C R M V).right_inv
  map_smul':=λa z=>wL (bJ C R M V).1 a
   (λd v=>bm d (by simp) (λ_ _=>rfl) (λ_ _ c b=>by rw[bp,fj,S,S,fj,c,b])) z}
section BarLAlgB
variable (M:r)[L M][I C M][I s M][ep C s M]
def t4(n:NN):O s (J (J s M) (yn (n+1))) (J (J s M) (yn n)):=AN (yt (vQ M) n) ((yt (vQ M) n).map_add') (λb z=>by
  let f:AL (J s M) (J s M):=aS M (aP C b);have p:∀a c,f ((vQ M).Az a c)=(vQ M).Az (f a) c:=λa c=>
   yB (f:=D f ((vQ M).Az.flip c)) (g:=D ((vQ M).Az.flip c) f)
    (λj m=>by show(G C (b*(j*c)) m)=G C ((b*j)*c) m;rw[fe]) a
  have q:∀a c,f ((vQ M).AA a c)=(vQ M).AA (f a) c:=λa c=>
   yB (f:=D f ((vQ M).AA.flip c)) (g:=D ((vQ M).AA.flip c) f) (λ_ _=>rfl) a
  have i:∀(k:NN) (d:J (J s M) (yn k)),aS (yn k) f d=b•d:=λk d=>
   bm d (by simp)
    (λa u=>bm a (by simp) (λ_ _=>rfl) (λ_ _ h e=>by rw[bp,S,fj,h,e]))
    (λ_ _ h e=>by rw[S,fj,h,e])
  show yt (vQ M) n (b•z)=b•yt (vQ M) n z;rw[<-i (n+1) z,<-i n _];exact ap (vs (vQ M) (vQ M) f p q n) z)
def xZ(n:NN):O s (J s (J M (yn (n+1)))) (J s (J M (yn n))):=D (xi s M (yn n)).1 (D (t4 M n) (xi s M (yn (n+1))).symm.1)
def rd:O s (J s (J M (yn 0))) M:=
 let c:AL (J s (J M (yn 0))) M:=D (vY M) ((xi s M (yn 0)).symm.1.restrictScalars C)
 {
  toFun:=c
  map_add':=c.map_add'
  map_smul':=λb z=>wL c b (λa f=>bm f (by simp)
   (λm q=>by show q•((b*a)•m)=b•(q•(a•m));rw[fp,ft])
   (λ_ _ e d=>by rw[bo,fj,S,S,fj,e,d])) z}
lemma oM:c9 (rd M)/\(∀z,rd M z=0↔z ∈ ac (xZ M 0))/\(∀n z,xZ M n z=0↔z ∈ ac (xZ M (n+1))):=by
 obtain⟨h,f,g⟩:=tn M
 refine⟨λm=>let⟨z,b⟩:=h m;⟨xi s M (yn 0) z,by
   show vY M ((xi s M (yn 0)).symm (xi s M (yn 0) z))=m;rw[bg];exact b⟩,
  λz=>?_,λn z=>?_⟩
 .
  constructor
  .
   intro b;obtain⟨a,e⟩:=(f _).mp b
   exact⟨xi s M (yn 1) a,by
    dsimp only[xZ,ab,bc];rw[bg];exact(o (xi s M (yn 0)) e).trans (bd _ _)⟩
  . rintro⟨a,rfl⟩;show vY M ((xi s M (yn 0)).symm (xi s M (yn 0) (yt (vQ M) 0 _)))=0;rw[bg];exact(f _).mpr ⟨_,rfl⟩
 .
  constructor
  .
   intro b
   have d:yt (vQ M) n ((xi s M (yn (n+1))).symm z)=0:=(xi s M (yn n)).injective (by
     show(xi s M (yn n)) (t4 M n ((xi s M (yn (n+1))).symm z))=(xi s M (yn n)) 0;rw[eL];exact b)
   obtain⟨a,e⟩:=(g n _).mp d
   exact⟨xi s M (yn (n+2)) a,by
    dsimp only[xZ,ab,bc];rw[bg];exact(o (xi s M (yn (n+1))) e).trans (bd _ _)⟩
  . rintro⟨a,rfl⟩;dsimp only[xZ,ab,bc];rw[bg];have c:yt (vQ M) n (yt (vQ M) (n+1) ((xi s M (yn (n+2))).symm a))=0:=(g n _).mpr ⟨_,rfl⟩;show(xi s M (yn n)) (yt (vQ M) n (yt (vQ M) (n+1) _))=0;rw[c,eL]
def mf:AM s ((J s (J M (yn 4))) ⧸ ac (xZ M 4)) (ad (xZ M 2)):=by obtain⟨_,_,c⟩:=oM M;have a:ac (xZ M 4)=ad (xZ M 3):=cB λz=>(c 3 z).symm;have b:ac (xZ M 3)=ad (xZ M 2):=cB λz=>(c 2 z).symm;exact(Submodule.quotEquivOfEq _ _ a).trans ((xZ M 3).quotKerEquivRange.trans (bl _ _ b))
end BarLAlgB
def uT:gV W where
 Az:=
  AN (λz=>
    AN (λb=>z*(G C (xs b) (1:Eo))) (λ_ _=>by rw[S,bp,fg]) (λq _=>by rw[dI,eJ,<-bt,fx])) (λ_ _=>U λ_=>ff _ _ _) (λq _=>U λ_=>by dsimp;exact fw _ _ _)
 AA:=
  AN (λz=>
    AN (λb=>z*(G C (1:E) (w (xs b)))) (λ_ _=>by rw[S,bQ,bo,fg]) (λq _=>by rw[dI,eJ,bS,bw,fx])) (λ_ _=>U λ_=>ff _ _ _) (λq _=>U λ_=>by dsimp;exact fw _ _ _)
 Av z c a:=by show z*(G C (xs c) 1)*(G C (xs a) 1)=z*(G C (xs (c*a)) 1);rw[fe,bL,fd,eT]
 Aw z c a:=by show z*(G C 1 (w (xs c)))*(G C 1 (w (xs a)))=z*(G C 1 (w (xs (a*c))));rw[fe,bL,fc,<-bR,eT]
 actLR_comm z c a:=by show z*(G C 1 (w (xs c)))*(G C (xs a) 1)=z*(G C (xs a) 1)*(G C 1 (w (xs c)));rw[fe,fe,bL,bL,fd,fc,fd,fc]
 Ax z:=by show z*(G C (1:E) (1:Eo))=z;exact fd z
 Ay z:=by show z*(G C (1:E) (1:Eo))=z;exact fd z
abbrev ye(n:NN):r:=J W (yn n)
def dR(n:NN):ye (n+1)→ₗ[W]ye n:=AN (yt uT n) ((yt uT n).map_add') (λz x=>by
  let f:AL W W:=aP C z;have c:∀(k:NN) (a:ye k),aS (yn k) f a=z•a:=λk a=>
   bm a (by simp) (λ_ _=>rfl) (λ_ _ d b=>by rw[S,fj,d,b])
  show yt uT n (z•x)=z•yt uT n x;rw[<-c (n+1) x,<-c n _];exact ap (vs uT uT f (λ_ _=>(fe z _ _).symm) (λ_ _=>(fe z _ _).symm) n) x)
abbrev xu:r:=ye 4 ⧸ ac (dR 4)
instance:cK C (ye 4):=
 letI:cK C (yn 4):=instFinPowB 4
 cK.of_basis ((cO C W).tensorProduct (cO C (yn 4)))
instance:cK C xu:=cV ((aZ C (cg (ac (dR 4)))))
 (b7 _)
instance:cK C gz:=cW
 (AO gz.mk gz.val (λ_=>rfl) (λ_=>rfl) (λ_ _=>rfl) (λ_ _=>rfl))
def wS(n:NN):AM E (gK (ye n)) (J E (J gz (yn n))):=
 let h:AM C Eo gz:=AO (λx=>⟨bO x⟩) (λy=>w y.1) (λ_=>rfl) (λ_=>rfl) (λ_ _=>rfl) (λ_ _=>rfl)
 let i:AM C W (J E gz):=bK (bi C E) h
 let e:AM C (ye n) (J E (J gz (yn n))):=(bK i (bi C (yn n))).trans (bJ C E gz (yn n))
 {
  toFun:=λx=>e x.1
  invFun:=λy=>⟨e.symm y⟩
  left_inv:=λ⟨x⟩=>lp (e.left_inv x)
  right_inv:=λy=>e.right_inv y
  map_add':=λ_ _=>e.map_add' _ _
  map_smul':=λa ⟨x⟩=>
   bm x (by show e ((G C a (1:Eo))•(0:ye n))=_;rw[fk,eL,fk])
    (λz b=>bm z (by show e ((G C a (1:Eo))•(G C (0:W) b))=_;rw[br,fk,eL,fk])
     (λg f=>by show e (G C ((G C a (1:Eo))*(G C g f)) b)=_;rw[bL,fc];rfl)
     (λ_ _ d c=>by show e ((G C a (1:Eo))•(G C (_+_) b))=_;rw[bp,fj,S,S,fj];exact eE (·+·) d c))
    (λ_ _ d c=>by show e ((G C a (1:Eo))•(_+_))=_;rw[fj,S,S,fj];exact eE (·+·) d c)}
lemma uG(n:NN)(x:gK (ye (n+1))):wS n ⟨dR n x.1⟩=wP xs (xZ gz n) (wS (n+1) x):=by
 let i (k:NN):AL (ye k) (gK (ye k)):=
  AN gK.mk (λ_ _=>rfl) (λq x=>(lp (by
    show q•x=(G C (q•(1:E)) (1:Eo))•x
    rw[<-bt,fu,show(G C (1:E) (1:Eo):W)=1 from rfl,fo]) :
    (⟨q•x⟩:gK (ye k))=(q•(1:E))•⟨x⟩).trans (by rw[fu,fo];rfl))
 let d:AL (ye (n+1)) (J E (J gz (yn n))):=D ((aZ C (wS n).1)) (D (i n) (yt uT n));let R:AL (ye (n+1)) (J E (J gz (yn n))):=D ((aZ C (wP xs (xZ gz n)))) (D ((aZ C (wS (n+1)).1)) (i (n+1)))
 exact ap (wt (f:=d) (g:=R) λa b u=>by
  let f:AL (J s gz) W:=bx
   (AN (λc=>
     AN (λy=>G C (a*xs c) (w y.1)) (λ_ _=>by show G C _ (w (_+_))=_;rw[bQ,bo]) (λ_ _=>by show G C _ (w (_•_))=_;rw[bS,bw];rfl)) (λ_ _=>U λ_=>by show(G C (_*xs (_+_)) _)=_;rw[S,fg,bp];rfl) (λ_ _=>U λ_=>by dsimp;rw[eJ,fx,<-bt]))
  have m:∀t c,f ((vQ gz).Az t c)=uT.Az (f t) c:=λt c=>
   yB (f:=D f ((vQ gz).Az.flip c)) (g:=D (uT.Az.flip c) f)
    (λx y=>by
     show(a*xs (x*c))⊗ₜ[C]w y.1=(G C (a*xs x) (w y.1))*(G C (xs c) (1:Eo))
     rw[bL,fd,eT,fe]) t
  have j:∀t c,f ((vQ gz).AA t c)=uT.AA (f t) c:=λt c=>
   yB (f:=D f ((vQ gz).AA.flip c)) (g:=D (uT.AA.flip c) f)
    (λx y=>by
     show(a*xs x)⊗ₜ[C]w (xs c*y.1)=(G C (a*xs x) (w y.1))*(G C (1:E) (w (xs c)))
     rw[bL,fd,<-bR]) t
  have p:=ap (vs (vQ gz) uT f m j n) (G C (G C (1:s) (⟨bO b⟩:gz)) u);have e:(aS (yn (n+1)) f) (G C (G C (1:s) (⟨bO b⟩:gz)) u)=G C (G C a b) u:=(by show(G C (G C (a*xs 1) (w (bO b))) u)=_;rw[eU,fd,bY]);have h:=wt (f:=D (D ((aZ C (wS n).1)) (i n)) (aS (yn n) f))
   (g:=D (xj xs (J gz (yn n)) a) ((aZ C (xi s gz (yn n)).1))) (λ_ _ _=>rfl)
  show wS n ⟨yt uT n (G C (G C a b) u)⟩=wP xs (xZ gz n) (G C a (G C ⟨bO b⟩ u));rw[<-e];show wS n ⟨(D (yt uT n) (aS (yn (n+1)) f)) _⟩=_
  rw[p,ab,show wS n ⟨aS (yn n) f _⟩=xj xs _ a (xi s gz (yn n) _) from ap h _,rZ];rfl) x.1
def yb:AM E (gK xu) ((J E (J gz (yn 4))) ⧸ ac (wP xs (xZ gz 4))):=by
 let c:gK (ye 4)→ₗ[E]
   ((J E (J gz (yn 4))) ⧸ ac (wP xs (xZ gz 4))):=
  D (cg _) (wS 4).1
 have f:∀x:ye 4,x ∈ ac (dR 4)->c ⟨x⟩=0:=by rintro _ ⟨b,rfl⟩;show cg _ (wS 4 ⟨dR 4 b⟩)=0;rw[uG 4 ⟨b⟩];exact(b6 _).mpr ⟨_,rfl⟩
 let k:gK xu→ₗ[E]
   ((J E (J gz (yn 4))) ⧸ ac (wP xs (xZ gz 4))):=
  AN (λ⟨z⟩=>Quotient.liftOn' z (λx=>c ⟨x⟩) (λx y m=>by have d:x-y ∈ ac (dR 4):=(cc (p:=ac (dR 4))).mp (Quotient.sound m);have t:=f (x-y) d;have n:(⟨x-y⟩:gK (ye 4))=⟨x⟩-⟨y⟩:=rfl;rw[n,eO,fA] at t;exact t)) (λ⟨g⟩ ⟨h⟩=>by obtain⟨i,rfl⟩:=b7 _ g;obtain⟨e,rfl⟩:=b7 _ h;exact S c ⟨i⟩ ⟨e⟩) (λa ⟨z⟩=>by
    obtain⟨x,rfl⟩:=b7 _ z
    exact c.map_smul a ⟨x⟩)
 let j:((J E (J gz (yn 4))) ⧸ ac (wP xs (xZ gz 4)))→ₗ[E]
   gK xu:=
  ch _
   (AN (λy=>⟨cg (ac (dR 4)) ((wS 4).symm y).1⟩) (λ_ _=>lp (by rw[S];exact S _ _ _)) (λa y=>lp (by
     show cg _ ((wS 4).symm (a•y)).1=(G C a (1:Eo))•cg _ ((wS 4).symm y).1
     rw[eJ];exact eJ _ _ _)))
   (by
    rintro _ ⟨b,rfl⟩;rw[aM];apply lp;show cg (ac (dR 4)) ((wS 4).symm (wP xs (xZ gz 4) b)).1=0;have u:wP xs (xZ gz 4) b=wS 4 ⟨dR 4 ((wS 5).symm b).1⟩:=(by rw[uG 4 ((wS 5).symm b),bd]);rw[u,bg];exact(b6 _).mpr ⟨_,rfl⟩)
 exact bh k j
  (U λq=>by obtain⟨y,rfl⟩:=b7 _ q;show c ((wS 4).symm y)=b9 y;show b9 (wS 4 ((wS 4).symm y))=b9 y;rw[bd])
  (U λ⟨q⟩=>by obtain⟨x,rfl⟩:=b7 _ q;apply lp;show cg _ ((wS 4).symm (wS 4 ⟨x⟩)).1=b9 x;rw[bg];rfl)
def sv:gT E (gK xu):=by
 obtain⟨v,u,t⟩:=oM gz;obtain⟨x,B,y,A,z,b⟩:=mK;have a:∀n:NN,cK C (J gz (yn n)):=λn=>
  letI:cK C (yn n):=instFinPowB n
  cK.of_basis ((cO C gz).tensorProduct (cO C (yn n)))
 have q:gT s (J s (J gz (yn 0))):=@qM s _ _ _ _ _ (a 0);have i:gT s (J s (J gz (yn 1))):=@qM s _ _ _ _ _ (a 1);have p:gT s (J s (J gz (yn 2))):=@qM s _ _ _ _ _ (a 2);have k:gT s (J s (J gz (yn 3))):=@qM s _ _ _ _ _ (a 3);have j:gT s (s × y8):=(la s).prod tK;let h:=cI (pU q i p k j tr td tc (rd gz) (xZ gz 0) (xZ gz 1) (xZ gz 2) v u (t 0) (t 1) wi wG yA yu x B y A);have e:AM s (ad yu) yQ:=(bl _ _ (cB z)).trans (bk yK b).symm;have g:gT s (ad yu):=tk.ofEquiv e.symm;have m:gT s (ad yu × ((J s (J gz (yn 3))) × (yP × ((J s (J gz (yn 1))) × (s × y8))))):=g.prod (k.prod (td.prod (i.prod j)));have f:gT s (ad (xZ gz 2)):=(m.ofEquiv h.symm).ofProdLeft;have c:gT s ((J s (J gz (yn 4))) ⧸ ac (xZ gz 4)):=f.ofEquiv (mf gz).symm
 letI:cK C (J gz (yn 5)):=a 5
 letI:cK C (J gz (yn 4)):=a 4;have d:=mW xs (xZ gz 4) c;exact d.ofEquiv yb.symm
def w4:W →ₐ[C] W:=bM
 {
  toFun:=λa=>G C (1:E) (w (xd a))
  map_one':=by rw[tm];rfl
  map_mul':=λx y=>by rw[tq,bR,bL,fc]
  map_zero':=by rw[eL,bT,bq]
  map_add':=λx y=>by rw[S,bQ,bo]
  commutes':=λq=>by
   rw[dP,dP];show(1:E)⊗ₜ[C]w (xd (q•(1:E)))=q•(G C (1:E) (1:Eo))
   rw[eJ,tm,bS,bw];rfl}
 {
  toFun:=λb=>G C (xd (bO b)) (1:Eo)
  map_one':=by rw[b5,tm];rfl
  map_mul':=λx y=>by rw[bV,tq,bL,fd]
  map_zero':=by rw[b4,eL,br]
  map_add':=λx y=>by rw[bU,S,bp]
  commutes':=λq=>by
   rw[dP,dP];show G C (xd (bO (q•(1:Eo)))) (1:Eo)=q•(G C (1:E) (1:Eo))
   rw[bW,b5,eJ,tm,<-bt]}
 (λa b=>by show(G C (1:E) (w (xd a)))*(G C (xd (bO b)) (1:Eo))=(G C (xd (bO b)) (1:Eo))*(G C (1:E) (w (xd a)));rw[bL,bL,fc,fd,fd,fc])
lemma sA(a b:E):w4 (G C a (w b))=xd b⊗ₜ[C]w (xd a):=by show(G C (1:E) (w (xd a)))*(G C (xd b) (1:Eo))=_;rw[bL,fc,fd]
lemma rc(z:W):w4 (w4 z)=z:=yB (f:=D w4.toLinearMap w4.toLinearMap) (g:=ae)
 (λa b=>by obtain⟨b,rfl⟩:=bP b;show w4 (w4 (G C a (w b)))=G C a (w b);rw[sA,sA,rn,rn]) z
lemma q6(b:s):xd (xs b)=xs (xo b):=lC rfl (eL vM)
lemma ss(z:W)(b:s):w4 (uT.Az z b)=uT.AA (w4 z) (xo b):=by show w4 (z*(G C (xs b) (1:Eo)))=w4 z*(G C (1:E) (w (xs (xo b))));rw[eT,show(1:Eo)=w (1:E) from rfl,sA,tm,q6]
lemma sD(z:W)(b:s):w4 (uT.AA z b)=uT.Az (w4 z) (xo b):=by show w4 (z*(G C (1:E) (w (xs b))))=w4 z*(G C (xs (xo b)) (1:Eo));rw[eT,sA,tm,q6];rfl
def wl:∀n:NN,AL (yn n) (AL s (yn (n+1)))
 | 0=>a5 (bz C s C)
 | n+1=>bx
  (AN (λb=>
    AN (λa=>
      AN (λc=>G C b (wl n a c)) (λ_ _=>by rw[S,bo]) (λq _=>by rw[dI,eJ,bw])) (λd e=>U λc=>by show G C b (wl n (d+e) c)=G C b (wl n d c)+G C b (wl n e c);rw[S,aj,bo]) (λq a=>U λc=>by
      show G C b (wl n (q•a) c)=q•(G C b (wl n a c))
      rw[eJ,am,bw])) (λ_ _=>U λ_=>U λ_=>bp _ _ _) (λq _=>U λ_=>U λ_=>by
    show(G C (q•_) _)=q•(G C _ _)
    rw[<-bt]))
def v3:∀n:NN,AL (yn n) (yn n)
 | 0=>ae
 | n+1=>bx
  (AN (λb=>D (a5 (wl n) (xo b)) (v3 n)) (λ_ _=>U λ_=>by simp[S]) (λq _=>U λ_=>by simp[eJ]))
lemma pg(u:yn 4):v3 4 (v3 4 u)=u:=ap (v2 (f:=D (v3 4) (v3 4)) (g:=ae) λa c b e=>yB (f:=D (D (v3 4) (v3 4)) (D (bz C _ _ a) (D (bz C _ _ c) (bz C _ _ b)))) (g:=D (bz C _ _ a) (D (bz C _ _ c) (bz C _ _ b))) (λd q=>by
 show G C (xo (xo a)) (G C (xo (xo c)) (G C (xo (xo b)) (G C (xo (xo d)) q)))=_
 rw[rB,rB,rB,rB];rfl) e) u
lemma rO{A:r}[L A][I C A](g:gV A)(a:A)(d f e c b:s)(q:C):yt g 4 (G C a (G C d (G C f (G C e (G C c (G C b q))))))=G C (g.Az a d) (G C f (G C e (G C c (G C b q))))-(G C a (G C (d*f) (G C e (G C c (G C b q)))))+G C a (G C d (G C (f*e) (G C c (G C b q))))-(G C a (G C d (G C f (G C (e*c) (b⊗ₜ[C]q)))))+a⊗ₜ[C](d⊗ₜ[C](f⊗ₜ[C](e⊗ₜ[C]((c*b)⊗ₜ[C]q))))-g.AA a b⊗ₜ[C](d⊗ₜ[C](f⊗ₜ[C](e⊗ₜ[C](c⊗ₜ[C]q)))):=by show xG g 4 _+xv g 4 _=_;rw[tJ,oP,oP,oP,oP,oY];simp only[eO,eW];abel
def xO(n:NN):AL (ye n) (ye n):=bG w4.toLinearMap (v3 n)
lemma sP(x:ye 5):xO 4 (dR 4 x)=-dR 4 (xO 5 x):=ap (v2 (f:=D (xO 4) (yt uT 4)) (g:=-(D (yt uT 4) (xO 5))) λz a b i=>
 let h:=D (bz C W _ z) (D (bz C s _ a) (bz C s _ b))
 ap (v2 (f:=D (D (xO 4) (yt uT 4)) h) (g:=D (-(D (yt uT 4) (xO 5))) h) λd c e q=>by
  show xO 4 (yt uT 4 (G C z (G C a (G C b (G C d (G C c (G C e q)))))))=-yt uT 4 (G C (w4 z) (G C (xo e) (G C (xo c) (G C (xo d) (G C (xo b) (G C (xo a) q))))));rw[rO,rO];simp only[eO,S];change G C (w4 (uT.Az z a)) (G C (xo e) (G C (xo c) (G C (xo d) (G C (xo b) q)))) -
   G C (w4 z) (G C (xo e) (G C (xo c) (G C (xo d) (G C (xo (a*b)) q)))) +
   G C (w4 z) (G C (xo e) (G C (xo c) (G C (xo (b*d)) (G C (xo a) q)))) -
   G C (w4 z) (G C (xo e) (G C (xo (d*c)) (G C (xo b) (G C (xo a) q)))) +
   G C (w4 z) (G C (xo (c*e)) (G C (xo d) (G C (xo b) (G C (xo a) q)))) -
   G C (w4 (uT.AA z e)) (G C (xo c) (G C (xo d) (G C (xo b) (G C (xo a) q))))=_
  rw[ss,sD,sL,sL,sL,sL];abel) i) x
def vH{V:r}[L V][I C V](f:AL (ye 4) V)(k:∀x,f (dR 4 x)=0):AL xu V:=AN (λz=>Quotient.liftOn' z f (λa b h=>by have d:a-b ∈ ac (dR 4):=(cc (p:=ac (dR 4))).mp (Quotient.sound h);obtain⟨c,j⟩:=d;have i:f a-f b=0:=(by rw[<-eO,<-j,k]);exact fA.mp i)) (λe g=>by obtain⟨a,rfl⟩:=b7 _ e;obtain⟨b,rfl⟩:=b7 _ g;exact S f a b) (λq z=>by obtain⟨a,rfl⟩:=b7 _ z;exact eJ f q a)
def yR:AL xu xu:=vH ((aZ C (cg (ac (dR 4)))) |>.comp (xO 4)) (λx=>by simp only[ab,a2,ci];rw[sP];exact(b6 _).mpr ⟨-xO 5 x,eW (dR 4) _⟩)
lemma t2(x:xu):yR (yR x)=x:=by
 obtain⟨u,rfl⟩:=b7 _ x;exact o b9<|yB (f:=D (xO 4) (xO 4)) (g:=ae)
  (λz a=>by show w4 (w4 z)⊗ₜ[C]v3 4 (v3 4 a)=_;rw[rc,pg];rfl) u
lemma uS(z:W)(x:xu):yR (z•x)=w4 z•yR x:=by
 obtain⟨u,rfl⟩:=b7 _ x;exact o (cg _)<|bm u (by simp)
  (λd a=>by show w4 (z*d)⊗ₜ[C]v3 4 a=_;rw[eT];rfl)
  (λ_ _ c b=>by dsimp only at c b ⊢;rw[fj,S,S,fj,c,b])
def sE:gT Eo (gK xu) where
 F:=sv.F
 AH:=
  AN (λx i=>w (xd (sv.AH ⟨yR x.1⟩ i))) (λe d=>funext λi=>by show w (xd (sv.AH ⟨yR (e.1+d.1)⟩ i))=_;rw[S];show w (xd (sv.AH (⟨yR e.1⟩+⟨yR d.1⟩) i))=_;rw[S,dy,S,bQ];rfl) (λb x=>funext λi=>by
    obtain⟨b,rfl⟩:=bP b;show w (xd (sv.AH ⟨yR ((G C (1:E) (w b))•x.1)⟩ i))=w b*w (xd (sv.AH ⟨yR x.1⟩ i));rw[uS,sA,tm];show w (xd (sv.AH (xd b•(⟨yR x.1⟩:gK xu)) i))=_
    rw[eJ,dz,fv,tq,rn,bR])
 AI:=
  AN (λv=>⟨yR (sv.AI (λi=>xd (bO (v i)))).1⟩) (λc a=>lp<|by
    have f:(λi=>xd (bO ((c+a) i)))=(λi=>xd (bO (c i)))+(λi=>xd (bO (a i))):=funext λi=>by show xd (bO (c i+a i))=xd (bO (c i))+xd (bO (a i));rw[bU,S]
    rw[f,S];exact S yR _ _) (λb v=>lp<|by
    obtain⟨b,rfl⟩:=bP b;have f:(λi=>xd (bO ((w b•v) i)))=xd b•(λi=>xd (bO (v i))):=funext λi=>by show xd (bO (w b*v i))=xd b*xd (bO (v i));rw[bV,bX,tq]
    rw[f,eJ];show yR ((G C (xd b) (1:Eo))•_)=(G C (1:E) (w b))•yR _
    rw[uS,show(1:Eo)=w (1:E) from rfl,sA,tm,rn])
 i:=λ⟨x⟩=>lp<|by
  have f:(λi=>xd (bO (w (xd (sv.AH ⟨yR x⟩ i)))))=sv.AH ⟨yR x⟩:=funext λi=>by rw[bX,rn]
  show yR (sv.AI (λi=>xd (bO (w (xd (sv.AH ⟨yR x⟩ i)))))).1=x;rw[f,sv.i];exact t2 x
structure gB where val:C
lemma lB{x y:gB}(h:x.1=y.1):x=y:=by cases x;cases y;congr
instance:L gB:=dX ⟨gB.val,gB.mk,λ_=>rfl,λ_=>rfl⟩
instance:I C gB where
 smul q x:=⟨q*x.1⟩
 one_smul _:=lB (fc _)
 mul_smul _ _ _:=lB (fe _ _ _)
 smul_zero _:=lB (fz _)
 smul_add _ _ _:=lB (fg _ _ _)
 add_smul _ _ _:=lB (ff _ _ _)
 zero_smul _:=lB (fy _)
instance:I s gB where
 smul b x:=⟨yc (xs b)*x.1⟩
 one_smul x:=lB (by show yc (xs 1)*x.1=x.1;rw[eU,eU,fc])
 mul_smul a b x:=lB (by
  show yc (xs (a*b))*x.1=yc (xs a)*(yc (xs b)*x.1);rw[eT,eT,fe])
 smul_zero _:=lB (fz _)
 smul_add _ _ _:=lB (fg _ _ _)
 add_smul a b x:=lB (by
  show yc (xs (a+b))*x.1=yc (xs a)*x.1+yc (xs b)*x.1;rw[S,S,ff])
 zero_smul x:=lB (by
  show yc (xs 0)*x.1=0;rw[eL,eL,fy])
instance:ep C s gB where
 smul_assoc q b x:=lB (by
  show yc (xs (q•b))*x.1=q*(yc (xs b)*x.1);rw[eJ,eJ,fv,fe])
instance:cK C gB:=cW
 (AO gB.mk gB.val (λ_=>rfl) (λ_=>rfl) (λ_ _=>rfl) (λ_ _=>rfl))
lemma m4:sO≠0:=λh=>by have a:=o (λx:E=>x.φ.f.f) h;simp[sO,l,fC] at a
def r7{V b:r}[L V][I C V][L b][I C b](f:AL V b):AK (J E V) (J E b):=AN (aR E f) (S _) (λa z=>wL (aR E f) a (λ_ _=>rfl) z)
section
variable {M b:r}[L M]
lemma n4[I Eo M][L b](e:gT Eo M)(h:M →+ b)(d:∀(a:E) (m:M),yc a=0->h (w a•m)=0)(z:M)(k:w sO•z=0):h z=0:=by
 rw[e.AB z,eV];refine de λi _=>?_;have g:w sO*e.AH z i=0:=by have j:=ez (e.AH.map_smul (w sO) z) i;rw[k,eL,dB] at j;exact j.symm
 have f:yc (bO (e.AH z i))=0:=by have c:bO (e.AH z i)*sO=0:=(by simpa[bV] using o bO g);rw[mS] at c;exact(f6.mp c).resolve_right m4
 rw[<-bY (e.AH z i)];exact d _ _ f
def qS[I E M][I Eo M][eo E Eo M][L b][I E b](j:AK M b)(f:∀z:M,w sO•z=0->j z=0):AK (um M) b:=AN (λy=>j (cG y.2)) (λd c=>by have i:w sO•cG d.2=d.1:=cH d.2;have m:w sO•cG c.2=c.1:=cH c.2;have h:w sO•cG (d+c).2=d.1+c.1:=cH (d+c).2;have e:w sO•(cG (d+c).2-(cG d.2+cG c.2))=0:=(by rw[fr,fj,h,i,m,e9]);have g:=f _ e;rw[eO,S,fA] at g;exact g) (λa y=>by have i:w sO•cG y.2=y.1:=cH y.2;have k:w sO•cG (a•y).2=a•y.1:=cH (a•y).2;have e:w sO•(cG (a•y).2-a•cG y.2)=0:=(by rw[fr,ft,k,i,e9]);have g:=f _ e;rw[eO,eJ,fA] at g;exact g)
lemma n7[I E M][I Eo M][eo E Eo M][L b][I E b](d:AK M b)(a:∀z:M,w sO•z=0->d z=0)(y:um M)(x:M)(f:w sO•x=y.1):qS d a y=d x:=by
 have g:w sO•cG y.2=y.1:=cH y.2;have c:w sO•(cG y.2-x)=0:=by rw[fr,g,f,e9]
 have e:=a _ c;rw[eO,fA] at e;exact e
lemma ol[I C M][I s M][ep C s M][L b][I C b][I s b][ep C s b](d:O s M b)(n:NN):D (r7 (aS (yn n) ((aZ C d)))) (wP xs (xZ M n))=D (wP xs (xZ b n)) (r7 (aS (yn (n+1)) ((aZ C d)))):=by
 let g:AL (J s M) (J s b):=aR s ((aZ C d));have j:∀t c,g ((vQ M).Az t c)=(vQ b).Az (g t) c:=λt c=>
  yB (f:=D g ((vQ M).Az.flip c)) (g:=D ((vQ b).Az.flip c) g) (λ_ _=>rfl) t
 have k:∀t c,g ((vQ M).AA t c)=(vQ b).AA (g t) c:=λt c=>
  yB (f:=D g ((vQ M).AA.flip c)) (g:=D ((vQ b).AA.flip c) g)
   (λx y=>by show G C x (d (c•y))=G C x (c•d y);rw[d.map_smul]) t
 exact U λy=>ap (wn (f:=(aZ C (D (r7 (aS (yn n) ((aZ C d)))) (wP xs (xZ M n))))) (g:=(aZ C (D (wP xs (xZ b n)) (r7 (aS (yn (n+1)) ((aZ C d))))))) λh v a=>by
   dsimp only[a2,ab];change aR E (aS (yn n) ((aZ C d)))
    (xj xs _ h (xZ M n (G C (1:s) (G C v a)))) =
    xj xs _ h (xZ b n (G C (1:s) (G C (d v) a)))
   have i:=wn (f:=D (aR E (aS (yn n) ((aZ C d)))) (xj xs _ h))
    (g:=D (xj xs _ h) (aR s (aS (yn n) ((aZ C d))))) (λ_ _ _=>rfl)
   rw[show aR E (aS (yn n) ((aZ C d))) (xj xs _ h (xZ M n (G C (1:s) (G C v a))))=xj xs _ h (aR s (aS (yn n) ((aZ C d))) (xZ M n (G C (1:s) (G C v a)))) from ap i _];congr 1;have e:=wt (f:=D (aR s (aS (yn n) ((aZ C d)))) ((aZ C (xi s M (yn n)).1)))
    (g:=D ((aZ C (xi s b (yn n)).1)) (aS (yn n) g)) (λ_ _ _=>rfl)
   show aR s (aS (yn n) ((aZ C d))) (xi s M (yn n) (yt (vQ M) n (G C (G C (1:s) v) a)))=xi s b (yn n) (yt (vQ b) n (G C (G C (1:s) (d v)) a));rw[show aR s (aS (yn n) ((aZ C d))) (xi s M (yn n) (yt (vQ M) n (G C (G C (1:s) v) a)))=xi s b (yn n) (aS (yn n) g (yt (vQ M) n (G C (G C (1:s) v) a))) from ap e _]
   exact o (xi s b (yn n)) (ap (vs (vQ M) (vQ b) g j k n) (G C (G C (1:s) v) a)).symm) y
end
def wI:O s gz gB:=AN (λx=>⟨yc x.1⟩) (λ_ _=>lB (S yc _ _)) (λb x=>lB (by show yc (xs b*x.1)=yc (xs b)*yc x.1;exact eT yc _ _))
def xc(n:NN):AK (gK (ye n)) (J E (J gB (yn n))):=D (r7 (aS (yn n) ((aZ C wI)))) (wS n).1
lemma uM(n:NN)(x:gK (ye (n+1))):xc n ⟨dR n x.1⟩=wP xs (xZ gB n) (xc (n+1) x):=by show r7 (aS (yn n) ((aZ C wI))) (wS n ⟨dR n x.1⟩)=_;rw[uG n x];exact ap ((ol wI n)) (wS (n+1) x)
abbrev wW:r:=(J E (J gB (yn 4))) ⧸ ac (wP xs (xZ gB 4))
def yM:AK (gK xu) wW:=
 let h:AL (ye 4) wW:=
  AN (λx=>cg _ (xc 4 ⟨x⟩)) (λg c=>by show cg _ (xc 4 (⟨g⟩+⟨c⟩))=_;rw[S,S]) (λq x=>by
    have i:(⟨q•x⟩:gK (ye 4))=(q•(1:E))•(⟨x⟩:gK (ye 4)):=lp<|by
     show q•x=(G C (q•(1:E)) (1:Eo))•x;rw[<-bt,fu,show(G C (1:E) (1:Eo):W)=1 from rfl,fo]
    show cg _ (xc 4 ⟨q•x⟩)=q•cg _ (xc 4 ⟨x⟩)
    rw[i,eJ,eJ,fu,fo])
 let e:AL xu wW:=vH h (λb=>by show cg _ (xc 4 ⟨dR 4 b⟩)=0;rw[uM 4 ⟨b⟩];exact(b6 _).mpr ⟨_,rfl⟩)
 (AN (λ⟨z⟩=>e z) (λ⟨d⟩ ⟨f⟩=>S e d f) (λa ⟨z⟩=>by
   obtain⟨x,rfl⟩:=b7 _ z;show cg _ (xc 4 (a•(⟨x⟩:gK (ye 4))))=a•cg _ (xc 4 ⟨x⟩)
   rw[eJ,eJ]))
lemma vf(c:E)(z:gK xu)(m:yc c=0):yM (w c•z)=0:=by
 rcases z with ⟨z⟩;obtain⟨x,rfl⟩:=b7 _ z;show cg _ (xc 4 ⟨(G C (1:E) (w c))•x⟩)=0;have k:xc 4 ⟨(G C (1:E) (w c))•x⟩=0:=by
  induction x using bm with
  | zero=>change xc 4 ⟨(G C (1:E) (w c))•(0:ye 4)⟩=0;rw[fk];exact eL _
  | tmul n d=>
   induction n using bm with
   | zero=>change xc 4 ⟨(G C (1:E) (w c))•(G C (0:W) d)⟩=0;rw[br,fk];exact eL _
   | tmul a b=>
    obtain⟨b,rfl⟩:=bP b
    rw[show(G C (1:E) (w c))•(G C (G C a (w b)) d)=(G C (G C a (w (b*c))) d) by
     show(G C ((G C (1:E) (w c))*(G C a (w b))) d)=_;rw[bL,fc,<-bR]]
    show G C a (G C (⟨yc (b*c)⟩:gB) d)=0;rw[eT,m,fz];show G C a (G C (0:gB) d)=0;rw[br,bq]
   | add h i f e=>rw[show(⟨(G C (1:E) (w c))•(G C (h+i) d)⟩:gK (ye 4))=⟨(G C (1:E) (w c))•(G C h d)⟩+⟨(G C (1:E) (w c))•(G C i d)⟩ from lp (by rw[bp,fj];rfl),S,f,e,e7]
  | add j g f e=>rw[show(⟨(G C (1:E) (w c))•(j+g)⟩:gK (ye 4))=⟨(G C (1:E) (w c))•j⟩+⟨(G C (1:E) (w c))•g⟩ from lp (fj _ _ _),S,f,e,e7]
 rw[k,eL]
def yv:O s gB gz:=AN (λa=>⟨a.1•sO⟩) (λ_ _=>lr (fh _ _ _)) (λb a=>lr<|by
  show(yc (xs b)*a.1)•sO=xs b*(a.1•sO);rw[fx,mS,fq,fE])
def zi(n:NN):AK (J E (J gB (yn n))) (gK (ye n)):=D (wS n).symm.1 (r7 (aS (yn n) ((aZ C yv))))
lemma w6(u:J E (J gB (yn 5))):zi 4 (wP xs (xZ gB 4) u)=⟨dR 4 (zi 5 u).1⟩:=by apply(wS 4).injective;rw[uG 4 (zi 5 u)];show(wS 4) ((wS 4).symm (r7 (aS (yn 4) ((aZ C yv))) (wP xs (xZ gB 4) u)))=wP xs (xZ gz 4) ((wS 5) ((wS 5).symm (r7 (aS (yn 5) ((aZ C yv))) u)));rw[bd,bd];exact ap ((ol yv 4)) u
def wk:AK (J E (J gB (yn 4))) (gK (ye 4)):=
 let b:AL gB gz:=AN (λa=>⟨a.1•(1:E)⟩) (λ_ _=>lr (fh _ _ _)) (λ_ _=>lr (fp _ _ _))
 D (wS 4).symm.1 (r7 (aS (yn 4) b))
lemma ta(u:J E (J gB (yn 4))):w sO•(⟨cg _ (wk u).1⟩:gK xu)=⟨cg _ (zi 4 u).1⟩:=by
 let b:AL (J E (J gB (yn 4))) (ye 4):=
  AN (λv=>(G C (1:E) (w sO))•(wk v).1) (λ_ _=>by show _•(wk (_+_)).1=_;rw[S];exact fj _ _ _) (λq v=>by
    show _•(wk (q•v)).1=q•_;have e:wk (q•v)=(q•(1:E))•wk v:=(by rw[<-eJ,fu,fo]);rw[e];show(G C (1:E) (w sO))•((G C (q•(1:E)) (1:Eo))•(wk v).1)=_
    rw[<-bt,fu,show(G C (1:E) (1:Eo):W)=1 from rfl,fo,ft])
 let R:AL (J E (J gB (yn 4))) (ye 4):=
  AN (λv=>(zi 4 v).1) (λ_ _=>o gK.val (S _ _ _)) (λq v=>by
    show(zi 4 (q•v)).1=q•(zi 4 v).1;have e:zi 4 (q•v)=(q•(1:E))•zi 4 v:=(by rw[<-eJ,fu,fo]);rw[e];show((G C (q•(1:E)) (1:Eo))•(zi 4 v).1)=_
    rw[<-bt,fu,show(G C (1:E) (1:Eo):W)=1 from rfl,fo])
 have h:=ap (wn (f:=b) (g:=R) λa c d=>by
  show(G C ((G C (1:E) (w sO))*(G C a (w (c.1•(1:E))))) d)=G C (G C a (w (c.1•sO))) d
  rw[bL,fc,<-bR,fw,fc]) u
 exact lp (o (cg _) h)
lemma s4(u:ye 4):(zi 4 (xc 4 ⟨u⟩)).1=(G C (1:E) (w sO))•u:=by
 let c:AL (ye 4) (ye 4):=
  AN (λv=>(zi 4 (xc 4 ⟨v⟩)).1) (λ_ _=>o gK.val (by show zi 4 (xc 4 (⟨_⟩+⟨_⟩))=_;rw[S,S];rfl)) (λq v=>by
    have e:(⟨q•v⟩:gK (ye 4))=(q•(1:E))•(⟨v⟩:gK (ye 4)):=lp<|by
     show q•v=(G C (q•(1:E)) (1:Eo))•v;rw[<-bt,fu,show(G C (1:E) (1:Eo):W)=1 from rfl,fo]
    show(zi 4 (xc 4 ⟨q•v⟩)).1=q•(zi 4 (xc 4 ⟨v⟩)).1;rw[e,eJ,eJ];show(G C (q•(1:E)) (1:Eo))•_=_
    rw[<-bt,fu,show(G C (1:E) (1:Eo):W)=1 from rfl,fo])
 let R:AL (ye 4) (ye 4):=dS C C (ye 4) (G C (1:E) (w sO))
 exact ap (wt (f:=c) (g:=R) λa b d=>by
  obtain⟨b,rfl⟩:=bP b;show(G C (G C a (w (yc b•sO))) d)=G C ((G C (1:E) (w sO))*(G C a (w b))) d
  rw[bL,fc,<-bR,mS]) u
def m7:AM E (um (gK xu)) wW:=by
 have d:∀z:gK xu,w sO•z=0->yM z=0:=n4 sE yM.toAddMonoidHom vf;let h:AK (um (gK xu)) wW:=qS yM d;let e:AK (J E (J gB (yn 4))) (um (gK xu)):=
  AN (λu=>⟨⟨cg _ (zi 4 u).1⟩,⟨⟨cg _ (wk u).1⟩,ta u⟩⟩) (λj k=>c2 (lp (by show cg _ (zi 4 (j+k)).1=_;rw[S];exact S _ _ _))) (λa u=>c2 (lp (by
    show cg _ (zi 4 (a•u)).1=(G C a (1:Eo))•cg _ (zi 4 u).1
    rw[eJ];exact eJ _ _ _)))
 let i:AK wW (um (gK xu)):=ch _ e (by
   rintro _ ⟨c,rfl⟩;rw[aM];apply c2;apply lp;show cg _ (zi 4 (wP xs (xZ gB 4) c)).1=0;rw[w6];exact(b6 _).mpr ⟨_,rfl⟩)
 refine bh h i (U λq=>?_) (U λy=>?_)
 .
  obtain⟨u,rfl⟩:=b7 _ q;dsimp only[ab,ag];show h (e u)=b9 u;rw[n7 yM d (e u) ⟨cg _ (wk u).1⟩ (ta u)]
  exact o b9<|ap (wn (f:=(aZ C (D (xc 4) wk))) (g:=ae) λa b c=>by
    show G C a (G C (⟨yc (b.1•(1:E))⟩:gB) c)=G C a (G C b c)
    rw[eJ,eU,fv,fd]) u
 . obtain⟨x,m⟩:=y.2;apply c2;show(i (h y)).1=y.1;rw[n7 yM d y x m,<-m];rcases x with ⟨z⟩;obtain⟨u,rfl⟩:=b7 _ z;exact lp<|o (cg _) (s4 u)
def ur(e:s):ew s s where
 carrier:={a | a*e=a}
 add_mem' c d:=by show(_+_)*e=_+_;rw[ff,c,d]
 zero_mem':=fy e
 smul_mem' b a c:=by show(b*a)*e=b*a;rw[fe,c]
abbrev PB(n:NN):r:=∀i:ev (n+1),ur (xb i.1 (n-i.1))
abbrev tZ(n:NN):gT s (PB n) where
 F:=n+1
 AH:=AN (λu i=>(u i).1) (λ_ _=>rfl) (λ_ _=>rfl)
 AI:=
  AN (λv i=>⟨v i*xb i.1 (n-i.1),by
    show v i*xb i.1 (n-i.1)*xb i.1 (n-i.1)=_;rw[fe,oZ]⟩) (λ_ _=>funext λ_=>c2 (ff _ _ _)) (λa v=>funext λi=>c2 (by
    show(a*v i)*xb i.1 (n-i.1)=a*(v i*xb i.1 (n-i.1))
    exact fe a _ _))
 i u:=funext λi=>c2 (u i).2
def wp(i j:NN):s:=l (rC (i+1)) (wY j)
def vW(i j:NN):s:=((-1:C)^i)•l (wY i) (rC (j+1))
lemma qj(i j:NN):xs (wp i j)=wZ i j:=rfl
lemma qO(i j:NN):xs (vW i j)=w9 i j:=by apply lC;rfl;simp[w9,xs]
lemma m8(i j:NN):wp i j*xb i j=wp i j:=by have:=o gG.b (nJ i j);exact this
lemma nc(i j:NN):vW i j*xb i j=vW i j:=by have:=o gG.b (nN i j);exact this
def zd(n:NN):PB (n+1)→ₗ[s]PB n:=AN (λu i=>⟨(u ⟨i.1+1,by omega⟩).1*wp i.1 (n-i.1) +
   (u ⟨i.1,by omega⟩).1*vW i.1 (n-i.1),by
    show(_+_)*xb i.1 (n-i.1)=_;rw[ff,fe,fe,m8,nc]⟩) (λ_ _=>funext λ_=>c2 (by simp[ff];abel)) (λa u=>funext λi=>c2 (by
  show(a*_)*_+(a*_)*_=a*(_*_+_*_);rw[fg,fe,fe]))
def xF:O s (PB 0) gB:=AN (λu=>⟨(u 0).1.f.f⟩) (λ_ _=>lB rfl) (λb u=>lB (by
  show yc (xs (b*(u 0).1))=yc (xs b)*yc (xs (u 0).1);rw[eT,eT]))
def w8(k:NN)(v:PE k):PB k:=λi=>
 let q:=xM 0 i.1 (k-i.1) (by omega)
 ⟨(v q).1.b,by
  have a:=(v q).2;simp only[q,vX,wo] at a;exact o gG.b a⟩
def xH(k:NN)(c:k<=4)(u:PB k):PE k:=λt=>
 ⟨⟨(u ⟨t.1.2.1.1,by have:=t.2;omega⟩).1,0⟩,by
  have d:t.1.1.1=0:=(by have:=t.2;omega);have a:t.1.2.2.1=k-t.1.2.1.1:=(by have:=t.2;omega);apply lC
  .
   change(u ⟨t.1.2.1.1,by have:=t.2;omega⟩).1*xb t.1.2.1.1 t.1.2.2.1 =
    (u ⟨t.1.2.1.1,by have:=t.2;omega⟩).1
   have b:(u ⟨t.1.2.1.1,by have:=t.2;omega⟩).1*xb t.1.2.1.1 (k-t.1.2.1.1) =
     (u ⟨t.1.2.1.1,by have:=t.2;omega⟩).1:=(u ⟨t.1.2.1.1,by have:=t.2;omega⟩).2
   exact(o (λj=>(u ⟨t.1.2.1.1,by have:=t.2;omega⟩).1*xb t.1.2.1.1 j) a).trans b
  . simp[Z.k,Z.z4]⟩
lemma rq(k:NN)(a:k<=4)(u:PB k):w8 k (xH k a u)=u:=by funext i;apply c2;dsimp only[w8,xH];have hi:(xM (n:=k) 0 i.1 (k-i.1) (by omega)).1.2.1.1=i.1:=vX (by omega);exact o (λx:ev (k+1)=>(u x).1) (dt hi)
lemma rr(k:NN)(v:PE (k+1)):w8 k (xw k v)=zd k (w8 (k+1) v):=by
 funext i;apply c2;show((xw k v) (xM 0 i.1 (k-i.1) (by omega))).1.b=_;rw[sq];have a:(if h:2<=i.1/\2<=k-i.1 then (v (xM (0+1) (i.1-2) (k-i.1-2) (by omega))).1*xa (i.1-2) (k-i.1-2) else 0).b=0:=by split_ifs <;> simp[xa]
 show((_:E)+(_:E)).b=_;rw[gG.add_b,a,e7];show _*wp i.1 (k-i.1)+_*vW i.1 (k-i.1)=_;have c:xM (n:=k+1) 0 (i.1+1) (k-i.1) (by omega) =
   xM (n:=k+1) 0 (i.1+1) (k+1-(i.1+1)) (by omega):=
  jB rfl rfl (by simp)
 have d:xM (n:=k+1) 0 i.1 (k-i.1+1) (by omega) =
   xM (n:=k+1) 0 i.1 (k+1-i.1) (by omega):=
  jB rfl rfl (by simp only[wo];omega)
 rw[c,d];rfl
lemma rM(k:NN)(v:k<=3)(u:PB (k+1)):xw k (xH (k+1) (by omega) u)=xH k (by omega) (zd k u):=by
 funext t;apply c2;rcases t with ⟨⟨⟨m,x⟩,⟨i,hi⟩,⟨j,q⟩⟩,c⟩;dsimp only at c ⊢;have g:m=0:=by omega
 subst g;have d:¬(2<=i/\2<=j):=by omega
 have a:j=k-i:=by omega
 show((xw k (xH (k+1) (by omega) u)) (xM 0 i j c)).1=(xH k (by omega) (zd k u) (xM 0 i j c)).1;apply lC
 . have e:=o (λp:PB k=>(p ⟨i,by omega⟩).1) (rr k (xH (k+1) (by omega) u));rw[rq] at e;have f:xM (n:=k) 0 i (k-i) (by omega)=xM (n:=k) 0 i j c:=jB rfl rfl (by simp[a]);dsimp only[w8] at e;rw[f] at e;show((xw k (xH (k+1) (by omega) u)) (xM 0 i j c)).1.b=(zd k u ⟨i,by omega⟩).1;exact e
 . have h:=o gG.φ (sq k (xH (k+1) (by omega) u) 0 i j c);rw[f8 d,e7] at h;show((xw k (xH (k+1) (by omega) u)) (xM 0 i j c)).1.φ=0;rw[h];simp[xH,wZ,w9,Z.k,Z.z4]
lemma va:c9 xF/\(∀u,xF u=0↔u ∈ ac (zd 0))/\(∀u,zd 0 u=0↔u ∈ ac (zd 1))/\(∀u,zd 1 u=0↔u ∈ ac (zd 2))/\(∀u,zd 2 u=0↔u ∈ ac (zd 3))/\(∀u,zd 3 u=0↔u ∈ ac (zd 4)):=by
 have m:c9 xF:=λ⟨q⟩=>
  ⟨λi=>⟨q•xb 0 0,by
    show(q•xb 0 0)*xb i.1 (0-i.1)=q•xb 0 0;have B:i.1=0:=(by omega);rw[B,Nat.sub_zero,fw,oZ]⟩,
   lB (by show(q•l fC fC).f.f=q;simp[l,fC])⟩
 have F:∀u,xF u=0↔u ∈ ac (zd 0):=λu=>by
  constructor
  . intro y;have e:zA (xH 0 (by omega) u)=0:=lx (o gB.val y);obtain⟨v,p⟩:=(ms _).mp e;exact⟨w8 1 v,by rw[<-rr,p,rq]⟩
  . rintro⟨b,rfl⟩;have e:zA (xw 0 (xH 1 (by omega) b))=0:=(ms _).mpr ⟨_,rfl⟩;rw[rM 0 (by omega)] at e;exact lB (o gJ.val e)
 have c:∀k (R:k<=2) (u:PB (k+1)),zd k u=0↔u ∈ ac (zd (k+1)):=λk R u=>by
  constructor
  . intro y;have d:xw k (xH (k+1) (by omega) u)=0:=(by rw[rM k (by omega),y];funext t;apply c2;exact lC rfl rfl);obtain⟨v,p⟩:=rV k _ d;exact⟨w8 (k+2) v,by rw[<-rr,p,rq]⟩
  .
   rintro⟨b,rfl⟩;have g:xw k (xw (k+1) (xH (k+2) (by omega) b))=0:=
    ap ((ou k)) _
   have z:=o (w8 k) g;rw[rr,rr,rq] at z;exact z
 have K:∀u:PB 4,zd 3 u=0↔u ∈ ac (zd 4):=λu=>by
  constructor
  . intro y;have d:xw 3 (xH 4 (by omega) u)=0:=(by rw[rM 3 (by omega),y];funext t;apply c2;exact lC rfl rfl);obtain⟨v,p⟩:=rV 3 _ d;exact⟨w8 5 v,by rw[<-rr,p,rq]⟩
  .
   rintro⟨b,rfl⟩;let A:PE 5:=λa=>
    if h:a.1.1.1=0 then
     ⟨⟨(b ⟨a.1.2.1.1,by have:=a.2;omega⟩).1,0⟩,by
      have M:a.1.2.2.1=5-a.1.2.1.1:=(by have:=a.2;omega);apply lC
      .
       change(b ⟨a.1.2.1.1,by have:=a.2;omega⟩).1*xb a.1.2.1.1 a.1.2.2.1 =
        (b ⟨a.1.2.1.1,by have:=a.2;omega⟩).1
       have P:(b ⟨a.1.2.1.1,by have:=a.2;omega⟩).1*xb a.1.2.1.1 (5-a.1.2.1.1) =
         (b ⟨a.1.2.1.1,by have:=a.2;omega⟩).1:=(b ⟨a.1.2.1.1,by have:=a.2;omega⟩).2
       exact(o (λj=>(b ⟨a.1.2.1.1,by have:=a.2;omega⟩).1*xb a.1.2.1.1 j) M).trans P
      . simp[Z.k,Z.z4]⟩
    else 0
   have X:w8 5 A=b:=funext λi=>c2<|by
    dsimp only[w8,A];rw[f9 (by rw[wr])];have hi:(xM (n:=5) 0 i.1 (5-i.1) (by omega)).1.2.1.1=i.1:=vX (by omega);exact o (λx:ev 6=>(b x).1) (dt hi)
   have g:xw 3 (xw 4 A)=0:=ap ((ou 3)) A;have z:=o (w8 3) g;rw[rr,rr,X] at z;exact z
 exact⟨m,F,c 0 (by omega),c 1 (by omega),c 2 (by omega),K⟩
def vI:O s (J s ((ev 6->C) × (ev 5->C))) (J s (ev 5->C)):=
 let c:=oT s 5
 let d:=oT s 6
 let b:=ph s (ev 6->C) (ev 5->C)
 let f:O s ((ev 6->s) × (ev 5->s)) (ev 5->s):=
  AN (λp i=>
    (p.1 ⟨i.1+1,by omega⟩*xb (i.1+1) (4-i.1))*wp i.1 (4-i.1) +
    (p.1 ⟨i.1,by omega⟩*xb i.1 (5-i.1))*vW i.1 (4-i.1) +
    p.2 i*(1-xb i.1 (4-i.1))) (λ_ _=>funext λ_=>by simp[ff];abel) (λa p=>funext λi=>by
    show((a*_)*_)*_+((a*_)*_)*_+(a*_)*_=a*(((_*_)*_+(_*_)*_)+_*_)
    rw[fg,fg,fe a,fe a,fe a,fe a,fe a])
 D c.1 (D f (D (d.symm.1.prodMap c.symm.1) b.1))
lemma o2:Nonempty (AM s ((J s (ev 5->C)) ⧸ ac vI) (ad (zd 2))):=by
 let e:=oT s 5;let n:=oT s 6;let g:=ph s (ev 6->C) (ev 5->C);obtain⟨_,_,_,_,F,K⟩:=va;let f:O s (J s (ev 5->C)) (PB 4):=D (tZ 4).AI e.symm.1;have j:∀z,z ∈ ac vI->zd 3 (f z)=0:=by
  rintro _ ⟨a,rfl⟩;let p:=(n.symm.1.prodMap e.symm.1) (g a);have h1:f (vI a)=zd 4 ((tZ 5).AI p.1):=funext λi=>c2<|by
   dsimp only[f,vI,tZ,ab,bc];rw[bg]
   change(((p.1 ⟨i.1+1,by omega⟩*xb (i.1+1) (4-i.1))*wp i.1 (4-i.1) +
    (p.1 ⟨i.1,by omega⟩*xb i.1 (5-i.1))*vW i.1 (4-i.1) +
    p.2 i*(1-xb i.1 (4-i.1)))*xb i.1 (4-i.1))=_
   have m:(1-xb i.1 (4-i.1))*xb i.1 (4-i.1)=0:=(by rw[gi,fc,oZ,e9]);rw[ff,ff,fe (p.2 i),m,fz,e7,fe _ (wp _ _),m8,fe _ (vW _ _),nc];have h:5-(i.1+1)=4-i.1:=(by omega);change _=(p.1 ⟨i.1+1,by omega⟩*xb (i.1+1) (5-(i.1+1)))*wp i.1 (4-i.1) +
    (p.1 ⟨i.1,by omega⟩*xb i.1 (5-i.1))*vW i.1 (4-i.1)
   rw[h]
  rw[h1];exact(K _).mpr ⟨_,rfl⟩
 let d:O s ((J s (ev 5->C)) ⧸ ac vI) (ad (zd 2)):=ch _ (D (zd 3) f |>.codRestrict (ad (zd 2)) λz=>(F _).mpr ⟨f z,rfl⟩)
   (λz R=>by rw[aM];exact c2 (j z R))
 have b:c9 d:=λ⟨y,Y⟩=>by obtain⟨u,P⟩:=(F y).mp Y;refine⟨b9 (e ((tZ 4).AH u)),c2 ?_⟩;show zd 3 ((tZ 4).AI (e.symm (e ((tZ 4).AH u))))=y;rw[bg,(tZ 4).i];exact P
 have c:c8 d:=by
  rw[fY];intro q X;obtain⟨z,rfl⟩:=b7 _ q;have v:zd 3 (f z)=0:=o c3 X;obtain⟨k,A⟩:=(K _).mp v;refine(b6 _).mpr ?_;let p:(ev 6->s) × (ev 5->s):=((tZ 5).AH k,e.symm z);refine⟨g.symm (n p.1,e p.2),?_⟩;apply e.symm.injective;dsimp only[vI,ab,bc];rw[bd,bg];show(λi:ev 5=>_)=e.symm z;funext i;have t:(n.symm (n p.1)) ⟨i.1+1,by omega⟩*xb (i.1+1) (4-i.1)=(k ⟨i.1+1,by omega⟩).1:=(by rw[bg];have h:4-i.1=5-(i.1+1):=(by omega);rw[h];exact(k ⟨i.1+1,by omega⟩).2);have x:(n.symm (n p.1)) ⟨i.1,by omega⟩*xb i.1 (5-i.1)=(k ⟨i.1,by omega⟩).1:=(by rw[bg];exact(k ⟨i.1,by omega⟩).2);have B:(e.symm (e p.2)) i=e.symm z i:=(by rw[bg]);dsimp only[LinearMap.prodMap_apply,bc,aV,bb];rw[t,x,B];have M:=o (λu:PB 4=>(u i).1) A;change(k ⟨i.1+1,by omega⟩).1*wp i.1 (4-i.1)+(k ⟨i.1,by omega⟩).1*vW i.1 (4-i.1) =
   e.symm z i*xb i.1 (4-i.1) at M
  rw[M,gh,fd];abel
 exact⟨bj d ⟨c,b⟩⟩
lemma oQ:Nonempty (AM E ((J E (ev 5->C)) ⧸ ac (wP xs vI)) M4):=by
 let B:=oT E 5;let e6:=oT E 6;let f:=ph E (ev 6->C) (ev 5->C);let b3:AK (J E (ev 5->C)) (PE 4):=
  AN (λz t=>
    ⟨B.symm z ⟨t.1.2.1.1,by have:=t.2;omega⟩*xf t.1.2.1.1 t.1.2.2.1,by
      show _*xf _ _=_;rw[fe,oR]⟩) (λa3 a0=>funext λt=>c2 (by
    show B.symm (a3+a0) _*_=B.symm a3 _*_+B.symm a0 _*_;rw[S,dy,ff])) (λc z=>funext λt=>c2 (by
    show B.symm (c•z) _*_=c*_
    rw[eJ,dz,fv,fe]))
 have a1:∀(d:J E ((ev 6->C) × (ev 5->C))) (i:ev 5),B.symm (wP xs vI d) i=((e6.symm (f d).1 ⟨i.1+1,by omega⟩*xf (i.1+1) (4-i.1))*wZ i.1 (4-i.1) +
     (e6.symm (f d).1 ⟨i.1,by omega⟩*xf i.1 (5-i.1))*w9 i.1 (4-i.1) +
     B.symm (f d).2 i*(1-xf i.1 (4-i.1))):=λd i=>by
  induction d using bm with
  | zero=>simp
  | tmul a v=>
   rcases v with ⟨g,F⟩;have f3:∀(c:NN) (x:s) (u:ev c->C) (k:ev c),(oT s c).symm (G C x u) k=u k•x:=λ_ _ _ _=>rfl;have A:∀(c:NN) (x:E) (u:ev c->C) (k:ev c),(oT E c).symm (G C x u) k=u k•x:=λ_ _ _ _=>rfl;have b0:∀(z:J s (ev 5->C)),B.symm (xj xs (ev 5->C) a z) i=a*xs ((oT s 5).symm z i):=λz=>by
    induction z using bm with
    | zero=>simp
    | tmul b u=>change u i•(a*xs b)=a*xs (u i•b);rw[eJ,fx]
    | add _ _ Y R=>rw[S,S,dy,S,dy,S,fg,Y,R]
   rw[rZ,b0];have hB:(oT s 5).symm (vI (G C (1:s) (g,F))) i=(g ⟨i.1+1,by omega⟩•xb (i.1+1) (4-i.1))*wp i.1 (4-i.1) +
      (g ⟨i.1,by omega⟩•xb i.1 (5-i.1))*vW i.1 (4-i.1) +
      F i•(1-xb i.1 (4-i.1)):=by
    dsimp only[vI,ab,bc];rw[bg];change((g ⟨i.1+1,by omega⟩•(1:s))*xb (i.1+1) (4-i.1))*wp i.1 (4-i.1) +
      ((g ⟨i.1,by omega⟩•(1:s))*xb i.1 (5-i.1))*vW i.1 (4-i.1) +
      (F i•(1:s))*(1-xb i.1 (4-i.1))=_
    simp only[fw,fc]
   rw[hB,S,S,eT,eT,eJ,eJ,eJ,eO,eU,qj,qO];have f2:f (G C a (g,F))=(G C a g,G C a F):=rfl;rw[f2,A,A,A];simp only[fg,fx,fw,fe];rfl
  | add _ _ Y R=>simp only[S,c6,c7,dy,ff,Y,R];abel
 have d3:∀z ∈ ac (wP xs vI),ys (b3 z)=0:=by
  rintro _ ⟨d,rfl⟩;refine(b6 _).mpr ?_;let M:PE 5:=λe=>
   if h:e.1.1.1=0 then
    ⟨e6.symm (f d).1 ⟨e.1.2.1.1,by have:=e.2;omega⟩*xf e.1.2.1.1 e.1.2.2.1,by
      show _*xf _ _=_;rw[fe,oR]⟩
   else 0
  refine⟨M,λe hs=>f8 hs,funext λt=>c2 ?_⟩;rcases t with ⟨⟨⟨m,hm⟩,⟨i,hi⟩,⟨j,hj⟩⟩,X⟩;dsimp only at X ⊢;have b1:m=0:=(by omega);subst b1;have K:j=4-i:=(by omega);show((xw 4 M) (xM 0 i j X)).1=B.symm (wP xs vI d) ⟨i,by omega⟩*xf i j;rw[sq,a1 d ⟨i,by omega⟩];have e1:∀i' j' h',(M (xM 0 i' j' h')).1=e6.symm (f d).1 ⟨i',by omega⟩*xf i' j':=λi' j' h'=>by dsimp only[M];rw[f9 (by rw[wr])];simp only[vX,wo]
  have e4:∀i' j' h',(M (xM 1 i' j' h')).1=0:=λi' j' h'=>by dsimp only[M];rw[f8 (by rw[wr];omega)];rfl
  rw[e1,e1];have p:(if h:2<=i/\2<=j then (M (xM (0+1) (i-2) (j-2) (by omega))).1*xa (i-2) (j-2) else 0)=0:=by
   split_ifs
   . rw[e4,fy]
   . rfl
  rw[p,e7,<-K];have P:(1-xf i j)*xf i j=0:=(by rw[gi,fc,oR,e9]);have e3:xf i (5-i)=xf i (j+1):=o (xf i) (by omega);dsimp only
  rw[ff,ff,fe (B.symm (f d).2 ⟨i,by omega⟩),P,
   fz (B.symm (f d).2 ⟨i,by omega⟩),e7,
   fe _ (wZ i j),nJ,fe _ (w9 i j),nN,e3]
 let d2:AK ((J E (ev 5->C)) ⧸ ac (wP xs vI)) M4:=ch _ (D ys b3) (λz hz=>d3 z hz);have d1:c9 d2:=λy=>by
  obtain⟨u,rfl⟩:=b7 _ y;refine⟨b9 (B (λi=>(u (xM 0 i.1 (4-i.1) (by omega))).1)),?_⟩;show ys (b3 (B _))=ys u;congr 1;funext t;apply c2;rcases t with ⟨⟨⟨m,hm⟩,⟨i,hi⟩,⟨j,hj⟩⟩,X⟩;dsimp only at X ⊢;have b1:m=0:=(by omega);subst b1;have K:j=4-i:=(by omega);subst K;change(B.symm (B (λi':ev 5=>(u (xM 0 i'.1 (4-i'.1) (by omega))).1)) ⟨i,by omega⟩)*xf i (4-i) =
   (u (xM 0 i (4-i) X)).1
  rw[bg];have hp:=(u (xM 0 i (4-i) X)).2;simp only[vX,wo] at hp;exact hp
 have e2:c8 d2:=by
  rw[fY];intro q hq;obtain⟨z,rfl⟩:=b7 _ q;obtain⟨M,f0,f4⟩:=(b6 _).mp hq;refine(b6 _).mpr ?_;let p6:ev 6->E:=λi=>(M (xM 0 i.1 (5-i.1) (by omega))).1;let p5:ev 5->E:=B.symm z;refine⟨f.symm (e6 p6,B p5),?_⟩;apply B.symm.injective;funext i;rw[a1,bd,bg,bg];have h1:p6 ⟨i.1+1,by omega⟩*xf (i.1+1) (4-i.1)=(M (xM 0 (i.1+1) (4-i.1) (by omega))).1:=by
   have h5:5-(i.1+1)=4-i.1:=(by omega);have f1:xM (n:=5) 0 (i.1+1) (5-(i.1+1)) (by omega)=xM (n:=5) 0 (i.1+1) (4-i.1) (by omega):=
    jB rfl rfl (by simp[h5])
   dsimp only[p6];rw[f1];have hp:=(M (xM 0 (i.1+1) (4-i.1) (by omega))).2;simp only[vX,wo] at hp;exact hp
  have h2:p6 ⟨i.1,by omega⟩*xf i.1 (5-i.1)=(M (xM 0 i.1 (5-i.1) (by omega))).1:=(by dsimp only[p6];have hp:=(M (xM 0 i.1 (5-i.1) (by omega))).2;simp only[vX,wo] at hp;exact hp);rw[h1,h2];have X:=o (λu:PE 4=>(u (xM 0 i.1 (4-i.1) (by omega))).1) f4;change((xw 4 M) (xM 0 i.1 (4-i.1) (by omega))).1=p5 i*xf i.1 (4-i.1) at X;rw[sq] at X;have p:(if h:2<=i.1/\2<=4-i.1 then (M (xM (0+1) (i.1-2) (4-i.1-2) (by omega))).1*xa (i.1-2) (4-i.1-2) else 0)=0:=by
   split_ifs
   . rw[f0 _ (by rw[wr];omega)];exact fy _
   . rfl
  rw[p,e7] at X;have e0:xM (n:=5) 0 i.1 (5-i.1) (by omega)=xM (n:=5) 0 i.1 (4-i.1+1) (by omega):=
   jB rfl rfl (by simp;omega)
  rw[e0,X,gh,fd];abel
 exact⟨bj d2 ⟨e2,d1⟩⟩
lemma l3:∃(b a:r) (_:L b) (_:I E b) (_:L a) (_:I E a),Nonempty (gT E b)/\Nonempty (gT E a)/\Nonempty (AM E (um (gK xu) × b) (M4 × a)):=by
 obtain⟨x,v,u⟩:=oM gB;obtain⟨z,F,A,B,_,_⟩:=va;have c:∀n:NN,cK C (J gB (yn n)):=λn=>
  letI:cK C (yn n):=instFinPowB n
  cK.of_basis ((cO C gB).tensorProduct (cO C (yn n)))
 have p:gT s (J s (J gB (yn 0))):=@qM s _ _ _ _ _ (c 0);have i:gT s (J s (J gB (yn 1))):=@qM s _ _ _ _ _ (c 1);have k:gT s (J s (J gB (yn 2))):=@qM s _ _ _ _ _ (c 2);have j:gT s (J s (J gB (yn 3))):=@qM s _ _ _ _ _ (c 3);obtain⟨h⟩:=pU p i k j (tZ 0) (tZ 1) (tZ 2) (tZ 3)
  (rd gB) (xZ gB 0) (xZ gB 1) (xZ gB 2) x v (u 0) (u 1)
  xF (zd 0) (zd 1) (zd 2) z F A B
 obtain⟨e⟩:=o2;let K:=mf gB;have m:gT s (PB 3 × ((J s (J gB (yn 2))) × (PB 1 × (J s (J gB (yn 0)))))):=(tZ 3).prod (k.prod ((tZ 1).prod p));have q:gT s ((J s (J gB (yn 3))) × (PB 2 × ((J s (J gB (yn 1))) × PB 0))):=j.prod ((tZ 2).prod (i.prod (tZ 0)));have y:(((J s (J gB (yn 4))) ⧸ ac (xZ gB 4)) × _)≃ₗ[s]
   (((J s (ev 5->C)) ⧸ ac vI) × _):=
  (K.prodCongr (bi s _)).trans (h.trans (e.symm.prodCongr (bi s _)))
 have:cK C (J gB (yn 5)):=c 5;have:cK C (J gB (yn 4)):=c 4;obtain⟨b,a,_,_,_,_,⟨g⟩,⟨d⟩,⟨t⟩⟩:=nk xs m q (xZ gB 4) vI y;obtain⟨f⟩:=oQ;exact⟨b,a,_,_,_,_,⟨g⟩,⟨d⟩,⟨(m7.prodCongr (bi E b)).trans (t.trans (f.prodCongr (bi E a)))⟩⟩
section
variable {A B Q₁ Q₂:r}[L A][I E A][L B][I E B][L Q₁][I E Q₁][L Q₂][I E Q₂]
lemma my(d:gT E Q₂)(e:AM E (A × Q₁) (B × Q₂))(k:T)(c:AK (N.Q k) A)(j:tG A k c) :
  let f:AK A B:=D (aG E B Q₂) (D e.1 (aD E A Q₁))
  let g:AK B A:=D (aG E A Q₁) (D e.symm.1 (aD E B Q₂))
  qH A k (D g (D f c)-c):=by
 intro f g
 let b:AK (N.Q k) Q₂:=D (aH E B Q₂) (D e.1 (D (aD E A Q₁) c))
 have i:qH Q₂ k b:=mc d k b
  (by rw[tG,ao,ao,ao,j,aq,aq,aq])
 let h:=D (aG E A Q₁) (D e.symm.1 (aE E B Q₂))
 have m:D g (D f c)-c=-(D h b):=U λx=>by have p:e.symm (f (c x),0)+e.symm (0,b x)=(c x,0):=(by rw[<-S,show(f (c x),(0:Q₂))+((0:B),b x)=e (c x,0) from c5 (e7 _) (e8 _),bg]);have q:g (f (c x))+h (b x)=c x:=o Prod.fst p;show g (f (c x))-c x=-(h (b x));rw[sub_eq_iff_eq_add,neg_add_eq_sub,eq_sub_iff_add_eq];exact q
 rw[m];obtain⟨a,n⟩:=nH h i;exact⟨-a,by rw[aW,n]⟩
lemma nx(b:gT E Q₁)(a:gT E Q₂)(e:AM E (A × Q₁) (B × Q₂))(k:T) :
  let f:AK A B:=D (aG E B Q₂) (D e.1 (aD E A Q₁))
  let g:AK B A:=D (aG E A Q₁) (D e.symm.1 (aD E B Q₂))
  (∀c:AK (N.Q k) A,tG A k c->qH A k (D g (D f c)-c)) /\
  (∀d:AK (N.Q k) B,tG B k d->qH B k (D f (D g d)-d)):=
 ⟨my a e k,my b e.symm k⟩
end
lemma o8(k:T)(q:k≠0)(p:k≠3)(a:AK (N.Q k) (um (gK xu)))(m:tG _ k a):qH _ k a:=by
 obtain⟨c,b,_,_,_,_,⟨h⟩,⟨d⟩,⟨e⟩⟩:=l3;obtain⟨t,_⟩:=nx h d e k;let f:=D (aG E M4 b) (D e.1 (aD E _ c));let g:=D (aG E _ c) (D e.symm.1 (aD E M4 b));have n:qH M4 k (D f a):=pa k q p (D f a)
  (by rw[tG,ao,m,aq])
 have j:qH _ k (D g (D f a)):=nH g n;have i:=t a m;have u:a=D g (D f a)-(D g (D f a)-a):=by abel
 rw[u];exact np j i
structure gP where
 a:C
 b:C
lemma lg{x y:gP}(d:x.a=y.a)(c:x.b=y.b):x=y:=by cases x;cases y;congr
instance:Zero gP:=⟨⟨0,0⟩⟩
instance:One gP:=⟨⟨1,0⟩⟩
instance:Add gP:=⟨λx y=>⟨x.a+y.a,x.b+y.b⟩⟩
instance:Neg gP:=⟨λx=>⟨-x.a,-x.b⟩⟩
instance:Sub gP:=⟨λx y=>⟨x.a-y.a,x.b-y.b⟩⟩
instance:Mul gP:=⟨λx y=>⟨x.a*y.a,x.a*y.b+x.b*y.a⟩⟩
instance:SMul C gP:=⟨λq x=>⟨q*x.a,q*x.b⟩⟩
@[simp] lemma gP.add_a(x y:gP):(x+y).a=x.a+y.a:=rfl
@[simp] lemma gP.add_b(x y:gP):(x+y).b=x.b+y.b:=rfl
@[simp] lemma j8(q:C)(x:gP):(q•x).a=q*x.a:=rfl
@[simp] lemma gP.smul_b(q:C)(x:gP):(q•x).b=q*x.b:=rfl
structure gF where
 K:C
 p:C
 q:C
 AF:C
lemma lu{x y:gF}(a:x.K=y.K)(b:x.p=y.p)(d:x.q=y.q)(c:x.AF=y.AF):x=y:=by cases x;cases y;congr
instance:Zero gF:=⟨⟨0,0,0,0⟩⟩
instance:One gF:=⟨⟨1,0,0,0⟩⟩
instance:Add gF:=⟨λx y=>⟨x.K+y.K,x.p+y.p,x.q+y.q,x.AF+y.AF⟩⟩
instance:Neg gF:=⟨λx=>⟨-x.K,-x.p,-x.q,-x.AF⟩⟩
instance:Sub gF:=⟨λx y=>⟨x.K-y.K,x.p-y.p,x.q-y.q,x.AF-y.AF⟩⟩
instance:Mul gF:=⟨λx y=>⟨x.K*y.K,x.K*y.p+x.p*y.K,x.K*y.q+x.q*y.K,x.K*y.AF+x.p*y.q+x.q*y.p+x.AF*y.K⟩⟩
instance:SMul C gF:=⟨λq x=>⟨q*x.K,q*x.p,q*x.q,q*x.AF⟩⟩
@[simp] lemma jt:(0:gF).K=0:=rfl
@[simp] lemma je:(0:gF).p=0:=rfl
@[simp] lemma ji:(0:gF).q=0:=rfl
@[simp] lemma jr:(0:gF).AF=0:=rfl
@[simp] lemma jE:(1:gF).K=1:=rfl
@[simp] lemma jz:(1:gF).p=0:=rfl
@[simp] lemma jx:(1:gF).q=0:=rfl
@[simp] lemma jO:(1:gF).AF=0:=rfl
@[simp] lemma jF(x y:gF):(x+y).K=x.K+y.K:=rfl
@[simp] lemma jG(x y:gF):(x+y).p=x.p+y.p:=rfl
@[simp] lemma jS(x y:gF):(x+y).q=x.q+y.q:=rfl
@[simp] lemma jL(x y:gF):(x+y).AF=x.AF+y.AF:=rfl
@[simp] lemma jH(x:gF):(-x).K=-x.K:=rfl
@[simp] lemma jA(x:gF):(-x).p=-x.p:=rfl
@[simp] lemma jJ(x:gF):(-x).q=-x.q:=rfl
@[simp] lemma jD(x:gF):(-x).AF=-x.AF:=rfl
@[simp] lemma jU(x y:gF):(x-y).K=x.K-y.K:=rfl
@[simp] lemma jN(x y:gF):(x-y).p=x.p-y.p:=rfl
@[simp] lemma jK(x y:gF):(x-y).q=x.q-y.q:=rfl
@[simp] lemma jT(x y:gF):(x-y).AF=x.AF-y.AF:=rfl
@[simp] lemma jM(x y:gF):(x*y).K=x.K*y.K:=rfl
@[simp] lemma jQ(x y:gF):(x*y).p=x.K*y.p+x.p*y.K:=rfl
@[simp] lemma jy(x y:gF):(x*y).q=x.K*y.q+x.q*y.K:=rfl
@[simp] lemma jP(x y:gF):(x*y).AF=x.K*y.AF+x.p*y.q+x.q*y.p+x.AF*y.K:=rfl
@[simp] lemma jd(q:C)(x:gF):(q•x).K=q*x.K:=rfl
@[simp] lemma jk(q:C)(x:gF):(q•x).p=q*x.p:=rfl
@[simp] lemma jh(q:C)(x:gF):(q•x).q=q*x.q:=rfl
@[simp] lemma jl(q:C)(x:gF):(q•x).AF=q*x.AF:=rfl
instance:CommRing gF where
 add_assoc _ _ _:=by apply lu <;> simp <;> ring
 zero_add _:=by apply lu <;> simp
 add_zero _:=by apply lu <;> simp
 nsmul:=fV
 zsmul:=fW
 neg_add_cancel _:=by apply lu <;> simp
 add_comm _ _:=by apply lu <;> simp <;> ring
 mul_assoc _ _ _:=by apply lu <;> simp <;> ring
 one_mul _:=by apply lu <;> simp
 mul_one _:=by apply lu <;> simp
 left_distrib _ _ _:=by apply lu <;> simp <;> ring
 right_distrib _ _ _:=by apply lu <;> simp <;> ring
 zero_mul _:=by apply lu <;> simp
 mul_zero _:=by apply lu <;> simp
 mul_comm _ _:=by apply lu <;> simp <;> ring
 sub_eq_add_neg _ _:=by apply lu <;> simp <;> ring
instance:er C gF where
 algebraMap:=
  {
   toFun:=λq=>⟨q,0,0,0⟩
   map_one':=rfl
   map_mul':=λ_ _=>by apply lu <;> simp
   map_zero':=rfl
   map_add':=λ_ _=>by apply lu <;> simp}
 commutes' _ _:=fE _ _
 smul_def' _ _:=by apply lu <;> simp
def uD:gF:=⟨0,1,-1,0⟩
def vD:gF:=⟨0,1,1,0⟩
lemma uk:uD*vD=0:=by apply lu <;> simp[uD,vD]
lemma t3:vD*uD=0:=by apply lu <;> simp[uD,vD]
lemma m9(x:gF):x*uD=0↔∃y:gF,y*vD=x:=by
 constructor
 . intro h;have a:=o gF.p h;have b:=o gF.AF h;simp[uD] at a b;refine⟨⟨x.p,x.AF,0,0⟩,?_⟩;apply lu <;> simp[vD] <;> linarith
 . rintro⟨y,rfl⟩;rw[fe,t3,fz]
lemma m3(x:gF):x*vD=0↔∃y:gF,y*uD=x:=by
 constructor
 . intro h;have a:=o gF.p h;have b:=o gF.AF h;simp[vD] at a b;refine⟨⟨x.p,-x.AF,0,0⟩,?_⟩;apply lu <;> simp[uD] <;> linarith
 . rintro⟨y,rfl⟩;rw[fe,uk,fz]
def fX:E:=xf 0 0
def zx:s:=l fC nC
def zz:E:=xs zx
def eX:W:=G C fX (w fX)
lemma ud:fX*fX=fX:=oR 0 0
lemma uN:fX*zz=zz:=by
 apply lC
 . show l fC fC*l fC nC=l fC nC;rw[tW,p4,show fC*nC=nC by apply lk <;> simp[fC,nC,j2,v4]]
 . simp[fX,zz,xs,Z.k,Z.z4]
lemma uu:zz*fX=zz:=by
 apply lC
 . show l fC nC*l fC fC=l fC nC;rw[tW,p4,show nC*fC=nC by apply lk <;> simp[fC,nC,j2,v4]]
 . simp[fX,zz,xs,Z.k,Z.z4]
lemma uh:zx*zx=0:=by show l fC nC*l fC nC=0;rw[tW,show nC*nC=0 by apply lk <;> simp[nC,j2,v4]];apply lk <;> simp[l]
lemma uB:zz*zz=0:=by show xs zx*xs zx=0;rw[<-eT,uh,eL]
lemma tO:xd fX=fX:=qa 0 0
lemma ue:xd zz=zz:=by rw[show zz=xs zx from rfl,q6];congr 1;show xo (l fC nC)=l fC nC;rw[qZ];congr 1 <;> apply lk <;> simp[wF,fC,nC]
def yV:AL gF W:=AN (λx=>G C (x.K•fX+x.p•zz) (w fX)+G C (x.q•fX+x.AF•zz) (w zz)) (λx y=>by show((x.K+y.K)•fX+(x.p+y.p)•zz)⊗ₜ[C]w fX+G C ((x.q+y.q)•fX+(x.AF+y.AF)•zz) (w zz)=_;simp only[fh,bp];abel) (λq x=>by rw[dI];show((q*x.K)•fX+(q*x.p)•zz)⊗ₜ[C]w fX+G C ((q*x.q)•fX+(q*x.AF)•zz) (w zz)=q•(G C (x.K•fX+x.p•zz) (w fX)+G C (x.q•fX+x.AF•zz) (w zz));simp only[fp,<-fj,<-bt])
lemma vR:yV 1=eX:=by show((1:C)•fX+(0:C)•zz)⊗ₜ[C]w fX+G C ((0:C)•fX+(0:C)•zz) (w zz)=G C fX (w fX);simp[br]
lemma v5(x y:gF):yV (x*y)=yV x*yV y:=by show((x.K*y.K)•fX+(x.K*y.p+x.p*y.K)•zz)⊗ₜ[C]w fX+G C ((x.K*y.q+x.q*y.K)•fX+(x.K*y.AF+x.p*y.q+x.q*y.p+x.AF*y.K)•zz) (w zz)=(G C (x.K•fX+x.p•zz) (w fX)+G C (x.q•fX+x.AF•zz) (w zz))*(G C (y.K•fX+y.p•zz) (w fX)+G C (y.q•fX+y.AF•zz) (w zz));simp only[ff,fg,bL,<-bR,fw,fx,ud,uN,uu,uB,fk,e7,bT,br,bq,fh,bp,<-bt];module
lemma sU(x:gF):eX*yV x=yV x:=by rw[<-vR,<-v5,fc]
lemma ts(x:gF):yV x*eX=yV x:=by rw[<-vR,<-v5,fd]
def uO(M:r)[L M][I W M]:AddSubgroup M where
 carrier:={m:M | eX•m=m}
 add_mem' a b:=by show eX•(_+_)=_;rw[fj,a,b]
 zero_mem':=fk eX
 neg_mem' a:=by show eX•(-_)=-_;rw[gm,a]
abbrev wv(M:r)[L M][I W M]:r:=uO M
instance{M:r}[L M][I W M]:I gF (wv M) where
 smul x m:=⟨yV x•m.1,by show eX•(yV x•m.1)=_;rw[<-fp,sU]⟩
 one_smul m:=c2 (by show yV 1•m.1=m.1;rw[vR,m.2])
 mul_smul x y m:=c2 (by show yV (x*y)•m.1=yV x•(yV y•m.1);rw[v5,fp])
 smul_zero x:=c2 (fk _)
 smul_add x a b:=c2 (fj _ _ _)
 add_smul x y m:=c2 (by show yV (x+y)•m.1=yV x•m.1+yV y•m.1;rw[S,fh])
 zero_smul m:=c2 (by show yV 0•m.1=(0:M);rw[eL];exact fl W m.1)
def wv.map{M a:r}[L M][I W M][L a][I W a](f:O W M a):wv M→ₗ[gF]wv a:=AN (λm=>⟨f m.1,by show eX•f m.1=f m.1;rw[<-f.map_smul,m.2]⟩) (λ_ _=>c2 (S f _ _)) (λx m=>c2 (f.map_smul (yV x) m.1))
def tU(a:xt):gP × gP:=(⟨a.f,a.n⟩,⟨a.t,a.j⟩)
def tV(a:xt):gP × gP:=(⟨a.n,a.f⟩,⟨a.v,(-2:C)*a.u⟩)
def tN(x:E)(i:ev 16):gP:=match i.1 with
 | 0=>(tU x.b.f).1 | 1=>(tU x.b.f).2
 | 2=>(tU x.b.t).1 | 3=>(tU x.b.t).2
 | 4=>(tU x.b.j).1 | 5=>(tU x.b.j).2
 | 6=>(tU x.b.n).1 | 7=>(tU x.b.n).2
 | 8=>(tV x.φ.f).1 | 9=>(tV x.φ.f).2
 | 10=>(tV x.φ.u).1 | 11=>(tV x.φ.u).2
 | 12=>(tV x.φ.v).1 | 13=>(tV x.φ.v).2
 | 14=>(tV x.φ.n).1 | _=>(tV x.φ.n).2
def uv(i:ev 16):E:=match i.1 with
 | 0=>⟨⟨0,fC,0,0,0,0,0,0,0,0⟩,0⟩ | 1=>⟨⟨0,tC,0,0,0,0,0,0,0,0⟩,0⟩
 | 2=>⟨⟨0,0,0,0,0,0,0,fC,0,0⟩,0⟩ | 3=>⟨⟨0,0,0,0,0,0,0,tC,0,0⟩,0⟩
 | 4=>⟨⟨0,0,0,0,0,0,0,0,fC,0⟩,0⟩ | 5=>⟨⟨0,0,0,0,0,0,0,0,tC,0⟩,0⟩
 | 6=>⟨⟨0,0,0,0,0,0,0,0,0,fC⟩,0⟩ | 7=>⟨⟨0,0,0,0,0,0,0,0,0,tC⟩,0⟩
 | 8=>⟨0,⟨0,nC,0,0,0,0,0,0,0,0⟩⟩ | 9=>⟨0,⟨0,vC,0,0,0,0,0,0,0,0⟩⟩
 | 10=>⟨0,⟨0,0,0,0,0,nC,0,0,0,0⟩⟩ | 11=>⟨0,⟨0,0,0,0,0,vC,0,0,0,0⟩⟩
 | 12=>⟨0,⟨0,0,0,0,0,0,nC,0,0,0⟩⟩ | 13=>⟨0,⟨0,0,0,0,0,0,vC,0,0,0⟩⟩
 | 14=>⟨0,⟨0,0,0,0,0,0,0,0,0,nC⟩⟩ | _=>⟨0,⟨0,0,0,0,0,0,0,0,0,vC⟩⟩
lemma qh(x y:E)(i:ev 16):tN (x+y) i=tN x i+tN y i:=by fin_cases i <;> (apply lg <;> simp[tN,tU,tV] <;> ring)
lemma m6(q:C)(x:E)(i:ev 16):tN (q•x) i=q•tN x i:=by fin_cases i <;> (apply lg <;> simp[tN,tU,tV] <;> ring)
lemma rx(a:xt):fC*a=⟨0,a.f,0,0,0,0,0,a.t,a.j,a.n⟩:=by apply lk <;> simp[fC,j2,v4]
lemma rz(a:xt):nC*a=⟨0,0,0,0,0,0,0,0,a.t,a.f⟩:=by apply lk <;> simp[nC,j2,v4]
lemma qe(a:xt):xW.H fC a=⟨0,a.f,0,0,0,a.u,a.v,0,0,a.n⟩:=by apply lk <;> simp[fC,xW,q5,sy,wd]
lemma p8(a:xt):xW.H nC a=⟨0,a.n,0,0,0,-(1 / 2:C)*a.v,0,0,0,0⟩:=by apply lk <;> simp[nC,xW,q5,sy,wd]
lemma uX(x:E):(fX*x).b=⟨0,fC*x.b.f,0,0,0,0,0,fC*x.b.t,fC*x.b.j,fC*x.b.n⟩:=by show l fC fC*x.b=_;apply lk <;> simp[l,fC,j2,v4]
lemma vv(x:E):(fX*x).φ=⟨0,xW.H fC x.φ.f,0,0,0,xW.H fC x.φ.u,xW.H fC x.φ.v,0,0,xW.H fC x.φ.n⟩:=by show Z.H (l fC fC) x.φ+Z.B 0 x.b=_;rw[Z.z4,e7];apply lk <;> simp[l,fC,Z,q5,wd,xW.z5]
lemma vr(x:E):(zz*x).b=⟨0,nC*x.b.f,0,0,0,0,0,nC*x.b.t,nC*x.b.j,nC*x.b.n⟩:=by show l fC nC*x.b=_;apply lk <;> simp[l,fC,j2,v4]
lemma vu(x:E):(zz*x).φ=⟨0,xW.H nC x.φ.f,0,0,0,xW.H nC x.φ.u,xW.H nC x.φ.v,0,0,xW.H nC x.φ.n⟩:=by show Z.H (l fC nC) x.φ+Z.B 0 x.b=_;rw[Z.z4,e7];apply lk <;> simp[l,fC,Z,q5,wd,xW.z5]
lemma ub(x:E):fX*x=⟨⟨0,⟨0,x.b.f.f,0,0,0,0,0,x.b.f.t,x.b.f.j,x.b.f.n⟩,0,0,0,0,0,⟨0,x.b.t.f,0,0,0,0,0,x.b.t.t,x.b.t.j,x.b.t.n⟩,⟨0,x.b.j.f,0,0,0,0,0,x.b.j.t,x.b.j.j,x.b.j.n⟩,⟨0,x.b.n.f,0,0,0,0,0,x.b.n.t,x.b.n.j,x.b.n.n⟩⟩,⟨0,⟨0,x.φ.f.f,0,0,0,x.φ.f.u,x.φ.f.v,0,0,x.φ.f.n⟩,0,0,0,⟨0,x.φ.u.f,0,0,0,x.φ.u.u,x.φ.u.v,0,0,x.φ.u.n⟩,⟨0,x.φ.v.f,0,0,0,x.φ.v.u,x.φ.v.v,0,0,x.φ.v.n⟩,0,0,⟨0,x.φ.n.f,0,0,0,x.φ.n.u,x.φ.n.v,0,0,x.φ.n.n⟩⟩⟩:=by
 apply lC
 . rw[uX,rx,rx,rx,rx]
 . rw[vv,qe,qe,qe,qe]
lemma uI(x:E):zz*x=⟨⟨0,⟨0,0,0,0,0,0,0,0,x.b.f.t,x.b.f.f⟩,0,0,0,0,0,⟨0,0,0,0,0,0,0,0,x.b.t.t,x.b.t.f⟩,⟨0,0,0,0,0,0,0,0,x.b.j.t,x.b.j.f⟩,⟨0,0,0,0,0,0,0,0,x.b.n.t,x.b.n.f⟩⟩,⟨0,⟨0,x.φ.f.n,0,0,0,-(1 / 2:C)*x.φ.f.v,0,0,0,0⟩,0,0,0,⟨0,x.φ.u.n,0,0,0,-(1 / 2:C)*x.φ.u.v,0,0,0,0⟩,⟨0,x.φ.v.n,0,0,0,-(1 / 2:C)*x.φ.v.v,0,0,0,0⟩,0,0,⟨0,x.φ.n.n,0,0,0,-(1 / 2:C)*x.φ.n.v,0,0,0,0⟩⟩⟩:=by
 apply lC
 . rw[vr,rz,rz,rz,rz]
 . rw[vu,p8,p8,p8,p8]
lemma n8(x:E)(i:ev 16):tN (fX*x) i=tN x i:=by rw[ub];rcases i with ⟨i,hi⟩;interval_cases i <;> rfl
lemma oc(x:E)(i:ev 16):tN (zz*x) i=⟨0,(tN x i).a⟩:=by rw[uI];rcases i with ⟨i,hi⟩;interval_cases i <;> (apply lg <;> simp[tN,tU,tV])
lemma oi(i:ev 16):fX*uv i=uv i:=by rw[ub];rcases i with ⟨i,hi⟩;interval_cases i <;> (apply lC <;> apply lk <;> rfl)
def y2:xt:=⟨0,0,0,0,0,-(1 / 2:C),0,0,0,0⟩
def sQ(i:ev 16):E:=match i.1 with
 | 0=>⟨⟨0,nC,0,0,0,0,0,0,0,0⟩,0⟩ | 1=>⟨⟨0,jC,0,0,0,0,0,0,0,0⟩,0⟩
 | 2=>⟨⟨0,0,0,0,0,0,0,nC,0,0⟩,0⟩ | 3=>⟨⟨0,0,0,0,0,0,0,jC,0,0⟩,0⟩
 | 4=>⟨⟨0,0,0,0,0,0,0,0,nC,0⟩,0⟩ | 5=>⟨⟨0,0,0,0,0,0,0,0,jC,0⟩,0⟩
 | 6=>⟨⟨0,0,0,0,0,0,0,0,0,nC⟩,0⟩ | 7=>⟨⟨0,0,0,0,0,0,0,0,0,jC⟩,0⟩
 | 8=>⟨0,⟨0,fC,0,0,0,0,0,0,0,0⟩⟩ | 9=>⟨0,⟨0,y2,0,0,0,0,0,0,0,0⟩⟩
 | 10=>⟨0,⟨0,0,0,0,0,fC,0,0,0,0⟩⟩ | 11=>⟨0,⟨0,0,0,0,0,y2,0,0,0,0⟩⟩
 | 12=>⟨0,⟨0,0,0,0,0,0,fC,0,0,0⟩⟩ | 13=>⟨0,⟨0,0,0,0,0,0,y2,0,0,0⟩⟩
 | 14=>⟨0,⟨0,0,0,0,0,0,0,0,0,fC⟩⟩ | _=>⟨0,⟨0,0,0,0,0,0,0,0,0,y2⟩⟩
lemma ox(i:ev 16):zz*uv i=sQ i:=by
 rw[uI];rcases i with ⟨i,hi⟩;interval_cases i <;>
  (simp only[uv,sQ];apply lC <;> apply lk <;> first | rfl | (apply lk <;> simp[y2,vC,fC,nC,j6,kf,j9,kn]))
lemma t6{M:r}[L M](f:ev 16->M):∑i:ev 16,f i=(f 0+f 1)+(f 2+f 3)+(f 4+f 5)+(f 6+f 7)+(f 8+f 9)+(f 10+f 11)+(f 12+f 13)+(f 14+f 15):=by simp[Fin.sum_univ_succ];abel
lemma qr(x:E)(p:E->xt)(c:∀a b,p (a+b)=p a+p b)(d:∀(q:C) a,p (q•a)=q•p a):p (∑i:ev 16,((tN x i).a•uv i+(tN x i).b•sQ i))=∑i:ev 16,((tN x i).a•p (uv i)+(tN x i).b•p (sQ i)):=by let F:AL E xt:=AN p c d;show F _=_;rw[eV];exact dd rfl λi _=>by rw[S,eJ,eJ];rfl
lemma nY(x:E):(fX*x).b=(∑i:ev 16,((tN x i).a•uv i+(tN x i).b•sQ i)).b:=by
 have d:∀c:xt,(⟨0,c.f,0,0,0,0,0,c.t,c.j,c.n⟩:xt)=(c.f•fC+c.n•nC)+(c.t•tC+c.j•jC):=λc=>by apply lk <;> simp[fC,tC,jC,nC]
 rw[ub];apply lk
 . rw[qr x (λa=>a.b.e) (λ_ _=>kV _ _) (λ_ _=>jZ _ _),t6];simp[uv,sQ,kh]
 . rw[qr x (λa=>a.b.f) (λ_ _=>kt _ _) (λ_ _=>kl _ _),t6];simp[uv,sQ,tN,tU,j6];exact d x.b.f
 . rw[qr x (λa=>a.b.x) (λ_ _=>k7 _ _) (λ_ _=>kb _ _),t6];simp[uv,sQ,ka]
 . rw[qr x (λa=>a.b.y) (λ_ _=>k4 _ _) (λ_ _=>j7 _ _),t6];simp[uv,sQ,ki]
 . rw[qr x (λa=>a.b.z) (λ_ _=>kF _ _) (λ_ _=>km _ _),t6];simp[uv,sQ,ks]
 . rw[qr x (λa=>a.b.u) (λ_ _=>ku _ _) (λ_ _=>kd _ _),t6];simp[uv,sQ,kf]
 . rw[qr x (λa=>a.b.v) (λ_ _=>kM _ _) (λ_ _=>kr _ _),t6];simp[uv,sQ,j9]
 . rw[qr x (λa=>a.b.t) (λ_ _=>k3 _ _) (λ_ _=>ko _ _),t6];simp[uv,sQ,tN,tU,kq];exact d x.b.t
 . rw[qr x (λa=>a.b.j) (λ_ _=>kG _ _) (λ_ _=>j3 _ _),t6];simp[uv,sQ,tN,tU,kp];exact d x.b.j
 . rw[qr x (λa=>a.b.n) (λ_ _=>kS _ _) (λ_ _=>j4 _ _),t6];simp[uv,sQ,tN,tU,kn];exact d x.b.n
lemma oG(x:E):(fX*x).φ=(∑i:ev 16,((tN x i).a•uv i+(tN x i).b•sQ i)).φ:=by
 have d:∀c:xt,(⟨0,c.f,0,0,0,c.u,c.v,0,0,c.n⟩:xt)=(c.n•nC+c.f•fC)+(c.v•vC+-((2*c.u)•y2)):=λc=>by apply lk <;> simp[fC,vC,nC,y2];ring
 rw[ub];apply lk
 . rw[qr x (λa=>a.φ.e) (λ_ _=>kV _ _) (λ_ _=>jZ _ _),t6];simp[uv,sQ,kh]
 . rw[qr x (λa=>a.φ.f) (λ_ _=>kt _ _) (λ_ _=>kl _ _),t6];simp[uv,sQ,tN,tV,j6];exact d x.φ.f
 . rw[qr x (λa=>a.φ.x) (λ_ _=>k7 _ _) (λ_ _=>kb _ _),t6];simp[uv,sQ,ka]
 . rw[qr x (λa=>a.φ.y) (λ_ _=>k4 _ _) (λ_ _=>j7 _ _),t6];simp[uv,sQ,ki]
 . rw[qr x (λa=>a.φ.z) (λ_ _=>kF _ _) (λ_ _=>km _ _),t6];simp[uv,sQ,ks]
 . rw[qr x (λa=>a.φ.u) (λ_ _=>ku _ _) (λ_ _=>kd _ _),t6];simp[uv,sQ,tN,tV,kf];exact d x.φ.u
 . rw[qr x (λa=>a.φ.v) (λ_ _=>kM _ _) (λ_ _=>kr _ _),t6];simp[uv,sQ,tN,tV,j9];exact d x.φ.v
 . rw[qr x (λa=>a.φ.t) (λ_ _=>k3 _ _) (λ_ _=>ko _ _),t6];simp[uv,sQ,kq]
 . rw[qr x (λa=>a.φ.j) (λ_ _=>kG _ _) (λ_ _=>j3 _ _),t6];simp[uv,sQ,kp]
 . rw[qr x (λa=>a.φ.n) (λ_ _=>kS _ _) (λ_ _=>j4 _ _),t6];simp[uv,sQ,tN,tV,kn];exact d x.φ.n
lemma pv(x:E):fX*x=∑i:ev 16,((tN x i).a•uv i+(tN x i).b•(zz*uv i)):=by simp_rw[ox];exact lC (nY x) (oG x)
def vp(c d:gP):gF:=⟨c.a*d.a,c.b*d.a,c.a*d.b,c.b*d.b⟩
lemma l1:Nonempty (gT gF (wv W)):=by
 let e:AL W (ev (16*16)->gF):=bx
   (AN (λx=>
     AN (λy k=>
       let p:=fU.symm k
       vp (tN x p.1) (tN (xd (bO y)) p.2)) (λK F=>funext λk=>by apply lu <;> simp[vp,bU,S,qh] <;> ring) (λq y=>funext λk=>by apply lu <;> simp[vp,bW,eJ,m6] <;> ring)) (λP M=>U λy=>funext λk=>by apply lu <;> simp[vp,qh] <;> ring) (λq x=>U λy=>funext λk=>by apply lu <;> simp[vp,m6] <;> ring))
 have f:∀(d:gF) (z:W),e (yV d*z)=d•e z:=λd z=>by
  induction z using bm with
  | zero=>simp[e]
  | tmul x y=>obtain⟨y,rfl⟩:=bP y;funext k;let p:=fU.symm k;have A:∀a b:E,e (G C a (w b)) k=vp (tN a p.1) (tN (xd b) p.2):=λ_ _=>rfl;show e (yV d*(G C x (w y))) k=d*_;simp only[yV,aV,bb,ff,bL,<-bR,bp,S,dy,fw,A,tq,tO,ue,m6,n8,oc];apply lu <;> simp[vp] <;> ring
  | add _ _ m g=>rw[fg,S,S,fj,m,g]
 let h (k:ev (16*16)):wv W:=
  let p:=fU.symm k
  ⟨uv p.1⊗ₜ[C]w (xd (uv p.2)),by
   show(G C fX (w fX))*_=_;rw[bL,<-bR,oi,<-tO,<-tq,oi]⟩
 refine⟨ {
   F:=16*16
   AH:=AN (λz=>e z.1) (λ_ _=>S e _ _) (λd z=>f d z.1)
   AI:=AN (λc=>∑k,c k•h k) (λ_ _=>by simp only[dy,fh,dg]) (λ_ _=>by simp only[dI,dz,fv,fp,dk])
   i:=λ⟨z,R⟩=>c2 ?_}⟩
 have v:∀u:W,(∑k:ev (16*16),e u k•h k).1=eX*u:=λu=>by
  induction u using bm with
  | zero=>simp
  | tmul x y=>
   obtain⟨y,rfl⟩:=bP y;have X:y*fX=∑j:ev 16,((tN (xd y) j).a•xd (uv j)+(tN (xd y) j).b•(xd (uv j)*zz)):=(by have A:=o xd (pv (xd y));rw[tq,rn,tO,eV] at A;rw[A];exact dd rfl λj _=>by rw[S,eJ,eJ,tq,ue]);have t:∀(i j:ev 16),(e (G C x (w y)) (fU (i,j))•h (fU (i,j))).1=((tN x i).a•uv i+(tN x i).b•(zz*uv i))⊗ₜ[C]
      w ((tN (xd y) j).a•xd (uv j)+(tN (xd y) j).b•(xd (uv j)*zz)):=λi j=>by
    have B:xd (uv j)*fX=xd (uv j):=(by rw[<-tO,<-tq,oi]);show yV (vp (tN x (fU.symm (fU (i,j))).1) (tN (xd y) (fU.symm (fU (i,j))).2))*(uv (fU.symm (fU (i,j))).1⊗ₜ[C]w (xd (uv (fU.symm (fU (i,j))).2)))=_;simp only[dY,yV,vp,aV,bb,ff,bL,<-bR,fw,oi,B,bQ,bS,bp,bo,<-bt,bw,fj,fq];simp only[fE]
   rw[show(∑k,e (G C x (w y)) k•h k).1=(uO W).subtype (∑k,e (G C x (w y)) k•h k) from rfl,eV,show eX*(G C x (w y))=(fX*x)⊗ₜ[C]w (y*fX) from by
    show(G C fX (w fX))*_=_;rw[bL,<-bR],
    pv x,X,bA,<-Equiv.sum_comp fU,Fintype.sum_prod_type]
   refine dd rfl λi _=>?_;let n:E →+ Eo:={toFun:=w,map_zero':=bT,map_add':=bQ};show _=G C _ (n (∑j:ev 16,_));rw[eV,bB];exact dd rfl λj _=>t i j
  | add _ _ m g=>simp only[S,dy,fh,dg,AddSubgroup.coe_add,fg];exact eE (·+·) m g
 exact(v z).trans R
def oN:gT gF (wv W):=cI l1
def g8{P:r}[L P][I W P](b:gT gF (wv W))(g:gT W P):gT gF (wv P):=
 let f:gT gF (wv (ev g.F->W)):=
  {
   F:=g.F*b.F
   AH:=
    AN (λv k=>b.AH ⟨v.1 (fU.symm k).1,ez v.2 _⟩ (fU.symm k).2) (λe c=>funext λk=>
      ez (S b.AH ⟨e.1 (fU.symm k).1,ez e.2 _⟩ ⟨c.1 _,ez c.2 _⟩) _) (λd v=>funext λk=>
      ez (eJ b.AH d ⟨v.1 (fU.symm k).1,ez v.2 _⟩) _)
   AI:=AN (λa=>⟨λi=>(b.AI λj=>a (fU (i,j))).1,funext λi=>(b.AI λj=>a (fU (i,j))).2⟩) (λh m=>c2 (funext λi=>o c3 (S b.AI _ _))) (λd a=>c2 (funext λi=>o c3 (eJ b.AI d _)))
   i:=λv=>c2<|funext λi=>by
    show(b.AI λj=>b.AH ⟨v.1 (fU.symm (fU (i,j))).1,_⟩ (fU.symm (fU (i,j))).2).1=v.1 i
    simp only[dY];exact o c3 (b.i ⟨v.1 i,ez v.2 i⟩)}
 i5 f (wv.map g.AH) (wv.map g.AI)
  (λp=>c2 (g.i p.1))
def hI{P:r}[L P][I W P](a:gT W P):gT gF (wv P):=g8 oN a
structure gI where val:C
lemma ls{x y:gI}(h:x.1=y.1):x=y:=by cases x;cases y;congr
instance:Zero gI:=⟨⟨0⟩⟩
instance:Add gI:=⟨λx y=>⟨x.1+y.1⟩⟩
instance:Neg gI:=⟨λx=>⟨-x.1⟩⟩
instance:Sub gI:=⟨λx y=>⟨x.1-y.1⟩⟩
instance:L gI where
 nsmul:=fV;zsmul:=fW
 add_assoc _ _ _:=ls (fD _ _ _);zero_add _:=ls (e8 _)
 add_zero _:=ls (e7 _);neg_add_cancel _:=ls (fH _)
 sub_eq_add_neg _ _:=ls (fI _ _);add_comm _ _:=ls (fB _ _)
instance:I C gI where
 smul q x:=⟨q*x.1⟩
 one_smul _:=ls (fc _)
 mul_smul _ _ _:=ls (fe _ _ _)
 smul_zero _:=ls (fz _)
 smul_add _ _ _:=ls (fg _ _ _)
 add_smul _ _ _:=ls (ff _ _ _)
 zero_smul _:=ls (fy _)
instance:cK C gI:=cW
 (AO gI.mk gI.val (λ_=>rfl) (λ_=>rfl) (λ_ _=>rfl) (λ_ _=>rfl))
def xp:W →ₐ[C] C:=bM yc
 {
  toFun:=λb=>yc (bO b)
  map_one':=eU yc
  map_mul':=λx y=>by rw[bV,eT,fE]
  map_zero':=eL yc
  map_add':=λx y=>by rw[bU,S]
  commutes':=λq=>by
   show yc (bO (eG C Eo q))=q
   exact AlgHom.commutes yc q}
 (λ_ _=>fE _ _)
lemma tf(a b:E):xp (G C a (w b))=yc a*yc b:=rfl
instance:I W gI where
 smul z a:=⟨xp z*a.1⟩
 one_smul a:=ls (by show xp 1*a.1=a.1;rw[eU,fc])
 mul_smul b c a:=ls (by show xp (b*c)*a.1=xp b*(xp c*a.1);rw[eT,fe])
 smul_zero _:=ls (fz _)
 smul_add _ _ _:=ls (fg _ _ _)
 add_smul b c a:=ls (by show xp (b+c)*a.1=xp b*a.1+xp c*a.1;rw[S,ff])
 zero_smul a:=ls (by show xp 0*a.1=0;rw[eL,fy])
instance:ep C W gI where
 smul_assoc q z a:=ls (by
  show xp (q•z)*a.1=q*(xp z*a.1);rw[eJ,fv,fe])
section
variable (c:C)(d:c≠0)
lemma ny(a b:E)(x:gw c d):(G C a (w b))•x=⟨a*x.1*w1 c d b⟩:=by show a•(w b•x)=_;apply li;show a*(x.1*w1 c d b)=_;rw[fe]
instance:ep C W (gw c d) where
 smul_assoc q z x:=by
  induction z using bm with
  | zero=>rw[fk,fl W x,fk]
  | tmul a b=>obtain⟨b,rfl⟩:=bP b;show(G C (q•a) (w b))•x=q•((G C a (w b))•x);rw[ny,ny];apply li;show(q•a)*x.1*w1 c d b=q•(a*x.1*w1 c d b);rw[fw,fw]
  | add _ _ f e=>rw[fj,fh,fh,fj,f,e]
instance:cK C (gw c d):=cW
 (AO gw.mk gw.val (λ_=>rfl) (λ_=>rfl) (λ_ _=>rfl) (λ_ _=>rfl))
def ob:gT E (gw c d) where
 F:=1
 AH:=⟨⟨λx _=>x.1,λ_ _=>rfl⟩,λ_ _=>rfl⟩
 AI:=⟨⟨λv=>⟨v 0⟩,λ_ _=>rfl⟩,λ_ _=>rfl⟩
 i _:=rfl
def oA:gT Eo (gw c d) where
 F:=1
 AH:=
  AN (λx _=>w ((w1 c d).symm x.1)) (λg b=>funext λ_=>by show w ((w1 c d).symm (g.1+b.1))=w ((w1 c d).symm g.1)+w ((w1 c d).symm b.1);rw[S,bQ]) (λa x=>funext λ_=>by
    obtain⟨a,rfl⟩:=bP a;show w ((w1 c d).symm (x.1*w1 c d a))=w a*w ((w1 c d).symm x.1)
    rw[eT,dK,bR])
 AI:=
  AN (λv=>⟨w1 c d (bO (v 0))⟩) (λf e=>li (by
    show w1 c d (bO (f 0+e 0))=w1 c d (bO (f 0))+w1 c d (bO (e 0));rw[bU,S])) (λa v=>li (by
    obtain⟨a,rfl⟩:=bP a;show w1 c d (bO (w a*v 0))=w1 c d (bO (v 0))*w1 c d a
    rw[bV,bX,eT]))
 i x:=li (by
  show w1 c d (bO (w ((w1 c d).symm x.1)))=x.1;rw[bX,dJ])
def zy:O W gI (gw c d):=AN (λe=>⟨e.1•sO⟩) (λ_ _=>li (fh _ _ _)) (λz e=>by
  rw[dI]
  induction z using bm with
  | zero=>apply li;show(xp 0*e.1)•sO=(0:E);rw[eL,fy,fl]
  | tmul a b=>obtain⟨b,rfl⟩:=bP b;rw[ny];apply li;show(xp (G C a (w b))*e.1)•sO=a*(e.1•sO)*w1 c d b;rw[tf,fx,fw,mS,fw,mU,sp,fq,fq];congr 1;ring
  | add f g i h=>
   have j:(⟨((f+g)•e).1•sO⟩:gw c d)=⟨(f•e).1•sO⟩+⟨(g•e).1•sO⟩:=li<|by
    show(xp (f+g)*e.1)•sO=(xp f*e.1)•sO+(xp g*e.1)•sO;rw[S,ff,fh]
   rw[j,i,h,fh])
end
def yo:O W (ye 0) gI where
 toFun:=bx (R:=C)
  (AN (λz=>(AN (λ(q:C)=>⟨xp z*q⟩) (λ_ _=>ls (fg _ _ _)) (λa q=>ls (by show xp z*(a*q)=a*(xp z*q);ring)):AL C gI)) (λb c=>U λq=>ls (by
     show xp (b+c)*q=xp b*q+xp c*q;rw[S,ff])) (λa z=>U λq=>ls (by
     show xp (a•z)*q=a*(xp z*q);rw[eJ,fv,fe])):AL W (AL C gI))
 map_add' _ _:=S _ _ _
 map_smul' z x:=by
  induction x using bm with
  | zero=>simp
  | tmul f q=>apply ls;show xp (z*f)*q=xp z*(xp f*q);rw[eT,fe]
  | add _ _ e d=>rw[fj,S,S,fj,e,d]
lemma uc(z:W)(q:C):yo (G C z q)=⟨xp z*q⟩:=bx.tmul z q
lemma qT:D yo (dR 0)=0:=U λx=>by
 show yo (dR 0 x)=0
 induction x using bm with
 | zero=>simp
 | tmul z u=>
  induction u using bm with
  | zero=>simp
  | tmul b q=>change yo ((xG uT 0+xv uT 0) (G C z (G C b q)))=0;rw[aj,tJ,oY,S,eW];apply ls;show xp (z*(G C (xs b) (1:Eo)))*q+-(xp (z*(G C (1:E) (w (xs b))))*q)=0;rw[eT,eT,show(1:Eo)=w (1:E) from rfl,tf,tf,eU,fd,fc];ring
  | add _ _ c a=>rw[bo,S,S,c,a,e7]
 | add _ _ c a=>rw[S,S,c,a,e7]
def xU(M:r)[L M][I W M][I C M][ep C W M][cK C M]:O W (ev (cP C M)->W) M:=AN (λv=>∑i,v i•(cO C M) i) (λ_ _=>by simp[fh,dg]) (λa _=>by simp[dk,fp])
lemma s5(M:r)[L M][I W M][I C M][ep C W M][cK C M]:c9 (xU M):=λm=>by
 let b:=cO C M;refine⟨λi=>(b.repr m i)•(1:W),?_⟩;show ∑i,(b.repr m i•(1:W))•b i=m
 simp_rw[fu,fo];exact b.sum_repr m
def wh(c:C)(e:c≠0):O W (ev 1->W) (gw c e):=AN (λv=>v 0•(⟨1⟩:gw c e)) (λd b=>fh (d 0) (b 0) (⟨1⟩:gw c e)) (λa v=>fp a (v 0) (⟨1⟩:gw c e))
lemma q9(c:C)(b:c≠0):c9 (wh c b):=λ⟨a⟩=>
 ⟨λ_=>G C a (1:Eo),by
  show(G C a (w (1:E)))•(⟨1⟩:gw c b)=⟨a⟩;rw[ny,eU,fd,fd]⟩
def gT.free(R:r)[et R](n:NN):gT R (ev n->R) where
 F:=n
 AH:=ae
 AI:=ae
 i _:=rfl
lemma qz{M:r}[L M][I W M][I C M][ep C W M][cK C M](p:ew W M):cK C p:=cK.of_injective (p.subtype.restrictScalars C) c4
abbrev zf:=ad (xU gI)
instance:cK C zf:=qz _
abbrev yX(c:C)(a:c≠0):=ad (wh c a)
instance(c:C)(a:c≠0):cK C (yX c a):=qz _
def rK(n:NN):gT W (ye n):=qM W (yn n)
def yD:∀n:NN,yn n
 | 0=>(1:C)
 | n+1=>G C zx (yD n)
def vS(n:NN):wv (ye n):=⟨G C eX (yD n),by
 show(eX*eX)⊗ₜ[C]yD n=G C eX (yD n);rw[<-vR,<-v5,fd]⟩
lemma xk:yV vD=G C zz (w fX)+G C fX (w zz):=by show((0:C)•fX+(1:C)•zz)⊗ₜ[C]w fX+G C ((1:C)•fX+(0:C)•zz) (w zz)=_;simp
lemma pJ{P0 P1 P2 P3 F f:r}[L P0][I W P0][L P1][I W P1][L P2][I W P2][L P3][I W P3][L F][I W F][L f][I W f](h2:gT W P0)(f1:gT W P1)(h4:gT W P2)(f4:gT W P3)(hW:gT W f)(K:O W P1 P0)(z:O W P2 P1)(d3:O W P3 P2)(i4:O W F P3)(e2:D K z=0)(e0:D z d3=0)(e1:D d3 i4=0)(g0:O W (ye 0) P0)(g1:O W (ye 1) P1)(g2:O W (ye 2) P2)(g3:O W (ye 3) P3)(g4:O W (ye 4) F)(f3:D K g1=D g0 (dR 0))(e6:D z g2=D g1 (dR 1))(e4:D d3 g3=D g2 (dR 2))(h5:D i4 g4=D g3 (dR 3))(P:O W xu f)(b3:O W f F)(b0:D b3 (D P (cg (ac (dR 4))))=g4):∃(y0:wv P0) (s0:wv P1),vD•y0=wv.map g0 (vS 0)-wv.map K s0:=by
 have q:uT.Az eX zx=G C zz (w fX):=by show(G C fX (w fX))*(G C zz (1:Eo))=_;rw[bL,uN,fd]
 have p:uT.AA eX zx=G C fX (w zz):=by show(G C fX (w fX))*(G C (1:E) (w zz))=_;rw[bL,fd,<-bR,uu]
 have b1:yV uD=G C zz (w fX)-fX⊗ₜ[C]w zz:=by show((0:C)•fX+(1:C)•zz)⊗ₜ[C]w fX+G C ((-1:C)•fX+(0:C)•zz) (w zz)=_;simp[fI,bD]
 have j:∀n:NN,wv.map (dR n) (vS (n+1))=(if Even n then uD else vD)•vS n:=λn=>by
  apply c2;have a0:∀k:NN,xv uT k (G C eX (yD (k+1)))=((-1:C)^(k+1))•(G C (G C fX (w zz)) (yD k)):=λk=>by
   induction k with
   | zero=>change xv uT 0 (G C eX (G C zx (1:C)))=_;rw[oY,p];exact(f5 C _).symm
   | succ k ih=>
    show xv uT (k+1) (G C eX (G C zx (yD (k+1))))=_
    rw[oP,show vm k zx (G C eX (yD (k+1)))=0 by
     show vm k zx (G C eX (G C zx (yD k)))=0;rw[qd,uh,br,bq],
     fF,fb,ih,eJ,uA,<-f5 C,fq];congr 1;ring
  show(xG uT n+xv uT n) (G C eX (G C zx (yD n)))=G C (yV (if Even n then uD else vD)*eX) (yD n);rw[aj,tJ,q,ts,show xv uT n (G C eX (G C zx (yD n)))=_ from a0 n];split_ifs with he
  .
   rw[b1,show(-1:C)^(n+1)=-1 by rw[gn,he.neg_one_pow];ring,
    bC,fI,bt,f5 C,bD]
  .
   rw[xk,show(-1:C)^(n+1)=1 by rw[gn,(Nat.not_even_iff_odd.mp he).neg_one_pow];ring,
    fo,bp]
 have g:∀(a b:gF),(∀x:gF,x*a=0↔∃y,y*b=x)->∀{M:r} [L M] [I gF M] (hM:gT gF M) (m:M),a•m=0->∃y:M,b•y=m:=λa b X {M} _ _ hM m hm=>by
  have hc:∀i:ev hM.F,∃y:gF,y*b=hM.AH m i:=λi=>(X _).mp (by
   have:=ez (eJ hM.AH a m) i;rw[hm,eL] at this;simpa[fE] using this.symm)
  refine⟨hM.AI λi=>cG (hc i),?_⟩;conv_rhs=>rw[<-hM.i m]
  rw[<-eJ];congr 1;funext i;simpa[fE] using cH (hc i)
 let x0:=wv.map g0 (vS 0);let x1:=wv.map g1 (vS 1);let x2:=wv.map g2 (vS 2);let x3:=wv.map g3 (vS 3);let x4:=wv.map g4 (vS 4);have Y:uD•wv.map (D P (cg _)) (vS 4)=0:=by have a3:=j 4;simp only[show Even 4 from ⟨2,rfl⟩,↓reduceIte] at a3;have h1:=o (wv.map (D P (cg _))) a3;rw[eJ] at h1;rw[<-h1];apply c2;show P (cg (ac (dR 4)) (dR 4 (vS 5).1))=0;rw[ci,(b6 (ac (dR 4))).mpr ⟨(vS 5).1,rfl⟩,eL]
 obtain⟨y4,e5⟩:=g uD vD m9 (hI hW) _ Y;let s3:=wv.map b3 y4;have h0:vD•s3=x4:=by rw[<-eJ,e5];exact c2 (ap b0 _)
 have R:∀{A B:r} [L A] [I W A] [L B] [I W B] (n:NN)
   (d:O W A B) (ga:O W (ye (n+1)) A) (gb:O W (ye n) B),
   D d ga=D gb (dR n) ->
   wv.map d (wv.map ga (vS (n+1)))=(if Even n then uD else vD)•wv.map gb (vS n):=
  λn d ga gb h=>by have h1:=o (wv.map gb) (j n);rw[eJ] at h1;rw[<-h1];exact c2 (ap h _)
 have a1:∀{A B c:r} [L A] [I W A] [L B] [I W B] [L c] [I W c]
   (a b:gF) (X:∀x:gF,x*a=0↔∃y,y*b=x) (hC:gT W c)
   (K:O W A B) (z:O W B c) (hd:D z K=0)
   (u:wv B) (v:wv c) (e:wv B) (s':wv A),
   a•e=u-wv.map K s'->wv.map z u=a•v ->
   ∃t:wv c,b•t=v-wv.map z e:=by
  intro _ _ _ _ _ _ _ _ _ a b X hC K z hd u v e s' hs hu
  exact g a b X (hI hC) _ (by
   rw[fr,<-(wv.map z).map_smul,hs,eO,hu,show wv.map z (wv.map K s')=0 from c2 (ap hd s'.1),fa,e9])
 obtain⟨s2,e3⟩:=g vD uD m3 (hI f4) (x3-wv.map i4 s3) (by
  rw[fr,<-(wv.map i4).map_smul,h0,R 3 i4 g4 g3 h5,gc (by decide),e9])
 obtain⟨s1,f0⟩:=a1 uD vD m9 h4 i4 d3 e1 x3 x2 s2 s3 e3 (by simpa using R 2 d3 g3 g2 e4);obtain⟨s0,f2⟩:=a1 vD uD m3 f1 d3 z e0 x2 x1 s1 s2 f0 (by simpa using R 1 z g2 g1 e6);obtain⟨y0,h3⟩:=a1 uD vD m9 h2 z K e2 x1 x0 s0 s1 f2 (by simpa using R 0 K g1 g0 f3);exact⟨y0,s0,h3⟩
lemma mo(c:C)(t:c≠0)(a:gw c t):(⟨sO⟩:gw c t)≠yV vD•a:=by
 intro g;let z:E:=a.1;have j:l fC fC=⟨0,fC,0,0,0,0,0,0,0,0⟩:=by apply lk <;> simp[l,fC]
 have B:l fC nC=⟨0,nC,0,0,0,0,0,0,0,0⟩:=by apply lk <;> simp[l,fC]
 have k:wK fC=fC:=by apply lk <;> simp[wK,fC]
 have m:wK nC=-nC:=by apply lk <;> simp[wK,nC]
 have e:w1 c t zz=-zz:=by
  apply lC
  . show wU (l fC nC)=-(l fC nC);rw[B];apply lk <;> simp[wU,eL,m]
  . simp[w1,zz,xs]
 have f:w1 c t fX=fX:=by
  apply lC
  . show wU (l fC fC)=l fC fC;rw[j];apply lk <;> simp[wU,eL,k]
  . simp[w1,fX,xf]
 have q:sO=zz*z*fX-fX*z*zz:=by have A:=o gw.val g;rw[xk,fh,ny,ny,f,e,f7] at A;change sO=zz*a.1*fX+-(fX*a.1*zz) at A;simpa[z,fI] using A
 have h:Z.As (zz*z*fX-fX*z*zz).φ (l fC fC)=0:=by have n:(zz*z*fX).φ=Z.B (Z.H zx z.φ) (l fC fC):=(by show Z.H (zz*z).b 0+Z.B (Z.H zx z.φ+Z.B 0 z.b) (l fC fC)=_;rw[Z.k,Z.z4,e8,e7]);have p:(fX*z*zz).φ=Z.B (Z.H (l fC fC) z.φ) zx:=(by show Z.H (fX*z).b 0+Z.B (Z.H (l fC fC) z.φ+Z.B 0 z.b) zx=_;rw[Z.k,Z.z4,e8,e7]);have x:(zz*z*fX-fX*z*zz).φ=Z.B (Z.H zx z.φ) (l fC fC)-Z.B (Z.H (l fC fC) z.φ) zx:=(by show(zz*z*fX).φ-(fX*z*zz).φ=_;rw[n,p]);rw[x,Z.Ao,Z.Am,Z.An,Z.Am,Z.An];have i:l fC fC*l fC fC*zx=zx*l fC fC*l fC fC:=(by show l fC fC*l fC fC*l fC nC=l fC nC*l fC fC*l fC fC;have y:fC*nC=nC:=(by apply lk <;> simp[fC,nC,j2,v4]);have u:nC*fC=nC:=(by apply lk <;> simp[fC,nC,j2,v4]);simp only[tW,p4,y,u]);rw[i,e9]
 have d:Z.As sO.φ (l fC fC)=1:=by have v:xW.As 0 0=0:=(by have:=xW.Aq 0 0 0;simpa using this);show wf xW (l fC fC) (l fC fC)=1;rw[j];simp only[wf,v,e8,e7];show wf sy fC fC=1;simp[wf,sy,fC]
 rw[q] at d;linarith
lemma vo{A:r}[L A][I W A][I C A][ep C W A][cK C A]:∃(a K:r) (_:L a) (_:I W a) (_:L K) (_:I W K) (_:I C K) (_:ep C W K) (_:cK C K) (_:gT W a) (p:O W a A) (i:O W K a),c9 p/\c8 i/\(D p i)=0/\(∀q,p q=0->∃k,i k=q):=⟨ev (cP C A)->W,ad (xU A),fT,fT,fT,fT,fT,fT,cK.of_injective ((ad (xU A)).subtype.restrictScalars C) c4,gT.free W _,xU A,(ad (xU A)).subtype,s5 A,c4,U λx=>x.2,λq b=>⟨⟨q,b⟩,rfl⟩⟩
lemma sx{A B a:r}[L A][I W A][L B][I W B][L a][I W a](i:O W B a)(hi:c8 i)(f:O W A a)(c:∀x:A,∃y:B,i y=f x):∃g:O W A B,D i g=f:=by
 let g:O W A B:=
  AN (λx=>cG (c x)) (λx y=>hi (by
    have d:=cH (c (x+y));have e:=cH (c x);have h:=cH (c y);rw[d,S,S,e,h])) (λb x=>hi (by
    have d:=cH (c (b•x));have e:=cH (c x)
    rw[dI,d,eJ,eJ,e]))
 exact⟨g,U λx=>cH (c x)⟩
lemma tE{A B a KA h KB:r}[L A][I W A][L B][I W B][L a][I W a][L KA][I W KA][L h][I W h][L KB][I W KB](u:gT W a)(j:O W a A)(g:O W KA a)(d:D j g=0)(c:O W h B)(t:c9 c)(m:O W KB h)(v:c8 m)(i:∀q,c q=0->∃k,m k=q)(f:O W A B):∃(b:O W a h) (p:O W KA KB),D c b=D f j /\(D m p)=D b g:=by
 have _:cM W a:=u.zI;obtain⟨b,e⟩:=cJ c (D f j) t;obtain⟨p,n⟩:=sx m v (D b g) λx=>i _<|by
  show(D c b) (g x)=0;rw[e];show f ((D j g) x)=0;rw[d];simp
 exact⟨b,p,e,n⟩
lemma og{M p y h ΩS' f ΩT':r}[L M][I W M][I C M][ep C W M][cK C M][L p][I W p][L y][I W y][L h][I W h][L ΩS'][I W ΩS'][L f][I W f][L ΩT'][I W ΩT'](a3:gT W p)(zy:O W h p)(pS:O W p ΩS')(i:D pS zy=0)(g:O W f y)(n:c8 g)(B:O W y ΩT')(a1:c9 B)(t:∀q,B q=0->∃a,g a=q)(u:O W h f)(uQ:O W p y)(u':O W ΩS' ΩT')(X:D g u=D uQ zy)(Y:D B uQ=D u' pS)(j:O W M h)(K:D u j ∉ yI W M f):∃d:O W (vy M) ΩS',D u' d ∉ yI W (vy M) ΩT':=by
 have k:cN W p:=lQ xN.zT a3;obtain⟨z,P⟩:=k.out (tS M) (mX M) (D zy j)
 let d:O W (vy M) ΩS':=ch (ac (tS M)) (D pS z) (by
  rintro _ ⟨m,rfl⟩;rw[aM];show pS (z (tS M m))=0;rw[P m];exact ap (i) (j m))
 refine⟨d,λR=>K ?_⟩;rcases R with ⟨nP,α,β,F⟩;have _:cM W (ev nP->W):=(gT.free W nP).zI;obtain⟨c,e⟩:=cJ B β a1;let b:O W (ev (tT M)->W) y:=D uQ z-D (D c α) (tQ M);have x:∀v,b v ∈ ac g:=λv=>t _<|by
  show B (uQ (z v)-c (α (tQ M v)))=0;rw[eO];have A:=ap (Y) (z v);have h2:=ap (e) (α (tQ M v));have h3:=ap (F) (tQ M v);dsimp only[ab] at A h2 h3;rw[A,h2,h3];show u' (pS (z v))-u' (d (tQ M v))=0;exact e9 _
 obtain⟨γ,a0⟩:=sx g n b x;refine⟨tT M,tS M,γ,U λm=>n ?_⟩;have A:=ap a0 (tS M m);have h0:tQ M (tS M m)=0:=(b6 _).mpr ⟨m,rfl⟩;dsimp only[b,ab,ak] at A;rw[h0,eL,eL,fa,P m] at A;exact A.trans (ap X (j m)).symm
lemma ow:∃c:AK (N.Q 3) M4,tG M4 3 c/\¬qH M4 3 c/\∀e:AK (N.Q 3) M4,tG M4 3 e->∃q:C,qH M4 3 (e-q•c):=by
 have p:5 ∣ xn (3-4):=by decide
 obtain⟨u,h,g,f⟩:=rE 3 p;obtain⟨n,_,_,k⟩:=nf za qt yW u7 re ra 3 u h;have m:n=0:=mm 4 (by decide) n;obtain⟨c,b,d⟩:=k.mp ((lN 4 n).mpr m);refine⟨c,b,λa=>g (d ▸ nH yW a),λe i=>?_⟩;obtain⟨q,v⟩:=f (D yW e) (by rw[tG,ao,i,aq]);refine⟨q,?_⟩;have x:qH K4 3 (D yW (e-q•c)):=by rw[ay,aA,d];exact v
 have y:tG M4 3 (e-q•c):=by rw[tG,az,aB,i,b,fk,fa]
 obtain⟨t,_,a⟩:=ot za qt yW re u7 3 (e-q•c) y x;have j:t=0:=mm 3 (by decide) t;rw[j,aq,fa] at a;exact a
lemma oa:∃j:AK (N.Q 3) (um (gK xu)),tG _ 3 j/\¬qH _ 3 j/\∀i:AK (N.Q 3) (um (gK xu)),tG _ 3 i->∃q:C,qH _ 3 (i-q•j):=by
 obtain⟨m,n,_,_,_,_,⟨t⟩,⟨p⟩,⟨e⟩⟩:=l3;obtain⟨x,z⟩:=nx t p e 3;let f:=D (aG E M4 n) (D e.1 (aD E _ m));let g:=D (aG E _ m) (D e.symm.1 (aD E M4 n));obtain⟨h,d,k,c⟩:=ow;let j:AK (N.Q 3) (um (gK xu)):=D g h;refine⟨j,by rw[tG,ao,d,aq],λy=>k ?_,λi v=>?_⟩
 . have a:=nH f y;have b:=z h d;have u:h=D f j-(D f j-h):=(by abel);rw[u];exact np a b
 . obtain⟨q,A⟩:=c (D f i) (by rw[tG,ao,v,aq]);refine⟨q,?_⟩;have a:qH _ 3 (D g (D f i-q•h)):=nH g A;rw[ay,aA] at a;have b:=x i v;have u:i-q•j=(D g (D f i)-q•j)-(D g (D f i)-i):=(by abel);rw[u];exact np a b
abbrev N0:=xu
def N1:r:=vy N0
instance:L N1:=inferInstanceAs (L (vy N0))
instance:I W N1:=inferInstanceAs (I W (vy N0))
instance:I C N1:=inferInstanceAs (I C (vy N0))
instance:ep C W N1:=inferInstanceAs (ep C W (vy N0))
instance:cK C N1:=inferInstanceAs (cK C (vy N0))
def N2:r:=vy N1
instance:L N2:=inferInstanceAs (L (vy N1))
instance:I W N2:=inferInstanceAs (I W (vy N1))
instance:I C N2:=inferInstanceAs (I C (vy N1))
instance:ep C W N2:=inferInstanceAs (ep C W (vy N1))
instance:cK C N2:=inferInstanceAs (cK C (vy N1))
def N3:r:=vy N2
instance:L N3:=inferInstanceAs (L (vy N2))
instance:I W N3:=inferInstanceAs (I W (vy N2))
instance:I C N3:=inferInstanceAs (I C (vy N2))
instance:ep C W N3:=inferInstanceAs (ep C W (vy N2))
instance:cK C N3:=inferInstanceAs (cK C (vy N2))
def N4:r:=vy N3
instance:L N4:=inferInstanceAs (L (vy N3))
instance:I W N4:=inferInstanceAs (I W (vy N3))
instance:I C N4:=inferInstanceAs (I C (vy N3))
instance:ep C W N4:=inferInstanceAs (ep C W (vy N3))
instance:cK C N4:=inferInstanceAs (cK C (vy N3))
def N5:r:=vy N4
instance:L N5:=inferInstanceAs (L (vy N4))
instance:I W N5:=inferInstanceAs (I W (vy N4))
instance:I C N5:=inferInstanceAs (I C (vy N4))
instance:ep C W N5:=inferInstanceAs (ep C W (vy N4))
instance:cK C N5:=inferInstanceAs (cK C (vy N4))
def N6:r:=vy N5
instance:L N6:=inferInstanceAs (L (vy N5))
instance:I W N6:=inferInstanceAs (I W (vy N5))
instance:I C N6:=inferInstanceAs (I C (vy N5))
instance:ep C W N6:=inferInstanceAs (ep C W (vy N5))
instance:cK C N6:=inferInstanceAs (cK C (vy N5))
def se:gT E (gK N1):=pC sv
def rJ:gT Eo (gK N1):=px sE
def r2:gT E (gK N2):=pC se
def sm:gT Eo (gK N2):=px rJ
def sf:gT E (gK N3):=pC r2
def rY:gT Eo (gK N3):=px sm
def rF:gT E (gK N4):=pC sf
def rQ:gT Eo (gK N4):=px rY
def rG:gT E (gK N5):=pC rF
def sH:gT Eo (gK N5):=px rQ
def su:gT E (gK N6):=pC rG
def sC:gT Eo (gK N6):=px sH
section
variable {M:r}[L M][I W M][I C M][ep C W M][cK C M]
lemma m0(d:gT Eo (gK M))(k:T)(h:∀f:AK (N.Q (k+1)) (um (gK M)),tG _ (k+1) f->qH _ (k+1) f)(b:AK (N.Q k) (um (gK (vy M))))(c:tG _ k b):qH _ k b:=by obtain⟨hi,g,e,a⟩:=oj d;exact mQ (md _) _ hi _ g a e k h b c
lemma pD(h:gT Eo (gK M))(k:T){b:T}(n:b=k+1)(e:AK (N.Q b) (um (gK M)))(d:tG _ b e)(a:¬qH _ b e)(c:∀j:AK (N.Q b) (um (gK M)),tG _ b j->∃q:C,qH _ b (j-q•e)):∃eC:AK (N.Q k) (um (gK (vy M))),tG _ k eC/\¬qH _ k eC/\∀i:AK (N.Q k) (um (gK (vy M))),tG _ k i->∃q:C,qH _ k (i-q•eC):=by subst n;obtain⟨hi,m,g,f⟩:=oj h;exact oL (md _) _ hi _ m f g k e d a c
end
lemma pe(k:T)(d:k≠0)(c:k≠-3)(a:AK (N.Q k) (um (gK N3)))(b:tG _ k a):qH _ k a:=m0 sm k
 (m0 rJ (k+1) (m0 sE (k+1+1) (o8 (k+1+1+1) (by omega) (by omega)))) a b
lemma oD:∃g:AK (N.Q 0) (um (gK N3)),tG _ 0 g/\¬qH _ 0 g/\∀j:AK (N.Q 0) (um (gK N3)),tG _ 0 j->∃q:C,qH _ 0 (j-q•g):=by obtain⟨m,i,f,b⟩:=oa;obtain⟨n,h,e,a⟩:=pD sE 2 rfl m i f b;obtain⟨k,yT,c,d⟩:=pD rJ 1 rfl n h e a;exact pD sm 0 rfl k yT c d
lemma pd(k:T)(d:k≠-6)(c:k≠-3)(a:AK (N.Q k) (um (gK N6)))(b:tG _ k a):qH _ k a:=m0 sH k
 (m0 rQ (k+1) (m0 rY (k+1+1) (pe (k+1+1+1) (by omega) (by omega)))) a b
lemma nS:∃m:AK (N.Q (-3)) (um (gK N6)),tG _ (-3) m/\¬qH _ (-3) m:=by obtain⟨q,i,f,g⟩:=oD;obtain⟨n,k,e,c⟩:=pD rY (-1) (by ring) q i f g;obtain⟨t,h,b,a⟩:=pD rQ (-2) (by ring) n k e c;obtain⟨p,j,d,_⟩:=pD sH (-3) (by ring) t h b a;exact⟨p,j,d⟩
structure gY where val:AL E E
lemma lA{x y:gY}(h:x.1=y.1):x=y:=by cases x;cases y;congr
instance:Zero gY:=⟨⟨0⟩⟩
instance:Add gY:=⟨λb a=>⟨b.1+a.1⟩⟩
instance:Neg gY:=⟨λa=>⟨-a.1⟩⟩
instance:Sub gY:=⟨λb a=>⟨b.1-a.1⟩⟩
instance:L gY where
 nsmul:=fV;zsmul:=fW
 add_assoc _ _ _:=lA (fD _ _ _);zero_add _:=lA (e8 _)
 add_zero _:=lA (e7 _);neg_add_cancel _:=lA (fH _)
 sub_eq_add_neg _ _:=lA (fI _ _);add_comm _ _:=lA (fB _ _)
instance:I C gY where
 smul q a:=⟨q•a.1⟩
 one_smul _:=lA (fo _ _)
 mul_smul _ _ _:=lA (fp _ _ _)
 smul_zero _:=lA (fk _)
 smul_add _ _ _:=lA (fj _ _ _)
 add_smul _ _ _:=lA (fh _ _ _)
 zero_smul _:=lA (fl _ _)
def vF:W →ₐ[C] cT C (AL E E):=bM
 {
  toFun:=λa=>
   AN (λc=>D (aP C a) c) (λ_ _=>U λ_=>fg a _ _) (λq _=>U λ_=>fx q a _)
  map_one':=U λ_=>U λ_=>fc _
  map_mul':=λ_ _=>U λ_=>U λ_=>fe _ _ _
  map_zero':=U λ_=>U λ_=>fy _
  map_add':=λ_ _=>U λ_=>U λ_=>ff _ _ _
  commutes':=λq=>U λc=>U λx=>by show eG C E q*c x=q•c x;rw[<-dM]}
 {
  toFun:=λb=>
   AN (λc=>D c (aP C (bO b))) (λ_ _=>U λ_=>rfl) (λ_ _=>U λ_=>rfl)
  map_one':=U λc=>U λx=>by show c (1*x)=c x;rw[fc]
  map_mul':=λd e=>U λc=>U λx=>by show c (bO (d*e)*x)=c (bO e*(bO d*x));rw[bV,fe]
  map_zero':=U λc=>U λx=>by show c (0*x)=0;rw[fy,eL]
  map_add':=λd e=>U λc=>U λx=>by show c ((bO d+bO e)*x)=c (bO d*x)+c (bO e*x);rw[ff,S]
  commutes':=λq=>U λc=>U λx=>by
   show c (eG C E q*x)=q•c x
   rw[<-dM,eJ]}
 (λ_ _=>U λ_=>U λ_=>rfl)
instance:I W gY where
 smul z a:=⟨vF z a.1⟩
 one_smul a:=lA (by show vF 1 a.1=a.1;rw[eU];rfl)
 mul_smul b c a:=lA (by show vF (b*c) a.1=vF b (vF c a.1);rw[eT];rfl)
 smul_zero z:=lA (by show vF z 0=0;exact eL _)
 smul_add z d e:=lA (by show vF z (d.1+e.1)=vF z d.1+vF z e.1;exact S _ _ _)
 add_smul b c a:=lA (by show vF (b+c) a.1=vF b a.1+vF c a.1;rw[S];rfl)
 zero_smul a:=lA (by show vF 0 a.1=0;rw[eL];rfl)
lemma pN(a b:E)(c:gY)(x:E):((G C a (w b))•c).1 x=a*c.1 (b*x):=rfl
lemma rt{P:W->Prop}(z:W)(d:P 0)(f:∀a b:E,P (G C a (w b)))(e:∀x y:W,P x->P y->P (x+y)):P z:=by
 induction z using bm with
 | zero=>exact d
 | tmul a b=>obtain⟨b,rfl⟩:=bP b;exact f a b
 | add x y g c=>exact e x y g c
def u6:AL W gY:=bx
 (AN (λa=>
   AN (λb=>⟨AN (λx=>xE (x*bO b)•a) (λ_ _=>by rw[ff,S,fh]) (λq _=>by rw[fw,eJ,fv,fp];rfl)⟩) (λc d=>lA (U λx=>by show xE (x*bO (c+d))•a=xE (x*bO c)•a+xE (x*bO d)•a;rw[bU,fg,S,fh])) (λq b=>lA (U λx=>by
     show xE (x*bO (q•b))•a=q•(xE (x*bO b)•a)
     rw[bW,fx,eJ,fv,fp]))) (λ_ _=>U λ_=>lA (U λ_=>fj _ _ _)) (λq _=>U λ_=>lA (U λ_=>ft _ q _)))
lemma qE(a b:E)(x:E):(u6 (G C a (w b))).1 x=xE (x*b)•a:=rfl
lemma ru(b a:W):u6 (b*a)=b•u6 a:=by
 refine rt (P:=λb=>u6 (b*a)=b•u6 a) b
  (by rw[fy,eL];exact(fl W (u6 a)).symm) (λe c=>?_)
  (λx y h g=>by rw[ff,S,fh,h,g])
 refine rt (P:=λa=>u6 ((G C e (w c))*a)=(G C e (w c))•u6 a) a
  (by rw[fz,eL,fk]) (λf d=>?_)
  (λx y h g=>by rw[fg,S,S,fj,h,g])
 apply lA;refine U λx=>?_;rw[bL,<-bR,pN,qE,qE,fx];exact o (·•(e*f)) (by rw[<-fe];show v8.Au ((x*d)*c)=v8.Au ((c*x)*d);rw[v8.At (x*d) c,<-fe])
def vL:O W (ev 1->W) gY:=AN (λv=>u6 (v 0)) (λ_ _=>S u6 _ _) (λz v=>ru z (v 0))
def ri(a:gY)(i:ev (cP C E)):gx C E:=
 let b:=cO C E
 ⟨AN (λx=>b.repr (a.1 x) i) (λ_ _=>by rw[S,S,dC]) (λq _=>by rw[eJ,eJ,dD];rfl)⟩
def s9(a:gY):W:=
 let b:=v8.zT.zS
 let c:=cO C E
 ∑i,c i⊗ₜ[C]w (b.symm (ri a i))
lemma oW(c:gY):vL (λ_=>s9 c)=c:=by
 let g:=v8.zT.zS;let e:=cO C E;apply lA;refine U λx=>?_;show(u6 (s9 c)).1 x=c.1 x;dsimp only[s9];rw[eV];have d:∀(b:Finset (ev (cP C E))) (f:ev (cP C E)->gY),(∑i ∈ b,f i).1 x=∑i ∈ b,(f i).1 x:=λb f=>by
  induction b using Finset.cons_induction with
  | empty=>rfl
  | cons a b j h=>rw[dl,dl];exact o (_+·) h
 rw[d];conv_rhs=>rw[<-e.sum_repr (c.1 x)]
 refine dd rfl λi _=>?_;rw[qE];exact o (·•e i) (ap ((o gx.val (g.apply_symm_apply (ri c i)))) x)
lemma pQ(b a:gY):s9 (b+a)=s9 b+s9 a:=by
 let d:=v8.zT.zS;let c:=cO C E;dsimp only[s9];rw[<-dg];refine dd rfl λi _=>?_;rw[<-bo,<-bQ]
 exact o (c i⊗ₜ[C]w ·)<|d.injective (by
  rw[S,d.apply_symm_apply,d.apply_symm_apply,d.apply_symm_apply];apply lD;refine U λx=>?_;show c.repr (b.1 x+a.1 x) i=c.repr (b.1 x) i+c.repr (a.1 x) i;rw[S,dC])
lemma o9(z:W):s9 (vL (λ_=>z))=z:=by
 let g:=v8.zT.zS;let f:=cO C E;refine rt (P:=λz=>s9 (vL (λ_=>z))=z) z ?_ ?_ ?_
 .
  dsimp only[s9];refine de λi _=>?_
  have k:g.symm (ri (vL (λ_=>0)) i)=0:=g.injective (by
    rw[g.apply_symm_apply,eL];apply lD;refine U λx=>?_;show f.repr ((u6 0).1 x) i=0;rw[eL];show f.repr 0 i=0;rw[eL];rfl)
  rw[k,bT,bq]
 .
  intro a b;dsimp only[s9];have e:∀i,g.symm (ri (vL (λ_=>G C a (w b))) i)=f.repr a i•b:=λi=>
   g.injective (by
    rw[g.apply_symm_apply];apply lD;refine U λx=>?_;show f.repr ((u6 (G C a (w b))).1 x) i=xE (x*(f.repr a i•b));rw[qE,eJ,dD,fv,fx,eJ,fv,fE])
  refine(dd rfl λi _=>?_).trans (by rw[<-bA,f.sum_repr a]);rw[e i,bS,<-bs]
 . intro c d j h;have m:vL (λ_=>c+d)=vL (λ_=>c)+vL (λ_=>d):=S u6 c d;rw[m,pQ,j,h]
def sd:gT W gY where
 F:=1
 AH:=
  AN (λa _=>s9 a) (λb c=>funext λ_=>pQ b c) (λz a=>funext λ_=>by
    have h:z•a=vL (λ_=>z*s9 a):=(by show z•a=u6 (z*s9 a);rw[ru];exact o (z•·) (oW a).symm);have:=o s9 h
    rw[o9] at this;exact this)
 AI:=vL
 i:=oW
lemma lI{g:r}[L g][I W g](h:O W g gI)(a:AK (um (gK g)) E)(M:∀n:g,h n=⟨yc (a ⟨ua (gK g) ⟨n⟩,⟨⟨n⟩,rfl⟩⟩)⟩):h ∈ yI W g gI:=by
 have t:cN E E:=v8.zT.zU;obtain⟨f,R⟩:=t.out (ac (ua (gK g))).subtype c4 a
 let F0 (m:g):gY:=⟨AN (λx=>f ⟨(G C (1:E) (w x))•m⟩) (λx y=>by rw[bQ,bo,fh];exact S f _ _) (λq x=>by
      have K:(⟨(q•(G C (1:E) (w x)))•m⟩:gK g)=(q•(1:E))•⟨(G C (1:E) (w x))•m⟩:=lp<|by
        show(q•(G C (1:E) (w x)))•m=(G C (q•(1:E)) (1:Eo))•((G C (1:E) (w x))•m);rw[<-fp,<-bt,fw,bL,fc,fc]
      show f ⟨(G C (1:E) (w (q•x)))•m⟩=q•f ⟨(G C (1:E) (w x))•m⟩
      rw[bS,bw,K,eJ,fv,fw,fc])⟩
 let F:O W g gY:=
  AN F0 (λv A=>lA (U λx=>by show f ⟨(G C (1:E) (w x))•(v+A)⟩=_;rw[fj];exact S f _ _)) (λz n=>by
     simp only[dI];refine rt (P:=λz=>F0 (z•n)=z•F0 n) z
       (by rw[fl W n,fl W (F0 n)];apply lA;refine U λx=>?_;show f ⟨(G C (1:E) (w x))•(0:g)⟩=0;rw[fk];exact eL f)
       (λd b=>by
         apply lA;refine U λx=>?_;rw[pN];show f ⟨(G C (1:E) (w x))•((G C d (w b))•n)⟩=d*f ⟨(G C (1:E) (w (b*x)))•n⟩;rw[<-fp,bL,fc,<-bR]
         have K:(⟨(G C d (w (b*x)))•n⟩:gK g)=d•⟨(G C (1:E) (w (b*x)))•n⟩:=lp (by
          show(G C d (w (b*x)))•n=(G C d (1:Eo))•((G C (1:E) (w (b*x)))•n);rw[<-fp,bL,fd,fc])
         rw[K,f.map_smul];rfl)
       (λi j p k=>by
         rw[fh,fh];apply lA;refine U λx=>?_;show f ⟨(G C (1:E) (w x))•(i•n+j•n)⟩=_;rw[fj];have B:(⟨(G C (1:E) (w x))•(i•n)+(G C (1:E) (w x))•(j•n)⟩:gK g)=⟨(G C (1:E) (w x))•(i•n)⟩+⟨(G C (1:E) (w x))•(j•n)⟩:=rfl;rw[B,S];exact eE (·+·) (ez (o (λu:gY=>dV u.1) p) x)
          (ez (o (λu:gY=>dV u.1) k) x)))
 let e:O W gY gI:=
  AN (λc=>⟨yc (c.1 sO)⟩) (λ_ _=>ls (S yc _ _)) (λz c=>by
     simp only[dI];refine rt (P:=λz=>(⟨yc ((z•c).1 sO)⟩:gI)=z•⟨yc (c.1 sO)⟩) z
       (by rw[fl W c,fl W (⟨yc (c.1 sO)⟩:gI)];apply ls;exact eL yc)
       (λd b=>by apply ls;show yc (((G C d (w b))•c).1 sO)=xp (G C d (w b))*yc (c.1 sO);rw[pN,mS,eJ,eT,eJ,fv,tf];ring)
       (λi j p k=>by
         rw[fh,fh]
         exact(ls (S yc _ _)).trans (eE (·+·) p k)))
 suffices hV:D e F=h by rw[<-hV];exact ng sd F e
 refine U λn=>?_;rw[M n];apply ls;show yc (f (ua (gK g) ⟨n⟩))=yc (a ⟨ua (gK g) ⟨n⟩,⟨⟨n⟩,rfl⟩⟩);rw[<-R ⟨ua (gK g) ⟨n⟩,⟨⟨n⟩,rfl⟩⟩];rfl
section
variable {c:C}{b:c≠0}{M:r}[L M][I W M]
def oz(g:O W (gw c b) M):AK (gw c b) (gK M):=AN (λx=>⟨g x⟩) (λ_ _=>lp (S g _ _)) (λa x=>lp (by
  show g (a•x)=(G C a (w (1:E)))•g x;rw[<-g.map_smul];congr 1;rw[ny,eU,fd];rfl))
lemma mP(g:O W (gw c b) M)(a:Eo)(x:gw c b):oz g (a•x)=a•oz g x:=by obtain⟨a,rfl⟩:=bP a;apply lp;show g (w a•x)=(G C (1:E) (w a))•g x;rw[<-g.map_smul];congr 1;rw[ny,fc];rfl
end
lemma n3(c:C)(j:c≠0):∃(u1:O W zf (yX c j)) (φS:O W N3 zf),D u1 φS ∉ yI W N3 (yX c j):=by
 obtain⟨Q1S,i4,_,_,_,_,_,_,_,g3,t,a0,v1,h0,d2,u5⟩:=vo (A:=zf);obtain⟨Q2S,q0,_,_,_,_,_,_,_,g4,k,X,z0,h4,e0,t0⟩:=vo (A:=i4);obtain⟨Q3S,Ω4S,_,_,_,_,_,_,_,p5,y,e3,x4,p6,a3,s2⟩:=vo (A:=q0);obtain⟨Q1T,z1,_,_,_,_,_,_,_,hQ1T,Y,v,h2,j1,u0,b0⟩:=vo (A:=yX c j);obtain⟨Q2T,z2,_,_,_,_,_,_,_,hQ2T,a1,R,h6,e6,s1,d3⟩:=vo (A:=z1);obtain⟨Q3T,Ω4T,_,_,_,_,_,_,_,x3,b3,q1,h5,h3,q3,b1⟩:=vo (A:=z2);obtain⟨e1,u1,h01,h02⟩:=tE (A:=gI) (B:=gw c j) (KA:=zf) (KB:=yX c j) (gT.free W _) (xU gI) zf.subtype (U λx=>x.2:D (xU gI) zf.subtype=0)
  (wh c j) (q9 c j) (yX c j).subtype c4 (λq hq=>⟨⟨q,hq⟩,rfl⟩) (zy c j)
 obtain⟨e5,u2,h11,v0⟩:=tE (A:=zf) (B:=yX c j) g3 t a0 d2 Y h2 v j1 b0 u1;obtain⟨e2,u3,y4,x0⟩:=tE g4 k X e0 a1 h6 R e6 d3 u2;obtain⟨r0,u4,h31,x2⟩:=tE p5 y e3 a3 b3 h5 q1 h3 b1 u3;have _:∀n,cM W (ye n):=λn=>(rK n).zI;obtain⟨f0,hf0⟩:=cJ (xU gI) yo (s5 gI);obtain⟨g0,hg0⟩:=sx zf.subtype c4 (D f0 (dR 0)) λx=>
  ⟨(⟨f0 (dR 0 x),by show(D (xU gI) f0) (dR 0 x)=0;rw[hf0];exact ap qT x⟩:zf),rfl⟩
 obtain⟨f1,hf1⟩:=cJ t g0 v1;have P:D (D zf.subtype t) f1=D f0 (dR 0):=by rw[ao,hf1,hg0]
 have u:∀{A B a b:r} [L A] [I W A] [L B] [I W B]
   [L a] [I W a] [L b] [I W b] (n:NN)
   (i:O W B A) (hi:c8 i) (p:O W a B) (i':O W b a) (hi':c8 i')
   (hex:∀c,p c=0->∃d,i' d=c) (f:O W (ye n) A) (f':O W (ye (n+1)) a),
   D (D i p) f'=D f (dR n)->∃g:O W (ye (n+2)) b,D i' g=D f' (dR (n+1)):=
  λn i hi p i' hi' hex f f' h=>sx i' hi' (D f' (dR (n+1))) λx=>hex _<|hi<|by
   rw[eL];show(D (D i p) f') (dR (n+1) x)=0;rw[h];show f (D (yt uT n) (yt uT (n+1)) x)=0;rw[pF uT n];simp
 obtain⟨g1,hg1⟩:=u (B:=zf) 0 zf.subtype c4 t a0 h0 u5 f0 f1 P;obtain⟨f2,hf2⟩:=cJ k g1 z0;have F:D (D a0 k) f2=D f1 (dR 1):=by rw[ao,hf2,hg1]
 obtain⟨g2,hg2⟩:=u 1 a0 h0 k X h4 t0 f1 f2 F;obtain⟨f3,hf3⟩:=cJ y g2 x4;have z:D (D X y) f3=D f2 (dR 2):=by rw[ao,hf3,hg2]
 obtain⟨f4,K⟩:=u 2 X h4 y e3 p6 s2 f2 f3 z
 let x1:O W xu Ω4S:=ch (ac (dR 4)) f4 (by
  rintro _ ⟨e,rfl⟩;rw[aM];apply p6;rw[eL];show(D e3 f4) (dR 4 e)=0;rw[K];show f3 (D (yt uT 3) (yt uT 4) e)=0;rw[pF uT 3];simp)
 have s3:D u4 x1 ∉ yI W xu Ω4T:=by
  rintro⟨nW,αW,βW,z6⟩;let d1:=D (yX c j).subtype Y;obtain⟨y0,s0,hy0⟩:=pJ (gT.free W 1) hQ1T hQ2T x3 (gT.free W nW)
   d1 (D v a1) (D R b3) q1
   (U λx=>by show(yX c j).subtype ((D Y v) (a1 x))=0;rw[u0];simp)
   (U λx=>by show v ((D a1 R) (b3 x))=0;rw[s1];simp)
   (by rw[ao,q3,aq])
   (D e1 f0) (D e5 f1) (D e2 f2) (D r0 f3) (D u4 f4)
   (U λx=>by show(yX c j).subtype ((D Y e5) (f1 x))=_;rw[h11];show(D (yX c j).subtype u1) (t (f1 x))=_;rw[h02];show e1 ((D (D zf.subtype t) f1) x)=_;rw[P];rfl)
   (U λx=>by show v ((D a1 e2) (f2 x))=_;rw[y4];show(D v u2) (k (f2 x))=_;rw[v0];show e5 ((D (D a0 k) f2) x)=_;rw[F];rfl)
   (U λx=>by show R ((D b3 r0) (f3 x))=_;rw[h31];show(D R u3) (y (f3 x))=_;rw[x0];show e2 ((D (D X y) f3) x)=_;rw[z];rfl)
   (by rw[<-ao,x2,ao,K,<-ao])
   αW βW (by rw[<-ao,z6,ao];rfl)
  have q2:wh c j (wv.map (D e1 f0) (vS 0)).1=⟨sO⟩:=(by show(D (wh c j) e1) (f0 (vS 0).1)=_;rw[h01];show zy c j ((D (xU gI) f0) (vS 0).1)=_;rw[hf0];show zy c j (yo (G C eX (1:C)))=_;rw[uc];apply li;show(xp (G C fX (w fX))*1)•sO=sO;rw[tf,show yc fX=1 by show yc (xf 0 0)=1;rw[sh];rfl,fc,fc,fo]);have e4:(⟨sO⟩:gw c j)=yV vD•wh c j y0.1:=(by have h1:=o (λm:wv (ev 1->W)=>wh c j m.1) hy0;change wh c j (yV vD•y0.1)=wh c j ((wv.map (D e1 f0) (vS 0)).1-(wv.map d1 s0).1) at h1;rw[eJ,eO,q2,show wh c j (wv.map d1 s0).1=0 from (Y s0.1).2,fa] at h1;exact h1.symm);exact mo c j _ e4
 obtain⟨w5,h3'⟩:=og p5 e3 y a3 q1 h3 b3 h5 b1 u4 r0 u3 x2 h31 x1 s3;let φ3N:O W N1 q0:=w5;obtain⟨φ2',h2'⟩:=og (M:=N1) g4 X k e0 R e6 a1 h6 d3 u3 e2 u2 x0 y4 φ3N h3';let φ2N:O W N2 i4:=φ2';obtain⟨φ1',h1'⟩:=og (M:=N2) (ΩS':=zf) (ΩT':=yX c j) g3 a0 t d2 v j1 Y h2 b0 u2 e5 u1 v0 h11 φ2N h2';exact⟨u1,φ1',h1'⟩
lemma qw(c:C)(b:c≠0):∃(g:O W (gw c b) N3) (a:O W N3 zf),D a g ∉ yI W (gw c b) zf:=by
 obtain⟨q,a,p⟩:=n3 c b;obtain⟨g,m⟩:=mJ xN 1 (wh c b) (q9 c b) (D q a) p;have d:D a g ∉ yI W (gw c b) zf:=by rintro⟨x,f,z,t⟩;apply m;let e:O W (ev x->W) (ev 1->W):=D (yX c b).subtype (D q z);have n:(D (yX c b).subtype (D q a)) (g (wh c b (du 0 1)))=e (f ⟨1⟩):=(by have u:wh c b (du 0 1)=⟨1⟩:=(by show(1:W)•(⟨1⟩:gw c b)=⟨1⟩;exact fo _ _);rw[u];have y:=ap (t) ⟨1⟩;dsimp only[e,ab] at y ⊢;rw[<-y]);show ∑i:ev 1,xN.Au ((D (yX c b).subtype (D q a)) (g (wh c b (du i 1))) i)=0;rw[di 0 (λj _ A=>absurd (Fin.eq_zero j) A) (λh=>absurd (dj 0) h),n,(gT.free W x).AB (f ⟨1⟩),eV,df,eV];refine de λk _=>?_;rw[eJ,dz,fv,xN.At];have v:e (du k 1) 0*f ⟨1⟩ k=0:=(by have u:=ez (eJ f (e (du k 1) 0) ⟨1⟩) k;rw[show e (du k 1) 0•(⟨1⟩:gw c b)=0 from (q (z (du k 1))).2,eL] at u;exact u.symm);show xN.Au (e (du k 1) 0*f ⟨1⟩ k)=0;rw[v,eL]
 exact⟨g,a,d⟩
def mu(n:NN):gT Eo (gK (ev n->W)):=n0 (λ_ _=>rfl)
 {F:=n,AH:=⟨⟨gK.val,λ_ _=>rfl⟩,λ_ _=>rfl⟩,AI:=⟨⟨gK.mk,λ_ _=>rfl⟩,λ_ _=>rfl⟩,i:=λ_=>rfl}
lemma sr{M:r}[L M][I W M](a:gT Eo (gK M))(h:O W M gI)(z:gK M)(g:w sO•z=0):h z.1=0:=by
 have e:z.1=∑i:ev a.F,(G C (1:E) (a.AH z i))•(a.AI (du i 1)).1:=by have:=o ({toFun:=gK.val,map_zero':=rfl,map_add':=λ_ _=>rfl}:gK M →+ M) (a.AB z);rw[eV] at this;exact this
 rw[e,eV];refine de λi _=>?_;rw[eJ];have d:w sO*a.AH z i=0:=by have f:=ez (eJ a.AH (w sO) z) i;rw[g,eL] at f;exact f.symm
 have c:yc (bO (a.AH z i))=0:=by have b:bO (a.AH z i)*sO=0:=(by simpa[bV] using o bO d);rw[mS] at b;exact(f6.mp b).resolve_right m4
 apply ls;show xp (G C (1:E) (w (bO (a.AH z i))))*_=0;rw[tf,c,fz,fy]
lemma v6(b:O W (vy N3) gI)(a:gK (ev (tT N3)->W))(c:w sO•a=0):b (tQ N3 a.1)=0:=sr (mu _) (D b (tQ N3)) a c
lemma ws(a:O W N4 gI)(z:gK N4)(b:w sO•z=0):a z.1=0:=sr rQ a z b
lemma rp(c:C)(e:c≠0)(g:O W (gw c e) N3)(h:O W N3 zf)(d:D h g ∉ yI W (gw c e) zf):∃(B:O W (vy N3) gI) (b:O W (ev (tT (gw c e))->W) (ev (tT N3)->W)) (z:vy (gw c e)→ₗ[W]vy N3),(∀x,b (tS _ x)=tS N3 (g x))/\(∀v,z (tQ _ v)=tQ N3 (b v))/\(D B z) ∉ yI W (vy (gw c e)) gI:=by
 have f:cN W (ev (cP C gI)->W):=lQ xN.zT (gT.free W _);obtain⟨m,t⟩:=f.out (tS N3) (mX N3) (D zf.subtype h)
 let B:O W (vy N3) gI:=ch (ac (tS N3)) (D (xU gI) m) (by
  rintro _ ⟨y,rfl⟩;rw[aM];show xU gI (m (tS N3 y))=0;rw[t y];exact(h y).2)
 have i:cN W (ev (tT N3)->W):=lQ xN.zT (gT.free W _);obtain⟨b,A⟩:=i.out (tS (gw c e)) (mX _) (D (tS N3) g)
 let z:vy (gw c e)→ₗ[W]vy N3:=ch (ac (tS (gw c e))) (D (tQ N3) b) (by
   rintro _ ⟨x,rfl⟩;rw[aM];show tQ N3 (b (tS (gw c e) x))=0;rw[A x];exact(b6 _).mpr ⟨g x,rfl⟩)
 refine⟨B,b,z,A,λ_=>rfl,λn=>d<|?_⟩;rcases n with ⟨F,u,R,q⟩;have _:cM W (ev F->W):=(gT.free W F).zI;obtain⟨k,p⟩:=cJ (xU gI) R (s5 gI);let a:=D m b-D (D k u) (tQ (gw c e));have j:∀v,a v ∈ zf:=λv=>by rw[aM];show xU gI (m (b v)-k (u (tQ _ v)))=0;rw[eO];have M:=ap (p) (u (tQ _ v));have K:=ap (q) (tQ _ v);dsimp only[ab] at M K;rw[M,K];exact e9 _
 refine⟨tT (gw c e),tS _,a.codRestrict zf j,U λx=>c2 ?_⟩;show m (b (tS _ x))-k (u (tQ _ (tS _ x)))=(h (g x)).1;rw[A x];dsimp only[ab];rw[t (g x)];have P:tQ (gw c e) (tS (gw c e) x)=0:=(b6 _).mpr ⟨x,rfl⟩;rw[P,eL,eL,fa];rfl
lemma uo{c:C}{b:c≠0}(a:E)(x:gw c b):(G C a (w (1:E)))•x=a•x:=by rw[ny,eU,fd];rfl
lemma uJ{c:C}{b:c≠0}(a:Eo)(x:gw c b):(G C (1:E) a)•x=a•x:=by obtain⟨a,rfl⟩:=bP a;rw[ny,fc];rfl
def l2(c:C)(b:c≠0):gT Eo (gK (gw c b)):=(oA c b).ofEquiv
 (AO gK.mk gK.val (λ_=>rfl) (λ_=>rfl) (λ_ _=>rfl) (λa x=>lp (uJ a x).symm))
lemma mz(c:C)(b:c≠0)(g:O W (gw c b) N3)(P:(gZ.R (F₁:=gw c b) (F₂:=gK N3) (oz g) (mP g) (wT c b)).Y) :
  ∃b0:AK (um (gK (ev (tT (gw c b))->W))) (um (gK N3)),D b0 (i2 (tS (gw c b)))=i2 g:=by
 obtain⟨q,Y⟩:=nH (na (gK N3) rY).1
  ((g6 sf rY _).mp P)
 obtain⟨a0,_,_,_⟩:=oj (l2 c b)
 let k:N.Q 0:=(s7 0).symm (xV 0)
 let e:N.Q (-1):=(s7 (-1)).symm (xV 0)
 have F:(na (gK N3) rY)
   (kI (gZ.R (oz g) (mP g) (wT c b)) k) =
   ⟨ua (gK N3) ⟨g ⟨1⟩⟩,⟨⟨g ⟨1⟩⟩,rfl⟩⟩:=by
  apply c2;apply lp
  have n:xP c⁻¹ (fS b) (0+0) (N.A (e8 0).symm k)=k:=by have h:=rj c⁻¹ (fS b) 0;rw[gq,fo] at h;exact h
  show(G C (1:E) (w sO))•g (w ((D (D (un (xf 0 0)).subtype (aC (xM 0 0 0 rfl))) (s7 0).1) (xP c⁻¹ (fS b) (0+0) (N.A (e8 0).symm k)))•(⟨1⟩:gw c b))=(G C (1:E) (w sO))•g ⟨1⟩
  rw[n,show(D (D (un (xf 0 0)).subtype (aC (xM 0 0 0 rfl))) (s7 0).1) k=xf 0 0 from rfl,<-g.map_smul,<-g.map_smul];congr 1
  rw[uJ,uJ];apply li
  show 1*w1 c b (xf 0 0)*w1 c b sO=1*w1 c b sO
  rw[fc,fc,<-eT,mS,sh,if_pos ⟨rfl,rfl⟩,fo]
 have A:N.d (0-1) (N.A (by ring:(0:T)=(0-1)+1) k)=sO•e:=by apply(s7 (-1)).injective;show vA (xV 0)=sO•xV 0;funext t;apply c2;have a1:t=xM 0 0 0 rfl:=jB (by have:=t.2;omega) (by have:=t.2;omega) (by have:=t.2;omega);subst a1;show xf 0 0*sO=sO*xf 0 0;rw[mS,mU]
 have v:∀(y:um (gK (gw c b))) (x:gw c b),ua (gK (gw c b)) ⟨x⟩=y.1->y.1.1.1=(c*yc x.1)•sO:=λy x p=>by
  have h1:=o (λz:gK (gw c b)=>z.1.1) p.symm;change y.1.1.1=((G C (1:E) (w sO))•x).1 at h1
  rw[show((G C (1:E) (w sO))•x).1=x.1*w1 c b sO by
   rw[ny,fc],nt c b,fx,mS,fq] at h1
  exact h1
 let K:AK (um (gK (gw c b))) (N.Q (-1)):=
  AN (λy=>(c⁻¹*y.1.1.1.φ.f.f)•(sO•e)) (λB u=>by show(c⁻¹*(B.1.1.1.φ.f.f+u.1.1.1.φ.f.f))•_=_;rw[fg,fh]) (λa y=>by
    obtain⟨⟨x⟩,p⟩:=y.2;have M:=v y x p;have X:(a•y).1.1.1=(c*yc a*yc x.1)•sO:=(by show((G C a (w (1:E)))•y.1.1).1=_;rw[uo];show a*y.1.1.1=_;rw[M,fx,mS,fq];exact o (·•sO) (by ring));have a3:y.1.1.1.φ.f.f=c*yc x.1:=(by rw[M];simp[sO,l,fC]);have R:(a•y).1.1.1.φ.f.f=c*yc a*yc x.1:=(by rw[X];simp[sO,l,fC]);simp only[dI];rw[a3,R];have m:a•((c⁻¹*(c*yc x.1))•(sO•e))=(c⁻¹*(c*yc x.1))•(a•(sO•e)):=(by rw[<-eH E (c⁻¹*(c*yc x.1)),<-fp,<-dN,fp,eH]);rw[m,<-fp,mS,fu,fq]
    exact o (·•(sO•e)) (by field_simp))
 have j:D q K=i2 g:=U λy=>by
  obtain⟨⟨x⟩,p⟩:=y.2;have M:=v y x p;have i:c⁻¹*y.1.1.1.φ.f.f=yc x.1:=(by rw[show y.1.1.1.φ.f.f=c*yc x.1 by rw[M];simp[sO,l,fC],<-fe,fQ b,fc]);show q ((c⁻¹*y.1.1.1.φ.f.f)•(sO•e))=_
  rw[i,<-eH E (yc x.1),q.map_smul,show q (sO•e)=⟨ua (gK N3) ⟨g ⟨1⟩⟩,⟨⟨g ⟨1⟩⟩,rfl⟩⟩ by
    rw[<-F,<-A];exact(ap Y k).symm]
  apply c2;apply lp;show(G C (eG C E (yc x.1)) (1:Eo))•((G C (1:E) (w sO))•g ⟨1⟩)=g y.1.1;rw[<-p];show(G C (eG C E (yc x.1)) (1:Eo))•((G C (1:E) (w sO))•g ⟨1⟩)=g ((G C (1:E) (w sO))•x);rw[<-fp,bL,fd,fc,<-g.map_smul];congr 1;rw[ny,ny,<-dM,fw,fc,fc];apply li;rw[nt c b,fx,mS,fq,fq];exact o (·•sO) (by ring)
 obtain⟨a,hr⟩:=(lQ v8.zT (N.c (-1))).out _ a0 K
 exact⟨D q a,U λy=>by show q (a _)=_;rw[hr y];exact ap j y⟩
lemma mw(c:C)(j:c≠0):∃g:O W (gw c j) N3,¬(gZ.R (F₁:=gw c j) (F₂:=gK N3) (oz g) (mP g) (wT c j)).Y:=by
 obtain⟨g,b3,h⟩:=qw c j;refine⟨g,λY=>?_⟩;obtain⟨i,b,m,hG,b0,p⟩:=rp c j g b3 h;obtain⟨t,k⟩:=mz c j g Y;let iE:=i2 (tS (gw c j));let pE:=i2 (tQ (gw c j));let R:=i2 (tS N3);let B:=i2 (tQ N3);obtain⟨_,b1,_,P⟩:=oj (l2 c j);have _:cN E (um (gK (ev (tT N3)->W))):=lQ v8.zT (md _);obtain⟨M,a0⟩:=nQ pE (i2 b-D R t) λv hv=>by obtain⟨y,rfl⟩:=P v hv;show i2 b (iE y)-R ((D t iE) y)=0;rw[k,show i2 b (iE y)=R (i2 g y) from c2 (lp (hG y.1.1)),e9]
 have A:D B M=i2 m:=U λz=>by obtain⟨v,rfl⟩:=b1 z;show B ((D M pE) v)=_;rw[a0];show B (i2 b v-R (t v))=_;rw[eO,show B (R (t v))=0 from c2 (lp ((b6 _).mpr ⟨_,rfl⟩)),fa];exact c2 (lp (b0 v.1.1).symm)
 let f0:AK (gK (ev (tT N3)->W)) gJ:=
  AN (λe=>⟨(i (tQ N3 e.1)).1⟩) (λ_ _=>lx (by show(i (tQ N3 (_+_))).1=(i (tQ N3 _)).1+(i (tQ N3 _)).1;rw[S,S];rfl)) (λd e=>lx (by
    show(i (tQ N3 ((G C d (1:Eo))•e.1))).1=yc d*_
    rw[eJ,eJ];show xp (G C d (w (1:E)))*_=_;rw[tf,eU,fd]))
 have f:ad (ua (gK (ev (tT N3)->W)))<=ad f0:=λe X=>lx (o gI.val (v6 i e X));let u:AK (um (gK (ev (tT N3)->W))) gJ:=(ch (ad (ua _)) f0 f).comp
   (ua _).quotKerEquivRange.symm.1
 have _:cM E (um (gK (ev (tT N3)->W))):=(md _).zI;let F:AK E gJ:=AN (λa=>⟨yc a⟩) (λ_ _=>lx (S yc _ _)) (λd a=>lx (eT yc d a))
 obtain⟨aY,a3⟩:=cJ F u λ⟨q⟩=>⟨q•(1:E),lx (by
  show yc (q•(1:E))=q;rw[eJ,eU,fv,fd])⟩
 apply p;refine lI (D i m) (D aY M) λn=>?_;let sn:um (gK (vy (gw c j))):=⟨ua _ ⟨n⟩,⟨⟨n⟩,rfl⟩⟩;show i (m n)=⟨yc (aY (M sn))⟩;generalize hy:M sn=y;obtain⟨e,X⟩:=y.2;have K:(u y).1=(i (tQ N3 e.1)).1:=by have hq:(ua _).quotKerEquivRange.symm y=b9 e:=(ua _).quotKerEquivRange.injective (by rw[bd];exact c2 X.symm);show(ch _ f0 f ((ua _).quotKerEquivRange.symm y)).1=_;rw[hq];rfl
 apply ls;show(i (m n)).1=((D F aY) y).1;rw[o gJ.val (ap a3 y),K];have a1:B y=⟨ua (gK (vy N3)) ⟨m n⟩,⟨⟨m n⟩,rfl⟩⟩:=hy ▸ (ap A sn).trans (c2 (lp (m.map_smul _ n)));have x:w sO•(⟨tQ N3 e.1-m n⟩:gK (vy N3))=0:=by apply lp;show(G C (1:E) (w sO))•(tQ N3 e.1-m n)=0;rw[fr,<-(tQ N3).map_smul,show tQ N3 ((G C (1:E) (w sO))•e.1)=(B y).1.1 from o (λz:gK _=>tQ N3 z.1) X,a1];exact e9 _
 exact o gI.val (fA.mp (by rw[<-eO];exact ws i _ x)).symm
lemma ml{M:r}[L M][I W M][I C M][ep C W M](q:C)(y:um (gK M)):(q•y).1.1=q•y.1.1:=by rw[<-eH E q];show(G C (eG C E q) (1:Eo))•y.1.1=q•y.1.1;rw[dP,<-bt,fu,show(G C (1:E) (1:Eo):W)=1 from rfl,fo]
lemma nr{M:r}[L M][I E M]{k:T}{a:AK (N.Q k) M}(h:qH M k a):qH M k (-a):=
 let⟨β,hβ⟩:=h;⟨-β,by rw[aW,<-hβ]⟩
lemma lw{K a:r}[es K][et a][er K a]{b:gy K a}{k:T}{c d:gC b k}(h:∀n x,c.f n x=d.f n x):c=d:=by cases c;cases d;congr;funext n;exact U (h n)
def gZ.add{K a F:r}[es K][et a][er K a][L F][I a F][I (Mo a) F][eo a (Mo a) F]{b:gy K a}{k:T}(d c:gZ (F:=F) b k):gZ (F:=F) b k where
 f n:=d.f n+c.f n
 comm n:=by rw[aw,ax,d.comm n,c.comm n]
section
variable {F:r}[L F][I E F][I Eo F][eo E Eo F]
lemma i6{k:T}(b a:gZ (F:=F) N k) (x:N.Q k) :
  kI (b.add a) x=kI b x+kI a x:=
 S (cg _) _ _
lemma i1{k:T}(b a:gZ (F:=F) N k) (x:N.Q k) :
  kI (b.sub a) x=kI b x-kI a x:=
 eO (cg _) _ _
lemma iY[I C F][ep C E F]{k:T}(q:C)(a:gZ (F:=F) N k) (x:N.Q k) :
  kI (gZ.smul q a) x=q•kI a x:=
 aO (cg _) q _
end
lemma im{a F₁ F₂ P:r}[et a][L F₁][I a F₁][I (Mo a) F₁][eo a (Mo a) F₁][L F₂][I a F₂][I (Mo a) F₂][eo a (Mo a) F₂][L P][I a P](g:O a F₁ F₂)(e:∀b z,g (b•z)=b•g z)(c d:sM a F₁ P):sM.R g e (c-d)=sM.R g e c-sM.R g e d:=eO (sM.R g e) c d
section
variable {K a:r}[es K][et a][er K a]
def gC.zero(b:gy K a)(k:T):gC b k where
 f _:=0
 comm _:=by simp
lemma ig{b:gy K a}{k:T}{i m:gC b k}(j:i.Y)(h:m.Y):(i.sub m).Y:=by obtain⟨g,d⟩:=j;obtain⟨e,c⟩:=h;refine⟨λn=>g n-e n,λn=>?_⟩;show i.f n-m.f n=_;rw[d n,c n,ay,ay,az];abel
end
lemma ug(k:T)(a b:gC N k):x5 k (a.sub b)=x5 k a-x5 k b:=U λ_=>eO xI _ _
lemma tu(k:T)(q:C)(a:gC N k):x5 k (gC.smul q a)=q•x5 k a:=U λ_=>aO xI q _
lemma tF(k:T):x5 k (gC.zero N k)=0:=U λ_=>eL xI
lemma nj(c:C)(b:c≠0){k:T}(a:gC N k)(n:T)(t:sM E (gw c b) (N.Q (n+k))):uy c b n (iH (a.f n) t)=(vN c b a).f n (uy c b (n+k) t):=by
 conv_lhs=>rw[sM.AB (N.c (n+k)) t]
 conv_rhs=>rw[sM.AB (N.c (n+k)) t]
 simp only[eV,ia,pK,eJ];refine dd rfl λi _=>?_;show _•xP c b n (a.f n _)=_•xP c b n (a.f n (xP c⁻¹ (fS b) (n+k) (xP c b (n+k) _)));rw[sW]
lemma mh{c:C}{m:c≠0}{v:gZ (F:=gw c m) N 0}
  (hv:v.Y) {k:T} (a b:gC N k) :
  (q4 c m (yp v a b)).Y:=by
 obtain⟨e,A⟩:=(lO c m v).mp hv
 let h:=vN c m a
 have u:∀{p q g:T} (j:p=q) (z:p+1=g) (t:q+1=g)
   (z₁:N.Q (p+0)) (z₂:N.Q (q+0)),N.A (by rw[j]) z₁=z₂ ->
   N.A z (e p z₁)=N.A t (e q z₂):=by
  intro p q g j _ _ _ _ B;subst j;subst B;rfl
 refine⟨λn=>(h.f (n+1)).comp ((N.A (by ring:(n+k)+1=(n+1)+k)).1.comp
    (D (e (n+k)) (N.A (e7 (n+k)).symm).1)) -
   D (D (e n) (N.A (e7 n).symm).1) (b.f n),λn=>U λx=>?_⟩
 show uy c m n (iH (a.f n) (v.f (n+k) (N.A (e7 (n+k)).symm x))-v.f n (N.A (e7 n).symm (b.f n x)))=_
 rw[eO,nj]
 have z:=ap ((A (n+k))) (N.A (e7 (n+k)).symm x)
 have t:=ap ((A n)) (N.A (e7 n).symm (b.f n x))
 change h.f n ((q4 c m v).f (n+k) (N.A (e7 (n+k)).symm x)) -
  (q4 c m v).f n (N.A (e7 n).symm (b.f n x))=_
 rw[z,t]
 dsimp only[aj,ak,ab,bc]
 rw[S,eO,eO]
 have R:h.f n (N.d (n+k) (e (n+k) (N.A (e7 (n+k)).symm x)))=N.d n (h.f (n+1) (N.A (by ring:(n+k)+1=(n+1)+k) (e (n+k) (N.A (e7 (n+k)).symm x)))):=by have i:=ap ((h.comm n)) (N.A (by ring:(n+k)+1=(n+1)+k) (e (n+k) (N.A (e7 (n+k)).symm x)));dsimp only[ab,bc] at i;rw[N.M,N.h] at i;exact i.symm
 have P:h.f n (N.A (by ring:(n+k)-1+1=n+k)
   (e ((n+k)-1) (N.d ((n+k)-1+0) (N.A (by ring) (N.A (e7 (n+k)).symm x))))) =
   N.A (by ring:(n-1)+1=n)
    (h.f ((n-1)+1) (N.A (by ring:((n-1)+k)+1=((n-1)+1)+k)
     (e ((n-1)+k) (N.A (e7 ((n-1)+k)).symm (N.d (n-1+k) (N.A (by ring) x)))))):=by
  rw[h.zG (by ring:(n-1)+1=n),N.M,N.M]
  congr 1
  refine u (by ring) _ _ _ _ ?_
  rw[N.X (by ring:(n+k)-1+0=(n-1)+k+0),
   N.X (e7 ((n-1)+k)).symm,N.M,N.M]
 have M:N.A (by ring:(n-1)+1=n)
   (e (n-1) (N.d (n-1+0) (N.A (by ring) (N.A (e7 n).symm (b.f n x))))) =
   N.A (by ring:(n-1)+1=n)
    (e (n-1) (N.A (e7 (n-1)).symm (b.f (n-1) (N.d (n-1+k) (N.A (by ring) x))))):=by
  congr 2;rw[N.M]
  have K:N.d (n-1+0) (N.A (by ring:n=(n-1+0)+1) (b.f n x)) =
    N.A (e7 (n-1)).symm (N.d (n-1) (N.A (by ring:n=(n-1)+1) (b.f n x))):=by
   rw[N.X (e7 (n-1)).symm,N.M]
  rw[K];congr 1
  have y:=ap ((b.comm (n-1))) (N.A (by ring:n+k=((n-1)+1)+k) x)
  dsimp only[ab,bc] at y
  rw[N.M] at y
  rw[<-y];congr 1;rw[b.zG (by ring:n=(n-1)+1)]
 rw[R,P,M];abel
lemma l5{F₁ F₂:r}[L F₁][I E F₁][I Eo F₁][eo E Eo F₁][L F₂][I E F₂][I Eo F₂][eo E Eo F₂](c:gT Eo F₁)(b:gT Eo F₂)(g:AK F₁ F₂)(d:∀a z,g (a•z)=a•g z){k:T}(e:gZ (F:=F₁) N k) (x:N.Q k) :
  (na F₂ b (kI (gZ.R g d e) x)).1=g (na F₁ c (kI e x)).1:=
 (d (w sO) _).symm
lemma lK{F:r}[L F][I E F][I Eo F][eo E Eo F](zq:gT E F)(ze:gT Eo F){k:T}(a:gZ (F:=F) N k)
  (hcb:qH (um F) k (D (na F ze).1 (kI a))) :
  a.Y:=by
 rw[g6 zq ze]
 have b:=nH (na F ze).symm.1 hcb
 convert b using 1;ext x;simp
lemma yT:(2:C)≠0:=by norm_num
lemma y1:(3:C)≠0:=by norm_num
def yU:O W (gw 2 yT) N3:=cG (mw 2 yT)
lemma yi:¬(gZ.R (oz yU) (mP yU) (wT 2 yT)).Y:=cH (mw 2 yT)
def zs:O W (gw 3 y1) N3:=cG (mw 3 y1)
lemma yz:¬(gZ.R (oz zs) (mP zs) (wT 3 y1)).Y:=cH (mw 3 y1)
def y7:AK (N.Q 0) (um (gK N3)):=cG oD
lemma vO:¬qH _ 0 y7:=(cH oD).2.1
lemma vP:∀a:AK (N.Q 0) (um (gK N3)),tG _ 0 a->∃q:C,qH _ 0 (a-q•y7):=(cH oD).2.2
def zb:AK (N.Q 0) (um (gK N3)):=(na (gK N3) rY).1.comp
 (kI (gZ.R (oz yU) (mP yU) (wT 2 yT)))
def zp:AK (N.Q 0) (um (gK N3)):=(na (gK N3) rY).1.comp
 (kI (gZ.R (oz zs) (mP zs) (wT 3 y1)))
lemma w2:tG _ 0 zb:=by rw[tG,zb,ao,iD,aq]
lemma wV:tG _ 0 zp:=by rw[tG,zp,ao,iD,aq]
def y5:C:=cG (vP zb w2)
lemma ya:qH (um (gK N3)) 0 (zb-y5•y7):=cH (vP zb w2)
def yZ:C:=cG (vP zp wV)
lemma yw:qH (um (gK N3)) 0 (zp-yZ•y7):=cH (vP zp wV)
lemma wx:y5≠0:=λh=>yi (lK sf rY _ (by simpa[zb,h] using ya))
lemma wc:yZ≠0:=λh=>yz (lK sf rY _ (by simpa[zp,h] using yw))
abbrev zo:=ev (cP C N3)->W
abbrev yJ:=gw 2 yT × gw 3 y1 × zo
def zw:O W yJ N3:=AN (λt=>yU t.1-(y5*yZ⁻¹)•zs t.2.1+xU N3 t.2.2) (λa b=>by show yU (a.1+b.1)-(y5*yZ⁻¹)•zs (a.2.1+b.2.1)+xU N3 (a.2.2+b.2.2)=_;rw[S,S,S,fj];abel) (λz t=>by show yU (z•t.1)-(y5*yZ⁻¹)•zs (z•t.2.1)+xU N3 (z•t.2.2)=_;rw[eJ,eJ,eJ,fj,fr,ft];rfl)
lemma vi:c9 zw:=λy=>
 let⟨v,hv⟩:=s5 N3 y;⟨(0,0,v),by simp[zw,hv]⟩
abbrev F0:=ad zw
def xx:gT E (gK zo):=pX (λ_ _=>rfl)
 {F:=cP C N3,AH:=⟨⟨gK.val,λ_ _=>rfl⟩,λ_ _=>rfl⟩,AI:=⟨⟨gK.mk,λ_ _=>rfl⟩,λ_ _=>rfl⟩,i:=λ_=>rfl}
def x7:gT Eo (gK zo):=mu _
def vU:gT E (gK yJ):=((ob 2 yT).prod ((ob 3 y1).prod xx)).ofEquiv
 (AO (λp=>⟨(p.1,p.2.1,p.2.2.1)⟩) (λz=>(z.1.1,z.1.2.1,⟨z.1.2.2⟩)) (λ_=>rfl) (λ_=>rfl) (λ_ _=>rfl) (λa p=>lp (c5 (uo a p.1).symm (c5 (uo a p.2.1).symm rfl))))
def v7:gT Eo (gK yJ):=((oA 2 yT).prod ((oA 3 y1).prod x7)).ofEquiv
 (AO (λp=>⟨(p.1,p.2.1,p.2.2.1)⟩) (λz=>(z.1.1,z.1.2.1,⟨z.1.2.2⟩)) (λ_=>rfl) (λ_=>rfl) (λ_ _=>rfl) (λa p=>lp (c5 (uJ a p.1).symm (c5 (uJ a p.2.1).symm rfl))))
def yN:AK (gK yJ) (gK N3) where
 toFun z:=⟨zw z.1⟩;map_add' _ _:=lp (S zw _ _)
 map_smul' a z:=lp (zw.map_smul (G C a (1:Eo)) z.1)
def zc:gK yJ→ₗ[Eo]gK N3 where
 toFun z:=⟨zw z.1⟩;map_add' _ _:=lp (S zw _ _)
 map_smul' a z:=lp (zw.map_smul (G C (1:E) a) z.1)
lemma sG:∃a:AK (gK N3) (gK yJ),D yN a=ae:=
 have _:=sf.zI
 cJ yN ae (λy=>let⟨t,ht⟩:=vi y.1;⟨⟨t⟩,lp ht⟩)
lemma sF:∃a:gK N3→ₗ[Eo]gK yJ,D zc a=ae:=
 have _:=rY.zI
 cJ zc ae (λy=>let⟨t,ht⟩:=vi y.1;⟨⟨t⟩,lp ht⟩)
def xL:AK (gK N3) (gK yJ):=cG sG
def xR:gK N3→ₗ[Eo]gK yJ:=cG sF
lemma sX(y:gK N3):zw (xR y).1=y.1:=o gK.val (ap (cH sF) y)
def oF{R:r}[et R][I R (gK yJ)][I R (gK N3)][I R (gK F0)](i:gT R (gK yJ))(b:gK yJ→ₗ[R]gK N3)(c:gK N3→ₗ[R]gK yJ)(g:∀z,(b z).1=zw z.1)(h:D b c=ae)(f:∀(a:R) (x:gK F0),((a•x).1.1)=(a•(⟨x.1.1⟩:gK yJ)).1):gT R (gK F0):=i5 i
 (AN (λx=>⟨x.1.1⟩) (λ_ _=>rfl) (λa x=>lp (f a x)))
 (AN (λz=>⟨⟨(z-c (b z)).1,by
   show zw (z.1-(c (b z)).1)=0;rw[eO,<-g,<-g,show b (c (b z))=b z from ap h _,e9]⟩⟩) (λd e=>lp (c2 (o gK.val (by
   show(d+e)-c (b (d+e))=(d-c (b d))+(e-c (b e));rw[S,S];abel)))) (λa z=>lp (c2 (by
   rw[f];exact o gK.val (by
    show a•z-c (b (a•z))=a•(z-c (b z));rw[eJ,eJ,fr])))))
 (λx=>lp (c2 (by
  show x.1.1-(c (b ⟨x.1.1⟩)).1=x.1.1;rw[show b ⟨x.1.1⟩=0 from lp ((g _).trans x.1.2),eL];exact fa _)))
def xA:gT E (gK F0):=oF vU yN xL (λ_=>rfl) (cH sG) (λ_ _=>rfl)
def xz:gT Eo (gK F0):=oF v7 zc xR (λ_=>rfl) (cH sF) (λ_ _=>rfl)
def yS:AK (um (gK F0)) (um (gK yJ)):=i2 F0.subtype
def zt:AK (um (gK yJ)) (um (gK N3)):=i2 zw
lemma x8:c8 yS:=λ_ _ h=>c2 (lp (c2 (o (λz=>z.1.1) h)))
lemma yd:c9 zt:=λ⟨_,⟨⟨y⟩,rfl⟩⟩=>
 let⟨t,ht⟩:=vi y
 ⟨⟨ua (gK yJ) ⟨t⟩,⟨⟨t⟩,rfl⟩⟩,c2 (lp (by
  show zw ((G C (1:E) (w sO))•t)=(G C (1:E) (w sO))•y;rw[zw.map_smul,ht]))⟩
lemma xT:D zt yS=0:=U λx=>c2 (lp x.1.1.2)
lemma xr:∀b,zt b=0->∃a,yS a=b:=λb h=>by
 obtain⟨z,f⟩:=b.2
 let g:gK F0:=⟨⟨(z-xR (zc z)).1,by
  show zw (z.1-(xR ⟨zw z.1⟩).1)=0;rw[eO,sX ⟨zw z.1⟩,e9]⟩⟩
 refine⟨⟨ua (gK F0) g,⟨g,rfl⟩⟩,c2 (lp ?_)⟩;rw[<-f];show(G C (1:E) (w sO))•(z.1-(xR ⟨zw z.1⟩).1)=(G C (1:E) (w sO))•z.1
 have e:(w sO•(⟨zw z.1⟩:gK N3))=0:=lp (by
  have d:zw b.1.1=0:=o (λu:um (gK N3)=>u.1.1) h;rw[<-f] at d;change zw ((G C (1:E) (w sO))•z.1)=0 at d;rw[zw.map_smul] at d;exact d)
 have c:(G C (1:E) (w sO))•(xR ⟨zw z.1⟩).1=0:=by have d:=o gK.val (xR.map_smul (w sO) ⟨zw z.1⟩);rw[e,eL] at d;exact d.symm
 rw[fr,c,fa]
def zk:AK (gK yJ) (gw 2 yT) where
 toFun z:=z.1.1;map_add' _ _:=rfl;map_smul' a z:=uo a z.1.1
lemma wN(a:Eo)(z:gK yJ):zk (a•z)=a•zk z:=uJ a z.1.1
def y6:AK (gK yJ) (gw 3 y1) where
 toFun z:=z.1.2.1;map_add' _ _:=rfl;map_smul' a z:=uo a z.1.2.1
lemma wR(a:Eo)(z:gK yJ):y6 (a•z)=a•y6 z:=uJ a z.1.2.1
def y3:AK (gK yJ) (gK zo) where
 toFun z:=⟨z.1.2.2⟩;map_add' _ _:=rfl;map_smul' _ _:=rfl
def yh:AK (gw 2 yT) (gK yJ):=AN (λx=>⟨(x,0,0)⟩) (λ_ _=>lp (c5 rfl (c5 (e7 0).symm (e7 0).symm))) (λa x=>lp (c5 (uo a x).symm (c5 (fk _).symm (fk _).symm)))
lemma wa(a:Eo)(x:gw 2 yT):yh (a•x)=a•yh x:=lp (c5 (uJ a x).symm (c5 (fk _).symm (fk _).symm))
def yj:AK (gw 3 y1) (gK yJ):=AN (λx=>⟨(0,x,0)⟩) (λ_ _=>lp (c5 (e7 0).symm (c5 rfl (e7 0).symm))) (λa x=>lp (c5 (fk _).symm (c5 (uo a x).symm (fk _).symm)))
lemma wg(a:Eo)(x:gw 3 y1):yj (a•x)=a•yj x:=lp (c5 (fk _).symm (c5 (uJ a x).symm (fk _).symm))
def yq:gZ (F:=gK yJ) N 0:=(gZ.R yh wa (wT 2 yT)).add (gZ.R yj wg (wT 3 y1))
def yg:AK (N.Q 0) (um (gK yJ)):=D (na (gK yJ) v7).1 (kI yq)
lemma we:tG _ 0 yg:=by rw[tG,yg,ao,iD,aq]
lemma uU(x:N.Q 0):(yg x).1=yh (na (gw 2 yT) (oA 2 yT) (kI (wT 2 yT) x)).1+yj (na (gw 3 y1) (oA 3 y1) (kI (wT 3 y1) x)).1:=by show(na (gK yJ) v7 (kI yq x)).1=_;rw[yq,i6,S,cl,l5 (oA 2 yT) v7 yh wa (wT 2 yT) x,l5 (oA 3 y1) v7 yj wg (wT 3 y1) x]
lemma t8:qH (um (gK N3)) 0 (D zt yg):=by
 have f:D zt yg=zb-(y5*yZ⁻¹)•zp:=U λx=>c2 (lp<|by
  show zw (yg x).1.1=(zb x).1.1-((y5*yZ⁻¹)•zp x).1.1;rw[ml,uU x];have e:=o gK.val (l5 (oA 2 yT) rY (oz yU) (mP yU) (wT 2 yT) x);have d:=o gK.val (l5 (oA 3 y1) rY (oz zs) (mP zs) (wT 3 y1) x);show zw (yh _+yj _).1=(na (gK N3) rY _).1.1-(y5*yZ⁻¹)•(na (gK N3) rY _).1.1;rw[e,d];show yU (_+0)-(y5*yZ⁻¹)•zs (0+_)+xU N3 (0+0)=_;simp;rfl)
 rw[f];have d:qH (um (gK N3)) 0 ((y5*yZ⁻¹)•(zp-yZ•y7)):=by obtain⟨b,a⟩:=yw;exact⟨(y5*yZ⁻¹)•b,by rw[aB,<-a]⟩
 have c:zb-(y5*yZ⁻¹)•zp=(zb-y5•y7)-(y5*yZ⁻¹)•(zp-yZ•y7):=by rw[fr,fq,fe,fQ wc,fd];abel
 rw[c];exact np ya d
lemma tx:∃a:AK (N.Q 0) (um (gK F0)),tG _ 0 a/\qH _ 0 (yg-D yS a):=ot yS x8 zt xr yd 0 yg we t8
def zr:AK (N.Q 0) (um (gK F0)):=cG tx
lemma wH:tG _ 0 zr:=(cH tx).1
lemma uf:qH _ 0 (yg-D yS zr):=(cH tx).2
lemma tw:∃a:gZ (F:=gK F0) N 0,kI a=D (na (gK F0) xz).symm.1 zr:=iO xA xz (D (na (gK F0) xz).symm.1 zr)
 (by rw[tG,ao,wH,aq])
def yY:gZ (F:=gK F0) N 0:=cG tw
lemma x9:kI yY=D (na (gK F0) xz).symm.1 zr:=cH tw
abbrev xg:=gK (F0 × N6)
def iI{R M b:r}[et R][L M][L b][I R (gK M)][I R (gK b)][I R (gK (M × b))](d:∀(a:R) (p:gK (M × b)),(⟨(a•p).1.1⟩:gK M)=a•⟨p.1.1⟩)(c:∀(a:R) (p:gK (M × b)),(⟨(a•p).1.2⟩:gK b)=a•⟨p.1.2⟩)(f:gT R (gK M))(e:gT R (gK b)):gT R (gK (M × b)):=(f.prod e).ofEquiv
 (AO (λp=>⟨(p.1.1,p.2.1)⟩) (λx=>(⟨x.1.1⟩,⟨x.1.2⟩)) (λ_=>rfl) (λ_=>rfl) (λ_ _=>rfl) (λa p=>lp (c5 (o gK.val (d a ⟨(p.1.1,p.2.1)⟩)).symm (o gK.val (c a ⟨(p.1.1,p.2.1)⟩)).symm)))
def zq:gT E xg:=iI (λ_ _=>rfl) (λ_ _=>rfl) xA su
def ze:gT Eo xg:=iI (λ_ _=>rfl) (λ_ _=>rfl) xz sC
def yF:AK (gK F0) xg:=AN (λx=>⟨(x.1,0)⟩) (λ_ _=>lp (c5 rfl (e7 0).symm)) (λ_ _=>lp (c5 rfl (fk _).symm))
lemma u9(a:Eo)(x:gK F0):yF (a•x)=a•yF x:=lp (c5 rfl (fk _).symm)
def yl:AK (gK N6) xg:=AN (λx=>⟨(0,x.1)⟩) (λ_ _=>lp (c5 (e7 0).symm rfl)) (λ_ _=>lp (c5 (fk _).symm rfl))
lemma vd(a:Eo)(x:gK N6):yl (a•x)=a•yl x:=lp (c5 (fk _).symm rfl)
def yf:AK xg (gK F0) where
 toFun z:=⟨z.1.1⟩;map_add' _ _:=rfl;map_smul' _ _:=rfl
lemma vw(a:Eo)(z:xg):yf (a•z)=a•yf z:=rfl
def ym:AK xg (gK N6) where
 toFun z:=⟨z.1.2⟩;map_add' _ _:=rfl;map_smul' _ _:=rfl
lemma vc(a:Eo)(z:xg):ym (a•z)=a•ym z:=rfl
def uF:gZ (F:=xg) N 0:=gZ.R yF u9 yY
def y9:AK xg (gw 2 yT) where
 toFun z:=z.1.1.1.1;map_add' _ _:=rfl;map_smul' a z:=uo a z.1.1.1.1
lemma wy(a:Eo)(z:xg):y9 (a•z)=a•y9 z:=uJ a z.1.1.1.1
def zn:AK xg (gw 3 y1) where
 toFun z:=z.1.1.1.2.1;map_add' _ _:=rfl;map_smul' a z:=uo a z.1.1.1.2.1
lemma v9(a:Eo)(z:xg):zn (a•z)=a•zn z:=uJ a z.1.1.1.2.1
lemma us{c:C}{e:c≠0}(j:AK xg (gw c e))(g:∀(b:Eo) (z:xg),j (b•z)=b•j z)(d:AK (gK yJ) (gw c e))(n:∀(b:Eo) (z:gK yJ),d (b•z)=b•d z)(h:∀z:gK F0,j (yF z)=d ⟨z.1.1⟩)(f:∀x:N.Q 0,d (yg x).1=(na (gw c e) (oA c e) (kI (wT c e) x)).1):((gZ.R j g uF).sub (wT c e)).Y:=by
 refine lK (ob c e) (oA c e) _ ?_;let k:AK (um (gK yJ)) (um (gw c e)):=AN (λy=>⟨d y.1,let⟨z,hz⟩:=y.2;⟨d z,by show w sO•d z=d y.1;rw[<-n];exact o d hz⟩⟩) (λ_ _=>c2 (S d _ _)) (λa _=>c2 (eJ d a _))
 have p:=nH k uf;have q:(na (gw c e) (oA c e)).1.comp
   (kI ((gZ.R j g uF).sub (wT c e)))=-(D k (yg-D yS zr)):=by
  refine U λx=>c2<|by
   have i:=o (na (gK F0) xz) (ap (x9) x);rw[ab,bc,bd] at i;have m:(na (gw c e) (oA c e) (kI (gZ.R j g uF) x)).1=d (yS (zr x)).1:=(by rw[l5 ze (oA c e) j g uF x,uF,l5 xz ze yF u9 yY x,i];exact h _);dsimp only[ab,aX,ak,bc];rw[i1,eO,cm,cn,show(k (yg x-yS (zr x))).1=d (yg x).1-d (yS (zr x)).1 from eO d _ _,m,f x];abel
 rw[q];exact nr p
lemma w3:((gZ.R y9 wy uF).sub (wT 2 yT)).Y:=us y9 wy zk wN (λ_=>rfl) (λx=>by rw[uU x,S];exact e7 _)
lemma wD:((gZ.R zn v9 uF).sub (wT 3 y1)).Y:=us zn v9 y6 wR (λ_=>rfl) (λx=>by rw[uU x,S];exact e8 _)
lemma u8{c:C}{g:c≠0}(h:AK xg (gw c g))(e:∀d z,h (d•z)=d•h z)(m:((gZ.R h e uF).sub (wT c g)).Y){k:T}(a b:gC N k):((q4 c g (gZ.R h e (yp uF a b))).sub ((vN c g a).sub b)).Y:=by
 have j:(q4 c g (gZ.R h e (yp uF a b))).sub ((vN c g a).sub b)=q4 c g (yp ((gZ.R h e uF).sub (wT c g)) a b):=by rw[<-nF c g a b];apply lw;intro n x;dsimp only[gC.sub,q4,gZ.R,yp,gZ.sub,ab,ak,bc];rw[<-eO];congr 1;have i:=ap ((h9 h e (a.f n))) (uF.f (n+k) (N.A (e7 (n+k)).symm x));dsimp only[ab] at i;rw[im,eO,i];abel
 rw[j];exact mh m a b
lemma qG{c:C}{h:c≠0}(g:AK xg (gw c h))(e:∀a z,g (a•z)=a•g z){k:T}(d b:gZ (F:=xg) N k) :
  x5 k (q4 c h (gZ.R g e (d.sub b)))=x5 k (q4 c h (gZ.R g e d)) -
   x5 k (q4 c h (gZ.R g e b)):=
 U λx=>by show xI (uy c h 0 (sM.R g e (d.f 0 _-b.f 0 _)))=_;rw[im,eO,eO];rfl
lemma tv(k:T)(f:gZ (F:=xg) N k)
  (h1:(gZ.R y9 wy f).Y) (h2:(gZ.R zn v9 f).Y) :
  qH (um (gK yJ)) k
   (D yS (D (na (gK F0) xz).1 (kI (gZ.R yf vw f)))):=by
 obtain⟨c,p⟩:=nH (na (gw 2 yT) (oA 2 yT)).1
  ((g6 (ob 2 yT) (oA 2 yT) _).mp h1)
 obtain⟨d,n⟩:=nH (na (gw 3 y1) (oA 3 y1)).1
  ((g6 (ob 3 y1) (oA 3 y1) _).mp h2)
 obtain⟨g,m⟩:=mc (md (cP C N3)) k
  (D (na (gK zo) x7).1 (kI (gZ.R (D y3 (D (lb F0.subtype) yf)) (λ_ _=>rfl) f)))
  (by rw[tG,ao,iD,aq])
 refine⟨AN (λx=>⟨⟨((c x).1,(d x).1,(g x).1.1)⟩,
     let⟨z1,hz1⟩:=(c x).2;let⟨z2,hz2⟩:=(d x).2;let⟨zQ,hzQ⟩:=(g x).2
     ⟨⟨(z1,z2,zQ.1)⟩,lp (c5 ((uJ _ z1).trans hz1) (c5 ((uJ _ z2).trans hz2) (o gK.val hzQ)))⟩⟩) (λe b=>c2 (lp (c5 (o c3 (S c e b)) (c5 (o c3 (S d e b)) (o (λz=>z.1.1) (S g e b)))))) (λa x=>c2 (lp (c5 ((o c3 (eJ c a x)).trans (uo a (c x).1).symm) (c5 ((o c3 (eJ d a x)).trans (uo a (d x).1).symm) (o (λz=>z.1.1) (eJ g a x)))))),
  U λx=>c2 (lp<|by
   have h:=o c3 (ap p x);have j:=o c3 (ap n x);have i:=o (λz=>z.1.1) (ap m x);dsimp only[ab,bc] at h j i;rw[l5 ze (oA 2 yT) y9 wy f x] at h;rw[l5 ze (oA 3 y1) zn v9 f x] at j;rw[l5 ze x7 (D y3 (D (lb F0.subtype) yf)) (λ_ _=>rfl) f x] at i;show(na (gK F0) xz (kI (gZ.R yf vw f) x)).1.1.1=_;rw[o gK.val (l5 ze xz yf vw f x)];exact c5 h (c5 j i))⟩
lemma vz(k:T)(hk:k>=-1)(v:gZ (F:=xg) N k)
  (X:(gZ.R y9 wy v).Y) (h2:(gZ.R zn v9 v).Y) :
  qH (um (gK F0)) k
   (D (na (gK F0) xz).1 (kI (gZ.R yf vw v))):=by
 let z:=D (na (gK F0) xz).1 (kI (gZ.R yf vw v))
 obtain⟨u,e,i,P,M⟩:=nq yS zt xT (k-1)
  (D z (N.A (by ring:(k-1)+1=k)).1)
  (by convert m1 (by ring:(k-1)+1=k) _ (tv k v X h2) using 1;exact(ao _ _ _).symm)
 have b:∀{m:T} (δ:AK (N.Q m) (um (gK N3))),qH _ m δ->∃j:AK (N.Q m) (um (gK yJ)),tG _ m j/\(D zt j)=δ:=λ{m} δ ⟨a0,A⟩=>by
  have _:=(N.c (m-1)).zI;obtain⟨y,B⟩:=cJ zt a0 yd
  exact⟨D y (D (N.d (m-1)) (N.A (by ring:m=(m-1)+1)).1),
   ma ⟨y,rfl⟩,by rw[A,<-ao,B]⟩
 have f:∃j:AK (N.Q (k-1)) (um (gK yJ)),tG _ (k-1) j/\(D zt j)=u:=by
  by_cases b0:k=1
  .
   subst b0;obtain⟨q,hq⟩:=vP u i;let c:=D (na (gK yJ) v7).1 (kI (gZ.R yh wa (wT 2 yT)))
   have h:D zt c=zb:=U λx=>c2 (lp<|by
    show zw (na (gK yJ) v7 (kI (gZ.R yh wa (wT 2 yT)) x)).1.1=(zb x).1.1;dsimp only[zb,ab,bc];rw[o gK.val (l5 (oA 2 yT) v7 yh wa (wT 2 yT) x),o gK.val (l5 (oA 2 yT) rY (oz yU) (mP yU) (wT 2 yT) x)];show yU _-(y5*yZ⁻¹)•zs 0+xU N3 0=yU _;simp;rfl)
   let g:AK (N.Q 0) (um (gK N3)):=u
   obtain⟨t,n,p⟩:=b (g-(q*y5⁻¹)•D zt c) (by
    rw[h,show g-(q*y5⁻¹)•zb=(g-q•y7)-(q*y5⁻¹)•(zb-y5•y7) by
     rw[fr,fq,fe,fQ wx,fd];abel]
    obtain⟨a3,K⟩:=ya;exact np hq ⟨(q*y5⁻¹)•a3,by rw[aB,<-K]⟩)
   refine⟨(q*y5⁻¹)•c+t,?_,by show D zt ((q*y5⁻¹)•c+t)=g;rw[aw,aA,p];abel⟩;show(D ((q*y5⁻¹)•c+t) (N.d 0))=0
   rw[ax,aB,show tG _ 0 c by rw[tG,ao,iD,aq],
    n,fk,e7]
  . exact b u (pe (k-1) (by omega) (by omega) u i)
 obtain⟨j,Y,R⟩:=f
 have _:=(N.c (k-1)).zI
 obtain⟨η,a1⟩:=cJ (aL yS)
  ((e-j).codRestrict (ac yS) λx=>xr _<|by
   rw[ak,eO,show zt (e x)=u x from ap P x,show zt (j x)=u x from ap R x,e9]) (λ⟨_,a,ha⟩=>⟨a,c2 ha⟩)
 refine⟨η,U λx=>x8 ?_⟩
 have X:=ap M (N.A (by ring:k=(k-1)+1) x)
 have h2:=o c3 (ap a1 (N.d (k-1) (N.A (by ring:k=(k-1)+1) x)))
 have h3:=ap Y (N.A (by ring:k=(k-1)+1) x)
 dsimp only[ab,ak,bc,al] at X h2 h3 ⊢
 rw[N.M,N.h] at X
 exact X.trans (by rw[<-fa (e _),<-h3];exact h2.symm)
lemma wq(k:T)(m:k>=-1)(e:gZ (F:=xg) N k)
  (h1:(gZ.R y9 wy e).Y) (h2:(gZ.R zn v9 e).Y) :
  e.Y:=by
 refine lK zq ze e ?_
 obtain⟨b,j⟩:=vz k m e h1 h2
 obtain⟨c,i⟩:=pd k (by omega) (by omega)
  (D (na (gK N6) sC).1 (kI (gZ.R ym vc e)))
  (by rw[tG,ao,iD,aq])
 refine⟨AN (λx=>⟨⟨((b x).1.1,(c x).1.1)⟩,
     let⟨zF,hzF⟩:=(b x).2;let⟨z6,hz6⟩:=(c x).2
     ⟨⟨(zF.1,z6.1)⟩,lp (c5 (o gK.val hzF) (o gK.val hz6))⟩⟩) (λf d=>c2 (lp (c5 (o (λz=>z.1.1) (S b f d)) (o (λz=>z.1.1) (S c f d))))) (λa x=>c2 (lp (c5 (o (λz=>z.1.1) (eJ b a x)) (o (λz=>z.1.1) (eJ c a x))))),
  U λx=>c2 (lp<|by
   have h:=o (λz=>z.1.1) (ap j x);have g:=o (λz=>z.1.1) (ap i x);dsimp only[ab,bc] at h g;rw[o gK.val (l5 ze xz yf vw e x)] at h;rw[o gK.val (l5 ze sC ym vc e x)] at g;exact c5 h g)⟩
lemma mG{c:C}{b:c≠0}(e:AK xg (gw c b))(d:∀a z,e (a•z)=a•e z)(g:O W (gw c b) N3)(q:C)(i:gZ (F:=xg) N 0)
  (hq:((q4 c b (gZ.R e d i)).sub (gC.smul q (gC.id N))).Y) :
  qH (um (gK N3)) 0
   (D (na (gK N3) rY).1 (kI (gZ.R (oz g) (mP g) (gZ.R e d i)))-q•(D (na (gK N3) rY).1 (kI (gZ.R (oz g) (mP g) (wT c b))))):=by
 have k:((gZ.R e d i).sub (gZ.smul q (wT c b))).Y:=by rw[lO];have j:q4 c b ((gZ.R e d i).sub (gZ.smul q (wT c b)))=(q4 c b (gZ.R e d i)).sub (gC.smul q (gC.id N)):=(by apply lw;intro n x;show uy c b n ((gZ.R e d i).f n x-q•(wT c b).f n x)=uy c b n ((gZ.R e d i).f n x)-q•N.A (e7 n) x;rw[eO,show uy c b n (q•(wT c b).f n x)=q•uy c b n ((wT c b).f n x) from aO (uy c b n).1 q _];congr 2;exact bd _ _);rw[j];exact hq
 have h:=nH (na (gK N3) rY).1
  ((g6 sf rY _).mp (hZ (oz g) (mP g) k))
 convert h using 1;refine U λx=>c2 (lp<|by
  dsimp only[ak,am,ab,bc];show(na (gK N3) rY _).1.1-(q•na (gK N3) rY _).1.1=(na (gK N3) rY _).1.1;rw[ml,o gK.val (l5 (oA c b) rY (oz g) (mP g) _ x),o gK.val (l5 (oA c b) rY (oz g) (mP g) _ x),o gK.val (l5 (oA c b) rY (oz g) (mP g) _ x),i1,iY,eO,show na (gw c b) (oA c b) (q•kI (wT c b) x)=q•na (gw c b) (oA c b) (kI (wT c b) x) from aO (na (gw c b) (oA c b)).1 q _];show g _-q•g _=g ((_-q•_:um (gw c b)).1);have m:(q•na (gw c b) (oA c b) (kI (wT c b) x)).1=q•(na (gw c b) (oA c b) (kI (wT c b) x)).1:=(by rw[<-eH E q];show(eG C E q)•_=_;rw[dP,fu,fo]);show g _-q•g _=g ((na (gw c b) (oA c b) (kI (gZ.R e d i) x)).1-(q•na (gw c b) (oA c b) (kI (wT c b) x)).1);rw[m,eO,aO])
lemma wm(a:gZ (F:=xg) N 0) (q q':C)
  (hq:((q4 2 yT (gZ.R y9 wy a)).sub (gC.smul q (gC.id N))).Y)
  (hq':((q4 3 y1 (gZ.R zn v9 a)).sub (gC.smul q' (gC.id N))).Y) :
  q'=q:=by
 have e:=mG y9 wy yU q a hq
 have d:=mG zn v9 zs q' a hq'
 have c:qH (um (gK N3)) 0
   (D (i2 (xU N3)) (D (na (gK zo) x7).1 (kI (gZ.R (D y3 (D (lb F0.subtype) yf)) (λ_ _=>rfl) a)))):=
  nH _ (mc (md (cP C N3)) 0 _
   (by rw[tG,ao,iD,aq]))
 let b:=(na (gK N3) rY).1.comp
  (kI (gZ.R (oz yU) (mP yU) (gZ.R y9 wy a)))
 let T2:=(na (gK N3) rY).1.comp
  (kI (gZ.R (oz zs) (mP zs) (gZ.R zn v9 a)))
 let j:=(i2 (xU N3)).comp
  (D (na (gK zo) x7).1 (kI (gZ.R (D y3 (D (lb F0.subtype) yf)) (λ_ _=>rfl) a)))
 change qH (um (gK N3)) 0 (b-q•zb) at e
 change qH (um (gK N3)) 0 (T2-q'•zp) at d
 change qH (um (gK N3)) 0 j at c
 have h:b-(y5*yZ⁻¹)•T2+j=0:=U λx=>c2 (lp<|by
  show(b x).1.1-((y5*yZ⁻¹)•T2 x).1.1+(j x).1.1=0;rw[ml];have R:=o gK.val (l5 (oA 2 yT) rY (oz yU) (mP yU) (gZ.R y9 wy a) x);have A:=l5 ze (oA 2 yT) y9 wy a x;have M:=o gK.val (l5 (oA 3 y1) rY (oz zs) (mP zs) (gZ.R zn v9 a) x);have v:=l5 ze (oA 3 y1) zn v9 a x;have X:=l5 ze x7 (D y3 (D (lb F0.subtype) yf)) (λ_ _=>rfl) a x;show(b x).1.1-(y5*yZ⁻¹)•(T2 x).1.1+xU N3 _=0;dsimp only[b,T2,ab,bc];rw[R,A,M,v,X];exact(na xg ze (kI a x)).1.1.1.2)
 have k:qH (um (gK N3)) 0 (((q-q')*y5)•y7):=by
  obtain⟨Y,n⟩:=d;obtain⟨z,f⟩:=ya;obtain⟨u,i⟩:=yw;have B:qH (um (gK N3)) 0 (q•(zb-y5•y7)):=⟨q•z,by rw[aB,<-f]⟩;have P:qH (um (gK N3)) 0 ((y5*yZ⁻¹*q')•(zp-yZ•y7)):=⟨(y5*yZ⁻¹*q')•u,by rw[aB,<-i]⟩;have m:qH (um (gK N3)) 0 ((y5*yZ⁻¹)•(T2-q'•zp)):=⟨(y5*yZ⁻¹)•Y,by rw[aB,<-n]⟩;have g:=np (nO (nO e B) c) (nO m P);have a0:-(b-q•zb+q•(zb-y5•y7)+j-((y5*yZ⁻¹)•(T2-q'•zp)+(y5*yZ⁻¹*q')•(zp-yZ•y7)))=((q-q')*y5)•y7:=by
   simp only[fr,fq];have p:y5*yZ⁻¹*q'*yZ=q'*y5:=(by field_simp[wc]);rw[p]
   calc
    -(b-q•zb+(q•zb-(q*y5)•y7)+j-((y5*yZ⁻¹)•T2-(y5*yZ⁻¹*q')•zp+((y5*yZ⁻¹*q')•zp-(q'*y5)•y7)))=-(b-(y5*yZ⁻¹)•T2+j)+(q*y5)•y7-(q'*y5)•y7:=by abel
    _=((q-q')*y5)•y7:=by rw[h,fF,e8,gi];exact U λx=>(fs (q*y5) (q'*y5) (y7 x)).symm
  rw[<-a0];exact nr g
 by_contra hne
 have y:(q-q')*y5≠0:=mul_ne_zero (fP.mpr (Ne.symm hne)) wx
 obtain⟨K,t⟩:=k
 apply vO
 exact⟨((q-q')*y5)⁻¹•K,by rw[aB,<-t,fq,fQ y,fo]⟩
lemma pn(k:NN)(a b:gC N ((k+1:NN):T))(g:(yp uF a b).Y):a.Y/\b.Y:=by
 by_cases m:5 ∣ xn ((k+1:NN):T)
 .
  have p:=(lO 2 yT _).mp (hZ y9 wy g);have q:=(lO 3 y1 _).mp (hZ zn v9 g);have e:((vN 2 yT a).sub b).Y:=(by have:=ig p (u8 y9 wy w3 a b);convert this using 1;apply lw;intro n x;simp[gC.sub]);have d:((vN 3 y1 a).sub b).Y:=(by have:=ig q (u8 zn v9 wD a b);convert this using 1;apply lw;intro n x;simp[gC.sub]);have c:vk 2 ((k+1:NN):T)•x5 _ a-x5 _ b=0:=(by rw[<-ql 2 yT];exact(lL _ _).mpr e);have h:vk 3 ((k+1:NN):T)•x5 _ a-x5 _ b=0:=(by rw[<-ql 3 y1];exact(lL _ _).mpr d);have f:(vk 2 ((k+1:NN):T)-vk 3 ((k+1:NN):T))•x5 _ a=0:=by
   rw[fs]
   calc
    _=(vk 2 _•x5 _ a-x5 _ b)-(vk 3 _•x5 _ a-x5 _ b):=by abel
    _=0:=by rw[c,h,e9]
  have i:x5 _ a=0:=(f6.mp f).resolve_left (fP.mpr (mt _ (by omega) m));have j:x5 _ b=0:=(by rw[i,fk,fb,gg] at c;exact c);exact⟨(lL _ a).mp i,(lL _ b).mp j⟩
 . exact⟨l7 _ m a,l7 _ m b⟩
lemma pR(k:T)(R:k>=-1)(i:gZ (F:=xg) N k) :
  ∃a b:gC N k,(i.sub (yp uF a b)).Y:=by
 have e:∀{c:C} {hc:c≠0} (n:AK xg (gw c hc))
   (f:∀d z,n (d•z)=d•n z) (Y:((gZ.R n f uF).sub (wT c hc)).Y)
   (a b:gC N k),
   x5 k (q4 c hc (gZ.R n f i))=vk c k•x5 k a-x5 k b ->
   (gZ.R n f (i.sub (yp uF a b))).Y:=λ{c hc} n f Y a b K=>by
  rw[lO,<-lL k,qG,K,show x5 k (q4 c hc (gZ.R n f (yp uF a b)))=x5 k ((vN c hc a).sub b) from fA.mp (by rw[<-ug];exact(lL k _).mpr (u8 n f Y a b)),
   ug,ql,e9]
 by_cases y:k=0
 .
  subst y
  obtain⟨q,hq⟩:=xy (q4 2 yT (gZ.R y9 wy i))
  obtain⟨q',v⟩:=xy (q4 3 y1 (gZ.R zn v9 i))
  have u:=wm i q q' hq v;subst u
  let P:=gC.smul q' (gC.id N)
  refine⟨P,gC.zero N 0,wq 0 R _ (e y9 wy w3 _ _ ?_) (e zn v9 wD _ _ ?_)⟩
  .
   rw[show x5 0 (q4 2 yT (gZ.R y9 wy i))=x5 0 P from fA.mp (by rw[<-ug];exact(lL 0 _).mpr hq),tF,fa,
    show vk 2 0=1 by simp[vk],fo]
  .
   rw[show x5 0 (q4 3 y1 (gZ.R zn v9 i))=x5 0 P from fA.mp (by rw[<-ug];exact(lL 0 _).mpr v),tF,fa,
    show vk 3 0=1 by simp[vk],fo]
 .
  by_cases A:5 ∣ xn k
  .
   obtain⟨eX,_,g⟩:=ni k A
   obtain⟨B,M⟩:=g (x5 k (q4 2 yT (gZ.R y9 wy i)))
   obtain⟨q2,X⟩:=g (x5 k (q4 3 y1 (gZ.R zn v9 i)))
   obtain⟨m,h⟩:=tt k eX
   let j:=vk 2 k-vk 3 k
   have x:j≠0:=fP.mpr (mt k y A)
   let p:=(B-q2)*j⁻¹;let t:=vk 2 k*p-B
   refine⟨gC.smul p m,gC.smul t m,wq k R _ (e y9 wy w3 _ _ ?_) (e zn v9 wD _ _ ?_)⟩
   . rw[M,tu,tu,h,fq,<-fs,show vk 2 k*p-t=B by dsimp only[t];ring]
   . rw[X,tu,tu,h,fq,<-fs,show vk 3 k*p-t=q2 by rw[show vk 3 k*p-t=B-j*p by dsimp only[t,j];ring];dsimp only[p];field_simp[x];ring]
  . exact⟨gC.zero N k,gC.zero N k,wq k R _ ((lO 2 yT _).mpr (l7 k A _)) ((lO 3 y1 _).mpr (l7 k A _))⟩
end OMA_mo_269089
open OMA_mo_269089 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269089.main) := by
 have _:cK C xg:=cV (zq.AI.restrictScalars C) (dc zq.i)
 refine hF zq ze N uF pn pR xy ?_
  (l7 (-3) (by decide)) ?_
 .
  intro hnh
  have h1:=(lO 2 yT _).mp (hZ y9 wy hnh)
  have h2:=(lO 2 yT _).mp w3
  have h3:(q4 2 yT (wT 2 yT)).Y:=by have:=ig h1 h2;convert this using 1;apply lw;intro n x;simp[q4,gZ.sub,gC.sub]
  have h4:x5 0 (q4 2 yT (wT 2 yT))=0:=(lL 0 _).mpr h3
  have h5:=ap (h4) ((s7 0).symm (xV 0))
  change xI (uy 2 yT 0 ((wT 2 yT).f 0 (N.A (e8 0).symm ((s7 0).symm (xV 0)))))=0 at h5
  rw[show uy 2 yT 0 ((wT 2 yT).f 0 (N.A (e8 0).symm ((s7 0).symm (xV 0))))=(s7 0).symm (xV 0) from bd _ _] at h5
  change zA (xV 0)=0 at h5;rw[vx] at h5;exact one_ne_zero (o gJ.val h5)
 .
  obtain⟨α6,hα6c,hα6ne⟩:=nS
  obtain⟨ψ6,hψ6⟩:=iO su sC
   (D (na (gK N6) sC).symm.1 α6)
   (by rw[tG,ao,hα6c,aq])
  refine⟨gZ.R yl vd ψ6,λhnh=>hα6ne ?_⟩
  have h6nh:ψ6.Y:=by have h:=hZ ym vc hnh;convert h using 1;rcases ψ6 with ⟨f,hc⟩;congr 1
  have hcb:=nH (na (gK N6) sC).1
   ((g6 su sC ψ6).mp h6nh)
  rw[hψ6] at hcb;convert hcb using 1;ext x;simp
