import OMAStatements.S_mo_397765
open _root_ renaming Complex->Cx,List->Ls,TopologicalSpace->Ts,min_le_right->mr,min_le_left->ml,
 Finsupp->Fs,map_zsmul->mz,Continuous->Ct,OpenPartialHomeomorph->OH,AddMonoidHom->AM,
 continuous_const->cK,ContinuousAt->CT,AddCommGroup->AG,mem_of_mem_nhds->mn,AddSubgroup->AS,
 AddCommGrpCat->Ac,Finset->FS,smul_eq_mul->sM,ZMod->Zm,map_add->ma,pow_ne_zero->pn,map_zero->mZ,
 map_sub->ms,norm_nonneg->nN,mem_interior_iff_mem_nhds->mi,Subtype->St,dist_comm->dc,
 interior_subset->iS,continuous_snd->cs,mem_closedBall_zero_iff->mc
open List renaming mem_map->Lm,map_map->LM,mem_of_mem_take->Lt,exists_cons_of_ne_nil->Le,
 mem_of_mem_drop->Ld,map_cons->Lc,map_congr_left->Lg,length_eq_zero_iff->Lz
open Complex renaming exp->ce,I->ci,normSq->cQ,normSq_eq_norm_sq->cN
open Prod renaming fst->pF,snd->pd,ext->pE
open Finsupp renaming single->fs,induction_linear->fi
open Real renaming pi->rp
open FreeAbelianGroup renaming lift_apply_of->lf
open Filter renaming inter_mem->iM
namespace Mo397765
open FreeAbelianGroup
universe u v w
abbrev Ch (X:Type u):=FreeAbelianGroup (Ls X)
section basic
variable{X:Type u} {Y:Type v} {G:Type w} [AG G]
def bd:Ls X->Ch X
 | []=>0
 | x::l=>of l-map (Ls.cons x) (bd l)
noncomputable def D:Ch X→+Ch X:=lift bd
noncomputable def cone (x:X):Ch X→+Ch X:=map (Ls.cons x)
@[simp]lemma D_of (l:Ls X):D (of l)=bd l:=lf _ _
@[simp]lemma cone_of (x:X) (l:Ls X):cone x (of l)=of (x::l):=map_of_apply _
@[simp]lemma bd_nil:bd ([]:Ls X)=0:=rfl
lemma bd_cons (x:X) (l:Ls X):bd (x::l)=of l-cone x (bd l):=rfl
lemma hom_ext {f g:Ch X→+G} (h:∀l,f (of l)=g (of l)) (c:Ch X):f c=g c:=by
 have:f=g:=FreeAbelianGroup.lift_ext _ _ h
 rw[this]
lemma D_cone (x:X) (c:Ch X):D (cone x c)=c-cone x (D c):=by
 refine hom_ext (f:=D.comp (cone x)) (g:=AM.id _-(cone x).comp D) (fun l=>?_) c
 simp[bd_cons]
lemma D_bd (l:Ls X):D (bd l)=0:=by
 induction l with
 | nil=>simp
 | cons x l ih=>rw[bd_cons,ms,D_cone,ih];simp
def Sup (P:Ls X->Prop):AS (Ch X):=AS.closure (of '' {l | P l})
lemma of_mem {P:Ls X->Prop} {l:Ls X} (h:P l):of l∈Sup P:=
 AS.subset_closure ⟨l,h,rfl⟩
lemma lift_congr {P:Ls X->Prop} {c:Ch X} (hc:c∈Sup P) {φ ψ:Ls X->G}
  (h:∀l,P l->φ l=ψ l):lift φ c=lift ψ c:=by
 induction hc using AS.closure_induction with
 | mem x hx=>obtain⟨l,hl,rfl⟩:=hx;simpa using h l hl
 | zero=>simp
 | add x y _ _ hx hy=>simp[hx,hy]
 | neg x _ hx=>simp[hx]
lemma lift_mem {P:Ls X->Prop} {c:Ch X} (hc:c∈Sup P) {φ:Ls X->G} {A:AS G}
  (h:∀l,P l->φ l∈A):lift φ c∈A:=by
 induction hc using AS.closure_induction with
 | mem x hx=>obtain⟨l,hl,rfl⟩:=hx;simpa using h l hl
 | zero=>simp[A.zero_mem]
 | add x y _ _ hx hy=>rw[ma];exact A.add_mem hx hy
 | neg x _ hx=>rw[map_neg];exact A.neg_mem hx
lemma lift_zero' {P:Ls X->Prop} {c:Ch X} (hc:c∈Sup P) {φ:Ls X->G}
  (h:∀l,P l->φ l=0):lift φ c=0:=by
 have:=lift_mem (A:=⊥) hc (φ:=φ) (by simpa using h)
 simpa using this
lemma Sup_mono {P Q:Ls X->Prop} (h:∀l,P l->Q l):Sup P<=Sup Q:=
 AS.closure_mono (Set.image_mono h)
lemma map_mem' {P:Ls X->Prop} {Q:Ls Y->Prop} {c:Ch X} (hc:c∈Sup P)
  {f:Ls X→Ls Y} (h:∀l,P l->Q (f l)):map f c∈Sup Q:=by
 have:map f c=lift (fun l=>of (f l)) c:=rfl
 rw[this];exact lift_mem hc (fun l hl=>of_mem (h l hl))
lemma cone_mem {P Q:Ls X->Prop} {c:Ch X} (hc:c∈Sup P) {x:X}
  (h:∀l,P l->Q (x::l)):cone x c∈Sup Q:=map_mem' hc h
lemma bd_mem (l:Ls X):bd l∈Sup (fun m=>m.Sublist l∧m.length+1=l.length):=by
 induction l with
 | nil=>simpa using AS.zero_mem _
 | cons x l ih=>
  rw[bd_cons]
  refine AS.sub_mem _ (of_mem ⟨Ls.sublist_cons_self _ _,by simp⟩) (cone_mem ih ?_)
  rintro m ⟨h1,h2⟩
  exact⟨h1.cons_cons x,by simp[h2]⟩
lemma lift_lift {φ:Ls Y->G} {T:Ls X->Ch Y} (c:Ch X):
  lift φ (lift T c)=lift (fun l=>lift φ (T l)) c:=
 hom_ext (f:=(lift φ).comp (lift T)) (g:=lift (fun l=>lift φ (T l))) (fun l=>by simp) c
lemma lift_D {φ:Ls X->G} (c:Ch X):lift φ (D c)=lift (fun l=>lift φ (bd l)) c:=
 lift_lift c
lemma lift_cone {φ:Ls X->G} (x:X) (c:Ch X):
  lift φ (cone x c)=lift (fun l=>φ (x::l)) c:=
 hom_ext (f:=(lift φ).comp (cone x)) (g:=lift (fun l=>φ (x::l))) (fun l=>by simp) c
lemma lift_map {φ:Ls Y->G} (f:Ls X→Ls Y) (c:Ch X):
  lift φ (map f c)=lift (fun l=>φ (f l)) c:=
 hom_ext (f:=(lift φ).comp (map f)) (g:=lift (fun l=>φ (f l)))
  (fun l=>by simp[map_of_apply]) c
lemma lift_addf (φ ψ:Ls X->G) (c:Ch X):
  lift (fun l=>φ l+ψ l) c=lift φ c+lift ψ c:=
 hom_ext (f:=lift (fun l=>φ l+ψ l)) (g:=lift φ+lift ψ) (fun l=>by simp) c
lemma lift_subf (φ ψ:Ls X->G) (c:Ch X):
  lift (fun l=>φ l-ψ l) c=lift φ c-lift ψ c:=
 hom_ext (f:=lift (fun l=>φ l-ψ l)) (g:=lift φ-lift ψ) (fun l=>by simp) c
lemma lift_negf (φ:Ls X->G) (c:Ch X):lift (fun l=>-φ l) c=-lift φ c:=
 hom_ext (f:=lift (fun l=>-φ l)) (g:=-lift φ) (fun l=>by simp) c
lemma lift_zsmulf (n:ℤ) (φ:Ls X->G) (c:Ch X):
  lift (fun l=>n•φ l) c=n•lift φ c:=
 hom_ext (f:=lift (fun l=>n•φ l)) (g:=n•lift φ) (fun l=>by simp) c
lemma lift_homf {G':Type*} [AG G'] (f:G→+G') (φ:Ls X->G) (c:Ch X):
  lift (fun l=>f (φ l)) c=f (lift φ c):=
 hom_ext (f:=lift (fun l=>f (φ l))) (g:=f.comp (lift φ)) (fun l=>by simp) c
lemma lift_zerof (c:Ch X):lift (fun _:Ls X=>(0:G)) c=0:=
 hom_ext (f:=lift (fun _:Ls X=>(0:G))) (g:=0) (fun l=>by simp) c
lemma bd_map (f:X->Y) (l:Ls X):bd (l.map f)=map (Ls.map f) (bd l):=by
 induction l with
 | nil=>simp
 | cons x l ih=>
  rw[Lc,bd_cons,bd_cons,ih,ms,map_of_apply]
  congr 1
  refine hom_ext (f:=(cone (f x)).comp (map (Ls.map f)))
   (g:=(map (Ls.map f)).comp (cone x)) (fun m=>?_) (bd l)
  simp[map_of_apply]
end basic
section carriers
variable{X:Type u} {Y:Type v} {G:Type w} [AG G]
noncomputable def HN (T:Ls X->Ch Y) (p:X->Y):ℕ→Ls X->Ch Y
 | 0,_=>0
 | _+1,[]=>0
 | n+1,x::l=>cone (p x) (T (x::l)-lift (HN T p n) (bd (x::l)))
noncomputable def HH (T:Ls X->Ch Y) (p:X->Y) (l:Ls X):Ch Y:=HN T p l.length l
lemma HH_nil (T:Ls X->Ch Y) (p:X->Y):HH T p []=0:=rfl
lemma HH_cons (T:Ls X->Ch Y) (p:X->Y) (x:X) (l:Ls X):
  HH T p (x::l)=cone (p x) (T (x::l)-lift (HH T p) (bd (x::l))):=by
 have:lift (HN T p l.length) (bd (x::l))=lift (HH T p) (bd (x::l)):=by
  refine lift_congr (bd_mem _) ?_
  rintro m ⟨-,h2⟩
  have:m.length=l.length:=by simpa using h2
  simp[HH,this]
 rw[<-this];rfl
lemma HH_spec (T:Ls X->Ch Y) (p:X->Y) (P:Ls X->Prop)
  (hP:∀l m:Ls X,m.Sublist l->P l->P m) (h0:T []=0)
  (hT:∀l,P l->D (T l)=lift T (bd l)):
  ∀l,P l->T l=D (HH T p l)+lift (HH T p) (bd l):=by
 have key:∀n,∀l:Ls X,l.length=n->P l->T l=D (HH T p l)+lift (HH T p) (bd l):=by
  intro n
  induction n with
  | zero=>
   intro l hl _
   obtain rfl:=Lz.mp hl
   simp[HH_nil,h0]
  | succ n ih=>
   intro l hl hPl
   match l,hl with
   | x::l,hl=>
   rw[HH_cons,D_cone]
   have h1:D (T (x::l)-lift (HH T p) (bd (x::l)))=0:=by
    rw[ms,hT _ hPl]
    have h2:lift T (bd (x::l))=
      lift (fun m=>D (HH T p m)+lift (HH T p) (bd m)) (bd (x::l)):=by
     refine lift_congr (bd_mem _) ?_
     rintro m ⟨h1,h2⟩
     exact ih m (by simpa[hl] using h2) (hP _ _ h1 hPl)
    rw[h2,lift_addf,lift_homf D,<-lift_D,D_bd]
    simp
   rw[h1];simp
 exact fun l=>key _ l rfl
lemma HH_mem (T:Ls X->Ch Y) (p:X->Y) (V:Set Y) (l:Ls X)
  (hp:∀x∈l,p x∈V)
  (hT:∀m:Ls X,m.Sublist l->
   T m∈Sup (fun k:Ls Y=>(∀y∈k,y∈V)∧k.length=m.length)):
  HH T p l∈Sup (fun k:Ls Y=>(∀y∈k,y∈V)∧k.length=l.length+1):=by
 have key:∀n,∀m:Ls X,m.length=n->m.Sublist l->
   HH T p m∈Sup (fun k:Ls Y=>(∀y∈k,y∈V)∧k.length=m.length+1):=by
  intro n
  induction n with
  | zero=>
   intro m hm _
   obtain rfl:=Lz.mp hm
   rw[HH_nil];exact AS.zero_mem _
  | succ n ih=>
   intro m hm hml
   match m,hm with
   | x::m,hm=>
   rw[HH_cons]
   have hx:p x∈V:=hp x (hml.subset (by simp))
   refine cone_mem (P:=fun k:Ls Y=>(∀y∈k,y∈V)∧k.length=(x::m).length)
    (AS.sub_mem _ (hT _ hml) ?_) ?_
   ·refine lift_mem (bd_mem _) ?_
    rintro k ⟨h1,h2⟩
    refine Sup_mono ?_ (ih k (by simpa[hm] using h2) (h1.trans hml))
    rintro j ⟨h3,h4⟩
    exact⟨h3,by rw[h4,h2]⟩
   ·rintro k ⟨h1,h2⟩
    refine⟨?_,by simp[h2]⟩
    intro y hy
    rcases Ls.mem_cons.mp hy with rfl | hy
    ·exact hx
    ·exact h1 y hy
 exact key _ l rfl (Ls.Sublist.refl _)
end carriers
section cup
variable{X:Type u} {G₁ G₂ G₃:Type*} [AG G₁] [AG G₂] [AG G₃]
noncomputable def dl {G:Type*} [AG G] (φ:Ls X->G) (l:Ls X):G:=lift φ (bd l)
lemma dl_nil {G:Type*} [AG G] (φ:Ls X->G):dl φ []=0:=by simp[dl]
lemma dl_cons {G:Type*} [AG G] (φ:Ls X->G) (x:X) (l:Ls X):
  dl φ (x::l)=φ l-dl (fun m=>φ (x::m)) l:=by
 simp[dl,bd_cons,lift_cone]
lemma dl_dl {G:Type*} [AG G] (φ:Ls X->G) (l:Ls X):dl (dl φ) l=0:=by
 have:dl (dl φ) l=lift φ (D (bd l)):=(lift_D (bd l)).symm
 rw[this,D_bd];simp
def cup (B:G₁→+G₂→+G₃) (p:ℕ) (φ:Ls X->G₁) (ψ:Ls X->G₂) (l:Ls X):G₃:=
 B (φ (l.take (p+1))) (ψ (l.drop p))
lemma cup_succ_cons (B:G₁→+G₂→+G₃) (p:ℕ) (φ:Ls X->G₁) (ψ:Ls X->G₂) (x:X)
  (l:Ls X):cup B (p+1) φ ψ (x::l)=cup B p (fun m=>φ (x::m)) ψ l:=by
 simp[cup]
lemma dl_hom {G G':Type*} [AG G] [AG G'] (f:G→+G') (φ:Ls X->G)
  (l:Ls X):dl (fun m=>f (φ m)) l=f (dl φ l):=lift_homf _ _ _
lemma leibniz (B:G₁→+G₂→+G₃) (p:ℕ):∀(φ:Ls X->G₁) (ψ:Ls X->G₂) (l:Ls X),
  p+2<=l.length->
  dl (cup B p φ ψ) l=cup B (p+1) (dl φ) ψ l+(-1:ℤ)^p•cup B p φ (dl ψ) l:=by
 induction p with
 | zero=>
  intro φ ψ l hl
  match l,hl with
  | x::y::l,_=>
  have h1:dl (fun m=>cup B 0 φ ψ (x::m)) (y::l)=
    B (φ [x]) (dl (fun m=>ψ (x::m)) (y::l)):=by
   rw[<-dl_hom];simp[cup]
  rw[dl_cons,h1]
  have h2:dl ψ (x::y::l)=ψ (y::l)-dl (fun m=>ψ (x::m)) (y::l):=dl_cons _ _ _
  simp only[cup,Ls.take_succ_cons,Ls.take_zero,Ls.drop_zero,Ls.drop_succ_cons,
   pow_zero,one_smul,zero_add,h2,ms]
  rw[dl_cons]
  have h3:dl (fun m=>φ (x::m)) [y]=φ [x]:=by rw[dl_cons,dl_nil];simp
  have h4:dl φ [x,y]=φ [y]-φ [x]:=by rw[dl_cons,h3]
  simp only[dl_cons,dl_nil,ms,AM.sub_apply,sub_zero]
  abel
 | succ p ih=>
  intro φ ψ l hl
  match l,hl with
  | x::l,hl=>
  have hl':p+2<=l.length:=by simpa using hl
  rw[dl_cons]
  have h1:(fun m=>cup B (p+1) φ ψ (x::m))=cup B p (fun m=>φ (x::m)) ψ:=by
   funext m;exact cup_succ_cons _ _ _ _ _ _
  rw[h1,ih _ _ _ hl',cup_succ_cons,cup_succ_cons]
  have h2:(fun m=>dl φ (x::m))=fun m=>φ m-dl (fun k=>φ (x::k)) m:=by
   funext m;exact dl_cons _ _ _
  rw[h2]
  simp only[cup,ms,AM.sub_apply,pow_succ]
  simp only[mul_neg,mul_one,neg_smul]
  abel
end cup
end Mo397765
namespace Mo397765
open FreeAbelianGroup
universe u v w
section shuffle
variable{X:Type u} {Y:Type v} {G:Type w} [AG G]
lemma lift_swap {Z:Type*} [AG Z] (f:Ls X→Ls Y->Z) (c:Ch X) (d:Ch Y):
  lift (fun a=>lift (fun b=>f a b) d) c=lift (fun b=>lift (fun a=>f a b) c) d:=by
 refine hom_ext (f:=lift (fun a=>lift (fun b=>f a b) d))
  (g:=AM.mk' (fun c=>lift (fun b=>lift (fun a=>f a b) c) d) ?_) (fun a=>?_) c
 ·intro c1 c2;simp only[ma];exact lift_addf _ _ _
 ·simp
noncomputable def shN:ℕ→Ls X→Ls Y->Ch (X× Y)
 | 0,_,_=>0
 | _+1,[],_=>0
 | _+1,_::_,[]=>0
 | _+1,[x],[y]=>of [(x,y)]
 | n+1,x::t,y::s=>cone (x,y)
   (lift (fun t'=>shN n t' (y::s)) (bd (x::t))+
    (-1:ℤ)^t.length•lift (fun s'=>shN n (x::t) s') (bd (y::s)))
noncomputable def sh (t:Ls X) (s:Ls Y):Ch (X× Y):=shN (t.length+s.length) t s
lemma sh_nil_left (s:Ls Y):sh ([]:Ls X) s=0:=by
 unfold sh;cases s<;>simp[shN]
lemma sh_nil_right (t:Ls X):sh t ([]:Ls Y)=0:=by
 unfold sh;cases t<;>simp[shN]
lemma sh_single (x:X) (y:Y):sh [x] [y]=of [(x,y)]:=rfl
lemma sh_cons (x:X) (t:Ls X) (y:Y) (s:Ls Y) (h:0<t.length+s.length):
  sh (x::t) (y::s)=cone (x,y) (lift (fun t'=>sh t' (y::s)) (bd (x::t))+
    (-1:ℤ)^t.length•lift (fun s'=>sh (x::t) s') (bd (y::s))):=by
 have e1:lift (fun t'=>shN (t.length+1+s.length) t' (y::s)) (bd (x::t))=
   lift (fun t'=>sh t' (y::s)) (bd (x::t)):=by
  refine lift_congr (bd_mem _) ?_
  rintro m ⟨-,h2⟩
  have:t.length+1+s.length=m.length+(y::s).length:=by simp at h2 ⊢;omega
  show _=shN _ _ _
  rw[this]
 have e2:lift (fun s'=>shN (t.length+1+s.length) (x::t) s') (bd (y::s))=
   lift (fun s'=>sh (x::t) s') (bd (y::s)):=by
  refine lift_congr (bd_mem _) ?_
  rintro m ⟨-,h2⟩
  have:t.length+1+s.length=(x::t).length+m.length:=by simp at h2 ⊢;omega
  show _=shN _ _ _
  rw[this]
 rw[<-e1,<-e2]
 have e3:(x::t).length+(y::s).length=(t.length+1+s.length)+1:=by simp;omega
 show shN _ _ _=_
 rw[e3]
 match t,s,h with
 | [],b::s,_=>rfl
 | a::t,[],_=>rfl
 | a::t,b::s,_=>rfl
def sg (t:Ls X):ℤ:=(-1)^(t.length+1)
lemma D_sh:∀(n:ℕ) (t:Ls X) (s:Ls Y),t.length+s.length=n->n≠2->
  D (sh t s)=lift (fun t'=>sh t' s) (bd t)+sg t•lift (fun s'=>sh t s') (bd s):=by
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih=>
 intro t s hn h2
 rcases t with _ | ⟨x,t⟩
 ·have:(fun s':Ls Y=>sh ([]:Ls X) s')=fun _=>0:=by
   funext s';exact sh_nil_left _
  simp[sh_nil_left,lift_zerof]
 rcases s with _ | ⟨y,s⟩
 ·have:(fun s':Ls X=>sh s' ([]:Ls Y))=fun _=>0:=by
   funext s';exact sh_nil_right _
  simp[sh_nil_right,lift_zerof]
 ·have hpos:0<t.length+s.length:=by
   simp at hn;omega
  rw[sh_cons x t y s hpos,D_cone]
  have hs:(-1:ℤ)^t.length=sg (x::t):=by simp[sg,pow_succ]
  rw[hs]
  suffices hz:D (lift (fun t'=>sh t' (y::s)) (bd (x::t))+
    sg (x::t)•lift (fun s'=>sh (x::t) s') (bd (y::s)))=0 by
   rw[hz];simp
  by_cases h3:t.length+s.length=1
  ·rcases t with _ | ⟨a,t⟩
   ·rcases s with _ | ⟨b,s⟩
    ·simp at h3
    ·obtain rfl:s=[]:=Lz.mp (by simpa using h3)
     simp[bd_cons,sh_nil_left,sh_nil_right,sh_single]
   ·obtain rfl:t=[]:=Lz.mp (by simp at h3;omega)
    obtain rfl:s=[]:=by simpa using h3
    simp[bd_cons,sh_nil_left,sh_nil_right,sh_single]
  ·have hlen:t.length+s.length+2=n:=by simp at hn;omega
   rw[ma,mz,<-lift_homf D,<-lift_homf D]
   have e1:lift (fun t'=>D (sh t' (y::s))) (bd (x::t))=
     lift (fun t'=>lift (fun t''=>sh t'' (y::s)) (bd t')-
      sg (x::t)•lift (fun s'=>sh t' s') (bd (y::s))) (bd (x::t)):=by
    refine lift_congr (bd_mem _) ?_
    rintro m ⟨-,hm⟩
    simp only[Ls.length_cons] at hm
    rw[ih (m.length+(y::s).length) (by simp;omega) m (y::s) rfl (by simp;omega)]
    have:sg (x::t)=-sg m:=by
     simp only[sg,Ls.length_cons,<-hm];ring
    rw[this];simp
   have e2:lift (fun s'=>D (sh (x::t) s')) (bd (y::s))=
     lift (fun s'=>lift (fun t'=>sh t' s') (bd (x::t))+
      sg (x::t)•lift (fun s''=>sh (x::t) s'') (bd s')) (bd (y::s)):=by
    refine lift_congr (bd_mem _) ?_
    rintro m ⟨-,hm⟩
    simp only[Ls.length_cons] at hm
    rw[ih ((x::t).length+m.length) (by simp;omega) (x::t) m rfl (by simp;omega)]
   rw[e1,e2,lift_subf,lift_addf,lift_zsmulf,lift_zsmulf]
   have a1:lift (fun t'=>lift (fun t''=>sh t'' (y::s)) (bd t')) (bd (x::t))=0:=by
    rw[<-lift_D,D_bd];simp
   have a2:lift (fun s'=>lift (fun s''=>sh (x::t) s'') (bd s')) (bd (y::s))=0:=by
    rw[<-lift_D,D_bd];simp
   have a3:lift (fun t'=>lift (fun s'=>sh t' s') (bd (y::s))) (bd (x::t))=
     lift (fun s'=>lift (fun t'=>sh t' s') (bd (x::t))) (bd (y::s)):=by
    generalize bd (x::t)=c
    generalize bd (y::s)=d
    exact lift_swap _ _ _
   rw[a1,a2,a3];simp
lemma D_sh' (t:Ls X) (s:Ls Y) (h:t.length+s.length≠2):
  D (sh t s)=lift (fun t'=>sh t' s) (bd t)+sg t•lift (fun s'=>sh t s') (bd s):=
 D_sh _ t s rfl h
lemma sh_mem (V:Set (X× Y)):∀(n:ℕ) (t:Ls X) (s:Ls Y),t.length+s.length=n->
  (∀x∈t,∀y∈s,(x,y)∈V)->
  sh t s∈Sup (fun k:Ls (X× Y)=>(∀y∈k,y∈V)∧k.length+1=t.length+s.length):=by
 intro n
 induction n using Nat.strong_induction_on with
 | _ n ih=>
 intro t s hn hV
 match t,s,hn,hV with
 | [],s,_,_=>rw[sh_nil_left];exact AS.zero_mem _
 | x::t,[],_,_=>rw[sh_nil_right];exact AS.zero_mem _
 | x::t,y::s,hn,hV=>
  by_cases hpos:0<t.length+s.length
  swap
  ·obtain rfl:t=[]:=Lz.mp (by omega)
   obtain rfl:s=[]:=Lz.mp (by omega)
   rw[sh_single]
   exact of_mem ⟨by simpa using hV,by simp⟩
  rw[sh_cons x t y s hpos]
  simp only[Ls.length_cons] at hn
  refine cone_mem (P:=fun k:Ls (X× Y)=>(∀y∈k,y∈V)∧k.length+1=(x::t).length+s.length)
   (AS.add_mem _ ?_ (AS.zsmul_mem _ ?_ _)) ?_
  ·refine lift_mem (bd_mem _) ?_
   rintro m ⟨h1,h2⟩
   simp only[Ls.length_cons] at h2
   refine Sup_mono ?_ (ih _ ?_ m (y::s) rfl ?_)
   ·rintro k ⟨h3,h4⟩;exact⟨h3,by simp at h4 ⊢;omega⟩
   ·simp;omega
   ·exact fun a ha b hb=>hV a (h1.subset ha) b hb
  ·refine lift_mem (bd_mem _) ?_
   rintro m ⟨h1,h2⟩
   simp only[Ls.length_cons] at h2
   refine Sup_mono ?_ (ih _ ?_ (x::t) m rfl ?_)
   ·rintro k ⟨h3,h4⟩;exact⟨h3,by simp at h4 ⊢;omega⟩
   ·simp;omega
   ·exact fun a ha b hb=>hV a ha b (h1.subset hb)
  ·rintro k ⟨h3,h4⟩
   refine⟨?_,by simp at h4 ⊢;omega⟩
   intro z hz
   rcases Ls.mem_cons.mp hz with rfl | hz
   ·exact hV x (by simp) y (by simp)
   ·exact h3 z hz
def Nd (φ:Ls X->G):Prop:=∀(a:Ls X) (x:X) (b:Ls X),φ (a++x::x::b)=0
lemma Nd.cons {φ:Ls X->G} (h:Nd φ) (p:X):Nd (fun l=>φ (p::l)):=
 fun a x b=>by simpa using h (p::a) x b
lemma cone_head (p:X) (c:Ch X):cone p c∈Sup (fun k:Ls X=>∃k',k=p::k'):=by
 have:c∈Sup (fun _:Ls X=>True):=by
  refine FreeAbelianGroup.induction_on c (AS.zero_mem _) (fun l=>of_mem trivial)
   (fun l h=>AS.neg_mem _ h) (fun a b ha hb=>AS.add_mem _ ha hb)
 exact cone_mem this (fun l _=>⟨l,rfl⟩)
lemma sh_head (x:X) (t:Ls X) (y:Y) (s:Ls Y):
  sh (x::t) (y::s)∈Sup (fun k:Ls (X× Y)=>∃k',k=(x,y)::k'):=by
 by_cases hpos:0<t.length+s.length
 ·rw[sh_cons x t y s hpos];exact cone_head _ _
 ·obtain rfl:t=[]:=Lz.mp (by omega)
  obtain rfl:s=[]:=Lz.mp (by omega)
  exact of_mem ⟨[],rfl⟩
lemma sh_nd {φ:Ls (X× Y)->G} (h:Nd φ) (x:X) (t:Ls X) (y:Y) (s:Ls Y)
  (hpos:0<t.length+s.length):
  lift φ (sh (x::t) (y::s))=lift (fun k=>φ ((x,y)::k)) (sh t (y::s))+
   (-1:ℤ)^t.length•lift (fun k=>φ ((x,y)::k)) (sh (x::t) s):=by
 have hz:∀c∈Sup (fun k:Ls (X× Y)=>∃k',k=(x,y)::k'),
   lift (fun k=>φ ((x,y)::k)) c=0:=by
  intro c hc
  refine lift_zero' hc ?_
  rintro l ⟨k',rfl⟩
  exact h [] (x,y) k'
 rw[sh_cons x t y s hpos,lift_cone,ma,mz,lift_lift,lift_lift,bd_cons,bd_cons]
 rw[ms,ms,lf,lf,lift_cone,lift_cone]
 have z1:lift (fun l=>lift (fun k=>φ ((x,y)::k)) (sh (x::l) (y::s))) (bd t)=0:=by
  have:(fun l=>lift (fun k=>φ ((x,y)::k)) (sh (x::l) (y::s)))=fun _=>0:=by
   funext l;exact hz _ (sh_head _ _ _ _)
  rw[this,lift_zerof]
 have z2:lift (fun l=>lift (fun k=>φ ((x,y)::k)) (sh (x::t) (y::l))) (bd s)=0:=by
  have:(fun l=>lift (fun k=>φ ((x,y)::k)) (sh (x::t) (y::l)))=fun _=>0:=by
   funext l;exact hz _ (sh_head _ _ _ _)
  rw[this,lift_zerof]
 rw[z1,z2];simp
lemma cup_nd {G₁ G₂ G₃:Type*} [AG G₁] [AG G₂] [AG G₃]
  (B:G₁→+G₂→+G₃) (p:ℕ) {φ:Ls X->G₁} {ψ:Ls X->G₂} (h1:Nd φ) (h2:Nd ψ):
  Nd (cup B p φ ψ):=by
 intro a x b
 unfold cup
 by_cases h:a.length+1<p+1
 ·have:(a++x::x::b).take (p+1)=a++x::x::b.take (p-1-a.length):=by
   rw[Ls.take_append]
   have e:p+1-a.length=(p-1-a.length)+2:=by omega
   rw[Ls.take_of_length_le (by omega),e];simp
  rw[this,h1];simp
 ·have:(a++x::x::b).drop p=a.drop p++x::x::b:=by
   rw[Ls.drop_append_of_le_length (by omega)]
  rw[this,h2];simp
lemma Nd.comp_map {φ:Ls Y->G} (h:Nd φ) (f:X->Y):Nd (fun l=>φ (l.map f)):=
 fun a x b=>by simpa using h (a.map f) (f x) (b.map f)
end shuffle
end Mo397765
namespace Mo397765
open Filter Topology Set
section one
variable{X Z M G:Type*} [Ts X] [Ts Z] [Ts M]
 [AG G]
def Good (m:Z->Z->G) (W:Set Z):Prop:=∀p∈W,∀q∈W,∀r∈W,m p q+m q r=m p r
lemma Good.mono {m:Z->Z->G} {W V:Set Z} (h:Good m W) (hV:V⊆W):Good m V:=
 fun p hp q hq r hr=>h p (hV hp) q (hV hq) r (hV hr)
lemma Good.refl {m:Z->Z->G} {W:Set Z} (h:Good m W) {p:Z} (hp:p∈W):m p p=0:=by
 simpa using h p hp p hp p hp
lemma Good.symm {m:Z->Z->G} {W:Set Z} (h:Good m W) {p q:Z} (hp:p∈W) (hq:q∈W):
  m q p=-m p q:=by
 have:=h p hp q hq p hp
 rw[h.refl hp] at this
 exact(neg_eq_of_add_eq_zero_right this).symm
def Coc1 (m:Z->Z->G):Prop:=∀z,∃U∈𝓝 z,Good m U
lemma tube1 {m:Z->Z->G} (hm:Coc1 m) {H:X× ℝ->Z} (hH:Ct H) (x:X):
  ∃U∈𝓝 x,∃δ>0,∀s∈Icc (0:ℝ) 1,∃W,Good m W∧∀p∈U,∀t, |t-s| <δ->H (p,t)∈W:=by
 refine isCompact_Icc.induction_on (p:=fun A:Set ℝ=>∃U∈𝓝 x,∃δ>0,∀s∈A,∃W,Good m W∧
  ∀p∈U,∀t, |t-s| <δ->H (p,t)∈W) ?_ ?_ ?_ ?_
 ·exact⟨univ,univ_mem,1,one_pos,by simp⟩
 ·rintro A B hAB ⟨U,hU,δ,hδ,h⟩
  exact⟨U,hU,δ,hδ,fun s hs=>h s (hAB hs)⟩
 ·rintro A B ⟨U,hU,δ,hδ,h⟩ ⟨U',hU',δ',hδ',h'⟩
  refine⟨U∩U',iM hU hU',min δ δ',lt_min hδ hδ',?_⟩
  rintro s (hs | hs)
  ·obtain⟨W,h1,h2⟩:=h s hs
   exact⟨W,h1,fun p hp t ht=>h2 p hp.1 t (lt_of_lt_of_le ht (ml _ _))⟩
  ·obtain⟨W,h1,h2⟩:=h' s hs
   exact⟨W,h1,fun p hp t ht=>h2 p hp.2 t (lt_of_lt_of_le ht (mr _ _))⟩
 ·intro s _
  obtain⟨W,hW,hg⟩:=hm (H (x,s))
  have h1:H ⁻¹' W∈𝓝 (x,s):=hH.continuousAt hW
  rw[nhds_prod_eq,mem_prod_iff] at h1
  obtain⟨U,hU,T,hT,hUT⟩:=h1
  obtain⟨ε,hε,hT'⟩:=Metric.mem_nhds_iff.mp hT
  refine⟨Metric.ball s (ε/2),mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ (by positivity)),
   U,hU,ε/2,by positivity,?_⟩
  intro s' hs'
  refine⟨W,hg,fun p hp t ht=>?_⟩
  have:(p,t)∈U×ˢ T:=by
   refine⟨hp,hT' ?_⟩
   rw[Metric.mem_ball,Real.dist_eq] at hs' ⊢
   calc |t-s| <= |t-s'| + |s'-s| :=abs_sub_le _ _ _
    _<ε:=by linarith
  exact hUT this
noncomputable def pathSum (m:Z->Z->G) (γ:ℝ->Z) (k:ℕ):G:=
 ∑i∈FS.range (2^k),m (γ (i/2^k)) (γ ((i+1:ℕ)/2^k))
lemma pathSum_succ (m:Z->Z->G) (γ:ℝ->Z) (k:ℕ)
  (h:∀i:ℕ,i<2^k->m (γ ((i:ℝ)/2^k)) (γ (((2*i+1:ℕ):ℝ)/2^(k+1)))+
   m (γ (((2*i+1:ℕ):ℝ)/2^(k+1))) (γ ((i+1:ℕ)/2^k))=
   m (γ ((i:ℝ)/2^k)) (γ ((i+1:ℕ)/2^k))):
  pathSum m γ (k+1)=pathSum m γ k:=by
 unfold pathSum
 have:∀n,∑i∈FS.range (2*n),m (γ (i/2^(k+1))) (γ ((i+1:ℕ)/2^(k+1)))=
   ∑i∈FS.range n,(m (γ (i/2^k)) (γ (((2*i+1:ℕ):ℝ)/2^(k+1)))+
   m (γ (((2*i+1:ℕ):ℝ)/2^(k+1))) (γ ((i+1:ℕ)/2^k))):=by
  intro n
  induction n with
  | zero=>simp
  | succ n ih=>
   rw[show 2*(n+1)=2*n+1+1 by ring,FS.sum_range_succ,FS.sum_range_succ,ih,
    FS.sum_range_succ,add_assoc]
   have e1:((2*n:ℕ):ℝ)/2^(k+1)=n/2^k:=by push_cast;field_simp;ring
   have e2:((2*n+1+1:ℕ):ℝ)/2^(k+1)=((n+1:ℕ):ℝ)/2^k:=by
    push_cast;field_simp;ring
   rw[e1,e2]
 rw[pow_succ,mul_comm,this]
 exact FS.sum_congr rfl (fun i hi=>h i (FS.mem_range.mp hi))
lemma HL {m:Z->Z->G} (hm:Coc1 m) {H:X× ℝ->Z} (hH:Ct H):
  ∃f:X->G,(∀x,∃U∈𝓝 x,∀p∈U,∀q∈U,
   m (H (p,1)) (H (q,1))-m (H (p,0)) (H (q,0))=f q-f p)∧
   ∀x,(∀t∈Icc (0:ℝ) 1,H (x,t)=H (x,0))->f x=0:=by
 have key : ∀ x, ∃ U ∈ 𝓝 x, ∃ K : ℕ, ∀ k ≥ K, (∀ p ∈ U, pathSum m (fun t => H (p, t)) (k + 1) =
   pathSum m (fun t=>H (p,t)) k)∧∀p∈U,∀q∈U,
   m (H (p,1)) (H (q,1))-m (H (p,0)) (H (q,0))=
   pathSum m (fun t=>H (q,t)) k-pathSum m (fun t=>H (p,t)) k:=by
  intro x
  obtain⟨U,hU,δ,hδ,h⟩:=tube1 hm hH x
  obtain⟨K,hK⟩:=exists_pow_lt_of_lt_one hδ (by norm_num:(1/2:ℝ)<1)
  refine⟨U,hU,K,fun k hk=>?_⟩
  have hk':(1:ℝ)/2^k<δ:=by
   refine lt_of_le_of_lt ?_ hK
   rw[<-one_div_pow]
   exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
  have h2k:(0:ℝ)<2^k:=by positivity
  have hs:∀i:ℕ,i<2^k->((i:ℝ)/2^k)∈Icc (0:ℝ) 1:=by
   intro i hi
   refine⟨by positivity,?_⟩
   rw[div_le_one h2k]
   exact_mod_cast hi.le
  have d0:∀i:ℕ, |(i:ℝ)/2^k-i/2^k| <δ:=by intro i;simpa using hδ
  have d1:∀i:ℕ, |((i+1:ℕ):ℝ)/2^k-i/2^k| <δ:=by
   intro i
   have:((i+1:ℕ):ℝ)/2^k-i/2^k=1/2^k:=by push_cast;ring
   rw[this,abs_of_pos (by positivity)];exact hk'
  have d2:∀i:ℕ, |((2*i+1:ℕ):ℝ)/2^(k+1)-i/2^k| <δ:=by
   intro i
   have:((2*i+1:ℕ):ℝ)/2^(k+1)-i/2^k=1/2^k/2:=by
    push_cast;field_simp;ring
   rw[this,abs_of_pos (by positivity)]
   have:(0:ℝ)<1/2^k:=by positivity
   linarith
  constructor
  ·intro p hp
   refine pathSum_succ _ _ _ (fun i hi=>?_)
   obtain⟨W,hW,hin⟩:=h _ (hs i hi)
   exact hW _ (hin p hp _ (d0 i)) _ (hin p hp _ (d2 i)) _ (hin p hp _ (d1 i))
  ·intro p hp q hq
   unfold pathSum
   rw[<-FS.sum_sub_distrib]
   have:∀i∈FS.range (2^k),m (H (q,i/2^k)) (H (q,(i+1:ℕ)/2^k))-
     m (H (p,i/2^k)) (H (p,(i+1:ℕ)/2^k))=
     m (H (p,(i+1:ℕ)/2^k)) (H (q,(i+1:ℕ)/2^k))-
     m (H (p,i/2^k)) (H (q,i/2^k)):=by
    intro i hi
    obtain⟨W,hW,hin⟩:=h _ (hs i (FS.mem_range.mp hi))
    have e1:=hW _ (hin p hp _ (d0 i)) _ (hin q hq _ (d0 i)) _ (hin q hq _ (d1 i))
    have e2:=hW _ (hin p hp _ (d0 i)) _ (hin p hp _ (d1 i)) _ (hin q hq _ (d1 i))
    rw[<-e2] at e1
    rw[sub_eq_sub_iff_add_eq_add,add_comm,e1,add_comm]
   rw[FS.sum_congr rfl this,
    FS.sum_range_sub (fun i:ℕ=>m (H (p,(i:ℝ)/2^k)) (H (q,(i:ℝ)/2^k)))]
   simp
 have stab : ∀ x, ∃ v, ∃ K : ℕ, ∀ k ≥ K, pathSum m (fun t => H (x, t)) k = v := by
  intro x
  obtain⟨U,hU,K,hK⟩:=key x
  refine⟨pathSum m (fun t=>H (x,t)) K,K,fun k hk=>?_⟩
  induction k,hk using Nat.le_induction with
  | base=>rfl
  | succ k hk ih=>rw[(hK k hk).1 x (mn hU),ih]
 choose f K hf using stab
 refine⟨f,fun x=>?_,fun x hx=>?_⟩
 ·obtain⟨U,hU,K',hK'⟩:=key x
  refine⟨U,hU,fun p hp q hq=>?_⟩
  have:=(hK' (max K' (max (K p) (K q))) (le_max_left _ _)).2 p hp q hq
  rw[this,hf p _ ((le_max_left _ _).trans (le_max_right _ _)),
   hf q _ ((le_max_right _ _).trans (le_max_right _ _))]
 ·rw[<-hf x (K x) le_rfl]
  unfold pathSum
  refine FS.sum_eq_zero (fun i hi=>?_)
  have hi':=FS.mem_range.mp hi
  have h2k:(0:ℝ)<2^(K x):=by positivity
  show m (H (x,(i:ℝ)/2^K x)) (H (x,((i+1:ℕ):ℝ)/2^K x))=0
  have a1:=hx ((i:ℝ)/2^K x) ⟨by positivity,by rw[div_le_one h2k];exact_mod_cast hi'.le⟩
  have a2:=hx (((i+1:ℕ):ℝ)/2^K x) ⟨by positivity,by rw[div_le_one h2k];exact_mod_cast hi'⟩
  rw[a1,a2]
  obtain⟨U,hU,hg⟩:=hm (H (x,0))
  exact hg.refl (mn hU)
def Cob1 (m:Z->Z->G):Prop:=∃f:Z->G,∀z,∃U∈𝓝 z,∀p∈U,∀q∈U,m p q=f q-f p
lemma const_of_loc {V:Set Z} (hV:IsPreconnected V) {g:Z->G}
  (h:∀y∈V,∃W∈𝓝 y,∀a∈W∩V,g a=g y):∀a∈V,∀b∈V,g a=g b:=by
 letI:Ts G:=⊥
 haveI:DiscreteTopology G:=⟨rfl⟩
 have hc:ContinuousOn g V:=by
  intro y hy
  obtain⟨W,hW,hWg⟩:=h y hy
  refine(continuousWithinAt_const (b:=g y)).congr_of_eventuallyEq ?_ rfl
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨W,hW,hWg⟩
 intro a ha b hb
 exact hV.constant_of_mapsTo (T:=univ) (isDiscrete_univ_iff.mpr inferInstance) hc (fun _ _=>mem_univ _) ha hb
lemma cob_of_contract {m:Z->Z->G} (hm:Coc1 m) {H:Z× ℝ->Z} (hH:Ct H)
  (h1:∀z,H (z,1)=z) (z0:Z) (h0:∀z,H (z,0)=z0):Cob1 m:=by
 obtain⟨f,hf,-⟩:=HL hm hH
 refine⟨f,fun z=>?_⟩
 obtain⟨U,hU,h⟩:=hf z
 obtain⟨V,hV,hg⟩:=hm z0
 refine⟨U,hU,fun p hp q hq=>?_⟩
 have:=h p hp q hq
 rw[h1,h1,h0,h0,hg.refl (mn hV),sub_zero] at this
 exact this
def LNS (S:Set M):Prop:=
 ∀p,∀U∈𝓝 p,∃V∈𝓝 p,V⊆U∧(V\S).Nonempty∧IsPreconnected (V\S)
lemma RS0 {S:Set M} (hS:LNS S) {m:M->M->G} (hm:Coc1 m) {f:M->G}
  (hf:∀y∉S,∃W∈𝓝 y,∀a∈W\S,∀b∈W\S,m a b=f b-f a):Cob1 m:=by
 have key:∀p,∃c:G,∃V∈𝓝 p,Good m V∧∀b∈V\S,f b=c+m p b:=by
  intro p
  obtain⟨U,hU,hg⟩:=hm p
  obtain⟨V,hV,hVU,⟨b0,hb0⟩,hVc⟩:=hS p U hU
  have hpU:=mn hU
  have hc:=const_of_loc hVc (g:=fun b=>f b-m p b) (by
   intro y hy
   obtain⟨W,hW,hWf⟩:=hf y hy.2
   refine⟨W,hW,fun a ha=>?_⟩
   have e1:=hWf y ⟨mn hW,hy.2⟩ a ⟨ha.1,ha.2.2⟩
   have e2:=hg p hpU y (hVU hy.1) a (hVU ha.2.1)
   show f a-m p a=f y-m p y
   rw[<-e2,e1];abel)
  refine⟨f b0-m p b0,V,hV,hg.mono hVU,fun b hb=>?_⟩
  have:f b-m p b=f b0-m p b0:=hc b hb b0 hb0
  rw[<-this];abel
 choose c V hV hg hc using key
 refine⟨c,fun z=>⟨interior (V z),interior_mem_nhds.mpr (hV z),?_⟩⟩
 have key2:∀p∈interior (V z),c p=c z+m z p:=by
  intro p hp
  obtain⟨V',hV',hsub,⟨b,hb⟩,-⟩:=hS p (V z∩V p) (iM (mi.mp hp) (hV p))
  have e1:=hc z b ⟨(hsub hb.1).1,hb.2⟩
  have e2:=hc p b ⟨(hsub hb.1).2,hb.2⟩
  have e3:=hg z z (mn (hV z)) p (iS hp) b (hsub hb.1).1
  rw[e1,<-e3] at e2
  have:c z+m z p+m p b=c p+m p b:=by rw[<-e2];abel
  exact(add_right_cancel this).symm
 intro p hp q hq
 rw[key2 p hp,key2 q hq]
 have:=hg z z (mn (hV z)) p (iS hp) q (iS hq)
 rw[<-this];abel
end one
section ext
variable{M G:Type*} [PseudoMetricSpace M] [CompactSpace M] [AG G]
lemma RSext {S:Set M} (hS:LNS S) (hSc:IsClosed S) {m:M->M->G}
  (hm:∀p:M,∃U∈𝓝 p,∃f:M->G,∀y∈U\S,∃W∈𝓝 y,∀a∈W\S,∀b∈W\S,
   m a b=f b-f a):
  ∃m':M->M->G,Coc1 m'∧∃h:M->G,∀y∉S,∃W∈𝓝 y,∀a∈W,∀b∈W,
   m a b=m' a b+(h b-h a):=by
 choose U' hU' f' hf' using hm
 obtain⟨tt,-,htt⟩:=isCompact_univ.elim_nhds_subcover (fun p=>interior (U' p))
  (fun p _=>interior_mem_nhds.mpr (hU' p))
 let U:tt->Set M:=fun p=>U' p
 let f:tt->M->G:=fun p=>f' p
 have hf:∀(p:tt),∀y∈U p\S,∃W∈𝓝 y,∀a∈W\S,∀b∈W\S,m a b=f p b-f p a:=
  fun p=>hf' p
 obtain⟨ρ,hρ,hleb⟩:=lebesgue_number_lemma_of_metric (s:=univ) (c:=fun p:tt=>interior (U p))
  isCompact_univ (fun p=>isOpen_interior)
  (fun p _=>by
   obtain⟨q,hq,hp⟩:=mem_iUnion₂.mp (htt (mem_univ p))
   exact mem_iUnion.mpr ⟨⟨q,hq⟩,hp⟩)
 choose i hi using fun p:M=>hleb p (mem_univ p)
 have hT:∀(a b:tt) (p:M),U a∈𝓝 p->U b∈𝓝 p->∃c:G,∃V∈𝓝 p,∀y∈V\S,f a y-f b y=c:=by
  intro a b p ha hb
  obtain⟨V,hV,hsub,⟨y0,hy0⟩,hc⟩:=hS p (U a∩U b) (iM ha hb)
  refine⟨f a y0-f b y0,V,hV,fun y hy=>?_⟩
  refine const_of_loc hc (g:=fun y=>f a y-f b y) ?_ y hy y0 hy0
  intro y hy
  obtain⟨W,hW,h1⟩:=hf a y ⟨(hsub hy.1).1,hy.2⟩
  obtain⟨W',hW',h2⟩:=hf b y ⟨(hsub hy.1).2,hy.2⟩
  refine⟨W∩W',iM hW hW',fun z hz=>?_⟩
  have e1:=h1 y ⟨mn hW,hy.2⟩ z ⟨hz.1.1,hz.2.2⟩
  have e2:=h2 y ⟨mn hW',hy.2⟩ z ⟨hz.1.2,hz.2.2⟩
  rw[e1] at e2
  show f a z-f b z=f a y-f b y
  rw[sub_eq_sub_iff_sub_eq_sub,e2]
 classical
 let T:tt->tt->M->G:=fun a b p=>if h:U a∈𝓝 p∧U b∈𝓝 p then(hT a b p h.1 h.2).choose else 0
 have hTs:∀a b p,U a∈𝓝 p->U b∈𝓝 p->∃V∈𝓝 p,∀y∈V\S,f a y-f b y=T a b p:=by
  intro a b p ha hb
  have:T a b p=(hT a b p ha hb).choose:=by simp[T,ha,hb]
  rw[this];exact(hT a b p ha hb).choose_spec
 have hTu:∀a b p c,U a∈𝓝 p->U b∈𝓝 p->(∃V∈𝓝 p,∀y∈V\S,f a y-f b y=c)->T a b p=c:=by
  rintro a b p c ha hb ⟨V,hV,h⟩
  obtain⟨V',hV',h'⟩:=hTs a b p ha hb
  obtain⟨V'',_,hsub,⟨y,hy⟩,-⟩:=hS p (V∩V') (iM hV hV')
  rw[<-h' y ⟨(hsub hy.1).2,hy.2⟩,h y ⟨(hsub hy.1).1,hy.2⟩]
 have hiU:∀p q,dist q p<ρ->U (i p)∈𝓝 q:=fun p q h=>
  mi.mp (hi p (Metric.mem_ball.mpr h))
 have hTl:∀a b p,U a∈𝓝 p->U b∈𝓝 p->∀ᶠ q in 𝓝 p,T a b q=T a b p:=by
  intro a b p ha hb
  obtain⟨V,hV,h⟩:=hTs a b p ha hb
  filter_upwards [eventually_mem_nhds_iff.mpr hV,eventually_mem_nhds_iff.mpr ha,
   eventually_mem_nhds_iff.mpr hb] with q h1 h2 h3
  exact hTu a b q _ h2 h3 ⟨V,h1,h⟩
 have hadd:∀a b c p,U a∈𝓝 p->U b∈𝓝 p->U c∈𝓝 p->T a b p+T b c p=T a c p:=by
  intro a b c p ha hb hc
  obtain⟨V,hV,h⟩:=hTs a b p ha hb
  obtain⟨V',hV',h'⟩:=hTs b c p hb hc
  refine(hTu a c p _ ha hc ⟨V∩V',iM hV hV',fun y hy=>?_⟩).symm
  rw[<-h y ⟨hy.1.1,hy.2⟩,<-h' y ⟨hy.1.2,hy.2⟩];abel
 have hN:∀z,∃N∈𝓝 z,∀p∈N,U (i p)∈𝓝 z∧dist p z<ρ/2∧∀a b,U a∈𝓝 z->U b∈𝓝 z->T a b p=T a b z:=by
  intro z
  have h1:∀ᶠ p in 𝓝 z,∀a b,U a∈𝓝 z->U b∈𝓝 z->T a b p=T a b z:=by
   rw[eventually_all];intro a
   rw[eventually_all];intro b
   by_cases ha:U a∈𝓝 z
   ·by_cases hb:U b∈𝓝 z
    ·filter_upwards [hTl a b z ha hb] with q hq _ _ using hq
    ·exact Eventually.of_forall (fun _ _ h=>absurd h hb)
   ·exact Eventually.of_forall (fun _ h=>absurd h ha)
  refine⟨_,iM h1 (Metric.ball_mem_nhds z (half_pos hρ)),?_⟩
  rintro p ⟨hp1,hp2⟩
  have hp3:dist p z<ρ/2:=hp2
  exact⟨hiU p z (by rw[dc];linarith),hp3,hp1⟩
 refine⟨fun p q=>T (i p) (i q) p,?_,fun p=>f (i p) p,?_⟩
 ·intro z
  obtain⟨N,hN,h⟩:=hN z
  refine⟨N,hN,?_⟩
  intro p hp q hq r hr
  show T (i p) (i q) p+T (i q) (i r) q=T (i p) (i r) p
  rw[(h p hp).2.2 _ _ (h p hp).1 (h q hq).1,(h q hq).2.2 _ _ (h q hq).1 (h r hr).1,
   (h p hp).2.2 _ _ (h p hp).1 (h r hr).1]
  exact hadd _ _ _ _ (h p hp).1 (h q hq).1 (h r hr).1
 ·intro y hy
  obtain⟨N,hN,h⟩:=hN y
  have h1:∀a:tt,U a∈𝓝 y->∀ᶠ p in 𝓝 y,∀ᶠ q in 𝓝 y,p∉S->q∉S->m p q=f a q-f a p:=by
   intro a ha
   obtain⟨W,hW,h2⟩:=hf a y ⟨mn ha,hy⟩
   filter_upwards [hW] with p hp
   filter_upwards [hW] with q hq h3 h4 using h2 p ⟨hp,h3⟩ q ⟨hq,h4⟩
  have h2:∃W∈𝓝 y,∀a:tt,U a∈𝓝 y->∀p∈W\S,∀q∈W\S,m p q=f a q-f a p:=by
   have:∀a:tt,∃W∈𝓝 y,U a∈𝓝 y->∀p∈W\S,∀q∈W\S,m p q=f a q-f a p:=by
    intro a
    by_cases ha:U a∈𝓝 y
    ·obtain⟨W,hW,h2⟩:=hf a y ⟨mn ha,hy⟩
     exact⟨W,hW,fun _=>h2⟩
    ·exact⟨univ,univ_mem,fun h=>absurd h ha⟩
   choose W hW h3 using this
   exact⟨⋂ a,W a,iInter_mem.mpr hW,fun a ha p hp q hq=>
    h3 a ha p ⟨mem_iInter.mp hp.1 a,hp.2⟩ q ⟨mem_iInter.mp hq.1 a,hq.2⟩⟩
  obtain⟨W,hW,h3⟩:=h2
  refine⟨W∩N∩Sᶜ,iM (iM hW hN) (hSc.isOpen_compl.mem_nhds hy),?_⟩
  rintro p ⟨⟨hp,hpN⟩,hpS⟩ q ⟨⟨hq,hqN⟩,hqS⟩
  have e1:=h3 (i p) (h p hpN).1 p ⟨hp,hpS⟩ q ⟨hq,hqS⟩
  obtain⟨V,hV,hVe⟩:=hTs (i p) (i q) q (hiU p q (by
   have d1:=(h p hpN).2.1;have d2:=(h q hqN).2.1
   calc dist q p<=dist q y+dist p y:=dist_triangle_right _ _ _
    _<ρ:=by linarith)) (hiU q q (by simpa using hρ))
  have e2:=hVe q ⟨mn hV,hqS⟩
  show m p q=T (i p) (i q) p+(f (i q) q-f (i p) p)
  rw[(h p hpN).2.2 _ _ (h p hpN).1 (h q hqN).1,<-(h q hqN).2.2 _ _ (h p hpN).1 (h q hqN).1,<-e2,e1]
  abel
end ext
end Mo397765
namespace Mo397765
open Filter Topology Set Complex ComplexConjugate
abbrev S2:=OMA.S_mo_397765.Sphere
noncomputable def A (z:ℂ):ℝ:=arg z/(2*rp)
def IsI (r:ℝ):Prop:=∃n:ℤ,r=n
lemma IsI.add {r s:ℝ} (h:IsI r) (h':IsI s):IsI (r+s):=by
 obtain⟨n,rfl⟩:=h;obtain⟨m,rfl⟩:=h';exact⟨n+m,by push_cast;ring⟩
lemma IsI.sub {r s:ℝ} (h:IsI r) (h':IsI s):IsI (r-s):=by
 obtain⟨n,rfl⟩:=h;obtain⟨m,rfl⟩:=h';exact⟨n-m,by push_cast;ring⟩
lemma IsI.neg {r:ℝ} (h:IsI r):IsI (-r):=by
 obtain⟨n,rfl⟩:=h;exact⟨-n,by push_cast;ring⟩
lemma IsI.round {r:ℝ} (h:IsI r):((round r:ℤ):ℝ)=r:=by
 obtain⟨n,rfl⟩:=h;simp
lemma IsI.zero_of_lt {r:ℝ} (h:IsI r) (h': |r| <1):r=0:=by
 obtain⟨n,rfl⟩:=h
 have: |n| <1:=by exact_mod_cast h'
 rw[Int.abs_lt_one_iff] at this;simp[this]
lemma angle_int {r:ℝ} (h:((2*rp*r:ℝ):Real.Angle)=0):IsI r:=by
 rw[Real.Angle.coe_eq_zero_iff] at h
 obtain⟨n,hn⟩:=h
 refine⟨n,?_⟩
 have:=Real.pi_pos
 rw[zsmul_eq_mul] at hn
 have h2:(2*rp)*(r-n)=0:=by linarith
 rcases mul_eq_zero.mp h2 with h | h
 ·linarith
 ·linarith
lemma A_mul {z w:ℂ} (hz:z≠0) (hw:w≠0):IsI (A (z*w)-A z-A w):=by
 apply angle_int
 have h:=Cx.arg_mul_coe_angle hz hw
 have hp:=Real.pi_pos.ne'
 have:2*rp*(A (z*w)-A z-A w)=arg (z*w)-(arg z+arg w):=by
  unfold A;field_simp;ring
 rw[this,Real.Angle.coe_sub,h,Real.Angle.coe_add];simp
lemma A_conj {z:ℂ}:IsI (A (conj z)+A z):=by
 apply angle_int
 have h:=Cx.arg_conj_coe_angle z
 have hp:=Real.pi_pos.ne'
 have:2*rp*(A (conj z)+A z)=arg (conj z)+arg z:=by
  unfold A;field_simp
 rw[this,Real.Angle.coe_add,h];simp
lemma A_real_mul {r:ℝ} (hr:0<r) (z:ℂ):A (r*z)=A z:=by
 unfold A;rw[Cx.arg_real_mul z hr]
lemma A_ofReal {r:ℝ} (hr:0<=r):A (r:ℂ)=0:=by
 unfold A;rw[Cx.arg_ofReal_of_nonneg hr];simp
lemma A_abs_lt {z:ℂ} (h:0<z.re): |A z| <1/4:=by
 have h1:=(Cx.abs_arg_lt_pi_div_two_iff).mpr (Or.inl h)
 have hp:=Real.pi_pos
 unfold A
 rw[abs_div,abs_of_pos (by positivity:0<2*rp),div_lt_iff₀ (by positivity)]
 linarith
lemma A_cont {z:ℂ} (h:0<z.re):CT A z:=
 (Cx.continuousAt_arg (Or.inl h)).div_const _
noncomputable def sp (p:S2):ℂ× ℂ:=if p.1.2=-1 then(0,1) else((1+p.1.2:ℝ),p.1.1)
def hp (a b:ℂ× ℂ):ℂ:=conj a.1*b.1+conj a.2*b.2
def dt (a b:ℂ× ℂ):ℂ:=a.1*b.2-a.2*b.1
noncomputable def nq (a:ℂ× ℂ):ℝ:=normSq a.1+normSq a.2
lemma hp_conj (a b:ℂ× ℂ):hp a b=conj (hp b a):=by
 simp[hp];ring
lemma S2_eq (p:S2):p.1.1.re^2+p.1.1.im^2+p.1.2^2=1:=by
 have:=p.2;rw[normSq_apply] at this;nlinarith
lemma S2_south {p:S2} (h:p.1.2=-1):p.1.1=0:=by
 have:=p.2;rw[h] at this
 have h2:normSq p.1.1=0:=by linarith
 exact normSq_eq_zero.mp h2
lemma S2_h_gt {p:S2} (h:p.1.2≠-1):0<1+p.1.2:=by
 have:=S2_eq p
 have h1:-1<=p.1.2:=by nlinarith[sq_nonneg p.1.1.re,sq_nonneg p.1.1.im]
 rcases h1.lt_or_eq with h2 | h2
 ·linarith
 ·exact absurd h2.symm h
noncomputable def nn (p:S2):ℝ:=nq (sp p)
lemma nn_pos (p:S2):0<nn p:=by
 unfold nn nq sp
 split_ifs with h
 ·simp
 ·have:=S2_h_gt h
  have h1:0<normSq ((1+p.1.2:ℝ):ℂ):=by rw[normSq_ofReal];positivity
  have h2:=normSq_nonneg p.1.1
  simp only;linarith
noncomputable def pj (p:S2):Matrix (Fin 2) (Fin 2) ℂ:=
 !![((1+p.1.2:ℝ):ℂ)/2,conj p.1.1/2;p.1.1/2,((1-p.1.2:ℝ):ℂ)/2]
lemma pj_spec (p:S2):(sp p).1*conj (sp p).1=nn p*pj p 0 0∧
  (sp p).1*conj (sp p).2=nn p*pj p 0 1∧
  (sp p).2*conj (sp p).1=nn p*pj p 1 0∧(sp p).2*conj (sp p).2=nn p*pj p 1 1:=by
 unfold nn nq sp pj
 split_ifs with h
 ·have h0:=S2_south h
  simp[h,h0]
 ·have hc:conj p.1.1*p.1.1=1-(p.1.2:ℂ)^2:=by
   have:=p.2
   rw[mul_comm,mul_conj]
   have h2:normSq p.1.1=1-p.1.2^2:=by linarith
   rw[h2];push_cast;ring
  have hs:((normSq ((1+p.1.2:ℝ):ℂ)+normSq p.1.1:ℝ):ℂ)=2*(1+p.1.2):=by
   have:=p.2
   rw[normSq_ofReal]
   have h2:normSq p.1.1=1-p.1.2^2:=by linarith
   rw[h2];push_cast;ring
  simp only[hs]
  refine⟨?_,?_,?_,?_⟩
  ·simp;ring
  ·simp;ring
  ·simp;ring
  ·simp only[Matrix.cons_val',Matrix.cons_val_one,Matrix.cons_val_fin_one,Matrix.of_apply]
   rw[mul_comm,hc];push_cast;ring
noncomputable def T3 (a b c:S2):ℂ:=(pj a*pj b*pj c).trace
lemma br_eq (a b c:S2):hp (sp a) (sp b)*hp (sp b) (sp c)*hp (sp c) (sp a)=
  ((nn a*nn b*nn c:ℝ):ℂ)*T3 a b c:=by
 obtain⟨a1,a2,a3,a4⟩:=pj_spec a
 obtain⟨b1,b2,b3,b4⟩:=pj_spec b
 obtain⟨c1,c2,c3,c4⟩:=pj_spec c
 have:((nn a*nn b*nn c:ℝ):ℂ)*T3 a b c=
   (Matrix.trace ((nn a•pj a)*(nn b•pj b)*(nn c•pj c))):=by
  unfold T3
  simp only[Matrix.smul_mul,Matrix.mul_smul,Matrix.trace_smul,Cx.real_smul]
  push_cast;ring
 rw[this]
 simp only[Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,Cx.real_smul]
 rw[<-a1,<-a2,<-a3,<-a4,<-b1,<-b2,<-b3,<-b4,<-c1,<-c2,<-c3,<-c4]
 unfold hp;ring
lemma T3_diag (a:S2):T3 a a a=1:=by
 have hc:conj a.1.1*a.1.1=1-(a.1.2:ℂ)^2:=by
  have:=a.2
  rw[mul_comm,mul_conj]
  have h2:normSq a.1.1=1-a.1.2^2:=by linarith
  rw[h2];push_cast;ring
 simp only[T3,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,pj,Matrix.of_apply,
  Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
 push_cast
 linear_combination (3/4:ℂ)*hc
lemma pj_cont (i j:Fin 2):Ct (fun p:S2=>pj p i j):=by
 have h1:Ct (fun p:S2=>p.1.1):=continuous_fst.comp continuous_subtype_val
 have h2:Ct (fun p:S2=>((p.1.2:ℝ):ℂ)):=
  Cx.continuous_ofReal.comp (cs.comp continuous_subtype_val)
 fin_cases i<;>fin_cases j<;>simp[pj]<;>fun_prop
noncomputable def T4 (x0 a0 x1 a1:S2):ℂ:=
 (pj a1*pj a0) 0 0*(pj x1*pj x0) 1 1-(pj a1*pj a0) 0 1*(pj x1*pj x0) 1 0-
 (pj a1*pj a0) 1 0*(pj x1*pj x0) 0 1+(pj a1*pj a0) 1 1*(pj x1*pj x0) 0 0
lemma dt_eq (x0 a0 x1 a1:S2):
  dt (sp a1) (sp x1)*conj (dt (sp a0) (sp x0))*hp (sp a1) (sp a0)*hp (sp x1) (sp x0)=
  ((nn a1*nn a0*nn x1*nn x0:ℝ):ℂ)*T4 x0 a0 x1 a1:=by
 obtain⟨a1',a2,a3,a4⟩:=pj_spec a0
 obtain⟨b1,b2,b3,b4⟩:=pj_spec a1
 obtain⟨c1,c2,c3,c4⟩:=pj_spec x0
 obtain⟨d1,d2,d3,d4⟩:=pj_spec x1
 have e:∀(p q:S2) (i j:Fin 2),((nn p:ℝ):ℂ)*((nn q:ℝ):ℂ)*(pj p*pj q) i j=
   (nn p*pj p i 0)*(nn q*pj q 0 j)+(nn p*pj p i 1)*(nn q*pj q 1 j):=by
  intro p q i j;simp only[Matrix.mul_apply,Fin.sum_univ_two];ring
 have:((nn a1*nn a0*nn x1*nn x0:ℝ):ℂ)*T4 x0 a0 x1 a1=
  ((nn a1:ℂ)*nn a0*(pj a1*pj a0) 0 0)*(nn x1*nn x0*(pj x1*pj x0) 1 1)-
  ((nn a1:ℂ)*nn a0*(pj a1*pj a0) 0 1)*(nn x1*nn x0*(pj x1*pj x0) 1 0)-
  ((nn a1:ℂ)*nn a0*(pj a1*pj a0) 1 0)*(nn x1*nn x0*(pj x1*pj x0) 0 1)+
  ((nn a1:ℂ)*nn a0*(pj a1*pj a0) 1 1)*(nn x1*nn x0*(pj x1*pj x0) 0 0):=by
  unfold T4;push_cast;ring
 rw[this]
 simp only[e]
 rw[<-a1',<-a2,<-a3,<-a4,<-b1,<-b2,<-b3,<-b4,<-c1,<-c2,<-c3,<-c4,<-d1,<-d2,<-d3,<-d4]
 unfold hp dt;simp;ring
lemma T4_diag (x a:S2):T4 x a x a=((((a.1.1-x.1.1).re^2+(a.1.1-x.1.1).im^2+(a.1.2-x.1.2)^2)/4:ℝ):ℂ):=by
 have h1:=S2_eq x
 have h2:=S2_eq a
 apply Cx.ext
 ·simp[T4,pj,Matrix.mul_apply,Fin.sum_univ_two,pow_two]
  nlinarith
 ·simp[T4,pj,Matrix.mul_apply,Fin.sum_univ_two,pow_two]
  ring
end Mo397765
namespace Mo397765
open Filter Topology Set Complex ComplexConjugate FreeAbelianGroup
lemma dl_len {X G:Type*} [AG G] {φ:Ls X->G} {n:ℕ} (h:∀l,l.length≠n->φ l=0)
  (l:Ls X) (hl:l.length≠n+1):dl φ l=0:=by
 refine lift_zero' (bd_mem l) ?_
 rintro m ⟨-,hm⟩
 exact h m (by omega)
lemma diag2 {P:Type*} [Ts P] {E:P->P->Prop} {p:P}
  (h:∀ᶠ q:P× P in 𝓝 (p,p),E q.1 q.2):∃U∈𝓝 p,∀q∈U,∀r∈U,E q r:=by
 rw[nhds_prod_eq,Filter.eventually_prod_iff] at h
 obtain⟨pa,ha,pb,hb,h⟩:=h
 exact⟨{x | pa x∧pb x},ha.and hb,fun q hq r hr=>h hq.1 hr.2⟩
lemma diag3 {P:Type*} [Ts P] {E:P->P->P->Prop} {p:P}
  (h:∀ᶠ q:P× P× P in 𝓝 (p,p,p),E q.1 q.2.1 q.2.2):
  ∃U∈𝓝 p,∀q∈U,∀r∈U,∀s∈U,E q r s:=by
 rw[nhds_prod_eq,Filter.eventually_prod_iff] at h
 obtain⟨pa,ha,pb,hb,h⟩:=h
 obtain⟨V,hV,h2⟩:=diag2 (E:=fun a b=>pb (a,b)) hb
 exact⟨{x | pa x∧x∈V},ha.and hV,fun q hq r hr s hs=>h hq.1 (h2 r hr.2 s hs.2)⟩
lemma hp_self (a:S2):hp (sp a) (sp a)=(nn a:ℂ):=by
 unfold hp nn nq;push_cast
 rw[<-mul_conj,<-mul_conj];ring
def Sm (V:Set S2):Prop:=∀a∈V,∀b∈V,∀c∈V,0<(T3 a b c).re
lemma Sm.mono {V W:Set S2} (h:Sm W) (hV:V⊆W):Sm V:=
 fun a ha b hb c hc=>h a (hV ha) b (hV hb) c (hV hc)
lemma Sm.ne {V:Set S2} (h:Sm V) {a b:S2} (ha:a∈V) (hb:b∈V):hp (sp a) (sp b)≠0:=by
 intro h0
 have h1:=br_eq a b a
 rw[h0,zero_mul,zero_mul] at h1
 have h2:=h a ha b hb a ha
 have h3:=nn_pos a
 have h4:=nn_pos b
 have h5:T3 a b a=0:=by
  rcases mul_eq_zero.mp h1.symm with h | h
  ·exact absurd (ofReal_eq_zero.mp h) (by positivity)
  ·exact h
 rw[h5] at h2;simp at h2
lemma T3_cont:Ct (fun q:S2× S2× S2=>T3 q.1 q.2.1 q.2.2):=by
 have h1:∀i j,Ct (fun q:S2× S2× S2=>pj q.1 i j):=fun i j=>
  (pj_cont i j).comp continuous_fst
 have h2:∀i j,Ct (fun q:S2× S2× S2=>pj q.2.1 i j):=fun i j=>
  (pj_cont i j).comp (continuous_fst.comp cs)
 have h3:∀i j,Ct (fun q:S2× S2× S2=>pj q.2.2 i j):=fun i j=>
  (pj_cont i j).comp (cs.comp cs)
 simp only[T3,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]
 fun_prop
lemma Sm_nhds (a:S2):∃U∈𝓝 a,Sm U:=by
 apply diag3 (E:=fun a b c=>0<(T3 a b c).re)
 have h:Ct (fun q:S2× S2× S2=>(T3 q.1 q.2.1 q.2.2).re):=Cx.continuous_re.comp T3_cont
 have:=h.tendsto (a,a,a)
 refine this.eventually (lt_mem_nhds ?_)
 simp[T3_diag]
noncomputable def ar (a b c:S2):ℝ:=A (T3 a b c)
noncomputable def ph (a b:S2):ℝ:=A (hp (sp b) (sp a))
lemma ph_self (a:S2):ph a a=0:=by
 unfold ph;rw[hp_self];exact A_ofReal (nn_pos a).le
lemma ph_ar {a b c:S2} (h1:hp (sp a) (sp b)≠0) (h2:hp (sp b) (sp c)≠0)
  (h3:hp (sp c) (sp a)≠0):IsI (ph a b+ph b c-ph a c+ar a b c):=by
 have e:=br_eq a b c
 have hN:(0:ℝ)<nn a*nn b*nn c:=by
  have:=nn_pos a;have:=nn_pos b;have:=nn_pos c;positivity
 have k1:IsI (ph a b+A (hp (sp a) (sp b))):=by
  unfold ph;rw[hp_conj];exact A_conj
 have k2:IsI (ph b c+A (hp (sp b) (sp c))):=by
  unfold ph;rw[hp_conj];exact A_conj
 have k4:=A_mul (mul_ne_zero h1 h2) h3
 have k5:=A_mul h1 h2
 rw[e,A_real_mul hN] at k4
 have:=((k1.add k2).add k4).add k5
 convert this using 1
 unfold ph ar;ring
lemma ar_lt {V:Set S2} (h:Sm V) {a b c:S2} (ha:a∈V) (hb:b∈V) (hc:c∈V):
  |ar a b c| <1/4:=A_abs_lt (h a ha b hb c hc)
lemma ar_closed {V:Set S2} (h:Sm V) {a b c d:S2} (ha:a∈V) (hb:b∈V) (hc:c∈V)
  (hd:d∈V):ar b c d-ar a c d+ar a b d-ar a b c=0:=by
 apply IsI.zero_of_lt
 ·have e1:=ph_ar (h.ne hb hc) (h.ne hc hd) (h.ne hd hb)
  have e2:=ph_ar (h.ne ha hc) (h.ne hc hd) (h.ne hd ha)
  have e3:=ph_ar (h.ne ha hb) (h.ne hb hd) (h.ne hd ha)
  have e4:=ph_ar (h.ne ha hb) (h.ne hb hc) (h.ne hc ha)
  have:=((e1.sub e2).add e3).sub e4
  convert this using 1;ring
 ·have e1:=abs_lt.mp (ar_lt h hb hc hd)
  have e2:=abs_lt.mp (ar_lt h ha hc hd)
  have e3:=abs_lt.mp (ar_lt h ha hb hd)
  have e4:=abs_lt.mp (ar_lt h ha hb hc)
  rw[abs_lt];constructor<;>linarith[e1.1,e1.2,e2.1,e2.2,e3.1,e3.2,e4.1,e4.2]
lemma ar_deg1 (a b:S2):ar a a b=0:=by
 unfold ar
 have hN:(0:ℝ)<nn a*nn a*nn b:=by
  have:=nn_pos a;have:=nn_pos b;positivity
 rw[<-A_real_mul hN,<-br_eq,hp_self,hp_conj (sp b) (sp a),mul_assoc,mul_conj,<-ofReal_mul]
 exact A_ofReal (mul_nonneg (nn_pos a).le (normSq_nonneg _))
lemma ar_deg2 (a b:S2):ar a b b=0:=by
 unfold ar
 have hN:(0:ℝ)<nn a*nn b*nn b:=by
  have:=nn_pos a;have:=nn_pos b;positivity
 rw[<-A_real_mul hN,<-br_eq,hp_self,hp_conj (sp b) (sp a)]
 have:hp (sp a) (sp b)*(nn b:ℂ)*conj (hp (sp a) (sp b))=
   ((nn b*normSq (hp (sp a) (sp b)):ℝ):ℂ):=by push_cast;rw[<-mul_conj];ring
 rw[this]
 exact A_ofReal (mul_nonneg (nn_pos b).le (normSq_nonneg _))
noncomputable def dts (p:S2× S2):ℂ:=
 if dt (sp p.2) (sp p.1)=0 then 1 else dt (sp p.2) (sp p.1)
lemma dts_ne (p:S2× S2):dts p≠0:=by
 unfold dts;split_ifs with h
 ·exact one_ne_zero
 ·exact h
noncomputable def XX (p q:S2× S2):ℝ:=
 A (dts q*conj (dts p)*hp (sp q.2) (sp p.2)*hp (sp q.1) (sp p.1))
lemma XX_mod {p q:S2× S2} (h1:hp (sp q.1) (sp p.1)≠0) (h2:hp (sp q.2) (sp p.2)≠0):
  IsI (XX p q-(A (dts q)-A (dts p)+ph p.2 q.2+ph p.1 q.1)):=by
 have hp0:=dts_ne p
 have hq0:=dts_ne q
 have hc:conj (dts p)≠0:=by simpa using hp0
 have e1:=A_mul (mul_ne_zero (mul_ne_zero hq0 hc) h2) h1
 have e2:=A_mul (mul_ne_zero hq0 hc) h2
 have e3:=A_mul hq0 hc
 have e4:=A_conj (z:=dts p)
 have:=((e1.add e2).add e3).add e4
 convert this using 1
 unfold XX ph;ring
lemma XX_self (p:S2× S2):XX p p=0:=by
 unfold XX
 rw[mul_conj,hp_self,hp_self,<-ofReal_mul,<-ofReal_mul]
 exact A_ofReal (mul_nonneg (mul_nonneg (normSq_nonneg _) (nn_pos _).le) (nn_pos _).le)
noncomputable def ww (p q r:S2× S2):ℝ:=
 XX p q+XX q r-XX p r+ar p.2 q.2 r.2+ar p.1 q.1 r.1
def SmL (l:Ls (S2× S2)):Prop:=
 ∃V W:Set S2,Sm V∧Sm W∧∀p∈l,p.1∈V∧p.2∈W
lemma ww_int {p q r:S2× S2} (h:SmL [p,q,r]):IsI (ww p q r):=by
 obtain⟨V,W,hV,hW,h⟩:=h
 have a:=h p (by simp);have b:=h q (by simp);have c:=h r (by simp)
 have e1:=XX_mod (hV.ne b.1 a.1) (hW.ne b.2 a.2)
 have e2:=XX_mod (hV.ne c.1 b.1) (hW.ne c.2 b.2)
 have e3:=XX_mod (hV.ne c.1 a.1) (hW.ne c.2 a.2)
 have e4:=ph_ar (hV.ne a.1 b.1) (hV.ne b.1 c.1) (hV.ne c.1 a.1)
 have e5:=ph_ar (hW.ne a.2 b.2) (hW.ne b.2 c.2) (hW.ne c.2 a.2)
 have:=(((e1.add e2).sub e3).add e4).add e5
 convert this using 1
 unfold ww;ring
noncomputable def u1:Ls (S2× S2)->ℤ
 | [p,q,r]=>round (ww p q r)
 | _=>0
lemma u1_len (l:Ls (S2× S2)) (h:l.length≠3):u1 l=0:=by
 match l with
 | []=>rfl
 | [_]=>rfl
 | [_,_]=>rfl
 | [_,_,_]=>simp at h
 | _::_::_::_::_=>rfl
lemma u1_cast {p q r:S2× S2} (h:SmL [p,q,r]):(u1 [p,q,r]:ℝ)=ww p q r:=
 (ww_int h).round
lemma SmL.sub {l m:Ls (S2× S2)} (h:SmL l) (hm:∀p∈m,p∈l):SmL m:=by
 obtain⟨V,W,hV,hW,h⟩:=h
 exact⟨V,W,hV,hW,fun p hp=>h p (hm p hp)⟩
lemma len3 {X:Type*} {l:Ls X} (h:l.length=3):∃a b c,l=[a,b,c]:=by
 match l,h with
 | [a,b,c],_=>exact⟨a,b,c,rfl⟩
lemma len4 {X:Type*} {l:Ls X} (h:l.length=4):∃a b c d,l=[a,b,c,d]:=by
 match l,h with
 | [a,b,c,d],_=>exact⟨a,b,c,d,rfl⟩
lemma u1_coc {l:Ls (S2× S2)} (h:SmL l):dl u1 l=0:=by
 by_cases hl:l.length=4
 swap
 ·exact dl_len u1_len l hl
 obtain⟨p,q,r,s,rfl⟩:=len4 hl
 have h1:SmL [q,r,s]:=h.sub (by simp+contextual)
 have h2:SmL [p,r,s]:=h.sub (by simp+contextual [or_imp])
 have h3:SmL [p,q,s]:=h.sub (by simp+contextual [or_imp])
 have h4:SmL [p,q,r]:=h.sub (by simp+contextual [or_imp])
 simp only[dl_cons,dl_nil]
 have:((u1 [q,r,s]-(u1 [p,r,s]-(u1 [p,q,s]-(u1 [p,q,r]-0))):ℤ):ℝ)=0:=by
  push_cast
  rw[u1_cast h1,u1_cast h2,u1_cast h3,u1_cast h4]
  obtain⟨V,W,hV,hW,h⟩:=h
  have a:=h p (by simp);have b:=h q (by simp);have c:=h r (by simp);have d:=h s (by simp)
  have e1:=ar_closed hV a.1 b.1 c.1 d.1
  have e2:=ar_closed hW a.2 b.2 c.2 d.2
  unfold ww;linarith
 exact_mod_cast this
lemma u1_nd:Nd u1:=by
 intro a x b
 by_cases hl:(a++x::x::b).length=3
 swap
 ·exact u1_len _ hl
 simp at hl
 rcases a with _ | ⟨y,a⟩
 ·simp at hl
  obtain⟨y,rfl⟩:=Ls.length_eq_one_iff.mp hl
  show round (ww x x y)=0
  unfold ww;rw[XX_self,ar_deg1,ar_deg1];simp
 ·simp at hl
  have ha:a=[]:=Lz.mp (by omega)
  have hb:b=[]:=Lz.mp (by omega)
  subst ha;subst hb
  show round (ww y x x)=0
  unfold ww;rw[XX_self,ar_deg2,ar_deg2];simp
lemma dt_ne {x a:S2} (h:x≠a):dt (sp a) (sp x)≠0:=by
 intro h0
 have e:=dt_eq x a x a
 rw[h0,T4_diag] at e
 simp only[zero_mul] at e
 have:=nn_pos x;have:=nn_pos a
 have e2:(nn a*nn a*nn x*nn x)*(((a.1.1-x.1.1).re^2+(a.1.1-x.1.1).im^2+
   (a.1.2-x.1.2)^2)/4)=0:=by exact_mod_cast e.symm
 have e3:(a.1.1-x.1.1).re^2+(a.1.1-x.1.1).im^2+(a.1.2-x.1.2)^2=0:=by
  rcases mul_eq_zero.mp e2 with h | h
  ·exact absurd h (by positivity)
  ·linarith
 have f1:(a.1.1-x.1.1).re=0:=by nlinarith[sq_nonneg (a.1.1-x.1.1).im,sq_nonneg (a.1.2-x.1.2),sq_nonneg (a.1.1-x.1.1).re]
 have f2:(a.1.1-x.1.1).im=0:=by nlinarith[sq_nonneg (a.1.1-x.1.1).im,sq_nonneg (a.1.2-x.1.2),sq_nonneg (a.1.1-x.1.1).re]
 have f3:(a.1.2-x.1.2)=0:=by nlinarith[sq_nonneg (a.1.1-x.1.1).im,sq_nonneg (a.1.2-x.1.2),sq_nonneg (a.1.1-x.1.1).re]
 apply h
 apply St.ext
 apply pE
 ·have:a.1.1-x.1.1=0:=Cx.ext f1 f2
  exact(sub_eq_zero.mp this).symm
 ·linarith
lemma XX_T4 {p q:S2× S2} (hp:p.1≠p.2) (hq:q.1≠q.2):XX p q=A (T4 p.1 p.2 q.1 q.2):=by
 unfold XX dts
 rw[if_neg (dt_ne hp),if_neg (dt_ne hq),dt_eq]
 apply A_real_mul
 have:=nn_pos p.1;have:=nn_pos p.2;have:=nn_pos q.1;have:=nn_pos q.2
 positivity
lemma T4_cont:Ct (fun q:(S2× S2)× (S2× S2)=>T4 q.1.1 q.1.2 q.2.1 q.2.2):=by
 have h1:∀i j,Ct (fun q:(S2× S2)× (S2× S2)=>pj q.1.1 i j):=fun i j=>
  (pj_cont i j).comp (continuous_fst.comp continuous_fst)
 have h2:∀i j,Ct (fun q:(S2× S2)× (S2× S2)=>pj q.1.2 i j):=fun i j=>
  (pj_cont i j).comp (cs.comp continuous_fst)
 have h3:∀i j,Ct (fun q:(S2× S2)× (S2× S2)=>pj q.2.1 i j):=fun i j=>
  (pj_cont i j).comp (continuous_fst.comp cs)
 have h4:∀i j,Ct (fun q:(S2× S2)× (S2× S2)=>pj q.2.2 i j):=fun i j=>
  (pj_cont i j).comp (cs.comp cs)
 simp only[T4,Matrix.mul_apply,Fin.sum_univ_two]
 fun_prop
lemma small_A {P:Type*} [Ts P] {f:P->ℂ} (hf:Ct f) {p:P} {r:ℝ}
  (hr:0<r) (h:f p=r):∀ᶠ q in 𝓝 p, |A (f q)| <1/8:=by
 have h1:CT (fun q=> |A (f q)|) p:=by
  have h2:CT A (f p):=A_cont (by rw[h];simpa using hr)
  exact(CT.comp h2 hf.continuousAt).abs
 have h3: |A (f p)| =0:=by rw[h,A_ofReal hr.le];simp
 exact h1.eventually (gt_mem_nhds (by simp only[h3];norm_num))
lemma u1_far {p:S2× S2} (h:p.1≠p.2):
  ∃U∈𝓝 p,∀l:Ls (S2× S2),(∀q∈l,q∈U)->u1 l=0:=by
 obtain⟨U1,hU1,k1⟩:=diag2 (E:=fun q r:S2× S2=> |A (T4 q.1 q.2 r.1 r.2)| <1/8) (p:=p) (by
  refine small_A T4_cont (r:=((p.2.1.1-p.1.1.1).re^2+(p.2.1.1-p.1.1.1).im^2+(p.2.1.2-p.1.1.2)^2)/4) ?_ (T4_diag _ _)
  by_contra hc
  have hc2:((p.2.1.1-p.1.1.1).re^2+(p.2.1.1-p.1.1.1).im^2+(p.2.1.2-p.1.1.2)^2)/4=0:=
   le_antisymm (not_lt.mp hc) (by positivity)
  have e:=dt_eq p.1 p.2 p.1 p.2
  rw[T4_diag,hc2] at e
  simp only[ofReal_zero,mul_zero,hp_self] at e
  have h1:=dt_ne h
  have h3:(nn p.1:ℂ)≠0:=ofReal_ne_zero.mpr (nn_pos _).ne'
  have h4:(nn p.2:ℂ)≠0:=ofReal_ne_zero.mpr (nn_pos _).ne'
  have h5:conj (dt (sp p.2) (sp p.1))≠0:=by simpa using h1
  exact(mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h5) h4) h3) e)
 have ha:∀a:S2,∃U∈𝓝 a,∀q∈U,∀r∈U,∀s∈U, |ar q r s| <1/8:=fun a=>
  diag3 (E:=fun q r s=> |ar q r s| <1/8)
   (small_A T3_cont (r:=1) one_pos (by simp[T3_diag]))
 obtain⟨U2,hU2,k2⟩:=ha p.1
 obtain⟨U3,hU3,k3⟩:=ha p.2
 obtain⟨U4,hU4,k4⟩:=Sm_nhds p.1
 obtain⟨U5,hU5,k5⟩:=Sm_nhds p.2
 have hne:{q:S2× S2 | q.1≠q.2}∈𝓝 p:=
  (isOpen_ne_fun continuous_fst cs).mem_nhds h
 refine⟨U1∩((pF ⁻¹' (U2∩U4))∩(pd ⁻¹' (U3∩U5)))∩{q | q.1≠q.2},?_,?_⟩
 ·refine iM (iM hU1 (iM ?_ ?_)) hne
  ·exact continuous_fst.continuousAt.preimage_mem_nhds (iM hU2 hU4)
  ·exact cs.continuousAt.preimage_mem_nhds (iM hU3 hU5)
 intro l hl
 by_cases h3:l.length=3
 swap
 ·exact u1_len l h3
 obtain⟨a,b,c,rfl⟩:=len3 h3
 have ha:=hl a (by simp);have hb:=hl b (by simp);have hc:=hl c (by simp)
 obtain⟨⟨a1,a2,a3⟩,a4⟩:=ha
 obtain⟨⟨b1,b2,b3⟩,b4⟩:=hb
 obtain⟨⟨c1,c2,c3⟩,c4⟩:=hc
 have hs:SmL [a,b,c]:=⟨U4,U5,k4,k5,by
  intro q hq;have:=hl q hq;exact⟨this.1.2.1.2,this.1.2.2.2⟩⟩
 have hw:=u1_cast hs
 have:(u1 [a,b,c]:ℝ)=0:=by
  apply IsI.zero_of_lt ⟨_,rfl⟩
  rw[hw];unfold ww
  rw[XX_T4 a4 b4,XX_T4 b4 c4,XX_T4 a4 c4]
  have e1:=abs_lt.mp (k1 a a1 b b1)
  have e2:=abs_lt.mp (k1 b b1 c c1)
  have e3:=abs_lt.mp (k1 a a1 c c1)
  have e4:=abs_lt.mp (k2 _ a2.1 _ b2.1 _ c2.1)
  have e5:=abs_lt.mp (k3 _ a3.1 _ b3.1 _ c3.1)
  rw[abs_lt];constructor<;>linarith[e1.1,e1.2,e2.1,e2.2,e3.1,e3.2,e4.1,e4.2,e5.1,e5.2]
 exact_mod_cast this
noncomputable def GG (o:S2) (p:S2× S2):ℝ:=A (dts p)-A (dts (o,p.2))-A (dts (p.1,o))
noncomputable def N1 (o:S2):Ls (S2× S2)->ℤ
 | [p,q]=>round (XX p q-XX (o,p.2) (o,q.2)-XX (p.1,o) (q.1,o)-(GG o q-GG o p))
 | _=>0
lemma N1_len (o:S2) (l:Ls (S2× S2)) (h:l.length≠2):N1 o l=0:=by
 match l with
 | []=>rfl
 | [_]=>rfl
 | [_,_]=>simp at h
 | _::_::_::_=>rfl
lemma N1_cast (o:S2) {p q:S2× S2} (h:SmL [p,q]):(N1 o [p,q]:ℝ)=
  XX p q-XX (o,p.2) (o,q.2)-XX (p.1,o) (q.1,o)-(GG o q-GG o p):=by
 apply IsI.round
 obtain⟨V,W,hV,hW,h⟩:=h
 have a:=h p (by simp);have b:=h q (by simp)
 have h0:hp (sp o) (sp o)≠0:=by rw[hp_self];exact ofReal_ne_zero.mpr (nn_pos _).ne'
 have e1:=XX_mod (hV.ne b.1 a.1) (hW.ne b.2 a.2)
 have e2:=XX_mod (p:=(o,p.2)) (q:=(o,q.2)) h0 (hW.ne b.2 a.2)
 have e3:=XX_mod (p:=(p.1,o)) (q:=(q.1,o)) (hV.ne b.1 a.1) h0
 have:=(e1.sub e2).sub e3
 convert this using 1
 simp only[ph_self]
 unfold GG;ring
lemma SmL.fst {l:Ls (S2× S2)} (h:SmL l) (o:S2):SmL (l.map (fun p=>(p.1,o))):=by
 obtain⟨V,W,hV,hW,h⟩:=h
 refine⟨V,{o},hV,?_,?_⟩
 ·rintro a rfl b rfl c rfl;simp[T3_diag]
 ·intro p hp;obtain⟨q,hq,rfl⟩:=Lm.mp hp;exact⟨(h q hq).1,rfl⟩
lemma SmL.snd {l:Ls (S2× S2)} (h:SmL l) (o:S2):SmL (l.map (fun p=>(o,p.2))):=by
 obtain⟨V,W,hV,hW,h⟩:=h
 refine⟨{o},W,?_,hW,?_⟩
 ·rintro a rfl b rfl c rfl;simp[T3_diag]
 ·intro p hp;obtain⟨q,hq,rfl⟩:=Lm.mp hp;exact⟨rfl,(h q hq).2⟩
lemma ar_same (o:S2):ar o o o=0:=ar_deg1 o o
lemma u1_split (o:S2) {l:Ls (S2× S2)} (h:SmL l):
  u1 l=u1 (l.map (fun p=>(o,p.2)))+u1 (l.map (fun p=>(p.1,o)))+dl (N1 o) l:=by
 by_cases hl:l.length=3
 swap
 ·rw[u1_len l hl,u1_len _ (by simpa using hl),u1_len _ (by simpa using hl),dl_len (N1_len o) l hl];simp
 obtain⟨p,q,r,rfl⟩:=len3 hl
 have h1:SmL [q,r]:=h.sub (by simp+contextual)
 have h2:SmL [p,r]:=h.sub (by simp+contextual [or_imp])
 have h3:SmL [p,q]:=h.sub (by simp+contextual [or_imp])
 simp only[dl_cons,dl_nil]
 have k1:=h.fst o
 have k2:=h.snd o
 simp only[Lc,Ls.map_nil] at k1 k2 ⊢
 have:((u1 [p,q,r]:ℤ):ℝ)=((u1 [(o,p.2),(o,q.2),(o,r.2)]+u1 [(p.1,o),(q.1,o),(r.1,o)]+
   (N1 o [q,r]-(N1 o [p,r]-(N1 o [p,q]-0))):ℤ):ℝ):=by
  push_cast
  rw[u1_cast h,u1_cast k1,u1_cast k2,N1_cast o h1,N1_cast o h2,N1_cast o h3]
  unfold ww;simp only[ar_same];ring
 exact_mod_cast this
noncomputable def arL:Ls S2->ℝ
 | [a,b,c]=>ar a b c
 | _=>0
noncomputable def XL (x:S2):Ls S2->ℝ
 | [a,b]=>XX (x,a) (x,b)
 | _=>0
lemma u1_int (x:S2) {c:Ch S2} (hc:D c=0)
  (hs:c∈Sup (fun l=>l.length=3∧∃V,Sm V∧∀a∈l,a∈V)):
  ((lift (fun l=>u1 (l.map (fun a=>(x,a)))) c:ℤ):ℝ)=lift arL c:=by
 have h1:((lift (fun l=>u1 (l.map (fun a=>(x,a)))) c:ℤ):ℝ)=
   lift (fun l=>((u1 (l.map (fun a=>(x,a))):ℤ):ℝ)) c:=
  (lift_homf (Int.castAddHom ℝ) _ c).symm
 have h2:lift (fun l=>((u1 (l.map (fun a=>(x,a))):ℤ):ℝ)) c=
   lift (fun l=>dl (XL x) l+arL l) c:=by
  refine lift_congr hs ?_
  rintro l ⟨hl,V,hV,h⟩
  obtain⟨p,q,r,rfl⟩:=len3 hl
  have hs:SmL [(x,p),(x,q),(x,r)]:=by
   refine⟨{x},V,?_,hV,?_⟩
   ·rintro a rfl b rfl c rfl;simp[T3_diag]
   ·intro s hs
    simp only[Ls.mem_cons,Ls.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl<;>exact⟨rfl,h _ (by simp)⟩
  simp only[Lc,Ls.map_nil]
  rw[u1_cast hs]
  simp only[dl_cons,dl_nil,XL,arL,ww,ar_same]
  ring
 rw[h1,h2,lift_addf]
 have:lift (fun l=>dl (XL x) l) c=0:=by
  have:=lift_D (φ:=XL x) c
  rw[hc,mZ] at this
  exact this.symm
 rw[this,zero_add]
end Mo397765
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/839aa36b8f19578684280c9f5d1e719160886418/proofs/mo-416713.lean#L2660-L2741 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/839aa36b8f19578684280c9f5d1e719160886418/statements/mo-416713.lean
noncomputable section
namespace MO416713.SingChain
open CategoryTheory CategoryTheory.Limits TopologicalSpace Set Filter
open scoped BigOperators Topology
abbrev StdSimp (k:ℕ):Type:=stdSimplex ℝ (Fin (k+1))
abbrev Sing (k:ℕ) (X:Type) [Ts X]:Type:=C(StdSimp k,X)
abbrev SChain (k:ℕ) (X:Type) [Ts X]:Type:=Sing k X→₀ℤ
def faceMap {k:ℕ} (i:Fin (k+2)):C(StdSimp k,StdSimp (k+1)):=
 ⟨stdSimplex.map i.succAbove,stdSimplex.continuous_map i.succAbove⟩
def singFace {k:ℕ} {X:Type} [Ts X] (i:Fin (k+2))
  (σ:Sing (k+1) X):Sing k X:=
 σ.comp (faceMap i)
def singBoundary (k:ℕ) (X:Type) [Ts X]:
  SChain (k+1) X→ₗ[ℤ] SChain k X:=
 Fs.lift (SChain k X) ℤ (Sing (k+1) X) fun σ=>
  ∑i:Fin (k+2),(-1:ℤ)^i.val•fs (singFace i σ) 1
lemma singBoundary_single (k:ℕ) (X:Type) [Ts X]
  (σ:Sing (k+1) X) (c:ℤ):
  singBoundary k X (fs σ c)=
   c•∑i:Fin (k+2),(-1:ℤ)^i.val•fs (singFace i σ) 1:=by
 simp[singBoundary]
def singPush (k:ℕ) {X Y:Type} [Ts X] [Ts Y]
  (g:C(X,Y)):SChain k X→ₗ[ℤ] SChain k Y:=
 Fs.lmapDomain ℤ ℤ (fun σ:Sing k X=>g.comp σ)
@[simp]
lemma singPush_single (k:ℕ) {X Y:Type} [Ts X] [Ts Y]
  (g:C(X,Y)) (σ:Sing k X) (c:ℤ):
  singPush k g (fs σ c)=fs (g.comp σ) c:=
 Fs.mapDomain_single
@[simp]
lemma singPush_id (k:ℕ) (X:Type) [Ts X]:
  singPush k (ContinuousMap.id X)=LinearMap.id:=by
 ext σ c
 simp
def equivSing (k:ℕ) (X:Type) [Ts X]:
  (TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k))≃Sing k X where
 toFun s:=s.down.hom.comp ⟨ULift.up,continuous_uliftUp⟩
 invFun σ:=ULift.up (TopCat.ofHom (σ.comp ⟨ULift.down,continuous_uliftDown⟩))
 left_inv s:=by
  cases s with
  | up f=>
   congr 1
 right_inv σ:=by
  ext x
  rfl
lemma equivSing_δ (k:ℕ) (X:Type) [Ts X] (i:Fin (k+2))
  (s:(TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk (k+1)))):
  equivSing k X ((TopCat.toSSet.obj (TopCat.of X)).δ i s)=singFace i (equivSing (k+1) X s):=by
 ext x
 rfl
lemma equivSing_map (k:ℕ) {X Y:Type} [Ts X] [Ts Y]
  (g:C(X,Y))
  (s:(TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k))):
  equivSing k Y ((TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op (SimplexCategory.mk k)) s)=
   g.comp (equivSing k X s):=by
 ext x
 rfl
abbrev abComplex (X:Type) [Ts X]:ChainComplex Ac.{0} ℕ:=
 ((AlgebraicTopology.singularChainComplexFunctor Ac.{0}).obj
  (Ac.of ℤ)).obj (TopCat.of X)
abbrev abSimp (X:Type) [Ts X]:SimplicialObject Ac.{0}:=
 ((sigmaConst.comp (SimplicialObject.whiskering (Type 0) Ac.{0})).obj
  (Ac.of ℤ)).obj (TopCat.toSSet.obj (TopCat.of X))
abbrev abComplexMap {X Y:Type} [Ts X] [Ts Y]
  (g:C(X,Y)):abComplex X⟶abComplex Y:=
 ((AlgebraicTopology.singularChainComplexFunctor Ac.{0}).obj
  (Ac.of ℤ)).map (TopCat.ofHom g)
def abIota (k:ℕ) (X:Type) [Ts X]
  (s:(TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k))):
  Ac.of ℤ⟶(abComplex X).X k:=
 Sigma.ι (fun _=>Ac.of ℤ) s
lemma abComplex_hom_ext {k:ℕ} {X:Type} [Ts X] {M:Ac.{0}}
  {f g:(abComplex X).X k⟶M} (h:∀s,abIota k X s≫f=abIota k X s≫g):f=g:=
 Limits.Sigma.hom_ext _ _ h
def abHom (k:ℕ) (X:Type) [Ts X]:
  (abComplex X).X k⟶Ac.of (SChain k X):=
 Limits.Sigma.desc fun s=>
  Ac.ofHom (Fs.singleAddHom (equivSing k X s):ℤ→+SChain k X)
def abInv (k:ℕ) (X:Type) [Ts X]:
  Ac.of (SChain k X)⟶(abComplex X).X k:=
 Ac.ofHom (Fs.liftAddHom fun σ=>(abIota k X ((equivSing k X).symm σ)).hom)
lemma abIota_hom (k:ℕ) (X:Type) [Ts X]
  (s:(TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k))):
  abIota k X s≫abHom k X=
   Ac.ofHom (Fs.singleAddHom (equivSing k X s):ℤ→+SChain k X):=
 Limits.Sigma.ι_desc _ s
lemma abHom_inv (k:ℕ) (X:Type) [Ts X]:abHom k X≫abInv k X=𝟙 _:=by
 apply abComplex_hom_ext
 intro s
 rw[<-Category.assoc,abIota_hom,Category.comp_id]
 ext
 change Fs.liftAddHom _ (fs (equivSing k X s) (1:ℤ))=_
 simp
lemma abInv_hom (k:ℕ) (X:Type) [Ts X]:abInv k X≫abHom k X=𝟙 _:=by
 apply Ac.hom_ext
 apply Fs.addHom_ext
 intro σ x
 change abHom k X (Fs.liftAddHom _ (fs σ x))=fs σ x
 rw[Fs.liftAddHom_apply_single]
 have:=congrArg (fun φ=>φ x) (abIota_hom k X ((equivSing k X).symm σ))
 simpa using this
lemma abIota_desc_assoc {k m:ℕ} {X Y:Type} [Ts X] [Ts Y]
  (φ:(TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k))->
     (TopCat.toSSet.obj (TopCat.of Y)).obj (Opposite.op (SimplexCategory.mk m)))
  {M:Ac.{0}} (h:(abComplex Y).X m⟶M)
  (s:(TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk k))):
  abIota k X s≫
    (Limits.Sigma.desc (fun t=>Sigma.ι (fun _=>Ac.of ℤ) (φ t)):
     (abComplex X).X k⟶(abComplex Y).X m)≫h=
   abIota m Y (φ s)≫h:=
 Limits.Sigma.ι_desc_assoc (fun t=>Sigma.ι (fun _=>Ac.of ℤ) (φ t)) s h
lemma abHom_d (k:ℕ) (X:Type) [Ts X]:
  (abComplex X).d (k+1) k≫abHom k X=
   abHom (k+1) X≫Ac.ofHom (singBoundary k X).toAddMonoidHom:=by
 let δi:Fin (k+2)->((abComplex X).X (k+1)⟶(abComplex X).X k):=
  fun i=>(abSimp X).δ i
 have hd:(abComplex X).d (k+1) k=
   ∑i:Fin (k+2),(-1:ℤ)^i.val•δi i:=
  AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq (abSimp X) k
 have h1:∀(s:(TopCat.toSSet.obj (TopCat.of X)).obj (Opposite.op (SimplexCategory.mk (k+1))))
   (i:Fin (k+2)),
   abIota (k+1) X s≫δi i≫abHom k X=
   Ac.ofHom (Fs.singleAddHom (singFace i (equivSing (k+1) X s)):ℤ→+SChain k X):=by
  intro s i
  change abIota (k+1) X s≫
   (Limits.Sigma.desc (fun t=>Sigma.ι (fun _=>Ac.of ℤ)
    ((TopCat.toSSet.obj (TopCat.of X)).δ i t)):
    (abComplex X).X (k+1)⟶(abComplex X).X k)≫abHom k X=_
  rw[abIota_desc_assoc,abIota_hom,equivSing_δ]
 apply abComplex_hom_ext
 intro s
 rw[hd,Preadditive.sum_comp,Preadditive.comp_sum]
 have hsum:∑i:Fin (k+2),
    abIota (k+1) X s≫(((-1:ℤ)^i.val•δi i)≫abHom k X)=
   ∑i:Fin (k+2),(-1:ℤ)^i.val•
    Ac.ofHom (Fs.singleAddHom (singFace i (equivSing (k+1) X s)):ℤ→+SChain k X):=by
  refine FS.sum_congr rfl fun i _=>?_
  rw[Preadditive.zsmul_comp,Preadditive.comp_zsmul,h1]
 rw[hsum,<-Category.assoc,abIota_hom]
 apply Ac.hom_ext
 apply AM.ext_int
 let ev:(Ac.of ℤ⟶Ac.of (SChain k X))→+SChain k X:=
  {toFun:=fun f=>f.hom (1:ℤ),map_zero':=rfl,map_add':=fun _ _=>rfl}
 change ev _=singBoundary k X (fs (equivSing (k+1) X s) 1)
 rw[map_sum,singBoundary_single,one_smul]
 refine FS.sum_congr rfl fun i _=>?_
 rw[mz];rfl
lemma abHom_map (k:ℕ) {X Y:Type} [Ts X] [Ts Y] (g:C(X,Y)):
  (abComplexMap g).f k≫abHom k Y=abHom k X≫Ac.ofHom (singPush k g).toAddMonoidHom:=by
 apply abComplex_hom_ext
 intro s
 change abIota k X s≫
   (Limits.Sigma.desc (fun t=>Sigma.ι (fun _=>Ac.of ℤ)
    ((TopCat.toSSet.map (TopCat.ofHom g)).app (Opposite.op (SimplexCategory.mk k)) t)):
    (abComplex X).X k⟶(abComplex Y).X k)≫abHom k Y=_
 rw[abIota_desc_assoc,abIota_hom,<-Category.assoc,abIota_hom,equivSing_map]
 apply Ac.hom_ext
 apply AM.ext_int
 simp
lemma ab_pi_zero {X:Type} [Ts X] (n:ℕ) (z:(abComplex X).cycles n)
  (h:(abComplex X).homologyπ n z=0):
  ∃b:(abComplex X).X (n+1),(abComplex X).d (n+1) n b=(abComplex X).iCycles n z:=by
 let K:=abComplex X
 have hp:(ComplexShape.down ℕ).prev n=n+1:=(ComplexShape.down ℕ).prev_eq' rfl
 have ex:(ShortComplex.mk (K.toCycles (n+1) n) (K.homologyπ n) (by simp)).Exact:=
  ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel (n+1) n hp)
 rw[ShortComplex.ab_exact_iff] at ex
 obtain⟨b,hb⟩:=ex z h
 refine⟨b,?_⟩
 have:=congrArg (fun φ=>φ b) (K.toCycles_i (n+1) n)
 rw[<-this]
 change K.iCycles n (K.toCycles (n+1) n b)=K.iCycles n z
 rw[<-hb]
lemma bridge' {X Y:Type} [Ts X] [Ts Y] (F:C(X,Y))
  {a:(abComplex X).homology 2} (ha:AS.zmultiples a=⊤)
  {b:(abComplex Y).homology 2}
  (hb:(HomologicalComplex.homologyMap (abComplexMap F) 2).hom a=b+b)
  (z:SChain 2 X) (hz:singBoundary 1 X z=0):
  ∃(y:SChain 2 Y) (w:SChain 3 Y),singBoundary 1 Y y=0∧
   singPush 2 F z=y+y+singBoundary 2 Y w:=by
 let K:=abComplex X
 let L:=abComplex Y
 have hK:∀x:K.X 2,abInv 2 X (abHom 2 X x)=x:=fun x=>
  congrArg (fun φ=>φ x) (abHom_inv 2 X)
 have hL:∀x:L.X 2,abInv 2 Y (abHom 2 Y x)=x:=fun x=>
  congrArg (fun φ=>φ x) (abHom_inv 2 Y)
 have hK':∀x:SChain 2 X,abHom 2 X (abInv 2 X x)=x:=fun x=>
  congrArg (fun φ=>φ x) (abInv_hom 2 X)
 have hi:∀x:SChain 1 X,abHom 1 X (abInv 1 X x)=x:=fun x=>
  congrArg (fun φ=>φ x) (abInv_hom 1 X)
 have hi1:Function.Injective (abHom 1 X):=by
  intro x y h
  have h1:=congrArg (fun φ=>φ x) (abHom_inv 1 X)
  have h2:=congrArg (fun φ=>φ y) (abHom_inv 1 X)
  change abInv 1 X (abHom 1 X x)=x at h1
  change abInv 1 X (abHom 1 X y)=y at h2
  rw[<-h1,<-h2,h]
 have hd:K.d 2 1 (abInv 2 X z)=0:=by
  apply hi1
  have:=congrArg (fun φ=>φ (abInv 2 X z)) (abHom_d 1 X)
  change abHom 1 X (K.d 2 1 (abInv 2 X z))=singBoundary 1 X (abHom 2 X (abInv 2 X z)) at this
  rw[this,hK',hz,mZ]
 have hn:(ComplexShape.down ℕ).next 2=1:=(ComplexShape.down ℕ).next_eq' rfl
 let g:Ac.of ℤ⟶K.X 2:=Ac.ofHom (zmultiplesHom (K.X 2) (abInv 2 X z))
 have hg1:g.hom (1:ℤ)=abInv 2 X z:=one_zsmul (abInv 2 X z)
 have hg:g≫K.d 2 1=0:=by
  apply Ac.hom_ext
  apply AM.ext_int
  change K.d 2 1 (g.hom (1:ℤ))=0
  rw[hg1];exact hd
 let zc:K.cycles 2:=(K.liftCycles g 1 hn hg).hom (1:ℤ)
 have hzc:K.iCycles 2 zc=abInv 2 X z:=by
  have:=congrArg (fun φ=>φ.hom (1:ℤ)) (K.liftCycles_i g 1 hn hg)
  exact this.trans hg1
 have hmem:K.homologyπ 2 zc∈AS.zmultiples a:=by rw[ha];trivial
 obtain⟨k,hk⟩:=AS.mem_zmultiples_iff.mp hmem
 have hsurj:Function.Surjective (L.homologyπ 2):=(Ac.epi_iff_surjective _).mp inferInstance
 obtain⟨bc,hbc⟩:=hsurj b
 let f:=abComplexMap F
 have hnat:HomologicalComplex.homologyMap f 2 (K.homologyπ 2 zc)=
   L.homologyπ 2 (HomologicalComplex.cyclesMap f 2 zc):=
  congrArg (fun φ=>φ zc) (HomologicalComplex.homologyπ_naturality f 2)
 have hkb:HomologicalComplex.homologyMap f 2 (K.homologyπ 2 zc)=k•(b+b):=by
  rw[<-hk]
  change(HomologicalComplex.homologyMap f 2).hom (k•a)=_
  rw[mz]
  rw[hb]
 have hzero:L.homologyπ 2 (HomologicalComplex.cyclesMap f 2 zc-(k•bc+k•bc))=0:=by
  change(L.homologyπ 2).hom _=0
  rw[ms,ma,mz]
  change L.homologyπ 2 (HomologicalComplex.cyclesMap f 2 zc)-(k•L.homologyπ 2 bc+k•L.homologyπ 2 bc)=0
  rw[<-hnat,hkb,hbc,smul_add,sub_self]
 obtain⟨w,hw⟩:=ab_pi_zero 2 _ hzero
 refine⟨abHom 2 Y (k•L.iCycles 2 bc),abHom 3 Y w,?_,?_⟩
 ·have h1:=congrArg (fun φ=>φ (k•L.iCycles 2 bc)) (abHom_d 1 Y)
  change abHom 1 Y (L.d 2 1 (k•L.iCycles 2 bc))=singBoundary 1 Y (abHom 2 Y (k•L.iCycles 2 bc)) at h1
  rw[<-h1]
  have h2:L.d 2 1 (L.iCycles 2 bc)=0:=congrArg (fun φ=>φ bc) (L.iCycles_d 2 1)
  change(abHom 1 Y).hom ((L.d 2 1).hom (k•L.iCycles 2 bc))=0
  rw[mz]
  change(abHom 1 Y).hom (k•L.d 2 1 (L.iCycles 2 bc))=0
  rw[h2,smul_zero,mZ]
 ·have h1:=congrArg (fun φ=>φ w) (abHom_d 2 Y)
  change abHom 2 Y (L.d 3 2 w)=singBoundary 2 Y (abHom 3 Y w) at h1
  rw[<-h1,hw]
  have h3:L.iCycles 2 (HomologicalComplex.cyclesMap f 2 zc)=f.f 2 (K.iCycles 2 zc):=
   congrArg (fun φ=>φ zc) (HomologicalComplex.cyclesMap_i f 2)
  have h4:=congrArg (fun φ=>φ (abInv 2 X z)) (abHom_map 2 F)
  change abHom 2 Y (f.f 2 (abInv 2 X z))=singPush 2 F (abHom 2 X (abInv 2 X z)) at h4
  rw[hK'] at h4
  have h5:L.iCycles 2 (HomologicalComplex.cyclesMap f 2 zc-(k•bc+k•bc))=
    f.f 2 (abInv 2 X z)-(k•L.iCycles 2 bc+k•L.iCycles 2 bc):=by
   change(L.iCycles 2).hom _=_
   rw[ms,ma,mz]
   change L.iCycles 2 (HomologicalComplex.cyclesMap f 2 zc)-_=_
   rw[h3,hzc]
  rw[h5,<-h4]
  change _=(abHom 2 Y).hom _+(abHom 2 Y).hom _+(abHom 2 Y).hom _
  rw[ms,ma]
  change _=_+(abHom 2 Y (f.f 2 (abInv 2 X z))-_)
  abel
lemma bridge {X Y:Type} [Ts X] [Ts Y] (F:C(X,Y))
  {a:((AlgebraicTopology.singularHomologyFunctor Ac.{0} 2).obj (Ac.of ℤ)).obj (TopCat.of X)}
  (ha:AS.zmultiples a=⊤)
  {b:((AlgebraicTopology.singularHomologyFunctor Ac.{0} 2).obj (Ac.of ℤ)).obj (TopCat.of Y)}
  (hb:(((AlgebraicTopology.singularHomologyFunctor Ac.{0} 2).obj (Ac.of ℤ)).map
   (TopCat.ofHom F)).hom a=b+b)
  (z:SChain 2 X) (hz:singBoundary 1 X z=0):
  ∃(y:SChain 2 Y) (w:SChain 3 Y),singBoundary 1 Y y=0∧
   singPush 2 F z=y+y+singBoundary 2 Y w:=
 bridge' F ha hb z hz
end MO416713.SingChain
end
noncomputable section
namespace MO416713.MayerVietoris
open CategoryTheory TopologicalSpace Set Filter MO416713.SingChain
open scoped BigOperators Topology
abbrev AffSimp (k m:ℕ):Type:=Fin (k+1)->StdSimp m
abbrev AffChain (k m:ℕ):Type:=AffSimp k m→₀ℤ
def stdVerts (m:ℕ):AffSimp m m:=fun i=>
 ⟨fun j=>if j=i then 1 else 0,
  fun j=>by dsimp;split_ifs<;>norm_num,
  by simp⟩
def affFace {k m:ℕ} (i:Fin (k+2)) (v:AffSimp (k+1) m):AffSimp k m:=
 fun r=>v (i.succAbove r)
def affBoundary (k m:ℕ):AffChain (k+1) m→ₗ[ℤ] AffChain k m:=
 Fs.lift (AffChain k m) ℤ (AffSimp (k+1) m) fun v=>
  ∑i:Fin (k+2),(-1:ℤ)^i.val•fs (affFace i v) 1
lemma affBoundary_single (k m:ℕ) (v:AffSimp (k+1) m) (a:ℤ):
  affBoundary k m (fs v a)=
   a•∑i:Fin (k+2),(-1:ℤ)^i.val•fs (affFace i v) 1:=by
 simp[affBoundary]
def affBary {k m:ℕ} (v:AffSimp k m):StdSimp m:=
 ⟨fun j=>(∑r:Fin (k+1),(v r).1 j)/((k:ℝ)+1),
  fun j=>div_nonneg (FS.sum_nonneg fun r _=>(v r).2.1 j) (by positivity),
  by
   rw[<-FS.sum_div,FS.sum_comm]
   have h1:∀r:Fin (k+1),∑j:Fin (m+1),(v r).1 j=1:=fun r=>(v r).2.2
   simp only[h1,FS.sum_const,FS.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    Nat.cast_add,Nat.cast_one]
   exact div_self (by positivity)⟩
def affConeSimp {k m:ℕ} (b:StdSimp m) (v:AffSimp k m):AffSimp (k+1) m:=
 Fin.cons b v
def affCone {k m:ℕ} (b:StdSimp m):AffChain k m→ₗ[ℤ] AffChain (k+1) m:=
 Fs.lmapDomain ℤ ℤ (affConeSimp b)
@[simp]
lemma affCone_single {k m:ℕ} (b:StdSimp m) (v:AffSimp k m) (a:ℤ):
  affCone b (fs v a)=fs (affConeSimp b v) a:=
 Fs.mapDomain_single
def affMap {k m:ℕ} (v:AffSimp k m):C(StdSimp k,StdSimp m) where
 toFun t:=
  ⟨fun j=>∑r:Fin (k+1),t.1 r*(v r).1 j,
   fun j=>FS.sum_nonneg fun r _=>mul_nonneg (t.2.1 r) ((v r).2.1 j),
   by
    rw[FS.sum_comm]
    have h1:∀r:Fin (k+1),∑j:Fin (m+1),t.1 r*(v r).1 j=t.1 r:=fun r=>by
     rw[<-FS.mul_sum,(v r).2.2,mul_one]
    simp only[h1]
    exact t.2.2⟩
 continuous_toFun:=by
  refine Ct.subtype_mk ?_ _
  refine continuous_pi fun j=>?_
  refine continuous_finsetSum _ fun r _=>?_
  exact((continuous_apply r).comp continuous_subtype_val).mul cK
lemma affMap_stdVerts (m:ℕ):affMap (stdVerts m)=ContinuousMap.id (StdSimp m):=by
 ext t j
 change ∑r:Fin (m+1),t.1 r*(if j=r then(1:ℝ) else 0)=t.1 j
 simp
lemma affMap_comp_faceMap {k m:ℕ} (i:Fin (k+2)) (v:AffSimp (k+1) m):
  (affMap v).comp (faceMap i)=affMap (affFace i v):=by
 ext t j
 change ∑r:Fin (k+2),(stdSimplex.map i.succAbove t).1 r*(v r).1 j=
  ∑s:Fin (k+1),t.1 s*(v (i.succAbove s)).1 j
 let f:Fin (k+1)→₀ℝ:=(Fs.linearEquivFunOnFinite ℝ ℝ (Fin (k+1))).symm t.1
 have hmap:∀r:Fin (k+2),(stdSimplex.map i.succAbove t).1 r=
   (Fs.mapDomain i.succAbove f) r:=fun _=>rfl
 simp_rw [hmap]
 rw[<-Fs.sum_fintype (Fs.mapDomain i.succAbove f) (fun r a=>a*(v r).1 j)
   (fun _=>zero_mul _)]
 rw[Fs.sum_mapDomain_index (fun _=>zero_mul _) (fun _ _ _=>add_mul _ _ _)]
 rw[Fs.sum_fintype f (fun s a=>a*(v (i.succAbove s)).1 j) (fun _=>zero_mul _)]
 rfl
lemma affMap_comp_affMap {k m p:ℕ} (w:AffSimp m p) (v:AffSimp k m):
  (affMap w).comp (affMap v)=affMap (fun r=>affMap w (v r)):=by
 ext t j
 change ∑s:Fin (m+1),(∑r:Fin (k+1),t.1 r*(v r).1 s)*(w s).1 j=
  ∑r:Fin (k+1),t.1 r*(∑s:Fin (m+1),(v r).1 s*(w s).1 j)
 simp only[FS.sum_mul,FS.mul_sum,mul_assoc]
 exact FS.sum_comm
def affChainMap {k m p:ℕ} (w:AffSimp m p):AffChain k m→ₗ[ℤ] AffChain k p:=
 Fs.lmapDomain ℤ ℤ (fun v:AffSimp k m=>fun r=>affMap w (v r))
@[simp]
lemma affChainMap_single {k m p:ℕ} (w:AffSimp m p) (v:AffSimp k m) (a:ℤ):
  affChainMap w (fs v a)=fs (fun r=>affMap w (v r)) a:=
 Fs.mapDomain_single
lemma affMap_affBary {k m p:ℕ} (w:AffSimp m p) (v:AffSimp k m):
  affMap w (affBary v)=affBary (fun r=>affMap w (v r)):=by
 ext j
 change ∑s:Fin (m+1),((∑r:Fin (k+1),(v r).1 s)/((k:ℝ)+1))*(w s).1 j=
  (∑r:Fin (k+1),∑s:Fin (m+1),(v r).1 s*(w s).1 j)/((k:ℝ)+1)
 simp only[div_mul_eq_mul_div,<-FS.sum_div,FS.sum_mul]
 rw[FS.sum_comm]
lemma affChainMap_affCone {k m p:ℕ} (w:AffSimp m p) (b:StdSimp m) (c:AffChain k m):
  affChainMap w (affCone b c)=affCone (affMap w b) (affChainMap w c):=by
 induction c using fi with
 | zero=>simp
 | add f g hf hg=>simp[ma,hf,hg]
 | single v a=>
  simp only[affCone_single,affChainMap_single]
  congr 1
  ext r j
  refine Fin.cases ?_ ?_ r
  ·rfl
  ·intro s;rfl
lemma affChainMap_affBoundary {k m p:ℕ} (w:AffSimp m p) (c:AffChain (k+1) m):
  affChainMap w (affBoundary k m c)=affBoundary k p (affChainMap w c):=by
 induction c using fi with
 | zero=>simp
 | add f g hf hg=>simp[ma,hf,hg]
 | single v a=>
  simp only[affBoundary_single,affChainMap_single,mz,map_sum]
  rfl
def affPush {k m:ℕ} {X:Type} [Ts X] (σ:Sing m X):
  AffChain k m→ₗ[ℤ] SChain k X:=
 Fs.lmapDomain ℤ ℤ (fun v:AffSimp k m=>σ.comp (affMap v))
@[simp]
lemma affPush_single {k m:ℕ} {X:Type} [Ts X] (σ:Sing m X)
  (v:AffSimp k m) (a:ℤ):
  affPush σ (fs v a)=fs (σ.comp (affMap v)) a:=
 Fs.mapDomain_single
lemma affPush_affChainMap {k m p:ℕ} {X:Type} [Ts X]
  (σ:Sing p X) (w:AffSimp m p) (c:AffChain k m):
  affPush σ (affChainMap w c)=affPush (σ.comp (affMap w)) c:=by
 induction c using fi with
 | zero=>simp
 | add f h hf hh=>simp[ma,hf,hh]
 | single v a=>
  simp only[affChainMap_single,affPush_single]
  congr 1
  rw[<-affMap_comp_affMap,ContinuousMap.comp_assoc]
lemma singBoundary_affPush {k m:ℕ} {X:Type} [Ts X]
  (σ:Sing m X) (c:AffChain (k+1) m):
  singBoundary k X (affPush σ c)=affPush σ (affBoundary k m c):=by
 induction c using fi with
 | zero=>simp
 | add f h hf hh=>simp[ma,hf,hh]
 | single v a=>
  simp only[affPush_single,singBoundary_single,affBoundary_single,mz,map_sum]
  congr 1
  refine FS.sum_congr rfl fun i _=>?_
  simp only[singFace,ContinuousMap.comp_assoc,affMap_comp_faceMap]
lemma affBoundary_affCone_zero {m:ℕ} (b:StdSimp m) (v:AffSimp 0 m):
  affBoundary 0 m (affCone b (fs v 1))=
   fs v 1-fs (fun _=>b) 1:=by
 rw[affCone_single,affBoundary_single,one_zsmul]
 rw[Fin.sum_univ_two]
 simp only[Fin.val_zero,pow_zero,one_zsmul,Fin.val_one,pow_one,neg_smul,sub_eq_add_neg]
 have h0:affFace (0:Fin 2) (affConeSimp b v)=v:=by
  ext r j
  fin_cases r
  rfl
 have h1:affFace (1:Fin 2) (affConeSimp b v)=(fun _=>b):=by
  ext r j
  fin_cases r
  rfl
 rw[h0,h1]
lemma affBoundary_affCone_succ {k m:ℕ} (b:StdSimp m) (c:AffChain (k+1) m):
  affBoundary (k+1) m (affCone b c)=c-affCone b (affBoundary k m c):=by
 induction c using fi with
 | zero=>simp
 | add f g hf hg=>
  simp only[ma,hf,hg]
  abel
 | single v a=>
  rw[affCone_single,affBoundary_single,affBoundary_single,mz,map_sum]
  rw[Fin.sum_univ_succ]
  simp only[Fin.val_zero,pow_zero,one_zsmul,Fin.val_succ,pow_succ,
   smul_add,sub_eq_add_neg]
  congr 1
  ·have h0:affFace (0:Fin (k+3)) (affConeSimp b v)=v:=by
    ext r j;rfl
   rw[h0,Fs.smul_single,sM,mul_one]
  ·rw[<-smul_neg,<-FS.sum_neg_distrib]
   refine congrArg (fun x:AffChain (k+1) m=>a•x) (FS.sum_congr rfl fun i _=>?_)
   simp only[mz,affCone_single]
   have hsucc:affFace i.succ (affConeSimp b v)=affConeSimp b (affFace i v):=by
    ext r j
    refine Fin.cases ?_ ?_ r
    ·simp[affFace,affConeSimp,Fin.succAbove]
    ·intro s
     have hidx:i.succ.succAbove s.succ=(i.succAbove s).succ:=by
      apply Fin.ext
      simp only[Fin.succAbove,Fin.lt_def]
      split_ifs<;>simp only[Fin.val_succ,Fin.val_castSucc] at*<;>omega
     simp only[affFace,affConeSimp,hidx,Fin.cons_succ]
   rw[hsucc,mul_neg_one,neg_smul]
lemma affBoundary_comp_affBoundary (k m:ℕ) (c:AffChain (k+2) m):
  affBoundary k m (affBoundary (k+1) m c)=0:=by
 induction c using fi with
 | zero=>simp
 | add f g hf hg=>simp[ma,hf,hg]
 | single v a=>
  rw[affBoundary_single,mz,map_sum]
  simp only[mz]
  suffices h:∑i:Fin (k+3),(-1:ℤ)^i.val•
    affBoundary k m (fs (affFace i v) (1:ℤ))=0 by
   rw[h,smul_zero]
  simp only[affBoundary_single,FS.smul_sum,smul_smul,one_mul]
  rw[<-FS.sum_product']
  have hsplit:=FS.sum_filter_add_sum_filter_not (s:=FS.univ (α:=Fin (k+3)× Fin (k+2)))
   (p:=fun p:Fin (k+3)× Fin (k+2)=>p.1<=p.2.castSucc)
   (f:=fun p=>((-1:ℤ)^p.1.val*(-1:ℤ)^p.2.val)•
    fs (affFace p.2 (affFace p.1 v)) (1:ℤ))
  have hprod:(FS.univ:FS (Fin (k+3)))×ˢ (FS.univ:FS (Fin (k+2)))=
    FS.univ:=FS.univ_product_univ
  rw[hprod]
  rw[<-hsplit]
  let swap:Fin (k+3)× Fin (k+2)->Fin (k+3)× Fin (k+2):=
   fun p=>(p.2.succ,if h:p.1.val<k+2 then⟨p.1.val,h⟩ else 0)
  have hbij:∑p∈FS.univ.filter (fun p:Fin (k+3)× Fin (k+2)=>p.1<=p.2.castSucc),
    ((-1:ℤ)^p.1.val*(-1:ℤ)^p.2.val)•
     fs (affFace p.2 (affFace p.1 v)) (1:ℤ)=
   -(∑q∈FS.univ.filter (fun p:Fin (k+3)× Fin (k+2)=>¬p.1<=p.2.castSucc),
    ((-1:ℤ)^q.1.val*(-1:ℤ)^q.2.val)•
     fs (affFace q.2 (affFace q.1 v)) (1:ℤ)):=by
   rw[<-FS.sum_neg_distrib]
   refine FS.sum_nbij swap ?_ ?_ ?_ ?_
   ·intro p hp
    simp only[FS.mem_filter,FS.mem_univ,true_and] at hp ⊢
    have hlt:p.1.val<k+2:=lt_of_le_of_lt hp p.2.isLt
    have hp':p.1.val<=p.2.val:=Fin.le_def.mp hp
    simp only[swap,hlt,↓reduceDIte,Fin.le_def,Fin.val_succ,Fin.val_castSucc]
    omega
   ·intro p₁ hp₁ p₂ hp₂ heq
    simp only[FS.mem_coe,FS.mem_filter,FS.mem_univ,true_and] at hp₁ hp₂
    have h1:p₁.1.val<k+2:=lt_of_le_of_lt hp₁ p₁.2.isLt
    have h2:p₂.1.val<k+2:=lt_of_le_of_lt hp₂ p₂.2.isLt
    have hf1:p₁.2.succ=p₂.2.succ:=congrArg pF heq
    have hf2:=congrArg (fun x=>x.2.val) heq
    simp only[swap,h1,h2,↓reduceDIte] at hf2
    exact pE (Fin.ext hf2) (Fin.succ_injective _ hf1)
   ·intro q hq
    simp only[FS.mem_coe,FS.mem_filter,FS.mem_univ,true_and,not_le] at hq
    have hq':q.2.val<q.1.val:=Fin.lt_def.mp hq
    let p:Fin (k+3)× Fin (k+2):=(q.2.castSucc,⟨q.1.val-1,by omega⟩)
    refine⟨p,?_,?_⟩
    ·simp only[FS.mem_coe,FS.mem_filter,FS.mem_univ,true_and,p,Fin.le_def,
      Fin.val_castSucc]
     omega
    ·apply pE
     ·apply Fin.ext;simp only[swap,p,Fin.val_succ];omega
     ·apply Fin.ext;simp only[swap,p,Fin.val_castSucc,q.2.isLt,↓reduceDIte]
   ·intro p hp
    simp only[FS.mem_filter,FS.mem_univ,true_and] at hp
    have hlt:p.1.val<k+2:=lt_of_le_of_lt hp p.2.isLt
    have hp':p.1.val<=p.2.val:=Fin.le_def.mp hp
    simp only[swap,hlt,↓reduceDIte]
    have hface:affFace p.2 (affFace p.1 v)=
      affFace ⟨p.1.val,hlt⟩ (affFace p.2.succ v):=by
     funext r
     change v (p.1.succAbove (p.2.succAbove r))=
      v (p.2.succ.succAbove ((⟨p.1.val,hlt⟩:Fin (k+2)).succAbove r))
     congr 1
     apply Fin.ext
     simp only[Fin.succAbove,Fin.lt_def]
     split_ifs<;>simp only[Fin.val_succ,Fin.val_castSucc] at*<;>omega
    rw[hface,<-neg_smul]
    congr 1
    simp only[Fin.val_succ,pow_succ]
    ring
  rw[hbij,neg_add_cancel]
def affSd:∀(k m:ℕ),AffChain k m→ₗ[ℤ] AffChain k m
 | 0,_=>LinearMap.id
 | k+1,m=>
  Fs.lift (AffChain (k+1) m) ℤ (AffSimp (k+1) m) fun v=>
   affCone (affBary v) (affSd k m (affBoundary k m (fs v 1)))
def affT:∀(k m:ℕ),AffChain k m→ₗ[ℤ] AffChain (k+1) m
 | 0,_=>0
 | k+1,m=>
  Fs.lift (AffChain (k+2) m) ℤ (AffSimp (k+1) m) fun v=>
   affCone (affBary v)
    (affSd (k+1) m (fs v 1)-fs v 1-
     affT k m (affBoundary k m (fs v 1)))
lemma affSd_zero (m:ℕ) (c:AffChain 0 m):affSd 0 m c=c:=rfl
lemma affSd_succ_single (k m:ℕ) (v:AffSimp (k+1) m):
  affSd (k+1) m (fs v 1)=
   affCone (affBary v) (affSd k m (affBoundary k m (fs v 1))):=by
 simp[affSd]
lemma affT_zero (m:ℕ) (c:AffChain 0 m):affT 0 m c=0:=rfl
lemma affT_succ_single (k m:ℕ) (v:AffSimp (k+1) m):
  affT (k+1) m (fs v 1)=
   affCone (affBary v)
    (affSd (k+1) m (fs v 1)-fs v 1-
     affT k m (affBoundary k m (fs v 1))):=by
 simp[affT]
lemma affBoundary_affSd:∀(k m:ℕ) (c:AffChain (k+1) m),
  affBoundary k m (affSd (k+1) m c)=affSd k m (affBoundary k m c)
 | 0,m,c=>by
  induction c using fi with
  | zero=>simp
  | add f g hf hg=>simp[ma,hf,hg]
  | single v a=>
   have h1:fs v a=a•fs v 1:=by simp
   rw[h1,mz,mz,mz,mz]
   congr 1
   rw[affSd_succ_single,affSd_zero,affBoundary_single,one_zsmul,
    Fin.sum_univ_two]
   simp only[Fin.val_zero,pow_zero,one_zsmul,Fin.val_one,pow_one,neg_smul,
    ma,map_neg,affBoundary_affCone_zero]
   abel
 | k+1,m,c=>by
  induction c using fi with
  | zero=>simp
  | add f g hf hg=>simp[ma,hf,hg]
  | single v a=>
   have h1:fs v a=a•fs v 1:=by simp
   rw[h1,mz,mz,mz,mz]
   congr 1
   rw[affSd_succ_single,affBoundary_affCone_succ,
    affBoundary_affSd k m (affBoundary (k+1) m (fs v 1)),
    affBoundary_comp_affBoundary,mZ,mZ,sub_zero]
lemma affBoundary_affT:∀(k m:ℕ) (c:AffChain k m),
  (match k with
  | 0=>affBoundary 0 m (affT 0 m c)
  | k'+1=>affBoundary (k'+1) m (affT (k'+1) m c)+affT k' m (affBoundary k' m c))=
   affSd k m c-c
 | 0,m,c=>by simp[affT_zero,affSd_zero]
 | k+1,m,c=>by
  induction c using fi with
  | zero=>simp
  | add f g hf hg=>
   dsimp only at hf hg ⊢
   simp only[ma]
   calc(affBoundary (k+1) m (affT (k+1) m f)+affBoundary (k+1) m (affT (k+1) m g))+
      (affT k m (affBoundary k m f)+affT k m (affBoundary k m g))
     =(affBoundary (k+1) m (affT (k+1) m f)+affT k m (affBoundary k m f))+
      (affBoundary (k+1) m (affT (k+1) m g)+affT k m (affBoundary k m g)):=by abel
    _=(affSd (k+1) m f-f)+(affSd (k+1) m g-g):=by rw[hf,hg]
    _=affSd (k+1) m f+affSd (k+1) m g-(f+g):=by abel
  | single v a=>
   dsimp only
   have h1:fs v a=a•fs v 1:=by simp
   rw[h1]
   simp only[mz,<-smul_add,<-smul_sub]
   congr 1
   rw[affT_succ_single,affBoundary_affCone_succ]
   have hkill:affBoundary k m (affSd (k+1) m (fs v 1)-fs v 1-
     affT k m (affBoundary k m (fs v 1)))=0:=by
    simp only[ms,affBoundary_affSd]
    cases k with
    | zero=>simp[affT_zero,affSd_zero]
    | succ k'=>
     have hih:=affBoundary_affT (k'+1) m (affBoundary (k'+1) m (fs v 1))
     dsimp only at hih
     rw[affBoundary_comp_affBoundary,mZ,add_zero] at hih
     rw[hih]
     abel
   rw[hkill,mZ,sub_zero]
   abel
lemma affChainMap_affSd:∀(k m p:ℕ) (w:AffSimp m p) (c:AffChain k m),
  affChainMap w (affSd k m c)=affSd k p (affChainMap w c)
 | 0,_,_,_,_=>rfl
 | k+1,m,p,w,c=>by
  induction c using fi with
  | zero=>simp
  | add f g hf hg=>simp[ma,hf,hg]
  | single v a=>
   have h1:fs v a=a•fs v 1:=by simp
   rw[h1,mz,mz,mz,mz]
   congr 1
   rw[affSd_succ_single,affChainMap_affCone,affMap_affBary,
    affChainMap_affSd k m p w,affChainMap_affBoundary,affChainMap_single,affSd_succ_single]
lemma affChainMap_affT:∀(k m p:ℕ) (w:AffSimp m p) (c:AffChain k m),
  affChainMap w (affT k m c)=affT k p (affChainMap w c)
 | 0,_,_,_,_=>by simp[affT_zero]
 | k+1,m,p,w,c=>by
  induction c using fi with
  | zero=>simp
  | add f g hf hg=>simp[ma,hf,hg]
  | single v a=>
   have h1:fs v a=a•fs v 1:=by simp
   rw[h1,mz,mz,mz,mz]
   congr 1
   simp only[affT_succ_single,affChainMap_affCone,affMap_affBary,ms,
    affChainMap_affSd,affChainMap_affT k m p w,affChainMap_affBoundary,affChainMap_single]
lemma dist_affBary_le {k m:ℕ} (v:AffSimp (k+1) m) {D:ℝ} (hD:0<=D)
  (_hv:∀r s,dist (v r) (v s)<=D) (x:StdSimp m)
  (hx:∀r,dist (v r) x<=D) (hx0:∃r₀,dist (v r₀) x=0):
  dist (affBary v) x<=(((k:ℝ)+1)/((k:ℝ)+2))*D:=by
 obtain⟨r₀,hr₀⟩:=hx0
 rw[St.dist_eq,dist_eq_norm,pi_norm_le_iff_of_nonneg (by positivity)]
 intro j
 have hden:(0:ℝ)<(k:ℝ)+2:=by positivity
 have hsum:(affBary v).1 j-x.1 j=
   (∑r:Fin (k+2),((v r).1 j-x.1 j))/((k:ℝ)+2):=by
  have hval:(affBary v).1 j=(∑r:Fin (k+2),(v r).1 j)/((k:ℝ)+2):=by
   simp[affBary];ring
  have hxsum:∑_r:Fin (k+2),x.1 j=x.1 j*((k:ℝ)+2):=by
   simp[FS.sum_const,nsmul_eq_mul,mul_comm]
  rw[hval,FS.sum_sub_distrib,sub_div,hxsum,mul_div_cancel_right₀ _ (ne_of_gt hden)]
 rw[Pi.sub_apply,Real.norm_eq_abs,hsum,abs_div,abs_of_pos hden,div_le_iff₀ hden]
 have hzero:(v r₀).1 j-x.1 j=0:=by
  have heq:(v r₀).1=x.1:=St.ext_iff.mp (dist_eq_zero.mp hr₀)
  rw[heq,sub_self]
 have hsplit:∑r:Fin (k+2),((v r).1 j-x.1 j)=
   ∑r∈FS.univ.erase r₀,((v r).1 j-x.1 j):=by
  rw[<-FS.add_sum_erase _ _ (FS.mem_univ r₀),hzero,zero_add]
 rw[hsplit]
 calc |∑r∈FS.univ.erase r₀,((v r).1 j-x.1 j)|
   <=∑r∈FS.univ.erase r₀, |(v r).1 j-x.1 j| :=FS.abs_sum_le_sum_abs _ _
  _<=∑_r∈FS.univ.erase r₀,D:=by
    refine FS.sum_le_sum fun r _=>?_
    have hle:=hx r
    rw[St.dist_eq,dist_eq_norm] at hle
    exact le_trans (by simpa[Real.norm_eq_abs] using norm_le_pi_norm ((v r).1-x.1) j) hle
  _=((k:ℝ)+1)*D:=by
    simp only[FS.sum_const,FS.card_erase_of_mem (FS.mem_univ r₀),
     FS.card_univ,Fintype.card_fin,Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_add,
     Nat.cast_one]
  _=(((k:ℝ)+1)/((k:ℝ)+2))*D*((k:ℝ)+2):=by field_simp
lemma dist_affMap_le {k m:ℕ} (v:AffSimp k m) (x:StdSimp m) {D:ℝ} (hD:0<=D)
  (hv:∀r,dist (v r) x<=D) (t:StdSimp k):
  dist (affMap v t) x<=D:=by
 rw[St.dist_eq,dist_eq_norm,pi_norm_le_iff_of_nonneg hD]
 intro j
 have hsub:(affMap v t).1 j-x.1 j=∑r:Fin (k+1),t.1 r*((v r).1 j-x.1 j):=by
  simp only[affMap,ContinuousMap.coe_mk,mul_sub,FS.sum_sub_distrib,<-FS.sum_mul,
   t.2.2,one_mul]
 rw[Pi.sub_apply,Real.norm_eq_abs,hsub]
 calc |∑r:Fin (k+1),t.1 r*((v r).1 j-x.1 j)|
   <=∑r:Fin (k+1), |t.1 r*((v r).1 j-x.1 j)| :=FS.abs_sum_le_sum_abs _ _
  _=∑r:Fin (k+1),t.1 r* |(v r).1 j-x.1 j| :=by
    refine FS.sum_congr rfl fun r _=>?_
    rw[abs_mul,abs_of_nonneg (t.2.1 r)]
  _<=∑r:Fin (k+1),t.1 r*D:=by
    refine FS.sum_le_sum fun r _=>mul_le_mul_of_nonneg_left ?_ (t.2.1 r)
    have hle:=hv r
    rw[St.dist_eq,dist_eq_norm] at hle
    exact le_trans (by simpa[Real.norm_eq_abs] using norm_le_pi_norm ((v r).1-x.1) j) hle
  _=D:=by rw[<-FS.sum_mul,t.2.2,one_mul]
lemma affSd_support_in_range:∀(k m:ℕ) (v:AffSimp k m) (w:AffSimp k m),
  w∈(affSd k m (fs v 1)).support->
   ∀r,∃t:StdSimp k,w r=affMap v t
 | 0,m,v,w,hw,r=>by
  rw[affSd_zero] at hw
  have hweq:w=v:=FS.mem_singleton.mp (Fs.support_single_subset hw)
  rw[hweq]
  refine⟨stdVerts 0 0,?_⟩
  fin_cases r
  ext j
  simp[affMap,stdVerts]
 | k+1,m,v,w,hw,r=>by
  classical
  rw[affSd_succ_single] at hw
  have hcone:=Fs.mapDomain_support hw
  simp only[FS.mem_image] at hcone
  obtain⟨u,hu,rfl⟩:=hcone
  refine Fin.cases ?_ ?_ r
  ·
   refine⟨affBary (stdVerts (k+1)),?_⟩
   change affBary v=affMap v (affBary (stdVerts (k+1)))
   rw[affMap_affBary]
   congr 1
   ext s j
   simp[affMap,stdVerts]
  ·intro s
   rw[affBoundary_single,one_zsmul,map_sum] at hu
   have hmem_sum:=Fs.support_finsetSum hu
   simp only[FS.mem_biUnion,FS.mem_univ,true_and] at hmem_sum
   obtain⟨i,hi⟩:=hmem_sum
   rw[mz] at hi
   have hi':u∈(affSd k m (fs (affFace i v) 1)).support:=
    Fs.support_smul hi
   obtain⟨t,ht⟩:=affSd_support_in_range k m (affFace i v) u hi' s
   refine⟨faceMap i t,?_⟩
   change u s=affMap v (faceMap i t)
   rw[ht]
   exact(congrFun (congrArg DFunLike.coe (affMap_comp_faceMap i v)) t).symm
lemma affSd_dist_le:∀(k m:ℕ) (v:AffSimp k m) {D:ℝ} (_hD:0<=D)
  (_hv:∀r s,dist (v r) (v s)<=D) (w:AffSimp k m),
  w∈(affSd k m (fs v 1)).support->
   ∀r s,dist (w r) (w s)<=((k:ℝ)/((k:ℝ)+1))*D
 | 0,m,v,D,_hD,_,w,hw,r,s=>by
  fin_cases r;fin_cases s
  simp[dist_self]
 | k+1,m,v,D,hD,hv,w,hw,r,s=>by
  classical
  rw[affSd_succ_single] at hw
  have hcone:=Fs.mapDomain_support hw
  simp only[FS.mem_image] at hcone
  obtain⟨u,hu,rfl⟩:=hcone
  rw[affBoundary_single,one_zsmul,map_sum] at hu
  have hmem_sum:=Fs.support_finsetSum hu
  simp only[FS.mem_biUnion,FS.mem_univ,true_and] at hmem_sum
  obtain⟨i,hi⟩:=hmem_sum
  rw[mz] at hi
  have hi':u∈(affSd k m (fs (affFace i v) 1)).support:=
   Fs.support_smul hi
  have hface_diam:∀a b,dist (affFace i v a) (affFace i v b)<=D:=
   fun a b=>hv (i.succAbove a) (i.succAbove b)
  have hratio:((k:ℝ)/((k:ℝ)+1))<=(((k:ℝ)+1)/((k:ℝ)+2)):=by
   rw[div_le_div_iff₀ (by positivity) (by positivity)]
   nlinarith
  have hbary_u:∀a:Fin (k+1),
    dist (affBary v) (u a)<=(((k:ℝ)+1)/((k:ℝ)+2))*D:=by
   intro a
   obtain⟨t,ht⟩:=affSd_support_in_range k m (affFace i v) u hi' a
   rw[ht]
   rw[dc]
   refine dist_affMap_le (affFace i v) (affBary v) (by positivity) (fun b=>?_) t
   rw[dc]
   exact dist_affBary_le v hD hv (affFace i v b)
    (fun c=>hv c (i.succAbove b)) ⟨i.succAbove b,dist_self _⟩
  have hcast:((k+1:ℕ):ℝ)/(((k+1:ℕ):ℝ)+1)=((k:ℝ)+1)/((k:ℝ)+2):=by
   push_cast;ring
  rw[hcast]
  refine Fin.cases ?_ ?_ r<;>refine Fin.cases ?_ ?_ s
  ·simp only[affConeSimp,Fin.cons_zero,dist_self];positivity
  ·intro b;simpa[affConeSimp] using hbary_u b
  ·intro a;rw[dc];simpa[affConeSimp] using hbary_u a
  ·intro a b
   have hub:=affSd_dist_le k m (affFace i v) hD hface_diam u hi' b a
   exact le_trans hub (mul_le_mul_of_nonneg_right hratio hD)
lemma affSd_iter_dist_le (k m:ℕ):∀(j:ℕ) (v:AffSimp k m) {D:ℝ} (_hD:0<=D)
  (_hv:∀r s,dist (v r) (v s)<=D) (w:AffSimp k m),
  w∈((affSd k m)^[j] (fs v 1)).support->
   ∀r s,dist (w r) (w s)<=((k:ℝ)/((k:ℝ)+1))^j*D
 | 0,v,D,_,hv,w,hw,r,s=>by
  simp only[Function.iterate_zero,id_eq,pow_zero,one_mul] at hw ⊢
  have hweq:w=v:=FS.mem_singleton.mp (Fs.support_single_subset hw)
  rw[hweq];exact hv r s
 | j+1,v,D,hD,hv,w,hw,r,s=>by
  classical
  rw[Function.iterate_succ_apply'] at hw
  have hsum:(affSd k m) ((affSd k m)^[j] (fs v 1))=
    ((affSd k m)^[j] (fs v 1)).sum fun u a=>a•affSd k m (fs u 1):=by
   conv_lhs=>rw[<-Fs.sum_single ((affSd k m)^[j] (fs v 1))]
   rw[map_finsuppSum]
   refine Fs.sum_congr fun u _=>?_
   have h1:fs u (((affSd k m)^[j] (fs v 1)) u)=
     (((affSd k m)^[j] (fs v 1)) u)•fs u 1:=by simp
   rw[h1,mz]
  rw[hsum] at hw
  have hmem:=Fs.support_sum hw
  simp only[FS.mem_biUnion] at hmem
  obtain⟨u,hu,hwu⟩:=hmem
  have hwu':w∈(affSd k m (fs u 1)).support:=Fs.support_smul hwu
  have hu_diam:=affSd_iter_dist_le k m j v hD hv u hu
  have hw_diam:=affSd_dist_le k m u (by positivity) hu_diam w hwu' r s
  calc dist (w r) (w s)
    <=((k:ℝ)/((k:ℝ)+1))*(((k:ℝ)/((k:ℝ)+1))^j*D):=hw_diam
   _=((k:ℝ)/((k:ℝ)+1))^(j+1)*D:=by rw[pow_succ'];ring
def singSd (k:ℕ) (X:Type) [Ts X]:SChain k X→ₗ[ℤ] SChain k X:=
 Fs.lift (SChain k X) ℤ (Sing k X) fun σ=>
  affPush σ (affSd k k (fs (stdVerts k) 1))
def singT (k:ℕ) (X:Type) [Ts X]:SChain k X→ₗ[ℤ] SChain (k+1) X:=
 Fs.lift (SChain (k+1) X) ℤ (Sing k X) fun σ=>
  affPush σ (affT k k (fs (stdVerts k) 1))
lemma singSd_single (k:ℕ) (X:Type) [Ts X] (σ:Sing k X):
  singSd k X (fs σ 1)=affPush σ (affSd k k (fs (stdVerts k) 1)):=by
 simp[singSd]
lemma singT_single (k:ℕ) (X:Type) [Ts X] (σ:Sing k X):
  singT k X (fs σ 1)=affPush σ (affT k k (fs (stdVerts k) 1)):=by
 simp[singT]
lemma singSd_affPush {k m:ℕ} {X:Type} [Ts X] (σ:Sing m X) (c:AffChain k m):
  singSd k X (affPush σ c)=affPush σ (affSd k m c):=by
 induction c using fi with
 | zero=>simp
 | add f g hf hg=>simp[ma,hf,hg]
 | single v a=>
  have h1:fs v a=a•fs v 1:=by simp
  rw[h1,mz,mz,mz,mz]
  congr 1
  rw[affPush_single,singSd_single,<-affPush_affChainMap,affChainMap_affSd,affChainMap_single]
  congr 3
  ext r j
  change(affMap v (stdVerts k r)).1 j=(v r).1 j
  simp[affMap,stdVerts]
lemma singT_affPush {k m:ℕ} {X:Type} [Ts X] (σ:Sing m X) (c:AffChain k m):
  singT k X (affPush σ c)=affPush σ (affT k m c):=by
 induction c using fi with
 | zero=>simp
 | add f g hf hg=>simp[ma,hf,hg]
 | single v a=>
  have h1:fs v a=a•fs v 1:=by simp
  rw[h1,mz,mz,mz,mz]
  congr 1
  rw[affPush_single,singT_single,<-affPush_affChainMap,affChainMap_affT,affChainMap_single]
  congr 3
  ext r j
  change(affMap v (stdVerts k r)).1 j=(v r).1 j
  simp[affMap,stdVerts]
lemma singSd_iter_single (k:ℕ) (X:Type) [Ts X] (σ:Sing k X):
  ∀j:ℕ,(singSd k X)^[j] (fs σ 1)=
   affPush σ ((affSd k k)^[j] (fs (stdVerts k) 1))
 | 0=>by
  simp only[Function.iterate_zero,id_eq,affPush_single,affMap_stdVerts,ContinuousMap.comp_id]
 | j+1=>by
  rw[Function.iterate_succ_apply',Function.iterate_succ_apply',singSd_iter_single k X σ j,
   singSd_affPush]
lemma singBoundary_singSd (k:ℕ) (X:Type) [Ts X] (c:SChain (k+1) X):
  singBoundary k X (singSd (k+1) X c)=singSd k X (singBoundary k X c):=by
 induction c using fi with
 | zero=>simp
 | add f g hf hg=>simp[ma,hf,hg]
 | single σ a=>
  have h1:fs σ a=a•fs σ 1:=by simp
  rw[h1,mz,mz,mz,mz]
  congr 1
  have hpush:fs σ 1=affPush σ (fs (stdVerts (k+1)) 1):=by
   rw[affPush_single,affMap_stdVerts,ContinuousMap.comp_id]
  rw[hpush,singSd_affPush,singBoundary_affPush,affBoundary_affSd,singBoundary_affPush,
   singSd_affPush]
lemma singBoundary_singT (k : ℕ) (X : Type) [Ts X] (c : SChain k X) :
    (match k with
    | 0 => singBoundary 0 X (singT 0 X c)
    | k' + 1 => singBoundary (k' + 1) X (singT (k' + 1) X c) + singT k' X (singBoundary k' X c)) =
      singSd k X c - c := by
  induction c using fi with
  | zero => cases k <;> simp
  | add f g hf hg =>
    cases k with
    | zero =>
      simp only [ma] at hf hg ⊢
      rw [hf, hg]; abel
    | succ k' =>
      simp only [ma] at hf hg ⊢
      calc (singBoundary (k' + 1) X (singT (k' + 1) X f) +
              singBoundary (k' + 1) X (singT (k' + 1) X g)) +
            (singT k' X (singBoundary k' X f) + singT k' X (singBoundary k' X g))
          = (singBoundary (k' + 1) X (singT (k' + 1) X f) + singT k' X (singBoundary k' X f)) +
            (singBoundary (k' + 1) X (singT (k' + 1) X g) + singT k' X (singBoundary k' X g)) := by
              abel
        _ = (singSd (k' + 1) X f - f) + (singSd (k' + 1) X g - g) := by rw [hf, hg]
        _ = singSd (k' + 1) X f + singSd (k' + 1) X g - (f + g) := by abel
  | single σ a =>
    have h1 : fs σ a = a • fs σ 1 := by simp
    have hpush : fs σ 1 = affPush σ (fs (stdVerts k) 1) := by
      rw [affPush_single, affMap_stdVerts, ContinuousMap.comp_id]
    cases k with
    | zero =>
      dsimp only
      rw [h1, mz, mz, mz, ← smul_sub]
      congr 1
      have haff := affBoundary_affT 0 0 (fs (stdVerts 0) 1)
      dsimp only at haff
      rw [hpush, singT_affPush, singBoundary_affPush, singSd_affPush, ← ms, haff]
    | succ k' =>
      dsimp only
      rw [h1]
      simp only [mz, ← smul_add, ← smul_sub]
      congr 1
      have haff := affBoundary_affT (k' + 1) (k' + 1) (fs (stdVerts (k' + 1)) 1)
      dsimp only at haff
      rw [hpush, singT_affPush, singBoundary_affPush, singBoundary_affPush, singT_affPush,
        singSd_affPush, ← ma, ← ms, haff]
lemma singSd_pow_apply (k:ℕ) (X:Type) [Ts X] (j:ℕ) (c:SChain k X):
  ((singSd k X)^j) c=(singSd k X)^[j] c:=by
 induction j with
 | zero=>rfl
 | succ j ih=>
  rw[pow_succ',Function.iterate_succ_apply',Module.End.mul_apply,ih]
lemma singBoundary_singSd_pow (k:ℕ) (X:Type) [Ts X] (j:ℕ)
  (c:SChain (k+1) X):
  singBoundary k X (((singSd (k+1) X)^j) c)=((singSd k X)^j) (singBoundary k X c):=by
 induction j with
 | zero=>rfl
 | succ j ih=>
  simp only[pow_succ',Module.End.mul_apply,singBoundary_singSd,ih]
end MO416713.MayerVietoris
end
namespace Mo397765
open FreeAbelianGroup MO416713.SingChain MO416713.MayerVietoris
open Filter Topology Set
section sm
variable{X Y:Type} [Ts X] [Ts Y]
noncomputable def SQ (Q:Set X->Prop) (k:ℕ):Submodule ℤ (SChain k X):=
 Submodule.span ℤ {c | ∃τ:Sing k X,Q (range τ)∧c=fs τ 1}
lemma SQ_of {Q:Set X->Prop} {k:ℕ} {τ:Sing k X} (h:Q (range τ)):
  (fs τ 1:SChain k X)∈SQ Q k:=Submodule.subset_span ⟨τ,h,rfl⟩
lemma SQ_ofc {Q:Set X->Prop} {k:ℕ} {c:SChain k X} (h:∀τ∈c.support,Q (range τ)):
  c∈SQ Q k:=by
 rw[<-Fs.sum_single c]
 refine Submodule.sum_mem _ fun τ hτ=>?_
 have:fs τ (c τ)=c τ•(fs τ 1:SChain k X):=by simp
 rw[this]
 exact Submodule.smul_mem _ _ (SQ_of (h τ hτ))
lemma SQ_map {Q:Set X->Prop} {Q':Set Y->Prop} {k m:ℕ} (f:SChain k X→ₗ[ℤ] SChain m Y)
  (h:∀τ:Sing k X,Q (range τ)->f (fs τ 1)∈SQ Q' m) {c:SChain k X} (hc:c∈SQ Q k):
  f c∈SQ Q' m:=by
 have:SQ Q k<=(SQ Q' m).comap f:=by
  apply Submodule.span_le.mpr
  rintro _ ⟨τ,hτ,rfl⟩
  exact h τ hτ
 exact this hc
lemma affPush_SQ {Q:Set X->Prop} (hQ:∀A B,A⊆B->Q B->Q A) {k m:ℕ} {σ:Sing m X}
  (hσ:Q (range σ)) (c:AffChain k m):affPush σ c∈SQ Q k:=by
 induction c using fi with
 | zero=>simp
 | add f g hf hg=>rw[ma];exact Submodule.add_mem _ hf hg
 | single v a=>
  have h1:fs v a=a•fs v 1:=by simp
  rw[h1,mz,affPush_single]
  refine Submodule.smul_mem _ _ (SQ_of (hQ _ _ ?_ hσ))
  rintro _ ⟨t,rfl⟩;exact⟨_,rfl⟩
lemma SQ_Sd {Q:Set X->Prop} (hQ:∀A B,A⊆B->Q B->Q A) {k:ℕ} {c:SChain k X}
  (hc:c∈SQ Q k):singSd k X c∈SQ Q k:=
 SQ_map _ (fun τ hτ=>by rw[singSd_single];exact affPush_SQ hQ hτ _) hc
lemma SQ_T {Q:Set X->Prop} (hQ:∀A B,A⊆B->Q B->Q A) {k:ℕ} {c:SChain k X}
  (hc:c∈SQ Q k):singT k X c∈SQ Q (k+1):=
 SQ_map _ (fun τ hτ=>by rw[singT_single];exact affPush_SQ hQ hτ _) hc
lemma SQ_Sd_pow {Q:Set X->Prop} (hQ:∀A B,A⊆B->Q B->Q A) {k:ℕ} {c:SChain k X}
  (hc:c∈SQ Q k) (j:ℕ):(singSd k X)^[j] c∈SQ Q k:=by
 induction j with
 | zero=>exact hc
 | succ j ih=>rw[Function.iterate_succ_apply'];exact SQ_Sd hQ ih
lemma iter_linear {k:ℕ} (j:ℕ) (c:SChain k X):(singSd k X)^[j] c=((singSd k X)^j) c:=
 (singSd_pow_apply k X j c).symm
lemma SQ_eventually {Q:Set X->Prop} (hQ:∀A B,A⊆B->Q B->Q A)
  (hloc:∀x,∃U∈𝓝 x,Q U) {k:ℕ} (c:SChain k X):
  ∃ j0, ∀ j ≥ j0, (singSd k X)^[j] c ∈ SQ Q k := by
 classical
 have key : ∀ σ : Sing k X, ∃ j0, ∀ j ≥ j0, (singSd k X)^[j] (fs σ 1) ∈ SQ Q k := by
  intro σ
  have hcomp:IsCompact (Set.univ:Set (StdSimp k)):=
   isCompact_iff_isCompact_univ.mp (isCompact_stdSimplex ℝ (Fin (k+1)))
  choose U hU hQU using hloc
  obtain⟨δ,hδpos,hδ⟩:=lebesgue_number_lemma_of_metric (c:=fun x=>σ ⁻¹' interior (U x)) hcomp
   (fun x=>isOpen_interior.preimage σ.continuous) (by
    intro t _
    exact Set.mem_iUnion.mpr ⟨σ t,mi.mpr (hU (σ t))⟩)
  have hratio_lt:((k:ℝ)/((k:ℝ)+1))<1:=(div_lt_one (by positivity)).mpr (by linarith)
  have hratio_nonneg:0<=((k:ℝ)/((k:ℝ)+1)):=by positivity
  obtain⟨m,hm⟩:=exists_pow_lt_of_lt_one hδpos hratio_lt
  refine⟨m,fun j hj=>?_⟩
  rw[singSd_iter_single]
  apply SQ_ofc
  intro τ hτ
  have hmem:=Fs.mapDomain_support hτ
  simp only[FS.mem_image] at hmem
  obtain⟨w,hw,rfl⟩:=hmem
  have hstd_diam:∀r s:Fin (k+1),dist (stdVerts k r) (stdVerts k s)<=1:=by
   intro r s
   rw[St.dist_eq,dist_eq_norm,pi_norm_le_iff_of_nonneg zero_le_one]
   intro j
   simp only[stdVerts,Pi.sub_apply,Real.norm_eq_abs]
   split_ifs<;>norm_num
  have hw_diam:=affSd_iter_dist_le k k j (stdVerts k) zero_le_one hstd_diam w hw
  obtain⟨b,hb⟩:=hδ (w 0) (Set.mem_univ _)
  refine hQ _ _ ?_ (hQU b)
  rintro _ ⟨t,rfl⟩
  have hle:=dist_affMap_le w (w 0) (D:=((k:ℝ)/((k:ℝ)+1))^j) (by positivity)
   (fun r=>by simpa only[mul_one] using hw_diam r 0) t
  have h2:((k:ℝ)/((k:ℝ)+1))^j<=((k:ℝ)/((k:ℝ)+1))^m:=
   pow_le_pow_of_le_one hratio_nonneg hratio_lt.le hj
  have h3:affMap w t∈Metric.ball (w 0) δ:=lt_of_le_of_lt hle (lt_of_le_of_lt h2 hm)
  exact iS (hb h3)
 induction c using fi with
 | zero=>exact⟨0,fun j _=>by rw[iter_linear,mZ];exact Submodule.zero_mem _⟩
 | add f g hf hg=>
  obtain⟨a,ha⟩:=hf
  obtain⟨b,hb⟩:=hg
  refine⟨max a b,fun j hj=>?_⟩
  rw[iter_linear,ma,<-iter_linear,<-iter_linear]
  exact Submodule.add_mem _ (ha j (le_trans (le_max_left _ _) hj)) (hb j (le_trans (le_max_right _ _) hj))
 | single σ a=>
  obtain⟨m,hm⟩:=key σ
  refine⟨m,fun j hj=>?_⟩
  have h1:fs σ a=a•fs σ 1:=by simp
  rw[h1,iter_linear,mz,<-iter_linear]
  exact Submodule.smul_mem _ _ (hm j hj)
noncomputable def vert (k:ℕ):SChain k X→+Ch X:=
 Fs.liftAddHom fun σ=>zmultiplesHom (Ch X) (of (Ls.ofFn fun i=>σ (stdVerts k i)))
lemma vert_single {k:ℕ} (σ:Sing k X):
  vert k (fs σ 1)=of (Ls.ofFn fun i=>σ (stdVerts k i)):=by
 simp[vert]
lemma bd_ofFn {Z:Type*}:∀(n:ℕ) (f:Fin (n+1)->Z),
  bd (Ls.ofFn f)=∑i:Fin (n+1),(-1:ℤ)^i.val•of (Ls.ofFn fun j=>f (i.succAbove j))
 | 0,f=>by simp[bd]
 | n+1,f=>by
  have e:bd (Ls.ofFn f)=of (Ls.ofFn fun i=>f i.succ)-
    cone (f 0) (bd (Ls.ofFn fun i:Fin (n+1)=>f i.succ)):=by
   rw[Ls.ofFn_succ,bd_cons]
  have e2:∀i:Fin (n+1),(-1:ℤ)^(i.succ).val•
    of (Ls.ofFn fun j:Fin (n+1)=>f (i.succ.succAbove j))=
    -cone (f 0) ((-1:ℤ)^i.val•of (Ls.ofFn fun j=>f (i.succAbove j).succ)):=by
   intro i
   rw[mz,cone_of,Fin.val_succ,pow_succ,mul_neg_one,neg_smul]
   congr 3
   rw[Ls.ofFn_succ]
   simp
  rw[e,bd_ofFn n,map_sum,Fin.sum_univ_succ (n:=n+1)]
  simp only[e2,FS.sum_neg_distrib]
  simp[sub_eq_add_neg]
lemma faceMap_vert (k:ℕ) (i:Fin (k+2)) (j:Fin (k+1)):
  faceMap i (stdVerts k j)=stdVerts (k+1) (i.succAbove j):=by
 ext r
 simp only[faceMap,ContinuousMap.coe_mk,stdSimplex.map_coe]
 rw[FunOnFinite.linearMap_apply_apply]
 change ∑x with i.succAbove x=r,(if x=j then(1:ℝ) else 0)=(if r=i.succAbove j then(1:ℝ) else 0)
 rw[FS.sum_ite_eq']
 simp[eq_comm]
lemma vert_boundary {k:ℕ} (c:SChain (k+1) X):vert k (singBoundary k X c)=D (vert (k+1) c):=by
 induction c using fi with
 | zero=>simp
 | add f g hf hg=>simp only[ma,hf,hg]
 | single σ a=>
  have h1:fs σ a=a•fs σ 1:=by simp
  rw[h1,mz,mz,mz,mz]
  congr 1
  rw[singBoundary_single,one_smul,map_sum,vert_single,D_of,bd_ofFn]
  refine FS.sum_congr rfl fun i _=>?_
  rw[mz,vert_single]
  congr 3
  funext j
  show σ (faceMap i (stdVerts k j))=_
  rw[faceMap_vert]
lemma vert_SQ {Q:Set X->Prop} {k:ℕ} {c:SChain k X} (hc:c∈SQ Q k):
  vert k c∈Sup (fun l=>l.length=k+1∧∃A,Q A∧∀x∈l,x∈A):=by
 have:(SQ Q k).toAddSubgroup<=(Sup (fun l:Ls X=>l.length=k+1∧∃A,Q A∧∀x∈l,x∈A)).comap (vert k):=by
  intro x hx
  refine Submodule.span_induction (p:=fun x _=>vert k x∈Sup (fun l:Ls X=>l.length=k+1∧∃A,Q A∧∀x∈l,x∈A)) ?_ ?_ ?_ ?_ hx
  ·rintro _ ⟨τ,hτ,rfl⟩
   rw[vert_single]
   refine of_mem ⟨by simp,_,hτ,?_⟩
   intro x hx
   obtain⟨i,rfl⟩:=(Ls.mem_ofFn' _ _).mp hx
   exact⟨_,rfl⟩
  ·rw[mZ];exact AS.zero_mem _
  ·intro x y _ _ hx hy;rw[ma];exact AS.add_mem _ hx hy
  ·intro a x _ hx;rw[mz];exact AS.zsmul_mem _ hx a
 exact this hc
lemma singPush_affPush (g:C(X,Y)) {k m:ℕ} (σ:Sing m X) (c:AffChain k m):
  singPush k g (affPush σ c)=affPush (g.comp σ) c:=by
 induction c using fi with
 | zero=>simp
 | add f g hf hg=>simp only[ma,hf,hg]
 | single v a=>simp[ContinuousMap.comp_assoc]
lemma singPush_Sd (g:C(X,Y)) {k:ℕ} (c:SChain k X):
  singPush k g (singSd k X c)=singSd k Y (singPush k g c):=by
 induction c using fi with
 | zero=>simp
 | add f g hf hg=>simp only[ma,hf,hg]
 | single σ a=>
  have h1:fs σ a=a•fs σ 1:=by simp
  rw[h1,mz,mz,mz,mz,singSd_single,singPush_affPush,singPush_single,singSd_single]
lemma singPush_Sd_iter (g:C(X,Y)) {k:ℕ} (c:SChain k X) (j:ℕ):
  singPush k g ((singSd k X)^[j] c)=(singSd k Y)^[j] (singPush k g c):=by
 induction j with
 | zero=>rfl
 | succ j ih=>rw[Function.iterate_succ_apply',Function.iterate_succ_apply',singPush_Sd,ih]
lemma vert_push (g:C(X,Y)) {k:ℕ} (c:SChain k X):
  vert k (singPush k g c)=map (Ls.map g) (vert k c):=by
 induction c using fi with
 | zero=>simp
 | add f g hf hg=>simp only[ma,hf,hg]
 | single σ a=>
  have h1:fs σ a=a•fs σ 1:=by simp
  rw[h1,mz,mz,mz,mz,singPush_single,vert_single,vert_single]
  congr 1
  simp only[map_of_apply,Ls.map_ofFn]
  rfl
lemma boundary_Sd_iter {k:ℕ} (c:SChain (k+1) X) (j:ℕ):
  singBoundary k X ((singSd (k+1) X)^[j] c)=(singSd k X)^[j] (singBoundary k X c):=by
 rw[iter_linear,iter_linear,singBoundary_singSd_pow]
end sm
end Mo397765
namespace Mo397765
open FreeAbelianGroup MO416713.SingChain MO416713.MayerVietoris
open Filter Topology Set Complex ComplexConjugate
noncomputable def sn (b:Bool):ℝ:=if b then 1 else -1
def snz (b:Bool):ℤ:=if b then 1 else -1
lemma sn_sq (b:Bool):sn b*sn b=1:=by cases b<;>simp[sn]
noncomputable def rr (t:StdSimp 2):ℝ:=Real.sqrt (t.1 0^2+t.1 1^2+t.1 2^2)
lemma rr_pos (t:StdSimp 2):0<rr t:=by
 apply Real.sqrt_pos.mpr
 have h:=t.2.2
 rw[Fin.sum_univ_three] at h
 by_contra hc
 have h0:t.1 0^2+t.1 1^2+t.1 2^2=0:=le_antisymm (not_lt.mp hc) (by positivity)
 have a:t.1 0=0:=by nlinarith[sq_nonneg (t.1 0),sq_nonneg (t.1 1),sq_nonneg (t.1 2)]
 have b:t.1 1=0:=by nlinarith[sq_nonneg (t.1 0),sq_nonneg (t.1 1),sq_nonneg (t.1 2)]
 have c:t.1 2=0:=by nlinarith[sq_nonneg (t.1 0),sq_nonneg (t.1 1),sq_nonneg (t.1 2)]
 rw[a,b,c] at h;norm_num at h
lemma rr_sq (t:StdSimp 2):rr t^2=t.1 0^2+t.1 1^2+t.1 2^2:=
 Real.sq_sqrt (by positivity)
lemma cont_co (i:Fin 3):Ct (fun t:StdSimp 2=>t.1 i):=
 (continuous_apply i).comp continuous_subtype_val
lemma rr_cont:Ct rr:=by
 have h0:=cont_co 0;have h1:=cont_co 1;have h2:=cont_co 2
 unfold rr
 exact Real.continuous_sqrt.comp (((h0.pow 2).add (h1.pow 2)).add (h2.pow 2))
noncomputable def octS (a b c:Bool):Sing 2 S2 where
 toFun t:=⟨(⟨sn a*t.1 0/rr t,sn b*t.1 1/rr t⟩,sn c*t.1 2/rr t),by
  have h:=rr_pos t
  have h2:=rr_sq t
  have ha:=sn_sq a;have hb:=sn_sq b;have hc:=sn_sq c
  rw[normSq_apply]
  simp only
  field_simp
  nlinarith⟩
 continuous_toFun:=by
  have h0:=cont_co 0;have h1:=cont_co 1;have h2:=cont_co 2
  have h3:=rr_cont
  have h4:∀t,rr t≠0:=fun t=>(rr_pos t).ne'
  refine Ct.subtype_mk (Ct.prodMk ?_ ((cK.mul h2).div h3 h4)) _
  exact equivRealProdCLM.symm.continuous.comp
   (((cK.mul h0).div h3 h4).prodMk ((cK.mul h1).div h3 h4))
noncomputable def octq:SChain 2 S2:=
 ∑a:Bool,∑b:Bool,∑c:Bool,(snz a*snz b*snz c)•fs (octS a b c) 1
lemma face_zero (i:Fin 3) (t:StdSimp 1):(faceMap i t).1 i=0:=by
 change(FunOnFinite.linearMap ℝ ℝ i.succAbove t.1) i=0
 rw[FunOnFinite.linearMap_apply_apply]
 apply FS.sum_eq_zero
 intro j hj
 simp only[FS.mem_filter] at hj
 exact absurd hj.2 (Fin.succAbove_ne i j)
lemma face0 (a a' b c:Bool):singFace 0 (octS a b c)=singFace 0 (octS a' b c):=by
 ext t:1
 apply St.ext
 show((⟨_,_⟩:ℂ),_)=((⟨_,_⟩:ℂ),_)
 rw[face_zero 0 t];simp
lemma face1 (a b b' c:Bool):singFace 1 (octS a b c)=singFace 1 (octS a b' c):=by
 ext t:1
 apply St.ext
 show((⟨_,_⟩:ℂ),_)=((⟨_,_⟩:ℂ),_)
 rw[face_zero 1 t];simp
lemma face2 (a b c c':Bool):singFace 2 (octS a b c)=singFace 2 (octS a b c'):=by
 ext t:1
 apply St.ext
 show((⟨_,_⟩:ℂ),_)=((⟨_,_⟩:ℂ),_)
 rw[face_zero 2 t];simp
lemma bdry2 {X:Type} [Ts X] (σ:Sing 2 X):singBoundary 1 X (fs σ 1)=
  fs (singFace 0 σ) 1-fs (singFace 1 σ) 1+fs (singFace 2 σ) 1:=by
 rw[singBoundary_single,one_smul]
 refine(Fin.sum_univ_three (fun i:Fin 3=>(-1:ℤ)^i.val•(fs (singFace i σ) 1:SChain 1 X))).trans ?_
 have e1:(-1:ℤ)^(0:Fin 3).val=1:=rfl
 have e2:(-1:ℤ)^(1:Fin 3).val=-1:=rfl
 have e3:(-1:ℤ)^(2:Fin 3).val=1:=rfl
 rw[e1,e2,e3,one_smul,one_smul,neg_smul,one_smul,sub_eq_add_neg]
lemma octq_cycle:singBoundary 1 S2 octq=0:=by
 unfold octq
 simp only[Fintype.sum_bool,ma,mz,bdry2]
 rw[face0 false true true true,face0 false true true false,face0 false true false true,
  face0 false true false false,face1 true false true true,face1 true false true false,
  face1 false false true true,face1 false false true false,face2 true true false true,
  face2 true false false true,face2 false true false true,face2 false false false true]
 simp[snz]
 abel
noncomputable def cc (k:ℕ):Ch S2:=vert 2 ((singSd 2 S2)^[k] octq)
lemma Sd_cycle (k:ℕ):singBoundary 1 S2 ((singSd 2 S2)^[k] octq)=0:=by
 rw[boundary_Sd_iter,octq_cycle,iter_linear,mZ]
lemma cc_D (k:ℕ):D (cc k)=0:=by
 unfold cc;rw[<-vert_boundary,Sd_cycle,mZ]
lemma cc_step (k:ℕ):cc (k+1)-cc k=D (vert 3 (singT 2 S2 ((singSd 2 S2)^[k] octq))):=by
 have h:=singBoundary_singT 2 S2 ((singSd 2 S2)^[k] octq)
 dsimp only at h
 rw[Sd_cycle,mZ,add_zero] at h
 unfold cc
 rw[<-vert_boundary,h,ms,Function.iterate_succ_apply']
lemma cc_fine {Q:Set S2->Prop} (hQ:∀A B,A⊆B->Q B->Q A) (hloc:∀x,∃U∈𝓝 x,Q U):
  ∃ k0, ∀ k ≥ k0, cc k ∈ Sup (fun l => l.length = 3 ∧ ∃ A, Q A ∧ ∀ x ∈ l, x ∈ A) ∧
   ∃e∈Sup (fun l:Ls S2=>l.length=4∧∃A,Q A∧∀x∈l,x∈A),cc (k+1)-cc k=D e:=by
 obtain⟨k0,h⟩:=SQ_eventually hQ hloc octq
 refine⟨k0,fun k hk=>⟨vert_SQ (h k hk),_,vert_SQ (SQ_T hQ (h k hk)),cc_step k⟩⟩
lemma cc_len (k:ℕ):cc k∈Sup (fun l:Ls S2=>l.length=3):=by
 have h:octq∈SQ (fun _:Set S2=>True) 2:=SQ_ofc (fun _ _=>trivial)
 exact Sup_mono (fun l hl=>hl.1) (vert_SQ (SQ_Sd_pow (fun _ _ _ _=>trivial) h k))
lemma T3_re (a b c:S2):(T3 a b c).re=(1+(a.1.1.re*b.1.1.re+a.1.1.im*b.1.1.im+a.1.2*b.1.2)+
  (b.1.1.re*c.1.1.re+b.1.1.im*c.1.1.im+b.1.2*c.1.2)+
  (c.1.1.re*a.1.1.re+c.1.1.im*a.1.1.im+c.1.2*a.1.2))/4:=by
 simp[T3,pj,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two]
 ring
def Octs (a b c:Bool):Set S2:={p | 0<=sn a*p.1.1.re∧0<=sn b*p.1.1.im∧0<=sn c*p.1.2}
lemma Octs_Sm (a b c:Bool):Sm (Octs a b c):=by
 intro p hp q hq r hr
 rw[T3_re]
 have key:∀(s:Bool) (x y:ℝ),0<=sn s*x->0<=sn s*y->0<=x*y:=by
  intro s x y hx hy
  have:=mul_nonneg hx hy
  have h2:=sn_sq s
  have:sn s*x*(sn s*y)=(sn s*sn s)*(x*y):=by ring
  nlinarith
 obtain⟨p1,p2,p3⟩:=hp;obtain⟨q1,q2,q3⟩:=hq;obtain⟨r1,r2,r3⟩:=hr
 have:=key _ _ _ p1 q1;have:=key _ _ _ p2 q2;have:=key _ _ _ p3 q3
 have:=key _ _ _ q1 r1;have:=key _ _ _ q2 r2;have:=key _ _ _ q3 r3
 have:=key _ _ _ r1 p1;have:=key _ _ _ r2 p2;have:=key _ _ _ r3 p3
 linarith
def OQ (A:Set S2):Prop:=∃a b c,A⊆Octs a b c
lemma OQ_down:∀A B:Set S2,A⊆B->OQ B->OQ A:=fun A B h ⟨a,b,c,hB⟩=>⟨a,b,c,h.trans hB⟩
lemma octq_OQ:octq∈SQ OQ 2:=by
 unfold octq
 refine Submodule.sum_mem _ fun a _=>Submodule.sum_mem _ fun b _=>Submodule.sum_mem _ fun c _=>
  Submodule.smul_mem _ _ (SQ_of ⟨a,b,c,?_⟩)
 rintro _ ⟨t,rfl⟩
 have h:=rr_pos t
 have e:∀(s:Bool) (x:ℝ),0<=x->0<=sn s*(sn s*x/rr t):=by
  intro s x hx
  have:sn s*(sn s*x/rr t)=(sn s*sn s)*(x/rr t):=by ring
  rw[this,sn_sq,one_mul];positivity
 exact⟨e a _ (t.2.1 0),e b _ (t.2.1 1),e c _ (t.2.1 2)⟩
lemma ar_dl {l:Ls S2} {V:Set S2} (hV:Sm V) (hl:l.length=4) (h:∀x∈l,x∈V):
  dl arL l=0:=by
 obtain⟨p,q,r,s,rfl⟩:=len4 hl
 simp only[dl_cons,dl_nil,arL]
 have:=ar_closed hV (h p (by simp)) (h q (by simp)) (h r (by simp)) (h s (by simp))
 linarith
lemma area_const (k:ℕ):lift arL (cc k)=lift arL (cc 0):=by
 induction k with
 | zero=>rfl
 | succ k ih=>
  rw[<-ih,<-sub_eq_zero,<-ms,cc_step,lift_D]
  refine lift_zero' (vert_SQ (SQ_T OQ_down (SQ_Sd_pow OQ_down octq_OQ k))) ?_
  rintro l ⟨hl,A,⟨a,b,c,hA⟩,h⟩
  exact ar_dl (Octs_Sm a b c) hl (fun x hx=>hA (h x hx))
lemma A_eighth:A ((1+I)/4)=1/8:=by
 have h:((1:ℂ)+I)/4=((Real.sqrt 2/4:ℝ):ℂ)*(Cx.cos ((rp/4:ℝ):ℂ)+Cx.sin ((rp/4:ℝ):ℂ)*I):=by
  rw[<-ofReal_cos,<-ofReal_sin,Real.cos_pi_div_four,Real.sin_pi_div_four]
  have h2:(Real.sqrt 2:ℂ)*Real.sqrt 2=2:=by
   rw[<-ofReal_mul,Real.mul_self_sqrt (by norm_num)];norm_num
  push_cast
  linear_combination (-(1:ℂ)/8-I/8)*h2
 have hp:=Real.pi_pos
 unfold A
 rw[h,Cx.arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith,by linarith⟩]
 field_simp;norm_num
lemma A_eighth':A ((1-I)/4)=-(1/8):=by
 have h:((1:ℂ)-I)/4=((Real.sqrt 2/4:ℝ):ℂ)*(Cx.cos ((-(rp/4):ℝ):ℂ)+Cx.sin ((-(rp/4):ℝ):ℂ)*I):=by
  rw[<-ofReal_cos,<-ofReal_sin,Real.cos_neg,Real.sin_neg,Real.cos_pi_div_four,Real.sin_pi_div_four]
  have h2:(Real.sqrt 2:ℂ)*Real.sqrt 2=2:=by
   rw[<-ofReal_mul,Real.mul_self_sqrt (by norm_num)];norm_num
  push_cast
  linear_combination (-(1:ℂ)/8+I/8)*h2
 have hp:=Real.pi_pos
 unfold A
 rw[h,Cx.arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith,by linarith⟩]
 field_simp;norm_num
lemma stdV (i j:Fin 3):(stdVerts 2 i).1 j=if j=i then 1 else 0:=rfl
lemma rr_V (i:Fin 3):rr (stdVerts 2 i)=1:=by
 unfold rr;rw[stdV,stdV,stdV];fin_cases i<;>simp
lemma oct_V0 (a b c:Bool):(octS a b c (stdVerts 2 0)).1=((sn a:ℂ),0):=by
 show((⟨_,_⟩:ℂ),_)=_
 rw[rr_V,stdV,stdV,stdV];simp;apply Cx.ext<;>simp
lemma oct_V1 (a b c:Bool):(octS a b c (stdVerts 2 1)).1=((sn b:ℂ)*I,0):=by
 show((⟨_,_⟩:ℂ),_)=_
 rw[rr_V,stdV,stdV,stdV];simp;apply Cx.ext<;>simp
lemma oct_V2 (a b c:Bool):(octS a b c (stdVerts 2 2)).1=(0,sn c):=by
 show((⟨_,_⟩:ℂ),_)=_
 rw[rr_V,stdV,stdV,stdV];simp;apply Cx.ext<;>simp
lemma oct_area (a b c:Bool):
  ar (octS a b c (stdVerts 2 0)) (octS a b c (stdVerts 2 1)) (octS a b c (stdVerts 2 2))=
   ((snz a*snz b*snz c:ℤ):ℝ)*(1/8):=by
 have h:T3 (octS a b c (stdVerts 2 0)) (octS a b c (stdVerts 2 1)) (octS a b c (stdVerts 2 2))=
   (1+((snz a*snz b*snz c:ℤ):ℂ)*I)/4:=by
  unfold T3 pj
  rw[oct_V0,oct_V1,oct_V2]
  simp only[Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,Matrix.of_apply,
   Matrix.cons_val',Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  cases a<;>cases b<;>cases c<;>simp[sn,snz]<;>ring_nf<;>simp<;>ring
 unfold ar
 rw[h]
 have e1:=A_eighth
 have e2:=A_eighth'
 cases a<;>cases b<;>cases c<;>simp[snz]<;>norm_num at e1 e2 ⊢<;>
  first | exact e1 | exact e2 | (rw[<-sub_eq_add_neg];exact e2)
lemma area_zero:lift arL (cc 0)=1:=by
 have h:cc 0=∑a:Bool,∑b:Bool,∑c:Bool,(snz a*snz b*snz c)•
   of [octS a b c (stdVerts 2 0),octS a b c (stdVerts 2 1),octS a b c (stdVerts 2 2)]:=by
  show vert 2 octq=_
  unfold octq
  simp only[map_sum,mz,vert_single]
  simp[Ls.ofFn_succ]
 rw[h]
 simp only[map_sum,mz,lf,arL,oct_area]
 simp[snz]
 norm_num
lemma cc_area (k:ℕ):lift arL (cc k)=1:=by rw[area_const,area_zero]
lemma cc_u1 (k:ℕ) (x:S2):lift (fun l=>u1 (l.map (fun a=>(x,a)))) (cc k)=1:=by
 have h:=u1_int x (cc_D k) (Sup_mono (fun l hl=>?_) (vert_SQ (SQ_Sd_pow OQ_down octq_OQ k)))
 ·have h2:lift arL (vert 2 ((singSd 2 S2)^[k] octq))=1:=cc_area k
  have h3:=h.trans h2
  exact_mod_cast h3
 ·obtain⟨h1,A,⟨a,b,c,hA⟩,h2⟩:=hl
  exact⟨h1,_,Octs_Sm a b c,fun x hx=>hA (h2 x hx)⟩
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set
abbrev MM:=S2× S2
def q1 (p:MM× MM):S2× S2:=(p.1.1,p.2.1)
def q2 (p:MM× MM):S2× S2:=(p.1.2,p.2.2)
noncomputable def UU:Ls (MM× MM)->ℤ:=
 cup (AM.mul:ℤ→+ℤ→+ℤ) 2 (fun l=>u1 (l.map q1)) (fun l=>u1 (l.map q2))
lemma UU_eq (l:Ls (MM× MM)):UU l=u1 ((l.take 3).map q1)*u1 ((l.drop 2).map q2):=rfl
lemma UU_len (l:Ls (MM× MM)) (h:l.length≠5):UU l=0:=by
 rw[UU_eq]
 by_cases h1:l.length=4∨l.length<=4
 ·rw[u1_len ((l.drop 2).map q2) (by simp;omega),mul_zero]
 ·rw[u1_len ((l.drop 2).map q2) (by simp;omega),mul_zero]
lemma UU_nd:Nd UU:=cup_nd _ _ (u1_nd.comp_map q1) (u1_nd.comp_map q2)
lemma dl_map {X Y G:Type*} [AG G] (φ:Ls Y->G) (f:X->Y) (l:Ls X):
  dl (fun m=>φ (m.map f)) l=dl φ (l.map f):=by
 unfold dl;rw[bd_map,lift_map]
lemma UU_coc {l:Ls (MM× MM)} (h1:SmL (l.map q1)) (h2:SmL (l.map q2)):dl UU l=0:=by
 by_cases hl:l.length=6
 swap
 ·exact dl_len UU_len l hl
 unfold UU
 rw[leibniz _ _ _ _ _ (by omega)]
 have e1:∀m:Ls (MM× MM),(∀x∈m,x∈l)->dl (fun l=>u1 (l.map q1)) m=0:=by
  intro m hm
  rw[dl_map]
  exact u1_coc (h1.sub (by
   intro p hp;obtain⟨x,hx,rfl⟩:=Lm.mp hp;exact Ls.mem_map_of_mem (hm x hx)))
 have e2:∀m:Ls (MM× MM),(∀x∈m,x∈l)->dl (fun l=>u1 (l.map q2)) m=0:=by
  intro m hm
  rw[dl_map]
  exact u1_coc (h2.sub (by
   intro p hp;obtain⟨x,hx,rfl⟩:=Lm.mp hp;exact Ls.mem_map_of_mem (hm x hx)))
 simp only[cup]
 rw[e1 _ (fun x hx=>Lt hx),e2 _ (fun x hx=>Ld hx)]
 simp
lemma UU_far0 {p:MM× MM} (h:p.1≠p.2):
  ∃U∈𝓝 p,∀l:Ls (MM× MM),(∀q∈l,q∈U)->UU l=0:=by
 have c1:Ct q1:=by unfold q1;fun_prop
 have c2:Ct q2:=by unfold q2;fun_prop
 by_cases h1:p.1.1=p.2.1
 ·have h2:p.1.2≠p.2.2:=fun h2=>h (pE h1 h2)
  obtain⟨U,hU,hh⟩:=u1_far (p:=q2 p) h2
  refine⟨q2 ⁻¹' U,c2.continuousAt.preimage_mem_nhds hU,fun l hl=>?_⟩
  rw[UU_eq,hh ((l.drop 2).map q2),mul_zero]
  intro q hq;obtain⟨x,hx,rfl⟩:=Lm.mp hq
  exact hl x (Ld hx)
 ·obtain⟨U,hU,hh⟩:=u1_far (p:=q1 p) h1
  refine⟨q1 ⁻¹' U,c1.continuousAt.preimage_mem_nhds hU,fun l hl=>?_⟩
  rw[UU_eq,hh ((l.take 3).map q1),zero_mul]
  intro q hq;obtain⟨x,hx,rfl⟩:=Lm.mp hq
  exact hl x (Lt hx)
instance:CompactSpace S2:=by
 refine(isCompact_iff_compactSpace (s:={p:ℂ× ℝ | cQ p.1+p.2^2=1})).mp ?_
 apply Metric.isCompact_of_isClosed_isBounded
 ·exact isClosed_eq (by fun_prop) cK
 ·refine(Metric.isBounded_closedBall (x:=(0:ℂ× ℝ)) (r:=1)).subset ?_
  rintro⟨z,h⟩ hp
  have hp:cQ z+h^2=1:=hp
  rw[Metric.mem_closedBall,dist_zero_right,Prod.norm_def]
  refine max_le ?_ ?_
  ·have:‖z‖^2<=1:=by rw[<-cN];nlinarith[sq_nonneg h]
   exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith) |>(le_abs_self _).trans
  ·have:=Cx.normSq_nonneg z
   exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
lemma UU_far {ρ:ℝ} (hρ:0<ρ):∃δ>0,∀l:Ls (MM× MM),
  (∀p∈l,∀q∈l,dist p q<δ)->(∃p∈l,ρ<=dist p.1 p.2)->UU l=0:=by
 have hc:IsCompact {p:MM× MM | ρ<=dist p.1 p.2}:=
  (isClosed_le cK (by fun_prop)).isCompact
 have hh:∀p:{p:MM× MM//ρ<=dist p.1 p.2},∃U∈𝓝 p.1,∀l:Ls (MM× MM),(∀q∈l,q∈U)->UU l=0:=by
  rintro⟨p,hp⟩
  exact UU_far0 (fun h=>by rw[h,dist_self] at hp;linarith)
 choose U hU hl using hh
 obtain⟨δ,hδ,h⟩:=lebesgue_number_lemma_of_metric (c:=fun p=>interior (U p)) hc
  (fun p=>isOpen_interior) (fun p hp=>Set.mem_iUnion.mpr ⟨⟨p,hp⟩,mi.mpr (hU ⟨p,hp⟩)⟩)
 refine⟨δ,hδ,fun l h1 ⟨p,hp,hp2⟩=>?_⟩
 obtain⟨i,hi⟩:=h p hp2
 exact hl i l (fun q hq=>iS (hi (Metric.mem_ball.mpr (h1 q hq p hp))))
section pf
variable{X Y:Type*} {G:Type*} [AG G]
lemma Nd.cons2 {φ:Ls X->G} (h:Nd φ) (x:X) (l:Ls X):φ (x::x::l)=0:=h [] x l
lemma sh_pt {φ:Ls (X× Y)->G} (h:Nd φ) (x:X) (s:Ls Y) (hs:s≠[]):
  lift φ (sh [x] s)=φ (s.map (fun y=>(x,y))):=by
 induction s generalizing φ with
 | nil=>exact absurd rfl hs
 | cons y s ih=>
  by_cases h0:s=[]
  ·subst h0;rw[sh_single];simp
  ·rw[sh_nd h x [] y s (by simpa using Ls.length_pos_iff.mpr h0),sh_nil_left,mZ,zero_add,
    ih (h.cons _) h0]
   simp
lemma sh_pt' {φ:Ls (X× Y)->G} (h:Nd φ) (y:Y) (t:Ls X) (ht:t≠[]):
  lift φ (sh t [y])=φ (t.map (fun x=>(x,y))):=by
 induction t generalizing φ with
 | nil=>exact absurd rfl ht
 | cons x t ih=>
  by_cases h0:t=[]
  ·subst h0;rw[sh_single];simp
  ·rw[sh_nd h x t y [] (by simpa using Ls.length_pos_iff.mpr h0),sh_nil_right,mZ,smul_zero,add_zero,
    ih (h.cons _) h0]
   simp
lemma sh_prod {G₁ G₂ G₃:Type*} [AG G₁] [AG G₂] [AG G₃]
  (B:G₁→+G₂→+G₃):∀(p:ℕ) {φ:Ls X->G₁} {ψ:Ls Y->G₂} (h1:Nd φ) (h2:Nd ψ)
  (t:Ls X) (s:Ls Y) (ht:t.length=p+1) (hs:s≠[]),
  lift (cup B p (fun l=>φ (l.map pF)) (fun l=>ψ (l.map pd))) (sh t s)=B (φ t) (ψ s):=by
 intro p
 induction p with
 | zero=>
  intro φ ψ h1 h2 t s ht hs
  obtain⟨x,rfl⟩:=Ls.length_eq_one_iff.mp ht
  rw[sh_pt (cup_nd B 0 (h1.comp_map _) (h2.comp_map _)) x s hs]
  obtain⟨y,s',rfl⟩:=Le hs
  simp[cup,Function.comp_def]
 | succ p ih=>
  intro φ ψ h1 h2 t s ht hs
  obtain⟨x,t',rfl⟩:=Le (show t≠[] by rintro rfl;simp at ht)
  obtain⟨y,s',rfl⟩:=Le hs
  have ht':t'.length=p+1:=by simpa using ht
  rw[sh_nd (cup_nd B (p+1) (h1.comp_map _) (h2.comp_map _)) x t' y s' (by omega)]
  have e1:(fun k=>cup B (p+1) (fun l:Ls (X× Y)=>φ (l.map pF)) (fun l=>ψ (l.map pd)) ((x,y)::k))=
    cup B p (fun l=>(fun m=>φ (x::m)) (l.map pF)) (fun l=>ψ (l.map pd)):=by
   funext k;rw[cup_succ_cons];rfl
  rw[e1,ih (h1.cons x) h2 t' (y::s') ht' (by simp)]
  have e2:lift (cup B p (fun l=>(fun m=>φ (x::m)) (l.map pF)) (fun l=>ψ (l.map pd)))
    (sh (x::t') s')=0:=by
   by_cases h0:s'=[]
   ·subst h0;rw[sh_nil_right,mZ]
   ·obtain⟨y',s'',rfl⟩:=Le h0
    refine lift_zero' (sh_head x t' y' s'') ?_
    rintro l ⟨k',rfl⟩
    simp only[cup,Ls.take_succ_cons,Lc]
    rw[h1.cons2];simp
  rw[e2,smul_zero,add_zero]
lemma sh_fst0:∀(t:Ls X) {φ:Ls X->G} (h:Nd φ) (s:Ls Y) (hs:2<=s.length),
  lift (fun l=>φ (l.map pF)) (sh t s)=0:=by
 intro t
 induction t with
 | nil=>intro φ h s hs;rw[sh_nil_left,mZ]
 | cons x t ih=>
  intro φ h s hs
  obtain⟨y,s',rfl⟩:=Le (show s≠[] by rintro rfl;simp at hs)
  obtain⟨y',s'',rfl⟩:=Le (show s'≠[] by rintro rfl;simp at hs)
  rw[sh_nd (h.comp_map _) x t y (y'::s'') (by simp)]
  have e1:lift (fun k:Ls (X× Y)=>φ (((x,y)::k).map pF)) (sh t (y::y'::s''))=0:=
   ih (h.cons x) (y::y'::s'') hs
  rw[e1,zero_add]
  have e2:lift (fun k:Ls (X× Y)=>φ (((x,y)::k).map pF)) (sh (x::t) (y'::s''))=0:=by
   refine lift_zero' (sh_head x t y' s'') ?_
   rintro l ⟨k',rfl⟩
   simp only[Lc];exact h.cons2 _ _
  rw[e2,smul_zero]
lemma sh_snd0:∀(n:ℕ) (t:Ls X) (s:Ls Y) (hn:t.length+s.length=n) {φ:Ls Y->G} (h:Nd φ)
  (ht:2<=t.length),
  lift (fun l=>φ (l.map pd)) (sh t s)=0:=by
 intro n
 induction n with
 | zero=>intro t s hn φ h ht;omega
 | succ n ih=>
  intro t s hn φ h ht
  obtain⟨x,t',rfl⟩:=Le (show t≠[] by rintro rfl;simp at ht)
  obtain⟨x',t'',rfl⟩:=Le (show t'≠[] by rintro rfl;simp at ht)
  rcases s with _ | ⟨y,s⟩
  ·rw[sh_nil_right,mZ]
  rw[sh_nd (h.comp_map _) x (x'::t'') y s (by simp)]
  have e1:lift (fun k:Ls (X× Y)=>φ (((x,y)::k).map pd)) (sh (x'::t'') (y::s))=0:=by
   refine lift_zero' (sh_head x' t'' y s) ?_
   rintro l ⟨k',rfl⟩
   simp only[Lc];exact h.cons2 _ _
  rw[e1,zero_add]
  have e2:lift (fun k:Ls (X× Y)=>φ (((x,y)::k).map pd)) (sh (x::x'::t'') s)=0:=
   ih (x::x'::t'') s (by simp at hn ⊢;omega) (h.cons y) ht
  rw[e2,smul_zero]
end pf
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set
lemma Sup_and {X:Type*} {P Q:Ls X->Prop} {c:Ch X} (h1:c∈Sup P) (h2:c∈Sup Q):
  c∈Sup (fun l=>P l∧Q l):=by
 classical
 let π:Ls X->Ch X:=fun l=>if Q l then of l else 0
 have e:lift π c=c:=by
  have:lift π c=lift of c:=lift_congr h2 (fun l hl=>by simp[π,hl])
  rw[this]
  exact hom_ext (f:=lift of) (g:=AM.id _) (fun l=>by simp) c
 rw[<-e]
 refine lift_mem h1 fun l hl=>?_
 by_cases hq:Q l
 ·simp only[π,hq,if_true];exact of_mem ⟨hl,hq⟩
 ·simp only[π,hq,if_false];exact AS.zero_mem _
lemma Sup_pts {X:Type*} (c:Ch X):∃P:Set X,P.Finite∧c∈Sup (fun l=>∀x∈l,x∈P):=by
 induction c using FreeAbelianGroup.induction_on with
 | zero=>exact⟨∅,finite_empty,AS.zero_mem _⟩
 | of l=>exact⟨{x | x∈l},l.finite_toSet,of_mem (fun x hx=>hx)⟩
 | neg l h=>obtain⟨P,h1,h2⟩:=h;exact⟨P,h1,AS.neg_mem _ h2⟩
 | add a b ha hb=>
  obtain⟨P,h1,h2⟩:=ha
  obtain⟨Q,h3,h4⟩:=hb
  exact⟨P∪Q,h1.union h3,AS.add_mem _ (Sup_mono (fun l h x hx=>Or.inl (h x hx)) h2)
   (Sup_mono (fun l h x hx=>Or.inr (h x hx)) h4)⟩
def Fn {X:Type*} [PseudoMetricSpace X] (δ:ℝ) (l:Ls X):Prop:=∀p∈l,∀q∈l,dist p q<δ
lemma Fn.sub {X:Type*} [PseudoMetricSpace X] {δ:ℝ} {l m:Ls X} (h:Fn δ l) (hm:∀x∈m,x∈l):Fn δ m:=
 fun p hp q hq=>h p (hm p hp) q (hm q hq)
lemma Fn.mono {X:Type*} [PseudoMetricSpace X] {δ δ':ℝ} {l:Ls X} (h:Fn δ l) (hd:δ<=δ'):Fn δ' l:=
 fun p hp q hq=>(h p hp q hq).trans_le hd
lemma cc_Fn {δ : ℝ} (hδ : 0 < δ) : ∃ k0, ∀ k ≥ k0, cc k ∈ Sup (fun l => l.length = 3 ∧ Fn δ l) ∧
   ∃e∈Sup (fun l:Ls S2=>l.length=4∧Fn δ l),cc (k+1)-cc k=D e:=by
 obtain⟨k0,h⟩:=cc_fine (Q:=fun A=>∀p∈A,∀q∈A,dist p q<δ)
  (fun A B hAB hB p hp q hq=>hB p (hAB hp) q (hAB hq))
  (fun x=>⟨Metric.ball x (δ/2),Metric.ball_mem_nhds x (by linarith),fun p hp q hq=>by
   have:=dist_triangle_right p q x
   rw[Metric.mem_ball] at hp hq;linarith⟩)
 have key:∀n,∀l:Ls S2,(l.length=n∧∃A:Set S2,(∀p∈A,∀q∈A,dist p q<δ)∧∀x∈l,x∈A)->
   l.length=n∧Fn δ l:=fun n l ⟨h1,A,hA,h2⟩=>⟨h1,fun p hp q hq=>hA p (h2 p hp) q (h2 q hq)⟩
 refine⟨k0,fun k hk=>?_⟩
 obtain⟨h1,e,he,h2⟩:=h k hk
 exact⟨Sup_mono (key 3) h1,e,Sup_mono (key 4) he,h2⟩
noncomputable def shc {X Y:Type*} (c:Ch X) (d:Ch Y):Ch (X× Y):=lift (fun t=>lift (fun s=>sh t s) d) c
lemma shc_mem {X Y:Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {δ:ℝ} {n m:ℕ} {c:Ch X} {d:Ch Y}
  (hc:c∈Sup (fun l=>l.length=n+1∧Fn δ l)) (hd:d∈Sup (fun l=>l.length=m+1∧Fn δ l)):
  shc c d∈Sup (fun l=>l.length=n+m+1∧Fn δ l):=by
 refine lift_mem hc fun t ht=>lift_mem hd fun s hs=>?_
 refine Sup_mono ?_ (sh_mem {p | p.1∈t∧p.2∈s} _ t s rfl (fun x hx y hy=>⟨hx,hy⟩))
 rintro l ⟨h1,h2⟩
 refine⟨by omega,fun p hp q hq=>?_⟩
 rw[Prod.dist_eq]
 exact max_lt (ht.2 _ (h1 p hp).1 _ (h1 q hq).1) (hs.2 _ (h1 p hp).2 _ (h1 q hq).2)
lemma shc_D {X Y:Type*} {n m:ℕ} {c:Ch X} {d:Ch Y} (h:n+m≠0)
  (hc:c∈Sup (fun l=>l.length=n+1)) (hd:d∈Sup (fun l=>l.length=m+1)):
  D (shc c d)=shc (D c) d+(-1:ℤ)^(n+2)•shc c (D d):=by
 unfold shc
 rw[<-lift_homf D]
 have e:lift (fun t=>D (lift (fun s=>sh t s) d)) c=
   lift (fun t=>lift (fun t'=>lift (fun s=>sh t' s) d) (bd t)+
    (-1:ℤ)^(n+2)•lift (fun s'=>sh t s') (D d)) c:=by
  refine lift_congr hc fun t ht=>?_
  rw[<-lift_homf D]
  have e2:lift (fun s=>D (sh t s)) d=lift (fun s=>lift (fun t'=>sh t' s) (bd t)+
    (-1:ℤ)^(n+2)•lift (fun s'=>sh t s') (bd s)) d:=by
   refine lift_congr hd fun s hs=>?_
   rw[D_sh' t s (by omega),sg,ht]
  rw[e2,lift_addf,lift_zsmulf,lift_swap (fun s t'=>sh t' s),lift_D]
 rw[e,lift_addf,lift_zsmulf,lift_D]
noncomputable def CC (k:ℕ):Ch MM:=shc (cc k) (cc k)
lemma CC_D (k:ℕ):D (CC k)=0:=by
 unfold CC
 rw[shc_D (n:=2) (m:=2) (by norm_num) (cc_len k) (cc_len k),cc_D]
 simp[shc,lift_zerof]
lemma shc_sub_left {X Y:Type*} (c c':Ch X) (d:Ch Y):shc (c-c') d=shc c d-shc c' d:=ms _ _ _
lemma shc_sub_right {X Y:Type*} (c:Ch X) (d d':Ch Y):shc c (d-d')=shc c d-shc c d':=by
 unfold shc;simp only[ms];exact lift_subf _ _ _
theorem CC_Fn {δ : ℝ} (hδ : 0 < δ) : ∃ k0, ∀ k ≥ k0, CC k ∈ Sup (fun l => l.length = 5 ∧ Fn δ l) ∧
   ∃e∈Sup (fun l:Ls MM=>l.length=6∧Fn δ l),CC (k+1)-CC k=D e:=by
 obtain⟨k0,h⟩:=cc_Fn hδ
 refine⟨k0,fun k hk=>?_⟩
 obtain⟨h1,e,he,h2⟩:=h k hk
 obtain⟨h1',-⟩:=h (k+1) (by omega)
 have hel:e∈Sup (fun l:Ls S2=>l.length=3+1):=Sup_mono (fun l h=>h.1) he
 have a1:=cc_len k
 have a2:=cc_len (k+1)
 have a3:=cc_D k
 have a4:=cc_D (k+1)
 unfold CC
 generalize cc k=c at*
 generalize cc (k+1)=c' at*
 have b1:shc c c∈Sup (fun l=>l.length=2+2+1∧Fn δ l):=shc_mem h1 h1
 have b2:shc e c'∈Sup (fun l=>l.length=3+2+1∧Fn δ l):=shc_mem he h1'
 have b3:shc c e∈Sup (fun l=>l.length=2+3+1∧Fn δ l):=shc_mem h1 he
 refine⟨b1,shc e c'+shc c e,AS.add_mem _ b2 b3,?_⟩
 have d1:=shc_D (n:=3) (m:=2) (by norm_num) hel a2
 have d2:=shc_D (n:=2) (m:=3) (by norm_num) a1 hel
 rw[a4] at d1
 rw[a3] at d2
 rw[ma,d1,d2,<-h2,shc_sub_left,shc_sub_right]
 simp[shc,lift_zerof]
lemma CC_len (k:ℕ):CC k∈Sup (fun l:Ls MM=>l.length=5):=by
 refine lift_mem (cc_len k) fun t ht=>lift_mem (cc_len k) fun s hs=>?_
 refine Sup_mono ?_ (sh_mem univ _ t s rfl (fun x hx y hy=>trivial))
 rintro l ⟨h1,h2⟩;omega
lemma cc_u1' (k:ℕ) (a:S2):lift (fun l=>u1 (l.map (fun x=>(x,a)))) (cc k)=1:=by
 let XR:Ls S2->ℝ:=fun l=>match l with
  | [x,y]=>XX (x,a) (y,a)
  | _=>0
 have hs:=Sup_mono (Q:=fun l=>l.length=3∧∃V,Sm V∧∀a∈l,a∈V)
  (fun l hl=>by
   obtain⟨h1,A,⟨a,b,c,hA⟩,h2⟩:=hl
   exact⟨h1,_,Octs_Sm a b c,fun x hx=>hA (h2 x hx)⟩)
  (vert_SQ (SQ_Sd_pow OQ_down octq_OQ k))
 have h1:((lift (fun l=>u1 (l.map (fun x=>(x,a)))) (cc k):ℤ):ℝ)=
   lift (fun l=>((u1 (l.map (fun x=>(x,a))):ℤ):ℝ)) (cc k):=
  (lift_homf (Int.castAddHom ℝ) _ (cc k)).symm
 have h2:lift (fun l=>((u1 (l.map (fun x=>(x,a))):ℤ):ℝ)) (cc k)=
   lift (fun l=>dl XR l+arL l) (cc k):=by
  refine lift_congr hs ?_
  rintro l ⟨hl,V,hV,h⟩
  obtain⟨p,q,r,rfl⟩:=len3 hl
  have hs:SmL [(p,a),(q,a),(r,a)]:=by
   refine⟨V,{a},hV,?_,?_⟩
   ·rintro a rfl b rfl c rfl;simp[T3_diag]
   ·intro s hs
    simp only[Ls.mem_cons,Ls.not_mem_nil,or_false] at hs
    rcases hs with rfl | rfl | rfl<;>exact⟨h _ (by simp),rfl⟩
  simp only[Lc,Ls.map_nil]
  rw[u1_cast hs]
  simp only[dl_cons,dl_nil,XR,arL,ww,ar_same]
  ring
 rw[lift_addf] at h2
 have h3:lift (fun l=>dl XR l) (cc k)=0:=by
  have:=lift_D (φ:=XR) (cc k)
  rw[cc_D,mZ] at this
  exact this.symm
 rw[h3,zero_add,cc_area] at h2
 exact_mod_cast h1.trans h2
lemma UU_int (k:ℕ) (x:MM):lift (fun s=>lift UU (sh [x] s)) (CC k)=1:=by
 have e1:lift (fun s=>lift UU (sh [x] s)) (CC k)=
   lift (cup (AM.mul:ℤ→+ℤ→+ℤ) 2 (fun l=>(fun m=>u1 (m.map (fun a=>(x.1,a)))) (l.map pF))
    (fun l=>(fun m=>u1 (m.map (fun a=>(x.2,a)))) (l.map pd))) (CC k):=by
  refine lift_congr (CC_len k) fun s hs=>?_
  rw[sh_pt UU_nd x s (by rintro rfl;simp at hs)]
  simp only[UU,cup,Ls.map_drop,Ls.map_take,LM]
  rfl
 rw[e1]
 unfold CC shc
 rw[lift_lift]
 have e2:∀t:Ls S2,t.length=3->lift (cup (AM.mul:ℤ→+ℤ→+ℤ) 2 (fun l=>(fun m=>u1 (m.map (fun a=>(x.1,a)))) (l.map pF))
    (fun l=>(fun m=>u1 (m.map (fun a=>(x.2,a)))) (l.map pd))) (lift (fun s=>sh t s) (cc k))=
    u1 (t.map (fun a=>(x.1,a))):=by
  intro t ht
  rw[lift_lift]
  have:lift (fun s=>lift (cup (AM.mul:ℤ→+ℤ→+ℤ) 2 (fun l=>(fun m=>u1 (m.map (fun a=>(x.1,a)))) (l.map pF))
    (fun l=>(fun m=>u1 (m.map (fun a=>(x.2,a)))) (l.map pd))) (sh t s)) (cc k)=
    lift (fun s=>(AM.mul (u1 (t.map (fun a=>(x.1,a)))):ℤ→+ℤ) (u1 (s.map (fun a=>(x.2,a))))) (cc k):=by
   refine lift_congr (cc_len k) fun s hs=>?_
   exact sh_prod _ 2 (u1_nd.comp_map _) (u1_nd.comp_map _) t s ht (by rintro rfl;simp at hs)
  rw[this,lift_homf,cc_u1];simp
 rw[lift_congr (cc_len k) e2,cc_u1]
lemma UU_int' (k:ℕ) (y:MM):lift (fun s=>lift UU (sh s [y])) (CC k)=1:=by
 have e1:lift (fun s=>lift UU (sh s [y])) (CC k)=
   lift (cup (AM.mul:ℤ→+ℤ→+ℤ) 2 (fun l=>(fun m=>u1 (m.map (fun a=>(a,y.1)))) (l.map pF))
    (fun l=>(fun m=>u1 (m.map (fun a=>(a,y.2)))) (l.map pd))) (CC k):=by
  refine lift_congr (CC_len k) fun s hs=>?_
  rw[sh_pt' UU_nd y s (by rintro rfl;simp at hs)]
  simp only[UU,cup,Ls.map_drop,Ls.map_take,LM]
  rfl
 rw[e1]
 unfold CC shc
 rw[lift_lift]
 have e2:∀t:Ls S2,t.length=3->lift (cup (AM.mul:ℤ→+ℤ→+ℤ) 2 (fun l=>(fun m=>u1 (m.map (fun a=>(a,y.1)))) (l.map pF))
    (fun l=>(fun m=>u1 (m.map (fun a=>(a,y.2)))) (l.map pd))) (lift (fun s=>sh t s) (cc k))=
    u1 (t.map (fun a=>(a,y.1))):=by
  intro t ht
  rw[lift_lift]
  have:lift (fun s=>lift (cup (AM.mul:ℤ→+ℤ→+ℤ) 2 (fun l=>(fun m=>u1 (m.map (fun a=>(a,y.1)))) (l.map pF))
    (fun l=>(fun m=>u1 (m.map (fun a=>(a,y.2)))) (l.map pd))) (sh t s)) (cc k)=
    lift (fun s=>(AM.mul (u1 (t.map (fun a=>(a,y.1)))):ℤ→+ℤ) (u1 (s.map (fun a=>(a,y.2))))) (cc k):=by
   refine lift_congr (cc_len k) fun s hs=>?_
   exact sh_prod _ 2 (u1_nd.comp_map _) (u1_nd.comp_map _) t s ht (by rintro rfl;simp at hs)
  rw[this,lift_homf,cc_u1'];simp
 rw[lift_congr (cc_len k) e2,cc_u1']
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set
lemma fine_Sm:∃δ0>0,∀t:Ls MM,Fn δ0 t->
  (∃V,Sm V∧∀x∈t,x.1∈V)∧(∃V,Sm V∧∀x∈t,x.2∈V):=by
 choose U hU hS using Sm_nhds
 obtain⟨δ,hδ,h⟩:=lebesgue_number_lemma_of_metric (c:=fun p=>interior (U p)) (isCompact_univ (X:=S2))
  (fun p=>isOpen_interior) (fun p _=>Set.mem_iUnion.mpr ⟨p,mi.mpr (hU p)⟩)
 refine⟨δ,hδ,fun t ht=>?_⟩
 rcases t with _ | ⟨x,t⟩
 ·exact⟨⟨∅,by rintro a ⟨⟩,by simp⟩,⟨∅,by rintro a ⟨⟩,by simp⟩⟩
 constructor
 ·obtain⟨i,hi⟩:=h x.1 trivial
  refine⟨U i,hS i,fun y hy=>iS (hi (Metric.mem_ball.mpr ?_))⟩
  exact lt_of_le_of_lt (le_max_left _ _) (ht y hy x (by simp))
 ·obtain⟨i,hi⟩:=h x.2 trivial
  refine⟨U i,hS i,fun y hy=>iS (hi (Metric.mem_ball.mpr ?_))⟩
  exact lt_of_le_of_lt (le_max_right _ _) (ht y hy x (by simp))
lemma lift_dl {X G:Type*} [AG G] (φ:Ls X->G) (c:Ch X):lift (dl φ) c=lift φ (D c):=
 (lift_D c).symm
lemma UU_sh {δ0:ℝ} (h0:∀t:Ls MM,Fn δ0 t->
  (∃V,Sm V∧∀x∈t,x.1∈V)∧(∃V,Sm V∧∀x∈t,x.2∈V)) {t s:Ls MM} (ht:Fn δ0 t) (hs:Fn δ0 s):
  lift (dl UU) (sh t s)=0:=by
 obtain⟨⟨V1,a1,b1⟩,⟨V2,a2,b2⟩⟩:=h0 t ht
 obtain⟨⟨W1,c1,d1⟩,⟨W2,c2,d2⟩⟩:=h0 s hs
 refine lift_zero' (sh_mem {p | p.1∈t∧p.2∈s} _ t s rfl (fun x hx y hy=>⟨hx,hy⟩)) ?_
 rintro l ⟨hl,-⟩
 refine UU_coc ⟨V1,W1,a1,c1,?_⟩ ⟨V2,W2,a2,c2,?_⟩
 ·intro p hp;obtain⟨x,hx,rfl⟩:=Lm.mp hp
  exact⟨b1 x.1 (hl x hx).1,d1 x.2 (hl x hx).2⟩
 ·intro p hp;obtain⟨x,hx,rfl⟩:=Lm.mp hp
  exact⟨b2 x.1 (hl x hx).1,d2 x.2 (hl x hx).2⟩
def BL (X:Type*):ℤ→+Ch X→+Ch X:=smulAddHom ℤ (Ch X)
def BR (X:Type*):Ch X→+ℤ→+Ch X:=(smulAddHom ℤ (Ch X)).flip
@[simp]lemma BL_ap {X:Type*} (n:ℤ) (c:Ch X):BL X n c=n•c:=rfl
@[simp]lemma BR_ap {X:Type*} (n:ℤ) (c:Ch X):BR X c n=n•c:=rfl
noncomputable def TT (c:Ch MM) (t:Ls MM):Ch MM:=
 if t=[] then of [] else lift (cup (BL MM) (5-t.length) (fun s=>lift UU (sh t s)) of) c
noncomputable def TT' (c:Ch MM) (t:Ls MM):Ch MM:=
 if t=[] then of [] else lift (cup (BR MM) (t.length-1) of (fun s=>lift UU (sh s t))) c
lemma dl_of {X:Type*} (l:Ls X):dl of l=bd l:=by
 unfold dl;exact hom_ext (f:=lift of) (g:=AM.id _) (fun l=>by simp) _
section
variable{δ0:ℝ} (h0:∀t:Ls MM,Fn δ0 t->
  (∃V,Sm V∧∀x∈t,x.1∈V)∧(∃V,Sm V∧∀x∈t,x.2∈V))
include h0
lemma sh_swapL {t s:Ls MM} (ht:Fn δ0 t) (hs:Fn δ0 s) (h:t.length+s.length≠2):
  lift (fun s'=>lift UU (sh t s')) (bd s)=-sg t•lift (fun t'=>lift UU (sh t' s)) (bd t):=by
 have h1:=congrArg (lift UU) (D_sh' t s h)
 rw[<-lift_dl,UU_sh h0 ht hs,ma,mz,lift_lift,lift_lift] at h1
 have h2:sg t*sg t=1:=by unfold sg;rw[<-mul_pow];simp
 have h3:=congrArg (fun x=>sg t*x) h1
 simp only[sM,mul_zero,mul_add] at h3
 rw[<-mul_assoc,h2] at h3
 simp only[sM]
 linarith
lemma TT_chain {c:Ch MM} (hc:D c=0) (hF:c∈Sup (fun l=>l.length=5∧Fn δ0 l))
  (hi:∀x,lift (fun s=>lift UU (sh [x] s)) c=1) {t:Ls MM} (ht:Fn δ0 t) (h4:t.length<=5) (hne:t≠[]):
  D (TT c t)=lift (TT c) (bd t):=by
 have hpos:=Ls.length_pos_iff.mpr hne
 by_cases h1:t.length=1
 ·obtain⟨x,rfl⟩:=Ls.length_eq_one_iff.mp h1
  simp only[TT,Ls.cons_ne_nil,if_false,bd_cons,bd_nil,mZ,sub_zero,lf,if_true]
  rw[<-lift_homf D]
  have:lift (fun a=>D (cup (BL MM) (5-[x].length) (fun s=>lift UU (sh [x] s)) of a)) c=
    lift (fun s=>(BL MM).flip (of []) (lift UU (sh [x] s))) c:=by
   refine lift_congr hF ?_
   rintro s ⟨hs,-⟩
   obtain⟨a,b,d,e,f,rfl⟩:∃a b d e f,s=[a,b,d,e,f]:=by
    rcases s with _ | ⟨a,_ | ⟨b,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | ⟨g,s⟩⟩⟩⟩⟩⟩<;>simp at hs
    exact⟨a,b,d,e,f,rfl⟩
   simp only[cup,Ls.length_cons,Ls.length_nil,BL_ap,mz,D_of,AM.flip_apply]
   simp[bd_cons]
  rw[this,lift_homf,hi];simp
 have hp:5-t.length+2<=5:=by omega
 simp only[TT,hne,if_false]
 rw[<-lift_homf D]
 set p:=5-t.length with hpdef
 have e1:lift (fun a=>D (cup (BL MM) p (fun s=>lift UU (sh t s)) of a)) c=
   lift (cup (BL MM) p (fun s=>lift UU (sh t s)) (dl of)) c:=by
  congr 2;funext a;simp only[cup,BL_ap,mz,D_of,dl_of]
 have e2:lift (dl (cup (BL MM) p (fun s=>lift UU (sh t s)) of)) c=0:=by
  rw[lift_dl,hc,mZ]
 have e3:lift (dl (cup (BL MM) p (fun s=>lift UU (sh t s)) of)) c=
   lift (fun s=>cup (BL MM) (p+1) (dl (fun s=>lift UU (sh t s))) of s+
    (-1:ℤ)^p•cup (BL MM) p (fun s=>lift UU (sh t s)) (dl of) s) c:=
  lift_congr hF fun s hs=>leibniz _ _ _ _ _ (by omega)
 rw[e3,lift_addf,lift_zsmulf] at e2
 have e4:lift (cup (BL MM) (p+1) (dl (fun s=>lift UU (sh t s))) of) c=
   -sg t•lift (fun s=>lift (fun t'=>cup (BL MM) (p+1) (fun s=>lift UU (sh t' s)) of s) (bd t)) c:=by
  rw[<-lift_zsmulf]
  refine lift_congr hF fun s hs=>?_
  simp only[cup]
  have:dl (fun s=>lift UU (sh t s)) (s.take (p+1+1))=_:=
   sh_swapL h0 ht (hs.2.sub (fun x hx=>Lt hx)) (by
    rw[Ls.length_take];omega)
  rw[this]
  have:=lift_homf ((BL MM).flip (of (s.drop (p+1)))) (fun t'=>lift UU (sh t' (s.take (p+1+1)))) (bd t)
  simp only[AM.flip_apply] at this
  rw[this,mz];rfl
 rw[e4,lift_swap] at e2
 have e5:lift (fun t'=>lift (cup (BL MM) (p+1) (fun s=>lift UU (sh t' s)) of) c) (bd t)=
   lift (TT c) (bd t):=by
  refine lift_congr (bd_mem t) ?_
  rintro m ⟨-,hm⟩
  have:m≠[]:=by rintro rfl;simp at hm;omega
  simp only[TT,this,if_false]
  rw[show 5-m.length=p+1 by omega]
 have e2':-sg t•lift (TT c) (bd t)+(-1:ℤ)^p•D (lift (cup (BL MM) p (fun s=>lift UU (sh t s)) of) c)=0:=by
  rw[<-e5,<-lift_homf D,e1];exact e2
 rw[e1,<-e1,lift_homf D]
 have sgn:(-1:ℤ)^p*sg t=1:=by
  unfold sg;rw[<-pow_add,show p+(t.length+1)=6 by omega];norm_num
 have sq:(-1:ℤ)^p*(-1:ℤ)^p=1:=by rw[<-mul_pow];simp
 have:=congrArg (fun x=>(-1:ℤ)^p•x) e2'
 simp only[smul_add,smul_smul,sq,one_smul,smul_zero,neg_smul,smul_neg,sgn] at this
 exact(neg_add_eq_zero.mp this).symm
lemma TT'_chain {c:Ch MM} (hc:D c=0) (hF:c∈Sup (fun l=>l.length=5∧Fn δ0 l))
  (hi:∀x,lift (fun s=>lift UU (sh s [x])) c=1) {t:Ls MM} (ht:Fn δ0 t) (h4:t.length<=5) (hne:t≠[]):
  D (TT' c t)=lift (TT' c) (bd t):=by
 have hpos:=Ls.length_pos_iff.mpr hne
 by_cases h1:t.length=1
 ·obtain⟨x,rfl⟩:=Ls.length_eq_one_iff.mp h1
  simp only[TT',Ls.cons_ne_nil,if_false,bd_cons,bd_nil,mZ,sub_zero,lf,if_true]
  rw[<-lift_homf D]
  have:lift (fun a=>D (cup (BR MM) ([x].length-1) of (fun s=>lift UU (sh s [x])) a)) c=
    lift (fun s=>(BL MM).flip (of []) (lift UU (sh s [x]))) c:=by
   refine lift_congr hF ?_
   rintro s ⟨hs,-⟩
   obtain⟨a,s,rfl⟩:=Le (show s≠[] by rintro rfl;simp at hs)
   simp only[cup,Ls.length_cons,Ls.length_nil,BR_ap,mz,D_of,AM.flip_apply]
   simp[bd_cons]
  rw[this,lift_homf,hi];simp
 obtain⟨p,hp⟩:∃p,t.length=p+2:=⟨t.length-2,by omega⟩
 simp only[TT',hne,if_false]
 rw[<-lift_homf D,show t.length-1=p+1 by omega]
 have e1:lift (fun a=>D (cup (BR MM) (p+1) of (fun s=>lift UU (sh s t)) a)) c=
   lift (cup (BR MM) (p+1) (dl of) (fun s=>lift UU (sh s t))) c:=by
  congr 2;funext a;simp only[cup,BR_ap,mz,D_of,dl_of]
 have e2:lift (dl (cup (BR MM) p of (fun s=>lift UU (sh s t)))) c=0:=by
  rw[lift_dl,hc,mZ]
 have e3:lift (dl (cup (BR MM) p of (fun s=>lift UU (sh s t)))) c=
   lift (fun s=>cup (BR MM) (p+1) (dl of) (fun s=>lift UU (sh s t)) s+
    (-1:ℤ)^p•cup (BR MM) p of (dl (fun s=>lift UU (sh s t))) s) c:=
  lift_congr hF fun s hs=>leibniz _ _ _ _ _ (by omega)
 rw[e3,lift_addf,lift_zsmulf] at e2
 have e4:lift (cup (BR MM) p of (dl (fun s=>lift UU (sh s t)))) c=
   -(-1:ℤ)^p•lift (fun s=>lift (fun t'=>cup (BR MM) p of (fun s=>lift UU (sh s t')) s) (bd t)) c:=by
  rw[<-lift_zsmulf]
  refine lift_congr hF fun s hs=>?_
  simp only[cup]
  have hf:Fn δ0 (s.drop p):=hs.2.sub (fun x hx=>Ld hx)
  have hl:(s.drop p).length=5-p:=by rw[Ls.length_drop,hs.1]
  have h1:=congrArg (lift UU) (D_sh' (s.drop p) t (by omega))
  rw[<-lift_dl,UU_sh h0 hf ht,ma,mz,lift_lift,lift_lift] at h1
  have:dl (fun s=>lift UU (sh s t)) (s.drop p)=-(-1:ℤ)^p•lift (fun t'=>lift UU (sh (s.drop p) t')) (bd t):=by
   have h2:sg (s.drop p)=(-1:ℤ)^p:=by
    unfold sg;rw[hl]
    have:(-1:ℤ)^(5-p+1)*(-1:ℤ)^p=1:=by
     rw[<-pow_add,show 5-p+1+p=6 by omega];norm_num
    rcases neg_one_pow_eq_or ℤ p with h | h<;>rw[h] at this ⊢<;>linarith
   rw[h2] at h1
   unfold dl
   rw[neg_smul];exact eq_neg_of_add_eq_zero_left h1.symm
  rw[this]
  have:=lift_homf (BR MM (of (s.take (p+1)))) (fun t'=>lift UU (sh (s.drop p) t')) (bd t)
  rw[this,mz]
 rw[e4,lift_swap] at e2
 have e5:lift (fun t'=>lift (cup (BR MM) p of (fun s=>lift UU (sh s t'))) c) (bd t)=
   lift (TT' c) (bd t):=by
  refine lift_congr (bd_mem t) ?_
  rintro m ⟨-,hm⟩
  have:m≠[]:=by rintro rfl;simp at hm;omega
  simp only[TT',this,if_false]
  rw[show m.length-1=p by omega]
 rw[e1,<-e5]
 have sq:(-1:ℤ)^p*(-1:ℤ)^p=1:=by rw[<-mul_pow];simp
 rw[smul_smul,mul_neg,sq,neg_one_smul] at e2
 exact add_neg_eq_zero.mp e2
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set
lemma UU_loc {r1:ℝ} (hr:0<r1):∃δ>0,∀t s s':Ls MM,Fn δ t->Fn δ s->(∀y∈s',y∈s)->
  (∃x∈t,∃y∈s,r1<=dist x y)->lift UU (sh t s')=0∧lift UU (sh s' t)=0:=by
 obtain⟨δ,hδ,h⟩:=UU_far (ρ:=r1/2) (by linarith)
 refine⟨min δ (r1/4),by positivity,fun t s s' ht hs hs' ⟨x,hx,y,hy,hxy⟩=>?_⟩
 have far:∀a∈t,∀b∈s',r1/2<=dist a b:=by
  intro a ha b hb
  have h1:=(hs b (hs' b hb) y hy).trans_le (mr _ _)
  have h2:=(ht x hx a ha).trans_le (mr _ _)
  have h3:=dist_triangle4 x a b y
  linarith
 constructor
 ·refine lift_zero' (sh_mem {p | p.1∈t∧p.2∈s'} _ t s' rfl (fun x hx y hy=>⟨hx,hy⟩)) ?_
  rintro l ⟨h1,-⟩
  rcases l with _ | ⟨p,l⟩
  ·exact UU_len _ (by simp)
  ·refine h _ (fun a ha b hb=>?_) ⟨p,by simp,far _ (h1 p (by simp)).1 _ (h1 p (by simp)).2⟩
   rw[Prod.dist_eq]
   exact max_lt ((ht _ (h1 a ha).1 _ (h1 b hb).1).trans_le (ml _ _))
    ((hs _ (hs' _ (h1 a ha).2) _ (hs' _ (h1 b hb).2)).trans_le (ml _ _))
 ·refine lift_zero' (sh_mem {p | p.1∈s'∧p.2∈t} _ s' t rfl (fun x hx y hy=>⟨hx,hy⟩)) ?_
  rintro l ⟨h1,-⟩
  rcases l with _ | ⟨p,l⟩
  ·exact UU_len _ (by simp)
  ·refine h _ (fun a ha b hb=>?_) ⟨p,by simp,by rw[dc];exact far _ (h1 p (by simp)).2 _ (h1 p (by simp)).1⟩
   rw[Prod.dist_eq]
   exact max_lt ((hs _ (hs' _ (h1 a ha).1) _ (hs' _ (h1 b hb).1)).trans_le (ml _ _))
    ((ht _ (h1 a ha).2 _ (h1 b hb).2).trans_le (ml _ _))
lemma Fn_ball {r δ:ℝ} (h:2*r<=δ) {x:MM} {t:Ls MM} (ht:∀y∈t,dist x y<r):Fn δ t:=by
 intro p hp q hq
 have:=dist_triangle_left p q x
 have h1:=ht p hp
 have h2:=ht q hq
 linarith
def OpLoc (T : ℕ → Ls MM → Ch MM) : Prop := ∀ r1 > 0, ∃ r > 0, r ≤ r1 ∧ ∃ k0, ∀ k ≥ k0, ∀ x : MM, ∀ t : Ls MM,
 t≠[]->t.length<=4->(∀y∈t,dist x y<r)->
 T k t∈Sup (fun m=>(∀y∈m,dist x y<r1)∧m.length=t.length)∧
 HH (fun t=>T k t-of t) id t∈Sup (fun m=>(∀y∈m,dist x y<r1)∧m.length=t.length+1)∧
 T k t-of t=D (HH (fun t=>T k t-of t) id t)+lift (HH (fun t=>T k t-of t) id) (bd t)
lemma OpLoc_of {T:ℕ→Ls MM->Ch MM} (hnil:∀k,T k []=of [])
  (hch : ∃ δ0 > 0, ∃ k0, ∀ k ≥ k0, ∀ t, Fn δ0 t → t.length ≤ 5 → t ≠ [] → D (T k t) = lift (T k) (bd t))
  (hloc : ∀ r1 > 0, ∃ r > 0, ∃ k0, ∀ k ≥ k0, ∀ x : MM, ∀ t : Ls MM, t ≠ [] → t.length ≤ 5 → (∀ y ∈ t, dist x y < r) →
   T k t∈Sup (fun m=>(∀y∈m,dist x y<r1)∧m.length=t.length)):OpLoc T:=by
 intro r1 hr1
 obtain⟨δ0,hδ,k1,h1⟩:=hch
 obtain⟨r,hr,k2,h2⟩:=hloc r1 hr1
 refine⟨min (min r r1) (δ0/2),by positivity,(ml _ _).trans (mr _ _),max k1 k2,fun k hk x t hne ht4 ht=>?_⟩
 have hb:∀m:Ls MM,m.Sublist t->m≠[]->T k m∈Sup (fun m'=>(∀y∈m',dist x y<r1)∧m'.length=m.length):=
  fun m hm hm0=>h2 k ((le_max_right _ _).trans hk) x m hm0 (by have:=hm.length_le;omega)
   (fun y hy=>(ht y (hm.subset hy)).trans_le ((ml _ _).trans (ml _ _)))
 refine⟨hb t (Ls.Sublist.refl t) hne,?_,?_⟩
 ·refine HH_mem _ id {y | dist x y<r1} t (fun y hy=>(ht y hy).trans_le ((ml _ _).trans (mr _ _))) ?_
  intro m hm
  by_cases hm0:m=[]
  ·subst hm0;simp only[hnil,sub_self];exact AS.zero_mem _
  ·refine AS.sub_mem _ (hb m hm hm0) (of_mem ⟨fun y hy=>?_,rfl⟩)
   exact(ht y (hm.subset hy)).trans_le ((ml _ _).trans (mr _ _))
 ·refine HH_spec (fun t=>T k t-of t) id (fun l=>Fn δ0 l∧l.length<=5)
   (fun l m hm hl=>⟨hl.1.sub (fun x hx=>hm.subset hx),hm.length_le.trans hl.2⟩) (by simp[hnil]) ?_ t
   ⟨Fn_ball (r:=min (min r r1) (δ0/2)) (by have:=mr (min r r1) (δ0/2);linarith) ht,by omega⟩
  rintro l ⟨hl1,hl2⟩
  rw[ms,D_of]
  have e:lift (fun t=>T k t-of t) (bd l)=lift (T k) (bd l)-bd l:=by
   rw[lift_subf];congr 1
   exact hom_ext (f:=lift of) (g:=AM.id _) (fun l=>by simp) _
  rw[e]
  by_cases h0:l=[]
  ·subst h0;simp[hnil]
  ·rw[h1 k ((le_max_left _ _).trans hk) l hl1 hl2 h0]
lemma TT_loc:OpLoc (fun k=>TT (CC k)):=by
 obtain⟨δ0,hδ,h0⟩:=fine_Sm
 refine OpLoc_of (fun k=>by simp[TT]) ?_ ?_
 ·obtain⟨k0,hk⟩:=CC_Fn hδ
  exact⟨δ0,hδ,k0,fun k hk' t ht h5 hne=>TT_chain h0 (CC_D k) (hk k hk').1 (UU_int k) ht h5 hne⟩
 ·intro r1 hr1
  obtain⟨δ,hδ,hl⟩:=UU_loc (r1:=r1/2) (by linarith)
  obtain⟨k0,hk⟩:=CC_Fn hδ
  refine⟨min (δ/2) (r1/2),by positivity,k0,fun k hk' x t hne h5 ht=>?_⟩
  simp only[TT,hne,if_false]
  refine lift_mem (hk k hk').1 ?_
  rintro s ⟨hs,hsF⟩
  have hpos:=Ls.length_pos_iff.mpr hne
  by_cases hf:∃a∈t,∃y∈s,r1/2<=dist a y
  ·have:=(hl t s (s.take (5-t.length+1)) (Fn_ball (by have:=ml (δ/2) (r1/2);linarith) ht) hsF
    (fun y hy=>Lt hy) hf).1
   simp only[cup,this,mZ,AM.zero_apply]
   exact AS.zero_mem _
  ·push Not at hf
   simp only[cup,BL_ap]
   refine AS.zsmul_mem _ (of_mem ⟨fun y hy=>?_,by rw[Ls.length_drop];omega⟩) _
   obtain⟨a,t',rfl⟩:=Le hne
   have h1:=hf a (by simp) y (Ld hy)
   have h2:=(ht a (by simp)).trans_le (mr _ _)
   have:=dist_triangle x a y
   linarith
lemma TT'_loc:OpLoc (fun k=>TT' (CC k)):=by
 obtain⟨δ0,hδ,h0⟩:=fine_Sm
 refine OpLoc_of (fun k=>by simp[TT']) ?_ ?_
 ·obtain⟨k0,hk⟩:=CC_Fn hδ
  exact⟨δ0,hδ,k0,fun k hk' t ht h5 hne=>TT'_chain h0 (CC_D k) (hk k hk').1 (UU_int' k) ht h5 hne⟩
 ·intro r1 hr1
  obtain⟨δ,hδ,hl⟩:=UU_loc (r1:=r1/2) (by linarith)
  obtain⟨k0,hk⟩:=CC_Fn hδ
  refine⟨min (δ/2) (r1/2),by positivity,k0,fun k hk' x t hne h5 ht=>?_⟩
  simp only[TT',hne,if_false]
  refine lift_mem (hk k hk').1 ?_
  rintro s ⟨hs,hsF⟩
  have hpos:=Ls.length_pos_iff.mpr hne
  by_cases hf:∃a∈t,∃y∈s,r1/2<=dist a y
  ·have:=(hl t s (s.drop (t.length-1)) (Fn_ball (by have:=ml (δ/2) (r1/2);linarith) ht) hsF
    (fun y hy=>Ld hy) hf).2
   simp only[cup,this,mZ]
   exact AS.zero_mem _
  ·push Not at hf
   simp only[cup,BR_ap]
   refine AS.zsmul_mem _ (of_mem ⟨fun y hy=>?_,by rw[Ls.length_take];omega⟩) _
   obtain⟨a,t',rfl⟩:=Le hne
   have h1:=hf a (by simp) y (Lt hy)
   have h2:=(ht a (by simp)).trans_le (mr _ _)
   have:=dist_triangle x a y
   linarith
theorem CC_dense {ρ : ℝ} (hρ : 0 < ρ) : ∃ k0, ∀ k ≥ k0, ∀ x : MM, ∀ P : Set MM,
  CC k∈Sup (fun l=>∀y∈l,y∈P)->∃y∈P,dist x y<ρ:=by
 obtain⟨δ,hδ,hl⟩:=UU_loc hρ
 obtain⟨k0,hk⟩:=CC_Fn hδ
 refine⟨k0,fun k hk' x P hP=>?_⟩
 by_contra hcon
 push Not at hcon
 have:lift (fun s=>lift UU (sh [x] s)) (CC k)=0:=by
  refine lift_zero' (Sup_and (hk k hk').1 hP) ?_
  rintro s ⟨⟨h5,hF⟩,hsP⟩
  obtain⟨y,s,rfl⟩:=Le (show s≠[] by rintro rfl;simp at h5)
  exact(hl [x] (y::s) (y::s) (fun a ha b hb=>by
   simp only[Ls.mem_singleton] at ha hb;subst ha;subst hb;rw[dist_self];exact hδ) hF (fun _ h=>h)
   ⟨x,by simp,y,by simp,hcon y (hsP y (by simp))⟩).1
 rw[UU_int] at this
 norm_num at this
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
abbrev ZZ:=MM× Zm 2
def shf (σ:Zm 2) (z:ZZ):ZZ:=(z.1,z.2+σ)
def chi (σ:Zm 2):ℤ:=if σ=0 then 1 else -1
lemma chi_zero:chi 0=1:=rfl
lemma chi_add (a b:Zm 2):chi (a+b)=chi a*chi b:=by revert a b;decide
lemma chi_sq (a:Zm 2):chi a*chi a=1:=by revert a;decide
lemma z2_self (a:Zm 2):a+a=0:=by revert a;decide
lemma shf_shf (a b:Zm 2) (z:ZZ):shf a (shf b z)=shf (a+b) z:=by
 simp[shf,add_assoc,add_comm a b]
lemma shf_zero (z:ZZ):shf 0 z=z:=by simp[shf]
structure Tw (ε:MM->MM->Zm 2) (S:Set MM):Prop where
 clo:IsClosed S
 ne:S.Nonempty
 loc:∀x∉S,∃U∈𝓝 x,Good ε U
def sec (ε:MM->MM->Zm 2) (z:ZZ) (p:MM):ZZ:=(p,z.2+ε z.1 p)
@[simp]lemma sec_fst (ε:MM->MM->Zm 2) (z:ZZ) (p:MM):(sec ε z p).1=p:=rfl
lemma sec_shf (ε:MM->MM->Zm 2) (z:ZZ) (σ:Zm 2) (p:MM):sec ε (shf σ z) p=shf σ (sec ε z p):=by
 simp only[sec,shf];congr 1;ring
lemma sec_sec {ε:MM->MM->Zm 2} {W:Set MM} (h:Good ε W) {z:ZZ} {p q:MM} (hz:z.1∈W) (hp:p∈W)
  (hq:q∈W):sec ε (sec ε z p) q=sec ε z q:=by
 simp only[sec];rw[add_assoc,h _ hz _ hp _ hq]
lemma sec_base {ε:MM->MM->Zm 2} {W:Set MM} (h:Good ε W) {z:ZZ} {p q:MM} (hz:z.1∈W) (hp:p∈W)
  (hq:q∈W):sec ε z q=shf (z.2+ε z.1 p) (sec ε (p,0) q):=by
 simp only[sec,shf];rw[<-h _ hz _ hp _ hq];congr 1;ring
def Cl (ε:MM->MM->Zm 2) (z:ZZ) (r:ℝ) (l:Ls ZZ):Prop:=∀w∈l,dist z.1 w.1<r∧w=sec ε z w.1
lemma Cl.eq_map {ε:MM->MM->Zm 2} {z:ZZ} {r:ℝ} {l:Ls ZZ} (h:Cl ε z r l):
  l=(l.map pF).map (sec ε z):=by
 rw[LM]
 conv_lhs=>rw[<-Ls.map_id l]
 exact Lg fun w hw=>(h w hw).2
lemma Cl.sub {ε:MM->MM->Zm 2} {z:ZZ} {r:ℝ} {l m:Ls ZZ} (h:Cl ε z r l) (hm:∀x∈m,x∈l):
  Cl ε z r m:=fun w hw=>h w (hm w hw)
lemma Cl.mono {ε:MM->MM->Zm 2} {z:ZZ} {r r':ℝ} {l:Ls ZZ} (h:Cl ε z r l) (hr:r<=r'):
  Cl ε z r' l:=fun w hw=>⟨(h w hw).1.trans_le hr,(h w hw).2⟩
lemma Cl.of_map {ε:MM->MM->Zm 2} {z:ZZ} {r:ℝ} {t:Ls MM} (h:∀y∈t,dist z.1 y<r):
  Cl ε z r (t.map (sec ε z)):=by
 intro w hw;obtain⟨y,hy,rfl⟩:=Lm.mp hw;exact⟨h y hy,rfl⟩
lemma Cl.ball {ε:MM->MM->Zm 2} {z:ZZ} {r:ℝ} {l:Ls ZZ} (h:Cl ε z r l):
  ∀y∈l.map pF,dist z.1 y<r:=by
 intro y hy;obtain⟨w,hw,rfl⟩:=Lm.mp hy;exact(h w hw).1
def Nr (ε:MM->MM->Zm 2) (S:Set MM) (ρ r:ℝ) (l:Ls ZZ):Prop:=∃z:ZZ,ρ<=infDist z.1 S∧Cl ε z r l
lemma Nr.sub {ε:MM->MM->Zm 2} {S:Set MM} {ρ r:ℝ} {l m:Ls ZZ} (h:Nr ε S ρ r l) (hm:∀x∈m,x∈l):
  Nr ε S ρ r m:=by obtain⟨z,h1,h2⟩:=h;exact⟨z,h1,h2.sub hm⟩
lemma Nr.mono {ε:MM->MM->Zm 2} {S:Set MM} {ρ r ρ' r':ℝ} {l:Ls ZZ} (h:Nr ε S ρ r l) (hρ:ρ'<=ρ)
  (hr:r<=r'):Nr ε S ρ' r' l:=by obtain⟨z,h1,h2⟩:=h;exact⟨z,hρ.trans h1,h2.mono hr⟩
lemma dS_lip (S:Set MM) (x y:MM):infDist x S<=infDist y S+dist x y:=infDist_le_infDist_add_dist
lemma Tw.good {ε:MM->MM->Zm 2} {S:Set MM} (H:Tw ε S) {ρ:ℝ} (hρ:0<ρ):
  ∃r>0,r<=ρ/4∧∀x,ρ<=infDist x S->Good ε (ball x r):=by
 have hc:IsCompact {x:MM | ρ<=infDist x S}:=(isClosed_le cK (continuous_infDist_pt S)).isCompact
 have hh:∀x:{x:MM//ρ<=infDist x S},∃U∈𝓝 x.1,Good ε U:=by
  rintro⟨x,hx⟩
  refine H.loc x (fun h=>?_)
  rw[infDist_zero_of_mem h] at hx;linarith
 choose U hU hl using hh
 obtain⟨δ,hδ,h⟩:=lebesgue_number_lemma_of_metric (c:=fun p=>interior (U p)) hc
  (fun p=>isOpen_interior) (fun p hp=>Set.mem_iUnion.mpr ⟨⟨p,hp⟩,mi.mpr (hU ⟨p,hp⟩)⟩)
 refine⟨min δ (ρ/4),by positivity,mr _ _,fun x hx=>?_⟩
 obtain⟨i,hi⟩:=h x hx
 exact(hl i).mono (((ball_subset_ball (ml _ _)).trans hi).trans iS)
section cochains
variable{ε:MM->MM->Zm 2} {S:Set MM} {G G':Type*} [AG G] [AG G']
def Odd' (φ:Ls ZZ->G):Prop:=∀l,φ (l.map (shf 1))=-φ l
def Even' (φ:Ls ZZ->G):Prop:=∀l,φ (l.map (shf 1))=φ l
def Dg (n:ℕ) (φ:Ls ZZ->G):Prop:=∀l,l.length≠n+1->φ l=0
def EqL (ε:MM->MM->Zm 2) (S:Set MM) (φ ψ:Ls ZZ->G):Prop:=
 ∀ρ>0,∃r>0,∀l,Nr ε S ρ r l->φ l=ψ l
def Aw (ε:MM->MM->Zm 2) (S:Set MM) (φ:Ls ZZ->G):Prop:=
 ∃ρ>0,∀z l,l≠[]->infDist z.1 S<ρ->Cl ε z ρ l->φ l=0
lemma Odd'.shf {φ:Ls ZZ->G} (h:Odd' φ) (σ:Zm 2) (l:Ls ZZ):φ (l.map (shf σ))=chi σ•φ l:=by
 rcases(show σ=0∨σ=1 by revert σ;decide) with rfl | rfl
 ·simp[chi,shf_zero,show(Mo397765.shf 0:ZZ->ZZ)=id from funext shf_zero]
 ·rw[h];simp[chi]
lemma Even'.shf {φ:Ls ZZ->G} (h:Even' φ) (σ:Zm 2) (l:Ls ZZ):φ (l.map (shf σ))=φ l:=by
 rcases(show σ=0∨σ=1 by revert σ;decide) with rfl | rfl
 ·simp[show(Mo397765.shf 0:ZZ->ZZ)=id from funext shf_zero]
 ·rw[h]
lemma Odd'.dl {φ:Ls ZZ->G} (h:Odd' φ):Odd' (dl φ):=by
 intro l
 rw[<-dl_map,show(fun m:Ls ZZ=>φ (m.map (Mo397765.shf 1)))=fun m=>-φ m from funext h]
 unfold Mo397765.dl;rw[lift_negf]
lemma Even'.dl {φ:Ls ZZ->G} (h:Even' φ):Even' (dl φ):=by
 intro l
 rw[<-dl_map,show(fun m:Ls ZZ=>φ (m.map (Mo397765.shf 1)))=φ from funext h]
lemma Dg.dl {n:ℕ} {φ:Ls ZZ->G} (h:Dg n φ):Dg (n+1) (dl φ):=fun l hl=>dl_len h l hl
lemma Odd'.add {φ ψ:Ls ZZ->G} (h:Odd' φ) (h':Odd' ψ):Odd' (φ+ψ):=fun l=>by
 simp only[Pi.add_apply];rw[h,h'];abel
lemma Odd'.sub {φ ψ:Ls ZZ->G} (h:Odd' φ) (h':Odd' ψ):Odd' (φ-ψ):=fun l=>by
 simp only[Pi.sub_apply];rw[h,h'];abel
lemma Odd'.zsmul {φ:Ls ZZ->G} (h:Odd' φ) (n:ℤ):Odd' (n•φ):=fun l=>by
 simp only[Pi.smul_apply];rw[h,smul_neg]
lemma Odd'.hom {φ:Ls ZZ->G} (h:Odd' φ) (f:G→+G'):Odd' (fun l=>f (φ l)):=fun l=>by
 simp only[];rw[h,map_neg]
lemma Odd'.zero:Odd' (0:Ls ZZ->G):=fun l=>by simp
lemma Dg.add {n:ℕ} {φ ψ:Ls ZZ->G} (h:Dg n φ) (h':Dg n ψ):Dg n (φ+ψ):=fun l hl=>by
 simp[h l hl,h' l hl]
lemma Dg.sub {n:ℕ} {φ ψ:Ls ZZ->G} (h:Dg n φ) (h':Dg n ψ):Dg n (φ-ψ):=fun l hl=>by
 simp[h l hl,h' l hl]
lemma Dg.zsmul {n:ℕ} {φ:Ls ZZ->G} (h:Dg n φ) (k:ℤ):Dg n (k•φ):=fun l hl=>by simp[h l hl]
lemma Dg.hom {n:ℕ} {φ:Ls ZZ->G} (h:Dg n φ) (f:G→+G'):Dg n (fun l=>f (φ l)):=fun l hl=>by simp[h l hl]
lemma Dg.zero {n:ℕ}:Dg n (0:Ls ZZ->G):=fun l hl=>rfl
lemma Aw.add {φ ψ:Ls ZZ->G} (h:Aw ε S φ) (h':Aw ε S ψ):Aw ε S (φ+ψ):=by
 obtain⟨a,ha,h⟩:=h;obtain⟨b,hb,h'⟩:=h'
 refine⟨min a b,by positivity,fun z l hl hz hc=>?_⟩
 simp[h z l hl (hz.trans_le (ml _ _)) (hc.mono (ml _ _)),
  h' z l hl (hz.trans_le (mr _ _)) (hc.mono (mr _ _))]
lemma Aw.zsmul {φ:Ls ZZ->G} (h:Aw ε S φ) (k:ℤ):Aw ε S (k•φ):=by
 obtain⟨a,ha,h⟩:=h;exact⟨a,ha,fun z l hl hz hc=>by simp[h z l hl hz hc]⟩
lemma Aw.sub {φ ψ:Ls ZZ->G} (h:Aw ε S φ) (h':Aw ε S ψ):Aw ε S (φ-ψ):=by
 have:=h.add (h'.zsmul (-1));simpa[sub_eq_add_neg] using this
lemma Aw.hom {φ:Ls ZZ->G} (h:Aw ε S φ) (f:G→+G'):Aw ε S (fun l=>f (φ l)):=by
 obtain⟨a,ha,h⟩:=h;exact⟨a,ha,fun z l hl hz hc=>by simp[h z l hl hz hc]⟩
lemma Aw.zero:Aw ε S (0:Ls ZZ->G):=⟨1,one_pos,fun _ _ _ _ _=>rfl⟩
lemma EqL.refl (φ:Ls ZZ->G):EqL ε S φ φ:=fun ρ hρ=>⟨1,one_pos,fun _ _=>rfl⟩
lemma EqL.symm {φ ψ:Ls ZZ->G} (h:EqL ε S φ ψ):EqL ε S ψ φ:=fun ρ hρ=>by
 obtain⟨r,hr,h⟩:=h ρ hρ;exact⟨r,hr,fun l hl=>(h l hl).symm⟩
lemma EqL.map2 {G'':Type*} {φ ψ:Ls ZZ->G} {φ' ψ':Ls ZZ->G'} (f:G->G'->G'') (h:EqL ε S φ ψ) (h':EqL ε S φ' ψ'):
  EqL ε S (fun l=>f (φ l) (φ' l)) (fun l=>f (ψ l) (ψ' l)):=fun ρ hρ=>by
 obtain⟨r,hr,h⟩:=h ρ hρ;obtain⟨r',hr',h'⟩:=h' ρ hρ
 refine⟨min r r',by positivity,fun l hl=>?_⟩
 simp only[]
 rw[h l (hl.mono le_rfl (ml _ _)),h' l (hl.mono le_rfl (mr _ _))]
lemma EqL.trans {φ ψ θ:Ls ZZ->G} (h:EqL ε S φ ψ) (h':EqL ε S ψ θ):EqL ε S φ θ:=fun ρ hρ=>by
 obtain⟨r,hr,h⟩:=h ρ hρ;obtain⟨r',hr',h'⟩:=h' ρ hρ
 exact⟨min r r',by positivity,fun l hl=>(h l (hl.mono le_rfl (ml _ _))).trans (h' l (hl.mono le_rfl (mr _ _)))⟩
lemma EqL.add {φ ψ φ' ψ':Ls ZZ->G} (h:EqL ε S φ ψ) (h':EqL ε S φ' ψ'):EqL ε S (φ+φ') (ψ+ψ'):=h.map2 (·+·) h'
lemma EqL.sub {φ ψ φ' ψ':Ls ZZ->G} (h:EqL ε S φ ψ) (h':EqL ε S φ' ψ'):EqL ε S (φ-φ') (ψ-ψ'):=h.map2 (·-·) h'
lemma EqL.comp {φ ψ:Ls ZZ->G} (h:EqL ε S φ ψ) (f:G->G'):EqL ε S (fun l=>f (φ l)) (fun l=>f (ψ l)):=
 h.map2 (fun a _=>f a) h
lemma EqL.zsmul {φ ψ:Ls ZZ->G} (h:EqL ε S φ ψ) (n:ℤ):EqL ε S (n•φ) (n•ψ):=h.comp (fun x=>n•x)
lemma dl_congr' {X:Type*} {φ ψ:Ls X->G} {l:Ls X} (h:∀m,m.Sublist l->φ m=ψ m):dl φ l=dl ψ l:=
 lift_congr (bd_mem l) (fun m hm=>h m hm.1)
lemma EqL.dl {φ ψ:Ls ZZ->G} (h:EqL ε S φ ψ):EqL ε S (dl φ) (dl ψ):=fun ρ hρ=>by
 obtain⟨r,hr,h⟩:=h ρ hρ
 exact⟨r,hr,fun l hl=>dl_congr' fun m hm=>h m (hl.sub hm.subset)⟩
lemma dl_add' {X:Type*} (φ ψ:Ls X->G):dl (φ+ψ)=dl φ+dl ψ:=funext fun l=>by
 unfold Mo397765.dl;exact lift_addf _ _ _
lemma dl_sub' {X:Type*} (φ ψ:Ls X->G):dl (φ-ψ)=dl φ-dl ψ:=funext fun l=>by
 unfold Mo397765.dl;exact lift_subf _ _ _
lemma dl_zsmul' {X:Type*} (n:ℤ) (φ:Ls X->G):dl (n•φ)=n•dl φ:=funext fun l=>by
 unfold Mo397765.dl;exact lift_zsmulf _ _ _
lemma dl_hom' {X:Type*} (f:G→+G') (φ:Ls X->G):dl (fun l=>f (φ l))=fun l=>f (dl φ l):=funext fun l=>by
 unfold Mo397765.dl;exact lift_homf _ _ _
lemma dl_dl' {X:Type*} (φ:Ls X->G):dl (dl φ)=0:=funext fun l=>dl_dl φ l
lemma dl_zero' {X:Type*}:dl (0:Ls X->G)=0:=funext fun l=>by
 unfold Mo397765.dl;exact lift_zerof _
lemma EqL.unif {φ ψ:Ls ZZ->G} (h:EqL ε S φ ψ) (h1:Aw ε S φ) (h2:Aw ε S ψ):
  ∃r>0,∀l,l≠[]->∀z,Cl ε z r l->φ l=ψ l:=by
 obtain⟨a,ha,h1⟩:=h1;obtain⟨b,hb,h2⟩:=h2
 obtain⟨r,hr,h⟩:=h (min a b) (by positivity)
 refine⟨min r (min a b),by positivity,fun l hl z hz=>?_⟩
 by_cases hzS:min a b<=infDist z.1 S
 ·exact h l ⟨z,hzS,hz.mono (ml _ _)⟩
 ·push Not at hzS
  have hz':=hz.mono (mr _ _)
  rw[h1 z l hl (hzS.trans_le (ml _ _)) (hz'.mono (ml _ _)),
   h2 z l hl (hzS.trans_le (mr _ _)) (hz'.mono (mr _ _))]
structure BC (ε:MM->MM->Zm 2) (S:Set MM) (n:ℕ) (g:Ls ZZ->G):Prop where
 odd:Odd' g
 dg:Dg n g
 coc:EqL ε S (dl g) 0
structure AC (ε:MM->MM->Zm 2) (S:Set MM) (n:ℕ) (g:Ls ZZ->G):Prop extends BC ε S n g where
 aw:Aw ε S g
structure Co (ε:MM->MM->Zm 2) (S:Set MM) (n:ℕ) (g:Ls ZZ->G):Prop where
 odd:Odd' g
 dg:Dg n g
 aw:Aw ε S g
lemma Aw.dl {n:ℕ} {g:Ls ZZ->G} (h:Aw ε S g) (hd:Dg n g):Aw ε S (dl g):=by
 obtain⟨ρ,hρ,h⟩:=h
 refine⟨ρ,hρ,fun z l hl hz hc=>lift_zero' (bd_mem l) fun m hm=>?_⟩
 by_cases h0:m=[]
 ·subst h0;exact hd _ (by simp)
 ·exact h z m h0 hz (hc.sub hm.1.subset)
lemma dl_unif {n:ℕ} {g:Ls ZZ->G} (hd:Dg n g) (h:Aw ε S g) (hc:EqL ε S (dl g) 0):
  ∃r>0,∀z l,Cl ε z r l->dl g l=0:=by
 obtain⟨r,hr,h1⟩:=hc.unif (h.dl hd) Aw.zero
 refine⟨r,hr,fun z l hl=>?_⟩
 by_cases h0:l=[]
 ·subst h0;rfl
 ·exact h1 l h0 z hl
end cochains
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
variable{ε:MM->MM->Zm 2} {S:Set MM} {G:Type*} [AG G]
def lft (ε:MM->MM->Zm 2):Ls MM→Ls ZZ
 | []=>[]
 | x::l=>(x::l).map (sec ε (x,0))
lemma lft_cons (x:MM) (l:Ls MM):lft ε (x::l)=(x::l).map (sec ε (x,0)):=rfl
lemma lft_len (l:Ls MM):(lft ε l).length=l.length:=by cases l<;>simp[lft]
lemma lft_ne {l:Ls MM} (h:l≠[]):lft ε l≠[]:=by
 intro h0;have:=lft_len (ε:=ε) l;rw[h0] at this;exact h (Lz.mp this.symm)
lemma lft_fst (l:Ls MM):(lft ε l).map pF=l:=by
 cases l with
 | nil=>rfl
 | cons x l=>
  rw[lft_cons,LM]
  conv_rhs=>rw[<-Ls.map_id (x::l)]
  rfl
noncomputable def II (ε:MM->MM->Zm 2) (k:ℕ) (ψ:Ls ZZ->G):G:=lift (fun m=>ψ (lft ε m)) (CC k)
def In (ε:MM->MM->Zm 2) (ψ:Ls ZZ->G) (n:G):Prop:=∀ᶠ k in atTop,II ε k ψ=n
lemma In.unique {ψ:Ls ZZ->G} {a b:G} (h:In ε ψ a) (h':In ε ψ b):a=b:=by
 obtain⟨k,h1,h2⟩:=(h.and h').exists
 exact h1.symm.trans h2
lemma In.add {φ ψ:Ls ZZ->G} {a b:G} (h:In ε φ a) (h':In ε ψ b):In ε (φ+ψ) (a+b):=by
 filter_upwards [h,h'] with k h1 h2
 rw[<-h1,<-h2];exact lift_addf _ _ _
lemma In.sub {φ ψ:Ls ZZ->G} {a b:G} (h:In ε φ a) (h':In ε ψ b):In ε (φ-ψ) (a-b):=by
 filter_upwards [h,h'] with k h1 h2
 rw[<-h1,<-h2];exact lift_subf _ _ _
lemma In.zsmul {φ:Ls ZZ->G} {a:G} (h:In ε φ a) (n:ℤ):In ε (n•φ) (n•a):=by
 filter_upwards [h] with k h1
 rw[<-h1];exact lift_zsmulf _ _ _
lemma In.hom {G':Type*} [AG G'] {φ:Ls ZZ->G} {a:G} (h:In ε φ a) (f:G→+G'):In ε (fun l=>f (φ l)) (f a):=by
 filter_upwards [h] with k h1
 rw[<-h1];exact lift_homf _ _ _
lemma lft_Cl {x:MM} {l:Ls MM} {r:ℝ} (h:Fn r (x::l)):Cl ε (x,0) r (lft ε (x::l)):=by
 rw[lft_cons];exact Cl.of_map fun y hy=>h x (by simp) y hy
lemma ne_of_len5 {l:Ls MM} (h:l.length=5):l≠[]:=by rintro rfl;simp at h
lemma II_congr {φ ψ:Ls ZZ->G} (h:EqL ε S φ ψ) (h1:Aw ε S φ) (h2:Aw ε S ψ):
  ∀ᶠ k in atTop,II ε k φ=II ε k ψ:=by
 obtain⟨r,hr,h⟩:=h.unif h1 h2
 obtain⟨k0,hk⟩:=CC_Fn hr
 filter_upwards [eventually_ge_atTop k0] with k hk'
 refine lift_congr (hk k hk').1 ?_
 rintro m ⟨h5,hF⟩
 obtain⟨x,m,rfl⟩:=Le (ne_of_len5 h5)
 exact h _ (lft_ne (by simp)) (x,0) (lft_Cl hF)
lemma In.congr {φ ψ:Ls ZZ->G} {a:G} (hi:In ε φ a) (h:EqL ε S φ ψ) (h1:Aw ε S φ) (h2:Aw ε S ψ):In ε ψ a:=by
 filter_upwards [hi,II_congr h h1 h2] with k h3 h4
 rw[<-h4,h3]
lemma Cl.head_sec {W:Set MM} (h:Good ε W) {x y:MM} {m:Ls MM} (hx:x∈W) (hm:∀z∈y::m,z∈W):
  (y::m).map (sec ε (x,0))=(lft ε (y::m)).map (shf (0+ε x y)):=by
 rw[lft_cons,LM]
 exact Lg fun z hz=>sec_base (z:=(x,0)) h hx (hm y (by simp)) (hm z hz)
lemma dl_lftR (H:Tw ε S) {ρ:ℝ} (hρ:0<ρ):∃r>0,∀{n:ℕ} {ν:Ls ZZ->G},Even' ν->Dg n ν->
  (∀z l,l≠[]->infDist z.1 S<ρ->Cl ε z ρ l->ν l=0)->
  ∀m:Ls MM,Fn r m->dl (fun l=>ν (lft ε l)) m=dl ν (lft ε m):=by
 obtain⟨r,hr,hrρ,hg⟩:=H.good (ρ:=min ρ ρ/2) (by positivity)
 set ρ1:=ρ with hρ1'
 set ρ2:=ρ with hρ2'
 have hr1:r<=ρ1:=by have:=ml ρ1 ρ2;linarith
 have hr2:r<=ρ2:=by have:=mr ρ1 ρ2;linarith
 refine⟨r,by positivity,fun{n ν} he hd h2 m hm=>?_⟩
 have h1:∀z l,l≠[]->infDist z.1 S<ρ->Cl ε z ρ l->dl ν l=0:=fun z l hl hz hc=>
  lift_zero' (bd_mem l) fun m hm=>by
   by_cases h0:m=[]
   ·subst h0;exact hd _ (by simp)
   ·exact h2 z m h0 hz (hc.sub hm.1.subset)
 rcases m with _ | ⟨x,m⟩
 ·rfl
 by_cases hx : infDist x S < min ρ1 ρ2 / 2
 ·have hx1:infDist x S<ρ1:=by have:=ml ρ1 ρ2;linarith
  rw[h1 (x,0) _ (lft_ne (by simp)) hx1 ((lft_Cl hm).mono hr1)]
  refine lift_zero' (bd_mem _) ?_
  rintro m' ⟨hs,-⟩
  rcases m' with _ | ⟨y,m'⟩
  ·exact hd _ (by simp[lft])
  ·have h3:=hm y (hs.subset (by simp)) x (by simp)
   have h4:=dS_lip S y x
   have h5:=mr ρ1 ρ2
   exact h2 (y,0) _ (lft_ne (by simp)) (by simp only[];linarith)
    ((lft_Cl (hm.sub (fun z hz=>hs.subset hz))).mono hr2)
 ·rw[lft_cons,<-dl_map]
  refine dl_congr' fun m' hs=>?_
  rcases m' with _ | ⟨y,m'⟩
  ·rfl
  have hG:=hg x (not_lt.mp hx)
  rw[Cl.head_sec hG (mem_ball_self hr) (fun z hz=>by
   rw[mem_ball,dc];exact hm x (by simp) z (hs.subset hz)),he.shf]
lemma dl_lft (H:Tw ε S) {n:ℕ} {ν:Ls ZZ->G} (he:Even' ν) (hd:Dg n ν) (ha:Aw ε S ν):
  ∃r>0,∀m:Ls MM,Fn r m->dl (fun l=>ν (lft ε l)) m=dl ν (lft ε m):=by
 obtain⟨ρ,hρ,h⟩:=ha
 obtain⟨r,hr,h1⟩:=dl_lftR (G:=G) H hρ
 exact⟨r,hr,h1 he hd h⟩
lemma In_unif (H : Tw ε S) {ρ rc : ℝ} (hρ : 0 < ρ) (hrc : 0 < rc) : ∃ k0, ∀ k ≥ k0, ∀ {n : ℕ} {ψ : Ls ZZ → G}, Even' ψ → Dg n ψ →
  (∀z l,l≠[]->infDist z.1 S<ρ->Cl ε z ρ l->ψ l=0)->(∀z l,Cl ε z rc l->dl ψ l=0)->In ε ψ (II ε k ψ):=by
 obtain⟨r,hr,h⟩:=dl_lftR (G:=G) H hρ
 obtain⟨k0,hk⟩:=CC_Fn (δ:=min r rc) (by positivity)
 refine⟨k0,fun k0' hk0' {n ψ} he hd ha hc=>?_⟩
 have step : ∀ k ≥ k0, II ε (k + 1) ψ = II ε k ψ := by
  intro k hk'
  obtain⟨-,e,hee,h2⟩:=hk k hk'
  have:II ε (k+1) ψ-II ε k ψ=0:=by
   unfold II
   rw[<-ms,h2,<-lift_dl]
   refine lift_zero' hee fun m hm=>?_
   rw[h he hd ha m (hm.2.mono (ml _ _))]
   rcases m with _ | ⟨x,m⟩
   ·rfl
   ·exact hc (x,0) _ (lft_Cl (hm.2.mono (mr _ _)))
  exact sub_eq_zero.mp this
 filter_upwards [eventually_ge_atTop k0'] with k hk'
 induction k,hk' using Nat.le_induction with
 | base=>rfl
 | succ k hk' ih=>rw[step k (hk0'.trans hk'),ih]
lemma In_dl (H:Tw ε S) {n:ℕ} {ν:Ls ZZ->G} (he:Even' ν) (hd:Dg n ν) (ha:Aw ε S ν):In ε (dl ν) 0:=by
 obtain⟨r,hr,h⟩:=dl_lft H he hd ha
 obtain⟨k0,hk⟩:=CC_Fn hr
 filter_upwards [eventually_ge_atTop k0] with k hk'
 have:II ε k (dl ν)=lift (dl (fun l=>ν (lft ε l))) (CC k):=
  lift_congr (hk k hk').1 fun m hm=>(h m hm.2).symm
 rw[this,lift_dl,CC_D,mZ]
lemma In_exists (H:Tw ε S) {n:ℕ} {ψ:Ls ZZ->G} (he:Even' ψ) (hd:Dg n ψ) (ha:Aw ε S ψ) (hc:EqL ε S (dl ψ) 0):
  ∃a,In ε ψ a:=by
 obtain⟨rc,hrc,h'⟩:=dl_unif hd ha hc
 obtain⟨ρ,hρ,ha⟩:=ha
 obtain⟨k0,hk⟩:=In_unif (G:=G) H hρ hrc
 exact⟨_,hk k0 le_rfl he hd ha h'⟩
variable{G₁ G₂ G₃:Type*} [AG G₁] [AG G₂] [AG G₃] (B:G₁→+G₂→+G₃)
lemma cup_Dg {p q:ℕ} {φ:Ls ZZ->G₁} {ψ:Ls ZZ->G₂} (h1:Dg p φ) (h2:Dg q ψ):Dg (p+q) (cup B p φ ψ):=by
 intro l hl
 by_cases h:l.length<=p
 ·simp only[cup];rw[h1 _ (by rw[Ls.length_take];omega)];simp
 ·simp only[cup];rw[h2 _ (by rw[Ls.length_drop];omega)];simp
lemma cup_even {p:ℕ} {φ:Ls ZZ->G₁} {ψ:Ls ZZ->G₂} (h1:Odd' φ) (h2:Odd' ψ):Even' (cup B p φ ψ):=by
 intro l
 simp only[cup,<-Ls.map_take,<-Ls.map_drop];rw[h1,h2];simp
lemma cup_aw_left {p q:ℕ} {φ:Ls ZZ->G₁} {ψ:Ls ZZ->G₂} (h:Aw ε S φ) (h1:Dg p φ):Aw ε S (cup B p φ ψ):=by
 obtain⟨ρ,hρ,h⟩:=h
 refine⟨ρ,hρ,fun z l hl hz hc=>?_⟩
 simp only[cup]
 by_cases h0:l.take (p+1)=[]
 ·rw[h0,h1 [] (by simp)];simp
 ·rw[h z _ h0 hz (hc.sub fun x hx=>Lt hx)];simp
lemma cup_aw_right {p q:ℕ} {φ:Ls ZZ->G₁} {ψ:Ls ZZ->G₂} (h:Aw ε S ψ) (h1:Dg q ψ):Aw ε S (cup B p φ ψ):=by
 obtain⟨ρ,hρ,h⟩:=h
 refine⟨ρ,hρ,fun z l hl hz hc=>?_⟩
 simp only[cup]
 by_cases h0:l.drop p=[]
 ·rw[h0,h1 [] (by simp)];simp
 ·rw[h z _ h0 hz (hc.sub fun x hx=>Ld hx)];simp
lemma cup_EqL {p:ℕ} {φ φ':Ls ZZ->G₁} {ψ ψ':Ls ZZ->G₂} (h:EqL ε S φ φ') (h':EqL ε S ψ ψ'):
  EqL ε S (cup B p φ ψ) (cup B p φ' ψ'):=fun ρ hρ=>by
 obtain⟨r,hr,h⟩:=h ρ hρ;obtain⟨r',hr',h'⟩:=h' ρ hρ
 refine⟨min r r',by positivity,fun l hl=>?_⟩
 simp only[cup]
 rw[h _ ((hl.sub fun x hx=>Lt hx).mono le_rfl (ml _ _)),
  h' _ ((hl.sub fun x hx=>Ld hx).mono le_rfl (mr _ _))]
lemma cup_leib {p q:ℕ} {φ:Ls ZZ->G₁} {ψ:Ls ZZ->G₂} (h1:Dg p φ) (h2:Dg q ψ):
  dl (cup B p φ ψ)=cup B (p+1) (dl φ) ψ+(-1:ℤ)^p•cup B p φ (dl ψ):=by
 funext l
 by_cases hl:p+2<=l.length
 ·exact leibniz B p φ ψ l hl
 ·rw[(cup_Dg B h1 h2).dl l (by omega)]
  simp only[Pi.add_apply,Pi.smul_apply,cup]
  rw[h2 _ (by rw[Ls.length_drop];omega),h2.dl _ (by rw[Ls.length_drop];omega)]
  simp
lemma cup_zero_left {p:ℕ} (ψ:Ls ZZ->G₂):cup B p (0:Ls ZZ->G₁) ψ=0:=by funext l;simp[cup]
lemma cup_zero_right {p:ℕ} (φ:Ls ZZ->G₁):cup B p φ (0:Ls ZZ->G₂)=0:=by funext l;simp[cup]
lemma cup_add_left {p:ℕ} (φ φ':Ls ZZ->G₁) (ψ:Ls ZZ->G₂):cup B p (φ+φ') ψ=cup B p φ ψ+cup B p φ' ψ:=by
 funext l;simp[cup]
lemma cup_add_right {p:ℕ} (φ:Ls ZZ->G₁) (ψ ψ':Ls ZZ->G₂):cup B p φ (ψ+ψ')=cup B p φ ψ+cup B p φ ψ':=by
 funext l;simp[cup]
lemma cup_sub_left {p:ℕ} (φ φ':Ls ZZ->G₁) (ψ:Ls ZZ->G₂):cup B p (φ-φ') ψ=cup B p φ ψ-cup B p φ' ψ:=by
 funext l;simp[cup]
lemma cup_sub_right {p:ℕ} (φ:Ls ZZ->G₁) (ψ ψ':Ls ZZ->G₂):cup B p φ (ψ-ψ')=cup B p φ ψ-cup B p φ ψ':=by
 funext l;simp[cup]
lemma cup_zsmul_left {p:ℕ} (n:ℤ) (φ:Ls ZZ->G₁) (ψ:Ls ZZ->G₂):cup B p (n•φ) ψ=n•cup B p φ ψ:=by
 funext l;simp[cup]
lemma cup_zsmul_right {p:ℕ} (n:ℤ) (φ:Ls ZZ->G₁) (ψ:Ls ZZ->G₂):cup B p φ (n•ψ)=n•cup B p φ ψ:=by
 funext l;simp[cup]
lemma cup_coc {p q:ℕ} {φ:Ls ZZ->G₁} {ψ:Ls ZZ->G₂} (h1:BC ε S p φ) (h2:BC ε S q ψ):
  EqL ε S (dl (cup B p φ ψ)) 0:=by
 rw[cup_leib B h1.dg h2.dg]
 have e1:EqL ε S (cup B (p+1) (dl φ) ψ) 0:=by
  have:=cup_EqL B (p:=p+1) h1.coc (EqL.refl ψ);rwa[cup_zero_left] at this
 have e2:EqL ε S (cup B p φ (dl ψ)) 0:=by
  have:=cup_EqL B (p:=p) (EqL.refl φ) h2.coc;rwa[cup_zero_right] at this
 have:=e1.add (e2.zsmul ((-1:ℤ)^p))
 simpa using this
lemma cup_In_exists (H:Tw ε S) {p q:ℕ} {φ:Ls ZZ->G₁} {ψ:Ls ZZ->G₂} (h1:BC ε S p φ) (h2:AC ε S q ψ):
  ∃a,In ε (cup B p φ ψ) a:=
 In_exists H (cup_even B h1.odd h2.odd) (cup_Dg B h1.dg h2.dg) (cup_aw_right B (q:=q) h2.aw h2.dg) (cup_coc B h1 h2.toBC)
lemma cup_In_dl_right (H:Tw ε S) {p q:ℕ} {φ:Ls ZZ->G₁} {ν:Ls ZZ->G₂} (h1:BC ε S p φ) (h2:Co ε S q ν):
  In ε (cup B p φ (dl ν)) 0:=by
 have h3:=In_dl H (cup_even B (p:=p) h1.odd h2.odd) (cup_Dg B h1.dg h2.dg) (cup_aw_right B (q:=q) h2.aw h2.dg)
 rw[cup_leib B h1.dg h2.dg] at h3
 have e1:EqL ε S (cup B (p+1) (dl φ) ν) 0:=by
  have:=cup_EqL B (p:=p+1) h1.coc (EqL.refl ν);rwa[cup_zero_left] at this
 have a2:Aw ε S ((-1:ℤ)^p•cup B p φ (dl ν)):=(cup_aw_right B (q:=q+1) (h2.aw.dl h2.dg) h2.dg.dl).zsmul _
 have h4:In ε ((-1:ℤ)^p•cup B p φ (dl ν)) 0:=by
  refine h3.congr (S:=S) ?_ ((cup_aw_right B (q:=q) h2.aw h2.dg).add a2) a2
  simpa using e1.add (EqL.refl ((-1:ℤ)^p•cup B p φ (dl ν)))
 have h5:=h4.zsmul ((-1:ℤ)^p)
 rw[smul_smul,<-mul_pow] at h5
 simpa using h5
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
variable{ε:MM->MM->Zm 2} {S:Set MM} {G:Type*} [AG G]
lemma chi_one_add (a:Zm 2):chi (1+a)=-chi a:=by revert a;decide
noncomputable def Th (ε:MM->MM->Zm 2) (a:Ls ZZ->G) (T:Ls MM->Ch MM):Ls ZZ->G
 | []=>0
 | w::l=>lift (fun m=>a (m.map (sec ε w))) (T ((w::l).map pF))
lemma Th_odd {a:Ls ZZ->G} (h:Odd' a) (T:Ls MM->Ch MM):Odd' (Th ε a T):=by
 intro l
 rcases l with _ | ⟨w,l⟩
 ·simp[Th]
 ·simp only[Th,Lc,LM]
  have e1:(pF∘shf 1:ZZ->MM)=pF:=rfl
  have e2:(shf 1 w).1=w.1:=rfl
  rw[e1,e2]
  have:(fun m:Ls MM=>a (m.map (sec ε (shf 1 w))))=fun m=>-a (m.map (sec ε w)):=by
   funext m
   rw[<-h,LM]
   congr 1
   exact Lg fun p _=>sec_shf ε w 1 p
  rw[this,lift_negf]
lemma Th_eq {W:Set MM} (hG:Good ε W) (a:Ls ZZ->G) (T:Ls MM->Ch MM) {z:ZZ} (hz:z.1∈W) {t:Ls MM} (ht:t≠[])
  (htW:∀y∈t,y∈W) (hT:T t∈Sup (fun m=>∀y∈m,y∈W)):
  Th ε a T (t.map (sec ε z))=lift (fun m=>a (m.map (sec ε z))) (T t):=by
 obtain⟨x,t,rfl⟩:=Le ht
 simp only[Lc,Th,LM]
 have e1:((sec ε z x).1::t.map (pF∘sec ε z))=x::t:=by
  congr 1
  conv_rhs=>rw[<-Ls.map_id t]
  rfl
 rw[e1]
 refine lift_congr hT fun m hm=>?_
 congr 1
 exact Lg fun p hp=>sec_sec hG hz (htW x (by simp)) (hm p hp)
lemma Th_homot (H:Tw ε S) {T:ℕ→Ls MM->Ch MM} (hT:OpLoc T) {n:ℕ} (hn:1<=n) (hn3:n<=3) {a:Ls ZZ->G}
  {ρ rc:ℝ} (hρ:0<ρ) (hrc:0<rc):
  ∃ r > 0, ∃ k0, ∀ k ≥ k0, ∀ z : ZZ, ρ ≤ infDist z.1 S → (∀ l, Cl ε z rc l → dl a l = 0) → ∀ l, Cl ε z r l → l.length = n + 1 →
   Th ε a (T k) l-a l=dl (Th ε a (HH (fun t=>T k t-of t) id)) l:=by
 obtain⟨rg,hrg,hrgρ,hg⟩:=H.good hρ
 obtain⟨r,hr,hr1,k0,h⟩:=hT (min rg rc) (by positivity)
 refine⟨r,hr,k0,fun k hk z hz hac l hl hln=>?_⟩
 have hG:=hg _ hz
 have hz0:=mem_ball_self (x:=z.1) hrg
 set t:=l.map pF with ht
 have hlt:l=t.map (sec ε z):=hl.eq_map
 have htb:∀y∈t,dist z.1 y<r:=hl.ball
 have htl:t.length=n+1:=by rw[ht,Ls.length_map,hln]
 have ht0:t≠[]:=by rintro h0;rw[h0] at htl;simp at htl
 have sW : ∀ {y : MM}, dist z.1 y < min rg rc → y ∈ ball z.1 rg := fun hy => by
  rw[mem_ball,dc];exact hy.trans_le (ml _ _)
 have htW:∀y∈t,y∈ball z.1 rg:=fun y hy=>sW ((htb y hy).trans_le hr1)
 obtain⟨h1,h2,h3⟩:=h k hk z.1 t ht0 (by omega) htb
 set aa:Ls MM->G:=fun m=>a (m.map (sec ε z)) with haa
 have e1:Th ε a (T k) l=lift aa (T k t):=by
  rw[hlt];exact Th_eq hG a (T k) hz0 ht0 htW (Sup_mono (fun m hm y hy=>sW (hm.1 y hy)) h1)
 have e2:dl (Th ε a (HH (fun t=>T k t-of t) id)) l=
   lift (fun t'=>lift aa (HH (fun t=>T k t-of t) id t')) (bd t):=by
  rw[hlt,<-dl_map]
  refine lift_congr (bd_mem t) ?_
  rintro t' ⟨hs,hsl⟩
  have ht'0:t'≠[]:=by rintro rfl;simp at hsl;omega
  exact Th_eq hG a _ hz0 ht'0 (fun y hy=>htW y (hs.subset hy))
   (Sup_mono (fun m hm y hy=>sW (hm.1 y hy)) (h k hk z.1 t' ht'0 (by have:=hs.length_le;omega) (fun y hy=>htb y (hs.subset hy))).2.1)
 have e3:a l=lift aa (of t):=by rw[lf,haa];simp only[];rw[<-hlt]
 have e4:lift aa (D (HH (fun t=>T k t-of t) id t))=0:=by
  rw[<-lift_dl]
  refine lift_zero' h2 fun m hm=>?_
  rw[haa,dl_map]
  exact hac _ (Cl.of_map fun y hy=>(hm.1 y hy).trans_le (mr _ _))
 rw[e1,e2,e3,<-ms,h3,ma,e4,zero_add,lift_lift]
noncomputable def Ut (ε:MM->MM->Zm 2):Ls ZZ→Ls ZZ->ℤ
 | w::l,v::m=>chi (w.2+ε w.1 v.1+v.2)*lift UU (sh ((w::l).map pF) ((v::m).map pF))
 | _,_=>0
noncomputable def Uw (ε:MM->MM->Zm 2) (b:Ch ZZ) (l:Ls ZZ):ℤ:=lift (Ut ε l) b
lemma Ut_nil_left (m:Ls ZZ):Ut ε [] m=0:=by cases m<;>rfl
lemma Ut_nil_right (l:Ls ZZ):Ut ε l []=0:=by cases l<;>rfl
lemma Ut_odd_left (m:Ls ZZ):Odd' (fun l=>Ut ε l m):=by
 intro l
 rcases l with _ | ⟨w,l⟩
 ·simp[Ut_nil_left]
 rcases m with _ | ⟨v,m⟩
 ·simp[Ut_nil_right]
 simp only[Ut,Lc,LM]
 have e1:(pF∘shf 1:ZZ->MM)=pF:=rfl
 have e2:(shf 1 w).1=w.1:=rfl
 have e3:chi ((shf 1 w).2+ε w.1 v.1+v.2)=-chi (w.2+ε w.1 v.1+v.2):=by
  rw[show(shf 1 w).2+ε w.1 v.1+v.2=1+(w.2+ε w.1 v.1+v.2) by simp only[shf];ring,chi_one_add]
 rw[e1,e2,e3];ring
lemma Ut_odd_right (l:Ls ZZ):Odd' (Ut ε l):=by
 intro m
 rcases l with _ | ⟨w,l⟩
 ·simp[Ut_nil_left]
 rcases m with _ | ⟨v,m⟩
 ·simp[Ut_nil_right]
 simp only[Ut,Lc,LM]
 have e1:(pF∘shf 1:ZZ->MM)=pF:=rfl
 have e2:(shf 1 v).1=v.1:=rfl
 have e3:chi (w.2+ε w.1 v.1+(shf 1 v).2)=-chi (w.2+ε w.1 v.1+v.2):=by
  rw[show w.2+ε w.1 v.1+(shf 1 v).2=1+(w.2+ε w.1 v.1+v.2) by simp only[shf];ring,chi_one_add]
 rw[e1,e2,e3];ring
lemma Ut_len (l m:Ls ZZ) (h:l.length+m.length≠6):Ut ε l m=0:=by
 rcases l with _ | ⟨w,l⟩
 ·exact Ut_nil_left _
 rcases m with _ | ⟨v,m⟩
 ·exact Ut_nil_right _
 simp only[Ut]
 rw[lift_zero' (sh_mem univ _ ((w::l).map pF) ((v::m).map pF) rfl (fun _ _ _ _=>trivial)),mul_zero]
 rintro k ⟨-,hk⟩
 refine UU_len k (fun h5=>h ?_)
 rw[h5,Ls.length_map,Ls.length_map] at hk;omega
lemma Uw_odd (b:Ch ZZ):Odd' (Uw ε b):=by
 intro l
 unfold Uw
 have:=Ut_odd_left (ε:=ε)
 rw[show Ut ε (l.map (shf 1))=fun m=>-Ut ε l m from funext fun m=>this m l,lift_negf]
lemma Uw_Dg {n q:ℕ} (hq:n+q=4) {b:Ch ZZ} (hb:b∈Sup (fun m=>m.length=q+1)):Dg n (Uw ε b):=fun l hl=>
 lift_zero' hb fun m hm=>Ut_len l m (by omega)
lemma Uw_add (b b':Ch ZZ):Uw ε (b+b')=Uw ε b+Uw ε b':=funext fun l=>ma _ _ _
lemma Uw_sub (b b':Ch ZZ):Uw ε (b-b')=Uw ε b-Uw ε b':=funext fun l=>ms _ _ _
lemma Uw_zsmul (n:ℤ) (b:Ch ZZ):Uw ε (n•b)=n•Uw ε b:=funext fun l=>mz _ _ _
def BR':Ch ZZ→+ℤ→+Ch ZZ:=(smulAddHom ℤ (Ch ZZ)).flip
def Bs (G:Type*) [AG G]:G→+ℤ→+G:=(smulAddHom ℤ G).flip
@[simp]lemma BR'_ap (n:ℤ) (c:Ch ZZ):BR' c n=n•c:=rfl
@[simp]lemma Bs_ap (n:ℤ) (c:G):Bs G c n=n•c:=rfl
noncomputable def wa (ε:MM->MM->Zm 2) (k p:ℕ) (a:Ls ZZ->ℤ):Ch ZZ:=II ε k (cup BR' p of a)
lemma lift_wa (k p:ℕ) (a:Ls ZZ->ℤ) (g:Ls ZZ->G):lift g (wa ε k p a)=II ε k (cup (Bs G) p g a):=by
 unfold wa II
 rw[lift_lift]
 congr 2;funext m
 simp[cup]
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
variable{ε:MM->MM->Zm 2} {S:Set MM} {G:Type*} [AG G]
lemma In_ball {x y:MM} {r r':ℝ} (h:dist x y<r) (hr:r<=r'):y∈ball x r':=by
 rw[mem_ball,dc];exact h.trans_le hr
lemma chi_eq {ε:MM->MM->Zm 2} {W:Set MM} (h:Good ε W) {x y:MM} (hx:x∈W) (hy:y∈W):ε x y=ε y x:=by
 rw[h.symm hy hx];exact Zm.neg_eq_self_mod_two _
lemma Ut_close {W:Set MM} (hG:Good ε W) {z z':ZZ} (hz:z.1∈W) (hz':z'.1∈W) {t s:Ls MM}
  (ht:∀y∈t,y∈W) (hs:∀y∈s,y∈W):
  Ut ε (t.map (sec ε z)) (s.map (sec ε z'))=chi (z.2+ε z.1 z'.1+z'.2)*lift UU (sh t s):=by
 rcases t with _ | ⟨x,t⟩
 ·simp[Ut_nil_left,sh_nil_left]
 rcases s with _ | ⟨y,s⟩
 ·simp[Ut_nil_right,sh_nil_right]
 have hx:=ht x (by simp)
 have hy:=hs y (by simp)
 simp only[Lc,Ut,LM,sec_fst]
 have e1:∀(z:ZZ) (t:Ls MM),t.map (pF∘sec ε z)=t:=fun z t=>by
  conv_rhs=>rw[<-Ls.map_id t]
  rfl
 rw[e1,e1]
 congr 2
 simp only[sec]
 have h1:=hG _ hz _ hx _ hy
 have h2:=hG _ hz _ hz' _ hy
 have:z.2+ε z.1 x+ε x y+(z'.2+ε z'.1 y)=z.2+ε z.1 z'.1+z'.2+(ε z'.1 y+ε z'.1 y):=by
  rw[add_assoc z.2,h1,<-h2];ring
 rw[this,z2_self,add_zero]
lemma map_fst_sec (z:ZZ) (t:Ls MM):(t.map (sec ε z)).map pF=t:=by
 rw[LM]
 conv_rhs=>rw[<-Ls.map_id t]
 rfl
lemma Ut_zero {l m:Ls ZZ} (h:lift UU (sh (l.map pF) (m.map pF))=0):Ut ε l m=0:=by
 rcases l with _ | ⟨w,l⟩
 ·exact Ut_nil_left _
 rcases m with _ | ⟨v,m⟩
 ·exact Ut_nil_right _
 simp only[Ut];rw[h,mul_zero]
lemma len5 {s:Ls MM} (h:s.length=5):∃a b d e f,s=[a,b,d,e,f]:=by
 rcases s with _ | ⟨a,_ | ⟨b,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | ⟨g,s⟩⟩⟩⟩⟩⟩<;>simp at h
 exact⟨a,b,d,e,f,rfl⟩
lemma Th_TT (H:Tw ε S) {n p:ℕ} (hn:1<=n) (hp:n+p=4) {a:Ls ZZ->ℤ} (ha:Odd' a) (haw:Aw ε S a):
  ∃ r > 0, ∃ k0, ∀ k ≥ k0, ∀ z : ZZ, ∀ l, Cl ε z r l → l.length = n + 1 →
   Th ε a (TT (CC k)) l=Uw ε (wa ε k p a) l:=by
 obtain⟨ρ,hρ,haw⟩:=haw
 obtain⟨rg,hrg,hrgρ,hg⟩:=H.good (ρ:=ρ/2) (by positivity)
 obtain⟨δ,hδ,hl⟩:=UU_loc (r1:=rg/2) (by positivity)
 obtain⟨k0,hk⟩:=CC_Fn (δ:=min δ rg) (by positivity)
 refine⟨min (δ/2) (rg/4),by positivity,k0,fun k hk' z l hlc hln=>?_⟩
 set t:=l.map pF with ht
 have hlt:l=t.map (sec ε z):=hlc.eq_map
 have htb : ∀ y ∈ t, dist z.1 y < min (δ / 2) (rg / 4) := hlc.ball
 have htl:t.length=n+1:=by rw[ht,Ls.length_map,hln]
 have ht0:t≠[]:=by rintro h0;rw[h0] at htl;simp at htl
 have htF:Fn δ t:=Fn_ball (by have:=ml (δ/2) (rg/4);linarith) htb
 obtain⟨x,t',hxt⟩:=Le ht0
 have hxd:=htb x (by rw[hxt];simp)
 have e1:Th ε a (TT (CC k)) l=lift (fun s=>lift UU (sh t (s.take (p+1)))*a ((s.drop p).map (sec ε (sec ε z x)))) (CC k):=by
  rw[hlt,hxt]
  simp only[Lc,Th]
  rw[show((sec ε z x).1::(t'.map (sec ε z)).map pF)=t by rw[map_fst_sec,hxt];rfl]
  simp only[TT,ht0,if_false]
  rw[lift_lift,show 5-t.length=p by omega]
  congr 2;funext s
  simp[cup,hxt]
 have e2:Uw ε (wa ε k p a) l=lift (fun s=>a ((lft ε s).drop p)*Ut ε l ((lft ε s).take (p+1))) (CC k):=by
  unfold Uw
  rw[lift_wa]
  unfold II
  congr 2
 rw[e1,e2]
 refine lift_congr (hk k hk').1 ?_
 rintro s ⟨hs5,hsF⟩
 obtain⟨y0,y1,y2,y3,y4,rfl⟩:=len5 hs5
 set s:Ls MM:=[y0,y1,y2,y3,y4] with hs
 have hdn:s.drop p≠[]:=by intro h0;have:=congrArg Ls.length h0;rw[Ls.length_drop,hs5] at this;simp at this;omega
 by_cases hf:∃a∈t,∃y∈s,rg/2<=dist a y
 ·have h0:=(hl t s (s.take (p+1)) htF (hsF.mono (ml _ _)) (fun y hy=>Lt hy) hf).1
  have h1:Ut ε l ((lft ε s).take (p+1))=0:=by
   refine Ut_zero ?_
   rw[Ls.map_take,lft_fst];exact h0
  rw[h0,h1];ring
 push Not at hf
 have hxs:∀y∈s,dist z.1 y<3/4*rg:=fun y hy=>by
  have h1:=hf x (by rw[hxt];simp) y hy
  have h2:=hxd.trans_le (mr _ _)
  have:=dist_triangle z.1 x y
  linarith
 have hy0:=hxs y0 (by simp[hs])
 have hsdrop:∀y∈s.drop p,y∈s:=fun y hy=>Ld hy
 have hld:(lft ε s).drop p=(s.drop p).map (sec ε (y0,0)):=by rw[hs,lft_cons,Ls.map_drop]
 by_cases hz:infDist z.1 S<ρ/2
 ·have h1:a ((s.drop p).map (sec ε (sec ε z x)))=0:=by
   refine haw (sec ε z x) _ (by simpa using hdn) ?_ (Cl.of_map fun y hy=>?_)
   ·have:=dS_lip S x z.1
    have h2:=hxd.trans_le (mr _ _)
    rw[dc] at this
    simp only[sec_fst];linarith
   ·have:=hf x (by rw[hxt];simp) y (hsdrop y hy)
    simp only[sec_fst];linarith
  have h2:a ((lft ε s).drop p)=0:=by
   rw[hld]
   refine haw (y0,0) _ (by simpa using hdn) ?_ (Cl.of_map fun y hy=>?_)
   ·have:=dS_lip S y0 z.1
    rw[dc] at this
    simp only[];linarith
   ·have:=(hsF y0 (by simp[hs]) y (hsdrop y hy)).trans_le (mr _ _)
    simp only[];linarith
  rw[h1,h2];ring
 ·have hG:=hg z.1 (not_lt.mp hz)
  have hz0:=mem_ball_self (x:=z.1) hrg
  have hsW:∀y∈s,y∈ball z.1 rg:=fun y hy=>In_ball (hxs y hy) (by linarith)
  have htW:∀y∈t,y∈ball z.1 rg:=fun y hy=>In_ball (htb y hy) ((mr _ _).trans (by linarith))
  have hy0W:=hsW y0 (by simp[hs])
  have hxW:=htW x (by rw[hxt];simp)
  have h1:(s.drop p).map (sec ε (sec ε z x))=((lft ε s).drop p).map (shf (z.2+ε z.1 y0)):=by
   rw[hld,LM]
   refine Lg fun y hy=>?_
   rw[sec_sec hG hz0 hxW (hsW y (hsdrop y hy))]
   exact sec_base hG hz0 hy0W (hsW y (hsdrop y hy))
  have h2:Ut ε l ((lft ε s).take (p+1))=chi (z.2+ε z.1 y0+0)*lift UU (sh t (s.take (p+1))):=by
   rw[hlt,hs,lft_cons,<-Ls.map_take]
   exact Ut_close hG (z':=(y0,0)) hz0 hy0W htW (fun y hy=>hsW y (Lt hy))
  rw[h1,h2,ha.shf]
  simp only[sM,add_zero];ring
lemma Th_near {a:Ls ZZ->G} {ρ:ℝ} (haw:∀z l,l≠[]->infDist z.1 S<ρ->Cl ε z ρ l->a l=0)
  {T:Ls MM->Ch MM} {z:ZZ} (hz:infDist z.1 S<ρ/2) {l:Ls ZZ} (hl:Cl ε z (ρ/4) l)
  (hT:T (l.map pF)∈Sup (fun m=>(∀y∈m,dist z.1 y<ρ/4)∧m≠[])):Th ε a T l=0:=by
 rcases l with _ | ⟨w,l⟩
 ·rfl
 simp only[Th]
 have hw:=(hl w (by simp)).1
 have h2:=dS_lip S w.1 z.1
 rw[dc] at h2
 have h3:0<=dist z.1 w.1:=dist_nonneg
 refine lift_zero' hT fun m hm=>haw w _ (by simpa using hm.2) (by linarith) (Cl.of_map fun y hy=>?_)
 have:=dist_triangle_left w.1 y z.1
 have:=hm.1 y hy
 linarith
lemma cup_of_len {p:ℕ} (hp:p<=4) (k:ℕ) (a:Ls ZZ->ℤ):wa ε k p a∈Sup (fun m=>m.length=p+1):=by
 refine lift_mem (CC_len k) fun s hs=>?_
 simp only[cup,BR'_ap]
 exact AS.zsmul_mem _ (of_mem (by rw[Ls.length_take,lft_len];omega)) _
lemma AC_dual (H:Tw ε S) {n p:ℕ} (hp:n+p=3) (hn:n<=2) {a:Ls ZZ->ℤ} (ha:AC ε S (n+1) a):
  ∃ k0, ∀ k ≥ k0, ∃ ν : Ls ZZ → ℤ, Co ε S n ν ∧ ∃ r > 0, ∀ z l, Cl ε z r l → Uw ε (wa ε k p a) l - a l = dl ν l := by
 obtain⟨r1,hr1,k1,h1⟩:=Th_TT H (n:=n+1) (p:=p) (by omega) (by omega) ha.odd ha.aw
 obtain⟨rc,hrc,hac⟩:=dl_unif ha.dg ha.aw ha.coc
 obtain⟨ρ,hρ,haw⟩:=ha.aw
 obtain⟨r2,hr2,k2,h2⟩:=Th_homot H TT_loc (n:=n+1) (by omega) (by omega) (a:=a) (ρ:=ρ/2) (rc:=rc) (by positivity) hrc
 obtain⟨r3,hr3,hr3',k3,h3⟩:=TT_loc (ρ/4) (by positivity)
 refine⟨max k1 (max k2 k3),fun k hk=>?_⟩
 have hk1:=(le_max_left _ _).trans hk
 have hk2:=((le_max_left _ _).trans (le_max_right _ _)).trans hk
 have hk3:=((le_max_right _ _).trans (le_max_right _ _)).trans hk
 set F:=Th ε a (HH (fun t=>TT (CC k) t-of t) id) with hF
 have hnear:∀z l,l≠[]->l.length<=4->infDist z.1 S<ρ/2->Cl ε z r3 l->Th ε a (TT (CC k)) l=0∧F l=0:=by
  intro z l hl hl4 hz hc
  have hne:l.map pF≠[]:=by simpa using hl
  have hpos:=Ls.length_pos_iff.mpr hne
  obtain⟨g1,g2,-⟩:=h3 k hk3 z.1 (l.map pF) hne (by simpa using hl4) hc.ball
  constructor
  ·refine Th_near haw hz (hc.mono hr3') (Sup_mono (fun m hm=>⟨hm.1,?_⟩) g1)
   rintro rfl;have:=hm.2;simp at this;exact hl (Lz.mp this.symm)
  ·refine Th_near haw hz (hc.mono hr3') (Sup_mono (fun m hm=>⟨hm.1,?_⟩) g2)
   rintro rfl;have:=hm.2;simp at this
 set ν:Ls ZZ->ℤ:=fun l=>if l.length=n+1 then F l else 0 with hν
 have hνd:Dg n ν:=fun l hl=>by simp[hν,hl]
 have hνa:Aw ε S ν:=by
  refine⟨min r3 (ρ/2),by positivity,fun z l hl hz hc=>?_⟩
  simp only[hν]
  split_ifs with hln
  ·exact(hnear z l hl (by omega) (hz.trans_le (mr _ _)) (hc.mono (ml _ _))).2
  ·rfl
 refine⟨ν,⟨fun l=>?_,hνd,hνa⟩,min r1 (min r2 r3),by positivity,fun z l hc=>?_⟩
 ·simp only[hν,Ls.length_map]
  split_ifs with hln
  ·exact Th_odd ha.odd _ l
  ·simp
 by_cases hln:l.length=n+1+1
 swap
 ·rw[Uw_Dg (n:=n+1) (q:=p) (by omega) (cup_of_len (by omega) k a) l hln,ha.dg l hln,hνd.dl l hln,sub_zero]
 have hdF:dl ν l=dl F l:=lift_congr (bd_mem l) fun m hm=>by
  have:m.length=n+1:=by have:=hm.2;omega
  simp[hν,this]
 rw[<-h1 k hk1 z l (hc.mono (ml _ _)) hln,hdF]
 have hl0:l≠[]:=by rintro rfl;simp at hln
 by_cases hz:infDist z.1 S<ρ/2
 ·have hc3:=hc.mono ((mr _ _).trans (mr _ _))
  rw[(hnear z l hl0 (by omega) hz hc3).1]
  have e1:a l=0:=haw z l hl0 (by linarith) (hc3.mono (by linarith))
  have e2:dl F l=0:=lift_zero' (bd_mem l) fun m hm=>by
   have:m.length=n+1:=by have:=hm.2;omega
   exact(hnear z m (by rintro rfl;simp at this) (by omega) hz (hc3.sub hm.1.subset)).2
  rw[e1,e2,sub_zero]
 ·exact h2 k hk2 z (not_lt.mp hz) (fun l hl=>hac z l hl) l (hc.mono ((mr _ _).trans (ml _ _))) hln
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
variable{ε:MM->MM->Zm 2} {S:Set MM} {G:Type*} [AG G]
lemma Ut_swap (H:Tw ε S) {ρ:ℝ} (hρ:0<ρ):∃r>0,∀z z':ZZ,∀l m,Cl ε z r l->Cl ε z' r m->ρ<=infDist z'.1 S->
  l.length+m.length=7->dl (fun l'=>Ut ε l' m) l=-sg l*dl (Ut ε l) m:=by
 obtain⟨rg,hrg,hrgρ,hg⟩:=H.good hρ
 obtain⟨δ,hδ,hl⟩:=UU_loc (r1:=rg/4) (by positivity)
 obtain⟨δ0,hδ0,h0⟩:=fine_Sm
 refine⟨min (min δ δ0/2) (rg/4),by positivity,fun z z' l m hc hc' hz' hlen=>?_⟩
 set r:=min (min δ δ0/2) (rg/4) with hr
 have hr1:2*r<=δ:=by have:=ml (min δ δ0/2) (rg/4);have:=ml δ δ0;linarith
 have hr2:2*r<=δ0:=by have:=ml (min δ δ0/2) (rg/4);have:=mr δ δ0;linarith
 have hr3:r<=rg/4:=mr _ _
 set t:=l.map pF with ht
 set s:=m.map pF with hs
 have hlt:l=t.map (sec ε z):=hc.eq_map
 have hms:m=s.map (sec ε z'):=hc'.eq_map
 have htb:∀y∈t,dist z.1 y<r:=hc.ball
 have hsb:∀y∈s,dist z'.1 y<r:=hc'.ball
 have hls:l.length=t.length:=by rw[ht,Ls.length_map]
 have hms':m.length=s.length:=by rw[hs,Ls.length_map]
 by_cases hf:∃a∈t,∃y∈s,rg/4<=dist a y
 ·have e1:dl (fun l'=>Ut ε l' m) l=0:=lift_zero' (bd_mem l) fun l' hl'=>by
   refine Ut_zero ?_
   obtain⟨a,ha,y,hy,hay⟩:=hf
   exact(hl s t (l'.map pF) (Fn_ball hr1 hsb) (Fn_ball hr1 htb)
    (fun y hy=>by
     obtain⟨w,hw,rfl⟩:=Lm.mp hy
     exact Ls.mem_map_of_mem (hl'.1.subset hw)) ⟨y,hy,a,ha,by rwa[dc]⟩).2
  have e2:dl (Ut ε l) m=0:=lift_zero' (bd_mem m) fun m' hm'=>by
   refine Ut_zero ?_
   exact(hl t s (m'.map pF) (Fn_ball hr1 htb) (Fn_ball hr1 hsb)
    (fun y hy=>by
     obtain⟨w,hw,rfl⟩:=Lm.mp hy
     exact Ls.mem_map_of_mem (hm'.1.subset hw)) hf).1
  rw[e1,e2,mul_zero]
 push Not at hf
 by_cases ht0:t=[]
 ·rw[ht0] at hlt;subst hlt;simp only[Ls.map_nil,dl_nil]
  have:dl (Ut ε []) m=0:=lift_zero' (bd_mem m) fun m' _=>Ut_nil_left m'
  rw[this,mul_zero]
 by_cases hs0:s=[]
 ·rw[hs0] at hms;subst hms;simp only[Ls.map_nil,dl_nil,mul_zero]
  exact lift_zero' (bd_mem l) fun l' _=>Ut_nil_right l'
 obtain⟨x,t',hxt⟩:=Le ht0
 obtain⟨y,s',hys⟩:=Le hs0
 have hG:=hg _ hz'
 have hz0:=mem_ball_self (x:=z'.1) hrg
 have hsW:∀y∈s,y∈ball z'.1 rg:=fun y hy=>In_ball (hsb y hy) (by linarith)
 have htW:∀a∈t,a∈ball z'.1 rg:=fun a ha=>by
  have h1:=hf a ha y (by rw[hys];simp)
  have h2:=hsb y (by rw[hys];simp)
  rw[dc] at h1
  have:=dist_triangle z'.1 y a
  exact In_ball (r:=rg/2) (by linarith) (by linarith)
 have hzW:z.1∈ball z'.1 rg:=by
  have h1:=hf x (by rw[hxt];simp) y (by rw[hys];simp)
  have h2:=hsb y (by rw[hys];simp)
  have h3:=htb x (by rw[hxt];simp)
  rw[dc] at h1 h3
  have:=dist_triangle4 z'.1 y x z.1
  exact In_ball (r:=3/4*rg) (by linarith) (by linarith)
 set κ:=chi (z.2+ε z.1 z'.1+z'.2) with hκ
 have e1:dl (fun l'=>Ut ε l' m) l=κ*dl (fun t'=>lift UU (sh t' s)) t:=by
  rw[hlt,<-dl_map,<-sM,<-Pi.smul_apply κ (dl _),<-dl_zsmul']
  refine dl_congr' fun t1 ht1=>?_
  rw[hms]
  exact Ut_close hG hzW hz0 (fun y hy=>htW y (ht1.subset hy)) hsW
 have e2:dl (Ut ε l) m=κ*dl (fun s'=>lift UU (sh t s')) s:=by
  rw[hms,<-dl_map,<-sM,<-Pi.smul_apply κ (dl _),<-dl_zsmul']
  refine dl_congr' fun s1 hs1=>?_
  rw[hlt]
  exact Ut_close hG hzW hz0 htW (fun y hy=>hsW y (hs1.subset hy))
 have e3:=sh_swapL h0 (Fn_ball hr2 htb) (Fn_ball hr2 hsb) (by omega)
 rw[e1,e2]
 have e4:dl (fun s'=>lift UU (sh t s')) s=-sg t*dl (fun t'=>lift UU (sh t' s)) t:=by
  unfold dl;rw[e3,sM]
 have e5:sg l=sg t:=by unfold sg;rw[hls]
 have e6:sg t*sg t=1:=by unfold sg;rw[<-mul_pow];simp
 rw[e4,e5]
 linear_combination (-κ*dl (fun t'=>lift UU (sh t' s)) t)*e6
lemma Uw_co (H:Tw ε S) {ρ:ℝ} (hρ:0<ρ):∃r>0,∀n q:ℕ,n+q=4->∀b∈Sup (fun m=>Nr ε S ρ r m∧m.length=q+1),
  Co ε S n (Uw ε b):=by
 obtain⟨δ,hδ,hl⟩:=UU_loc (r1:=ρ/4) (by positivity)
 refine⟨min (δ/2) (ρ/4),by positivity,fun n q hq b hb=>⟨Uw_odd b,Uw_Dg hq (Sup_mono (fun m h=>h.2) hb),?_⟩⟩
 refine⟨min (δ/2) (ρ/4),by positivity,fun z l hl0 hz hc=>?_⟩
 refine lift_zero' hb ?_
 rintro m ⟨⟨z',hz',hc'⟩,hm⟩
 refine Ut_zero ?_
 obtain⟨w,l',rfl⟩:=Le hl0
 obtain⟨v,m',rfl⟩:=Le (show m≠[] by rintro rfl;simp at hm)
 refine(hl _ _ _ (Fn_ball (by have:=ml (δ/2) (ρ/4);linarith) hc.ball)
  (Fn_ball (by have:=ml (δ/2) (ρ/4);linarith) hc'.ball) (fun _ h=>h) ⟨w.1,by simp,v.1,by simp,?_⟩).1
 have h1:=(hc w (by simp)).1.trans_le (mr _ _)
 have h2:=(hc' v (by simp)).1.trans_le (mr _ _)
 have h3:=dS_lip S z'.1 z.1
 have h4:=dist_triangle4 z.1 w.1 v.1 z'.1
 rw[dc] at h3
 rw[dc v.1] at h4
 have h5:=hz.trans_le (mr _ _)
 linarith
lemma Uw_dl (H:Tw ε S) {ρ:ℝ} (hρ:0<ρ):∃r>0,∀n q:ℕ,n+q=5->∀b∈Sup (fun m=>Nr ε S ρ r m∧m.length=q+1),
  ∀z l,Cl ε z r l->l.length=n+1->dl (Uw ε b) l=-sg l*Uw ε (D b) l:=by
 obtain⟨r,hr,h⟩:=Ut_swap H hρ
 refine⟨r,hr,fun n q hq b hb z l hc hl=>?_⟩
 have e1:dl (Uw ε b) l=lift (fun m=>dl (fun l'=>Ut ε l' m) l) b:=by
  unfold dl Uw;exact lift_swap _ _ _
 have e2:Uw ε (D b) l=lift (dl (Ut ε l)) b:=(lift_dl _ _).symm
 rw[e1,e2,<-sM,<-lift_zsmulf]
 refine lift_congr hb ?_
 rintro m ⟨⟨z',hz',hc'⟩,hm⟩
 rw[h z z' l m hc hc' hz' (by omega),sM]
noncomputable def oo (q:ℕ):Ls ZZ->Ch ZZ
 | []=>0
 | w::l=>if(w::l).length=q+1 then(if w.2=0 then of (w::l) else-of ((w::l).map (shf 1))) else 0
lemma oo_odd (q:ℕ):Odd' (oo q):=by
 intro l
 rcases l with _ | ⟨w,l⟩
 ·simp[oo]
 simp only[Lc,oo,Ls.length_cons,Ls.length_map]
 split_ifs with h1 h2 h3 h3
 ·exfalso;simp only[shf] at h2;rw[h3] at h2;revert h2;decide
 ·rw[neg_neg]
 ·have e:∀l:Ls ZZ,(l.map (shf 1)).map (shf 1)=l:=fun l=>by
   rw[LM];conv_rhs=>rw[<-Ls.map_id l]
   exact Lg fun x _=>by
    show shf 1 (shf 1 x)=x
    rw[shf_shf,show(1+1:Zm 2)=0 by decide,shf_zero]
  have:=e (w::l)
  simp only[Lc] at this
  rw[this]
 ·exfalso
  have:∀a:Zm 2,a≠0->a+1≠0->False:=by decide
  exact this w.2 h3 h2
 ·simp
lemma oo_dg (q:ℕ):Dg q (oo q):=fun l hl=>by
 rcases l with _ | ⟨w,l⟩
 ·rfl
 ·simp only[oo];rw[if_neg hl]
lemma oo_lift {q:ℕ} {φ:Ls ZZ->G} (h:Odd' φ) (hd:Dg q φ) (l:Ls ZZ):lift φ (oo q l)=φ l:=by
 rcases l with _ | ⟨w,l⟩
 ·simp only[oo,mZ];exact(hd [] (by simp)).symm
 simp only[oo]
 split_ifs with h1 h2
 ·exact lf _ _
 ·rw[map_neg,lf,h,neg_neg]
 ·rw[mZ,hd _ h1]
def Cyc (q:ℕ) (b:Ch ZZ):Prop:=lift (dl (oo q)) b=0
lemma Cyc.app {q:ℕ} {b:Ch ZZ} (hb:Cyc q b) {φ:Ls ZZ->G} (h:Odd' φ) (hd:Dg q φ):lift (dl φ) b=0:=by
 have e:φ=fun l=>lift φ (oo q l):=funext fun l=>(oo_lift h hd l).symm
 have e2:dl φ=fun l=>lift φ (dl (oo q) l):=by
  conv_lhs=>rw[e]
  exact dl_hom' (lift φ) (oo q)
 rw[e2]
 have:=lift_homf (lift φ) (dl (oo q)) b
 rw[this,hb,mZ]
lemma Ut_Dg {q:ℕ} {l:Ls ZZ} (h:l.length+q=5):Dg q (Ut ε l):=fun m hm=>Ut_len l m (by omega)
lemma Uw_AC (H:Tw ε S) {ρ:ℝ} (hρ:0<ρ):∃r>0,∀n q:ℕ,n+q=3->∀b∈Sup (fun m=>Nr ε S ρ r m∧m.length=q+2),
  Cyc q b->AC ε S n (Uw ε b):=by
 obtain⟨r,hr,h⟩:=Uw_co H hρ
 obtain⟨r',hr',h'⟩:=Uw_dl H hρ
 refine⟨min r r',by positivity,fun n q hq b hb hcy=>?_⟩
 have h1:=h n (q+1) (by omega) b (Sup_mono (fun m hm=>⟨hm.1.mono le_rfl (ml _ _),hm.2⟩) hb)
 refine⟨⟨h1.odd,h1.dg,fun ρ' hρ'=>⟨r',hr',?_⟩⟩,h1.aw⟩
 rintro l ⟨z,hz,hc⟩
 by_cases hl:l.length=n+1+1
 ·rw[h' (n+1) (q+1) (by omega) b (Sup_mono (fun m hm=>⟨hm.1.mono le_rfl (mr _ _),hm.2⟩) hb) z l hc hl]
  unfold Uw
  rw[<-lift_dl,hcy.app (Ut_odd_right l) (Ut_Dg (by omega)),mul_zero];rfl
 ·exact h1.dg.dl l hl
lemma Uw_bd (H:Tw ε S) {ρ:ℝ} (hρ:0<ρ):∃r>0,∀n q:ℕ,n+q=4->∀b∈Sup (fun m=>Nr ε S ρ r m∧m.length=q+1),
  ∃ν,Co ε S n ν∧∃r'>0,∀z l,Cl ε z r' l->Uw ε (D b) l=dl ν l:=by
 obtain⟨r,hr,h⟩:=Uw_co H hρ
 obtain⟨r',hr',h'⟩:=Uw_dl H hρ
 refine⟨min r r',by positivity,fun n q hq b hb=>?_⟩
 have h1:=h n q hq b (Sup_mono (fun m hm=>⟨hm.1.mono le_rfl (ml _ _),hm.2⟩) hb)
 refine⟨(-(-1:ℤ)^(n+3))•Uw ε b,⟨h1.odd.zsmul _,h1.dg.zsmul _,h1.aw.zsmul _⟩,r',hr',fun z l hc=>?_⟩
 rw[dl_zsmul',Pi.smul_apply]
 by_cases hl:l.length=n+1+1
 ·rw[h' (n+1) q (by omega) b (Sup_mono (fun m hm=>⟨hm.1.mono le_rfl (mr _ _),hm.2⟩) hb) z l hc hl]
  have:sg l=(-1)^(n+3):=by unfold sg;rw[hl]
  rw[this,sM,<-mul_assoc,neg_mul_neg,<-mul_pow];simp
 ·rw[h1.dg.dl l hl,smul_zero]
  refine lift_zero' (P:=fun m:Ls ZZ=>m.length=q) (c:=D b) ?_ fun m hm=>Ut_len l m (by omega)
  refine lift_mem hb fun m hm=>Sup_mono ?_ (bd_mem m)
  rintro m' ⟨-,hm'⟩;have:=hm.2;omega
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
variable{ε:MM->MM->Zm 2} {S:Set MM} {G:Type*} [AG G]
lemma wa_supp {p q : ℕ} (hp : p + q = 4) {a : Ls ZZ → ℤ} (haw : Aw ε S a) : ∃ ρ > 0, ∀ r > 0, ∃ k0, ∀ k ≥ k0, ∀ P : Set MM,
  CC k∈Sup (fun l=>∀y∈l,y∈P)->
  wa ε k p a∈Sup (fun m=>(∃z:ZZ,z.1∈P∧ρ<=infDist z.1 S∧Cl ε z r m)∧m.length=p+1∧∀w∈m,w.1∈P):=by
 obtain⟨ρ,hρ,haw⟩:=haw
 refine⟨ρ,hρ,fun r hr=>?_⟩
 obtain⟨k0,hk⟩:=CC_Fn (δ:=min r ρ) (by positivity)
 refine⟨k0,fun k hk' P hP=>lift_mem (Sup_and (hk k hk').1 hP) ?_⟩
 rintro s ⟨⟨h5,hF⟩,hsP⟩
 have hl5:(lft ε s).length=5:=by rw[lft_len,h5]
 obtain⟨x,s',rfl⟩:=Le (ne_of_len5 h5)
 simp only[cup,BR'_ap]
 by_cases hx:infDist x S<ρ
 ·rw[haw (x,0) _ (by intro h0;have:=congrArg Ls.length h0;rw[Ls.length_drop,hl5] at this;simp at this;omega) hx
   (((lft_Cl hF).sub fun w hw=>Ld hw).mono (mr _ _)),zero_smul]
  exact AS.zero_mem _
 ·refine AS.zsmul_mem _ (of_mem ⟨⟨(x,0),hsP x (by simp),not_lt.mp hx,
   ((lft_Cl hF).sub fun w hw=>Lt hw).mono (ml _ _)⟩,by rw[Ls.length_take,hl5];omega,fun w hw=>?_⟩) _
  have h1:w.1∈(lft ε (x::s')).map pF:=Ls.mem_map_of_mem (Lt hw)
  rw[lft_fst] at h1
  exact hsP _ h1
lemma int_Uw (H:Tw ε S) {n q:ℕ} (hq:n+q=3) (hq2:q<=2) {g:Ls ZZ->G} (hg:BC ε S (q+1) g) {ρ:ℝ} (hρ:0<ρ):
  ∃r>0,∀b∈Sup (fun m=>Nr ε S ρ r m∧m.length=q+2),Cyc q b->In ε (cup (Bs G) (q+1) g (Uw ε b)) (lift g b):=by
 obtain⟨rg,hrg,hrgρ,hgd⟩:=H.good hρ
 obtain⟨δ,hδ,hl⟩:=UU_loc (r1:=rg/2) (by positivity)
 obtain⟨rc,hrc,hgc⟩:=hg.coc (ρ/1) (by positivity)
 obtain⟨r1,hr1,k1,h1⟩:=Th_homot H TT'_loc (n:=q+1) (by omega) (by omega) (a:=g) (ρ:=ρ) (rc:=rc) hρ hrc
 obtain⟨k2,hk2⟩:=CC_Fn (δ:=δ) hδ
 refine⟨min r1 (min (δ/2) (rg/4)),by positivity,fun b hb hcy=>?_⟩
 filter_upwards [eventually_ge_atTop k1,eventually_ge_atTop k2] with k hkk1 hkk2
 set F:=Th ε g (HH (fun t=>TT' (CC k) t-of t) id) with hF
 have s1:lift (Th ε g (TT' (CC k))) b=lift g b:=by
  have e:lift (fun m=>Th ε g (TT' (CC k)) m-g m) b=lift (dl (fun l=>if l.length=q+1 then F l else 0)) b:=by
   refine lift_congr hb ?_
   rintro m ⟨⟨z,hz,hc⟩,hm⟩
   rw[h1 k hkk1 z hz (fun l hl=>hgc l ⟨z,by simpa using hz,hl⟩) m (hc.mono (ml _ _)) hm]
   refine lift_congr (bd_mem m) fun m' hm'=>?_
   have:m'.length=q+1:=by have:=hm'.2;omega
   simp[this,hF]
  rw[hcy.app (fun l=>by
   simp only[Ls.length_map]
   split_ifs
   ·exact Th_odd hg.odd _ l
   ·simp) (fun l hl=>by simp[hl]),lift_subf,sub_eq_zero] at e
  exact e
 rw[<-s1]
 have s2:II ε k (cup (Bs G) (q+1) g (Uw ε b))=
   lift (fun m=>lift (fun s=>Ut ε ((lft ε s).drop (q+1)) m•g ((lft ε s).take (q+1+1))) (CC k)) b:=by
  rw[lift_swap]
  unfold II
  congr 2;funext s
  simp only[cup,Bs_ap,Uw]
  exact(lift_homf ((Bs G) (g ((lft ε s).take (q+1+1)))) _ b).symm
 rw[s2]
 refine lift_congr hb ?_
 rintro m ⟨⟨z,hz,hc⟩,hm⟩
 have hc:=hc.mono (mr _ _)
 set u:=m.map pF with hu
 have hmu:m=u.map (sec ε z):=hc.eq_map
 have hub : ∀ y ∈ u, dist z.1 y < min (δ / 2) (rg / 4) := hc.ball
 have hul:u.length=q+2:=by rw[hu,Ls.length_map,hm]
 have hu0:u≠[]:=by rintro h0;rw[h0] at hul;simp at hul
 have huF:Fn δ u:=Fn_ball (by have:=ml (δ/2) (rg/4);linarith) hub
 obtain⟨x,u',hxu⟩:=Le hu0
 have hxd:=hub x (by rw[hxu];simp)
 have e1:Th ε g (TT' (CC k)) m=lift (fun s=>lift UU (sh (s.drop (q+1)) u)•g ((s.take (q+1+1)).map (sec ε (sec ε z x)))) (CC k):=by
  rw[hmu,hxu]
  simp only[Lc,Th]
  rw[show((sec ε z x).1::(u'.map (sec ε z)).map pF)=u by rw[map_fst_sec,hxu];rfl]
  simp only[TT',hu0,if_false]
  rw[lift_lift,show u.length-1=q+1 by omega]
  congr 2;funext s
  simp[cup,hxu]
 rw[e1]
 refine lift_congr (hk2 k hkk2).1 ?_
 rintro s ⟨hs5,hsF⟩
 obtain⟨y0,y1,y2,y3,y4,rfl⟩:=len5 hs5
 set s:Ls MM:=[y0,y1,y2,y3,y4] with hs
 have hld:(lft ε s).drop (q+1)=(s.drop (q+1)).map (sec ε (y0,0)):=by rw[hs,lft_cons,Ls.map_drop]
 have hlt:(lft ε s).take (q+1+1)=(s.take (q+1+1)).map (sec ε (y0,0)):=by rw[hs,lft_cons,Ls.map_take]
 by_cases hf:∃a∈u,∃y∈s,rg/2<=dist a y
 ·have h0:=(hl u s (s.drop (q+1)) huF hsF (fun y hy=>Ld hy) hf).2
  have h1:Ut ε ((lft ε s).drop (q+1)) m=0:=by
   refine Ut_zero ?_
   rw[Ls.map_drop,lft_fst];exact h0
  rw[h0,h1,zero_smul,zero_smul]
 push Not at hf
 have hG:=hgd z.1 hz
 have hz0:=mem_ball_self (x:=z.1) hrg
 have hsW:∀y∈s,y∈ball z.1 rg:=fun y hy=>by
  have h1:=hf x (by rw[hxu];simp) y hy
  have h2:=hxd.trans_le (mr _ _)
  have:=dist_triangle z.1 x y
  exact In_ball (r:=3/4*rg) (by linarith) (by linarith)
 have huW:∀y∈u,y∈ball z.1 rg:=fun y hy=>In_ball (hub y hy) ((mr _ _).trans (by linarith))
 have hy0W:=hsW y0 (by simp[hs])
 have hxW:=huW x (by rw[hxu];simp)
 have h2:Ut ε ((lft ε s).drop (q+1)) m=chi (0+ε y0 z.1+z.2)*lift UU (sh (s.drop (q+1)) u):=by
  rw[hld,hmu]
  exact Ut_close hG (z:=(y0,0)) hy0W hz0 (fun y hy=>hsW y (Ld hy)) huW
 have h3:(s.take (q+1+1)).map (sec ε (sec ε z x))=((lft ε s).take (q+1+1)).map (shf (z.2+ε z.1 y0)):=by
  rw[hlt,LM]
  refine Lg fun y hy=>?_
  have hyW:=hsW y (Lt hy)
  rw[sec_sec hG hz0 hxW hyW]
  exact sec_base hG hz0 hy0W hyW
 rw[h2,h3,hg.odd.shf,smul_smul,chi_eq hG hy0W hz0,zero_add,add_comm (ε z.1 y0),mul_comm]
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
def Push (ε:MM->MM->Zm 2) (S:Set MM):Prop:=∀η>0,∃(h:MM->MM) (f:MM->Zm 2),∃ρ0>0,
 (∀y,y∉S->ρ0<=infDist (h y) S)∧(∀y,y∉S->CT h y)∧(∀y,y∉S->dist (h y) y<η)∧
 (∀y,η<=infDist y S->h y=y∧f y=0)∧
 ∀y,y∉S->∃U∈𝓝 y,∀p∈U,∀q∈U,ε (h p) (h q)=ε p q+(f q-f p)
structure Dsc (ε:MM->MM->Zm 2) (S:Set MM) (η ρ0 r2 r3:ℝ) (P:Set MM) (ζ:ZZ->ZZ):Prop where
 equi:∀z,ζ (shf 1 z)=shf 1 (ζ z)
 mem:∀w,(ζ w).1∈P
 fix:∀w:ZZ,w.1∈P->η<=infDist w.1 S->ζ w=w
 loc:∀ρ>0,∃r>0,∀l,Nr ε S ρ r l->Nr ε S ρ0 r2 (l.map ζ)
 unif:∀z l,2*η<=infDist z.1 S->Cl ε z r3 l->Nr ε S ρ0 r2 (l.map ζ)
 close:∀w:ZZ,w.1∉S->dist (ζ w).1 w.1<2*η
section
variable{ε:MM->MM->Zm 2} {S:Set MM}
lemma dS_pos_not {S:Set MM} {ρ:ℝ} (hρ:0<ρ) {y:MM} (h:ρ<=infDist y S):y∉S:=fun hy=>by
 rw[infDist_zero_of_mem hy] at h;linarith
theorem disc (H : Tw ε S) (HP : Push ε S) {η : ℝ} (hη : 0 < η) : ∃ ρ0 > 0, ρ0 ≤ 2 * η ∧ ∀ r2 > 0, ∃ r3 > 0, ∃ k0, ∀ k ≥ k0,
    ∀ P : Set MM, CC k ∈ Sup (fun l => ∀ y ∈ l, y ∈ P) → ∃ ζ, Dsc ε S η ρ0 r2 r3 P ζ := by
  classical
  obtain ⟨h, f, ρ', hρ', h1, h2, h3, h4, h5⟩ := HP η hη
  refine ⟨min ρ' (2 * η), by positivity, mr _ _, fun r2 hr2 => ?_⟩
  obtain ⟨rg, hrg, -, hgd⟩ := H.good (ρ := min ρ' (2 * η)) (by positivity)
  set δ := min (rg / 2) (min (r2 / 2) η) with hδ
  have hδ0 : 0 < δ := by positivity
  have d1 : δ ≤ rg / 2 := ml _ _
  have d2 : δ ≤ r2 / 2 := (mr _ _).trans (ml _ _)
  have d3 : δ ≤ η := (mr _ _).trans (mr _ _)
  obtain ⟨k0, hk⟩ := CC_dense hδ0
  refine ⟨δ, hδ0, k0, fun k hk' P hP => ?_⟩
  choose R0 hR0 hR0d using fun x => hk k hk' x P hP
  set R : MM → MM := fun x => if x ∈ P then x else R0 x with hR
  have RP : ∀ x, R x ∈ P := fun x => by simp only [hR]; split_ifs with hx; exacts [hx, hR0 x]
  have Rd : ∀ x, dist x (R x) < δ := fun x => by
    simp only [hR]; split_ifs with hx
    · rw [dist_self]; exact hδ0
    · exact hR0d x
  have Rfix : ∀ x ∈ P, R x = x := fun x hx => by simp [hR, hx]
  refine ⟨fun z => sec ε (h z.1, z.2 + f z.1) (R (h z.1)), ⟨fun z => ?_, fun w => RP _, fun w hw hwS => ?_, fun ρ hρ => ?_, fun z l hz hc => ?_, fun w hw => ?_⟩⟩
  · simp only [sec, shf]; congr 1; ring
  · obtain ⟨e1, e2⟩ := h4 _ hwS
    have : ε w.1 w.1 = 0 := by
      obtain ⟨U, hU, hG⟩ := H.loc w.1 (dS_pos_not hη hwS)
      exact hG.refl (mn hU)
    simp only [sec]; rw [e1, e2, Rfix _ hw, this]; simp
  · have hc : IsCompact {x : MM | ρ ≤ infDist x S} := (isClosed_le cK (continuous_infDist_pt S)).isCompact
    have hh : ∀ x : {x : MM // ρ ≤ infDist x S}, ∃ U ∈ 𝓝 x.1, ∀ p ∈ U, ∀ q ∈ U, dist (h p) (h q) < δ ∧ ε (h p) (h q) = ε p q + (f q - f p) := by
      rintro ⟨x, hx⟩
      have hxS := dS_pos_not hρ hx
      obtain ⟨U, hU, h6⟩ := h5 x hxS
      have h7 : h ⁻¹' (ball (h x) (δ / 2)) ∈ 𝓝 x := (h2 x hxS).preimage_mem_nhds (ball_mem_nhds _ (by linarith))
      refine ⟨_, iM hU h7, fun p hp q hq => ⟨?_, h6 p hp.1 q hq.1⟩⟩
      have := dist_triangle_right (h p) (h q) (h x)
      have a1 : dist (h p) (h x) < δ / 2 := hp.2
      have a2 : dist (h q) (h x) < δ / 2 := hq.2
      linarith
    choose U hU hl using hh
    obtain ⟨r, hr, hL⟩ := lebesgue_number_lemma_of_metric (c := fun p => interior (U p)) hc
      (fun p => isOpen_interior) (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, mi.mpr (hU ⟨p, hp⟩)⟩)
    refine ⟨r, hr, ?_⟩
    rintro l ⟨z, hz, hc⟩
    have hzS := dS_pos_not hρ hz
    obtain ⟨i, hi⟩ := hL z.1 hz
    refine ⟨(h z.1, z.2 + f z.1), (ml _ _).trans (h1 _ hzS), ?_⟩
    intro w' hw'
    obtain ⟨w, hw, rfl⟩ := Lm.mp hw'
    obtain ⟨c1, c2⟩ := hc w hw
    obtain ⟨b1, b2⟩ := hl i z.1 (iS (hi (mem_ball_self hr))) w.1 (iS (hi (In_ball c1 le_rfl)))
    have hG := hgd (h z.1) ((ml _ _).trans (h1 _ hzS))
    have b3 := Rd (h w.1)
    have b4 := dist_triangle (h z.1) (h w.1) (R (h w.1))
    refine ⟨by simp only [sec_fst]; linarith, ?_⟩
    have c3 : w.2 = z.2 + ε z.1 w.1 := by conv_lhs => rw [c2]
                                          rfl
    have b5 := hG _ (mem_ball_self hrg) (h w.1) (In_ball b1 (by linarith)) (R (h w.1)) (In_ball (r := rg) (by linarith) le_rfl)
    simp only [sec]
    rw [← b5, b2, c3]; congr 1; ring
  · have hz' : min ρ' (2 * η) ≤ infDist z.1 S := (mr _ _).trans hz
    have hG := hgd z.1 hz'
    refine ⟨z, hz', ?_⟩
    intro w' hw'
    obtain ⟨w, hw, rfl⟩ := Lm.mp hw'
    obtain ⟨c1, c2⟩ := hc w hw
    have hwS : η ≤ infDist w.1 S := by have := dS_lip S z.1 w.1; linarith
    obtain ⟨e1, e2⟩ := h4 _ hwS
    have b3 := Rd w.1
    have b4 := dist_triangle z.1 w.1 (R w.1)
    simp only [e1, e2]
    refine ⟨by simp only [sec_fst]; linarith, ?_⟩
    have c3 : w.2 = z.2 + ε z.1 w.1 := by conv_lhs => rw [c2]
                                          rfl
    have b5 := hG _ (mem_ball_self hrg) w.1 (In_ball c1 (by linarith)) (R w.1) (In_ball (r := rg) (by linarith) le_rfl)
    simp only [sec]
    rw [← b5, c3]; congr 1; ring
  · have b3 := Rd (h w.1)
    have b4 := h3 _ hw
    have b5 := dist_triangle_left (R (h w.1)) w.1 (h w.1)
    simp only [sec_fst]; linarith
def LL (ε:MM->MM->Zm 2) (S:Set MM) (ρ r:ℝ) (P:Set MM) (p:ℕ):Set (Ls ZZ):=
 {m | m.length=p+1∧Nr ε S ρ r m∧∀w∈m,w.1∈P}
lemma LL_fin {ρ r:ℝ} {P:Set MM} (hP:P.Finite) (p:ℕ):(LL ε S ρ r P p).Finite:=by
 have hQ:{w:ZZ | w.1∈P}.Finite:=by
  have:{w:ZZ | w.1∈P}=P×ˢ univ:=by ext w;simp
  rw[this];exact hP.prod finite_univ
 haveI:=hQ.to_subtype
 refine((Ls.finite_length_eq {w:ZZ | w.1∈P} (p+1)).image (Ls.map St.val)).subset ?_
 rintro m ⟨h1,-,h2⟩
 refine⟨m.pmap (fun w hw=>⟨w,hw⟩) h2,by show Ls.length _=_;rw[Ls.length_pmap,h1],?_⟩
 rw[Ls.map_pmap,Ls.pmap_eq_map];exact Ls.map_id m
lemma LL_shf {ρ r:ℝ} {P:Set MM} {p:ℕ} {m:Ls ZZ} (h:m∈LL ε S ρ r P p):m.map (shf 1)∈LL ε S ρ r P p:=by
 obtain⟨h1,⟨z,h2,h3⟩,h4⟩:=h
 refine⟨by simpa using h1,⟨shf 1 z,h2,fun w hw=>?_⟩,fun w hw=>?_⟩
 ·obtain⟨w,hw0,rfl⟩:=Lm.mp hw
  refine⟨(h3 w hw0).1,?_⟩
  conv_lhs=>rw[(h3 w hw0).2]
  rw[sec_shf];rfl
 ·obtain⟨w,hw0,rfl⟩:=Lm.mp hw;exact h4 w hw0
lemma shf1_shf1 (l:Ls ZZ):(l.map (shf 1)).map (shf 1)=l:=by
 rw[LM];conv_rhs=>rw[<-Ls.map_id l]
 exact Lg fun x _=>by
  show shf 1 (shf 1 x)=x
  rw[shf_shf,show(1+1:Zm 2)=0 by decide,shf_zero]
lemma realizeX (H:Tw ε S) (HP:Push ε S) (G:Type*) [AG G] {n p:ℕ} (hp:n+p=4) (hp1:1<=p)
  {a:Ls ZZ->ℤ} (ha:AC ε S n a) {η0:ℝ} (hη00:0<η0):
  ∃ ρ > 0, ∀ r2 > 0, ∃ k0, ∀ k ≥ k0, ∀ P : Set MM, CC k ∈ Sup (fun l => ∀ y ∈ l, y ∈ P) →
   wa ε k p a∈Sup (fun m=>m∈LL ε S ρ r2 P p)∧
   ∀f:Ch ZZ→+G,(∀m∈LL ε S ρ r2 P (p+1),f (bd m)=0)->
    (∀m∈LL ε S ρ r2 P p,f (of m)+f (of (m.map (shf 1)))=0)->
    ∃g:Ls ZZ->G,BC ε S p g∧In ε (cup (Bs G) p g a) (f (wa ε k p a))∧
     ∃ζ:ZZ->ZZ,(∀z,ζ (shf 1 z)=shf 1 (ζ z))∧(∀w:ZZ,w.1∉S->dist (ζ w).1 w.1<η0)∧
      ∀ρ'>0,∃r>0,∀l,Nr ε S ρ' r l->l.length=p+1->l.map ζ∈LL ε S ρ r2 P p∧g l=f (of (l.map ζ)):=by
 classical
 obtain⟨ρ1,hρ1,hw⟩:=wa_supp (ε:=ε) (p:=p) (q:=n) (by omega) ha.aw
 obtain⟨rca,hrca,hca⟩:=dl_unif ha.dg ha.aw ha.coc
 obtain⟨ρa,hρa,haw⟩:=ha.aw
 obtain⟨ρ0,hρ0,hρ0',hd⟩:=disc H HP (η:=min (min ρ1 ρa) η0/4) (by positivity)
 set η:=min (min ρ1 ρa) η0/4 with hη
 have hη1:4*η<=ρ1:=by have:=(ml _ η0).trans (ml ρ1 ρa);linarith
 have hη2:4*η<=ρa:=by have:=(ml _ η0).trans (mr ρ1 ρa);linarith
 have hη3:4*η<=η0:=by have:=mr (min ρ1 ρa) η0;linarith
 have hη0:0<η:=by positivity
 refine⟨min ρ0 ρ1,by positivity,fun r2 hr2=>?_⟩
 obtain⟨r3,hr3,k1,hd⟩:=hd r2 hr2
 obtain⟨k2,hw⟩:=hw (min r2 (ρ1/2)) (by positivity)
 obtain⟨k3,hI⟩:=In_unif (G:=G) H hρa (rc:=min rca (min r3 ρa)) (by positivity)
 refine⟨max k1 (max k2 k3),fun k hk P hP=>?_⟩
 have hk1:=(le_max_left _ _).trans hk
 have hk2:=((le_max_left _ _).trans (le_max_right _ _)).trans hk
 have hk3:=((le_max_right _ _).trans (le_max_right _ _)).trans hk
 have hw:=hw k hk2 P hP
 obtain⟨ζ,hζ⟩:=hd k hk1 P hP
 refine⟨Sup_mono (fun m ⟨⟨z,_,h2,h3⟩,h4,h5⟩=>⟨h4,⟨z,(mr _ _).trans h2,h3.mono (ml _ _)⟩,h5⟩) hw,fun f hf1 hf2=>?_⟩
 set F:Ls ZZ->G:=fun m=>if m∈LL ε S (min ρ0 ρ1) r2 P p then f (of m) else 0 with hF
 have Fd:Dg p F:=fun m hm=>by
  simp only[hF];rw[if_neg];exact fun h=>hm h.1
 have Fo:Odd' F:=fun m=>by
  simp only[hF]
  by_cases h:m∈LL ε S (min ρ0 ρ1) r2 P p
  ·rw[if_pos h,if_pos (LL_shf h)];exact eq_neg_of_add_eq_zero_right (hf2 m h)
  ·rw[if_neg h,if_neg];· simp
   intro h';have:=LL_shf h';rw[shf1_shf1] at this;exact h this
 have Fc:∀m,Nr ε S ρ0 r2 m->(∀w∈m,w.1∈P)->dl F m=0:=fun m hm hmP=>by
  by_cases hl:m.length=p+1+1
  ·have:dl F m=lift (fun m=>f (of m)) (bd m):=lift_congr (bd_mem m) fun m' hm'=>by
    simp only[hF];rw[if_pos]
    exact⟨by have:=hm'.2;omega,(hm.sub hm'.1.subset).mono (ml _ _) le_rfl,fun w hw=>hmP w (hm'.1.subset hw)⟩
   rw[this,lift_homf f,show lift of (bd m)=bd m from hom_ext (f:=lift of) (g:=AM.id _) (fun l=>by simp) _]
   exact hf1 m ⟨hl,hm.mono (ml _ _) le_rfl,hmP⟩
  ·exact Fd.dl m hl
 set g:Ls ZZ->G:=fun l=>F (l.map ζ) with hg
 have go:Odd' g:=fun l=>by
  simp only[hg];rw[<-Fo,LM,LM];congr 1
  exact Lg fun x _=>hζ.equi x
 have gd:Dg p g:=fun l hl=>Fd _ (by simpa using hl)
 have gP:∀l:Ls ZZ,∀w∈l.map ζ,w.1∈P:=fun l w hw=>by
  obtain⟨w,-,rfl⟩:=Lm.mp hw;exact hζ.mem w
 have gc:BC ε S p g:=⟨go,gd,fun ρ hρ=>by
  obtain⟨r,hr,h⟩:=hζ.loc ρ hρ
  refine⟨r,hr,fun l hl=>?_⟩
  rw[hg,dl_map];exact Fc _ (h l hl) (gP l)⟩
 refine⟨g,gc,?_,ζ,hζ.equi,fun w hw=>by have:=hζ.close w hw;linarith,fun ρ' hρ'=>?_⟩
 swap
 ·obtain⟨r,hr,h⟩:=hζ.loc ρ' hρ'
  refine⟨r,hr,fun l hl hl2=>?_⟩
  have:l.map ζ∈LL ε S (min ρ0 ρ1) r2 P p:=⟨by simpa using hl2,(h l hl).mono (ml _ _) le_rfl,gP l⟩
  exact⟨this,by simp only[hg,hF];rw[if_pos this]⟩
 have hv:II ε k (cup (Bs G) p g a)=f (wa ε k p a):=by
  rw[<-lift_wa]
  have:lift g (wa ε k p a)=lift (fun m=>f (of m)) (wa ε k p a):=by
   refine lift_congr hw ?_
   rintro m ⟨⟨z,_,h2,h3⟩,h4,h5⟩
   have:m.map ζ=m:=by
    conv_rhs=>rw[<-Ls.map_id m]
    refine Lg fun w hw=>hζ.fix w (h5 w hw) ?_
    have a1:=(h3 w hw).1.trans_le (mr _ _)
    have a2:=dS_lip S z.1 w.1
    linarith
   simp only[hg,hF]
   rw[this,if_pos ⟨h4,⟨z,(mr _ _).trans h2,h3.mono (ml _ _)⟩,h5⟩]
  rw[this,lift_homf f]
  congr 1;exact hom_ext (f:=lift of) (g:=AM.id _) (fun l=>by simp) _
 rw[<-hv]
 have hdrop:∀z (l:Ls ZZ) j,infDist z.1 S<ρa->Cl ε z ρa l->a (l.drop j)=0:=fun z l j hz hc=>by
  by_cases h0:l.drop j=[]
  ·rw[h0];exact ha.dg _ (by simp)
  ·exact haw z _ h0 hz (hc.sub fun w hw=>Ld hw)
 refine hI k hk3 (cup_even _ go ha.odd) (cup_Dg _ gd ha.dg) (fun z l hl hz hc=>?_) (fun z l hc=>?_)
 ·simp only[cup];rw[hdrop z l p hz hc];simp
 ·rw[cup_leib _ gd ha.dg]
  simp only[Pi.add_apply,Pi.smul_apply,cup]
  rw[hca z _ ((hc.sub fun w hw=>Ld hw).mono (ml _ _)),mZ,smul_zero,add_zero]
  by_cases hz:infDist z.1 S<ρa
  ·rw[hdrop z l _ hz (hc.mono ((mr _ _).trans (mr _ _)))];simp
  ·have:dl g (l.take (p+1+1))=0:=by
    rw[hg,dl_map]
    refine Fc _ (hζ.unif z _ (by push Not at hz;linarith) ?_) (gP _)
    exact(hc.sub fun w hw=>Lt hw).mono ((mr _ _).trans (ml _ _))
   rw[this];simp
lemma realize (H:Tw ε S) (HP:Push ε S) (G:Type*) [AG G] {n p:ℕ} (hp:n+p=4) (hp1:1<=p)
  {a:Ls ZZ->ℤ} (ha:AC ε S n a):
  ∃ ρ > 0, ∀ r2 > 0, ∃ k0, ∀ k ≥ k0, ∀ P : Set MM, CC k ∈ Sup (fun l => ∀ y ∈ l, y ∈ P) →
   wa ε k p a∈Sup (fun m=>m∈LL ε S ρ r2 P p)∧
   ∀f:Ch ZZ→+G,(∀m∈LL ε S ρ r2 P (p+1),f (bd m)=0)->
    (∀m∈LL ε S ρ r2 P p,f (of m)+f (of (m.map (shf 1)))=0)->
    ∃g:Ls ZZ->G,BC ε S p g∧In ε (cup (Bs G) p g a) (f (wa ε k p a)):=by
 obtain⟨ρ,hρ,h⟩:=realizeX H HP G hp hp1 ha one_pos
 refine⟨ρ,hρ,fun r2 hr2=>?_⟩
 obtain⟨k0,h⟩:=h r2 hr2
 refine⟨k0,fun k hk P hP=>⟨(h k hk P hP).1,fun f h1 h2=>?_⟩⟩
 obtain⟨g,h3,h4,-⟩:=(h k hk P hP).2 f h1 h2
 exact⟨g,h3,h4⟩
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
lemma LA1 {X:Type*} {P:Ls X->Prop} (hP:{l | P l}.Finite) {W:AS (Ch X)} (hW:W<=Sup P) {b:Ch X}
  (hb:b∈Sup P) (q:ℤ) (h:∀f:Ch X→+ℤ,(∀w∈W,f w=0)->q∣f b):
  ∃N:ℤ,N≠0∧∃c∈Sup P,N•b-(N*q)•c∈W:=by
 classical
 let C:=Sup P
 haveI:Finite (of '' {l | P l}:Set (Ch X)):=(hP.image of).to_subtype
 haveI hfg:AddGroup.FG C:=by unfold C Sup;infer_instance
 haveI:Module.Finite ℤ C:=Module.Finite.iff_addGroup_fg.mpr hfg
 let W':Submodule ℤ C:=(AS.toIntSubmodule W).comap (AS.toIntSubmodule C).subtype
 let Q:=C ⧸ W'
 let T:=Submodule.torsion ℤ Q
 let F:=Q ⧸ T
 haveI:Module.Finite ℤ F:=inferInstance
 haveI:Module.Free ℤ F:=Module.free_of_finite_type_torsion_free'
 let π:C→ₗ[ℤ] F:=T.mkQ∘ₗW'.mkQ
 let B:=Module.Free.chooseBasis ℤ F
 have hdiv:∀i,q∣B.repr (π ⟨b,hb⟩) i:=by
  intro i
  let φ:C→+ℤ:=((B.coord i)∘ₗπ).toAddMonoidHom
  let f:Ch X→+ℤ:=lift (fun l=>if hl:P l then φ ⟨of l,of_mem hl⟩ else 0)
  have hf:∀w (hw:w∈Sup P),f w=φ ⟨w,hw⟩:=by
   intro w hw
   unfold Sup at hw
   induction hw using AS.closure_induction with
   | mem x hx=>
    obtain⟨l,hl,rfl⟩:=hx
    have:P l:=hl
    simp only[f,lf,dif_pos this]
   | zero=>simp only[mZ];exact(mZ φ).symm
   | add x y hx hy h1 h2=>rw[ma,h1,h2,<-ma];rfl
   | neg x hx h1=>rw[map_neg,h1,<-map_neg];rfl
  have h1:=h f (fun w hw=>by
   rw[hf w (hW hw)]
   have:W'.mkQ ⟨w,hW hw⟩=0:=by
    rw[Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero];exact hw
   show B.coord i (T.mkQ (W'.mkQ ⟨w,hW hw⟩))=0
   rw[this,mZ,mZ])
  rw[hf b hb] at h1
  exact h1
 choose y hy using hdiv
 obtain⟨c,hc⟩:∃c,π c=∑i,y i•B i:=
  ((Submodule.mkQ_surjective T).comp (Submodule.mkQ_surjective W')) _
 have h2:π (⟨b,hb⟩-q•c)=0:=by
  rw[ms,mz,hc,sub_eq_zero]
  conv_lhs=>rw[<-B.sum_repr (π ⟨b,hb⟩)]
  rw[FS.smul_sum]
  exact FS.sum_congr rfl fun i _=>by rw[hy,mul_smul]
 have h3:W'.mkQ (⟨b,hb⟩-q•c)∈T:=by
  rw[<-Submodule.Quotient.mk_eq_zero];exact h2
 obtain⟨⟨N,hN⟩,h4⟩:=(Submodule.mem_torsion_iff _).mp h3
 refine⟨N,nonZeroDivisors.ne_zero hN,c.1,c.2,?_⟩
 have h5:W'.mkQ (N•(⟨b,hb⟩-q•c))=0:=by rw[mz];exact h4
 rw[Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at h5
 have h6:((N•((⟨b,hb⟩:C)-q•c):C):Ch X)∈W:=h5
 have h7:((N•((⟨b,hb⟩:C)-q•c):C):Ch X)=N•b-(N*q)•c.1:=by
  rw[mul_smul,<-smul_sub];rfl
 rwa[h7] at h6
lemma LA3 {A:Type*} [AG A] {W:AS A} {b:A}
  (h:∀f:A→+AddCircle (1:ℚ),(∀w∈W,f w=0)->f b=0):b∈W:=by
 rw[<-QuotientAddGroup.eq_zero_iff]
 refine CharacterModule.eq_zero_of_character_apply fun c=>?_
 exact h (AM.comp c (QuotientAddGroup.mk' W)) fun w hw=>by
  have:(QuotientAddGroup.mk' W) w=0:=(QuotientAddGroup.eq_zero_iff w).mpr hw
  show c ((QuotientAddGroup.mk' W) w)=0
  rw[this];exact mZ c
section
variable{ε:MM->MM->Zm 2} {S:Set MM} {G:Type*} [AG G]
def Cob (ε:MM->MM->Zm 2) (S:Set MM) (n:ℕ) (x:Ls ZZ->G):Prop:=∃ν:Ls ZZ->G,Co ε S n ν∧EqL ε S x (dl ν)
lemma Co.add {n:ℕ} {x y:Ls ZZ->G} (h:Co ε S n x) (h':Co ε S n y):Co ε S n (x+y):=
 ⟨h.odd.add h'.odd,h.dg.add h'.dg,h.aw.add h'.aw⟩
lemma Co.sub {n:ℕ} {x y:Ls ZZ->G} (h:Co ε S n x) (h':Co ε S n y):Co ε S n (x-y):=
 ⟨h.odd.sub h'.odd,h.dg.sub h'.dg,h.aw.sub h'.aw⟩
lemma Co.zsmul {n:ℕ} {x:Ls ZZ->G} (h:Co ε S n x) (k:ℤ):Co ε S n (k•x):=⟨h.odd.zsmul k,h.dg.zsmul k,h.aw.zsmul k⟩
lemma Co.zero {n:ℕ}:Co ε S n (0:Ls ZZ->G):=⟨Odd'.zero,Dg.zero,Aw.zero⟩
lemma Co.dl {n:ℕ} {x:Ls ZZ->G} (h:Co ε S n x):Co ε S (n+1) (dl x):=⟨h.odd.dl,h.dg.dl,h.aw.dl h.dg⟩
lemma BC.add {n:ℕ} {x y:Ls ZZ->G} (h:BC ε S n x) (h':BC ε S n y):BC ε S n (x+y):=
 ⟨h.odd.add h'.odd,h.dg.add h'.dg,by rw[dl_add'];simpa using h.coc.add h'.coc⟩
lemma BC.sub {n:ℕ} {x y:Ls ZZ->G} (h:BC ε S n x) (h':BC ε S n y):BC ε S n (x-y):=
 ⟨h.odd.sub h'.odd,h.dg.sub h'.dg,by rw[dl_sub'];simpa using h.coc.sub h'.coc⟩
lemma BC.zsmul {n:ℕ} {x:Ls ZZ->G} (h:BC ε S n x) (k:ℤ):BC ε S n (k•x):=
 ⟨h.odd.zsmul k,h.dg.zsmul k,by rw[dl_zsmul'];simpa using h.coc.zsmul k⟩
lemma BC.zero {n:ℕ}:BC ε S n (0:Ls ZZ->G):=⟨Odd'.zero,Dg.zero,by rw[dl_zero'];exact EqL.refl _⟩
lemma BC.of_dl {n:ℕ} {x:Ls ZZ->G} (h:Odd' x) (h':Dg n x):BC ε S (n+1) (dl x):=
 ⟨h.dl,h'.dl,by rw[dl_dl'];exact EqL.refl _⟩
lemma AC.add {n:ℕ} {x y:Ls ZZ->G} (h:AC ε S n x) (h':AC ε S n y):AC ε S n (x+y):=⟨h.toBC.add h'.toBC,h.aw.add h'.aw⟩
lemma AC.sub {n:ℕ} {x y:Ls ZZ->G} (h:AC ε S n x) (h':AC ε S n y):AC ε S n (x-y):=⟨h.toBC.sub h'.toBC,h.aw.sub h'.aw⟩
lemma AC.zsmul {n:ℕ} {x:Ls ZZ->G} (h:AC ε S n x) (k:ℤ):AC ε S n (k•x):=⟨h.toBC.zsmul k,h.aw.zsmul k⟩
lemma AC.zero {n:ℕ}:AC ε S n (0:Ls ZZ->G):=⟨BC.zero,Aw.zero⟩
lemma AC.of_Co {n:ℕ} {x:Ls ZZ->G} (h:Co ε S n x):AC ε S (n+1) (Mo397765.dl x):=⟨BC.of_dl h.odd h.dg,h.aw.dl h.dg⟩
lemma Cob.add {n:ℕ} {x y:Ls ZZ->G} (h:Cob ε S n x) (h':Cob ε S n y):Cob ε S n (x+y):=by
 obtain⟨ν,h1,h2⟩:=h;obtain⟨ν',h1',h2'⟩:=h'
 exact⟨ν+ν',h1.add h1',by rw[dl_add'];exact h2.add h2'⟩
lemma Cob.zsmul {n:ℕ} {x:Ls ZZ->G} (h:Cob ε S n x) (k:ℤ):Cob ε S n (k•x):=by
 obtain⟨ν,h1,h2⟩:=h
 exact⟨k•ν,h1.zsmul k,by rw[dl_zsmul'];exact h2.zsmul k⟩
lemma Cob.sub {n:ℕ} {x y:Ls ZZ->G} (h:Cob ε S n x) (h':Cob ε S n y):Cob ε S n (x-y):=by
 have:=h.add (h'.zsmul (-1));simpa[sub_eq_add_neg] using this
lemma Cob.zero {n:ℕ}:Cob ε S n (0:Ls ZZ->G):=⟨0,Co.zero,by rw[dl_zero'];exact EqL.refl _⟩
lemma Cob.of_eq {n:ℕ} {x y:Ls ZZ->G} (h:Cob ε S n x) (h':EqL ε S y x):Cob ε S n y:=by
 obtain⟨ν,h1,h2⟩:=h;exact⟨ν,h1,h'.trans h2⟩
def WW (ε:MM->MM->Zm 2) (S:Set MM) (ρ r:ℝ) (P:Set MM) (p:ℕ):AS (Ch ZZ):=
 AS.closure (bd '' LL ε S ρ r P (p+1)∪(fun m=>of m+of (m.map (shf 1))) '' LL ε S ρ r P p)
lemma WW_le {ρ r:ℝ} {P:Set MM} {p:ℕ}:WW ε S ρ r P p<=Sup (fun m=>m∈LL ε S ρ r P p):=by
 refine(AS.closure_le _).mpr ?_
 rintro x (⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩)
 ·refine Sup_mono ?_ (bd_mem m)
  rintro m' ⟨h1,h2⟩
  exact⟨by have:=hm.1;omega,hm.2.1.sub h1.subset,fun w hw=>hm.2.2 w (h1.subset hw)⟩
 ·exact AS.add_mem _ (of_mem hm) (of_mem (LL_shf hm))
lemma EqL.of_unif {φ ψ:Ls ZZ->G} (h:∃r>0,∀z l,Cl ε z r l->φ l=ψ l):EqL ε S φ ψ:=fun ρ hρ=>by
 obtain⟨r,hr,h⟩:=h;exact⟨r,hr,fun l ⟨z,_,hc⟩=>h z l hc⟩
lemma Uw_WW (H:Tw ε S) {ρ:ℝ} (hρ:0<ρ):∃r>0,∀n p:ℕ,n+p=3->∀P,∀w∈WW ε S ρ r P p,Cob ε S n (Uw ε w):=by
 obtain⟨r,hr,h⟩:=Uw_bd H hρ
 refine⟨r,hr,fun n p hnp P w hw=>?_⟩
 unfold WW at hw
 induction hw using AS.closure_induction with
 | mem x hx=>
  rcases hx with⟨m,hm,rfl⟩ | ⟨m,hm,rfl⟩
  ·obtain⟨ν,h1,h2⟩:=h n (p+1) (by omega) (of m) (of_mem ⟨hm.2.1,hm.1⟩)
   refine⟨ν,h1,EqL.of_unif ?_⟩
   rw[D_of] at h2;exact h2
  ·have:Uw ε (of m+of (m.map (shf 1)))=0:=funext fun l=>by
    simp only[Uw,ma,lf,Pi.zero_apply]
    rw[Ut_odd_right l m,add_neg_cancel]
   simp only[this];exact Cob.zero
 | zero=>rw[show Uw ε 0=0 from funext fun l=>mZ _];exact Cob.zero
 | add x y hx hy h1 h2=>rw[Uw_add];exact h1.add h2
 | neg x hx h1=>rw[show Uw ε (-x)=(-1:ℤ)•Uw ε x by rw[<-Uw_zsmul];simp];exact h1.zsmul _
lemma D1 (H:Tw ε S) (HP:Push ε S) {n p:ℕ} (hnp:n+p=3) (hp:1<=p) {a:Ls ZZ->ℤ} (ha:AC ε S (n+1) a) (q:ℤ)
  (h:∀g:Ls ZZ->ℤ,BC ε S p g->∀v,In ε (cup (Bs ℤ) p g a) v->q∣v):
  ∃N:ℤ,N≠0∧∃a':Ls ZZ->ℤ,AC ε S (n+1) a'∧Cob ε S n (N•a-(N*q)•a'):=by
 obtain⟨k0,hd⟩:=AC_dual H hnp (by omega) ha
 obtain⟨ρ,hρ,hR⟩:=realize H HP ℤ (n:=n+1) (p:=p) (by omega) hp ha
 obtain⟨r1,hr1,h1⟩:=Uw_WW H hρ
 obtain⟨r2,hr2,h2⟩:=Uw_co H hρ
 obtain⟨k1,hR⟩:=hR (min r1 r2) (by positivity)
 set k:=max k0 k1 with hk
 obtain⟨P,hPf,hP⟩:=Sup_pts (CC k)
 obtain⟨hb,hf⟩:=hR k (le_max_right _ _) P hP
 obtain⟨ν,hν,r',hr',hd⟩:=hd k (le_max_left _ _)
 have hWsub:WW ε S ρ (min r1 r2) P p<=WW ε S ρ r1 P p:=by
  refine AS.closure_mono (union_subset_union (image_mono ?_) (image_mono ?_))<;>
  exact fun m hm=>⟨hm.1,hm.2.1.mono le_rfl (ml _ _),hm.2.2⟩
 obtain⟨N,hN,c,hc,hw⟩:=LA1 (LL_fin (ε:=ε) (S:=S) (ρ:=ρ) (r:=min r1 r2) hPf p) WW_le hb q (fun f hfw=>by
  obtain⟨g,hg,hi⟩:=hf f (fun m hm=>hfw _ (AS.subset_closure (Or.inl ⟨m,hm,rfl⟩)))
   (fun m hm=>by rw[<-ma];exact hfw _ (AS.subset_closure (Or.inr ⟨m,hm,rfl⟩)))
  exact h g hg _ hi)
 have h3:=h1 n p hnp P _ (hWsub hw)
 rw[Uw_sub,Uw_zsmul,Uw_zsmul] at h3
 have hdc:Cob ε S n (Uw ε (wa ε k p a)-a):=⟨ν,hν,EqL.of_unif ⟨r',hr',hd⟩⟩
 have h4:Cob ε S n (N•a-(N*q)•Uw ε c):=by
  have:=h3.sub (hdc.zsmul N)
  rwa[show N•Uw ε (wa ε k p a)-(N*q)•Uw ε c-N•(Uw ε (wa ε k p a)-a)=N•a-(N*q)•Uw ε c by
   rw[smul_sub];abel] at this
 refine⟨N,hN,?_⟩
 by_cases hq:q=0
 ·subst hq
  refine⟨0,AC.zero,?_⟩
  simpa using h4
 ·have h5:=h2 (n+1) p (by omega) c (Sup_mono (fun m hm=>⟨hm.2.1.mono le_rfl (mr _ _),hm.1⟩) hc)
  refine⟨Uw ε c,⟨⟨h5.odd,h5.dg,?_⟩,h5.aw⟩,h4⟩
  obtain⟨μ,hμ,he⟩:=h4
  have e1:=he.dl
  rw[dl_dl',dl_sub',dl_zsmul',dl_zsmul'] at e1
  intro ρ' hρ'
  obtain⟨s1,hs1,e1⟩:=e1 ρ' hρ'
  obtain⟨s2,hs2,e2⟩:=ha.coc ρ' hρ'
  refine⟨min s1 s2,by positivity,fun l hl=>?_⟩
  have e3:=e1 l (hl.mono le_rfl (ml _ _))
  have e4:=e2 l (hl.mono le_rfl (mr _ _))
  simp only[Pi.sub_apply,Pi.smul_apply,sM,Pi.zero_apply] at e3 e4 ⊢
  rw[e4,mul_zero,zero_sub,neg_eq_zero] at e3
  exact(mul_eq_zero.mp e3).resolve_left (mul_ne_zero hN hq)
lemma D3 (H:Tw ε S) (HP:Push ε S) {n p:ℕ} (hnp:n+p=3) (hp:1<=p) {a:Ls ZZ->ℤ} (ha:AC ε S (n+1) a)
  (h:∀g:Ls ZZ->AddCircle (1:ℚ),BC ε S p g->∀v,In ε (cup (Bs _) p g a) v->v=0):Cob ε S n a:=by
 obtain⟨k0,hd⟩:=AC_dual H hnp (by omega) ha
 obtain⟨ρ,hρ,hR⟩:=realize H HP (AddCircle (1:ℚ)) (n:=n+1) (p:=p) (by omega) hp ha
 obtain⟨r1,hr1,h1⟩:=Uw_WW H hρ
 obtain⟨k1,hR⟩:=hR r1 hr1
 set k:=max k0 k1 with hk
 obtain⟨P,hPf,hP⟩:=Sup_pts (CC k)
 obtain⟨hb,hf⟩:=hR k (le_max_right _ _) P hP
 obtain⟨ν,hν,r',hr',hd⟩:=hd k (le_max_left _ _)
 have hw:wa ε k p a∈WW ε S ρ r1 P p:=LA3 fun f hfw=>by
  obtain⟨g,hg,hi⟩:=hf f (fun m hm=>hfw _ (AS.subset_closure (Or.inl ⟨m,hm,rfl⟩)))
   (fun m hm=>by rw[<-ma];exact hfw _ (AS.subset_closure (Or.inr ⟨m,hm,rfl⟩)))
  exact h g hg _ hi
 have hdc:Cob ε S n (Uw ε (wa ε k p a)-a):=⟨ν,hν,EqL.of_unif ⟨r',hr',hd⟩⟩
 have:=(h1 n p hnp P _ hw).sub hdc
 simpa using this
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
variable{ε:MM->MM->Zm 2} {S:Set MM} {G:Type*} [AG G]
def EqN (ε:MM->MM->Zm 2) (S:Set MM) (φ ψ:Ls ZZ->G):Prop:=
 ∃ρ1>0,∀ρ>0,∃r>0,∀z l,ρ<=infDist z.1 S->infDist z.1 S<ρ1->Cl ε z r l->φ l=ψ l
lemma LA2 {L1 L2:Set (Ls ZZ)} (hL1:L1.Finite) {q:ℕ} (F:Ls ZZ->ℤ)
  (hs:∀m∈L2,∀m':Ls ZZ,m'.Sublist m->m'.length+1=m.length->m'∈L1)
  (h:∀w∈Sup (fun m=>m∈L2),Cyc q w->lift F w=0):
  ∃M:ℤ,M≠0∧∃φ:Ls ZZ->ℤ,Odd' φ∧Dg q φ∧∀m∈L2,M*F m=dl φ m:=by
 classical
 let C2:AS (Ch ZZ):=Sup (fun m=>m∈L2)
 let δ:C2→+Ch ZZ:=(lift (dl (oo q))).comp C2.subtype
 let F0:C2→+ℚ:=(Int.castAddHom ℚ).comp ((lift F).comp C2.subtype)
 have hk:δ.ker<=F0.ker:=fun w hw=>by
  have:lift F w.1=0:=h w.1 w.2 hw
  show((lift F w.1:ℤ):ℚ)=0
  rw[this];rfl
 let F1:C2 ⧸ δ.ker→+ℚ:=QuotientAddGroup.lift _ F0 hk
 obtain⟨f,hf⟩:=(Module.Baer.of_divisible ℚ).extension_property_addMonoidHom (QuotientAddGroup.kerLift δ)
  (QuotientAddGroup.kerLift_injective δ) F1
 have hf':∀w (hw:w∈C2),f (lift (dl (oo q)) w)=((lift F w:ℤ):ℚ):=fun w hw=>by
  have:=DFunLike.congr_fun hf (QuotientAddGroup.mk (⟨w,hw⟩:C2))
  exact this
 let φ0:Ls ZZ->ℚ:=fun l=>f (oo q l)
 have o0:Odd' φ0:=(oo_odd q).hom f
 have d0:Dg q φ0:=(oo_dg q).hom f
 have e0:∀m∈L2,dl φ0 m=F m:=fun m hm=>by
  have:=hf' (of m) (of_mem hm)
  rw[lf,lf] at this
  rw[<-this];exact congrFun (dl_hom' f (oo q)) m
 haveI:=hL1.to_subtype
 obtain⟨⟨M,hM⟩,hMi⟩:=IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) (fun l:L1=>φ0 l.1)
 have hMi:∀l∈L1,((M:ℚ)*φ0 l).den=1:=fun l hl=>by
  obtain⟨n,hn⟩:=hMi ⟨l,hl⟩
  have:(M:ℚ)*φ0 l=(n:ℤ):=by
   have h2:((algebraMap ℤ ℚ) n)=M•φ0 l:=hn
   rw[zsmul_eq_mul] at h2;rw[<-h2];rfl
  rw[this];rfl
 refine⟨M,nonZeroDivisors.ne_zero hM,fun l=>if((M:ℚ)*φ0 l).den=1 then((M:ℚ)*φ0 l).num else 0,fun l=>?_,fun l hl=>?_,fun m hm=>?_⟩
 ·show(if((M:ℚ)*φ0 (l.map (shf 1))).den=1 then((M:ℚ)*φ0 (l.map (shf 1))).num else 0)=
   -(if((M:ℚ)*φ0 l).den=1 then((M:ℚ)*φ0 l).num else 0)
  rw[o0 l,mul_neg,Rat.neg_den,Rat.neg_num]
  split_ifs<;>simp
 ·simp[d0 l hl]
 ·have h1:((dl (fun l=>if((M:ℚ)*φ0 l).den=1 then((M:ℚ)*φ0 l).num else 0) m:ℤ):ℚ)=M*dl φ0 m:=by
   have a1:=congrFun (dl_hom' (Int.castAddHom ℚ) (fun l=>if((M:ℚ)*φ0 l).den=1 then((M:ℚ)*φ0 l).num else 0)) m
   have a2:=congrFun (dl_hom' (AM.mulLeft (M:ℚ)) φ0) m
   refine a1.symm.trans (Eq.trans ?_ a2)
   refine lift_congr (bd_mem m) fun m' hm'=>?_
   have:=hMi m' (hs m hm m' hm'.1 hm'.2)
   simp only[this,if_true]
   exact Rat.coe_int_num_of_den_eq_one this
  rw[e0 m hm] at h1
  exact_mod_cast h1.symm
lemma REF (H:Tw ε S) (HP:Push ε S) {g a:Ls ZZ->ℤ} (hg:BC ε S 2 g) (ha:AC ε S 2 a) {Δ:ℤ} (hΔ:Δ≠0)
  {a0:Ls ZZ->ℤ} (ha0:AC ε S 2 a0) (h0:∀a':Ls ZZ->ℤ,AC ε S 2 a'->In ε (cup (Bs ℤ) 2 (Δ•g-a0) a') 0):
  ∃g2:Ls ZZ->ℤ,BC ε S 2 g2∧(∃v,In ε (cup (Bs ℤ) 2 g a) v∧In ε (cup (Bs ℤ) 2 g2 a) v)∧
   ∃M:ℤ,M≠0∧∃μ:Ls ZZ->ℤ,Odd' μ∧Dg 1 μ∧EqN ε S (M•g2) (dl μ):=by
 obtain⟨ρa,hρa,haw⟩:=ha0.aw
 obtain⟨v,hv⟩:=cup_In_exists (Bs ℤ) H hg ha
 obtain⟨ρ,hρ,hR⟩:=realizeX H HP ℤ (n:=2) (p:=2) rfl (by norm_num) ha (η0:=ρa/8) (by positivity)
 obtain⟨r1,hr1,h1⟩:=int_Uw (G:=ℤ) H (n:=2) (q:=1) rfl (by norm_num) (hg.zsmul Δ |>.sub ha0.toBC) hρ
 obtain⟨r2,hr2,h2⟩:=Uw_AC H hρ
 obtain⟨r3,hr3,h3⟩:=hg.coc ρ hρ
 set r:=min (min r1 r2) (min r3 (ρa/8)) with hr
 have hr0:0<r:=by positivity
 have hrr1:r<=r1:=(ml _ _).trans (ml _ _)
 have hrr2:r<=r2:=(ml _ _).trans (mr _ _)
 have hrr3:r<=r3:=(mr _ _).trans (ml _ _)
 have hrr4:r<=ρa/8:=(mr _ _).trans (mr _ _)
 obtain⟨k0,hR⟩:=hR r hr0
 obtain⟨k1,hk1⟩:=eventually_atTop.mp hv
 set k:=max k0 k1
 obtain⟨P,hPf,hP⟩:=Sup_pts (CC k)
 obtain⟨hw,hf⟩:=hR k (le_max_left _ _) P hP
 obtain⟨g2,hg2,hi,ζ,z1,z2,z3⟩:=hf (lift g) (fun m hm=>h3 m (hm.2.1.mono le_rfl hrr3)) (fun m hm=>by
  rw[lf,lf,hg.odd,add_neg_cancel])
 have hval:lift g (wa ε k 2 a)=v:=by rw[lift_wa];exact hk1 k (le_max_right _ _)
 rw[hval] at hi
 refine⟨g2,hg2,⟨v,hv,hi⟩,?_⟩
 obtain⟨M,hM,φ,o1,d1,e1⟩:=LA2 (LL_fin (ε:=ε) (S:=S) (ρ:=ρ) (r:=r) hPf 1) (L2:=LL ε S ρ r P 2) (q:=1) (Δ•g-a0)
  (fun m hm m' h4 h5=>⟨by have:=hm.1;omega,hm.2.1.sub h4.subset,fun w hw=>hm.2.2 w (h4.subset hw)⟩)
  (fun w hw hc=>by
   have i1:=h1 w (Sup_mono (fun m hm=>⟨hm.2.1.mono le_rfl hrr1,hm.1⟩) hw) hc
   have i2:=h2 2 1 rfl w (Sup_mono (fun m hm=>⟨hm.2.1.mono le_rfl hrr2,hm.1⟩) hw) hc
   exact i1.unique (h0 _ i2))
 refine⟨M*Δ,mul_ne_zero hM hΔ,fun l=>φ (l.map ζ),fun l=>?_,fun l hl=>d1 _ (by simpa using hl),ρa/8,by positivity,fun ρ' hρ'=>?_⟩
 ·show φ ((l.map (shf 1)).map ζ)=-φ (l.map ζ)
  rw[<-o1,LM,LM];congr 1
  exact Lg fun x _=>z1 x
 obtain⟨s,hs,hz⟩:=z3 ρ' hρ'
 refine⟨min s (min (ρa/8) (ρ'/2)),by positivity,fun z l hz1 hz2 hc=>?_⟩
 have hc1:=hc.mono (ml _ _)
 rw[dl_map]
 by_cases hl:l.length=2+1
 swap
 ·rw[d1.dl _ (by simpa using hl)];simp[hg2.dg l hl]
 obtain⟨m1,m2⟩:=hz l ⟨z,hz1,hc1⟩ hl
 rw[lf] at m2
 have m3:=e1 _ m1
 have m4:a0 (l.map ζ)=0:=by
  obtain⟨-,⟨z',hz',hc'⟩,-⟩:=m1
  have hne:l≠[]:=by rintro rfl;simp at hl
  obtain⟨w,hw⟩:=Ls.exists_mem_of_ne_nil l hne
  have q1:=(hc w hw).1.trans_le ((mr _ _).trans (ml _ _))
  have q1':=(hc w hw).1.trans_le ((mr _ _).trans (mr _ _))
  have q0:=dS_lip S z.1 w.1
  have q2:=z2 w (dS_pos_not (S:=S) (ρ:=ρ'/2) (by positivity) (by linarith))
  have q3:=(hc' (ζ w) (Ls.mem_map_of_mem hw)).1.trans_le hrr4
  have q4:=dS_lip S z'.1 (ζ w).1
  have q5:=dS_lip S (ζ w).1 w.1
  have q6:=dS_lip S w.1 z.1
  rw[dc w.1 z.1] at q6
  exact haw z' _ (by simpa using hne) (by linarith) (hc'.mono (by linarith))
 simp only[Pi.sub_apply,Pi.smul_apply,sM] at m3 ⊢
 rw[m4,sub_zero] at m3
 rw[<-m3,m2];ring
end
end Mo397765
namespace Mo397765
lemma form5:∀(n:ℕ) (α β γ:ℤ),α.natAbs<=n->β^2-4*α*γ=5->
  ∃p q:ℤ,α*p^2+β*p*q+γ*q^2=1∨α*p^2+β*p*q+γ*q^2=-1:=by
 intro n
 induction n with
 | zero=>
  intro α β γ h1 h2
  have:α=0:=by omega
  subst this
  exfalso
  have h3:β^2=5:=by linarith
  have h4:β<=2:=by nlinarith
  have h5:-2<=β:=by nlinarith
  interval_cases β<;>omega
 | succ n ih=>
  intro α β γ h1 h2
  have h0:α≠0:=by
   rintro rfl
   have h3:β^2=5:=by linarith
   have h4:β<=2:=by nlinarith
   have h5:-2<=β:=by nlinarith
   interval_cases β<;>omega
  by_cases ha:α.natAbs=1
  ·refine⟨1,0,?_⟩;simp;omega
  have ha2:2<= |α| :=by rw[Int.abs_eq_natAbs];omega
  obtain⟨k,hk⟩:∃k:ℤ, |β+2*α*k| <= |α| :=by
   refine⟨-round ((β:ℚ)/(2*α)),?_⟩
   have h3:=abs_sub_round ((β:ℚ)/(2*α))
   have hα:(α:ℚ)≠0:=by exact_mod_cast h0
   have h4:((β+2*α*-round ((β:ℚ)/(2*α)):ℤ):ℚ)=2*α*((β:ℚ)/(2*α)-round ((β:ℚ)/(2*α))):=by
    push_cast;field_simp;ring
   have h5: |((β+2*α*-round ((β:ℚ)/(2*α)):ℤ):ℚ)| <= |(α:ℚ)| :=by
    rw[h4,abs_mul,abs_mul,abs_two]
    have:=abs_nonneg (α:ℚ);nlinarith
   exact_mod_cast h5
  set β':=β+2*α*k with hβ
  set γ':=γ+k*β+k^2*α with hγ
  have h6:β'^2-4*α*γ'=5:=by rw[hβ,hγ];linear_combination h2
  have h7: |γ'| < |α| :=by
   by_contra hc
   push Not at hc
   have h8:4*(|α| * |γ'|)= |β'^2-5| :=by
    have h11: |4*(α*γ')| =4* |α*γ'| :=by rw[abs_mul];norm_num
    rw[<-abs_mul,show β'^2-5=4*(α*γ') by linarith,h11]
   have h9:β'^2<= |α| ^2:=by rw[<-sq_abs β'];exact pow_le_pow_left₀ (abs_nonneg _) hk 2
   have h10: |α| * |α| <= |α| * |γ'| :=mul_le_mul_of_nonneg_left hc (abs_nonneg _)
   rcases abs_cases (β'^2-5) with⟨h,_⟩ | ⟨h,_⟩<;>nlinarith[sq_nonneg β']
  obtain⟨p,q,h⟩:=ih γ' β' α (by have:=Int.abs_eq_natAbs γ';have:=Int.abs_eq_natAbs α;omega) (by linarith)
  refine⟨q+k*p,p,?_⟩
  have:α*(q+k*p)^2+β*(q+k*p)*p+γ*p^2=γ'*p^2+β'*p*q+α*q^2:=by
   rw[hβ,hγ];ring
  rw[this];exact h
section
variable{A:Type*} [AG A] {b:A→+A→+ℤ} {GG:Set (A→+ℤ)} {φE:A→+ℤ} {aE f1 f2:A}
lemma par2 {c11 c12 c21 c22 p q:ℤ} (h:¬(2:ℤ)∣c12*c21+c11*c22) (h1:(2:ℤ)∣c12*p+c11*q)
  (h2:(2:ℤ)∣c22*p+c21*q):(2:ℤ)∣p∧(2:ℤ)∣q:=by
 simp only[<-even_iff_two_dvd,Int.even_add,Int.even_mul] at*
 tauto
theorem ARITH (hs : ∀ x y, b x y = b y x) (hE : φE ∈ GG) (H1 : ∀ a, b aE a = 5 * φE a) (H2 : (5 : ℤ) ∣ (φE aE) ^ 2 - 1)
    (H3 : ∀ φ ∈ GG, ∀ a, (∃ Δ : ℤ, Δ ≠ 0 ∧ ∃ a0, ∀ a', Δ * φ a' = b a0 a') → ∃ j : ℤ, ∃ a3, 8 * φ a = j * φE a + b a3 a)
    (H4 : ∀ a (q : ℤ), (∀ φ ∈ GG, q ∣ φ a) → ∃ a', ∀ φ ∈ GG, φ a = q * φ a')
    (H5a : ∀ a, (2 : ℤ) ∣ b a a) (H5b : ¬ (2 : ℤ) ∣ b f1 f2)
    (H5c : ∀ a, (2 : ℤ) ∣ b a f1 → (2 : ℤ) ∣ b a f2 → ∃ a', ∀ φ ∈ GG, φ a = 2 * φ a') (H6 : ∀ a, b a ∈ GG) : False := by
  classical
  let Q : ℕ → Prop := fun n => ∃ e1 e2, ¬ (2 : ℤ) ∣ b e1 e2 ∧ (b e1 e1 * b e2 e2 - b e1 e2 ^ 2).natAbs = n
  have hQ : ∃ n, Q n := ⟨_, f1, f2, H5b, rfl⟩
  obtain ⟨e1, e2, ho, hm⟩ := Nat.find_spec hQ
  have hmin : ∀ e e', ¬ (2 : ℤ) ∣ b e e' → (b e1 e1 * b e2 e2 - b e1 e2 ^ 2).natAbs ≤ (b e e * b e' e' - b e e' ^ 2).natAbs :=
    fun e e' h => by rw [hm]; exact Nat.find_min' hQ ⟨e, e', h, rfl⟩
  obtain ⟨α, hα⟩ := H5a e1
  obtain ⟨γ, hγ⟩ := H5a e2
  set β := b e1 e2 with hβ
  have hβ' : b e2 e1 = β := hs _ _
  set Δ := b e1 e1 * b e2 e2 - β ^ 2 with hΔ
  have hΔ' : Δ = 4 * α * γ - β ^ 2 := by rw [hΔ, hα, hγ]; ring
  obtain ⟨β0, hβ0⟩ : ∃ β0, β = 2 * β0 + 1 := ⟨β / 2, by omega⟩
  have hΔ1 : Δ = 4 * (α * γ - β0 ^ 2 - β0) - 1 := by rw [hΔ', hβ0]; ring
  have key : ∀ (q x y : ℤ) (a : A), 0 < q → ¬ (2 : ℤ) ∣ q → (∀ φ ∈ GG, x * φ e1 + y * φ e2 = q * φ a) → q ∣ x ∧ q ∣ y := by
    have aux : ∀ (q x y : ℤ) (a e e' : A), 0 < q → ¬ (2 : ℤ) ∣ q → ¬ (2 : ℤ) ∣ b e e' →
        (∀ g g', ¬ (2 : ℤ) ∣ b g g' → (b e e * b e' e' - b e e' ^ 2).natAbs ≤ (b g g * b g' g' - b g g' ^ 2).natAbs) →
        (∀ φ ∈ GG, x * φ e + y * φ e' = q * φ a) → q ∣ x := by
      intro q x y a e e' hq hq2 hoe hmin h
      by_contra hx
      obtain ⟨r, x0, hr, hr1, hr2, hr3⟩ : ∃ r x0 : ℤ, x = q * x0 + r ∧ ¬ (2 : ℤ) ∣ r ∧ -q < r ∧ r < q := by
        have h1 := Int.emod_nonneg x hq.ne'
        have h2 := Int.emod_lt_of_pos x hq
        have h3 := Int.mul_ediv_add_emod x q
        have h4 : x % q ≠ 0 := fun h => hx (Int.dvd_of_emod_eq_zero h)
        by_cases hp : (2 : ℤ) ∣ x % q
        · exact ⟨x % q - q, x / q + 1, by linarith, by omega, by omega, by omega⟩
        · exact ⟨x % q, x / q, by linarith, hp, by omega, by omega⟩
      set c := a - x0 • e with hc
      have h1 : ∀ φ ∈ GG, r * φ e + y * φ e' = q * φ c := fun φ hφ => by
        have := h φ hφ
        rw [hc, ms, mz, sM]; rw [hr] at this; linarith
      have a1 := h1 _ (H6 e); have a2 := h1 _ (H6 e'); have a3 := h1 _ (H6 c)
      rw [hs e' e] at a2; rw [hs c e, hs c e'] at a3
      have hoc : ¬ (2 : ℤ) ∣ b c e' := by
        intro hd
        rw [hs] at hd
        have h5 : (2 : ℤ) ∣ y * b e' e' := (H5a e').mul_left _
        have h6 : (2 : ℤ) ∣ r * b e e' := by
          have : r * b e e' = q * b e' c - y * b e' e' := by linarith
          rw [this]; exact dvd_sub (hd.mul_left _) h5
        rcases Int.prime_two.dvd_mul.mp h6 with h | h
        exacts [hr1 h, hoe h]
      have h7 := hmin c e' hoc
      have h8 : q ^ 2 * (b c c * b e' e' - b c e' ^ 2) = r ^ 2 * (b e e * b e' e' - b e e' ^ 2) := by
        rw [hs c e']
        linear_combination (-(q * b e' e')) * a3 - (r * b e' e') * a1 + (q * b e' c + r * b e e') * a2
      have h9 := congrArg Int.natAbs h8
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_pow] at h9
      have h10 : r.natAbs < q.natAbs := by omega
      have h11 : (b e e * b e' e' - b e e' ^ 2) ≠ 0 := by
        intro h0
        have h12 : (2 : ℤ) ∣ b e e' ^ 2 := by
          rw [show b e e' ^ 2 = b e e * b e' e' by linarith]; exact (H5a e).mul_right _
        exact hoe (Int.prime_two.dvd_of_dvd_pow h12)
      have h12 : 0 < (b e e * b e' e' - b e e' ^ 2).natAbs := Int.natAbs_pos.mpr h11
      have h13 : r.natAbs ^ 2 < q.natAbs ^ 2 := Nat.pow_lt_pow_left h10 (by norm_num)
      have h14 := Nat.mul_le_mul_left (q.natAbs ^ 2) h7
      rw [h9] at h14
      have h15 := Nat.mul_lt_mul_of_pos_right h13 h12
      omega
    intro q x y a hq hq2 h
    refine ⟨aux q x y a e1 e2 hq hq2 ho hmin h, aux q y x a e2 e1 hq hq2 (by rw [hs]; exact ho) (fun g g' hg => ?_) (fun φ hφ => by
      rw [add_comm]; exact h φ hφ)⟩
    rw [hs e2 e1, mul_comm]; exact hmin g g' hg
  have hc2 : ∀ a, (2 : ℤ) ∣ b a e1 → (2 : ℤ) ∣ b a e2 → ∃ a', ∀ φ ∈ GG, φ a = 2 * φ a' := by
    have ex : ∀ e, ∃ e', ∀ φ ∈ GG, φ e = b e f2 * φ f1 + b e f1 * φ f2 + 2 * φ e' := fun e => by
      obtain ⟨e', he⟩ := H5c (e - b e f2 • f1 - b e f1 • f2) (by
        rw [ms, ms, mz, mz]
        simp only [AM.sub_apply, AM.smul_apply, sM]
        obtain ⟨u, hu⟩ := H5a f1
        obtain ⟨v, hv⟩ : ∃ v, b f2 f1 = 2 * v + 1 := ⟨b f2 f1 / 2, by have := hs f1 f2; omega⟩
        exact ⟨- b e f2 * u - b e f1 * v, by rw [hu, hv]; ring⟩) (by
        rw [ms, ms, mz, mz]
        simp only [AM.sub_apply, AM.smul_apply, sM]
        obtain ⟨u, hu⟩ := H5a f2
        obtain ⟨v, hv⟩ : ∃ v, b f1 f2 = 2 * v + 1 := ⟨b f1 f2 / 2, by omega⟩
        exact ⟨- b e f1 * u - b e f2 * v, by rw [hu, hv]; ring⟩)
      refine ⟨e', fun φ hφ => ?_⟩
      have := he φ hφ
      rw [ms, ms, mz, mz, sM, sM] at this; linarith
    intro a h1 h2
    obtain ⟨g1, hg1⟩ := ex e1
    obtain ⟨g2, hg2⟩ := ex e2
    have d1 := hg1 _ (H6 a); have d2 := hg2 _ (H6 a); have d3 := hg2 _ (H6 e1)
    rw [d1] at h1; rw [d2] at h2
    refine (fun h => H5c a h.1 h.2) (par2 (c11 := b e1 f1) (c12 := b e1 f2) (c21 := b e2 f1) (c22 := b e2 f2) ?_ (by omega) (by omega))
    intro h; exact ho (by rw [hβ, d3]; have : b e2 f2 * b e1 f1 + b e2 f1 * b e1 f2 = b e1 f2 * b e2 f1 + b e1 f1 * b e2 f2 := by ring
                          omega)
  have hz : ∀ a, b a e1 = 0 → b a e2 = 0 → ∀ φ ∈ GG, φ a = 0 := by
    intro a h1 h2
    have ind : ∀ n : ℕ, ∃ a', b a' e1 = 0 ∧ b a' e2 = 0 ∧ ∀ φ ∈ GG, φ a = 2 ^ n * φ a' := by
      intro n
      induction n with
      | zero => exact ⟨a, h1, h2, fun φ _ => by simp⟩
      | succ n ih =>
        obtain ⟨a', h3, h4, h5⟩ := ih
        obtain ⟨a'', h6⟩ := hc2 a' (by rw [h3]; exact dvd_zero _) (by rw [h4]; exact dvd_zero _)
        have h7 := h6 _ (H6 e1); have h8 := h6 _ (H6 e2)
        rw [hs] at h7 h8
        refine ⟨a'', by rw [hs]; omega, by rw [hs]; omega, fun φ hφ => by rw [h5 φ hφ, h6 φ hφ]; ring⟩
    intro φ hφ
    obtain ⟨a', -, -, h⟩ := ind (φ a).natAbs
    have h9 := h φ hφ
    by_contra h0
    have h10 : (2 : ℤ) ^ (φ a).natAbs ∣ φ a := ⟨_, h9⟩
    have h11 := Int.natAbs_dvd_natAbs.mpr h10
    rw [Int.natAbs_pow] at h11
    have h12 := Nat.le_of_dvd (Int.natAbs_pos.mpr h0) h11
    have h13 : (φ a).natAbs < 2 ^ (φ a).natAbs := Nat.lt_two_pow_self
    exact absurd h12 (not_le.mpr h13)
  have hΔ0 : Δ ≠ 0 := by omega
  have gen : ∀ a, ∃ x y : ℤ, ∀ φ ∈ GG, φ a = x * φ e1 + y * φ e2 := by
    intro a
    set u := b e2 e2 * b e1 a - β * b e2 a with hu
    set v := b e1 e1 * b e2 a - β * b e1 a with hv
    have h1 : ∀ φ ∈ GG, Δ * φ a = u * φ e1 + v * φ e2 := fun φ hφ => by
      have := hz (Δ • a - u • e1 - v • e2) (by
        rw [ms, ms, mz, mz, mz]
        simp only [AM.sub_apply, AM.smul_apply, sM]
        rw [hs a e1, hβ', hΔ, hu, hv]; ring) (by
        rw [ms, ms, mz, mz, mz]
        simp only [AM.sub_apply, AM.smul_apply, sM]
        rw [hs a e2, ← hβ, hΔ, hu, hv]; ring) φ hφ
      rw [ms, ms, mz, mz, mz, sM, sM, sM] at this; linarith
    obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := key |Δ| u v (Δ.sign • a) (abs_pos.mpr hΔ0) (by rw [dvd_abs]; omega) (fun φ hφ => by
      rw [← h1 φ hφ, mz, sM, ← mul_assoc, mul_comm |Δ|, Int.sign_mul_abs])
    refine ⟨Δ.sign * x, Δ.sign * y, fun φ hφ => mul_left_cancel₀ hΔ0 ?_⟩
    rw [h1 φ hφ, hx, hy]
    linear_combination (-(x * φ e1) - y * φ e2) * Int.sign_mul_self_eq_abs Δ
  have rad : ∀ q x y : ℤ, 0 < q → ¬ (2 : ℤ) ∣ q → q ∣ x * b e1 e1 + y * β → q ∣ x * β + y * b e2 e2 → q ∣ x * φE e1 + y * φE e2 →
      q ∣ x ∧ q ∣ y := by
    intro q x y hq hq2 h1 h2 h3
    obtain ⟨a', ha'⟩ := H4 (x • e1 + y • e2) q (fun φ hφ => by
      obtain ⟨j, a3, h4⟩ := H3 φ hφ (x • e1 + y • e2) ⟨Δ, hΔ0, (b e2 e2 * φ e1 - β * φ e2) • e1 + (b e1 e1 * φ e2 - β * φ e1) • e2, fun a' => by
        obtain ⟨x', y', h⟩ := gen a'
        rw [h φ hφ, h _ (H6 _), ma, mz, mz]
        simp only [AM.add_apply, AM.smul_apply, sM]
        rw [hβ', ← hβ, hΔ]; ring⟩
      have h5 : q ∣ 8 * φ (x • e1 + y • e2) := by
        rw [h4]
        refine dvd_add ((by rw [ma, mz, mz]; exact h3 : q ∣ φE (x • e1 + y • e2)).mul_left _) ?_
        obtain ⟨x3, y3, h5⟩ := gen a3
        rw [hs, h5 _ (H6 _), ma, mz, mz]
        simp only [AM.add_apply, AM.smul_apply, sM]
        rw [hβ']
        exact dvd_add (h1.mul_left _) (h2.mul_left _)
      refine (Int.isCoprime_iff_gcd_eq_one.mpr ?_ : IsCoprime q 8).dvd_of_dvd_mul_left h5
      have : IsCoprime q 2 := by
        obtain ⟨m, hm⟩ : ∃ m, q = 2 * m + 1 := ⟨q / 2, by omega⟩
        exact ⟨1, -m, by rw [hm]; ring⟩
      have h8 := this.pow_right (n := 3)
      norm_num at h8
      exact Int.isCoprime_iff_gcd_eq_one.mp h8)
    exact key q x y a' hq hq2 (fun φ hφ => by rw [← ha' φ hφ, ma, mz, mz]; rfl)
  have E1 : b e1 aE = 5 * φE e1 := by rw [hs]; exact H1 _
  have E2 : b e2 aE = 5 * φE e2 := by rw [hs]; exact H1 _
  obtain ⟨xE, yE, hEE⟩ := gen aE
  have E3 := hEE _ (H6 e1); have E4 := hEE _ (H6 e2); have E5 := hEE _ (H6 aE)
  rw [E1, ← hβ] at E3; rw [E2, hβ'] at E4; rw [H1, H1, H1] at E5
  have np : ∀ q : ℕ, q.Prime → q ≠ 5 → ¬ (q : ℤ) ∣ Δ := by
    intro q hq h5 hd
    have hq2 : ¬ (2 : ℤ) ∣ q := by
      intro h
      have : (2 : ℤ) ∣ Δ := h.trans hd
      omega
    have hq0 : (0 : ℤ) < q := by exact_mod_cast hq.pos
    have hqp : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have aux : ∀ x y : ℤ, (q : ℤ) ∣ x * b e1 e1 + y * β → (q : ℤ) ∣ x * β + y * b e2 e2 → (q : ℤ) ∣ x ∧ (q : ℤ) ∣ y := by
      intro x y h1 h2
      refine rad q x y hq0 hq2 h1 h2 ?_
      have h3 : (q : ℤ) ∣ 5 * (x * φE e1 + y * φE e2) := by
        have : 5 * (x * φE e1 + y * φE e2) = xE * (x * b e1 e1 + y * β) + yE * (x * β + y * b e2 e2) := by
          linear_combination x * E3 + y * E4
        rw [this]; exact dvd_add (h1.mul_left _) (h2.mul_left _)
      rcases hqp.dvd_mul.mp h3 with h | h
      · exfalso
        have h' : q ∣ 5 := by exact_mod_cast h
        exact h5 ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h')
      · exact h
    have a1 := aux (b e2 e2) (-β) (by rw [show b e2 e2 * b e1 e1 + -β * β = Δ by rw [hΔ]; ring]; exact hd)
      (by rw [show b e2 e2 * β + -β * b e2 e2 = 0 by ring]; exact dvd_zero _)
    have a2 := aux (-β) (b e1 e1) (by rw [show -β * b e1 e1 + b e1 e1 * β = 0 by ring]; exact dvd_zero _)
      (by rw [show -β * β + b e1 e1 * b e2 e2 = Δ by rw [hΔ]; ring]; exact hd)
    have a3 := aux 1 0 (by simpa using a2.2) (by simpa using a2.1)
    exact hqp.not_dvd_one a3.1
  have n25 : ¬ (25 : ℤ) ∣ Δ := by
    intro hd
    have hd5 : (5 : ℤ) ∣ Δ := (by norm_num : (5 : ℤ) ∣ 25).trans hd
    have aux : ∀ x y : ℤ, (25 : ℤ) ∣ x * b e1 e1 + y * β → (25 : ℤ) ∣ x * β + y * b e2 e2 → (5 : ℤ) ∣ x ∧ (5 : ℤ) ∣ y := by
      intro x y h1 h2
      refine rad 5 x y (by norm_num) (by norm_num) ((by norm_num : (5 : ℤ) ∣ 25).trans h1) ((by norm_num : (5 : ℤ) ∣ 25).trans h2) ?_
      have h3 : (25 : ℤ) ∣ 5 * (x * φE e1 + y * φE e2) := by
        have : 5 * (x * φE e1 + y * φE e2) = xE * (x * b e1 e1 + y * β) + yE * (x * β + y * b e2 e2) := by
          linear_combination x * E3 + y * E4
        rw [this]; exact dvd_add (h1.mul_left _) (h2.mul_left _)
      omega
    have a1 := aux (b e2 e2) (-β) (by rw [show b e2 e2 * b e1 e1 + -β * β = Δ by rw [hΔ]; ring]; exact hd)
      (by rw [show b e2 e2 * β + -β * b e2 e2 = 0 by ring]; exact dvd_zero _)
    have a2 := aux (-β) (b e1 e1) (by rw [show -β * b e1 e1 + b e1 e1 * β = 0 by ring]; exact dvd_zero _)
      (by rw [show -β * β + b e1 e1 * b e2 e2 = Δ by rw [hΔ]; ring]; exact hd)
    have hb5 : (5 : ℤ) ∣ β := by have := a2.1; omega
    have a3 := rad 5 (φE e2) (- φE e1) (by norm_num) (by norm_num) (dvd_add (a2.2.mul_left _) (hb5.mul_left _))
      (dvd_add (hb5.mul_left _) (a1.1.mul_left _)) (by rw [show φE e2 * φE e1 + -φE e1 * φE e2 = 0 by ring]; exact dvd_zero _)
    have a4 := rad 5 1 0 (by norm_num) (by norm_num) (by simpa using a2.2) (by simpa using hb5) (by have := a3.2; omega)
    have := a4.1; omega
  have hΔv : Δ = -1 ∨ Δ = -5 := by
    have h1 : Δ.natAbs = 1 ∨ Δ.natAbs = 5 := by
      by_cases h5 : 5 ∣ Δ.natAbs
      · right
        obtain ⟨m, hm⟩ := h5
        have : m = 1 := by
          rw [Nat.eq_one_iff_not_exists_prime_dvd]
          intro p hp hpm
          by_cases hp5 : p = 5
          · subst hp5
            obtain ⟨m', rfl⟩ := hpm
            exact n25 (by omega)
          · exact np p hp hp5 (Int.natCast_dvd.mpr (by rw [hm]; exact hpm.mul_left _))
        omega
      · left
        rw [Nat.eq_one_iff_not_exists_prime_dvd]
        intro p hp hpm
        by_cases hp5 : p = 5
        · subst hp5; exact h5 hpm
        · exact np p hp hp5 (Int.natCast_dvd.mpr hpm)
    omega
  set t := φE aE with ht
  have E6 : t = xE * φE e1 + yE * φE e2 := by linarith
  rcases hΔv with hd | hd
  · have h1 : xE = 5 * (β * φE e2 - b e2 e2 * φE e1) := by linear_combination xE * hd + (b e2 e2) * E3 - β * E4 - xE * hΔ
    have h2 : yE = 5 * (β * φE e1 - b e1 e1 * φE e2) := by linear_combination yE * hd + (b e1 e1) * E4 - β * E3 - yE * hΔ
    have h3 : (5 : ℤ) ∣ t := ⟨(β * φE e2 - b e2 e2 * φE e1) * φE e1 + (β * φE e1 - b e1 e1 * φE e2) * φE e2, by
      rw [E6, h1, h2]; ring⟩
    have h4 : (5 : ℤ) ∣ t ^ 2 := dvd_pow h3 (by norm_num)
    omega
  · obtain ⟨p, q, hpq⟩ := form5 _ α β γ le_rfl (by rw [hΔ'] at hd; linarith)
    set d := xE * q - yE * p with hdd
    set s := p * φE e1 + q * φE e2 with hss
    have h1 : 2 * (α * p ^ 2 + β * p * q + γ * q ^ 2) * t = 5 * s ^ 2 - d ^ 2 := by
      have hh : 5 * (2 * (α * p ^ 2 + β * p * q + γ * q ^ 2) * t - 5 * s ^ 2 + d ^ 2) = 0 := by
        have e0 : 5 * t = xE * (xE * (2 * α) + yE * β) + yE * (xE * β + yE * (2 * γ)) := by
          rw [E6, ← hα, ← hγ, ← E3, ← E4]; ring
        have e1' : 5 * s = p * (xE * (2 * α) + yE * β) + q * (xE * β + yE * (2 * γ)) := by
          rw [hss, ← hα, ← hγ, ← E3, ← E4]; ring
        have e2' : 4 * α * γ - β ^ 2 = -5 := by rw [← hΔ']; exact hd
        linear_combination (2 * (α * p ^ 2 + β * p * q + γ * q ^ 2)) * e0 -
          (5 * s + p * (xE * (2 * α) + yE * β) + q * (xE * β + yE * (2 * γ))) * e1' + d ^ 2 * e2' + 0 * hdd
      linarith
    have h2 : (5 : ℤ) ∣ d ^ 4 - 4 := by
      obtain ⟨m, hm⟩ := H2
      have h3 : (α * p ^ 2 + β * p * q + γ * q ^ 2) ^ 2 = 1 := by rcases hpq with h | h <;> rw [h] <;> norm_num
      refine ⟨4 * m - 5 * s ^ 4 + 2 * s ^ 2 * d ^ 2, ?_⟩
      have h5 : (5 * s ^ 2 - d ^ 2) ^ 2 = 4 * t ^ 2 := by rw [← h1]; linear_combination 4 * t ^ 2 * h3
      linear_combination h5 + 4 * hm
    have h6 : d % 5 = 0 ∨ d % 5 = 1 ∨ d % 5 = 2 ∨ d % 5 = 3 ∨ d % 5 = 4 := by omega
    have h7 : (d ^ 4 - 4) % 5 = 0 := Int.emod_eq_zero_of_dvd h2
    rcases h6 with h | h | h | h | h <;> simp [Int.sub_emod, pow_succ, Int.mul_emod, h] at h7
lemma ARITH2 {b1 b2:A->Zm 2} (hs:∀x y,b x y=b y x) (hE:φE∈GG) (H1:∀a,b aE a=5*φE a) (H2:(5:ℤ)∣(φE aE)^2-1)
  (H3:∀φ∈GG,∀a,(∃Δ:ℤ,Δ≠0∧∃a0,∀a',Δ*φ a'=b a0 a')->∃j:ℤ,∃a3,φ a=j*φE a+b a3 a)
  (H4:∀a (q:ℤ),(∀φ∈GG,q∣φ a)->∃a',∀φ∈GG,φ a=q*φ a')
  (B1:∀x y,b1 (x+y)=b1 x+b1 y) (B2:∀x y,b2 (x+y)=b2 x+b2 y)
  (Bb:∀x y,((b x y:ℤ):Zm 2)=b1 x*b2 y+b2 x*b1 y)
  (B0:∀a,b1 a=0->b2 a=0->∃a',∀φ∈GG,φ a=2*φ a') (H6:∀a,b a∈GG):False:=by
 have dv:∀z:ℤ,(2:ℤ)∣z↔(z:Zm 2)=0:=fun z=>(Zm.intCast_zmod_eq_zero_iff_dvd z 2).symm
 have pw:∀z:ℤ,(∀n:ℕ,(2:ℤ)^n∣z)->z=0:=fun z h=>by
  by_contra hz
  have h1:=Int.natAbs_dvd_natAbs.mpr (h z.natAbs)
  rw[Int.natAbs_pow] at h1
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hz) h1) (not_le.mpr (Nat.lt_two_pow_self))
 by_cases h:∃f1 f2,¬(2:ℤ)∣b f1 f2
 ·obtain⟨f1,f2,hf⟩:=h
  refine ARITH (f1:=f1) (f2:=f2) hs hE H1 H2 (fun φ hφ a ha=>?_) H4 (fun a=>?_) hf (fun a h1 h2=>?_) H6
  ·obtain⟨j,a3,h⟩:=H3 φ hφ a ha
   exact⟨8*j,(8:ℤ)•a3,by rw[h,mz];simp only[AM.smul_apply,sM];ring⟩
  ·rw[dv,Bb];generalize b1 a=x;generalize b2 a=y;revert x y;decide
  ·rw[dv,Bb] at hf h1 h2
   have:b1 a=0∧b2 a=0:=by
    revert hf h1 h2;generalize b1 a=x;generalize b2 a=y;generalize b1 f1=z;generalize b2 f1=w;generalize b1 f2=u
    generalize b2 f2=v;revert x y z w u v;decide
   exact B0 a this.1 this.2
 ·push Not at h
  have X:∀φ∈GG,∀ψ∈GG,∀n:ℕ,∀a a',(2:ℤ)^n∣φ a*ψ a'-φ a'*ψ a:=by
   intro φ hφ ψ hψ n
   induction n with
   | zero=>intro a a';simp
   | succ n ih=>
    intro a a'
    have h1:=h a a'
    rw[dv,Bb] at h1
    have h2:(b1 a=0∧b2 a=0)∨(b1 a'=0∧b2 a'=0)∨(b1 (a+a')=0∧b2 (a+a')=0):=by
     rw[B1,B2];revert h1;generalize b1 a=x;generalize b2 a=y;generalize b1 a'=z;generalize b2 a'=w
     revert x y z w;decide
    rcases h2 with h2 | h2 | h2
    ·obtain⟨c,hc⟩:=B0 _ h2.1 h2.2
     rw[hc φ hφ,hc ψ hψ,pow_succ']
     exact(mul_dvd_mul_left 2 (ih c a')).trans (dvd_of_eq (by ring))
    ·obtain⟨c,hc⟩:=B0 _ h2.1 h2.2
     rw[hc φ hφ,hc ψ hψ,pow_succ']
     exact(mul_dvd_mul_left 2 (ih a c)).trans (dvd_of_eq (by ring))
    ·obtain⟨c,hc⟩:=B0 _ h2.1 h2.2
     have e1:=hc φ hφ;have e2:=hc ψ hψ
     rw[ma] at e1 e2
     rw[pow_succ']
     exact(mul_dvd_mul_left 2 (ih c a')).trans (dvd_of_eq (by linear_combination (-ψ a')*e1+φ a'*e2))
  have hne:φE aE≠0:=fun h0=>by rw[h0] at H2;norm_num at H2
  have ev:∀φ∈GG,∀a,(2:ℤ)∣φ a:=by
   intro φ hφ a
   obtain⟨j,a3,h3⟩:=H3 φ hφ a ⟨5*φE aE,mul_ne_zero (by norm_num) hne,φ aE•aE,fun a'=>by
    rw[mz];simp only[AM.smul_apply,sM];rw[H1]
    linear_combination 5*pw _ (fun n=>X φ hφ φE hE n a' aE)⟩
   have h4:5*φ a=j*b aE a+5*b a3 a:=by rw[H1,h3];ring
   have h5:=h aE a;have h6:=h a3 a
   have h7:(2:ℤ)∣5*φ a:=by rw[h4];exact dvd_add (h5.mul_left _) (h6.mul_left _)
   omega
  refine hne (pw _ fun n=>?_)
  have:∀n:ℕ,∀a,(2:ℤ)^n∣φE a:=by
   intro n
   induction n with
   | zero=>intro a;simp
   | succ n ih=>
    intro a
    obtain⟨a',ha'⟩:=H4 a 2 (fun φ hφ=>ev φ hφ a)
    rw[ha' φE hE,pow_succ'];exact mul_dvd_mul_left 2 (ih a')
  exact this n aE
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
variable{ε:MM->MM->Zm 2} {S:Set MM} {G G':Type*} [AG G] [AG G']
lemma EqN.map2 {G'':Type*} {φ ψ:Ls ZZ->G} {φ' ψ':Ls ZZ->G'} (f:G->G'->G'') (h:EqN ε S φ ψ) (h':EqN ε S φ' ψ'):
  EqN ε S (fun l=>f (φ l) (φ' l)) (fun l=>f (ψ l) (ψ' l)):=by
 obtain⟨ρ1,h1,h⟩:=h;obtain⟨ρ2,h2,h'⟩:=h'
 refine⟨min ρ1 ρ2,by positivity,fun ρ hρ=>?_⟩
 obtain⟨r,hr,h⟩:=h ρ hρ;obtain⟨r',hr',h'⟩:=h' ρ hρ
 refine⟨min r r',by positivity,fun z l a1 a2 a3=>?_⟩
 show f _ _=f _ _
 rw[h z l a1 (a2.trans_le (ml _ _)) (a3.mono (ml _ _)),h' z l a1 (a2.trans_le (mr _ _)) (a3.mono (mr _ _))]
lemma EqN.refl (φ:Ls ZZ->G):EqN ε S φ φ:=⟨1,one_pos,fun ρ _=>⟨1,one_pos,fun _ _ _ _ _=>rfl⟩⟩
lemma EqN.symm {φ ψ:Ls ZZ->G} (h:EqN ε S φ ψ):EqN ε S ψ φ:=by
 obtain⟨ρ1,h1,h⟩:=h
 exact⟨ρ1,h1,fun ρ hρ=>by obtain⟨r,hr,h⟩:=h ρ hρ;exact⟨r,hr,fun z l a b c=>(h z l a b c).symm⟩⟩
lemma EqN.trans {φ ψ θ:Ls ZZ->G} (h:EqN ε S φ ψ) (h':EqN ε S ψ θ):EqN ε S φ θ:=by
 obtain⟨ρ1,h1,h⟩:=h;obtain⟨ρ2,h2,h'⟩:=h'
 refine⟨min ρ1 ρ2,by positivity,fun ρ hρ=>?_⟩
 obtain⟨r,hr,h⟩:=h ρ hρ;obtain⟨r',hr',h'⟩:=h' ρ hρ
 exact⟨min r r',by positivity,fun z l a1 a2 a3=>(h z l a1 (a2.trans_le (ml _ _)) (a3.mono (ml _ _))).trans
  (h' z l a1 (a2.trans_le (mr _ _)) (a3.mono (mr _ _)))⟩
lemma EqN.comp {φ ψ:Ls ZZ->G} (h:EqN ε S φ ψ) (f:G->G'):EqN ε S (fun l=>f (φ l)) (fun l=>f (ψ l)):=
 h.map2 (fun a (_:G)=>f a) (EqN.refl (0:Ls ZZ->G))
lemma EqN.add {φ ψ φ' ψ':Ls ZZ->G} (h:EqN ε S φ ψ) (h':EqN ε S φ' ψ'):EqN ε S (φ+φ') (ψ+ψ'):=h.map2 (·+·) h'
lemma EqN.sub {φ ψ φ' ψ':Ls ZZ->G} (h:EqN ε S φ ψ) (h':EqN ε S φ' ψ'):EqN ε S (φ-φ') (ψ-ψ'):=h.map2 (·-·) h'
lemma EqN.zsmul {φ ψ:Ls ZZ->G} (h:EqN ε S φ ψ) (n:ℤ):EqN ε S (n•φ) (n•ψ):=h.comp (fun x=>n•x)
lemma EqN.of_EqL {φ ψ:Ls ZZ->G} (h:EqL ε S φ ψ):EqN ε S φ ψ:=
 ⟨1,one_pos,fun ρ hρ=>by obtain⟨r,hr,h⟩:=h ρ hρ;exact⟨r,hr,fun z l a _ c=>h l ⟨z,a,c⟩⟩⟩
lemma EqN.of_Aw {n:ℕ} {φ:Ls ZZ->G} (h:Aw ε S φ) (hd:Dg n φ):EqN ε S φ 0:=by
 obtain⟨ρ1,h1,h⟩:=h
 refine⟨ρ1,h1,fun ρ _=>⟨ρ1,h1,fun z l _ b c=>?_⟩⟩
 by_cases h0:l=[]
 ·subst h0;exact hd _ (by simp)
 ·exact h z l h0 b c
lemma EqN.dl {φ ψ:Ls ZZ->G} (h:EqN ε S φ ψ):EqN ε S (dl φ) (dl ψ):=by
 obtain⟨ρ1,h1,h⟩:=h
 refine⟨ρ1,h1,fun ρ hρ=>?_⟩
 obtain⟨r,hr,h⟩:=h ρ hρ
 exact⟨r,hr,fun z l a b c=>dl_congr' fun m hm=>h z m a b (c.sub fun w hw=>hm.subset hw)⟩
lemma EqN.cut {n:ℕ} {φ:Ls ZZ->G} (ho:Odd' φ) (hd:Dg n φ) (h:EqN ε S φ 0):∃φ',Co ε S n φ'∧EqL ε S φ φ':=by
 classical
 obtain⟨ρ1,h1,h⟩:=h
 refine⟨fun l=>match l with | []=>0 | w::l=>if infDist w.1 S<ρ1/2 then 0 else φ (w::l),⟨fun l=>?_,fun l hl=>?_,ρ1/4,by positivity,fun z l h0 hz hc=>?_⟩,fun ρ hρ=>?_⟩
 ·cases l with
  | nil=>simp
  | cons w l=>
   show(if infDist w.1 S<ρ1/2 then 0 else φ ((w::l).map (shf 1)))=-(if infDist w.1 S<ρ1/2 then 0 else φ (w::l))
   rw[ho];split_ifs<;>simp
 ·cases l with
  | nil=>rfl
  | cons w l=>simp only[hd _ hl,ite_self]
 ·cases l with
  | nil=>exact absurd rfl h0
  | cons w l=>
   have:=(hc w (by simp)).1
   have h2:=dS_lip S w.1 z.1
   rw[dc] at h2
   show(if infDist w.1 S<ρ1/2 then 0 else φ (w::l))=0
   rw[if_pos (by linarith)]
 ·obtain⟨r,hr,h⟩:=h ρ hρ
  refine⟨min r (ρ1/2),by positivity,fun l ⟨z,hz,hc⟩=>?_⟩
  cases l with
  | nil=>exact hd _ (by simp)
  | cons w l=>
   show φ (w::l)=if infDist w.1 S<ρ1/2 then 0 else φ (w::l)
   split_ifs with hw
   ·have:=(hc w (by simp)).1
    have h2:=dS_lip S z.1 w.1
    have h3:=mr r (ρ1/2)
    exact h z _ hz (by linarith) (hc.mono (ml _ _))
   ·rfl
lemma EqL.of_eq {φ ψ:Ls ZZ->G} (h:φ=ψ):EqL ε S φ ψ:=h▸EqL.refl _
lemma EqN.cutAC {n:ℕ} {φ:Ls ZZ->G} (h:BC ε S n φ) (h':EqN ε S φ 0):∃φ',AC ε S n φ'∧EqL ε S φ φ':=by
 obtain⟨φ',h1,h2⟩:=h'.cut h.odd h.dg
 exact⟨φ',⟨⟨h1.odd,h1.dg,h2.symm.dl.trans h.coc⟩,h1.aw⟩,h2⟩
lemma BC.of_EqL {n:ℕ} {φ φ':Ls ZZ->G} (h:BC ε S n φ) (ho:Odd' φ') (hd:Dg n φ') (h':EqL ε S φ φ'):BC ε S n φ':=
 ⟨ho,hd,h'.symm.dl.trans h.coc⟩
section
variable{G₁ G₂ G₃:Type*} [AG G₁] [AG G₂] [AG G₃] (B:G₁→+G₂→+G₃)
lemma In_of_dl (H:Tw ε S) {n:ℕ} {ψ ν:Ls ZZ->G} (h:EqL ε S ψ (dl ν)) (ha:Aw ε S ψ) (he:Even' ν) (hd:Dg n ν)
  (h2:Aw ε S ν):In ε ψ 0:=(In_dl H he hd h2).congr h.symm (h2.dl hd) ha
lemma cup_In_dl_right' (H:Tw ε S) {p q:ℕ} {φ:Ls ZZ->G₁} {ν:Ls ZZ->G₂} (h1:AC ε S p φ) (ho:Odd' ν) (hd:Dg q ν):
  In ε (cup B p φ (dl ν)) 0:=by
 have h:=In_of_dl H (ψ:=cup B p φ (dl ν)) (ν:=(-1:ℤ)^p•cup B p φ ν) ?_ (cup_aw_left B (q:=q+1) h1.aw h1.dg)
  (fun l=>by simp only[Pi.smul_apply];rw[cup_even B (p:=p) h1.odd ho l]) ((cup_Dg B h1.dg hd).zsmul _)
  ((cup_aw_left B (q:=q) h1.aw h1.dg).zsmul _)
 ·exact h
 ·rw[dl_zsmul',cup_leib B h1.dg hd]
  have e1:EqL ε S (cup B (p+1) (dl φ) ν) 0:=by
   have:=cup_EqL B (p:=p+1) h1.coc (EqL.refl ν);rwa[cup_zero_left] at this
  have e2:=(e1.add (EqL.refl ((-1:ℤ)^p•cup B p φ (dl ν)))).zsmul ((-1:ℤ)^p)
  refine EqL.symm (e2.trans (EqL.of_eq ?_))
  rw[zero_add,smul_smul,<-mul_pow];simp
lemma cup_In_dl_left' (H:Tw ε S) {p q:ℕ} {ν:Ls ZZ->G₁} {ψ:Ls ZZ->G₂} (ho:Odd' ν) (hd:Dg p ν) (h2:AC ε S q ψ):
  In ε (cup B (p+1) (dl ν) ψ) 0:=by
 refine In_of_dl H (ν:=cup B p ν ψ) ?_ (cup_aw_right B (q:=q) h2.aw h2.dg) (cup_even B (p:=p) ho h2.odd) (cup_Dg B hd h2.dg)
  (cup_aw_right B (q:=q) h2.aw h2.dg)
 rw[cup_leib B hd h2.dg]
 have e1:EqL ε S (cup B p ν (dl ψ)) 0:=by
  have:=cup_EqL B (p:=p) (EqL.refl ν) h2.coc;rwa[cup_zero_right] at this
 have:=(EqL.refl (cup B (p+1) (dl ν) ψ)).add (e1.zsmul ((-1:ℤ)^p))
 simpa using this.symm
end
lemma odd_lift (f:G→+G') (hf:Function.Surjective f) {n:ℕ} {Λ:Ls ZZ->G'} (ho:Odd' Λ) (hd:Dg n Λ):
  ∃L:Ls ZZ->G,Odd' L∧Dg n L∧∀l,f (L l)=Λ l:=by
 classical
 let s:G'->G:=fun x=>if x=0 then 0 else(hf x).choose
 have hs:∀x,f (s x)=x:=fun x=>by
  simp only[s];split_ifs with h
  ·rw[h,mZ]
  ·exact(hf x).choose_spec
 have s0:s 0=0:=by simp[s]
 refine⟨fun l=>match l with | []=>0 | w::l=>if w.2=0 then s (Λ (w::l)) else-s (-Λ (w::l)),fun l=>?_,fun l hl=>?_,fun l=>?_⟩
 ·cases l with
  | nil=>simp
  | cons w l=>
   show(if w.2+1=0 then s (Λ ((w::l).map (shf 1))) else-s (-Λ ((w::l).map (shf 1))))=-(if w.2=0 then s (Λ (w::l)) else-s (-Λ (w::l)))
   rw[ho]
   have:w.2=0∧w.2+1≠0∨w.2≠0∧w.2+1=0:=by generalize w.2=a;revert a;decide
   rcases this with⟨h1,h2⟩ | ⟨h1,h2⟩
   ·rw[if_neg h2,if_pos h1,neg_neg]
   ·rw[if_pos h2,if_neg h1,neg_neg]
 ·cases l with
  | nil=>rfl
  | cons w l=>simp only[hd _ hl,neg_zero,s0,ite_self]
 ·cases l with
  | nil=>rw[hd _ (by simp)];exact mZ f
  | cons w l=>
   show f (if w.2=0 then s (Λ (w::l)) else-s (-Λ (w::l)))=_
   split_ifs
   ·exact hs _
   ·rw[map_neg,hs,neg_neg]
def ip (x:ℚ):ℤ:=if x.den=1 then x.num else 0
lemma ip_neg (x:ℚ):ip (-x)=-ip x:=by unfold ip;rw[Rat.neg_den,Rat.neg_num];split_ifs<;>simp
lemma ip_int (n:ℤ):ip (n:ℚ)=n:=by simp[ip]
lemma ip_zero:ip 0=0:=by simp[ip]
lemma Odd'.ip {φ:Ls ZZ->ℚ} (h:Odd' φ):Odd' (fun l=>Mo397765.ip (φ l)):=fun l=>by
 show Mo397765.ip _=-Mo397765.ip _
 rw[h l,ip_neg]
lemma Dg.ip {n:ℕ} {φ:Ls ZZ->ℚ} (h:Dg n φ):Dg n (fun l=>Mo397765.ip (φ l)):=fun l hl=>by
 show Mo397765.ip _=0
 rw[h l hl,ip_zero]
end
def mu1 {X R:Type*} [CommRing R] (φ ψ:Ls X->R):Ls X->R
 | [x0,x1,x2,x3]=>φ [x0,x2,x3]*ψ [x0,x1,x2]-φ [x0,x1,x3]*ψ [x1,x2,x3]
 | _=>0
lemma mu1_len {X R:Type*} [CommRing R] (φ ψ:Ls X->R) (l:Ls X) (h:l.length≠4):mu1 φ ψ l=0:=by
 rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,l⟩⟩⟩⟩⟩<;>first | rfl | simp at h
lemma mu1_dl {X R:Type*} [CommRing R] (φ ψ:Ls X->R) (l:Ls X) (hl:l.length=5)
  (h1:∀m,m.Sublist l->dl φ m=0) (h2:∀m,m.Sublist l->dl ψ m=0):
  dl (mu1 φ ψ) l=ψ (l.take 3)*φ (l.drop 2)-φ (l.take 3)*ψ (l.drop 2):=by
 obtain⟨x0,x1,x2,x3,x4,rfl⟩:∃a b c d e,l=[a,b,c,d,e]:=by
  rcases l with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,l⟩⟩⟩⟩⟩⟩<;>simp at hl
  exact⟨_,_,_,_,_,rfl⟩
 have a1:=h2 [x0,x1,x2,x3] (by simp)
 have a2:=h2 [x1,x2,x3,x4] (by simp)
 have a3:=h1 [x0,x1,x3,x4] (by simp)
 have a4:=h1 [x0,x1,x2,x4] (by simp)
 have a5:=h1 [x0,x2,x3,x4] (by simp)
 simp only[dl_cons,dl_nil,sub_zero] at a1 a2 a3 a4 a5
 simp only[dl_cons,dl_nil,mu1,Ls.take,Ls.drop,sub_zero]
 linear_combination (φ [x0,x3,x4])*a1+(φ [x0,x1,x4])*a2+(ψ [x1,x2,x3])*a3-(ψ [x2,x3,x4])*a4-(ψ [x0,x1,x2])*a5
section
variable{ε:MM->MM->Zm 2} {S:Set MM}
lemma cupZ (p:ℕ) (a a':Ls ZZ->ℤ) (l:Ls ZZ):cup (Bs ℤ) p a a' l=a (l.take (p+1))*a' (l.drop p):=by
 show(a' (l.drop p))•a (l.take (p+1))=_
 rw[sM,mul_comm]
lemma In_symm (H:Tw ε S) {a a':Ls ZZ->ℤ} (h:AC ε S 2 a) (h':AC ε S 2 a') {v:ℤ} (hv:In ε (cup (Bs ℤ) 2 a a') v):
  In ε (cup (Bs ℤ) 2 a' a) v:=by
 have w1:Aw ε S (cup (Bs ℤ) 2 a' a-cup (Bs ℤ) 2 a a'):=
  (cup_aw_left _ (q:=2) h'.aw h'.dg).sub (cup_aw_left _ (q:=2) h.aw h.dg)
 have aw':Aw ε S (mu1 a a'):=by
  obtain⟨ρ,hρ,haw⟩:=h.aw
  refine⟨ρ,hρ,fun z l hl hz hc=>?_⟩
  rcases l with _ | ⟨x0,_ | ⟨x1,_ | ⟨x2,_ | ⟨x3,_ | ⟨x4,l⟩⟩⟩⟩⟩<;>try rfl
  simp only[mu1]
  rw[haw z [x0,x2,x3] (by simp) hz (hc.sub (by simp)),haw z [x0,x1,x3] (by simp) hz (hc.sub (by simp))];ring
 have ev:Even' (mu1 a a'):=fun l=>by
  rcases l with _ | ⟨x0,_ | ⟨x1,_ | ⟨x2,_ | ⟨x3,_ | ⟨x4,l⟩⟩⟩⟩⟩<;>try rfl
  have o1:=h.odd [x0,x2,x3];have o2:=h.odd [x0,x1,x3]
  have o3:=h'.odd [x0,x1,x2];have o4:=h'.odd [x1,x2,x3]
  simp only[Lc,Ls.map_nil] at o1 o2 o3 o4
  simp only[Lc,Ls.map_nil,mu1,o1,o2,o3,o4];ring
 have dg':Dg 3 (mu1 a a'):=fun l hl=>mu1_len _ _ _ hl
 have:=In_of_dl H (ψ:=cup (Bs ℤ) 2 a' a-cup (Bs ℤ) 2 a a') (ν:=mu1 a a') (fun ρ hρ=>by
  obtain⟨r,hr,h1⟩:=h.coc ρ hρ
  obtain⟨r',hr',h2⟩:=h'.coc ρ hρ
  refine⟨min r r',by positivity,fun l hl=>?_⟩
  by_cases hl5:l.length=5
  ·rw[mu1_dl a a' l hl5 (fun m hm=>h1 m ((hl.sub hm.subset).mono le_rfl (ml _ _)))
    (fun m hm=>h2 m ((hl.sub hm.subset).mono le_rfl (mr _ _))),Pi.sub_apply,cupZ,cupZ]
  ·rw[Pi.sub_apply,cup_Dg _ h.dg h'.dg _ hl5,cup_Dg _ h'.dg h.dg _ hl5,dg'.dl _ hl5,sub_zero]) w1 ev dg' aw'
 have:=this.add hv
 simpa using this
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
variable{ε:MM->MM->Zm 2} {S:Set MM}
lemma In_left {G₁ G₂ G₃:Type*} [AG G₁] [AG G₂] [AG G₃] (B:G₁→+G₂→+G₃) {p q:ℕ}
  {g g':Ls ZZ->G₁} {a:Ls ZZ->G₂} (h:EqL ε S g g') (ha:AC ε S q a) {v:G₃} (hv:In ε (cup B p g a) v):
  In ε (cup B p g' a) v:=
 hv.congr (cup_EqL B h (EqL.refl _)) (cup_aw_right B (q:=q) ha.aw ha.dg) (cup_aw_right B (q:=q) ha.aw ha.dg)
lemma In_right {G₁ G₂ G₃:Type*} [AG G₁] [AG G₂] [AG G₃] (B:G₁→+G₂→+G₃) {p q:ℕ}
  {g:Ls ZZ->G₁} {a a':Ls ZZ->G₂} (h:EqL ε S a a') (ha:Aw ε S a) (hd:Dg q a) (ha':Aw ε S a') (hd':Dg q a')
  {v:G₃} (hv:In ε (cup B p g a) v):In ε (cup B p g a') v:=
 hv.congr (cup_EqL B (EqL.refl _) h) (cup_aw_right B (q:=q) ha hd) (cup_aw_right B (q:=q) ha' hd')
def qz:ℚ→+AddCircle (1:ℚ):=QuotientAddGroup.mk' _
lemma qz_surj:Function.Surjective qz:=QuotientAddGroup.mk'_surjective _
lemma qz_int (n:ℤ):qz (n:ℚ)=0:=(AddCircle.coe_eq_zero_iff (1:ℚ) (x:=(n:ℚ))).mpr ⟨n,by simp⟩
lemma qz_ip {x:ℚ} (h:qz x=0):(ip x:ℚ)=x:=by
 obtain⟨n,hn⟩:=(AddCircle.coe_eq_zero_iff (1:ℚ) (x:=x)).mp h
 rw[<-hn];simp[ip_int]
lemma dl_cast (φ:Ls ZZ->ℤ):dl (fun l=>(φ l:ℚ))=fun l=>((dl φ l:ℤ):ℚ):=dl_hom' (Int.castAddHom ℚ) φ
lemma BOCK {lam e:Ls ZZ->ℤ} (l1:Odd' lam) (l2:Dg 1 lam) (hle:EqN ε S (dl lam) ((5:ℤ)•e))
  {L:Ls ZZ->ℚ} (o:Odd' L) (d:Dg 1 L) {E0:Ls ZZ->ℤ} (h:EqN ε S (dl L) (fun l=>(E0 l:ℚ))) {k:ℤ}
  {F:Ls ZZ->AddCircle (1:ℚ)} (oF:Odd' F) (dF:Dg 0 F)
  (hF:EqN ε S (fun l=>qz (L l)) (fun l=>qz ((k:ℚ)*lam l/5)+dl F l)):
  ∃ν:Ls ZZ->ℤ,Odd' ν∧Dg 1 ν∧EqN ε S E0 (k•e+dl ν):=by
 obtain⟨Ft,o1,d1,hFt⟩:=odd_lift qz qz_surj oF dF
 set X:Ls ZZ->ℚ:=L-(fun l=>(k:ℚ)*lam l/5)-dl Ft with hX
 have oX:Odd' X:=(o.sub (fun l=>by rw[l1 l];push_cast;ring)).sub o1.dl
 have dX:Dg 1 X:=(d.sub (fun l hl=>by rw[l2 l hl];simp)).sub d1.dl
 have h1:EqN ε S (fun l=>qz (X l)) 0:=by
  have e1:(fun l=>qz (X l))=(fun l=>qz (L l))-(fun l=>qz ((k:ℚ)*lam l/5)+dl F l):=by
   have e2:dl F=fun l=>qz (dl Ft l):=by rw[<-dl_hom' qz Ft];congr 1;funext l;exact(hFt l).symm
   funext l
   simp only[hX,e2,Pi.sub_apply,ms];abel
  rw[e1];have:=hF.sub (EqN.refl (fun l=>qz ((k:ℚ)*lam l/5)+dl F l));rwa[sub_self] at this
 have h2:EqN ε S (fun l=>((ip (X l):ℤ):ℚ)) X:=by
  obtain⟨ρ1,a,h1⟩:=h1
  exact⟨ρ1,a,fun ρ hρ=>by obtain⟨r,hr,h⟩:=h1 ρ hρ;exact⟨r,hr,fun z l a b c=>qz_ip (h z l a b c)⟩⟩
 refine⟨fun l=>ip (X l),oX.ip,dX.ip,?_⟩
 have h3:=h2.dl
 rw[dl_cast] at h3
 have e3:dl X=dl L-fun l=>(k:ℚ)/5*((dl lam l:ℤ):ℚ):=by
  rw[hX,dl_sub',dl_sub',dl_dl',sub_zero]
  congr 1
  have:=dl_hom' (((AM.mulLeft ((k:ℚ)/5))).comp (Int.castAddHom ℚ)) lam
  refine Eq.trans ?_ this
  congr 1;funext l;show _=(k:ℚ)/5*(lam l:ℚ);ring
 rw[e3] at h3
 have h4:=h3.trans (h.sub (hle.comp fun n:ℤ=>(k:ℚ)/5*(n:ℚ)))
 obtain⟨ρ1,a,h4⟩:=h4
 refine⟨ρ1,a,fun ρ hρ=>?_⟩
 obtain⟨r,hr,h4⟩:=h4 ρ hρ
 refine⟨r,hr,fun z l a b c=>?_⟩
 have h5:=h4 z l a b c
 simp only[Pi.sub_apply,Pi.smul_apply,sM,Int.cast_mul] at h5
 simp only[Pi.add_apply,Pi.smul_apply,sM]
 have h6:((dl (fun l=>ip (X l)) l:ℤ):ℚ)=((E0 l-k*e l:ℤ):ℚ):=by
  rw[h5];push_cast;ring
 have:=Int.cast_injective h6
 rw[this];ring
lemma BE (H:Tw ε S) (HP:Push ε S) {lam e:Ls ZZ->ℤ} (l1:Odd' lam) (l2:Dg 1 lam) (e1:Odd' e) (e2:Dg 2 e)
  (hle:EqN ε S (dl lam) ((5:ℤ)•e))
  (LT:∀Λ:Ls ZZ->AddCircle (1:ℚ),Odd' Λ->Dg 1 Λ->EqN ε S (dl Λ) 0->∃k:ℤ,∃F:Ls ZZ->AddCircle (1:ℚ),
   Odd' F∧Dg 0 F∧EqN ε S Λ (fun l=>qz ((k:ℚ)*lam l/5)+dl F l)):
  ∃E:Ls ZZ->ℤ,BC ε S 2 E∧∃k:ℤ,¬(5:ℤ)∣k∧∃ν:Ls ZZ->ℤ,Odd' ν∧Dg 1 ν∧EqN ε S E (k•e+dl ν):=by
 have h0:EqN ε S (dl e) 0:=by
  have:=hle.dl.symm
  rw[dl_dl',dl_zsmul'] at this
  obtain⟨ρ1,a,h⟩:=this
  exact⟨ρ1,a,fun ρ hρ=>by
   obtain⟨r,hr,h⟩:=h ρ hρ
   exact⟨r,hr,fun z l a b c=>by
    have:=h z l a b c;simp only[Pi.smul_apply,sM,Pi.zero_apply] at this ⊢;omega⟩⟩
 obtain⟨θ,hθ,hθ'⟩:=EqN.cutAC (BC.of_dl e1 e2) h0
 by_cases hall:∀g:Ls ZZ->AddCircle (1:ℚ),BC ε S 1 g->∀v,In ε (cup (Bs _) 1 g θ) v->v=0
 ·obtain⟨ν0,h1,h2⟩:=D3 H HP (n:=2) (p:=1) rfl le_rfl hθ hall
  refine⟨e-ν0,⟨e1.sub h1.odd,e2.sub h1.dg,?_⟩,1,by norm_num,0,Odd'.zero,Dg.zero,?_⟩
  ·rw[dl_sub'];have:=(hθ'.trans h2).sub (EqL.refl (dl ν0));rwa[sub_self] at this
  ·have:=(EqN.refl (ε:=ε) (S:=S) e).sub (EqN.of_Aw h1.aw h1.dg)
   rw[dl_zero',one_smul,add_zero];rwa[sub_zero] at this
 ·push Not at hall
  obtain⟨g,hg,v,hv,hv0⟩:=hall
  obtain⟨k,F,oF,dF,hF⟩:=LT g hg.odd hg.dg (EqN.of_EqL hg.coc)
  have hk:¬(5:ℤ)∣k:=by
   rintro⟨k',rfl⟩
   apply hv0
   have a1:EqN ε S (g-dl F) 0:=by
    have:=hF.sub (EqN.refl (dl F))
    refine this.trans (EqN.of_EqL (EqL.of_eq (funext fun l=>?_)))
    simp only[Pi.sub_apply,add_sub_cancel_right,Pi.zero_apply]
    rw[show((5*k':ℤ):ℚ)*lam l/5=((k'*lam l:ℤ):ℚ) by push_cast;ring];exact qz_int _
   obtain⟨Λ',b1,b2⟩:=EqN.cutAC (hg.sub (BC.of_dl oF dF)) a1
   have b3:=cup_In_dl_right' (Bs _) H b1 e1 e2
   have b4:In ε (cup (Bs _) 1 Λ' θ) 0:=by
    refine b3.congr (cup_EqL _ (EqL.refl _) hθ') (cup_aw_left _ (q:=3) b1.aw b1.dg) (cup_aw_left _ (q:=3) b1.aw b1.dg)
   have b5:=In_left _ b2.symm hθ b4
   rw[cup_sub_left] at b5
   have b6:=hv.sub (cup_In_dl_left' (Bs _) H oF dF hθ)
   have:=b6.unique b5
   simpa using this
  obtain⟨L,oL,dL,hL⟩:=odd_lift qz qz_surj hg.odd hg.dg
  have hL':(fun l=>qz (L l))=g:=funext hL
  have c1:EqL ε S (dl L) (fun l=>((ip (dl L l):ℤ):ℚ)):=fun ρ hρ=>by
   obtain⟨r,hr,h⟩:=hg.coc ρ hρ
   refine⟨r,hr,fun l hl=>(qz_ip ?_).symm⟩
   have:=h l hl
   rw[<-hL',dl_hom'] at this;exact this
  obtain⟨ν,b1,b2,b3⟩:=BOCK l1 l2 hle oL dL (EqN.of_EqL c1) oF dF (by rw[hL'];exact hF)
  refine⟨_,⟨oL.dl.ip,dL.dl.ip,?_⟩,k,hk,ν,b1,b2,b3⟩
  have c2:=c1.dl
  rw[dl_dl',dl_cast] at c2
  intro ρ hρ
  obtain⟨r,hr,h⟩:=c2 ρ hρ
  exact⟨r,hr,fun l hl=>Int.cast_injective (α:=ℚ) (by have:=h l hl;simp only[Pi.zero_apply] at this ⊢;rw[<-this];simp)⟩
noncomputable def itg (ε:MM->MM->Zm 2) (g a:Ls ZZ->ℤ):ℤ:=by
 classical exact if h:∃v,In ε (cup (Bs ℤ) 2 g a) v then h.choose else 0
lemma itg_eq {g a:Ls ZZ->ℤ} {v:ℤ} (h:In ε (cup (Bs ℤ) 2 g a) v):itg ε g a=v:=by
 classical
 unfold itg
 have h':∃v,In ε (cup (Bs ℤ) 2 g a) v:=⟨v,h⟩
 rw[dif_pos h'];exact h'.choose_spec.unique h
lemma itg_spec (H:Tw ε S) {g a:Ls ZZ->ℤ} (h:BC ε S 2 g) (h':AC ε S 2 a):In ε (cup (Bs ℤ) 2 g a) (itg ε g a):=by
 obtain⟨v,hv⟩:=cup_In_exists (Bs ℤ) H h h'
 rwa[itg_eq hv]
def ACs (ε:MM->MM->Zm 2) (S:Set MM):AS (Ls ZZ->ℤ) where
 carrier:={a | AC ε S 2 a}
 add_mem' h h':=h.add h'
 zero_mem':=AC.zero
 neg_mem' h:=by have:=h.zsmul (-1);simpa using this
noncomputable def itgH (H:Tw ε S) (g:Ls ZZ->ℤ) (hg:BC ε S 2 g):ACs ε S→+ℤ:=
 AM.mk' (fun a=>itg ε g a) fun a a'=>itg_eq (by
  have:=(itg_spec H hg a.2).add (itg_spec H hg a'.2)
  rw[<-cup_add_right] at this;exact this)
noncomputable def itgB (H:Tw ε S):ACs ε S→+ACs ε S→+ℤ:=
 AM.mk' (fun a=>itgH H a.1 (AC.toBC a.2)) fun a a'=>by
  ext c
  refine itg_eq ?_
  have:=(itg_spec H (AC.toBC a.2) c.2).add (itg_spec H (AC.toBC a'.2) c.2)
  rw[<-cup_add_left] at this;exact this
lemma cast_cup (p:ℕ) (x y:Ls ZZ->ℤ):(fun l=>((cup (Bs ℤ) p x y l:ℤ):Zm 5))=
  cup (AM.mul:Zm 5→+Zm 5→+Zm 5) p (fun l=>(x l:Zm 5)) (fun l=>(y l:Zm 5)):=by
 funext l;rw[cupZ];push_cast;rfl
lemma cast_dl (x:Ls ZZ->ℤ):dl (fun l=>(x l:Zm 5))=fun l=>((dl x l:ℤ):Zm 5):=dl_hom' (Int.castAddHom (Zm 5)) x
lemma SELF5 (H:Tw ε S) {lam e:Ls ZZ->ℤ} (l1:Odd' lam) (l2:Dg 1 lam) (e1:Odd' e) (e2:Dg 2 e)
  (hle:EqN ε S (dl lam) ((5:ℤ)•e))
  {J:Ls ZZ->Zm 5} (J1:Aw ε S J) (J2:EqL ε S J (fun l=>((dl (cup (Bs ℤ) 2 e lam) l:ℤ):Zm 5))) {c:Zm 5} (J3:In ε J c)
  {E a ν:Ls ZZ->ℤ} (hE:BC ε S 2 E) {k:ℤ} (n1:Odd' ν) (n2:Dg 1 ν) (hEn:EqN ε S E (k•e+dl ν))
  (ha:AC ε S 2 a) (haE:EqL ε S ((5:ℤ)•E-k•dl lam-(5:ℤ)•dl ν) a) {t:ℤ} (ht:In ε (cup (Bs ℤ) 2 E a) t):
  (t:Zm 5)=-k^2*c:=by
 set m:Zm 5→+Zm 5→+Zm 5:=AM.mul with hm
 let C:(Ls ZZ->ℤ)->(Ls ZZ->Zm 5):=fun x l=>(x l:Zm 5)
 have Ca:∀x y,C (x+y)=C x+C y:=fun x y=>funext fun l=>by simp[C]
 have Cs:∀x y,C (x-y)=C x-C y:=fun x y=>funext fun l=>by simp[C]
 have Cz:∀(n:ℤ) x,C (n•x)=n•C x:=fun n x=>funext fun l=>by simp[C]
 have Cd:∀x,C (dl x)=dl (C x):=fun x=>(cast_dl x).symm
 have Cc:∀p x y,C (cup (Bs ℤ) p x y)=cup m p (C x) (C y):=fun p x y=>cast_cup p x y
 have C5:∀x:Ls ZZ->Zm 5,(5:ℤ)•x=0:=fun x=>funext fun l=>by
  simp only[Pi.smul_apply,zsmul_eq_mul,Pi.zero_apply];rw[show((5:ℤ):Zm 5)=0 by decide,zero_mul]
 have oC:∀{x},Odd' x->Odd' (C x):=fun h=>h.hom (Int.castAddHom (Zm 5))
 have dC:∀{n x},Dg n x->Dg n (C x):=fun h=>h.hom (Int.castAddHom (Zm 5))
 have a1:EqN ε S (dl (C lam)) 0:=by
  have:=hle.comp (Int.cast:ℤ->Zm 5)
  rw[show(fun l=>((((5:ℤ)•e) l:ℤ):Zm 5))=0 from(Cz 5 e).trans (C5 _)] at this
  rw[<-Cd];exact this
 obtain⟨Dl,d1,d2⟩:=EqN.cut (oC l1).dl (dC l2).dl a1
 have a2:EqN ε S (E-k•e-dl ν) 0:=by
  have:=hEn.sub (EqN.refl (k•e+dl ν));rw[sub_self] at this
  rw[sub_sub];exact this
 obtain⟨R',r1,r2⟩:=EqN.cut ((hE.odd.sub (e1.zsmul k)).sub n1.dl) ((hE.dg.sub (e2.zsmul k)).sub n2.dl) a2
 have a3:In ε (-k•(k•J+dl (cup m 1 (C ν) Dl)+dl (cup m 2 (C R') (C lam)))) (-k•(k•c+0+0)):=by
  refine In.zsmul (((J3.zsmul k).add ?_).add ?_) _
  ·exact In_dl H (cup_even m (oC n1) d1.odd) (cup_Dg m (dC n2) d1.dg) (cup_aw_right m (q:=2) d1.aw d1.dg)
  ·exact In_dl H (cup_even m (oC r1.odd) (oC l1)) (cup_Dg m (dC r1.dg) (dC l2))
    (cup_aw_left m (q:=1) (r1.aw.hom (Int.castAddHom (Zm 5))) (dC r1.dg))
 have a4:In ε (cup m 2 (C E) (C a)) (t:Zm 5):=by
  have:=ht.hom (Int.castAddHom (Zm 5))
  rw[<-Cc];exact this
 have a5:EqL ε S (cup m 2 (C E) (C a)) (-k•(k•J+dl (cup m 1 (C ν) Dl)+dl (cup m 2 (C R') (C lam)))):=by
  have b1:EqL ε S (C a) (-k•dl (C lam)):=by
   have:=haE.symm.comp (Int.cast:ℤ->Zm 5)
   refine this.trans (EqL.of_eq ?_)
   show C _=_
   rw[Cs,Cs,Cz,Cz,Cz,C5,C5,Cd,zero_sub,sub_zero,neg_smul]
  refine(cup_EqL m (EqL.refl _) b1).trans ?_
  rw[cup_zsmul_right]
  refine EqL.zsmul ?_ _
  have b2:cup m 2 (C E) (dl (C lam))=dl (cup m 2 (C E) (C lam))-cup m 3 (dl (C E)) (C lam):=by
   rw[cup_leib m (dC hE.dg) (dC l2)];simp
  have b3:EqL ε S (cup m 3 (dl (C E)) (C lam)) 0:=by
   have h1:=hE.coc.comp (Int.cast:ℤ->Zm 5)
   have h2:EqL ε S (dl (C E)) 0:=by
    rw[<-Cd];refine h1.trans (EqL.of_eq (funext fun l=>by simp))
   have:=cup_EqL m (p:=3) h2 (EqL.refl (C lam));rwa[cup_zero_left] at this
  have b4:cup m 2 (C E) (C lam)=k•cup m 2 (C e) (C lam)+cup m 2 (dl (C ν)) (C lam)+cup m 2 (C (E-k•e-dl ν)) (C lam):=by
   rw[<-cup_zsmul_left,<-cup_add_left,<-cup_add_left,Cs,Cs,Cz,Cd];congr 1;abel
  have b5:dl (cup m 2 (dl (C ν)) (C lam))=dl (cup m 1 (C ν) (dl (C lam))):=by
   have:=congrArg dl (cup_leib m (p:=1) (dC n2) (dC l2))
   rw[dl_dl',pow_one,neg_smul,one_smul,<-sub_eq_add_neg,dl_sub'] at this
   exact(sub_eq_zero.mp this.symm)
  rw[b2,b4,dl_add',dl_add',b5,dl_zsmul']
  have c1:EqL ε S (dl (cup m 2 (C e) (C lam))) J:=by
   refine EqL.symm (J2.trans (EqL.of_eq ?_))
   show C (dl _)=_
   rw[Cd,Cc]
  have c2:EqL ε S (dl (cup m 1 (C ν) (dl (C lam)))) (dl (cup m 1 (C ν) Dl)):=(cup_EqL m (EqL.refl _) d2).dl
  have c3:EqL ε S (dl (cup m 2 (C (E-k•e-dl ν)) (C lam))) (dl (cup m 2 (C R') (C lam))):=
   (cup_EqL m (r2.comp (Int.cast:ℤ->Zm 5)) (EqL.refl _)).dl
  have:=(((c1.zsmul k).add c2).add c3).sub b3
  rwa[sub_zero] at this
 have a6:=a4.congr a5 (cup_aw_right m (q:=2) (ha.aw.hom (Int.castAddHom (Zm 5))) (dC ha.dg)) ?_
 ·rw[a6.unique a3];simp only[zsmul_eq_mul,add_zero,Int.cast_neg];ring
 ·refine Aw.zsmul (((J1.zsmul k).add ?_).add ?_) _
  ·exact(cup_aw_right m (q:=2) d1.aw d1.dg).dl (cup_Dg m (dC n2) d1.dg)
  ·exact(cup_aw_left m (q:=1) (r1.aw.hom (Int.castAddHom (Zm 5))) (dC r1.dg)).dl (cup_Dg m (dC r1.dg) (dC l2))
lemma FINAL (H:Tw ε S) (HP:Push ε S) {lam e:Ls ZZ->ℤ} (l1:Odd' lam) (l2:Dg 1 lam) (e1:Odd' e) (e2:Dg 2 e)
  (hle:EqN ε S (dl lam) ((5:ℤ)•e))
  (LT:∀Λ:Ls ZZ->AddCircle (1:ℚ),Odd' Λ->Dg 1 Λ->EqN ε S (dl Λ) 0->∃k:ℤ,∃F:Ls ZZ->AddCircle (1:ℚ),
   Odd' F∧Dg 0 F∧EqN ε S Λ (fun l=>qz ((k:ℚ)*lam l/5)+dl F l))
  {J:Ls ZZ->Zm 5} (J1:Aw ε S J) (J2:EqL ε S J (fun l=>((dl (cup (Bs ℤ) 2 e lam) l:ℤ):Zm 5))) {c:Zm 5}
  (J3:In ε J c) (J4:c^2=1)
  {b1 b2:(Ls ZZ->ℤ)->Zm 2} (B1:∀x y,AC ε S 2 x->AC ε S 2 y->b1 (x+y)=b1 x+b1 y)
  (B2:∀x y,AC ε S 2 x->AC ε S 2 y->b2 (x+y)=b2 x+b2 y)
  (Bb:∀x y,AC ε S 2 x->AC ε S 2 y->∀v,In ε (cup (Bs ℤ) 2 x y) v->(v:Zm 2)=b1 x*b2 y+b2 x*b1 y)
  (B0:∀a,AC ε S 2 a->b1 a=0->b2 a=0->∃a':Ls ZZ->ℤ,AC ε S 2 a'∧Cob ε S 1 (a-(2:ℤ)•a')):False:=by
 obtain⟨E,hE,k,hk,ν,n1,n2,hEn⟩:=BE H HP l1 l2 e1 e2 hle LT
 have h0:EqN ε S ((5:ℤ)•E-k•dl lam-(5:ℤ)•dl ν) 0:=by
  have:=((hEn.zsmul 5).sub (hle.zsmul k)).sub (EqN.refl ((5:ℤ)•dl ν))
  refine this.trans (EqN.of_EqL (EqL.of_eq ?_))
  rw[smul_add,smul_comm k (5:ℤ) e];abel
 obtain⟨aE,hA,hA'⟩:=EqN.cutAC (((hE.zsmul 5).sub ((BC.of_dl l1 l2).zsmul k)).sub ((BC.of_dl n1 n2).zsmul 5)) h0
 have cz:∀{g x:Ls ZZ->ℤ},BC ε S 2 g->AC ε S 2 x->Cob ε S 1 x->itg ε g x=0:=by
  rintro g x hg hx ⟨ν',h1,h2⟩
  exact itg_eq (In_right _ h2.symm (h1.aw.dl h1.dg) h1.dg.dl hx.aw hx.dg (cup_In_dl_right (Bs ℤ) H hg h1))
 have im:∀{g x y:Ls ZZ->ℤ} (_:BC ε S 2 g) (_:AC ε S 2 x) (_:AC ε S 2 y) (n:ℤ) (n':ℤ),
   itg ε g (n•x-n'•y)=n*itg ε g x-n'*itg ε g y:=by
  intro g x y hg hx hy n n'
  refine itg_eq ?_
  rw[cup_sub_right,cup_zsmul_right,cup_zsmul_right]
  exact((itg_spec H hg hx).zsmul n).sub ((itg_spec H hg hy).zsmul n')
 have hA2:∀a,AC ε S 2 a->itg ε aE a=5*itg ε E a:=by
  intro a ha
  refine itg_eq ?_
  refine In_left _ hA' ha ?_
  rw[cup_sub_left,cup_sub_left,cup_zsmul_left,cup_zsmul_left,cup_zsmul_left]
  have:=(((itg_spec H hE ha).zsmul 5).sub ((cup_In_dl_left' (Bs ℤ) H l1 l2 ha).zsmul k)).sub ((cup_In_dl_left' (Bs ℤ) H n1 n2 ha).zsmul 5)
  simpa using this
 let GG:Set (ACs ε S→+ℤ):={φ | ∃g,BC ε S 2 g∧∀a:ACs ε S,φ a=itg ε g a.1}
 refine ARITH2 (b:=itgB H) (GG:=GG) (φE:=itgH H E hE) (aE:=⟨aE,hA⟩) (b1:=fun a=>b1 a.1) (b2:=fun a=>b2 a.1) ?_ ⟨E,hE,fun _=>rfl⟩ ?_ ?_ ?_ ?_
  (fun x y=>B1 _ _ x.2 y.2) (fun x y=>B2 _ _ x.2 y.2) (fun x y=>Bb _ _ x.2 y.2 _ (itg_spec H (AC.toBC x.2) y.2)) ?_ ?_
 ·intro x y
  exact itg_eq (In_symm H y.2 x.2 (itg_spec H (AC.toBC y.2) x.2))
 ·intro a;exact hA2 a.1 a.2
 ·have h1:=SELF5 H l1 l2 e1 e2 hle J1 J2 J3 hE n1 n2 hEn hA hA' (itg_spec H hE hA)
  show(5:ℤ)∣(itg ε E aE)^2-1
  rw[show(5:ℤ)=((5:ℕ):ℤ) by rfl,<-Zm.intCast_zmod_eq_zero_iff_dvd]
  have h2:(k:Zm 5)≠0:=fun h=>hk ((Zm.intCast_zmod_eq_zero_iff_dvd k 5).mp h)
  have h3:(k:Zm 5)^4=1:=by revert h2;generalize (k:Zm 5)=x;revert x;decide
  push_cast
  rw[h1];linear_combination (k:Zm 5)^4*J4+h3
 ·rintro φ ⟨g,hg,hφ⟩ a ⟨Δ,hΔ,a0,h1⟩
  obtain⟨g2,hg2,⟨v,v1,v2⟩,M,hM,μ,m1,m2,hμ⟩:=REF H HP hg a.2 hΔ a0.2 (fun a' ha'=>by
   have:=((itg_spec H hg ha').zsmul Δ).sub (itg_spec H (AC.toBC a0.2) ha')
   rw[cup_sub_left,cup_zsmul_left]
   have h2:Δ•itg ε g a'-itg ε a0.1 a'=0:=by
    have h3:=h1 ⟨a',ha'⟩
    rw[hφ] at h3
    rw[sM];exact sub_eq_zero.mpr h3
   rwa[h2] at this)
  have hM':(M:ℚ)≠0:=by exact_mod_cast hM
  let L:Ls ZZ->ℚ:=fun l=>(M:ℚ)⁻¹*(μ l:ℚ)
  have oL:Odd' L:=m1.hom ((AM.mulLeft ((M:ℚ)⁻¹)).comp (Int.castAddHom ℚ))
  have dL:Dg 1 L:=m2.hom ((AM.mulLeft ((M:ℚ)⁻¹)).comp (Int.castAddHom ℚ))
  have hL:EqN ε S (dl L) (fun l=>(g2 l:ℚ)):=by
   have h2:=(hμ.comp (fun n:ℤ=>(M:ℚ)⁻¹*(n:ℚ))).symm
   have h3:dl L=fun l=>(M:ℚ)⁻¹*((dl μ l:ℤ):ℚ):=dl_hom' ((AM.mulLeft ((M:ℚ)⁻¹)).comp (Int.castAddHom ℚ)) μ
   rw[h3]
   refine h2.trans (EqN.of_EqL (EqL.of_eq (funext fun l=>?_)))
   simp only[Pi.smul_apply,sM,Int.cast_mul];field_simp
  have hΛ:EqN ε S (dl (fun l=>qz (L l))) 0:=by
   rw[dl_hom']
   refine(hL.comp qz).trans (EqN.of_EqL (EqL.of_eq (funext fun l=>qz_int _)))
  obtain⟨k2,F,oF,dF,hF⟩:=LT _ (oL.hom qz) (dL.hom qz) hΛ
  obtain⟨ν2,o1,o2,o3⟩:=BOCK l1 l2 hle oL dL hL oF dF hF
  obtain⟨k',m',hkm⟩:∃k' m':ℤ,k'*k+m'*5=1:=by
   have:IsCoprime k 5:=((Int.prime_iff_natAbs_prime.mpr (by norm_num:Nat.Prime (Int.natAbs 5))).coprime_iff_not_dvd.mpr hk).symm
   exact this
  set j:=k2*k' with hj
  set w:=ν2-j•ν+(k2*m')•lam with hw
  have ow:Odd' w:=(o1.sub (n1.zsmul j)).add (l1.zsmul _)
  have dw:Dg 1 w:=(o2.sub (n2.zsmul j)).add (l2.zsmul _)
  have hX:EqN ε S (g2-j•E-dl w) 0:=by
   have:=(o3.sub (hEn.zsmul j)).sub (((EqN.refl (dl ν2)).sub ((EqN.refl (dl ν)).zsmul j)).add (hle.zsmul (k2*m')))
   rw[hw,dl_add',dl_sub',dl_zsmul',dl_zsmul']
   refine this.trans (EqN.of_EqL (EqL.of_eq (funext fun l=>?_)))
   simp only[Pi.sub_apply,Pi.add_apply,Pi.smul_apply,sM,Pi.zero_apply]
   linear_combination (-k2*e l)*hkm
  obtain⟨a3,h3,h3'⟩:=EqN.cutAC ((hg2.sub (hE.zsmul j)).sub (BC.of_dl ow dw)) hX
  refine⟨j,⟨a3,h3⟩,?_⟩
  rw[hφ]
  have h4:=In_left _ h3'.symm a.2 (itg_spec H h3.toBC a.2)
  rw[cup_sub_left,cup_sub_left,cup_zsmul_left] at h4
  have h5:=(v2.sub ((itg_spec H hE a.2).zsmul j)).sub (cup_In_dl_left' (Bs ℤ) H ow dw a.2)
  have h6:=h5.unique h4
  rw[itg_eq v1]
  show v=j*itg ε E a.1+itg ε a3 a.1
  simp only[sM] at h6;linarith
 ·intro a q hq
  obtain⟨N,hN,a',ha',hc⟩:=D1 H HP (n:=1) (p:=2) rfl (by norm_num) a.2 q (fun g hg v hv=>by
   have:=hq (itgH H g hg) ⟨g,hg,fun _=>rfl⟩
   have h1:itg ε g a.1=v:=itg_eq hv
   rw[<-h1];exact this)
  refine⟨⟨a',ha'⟩,?_⟩
  rintro φ ⟨g,hg,hφ⟩
  rw[hφ,hφ]
  have h1:=cz hg ((AC.zsmul a.2 N).sub (ha'.zsmul (N*q))) hc
  rw[im hg a.2 ha'] at h1
  exact mul_left_cancel₀ hN (by linear_combination h1)
 ·intro a h1 h2
  obtain⟨a',ha',hc⟩:=B0 a.1 a.2 h1 h2
  refine⟨⟨a',ha'⟩,?_⟩
  rintro φ ⟨g,hg,hφ⟩
  rw[hφ,hφ]
  have h1:=im hg a.2 ha' 1 2
  rw[one_smul,cz hg (AC.sub a.2 (ha'.zsmul 2)) hc] at h1
  show itg ε g a.1=2*itg ε g a'
  linarith
 ·intro a;exact⟨a.1,AC.toBC a.2,fun _=>rfl⟩
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section ann
variable{X:Type} [Ts X] {G:Type} [AG G]
def LB (m:X->X->G) (f:X->G) (U:Set X):Prop:=∀y∈U,∃W∈𝓝 y,∀p∈W,∀q∈W,m p q=f q-f p
def LC (m:X->X->G) (U:Set X):Prop:=∀y∈U,∃W∈𝓝 y,Good m W
structure Ann (U:Set X) {E:Type} [Ts E] (q:E->X) (T:E->E):Prop where
 nh:∀c,Filter.map q (𝓝 c)=𝓝 (q c)
 mem:∀c,q c∈U
 sur:∀y∈U,∃c,q c=y
 Tc:Ct T
 qT:∀c,q (T c)=q c
 fib:∀c c',q c=q c'->∃n:ℕ,c'=T^[n] c∨c=T^[n] c'
 conn:IsPreconnected (univ:Set E)
 sc:∀(G:Type) [AG G] (m:E->E->G),Coc1 m->Cob1 m
variable{U:Set X} {E:Type} [Ts E] {q:E->X} {T:E->E}
lemma Ann.cont (h:Ann U q T):Ct q:=continuous_iff_continuousAt.mpr fun c=>(h.nh c).le
lemma Ann.inv (h:Ann U q T) {A:Type*} {f:E->A} (hf:∀c,f (T c)=f c) {c c':E} (hc:q c=q c'):f c=f c':=by
 have it:∀n c,f (T^[n] c)=f c:=fun n=>by
  induction n with
  | zero=>intro c;rfl
  | succ n ih=>intro c;rw[Function.iterate_succ_apply,ih,hf]
 obtain⟨n,h1 | h1⟩:=h.fib c c' hc
 ·rw[h1,it]
 ·rw[h1,it]
lemma Ann.shift (h:Ann U q T) {g:E->G} {m:E->E->G} (hg:∀c,∃N∈𝓝 c,∀a∈N,∀b∈N,m a b=g b-g a) (e:ℤ)
  (hm:∀a b,m (T a) (T b)=e•m a b):∃κ,∀c,g (T c)=e•g c+κ:=by
 by_cases hE:Nonempty E
 ·obtain⟨c0⟩:=hE
  refine⟨g (T c0)-e•g c0,fun c=>?_⟩
  have:=const_of_loc h.conn (g:=fun c=>g (T c)-e•g c) (fun y _=>by
   obtain⟨N,hN,h1⟩:=hg y
   obtain⟨N',hN',h2⟩:=hg (T y)
   refine⟨N∩T ⁻¹' N',iM hN (h.Tc.continuousAt hN'),fun a ha=>?_⟩
   have a1:=h1 y (mn hN) a ha.1.1
   have a2:=h2 (T y) (mn hN') (T a) ha.1.2
   rw[hm,a1,smul_sub] at a2
   rw[sub_eq_sub_iff_sub_eq_sub,<-a2]) c trivial c0 trivial
  rw[<-this];abel
 ·exact⟨0,fun c=>(hE ⟨c⟩).elim⟩
lemma Ann.pull (h:Ann U q T) {m:X->X->G} (hm:LC m U):Coc1 (fun a b=>m (q a) (q b)):=fun c=>by
 obtain⟨W,hW,hg⟩:=hm (q c) (h.mem c)
 exact⟨q ⁻¹' W,h.cont.continuousAt hW,fun a ha b hb d hd=>hg _ ha _ hb _ hd⟩
lemma Ann.prim (h:Ann U q T) {m:X->X->G} (hm:LC m U):
  ∃g:E->G,∃κ:G,(∀c,∃N∈𝓝 c,∀a∈N,∀b∈N,m (q a) (q b)=g b-g a)∧∀c,g (T c)=g c+κ:=by
 obtain⟨g,hg⟩:=h.sc G _ (h.pull hm)
 obtain⟨κ,hκ⟩:=h.shift (e:=1) hg (fun a b=>by simp only[h.qT,one_smul])
 exact⟨g,κ,hg,fun c=>by rw[hκ,one_smul]⟩
lemma Ann.desc (h:Ann U q T) {A:Type*} [Inhabited A] {g:E->A} (hT:∀c,g (T c)=g c):∃f:X->A,∀c,f (q c)=g c:=by
 classical
 refine⟨fun x=>if hx:∃c,q c=x then g hx.choose else default,fun c=>?_⟩
 have hx:∃c',q c'=q c:=⟨c,rfl⟩
 simp only[dif_pos hx]
 exact h.inv hT hx.choose_spec
lemma Ann.push (h:Ann U q T) {P:X->X->Prop} (hP:∀c,∃N∈𝓝 c,∀a∈N,∀b∈N,P (q a) (q b)):
  ∀y∈U,∃W∈𝓝 y,∀a∈W,∀b∈W,P a b:=by
 intro y hy
 obtain⟨c,rfl⟩:=h.sur y hy
 obtain⟨N,hN,h1⟩:=hP c
 refine⟨q '' N,by rw[<-h.nh c];exact image_mem_map hN,?_⟩
 rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
 exact h1 a ha b hb
lemma Ann.desc' (h:Ann U q T) {m:X->X->G} {g:E->G} (hg:∀c,∃N∈𝓝 c,∀a∈N,∀b∈N,m (q a) (q b)=g b-g a)
  (hT:∀c,g (T c)=g c):∃f:X->G,LB m f U∧∀c,f (q c)=g c:=by
 haveI:Inhabited G:=⟨0⟩
 obtain⟨f,hf⟩:=h.desc hT
 exact⟨f,h.push (P:=fun a b=>m a b=f b-f a) fun c=>by simpa only[hf] using hg c,hf⟩
abbrev EE (c c1:ℝ) (P:ℂ->ℂ->Prop):Type:={q:ℂ× ℂ//q.1.re<c∧‖q.2‖<c1∧P (ce q.1) q.2}
noncomputable def Tt {c c1:ℝ} {P:ℂ->ℂ->Prop} (e:EE c c1 P):EE c c1 P:=
 ⟨(e.1.1+2*rp*ci,e.1.2),by simpa using e.2.1,e.2.2.1,by
  show P (ce (e.1.1+2*rp*ci)) e.1.2
  rw[Cx.exp_periodic];exact e.2.2.2⟩
lemma Tt_it {c c1:ℝ} {P:ℂ->ℂ->Prop} (n:ℕ) (e:EE c c1 P):(Tt^[n] e).1=(e.1.1+n*(2*rp*ci),e.1.2):=by
 induction n with
 | zero=>simp
 | succ n ih=>
  rw[Function.iterate_succ_apply'];show((Tt^[n] e).1.1+_,(Tt^[n] e).1.2)=_
  rw[ih];push_cast;ext1<;>simp only[];ring
lemma ANNof (Φ:OH X (ℂ× ℂ)) {c c1:ℝ} {P:ℂ->ℂ->Prop} (hc1:0<c1)
  (hT:∀a b,a≠0->‖a‖<Real.exp c->‖b‖<c1->P a b->(a,b)∈Φ.target) (hP:IsOpen {p:ℂ× ℂ | p.1≠0∧P p.1 p.2})
  (h0:∀a,a≠0->P a 0) (hs:∀a b (t:ℝ),0<=t->t<=1->P a b->P a (t*b)):
  Ann {x | x∈Φ.source∧(Φ x).1≠0∧‖(Φ x).1‖<Real.exp c∧‖(Φ x).2‖<c1∧P (Φ x).1 (Φ x).2}
   (fun e:EE c c1 P=>Φ.symm (ce e.1.1,e.1.2)) Tt:=by
 have tg:∀e:EE c c1 P,(ce e.1.1,e.1.2)∈Φ.target:=fun e=>
  hT _ _ (Cx.exp_ne_zero _) (by rw[Cx.norm_exp];exact Real.exp_lt_exp.mpr e.2.1) e.2.2.1 e.2.2.2
 have op:IsOpen {q:ℂ× ℂ | q.1.re<c∧‖q.2‖<c1∧P (ce q.1) q.2}:=by
  have h1:IsOpen {q:ℂ× ℂ | q.1.re<c}:=isOpen_lt (by fun_prop) cK
  have h2:IsOpen {q:ℂ× ℂ | ‖q.2‖<c1}:=isOpen_lt (by fun_prop) cK
  have h3:=hP.preimage (f:=fun q:ℂ× ℂ=>(ce q.1,q.2)) (by fun_prop)
  convert h1.inter (h2.inter h3) using 1
  ext q;simp[Cx.exp_ne_zero]
 let cl:ℝ->ℝ:=fun x=>max 0 (min 1 x)
 have cl0:∀x,0<=cl x:=fun x=>le_max_left _ _
 have cl1:∀x,cl x<=1:=fun x=>max_le zero_le_one (ml _ _)
 let H:EE c c1 P× ℝ->EE c c1 P:=fun p=>⟨(((c-1:ℝ):ℂ)+(cl (2*p.2):ℝ)*(p.1.1.1-((c-1:ℝ):ℂ)),(cl (2*p.2-1):ℝ)*p.1.1.2),by
  refine⟨?_,?_,?_⟩
  ·have h1:=p.1.2.1
   have h2:=cl0 (2*p.2);have h3:=cl1 (2*p.2)
   simp only[Cx.add_re,Cx.ofReal_re,Cx.re_ofReal_mul,Cx.sub_re]
   have h4:cl (2*p.2)*(p.1.1.1.re-c)<=0:=mul_nonpos_of_nonneg_of_nonpos h2 (by linarith)
   rcases h3.lt_or_eq with h5 | h5
   ·nlinarith
   ·rw[h5];linarith
  ·have h1:=p.1.2.2.1
   have h2:=cl0 (2*p.2-1);have h3:=cl1 (2*p.2-1)
   rw[norm_mul,Cx.norm_real,Real.norm_of_nonneg h2]
   have:=nN p.1.1.2
   nlinarith
  ·by_cases ht:p.2<=1/2
   ·have:cl (2*p.2-1)=0:=max_eq_left ((mr _ _).trans (by linarith))
    simp only[this,Cx.ofReal_zero,zero_mul];exact h0 _ (Cx.exp_ne_zero _)
   ·have:cl (2*p.2)=1:=by
     show max 0 (min 1 (2*p.2))=1
     rw[min_eq_left (by linarith)];norm_num
    simp only[this,Cx.ofReal_one,one_mul,add_sub_cancel]
    exact hs _ _ _ (cl0 _) (cl1 _) p.1.2.2.2⟩
 have Hc:Ct H:=by
  refine Ct.subtype_mk ?_ _
  simp only[cl];fun_prop
 let z0:EE c c1 P:=⟨(((c-1:ℝ):ℂ),0),by simp,by simpa using hc1,h0 _ (Cx.exp_ne_zero _)⟩
 have H1:∀z,H (z,1)=z:=fun z=>by
  apply St.ext
  have a1:cl (2*1)=1:=by norm_num[cl]
  have a2:cl (2*1-1)=1:=by norm_num[cl]
  simp only[H,a1,a2];ext1<;>simp
 have H0:∀z,H (z,0)=z0:=fun z=>by
  apply St.ext
  have a1:cl (2*0)=0:=by norm_num[cl]
  have a2:cl (2*0-1)=0:=by norm_num[cl]
  simp only[H,a1,a2,z0];ext1<;>simp
 refine⟨fun e=>?_,fun e=>?_,fun y hy=>?_,?_,fun e=>?_,fun e e' h=>?_,?_,fun G _ m hm=>cob_of_contract hm Hc H1 z0 H0⟩
 ·have h1:Filter.map (St.val:EE c c1 P->ℂ× ℂ) (𝓝 e)=𝓝 e.1:=op.isOpenEmbedding_subtypeVal.map_nhds_eq e
  have h2:Filter.map (Prod.map ce id) (𝓝 (e.1.1,e.1.2))=𝓝 (ce e.1.1,e.1.2):=by
   rw[nhds_prod_eq,nhds_prod_eq]
   show Filter.map (fun p:ℂ× ℂ=>(ce p.1,id p.2)) _=_
   rw[<-Filter.prod_map_map_eq,Filter.map_id]
   rw[(Cx.hasStrictDerivAt_exp e.1.1).map_nhds_eq (Cx.exp_ne_zero _)]
  have h3:=Φ.symm.map_nhds_eq (x:=(ce e.1.1,e.1.2)) (tg e)
  rw[<-h3,<-h2,<-Prod.mk.eta (p:=e.1),Filter.map_map] at*
  rw[<-h1,Filter.map_map];rfl
 ·have:=tg e
  refine⟨Φ.map_target this,?_⟩
  simp only[Φ.right_inv this]
  exact⟨Cx.exp_ne_zero _,by rw[Cx.norm_exp];exact Real.exp_lt_exp.mpr e.2.1,e.2.2⟩
 ·obtain⟨h1,h2,h3,h4,h5⟩:=hy
  refine⟨⟨(Cx.log (Φ y).1,(Φ y).2),?_,h4,by simp only[Cx.exp_log h2];exact h5⟩,?_⟩
  ·rw[Cx.log_re,<-Real.log_exp c];exact Real.log_lt_log (norm_pos_iff.mpr h2) h3
  ·simp only[Cx.exp_log h2,Prod.mk.eta];exact Φ.left_inv h1
 ·unfold Tt;fun_prop
 ·simp only[Tt];rw[Cx.exp_periodic]
 ·have h1:=Φ.symm.injOn (tg e) (tg e') h
  simp only[Prod.mk.injEq] at h1
  obtain⟨n,hn⟩:=Cx.exp_eq_exp_iff_exists_int.mp h1.1
  rcases Int.eq_nat_or_neg n with⟨k,rfl | rfl⟩
  ·refine⟨k,Or.inr (St.ext ?_)⟩
   rw[Tt_it];ext1
   ·simpa using hn
   ·exact h1.2
  ·refine⟨k,Or.inl (St.ext ?_)⟩
   rw[Tt_it];ext1
   ·simp only;rw[hn];push_cast;ring
   ·exact h1.2.symm
 ·refine isPreconnected_of_forall z0 fun z _=>⟨range fun t=>H (z,t),subset_univ _,⟨0,H0 z⟩,⟨1,H1 z⟩,?_⟩
  exact isPreconnected_range (Hc.comp (by fun_prop))
end ann
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
variable{G:Type} [AG G]
def PR {X E:Type} [Ts E] (m:X->X->G) (q:E->X) (g:E->G) (c:E):Prop:=
 ∃N∈𝓝 c,∀a∈N,∀b∈N,m (q a) (q b)=g b-g a
lemma pathEq {X E1 E2 Z:Type} [Ts E1] [Ts E2] [Ts Z] [PreconnectedSpace Z] {m:X->X->G} {q1:E1->X} {q2:E2->X} {g1:E1->G} {g2:E2->G}
  {c1:Z->E1} {c2:Z->E2} (h1:Ct c1) (h2:Ct c2) (hq:∀θ,q1 (c1 θ)=q2 (c2 θ))
  (p1:∀θ,PR m q1 g1 (c1 θ)) (p2:∀θ,PR m q2 g2 (c2 θ)) (z z':Z):g1 (c1 z)-g1 (c1 z')=g2 (c2 z)-g2 (c2 z'):=by
 have:=const_of_loc isPreconnected_univ (g:=fun θ=>g1 (c1 θ)-g2 (c2 θ)) (fun y _=>by
  obtain⟨N,hN,a1⟩:=p1 y
  obtain⟨N',hN',a2⟩:=p2 y
  refine⟨c1 ⁻¹' N∩c2 ⁻¹' N',iM (h1.continuousAt hN) (h2.continuousAt hN'),fun a ha=>?_⟩
  have b1:=a1 _ (mn hN) _ ha.1.1
  have b2:=a2 _ (mn hN') _ ha.1.2
  rw[hq,hq,b2] at b1
  show g1 (c1 a)-g2 (c2 a)=g1 (c1 y)-g2 (c2 y)
  rw[sub_eq_sub_iff_sub_eq_sub,<-b1]) z trivial z' trivial
 rw[sub_eq_sub_iff_sub_eq_sub];exact this
variable{ε:MM->MM->Zm 2} {U:Set MM} {E:Type} [Ts E] {q:E->MM} {T:E->E}
def LCt (ε:MM->MM->Zm 2) (Λ:Ls ZZ->G) (U:Set MM):Prop:=∀y∈U,∃W∈𝓝 y,Good ε W∧∀p0∈W,∀p1∈W,∀p2∈W,∀s,
 Λ [(p0,s),(p1,s+ε p0 p1)]+Λ [(p1,s+ε p0 p1),(p2,s+ε p0 p2)]=Λ [(p0,s),(p2,s+ε p0 p2)]
def LBt (ε:MM->MM->Zm 2) (Λ:Ls ZZ->G) (F:ZZ->G) (U:Set MM):Prop:=∀y∈U,∃W∈𝓝 y,∀p∈W,∀q∈W,∀s,
 Λ [(p,s),(q,s+ε p q)]=F (q,s+ε p q)-F (p,s)
def OddF (F:ZZ->G):Prop:=∀p s,F (p,s+1)=-F (p,s)
lemma OddF.chi {F:ZZ->G} (h:OddF F) (p:MM) (s t:Zm 2):F (p,s)=chi (s+t)•F (p,t):=by
 rcases(show s=t∨s=t+1 by revert s t;decide) with rfl | rfl
 ·rw[z2_self];simp[Mo397765.chi]
 ·rw[h,show t+1+t=1 by revert t;decide];simp[Mo397765.chi]
lemma Odd'.two {Λ:Ls ZZ->G} (h:Odd' Λ) (p q:MM) (s t e:Zm 2):Λ [(p,s),(q,s+e)]=Mo397765.chi (s+t)•Λ [(p,t),(q,t+e)]:=by
 rw[<-h.shf]
 simp only[Lc,Ls.map_nil,Mo397765.shf]
 congr 1
 simp only[Ls.cons.injEq,Prod.mk.injEq,true_and,and_true]
 constructor<;>(revert s t e;decide)
lemma LCt.sub {Λ Λ':Ls ZZ->G} (h:LCt ε Λ U) (h':LCt ε Λ' U):LCt ε (Λ-Λ') U:=fun y hy=>by
 obtain⟨W,hW,g,h⟩:=h y hy;obtain⟨W',hW',-,h'⟩:=h' y hy
 refine⟨W∩W',iM hW hW',g.mono inter_subset_left,fun p0 h0 p1 h1 p2 h2 s=>?_⟩
 simp only[Pi.sub_apply]
 rw[<-h p0 h0.1 p1 h1.1 p2 h2.1 s,<-h' p0 h0.2 p1 h1.2 p2 h2.2 s];abel
lemma LCt.mono {Λ:Ls ZZ->G} {V:Set MM} (h:LCt ε Λ U) (hV:V⊆U):LCt ε Λ V:=fun y hy=>h y (hV hy)
lemma Ann.tw1 (hG:∀x:G,∃y,(2:ℤ)•y=x) (h:Ann U q T) {σ:E->Zm 2} (hσ:∀c,PR ε q σ c) (hT:∀c,σ (T c)=σ c+1) {Λ:Ls ZZ->G} (ho:Odd' Λ)
  (hc:LCt ε Λ U):∃F:ZZ->G,OddF F∧LBt ε Λ F U:=by
 classical
 haveI:Inhabited G:=⟨0⟩
 let m:E->E->G:=fun a b=>Λ [(q a,σ a),(q b,σ b)]
 have hm:Coc1 m:=fun c=>by
  obtain⟨W,hW,hg,h1⟩:=hc (q c) (h.mem c)
  obtain⟨N,hN,h2⟩:=hσ c
  refine⟨N∩q ⁻¹' W,iM hN (h.cont.continuousAt hW),fun a ha b hb d hd=>?_⟩
  have:=h1 _ ha.2 _ hb.2 _ hd.2 (σ a)
  rw[h2 a ha.1 b hb.1,h2 a ha.1 d hd.1,add_sub_cancel,add_sub_cancel] at this
  exact this
 obtain⟨g,hg⟩:=h.sc G m hm
 have mT:∀a b,m (T a) (T b)=(-1:ℤ)•m a b:=fun a b=>by
  simp only[m,h.qT,hT];rw[neg_smul,one_smul];exact ho [(q a,σ a),(q b,σ b)]
 obtain⟨κ,hκ⟩:=h.shift hg _ mT
 obtain⟨d,hd⟩:=hG κ
 obtain⟨f,hf⟩:=h.desc (A:=Zm 2->G) (g:=fun c s=>chi (s+σ c)•(g c-d)) (fun c=>funext fun s=>by
  rw[hT,hκ,<-add_assoc,chi_add]
  have:chi 1=-1:=by simp[chi]
  rw[this,mul_neg_one,neg_smul,<-smul_neg];congr 1
  rw[neg_smul,one_smul,<-hd,two_smul];abel)
 refine⟨fun w=>if w.1∈U then f w.1 w.2 else 0,fun p s=>?_,?_⟩
 ·simp only[]
  split_ifs with hp
  ·obtain⟨c,rfl⟩:=h.sur p hp
   have:chi 1=-1:=by simp[chi]
   rw[hf];simp only[];rw[add_right_comm,chi_add,this,mul_neg_one,neg_smul]
  ·simp
 ·refine h.push (P:=fun a b=>∀s,Λ [(a,s),(b,s+ε a b)]=(if b∈U then f b (s+ε a b) else 0)-(if a∈U then f a s else 0)) fun c=>?_
  obtain⟨N,hN,h1⟩:=hg c
  obtain⟨N',hN',h2⟩:=hσ c
  refine⟨N∩N',iM hN hN',fun a ha b hb s=>?_⟩
  rw[if_pos (h.mem a),if_pos (h.mem b),hf,hf]
  simp only[]
  have e1:=h2 a ha.2 b hb.2
  have e2:s+ε (q a) (q b)+σ b=s+σ a:=by rw[e1];generalize σ a=x;generalize σ b=y;revert s x y;decide
  rw[ho.two _ _ s (σ a),e2,<-smul_sub];congr 1
  have:=h1 a ha.1 b hb.1
  simp only[m] at this
  rw[e1,add_sub_cancel,this];abel
def unt (Λ:Ls ZZ->G) (σ:MM->Zm 2) (p q:MM):G:=Λ [(p,σ p),(q,σ q)]
lemma unt_LC {Λ:Ls ZZ->G} {σ:MM->Zm 2} (hσ:LB ε σ U) (hc:LCt ε Λ U):LC (unt Λ σ) U:=fun y hy=>by
 obtain⟨W,hW,hg,h1⟩:=hc y hy
 obtain⟨N,hN,h2⟩:=hσ y hy
 refine⟨N∩W,iM hN hW,fun a ha b hb d hd=>?_⟩
 have:=h1 _ ha.2 _ hb.2 _ hd.2 (σ a)
 rw[h2 a ha.1 b hb.1,h2 a ha.1 d hd.1,add_sub_cancel,add_sub_cancel] at this
 exact this
lemma unt_LB {Λ:Ls ZZ->G} {σ:MM->Zm 2} (hσ:LB ε σ U) (ho:Odd' Λ) {f:MM->G} (hf:LB (unt Λ σ) f U):
  LBt ε Λ (fun w=>chi (w.2+σ w.1)•f w.1) U:=fun y hy=>by
 obtain⟨W,hW,h1⟩:=hf y hy
 obtain⟨N,hN,h2⟩:=hσ y hy
 refine⟨N∩W,iM hN hW,fun a ha b hb s=>?_⟩
 have e1:=h2 a ha.1 b hb.1
 have e2:s+ε a b+σ b=s+σ a:=by rw[e1];generalize σ a=x;generalize σ b=y;revert s x y;decide
 have:=h1 a ha.2 b hb.2
 unfold unt at this
 rw[ho.two _ _ s (σ a)];simp only[];rw[e2,<-smul_sub,<-this,e1,add_sub_cancel]
lemma unt_odd {σ:MM->Zm 2} {f:MM->G}:OddF (fun w:ZZ=>chi (w.2+σ w.1)•f w.1):=fun p s=>by
 have:chi 1=-1:=by simp[chi]
 simp only[];rw[add_right_comm,chi_add,this,mul_neg_one,neg_smul]
lemma LBt.unt {Λ:Ls ZZ->G} {σ:MM->Zm 2} (hσ:LB ε σ U) {F:ZZ->G} (hF:LBt ε Λ F U):LB (unt Λ σ) (fun p=>F (p,σ p)) U:=fun y hy=>by
 obtain⟨W,hW,h1⟩:=hF y hy
 obtain⟨N,hN,h2⟩:=hσ y hy
 refine⟨N∩W,iM hN hW,fun a ha b hb=>?_⟩
 have:=h1 a ha.2 b hb.2 (σ a)
 rw[h2 a ha.1 b hb.1,add_sub_cancel] at this;exact this
lemma LTO {U1 U2:Set MM} (o1:IsOpen U1) (o2:IsOpen U2) (hU:IsPreconnected (U1∩U2)) {Λ:Ls ZZ->G} (ho:Odd' Λ) {σ:MM->Zm 2}
  (hσ:LB ε σ U1) {f1:MM->G} (h1:LB (unt Λ σ) f1 U1) {F2:ZZ->G} (oF:OddF F2) (h2:LBt ε Λ F2 U2):
  ∃F:ZZ->G,OddF F∧LBt ε Λ F (U1∪U2):=by
 classical
 have h3:=LBt.unt (fun y hy=>hσ y hy.1) (fun y hy=>h2 y hy.2:LBt ε Λ F2 (U1∩U2))
 have hd:∃d,∀p∈U1∩U2,f1 p-F2 (p,σ p)=d:=by
  by_cases hne:(U1∩U2).Nonempty
  ·obtain⟨p0,hp0⟩:=hne
   refine⟨_,fun p hp=>const_of_loc hU (g:=fun p=>f1 p-F2 (p,σ p)) (fun y hy=>?_) p hp p0 hp0⟩
   obtain⟨W,hW,a1⟩:=h1 y hy.1
   obtain⟨W',hW',a2⟩:=h3 y hy
   refine⟨W∩W',iM hW hW',fun a ha=>?_⟩
   have b1:=a1 y (mn hW) a ha.1.1
   have b2:=a2 y (mn hW') a ha.1.2
   show f1 a-F2 (a,σ a)=f1 y-F2 (y,σ y)
   rw[sub_eq_sub_iff_sub_eq_sub,<-b1,<-b2]
  ·exact⟨0,fun p hp=>(hne ⟨p,hp⟩).elim⟩
 obtain⟨d,hd⟩:=hd
 let F1:ZZ->G:=fun w=>chi (w.2+σ w.1)•(f1 w.1-d)
 have h1':LB (unt Λ σ) (fun p=>f1 p-d) U1:=fun y hy=>by
  obtain⟨W,hW,a1⟩:=h1 y hy
  exact⟨W,hW,fun a ha b hb=>by show _=(f1 b-d)-(f1 a-d);rw[a1 a ha b hb];abel⟩
 have e1:=unt_LB hσ ho h1'
 have e12:∀w:ZZ,w.1∈U1->w.1∈U2->F1 w=F2 w:=fun w a b=>by
  show chi (w.2+σ w.1)•(f1 w.1-d)=_
  rw[<-hd w.1 ⟨a,b⟩,sub_sub_cancel];exact(oF.chi w.1 w.2 (σ w.1)).symm
 refine⟨fun w=>if w.1∈U1 then F1 w else F2 w,fun p s=>?_,fun y hy=>?_⟩
 ·simp only[];split_ifs
  ·exact unt_odd (σ:=σ) (f:=fun p=>f1 p-d) p s
  ·exact oF p s
 ·rcases hy with hy | hy
  ·obtain⟨W,hW,a1⟩:=e1 y hy
   refine⟨W∩U1,iM hW (o1.mem_nhds hy),fun a ha b hb s=>?_⟩
   simp only[if_pos ha.2,if_pos hb.2];exact a1 a ha.1 b hb.1 s
  ·obtain⟨W,hW,a1⟩:=h2 y hy
   have:∀w:ZZ,w.1∈U2->(if w.1∈U1 then F1 w else F2 w)=F2 w:=fun w hw=>by
    split_ifs with h
    ·exact e12 w h hw
    ·rfl
   refine⟨W∩U2,iM hW (o2.mem_nhds hy),fun a ha b hb s=>?_⟩
   simp only[]
   rw[this (b,_) hb.2,this (a,s) ha.2];exact a1 a ha.1 b hb.1 s
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
def PP (n k:ℕ) (a b:ℂ):Prop:=∀r:ℝ,1<=r->a≠0->b^n≠r*a^k
lemma PP_open (n k:ℕ):IsOpen {p:ℂ× ℂ | p.1≠0∧PP n k p.1 p.2}:=by
 have h1:ContinuousOn (fun p:ℂ× ℂ=>p.2^n/p.1^k) {p | p.1≠0}:=by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp=>pn _ hp
 have h2:IsClosed ((fun x:ℝ=>(x:ℂ)) '' Ici 1):=Cx.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_Ici
 have h3:=h1.isOpen_inter_preimage (isOpen_ne_fun continuous_fst cK) h2.isOpen_compl
 convert h3 using 1
 ext p
 simp only[mem_setOf_eq,mem_inter_iff,mem_preimage,mem_compl_iff,mem_image,mem_Ici,not_exists,not_and,PP]
 refine and_congr_right fun hp=>forall_congr' fun r=>forall_congr' fun _=>?_
 rw[eq_div_iff (pn _ hp)]
 exact⟨fun h h'=>h hp h'.symm,fun h _ h'=>h h'.symm⟩
lemma PP_zero {n k:ℕ} (hn:n≠0) (a:ℂ) (ha:a≠0):PP n k a 0:=fun r hr _ h=>by
 rw[zero_pow hn] at h
 have:(r:ℂ)≠0:=by exact_mod_cast (by linarith:r≠0)
 exact mul_ne_zero this (pn _ ha) h.symm
lemma PP_scale {n k:ℕ} (hn:n≠0) (a b:ℂ) (t:ℝ) (h0:0<=t) (h1:t<=1) (h:PP n k a b):PP n k a (t*b):=fun r hr ha e=>by
 rcases h0.eq_or_lt with rfl | h0
 ·rw[Cx.ofReal_zero,zero_mul] at e;exact PP_zero hn a ha r hr ha e
 ·have h2:t^n<=1:=pow_le_one₀ h0.le h1
  have h3:0<t^n:=by positivity
  refine h (r/t^n) ((one_le_div h3).mpr (h2.trans hr)) ha ?_
  have h4:((t:ℂ)^n)≠0:=pn _ (by exact_mod_cast h0.ne')
  rw[mul_pow] at e
  push_cast
  rw[div_mul_eq_mul_div,eq_div_iff h4,<-e];ring
variable(Φ:OH MM (ℂ× ℂ))
def Big:Prop:=∀a b:ℂ,‖a‖<1->‖b‖<1->(a,b)∈Φ.target
def Wa:Set MM:={x | x∈Φ.source∧(Φ x).1≠0∧‖(Φ x).1‖<Real.exp 0∧‖(Φ x).2‖<1∧PP 5 4 (Φ x).1 (Φ x).2}
def Wb:Set MM:={x | x∈Φ.source∧(Φ x).2≠0∧‖(Φ x).2‖<Real.exp 0∧‖(Φ x).1‖<1∧PP 4 5 (Φ x).2 (Φ x).1}
noncomputable def Sa (e:EE 0 1 (PP 5 4)):MM:=Φ.symm (ce e.1.1,e.1.2)
noncomputable def Sb (e:EE 0 1 (PP 4 5)):MM:=Φ.symm (e.1.2,ce e.1.1)
variable{Φ}
lemma ann_a (hB:Big Φ):Ann (Wa Φ) (Sa Φ) Tt:=
 ANNof Φ one_pos (fun a b _ h1 h2 _=>hB a b (by simpa using h1) h2) (PP_open 5 4) (PP_zero (by norm_num)) (PP_scale (by norm_num))
lemma Ann.congr {X E:Type} [Ts X] [Ts E] {U U':Set X} {q:E->X} {T:E->E} (h:Ann U q T) (e:U=U'):Ann U' q T:=e▸h
lemma ann_b (hB:Big Φ):Ann (Wb Φ) (Sb Φ) Tt:=by
 have:=ANNof (Φ.trans (Homeomorph.prodComm ℂ ℂ).toOpenPartialHomeomorph) one_pos (c:=0) (P:=PP 4 5) (fun a b _ h1 h2 _=>by
  simp only[OH.trans_target,Homeomorph.toOpenPartialHomeomorph_target]
  exact⟨trivial,hB b a h2 (by simpa using h1)⟩) (PP_open 4 5) (PP_zero (by norm_num)) (PP_scale (by norm_num))
 exact this.congr (by ext x;simp[Wb])
lemma op_a (hB:Big Φ):IsOpen (Wa Φ):=by
 rw[isOpen_iff_mem_nhds];intro y hy
 obtain⟨c,rfl⟩:=(ann_a hB).sur y hy
 rw[<-(ann_a hB).nh c];exact mem_map.mpr (Filter.univ_mem' (ann_a hB).mem)
lemma op_b (hB:Big Φ):IsOpen (Wb Φ):=by
 rw[isOpen_iff_mem_nhds];intro y hy
 obtain⟨c,rfl⟩:=(ann_b hB).sur y hy
 rw[<-(ann_b hB).nh c];exact mem_map.mpr (Filter.univ_mem' (ann_b hB).mem)
lemma Wab (hB:Big Φ) (x:MM):x∈Wa Φ∪Wb Φ↔x∈Φ.source∧‖(Φ x).1‖<1∧‖(Φ x).2‖<1∧(Φ x).1^4≠(Φ x).2^5:=by
 constructor
 ·rintro(⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4,h5⟩)
  ·exact⟨h1,by simpa using h3,h4,fun h=>h5 1 le_rfl h2 (by simp[h])⟩
  ·exact⟨h1,h4,by simpa using h3,fun h=>h5 1 le_rfl h2 (by simp[h])⟩
 ·rintro⟨h1,h2,h3,h4⟩
  by_cases hx:(Φ x).1=0
  ·have hy:(Φ x).2≠0:=fun h=>h4 (by simp[h,hx])
   exact Or.inr ⟨h1,hy,by simpa using h3,h2,by rw[hx];exact PP_zero (by norm_num) _ hy⟩
  ·by_cases hP:PP 5 4 (Φ x).1 (Φ x).2
   ·exact Or.inl ⟨h1,hx,by simpa using h2,h3,hP⟩
   ·unfold PP at hP;push Not at hP
    obtain⟨r,hr,-,e⟩:=hP
    have hr0:(r:ℂ)≠0:=by exact_mod_cast (by linarith:r≠0)
    have hy:(Φ x).2≠0:=fun h=>by
     rw[h,zero_pow (by norm_num)] at e;exact mul_ne_zero hr0 (pn _ hx) e.symm
    refine Or.inr ⟨h1,hy,by simpa using h3,h2,fun r' hr' _ e'=>?_⟩
    rw[e,<-mul_assoc] at e'
    have h5:=pn 4 hx
    have h6:(r'*r:ℂ)=1:=mul_right_cancel₀ h5 (by rw[one_mul];exact e'.symm)
    have h7:r'*r=1:=by exact_mod_cast h6
    have h8:r=1:=by nlinarith
    exact h4 (by rw[e,h8];simp)
lemma expR {B:ℂ} {r:ℝ} (hr:0<r) (h:ce B=r):∃n:ℤ,B=Real.log r+n*(2*rp*ci):=by
 apply Cx.exp_eq_exp_iff_exists_int.mp
 rw[h,<-Cx.ofReal_exp,Real.exp_log hr]
lemma ja_mem {A B:ℂ} (h1:(B+5*A).re<0) (h2:(B+4*A).re<0) (h3:∀r:ℝ,1<=r->ce B≠r):
  (B+5*A).re<0∧‖ce (B+4*A)‖<1∧PP 5 4 (ce (B+5*A)) (ce (B+4*A)):=by
 refine⟨h1,by rw[Cx.norm_exp];exact(Real.exp_lt_exp.mpr h2).trans_eq Real.exp_zero,fun r hr _ e=>h3 r hr ?_⟩
 rw[<-Cx.exp_nat_mul,<-Cx.exp_nat_mul] at e
 have:ce B*ce (4*B+20*A)=r*ce (4*B+20*A):=by
  rw[<-Cx.exp_add];convert e using 2<;>[skip;congr 1]<;>push_cast<;>ring
 exact mul_right_cancel₀ (Cx.exp_ne_zero _) this
lemma jb_mem {A B:ℂ} (h1:(B+5*A).re<0) (h2:(B+4*A).re<0) (h3:∀r:ℝ,1<=r->r*ce B≠1):
  (B+4*A).re<0∧‖ce (B+5*A)‖<1∧PP 4 5 (ce (B+4*A)) (ce (B+5*A)):=by
 refine⟨h2,by rw[Cx.norm_exp];exact(Real.exp_lt_exp.mpr h1).trans_eq Real.exp_zero,fun r hr _ e=>h3 r hr ?_⟩
 rw[<-Cx.exp_nat_mul,<-Cx.exp_nat_mul] at e
 have:(r*ce B)*ce (4*B+20*A)=1*ce (4*B+20*A):=by
  rw[mul_assoc,<-Cx.exp_add,one_mul];symm;convert e using 2<;>[skip;congr 1]<;>push_cast<;>ring
 exact mul_right_cancel₀ (Cx.exp_ne_zero _) this
abbrev CX:Type:={q:ℂ× ℂ//(q.2+5*q.1).re<0∧(q.2+4*q.1).re<0∧0<q.2.im∧q.2.im<2*rp}
lemma im_lt {B:ℂ} (h0:0<B.im) (h1:B.im<2*rp) {r:ℝ} (hr:0<r):ce B≠r:=fun h=>by
 obtain⟨n,rfl⟩:=expR hr h
 have:(Real.log r+n*(2*rp*ci):ℂ).im=n*(2*rp):=by simp
 rw[this] at h0 h1
 have hp:=Real.pi_pos
 have a1:(0:ℝ)<n:=by by_contra h;push Not at h;nlinarith
 have a2:(n:ℝ)<1:=by by_contra h;push Not at h;nlinarith
 have a1':0<n:=by exact_mod_cast a1
 have a2':n<1:=by exact_mod_cast a2
 omega
lemma CX.a3 (q:CX):∀r:ℝ,1<=r->ce q.1.2≠r:=fun r hr=>im_lt q.2.2.2.1 q.2.2.2.2 (by linarith)
lemma CX.b3 (q:CX):∀r:ℝ,1<=r->r*ce q.1.2≠1:=fun r hr h=>by
 have h0:0<r:=by linarith
 refine im_lt q.2.2.2.1 q.2.2.2.2 (inv_pos.mpr h0) ?_
 push_cast;exact eq_inv_of_mul_eq_one_right h
noncomputable def ja (q:CX):EE 0 1 (PP 5 4):=⟨(q.1.2+5*q.1.1,ce (q.1.2+4*q.1.1)),ja_mem q.2.1 q.2.2.1 q.a3⟩
noncomputable def jb (q:CX):EE 0 1 (PP 4 5):=⟨(q.1.2+4*q.1.1,ce (q.1.2+5*q.1.1)),jb_mem q.2.1 q.2.2.1 q.b3⟩
lemma ja_cont:Ct ja:=by unfold ja;fun_prop
lemma jb_cont:Ct jb:=by unfold jb;fun_prop
instance:PreconnectedSpace CX:=by
 apply St.preconnectedSpace
 apply Convex.isPreconnected
 have L:∀f:ℂ× ℂ->ℝ,IsLinearMap ℝ f->∀r,Convex ℝ {q | f q<r}:=fun f hf r=>convex_halfSpace_lt hf r
 have h1:=L (fun q=>(q.2+5*q.1).re) ⟨fun x y=>by simp;ring,fun c x=>by simp;ring⟩ 0
 have h2:=L (fun q=>(q.2+4*q.1).re) ⟨fun x y=>by simp;ring,fun c x=>by simp;ring⟩ 0
 have h3:=L (fun q=>-q.2.im) ⟨fun x y=>by simp;ring,fun c x=>by simp⟩ 0
 have h4:=L (fun q=>q.2.im) ⟨fun x y=>by simp,fun c x=>by simp⟩ (2*rp)
 have h5:=h1.inter (h2.inter (h3.inter h4))
 have e:∀s:Set (ℂ× ℂ),(∀q,q∈s↔(q.2+5*q.1).re<0∧(q.2+4*q.1).re<0∧0<q.2.im∧q.2.im<2*rp)->Convex ℝ s:=fun s hs=>by
  convert h5 using 1
  ext q;rw[hs];simp only[mem_inter_iff,mem_setOf_eq,neg_lt_zero]
 exact e _ fun q=>Iff.rfl
lemma Wi (hB:Big Φ):Wa Φ∩Wb Φ=range (fun q:CX=>Sa Φ (ja q)):=by
 ext x;constructor
 ·rintro⟨⟨h1,h2,h3,h4,h5⟩,⟨-,h2',h3',h4',h5'⟩⟩
  set a:=(Φ x).1 with ha
  set b:=(Φ x).2 with hb
  have hw:b^5/a^4≠0:=div_ne_zero (pn _ h2') (pn _ h2)
  have a4:=pn 4 h2
  have b5:=pn 5 h2'
  set B:=Cx.log (-(b^5/a^4))+rp*ci with hBd
  have eB:ce B=b^5/a^4:=by
   rw[hBd,Cx.exp_add,Cx.exp_log (neg_ne_zero.mpr hw),Cx.exp_pi_mul_I];ring
  have iB:B.im=Cx.arg (-(b^5/a^4))+rp:=by simp[hBd,Cx.log_im]
  have np:∀r:ℝ,0<r->b^5/a^4≠r:=fun r hr h=>by
   rw[div_eq_iff a4] at h
   rcases le_or_gt 1 r with h6 | h6
   ·exact h5 r h6 h2 h
   ·refine h5' r⁻¹ (one_le_inv_iff₀.mpr ⟨hr,h6.le⟩) h2' ?_
    have:(r:ℂ)≠0:=by exact_mod_cast hr.ne'
    rw[h];push_cast;field_simp
  have iB2:B.im<2*rp:=by
   rw[iB]
   rcases(Cx.arg_le_pi (-(b^5/a^4))).lt_or_eq with h | h
   ·linarith
   ·obtain⟨h6,h7⟩:=Cx.arg_eq_pi_iff.mp h
    refine(np (b^5/a^4).re (by simpa using h6) ?_).elim
    apply Cx.ext<;>simp
    simpa using h7
  have eA:ce (Cx.log (a/b))=a/b:=Cx.exp_log (div_ne_zero h2 h2')
  have e1:ce (B+5*Cx.log (a/b))=a:=by
   rw[Cx.exp_add,show(5:ℂ)=(5:ℕ) by norm_num,Cx.exp_nat_mul,eA,eB];field_simp
  have e2:ce (B+4*Cx.log (a/b))=b:=by
   rw[Cx.exp_add,show(4:ℂ)=(4:ℕ) by norm_num,Cx.exp_nat_mul,eA,eB];field_simp
  refine⟨⟨(Cx.log (a/b),B),?_,?_,?_,iB2⟩,?_⟩
  ·have:=Cx.norm_exp (B+5*Cx.log (a/b));rw[e1] at this
   rw[this] at h3;exact Real.exp_lt_exp.mp h3
  ·have:=Cx.norm_exp (B+4*Cx.log (a/b));rw[e2] at this
   rw[this] at h3';exact Real.exp_lt_exp.mp h3'
  ·show 0<B.im
   rw[iB];linarith[Cx.neg_pi_lt_arg (-(b^5/a^4))]
  ·simp only[Sa,ja];rw[e1,e2];exact Φ.left_inv h1
 ·rintro⟨q,rfl⟩;exact⟨(ann_a hB).mem _,(ann_b hB).mem (jb q)⟩
lemma Wi_conn (hB:Big Φ):IsPreconnected (Wa Φ∩Wb Φ):=by
 rw[Wi hB];exact isPreconnected_range ((ann_a hB).cont.comp ja_cont)
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
variable{Φ:OH MM (ℂ× ℂ)} {G:Type} [AG G]
lemma mon_it {E:Type} {T:E->E} {g:E->G} {κ:G} (h:∀c,g (T c)=g c+κ) (n:ℕ) (c:E):g (T^[n] c)=g c+n•κ:=by
 induction n with
 | zero=>simp
 | succ n ih=>rw[Function.iterate_succ_apply',h,ih,succ_nsmul,add_assoc]
lemma LB.pr {m:MM->MM->G} {f:MM->G} {U:Set MM} (h:LB m f U) {y:MM} (hy:y∈U):PR m id f y:=h y hy
noncomputable def lp (θ:ℝ):CX:=⟨(-10+2*rp*ci*θ,rp*ci),by simp,by simp,by simpa using Real.pi_pos,by simp;linarith[Real.pi_pos]⟩
lemma lp_cont:Ct lp:=by unfold lp;fun_prop
lemma lp_a:ja (lp 1)=Tt^[5] (ja (lp 0)):=by
 apply St.ext;rw[Tt_it];simp only[ja,lp]
 refine pE ?_ ?_
 ·simp only[];push_cast;ring
 ·exact Cx.exp_eq_exp_iff_exists_int.mpr ⟨4,by push_cast;ring⟩
lemma lp_b:jb (lp 1)=Tt^[4] (jb (lp 0)):=by
 apply St.ext;rw[Tt_it];simp only[jb,lp]
 refine pE ?_ ?_
 ·simp only[];push_cast;ring
 ·exact Cx.exp_eq_exp_iff_exists_int.mpr ⟨5,by push_cast;ring⟩
lemma O_loop {m:MM->MM->G} {ga:EE 0 1 (PP 5 4)->G} {gb:EE 0 1 (PP 4 5)->G} {κa κb:G} (pa:∀c,PR m (Sa Φ) ga c) (ka:∀c,ga (Tt c)=ga c+κa)
  (pb:∀c,PR m (Sb Φ) gb c) (kb:∀c,gb (Tt c)=gb c+κb):5•κa=4•κb:=by
 have:=pathEq (ja_cont.comp lp_cont) (jb_cont.comp lp_cont) (fun θ=>rfl) (fun θ=>pa _) (fun θ=>pb _) 1 0
 simp only[Function.comp,lp_a,lp_b,mon_it ka,mon_it kb,add_sub_cancel_left] at this
 exact this
noncomputable def Bq (s δ θ:ℝ):ℂ:=((s*δ*Real.sin (rp*θ)^2:ℝ):ℂ)+((δ*Real.cos (rp*θ):ℝ):ℂ)*ci
lemma Bq_re (s δ θ:ℝ):(Bq s δ θ).re=s*δ*Real.sin (rp*θ)^2:=by simp[Bq,-Cx.ofReal_mul,-Cx.ofReal_pow]
lemma Bq_im (s δ θ:ℝ):(Bq s δ θ).im=δ*Real.cos (rp*θ):=by simp[Bq,-Cx.ofReal_mul,-Cx.ofReal_pow]
lemma Bq_cont (s δ:ℝ):Ct (Bq s δ):=by unfold Bq;fun_prop
lemma Bq_exp {s δ θ r:ℝ} (hδ:0<δ) (h1:δ<=1) (hr:0<r) (h:ce (Bq s δ θ)=r):s*δ=Real.log r:=by
 obtain⟨n,hn⟩:=expR hr h
 have a1:(Bq s δ θ).im=n*(2*rp):=by rw[hn];simp
 have a2:(Bq s δ θ).re=Real.log r:=by rw[hn];simp
 rw[Bq_im] at a1;rw[Bq_re] at a2
 have a3:=abs_le.mp (Real.abs_cos_le_one (rp*θ))
 have a4:=Real.pi_gt_three
 have a5:(-1:ℝ)<n:=by by_contra h;push Not at h;nlinarith
 have a6:(n:ℝ)<1:=by by_contra h;push Not at h;nlinarith
 have a5':-1<n:=by exact_mod_cast a5
 have a6':n<1:=by exact_mod_cast a6
 have:n=0:=by omega
 rw[this,Int.cast_zero,zero_mul] at a1
 have a7:Real.cos (rp*θ)=0:=by rcases mul_eq_zero.mp a1 with h | h;exacts [(hδ.ne' h).elim,h]
 have a8:=Real.sin_sq_add_cos_sq (rp*θ)
 rw[a7] at a8
 rw[<-a2,show Real.sin (rp*θ)^2=1 by linarith,mul_one]
lemma Bq_norm {s δ θ:ℝ} (hδ:0<δ) (hs: |s| =1):‖Bq s δ θ‖<=2*δ:=by
 refine(norm_add_le _ _).trans ?_
 rw[norm_mul,Cx.norm_I,mul_one,Cx.norm_real,Cx.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,hs,abs_of_pos hδ]
 have h1:=Real.abs_cos_le_one (rp*θ)
 have h2: |Real.sin (rp*θ)^2| <=1:=by rw[abs_of_nonneg (sq_nonneg _)];exact Real.sin_sq_le_one _
 nlinarith
lemma O_flat (hB:Big Φ) {m:MM->MM->G} {ga:EE 0 1 (PP 5 4)->G} {gb:EE 0 1 (PP 4 5)->G} {κa κb:G} (pa:∀c,PR m (Sa Φ) ga c) (ka:∀c,ga (Tt c)=ga c+κa)
  (pb:∀c,PR m (Sb Φ) gb c) (kb:∀c,gb (Tt c)=gb c+κb) {A:ℂ} (hA:A.re<0) {V:Set MM} (hV:V∈𝓝 (Φ.symm (ce (5*A),ce (4*A))))
  {g:MM->G} (hg:LB m g (V∩(Wa Φ∪Wb Φ))):κa=κb:=by
 have h1:CT (fun B:ℂ=>Φ.symm (ce (B+5*A),ce (B+4*A))) 0:=by
  have:(ce (0+5*A),ce (0+4*A))∈Φ.target:=by
   refine hB _ _ ?_ ?_<;>rw[Cx.norm_exp,<-Real.exp_zero]<;>apply Real.exp_lt_exp.mpr<;>simp<;>linarith
  exact CT.comp (f:=fun B:ℂ=>(ce (B+5*A),ce (B+4*A))) (Φ.continuousAt_symm this) (by fun_prop)
 obtain⟨δ0,hδ0,h2⟩:=Metric.mem_nhds_iff.mp (h1 (by simpa using hV))
 obtain⟨δ,hδ,d1,d2,d3⟩:∃δ>0,2*δ<δ0∧δ<=1∧δ<=-A.re:=by
  refine⟨min (δ0/3) (min 1 (-A.re)),by simp;exact⟨hδ0,by linarith⟩,?_,?_,?_⟩
  ·have:=ml (δ0/3) (min 1 (-A.re));linarith
  ·exact(mr _ _).trans (ml _ _)
  ·exact(mr _ _).trans (mr _ _)
 have re1:∀s, |s| =1->∀θ,(Bq s δ θ).re<=δ:=fun s hs θ=>by
  rw[Bq_re]
  have h1:=Real.sin_sq_le_one (rp*θ);have h2:=sq_nonneg (Real.sin (rp*θ))
  have h3:s<=1:=(le_abs_self s).trans hs.le
  nlinarith[mul_nonneg hδ.le h2]
 have re4:∀s, |s| =1->∀θ,(Bq s δ θ+5*A).re<0∧(Bq s δ θ+4*A).re<0:=fun s hs θ=>by
  have:=re1 s hs θ
  constructor<;>simp<;>linarith
 have m1: |(-1:ℝ)| =1:=by simp
 have p1: |(1:ℝ)| =1:=by simp
 let c1:ℝ->EE 0 1 (PP 5 4):=fun θ=>⟨(Bq (-1) δ θ+5*A,ce (Bq (-1) δ θ+4*A)),ja_mem (re4 _ m1 θ).1 (re4 _ m1 θ).2 fun r hr h=>by
  have:=Bq_exp hδ d2 (by linarith) h
  linarith[Real.log_nonneg hr]⟩
 let c2:ℝ->EE 0 1 (PP 4 5):=fun θ=>⟨(Bq 1 δ θ+4*A,ce (Bq 1 δ θ+5*A)),jb_mem (re4 _ p1 θ).1 (re4 _ p1 θ).2 fun r hr h=>by
  have h0:0<r:=by linarith
  have:=Bq_exp hδ d2 (inv_pos.mpr h0) (r:=r⁻¹) (by push_cast;exact eq_inv_of_mul_eq_one_right h)
  rw[Real.log_inv] at this
  linarith[Real.log_nonneg hr]⟩
 have k1:Ct c1:=by have:=Bq_cont (-1) δ;refine Ct.subtype_mk (by fun_prop) _
 have k2:Ct c2:=by have:=Bq_cont 1 δ;refine Ct.subtype_mk (by fun_prop) _
 have v:∀s, |s| =1->∀θ,Φ.symm (ce (Bq s δ θ+5*A),ce (Bq s δ θ+4*A))∈V:=fun s hs θ=>
  h2 (by rw[mem_ball_zero_iff];exact(Bq_norm hδ hs).trans_lt d1)
 have r1:=pathEq (E2:=MM) (q2:=id) k1 ((ann_a hB).cont.comp k1) (fun θ=>rfl) (fun θ=>pa _) (fun θ=>hg.pr ⟨v _ m1 θ,Or.inl ((ann_a hB).mem _)⟩) 1 0
 have r2:=pathEq (E2:=MM) (q2:=id) k2 ((ann_b hB).cont.comp k2) (fun θ=>rfl) (fun θ=>pb _) (fun θ=>hg.pr ⟨v _ p1 θ,Or.inr ((ann_b hB).mem _)⟩) 1 0
 have q1:∀s,Bq s δ 1=-(δ*ci):=fun s=>by simp[Bq]
 have q0:∀s,Bq s δ 0=δ*ci:=fun s=>by simp[Bq]
 have hp:=Real.pi_gt_three
 let z:CX:=⟨(A,-(δ*ci)+2*rp*ci),by simp;linarith,by simp;linarith,by simp;linarith,by simp;linarith⟩
 let z':CX:=⟨(A,δ*ci),by simp;linarith,by simp;linarith,by simpa using hδ,by simp;linarith⟩
 have r3:=pathEq (q1:=Sa Φ) (q2:=Sb Φ) ja_cont jb_cont (fun θ=>rfl) (fun θ=>pa _) (fun θ=>pb _) z z'
 have w1:ja z=Tt (c1 1):=St.ext (by
  simp only[ja,z,Tt,c1,q1];refine pE (by simp only[];ring) (Cx.exp_eq_exp_iff_exists_int.mpr ⟨1,by push_cast;ring⟩))
 have w2:jb z=Tt (c2 1):=St.ext (by
  simp only[jb,z,Tt,c2,q1];refine pE (by simp only[];ring) (Cx.exp_eq_exp_iff_exists_int.mpr ⟨1,by push_cast;ring⟩))
 have w3:ja z'=c1 0:=St.ext (by simp only[ja,z',c1,q0])
 have w4:jb z'=c2 0:=St.ext (by simp only[jb,z',c2,q0])
 have r4:Sa Φ (c1 1)=Sb Φ (c2 1):=by simp only[Sa,Sb,c1,c2,q1]
 have r5:Sa Φ (c1 0)=Sb Φ (c2 0):=by simp only[Sa,Sb,c1,c2,q0]
 simp only[Function.comp,r4,r5] at r1 r2
 rw[w1,w2,w3,w4,ka,kb,add_sub_right_comm,add_sub_right_comm (gb _),r1,r2] at r3
 exact add_left_cancel r3
lemma glueLB {X:Type} [Ts X] {U1 U2:Set X} (o1:IsOpen U1) (o2:IsOpen U2) (hU:IsPreconnected (U1∩U2)) {m:X->X->G} {f1 f2:X->G}
  (h1:LB m f1 U1) (h2:LB m f2 U2):∃f,LB m f (U1∪U2):=by
 classical
 obtain⟨d,hd⟩:∃d,∀p∈U1∩U2,f1 p-f2 p=d:=by
  by_cases hne:(U1∩U2).Nonempty
  ·obtain⟨p0,hp0⟩:=hne
   refine⟨_,fun p hp=>const_of_loc hU (g:=fun p=>f1 p-f2 p) (fun y hy=>?_) p hp p0 hp0⟩
   obtain⟨W,hW,a1⟩:=h1 y hy.1
   obtain⟨W',hW',a2⟩:=h2 y hy.2
   refine⟨W∩W',iM hW hW',fun a ha=>?_⟩
   show f1 a-f2 a=f1 y-f2 y
   rw[sub_eq_sub_iff_sub_eq_sub,<-a1 y (mn hW) a ha.1.1,<-a2 y (mn hW') a ha.1.2]
  ·exact⟨0,fun p hp=>(hne ⟨p,hp⟩).elim⟩
 refine⟨fun x=>if x∈U1 then f1 x else f2 x+d,fun y hy=>?_⟩
 by_cases h:y∈U1
 ·obtain⟨W,hW,a1⟩:=h1 y h
  exact⟨W∩U1,iM hW (o1.mem_nhds h),fun a ha b hb=>by simp only[if_pos ha.2,if_pos hb.2];exact a1 a ha.1 b hb.1⟩
 ·have hy2:=hy.resolve_left h
  obtain⟨W,hW,a1⟩:=h2 y hy2
  have:∀x∈U2,(if x∈U1 then f1 x else f2 x+d)=f2 x+d:=fun x hx=>by
   split_ifs with h'
   ·rw[<-hd x ⟨h',hx⟩];abel
   ·rfl
  exact⟨W∩U2,iM hW (o2.mem_nhds hy2),fun a ha b hb=>by simp only[this a ha.2,this b hb.2,a1 a ha.1 b hb.1];abel⟩
lemma LC.mono {X:Type} [Ts X] {m:X->X->G} {U V:Set X} (h:LC m U) (hV:V⊆U):LC m V:=fun y hy=>h y (hV hy)
lemma O_triv (hB:Big Φ) {m:MM->MM->G} (hm:LC m (Wa Φ∪Wb Φ)) {A:ℂ} (hA:A.re<0) {V:Set MM}
  (hV:V∈𝓝 (Φ.symm (ce (5*A),ce (4*A)))) {g:MM->G} (hg:LB m g (V∩(Wa Φ∪Wb Φ))):∃f,LB m f (Wa Φ∪Wb Φ):=by
 obtain⟨ga,κa,pa,ka⟩:=(ann_a hB).prim (hm.mono subset_union_left)
 obtain⟨gb,κb,pb,kb⟩:=(ann_b hB).prim (hm.mono subset_union_right)
 have e1:=O_loop pa ka pb kb
 have e2:=O_flat hB pa ka pb kb hA hV hg
 subst e2
 have e3:κa=0:=by rw[show 5•κa=4•κa+κa from succ_nsmul _ _] at e1;exact add_eq_left.mp e1
 obtain⟨f1,h1,-⟩:=(ann_a hB).desc' pa (fun c=>by rw[ka,e3,add_zero])
 obtain⟨f2,h2,-⟩:=(ann_b hB).desc' pb (fun c=>by rw[kb,e3,add_zero])
 exact glueLB (op_a hB) (op_b hB) (Wi_conn hB) h1 h2
variable{ε:MM->MM->Zm 2}
def MON (Φ:OH MM (ℂ× ℂ)) (σ:MM->Zm 2) (Λ:Ls ZZ->G) (κ:G):Prop:=
 ∃ga:EE 0 1 (PP 5 4)->G,(∀c,PR (unt Λ σ) (Sa Φ) ga c)∧∀c,ga (Tt c)=ga c+κ
lemma MON.sub {σ:MM->Zm 2} {Λ Λ':Ls ZZ->G} {κ κ':G} (h:MON Φ σ Λ κ) (h':MON Φ σ Λ' κ'):MON Φ σ (Λ-Λ') (κ-κ'):=by
 obtain⟨g,h1,h2⟩:=h;obtain⟨g',h1',h2'⟩:=h'
 refine⟨g-g',fun c=>?_,fun c=>by simp only[Pi.sub_apply,h2,h2'];abel⟩
 obtain⟨N,hN,a⟩:=h1 c;obtain⟨N',hN',a'⟩:=h1' c
 refine⟨N∩N',iM hN hN',fun x hx y hy=>?_⟩
 have:=a x hx.1 y hy.1;have:=a' x hx.2 y hy.2
 simp only[unt,Pi.sub_apply] at*;rw[a x hx.1 y hy.1,a' x hx.2 y hy.2];abel
lemma MON.zsmul {σ:MM->Zm 2} {Λ:Ls ZZ->G} {κ:G} (h:MON Φ σ Λ κ) (n:ℤ):MON Φ σ (n•Λ) (n•κ):=by
 obtain⟨g,h1,h2⟩:=h
 refine⟨n•g,fun c=>?_,fun c=>by simp only[Pi.smul_apply,h2,smul_add]⟩
 obtain⟨N,hN,a⟩:=h1 c
 exact⟨N,hN,fun x hx y hy=>by have:=a x hx y hy;simp only[unt,Pi.smul_apply] at*;rw[this,smul_sub]⟩
lemma O_LT (hG:∀x:G,∃y,(2:ℤ)•y=x) (hB:Big Φ) (he:LC ε (Wa Φ∪Wb Φ)) (hn:¬∃f,LB ε f (Wa Φ∪Wb Φ)):∃σ,LB ε σ (Wa Φ)∧
  ∀(Λ:Ls ZZ->G),Odd' Λ→LCt ε Λ (Wa Φ∪Wb Φ)->(∃κ,MON Φ σ Λ κ)∧∀κ,MON Φ σ Λ κ->5•κ=0∧
   (κ=0->∃F,OddF F∧LBt ε Λ F (Wa Φ∪Wb Φ)):=by
 obtain⟨sa,κa,pa,ka⟩:=(ann_a hB).prim (he.mono subset_union_left)
 obtain⟨sb,κb,pb,kb⟩:=(ann_b hB).prim (he.mono subset_union_right)
 have e1:κa=0:=by exact(show ∀x y:Zm 2,5•x=4•y->x=0 by decide) _ _ (O_loop pa ka pb kb)
 obtain⟨σ,hσ,-⟩:=(ann_a hB).desc' pa (fun c=>by rw[ka,e1,add_zero])
 have e2:κb=1:=by
  by_contra h
  have h0:κb=0:=(show ∀x:Zm 2,x≠1->x=0 by decide) _ h
  obtain⟨σ',hσ',-⟩:=(ann_b hB).desc' pb (fun c=>by rw[kb,h0,add_zero])
  exact hn (glueLB (op_a hB) (op_b hB) (Wi_conn hB) hσ hσ')
 subst e2
 refine⟨σ,hσ,fun Λ ho hc=>⟨?_,fun κ hκ=>?_⟩⟩
 ·obtain⟨g,κ,h1,h2⟩:=(ann_a hB).prim (unt_LC hσ (hc.mono subset_union_left))
  exact⟨κ,g,h1,h2⟩
 ·obtain⟨F2,o2,b2⟩:=(ann_b hB).tw1 hG pb kb ho (hc.mono subset_union_right)
  obtain⟨g,h1,h2⟩:=hκ
  constructor
  ·have h3:=LBt.unt (U:=Wa Φ∩Wb Φ) (fun y hy=>hσ y hy.1) (fun y hy=>b2 y hy.2)
   have:=pathEq (E2:=MM) (q2:=id) (ja_cont.comp lp_cont) ((ann_a hB).cont.comp (ja_cont.comp lp_cont)) (fun θ=>rfl) (fun θ=>h1 _)
    (fun θ=>h3.pr ⟨(ann_a hB).mem _,(ann_b hB).mem (jb (lp θ))⟩) 1 0
   have e:Sa Φ (ja (lp 1))=Sa Φ (ja (lp 0)):=by
    rw[lp_a]
    have:∀n c,Sa Φ (Tt^[n] c)=Sa Φ c:=fun n c=>by
     induction n with
     | zero=>rfl
     | succ n ih=>rw[Function.iterate_succ_apply',(ann_a hB).qT,ih]
    exact this _ _
   simp only[Function.comp,e,sub_self] at this
   rw[lp_a,mon_it h2,add_sub_cancel_left] at this
   exact this
  ·intro h0
   obtain⟨f1,hf1,-⟩:=(ann_a hB).desc' h1 (fun c=>by rw[h2,h0,add_zero])
   exact LTO (op_a hB) (op_b hB) (Wi_conn hB) ho hσ hf1 o2 b2
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
lemma S2_sq (p:S2):cQ p.1.1=(1-p.1.2)*(1+p.1.2):=by have:=p.2;linarith
noncomputable def ist (σ:ℝ) (hσ:σ^2=1) (u:ℂ):S2:=⟨(((2/(1+cQ u):ℝ):ℂ)*u,σ*((1-cQ u)/(1+cQ u))),by
 have h:=Cx.normSq_nonneg u
 have h1:1+cQ u≠0:=by positivity
 simp only[Cx.normSq_mul,Cx.normSq_ofReal,mul_pow,hσ]
 field_simp;ring⟩
noncomputable def st (σ:ℝ) (hσ:σ^2=1):OH S2 ℂ where
 toFun p:=p.1.1/((1+σ*p.1.2:ℝ):ℂ)
 invFun:=ist σ hσ
 source:={p | 1+σ*p.1.2≠0}
 target:=univ
 map_source' _ _:=trivial
 map_target' u _:=by
  have h:=Cx.normSq_nonneg u
  have h1:1+cQ u≠0:=by positivity
  simp only[ist,mem_setOf_eq,<-mul_assoc,<-sq,hσ]
  have:1+1*((1-cQ u)/(1+cQ u))=2/(1+cQ u):=by field_simp;ring
  rw[this];positivity
 left_inv' p hp:=by
  have hp:1+σ*p.1.2≠0:=hp
  have h2:=S2_sq p
  have h3:cQ p.1.1=(1-σ*p.1.2)*(1+σ*p.1.2):=by rw[h2];linear_combination (p.1.2^2)*hσ
  have h4:cQ (p.1.1/((1+σ*p.1.2:ℝ):ℂ))=(1-σ*p.1.2)/(1+σ*p.1.2):=by
   rw[Cx.normSq_div,Cx.normSq_ofReal,h3];field_simp
  have h5:1+(1-σ*p.1.2)/(1+σ*p.1.2)=2/(1+σ*p.1.2):=by field_simp;ring
  apply St.ext;simp only[ist,h4,h5]
  refine pE ?_ ?_
  ·have:((1+σ*p.1.2:ℝ):ℂ)≠0:=by exact_mod_cast hp
   simp only[]
   rw[show(2/(2/(1+σ*p.1.2)):ℝ)=1+σ*p.1.2 by field_simp];field_simp
  ·simp only[]
   have:(1-(1-σ*p.1.2)/(1+σ*p.1.2))/(2/(1+σ*p.1.2))=σ*p.1.2:=by field_simp;ring
   rw[this,<-mul_assoc,<-sq,hσ,one_mul]
 right_inv' u _:=by
  have h:=Cx.normSq_nonneg u
  have h1:1+cQ u≠0:=by positivity
  simp only[ist,<-mul_assoc,<-sq,hσ]
  have:1+1*((1-cQ u)/(1+cQ u))=2/(1+cQ u):=by field_simp;ring
  rw[this]
  have h2:((2/(1+cQ u):ℝ):ℂ)≠0:=by exact_mod_cast (by positivity)
  field_simp
 open_source:=isOpen_ne_fun (by fun_prop) cK
 open_target:=isOpen_univ
 continuousOn_toFun:=by
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp=>by exact_mod_cast hp
 continuousOn_invFun:=by
  refine Ct.continuousOn (Ct.subtype_mk ?_ _)
  have h1:∀u:ℂ,1+cQ u≠0:=fun u=>by have h:=Cx.normSq_nonneg u;positivity
  have h2:=Cx.continuous_normSq
  refine Ct.prodMk (Ct.mul (Cx.continuous_ofReal.comp (Ct.div cK (by fun_prop) h1)) continuous_id) (cK.mul (Ct.div (by fun_prop) (by fun_prop) h1))
lemma st_mem (p:S2):∃σ,∃hσ:σ^2=1,p∈(st σ hσ).source:=by
 by_cases h:1+p.1.2=0
 ·exact⟨-1,by norm_num,show 1+-1*p.1.2≠0 by intro h';linarith⟩
 ·exact⟨1,by norm_num,show 1+1*p.1.2≠0 by rwa[one_mul]⟩
lemma ball_punct (c:ℂ) {r:ℝ} (hr:0<r):IsPreconnected (ball c r\{c})∧(ball c r\{c}).Nonempty:=by
 have h:ball c r\{c}=(fun z=>c+ce z) '' {z | z.re<Real.log r}:=by
  ext z;simp only[mem_diff,mem_ball,mem_singleton_iff,mem_image,mem_setOf_eq,dist_eq_norm]
  constructor
  ·rintro⟨h1,h2⟩
   have h3:=sub_ne_zero.mpr h2
   exact⟨Cx.log (z-c),by rw[Cx.log_re];exact Real.log_lt_log (norm_pos_iff.mpr h3) h1,by rw[Cx.exp_log h3];ring⟩
  ·rintro⟨w,h1,rfl⟩
   refine⟨by rw[add_sub_cancel_left,Cx.norm_exp,<-Real.exp_log hr];exact Real.exp_lt_exp.mpr h1,by simp[Cx.exp_ne_zero]⟩
 rw[h]
 refine⟨((convex_halfSpace_re_lt _).isPreconnected).image _ (by fun_prop),Nonempty.image _ ⟨((Real.log r-1:ℝ):ℂ),by simp⟩⟩
lemma S2loc (p:S2) {U:Set S2} (hU:U∈𝓝 p):∃V∈𝓝 p,V⊆U∧IsPreconnected V∧(V\{p}).Nonempty∧IsPreconnected (V\{p}):=by
 obtain⟨σ,hσ,hp⟩:=st_mem p
 set e:=st σ hσ
 have h1:CT e.symm (e p):=e.continuousAt_symm (e.map_source hp)
 have h2:e.symm ⁻¹' U∈𝓝 (e p):=h1 (by rwa[e.left_inv hp])
 obtain⟨r,hr,h3⟩:=Metric.mem_nhds_iff.mp h2
 have hc:Ct e.symm:=by
  have:=e.symm.continuousOn;rwa[show e.symm.source=univ from rfl,<-continuousOn_univ.symm] at this
 have hi:Function.Injective e.symm:=fun a b h=>e.symm.injOn (show a∈e.symm.source from trivial) (show b∈e.symm.source from trivial) h
 have h4:e.symm '' ball (e p) r\{p}=e.symm '' (ball (e p) r\{e p}):=by
  rw[image_diff hi,image_singleton,e.left_inv hp]
 refine⟨e.symm '' ball (e p) r,?_,image_subset_iff.mpr h3,(convex_ball _ _).isPreconnected.image _ hc.continuousOn,?_,?_⟩
 ·have:=e.symm.image_mem_nhds (x:=e p) (show e p∈e.symm.source from trivial) (ball_mem_nhds _ hr)
  rwa[e.left_inv hp] at this
 ·rw[h4];exact(ball_punct _ hr).2.image _
 ·rw[h4];exact(ball_punct _ hr).1.image _ hc.continuousOn
lemma S2loc' (o p:S2) {U:Set S2} (hU:U∈𝓝 p):∃V∈𝓝 p,V⊆U∧(V\{o}).Nonempty∧IsPreconnected (V\{o}):=by
 by_cases h:p=o
 ·subst h;obtain⟨V,a,b,-,c,d⟩:=S2loc p hU;exact⟨V,a,b,c,d⟩
 ·obtain⟨V,a,b,c,-,-⟩:=S2loc p (iM hU (isOpen_compl_singleton.mem_nhds h))
  have:V\{o}=V:=sdiff_eq_left.mpr (disjoint_singleton_right.mpr fun h'=>(b h').2 rfl)
  exact⟨V,a,fun x hx=>(b hx).1,by rw[this];exact⟨p,mn a⟩,by rwa[this]⟩
lemma MMloc (p:MM) {U:Set MM} (hU:U∈𝓝 p):∃V∈𝓝 p,V⊆U∧IsPreconnected V:=by
 obtain⟨A,hA,B,hB,h⟩:=mem_nhds_prod_iff.mp hU
 obtain⟨V,a,b,c,-⟩:=S2loc p.1 hA
 obtain⟨V',a',b',c',-⟩:=S2loc p.2 hB
 exact⟨V×ˢ V',prod_mem_nhds a a',(prod_mono b b').trans h,c.prod c'⟩
noncomputable def soP:S2:=⟨(0,-1),by simp⟩
lemma st_src {p:S2} (hp:p≠soP):p∈(st 1 (by norm_num)).source:=fun h=>hp (by
  have h1:1+1*p.1.2=0:=h
  have h2:p.1.2=-1:=by linarith
  have h3:=S2_sq p;rw[h2] at h3
  exact St.ext (pE (Cx.normSq_eq_zero.mp (by rw[h3];norm_num)) h2))
lemma st_cont {σ:ℝ} {hσ:σ^2=1}:Ct (st σ hσ).symm:=by
 have:=(st σ hσ).symm.continuousOn;rwa[show(st σ hσ).symm.source=univ from rfl,<-continuousOn_univ.symm] at this
lemma H1M {G:Type} [AG G] {m:MM->MM->G} (hm:Coc1 m):Cob1 m:=by
 set e:=st 1 (by norm_num)
 have hs:∀p:S2,p≠soP->p∈e.source:=fun p=>st_src
 let Ψ:ℂ× ℂ->MM:=fun z=>(e.symm z.1,e.symm z.2)
 have hc:Ct e.symm:=st_cont
 have hΨ:Ct Ψ:=by fun_prop
 have hm':Coc1 (fun a b=>m (Ψ a) (Ψ b)):=fun z=>by
  obtain⟨U,hU,h⟩:=hm (Ψ z)
  exact⟨Ψ ⁻¹' U,hΨ.continuousAt hU,fun a ha b hb c hc=>h _ ha _ hb _ hc⟩
 obtain⟨g,hg⟩:=cob_of_contract hm' (H:=fun p:(ℂ× ℂ)× ℝ=>p.2•p.1) (by fun_prop) (fun z=>one_smul _ _) 0 (fun z=>zero_smul _ _)
 refine RS0 (S:={p:MM | p.1=soP∨p.2=soP}) (fun p U hU=>?_) hm (f:=fun p=>g (e p.1,e p.2)) (fun y hy=>?_)
 ·obtain⟨A,hA,B,hB,h⟩:=mem_nhds_prod_iff.mp hU
  obtain⟨V,a,b,c,d⟩:=S2loc' soP p.1 hA
  obtain⟨V',a',b',c',d'⟩:=S2loc' soP p.2 hB
  have:V×ˢ V'\{p:MM | p.1=soP∨p.2=soP}=(V\{soP})×ˢ (V'\{soP}):=by
   ext q;simp only[mem_diff,mem_prod,mem_setOf_eq,mem_singleton_iff];tauto
  exact⟨V×ˢ V',prod_mem_nhds a a',(prod_mono b b').trans h,by rw[this];exact c.prod c',by rw[this];exact d.prod d'⟩
 ·have hy1:y.1≠soP∧y.2≠soP:=not_or.mp hy
  obtain⟨N,hN,h1⟩:=hg (e y.1,e y.2)
  have h2:CT (fun p:MM=>(e p.1,e p.2)) y:=
   ((e.continuousAt (hs _ hy1.1)).comp continuousAt_fst).prodMk ((e.continuousAt (hs _ hy1.2)).comp continuousAt_snd)
  refine⟨_,h2 hN,fun a ha b hb=>?_⟩
  have ha':=not_or.mp ha.2;have hb':=not_or.mp hb.2
  have:=h1 _ ha.1 _ hb.1
  simp only[Ψ] at this
  rw[e.left_inv (hs _ ha'.1),e.left_inv (hs _ ha'.2),e.left_inv (hs _ hb'.1),e.left_inv (hs _ hb'.2)] at this
  exact this
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
variable{S:Set MM} {O:MM} {Φ:OH MM (ℂ× ℂ)} {G:Type} [AG G] {ε:MM->MM->Zm 2}
lemma bi_open (r:ℝ):IsOpen {p:ℂ× ℂ | ‖p.1‖<r∧‖p.2‖<r}:=by
 have h1:IsOpen {p:ℂ× ℂ | ‖p.1‖<r}:=isOpen_lt (by fun_prop) cK
 have h2:IsOpen {p:ℂ× ℂ | ‖p.2‖<r}:=isOpen_lt (by fun_prop) cK
 exact h1.inter h2
def FL (S:Set MM) (s:MM):Prop:=∃Φ:OH MM (ℂ× ℂ),s∈Φ.source∧Φ s=0∧∀y∈Φ.source,y∈S↔(Φ y).1=0
lemma FL.ann {s : MM} (h : FL S s) {U : Set MM} (hU : U ∈ 𝓝 s) : ∃ V : Set MM, V ∈ 𝓝 s ∧ IsOpen V ∧ V ⊆ U ∧ ∃ (E : Type) (_ : Ts E) (q : E → MM) (T : E → E),
    Ann (V \ S) q T ∧ Nonempty E ∧ ∀ s' ∈ V ∩ S, ∀ V' ∈ 𝓝 s', ∃ c : ℝ → E, Ct c ∧ (∀ θ, q (c θ) ∈ V') ∧ c 1 = T (c 0) := by
  obtain ⟨Φ, h1, h2, h3⟩ := h
  have h4 : CT Φ.symm (0, 0) := Φ.continuousAt_symm (by have := Φ.map_source h1; rwa [h2] at this)
  have h5 : Φ.target ∩ Φ.symm ⁻¹' U ∈ 𝓝 ((0, 0) : ℂ × ℂ) := by
    have a : ((0, 0) : ℂ × ℂ) = Φ s := h2.symm
    refine iM (by rw [a]; exact Φ.open_target.mem_nhds (Φ.map_source h1)) (h4 ?_)
    rw [a, Φ.left_inv h1]; exact hU
  obtain ⟨r, hr, h6⟩ := Metric.mem_nhds_iff.mp h5
  have h7 : ∀ a b : ℂ, ‖a‖ < r → ‖b‖ < r → (a, b) ∈ Φ.target ∩ Φ.symm ⁻¹' U := fun a b ha hb => h6 (by
    rw [mem_ball, Prod.dist_eq]; simpa using ⟨ha, hb⟩)
  let V : Set MM := {x | x ∈ Φ.source ∧ ‖(Φ x).1‖ < r ∧ ‖(Φ x).2‖ < r}
  have oV : IsOpen V := Φ.isOpen_inter_preimage (bi_open r)
  have A := ANNof Φ (c := Real.log r) (P := fun _ _ => True) hr (fun a b _ h1 h2 _ => (h7 a b (by rwa [Real.exp_log hr] at h1) h2).1)
    (by simpa using isOpen_ne_fun continuous_fst cK) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
  refine ⟨V, oV.mem_nhds ⟨h1, by simp [h2, hr], by simp [h2, hr]⟩, oV, fun x hx => ?_, _, inferInstance, _, _,
    A.congr (by ext x; simp only [Real.exp_log hr, mem_setOf_eq, mem_diff, V]; constructor
                · rintro ⟨a, b, c, d, -⟩; exact ⟨⟨a, c, d⟩, fun h => b ((h3 x a).mp h)⟩
                · rintro ⟨⟨a, c, d⟩, b⟩; exact ⟨a, fun h => b ((h3 x a).mpr h), c, d, trivial⟩), ⟨⟨(((Real.log r - 1 : ℝ) : ℂ), 0), by simp, by simpa using hr, trivial⟩⟩, ?_⟩
  · have := (h7 _ _ hx.2.1 hx.2.2).2
    simpa only [mem_preimage, Prod.mk.eta, Φ.left_inv hx.1] using this
  · rintro s' ⟨⟨a, b, c⟩, d⟩ V' hV'
    have e0 : Φ s' = (0, (Φ s').2) := pE ((h3 s' a).mp d) rfl
    have h8 : Φ.symm ⁻¹' V' ∈ 𝓝 (Φ s') := Φ.continuousAt_symm (Φ.map_source a) (by rwa [Φ.left_inv a])
    obtain ⟨ρ, hρ, h9⟩ := Metric.mem_nhds_iff.mp h8
    obtain ⟨ρ', h10, h11, h12⟩ : ∃ ρ' > 0, ρ' < ρ ∧ ρ' < r := ⟨min ρ r / 2, by positivity, by linarith [ml ρ r], by linarith [mr ρ r]⟩
    refine ⟨fun θ => ⟨(Real.log ρ' + 2 * rp * ci * θ, (Φ s').2), by simpa using Real.log_lt_log h10 h12, c, trivial⟩, by fun_prop, fun θ => h9 ?_, ?_⟩
    · have e1 : (Φ s').1 = 0 := congrArg pF e0
      rw [mem_ball, Prod.dist_eq, e1]
      simp only [dist_self, dist_zero_right, Cx.norm_exp]
      simpa [Real.exp_log h10] using ⟨h11, hρ⟩
    · apply St.ext; simp [Tt]
structure SD (S:Set MM) (O:MM) (Φ:OH MM (ℂ× ℂ)):Prop where
 clo:IsClosed S
 src:O∈Φ.source
 zer:Φ O=0
 big:Big Φ
 crv:∀x∈Φ.source,‖(Φ x).1‖<1->‖(Φ x).2‖<1->(x∈S↔(Φ x).1^4=(Φ x).2^5)
 flat:∀s∈S,s≠O->FL S s
 par:∃F0:S2->MM,Ct F0∧Function.Injective F0∧range F0=S∧F0 soP=O
lemma SD.conn (h:SD S O Φ):IsPreconnected (S\{O}):=by
 obtain⟨F0,h1,h2,h3,h4⟩:=h.par
 have e:S\{O}=range (F0∘(st 1 (by norm_num)).symm):=by
  ext x;rw[<-h3,<-h4];constructor
  ·rintro⟨⟨a,rfl⟩,h⟩
   exact⟨st 1 (by norm_num) a,congrArg F0 ((st 1 (by norm_num)).left_inv (st_src fun h'=>h (by rw[h'];rfl)))⟩
  ·rintro⟨u,rfl⟩
   refine⟨mem_range_self _,fun h=>(st 1 (by norm_num)).map_target (x:=u) trivial ?_⟩
   rw[h2 h];simp[soP]
 rw[e];exact isPreconnected_range (h1.comp st_cont)
def V0 (Φ:OH MM (ℂ× ℂ)):Set MM:={x | x∈Φ.source∧‖(Φ x).1‖<1∧‖(Φ x).2‖<1}
lemma V0_open:IsOpen (V0 Φ):=Φ.isOpen_inter_preimage (bi_open 1)
lemma SD.V0m (h:SD S O Φ):V0 Φ∈𝓝 O:=V0_open.mem_nhds ⟨h.src,by simp[h.zer],by simp[h.zer]⟩
lemma SD.V0S (h:SD S O Φ):V0 Φ\S=Wa Φ∪Wb Φ:=by
 ext x;rw[Wab h.big]
 constructor
 ·rintro⟨⟨a,b,c⟩,d⟩;exact⟨a,b,c,fun e=>d ((h.crv x a b c).mpr e)⟩
 ·rintro⟨a,b,c,d⟩;exact⟨⟨a,b,c⟩,fun e=>d ((h.crv x a b c).mp e)⟩
lemma SD.scale (h:SD S O Φ) {U:Set MM} (hU:U∈𝓝 O):∃Φ',SD S O Φ'∧V0 Φ'⊆U∧Φ'.source=Φ.source∧
  ∃τ:ℝ,0<τ∧τ<=1∧∀x,Φ x=((τ^5:ℝ)*(Φ' x).1,(τ^4:ℝ)*(Φ' x).2):=by
 have h4:CT Φ.symm (Φ O):=Φ.continuousAt_symm (Φ.map_source h.src)
 have h5:Φ.symm ⁻¹' U∈𝓝 (Φ O):=h4 (by rwa[Φ.left_inv h.src])
 obtain⟨r,hr,h6⟩:=Metric.mem_nhds_iff.mp h5
 obtain⟨τ,t0,t1,t2⟩:∃τ:ℝ,0<τ∧τ<=1∧τ<r:=⟨min 1 (r/2),by positivity,ml _ _,by linarith[mr 1 (r/2)]⟩
 have t5:((τ^5:ℝ):ℂ)⁻¹≠0:=inv_ne_zero (by exact_mod_cast (by positivity))
 have t4:((τ^4:ℝ):ℂ)⁻¹≠0:=inv_ne_zero (by exact_mod_cast (by positivity))
 let Q:=((Homeomorph.mulLeft₀ _ t5).prodCongr (Homeomorph.mulLeft₀ _ t4))
 let Φ':=Φ.trans Q.toOpenPartialHomeomorph
 have e:∀x,Φ x=((τ^5:ℝ)*(Φ' x).1,(τ^4:ℝ)*(Φ' x).2):=fun x=>by
  refine pE ?_ ?_
  ·show _=((τ^5:ℝ):ℂ)*(((τ^5:ℝ):ℂ)⁻¹*(Φ x).1);rw[mul_inv_cancel_left₀ (fun h0=>t5 (by rw[h0,inv_zero]))]
  ·show _=((τ^4:ℝ):ℂ)*(((τ^4:ℝ):ℂ)⁻¹*(Φ x).2);rw[mul_inv_cancel_left₀ (fun h0=>t4 (by rw[h0,inv_zero]))]
 have src:Φ'.source=Φ.source:=by ext x;simp[Φ']
 have l5:τ^5<=τ:=by simpa using pow_le_pow_of_le_one t0.le t1 (show 1<=5 by norm_num)
 have l4:τ^4<=τ:=by simpa using pow_le_pow_of_le_one t0.le t1 (show 1<=4 by norm_num)
 have nn:∀(n:ℕ) (a:ℂ),τ^n<=τ->‖a‖<1->‖((τ^n:ℝ):ℂ)*a‖<τ:=fun n a hn ha=>by
  rw[norm_mul,Cx.norm_real,Real.norm_of_nonneg (by positivity)]
  have:0<τ^n:=by positivity
  nlinarith
 refine⟨Φ',⟨h.clo,by rw[src];exact h.src,?_,fun a b ha hb=>?_,fun x hx a b=>?_,h.flat,h.par⟩,fun x hx=>?_,src,τ,t0,t1,e⟩
 ·show Q (Φ O)=0
  rw[h.zer];refine pE ?_ ?_<;>exact mul_zero _
 ·simp only[Φ',OH.trans_target,Homeomorph.toOpenPartialHomeomorph_target]
  refine⟨trivial,?_⟩
  have:((Homeomorph.toOpenPartialHomeomorph Q).symm (a,b))=(((τ^5:ℝ):ℂ)*a,((τ^4:ℝ):ℂ)*b):=by
   refine pE ?_ ?_
   ·show(((τ^5:ℝ):ℂ)⁻¹)⁻¹*a=_;rw[inv_inv]
   ·show(((τ^4:ℝ):ℂ)⁻¹)⁻¹*b=_;rw[inv_inv]
  rw[mem_preimage,this]
  exact h.big _ _ ((nn 5 a l5 ha).trans_le t1) ((nn 4 b l4 hb).trans_le t1)
 ·have ex:=e x
  rw[src] at hx
  rw[h.crv x hx (by rw[ex];exact(nn 5 _ l5 a).trans_le t1) (by rw[ex];exact(nn 4 _ l4 b).trans_le t1),ex]
  have:((τ^20:ℝ):ℂ)≠0:=by exact_mod_cast (by positivity)
  simp only[]
  rw[show(((τ^5:ℝ):ℂ)*(Φ' x).1)^4=((τ^20:ℝ):ℂ)*(Φ' x).1^4 by push_cast;ring,
   show(((τ^4:ℝ):ℂ)*(Φ' x).2)^5=((τ^20:ℝ):ℂ)*(Φ' x).2^5 by push_cast;ring]
  exact mul_right_inj' this
 ·obtain⟨h1,h2,h3⟩:=hx
  rw[src] at h1
  have:Φ x∈ball (Φ O) r:=by
   rw[h.zer,e x,mem_ball,Prod.dist_eq]
   simpa using ⟨by simpa using (nn 5 _ l5 h2).trans t2,by simpa using (nn 4 _ l4 h3).trans t2⟩
  simpa only[mem_preimage,Φ.left_inv h1] using h6 this
lemma SD.lns (h:SD S O Φ):LNS S:=by
 intro p U hU
 by_cases hp:p∈S
 ·by_cases hO:p=O
  ·subst hO
   obtain⟨Φ',h',hV,-⟩:=h.scale hU
   have a:=(ann_a h'.big);have b:=ann_b h'.big
   have ca:IsPreconnected (Wa Φ'):=by
    have:Wa Φ'=range (Sa Φ'):=Subset.antisymm (fun y hy=>a.sur y hy) (range_subset_iff.mpr a.mem)
    rw[this,<-image_univ];exact a.conn.image _ a.cont.continuousOn
   have cb:IsPreconnected (Wb Φ'):=by
    have:Wb Φ'=range (Sb Φ'):=Subset.antisymm (fun y hy=>b.sur y hy) (range_subset_iff.mpr b.mem)
    rw[this,<-image_univ];exact b.conn.image _ b.cont.continuousOn
   have z:=a.mem (ja (lp 0));have z':=b.mem (jb (lp 0))
   refine⟨V0 Φ',h'.V0m,hV,?_,?_⟩<;>rw[h'.V0S]
   ·exact⟨_,Or.inl z⟩
   ·exact IsPreconnected.union _ z z' ca cb
  ·obtain⟨V,a,-,b,E,_,q,T,c,⟨e⟩,-⟩:=(h.flat p hp hO).ann hU
   refine⟨V,a,b,⟨_,c.mem e⟩,?_⟩
   have:V\S=range q:=Subset.antisymm (fun y hy=>c.sur y hy) (range_subset_iff.mpr c.mem)
   rw[this,<-image_univ];exact c.conn.image _ c.cont.continuousOn
 ·obtain⟨V,a,b,c⟩:=MMloc p (iM hU (h.clo.isOpen_compl.mem_nhds hp))
  have:V\S=V:=sdiff_eq_left.mpr (Set.disjoint_left.mpr fun x hx=>(b hx).2)
  exact⟨V,a,fun x hx=>(b hx).1,by rw[this];exact⟨p,mn a⟩,by rwa[this]⟩
def Triv (S:Set MM) (m:MM->MM->G) (s:MM):Prop:=∃V∈𝓝 s,∃f,LB m f (V\S)
lemma FL.dich {s:MM} (h:FL S s) {m:MM->MM->G} (hm:LC m Sᶜ) {U:Set MM} (hU:U∈𝓝 s):∃V:Set MM,V∈𝓝 s∧IsOpen V∧V⊆U∧∃(E:Type) (_:Ts E) (q:E->MM) (T:E->E),
  Ann (V\S) q T∧∃g κ,(∀c,PR m q g c)∧(∀c,g (T c)=g c+κ)∧(κ=0->∃f,LB m f (V\S))∧∀s'∈V∩S,Triv S m s'->κ=0:=by
 obtain⟨V,h1,h2,h3,E,tE,q,T,h4,-,h5⟩:=h.ann hU
 obtain⟨g,κ,h6,h7⟩:=h4.prim (hm.mono fun x hx=>hx.2)
 refine⟨V,h1,h2,h3,E,tE,q,T,h4,g,κ,h6,h7,fun h0=>?_,fun s' hs' ht=>?_⟩
 ·obtain⟨f,hf,-⟩:=h4.desc' h6 (fun c=>by rw[h7,h0,add_zero])
  exact⟨f,hf⟩
 ·obtain⟨V',hV',f,hf⟩:=ht
  obtain⟨c,c1,c2,c3⟩:=h5 s' hs' V' hV'
  have:=pathEq (E2:=MM) (q2:=id) c1 (h4.cont.comp c1) (fun θ=>rfl) (fun θ=>h6 _) (fun θ=>hf.pr ⟨c2 θ,(h4.mem _).2⟩) 1 0
  simp only[Function.comp,c3,h7,h4.qT,sub_self,add_sub_cancel_left] at this
  exact this
lemma SD.pt (h:SD S O Φ):Φ.symm (ce (5*(-1)),ce (4*(-1)))∈S\{O}:=by
 have hn:∀n:ℕ,n≠0->‖ce (n*(-1))‖<1:=fun n hn=>by
  rw[Cx.norm_exp,<-Real.exp_zero];apply Real.exp_lt_exp.mpr;simpa using Nat.pos_of_ne_zero hn
 have h5:=hn 5 (by norm_num);have h4:=hn 4 (by norm_num)
 push_cast at h5 h4
 have ht:=h.big _ _ h5 h4
 constructor
 ·rw[h.crv _ (Φ.map_target ht) (by rw[Φ.right_inv ht];exact h5) (by rw[Φ.right_inv ht];exact h4),Φ.right_inv ht]
  simp only[];rw[<-Cx.exp_nat_mul,<-Cx.exp_nat_mul];congr 1;push_cast;ring
 ·intro e
  have:=Φ.right_inv ht
  rw[mem_singleton_iff.mp e,h.zer] at this
  exact Cx.exp_ne_zero _ (congrArg pF this).symm
lemma SD.GT (h:SD S O Φ) {m:MM->MM->G} (hm:LC m Sᶜ) (ht:∃s∈S,s≠O∧Triv S m s):∃f,LB m f Sᶜ:=by
 classical
 obtain⟨s0,hs0,hs0',t0⟩:=ht
 have al:∀s∈S\{O},Triv S m s:=fun s hs=>by
  have:=const_of_loc h.conn (g:=fun s=>if Triv S m s then(1:ℤ) else 0) (fun y hy=>by
   obtain⟨V,h1,h2,-,E,_,q,T,-,g,κ,-,-,h3,h4⟩:=(h.flat y hy.1 hy.2).dich hm univ_mem
   refine⟨V,h1,fun a ha=>?_⟩
   have:Triv S m a↔Triv S m y:=by
    constructor<;>intro h'
    ·exact⟨V,h1,h3 (h4 a ⟨ha.1,ha.2.1⟩ h')⟩
    ·exact⟨V,h2.mem_nhds ha.1,h3 (h4 y ⟨mn h1,hy.1⟩ h')⟩
   simp only[this]) s hs s0 ⟨hs0,hs0'⟩
  simp only[if_pos t0] at this
  by_contra hc;simp[hc] at this
 have tO:Triv S m O:=by
  obtain⟨V,hV,g,hg⟩:=al _ h.pt
  have:=O_triv h.big (hm.mono (by rw[<-h.V0S];exact fun x hx=>hx.2)) (A:=-1) (by simp) hV (g:=g)
   (fun y hy=>hg y ⟨hy.1,by have:=hy.2;rw[<-h.V0S] at this;exact this.2⟩)
  exact⟨V0 Φ,h.V0m,by rw[h.V0S];exact this⟩
 obtain⟨m',h1,h2,h3⟩:=RSext h.lns h.clo (m:=m) fun p=>by
  by_cases hp:p∈S
  ·have:Triv S m p:=by by_cases e:p=O;exacts [e▸tO,al p ⟨hp,e⟩]
   obtain⟨V,hV,f,hf⟩:=this
   refine⟨V,hV,f,fun y hy=>?_⟩
   obtain⟨W,hW,a⟩:=hf y hy
   exact⟨W,hW,fun a' ha b hb=>a a' ha.1 b hb.1⟩
  ·obtain⟨W,hW,hg⟩:=hm p hp
   refine⟨interior W,interior_mem_nhds.mpr hW,fun a=>m p a,fun y hy=>⟨interior W,isOpen_interior.mem_nhds hy.1,fun a ha b hb=>?_⟩⟩
   simp only[];rw[<-hg p (mn hW) a (iS ha.1) b (iS hb.1)];abel
 obtain⟨f,hf⟩:=H1M h1
 refine⟨f+h2,fun y hy=>?_⟩
 obtain⟨W,hW,a⟩:=hf y;obtain⟨W',hW',a'⟩:=h3 y hy
 refine⟨W∩W',iM hW hW',fun p hp q hq=>?_⟩
 rw[a' p hp.2 q hq.2,a p hp.1 q hq.1];simp only[Pi.add_apply];abel
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
variable{S:Set MM} {O:MM} {Φ:OH MM (ℂ× ℂ)} {G:Type} [AG G] {ε:MM->MM->Zm 2}
lemma locK {X:Type} [PseudoMetricSpace X] {K:Set X} (hK:IsCompact K) {P:Set X->Prop} (h:∀y∈K,∃W∈𝓝 y,P W):
  ∃r>0,∀x∈K,∃W,P W∧ball x r⊆W:=by
 choose! W hW hP using h
 obtain⟨r,hr,h1⟩:=lebesgue_number_lemma_of_metric (c:=fun i:K=>interior (W i)) hK (fun i=>isOpen_interior)
  (fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mi.mpr (hW x hx)⟩)
 exact⟨r,hr,fun x hx=>by obtain⟨i,hi⟩:=h1 x hx;exact⟨W i,hP i i.2,hi.trans iS⟩⟩
lemma cl_K (ρ:ℝ):IsClosed {y:MM | ρ<=infDist y S}:=isClosed_le cK (continuous_infDist_pt S)
lemma pos_S (hS : IsClosed S) (hne : S.Nonempty) {y : MM} : y ∉ S ↔ 0 < infDist y S := hS.notMem_iff_infDist_pos hne
lemma locN (hS:IsClosed S) (hne:S.Nonempty) {φ ψ:Ls ZZ->G} {ρ1:ℝ} (h1:0<ρ1) (h:∀y,y∉S->infDist y S<ρ1->∃W∈𝓝 y,∀z:ZZ,z.1∈W->
  ∀l,(∀w∈l,w.1∈W∧w=sec ε z w.1)->φ l=ψ l):EqN ε S φ ψ:=by
 refine ⟨ρ1 / 2, by positivity, fun ρ hρ => ?_⟩
 have hK : IsCompact ({y : MM | ρ ≤ infDist y S} ∩ {y | infDist y S ≤ ρ1 / 2}) := ((cl_K ρ).inter (isClosed_le (continuous_infDist_pt S) cK)).isCompact
 obtain ⟨r, hr, h2⟩ := locK hK (fun y hy => h y ((pos_S hS hne).mpr (hρ.trans_le hy.1)) (hy.2.trans_lt (by linarith)))
 refine⟨r,hr,fun z l a b c=>?_⟩
 obtain⟨W,hW,h3⟩:=h2 z.1 ⟨a,b.le⟩
 exact hW z (h3 (mem_ball_self hr)) l fun w hw=>⟨h3 (by rw[mem_ball'];exact(c w hw).1),(c w hw).2⟩
lemma locL (hS:IsClosed S) (hne:S.Nonempty) {φ ψ:Ls ZZ->G} (h:∀y,y∉S->∃W∈𝓝 y,∀z:ZZ,z.1∈W->
  ∀l,(∀w∈l,w.1∈W∧w=sec ε z w.1)->φ l=ψ l):EqL ε S φ ψ:=by
 intro ρ hρ
 obtain ⟨r, hr, h2⟩ := locK (cl_K (S := S) ρ).isCompact (fun y hy => h y ((pos_S hS hne).mpr (hρ.trans_le hy)))
 refine⟨r,hr,?_⟩
 rintro l ⟨z,a,c⟩
 obtain⟨W,hW,h3⟩:=h2 z.1 a
 exact hW z (h3 (mem_ball_self hr)) l fun w hw=>⟨h3 (by rw[mem_ball'];exact(c w hw).1),(c w hw).2⟩
def f0 (F:ZZ->G):Ls ZZ->G
 | [w]=>F w
 | _=>0
lemma f0_odd {F:ZZ->G} (h:OddF F):Odd' (f0 F):=fun l=>by
 match l with
 | []=>simp[f0]
 | [w]=>exact h w.1 w.2
 | _::_::_=>simp[f0]
lemma f0_dg (F:ZZ->G):Dg 0 (f0 F):=fun l hl=>by
 match l with
 | []=>rfl
 | [w]=>simp at hl
 | _::_::_=>rfl
lemma dl2 (φ:Ls ZZ->G) (a b:ZZ):dl φ [a,b]=φ [b]-φ [a]+φ []-φ []:=by simp[dl_cons,dl_nil]
lemma dl3 (φ:Ls ZZ->G) (a b c:ZZ):dl φ [a,b,c]=φ [b,c]-φ [a,c]+φ [a,b]:=by simp[dl_cons,dl_nil];abel
lemma sec2 {W:Set MM} (hg:Good ε W) {z:ZZ} (hz:z.1∈W) {p q:MM} (hp:p∈W) (hq:q∈W):sec ε z q=(q,z.2+ε z.1 p+ε p q):=by
 simp only[sec];rw[<-hg _ hz _ hp _ hq,add_assoc]
lemma LBt.eqN (hS:IsClosed S) (hne:S.Nonempty) (he:LC ε Sᶜ) {Λ:Ls ZZ->G} (hd:Dg 1 Λ) {F:ZZ->G} {ρ1:ℝ} (h1:0<ρ1)
  (h:LBt ε Λ F {y | y∉S∧infDist y S<ρ1}):EqN ε S Λ (dl (f0 F)):=by
 refine locN hS hne h1 fun y hy hy'=>?_
 obtain⟨W,hW,hg⟩:=he y hy;obtain⟨W',hW',a⟩:=h y ⟨hy,hy'⟩
 refine⟨W∩W',iM hW hW',fun z hz l hl=>?_⟩
 by_cases h2:l.length=2
 ·obtain⟨u,v,rfl⟩:=Ls.length_eq_two.mp h2
  obtain⟨hu,eu⟩:=hl u (by simp);obtain⟨hv,ev⟩:=hl v (by simp)
  rw[sec2 hg hz.1 hu.1 hv.1] at ev
  rw[dl2,eu,ev];simp only[sec,f0,sub_zero,add_zero]
  exact a _ hu.2 _ hv.2 _
 ·rw[hd l h2,(f0_dg F).dl l h2]
lemma EqN.lct (hS:IsClosed S) (hne:S.Nonempty) (he:LC ε Sᶜ) {Λ:Ls ZZ->G} (h:EqN ε S (Mo397765.dl Λ) 0):∃ρ1>0,LCt ε Λ {y | y∉S∧infDist y S<ρ1}:=by
 obtain⟨ρ1,h1,h2⟩:=h
 refine⟨ρ1,h1,fun y hy=>?_⟩
 obtain⟨r,hr,h3⟩:=h2 _ ((pos_S hS hne).mp hy.1)
 obtain⟨W,hW,hg⟩:=he y hy.1
 refine⟨W∩ball y r,iM hW (ball_mem_nhds _ hr),hg.mono inter_subset_left,fun p0 a0 p1 a1 p2 a2 s=>?_⟩
 have hy0:=mn hW
 have:=h3 (y,s-ε y p0) [(p0,s),(p1,s+ε p0 p1),(p2,s+ε p0 p2)] le_rfl hy.2 (by
  intro w hw
  simp only[Ls.mem_cons,Ls.not_mem_nil,or_false] at hw
  rcases hw with rfl | rfl | rfl
  ·exact⟨mem_ball'.mp a0.2,by simp[sec]⟩
  ·exact⟨mem_ball'.mp a1.2,by rw[sec2 hg hy0 a0.1 a1.1];simp⟩
  ·exact⟨mem_ball'.mp a2.2,by rw[sec2 hg hy0 a0.1 a2.1];simp⟩)
 rw[dl3] at this;simp only[Pi.zero_apply] at this
 rw[<-sub_eq_zero,<-this];abel
lemma SD.OS (h:SD S O Φ):O∈S:=(h.crv O h.src (by simp[h.zer]) (by simp[h.zer])).mpr (by simp[h.zer])
lemma SD.ne (h:SD S O Φ):S.Nonempty:=⟨O,h.OS⟩
lemma SD.nT (h:SD S O Φ) (he:LC ε Sᶜ) (hn:¬∃f,LB ε f Sᶜ) {s:MM} (hs:s∈S):¬Triv S ε s:=fun ht=>by
 by_cases e:s=O
 ·subst e
  obtain⟨V,hV,f,hf⟩:=ht
  obtain⟨Φ',h',h1,-⟩:=h.scale (interior_mem_nhds.mpr hV)
  have hp:=h'.pt
  refine hn (h.GT he ⟨_,hp.1,hp.2,V,mi.mp (h1 ?_),f,hf⟩)
  have hn:∀n:ℕ,n≠0->‖ce (n*(-1))‖<1:=fun n hn=>by
   rw[Cx.norm_exp,<-Real.exp_zero];apply Real.exp_lt_exp.mpr;simpa using Nat.pos_of_ne_zero hn
  have h5:=hn 5 (by norm_num);have h4:=hn 4 (by norm_num)
  push_cast at h5 h4
  have ht:=h'.big _ _ h5 h4
  exact⟨Φ'.map_target ht,by rw[Φ'.right_inv ht];exact h5,by rw[Φ'.right_inv ht];exact h4⟩
 ·exact hn (h.GT he ⟨s,hs,e,ht⟩)
lemma SD.twf (hG:∀x:G,∃y,(2:ℤ)•y=x) (h:SD S O Φ) (he:LC ε Sᶜ) (hn:¬∃f,LB ε f Sᶜ) {s:MM} (hs:s∈S) (hO:s≠O) {Λ:Ls ZZ->G} (ho:Odd' Λ) {U:Set MM} (hU:U∈𝓝 s)
  (hc:LCt ε Λ (U\S)):∃V∈𝓝 s,∃F,OddF F∧LBt ε Λ F (V\S):=by
 obtain⟨V,h1,-,h3,E,_,q,T,A,g,κ,p1,p2,p3,-⟩:=(h.flat s hs hO).dich he hU
 have k:κ=1:=by
  by_contra k
  have k0:κ=0:=(show ∀x:Zm 2,x≠1->x=0 by decide) _ k
  exact h.nT he hn hs ⟨V,h1,p3 k0⟩
 subst k
 obtain⟨F,a,b⟩:=A.tw1 hG p1 p2 ho (hc.mono fun x hx=>⟨h3 hx.1,hx.2⟩)
 exact⟨V,h1,F,a,b⟩
lemma SD.unq (h:SD S O Φ) (he:LC ε Sᶜ) (hn:¬∃f,LB ε f Sᶜ) {s:MM} (hs:s∈S) {V:Set MM} (hV:V∈𝓝 s) (hc:IsPreconnected (V\S)) {F:ZZ->G}
  (oF:OddF F) (h0:LBt ε 0 F (V\S)) {p:MM} (hp:p∈V\S) (t:Zm 2):(2:ℤ)•F (p,t)=0:=by
 classical
 by_contra hne
 set c0:=F (p,0) with hc0
 have h2:(2:ℤ)•c0≠0:=fun h=>hne (by rw[oF.chi p t 0,smul_comm,<-hc0,h,smul_zero])
 have loc:∀y∈V\S,∃W∈𝓝 y,∀a∈W,∀b∈W,F (b,0)=chi (ε a b)•F (a,0):=fun y hy=>by
  obtain⟨W,hW,a⟩:=h0 y hy
  refine⟨W,hW,fun x hx b hb=>?_⟩
  have:=a x hx b hb 0
  rw[Pi.zero_apply,zero_add] at this
  rw[<-sub_eq_zero.mp this.symm,oF.chi b (ε x b) 0,add_zero,<-mul_smul,chi_sq,one_smul]
 have al:∀y∈V\S,∃e,F (y,0)=chi e•c0:=fun y hy=>by
  have:=const_of_loc hc (g:=fun y=>if ∃e,F (y,0)=chi e•c0 then(1:ℤ) else 0) (fun y hy=>by
   obtain⟨W,hW,a⟩:=loc y hy
   refine⟨W,hW,fun x hx=>?_⟩
   have:(∃e,F (x,0)=chi e•c0)↔∃e,F (y,0)=chi e•c0:=by
    constructor<;>rintro⟨e,he⟩
    ·exact⟨ε x y+e,by rw[a x hx.1 y (mn hW),he,<-mul_smul,chi_add]⟩
    ·exact⟨ε y x+e,by rw[a y (mn hW) x hx.1,he,<-mul_smul,chi_add]⟩
   simp only[this]) y hy p hp
  have hp':∃e,F (p,0)=chi e•c0:=⟨0,by simp[chi,hc0]⟩
  simp only[if_pos hp'] at this
  by_contra hh;simp only[if_neg hh] at this;exact zero_ne_one this
 choose! e he' using al
 have inj:∀a b:Zm 2,chi a•c0=chi b•c0->a=b:=fun a b hab=>by
  by_contra hab'
  have:=(show ∀a b:Zm 2,a≠b->(a=0∧b=1)∨(a=1∧b=0) by decide) a b hab'
  have c1:chi 1=-1:=by simp[chi]
  rcases this with⟨rfl,rfl⟩ | ⟨rfl,rfl⟩<;>rw[chi_zero,c1,one_smul,neg_smul,one_smul] at hab
  ·exact h2 (by rw[two_smul];nth_rewrite 1 [hab];exact neg_add_cancel _)
  ·exact h2 (by rw[two_smul];nth_rewrite 1 [<-hab];exact neg_add_cancel _)
 refine h.nT he hn hs ⟨interior V,interior_mem_nhds.mpr hV,e,fun y hy=>?_⟩
 obtain⟨W,hW,a⟩:=loc y ⟨iS hy.1,hy.2⟩
 have oU:IsOpen (interior V\S):=isOpen_interior.sdiff h.clo
 refine⟨W∩(interior V\S),iM hW (oU.mem_nhds hy),fun x hx z hz=>?_⟩
 have h3:=a x hx.1 z hz.1
 rw[he' x ⟨iS hx.2.1,hx.2.2⟩,he' z ⟨iS hz.2.1,hz.2.2⟩,<-mul_smul,<-chi_add] at h3
 rw[inj _ _ h3,add_sub_cancel_right]
lemma LBt.sub {U:Set MM} {Λ Λ':Ls ZZ->G} {F F':ZZ->G} (h:LBt ε Λ F U) (h':LBt ε Λ' F' U):LBt ε (Λ-Λ') (F-F') U:=fun y hy=>by
 obtain⟨W,hW,a⟩:=h y hy;obtain⟨W',hW',a'⟩:=h' y hy
 exact⟨W∩W',iM hW hW',fun p hp q hq s=>by simp only[Pi.sub_apply];rw[a p hp.1 q hq.1,a' p hp.2 q hq.2];abel⟩
lemma LBt.mono {U V:Set MM} {Λ:Ls ZZ->G} {F:ZZ->G} (h:LBt ε Λ F U) (hV:V⊆U):LBt ε Λ F V:=fun y hy=>h y (hV hy)
lemma OddF.sub {F F':ZZ->G} (h:OddF F) (h':OddF F'):OddF (F-F'):=fun p s=>by simp only[Pi.sub_apply];rw[h,h'];abel
lemma H1S {m:S2->S2->G} (hm:Coc1 m):Cob1 m:=by
 obtain⟨f,hf⟩:=H1M (m:=fun p q:MM=>m p.1 q.1) fun z=>by
  obtain⟨U,hU,h⟩:=hm z.1
  exact⟨_,continuousAt_fst hU,fun a ha b hb c hc=>h _ ha _ hb _ hc⟩
 refine⟨fun a=>f (a,soP),fun z=>?_⟩
 obtain⟨U,hU,h⟩:=hf (z,soP)
 exact⟨_,(Ct.prodMk_left soP).continuousAt hU,fun a ha b hb=>h _ ha _ hb⟩
lemma SD.H1 (h:SD S O Φ) {c:MM->MM->G} {δ:ℝ} (hδ:0<δ) (hc:∀s∈S,∀s1∈S,∀s2∈S,∀s3∈S,dist s1 s<δ->dist s2 s<δ->dist s3 s<δ->c s1 s2+c s2 s3=c s1 s3):
  ∃g:MM->G,∃δ'>0,∀s1∈S,∀s2∈S,dist s1 s2<δ'->c s1 s2=g s2-g s1:=by
 obtain⟨F0,h1,h2,h3,-⟩:=h.par
 have mS:∀a,F0 a∈S:=fun a=>h3▸mem_range_self a
 obtain⟨g,hg⟩:=H1S (m:=fun a b=>c (F0 a) (F0 b)) fun z=>⟨F0 ⁻¹' ball (F0 z) δ,h1.continuousAt (ball_mem_nhds _ hδ),fun a ha b hb d hd=>
  hc _ (mS z) _ (mS a) _ (mS b) _ (mS d) ha hb hd⟩
 have em:=h1.isClosedEmbedding h2
 obtain⟨δ',h4,h5⟩:=locK h.clo.isCompact (P:=fun W=>∀a b,F0 a∈W->F0 b∈W->c (F0 a) (F0 b)=g b-g a) fun s hs=>by
  obtain⟨a,rfl⟩:=h3.symm▸hs
  obtain⟨U,hU,h⟩:=hg a
  rw[em.isInducing.nhds_eq_comap] at hU
  obtain⟨W,hW,hWU⟩:=hU
  exact⟨W,hW,fun x y hx hy=>h _ (hWU hx) _ (hWU hy)⟩
 haveI:Nonempty S2:=⟨soP⟩
 have inv:∀a,Function.invFun F0 (F0 a)=a:=Function.leftInverse_invFun h2
 refine⟨fun s=>g (Function.invFun F0 s),δ',h4,fun s1 a1 s2 a2 d=>?_⟩
 obtain⟨W,hW,hb⟩:=h5 s1 a1
 obtain⟨x,rfl⟩:=h3.symm▸a1;obtain⟨y,rfl⟩:=h3.symm▸a2
 simp only[inv];exact hW x y (hb (mem_ball_self h4)) (hb (mem_ball'.mpr d))
lemma SD.glue (h:SD S O Φ) (he:LC ε Sᶜ) (hn:¬∃f,LB ε f Sᶜ) {Λ:Ls ZZ->G}
  (hl:∀s∈S,∃V∈𝓝 s,∃F,OddF F∧LBt ε Λ F (V\S)):∃F,OddF F∧∃ρ1>0,LBt ε Λ F {y | y∉S∧infDist y S<ρ1}:=by
 classical
 have cS:IsCompact S:=h.clo.isCompact
 obtain⟨δ,hδ,h1⟩:=locK cS (P:=fun V=>∃F,OddF F∧LBt ε Λ F (V\S)) hl
 have h1':∀s∈S,∃F,OddF F∧LBt ε Λ F (ball s δ\S):=fun s hs=>by
  obtain⟨V,⟨F,a,b⟩,c⟩:=h1 s hs
  exact⟨F,a,b.mono (diff_subset_diff_left c)⟩
 choose! FF o1 b1 using h1'
 obtain⟨δ0,hδ0,h2⟩:=locK cS (P:=fun V=>∃s'∈S,V∈𝓝 s'∧V⊆ball s' (δ/4)∧IsPreconnected (V\S)) fun s hs=>by
  obtain⟨V,a,b,-,c⟩:=h.lns s _ (ball_mem_nhds s (show 0<δ/4 by positivity))
  exact⟨V,a,s,hs,a,b,c⟩
 set δ':=min δ0 (δ/4) with hδ'
 have d0:0<δ':=by positivity
 have d1:δ'<=δ0:=ml _ _
 have d2:δ'<=δ/4:=mr _ _
 have key:∀s∈S,∀s1∈S,∀s2∈S,dist s1 s<2*δ'->dist s2 s<2*δ'->∀p∈ball s δ'\S,∀q∈ball s δ'\S,∀t t',
   (2:ℤ)•(FF s2 (p,t)-FF s1 (p,t))=0∧FF s2 (p,t)-FF s1 (p,t)=FF s2 (q,t')-FF s1 (q,t'):=by
  intro s hs s1 a1 s2 a2 e1 e2 p hp q hq t t'
  obtain⟨V,⟨s',hs',c1,c2,c3⟩,c4⟩:=h2 s hs
  have sV:∀x,dist x s<2*δ'->V⊆ball x δ:=fun x hx y hy=>by
   have f1:=mem_ball.mp (c2 hy);have f2:=mem_ball'.mp (c2 (c4 (mem_ball_self hδ0)));rw[dc] at hx
   exact mem_ball.mpr (by linarith[dist_triangle4 y s' s x])
  have b2:=((b1 _ a2).mono (diff_subset_diff_left (sV _ e2))).sub ((b1 _ a1).mono (diff_subset_diff_left (sV _ e1)))
  rw[sub_self] at b2
  have od:=(o1 _ a2).sub (o1 _ a1)
  have u:=fun p hp t=>h.unq he hn hs' c1 c3 od b2 (p:=p) hp t
  have ind:∀p∈V\S,∀t t',(FF s2-FF s1) (p,t)=(FF s2-FF s1) (p,t'):=fun p hp t t'=>by
   have h0:=u p hp t'
   rw[two_smul] at h0
   rw[od.chi p t t'];unfold chi;split_ifs
   ·rw[one_smul]
   ·rw[neg_smul,one_smul];exact neg_eq_of_add_eq_zero_left h0
  have vp:∀x∈ball s δ'\S,x∈V\S:=fun x hx=>⟨c4 (ball_subset_ball d1 hx.1),hx.2⟩
  refine⟨u p (vp p hp) t,?_⟩
  have:=const_of_loc c3 (g:=fun p=>(FF s2-FF s1) (p,0)) (fun y hy=>by
   obtain⟨W,hW,a⟩:=b2 y hy
   refine⟨W,hW,fun x hx=>?_⟩
   have:=a y (mn hW) x hx.1 0
   rw[Pi.zero_apply] at this
   show(FF s2-FF s1) (x,0)=_
   rw[ind x hx.2 0 (0+ε y x)];exact(sub_eq_zero.mp this.symm)) p (vp p hp) q (vp q hq)
  have e3:=ind p (vp p hp) t 0;have e4:=ind q (vp q hq) t' 0
  simp only[Pi.sub_apply] at this e3 e4
  rw[e3,e4,this]
 have pt:∀s∈S,∃p,p∈ball s (δ'/2)\S:=fun s hs=>by
  obtain⟨V,-,b,⟨p,hp⟩,-⟩:=h.lns s _ (ball_mem_nhds s (show 0<δ'/2 by positivity))
  exact⟨p,b hp.1,hp.2⟩
 choose! P hP using pt
 let T:AS G:=(zmultiplesHom (G→+G) (AM.id G) 2).ker
 have hT:∀x,x∈T↔(2:ℤ)•x=0:=fun x=>by simp[T,AM.mem_ker]
 let c:MM->MM->T:=fun s1 s2=>if hh:FF s2 (P s1,0)-FF s1 (P s1,0)∈T then⟨_,hh⟩ else 0
 have Pb:∀s∈S,P s∈ball s δ'\S:=fun s hs=>⟨ball_subset_ball (by linarith) (hP s hs).1,(hP s hs).2⟩
 have cv:∀s∈S,∀s1∈S,∀s2∈S,dist s1 s<δ'/2->dist s2 s<δ'->∀p∈ball s δ'\S,∀t,((c s1 s2:T):G)=FF s2 (p,t)-FF s1 (p,t):=by
  intro s hs s1 a1 s2 a2 e1 e2 p hp t
  have hQ:P s1∈ball s δ'\S:=⟨by have:=mem_ball.mp (hP s1 a1).1;exact mem_ball.mpr (by linarith[dist_triangle (P s1) s1 s]),(hP s1 a1).2⟩
  have k:=key s hs s1 a1 s2 a2 (by linarith) (by linarith) _ hQ p hp 0 t
  simp only[c];rw[dif_pos (show FF s2 (P s1,0)-FF s1 (P s1,0)∈T from(hT _).mpr k.1)];exact k.2
 obtain⟨g,δ1,hδ1,hg⟩:=h.H1 (c:=c) (δ:=δ'/2) (by positivity) fun s hs s1 a1 s2 a2 s3 a3 e1 e2 e3=>by
  apply St.ext
  rw[AS.coe_add,cv s hs s1 a1 s2 a2 e1 (by linarith) _ (Pb s hs) 0,cv s hs s2 a2 s3 a3 e2 (by linarith) _ (Pb s hs) 0,cv s hs s1 a1 s3 a3 e1 (by linarith) _ (Pb s hs) 0];abel
 choose r r1 r2 using fun y:MM=>cS.exists_infDist_eq_dist h.ne y
 set η:=min (δ'/8) (δ1/8) with hη
 have n0:0<η:=by positivity
 have n1:η<=δ'/8:=ml _ _
 have n2:η<=δ1/8:=mr _ _
 refine⟨fun w=>FF (r w.1) w-(g (r w.1):G),fun p s=>?_,η,n0,fun y hy=>?_⟩
 ·have:=(g (r p)).2
  have h0:(2:ℤ)•((g (r p):T):G)=0:=(hT _).mp this
  rw[two_smul] at h0
  simp only[];rw[o1 _ (r1 p),neg_sub,sub_eq_add_neg,neg_eq_of_add_eq_zero_left h0];abel
 have hy1:dist y (r y)<η:=by rw[<-r2];exact hy.2
 have ag:∀p,dist p y<η->infDist p S<η->p∉S->∀t,FF (r p) (p,t)-(g (r p):G)=FF (r y) (p,t)-(g (r y):G):=fun p hp hp' hpS t=>by
  rw[r2] at hp'
  have d3:dist (r y) (r p)<3*η:=by
   have:=dist_triangle4 (r y) y p (r p);rw[dc (r y) y,dc y p] at this;linarith
  have:=cv (r y) (r1 y) (r y) (r1 y) (r p) (r1 p) (by rw[dist_self];positivity) (by rw[dc];linarith) p
   ⟨mem_ball.mpr (by linarith[dist_triangle p y (r y)]),hpS⟩ t
  rw[hg _ (r1 y) _ (r1 p) (by linarith),AS.coe_sub] at this
  rw[sub_eq_sub_iff_sub_eq_sub,<-this]
 obtain⟨W,hW,a⟩:=b1 (r y) (r1 y) y ⟨mem_ball.mpr (by linarith),hy.1⟩
 have hO:{p | dist p y<η∧infDist p S<η∧p∉S}∈𝓝 y:=
  iM (ball_mem_nhds _ n0) (iM ((isOpen_lt (continuous_infDist_pt S) cK).mem_nhds hy.2) (h.clo.isOpen_compl.mem_nhds hy.1))
 refine⟨_,iM hW hO,fun p hp q hq s=>?_⟩
 simp only[]
 rw[ag p hp.2.1 hp.2.2.1 hp.2.2.2,ag q hq.2.1 hq.2.2.1 hq.2.2.2,a p hp.1 q hq.1 s];abel
def Scl (Φ Φ':OH MM (ℂ× ℂ)):Prop:=Φ'.source=Φ.source∧
  ∃τ:ℝ,0<τ∧τ<=1∧∀x,Φ x=((τ^5:ℝ)*(Φ' x).1,(τ^4:ℝ)*(Φ' x).2)
lemma SD.LT (h:SD S O Φ) (he:LC ε Sᶜ) (hn:¬∃f,LB ε f Sᶜ) {lq:Ls ZZ->AddCircle (1:ℚ)} (l1:Odd' lq) (l2:Dg 1 lq) (l3:EqN ε S (dl lq) 0)
  (hκ:∀Φ',SD S O Φ'->Scl Φ Φ'->∀σ κ,LB ε σ (Wa Φ')->MON Φ' σ lq κ->(κ=qz (4/5)∨κ=qz (-(4/5))))
  {Λ:Ls ZZ->AddCircle (1:ℚ)} (o:Odd' Λ) (d:Dg 1 Λ) (c:EqN ε S (dl Λ) 0):
  ∃k:ℤ,∃F:Ls ZZ->AddCircle (1:ℚ),Odd' F∧Dg 0 F∧EqN ε S Λ (fun l=>k•lq l+dl F l):=by
 have dv:∀x:AddCircle (1:ℚ),∃y,(2:ℤ)•y=x:=fun x=>by
  obtain⟨y,rfl⟩:=qz_surj x
  exact⟨qz (y/2),by rw[<-mz];congr 1;simp only[zsmul_eq_mul];push_cast;ring⟩
 obtain⟨ρ1,h1,c1⟩:=c.lct h.clo h.ne he
 obtain⟨ρ2,h2,c2⟩:=l3.lct h.clo h.ne he
 have nb : ∀ s ∈ S, {y | infDist y S < min ρ1 ρ2} ∈ 𝓝 s := fun s hs => (isOpen_lt (continuous_infDist_pt S) cK).mem_nhds (by
  rw[mem_setOf_eq,infDist_zero_of_mem hs];positivity)
 obtain⟨Φ',h',hV,hs⟩:=h.scale (nb O h.OS)
 have hW:Wa Φ'∪Wb Φ'⊆Sᶜ:=by rw[<-h'.V0S];exact fun x hx=>hx.2
 have s1:Wa Φ'∪Wb Φ'⊆{y | y∉S∧infDist y S<ρ1}:=fun x hx=>⟨hW hx,by rw[<-h'.V0S] at hx;exact(hV hx.1).trans_le (ml _ _)⟩
 have s2:Wa Φ'∪Wb Φ'⊆{y | y∉S∧infDist y S<ρ2}:=fun x hx=>⟨hW hx,by rw[<-h'.V0S] at hx;exact(hV hx.1).trans_le (mr _ _)⟩
 obtain⟨σ,hσ,q⟩:=O_LT (G:=AddCircle (1:ℚ)) dv h'.big (he.mono hW) (fun⟨f,hf⟩=>h.nT he hn h.OS ⟨V0 Φ',h'.V0m,f,by rw[h'.V0S];exact hf⟩)
 obtain⟨⟨κ,m1⟩,q1⟩:=q Λ o (c1.mono s1)
 have k1:=(q1 κ m1).1
 obtain⟨κl,m2⟩:=(q lq l1 (c2.mono s2)).1
 have k2:=hκ Φ' h' hs σ κl hσ m2
 obtain⟨j,hj⟩:∃j:ℤ,κ-j•κl=0:=by
  obtain⟨x,rfl⟩:=qz_surj κ
  rw[<-map_nsmul] at k1
  obtain⟨n,hn⟩:=(AddCircle.coe_eq_zero_iff (1:ℚ)).mp k1
  have hx:x=n/5:=by simp at hn;linarith
  rcases k2 with rfl | rfl
  ·refine⟨-n,?_⟩
   have:x-(-n)•(4/5:ℚ)=((n:ℤ):ℚ):=by rw[hx];simp only[zsmul_eq_mul];push_cast;ring
   rw[<-mz,<-ms,this,qz_int]
  ·refine⟨n,?_⟩
   have:x-n•(-(4/5):ℚ)=((n:ℤ):ℚ):=by rw[hx];simp only[zsmul_eq_mul];push_cast;ring
   rw[<-mz,<-ms,this,qz_int]
 have o':Odd' (Λ-j•lq):=o.sub (l1.zsmul j)
 have c' : LCt ε (Λ - j • lq) {y | y ∉ S ∧ infDist y S < min ρ1 ρ2} := fun y hy => by
  obtain⟨W,hW,g,a⟩:=c1 y ⟨hy.1,hy.2.trans_le (ml _ _)⟩
  obtain⟨W',hW',-,a'⟩:=c2 y ⟨hy.1,hy.2.trans_le (mr _ _)⟩
  refine⟨W∩W',iM hW hW',g.mono inter_subset_left,fun p0 h0 p1 h1 p2 h2 s=>?_⟩
  simp only[Pi.sub_apply,Pi.smul_apply]
  rw[<-a p0 h0.1 p1 h1.1 p2 h2.1 s,<-a' p0 h0.2 p1 h1.2 p2 h2.2 s,smul_add];abel
 obtain⟨F,oF,ρ3,h3,bF⟩:=h.glue he hn (Λ:=Λ-j•lq) fun s hs=>by
  by_cases e:s=O
  ·subst e
   obtain⟨F,a,b⟩:=((q _ o' (c'.mono fun x hx=>⟨hW hx,by rw[<-h'.V0S] at hx;exact hV hx.1⟩)).2 _ (m1.sub (m2.zsmul j))).2 hj
   exact⟨V0 Φ',h'.V0m,F,a,by rw[h'.V0S];exact b⟩
  ·exact h.twf dv he hn hs e o' (nb s hs) (c'.mono fun x hx=>⟨hx.2,hx.1⟩)
 refine⟨j,f0 F,f0_odd oF,f0_dg F,?_⟩
 have:=(bF.eqN h.clo h.ne he (d.sub (l2.zsmul j)) h3).add (EqN.refl (j•lq))
 rw[sub_add_cancel] at this
 refine this.trans (EqN.of_EqL (EqL.of_eq (funext fun l=>?_)))
 simp only[Pi.add_apply,Pi.smul_apply];exact add_comm _ _
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
abbrev F2:=Zm 2
abbrev mF:F2→+F2→+F2:=AM.mul
noncomputable def al1 (l:Ls MM):F2:=(u1 (l.map fun x=>(x.1,soP)):F2)
noncomputable def al2 (l:Ls MM):F2:=(u1 (l.map fun x=>(x.2,soP)):F2)
noncomputable def be1 (l:Ls MM):F2:=(u1 (l.map fun x=>(soP,x.1)):F2)
noncomputable def be2 (l:Ls MM):F2:=(u1 (l.map fun x=>(soP,x.2)):F2)
lemma castF {X:Type*} (φ:Ls X->ℤ) (l:Ls X):dl (fun l=>(φ l:F2)) l=((dl φ l:ℤ):F2):=
 congrFun (dl_hom' (Int.castAddHom F2) φ) l
lemma nd_cast {X Y:Type*} (f:X->Y) {φ:Ls Y->ℤ} (h:Nd φ):Nd (fun l:Ls X=>(φ (l.map f):F2)):=by
 intro a x b;have:=h.comp_map f a x b;simp only[] at this ⊢;rw[this];simp
lemma f2_add (a b:F2):a-b=a+b:=by revert a b;decide
lemma UUspl:∃Nh:Ls (MM× MM)->F2,∀l,l.length=5->SmL (l.map q1)->SmL (l.map q2)->
  (UU l:F2)=cup mF 2 al1 al2 (l.map pF)+cup mF 2 be1 be2 (l.map pd)+
   cup mF 2 (fun l=>al1 (l.map pF)) (fun l=>be2 (l.map pd)) l+
   cup mF 2 (fun l=>al2 (l.map pF)) (fun l=>be1 (l.map pd)) l+dl Nh l:=by
 let n1:Ls (MM× MM)->F2:=fun l=>(N1 soP (l.map q1):F2)
 let n2:Ls (MM× MM)->F2:=fun l=>(N1 soP (l.map q2):F2)
 let A1:Ls (MM× MM)->F2:=fun l=>al1 (l.map pF)
 let A2:Ls (MM× MM)->F2:=fun l=>al2 (l.map pF)
 let B1:Ls (MM× MM)->F2:=fun l=>be1 (l.map pd)
 let B2:Ls (MM× MM)->F2:=fun l=>be2 (l.map pd)
 let U1:Ls (MM× MM)->F2:=fun l=>(u1 (l.map q1):F2)
 let U2:Ls (MM× MM)->F2:=fun l=>(u1 (l.map q2):F2)
 refine⟨fun l=>cup mF 1 n1 U2 l+cup mF 2 (fun l=>A1 l+B1 l) n2 l+mu1 A2 B1 l,fun l hl h1 h2=>?_⟩
 have sp1:∀m:Ls (MM× MM),SmL (m.map q1)->U1 m=B1 m+A1 m+dl n1 m:=fun m hm=>by
  have:=u1_split soP hm
  show((u1 (m.map q1):ℤ):F2)=_
  rw[this,<-dl_map,LM,LM];push_cast
  simp only[n1,A1,B1,castF,be1,al1,LM];rfl
 have sp2:∀m:Ls (MM× MM),SmL (m.map q2)->U2 m=B2 m+A2 m+dl n2 m:=fun m hm=>by
  have:=u1_split soP hm
  show((u1 (m.map q2):ℤ):F2)=_
  rw[this,<-dl_map,LM,LM];push_cast
  simp only[n2,A2,B2,castF,be2,al2,LM];rfl
 have sb:∀{q:MM× MM->S2× S2} {m k:Ls (MM× MM)},SmL (m.map q)->(∀x∈k,x∈m)->SmL (k.map q):=fun h hk=>
  h.sub fun p hp=>by obtain⟨x,hx,rfl⟩:=Lm.mp hp;exact Ls.mem_map_of_mem (hk x hx)
 have coc:∀(g:MM× MM->S2× S2) (m:Ls (MM× MM)),SmL (m.map g)->dl (fun l=>(u1 (l.map g):F2)) m=0:=fun g m hm=>by
  rw[castF,dl_map,u1_coc hm];simp
 have cA:∀m:Ls (MM× MM),(∀x∈m,x∈l)->dl A1 m=0∧dl A2 m=0∧dl B1 m=0:=fun m hm=>by
  have e1:A1=fun l=>(u1 (l.map fun x:MM× MM=>(x.1.1,soP)):F2):=funext fun k=>by simp only[A1,al1,LM];rfl
  have e2:A2=fun l=>(u1 (l.map fun x:MM× MM=>(x.1.2,soP)):F2):=funext fun k=>by simp only[A2,al2,LM];rfl
  have e3:B1=fun l=>(u1 (l.map fun x:MM× MM=>(soP,x.2.1)):F2):=funext fun k=>by simp only[B1,be1,LM];rfl
  rw[e1,e2,e3]
  refine⟨coc _ m ?_,coc _ m ?_,coc _ m ?_⟩
  ·have:=(sb h1 hm).fst soP;rw[LM] at this;exact this
  ·have:=(sb h2 hm).fst soP;rw[LM] at this;exact this
  ·have:=(sb h1 hm).snd soP;rw[LM] at this;exact this
 have L1:=leibniz mF 1 n1 U2 l (by omega)
 have L2:=leibniz mF 2 (fun l=>A1 l+B1 l) n2 l (by omega)
 have L3:=mu1_dl A2 B1 l hl (fun m hm=>(cA m fun x hx=>hm.subset hx).2.1) (fun m hm=>(cA m fun x hx=>hm.subset hx).2.2)
 have z1:cup mF 1 n1 (dl U2) l=0:=by
  unfold cup;rw[coc q2 _ (sb h2 fun x hx=>Ld hx)];simp
 have z2:cup mF 3 (dl fun l=>A1 l+B1 l) n2 l=0:=by
  have:=cA (l.take 4) fun x hx=>Lt hx
  unfold cup;rw[show dl (fun l=>A1 l+B1 l)=dl (A1+B1) from rfl,dl_add',Pi.add_apply,this.1,this.2.2];simp
 have e0:(UU l:F2)=U1 (l.take 3)*U2 (l.drop 2):=by rw[UU_eq];push_cast;rfl
 have t1:=sp1 (l.take 3) (sb h1 fun x hx=>Lt hx)
 have t2:=sp2 (l.drop 2) (sb h2 fun x hx=>Ld hx)
 have ed:dl (fun l=>cup mF 1 n1 U2 l+cup mF 2 (fun l=>A1 l+B1 l) n2 l+mu1 A2 B1 l) l=
   dl (cup mF 1 n1 U2) l+dl (cup mF 2 (fun l=>A1 l+B1 l) n2) l+dl (mu1 A2 B1) l:=by
  have:(fun l=>cup mF 1 n1 U2 l+cup mF 2 (fun l=>A1 l+B1 l) n2 l+mu1 A2 B1 l)=cup mF 1 n1 U2+cup mF 2 (fun l=>A1 l+B1 l) n2+mu1 A2 B1:=rfl
  rw[this,dl_add',dl_add'];rfl
 have g1:cup mF 2 al1 al2 (l.map pF)=A1 (l.take 3)*A2 (l.drop 2):=by
  show al1 ((l.map pF).take 3)*al2 ((l.map pF).drop 2)=_
  rw[<-Ls.map_take,<-Ls.map_drop]
 have g2:cup mF 2 be1 be2 (l.map pd)=B1 (l.take 3)*B2 (l.drop 2):=by
  show be1 ((l.map pd).take 3)*be2 ((l.map pd).drop 2)=_
  rw[<-Ls.map_take,<-Ls.map_drop]
 have g3:cup mF 2 (dl n1) U2 l=dl n1 (l.take 3)*U2 (l.drop 2):=rfl
 have g4:cup mF 2 (fun l=>A1 l+B1 l) (dl n2) l=(A1 (l.take 3)+B1 (l.take 3))*dl n2 (l.drop 2):=rfl
 have g5:cup mF 2 (fun l=>al1 (l.map pF)) (fun l=>be2 (l.map pd)) l=A1 (l.take 3)*B2 (l.drop 2):=rfl
 have g6:cup mF 2 (fun l=>al2 (l.map pF)) (fun l=>be1 (l.map pd)) l=A2 (l.take 3)*B1 (l.drop 2):=rfl
 rw[ed,L1,L2,L3,z1,z2,e0,t1,g1,g2,g5,g6,g4,show cup mF (1+1) (dl n1) U2 l=_ from g3]
 simp only[smul_zero,add_zero,zero_add,neg_one_sq,one_smul]
 linear_combination (A1 (l.take 3)+B1 (l.take 3))*t2
lemma UUsh:∃Nh:Ls (MM× MM)->F2,∃δ>0,∀t s:Ls MM,t.length=3->s.length=3->Fn δ t->Fn δ s->
  ((lift UU (sh t s):ℤ):F2)=al1 t*be2 s+al2 t*be1 s+dl (fun t'=>lift Nh (sh t' s)) t+dl (fun s'=>lift Nh (sh t s')) s:=by
 obtain⟨Nh,hN⟩:=UUspl
 obtain⟨δ,hδ,h0⟩:=fine_Sm
 refine⟨Nh,δ,hδ,fun t s ht hs h1 h2=>?_⟩
 obtain⟨⟨V1,a1,a2⟩,⟨V2,a3,a4⟩⟩:=h0 t h1
 obtain⟨⟨W1,b1,b2⟩,⟨W2,b3,b4⟩⟩:=h0 s h2
 have hm:=sh_mem {p:MM× MM | p.1∈t∧p.2∈s} _ t s rfl (fun x hx y hy=>⟨hx,hy⟩)
 have na1:Nd al1:=nd_cast _ u1_nd
 have na2:Nd al2:=nd_cast _ u1_nd
 have nb1:Nd be1:=nd_cast _ u1_nd
 have nb2:Nd be2:=nd_cast _ u1_nd
 have e1:((lift UU (sh t s):ℤ):F2)=lift (fun l=>(UU l:F2)) (sh t s):=(lift_homf (Int.castAddHom F2) UU _).symm
 rw[e1,lift_congr hm (ψ:=fun l=>cup mF 2 al1 al2 (l.map pF)+cup mF 2 be1 be2 (l.map pd)+
   cup mF 2 (fun l=>al1 (l.map pF)) (fun l=>be2 (l.map pd)) l+
   cup mF 2 (fun l=>al2 (l.map pF)) (fun l=>be1 (l.map pd)) l+dl Nh l) (fun l hl=>by
  refine hN l (by omega) ⟨V1,W1,a1,b1,fun p hp=>?_⟩ ⟨V2,W2,a3,b3,fun p hp=>?_⟩
  ·obtain⟨x,hx,rfl⟩:=Lm.mp hp
   exact⟨a2 x.1 (hl.1 x hx).1,b2 x.2 (hl.1 x hx).2⟩
  ·obtain⟨x,hx,rfl⟩:=Lm.mp hp
   exact⟨a4 x.1 (hl.1 x hx).1,b4 x.2 (hl.1 x hx).2⟩)]
 rw[lift_addf,lift_addf,lift_addf,lift_addf,sh_fst0 t (cup_nd mF 2 na1 na2) s (by omega),
  sh_snd0 _ t s rfl (cup_nd mF 2 nb1 nb2) (by omega),sh_prod mF 2 na1 nb2 t s ht (by rintro rfl;simp at hs),
  sh_prod mF 2 na2 nb1 t s ht (by rintro rfl;simp at hs),lift_dl,D_sh' t s (by omega),ma,mz,lift_lift,lift_lift]
 simp only[sg,ht];norm_num[dl,mF,add_assoc]
lemma KUN {φ:Ls MM->F2} (hd:∀l,l.length≠3->φ l=0) {δ:ℝ} (hδ:0<δ) (hc:∀l,Fn δ l->dl φ l=0):
  ∃ k0, ∀ k ≥ k0, ∃ ν : Ls MM → F2, (∀ l, l.length ≠ 2 → ν l = 0) ∧ ∃ δ' > 0, ∀ l, l.length = 3 → Fn δ' l →
   φ l=al1 l*lift (cup mF 2 be2 φ) (CC k)+al2 l*lift (cup mF 2 be1 φ) (CC k)+dl ν l:=by
 classical
 obtain⟨Nh,δ1,h1,hN⟩:=UUsh
 obtain⟨r,hr,hr1,k1,hT⟩:=TT_loc (δ/2) (by positivity)
 obtain⟨k2,hC⟩:=CC_Fn (lt_min hδ h1)
 refine⟨max k1 k2,fun k hk=>?_⟩
 have hC:=(hC k (le_of_max_le_right hk)).1
 let T:=TT (CC k)
 let W:Ls MM->Ch MM:=HH (fun t=>T t-of t) id
 let nt:Ls MM→Ls MM->F2:=fun t s=>lift Nh (sh t s)
 let ν1:Ls MM->F2:=fun t=>lift (cup mF 2 (nt t) φ) (CC k)
 refine⟨fun l=>if l.length=2 then ν1 l+lift φ (W l) else 0,fun l hl=>if_neg hl,min r δ1,lt_min hr h1,fun t ht hf=>?_⟩
 obtain⟨x,y,z,rfl⟩:=len3 ht
 set t:=[x,y,z] with ht'
 have hne:t≠[]:=by simp[ht']
 obtain⟨-,a2,a3⟩:=hT k (le_of_max_le_left hk) x t hne (by omega) (fun p hp=>(hf x (by simp[ht']) p hp).trans_le (ml _ _))
 have b1:dl (fun l=>if l.length=2 then ν1 l+lift φ (W l) else 0) t=dl ν1 t+dl (fun l=>lift φ (W l)) t:=by
  unfold dl
  rw[<-lift_addf]
  exact lift_congr (bd_mem t) (fun l hl=>if_pos (by omega))
 have b2:lift φ (T t)-φ t=dl (fun l=>lift φ (W l)) t:=by
  have:=congrArg (lift φ) a3
  rw[ms,lf,ma,lift_lift,<-lift_dl,lift_zero' a2 (fun l hl=>hc l (Fn_ball (x:=x) (by linarith) hl.1)),zero_add] at this
  exact this
 have b3:lift φ (T t)=lift (fun s=>((lift UU (sh t (s.take 3)):ℤ):F2)*φ (s.drop 2)) (CC k):=by
  show lift φ (TT (CC k) t)=_
  unfold TT;rw[if_neg hne,lift_lift]
  refine congrArg (fun f=>lift f (CC k)) (funext fun s=>?_)
  show lift φ ((lift UU (sh t (s.take (5-3+1))))•of (s.drop (5-3)))=_
  rw[mz,lf,zsmul_eq_mul]
 have b4:lift φ (T t)=al1 t*lift (cup mF 2 be2 φ) (CC k)+al2 t*lift (cup mF 2 be1 φ) (CC k)+dl ν1 t+lift (cup mF 2 (dl (nt t)) φ) (CC k):=by
  rw[b3,lift_congr hC (ψ:=fun s=>((al1 t*cup mF 2 be2 φ s+al2 t*cup mF 2 be1 φ s)+lift (fun t'=>cup mF 2 (nt t') φ s) (bd t))+
   cup mF 2 (dl (nt t)) φ s) (fun s hs=>?_)]
  ·rw[lift_addf,lift_addf,lift_addf,lift_swap]
   congr 3
   ·exact lift_homf (AM.mulLeft (al1 t)) _ _
   ·exact lift_homf (AM.mulLeft (al2 t)) _ _
  ·rw[hN t _ ht (by rw[Ls.length_take];omega) (hf.mono (mr _ _)) ((hs.2.mono (mr _ _)).sub fun x hx=>Lt hx)]
   have:lift (fun t'=>cup mF 2 (nt t') φ s) (bd t)=dl (fun t'=>nt t' (s.take 3)) t*φ (s.drop 2):=
    lift_homf (AM.mulRight (φ (s.drop 2))) (fun t'=>nt t' (s.take 3)) (bd t)
   rw[this]
   show _=al1 t*(be2 (s.take 3)*φ (s.drop 2))+al2 t*(be1 (s.take 3)*φ (s.drop 2))+_+dl (nt t) (s.take 3)*φ (s.drop 2)
   ring
 have b5:lift (cup mF 2 (dl (nt t)) φ) (CC k)=0:=by
  have:lift (dl (cup mF 1 (nt t) φ)) (CC k)=0:=by rw[lift_dl,CC_D,mZ]
  rw[<-this]
  refine lift_congr hC fun s hs=>?_
  rw[leibniz mF 1 _ _ s (by omega)]
  have:cup mF 1 (nt t) (dl φ) s=0:=by
   unfold cup;rw[hc _ ((hs.2.mono (ml _ _)).sub fun x hx=>Ld hx)];simp
  rw[this];simp
 rw[b1,<-b2,b4,b5,f2_add]
 have h2:(2:F2)=0:=by decide
 linear_combination (-al1 t*lift (cup mF 2 be2 φ) (CC k)-al2 t*lift (cup mF 2 be1 φ) (CC k)-dl ν1 t)*h2
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
section
variable{ε:MM->MM->Zm 2} {S:Set MM}
lemma ev_od {φ:Ls ZZ->F2} (h:Even' φ):Odd' φ:=fun l=>by rw[h l];generalize φ l=x;revert x;decide
lemma od_ev {φ:Ls ZZ->F2} (h:Odd' φ):Even' φ:=fun l=>by rw[h l];generalize φ l=x;revert x;decide
def CF (a:Ls ZZ->ℤ):Ls ZZ->F2:=fun l=>(a l:F2)
lemma map_fst_shf (l:Ls ZZ):(l.map (shf 1)).map pF=l.map pF:=by rw[LM];rfl
lemma ev_fst (β:Ls MM->F2):Even' (fun l:Ls ZZ=>β (l.map pF)):=fun l=>by simp only[map_fst_shf]
lemma CF_od {a:Ls ZZ->ℤ} (h:Odd' a):Odd' (CF a):=h.hom (Int.castAddHom F2)
lemma CF_dg {n:ℕ} {a:Ls ZZ->ℤ} (h:Dg n a):Dg n (CF a):=h.hom (Int.castAddHom F2)
lemma CF_aw {a:Ls ZZ->ℤ} (h:Aw ε S a):Aw ε S (CF a):=h.hom (Int.castAddHom F2)
lemma CF_ac {n:ℕ} {a:Ls ZZ->ℤ} (h:AC ε S n a):AC ε S n (CF a):=
 ⟨⟨CF_od h.odd,CF_dg h.dg,by
  have:dl (CF a)=fun l=>((dl a l:ℤ):F2):=dl_hom' (Int.castAddHom F2) a
  rw[this];exact(h.coc.comp (Int.cast:ℤ->F2)).trans (EqL.of_eq (funext fun l=>by simp))⟩,CF_aw h.aw⟩
lemma lft_any (H:Tw ε S) {ψ:Ls ZZ->F2} (he:Even' ψ) (ha:Aw ε S ψ):∃r>0,∀z:ZZ,∀m:Ls MM,m≠[]->
  (∀y∈m,dist z.1 y<r)->ψ (m.map (sec ε z))=ψ (lft ε m):=by
 obtain⟨ρ,hρ,ha⟩:=ha
 obtain⟨r,hr,hr1,hg⟩:=H.good (half_pos hρ)
 refine⟨r/2,by positivity,fun z m hm hz=>?_⟩
 obtain⟨y,m',rfl⟩:=Le hm
 have hy:=hz y (by simp)
 by_cases hc:infDist z.1 S<ρ/2
 ·rw[ha z _ (by simp) (by linarith) ((Cl.of_map hz).mono (by linarith)),ha (y,0) _ (by simp[lft]) ?_ ?_]
  ·have:=dS_lip S y z.1;rw[dc] at this;show infDist y S<ρ;linarith
  ·refine(lft_Cl (r:=r) fun a h1 b h2=>?_).mono (by linarith)
   have:=hz a h1;have:=hz b h2;have:=dist_triangle_left a b z.1;linarith
 ·push Not at hc
  have e1:(y::m').map (sec ε z)=((y::m').map (sec ε (z.1,0))).map (shf z.2):=by
   rw[LM];refine Lg fun p _=>?_
   show _=shf z.2 (sec ε (z.1,0) p)
   rw[<-sec_shf];congr 1;simp[shf]
  rw[e1,he.shf,Cl.head_sec (hg z.1 hc) (mem_ball_self hr) (fun p hp=>In_ball (hz p hp) (by linarith)),he.shf]
def bar (ε:MM->MM->Zm 2) (a:Ls ZZ->ℤ) (m:Ls MM):F2:=CF a (lft ε m)
lemma bar_len {a:Ls ZZ->ℤ} (h:Dg 2 a) (l:Ls MM) (hl:l.length≠3):bar ε a l=0:=CF_dg h _ (by rw[lft_len];exact hl)
lemma bar_coc (H:Tw ε S) {a:Ls ZZ->ℤ} (h:AC ε S 2 a):∃δ>0,∀l,Fn δ l->dl (bar ε a) l=0:=by
 obtain⟨r,hr,h1⟩:=dl_lft H (od_ev (CF_od h.odd)) (CF_dg h.dg) (CF_aw h.aw)
 obtain⟨r',hr',h2⟩:=dl_unif (CF_dg h.dg) (CF_aw h.aw) (CF_ac h).coc
 refine⟨min r r',lt_min hr hr',fun l hl=>?_⟩
 rcases l with _ | ⟨x,l⟩
 ·exact dl_nil _
 ·exact(h1 _ (hl.mono (ml _ _))).trans (h2 _ _ (lft_Cl (hl.mono (mr _ _))))
lemma cup_bar (H:Tw ε S) {a:Ls ZZ->ℤ} (h:AC ε S 2 a) {φ:Ls ZZ->F2} {β:Ls MM->F2} (hφ:∀m,m.length=3->φ (lft ε m)=β m):
  ∀ᶠ k in atTop,II ε k (cup mF 2 φ (CF a))=lift (cup mF 2 β (bar ε a)) (CC k):=by
 obtain⟨r,hr,h1⟩:=lft_any H (od_ev (CF_od h.odd)) (CF_aw h.aw)
 obtain⟨k0,h2⟩:=CC_Fn hr
 filter_upwards [eventually_ge_atTop k0] with k hk
 refine lift_congr (h2 k hk).1 fun m hm=>?_
 obtain⟨x0,x1,x2,x3,x4,rfl⟩:=len5 hm.1
 show φ (lft ε [x0,x1,x2])*CF a ([x2,x3,x4].map (sec ε (x0,0)))=β [x0,x1,x2]*CF a (lft ε [x2,x3,x4])
 rw[hφ _ rfl,h1 (x0,0) [x2,x3,x4] (by simp) (fun y hy=>hm.2 x0 (by simp) y (by simp at hy ⊢;tauto))]
lemma al_coc:∃δ>0,∀l,Fn δ l->dl al1 l=0∧dl al2 l=0∧dl be1 l=0∧dl be2 l=0:=by
 obtain⟨δ,hδ,h⟩:=fine_Sm
 refine⟨δ,hδ,fun l hl=>?_⟩
 obtain⟨⟨V,h1,h2⟩,⟨W,h3,h4⟩⟩:=h l hl
 have h0:SmL (l.map fun x:MM=>x):=⟨V,W,h1,h3,fun p hp=>by rw[Ls.map_id'] at hp;exact⟨h2 p hp,h4 p hp⟩⟩
 have hp:∀x∈l,x.1∈V:=h2
 obtain⟨Z,hZ,hZ'⟩:=Sm_nhds soP
 have hz:=mn hZ
 refine⟨?_,?_,?_,?_⟩<;>
 ·refine(castF (fun l:Ls MM=>u1 (l.map _)) l).trans ?_
  rw[dl_map,u1_coc]
  ·simp
  ·first
   | exact⟨V,Z,h1,hZ',fun p hp=>by obtain⟨x,hx,rfl⟩:=Lm.mp hp;exact⟨h2 x hx,hz⟩⟩
   | exact⟨W,Z,h3,hZ',fun p hp=>by obtain⟨x,hx,rfl⟩:=Lm.mp hp;exact⟨h4 x hx,hz⟩⟩
   | exact⟨Z,V,hZ',h1,fun p hp=>by obtain⟨x,hx,rfl⟩:=Lm.mp hp;exact⟨hz,h2 x hx⟩⟩
   | exact⟨Z,W,hZ',h3,fun p hp=>by obtain⟨x,hx,rfl⟩:=Lm.mp hp;exact⟨hz,h4 x hx⟩⟩
lemma u1c_len (f:MM->S2× S2) (l:Ls MM) (hl:l.length≠3):((u1 (l.map f):ℤ):F2)=0:=by
 rw[u1_len _ (by simpa using hl)];simp
lemma be_BC:BC ε S 2 (fun l=>be1 (l.map pF))∧BC ε S 2 (fun l=>be2 (l.map pF)):=by
 obtain⟨δ,hδ,h⟩:=al_coc
 have aux:∀β:Ls MM->F2,(∀l,l.length≠3->β l=0)->(∀l,Fn δ l->dl β l=0)->BC ε S 2 (fun l=>β (l.map pF)):=by
  intro β h1 h2
  refine⟨ev_od (ev_fst β),fun l hl=>h1 _ (by simpa using hl),fun ρ hρ=>⟨δ/2,by positivity,fun l hl=>?_⟩⟩
  obtain⟨z,-,hz⟩:=hl
  rw[dl_map]
  exact h2 _ (Fn_ball (x:=z.1) (by linarith) hz.ball)
 exact⟨aux _ (u1c_len _) fun l hl=>(h l hl).2.2.1,aux _ (u1c_len _) fun l hl=>(h l hl).2.2.2⟩
noncomputable def bI (ε:MM->MM->Zm 2) (β:Ls MM->F2) (a:Ls ZZ->ℤ):F2:=by
 classical exact if h:∃v,In ε (cup mF 2 (fun l=>β (l.map pF)) (CF a)) v then h.choose else 0
lemma bI_eq {β:Ls MM->F2} {a:Ls ZZ->ℤ} {v:F2} (h:In ε (cup mF 2 (fun l=>β (l.map pF)) (CF a)) v):bI ε β a=v:=by
 classical
 have h':∃v,In ε (cup mF 2 (fun l=>β (l.map pF)) (CF a)) v:=⟨v,h⟩
 unfold bI;rw[dif_pos h'];exact h'.choose_spec.unique h
lemma bI_spec (H:Tw ε S) {β:Ls MM->F2} (hβ:BC ε S 2 (fun l=>β (l.map pF))) {a:Ls ZZ->ℤ} (h:AC ε S 2 a):
  In ε (cup mF 2 (fun l=>β (l.map pF)) (CF a)) (bI ε β a):=by
 obtain⟨v,hv⟩:=cup_In_exists mF H hβ (CF_ac h)
 rwa[bI_eq hv]
lemma bI_add (H:Tw ε S) {β:Ls MM->F2} (hβ:BC ε S 2 (fun l=>β (l.map pF))) {a a':Ls ZZ->ℤ} (h:AC ε S 2 a) (h':AC ε S 2 a'):
  bI ε β (a+a')=bI ε β a+bI ε β a':=by
 refine bI_eq ?_
 have:=(bI_spec H hβ h).add (bI_spec H hβ h')
 rw[<-cup_add_right] at this
 rwa[show CF (a+a')=CF a+CF a' from funext fun l=>by simp[CF]]
lemma bar_KUN (H:Tw ε S) {a:Ls ZZ->ℤ} (h:AC ε S 2 a):∃ν:Ls MM->F2,(∀l,l.length≠2->ν l=0)∧∃δ>0,∀l,l.length=3->Fn δ l->
  bar ε a l=al1 l*bI ε be2 a+al2 l*bI ε be1 a+dl ν l:=by
 obtain⟨δ,hδ,h1⟩:=bar_coc H h
 obtain⟨k0,h2⟩:=KUN (bar_len h.dg) hδ h1
 have hB:=be_BC (ε:=ε) (S:=S)
 obtain⟨k,h3,h4,h5,h6,h7⟩:=(((eventually_ge_atTop k0).and ((cup_bar H h (φ:=fun l=>be1 (l.map pF)) (β:=be1) fun m _=>by simp only[lft_fst]).and
  ((cup_bar H h (φ:=fun l=>be2 (l.map pF)) (β:=be2) fun m _=>by simp only[lft_fst]).and
  ((bI_spec H hB.1 h).and (bI_spec H hB.2 h)))))).exists
 obtain⟨ν,h8,δ',h9,h10⟩:=h2 k h3
 refine⟨ν,h8,δ',h9,fun l hl hf=>?_⟩
 rw[h10 l hl hf,<-h4,<-h5,h6,h7]
lemma al_int (k:ℕ):lift (cup mF 2 al1 al1) (CC k)=0∧lift (cup mF 2 al2 al2) (CC k)=0∧lift (cup mF 2 al1 al2) (CC k)=1:=by
 let α:Ls S2->F2:=fun l=>(u1 (l.map fun x=>(x,soP)):F2)
 have hα:Nd α:=nd_cast _ u1_nd
 have e1:al1=fun l:Ls MM=>α (l.map pF):=funext fun l=>by simp only[al1,α,LM];rfl
 have e2:al2=fun l:Ls MM=>α (l.map pd):=funext fun l=>by simp only[al2,α,LM];rfl
 have hc:=cc_len k
 have sp:∀φ:Ls MM->F2,lift φ (CC k)=lift (fun t=>lift (fun s=>lift φ (sh t s)) (cc k)) (cc k):=fun φ=>by
  unfold CC shc;rw[lift_lift];congr 2;funext t;rw[lift_lift]
 have i1:lift α (cc k)=1:=by
  have:=lift_homf (Int.castAddHom F2) (fun l=>u1 (l.map fun x=>(x,soP))) (cc k)
  rw[cc_u1' k soP] at this;simpa using this
 refine⟨?_,?_,?_⟩
 ·rw[sp];refine lift_zero' hc fun t ht=>lift_zero' hc fun s hs=>?_
  have:=sh_fst0 t (cup_nd mF 2 hα hα) s (by omega)
  rw[<-this];congr 2;funext l
  show al1 (l.take 3)*al1 (l.drop 2)=α ((l.map _).take 3)*α ((l.map _).drop 2)
  rw[<-Ls.map_take,<-Ls.map_drop,e1]
 ·rw[sp];refine lift_zero' hc fun t ht=>lift_zero' hc fun s hs=>?_
  have:=sh_snd0 _ t s rfl (cup_nd mF 2 hα hα) (by omega)
  rw[<-this];congr 2;funext l
  show al2 (l.take 3)*al2 (l.drop 2)=α ((l.map _).take 3)*α ((l.map _).drop 2)
  rw[<-Ls.map_take,<-Ls.map_drop,e2]
 ·rw[sp,lift_congr hc (ψ:=fun t=>α t*lift α (cc k)) (fun t ht=>?_)]
  ·rw[show(fun t=>α t*lift α (cc k))=α from funext fun t=>by rw[i1,mul_one],i1]
  ·rw[lift_congr hc (ψ:=fun s=>α t*α s) (fun s hs=>?_)]
   ·exact lift_homf (AM.mulLeft (α t)) α _
   ·rw[e1,e2];exact sh_prod mF 2 hα hα t s ht (by rintro rfl;simp at hs)
lemma Bb2 (H:Tw ε S) {a a':Ls ZZ->ℤ} (h:AC ε S 2 a) (h':AC ε S 2 a') {v:ℤ} (hv:In ε (cup (Bs ℤ) 2 a a') v):
  (v:F2)=bI ε be1 a*bI ε be2 a'+bI ε be2 a*bI ε be1 a':=by
 obtain⟨ν,n1,δ1,h1,h2⟩:=bar_KUN H h
 obtain⟨ν',n1',δ1',h1',h2'⟩:=bar_KUN H h'
 obtain⟨δ2,h3,h4⟩:=al_coc
 obtain⟨δ3,h5,h6⟩:=bar_coc H h'
 have hv':In ε (cup mF 2 (CF a) (CF a')) (v:F2):=by
  have:=hv.hom (Int.castAddHom F2)
  rwa[show(fun l=>Int.castAddHom F2 (cup (Bs ℤ) 2 a a' l))=cup mF 2 (CF a) (CF a') from funext fun l=>by
   rw[cupZ];simp[cup,CF,mF]] at this
 obtain⟨k0,h7⟩:=CC_Fn (lt_min (lt_min h1 h1') (lt_min h3 h5))
 obtain⟨k,hk,h8,h9⟩:=((eventually_ge_atTop k0).and ((cup_bar H h' (φ:=CF a) (β:=bar ε a) fun m _=>rfl).and hv')).exists
 have hC:=(h7 k hk).1
 rw[h9] at h8
 rw[h8]
 generalize bI ε be1 a=c1 at*;generalize bI ε be2 a=c2 at*;generalize bI ε be1 a'=c1' at*;generalize bI ε be2 a'=c2' at*
 obtain⟨i1,i2,i3⟩:=al_int k
 have ex:∀φ:Ls MM->F2,lift (dl φ) (CC k)=0:=fun φ=>by rw[lift_dl,CC_D,mZ]
 rw[lift_congr hC (ψ:=fun l=>((c2*c2')*cup mF 2 al1 al1 l+(c1*c1')*cup mF 2 al2 al2 l+(c2*c1'+c1*c2')*cup mF 2 al1 al2 l)+
  ((c1*c2')*dl (mu1 al1 al2) l+dl (cup mF 1 ν (bar ε a')) l+dl (cup mF 2 (fun l=>al1 l*c2+al2 l*c1) ν') l)) (fun l hl=>?_)]
 ·rw[lift_addf,lift_addf,lift_addf,lift_addf,lift_addf]
  have mm:∀(c:F2) (φ:Ls MM->F2),lift (fun l=>c*φ l) (CC k)=c*lift φ (CC k):=fun c φ=>lift_homf (AM.mulLeft c) φ _
  simp only[mm]
  rw[show lift (fun l=>dl (cup mF 1 ν (bar ε a')) l) (CC k)=0 from ex _,
   show lift (fun l=>dl (cup mF 2 (fun l=>al1 l*c2+al2 l*c1) ν') l) (CC k)=0 from ex _,
   show lift (fun l=>dl (mu1 al1 al2) l) (CC k)=0 from ex _,i1,i2,i3];ring
 ·obtain⟨hl5,hf⟩:=hl
  have f1:=hf.mono ((ml _ _).trans (ml _ _));have f2:=hf.mono ((ml _ _).trans (mr _ _))
  have f3:=hf.mono ((mr _ _).trans (ml _ _));have f4:=hf.mono ((mr _ _).trans (mr _ _))
  have tk:∀n,∀x∈l.take n,x∈l:=fun n x hx=>Lt hx
  have dr:∀n,∀x∈l.drop n,x∈l:=fun n x hx=>Ld hx
  have e1:=h2 (l.take 3) (by rw[Ls.length_take];omega) (f1.sub (tk 3))
  have e2:=h2' (l.drop 2) (by rw[Ls.length_drop];omega) (f2.sub (dr 2))
  rw[leibniz mF 1 _ _ l (by omega),leibniz mF 2 _ _ l (by omega),mu1_dl _ _ l hl5 (fun m hm=>(h4 m (f3.sub fun x hx=>hm.subset hx)).1)
   (fun m hm=>(h4 m (f3.sub fun x hx=>hm.subset hx)).2.1)]
  have z1:cup mF 1 ν (dl (bar ε a')) l=0:=by unfold cup;rw[h6 _ (f4.sub (dr 1))];simp
  have z2:cup mF (2+1) (dl fun l=>al1 l*c2+al2 l*c1) ν' l=0:=by
   have:dl (fun l=>al1 l*c2+al2 l*c1) (l.take 4)=0:=by
    have a1:=h4 _ (f3.sub (tk 4))
    have a2:=congrFun (dl_hom' (AM.mulRight c2) al1) (l.take 4)
    have a3:=congrFun (dl_hom' (AM.mulRight c1) al2) (l.take 4)
    simp only[a1.1,a1.2.1,mZ] at a2 a3
    rw[show(fun l=>al1 l*c2+al2 l*c1)=(fun l=>AM.mulRight c2 (al1 l))+(fun l=>AM.mulRight c1 (al2 l)) from rfl,
     dl_add',Pi.add_apply,a2,a3,add_zero]
   show dl (fun l=>al1 l*c2+al2 l*c1) (l.take 4)*_=0
   rw[this,zero_mul]
  rw[z1,z2]
  simp only[smul_zero,add_zero,zero_add,neg_one_sq,one_smul]
  show bar ε a (l.take 3)*bar ε a' (l.drop 2)=(c2*c2')*(al1 (l.take 3)*al1 (l.drop 2))+(c1*c1')*(al2 (l.take 3)*al2 (l.drop 2))+
   (c2*c1'+c1*c2')*(al1 (l.take 3)*al2 (l.drop 2))+((c1*c2')*(al2 (l.take 3)*al1 (l.drop 2)-al1 (l.take 3)*al2 (l.drop 2))+
   dl ν (l.take 3)*bar ε a' (l.drop 2)+(al1 (l.take 3)*c2+al2 (l.take 3)*c1)*dl ν' (l.drop 2))
  linear_combination bar ε a' (l.drop 2)*e1+(al1 (l.take 3)*c2+al2 (l.take 3)*c1)*e2
variable{O:MM} {Φ:OH MM (ℂ× ℂ)}
lemma B02 (hS:SD S O Φ) (H:Tw ε S) {a:Ls ZZ->ℤ} (h:AC ε S 2 a) (c1:bI ε be1 a=0) (c2:bI ε be2 a=0):
  ∃a':Ls ZZ->ℤ,AC ε S 2 a'∧Cob ε S 1 (a-(2:ℤ)•a'):=by
 classical
 obtain⟨ν,n1,δ1,h1,h2⟩:=bar_KUN H h
 rw[c1,c2] at h2
 simp only[mul_zero,zero_add] at h2
 obtain⟨ρ,hρ,ha⟩:=CF_aw h.aw
 obtain⟨r1,hr1,hr⟩:=lft_any H (od_ev (CF_od h.odd)) (CF_aw h.aw)
 set δ:=min δ1 ρ with hδ
 have dpos:0<δ:=lt_min h1 hρ
 have clo:∀x y z,infDist x S<δ->Fn δ [x,y,z]->ν [x,y]+ν [y,z]=ν [x,z]:=by
  intro x y z hx hf
  have e1:=h2 [x,y,z] rfl (hf.mono (ml _ _))
  have e2:bar ε a [x,y,z]=0:=ha (x,0) _ (by simp[lft]) (hx.trans_le (mr _ _)) (lft_Cl (hf.mono (mr _ _)))
  rw[e2] at e1;simp only[dl_cons,dl_nil] at e1
  linear_combination (-1:F2)*e1
 have fn3:∀{x y z:MM} {d:ℝ},dist x y<d->dist x z<d->dist y z<d->Fn d [x,y,z]:=by
  intro x y z d h1 h2 h3 p hp q hq
  have h0:0<d:=dist_nonneg.trans_lt h1
  simp only[Ls.mem_cons,Ls.not_mem_nil,or_false] at hp hq
  rcases hp with rfl | rfl | rfl<;>rcases hq with rfl | rfl | rfl<;>first | assumption | (rw[dc];assumption) | (rw[dist_self];exact h0)
 obtain⟨g,δ2,hδ2,hg⟩:=hS.H1 (c:=fun x y=>ν [x,y]) (half_pos dpos) fun s hs x hx y hy z hz d1 d2 d3=>by
  refine clo x y z (by rw[infDist_zero_of_mem hx];exact dpos) (fn3 ?_ ?_ ?_)<;>
  ·refine(dist_triangle_right _ _ s).trans_lt ?_;linarith
 have hK:IsCompact S:=hS.clo.isCompact
 choose r hrS hrd using fun p=>hK.exists_infDist_eq_dist H.ne p
 set η:=min δ δ2/4 with hη
 have hη0:0<η:=by positivity
 have hηδ:4*η<=δ:=by have:=ml δ δ2;rw[hη];linarith
 have hηδ2:4*η<=δ2:=by have:=mr δ δ2;rw[hη];linarith
 let f:MM->F2:=fun p=>if infDist p S<η then ν [r p,p]+g (r p) else 0
 have hf:∀p q,infDist p S<η->infDist q S<η->dist p q<η->ν [p,q]=f q-f p:=by
  intro p q hp hq hpq
  have k1:dist (r p) p<η:=by rw[dc,<-hrd];exact hp
  have k2:dist (r q) q<η:=by rw[dc,<-hrd];exact hq
  have k3:dist (r p) q<2*η:=(dist_triangle _ p _).trans_lt (by linarith)
  have k4:dist (r p) (r q)<3*η:=(dist_triangle_right _ _ q).trans_lt (by linarith)
  have z:∀s∈S,infDist s S<δ:=fun s hs=>by rw[infDist_zero_of_mem hs];exact dpos
  have e1:=clo (r p) p q (z _ (hrS p)) (fn3 (by linarith) (by linarith) (by linarith))
  have e2:=clo (r p) (r q) q (z _ (hrS p)) (fn3 (by linarith) (by linarith) (by linarith))
  have e3:=hg _ (hrS p) _ (hrS q) (by linarith)
  simp only[f,if_pos hp,if_pos hq]
  linear_combination e1-e2+e3
 let f1:Ls MM->F2:=fun l=>match l with | [p]=>f p | _=>0
 let ν':Ls MM->F2:=ν-dl f1
 have l1:∀l:Ls MM,l.length≠1->f1 l=0:=fun l hl=>by
  match l with
  | []=>rfl
  | [_]=>simp at hl
  | _::_::_=>rfl
 have l2:∀l:Ls MM,l.length≠2->ν' l=0:=fun l hl=>by
  show ν l-dl f1 l=0;rw[n1 l hl,dl_len l1 l hl,sub_zero]
 have l3:∀l,(∀p∈l,infDist p S<η)->Fn η l->ν' l=0:=fun l h3 h4=>by
  by_cases hl:l.length=2
  ·obtain⟨p,q,rfl⟩:=Ls.length_eq_two.mp hl
   show ν [p,q]-dl f1 [p,q]=0
   rw[hf p q (h3 p (by simp)) (h3 q (by simp)) (h4 p (by simp) q (by simp))]
   simp[dl_cons,dl_nil,f1]
  ·exact l2 l hl
 let Λ:Ls ZZ->F2:=fun l=>ν' (l.map pF)
 obtain⟨L0,o1,o2,o3⟩:=odd_lift (Int.castAddHom F2) (fun x=>⟨(x.val:ℤ),by simp⟩) (ev_od (ev_fst ν')) (n:=1) (fun l hl=>l2 _ (by simpa using hl))
 let L:Ls ZZ->ℤ:=fun l=>if Λ l=0 then 0 else L0 l
 have oL:Odd' L:=fun l=>by
  have:Λ (l.map (shf 1))=Λ l:=ev_fst ν' l
  simp only[L,this];split_ifs<;>simp[o1 l]
 have dL:Dg 1 L:=fun l hl=>if_pos (l2 _ (by simpa using hl))
 have cL:∀l,(L l:F2)=Λ l:=fun l=>by
  simp only[L];split_ifs with h0
  ·simp[h0]
  ·exact o3 l
 have aL:Aw ε S L:=⟨η/2,by positivity,fun z l _ hz hl=>if_pos (l3 _ (fun p hp=>by
  have:=dS_lip S p z.1;have:=hl.ball p hp;rw[dc] at this;linarith) (Fn_ball (x:=z.1) (by linarith) hl.ball))⟩
 have CL:Co ε S 1 L:=⟨oL,dL,aL⟩
 have Adl:AC ε S 2 (dl L):=AC.of_Co CL
 have hx:=h.sub Adl
 have two:∃r>0,∀z l,Cl ε z r l->(2:ℤ)∣(a-dl L) l:=by
  refine⟨min r1 (δ1/2),lt_min hr1 (by positivity),fun z l hl=>?_⟩
  by_cases h3:l.length=3
  ·refine(Zm.intCast_zmod_eq_zero_iff_dvd _ 2).mp ?_
   rw[Pi.sub_apply,Int.cast_sub]
   have e1:((dl L l:ℤ):F2)=dl ν' (l.map pF):=by
    rw[<-castF,<-dl_map];exact congrFun (congrArg dl (funext cL)) l
   have e2:(a l:F2)=bar ε a (l.map pF):=by
    have:=hr z (l.map pF) (by rintro h;simp at h;simp[h] at h3) (fun y hy=>(hl.ball y hy).trans_le (ml _ _))
    rw[<-hl.eq_map] at this;exact this
   rw[e1,e2,h2 _ (by simpa using h3) (Fn_ball (x:=z.1) (r:=δ1/2) (by linarith) fun y hy=>(hl.ball y hy).trans_le (mr _ _)),dl_sub',
    Pi.sub_apply,dl_dl];simp
  ·rw[hx.dg l h3];exact dvd_zero _
 obtain⟨r2,hr2,two⟩:=two
 let a':Ls ZZ->ℤ:=fun l=>((a-dl L) l).tdiv 2
 have e2:EqL ε S (a-dl L) ((2:ℤ)•a'):=fun ρ' _=>⟨r2,hr2,fun l ⟨z,_,hl⟩=>by
  obtain⟨m,hm⟩:=two z l hl
  show _=2*((a-dl L) l).tdiv 2
  rw[hm,Int.mul_tdiv_cancel_left _ (by norm_num)]⟩
 refine⟨a',⟨⟨fun l=>?_,fun l hl=>?_,?_⟩,?_⟩,L,CL,?_⟩
 ·show((a-dl L) _).tdiv 2=-((a-dl L) l).tdiv 2
  rw[hx.odd l,Int.neg_tdiv]
 ·show((a-dl L) l).tdiv 2=0
  rw[hx.dg l hl];rfl
 ·have e3:=e2.dl.symm.trans hx.coc
  rw[dl_zsmul'] at e3
  intro ρ' hρ'
  obtain⟨r,hr,h⟩:=e3 ρ' hρ'
  exact⟨r,hr,fun l hl=>by have:=h l hl;simp only[Pi.smul_apply,sM,Pi.zero_apply] at this ⊢;omega⟩
 ·obtain⟨ρ',hρ',h⟩:=hx.aw
  exact⟨ρ',hρ',fun z l h1 h2 h3=>by show((a-dl L) l).tdiv 2=0;rw[h z l h1 h2 h3];rfl⟩
 ·have:=((EqL.refl a).sub e2.symm).trans (EqL.of_eq (show a-(a-dl L)=dl L by abel))
  exact this
end
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric ComplexConjugate
noncomputable def aa:ℝ→+AddCircle (1:ℝ):=QuotientAddGroup.mk' _
lemma aa_iff {r:ℝ}:aa r=0↔IsI r:=by
 rw[show aa r=(r:AddCircle (1:ℝ)) from rfl,AddCircle.coe_eq_zero_iff]
 constructor
 ·rintro⟨n,h⟩;exact⟨n,by simpa using h.symm⟩
 ·rintro⟨n,h⟩;exact⟨n,by simpa using h.symm⟩
lemma aa_mul {z w:ℂ} (hz:z≠0) (hw:w≠0):aa (A (z*w))=aa (A z)+aa (A w):=by
 rw[<-sub_eq_zero,<-ma,<-ms,aa_iff,<-sub_sub];exact A_mul hz hw
lemma aa_conj (z:ℂ):aa (A (conj z))=-aa (A z):=by
 rw[<-add_eq_zero_iff_eq_neg,<-ma,aa_iff];exact A_conj
lemma aa_pow {z:ℂ} (hz:z≠0) (n:ℕ):aa (A (z^n))=n•aa (A z):=by
 induction n with
 | zero=>simp;rw[show A 1=0 by simpa using A_ofReal (r:=1) (by norm_num),mZ]
 | succ n ih=>rw[pow_succ,aa_mul (pn _ hz) hz,ih,succ_nsmul]
lemma aa_neg {z:ℂ} (hz:z≠0):aa (A (-z))=aa (A z)+aa (1/2):=by
 rw[show -z=z*(-1:ℝ) by push_cast;ring,aa_mul hz (by simp)]
 congr 2;unfold A;rw[Cx.arg_ofReal_of_neg (by norm_num)];field_simp
lemma aa_half:aa (1/2)+aa (1/2)=0:=by rw[<-ma,aa_iff];exact⟨1,by norm_num⟩
lemma IsI.small {r:ℝ} (h:aa r=0) (h': |r| <1):r=0:=(aa_iff.mp h).zero_of_lt h'
open Classical in
noncomputable def rI (r:ℝ):ℤ:=if h:IsI r then h.choose else 0
lemma rI_cast {r:ℝ} (h:IsI r):(rI r:ℝ)=r:=by rw[rI,dif_pos h];exact h.choose_spec.symm
lemma rI_neg (r:ℝ):rI (-r)=-rI r:=by
 by_cases h:IsI r
 ·have h1:=rI_cast h;have h2:=rI_cast h.neg
  have:(rI (-r):ℝ)=((-rI r:ℤ):ℝ):=by rw[h2];push_cast;rw[h1]
  exact_mod_cast this
 ·rw[rI,rI,dif_neg h,dif_neg (fun h'=>h (by simpa using h'.neg)),neg_zero]
section
variable{P:Type} [Ts P] {f:P->ℂ} {p:P} {δ:ℝ}
lemma sA (hf:CT f p) {r:ℝ} (hr:0<r) (h:f p=r) (hδ:0<δ):∀ᶠ q in 𝓝 p, |A (f q)| <δ:=by
 have h2:CT (fun q=> |A (f q)|) p:=(CT.comp (A_cont (by rw[h];simpa using hr)) hf).abs
 exact h2.eventually (gt_mem_nhds (by simp only[h,A_ofReal hr.le,abs_zero];exact hδ))
lemma nA (hf:CT f p) (h:f p≠0) (hδ:0<δ):∃W∈𝓝 p,∀a∈W,∀b∈W, |A (f b*conj (f a))| <δ:=by
 refine diag2 (E:=fun a b=> |A (f b*conj (f a))| <δ) (sA (f:=fun q:P× P=>f q.2*conj (f q.1)) (p:=(p,p)) ?_ (Cx.normSq_pos.mpr h) (Cx.mul_conj _) hδ)
 exact(CT.comp (f:=pd) (x:=(p,p)) hf continuousAt_snd).mul
  (Cx.continuous_conj.continuousAt.comp (CT.comp (f:=pF) (x:=(p,p)) hf continuousAt_fst))
lemma addA (hf:CT f p) (h:f p≠0):∃W∈𝓝 p,∀a∈W,∀b∈W,∀c∈W,
  A (f c*conj (f b))-A (f c*conj (f a))+A (f b*conj (f a))=0:=by
 obtain⟨W,hW,h1⟩:=nA hf h (δ:=1/4) (by norm_num)
 refine⟨W∩{a | f a≠0},iM hW (hf.eventually_ne h),fun a ha b hb c hc=>IsI.small ?_ ?_⟩
 ·have hh:∀a,f a≠0->conj (f a)≠0:=fun a h=>by simpa using h
  rw[ma,ms,aa_mul hc.2 (hh b hb.2),aa_mul hc.2 (hh a ha.2),aa_mul hb.2 (hh a ha.2),aa_conj,aa_conj];abel
 ·have:=abs_lt.mp (h1 b hb.1 c hc.1);have:=abs_lt.mp (h1 a ha.1 c hc.1);have:=abs_lt.mp (h1 a ha.1 b hb.1)
  rw[abs_lt];constructor<;>linarith
end
noncomputable def noP:S2:=⟨(0,1),by simp⟩
noncomputable def Ag (a:S2):ℝ:=A (dts (noP,a))
noncomputable def nw (a b:S2):ℤ:=rI (ph a b-XX (noP,a) (noP,b)+Ag b-Ag a)
noncomputable def Te (l:Ls S2):ℤ:=u1 (l.map (fun a=>(noP,a)))
lemma nw_self (a:S2):nw a a=0:=by
 have:nw a a=rI 0:=by unfold nw;rw[ph_self,XX_self];congr 1;ring
 rw[this];have:=rI_cast (r:=0) ⟨0,by simp⟩;exact_mod_cast this
lemma nw_cast {a b:S2} (h:hp (sp b) (sp a)≠0):(nw a b:ℝ)=ph a b-XX (noP,a) (noP,b)+Ag b-Ag a:=by
 refine rI_cast ?_
 have h1:=(XX_mod (p:=(noP,a)) (q:=(noP,b)) (by rw[hp_self];exact_mod_cast (nn_pos _).ne') h).neg
 rw[show ph (noP,a).1 (noP,b).1=0 from ph_self _] at h1
 convert h1 using 1;unfold Ag;ring
lemma no_so:noP≠soP:=fun h=>by have:=congrArg (fun p:S2=>p.1.2) h;norm_num[noP,soP] at this
lemma h_ne {a:S2} (h:a≠soP):a.1.2≠-1:=fun h1=>h (St.ext (pE (S2_south h1) h1))
lemma eq_no {a:S2} (h:a≠soP) (h0:a.1.1=0):a=noP:=by
 have h1:=S2_sq a;rw[h0,mZ] at h1
 rcases mul_eq_zero.mp h1.symm with h2 | h2
 ·exact St.ext (pE h0 (by linarith:a.1.2=1))
 ·exact absurd (by linarith) (h_ne h)
lemma sp_n {a:S2} (h:a≠soP):sp a=(((1+a.1.2:ℝ):ℂ),a.1.1):=by unfold sp;rw[if_neg (h_ne h)]
lemma hp_n {a b:S2} (ha:a≠soP) (hb:b≠soP):hp (sp b) (sp a)=((1+b.1.2:ℝ):ℂ)*((1+a.1.2:ℝ):ℂ)+conj b.1.1*a.1.1:=by
 rw[sp_n ha,sp_n hb];simp only[hp,Cx.conj_ofReal]
lemma ph_near {a0:S2} (h:a0≠soP) {δ:ℝ} (hδ:0<δ):∃W∈𝓝 a0,∀a∈W,∀b∈W,a≠soP∧hp (sp b) (sp a)≠0∧ |ph a b| <δ:=by
 have hc:Ct fun q:S2× S2=>((1+q.2.1.2:ℝ):ℂ)*((1+q.1.1.2:ℝ):ℂ)+conj q.2.1.1*q.1.1.1:=by fun_prop
 have hv:((1+a0.1.2:ℝ):ℂ)*((1+a0.1.2:ℝ):ℂ)+conj a0.1.1*a0.1.1=(nn a0:ℂ):=by rw[<-hp_n h h,hp_self]
 have h1:=sA (P:=S2× S2) (p:=(a0,a0)) hc.continuousAt (nn_pos a0) hv hδ
 have h2:∀ᶠ q:S2× S2 in 𝓝 (a0,a0),((1+q.2.1.2:ℝ):ℂ)*((1+q.1.1.2:ℝ):ℂ)+conj q.2.1.1*q.1.1.1≠0:=
  hc.continuousAt.eventually_ne (by simp only[];rw[hv];exact_mod_cast (nn_pos _).ne')
 obtain⟨W,hW,h3⟩:=diag2 (E:=fun a b:S2=> |A (((1+b.1.2:ℝ):ℂ)*((1+a.1.2:ℝ):ℂ)+conj b.1.1*a.1.1)| <δ∧
  ((1+b.1.2:ℝ):ℂ)*((1+a.1.2:ℝ):ℂ)+conj b.1.1*a.1.1≠0) (h1.and h2)
 refine⟨W∩{a | a≠soP},iM hW (isOpen_ne.mem_nhds h),fun a ha b hb=>⟨ha.2,?_,?_⟩⟩
 ·rw[hp_n ha.2 hb.2];exact(h3 a ha.1 b hb.1).2
 ·unfold ph;rw[hp_n ha.2 hb.2];exact(h3 a ha.1 b hb.1).1
lemma nw_dl {a0:S2} (h:a0≠soP):∃W∈𝓝 a0,∀a∈W,∀b∈W,∀c∈W,nw b c-nw a c+nw a b=-Te [a,b,c]:=by
 obtain⟨W,hW,h1⟩:=ph_near h (δ:=1/8) (by norm_num)
 obtain⟨V,hV,h2⟩:=diag3 (E:=fun a b c:S2=> |A (T3 a b c)| <1/8) (p:=a0)
  (sA (P:=S2× S2× S2) (p:=(a0,a0,a0)) T3_cont.continuousAt one_pos (by simpa using T3_diag a0) (by norm_num))
 obtain⟨V1,hV1,h3⟩:=Sm_nhds a0
 obtain⟨V2,hV2,h4⟩:=Sm_nhds noP
 refine⟨W∩(V∩V1),iM hW (iM hV hV1),fun a ha b hb c hc=>?_⟩
 have e1:=h1 a ha.1 b hb.1;have e2:=h1 b hb.1 c hc.1;have e3:=h1 a ha.1 c hc.1
 have n1:=(h1 b hb.1 a ha.1).2.1;have n2:=(h1 c hc.1 b hb.1).2.1
 have e4: |ar a b c| <1/8:=h2 a ha.2.1 b hb.2.1 c hc.2.1
 have e5:ph a b+ph b c-ph a c+ar a b c=0:=(ph_ar n1 n2 e3.2.1).zero_of_lt (by
  have:=abs_lt.mp e1.2.2;have:=abs_lt.mp e2.2.2;have:=abs_lt.mp e3.2.2;have:=abs_lt.mp e4
  rw[abs_lt];constructor<;>linarith)
 have e6:(Te [a,b,c]:ℝ)=ww (noP,a) (noP,b) (noP,c):=u1_cast ⟨V2,V1,h4,h3,by
  have:=ha.2.2;have:=hb.2.2;have:=hc.2.2
  intro p hp;simp at hp;rcases hp with rfl | rfl | rfl<;>exact⟨mn hV2,by assumption⟩⟩
 have e7:ar noP noP noP=0:=by unfold ar;rw[T3_diag];simpa using A_ofReal (r:=1) (by norm_num)
 have:((nw b c-nw a c+nw a b:ℤ):ℝ)=((-Te [a,b,c]:ℤ):ℝ):=by
  push_cast;rw[e6,nw_cast e1.2.1,nw_cast e2.2.1,nw_cast e3.2.1];unfold ww;simp only[e7];linarith
 exact_mod_cast this
lemma dts_no {a:S2} (h:a≠soP) (h0:a.1.1≠0):dts (noP,a)=-(2*a.1.1):=by
 have:dt (sp a) (sp noP)=-(2*a.1.1):=by rw[sp_n h,sp_n no_so];simp[dt,noP];ring
 unfold dts;rw[this,if_neg (by simpa using h0)]
lemma aa_Ag {a:S2} (h:a≠soP) (h0:a.1.1≠0):aa (Ag a)=aa (A (2*a.1.1))+aa (1/2):=by
 rw[Ag,dts_no h h0,aa_neg (by simpa using h0)]
lemma nw_far {a0:S2} (h:a0≠soP) (h0:a0.1.1≠0):∃W∈𝓝 a0,∀a∈W,∀b∈W,
  (nw a b:ℝ)=Ag b-Ag a-A ((2*b.1.1)*conj (2*a.1.1)):=by
 obtain⟨W,hW,h1⟩:=ph_near h (δ:=1/8) (by norm_num)
 have hc:Ct fun a:S2=>2*a.1.1:=by fun_prop
 have h2n:(2:ℂ)*a0.1.1≠0:=by simpa using h0
 obtain⟨V,hV,h2⟩:=nA hc.continuousAt h2n (δ:=1/8) (by norm_num)
 have hT:Ct fun q:S2× S2=>T4 noP q.1 noP q.2:=T4_cont.comp (f:=fun q:S2× S2=>((noP,q.1),(noP,q.2))) (by fun_prop)
 obtain⟨V',hV',h3⟩:=diag2 (E:=fun a b:S2=> |A (T4 noP a noP b)| <1/8) (p:=a0) (sA (P:=S2× S2) (p:=(a0,a0)) hT.continuousAt
  (r:=((a0.1.1-noP.1.1).re^2+(a0.1.1-noP.1.1).im^2+(a0.1.2-noP.1.2)^2)/4) (by
   have:0<cQ a0.1.1:=Cx.normSq_pos.mpr h0
   rw[Cx.normSq_apply] at this
   simp only[noP,sub_zero];nlinarith[sq_nonneg (a0.1.2-1)]) (T4_diag _ _) (by norm_num))
 refine⟨W∩(V∩(V'∩{a | a.1.1≠0})),iM hW (iM hV (iM hV' ((show Ct fun a:S2=>a.1.1 by fun_prop).continuousAt.eventually_ne h0))),fun a ha b hb=>?_⟩
 have e1:=h1 a ha.1 b hb.1;have e2:=h2 a ha.2.1 b hb.2.1;have e3:=h3 a ha.2.2.1 b hb.2.2.1
 have nn1:∀a:S2,a.1.1≠0->noP≠a:=fun a h e=>h (by rw[<-e];rfl)
 rw[<-XX_T4 (p:=(noP,a)) (q:=(noP,b)) (nn1 a ha.2.2.2) (nn1 b hb.2.2.2)] at e3
 have ea:=aa_Ag e1.1 ha.2.2.2;have eb:=aa_Ag (h1 b hb.1 a ha.1).1 hb.2.2.2
 have na:(2*a.1.1:ℂ)≠0:=by simpa using ha.2.2.2
 have nb:(2*b.1.1:ℂ)≠0:=by simpa using hb.2.2.2
 have hi:=aa_iff.mpr (show IsI (nw a b:ℝ) from⟨_,rfl⟩)
 rw[nw_cast e1.2.1] at hi ⊢
 have:ph a b-XX (noP,a) (noP,b)+A ((2*b.1.1)*conj (2*a.1.1))=0:=IsI.small (by
  have:aa (Ag b-Ag a-A ((2*b.1.1)*conj (2*a.1.1)))=0:=by
   rw[ms,ms,ea,eb,aa_mul nb (by simpa using ha.2.2.2),aa_conj];abel
  rw[<-sub_eq_zero.mpr (hi.trans this.symm),<-ms];congr 1;ring) (by
  have:=abs_lt.mp e1.2.2;have:=abs_lt.mp e2;have:=abs_lt.mp e3
  rw[abs_lt];constructor<;>linarith)
 linarith
lemma Te_far {a0:S2} (h:noP≠a0):∃W∈𝓝 a0,∀l:Ls S2,(∀a∈l,a∈W)->Te l=0:=by
 obtain⟨U,hU,h1⟩:=u1_far (p:=(noP,a0)) h
 refine⟨(fun a=>(noP,a)) ⁻¹' U,(show Ct fun a:S2=>(noP,a) by fun_prop).continuousAt hU,fun l hl=>h1 _ fun q hq=>?_⟩
 obtain⟨a,ha,rfl⟩:=Lm.mp hq;exact hl a ha
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric ComplexConjugate
noncomputable def xx (w:MM× ℂ):ℂ:=2*w.1.2.1.1
noncomputable def yy (w:MM× ℂ):ℂ:=2*w.1.1.1.1
noncomputable def UQ (w:MM× ℂ):ℂ:=xx w^2-w.2
noncomputable def VQ (w:MM× ℂ):ℂ:=xx w^2+w.2
def OC (w:MM× ℂ):Prop:=w.2≠0∧w.2^2=xx w^4-yy w^5∧w.1.1≠soP∧w.1.2≠soP
def Yp (w:MM× ℂ):Prop:=‖w.2-xx w^2‖<‖xx w^2‖/4
def Ym (w:MM× ℂ):Prop:=‖w.2+xx w^2‖<‖xx w^2‖/4
def Y0 (w:MM× ℂ):Prop:=‖w.2‖<‖xx w^2‖/4
def ng (w:MM× ℂ):MM× ℂ:=(w.1,-w.2)
lemma xx_c:Ct xx:=by unfold xx;fun_prop
lemma yy_c:Ct yy:=by unfold yy;fun_prop
lemma UQ_c:Ct UQ:=by have:=xx_c;unfold UQ;fun_prop
lemma VQ_c:Ct VQ:=by have:=xx_c;unfold VQ;fun_prop
lemma ng_c:Ct ng:=by unfold ng;fun_prop
lemma ng_ng (w:MM× ℂ):ng (ng w)=w:=by simp[ng]
lemma Yp_ng (w:MM× ℂ):Yp (ng w)↔Ym w:=by
 unfold Yp Ym;rw[show(ng w).2-xx (ng w)^2=-(w.2+xx w^2) by simp only[ng,xx];ring,norm_neg];rfl
lemma Ym_ng (w:MM× ℂ):Ym (ng w)↔Yp w:=by rw[<-Yp_ng,ng_ng]
lemma Y0_ng (w:MM× ℂ):Y0 (ng w)↔Y0 w:=by unfold Y0;rw[show(ng w).2=-w.2 from rfl,norm_neg];rfl
lemma OC.ng {w:MM× ℂ} (h:OC w):OC (ng w):=⟨neg_ne_zero.mpr h.1,by rw[show(Mo397765.ng w).2=-w.2 from rfl,neg_sq];exact h.2.1,h.2.2⟩
lemma UQ_ng (w:MM× ℂ):UQ (ng w)=VQ w:=by simp only[UQ,VQ,ng,xx];ring
lemma VQ_ng (w:MM× ℂ):VQ (ng w)=UQ w:=by simp only[UQ,VQ,ng,xx];ring
lemma Yp.nm {w:MM× ℂ} (h:Yp w):¬Ym w:=fun h'=>by
 unfold Yp Ym at*
 have h1:=norm_sub_le (w.2+xx w^2) (w.2-xx w^2)
 rw[show w.2+xx w^2-(w.2-xx w^2)=2*xx w^2 by ring,norm_mul] at h1
 simp only[Cx.norm_ofNat] at h1;linarith[nN (xx w^2)]
lemma X_ne {w:MM× ℂ} {a:ℂ} (h:‖a‖<‖xx w^2‖/4):xx w≠0:=fun h'=>by
 rw[h'] at h;simp at h;linarith[nN a]
lemma re_pos {a b:ℂ} (h:‖a-b‖<‖b‖):0<(a/b).re:=by
 have hb:b≠0:=fun h'=>by rw[h',norm_zero] at h;linarith[nN (a-0)]
 have h1:‖a/b-1‖<1:=by rw[div_sub_one hb,norm_div,div_lt_one (norm_pos_iff.mpr hb)];exact h
 have:=(abs_le.mp (Cx.abs_re_le_norm (a/b-1))).1
 simp at this;linarith
lemma UV {w:MM× ℂ} (h:OC w):UQ w*VQ w=yy w^5:=by have:=h.2.1;unfold UQ VQ;linear_combination -this
lemma UV_ne {w:MM× ℂ} (h:OC w) (hy:yy w≠0):UQ w≠0∧VQ w≠0:=mul_ne_zero_iff.mp (by rw[UV h];exact pn _ hy)
lemma aUV {w:MM× ℂ} (h:OC w) (hy:yy w≠0):aa (A (UQ w))=5•aa (A (yy w))-aa (A (VQ w)):=by
 obtain⟨h1,h2⟩:=UV_ne h hy
 rw[eq_sub_iff_add_eq,<-aa_mul h1 h2,UV h,aa_pow hy]
lemma aX {w:MM× ℂ} (h:xx w≠0) {a:ℂ} (ha:a≠0):aa (A (a/xx w^2))=aa (A a)-2•aa (A (xx w)):=by
 rw[eq_sub_iff_add_eq,<-aa_pow h,<-aa_mul (div_ne_zero ha (pn _ h)) (pn _ h),div_mul_cancel₀ _ (pn _ h)]
lemma aAy {w:MM× ℂ} (h:OC w) (hy:yy w≠0):aa (Ag w.1.1)=aa (A (yy w))+aa (1/2):=aa_Ag h.2.2.1 (fun h'=>hy (by unfold yy;rw[h',mul_zero]))
lemma aAx {w:MM× ℂ} (h:OC w) (hy:xx w≠0):aa (Ag w.1.2)=aa (A (xx w))+aa (1/2):=aa_Ag h.2.2.2 (fun h'=>hy (by unfold xx;rw[h',mul_zero]))
open Classical in
noncomputable def GQ (w:MM× ℂ):ℝ:=if Yp w then 5*Ag w.1.1-4*Ag w.1.2-2*A (VQ w/xx w^2)+1/2
 else if Ym w then -(5*Ag w.1.1-4*Ag w.1.2-2*A (UQ w/xx w^2)+1/2)
 else if Y0 w then A (UQ w*conj (VQ w)) else A (UQ w)-A (VQ w)
noncomputable def RQ (a b:MM× ℂ):ℝ:=GQ b-GQ a-A (UQ b*conj (UQ a))+A (VQ b*conj (VQ a))
noncomputable def nx (a b:MM× ℂ):ℤ:=5*nw a.1.1 b.1.1-4*nw a.1.2 b.1.2
open Classical in
noncomputable def lP (a b:MM× ℂ):ℤ:=if Yp a∧Yp b then nx a b else if Ym a∧Ym b then-nx a b else rI (RQ a b)
open Classical in
noncomputable def eP (a b c:MM× ℂ):ℤ:=if Yp a∧Yp b∧Yp c then-Te [a.1.1,b.1.1,c.1.1]
 else if Ym a∧Ym b∧Ym c then Te [a.1.1,b.1.1,c.1.1] else 0
lemma Y0_re {w:MM× ℂ} (h:Y0 w):0<(UQ w*conj (VQ w)).re:=by
 have h1:(UQ w*conj (VQ w)).re=‖xx w^2‖^2-‖w.2‖^2:=by
  rw[<-cN,<-cN];simp only[UQ,VQ,Cx.normSq_apply,Cx.mul_re,Cx.conj_re,Cx.conj_im,Cx.add_re,Cx.add_im,Cx.sub_re,Cx.sub_im];ring
 unfold Y0 at h
 rw[h1];nlinarith[nN w.2,nN (xx w^2)]
lemma A_conj' {z:ℂ} (h:0<z.re):A (conj z)=-A z:=by
 have h1:=abs_lt.mp (A_abs_lt h);have h2:=abs_lt.mp (A_abs_lt (z:=conj z) (by simpa using h))
 have:=IsI.small (r:=A (conj z)+A z) (by rw[ma,aa_conj];abel) (by rw[abs_lt];constructor<;>linarith)
 linarith
lemma GQ_ng (w:MM× ℂ):GQ (ng w)=-GQ w:=by
 unfold GQ
 simp only[UQ_ng,VQ_ng,show(ng w).1=w.1 from rfl,show xx (ng w)=xx w from rfl]
 by_cases h1:Yp w
 ·have q:=(Ym_ng w).mpr h1
  rw[if_neg (fun h:Yp (ng w)=>h.nm q),if_pos q,if_pos h1]
 ·by_cases h2:Ym w
  ·rw[if_pos ((Yp_ng w).mpr h2),if_neg h1,if_pos h2,neg_neg]
  ·rw[if_neg (fun h=>h2 ((Yp_ng w).mp h)),if_neg (fun h=>h1 ((Ym_ng w).mp h)),if_neg h1,if_neg h2]
   by_cases h3:Y0 w
   ·rw[if_pos h3,if_pos ((Y0_ng w).mpr h3),<-A_conj' (Y0_re h3)];congr 1;simp[mul_comm]
   ·rw[if_neg h3,if_neg (fun h=>h3 ((Y0_ng w).mp h))];ring
lemma RQ_ng (a b:MM× ℂ):RQ (ng a) (ng b)=-RQ a b:=by unfold RQ;rw[GQ_ng,GQ_ng,UQ_ng,UQ_ng,VQ_ng,VQ_ng];ring
lemma lP_ng (a b:MM× ℂ):lP (ng a) (ng b)=-lP a b:=by
 unfold lP;rw[RQ_ng,rI_neg,show nx (ng a) (ng b)=nx a b from rfl]
 by_cases h:Yp a∧Yp b
 ·have q:=(Ym_ng a).mpr h.1
  rw[if_neg (fun h':Yp (ng a)∧Yp (ng b)=>h'.1.nm q),if_pos ⟨q,(Ym_ng b).mpr h.2⟩,if_pos h]
 ·by_cases h':Ym a∧Ym b
  ·rw[if_pos ⟨(Yp_ng a).mpr h'.1,(Yp_ng b).mpr h'.2⟩,if_neg h,if_pos h',neg_neg]
  ·rw[if_neg (fun q=>h' ⟨(Yp_ng a).mp q.1,(Yp_ng b).mp q.2⟩),if_neg (fun q=>h ⟨(Ym_ng a).mp q.1,(Ym_ng b).mp q.2⟩),if_neg h,if_neg h']
lemma eP_ng (a b c:MM× ℂ):eP (ng a) (ng b) (ng c)=-eP a b c:=by
 unfold eP;simp only[show ∀a,(ng a).1=a.1 from fun _=>rfl]
 by_cases h:Yp a∧Yp b∧Yp c
 ·have q:=(Ym_ng a).mpr h.1
  rw[if_neg (fun h':Yp (ng a)∧Yp (ng b)∧Yp (ng c)=>h'.1.nm q),if_pos ⟨q,(Ym_ng b).mpr h.2.1,(Ym_ng c).mpr h.2.2⟩,if_pos h,neg_neg]
 ·by_cases h':Ym a∧Ym b∧Ym c
  ·rw[if_pos ⟨(Yp_ng a).mpr h'.1,(Yp_ng b).mpr h'.2.1,(Yp_ng c).mpr h'.2.2⟩,if_neg h,if_pos h']
  ·rw[if_neg (fun q=>h' ⟨(Yp_ng a).mp q.1,(Yp_ng b).mp q.2.1,(Yp_ng c).mp q.2.2⟩),if_neg (fun q=>h ⟨(Ym_ng a).mp q.1,(Ym_ng b).mp q.2.1,(Ym_ng c).mp q.2.2⟩),if_neg h,if_neg h',neg_zero]
lemma aGQ {w:MM× ℂ} (h:OC w) (hy:yy w≠0):aa (GQ w)=aa (A (UQ w))-aa (A (VQ w)):=by
 obtain⟨hU,hV⟩:=UV_ne h hy
 have hh:=aa_half
 have key:∀x y v t:AddCircle (1:ℝ),t+t=0->5•(y+t)-4•(x+t)-2•(v-2•x)+t=5•y-v-v:=fun x y v t ht=>by
  have:5•(y+t)-4•(x+t)-2•(v-2•x)+t=5•y-v-v+(t+t):=by abel
  rw[this,ht,add_zero]
 have r5:∀r:ℝ,aa (5*r)=5•aa r:=fun r=>by rw[<-map_nsmul];congr 1;simp
 have r4:∀r:ℝ,aa (4*r)=4•aa r:=fun r=>by rw[<-map_nsmul];congr 1;simp
 have r2:∀r:ℝ,aa (2*r)=2•aa r:=fun r=>by rw[<-map_nsmul];congr 1;simp
 unfold GQ;split_ifs with h1 h2 h3
 ·have hx:=X_ne h1
  rw[ma,ms,ms,r5,r4,r2,aAy h hy,aAx h hx,aX hx hV,key _ _ _ _ hh,aUV h hy]
 ·have hx:=X_ne h2
  rw[map_neg,ma,ms,ms,r5,r4,r2,aAy h hy,aAx h hx,aX hx hU,key _ _ _ _ hh,aUV h hy];abel
 ·rw[aa_mul hU (by simpa using hV),aa_conj];abel
 ·rw[ms]
lemma aRQ {a b:MM× ℂ} (ha:OC a) (hb:OC b) (ya:yy a≠0) (yb:yy b≠0):IsI (RQ a b):=by
 obtain⟨h1,h2⟩:=UV_ne ha ya;obtain⟨h3,h4⟩:=UV_ne hb yb
 rw[<-aa_iff];unfold RQ
 rw[ma,ms,ms,aGQ ha ya,aGQ hb yb,aa_mul h3 (by simpa using h1),aa_mul h4 (by simpa using h2),aa_conj,aa_conj];abel
lemma R1 {w0:MM× ℂ} (h0:OC w0) (hy:yy w0≠0):∃W∈𝓝 w0,∀a∈W,∀b∈W,OC a->OC b->Yp a->Yp b->(nx a b:ℝ)=RQ a b:=by
 have hX:Ct fun w:MM× ℂ=>xx w^2:=xx_c.pow 2
 by_cases h:‖w0.2-xx w0^2‖<=‖xx w0^2‖/4
 ·have hx:xx w0≠0:=fun h'=>by
   rw[h'] at h;simp at h;exact h0.1 h
  obtain⟨hU,hV⟩:=UV_ne h0 hy
  obtain⟨W1,k1,l1⟩:=nA (yy_c.continuousAt (x:=w0)) hy (δ:=1/100) (by norm_num)
  obtain⟨W2,k2,l2⟩:=nA (xx_c.continuousAt (x:=w0)) hx (δ:=1/100) (by norm_num)
  obtain⟨W3,k3,l3⟩:=nA (UQ_c.continuousAt (x:=w0)) hU (δ:=1/100) (by norm_num)
  obtain⟨W4,k4,l4⟩:=nA (VQ_c.continuousAt (x:=w0)) hV (δ:=1/100) (by norm_num)
  have hq:CT (fun w=>A (VQ w/xx w^2)) w0:=by
   refine CT.comp (f:=fun w=>VQ w/xx w^2) (A_cont ?_) (VQ_c.continuousAt.div hX.continuousAt (pn _ hx))
   have:VQ w0/xx w0^2=w0.2/xx w0^2+1:=by unfold VQ;field_simp;ring
   rw[this,Cx.add_re,Cx.one_re]
   have:=re_pos (a:=w0.2) (b:=xx w0^2) (h.trans_lt (by have:=norm_pos_iff.mpr (pn 2 hx);linarith))
   linarith
  have k5:=hq (ball_mem_nhds _ (show(0:ℝ)<1/200 by norm_num))
  obtain⟨W6,k6,l6⟩:=nw_far h0.2.2.1 (fun h'=>hy (by unfold yy;rw[h',mul_zero]))
  obtain⟨W7,k7,l7⟩:=nw_far h0.2.2.2 (fun h'=>hx (by unfold xx;rw[h',mul_zero]))
  have m6:=(show Ct fun w:MM× ℂ=>w.1.1 by fun_prop).continuousAt k6
  have m7:=(show Ct fun w:MM× ℂ=>w.1.2 by fun_prop).continuousAt k7
  have ny:=yy_c.continuousAt.eventually_ne hy
  refine⟨W1∩(W2∩(W3∩(W4∩(_∩(_∩(_∩_)))))),iM k1 (iM k2 (iM k3 (iM k4 (iM k5 (iM m6 (iM m7 ny)))))),?_⟩
  rintro a ⟨a1,a2,a3,a4,a5,a6,a7,ya⟩ b ⟨b1,b2,b3,b4,b5,b6,b7,yb⟩ oa ob pa pb
  have xa:=X_ne pa;have xb:=X_ne pb
  obtain⟨ua,va⟩:=UV_ne oa ya;obtain⟨ub,vb⟩:=UV_ne ob yb
  have cj:∀z:ℂ,z≠0->conj z≠0:=fun z h=>by simpa using h
  have r5:∀r:ℝ,aa (5*r)=5•aa r:=fun r=>by rw[<-map_nsmul];congr 1;simp
  have r4:∀r:ℝ,aa (4*r)=4•aa r:=fun r=>by rw[<-map_nsmul];congr 1;simp
  have r2:∀r:ℝ,aa (2*r)=2•aa r:=fun r=>by rw[<-map_nsmul];congr 1;simp
  have e:-(5*A (yy b*conj (yy a)))+4*A (xx b*conj (xx a))+2*(A (VQ b/xx b^2)-A (VQ a/xx a^2))+A (UQ b*conj (UQ a))-A (VQ b*conj (VQ a))=0:=by
   refine IsI.small ?_ ?_
   ·rw[ms,ma,ma,ma,map_neg,r5,r4,r2,ms,aa_mul yb (cj _ ya),aa_mul xb (cj _ xa),aa_mul ub (cj _ ua),aa_mul vb (cj _ va),aa_conj,aa_conj,aa_conj,aa_conj,
     aX xb vb,aX xa va,aUV oa ya,aUV ob yb];abel
   ·have:=abs_lt.mp (l1 a a1 b b1);have:=abs_lt.mp (l2 a a2 b b2);have:=abs_lt.mp (l3 a a3 b b3);have:=abs_lt.mp (l4 a a4 b b4)
    have q1: |A (VQ a/xx a^2)-A (VQ w0/xx w0^2)| <1/200:=a5
    have q2: |A (VQ b/xx b^2)-A (VQ w0/xx w0^2)| <1/200:=b5
    have:=abs_lt.mp q1;have:=abs_lt.mp q2
    rw[abs_lt];constructor<;>linarith
  have e6:(nw a.1.1 b.1.1:ℝ)=Ag b.1.1-Ag a.1.1-A (yy b*conj (yy a)):=l6 _ a6 _ b6
  have e7:(nw a.1.2 b.1.2:ℝ)=Ag b.1.2-Ag a.1.2-A (xx b*conj (xx a)):=l7 _ a7 _ b7
  unfold nx RQ GQ;push_cast;rw[e6,e7,if_pos pa,if_pos pb];linarith
 ·refine⟨{w | ‖xx w^2‖/4<‖w.2-xx w^2‖},(isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (not_le.mp h),fun a ha b _ _ _ pa=>absurd pa (not_lt.mpr (le_of_lt ha))⟩
lemma lP_R {w0:MM× ℂ} (h0:OC w0) (hy:yy w0≠0):∃W∈𝓝 w0,∀a∈W,∀b∈W,OC a->OC b->(lP a b:ℝ)=RQ a b:=by
 obtain⟨W,hW,h1⟩:=R1 h0 hy
 obtain⟨W',hW',h2⟩:=R1 h0.ng hy
 refine⟨W∩(ng ⁻¹' W'∩{w | yy w≠0}),iM hW (iM (ng_c.continuousAt hW') (yy_c.continuousAt.eventually_ne hy)),fun a ha b hb oa ob=>?_⟩
 unfold lP;split_ifs with c1 c2
 ·exact h1 a ha.1 b hb.1 oa ob c1.1 c1.2
 ·have:=h2 _ ha.2.1 _ hb.2.1 oa.ng ob.ng ((Yp_ng a).mpr c2.1) ((Yp_ng b).mpr c2.2)
  rw[RQ_ng] at this;push_cast;rw[<-neg_eq_iff_eq_neg.mpr this];rfl
 ·exact rI_cast (aRQ oa ob ha.2.2 hb.2.2)
lemma y0_pm {w:MM× ℂ} (h:OC w) (hy:yy w=0):xx w≠0∧(Yp w∨Ym w):=by
 have h1:=h.2.1;rw[hy] at h1
 have h2:(w.2-xx w^2)*(w.2+xx w^2)=0:=by linear_combination h1
 have hx:xx w≠0:=fun h'=>by rw[h'] at h1;exact h.1 (pow_eq_zero_iff (n:=2) (by norm_num) |>.mp (by rw[h1];ring))
 have hp:0<‖xx w^2‖/4:=by have:=norm_pos_iff.mpr (pn 2 hx);linarith
 refine⟨hx,(mul_eq_zero.mp h2).imp (fun h=>?_) (fun h=>?_)⟩
 ·unfold Yp;rw[h,norm_zero];exact hp
 ·unfold Ym;rw[h,norm_zero];exact hp
lemma eP0 {w0:MM× ℂ} (hy:yy w0≠0):∃W∈𝓝 w0,∀a∈W,∀b∈W,∀c∈W,Te [a.1.1,b.1.1,c.1.1]=0∧eP a b c=0:=by
 obtain⟨W,hW,h⟩:=Te_far (a0:=w0.1.1) (fun h=>hy (by unfold yy;rw[<-h];simp[noP]))
 refine⟨_,(show Ct fun w:MM× ℂ=>w.1.1 by fun_prop).continuousAt hW,fun a ha b hb c hc=>?_⟩
 have:Te [a.1.1,b.1.1,c.1.1]=0:=h _ (by simp;exact⟨ha,hb,hc⟩)
 refine⟨this,?_⟩
 unfold eP;rw[this];simp
lemma pm_nh {w0:MM× ℂ} (h0:OC w0) (hy:yy w0=0):∃W∈𝓝 w0,∃s:ℤ,s*s=1∧(∀a∈W,∀b∈W,lP a b=s*nx a b)∧
  (∀a∈W,∀b∈W,∀c∈W,eP a b c=-(s*Te [a.1.1,b.1.1,c.1.1])):=by
 have o1:IsOpen {w | Yp w}:=by have:=xx_c;exact isOpen_lt (by fun_prop) (by fun_prop)
 have o2:IsOpen {w | Ym w}:=by have:=xx_c;exact isOpen_lt (by fun_prop) (by fun_prop)
 rcases(y0_pm h0 hy).2 with h | h
 ·refine⟨_,o1.mem_nhds h,1,by norm_num,fun a ha b hb=>?_,fun a ha b hb c hc=>?_⟩
  ·unfold lP;rw[if_pos ⟨ha,hb⟩,one_mul]
  ·unfold eP;rw[if_pos ⟨ha,hb,hc⟩,one_mul]
 ·refine⟨_,o2.mem_nhds h,-1,by norm_num,fun a ha b hb=>?_,fun a ha b hb c hc=>?_⟩
  ·unfold lP;rw[if_neg (fun h'=>h'.1.nm ha),if_pos ⟨ha,hb⟩,neg_one_mul]
  ·unfold eP;rw[if_neg (fun h'=>h'.1.nm ha),if_pos ⟨ha,hb,hc⟩,neg_one_mul,neg_neg]
lemma lP_dl {w0:MM× ℂ} (h0:OC w0):∃W∈𝓝 w0,∀a∈W,∀b∈W,∀c∈W,OC a->OC b->OC c->lP b c-lP a c+lP a b=5*eP a b c:=by
 by_cases hy:yy w0=0
 ·obtain⟨W,hW,s,-,h1,h2⟩:=pm_nh h0 hy
  obtain⟨W1,k1,l1⟩:=nw_dl h0.2.2.1
  obtain⟨W2,k2,l2⟩:=nw_dl h0.2.2.2
  obtain⟨W3,k3,l3⟩:=Te_far (a0:=w0.1.2) (fun h=>(y0_pm h0 hy).1 (by unfold xx;rw[<-h];simp[noP]))
  refine⟨W∩(_∩_),iM hW (iM ((show Ct fun w:MM× ℂ=>w.1.1 by fun_prop).continuousAt k1) ((show Ct fun w:MM× ℂ=>w.1.2 by fun_prop).continuousAt (iM k2 k3))),
   fun a ha b hb c hc _ _ _=>?_⟩
  rw[h1 b hb.1 c hc.1,h1 a ha.1 c hc.1,h1 a ha.1 b hb.1,h2 a ha.1 b hb.1 c hc.1]
  have e1:=l1 _ ha.2.1 _ hb.2.1 _ hc.2.1
  have e2:=l2 _ ha.2.2.1 _ hb.2.2.1 _ hc.2.2.1
  have e3:Te [a.1.2,b.1.2,c.1.2]=0:=l3 _ (by simp;exact⟨ha.2.2.2,hb.2.2.2,hc.2.2.2⟩)
  unfold nx;linear_combination (5*s)*e1-4*s*e2+4*s*e3
 ·obtain⟨W,hW,h1⟩:=lP_R h0 hy
  obtain⟨W1,k1,l1⟩:=eP0 hy
  obtain⟨hU,hV⟩:=UV_ne h0 hy
  obtain⟨W2,k2,l2⟩:=addA (UQ_c.continuousAt (x:=w0)) hU
  obtain⟨W3,k3,l3⟩:=addA (VQ_c.continuousAt (x:=w0)) hV
  refine⟨W∩(W1∩(W2∩W3)),iM hW (iM k1 (iM k2 k3)),fun a ha b hb c hc oa ob oc=>?_⟩
  rw[(l1 a ha.2.1 b hb.2.1 c hc.2.1).2]
  have e2:=l2 a ha.2.2.1 b hb.2.2.1 c hc.2.2.1
  have e3:=l3 a ha.2.2.2 b hb.2.2.2 c hc.2.2.2
  have:((lP b c-lP a c+lP a b:ℤ):ℝ)=((5*0:ℤ):ℝ):=by
   push_cast;rw[h1 b hb.1 c hc.1 ob oc,h1 a ha.1 c hc.1 oa oc,h1 a ha.1 b hb.1 oa ob];unfold RQ;linarith
  exact_mod_cast this
lemma lP_Y0 {w0:MM× ℂ} (h0:OC w0) (h:Y0 w0):∃W∈𝓝 w0,∀a∈W,∀b∈W,OC a->OC b->lP a b=0∧∀c∈W,eP a b c=0:=by
 have hy:yy w0≠0:=fun hy=>by
  have h1:=h0.2.1;rw[hy] at h1
  have h2:‖w0.2‖^2=‖xx w0^2‖^2:=by rw[<-norm_pow,<-norm_pow,h1];congr 1;ring
  unfold Y0 at h;nlinarith[nN w0.2,nN (xx w0^2)]
 obtain⟨W,hW,h1⟩:=lP_R h0 hy
 obtain⟨W1,k1,l1⟩:=eP0 hy
 obtain⟨hU,hV⟩:=UV_ne h0 hy
 obtain⟨W2,k2,l2⟩:=nA (UQ_c.continuousAt (x:=w0)) hU (δ:=1/100) (by norm_num)
 obtain⟨W3,k3,l3⟩:=nA (VQ_c.continuousAt (x:=w0)) hV (δ:=1/100) (by norm_num)
 have o0:IsOpen {w | Y0 w}:=by have:=xx_c;exact isOpen_lt (by fun_prop) (by fun_prop)
 have hq:CT (fun w=>A (UQ w*conj (VQ w))) w0:=
  CT.comp (f:=fun w=>UQ w*conj (VQ w)) (A_cont (Y0_re h)) (UQ_c.mul (Cx.continuous_conj.comp VQ_c)).continuousAt
 have k4:=hq (ball_mem_nhds _ (show(0:ℝ)<1/100 by norm_num))
 have g:∀w,Y0 w->GQ w=A (UQ w*conj (VQ w)):=fun w hw=>by
  have t1:¬Yp w:=fun h'=>by
   unfold Yp Y0 at*;have:=norm_sub_norm_le (xx w^2) w.2;rw[norm_sub_rev] at this;linarith[nN (xx w^2)]
  have t2:¬Ym w:=fun h'=>by
   unfold Ym Y0 at*;have:=norm_sub_norm_le (xx w^2) (-w.2);rw[norm_neg,sub_neg_eq_add,add_comm] at this;linarith[nN (xx w^2)]
  unfold GQ;rw[if_neg t1,if_neg t2,if_pos hw]
 refine⟨W∩(W1∩(W2∩(W3∩(_∩({w | Y0 w}∩{w | yy w≠0}))))),iM hW (iM k1 (iM k2 (iM k3 (iM k4 (iM (o0.mem_nhds h) (yy_c.continuousAt.eventually_ne hy)))))),
  fun a ha b hb oa ob=>⟨?_,fun c hc=>(l1 a ha.2.1 b hb.2.1 c hc.2.1).2⟩⟩
 have:(lP a b:ℝ)=0:=by
  rw[h1 a ha.1 b hb.1 oa ob]
  refine IsI.zero_of_lt (aRQ oa ob ha.2.2.2.2.2.2 hb.2.2.2.2.2.2) ?_
  unfold RQ;rw[g a ha.2.2.2.2.2.1,g b hb.2.2.2.2.2.1]
  have:=abs_lt.mp (l2 a ha.2.2.1 b hb.2.2.1);have:=abs_lt.mp (l3 a ha.2.2.2.1 b hb.2.2.2.1)
  have q1: |A (UQ a*conj (VQ a))-A (UQ w0*conj (VQ w0))| <1/100:=ha.2.2.2.2.1
  have q2: |A (UQ b*conj (VQ b))-A (UQ w0*conj (VQ w0))| <1/100:=hb.2.2.2.2.1
  have:=abs_lt.mp q1;have:=abs_lt.mp q2
  rw[abs_lt];constructor<;>linarith
 exact_mod_cast this
lemma eP_lP {w0:MM× ℂ} (h0:OC w0):∃W∈𝓝 w0,∀a∈W,∀b∈W,∀c∈W,∀d∈W,
  ((eP a b c*lP c d:ℤ):Zm 5)=((-Te [a.1.1,b.1.1,c.1.1]*nw c.1.2 d.1.2:ℤ):Zm 5):=by
 by_cases hy:yy w0=0
 ·obtain⟨W,hW,s,hs,h1,h2⟩:=pm_nh h0 hy
  refine⟨W,hW,fun a ha b hb c hc d hd=>?_⟩
  rw[h1 c hc d hd,h2 a ha b hb c hc,<-sub_eq_zero,<-Int.cast_sub,Zm.intCast_zmod_eq_zero_iff_dvd]
  exact⟨-Te [a.1.1,b.1.1,c.1.1]*(nw c.1.1 d.1.1-nw c.1.2 d.1.2),by unfold nx;push_cast;linear_combination (-Te [a.1.1,b.1.1,c.1.1]*(5*nw c.1.1 d.1.1-4*nw c.1.2 d.1.2))*hs⟩
 ·obtain⟨W1,k1,l1⟩:=eP0 hy
  exact⟨W1,k1,fun a ha b hb c hc d hd=>by rw[(l1 a ha b hb c hc).1,(l1 a ha b hb c hc).2];simp⟩
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric ComplexConjugate
lemma s1:(1:ℝ)^2=1:=by norm_num
noncomputable def hv (u:ℂ):ℂ:=(u/2)/((1+√(1-cQ u/4):ℝ):ℂ)
lemma hv_c:Ct hv:=by
 unfold hv
 refine Ct.div (by fun_prop) (Cx.continuous_ofReal.comp (by have:=Cx.continuous_normSq;fun_prop)) fun u=>?_
 have:=Real.sqrt_nonneg (1-cQ u/4)
 exact_mod_cast (by positivity:(1+√(1-cQ u/4):ℝ)≠0)
lemma hv_ist {u:ℂ} (hu:‖u‖<2):(ist 1 s1 (hv u)).1=(u/2,√(1-cQ u/4)):=by
 have h1:cQ u<4:=by rw[cN];nlinarith[nN u]
 set s:=√(1-cQ u/4) with hs
 have h2:s^2=1-cQ u/4:=Real.sq_sqrt (by linarith)
 have h3:0<s:=Real.sqrt_pos.mpr (by linarith)
 have h4:cQ (hv u)=(1-s)/(1+s):=by
  unfold hv;rw[Cx.normSq_div,Cx.normSq_div,Cx.normSq_ofReal,<-hs]
  rw[show cQ u=4*(1-s^2) by linarith,show cQ 2=4 by simp[Cx.normSq_apply];norm_num]
  field_simp;ring
 have h5:1+cQ (hv u)=2/(1+s):=by rw[h4];field_simp;ring
 refine pE ?_ ?_
 ·show((2/(1+cQ (hv u)):ℝ):ℂ)*hv u=u/2
  rw[h5,show(2/(2/(1+s)):ℝ)=1+s by field_simp]
  unfold hv;rw[<-hs]
  have:((1+s:ℝ):ℂ)≠0:=by exact_mod_cast (by positivity:1+s≠0)
  field_simp
 ·show 1*((1-cQ (hv u))/(1+cQ (hv u)))=s
  rw[h5,h4];field_simp;ring
noncomputable def hm:OH S2 ℂ where
 toFun p:=2*p.1.1
 invFun u:=ist 1 s1 (hv u)
 source:={p | 0<p.1.2}
 target:=ball 0 2
 map_source' p hp:=by
  have h1:=S2_sq p;have h2:0<p.1.2:=hp
  rw[cN] at h1
  rw[mem_ball_zero_iff,norm_mul];simp only[Cx.norm_ofNat];nlinarith[nN p.1.1]
 map_target' u hu:=by
  rw[mem_ball_zero_iff] at hu
  show 0<(ist 1 s1 (hv u)).1.2
  rw[hv_ist hu];refine Real.sqrt_pos.mpr ?_
  rw[cN];nlinarith[nN u]
 left_inv' p hp:=by
  have h1:=S2_sq p;have h2:0<p.1.2:=hp
  have h3:√(1-cQ (2*p.1.1)/4)=p.1.2:=by
   rw[show 1-cQ (2*p.1.1)/4=p.1.2^2 by rw[Cx.normSq_mul,h1];simp[Cx.normSq_apply];ring]
   exact Real.sqrt_sq h2.le
  refine St.ext ?_
  rw[hv_ist,h3]
  ·exact pE (by simp) rfl
  ·rw[cN] at h1;rw[norm_mul];simp only[Cx.norm_ofNat];nlinarith[nN p.1.1]
 right_inv' u hu:=by
  rw[mem_ball_zero_iff] at hu
  show 2*(ist 1 s1 (hv u)).1.1=u
  rw[hv_ist hu];ring
 open_source:=isOpen_lt cK (by fun_prop)
 open_target:=isOpen_ball
 continuousOn_toFun:=(by fun_prop:Ct fun p:S2=>2*p.1.1).continuousOn
 continuousOn_invFun:=((st_cont (hσ:=s1)).comp hv_c).continuousOn
noncomputable def Ph:OH MM (ℂ× ℂ):=(hm.prod hm).trans (Homeomorph.prodComm ℂ ℂ).toOpenPartialHomeomorph
lemma Ph_ap (p:MM):Ph p=(2*p.2.1.1,2*p.1.1.1):=rfl
lemma Ph_src (p:MM):p∈Ph.source↔0<p.1.1.2∧0<p.2.1.2:=by
 unfold Ph;rw[OH.trans_source];simp[OH.prod_source,hm]
lemma Ph_big:Big Ph:=fun a b ha hb=>by
 unfold Ph;rw[OH.trans_target]
 simp[hm];constructor<;>linarith
lemma O_F2 {Φ:OH MM (ℂ× ℂ)} (hB:Big Φ) {m m':MM->MM->Zm 2} (h:LC m (Wa Φ∪Wb Φ)) (h':LC m' (Wa Φ∪Wb Φ))
  (n:¬∃f,LB m f (Wa Φ∪Wb Φ)) (n':¬∃f,LB m' f (Wa Φ∪Wb Φ)):∃f,LB (fun a b=>m a b-m' a b) f (Wa Φ∪Wb Φ):=by
 have key:∀m:MM->MM->Zm 2,LC m (Wa Φ∪Wb Φ)->(¬∃f,LB m f (Wa Φ∪Wb Φ))->∃σ,LB m σ (Wa Φ)∧∃g,(∀c,PR m (Sb Φ) g c)∧∀c,g (Tt c)=g c+1:=fun m he hn=>by
  obtain⟨sa,κa,pa,ka⟩:=(ann_a hB).prim (he.mono subset_union_left)
  obtain⟨sb,κb,pb,kb⟩:=(ann_b hB).prim (he.mono subset_union_right)
  have e1:κa=0:=by exact(show ∀x y:Zm 2,5•x=4•y->x=0 by decide) _ _ (O_loop pa ka pb kb)
  obtain⟨σ,hσ,-⟩:=(ann_a hB).desc' pa (fun c=>by rw[ka,e1,add_zero])
  have e2:κb=1:=by
   by_contra h
   have h0:κb=0:=(show ∀x:Zm 2,x≠1->x=0 by decide) _ h
   obtain⟨σ',hσ',-⟩:=(ann_b hB).desc' pb (fun c=>by rw[kb,h0,add_zero])
   exact hn (glueLB (op_a hB) (op_b hB) (Wi_conn hB) hσ hσ')
  subst e2;exact⟨σ,hσ,sb,pb,kb⟩
 obtain⟨σ,a1,g,a2,a3⟩:=key m h n
 obtain⟨σ',b1,g',b2,b3⟩:=key m' h' n'
 obtain⟨f2,hf2,-⟩:=(ann_b hB).desc' (m:=fun a b=>m a b-m' a b) (g:=g-g') (fun c=>by
  obtain⟨N,hN,a⟩:=a2 c;obtain⟨N',hN',a'⟩:=b2 c
  exact⟨N∩N',iM hN hN',fun x hx y hy=>by simp only[Pi.sub_apply];rw[a x hx.1 y hy.1,a' x hx.2 y hy.2];abel⟩) (fun c=>by simp only[Pi.sub_apply];rw[a3,b3];abel)
 refine glueLB (op_a hB) (op_b hB) (Wi_conn hB) (f1:=σ-σ') (fun y hy=>?_) hf2
 obtain⟨N,hN,a⟩:=a1 y hy;obtain⟨N',hN',a'⟩:=b1 y hy
 exact⟨N∩N',iM hN hN',fun x hx y hy=>by simp only[Pi.sub_apply];rw[a x hx.1 y hy.1,a' x hx.2 y hy.2];abel⟩
noncomputable def sq (z:ℂ):ℂ:=(IsAlgClosed.exists_pow_nat_eq z (n:=2) two_pos).choose
lemma sq_sq (z:ℂ):sq z^2=z:=(IsAlgClosed.exists_pow_nat_eq z (n:=2) two_pos).choose_spec
noncomputable def FF (p:MM):ℂ:=(2*p.2.1.1)^4-(2*p.1.1.1)^5
lemma FF_c:Ct FF:=by unfold FF;fun_prop
open Classical in
noncomputable def ez (p q:MM):Zm 2:=if(sq (FF q)*conj (sq (FF p))).re<0 then 1 else 0
lemma ez_re (p q:MM):0<=((chi (ez p q):ℂ)*sq (FF q)*conj (sq (FF p))).re:=by
 unfold ez;split_ifs with h
 ·simp[chi] at*;linarith
 ·simp[chi] at*;linarith
lemma chi_c (s:Zm 2):(chi s:ℂ)*chi s=1:=by exact_mod_cast chi_sq s
lemma rt_c {p:MM} (h:FF p≠0):CT (fun q=>(chi (ez p q):ℂ)*sq (FF q)) p∧(chi (ez p p):ℂ)*sq (FF p)=sq (FF p):=by
 have h0:sq (FF p)≠0:=fun h'=>h (by rw[<-sq_sq (FF p),h'];ring)
 have h1:ez p p=0:=by
  unfold ez;rw[if_neg];rw[Cx.mul_conj,Cx.ofReal_re,not_lt];exact Cx.normSq_nonneg _
 have h2:(chi (ez p p):ℂ)*sq (FF p)=sq (FF p):=by rw[h1];simp[chi]
 refine⟨?_,h2⟩
 have n0:=norm_pos_iff.mpr h0
 rw[Metric.continuousAt_iff']
 intro δ hδ
 have h3:=Metric.continuousAt_iff'.mp (FF_c.continuousAt (x:=p)) (δ*‖sq (FF p)‖) (by positivity)
 filter_upwards [h3] with q hq
 rw[h2]
 set v:=(chi (ez p q):ℂ)*sq (FF q)
 set v0:=sq (FF p)
 have e1:(v-v0)*(v+v0)=FF q-FF p:=by
  have:v^2=FF q:=by simp only[v];rw[mul_pow,sq_sq,pow_two,chi_c,one_mul]
  rw[<-this,<-sq_sq (FF p)];ring
 have e2:‖v0‖<=‖v+v0‖:=by
  have hr:0<=(v*conj v0).re:=ez_re p q
  refine le_of_sq_le_sq ?_ (nN _)
  rw[<-cN,<-cN,Cx.normSq_add]
  linarith[Cx.normSq_nonneg v]
 rw[dist_eq_norm] at hq ⊢
 rw[<-e1,norm_mul] at hq
 by_contra hc
 have:=mul_le_mul (not_lt.mp hc) e2 n0.le (nN _)
 linarith
lemma ez_loc {p:MM} (h:FF p≠0):∃W∈𝓝 p,∀a∈W,∀b∈W,ez a b=ez p b-ez p a:=by
 obtain⟨h1,h2⟩:=rt_c h
 have h0:sq (FF p)≠0:=fun h'=>h (by rw[<-sq_sq (FF p),h'];ring)
 obtain⟨W,hW,h3⟩:=diag2 (E:=fun a b:MM=>0<(((chi (ez p b):ℂ)*sq (FF b))*conj ((chi (ez p a):ℂ)*sq (FF a))).re) (p:=p) (by
  have hc:CT (fun q:MM× MM=>(((chi (ez p q.2):ℂ)*sq (FF q.2))*conj ((chi (ez p q.1):ℂ)*sq (FF q.1))).re) (p,p):=
   Cx.continuous_re.continuousAt.comp ((CT.comp (f:=pd) (x:=(p,p)) h1 continuousAt_snd).mul
    (Cx.continuous_conj.continuousAt.comp (CT.comp (f:=pF) (x:=(p,p)) h1 continuousAt_fst)))
  refine hc.eventually (lt_mem_nhds ?_)
  simp only[];rw[h2,Cx.mul_conj,Cx.ofReal_re];exact Cx.normSq_pos.mpr h0)
 refine⟨W,hW,fun a ha b hb=>?_⟩
 have h4:=h3 a ha b hb
 have e:((chi (ez p b):ℂ)*sq (FF b))*conj ((chi (ez p a):ℂ)*sq (FF a))=((chi (ez p b)*chi (ez p a):ℤ):ℝ)*(sq (FF b)*conj (sq (FF a))):=by
  simp only[map_mul,map_intCast];push_cast;ring
 rw[e,Cx.re_ofReal_mul] at h4
 have h5:ez a b=if(sq (FF b)*conj (sq (FF a))).re<0 then 1 else 0:=by unfold ez;congr
 rcases(show ∀s t:Zm 2,(chi s*chi t=1∧s-t=0)∨(chi s*chi t=-1∧s-t=1) by decide) (ez p b) (ez p a) with⟨q1,q2⟩ | ⟨q1,q2⟩
 ·rw[q1] at h4;rw[q2,h5,if_neg];push_cast at h4;linarith
 ·rw[q1] at h4;rw[q2,h5,if_pos];push_cast at h4;linarith
lemma FF_ab {p:MM}:p∈Wa Ph∪Wb Ph↔p∈V0 Ph∧FF p≠0:=by
 rw[Wab Ph_big,Ph_ap];unfold FF;rw[sub_ne_zero];simp only[V0,mem_setOf_eq,Ph_ap];tauto
lemma ez_nt:¬∃f,LB ez f (Wa Ph∪Wb Ph):=by
 rintro⟨f,hf⟩
 let y:ℝ->ℂ:=fun θ=>(1/2:ℝ)*ce (2*rp*θ*ci)
 have ny:∀θ,‖y θ‖=1/2:=fun θ=>by
  simp only[y,norm_mul,Cx.norm_real]
  rw[show(2*rp*θ*ci:ℂ)=((2*rp*θ:ℝ):ℂ)*ci by push_cast;ring,Cx.norm_exp_ofReal_mul_I];norm_num
 let c:ℝ->MM:=fun θ=>Ph.symm (0,y θ)
 have ht:∀θ,((0,y θ):ℂ× ℂ)∈Ph.target:=fun θ=>Ph_big _ _ (by simp) (by rw[ny];norm_num)
 have yc:Ct y:=by simp only[y];fun_prop
 have cc:Ct c:=continuous_iff_continuousAt.mpr fun θ=>CT.comp (f:=fun θ=>((0,y θ):ℂ× ℂ)) (Ph.continuousAt_symm (ht θ)) (by fun_prop)
 have cP:∀θ,Ph (c θ)=(0,y θ):=fun θ=>Ph.right_inv (ht θ)
 have cF:∀θ,FF (c θ)=-y θ^5:=fun θ=>by
  have:=cP θ;rw[Ph_ap,Prod.mk.injEq] at this;unfold FF;rw[this.1,this.2];ring
 have y0:∀θ,y θ≠0:=fun θ h=>by have:=ny θ;rw[h] at this;norm_num at this
 have cn:∀θ,FF (c θ)≠0:=fun θ=>by rw[cF];exact neg_ne_zero.mpr (pn _ (y0 θ))
 have cm:∀θ,c θ∈Wa Ph∪Wb Ph:=fun θ=>FF_ab.mpr ⟨by
  simp only[V0,mem_setOf_eq,cP];exact⟨Ph.map_target (ht θ),by simp,by rw[ny];norm_num⟩,cn θ⟩
 let R:ℝ->ℂ:=fun θ=>(chi (f (c θ)):ℂ)*sq (FF (c θ))*ce (-(5*rp*θ*ci))
 have Rc:Ct R:=by
  refine Ct.mul (continuous_iff_continuousAt.mpr fun θ=>?_) (by fun_prop)
  obtain⟨W,hW,h1⟩:=hf _ (cm θ)
  have h2:CT (fun q=>(chi (f (c θ)):ℂ)*((chi (ez (c θ) q):ℂ)*sq (FF q))) (c θ):=continuousAt_const.mul (rt_c (cn θ)).1
  refine CT.congr (CT.comp (g:=fun q=>(chi (f (c θ)):ℂ)*((chi (ez (c θ) q):ℂ)*sq (FF q))) (f:=c) h2 cc.continuousAt) ?_
  filter_upwards [cc.continuousAt hW] with θ' h'
  simp only[Function.comp]
  rw[h1 _ (mn hW) _ h',<-mul_assoc,<-Int.cast_mul,<-chi_add,add_sub_cancel]
 have R2:∀θ,R θ^2=(sq (-(1/2:ℝ)^5:ℝ))^2:=fun θ=>by
  simp only[R];rw[mul_pow,mul_pow,sq_sq,sq_sq,pow_two (chi _:ℂ),chi_c,cF,one_mul,<-Cx.exp_nat_mul]
  simp only[y];rw[mul_pow,<-Cx.exp_nat_mul,neg_mul,mul_assoc,<-Cx.exp_add]
  rw[show((5:ℕ)*(2*rp*θ*ci)+(2:ℕ)*-(5*rp*θ*ci):ℂ)=0 by push_cast;ring,Cx.exp_zero];push_cast;ring
 have gn:sq (-(1/2:ℝ)^5:ℝ)≠0:=fun h=>by
  have:=sq_sq (-(1/2:ℝ)^5:ℝ);rw[h] at this;norm_num at this
 have r01:R 1=R 0:=by
  rcases isPreconnected_univ.eq_or_eq_neg_of_sq_eq (f:=R) (g:=fun _=>sq (-(1/2:ℝ)^5:ℝ)) Rc.continuousOn continuousOn_const (fun θ _=>R2 θ) (fun _=>gn) with h | h
  ·rw[h (mem_univ 1),h (mem_univ 0)]
  ·rw[h (mem_univ 1),h (mem_univ 0)];rfl
 have c01:c 1=c 0:=by
  simp only[c,y];congr 3
  rw[show(2*rp*((1:ℝ):ℂ)*ci:ℂ)=2*rp*ci by push_cast;ring,Cx.exp_two_pi_mul_I];simp
 have e5:ce (-(5*rp*((1:ℝ):ℂ)*ci))=-1:=by
  rw[show(-(5*rp*((1:ℝ):ℂ)*ci):ℂ)=rp*ci+((-3:ℤ):ℂ)*(2*rp*ci) by push_cast;ring,Cx.exp_add,Cx.exp_int_mul_two_pi_mul_I,Cx.exp_pi_mul_I];ring
 have hz:R 0=0:=by
  have:R 1=-R 0:=by simp only[R];rw[c01,e5];simp
  rw[r01] at this;exact self_eq_neg.mp this
 have:=R2 0;rw[hz] at this
 exact gn (pow_eq_zero_iff (n:=2) (by norm_num) |>.mp (by rw[<-this];ring))
lemma root {ε:MM->MM->Zm 2} {S:Set MM} {O:MM} (h:SD S O Ph) (he:LC ε Sᶜ) (hn:¬∃f,LB ε f Sᶜ):
  ∃r:ZZ->ℂ,(∀p s,r (p,s+1)=-r (p,s))∧(∀w,r w^2=FF w.1)∧∀p,p∈V0 Ph->p∉S->FF p≠0∧∀s,CT (fun q=>r (sec ε (p,s) q)) p:=by
 have hW:Wa Ph∪Wb Ph=V0 Ph\S:=h.V0S.symm
 obtain⟨f,hf⟩:=O_F2 Ph_big (m:=ez) (m':=ε) (fun p hp=>by
   obtain⟨W,hW,a⟩:=ez_loc (FF_ab.mp hp).2
   exact⟨W,hW,fun x hx y hy z hz=>by rw[a x hx y hy,a y hy z hz,a x hx z hz];abel⟩)
  (he.mono (by rw[hW];exact fun x hx=>hx.2)) ez_nt (fun⟨f,hf⟩=>h.nT he hn h.OS ⟨V0 Ph,h.V0m,f,by rw[<-hW];exact hf⟩)
 refine⟨fun w=>(chi (w.2+f w.1):ℂ)*sq (FF w.1),fun p s=>?_,fun w=>?_,fun p hp hS=>?_⟩
 ·simp only[];rw[add_right_comm,chi_add,show chi 1=-1 by simp[chi]];push_cast;ring
 ·simp only[];rw[mul_pow,sq_sq,pow_two,chi_c,one_mul]
 ·have hp':p∈Wa Ph∪Wb Ph:=by rw[hW];exact⟨hp,hS⟩
  have h0:=(FF_ab.mp hp').2
  refine⟨h0,fun s=>?_⟩
  obtain⟨W,hW,a⟩:=hf p hp'
  refine CT.congr ((rt_c h0).1.const_mul (chi (s+f p):ℂ)) ?_
  filter_upwards [hW] with q hq
  have:ez p q-ε p q=f q-f p:=a p (mn hW) q hq
  simp only[sec]
  rw[<-mul_assoc,<-Int.cast_mul,<-chi_add]
  congr 3
  generalize ez p q=x at*;generalize ε p q=y at*;generalize f p=u at*;generalize f q=v at*
  revert s x y u v;decide
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric ComplexConjugate
def Bx (c:ℝ):Set MM:={p | (0<p.1.1.2∧0<p.2.1.2)∧‖2*p.2.1.1‖<c∧‖2*p.1.1.1‖<1/2}
def bb (c:ℝ):Set S2:={a | 0<a.1.2∧‖2*a.1.1‖<c}
lemma bb_o (c:ℝ):IsOpen (bb c):=by
 have h1:IsOpen {a:S2 | 0<a.1.2}:=isOpen_lt cK (by fun_prop)
 have h2:IsOpen {a:S2 | ‖2*a.1.1‖<c}:=isOpen_lt (by fun_prop) cK
 exact h1.inter h2
lemma Bx_o (c:ℝ):IsOpen (Bx c):=by
 have h1:IsOpen {p:MM | 0<p.1.1.2}:=isOpen_lt cK (by fun_prop)
 have h2:IsOpen {p:MM | 0<p.2.1.2}:=isOpen_lt cK (by fun_prop)
 have h3:IsOpen {p:MM | ‖2*p.2.1.1‖<c}:=isOpen_lt (by fun_prop) cK
 have h4:IsOpen {p:MM | ‖2*p.1.1.1‖<1/2}:=isOpen_lt (by fun_prop) cK
 exact(h1.inter h2).inter (h3.inter h4)
lemma Bx_V {c:ℝ} (hc:c<=1) {p:MM} (h:p∈Bx c):p∈V0 Ph:=by
 simp only[V0,mem_setOf_eq,Ph_ap];exact⟨(Ph_src p).mpr h.1,h.2.1.trans_le hc,h.2.2.trans (by norm_num)⟩
section
variable(r:ZZ->ℂ)
def Qr (w:ZZ):MM× ℂ:=(w.1,r w)
open Classical in
noncomputable def lam:Ls ZZ->ℤ
 | [a,b]=>if a.1∈Bx (1/2)∧b.1∈Bx (1/2) then lP (Qr r a) (Qr r b) else 0
 | _=>0
open Classical in
noncomputable def ee:Ls ZZ->ℤ
 | [a,b,c]=>if a.1∈Bx (3/4)∧b.1∈Bx (3/4)∧c.1∈Bx (3/4) then eP (Qr r a) (Qr r b) (Qr r c) else 0
 | _=>0
variable{r}
lemma Qr_shf (r1:∀p s,r (p,s+1)=-r (p,s)) (w:ZZ):Qr r (shf 1 w)=ng (Qr r w):=by
 simp only[Qr,ng,shf];exact pE rfl (r1 _ _)
open Classical in
lemma lam_odd (r1:∀p s,r (p,s+1)=-r (p,s)):Odd' (lam r):=fun l=>by
 match l with
 | []=>rfl
 | [_]=>rfl
 | [a,b]=>
  show(if a.1∈Bx (1/2)∧b.1∈Bx (1/2) then lP (Qr r (shf 1 a)) (Qr r (shf 1 b)) else 0)=-(if a.1∈Bx (1/2)∧b.1∈Bx (1/2) then lP (Qr r a) (Qr r b) else 0)
  rw[Qr_shf r1,Qr_shf r1,lP_ng];split_ifs<;>simp
 | _::_::_::_=>rfl
open Classical in
lemma ee_odd (r1:∀p s,r (p,s+1)=-r (p,s)):Odd' (ee r):=fun l=>by
 match l with
 | []=>rfl
 | [_]=>rfl
 | [_,_]=>rfl
 | [a,b,c]=>
  show(if a.1∈Bx (3/4)∧b.1∈Bx (3/4)∧c.1∈Bx (3/4) then eP (Qr r (shf 1 a)) (Qr r (shf 1 b)) (Qr r (shf 1 c)) else 0)=-(if a.1∈Bx (3/4)∧b.1∈Bx (3/4)∧c.1∈Bx (3/4) then eP (Qr r a) (Qr r b) (Qr r c) else 0)
  rw[Qr_shf r1,Qr_shf r1,Qr_shf r1,eP_ng];split_ifs<;>simp
 | _::_::_::_::_=>rfl
lemma lam_pos {a b:ZZ} (ha:a.1∈Bx (1/2)) (hb:b.1∈Bx (1/2)):lam r [a,b]=lP (Qr r a) (Qr r b):=if_pos ⟨ha,hb⟩
lemma lam_neg {a b:ZZ} (h:¬(a.1∈Bx (1/2)∧b.1∈Bx (1/2))):lam r [a,b]=0:=if_neg h
lemma ee_pos {a b c:ZZ} (ha:a.1∈Bx (3/4)) (hb:b.1∈Bx (3/4)) (hc:c.1∈Bx (3/4)):ee r [a,b,c]=eP (Qr r a) (Qr r b) (Qr r c):=if_pos ⟨ha,hb,hc⟩
lemma ee_z {a b c:ZZ} (h:(a.1∈Bx (3/4)∧b.1∈Bx (3/4)∧c.1∈Bx (3/4))->eP (Qr r a) (Qr r b) (Qr r c)=0):ee r [a,b,c]=0:=by
 by_cases h':a.1∈Bx (3/4)∧b.1∈Bx (3/4)∧c.1∈Bx (3/4)
 ·rw[ee_pos h'.1 h'.2.1 h'.2.2,h h']
 ·exact if_neg h'
lemma lam_dg:Dg 1 (lam r):=fun l hl=>by
 match l with
 | []=>rfl
 | [_]=>rfl
 | [a,b]=>simp at hl
 | _::_::_::_=>rfl
lemma ee_dg:Dg 2 (ee r):=fun l hl=>by
 match l with
 | []=>rfl
 | [_]=>rfl
 | [_,_]=>rfl
 | [a,b,c]=>simp at hl
 | _::_::_::_::_=>rfl
end
open Classical in
noncomputable def ph2:Ls S2->ℤ
 | [a,b]=>if a∈bb (1/2)∧b∈bb (1/2) then nw a b else 0
 | _=>0
noncomputable def be (l:Ls S2):ℤ:=dl ph2 l+Te l
noncomputable def jj:Ls MM->ℤ:=cup AM.mul 2 (fun l=>(fun m=>-Te m) (l.map pF)) (fun l=>be (l.map pd))
noncomputable def JJ (l:Ls ZZ):Zm 5:=((jj (l.map pF):ℤ):Zm 5)
lemma Te_len (l:Ls S2) (h:l.length≠3):Te l=0:=u1_len _ (by simpa using h)
lemma ph2_len (l:Ls S2) (h:l.length≠2):ph2 l=0:=by
 match l with
 | []=>rfl
 | [_]=>rfl
 | [a,b]=>simp at h
 | _::_::_::_=>rfl
lemma be_len (l:Ls S2) (h:l.length≠3):be l=0:=by unfold be;rw[dl_len ph2_len l h,Te_len l h];rfl
lemma dl3' {X G:Type*} [AG G] (φ:Ls X->G) (a b c:X):dl φ [a,b,c]=φ [b,c]-φ [a,c]+φ [a,b]:=by simp[dl_cons,dl_nil];abel
lemma jj_eq (l:Ls MM):jj l=-Te ((l.take 3).map pF)*be ((l.drop 2).map pd):=rfl
lemma jj_len (l:Ls MM) (h:l.length≠5):jj l=0:=by
 rw[jj_eq]
 by_cases h1:l.length<5
 ·rw[be_len _ (by simp;omega),mul_zero]
 ·rw[be_len _ (by simp;omega),mul_zero]
lemma bb_av {a0:S2} (h:a0∉bb (3/4)):∃W∈𝓝 a0,∀a∈W,a∉bb (1/2):=by
 have hc:IsClosed {a:S2 | 0<=a.1.2∧‖2*a.1.1‖<=1/2}:=by
  have h1:IsClosed {a:S2 | 0<=a.1.2}:=isClosed_le cK (by fun_prop)
  have h2:IsClosed {a:S2 | ‖2*a.1.1‖<=1/2}:=isClosed_le (by fun_prop) cK
  exact h1.inter h2
 refine⟨_,hc.isOpen_compl.mem_nhds fun h'=>h ⟨lt_of_le_of_ne h'.1 fun e=>?_,h'.2.trans_lt (by norm_num)⟩,fun a ha ha'=>ha ⟨ha'.1.le,ha'.2.le⟩⟩
 have h1:=S2_sq a0;have h2:=h'.2
 rw[<-e,cN] at h1;rw[norm_mul] at h2;simp only[Cx.norm_ofNat] at h2
 nlinarith[nN a0.1.1]
lemma no_bb {c:ℝ} (hc:0<c):noP∈bb c:=by simp[bb,noP,hc]
lemma ph2_av {a0:S2} (h:a0∉bb (3/4)):∃W∈𝓝 a0,∀a∈W,∀b,ph2 [a,b]=0:=by
 obtain⟨W,hW,h1⟩:=bb_av h
 exact⟨W,hW,fun a ha b=>if_neg fun h'=>h1 a ha h'.1⟩
lemma be0 {a0:S2} (h:a0=noP∨a0∉bb (3/4)):∃W∈𝓝 a0,∀l:Ls S2,(∀a∈l,a∈W)->be l=0:=by
 suffices ∃W∈𝓝 a0,∀a∈W,∀b∈W,∀c∈W,be [a,b,c]=0 by
  obtain⟨W,hW,h1⟩:=this
  refine⟨W,hW,fun l hl=>?_⟩
  by_cases h3:l.length=3
  ·obtain⟨a,b,c,rfl⟩:=len3 h3
   exact h1 a (hl a (by simp)) b (hl b (by simp)) c (hl c (by simp))
  ·exact be_len l h3
 unfold be;simp only[dl3']
 rcases h with rfl | h
 ·obtain⟨W,hW,h1⟩:=nw_dl no_so
  refine⟨W∩bb (1/2),iM hW ((bb_o _).mem_nhds (no_bb (by norm_num))),fun a ha b hb c hc=>?_⟩
  simp only[ph2,ha.2,hb.2,hc.2,and_self,if_true];rw[h1 a ha.1 b hb.1 c hc.1];ring
 ·obtain⟨W,hW,h1⟩:=ph2_av h
  obtain⟨W',hW',h2⟩:=Te_far (a0:=a0) (fun e=>h (e▸no_bb (by norm_num)))
  refine⟨W∩W',iM hW hW',fun a ha b hb c hc=>?_⟩
  rw[h1 a ha.1,h1 b hb.1,h1 a ha.1,h2 _ (by simp;exact⟨ha.2,hb.2,hc.2⟩)];simp
lemma nd_neg {X G:Type*} [AG G] {φ:Ls X->G} (h:Nd φ):Nd (fun l=>-φ l):=fun a x b=>by simp only[];rw[h,neg_zero]
lemma Te_nd:Nd Te:=u1_nd.comp_map _
lemma be_nd:Nd be:=fun a x b=>by
 have h1:=Te_nd a x b
 unfold be;rw[h1,add_zero]
 by_cases h:(a++x::x::b).length=3
 ·match a,b,h with
  | [],[c],_=>simp only[Ls.nil_append];rw[dl3'];simp[ph2,nw_self]
  | [c],[],_=>simp only[Ls.cons_append,Ls.nil_append];rw[dl3'];simp[ph2,nw_self]
  | [],[],h=>simp at h
  | _::_::_,_,h=>simp at h;omega
  | _::_,_::_,h=>simp at h;omega
  | [],_::_::_,h=>simp at h
 ·exact dl_len ph2_len _ h
lemma jj_int (k:ℕ):lift jj (CC k)=-1:=by
 have hc:=cc_len k
 have i1:lift Te (cc k)=1:=cc_u1 k noP
 have i2:lift be (cc k)=1:=by
  have:lift be (cc k)=lift (dl ph2) (cc k)+lift Te (cc k):=lift_addf _ _ _
  rw[this,lift_dl,cc_D,mZ,i1,zero_add]
 unfold CC shc;rw[lift_lift]
 rw[lift_congr hc (ψ:=fun t=>-Te t*lift be (cc k)) (fun t ht=>?_)]
 ·rw[i2];simp only[mul_one]
  rw[lift_negf,i1]
 ·rw[lift_lift,lift_congr hc (φ:=fun s=>lift jj (sh t s)) (ψ:=fun s=>-Te t*be s) (fun s hs=>by
   have hs':s≠[]:=by rintro rfl;simp at hs
   have:=sh_prod (AM.mul:ℤ→+ℤ→+ℤ) 2 (φ:=fun m=>-Te m) (ψ:=be) (nd_neg Te_nd) be_nd t s ht hs'
   rw[AM.mul_apply] at this
   exact this)]
  exact lift_homf (AM.mulLeft (-Te t)) be (cc k)
variable{ε:MM->MM->Zm 2} {S:Set MM} {O:MM} {r:ZZ->ℂ}
lemma JJ_in:In ε JJ (-1):=Eventually.of_forall fun k=>by
 unfold II JJ
 have:(fun m:Ls MM=>((jj ((lft ε m).map pF):ℤ):Zm 5))=fun m=>Int.castAddHom (Zm 5) (jj m):=funext fun m=>by rw[lft_fst];rfl
 rw[this,lift_homf,jj_int];simp
lemma prod_nh {p:MM} {A B:Set S2} (hA:A∈𝓝 p.1) (hB:B∈𝓝 p.2):{q:MM | q.1∈A∧q.2∈B}∈𝓝 p:=prod_mem_nhds hA hB
lemma eqO (h:SD S O Ph) {p:MM} (hp:p∈V0 Ph) (hS:p∈S) (h1:p.1=noP):p.2=noP∧p=O:=by
 have h2:=hp;simp only[V0,mem_setOf_eq] at h2
 have h3:=(h.crv p h2.1 h2.2.1 h2.2.2).mp hS
 have hs:=(Ph_src p).mp h2.1
 rw[Ph_ap] at h3;simp only[h1,noP] at h3
 have h4:p.2.1.1=0:=by
  have:(2*p.2.1.1)^4=0:=by rw[h3];ring
  simpa using this
 refine⟨eq_no (fun h=>?_) h4,Ph.injOn h2.1 h.src ?_⟩
 ·have:=hs.2;rw[h] at this;simp[soP] at this;linarith
 ·rw[h.zer,Ph_ap,h1,h4];simp[noP]
lemma JJ_aw (h:SD S O Ph):Aw ε S JJ:=by
 have key:∀s∈S,∃W∈𝓝 s,∀l:Ls MM,(∀p∈l,p∈W)->jj l=0:=fun s hs=>by
  have fin:∀A∈𝓝 s.1,∀B∈𝓝 s.2,((∀l:Ls S2,(∀a∈l,a∈A)->Te l=0)∨(∀l:Ls S2,(∀a∈l,a∈B)->be l=0))->∃W∈𝓝 s,∀l:Ls MM,(∀p∈l,p∈W)->jj l=0:=fun A hA B hB q=>by
   refine⟨_,prod_nh hA hB,fun l hl=>?_⟩
   rw[jj_eq]
   rcases q with q | q
   ·rw[q _ fun a ha=>?_,neg_zero,zero_mul]
    obtain⟨p,hp,rfl⟩:=Lm.mp ha;exact(hl p (Lt hp)).1
   ·rw[q _ fun a ha=>?_,mul_zero]
    obtain⟨p,hp,rfl⟩:=Lm.mp ha;exact(hl p (Ld hp)).2
  by_cases h1:s.1=noP
  ·obtain⟨W,hW,h2⟩:=be0 (a0:=s.2) (by
    by_cases h3:s.2∈bb (3/4)
    ·exact Or.inl (eqO h (Bx_V (c:=3/4) (by norm_num) ⟨⟨by rw[h1];simp[noP],h3.1⟩,h3.2,by rw[h1];simp[noP]⟩) hs h1).1
    ·exact Or.inr h3)
   exact fin univ univ_mem W hW (Or.inr h2)
  ·obtain⟨W,hW,h2⟩:=Te_far (Ne.symm h1)
   exact fin W hW univ univ_mem (Or.inl h2)
 obtain⟨R,hR,h1⟩:=locK h.clo.isCompact key
 refine⟨R/2,by positivity,fun z l _ hz hl=>?_⟩
 obtain⟨s,hs,hd⟩:=(infDist_lt_iff h.ne).mp hz
 obtain⟨W,h2,h3⟩:=h1 s hs
 unfold JJ
 rw[h2 _ fun p hp=>?_];· simp
 obtain⟨w,hw,rfl⟩:=Lm.mp hp
 refine h3 ?_
 rw[mem_ball]
 calc dist w.1 s<=dist w.1 z.1+dist z.1 s:=dist_triangle _ _ _
  _<R/2+R/2:=add_lt_add (by rw[dc];exact(hl w hw).1) hd
  _=R:=by ring
lemma pb (he:LC ε Sᶜ) (r3:∀p,p∈V0 Ph->p∉S->FF p≠0∧∀s,CT (fun q=>r (sec ε (p,s) q)) p) {p0:MM} (h0:p0∈V0 Ph) (hS:p0∉S)
  {W':Zm 2->Set (MM× ℂ)} (hW':∀s,W' s∈𝓝 (p0,r (p0,s))):∃W∈𝓝 p0,∀z:ZZ,z.1∈W->∃s,∀w:ZZ,w.1∈W->w=sec ε z w.1->Qr r w∈W' s:=by
 obtain⟨V,hV,hg⟩:=he p0 hS
 have e0:ε p0 p0=0:=by
  have:=hg p0 (mn hV) p0 (mn hV) p0 (mn hV);simpa using this
 have key:∀s,{q | Qr r (sec ε (p0,s) q)∈W' s}∈𝓝 p0:=fun s=>by
  have hc:CT (fun q=>Qr r (sec ε (p0,s) q)) p0:=continuousAt_id.prodMk ((r3 p0 h0 hS).2 s)
  exact hc (by simp only[Qr,sec,e0,add_zero];exact hW' s)
 refine⟨V∩({q | Qr r (sec ε (p0,0) q)∈W' 0}∩{q | Qr r (sec ε (p0,1) q)∈W' 1}),iM hV (iM (key 0) (key 1)),fun z hz=>⟨z.2+ε z.1 p0,fun w hw e=>?_⟩⟩
 rw[sec2 hg hz.1 (mn hV) hw.1] at e
 rw[show w=sec ε (p0,z.2+ε z.1 p0) w.1 from e]
 generalize z.2+ε z.1 p0=s
 rcases(show ∀s:Zm 2,s=0∨s=1 by decide) s with rfl | rfl
 ·exact hw.2.1
 ·exact hw.2.2
lemma OCr (r2:∀w,r w^2=FF w.1) {w:ZZ} (h:w.1∈V0 Ph) (h0:FF w.1≠0):OC (Qr r w):=by
 have hs:=(Ph_src _).mp (show w.1∈Ph.source from h.1)
 have so:∀a:S2,0<a.1.2->a≠soP:=fun a h e=>by rw[e] at h;simp[soP] at h;linarith
 exact⟨fun h'=>h0 (by rw[<-r2];rw[show r w=0 from h'];ring),r2 w,so _ hs.1,so _ hs.2⟩
lemma dl_z (φ:Ls ZZ->ℤ) (l:Ls ZZ):((dl φ l:ℤ):Zm 5)=dl (fun m=>((φ m:ℤ):Zm 5)) l:=
 (congrFun (dl_hom' (Int.castAddHom (Zm 5)) φ) l).symm
lemma JJ_loc (h:SD S O Ph) (he:LC ε Sᶜ) (r2:∀w,r w^2=FF w.1)
  (r3:∀p,p∈V0 Ph->p∉S->FF p≠0∧∀s,CT (fun q=>r (sec ε (p,s) q)) p):
  EqL ε S JJ (fun l=>((dl (cup (Bs ℤ) 2 (ee r) (lam r)) l:ℤ):Zm 5)):=by
 refine locL h.clo h.ne fun p0 hp0=>?_
 have c4:∃W∈𝓝 p0,∀z:ZZ,z.1∈W->∀m:Ls ZZ,m.length=4->(∀w∈m,w.1∈W∧w=sec ε z w.1)->
   ((cup (Bs ℤ) 2 (ee r) (lam r) m:ℤ):Zm 5)=((cup AM.mul 2 (fun l=>(fun m=>-Te m) (l.map pF)) (fun l=>ph2 (l.map pd)) (m.map pF):ℤ):Zm 5):=by
  suffices ∃W∈𝓝 p0,∀z:ZZ,z.1∈W->∀a b c d:ZZ,(a.1∈W∧a=sec ε z a.1)->(b.1∈W∧b=sec ε z b.1)->(c.1∈W∧c=sec ε z c.1)->(d.1∈W∧d=sec ε z d.1)->
    ((ee r [a,b,c]*lam r [c,d]:ℤ):Zm 5)=((-Te [a.1.1,b.1.1,c.1.1]*ph2 [c.1.2,d.1.2]:ℤ):Zm 5) by
   obtain⟨W,hW,h1⟩:=this
   refine⟨W,hW,fun z hz m hm hl=>?_⟩
   obtain⟨a,b,c,d,rfl⟩:=len4 hm
   rw[cupZ];exact h1 z hz a b c d (hl a (by simp)) (hl b (by simp)) (hl c (by simp)) (hl d (by simp))
  have eT:∀a b c:ZZ,Te [a.1.1,b.1.1,c.1.1]=0->ee r [a,b,c]=0:=fun a b c h=>ee_z fun _=>by
   unfold eP Qr;simp only[h];simp
  by_cases h1:p0.1=noP
  ·by_cases h2:p0.2∈bb (3/4)
   ·have hB:p0∈Bx (3/4):=⟨⟨by rw[h1];simp[noP],h2.1⟩,h2.2,by rw[h1];simp[noP]⟩
    have hV:=Bx_V (by norm_num) hB
    have hF:=(r3 p0 hV hp0).1
    choose W' hW' h3 using fun s=>eP_lP (OCr (w:=(p0,s)) r2 hV hF)
    obtain⟨W,hW,h4⟩:=pb he r3 hV hp0 hW'
    refine⟨W∩Bx (3/4),iM hW ((Bx_o _).mem_nhds hB),fun z hz a b c d ha hb hc hd=>?_⟩
    obtain⟨s,h5⟩:=h4 z hz.1
    have h6:=h3 s _ (h5 a ha.1.1 ha.2) _ (h5 b hb.1.1 hb.2) _ (h5 c hc.1.1 hc.2) _ (h5 d hd.1.1 hd.2)
    have e1:ee r [a,b,c]=eP (Qr r a) (Qr r b) (Qr r c):=if_pos ⟨ha.1.2,hb.1.2,hc.1.2⟩
    have q:∀w:ZZ,w.1∈Bx (3/4)->(w.1∈Bx (1/2)↔w.1.2∈bb (1/2)):=fun w hw=>⟨fun h=>⟨h.1.2,h.2.1⟩,fun h=>⟨hw.1,h.2,hw.2.2⟩⟩
    rw[e1]
    by_cases h7:c.1∈Bx (1/2)∧d.1∈Bx (1/2)
    ·rw[show lam r [c,d]=lP (Qr r c) (Qr r d) from if_pos h7,h6,
      show ph2 [c.1.2,d.1.2]=nw c.1.2 d.1.2 from if_pos ⟨(q c hc.1.2).mp h7.1,(q d hd.1.2).mp h7.2⟩];rfl
    ·rw[show lam r [c,d]=0 from if_neg h7,show ph2 [c.1.2,d.1.2]=0 from if_neg (fun h=>h7 ⟨(q c hc.1.2).mpr h.1,(q d hd.1.2).mpr h.2⟩)];simp
   ·obtain⟨W,hW,h3⟩:=bb_av h2
    refine⟨_,prod_nh univ_mem hW,fun z hz a b c d ha hb hc hd=>?_⟩
    rw[show lam r [c,d]=0 from if_neg (fun h=>h3 _ hc.1.2 ⟨h.1.1.2,h.1.2.1⟩),show ph2 [c.1.2,d.1.2]=0 from if_neg (fun h=>h3 _ hc.1.2 h.1)];simp
  ·obtain⟨W,hW,h2⟩:=Te_far (Ne.symm h1)
   refine⟨_,prod_nh hW univ_mem,fun z hz a b c d ha hb hc hd=>?_⟩
   have h3:Te [a.1.1,b.1.1,c.1.1]=0:=h2 _ (by simp;exact⟨ha.1.1,hb.1.1,hc.1.1⟩)
   rw[eT a b c h3,h3];simp
 have t0:∃W∈𝓝 p0,(∀l:Ls MM,(∀p∈l,p∈W)->dl Te (l.map pF)=0)∧
   ∀l l':Ls MM,(∀p∈l,p∈W)->(∀p∈l',p∈W)->Te (l.map pF)*Te (l'.map pd)=0:=by
  obtain⟨V1,hV1,k1⟩:=Sm_nhds p0.1
  obtain⟨V2,hV2,k2⟩:=Sm_nhds noP
  have co:∀l:Ls MM,(∀p∈l,p.1∈V1)->dl Te (l.map pF)=0:=fun l hl=>by
   unfold Te;rw[dl_map]
   refine u1_coc ⟨V2,V1,k2,k1,fun p hp=>?_⟩
   simp only[Lm] at hp;obtain⟨_,⟨q,hq,rfl⟩,rfl⟩:=hp
   exact⟨mn hV2,hl q hq⟩
  by_cases h1:p0.1=noP
  ·have h2:p0.2≠noP:=fun h2=>hp0 (by
    have:p0=O:=Ph.injOn ((Ph_src p0).mpr ⟨by rw[h1];simp[noP],by rw[h2];simp[noP]⟩) h.src (by rw[h.zer,Ph_ap,h1,h2];simp[noP])
    rw[this];exact h.OS)
   obtain⟨W,hW,h3⟩:=Te_far h2.symm
   exact⟨_,prod_nh hV1 hW,fun l hl=>co l fun p hp=>(hl p hp).1,fun l l' _ hl=>by
    rw[h3 (l'.map pd) fun a ha=>?_,mul_zero]
    obtain⟨p,hp,rfl⟩:=Lm.mp ha;exact(hl p hp).2⟩
  ·obtain⟨W,hW,h3⟩:=Te_far (Ne.symm h1)
   exact⟨_,prod_nh (iM hV1 hW) univ_mem,fun l hl=>co l fun p hp=>(hl p hp).1.1,fun l l' hl _=>by
    rw[h3 _ fun a ha=>?_,zero_mul]
    obtain⟨p,hp,rfl⟩:=Lm.mp ha;exact(hl p hp).1.2⟩
 obtain⟨W,hW,h1⟩:=c4
 obtain⟨W',hW',h2,h3⟩:=t0
 refine⟨W∩W',iM hW hW',fun z hz l hl=>?_⟩
 by_cases h5:l.length=5
 ·rw[dl_z,show dl (fun m=>((cup (Bs ℤ) 2 (ee r) (lam r) m:ℤ):Zm 5)) l=dl (fun m=>((cup AM.mul 2 (fun l=>(fun m=>-Te m) (l.map pF)) (fun l=>ph2 (l.map pd)) (m.map pF):ℤ):Zm 5)) l from
   lift_congr (bd_mem l) fun m hm=>h1 z hz.1 m (by omega) fun w hw=>⟨(hl w (hm.1.subset hw)).1.1,(hl w (hm.1.subset hw)).2⟩]
  rw[<-dl_z (fun m=>cup AM.mul 2 (fun l=>(fun m=>-Te m) (l.map pF)) (fun l=>ph2 (l.map pd)) (m.map pF)),dl_map,leibniz _ _ _ _ _ (by simp;omega)]
  unfold JJ;congr 1
  rw[jj_eq]
  have hm:∀p∈l.map pF,p∈W':=fun p hp=>by obtain⟨w,hw,rfl⟩:=Lm.mp hp;exact(hl w hw).1.2
  set l':=l.map pF
  have a1:dl (fun l:Ls MM=>(fun m=>-Te m) (l.map pF)) (l'.take 4)=0:=by
   refine(dl_map (fun m=>-Te m) pF (l'.take 4)).trans ?_
   rw[show(fun m=>-Te m)=(-1:ℤ)•Te from funext fun m=>by simp]
   have:=congrFun (dl_zsmul' (-1) Te) ((l'.take 4).map pF)
   rw[this,Pi.smul_apply,h2 _ fun p hp=>hm p (Lt hp)];simp
  have a2:=h3 (l'.take 3) (l'.drop 2) (fun p hp=>hm p (Lt hp)) (fun p hp=>hm p (Ld hp))
  have a3:dl (fun l:Ls MM=>ph2 (l.map pd)) (l'.drop 2)=dl ph2 ((l'.drop 2).map pd):=dl_map _ _ _
  show _=dl (fun l:Ls MM=>(fun m=>-Te m) (l.map pF)) (l'.take 4)*ph2 ((l'.drop 3).map pd)+(-1:ℤ)^2•(-Te ((l'.take 3).map pF)*dl (fun l:Ls MM=>ph2 (l.map pd)) (l'.drop 2))
  rw[a1,a3];unfold be;simp only[zero_mul,zero_add,neg_one_sq,one_smul];linear_combination -a2
 ·have:Dg 3 (cup (Bs ℤ) 2 (ee r) (lam r)):=cup_Dg (Bs ℤ) ee_dg lam_dg
  rw[this.dl l (by omega)];unfold JJ;rw[jj_len _ (by simpa using h5)]
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric ComplexConjugate
variable{ε:MM->MM->Zm 2} {S:Set MM} {O:MM} {r:ZZ->ℂ}
lemma hpos {a:S2} (h:0<=a.1.2) (h2:‖2*a.1.1‖<=3/4):0<a.1.2:=by
 refine lt_of_le_of_ne h fun e=>?_
 have h1:=S2_sq a
 rw[<-e,cN] at h1;rw[norm_mul] at h2;simp only[Cx.norm_ofNat] at h2
 nlinarith[nN a.1.1]
lemma FF_cont:Ct FF:=by unfold FF;fun_prop
lemma lam_ee (h:SD S O Ph) (he:LC ε Sᶜ) (r2:∀w,r w^2=FF w.1)
  (r3:∀p,p∈V0 Ph->p∉S->FF p≠0∧∀s,CT (fun q=>r (sec ε (p,s) q)) p):
  EqN ε S (dl (lam r)) ((5:ℤ)•ee r):=by
 let C:Set MM:={p | (0<=p.1.1.2∧0<=p.2.1.2)∧‖2*p.2.1.1‖<=3/4∧‖2*p.1.1.1‖<=1/2}
 have hC:IsClosed C:=by
  have h1:IsClosed {p:MM | 0<=p.1.1.2}:=isClosed_le cK (by fun_prop)
  have h2:IsClosed {p:MM | 0<=p.2.1.2}:=isClosed_le cK (by fun_prop)
  have h3:IsClosed {p:MM | ‖2*p.2.1.1‖<=3/4}:=isClosed_le (by fun_prop) cK
  have h4:IsClosed {p:MM | ‖2*p.1.1.1‖<=1/2}:=isClosed_le (by fun_prop) cK
  exact(h1.inter h2).inter (h3.inter h4)
 have CV:∀p∈C,(0<p.1.1.2∧0<p.2.1.2)∧p∈V0 Ph:=fun p hp=>by
  have a:0<p.1.1.2∧0<p.2.1.2:=⟨hpos hp.1.1 (hp.2.2.trans (by norm_num)),hpos hp.1.2 hp.2.1⟩
  exact⟨a,(Ph_src p).mpr a,hp.2.1.trans_lt (by norm_num),hp.2.2.trans_lt (by norm_num)⟩
 let K:Set MM:=C∩({p | 1/2<=‖2*p.2.1.1‖}∪{p | 1/2<=‖2*p.1.1.1‖})∩{p | ‖(2*p.2.1.1)^2‖^2<=16*‖FF p‖}
 have hK:IsClosed K:=by
  have h1:IsClosed {p:MM | 1/2<=‖2*p.2.1.1‖}:=isClosed_le cK (by fun_prop)
  have h2:IsClosed {p:MM | 1/2<=‖2*p.1.1.1‖}:=isClosed_le cK (by fun_prop)
  have h3:IsClosed {p:MM | ‖(2*p.2.1.1)^2‖^2<=16*‖FF p‖}:=isClosed_le (by fun_prop) (cK.mul FF_cont.norm)
  exact(hC.inter (h1.union h2)).inter h3
 have KS : ∀ p ∈ K, 0 < infDist p S := fun p hp => (pos_S h.clo h.ne).mp fun hS => by
  have hV:=(CV p hp.1.1).2
  have h1:=(h.crv p hV.1 hV.2.1 hV.2.2).mp hS
  have h2:FF p=0:=sub_eq_zero.mpr h1
  have h3:‖(2*p.2.1.1)^2‖^2<=16*‖FF p‖:=hp.2
  rw[h2,norm_zero,mul_zero] at h3
  have h4:2*p.2.1.1=0:=by
   have:‖(2*p.2.1.1)^2‖=0:=by nlinarith[nN ((2*p.2.1.1)^2),sq_nonneg ‖(2*p.2.1.1)^2‖]
   exact pow_eq_zero_iff (n:=2) (by norm_num) |>.mp (norm_eq_zero.mp this)
  have h5:2*p.1.1.1=0:=by
   have h6:(2*p.2.1.1)^4=(2*p.1.1.1)^5:=h1
   rw[h4] at h6;exact pow_eq_zero_iff (n:=5) (by norm_num) |>.mp (by rw[<-h6];ring)
  rcases hp.1.2 with h7 | h7
  ·rw[mem_setOf_eq,h4] at h7;norm_num at h7
  ·rw[mem_setOf_eq,h5] at h7;norm_num at h7
 obtain⟨ρ1,h1,hρ⟩:=hK.isCompact.exists_forall_le' (continuous_infDist_pt S).continuousOn KS
 refine locN h.clo h.ne h1 fun p0 hp0 hd=>?_
 suffices ∃W∈𝓝 p0,∀z:ZZ,z.1∈W->∀a b c:ZZ,(a.1∈W∧a=sec ε z a.1)->(b.1∈W∧b=sec ε z b.1)->(c.1∈W∧c=sec ε z c.1)->
   lam r [b,c]-lam r [a,c]+lam r [a,b]=5*ee r [a,b,c] by
  obtain⟨W,hW,h2⟩:=this
  refine⟨W,hW,fun z hz l hl=>?_⟩
  by_cases h3:l.length=3
  ·obtain⟨a,b,c,rfl⟩:=len3 h3
   rw[dl3',h2 z hz a b c (hl a (by simp)) (hl b (by simp)) (hl c (by simp))];simp
  ·rw[lam_dg.dl l h3,Pi.smul_apply,ee_dg l h3,smul_zero]
 have hop:V0 Ph∩Sᶜ∈𝓝 p0∨p0∉V0 Ph:=by
  by_cases hV:p0∈V0 Ph
  ·exact Or.inl ((V0_open.inter h.clo.isOpen_compl).mem_nhds ⟨hV,hp0⟩)
  ·exact Or.inr hV
 have oc:∀w:ZZ,w.1∈V0 Ph∩Sᶜ->OC (Qr r w):=fun w hw=>OCr r2 hw.1 (r3 _ hw.1 hw.2).1
 by_cases c1:p0∈Bx (1/2)
 ·have hV:=Bx_V (by norm_num) c1
  choose W' hW' h3 using fun s=>lP_dl (oc (p0,s) ⟨hV,hp0⟩)
  obtain⟨W,hW,h4⟩:=pb he r3 hV hp0 hW'
  refine⟨W∩(Bx (1/2)∩(V0 Ph∩Sᶜ)),iM hW (iM ((Bx_o _).mem_nhds c1) (hop.resolve_right (not_not.mpr hV))),fun z hz a b c ha hb hc=>?_⟩
  obtain⟨s,h5⟩:=h4 z hz.1
  have q:∀w:ZZ,w.1∈Bx (1/2)->w.1∈Bx (3/4):=fun w hw=>⟨hw.1,hw.2.1.trans (by norm_num),hw.2.2⟩
  rw[lam_pos hb.1.2.1 hc.1.2.1,lam_pos ha.1.2.1 hc.1.2.1,lam_pos ha.1.2.1 hb.1.2.1,ee_pos (q _ ha.1.2.1) (q _ hb.1.2.1) (q _ hc.1.2.1)]
  exact h3 s _ (h5 a ha.1.1 ha.2) _ (h5 b hb.1.1 hb.2) _ (h5 c hc.1.1 hc.2) (oc a ha.1.2.2) (oc b hb.1.2.2) (oc c hc.1.2.2)
 by_cases c2:p0∈C
 ·obtain⟨hh,hV⟩:=CV p0 c2
  have c3:16*‖FF p0‖<‖(2*p0.2.1.1)^2‖^2:=by
   by_contra hc
   refine absurd (hρ p0 ⟨⟨c2,?_⟩,not_lt.mp hc⟩) (not_le.mpr hd)
   by_contra h7
   simp only[mem_union,mem_setOf_eq,not_or,not_le] at h7
   exact c1 ⟨hh,h7.1,h7.2⟩
  have y0:∀s,Y0 (Qr r (p0,s)):=fun s=>by
   have e:‖r (p0,s)‖^2=‖FF p0‖:=by rw[<-norm_pow,r2]
   show ‖r (p0,s)‖<‖(2*p0.2.1.1)^2‖/4
   refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
   rw[e,div_pow];linarith
  choose W' hW' h3 using fun s=>lP_Y0 (oc (p0,s) ⟨hV,hp0⟩) (y0 s)
  obtain⟨W,hW,h4⟩:=pb he r3 hV hp0 hW'
  refine⟨W∩(V0 Ph∩Sᶜ),iM hW (hop.resolve_right (not_not.mpr hV)),fun z hz a b c ha hb hc=>?_⟩
  obtain⟨s,h5⟩:=h4 z hz.1
  have a1:=h5 a ha.1.1 ha.2;have a2:=h5 b hb.1.1 hb.2;have a3:=h5 c hc.1.1 hc.2
  have o1:=oc a ha.1.2;have o2:=oc b hb.1.2;have o3:=oc c hc.1.2
  have z2:∀u v:ZZ,lP (Qr r u) (Qr r v)=0->lam r [u,v]=0:=fun u v e=>by
   by_cases k:u.1∈Bx (1/2)∧v.1∈Bx (1/2)
   ·rw[lam_pos k.1 k.2,e]
   ·exact lam_neg k
  rw[z2 b c (h3 s _ a2 _ a3 o2 o3).1,z2 a c (h3 s _ a1 _ a3 o1 o3).1,z2 a b (h3 s _ a1 _ a2 o1 o2).1,ee_z fun _=>(h3 s _ a1 _ a2 o1 o2).2 _ a3];simp
 ·refine⟨Cᶜ,hC.isOpen_compl.mem_nhds c2,fun z hz a b c ha hb hc=>?_⟩
  have q:∀t:ℝ,t<=3/4->∀p∈Bx t,p∈C:=fun t ht p hp=>⟨⟨hp.1.1.le,hp.1.2.le⟩,hp.2.1.le.trans ht,hp.2.2.le⟩
  rw[lam_neg fun k=>hb.1 (q _ (by norm_num) _ k.1),lam_neg fun k=>ha.1 (q _ (by norm_num) _ k.1),lam_neg fun k=>ha.1 (q _ (by norm_num) _ k.1),
   ee_z fun k=>(ha.1 (q _ (by norm_num) _ k.1)).elim];simp
noncomputable def Q5:ℤ→+AddCircle (1:ℚ):=qz.comp ((AM.mulRight (1/5:ℚ)).comp (Int.castAddHom ℚ))
lemma Q5_ap (n:ℤ):Q5 n=qz ((n:ℚ)*(1/5)):=rfl
lemma Q5_5 (n:ℤ):Q5 (5*n)=0:=by rw[Q5_ap,<-qz_int n];congr 1;push_cast;ring
lemma A_exp {t:ℝ} (h1:-(1/2)<t) (h2:t<1/2):A (ce (2*rp*t*ci))=t:=by
 have hp:=Real.pi_pos
 have e:(2*rp*t*ci:ℂ).im=2*rp*t:=by simp
 have:=Cx.log_exp (x:=2*rp*t*ci) (by rw[e];nlinarith) (by rw[e];nlinarith)
 unfold A;rw[<-Cx.log_im,this,e];field_simp
lemma aa_exp (t:ℝ):aa (A (ce (2*rp*t*ci)))=aa t:=by
 rw[<-sub_eq_zero,<-ms,aa_iff]
 apply angle_int
 have hp:=Real.pi_pos.ne'
 have e:2*rp*(A (ce (2*rp*t*ci))-t)=Cx.arg (ce (((2*rp*t:ℝ):ℂ)*ci))-2*rp*t:=by
  unfold A;push_cast;field_simp
 have:=Cx.arg_cos_add_sin_mul_I_coe_angle ((2*rp*t:ℝ):Real.Angle)
 rw[Real.Angle.cos_coe,Real.Angle.sin_coe,Cx.ofReal_cos,Cx.ofReal_sin,<-Cx.exp_mul_I] at this
 rw[e,Real.Angle.coe_sub,this,sub_self]
lemma kap (h:SD S O Ph) (r2:∀w,r w^2=FF w.1)
  (r3:∀p,p∈V0 Ph->p∉S->FF p≠0∧∀s,CT (fun q=>r (sec ε (p,s) q)) p)
  {Φ':OH MM (ℂ× ℂ)} (h':SD S O Φ') (hs:Scl Ph Φ') {σ:MM->Zm 2} {κ:AddCircle (1:ℚ)} (hσ:LB ε σ (Wa Φ'))
  (hm:MON Φ' σ (fun l=>Q5 (lam r l)) κ):κ=qz (4/5)∨κ=qz (-(4/5)):=by
 classical
 obtain⟨ga,pa,ka⟩:=hm
 obtain⟨h1,τ,t1,t2,t3⟩:=hs
 let ex:ℝ->ℂ:=fun θ=>-1+2*rp*θ*ci
 have re:∀θ,(ex θ).re=-1:=fun θ=>by simp[ex]
 let c:ℝ->EE 0 1 (PP 5 4):=fun θ=>⟨(ex θ,0),by rw[re];norm_num,by simp,PP_zero (by norm_num) _ (Cx.exp_ne_zero _)⟩
 have hc:Ct c:=Ct.subtype_mk (by fun_prop) _
 let p:ℝ->MM:=fun θ=>Sa Φ' (c θ)
 have hA:=ann_a h'.big
 have cp:Ct p:=hA.cont.comp hc
 have pW:∀θ,p θ∈Wa Φ':=fun θ=>hA.mem _
 have pS:∀θ,p θ∉S:=fun θ=>by have:p θ∈Wa Φ'∪Wb Φ':=Or.inl (pW θ);rw[<-h'.V0S] at this;exact this.2
 have n1:∀θ,‖ce (ex θ)‖<1/2:=fun θ=>by
  rw[Cx.norm_exp,re,Real.exp_neg,<-one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith[Real.exp_one_gt_d9])
 have pP:∀θ,Ph (p θ)=((τ^5:ℝ)*ce (ex θ),0):=fun θ=>by
  have:=Φ'.right_inv (h'.big (ce (ex θ)) 0 ((n1 θ).trans (by norm_num)) (by simp))
  rw[t3,show Φ' (p θ)=_ from this];simp
 have px:∀θ,2*(p θ).2.1.1=(τ^5:ℝ)*ce (ex θ):=fun θ=>congrArg pF (pP θ)
 have py:∀θ,2*(p θ).1.1.1=0:=fun θ=>congrArg pd (pP θ)
 have ph:∀θ,0<(p θ).1.1.2∧0<(p θ).2.1.2:=fun θ=>(Ph_src _).mp (h1▸(pW θ).1)
 have pB:∀θ,p θ∈Bx (1/2):=fun θ=>⟨ph θ,by
  rw[px,norm_mul,Cx.norm_real,Real.norm_of_nonneg (by positivity)]
  calc τ^5*‖ce (ex θ)‖<=1*‖ce (ex θ)‖:=mul_le_mul_of_nonneg_right (pow_le_one₀ t1.le t2) (nN _)
   _<1/2:=by rw[one_mul];exact n1 θ,by rw[py];norm_num⟩
 have pV:∀θ,p θ∈V0 Ph:=fun θ=>Bx_V (by norm_num) (pB θ)
 have so:∀a:S2,0<a.1.2->a≠soP:=fun a h e=>by rw[e] at h;simp[soP] at h;linarith
 have p1:∀θ,(p θ).1=noP:=fun θ=>eq_no (so _ (ph θ).1) (by simpa using py θ)
 let w:ℝ->ZZ:=fun θ=>(p θ,σ (p θ))
 have oc:∀θ,OC (Qr r (w θ)):=fun θ=>OCr r2 (pV θ) (r3 _ (pV θ) (pS θ)).1
 have pm:∀θ,Yp (Qr r (w θ))∨Ym (Qr r (w θ)):=fun θ=>(y0_pm (oc θ) (py θ)).2
 let s:ℝ->ℤ:=fun θ=>if Yp (Qr r (w θ)) then 1 else -1
 have wc:∀θ0,CT (fun θ=>Qr r (w θ)) θ0:=fun θ0=>by
  obtain⟨N,hN,a1⟩:=hσ _ (pW θ0)
  have k1:CT (fun q=>Qr r (sec ε (w θ0) q)) (p θ0):=continuousAt_id.prodMk ((r3 _ (pV θ0) (pS θ0)).2 _)
  have k2:CT (fun θ=>Qr r (sec ε (w θ0) (p θ))) θ0:=CT.comp (f:=p) k1 cp.continuousAt
  refine k2.congr ?_
  filter_upwards [cp.continuousAt hN] with θ hθ
  congr 1
  simp only[w,sec,a1 _ (mn hN) _ hθ,add_sub_cancel]
 have xc:Ct xx:=by unfold xx;fun_prop
 have op1:IsOpen {w | Yp w}:=isOpen_lt (by fun_prop) (by fun_prop)
 have op2:IsOpen {w | Ym w}:=isOpen_lt (by fun_prop) (by fun_prop)
 have sc:∀θ0,∀ᶠ θ in 𝓝 θ0,s θ=s θ0∧lam r [w θ0,w θ]=s θ0*(-4*nw (p θ0).2 (p θ).2):=fun θ0=>by
  have nn1:∀θ,nx (Qr r (w θ0)) (Qr r (w θ))=-4*nw (p θ0).2 (p θ).2:=fun θ=>by
   show 5*nw (p θ0).1 (p θ).1-4*nw (p θ0).2 (p θ).2=_
   rw[p1,p1,nw_self];ring
  rcases pm θ0 with k | k
  ·filter_upwards [wc θ0 (op1.mem_nhds k)] with θ hθ
   have hθ':Yp (Qr r (w θ)):=hθ
   have s0:s θ0=1:=if_pos k
   refine⟨by rw[s0];exact if_pos hθ',?_⟩
   rw[lam_pos (pB _) (pB _),s0,one_mul,<-nn1];exact if_pos ⟨k,hθ'⟩
  ·filter_upwards [wc θ0 (op2.mem_nhds k)] with θ hθ
   have hθ':Ym (Qr r (w θ)):=hθ
   have ne:∀{w},Ym w->¬Yp w:=fun k k'=>k'.nm k
   have s0:s θ0=-1:=if_neg (ne k)
   refine⟨by rw[s0];exact if_neg (ne hθ'),?_⟩
   rw[lam_pos (pB _) (pB _),s0,<-nn1,neg_one_mul]
   unfold lP;rw[if_neg fun k'=>ne k k'.1,if_pos ⟨k,hθ'⟩]
 have xe:∀θ,2*(p θ).2.1.1=((τ^5*Real.exp (-1):ℝ):ℂ)*ce (2*rp*θ*ci):=fun θ=>by
  rw[px];simp only[ex];rw[Cx.exp_add];push_cast;ring
 have x0:∀θ,(p θ).2.1.1≠0:=fun θ h=>by
  have:=px θ;rw[h,mul_zero] at this
  have t5:((τ^5:ℝ):ℂ)≠0:=by exact_mod_cast (pow_pos t1 5).ne'
  exact mul_ne_zero t5 (Cx.exp_ne_zero _) this.symm
 let m:ℝ->ℝ:=fun θ=>θ+1/2-Ag (p θ).2
 have pos:0<τ^5*Real.exp (-1):=by positivity
 have mI:∀θ,IsI (m θ):=fun θ=>by
  rw[<-aa_iff]
  simp only[m];rw[ms,ma,aa_Ag (so _ (ph θ).2) (x0 θ),xe,A_real_mul pos,aa_exp,sub_self]
 let M:ℝ->ℤ:=fun θ=>rI (m θ)
 have hM:∀θ,(M θ:ℝ)=m θ:=fun θ=>rI_cast (mI θ)
 have wn:∀θ0,∀ᶠ θ in 𝓝 θ0,nw (p θ0).2 (p θ).2=-(M θ-M θ0):=fun θ0=>by
  obtain⟨W,hW,a1⟩:=nw_far (so _ (ph θ0).2) (x0 θ0)
  have c2:CT (fun θ=>(p θ).2) θ0:=(cs.comp cp).continuousAt
  filter_upwards [c2 hW,Ioo_mem_nhds (show θ0-1/2<θ0 by linarith) (show θ0<θ0+1/2 by linarith)] with θ hθ hθ'
  have a2:=a1 _ (mn hW) _ hθ
  have e:(2*(p θ).2.1.1)*conj (2*(p θ0).2.1.1)=(((τ^5*Real.exp (-1))*(τ^5*Real.exp (-1)):ℝ):ℂ)*ce (2*rp*((θ-θ0:ℝ):ℂ)*ci):=by
   rw[xe,xe,map_mul,Cx.conj_ofReal,<-Cx.exp_conj]
   have:(2*rp*((θ-θ0:ℝ):ℂ)*ci:ℂ)=2*rp*θ*ci+conj (2*rp*θ0*ci):=by
    simp only[map_mul,Cx.conj_ofReal,Cx.conj_I,map_ofNat];push_cast;ring
   rw[this,Cx.exp_add];push_cast;ring
  rw[e,A_real_mul (by positivity),A_exp (by linarith[hθ'.1]) (by linarith[hθ'.2])] at a2
  have:((nw (p θ0).2 (p θ).2:ℤ):ℝ)=((-(M θ-M θ0):ℤ):ℝ):=by
   rw[a2];push_cast;rw[hM,hM];simp only[m];ring
  exact_mod_cast this
 have c10:p 1=p 0:=by
  show Φ'.symm _=Φ'.symm _
  congr 2;show ce (ex 1)=ce (ex 0)
  have:ex 1=ex 0+2*rp*ci:=by simp[ex]
  rw[this,Cx.exp_periodic]
 have M10:M 1=M 0+1:=by
  have:(M 1:ℝ)=((M 0+1:ℤ):ℝ):=by push_cast;rw[hM,hM];simp only[m,c10];ring
  exact_mod_cast this
 have s10:s 1=s 0:=const_of_loc isPreconnected_univ (g:=s) (fun y _=>⟨_,sc y,fun a ha=>ha.1.1⟩) 1 trivial 0 trivial
 have fin:=const_of_loc isPreconnected_univ (g:=fun θ=>ga (c θ)-Q5 (s θ*(4*M θ))) (fun y _=>by
  obtain⟨N,hN,a1⟩:=pa (c y)
  refine⟨_,iM (hc.continuousAt hN) (iM (sc y) (wn y)),fun θ hθ=>?_⟩
  obtain⟨⟨b1,⟨b2,b3⟩,b4⟩,-⟩:=hθ
  have b5:=a1 _ (mn hN) _ b1
  have b6:unt (fun l=>Q5 (lam r l)) σ (Sa Φ' (c y)) (Sa Φ' (c θ))=Q5 (lam r [w y,w θ]):=rfl
  rw[b6,b3,b4] at b5
  show ga (c θ)-Q5 (s θ*(4*M θ))=ga (c y)-Q5 (s y*(4*M y))
  rw[b2,sub_eq_sub_iff_sub_eq_sub,<-b5,<-ms];congr 1;ring) 1 trivial 0 trivial
 have c1:c 1=Tt (c 0):=St.ext (by
  refine pE ?_ rfl
  show ex 1=ex 0+2*rp*ci
  simp[ex])
 simp only[c1,ka,s10,M10] at fin
 have k0:κ=Q5 (s 0*4):=by
  have:s 0*(4*(M 0+1))=s 0*(4*M 0)+s 0*4:=by ring
  rw[this,ma] at fin
  rw[sub_eq_sub_iff_add_eq_add] at fin
  have f2:(ga (c 0)+Q5 (s 0*(4*M 0)))+κ=(ga (c 0)+Q5 (s 0*(4*M 0)))+Q5 (s 0*4):=by
   rw[add_right_comm,fin];abel
  exact add_left_cancel f2
 have s1:s 0=1∨s 0=-1:=by simp only[s];split_ifs<;>simp
 rcases s1 with k | k<;>rw[k] at k0
 ·left;rw[k0,Q5_ap];congr 1;norm_num
 ·right;rw[k0,Q5_ap];congr 1;norm_num
lemma RED (h:SD S O Ph) (he:LC ε Sᶜ) (hn:¬∃f,LB ε f Sᶜ) (HP:Push ε S):False:=by
 have H:Tw ε S:=⟨h.clo,h.ne,fun x hx=>he x hx⟩
 obtain⟨r,r1,r2,r3⟩:=root h he hn
 have hle:=lam_ee h he r2 r3
 have e1:dl (fun l=>Q5 (lam r l))=fun l=>Q5 (dl (lam r) l):=dl_hom' Q5 (lam r)
 have l3:EqN ε S (dl (fun l=>Q5 (lam r l))) 0:=by
  rw[e1]
  have:=hle.comp (fun n=>Q5 n)
  refine this.trans (EqN.of_EqL (EqL.of_eq (funext fun l=>?_)))
  show Q5 ((5:ℤ)•ee r l)=0
  rw[sM,Q5_5]
 refine FINAL H HP (lam_odd r1) lam_dg (ee_odd r1) ee_dg hle (fun Λ o d c=>?_) (JJ_aw h) (JJ_loc h he r2 r3) JJ_in (by decide)
  (fun x y hx hy=>bI_add H be_BC.1 hx hy) (fun x y hx hy=>bI_add H be_BC.2 hx hy) (fun x y hx hy v hv=>Bb2 H hx hy hv) (fun a ha c1 c2=>B02 h H ha c1 c2)
 obtain⟨k,F,a1,a2,a3⟩:=h.LT he hn ((lam_odd r1).hom Q5) (lam_dg.hom Q5) l3 (fun Φ' h' hs σ κ hσ hm=>kap h r2 r3 h' hs hσ hm) o d c
 refine⟨k,F,a1,a2,a3.trans (EqN.of_EqL (EqL.of_eq (funext fun l=>?_)))⟩
 show k•Q5 (lam r l)+dl F l=_
 rw[Q5_ap,<-mz];congr 2;simp only[zsmul_eq_mul];ring
end Mo397765
namespace Mo397765
open FreeAbelianGroup
open Filter Topology Set Metric
variable{ε:MM->MM->Zm 2} {S:Set MM} {O:MM} {Φ:OH MM (ℂ× ℂ)}
abbrev YS (S:Set MM):={y:MM//y∉S}
open Classical in
lemma cpush {A:Set (ℂ× ℂ)} (hA:IsCompact A) (hAt:A⊆Φ.target) {h:(ℂ× ℂ)× ℝ->ℂ× ℂ} (h0:∀q∉A,∀t,h (q,t)=q) (h1:∀q∈A,∀t,h (q,t)∈A)
  (h2:∀q∈Φ.target,∀t,Φ.symm q∉S->Φ.symm (h (q,t))∉S) (h3:∀q∈Φ.target,Φ.symm q∉S->∀t,CT h (q,t)):
  ∃H:YS S× ℝ->YS S,Ct H∧∀y t,(H (y,t)).1=if y.1∈Φ.source then Φ.symm (h (Φ y.1,t)) else y.1:=by
 have ht:∀q∈Φ.target,∀t,h (q,t)∈Φ.target:=fun q hq t=>by
  by_cases k:q∈A
  ·exact hAt (h1 q k t)
  ·rw[h0 q k];exact hq
 have hS:∀p:YS S× ℝ,(if p.1.1∈Φ.source then Φ.symm (h (Φ p.1.1,p.2)) else p.1.1)∉S:=fun p=>by
  split_ifs with k
  ·exact h2 _ (Φ.map_source k) _ (by rw[Φ.left_inv k];exact p.1.2)
  ·exact p.1.2
 refine⟨fun p=>⟨_,hS p⟩,Ct.subtype_mk (p:=fun y=>y∉S) (continuous_iff_continuousAt.mpr ?_) hS,fun y t=>rfl⟩
 ·rintro⟨y,t⟩
  have c1:Ct fun p:YS S× ℝ=>p.1.1:=by fun_prop
  by_cases k:y.1∈Φ.source
  ·have a1:=h3 _ (Φ.map_source k) (by rw[Φ.left_inv k];exact y.2) t
   have a2:CT (fun p:YS S× ℝ=>(Φ p.1.1,p.2)) (y,t):=(CT.comp (f:=fun p:YS S× ℝ=>p.1.1) (Φ.continuousAt k) c1.continuousAt).prodMk continuousAt_snd
   have a3:CT (fun p:YS S× ℝ=>Φ.symm (h (Φ p.1.1,p.2))) (y,t):=
    CT.comp (f:=fun p:YS S× ℝ=>h (Φ p.1.1,p.2)) (Φ.continuousAt_symm (ht _ (Φ.map_source k) t)) (CT.comp (f:=fun p:YS S× ℝ=>(Φ p.1.1,p.2)) a1 a2)
   refine a3.congr ?_
   filter_upwards [c1.continuousAt (Φ.open_source.mem_nhds k)] with p hp
   exact(if_pos hp).symm
  ·have hc:IsClosed (Φ.symm '' A):=(hA.image_of_continuousOn (Φ.symm.continuousOn.mono hAt)).isClosed
   refine c1.continuousAt.congr ?_
   filter_upwards [c1.continuousAt (hc.isOpen_compl.mem_nhds (fun⟨a,ha,e⟩=>k (e▸Φ.map_target (hAt ha))))] with p hp
   split_ifs with k'
   ·rw[h0 _ (fun k2=>hp ⟨_,k2,Φ.left_inv k'⟩),Φ.left_inv k']
   ·rfl
structure PH (S:Set MM) (η:ℝ) (H:YS S× ℝ->YS S):Prop where
 c:Ct H
 z:∀y,H (y,0)=y
 d:∀y t,dist (H (y,t)).1 y.1<η
 f:∀y t,η<=infDist y.1 S->H (y,t)=y
def PV (S:Set MM) (H:YS S× ℝ->YS S):Prop:=∀x∈S,∀V∈𝓝 x,∃V'∈𝓝 x,∀y,(H (y,1)).1∈V'->y.1∈V
def PK (S K:Set MM):Prop:=∀η>0,∃H,PH S η H∧PV S H∧∀x∈K,x∈S->∃V∈𝓝 x,∀y,(H (y,1)).1∉V
lemma PH.comp {η:ℝ} {H H':YS S× ℝ->YS S} (h:PH S (η/2) H) (h':PH S (η/2) H'):PH S η (fun p=>H' (H p,p.2)) where
 c:=h'.c.comp (h.c.prodMk cs)
 z y:=by simp only[];rw[h.z,h'.z]
 d y t:=(dist_triangle _ (H (y,t)).1 _).trans_lt (by have:=h.d y t;have:=h'.d (H (y,t)) t;simp only[];linarith)
 f y t k:=by
  have:0<=infDist y.1 S:=infDist_nonneg
  have k2:η/2<=infDist y.1 S:=by by_cases e:0<=η<;>linarith
  simp only[];rw[h.f y t k2,h'.f y t k2]
lemma PK.union {K K':Set MM} (h:PK S K) (h':PK S K'):PK S (K∪K'):=fun η hη=>by
 obtain⟨H,a,b,c⟩:=h (η/2) (by positivity)
 obtain⟨H',a',b',c'⟩:=h' (η/2) (by positivity)
 refine⟨_,a.comp a',fun x hx V hV=>?_,fun x hx hS=>?_⟩
 ·obtain⟨V1,h1,h2⟩:=b x hx V hV
  obtain⟨V2,h3,h4⟩:=b' x hx V1 h1
  exact⟨V2,h3,fun y hy=>h2 y (h4 _ hy)⟩
 ·by_cases k:x∈K'
  ·obtain⟨V,h1,h2⟩:=c' x k hS;exact⟨V,h1,fun y=>h2 _⟩
  ·obtain⟨V,h1,h2⟩:=c x (hx.resolve_right k) hS
   obtain⟨V',h3,h4⟩:=b' x hS V h1
   exact⟨V',h3,fun y hy=>h2 y (h4 _ hy)⟩
noncomputable def cl (t:ℝ):ℝ:=max 0 (min 1 t)
lemma cl_c:Ct cl:=by unfold cl;fun_prop
lemma cl_0:cl 0=0:=by simp[cl]
lemma cl_1:cl 1=1:=by simp[cl]
lemma cl_n (t:ℝ):0<=cl t:=le_max_left _ _
lemma cl_l (t:ℝ):cl t<=1:=max_le zero_le_one (ml _ _)
lemma FL.push {s : MM} (hs : s ∈ S) (h : FL S s) : ∃ V ∈ 𝓝 s, PK S V := by
  obtain ⟨Φ, k1, k2, k3⟩ := h
  have ht : (0 : ℂ × ℂ) ∈ Φ.target := k2 ▸ Φ.map_source k1
  obtain ⟨R0, hR0, h1⟩ := Metric.isOpen_iff.mp Φ.open_target _ ht
  set R := R0 / 2 with hR
  have R0' : 0 < R := by positivity
  let B : Set (ℂ × ℂ) := closedBall 0 R ×ˢ closedBall 0 R
  have hB : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have mB : ∀ q : ℂ × ℂ, q ∈ B ↔ ‖q.1‖ ≤ R ∧ ‖q.2‖ ≤ R := fun q => by simp [B, mem_prod]
  have hBt : B ⊆ Φ.target := fun q hq => h1 (by rw [mem_ball_zero_iff, Prod.norm_def]; exact (max_le ((mB q).mp hq).1 ((mB q).mp hq).2).trans_lt (by linarith))
  have sy : ∀ q ∈ Φ.target, Φ.symm q ∈ S ↔ q.1 = 0 := fun q hq => by rw [k3 _ (Φ.map_target hq), Φ.right_inv hq]
  refine ⟨Φ.source ∩ Φ ⁻¹' {q | ‖q.2‖ < R}, (Φ.isOpen_inter_preimage (isOpen_lt (by fun_prop) cK)).mem_nhds ⟨k1, by simp [k2, R0']⟩, fun η hη => ?_⟩
  obtain ⟨δ, hδ, h2⟩ := Metric.uniformContinuousOn_iff.mp (hB.uniformContinuousOn_of_continuous (Φ.symm.continuousOn.mono hBt)) η hη
  obtain ⟨ρ, hρ, ρ1, ρ2⟩ : ∃ ρ > 0, ρ ≤ R ∧ 2 * ρ < δ := ⟨min R (δ / 3), by positivity, ml _ _, by have := mr R (δ / 3); linarith⟩
  let k : ℂ → ℝ := fun u => ρ * max 0 (1 - ‖u‖ / R)
  have kc : Ct k := by simp only [k]; fun_prop
  have k0 : ∀ u, 0 ≤ k u := fun u => by simp only [k]; positivity
  have kl : ∀ u, k u ≤ ρ := fun u => by
    have : max 0 (1 - ‖u‖ / R) ≤ 1 := max_le zero_le_one (by have : 0 ≤ ‖u‖ / R := by positivity
                                                             linarith)
    simp only [k]; nlinarith
  let g : (ℂ × ℂ) × ℝ → ℝ := fun p => max 1 (cl p.2 * k p.1.2 / ‖p.1.1‖)
  let h : (ℂ × ℂ) × ℝ → ℂ × ℂ := fun p => ((g p : ℂ) * p.1.1, p.1.2)
  have g1 : ∀ p, 1 ≤ g p := fun p => le_max_left _ _
  have gn : ∀ p, p.1.1 ≠ 0 → ‖(h p).1‖ = max ‖p.1.1‖ (cl p.2 * k p.1.2) := fun p hp => by
    have := norm_pos_iff.mpr hp
    simp only [h, g, norm_mul, Cx.norm_real]
    rw [Real.norm_of_nonneg (by positivity), max_mul_of_nonneg _ _ this.le, one_mul, div_mul_cancel₀ _ this.ne']
  let A : Set (ℂ × ℂ) := {q | ‖q.2‖ ≤ R ∧ ‖q.1‖ ≤ k q.2}
  have AB : A ⊆ B := fun q hq => (mB q).mpr ⟨hq.2.trans ((kl _).trans ρ1), hq.1⟩
  have a1 : IsClosed {q : ℂ × ℂ | ‖q.2‖ ≤ R} := isClosed_le (by fun_prop) cK
  have a2 : IsClosed {q : ℂ × ℂ | ‖q.1‖ ≤ k q.2} := isClosed_le (by fun_prop) (by fun_prop)
  have hA : IsCompact A := hB.of_isClosed_subset (a1.inter a2) AB
  have q0 : ∀ q ∉ A, ∀ t, h (q, t) = q := fun q hq t => by
    have e : g (q, t) = 1 := by
      refine max_eq_left ?_
      show cl t * k q.2 / ‖q.1‖ ≤ 1
      by_cases e : k q.2 ≤ ‖q.1‖
      · refine div_le_one_of_le₀ ?_ (nN _)
        have := cl_l t; have := cl_n t; have := k0 q.2; nlinarith
      · have : R < ‖q.2‖ := not_le.mp fun k' => hq ⟨k', (not_le.mp e).le⟩
        have : k q.2 = 0 := by
          simp only [k]; rw [max_eq_left, mul_zero]
          rw [sub_nonpos, one_le_div R0']; exact this.le
        rw [this]; simp
    simp only [h, e]; simp
  have hz : ∀ q : ℂ × ℂ, q.1 = 0 → ∀ t, h (q, t) = q := fun q hq t => by simp only [h, hq, mul_zero]; exact pE hq.symm rfl
  have q1 : ∀ q ∈ A, ∀ t, h (q, t) ∈ A := fun q hq t => by
    by_cases e : q.1 = 0
    · rw [hz q e]; exact hq
    · refine ⟨hq.1, ?_⟩
      rw [gn _ e]; refine max_le hq.2 ?_
      have := cl_l t; have := cl_n t; have := k0 q.2
      show cl t * k q.2 ≤ k q.2; nlinarith
  obtain ⟨H, hc, hH⟩ := cpush (S := S) (Φ := Φ) hA (AB.trans hBt) (h := h) q0 q1 (fun q hq t hS => by
      have hq1 : q.1 ≠ 0 := fun e => hS ((sy q hq).mpr e)
      have : h (q, t) ∈ Φ.target := by
        by_cases k' : q ∈ A
        · exact hBt (AB (q1 q k' t))
        · rw [q0 q k']; exact hq
      rw [sy _ this]; exact mul_ne_zero (by exact_mod_cast (zero_lt_one.trans_le (g1 _)).ne') hq1)
    (fun q hq hS t => by
      have hq1 : ‖q.1‖ ≠ 0 := norm_ne_zero_iff.mpr fun e => hS ((sy q hq).mpr e)
      have : CT g (q, t) := by
        refine continuousAt_const.max (CT.div ?_ (by fun_prop) hq1)
        exact (((cl_c.comp cs).mul (kc.comp (by fun_prop : Ct fun p : (ℂ × ℂ) × ℝ => p.1.2)))).continuousAt
      exact ((Cx.continuous_ofReal.continuousAt.comp this).mul (by fun_prop)).prodMk (by fun_prop))
  have mv : ∀ y t, H (y, t) = y ∨ (y.1 ∈ Φ.source ∧ Φ y.1 ∈ A ∧ (H (y, t)).1 = Φ.symm (h (Φ y.1, t))) := fun y t => by
    have e := hH y t
    by_cases a : y.1 ∈ Φ.source
    · rw [if_pos a] at e
      by_cases b : Φ y.1 ∈ A
      · exact Or.inr ⟨a, b, e⟩
      · left; apply St.ext; rw [e, q0 _ b, Φ.left_inv a]
    · left; apply St.ext; rw [e, if_neg a]
  have ds : ∀ q ∈ A, ∀ q' ∈ A, q.2 = q'.2 → dist (Φ.symm q) (Φ.symm q') < η := fun q hq q' hq' e => by
    refine h2 q (AB hq) q' (AB hq') ?_
    rw [Prod.dist_eq, e, dist_self, max_eq_left dist_nonneg]
    have a1 := hq.2.trans (kl _); have a2 := hq'.2.trans (kl _)
    exact (dist_le_norm_add_norm _ _).trans_lt (by linarith)
  refine ⟨H, ⟨hc, fun y => ?_, fun y t => ?_, fun y t hy => ?_⟩, fun x hx V hV => ?_, fun x hx hS => ?_⟩
  · rcases mv y 0 with e | ⟨a, b, e⟩
    · exact e
    · apply St.ext; rw [e]
      have : h (Φ y.1, 0) = Φ y.1 := by simp only [h, g, cl_0]; simp
      rw [this, Φ.left_inv a]
  · rcases mv y t with e | ⟨a, b, e⟩
    · rw [e, dist_self]; exact hη
    · rw [e]; have := ds _ (q1 _ b t) _ b rfl; rwa [Φ.left_inv a] at this
  · rcases mv y t with e | ⟨a, b, e⟩
    · exact e
    · exfalso
      have b' : ((0 : ℂ), (Φ y.1).2) ∈ A := ⟨b.1, by simp [k0]⟩
      have a1 := ds _ b _ b' rfl
      rw [Φ.left_inv a] at a1
      exact absurd ((infDist_le_dist_of_mem ((sy _ (hBt (AB b'))).mpr rfl)).trans_lt a1) (not_lt.mpr hy)
  · have cA : IsClosed (Φ.symm '' A) := (hA.image_of_continuousOn (Φ.symm.continuousOn.mono (AB.trans hBt))).isClosed
    by_cases hxA : x ∈ Φ.symm '' A
    · obtain ⟨a, ha, rfl⟩ := hxA
      have hat := hBt (AB ha)
      have a0 : a.1 = 0 := (sy a hat).mp hx
      obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp ((Φ.continuousAt_symm hat) hV)
      refine ⟨Φ.source ∩ Φ ⁻¹' ball a r, (Φ.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨Φ.map_target hat, by rw [mem_preimage, Φ.right_inv hat]; exact mem_ball_self hr⟩, fun y hy => ?_⟩
      have fin : y.1 ∈ Φ.source → Φ y.1 ∈ ball a r → y.1 ∈ V := fun b1 b2 => by have := hb b2; rwa [mem_preimage, Φ.left_inv b1] at this
      rcases mv y 1 with e | ⟨b, c, e⟩
      · rw [e] at hy; exact fin hy.1 hy.2
      · refine fin b ?_
        have h5 := hy.2
        rw [e, mem_preimage, Φ.right_inv (hBt (AB (q1 _ c 1))), mem_ball, Prod.dist_eq, max_lt_iff, a0, dist_zero_right] at h5
        rw [mem_ball, Prod.dist_eq, max_lt_iff, a0, dist_zero_right]
        refine ⟨lt_of_le_of_lt ?_ h5.1, h5.2⟩
        have hq1 : (Φ y.1).1 ≠ 0 := fun e => y.2 ((k3 _ b).mpr e)
        rw [gn _ hq1]; exact le_max_left _ _
    · refine ⟨V ∩ (Φ.symm '' A)ᶜ, iM hV (cA.isOpen_compl.mem_nhds hxA), fun y hy => ?_⟩
      rcases mv y 1 with e | ⟨b, c, e⟩
      · rw [e] at hy; exact hy.1
      · exact (hy.2 (e ▸ ⟨_, q1 _ c 1, rfl⟩)).elim
  · have hx0 := (k3 x hx.1).mp hS
    refine ⟨Φ.source ∩ Φ ⁻¹' {q | ‖q.1‖ < k q.2}, (Φ.isOpen_inter_preimage (isOpen_lt (by fun_prop) (by fun_prop))).mem_nhds ⟨hx.1, ?_⟩, fun y hy => ?_⟩
    · have : ‖(Φ x).2‖ < R := hx.2
      show ‖(Φ x).1‖ < k _
      rw [hx0, norm_zero]
      have : ‖(Φ x).2‖ / R < 1 := (div_lt_one R0').mpr this
      exact mul_pos hρ (lt_max_of_lt_right (by linarith))
    · have key : ∀ q : ℂ × ℂ, q.1 ≠ 0 → ¬ ‖(h (q, 1)).1‖ < k (h (q, 1)).2 := fun q hq => by
        rw [gn _ hq, cl_1, one_mul]; exact not_lt.mpr (le_max_right _ _)
      rcases mv y 1 with e | ⟨b, c, e⟩
      · rw [e] at hy
        have := hH y 1; rw [if_pos hy.1, e] at this
        have e2 : Φ y.1 = h (Φ y.1, 1) := by
          by_cases b : Φ y.1 ∈ A
          · conv_lhs => rw [this]
            exact Φ.right_inv (hBt (AB (q1 _ b 1)))
          · exact (q0 _ b 1).symm
        have h5 := hy.2; rw [mem_preimage, e2] at h5
        exact key _ (fun e => y.2 ((k3 _ hy.1).mpr e)) h5
      · have h5 := hy.2; rw [e, mem_preimage, Φ.right_inv (hBt (AB (q1 _ c 1)))] at h5
        exact key _ (fun e => y.2 ((k3 _ b).mpr e)) h5
lemma SD.pushO (hS:SD S O Φ) {η:ℝ} (hη:0<η):∃H,PH S η H∧∃V∈𝓝 O,∀y,(H (y,1)).1∉V:=by
 have ht:(0:ℂ× ℂ)∈Φ.target:=hS.zer▸Φ.map_source hS.src
 have s0:Φ.symm 0=O:=by rw[<-hS.zer,Φ.left_inv hS.src]
 obtain⟨δ0,hδ0,h1⟩:=Metric.mem_nhds_iff.mp ((Φ.continuousAt_symm ht) (by rw[s0];exact ball_mem_nhds O (half_pos hη)))
 obtain⟨δ,hδ,d1,d2⟩:∃δ>0,δ<1∧δ<=δ0:=⟨min δ0 (1/2),by positivity,(mr _ _).trans_lt (by norm_num),ml _ _⟩
 let N:ℂ× ℂ->ℝ:=fun q=>‖q.1‖^4+‖q.2‖^5
 have Nc:Ct N:=by simp only[N];fun_prop
 let ρ:=δ^5/2
 have hρ:0<ρ:=by positivity
 let A:Set (ℂ× ℂ):={q | N q<=ρ}
 have Al:∀q∈A,‖q.1‖<δ∧‖q.2‖<δ:=fun q hq=>by
  have a1:‖q.1‖^4+‖q.2‖^5<=δ^5/2:=hq
  have a2:0<=‖q.1‖^4:=by positivity
  have a3:0<=‖q.2‖^5:=by positivity
  have a4:0<δ^5:=by positivity
  have a5:δ^5<=δ^4:=pow_le_pow_of_le_one hδ.le d1.le (by norm_num)
  exact⟨lt_of_pow_lt_pow_left₀ 4 hδ.le (by linarith),lt_of_pow_lt_pow_left₀ 5 hδ.le (by linarith)⟩
 have At:∀q∈A,q∈Φ.target:=fun q hq=>hS.big q.1 q.2 ((Al q hq).1.trans d1) ((Al q hq).2.trans d1)
 have hA:IsCompact A:=by
  refine((isCompact_closedBall (0:ℂ) 1).prod (isCompact_closedBall (0:ℂ) 1)).of_isClosed_subset (isClosed_le Nc cK) fun q hq=>?_
  simp only[mem_prod,mc];exact⟨((Al q hq).1.trans d1).le,((Al q hq).2.trans d1).le⟩
 have Ab:∀q∈A,dist (Φ.symm q) O<η/2:=fun q hq=>h1 (by rw[mem_ball_zero_iff,Prod.norm_def];exact(max_lt (Al q hq).1 (Al q hq).2).trans_le d2)
 let g:(ℂ× ℂ)× ℝ->ℝ:=fun p=>max 1 (cl p.2*ρ/N p.1)
 have g1:∀p,1<=g p:=fun p=>le_max_left _ _
 have gp:∀p,0<g p:=fun p=>zero_lt_one.trans_le (g1 p)
 let h:(ℂ× ℂ)× ℝ->ℂ× ℂ:=fun p=>(((g p^(1/4:ℝ):ℝ):ℂ)*p.1.1,((g p^(1/5:ℝ):ℝ):ℂ)*p.1.2)
 have r4:∀p,(g p^(1/4:ℝ))^4=g p:=fun p=>by rw[<-Real.rpow_natCast,<-Real.rpow_mul (gp p).le];norm_num
 have r5:∀p,(g p^(1/5:ℝ))^5=g p:=fun p=>by rw[<-Real.rpow_natCast,<-Real.rpow_mul (gp p).le];norm_num
 have Np:∀q:ℂ× ℂ,q≠0->0<N q:=fun q hq=>by
  by_contra hc
  have a2:0<=‖q.1‖^4:=by positivity
  have a3:0<=‖q.2‖^5:=by positivity
  have a1:‖q.1‖^4+‖q.2‖^5<=0:=not_lt.mp hc
  exact hq (pE (by simpa using (show ‖q.1‖^4=0 by linarith)) (by simpa using (show ‖q.2‖^5=0 by linarith)))
 have Nh:∀q:ℂ× ℂ,q≠0->∀t,N (h (q,t))=max (N q) (cl t*ρ):=fun q hq t=>by
  have e:N (h (q,t))=g (q,t)*N q:=by
   simp only[N,h,norm_mul,Cx.norm_real,mul_pow]
   rw[Real.norm_of_nonneg (Real.rpow_nonneg (gp _).le _),Real.norm_of_nonneg (Real.rpow_nonneg (gp _).le _),r4,r5];ring
  rw[e];simp only[g];rw[max_mul_of_nonneg _ _ (Np q hq).le,one_mul,div_mul_cancel₀ _ (Np q hq).ne']
 have h00:∀t,h (0,t)=0:=fun t=>by simp only[h];simp
 have hid:∀q t,g (q,t)=1->h (q,t)=q:=fun q t e=>by simp only[h,e];simp
 have q0:∀q∉A,∀t,h (q,t)=q:=fun q hq t=>hid q t (max_eq_left (by
  have a:ρ<N q:=not_le.mp hq
  refine div_le_one_of_le₀ ?_ (hρ.trans a).le
  have:=cl_l t;have:=cl_n t;simp only[];nlinarith))
 have q1:∀q∈A,∀t,h (q,t)∈A:=fun q hq t=>by
  by_cases e:q=0
  ·subst e;rw[h00];exact hq
  ·show N (h (q,t))<=ρ
   rw[Nh q e];have:=cl_l t;have:=cl_n t;exact max_le hq (by nlinarith)
 have ne0:∀q∈Φ.target,Φ.symm q∉S->q≠0:=fun q _ hq e=>hq (by rw[e,s0];exact hS.OS)
 have sy:∀q∈A,Φ.symm q∈S↔q.1^4=q.2^5:=fun q hq=>by
  have:=hS.crv _ (Φ.map_target (At q hq));rw[Φ.right_inv (At q hq)] at this
  exact this ((Al q hq).1.trans d1) ((Al q hq).2.trans d1)
 obtain⟨H,hc,hH⟩:=cpush (S:=S) (Φ:=Φ) hA At (h:=h) q0 q1 (fun q hq t hS'=>by
   by_cases k':q∈A
   ·rw[sy _ (q1 q k' t)];rw[sy q k'] at hS'
    simp only[h,mul_pow,<-Cx.ofReal_pow,r4,r5]
    exact fun e=>hS' (mul_left_cancel₀ (by exact_mod_cast (gp _).ne') e)
   ·rwa[q0 q k'])
  (fun q hq hS' t=>by
   have g2:CT g (q,t):=continuousAt_const.max (CT.div ((cl_c.comp cs).mul cK).continuousAt
    (Nc.comp continuous_fst).continuousAt (Np q (ne0 q hq hS')).ne')
   have rc:∀a:ℝ,CT (fun p=>((g p^a:ℝ):ℂ)) (q,t):=fun a=>
    Cx.continuous_ofReal.continuousAt.comp (g2.rpow_const (Or.inl (gp _).ne'))
   exact((rc _).mul (by fun_prop)).prodMk ((rc _).mul (by fun_prop)))
 have mv:∀y t,H (y,t)=y∨(y.1∈Φ.source∧Φ y.1∈A∧(H (y,t)).1=Φ.symm (h (Φ y.1,t))):=fun y t=>by
  have e:=hH y t
  by_cases a:y.1∈Φ.source
  ·rw[if_pos a] at e
   by_cases b:Φ y.1∈A
   ·exact Or.inr ⟨a,b,e⟩
   ·left;apply St.ext;rw[e,q0 _ b,Φ.left_inv a]
  ·left;apply St.ext;rw[e,if_neg a]
 refine⟨H,⟨hc,fun y=>?_,fun y t=>?_,fun y t hy=>?_⟩,Φ.source∩Φ ⁻¹' {q | N q<ρ},(Φ.isOpen_inter_preimage (isOpen_lt Nc cK)).mem_nhds ⟨hS.src,by simp[hS.zer,N,hρ]⟩,fun y hy=>?_⟩
 ·rcases mv y 0 with e | ⟨a,b,e⟩
  ·exact e
  ·apply St.ext;rw[e,hid _ _ (by simp only[g,cl_0];simp),Φ.left_inv a]
 ·rcases mv y t with e | ⟨a,b,e⟩
  ·rw[e,dist_self];exact hη
  ·have a1:=Ab _ (q1 _ b t);have a2:=Ab _ b
   rw[Φ.left_inv a] at a2
   rw[e];exact(dist_triangle_right _ _ O).trans_lt (by linarith)
 ·rcases mv y t with e | ⟨a,b,e⟩
  ·exact e
  ·have a2:=Ab _ b;rw[Φ.left_inv a] at a2
   exact absurd ((infDist_le_dist_of_mem hS.OS).trans_lt a2) (not_lt.mpr (by linarith))
 ·have key:∀q:ℂ× ℂ,q≠0->¬N (h (q,1))<ρ:=fun q hq=>by rw[Nh q hq,cl_1,one_mul];exact not_lt.mpr (le_max_right _ _)
  have y0:y.1∈Φ.source->Φ y.1≠0:=fun a=>ne0 _ (Φ.map_source a) (by rw[Φ.left_inv a];exact y.2)
  rcases mv y 1 with e | ⟨b,c,e⟩
  ·rw[e] at hy
   have:=hH y 1;rw[if_pos hy.1,e] at this
   have e2:Φ y.1=h (Φ y.1,1):=by
    by_cases b:Φ y.1∈A
    ·conv_lhs=>rw[this]
     exact Φ.right_inv (At _ (q1 _ b 1))
    ·exact(q0 _ b 1).symm
   have h5:=hy.2;rw[mem_preimage,e2] at h5
   exact key _ (y0 hy.1) h5
  ·have h5:=hy.2;rw[e,mem_preimage,Φ.right_inv (At _ (q1 _ c 1))] at h5
   exact key _ (y0 b) h5
def TPush (S:Set MM):Prop:=∀η>0,∃H,PH S η H∧∃ρ0>0,∀y,ρ0<=infDist (H (y,1)).1 S
lemma SD.tpush (hS:SD S O Φ):TPush S:=fun η hη=>by
 obtain⟨H,h1,V,hV,h2⟩:=hS.pushO (half_pos hη)
 have hK:IsCompact (S\interior V):=(hS.clo.sdiff isOpen_interior).isCompact
 have pk:PK S (S\interior V):=hK.induction_on (p:=PK S)
  (fun η hη=>⟨pF,⟨continuous_fst,fun _=>rfl,fun y t=>by simpa using hη,fun _ _ _=>rfl⟩,fun x _ V hV=>⟨V,hV,fun _ h=>h⟩,fun x hx=>hx.elim⟩)
  (fun s t hst ht η hη=>by obtain⟨H,a,b,c⟩:=ht η hη;exact⟨H,a,b,fun x hx=>c x (hst hx)⟩)
  (fun s t hs ht=>hs.union ht)
  (fun x hx=>by
   obtain⟨V',a,b⟩:=(hS.flat x hx.1 (fun e=>hx.2 (e▸mi.mpr hV))).push hx.1
   exact⟨V',mem_nhdsWithin_of_mem_nhds a,b⟩)
 obtain⟨H',h3,h4,h5⟩:=pk (η/2) (half_pos hη)
 refine⟨_,h1.comp h3,?_⟩
 obtain⟨R,hR,h6⟩:=locK (P:=fun W=>∀y:YS S,(H' (H (y,1),1)).1∉W) hS.clo.isCompact fun x hx=>by
  by_cases k:x∈interior V
  ·obtain⟨V',a,b⟩:=h4 x hx V (mi.mp k)
   exact⟨V',a,fun y hy=>h2 y (b _ hy)⟩
  ·obtain⟨V',a,b⟩:=h5 x ⟨hx,k⟩ hx
   exact⟨V',a,fun y=>b _⟩
 refine⟨R,hR,fun y=>(le_infDist hS.ne).mpr fun x hx=>?_⟩
 by_contra hc
 obtain⟨W,a,b⟩:=h6 x hx
 exact a y (b (not_le.mp hc))
lemma TPush.push (hc:IsClosed S) (h:TPush S) (he:LC ε Sᶜ):Push ε S:=fun η hη=>by
 classical
 obtain⟨H,h1,ρ0,h2,h3⟩:=h η hη
 let m:YS S->YS S->Zm 2:=fun a b=>ε a.1 b.1
 have hm:Coc1 m:=fun z=>by
  obtain⟨W,hW,g⟩:=he z.1 z.2
  exact⟨St.val ⁻¹' W,continuous_subtype_val.continuousAt hW,fun p hp q hq r hr=>g p.1 hp q.1 hq r.1 hr⟩
 obtain⟨f,f1,f2⟩:=HL hm h1.c
 have oe:IsOpenEmbedding (St.val:YS S->MM):=hc.isOpen_compl.isOpenEmbedding_subtypeVal
 let h':MM->MM:=fun y=>if hy:y∉S then(H (⟨y,hy⟩,1)).1 else y
 let f':MM->Zm 2:=fun y=>if hy:y∉S then f ⟨y,hy⟩ else 0
 have e1:∀y:YS S,h' y.1=(H (y,1)).1:=fun y=>dif_pos y.2
 have e2:∀y:YS S,f' y.1=f y:=fun y=>dif_pos y.2
 refine⟨h',f',ρ0,h2,fun y hy=>?_,fun y hy=>?_,fun y hy=>?_,fun y hy=>?_,fun y hy=>?_⟩
 ·rw[e1 ⟨y,hy⟩];exact h3 _
 ·refine(oe.continuousAt_iff (x:=⟨y,hy⟩)).mp ?_
  have:h'∘St.val=fun y:YS S=>(H (y,1)).1:=funext e1
  rw[this];have:=h1.c;fun_prop
 ·rw[e1 ⟨y,hy⟩];exact h1.d _ _
 ·have hyS:y∉S:=fun k=>by rw[infDist_zero_of_mem k] at hy;linarith
  rw[e1 ⟨y,hyS⟩,e2 ⟨y,hyS⟩,h1.f ⟨y,hyS⟩ 1 hy]
  exact⟨rfl,f2 _ fun t _=>by rw[h1.f ⟨y,hyS⟩ t hy,h1.f ⟨y,hyS⟩ 0 hy]⟩
 ·obtain⟨U,hU,a⟩:=f1 ⟨y,hy⟩
  refine⟨St.val '' U,oe.image_mem_nhds.mpr hU,?_⟩
  rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
  have:=a p hp q hq
  rw[h1.z,h1.z] at this
  rw[e1,e1,e2,e2,<-this];simp only[m];abel
end Mo397765
namespace Mo397765
open FreeAbelianGroup MO416713.SingChain MO416713.MayerVietoris
open Filter Topology Set Metric
variable{S:Set MM} {F0:S2->MM}
lemma f2_two (x:F2):x+x=0:=by revert x;decide
lemma RET (h1:Ct F0) (h2:Function.Injective F0) (h3:range F0=S) (hS:IsCompact S):∃r:MM->S2,(∀a,r (F0 a)=a)∧
  ∀δ>0,∃R>0,∀p q,infDist p S<R->infDist q S<R->dist p q<R->dist (r p) (r q)<δ:=by
 have hne:S.Nonempty:=⟨F0 soP,h3▸mem_range_self _⟩
 haveI:Nonempty S2:=⟨soP⟩
 have inv:∀a,Function.invFun F0 (F0 a)=a:=Function.leftInverse_invFun h2
 choose n n1 n2 using hS.exists_infDist_eq_dist hne
 refine⟨fun p=>Function.invFun F0 (n p),fun a=>?_,fun δ hδ=>?_⟩
 ·have:=n2 (F0 a)
  rw[infDist_zero_of_mem (h3▸mem_range_self a)] at this
  simp only[];rw[<-dist_eq_zero.mp this.symm,inv]
 ·obtain⟨R,hR,h⟩:=locK hS (P:=fun W=>∀a b,F0 a∈W->F0 b∈W->dist a b<δ) fun s hs=>by
   obtain⟨a,rfl⟩:=h3.symm▸hs
   have hU:=ball_mem_nhds a (half_pos hδ)
   rw[(h1.isClosedEmbedding h2).isInducing.nhds_eq_comap] at hU
   obtain⟨W,hW,hWU⟩:=hU
   exact⟨W,hW,fun x y hx hy=>(dist_triangle_right _ _ a).trans_lt (by have:=mem_ball.mp (hWU hx);have:=mem_ball.mp (hWU hy);linarith)⟩
  refine⟨R/3,by positivity,fun p q hp hq hd=>?_⟩
  rw[n2] at hp hq
  obtain⟨W,hW,hb⟩:=h _ (n1 p)
  have e:∀p,F0 (Function.invFun F0 (n p))=n p:=fun p=>Function.invFun_eq (h3.symm▸n1 p:n p∈range F0)
  refine hW _ _ (by rw[e];exact hb (mem_ball_self hR)) (by
   rw[e];refine hb (mem_ball'.mpr ?_)
   have:=dist_triangle4 (n p) p q (n q);rw[dc (n p) p] at this;linarith)
lemma EPS (h1:Ct F0) (h2:Function.Injective F0) (h3:range F0=S) (hS:IsCompact S) (HP:Push (fun _ _=>0) S)
  (hp : ∃ k0, ∀ k ≥ k0, lift (fun l => al1 (l.map F0)) (cc k) = 0 ∧ lift (fun l => al2 (l.map F0)) (cc k) = 0) :
  ∃ε:MM->MM->Zm 2,LC ε Sᶜ∧¬∃f,LB ε f Sᶜ:=by
 have hne:S.Nonempty:=⟨F0 soP,h3▸mem_range_self _⟩
 have mS:∀a,F0 a∈S:=fun a=>h3▸mem_range_self a
 obtain⟨r,r1,r2⟩:=RET h1 h2 h3 hS
 obtain⟨δ1,hδ1,co⟩:=al_coc
 let w:Ls MM->F2:=fun l=>be1 (l.map fun p=>(r p,soP))
 obtain⟨R,hR,r3⟩:=r2 δ1 hδ1
 have cw:∀l,(∀p∈l,infDist p S<R)->Fn R l->dl w l=0:=fun l a b=>by
  show dl (fun m:Ls MM=>be1 (m.map fun p=>(r p,soP))) l=0
  rw[dl_map];refine(co _ ?_).2.2.1
  intro _ k1 _ k2
  obtain⟨p,hp,rfl⟩:=Lm.mp k1;obtain⟨q,hq,rfl⟩:=Lm.mp k2
  rw[Prod.dist_eq];exact max_lt (r3 p q (a p hp) (a q hq) (b p hp q hq)) (by simpa using hδ1)
 have iw:∀k,lift (fun l=>w (l.map F0)) (cc k)=1:=fun k=>by
  have:=congrArg (Int.castAddHom F2) (cc_u1 k soP)
  rw[<-lift_homf,show(Int.castAddHom F2) 1=1 by simp] at this
  rw[<-this];refine congrArg (fun f=>lift f (cc k)) (funext fun l=>?_)
  simp only[w,be1,LM];congr 3;funext a;simp[r1]
 obtain⟨rT,hrT,hrT1,kT,hT⟩:=TT_loc (R/2) (half_pos hR)
 obtain⟨Nh,δ2,hδ2,hN⟩:=UUsh
 obtain⟨h,fh,ρ0,hρ0,q1,q2,-,q4,-⟩:=HP (R/2) (half_pos hR)
 obtain⟨δ3,hδ3,hF⟩:=UU_far (half_pos hρ0)
 obtain⟨k1,hk1⟩:=hp
 obtain⟨δ,hδ,d1,d2,d3⟩:∃δ>0,δ<=rT∧δ<=δ2∧δ<=δ3:=
  ⟨min (min rT δ2) δ3,by positivity,(ml _ _).trans (ml _ _),(ml _ _).trans (mr _ _),mr _ _⟩
 obtain⟨k2,hk2⟩:=cc_fine (Q:=fun A=>∀p∈A,∀q∈A,dist (F0 p) (F0 q)<δ) (fun A B hAB hB p hp q hq=>hB p (hAB hp) q (hAB hq))
  (fun x=>⟨F0 ⁻¹' ball (F0 x) (δ/2),h1.continuousAt (ball_mem_nhds _ (half_pos hδ)),fun p hp q hq=>
   (dist_triangle_right _ _ (F0 x)).trans_lt (by have:=mem_ball.mp hp;have:=mem_ball.mp hq;linarith)⟩)
 set k:=max k1 k2
 obtain⟨i1,i2⟩:=hk1 k (le_max_left _ _)
 have c0:cc k∈Sup (fun t=>t.length=3∧Fn δ (t.map F0)):=Sup_mono (fun t ht=>⟨ht.1,fun p' k1 q' k2=>by
  obtain⟨-,A,hA,hl⟩:=ht
  obtain⟨p,hp,rfl⟩:=Lm.mp k1;obtain⟨q,hq,rfl⟩:=Lm.mp k2
  exact hA p (hl p hp) q (hl q hq)⟩) (hk2 k (le_max_right _ _)).1
 have cD:=cc_D k
 let m0:Ls MM->F2:=fun s=>lift (fun t=>lift Nh (sh (t.map F0) s)) (cc k)
 let I:Ls MM->F2:=fun s=>lift (fun t=>((lift UU (sh (t.map F0) s):ℤ):F2)) (cc k)
 have eI:∀s,s.length=3->Fn δ2 s->I s=dl m0 s:=fun s hs hf=>by
  show lift _ (cc k)=_
  rw[lift_congr c0 (ψ:=fun t=>((be2 s*al1 (t.map F0)+be1 s*al2 (t.map F0))+dl (fun t'=>lift Nh (sh (t'.map F0) s)) t)+
   lift (fun s'=>lift Nh (sh (t.map F0) s')) (bd s)) (fun t ht=>?_)]
  ·have a1:lift (fun t=>be2 s*al1 (t.map F0)) (cc k)=be2 s*lift (fun t=>al1 (t.map F0)) (cc k):=lift_homf (AM.mulLeft (be2 s)) _ _
   have a2:lift (fun t=>be1 s*al2 (t.map F0)) (cc k)=be1 s*lift (fun t=>al2 (t.map F0)) (cc k):=lift_homf (AM.mulLeft (be1 s)) _ _
   rw[lift_addf,lift_addf,lift_addf,lift_dl,cD,mZ,a1,a2,i1,i2,lift_swap];simp only[mul_zero,add_zero,zero_add];rfl
  ·rw[hN _ s (by simpa using ht.1) hs (ht.2.mono d2) hf,dl_map (fun t'=>lift Nh (sh t' s)) F0 t];unfold dl;ring
 refine⟨fun p q=>m0 [h p,h q],fun y hy=>?_,fun⟨g,hg⟩=>?_⟩
 ·obtain⟨δ',hδ',e1,e2,e3⟩:∃δ'>0,2*δ'<=δ3∧2*δ'<=δ2∧2*δ'<=ρ0:=⟨min (min δ3 δ2) ρ0/2,by positivity,
   by have:=ml (min δ3 δ2) ρ0;have:=ml δ3 δ2;linarith,by have:=ml (min δ3 δ2) ρ0;have:=mr δ3 δ2;linarith,
   by have:=mr (min δ3 δ2) ρ0;linarith⟩
  refine⟨h ⁻¹' ball (h y) δ',q2 y hy (ball_mem_nhds _ hδ'),fun a ha b hb c hc=>?_⟩
  have hs:∀p∈[h a,h b,h c],dist (h y) p<δ':=by
   simp only[Ls.mem_cons,Ls.not_mem_nil,or_false]
   rintro p (rfl | rfl | rfl)
   exacts [mem_ball'.mp ha,mem_ball'.mp hb,mem_ball'.mp hc]
  have hf:∀{d},2*δ'<=d->Fn d [h a,h b,h c]:=fun hd=>Fn_ball hd hs
  have z:I [h a,h b,h c]=0:=lift_zero' c0 fun t ht=>by
   rw[lift_zero' (sh_mem {p:MM× MM | p.1∈t.map F0∧p.2∈[h a,h b,h c]} _ _ _ rfl (fun x hx y hy=>⟨hx,hy⟩)) fun l hl=>?_,Int.cast_zero]
   refine hF l (fun p hp q hq=>?_) ?_
   ·rw[Prod.dist_eq];exact max_lt ((ht.2 _ (hl.1 p hp).1 _ (hl.1 q hq).1).trans_le d3) (hf e1 _ (hl.1 p hp).2 _ (hl.1 q hq).2)
   ·obtain⟨p,hp⟩:=Ls.exists_mem_of_length_pos (l:=l) (by have:=hl.2;simp[ht.1] at this;omega)
    refine⟨p,hp,?_⟩
    obtain⟨u,-,hu⟩:=Lm.mp (hl.1 p hp).1
    have a1:=hs _ (hl.1 p hp).2
    have a2:=dS_lip S (h y) p.2
    have a3:=q1 y hy
    have a4:=infDist_le_dist_of_mem (x:=p.2) (mS u)
    rw[hu,dc] at a4;linarith
  rw[eI _ rfl (hf e2),dl3'] at z
  simp only[];linear_combination z
 ·have hK:IsCompact {p:MM | R/2<=infDist p S}:=(isClosed_le cK (continuous_infDist_pt S)).isCompact
  obtain⟨r0,hr0,a1⟩:=locK hK (P:=fun W=>∀p∈W,∀q∈W,m0 [h p,h q]=g q-g p) fun y hy=>hg y fun hy'=>by
   have:R/2<=infDist y S:=hy
   rw[infDist_zero_of_mem hy'] at this;linarith
  let g0:Ls MM->F2:=fun l=>match l with
   | [p]=>g p
   | _=>0
  let m1:Ls MM->F2:=m0+dl g0
  have z1:∀p q,R/2<=infDist p S->R/2<=infDist q S->dist p q<r0->m1 [p,q]=0:=fun p q hp hq hd=>by
   obtain⟨W,hW,hb⟩:=a1 p hp
   have:m0 [h p,h q]=g q-g p:=hW p (hb (mem_ball_self hr0)) q (hb (mem_ball'.mpr hd))
   rw[(q4 p hp).1,(q4 q hq).1] at this
   have e:dl g0 [p,q]=g q-g p:=by simp[dl_cons,dl_nil,g0]
   show m0 [p,q]+dl g0 [p,q]=0
   rw[this,e];exact f2_two _
  obtain ⟨k4, hk4⟩ := CC_Fn (show 0 < min (min δ2 (R / 2)) r0 by positivity)
  set c:=CC (max kT k4)
  have hC:=(hk4 _ (le_max_right kT k4)).1
  have b1:∀t:Ls S2,t.length=3∧Fn δ (t.map F0)->lift w (TT c (t.map F0))=
    w (t.map F0)+dl (fun t'=>lift w (HH (fun t=>TT c t-of t) id (t'.map F0))) t:=fun t ht=>by
   obtain⟨a,b,d,rfl⟩:=len3 ht.1
   obtain⟨-,x2,x3⟩:=hT _ (le_max_left kT k4) (F0 a) ([a,b,d].map F0) (by simp) (by simp) (fun y hy=>(ht.2 _ (by simp) y hy).trans_le d1)
   have:=congrArg (lift w) x3
   rw[ms,lf,ma,lift_lift,<-lift_dl,lift_zero' x2 (fun l hl=>cw l (fun p hp=>?_) (Fn_ball (x:=F0 a) (by linarith) hl.1)),zero_add] at this
   ·rw[dl_map (fun t'=>lift w (HH (fun t=>TT c t-of t) id t')) F0,<-sub_eq_iff_eq_add'];exact this
   ·have:=infDist_le_dist_of_mem (x:=p) (mS a);have:=hl.1 p hp;rw[dc] at this;linarith
  have b2:lift (fun t=>lift w (TT c (t.map F0))) (cc k)=1:=by rw[lift_congr c0 b1,lift_addf,lift_dl,cD,mZ,add_zero,iw]
  have b3:∀t:Ls S2,t.length=3∧Fn δ (t.map F0)->lift w (TT c (t.map F0))=
    lift (fun s=>((lift UU (sh (t.map F0) (s.take 3)):ℤ):F2)*w (s.drop 2)) c:=fun t ht=>by
   have hl:(t.map F0).length=3:=by simpa using ht.1
   unfold TT;rw[if_neg (by rintro e;rw[e] at hl;simp at hl),lift_lift]
   refine congrArg (fun f=>lift f c) (funext fun s=>?_)
   show lift w ((lift UU (sh (t.map F0) (s.take (5-(t.map F0).length+1))))•of (s.drop (5-(t.map F0).length)))=_
   rw[hl,mz,lf,zsmul_eq_mul]
  rw[lift_congr c0 b3,lift_swap,lift_congr hC (ψ:=dl (cup mF 1 m1 w)) (fun s hs=>?_),lift_dl,CC_D,mZ] at b2
  ·exact absurd b2 (by decide)
  ·have e1:lift (fun t=>((lift UU (sh (t.map F0) (s.take 3)):ℤ):F2)*w (s.drop 2)) (cc k)=I (s.take 3)*w (s.drop 2):=
    lift_homf (AM.mulRight (w (s.drop 2))) (fun t=>((lift UU (sh (t.map F0) (s.take 3)):ℤ):F2)) (cc k)
   have e2:cup mF 1 m1 (dl w) s=0:=by
    show m1 (s.take 2)*dl w (s.drop 1)=0
    by_cases hh:∀p∈s,R/2<=infDist p S
    ·obtain⟨p,q,hpq⟩:=Ls.length_eq_two.mp (show(s.take 2).length=2 by rw[Ls.length_take];omega)
     have hp:p∈s:=Lt (i:=2) (by rw[hpq];simp)
     have hq:q∈s:=Lt (i:=2) (by rw[hpq];simp)
     rw[hpq,z1 p q (hh p hp) (hh q hq) ((hs.2 p hp q hq).trans_le (mr _ _)),zero_mul]
    ·push Not at hh
     obtain⟨q,hq,hq'⟩:=hh
     have hR2:min (min δ2 (R/2)) r0<=R/2:=(ml _ _).trans (mr _ _)
     rw[cw _ (fun p hp=>?_) ((hs.2.mono (hR2.trans (by linarith))).sub fun x hx=>Ld hx),mul_zero]
     have:=dS_lip S p q;have:=(hs.2 p (Ld hp) q hq).trans_le hR2;linarith
   rw[e1,leibniz mF 1 m1 w s (by omega),e2,smul_zero,add_zero]
   show _=dl m1 (s.take 3)*w (s.drop 2)
   rw[eI _ (by rw[Ls.length_take];omega) ((hs.2.mono ((ml _ _).trans (ml _ _))).sub fun x hx=>Lt hx)]
   simp only[m1];rw[dl_add',Pi.add_apply,dl_dl,add_zero]
lemma PAR (F:C(S2,MM)) (h1:Ct F0) (e:∀x:S2,0<=x.1.2->F x=F0 x) (l1:∀x:S2,x.1.2<=0->(F x).1≠soP∧(F x).2≠soP)
  (l2:∀x:S2,x.1.2<=0->(F0 x).1≠soP∧(F0 x).2≠soP) {a:OMA.S_mo_397765.H₂.obj (TopCat.of S2)} (ha:AS.zmultiples a=⊤)
  {b:OMA.S_mo_397765.H₂.obj (TopCat.of MM)} (hb:(OMA.S_mo_397765.H₂.map (TopCat.ofHom F)).hom a=b+b):
  ∃ k0, ∀ k ≥ k0, lift (fun l => al1 (l.map F0)) (cc k) = 0 ∧ lift (fun l => al2 (l.map F0)) (cc k) = 0 := by
 obtain⟨y,w,-,hy⟩:=bridge F ha hb octq octq_cycle
 obtain⟨δ,hδ,co⟩:=al_coc
 obtain⟨j0,hj⟩:=SQ_eventually (Q:=fun A:Set MM=>∀p∈A,∀q∈A,dist p q<δ) (fun A B hAB hB p hp q hq=>hB p (hAB hp) q (hAB hq))
  (fun x=>⟨ball x (δ/2),ball_mem_nhds x (half_pos hδ),fun p hp q hq=>
   (dist_triangle_right _ _ x).trans_lt (by have:=mem_ball.mp hp;have:=mem_ball.mp hq;linarith)⟩) w
 have aux:∀(π:MM->S2) (hπ:Ct π) (ψ:Ls MM->F2) (hψ:ψ=fun l=>(u1 (l.map fun x=>(π x,soP)):F2)),(∀l,Fn δ l->dl ψ l=0)->
   (∀ x : S2, x.1.2 ≤ 0 → π (F x) ≠ soP ∧ π (F0 x) ≠ soP) → ∃ k0, ∀ k ≥ k0, lift (fun l => ψ (l.map F0)) (cc k) = 0 := fun π hπ ψ hψ cψ hx => by
  obtain⟨k0,hk⟩:=cc_fine (Q:=fun A=>∀l:Ls S2,(∀x∈l,x∈A)->ψ (l.map F0)=ψ (l.map F)) (fun A B hAB hB l hl=>hB l fun x hx=>hAB (hl x hx)) fun x=>by
   by_cases h0:0<x.1.2
   ·exact⟨{y:S2 | 0<y.1.2},(isOpen_lt cK (by fun_prop)).mem_nhds h0,fun l hl=>by rw[Lg fun y hy=>e y (hl y hy).le]⟩
   ·obtain⟨n1,n2⟩:=hx x (not_lt.mp h0)
    obtain⟨U,hU,u⟩:=u1_far (p:=(π (F x),soP)) n1
    obtain⟨U',hU',u'⟩:=u1_far (p:=(π (F0 x),soP)) n2
    have c1:Ct fun y=>(π (F y),soP):=by have:=F.continuous;fun_prop
    have c2:Ct fun y=>(π (F0 y),soP):=by fun_prop
    refine⟨_,iM (c1.continuousAt hU) (c2.continuousAt hU'),fun l hl=>?_⟩
    simp only[hψ,LM]
    rw[u',u]
    ·intro q hq;obtain⟨y,hy,rfl⟩:=Lm.mp hq;exact(hl y hy).1
    ·intro q hq;obtain⟨y,hy,rfl⟩:=Lm.mp hq;exact(hl y hy).2
  refine⟨max k0 j0,fun k hk'=>?_⟩
  rw[lift_congr (hk k (le_of_max_le_left hk')).1 (fun l hl=>by obtain⟨-,A,hA,hl⟩:=hl;exact hA l hl),<-lift_map]
  have:map (Ls.map F) (cc k)=vert 2 ((singSd 2 MM)^[k] y)+vert 2 ((singSd 2 MM)^[k] y)+D (vert 3 ((singSd 3 MM)^[k] w)):=by
   unfold cc;rw[<-vert_push,singPush_Sd_iter,hy,<-vert_boundary,boundary_Sd_iter]
   simp only[iter_linear,ma]
  rw[this,ma,ma,f2_two,zero_add,<-lift_dl]
  exact lift_zero' (vert_SQ (hj k (le_of_max_le_right hk'))) fun l hl=>cψ l fun p hp q hq=>by obtain⟨-,A,hA,hl⟩:=hl;exact hA p (hl p hp) q (hl q hq)
 obtain⟨k1,a1⟩:=aux pF continuous_fst al1 rfl (fun l hl=>(co l hl).1) fun x hx=>⟨(l1 x hx).1,(l2 x hx).1⟩
 obtain⟨k2,a2⟩:=aux pd cs al2 rfl (fun l hl=>(co l hl).2.1) fun x hx=>⟨(l1 x hx).2,(l2 x hx).2⟩
 exact⟨max k1 k2,fun k hk=>⟨a1 k (le_of_max_le_left hk),a2 k (le_of_max_le_right hk)⟩⟩
end Mo397765
namespace Mo397765
open Filter Topology Set Metric ComplexConjugate
lemma IFT {E F:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [CompleteSpace E]
  {f:E->F} {a:E} {A:E→L[ℝ] F} (h:HasStrictFDerivAt f A a) (hA:∀v,A v=0->v=0) (hd:Module.finrank ℝ E=Module.finrank ℝ F):
  ∃e:OH E F,a∈e.source∧∀x,e x=f x:=by
 have hi:Function.Injective A.toLinearMap:=(injective_iff_map_eq_zero _).mpr hA
 let B:=(LinearMap.linearEquivOfInjective A.toLinearMap hi hd).toContinuousLinearEquiv
 have hB:(B:E→L[ℝ] F)=A:=ContinuousLinearMap.ext fun v=>rfl
 have h':HasStrictFDerivAt f (B:E→L[ℝ] F) a:=by rw[hB];exact h
 exact⟨h'.toOpenPartialHomeomorph f,h'.mem_toOpenPartialHomeomorph_source,fun x=>rfl⟩
lemma graph_FL {S:Set MM} {s:MM} {Γ:OH MM (ℂ× ℂ)} (h1:s∈Γ.source) (hs:s∈S) {G:ℂ->ℂ} {U:Set ℂ} (hU:IsOpen U) (h2:(Γ s).2∈U)
  (hG:ContinuousOn G U) {V:Set MM} (hV:V∈𝓝 s) (h:∀y∈V,y∈Γ.source->(Γ y).2∈U->(y∈S↔(Γ y).1=G (Γ y).2)):FL S s:=by
 let sh:OH (ℂ× ℂ) (ℂ× ℂ):=
  {toFun:=fun p=>(p.1-G p.2,p.2-(Γ s).2)
   invFun:=fun p=>(p.1+G (p.2+(Γ s).2),p.2+(Γ s).2)
   source:={p | p.2∈U}
   target:={p | p.2+(Γ s).2∈U}
   map_source':=fun p hp=>by simpa using hp
   map_target':=fun p hp=>hp
   left_inv':=fun p _=>by simp
   right_inv':=fun p _=>by simp
   open_source:=hU.preimage cs
   open_target:=hU.preimage (by fun_prop)
   continuousOn_toFun:=(continuousOn_fst.sub (hG.comp continuousOn_snd fun p hp=>hp)).prodMk (by fun_prop)
   continuousOn_invFun:=(continuousOn_fst.add (hG.comp (by fun_prop) fun p hp=>hp)).prodMk (by fun_prop)}
 have hs':=(h s (mn hV) h1 h2).mp hs
 refine⟨((Γ.trans sh).restr (interior V)),?_,?_,fun y hy=>?_⟩
 ·rw[OH.restr_source,interior_interior,OH.trans_source]
  exact⟨⟨h1,h2⟩,mi.mpr hV⟩
 ·show((Γ s).1-G (Γ s).2,(Γ s).2-(Γ s).2)=0
  rw[hs'];simp
 ·rw[OH.restr_source,interior_interior,OH.trans_source] at hy
  rw[h y (iS hy.2) hy.1.1 hy.1.2]
  show _↔(Γ y).1-G (Γ y).2=0
  exact sub_eq_zero.symm
noncomputable def cv:OH (ℂ× ℂ) (ℂ× ℂ) where
 toFun p:=(p.2^5/p.1^4,p.1/p.2)
 invFun p:=(p.1*p.2^5,p.1*p.2^4)
 source:={p | p.1≠0∧p.2≠0}
 target:={p | p.1≠0∧p.2≠0}
 map_source' p hp:=⟨div_ne_zero (pn _ hp.2) (pn _ hp.1),div_ne_zero hp.1 hp.2⟩
 map_target' p hp:=⟨mul_ne_zero hp.1 (pn _ hp.2),mul_ne_zero hp.1 (pn _ hp.2)⟩
 left_inv' p hp:=by
  obtain⟨h1,h2⟩:=hp
  exact pE (by simp only[];field_simp) (by simp only[];field_simp)
 right_inv' p hp:=by
  obtain⟨h1,h2⟩:=hp
  exact pE (by simp only[];field_simp) (by simp only[];field_simp)
 open_source:=(isOpen_ne_fun continuous_fst cK).inter (isOpen_ne_fun cs cK)
 open_target:=(isOpen_ne_fun continuous_fst cK).inter (isOpen_ne_fun cs cK)
 continuousOn_toFun:=((continuousOn_snd.pow 5).div (continuousOn_fst.pow 4) fun p hp=>pn _ hp.1).prodMk (continuousOn_fst.div continuousOn_snd fun p hp=>hp.2)
 continuousOn_invFun:=by fun_prop
lemma RAD {k:ℂ->ℝ} {L:ℂ→L[ℝ] ℝ} {z0:ℂ} (h0:‖z0‖=1) (h:HasStrictFDerivAt k L z0) (hL:L≠0) (h1:∀z,‖z‖=1->k z=2)
  (h2:∀ᶠ z in 𝓝 z0,‖z‖<1->2<k z):L (ci*z0)=0∧L z0≠0∧∀ᶠ z in 𝓝 z0,1<‖z‖->k z<2:=by
 have t1:L (ci*z0)=0:=by
  have hc:HasDerivAt (fun θ:ℝ=>ce (θ*ci)*z0) (ci*z0) 0:=by
   have:HasDerivAt (fun θ:ℝ=>ce (θ*ci)) (ci) 0:=by
    have:=((Cx.ofRealCLM.hasDerivAt (x:=(0:ℝ))).mul_const ci).cexp
    simpa using this
   exact this.mul_const z0
  have h3:HasFDerivAt k L (ce ((0:ℝ)*ci)*z0):=by simpa using h.hasFDerivAt
  have h4:=h3.comp_hasDerivAt (0:ℝ) hc
  have h5:k∘(fun θ:ℝ=>ce (θ*ci)*z0)=fun _=>2:=funext fun θ=>h1 _ (by rw[norm_mul,Cx.norm_exp_ofReal_mul_I,h0,one_mul])
  rw[h5] at h4
  exact h4.unique (hasDerivAt_const _ _)
 have t2:L z0≠0:=fun h3=>hL (ContinuousLinearMap.ext fun v=>by
  have hz:z0*conj z0=1:=by rw[Cx.mul_conj,cN,h0];norm_num
  have:v=(v*conj z0).re•z0+(v*conj z0).im•(ci*z0):=by
   rw[Cx.real_smul,Cx.real_smul]
   linear_combination -v*hz+z0*(Cx.re_add_im (v*conj z0)).symm
  rw[this,ma,map_smul,map_smul,h3,t1];simp)
 have t3:L z0<=0:=by
  have hm:IsLocalMinOn k (closedBall 0 1) z0:=by
   refine eventually_nhdsWithin_iff.mpr (h2.mono fun z hz hz'=>?_)
   rw[h1 z0 h0]
   rcases(mc.mp hz').lt_or_eq with h4 | h4
   ·exact(hz h4).le
   ·exact(h1 z h4).ge
  have:=hm.hasFDerivWithinAt_nonneg h.hasFDerivAt.hasFDerivWithinAt (y:=0-z0) (mem_posTangentConeAt_of_segment_subset
   ((convex_closedBall (0:ℂ) 1).segment_subset (by simp[h0]) (by simp)))
  simp at this;exact this
 refine⟨t1,t2,?_⟩
 have t4:0< -L z0:=by have:=lt_of_le_of_ne t3 t2;linarith
 have hr:CT (fun z:ℂ=>‖z‖⁻¹•z) z0:=by
  refine CT.smul (continuous_norm.continuousAt.inv₀ (by rw[h0];norm_num)) continuousAt_id
 have hr0:‖z0‖⁻¹•z0=z0:=by rw[h0];simp
 have e1:=h.isLittleO.def (show 0< -L z0/4 by linarith)
 have e2:Tendsto (fun z:ℂ=>(z,‖z‖⁻¹•z)) (𝓝 z0) (𝓝 (z0,z0)):=by
  have:=continuousAt_id.prodMk hr;unfold CT at this;simp only[id,hr0] at this;exact this
 have e3:∀ᶠ z in 𝓝 z0,L (‖z‖⁻¹•z)<L z0/2:=by
  have:CT (fun z:ℂ=>L (‖z‖⁻¹•z)) z0:=L.continuous.continuousAt.comp hr
  exact this.eventually_lt continuousAt_const (by simp only[hr0];linarith)
 filter_upwards [e2.eventually e1,e3] with z a1 a2 a3
 have hn:‖z‖≠0:=by linarith
 have b1:‖‖z‖⁻¹•z‖=1:=by rw[norm_smul,norm_inv,norm_norm];field_simp
 have b2:z-‖z‖⁻¹•z=(‖z‖-1)•(‖z‖⁻¹•z):=by rw[sub_smul,smul_smul,mul_inv_cancel₀ hn];simp
 rw[b2,map_smul,norm_smul,b1,h1 _ b1,sM,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (show 0<‖z‖-1 by linarith)] at a1
 have:=(abs_le.mp a1).2
 nlinarith
lemma bd_chart {T0:ℂ} (hT:‖T0‖=1):∃e:OH (ℂ× ℂ) (ℂ× ℂ),(1,T0)∈e.source∧
  ∀p,e p=(p.1,((cQ p.1*(cQ p.2^5+cQ p.2^4):ℝ):ℂ)+(((p.2*conj T0).im:ℝ):ℂ)*ci):=by
 have n1:∀z:ℂ,HasStrictFDerivAt cQ (z.re•Cx.reCLM+z.re•Cx.reCLM+(z.im•Cx.imCLM+z.im•Cx.imCLM)) z:=fun z=>by
  have a:=(Cx.reCLM.hasStrictFDerivAt (x:=z)).mul (Cx.reCLM.hasStrictFDerivAt (x:=z))
  have b:=(Cx.imCLM.hasStrictFDerivAt (x:=z)).mul (Cx.imCLM.hasStrictFDerivAt (x:=z))
  exact(a.add b)
 have hT2:cQ T0=1:=by rw[cN,hT];norm_num
 have f1:HasStrictFDerivAt (pF:ℂ× ℂ->ℂ) (ContinuousLinearMap.fst ℝ ℂ ℂ) (1,T0):=hasStrictFDerivAt_fst
 have f2:HasStrictFDerivAt (pd:ℂ× ℂ->ℂ) (ContinuousLinearMap.snd ℝ ℂ ℂ) (1,T0):=hasStrictFDerivAt_snd
 have g1:=(n1 1).comp (1,T0) f1
 have g2:=(n1 T0).comp (1,T0) f2
 have g3:=g1.mul ((g2.pow 5).add (g2.pow 4))
 have g4:=Cx.ofRealCLM.hasStrictFDerivAt.comp (1,T0) g3
 have g5:=Cx.imCLM.hasStrictFDerivAt.comp (1,T0) (f2.mul_const (conj T0))
 have g6:=(Cx.ofRealCLM.hasStrictFDerivAt.comp (1,T0) g5).mul_const ci
 refine(IFT (f1.prodMk (g4.add g6)) (fun v hv=>?_) rfl).imp fun e h=>⟨h.1,fun p=>by rw[h.2];rfl⟩
 ·have a1:v.1=0:=congrArg pF hv
  have a2:=congrArg pd hv
  have a3:=congrArg Cx.re a2
  have a4:=congrArg Cx.im a2
  simp[a1,hT2] at a3 a4
  have hq:T0.re*T0.re+T0.im*T0.im=1:=by rw[<-Cx.normSq_apply];exact hT2
  have b1:T0.re*v.2.re+T0.im*v.2.im=0:=by linarith
  refine pE a1 (Cx.ext ?_ ?_)
  ·show v.2.re=0
   linear_combination -v.2.re*hq+T0.re*b1-T0.im*a4
  ·show v.2.im=0
   linear_combination -v.2.im*hq+T0.im*b1+T0.re*a4
end Mo397765
namespace Mo397765
open Filter Topology Set Metric ComplexConjugate
open OMA.S_mo_397765 (Space ambient radiusSq ClosedPuncture onTorus Spans Characteristic)
lemma Ph_tgt {a b:ℂ} (ha:‖a‖<2) (hb:‖b‖<2):(a,b)∈Ph.target:=by
 unfold Ph;rw[OH.trans_target];simp[OH.prod_target,hm];exact⟨ha,hb⟩
lemma pw_le {t:ℂ} (h:‖t‖<=1) (n:ℕ):‖t^n‖<=1:=by rw[norm_pow];exact pow_le_one₀ (nN _) h
noncomputable def cn (t:ℂ):MM:=Ph.symm (t^5,t^4)
lemma cn_tg {t:ℂ} (h:‖t‖<=1):(t^5,t^4)∈Ph.target:=Ph_tgt ((pw_le h 5).trans_lt (by norm_num)) ((pw_le h 4).trans_lt (by norm_num))
lemma cn_src {t:ℂ} (h:‖t‖<=1):cn t∈Ph.source:=Ph.map_target (cn_tg h)
lemma cn_ap {t:ℂ} (h:‖t‖<=1):Ph (cn t)=(t^5,t^4):=Ph.right_inv (cn_tg h)
lemma t54 {t s:ℂ} (h5:t^5=s^5) (h4:t^4=s^4):t=s:=by
 by_cases h:t=0
 ·subst h;have:s^4=0:=by rw[<-h4];simp
  exact(pow_eq_zero_iff (by norm_num)).mp this |>.symm
 ·have:t^4*(t-s)=0:=by linear_combination h5-s*h4
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left (pn _ h))
lemma cn_inj {t s:ℂ} (h:‖t‖<=1) (h':‖s‖<=1) (e:cn t=cn s):t=s:=by
 have:=congrArg Ph e;rw[cn_ap h,cn_ap h'] at this
 exact t54 (congrArg pF this) (congrArg pd this)
lemma cn_eq {y:MM} (h:y∈Ph.source) {t:ℂ} (ht:‖t‖<=1) (e:Ph y=(t^5,t^4)):y=cn t:=Ph.injOn h (cn_src ht) (by rw[e,cn_ap ht])
lemma cn_cont:ContinuousOn cn (closedBall 0 1):=Ph.symm.continuousOn.comp (by fun_prop) fun t ht=>cn_tg (mc.mp ht)
lemma cn_ns {t:ℂ} (h:‖t‖<=1):cQ (t^5)+cQ (t^4)<=2:=by
 rw[cN,cN]
 have:=pw_le h 5;have:=pw_le h 4;nlinarith[nN (t^5),nN (t^4)]
noncomputable def tt (D:ℂ->Space) (z:ℂ):ℂ:=(D z).2.1/(D z).1.1
structure DK (D:ℂ->Space) (E:ℂ->MM):Prop where
 am:∀z,‖z‖<=1->ambient (E z)=D z
 sp:Spans 4 5 D
variable{D:ℂ->Space} {E:ℂ->MM}
lemma am_ind:IsInducing ambient:=IsInducing.subtypeVal.prodMap IsInducing.subtypeVal
lemma am_inj {p q:MM} (h:ambient p=ambient q):p=q:=pE (St.ext (congrArg pF h)) (St.ext (congrArg pd h))
lemma DK.ph (h:DK D E) {z:ℂ} (hz:‖z‖<=1):Ph (E z)=(2*(D z).2.1,2*(D z).1.1):=by rw[<-h.am z hz];rfl
lemma DK.src (h:DK D E) {z:ℂ} (hz:‖z‖<=1):E z∈Ph.source↔0<(D z).1.2∧0<(D z).2.2:=by rw[Ph_src,<-h.am z hz];rfl
lemma DK.cd (h:DK D E) {z:ℂ} (hz:‖z‖<=1):ContDiffAt ℝ (⊤:ℕ∞) D z:=(h.sp.2.1 z hz).2.1
lemma DK.cont (h:DK D E):ContinuousOn E (closedBall 0 1):=by
 rw[am_ind.continuousOn_iff]
 exact ContinuousOn.congr (fun z hz=>(h.cd (mc.mp hz)).continuousAt.continuousWithinAt) fun z hz=>h.am z (mc.mp hz)
lemma DK.inj (h:DK D E) {z z':ℂ} (hz:‖z‖<=1) (hz':‖z'‖<=1) (e:E z=E z'):z=z':=
 h.sp.1 (mc.mpr hz) (mc.mpr hz') (by rw[<-h.am z hz,<-h.am z' hz',e])
lemma DK.np (h:DK D E) {z:ℂ} (hz:‖z‖<1) (hs:E z∈Ph.source):2<cQ (Ph (E z)).1+cQ (Ph (E z)).2:=by
 by_contra hc
 have h1:=(h.src hz.le).mp hs
 refine h.sp.2.2.1 z hz ⟨h1.1,h1.2,?_⟩
 rw[h.ph hz.le] at hc;simp only[Cx.normSq_mul,show cQ 2=4 by simp[Cx.normSq_apply];norm_num] at hc
 unfold radiusSq;linarith
lemma DK.tor (h:DK D E) {z t:ℂ} (hz:‖z‖=1) (ht:‖t‖=1) (e:D z=onTorus 4 5 t):E z=cn t∧tt D z=t:=by
 have h0:t≠0:=fun h=>by rw[h] at ht;simp at ht
 have hs:0<√3/2:=by positivity
 constructor
 ·refine cn_eq ((h.src hz.le).mpr (by rw[e];exact⟨hs,hs⟩)) ht.le ?_
  rw[h.ph hz.le,e];unfold onTorus;exact pE (by simp only[];ring) (by simp only[];ring)
 ·unfold tt;rw[e];unfold onTorus;simp only[];field_simp
lemma DK.bd (h:DK D E) {z:ℂ} (hz:‖z‖=1):‖tt D z‖=1∧E z=cn (tt D z)∧D z=onTorus 4 5 (tt D z):=by
 obtain⟨t,ht,e⟩:=h.sp.2.2.2.1▸mem_image_of_mem D (mem_sphere_zero_iff_norm.mpr hz)
 have ht:=mem_sphere_zero_iff_norm.mp ht
 obtain⟨a,b⟩:=h.tor hz ht e.symm
 rw[b];exact⟨ht,a,e.symm⟩
lemma DK.bd' (h:DK D E) {t:ℂ} (ht:‖t‖=1):∃z,‖z‖=1∧E z=cn t∧tt D z=t:=by
 obtain⟨z,hz,e⟩:=h.sp.2.2.2.1.symm▸mem_image_of_mem (onTorus 4 5) (mem_sphere_zero_iff_norm.mpr ht)
 have hz:=mem_sphere_zero_iff_norm.mp hz
 exact⟨z,hz,h.tor hz ht e⟩
lemma DK.mix (h:DK D E) {z t:ℂ} (hz:‖z‖<=1) (ht:‖t‖<=1) (e:E z=cn t):‖z‖=1∧‖t‖=1:=by
 have h1:‖z‖=1:=by
  refine le_antisymm hz (not_lt.mp fun h1=>?_)
  have:=h.np h1 (e▸cn_src ht);rw[e,cn_ap ht] at this
  exact absurd (cn_ns ht) (not_le.mpr this)
 obtain⟨a,b,-⟩:=h.bd h1
 exact⟨h1,by rw[cn_inj ht a.le (e.symm.trans b)];exact a⟩
noncomputable def lb (D:ℂ->Space) (z:ℂ):ℂ:=‖z‖*tt D (z/‖z‖)
lemma nrm1 {z:ℂ} (h:z≠0):‖z/(‖z‖:ℂ)‖=1:=by rw[norm_div,Cx.norm_real,norm_norm,div_self (norm_ne_zero_iff.mpr h)]
lemma DK.lb_n (h:DK D E) (z:ℂ):‖lb D z‖=‖z‖:=by
 by_cases h0:z=0
 ·simp[lb,h0]
 ·unfold lb;rw[norm_mul,(h.bd (nrm1 h0)).1,Cx.norm_real,norm_norm,mul_one]
lemma lb_1 {z:ℂ} (h:‖z‖=1):lb D z=tt D z:=by unfold lb;rw[h];simp
lemma DK.tt_c (h:DK D E) {z:ℂ} (hz:‖z‖=1):CT (tt D) z:=by
 have h1:=(h.cd hz.le).continuousAt
 have h0:tt D z≠0:=fun h0=>by have:=(h.bd hz).1;rw[h0] at this;simp at this
 refine CT.div (continuousAt_snd.fst.comp h1) (continuousAt_fst.fst.comp h1) fun h2=>h0 ?_
 unfold tt;rw[h2,div_zero]
lemma DK.lb_c (h:DK D E):Ct (lb D):=continuous_iff_continuousAt.mpr fun z=>by
 by_cases h0:z=0
 ·subst h0
  have:lb D 0=0:=by simp[lb]
  unfold CT;rw[this,tendsto_zero_iff_norm_tendsto_zero]
  simp only[h.lb_n];exact tendsto_norm_zero
 ·have hc:CT (fun z:ℂ=>(‖z‖:ℂ)) z:=(Cx.continuous_ofReal.comp continuous_norm).continuousAt
  exact hc.mul (CT.comp (f:=fun z:ℂ=>z/‖z‖) (h.tt_c (nrm1 h0)) (continuousAt_id.div hc (by simpa using h0)))
open Classical in
noncomputable def FF0 (D:ℂ->Space) (E:ℂ->MM) (p:S2):MM:=if 0<=p.1.2 then E p.1.1 else cn (lb D p.1.1)
lemma S2_n (p:S2):‖p.1.1‖^2=1-p.1.2^2:=by have:=p.2;rw[cN] at this;linarith
lemma S2_le (p:S2):‖p.1.1‖<=1:=by have:=S2_n p;nlinarith[nN p.1.1,sq_nonneg p.1.2]
lemma FF0_up {p:S2} (h:0<=p.1.2):FF0 D E p=E p.1.1:=if_pos h
lemma DK.dn (h:DK D E) {p:S2} (hp:p.1.2<=0):FF0 D E p=cn (lb D p.1.1):=by
 rcases hp.lt_or_eq with h1 | h1
 ·exact if_neg (not_le.mpr h1)
 ·have:‖p.1.1‖=1:=by have:=S2_n p;rw[h1] at this;nlinarith[nN p.1.1]
  rw[FF0_up h1.ge,lb_1 this];exact(h.bd this).2.1
lemma DK.F_c (h:DK D E):Ct (FF0 D E):=by
 have h1:ContinuousOn (FF0 D E) {p:S2 | 0<=p.1.2}:=ContinuousOn.congr (h.cont.comp (f:=fun p:S2=>p.1.1) (by fun_prop) fun p _=>mc.mpr (S2_le p)) fun p hp=>FF0_up hp
 have h2:ContinuousOn (FF0 D E) {p:S2 | p.1.2<=0}:=ContinuousOn.congr (cn_cont.comp (f:=fun p:S2=>lb D p.1.1) (h.lb_c.comp (by fun_prop)).continuousOn
  fun p _=>mc.mpr (by rw[h.lb_n];exact S2_le p)) fun p hp=>h.dn hp
 have h3:=h1.union_of_isClosed h2 (isClosed_le cK (by fun_prop)) (isClosed_le (by fun_prop) cK)
 rw[show{p:S2 | 0<=p.1.2}∪{p:S2 | p.1.2<=0}=univ from eq_univ_of_forall fun p:S2=>le_total 0 p.1.2] at h3
 exact continuousOn_univ.mp h3
lemma DK.F_i (h:DK D E):Function.Injective (FF0 D E):=by
 have key:∀p q:S2,0<=p.1.2->q.1.2<0->FF0 D E p≠FF0 D E q:=fun p q hp hq e=>by
  rw[FF0_up hp,h.dn hq.le] at e
  have:=(h.mix (S2_le p) (by rw[h.lb_n];exact S2_le q) e).2
  rw[h.lb_n] at this;have:=S2_n q;nlinarith
 have pe:∀p q:S2,p.1.1=q.1.1->0<=p.1.2*q.1.2->p=q:=fun p q e hs=>by
  have h1:=S2_n p;have h2:=S2_n q;rw[e] at h1
  refine St.ext (pE e ?_)
  have h3:(p.1.2-q.1.2)*(p.1.2+q.1.2)=0:=by nlinarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  ·linarith
  ·have:p.1.2=-q.1.2:=by linarith
   rw[this] at hs ⊢;have:q.1.2=0:=by nlinarith
   rw[this,neg_zero]
 intro p q e
 rcases le_or_gt 0 p.1.2 with hp | hp<;>rcases le_or_gt 0 q.1.2 with hq | hq
 ·exact pe p q (h.inj (S2_le p) (S2_le q) (by rwa[FF0_up hp,FF0_up hq] at e)) (mul_nonneg hp hq)
 ·exact(key p q hp hq e).elim
 ·exact(key q p hq hp e.symm).elim
 ·rw[h.dn hp.le,h.dn hq.le] at e
  have e:=cn_inj (by rw[h.lb_n];exact S2_le p) (by rw[h.lb_n];exact S2_le q) e
  have hn:‖p.1.1‖=‖q.1.1‖:=by rw[<-h.lb_n,e,h.lb_n]
  refine pe p q ?_ (mul_nonneg_of_nonpos_of_nonpos hp.le hq.le)
  by_cases h0:p.1.1=0
  ·rw[h0,norm_zero] at hn;rw[h0,norm_eq_zero.mp hn.symm]
  ·have h0':q.1.1≠0:=fun h'=>h0 (by rw[h',norm_zero] at hn;exact norm_eq_zero.mp hn)
   have hc:(‖q.1.1‖:ℂ)≠0:=by simpa using h0'
   unfold lb at e;rw[hn] at e
   have e:=mul_left_cancel₀ hc e
   have a:=h.bd (nrm1 h0);have b:=h.bd (nrm1 h0');rw[hn] at a
   have:=h.inj (z:=p.1.1/(‖q.1.1‖:ℂ)) (by rw[<-hn];exact(nrm1 h0).le) (nrm1 h0').le (by rw[a.2.1,e,<-b.2.1])
   exact(div_left_inj' hc).mp this
lemma mk2 {z:ℂ} (hz:‖z‖<=1) {σ:ℝ} (hσ:σ^2=1):cQ z+(σ*√(1-‖z‖^2))^2=1:=by
 rw[mul_pow,hσ,Real.sq_sqrt (by nlinarith[nN z]),cN];ring
lemma DK.up (h:DK D E) {z:ℂ} (hz:‖z‖<=1):∃a:S2,a.1.1=z∧FF0 D E a=E z∧(‖z‖<1->0<a.1.2):=
 ⟨⟨(z,1*√(1-‖z‖^2)),mk2 hz (by norm_num)⟩,rfl,FF0_up (by simp only[];positivity),fun h1=>by
  simp only[one_mul];exact Real.sqrt_pos.mpr (by nlinarith[nN z])⟩
lemma F_soP:FF0 D E soP=cn 0:=by
 have:FF0 D E soP=cn (lb D 0):=if_neg (by simp[soP])
 rw[this];simp[lb]
lemma DK.mem (h:DK D E) (y:MM):y∈range (FF0 D E)↔(∃z,‖z‖<=1∧E z=y)∨∃t,‖t‖<=1∧cn t=y:=by
 constructor
 ·rintro⟨p,rfl⟩
  rcases le_total 0 p.1.2 with hp | hp
  ·exact Or.inl ⟨_,S2_le p,(FF0_up hp).symm⟩
  ·exact Or.inr ⟨_,by rw[h.lb_n];exact S2_le p,(h.dn hp).symm⟩
 ·rintro(⟨z,hz,rfl⟩ | ⟨t,ht,rfl⟩)
  ·obtain⟨a,-,b,-⟩:=h.up hz;exact⟨a,b⟩
  ·by_cases h0:t=0
   ·exact⟨soP,by rw[h0,F_soP]⟩
   ·obtain⟨u,hu,-,e⟩:=h.bd' (nrm1 h0)
    have hc:(‖t‖:ℂ)≠0:=by simpa using h0
    have hn:‖(‖t‖:ℂ)*u‖=‖t‖:=by rw[norm_mul,hu,Cx.norm_real,norm_norm,mul_one]
    refine⟨⟨(‖t‖*u,(-1)*√(1-‖(‖t‖:ℂ)*u‖^2)),mk2 (by rw[hn];exact ht) (by norm_num)⟩,?_⟩
    rw[h.dn (by simp only[];have:=Real.sqrt_nonneg (1-‖(‖t‖:ℂ)*u‖^2);linarith)]
    congr 1;simp only[lb];rw[hn,mul_div_cancel_left₀ _ hc,e];field_simp
lemma DK.crv (h:DK D E) (y:MM) (hy:y∈Ph.source) (h1:‖(Ph y).1‖<1) (h2:‖(Ph y).2‖<1):y∈range (FF0 D E)↔(Ph y).1^4=(Ph y).2^5:=by
 rw[h.mem];constructor
 ·have k:∀t,‖t‖<=1->cn t=y->(Ph y).1^4=(Ph y).2^5:=fun t ht e=>by rw[<-e,cn_ap ht];simp only[];ring
  rintro(⟨z,hz,e⟩ | ⟨t,ht,e⟩)
  ·rcases hz.lt_or_eq with h3 | h3
   ·have:=h.np h3 (e▸hy)
    rw[e,cN,cN] at this
    nlinarith[nN (Ph y).1,nN (Ph y).2]
   ·exact k _ (h.bd h3).1.le ((h.bd h3).2.1.symm.trans e)
  ·exact k t ht e
 ·intro e
  right
  by_cases h0:(Ph y).2=0
  ·refine⟨0,by simp,(cn_eq hy (by simp) (pE ?_ ?_)).symm⟩
   ·rw[h0] at e;simpa using e
   ·simpa using h0
  ·have h3:(Ph y).1≠0:=fun h3=>h0 (by rw[h3] at e;simpa using e.symm)
   have e4:((Ph y).1/(Ph y).2)^4=(Ph y).2:=by rw[div_pow,e];field_simp
   have e5:((Ph y).1/(Ph y).2)^5=(Ph y).1:=by rw[pow_succ,e4];field_simp
   have hn:‖(Ph y).1/(Ph y).2‖<=1:=by
    by_contra hc
    have:1<‖((Ph y).1/(Ph y).2)^4‖:=by rw[norm_pow];exact one_lt_pow₀ (not_le.mp hc) (by norm_num)
    rw[e4] at this;linarith
   exact⟨_,hn,(cn_eq hy hn (pE e5.symm e4.symm)).symm⟩
lemma DK.near (h:DK D E) (a:S2) {N:Set S2} (hN:N∈𝓝 a):∃V∈𝓝 (FF0 D E a),∀b,FF0 D E b∈V->b∈N:=by
 rw[(h.F_c.isClosedEmbedding h.F_i).isInducing.nhds_eq_comap] at hN
 obtain⟨V,hV,hVN⟩:=hN
 exact⟨V,hV,fun b hb=>hVN hb⟩
lemma cv_ap (p:ℂ× ℂ):cv p=(p.2^5/p.1^4,p.1/p.2):=rfl
lemma DK.FLa (h:DK D E) {t:ℂ} (h0:t≠0) (h1:‖t‖<1):FL (range (FF0 D E)) (cn t):=by
 have l:∀n:ℕ,n≠0->‖t^n‖<1:=fun n hn=>by rw[norm_pow];exact pow_lt_one₀ (nN _) h1 hn
 have hc:=Ph.continuousAt (cn_src h1.le)
 have hs:cn t∈(Ph.trans cv).source:=by
  rw[OH.trans_source];refine⟨cn_src h1.le,?_⟩
  show(Ph (cn t)).1≠0∧(Ph (cn t)).2≠0
  rw[cn_ap h1.le];exact⟨pn _ h0,pn _ h0⟩
 refine graph_FL (Γ:=Ph.trans cv) hs ((h.mem _).mpr (Or.inr ⟨t,h1.le,rfl⟩)) (G:=fun _=>1) isOpen_univ (mem_univ _) continuousOn_const
  (V:={y | ‖(Ph y).1‖<1∧‖(Ph y).2‖<1}) ?_ fun y hy hy' _=>?_
 ·refine(hc.fst.norm.eventually_lt continuousAt_const ?_).and (hc.snd.norm.eventually_lt continuousAt_const ?_)
  ·rw[cn_ap h1.le];exact l 5 (by norm_num)
  ·rw[cn_ap h1.le];exact l 4 (by norm_num)
 ·rw[OH.trans_source] at hy'
  have hx:(Ph y).1≠0:=hy'.2.1
  rw[h.crv y hy'.1 hy.1 hy.2]
  show _↔(Ph y).2^5/(Ph y).1^4=1
  rw[div_eq_one_iff_eq (pn _ hx)];exact eq_comm
end Mo397765
namespace Mo397765
open Filter Topology Set Metric ComplexConjugate
open OMA.S_mo_397765 (Space ambient radiusSq ClosedPuncture onTorus Spans Characteristic)
variable{D:ℂ->Space} {E:ℂ->MM}
lemma nsq_c:ContDiff ℝ (⊤:ℕ∞) (fun z:ℂ=>cQ z):=by
 simp only[Cx.normSq_apply]
 exact(Cx.reCLM.contDiff.mul Cx.reCLM.contDiff).add (Cx.imCLM.contDiff.mul Cx.imCLM.contDiff)
lemma cdiv {f g:ℂ->ℂ} {z:ℂ} (hf:ContDiffAt ℝ (⊤:ℕ∞) f z) (hg:ContDiffAt ℝ (⊤:ℕ∞) g z) (h0:g z≠0):ContDiffAt ℝ (⊤:ℕ∞) (fun x=>f x/g x) z:=by
 simp only[div_eq_mul_inv];exact hf.mul (hg.inv h0)
lemma cof {f:ℂ->ℝ} {z:ℂ} (hf:ContDiffAt ℝ (⊤:ℕ∞) f z):ContDiffAt ℝ (⊤:ℕ∞) (fun x=>(f x:ℂ)) z:=Cx.ofRealCLM.contDiff.contDiffAt.comp z hf
lemma ist_d (σ:ℝ) (hσ:σ^2=1) (u:ℂ):DifferentiableAt ℝ (fun u=>(ist σ hσ u).1) u:=by
 have h1:1+cQ u≠0:=by have:=Cx.normSq_nonneg u;positivity
 have h2:DifferentiableAt ℝ (fun z:ℂ=>cQ z) u:=(nsq_c.differentiable (by simp)) u
 have h5:DifferentiableAt ℝ (fun u:ℂ=>1+cQ u) u:=DifferentiableAt.fun_add (differentiableAt_const (1:ℝ)) h2
 have h3:DifferentiableAt ℝ (fun u:ℂ=>2/(1+cQ u)) u:=by fun_prop (disch:=assumption)
 have h4:DifferentiableAt ℝ (fun u:ℂ=>σ*((1-cQ u)/(1+cQ u))) u:=by fun_prop (disch:=assumption)
 exact((Cx.ofRealCLM.differentiableAt.comp u h3).mul differentiableAt_id).prodMk h4
lemma DK.FLb (h:DK D E) {z0:ℂ} (h0:‖z0‖<1):FL (range (FF0 D E)) (E z0):=by
 obtain⟨σ1,i1,m1⟩:=st_mem (E z0).1
 obtain⟨σ2,i2,m2⟩:=st_mem (E z0).2
 let e:OH MM (ℂ× ℂ):=(st σ1 i1).prod (st σ2 i2)
 let P:ℂ->ℂ× ℂ:=fun z=>((D z).1.1/((1+σ1*(D z).1.2:ℝ):ℂ),(D z).2.1/((1+σ2*(D z).2.2:ℝ):ℂ))
 have eP:∀z,‖z‖<=1->e (E z)=P z:=fun z hz=>by simp only[P];rw[<-h.am z hz];rfl
 have he:E z0∈e.source:=⟨m1,m2⟩
 have bn:ball (0:ℂ) 1∈𝓝 z0:=isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr h0)
 have cE:CT E z0:=h.cont.continuousAt (mem_of_superset bn ball_subset_closedBall)
 have n1:1+σ1*(D z0).1.2≠0:=by rw[<-h.am z0 h0.le];exact m1
 have n2:1+σ2*(D z0).2.2≠0:=by rw[<-h.am z0 h0.le];exact m2
 have cd:=h.cd h0.le
 have cP:ContDiffAt ℝ (⊤:ℕ∞) P z0:=(cdiv cd.fst.fst (cof (contDiffAt_const.add (contDiffAt_const.mul cd.fst.snd))) (by exact_mod_cast n1)).prodMk
  (cdiv cd.snd.fst (cof (contDiffAt_const.add (contDiffAt_const.mul cd.snd.snd))) (by exact_mod_cast n2))
 have hP:HasStrictFDerivAt P (fderiv ℝ P z0) z0:=cP.hasStrictFDerivAt (by simp)
 let J:ℂ× ℂ->Space:=fun q=>((ist σ1 i1 q.1).1,(ist σ2 i2 q.2).1)
 have g1:D=ᶠ[𝓝 z0] fun z=>J (P z):=by
  filter_upwards [bn,cE (e.open_source.mem_nhds he)] with z hz hz'
  have hz:=(mem_ball_zero_iff.mp hz).le
  rw[<-h.am z hz,<-eP z hz]
  show _=ambient (e.symm (e (E z)))
  rw[e.left_inv hz']
 have hJ:DifferentiableAt ℝ J (P z0):=(DifferentiableAt.comp (P z0) (f:=pF) (g:=fun u=>(ist σ1 i1 u).1) (ist_d σ1 i1 _) differentiableAt_fst).prodMk (DifferentiableAt.comp (P z0) (f:=pd) (g:=fun u=>(ist σ2 i2 u).1) (ist_d σ2 i2 _) differentiableAt_snd)
 have hD:HasFDerivAt D ((fderiv ℝ J (P z0)).comp (fderiv ℝ P z0)) z0:=(hJ.hasFDerivAt.comp z0 hP.hasFDerivAt).congr_of_eventuallyEq g1
 have hi:∀v,fderiv ℝ P z0 v=0->v=0:=fun v hv=>(h.sp.2.1 z0 h0.le).2.2 (by rw[hD.fderiv,mZ,ContinuousLinearMap.comp_apply,hv,mZ])
 generalize fderiv ℝ P z0=A at hP hi
 obtain⟨W,hW⟩:=(LinearMap.range A.toLinearMap).exists_isCompl
 have fr:Module.finrank ℝ ℂ=Module.finrank ℝ W:=by
  have a1:=Submodule.finrank_add_eq_of_isCompl hW
  rw[LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).mpr hi),Module.finrank_prod] at a1;omega
 let ℓ:ℂ≃ₗ[ℝ] W:=LinearEquiv.ofFinrankEq ℂ W fr
 let Q:ℂ→L[ℝ] ℂ× ℂ:=LinearMap.toContinuousLinearMap (W.subtype∘ₗℓ.toLinearMap)
 have hΨ:HasStrictFDerivAt (fun p:ℂ× ℂ=>Q p.1+P p.2) (Q.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)+A.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)) (0,z0):=
  (Q.hasStrictFDerivAt.comp (0,z0) hasStrictFDerivAt_fst).add (HasStrictFDerivAt.comp (0,z0) hP hasStrictFDerivAt_snd)
 obtain⟨Θ,t1,t2⟩:=IFT hΨ (by
  intro v hv
  have hv:Q v.1+A v.2=0:=hv
  have a1:Q v.1=0:=Submodule.disjoint_def.mp hW.disjoint _ ⟨-v.2,by show A (-v.2)=Q v.1;rw[map_neg];exact(eq_neg_of_add_eq_zero_left hv).symm⟩ (ℓ v.1).2
  have a2:ℓ v.1=0:=St.ext a1
  rw[a1,zero_add] at hv
  exact pE (ℓ.map_eq_zero_iff.mp a2) (hi _ hv)) rfl
 have tP:∀z,Θ (0,z)=P z:=fun z=>by rw[t2];simp
 let Γ:=e.trans Θ.symm
 have ΓE:∀z,‖z‖<=1->((0:ℂ),z)∈Θ.source->Γ (E z)=(0,z):=fun z hz hz'=>by
  show Θ.symm (e (E z))=_
  rw[eP z hz,<-tP,Θ.left_inv hz']
 have hs:E z0∈Γ.source:=by
  rw[OH.trans_source];refine⟨he,?_⟩
  show e (E z0)∈Θ.target
  rw[eP z0 h0.le,<-tP];exact Θ.map_source t1
 have hN:{z:ℂ | ‖z‖<1∧E z∈e.source∧((0:ℂ),z)∈Θ.source}∈𝓝 z0:=by
  have c1:CT (fun z:ℂ=>((0:ℂ),z)) z0:=by fun_prop
  filter_upwards [bn,cE (e.open_source.mem_nhds he),c1 (Θ.open_source.mem_nhds t1)] with z a b c
  exact⟨mem_ball_zero_iff.mp a,b,c⟩
 obtain⟨a,a1,a2,a3⟩:=h.up h0.le
 obtain⟨V,hV,hVb⟩:=h.near a (N:={b | 0<b.1.2∧‖b.1.1‖<1∧E b.1.1∈e.source∧((0:ℂ),b.1.1)∈Θ.source}) (by
  have c1:CT (fun b:S2=>b.1.1) a:=by fun_prop
  have c2:IsOpen {b:S2 | 0<b.1.2}:=isOpen_lt cK (by fun_prop)
  exact iM (c2.mem_nhds (a3 h0)) (c1 (by show _∈𝓝 a.1.1;rw[a1];exact hN)))
 rw[a2] at hV
 have hV2:{y | (Γ y).2∈{z:ℂ | ‖z‖<1∧E z∈e.source∧((0:ℂ),z)∈Θ.source}}∈𝓝 (E z0):=
  (Γ.continuousAt hs).snd (by show _∈𝓝 (Γ (E z0)).2;rw[ΓE z0 h0.le t1];exact hN)
 refine graph_FL hs ((h.mem _).mpr (Or.inl ⟨z0,h0.le,rfl⟩)) (G:=fun _=>0) isOpen_univ trivial continuousOn_const (iM hV hV2) fun y hy hy' _=>⟨?_,fun e0=>?_⟩
 ·rintro⟨b,rfl⟩
  obtain⟨b1,b2,-,b3⟩:=hVb b hy.1
  rw[FF0_up b1.le,ΓE _ b2.le b3]
 ·have hz:=hy.2
  have e1:Γ y=(0,(Γ y).2):=pE e0 rfl
  rw[OH.trans_source] at hy'
  have e2:e y=Θ (Γ y):=(Θ.right_inv hy'.2).symm
  rw[e1,tP,<-eP _ hz.1.le] at e2
  rw[e.injOn hy'.1 hz.2.1 e2]
  exact(h.mem _).mpr (Or.inl ⟨_,hz.1.le,rfl⟩)
lemma cir (z0:ℂ):HasDerivAt (fun θ:ℝ=>ce (θ*ci)*z0) (ci*z0) 0:=by
 have:HasDerivAt (fun θ:ℝ=>ce (θ*ci)) (ci) 0:=by
  have:=((Cx.ofRealCLM.hasDerivAt (x:=(0:ℝ))).mul_const ci).cexp
  simpa using this
 exact this.mul_const z0
lemma DK.nn1 (h:DK D E) {z0:ℂ} (hz0:‖z0‖=1) {N:ℂ→L[ℝ] ℂ} (hN:HasFDerivAt (tt D) N z0):(N (ci*z0)*conj (tt D z0)).im≠0:=by
 intro h1
 have g0:ce ((0:ℝ)*ci)*z0=z0:=by simp
 have gn:∀θ:ℝ,‖ce (θ*ci)*z0‖=1:=fun θ=>by rw[norm_mul,Cx.norm_exp_ofReal_mul_I,hz0,one_mul]
 have d1:HasDerivAt (tt D∘fun θ:ℝ=>ce (θ*ci)*z0) (N (ci*z0)) 0:=HasFDerivAt.comp_hasDerivAt (0:ℝ) (by rw[g0];exact hN) (cir z0)
 have d2:HasDerivAt (D∘fun θ:ℝ=>ce (θ*ci)*z0) (fderiv ℝ D z0 (ci*z0)) 0:=
  HasFDerivAt.comp_hasDerivAt (0:ℝ) (by rw[g0];exact((h.cd hz0.le).differentiableAt (by simp)).hasFDerivAt) (cir z0)
 set n:=N (ci*z0)
 have hT:=(h.bd hz0).1
 set T0:=tt D z0 with eT
 have hT2:T0.re*T0.re+T0.im*T0.im=1:=by rw[<-Cx.normSq_apply,cN,hT];norm_num
 have r1:=Cx.reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) d1
 have r2:=Cx.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) d1
 have d3:=(r1.mul r1).add (r2.mul r2)
 have e3:((⇑Cx.reCLM∘(tt D∘fun θ:ℝ=>ce (θ*ci)*z0))*(⇑Cx.reCLM∘(tt D∘fun θ:ℝ=>ce (θ*ci)*z0))+
   (⇑Cx.imCLM∘(tt D∘fun θ:ℝ=>ce (θ*ci)*z0))*(⇑Cx.imCLM∘(tt D∘fun θ:ℝ=>ce (θ*ci)*z0)):ℝ->ℝ)=fun _=>1:=funext fun θ=>by
  have:=(h.bd (gn θ)).1
  show(tt D _).re*(tt D _).re+(tt D _).im*(tt D _).im=1
  rw[<-Cx.normSq_apply,cN,this];norm_num
 have d4:=(e3▸d3).unique (hasDerivAt_const (0:ℝ) (1:ℝ))
 simp only[Function.comp,g0,Cx.reCLM_apply,Cx.imCLM_apply,<-eT] at d4
 simp only[Cx.mul_im,Cx.conj_re,Cx.conj_im] at h1
 have b1:T0.re*n.re+T0.im*n.im=0:=by linarith
 have hn:n=0:=Cx.ext (by
   show n.re=0;linear_combination -n.re*hT2+T0.re*b1-T0.im*h1) (by
   show n.im=0;linear_combination -n.im*hT2+T0.im*b1+T0.re*h1)
 have dT:DifferentiableAt ℝ (onTorus 4 5) T0:=by unfold onTorus;fun_prop
 have d5:HasDerivAt (onTorus 4 5∘(tt D∘fun θ:ℝ=>ce (θ*ci)*z0)) (fderiv ℝ (onTorus 4 5) T0 n) 0:=
  HasFDerivAt.comp_hasDerivAt (0:ℝ) (by simp only[Function.comp,g0];exact dT.hasFDerivAt) d1
 have e5:D∘(fun θ:ℝ=>ce (θ*ci)*z0)=onTorus 4 5∘(tt D∘fun θ:ℝ=>ce (θ*ci)*z0):=funext fun θ=>(h.bd (gn θ)).2.2
 rw[e5] at d2
 have d6:=d2.unique d5
 rw[hn,mZ] at d6
 have:=(h.sp.2.1 z0 hz0.le).2.2 (d6.trans (mZ _).symm)
 rcases mul_eq_zero.mp this with h2 | h2
 ·exact Cx.I_ne_zero h2
 ·rw[h2] at hz0;simp at hz0
lemma DK.FLc (h:DK D E) {z0:ℂ} (hz0:‖z0‖=1):FL (range (FF0 D E)) (E z0):=by
 obtain⟨hT,e1,e2⟩:=h.bd hz0
 have nn2:=fun N=>h.nn1 (N:=N) hz0
 set T0:=tt D z0 with eT
 have hTz:T0≠0:=fun h=>by rw[h] at hT;simp at hT
 obtain⟨e,he,ea⟩:=bd_chart hT
 let Γ:=(Ph.trans cv).trans e
 have Γs:∀y,y∈Γ.source↔(y∈Ph.source∧(Ph y).1≠0∧(Ph y).2≠0)∧cv (Ph y)∈e.source:=fun y=>by
  simp only[Γ,OH.trans_source];rfl
 have Γa:∀y,(Γ y).1=(Ph y).2^5/(Ph y).1^4:=fun y=>congrArg pF (ea (cv (Ph y)))
 have Γ2:∀y∈Γ.source,(Γ y).2.re=cQ (Ph y).1+cQ (Ph y).2∧(Γ y).2.im=((Ph y).1/(Ph y).2*conj T0).im:=fun y hy=>by
  have hy:=((Γs y).mp hy).1.2
  have h2:(Γ y).2=_:=congrArg pd (ea (cv (Ph y)))
  rw[h2,cv_ap];simp only[]
  have a1:cQ (Ph y).1≠0:=by simpa using hy.1
  have a2:cQ (Ph y).2≠0:=by simpa using hy.2
  have:cQ ((Ph y).2^5/(Ph y).1^4)*(cQ ((Ph y).1/(Ph y).2)^5+cQ ((Ph y).1/(Ph y).2)^4)=cQ (Ph y).1+cQ (Ph y).2:=by
   rw[Cx.normSq_div,Cx.normSq_div,map_pow,map_pow];field_simp
  rw[this]
  constructor
  ·rw[Cx.add_re,Cx.re_ofReal_mul,Cx.ofReal_re,Cx.I_re,mul_zero,add_zero]
  ·rw[Cx.add_im,Cx.im_ofReal_mul,Cx.ofReal_im,Cx.I_im,mul_one,zero_add]
 have P0:Ph (E z0)=(T0^5,T0^4):=by rw[e1,cn_ap hT.le]
 have s0:E z0∈Γ.source:=by
  rw[Γs,P0];refine⟨⟨e1▸cn_src hT.le,pn _ hTz,pn _ hTz⟩,?_⟩
  rw[cv_ap,show((T0^4)^5/(T0^5)^4,T0^5/T0^4)=((1:ℂ),T0) from pE (by simp only[];field_simp) (by simp only[];field_simp)]
  exact he
 let k:ℂ->ℝ:=fun z=>4*radiusSq (D z)
 let q:ℂ->ℂ:=fun z=>(k z:ℂ)+(((tt D z*conj T0).im:ℝ):ℂ)*ci
 have qr:∀z,(q z).re=k z:=fun z=>by simp only[q];rw[Cx.add_re,Cx.re_ofReal_mul,Cx.ofReal_re,Cx.I_re,mul_zero,add_zero]
 have qi:∀z,(q z).im=(tt D z*conj T0).im:=fun z=>by simp only[q];rw[Cx.add_im,Cx.im_ofReal_mul,Cx.ofReal_im,Cx.I_im,mul_one,zero_add]
 have n4:∀a b:ℂ,cQ (2*a)+cQ (2*b)=4*(cQ b+cQ a):=fun a b=>by
  simp only[Cx.normSq_apply,Cx.mul_re,Cx.mul_im,Cx.re_ofNat,Cx.im_ofNat];ring
 have Γq:∀z,‖z‖<=1->E z∈Γ.source->(Γ (E z)).2=q z:=fun z hz hs=>by
  obtain⟨a,b⟩:=Γ2 _ hs
  refine Cx.ext ?_ ?_
  ·rw[a,qr,h.ph hz,n4];rfl
  ·rw[b,qi,h.ph hz];simp only[];rw[mul_div_mul_left _ _ two_ne_zero];rfl
 have nz:(D z0).1.1≠0∧(D z0).2.1≠0:=by
  rw[e2];exact⟨div_ne_zero (pn _ hTz) two_ne_zero,div_ne_zero (pn _ hTz) two_ne_zero⟩
 have cd:=h.cd hz0.le
 have ck:ContDiffAt ℝ (⊤:ℕ∞) (radiusSq∘D) z0:=(nsq_c.contDiffAt.comp z0 cd.fst.fst).add (nsq_c.contDiffAt.comp z0 cd.snd.fst)
 have ct:ContDiffAt ℝ (⊤:ℕ∞) (tt D) z0:=cdiv cd.snd.fst cd.fst.fst nz.1
 have hk:HasStrictFDerivAt k ((4:ℝ)•fderiv ℝ (radiusSq∘D) z0) z0:=(ck.hasStrictFDerivAt (by simp)).const_mul 4
 have hN:HasStrictFDerivAt (tt D) (fderiv ℝ (tt D) z0) z0:=ct.hasStrictFDerivAt (by simp)
 have nn3:=nn2 _ hN.hasFDerivAt
 have hL:(4:ℝ)•fderiv ℝ (radiusSq∘D) z0≠0:=smul_ne_zero (by norm_num) (h.sp.2.2.2.2 z0 hz0)
 generalize (4:ℝ)•fderiv ℝ (radiusSq∘D) z0=L at hk hL
 generalize fderiv ℝ (tt D) z0=N at hN nn3
 have k1:∀z,‖z‖=1->k z=2:=fun z hz=>by
  obtain⟨a,-,c⟩:=h.bd hz
  simp only[k];rw[c];unfold radiusSq onTorus;simp only[]
  rw[cN,cN,norm_div,norm_div,norm_pow,norm_pow,a];norm_num
 have hs3:(0:ℝ)<√3/2:=by positivity
 have cD:=cd.continuousAt
 have k2:∀ᶠ z in 𝓝 z0,‖z‖<1->2<k z:=by
  filter_upwards [cD.fst.snd.eventually (lt_mem_nhds (a:=0) (by show 0<(D z0).1.2;rw[e2];exact hs3)),cD.snd.snd.eventually (lt_mem_nhds (a:=0) (by show 0<(D z0).2.2;rw[e2];exact hs3))] with z a b hz
  have:=h.np hz ((h.src hz.le).mpr ⟨a,b⟩)
  rw[h.ph hz.le,n4] at this;exact this
 obtain⟨r1,r2,r3⟩:=RAD hz0 hk hL k1 k2
 have hq:=(Cx.ofRealCLM.hasStrictFDerivAt.comp z0 hk).add ((Cx.ofRealCLM.hasStrictFDerivAt.comp z0 (Cx.imCLM.hasStrictFDerivAt.comp z0 (hN.mul_const (conj T0)))).mul_const ci)
 obtain⟨e',s1,s2⟩:∃e':OH ℂ ℂ,z0∈e'.source∧∀z,e' z=q z:=by
  refine(IFT hq (fun v hv=>?_) rfl).imp fun e h=>⟨h.1,fun p=>by rw[h.2];rfl⟩
  have a1:=congrArg Cx.re hv
  have a2:=congrArg Cx.im hv
  simp at a1 a2
  have hz:z0*conj z0=1:=by rw[Cx.mul_conj,cN,hz0];norm_num
  have dv:v=(v*conj z0).re•z0+(v*conj z0).im•(ci*z0):=by
   rw[Cx.real_smul,Cx.real_smul]
   linear_combination -v*hz+z0*(Cx.re_add_im (v*conj z0)).symm
  generalize (v*conj z0).re=a at dv
  generalize (v*conj z0).im=b at dv
  have a0:a=0:=by
   rw[dv,ma,map_smul,map_smul,r1,smul_zero,add_zero,sM] at a1
   exact(mul_eq_zero.mp a1).resolve_right r2
  rw[a0,zero_smul,zero_add] at dv
  have b0:b=0:=by
   have a2:(N v*conj T0).im=0:=by simp only[Cx.mul_im,Cx.conj_re,Cx.conj_im];linarith
   rw[dv,map_smul,smul_mul_assoc,Cx.smul_im,sM] at a2
   exact(mul_eq_zero.mp a2).resolve_right nn3
  rw[dv,b0,zero_smul]
 let w:ℂ->ℂ:=fun z=>(2*(D z).1.1)^5/(2*(D z).2.1)^4
 have cw:∀ᶠ z in 𝓝 z0,CT w z:=by
  filter_upwards [(cd.of_le (m:=1) (by exact_mod_cast le_top)).eventually (by simp),cD.snd.fst.eventually_ne nz.2] with z a b
  have a:=a.continuousAt
  exact((continuousAt_const.mul a.fst.fst).pow 5).div ((continuousAt_const.mul a.snd.fst).pow 4) (pn _ (mul_ne_zero two_ne_zero b))
 have hE:∀ᶠ z in 𝓝 z0,‖z‖<=1->E z∈Γ.source:=by
  have:=h.cont z0 (mc.mpr hz0.le) (Γ.open_source.mem_nhds s0)
  exact(eventually_nhdsWithin_iff.mp this).mono fun z hz hz'=>hz (mc.mpr hz')
 obtain⟨Z,hZ,oZ,z0Z⟩:=_root_.eventually_nhds_iff.mp ((k2.and r3).and (cw.and (hE.and (e'.open_source.mem_nhds s1))))
 let κ:ℂ->ℂ:=fun u=>((max u.re 2:ℝ):ℂ)+(u.im:ℂ)*ci
 have κc:Ct κ:=by simp only[κ];fun_prop
 have κr:∀u,(κ u).re=max u.re 2:=fun u=>by simp only[κ];rw[Cx.add_re,Cx.re_ofReal_mul,Cx.ofReal_re,Cx.I_re,mul_zero,add_zero]
 have κi:∀u,2<=u.re->κ u=u:=fun u hu=>by simp only[κ];rw[max_eq_left hu,Cx.re_add_im]
 have oU:=(e'.isOpen_inter_preimage_symm oZ).preimage κc
 let G:ℂ->ℂ:=fun u=>w (e'.symm (κ u))
 have cG:ContinuousOn G (κ ⁻¹' (e'.target∩e'.symm ⁻¹' Z)):=fun u hu=>
  (CT.comp (f:=fun u=>e'.symm (κ u)) (hZ _ hu.2).2.1 (CT.comp (f:=κ) (e'.continuousAt_symm hu.1) κc.continuousAt)).continuousWithinAt
 obtain⟨a,a1,a2,-⟩:=h.up hz0.le
 obtain⟨V,hV,hVb⟩:=h.near a (N:={b | b.1.1∈Z}) (by
  have c1:CT (fun b:S2=>b.1.1) a:=by fun_prop
  exact c1 (by show _∈𝓝 a.1.1;rw[a1];exact oZ.mem_nhds z0Z))
 rw[a2] at hV
 have wE:∀z,‖z‖<=1->(Γ (E z)).1=w z:=fun z hz=>by rw[Γa,h.ph hz]
 refine graph_FL s0 ((h.mem _).mpr (Or.inl ⟨z0,hz0.le,rfl⟩)) oU ?_ cG hV fun y hy hy' hu=>?_
 ·rw[Γq z0 hz0.le s0,mem_preimage,κi _ (by rw[qr,k1 z0 hz0]),<-s2]
  exact⟨e'.map_source s1,by rw[mem_preimage,e'.left_inv s1];exact z0Z⟩
 ·have cl:y∈range (FF0 D E)->(∃t,‖t‖<=1∧y=cn t)∨∃z∈Z,‖z‖<=1∧y=E z:=by
   rintro⟨b,rfl⟩
   rcases le_total 0 b.1.2 with hb | hb
   ·exact Or.inr ⟨_,hVb b hy,S2_le b,FF0_up hb⟩
   ·exact Or.inl ⟨_,by rw[h.lb_n];exact S2_le b,h.dn hb⟩
  obtain⟨z,ez⟩:∃z,z=e'.symm (κ (Γ y).2):=⟨_,rfl⟩
  have zZ:z∈Z:=ez▸hu.2
  have hz:=hZ z zZ
  have qz:q z=κ (Γ y).2:=by rw[<-s2,ez];exact e'.right_inv hu.1
  have Gw:G (Γ y).2=w z:=by rw[ez]
  have kz:k z=max (Γ y).2.re 2:=by rw[<-qr,qz,κr]
  have nz1:‖z‖<=1:=by
   by_contra hc
   have a:=hz.1.2 (not_le.mp hc);have:=le_max_right (Γ y).2.re 2;linarith
  obtain⟨g1,g2⟩:=Γ2 y hy'
  have hsrc:=(Γs y).mp hy'
  have cnw:∀t,‖t‖<=1->y=cn t->(Γ y).1=1∧(Γ y).2.re<=2:=fun t ht e=>by
   have hx:=hsrc.1.2.1
   rw[Γa,g1];rw[e,cn_ap ht] at hx ⊢
   exact⟨by rw[div_eq_one_iff_eq (pn _ hx)];simp only[];ring,cn_ns ht⟩
  rw[Gw]
  rcases le_or_gt (Γ y).2.re 2 with hl | hl
  ·have k3:k z=2:=by rw[kz,max_eq_right hl]
   have z1:‖z‖=1:=le_antisymm nz1 (not_lt.mp fun h'=>by have:=hz.1.1 h';linarith)
   have w1:w z=1:=by
    obtain⟨a,-,c⟩:=h.bd z1
    have t0:tt D z≠0:=fun h=>by rw[h] at a;simp at a
    simp only[w];rw[c];unfold onTorus;simp only[];field_simp
   rw[w1];constructor
   ·intro hS
    rcases cl hS with⟨t,ht,e⟩ | ⟨z',hz',hn,e⟩
    ·exact(cnw t ht e).1
    ·have e3:(Γ y).2=q z':=by rw[e];exact Γq z' hn (e▸hy')
     have:‖z'‖=1:=le_antisymm hn (not_lt.mp fun h'=>by have:=(hZ z' hz').1.1 h';rw[e3,qr] at hl;linarith)
     exact(cnw _ (h.bd this).1.le (e.trans (h.bd this).2.1)).1
   ·intro h1
    obtain⟨hy1,hx,hy2⟩:=hsrc.1
    rw[Γa,div_eq_one_iff_eq (pn _ hx)] at h1
    have e4:((Ph y).1/(Ph y).2)^4=(Ph y).2:=by rw[div_pow,<-h1];field_simp
    have e5:((Ph y).1/(Ph y).2)^5=(Ph y).1:=by rw[pow_succ,e4];field_simp
    have hn:‖(Ph y).1/(Ph y).2‖<=1:=by
     by_contra hc
     have a4:=one_lt_pow₀ (not_le.mp hc) (show 4≠0 by norm_num)
     have a5:=one_lt_pow₀ (not_le.mp hc) (show 5≠0 by norm_num)
     rw[<-norm_pow,e4] at a4;rw[<-norm_pow,e5] at a5
     rw[g1,cN,cN] at hl;nlinarith
    exact(h.mem _).mpr (Or.inr ⟨_,hn,(cn_eq hy1 hn (pE e5.symm e4.symm)).symm⟩)
  ·rw[κi _ hl.le] at qz
   constructor
   ·intro hS
    rcases cl hS with⟨t,ht,e⟩ | ⟨z',hz',hn,e⟩
    ·have:=(cnw t ht e).2;linarith
    ·have e3:(Γ y).2=q z':=by rw[e];exact Γq z' hn (e▸hy')
     have:z'=z:=e'.injOn (hZ z' hz').2.2.2 hz.2.2.2 (by rw[s2,s2,qz,e3])
     rw[e,wE z' hn,this]
   ·intro h1
    have:y=E z:=Γ.injOn hy' (hz.2.2.1 nz1) (pE (by rw[wE z nz1];exact h1) (by rw[Γq z nz1 (hz.2.2.1 nz1),qz]))
    rw[this];exact(h.mem _).mpr (Or.inl ⟨_,nz1,rfl⟩)
lemma DK.SDh (h:DK D E):SD (range (FF0 D E)) (cn 0) Ph where
 clo:=(isCompact_range h.F_c).isClosed
 src:=cn_src (by simp)
 zer:=by rw[cn_ap (by simp)];exact pE (by simp) (by simp)
 big:=Ph_big
 crv:=h.crv
 flat:=fun s hs hO=>by
  rcases(h.mem s).mp hs with⟨z,hz,rfl⟩ | ⟨t,ht,rfl⟩
  ·rcases hz.lt_or_eq with h1 | h1
   ·exact h.FLb h1
   ·exact h.FLc h1
  ·rcases ht.lt_or_eq with h1 | h1
   ·exact h.FLa (fun h0=>hO (by rw[h0])) h1
   ·obtain⟨z,hz,e,-⟩:=h.bd' h1;rw[<-e];exact h.FLc hz
 par:=⟨FF0 D E,h.F_c,h.F_i,rfl,F_soP⟩
lemma fin:¬(type_of%@OMA.S_mo_397765.main):=fun hm=>by
 obtain⟨D,hs,F,f1,f2,a,ha,b,hb⟩:=hm 4 5 (by norm_num) (by norm_num) (by norm_num)
 obtain⟨E,hE⟩:∃E:ℂ->MM,∀z,‖z‖<=1->ambient (E z)=D z:=by
  have:∀z,∃p:MM,‖z‖<=1->ambient p=D z:=fun z=>by
   by_cases hz:‖z‖<=1
   ·obtain⟨p,hp⟩:=(hs.2.1 z hz).1;exact⟨p,fun _=>hp⟩
   ·exact⟨(soP,soP),fun h=>(hz h).elim⟩
  choose E hE using this;exact⟨E,hE⟩
 have h:DK D E:=⟨hE,hs⟩
 have S:=h.SDh
 have so:∀a:S2,0<a.1.2->a≠soP:=fun a h e=>by rw[e] at h;simp[soP] at h;linarith
 obtain⟨ε,he,hn⟩:=EPS h.F_c h.F_i rfl (isCompact_range h.F_c) (TPush.push S.clo S.tpush fun y _=>⟨univ,univ_mem,fun _ _ _ _ _ _=>by simp⟩)
  (PAR F h.F_c (fun x hx=>am_inj (by rw[f1 x hx,FF0_up hx,hE _ (S2_le x)])) (fun x hx=>⟨so _ (f2 x hx).1,so _ (f2 x hx).2.1⟩)
   (fun x hx=>by
    rw[h.dn hx];have:=(Ph_src _).mp (cn_src (show ‖lb D x.1.1‖<=1 by rw[h.lb_n];exact S2_le x));exact⟨so _ this.1,so _ this.2⟩) ha hb)
 exact RED S he hn (TPush.push S.clo S.tpush he)
end Mo397765
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397765.main) := Mo397765.fin
