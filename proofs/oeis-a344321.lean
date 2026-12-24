import OMAStatements.S_oeis_a344321
namespace P
noncomputable section
open scoped Classical
open OMA.S_oeis_a344321 Finset
section
open List Finset
variable {d:Nat}
abbrev V(d:Nat):=Fin d->Int
def dot{d:Nat}(u v:V d):Int:=∑ i:Fin d,u i*v i
def wt{d:Nat}(u:V d):Int:=∑ i:Fin d,(3:Int)^(i:Nat)*u i
def eVec{d:Nat}(i:Fin d):V d:=Pi.single i 1
lemma aL{d:Nat}(u v:V d):dot u v=dot v u:=by simp only[dot,mul_comm]
lemma c9{d:Nat}(u₁ u₂ v:V d):dot (u₁+u₂) v=dot u₁ v+dot u₂ v:=by
 simp only[dot,Pi.add_apply,add_mul,sum_add_distrib]
lemma cd{d:Nat}(u v₁ v₂:V d):dot u (v₁+v₂)=dot u v₁+dot u v₂:=by
 rw[aL,c9,aL v₁,aL v₂]
lemma e7{d:Nat}(u v:V d):dot (-u) v= -dot u v:=by
 simp only[dot,Pi.neg_apply,neg_mul,sum_neg_distrib]
lemma e8{d:Nat}(u v:V d):dot u (-v)= -dot u v:=by rw[aL,e7,aL]
lemma gR{d:Nat}(u₁ u₂ v:V d):dot (u₁ - u₂) v=dot u₁ v-dot u₂ v:=by
 simp only[sub_eq_add_neg,c9,e7]
lemma d9{d:Nat}(u v₁ v₂:V d):dot u (v₁ - v₂)=dot u v₁ - dot u v₂:=by
 simp only[sub_eq_add_neg,cd,e8]
lemma eF{d:Nat}(c:Int)(u v:V d):dot (c•u) v=c*dot u v:=by
 simp only[dot,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_sum]
lemma cY{d:Nat}(c:Int)(u v:V d):dot u (c•v)=c*dot u v:=by rw[aL,eF,aL]
lemma ee{d:Nat}{ι:Type*}(s:Finset ι)(f:ι->V d)(v:V d):
 dot (∑ i∈s,f i) v=∑ i∈s,dot (f i) v:=by
 simp only[dot,Finset.sum_apply,sum_mul];exact sum_comm
lemma iX{d:Nat}(u:V d):0<= dot u u:=Finset.sum_nonneg fun i _=>mul_self_nonneg (u i)
lemma ga{d:Nat}{u:V d}:dot u u=0↔u=0:=⟨fun h=>funext fun i=>mul_self_eq_zero.1 <|
  (sum_eq_zero_iff_of_nonneg fun _ _=>mul_self_nonneg _).1 h i (mem_univ _),
  by rintro rfl;simp[dot]⟩
lemma iY{d:Nat}{u:V d}(h:dot u u<=2)(i:Fin d): u i∈Icc (-1:Int) 1:=by
 have:=(single_le_sum (fun j _=>mul_self_nonneg (u j)) (mem_univ i)).trans h
 rw[mem_Icc];constructor<;>nlinarith
lemma dK{d:Nat}(u v:V d):wt (u+v)=wt u+wt v:=by simp only[wt,Pi.add_apply,mul_add,sum_add_distrib]
lemma eQ{d:Nat}(u:V d):wt (-u)= -wt u:=by simp only[wt,Pi.neg_apply,mul_neg,sum_neg_distrib]
lemma gb{d:Nat}(c:Int)(u:V d):wt (c•u)=c*wt u:=by
 simp only[wt,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm]
lemma gS{ι:Type*}(s:Finset ι)(f:ι->V d): wt (∑ i∈s,f i)=∑ i∈s,wt (f i):=by
 simp only[wt,Finset.sum_apply,mul_sum];exact sum_comm
lemma jQ{u:V d}(h:dot u u=2):wt u≠0:=by
 suffices ∀ {n} {v:V n},(∀ i,v i∈Icc (-1:Int) 1)->v≠0->wt v≠0 from
  this (iY h.le) (by rintro rfl;simp[dot] at h)
 intro n;induction n with
 | zero=>exact fun _ hne=>(hne (Subsingleton.elim _ _)).elim
 | succ n ih=>
  intro v hb hne h0
  have:wt v=v 0+3*wt fun i:Fin n=>v i.succ:=by
   simp only[wt,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,
    pow_succ',mul_assoc,mul_sum]
  have:=mem_Icc.1 (hb 0)
  exact ih (fun i=>hb i.succ) (fun e=>hne (funext (Fin.cases (by omega:v 0=0) (congrFun e))))
   (by omega)
def posRoots(d:Nat):Finset (V d):=
 (Fintype.piFinset fun _:Fin d=>Icc (-1:Int) 1).filter fun u=>dot u u=2/\0< wt u
lemma bv{d:Nat}{u:V d}:u∈posRoots d↔dot u u=2/\0< wt u:=by
 simp only[posRoots,Finset.mem_filter,Fintype.mem_piFinset]
 exact⟨And.right,fun h=>⟨iY h.1.le,h⟩⟩
lemma dL{u:V d}(h:u∈posRoots d):dot u u=2:=(bv.1 h).1
lemma cZ{u:V d}(h:u∈posRoots d):0< wt u:=(bv.1 h).2
lemma jR{u:V d}(h:dot u u=2): u∈posRoots d\/ -u∈posRoots d:=by
 have:=jQ h
 simp only[bv,e7,e8,neg_neg,eQ,h,true_and];omega
lemma be{d:Nat}{u:V d}(h:u∈posRoots d): -u∉posRoots d:=by rw[bv] at h ⊢;rw[eQ];omega
lemma gc{u v:V d}(hu:dot u u=2)(hv:dot v v=2)
 (hne:u≠v) (hneg:u≠ -v):dot u v= -1\/dot u v=0\/dot u v=1:=by
 have h1:dot (u-v) (u-v)≠0:=by rwa[ne_eq,ga,sub_eq_zero]
 have h2:dot (u+v) (u+v)≠0:=by rwa[ne_eq,ga,add_eq_zero_iff_eq_neg]
 have s1:=iX (u-v);have s2:=iX (u+v);simp only[gR,d9,c9,cd,aL v u,hu,hv] at h1 h2 s1 s2;omega
lemma iZ{u v:V d}(hu:u∈posRoots d)(hv:v∈posRoots d) (h:dot u v≠ -1):0<= dot u v:=by
 by_cases e:u=v
 · rw[e,dL hv];omega
 · rcases gc (dL hu) (dL hv) e (fun n=>be hv (n▸hu)) with c | c | c<;>omega
def ac{d:Nat}(g v:V d):V d:=v-dot g v•g
lemma aM{d:Nat}{g:V d}(hg:dot g g=2)(v:V d): ac g (ac g v)=v:=by
 simp only[ac,d9,cY,hg];ext;simp;ring
lemma eR{g:V d}(hg:dot g g=2):Function.Injective (ac g):=Function.Involutive.injective (aM hg)
lemma b8(g v:V d):ac g (-v)= -ac g v:=by simp only[ac,e8,neg_smul];abel
lemma gT(g u v:V d):ac g (u+v)=ac g u+ac g v:=by simp only[ac,cd,add_smul];abel
lemma i0(g:V d)(m:Int)(u:V d):ac g (m•u)=m•ac g u:=by simp only[ac,cY,smul_sub,mul_smul]
lemma bI{d:Nat}{g:V d}(hg:dot g g=2):ac g g= -g:=by simp only[ac,hg];ext;simp;ring
lemma eS{g:V d}(hg:dot g g=2)(u v:V d): dot (ac g u) (ac g v)=dot u v:=by
 simp only[ac,gR,d9,eF,cY,aL u g,hg];ring
lemma nt{f:V d≃ₗ[Int] V d}(hf:∀ u v,dot (f u) (f v)=dot u v)
 (u v:V d):dot (f.symm u) (f.symm v)=dot u v:=by
 simpa using (hf (f.symm u) (f.symm v)).symm
def nu(d:Nat):Subgroup (V d≃ₗ[Int] V d) where
 carrier:={f | ∀ u v,dot (f u) (f v)=dot u v}
 mul_mem' h₁ h₂ u v:=(h₁ _ _).trans (h₂ u v)
 one_mem' _ _:=rfl
 inv_mem':=nt
abbrev ae(d:Nat):=nu d
lemma nv(d:Nat):Finite (ae d):=by
 have hb (w:ae d) (i j:Fin d):w.1 (eVec i) j∈Icc (-1:Int) 1:=
  iY (by rw[w.2];simp[dot,eVec,Pi.single_apply]) j
 refine Finite.of_injective (fun(w:ae d) i j=>
  (⟨w.1 (eVec i) j,hb w i j⟩:{z // z∈Icc (-1:Int) 1})) fun w₁ w₂ h=> ?_
 refine Subtype.ext (LinearEquiv.ext fun u=> ?_)
 have hu (w:ae d):w.1 u=∑ i,u i•w.1 (eVec i):=by
  conv_lhs=>rw[show u=∑ i,u i•eVec i from funext fun j=>by simp[eVec,Pi.single_apply]]
  simp only[map_sum,map_smul]
 rw[hu,hu];exact sum_congr rfl fun i _=>by
  rw[show w₁.1 (eVec i)=w₂.1 (eVec i) from funext fun j=>
   congrArg Subtype.val (congrFun (congrFun h i) j)]
instance oK(d:Nat):Finite (ae d):=nv d
def Y{d:Nat}(g:V d):ae d:=if hg:dot g g=2 then
  ⟨LinearEquiv.ofInvolutive ⟨⟨ac g,gT g⟩,i0 g⟩ (aM hg),eS hg⟩
 else 1
lemma b5{d:Nat}{g:V d}(hg:dot g g=2)(v:V d): (Y g).1 v=ac g v:=by rw[Y,dif_pos hg];rfl
lemma dn{d:Nat}(g:V d):Y g*Y g=1:=by
 by_cases hg:dot g g=2
 · exact Subtype.ext (LinearEquiv.ext fun _=>by simp[b5 hg,aM hg])
 · simp[Y,hg]
lemma bL(g:V d)(w:ae d):Y g*(Y g*w)=w:=by rw[<-mul_assoc,dn,one_mul]
lemma gU{d:Nat}(g:V d):(Y g)⁻¹=Y g:=inv_eq_iff_mul_eq_one.2 (dn g)
lemma fp{g:V d}(hg:dot g g=2)(v:V d): (Y g).1.symm v=ac g v:=by
 change((Y g)⁻¹).1 v=_;rw[gU,b5 hg]
lemma ib{d:Nat}(g:V d):Y (-g)=Y g:=by
 have hn:dot (-g) (-g)=dot g g:=by rw[e7,e8,neg_neg]
 by_cases hg:dot g g=2
 · exact Subtype.ext (LinearEquiv.ext fun _=>by simp[b5 hg,b5 (hn.trans hg),ac,e7])
 · simp[Y,hn,hg]
lemma gd{d:Nat}(w:ae d){g:V d}(hg:dot g g=2):
 w*Y g*w⁻¹=Y (w.1 g):=Subtype.ext <| LinearEquiv.ext fun v=>by
 change w.1 ((Y g).1 (w.1.symm v))=_;rw[b5 hg,b5 ((w.2 g g).trans hg)]
 simp only[ac,map_sub,map_smul,LinearEquiv.apply_symm_apply,<-w.2 g (w.1.symm v)]
lemma fF{g r:V d}(hg:dot g g=2)(hr:dot r r=2): Y (ac g r)=Y g*Y r*Y g:=by
 simpa[gU,b5 hg] using (gd (Y g) hr).symm
lemma jS{d:Nat}{g h:V d}(hg:dot g g=2)(hh:dot h h=2) (h0:dot g h=0):Y g*Y h=Y h*Y g:=by
 simpa[mul_assoc,dn,ac,h0] using congrArg (· *Y g) (fF hg hh).symm
lemma nw{d:Nat}{g h:V d}(hg:dot g g=2)(hh:dot h h=2) (hm:dot g h= -1):(Y g*Y h)^3=1:=by
 have hc:Y g*Y h*Y g=Y h*Y g*Y h:=by
  rw[<-fF hg hh,<-fF hh hg];simp[ac,aL h g,hm,add_comm]
 calc (Y g*Y h)^3
       =Y g*Y h*Y g*(Y h*(Y g*Y h)):=by simp[pow_succ,mul_assoc]
  _=1:=by rw[hc,mul_assoc,bL,mul_assoc,bL,dn]
def O{d:Nat}(Δ:List (V d)):Prop:=
 (∀ g∈Δ,g∈posRoots d)/\Δ.Pairwise fun g h=>dot g h=0\/dot g h= -1
lemma O.aF{d:Nat}{Δ:List (V d)}(hΔ:O Δ){g:V d}(hg:g∈Δ): dot g g=2:=dL (hΔ.1 g hg)
lemma O.nodup{d:Nat}{Δ:List (V d)}(hΔ:O Δ):Δ.Nodup:=
 hΔ.2.imp_of_mem fun hg _ _ e=>by subst e;have:=hΔ.aF hg;omega
lemma O.e9{Δ:List (V d)}(hΔ:O Δ)
 {g h:V d} (hg:g∈Δ) (hh:h∈Δ) (hne:g≠h):dot g h=0\/dot g h= -1:=by
 have hp:=hΔ.2;clear hΔ;induction hp with
 | nil=>cases hg
 | cons ha _ ih=>
  rcases List.mem_cons.1 hg with rfl | hg'<;>rcases List.mem_cons.1 hh with rfl | hh'
  exacts[(hne rfl).elim,ha _ hh',by rw[aL];exact ha _ hg',ih hg' hh']
lemma O.fa{d:Nat}{Δ:List (V d)}(hΔ:O Δ)
 {g h:V d} (hg:g∈Δ) (hh:h∈Δ) (hne:g≠h):dot g h<=0:=by
 rcases hΔ.e9 hg hh hne with h | h<;>omega
lemma O.k6{Δ:List (V d)}(hΔ:O Δ)
 (f:V d->Int) (hsum:∑ g∈Δ.toFinset,f g•g=0):∀ g∈Δ,f g=0:=by
 let p g:=max (f g) 0;let n g:=max (-f g) 0
 have hPN:∑ g∈Δ.toFinset,p g•g=∑ g∈Δ.toFinset,n g•g:=sub_eq_zero.1 <| by
  rw[<-hsum,<-sum_sub_distrib]
  exact sum_congr rfl fun g _=>by rw[<-sub_smul];congr 1;dsimp[p,n];omega
 have hle:dot (∑ g∈Δ.toFinset,p g•g) (∑ g∈Δ.toFinset,n g•g)<=0:=by
  rw[ee];refine sum_nonpos fun g hg=> ?_
  rw[aL,ee];refine sum_nonpos fun h hh=> ?_
  rw[eF,cY,aL h g]
  by_cases e:g=h
  · subst e;rcases(by dsimp[p,n];omega:p g=0\/n g=0) with z | z<;>simp[z]
  · exact mul_nonpos_of_nonneg_of_nonpos (le_max_right _ _) (mul_nonpos_of_nonneg_of_nonpos
     (le_max_right _ _) (hΔ.fa (mem_toFinset.1 hg) (mem_toFinset.1 hh) e))
 have hP0:=ga.1 (le_antisymm (hPN.symm▸hle) (iX _))
 have hz (c:V d->Int) (hc:∀ g,0<= c g) (h0:∑ g∈Δ.toFinset,c g•g=0) {g}
  (hg:g∈Δ):c g=0:=by
  have hw:∑ x∈Δ.toFinset,c x*wt x=0:=by
   simpa only[gS,gb,show wt (0:V d)=0 by simp[wt]] using congrArg wt h0
  exact(mul_eq_zero.1 <| (sum_eq_zero_iff_of_nonneg fun x hx=>
   mul_nonneg (hc x) (cZ (hΔ.1 x (mem_toFinset.1 hx))).le).1 hw g
   (mem_toFinset.2 hg)).resolve_right (cZ (hΔ.1 g hg)).ne'
 intro g hg;have:=hz p (fun _=>le_max_right _ _) hP0 hg
 have:=hz n (fun _=>le_max_right _ _) (hPN▸hP0) hg
 dsimp[p,n] at*;omega
lemma O.cons_iff{d:Nat}{g:V d}{Δ:List (V d)}:
 O (g :: Δ)↔g∈posRoots d/\(∀ h∈Δ,dot g h=0\/dot g h= -1)/\
  O Δ:=by simp only[O,List.forall_mem_cons,List.pairwise_cons];tauto
lemma O.tail{g:V d}{Δ:List (V d)}(h:O (g :: Δ)):O Δ:=(cons_iff.1 h).2.2
lemma O.bM{g:V d}{Δ:List (V d)}(h:O (g :: Δ)): g∈posRoots d:=h.1 g List.mem_cons_self
lemma O.ax{g:V d}{Δ:List (V d)}(h:O (g :: Δ)): dot g g=2:=h.aF List.mem_cons_self
lemma O.a8{g:V d}{Δ:List (V d)}(h:O (g :: Δ)): g∉Δ:=(nodup_cons.1 h.nodup).1
lemma O.perm{d:Nat}{Δ₁ Δ₂:List (V d)}(hp:Δ₁.Perm Δ₂)(h:O Δ₁): O Δ₂:=
 ⟨fun g hg=>h.1 g (hp.symm.subset hg),h.2.perm hp fun hab=>by rwa[aL]⟩
lemma a4(g:V d)(Δ':List (V d)):(g :: Δ').Perm (Δ' ++ [g]):=(perm_append_singleton g Δ').symm
lemma O.rotate{d:Nat}{g:V d}{Δ:List (V d)}(h:O (g :: Δ)): O (Δ ++ [g]):=h.perm (a4 g Δ)
lemma O.sublist{d:Nat}{Δ₁ Δ₂:List (V d)}(hs:Δ₁.Sublist Δ₂)(h:O Δ₂):
 O Δ₁:=⟨fun g hg=>h.1 g (hs.subset hg),h.2.sublist hs⟩
def jT{d:Nat}(S:Finset (V d))(β:V d):Prop:= ∃ f:V d->Nat,β=∑ g∈S,(f g:Int)•g
def aa{d:Nat}(Δ:List (V d)):Finset (V d):=(posRoots d).filter (jT Δ.toFinset)
lemma aH{d:Nat}{Δ:List (V d)}{β:V d}:
 β∈aa Δ↔β∈posRoots d/\jT Δ.toFinset β:=Finset.mem_filter
lemma aS{Δ:List (V d)}{β:V d}(h:β∈aa Δ):β∈posRoots d:=(aH.1 h).1
lemma dA{Δ:List (V d)}{β:V d}(h:β∈aa Δ):dot β β=2:=dL (aS h)
lemma fG{Δ:List (V d)}{β:V d}(h:β∈aa Δ):0< wt β:=cZ (aS h)
lemma a7{d:Nat}{Δ₁ Δ₂:List (V d)}(hp:Δ₁.Perm Δ₂):aa Δ₁=aa Δ₂:=by
 simp only[aa,show Δ₁.toFinset=Δ₂.toFinset by ext;simp[hp.mem_iff]]
lemma cu{d:Nat}{Δ₁ Δ₂:List (V d)}(hs:∀ g∈Δ₁,g∈Δ₂):
 aa Δ₁⊆aa Δ₂:=fun _ h=>by
 obtain⟨hp,f,rfl⟩:=aH.1 h;refine aH.2 ⟨hp,fun g=>if g∈Δ₁.toFinset then f g else 0,?_⟩
 rw[<-sum_subset (fun g hg=>mem_toFinset.2 (hs g (mem_toFinset.1 hg))) fun g _ hg=>by simp[hg]]
 exact sum_congr rfl fun g hg=>by simp[hg]
lemma ck{g:V d}{Δ:List (V d)}{β:V d}(h:β∈aa Δ):
 β∈aa (g :: Δ):=cu (fun _=>mem_cons_of_mem g) h
lemma aT{d:Nat}{Δ:List (V d)}(hΔ:O Δ){g:V d}(hg:g∈Δ): g∈aa Δ:=
 aH.2 ⟨hΔ.1 g hg,fun x=>if x=g then 1 else 0,by simp[ite_smul,mem_toFinset.2 hg]⟩
lemma O.cN{g:V d}{Δ:List (V d)}(h:O (g :: Δ)): g∈aa (g :: Δ):=aT h List.mem_cons_self
lemma dY{d:Nat}:aa ([]:List (V d))=∅:=by
 ext;simp only[aH,toFinset_nil,jT,sum_empty,exists_const,
  notMem_empty,iff_false,bv];rintro⟨⟨_,h⟩,rfl⟩;simp[wt] at h
lemma fH{Δ:List (V d)}(hΔ:O Δ){g β:V d} (hg:g∈Δ) (hβ:β∈aa Δ):ac g β≠g:=fun e=>
 be (hΔ.1 g hg) <| by
  have:β= -g:=by rw[<-aM (hΔ.aF hg) β,e,bI (hΔ.aF hg)]
  exact this▸aS hβ
lemma aX{d:Nat}{Δ:List (V d)}(hΔ:O Δ){g β:V d}
 (hg:g∈Δ) (hβ:β∈aa Δ) (hne:β≠g):ac g β∈aa Δ:=by
 obtain⟨hβp,f,hf⟩:=aH.1 hβ;have htd:=(eS (hΔ.aF hg) β β).trans (dL hβp)
 let f' (x:V d):Int:=f x-if x=g then dot g β else 0
 have hf':ac g β=∑ x∈Δ.toFinset,f' x•x:=by
  simp only[f',sub_smul,sum_sub_distrib,<-hf,ite_smul,zero_smul,sum_ite_eq',mem_toFinset.2
   hg,↓reduceIte,ac]
 have hnn (x:V d):0<= f' x:=by
  by_cases hx:x=g
  · subst hx;simp only[f',↓reduceIte]
    have:=gc (hΔ.aF hg) (dL hβp) hne.symm fun e=>be hβp (e▸hΔ.1 x hg)
    by_cases h0:f x=0
    · have:dot x β<=0:=by
       rw[hf,aL,ee];refine sum_nonpos fun y hy=> ?_
       rw[eF,aL]
       exact(eq_or_ne y x).elim (fun e=>by simp[e,h0]) fun e=>
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hΔ.fa hg (mem_toFinset.1 hy) e.symm)
      omega
    · omega
  · simp[f',hx]
 have:0<= wt (ac g β):=by
  rw[hf',gS];exact Finset.sum_nonneg fun x hx=>by
   rw[gb];exact mul_nonneg (hnn x) (cZ (hΔ.1 x (mem_toFinset.1 hx))).le
 have:=jQ htd
 refine aH.2 ⟨bv.2 ⟨htd,by omega⟩,fun x=>(f' x).toNat,?_⟩
 rw[hf'];exact sum_congr rfl fun x _=>by rw[Int.toNat_of_nonneg (hnn x)]
lemma ic{Δ:List (V d)}(hΔ:O Δ){β:V d}
 (hβ:β∈aa Δ) (hnmem:β∉Δ):∃ g∈Δ,dot g β=1/\β - g∈aa Δ:=by
 obtain⟨hβp,f,hf⟩:=aH.1 hβ
 have hs:∑ g∈Δ.toFinset,(f g:Int)*dot g β=2:=by
  simpa only[ee,eF] using (congrArg (dot · β) hf).symm.trans (dL hβp)
 obtain⟨g,hgF,hgp⟩:∃ g∈Δ.toFinset,0<(f g:Int)*dot g β:=by
  by_contra h;push Not at h;linarith[sum_nonpos h]
 have hg:=mem_toFinset.1 hgF;have hne:β≠g:=fun e=>hnmem (e▸hg)
 have:=pos_of_mul_pos_right hgp (Nat.cast_nonneg _)
 have hd1:dot g β=1:=by
  rcases gc (hΔ.aF hg) (dL hβp) hne.symm (fun e=>be hβp (e▸hΔ.1 g hg)) with h | h | h<;>omega
 exact⟨g,hg,hd1,by simpa[ac,hd1] using aX hΔ hg hβ hne⟩
def ar{d:Nat}(Δ:List (V d)):Subgroup (ae d):=Subgroup.closure {u | ∃ g∈Δ,u=Y g}
lemma cI{d:Nat}{Δ:List (V d)}{g:V d}(hg:g∈Δ):Y g∈ar Δ:=Subgroup.subset_closure ⟨g,hg,rfl⟩
lemma dZ{d:Nat}{Δ₁ Δ₂:List (V d)}(hs:∀ g∈Δ₁,g∈Δ₂):ar Δ₁<= ar Δ₂:=
 Subgroup.closure_mono fun _ ⟨g,hg,e⟩=>⟨g,hs g hg,e⟩
lemma fb{d:Nat}{Δ₁ Δ₂:List (V d)}(hp:Δ₁.Perm Δ₂):ar Δ₁=ar Δ₂:=
 le_antisymm (dZ fun _ h=>hp.subset h) (dZ fun _ h=>hp.symm.subset h)
lemma ig{Δ:List (V d)}{w:ae d}(hw:w∈ar Δ):
 ∃ L:List (V d),(∀ g∈L,g∈Δ)/\(L.map Y).prod=w:=by
 induction hw using Subgroup.closure_induction with
 | mem _ h=>obtain⟨g,hg,rfl⟩:=h;exact⟨[g],by simp[hg],by simp⟩
 | one=>exact⟨[],by simp,rfl⟩
 | mul _ _ _ _ ih₁ ih₂=>
  obtain⟨L₁,h₁,rfl⟩:=ih₁;obtain⟨L₂,h₂,rfl⟩:=ih₂
  exact⟨L₁ ++ L₂,by simp;tauto,by simp⟩
 | inv _ _ ih=>
  obtain⟨L,hL,rfl⟩:=ih;refine⟨L.reverse,by simpa using hL,?_⟩
  clear* -;induction L with
  | nil=>simp
  | cons _ _ ih=>rw[reverse_cons,map_append,prod_append,ih];simp[gU]
lemma dB{d:Nat}{Δ:List (V d)}(hΔ:O Δ){w:ae d} (hw:w∈ar Δ) {β:V d} (hβ:β∈aa Δ):
 w.1 β∈aa Δ\/ -(w.1 β)∈aa Δ:=by
 have hs {g γ} (hg:g∈Δ) (hγ:γ∈aa Δ): (Y g).1 γ∈aa Δ\/ -((Y g).1 γ)∈aa Δ:=by
  rw[b5 (hΔ.aF hg)]
  exact(eq_or_ne γ g).elim (fun e=>Or.inr (by simpa[e,bI (hΔ.aF hg)] using e▸hγ))
   (fun e=>Or.inl (aX hΔ hg hγ e))
 obtain⟨L,hL,he⟩:=ig hw;rw[<-he];clear he hw
 induction L with
 | nil=>exact Or.inl hβ
 | cons g L ih=>
  simp only[List.map_cons,List.prod_cons]
  rcases ih fun x hx=>hL x (mem_cons_of_mem _ hx) with h | h
  · exact hs (hL g List.mem_cons_self) h
  · simpa[map_neg,or_comm] using hs (hL g List.mem_cons_self) h
lemma k7{Δ:List (V d)}(hΔ:O Δ){w:ae d}
 (hw:w∈ar Δ) {β:V d} (hβ:β∈aa Δ) (hn: -(w.1 β)∈posRoots d):
 -(w.1 β)∈aa Δ:=
 (dB hΔ hw hβ).resolve_left fun hp=>be (aS hp) hn
lemma k8{Δ:List (V d)}(hΔ:O Δ){β:V d} (hβ:β∈aa Δ):Y β∈ar Δ:=by
 generalize hn:(wt β).toNat=n
 induction n using Nat.strong_induction_on generalizing β with | h n ih=>
 by_cases hm:β∈Δ
 · exact cI hm
 · obtain⟨q,hq,hd,hs⟩:=ic hΔ hβ hm
   have:wt (β - q)=wt β - wt q:=by simp[sub_eq_add_neg,dK,eQ]
   have:=cZ (hΔ.1 q hq);have:=fG hs
   have he:β=ac q (β - q):=by simpa[ac,hd] using (aM (hΔ.aF hq) β).symm
   rw[he,fF (hΔ.aF hq) (dA hs)]
   exact(ar Δ).mul_mem ((ar Δ).mul_mem (cI hq) (ih _ (by omega) hs rfl)) (cI hq)
def ad{d:Nat}(Δ:List (V d))(w:ae d):Finset (V d):=
 (aa Δ).filter fun β=> -(w.1.symm β)∈posRoots d
lemma aw{d:Nat}{Δ:List (V d)}{w:ae d}{β:V d}:
 β∈ad Δ w↔β∈aa Δ/\ -(w.1.symm β)∈posRoots d:=Finset.mem_filter
lemma bk{Δ:List (V d)}{w:ae d}{β:V d}(h:β∈ad Δ w): β∈aa Δ:=(aw.1 h).1
lemma b6{Δ₁ Δ₂:List (V d)}{w:ae d}{β:V d}
 (h:β∈ad Δ₁ w) (hp:β∈aa Δ₂):β∈ad Δ₂ w:=
 aw.2 ⟨hp,(aw.1 h).2⟩
lemma k9{Δ:List (V d)}{w:ae d}{u v:V d}
 (hu:u∈ad Δ w) (hv:v∈ad Δ w) (hs:u+v∈aa Δ):u+v∈ad Δ w:=
 aw.2 ⟨hs,bv.2 ⟨by
  rw[e7,e8,neg_neg];exact(w⁻¹.2 _ _).trans (dA hs),
  by
   rw[map_add,neg_add,dK]
   linarith[cZ (aw.1 hu).2,cZ (aw.1 hv).2]⟩⟩
lemma dM{d:Nat}(Δ:List (V d)):ad Δ (1:ae d)=∅:=by
 ext;simp only[aw,notMem_empty,iff_false]
 exact fun⟨h,hn⟩=>be (aS h) hn
lemma dC{d:Nat}{Δ₁ Δ₂:List (V d)}(hsub:∀ g∈Δ₁,g∈Δ₂)(w:ae d):
 ad Δ₁ w⊆ad Δ₂ w:=fun _ h=>
 aw.2 ⟨cu hsub (bk h),(aw.1 h).2⟩
lemma aP{d:Nat}{Δ₁ Δ₂:List (V d)}(hp:Δ₁.Perm Δ₂)(w:ae d):
 ad Δ₁ w=ad Δ₂ w:=by simp[ad,a7 hp]
lemma db{Δ:List (V d)}(hΔ:O Δ){g:V d}
 (hg:g∈Δ) {w:ae d} (hgm:g∈ad Δ w):g∉ad Δ (Y g*w):=fun h=>by
 have h2:=(aw.1 h).2;change -(w.1.symm ((Y g).1.symm g))∈posRoots d at h2
 rw[fp (hΔ.aF hg),bI (hΔ.aF hg),map_neg,neg_neg] at h2;exact be h2 (aw.1 hgm).2
lemma dq{d:Nat}{Δ:List (V d)}(hΔ:O Δ){g:V d} (hg:g∈Δ) (w:ae d) (hgn:g∉ad Δ w):
 ad Δ (Y g*w)=insert g ((ad Δ w).image (ac g)):=by
 have hgd:=hΔ.aF hg;have hgp:=aT hΔ hg
 have hwg:=(jR ((w⁻¹.2 g g).trans hgd)).resolve_right fun hn=>hgn (aw.2 ⟨hgp,hn⟩)
 have hsym (β:V d):(Y g*w).1.symm β=w.1.symm (ac g β):=by
  change w.1.symm ((Y g).1.symm β)=_;rw[fp hgd]
 ext β;simp only[aw,Finset.mem_insert,mem_image,hsym]
 refine⟨fun⟨hβ,hn⟩=>(eq_or_ne β g).imp_right fun e=>
  ⟨ac g β,⟨aX hΔ hg hβ e,hn⟩,aM hgd β⟩,?_⟩
 rintro(rfl | ⟨γ,⟨hγ,hn⟩,rfl⟩)
 · exact⟨hgp,by rwa[bI hgd,map_neg,neg_neg]⟩
 · exact⟨aX hΔ hg hγ fun e=>hgn (e▸aw.2 ⟨hγ,hn⟩),by rwa[aM hgd]⟩
lemma fI{Δ:List (V d)}(hΔ:O Δ){g:V d}
 (hg:g∈Δ) {w:ae d} (hgn:g∉ad Δ w):g∈ad Δ (Y g*w):=by
 rw[dq hΔ hg w hgn];exact Finset.mem_insert_self _ _
lemma fq{Δ:List (V d)}(hΔ:O Δ){g:V d}(hg:g∈Δ): ad Δ (Y g)={g}:=by
 simpa[dM] using dq hΔ hg 1 (by simp[dM])
lemma dD{d:Nat}{Δ:List (V d)}(hΔ:O Δ){g:V d} (hg:g∈Δ) (w:ae d) (hgm:g∈ad Δ w):
 ad Δ (Y g*w)=((ad Δ w).erase g).image (ac g):=by
 have hb:=dq hΔ hg (Y g*w) (db hΔ hg hgm);rw[bL] at hb
 rw[hb,erase_insert fun h=>by
  obtain⟨β,hβ,e⟩:=mem_image.1 h;exact fH hΔ hg (bk hβ) e,
  image_image]
 simp[Function.comp_def,aM (hΔ.aF hg)]
lemma dN{Δ:List (V d)}(hΔ:O Δ){g:V d} (hg:g∈Δ) {w:ae d} (hgm:g∈ad Δ w) {β:V d}:
 β∈ad Δ (Y g*w)↔ac g β≠g/\ac g β∈ad Δ w:=by
 rw[dD hΔ hg w hgm,<-mem_erase]
 conv_lhs=>rw[<-aM (hΔ.aF hg) β]
 exact(eR (hΔ.aF hg)).mem_finset_image
lemma fJ{d:Nat}{Δ:List (V d)}(hΔ:O Δ){g:V d} (hg:g∈Δ) (w:ae d) (hgm:g∈ad Δ w):
 (ad Δ (Y g*w)).card+1=(ad Δ w).card:=by
 rw[dD hΔ hg w hgm,card_image_of_injective _ (eR (hΔ.aF hg)),card_erase_add_one hgm]
lemma gV{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {w:ae d} (hg:g∈ad (g :: Δ') w):
 (ad (Δ' ++ [g]) (Y g*w)).card<(ad (g :: Δ') w).card:=by
 rw[aP (a4 g Δ').symm,<-fJ hΔ List.mem_cons_self w hg];exact Nat.lt_succ_self _
lemma ii{d:Nat}{Δ:List (V d)}(hΔ:O Δ)
 {w:ae d} (hne:(ad Δ w).Nonempty):∃ g∈Δ,g∈ad Δ w:=by
 obtain⟨β,hβ⟩:=hne
 generalize hn:(wt β).toNat=n
 induction n using Nat.strong_induction_on generalizing β with | h n ih=>
 by_cases hm:β∈Δ
 · exact⟨β,hm,hβ⟩
 · obtain⟨g,hg,_,hs⟩:=ic hΔ (bk hβ) hm
   by_cases hgi:g∈ad Δ w
   · exact⟨g,hg,hgi⟩
   · have hwg:=(jR ((w⁻¹.2 g g).trans (hΔ.aF hg))).resolve_right fun h=>
      hgi (aw.2 ⟨aT hΔ hg,h⟩)
     have hws:=(jR ((w⁻¹.2 _ _).trans (dA hs))).resolve_left fun hp=>by
      have:=cZ (aw.1 hβ).2
      rw[show β=g+(β - g) by abel,map_add,neg_add,dK,eQ,eQ] at this
      linarith[show 0< wt (w.1.symm g) from cZ hwg,show 0< wt (w.1.symm (β - g)) from cZ hp]
     have:wt (β - g)=wt β - wt g:=by simp[sub_eq_add_neg,dK,eQ]
     have:=cZ (hΔ.1 g hg);have:=fG hs
     exact ih _ (by omega) _ (aw.2 ⟨hs,hws⟩) rfl
lemma ij{d:Nat}{Δ:List (V d)}(hΔ:O Δ){w:ae d} (hw:w∈ar Δ) (hemp:ad Δ w=∅):w=1:=by
 have hstep (L:List (V d)) (hL:∀ g∈L,g∈Δ) {β} (hi:β∈ad Δ (L.map Y).prod):
  ∃ M:List (V d),M.length< L.length/\(∀ x∈M,x∈Δ)/\Y β*(L.map Y).prod=(M.map Y).prod:=by
  induction L generalizing β with
  | nil=>simp[dM] at hi
  | cons h L ih=>
   have hh:=hL h List.mem_cons_self;have hL':=fun x hx=>hL x (mem_cons_of_mem _ hx)
   by_cases e:β=h
   · exact⟨L,Nat.lt_succ_self _,hL',by simp[e,bL]⟩
   · obtain⟨hβ,hn⟩:=aw.1 hi
     change -(((L.map Y).prod).1.symm ((Y h).1.symm β))∈posRoots d at hn;rw[fp (hΔ.aF hh)] at hn
     obtain⟨M,hlt,hM,heq⟩:=ih hL' (aw.2 ⟨aX hΔ hh hβ e,hn⟩)
     refine⟨h :: M,Nat.succ_lt_succ hlt,List.forall_mem_cons.2 ⟨hh,hM⟩,?_⟩
     simp only[List.map_cons,List.prod_cons,<-heq,fF (hΔ.aF hh) (dA hβ),mul_assoc,bL]
 obtain⟨L,hL,he⟩:=ig hw;rw[<-he] at hemp ⊢;clear he hw
 generalize hn:L.length=n
 induction n using Nat.strong_induction_on generalizing L with | h n ih=>
 cases L with
 | nil=>rfl
 | cons g L=>
  have hL':=fun x hx=>hL x (mem_cons_of_mem _ hx)
  have hgi:g∈ad Δ (L.map Y).prod:=by
   by_contra hgn
   simp only[List.map_cons,List.prod_cons] at hemp
   simpa[hemp] using fI hΔ (hL g List.mem_cons_self) hgn
  obtain⟨M,hlt,hM,heq⟩:=hstep L hL' hgi;simp only[List.map_cons,List.prod_cons] at hemp ⊢
  exact heq.trans (ih _ (by simp[<-hn];omega) M (heq▸hemp) hM rfl)
lemma d4{d:Nat}{Δ:List (V d)}(hΔ:O Δ){a b:ae d}
 (ha:a∈ar Δ) (hb:b∈ar Δ) (heq:ad Δ a=ad Δ b):a=b:=by
 refine eq_of_inv_mul_eq_one <| ij hΔ ((ar Δ).mul_mem ((ar Δ).inv_mem ha) hb) ?_
 ext β;simp only[aw,notMem_empty,iff_false];rintro⟨hβ,hn⟩
 change -(b.1.symm (a.1 β))∈posRoots d at hn;rcases dB hΔ ha hβ with hp | hnp
 · have:=(aw.1 (heq▸aw.2 ⟨hp,hn⟩)).2
   exact be (aS hβ) (by simpa using this)
 · have:=(aw.1 (heq▸aw.2 ⟨hnp,by simpa using aS hβ⟩)).2
   rw[map_neg,neg_neg] at this;exact be this hn
lemma jU{K:List (V d)}(hK:O K)(w:ae d): ∃ u∈ar K,ad K u=ad K w:=by
 induction hn:(ad K w).card generalizing w with
 | zero=>exact⟨1,(ar K).one_mem,by rw[dM,card_eq_zero.1 hn]⟩
 | succ n ih=>
  obtain⟨g,hg,hgi⟩:=ii hK (card_pos.1 (by omega:0<(ad K w).card))
  have:=fJ hK hg w hgi
  obtain⟨u,hu,hui⟩:=ih (Y g*w) (by omega)
  have hgn:=db hK hg hgi;refine⟨Y g*u,(ar K).mul_mem (cI hg) hu,?_⟩
  have h2:=dq hK hg (Y g*w) hgn;rw[bL] at h2;rw[dq hK hg u (hui▸hgn),hui,h2]
def aD{d:Nat}(K:List (V d))(w:ae d):ae d:=if hK:O K then (jU hK w).choose else 1
lemma bE{d:Nat}{K:List (V d)}(hK:O K)(w:ae d):
 aD K w∈ar K:=by rw[aD,dif_pos hK];exact(jU hK w).choose_spec.1
lemma a6{d:Nat}{K:List (V d)}(hK:O K)(w:ae d): ad K (aD K w)=ad K w:=by
 rw[aD,dif_pos hK];exact(jU hK w).choose_spec.2
lemma fK{K:List (V d)}(hK:O K){w:ae d} (hw:w∈ar K):aD K w=w:=d4 hK (bE hK w) hw (a6 hK w)
lemma jV{K₁ K₂:List (V d)}(hK₁:O K₁)(hp:K₁.Perm K₂) (w:ae d):aD K₁ w=aD K₂ w:=
 d4 hK₁ (bE hK₁ w) (fb hp▸bE (hK₁.perm hp) w)
  (by rw[a6 hK₁,aP hp,<-a6 (hK₁.perm hp),aP hp])
lemma ef{d:Nat}{Δ K:List (V d)}(hΔ:O Δ)(hK:O K)
 (hsub:∀ g∈K,g∈Δ) {u:ae d} (hu:u∈ar K):ad Δ u=ad K u:=by
 refine Finset.Subset.antisymm ?_ (dC hsub _)
 induction hn:(ad K u).card generalizing u with
 | zero=>simp[ij hK hu (card_eq_zero.1 hn),dM]
 | succ n ih=>
  obtain⟨g,hg,hgi⟩:=ii hK (card_pos.1 (by omega:0<(ad K u).card))
  have:=fJ hK hg u hgi
  have hih:=ih ((ar K).mul_mem (cI hg) hu) (by omega)
  have hgn:=db hK hg hgi;have h1:=dq hΔ (hsub g hg) (Y g*u) (mt (hih ·) hgn)
  have h2:=dq hK hg (Y g*u) hgn;rw[bL] at h1 h2;rw[h1,h2]
  exact insert_subset_insert g (image_subset_image hih)
def ap{d:Nat}(Δ:List (V d))(a b:ae d):Prop:=ad Δ a⊆ad Δ b
lemma ap.refl{d:Nat}(Δ:List (V d))(a:ae d):ap Δ a a:=Finset.Subset.rfl
lemma ap.trans{d:Nat}{Δ:List (V d)}{a b c:ae d}
 (h₁:ap Δ a b) (h₂:ap Δ b c):ap Δ a c:=Finset.Subset.trans h₁ h₂
lemma ap.antisymm{d:Nat}{Δ:List (V d)}(hΔ:O Δ){a b:ae d}
 (ha:a∈ar Δ) (hb:b∈ar Δ) (h₁:ap Δ a b) (h₂:ap Δ b a):a=b:=
 d4 hΔ ha hb (Finset.Subset.antisymm h₁ h₂)
lemma dr{d:Nat}{Δ₁ Δ₂:List (V d)}(hp:Δ₁.Perm Δ₂){a b:ae d}:
 ap Δ₁ a b↔ap Δ₂ a b:=by simp[ap,aP hp]
lemma d5{Δ:List (V d)}(hΔ:O Δ){g:V d}(hg:g∈Δ) {a b:ae d} (ha:g∈ad Δ a) (hb:g∈ad Δ b):
 ap Δ (Y g*a) (Y g*b)↔ap Δ a b:=by
 simp only[ap,dD hΔ hg a ha,dD hΔ hg b hb,image_subset_image_iff (eR (hΔ.aF hg))]
 exact⟨fun h β hβ=>(eq_or_ne β g).elim (· ▸hb) fun e=>
  Finset.mem_of_mem_erase (h (mem_erase.2 ⟨e,hβ⟩)),erase_subset_erase g⟩
lemma fL{Δ K:List (V d)}(hΔ:O Δ)(hK:O K) (hsub:∀ g∈K,g∈Δ) {a:ae d} (ha:a∈ar K) (w:ae d):
 ap Δ a w↔ap K a (aD K w):=by
 rw[ap,ap,ef hΔ hK hsub ha,a6 hK]
 exact⟨fun h β hβ=>b6 (h hβ) (bk hβ),fun h=>h.trans (dC hsub w)⟩
lemma dt{d:Nat}{Δ:List (V d)}(hΔ:O Δ){w:ae d}
 (hw:w∈ar Δ) {h:V d} (hh:h∈Δ) (hdesc: -(w.1 h)∈posRoots d):
 ad Δ (w*Y h)=(ad Δ w).erase (-(w.1 h)):=by
 have hhd:=hΔ.aF hh
 have hsym (β:V d): -((w*Y h).1.symm β)=ac h (-(w.1.symm β)):=by
  change -((Y h).1.symm (w.1.symm β))=_;rw[fp hhd,b8]
 ext β;simp only[aw,mem_erase,hsym]
 refine⟨fun⟨hβ,hn⟩=> ?_,fun⟨hne,hβ,hn⟩=>⟨hβ,aS <| aX hΔ hh
  (k7 hΔ ((ar Δ).inv_mem hw) hβ hn) fun e=>
   hne (by simpa[neg_eq_iff_eq_neg] using congrArg w.1 e)⟩⟩
 refine⟨by
  rintro rfl;exact be (hΔ.1 h hh) (by simpa[bI hhd] using hn),
  hβ,?_⟩
 rcases dB hΔ ((ar Δ).inv_mem hw) hβ with hp | hnp
 · rw[b8] at hn
   exact(be (aS <| aX hΔ hh hp fun e=>be (aS hβ) (by simpa[<-e] using hdesc)) hn).elim
 · exact aS hnp
def b4{d:Nat}(w:ae d)(h:V d):Prop:= -(w.1 h)∈posRoots d
lemma gW{Δ:List (V d)}(hΔ:O Δ){w:ae d}
 (hw:w∈ar Δ) {h:V d} (hh:h∈Δ) (hd:b4 w h): -(w.1 h)∈ad Δ w:=
 aw.2 ⟨k7 hΔ hw (aT hΔ hh) hd,by simpa using hΔ.1 h hh⟩
lemma i3{Δ:List (V d)}(hΔ:O Δ){w:ae d} (hw:w∈ar Δ) {g h:V d} (hg:g∈Δ) (hh:h∈Δ)
 (hd:b4 w h) (hne:w*Y h≠Y g*w):
 b4 (Y g*w) h:=by
 change -((Y g).1 (w.1 h))∈posRoots d;rw[b5 (hΔ.aF hg),<-b8]
 refine aS (aX hΔ hg (bk (gW hΔ hw hh hd)) fun e=>hne ?_)
 simpa[mul_assoc,neg_eq_iff_eq_neg.1 e,ib] using congrArg (· *w) (gd w (hΔ.aF hh))
def dO(Δ:List (V d))(w:ae d):Nat:=Δ.length*((posRoots d).card+1)+(ad Δ w).card+1
def gf{α:Sort*}(nil:ae d->α) (mem:V d->List (V d)->ae d->α->α)
 (nmem:V d->List (V d)->ae d->(ae d->α)->α):Nat->List (V d)->ae d->α
 | 0,_,w | _+1,[],w=>nil w
 | n+1,g :: Δ',w=>
  if O (g :: Δ')/\g∈ad (g :: Δ') w then
   mem g Δ' w (gf nil mem nmem n (Δ' ++ [g]) (Y g*w))
  else nmem g Δ' w (gf nil mem nmem n Δ')
def eG{α:Sort*}(nil:ae d->α) (mem:V d->List (V d)->ae d->α->α)
 (nmem:V d->List (V d)->ae d->(ae d->α)->α) (Δ:List (V d)) (w:ae d):α:=
 gf nil mem nmem (dO Δ w) Δ w
lemma i4{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {w:ae d} (hg:g∈ad (g :: Δ') w):
 dO (Δ' ++ [g]) (Y g*w)< dO (g :: Δ') w:=by
 have:=gV hΔ hg
 rw[dO,dO,show (Δ' ++ [g]).length=(g :: Δ').length by simp];omega
lemma i5(g:V d)(Δ':List (V d))(u w:ae d): dO Δ' u< dO (g :: Δ') w:=by
 have:(ad Δ' u).card<=(posRoots d).card:=
  card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
 simp only[dO,length_cons];nlinarith
lemma lc{α:Sort*}(nil:ae d->α) (mem:V d->List (V d)->ae d->α->α)
 (nmem:V d->List (V d)->ae d->(ae d->α)->α)
 (hn:∀ g Δ' w (f₁ f₂:ae d->α),(∀ u,f₁ u=f₂ u)->nmem g Δ' w f₁=nmem g Δ' w f₂):
 ∀ k Δ w,dO Δ w<= k->gf nil mem nmem k Δ w=eG nil mem nmem Δ w:=by
 intro k;induction k using Nat.strong_induction_on with | h k ih=>
 intro Δ w hle;obtain⟨k,rfl⟩:∃ k',k=k'+1:=⟨k-1,by simp[dO] at hle;omega⟩
 obtain⟨f,hf⟩:∃ f',dO Δ w=f'+1:=⟨_,rfl⟩;rw[eG,hf];cases Δ with
 | nil=>rfl
 | cons g Δ'=>
  simp only[gf];split_ifs with h
  · have:=i4 h.1 h.2
    rw[ih k (by omega) _ _ (by omega),ih f (by omega) _ _ (by omega)]
  · refine hn g Δ' w _ _ fun u=> ?_
    have:=i5 g Δ' u w
    rw[ih k (by omega) _ _ (by omega),ih f (by omega) _ _ (by omega)]
lemma i6{α:Sort*}(nil:ae d->α) (mem:V d->List (V d)->ae d->α->α)
 (nmem:V d->List (V d)->ae d->(ae d->α)->α)
 (hn:∀ g Δ' w (f₁ f₂:ae d->α),(∀ u,f₁ u=f₂ u)->nmem g Δ' w f₁=nmem g Δ' w f₂)
 {g:V d} {Δ':List (V d)} (hΔ:O (g :: Δ')) {w:ae d}
 (hg:g∈ad (g :: Δ') w):
 eG nil mem nmem (g :: Δ') w= mem g Δ' w (eG nil mem nmem (Δ' ++ [g]) (Y g*w)):=by
 conv_lhs=>unfold eG dO
 rw[gf,if_pos ⟨hΔ,hg⟩,lc nil mem nmem hn _ _ _ (Nat.le_of_lt_succ (i4 hΔ hg))]
lemma i7{α:Sort*}(nil:ae d->α) (mem:V d->List (V d)->ae d->α->α)
 (nmem:V d->List (V d)->ae d->(ae d->α)->α)
 (hn:∀ g Δ' w (f₁ f₂:ae d->α),(∀ u,f₁ u=f₂ u)->nmem g Δ' w f₁=nmem g Δ' w f₂)
 {g:V d} {Δ':List (V d)} {w:ae d} (hg:g∉ad (g :: Δ') w):
 eG nil mem nmem (g :: Δ') w=nmem g Δ' w (eG nil mem nmem Δ'):=by
 conv_lhs=>unfold eG dO
 rw[gf,if_neg fun h=>hg h.2]
 exact hn g Δ' w _ _ fun u=>lc nil mem nmem hn _ _ _ (Nat.le_of_lt_succ (i5 g Δ' u w))
lemma cv{d:Nat}(P:List (V d)->ae d->Prop)(hnil:∀ w,P [] w)
 (hmem:∀ g Δ' w,O (g :: Δ')->g∈ad (g :: Δ') w->P (Δ' ++ [g]) (Y g*w)->P (g :: Δ') w)
 (hnmem:∀ g Δ' w,O (g :: Δ')->g∉ad (g :: Δ') w->(∀ u,P Δ' u)->P (g :: Δ') w):
 ∀ Δ w,O Δ->P Δ w:=by
 intro Δ w hΔ;generalize hk:dO Δ w=k
 induction k using Nat.strong_induction_on generalizing Δ w with | h k ih=>
 cases Δ with
 | nil=>exact hnil w
 | cons g Δ'=>
  by_cases hg:g∈ad (g :: Δ') w
  · exact hmem g Δ' w hΔ hg (ih _ (hk▸i4 hΔ hg) _ _ hΔ.rotate rfl)
  · exact hnmem g Δ' w hΔ hg fun u=>ih _ (hk▸i5 g Δ' u w) Δ' u hΔ.tail rfl
def ao{d:Nat}:List (V d)->ae d->Prop:=eG (· =1) (fun _ _ _ r=>r) (fun _ _ w f=>f w)
lemma fr{d:Nat}(w:ae d):ao ([]:List (V d)) w↔w=1:=Iff.rfl
lemma bg{d:Nat}{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {w:ae d} (hgm:g∈ad (g :: Δ') w):
 ao (g :: Δ') w↔ao (Δ' ++ [g]) (Y g*w):=
 iff_of_eq <| i6 _ _ _ (fun _ _ w _ _ h=>h w) hΔ hgm
lemma bh{d:Nat}{g:V d}{Δ':List (V d)}(_:O (g :: Δ'))
 {w:ae d} (hgn:g∉ad (g :: Δ') w):ao (g :: Δ') w↔ao Δ' w:=
 iff_of_eq <| i7 _ _ _ (fun _ _ w _ _ h=>h w) hgn
lemma i8{d:Nat}(Δ:List (V d))(hΔ:O Δ):ao Δ (1:ae d):=by
 induction Δ with
 | nil=>rfl
 | cons _ _ ih=>exact(bh hΔ (by simp[dM])).2 (ih hΔ.tail)
lemma a5{d:Nat}(Δ:List (V d))(w:ae d)(hΔ:O Δ): ao Δ w->w∈ar Δ:=by
 refine cv (fun Δ w=>ao Δ w->w∈ar Δ) (fun _ h=>h▸(ar []).one_mem)
  (fun g Δ' w hΔ hg ih hs=>by
   have:=(ar (g :: Δ')).mul_mem (cI List.mem_cons_self)
    ((fb (a4 g Δ')).symm▸ih ((bg hΔ hg).1 hs))
   rwa[bL] at this)
  (fun g _ w hΔ hg ih hs=>dZ (fun _=>mem_cons_of_mem g) (ih w ((bh hΔ hg).1 hs))) Δ w hΔ
lemma cg{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 {u:ae d} (hu:u∈ar Δ'):ad (g :: Δ') u=ad Δ' u:=
 ef hΔ hΔ.tail (fun _=>mem_cons_of_mem g) hu
def bl{d:Nat}:List (V d)->ae d->ae d:=
 eG (fun _=>1) (fun g _ _ r=>Y g*r) (fun _ Δ' w f=>f (aD Δ' w))
lemma i9{d:Nat}(w:ae d):bl ([]:List (V d)) w=1:=rfl
lemma dP{d:Nat}{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {w:ae d} (hg:g∈ad (g :: Δ') w):
 bl (g :: Δ') w=Y g*bl (Δ' ++ [g]) (Y g*w):=
 i6 _ _ (fun _ Δ' w f=>f (aD Δ' w)) (fun _ _ _ _ _ h=>h _) hΔ hg
lemma dE{d:Nat}{g:V d}{Δ':List (V d)}(_:O (g :: Δ'))
 {w:ae d} (hg:g∉ad (g :: Δ') w):bl (g :: Δ') w=bl Δ' (aD Δ' w):=
 i7 _ _ (fun _ Δ' w f=>f (aD Δ' w)) (fun _ _ _ _ _ h=>h _) hg
lemma ld(Δ:List (V d))(w:ae d)(hΔ:O Δ): ao Δ (bl Δ w)/\ap Δ (bl Δ w) w:=by
 refine cv (fun Δ w=>ao Δ (bl Δ w)/\ap Δ (bl Δ w) w)
  (fun _=>⟨rfl,by simp[i9,ap,dM]⟩) (fun g Δ' w hΔ hg ih=> ?_)
  (fun g Δ' w hΔ hg ih=> ?_) Δ w hΔ
 · rw[dP hΔ hg]
   have hle':=(dr (a4 g Δ').symm).1 ih.2
   have hgm:=fI hΔ List.mem_cons_self (mt (hle' ·) (db hΔ List.mem_cons_self hg))
   exact⟨(bg hΔ hgm).2 (by rw[bL];exact ih.1),by rwa[<-d5 hΔ List.mem_cons_self hgm hg,bL]⟩
 · obtain⟨hs,hle⟩:=ih (aD Δ' w)
   have hle':=(fL hΔ hΔ.tail (fun _=>mem_cons_of_mem g) (a5 Δ' _ hΔ.tail hs) w).2 hle
   rw[dE hΔ hg];exact⟨(bh hΔ (mt (hle' ·) hg)).2 hs,hle'⟩
lemma fs{d:Nat}{Δ:List (V d)}(hΔ:O Δ)(w:ae d): ao Δ (bl Δ w):=(ld Δ w hΔ).1
lemma eH{d:Nat}{Δ:List (V d)}(hΔ:O Δ)(w:ae d): ap Δ (bl Δ w) w:=(ld Δ w hΔ).2
lemma lf{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {w:ae d} (hg:g∈ad (g :: Δ') w):
 g∉ad (g :: Δ') (bl (Δ' ++ [g]) (Y g*w)):=
 mt ((dr (a4 g Δ').symm).1 (eH hΔ.rotate _) ·) (db hΔ List.mem_cons_self hg)
lemma ik{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 {w:ae d} (hg:g∈ad (g :: Δ') w):g∈ad (g :: Δ') (bl (g :: Δ') w):=by
 rw[dP hΔ hg];exact fI hΔ List.mem_cons_self (lf hΔ hg)
lemma fd{Δ:List (V d)}(hΔ:O Δ){w:ae d}: ao Δ w->bl Δ w=w:=by
 refine cv (fun Δ w=>ao Δ w->bl Δ w=w) (fun _ h=>h.symm) (fun g _ w hΔ hg ih hs=>by
   rw[dP hΔ hg,ih ((bg hΔ hg).1 hs),bL])
  (fun _ Δ' w hΔ hg ih hs=>by
   have hs':=(bh hΔ hg).1 hs
   rw[dE hΔ hg,fK hΔ.tail (a5 Δ' w hΔ.tail hs'),ih w hs']) Δ w hΔ
lemma jW{d:Nat}{Δ:List (V d)}(hΔ:O Δ){u:ae d}
 (hu:u∈ar Δ) {h:V d} (hh:h∈Δ) (hpos:u.1 h∈posRoots d):
 ad Δ (u*Y h)=insert (u.1 h) (ad Δ u):=by
 have he: -((u*Y h).1 h)=u.1 h:=by
  change -(u.1 ((Y h).1 h))=_;rw[b5 (hΔ.aF hh),bI (hΔ.aF hh),map_neg,neg_neg]
 have hu':=(ar Δ).mul_mem hu (cI hh);have hm:=gW hΔ hu' hh (show b4 _ h by rwa[b4,he])
 have her:=dt hΔ hu' hh (he.symm▸hpos)
 rw[mul_assoc,dn,mul_one,he] at her;rw[her,insert_erase (he▸hm)]
def ag{d:Nat}(Δ:List (V d))(v g:V d):Int:=
 if h:O Δ/\∃ f:V d->Int,v=∑ x∈Δ.toFinset,f x•x then
  if g∈Δ then h.2.choose g else 0
 else 0
lemma cV{d:Nat}{Δ:List (V d)}(hΔ:O Δ){v:V d}{f:V d->Int}
 (hf:v=∑ x∈Δ.toFinset,f x•x) {g:V d} (hg:g∈Δ):ag Δ v g=f g:=by
 have hx:∃ f':V d->Int,v=∑ x∈Δ.toFinset,f' x•x:=⟨f,hf⟩
 rw[ag,dif_pos ⟨hΔ,hx⟩,if_pos hg]
 exact sub_eq_zero.1 <| hΔ.k6 (fun x=>hx.choose x - f x)
  (by simp only[sub_smul,sum_sub_distrib,<-hx.choose_spec,<-hf,sub_self]) g hg
lemma ci{d:Nat}{Δ:List (V d)}(hΔ:O Δ){g h:V d}
 (hg:g∈Δ) (hh:h∈Δ):ag Δ g h=if h=g then 1 else 0:=
 cV hΔ (f:=fun x=>if x=g then 1 else 0) (by simp[ite_smul,mem_toFinset.2 hg]) hh
lemma dQ{Δ:List (V d)}(hΔ:O Δ){g:V d}(hg:g∈Δ): ag Δ g g=1:=by simp[ci hΔ hg hg]
def aB{d:Nat}(Δ:List (V d))(v:V d):Prop:= ∃ f:V d->Int,v=∑ x∈Δ.toFinset,f x•x
lemma az{d:Nat}{Δ:List (V d)}{g:V d}(hg:g∈Δ):aB Δ g:=
 ⟨fun x=>if x=g then 1 else 0,by simp[ite_smul,mem_toFinset.2 hg]⟩
lemma af{d:Nat}{Δ:List (V d)}{β:V d}(hβ:β∈aa Δ):aB Δ β:=
 let ⟨_,f,hf⟩:=aH.1 hβ;⟨fun x=>f x,hf⟩
lemma ft{d:Nat}{Δ:List (V d)}{v:V d}:aB Δ v->aB Δ (-v):=
 fun⟨f,hf⟩=>⟨fun x=> -f x,by simp[hf,<-sum_neg_distrib]⟩
lemma nA{Δ:List (V d)}{u v:V d}:aB Δ u->aB Δ v->aB Δ (u+v):=
 fun⟨f₁,h₁⟩ ⟨f₂,h₂⟩=>⟨fun x=>f₁ x+f₂ x,by simp[h₁,h₂,add_smul,sum_add_distrib]⟩
lemma gg{d:Nat}{α:Type*}{Δ:List (V d)}(s:Finset α)(f:α->V d)
 (hf:∀ a∈s,aB Δ (f a)):aB Δ (∑ a∈s,f a):=
 Finset.sum_induction f (aB Δ) (fun _ _=>nA) ⟨0,by simp⟩ hf
lemma jX{d:Nat}{Δ:List (V d)}{u v:V d}:aB Δ u->aB Δ v->aB Δ (u-v):=
 fun⟨f₁,h₁⟩ ⟨f₂,h₂⟩=>⟨fun x=>f₁ x - f₂ x,by simp[h₁,h₂,sub_smul,sum_sub_distrib]⟩
lemma dc{d:Nat}{Δ:List (V d)}(c:Int){v:V d}:aB Δ v->aB Δ (c•v):=
 fun⟨f,hf⟩=>⟨fun x=>c*f x,by simp[hf,Finset.smul_sum,mul_smul]⟩
lemma eI{Δ:List (V d)}{g v:V d}(hg:g∈Δ)(hv:aB Δ v): aB Δ (ac g v):=jX hv (dc _ (az hg))
lemma dd{d:Nat}{Δ₁ Δ₂:List (V d)}(hs:∀ x∈Δ₁,x∈Δ₂){v:V d}:
 aB Δ₁ v->aB Δ₂ v:=fun⟨f,hf⟩=>
 ⟨fun x=>if x∈Δ₁.toFinset then f x else 0,by
  rw[hf,<-sum_subset (fun x hx=>mem_toFinset.2 (hs x (mem_toFinset.1 hx))) fun x _ hx=>by simp[hx]]
  exact sum_congr rfl fun x hx=>by simp[hx]⟩
lemma cw{d:Nat}{Δ:List (V d)}(hΔ:O Δ){v:V d} (hv:aB Δ v):v=∑ x∈Δ.toFinset,ag Δ v x•x:=by
 obtain⟨f,hf⟩:=hv;conv_lhs=>rw[hf]
 exact sum_congr rfl fun x hx=>by rw[cV hΔ hf (mem_toFinset.1 hx)]
lemma gX{d:Nat}{Δ:List (V d)}(hΔ:O Δ){v:V d}(hv:aB Δ v)
 {g:V d} (hg:g∈Δ):ag Δ (-v) g= -ag Δ v g:=by
 obtain⟨f,hf⟩:=hv;rw[cV hΔ (f:=fun x=> -f x) (by simp[hf,<-sum_neg_distrib]) hg,cV hΔ hf hg]
lemma fN{d:Nat}{Δ:List (V d)}(hΔ:O Δ){u v:V d} (hu:aB Δ u) (hv:aB Δ v) {g:V d} (hg:g∈Δ):
 ag Δ (u-v) g=ag Δ u g-ag Δ v g:=by
 obtain⟨f₁,h₁⟩:=hu;obtain⟨f₂,h₂⟩:=hv
 rw[cV hΔ (f:=fun x=>f₁ x - f₂ x) (by simp[h₁,h₂,sub_smul,sum_sub_distrib]) hg,
  cV hΔ h₁ hg,cV hΔ h₂ hg]
lemma cm{d:Nat}{Δ:List (V d)}(hΔ:O Δ){u v:V d} (hu:aB Δ u) (hv:aB Δ v) {g:V d} (hg:g∈Δ):
 ag Δ (u+v) g=ag Δ u g+ag Δ v g:=by
 simpa[sub_eq_add_neg,gX hΔ hv hg] using fN hΔ hu (ft hv) hg
lemma eT{d:Nat}{Δ:List (V d)}(hΔ:O Δ)(c:Int){v:V d}
 (hv:aB Δ v) {g:V d} (hg:g∈Δ):ag Δ (c•v) g=c*ag Δ v g:=by
 obtain⟨f,hf⟩:=hv
 rw[cV hΔ (f:=fun x=>c*f x) (by simp[hf,Finset.smul_sum,mul_smul]) hg,cV hΔ hf hg]
lemma nB{ι:Type*}{Δ:List (V d)}(hΔ:O Δ)(s:Finset ι)
 (f:ι->V d) (hf:∀ i∈s,aB Δ (f i)) {g:V d} (hg:g∈Δ):
 ag Δ (∑ i∈s,f i) g=∑ i∈s,ag Δ (f i) g:=by
 induction s using Finset.induction_on with
 | empty=>exact cV hΔ (f:=fun _=>0) (by simp) hg
 | insert a s ha ih=>
  have hs:=fun i hi=>hf i (mem_insert_of_mem hi)
  rw[sum_insert ha,sum_insert ha,cm hΔ (hf a (Finset.mem_insert_self a s)) (gg s f hs) hg,ih hs]
lemma il{Δ:List (V d)}(hΔ:O Δ){g v h:V d} (hg:g∈Δ) (hv:aB Δ v) (hh:h∈Δ):
 ag Δ (ac g v) h=ag Δ v h-if h=g then dot g v else 0:=by
 rw[ac,fN hΔ hv (dc _ (az hg)) hh,eT hΔ _ (az hg) hh,ci hΔ hg hh];split_ifs<;>simp
lemma cO{d:Nat}{Δ₁ Δ₂:List (V d)}(h₁:O Δ₁)(hp:Δ₁.Perm Δ₂)
 {v:V d} (hv:aB Δ₁ v) {g:V d} (hg:g∈Δ₁):ag Δ₂ v g=ag Δ₁ v g:=by
 obtain⟨f,hf⟩:=hv;have ht:Δ₁.toFinset=Δ₂.toFinset:=by ext;simp[hp.mem_iff]
 rw[cV h₁ hf hg,cV (h₁.perm hp) (ht▸hf) (hp.subset hg)]
lemma fu{K Δ:List (V d)}(hΔ:O Δ)(hs:K.Sublist Δ) {w:V d} (hw:aB K w) {x:V d} (hx:x∈Δ):
 ag Δ w x=if x∈K then ag K w x else 0:=by
 obtain⟨f,hf⟩:=hw
 have hF:w=∑ y∈Δ.toFinset,(if y∈K then f y else 0)•y:=by
  rw[hf,<-sum_subset (fun y hy=>mem_toFinset.2 (hs.subset (mem_toFinset.1 hy)))
   fun y _ hyn=>by simp[mt mem_toFinset.2 hyn]]
  exact sum_congr rfl fun y hy=>by simp[mem_toFinset.1 hy]
 rw[cV hΔ hF hx];split_ifs with h
 · exact(cV (hΔ.sublist hs) hf h).symm
 · rfl
lemma bT{d:Nat}{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {v:V d} (hv:aB Δ' v):
 ag (g :: Δ') v g=0/\∀ x∈Δ',ag (g :: Δ') v x=ag Δ' v x:=
 have hs:=sublist_cons_self g Δ'
 ⟨by
  simp[fu hΔ hs hv List.mem_cons_self,hΔ.a8],
  fun x hx=>by simp[fu hΔ hs hv (mem_cons_of_mem g hx),hx]⟩
lemma fP{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {β:V d} (hβ:β∈aa Δ'):β≠g:=fun e=>by
 have:=(bT hΔ (af (e▸hβ))).1
 simp[dQ hΔ List.mem_cons_self] at this
lemma bn{d:Nat}{Δ:List (V d)}(hΔ:O Δ){β:V d}
 (hβ:β∈aa Δ) {g:V d} (hg:g∈Δ):0<= ag Δ β g:=by
 obtain⟨_,f,hf⟩:=aH.1 hβ;rw[cV hΔ hf hg];exact Nat.cast_nonneg _
lemma c3{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 {β:V d} (hβ:β∈aa (g :: Δ')) (h0:ag (g :: Δ') β g=0):β∈aa Δ':=by
 obtain⟨hp,f,hf⟩:=aH.1 hβ
 have:f g=0:=by exact_mod_cast (cV hΔ hf List.mem_cons_self).symm.trans h0
 exact aH.2 ⟨hp,f,by simpa[toFinset_cons,sum_insert (mt mem_toFinset.1 hΔ.a8),this] using hf⟩
lemma gY{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {v:V d} (hv:aB (g :: Δ') v):
 dot g v=2*ag (g :: Δ') v g+∑ h∈Δ'.toFinset,ag (g :: Δ') v h*dot g h:=by
 conv_lhs=>rw[cw hΔ hv]
 rw[toFinset_cons,sum_insert (mt mem_toFinset.1 hΔ.a8),cd,cY,hΔ.ax,mul_comm,aL,ee]
 exact congrArg _ (sum_congr rfl fun _ _=>by rw[eF,aL])
lemma jY{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {β:V d} (hβ:β∈aa Δ'):dot g β<=0:=by
 rw[cw hΔ.tail (af hβ),aL,ee];refine sum_nonpos fun h hh=> ?_
 have hh':=mem_toFinset.1 hh;rw[eF,aL]
 exact mul_nonpos_of_nonneg_of_nonpos (bn hΔ.tail hβ hh')
  (hΔ.fa List.mem_cons_self (mem_cons_of_mem g hh') fun e=>hΔ.a8 (e▸hh'))
def bF:List (V d)->(V d->Int)->(V d->Int)->Int
 | [],_,_=>0
 | g :: Δ',a,b=>a g*b g+b g*(∑ h∈Δ'.toFinset,a h*dot h g)+bF Δ' a b
def aC{d:Nat}(Δ:List (V d))(u v:V d):Int:=bF Δ (ag Δ u) (ag Δ v)
def bK(Δ:List (V d))(u v:V d):Int:=aC Δ v u-aC Δ u v
lemma jZ(L:List (V d))(b:V d->Int): bF L (fun _=>0) b=0:=by induction L<;>simp[bF, *]
lemma j0(L:List (V d))(a:V d->Int): bF L a (fun _=>0)=0:=by induction L<;>simp[bF, *]
lemma ek(L:List (V d)){a₁ a₂ b₁ b₂:V d->Int}
 (ha:∀ x∈L,a₁ x=a₂ x) (hb:∀ x∈L,b₁ x=b₂ x):
 bF L a₁ b₁=bF L a₂ b₂:=by
 induction L with
 | nil=>rfl
 | cons g L ih=>
  simp only[bF,ha g List.mem_cons_self,hb g List.mem_cons_self,
   ih (fun x hx=>ha x (mem_cons_of_mem g hx)) (fun x hx=>hb x (mem_cons_of_mem g hx))]
  have hs:∑ h∈L.toFinset,a₁ h*dot h g=∑ h∈L.toFinset,a₂ h*dot h g:=
   sum_congr rfl fun h hh=>by rw[ha h (mem_cons_of_mem g (mem_toFinset.1 hh))]
  rw[hs]
lemma ja{L:List (V d)}(hnd:L.Nodup){g:V d} (hgn:g∉L) (a b:V d->Int): bF (L ++ [g]) a b=
  bF L a b+a g*b g+a g*(∑ h∈L.toFinset,b h*dot g h):=by
 induction L with
 | nil=>simp[bF]
 | cons r L ih=>
  obtain⟨hrL,hnd'⟩:=nodup_cons.1 hnd;have hgn':g∉L:=mt (mem_cons_of_mem r) hgn
  simp only[cons_append,bF,show (L ++ [g]).toFinset=insert g L.toFinset by
   ext;simp,
   sum_insert (mt mem_toFinset.1 hgn'),ih hnd' hgn',toFinset_cons,
   sum_insert (mt mem_toFinset.1 hrL)];ring
lemma en{d:Nat}{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 {u v:V d} (hu:aB (g :: Δ') u) (hv:aB (g :: Δ') v):
 aC (Δ' ++ [g]) (ac g u) (ac g v)=aC (g :: Δ') u v:=by
 have htr {w x} (hw:aB (g :: Δ') w) (hx:x∈g :: Δ'):
  ag (Δ' ++ [g]) (ac g w) x=ag (g :: Δ') w x-if x=g then dot g w else 0:=
  (cO hΔ (a4 g Δ') (eI List.mem_cons_self hw) hx).trans (il hΔ List.mem_cons_self hw hx)
 have hh {w x} (hw:aB (g :: Δ') w) (hx:x∈Δ'): ag (Δ' ++ [g]) (ac g w) x=ag (g :: Δ') w x:=by
  simp[htr hw (mem_cons_of_mem g hx),show x≠g from fun e=>hΔ.a8 (e▸hx)]
 have hs:∑ h∈Δ'.toFinset,ag (Δ' ++ [g]) (ac g v) h*dot g h=
  ∑ h∈Δ'.toFinset,ag (g :: Δ') v h*dot g h:=
  sum_congr rfl fun h hx=>by rw[hh hv (mem_toFinset.1 hx)]
 simp only[aC,ja hΔ.tail.nodup hΔ.a8,bF,
  ek Δ' (fun _=>hh hu) (fun _=>hh hv),htr hu List.mem_cons_self,
  htr hv List.mem_cons_self,↓reduceIte,hs,gY hΔ hu,gY hΔ hv,
  aL _ g];ring
lemma j3{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 {u v:V d} (hu:aB (g :: Δ') u) (hv:aB (g :: Δ') v):
 bK (Δ' ++ [g]) (ac g u) (ac g v)=bK (g :: Δ') u v:=by
 simp only[bK,en hΔ hu hv,en hΔ hv hu]
lemma dF{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {u v:V d} (hu:aB Δ' u) (hv:aB Δ' v):
 aC (g :: Δ') u v=aC Δ' u v:=by
 obtain⟨u0,ux⟩:=bT hΔ hu;obtain⟨v0,vx⟩:=bT hΔ hv;simpa[aC,bF,u0,v0] using ek Δ' ux vx
lemma j4{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {u v:V d} (hu:aB Δ' u) (hv:aB Δ' v):
 bK (g :: Δ') u v=bK Δ' u v:=by
 simp only[bK,dF hΔ hu hv,dF hΔ hv hu]
lemma fe{d:Nat}{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 (v:V d):aC (g :: Δ') g v=ag (g :: Δ') v g:=by
 have hgx {x} (hx:x∈Δ'):ag (g :: Δ') g x=0:=by
  simp[ci hΔ List.mem_cons_self (mem_cons_of_mem g hx),show x≠g from fun e=>hΔ.a8 (e▸hx)]
 have hs0:∑ h∈Δ'.toFinset,ag (g :: Δ') g h*dot h g=0:=
  Finset.sum_eq_zero fun h hh=>by simp[hgx (mem_toFinset.1 hh)]
 simp[aC,bF,dQ hΔ List.mem_cons_self,hs0,(ek Δ' (fun _=>hgx) fun _ _=>rfl).trans (jZ Δ' _)]
lemma d6{d:Nat}{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {v:V d} (hv:aB Δ' v):aC (g :: Δ') g v=0:=
 (fe hΔ v).trans (bT hΔ hv).1
lemma eJ{d:Nat}{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {u:V d} (hu:aB (g :: Δ') u):
 aC (Δ' ++ [g]) u g=ag (g :: Δ') u g:=by
 have hgm:g∈Δ' ++ [g]:=mem_append_right _ List.mem_cons_self
 have hgx {x} (hx:x∈Δ'):ag (Δ' ++ [g]) g x=0:=by
  simp[ci hΔ.rotate hgm (mem_append_left _ hx),show x≠g from fun e=>hΔ.a8 (e▸hx)]
 have hs0:∑ h∈Δ'.toFinset,ag (Δ' ++ [g]) g h*dot g h=0:=
  Finset.sum_eq_zero fun h hh=>by simp[hgx (mem_toFinset.1 hh)]
 simp[aC,ja hΔ.tail.nodup hΔ.a8,dQ hΔ.rotate hgm,hs0,
  (ek Δ' (fun _ _=>rfl) fun _=>hgx).trans (j0 Δ' _),
  cO hΔ (a4 g Δ') hu List.mem_cons_self]
lemma lg{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {v:V d} (hv:aB (g :: Δ') v):
 aC (Δ' ++ [g]) g v=dot g v-ag (g :: Δ') v g:=by
 have hgm:g∈Δ' ++ [g]:=mem_append_right _ List.mem_cons_self
 have hgx {x} (hx:x∈Δ'):ag (Δ' ++ [g]) g x=0:=by
  simp[ci hΔ.rotate hgm (mem_append_left _ hx),show x≠g from fun e=>hΔ.a8 (e▸hx)]
 have hs:∑ h∈Δ'.toFinset,ag (Δ' ++ [g]) v h*dot g h=
  ∑ h∈Δ'.toFinset,ag (g :: Δ') v h*dot g h:=
  sum_congr rfl fun h hh=>by rw[cO hΔ (a4 g Δ') hv (mem_cons_of_mem g (mem_toFinset.1 hh))]
 simp only[aC,ja hΔ.tail.nodup hΔ.a8,dQ hΔ.rotate hgm,one_mul,hs,
  (ek Δ' (fun _=>hgx) fun _ _=>rfl).trans (jZ Δ' _),
  cO hΔ (a4 g Δ') hv List.mem_cons_self,gY hΔ hv];ring
lemma j5{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {v:V d} (hv:aB (g :: Δ') v):
 bK (g :: Δ') g v=dot g v-2*ag (g :: Δ') v g:=by
 have hgx {x} (hx:x∈Δ'):ag (g :: Δ') g x=0:=by
  simp[ci hΔ List.mem_cons_self (mem_cons_of_mem g hx),show x≠g from fun e=>hΔ.a8 (e▸hx)]
 rw[bK,fe hΔ,gY hΔ hv]
 simp only[aC,bF,dQ hΔ List.mem_cons_self,mul_one,one_mul,
  (ek Δ' (fun _ _=>rfl) fun _=>hgx).trans (j0 Δ' _),
  add_zero,aL _ g];ring
lemma lh{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 {β:V d} (hβ:β∈aa (Δ' ++ [g])):0<= bK (Δ' ++ [g]) g β:=by
 have hβ':β∈aa (g :: Δ'):=(a7 (a4 g Δ')).symm▸hβ;have hβs:=af hβ'
 rw[bK,eJ hΔ hβs,lg hΔ hβs,gY hΔ hβs]
 have:∑ h∈Δ'.toFinset,ag (g :: Δ') β h*dot g h<=0:=sum_nonpos fun h hh=>by
  have hh':=mem_toFinset.1 hh
  exact mul_nonpos_of_nonneg_of_nonpos (bn hΔ hβ' (mem_cons_of_mem g hh'))
   (hΔ.fa List.mem_cons_self (mem_cons_of_mem g hh') fun e=>hΔ.a8 (e▸hh'))
 omega
def bQ{d:Nat}:List (V d)->ae d->Finset (V d):=
 eG (fun _=>∅) (fun g _ _ s=>s.image (ac g)) (fun g _ v f=>insert g (f v))
lemma im{d:Nat}(v:ae d):bQ ([]:List (V d)) v=∅:=rfl
lemma ff{d:Nat}{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {v:ae d} (hg:g∈ad (g :: Δ') v):
 bQ (g :: Δ') v=(bQ (Δ' ++ [g]) (Y g*v)).image (ac g):=
 i6 _ _ _ (fun _ _ _ _ _ h=>by rw[h]) hΔ hg
lemma eU{d:Nat}{g:V d}{Δ':List (V d)}(_:O (g :: Δ'))
 {v:ae d} (hg:g∉ad (g :: Δ') v):bQ (g :: Δ') v=insert g (bQ Δ' v):=
 i7 _ _ _ (fun _ _ _ _ _ h=>by rw[h]) hg
lemma gZ{d:Nat}{Δ:List (V d)}(hΔ:O Δ)(v:ae d): ∀ x∈bQ Δ v,x∈aa Δ\/ -x∈aa Δ:=by
 refine cv (fun Δ v=>∀ x∈bQ Δ v,x∈aa Δ\/ -x∈aa Δ)
  (fun _ _ h=>by simp[im] at h) (fun g Δ' v hΔ hg ih x hx=> ?_)
  (fun g _ v hΔ hg ih x hx=> ?_) Δ v hΔ
 · rw[ff hΔ hg] at hx;obtain⟨y,hy,rfl⟩:=mem_image.1 hx
   have hstep {z} (hz:z∈aa (Δ' ++ [g])): ac g z∈aa (g :: Δ')\/ -ac g z∈aa (g :: Δ'):=by
    rw[<-a7 (a4 g Δ')] at hz
    exact(eq_or_ne z g).elim (fun e=>Or.inr (by simpa[e,bI hΔ.ax] using e▸hz))
     fun e=>Or.inl (aX hΔ List.mem_cons_self hz e)
   exact(ih y hy).elim hstep fun h=>by simpa[b8,or_comm] using hstep h
 · rw[eU hΔ hg] at hx
   exact(Finset.mem_insert.1 hx).elim (fun e=>Or.inl (e▸hΔ.cN)) fun hx=>(ih v x hx).imp ck ck
lemma c4{d:Nat}{Δ:List (V d)}(hΔ:O Δ)(w:ae d) {c:V d} (hc:c∈bQ Δ w):aB Δ c:=
 (gZ hΔ w c hc).elim af fun h=>by simpa using ft (af h)
def g4(Δ:List (V d))(v w:ae d):Prop:=
 ∀ x∈bQ Δ v,(x∈aa Δ->x∉ad Δ w)/\(-x∈aa Δ-> -x∈ad Δ w)
lemma jb{Δ:List (V d)}(hΔ:O Δ)(w:ae d): g4 Δ (bl Δ w) w:=by
 refine cv (fun Δ w=>g4 Δ (bl Δ w) w)
  (fun _ _ h=>by simp[i9,im] at h) (fun g Δ' w hΔ hgw ih x hx=> ?_)
  (fun g Δ' w hΔ hgw ih x hx=> ?_) Δ w hΔ
 · have hp:=a4 g Δ'
   rw[ff hΔ (ik hΔ hgw),dP hΔ hgw,bL] at hx
   obtain⟨y,hy,rfl⟩:=mem_image.1 hx;obtain⟨hyp,hyn⟩:=ih y hy
   refine⟨fun hxp hxi=> ?_,fun hxn=> ?_⟩
   · by_cases e:ac g y=g
     · have hye:y= -g:=by rw[<-aM hΔ.ax y,e,bI hΔ.ax]
       have hm:=hyn (by simpa[hye,<-a7 hp] using hΔ.cN)
       exact db hΔ List.mem_cons_self hgw (by simpa[hye,aP hp.symm] using hm)
     · exact hyp (by
        rw[<-a7 hp,<-aM hΔ.ax y];exact
        aX hΔ List.mem_cons_self hxp e)
        (by rw[aP hp.symm,dN hΔ List.mem_cons_self hgw];exact⟨e,hxi⟩)
   · by_cases e: -ac g y=g
     · rwa[e]
     · have hm:=hyn (by
        rw[<-a7 hp]
        simpa[b8,aM hΔ.ax] using aX hΔ List.mem_cons_self hxn e)
       rw[aP hp.symm,dN hΔ List.mem_cons_self hgw,b8] at hm;exact hm.2
 · rw[eU hΔ (mt (eH hΔ w ·) hgw),dE hΔ hgw] at hx
   rcases Finset.mem_insert.1 hx with rfl | hx
   · exact⟨fun _=>hgw,fun hn=>absurd (aS hn) (be hΔ.bM)⟩
   · obtain⟨hxp,hxn⟩:=ih (aD Δ' w) x hx
     rcases gZ hΔ.tail _ x hx with hp' | hn'
     · exact⟨fun _ hxi=>hxp hp' (by rw[a6 hΔ.tail];exact b6 hxi hp'),
        fun hn=>absurd (aS hn) (be (aS hp'))⟩
     · exact⟨fun hp=>absurd (aS hn') (be (aS hp)),fun _=>
        dC (fun _=>mem_cons_of_mem g) w (by simpa[a6 hΔ.tail] using hxn hn')⟩
lemma li{Δ:List (V d)}(hΔ:O Δ){x y:ae d} {α:V d} (hcov:ad Δ y=insert α (ad Δ x))
 (hne:bl Δ y≠bl Δ x):α∈bQ Δ (bl Δ x):=by
 suffices ∀ {M v w},O M->ao M v->ap M v w->g4 M v w->bl M w=v by
  by_contra hnc;refine hne <| this hΔ (fs hΔ x)
   (fun z hz=>hcov▸mem_insert_of_mem (eH hΔ x hz)) fun z hz=> ?_
  obtain⟨hp,hn⟩:=jb hΔ x z hz
  exact⟨fun hzp hzy=>(Finset.mem_insert.1 (hcov▸hzy)).elim (fun e:z=α=>hnc (e▸hz)) (hp hzp),
   fun hzn=>hcov▸mem_insert_of_mem (hn hzn)⟩
 intro M v w hM
 refine(cv (fun M v=>∀ w,ao M v->ap M v w->g4 M v w->bl M w=v)
  (fun _ _ hs _ _=>hs.symm) (fun g Δ' v hΔ hgv ih w hs hle hc=> ?_)
  (fun g Δ' v hΔ hgv ih w hs hle hc=> ?_) M v hM) w
 · have hp:=a4 g Δ';have hgw:=hle hgv
   rw[dP hΔ hgw,ih (Y g*w) ((bg hΔ hgv).1 hs)
    ((dr hp).1 ((d5 hΔ List.mem_cons_self hgv hgw).2 hle)) ?_,
    bL]
   intro y hy;obtain⟨hxp,hxn⟩:=hc (ac g y) (ff hΔ hgv▸mem_image_of_mem _ hy)
   simp only[aP hp.symm,dN hΔ List.mem_cons_self hgw,<-a7 hp]
   refine⟨fun hyp ⟨hne,hti⟩=>(eq_or_ne y g).elim (fun e=>
    db hΔ List.mem_cons_self hgw ((dN hΔ List.mem_cons_self hgw).2 ⟨e▸hne,e▸hti⟩))
    fun e=>hxp (aX hΔ List.mem_cons_self hyp e) hti,fun hyn=> ?_⟩
   by_cases e: -y=g
   · have ht:ac g y=g:=by
      rw[neg_eq_iff_eq_neg.1 e,b8,bI hΔ.ax,neg_neg]
     exact(hxp (by rw[ht];exact hΔ.cN) (by rwa[ht])).elim
   · exact⟨fH hΔ List.mem_cons_self hyn,
      by rw[b8];exact hxn (b8 g y▸aX hΔ List.mem_cons_self hyn e)⟩
 · have hsub:∀ x∈Δ',x∈g :: Δ':=fun _=>mem_cons_of_mem g
   have hgw:=(hc g (by simp[eU hΔ hgv])).1 hΔ.cN
   have hs':=(bh hΔ hgv).1 hs;rw[dE hΔ hgw]
   refine ih v (aD Δ' w) hs' ((fL hΔ hΔ.tail hsub (a5 Δ' v hΔ.tail hs') w).1 hle) fun x hx=> ?_
   obtain⟨hxp,hxn⟩:=hc x (by simp[eU hΔ hgv,hx])
   simp only[a6 hΔ.tail]
   exact⟨fun hp' hxi=>hxp (ck hp') (dC hsub w hxi),fun hn'=>b6 (hxn (ck hn')) hn'⟩
lemma nC{Δ:List (V d)}(hΔ:O Δ){u:ae d}: ao Δ u->∀ {α},α∈bQ Δ u->α∈aa Δ->
  (∀ β∈ad Δ u,0<= bK Δ α β)->ad Δ (Y α*u)=insert α (ad Δ u):=by
 refine cv (fun Δ u=>ao Δ u->∀ {α},α∈bQ Δ u->α∈aa Δ->
  (∀ β∈ad Δ u,0<= bK Δ α β)->ad Δ (Y α*u)=insert α (ad Δ u))
  (fun _ _ _ h=>by simp[im] at h) (fun r Δ' u hΔ hru ih hs α hαc hαp hω=> ?_)
  (fun r Δ' u hΔ hru ih hs α hαc hαp hω=> ?_) Δ u hΔ
 · have hp:=a4 r Δ';have hs':=(bg hΔ hru).1 hs
   rw[ff hΔ hru] at hαc;obtain⟨α',hα'c,rfl⟩:=mem_image.1 hαc
   have hα'r:α'≠r:=fun e=>be hΔ.bM (aS (by rwa[e,bI hΔ.ax] at hαp))
   have hα'p:=(gZ hΔ.rotate _ α' hα'c).resolve_right fun hn=>
    (eq_or_ne (-α') r).elim (fun e=>by
     have hm:=(jb hΔ.rotate _ α' (by rwa[fd hΔ.rotate hs'])).2 hn
     exact db hΔ List.mem_cons_self hru (by rwa[e,aP hp.symm] at hm))
    fun e=>be (aS hαp) (aS <| by simpa[b8] using aX hΔ List.mem_cons_self (a7 hp▸hn) e)
   have heq':=ih hs' hα'c hα'p fun β' hβ'=>by
    rw[aP hp.symm,dN hΔ List.mem_cons_self hru] at hβ';have h1:=j3 hΔ (af hαp) (af (bk hβ'.2))
    rw[aM hΔ.ax,aM hΔ.ax] at h1;exact h1▸hω _ hβ'.2
   rw[aP hp.symm,aP hp.symm] at heq';have hrn:=db hΔ List.mem_cons_self hru
   have hu_inv:=dq hΔ List.mem_cons_self (Y r*u) hrn;rw[bL] at hu_inv
   rw[fF hΔ.ax (dA hα'p),mul_assoc,mul_assoc,
    dq hΔ List.mem_cons_self _ (by simp[heq',hα'r.symm,hrn]),
    heq',image_insert,hu_inv,insert_comm]
 · have hs':=(bh hΔ hru).1 hs
   have huW:=a5 Δ' u hΔ.tail hs';have hinv:=cg hΔ huW
   rcases Finset.mem_insert.1 (eU hΔ hru▸hαc) with heq | hαc
   · rw[heq] at hω ⊢;rw[dq hΔ List.mem_cons_self u hru];congr 1
     have hfix {γ} (hγ:γ∈ad (r :: Δ') u):ac r γ=γ:=by
      have hγ':=bk (hinv▸hγ);have h0:=hω γ hγ
      rw[j5 hΔ (af (ck hγ')),(bT hΔ (af hγ')).1] at h0
      simp[ac,le_antisymm (jY hΔ hγ') (by omega)]
     ext β;exact⟨fun h=>by
      obtain⟨γ,hγ,rfl⟩:=mem_image.1 h;rwa[hfix hγ],
      fun h=>mem_image.2 ⟨β,h,hfix h⟩⟩
   · have hαp':=(gZ hΔ.tail u α hαc).resolve_right fun hn=>be (aS hαp) (aS hn)
     rw[cg hΔ ((ar Δ').mul_mem (k8 hΔ.tail hαp') huW),hinv]
     exact ih u hs' hαc hαp' fun β hβ=>
      j4 hΔ (af hαp') (af (bk hβ))▸hω β (hinv.symm▸hβ)
lemma jc{g:V d}(L₁ L₂:List (V d))(hΔ:O (L₁ ++ g :: L₂)): ao (L₁ ++ g :: L₂) (Y g):=by
 induction L₁ with
 | nil=>
  simp only[nil_append] at hΔ ⊢;rw[bg hΔ (by simp[fq hΔ List.mem_cons_self]),dn]
  exact i8 _ hΔ.rotate
 | cons r L₁ ih=>
  simp only[cons_append] at hΔ ⊢;refine(bh hΔ ?_).2 (ih hΔ.tail)
  rw[fq hΔ (by simp)];simp[show r≠g from fun e=>hΔ.a8 (by simp[e])]
lemma nD{g:V d}(L₁ L₂:List (V d))(u:ae d)
 (hΔ:O (L₁ ++ g :: L₂)) (hu:u∈ar (L₁ ++ L₂)):
 bl (L₁ ++ g :: L₂) u=bl (L₁ ++ L₂) u:=by
 generalize hk:dO (L₁ ++ L₂) u=k
 induction k using Nat.strong_induction_on generalizing L₁ L₂ u with | h k ih=>
 have hsl:(L₁ ++ L₂).Sublist (L₁ ++ g :: L₂):=
  (List.Sublist.refl L₁).append (sublist_cons_self g L₂)
 have hΔ':=hΔ.sublist hsl;have hinv:=ef hΔ hΔ' hsl.subset hu
 cases L₁ with
 | nil=>
  simp only[nil_append] at hΔ hΔ' hu hinv ⊢
  rw[dE hΔ fun hm=>fP hΔ (bk (hinv▸hm)) rfl,fK hΔ' hu]
 | cons r L₁=>
  simp only[cons_append] at hΔ hΔ' hu hinv hk ⊢
  by_cases hru:r∈ad (r :: (L₁ ++ L₂)) u
  · rw[dP hΔ (hinv▸hru),dP hΔ' hru];congr 1
    simpa only[append_assoc,cons_append] using
     ih _ (by simpa[<-hk,append_assoc] using i4 hΔ' hru) L₁ (L₂ ++ [r])
      (Y r*u) (by simpa using hΔ.rotate)
      (by
       rw[<-append_assoc,<-fb (a4 r _)];exact
       (ar _).mul_mem (cI List.mem_cons_self) hu) rfl
  · rw[dE hΔ (hinv▸hru),dE hΔ' hru]
    have hsl':(L₁ ++ L₂).Sublist (L₁ ++ g :: L₂):=
     (List.Sublist.refl L₁).append (sublist_cons_self g L₂)
    have heq:aD (L₁ ++ g :: L₂) u=aD (L₁ ++ L₂) u:=by
     refine d4 hΔ.tail (bE hΔ.tail u) (dZ hsl'.subset (bE hΔ'.tail u)) ?_
     rw[a6 hΔ.tail,ef hΔ.tail hΔ'.tail hsl'.subset (bE hΔ'.tail u),a6 hΔ'.tail]
     refine Finset.Subset.antisymm (fun β hβ=>b6 hβ ?_) (dC hsl'.subset u)
     have hβ1:=bk hβ;have hβ2:=bk (hinv▸dC (fun _=>mem_cons_of_mem r) u hβ)
     have hg1:g∈L₁ ++ g :: L₂:=by simp
     have hgn:g∉r :: (L₁ ++ L₂):=fun h=>by
      rcases List.mem_cons.1 h with rfl | h
      · exact hΔ.a8 hg1
      · have hpm:(L₁ ++ g :: L₂).Perm (g :: (L₁ ++ L₂)):=perm_middle
        exact(hΔ.tail.perm hpm).a8 h
     have h0:=(fu hΔ (sublist_cons_self r _) (af hβ1) (mem_cons_of_mem r hg1)).symm.trans
      (fu hΔ hsl (af hβ2) (mem_cons_of_mem r hg1))
     simp only[cons_append,hg1,hgn,↓reduceIte] at hgn h0
     have hpm:(L₁ ++ g :: L₂).Perm (g :: (L₁ ++ L₂)):=perm_middle
     exact c3 (hΔ.tail.perm hpm) (a7 hpm▸hβ1) ((cO hΔ.tail hpm (af hβ1) hg1).trans h0)
    rw[heq];exact ih _ (hk▸i5 r _ _ u) L₁ L₂ _ hΔ.tail (bE hΔ'.tail u) rfl
lemma lj{Δ:List (V d)}(hΔ:O Δ)(w:ae d): bl Δ (aD Δ w)=bl Δ w:=by
 refine cv (fun Δ w=>bl Δ (aD Δ w)=bl Δ w) (fun _=>by simp only[i9]) (fun g L w hΔ hg ih=> ?_)
  (fun g L w hΔ hg _=> ?_) Δ w hΔ
 · have hgp:g∈ad (g :: L) (aD (g :: L) w):=(a6 hΔ w).symm▸hg
   rw[dP hΔ hgp,dP hΔ hg,<-ih];congr 2
   exact d4 hΔ.rotate (fb (a4 g L)▸(ar _).mul_mem (cI List.mem_cons_self) (bE hΔ w))
    (bE hΔ.rotate _) (by
     simp only[a6 hΔ.rotate,
     aP (a4 g L).symm,dD hΔ List.mem_cons_self _ hgp,
     dD hΔ List.mem_cons_self _ hg,a6 hΔ])
 · rw[dE hΔ (by rwa[a6 hΔ]),dE hΔ hg];congr 1
   refine d4 hΔ.tail (bE hΔ.tail _) (bE hΔ.tail _) ?_
   ext β;have:=Finset.ext_iff.1 (a6 hΔ w) β
   rw[a6 hΔ.tail,a6 hΔ.tail];simp only[aw] at this ⊢
   exact⟨fun⟨h1,h2⟩=>⟨h1,(this.1 ⟨ck h1,h2⟩).2⟩,fun⟨h1,h2⟩=>⟨h1,(this.2 ⟨ck h1,h2⟩).2⟩⟩
lemma jd{Δ:List (V d)}(hΔ:O Δ){u v:ae d} (h:ap Δ u v):ap Δ (bl Δ u) (bl Δ v):=by
 have le_single {M:List (V d)} (hM:O M) {s} (hs:s∈M) {y} (hsy:s∈ad M y)
  (f:∀ x,ap M x y->ap M (bl M x) (bl M y)):s∈ad M (bl M y):=by
  obtain⟨A,B,rfl⟩:=append_of_mem hs;have hm:=f (Y s) (by simp[ap,fq hM hs,hsy])
  rw[fd hM (jc A B hM)] at hm;exact hm (by simp[fq hM hs])
 have hadj {g r:V d} (hgr:dot g r= -1) {M:List (V d)} (hM:O M)
  (hg:g∈M) (hr:r∈M):ad M (Y g*Y r)={g,g+r}:=by
  have hne:g≠r:=fun e=>by subst e;have:=hM.aF hg;omega
  rw[dq hM hg _ (by simp[fq hM hr,hne]),fq hM hr,
   image_singleton,show ac g r=g+r by simp[ac,hgr,add_comm]]
 have hadjS {g r:V d} (hgr:dot g r= -1) (L₁ L₂:List (V d)) (hM:O (L₁ ++ g :: (L₂ ++ [r]))):
  ao (L₁ ++ g :: (L₂ ++ [r])) (Y g*Y r):=by
  induction L₁ with
  | nil=>
   simp only[nil_append] at hM ⊢
   rw[bg hM (by simp[hadj hgr hM List.mem_cons_self (by simp)]),
    bL,show (L₂ ++ [r]) ++ [g]=L₂ ++ r :: [g] by simp]
   exact jc L₂ [g] (by simpa using hM.rotate)
  | cons q L₁ ih=>
   simp only[cons_append] at hM ⊢;refine(bh hM ?_).2 (ih hM.tail)
   have hqg:q≠g:=fun e=>hM.a8 (by simp[e])
   have hqr:q≠r:=fun e=>hM.a8 (by simp[e])
   rw[hadj hgr hM (by simp) (by simp)]
   simp only[Finset.mem_insert,Finset.mem_singleton,not_or];refine⟨hqg,fun e=> ?_⟩
   have:=hM.ax;have:=hM.fa List.mem_cons_self (by simp) hqg
   have:=hM.fa List.mem_cons_self (by simp) hqr
   rw[e,cd,<-e] at*;omega
 generalize hm:Δ.length=m;generalize hk:(ad Δ v).card=k
 induction m using Nat.strong_induction_on generalizing k Δ u v with | h m ihm=>
 induction k using Nat.strong_induction_on generalizing Δ u v with | h k ihk=>
 have hsig {M:List (V d)} (hMm:M.length=m) (hM:O M) {s} (hs:s∈M) {y}
  (hky:(ad M y).card=k) (hsy:s∈ad M y):s∈ad M (bl M y):=by
  obtain⟨L₁,L₂,rfl⟩:=append_of_mem hs
  cases L₁ with
  | nil=>exact ik hM hsy
  | cons r L₁=>
   simp only[cons_append] at hMm hM hky hsy ⊢;have hrs:r≠s:=fun e=>hM.a8 (by simp[e])
   have hsm:s∈r :: (L₁ ++ s :: L₂):=by simp
   by_cases hry:r∈ad (r :: (L₁ ++ s :: L₂)) y
   · have hp:=a4 r (L₁ ++ s :: L₂)
     have hlt:=hky▸gV hM hry;have hrm:((L₁ ++ s :: L₂) ++ [r]).length=m:=by simp[<-hMm];omega
     rw[dP hM hry,dq hM List.mem_cons_self _ (lf hM hry)];refine mem_insert_of_mem (mem_image.2 ?_)
     rcases hM.e9 List.mem_cons_self hsm hrs with h0 | hm1
     · have htr:ac r s=s:=by simp[ac,h0]
       exact⟨s,(aP hp _).symm▸le_single hM.rotate (by simp) (by
         rw[aP hp.symm,dN hM List.mem_cons_self hry,htr]
         exact⟨hrs.symm,hsy⟩)
        (fun _ hx=>ihk _ hlt hM.rotate hx hrm rfl),htr⟩
     · have htr:ac r s=s+r:=by simp[ac,hm1]
       have hsr:dot s r= -1:=aL r s▸hm1
       have hsrp:s+r∈aa _:=htr▸aX hM List.mem_cons_self (aT hM hsm) hrs.symm
       have hip:=hadj hsr hM.rotate (by simp) (by simp)
       have hmo:=ihk _ hlt hM.rotate (u:=Y s*Y r) (by
        rw[ap,hip];intro z hz;rw[aP hp.symm,dN hM List.mem_cons_self hry]
        rcases Finset.mem_insert.1 hz with rfl | hz
        · exact⟨fH hM List.mem_cons_self (aT hM hsm),htr.symm▸k9 hsy hry hsrp⟩
        · rw[Finset.mem_singleton.1 hz,<-htr,aM hM.ax]
          exact⟨hrs.symm,hsy⟩) hrm rfl
       rw[fd hM.rotate (by simpa using hadjS hsr L₁ L₂ (by simpa using hM.rotate))] at hmo
       exact⟨s+r,(aP hp _).symm▸hmo (by rw[hip];simp),by rw[<-htr,aM hM.ax]⟩
   · rw[dE hM hry,cg hM (a5 _ _ hM.tail (fs hM.tail _))]
     exact le_single hM.tail (by simp) (by rw[a6 hM.tail];exact b6 hsy (aT hM.tail (by simp)))
      fun _ hx=>ihm _ (by simp[<-hMm]) hM.tail hx rfl _ rfl
 have hcov {x y:ae d} (hx:x∈ar Δ) (hky:(ad Δ y).card=k) {r} (hr:r∈Δ)
  (hxr:x.1 r∈posRoots d) (hy:y=x*Y r):ap Δ (bl Δ x) (bl Δ y):=by
  have hiy:ad Δ y=insert (x.1 r) (ad Δ x):=hy▸jW hΔ hx hr hxr
  have hxy:ap Δ x y:=by simp[ap,hiy]
  cases Δ with
  | nil=>exact ap.refl _ _
  | cons s Δ'=>
   have hp:=a4 s Δ';have hrm:(Δ' ++ [s]).length=m:=by simp[<-hm]
   by_cases hsy:s∈ad (s :: Δ') y
   · by_cases hsx:s∈ad (s :: Δ') x
     · rw[<-d5 hΔ List.mem_cons_self (ik hΔ hsx) (ik hΔ hsy),dP hΔ hsx,dP hΔ hsy,bL,bL]
       exact(dr hp.symm).1 <| ihk _ (hky▸gV hΔ hsy) hΔ.rotate
        ((dr hp).1 ((d5 hΔ List.mem_cons_self hsx hsy).2 hxy)) hrm rfl
     · have hxrs:x.1 r=s:=((Finset.mem_insert.1 (hiy▸hsy)).resolve_right hsx).symm
       have hsyx:Y s*y=x:=by
        have:=congrArg (fun z=>Y s*(z*x)) (gd x (hΔ.aF hr))
        simpa[hxrs,mul_assoc,<-hy,bL] using this
       have hspy:=hsig hrm hΔ.rotate (s:=s) (by simp) (by rwa[aP hp.symm]) (by rwa[aP hp.symm])
       have hsw:=li hΔ.rotate (by rw[<-aP hp,hiy,hxrs,aP hp])
        fun e=>hsx ((aP hp _).symm▸eH hΔ.rotate x (e▸hspy))
       have hup:ap (s :: Δ') (bl (Δ' ++ [s]) x) (bl (s :: Δ') y):=by
        rw[dP hΔ hsy,hsyx,ap,aP hp,aP hp,nC hΔ.rotate (fs hΔ.rotate x) hsw
          (a7 hp▸hΔ.cN) fun _ hβ=>
          lh hΔ (bk hβ)]
        exact subset_insert _ _
       have hlo:=(dr hp.symm).1 <| ihk _
        (by rw[aP hp.symm,<-hky,hiy,hxrs,card_insert_of_notMem hsx];omega)
        hΔ.rotate ((dr hp).1 <| (fL hΔ hΔ.tail (fun _=>mem_cons_of_mem s)
          (bE hΔ.tail x) x).2 (ap.refl _ _)) hrm rfl
       have hdel:bl (Δ' ++ [s]) (aD Δ' x)=bl (s :: Δ') x:=by
        rw[dE hΔ hsx];simpa using nD Δ' [] (aD Δ' x) hΔ.rotate (by simpa using bE hΔ.tail x)
       exact(hdel▸hlo).trans hup
   · rw[dE hΔ (mt (hxy ·) hsy),dE hΔ hsy,ap,cg hΔ (a5 _ _ hΔ.tail (fs hΔ.tail _)),
      cg hΔ (a5 _ _ hΔ.tail (fs hΔ.tail _))]
     exact ihm _ (by simp[<-hm]) hΔ.tail (fun β hβ=>by
      rw[a6 hΔ.tail] at hβ ⊢
      exact b6 (hxy (dC (fun _=>mem_cons_of_mem s) x hβ)) (bk hβ))
      rfl _ rfl
 rw[<-lj hΔ u,<-lj hΔ v];have hky:(ad Δ (aD Δ v)).card=k:=by simp[a6 hΔ,hk]
 set z:=aD Δ u;have hz:z∈ar Δ:=bE hΔ u
 have hzy:ap Δ z (aD Δ v):=by rw[ap,a6 hΔ,a6 hΔ];exact h
 clear_value z
 generalize hg:k-(ad Δ z).card=gap
 induction gap using Nat.strong_induction_on generalizing z with | h gap ihg=>
 by_cases he:z=aD Δ v
 · exact he▸ap.refl _ _
 · obtain⟨r,hr,hri⟩:=ii hΔ <| nonempty_iff_ne_empty.2 fun e=>he <| eq_of_inv_mul_eq_one <|
     ij hΔ ((ar Δ).mul_mem ((ar Δ).inv_mem hz) (bE hΔ v)) e
   have hnv: -((aD Δ v).1.symm (z.1 r))∈posRoots d:=(aw.1 hri).2
   have hp:=(dB hΔ hz (aT hΔ hr)).resolve_right fun hn=>
    be (by
     simpa using (aw.1
     (hzy (aw.2 ⟨hn,by simpa using hΔ.1 r hr⟩))).2) hnv
   have hi₁:=jW hΔ hz hr (aS hp)
   have hle₁:ap Δ (z*Y r) (aD Δ v):=by rw[ap,hi₁];exact insert_subset (aw.2 ⟨hp,hnv⟩) hzy
   have hc₁:(ad Δ (z*Y r)).card=(ad Δ z).card+1:=by
    rw[hi₁,card_insert_of_notMem fun hm=>be (hΔ.1 r hr) (by simpa using (aw.1 hm).2)]
   have:=hky▸card_le_card hle₁
   exact((lt_or_eq_of_le this).elim (fun hlt=>ihk _ hlt hΔ (by simp[ap,hi₁]) hm rfl)
    fun heq=>hcov hz heq hr (aS hp) rfl).trans
    (ihg _ (by omega) _ ((ar Δ).mul_mem hz (cI hr)) hle₁ rfl)
lemma j6{d:Nat}{Δ:List (V d)}(hΔ:O Δ){a:ae d}
 (ha:ao Δ a) (w:ae d):ap Δ a w↔ap Δ a (bl Δ w):=
 ⟨fun h=>fd hΔ ha▸jd hΔ h,fun h=>h.trans (eH hΔ w)⟩
lemma io{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 {u:ae d} (hu:u∈ar Δ'):g∉ad (g :: Δ') u:=fun hm=>
 fP hΔ (bk (cg hΔ hu▸hm)) rfl
lemma je{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {b:ae d} (hb:b∈ar Δ'): ¬ b4 b g:=fun hd=>
 io hΔ ((ar Δ').inv_mem hb) (aw.2 ⟨hΔ.cN,hd⟩)
lemma ll{Δ:List (V d)}(hΔ:O Δ){b:ae d}: ao Δ b->∀ {h},h∈Δ->b4 b h->b.1 h∈bQ Δ b:=by
 refine cv (fun Δ b=>ao Δ b->∀ {h},h∈Δ->b4 b h->b.1 h∈bQ Δ b)
  (fun _ _ _ h=>by simp at h) (fun g Δ' b hΔ hgb ih hs h hh hd=> ?_)
  (fun g _ b hΔ hgb ih hs h hh hd=> ?_) Δ b hΔ
 · have hp:=a4 g Δ';have hbW:=a5 _ b hΔ hs
   rw[ff hΔ hgb,mem_image]
   by_cases heq: -(b.1 h)=g
   · have hbh:=neg_eq_iff_eq_neg.1 heq
     refine⟨g,?_,by rw[bI hΔ.ax,hbh]⟩
     have hue:Y g*b=b*Y h:=by
      simpa[hbh,ib,mul_assoc] using (congrArg (· *b) (gd b (hΔ.aF hh))).symm
     have hpe:=fd hΔ.rotate ((bg hΔ hgb).1 hs)
     refine hpe▸li hΔ.rotate (y:=b) (by
      simp only[aP hp.symm,hue,dt hΔ hbW hh hd,heq,insert_erase hgb]) fun e=> ?_
     have hgm:g∈Δ' ++ [g]:=by simp
     have hm:=jd hΔ.rotate (u:=Y g) (v:=b) (by simp[ap,fq hΔ.rotate hgm,aP hp.symm,hgb])
     rw[hpe] at e;rw[fd hΔ.rotate (jc Δ' [] hΔ.rotate),e] at hm
     exact db hΔ List.mem_cons_self hgb ((aP hp _).symm▸hm (by simp[fq hΔ.rotate hgm]))
   · exact⟨(Y g*b).1 h,ih ((bg hΔ hgb).1 hs) (hp.subset hh)
      (i3 hΔ hbW List.mem_cons_self hh hd fun em=>
       db hΔ List.mem_cons_self hgb <| em▸dt hΔ hbW hh hd▸mem_erase.2 ⟨Ne.symm heq,hgb⟩),
      by change ac g ((Y g).1 (b.1 h))=_;rw[b5 hΔ.ax,aM hΔ.ax]⟩
 · have hs':=(bh hΔ hgb).1 hs
   rcases List.mem_cons.1 hh with rfl | hh'
   · exact(je hΔ (a5 _ b hΔ.tail hs') hd).elim
   · rw[eU hΔ hgb];exact mem_insert_of_mem (ih b hs' hh' hd)
lemma nE{Δ:List (V d)}(hΔ:O Δ)(v:ae d):
 ∀ x∈bQ Δ v,∀ y∈bQ Δ v,x≠y->aC Δ x y=0\/aC Δ y x=0:=by
 refine cv (fun Δ v=>∀ x∈bQ Δ v,∀ y∈bQ Δ v,x≠y->aC Δ x y=0\/aC Δ y x=0)
  (fun _ _ h=>by simp[im] at h) (fun g Δ' v hΔ hg ih x hx y hy hne=> ?_)
  (fun g Δ' v hΔ hg ih x hx y hy hne=> ?_) Δ v hΔ
 · rw[ff hΔ hg] at hx hy
   obtain⟨x',hx',rfl⟩:=mem_image.1 hx;obtain⟨y',hy',rfl⟩:=mem_image.1 hy
   have he (a b:V d) (ha:a∈bQ (Δ' ++ [g]) (Y g*v)) (hb:b∈bQ (Δ' ++ [g]) (Y g*v)):
    aC (g :: Δ') (ac g a) (ac g b)=aC (Δ' ++ [g]) a b:=by
    simpa[aM hΔ.ax] using (en hΔ
     (eI List.mem_cons_self (dd (a4 g Δ').symm.subset (c4 hΔ.rotate _ ha)))
     (eI List.mem_cons_self (dd (a4 g Δ').symm.subset (c4 hΔ.rotate _ hb)))).symm
   rw[he x' y' hx' hy',he y' x' hy' hx'];exact ih x' hx' y' hy' fun e=>hne (e▸rfl)
 · rw[eU hΔ hg] at hx hy
   rcases Finset.mem_insert.1 hx with he1 | hx'<;>rcases Finset.mem_insert.1 hy with he2 | hy'
   · exact(hne (he1.trans he2.symm)).elim
   · rw[he1];exact Or.inl (d6 hΔ (c4 hΔ.tail v hy'))
   · rw[he2];exact Or.inr (d6 hΔ (c4 hΔ.tail v hx'))
   · rw[dF hΔ (c4 hΔ.tail v hx') (c4 hΔ.tail v hy'),
      dF hΔ (c4 hΔ.tail v hy') (c4 hΔ.tail v hx')]
     exact ih v x hx' y hy' hne
lemma gh{d:Nat}{Δ:List (V d)}(hΔ:O Δ){u₁ u₂ v:V d} (h₁:aB Δ u₁) (h₂:aB Δ u₂):
 aC Δ (u₁+u₂) v=aC Δ u₁ v+aC Δ u₂ v:=by
 have hl (L:List (V d)) (a₁ a₂ b:V d->Int):
  bF L (fun x=>a₁ x+a₂ x) b=bF L a₁ b+bF L a₂ b:=by
  induction L with | nil=>rfl | cons _ _ ih=>simp only[bF,add_mul,sum_add_distrib,ih];ring
 exact(ek Δ (fun _=>cm hΔ h₁ h₂) fun _ _=>rfl).trans (hl Δ _ _ _)
lemma fQ{d:Nat}{Δ:List (V d)}(hΔ:O Δ){u v₁ v₂:V d} (h₁:aB Δ v₁) (h₂:aB Δ v₂):
 aC Δ u (v₁+v₂)=aC Δ u v₁+aC Δ u v₂:=by
 have hl (L:List (V d)) (a b₁ b₂:V d->Int):
  bF L a (fun x=>b₁ x+b₂ x)=bF L a b₁+bF L a b₂:=by
  induction L with | nil=>rfl | cons _ _ ih=>simp only[bF,ih];ring
 exact(ek Δ (fun _ _=>rfl) fun _=>cm hΔ h₁ h₂).trans (hl Δ _ _ _)
lemma j7{Δ:List (V d)}(hΔ:O Δ)(v:V d): aC Δ 0 v=0:=
 (ek Δ (fun _=>cV hΔ (f:=fun _=>0) (by simp)) fun _ _=>rfl).trans (jZ Δ _)
lemma lm{Δ:List (V d)}(hΔ:O Δ)(u:V d): aC Δ u 0=0:=
 (ek Δ (fun _ _=>rfl) fun _=>cV hΔ (f:=fun _=>0) (by simp)).trans (j0 Δ _)
lemma g5{Δ:List (V d)}(hΔ:O Δ){u:V d} (hu:aB Δ u) (v:V d):aC Δ (-u) v= -aC Δ u v:=by
 have:=gh hΔ (v:=v) hu (ft hu)
 rw[add_neg_cancel,j7 hΔ] at this;omega
lemma ln{Δ:List (V d)}(hΔ:O Δ)(u:V d){v:V d} (hv:aB Δ v):aC Δ u (-v)= -aC Δ u v:=by
 have:=fQ hΔ (u:=u) hv (ft hv)
 rw[add_neg_cancel,lm hΔ] at this;omega
lemma j8{Δ:List (V d)}(hΔ:O Δ){u₁ u₂ v:V d} (h₁:aB Δ u₁) (h₂:aB Δ u₂):
 bK Δ (u₁+u₂) v=bK Δ u₁ v+bK Δ u₂ v:=by
 simp only[bK,gh hΔ h₁ h₂,fQ hΔ h₁ h₂];ring
lemma gi(Δ:List (V d))(u v:V d): bK Δ u v= -bK Δ v u:=by simp only[bK];ring
lemma dw{d:Nat}{Δ:List (V d)}(hΔ:O Δ){u v:V d} (hu:aB Δ u) (hv:aB Δ v):
 aC Δ u v+aC Δ v u=dot u v:=by
 suffices ∀ L,O L->∀ a b:V d->Int,bF L a b+bF L b a=
  dot (∑ x∈L.toFinset,a x•x) (∑ y∈L.toFinset,b y•y) by
  have:=this Δ hΔ (ag Δ u) (ag Δ v)
  rwa[<-cw hΔ hu,<-cw hΔ hv] at this
 intro L;induction L with
 | nil=>simp[bF,dot]
 | cons r L ih=>
  intro hL a b
  simp only[bF,toFinset_cons,sum_insert (mt mem_toFinset.1 hL.a8),c9,cd,eF,cY,hL.ax,<-ih hL.tail]
  rw[aL r,ee,ee];simp only[eF];ring
lemma gj{K Δ:List (V d)}(hΔ:O Δ)(hs:K.Sublist Δ) {u v:V d} (hu:aB K u) (hv:aB K v):
 aC Δ u v=aC K u v:=by
 have hb {L₁ L₂:List (V d)} (h:L₁.Sublist L₂) (hnd:L₂.Nodup) (a b:V d->Int)
  (hz:∀ x∈L₂,x∉L₁->a x=0/\b x=0):bF L₂ a b=bF L₁ a b:=by
  induction h with
  | slnil=>rfl
  | @cons _ _ g h ih=>
   obtain⟨hgn,hnd'⟩:=nodup_cons.1 hnd
   obtain⟨ha,hb⟩:=hz g List.mem_cons_self (mt (h.subset ·) hgn)
   simp[bF,ha,hb,ih hnd' fun x hx=>hz x (mem_cons_of_mem g hx)]
  | @cons_cons L₁ L₂ g h ih=>
   obtain⟨hgn,hnd'⟩:=nodup_cons.1 hnd
   have hz' (x) (hx:x∈L₂) (hxn:x∉L₁):=hz x (mem_cons_of_mem g hx) fun hm=>
    (List.mem_cons.1 hm).elim (fun e=>hgn (e▸hx)) hxn
   simp only[bF,ih hnd' hz']
   rw[<-sum_subset (fun x hx=>mem_toFinset.2 (h.subset (mem_toFinset.1 hx)))
    fun x hx hxn=>by rw[(hz' x (mem_toFinset.1 hx) (mt mem_toFinset.2 hxn)).1,zero_mul]]
 exact(hb hs hΔ.nodup _ _ fun x hx hxn=>by
  simp[fu hΔ hs hu hx,fu hΔ hs hv hx,hxn]).trans
  (ek K (fun x hx=>by simp[fu hΔ hs hu (hs.subset hx),hx])
   fun x hx=>by simp[fu hΔ hs hv (hs.subset hx),hx])
lemma lo{K Δ:List (V d)}(hΔ:O Δ)(hs:K.Sublist Δ) {u v:V d} (hu:aB K u) (hv:aB K v):
 bK Δ u v=bK K u v:=by
 simp only[bK,gj hΔ hs hu hv,gj hΔ hs hv hu]
lemma j9{r t:V d}(L₁ L₂:List (V d)) (hΔ:O (L₁ ++ r :: t :: L₂)) (h0:dot r t=0)
 {u v:V d} (hu:aB (L₁ ++ r :: t :: L₂) u) (hv:aB (L₁ ++ r :: t :: L₂) v):
 aC (L₁ ++ t :: r :: L₂) u v=aC (L₁ ++ r :: t :: L₂) u v:=by
 have hp:(L₁ ++ r :: t :: L₂).Perm (L₁ ++ t :: r :: L₂):=
  (List.Perm.refl L₁).append (List.Perm.swap t r L₂)
 refine(ek _ (fun _ hz=>cO hΔ hp hu (hp.symm.subset hz))
  fun _ hz=>cO hΔ hp hv (hp.symm.subset hz)).trans ?_
 suffices ∀ M,O (M ++ r :: t :: L₂)->∀ a b:V d->Int,
  bF (M ++ t :: r :: L₂) a b=bF (M ++ r :: t :: L₂) a b from this L₁ hΔ _ _
 intro M;induction M with
 | nil=>
  intro hM a b;rw[nil_append] at hM
  simp only[nil_append,bF,toFinset_cons,sum_insert (mt mem_toFinset.1 hM.tail.a8),
   sum_insert (mt mem_toFinset.1 (mt (mem_cons_of_mem t) hM.a8)),
   h0,aL t r,mul_zero,zero_add];ring
 | cons _ M ih=>
  intro hM a b;simp only[cons_append,bF,
   show (M ++ t :: r :: L₂).toFinset=(M ++ r :: t :: L₂).toFinset by ext;simp[or_left_comm],
   ih hM.tail]
lemma gk{d:Nat}{K:List (V d)}(hK:O K){h u v:V d}
 (hh:h∈K) (hu:u∈aa K) (hv:v∈aa K):h≠u+v:=fun e=>by
 have hc (x) (hx:x∈K):=(ci hK hh hx).symm.trans (e▸cm hK (af hu) (af hv) hx)
 have hne (x) (hx:x∈K) (ex:x≠h):ag K u x=0/\ag K v x=0:=by
  have:=hc x hx;simp only[if_neg ex] at this
  have:=bn hK hu hx;have:=bn hK hv hx;omega
 have hz {w} (hw:w∈aa K) (h0:∀ x∈K,ag K w x=0):False:=(fG hw).ne' <| by
   simp[wt,(cw hK (af hw)).trans
   (Finset.sum_eq_zero fun x hx=>by simp[h0 x (mem_toFinset.1 hx)])]
 have:=hc h hh;simp only[↓reduceIte] at this
 have:=bn hK hu hh;have:=bn hK hv hh
 rcases(by omega:ag K u h=0\/ag K v h=0) with h0 | h0
 · exact hz hu fun x hx=>(eq_or_ne x h).elim (· ▸h0) (fun ex=>(hne x hx ex).1)
 · exact hz hv fun x hx=>(eq_or_ne x h).elim (· ▸h0) (fun ex=>(hne x hx ex).2)
lemma dG{Δ:List (V d)}{u v:V d} (hu:u∈aa Δ) (hv:v∈aa Δ) (hd:dot u v= -1):u+v∈aa Δ:=by
 obtain⟨up,f₁,h₁⟩:=aH.1 hu;obtain⟨vp,f₂,h₂⟩:=aH.1 hv
 refine aH.2 ⟨bv.2 ⟨by
  simp only[c9,cd,dL up,dL vp,hd,aL v u]
  omega,by have:=cZ up;have:=cZ vp;rw[dK];omega⟩,
  fun x=>f₁ x+f₂ x,by simp[h₁,h₂,add_smul,sum_add_distrib]⟩
lemma lp{a b c:V d} (ha:a∈posRoots d) (hb:b∈posRoots d) (hc:c∈posRoots d)
 (hab:dot a b= -1) (hac:dot a c= -1):dot b c≠ -1:=fun hbc=>by
 have h0:a+b+c=0:=ga.1 <| by
  simp only[c9,cd,dL ha,dL hb,dL hc,hab,hac,hbc,aL b a,aL c a,aL c b];omega
 have:=congrArg wt h0;simp only[dK,show wt (0:V d)=0 by simp[wt]] at this
 linarith[cZ ha,cZ hb,cZ hc]
def jf(Δ:List (V d))(w:ae d):Prop:=
 ∀ α∈aa Δ,∀ β∈aa Δ,α+β∈ad Δ w->bK Δ α β<0->α∈ad Δ w
lemma fR{Δ:List (V d)}(hΔ:O Δ)(w:ae d): ao Δ w↔w∈ar Δ/\jf Δ w:=by
 refine cv (fun Δ w=>ao Δ w↔w∈ar Δ/\jf Δ w) (fun _=>by simp[fr,jf,dY,ar])
  (fun g Δ' w hΔ hgw ih=> ?_) (fun g Δ' w hΔ hgw ih=> ?_) Δ w hΔ
 · have hp:=a4 g Δ';have hgm:Y g∈ar (g :: Δ'):=cI List.mem_cons_self
   rw[bg hΔ hgw,ih,<-fb hp]
   refine and_congr ⟨fun h=>by
    simpa[bL] using (ar _).mul_mem hgm h,
    (ar _).mul_mem hgm⟩
    ⟨fun hal α hα β hβ hsum hω=> ?_,fun hal α' hα' β' hβ' hsum' hω'=> ?_⟩
   · by_cases hαg:α=g
     · exact hαg▸hgw
     · by_cases hβg:β=g
       · rw[hβg] at hsum hω
         have hdm:dot g α= -1:=by
          have:=dA (bk hsum)
          simp only[c9,cd,dA hα,hΔ.ax,aL α g] at this;omega
         rw[gi,j5 hΔ (af hα),hdm] at hω;linarith[bn hΔ hα List.mem_cons_self]
       · have hm:=hal _ (a7 hp▸aX hΔ List.mem_cons_self hα hαg)
          _ (a7 hp▸aX hΔ List.mem_cons_self hβ hβg)
          (by
           rw[<-gT,aP hp.symm,dN hΔ List.mem_cons_self hgw,aM hΔ.ax]
           exact⟨(gk hΔ List.mem_cons_self hα hβ).symm,hsum⟩)
          (by rwa[j3 hΔ (af hα) (af hβ)])
         rw[aP hp.symm,dN hΔ List.mem_cons_self hgw,aM hΔ.ax] at hm;exact hm.2
   · rw[<-a7 hp] at hα' hβ'
     have hα'g:α'≠g:=fun e=>hω'.not_ge (e▸lh hΔ (a7 hp▸hβ'))
     rw[aP hp.symm,dN hΔ List.mem_cons_self hgw] at hsum' ⊢
     by_cases hβ'g:β'=g
     · rw[hβ'g] at hsum'
       have hdm:dot g α'= -1:=by
        have:=(eS hΔ.ax _ _).symm.trans (dA (bk hsum'.2))
        simp only[c9,cd,dA hα',hΔ.ax,aL α' g] at this;omega
       have htr:ac g α'=α'+g:=by simp[ac,hdm]
       rw[htr];exact⟨(gk hΔ List.mem_cons_self hα' hΔ.cN).symm,
        k9 (by simpa[<-htr,aM hΔ.ax] using hsum'.2) hgw (dG hα' hΔ.cN (aL g α'▸hdm))⟩
     · have hα:=aX hΔ List.mem_cons_self hα' hα'g
       have hβ:=aX hΔ List.mem_cons_self hβ' hβ'g
       exact⟨fH hΔ List.mem_cons_self hα',hal _ hα _ hβ (gT g α' β'▸hsum'.2) (by
         rwa[<-j3 hΔ (af hα) (af hβ),
         aM hΔ.ax,aM hΔ.ax])⟩
 · rw[bh hΔ hgw,ih w]
   refine⟨fun⟨hw',hal'⟩=> ?_,fun⟨hw,hal⟩=> ?_⟩
   · have hinv:=cg hΔ hw'
     refine⟨dZ (fun _=>mem_cons_of_mem g) hw',fun α hα β hβ hsum hω=> ?_⟩
     rw[hinv] at hsum ⊢;have h0:=(bT hΔ (af (bk hsum))).1
     rw[cm hΔ (af hα) (af hβ) List.mem_cons_self] at h0;have:=bn hΔ hα List.mem_cons_self
     have:=bn hΔ hβ List.mem_cons_self
     have hα':=c3 hΔ hα (by omega)
     have hβ':=c3 hΔ hβ (by omega)
     exact hal' α hα' β hβ' hsum (j4 hΔ (af hα') (af hβ')▸hω)
   · have hgs:=az (Δ:=g :: Δ') List.mem_cons_self
     have hgg:=dQ hΔ List.mem_cons_self
     have hzg0 {u} (hu:u∈aa Δ'):ag (g :: Δ') u g=0:=(bT hΔ (af hu)).1
     have hno {u} (hu:1<= ag (g :: Δ') u g):u∉aa Δ':=fun m=>by linarith[hzg0 m]
     have hpeel {u} (hu:u∈aa (g :: Δ')) (hc:1<= ag (g :: Δ') u g) (hne:u≠g):
      ∃ r∈g :: Δ',dot r u=1/\u-r∈aa (g :: Δ')/\(wt (u-r)).toNat<(wt u).toNat:=by
      obtain⟨r,hr,hd,hs⟩:=ic hΔ hu fun hm=>
       (List.mem_cons.1 hm).elim hne fun h=>hno hc (aT hΔ.tail h)
      have:wt u=wt (u-r)+wt r:=by rw[<-dK];congr 1;abel
      have:=cZ (hΔ.1 r hr);have:=fG hs
      exact⟨r,hr,hd,hs,by omega⟩
     have hsplit {γ} (hγ:γ∈aa (g :: Δ')) (hnot:γ∉aa Δ') (hne:γ≠g):
      ∃ α∈aa (g :: Δ'),∃ β∈aa (g :: Δ'),γ=α+β/\α∉aa Δ'/\bK (g :: Δ') α β<0:=by
      have hcg:1<= ag (g :: Δ') γ g:=by
       have:=bn hΔ hγ List.mem_cons_self
       by_contra h;exact hnot (c3 hΔ hγ (by omega))
      by_cases hcg1:ag (g :: Δ') γ g=1
      · have hdec:∀ {u},u∈aa (g :: Δ')->ag (g :: Δ') u g=1->
         ∃ B:Finset (V d),u=g+∑ b∈B,b/\(∀ b∈B,b∈aa Δ'/\dot g b= -1)/\
          ∀ x∈B,∀ y∈B,x≠y->dot x y=0:=by
         intro u hu huc;generalize hn:(wt u).toNat=n
         induction n using Nat.strong_induction_on generalizing u with | h n ihn=>
         by_cases hug:u=g
         · exact⟨∅,by simp[hug],by simp,by simp⟩
         · obtain⟨r,hr,hru,hu',hlt⟩:=hpeel hu (by omega) hug
           have hru':dot r (u-r)= -1:=by rw[d9,hru,hΔ.aF hr];omega
           rcases List.mem_cons.1 hr with heq | hr'
           · rw[heq] at hru' hu'
             exact⟨{u-g},by simp,by
              simp[c3 hΔ hu' (by
              rw[fN hΔ (af hu) hgs List.mem_cons_self,huc,hgg,sub_self]),
              hru'],by simp⟩
           · have hrp:=aT hΔ.tail hr';have hrr:=hΔ.1 r hr
             have hrg:=hΔ.e9 hr List.mem_cons_self (fP hΔ hrp)
             obtain⟨B,hue,hB,hpw⟩:=ihn _ (hn▸hlt) hu' (by
              rw[fN hΔ (af hu) (az hr) List.mem_cons_self,huc,hzg0 hrp,sub_zero]) rfl
             rw[hue,cd,aL r (∑ _∈B,_),ee,sum_congr rfl fun _ _=>aL _ r] at hru'
             by_cases hex:∃ b∈B,dot r b= -1
             · obtain⟨b,hb,hrb⟩:=hex
               have hrg0:=hrg.resolve_right fun hm=>
                lp hrr hΔ.bM (aS (hB b hb).1) hm hrb (hB b hb).2
               have hb':=dG (hB b hb).1 hrp (aL r b▸hrb)
               have hgb':dot g (b+r)= -1:=by rw[cd,(hB b hb).2,aL g r,hrg0,add_zero]
               rw[<-sum_erase_add _ _ hb,hrb,hrg0] at hru'
               have hz:=(sum_eq_zero_iff_of_nonneg fun c hc=>
                iZ hrr (aS (hB c (Finset.mem_of_mem_erase hc)).1) fun hm=>
                 lp hΔ.bM (aS hb') (aS (hB c (Finset.mem_of_mem_erase hc)).1) hgb'
                  (hB c (Finset.mem_of_mem_erase hc)).2 (by
                   rw[c9,hpw b hb c (Finset.mem_of_mem_erase hc)
                    (mem_erase.1 hc).1.symm,hm,zero_add])).1 (by omega)
               have hd0 {c} (hc:c∈B.erase b):dot (b+r) c=0:=by
                rw[c9,hpw b hb c (Finset.mem_of_mem_erase hc) (mem_erase.1 hc).1.symm,
                 hz c hc,add_zero]
               have hni:b+r∉B.erase b:=fun m=>by linarith[hd0 m,dA hb']
               refine⟨insert (b+r) (B.erase b),by
                rw[sum_insert hni,sub_eq_iff_eq_add.1 hue,<-sum_erase_add _ _ hb];abel,
                fun c hc=>(Finset.mem_insert.1 hc).elim (fun e=>e▸⟨hb',hgb'⟩)
                 fun hc=>hB c (Finset.mem_of_mem_erase hc),?_⟩
               simp only[Finset.mem_insert];rintro x (hx | hx) y (hy | hy) hxy
               exacts[(hxy (hx.trans hy.symm)).elim,hx.symm▸hd0 hy,hy.symm▸aL x _▸hd0 hx,
                hpw x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy]
             · push Not at hex
               have hnn (b) (hb:b∈B):=iZ hrr (aS (hB b hb).1) (hex b hb)
               have hrgm:=hrg.resolve_left fun h0=>by linarith[Finset.sum_nonneg hnn]
               have hz:=(sum_eq_zero_iff_of_nonneg hnn).1 (by omega)
               refine⟨insert r B,by
                rw[sum_insert fun m=>by
                 linarith[hz r m,hΔ.aF hr],
                 sub_eq_iff_eq_add.1 hue];abel,
                fun c hc=>(Finset.mem_insert.1 hc).elim
                 (fun e=>e▸⟨hrp,aL r g▸hrgm⟩) (hB c),?_⟩
               simp only[Finset.mem_insert];rintro x (hx | hx) y (hy | hy) hxy
               exacts[(hxy (hx.trans hy.symm)).elim,hx.symm▸hz y hy,hy.symm▸aL x r▸hz x hx,
                hpw x hx y hy hxy]
        obtain⟨B,hγe,hB,hpw⟩:=hdec hγ hcg1
        have hbp {b} (hb:b∈B):b∈aa (g :: Δ'):=ck (hB b hb).1
        have hωs (u):∀ {S},S⊆B-> ∑ b∈S,bK (g :: Δ') u b=bK (g :: Δ') u (∑ b∈S,b):=by
         intro S;induction S using Finset.induction_on with
         | empty=>simp[bK,j7 hΔ,lm hΔ]
         | insert a S ha ih=>
          intro hS;have hS':=(subset_insert a S).trans hS
          rw[sum_insert ha,sum_insert ha,ih hS',gi _ u (a+_),
           j8 hΔ (af (hbp (hS (Finset.mem_insert_self a S))))
            (gg S (fun c=>c) fun c hc=>af (hbp (hS' hc))),
           gi _ a,gi _ _ u];ring
        have hBs:=gg B (fun c=>c) fun c hc=>af (hbp hc)
        have hneg:∑ b∈B,bK (g :: Δ') γ b<0:=by
         have h1:∑ b∈B,bK (g :: Δ') g b= -(B.card:Int):=by
          rw[sum_congr rfl fun b hb=>by rw[j5 hΔ (af (hbp hb)),hzg0 (hB b hb).1,(hB b hb).2]];simp
         have:=gi (g :: Δ') (∑ b∈B,b) (∑ b∈B,b)
         have:0< B.card:=card_pos.2 <| nonempty_iff_ne_empty.2 fun e=>hne (by simpa[e] using hγe)
         rw[hωs γ Finset.Subset.rfl,hγe,j8 hΔ hgs hBs,<-hωs g Finset.Subset.rfl,h1];omega
        obtain⟨b,hb,hωb⟩:∃ b∈B,bK (g :: Δ') γ b<0:=by
         by_contra h;push Not at h;linarith[Finset.sum_nonneg h]
        have hSp:∀ {S},S⊆B->g+∑ c∈S,c∈aa (g :: Δ'):=by
         intro S;induction S using Finset.induction_on with
         | empty=>simp[hΔ.cN]
         | insert c S hc ih=>
          intro hS;have hS':=(subset_insert c S).trans hS;have hcB:=hS (Finset.mem_insert_self c S)
          rw[sum_insert hc,<-add_assoc,add_right_comm];refine dG (ih hS') (hbp hcB) ?_
          rw[c9,(hB c hcB).2,ee,Finset.sum_eq_zero fun x hx=>
           hpw x (hS' hx) c hcB fun e=>hc (e▸hx),add_zero]
        have hα:=hSp (Finset.erase_subset b B)
        have hge:γ=g+∑ c∈B.erase b,c+b:=by rw[hγe,<-sum_erase_add _ _ hb];abel
        refine⟨_,hα,b,hbp hb,hge,hno ?_,?_⟩
        · rw[cm hΔ hgs (gg _ (fun c=>c) fun c hc=>
           af (hbp (Finset.mem_of_mem_erase hc))) List.mem_cons_self,hgg,
           nB hΔ _ _ (fun c hc=>af (hbp (Finset.mem_of_mem_erase hc)))
            List.mem_cons_self,Finset.sum_eq_zero fun c hc=>
            hzg0 (hB c (Finset.mem_of_mem_erase hc)).1];omega
        · rw[hge,j8 hΔ (af hα) (af (hbp hb))] at hωb
          have:=gi (g :: Δ') b b;omega
      · have h2:∀ {u},u∈aa (g :: Δ')->2<= ag (g :: Δ') u g->
         ∃ α∈aa (g :: Δ'),∃ β∈aa (g :: Δ'),
          u=α+β/\1<= ag (g :: Δ') α g/\1<= ag (g :: Δ') β g:=by
         intro u hu huc;generalize hn:(wt u).toNat=n
         induction n using Nat.strong_induction_on generalizing u with | h n ihn=>
         obtain⟨r,hr,hru,hu',hlt⟩:=hpeel hu (by omega) fun e=>by linarith[e▸huc]
         rcases List.mem_cons.1 hr with heq | hr'
         · rw[heq] at hu';exact⟨g,hΔ.cN,u-g,hu',by abel,by
            omega,by
            rw[fN hΔ (af hu) hgs List.mem_cons_self,hgg];omega⟩
         · have hrz:=hzg0 (aT hΔ.tail hr')
           obtain⟨α,hα,β,hβ,hue,hαc,hβc⟩:=ihn _ (hn▸hlt) hu' (by
            rw[fN hΔ (af hu) (az hr) List.mem_cons_self,hrz]
            omega) rfl
           have hsd:dot r α+dot r β= -1:=by have:=hΔ.aF hr;rw[<-cd,<-hue,d9,hru];omega
           have hup {x} (hx:x∈aa (g :: Δ')) (hxc:1<= ag (g :: Δ') x g)
            (hrx:dot r x= -1):x+r∈aa (g :: Δ')/\1<= ag (g :: Δ') (x+r) g:=
            ⟨dG hx (aT hΔ hr) (aL r x▸hrx),by
             rwa[cm hΔ (af hx) (az hr) List.mem_cons_self,hrz,add_zero]⟩
           by_cases hra:dot r α= -1
           · exact⟨α+r,(hup hα hαc hra).1,β,hβ,by
              rw[sub_eq_iff_eq_add.1 hue];abel,
              (hup hα hαc hra).2,hβc⟩
           · have hrb:dot r β= -1:=by
              by_contra h
              linarith[iZ (hΔ.1 r hr) (aS hα) hra,iZ (hΔ.1 r hr) (aS hβ) h]
             exact⟨α,hα,β+r,(hup hβ hβc hrb).1,by
              rw[sub_eq_iff_eq_add.1 hue];abel,
              hαc,(hup hβ hβc hrb).2⟩
        obtain⟨α,hα,β,hβ,rfl,hαc,hβc⟩:=h2 hγ (by omega)
        have:=dA hγ
        simp only[c9,cd,dA hα,dA hβ,aL β α] at this;have:=dw hΔ (af hα) (af hβ)
        rcases lt_or_gt_of_ne (show bK (g :: Δ') α β≠0 by rw[bK];omega) with h | h
        exacts[⟨α,hα,β,hβ,rfl,hno hαc,h⟩,
         ⟨β,hβ,α,hα,add_comm α β,hno hβc,by rw[gi];omega⟩]
     have hsub_inv (γ) (hγ:γ∈ad (g :: Δ') w):γ∈aa Δ':=by
      generalize hn:(wt γ).toNat=n
      induction n using Nat.strong_induction_on generalizing γ with | h n ihn=>
      by_contra hnot
      obtain⟨α,hα,β,hβ,rfl,hαn,hω⟩:=hsplit (bk hγ) hnot fun e=>hgw (e▸hγ)
      have:=fG hα;have:=fG hβ;rw[dK] at hn
      exact hαn (ihn _ (by omega) α (hal α hα β hβ hγ hω) rfl)
     have hw':w∈ar Δ':=d4 hΔ (dZ (fun _=>mem_cons_of_mem g) (bE hΔ.tail w)) hw (by
       rw[cg hΔ (bE hΔ.tail w),a6 hΔ.tail]
       exact Finset.Subset.antisymm (dC (fun _=>mem_cons_of_mem g) w)
        fun γ hγ=>b6 hγ (hsub_inv γ hγ))▸bE hΔ.tail w
     have hinv:=cg hΔ hw'
     exact⟨hw',fun α hα β hβ hsum hω=>hinv▸hal α (ck hα) β (ck hβ) (hinv.symm▸hsum)
      ((j4 hΔ (af hα) (af hβ)).symm▸hω)⟩
lemma fv{K Δ:List (V d)}(hΔ:O Δ)(hs:K.Sublist Δ) {w:ae d} (hw:ao Δ w):ao K (aD K w):=by
 have hK:=hΔ.sublist hs;have hal:=((fR hΔ w).1 hw).2
 refine(fR hK _).2 ⟨bE hK w,fun α hα β hβ hsum hω=> ?_⟩
 rw[a6 hK] at hsum ⊢
 exact b6 (hal α (cu hs.subset hα) β (cu hs.subset hβ) (dC hs.subset w hsum)
  ((lo hΔ hs (af hα) (af hβ)).symm▸hω)) hα
lemma lq{d:Nat}{Δ:List (V d)}(hΔ:O Δ){b:ae d}(hs:ao Δ b)
 {h₁ h₂:V d} (hh₁:h₁∈Δ) (hh₂:h₂∈Δ) (hne:h₁≠h₂)
 (hd₁:b4 b h₁) (hd₂:b4 b h₂):
 ¬ ap Δ (bl Δ (b*Y h₁)) (b*Y h₂):=by
 revert hs h₁ h₂ hh₁ hh₂ hne hd₁ hd₂
 refine cv (fun Δ b=>ao Δ b->∀ {h₁ h₂},h₁∈Δ->h₂∈Δ->h₁≠h₂->
  b4 b h₁->b4 b h₂-> ¬ ap Δ (bl Δ (b*Y h₁)) (b*Y h₂))
  (fun _ _ _ _ h=>by simp at h) (fun g Δ' b hΔ hgb ih hs h₁ h₂ hh₁ hh₂ hne hd₁ hd₂ hle=> ?_)
  (fun g Δ' b hΔ hgb ih hs h₁ h₂ hh₁ hh₂ hne hd₁ hd₂ hle=> ?_) Δ b hΔ
 · have hp:=a4 g Δ';have hbW:=a5 _ b hΔ hs
   have hi₁:=dt hΔ hbW hh₁ hd₁;have hi₂:=dt hΔ hbW hh₂ hd₂
   by_cases he₁: -(b.1 h₁)=g
   · set β:= -(b.1 h₂)
     have hβi:=gW hΔ hbW hh₂ hd₂
     have hβg:β≠g:=fun e=>hne (b.1.injective (neg_inj.1 (he₁.trans e.symm)))
     have hβ':β∈aa Δ':=by
      have hdle:dot g β<=0:=by rw[<-he₁,e7,e8,neg_neg,b.2];exact hΔ.fa hh₁ hh₂ hne
      set γ:=ac g β;have hγp:=aX hΔ List.mem_cons_self (bk hβi) hβg;have hγs:=af hγp
      have hm {y} (hy:ac g y∈bQ (g :: Δ') b): y∈bQ (Δ' ++ [g]) (Y g*b):=
       (eR hΔ.ax).mem_finset_image.1 (ff hΔ hgb▸hy)
      rcases nE hΔ.rotate _ g (hm (by
        rw[bI hΔ.ax,<-neg_eq_iff_eq_neg.1 he₁]
        exact ll hΔ hs hh₁ hd₁)) (-γ)
       (hm (by
        simp[γ,b8,aM hΔ.ax,β,
        ll hΔ hs hh₂ hd₂]))
       (fun e=>be (aS hγp) (e▸hΔ.bM)) with h0 | h0
      · rw[lg hΔ (ft hγs),e8,gX hΔ hγs List.mem_cons_self] at h0
        refine c3 hΔ (bk hβi) ?_
        rw[<-aM hΔ.ax β,il hΔ List.mem_cons_self hγs List.mem_cons_self];simp;omega
      · rw[eJ hΔ (ft hγs),gX hΔ hγs List.mem_cons_self] at h0
        have hγ':=c3 hΔ hγp (by omega)
        have h1:=jY hΔ hγ';have h2:dot g γ= -dot g β:=by simp only[γ,ac,d9,cY,hΔ.ax];ring
        have hd0:dot g β=0:=by dsimp only[γ,β] at h2 hdle ⊢;omega
        have he:γ=β:=by simp[γ,ac,hd0]
        exact he▸hγ'
     have hue:b*Y h₁=Y g*b:=by
      simpa[neg_eq_iff_eq_neg.1 he₁,ib,mul_assoc] using congrArg (· *b) (gd b (hΔ.aF hh₁))
     rw[dE hΔ (by simp[hi₁,he₁]),fd hΔ.tail (hue▸fv hΔ.rotate (sublist_append_left Δ' [g])
       ((bg hΔ hgb).1 hs))] at hle
     refine(mem_erase.1 (hi₂▸hle ?_)).1 rfl
     rw[cg hΔ (bE hΔ.tail _),a6 hΔ.tail]
     exact b6 (hi₁▸mem_erase.2 ⟨he₁.symm▸hβg,hβi⟩) hβ'
   · have hg₁:g∈ad (g :: Δ') (b*Y h₁):=hi₁▸mem_erase.2 ⟨Ne.symm he₁,hgb⟩
     have hgp₁:=ik hΔ hg₁
     by_cases he₂: -(b.1 h₂)=g
     · exact(mem_erase.1 (he₂▸hi₂▸hle hgp₁)).1 rfl
     · have hg₂:g∈ad (g :: Δ') (b*Y h₂):=hi₂▸mem_erase.2 ⟨Ne.symm he₂,hgb⟩
       have hle':=(dr hp).1 ((d5 hΔ List.mem_cons_self hgp₁ hg₂).2 hle)
       rw[dP hΔ hg₁,bL,<-mul_assoc,<-mul_assoc] at hle';have hng:=db hΔ List.mem_cons_self hgb
       exact ih ((bg hΔ hgb).1 hs) (hp.subset hh₁) (hp.subset hh₂) hne
        (i3 hΔ hbW List.mem_cons_self hh₁ hd₁ fun e=>hng (e▸hg₁))
        (i3 hΔ hbW List.mem_cons_self hh₂ hd₂ fun e=>hng (e▸hg₂)) hle'
 · have hs':=(bh hΔ hgb).1 hs
   have hbW':=a5 Δ' b hΔ.tail hs'
   have hh₁':=(List.mem_cons.1 hh₁).resolve_left fun e=>je hΔ hbW' (e▸hd₁)
   have hh₂':=(List.mem_cons.1 hh₂).resolve_left fun e=>je hΔ hbW' (e▸hd₂)
   rw[dE hΔ fun hm=>hgb <| Finset.mem_of_mem_erase
    (dt hΔ (dZ (fun _=>mem_cons_of_mem g) hbW') hh₁ hd₁▸hm),
    fK hΔ.tail ((ar Δ').mul_mem hbW' (cI hh₁')),ap,
    cg hΔ (a5 Δ' _ hΔ.tail (fs hΔ.tail _)),
    cg hΔ ((ar Δ').mul_mem hbW' (cI hh₂'))] at hle
   exact ih b hs' hh₁' hh₂' hne hd₁ hd₂ hle
inductive aN (d:Nat) where
 | neg:V d->aN d
 | pos:V d->aN d
 deriving DecidableEq
def aG{d:Nat}(Δ:List (V d)):Finset (aN d):=
 Δ.toFinset.image .neg∪(aa Δ).image .pos
lemma bz{d:Nat}{Δ:List (V d)}{x:aN d}:
 x∈aG Δ↔(∃ r∈Δ,x= .neg r)\/(∃ β∈aa Δ,x= .pos β):=by
 cases x<;>simp[aG,eq_comm]
lemma cn{d:Nat}{Δ:List (V d)}{r:V d}: .neg r∈aG Δ↔r∈Δ:=by simp[bz]
lemma bc{d:Nat}{Δ:List (V d)}{β:V d}: .pos β∈aG Δ↔β∈aa Δ:=by simp[bz]
lemma fg{d:Nat}{Δ₁ Δ₂:List (V d)}(hp:Δ₁.Perm Δ₂):
 aG Δ₁=aG Δ₂:=by ext;simp only[bz,a7 hp,hp.mem_iff]
lemma ka{d:Nat}{Δ:List (V d)}(hΔ:O Δ): (aG Δ).card=Δ.length+(aa Δ).card:=by
 rw[aG,card_union_of_disjoint (Finset.disjoint_left.2 fun _ hx hy=>by
  obtain⟨_,_,rfl⟩:=mem_image.1 hx;obtain⟨_,_,h⟩:=mem_image.1 hy;cases h),
  card_image_of_injective _ fun _ _ h=>by cases h;rfl,
  card_image_of_injective _ fun _ _ h=>by cases h;rfl,toFinset_card_of_nodup hΔ.nodup]
def aj{d:Nat}(g:V d):aN d->aN d
 | .neg r=>if r=g then .pos g else .neg r
 | .pos β=>if β=g then .neg g else if β= -g then .pos (-g) else .pos (ac g β)
lemma bY{d:Nat}{g β:V d}(hg:g∈posRoots d)(hβ:β∈posRoots d)(h:β≠g):
 aj g (.pos β)= .pos (ac g β):=by
 simp[aj,h,show β≠ -g from fun e=>be hg (e▸hβ)]
lemma dx{d:Nat}{g:V d}(hgd:dot g g=2):Function.Involutive (aj g):=by
 rintro(r | β)
 · by_cases h:r=g<;>simp[aj,h]
 · by_cases h1:β=g
   · simp[aj,h1]
   · by_cases h2:β= -g
     · simp[aj,h2,show -g≠g from fun e=>by simpa[e7,hgd] using congrArg (dot · g) e]
     · have n1:ac g β≠g:=fun e=>h2 (by rw[<-aM hgd β,e,bI hgd])
       have n2:ac g β≠ -g:=fun e=>h1 (by rw[<-aM hgd β,e,b8,bI hgd,neg_neg])
       simp[aj,h1,h2,n1,n2,aM hgd]
lemma fh{d:Nat}{g:V d}(hgd:dot g g=2): Function.Injective (aj g):=(dx hgd).injective
lemma dR{g:V d}(hgd:dot g g=2){s:Finset (aN d)} {x:aN d}:x∈s.image (aj g)↔aj g x∈s:=
 ⟨fun h=>by
  obtain⟨_,hy,rfl⟩:=mem_image.1 h;rwa[dx hgd],
  fun h=>mem_image.2 ⟨_,h,dx hgd x⟩⟩
lemma fw{d:Nat}{Δ:List (V d)}(hΔ:O Δ){g:V d} (hg:g∈Δ) {x:aN d}:aj g x∈aG Δ↔x∈aG Δ:=by
 have hgd:=hΔ.aF hg
 cases x with
 | neg r=>by_cases h:r=g<;>simp[aj,h,bc,cn,hg,aT hΔ hg]
 | pos β=>
  by_cases h:β=g
  · simp[aj,h,bc,cn,hg,aT hΔ hg]
  · by_cases h2:β= -g
    · subst h2;simp[aj,h,bc,show -g∉aa Δ from fun hm=>be (hΔ.1 g hg) (aS hm)]
    · simp only[aj,if_neg h,if_neg h2,bc]
      exact⟨fun hβ=>by
       simpa[aM hgd] using aX hΔ hg hβ (fun e=>h2 (by rw[<-aM hgd β,e,bI hgd])),
       fun hβ=>aX hΔ hg hβ h⟩
def c5(f:V d->V d):aN d->aN d
 | .neg r=> .neg (f r)
 | .pos β=> .pos (f β)
def ah{d:Nat}:List (V d)->ae d->Finset (aN d):=
 eG (fun _=>∅) (fun g _ _ s=>s.image (aj g)) (fun g _ w f=>insert (.neg g) (f w))
lemma g6{d:Nat}(w:ae d):ah ([]:List (V d)) w=∅:=rfl
lemma bA{d:Nat}{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {w:ae d} (hgw:g∈ad (g :: Δ') w):
 ah (g :: Δ') w=(ah (Δ' ++ [g]) (Y g*w)).image (aj g):=
 i6 _ _ _ (fun _ _ w _ _ h=>by rw[h w]) hΔ hgw
lemma br{d:Nat}{g:V d}{Δ':List (V d)}(_:O (g :: Δ')) {w:ae d} (hgw:g∉ad (g :: Δ') w):
 ah (g :: Δ') w=insert (.neg g) (ah Δ' w):=
 i7 _ _ _ (fun _ _ w _ _ h=>congrArg _ (h w)) hgw
lemma cJ{d:Nat}{Δ:List (V d)}(hΔ:O Δ)(w:ae d): ah Δ w⊆aG Δ:=by
 refine cv (fun Δ w=>ah Δ w⊆aG Δ) (fun _=>by simp[g6]) (fun g Δ' _ hΔ hgw ih _ hx=>by
   obtain⟨_,hy,rfl⟩:=mem_image.1 (bA hΔ hgw▸hx)
   rw[fw hΔ List.mem_cons_self,fg (a4 g Δ')];exact ih hy)
  (fun g _ w hΔ hgw ih _ hx=>by
   rcases Finset.mem_insert.1 (br hΔ hgw▸hx) with rfl | hx
   · exact cn.2 List.mem_cons_self
   · rcases bz.1 (ih w hx) with ⟨r,hr,rfl⟩ | ⟨β,hβ,rfl⟩
     exacts[cn.2 (mem_cons_of_mem g hr),bc.2 (ck hβ)]) Δ w hΔ
lemma g7{d:Nat}{Δ:List (V d)}(hΔ:O Δ)(w:ae d): (ah Δ w).card=Δ.length:=by
 refine cv (fun Δ w=>(ah Δ w).card=Δ.length) (fun _=>by simp[g6]) (fun _ _ _ hΔ hgw ih=>by
   simp[bA hΔ hgw,card_image_of_injective _ (fh hΔ.ax),ih])
  (fun _ _ w hΔ hgw ih=>by
   rw[br hΔ hgw,card_insert_of_notMem fun hm=>hΔ.a8 (cn.1 (cJ hΔ.tail w hm)),ih w];rfl) Δ w hΔ
lemma dS{d:Nat}{Δ:List (V d)}(hΔ:O Δ){w:ae d} {β:V d} (hm: .pos β∈ah Δ w):β∈ad Δ w:=by
 refine(cv (fun Δ w=>∀ {β},.pos β∈ah Δ w->β∈ad Δ w)
  (fun _ _ h=>by simp[g6] at h) (fun g Δ' w hΔ hgw ih {β} hm=> ?_)
  (fun g _ w hΔ hgw ih {_} hm=>dC (fun _=>mem_cons_of_mem g) w <|
   ih w ((Finset.mem_insert.1 (br hΔ hgw▸hm)).resolve_left (by simp))) Δ w hΔ) hm
 have hβ:=aS (bc.1 (cJ hΔ w hm));rw[bA hΔ hgw,dR hΔ.ax] at hm
 refine(eq_or_ne β g).elim (· ▸hgw) fun e=> ?_
 have h1:=ih (bY hΔ.bM hβ e▸hm)
 rw[aP (a4 g Δ').symm,dN hΔ List.mem_cons_self hgw,aM hΔ.ax] at h1;exact h1.2
lemma eo{d:Nat}{Δ:List (V d)}(hΔ:O Δ){w:ae d} (hs:ao Δ w) {r:V d} (hr:r∈Δ):
 .neg r∈ah Δ w↔∀ β∈ad Δ w,ag Δ β r=0:=by
 refine(cv (fun Δ w=>ao Δ w->∀ {r},r∈Δ->(.neg r∈ah Δ w↔∀ β∈ad Δ w,ag Δ β r=0))
  (fun _ _ _ h=>by simp at h) (fun g Δ' w hΔ hgw ih hs {r} hr=> ?_)
  (fun g Δ' w hΔ hgw ih hs {r} hr=> ?_) Δ w hΔ) hs hr
 · have hp:=a4 g Δ'
   rw[bA hΔ hgw,dR hΔ.ax]
   by_cases hrg:r=g
   · rw[hrg];simp only[aj,↓reduceIte]
     exact⟨fun hm=>absurd (aP hp.symm _▸dS hΔ.rotate hm) (db hΔ List.mem_cons_self hgw),
      fun hall=>by simpa[dQ hΔ List.mem_cons_self] using hall g hgw⟩
   · simp only[aj,if_neg hrg,ih ((bg hΔ hgw).1 hs) (hp.subset hr)]
     have hc {β} (hβ:β∈aa (g :: Δ')): ag (Δ' ++ [g]) (ac g β) r=ag (g :: Δ') β r:=by
      simp[cO hΔ hp (eI List.mem_cons_self (af hβ)) hr,il hΔ List.mem_cons_self (af hβ) hr,hrg]
     refine⟨fun hall β hβ=>(eq_or_ne β g).elim
      (fun e=>by simp[e,ci hΔ List.mem_cons_self hr,hrg]) fun e=>
       (hc (bk hβ)).symm.trans <| hall _ (by
        rw[aP hp.symm,dD hΔ List.mem_cons_self w hgw]
        exact mem_image_of_mem _ (mem_erase.2 ⟨e,hβ⟩)),fun hall γ hγ=> ?_⟩
     obtain⟨β,hβ,rfl⟩:=mem_image.1 (dD hΔ List.mem_cons_self w hgw▸aP hp.symm _▸hγ)
     exact(hc (bk (Finset.mem_of_mem_erase hβ))).trans (hall β (Finset.mem_of_mem_erase hβ))
 · have hs':=(bh hΔ hgw).1 hs
   have hinv:=cg hΔ (a5 Δ' w hΔ.tail hs');rw[br hΔ hgw];rcases List.mem_cons.1 hr with rfl | hr'
   · simp only[Finset.mem_insert_self,true_iff,hinv]
     exact fun _ hβ=>(bT hΔ (af (bk hβ))).1
   · simp only[Finset.mem_insert,aN.neg.injEq,show r≠g from fun e=>hΔ.a8 (e▸hr'),
      false_or,ih w hs' hr',hinv]
     exact forall₂_congr fun _ hβ=>by rw[(bT hΔ (af (bk hβ))).2 r hr']
lemma kb{Δ:List (V d)}(hΔ:O Δ){w:ae d}(hs:ao Δ w)
 {r:V d} (hr:r∈Δ) (hi:r∈ad Δ w): .neg r∉ah Δ w:=fun hm=>by
 simpa[dQ hΔ hr] using (eo hΔ hs hr).1 hm r hi
lemma kc{d:Nat}{Δ:List (V d)}(hΔ:O Δ){a w:ae d}
 (hsa:ao Δ a) (hsw:ao Δ w) (hle:ap Δ a w) {r:V d}
 (hm: .neg r∈ah Δ w): .neg r∈ah Δ a:=
 have hr:=cn.1 (cJ hΔ w hm)
 (eo hΔ hsa hr).2 fun β hβ=>(eo hΔ hsw hr).1 hm β (hle hβ)
lemma jg{K Δ:List (V d)}(hΔ:O Δ)(hs:K.Sublist Δ){β:V d}:
 β∈aa K↔β∈aa Δ/\∀ q∈Δ,q∉K->ag Δ β q=0:=by
 refine⟨fun hβ=>⟨cu hs.subset hβ,fun q hq hnq=>by
  simp[fu hΔ hs (af hβ) hq,hnq]⟩,fun⟨hβ,h0⟩=>
  aH.2 ⟨aS hβ,fun x=>(ag Δ β x).toNat,?_⟩⟩
 rw[sum_congr rfl fun x hx=>by rw[Int.toNat_of_nonneg (bn hΔ hβ (hs.subset (mem_toFinset.1 hx)))]]
 exact(cw hΔ (af hβ)).trans
  (sum_subset (fun x hx=>mem_toFinset.2 (hs.subset (mem_toFinset.1 hx))) fun x hx hnx=>by
   simp[h0 x (mem_toFinset.1 hx) (mt mem_toFinset.2 hnx)]).symm
lemma ip{Δ:List (V d)}(hΔ:O Δ){r:V d}(hr:r∈Δ){β:V d}:
 β∈aa (Δ.erase r)↔β∈aa Δ/\ag Δ β r=0:=by
 rw[jg hΔ erase_sublist]
 exact and_congr_right' ⟨fun h=>h r hr (nodup_cons.1 (hΔ.nodup.perm (perm_cons_erase hr))).1,
  fun h q hq hnq=>(eq_or_ne q r).elim (· ▸h) fun e=>absurd ((List.mem_erase_of_ne e).2 hq) hnq⟩
lemma lr{K Δ:List (V d)}(hΔ:O Δ)(hs:K.Sublist Δ) {u:ae d} (hsu:ao K u):ao Δ u:=by
 have hK:=hΔ.sublist hs;obtain⟨huW,hal⟩:=(fR hK u).1 hsu;have hinv:=ef hΔ hK hs.subset huW
 refine(fR hΔ u).2 ⟨dZ hs.subset huW,fun α hα β hβ hab hom=> ?_⟩
 rw[hinv] at hab ⊢
 have h0 (q) (hq:q∈Δ) (hnq:q∉K):ag Δ α q=0/\ag Δ β q=0:=by
  have:=((jg hΔ hs).1 (bk hab)).2 q hq hnq
  rw[cm hΔ (af hα) (af hβ) hq] at this;have:=bn hΔ hα hq;have:=bn hΔ hβ hq;omega
 have hαK:=(jg hΔ hs).2 ⟨hα,fun q hq hnq=>(h0 q hq hnq).1⟩
 have hβK:=(jg hΔ hs).2 ⟨hβ,fun q hq hnq=>(h0 q hq hnq).2⟩
 exact hal α hαK β hβK hab (lo hΔ hs (af hαK) (af hβK)▸hom)
lemma fS{d:Nat}{Δ:List (V d)}(hΔ:O Δ){r:V d}(hr:r∈Δ)
 (w:ae d):(ao Δ w/\ .neg r∈ah Δ w)↔ao (Δ.erase r) w:=by
 have hsub:(Δ.erase r).Sublist Δ:=erase_sublist;have hK:=hΔ.sublist hsub
 refine⟨fun⟨hs,hm⟩=> ?_,fun hsK=> ?_⟩
 · suffices aD (Δ.erase r) w=w from this▸fv hΔ hsub hs
   refine d4 hΔ (dZ hsub.subset (bE hK w)) (a5 Δ w hΔ hs) ?_
   rw[ef hΔ hK hsub.subset (bE hK w),a6 hK];ext β;simp only[aw,ip hΔ hr]
   exact⟨fun⟨⟨h1,_⟩,h2⟩=>⟨h1,h2⟩,
    fun⟨h1,h2⟩=>⟨⟨h1,(eo hΔ hs hr).1 hm β (aw.2 ⟨h1,h2⟩)⟩,h2⟩⟩
 · have hs:=lr hΔ hsub hsK
   exact⟨hs,(eo hΔ hs hr).2 fun β hβ=>((ip hΔ hr).1 <| bk <|
    ef hΔ hK hsub.subset (a5 _ w hK hsK)▸hβ).2⟩
lemma jh{d:Nat}{Δ:List (V d)}(hΔ:O Δ){r:V d}(hr:r∈Δ) {w:ae d} (hsK:ao (Δ.erase r) w):
 ah Δ w=insert (.neg r) (ah (Δ.erase r) w):=by
 refine(cv (fun L u=>∀ {q},q∈L->ao (L.erase q) u->ah L u=insert (.neg q) (ah (L.erase q) u))
  (fun _ _ h=>by simp at h) (fun g L' u hL hgu ih {q} hq hsu=> ?_)
  (fun g L' u hL hgu ih {q} hq hsu=> ?_) Δ w hΔ) hr hsK
 · have hK:=hL.sublist (erase_sublist (a:=q))
   have hinv:=ef hL hK erase_sublist.subset (a5 _ u hK hsu)
   by_cases hqg:q=g
   · rw[hqg,erase_cons_head] at hsu hK
     exact(io hL (a5 L' u hK hsu) hgu).elim
   · have hq':=(List.mem_cons.1 hq).resolve_left hqg
     have her:(g :: L').erase q=g :: L'.erase q:=erase_cons_tail (by simp[Ne.symm hqg])
     rw[her] at hsu hinv hK ⊢;have hguK:g∈ad (g :: L'.erase q) u:=hinv▸hgu
     have her2:(L' ++ [g]).erase q=L'.erase q ++ [g]:=erase_append_left [g] hq'
     have hih:=ih (mem_append_left _ hq') (her2▸(bg hK hguK).1 hsu);rw[her2] at hih
     rw[bA hL hgu,bA hK hguK,hih,image_insert];simp[aj,hqg]
 · by_cases hqg:q=g
   · rw[hqg,br hL hgu,erase_cons_head]
   · have her:(g :: L').erase q=g :: L'.erase q:=erase_cons_tail (by simp[Ne.symm hqg])
     have hK:=her▸hL.sublist (erase_sublist (a:=q));rw[her] at hsu ⊢
     have hguK:g∉ad (g :: L'.erase q) u:=fun h=>hgu (dC erase_sublist.subset u (her▸h))
     rw[br hL hgu,br hK hguK,
      ih u ((List.mem_cons.1 hq).resolve_left hqg) ((bh hK hguK).1 hsu),insert_comm]
def co{d:Nat}(Δ:List (V d))(θ:V d->Int):Prop:=(∀ u v,aB Δ u->aB Δ v->θ (u+v)=θ u+θ v)/\
 (∀ m:Int,∀ u,aB Δ u->θ (m•u)=m*θ u)
lemma co.neg{d:Nat}{Δ:List (V d)}{θ:V d->Int}(h:co Δ θ)
 {u:V d} (hu:aB Δ u):θ (-u)= -θ u:=by simpa using h.2 (-1) u hu
lemma co.zero{d:Nat}{Δ:List (V d)}{θ:V d->Int}(h:co Δ θ):
 θ 0=0:=by simpa using h.2 0 0 ⟨0,by simp⟩
lemma co.sum{d:Nat}{α:Type*}{Δ:List (V d)}{θ:V d->Int}(h:co Δ θ)
 (s:Finset α) (f:α->V d) (hf:∀ a∈s,aB Δ (f a)):
 θ (∑ a∈s,f a)=∑ a∈s,θ (f a):=by
 induction s using Finset.induction_on with
 | empty=>simp[h.zero]
 | insert a s han ih=>
  have hf':=fun b hb=>hf b (mem_insert_of_mem hb)
  rw[sum_insert han,sum_insert han,h.1 _ _ (hf a (Finset.mem_insert_self _ _)) (gg s f hf'),ih hf']
lemma co.ls{Δ:List (V d)}{θ:V d->Int}(h:co Δ θ) {g:V d} (hg:g∈Δ):co Δ fun x=>θ (ac g x):=
 ⟨fun _ _ hu hv=>by
  dsimp;rw[gT];exact h.1 _ _ (eI hg hu) (eI hg hv),
  fun m _ hu=>by dsimp;rw[i0];exact h.2 m _ (eI hg hu)⟩
lemma co.mono{d:Nat}{K Δ:List (V d)}{θ:V d->Int}(h:co Δ θ) (hsub:∀ x∈K,x∈Δ):co K θ:=
 ⟨fun u v hu hv=>h.1 u v (dd hsub hu) (dd hsub hv),fun m u hu=>h.2 m u (dd hsub hu)⟩
lemma lu{Δ:List (V d)}(hΔ:O Δ){g:V d}(hg:g∈Δ)
 {θ:V d->Int} (hθ:co Δ θ) (hnz:∀ β∈aa Δ,θ β≠0) {β:V d}
 (hβ:β∈aa Δ):θ (ac g β)≠0:=
 (eq_or_ne β g).elim (fun e=>by
  rw[e,bI (hΔ.aF hg),hθ.neg (az hg)]
  exact neg_ne_zero.2 (hnz g (aT hΔ hg))) fun e=>hnz _ (aX hΔ hg hβ e)
lemma nF{d:Nat}{Δ:List (V d)}(hΔ:O Δ)
 {θ:V d->Int} (hθ:co Δ θ) (hnz:∀ β∈aa Δ,θ β≠0):
 ∃ v∈ar Δ,ad Δ v=(aa Δ).filter fun β=>θ β<0:=by
 induction hk:((aa Δ).filter fun β=>θ β<0).card generalizing θ with
 | zero=>exact⟨1,(ar Δ).one_mem,by rw[dM,card_eq_zero.1 hk]⟩
 | succ k ih=>
  obtain⟨β₀,hβ₀f⟩:=card_pos.1 (by rw[hk];exact Nat.succ_pos k)
  obtain⟨hβ₀,hβ₀lt⟩:=Finset.mem_filter.1 hβ₀f
  obtain⟨r,hr,hrlt⟩:∃ r∈Δ,θ r<0:=by
   by_contra hno;push Not at hno;obtain⟨_,f,hf⟩:=aH.1 hβ₀
   refine hβ₀lt.not_ge ?_
   rw[hf,hθ.sum _ _ fun x hx=>dc _ (az (mem_toFinset.1 hx))]
   exact Finset.sum_nonneg fun x hx=>by
    rw[hθ.2 _ _ (az (mem_toFinset.1 hx))]
    exact mul_nonneg (Nat.cast_nonneg _) (hno x (mem_toFinset.1 hx))
  have hrd:=hΔ.aF hr
  have hfeq:(aa Δ).filter (fun β=>θ (ac r β)<0)=
   (((aa Δ).filter fun β=>θ β<0).erase r).image (ac r):=by
   ext γ;simp only[Finset.mem_filter,mem_image,mem_erase]
   refine⟨fun⟨hγ,hlt⟩=>⟨ac r γ,⟨fH hΔ hr hγ,aX hΔ hr hγ
    fun e=>by rw[e,bI hrd,hθ.neg (az hr)] at hlt;omega,hlt⟩,
    aM hrd γ⟩,fun⟨β,⟨hbr,hβ,hlt⟩,e⟩=>
    e▸⟨aX hΔ hr hβ hbr,by rwa[aM hrd]⟩⟩
  have hrm:r∈(aa Δ).filter fun β=>θ β<0:=Finset.mem_filter.2 ⟨aT hΔ hr,hrlt⟩
  obtain⟨v',hv',hinv'⟩:=ih (hθ.ls hr) (fun _=>lu hΔ hr hθ hnz)
   (by rw[hfeq,card_image_of_injective _ (eR hrd),card_erase_of_mem hrm,hk];rfl)
  refine⟨Y r*v',(ar Δ).mul_mem (cI hr) hv',?_⟩
  rw[dq hΔ hr v' (by simp[hinv',bI hrd,hθ.neg (az hr)];omega),hinv',hfeq,image_image]
  ext γ;by_cases e:γ=r<;>simp[e,hrm,aM hrd]
lemma lv{Δ:List (V d)}(hΔ:O Δ){w:ae d}
 (hs:ao Δ w) {θ₀:V d->Int} (hθ₀:co Δ θ₀) (hge:∀ c∈bQ Δ w,0<= θ₀ c):
 ∃ (θ₁:V d->Int) (M:Nat) (v:ae d),(∀ γ∈aa Δ,(θ₁ γ).natAbs< M)/\
  co Δ θ₁/\co Δ (fun x=>(M:Int)*θ₀ x+θ₁ x)/\
  (∀ γ∈aa Δ,(M:Int)*θ₀ γ+θ₁ γ≠0)/\bl Δ v=w/\
  ad Δ v=(aa Δ).filter fun β=>(M:Int)*θ₀ β+θ₁ β<0:=by
 obtain⟨θ₁,hθ₁,hnz₁,hch₁⟩:∃ θ₁:V d->Int,co Δ θ₁/\
  (∀ β∈aa Δ,θ₁ β≠0)/\∀ c∈bQ Δ w,0< θ₁ c:=by
  refine cv (fun Δ w=>∃ θ₁:V d->Int,co Δ θ₁/\
   (∀ β∈aa Δ,θ₁ β≠0)/\∀ c∈bQ Δ w,0< θ₁ c)
   (fun _=>⟨0,⟨by simp,by simp⟩,by simp[dY],by simp[im]⟩)
   (fun g Δ' _ hΔ hgw ih=> ?_) (fun g Δ' w hΔ hgw ih=> ?_) Δ w hΔ
  · have hp:=a4 g Δ';obtain⟨φ,hφ,hnz,hch⟩:=ih
    exact⟨fun x=>φ (ac g x),(hφ.mono hp.subset).ls List.mem_cons_self,
     fun _=>lu hΔ List.mem_cons_self (hφ.mono hp.subset) fun β hβ=>hnz β (a7 hp▸hβ),
     fun c hc=>by
      obtain⟨c',hc',rfl⟩:=mem_image.1 (ff hΔ hgw▸hc)
      simpa[aM hΔ.ax] using hch c' hc'⟩
  · obtain⟨φ,hφ,hnz,hch⟩:=ih w
    let p (x:V d):=x-ag (g :: Δ') x g•g
    have hsp {x} (hx:aB (g :: Δ') x):aB Δ' (p x):=⟨ag (g :: Δ') x,by
     have h1:=cw hΔ hx;rw[toFinset_cons,sum_insert (mt mem_toFinset.1 hΔ.a8)] at h1
     exact(eq_sub_of_add_eq' h1.symm).symm⟩
    let B:Nat:=(aa (g :: Δ')).sup (fun β=>(φ (p β)).natAbs)+1
    refine⟨fun x=>B*ag (g :: Δ') x g+φ (p x),⟨fun u v hu hv=>by
      dsimp;rw[cm hΔ hu hv List.mem_cons_self,show p (u+v)=p u+p v by
       simp only[p,cm hΔ hu hv List.mem_cons_self,add_smul];abel,
       hφ.1 _ _ (hsp hu) (hsp hv)];ring,
      fun m u hu=>by
       dsimp;rw[eT hΔ m hu List.mem_cons_self,show p (m•u)=m•p u by
        simp only[p,eT hΔ m hu List.mem_cons_self,smul_sub,mul_smul],
        hφ.2 m _ (hsp hu)];ring⟩,fun β hβ=> ?_,fun c hc=> ?_⟩
    · dsimp;have:=bn hΔ hβ List.mem_cons_self
      by_cases h0:ag (g :: Δ') β g=0
      · simpa[p,h0] using hnz β (c3 hΔ hβ h0)
      · have:(φ (p β)).natAbs< B:=Nat.lt_succ_of_le (le_sup (f:=fun β=>(φ (p β)).natAbs) hβ)
        have:=le_mul_of_one_le_right (Nat.cast_nonneg (α:=Int) B) (by omega:1<= ag (g :: Δ') β g)
        omega
    · rw[eU hΔ hgw] at hc;rcases Finset.mem_insert.1 hc with rfl | hc'
      · dsimp[p];rw[dQ hΔ List.mem_cons_self,one_smul,sub_self,hφ.zero,
         mul_one,add_zero];exact_mod_cast Nat.succ_pos _
      · simpa[p,(bT hΔ (c4 hΔ.tail w hc')).1] using hch c hc'
 let M:Nat:=(aa Δ).sup (fun γ=>(θ₁ γ).natAbs)+1
 have hM (γ) (hγ:γ∈aa Δ):(θ₁ γ).natAbs< M:=
  Nat.lt_succ_of_le (le_sup (f:=fun γ=>(θ₁ γ).natAbs) hγ)
 let θ (x:V d):Int:=M*θ₀ x+θ₁ x
 have hθ:co Δ θ:=⟨fun a b ha hb=>by
   simp only[θ,hθ₀.1 a b ha hb,hθ₁.1 a b ha hb];ring,
   fun m a ha=>by simp only[θ,hθ₀.2 m a ha,hθ₁.2 m a ha];ring⟩
 have hnz (γ) (hγ:γ∈aa Δ):θ γ≠0:=by
  by_cases h0:θ₀ γ=0
  · simpa[θ,h0] using hnz₁ γ hγ
  · have:=hM γ hγ
    have h1:=le_mul_of_one_le_right (Nat.cast_nonneg (α:=Int) M)
     (by have:=abs_pos.2 h0;omega:1<= |θ₀ γ|)
    rcases le_or_gt 0 (θ₀ γ) with hp | hn
    · rw[abs_of_nonneg hp] at h1;dsimp[θ];omega
    · rw[abs_of_neg hn,mul_neg] at h1;dsimp[θ];omega
 obtain⟨v,_,hinv⟩:=nF hΔ hθ hnz;refine⟨θ₁,M,v,hM,hθ₁,hθ,hnz,?_,hinv⟩
 have hch (c) (hc:c∈bQ Δ w):0< θ c:=by
  have:=mul_nonneg (Nat.cast_nonneg (α:=Int) M) (hge c hc);have:=hch₁ c hc;dsimp[θ];omega
 have hco:g4 Δ w v:=fun c hc=>
  ⟨fun _ hm=>by
   rw[hinv,Finset.mem_filter] at hm;linarith[hch c hc],
   fun hn=>by rw[hinv,Finset.mem_filter];exact⟨hn,by linarith[hθ.neg (c4 hΔ w hc),hch c hc]⟩⟩
 clear* - hΔ hs hco
 refine(cv (fun L u=>ao L u->∀ z,g4 L u z->bl L z=u)
  (fun _ hs _ _=>by rw[i9,(fr _).1 hs]) (fun g Δ' u hL hgu ih hs z hc=> ?_)
  (fun g Δ' u hL hgu ih hs z hc=> ?_) Δ w hΔ) hs v hco
 · have hp:=a4 g Δ'
   have hsym (β:V d):(Y g*z).1.symm β=z.1.symm (ac g β):=by
    change z.1.symm ((Y g).1.symm β)=_;rw[fp hL.ax]
   have hpi:=ih ((bg hL hgu).1 hs) (Y g*z) fun y hy=>by
    obtain⟨hxp,hxn⟩:=hc (ac g y) (by rw[ff hL hgu];exact mem_image_of_mem _ hy)
    rw[aP hp.symm,<-a7 hp];refine⟨fun hyp hm=> ?_,fun hyn=> ?_⟩
    · by_cases e:y=g
      · rw[e,bI hL.ax,neg_neg] at hxn
        exact db hL List.mem_cons_self (hxn hL.cN) (by rwa[e] at hm)
      · have ht:=aX hL List.mem_cons_self hyp e
        have h2:=(aw.1 hm).2;rw[hsym] at h2;exact hxp ht (aw.2 ⟨ht,h2⟩)
    · by_cases e: -y=g
      · rw[neg_eq_iff_eq_neg.1 e,b8,bI hL.ax,neg_neg] at hxp
        rw[e];exact fI hL List.mem_cons_self (hxp hL.cN)
      · refine aw.2 ⟨hyn,?_⟩
        rw[hsym,b8];exact(aw.1 (hxn (by rw[<-b8];exact aX hL List.mem_cons_self hyn e))).2
   have hgz:g∈ad (g :: Δ') z:=by
    by_contra hgn
    have hgm:g∈Δ' ++ [g]:=by simp
    have h1:=fq hL.rotate hgm
    have hm:=jd hL.rotate (u:=Y g) (v:=Y g*z) (by
     rw[ap,h1,singleton_subset_iff,aP hp.symm]
     exact fI hL List.mem_cons_self hgn)
    rw[fd hL.rotate (jc Δ' [] hL.rotate),hpi] at hm
    have hg2:=hm (by rw[h1];exact Finset.mem_singleton_self g)
    rw[aP hp.symm] at hg2;exact db hL List.mem_cons_self hgu hg2
   rw[dP hL hgz,hpi,bL]
 · have hsub:∀ x∈Δ',x∈g :: Δ':=fun _=>mem_cons_of_mem g
   have hgz:=(hc g (by rw[eU hL hgu];exact Finset.mem_insert_self _ _)).1 hL.cN
   rw[dE hL hgz];refine ih u ((bh hL hgu).1 hs) (aD Δ' z) fun x hx=> ?_
   obtain⟨hxp,hxn⟩:=hc x (by rw[eU hL hgu];exact mem_insert_of_mem hx)
   rw[a6 hL.tail];exact⟨fun hp' hm=>hxp (ck hp') (dC hsub z hm),fun hn'=>b6 (hxn (ck hn')) hn'⟩
lemma lw{Δ:List (V d)}(hΔ:O Δ){w:ae d}(hs:ao Δ w)
 {θ₀:V d->Int} (hθ₀:co Δ θ₀) (hge:∀ c∈bQ Δ w,0<= θ₀ c) {β:V d}
 (hβ:β∈ad Δ w):θ₀ β<=0:=by
 obtain⟨θ₁,M,v,hM,_,_,_,hpi,hinv⟩:=lv hΔ hs hθ₀ hge;have hle:=eH hΔ v;rw[hpi] at hle
 have:=(Finset.mem_filter.1 (hinv▸hle hβ)).2
 have:=hM β (bk hβ);by_contra hp
 have:=le_mul_of_one_le_right (Nat.cast_nonneg (α:=Int) M) (by omega:1<= θ₀ β);omega
lemma lx{K Δ:List (V d)}(hΔ:O Δ)(hsub:K.Sublist Δ)
 {w:ae d} (hs:ao Δ w) {θ₀:V d->Int} (hθ₀:co Δ θ₀)
 (hge:∀ c∈bQ Δ w,0<= θ₀ c) {c':V d} (hc':c'∈bQ K (aD K w)):
 0<= θ₀ c':=by
 have hK:=hΔ.sublist hsub;obtain⟨θ₁,M,v,hM,hθ₁,hθ,hnz,hpi,hinv⟩:=lv hΔ hs hθ₀ hge
 have hle_wv:ap Δ w v:=by have:=eH hΔ v;rwa[hpi] at this
 have hpeq:bl K (aD K v)=aD K w:=by
  have hsu₁:=fv hΔ hsub hs;have hsu₂:=fs hK (aD K v);have hu₂W:=a5 K _ hK hsu₂
  refine d4 hK hu₂W (a5 K _ hK hsu₁) (Finset.Subset.antisymm ?_ ?_)
  · rw[<-hpi];exact(fL hΔ hK hsub.subset hu₂W _).1 ((j6 hΔ (lr hΔ hsub hsu₂) v).1
      ((fL hΔ hK hsub.subset hu₂W v).2 (eH hK (aD K v))))
  · have hm:=jd hK (u:=aD K w) (v:=aD K v) fun β hβ=>by
     rw[a6 hK] at hβ ⊢;exact b6 (hle_wv (dC hsub.subset w hβ)) (bk hβ)
    rwa[fd hK hsu₁] at hm
 have hcone:=jb hK (aD K v);rw[hpeq] at hcone;obtain⟨hcp,hcn⟩:=hcone c' hc'
 have hMc:(θ₁ c').natAbs< M/\0<(M:Int)*θ₀ c'+θ₁ c':=by
  rcases gZ hK _ c' hc' with hp | hn
  · have hpΔ:=cu hsub.subset hp
    refine⟨hM c' hpΔ,?_⟩
    have: ¬ (M:Int)*θ₀ c'+θ₁ c'<0:=fun hlt=>hcp hp <| (a6 hK v).symm▸
     b6 (hinv.symm▸Finset.mem_filter.2 ⟨hpΔ,hlt⟩) hp
    have:=hnz c' hpΔ;omega
  · have hnΔ:=cu hsub.subset hn
    have hlt:=(Finset.mem_filter.1 (hinv▸b6 (a6 hK v▸hcn hn) hnΔ)).2
    rw[hθ.neg (dd hsub.subset (c4 hK _ hc'))] at hlt
    exact⟨by rw[<-Int.natAbs_neg,<-hθ₁.neg (dd hsub.subset (c4 hK _ hc'))];exact hM (-c') hnΔ,by
     omega⟩
 by_contra hneg
 have h1:=le_mul_of_one_le_right (Nat.cast_nonneg (α:=Int) M) (by omega:1<= -θ₀ c')
 rw[mul_neg] at h1;omega
lemma ji{Δ:List (V d)}(hΔ:O Δ)(m:Int){u:V d} (hu:aB Δ u) (v:V d):aC Δ (m•u) v=m*aC Δ u v:=by
 have hnat (n:Nat):aC Δ ((n:Int)•u) v=n*aC Δ u v:=by
  induction n with
  | zero=>simp[j7 hΔ]
  | succ n ih=>rw[Nat.cast_succ,add_smul,one_smul,gh hΔ (dc _ hu) hu,ih];ring
 rcases Int.eq_nat_or_neg m with ⟨n,rfl | rfl⟩
 · exact hnat n
 · rw[neg_smul,g5 hΔ (dc _ hu),hnat n];ring
lemma iq{Δ:List (V d)}(hΔ:O Δ)(m:Int){u v:V d}
 (hu:aB Δ u) (hv:aB Δ v):aC Δ u (m•v)=m*aC Δ u v:=by
 have s1:=dw hΔ hu (dc m hv);have s2:=dw hΔ hu hv
 rw[ji hΔ m hv,cY] at s1;linear_combination s1-m*s2
lemma kd{Δ:List (V d)}(hΔ:O Δ)(v:V d): co Δ fun u=> -aC Δ u v:=⟨fun _ _ h₁ h₂=>by
  dsimp;rw[gh hΔ h₁ h₂];ring,
  fun m _ hu=>by dsimp;rw[ji hΔ m hu];ring⟩
lemma ir{d:Nat}{Δ:List (V d)}(hΔ:O Δ){w:ae d} (hs:ao Δ w) {β:V d} (hβ:β∈aa Δ):
 .pos β∈ah Δ w↔∀ c∈bQ Δ w,aC Δ c β<=0:=by
 refine(cv (fun Δ w=>ao Δ w->∀ {β},β∈aa Δ->
  (.pos β∈ah Δ w↔∀ c∈bQ Δ w,aC Δ c β<=0))
  (fun _ _ _ h=>by simp[dY] at h) (fun g Δ' w hΔ hgw ih hs {β} hβ=> ?_)
  (fun g Δ' w hΔ hgw ih hs {β} hβ=> ?_) Δ w hΔ) hs hβ
 · have hp:=a4 g Δ';have hs':=(bg hΔ hgw).1 hs
   rw[bA hΔ hgw,ff hΔ hgw,dR hΔ.ax]
   by_cases hβg:β=g
   · have hgm:g∈Δ' ++ [g]:=by simp
     rw[hβg];simp only[aj,↓reduceIte,forall_mem_image,eo hΔ.rotate hs' hgm]
     have hev {c'} (hc':c'∈bQ (Δ' ++ [g]) (Y g*w)):
      aC (g :: Δ') (ac g c') g= -ag (Δ' ++ [g]) c' g:=by
      have hcs:=dd hp.symm.subset (c4 hΔ.rotate _ hc')
      rw[<-en hΔ (eI List.mem_cons_self hcs) (az List.mem_cons_self),aM hΔ.ax,bI hΔ.ax,
       ln hΔ.rotate _ (az hgm),eJ hΔ hcs,
       cO hΔ hp hcs List.mem_cons_self]
     refine⟨fun h0 c' hc'=> ?_,fun hle γ hγ=>le_antisymm (lw hΔ.rotate hs'
      (θ₀:=fun x=>ag (Δ' ++ [g]) x g)
      ⟨fun _ _ hu hv=>cm hΔ.rotate hu hv hgm,fun m _ hu=>eT hΔ.rotate m hu hgm⟩
      (fun c' hc'=>by linarith[hle hc',hev hc']) hγ)
      (bn hΔ.rotate (bk hγ) hgm)⟩
     rw[hev hc'];rcases gZ hΔ.rotate _ c' hc' with hp' | hn'
     · linarith[bn hΔ.rotate hp' hgm]
     · have hcn:=jb hΔ.rotate (Y g*w)
       rw[fd hΔ.rotate hs'] at hcn;have hz:=h0 (-c') ((hcn c' hc').2 hn')
       rw[gX hΔ.rotate (c4 hΔ.rotate _ hc') hgm] at hz;omega
   · rw[bY hΔ.bM (aS hβ) hβg,
      ih hs' (a7 hp▸aX hΔ List.mem_cons_self hβ hβg),forall_mem_image]
     exact forall₂_congr fun c' hc'=>by
      rw[<-en hΔ (eI List.mem_cons_self (dd hp.symm.subset (c4 hΔ.rotate _ hc'))) (af hβ),
       aM hΔ.ax]
 · have hs':=(bh hΔ hgw).1 hs
   rw[br hΔ hgw,eU hΔ hgw,Finset.mem_insert,
    or_iff_right (by simp),Finset.forall_mem_insert,fe hΔ]
   refine⟨fun hm=> ?_,fun⟨hgle,hcw⟩=> ?_⟩
   · have hβ':=bc.1 (cJ hΔ.tail w hm)
     exact⟨by
      rw[(bT hΔ (af hβ')).1],fun c hc=>
      (dF hΔ (c4 hΔ.tail w hc) (af hβ')).symm▸(ih w hs' hβ').1 hm c hc⟩
   · have hβ':=c3 hΔ hβ (le_antisymm hgle (bn hΔ hβ List.mem_cons_self))
     exact(ih w hs' hβ').2 fun c hc=>dF hΔ (c4 hΔ.tail w hc) (af hβ')▸hcw c hc
lemma ke{K Δ:List (V d)}(hΔ:O Δ)(hsub:K.Sublist Δ)
 {w:ae d} (hs:ao Δ w) {β:V d} (hβ:β∈aa K) (hm: .pos β∈ah Δ w):
 .pos β∈ah K (aD K w):=by
 have hK:=hΔ.sublist hsub;have hβΔ:=cu hsub.subset hβ;have hcw:=(ir hΔ hs hβΔ).1 hm
 refine(ir hK (fv hΔ hsub hs) hβ).2 fun c' hc'=> ?_
 have:=lx hΔ hsub hs (kd hΔ β) (fun c hc=>neg_nonneg.2 (hcw c hc)) hc'
 rw[gj hΔ hsub (c4 hK _ hc') (af hβ)] at this;omega
lemma ly{d:Nat}{Δ:List (V d)}(hΔ:O Δ){a w:ae d}
 (hsa:ao Δ a) (hsw:ao Δ w) (hle:ap Δ a w) {β:V d}
 (hm: .pos β∈ah Δ w) (hβa:β∈ad Δ a): .pos β∈ah Δ a:=by
 generalize hl:Δ.length=m
 induction m using Nat.strong_induction_on generalizing Δ a w β with | h m ihm=>
 subst hl
 refine(cv (fun L y=>L.length<= Δ.length->∀ {x γ},ao L x->ao L y->ap L x y->
  .pos γ∈ah L y->γ∈ad L x-> .pos γ∈ah L x)
  (fun _ _ _ _ _ _ _ h=>by simp[g6] at h)
  (fun g L' y hL hgy ih hlen {x γ} hsx hsy hxy hmy hγx=> ?_)
  (fun g L' y hL hgy ih hlen {x γ} hsx hsy hxy hmy hγx=> ?_) Δ w hΔ) le_rfl hsa hsw hle hm hβa
 · by_cases hgx:g∈ad (g :: L') x
   · have hp:=a4 g L'
     have hsx':=(bg hL hgx).1 hsx;have hsy':=(bg hL hgy).1 hsy
     have hxy':=(dr hp).1 ((d5 hL List.mem_cons_self hgx hgy).2 hxy);rw[bA hL hgy,dR hL.ax] at hmy
     rw[bA hL hgx,dR hL.ax]
     by_cases hγg:γ=g
     · simpa[hγg,aj] using kc hL.rotate hsx' hsy' hxy' (by simpa[hγg,aj] using hmy)
     · rw[bY hL.bM (aS (bk hγx)) hγg] at hmy ⊢
       exact ih (by simpa using hlen) hsx' hsy' hxy' hmy (by
        rw[aP hp.symm,dD hL List.mem_cons_self x hgx]
        exact mem_image_of_mem _ (mem_erase.2 ⟨hγg,hγx⟩))
   · have hsx':=(bh hL hgx).1 hsx
     have hxW:=a5 L' x hL.tail hsx';have hsub:=sublist_cons_self g L'
     have hγx':γ∈ad L' x:=cg hL hxW▸hγx
     exact br hL hgx▸mem_insert_of_mem (ihm L'.length (by simp at hlen;omega)
      hL.tail hsx' (fv hL hsub hsy)
      ((fL hL hL.tail hsub.subset hxW y).1 hxy)
      (ke hL hsub hsy (bk hγx') hmy) hγx' rfl)
 · have hgx:=mt (hxy ·) hgy
   have hsx':=(bh hL hgx).1 hsx;have hsy':=(bh hL hgy).1 hsy;have hix:=cg hL (a5 L' x hL.tail hsx')
   have hiy:=cg hL (a5 L' y hL.tail hsy')
   exact br hL hgx▸mem_insert_of_mem (ih y (by simp at hlen;omega) hsx' hsy'
    (fun _ hδ=>hiy▸hxy (hix.symm▸hδ))
    ((Finset.mem_insert.1 (br hL hgy▸hmy)).resolve_left (by simp)) (hix▸hγx))
lemma nG{d:Nat}{Δ:List (V d)}(hΔ:O Δ){a u b:ae d} (_:ao Δ a) (hsu:ao Δ u) (hsb:ao Δ b)
 (h1:ap Δ a u) (h2:ap Δ u b):ah Δ a∩ah Δ b⊆ah Δ u:=fun x hx=>by
 obtain⟨hxa,hxb⟩:=mem_inter.1 hx
 cases x with
 | neg=>exact kc hΔ hsu hsb h2 hxb
 | pos=>exact ly hΔ hsu hsb h2 hxb (h1 (dS hΔ hxa))
lemma nH{d:Nat}{Δ:List (V d)}(hΔ:O Δ){a b:ae d}
 (hsa:ao Δ a) (hsb:ao Δ b) (hle:ap Δ a b) (hdisj:Disjoint (ah Δ a) (ah Δ b))
 {h:V d} (hh:h∈Δ) (hd:b4 b h)
 (huniq:∀ h'∈Δ,b4 b h'->ap Δ a (b*Y h')->h'=h):
 ao Δ (b*Y h):=by
 have hlift {g} {Δ':List (V d)} (hL:O (g :: Δ')) {w} (hgw:g∈ad (g :: Δ') w)
  (hs':ao (Δ' ++ [g]) (Y g*w)) {q} (hq:q∈Δ' ++ [g])
  (hd':b4 (Y g*w) q)
  (hm': .pos (-((Y g*w).1 q))∈ah (Δ' ++ [g]) (Y g*w)):
  q∈g :: Δ'/\b4 w q/\ .pos (-(w.1 q))∈ah (g :: Δ') w:=by
  have hp:=a4 g Δ'
  have hwh': -((Y g*w).1 q)∈aa (g :: Δ'):=a7 hp▸bk (gW hL.rotate (a5 _ _ hL.rotate hs') hq hd')
  have hne: -((Y g*w).1 q)≠g:=fun e=>db hL List.mem_cons_self hgw
   (by have h1:=dS hL.rotate hm';rwa[e,aP hp.symm] at h1)
  have hrel: -(w.1 q)=ac g (-((Y g*w).1 q)):=by
   change -(w.1 q)=ac g (-((Y g).1 (w.1 q)));rw[b5 hL.ax,b8,aM hL.ax]
  exact⟨hp.symm.subset hq,by
   rw[b4,hrel];exact aS (aX hL List.mem_cons_self hwh' hne),
   bA hL hgw▸hrel▸mem_image.2 ⟨_,hm',bY hL.bM (aS hwh') hne⟩⟩
 have hex {L:List (V d)} (hL:O L) {w} (hs:ao L w) (hne:w≠1):
  ∃ q∈L,b4 w q/\ .pos (-(w.1 q))∈ah L w:=by
  refine(cv (fun L w=>ao L w->w≠1-> ∃ q∈L,b4 w q/\ .pos (-(w.1 q))∈ah L w)
   (fun _ hs hne=>(hne hs).elim) (fun g Δ' w hL hgw ih hs _=> ?_)
   (fun g _ w hL hgw ih hs hne=>by
    obtain⟨q,hq,hd,hm⟩:=ih w ((bh hL hgw).1 hs) hne
    exact⟨q,mem_cons_of_mem g hq,hd,br hL hgw▸mem_insert_of_mem hm⟩)
   L w hL) hs hne
  by_cases h1:Y g*w=1
  · have hw:w=Y g:=by simpa[bL] using congrArg (Y g* ·) h1
    have hwg: -((Y g).1 g)=g:=by rw[b5 hL.ax,bI hL.ax,neg_neg]
    refine⟨g,List.mem_cons_self,by change -(w.1 g)∈_;simp[hw,hwg,hL.bM],?_⟩
    rw[bA hL hgw,h1,hw,hwg,dR hL.ax]
    simp only[aj,↓reduceIte];exact(eo hL.rotate (i8 _ hL.rotate) (by simp)).2 (by simp[dM])
  · have hs':=(bg hL hgw).1 hs
    obtain⟨q,hq,hd',hm'⟩:=ih hs' h1;exact⟨q,hlift hL hgw hs' hq hd' hm'⟩
 by_contra hns
 obtain⟨h',hh',hne,hd',hm'⟩: ∃ h'∈Δ,h'≠h/\b4 b h'/\ .pos (-(b.1 h'))∈ah Δ b:=by
  refine(cv (fun L y=>ao L y->∀ {q},q∈L->b4 y q-> ¬ ao L (y*Y q)->
   ∃ q'∈L,q'≠q/\b4 y q'/\ .pos (-(y.1 q'))∈ah L y)
   (fun _ _ _ h=>by simp at h) (fun g Δ' y hL hgy ih hs {q} hq hd hns=> ?_)
   (fun g Δ' y hL hgy ih hs {q} hq hd hns=> ?_) Δ b hΔ) hsb hh hd hns
  · have hyW:=a5 _ y hL hs;have hs':=(bg hL hgy).1 hs
    by_cases heq: -(y.1 q)=g
    · have hue:Y g*y=y*Y q:=by
       simpa[neg_eq_iff_eq_neg.1 heq,ib,mul_assoc] using (congrArg (· *y) (gd y (hL.aF hq))).symm
      obtain⟨q',hq',hd',hm'⟩:=hex hL.rotate hs' fun e=>hns (hue▸e▸i8 _ hL)
      obtain⟨h1,h2,h3⟩:=hlift hL hgy hs' hq' hd' hm';refine⟨q',h1,fun e=>be ?_ hd,h2,h3⟩
      rw[e,hue] at hd';change -(y.1 ((Y q).1 q))∈_ at hd'
      simpa[b5 (hL.aF hq),bI (hL.aF hq)] using hd'
    · have hgy':g∈ad (g :: Δ') (y*Y q):=dt hL hyW hq hd▸mem_erase.2 ⟨Ne.symm heq,hgy⟩
      obtain⟨q',hq',hne',hd'',hm''⟩:=ih hs' ((a4 g Δ').subset hq)
       (i3 hL hyW List.mem_cons_self hq hd fun em=>db hL List.mem_cons_self hgy (em▸hgy'))
       fun hs''=>hns ((bg hL hgy').2 (by simpa[mul_assoc] using hs''))
      obtain⟨h1,h2,h3⟩:=hlift hL hgy hs' hq' hd'' hm'';exact⟨q',h1,hne',h2,h3⟩
  · have hs':=(bh hL hgy).1 hs
    have hyW':=a5 Δ' y hL.tail hs'
    have hq':=(List.mem_cons.1 hq).resolve_left fun e=>je hL hyW' (e▸hd)
    obtain⟨q',hq'2,hne',hd',hm'⟩:=ih y hs' hq' hd fun hs''=>
     hns ((bh hL fun hm=>hgy <| Finset.mem_of_mem_erase <|
      dt hL (dZ (fun _=>mem_cons_of_mem g) hyW') hq hd▸hm).2 hs'')
    exact⟨q',mem_cons_of_mem g hq'2,hne',hd',br hL hgy▸mem_insert_of_mem hm'⟩
 refine Finset.disjoint_left.1 hdisj (ly hΔ hsa hsb hle hm' ?_) hm'
 by_contra hna
 exact hne (huniq h' hh' hd' fun β hβ=>dt hΔ (a5 Δ b hΔ hsb) hh' hd'▸
  mem_erase.2 ⟨fun e=>hna (e▸hβ),hle hβ⟩)
lemma nI{d:Nat}{r t:V d}(L₁ L₂:List (V d))
 (hΔ:O (L₁ ++ r :: t :: L₂)) (h0:dot r t=0) (w:ae d):
 ah (L₁ ++ t :: r :: L₂) w=ah (L₁ ++ r :: t :: L₂) w:=by
 have hmix {a b:V d} (B:List (V d)) (hAB:O (a :: b :: B)) (hab:dot a b=0)
  {u} (hau:a∈ad (a :: b :: B) u) (hbu:b∉ad (a :: b :: B) u):
  ah (b :: a :: B) u=ah (a :: b :: B) u:=by
  have hBA:=hAB.perm (List.Perm.swap b a B);have hne:b≠a:=fun e=>hAB.a8 (e▸List.mem_cons_self)
  have hbu':b∉ad (b :: (B ++ [a])) (Y a*u):=fun hm=>hbu <| aw.2
   ⟨aT hAB (mem_cons_of_mem a List.mem_cons_self),by
    simpa[fp hAB.ax,ac,hab] using show -(u.1.symm ((Y a).1.symm b))∈posRoots d from (aw.1 hm).2⟩
  have hABr:O (b :: (B ++ [a])):=hAB.rotate
  rw[br hBA (aP (List.Perm.swap b a B) u▸hbu),bA hBA.tail (b6 hau hBA.tail.cN),bA hAB hau,
   show ah ((b :: B) ++ [a]) _=ah (b :: (B ++ [a])) _ from rfl,
   br hABr hbu',image_insert];simp[aj,hne]
 generalize hm:(L₁ ++ r :: t :: L₂).length=m
 generalize hk:(ad (L₁ ++ r :: t :: L₂) w).card=k
 induction m using Nat.strong_induction_on generalizing k L₁ L₂ w with | h m ihm=>
 induction k using Nat.strong_induction_on generalizing L₁ L₂ w with | h k ihk=>
 have hp:(L₁ ++ r :: t :: L₂).Perm (L₁ ++ t :: r :: L₂):=
  (List.Perm.refl L₁).append (List.Perm.swap t r L₂)
 have hBA:=hΔ.perm hp
 cases L₁ with
 | cons q A'=>
  simp only[cons_append] at hm hk hΔ hBA hp ⊢
  by_cases hqu:q∈ad (q :: (A' ++ r :: t :: L₂)) w
  · have hr1:(A' ++ r :: t :: L₂) ++ [q]=A' ++ r :: t :: (L₂ ++ [q]):=by simp
    rw[bA hBA (aP hp w▸hqu),bA hΔ hqu,hr1,
     show (A' ++ t :: r :: L₂) ++ [q]=A' ++ t :: r :: (L₂ ++ [q]) by simp,
     ihk _ (hr1▸hk▸gV hΔ hqu) A' (L₂ ++ [q]) (hr1▸hΔ.rotate) _ (by simp[<-hm];omega) rfl]
  · rw[br hBA (aP hp w▸hqu),br hΔ hqu,ihm _ (by simp[<-hm]) A' L₂ hΔ.tail w rfl _ rfl]
 | nil=>
  simp only[nil_append] at hm hk hΔ hBA hp ⊢
  by_cases hru:r∈ad (r :: t :: L₂) w<;>by_cases htu:t∈ad (r :: t :: L₂) w
  · have hrt:r≠t:=fun e=>hΔ.a8 (e▸List.mem_cons_self)
    have hrf:ac r t=t:=by simp[ac,h0]
    have htf:ac t r=r:=by simp[ac,aL t r,h0]
    have htu1:t∈ad (t :: r :: L₂) w:=aP hp w▸htu
    have hstep {a b:V d} (hM:O (a :: b :: L₂)) (hne:b≠a) (hf:ac a b=b)
     (ha:a∈ad (a :: b :: L₂) w) (hb:b∈ad (a :: b :: L₂) w):
     b∈ad (b :: (L₂ ++ [a])) (Y a*w):=by
     change b∈ad ((b :: L₂) ++ [a]) _;rw[aP (a4 a _).symm,dN hM List.mem_cons_self ha,hf]
     exact⟨hne,hb⟩
    have htu':=hstep hΔ hrt.symm hrf hru htu;have hru':=hstep hBA hrt htf htu1 (aP hp w▸hru)
    have hABr:O (t :: (L₂ ++ [r])):=hΔ.rotate;have hBAr:O (r :: (L₂ ++ [t])):=hBA.rotate
    have he1:(L₂ ++ [t]) ++ [r]=L₂ ++ t :: r :: []:=by simp
    have he2:(L₂ ++ [r]) ++ [t]=L₂ ++ r :: t :: []:=by simp
    have hsys:O (L₂ ++ r :: t :: []):=he2▸hABr.rotate;rw[bA hBA htu1,bA hΔ hru]
    change(ah (r :: (L₂ ++ [t])) _).image _=(ah (t :: (L₂ ++ [r])) _).image _
    rw[bA hBAr hru',bA hABr htu',show Y r*(Y t*w)=Y t*(Y r*w) by
      rw[<-mul_assoc,<-mul_assoc,jS hΔ.ax hBA.ax h0],
     he1,he2,ihk _ (he2▸hk▸(gV hABr htu').trans (gV hΔ hru))
      L₂ [] hsys _ (by simp[<-hm]) rfl,image_image,image_image]
    refine image_congr fun x hx=> ?_
    have sr:aj t (.pos r)= .pos r:=by rw[bY hBA.bM hΔ.bM hrt,htf]
    have st:aj r (.pos t)= .pos t:=by rw[bY hΔ.bM hBA.bM hrt.symm,hrf]
    rcases bz.1 (cJ hsys _ hx) with ⟨q,_,rfl⟩ | ⟨β,hβ,rfl⟩
    · by_cases hqr:q=r
      · rw[hqr];change aj t (if r=r then _ else _)=aj r (if r=t then _ else _)
        rw[if_pos rfl,if_neg hrt,sr];simp[aj]
      · by_cases hqt:q=t
        · rw[hqt];change aj t (if t=r then _ else _)=aj r (if t=t then _ else _)
          rw[if_neg (Ne.symm hrt),if_pos rfl,st];simp[aj]
        · simp[aj,hqr,hqt]
    · by_cases hbr:β=r
      · simp[hbr,Function.comp_apply,sr];simp[aj,hrt]
      · by_cases hbt:β=t
        · simp[hbt,Function.comp_apply,st];simp[aj,hrt.symm]
        · simp only[Function.comp_apply,bY hΔ.bM (aS hβ) hbr,bY hBA.bM (aS hβ) hbt,
           bY hBA.bM (aS (aX hsys (by simp) hβ hbr)) fun e=>hbt (by rw[<-aM hΔ.ax β,e,hrf]),
           bY hΔ.bM (aS (aX hsys (by simp) hβ hbt)) fun e=>hbr (by rw[<-aM hBA.ax β,e,htf])]
          congr 1;simp only[ac,d9,cY,h0,aL t r,mul_zero,sub_zero];abel
  · exact hmix L₂ hΔ h0 hru htu
  · exact(hmix L₂ hBA (aL r t▸h0) (aP hp w▸htu) (aP hp w▸hru)).symm
  · rw[br hBA (aP hp w▸htu),br hBA.tail (mt (dC (fun _ hx=>by simp at hx ⊢;tauto) w ·) hru),
     br hΔ hru,
     br hΔ.tail (mt (dC (fun _=>mem_cons_of_mem r) w ·) htu),
     insert_comm]
inductive cA {d:Nat}:List (V d)->List (V d)->Prop where
 | refl (L:List (V d)):cA L L
 | swap {r t:V d} (L₁ L₂:List (V d)) (h0:dot r t=0):
  cA (L₁ ++ r :: t :: L₂) (L₁ ++ t :: r :: L₂)
 | trans {L₁ L₂ L₃:List (V d)}:cA L₁ L₂->cA L₂ L₃->cA L₁ L₃
lemma cA.perm{d:Nat}{K₁ K₂:List (V d)}(h:cA K₁ K₂):K₁.Perm K₂:=by
 induction h with
 | refl=>exact List.Perm.refl _
 | swap L₁ L₂=>exact(List.Perm.refl L₁).append (List.Perm.swap _ _ L₂)
 | trans _ _ h1 h2=>exact h1.trans h2
lemma cA.symm{d:Nat}{K₁ K₂:List (V d)}(h:cA K₁ K₂):cA K₂ K₁:=by
 induction h with
 | refl L=>exact .refl L
 | swap L₁ L₂ h0=>exact .swap L₁ L₂ (aL _ _▸h0)
 | trans _ _ h1 h2=>exact .trans h2 h1
lemma cA.cons{d:Nat}(g:V d){K₁ K₂:List (V d)}(h:cA K₁ K₂): cA (g :: K₁) (g :: K₂):=by
 induction h with
 | refl L=>exact .refl (g :: L)
 | swap L₁ L₂ h0=>exact .swap (g :: L₁) L₂ h0
 | trans _ _ h1 h2=>exact .trans h1 h2
lemma cA.jj{d:Nat}{K₁ K₂:List (V d)}(h:cA K₁ K₂)
 (hK:O K₁) (w:ae d):ao K₁ w↔ao K₂ w:=by
 induction h with
 | refl=>exact Iff.rfl
 | @swap r t L₁ L₂ h0=>
  have hp:=(List.Perm.refl L₁).append (List.Perm.swap t r L₂)
  simp only[fR hK,fR (hK.perm hp),fb hp,jf,a7 hp.symm,aP hp.symm]
  exact and_congr_right fun _=>forall₂_congr fun _ hα=>forall₂_congr fun _ hβ=>by
   simp only[bK,j9 L₁ L₂ hK h0 (af hα) (af hβ),j9 L₁ L₂ hK h0 (af hβ) (af hα)]
 | @trans _ _ _ h1 _ i1 i2=>exact(i1 hK).trans (i2 (hK.perm h1.perm))
lemma cA.kf{K₁ K₂:List (V d)}(h:cA K₁ K₂) (hK:O K₁) (w:ae d):ah K₁ w=ah K₂ w:=by
 induction h with
 | refl=>rfl
 | swap L₁ L₂ h0=>exact(nI L₁ L₂ hK h0 w).symm
 | @trans _ _ _ h1 _ i1 i2=>exact(i1 hK).trans (i2 (hK.perm h1.perm))
lemma lz{K₁ K₂:List (V d)}(h₁:O K₁)(h₂:O K₂) (hset:∀ x,x∈K₁↔x∈K₂)
 (heul:∀ x∈K₁,∀ y∈K₁,aC K₁ x y=aC K₂ x y):cA K₁ K₂:=by
 have hbub (a:V d) (A B:List (V d)) (ho:∀ x∈A,dot x a=0): cA (A ++ a :: B) (a :: (A ++ B)):=by
  induction A with
  | nil=>exact .refl _
  | cons x A ih=>
   exact .trans (.cons x (ih fun y hy=>ho y (mem_cons_of_mem x hy)))
    (.swap [] (A ++ B) (ho x List.mem_cons_self))
 have hce {M₁ M₂:List (V d)} (h:cA M₁ M₂) (hM:O M₁) {u v}
  (hu:aB M₁ u) (hv:aB M₁ v):aC M₁ u v=aC M₂ u v:=by
  induction h with
  | refl=>rfl
  | swap P Q h0=>exact(j9 P Q hM h0 hu hv).symm
  | @trans _ _ _ c1 _ i1 i2=>
   exact(i1 hM hu hv).trans (i2 (hM.perm c1.perm) (dd c1.perm.subset hu) (dd c1.perm.subset hv))
 induction K₁ generalizing K₂ with
 | nil=>cases K₂ with | nil=>exact .refl [] | cons x=>cases(hset x).2 List.mem_cons_self
 | cons a L₁ ih=>
  obtain⟨A,B,rfl⟩:=append_of_mem ((hset a).1 List.mem_cons_self)
  have hc:=hbub a A B fun x hx=>by
   have hx₁:=(hset x).2 (by simp[hx])
   have hxa:x≠a:=fun e=>(nodup_append.1 h₂.nodup).2.2 x hx a List.mem_cons_self e
   refine(h₁.e9 hx₁ List.mem_cons_self hxa).resolve_right fun hm1=> ?_
   obtain⟨A₁,A₂,rfl⟩:=append_of_mem hx
   have hsl:[x,a].Sublist (A₁ ++ x :: A₂ ++ a :: B):=by
    rw[append_assoc];exact sublist_append_of_sublist_right
     ((sublist_append_of_sublist_right ((nil_sublist B).cons_cons a)).cons_cons x)
   have h01:=d6 h₁ (az ((List.mem_cons.1 hx₁).resolve_left hxa))
   have h02:=gj h₂ hsl (az List.mem_cons_self) (az (by simp:a∈[x,a]))
   rw[d6 (h₂.sublist hsl) (az List.mem_cons_self)] at h02
   have hsym:=dw h₂ (az (by simp:x∈_)) (az (by simp:a∈_))
   rw[<-heul a List.mem_cons_self x hx₁,h01,h02,hm1] at hsym;omega
  have h₂':=h₂.perm hc.perm
  have hs' (y):y∈L₁↔y∈A ++ B:=
   ⟨fun hy=>(List.mem_cons.1 (hc.perm.subset ((hset y).1 (mem_cons_of_mem a hy)))).resolve_left
    fun e=>h₁.a8 (e▸hy),
    fun hy=>(List.mem_cons.1 ((hset y).2 (hc.perm.symm.subset (mem_cons_of_mem a
     hy)))).resolve_left
     fun e=>h₂'.a8 (e▸hy)⟩
  refine .trans (.cons a (ih h₁.tail h₂'.tail hs' fun x hx y hy=> ?_)) hc.symm
  have hx₁:=mem_cons_of_mem a hx;have hy₁:=mem_cons_of_mem a hy
  rw[<-dF h₁ (az hx) (az hy),<-dF h₂' (az ((hs' x).1 hx)) (az ((hs' y).1 hy)),
   heul x hx₁ y hy₁,hce hc h₂ (az ((hset x).1 hx₁)) (az ((hset y).1 hy₁))]
lemma lA(g:V d)(u:ae d): Y g*(Y g*u*Y g)*Y g=u:=by simp[mul_assoc,bL,dn]
lemma gl{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 {x:aN d} (hx:x∈aG (g :: Δ')):aj g x∈aG (Δ' ++ [g]):=
 fg (a4 g Δ')▸(fw hΔ List.mem_cons_self).2 hx
def gr:List (V d) × aN d->List (V d) × aN d
 | ([],x)=>([],x)
 | (g :: Δ',x)=>(Δ' ++ [g],aj g x)
lemma kg{Δ:List (V d)}(hΔ:O Δ){x:aN d} (hx:x∈aG Δ):∃ n r,(gr^[n] (Δ,x)).2= .neg r:=by
 by_contra hno;push Not at hno
 obtain⟨β₀,hβ₀,rfl⟩:=(bz.1 hx).resolve_left fun⟨r,_,e⟩=>hno 0 r e
 have hblk (L₁:List (V d)):∀ L₂ β,O (L₁ ++ L₂)->β∈aa (L₁ ++ L₂)->
  (∀ j ≤ L₁.length,∀ r,(gr^[j] (L₁ ++ L₂,.pos β)).2≠ .neg r)->
  gr^[L₁.length] (L₁ ++ L₂,.pos β)=(L₂ ++ L₁,.pos ((L₁.reverse.map Y).prod.1 β))/\
   (L₁.reverse.map Y).prod.1 β∈aa (L₂ ++ L₁):=by
  induction L₁ with
  | nil=>simp
  | cons g L₁ ih=>
   intro L₂ β hL hβp hnn;have hβg:β≠g:=fun e=>hnn 1 (by simp) g (by simp[gr,e,aj])
   have h1:gr ((g :: L₁) ++ L₂,.pos β)=(L₁ ++ (L₂ ++ [g]),.pos (ac g β)):=by
    simp[gr,bY hL.bM (aS hβp) hβg]
   have hpr:(g :: (L₁ ++ L₂)).Perm (L₁ ++ (L₂ ++ [g])):=by simpa using a4 g (L₁ ++ L₂)
   obtain⟨he,hm⟩:=ih (L₂ ++ [g]) (ac g β) (hL.perm hpr)
    (a7 hpr▸aX hL List.mem_cons_self hβp hβg) fun j hj r=>by
     have:=hnn (j+1) (by simp;omega) r;rwa[Function.iterate_succ_apply,h1] at this
   have hop:((g :: L₁).reverse.map Y).prod.1 β= (L₁.reverse.map Y).prod.1 (ac g β):=by
    simp only[reverse_cons,map_append,prod_append,List.map_singleton,List.prod_singleton]
    change(L₁.reverse.map Y).prod.1 ((Y g).1 β)=_;rw[b5 hL.ax]
   simp only[length_cons,Function.iterate_succ_apply,h1,he,append_assoc,singleton_append,hop]
    at hm ⊢
   exact⟨trivial,hm⟩
 let cOp:ae d:=(Δ.reverse.map Y).prod
 have hiter (t:Nat):gr^[t*Δ.length] (Δ,.pos β₀)=(Δ,.pos ((cOp^t).1 β₀))/\
  (cOp^t).1 β₀∈aa Δ:=by
  induction t with
  | zero=>exact⟨by simp,hβ₀⟩
  | succ t ih=>
   obtain⟨he,hm⟩:=hblk Δ [] ((cOp^t).1 β₀) (by simpa using hΔ) (by simpa using ih.2) fun j _ r=>by
    simpa[Function.iterate_add_apply,ih.1] using hno (j+t*Δ.length) r
   simp only[append_nil,nil_append] at he hm
   rw[Nat.succ_mul,add_comm,Function.iterate_add_apply,ih.1,he,pow_succ'];exact⟨rfl,hm⟩
 obtain⟨i,j,hij,heij⟩:=Fintype.exists_ne_map_eq_of_card_lt
  (fun i:Fin ((aa Δ).card+1)=>(⟨_,(hiter i.1).2⟩:aa Δ)) (by simp)
 obtain⟨t₁,t₂,hlt,heq⟩:∃ t₁ t₂,t₁< t₂/\(cOp^t₁).1 β₀=(cOp^t₂).1 β₀:=
  (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim (⟨i.1,j.1,·,congrArg Subtype.val heij⟩)
   (⟨j.1,i.1,·,(congrArg Subtype.val heij).symm⟩)
 obtain⟨p,rfl⟩:=Nat.exists_eq_add_of_lt hlt;let f (m:Nat):=(cOp^(t₁+m)).1 β₀
 let v:=∑ m∈Finset.range (p+1),f m
 have hfix:cOp.1 v=v:=by
  have:cOp.1 v=∑ m∈Finset.range (p+1),f (m+1):=
   (map_sum cOp.1 _ _).trans <| sum_congr rfl fun m _=>by
    simp only[f,<-Nat.add_assoc,pow_succ'];rfl
  rw[this,Finset.sum_range_succ,show f (p+1)=f 0 by simpa[f,Nat.add_assoc] using heq.symm]
  exact(Finset.sum_range_succ' f p).symm
 have horth (L:List (V d)) (hL:O L) (hu:(L.map Y).prod.1 v=v): ∀ g∈L,dot g v=0:=by
  induction L with
  | nil=>simp
  | cons g L ih=>
   set w:=(L.map Y).prod.1 v
   have hdiff (M:List (V d)) (hM:∀ x∈M,x∈L): aB L ((M.map Y).prod.1 v-v):=by
    induction M with
    | nil=>exact⟨0,by simp⟩
    | cons r M ihm=>
     have hr:=hM r List.mem_cons_self;change aB L ((Y r).1 _-v)
     rw[b5 (hL.tail.aF hr),ac,sub_right_comm]
     exact jX (ihm fun x hx=>hM x (mem_cons_of_mem r hx)) (dc _ (az hr))
   have he:w-v=dot g w•g:=by rw[<-(b5 hL.ax w).symm.trans hu];simp[ac]
   have hd0:dot g w=0:=by
    have h0:=(bT hL (hdiff L fun _ h=>h)).1
    rwa[he,eT hL _ (az List.mem_cons_self) List.mem_cons_self,
     dQ hL List.mem_cons_self,mul_one] at h0
   have hwv:w=v:=sub_eq_zero.1 (by simp[he,hd0])
   exact List.forall_mem_cons.2 ⟨hwv▸hd0,ih hL.tail hwv⟩
 have hpr:=(reverse_perm Δ).symm;obtain⟨c,hc⟩:=gg _ f fun m _=>af (hiter _).2
 have hv0:v=0:=ga.1 <| by
  conv_lhs=>arg 1;rw[show v=_ from hc]
  rw[ee];exact Finset.sum_eq_zero fun x hx=>by
   rw[eF,horth _ (hΔ.perm hpr) hfix x (hpr.subset (mem_toFinset.1 hx)),mul_zero]
 have:0< wt v:=gS _ f▸Finset.sum_pos (fun m _=>fG (hiter _).2) ⟨0,by simp⟩
 simp[hv0,wt] at this
def cB{d:Nat}(Δ:List (V d))(x:aN d):Nat:=
 if h:O Δ/\x∈aG Δ then Nat.find (kg h.1 h.2) else 0
lemma er{d:Nat}{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {β:V d} (hβ:β∈aa (g :: Δ')):
 cB (Δ' ++ [g]) (aj g (.pos β))< cB (g :: Δ') (.pos β):=by
 have hx:=bc.2 hβ;have hspec:=Nat.find_spec (kg hΔ hx)
 obtain⟨m,hm⟩:=Nat.exists_eq_succ_of_ne_zero (n:=Nat.find (kg hΔ hx))
  fun h0=>by rw[h0] at hspec;obtain⟨_,hr⟩:=hspec;cases hr
 rw[hm,Function.iterate_succ_apply] at hspec
 rw[cB,dif_pos ⟨hΔ.rotate,gl hΔ hx⟩,cB,dif_pos ⟨hΔ,hx⟩,hm]
 exact Nat.lt_succ_of_le (Nat.find_min' _ hspec)
def fT(rec:List (V d)->aN d->List (V d)): Nat->List (V d)->aN d->List (V d)
 | 0,_,_ | _+1,[],.pos _=>[]
 | _+1,Δ,.neg r=>Δ.erase r
 | n+1,g :: Δ',.pos β=>
  if O (g :: Δ')/\β∈aa (g :: Δ') then
   if β∈aa Δ' then g :: rec Δ' (.pos β)
   else (fT rec n (Δ' ++ [g]) (aj g (.pos β))).map (ac g)
  else []
def jk:Nat->List (V d)->aN d->List (V d)
 | 0,Δ,x=>fT (fun _ _=>[]) (cB Δ x+1) Δ x
 | m+1,Δ,x=>fT (jk m) (cB Δ x+1) Δ x
def a9{d:Nat}(Δ:List (V d))(x:aN d):List (V d):=jk Δ.length Δ x
lemma it{d:Nat}(Δ:List (V d))(r:V d): a9 Δ (.neg r)=Δ.erase r:=by cases Δ<;>rfl
lemma es{d:Nat}{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {β:V d} (hβ:β∈aa Δ'):
 a9 (g :: Δ') (.pos β)=g :: a9 Δ' (.pos β):=by
 simp[a9,jk,fT,hΔ,ck hβ,hβ]
lemma gs{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 {β:V d} (hβ:β∈aa (g :: Δ')) (hnot:β∉aa Δ'):
 a9 (g :: Δ') (.pos β)=(a9 (Δ' ++ [g]) (aj g (.pos β))).map (ac g):=by
 have hc (rec:List (V d)->aN d->List (V d)) (k₁:Nat):∀ k₂ L x,
  cB L x< k₁->cB L x< k₂->fT rec k₁ L x=fT rec k₂ L x:=by
  induction k₁ with
  | zero=>omega
  | succ k₁ ih=>
   rintro(_ | k₂) (_ | ⟨q,L'⟩) (_ | γ) h₁ h₂<;>try (first | rfl | omega)
   dsimp only[fT];split_ifs with h h'
   · rfl
   · have:=er h.1 h.2;exact congrArg _ (ih k₂ _ _ (by omega) (by omega))
   · rfl
 simp only[a9,length_cons,length_append,jk];dsimp only[fT];rw[if_pos ⟨hΔ,hβ⟩,if_neg hnot]
 exact congrArg _ (hc _ _ _ _ _ (er hΔ hβ) (Nat.lt_succ_self _))
lemma dT{d:Nat}{Δ K:List (V d)}(hsub:∀ h∈K,h∈aa Δ): aa K⊆aa Δ:=fun β hβ=>by
 obtain⟨hβr,f,rfl⟩:=aH.1 hβ
 have hx (x:V d):∃ gx:V d->Nat,x∈K.toFinset->x=∑ z∈Δ.toFinset,(gx z:Int)•z:=
  if h:x∈K.toFinset then ⟨(aH.1 (hsub x (mem_toFinset.1 h))).2.choose,
   fun _=>(aH.1 (hsub x (mem_toFinset.1 h))).2.choose_spec⟩ else ⟨0,(absurd · h)⟩
 choose gx hgx using hx
 refine aH.2 ⟨hβr,fun z=>∑ x∈K.toFinset,f x*gx x z,?_⟩
 have h1:∑ x∈K.toFinset,(f x:Int)•x=
  ∑ x∈K.toFinset,∑ z∈Δ.toFinset,((f x:Int)*gx x z)•z:=
  sum_congr rfl fun x hxm=>by (conv_lhs=>arg 2;rw[hgx x hxm]);simp[Finset.smul_sum,mul_smul]
 rw[h1,sum_comm];simp[Finset.sum_smul]
lemma g8{Δ K:List (V d)}(hΔ:O Δ){g:V d}
 (hg:g∈Δ) (hK:O K) (hsub:∀ h∈K,h∈aa Δ) (hgn:g∉K):
 O (K.map (ac g)):=
 ⟨fun _ hx=>by
  obtain⟨h,hh,rfl⟩:=List.mem_map.1 hx
  exact aS (aX hΔ hg (hsub h hh) fun e=>hgn (e▸hh)),
  pairwise_map.2 (hK.2.imp fun hab=>by rwa[eS (hΔ.aF hg)])⟩
lemma g9{Δ K:List (V d)}(hΔ:O Δ){g:V d}
 (hg:g∈Δ) (hK:O K) (hsub:∀ h∈K,h∈aa Δ) (hgn:g∉aa K):
 aa (K.map (ac g))=(aa K).image (ac g):=by
 have hgd:=hΔ.aF hg
 have hts (s:Finset (V d)) (p:V d->V d):ac g (∑ a∈s,p a)=∑ a∈s,ac g (p a):=
  s.induction_on (by ext;simp[ac,dot]) fun _ _ h ih=>by simp[sum_insert h,gT,ih]
 have htf:(K.map (ac g)).toFinset=K.toFinset.image (ac g):=by ext;simp
 ext γ;simp only[aH,mem_image]
 refine⟨fun⟨hγ,f,hf⟩=> ?_,fun⟨β,⟨hβ,f,hf⟩,e⟩=> ?_⟩
 · have hsum:ac g γ=∑ x∈K.toFinset,(f (ac g x):Int)•x:=by
    rw[hf,htf,sum_image fun _ _ _ _ h=>eR hgd h,hts _ fun x=>(f (ac g x):Int)•ac g x]
    exact sum_congr rfl fun _ _=>by rw[i0,aM hgd]
   have hdd:=(eS hgd γ γ).trans (dL hγ)
   have:0<= wt (ac g γ):=hsum▸(gS _ _).symm▸Finset.sum_nonneg fun x hx=>by
    rw[gb];exact mul_nonneg (Nat.cast_nonneg _) (cZ (hK.1 x (mem_toFinset.1 hx))).le
   have:=jQ hdd
   exact⟨ac g γ,⟨bv.2 ⟨hdd,by omega⟩,fun x=>f (ac g x),hsum⟩,aM hgd γ⟩
 · have hβp:β∈aa K:=aH.2 ⟨hβ,f,hf⟩
   refine e▸⟨aS (aX hΔ hg (dT hsub hβp) fun e=>hgn (e▸hβp)),fun y=>f (ac g y),?_⟩
   rw[htf,sum_image fun _ _ _ _ h=>eR hgd h]
   conv_lhs=>arg 2;rw[hf]
   rw[hts _ fun x=>(f x:Int)•x];exact sum_congr rfl fun _ _=>by dsimp;rw[i0,aM hgd]
lemma cq{d:Nat}{Δ:List (V d)}(hΔ:O Δ){x:aN d} (hx:x∈aG Δ):
 O (a9 Δ x)/\(a9 Δ x).length+1=Δ.length/\
 (∀ h∈a9 Δ x,h∈aa Δ)/\
 (∀ u v,aB (a9 Δ x) u->aB (a9 Δ x) v->aC (a9 Δ x) u v=aC Δ u v)/\
 ((∀ r,x= .neg r->aa (a9 Δ x)=(aa Δ).filter fun q=>ag Δ q r=0)/\
  (∀ β,x= .pos β->aa (a9 Δ x)=(aa Δ).filter fun q=>aC Δ q β=0)):=by
 have heulL {M:List (V d)} (hM:O M) {S:Finset (V d)} (f:V d->Int) (hS:∀ a∈S,aB M a) (b:V d):
  aC M (∑ a∈S,f a•a) b=∑ a∈S,f a*aC M a b:=
  (co.sum (θ:=(aC M · b)) ⟨fun _ _=>gh hM,fun m _ h=>ji hM m h b⟩
   S _ fun a ha=>dc _ (hS a ha)).trans
   (sum_congr rfl fun a ha=>ji hM _ (hS a ha) b)
 have heulB {K M:List (V d)} (hK:O K) (hM:O M) (hs:∀ h∈K,h∈aa M)
  (he:∀ a∈K,∀ b∈K,aC K a b=aC M a b) {u v}
  (hu:aB K u) (hv:aB K v):aC K u v=aC M u v:=by
  have hR {N:List (V d)} (hN:O N) {a} (ha:aB N a) (hS:∀ b∈K.toFinset,aB N b):
   aC N a (∑ b∈K.toFinset,ag K v b•b)= ∑ b∈K.toFinset,ag K v b*aC N a b:=
   (co.sum (θ:=(aC N a ·)) ⟨fun _ _=>fQ hN,fun m _=>iq hN m ha⟩
    _ _ fun b hb=>dc _ (hS b hb)).trans
    (sum_congr rfl fun b hb=>iq hN _ ha (hS b hb))
  have hsK (a) (ha:a∈K.toFinset):=az (mem_toFinset.1 ha)
  have hsM (a) (ha:a∈K.toFinset):=af (hs a (mem_toFinset.1 ha))
  rw[cw hK hu,cw hK hv,heulL hK _ hsK,heulL hM _ hsM]
  exact sum_congr rfl fun a ha=>congrArg (_* ·) <| (hR hK (hsK a ha) hsK).trans <|
   (sum_congr rfl fun b hb=>congrArg (_* ·) (he a (mem_toFinset.1 ha) b (mem_toFinset.1 hb))).trans
    (hR hM (hsM a ha) hsM).symm
 generalize hp:(Δ.length,cB Δ x)=p
 induction p using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction generalizing Δ x with
 | h _ ih=>
 subst hp;rcases bz.1 hx with ⟨r,hr,rfl⟩ | ⟨β,hβ,rfl⟩
 · rw[it]
   exact⟨hΔ.sublist erase_sublist,
    by have:=length_erase_of_mem hr;have:=length_pos_of_mem hr;omega,
    fun _ hh=>aT hΔ (erase_sublist.subset hh),
    fun _ _ hu hv=>(gj hΔ erase_sublist hu hv).symm,
    ⟨fun _ e=>by cases e;ext;simp[ip hΔ hr],by simp⟩⟩
 · cases Δ with
   | nil=>simp[dY] at hβ
   | cons g L'=>
    have hp_rot:=a4 g L'
    by_cases hβ':β∈aa L'
    · rw[es hΔ hβ']
      obtain⟨hKs,hKlen,hKsub,hKeul,_,hKpos⟩:=ih _ (Prod.Lex.left _ _ (Nat.lt_succ_self _))
       hΔ.tail (bc.2 hβ') rfl
      have hKp:=hKpos β rfl;set Ks:=a9 L' (.pos β)
      have hgKs:O (g :: Ks):=O.cons_iff.2 ⟨hΔ.bM,fun h hh=>by
       have:=jY hΔ (hKsub h hh)
       rcases gc hΔ.ax (hKs.aF hh) (fP hΔ (hKsub h hh)).symm
        (fun e=>be (hKs.1 h hh) (e▸hΔ.bM)) with c | c | c<;>
        [exact Or.inr c;exact Or.inl c;omega],hKs⟩
      have hsub:∀ h∈g :: Ks,h∈aa (g :: L'):=
       List.forall_mem_cons.2 ⟨hΔ.cN,fun h hh=>ck (hKsub h hh)⟩
      have hlen:(g :: Ks).length+1=(g :: L').length:=by simp[hKlen]
      refine⟨hgKs,hlen,hsub,fun _ _=>heulB hgKs hΔ hsub fun a ha b hb=> ?_,
       by simp,fun _ e=> ?_⟩
      · rcases List.mem_cons.1 ha with rfl | ha'<;>rcases List.mem_cons.1 hb with rfl | hb'
        · linarith[dw hgKs (az ha) (az ha),dw hΔ (az List.mem_cons_self) (az List.mem_cons_self)]
        · rw[d6 hgKs (az hb'),d6 hΔ (af (hKsub b hb'))]
        · linarith[dw hgKs (az ha) (az hb),dw hΔ (af (hsub a ha)) (az List.mem_cons_self),
           d6 hgKs (az ha'),
           d6 hΔ (af (hKsub a ha'))]
        · rw[dF hgKs (az ha') (az hb'),dF hΔ (af (hKsub a ha'))
            (af (hKsub b hb')),hKeul a b (az ha') (az hb')]
      · cases e;set K:=g :: Ks
        have hperp:∀ h∈K,aC (g :: L') h β=0:=List.forall_mem_cons.2
         ⟨d6 hΔ (af hβ'),fun h hh=>by
          rw[dF hΔ (af (hKsub h hh)) (af hβ')]
          have hm:=aT hKs hh;rw[hKp,Finset.mem_filter] at hm;exact hm.2⟩
        have hlin {u} (hu:aB (g :: L') u):aC (g :: L') u β=
         ∑ a∈(g :: L').toFinset,ag (g :: L') u a*aC (g :: L') a β:=by
         conv_lhs=>rw[cw hΔ hu]
         exact heulL hΔ _ (fun _ ha=>az (mem_toFinset.1 ha)) β
        refine Finset.Subset.antisymm (fun q hq=>Finset.mem_filter.2 ⟨dT hsub hq,by
          obtain⟨_,f,rfl⟩:=aH.1 hq;rw[heulL hΔ _ fun h hh=>af (hsub h (mem_toFinset.1 hh))]
          exact Finset.sum_eq_zero fun h hh=>by simp[hperp h (mem_toFinset.1 hh)]⟩)
         fun q hq₀=> ?_
        obtain⟨hq,hqe⟩:=Finset.mem_filter.1 hq₀;clear hq₀
        generalize hn:(wt q).toNat=n
        induction n using Nat.strong_induction_on generalizing q with | h n ihn=>
        by_cases hqK:q∈K
        · exact aT hgKs hqK
        · by_cases hex:∃ h∈K,dot h q=1
          · obtain⟨h,hh,hd1⟩:=hex
            have hhd:=hgKs.aF hh;have hhs:=af (hsub h hh);have htr:ac h q=q-h:=by simp[ac,hd1]
            have hact:=dB hΔ (k8 hΔ (hsub h hh)) hq;rw[b5 hhd,htr] at hact
            rcases hact with hp | hnm
            · have he':aC (g :: L') (q-h) β=0:=by
               simp[sub_eq_add_neg,gh hΔ (af hq) (ft hhs),g5 hΔ hhs,hqe,hperp h hh]
              have:wt (q-h)=wt q-wt h:=by simp[sub_eq_add_neg,dK,eQ]
              have:=cZ (hgKs.1 h hh);have:=fG hp
              simpa[<-htr,aM hhd] using aX hgKs hh
               (ihn _ (by omega) _ hp he' rfl) fun e=>by
                have hqd:=dA hq;rw[sub_eq_iff_eq_add.1 e,c9,cd,hhd] at hqd;omega
            · rw[neg_sub] at hnm
              have he':aC (g :: L') (h-q) β=0:=by
               simp[sub_eq_add_neg,gh hΔ hhs (ft (af hq)),g5 hΔ (af hq),hqe,hperp h hh]
              have heq:h=q+(h-q):=by abel
              rcases List.mem_cons.1 hh with rfl | hh'
              · exact(gk hΔ List.mem_cons_self hq hnm heq).elim
              · have h0:=(bT hΔ (af (hKsub h hh'))).1
                rw[heq,cm hΔ (af hq) (af hnm) List.mem_cons_self] at h0
                have:=bn hΔ hq List.mem_cons_self
                have:=bn hΔ hnm List.mem_cons_self
                have hq':=c3 hΔ hq (by omega)
                have hn':=c3 hΔ hnm (by omega)
                rw[dF hΔ (af hq') (af hβ')] at hqe;rw[dF hΔ (af hn') (af hβ')] at he'
                exact(gk hKs hh' (hKp▸Finset.mem_filter.2 ⟨hq',hqe⟩)
                 (hKp▸Finset.mem_filter.2 ⟨hn',he'⟩) heq).elim
          · exfalso;push Not at hex
            let M:=q :: K;set S:=(g :: L').toFinset
            have hM:O M:=O.cons_iff.2 ⟨aS hq,fun h hh=>
             (gc (dA hq) (hgKs.aF hh) (fun e=>hqK (e▸hh))
              fun e=>be (hgKs.1 h hh) (e▸aS hq)).elim Or.inr
              fun o=>o.elim Or.inl fun hd=>(hex h hh (aL q h▸hd)).elim,hgKs⟩
            have he:M.toFinset≃S:=Fintype.equivOfCardEq <| by
             rw[Fintype.card_coe,Fintype.card_coe,toFinset_card_of_nodup hM.nodup,
              toFinset_card_of_nodup hΔ.nodup];simp[M,hlen]
            have hMp {m} (hm:m∈M.toFinset):m∈aa (g :: L')/\aC (g :: L') m β=0:=
             (List.mem_cons.1 (mem_toFinset.1 hm)).elim (· ▸⟨hq,hqe⟩) fun h=>⟨hsub m h,hperp m h⟩
            let A:Matrix S S Rat:=fun i j=>ag (g :: L') (he.symm i).1 j.1
            have hsurj:Function.Surjective A.vecMulLinear:=
             LinearMap.injective_iff_surjective.1 <| (injective_iff_map_eq_zero _).2 fun c hc=>by
              let D:Nat:=∏ i,(c i).den
              have hD:(D:Rat)≠0:=Nat.cast_ne_zero.2 (prod_pos fun i _=>(c i).pos).ne'
              let a (i:S):Int:=(c i).num*∏ j∈univ.erase i,((c j).den:Int)
              have ha (i:S):(a i:Rat)=D*c i:=by
               have:(D:Rat)=(c i).den*∏ j∈univ.erase i,((c j).den:Rat):=by
                dsimp[D];push_cast
                exact(mul_prod_erase univ (fun j:S=>((c j).den:Rat)) (mem_univ i)).symm
               dsimp only[a];push_cast;rw[this,<-Rat.mul_den_eq_num (c i)];ring
              have hj0 (j:S):∑ i:S,a i*ag (g :: L') (he.symm i).1 j.1=0:=by
               have h0:∑ i:S,(a i:Rat)*A i j=0:=by
                simp_rw[ha,mul_assoc,<-mul_sum]
                simpa[Matrix.vecMul,dotProduct] using congrArg ((D:Rat)* ·) (congrFun hc j)
               dsimp[A] at h0;exact_mod_cast h0
              let fM (m:V d):Int:=if hm:m∈M.toFinset then a (he ⟨m,hm⟩) else 0
              have hfM (i:S):fM (he.symm i).1=a i:=by
               simp only[fM,(he.symm i).2,↓reduceDIte,Subtype.coe_eta,Equiv.apply_symm_apply]
              have h0M:∑ m∈M.toFinset,fM m•m=0:=by
               rw[<-sum_attach];change ∑ x:M.toFinset,fM x.1•x.1=0
               rw[<-he.symm.sum_comp];simp_rw[hfM]
               conv_lhs=>arg 2;ext i;rw[cw hΔ (af (hMp (he.symm i).2).1),Finset.smul_sum]
               rw[sum_comm,<-sum_attach]
               exact Finset.sum_eq_zero fun j _=>by
                simp_rw[smul_smul,<-Finset.sum_smul];rw[hj0 j,zero_smul]
              exact funext fun i=>(mul_eq_zero.1 <| by
               rw[<-ha i,<-hfM i,hM.k6 fM h0M _ (mem_toFinset.1 (he.symm i).2),
                Int.cast_zero]).resolve_left hD
            let wv (j:S):Rat:=aC (g :: L') j.1 β
            have hAw:A.mulVec wv=0:=funext fun i=>by
             obtain⟨h1,h2⟩:=hMp (he.symm i).2;have h0:=(h2.symm.trans (hlin (af h1))).symm
             rw[<-sum_attach] at h0;change ∑ j:S,A i j*wv j=0;dsimp[A,wv]
             exact_mod_cast (show ∑ j:S,ag (g :: L') (he.symm i).1 j.1*
              aC (g :: L') j.1 β=0 from h0)
            have hw0 (j:S):aC (g :: L') j.1 β=0:=by
             obtain⟨c,hc⟩:=hsurj (Pi.single j 1)
             have h0:wv j=0:=by
              calc wv j=Pi.single j 1 ⬝ᵥ wv:=by simp
               _=A.vecMul c ⬝ᵥ wv:=by rw[<-hc];rfl
               _=0:=by rw[<-Matrix.dotProduct_mulVec,hAw,dotProduct_zero]
             dsimp[wv] at h0;exact_mod_cast h0
            have hβ0:=hlin (af hβ)
            rw[<-sum_attach,Finset.sum_eq_zero fun j _=>by simp[hw0 j]] at hβ0
            have:=dw hΔ (af hβ) (af hβ)
            rw[hβ0,dA hβ] at this;omega
    · rw[gs hΔ hβ hβ']
      obtain⟨hK',hK'len,hK'sub,hK'eul,hK'neg,hK'pos⟩:=ih _ (by
        rw[show (L' ++ [g]).length=(g :: L').length by simp]
        exact Prod.Lex.right _ (er hΔ hβ))
       hΔ.rotate (gl hΔ hx) rfl
      set K':=a9 (L' ++ [g]) (aj g (.pos β));have hK'0:=fun h hh=>a7 hp_rot▸hK'sub h hh
      have hK'p:aa K'=(aa (L' ++ [g])).filter fun δ=>aC (g :: L') (ac g δ) β=0:=by
       by_cases hβg:β=g
       · rw[hK'neg g (by simp[hβg,aj]),hβg];ext δ
         simp only[Finset.mem_filter];refine and_congr_right fun hδ=> ?_
         have hδs:=af (a7 hp_rot▸hδ)
         rw[<-en hΔ (eI List.mem_cons_self hδs) (az List.mem_cons_self),aM hΔ.ax,bI hΔ.ax,
          ln hΔ.rotate _ (az (by simp)),
          eJ hΔ hδs,cO hΔ hp_rot hδs List.mem_cons_self,neg_eq_zero]
       · rw[hK'pos _ (bY hΔ.bM (aS hβ) hβg)];ext δ
         simp only[Finset.mem_filter];exact and_congr_right fun hδ=>by
          rw[<-en hΔ (eI List.mem_cons_self (af (a7 hp_rot▸hδ))) (af hβ),aM hΔ.ax]
      have hcg:0< ag (g :: L') β g:=lt_of_le_of_ne (bn hΔ hβ List.mem_cons_self) fun e=>
        hβ' (c3 hΔ hβ e.symm)
      have hgnp:g∉aa K':=by
       rw[hK'p,Finset.mem_filter,bI hΔ.ax,g5 hΔ (az List.mem_cons_self),fe hΔ];omega
      have hgn:g∉K':=fun hm=>hgnp (aT hK' hm)
      have hKm:=g8 hΔ List.mem_cons_self hK' hK'0 hgn
      have hsub:∀ h∈K'.map (ac g),h∈aa (g :: L'):=fun _ hh=>by
       obtain⟨h',hh',rfl⟩:=List.mem_map.1 hh
       exact aX hΔ List.mem_cons_self (hK'0 h' hh') fun e=>hgn (e▸hh')
      have hmap (M:List (V d)) (hM:O M) (hsM:∀ h∈M,h∈aa (g :: L'))
       (hnM:g∉M):∀ a∈M,∀ b∈M,
       aC (M.map (ac g)) (ac g a) (ac g b)=aC M a b:=by
       induction M with
       | nil=>simp
       | cons c M ihM=>
        intro a ha b hb;have hMm:O (ac g c :: M.map (ac g)):=g8 hΔ List.mem_cons_self hM hsM hnM
        simp only[List.map_cons]
        rcases List.mem_cons.1 ha with rfl | ha'<;>rcases List.mem_cons.1 hb with rfl | hb'
        · have s1:=dw hMm (az List.mem_cons_self) (az List.mem_cons_self)
          rw[eS hΔ.ax] at s1;linarith[dw hM (az ha) (az ha)]
        · rw[d6 hMm (az (mem_map_of_mem hb')),d6 hM (az hb')]
        · have s1:=dw hMm (az (mem_cons_of_mem _ (mem_map_of_mem ha'))) (az List.mem_cons_self)
          rw[d6 hMm (az (mem_map_of_mem ha')),eS hΔ.ax] at s1
          linarith[dw hM (az ha) (az hb),d6 hM (az ha')]
        · rw[dF hMm (az (mem_map_of_mem ha')) (az (mem_map_of_mem hb')),dF hM (az ha') (az hb'),
           ihM hM.tail (fun h hh=>hsM h (mem_cons_of_mem c hh))
            (mt (mem_cons_of_mem c) hnM) a ha' b hb']
      refine⟨hKm,by
       simp[hK'len],hsub,fun _ _=>heulB hKm hΔ hsub fun a ha b hb=>by
       obtain⟨u,hu,rfl⟩:=List.mem_map.1 ha;obtain⟨v,hv,rfl⟩:=List.mem_map.1 hb
       rw[hmap K' hK' hK'0 hgn u hu v hv,hK'eul u v (az hu) (az hv),<-en hΔ (af (hsub _ ha))
         (af (hsub _ hb)),aM hΔ.ax,aM hΔ.ax],
       by simp,fun _ e=> ?_⟩
      cases e;rw[g9 hΔ List.mem_cons_self hK' hK'0 hgnp,hK'p]
      ext q;simp only[mem_image,Finset.mem_filter,<-a7 hp_rot]
      exact⟨fun⟨δ,⟨hδ,he0⟩,eq⟩=>eq▸⟨aX hΔ List.mem_cons_self hδ fun e=>by
       rw[e,bI hΔ.ax,g5 hΔ (az List.mem_cons_self),fe hΔ] at he0;omega,he0⟩,
       fun⟨hq,he0⟩=>⟨ac g q,⟨aX hΔ List.mem_cons_self hq fun e=>by
        rw[e,fe hΔ] at he0;omega,
        by rwa[aM hΔ.ax]⟩,aM hΔ.ax q⟩⟩
lemma lB{K₁ K₂:List (V d)}(h₁:O K₁)(h₂:O K₂)
 (heq:aa K₁=aa K₂):∀ x,x∈K₁↔x∈K₂:=by
 have hd {A B:List (V d)} (hA:O A) (hB:O B) (e:aa A=aa B) (x) (hx:x∈A):x∈B:=by
  by_contra hn;obtain⟨q,hq,_,hs⟩:=ic hB (e▸aT hA hx) hn
  exact gk hA hx (e.symm▸aT hB hq) (e.symm▸hs) (by abel)
 exact fun x=>⟨hd h₁ h₂ heq x,hd h₂ h₁ heq.symm x⟩
lemma iu{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {β:V d} (hβ:β∈aa Δ'):
 cA (a9 Δ' (.pos β) ++ [g]) (a9 (Δ' ++ [g]) (aj g (.pos β))):=by
 have hp:=a4 g Δ';have hβΔ:β∈aa (g :: Δ'):=ck hβ;have hβg:=fP hΔ hβ
 rw[bY hΔ.bM (aS hβΔ) hβg]
 have hβ':ac g β∈aa (Δ' ++ [g]):=a7 hp▸aX hΔ List.mem_cons_self hβΔ hβg
 obtain⟨hK,_,hKsub,hKeul,_,hKpos⟩:=cq hΔ (bc.2 hβΔ);rw[es hΔ hβ] at hK hKsub hKeul hKpos
 obtain⟨hKr,_,_,hKreul,_,hKrpos⟩:=cq hΔ.rotate (bc.2 hβ')
 set Ks:=a9 Δ' (.pos β);have hpK:=a4 g Ks
 have hrot {M:List (V d)} {q} (hqM:O (q :: M)) {a b} (ha:aB (q :: M) a) (hb:aB (q :: M) b):
  aC (M ++ [q]) a b=aC (q :: M) a b+ ag (q :: M) a q*(dot q b-2*ag (q :: M) b q) -
   ag (q :: M) b q*(dot q a-2*ag (q :: M) a q):=by
  have hpM:=a4 q M
  have hd {v} (hv:aB (q :: M) v):
   ∑ h∈M.toFinset,ag (q :: M) v h*dot q h=dot q v-2*ag (q :: M) v q:=by
   linarith[gY hqM hv]
  have s1:∑ h∈M.toFinset,ag (M ++ [q]) b h*dot q h= ∑ h∈M.toFinset,ag (q :: M) b h*dot q h:=
   sum_congr rfl fun h hh=>by rw[cO hqM hpM hb (mem_cons_of_mem q (mem_toFinset.1 hh))]
  have s2:∑ h∈M.toFinset,ag (q :: M) a h*dot h q= ∑ h∈M.toFinset,ag (q :: M) a h*dot q h:=
   sum_congr rfl fun _ _=>by rw[aL]
  simp only[aC,ja hqM.tail.nodup hqM.a8,ek M (fun _ hx=>cO hqM hpM ha (mem_cons_of_mem q hx))
    fun _ hx=>cO hqM hpM hb (mem_cons_of_mem q hx),
   cO hqM hpM ha List.mem_cons_self,cO hqM hpM hb List.mem_cons_self,
   s1,bF,s2,hd ha,hd hb];ring
 have hset:=lB hK.rotate hKr <| by
  rw[<-a7 hpK,hKpos β rfl,hKrpos _ rfl];ext δ
  simp only[Finset.mem_filter,<-a7 hp];refine and_congr_right fun hδ=> ?_
  have hδs:=af hδ;have hgs:aB (Δ' ++ [g]) g:=az (by simp)
  rw[show ac g β=β+(-dot g β)•g by
   simp[ac,sub_eq_add_neg],
   fQ hΔ.rotate (dd hp.subset (af hβΔ)) (dc _ hgs),
   iq hΔ.rotate _ (dd hp.subset hδs) hgs,
   eJ hΔ hδs,hrot hΔ hδs (af hβΔ),
   (bT hΔ (af hβ)).1];ring_nf
 refine lz hK.rotate hKr hset fun u hu v hv=> ?_
 have huK:=hpK.symm.subset hu;have hvK:=hpK.symm.subset hv
 have hzg {w} (hw:w∈g :: Ks):ag (g :: Ks) w g=ag (g :: Δ') w g:=
  (List.mem_cons.1 hw).elim (fun e=>by simp[e,dQ hK List.mem_cons_self,dQ hΔ List.mem_cons_self])
   fun hw'=>by
    simp[ci hK (mem_cons_of_mem g hw') List.mem_cons_self,
    show g≠w from fun e=>hK.a8 (e▸hw'),(bT hΔ (af ((cq hΔ.tail (bc.2 hβ)).2.2.1 w hw'))).1]
 rw[hKreul u v (az ((hset u).1 hu)) (az ((hset v).1 hv)),hrot hK (az huK) (az hvK),
  hrot hΔ (af (hKsub u huK)) (af (hKsub v hvK)),
  hKeul u v (az huK) (az hvK),hzg huK,hzg hvK]
lemma fU{d:Nat}{Δ:List (V d)}(hΔ:O Δ){x:aN d} (hx:x∈aG Δ) {w:ae d} (hs:ao Δ w):
 ao (a9 Δ x) (aD (a9 Δ x) w):=by
 obtain⟨hK,_,hKsub,hKeul,_⟩:=cq hΔ hx
 refine(fR hK _).2 ⟨bE hK w,fun α hα β hβ hsum hω=> ?_⟩
 rw[a6 hK] at hsum ⊢
 exact b6 (((fR hΔ w).1 hs).2 α (dT hKsub hα) β (dT hKsub hβ) (b6 hsum (dT hKsub (bk hsum)))
  (by
   rwa[bK,<-hKeul α β (af hα) (af hβ),
   <-hKeul β α (af hβ) (af hα)])) hα
lemma iw{Δ K:List (V d)}(hΔ:O Δ){g:V d}
 (hg:g∈Δ) (hK:O K) (hsub:∀ h∈K,h∈aa Δ) (hgn:g∉aa K)
 {u:ae d} (hu:u∈ar K):
 ad (K.map (ac g)) (Y g*u*Y g)=(ad K u).image (ac g):=by
 have hgd:=hΔ.aF hg
 have htr {z} (hz:z∈aa K):ac g z∈posRoots d:=aS (aX hΔ hg (dT hsub hz) fun e=>hgn (e▸hz))
 have hiff {β} (hβ:β∈aa K):
  -((Y g*u*Y g).1.symm (ac g β))∈posRoots d↔ -(u.1.symm β)∈posRoots d:=by
  have ha:(Y g*u*Y g).1.symm (ac g β)=ac g (u.1.symm β):=by
   change(Y g).1.symm (u.1.symm ((Y g).1.symm (ac g β)))=_
   rw[fp hgd (ac g β),aM hgd,fp hgd]
  rw[ha,<-b8]
  exact(dB hK ((ar K).inv_mem hu) hβ).elim (fun hp=>iff_of_false (b8 g _▸be (htr hp))
    (be (aS hp)))
   fun hn=>iff_of_true (htr hn) (aS hn)
 ext;simp only[aw,g9 hΔ hg hK hsub hgn,mem_image]
 exact⟨fun⟨⟨β,hβ,e⟩,hr⟩=>e▸⟨β,⟨hβ,(hiff hβ).1 (e▸hr)⟩,rfl⟩,
  fun⟨β,⟨hβ,hr⟩,e⟩=>e▸⟨⟨β,hβ,rfl⟩,(hiff hβ).2 hr⟩⟩
lemma lC{Δ K:List (V d)}(hΔ:O Δ){g:V d}
 (hg:g∈Δ) (hK:O K) (hsub:∀ h∈K,h∈aa Δ) (hgn:g∉aa K)
 (w:ae d):
 aD (K.map (ac g)) w=Y g*aD K (Y g*w)*Y g:=by
 have hgd:=hΔ.aF hg;have hKm:=g8 hΔ hg hK hsub fun hm=>hgn (aT hK hm)
 have hW:Y g*aD K (Y g*w)*Y g∈ar (K.map (ac g)):=by
  obtain⟨L,hL,he⟩:=ig (bE hK (Y g*w));rw[<-he];clear he
  induction L with
  | nil=>simp[dn,(ar _).one_mem]
  | cons r R ih=>
   have hr:=hL r List.mem_cons_self
   rw[List.map_cons,List.prod_cons,show Y g*(Y r*(R.map Y).prod)*Y g=
    Y (ac g r)*(Y g*(R.map Y).prod*Y g) by simp[fF hgd (hK.aF hr),mul_assoc,bL]]
   exact(ar _).mul_mem (cI (mem_map_of_mem hr)) (ih fun x hx=>hL x (mem_cons_of_mem r hx))
 refine d4 hKm (bE hKm w) hW ?_
 rw[a6 hKm,iw hΔ hg hK hsub hgn (bE hK _),a6 hK]
 have ha (β):(Y g*w).1.symm β=w.1.symm (ac g β):=by
  change w.1.symm ((Y g).1.symm β)=_;rw[fp hgd]
 ext;simp only[aw,mem_image,g9 hΔ hg hK hsub hgn,ha]
 exact⟨fun⟨⟨β,hβ,e⟩,hr⟩=>e▸⟨β,⟨hβ,e▸hr⟩,rfl⟩,
  fun⟨β,⟨hβ,hr⟩,e⟩=>e▸⟨⟨β,hβ,rfl⟩,hr⟩⟩
lemma lD{Δ K:List (V d)}(hΔ:O Δ){g:V d}(hg:g∈Δ)
 (hK:O K) (hsub:∀ h∈K,h∈aa Δ) (hgn:g∉aa K) {u:ae d}
 (hsu:ao K u):ao (K.map (ac g)) (Y g*u*Y g)/\
  ah (K.map (ac g)) (Y g*u*Y g)=(ah K u).image (c5 (ac g)):=by
 have hgd:=hΔ.aF hg;have hinj:=eR hgd
 refine(cv (fun M z=>(∀ h∈M,h∈aa Δ)->g∉aa M->ao M z->ao (M.map (ac g)) (Y g*z*Y g)/\
   ah (M.map (ac g)) (Y g*z*Y g)=(ah M z).image (c5 (ac g)))
  (fun z _ _ hs=>⟨by simp[(fr z).1 hs,fr,dn],by simp[g6]⟩)
  (fun a M' z haM haz ih hsM hnM hsz=> ?_)
  (fun a M' z haM haz ih hsM hnM hsz=> ?_) K u hK) hsub hgn hsu
 · have hpM:=a4 a M'
   have hMm:O (ac g a :: M'.map (ac g)):=g8 hΔ hg haM hsM fun hm=>hnM (aT haM hm)
   have ham:ac g a∈ad (ac g a :: M'.map (ac g)) (Y g*z*Y g):=
    iw hΔ hg haM hsM hnM (a5 _ z haM hsz)▸mem_image_of_mem _ haz
   obtain⟨ihs,ihc⟩:=ih (fun h hh=>hsM h (hpM.symm.subset hh)) (a7 hpM▸hnM)
    ((bg haM haz).1 hsz)
   have hmul:Y (ac g a)*(Y g*z*Y g)= Y g*(Y a*z)*Y g:=by simp[fF hgd haM.ax,mul_assoc,bL]
   have hml:M'.map (ac g) ++ [ac g a]=(M' ++ [a]).map (ac g):=by simp
   simp only[List.map_cons,bg hMm ham,bA hMm ham,bA haM haz,hmul,hml,ihs,ihc,true_and,image_image]
   refine image_congr fun z _=> ?_
   cases z with
   | neg q=>by_cases h:q=a<;>simp[c5,aj,h,hinj.eq_iff]
   | pos γ=>
    have hna:ac g γ= -ac g a↔γ= -a:=by rw[<-b8,hinj.eq_iff]
    by_cases h1:γ=a
    · simp[c5,aj,h1]
    · by_cases h2:γ= -a
      · subst h2;simp[c5,aj,h1,b8,show -ac g a≠ac g a from fun e=>h1 (hinj (by rwa[b8]))]
      · simp only[Function.comp_apply,c5,aj,if_neg h1,if_neg h2,
         if_neg (mt hinj.eq_iff.1 h1),if_neg (mt hna.1 h2),aN.pos.injEq]
        change ac g γ - dot (ac g a) (ac g γ)•ac g a=_;rw[eS hgd a γ];ext
        simp only[ac,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,d9,cY];ring
 · have hMm:O (ac g a :: M'.map (ac g)):=g8 hΔ hg haM hsM fun hm=>hnM (aT haM hm)
   have ham:ac g a∉ad (ac g a :: M'.map (ac g)) (Y g*z*Y g):=by
    change ac g a∉ad ((a :: M').map (ac g)) _
    rwa[iw hΔ hg haM hsM hnM (a5 _ z haM hsz),hinj.mem_finset_image]
   obtain⟨ihs,ihc⟩:=ih z (fun h hh=>hsM h (mem_cons_of_mem a hh))
    (mt ck hnM) ((bh haM haz).1 hsz)
   simp[List.map_cons,bh hMm ham,br hMm ham,br haM haz,ihs,ihc,image_insert,c5]
lemma lE{g:V d}{L':List (V d)}(hL:O (g :: L')) {β:V d} (hβ:β∈aa (g :: L')) (hβ':β∉aa L'):
 aC (L' ++ [g]) g (ac g β)<0:=by
 have:=lt_of_le_of_ne (bn hL hβ List.mem_cons_self) fun e=>hβ' (c3 hL hβ e.symm)
 have he:=en hL (ft (az List.mem_cons_self)) (af hβ)
 rw[b8,bI hL.ax,neg_neg,g5 hL (az List.mem_cons_self),fe hL] at he;omega
lemma kh{g:V d}{L':List (V d)}(hL:O (g :: L')) {β:V d} (hβ:β∈aa (g :: L')) (hβ':β∉aa L'):
 g∉aa (a9 (L' ++ [g]) (aj g (.pos β))):=by
 obtain⟨_,_,_,_,hneg,hpos⟩:=cq hL.rotate (gl hL (bc.2 hβ))
 by_cases e:β=g
 · rw[hneg g (by simp[e,aj]),Finset.mem_filter,dQ hL.rotate (by simp)];omega
 · rw[hpos _ (bY hL.bM (aS hβ) e),Finset.mem_filter]
   have:=lE hL hβ hβ';omega
lemma ki{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 {β:V d} (hβ:β∈aa (g :: Δ')) (hβ':β∉aa Δ') {w':ae d}
 (hsw':ao (Δ' ++ [g]) w') (hm:aj g (.pos β)∈ah (Δ' ++ [g]) w'):
 g∉ad (g :: Δ') w':=fun hgw'=>by
 have hgwR:g∈ad (Δ' ++ [g]) w':=aP (a4 g Δ') w'▸hgw'
 by_cases e:β=g
 · exact kb hΔ.rotate hsw' (by simp) hgwR (by simpa[e,aj] using hm)
 · have hbp:ac g β∈aa (Δ' ++ [g]):=a7 (a4 g Δ')▸aX hΔ List.mem_cons_self hβ e
   have hcw:=(ir hΔ.rotate hsw' hbp).1 (bY hΔ.bM (aS hβ) e▸hm)
   linarith[lw hΔ.rotate hsw' (kd hΔ.rotate (ac g β)) (fun c hc=>neg_nonneg.2 (hcw c hc)) hgwR,
    lE hΔ hβ hβ']
lemma ix{g:V d}{L':List (V d)}(hL:O (g :: L'))
 {β:V d} (hβ':β∉aa L') {w:ae d} (hs:ao (g :: L') w)
 (hβw:β∈ad (g :: L') w):g∈ad (g :: L') w:=by
 by_contra h
 exact hβ' (bk (cg hL (a5 L' w hL.tail ((bh hL h).1 hs))▸hβw))
lemma hC{g:V d}{L' Ks:List (V d)}(hL:O (g :: L'))
 (hK:O (g :: Ks)) (hsub:∀ h∈g :: Ks,h∈aa (g :: L'))
 {w:ae d} (hgw:g∈ad (g :: L') w):
 aD (Ks ++ [g]) (Y g*w)=Y g*aD (g :: Ks) w:=by
 have hpK:=a4 g Ks;have hgp:g∈ad (g :: Ks) (aD (g :: Ks) w):=(a6 hK w).symm▸b6 hgw hK.cN
 refine d4 hK.rotate (bE hK.rotate _) (fb hpK▸(ar _).mul_mem (cI List.mem_cons_self) (bE hK w)) ?_
 rw[a6 hK.rotate,aP hpK.symm (Y g*aD (g :: Ks) w)]
 ext γ;rw[dN hK List.mem_cons_self hgp,a6 hK,aw,aw,<-a7 hpK]
 refine⟨fun⟨hγK,hr⟩=> ?_,fun⟨hne,hδK,hr⟩=>⟨by
  simpa[aM hL.ax] using aX hK List.mem_cons_self hδK hne,
  (aw.1 <| (dN hL List.mem_cons_self hgw).2 ⟨hne,aw.2 ⟨dT hsub hδK,hr⟩⟩).2⟩⟩
 obtain⟨hne,hδL⟩:=(dN hL List.mem_cons_self hgw).1 (aw.2 ⟨dT hsub hγK,hr⟩)
 exact⟨hne,aX hK List.mem_cons_self hγK fun e=>be hL.bM
  (by simpa[e,bI hL.ax] using aS (bk hδL)),(aw.1 hδL).2⟩
lemma gw{g:V d}{L' Ks:List (V d)}(hL:O (g :: L'))
 (hK:O (g :: Ks)) (hKsub:∀ h∈Ks,h∈aa L') {w:ae d}
 (hs:ao L' w):aD (g :: Ks) w=aD Ks w:=by
 have hs0:∀ h∈g :: Ks,h∈aa (g :: L'):=
  List.forall_mem_cons.2 ⟨hL.cN,fun h hh=>ck (hKsub h hh)⟩
 refine d4 hK (bE hK w) (dZ (fun _=>mem_cons_of_mem g) (bE hK.tail w)) ?_
 rw[a6 hK,cg hK (bE hK.tail w),a6 hK.tail]
 refine Finset.Subset.antisymm (fun γ hγ=>b6 hγ (c3 hK
  (bk hγ) ?_)) (dC (fun _=>mem_cons_of_mem g) w)
 have h0:=(bT hL (af (bk (cg hL (a5 L' w hL.tail hs)▸b6 hγ (dT hs0 (bk hγ)))))).1
 have hsum:=cw hK (af (bk hγ));rw[toFinset_cons,sum_insert (mt mem_toFinset.1 hK.a8)] at hsum
 have hr:aB L' (∑ x∈Ks.toFinset,ag (g :: Ks) γ x•x):=
  gg _ _ fun x hx=>dc _ (af (hKsub x (mem_toFinset.1 hx)))
 rwa[hsum,cm hL (dc _ (az List.mem_cons_self))
  (dd (fun _=>mem_cons_of_mem g) hr) List.mem_cons_self,
  (bT hL hr).1,add_zero,
  eT hL _ (az List.mem_cons_self) List.mem_cons_self,
  dQ hL List.mem_cons_self,mul_one] at h0
lemma hO{d:Nat}{Δ:List (V d)}(hΔ:O Δ){x:aN d} (hx:x∈aG Δ):
 let K:=a9 Δ x
 (∀ u,ao K u->∃ w,ao Δ w/\x∈ah Δ w/\aD K w=u)/\
 (∀ w₁ w₂,ao Δ w₁->x∈ah Δ w₁->ao Δ w₂->x∈ah Δ w₂->
  (ap Δ w₁ w₂↔ap K (aD K w₁) (aD K w₂)))/\
 (∀ w,ao Δ w->((∃ r,x= .neg r)\/(∃ β,x= .pos β/\β∈ad Δ w))->
  ∀ w',ao Δ w'->x∈ah Δ w'->aD K w'=aD K w->ap Δ w' w):=by
 dsimp only
 generalize hp:(Δ.length,cB Δ x)=p
 induction p using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction generalizing Δ x with
 | h _ ih=>
 subst hp;rcases bz.1 hx with ⟨r,hr,rfl⟩ | ⟨β,hβ,rfl⟩
 · rw[it];have hK:=hΔ.sublist (erase_sublist (a:=r))
   have hwK {w} (hs:ao Δ w) (hm: .neg r∈ah Δ w):w∈ar (Δ.erase r):=
    a5 _ w hK ((fS hΔ hr w).1 ⟨hs,hm⟩)
   exact⟨fun u hsu=>let ⟨hs,hm⟩:=(fS hΔ hr u).2 hsu
    ⟨u,hs,hm,fK hK (a5 _ u hK hsu)⟩,
    fun _ _ s1 m1 s2 m2=>by
     simp[fK hK (hwK s1 m1),fK hK (hwK s2 m2),
     ap,ef hΔ hK erase_sublist.subset,hwK s1 m1,hwK s2 m2],
    fun w _ _ w' s' m' he=>(fL hΔ hK erase_sublist.subset (hwK s' m') w).2
     (by rw[<-he,fK hK (hwK s' m')];exact ap.refl _ _)⟩
 · cases Δ with
   | nil=>simp[dY] at hβ
   | cons g L'=>
    have hp_rot:=a4 g L';have hsig:=gl hΔ hx
    obtain⟨ihr_s,ihr_o,ihr_p⟩:=ih _ (by
      rw[show (L' ++ [g]).length=(g :: L').length by simp]
      exact Prod.Lex.right _ (er hΔ hβ)) hΔ.rotate hsig rfl
    have hhalf {w} (hgw:g∈ad (g :: L') w): ao (g :: L') w/\ .pos β∈ah (g :: L') w↔
      ao (L' ++ [g]) (Y g*w)/\aj g (.pos β)∈ah (L' ++ [g]) (Y g*w):=by
     rw[bg hΔ hgw,bA hΔ hgw,dR hΔ.ax]
    have hlift {w'} (hgn:g∉ad (g :: L') w') (s':ao (L' ++ [g]) w')
     (m':aj g (.pos β)∈ah (L' ++ [g]) w'):
     g∈ad (g :: L') (Y g*w')/\ao (g :: L') (Y g*w')/\ .pos β∈ah (g :: L') (Y g*w'):=
     let hgw:=fI hΔ List.mem_cons_self hgn
     ⟨hgw,(hhalf hgw).2 (by simpa[bL] using ⟨s',m'⟩)⟩
    have hsr (w) (hgw:g∈ad (g :: L') w) (hβw:β∈ad (g :: L') w) (e:β≠g):
     (∃ r,aj g (.pos β)= .neg r)\/ ∃ γ,aj g (.pos β)= .pos γ/\γ∈ad (L' ++ [g]) (Y g*w):=
     Or.inr ⟨ac g β,bY hΔ.bM (aS hβ) e,by
      rw[aP hp_rot.symm,dD hΔ List.mem_cons_self w hgw]
      exact mem_image_of_mem _ (mem_erase.2 ⟨e,hβw⟩)⟩
    by_cases hβ':β∈aa L'
    · rw[es hΔ hβ']
      obtain⟨ihs_s,ihs_o,ihs_p⟩:=ih _ (Prod.Lex.left _ _ (Nat.lt_succ_self _))
       hΔ.tail (bc.2 hβ') rfl
      set Ks:=a9 L' (.pos β);have hce:=iu hΔ hβ'
      obtain⟨hK,_,hKsub,_⟩:=cq hΔ hx;rw[es hΔ hβ'] at hK hKsub
      have hKsub':=(cq hΔ.tail (bc.2 hβ')).2.2.1;have hpK:=a4 g Ks
      have hpr (w'):aD (a9 (L' ++ [g]) (aj g (.pos β))) w'=aD (Ks ++ [g]) w':=
       (jV hK.rotate hce.perm w').symm
      have hgi (w):g∈ad (g :: L') w↔g∈ad (g :: Ks) (aD (g :: Ks) w):=by
       rw[a6 hK];simp only[aw,hΔ.cN,hK.cN,true_and]
      have hcn {w} (h:g∉ad (g :: L') w) (hm: .pos β∈ah (g :: L') w): .pos β∈ah L' w:=
       (Finset.mem_insert.1 (br hΔ h▸hm)).resolve_left (by simp)
      refine⟨fun u hsu=> ?_,fun w₁ w₂ s₁ m₁ s₂ m₂=>⟨fun hle _ hδ=>by
       rw[a6 hK] at hδ ⊢
       exact b6 (hle (b6 hδ (dT hKsub (bk hδ))))
        (bk hδ),fun hle=> ?_⟩,fun w sw hc w' sw' mw' he=> ?_⟩
      · by_cases hgu:g∈ad (g :: Ks) u
        · obtain⟨w',s',m',pw'⟩:=ihr_s _ ((hce.jj hK.rotate _).1 ((bg hK hgu).1 hsu))
          obtain⟨hgw,s0,m0⟩:=hlift (fun hm=>db hK List.mem_cons_self hgu <| by
           rw[aP hpK,<-pw',hpr,a6 hK.rotate]
           exact b6 hm (aT hK.rotate (by simp))) s' m'
          refine⟨Y g*w',s0,m0,?_⟩
          have h1:=hC hΔ hK hKsub hgw;rw[bL,<-hpr,pw'] at h1
          simpa[bL] using (congrArg (Y g* ·) h1).symm
        · obtain⟨w,sw,mw,pw⟩:=ihs_s u ((bh hK hgu).1 hsu)
          have hgn:=io hΔ (a5 L' w hΔ.tail sw)
          exact⟨w,(bh hΔ hgn).2 sw,br hΔ hgn▸mem_insert_of_mem mw,
           (gw hΔ hK hKsub' sw).trans pw⟩
      · by_cases g₁:g∈ad (g :: L') w₁<;>by_cases g₂:g∈ad (g :: L') w₂
        · obtain⟨s₁',m₁'⟩:=(hhalf g₁).1 ⟨s₁,m₁⟩
          obtain⟨s₂',m₂'⟩:=(hhalf g₂).1 ⟨s₂,m₂⟩
          refine(d5 hΔ List.mem_cons_self g₁ g₂).1 ((dr hp_rot).2
           ((ihr_o _ _ s₁' m₁' s₂' m₂').2 ?_))
          rw[hpr,hpr,hC hΔ hK hKsub g₁,hC hΔ hK hKsub g₂]
          exact(dr (hpK.trans hce.perm)).1
           ((d5 hK List.mem_cons_self ((hgi w₁).1 g₁) ((hgi w₂).1 g₂)).2 hle)
        · exact absurd (hle ((hgi w₁).1 g₁)) ((hgi w₂).not.1 g₂)
        · have s₁':=(bh hΔ g₁).1 s₁;have hsl:=sublist_cons_self g L'
          refine(fL hΔ hΔ.tail hsl.subset (a5 L' w₁ hΔ.tail s₁') w₂).2
           ((ihs_o _ _ s₁' (hcn g₁ m₁) (fv hΔ hsl s₂)
            (ke hΔ hsl s₂ hβ' m₂)).2 fun δ hδ=> ?_)
          have hδ2:=a6 hK w₂▸hle (by rwa[gw hΔ hK hKsub' s₁',cg hK (bE hK.tail w₁)])
          rw[a6 hK.tail] at hδ ⊢
          exact b6 (show δ∈ad L' (aD L' w₂) by
           rw[a6 hΔ.tail]
           exact b6 hδ2 (dT hKsub' (bk hδ))) (bk hδ)
        · have s₁':=(bh hΔ g₁).1 s₁
          have s₂':=(bh hΔ g₂).1 s₂
          rw[gw hΔ hK hKsub' s₁',gw hΔ hK hKsub' s₂',ap,cg hK (bE hK.tail w₁),
           cg hK (bE hK.tail w₂)] at hle
          rw[ap,cg hΔ (a5 L' w₁ hΔ.tail s₁'),cg hΔ (a5 L' w₂ hΔ.tail s₂')]
          exact(ihs_o _ _ s₁' (hcn g₁ m₁) s₂' (hcn g₂ m₂)).2 hle
      · have hβw:β∈ad (g :: L') w:=by rcases hc with ⟨_,⟨⟩⟩ | ⟨_,⟨⟩,h⟩;exact h
        by_cases hgw:g∈ad (g :: L') w
        · have hgw':=(hgi w').2 (he.symm▸(hgi w).1 hgw)
          obtain⟨sw'1,mw'1⟩:=(hhalf hgw').1 ⟨sw',mw'⟩
          exact(d5 hΔ List.mem_cons_self hgw' hgw).1 ((dr hp_rot).2 <|
           ihr_p _ ((bg hΔ hgw).1 sw) (hsr w hgw hβw (fP hΔ hβ'))
            _ sw'1 mw'1 (by
             rw[hpr,hpr,hC hΔ hK hKsub hgw',
             hC hΔ hK hKsub hgw,he]))
        · have hgw':g∉ad (g :: L') w':=fun h=>hgw ((hgi w).2 (he▸(hgi w').1 h))
          have sw1:=(bh hΔ hgw).1 sw;have sw'1:=(bh hΔ hgw').1 sw'
          have hiw:=cg hΔ (a5 L' w hΔ.tail sw1)
          rw[gw hΔ hK hKsub' sw'1,gw hΔ hK hKsub' sw1] at he
          rw[ap,cg hΔ (a5 L' w' hΔ.tail sw'1),hiw]
          exact ihs_p w sw1 (Or.inr ⟨β,rfl,hiw▸hβw⟩) w' sw'1 (hcn hgw' mw') he
    · rw[gs hΔ hβ hβ']
      set K':=a9 (L' ++ [g]) (aj g (.pos β));obtain⟨hK',_,hK'sub,_⟩:=cq hΔ.rotate hsig
      have hK'0:=fun h hh=>a7 hp_rot▸hK'sub h hh
      have hgn:=kh hΔ hβ hβ';have hpm:=lC hΔ List.mem_cons_self hK' hK'0 hgn
      refine⟨fun u hsu=> ?_,fun w₁ w₂ s₁ m₁ s₂ m₂=> ?_,fun w sw hc w' sw' mw' he=> ?_⟩
      · have hKm:=g8 hΔ List.mem_cons_self hK' hK'0 fun hm=>hgn (aT hK' hm)
        have hsu':ao K' (Y g*u*Y g):=by
         simpa[List.map_map,Function.comp_def,aM hΔ.ax] using
          (lD hΔ List.mem_cons_self hKm (fun _ hh=>by
           obtain⟨h',hh',rfl⟩:=List.mem_map.1 hh
           exact aX hΔ List.mem_cons_self (hK'0 h' hh') fun e=>hgn (e▸aT hK' hh'))
           (by
            rw[g9 hΔ List.mem_cons_self hK' hK'0 hgn,mem_image]
            exact fun⟨_,hδ,e⟩=>fH hΔ List.mem_cons_self (dT hK'0 hδ) e) hsu).1
        obtain⟨w',s',m',pw'⟩:=ihr_s _ hsu'
        obtain⟨_,s0,m0⟩:=hlift (ki hΔ hβ hβ' s' m') s' m'
        exact⟨Y g*w',s0,m0,by rw[hpm,bL,pw',lA]⟩
      · have g₁:=ix hΔ hβ' s₁ (dS hΔ m₁)
        have g₂:=ix hΔ hβ' s₂ (dS hΔ m₂)
        obtain⟨s₁',m₁'⟩:=(hhalf g₁).1 ⟨s₁,m₁⟩
        obtain⟨s₂',m₂'⟩:=(hhalf g₂).1 ⟨s₂,m₂⟩
        rw[<-d5 hΔ List.mem_cons_self g₁ g₂,dr hp_rot,
         ihr_o _ _ s₁' m₁' s₂' m₂',hpm,hpm,ap,ap,
         iw hΔ List.mem_cons_self hK' hK'0 hgn (bE hK' _),
         iw hΔ List.mem_cons_self hK' hK'0 hgn (bE hK' _),
         image_subset_image_iff (eR hΔ.ax)]
      · have hβw:β∈ad (g :: L') w:=by rcases hc with ⟨_,⟨⟩⟩ | ⟨_,⟨⟩,h⟩;exact h
        have hgw:=ix hΔ hβ' sw hβw;have hgw':=ix hΔ hβ' sw' (dS hΔ mw')
        obtain⟨sw'1,mw'1⟩:=(hhalf hgw').1 ⟨sw',mw'⟩;rw[hpm,hpm] at he
        exact(d5 hΔ List.mem_cons_self hgw' hgw).1 ((dr hp_rot).2 <| ihr_p _ ((bg hΔ hgw).1 sw)
          ((eq_or_ne β g).elim (fun e=>Or.inl ⟨g,by simp[e,aj]⟩) (hsr w hgw hβw))
          _ sw'1 mw'1 (by
           simpa[lA] using congrArg (fun z=>Y g*z*Y g) he))
lemma lF{d:Nat}{Δ:List (V d)}(hΔ:O Δ){x:aN d}(hx:x∈aG Δ)
 {w₁ w₂:ae d} (hs₁:ao Δ w₁) (hm₁:x∈ah Δ w₁)
 (hs₂:ao Δ w₂) (hm₂:x∈ah Δ w₂)
 (he:aD (a9 Δ x) w₁=aD (a9 Δ x) w₂):w₁=w₂:=
 have ho:=(hO hΔ hx).2.1
 d4 hΔ (a5 Δ w₁ hΔ hs₁) (a5 Δ w₂ hΔ hs₂) <|
  Finset.Subset.antisymm ((ho w₁ w₂ hs₁ hm₁ hs₂ hm₂).2 (by simp[he,ap]))
   ((ho w₂ w₁ hs₂ hm₂ hs₁ hm₁).2 (by simp[he,ap]))
lemma kj{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 {w':ae d} (hsw':ao (Δ' ++ [g]) w') (hgw':g∈ad (g :: Δ') w') {z:aN d}
 (hz:z∈aG (g :: Δ')) (hne:z≠ .neg g) (hm:aj g z∈ah (Δ' ++ [g]) w'):
 z∈ah Δ' (aD Δ' w'):=by
 have hp:=a4 g Δ';have hsub:=sublist_append_left Δ' [g];have hsu:=fv hΔ.rotate hsub hsw'
 rcases bz.1 hz with ⟨r,hr,rfl⟩ | ⟨β,hβ,rfl⟩
 · have hr':=(List.mem_cons.1 hr).resolve_left fun e=>hne (e▸rfl)
   simp only[aj,if_neg (show r≠g from fun e=>hne (e▸rfl))] at hm
   refine(eo hΔ.tail hsu hr').2 fun δ hδ=> ?_
   have hδ':=a6 hΔ.tail w'▸hδ;have hδp:=bk hδ'
   rw[<-(bT hΔ (af hδp)).2 r hr',<-cO hΔ hp (af (ck hδp:δ∈aa (g :: Δ'))) hr]
   exact(eo hΔ.rotate hsw' (hsub.subset hr')).1 hm δ (b6 hδ' (cu hsub.subset hδp))
 · have hβ':β∈aa Δ':=by
    by_contra h;exact ki hΔ hβ h hsw' hm hgw'
   have hβg:=fP hΔ hβ'
   have hβR:ac g β∈aa (Δ' ++ [g]):=a7 hp▸aX hΔ List.mem_cons_self hβ hβg
   have hcw:=(ir hΔ.rotate hsw' hβR).1 (bY hΔ.bM (aS hβ) hβg▸hm)
   refine(ir hΔ.tail hsu hβ').2 fun c' hc'=> ?_
   have hge:=lx hΔ.rotate hsub hsw' (kd hΔ.rotate (ac g β))
    (fun c hc=>neg_nonneg.2 (hcw c hc)) hc'
   have hc's:=c4 hΔ.tail _ hc';have hgs:aB (Δ' ++ [g]) g:=az (by simp)
   rw[show ac g β=β+(-dot g β)•g by
    simp[ac,sub_eq_add_neg],
    fQ hΔ.rotate (dd hsub.subset (af hβ')) (dc _ hgs),
    iq hΔ.rotate _ (dd hsub.subset hc's) hgs,
    gj hΔ.rotate hsub hc's (af hβ'),
    eJ hΔ (dd (fun _=>mem_cons_of_mem g) hc's),
    (bT hΔ hc's).1,mul_zero,add_zero] at hge;omega
lemma lG{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {w:ae d} (hsw:ao (g :: Δ') w):
 ∃ w',ao (Δ' ++ [g]) w'/\ah (Δ' ++ [g]) w'=(ah (g :: Δ') w).image (aj g)/\
  (g∉ad (g :: Δ') w->aD Δ' w'=w):=by
 have hp:=a4 g Δ'
 by_cases hgw:g∈ad (g :: Δ') w
 · exact⟨Y g*w,(bg hΔ hgw).1 hsw,by
    ext;simp[bA hΔ hgw,image_image,dx hΔ.ax],
    (absurd hgw ·)⟩
 · have hpg: .pos g∈aG (Δ' ++ [g]):=bc.2 (aT hΔ.rotate (by simp))
   obtain⟨hKg,_,_,hKgeu,_,hKgpos⟩:=cq hΔ.rotate hpg;have hsub:=sublist_append_left Δ' [g]
   have hsame:=lB hΔ.tail hKg <| by
    rw[hKgpos g rfl];ext γ;rw[Finset.mem_filter]
    exact⟨fun hγ=>⟨cu hsub.subset hγ,(eJ hΔ (af (ck hγ:γ∈aa (g :: Δ')))).trans
      (bT hΔ (af hγ)).1⟩,
     fun⟨hγ,he0⟩=>c3 hΔ (a7 hp▸hγ) ((eJ hΔ (af (a7 hp▸hγ))).symm.trans he0)⟩
   have hce:=lz hΔ.tail hKg hsame fun u hu v hv=>
    (gj hΔ.rotate hsub (az hu) (az hv)).symm.trans
     (hKgeu u v (az ((hsame u).1 hu)) (az ((hsame v).1 hv))).symm
   obtain⟨w',hsw',hpg',hpw'⟩:=(hO hΔ.rotate hpg).1 w
    ((hce.jj hΔ.tail w).1 ((bh hΔ hgw).1 hsw))
   have hpw:=(jV hΔ.tail hce.perm w').trans hpw'
   refine⟨w',hsw',eq_of_subset_of_card_le (fun y hy=> ?_) (by
    simp[card_image_of_injective _ (fh hΔ.ax),g7 hΔ,g7 hΔ.rotate]),fun _=>hpw⟩
   rw[br hΔ hgw,dR hΔ.ax,Finset.mem_insert]
   exact or_iff_not_imp_left.2 fun hne=>hpw▸kj hΔ hsw' (aP hp.symm w'▸dS hΔ.rotate hpg')
    ((fw hΔ List.mem_cons_self).2 (fg hp.symm▸cJ hΔ.rotate w' hy))
    hne (by rwa[dx hΔ.ax])
def aV{d:Nat}(Δ:List (V d))(x y:aN d):Prop:= ∃ w,ao Δ w/\x∈ah Δ w/\y∈ah Δ w
lemma eM{d:Nat}{Δ:List (V d)}{x y:aN d}(h:aV Δ x y):
 aV Δ y x:=let ⟨w,hs,hx,hy⟩:=h;⟨w,hs,hy,hx⟩
lemma fi{d:Nat}{Δ:List (V d)}(hΔ:O Δ){x:aN d} (hx:x∈aG Δ):aV Δ x x:=
 let ⟨w,hs,hm,_⟩:=(hO hΔ hx).1 1 (i8 _ (cq hΔ hx).1)
 ⟨w,hs,hm,hm⟩
lemma eV{d:Nat}{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 {x y:aN d} (hx:x∈aG (g :: Δ')) (hy:y∈aG (g :: Δ')):
 aV (g :: Δ') x y↔aV (Δ' ++ [g]) (aj g x) (aj g y):=by
 refine⟨fun⟨w,hsw,hmx,hmy⟩=> ?_,fun⟨w',hsw',hmx',hmy'⟩=> ?_⟩
 · obtain⟨w',hsw',hcl,_⟩:=lG hΔ hsw
   exact⟨w',hsw',hcl▸mem_image_of_mem _ hmx,hcl▸mem_image_of_mem _ hmy⟩
 · by_cases hgw':g∈ad (g :: Δ') w'
   · have hsu:=fv hΔ.rotate (sublist_append_left Δ' [g]) hsw'
     have hgn:=io hΔ (a5 Δ' _ hΔ.tail hsu)
     have hm {z} (hz:z∈aG (g :: Δ')) (h:aj g z∈ah (Δ' ++ [g]) w'):
      z∈ah (g :: Δ') (aD Δ' w'):=br hΔ hgn▸Finset.mem_insert.2
      (or_iff_not_imp_left.2 fun hne=>kj hΔ hsw' hgw' hz hne h)
     exact⟨_,(bh hΔ hgn).2 hsu,hm hx hmx',hm hy hmy'⟩
   · have hgw:=fI hΔ List.mem_cons_self hgw'
     refine⟨Y g*w',(bg hΔ hgw).2 (by rwa[bL]),?_,?_⟩<;> rwa[bA hΔ hgw,bL,dR hΔ.ax]
lemma d7{d:Nat}{Δ:List (V d)}(hΔ:O Δ){r:V d}(hr:r∈Δ) {y:aN d} (_:y∈aG Δ):
 aV Δ (.neg r) y↔y= .neg r\/y∈aG (Δ.erase r):=by
 refine⟨fun⟨w,hsw,hmr,hmy⟩=> ?_,?_⟩
 · have hsw':=(fS hΔ hr w).1 ⟨hsw,hmr⟩
   exact(Finset.mem_insert.1 (jh hΔ hr hsw'▸hmy)).imp_right (cJ (hΔ.sublist erase_sublist) w ·)
 · rintro(rfl | hy')
   · exact fi hΔ (cn.2 hr)
   · obtain⟨w,hsw',hmy',_⟩:=fi (hΔ.sublist erase_sublist) hy'
     exact⟨w,((fS hΔ hr w).2 hsw').1,((fS hΔ hr w).2 hsw').2,
      jh hΔ hr hsw'▸mem_insert_of_mem hmy'⟩
lemma nJ{d:Nat}{Δ:List (V d)}(hΔ:O Δ){F:Finset (aN d)}
 (hF:F⊆aG Δ) (hpw:∀ x∈F,∀ y∈F,aV Δ x y):
 ∃ w,ao Δ w/\F⊆ah Δ w:=by
 generalize hp:(Δ.length,∑ x∈F,cB Δ x)=p
 induction p using (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf.induction generalizing Δ F with
 | h _ ih=>
 subst hp
 cases Δ with
 | nil=>exact⟨1,rfl,fun _ hx=>by simpa[aG,dY] using hF hx⟩
 | cons g L'=>
  by_cases hall:F.erase (.neg g)⊆aG L'
  · obtain⟨w,hsw',hTw⟩:=ih _ (Prod.Lex.left _ _ (Nat.lt_succ_self _)) hΔ.tail hall
     (fun x hx y hy=>by
      obtain⟨u,hsu,hmx,hmy⟩:=hpw x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy)
      have hsub:=sublist_cons_self g L';have hsu':=fv hΔ hsub hsu
      have hm {z} (hz:z∈aG L') (h:z∈ah (g :: L') u): z∈ah L' (aD L' u):=(bz.1 hz).elim
       (fun⟨r,hr,e⟩=>e▸(eo hΔ.tail hsu' hr).2 fun δ hδ=>by
        have hδ':=a6 hΔ.tail u▸hδ;rw[<-(bT hΔ (af (bk hδ'))).2 r hr]
        exact(eo hΔ hsu (mem_cons_of_mem g hr)).1 (e▸h) δ (b6 hδ' (ck (bk hδ'))))
       fun⟨β,hβ,e⟩=>e▸ke hΔ hsub hsu hβ (e▸h)
      exact⟨_,hsu',hm (hall hx) hmx,hm (hall hy) hmy⟩) rfl
    have hgw:=io hΔ (a5 L' w hΔ.tail hsw')
    exact⟨w,(bh hΔ hgw).2 hsw',fun y hy=>br hΔ hgw▸
     (eq_or_ne y (.neg g)).elim (· ▸Finset.mem_insert_self _ _)
      fun e=>mem_insert_of_mem (hTw (mem_erase.2 ⟨e,hy⟩))⟩
  · have hng: .neg g∉F:=fun hg=>hall fun y hy=>by
     simpa using ((d7 hΔ List.mem_cons_self (hF (Finset.mem_of_mem_erase hy))).1
      (hpw _ hg y (Finset.mem_of_mem_erase hy))).resolve_left (mem_erase.1 hy).1
    obtain⟨x₀,hx₀e,hx₀n⟩:=not_subset.1 hall;have hx₀:=Finset.mem_of_mem_erase hx₀e
    obtain⟨α₀,hα₀,rfl⟩:=(bz.1 (hF hx₀)).resolve_left fun⟨r,hr,e⟩=>
     (List.mem_cons.1 hr).elim (fun eg=>hng (eg▸e▸hx₀)) fun hr'=>hx₀n (e▸cn.2 hr')
    have hlt:∑ z∈F.image (aj g),cB (L' ++ [g]) z<∑ x∈F,cB (g :: L') x:=by
     rw[sum_image fun _ _ _ _ h=>fh hΔ.ax h]
     refine sum_lt_sum (fun x hx=> ?_) ⟨_,hx₀,er hΔ hα₀⟩
     rcases bz.1 (hF hx) with ⟨r,hr,rfl⟩ | ⟨β,hβ,rfl⟩
     · have h0:cB (L' ++ [g]) (.neg r)=0:=by
        rw[cB,dif_pos ⟨hΔ.rotate,cn.2 ((a4 g L').subset hr)⟩,Nat.find_eq_zero];exact⟨r,rfl⟩
       simp[aj,show r≠g from fun e=>hng (e▸hx),h0]
     · exact(er hΔ hβ).le
    obtain⟨w',hsw',hS'⟩:=ih _ (by
     rw[show (L' ++ [g]).length=(g :: L').length by simp];exact Prod.Lex.right _ hlt)
     hΔ.rotate (fun _ hz=>by
      obtain⟨x,hx,rfl⟩:=mem_image.1 hz
      exact gl hΔ (hF hx))
     (fun _ ha _ hb=>by
      obtain⟨x,hx,rfl⟩:=mem_image.1 ha;obtain⟨y,hy,rfl⟩:=mem_image.1 hb
      exact(eV hΔ (hF hx) (hF hy)).1 (hpw x hx y hy)) rfl
    have hgw:=fI hΔ List.mem_cons_self (ki hΔ hα₀
     (mt bc.2 hx₀n) hsw' (hS' (mem_image_of_mem _ hx₀)))
    exact⟨Y g*w',(bg hΔ hgw).2 (by rwa[bL]),fun x hx=>by
     rw[bA hΔ hgw,bL,dR hΔ.ax]
     exact hS' (mem_image_of_mem _ hx)⟩
def cP{d:Nat}(Δ:List (V d))(x:aN d):Finset (aN d):=((aG Δ).erase x).filter (aV Δ x)
lemma cQ{d:Nat}{Δ:List (V d)}(hΔ:O Δ){x y:aN d}: y∈cP Δ x↔y≠x/\aV Δ x y:=by
 simp only[cP,Finset.mem_filter,mem_erase]
 exact⟨fun⟨⟨e,_⟩,c⟩=>⟨e,c⟩,fun⟨e,w,s,hx,hy⟩=>
  ⟨⟨e,cJ hΔ w hy⟩,w,s,hx,hy⟩⟩
def fy(b:Bool):Nat->List (V d)->aN d->aN d->aN d
 | 0,_,_,y | _+1,_,.neg _,y | _+1,[],.pos _,y=>y
 | n+1,g :: Δ',.pos β,y=>
  if O (g :: Δ')/\β∈aa (g :: Δ') then
   if β∈aa Δ' then
    if y= .neg g then .neg g
    else aj g (fy b n (Δ' ++ [g]) (aj g (.pos β)) (aj g y))
   else if b then aj g (fy b n (Δ' ++ [g]) (aj g (.pos β)) (c5 (ac g) y))
   else c5 (ac g) (fy b n (Δ' ++ [g]) (aj g (.pos β)) (aj g y))
  else y
def et(b:Bool)(Δ:List (V d))(x y:aN d):aN d:=fy b (cB Δ x+1) Δ x y
def bu{d:Nat}(Δ:List (V d))(x y:aN d):aN d:=et false Δ x y
lemma lH(b:Bool)(k₁:Nat):∀ k₂ (Δ:List (V d)) x y,
 cB Δ x< k₁->cB Δ x< k₂->fy b k₁ Δ x y=fy b k₂ Δ x y:=by
 induction k₁ with
 | zero=>omega
 | succ k₁ ih=>
  rintro(_ | k₂) (_ | ⟨_,_⟩) (_ | _) _ h₁ h₂<;>try (first | rfl | omega)
  dsimp only[fy];split_ifs with h h1 h2
  all_goals try rfl
  all_goals have:=er h.1 h.2;exact congrArg _ (ih k₂ _ _ _ (by omega) (by omega))
lemma ev(b:Bool){g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {β:V d} (hβ':β∈aa Δ') (y:aN d):
 et b (g :: Δ') (.pos β) y=if y= .neg g then .neg g
  else aj g (et b (Δ' ++ [g]) (aj g (.pos β)) (aj g y)):=by
 dsimp only[et,fy];rw[if_pos ⟨hΔ,ck hβ'⟩,if_pos hβ'];split_ifs;· rfl
 · exact congrArg _ (lH b _ _ _ _ _ (er hΔ (ck hβ')) (Nat.lt_succ_self _))
lemma fV(b:Bool){g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 {β:V d} (hβ:β∈aa (g :: Δ')) (hβ':β∉aa Δ') (y:aN d):
 et b (g :: Δ') (.pos β) y= if b then aj g (et b (Δ' ++ [g]) (aj g (.pos β)) (c5 (ac g) y))
  else c5 (ac g) (et b (Δ' ++ [g]) (aj g (.pos β)) (aj g y)):=by
 dsimp only[et,fy];rw[if_pos ⟨hΔ,hβ⟩,if_neg hβ']
 have hc:=fun z=>lH b _ _ _ _ z (er hΔ hβ) (Nat.lt_succ_self _)
 cases b<;>simp[hc]
lemma lI{d:Nat}{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ')) {β:V d} (hβ':β∈aa Δ') (y:aN d):
 bu (g :: Δ') (.pos β) y=if y= .neg g then .neg g
  else aj g (bu (Δ' ++ [g]) (aj g (.pos β)) (aj g y)):=
 ev false hΔ hβ' y
lemma lJ{d:Nat}{g:V d}{Δ':List (V d)}(hΔ:O (g :: Δ'))
 {β:V d} (hβ:β∈aa (g :: Δ')) (hβ':β∉aa Δ') (y:aN d):
 bu (g :: Δ') (.pos β) y= c5 (ac g) (bu (Δ' ++ [g]) (aj g (.pos β)) (aj g y)):=
 fV false hΔ hβ hβ' y
lemma kk{d:Nat}{Δ K:List (V d)}(hK:O K)(hsub:∀ x∈K,x∈Δ)
 {w:ae d} (hw:w∈ar K) {v:V d} (hv:aB Δ v):aB Δ (w.1 v):=by
 obtain⟨L,hL,he⟩:=ig hw;rw[<-he];clear he hw
 induction L with
 | nil=>exact hv
 | cons r L ih=>
  have hr:=hL r List.mem_cons_self;change aB Δ ((Y r).1 (((L.map Y).prod).1 v));rw[b5 (hK.aF hr)]
  exact eI (hsub r hr) (ih fun x hx=>hL x (List.mem_cons_of_mem r hx))
lemma nK{d:Nat}{Δ K:List (V d)}(hΔ:O Δ)(hK:O K)
 (hsub:∀ x∈K,x∈Δ) {g:V d} (hg:g∈Δ) (hgn:g∉K)
 {w:ae d} (hw:w∈ar K) {v:V d} (hv:aB Δ v):
 ag Δ (w.1 v) g=ag Δ v g:=by
 obtain⟨L,hL,he⟩:=ig hw;rw[<-he];clear he hw
 induction L with
 | nil=>rfl
 | cons r L ih=>
  have hr:=hL r List.mem_cons_self
  have hL':∀ x∈L,x∈K:=fun x hx=>hL x (List.mem_cons_of_mem r hx)
  have hmem:(L.map Y).prod∈ar K:=Subgroup.list_prod_mem _ fun _ h=>by
    obtain⟨x,hx,rfl⟩:=List.mem_map.1 h;exact cI (hL' x hx)
  change ag Δ ((Y r).1 (((L.map Y).prod).1 v)) g=ag Δ v g
  rw[b5 (hK.aF hr),il hΔ (hsub r hr) (kk hK hsub hmem hv) hg,
   if_neg (fun e:g=r=>hgn (e.symm▸hr)),sub_zero,ih hL']
lemma jl{d:Nat}{Δ:List (V d)}(hΔ:O Δ){x:aN d} (hx:x∈aG Δ):
 (∀ γ∈aa (a9 Δ x),aV Δ x (.pos γ)->bu Δ x (.pos γ)= .pos γ)/\
 (∀ r∈Δ,x≠ .neg r->aV Δ x (.neg r)->
  ∀ h∈a9 Δ x,0< ag Δ h r->bu Δ x (.neg r)= .neg h):=by
 generalize hn:cB Δ x=n
 induction n using Nat.strong_induction_on generalizing Δ x with | h n ihn=>
 subst hn;rcases bz.1 hx with ⟨_,_,rfl⟩ | ⟨β,hβ,rfl⟩
 · refine⟨fun _ _ _=>rfl,fun r hr _ _ h hh hpos=> ?_⟩
   rw[ci hΔ (erase_sublist.subset (it Δ _▸hh)) hr] at hpos
   split_ifs at hpos with e<;>[exact congrArg aN.neg e;omega]
 · cases Δ with
   | nil=>simp[dY] at hβ
   | cons g L'=>
    have hp:=a4 g L';have hsig:=gl hΔ hx
    obtain⟨ihA,ihB⟩:=ihn _ (er hΔ hβ) hΔ.rotate hsig rfl
    set Kr:=a9 (L' ++ [g]) (aj g (.pos β))
    have hrot {y} (hy:y∈aG (g :: L')) (hc:aV (g :: L') (.pos β) y):=(eV hΔ hx hy).1 hc
    by_cases hβ':β∈aa L'
    · set Ks:=a9 L' (.pos β)
      have hKsub:=(cq hΔ.tail (bc.2 hβ')).2.2.1;have hK:O (g :: Ks):=es hΔ hβ'▸(cq hΔ hx).1
      have hpK:(g :: Ks).Perm Kr:=(a4 g Ks).trans (iu hΔ hβ').perm
      have hsn (q):aj g (.pos β)≠ .neg q:=by simp[bY hΔ.bM (aS hβ) (fP hΔ hβ')]
      refine⟨fun γ hγ hc=> ?_,fun r hr _ hc h hh hpos=> ?_⟩
      · rw[es hΔ hβ'] at hγ
        have hγL:=dT (es hΔ hβ'▸(cq hΔ hx).2.2.1) hγ;have hcr:=hrot (bc.2 hγL) hc
        rw[bu,ev false hΔ hβ',if_neg (by simp),<-bu]
        by_cases e:γ=g
        · rw[e] at hcr ⊢
          have hsg:aj g (.pos g)= .neg g:=by simp[aj]
          rw[hsg,ihB g (by simp) (hsn g) (hsg▸hcr) g (hpK.subset List.mem_cons_self)
           (by rw[dQ hΔ.rotate (by simp)];omega)];simp[aj]
        · have hsp:=bY hΔ.bM (aS hγL) e
          rw[hsp,ihA _ (a7 hpK▸aX hK List.mem_cons_self hγ e) (hsp▸hcr),
           bY hΔ.bM (aS (aX hΔ List.mem_cons_self hγL e))
            (fH hΔ List.mem_cons_self hγL),aM hΔ.ax]
      · rw[es hΔ hβ'] at hh;rw[bu,ev false hΔ hβ',<-bu]
        rcases List.mem_cons.1 hr with rfl | hr'
        · exact(List.mem_cons.1 hh).elim (fun e=>by simp[e]) fun hh'=>by
           linarith[(bT hΔ (af (hKsub h hh'))).1]
        · have hrg:r≠g:=fun e=>hΔ.a8 (e▸hr')
          have hhg:h≠g:=fun e=>by simp[e,ci hΔ List.mem_cons_self hr,hrg] at hpos
          have hh':=(List.mem_cons.1 hh).resolve_left hhg
          have hsr:aj g (.neg r)= .neg r:=by simp[aj,hrg]
          rw[if_neg (by simp[hrg]),hsr,ihB r (hp.subset hr) (hsn r)
           (hsr▸hrot (cn.2 hr) hc) h (hpK.subset (mem_cons_of_mem g hh'))
           (by rwa[cO hΔ hp (af (ck (hKsub h hh'):h∈aa (g :: L'))) hr])]
          simp[aj,hhg]
    · obtain⟨hKr,_,hKrsub,_⟩:=cq hΔ.rotate hsig
      have hKr0:=fun h hh=>a7 hp▸hKrsub h hh
      have hgn:=kh hΔ hβ hβ';refine⟨fun γ hγ hc=> ?_,fun r hr _ hc h hh hpos=> ?_⟩
      · obtain⟨γ₀,hγ₀,rfl⟩:=mem_image.1 (g9 hΔ List.mem_cons_self hKr hKr0 hgn▸
         gs hΔ hβ hβ'▸hγ)
        have hγ₀L:=dT hKr0 hγ₀
        have hγL:=aX hΔ List.mem_cons_self hγ₀L fun e=>hgn (e▸hγ₀)
        have hs0:aj g (.pos (ac g γ₀))= .pos γ₀:=by
         rw[bY hΔ.bM (aS hγL) (fH hΔ List.mem_cons_self hγ₀L),aM hΔ.ax]
        rw[bu,fV false hΔ hβ hβ',if_neg (by simp),<-bu,hs0,
         ihA γ₀ hγ₀ (hs0▸hrot (bc.2 hγL) hc)];rfl
      · have hrg:r≠g:=fun e=>hβ' <| bc.1 <| by
         simpa using ((d7 hΔ List.mem_cons_self hx).1 (eM (e▸hc))).resolve_left (by simp)
        obtain⟨h₀,hh₀,rfl⟩:=List.mem_map.1 (gs hΔ hβ hβ'▸hh)
        have hh₀s:=af (hKr0 h₀ hh₀)
        rw[il hΔ List.mem_cons_self hh₀s hr,if_neg hrg,sub_zero,<-cO hΔ hp hh₀s hr] at hpos
        have hsr:aj g (.neg r)= .neg r:=by simp[aj,hrg]
        rw[bu,fV false hΔ hβ hβ',if_neg (by simp),<-bu,hsr,ihB r (hp.subset hr) (by
          by_cases e:β=g
          · simp[aj,e,Ne.symm hrg]
          · simp[bY hΔ.bM (aS hβ) e])
          (hsr▸hrot (cn.2 hr) hc) h₀ hh₀ hpos];rfl
lemma kl{d:Nat}{Δ:List (V d)}(hΔ:O Δ){x:aN d} (hx:x∈aG Δ):
 ∃ e:{y // y∈cP Δ x}≃{z // z∈aG (a9 Δ x)},
  (∀ w,ao Δ w->x∈ah Δ w->∀ y (hy:y∈cP Δ x),
   y∈ah Δ w↔(e ⟨y,hy⟩).1∈ah (a9 Δ x) (aD (a9 Δ x) w))/\
  (∀ y₁ y₂:{y // y∈cP Δ x},aV Δ y₁.1 y₂.1↔aV (a9 Δ x) (e y₁).1 (e y₂).1)/\
  (∀ y:{y // y∈cP Δ x},(e y).1=bu Δ x y.1):=by
 obtain⟨h1,h2,h3⟩: (∀ y∈cP Δ x,bu Δ x y∈aG (a9 Δ x)/\et true Δ x (bu Δ x y)=y)/\
  (∀ z∈aG (a9 Δ x),et true Δ x z∈cP Δ x/\bu Δ x (et true Δ x z)=z)/\
  (∀ w,ao Δ w->x∈ah Δ w->∀ y∈cP Δ x,
   y∈ah Δ w↔bu Δ x y∈ah (a9 Δ x) (aD (a9 Δ x) w)):=by
  generalize hn:cB Δ x=n
  induction n using Nat.strong_induction_on generalizing Δ x with | h n ihn=>
  subst hn;rcases bz.1 hx with ⟨r,hr,rfl⟩ | ⟨β,hβ,rfl⟩
  · have hLr:=hΔ.sublist (erase_sublist (a:=r));rw[it]
    refine⟨fun y hy=> ?_,fun z hz=>⟨(cQ hΔ).2
     ⟨fun e=>(nodup_cons.1 (hΔ.nodup.perm (perm_cons_erase hr))).1
      (cn.1 (e▸hz)),(d7 hΔ hr <| (bz.1 hz).elim
       (fun⟨_,hq,e⟩=>e▸cn.2 (erase_sublist.subset hq))
       fun⟨_,hγ,e⟩=>e▸bc.2 (cu erase_sublist.subset hγ)).2 (Or.inr hz)⟩,rfl⟩,
     fun w hsw hmx y hy=> ?_⟩
    · obtain⟨hne,hc⟩:=(cQ hΔ).1 hy;have ⟨w,_,_,hw⟩:=hc
      exact⟨((d7 hΔ hr (cJ hΔ w hw)).1 hc).resolve_left hne,rfl⟩
    · have hsw':=(fS hΔ hr w).1 ⟨hsw,hmx⟩
      change y∈ah Δ w↔y∈_
      rw[fK hLr (a5 _ w hLr hsw'),jh hΔ hr hsw',Finset.mem_insert,or_iff_right ((cQ hΔ).1 hy).1]
  · cases Δ with
    | nil=>simp[dY] at hβ
    | cons g L'=>
     have hp:=a4 g L';have hsig:=gl hΔ hx
     obtain⟨ih1,ih2,ih3⟩:=ihn _ (er hΔ hβ) hΔ.rotate hsig rfl
     have hlk (y):y∈cP (g :: L') (.pos β)↔aj g y∈cP (L' ++ [g]) (aj g (.pos β)):=by
      simp only[cQ hΔ,cQ hΔ.rotate,(fh hΔ.ax).ne_iff]
      exact and_congr_right fun _=>
       ⟨fun hc=>let ⟨w,_,_,hw⟩:=hc
        (eV hΔ hx (cJ hΔ w hw)).1 hc,
        fun hc=>let ⟨w,_,_,hw⟩:=hc
         (eV hΔ hx ((fw hΔ List.mem_cons_self).1 (fg hp.symm▸cJ hΔ.rotate w hw))).2 hc⟩
     set Kr:=a9 (L' ++ [g]) (aj g (.pos β))
     by_cases hβ':β∈aa L'
     · rw[es hΔ hβ'];set Ks:=a9 L' (.pos β)
       obtain⟨hKs,_,hKssub,_⟩:=cq hΔ.tail (bc.2 hβ')
       obtain⟨hK,_,hKsub,_⟩:=cq hΔ hx;rw[es hΔ hβ'] at hK hKsub
       have hce:=iu hΔ hβ';have hpK:=(a4 g Ks).trans hce.perm;have hKr:=(cq hΔ.rotate hsig).1
       have hng: .neg g∈cP (g :: L') (.pos β):=(cQ hΔ).2 ⟨by
         simp,eM ((d7 hΔ List.mem_cons_self hx).2
         (Or.inr (by simpa using bc.2 hβ')))⟩
       have hpg: .pos g∈cP (L' ++ [g]) (aj g (.pos β)):=by simpa[aj] using (hlk (.neg g)).1 hng
       have hφg:bu (L' ++ [g]) (aj g (.pos β)) (.pos g)= .pos g:=
        (jl hΔ.rotate hsig).1 g (aT hKr (hpK.subset List.mem_cons_self)) ((cQ hΔ.rotate).1 hpg).2
       have hψg:et true (L' ++ [g]) (aj g (.pos β)) (.pos g)= .pos g:=by
        have:=(ih1 _ hpg).2;rwa[hφg] at this
       have hinv {f₁ f₂:aN d->aN d} (hg₂:f₂ (.pos g)= .pos g) {a}
        (ha:a≠ .neg g) (hba:f₂ (f₁ (aj g a))=aj g a):
        aj g (f₁ (aj g a))≠ .neg g:=fun e=>ha <| fh hΔ.ax <| by
        have hf:f₁ (aj g a)= .pos g:=by
         have:=congrArg (aj g) e;rw[dx hΔ.ax] at this;simpa[aj] using this
        rw[<-hba,hf,hg₂];simp[aj]
       have h1 (y) (hy:y∈cP (g :: L') (.pos β)): bu (g :: L') (.pos β) y∈aG (g :: Ks)/\
         et true (g :: L') (.pos β) (bu (g :: L') (.pos β) y)=y:=by
        rw[bu,ev false hΔ hβ',<-bu];split_ifs with e
        · simp[e,cn,ev true hΔ hβ']
        · obtain⟨hz,hzy⟩:=ih1 _ ((hlk y).1 hy)
          exact⟨(fw hK List.mem_cons_self).2 (fg hpK.symm▸hz),by
           rw[ev true hΔ hβ',if_neg (hinv hψg e hzy),dx hΔ.ax,hzy,dx hΔ.ax]⟩
       refine⟨h1,fun z hz=> ?_,fun w hsw hmx y hy=> ?_⟩
       · rw[ev true hΔ hβ'];split_ifs with e
         · simp[e,hng,bu,ev false hΔ hβ']
         · obtain⟨hy,hyz⟩:=ih2 _ (fg hpK▸(fw hK List.mem_cons_self).2 hz)
           exact⟨(hlk _).2 (by rwa[dx hΔ.ax]),by
            rw[bu,ev false hΔ hβ',if_neg (hinv hφg e hyz),<-bu,dx hΔ.ax,hyz,dx hΔ.ax]⟩
       · by_cases hgw:g∈ad (g :: L') w
         · have hgu:g∈ad (g :: Ks) (aD (g :: Ks) w):=(a6 hK w).symm▸b6 hgw hK.cN
           rw[bu,ev false hΔ hβ',<-bu];split_ifs with e
           · subst e;exact iff_of_false (kb hΔ hsw List.mem_cons_self hgw)
              (kb hK (es hΔ hβ'▸fU hΔ hx hsw) List.mem_cons_self hgu)
           · rw[bA hΔ hgw,bA hK hgu,<-hC hΔ hK hKsub hgw,hce.kf hK.rotate,
              jV hK.rotate hce.perm,dR hΔ.ax,
              dR hΔ.ax,dx hΔ.ax]
             exact ih3 _ ((bg hΔ hgw).1 hsw) ((dR hΔ.ax).1 (bA hΔ hgw▸hmx)) _ ((hlk y).1 hy)
         · have hgu:g∉ad (g :: Ks) (aD (g :: Ks) w):=fun hm=>hgw (b6 (a6 hK w▸hm) hΔ.cN)
           by_cases hyg:y= .neg g
           · subst hyg;rw[bu,ev false hΔ hβ',if_pos rfl,br hΔ hgw,br hK hgu];simp
           · obtain⟨w',hsw',hclw',hpw'⟩:=lG hΔ hsw
             have hmx':aj g (.pos β)∈ah (L' ++ [g]) w':=hclw'▸mem_image_of_mem _ hmx
             set u':=aD Kr w';have hsu':=(hce.symm.jj hKr u').1 (fU hΔ.rotate hsig hsw')
             have hgu':g∈ad (g :: Ks) u':=aP (a4 g Ks).symm u'▸dS hK.rotate (by
               rw[hce.kf hK.rotate u',<-hφg]
               exact(ih3 w' hsw' hmx' _ hpg).1 (hclw'▸mem_image.2 ⟨.neg g,
                br hΔ hgw▸Finset.mem_insert_self _ _,by simp[aj]⟩))
             have hpu':aD Ks u'=aD Ks w:=d4 hKs (bE hKs u') (bE hKs w) <| by
               ext δ;have e1:=Finset.ext_iff.1 (a6 hKr w') δ
               have e2:=Finset.ext_iff.1 (hpw' hgw▸a6 hΔ.tail w') δ
               rw[a6 hKs,a6 hKs];simp only[aw] at e1 e2 ⊢
               exact and_congr_right fun hδ=>by
                have h1:δ∈aa (a9 (L' ++ [g]) (aj g (.pos β))):=a7 hpK▸ck hδ
                simp only[h1,dT hKssub hδ,true_and] at e1 e2;exact e1.trans e2.symm
             let E:=(ah L' w).erase (.pos β)
             have hlkE {q} (hq:q∈E):q∈cP (g :: L') (.pos β):=(cQ hΔ).2
              ⟨(mem_erase.1 hq).1,w,hsw,hmx,
               br hΔ hgw▸mem_insert_of_mem (Finset.mem_of_mem_erase hq)⟩
             have hneG {q} (hq:q∈cP (g :: L') (.pos β)) (e:q≠ .neg g):
              bu (g :: L') (.pos β) q≠ .neg g:=fun h=>
              e (by rw[<-(h1 q hq).2,h,ev true hΔ hβ',if_pos rfl])
             have hfwd (q) (hq:q∈E):bu (g :: L') (.pos β) q∈ah Ks (aD Ks w):=by
              have hqg:q≠ .neg g:=fun e=>hΔ.a8 (cn.1
               (cJ hΔ.tail w (e▸Finset.mem_of_mem_erase hq)))
              refine hpu'▸kj hK hsu' hgu' (h1 q (hlkE hq)).1 (hneG (hlkE hq) hqg) ?_
              rw[bu,ev false hΔ hβ',if_neg hqg,<-bu,dx hΔ.ax,hce.kf hK.rotate u']
              exact(ih3 w' hsw' hmx' _ ((hlk q).1 (hlkE hq))).1 (hclw'▸mem_image_of_mem _
               (br hΔ hgw▸mem_insert_of_mem (Finset.mem_of_mem_erase hq)))
             have himg:E.image (bu (g :: L') (.pos β))=ah Ks (aD Ks w):=
              eq_of_subset_of_card_le (image_subset_iff.2 hfwd) <| by
               rw[card_image_of_injOn fun a ha b hb he=>by
                rw[<-(h1 a (hlkE ha)).2,he,(h1 b (hlkE hb)).2],
                card_erase_of_mem ((Finset.mem_insert.1 (br hΔ hgw▸hmx)).resolve_left (by simp)),
                g7 hΔ.tail,g7 hKs]
               have:=(cq hΔ.tail (bc.2 hβ')).2.1;omega
             rw[br hΔ hgw,Finset.mem_insert,or_iff_right hyg,
              br hK hgu,Finset.mem_insert,or_iff_right (hneG hy hyg),
              gw hΔ hK hKssub ((bh hΔ hgw).1 hsw)]
             exact⟨fun hyw=>hfwd y (mem_erase.2 ⟨((cQ hΔ).1 hy).1,hyw⟩),fun hz=>by
              obtain⟨q,hq,heq⟩:=mem_image.1 (himg▸hz)
              exact Finset.mem_of_mem_erase ((by rw[<-(h1 q (hlkE hq)).2,heq,(h1 y hy).2]:q=y)▸hq)⟩
     · rw[gs hΔ hβ hβ']
       obtain⟨hKr,_,hKrsub,_⟩:=cq hΔ.rotate hsig;have hKr0:=fun h hh=>a7 hp▸hKrsub h hh
       have hgn:=kh hΔ hβ hβ'
       have hmi:Function.Involutive (c5 (ac g)):=fun z=>by cases z<;>simp[c5,aM hΔ.ax]
       have hmap (z):c5 (ac g) z∈aG (Kr.map (ac g))↔z∈aG Kr:=by
        cases z with
        | neg=>simp[c5,cn,(eR hΔ.ax).eq_iff]
        | pos=>rw[c5,bc,bc,g9 hΔ List.mem_cons_self hKr hKr0 hgn,(eR hΔ.ax).mem_finset_image]
       refine⟨fun y hy=> ?_,fun z hz=> ?_,fun w hsw hmx y hy=> ?_⟩
       · obtain⟨hz,hzy⟩:=ih1 _ ((hlk y).1 hy)
         rw[bu,fV false hΔ hβ hβ',if_neg (by simp),<-bu]
         exact⟨(hmap _).2 hz,by rw[fV true hΔ hβ hβ',if_pos rfl,hmi,hzy,dx hΔ.ax]⟩
       · obtain⟨hy,hyz⟩:=ih2 _ ((hmap _).1 (by rwa[hmi]))
         rw[fV true hΔ hβ hβ',if_pos rfl]
         exact⟨(hlk _).2 (by rwa[dx hΔ.ax]),by
          rw[bu,fV false hΔ hβ hβ',if_neg (by simp),<-bu,dx hΔ.ax,hyz,hmi]⟩
       · have hgw:=ix hΔ hβ' hsw (dS hΔ hmx)
         have hsw':=(bg hΔ hgw).1 hsw
         rw[bu,fV false hΔ hβ hβ',if_neg (by simp),<-bu,lC hΔ List.mem_cons_self hKr hKr0 hgn,
          (lD hΔ List.mem_cons_self hKr hKr0 hgn (fU hΔ.rotate hsig hsw')).2,
          bA hΔ hgw,dR hΔ.ax,
          ih3 _ hsw' ((dR hΔ.ax).1 (bA hΔ hgw▸hmx)) _
           ((hlk y).1 hy),hmi.injective.mem_finset_image]
 refine⟨⟨fun y=>⟨_,(h1 y.1 y.2).1⟩,fun z=>⟨_,(h2 z.1 z.2).1⟩,
  fun y=>Subtype.ext (h1 y.1 y.2).2,fun z=>Subtype.ext (h2 z.1 z.2).2⟩,
  fun w s mx y hy=>h3 w s mx y hy,
  fun y₁ y₂=>⟨fun hc=> ?_,fun⟨u,hsu,m₁,m₂⟩=>by
   obtain⟨w,s,mx,pw⟩:=(hO hΔ hx).1 u hsu
   exact⟨w,s,(h3 w s mx y₁.1 y₁.2).2 (pw.symm▸m₁),
    (h3 w s mx y₂.1 y₂.2).2 (pw.symm▸m₂)⟩⟩,fun _=>rfl⟩
 have hap (y:{y // y∈cP Δ x}):y.1∈aG Δ:=Finset.mem_of_mem_erase (Finset.mem_filter.1 y.2).1
 obtain⟨w,s,hFw⟩:=nJ hΔ (F:={x,y₁.1,y₂.1})
  (by simp[insert_subset_iff,hx,hap y₁,hap y₂]) fun a ha b hb=>by
   have c₁:=((cQ hΔ).1 y₁.2).2;have c₂:=((cQ hΔ).1 y₂.2).2
   simp only[Finset.mem_insert,Finset.mem_singleton] at ha hb
   rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl
   exacts[fi hΔ hx,c₁,c₂,eM c₁,fi hΔ (hap y₁),hc,eM c₂,eM hc,fi hΔ (hap y₂)]
 exact⟨_,fU hΔ hx s,(h3 w s (hFw (by simp)) y₁.1 y₁.2).1 (hFw (by simp)),
  (h3 w s (hFw (by simp)) y₂.1 y₂.2).1 (hFw (by simp))⟩
end
section
open Finset aN
section
variable {d:Nat}
lemma gy{A:Type*}(u:V d)(s:Finset A)(f:A->V d): dot u (∑ a∈s,f a)=∑ a∈s,dot u (f a):=by
 rw[aL,ee];exact sum_congr rfl fun _ _=>aL _ _
lemma fj{D:List (V d)}(hD:O D){g:V d}(hg:g∈D) (w:ae d) (h:g∉ad D w):g∈ad D (Y g*w):=by
 rw[dq hD hg w h];exact mem_insert_self _ _
lemma km{D:List (V d)}(hD:O D){g u:V d}(hg:g∈D) (hu:u∈aa D):ac g u≠g:=fun e=>by
 have hgd:=hD.aF hg;have:u= -g:=by rw[<-aM hgd u,e,bI hgd]
 exact be (hD.1 g hg) (this▸(aH.1 hu).1)
lemma lK{D:List (V d)}(hD:O D){g:V d}(hg:g∈D) (w:ae d) (h:g∈ad D w):g∉ad D (Y g*w):=by
 rw[dD hD hg w h];rintro hm;obtain⟨z,hz,e⟩:=mem_image.1 hm
 exact km hD hg (aw.1 (mem_of_mem_erase hz)).1 e
lemma fW{g:V d}{L:List (V d)}(hL:O (g :: L)):
 ag (g :: L) g g=1:=by simpa using ci hL (.head _) (.head _)
lemma gz{g:V d}{L:List (V d)}(hL:O (g :: L)): g∉aa L:=fun h=>by linarith[(bT hL (af h)).1,fW hL]
lemma ao.c6{D:List (V d)}{w:ae d}(h:ao D w)(hD:O D):w∈ar D:=a5 D w hD h
lemma fz(g:V d)(x:ae d):Y g*(Y g*x)=x:=by rw[<-mul_assoc,dn,one_mul]
lemma eW{g:V d}{L:List (V d)}(hL:O (g :: L)){w:ae d} (hw:w∈ar L):ad (g :: L) w=ad L w:=
 ef hL hL.tail (fun _=> .tail _) hw
lemma eX{g:V d}{L:List (V d)}(hL:O (g :: L)){w:ae d} (hw:w∈ar L):g∉ad (g :: L) w:=fun h=>
 gz hL (aw.1 (eW hL hw▸h)).1
lemma kn{g:V d}{L:List (V d)}(hL:O (g :: L)){w:ae d}
 (hw:w∈ar L):w.1 g∈aa (g :: L)/\ag (g :: L) (w.1 g) g=1:=by
 have hz:ag (g :: L) (w.1 g) g=1:=by
  rw[nK hL hL.tail (fun _=> .tail _) (.head _) hL.a8 hw (az (.head _)),fW hL]
 refine⟨(dB hL (dZ (fun _=> .tail _) hw) (aT hL (.head _))).resolve_right fun hn=> ?_,hz⟩
 linarith[bn hL hn (.head _),gX hL (kk hL.tail (fun _=> .tail _) hw (az (.head _))) (.head _)]
lemma nL{u:Type*}[DecidableEq u]{a:u}{l:List u}(h:l.Nodup): a∉l.erase a:=fun m=>
 (List.nodup_cons.1 ((List.perm_cons_erase (List.erase_sublist.subset m)).nodup_iff.1 h)).1 m
lemma ko{g:V d}{L:List (V d)}(hL:O (g :: L)){u:ae d}
 (hsu:ao L u):ao (L ++ [g]) u/\ah (L ++ [g]) u=insert (neg g) (ah L u):=by
 have her:(L ++ [g]).erase g=L:=by simp[List.erase_append_right _ hL.a8]
 have hgm:g∈L ++ [g]:=by simp
 exact⟨((fS hL.rotate hgm u).2 (her.symm▸hsu)).1,
  by simpa[her] using jh hL.rotate hgm (her.symm▸hsu)⟩
lemma kp{D:List (V d)}{u v:V d}(hu:u∈aa D)(hv:v∈aa D): -1<= dot u v:=by
 have d2 {x} (h:x∈aa D):=(bv.1 (aH.1 h).1).1
 by_cases he:u=v;· rw[he,d2 hv];omega
 rcases gc (d2 hu) (d2 hv) he (fun h=>be (aH.1 hv).1 (h▸(aH.1 hu).1)) with h | h | h<;>omega
lemma kq{g:V d}{L:List (V d)}(hL:O (g :: L)){u:V d} (hu:u∈aa L):dot g u<=0:=by
 rw[cw hL.tail (af hu),gy];refine sum_nonpos fun r hr=> ?_;have m:=List.mem_toFinset.1 hr;rw[cY]
 exact mul_nonpos_of_nonneg_of_nonpos (bn hL.tail hu m)
  (hL.fa (.head _) (.tail _ m) fun e=>hL.a8 (e▸m))
lemma kr{K:List (V d)}(hK:O K){v c:V d}(h0:∀ x∈K,dot v x=0) (hv:c∈aa K):dot v c=0:=by
 rw[cw hK (af hv),gy];exact sum_eq_zero fun x hx=>by rw[cY,h0 _ (List.mem_toFinset.1 hx),mul_zero]
lemma lL{v x y:V d}{S:Finset (V d)}(hx:x∈S)(hy:y∈S)(hxy:x≠y)
 (h1:dot v x= -1) (h2:dot v y= -1) (h0:∀ u∈(S.erase x).erase y,dot v u<=0):
 dot v (∑ u∈S,u)<= -2:=by
 rw[gy,<-add_sum_erase _ _ hx,<-add_sum_erase _ _ (mem_erase.2 ⟨hxy.symm,hy⟩),h1,h2]
 linarith[sum_nonpos h0]
lemma lM{g:V d}{L:List (V d)}(hL:O (g :: L)){v:V d}
 (hv:aB (g :: L) v):ag (g :: L) (ac g v) g=ag (g :: L) v g-dot g v:=by
 have hg:=az (Δ:=g :: L) (.head _)
 rw[ac,fN hL hv (dc _ hg) (.head _),eT hL _ hg (.head _),fW hL,mul_one]
lemma lN{g:V d}{L:List (V d)}(hL:O (g :: L)){u:V d} (hu:u∈aa L) (hd:dot g u= -1):
 aj g (pos u)=pos (g+u)/\aj g (pos (g+u))=pos u:=by
 have hg0:=aT hL (.head _);have hu0:u∈aa (g :: L):=cu (fun _=> .tail g) hu
 have hgb:=dG hg0 hu0 hd
 exact⟨by
  rw[bY (hL.1 g (.head _)) (aH.1 hu).1 fun e=>gz hL (e▸hu)];simp[ac,hd,add_comm],
  by
   rw[bY (hL.1 g (.head _)) (aH.1 hgb).1
   (gk hL (.head _) hg0 hu0).symm];simp[ac,cd,
   hL.aF (.head _),hd]⟩
lemma jm{g:V d}{L:List (V d)}(hL:O (g :: L)){x:aN d}
 (hx:x∈aG L) (h0:∀ u,x=pos u->dot g u=0):aj g x=x:=by
 rcases bz.1 hx with ⟨r,hr,rfl⟩ | ⟨u,hu,rfl⟩
 · simp[aj,show r≠g from fun e=>hL.a8 (e▸hr)]
 · rw[bY (hL.1 g (.head _)) (aH.1 hu).1 fun e=>gz hL (e▸hu)];simp[ac,h0 u rfl]
lemma lO{g:V d}{K:List (V d)}(hgd:dot g g=2)
 (hK:∀ r∈K,dot r r=2/\dot g r=0) {w:ae d} (hw:w∈ar K):
 Y g*w=w*Y g:=
 Subgroup.closure_induction
  (fun _ hf=>by obtain⟨r,hr,rfl⟩:=hf;exact jS hgd (hK r hr).1 (hK r hr).2)
  (by simp) (fun _ _ _ _ hx hy=>by rw[<-mul_assoc,hx,mul_assoc,hy,<-mul_assoc])
  (fun x _ hx=>by simpa[mul_assoc] using (congrArg (x⁻¹* · *x⁻¹) hx).symm) hw
lemma ks{D:List (V d)}(hD:O D){u:V d}(hu:u∈aa D): ∃ r∈D,0< ag D u r:=by
 by_contra h;push Not at h
 have h0:u=0:=(cw hD (af hu)).trans <| sum_eq_zero fun r hr=>by
  have m:=List.mem_toFinset.1 hr;simp[le_antisymm (h r m) (bn hD hu m)]
 have:=(bv.1 (aH.1 hu).1).2;simp[h0,wt] at this
lemma lP{D:List (V d)}(hD:O D){w:ae d}(hw:w∈ar D) {g h:V d} (hh:h∈D) (hd:b4 w h) (hg:g∈ad D w)
 (hng:g∉ad D (w*Y h)): -(w.1 h)=g/\Y g*w=w*Y h:=by
 have he: -(w.1 h)=g:=by_contra fun ne=>hng (dt hD hw hh hd▸mem_erase.2 ⟨Ne.symm ne,hg⟩)
 have hc:=gd w (hD.aF hh);rw[show w.1 h= -g by rw[<-he,neg_neg],ib] at hc
 exact⟨he,by simpa[mul_assoc,dn] using (congrArg (· *w) hc).symm⟩
end
def cR{d:Nat}(Δ:List (V d))(a b:ae d):Prop:=ao Δ a/\ao Δ b/\ap Δ a b/\
 ∀ u v,ao Δ u->ap Δ a u->ap Δ u b->ao Δ v->ap Δ a v->ap Δ v b->ap Δ u v\/ap Δ v u
def gA{d:Nat}(D:List (V d))(a b:ae d):Prop:=cR D a b/\Disjoint (ah D a) (ah D b)
def fX{d:Nat}(Δ:List (V d)):Nat:=Nat.card {p:ae d × ae d // cR Δ p.1 p.2}
def iy{d:Nat}(D:List (V d)):Nat:=Nat.card {p:ae d × ae d // gA D p.1 p.2}
def bm{α:Type*}(U:Finset α)(R:α->α->Prop):Finset (Finset α):=
 U.powerset.filter fun F=>∀ x∈F,∀ y∈F,R x y
def bN{α:Type*}(U:Finset α)(R:α->α->Prop)(F:Finset α):Finset α:=
 U.filter fun y=>y∉F/\∀ x∈F,R x y
def lQ{α:Type*}(S:Finset α)(R:α->α->Prop):Prop:=
 ∀ T⊆S,T.Nonempty->(∀ x∈T,∀ y∈S,y∉T->R x y)->T=S
def ba{α:Type*}(S:Finset α)(R:α->α->Prop)(k:Nat):Prop:=2<= k/\lQ S R/\S.card=k*(k+3)/2
def cS{α:Type*}(U:Finset α)(R:α->α->Prop)(m:Nat):Nat:=
 ((bm U R).filter fun F=>F.card=m).card
def cW{α:Type*}(U:Finset α)(R:α->α->Prop)(n k:Nat):Nat:=
 ((bm U R).filter fun F=>F.card+k=n/\ba (bN U R F) R k).card
def eN{α:Type*}(U:Finset α)(R:α->α->Prop)(n:Nat):Nat:=
 cS U R n+(if 1<= n then cS U R (n-1) else 0)+ 2*∑ k∈Icc 2 n,cW U R n k
lemma bC{u:Type*}{U:Finset u}{R:u->u->Prop}{F:Finset u}{y:u}:
 y∈bN U R F↔y∈U/\y∉F/\∀ x∈F,R x y:=by simp[bN]
def eB{A u:Type*}[DecidableEq A][DecidableEq u]{U₁:Finset A}{U₂:Finset u}
 (e:{x // x∈U₁}≃{y // y∈U₂}) (F:Finset A):Finset u:=
 U₂.filter fun y=>∃ hy,(e.symm ⟨y,hy⟩).1∈F
lemma iz{A u:Type*}[DecidableEq A][DecidableEq u]{U₁:Finset A}{U₂:Finset u}
 (e:{x // x∈U₁}≃{y // y∈U₂}) {F:Finset A}:
 (∀ a:{x // x∈U₁},(e a).1∈eB e F↔a.1∈F)/\
 (∀ b:{y // y∈U₂},b.1∈eB e F↔(e.symm b).1∈F)/\
 (F⊆U₁->(eB e F).card=F.card):=
 ⟨fun a=>by simp[eB,(e a).2],fun b=>by
  simp[eB,b.2],fun hF=>
  card_bij (fun y hy=>(e.symm ⟨y,(mem_filter.1 hy).1⟩).1)
   (fun _ hy=>(mem_filter.1 hy).2.choose_spec)
   (fun _ _ _ _ h=>congrArg Subtype.val (e.symm.injective (Subtype.ext h)))
   fun x hx=>⟨(e ⟨x,hF hx⟩).1,by simp[eB,(e ⟨x,hF hx⟩).2,hx],by simp⟩⟩
lemma lR{A u:Type*}{S₁:Finset A}{R₁:A->A->Prop}{S₂:Finset u}
 {R₂:u->u->Prop} {k:Nat} (e:{x // x∈S₁}≃{y // y∈S₂})
 (he:∀ a b,R₁ a.1 b.1↔R₂ (e a).1 (e b).1) (h:ba S₁ R₁ k):ba S₂ R₂ k:=
 ⟨h.1,fun T hT ⟨y₀,hy₀⟩ hs=>Subset.antisymm hT fun y hy=>by
  have hm:=(iz e.symm (F:=T)).2.1
  have eq:=h.2.1 (eB e.symm T) (filter_subset _ _) ⟨_,(hm (e.symm ⟨y₀,hT hy₀⟩)).2 (by simpa)⟩
   fun x hx z hz nz=>(he ⟨x,(mem_filter.1 hx).1⟩ ⟨z,hz⟩).2
    (hs _ ((hm ⟨x,(mem_filter.1 hx).1⟩).1 hx) _ (e ⟨z,hz⟩).2 (mt (hm _).2 nz))
  simpa using (hm (e.symm ⟨y,hy⟩)).1 (eq.symm▸(e.symm ⟨y,hy⟩).2),
  (by simpa using Fintype.card_congr e:S₁.card=S₂.card)▸h.2.2⟩
lemma kt{α β:Type*}{S₁:Finset α}{R₁:α->α->Prop}
 {S₂:Finset β} {R₂:β->β->Prop} {k:Nat}
 (e:{x // x∈S₁}≃{y // y∈S₂}) (he:∀ a b,R₁ a.1 b.1↔R₂ (e a).1 (e b).1):
 ba S₁ R₁ k↔ba S₂ R₂ k:=
 ⟨lR e he,lR e.symm fun a b=>by simpa using (he (e.symm a) (e.symm b)).symm⟩
lemma lS{A u:Type*}[DecidableEq A][DecidableEq u]{U₁ V:Finset A}{R₁:A->A->Prop}
 {U₂:Finset u} {R₂:u->u->Prop} {F:Finset A} (e:{x // x∈V}≃{y // y∈U₂})
 (he:∀ a b,R₁ a.1 b.1↔R₂ (e a).1 (e b).1) (hf:∀ y∈bN U₁ R₁ F,y∈V)
 (hb:∀ a:{x // x∈V},a.1∈U₁/\∀ x∈F,x∉V->R₁ x a.1):
 (F∈bm U₁ R₁->eB e F∈bm U₂ R₂)/\
 ∃ el:{y // y∈bN U₁ R₁ F}≃{z // z∈bN U₂ R₂ (eB e F)},
  ∀ a b,R₁ a.1 b.1↔R₂ (el a).1 (el b).1:=by
 obtain⟨m1,m2,_⟩:=iz e (F:=F)
 exact⟨fun hF=>mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _),fun y₁ h₁ y₂ h₂=>by
  simpa using (he (e.symm ⟨y₁,(mem_filter.1 h₁).1⟩) (e.symm ⟨y₂,(mem_filter.1 h₂).1⟩)).1
   ((mem_filter.1 hF).2 _ ((m2 _).1 h₁) _ ((m2 _).1 h₂))⟩,
  ⟨fun y=>⟨(e ⟨y.1,hf y.1 y.2⟩).1,by
   obtain⟨_,ny,al⟩:=bC.1 y.2
   exact bC.2 ⟨(e _).2,mt (m1 _).1 ny,fun z hz=>by
    simpa using (he (e.symm ⟨z,(mem_filter.1 hz).1⟩) ⟨y.1,hf y.1 y.2⟩).1 (al _ ((m2 _).1 hz))⟩⟩,
   fun z=>⟨(e.symm ⟨z.1,(bC.1 z.2).1⟩).1,by
    obtain⟨zU,nz,al⟩:=bC.1 z.2;set y:=e.symm ⟨z.1,zU⟩
    exact bC.2 ⟨(hb y).1,fun m=>nz (by simpa[y] using (m1 y).2 m),fun x hx=>
     if xV:x∈V then (he ⟨x,xV⟩ y).2 (by simpa[y] using al _ ((m1 ⟨x,xV⟩).2 hx))
     else (hb y).2 x hx xV⟩⟩,
   fun _=>Subtype.ext (by simp),fun _=>Subtype.ext (by simp)⟩,
  fun a b=>he ⟨a.1,hf a.1 a.2⟩ ⟨b.1,hf b.1 b.2⟩⟩
lemma lT{A u:Type*}{U₁:Finset A}{R₁:A->A->Prop} {U₂:Finset u} {R₂:u->u->Prop} (n:Nat)
 (e:{x // x∈U₁}≃{y // y∈U₂}) (he:∀ a b,R₁ a.1 b.1↔R₂ (e a).1 (e b).1):
 (∀ m,cS U₁ R₁ m<= cS U₂ R₂ m)/\(∀ k,cW U₁ R₁ n k<= cW U₂ R₂ n k):=by
 have hm {F}:=iz e (F:=F)
 have hlk {F} (hF:F⊆U₁):=lS (U₁:=U₁) (R₁:=R₁) (R₂:=R₂) (F:=F) e he
  (fun _ h=>(bC.1 h).1) (fun a=>⟨a.2,fun _ hx n=>(n (hF hx)).elim⟩)
 have hsub {F} (h:F∈bm U₁ R₁):F⊆U₁:=mem_powerset.1 (mem_filter.1 h).1
 have hle (P₁:Finset A->Prop) (P₂:Finset u->Prop) [DecidablePred P₁] [DecidablePred P₂]
  (hP:∀ {F},F⊆U₁->P₁ F->P₂ (eB e F)):
  ((bm U₁ R₁).filter P₁).card<=((bm U₂ R₂).filter P₂).card:=
  card_le_card_of_injOn (eB e)
   (fun _ hF=>let ⟨f,p⟩:=mem_filter.1 hF;mem_filter.2 ⟨(hlk (hsub f)).1 f,hP (hsub f) p⟩)
   fun _ h₁ _ h₂ h=>ext fun x=>
    ⟨fun hx=>(hm.1 ⟨x,hsub (mem_filter.1 h₁).1 hx⟩).1 (h▸(hm.1 _).2 hx),
     fun hx=>(hm.1 ⟨x,hsub (mem_filter.1 h₂).1 hx⟩).1 (h.symm▸(hm.1 _).2 hx)⟩
 exact⟨fun m=>hle _ _ fun hF h=>(hm.2.2 hF).trans h,fun k=>hle _ _ fun hF ⟨hc,hak⟩=>
  let ⟨el,hel⟩:=(hlk hF).2;⟨(hm.2.2 hF).symm▸hc,(kt el hel).1 hak⟩⟩
lemma ku{α β:Type*}{U₁:Finset α}{R₁:α->α->Prop}
 {U₂:Finset β} {R₂:β->β->Prop} (n:Nat)
 (e:{x // x∈U₁}≃{y // y∈U₂}) (he:∀ a b,R₁ a.1 b.1↔R₂ (e a).1 (e b).1):
 eN U₁ R₁ n=eN U₂ R₂ n:=by
 obtain⟨c₁,a₁⟩:=lT n e he
 obtain⟨c₂,a₂⟩:=lT n e.symm fun a b=>by simpa using (he (e.symm a) (e.symm b)).symm
 simp only[eN,fun m=>le_antisymm (c₁ m) (c₂ m),fun k=>le_antisymm (a₁ k) (a₂ k)]
section
variable {d:Nat}
lemma jn{Δ₁ Δ₂:List (V d)}{a₁ b₁ a₂ b₂:ae d}(h:cR Δ₁ a₁ b₁)
 (sa:ao Δ₂ a₂) (sb:ao Δ₂ b₂) (ab:ap Δ₂ a₂ b₂) (f:ae d->ae d)
 (hf:∀ {u},ao Δ₂ u->ap Δ₂ a₂ u->ap Δ₂ u b₂->
  ao Δ₁ (f u)/\ap Δ₁ a₁ (f u)/\ap Δ₁ (f u) b₁)
 (hb:∀ {u v},ao Δ₂ u->ap Δ₂ a₂ u->ap Δ₂ u b₂->
  ao Δ₂ v->ap Δ₂ a₂ v->ap Δ₂ v b₂->ap Δ₁ (f u) (f v)->ap Δ₂ u v):
 cR Δ₂ a₂ b₂:=
 ⟨sa,sb,ab,fun _ _ su au ub sv av vb=>
  let ⟨su',au',ub'⟩:=hf su au ub;let ⟨sv',av',vb'⟩:=hf sv av vb
  (h.2.2.2 _ _ su' au' ub' sv' av' vb').imp (hb su au ub sv av vb) (hb sv av vb su au ub)⟩
lemma lU{D:List (V d)}(hD:O D){x:aN d}(hx:x∈aG D)
 {a b:ae d} (hl:cR D a b) (hxa:x∈ah D a) (hxb:x∈ah D b):
 cR (a9 D x) (aD (a9 D x) a) (aD (a9 D x) b):=by
 obtain⟨hsurj,hord,_⟩:=hO hD hx;obtain⟨sa,sb,ab,ch⟩:=hl
 refine⟨fU hD hx sa,fU hD hx sb,
  (hord a b sa hxa sb hxb).1 ab,fun u' v' su' au' ub' sv' av' vb'=> ?_⟩
 obtain⟨u,su,xu,rfl⟩:=hsurj u' su';obtain⟨v,sv,xv,rfl⟩:=hsurj v' sv'
 exact(ch u v su ((hord _ _ sa hxa su xu).2 au') ((hord _ _ su xu sb hxb).2 ub')
  sv ((hord _ _ sa hxa sv xv).2 av') ((hord _ _ sv xv sb hxb).2 vb')).imp
  (hord _ _ su xu sv xv).1 (hord _ _ sv xv su xu).1
lemma lV{D:List (V d)}(hD:O D){F:Finset (aN d)} (hF:F∈bm (aG D) (aV D)):
 ∃ K:List (V d),O K/\K.length+F.card=D.length/\
  Nat.card {p:ae d × ae d // cR D p.1 p.2/\ah D p.1∩ah D p.2=F}= iy K/\
  ∃ e:{y // y∈bN (aG D) (aV D) F}≃{z // z∈aG K},
   ∀ a b,aV D a.1 b.1↔aV K (e a).1 (e b).1:=by
 induction hm:F.card generalizing D F with
 | zero=>
  rw[card_eq_zero.1 hm]
  exact⟨D,hD,Nat.add_zero _,Nat.card_congr (Equiv.subtypeEquivRight fun _=>
   and_congr_right' disjoint_iff_inter_eq_empty.symm),
   Equiv.subtypeEquivRight fun _=>by simp[bN],fun _ _=>Iff.rfl⟩
 | succ m ih=>
  obtain⟨hFU0,hpw⟩:=mem_filter.1 hF;obtain⟨x,hxF⟩:=card_pos.1 (by rw[hm];exact m.succ_pos)
  have hxL:=mem_powerset.1 hFU0 hxF;set K₁:=a9 D x;obtain⟨hK₁,hK₁len,_⟩:=cq hD hxL
  obtain⟨hsurj,hord,_⟩:=hO hD hxL;obtain⟨e₁,he₁,hc₁,_⟩:=kl hD hxL
  have hlk {y} (hy:y∈F.erase x):y∈cP D x:=
   (cQ hD).2 ⟨(mem_erase.1 hy).1,hpw x hxF y (mem_of_mem_erase hy)⟩
  let S':=eB e₁ F
  have hmS':=(iz e₁ (F:=F)).1
  have hS'e:S'=eB e₁ (F.erase x):=filter_congr fun z _=>
   exists_congr fun hz=>by rw[mem_erase,and_iff_right ((cQ hD).1 (e₁.symm ⟨z,hz⟩).2).1]
  have hS'c:S'.card=m:=by rw[hS'e,(iz e₁).2.2 fun _=>hlk,card_erase_of_mem hxF,hm];rfl
  have ⟨hS'f,elk,hce₁⟩:=lS (U₁:=aG D) (R₁:=aV D) (R₂:=aV K₁) (F:=F) e₁ hc₁
   (fun _ hy=>let ⟨_,ny,al⟩:=bC.1 hy
    (cQ hD).2 ⟨fun e=>ny (e▸hxF),al x hxF⟩)
   (fun a=>let ⟨_,w,sw,wx,wy⟩:=(cQ hD).1 a.2
    ⟨cJ hD w wy,fun z hz nz=>
     (by_contra fun zx=>nz (hlk (mem_erase.2 ⟨zx,hz⟩)):z=x).symm▸⟨w,sw,wx,wy⟩⟩)
  have hiff {a b} (hsa:ao D a) (hxa:x∈ah D a) (hsb:ao D b) (hxb:x∈ah D b):
   (cR D a b/\ah D a∩ah D b=F)↔
    (cR K₁ (aD K₁ a) (aD K₁ b)/\ah K₁ (aD K₁ a)∩ah K₁ (aD K₁ b)=S'):=by
   have mx {u} (su:ao D u) au ub:=nG hD hsa su hsb au ub (mem_inter.2 ⟨hxa,hxb⟩)
   have mi {y} (h:y∈cP D x):
    y∈ah D a∩ah D b↔(e₁ ⟨y,h⟩).1∈ah K₁ (aD K₁ a)∩ah K₁ (aD K₁ b):=by
    rw[mem_inter,mem_inter,he₁ a hsa hxa y h,he₁ b hsb hxb y h]
   exact and_congr ⟨fun h=>lU hD hxL h hxa hxb,fun h=>
    jn h hsa hsb ((hord a b hsa hxa hsb hxb).2 h.2.2.1) (aD K₁)
     (fun su au ub=>⟨fU hD hxL su,(hord _ _ hsa hxa su (mx su au ub)).1 au,
      (hord _ _ su (mx su au ub) hsb hxb).1 ub⟩)
     fun su au ub sv av vb=>(hord _ _ su (mx su au ub) sv (mx sv av vb)).2⟩
    ⟨fun h=>ext fun z=>if hz:z∈aG K₁ then by
     obtain⟨y,ey⟩:=e₁.surjective ⟨z,hz⟩
     rw[<-show (e₁ y).1=z from congrArg Subtype.val ey,<-mi y.2,h,hmS' y]
     else iff_of_false (fun m=>hz (cJ hK₁ _ (mem_inter.1 m).1)) fun m=>hz (mem_filter.1 m).1,
     fun h=>ext fun y=>if yx:y=x then yx▸iff_of_true (mem_inter.2 ⟨hxa,hxb⟩) hxF
      else if yl:y∈cP D x then (mi yl).trans (h.symm▸(hmS' ⟨y,yl⟩))
      else iff_of_false (fun m=>yl ((cQ hD).2 ⟨yx,a,hsa,hxa,(mem_inter.1 m).1⟩))
       fun m=>yl (hlk (mem_erase.2 ⟨yx,m⟩))⟩
  have hce:Nat.card {p:ae d × ae d // cR D p.1 p.2/\ah D p.1∩ah D p.2=F}=
   Nat.card {q:ae d × ae d // cR K₁ q.1 q.2/\ah K₁ q.1∩ah K₁ q.2=S'}:=by
   let _:=Fintype.ofFinite (ae d);simp only[Nat.card_eq_fintype_card,Fintype.card_subtype]
   have fx {p:ae d × ae d} (i:ah D p.1∩ah D p.2=F):=mem_inter.1 (i.symm▸hxF)
   exact card_bij (fun p _=>(aD K₁ p.1,aD K₁ p.2)) (fun _ hp=>let ⟨l,i⟩:=(mem_filter.1 hp).2
     mem_filter.2 ⟨mem_univ _,(hiff l.1 (fx i).1 l.2.1 (fx i).2).1 ⟨l,i⟩⟩)
    (fun _ h₁ _ h₂ e=>let ⟨l₁,i₁⟩:=(mem_filter.1 h₁).2;let ⟨l₂,i₂⟩:=(mem_filter.1 h₂).2
     Prod.ext (lF hD hxL l₁.1 (fx i₁).1 l₂.1 (fx i₂).1 (congrArg Prod.fst e))
      (lF hD hxL l₁.2.1 (fx i₁).2 l₂.2.1 (fx i₂).2 (congrArg Prod.snd e)))
    fun q hq=>by
     obtain⟨l,i⟩:=(mem_filter.1 hq).2
     obtain⟨a,sa,xa,ea⟩:=hsurj q.1 l.1;obtain⟨b,sb,xb,eb⟩:=hsurj q.2 l.2.1
     exact⟨(a,b),mem_filter.2 ⟨mem_univ _,(hiff sa xa sb xb).2 (by rw[ea,eb];exact⟨l,i⟩)⟩,
      Prod.ext ea eb⟩
  obtain⟨K,hK,hKlen,hKc,e₂,hc₂⟩:=ih hK₁ (hS'f hF) hS'c
  exact⟨K,hK,by omega,hce.trans hKc,elk.trans e₂,fun a b=>(hce₁ a b).trans (hc₂ (elk a) (elk b))⟩
lemma lW{D:List (V d)}(hD:O D)(hne:D≠[]):
 ∃ v∈D,∀ x∈D,∀ y∈D,dot v x= -1->dot v y= -1->x=y:=by
 by_contra hall;push Not at hall;set S:=D.toFinset
 have h0:∑ u∈S,u=0:=ga.1 <| le_antisymm (by
  rw[ee];refine sum_nonpos fun v hv=> ?_
  have vm:=List.mem_toFinset.1 hv;have vd:=hD.aF vm;obtain⟨x,hx,y,hy,vx,vy,xy⟩:=hall v vm
  rw[gy,<-add_sum_erase _ _ hv,vd,<-gy]
  have mr {z} (hz:z∈D) (h:dot v z= -1):z∈S.erase v:=
   mem_erase.2 ⟨fun e=>by rw[e,vd] at h;omega,List.mem_toFinset.2 hz⟩
  linarith[lL (mr hx vx) (mr hy vy) xy vx vy fun u hu=>by
   have u1:=mem_of_mem_erase (mem_of_mem_erase hu)
   exact hD.fa vm (List.mem_toFinset.1 (mem_of_mem_erase u1)) (mem_erase.1 u1).1.symm])
  (iX _)
 obtain⟨a,ha⟩:=List.exists_mem_of_ne_nil D hne
 have hw:0< wt (∑ u∈S,u):=(gS S id).symm▸sum_pos
  (fun u hu=>(bv.1 (hD.1 u (List.mem_toFinset.1 hu))).2) ⟨a,List.mem_toFinset.2 ha⟩
 rw[h0] at hw;simp[wt] at hw
lemma lX{D:List (V d)}(hD:O D){a b:ae d}(hb:b∈ar D)
 (hle:ap D a b) {h:V d} (hh:h∈D) (hact: -(a⁻¹.1 (b.1 h))∈posRoots d):
 b4 b h/\ap D a (b*Y h):=by
 have hd:b4 b h:=(aH.1 ((dB hD hb (aT hD hh)).resolve_left
  fun p=>be (hD.1 h hh) (by simpa using (aw.1 (hle (aw.2 ⟨p,hact⟩))).2))).1
 exact⟨hd,fun u hu=>dt hD hb hh hd▸mem_erase.2
  ⟨fun e=>be (by simpa[e] using (aw.1 hu).2) hact,hle hu⟩⟩
lemma lY{D:List (V d)}(hD:O D){a b:ae d}
 (hl:cR D a b) {h₁ h₂:V d} (hh₁:h₁∈D) (hh₂:h₂∈D)
 (hd₁:b4 b h₁) (hd₂:b4 b h₂)
 (hl₁:ap D a (b*Y h₁)) (hl₂:ap D a (b*Y h₂)):h₁=h₂:=by
 by_contra hne
 have hs {h} (hh:h∈D) (hd:b4 b h):ap D (b*Y h) b:=fun _ m=>
  mem_of_mem_erase (dt hD (a5 D b hD hl.2.1) hh hd▸m)
 rcases hl.2.2.2 _ _ (fs hD _) ((j6 hD hl.1 _).1 hl₁) ((eH hD _).trans (hs hh₁ hd₁)) (fs hD _)
  ((j6 hD hl.1 _).1 hl₂) ((eH hD _).trans (hs hh₂ hd₂)) with h | h
 · exact lq hD hl.2.1 hh₁ hh₂ hne hd₁ hd₂ (h.trans (eH hD _))
 · exact lq hD hl.2.1 hh₂ hh₁ (Ne.symm hne) hd₂ hd₁ (h.trans (eH hD _))
lemma lZ{D:List (V d)}(hD:O D){w:ae d} (hs:ao D w) {v:V d} (hv:v∈ad D w)
 (he:∀ q∈ad D w,0<= aC D q v):pos v∈ah D w:=by
 induction hn:D.length+(ad D w).card using Nat.strongRecOn generalizing D w v with | ind n ih=>
 rcases D with _ | ⟨r,L⟩;· simp[ad,dY] at hv
 by_cases hrw:r∈ad (r :: L) w
 · have hp:=(List.perm_append_singleton r L).symm;have hs':=(bg hD hrw).1 hs
   have hinv {q'} (m:q'∈ad (L ++ [r]) (Y r*w)): ∃ q∈ad (r :: L) w,q≠r/\ac r q=q':=by
    obtain⟨q,hq,e⟩:=mem_image.1 (dD hD (.head _) w hrw▸aP hp.symm _▸m)
    exact⟨q,mem_of_mem_erase hq,(mem_erase.1 hq).1,e⟩
   rw[bA hD hrw];refine mem_image.2 ?_
   by_cases hvr:v=r
   · subst v;refine⟨neg r,(eo hD.rotate hs' (by simp)).2 fun _ m=> ?_,by simp[aj]⟩
     obtain⟨q,hq,qr,rfl⟩:=hinv m;have qp:=(aw.1 hq).1;have tq:=aX hD (.head _) qp qr
     have sy:=dw hD (az (.head _)) (af qp);rw[fe hD] at sy;rw[cO hD hp (af tq) (.head _)]
     linarith[bn hD tq (.head _),lM hD (af qp),he q hq]
   · have vp:=(aw.1 hv).1
     exact⟨pos (ac r v),ih _ (by subst n;rw[<-aP hp,hp.length_eq];linarith[fJ hD (.head _) w hrw])
      hD.rotate hs' (aP hp _▸dD hD (.head _) w hrw▸mem_image.2 ⟨v,mem_erase.2 ⟨hvr,hv⟩,rfl⟩)
      (fun _ m=>let ⟨q,hq,_,e⟩:=hinv m;e▸(en hD (af (aw.1 hq).1)
       (af vp)).symm▸he q hq) rfl,by
      rw[bY (hD.1 r (.head _)) (aH.1 (aX hD (.head _) vp hvr)).1
       (km hD (.head _) vp),aM (hD.aF (.head _))]⟩
 · have hs':=(bh hD hrw).1 hs
   have ie:=eW hD (a5 L w hD.tail hs')
   exact br hD hrw▸mem_insert_of_mem (ih _ (by subst n;simp[ie]) hD.tail hs' (ie▸hv)
    (fun q hq=>(dF hD (af (aw.1 hq).1) (af (aw.1 (ie▸hv)).1))▸he q (ie.symm▸hq)) rfl)
lemma l0{r:V d}{L:List (V d)}(hL:O (r :: L)){a b:V d}
 (ha:a∈aa (r :: L)) (hb:b∈aa (r :: L)) (hd:dot a b= -1)
 (he:aC (r :: L) a b=0):r≠b:=fun e=>by
 subst b;have h:=dw hL (af ha) (af hb);rw[he,hd,fe hL] at h;linarith[bn hL ha (.head _)]
lemma nM{D:List (V d)}(hD:O D){a b:V d}
 (ha:a∈aa D) (hb:b∈aa D) (hd:dot a b= -1) (he:aC D a b=0):
 aV D (pos a) (pos (a+b))/\∀ c∈a9 D (pos (a+b)),
  dot a c= -1->aC D a c=0->bu D (pos (a+b)) (pos a)=neg c:=by
 induction hn:cB D (pos (a+b)) using Nat.strongRecOn generalizing D a b with | ind n ih=>
 rcases D with _ | ⟨r,L⟩;· simp[dY] at ha
 have hp:=(List.perm_append_singleton r L).symm;have hab:=dG ha hb hd
 have hrd:=hD.aF (.head _);have hr0:=hD.1 r (.head _)
 have hsab:=bY hr0 (aH.1 hab).1 (gk hD (.head _) ha hb).symm
 have hlt:cB (L ++ [r]) (pos (ac r (a+b)))< n:=hn▸hsab▸er hD hab
 have hcr:=(eV hD (bc.2 ha) (bc.2 hab)).2;have hrm:r∈L ++ [r]:=by simp
 by_cases hra:r=a
 · subst a;have hb':=c3 hD hb (fe hD b▸he)
   have hnot:r+b∉aa L:=fun h=>by
    linarith[(bT hD (af h)).1,fW hD,cm hD (az (.head _)) (af hb) (.head _),(bT hD (af hb')).1]
   have hsrb:=(lN hD hb' hd).2;have hsr:aj r (pos r)=neg r:=by simp[aj]
   have hbp:=bc.2 (show b∈aa (L ++ [r]) from a7 hp▸hb)
   have hcomp:aV (L ++ [r]) (neg r) (pos b):=(d7 hD.rotate hrm hbp).2
    (.inr (by simpa[List.erase_append_right _ hD.a8] using bc.2 hb'))
   refine⟨hcr (hsr.symm▸hsrb.symm▸hcomp),fun c hc hac _=> ?_⟩
   have hcp:=(cq hD (bc.2 hab)).2.2.1 c hc
   obtain⟨h,hh,eh⟩:=List.mem_map.1 (hsrb▸gs hD hab hnot▸hc)
   have heq:h=r+c:=by rw[<-aM hrd h,eh];simp[ac,hac,add_comm]
   rw[lJ hD hab hnot,hsrb,hsr,
    (jl hD.rotate hbp).2 r hrm (by simp) (eM hcomp) h hh (by
     rw[heq,cO hD hp (af (dG (aT hD (.head _)) hcp hac))
      (.head _),cm hD (az (.head _)) (af hcp) (.head _)]
     linarith[fW hD,bn hD hcp (.head _)]),c5,eh]
 · have hsa:=bY hr0 (aH.1 ha).1 (Ne.symm hra);rw[gT] at hsab hlt
   have ha':=a7 hp▸aX hD (.head _) ha (Ne.symm hra)
   obtain⟨ihc,ihp⟩:=ih _ hlt hD.rotate ha' (a7 hp▸aX hD (.head _) hb (l0 hD ha hb hd he).symm)
    (by rwa[eS hrd]) (by rwa[en hD (af ha) (af hb)]) rfl
   refine⟨hcr (hsa.symm▸hsab.symm▸ihc),fun c hc hac hec=> ?_⟩
   have hcp:=(cq hD (bc.2 hab)).2.2.1 c hc;have hec0:=(en hD (af ha) (af hcp)).trans hec
   by_cases hab':a+b∈aa L
   · have hcr':=(l0 hD ha hcp hac hec).symm
     have hc':=(List.mem_cons.1 (es hD hab'▸hc)).resolve_left hcr'
     have hza:ag (r :: L) a r=0:=by
      linarith[(bT hD (af hab')).1,cm hD (af ha) (af hb) (.head _),
       bn hD ha (.head _),bn hD hb (.head _)]
     have ⟨hac',hec'⟩:dot (ac r a) c= -1/\aC (L ++ [r]) (ac r a) c=0:=if h0:dot r a=0 then by
       have ta:ac r a=a:=by simp[ac,h0]
       rw[ta,show ac r c=c+(-dot r c)•r by
        simp[ac,sub_eq_add_neg],
        fQ hD.rotate (af (a7 hp▸hcp)) (dc _ (az hrm)),
        iq hD.rotate _ (af (ta▸ha')) (az hrm),
        eJ hD (af ha),hza,mul_zero,add_zero] at hec0
       exact⟨ta.symm▸hac,ta.symm▸hec0⟩
      else by
       have rg:=aT hD (.head _)
       have h1:=kp (dG rg ha (by
        have:=kq hD (c3 hD ha hza)
        have:=kp rg ha;omega)) hcp
       have tc:ac r c=c:=by
        simp[ac,le_antisymm (kq hD
         ((cq hD.tail (bc.2 hab')).2.2.1 c hc')) (by rw[c9,hac] at h1;omega)]
       exact⟨by rw[<-tc,eS hrd,hac],tc▸hec0⟩
     rw[lI hD hab',if_neg (by simp),hsab,hsa,ihp c
      (by simpa[hsab] using (iu hD hab').perm.subset (List.mem_append_left _ hc'))
      hac' hec'];simp[aj,hcr']
   · obtain⟨c',hc',rfl⟩:=List.mem_map.1 (hsab▸gs hD hab hab'▸hc)
     rw[lJ hD hab hab',hsab,hsa,ihp c' hc' (by rwa[<-eS hrd,aM hrd]) (by rwa[aM hrd] at hec0),c5]
lemma nN{g:V d}{D':List (V d)}(hD:O (g :: D')){u:V d} (hu:u∈aa D') (hd:dot g u= -1):
 (pos (g+u)∈cP (g :: D') (pos u)/\bu (g :: D') (pos u) (pos (g+u))=pos g)/\
 ∀ {b},ao (g :: D') b->g∈ad (g :: D') b->u∈ad (g :: D') b->
  pos (g+u)∈ah (g :: D') b->pos u∈ah (g :: D') b:=by
 have hp:=(List.perm_append_singleton g D').symm;have hgd:=hD.aF (.head _)
 have hg0:=aT hD (.head _);have hu0:u∈aa (g :: D'):=cu (fun _=> .tail g) hu
 have hgr:g∈aa (D' ++ [g]):=a7 hp▸hg0;have hur:u∈aa (D' ++ [g]):=a7 hp▸hu0
 have hgb0:=dG hg0 hu0 hd;obtain⟨hsu,hsgb⟩:=lN hD hu hd
 have hne:pos (g+u)≠pos u:=fun e=>by simp[add_eq_right.1 (pos.inj e),dot] at hgd
 have he':aC (D' ++ [g]) u g=0:=(eJ hD (af hu0)).trans (bT hD (af hu)).1
 obtain⟨hc0,hph0⟩:=nM hD.rotate hur hgr (aL g u▸hd) he'
 have hcomp:aV (D' ++ [g]) (pos u) (pos (g+u)):=add_comm u g▸hc0
 refine⟨⟨(cQ hD).2 ⟨hne,(eV hD (bc.2 hu0)
  (bc.2 hgb0)).2 (hsu.symm▸hsgb.symm▸eM hcomp)⟩,by
  rw[lI hD hu,if_neg (by simp),hsu,hsgb,add_comm g u,hph0 g
   (by simpa[hsu,add_comm g u] using (iu hD hu).perm.subset (by simp:g∈_))
   (aL g u▸hd) he'];simp[aj]⟩,fun{b} hsb hgb hub hsum=> ?_⟩
 set b':=Y g*b;have hsb':=(bg hD hgb).1 hsb;obtain⟨y,hy,ey⟩:=mem_image.1 (bA hD hgb▸hsum)
 have hxu:=bc.2 hur;obtain⟨_,heM,_,hphiM⟩:=kl hD.rotate hxu
 obtain⟨hM,_,_,hMeul,_,hMpos⟩:=cq hD.rotate hxu
 have hgbM:g+u∈aa (a9 (D' ++ [g]) (pos u)):=(hMpos u rfl)▸mem_filter.2 ⟨a7 hp▸hgb0,by
  have h1:=en hD (af hu0) (af hgb0)
  rw[show ac g u=g+u by
   simp[ac,hd,add_comm],
   show ac g (g+u)=u by simp[ac,cd,hgd,hd],
   fQ hD (af hg0) (af hu0)] at h1
  linarith[h1,dw hD (af hg0) (af hu0),d6 hD (af hu),
   dw hD (af hu0) (af hu0),(bv.1 (aH.1 hu0).1).1]⟩
 refine bA hD hgb▸mem_image.2 ⟨pos (g+u),(heM b' hsb'
  (fh hgd (ey.trans hsu.symm)▸hy) _ ((cQ hD.rotate).2 ⟨hne,hcomp⟩)).2 ?_,hsgb⟩
 rw[hphiM,(jl hD.rotate hxu).1 _ hgbM hcomp]
 refine lZ hM (fU hD.rotate hxu hsb')
  ((a6 hM b').symm▸aw.2 ⟨hgbM,(aw.1 (show g+u∈ad (g :: D') b' from
   dD hD (.head _) b hgb▸mem_image.2 ⟨u,mem_erase.2
    ⟨fun e=>gz hD (e▸hu),hub⟩,by simp[ac,hd,add_comm]⟩)).2⟩) fun q hq=> ?_
 have hqM:=(aw.1 hq).1;obtain⟨hqr,hq0⟩:=mem_filter.1 ((hMpos u rfl)▸hqM)
 have hqp:q∈aa (g :: D'):=a7 hp.symm▸hqr
 rw[hMeul _ _ (af hqM) (af hgbM),fQ hD.rotate (af hgr) (af hur),hq0,add_zero,
  eJ hD (af hqp)];exact bn hD hqp (.head _)
inductive df:List (V d)->Prop
 | nil:df []
 | cons {p:V d} {Q:List (V d)}:df Q->
  (∀ q∈Q,dot p q=if Q.head? =some q then -1 else 0)->df (p :: Q)
def bO(D P:List (V d)):Prop:=D.Perm P/\df P
lemma iA(p:V d):df [p]:= .cons .nil (by simp)
lemma df.reverse{P:List (V d)}(hP:df P)(hnd:P.Nodup):df P.reverse:=by
 have snoc {L:List (V d)} {r} (hL:df L) (nd:L.Nodup) (nr:r∉L)
  (hr:∀ x∈L,dot x r=if L.getLast? =some x then -1 else 0):df (L ++ [r]):=by
  induction hL with
  | nil=>exact iA r
  | @cons p Q _ hd ih=>
   obtain⟨np,ndQ⟩:=List.nodup_cons.1 nd
   refine .cons (ih ndQ (nr ∘ .tail _) fun x hx=>by
    cases Q;cases hx;simpa using hr x (.tail _ hx)) fun q hq=> ?_
   rcases Q with _ | ⟨a,Q'⟩;· simpa[List.mem_singleton.1 hq] using hr p (.head _)
   refine(List.mem_append.1 hq).elim (by simpa using hd q) fun m=> ?_
   simpa[List.mem_singleton.1 m,show a≠r from fun e=>nr (e▸by simp),
    show (a :: Q').getLast? ≠some p from fun e=>np (List.mem_of_getLast? e)] using hr p (.head _)
 induction hP with
 | nil=>exact .nil
 | @cons p Q _ hd ih=>
  obtain⟨np,ndQ⟩:=List.nodup_cons.1 hnd
  exact List.reverse_cons▸snoc (ih ndQ) (List.nodup_reverse.2 ndQ) (by simpa using np)
   fun x hx=>by rw[aL,List.getLast?_reverse];exact hd x (List.mem_reverse.1 hx)
lemma bO.reverse{D P:List (V d)}(hD:O D)(h:bO D P): bO D P.reverse:=
 ⟨h.1.trans (List.reverse_perm P).symm,h.2.reverse (h.1.nodup_iff.1 hD.nodup)⟩
def bJ(P:List (V d)):ae d:=(P.map Y).prod
lemma jo{D P:List (V d)}(h:∀ r∈P,r∈D):bJ P∈ar D:=by
 induction P with
 | nil=>exact(ar D).one_mem
 | cons r R ih=>exact(ar D).mul_mem (cI (h r (.head _))) (ih fun x=>h x ∘ .tail _)
lemma kv{L:List (V d)}(hr:∀ r∈L,r∈posRoots d)(hne:L≠[]): 0< wt L.sum:=by
 induction L with
 | nil=>cases hne rfl
 | cons r R ih=>
  rw[List.sum_cons,dK];have h1:=(bv.1 (hr r (.head _))).2
  rcases R with _ | ⟨s,R'⟩;· simpa[wt] using h1
  linarith[ih (fun x=>hr x ∘ .tail _) (List.cons_ne_nil s R')]
lemma hV{p:V d}{Q:List (V d)}(hP:O (p :: Q))
 (hdot:∀ q∈Q,dot p q=if Q.head? =some q then -1 else 0):
 ∀ r∈Q.tail,dot r r=2/\dot p r=0:=fun r hr=>by
 rcases Q with _ | ⟨q,Q'⟩;· cases hr
 exact⟨hP.aF (.tail _ (.tail _ hr)),
  by simpa[show q≠r from fun e=>hP.tail.a8 (e▸hr)] using hdot r (.tail _ hr)⟩
lemma iB{P:List (V d)}(hP:O P)(hd:df P):
 (∀ p Q,P=p :: Q->(bJ P)⁻¹.1 p= -P.sum/\(∀ q Q',Q=q :: Q'->(bJ P)⁻¹.1 q=p)/\
  ∀ r∈Q,∃ s∈P,P.getLast? ≠some s/\(bJ P)⁻¹.1 r=s)/\
 ∀ u,(∀ x∈P,dot u x=if P.head? =some x then -1 else 0)->(bJ P)⁻¹.1 u=u+P.sum:=by
 induction hd with
 | nil=>exact⟨by simp,fun _ _=>by simp[bJ]⟩
 | @cons p Q _ hdot ih=>
  obtain⟨ih1,ih2⟩:=ih hP.tail;have hpd:=hP.aF (.head _)
  have hinv (v):(bJ (p :: Q))⁻¹.1 v=(bJ Q)⁻¹.1 (ac p v):=by
   rw[show (bJ (p :: Q))⁻¹=(bJ Q)⁻¹*Y p by simp[bJ,gU]]
   exact congrArg (bJ Q)⁻¹.1 (b5 hpd v)
  have hq1 {q Q'} (e:Q=q :: Q'):(bJ (p :: Q))⁻¹.1 q=p:=by
   rw[hinv,show ac p q=p+q by simp[ac,show dot p q= -1 by
    simpa[e] using hdot q (e▸ .head _),
    add_comm],map_add,ih2 p hdot,(ih1 q Q' e).1];abel
  refine⟨fun _ _ e=> ?_,fun u hu=> ?_⟩
  · obtain⟨rfl,rfl⟩:=List.cons.inj e
    refine⟨by rw[hinv,bI hpd,map_neg,ih2 p hdot,List.sum_cons],@hq1,fun r hr=> ?_⟩
    rcases Q with _ | ⟨q,Q'⟩;· cases hr
    refine(List.mem_cons.1 hr).elim
     (fun e=>⟨p,.head _,fun l=>hP.a8 (List.mem_of_getLast? (by simpa using l)),e▸hq1 rfl⟩)
     fun hr'=>let ⟨s,hs,ns,sr⟩:=(ih1 q Q' rfl).2.2 r hr'
      ⟨s,.tail _ hs,by
       simpa using ns,by
       rw[hinv,show ac p r=r by simp[ac,(hV hP hdot r hr').2],sr]⟩
  · rw[hinv,show ac p u=u+p by
     simp[ac,aL p u,show dot u p= -1 by simpa using hu p (.head _)],
     map_add,Subgroup.closure_induction (p:=fun w _=>w.1 u=u) (fun _ hf=>by
      obtain⟨x,hx,rfl⟩:=hf;simp[b5 (hP.tail.aF hx),ac,aL x u,
       show dot u x=0 by simpa[show p≠x from fun e=>hP.a8 (e▸hx)] using hu x (.tail _ hx)])
      rfl (fun x _ _ _ hx hy=>(congrArg x.1 hy).trans hx) (fun x _ hx=>by
       simpa using (congrArg x⁻¹.1 hx).symm)
      ((ar Q).inv_mem (jo fun _ h=>h)),ih2 p hdot,List.sum_cons]
lemma kw{p:V d}{Q:List (V d)}(hP:O (p :: Q)) (hd:df (p :: Q)):(p :: Q).sum∈posRoots d:=bv.2 ⟨by
  have h:=(bJ (p :: Q))⁻¹.2 p p;rw[((iB hP hd).1 p Q rfl).1,e7,e8,neg_neg] at h
  exact h.trans (hP.aF (.head _)),kv hP.1 (List.cons_ne_nil p Q)⟩
def fY(p:V d)(f:List (V d)->ae d):Nat->List (V d)->ae d
 | 0,_ | _+1,[]=>1
 | n+1,g :: L=>if g=p then f L else Y g*fY p f n (L ++ [g])
def bZ:List (V d)->List (V d)->ae d
 | _,[]=>1
 | D,p :: Q=>fY p (bZ · Q) D.length D
def cC(D P:List (V d)):ae d:=bZ D P*bJ P
lemma hY(p:V d)(L Q:List (V d)):bZ (p :: L) (p :: Q)=bZ L Q:=by simp[bZ,fY]
lemma gB{g p:V d}(L Q:List (V d))(hne:g≠p)(hp:p∈L):
 bZ (g :: L) (p :: Q)=Y g*bZ (L ++ [g]) (p :: Q):=by
 have hs (n:Nat):∀ {M:List (V d)},p∈M->M.idxOf p< n->
  fY p (bZ · Q) n M=fY p (bZ · Q) (n+1) M:=by
  induction n with
  | zero=>intros;omega
  | succ n ih=>
   rintro(_ | ⟨r,M⟩) hm hl;· cases hm
   by_cases e:r=p;· simp[fY,e]
   have hm':=(List.mem_cons.1 hm).resolve_left (Ne.symm e)
   simp only[fY,if_neg e];exact congrArg (Y r* ·) (ih (List.mem_append_left _ hm')
    (by rw[List.idxOf_append_of_mem hm'];rw[List.idxOf_cons_ne _ e] at hl;omega))
 simp only[bZ,List.length_cons,fY,if_neg hne,List.length_append]
 exact congrArg (Y g* ·) (hs _ (List.mem_append_left _ hp)
  (List.idxOf_append_of_mem hp (l₂:=[g])▸List.idxOf_lt_length_of_mem hp))
lemma l2(M:List (V d)->List (V d)->Prop)(hnil:M [] []) (heq:∀ p L Q,O (p :: L)->bO L Q->
  (∀ q∈Q,dot p q=if Q.head? =some q then -1 else 0)->M L Q->M (p :: L) (p :: Q))
 (hne:∀ g p L Q,O (g :: L)->bO (g :: L) (p :: Q)->g≠p->p∈L->
  M (L ++ [g]) (p :: Q)->M (g :: L) (p :: Q))
 {D P:List (V d)} (hD:O D) (hd:bO D P):M D P:=by
 induction hk:P.length generalizing D P with
 | zero=>exact(List.eq_nil_of_length_eq_zero hk▸hd.1).eq_nil▸List.eq_nil_of_length_eq_zero hk▸hnil
 | succ k ihk=>
  induction hm:D.idxOf (P.headD 0) using Nat.strongRecOn generalizing D P with | ind m ihm=>
  rcases P with _ | ⟨p,Q⟩;· cases hk
  rcases D with _ | ⟨g,L⟩;· cases hd.1.nil_eq
  by_cases gp:g=p
  · subst g;cases hd.2 with | cons hQ d0=>
    exact heq p L Q hD ⟨hd.1.cons_inv,hQ⟩ d0 (ihk hD.tail ⟨hd.1.cons_inv,hQ⟩ (Nat.succ.inj hk))
  · have pL:=(List.mem_cons.1 (hd.1.symm.subset (.head _))).resolve_left (Ne.symm gp)
    exact hne g p L Q hD hd gp pL (ihm _ (by
     subst m;simp[List.idxOf_cons_ne _ gp,List.idxOf_append_of_mem pL])
     hD.rotate ⟨(List.perm_append_singleton g L).trans hd.1,hd.2⟩ hk rfl)
lemma jp{D P:List (V d)}(hD:O D)(hd:bO D P): bZ D P∈ar P.tail:=
 l2 (fun L R=>bZ L R∈ar R.tail) (ar _).one_mem
  (fun p L Q _ _ _ ih=>hY p L Q▸dZ (List.tail_subset Q) ih)
  (fun _ _ L Q _ d' gp pL ih=>gB L Q gp pL▸(ar Q).mul_mem
   (cI ((List.mem_cons.1 (d'.1.subset (.head _))).resolve_left gp)) ih) hD hd
lemma kx{D Q:List (V d)}{p:V d}(hD:O D)(hd:bO D (p :: Q)):
 bZ D (p :: Q)∈ar Q:=by have:=jp hD hd;rwa[List.tail_cons] at this
lemma ky{p:V d}{L Q:List (V d)}(hL:O (p :: L))
 (hd:bO (p :: L) (p :: Q)):cC (p :: L) (p :: Q)=Y p*cC L Q:=by
 cases hd.2 with | cons hQ hdot=>
 simp[cC,hY,bJ,<-mul_assoc,lO (hL.aF (.head _))
  (hV (hL.perm hd.1) hdot) (jp hL.tail ⟨hd.1.cons_inv,hQ⟩)]
lemma l3{g:V d}{L:List (V d)}(hL:O (g :: L)){a b:ae d}
 (ha:g∈ad (g :: L) a) (hb:g∈ad (g :: L) b):
 gA (g :: L) a b↔gA (L ++ [g]) (Y g*a) (Y g*b):=by
 have hp:=(List.perm_append_singleton g L).symm
 have hle {x y} hx hy:ap (L ++ [g]) (Y g*x) (Y g*y)↔ap (g :: L) x y:=
  (dr hp).symm.trans (d5 hL (.head _) hx hy)
 have hsq:=fz g
 have gm {u} (ub:ap (L ++ [g]) u (Y g*b)):g∈ad (g :: L) (Y g*u):=
  fj hL (.head _) u fun m=>lK hL (.head _) b hb (aP hp.symm _▸ub (aP hp _▸m))
 exact and_congr ⟨fun h=>jn h ((bg hL ha).1 h.1) ((bg hL hb).1 h.2.1)
   ((hle ha hb).2 h.2.2.1) (Y g* ·)
   (fun su au ub=>⟨(bg hL (gm ub)).2 (by rwa[hsq]),
    (hle ha (gm ub)).1 (by rwa[hsq]),(hle (gm ub) hb).1 (by rwa[hsq])⟩)
   (fun _ _ ub _ _ vb l=>by simpa[hsq] using (hle (gm ub) (gm vb)).2 l),
   fun h=>jn h ((bg hL ha).2 h.1) ((bg hL hb).2 h.2.1) ((hle ha hb).1 h.2.2.1) (Y g* ·)
    (fun su au ub=>⟨(bg hL (au ha)).1 su,(hle ha (au ha)).2 au,(hle (au ha) hb).2 ub⟩)
    fun _ au _ _ av _=>(hle (au ha) (av ha)).1⟩
  (by rw[bA hL ha,bA hL hb,disjoint_image (fh (hL.aF (.head _)))])
lemma hZ{g:V d}{L:List (V d)}(hL:O (g :: L)){u v:ae d}
 (hu:u∈ar L) (hv:v∈ar L):ap (g :: L) (Y g*u) (Y g*v)↔ap L u v:=by
 have h:=(d5 hL (.head _) (fj hL (.head _) u (eX hL hu)) (fj hL (.head _) v (eX hL hv))).symm
 simpa only[fz,ap,eW hL hu,eW hL hv] using h
lemma fA{g:V d}{L:List (V d)}(hL:O (g :: L)){a u:ae d} (ha:a∈ar L) (hu:u∈ar L):
 ap (g :: L) a (Y g*u)↔ap L a u/\∀ b∈ad L a,dot g b=0:=by
 simp only[ap,eW hL ha,dq hL (.head _) u (eX hL hu),eW hL hu]
 refine⟨fun h=> ?_,fun⟨hl,h0⟩ b hb=>mem_insert_of_mem
  (mem_image.2 ⟨b,hl hb,by simp[ac,h0 b hb]⟩)⟩
 have hs {b} (hb:b∈ad L a):b∈ad L u/\dot g b=0:=by
  have bp:=(aw.1 hb).1
  obtain⟨z,hy,eδ⟩:=mem_image.1 ((mem_insert.1 (h hb)).resolve_left fun e=>gz hL (e▸bp))
  have de:z=ac g b:=by rw[<-eδ,aM (hL.aF (.head _))]
  have hz:=(bT hL (af (aw.1 hy).1)).1
  rw[de,lM hL (dd (fun _=> .tail _) (af bp)),(bT hL (af bp)).1] at hz
  exact⟨by simpa[de,ac,show dot g b=0 by omega] using hy,by omega⟩
 exact⟨fun _ m=>(hs m).1,fun _ m=>(hs m).2⟩
lemma fZ{g:V d}{L:List (V d)}(hL:O (g :: L)){u:ae d} (hsu:ao L u):ao (g :: L) (Y g*u)/\
  ah (g :: L) (Y g*u)=insert (pos g) ((ah L u).image (aj g)):=by
 have hgu:=fj hL (.head _) u (eX hL ((hsu.c6 hL.tail)));obtain⟨hsr,hcr⟩:=ko hL hsu
 have hsq:=fz g u
 exact⟨(bg hL hgu).2 (hsq.symm▸hsr),by rw[bA hL hgu,hsq,hcr,image_insert];simp[aj]⟩
lemma l4{g:V d}{L:List (V d)}(hL:O (g :: L)){a u:ae d}
 (hsa:ao L a) (hsu:ao L u) (h0:∀ b∈ad L a,dot g b=0):
 Disjoint (ah (g :: L) a) (ah (g :: L) (Y g*u))↔Disjoint (ah L a) (ah L u):=by
 rw[br hL (eX hL ((hsa.c6 hL.tail))),(fZ hL hsu).2]
 have hfix {x} (hx:x∈ah L a):aj g x=x:=jm hL (cJ hL.tail a hx) fun b e=>h0 b (dS hL.tail (e▸hx))
 have hnp {w} (h:pos g∈ah L w):=gz hL (aw.1 (dS hL.tail h)).1;have si:=fh (hL.aF (.head _))
 simp only[disjoint_left,mem_insert,mem_image]
 refine⟨fun h x xa xu=>h (.inr xa) (.inr ⟨x,xu,hfix xa⟩),fun h x xa xb=> ?_⟩
 rcases xa with rfl | xa<;>rcases xb with e | ⟨y,hy,ey⟩
 · cases e
 · exact hnp (si (show aj g y=aj g (pos g) by simpa[aj] using ey)▸hy)
 · exact hnp (e▸xa)
 · exact h xa (si (ey.trans (hfix xa).symm)▸hy)
lemma nO{D:List (V d)}(hD:O D){w:ae d}(hs:ao D w) {h:V d} (hh:h∈D) (hd:b4 w h) (hs':ao D (w*Y h)):
 (ah D w\ah D (w*Y h)).card=1:=by
 induction hn:D.length+(ad D w).card using Nat.strongRecOn generalizing D w h with | ind n ih=>
 rcases D with _ | ⟨g,L⟩;· cases hh
 set u:=w*Y h;have wW:=a5 _ w hD hs
 have hle:ap (g :: L) u w:=fun _ m=>mem_of_mem_erase (dt hD wW hh hd▸m)
 by_cases hgw:g∈ad (g :: L) w
 · have hgd:=hD.aF (.head _);have si:=fh hgd
   by_cases hgw':g∈ad (g :: L) u
   · have hp:=(List.perm_append_singleton g L).symm
     rw[bA hD hgw,bA hD hgw',<-image_sdiff _ _ si,card_image_of_injective _ si,<-mul_assoc]
     refine ih _ (by subst n;rw[<-aP hp,hp.length_eq];linarith[fJ hD (.head _) w hgw])
      hD.rotate ((bg hD hgw).1 hs) (hp.subset hh) ?_
      (mul_assoc (Y g) w (Y h)▸(bg hD hgw').1 hs') rfl
     change -((Y g).1 (w.1 h))∈posRoots d;rw[b5 hgd,<-b8]
     exact(aH.1 (aX hD (.head _) (aw.1 (gW hD wW hh hd)).1
      fun e=>(mem_erase.1 (dt hD wW hh hd▸hgw')).1 e.symm)).1
   · have su:=(bh hD hgw').1 hs';have uW:=a5 L u hD.tail su
     have ew:w=Y g*u:=by rw[show u=Y g*w from (lP hD wW hh hd hgw hgw').2.symm,fz]
     have h0:=((fA hD uW uW).1 (ew▸hle)).2
     rw[ew,(fZ hD su).2,br hD hgw',(image_congr fun x hx=>
      jm hD (cJ hD.tail u hx) fun b e=>h0 b (dS hD.tail (e▸hx))).trans image_id,
      insert_sdiff_of_notMem _ fun m=>gz hD
       (aw.1 (dS hD.tail ((mem_insert.1 m).resolve_left (by simp)))).1,
      sdiff_insert_of_notMem fun m=>hD.a8 (cn.1 (cJ hD.tail u m)),sdiff_self];rfl
 · have sw:=(bh hD hgw).1 hs;have wL:=a5 L w hD.tail sw;have hgw':=mt (@hle g) hgw
   rw[br hD hgw,br hD hgw',insert_sdiff_of_mem _ (mem_insert_self _ _),
    sdiff_insert_of_notMem fun m=>hD.a8 (cn.1 (cJ hD.tail w m))]
   exact ih _ (by subst n;simp[eW hD wL]) hD.tail sw
    ((List.mem_cons.1 hh).resolve_left fun e=>be (aH.1 (kn hD wL).1).1 (e▸hd))
    hd ((bh hD hgw').1 hs') rfl
lemma kz{p:V d}{Q D:List (V d)}(hD:O D)
 (hd:bO D (p :: Q)) {a:ae d} (haQ:a∈ar Q) {u:V d} (hu:u∈aa Q)
 (hna:u∉ad D a):u∉ad D (a*bJ (p :: Q)):=fun hmb=>by
 have hP:=hD.perm hd.1;set pr:=(bJ (p :: Q))⁻¹
 have haβ:=(dB hP.tail ((ar Q).inv_mem haQ) hu).resolve_right fun hn=>
  hna (aw.2 ⟨a7 hd.1.symm▸cu (fun _=> .tail _) hu,(aH.1 hn).1⟩)
 have hpr {r} (hr:r∈Q):0< wt (pr.1 r):=by
  obtain⟨s,hs,_,he⟩:=((iB hP hd.2).1 p Q rfl).2.2 r hr;exact he▸(bv.1 (hP.1 s hs)).2
 obtain⟨r₀,hr₀,hp0⟩:=ks hP.tail haβ
 have hw:0< wt (pr.1 (a⁻¹.1 u)):=by
  rw[cw hP.tail (af haβ),map_sum,gS]
  exact sum_pos' (fun r hr=>by
   have m:=List.mem_toFinset.1 hr;rw[map_zsmul,gb]
   exact mul_nonneg (bn hP.tail haβ m) (hpr m).le)
   ⟨r₀,List.mem_toFinset.2 hr₀,by rw[map_zsmul,gb];exact mul_pos hp0 (hpr hr₀)⟩
 have hwn:=(bv.1 (aw.1 hmb).2).2;change 0< wt (-((a*bJ (p :: Q))⁻¹.1 u)) at hwn
 rw[show (a*bJ (p :: Q))⁻¹.1 u=pr.1 (a⁻¹.1 u) by rw[mul_inv_rev];rfl,eQ] at hwn;omega
lemma kA{g p:V d}{L Q:List (V d)}(hL:O (g :: L)) (hd:bO (L ++ [g]) (p :: Q)) (hgp:g≠p)
 (hf:gA (L ++ [g]) (bZ (L ++ [g]) (p :: Q)) (cC (L ++ [g]) (p :: Q))):
 g∉ad (L ++ [g]) (cC (L ++ [g]) (p :: Q)):=fun hgb=>by
 have pcl {w} (hs:ao (L ++ [g]) w) (hg:g∈ad (L ++ [g]) w):pos g∈ah (L ++ [g]) w:=
  lZ hL.rotate hs hg fun q hq=>by
   have qp:q∈aa (g :: L):=a7 (List.perm_append_singleton g L)▸(aw.1 hq).1
   exact(eJ hL (af qp)).symm▸bn hL qp (.head _)
 exact kz hL.rotate hd (kx hL.rotate hd)
  (aT (hL.rotate.perm hd.1).tail ((List.mem_cons.1 (hd.1.subset (by simp))).resolve_left hgp))
  (fun hga=>disjoint_left.1 hf.2 (pcl hf.1.1 hga) (pcl hf.1.2.1 hgb)) hgb
lemma l5{g:V d}{L:List (V d)}(hL:O (g :: L)){u:ae d}
 (hs:ao (L ++ [g]) u) (hn:neg g∈ah (L ++ [g]) u):ao L u:=by
 simpa[List.erase_append_right _ hL.a8] using (fS hL.rotate (by simp) u).1 ⟨hs,hn⟩
lemma gC{D P:List (V d)}(hD:O D)(hd:bO D P): gA D (bZ D P) (cC D P):=by
 refine l2 (fun L R=>gA L (bZ L R) (cC L R)) ⟨⟨(fr 1).2 rfl,(fr 1).2 rfl,ap.refl _ _,
   fun _ _ _ _ _ _ _ _=> .inl fun _ h=>by simp[ad,dY] at h⟩,by simp[g6]⟩
  (fun g L Q hL hdQ hdot ih=> ?_) (fun g p L Q hL hd' hgp hpL ih=> ?_) hD hd
 · obtain⟨⟨hsa,hsb',hle',hch'⟩,hdisj'⟩:=ih;have hL':=hL.tail
   set a:=bZ L Q;set b':=cC L Q;rw[hY,ky hL ⟨hdQ.1.cons g,.cons hdQ.2 hdot⟩]
   have haW:=hsa.c6 hL';have hbW:=hsb'.c6 hL';have hP:=hL.perm (hdQ.1.cons g);have haQt:=jp hL' hdQ
   have h0a:∀ b∈ad L a,dot g b=0:=fun _ hu=>
    kr (hP.tail.sublist (List.tail_sublist Q)) (fun r hr=>(hV hP hdot r hr).2)
     (aw.1 (ef hL' (hP.tail.sublist (List.tail_sublist Q))
      (fun _ z=>hdQ.1.symm.subset (List.tail_subset Q z)) haQt▸hu)).1
   have hnu {u} (su:ao L u) (au:ap (g :: L) a u) (ub:ap (g :: L) u (Y g*b')):u=a:=by
    have uW:=su.c6 hL';obtain⟨ub',h0u⟩:=(fA hL uW hbW).1 ub
    refine ap.antisymm hL' uW haW (fun b hu=>by_contra fun na=> ?_) fun _ m=>
     eW hL uW▸au (eW hL haW▸m)
    rcases Q with _ | ⟨p',Q'⟩;· simpa[b',cC,bZ,bJ,dM] using ub' hu
    have uQ:b∈aa (p' :: Q'):=a7 hdQ.1▸(aw.1 hu).1;have h0:=congrArg (dot g) (cw hP.tail (af uQ))
    rw[h0u b hu,List.toFinset_cons,sum_insert (mt List.mem_toFinset.1 hP.tail.a8),
     cd,cY,show dot g p'= -1 by simpa using hdot p' (.head _),gy,
     sum_eq_zero fun r hr=>by
      rw[cY,
      (hV hP hdot _ (List.mem_toFinset.1 hr)).2,mul_zero]] at h0
    exact kz hL' hdQ haQt (c3 hP.tail uQ (by omega)) na (ub' hu)
   have hsq:=fz g
   have hmu {u} (su:ao (g :: L) u) (gu:g∈ad (g :: L) u)
    (au:ap (g :: L) a u) (ub:ap (g :: L) u (Y g*b')):
    ao L (Y g*u)/\ap L a (Y g*u)/\ap L (Y g*u) b':=by
    obtain⟨sbr,cbr⟩:=ko hL hsb';have sur:=(bg hL gu).1 su
    have su':=l5 hL sur (kc hL.rotate sur sbr (by
     rw[<-dr (List.perm_append_singleton g L).symm,<-hsq b']
     exact(d5 hL (.head _) gu (fj hL (.head _) b' (eX hL hbW))).2 ub) (cbr▸mem_insert_self _ _))
    exact⟨su',((fA hL haW (su'.c6 hL')).1 (by rwa[hsq])).1,
     (hZ hL (su'.c6 hL') hbW).1 (by rwa[hsq])⟩
   refine⟨⟨(bh hL (eX hL haW)).2 hsa,(fZ hL hsb').1,(fA hL haW hbW).2 ⟨hle',h0a⟩,
    fun u v su au ub sv av vb=> ?_⟩,(l4 hL hsa hsb' h0a).2 hdisj'⟩
   by_cases gu:g∈ad (g :: L) u
   · by_cases gv:g∈ad (g :: L) v
     · obtain⟨su',au',ub'⟩:=hmu su gu au ub;obtain⟨sv',av',vb'⟩:=hmu sv gv av vb
       exact(hch' _ _ su' au' ub' sv' av' vb').imp
        (fun h=>by simpa[hsq] using (hZ hL (su'.c6 hL') (sv'.c6 hL')).2 h)
        (fun h=>by simpa[hsq] using (hZ hL (sv'.c6 hL') (su'.c6 hL')).2 h)
     · exact .inr (hnu ((bh hL gv).1 sv) av vb▸au)
   · exact .inl (hnu ((bh hL gu).1 su) au ub▸av)
 · have hp:=(List.perm_append_singleton g L).symm
   have hnb:=kA hL ⟨hp.symm.trans hd'.1,hd'.2⟩ hgp ih;rw[cC,gB L Q hgp hpL,mul_assoc,<-cC]
   exact(l3 hL (fj hL (.head _) _ fun m=>hnb (ih.1.2.2.1 (aP hp _▸m)))
    (fj hL (.head _) _ (aP hp _▸hnb))).2 (by simpa[fz] using ih)
lemma iC{g p:V d}{L Q:List (V d)}(hL:O (g :: L))
 (hd:bO (g :: L) (p :: Q)):g∈ad (g :: L) (bZ (g :: L) (p :: Q))↔g≠p:=
 ⟨by
  rintro hm rfl;cases hd.2 with | cons hQ _=>
  exact eX hL ((gC hL.tail ⟨hd.1.cons_inv,hQ⟩).1.1.c6 hL.tail) (hY g L Q▸hm),
  fun hne=>by
   have hp:=(List.perm_append_singleton g L).symm;have hd':bO _ _:=⟨hp.symm.trans hd.1,hd.2⟩
   have hf:=gC hL.rotate hd'
   rw[gB L Q hne ((List.mem_cons.1 (hd.1.symm.subset (.head _))).resolve_left hne.symm)]
   exact fj hL (.head _) _ fun m=>kA hL hd' hne hf (hf.1.2.2.1 (aP hp _▸m))⟩
lemma nP{D Q:List (V d)}{p:V d}(hD:O D) (hd:bO D (p :: Q)):let a:=bZ D (p :: Q)
 ao D (a*Y p)/\a.1 p∉ad D a/\
  ad D (a*Y p)=insert (a.1 p) (ad D a)/\ap D (a*Y p) (cC D (p :: Q)):=by
 induction hm:D.idxOf p using Nat.strongRecOn generalizing D with | ind m ih=>
 set a:=bZ D (p :: Q);have hP:=hD.perm hd.1;have hpD:=hd.1.symm.subset (.head _)
 have hf:=gC hD hd;have ha1:a⁻¹.1 (a.1 p)=p:=by simp
 have hpos:a.1 p∈aa D:=a7 hd.1.symm▸(kn hP (kx hD hd)).1
 have hiv:=jW hD (hf.1.1.c6 hD) hpD (aH.1 hpos).1
 refine⟨?_,fun h=>be (hD.1 p hpD) (ha1▸(aw.1 h).2),hiv,
  fun _ m=>insert_subset_iff.2 ⟨aw.2 ⟨hpos,by
   change -((bJ (p :: Q))⁻¹.1 (a⁻¹.1 (a.1 p)))∈posRoots d
   rw[ha1,((iB hP hd.2).1 p Q rfl).1,neg_neg]
   exact kw hP hd.2⟩,hf.1.2.2.1⟩ (hiv▸m)⟩
 rcases D with _ | ⟨g,L⟩;· cases hd.1.nil_eq
 by_cases gp:g=p
 · subst g;cases hd.2 with | cons hQ d0=>
   simpa[a,hY,<-lO (hD.aF (.head _)) (hV hP d0) (jp hD.tail ⟨hd.1.cons_inv,hQ⟩)] using
    (fZ hD (gC hD.tail ⟨hd.1.cons_inv,hQ⟩).1.1).1
 · have hp:=(List.perm_append_singleton g L).symm
   have pL:=(List.mem_cons.1 hpD).resolve_left (Ne.symm gp)
   have hd':bO (L ++ [g]) (p :: Q):=⟨hp.symm.trans hd.1,hd.2⟩
   obtain⟨hs',_,_,hl'⟩:=ih _ (by subst m;simp[List.idxOf_cons_ne _ gp,List.idxOf_append_of_mem pL])
    hD.rotate hd' rfl
   rw[show a*Y p=Y g*(bZ (L ++ [g]) (p :: Q)*Y p) by simp only[a,gB L Q gp pL,mul_assoc]]
   exact(bg hD (fj hD (.head _) _ fun h=>
    kA hD hd' gp (gC hD.rotate hd') (hl' (aP hp _▸h)))).2
    (by rwa[fz])
lemma l6{u:Type*}{D:List (V d)}(hD:O D){S:Finset u}{f:u->V d}
 (hf:∀ x∈S,aB D (f x)) {y:V d} (hy:y∈D):
 aB D (∑ x∈S,f x)/\ag D (∑ x∈S,f x) y=∑ x∈S,ag D (f x) y:=by
 induction S using Finset.induction_on with
 | empty=>exact⟨⟨0,by simp⟩,by simpa using eT hD 0 (az hy) hy⟩
 | @insert a s na ih=>
  obtain⟨is,zs⟩:=ih fun x=>hf x ∘ mem_insert_of_mem;have ia:=hf a (mem_insert_self a s)
  simp only[sum_insert na];exact⟨by simpa using jX ia (dc (-1) is),by rw[cm hD ia is hy,zs]⟩
lemma l7{p:V d}{Q:List (V d)}(hP:O (p :: Q)) (hd:df (p :: Q)) {v:V d} (hv:aB (p :: Q) v):
 ag (p :: Q) ((bJ (p :: Q))⁻¹.1 v) ((p :: Q).getLast (List.cons_ne_nil p Q))=
  -ag (p :: Q) v p:=by
 obtain⟨h1,_,h3⟩:=(iB hP hd).1 p Q rfl
 set qf:=(p :: Q).getLast (List.cons_ne_nil p Q);have hqf:qf∈p :: Q:=List.getLast_mem _
 set pr:=(bJ (p :: Q))⁻¹
 have hprs {r} (hr:r∈p :: Q):=kk hP (fun _ h=>h) ((ar _).inv_mem (jo fun _ h=>h)) (az hr)
 have hzs:=l6 hP (S:=(p :: Q).toFinset) (f:=fun x=>x) (fun _ h=>az (List.mem_toFinset.1 h)) hqf
 conv_lhs=>rw[cw hP hv]
 rw[map_sum,sum_congr rfl fun _ _=>map_zsmul pr.1 _ _,
  (l6 hP (fun _ h=>dc _ (hprs (List.mem_toFinset.1 h))) hqf).2,
  List.toFinset_cons,sum_insert (mt List.mem_toFinset.1 hP.a8),
  eT hP _ (hprs (.head _)) hqf,h1,
  show (p :: Q).sum=∑ r∈(p :: Q).toFinset,r by simpa using (List.sum_toFinset id hP.nodup).symm,
  gX hP hzs.1 hqf,hzs.2,sum_eq_single qf
   (fun r hr ne=>by simp[ci hP (List.mem_toFinset.1 hr) hqf,ne.symm])
   (fun m=>(m (List.mem_toFinset.2 hqf)).elim),ci hP hqf hqf,if_pos rfl,
  sum_eq_zero fun r hr=>by
   have m:=List.mem_toFinset.1 hr;obtain⟨s,hs,hns,he⟩:=h3 r m
   rw[eT hP _ (hprs (.tail _ m)) hqf,he,ci hP hs hqf,
    if_neg fun(e:qf=s)=>hns (e▸List.getLast?_eq_some_getLast _),mul_zero]];ring
lemma nS{D:List (V d)}(hD:O D){a b:ae d}: gA D a b↔∃ P,bO D P/\a=bZ D P/\b=cC D P:=⟨by
  induction hk:D.length generalizing D a b with
  | zero=>
   cases List.eq_nil_of_length_eq_zero hk
   exact fun h=>⟨[],⟨.refl _,.nil⟩,(fr a).1 h.1.1,(fr b).1 h.1.2.1⟩
  | succ k ihk=>
   induction hN:(ad D a).card+(ad D b).card using Nat.strongRecOn generalizing D a b with
   | ind N ihN=>
    intro hfl;rcases D with _ | ⟨g,L'⟩;· cases hk
    obtain⟨⟨hsa,hsb,hle,hch⟩,hdisj⟩:=hfl
    have hp:=(List.perm_append_singleton g L').symm;have hL':=hD.tail
    have hgd:=hD.aF (.head _);have hgn:=hD.a8
    by_cases hga:g∈ad (g :: L') a
    · have hgb:=hle hga;have hfl':=(l3 hD hga hgb).1 ⟨⟨hsa,hsb,hle,hch⟩,hdisj⟩
      obtain⟨P,hP,hae,hbe⟩:=ihN _ (by
       rw[<-aP hp,<-aP hp];subst N
       linarith[fJ hD (.head _) a hga,
        fJ hD (.head _) b hgb]) hD.rotate (by simpa using hk) rfl hfl'
      rcases P with _ | ⟨p,Q⟩;· have:=hP.1.length_eq;simp at this
      have hgp:g≠p:=fun e=>by
       cases e;set a':=Y g*a;set b':=Y g*b
       have hPs:=hD.rotate.perm hP.1;have haQ:a'∈ar Q:=hae▸kx hD.rotate hP
       have hbe':b'⁻¹.1 g=(bJ (g :: Q))⁻¹.1 (a'⁻¹.1 g):=by rw[hbe,cC,<-hae,mul_inv_rev];rfl
       obtain⟨hag,hzg⟩:=kn hPs ((ar Q).inv_mem haQ)
       have hbg:=(dB hPs ((ar _).inv_mem (fb hP.1▸
        a5 _ b' hD.rotate hfl'.1.2.1)) (aT hPs (.head _))).resolve_right fun hn=>
         lK hD (.head _) b hgb (aw.2 ⟨aT hD (.head _),(aH.1 hn).1⟩)
       linarith[bn hPs hbg (List.getLast_mem (List.cons_ne_nil g Q)),hbe'▸l7 hPs hP.2 (af hag)]
      have hd0:bO (g :: L') (p :: Q):=⟨hp.trans hP.1,hP.2⟩
      have hpL:=(List.mem_cons.1 (hd0.1.symm.subset (.head _))).resolve_left hgp.symm
      have ca:=gB L' Q hgp hpL
      exact⟨p :: Q,hd0,by
       rw[ca,<-hae,fz],
       by rw[cC,ca,mul_assoc,<-cC,<-hbe,fz]⟩
    have hgb:g∈ad (g :: L') b:=by_contra fun hnb=>disjoint_left.1 hdisj
     (br hD hga▸mem_insert_self _ _) (br hD hnb▸mem_insert_self _ _)
    have hbW:=a5 _ b hD hsb
    obtain⟨h,hh,hm0⟩:=ii hD (nonempty_iff_ne_empty.2 fun he=>
     hga ((by
      simpa[<-mul_assoc] using congrArg (b* ·) (ij hD
      ((ar _).mul_mem ((ar _).inv_mem hbW) (a5 _ a hD hsa)) he):a=b)▸hgb))
    obtain⟨hd,hle_bh⟩:=lX hD hbW hle hh (by
     rw[show a⁻¹.1 (b.1 h)=(b⁻¹*a)⁻¹.1 h by rw[mul_inv_rev,inv_inv];rfl];exact(aw.1 hm0).2)
    set b₁:=b*Y h
    have hsb₁:=nH hD hsa hsb hle hdisj hh hd fun _ hh' hd' hl'=>
     lY hD ⟨hsa,hsb,hle,hch⟩ hh' hh hd' hd hl' hle_bh
    have hle_b₁:ap (g :: L') b₁ b:=fun _ m=>mem_of_mem_erase (dt hD hbW hh hd▸m)
    have hlb₁:cR (g :: L') a b₁:=⟨hsa,hsb₁,hle_bh,fun u v su au ub sv av vb=>
     hch u v su au (ub.trans hle_b₁) sv av (vb.trans hle_b₁)⟩
    have hpg_b:pos g∈ah (g :: L') b:=by
     by_cases hgb₁:g∈ad (g :: L') b₁
     · obtain⟨x,hx⟩:(ah (g :: L') a∩ah (g :: L') b₁).Nonempty:=by_contra fun he=>by
        have hbm:=gW hD hbW hh hd
        obtain⟨P₁,hP₁,hae₁,hbe₁⟩:=ihN _ (by
         subst N;rw[dt hD hbW hh hd,card_erase_of_mem hbm]
         have:=card_pos.2 ⟨_,hbm⟩;omega) hD hk rfl
         ⟨hlb₁,disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 he)⟩
        have hPr:=hP₁.reverse hD
        have hact (z):a⁻¹.1 (b₁.1 z)=(bJ P₁.reverse)⁻¹.1 z:=by
         have ri (L:List (V d)):(bJ L.reverse)⁻¹=bJ L:=by
          induction L with | nil=>simp[bJ] | cons r M ih=>
           simp only[bJ,List.reverse_cons,List.map_append,List.prod_append,List.map_cons,
            List.map_nil,List.prod_cons,List.prod_nil,mul_one,mul_inv_rev,gU] at ih ⊢;rw[ih]
         rw[ri,hbe₁,cC,<-hae₁];change(a⁻¹*(a*bJ P₁)).1 z=_;simp[<-mul_assoc]
        rcases hre:P₁.reverse with _ | ⟨h',tR⟩
        · cases(List.reverse_eq_nil_iff.1 hre▸hPr.1).eq_nil
        have hPrs:O (h' :: tR):=hre▸hD.perm hPr.1;have hch':df (h' :: tR):=hre▸hPr.2
        obtain⟨ha0,ha1,_⟩:=(iB hPrs hch').1 h' tR rfl
        have hh'm:=hPr.1.symm.subset (hre.symm▸List.Mem.head _);have hhd:=hD.aF hh
        by_cases hhh':h=h'
        · subst h';refine(mem_erase.1 (dt hD hbW hh hd▸
           hle_bh (aw.2 ⟨(aw.1 hbm).1,?_⟩))).1 rfl
          change -(a⁻¹.1 (-(b.1 h)))∈posRoots d
          rw[show -(b.1 h)=b₁.1 h by
           change _=b.1 ((Y h).1 h);simp[b5 hhd,
           bI hhd],hact,hre,ha0,neg_neg];exact kw hPrs hch'
        · cases hch' with | cons _ hdh'=>
          have hhm:=(List.mem_cons.1 (hre▸hPr.1.subset hh)).resolve_left hhh'
          rcases tR with _ | ⟨q',R'⟩;· cases hhm
          have hbh':b.1 h'=b₁.1 (ac h h'):=by
           have eb:b=b₁*Y h:=by simp[b₁,mul_assoc,dn]
           rw[<-b5 hhd,eb];rfl
          obtain⟨hd',hl'⟩:=lX hD hbW hle hh'm <| bv.2 ⟨by
            rw[e7,e8,neg_neg,a⁻¹.2,b.2];exact hD.aF hh'm,by
            rw[hbh']
            by_cases eq:h=q'
            · subst q';rw[ac,aL,show dot h' h= -1 by simpa using hdh' h (.head _)]
              simp only[neg_smul,one_smul,sub_neg_eq_add,map_add,hact,hre,ha0,ha1 h R' rfl,
               List.sum_cons,show -(-(h'+(h+R'.sum))+h')=h+R'.sum by abel]
              simpa using kv hPrs.tail.1 (List.cons_ne_nil h R')
            · rw[ac,aL,show dot h' h=0 by simpa[Ne.symm eq] using hdh' h hhm]
              simp only[zero_smul,sub_zero,hact,hre,ha0,neg_neg]
              exact kv hPrs.1 (List.cons_ne_nil h' _)⟩
          exact hhh' (lY hD ⟨hsa,hsb,hle,hch⟩ hh hh'm hd hd' hle_bh hl')
       obtain⟨hxa,hxb₁⟩:=mem_inter.1 hx;have hxap:=cJ hD a hxa
       have hxb_of {y} (hy:y∈ah (g :: L') b₁) (hne:y≠x):y∈ah (g :: L') b:=
        by_contra fun ny=>hne <| Finset.card_le_one.1 (by
         have h1:=card_sdiff_add_card_inter (ah (g :: L') b₁) (ah (g :: L') b)
         rw[inter_comm] at h1;linarith[nO hD hsb hh hd hsb₁,g7 hD b,
          g7 hD b₁,card_sdiff_add_card_inter (ah (g :: L') b) (ah (g :: L') b₁)])
         _ (mem_sdiff.2 ⟨hy,ny⟩) _ (mem_sdiff.2 ⟨hxb₁,disjoint_left.1 hdisj hxa⟩)
       have hxa':=(mem_insert.1 (br hD hga▸hxa)).resolve_left fun e=>by
        linarith[(eo hD hsb₁ (.head _)).1 (e▸hxb₁) g hgb₁,fW hD]
       set K:=a9 (g :: L') x;have xap':=bz.1 (cJ hL' a hxa')
       obtain⟨hK,hKlen,_⟩:=cq hD hxap;obtain⟨eK,heK,_,hphiK⟩:=kl hD hxap
       have hg0:=aT hD (.head _)
       obtain⟨Ks,hKe,hcx⟩:∃ Ks,K=g :: Ks/\(pos g∈ah K (aD K b₁)->aV (g :: L') x (pos g)):=
        xap'.elim (fun⟨r,hr,e⟩=>⟨L'.erase r,by
         simp[K,e,it,List.erase_cons_tail,show g≠r from fun q=>hgn (q▸hr)],
         fun _=>e▸(d7 hD (.tail _ hr) (bc.2 hg0)).2 (.inr
          (bc.2 (aT (hD.sublist List.erase_sublist)
           (by simp[List.erase_cons_tail,show g≠r from fun q=>hgn (q▸hr)]))))⟩)
        fun⟨c,hv,e⟩=>⟨_,e▸es hD hv,fun hpgK=>e▸if h0:dot g c=0 then
         let ⟨s1,c1⟩:=fZ hD ((bh hD hga).1 hsa)
         ⟨_,s1,c1▸mem_insert_of_mem (mem_image.2 ⟨pos c,e▸hxa',
          jm hD (bc.2 hv) fun _ q=>pos.inj q▸h0⟩),c1▸mem_insert_self _ _⟩
        else by
         obtain⟨⟨hlk,hpe⟩,hstep⟩:=nN hD hv (by
          have:=kq hD hv
          have:=kp hg0 (cu (fun _=> .tail g) hv);omega)
         exact(disjoint_left.1 hdisj hxa (e▸hstep hsb hgb (hle_b₁ (dS hD (e▸hxb₁)))
          (hxb_of ((heK b₁ hsb₁ hxb₁ _ (e.symm▸hlk)).2 (by rw[hphiK];subst e;rwa[hpe]))
           (e.symm▸((cQ hD).1 hlk).1)))).elim⟩
       have hK':O (g :: Ks):=hKe▸hK
       obtain⟨PK,hPK,haK,hbK⟩:=ihk hK (by omega)
        ⟨lU hD hxap hlb₁ hxa hxb₁,disjoint_left.2 fun z za zb=>by
         obtain⟨y,ey⟩:=eK.surjective ⟨z,cJ hK _ za⟩
         have ez:(eK y).1=z:=congrArg Subtype.val ey
         exact disjoint_left.1 hdisj ((heK a hsa hxa y.1 y.2).2 (ez▸za))
          (hxb_of ((heK b₁ hsb₁ hxb₁ y.1 y.2).2 (ez▸zb)) ((cQ hD).1 y.2).1)⟩
       rcases PK with _ | ⟨pK,QK⟩;· cases hKe.symm.trans hPK.1.eq_nil
       have hPK':bO (g :: Ks) (pK :: QK):=hKe▸hPK
       obtain rfl:g=pK:=by_contra fun ne=>hga <| aw.2 ⟨hg0,(aw.1 (a6 hK a▸
        show g∈ad K (aD K a) by have h:=(iC hK' hPK').2 ne;rwa[<-hKe,<-haK] at h)).2⟩
       have hpgK:pos g∈ah K (aD K b₁):=by
        cases hPK'.2 with | cons hQK _=>
        have h:pos g∈ah (g :: Ks) (cC (g :: Ks) (g :: QK)):=by
         rw[ky hK' hPK',(fZ hK' (gC hK'.tail ⟨hPK'.1.cons_inv,hQK⟩).1.2.1).2]
         exact mem_insert_self _ _
        rwa[<-hKe,<-hbK] at h
       have hgx:pos g≠x:=fun e=>hga (dS hD (e.symm▸hxa))
       exact hxb_of ((heK b₁ hsb₁ hxb₁ _ ((cQ hD).2 ⟨hgx,hcx hpgK⟩)).2 (by
        rwa[hphiK,(jl hD hxap).1 g (aT hK (by change g∈K;rw[hKe];exact .head _)) (hcx hpgK)])) hgx
     · rw[bA hD hgb,(lP hD hbW hh hd hgb hgb₁).2,(ko hD ((bh hD hgb₁).1 hsb₁)).2]
       exact mem_image.2 ⟨neg g,mem_insert_self _ _,by simp[aj]⟩
    set b':=Y g*b;have hbe:b=Y g*b':=by simp[b',<-mul_assoc,dn]
    obtain⟨y,hy,ey⟩:=mem_image.1 (bA hD hgb▸hpg_b)
    have hsb':=l5 hD ((bg hD hgb).1 hsb)
     (fh hgd (show aj g y=aj g (neg g) by simpa[aj] using ey)▸hy)
    have hsa':=(bh hD hga).1 hsa;have aW:=(hsa'.c6 hL');have bW:=(hsb'.c6 hL')
    obtain⟨hle',h0a⟩:=(fA hD aW bW).1 (hbe▸hle)
    obtain⟨P',hP',hae,hbe'⟩:=ihk hL' (Nat.succ.inj hk)
     ⟨jn ⟨hsa,hsb,hle,hch⟩ hsa' hsb' hle' (Y g* ·) (fun su au ub=>let uW:=su.c6 hL'
       ⟨(fZ hD su).1,(fA hD aW uW).2 ⟨au,h0a⟩,hbe.symm▸(hZ hD uW bW).2 ub⟩)
      (fun su _ _ sv _ _=>(hZ hD ((su.c6 hL')) ((sv.c6 hL'))).1),
      (l4 hD hsa' hsb' h0a).1 (hbe▸hdisj)⟩
    have hdf:bO (g :: L') (g :: P'):=by
     rcases P' with _ | ⟨p₀,Q'⟩;· exact⟨hP'.1.cons g,iA g⟩
     have hp₀:=hP'.1.symm.subset (.head _)
     have hgp0:dot g p₀= -1:=(hD.e9 (.head _) (.tail _ hp₀)
      fun e=>hgn (e▸hp₀)).resolve_left fun h0=>by
      obtain⟨su₂,na,iv₂,lu₂⟩:=nP hL' hP'
      rw[<-hae] at su₂ na iv₂ lu₂;rw[<-hbe'] at lu₂
      have uW:=su₂.c6 hL';have ie {u}:=eW hD (w:=u)
      have hfix {u} (hu:u∈ar L') (h0u:∀ c∈ad L' u,dot g c=0):u.1 g=g:=by
       induction hn:(ad L' u).card generalizing u with
       | zero=>simp[ij hL' hu (card_eq_zero.1 hn)]
       | succ m ih=>
        obtain⟨r,hr,ru⟩:=ii hL' (card_pos.1 (by rw[hn];exact m.succ_pos))
        have rg:=h0u r ru
        have h2:=congrArg (Y r).1 <| ih ((ar L').mul_mem (cI hr) hu) (fun _ hv=>by
         obtain⟨δ,hc,rfl⟩:=mem_image.1 (dD hL' hr u ru▸hv)
         rw[ac,d9,cY,rg,h0u δ (mem_of_mem_erase hc),mul_zero,sub_zero])
         (by linarith[fJ hL' hr u ru])
        rw[show (Y r).1 ((Y r*u).1 g)=u.1 g by
         change((Y r*Y r)*u).1 g=_;simp[dn],b5 (hL'.aF hr)] at h2
        simpa[ac,aL r g,rg] using h2
      exact(hch _ _ (fZ hD hsa').1 ((fA hD aW aW).2 ⟨ap.refl _ _,h0a⟩)
       (hbe.symm▸(hZ hD aW bW).2 hle')
       ((bh hD (eX hD uW)).2 su₂)
       (fun _ m=>ie uW▸iv₂▸mem_insert_of_mem (ie aW▸m))
       (hbe.symm▸(fA hD uW bW).2 ⟨lu₂,fun _ m=>(mem_insert.1 (iv₂▸m)).elim
        (fun e=>by rw[e,<-hfix aW h0a,a.2,h0]) (h0a _)⟩)).elim
       (fun h=>eX hD uW (h (fj hD (.head _) a hga)))
       fun h=>na (((fA hD uW aW).1 h).1 (iv₂▸mem_insert_self _ _))
     refine⟨hP'.1.cons g,.cons hP'.2 fun q hq=> ?_⟩
     by_cases e:p₀=q;· subst q;simpa using hgp0
     have qm:=hP'.1.symm.subset hq
     simpa[e] using (hD.e9 (.head _) (.tail _ qm) fun h=>hgn (h▸qm)).resolve_right fun m1=>by
      have hPs:=hL'.perm hP'.1;have sr:=kw hPs hP'.2
      have hd2:dot g (p₀ :: Q').sum<= -2:=(show (p₀ :: Q').sum=∑ z∈(p₀ :: Q').toFinset,z by
       simpa using (List.sum_toFinset id hPs.nodup).symm)▸lL
       (List.mem_toFinset.2 (.head _)) (List.mem_toFinset.2 hq) e hgp0 m1 fun z hz=>by
        have m:=hP'.1.symm.subset (List.mem_toFinset.1 (mem_of_mem_erase (mem_of_mem_erase hz)))
        exact hD.fa (.head _) (.tail _ m) fun q=>hgn (q▸m)
      rcases gc hgd (bv.1 sr).1 (fun q=>by rw[<-q,hgd] at hd2;omega)
       (fun q=>be sr (q▸hD.1 g (.head _))) with h | h | h<;>omega
    exact⟨_,hdf,by rw[hY,hae],by rw[ky hD hdf,<-hbe',<-hbe]⟩,
  fun⟨_,hP,ha,hb⟩=>ha▸hb▸gC hD hP⟩
lemma l8{P:List (V d)}(hP:O P)(hd:df P){u:V d}
 (hu:u∈P) (hnh:P.head? ≠some u) (hnl:P.getLast? ≠some u):
 ∃ x∈P,∃ y∈P,x≠y/\dot u x= -1/\dot u y= -1/\dot x y=0:=by
 induction hd with
 | nil=>cases hu
 | @cons a Q hQ hda ih=>
  have huQ:=(List.mem_cons.1 hu).resolve_left fun e=>hnh (by simp[e])
  by_cases hqh:Q.head? =some u
  · rcases Q with _ | ⟨b,_ | ⟨c,R⟩⟩;· cases hqh
    · simp at hqh hnl;exact(hnl hqh).elim
    obtain rfl:b=u:=by simpa using hqh
    cases hQ with | cons _ hdu=>
    exact⟨a,.head _,c,by
     simp,fun e=>hP.a8 (by simp[e]),
     by rw[aL];simpa using hda b (.head _),by simpa using hdu c (.head _),
     (hV hP hda c (.head _)).2⟩
  · obtain⟨x,hx,y,hy,hxy,h1,h2,h3⟩:=ih hP.tail huQ hqh
     (by rcases Q with _ | _;cases huQ;simpa using hnl)
    exact⟨x,.tail _ hx,y,.tail _ hy,hxy,h1,h2,h3⟩
lemma nT{D:List (V d)}(hD:O D):iy D=
 if D.length<=1 then 1 else if 2<= D.length/\∃ P,bO D P then 2 else 0:=by
 let _:=Fintype.ofFinite (ae d)
 have hce (S:Finset (ae d × ae d)) (h1:∀ P,bO D P->(bZ D P,cC D P)∈S)
  (h2:∀ x∈S,∃ P,bO D P/\(bZ D P,cC D P)=x):iy D=S.card:=by
  rw[iy,Nat.card_eq_fintype_card,Fintype.card_subtype];congr 1;ext⟨a,b⟩
  simp only[mem_filter,mem_univ,true_and,nS hD]
  exact⟨fun⟨P,hP,ha,hb⟩=>ha▸hb▸h1 P hP,
   fun m=>let ⟨P,hP,e⟩:=h2 _ m;⟨P,hP,(Prod.mk.inj e).1.symm,(Prod.mk.inj e).2.symm⟩⟩
 split_ifs with h1 hp
 · obtain⟨P₀,h0,hu⟩:∃ P₀,bO D P₀/\∀ P,bO D P->P=P₀:=by
    rcases D with _ | ⟨g,_ | _⟩
    exacts[⟨[],⟨.refl _,.nil⟩,fun _ h=>h.1.nil_eq.symm⟩,
     ⟨[g],⟨.refl _,iA g⟩,fun _ h=>List.perm_singleton.1 h.1.symm⟩,by simp at h1]
   exact(hce {(bZ D P₀,cC D P₀)} (fun P h=>by simp[hu P h])
    fun _ m=>⟨P₀,h0,(mem_singleton.1 m).symm⟩).trans (card_singleton _)
 · obtain⟨h2,P,hP⟩:=hp
   refine(hce {(bZ D P,cC D P),(bZ D P.reverse,cC D P.reverse)} (fun Q hQ=>by
    have eq:Q=P\/Q=P.reverse:=by
     have ceq {A B:List (V d)} (hA:df A) (hB:df B) (p:A.Perm B) (hh:A.head? =B.head?):A=B:=by
      induction hA generalizing B with
      | nil=>exact p.nil_eq
      | @cons r R₁ _ d₁ ih=>
       cases hB with
       | nil=>cases p.symm.nil_eq
       | @cons s R₂ hR₂ d₂=>
        obtain rfl:r=s:=by simpa using hh
        refine congrArg (r :: ·) (ih hR₂ p.cons_inv ?_)
        rcases R₁ with _ | ⟨a,_⟩;· rw[p.cons_inv.nil_eq]
        rcases R₂ with _ | ⟨b,_⟩;· cases p.cons_inv.symm.nil_eq
        have h:=d₁ b (p.cons_inv.symm.subset (.head _))
        rw[show dot r b= -1 by simpa using d₂ b (.head _)] at h;split_ifs at h with e;exact e
     rcases Q with _ | ⟨r,Q₁⟩;· exact .inl (hQ.1.symm.trans hP.1).nil_eq
     by_cases hh:P.head? =some r;· exact .inl (ceq hQ.2 hP.2 (hQ.1.symm.trans hP.1) hh.symm)
     by_cases hl:P.getLast? =some r
     · exact .inr (ceq hQ.2 (hP.reverse hD).2 (hQ.1.symm.trans (hP.reverse hD).1) (by simp[hl]))
     cases hQ.2 with | cons _ hd=>
     obtain⟨x,hx,y,hy,xy,d1,d2,_⟩:=l8 (hD.perm hP.1) hP.2
      (hP.1.subset (hQ.1.symm.subset (.head _))) hh hl
     have hq {z} (hz:z∈P) (z1:dot r z= -1):Q₁.head? =some z:=by
      have h:=hd z ((List.mem_cons.1 (hQ.1.subset (hP.1.symm.subset hz))).resolve_left
       fun e=>by rw[<-e,hD.aF (hP.1.symm.subset hz)] at z1;omega)
      rw[z1] at h;split_ifs at h with e;exact e
     exact(xy (Option.some.inj ((hq hx d1).symm.trans (hq hy d2)))).elim
    rcases eq with rfl | rfl<;>simp)
    fun _ m=>(mem_insert.1 m).elim (fun e=>⟨P,hP,e.symm⟩)
     fun m'=>⟨_,hP.reverse hD,(mem_singleton.1 m').symm⟩).trans (card_pair fun e=> ?_)
   have hPl:2<= P.length:=hP.1.length_eq▸h2;rcases hPe:P with _ | ⟨p,Q⟩;· simp[hPe] at hPl
   rcases hre:P.reverse with _ | ⟨q,R⟩;· simpa[hPe] using congrArg List.length hre
   have pq:p≠q:=fun q0=>by
    rcases Q with _ | ⟨a,Q'⟩;· simp[hPe] at hPl
    exact(hD.perm (hPe▸hP.1)).a8 (q0▸List.mem_of_getLast?
     (by simpa[hPe,<-List.head?_reverse] using congrArg List.head? hre))
   have ne (m):∀ {M},M.idxOf p+M.idxOf q=m->O M->bO M (p :: Q)->
    bO M (q :: R)->bZ M (p :: Q)≠bZ M (q :: R):=by
    induction m using Nat.strongRecOn with | ind m ih=>
    rintro(_ | ⟨g,L⟩) hm hM d1 d2;· cases d1.1.nil_eq
    by_cases gp:g=p;· subst g;exact fun h=>(iC hM d1).1 (h.symm▸(iC hM d2).2 pq) rfl
    by_cases gq:g=q;· subst g;exact fun h=>(iC hM d2).1 (h▸(iC hM d1).2 pq.symm) rfl
    have pL:=(List.mem_cons.1 (d1.1.symm.subset (.head _))).resolve_left (Ne.symm gp)
    have qL:=(List.mem_cons.1 (d2.1.symm.subset (.head _))).resolve_left (Ne.symm gq)
    have pr:=List.perm_append_singleton g L;rw[gB L _ gp pL,gB L _ gq qL]
    exact fun h=>ih _ (by
     subst hm;simp[List.idxOf_cons_ne,gp,gq,List.idxOf_append_of_mem,pL,qL];omega)
     rfl hM.rotate ⟨pr.trans d1.1,d1.2⟩ ⟨pr.trans d2.1,d2.2⟩ (mul_left_cancel h)
   exact ne _ rfl hD (hPe▸hP) (hre▸hP.reverse hD) (by simpa[<-hre,hPe] using congrArg Prod.fst e)
 · exact(hce ∅ (fun P h=>(hp ⟨by omega,P,h⟩).elim) fun _ m=>by cases m).trans card_empty
lemma jq{K D:List (V d)}(hs:∀ x∈K,x∈D):aG K⊆aG D:=
 fun _ hz=>(bz.1 hz).elim (fun⟨r,hr,e⟩=>e▸cn.2 (hs r hr)) fun⟨_,hu,e⟩=>e▸bc.2 (cu hs hu)
lemma nU{D:List (V d)}(hD:O D): lQ (aG D) (aV D)↔
  ∀ A⊆D.toFinset,A.Nonempty->(∀ x∈A,∀ y∈D,y∉A->dot x y=0)->A=D.toFinset:=
 ⟨fun hc A hA ⟨r₀,hr₀⟩ hsep=>Subset.antisymm hA fun s hs=>by
  have hsp {u} (hu:u∈aa D):u∈aa (D.filter (· ∈A))\/u∈aa (D.filter (· ∉A)):=by
   induction hn:(wt u).natAbs using Nat.strongRecOn generalizing u with | ind n ih=>
   by_cases hm:u∈D
   · exact(em (u∈A)).imp (fun h=>aT (hD.sublist List.filter_sublist) (by simp[hm,h]))
      fun h=>aT (hD.sublist List.filter_sublist) (by simp[hm,h])
   obtain⟨r,hr,hdr,hsr⟩:=ic hD hu hm
   have step (Q:V d->Prop) [DecidablePred Q] (hQ:∀ x∈D,Q x-> ¬Q r->dot r x=0)
    (h:u-r∈aa (D.filter (Q ·))):u∈aa (D.filter (Q ·)):=by
    have hK:=hD.sublist (List.filter_sublist (p:=(Q ·)))
    have hd1:dot r (u-r)= -1:=by rw[d9,hdr,hD.aF hr];omega
    exact(em (Q r)).elim (fun q=>by simpa using dG (aT hK (by simp[hr,q])) h hd1) fun nr=>by
      linarith[kr hK (fun x hx=>hQ x (List.mem_filter.1 hx).1
      (by simpa using (List.mem_filter.1 hx).2) nr) h]
   exact(ih _ (by
    have:=(bv.1 (aH.1 hsr).1).2;have:=(bv.1 (hD.1 r hr)).2
    have:wt (u-r)=wt u-wt r:=by simp[sub_eq_add_neg,dK,eQ]
    omega) hsr rfl).imp
    (step (· ∈A) fun x _ xa nr=>aL x r▸hsep x xa r hr nr)
    (step (· ∉A) fun x hx nx nnr=>hsep r (not_not.1 nnr) x hx nx)
  have hcr {M:List (V d)} {x y} (hM:O M) (ho:∀ a∈A,∀ b∈M,b∉A->dot a b=0)
   (hx:x∈aG (M.filter (· ∈A))) (hy:y∈aG (M.filter (· ∉A))):aV M x y:=by
   induction hn:cB M x using Nat.strongRecOn generalizing M x y with | ind n ih=>
   rcases bz.1 hx with ⟨r,hr,rfl⟩ | ⟨u,hu,rfl⟩
   · have ⟨rM,rA⟩:r∈M/\r∈A:=by simpa using hr
     exact(d7 hM rM (jq List.filter_sublist.subset hy)).2 (.inr (jq (fun z hz=>by
       have ⟨zM,zn⟩:z∈M/\z∉A:=by simpa using hz
       exact(List.mem_erase_of_ne fun e=>zn (by rwa[e])).2 zM) hy))
   rcases M with _ | ⟨g,L⟩;· simp[dY] at hu
   have hu0:=cu List.filter_sublist.subset hu
   have hsig (Q:V d->Prop) [DecidablePred Q] (hQ:∀ a∈L,Q a-> ¬Q g->dot g a=0) {z}
    (hz:z∈aG ((g :: L).filter (Q ·))):aj g z∈aG ((L ++ [g]).filter (Q ·)):=by
    have hK:=hM.sublist (List.filter_sublist (p:=(Q ·)).cons_cons g)
    rw[List.filter_cons] at hz;rw[List.filter_append,List.filter_cons,List.filter_nil]
    split_ifs at hz ⊢ with qg
    · exact fg (List.perm_append_singleton g _).symm▸(fw hK (.head _)).2 hz
    · rw[List.append_nil,jm hK hz fun _ e=>kr hK.tail
       (fun a ha=>hQ a (List.mem_filter.1 ha).1 (by simpa using (List.mem_filter.1 ha).2)
        (by simpa using qg)) (bc.1 (e▸hz))];exact hz
   exact(eV hM (bc.2 hu0) (jq List.filter_sublist.subset hy)).2 (ih _ (hn▸er hM hu0) hM.rotate
     (fun a ha b hb=>ho a ha b ((List.perm_append_singleton g L).subset hb))
     (hsig (· ∈A) (fun a _ aA ng=>aL a g▸ho a aA g (.head _) ng) (bc.2 hu))
     (hsig (· ∉A) (fun a ha na nng=>ho g (not_not.1 nng) a (.tail _ ha) na) hy) rfl)
  have he:=hc (aG (D.filter (· ∈A))) (jq List.filter_sublist.subset)
   ⟨neg r₀,cn.2 (by simp[List.mem_toFinset.1 (hA hr₀),hr₀])⟩
   fun _ hx _ hy ny=>hcr hD hsep hx <| (bz.1 hy).elim (fun⟨r,hr,e⟩=>e▸cn.2 (by
     simp[hr,show r∉A from fun m=>ny (e▸cn.2 (by simp[hr,m]))]))
    fun⟨_,hu,e⟩=>e▸bc.2 ((hsp hu).resolve_left fun m=>ny (e▸bc.2 m))
  have sm:=cn.1 (he.symm▸cn.2 (List.mem_toFinset.1 hs));exact(by simpa using sm:s∈D/\s∈A).2,
  fun ht T hT ⟨x₀,hx₀⟩ hsep=>Subset.antisymm hT fun y hy=>by
   have hiff {r u} (hr:r∈D) (hu:u∈aa D) (hz:ag D u r≠0):neg r∈T↔pos u∈T:=by
    have nc: ¬aV D (neg r) (pos u):=fun c=>hz ((ip hD hr).1 (bc.1
     (((d7 hD hr (bc.2 hu)).1 c).resolve_left (by simp)))).2
    exact⟨fun h=>by_contra fun n=>nc (hsep _ h _ (bc.2 hu) n),
     fun h=>by_contra fun n=>nc (eM (hsep _ h _ (cn.2 hr) n))⟩
   obtain⟨r₀,hr₀,r₀T⟩:∃ r∈D,neg r∈T:=(bz.1 (hT hx₀)).elim
    (fun⟨r,hr,e⟩=>⟨r,hr,e▸hx₀⟩) fun⟨_,hu,e⟩=>
     let ⟨r,hr,p⟩:=ks hD hu;⟨r,hr,(hiff hr hu p.ne').2 (e▸hx₀)⟩
   have hAe:=ht (D.toFinset.filter (neg · ∈T)) (filter_subset _ _)
    ⟨r₀,mem_filter.2 ⟨List.mem_toFinset.2 hr₀,r₀T⟩⟩ fun r hr s hs ns=>by
     have rm:=List.mem_toFinset.1 (mem_filter.1 hr).1;have ne:r≠s:=fun e=>ns (e▸hr)
     refine(hD.e9 rm hs ne).resolve_right fun m1=>ns (mem_filter.2 ⟨List.mem_toFinset.2 hs,?_⟩)
     have rs:=dG (aT hD rm) (aT hD hs) m1
     have hc {a} (ha:a∈D) (m:a=r\/a=s):=hiff ha rs (by
      rw[cm hD (az rm) (az hs) ha]
      rcases m with rfl | rfl<;>simp[ci hD,rm,hs,ne,ne.symm])
     exact(hc hs (.inr rfl)).2 ((hc rm (.inl rfl)).1 (mem_filter.1 hr).2)
   have hneg {r} (hr:r∈D):neg r∈T:=by
    have m:=List.mem_toFinset.2 hr;rw[<-hAe] at m;exact(mem_filter.1 m).2
   exact(bz.1 hy).elim (fun⟨_,hr,e⟩=>e▸hneg hr) fun⟨_,hu,e⟩=>
    let ⟨_,hr,p⟩:=ks hD hu;e▸(hiff hr hu p.ne').1 (hneg hr)⟩
lemma l9(m:Nat):(m+1)*(m+2)/2=m*(m+1)/2+(m+1):=by
 rw[show (m+1)*(m+2)=m*(m+1)+2*(m+1) by ring,Nat.add_mul_div_left _ _ (by omega)]
lemma mc{D P:List (V d)}(hD:O D)(hd:bO D P): (aa D).card=D.length*(D.length+1)/2:=by
 rw[a7 hd.1,hd.1.length_eq];have hR:=hD.perm hd.1;have hc:=hd.2;clear hD hd
 have hcd {L:List (V d)} (hL:O L):(ad L (bJ L)).card=L.length:=by
  induction L with
  | nil=>simp[bJ,dM]
  | cons r M ih=>
   have hW:=jo (D:=M) fun _ m=>m
   change(ad (r :: M) (Y r*bJ M)).card=M.length+1
   rw[dq hL (.head _) _ (eX hL hW),
    card_insert_of_notMem fun m=>let ⟨_,h,e⟩:=mem_image.1 m;km hL (.head _) (aw.1 h).1 e,
    card_image_of_injective _ (Function.Involutive.injective (aM (hL.aF (.head _)))),
    eW hL hW,ih hL.tail]
 induction hc with
 | nil=>simp[dY]
 | @cons p Q hQ hdot ih=>
  rw[<-card_sdiff_add_card_eq_card (cu (fun _=> .tail p)),
   show aa (p :: Q)\aa Q=ad (p :: Q) (bJ (p :: Q)) from ext fun u=>
    ⟨fun h=>let ⟨bp,nQ⟩:=mem_sdiff.1 h
     aw.2 ⟨bp,(aH.1 ((dB hR ((ar _).inv_mem (jo fun _ m=>m)) bp).resolve_left fun hp=>by
       linarith[lt_of_le_of_ne (bn hR bp (.head _)) fun z=>nQ (c3 hR bp z.symm),
        bn hR hp (List.getLast_mem (List.cons_ne_nil p Q)),
        l7 hR (.cons hQ hdot) (af bp)])).1⟩,
     fun h=>mem_sdiff.2 ⟨(aw.1 h).1,fun m=>kz hR
      ⟨.refl _,.cons hQ hdot⟩ (ar Q).one_mem m (by simp[dM]) (by simpa using h)⟩⟩,
   hcd hR,ih hR.tail,List.length_cons,l9,add_comm]
lemma nV{D:List (V d)}(hD:O D)
 (ht:∀ A⊆D.toFinset,A.Nonempty->(∀ x∈A,∀ y∈D,y∉A->dot x y=0)->A=D.toFinset)
 (h2:2<= D.length) (heq:(aa D).card=D.length*(D.length+1)/2):
 ∃ P,bO D P:=by
 suffices D.length*(D.length+1)/2<=(aa D).card/\
  (2<= D.length->(aa D).card=D.length*(D.length+1)/2->∃ P,bO D P)/\
  ∀ a∈D,∃ G⊆aa D,G.card=D.length/\D.sum∈G/\
   ∀ r∈G,ag D r a=1/\∀ x∈D,ag D r x<=1 from this.2.1 h2 heq
 clear h2 heq;induction hn:D.length generalizing D with
 | zero=>simp[List.eq_nil_of_length_eq_zero hn,dY]
 | succ m ih=>
  by_cases hm0:m=0
  · subst hm0;rcases D with _ | ⟨a,_ | _⟩<;>cases hn;have ha:=aT hD (.head _)
    exact⟨card_pos.2 ⟨a,ha⟩,by
     simp,fun x hx=>by
     cases List.mem_singleton.1 hx;simp only[List.sum_cons,List.sum_nil,add_zero]
     exact⟨{a},singleton_subset_iff.2 ha,rfl,mem_singleton_self a,fun _ h=>by
      cases mem_singleton.1 h;exact⟨fW hD,fun _ y=>by
       cases List.mem_singleton.1 y;exact(fW hD).le⟩⟩⟩
  obtain⟨v,hv,hleaf⟩:=lW hD (by rintro rfl;cases hn)
  have hpe:=List.perm_cons_erase hv;set D':=D.erase v;have hvc:=hD.perm hpe
  have hsub:=List.erase_sublist (l:=D) (a:=v).subset;have hD':=hvc.tail;have hnv:=hvc.a8
  have hl':D'.length=m:=by rw[List.length_erase_of_mem hv,hn];rfl
  have sp {z} (hz:z∈D):=aT hD hz
  have hsubF {T} (hT:T⊆D'.toFinset):T⊆D.toFinset:=
   fun _ x=>List.mem_toFinset.2 (hsub (List.mem_toFinset.1 (hT x)))
  obtain⟨u,hu,hvu⟩:∃ u∈D',dot v u= -1:=by_contra fun h=>by
   push Not at h;have he:=congrArg card (ht {v} (by simp[hv]) ⟨v,by simp⟩ fun x hx y hy ny=>by
    cases mem_singleton.1 hx;have yv:y≠v:=fun e=>ny (by simp[e])
    exact(hD.e9 hv hy yv.symm).resolve_right (h y ((List.mem_erase_of_ne yv).2 hy)))
   rw[card_singleton,List.toFinset_card_of_nodup hD.nodup] at he;omega
  have hu0 {x} (hx:x∈D') (ne:x≠u):dot v x=0:=
   (hD.e9 hv (hsub hx) fun e=>hnv (e.symm▸hx)).resolve_right
    fun h=>ne (hleaf _ (hsub hx) _ (hsub hu) h hvu)
  obtain⟨_,ih2,ihG⟩:=ih hD' (fun A hA hne hsep=>Subset.antisymm hA fun y hy=>
   if uA:u∈A then (mem_insert.1 (ht (insert v A) (insert_subset_iff.2 ⟨List.mem_toFinset.2 hv,hsubF
    hA⟩)
    (insert_nonempty v A) (fun x hx z hz nz=>by
     have ze:=(List.mem_erase_of_ne fun(e:z=v)=>nz (by simp[e])).2 hz
     exact(mem_insert.1 hx).elim (fun e=>e▸hu0 ze fun eu=>nz (by simp[eu,uA]))
      fun m=>hsep x m z ze (nz ∘ mem_insert_of_mem)) |>.symm▸hsubF (Subset.refl _)
       hy)).resolve_left
    fun e=>hnv (by rw[<-e];exact List.mem_toFinset.1 hy)
   else (hnv (List.mem_toFinset.1 (hA (ht A (hsubF hA) hne (fun x hx z hz nz=>
    if zv:z=v then zv▸aL v x▸hu0 (List.mem_toFinset.1 (hA hx)) fun e=>uA (e▸hx)
    else hsep x hx z ((List.mem_erase_of_ne zv).2 hz) nz) |>.symm▸List.mem_toFinset.2 hv)))).elim)
     hl'
  have zc' {r} (hr:r∈aa D'):=bT hvc (af hr)
  have zv0 {r} (hr:r∈aa D'):ag D r v=0:=((ip hD hv).1 hr).2
  have zd' {r x} (hr:r∈aa D') (hx:x∈D'):ag D r x=ag D' r x:=
   (cO hD hpe (af (cu hsub hr)) (hsub hx)).symm.trans ((zc' hr).2 x hx)
  have zvr {r x} (hr:r∈aa D') (hx:x∈D): ag D (v+r) x=(if x=v then 1 else 0)+ag D r x:=by
   rw[cm hD (az hv) (af (cu hsub hr)) hx,ci hD hv hx]
  obtain⟨Gu,sGu,cGu,dGu,hGu⟩:=ihG u hu;let Gv:=insert v (Gu.image (v+ ·))
  have sGv:Gv⊆aa D:=insert_subset_iff.2 ⟨sp hv,fun _ h=>by
   obtain⟨r,hr,rfl⟩:=mem_image.1 h;refine dG (sp hv) (cu hsub (sGu hr)) ?_
   rw[cw hD' (af (sGu hr)),gy,
    <-add_sum_erase _ _ (List.mem_toFinset.2 hu),cY,(hGu r hr).1,one_mul,hvu,
    sum_eq_zero fun x hx=>by
     rw[cY,
     hu0 (List.mem_toFinset.1 (mem_of_mem_erase hx)) (mem_erase.1 hx).1,mul_zero],add_zero]⟩
  have hGv:∀ r∈Gv,ag D r v=1/\∀ x∈D,ag D r x<=1:=fun _ h=>
   (mem_insert.1 h).elim (fun e=>e.symm▸⟨by
    simp[ci hD hv hv],fun x hx=>by
    rw[ci hD hv hx];split_ifs<;>omega⟩) fun hm=>by
    obtain⟨r,hr,rfl⟩:=mem_image.1 hm;have sr:=sGu hr
    exact⟨by simp[zvr sr hv,zv0 sr],fun x hx=>if e:x=v then by
     simp[e,zvr sr hv,zv0 sr]
     else by
      have x':=(List.mem_erase_of_ne e).2 hx
      simpa[zvr sr hx,e,zd' sr x'] using (hGu r hr).2 x x'⟩
  have cGv:Gv.card=m+1:=by
   rw[card_insert_of_notMem fun hm=>by
    obtain⟨r,hr,e⟩:=mem_image.1 hm
    have:=(bv.1 (aH.1 (sGu hr)).1).2;simp[add_eq_left.1 e,wt] at this,
    card_image_of_injective _ (add_right_injective v),cGu]
  have hU:aa D'∪Gv⊆aa D:=union_subset (cu hsub) sGv
  have hUc:(aa D'∪Gv).card=(aa D').card+(m+1):=by
   rw[card_union_of_disjoint (disjoint_left.2 fun _ h1 h2=>by linarith[zv0 h1,(hGv _ h2).1]),cGv]
  have dm:D.sum∈Gv:=hpe.sum_eq▸mem_insert_of_mem (mem_image_of_mem _ dGu)
  have:=card_le_card hU;have:=l9 m
  refine⟨by
   change(m+1)*(m+2)/2<=_;omega,fun _ heq=> ?_,fun a ha=>
   if av:a=v then av▸⟨Gv,sGv,cGv,dm,hGv⟩ else by
    have a':=(List.mem_erase_of_ne av).2 ha;obtain⟨Ga,sGa,cGa,dGa,hGa⟩:=ihG a a'
    exact⟨insert D.sum Ga,insert_subset_iff.2 ⟨sGv dm,sGa.trans (cu hsub)⟩,
     by rw[card_insert_of_notMem fun m=>by linarith[zv0 (sGa m),(hGv _ dm).1],cGa],
     mem_insert_self _ _,fun r hr=>(mem_insert.1 hr).elim
      (fun e=>e.symm▸⟨by
       simp[hpe.sum_eq,zvr (sGa dGa) ha,av,zd' (sGa dGa) a',(hGa _ dGa).1],(hGv _ dm).2⟩)
      fun m=>⟨(zd' (sGa m) a').trans (hGa r m).1,fun x hx=>if xv:x=v then by
       simp[xv,zv0 (sGa m)]
       else by have x':=(List.mem_erase_of_ne xv).2 hx;exact(zd' (sGa m) x').trans_le ((hGa r m).2
        x x')⟩⟩⟩
  change(aa D).card=(m+1)*(m+2)/2 at heq
  have hext (Q) (hQ:bO D' Q) (hh:Q.head? =some u):∃ P,bO D P:=
   ⟨v :: Q,hpe.trans (hQ.1.cons v),.cons hQ.2 fun q hq=>by
    simp only[hh,Option.some.injEq];split_ifs with e;exact e▸hvu;exact hu0 (hQ.1.symm.subset hq)
     (Ne.symm e)⟩
  by_cases hm1:m=1
  · rcases hde:D' with _ | ⟨_,_ | _⟩<;>simp[hde,hm1] at hl'
    cases List.mem_singleton.1 (hde▸hu);exact hext [u] ⟨hde▸ .refl _,iA u⟩ rfl
  obtain⟨P',hP'⟩:=ih2 (by omega) (by omega)
  by_cases hph:P'.head? =some u;· exact hext P' hP' hph
  by_cases hpl:P'.getLast? =some u;· exact hext _ (hP'.reverse hD') (by rwa[List.head?_reverse])
  obtain⟨x,hx,y,hy,_,hux,huy,hxy0⟩:=l8 (hD'.perm hP'.1) hP'.2 (hP'.1.subset hu) hph hpl
  have hx':=hP'.1.symm.subset hx;have hy':=hP'.1.symm.subset hy;have uD:=hsub hu
  have neu {z} (h:dot u z= -1):z≠u:=fun e=>by rw[e,hD'.aF hu] at h;omega
  have huxp:=dG (sp uD) (sp (hsub hx')) hux
  have hTp:=dG (sp (hsub hy')) huxp (by rw[cd,aL y u,huy,aL y x,hxy0];omega)
  have hvp:=dG (sp hv) hTp (by simp[cd,hvu,hu0 hy' (neu huy),hu0 hx' (neu hux)])
  have hc:=dG (sp uD) hvp (by simp only[cd,aL u v,hvu,hD.aF uD,hux,huy];omega)
  have hzg {z} (hz:z∈D):ag D (u+(v+(y+(u+x)))) z= 2*ag D u z+ag D v z+ag D y z+ag D x z:=by
   simp only[cm hD (az uD) (af hvp) hz,cm hD (az hv)
    (af hTp) hz,cm hD (az (hsub hy')) (af huxp) hz,
    cm hD (az uD) (az (hsub hx')) hz];ring
  have nn {a z} (ha:a∈D) (hz:z∈D):=bn hD (sp ha) hz
  rcases mem_union.1 (eq_of_subset_of_card_le hU (by omega)▸hc) with h | h
  · linarith[zv0 h,hzg hv,nn uD hv,nn (hsub hy') hv,nn (hsub hx') hv,
     show ag D v v=1 by simp[ci hD hv hv]]
  · linarith[(hGv _ h).2 u uD,hzg uD,nn hv uD,nn (hsub hy') uD,nn (hsub hx') uD,
     show ag D u u=1 by simp[ci hD uD uD]]
lemma nW{D:List (V d)}(hD:O D): (2<= D.length/\∃ P,bO D P)↔ba (aG D) (aV D) D.length:=by
 have har (k:Nat):k+k*(k+1)/2=k*(k+3)/2:=by
  rw[show k*(k+3)=k*(k+1)+2*k by ring,Nat.add_mul_div_left _ _ (by omega),add_comm]
 rw[ba,nU hD,ka hD]
 refine⟨fun⟨h2,P,hP⟩=>⟨h2,fun A hA hne hsep=> ?_,by rw[mc hD hP,har]⟩,
  fun⟨h2,ht,hc⟩=>⟨h2,nV hD ht h2 (by linarith[har D.length])⟩⟩
 have htf:D.toFinset=P.toFinset:=ext fun _=>by simpa using hP.1.mem_iff
 have go {R} {B:Finset (V d)} (nd:R.Nodup) (ch:df R):B⊆R.toFinset->B.Nonempty->
  (∀ x∈B,∀ y∈R,y∉B->dot x y=0)->B=R.toFinset:=by
  induction ch generalizing B with
  | nil=>intro hB ⟨x,hx⟩;exact(notMem_empty x (subset_empty.1 (by simpa using hB)▸hx)).elim
  | @cons p Q _ hd ih=>
   intro hB ⟨x,hx⟩ hs;obtain⟨pn,ndQ⟩:=List.nodup_cons.1 nd;rcases Q with _ | ⟨q,Q'⟩
   · exact Subset.antisymm hB (by
      simpa[show x=p by simpa using hB hx] using singleton_subset_iff.2 hx)
   have pq:p∈B↔q∈B:=by
    have d1:dot p q= -1:=by simpa using hd q (.head _)
    exact⟨fun hp=>by_contra fun nq=>by
     linarith[hs p hp q (by simp) nq],
     fun hq=>by_contra fun np=>by linarith[aL p q▸hs q hq p (.head _) np]⟩
   have he:=ih ndQ (fun _ y=>by simpa[(mem_erase.1 y).1] using hB (mem_of_mem_erase y))
    (if xp:x=p then ⟨q,mem_erase.2 ⟨fun e=>pn (e▸ .head _),pq.1 (xp▸hx)⟩⟩
     else ⟨x,mem_erase.2 ⟨xp,hx⟩⟩) fun a ha b hb nb=>hs a (mem_of_mem_erase ha) b (.tail _ hb)
      fun m=>nb (mem_erase.2 ⟨fun e=>pn (e▸hb),m⟩)
   have qm:q∈B.erase p:=he.symm▸by simp
   rw[List.toFinset_cons,<-he,insert_erase (pq.2 (mem_of_mem_erase qm))]
 exact htf.symm▸go (hP.1.nodup_iff.1 hD.nodup) hP.2 (htf▸hA) hne fun x hx y hy=>
  hsep x hx y (hP.1.symm.subset hy)
end
lemma nY{d:Nat}{Δ:List (V d)}(hΔ:O Δ)[Fintype (ae d)]
 {F:Finset (aN d)} (hF:F∈bm (aG Δ) (aV Δ)):
 ({p∈(univ:Finset (ae d × ae d)).filter (fun p=>cR Δ p.1 p.2) | ah Δ p.1∩ah Δ p.2=F}).card=
 (if F.card=Δ.length then 1 else 0)+(if 1<= Δ.length/\F.card=Δ.length-1 then 1 else 0)+
  2*∑ k∈Icc 2 Δ.length,if F.card+k=Δ.length/\ba (bN (aG Δ) (aV Δ) F) (aV Δ) k
   then 1 else 0:=by
 set n:=Δ.length;set U:=aG Δ;set R:=aV Δ;obtain⟨K,hK,hKl,hc,e,he⟩:=lV hΔ hF
 have h0:({p∈(univ:Finset (ae d × ae d)).filter (fun p=>cR Δ p.1 p.2) |
  ah Δ p.1∩ah Δ p.2=F}).card=iy K:=by
  rw[<-hc,Nat.card_eq_fintype_card,Fintype.card_subtype];congr 1;ext;simp
 rw[h0,nT hK,if_congr Iff.rfl rfl (if_congr ((nW hK).trans (kt e he).symm) rfl rfl),
  show K.length=n-F.card by omega]
 by_cases h1:n-F.card<=1
 · rw[if_pos h1,sum_eq_zero fun k hk=>if_neg fun h=>by
    have:=(mem_Icc.1 hk).1;have:=h.1;omega]
   by_cases eq:F.card=n
   · simp[eq,show ¬(1<= n/\n=n-1) by omega]
   · rw[if_neg eq,if_pos ⟨by omega,by omega⟩];rfl
 · rw[if_neg h1,if_neg (show F.card≠n by omega),if_neg (show ¬(1<= n/\F.card=n-1) by omega),
    sum_eq_single (n - F.card) (fun _ _ ne=>if_neg fun h=>ne (by have:=h.1;omega))
     fun m=>(m (mem_Icc.2 ⟨by omega,Nat.sub_le _ _⟩)).elim]
   have eq:F.card+(n-F.card)=n:=by omega
   by_cases ha:ba (bN U R F) R (n-F.card)<;>simp[ha,eq,U,R]
lemma jr{d:Nat}{Δ:List (V d)}(hΔ:O Δ): fX Δ=eN (aG Δ) (aV Δ) Δ.length:=by
 let _:=Fintype.ofFinite (ae d)
 set n:=Δ.length;set U:=aG Δ;set R:=aV Δ
 have hcf:(univ.filter fun p:ae d × ae d=>cR Δ p.1 p.2).card=
  ∑ F∈bm U R,({p∈univ.filter fun p:ae d × ae d=>cR Δ p.1 p.2 |
   ah Δ p.1∩ah Δ p.2=F}).card:=by
  have hmem:∀ p∈(univ.filter fun p:ae d × ae d=>cR Δ p.1 p.2),
   ah Δ p.1∩ah Δ p.2∈bm U R:=fun p hp=>
   mem_filter.2 ⟨mem_powerset.2 fun _ hx=>cJ hΔ p.1 (mem_inter.1 hx).1,
    fun _ hx _ hy=>⟨p.1,(mem_filter.1 hp).2.1,(mem_inter.1 hx).1,(mem_inter.1 hy).1⟩⟩
  revert hmem;generalize ah Δ=cl;generalize bm U R=G
  exact fun h=>card_eq_sum_card_fiberwise h
 rw[fX,Nat.card_eq_fintype_card,Fintype.card_subtype,hcf,sum_congr rfl fun _ hF=>nY hΔ hF,
  sum_add_distrib,sum_add_distrib,<-mul_sum,sum_comm]
 simp only[eN,cS,cW,sum_boole,Nat.cast_id]
 by_cases h1:1<= n<;>simp[h1,n,U,R]
lemma nZ{d:Nat}{Δ:List (V d)}(hΔ:O Δ)(h1:1<= Δ.length): 2*cS (aG Δ) (aV Δ) (Δ.length-1)=
  Δ.length*cS (aG Δ) (aV Δ) Δ.length:=by
 set n:=Δ.length;set U:=aG Δ;set R:=aV Δ
 let Mn:=(bm U R).filter (·.card=n);let Mm:=(bm U R).filter (·.card=n-1)
 have hs1 {G F:Finset (aN d)} (h:G⊆F) (cF:F.card=n) (cG:G.card=n-1):
  ∃ y∈F,y∉G/\insert y G=F:=by
  obtain⟨y,hy⟩:=card_eq_one.1 (by rw[card_sdiff_of_subset h,cF,cG];omega)
  have ⟨yF,yn⟩:=mem_sdiff.1 (hy▸mem_singleton_self y)
  exact⟨y,yF,yn,by rw[<-sdiff_union_of_subset h,hy,singleton_union]⟩
 have hs:∑ G∈Mm,(Mn.filter (G⊆ ·)).card=∑ F∈Mn,(Mm.filter (· ⊆F)).card:=by
  simp_rw[card_filter];exact sum_comm
 rw[sum_congr rfl fun G hG=>show (Mn.filter (G⊆ ·)).card=2 by
  obtain⟨hGf,cG⟩:=mem_filter.1 hG;obtain⟨hGU,gpw⟩:=mem_filter.1 hGf
  obtain⟨K,hK,hKl,_,e,_⟩:=lV hΔ hGf;rcases K with _ | ⟨r,_ | _⟩<;>try (simp at hKl;omega)
  refine(card_bij (fun y _=>insert y G) (fun y hy=> ?_)
   (fun y h₁ _ _ h=>(mem_insert.1 (h▸mem_insert_self y G)).resolve_right (bC.1 h₁).2.1)
   fun F hF=>by
    obtain⟨m,s⟩:=mem_filter.1 hF;obtain⟨f,cF⟩:=mem_filter.1 m
    obtain⟨y,yF,yn,rfl⟩:=hs1 s cF cG
    exact⟨y,bC.2 ⟨mem_powerset.1 (mem_filter.1 f).1 yF,yn,
     fun x hx=>(mem_filter.1 f).2 x (s hx) y yF⟩,rfl⟩).symm.trans
   (by simpa[ka hK,mc hK ⟨.refl _,iA r⟩] using Fintype.card_congr e)
  obtain⟨yU,yn,yc⟩:=bC.1 hy
  refine mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2
   ⟨mem_powerset.2 (insert_subset_iff.2 ⟨yU,mem_powerset.1 hGU⟩),fun a ha b hb=> ?_⟩,
   by rw[card_insert_of_notMem yn,cG];omega⟩,subset_insert y G⟩
  rcases mem_insert.1 ha with rfl | a'<;>rcases mem_insert.1 hb with rfl | b'
  exacts[fi hΔ yU,eM (yc b b'),yc a a',gpw a a' b b'],
  sum_congr rfl fun F hF=>show (Mm.filter (· ⊆F)).card=n by
   obtain⟨hFf,cF⟩:=mem_filter.1 hF;obtain⟨hFU,fpw⟩:=mem_filter.1 hFf
   exact(card_bij (fun x _=>F.erase x)
    (fun x hx=>mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨mem_powerset.2
     ((erase_subset x F).trans (mem_powerset.1 hFU)),fun a ha b hb=>
      fpw a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩,by rw[card_erase_of_mem hx,cF]⟩,
     erase_subset x F⟩)
    (fun x h₁ _ _ (h:F.erase x=_)=>by_contra fun ne=>F.notMem_erase x (h.symm▸mem_erase.2 ⟨ne,h₁⟩))
    fun _ hG=>by
     obtain⟨m,s⟩:=mem_filter.1 hG;obtain⟨x,xF,xn,e⟩:=hs1 s cF (mem_filter.1 m).2
     exact⟨x,xF,by rw[<-e,erase_insert xn]⟩).symm.trans cF,
  sum_const,sum_const] at hs
 simpa only[smul_eq_mul,cS,mul_comm] using hs
inductive c7 {d:Nat}:List (V d)->List (V d)->Prop
 | refl (L):c7 L L
 | symm:c7 A B->c7 B A
 | trans:c7 A B->c7 B C->c7 A C
 | gD (g L):c7 (g :: L) (L ++ [g])
 | swap (A a b B):dot a b=0->c7 (A ++ a :: b :: B) (A ++ b :: a :: B)
lemma c7.perm{d:Nat}{A B:List (V d)}(h:c7 A B):A.Perm B:=by
 induction h with
 | refl=>exact .refl _ | symm _ i=>exact i.symm | trans _ _ i j=>exact i.trans j
 | gD g L=>exact(List.perm_append_singleton g L).symm | swap A a b B=>exact .append_left A (.swap b
  a B)
lemma n3{d:Nat}{Δ₁ Δ₂:List (V d)}(h₁:O Δ₁) (hp:Δ₁.Perm Δ₂):fX Δ₁=fX Δ₂:=by
 have rotL (v:V d) (A B:List (V d)) (h:∀ x∈A,dot x v=0):
  ∀ P,c7 (P ++ A ++ v :: B) (P ++ v :: A ++ B):=by
  induction A with
  | nil=>intro P;simp;exact .refl _
  | cons a A ih=>intro P;simpa using (show c7 (P ++ a :: (A ++ v :: B)) (P ++ a :: v :: (A ++ B))
   by
   simpa using ih (fun x=>h x ∘ .tail _) (P ++ [a])).trans (.swap P a v (A ++ B) (h a (.head _)))
 let ok (v:V d) (M:List (V d)):=M.Nodup/\∀ x∈M,(dot v x=0\/dot v x= -1)/\
  ∀ y∈M,dot v x= -1->dot v y= -1->x=y
 have okp {v} {A B:List (V d)} (p:A.Perm B) (h:ok v A):ok v B:=⟨p.nodup_iff.1 h.1,
  fun x hx=>⟨(h.2 x (p.symm.subset hx)).1,fun y hy=>(h.2 x (p.symm.subset hx)).2 y (p.symm.subset
   hy)⟩⟩
 have hlift {v:V d} {M₁ M₂} (h:c7 M₁ M₂):ok v M₁->c7 (v :: M₁) (v :: M₂):=by
  induction h with
  | refl=>exact fun _=> .refl _
  | @symm _ _ ab ih=>exact fun h=> .symm (ih (okp ab.perm.symm h))
  | @trans _ _ _ ab _ i1 i2=>exact fun h=>(i1 h).trans (i2 (okp ab.perm h))
  | gD x M=>
   rintro⟨nd,hd⟩;exact(hd x (.head _)).1.elim
    (fun h0=>(c7.swap [] v x M h0).trans (.gD x (v :: M))) fun m1=>
    ((c7.gD v (x :: M)).trans (.gD x (M ++ [v]))).trans <| by
     simpa using rotL v M [x] (fun y hy=>aL v y▸(hd y (.tail _ hy)).1.resolve_right
      fun vy=>(List.nodup_cons.1 nd).1 ((hd x (.head _)).2 y (.tail _ hy) m1 vy▸hy)) []
  | swap A a b B h0=>exact fun _=> .swap (v :: A) a b B h0
 have leaf {L:List (V d)} {v} (hL:O L) (hv:v∈L) (ho:ok v (L.erase v)): c7 L (v :: L.erase v):=by
  obtain⟨A,B,rfl⟩:=List.append_of_mem hv;obtain⟨_,_,dj⟩:=List.nodup_append.1 hL.nodup
  rw[List.erase_append_right _ fun m=>dj v m v (.head _) rfl,List.erase_cons_head] at ho ⊢
  exact(em (∃ u∈A,dot v u= -1)).elim (fun⟨u,hu,vu⟩=>(c7.symm (by
    simpa using rotL v B [] (fun y hy=>aL v y▸
    (ho.2 y (by simp[hy])).1.resolve_right fun vy=>dj u hu y (.tail _ hy)
     ((ho.2 u (by simp[hu])).2 y (by simp[hy]) vu vy)) A)).trans (.symm (.gD v _)))
   fun hn=>by
    simpa using rotL v A B (fun x hx=>aL v x▸
    (ho.2 x (by simp[hx])).1.resolve_right fun vx=>hn ⟨x,hx,vx⟩) []
 have heq:c7 Δ₁ Δ₂:=by
  induction hn:Δ₁.length generalizing Δ₁ Δ₂ with
  | zero=>cases List.eq_nil_of_length_eq_zero hn;exact hp.nil_eq▸ .refl []
  | succ _ ih=>
   obtain⟨v,hv,hl⟩:=lW h₁ (by rintro rfl;cases hn)
   have hs:=List.erase_sublist (l:=Δ₁) (a:=v)
   have ho:ok v (Δ₁.erase v):=⟨h₁.nodup.erase v,fun x hx=>
    ⟨h₁.e9 hv (hs.subset hx) fun e=>nL h₁.nodup (e.symm▸hx),
     fun y hy=>hl x (hs.subset hx) y (hs.subset hy)⟩⟩
   exact(leaf h₁ hv ho).trans ((hlift (ih (h₁.sublist hs) (hp.erase v)
    (by rw[List.length_erase_of_mem hv,hn];rfl)) ho).trans
    (.symm (leaf (h₁.perm hp) (hp.subset hv) (okp (hp.erase v) ho))))
 clear hp;induction heq with
 | refl=>rfl
 | @symm _ _ ab ih=>exact(ih (h₁.perm ab.perm.symm)).symm
 | @trans _ _ _ ab _ i1 i2=>exact(i1 h₁).trans (i2 (h₁.perm ab.perm))
 | gD g L=>
  have p:=(List.perm_append_singleton g L).symm;have iv:=dx (h₁.aF (.head _))
  have sm {z}:=(fw h₁ (.head _) (x:=z)).2;rw[jr h₁,jr h₁.rotate,p.length_eq]
  exact ku _ ⟨fun x=>⟨_,fg p▸sm x.2⟩,fun y=>⟨_,sm (fg p.symm▸y.2)⟩,
   fun x=>Subtype.ext (iv x.1),fun y=>Subtype.ext (iv y.1)⟩ fun a b=>eV h₁ a.2 b.2
 | swap A a b B h0=>exact Nat.card_congr (Equiv.subtypeEquivRight fun _=>by
  have hs:=fun w=>cA.jj (cA.swap A B h0) h₁ w
  have hl:=fun x y=>dr (d:=d) (.append_left A (.swap b a B)) (a:=x) (b:=y)
  simp only[cR,hs,hl])
end
section
def am(d:Nat)(hd:2<= d)(i:Fin d):V d:=
 if i.1=0 then eVec ⟨1,lt_of_lt_of_le Nat.one_lt_two hd⟩+eVec ⟨0,Nat.zero_lt_of_lt hd⟩
 else eVec i-eVec ⟨i.1-1,lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩
lemma f5{d:Nat}(i j:Fin d):dot (eVec i) (eVec j)=if i=j then 1 else 0:=by
 simp only[dot,eVec,Pi.single_apply];rw[sum_eq_single i (fun k _ hk=>by simp[hk]) (by simp)]
 by_cases h:i=j<;>simp[h]
lemma iD{d:Nat}(i:Fin d):wt (eVec i)=(3:Int)^i.1:=by
 simp only[wt,eVec,Pi.single_apply];rw[sum_eq_single i (fun k _ hk=>by simp[hk]) (by simp)];simp
lemma gE{d:Nat}{i j:Fin d}(h:i≠j):eVec i+eVec j∈posRoots d:=bv.2 ⟨by
  simp[c9,cd,f5,h,Ne.symm h],by
  rw[dK,iD,iD];positivity⟩
lemma iE{d:Nat}{i j:Fin d}(h:i.1< j.1):eVec j-eVec i∈posRoots d:=by
 have hne:j≠i:=Fin.ne_of_gt h;refine bv.2 ⟨by simp[gR,d9,f5,hne,Ne.symm hne],?_⟩
 simp only[sub_eq_add_neg,dK,eQ,iD];linarith[pow_lt_pow_right₀ (by norm_num:(1:Int)<3) h]
lemma dh{d:Nat}(hd:2<= d)(i:Fin d):am d hd i∈posRoots d:=by
 unfold am;split_ifs with h0
 · exact gE (by simp[Fin.ext_iff])
 · exact iE (by dsimp;omega)
lemma iF{d:Nat}(hd:2<= d)(i j:Fin d): dot (am d hd i) (am d hd j)= if i=j then 2
  else if (min i.1 j.1=0/\max i.1 j.1=2)\/
   (1<= min i.1 j.1/\min i.1 j.1+1=max i.1 j.1) then -1 else 0:=by
 by_cases hij:i=j
 · subst hij;simpa using (bv.1 (dh hd i)).1
 · have hne:i.1≠j.1:=Fin.val_ne_of_ne hij
   rw[if_neg hij];unfold am
   by_cases hi:i.1=0<;>by_cases hj:j.1=0
   · omega
   · simp only[hi,hj,↓reduceIte,c9,d9,f5,Fin.ext_iff]
     by_cases h2:j.1=2<;>by_cases h1:j.1=1<;>(simp[h1,h2];try omega)
   · simp only[hi,hj,↓reduceIte,gR,cd,f5,Fin.ext_iff]
     by_cases h2:i.1=2<;>by_cases h1:i.1=1<;>(simp[h1,h2];try omega)
   · simp only[hi,hj,↓reduceIte,gR,d9,f5,Fin.ext_iff]
     rcases lt_or_gt_of_ne hne with h | h
     · rw[min_eq_left h.le,max_eq_right h.le,if_neg hne,
        if_neg (show i.1-1≠j.1 by omega),if_neg (show i.1-1≠j.1-1 by omega)]
       split_ifs<;>omega
     · rw[min_eq_right h.le,max_eq_left h.le,if_neg hne,
        if_neg (show i.1≠j.1-1 by omega),if_neg (show i.1-1≠j.1-1 by omega)]
       split_ifs<;>omega
lemma fk{d:Nat}(hd:2<= d):Function.Injective (am d hd):=fun i j h=>by
 have:=iF hd i j;rw[h,(bv.1 (dh hd j)).1] at this
 split_ifs at this with hij<;>first | exact hij | omega
lemma js{d:Nat}(hd:2<= d){I:List (Fin d)}(hnd:I.Nodup): O (I.map (am d hd)):=⟨fun _ h=>by
  obtain⟨i,_,rfl⟩:=List.mem_map.1 h;exact dh hd i,
  List.pairwise_map.2 <| hnd.imp fun{i j} hij=>by rw[iF hd i j,if_neg hij];split_ifs<;>simp⟩
def bj(d:Nat)(hd:2<= d)(c:Equiv.Perm (Fin d)):List (V d):=((List.finRange d).map c).map (am d hd)
lemma dy{d:Nat}(hd:2<= d)(c:Equiv.Perm (Fin d)): O (bj d hd c):=
 js hd ((List.nodup_finRange d).map c.injective)
lemma kB{d:Nat}(hd:2<= d)(c:Equiv.Perm (Fin d)): (bj d hd c).length=d:=by simp[bj]
lemma cj{d:Nat}(hd:2<= d)(c:Equiv.Perm (Fin d))(i:Fin d): am d hd i∈bj d hd c:=
 List.mem_map.2 ⟨i,List.mem_map.2 ⟨c.symm i,List.mem_finRange _,c.apply_symm_apply i⟩,rfl⟩
lemma jt{d:Nat}(hd:2<= d)(c:Equiv.Perm (Fin d)): (bj d hd c).Perm (bj d hd 1):=
 (List.perm_ext_iff_of_nodup (dy hd c).nodup (dy hd 1).nodup).2 fun r=>
  ⟨fun h=>by
   obtain⟨i,_,rfl⟩:=List.mem_map.1 h;exact cj hd 1 i,
   fun h=>by obtain⟨i,_,rfl⟩:=List.mem_map.1 h;exact cj hd c i⟩
lemma n4{d:Nat}(hd:2<= d)(i j:Fin d): (Y (am d hd i)*Y (am d hd j))^(typeD d).M i j=1:=by
 have hi:=(bv.1 (dh hd i)).1;have hj:=(bv.1 (dh hd j)).1
 have h:=iF hd i j;simp only[typeD,Matrix.of_apply]
 by_cases hij:i=j
 · subst hij;simp[dn]
 · simp only[if_neg hij] at h ⊢;split_ifs with ha<;>simp only[ha,↓reduceIte] at h
   · exact nw hi hj h
   · rw[sq,mul_assoc,<-mul_assoc (Y (am d hd j)),<-jS hi hj h,mul_assoc,dn,mul_one,dn]
def aZ{d:Nat}(hd:2<= d):W d →* ae d:=(coxeter d).lift ⟨fun i=>Y (am d hd i),n4 hd⟩
lemma f6{d:Nat}(hd:2<= d)(i:Fin d): aZ hd ((coxeter d).simple i)=Y (am d hd i):=
 (coxeter d).lift_apply_simple _ i
lemma kC{d:Nat}(hd:2<= d)(w:W d): aZ hd w∈ar (bj d hd 1):=by
 obtain⟨ω,rfl⟩:=(coxeter d).wordProd_surjective w
 induction ω with
 | nil=>simp[(ar _).one_mem]
 | cons i ω ih=>
  rw[CoxeterSystem.wordProd_cons,map_mul,f6];exact(ar _).mul_mem (cI (cj hd 1 i)) ih
lemma n5{d:Nat}{r u v:V d}(hr:dot r r=2) (h:ac r u=v\/ac r u= -v):u=ac r v\/u= -ac r v:=
 h.imp (fun e=>by rw[<-aM hr u,e]) (fun e=>by rw[<-aM hr u,e,b8])
lemma me{d:Nat}(hd:2<= d)(ω₀:List (Fin d))(i₀:Fin d)
 (h₀:am d hd i₀∈ad (bj d hd 1) (aZ hd ((coxeter d).wordProd ω₀))):
 ∃ k:Fin ω₀.length,(coxeter d).simple i₀*(coxeter d).wordProd ω₀=
  (coxeter d).wordProd (ω₀.eraseIdx k.1):=by
 set cs:=coxeter d;set Δ:=bj d hd 1;have hΔ:=dy hd 1
 have hsq:∀ x,cs.simple x*cs.simple x=1:=cs.simple_mul_simple_self
 have hinv:∀ x,(cs.simple x)⁻¹=cs.simple x:=fun x=>inv_eq_of_mul_eq_one_right (hsq x)
 have hact_pos:∀ u i,-((aZ hd u)⁻¹.1 (am d hd i))∉posRoots d->
  (aZ hd u)⁻¹.1 (am d hd i)∈aa Δ:=fun u i hn=>
  (dB hΔ ((ar Δ).inv_mem (kC hd u)) (aT hΔ (cj hd 1 i))).resolve_right fun h=>hn (aH.1 h).1
 let PA (ω:List (Fin d)):=∀ i j,((aZ hd (cs.wordProd ω)).1 (am d hd j)=am d hd i\/
   (aZ hd (cs.wordProd ω)).1 (am d hd j)= -am d hd i)->
  cs.wordProd ω*cs.simple j*(cs.wordProd ω)⁻¹=cs.simple i
 let PB (ω:List (Fin d)):=∀ i,-((aZ hd (cs.wordProd ω))⁻¹.1 (am d hd i))∈posRoots d->
  ∃ k:Fin ω.length,cs.simple i*cs.wordProd ω=cs.wordProd (ω.eraseIdx k.1)
 have stepB:∀ ω,(∀ τ:List (Fin d),τ.length< ω.length->PA τ)->PB ω:=by
  intro ω ihA i hneg
  have hex:∃ m,m<= ω.length/\
   -((aZ hd (cs.wordProd (ω.take m)))⁻¹.1 (am d hd i))∈posRoots d:=
   ⟨ω.length,le_rfl,by simpa⟩
  classical
  obtain⟨hmle,hmneg⟩:=Nat.find_spec hex;set m:=Nat.find hex
  have hm0:m≠0:=fun e=>be (dh hd i) (by rw[e] at hmneg;simpa using hmneg)
  have hk:m-1< ω.length:=by omega
  set k:=m-1;set u:=cs.wordProd (ω.take k);set j:=ω[k]'hk
  have hpos:=hact_pos u i fun hn=>Nat.find_min hex (by omega) ⟨hk.le,hn⟩
  have hstep:(aZ hd (cs.wordProd (ω.take m)))⁻¹.1 (am d hd i)=
   ac (am d hd j) ((aZ hd u)⁻¹.1 (am d hd i)):=by
   rw[show m=k+1 by
    omega,<-List.take_concat_get' ω k hk,CoxeterSystem.wordProd_append,
    CoxeterSystem.wordProd_singleton,map_mul,mul_inv_rev,f6,gU]
   exact b5 (hΔ.aF (cj hd 1 j)) ((aZ hd u)⁻¹.1 _)
  rw[hstep] at hmneg
  have hej:(aZ hd u)⁻¹.1 (am d hd i)=am d hd j:=by
   by_contra hne;exact be (aH.1 (aX hΔ (cj hd 1 j) hpos hne)).1 hmneg
  have hc:=ihA (ω.take k) (by simp[hk]) i j
   (Or.inl (by rw[<-hej];exact(aZ hd u).1.apply_symm_apply _))
  refine⟨⟨k,hk⟩,?_⟩
  conv_lhs=>rw[<-List.take_append_drop k ω,List.drop_eq_getElem_cons hk]
  rw[List.eraseIdx_eq_take_drop_succ,CoxeterSystem.wordProd_append,CoxeterSystem.wordProd_cons,
   CoxeterSystem.wordProd_append,<-mul_assoc,<-mul_assoc,<-hc,
   mul_assoc (_*cs.simple j),inv_mul_cancel,mul_one,mul_assoc (cs.wordProd _),hsq,mul_one]
 suffices ∀ q ω,ω.length=q->PA ω/\PB ω from (this _ ω₀ rfl).2 i₀ (aw.1 h₀).2
 intro q;induction q using Nat.strongRecOn with
 | ind q ih=>
  rintro ω rfl
  refine⟨fun i j hij=> ?_,stepB ω fun τ hτ=>(ih _ hτ τ rfl).1⟩
  rcases ω with _ | ⟨a,ω'⟩
  · simp only[CoxeterSystem.wordProd_nil,map_one,inv_one,mul_one,one_mul] at hij ⊢
    exact hij.elim (fun h=>congrArg cs.simple (fk hd h)) fun h=>absurd (h▸dh hd j) (be (dh hd i))
  · have hl:ω'.length<(a :: ω').length:=Nat.lt_succ_self _
    set u:=cs.wordProd ω';have had:=(bv.1 (dh hd a)).1;have hid:=(bv.1 (dh hd i)).1
    have hact:∀ (x:Fin d) w v,(aZ hd (cs.simple x*w)).1 v=
     ac (am d hd x) ((aZ hd w).1 v):=fun x w v=>by
     rw[map_mul,f6];exact b5 (bv.1 (dh hd x)).1 ((aZ hd w).1 v)
    have hij0:=hij;rw[CoxeterSystem.wordProd_cons,hact a u] at hij;have hij':=n5 had hij
    have hconj:∀ v g,(g*v)*cs.simple j*(g*v)⁻¹=
     g*(v*cs.simple j*v⁻¹)*g⁻¹:=fun _ _=>by group
    have hda:=iF hd a i
    by_cases hai:a=i
    · subst hai;rw[bI had,neg_neg] at hij'
      rw[CoxeterSystem.wordProd_cons,hconj,(ih _ hl ω' rfl).1 a j hij'.symm,hinv,hsq,one_mul]
    · rw[if_neg hai] at hda;split_ifs at hda with hadj
      · have htr:ac (am d hd a) (am d hd i)=am d hd i+am d hd a:=by
         simp only[ac,hda];ext;simp
        rw[htr] at hij'
        have hneg2: -((aZ hd u)⁻¹.1 (am d hd a))∈posRoots d\/
         -((aZ hd u)⁻¹.1 (am d hd i))∈posRoots d:=by
         by_contra hb;push Not at hb
         have hpa:=hact_pos u a hb.1;have hpi:=hact_pos u i hb.2;have hjΔ:=cj hd 1 j
         have happ:∀ v,(aZ hd u)⁻¹.1 ((aZ hd u).1 v)=v:=(aZ hd u).1.symm_apply_apply
         rcases hij' with hs | hs
         · have he:(aZ hd u)⁻¹.1 (am d hd i)+(aZ hd u)⁻¹.1 (am d hd a)= am d hd j:=by
            have h1:=congrArg (aZ hd u)⁻¹.1 hs;rw[happ,map_add] at h1;exact h1.symm
           have hz:∀ r∈Δ,ag Δ ((aZ hd u)⁻¹.1 (am d hd i)) r+
            ag Δ ((aZ hd u)⁻¹.1 (am d hd a)) r=if am d hd j=r then 1 else 0:=
            fun r hr=>by
             rw[<-cm hΔ (af hpi) (af hpa) hr,he,ci hΔ hjΔ hr]
             by_cases e:r=am d hd j<;>simp[e,eq_comm]
           have h0:∀ v∈aa Δ,ag Δ v (am d hd j)=0->
            (∀ r∈Δ,am d hd j≠r->ag Δ v r<=0)->False:=fun v hv h0 hle=>by
            have hs0:=cw hΔ (af hv)
            rw[sum_eq_zero fun r hr=>by
             have hr':=List.mem_toFinset.1 hr;have:=bn hΔ hv hr'
             have e0:ag Δ v r=0:=by by_cases e:am d hd j=r<;>[exact e▸h0;linarith[hle r hr' e]]
             rw[e0,zero_smul]] at hs0
            have hd2:=(bv.1 (aH.1 hv).1).1;rw[hs0,ga.2 rfl] at hd2;omega
           have hni:0<= ag Δ ((aZ hd u)⁻¹.1 (am d hd i)) (am d hd j):=bn hΔ hpi hjΔ
           have hna:0<= ag Δ ((aZ hd u)⁻¹.1 (am d hd a)) (am d hd j):=bn hΔ hpa hjΔ
           have hzj:=hz _ hjΔ;rw[if_pos rfl] at hzj
           rcases(show ag Δ ((aZ hd u)⁻¹.1 (am d hd i)) (am d hd j)=0\/
            ag Δ ((aZ hd u)⁻¹.1 (am d hd a)) (am d hd j)=0 by omega) with e | e
           · exact h0 _ hpi e fun r hr hne=>by
              have h1:=hz r hr;rw[if_neg hne] at h1;linarith[bn hΔ hpa hr]
           · exact h0 _ hpa e fun r hr hne=>by
              have h1:=hz r hr;rw[if_neg hne] at h1;linarith[bn hΔ hpi hr]
         · have h1:=congrArg (aZ hd u)⁻¹.1 hs
           rw[happ,map_neg,map_add] at h1;have h2:=congrArg wt h1;rw[eQ,dK] at h2
           linarith[(bv.1 (aH.1 hpi).1).2,(bv.1 (aH.1 hpa).1).2,(bv.1 (dh hd j)).2]
        rcases hneg2 with hna | hni
        · obtain⟨k,hk⟩:=(ih _ hl ω' rfl).2 a hna
          rw[CoxeterSystem.wordProd_cons,hk] at hij0 ⊢
          exact(ih _ (lt_of_le_of_lt (List.length_eraseIdx_le _ _) hl) _ rfl).1 i j hij0
        · obtain⟨k,hk⟩:=(ih _ hl ω' rfl).2 i hni
          set τ:=a :: ω'.eraseIdx k.1
          have hτ:τ.length<(a :: ω').length:=by
           rw[List.length_cons,List.length_cons,List.length_eraseIdx_of_lt k.2];have:=k.2;omega
          have hti:ac (am d hd a) (ac (am d hd i) (am d hd i+am d hd a))= -am d hd a:=by
           rw[show ac (am d hd i) (am d hd i+am d hd a)=am d hd a by
            simp only[ac,cd,hid,aL (am d hd i) (am d hd a),hda]
            ext;simp]
           exact bI had
          have hc:=(ih _ hτ τ rfl).1 a j (by
           rw[show cs.wordProd τ=cs.simple a*(cs.simple i*u) by
            rw[CoxeterSystem.wordProd_cons,<-hk],hact,hact]
           exact hij'.symm.imp (fun h=>by rw[h,b8,b8,hti,neg_neg]) (fun h=>by rw[h,hti]))
          have hm3:(cs.simple a*cs.simple i)^3=1:=by
           have h:=cs.simple_mul_simple_pow a i
           rwa[show (typeD d).M a i=3 by simp only[typeD,Matrix.of_apply,if_neg hai,if_pos hadj]]
            at h
          have hew:cs.wordProd (a :: ω')= (cs.simple a*cs.simple i*cs.simple a)*cs.wordProd τ:=by
           simp only[τ,CoxeterSystem.wordProd_cons,<-hk,mul_assoc,
            <-mul_assoc (cs.simple a) (cs.simple a),hsq,one_mul,
            <-mul_assoc (cs.simple i) (cs.simple i)]
          rw[hew,hconj,hc];have:=congrArg (· *cs.simple i) hm3
          simp only[pow_succ,pow_zero,one_mul,mul_inv_rev,hinv,mul_assoc,hsq,mul_one] at this ⊢
          exact this
      · rw[show ac (am d hd a) (am d hd i)=am d hd i by simp[ac,hda]] at hij'
        have hm2:(cs.simple a*cs.simple i)^2=1:=by
         have h:=cs.simple_mul_simple_pow a i
         rwa[show (typeD d).M a i=2 by simp only[typeD,Matrix.of_apply,if_neg hai,if_neg hadj]]
          at h
        rw[CoxeterSystem.wordProd_cons,hconj,(ih _ hl ω' rfl).1 i j hij',hinv]
        have:=congrArg (· *cs.simple i) hm2
        simp only[sq,mul_assoc,hsq,mul_one,one_mul] at this ⊢;exact this
lemma mf{d:Nat}{Δ:List (V d)}(hΔ:O Δ){r:V d}(hr:r∈Δ) (x:ae d):(ad Δ (Y r*x)).card=
  if r∈ad Δ x then (ad Δ x).card-1 else (ad Δ x).card+1:=by
 have hinj:Function.Injective (ac r):=fun a b e=>by rw[<-aM (hΔ.aF hr) a,e,aM (hΔ.aF hr)]
 split_ifs with hm
 · rw[dD hΔ hr x hm,card_image_of_injective _ hinj,card_erase_of_mem hm]
 · rw[dq hΔ hr x hm,card_insert_of_notMem fun h=>by
    obtain⟨δ,hδ,e⟩:=mem_image.1 h;have he:δ= -r:=by rw[<-aM (hΔ.aF hr) δ,e,bI (hΔ.aF hr)]
    exact be (hΔ.1 r hr) (he▸(aH.1 (aw.1 hδ).1).1),
    card_image_of_injective _ hinj]
lemma ju{d:Nat}(hd:2<= d)(c:Equiv.Perm (Fin d))(w:W d):
 (coxeter d).length w=(ad (bj d hd c) (aZ hd w)).card:=by
 rw[aP (jt hd c)];set Δ:=bj d hd 1;set cs:=coxeter d;have hΔ:=dy hd 1
 obtain⟨ω,hred,rfl⟩:=cs.exists_isReduced w
 induction ω with
 | nil=>simp[dM]
 | cons i ω ih=>
  have h0:cs.length (cs.wordProd (i :: ω))=(i :: ω).length:=hred
  have hred':cs.IsReduced ω:=by
   have h1:=cs.length_mul_le (cs.simple i) (cs.wordProd ω)
   rw[<-CoxeterSystem.wordProd_cons,h0,cs.length_simple,List.length_cons] at h1
   exact le_antisymm (cs.length_wordProd_le ω) (by omega)
  have hnm:am d hd i∉ad Δ (aZ hd (cs.wordProd ω)):=fun hm=>by
   obtain⟨k,hk⟩:=me hd ω i hm;have h1:=cs.length_wordProd_le (ω.eraseIdx k.1)
   rw[<-hk,<-CoxeterSystem.wordProd_cons,h0,List.length_cons,
    List.length_eraseIdx_of_lt k.2] at h1;have:=k.2;omega
  rw[h0,CoxeterSystem.wordProd_cons,map_mul,f6,mf hΔ (cj hd 1 i),if_neg hnm,<-ih hred',
   show cs.length (cs.wordProd ω)=ω.length from hred',List.length_cons]
lemma kD{d:Nat}(hd:2<= d):Function.Injective (aZ hd):=fun a b h=>by
 have hl:=ju hd 1 (a⁻¹*b);simp[map_mul,map_inv,h,dM] at hl;exact inv_mul_eq_one.1 hl
lemma kE{d:Nat}(hd:2<= d)(i:Fin d)(w:W d): am d hd i∈ad (bj d hd 1) (aZ hd w)↔
  (coxeter d).length ((coxeter d).simple i*w)+1=(coxeter d).length w:=by
 rw[ju hd 1,ju hd 1,map_mul,f6,mf (dy hd 1) (cj hd 1 i)];split_ifs with hm
 · have:=card_pos.2 ⟨_,hm⟩;simp only[hm,true_iff];omega
 · simp only[hm,false_iff];omega
lemma n6{d:Nat}(hd:2<= d)(c:Equiv.Perm (Fin d))(a b:W d):
 WeakLE a b↔ap (bj d hd c) (aZ hd a) (aZ hd b):=by
 unfold WeakLE ap;simp only[ju hd c,map_mul,map_inv];set Δ:=bj d hd c;set x:=aZ hd a;set y:=aZ hd b
 have hΔ:=dy hd c;have hxW:x∈ar Δ:=fb (jt hd c).symm▸kC hd a
 have hyW:y∈ar Δ:=fb (jt hd c).symm▸kC hd b
 have hc:(ad Δ (x⁻¹*y)).card=(ad Δ y\ad Δ x∪ad Δ x\ad Δ y).card:=by
  refine card_bij (fun β _=>if x.1 β∈aa Δ then x.1 β else -x.1 β) ?_ ?_ ?_
  · intro β hβ;obtain⟨hβp,hβn⟩:=aw.1 hβ
    change -(y⁻¹.1 (x.1 β))∈posRoots d at hβn;rcases dB hΔ hxW hβp with hp | hn
    · rw[if_pos hp];exact mem_union_left _ (mem_sdiff.2
       ⟨aw.2 ⟨hp,hβn⟩,fun hx=>be (aH.1 hβp).1 (x.1.symm_apply_apply β▸(aw.1 hx).2)⟩)
    · rw[if_neg fun h=>be (aH.1 h).1 (aH.1 hn).1]
      exact mem_union_right _ (mem_sdiff.2
       ⟨aw.2 ⟨hn,by simpa[map_neg] using (aH.1 hβp).1⟩,
        fun hy=>be (by simpa using (aw.1 hy).2) hβn⟩)
  · intro β₁ h₁ β₂ h₂ he
    by_cases c1:x.1 β₁∈aa Δ<;>by_cases c2:x.1 β₂∈aa Δ<;>
     simp only[c1,c2,↓reduceIte] at he
    · exact x.1.injective he
    · exact absurd (x.1.injective (he.trans (map_neg _ _).symm)▸
       (aH.1 (aw.1 h₁).1).1) (be (aH.1 (aw.1 h₂).1).1)
    · exact absurd (x.1.injective (he.symm.trans (map_neg _ _).symm)▸
       (aH.1 (aw.1 h₂).1).1) (be (aH.1 (aw.1 h₁).1).1)
    · exact x.1.injective (neg_inj.1 he)
  · intro γ hγ;rcases mem_union.1 hγ with h1 | h2
    · obtain⟨hy,hnx⟩:=mem_sdiff.1 h1
      have hxp:=(dB hΔ ((ar Δ).inv_mem hxW) (aw.1 hy).1).resolve_right
       fun hn=>hnx (aw.2 ⟨(aw.1 hy).1,(aH.1 hn).1⟩)
      exact⟨x⁻¹.1 γ,aw.2 ⟨hxp,by
       change -(y⁻¹.1 (x.1 (x⁻¹.1 γ)))∈_;simpa using (aw.1 hy).2⟩,
       by simp[(aw.1 hy).1]⟩
    · obtain⟨hx,hny⟩:=mem_sdiff.1 h2
      have hxp:=(dB hΔ ((ar Δ).inv_mem hxW) (aw.1 hx).1).resolve_left
       fun hp=>be (aH.1 hp).1 (aw.1 hx).2
      have hyp:=(dB hΔ ((ar Δ).inv_mem hyW) (aw.1 hx).1).resolve_right
       fun hn=>hny (aw.2 ⟨(aw.1 hx).1,(aH.1 hn).1⟩)
      have hng: -γ∉aa Δ:=fun h=>be (aH.1 (aw.1 hx).1).1 (aH.1 h).1
      exact⟨-x⁻¹.1 γ,aw.2 ⟨hxp,by
       change -(y⁻¹.1 (x.1 (-x⁻¹.1 γ)))∈_;simpa[map_neg] using (aH.1 hyp).1⟩,
       by simp[map_neg,hng]⟩
 rw[hc,card_union_of_disjoint (disjoint_left.2 fun _ h1 h2=>
  (mem_sdiff.1 h1).2 (mem_sdiff.1 h2).1),
  <-sdiff_eq_empty_iff_subset,<-card_eq_zero]
 have:=card_sdiff_add_card_inter (ad Δ y) (ad Δ x)
 have:=card_sdiff_add_card_inter (ad Δ x) (ad Δ y)
 rw[inter_comm] at this;omega
def cD{d:Nat}(I:List (Fin d))(hI:0< I.length)(p:List Nat):List (Fin d):=
 p.map fun t=>I[t % I.length]'(Nat.mod_lt t hI)
def eO{d:Nat}(I:List (Fin d))(hI:0< I.length)(w:W d)(p:List Nat):Prop:=
 p.Pairwise (· < ·)/\(coxeter d).wordProd (cD I hI p)=w/\(coxeter d).IsReduced (cD I hI p)
def gF(m:Nat)(p:List Nat):Prop:= ∀ k r:Nat,(∃ t∈p,t/m=k+1/\t % m=r)->∃ t∈p,t/m=k/\t % m=r
def jv{d:Nat}(I:List (Fin d))(hI:0< I.length)(w:W d):Prop:=
 ∃ p,eO I hI w p/\(∀ q,eO I hI w q-> ¬ List.Lex (· < ·) q p)/\gF I.length p
lemma jw{f:Nat->Nat}(hf:StrictMono f)(a b:List Nat):
 List.Lex (· < ·) (a.map f) (b.map f)↔List.Lex (· < ·) a b:=by
 induction a generalizing b with
 | nil=>cases b<;>simp
 | cons x xs ih=>
  cases b with
  | nil=>simp
  | cons y ys=>
   refine⟨fun h=> ?_,fun h=> ?_⟩
   · rcases lt_trichotomy x y with h1 | rfl | h1
     · exact .rel h1
     · exact .cons ((ih ys).1 (List.lex_cons_iff.1 h))
     · exfalso
       have hhd:∀ {u v:List Nat},List.Lex (· < ·) u v->
        ∀ a b as bs,u=a :: as->v=b :: bs->a<= b:=by
        intro _ _ hl;cases hl with
        | nil=>intro _ _ _ _ e _;cases e
        | rel h2=>intro _ _ _ _ e1 e2;cases e1;cases e2;exact h2.le
        | cons _=>intro _ _ _ _ e1 e2;cases e1;cases e2;exact le_rfl
       exact not_lt_of_ge (hhd h _ _ _ _ rfl rfl) (hf h1)
   · cases h with
     | rel h1=>exact .rel (hf h1)
     | cons h1=>exact .cons ((ih ys).2 h1)
lemma mg{d:Nat}{a:Fin d}{ω:List (Fin d)} (h:(coxeter d).IsReduced (a :: ω)):
 (coxeter d).IsReduced ω/\
  (coxeter d).length ((coxeter d).simple a*(coxeter d).wordProd (a :: ω))+1=
   (coxeter d).length ((coxeter d).wordProd (a :: ω)):=by
 have h0:(coxeter d).length ((coxeter d).wordProd (a :: ω))=(a :: ω).length:=h
 have h1:=(coxeter d).length_mul_le ((coxeter d).simple a) ((coxeter d).wordProd ω)
 rw[<-CoxeterSystem.wordProd_cons,h0,(coxeter d).length_simple,List.length_cons] at h1
 have hr:(coxeter d).IsReduced ω:=le_antisymm ((coxeter d).length_wordProd_le ω) (by omega)
 refine⟨hr,?_⟩
 rw[h0,CoxeterSystem.wordProd_cons,<-mul_assoc,(coxeter d).simple_mul_simple_self,one_mul,
  show (coxeter d).length ((coxeter d).wordProd ω)=ω.length from hr,List.length_cons]
lemma n7{d:Nat}(hd:2<= d){i:Fin d}{J:List (Fin d)}
 (hnd:(i :: J).Nodup) {w:W d} (hw:aZ hd w∈ar (J.map (am d hd)))
 {ω:List (Fin d)} (hred:(coxeter d).IsReduced ω) (hpr:(coxeter d).wordProd ω=w)
 (hsub:∀ a∈ω,a∈i :: J):i∉ω:=by
 induction ω generalizing w with
 | nil=>simp
 | cons a ω ih=>
  subst hpr;obtain⟨hred',hla⟩:=mg hred;have hmem:=(kE hd a _).2 hla;have hI:=js hd hnd
  have hai:a≠i:=fun he=>by
   subst he;set u:=(coxeter d).wordProd (a :: ω)
   have hm0:am d hd a∈ad ((a :: J).map (am d hd)) (aZ hd u):=by
    rwa[<-ef (dy hd 1) hI (fun _ hr=>by obtain⟨x,_,rfl⟩:=List.mem_map.1 hr;exact cj hd 1 x)
     (dZ (List.sublist_cons_self _ _).subset hw)]
   have hm1:am d hd a∈ad (J.map (am d hd)) (aZ hd u):=by
    rwa[<-ef hI (O.cons_iff.1 hI).2.2 (List.sublist_cons_self _ _).subset hw]
   have h0:=(bT hI (af (aw.1 hm1).1)).1;have h1:=ci hI List.mem_cons_self List.mem_cons_self
   rw[if_pos rfl] at h1;exact absurd (h0.symm.trans h1) (by omega)
  have haJ:=(List.mem_cons.1 (hsub a List.mem_cons_self)).resolve_left hai
  have hw':aZ hd ((coxeter d).wordProd ω)∈ar (J.map (am d hd)):=by
   have:(coxeter d).wordProd ω=(coxeter d).simple a*(coxeter d).wordProd (a :: ω):=by
    rw[CoxeterSystem.wordProd_cons,<-mul_assoc,(coxeter d).simple_mul_simple_self,one_mul]
   rw[this,map_mul,f6];exact(ar _).mul_mem (cI (List.mem_map_of_mem haJ)) hw
  exact fun hm=>ih hw' hred' rfl (fun b hb=>hsub b (List.mem_cons_of_mem a hb))
   ((List.mem_cons.1 hm).resolve_left (Ne.symm hai))
lemma n8{d:Nat}(hd:2<= d)(I₀:List (Fin d))(hnd₀:I₀.Nodup) (hI₀:0< I₀.length) (w₀:W d):
 jv I₀ hI₀ w₀↔ao (I₀.map (am d hd)) (aZ hd w₀):=by
 set cs:=coxeter d;set Δ:=bj d hd 1
 suffices ∀ N (I:List (Fin d)),I.Nodup->∀ (hI:0< I.length) (w:W d),
  I.length+cs.length w=N->(jv I hI w↔ao (I.map (am d hd)) (aZ hd w)) from
  this _ I₀ hnd₀ hI₀ w₀ rfl
 intro N;induction N using Nat.strongRecOn with
 | ind N ih=>
  rintro(_ | ⟨i,J⟩) hnd hI w rfl;· simp at hI
  set m:=J.length+1;have hm0:0< m:=Nat.succ_pos _;have hIs:=js hd hnd
  have hinv:am d hd i∈ad ((i :: J).map (am d hd)) (aZ hd w)↔am d hd i∈ad Δ (aZ hd w):=
   ⟨fun h=>aw.2 ⟨cu (fun _ hr=>by obtain⟨x,_,rfl⟩:=List.mem_map.1 hr;exact cj hd 1 x)
    (aw.1 h).1,(aw.1 h).2⟩,
    fun h=>aw.2 ⟨aT hIs List.mem_cons_self,(aw.1 h).2⟩⟩
  by_cases hdesc:am d hd i∈ad Δ (aZ hd w)
  · have hlen':cs.length (cs.simple i*w)+1=cs.length w:=(kE hd i w).1 hdesc
    set I':=J ++ [i];have hnd':I'.Nodup:=((List.perm_append_singleton i J).symm.nodup_iff).1 hnd
    have hI'm:I'.length=m:=by simp[I',m]
    have hI':0< I'.length:=hI'm▸hm0
    rw[List.map_cons,bg hIs (hinv.2 hdesc),
     show J.map (am d hd) ++ [am d hd i]=I'.map (am d hd) by simp[I'],
     <-f6 hd i,<-map_mul,
     <-ih (I'.length+cs.length (cs.simple i*w))
      (by rw[hI'm];exact Nat.add_lt_add_left (show cs.length _< cs.length w by omega) m)
      I' hnd' hI' _ rfl]
    have hqr:∀ t,(t+1)/m=(if t % m+1< m then t/m else t/m+1)/\
     (t+1) % m=(if t % m+1< m then t % m+1 else 0):=fun t=>by
     have:=Nat.mod_lt t hm0;have:=(Nat.div_add_mod t m).symm
     split_ifs with h
     · have he:t+1=(t % m+1)+m*(t/m):=by linarith
       rw[he,Nat.add_mul_div_left _ _ hm0,Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h,zero_add];exact⟨rfl,rfl⟩
     · have hm1:t % m+1=m:=by omega
       have he:t+1=m*(t/m+1):=by calc
        t+1=m*(t/m)+(t % m+1):=by linarith
        _=m*(t/m+1):=by rw[hm1];ring
       rw[he,Nat.mul_div_right _ hm0,Nat.mul_mod_right];exact⟨rfl,rfl⟩
    have hsw:∀ q,cD (i :: J) hI (0 :: q.map (· +1))=i :: cD I' hI' q:=fun q=>by
     simp only[cD,List.map_cons,List.map_map,Nat.zero_mod,List.getElem_cons_zero]
     refine congrArg (i :: ·) (List.map_congr_left fun t _=> ?_)
     have:=Nat.mod_lt t hm0
     change(i :: J)[(t+1) % m]'(Nat.mod_lt _ hI)=I'[t % I'.length]'(Nat.mod_lt t hI')
     by_cases h:t % m+1< m
     · have hm2:(t+1) % m=t % m+1:=by rw[(hqr t).2,if_pos h]
       rw[List.getElem_append_left (by rw[hI'm];omega:t % I'.length< J.length)]
       simp only[hm2,List.getElem_cons_succ,hI'm]
     · have he:t % m=J.length:=by omega
       have hm2:(t+1) % m=0:=by rw[(hqr t).2,if_neg h]
       rw[List.getElem_append_right (by rw[hI'm,he]:J.length<= t % I'.length)]
       simp[hm2,hI'm,he]
    have hrl:∀ q,eO (i :: J) hI w (0 :: q.map (· +1))↔eO I' hI' (cs.simple i*w) q:=fun q=>by
     simp only[eO,hsw,List.pairwise_cons,List.pairwise_map,List.mem_map,
      forall_exists_index,and_imp,forall_apply_eq_imp_iff₂,Nat.succ_lt_succ_iff,
      CoxeterSystem.wordProd_cons]
     have hmul:∀ x,cs.simple i*x=w↔x=cs.simple i*w:=fun x=>
      ⟨fun e=>by
       rw[<-e,<-mul_assoc,cs.simple_mul_simple_self,one_mul],
       fun e=>by rw[e,<-mul_assoc,cs.simple_mul_simple_self,one_mul]⟩
     exact⟨fun⟨⟨_,h1⟩,h2,h3⟩=>⟨h1,(hmul _).1 h2,by
      have h0:cs.length w=(cD I' hI' q).length+1:=h2▸h3
      change cs.length _=_;rw[(hmul _).1 h2];omega⟩,
      fun⟨h1,h2,h3⟩=>⟨⟨fun _ _=>Nat.succ_pos _,h1⟩,(hmul _).2 h2,by
       have h0:cs.length (cs.simple i*w)=(cD I' hI' q).length:=h2▸h3
       change cs.length _=_;rw[CoxeterSystem.wordProd_cons,(hmul _).2 h2,
        List.length_cons];omega⟩⟩
    have hdn:∀ q,gF m (0 :: q.map (· +1))↔gF m q:=fun q=>by
     refine⟨fun h k r ⟨t,ht,htk,htr⟩=> ?_,fun h k r ⟨s,hs,hsk,hsr⟩=> ?_⟩
     · have:=Nat.mod_lt t hm0;subst htr
       by_cases c:t % m+1< m
       · obtain⟨s,hs,hsd,hsm⟩:=h k (t % m+1) ⟨t+1,by
          simp[ht],
          by simp[(hqr t).1,c,htk],by simp[(hqr t).2,c]⟩
         obtain⟨u,hu,rfl⟩:=List.mem_map.1 ((List.mem_cons.1 hs).resolve_left
          (fun e=>by simp[e] at hsm))
         have d:=hqr u;split_ifs at d<;>exact⟨u,hu,by omega,by omega⟩
       · obtain⟨s,hs,hsd,hsm⟩:=h (k+1) 0 ⟨t+1,by
          simp[ht],
          by simp[(hqr t).1,c,htk],by simp[(hqr t).2,c]⟩
         obtain⟨u,hu,rfl⟩:=List.mem_map.1 ((List.mem_cons.1 hs).resolve_left
          (fun e=>by simp[e] at hsd))
         have:=Nat.mod_lt u hm0;have d:=hqr u
         split_ifs at d<;>exact⟨u,hu,by omega,by omega⟩
     · obtain⟨t,ht,rfl⟩:=List.mem_map.1 ((List.mem_cons.1 hs).resolve_left
        (fun e=>by simp[e] at hsk))
       have:=Nat.mod_lt t hm0;have d:=hqr t;split_ifs at d with c
       · obtain⟨u,hu,hud,hum⟩:=h k (t % m) ⟨t,ht,d.1.symm.trans hsk,rfl⟩
         exact⟨u+1,by simp[hu],by
          simp[(hqr u).1,hum,c,hud],
          by rw[(hqr u).2,hum,if_pos c,<-d.2,hsr]⟩
       · rcases k with _ | k'
         · exact⟨0,List.mem_cons_self,Nat.zero_div m,by simp[<-hsr,d.2]⟩
         · obtain⟨u,hu,hud,hum⟩:=h k' (t % m) ⟨t,ht,by omega,rfl⟩
           exact⟨u+1,by simp[hu],by
            simp[(hqr u).1,hum,c,hud],
            by rw[(hqr u).2,hum,if_neg c,<-d.2,hsr]⟩
    have hunmap:∀ ps:List Nat,(0 :: ps).Pairwise (· < ·)->∃ p',ps=List.map (· +1) p':=
     fun ps hp=>⟨ps.map (· - 1),by
      rw[List.map_map];conv_lhs=>rw[<-List.map_id ps]
      exact List.map_congr_left fun x hx=>by have:=(List.pairwise_cons.1 hp).1 x hx;dsimp;omega⟩
    have hsm:StrictMono (· +1:Nat->Nat):=fun _ _ h=>Nat.succ_lt_succ h
    have hne_nil:∀ q,eO (i :: J) hI w q->q≠[]:=by
     rintro _ ⟨_,rfl,_⟩ rfl;simp[cD,dM] at hdesc
    refine⟨fun⟨p,hp,hmin,hd'⟩=> ?_,fun⟨p',hp',hmin',hd'⟩=> ?_⟩
    · rcases p with _ | ⟨t₀,ps⟩;· exact absurd rfl (hne_nil _ hp)
      have ht0:t₀=0:=by
       by_contra hne
       obtain⟨k,hk⟩:=me hd (cD (i :: J) hI (t₀ :: ps)) i (by rwa[hp.2.1])
       let q:=0 :: (t₀ :: ps).eraseIdx k.1
       have hsq':cD (i :: J) hI q=i :: (cD (i :: J) hI (t₀ :: ps)).eraseIdx k.1:=by
        change(i :: J)[0 % m]'(Nat.mod_lt 0 hI) :: List.map _ _=_
        rw[<-List.eraseIdx_map];rfl
       have hprq:cs.wordProd (cD (i :: J) hI q)=w:=by
        rw[hsq',CoxeterSystem.wordProd_cons,<-hk,hp.2.1,<-mul_assoc,
         cs.simple_mul_simple_self,one_mul]
       refine hmin q ⟨List.pairwise_cons.2 ⟨fun x hx=> ?_,
        hp.1.sublist (List.eraseIdx_sublist _ _)⟩,hprq,?_⟩ (List.Lex.rel (by omega))
       · rcases List.mem_cons.1 (List.mem_of_mem_eraseIdx hx) with rfl | h
         · omega
         · linarith[(List.pairwise_cons.1 hp.1).1 x h]
       · have h0:cs.length w=(cD (i :: J) hI (t₀ :: ps)).length:=hp.2.1▸hp.2.2
         rw[CoxeterSystem.IsReduced,hprq,h0,hsq',List.length_cons,
          List.length_eraseIdx_of_lt k.2];have:=k.2;omega
      subst ht0;obtain⟨p',rfl⟩:=hunmap ps hp.1
      exact⟨p',(hrl p').1 hp,fun q' hq' hl=>hmin _ ((hrl q').2 hq')
       (List.Lex.cons ((jw hsm _ _).2 hl)),hI'm.symm▸(hdn p').1 hd'⟩
    · refine⟨0 :: p'.map (· +1),(hrl p').2 hp',fun q hq hl=> ?_,(hdn p').2 (hI'm▸hd')⟩
      rcases q with _ | ⟨q₀,qs⟩;· exact absurd rfl (hne_nil _ hq)
      cases hl with
      | rel h=>omega
      | cons hl'=>
       obtain⟨q',rfl⟩:=hunmap qs hq.1;exact hmin' q' ((hrl q').1 hq) ((jw hsm _ _).1 hl')
  · simp only[List.map_cons,bh hIs (mt hinv.1 hdesc)]
    have hno0:∀ p,eO (i :: J) hI w p->gF m p->∀ t∈p,t % m≠0:=by
     intro p hp hdn
     have h0n:0∉p:=fun h0=>by
      rcases p with _ | ⟨t₀,ps⟩;· simp at h0
      have ht0:t₀=0:=(List.mem_cons.1 h0).elim Eq.symm fun h=>
       by have:=(List.pairwise_cons.1 hp.1).1 0 h;omega
      subst ht0;have:=(mg (a:=i) (ω:=cD (i :: J) hI ps) (by simpa[cD] using hp.2.2)).2
      have hpr:cs.wordProd (i :: cD (i :: J) hI ps)=w:=by simpa[cD] using hp.2.1
      exact hdesc ((kE hd i w).2 (hpr▸this))
     suffices ∀ k t,t∈p->t/m=k->t % m≠0 from fun t ht=>this _ t ht rfl
     intro k;induction k with
     | zero=>
      intro t ht hd0 hm';have ht0:t=0:=by have:=Nat.div_add_mod t m;rw[hd0,hm'] at this;omega
      exact h0n (ht0▸ht)
     | succ k ihk=>
      intro t ht hdk hm';obtain⟨s,hs,hsd,hsm⟩:=hdn k 0 ⟨t,ht,hdk,hm'⟩;exact ihk s hs hsd hsm
    rcases J with _ | ⟨j₀,J'⟩
    · simp only[List.map_nil,fr]
      refine⟨fun⟨p,hp,_,hdn⟩=> ?_,fun h1=> ?_⟩
      · rcases p with _ | ⟨t,ps⟩
        · exact hp.2.1▸map_one _
        · exact absurd (Nat.mod_one t) (hno0 _ hp hdn t List.mem_cons_self)
      · obtain rfl:w=1:=kD hd (h1.trans (map_one _).symm)
        exact⟨[],⟨.nil,rfl,by simp[CoxeterSystem.IsReduced,cD]⟩,
         by simp,by rintro _ _ ⟨_,⟨⟩,_⟩⟩
    · set J:=j₀ :: J';set m':=J.length
      have hmm':m=m'+1:=rfl;have hndJ:=(List.nodup_cons.1 hnd).2;have hJ:0< m':=Nat.succ_pos _
      have hih:=ih (m'+cs.length w) (by change m'+_< m+_;omega) J hndJ hJ w rfl
      rw[<-hih];let emb (u:Nat):=u % m'+1+m*(u/m')
      have hdm:∀ u,emb u/m=u/m'/\emb u % m=u % m'+1:=fun u=>by
       have hlt:u % m'+1< m:=Nat.succ_lt_succ (Nat.mod_lt u hJ)
       exact⟨by
        rw[Nat.add_mul_div_left _ _ hm0,Nat.div_eq_of_lt hlt,zero_add],
        by rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]⟩
      have hmo:StrictMono emb:=fun a b hab=>by
       have ha:=(Nat.div_add_mod a m').symm;have hb:=(Nat.div_add_mod b m').symm
       have:=Nat.mod_lt a hJ;have:=Nat.mod_lt b hJ
       rcases lt_or_eq_of_le (Nat.div_le_div_right (c:=m') hab.le) with h | h
       · dsimp only[emb];nlinarith
       · dsimp only[emb];rw[h] at ha ⊢;omega
      have hlift:∀ q:List Nat,(∀ t∈q,t % m≠0)->∃ q',q=List.map emb q':=fun q hq=>by
       refine⟨q.map fun t=>t % m - 1+m'*(t/m),?_⟩
       rw[List.map_map];conv_lhs=>rw[<-List.map_id q]
       refine List.map_congr_left fun t ht=> ?_
       have:=hq t ht;have hlt:t % m-1< m':=by have:=Nat.mod_lt t hm0;omega
       dsimp[emb];rw[Nat.add_mul_div_left _ _ hJ,Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt hlt,Nat.mod_eq_of_lt hlt,zero_add]
       have:=Nat.div_add_mod t m;omega
      have hre:∀ q,eO (i :: J) hI w (q.map emb)↔eO J hJ w q:=fun q=>by
       have hs:cD (i :: J) hI (q.map emb)=cD J hJ q:=by
        simp only[cD,List.map_map];congr 1;funext u
        change(i :: J)[emb u % m]'(Nat.mod_lt _ hI)=J[u % m']'(Nat.mod_lt u hJ)
        simp only[(hdm u).2,List.getElem_cons_succ]
       simp[eO,hs,List.pairwise_map,hmo.lt_iff_lt]
      have hde:∀ q,gF m (q.map emb)↔gF m' q:=fun q=>
       ⟨fun h k r ⟨u,hu,hud,hum⟩=>by
        obtain⟨_,hs,hsd,hsm⟩:=h k (r+1)
         ⟨emb u,List.mem_map_of_mem hu,(hdm u).1.trans hud,by simp[(hdm u).2,hum]⟩
        obtain⟨v,hv,rfl⟩:=List.mem_map.1 hs
        exact⟨v,hv,(hdm v).1.symm.trans hsd,by have:=(hdm v).2;omega⟩,
        fun h k r ⟨_,hs,hsd,hsm⟩=>by
         obtain⟨u,hu,rfl⟩:=List.mem_map.1 hs
         obtain⟨v,hv,hvd,hvm⟩:=h k (u % m') ⟨u,hu,(hdm u).1.symm.trans hsd,rfl⟩
         exact⟨emb v,List.mem_map_of_mem hv,(hdm v).1.trans hvd,
          by rw[(hdm v).2,hvm,<-(hdm u).2,hsm]⟩⟩
      refine⟨fun⟨p,hp,hmin,hd'⟩=> ?_,fun hJs=> ?_⟩
      · obtain⟨p',rfl⟩:=hlift p (hno0 p hp hd')
        exact⟨p',(hre p').1 hp,fun q' hq' hl=>hmin _ ((hre q').2 hq')
         ((jw hmo _ _).2 hl),(hde p').1 hd'⟩
      · have hwW:=a5 _ _ (js hd hndJ) (hih.1 hJs)
        obtain⟨p',hp',hmin',hd'⟩:=hJs
        refine⟨p'.map emb,(hre p').2 hp',fun q hq hl=> ?_,(hde p').2 hd'⟩
        have hni:=n7 hd hnd hwW hq.2.2 hq.2.1
         (fun _ ha=>by obtain⟨t,_,rfl⟩:=List.mem_map.1 ha;exact List.getElem_mem _)
        obtain⟨q',rfl⟩:=hlift q fun t ht hm0'=>hni <| by
         have:(i :: J)[t % m]'(Nat.mod_lt t hI)∈cD (i :: J) hI q:=
          List.mem_map_of_mem (f:=fun s=>(i :: J)[s % m]'(Nat.mod_lt s hI)) ht
         simpa[hm0'] using this
        exact hmin' q' ((hre q').1 hq) ((jw hmo _ _).1 hl)
lemma n9(n:Nat)(c:Equiv.Perm (Fin (n+2)))(w:W (n+2)):
 Sortable c w↔ao (bj (n+2) (Nat.le_add_left 2 n) c) (aZ (Nat.le_add_left 2 n) w):=by
 let I:=(List.finRange (n+2)).map c
 have hI:0< I.length:=by simp[I]
 have hr:∀ u p,eO I hI u p↔ReducedPositions c u p:=fun u p=>by
  simp[eO,ReducedPositions,cD,subword,I]
 have hiff:Sortable c w↔jv I hI w:=by simp only[Sortable,jv,gF,hr,show I.length=n+2 by simp[I]]
 exact hiff.trans (n8 (Nat.le_add_left 2 n) I ((List.nodup_finRange _).map c.injective) hI w)
lemma oa(n:Nat)(c:Equiv.Perm (Fin (n+2))):
 intervalCount c=fX (bj (n+2) (Nat.le_add_left 2 n) 1):=by
 have hd:=Nat.le_add_left 2 n;set Δ:=bj (n+2) hd c;have hΔ:=dy hd c;rw[<-n3 hΔ (jt hd c)]
 have hsurj:∀ x,ao Δ x->∃ g:W (n+2),aZ hd g=x:=fun x hx=>
  Subgroup.closure_induction (by
    rintro _ ⟨_,hr,rfl⟩;obtain⟨i,_,rfl⟩:=List.mem_map.1 hr
    exact⟨(coxeter (n+2)).simple i,f6 hd i⟩)
   ⟨1,map_one _⟩ (fun _ _ _ _ ⟨g₁,e₁⟩ ⟨g₂,e₂⟩=>⟨g₁*g₂,by simp[e₁,e₂]⟩)
   (fun _ _ ⟨g,e⟩=>⟨g⁻¹,by simp[e]⟩) (a5 Δ x hΔ hx)
 have hsiff:=n9 n c;have hwiff:=n6 hd c
 have hlin:∀ a b,LinearInterval c a b↔cR Δ (aZ hd a) (aZ hd b):=fun a b=>by
  refine⟨fun⟨ha,hb,hab,h⟩=>⟨(hsiff a).1 ha,(hsiff b).1 hb,(hwiff a b).1 hab,
   fun u v hu hau hub hv hav hvb=> ?_⟩,
   fun⟨ha,hb,hab,h⟩=>⟨(hsiff a).2 ha,(hsiff b).2 hb,(hwiff a b).2 hab,
    fun u v ⟨hu,hau,hub⟩ ⟨hv,hav,hvb⟩=>
     (h _ _ ((hsiff u).1 hu) ((hwiff a u).1 hau) ((hwiff u b).1 hub)
      ((hsiff v).1 hv) ((hwiff a v).1 hav) ((hwiff v b).1 hvb)).imp
      (hwiff u v).2 (hwiff v u).2⟩⟩
  obtain⟨gu,rfl⟩:=hsurj u hu;obtain⟨gv,rfl⟩:=hsurj v hv
  exact(h gu gv ⟨(hsiff gu).2 hu,(hwiff a gu).2 hau,(hwiff gu b).2 hub⟩
   ⟨(hsiff gv).2 hv,(hwiff a gv).2 hav,(hwiff gv b).2 hvb⟩).imp
   (hwiff gu gv).1 (hwiff gv gu).1
 refine Nat.card_congr (Equiv.ofBijective
  (fun p:{p:W (n+2) × W (n+2) // LinearInterval c p.1 p.2}=>
   (⟨(aZ hd p.1.1,aZ hd p.1.2),(hlin _ _).1 p.2⟩: {q:ae (n+2) × ae (n+2) // cR Δ q.1 q.2}))
  ⟨fun p₁ p₂ h=>Subtype.ext (Prod.ext (kD hd (congrArg (·.1.1) h))
   (kD hd (congrArg (·.1.2) h))),
   fun⟨⟨x,y⟩,hxy⟩=>by
    obtain⟨a,rfl⟩:=hsurj x hxy.1;obtain⟨b,rfl⟩:=hsurj y hxy.2.1
    exact⟨⟨(a,b),(hlin a b).2 hxy⟩,rfl⟩⟩)
end
section
lemma ob:fX (bj 2 le_rfl 1)=8:=by
 have hd:2<=2:=le_rfl;set Δ:=bj 2 hd 1;have hΔ:=dy hd 1;set a0:=am 2 hd 0;set a1:=am 2 hd 1
 have hΔeq:Δ=[a0,a1]:=rfl;have ha01:a0≠a1:=fun h=>by have:=fk hd h;omega
 have hd01:dot a0 a1=0:=by simp[a0,a1,iF]
 have hm0:a0∈Δ:=List.mem_cons_self;have hm1:a1∈Δ:=List.mem_cons_of_mem _ List.mem_cons_self
 have hps:∀ r:V 2,r∈posRoots 2->aa [r]={r}:=fun r hr=>by
  have hs:O [r]:=⟨fun _ h=>List.mem_singleton.1 h▸hr,by simp⟩
  refine Finset.Subset.antisymm (fun β hβ=> ?_)
   (singleton_subset_iff.2 (aT hs List.mem_cons_self))
  have he:=cw hs (af hβ);rw[show ([r]:List (V 2)).toFinset={r} by simp,sum_singleton] at he
  have:=bn hs hβ List.mem_cons_self
  have hd2:=(bv.1 (aH.1 hβ).1).1;rw[he,eF,cY,(bv.1 hr).1] at hd2
  rw[he,show ag [r] β r=1 by nlinarith,one_smul];exact mem_singleton_self r
 have hpe:aa Δ={a0,a1}:=by
  refine Finset.Subset.antisymm (fun β hβ=> ?_) fun β hβ=>by
   rcases mem_insert.1 hβ with rfl | h
   · exact aT hΔ hm0
   · exact mem_singleton.1 h▸aT hΔ hm1
  have he:=cw hΔ (af hβ)
  rw[show Δ.toFinset={a0,a1} by
   ext;simp[hΔeq],
   sum_insert (by simp[ha01]),sum_singleton] at he
  set c0:=ag Δ β a0;set c1:=ag Δ β a1;have hc0:0<= c0:=bn hΔ hβ hm0
  have hc1:0<= c1:=bn hΔ hβ hm1;have hd2:=(bv.1 (aH.1 hβ).1).1;rw[he] at hd2
  simp only[c9,cd,eF,cY,show dot a0 a0=2 from (bv.1 (dh hd 0)).1,
   show dot a1 a1=2 from (bv.1 (dh hd 1)).1,
   hd01,aL a1 a0] at hd2
  by_cases h0:c0=0
  · rw[he,h0,show c1=1 by nlinarith];simp
  · have h1:1<= c0:=by omega
    have h2:c0*c0<=1:=by nlinarith[mul_self_nonneg c1]
    have hc01:c0=1:=by nlinarith
    rw[he,hc01,show c1=0 by nlinarith];simp
 let f:Bool × Bool->aN 2
  | (false,false)=> .neg a0 | (false,true)=> .neg a1
  | (true,false)=> .pos a1 | (true,true)=> .pos a0
 have hfm:∀ x,f x∈aG Δ:=by rintro⟨_ | _,_ | _⟩<;>simp[f,bz,hpe,hm0,hm1]
 have her0:Δ.erase a0=[a1]:=by change [a0,a1].erase a0=[a1];simp
 have her1:Δ.erase a1=[a0]:=by
  change [a0,a1].erase a1=[a0];rw[List.erase_cons_tail (by simp[ha01]),List.erase_cons_head]
 have hpp:aV Δ (.pos a0) (.pos a1):=by
  have h0:aV [a0,a1] (.neg a0) (.neg a1):=(d7 hΔ hm0 (hfm (false,true))).2
    (Or.inr (by rw[her0,bz];exact Or.inl ⟨a1,List.mem_cons_self,rfl⟩))
  have h1:=(eV (g:=a0) (Δ':=[a1]) hΔ (hfm (false,false)) (hfm (false,true))).1 h0
  simp only[f,aj,↓reduceIte,if_neg ha01.symm] at h1;have hΔ':O [a1,a0]:=hΔ.rotate
  have h2:=(eV hΔ' (bz.2 (Or.inr ⟨a0,aT hΔ' (by simp),rfl⟩))
   (bz.2 (Or.inl ⟨a1,List.mem_cons_self,rfl⟩))).1 h1
  rw[bY (dh hd 1) (dh hd 0) ha01] at h2;have htr:ac a1 a0=a0:=by simp[ac,aL a1 a0,hd01]
  rw[show aj a1 (.neg a1)= .pos a1 by simp[aj]] at h2;rwa[htr] at h2
 let R2 (x y:Bool × Bool):Prop:=x.1=y.1\/x.2=y.2
 have hn0:∀ y,aV Δ (.neg a0) (f y)↔y≠(true,true):=fun y=>by
  rw[d7 hΔ hm0 (hfm y),her0,bz,hps a1 (dh hd 1)]
  rcases y with ⟨_ | _,_ | _⟩<;>simp[f,ha01,ha01.symm]
 have hn1:∀ y,aV Δ (.neg a1) (f y)↔y≠(true,false):=fun y=>by
  rw[d7 hΔ hm1 (hfm y),her1,bz,hps a0 (dh hd 0)]
  rcases y with ⟨_ | _,_ | _⟩<;>simp[f,ha01,ha01.symm]
 have hiff:∀ x y,aV Δ (f x) (f y)↔R2 x y:=by
  have hs:∀ u v,aV Δ u v↔aV Δ v u:=fun _ _=>⟨eM,eM⟩
  rintro⟨_ | _,_ | _⟩ ⟨_ | _,_ | _⟩
  exacts[iff_of_true (fi hΔ (hfm (false,false))) (Or.inl rfl),
   by simpa[R2] using hn0 (false,true),by simpa[R2] using hn0 (true,false),
   by simpa[R2] using hn0 (true,true),by simpa[R2] using hn1 (false,false),
   iff_of_true (fi hΔ (hfm (false,true))) (Or.inl rfl),
   by simpa[R2] using hn1 (true,false),by simpa[R2] using hn1 (true,true),
   by rw[hs];simpa[R2] using hn0 (true,false),
   by rw[hs];simpa[R2] using hn1 (true,false),
   iff_of_true (fi hΔ (hfm (true,false))) (Or.inl rfl),
   iff_of_true (eM hpp) (Or.inl rfl),
   by rw[hs];simpa[R2] using hn0 (true,true),
   by rw[hs];simpa[R2] using hn1 (true,true),
   iff_of_true hpp (Or.inl rfl),
   iff_of_true (fi hΔ (hfm (true,true))) (Or.inl rfl)]
 let U2:Finset (Bool × Bool):=univ
 let e:{x // x∈U2}≃{y // y∈aG Δ}:=Equiv.ofBijective (fun x=>⟨f x.1,hfm x.1⟩)
  ⟨by
   rintro⟨⟨_ | _,_ | _⟩,_⟩ ⟨⟨_ | _,_ | _⟩,_⟩ h<;> simp[f,ha01,ha01.symm] at h ⊢,
   fun⟨y,hy⟩=>by
    rcases bz.1 hy with ⟨r,hr,rfl⟩ | ⟨r,hr,rfl⟩
    · simp only[hΔeq,List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      exacts[⟨⟨(false,false),mem_univ _⟩,rfl⟩,⟨⟨(false,true),mem_univ _⟩,rfl⟩]
    · simp only[hpe,mem_insert,mem_singleton] at hr
      rcases hr with rfl | rfl
      exacts[⟨⟨(true,true),mem_univ _⟩,rfl⟩,⟨⟨(true,false),mem_univ _⟩,rfl⟩]⟩
 rw[jr hΔ,kB,<-ku 2 e fun a b=>(hiff a.1 b.1).symm]
 have hfc2:cS U2 R2 2=4:=by
  let A:Finset (Finset (Bool × Bool)):=univ.image fun b:Bool=>{(b,false),(b,true)}
  let B:Finset (Finset (Bool × Bool)):=univ.image fun b:Bool=>{(false,b),(true,b)}
  have heq:(bm U2 R2).filter (fun F=>F.card=2)=A∪B:=by
   ext F;simp only[A,B,mem_filter,bm,mem_powerset,mem_union,mem_image,mem_univ,true_and]
   refine⟨fun⟨⟨_,hpw⟩,hc⟩=> ?_,?_⟩
   · obtain⟨⟨x1,x2⟩,⟨y1,y2⟩,hab,rfl⟩:=card_eq_two.1 hc
     have hr:=hpw (x1,x2) (by simp) (y1,y2) (by simp)
     cases x1<;>cases x2<;>cases y1<;>cases y2<;>simp[R2] at hab hr
     exacts[Or.inl ⟨false,rfl⟩,Or.inr ⟨false,rfl⟩,Or.inl ⟨false,pair_comm _ _⟩,
      Or.inr ⟨true,rfl⟩,Or.inr ⟨false,pair_comm _ _⟩,Or.inl ⟨true,rfl⟩,
      Or.inr ⟨true,pair_comm _ _⟩,Or.inl ⟨true,pair_comm _ _⟩]
   · rintro(⟨_ | _,rfl⟩ | ⟨_ | _,rfl⟩)<;>
      exact⟨⟨subset_univ _,by simp[R2]⟩,by simp⟩
  have hne:∀ (p q r s:Bool × Bool),p≠r->p≠s->({p,q}:Finset _)≠{r,s}:=
   fun p q r s h1 h2 h=>by
    have hp:p∈({r,s}:Finset _):=h▸mem_insert_self p {q};simp[h1,h2] at hp
  rw[cS,heq,card_union_of_disjoint (disjoint_left.2 fun _ h1 h2=>by
   obtain⟨b1,_,rfl⟩:=mem_image.1 h1;obtain⟨b2,_,h⟩:=mem_image.1 h2
   cases b1<;>cases b2
   · exact hne (false,true) (false,false) (false,false) (true,false) (by simp) (by simp)
      (by rw[pair_comm];exact h.symm)
   · exact hne (false,false) (false,true) (false,true) (true,true) (by simp) (by simp) h.symm
   · exact hne (true,true) (true,false) (false,false) (true,false) (by simp) (by simp)
      (by rw[pair_comm];exact h.symm)
   · exact hne (true,false) (true,true) (false,true) (true,true) (by simp) (by simp) h.symm),
   card_image_of_injective _ (by
    rintro(_ | _) (_ | _) h<;>
    first | rfl | exact absurd h (hne _ _ _ _ (by simp) (by simp))),
   card_image_of_injective _ (by
    rintro(_ | _) (_ | _) h<;>
    first | rfl | exact absurd h (hne _ _ _ _ (by simp) (by simp)))]
  simp
 have hfc1:cS U2 R2 1=4:=by
  rw[cS,show (bm U2 R2).filter (fun F=>F.card=1)=U2.image ({·}) by
   ext F;simp only[mem_filter,bm,mem_powerset,mem_image,U2,mem_univ,true_and,card_eq_one]
   exact⟨fun⟨_,x,hx⟩=>⟨x,hx.symm⟩,by rintro⟨x,rfl⟩;simp[R2]⟩,
   card_image_of_injective _ singleton_injective];simp[U2]
 have hfak:cW U2 R2 2 2=0:=by
  rw[cW,card_eq_zero,filter_eq_empty_iff]
  intro F _ ⟨hc,hak⟩;obtain rfl:F=∅:=card_eq_zero.1 (by omega)
  have:=hak.2.2;rw[show bN U2 R2 ∅=U2 by ext;simp[bN]] at this;simp[U2] at this
 simp[eN,hfc2,hfc1,hfak]
def ai(d:Nat)(i j:Fin d):Nat:=(j.1+d-i.1) % d
lemma b7{d:Nat}(hd:0< d)(i j:Fin d):ai d i j< d:=Nat.mod_lt _ hd
lemma bR{d:Nat}(i j:Fin d): ai d i j=if i.1<= j.1 then j.1-i.1 else j.1+d-i.1:=by
 have:=i.2;have:=j.2;unfold ai;split_ifs
 · rw[show j.1+d-i.1=(j.1-i.1)+d*1 by
    omega,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (by omega)]
 · exact Nat.mod_eq_of_lt (by omega)
lemma cr{d:Nat}(i:Fin d):ai d i i=0:=by simp[bR]
lemma iG{d:Nat}(i j:Fin d):ai d i j=0↔i=j:=by
 rw[bR,Fin.ext_iff];have:=i.2;have:=j.2;split_ifs<;>omega
lemma oc{d:Nat}(hd:1<= d)(i:Fin d):
 (if i.1=0 then d-1 else i.1-1)< d:=by have:=i.2;split_ifs<;>omega
def bU{d:Nat}(hd:1<= d)(i:Fin d):Fin d:=⟨if i.1=0 then d-1 else i.1-1,oc hd i⟩
lemma mh{d:Nat}(hd:1<= d)(i j:Fin d): ai d (bU hd i) (bU hd j)=ai d i j:=by
 simp only[bR,bU];have:=i.2;have:=j.2;split_ifs<;>omega
lemma od{d:Nat}(hd:1<= d):Function.Injective (bU hd):=fun i j h=>by
 have h1:=congrArg Fin.val h;have:=i.2;have:=j.2;ext;dsimp[bU] at h1;split_ifs at h1<;>omega
def bt(d:Nat)(i j p:Fin d):Prop:=0< ai d i p/\ai d i p< ai d i j
def dU(d:Nat)(i₁ j₁ i₂ j₂:Fin d):Prop:=ai d i₂ i₁+ai d i₁ j₁<= ai d i₂ j₂
def eY(d:Nat)(i₁ j₁ i₂ j₂:Fin d):Prop:=ai d i₁ j₁+ai d j₁ i₂+ai d i₂ j₂<= d
inductive an (d:Nat):Type
 | r0 (p:Fin d) | r1 (p:Fin d) | aQ (i j:Fin d)
 deriving DecidableEq
def a3(d:Nat):Finset (an d):=univ.image an.r0∪univ.image an.r1∪
  ((univ×ˢuniv).filter fun p:Fin d × Fin d=>2<= ai d p.1 p.2).image fun p=>an.aQ p.1 p.2
lemma bB{d:Nat}{x:an d}:
 x∈a3 d↔match x with | .r0 _=>True | .r1 _=>True | .aQ i j=>2<= ai d i j:=by
 cases x<;>simp[a3]
lemma kF{d:Nat}(hd:3<= d):(a3 d).card=d*d:=by
 unfold a3
 rw[card_union_of_disjoint (disjoint_left.2 fun _ h1 h2=>by
  obtain⟨_,_,rfl⟩:=mem_image.1 h2
  rcases mem_union.1 h1 with h | h<;> (obtain⟨_,_,e⟩:=mem_image.1 h;cases e)),
  card_union_of_disjoint (disjoint_left.2 fun _ h1 h2=>by
   obtain⟨_,_,rfl⟩:=mem_image.1 h1;obtain⟨_,_,e⟩:=mem_image.1 h2;cases e),
  card_image_of_injective _ (fun _ _ h=>an.r0.inj h),
  card_image_of_injective _ (fun _ _ h=>an.r1.inj h),
  card_image_of_injective _ fun⟨_,_⟩ ⟨_,_⟩ h=>
   Prod.ext (an.aQ.inj h).1 (an.aQ.inj h).2,card_fin]
 have hP:((univ×ˢuniv).filter fun p:Fin d × Fin d=>2<= ai d p.1 p.2).card=d*(d - 2):=by
  rw[show d*(d-2)=(univ:Finset (Fin d × Fin (d-2))).card by simp]
  refine(card_bij (fun(p:Fin d × Fin (d - 2)) _=>
   (p.1,(⟨(p.1.1+p.2.1+2) % d,Nat.mod_lt _ (by omega)⟩:Fin d))) ?_ ?_ ?_).symm
  · rintro⟨i,k⟩ -
    have hm0:∀ x < d-2,(i.1+x+2) % d= if i.1+x+2< d then i.1+x+2 else i.1+x+2 - d:=fun x hx=>by
     have:=i.2;split_ifs
     · exact Nat.mod_eq_of_lt ‹_›
     · conv_lhs=>rw[show i.1+x+2=(i.1+x+2-d)+d*1 by omega]
       rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    have hdm:ai d i ⟨(i.1+k.1+2) % d,Nat.mod_lt _ (by omega)⟩=k.1+2:=by
     rw[bR];set v:=(i.1+k.1+2) % d;change(if i.1<= v then v-i.1 else v+d-i.1)=k.1+2
     have:=i.2;have:=k.2;rw[show v=_ from hm0 k.1 k.2];split_ifs<;>omega
    exact mem_filter.2 ⟨by simp,by rw[hdm];omega⟩
  · rintro⟨i₁,k₁⟩ - ⟨i₂,k₂⟩ - h
    obtain rfl:i₁=i₂:=(Prod.mk.inj h).1
    have he:(i₁.1+k₁.1+2) % d=(i₁.1+k₂.1+2) % d:=congrArg (fun p:Fin d × Fin d=>p.2.1) h
    have:=i₁.2;have hk1:=k₁.2;have hk2:=k₂.2
    refine Prod.ext rfl (Fin.ext ?_)
    have m1:∀ x < d-2,(i₁.1+x+2) % d=
     if i₁.1+x+2< d then i₁.1+x+2 else i₁.1+x+2 - d:=fun x hx=>by
     split_ifs
     · exact Nat.mod_eq_of_lt ‹_›
     · conv_lhs=>rw[show i₁.1+x+2=(i₁.1+x+2-d)+d*1 by omega]
       rw[Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
    rw[m1 k₁.1 hk1,m1 k₂.1 hk2] at he;change k₁.1=k₂.1;split_ifs at he<;>omega
  · rintro⟨i,j⟩ hp
    have h2:2<= ai d i j:=(mem_filter.1 hp).2;have:=b7 (by omega) i j
    refine⟨(i,⟨ai d i j-2,by omega⟩),mem_univ _,Prod.ext rfl (Fin.ext ?_)⟩
    dsimp;rw[show i.1+(ai d i j-2)+2=i.1+ai d i j by omega,bR]
    have:=i.2;have:=j.2;split_ifs
    · rw[show i.1+(j.1-i.1)=j.1 by omega,Nat.mod_eq_of_lt j.2]
    · rw[show i.1+(j.1+d-i.1)=j.1+d*1 by
       omega,
       Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.2]
 rw[hP];zify[show 2<= d by omega];ring
def aI(d:Nat):an d->an d->Prop
 | .r0 _,.r0 _ | .r1 _,.r1 _=>True
 | .r0 p,.r1 q | .r1 q,.r0 p=>p=q
 | .r0 p,.aQ i j | .aQ i j,.r0 p | .r1 p,.aQ i j | .aQ i j,.r1 p=> ¬ bt d i j p
 | .aQ i₁ j₁,.aQ i₂ j₂=>
  dU d i₁ j₁ i₂ j₂\/dU d i₂ j₂ i₁ j₁\/eY d i₁ j₁ i₂ j₂
lemma h4{d:Nat}{x y:an d}:aI d x y↔aI d y x:=by
 have hd':∀ i₁ j₁ i₂ j₂:Fin d,eY d i₁ j₁ i₂ j₂->eY d i₂ j₂ i₁ j₁:=by
  intro a b c e;simp only[eY,bR];have:=a.2;have:=b.2;have:=c.2;have:=e.2;split_ifs<;>omega
 cases x<;>cases y<;>simp only[aI,eq_comm]
 tauto
def bG{d:Nat}(hd:1<= d):an d->an d
 | .r0 p=> .r1 (bU hd p) | .r1 p=> .r0 (bU hd p)
 | .aQ i j=> .aQ (bU hd i) (bU hd j)
lemma kG{d:Nat}(hd:1<= d){x:an d}(hx:x∈a3 d): bG hd x∈a3 d:=by
 cases x<;>simp only[bG,bB,mh] at hx ⊢;exact hx
lemma oe{d:Nat}(hd:1<= d)(x y:an d): aI d (bG hd x) (bG hd y)↔aI d x y:=by
 cases x<;>cases y<;> simp[bG,aI,bt,dU,eY,mh,(od hd).eq_iff,eq_comm]
def aR{d:Nat}(hd:3<= d):an d->aN d
 | .r0 p=>if p.1=0 then .neg (am d (Nat.le_of_succ_le hd) ⟨0,Nat.zero_lt_of_lt hd⟩)
  else .pos (eVec p-eVec ⟨0,Nat.zero_lt_of_lt hd⟩)
 | .r1 p=>if p.1=0 then .neg (am d (Nat.le_of_succ_le hd) ⟨1,lt_of_lt_of_le Nat.one_lt_two
  (Nat.le_of_succ_le hd)⟩)
  else .pos (eVec p+eVec ⟨0,Nat.zero_lt_of_lt hd⟩)
 | .aQ i j=>
  let m:Fin d:=⟨min (i.1+1) (d-1),
   min_lt_of_right_lt (Nat.sub_lt (Nat.zero_lt_of_lt hd) Nat.one_pos)⟩
  if j.1=0 then .neg (am d (Nat.le_of_succ_le hd) m)
  else if i.1< j.1 then .pos (eVec j-eVec m)
  else .pos (eVec i+eVec j)
lemma mj{d:Nat}(hd:2<= d){v:V d}(hv:v∈posRoots d)
 (c:Fin d->Nat) (hs:∑ m:Fin d,(c m:Int)•am d hd m=v):
 v∈aa (bj d hd 1)/\ ∀ m:Fin d,ag (bj d hd 1) v (am d hd m)=c m:=by
 set Δ:=bj d hd 1
 have hto:Δ.toFinset=univ.image (am d hd):=by
  ext r;simp only[List.mem_toFinset,mem_image,mem_univ,true_and]
  exact⟨fun h=>by
   obtain⟨i,_,rfl⟩:=List.mem_map.1 h;exact⟨i,rfl⟩,
   by rintro⟨i,rfl⟩;exact cj hd 1 i⟩
 let cf (r:V d):Nat:=if h:∃ m,am d hd m=r then c h.choose else 0
 have hcf:∀ m,cf (am d hd m)=c m:=fun m=>by
  have h:∃ k,am d hd k=am d hd m:=⟨m,rfl⟩;simp only[cf,dif_pos h,fk hd h.choose_spec]
 have hsum:v=∑ r∈Δ.toFinset,(cf r:Int)•r:=by
  rw[hto,sum_image fun _ _ _ _ h=>fk hd h]
  simpa only[hcf] using hs.symm
 exact⟨aH.2 ⟨hv,cf,hsum⟩,fun m=>by
  rw[cV (dy hd 1) (f:=fun r=>(cf r:Int)) hsum (cj hd 1 m),hcf]⟩
lemma eZ{d:Nat}(hd:2<= d){a b:Fin d}(hab:a.1< b.1): eVec b-eVec a∈aa (bj d hd 1)/\
  ∀ m:Fin d,ag (bj d hd 1) (eVec b-eVec a) (am d hd m)=
   if a.1+1<= m.1/\m.1<= b.1 then 1 else 0:=by
 suffices ∑ m:Fin d,((if a.1+1<= m.1/\m.1<= b.1 then 1 else 0:Nat):Int)•
  am d hd m=eVec b-eVec a by
  obtain⟨hp,hz⟩:=mj hd (iE hab) _ this;exact⟨hp,fun m=>by rw[hz];split_ifs<;>rfl⟩
 have htel:∀ n (hn:n< d),a.1<= n-> ∑ m:Fin d,(if a.1+1<= m.1/\m.1<= n then am d hd m else 0)=
   eVec ⟨n,hn⟩-eVec a:=by
  intro n;induction n with
  | zero=>
   intro hn ha;have ha0:a.1=0:=by omega
   rw[show a=⟨0,hn⟩ from Fin.ext ha0,sub_self]
   exact sum_eq_zero fun m _=>if_neg (by rw[show (⟨0,hn⟩:Fin d).1=0 from rfl];omega)
  | succ n ih=>
   intro hn ha;rcases eq_or_lt_of_le ha with he | hlt
   · have h0:a=⟨n+1,hn⟩:=Fin.ext he
     rw[h0,sub_self];exact sum_eq_zero fun m _=>if_neg (by dsimp;omega)
   · rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 hlt) with he | hlt'
     · rw[sum_eq_single ⟨n+1,hn⟩
        (fun m _ hm=>if_neg fun h=>hm (Fin.ext (by change m.1=n+1;omega))) (by simp),
        if_pos (by change a.1+1<= n+1/\n+1<= n+1;omega),
        am,if_neg (Nat.succ_ne_zero n)]
       exact congrArg (eVec ⟨n+1,hn⟩ - ·) (congrArg eVec (Fin.ext (by dsimp;omega)))
     · have hsplit:∀ m:Fin d,(if a.1+1<= m.1/\m.1<= n+1 then am d hd m else 0)=
        (if a.1+1<= m.1/\m.1<= n then am d hd m else 0)+
        (if m=⟨n+1,hn⟩ then am d hd m else 0):=fun m=>by
        by_cases hm:m=⟨n+1,hn⟩
        · subst hm;simp[show a.1<= n by omega]
        · have:m.1≠n+1:=fun e=>hm (Fin.ext e)
          simp only[if_neg hm,add_zero];congr 1;exact propext ⟨by omega,by omega⟩
       simp_rw[hsplit,sum_add_distrib,ih (by omega) (by omega),sum_ite_eq']
       simp only[mem_univ,↓reduceIte,am,if_neg (Nat.succ_ne_zero n)];dsimp;abel
 simpa[ite_smul] using htel b.1 b.2 hab.le
lemma iH{d:Nat}(hd:2<= d){b:Fin d}(hb1:1<= b.1):
 eVec b+eVec ⟨0,Nat.zero_lt_of_lt hd⟩∈aa (bj d hd 1)/\
  ∀ m:Fin d,ag (bj d hd 1) (eVec b+eVec ⟨0,Nat.zero_lt_of_lt hd⟩)
   (am d hd m)=if m.1=0\/(2<= m.1/\m.1<= b.1) then 1 else 0:=by
 let z0:Fin d:=⟨0,Nat.zero_lt_of_lt hd⟩
 let z1:Fin d:=⟨1,lt_of_lt_of_le Nat.one_lt_two hd⟩
 suffices ∑ m:Fin d,((if m.1=0\/(2<= m.1/\m.1<= b.1) then 1 else 0:Nat):Int)•
  am d hd m=eVec b+eVec z0 by
  obtain⟨hp,hz⟩:=mj hd (gE (by intro e;simp[z0,Fin.ext_iff] at e;omega)) _ this
  exact⟨hp,fun m=>by rw[hz];split_ifs<;>rfl⟩
 have h0:am d hd z0=eVec z1+eVec z0:=by simp[am,z0,z1]
 have hsp:∀ m:Fin d,((if m.1=0\/(2<= m.1/\m.1<= b.1) then 1 else 0:Nat):Int)•
  am d hd m=(if m=z0 then am d hd m else 0)+
  (if 2<= m.1/\m.1<= b.1 then am d hd m else 0):=fun m=>by
  by_cases hm:m=z0
  · subst hm;simp[z0]
  · have:m.1≠0:=fun e=>hm (Fin.ext e)
    simp only[this,if_neg hm,false_or,zero_add];split_ifs<;>simp
 simp_rw[hsp,sum_add_distrib,sum_ite_eq'];simp only[mem_univ,↓reduceIte,h0]
 by_cases h1:b.1=1
 · rw[sum_eq_zero fun m _=>if_neg (by omega),add_zero,show b=z1 from Fin.ext h1]
 · have hlt:z1.1< b.1:=by dsimp[z1];omega
   have hsum:=cw (dy hd 1) (af (eZ hd hlt).1)
   have hto:(bj d hd 1).toFinset=univ.image (am d hd):=by
    ext r;simp only[List.mem_toFinset,mem_image,mem_univ,true_and]
    exact⟨fun h=>by
     obtain⟨i,_,rfl⟩:=List.mem_map.1 h;exact⟨i,rfl⟩,
     by rintro⟨i,rfl⟩;exact cj hd 1 i⟩
   rw[hto,sum_image fun _ _ _ _ h=>fk hd h] at hsum
   simp only[(eZ hd hlt).2,z1,ite_smul,one_smul,zero_smul] at hsum;rw[<-hsum];abel
lemma jx{d:Nat}(hd:2<= d){a b:Fin d}(ha1:1<= a.1) (hab:a.1< b.1): eVec b+eVec a∈aa (bj d hd 1)/\
  ∀ m:Fin d,ag (bj d hd 1) (eVec b+eVec a) (am d hd m)=
   if m.1<= b.1 then (if 2<= m.1/\m.1<= a.1 then 2 else 1) else 0:=by
 obtain⟨hp1,hz1⟩:=iH hd (b:=b) (by omega)
 obtain⟨hp2,hz2⟩:=eZ hd (a:=⟨0,Nat.zero_lt_of_lt hd⟩) (b:=a) (by dsimp;omega)
 obtain⟨_,c1,hc1⟩:=aH.1 hp1;obtain⟨_,c2,hc2⟩:=aH.1 hp2
 have heq:eVec b+eVec a=(eVec b+eVec ⟨0,Nat.zero_lt_of_lt hd⟩)+
  (eVec a-eVec ⟨0,Nat.zero_lt_of_lt hd⟩):=by abel
 refine⟨aH.2 ⟨gE (Fin.ne_of_gt hab),fun r=>c1 r+c2 r,by
  simp only[Nat.cast_add,add_smul,sum_add_distrib];rw[<-hc1,<-hc2,heq]⟩,fun m=> ?_⟩
 rw[heq,cm (dy hd 1) (af hp1) (af hp2) (cj hd 1 m),hz1,hz2];dsimp;split_ifs<;>omega
lemma og{d:Nat}(hd:2<= d): (aa (bj d hd 1)).card<= d*(d-1):=by
 let P:=(univ×ˢuniv).filter fun p:Fin d × Fin d=>p.1.1< p.2.1
 have hsub:aa (bj d hd 1)⊆P.image (fun p=>eVec p.2 - eVec p.1)∪
  P.image (fun p=>eVec p.2+eVec p.1):=fun β hβ=>by
  obtain⟨hd2,hwt⟩:=bv.1 (aH.1 hβ).1
  have hbdd:∀ i,β i= -1\/β i=0\/β i=1:=fun i=>by have:=mem_Icc.1 (iY hd2.le i);omega
  let S:=(univ:Finset (Fin d)).filter fun i=>β i≠0
  have hsc:S.card=2:=Int.ofNat.inj <|
   calc (S.card:Int)=∑ i:Fin d,if β i≠0 then (1:Int) else 0:=by
         rw[sum_boole]
    _=∑ i:Fin d,β i*β i:=sum_congr rfl fun i _=>by rcases hbdd i with h | h | h<;>simp[h]
    _=(2:Int):=hd2
  obtain⟨i,j,hij,hs⟩:=card_eq_two.1 hsc
  have hpair:∃ a b:Fin d,a.1< b.1/\S={a,b}:=
   (lt_or_gt_of_ne (Fin.val_ne_of_ne hij)).elim (fun h=>⟨i,j,h,hs⟩)
    fun h=>⟨j,i,h,pair_comm i j▸hs⟩
  clear hij hs;obtain⟨i,j,hab,hs⟩:=hpair;have hij:i≠j:=Fin.ne_of_lt hab
  have hveq:β=β j•eVec j+β i•eVec i:=by
   ext k;simp only[Pi.add_apply,Pi.smul_apply,smul_eq_mul,eVec,Pi.single_apply]
   by_cases hkj:k=j
   · subst hkj;simp[hij.symm]
   · by_cases hki:k=i
     · subst hki;simp[hkj]
     · have hk0:β k=0:=by
        by_contra h;have hkS:k∈S:=mem_filter.2 ⟨mem_univ _,h⟩
        rw[hs] at hkS;simp[hki,hkj] at hkS
       simp[hkj,hki,hk0]
  have hmem:∀ x,x∈({i,j}:Finset _)->β x= -1\/β x=1:=fun x hx=>by
   have hne:=(mem_filter.1 (hs.symm▸hx)).2
   rcases hbdd x with h | h | h;exacts[Or.inl h,absurd h hne,Or.inr h]
  have hlt:=pow_lt_pow_right₀ (by norm_num:(1:Int)<3) hab
  have:(0:Int)<3^i.1:=by positivity
  rw[hveq,dK,gb,gb,iD,iD] at hwt
  rcases hmem j (by simp) with hj | hj<;>rcases hmem i (by simp) with hi | hi
  · rw[hj,hi] at hwt;simp only[neg_one_mul] at hwt;omega
  · rw[hj,hi] at hwt;simp only[neg_one_mul,one_mul] at hwt;omega
  · refine mem_union_left _ (mem_image.2 ⟨(i,j),mem_filter.2 ⟨by simp,hab⟩,?_⟩)
    rw[hveq,hj,hi];ext;simp[sub_eq_add_neg]
  · refine mem_union_right _ (mem_image.2 ⟨(i,j),mem_filter.2 ⟨by simp,hab⟩,?_⟩)
    rw[hveq,hj,hi];ext;simp
 have hPc:2*P.card+d=d*d:=by
  let Q:=(univ×ˢuniv).filter fun p:Fin d × Fin d=>p.2.1< p.1.1
  let D:=(univ:Finset (Fin d)).image fun i=>(i,i)
  have hPQ:Q.card=P.card:=card_bij (fun p _=>p.swap) (by simp[P,Q])
   (fun _ _ _ _ h=>Prod.swap_injective h)
   (fun p hp=>⟨p.swap,by simpa[P,Q] using hp,by simp⟩)
  have hun:(P∪Q∪D).card=(univ×ˢuniv:Finset (Fin d × Fin d)).card:=congrArg Finset.card (by
    ext⟨i,j⟩;simp only[P,Q,D,mem_union,mem_filter,mem_product,
     mem_univ,true_and,mem_image,Prod.mk.injEq,Fin.ext_iff,iff_true]
    rcases lt_trichotomy i.1 j.1 with h | h | h
    exacts[Or.inl (Or.inl h),Or.inr ⟨i,rfl,h⟩,Or.inl (Or.inr h)])
  rw[card_union_of_disjoint (disjoint_left.2 fun _ h1 h2=>by
   obtain⟨_,_,rfl⟩:=mem_image.1 h2
   rcases mem_union.1 h1 with h | h<;>simp[P,Q] at h),
   card_union_of_disjoint (disjoint_left.2 fun _ h1 h2=>by simp[P,Q] at h1 h2;omega),
   hPQ,card_image_of_injective _ fun _ _ h=>(Prod.mk.inj h).1,
   card_product,card_fin] at hun
  linarith
 have h2P:2*P.card=d*(d-1):=by zify[show 1<= d by omega] at hPc ⊢;linarith
 calc (aa (bj d hd 1)).card<=_:=card_le_card hsub
  _<=_:=card_union_le _ _
  _<= P.card+P.card:=Nat.add_le_add card_image_le card_image_le
  _=d*(d-1):=by omega
lemma iI{d:Nat}(hd:3<= d){x:an d}(hx:x∈a3 d): aR hd x∈aG (bj d (Nat.le_of_succ_le hd) 1):=by
 have hd2:=Nat.le_of_succ_le hd
 cases x with
 | r0 p=>
  simp only[aR];split_ifs
  · exact bz.2 (Or.inl ⟨_,cj hd2 1 _,rfl⟩)
  · exact bz.2 (Or.inr ⟨_,(eZ hd2 (by dsimp;omega)).1,rfl⟩)
 | r1 p=>
  simp only[aR];split_ifs
  · exact bz.2 (Or.inl ⟨_,cj hd2 1 _,rfl⟩)
  · exact bz.2 (Or.inr ⟨_,(iH hd2 (by omega)).1,rfl⟩)
 | aQ i j=>
  have h2:=bB.1 hx;simp only[bR] at h2;have:=i.2;have:=j.2;simp only[aR];split_ifs
  · exact bz.2 (Or.inl ⟨_,cj hd2 1 _,rfl⟩)
  · exact bz.2 (Or.inr ⟨_,(eZ hd2 (by split_ifs at h2<;>dsimp<;>omega)).1,rfl⟩)
  · exact bz.2 (Or.inr ⟨_,(jx hd2 (by omega) (by split_ifs at h2<;>omega)).1,rfl⟩)
lemma jy{d:Nat}(hd:3<= d){x y:an d} (hx:x∈a3 d) (hy:y∈a3 d) (he:aR hd x=aR hd y):x=y:=by
 have hd2:=Nat.le_of_succ_le hd
 have hsi:∀ a₁ b₁ a₂ b₂:Fin d,a₁.1< b₁.1->a₂.1< b₂.1->
  eVec b₁ - eVec a₁=eVec b₂ - eVec a₂->a₁=a₂/\b₁=b₂:=fun a₁ b₁ a₂ b₂ h1 h2 h=>by
  have hb:b₁=b₂:=by
   by_contra hne;have:=congrFun h b₁
   simp[eVec,Pi.single_apply,Fin.ne_of_gt h1,hne] at this;split_ifs at this;omega
  subst hb;refine⟨?_,rfl⟩;by_contra hne;have:=congrFun h a₁
  rw[Pi.sub_apply,Pi.sub_apply] at this
  simp only[eVec,Pi.single_apply,if_neg (Fin.ne_of_lt h1),↓reduceIte,if_neg hne] at this;omega
 have hai:∀ a₁ b₁ a₂ b₂:Fin d,a₁.1< b₁.1->a₂.1< b₂.1->
  eVec b₁+eVec a₁=eVec b₂+eVec a₂->a₁=a₂/\b₁=b₂:=fun a₁ b₁ a₂ b₂ h1 h2 h=>by
  have hm:∀ u,u=b₁\/u=a₁↔u=b₂\/u=a₂:=fun u=>by
   have:=congrFun h u;simp only[Pi.add_apply,eVec,Pi.single_apply] at this
   split_ifs at this<;>simp_all
  rcases(hm b₁).1 (Or.inl rfl) with rfl | rfl
  · rcases(hm a₁).1 (Or.inr rfl) with rfl | rfl<;>[omega;exact⟨rfl,rfl⟩]
  · rcases(hm b₂).2 (Or.inl rfl) with rfl | rfl<;>omega
 have hsna:∀ a₁ b₁ a₂ b₂:Fin d,a₁.1< b₁.1->eVec b₁ - eVec a₁≠eVec b₂+eVec a₂:=
  fun a₁ b₁ a₂ b₂ h1 h=>by
   have:=congrFun h a₁;simp[eVec,Pi.single_apply,Fin.ne_of_lt h1] at this
   split_ifs at this<;>omega
 let z0:Fin d:=⟨0,by omega⟩;let z1:Fin d:=⟨1,by omega⟩
 have hk:∀ z∈a3 d,(∃ m:Fin d,aR hd z= .neg (am d hd2 m)/\
   z=if m.1=0 then .r0 z0 else if m.1=1 then .r1 z0 else .aQ ⟨m.1-1,by omega⟩ z0)\/
  (∃ a b:Fin d,a.1< b.1/\aR hd z= .pos (eVec b-eVec a)/\
   z=if a.1=0 then .r0 b else .aQ ⟨a.1-1,by omega⟩ b)\/
  (∃ a b:Fin d,a.1< b.1/\aR hd z= .pos (eVec b+eVec a)/\
   z=if a.1=0 then .r1 b else .aQ b a):=fun z hz=>by
  cases z with
  | r0 p=>
   by_cases hp:p.1=0
   · exact Or.inl ⟨z0,by simp[aR,hp,z0],by simp[z0];exact Fin.ext hp⟩
   · exact Or.inr (Or.inl ⟨z0,p,by dsimp[z0];omega,by simp[aR,hp,z0],rfl⟩)
  | r1 p=>
   by_cases hp:p.1=0
   · exact Or.inl ⟨z1,by simp[aR,hp,z1],by simp[z1];exact Fin.ext hp⟩
   · exact Or.inr (Or.inr ⟨z0,p,by dsimp[z0];omega,by simp[aR,hp,z0],rfl⟩)
  | aQ i j=>
   have h2:2<= ai d i j:=bB.1 hz;rw[bR] at h2;have:=i.2;have:=j.2
   by_cases hj:j.1=0
   · have:1<= i.1/\i.1+1< d:=by split_ifs at h2<;>omega
     refine Or.inl ⟨⟨i.1+1,this.2⟩,by
      dsimp only[aR];rw[if_pos hj];congr 2;ext;dsimp;omega,?_⟩
     dsimp only;rw[if_neg (by omega),if_neg (by omega)]
     exact congrArg (an.aQ _) (Fin.ext hj)
   · by_cases hij:i.1< j.1
     · rw[if_pos hij.le] at h2
       exact Or.inr (Or.inl ⟨⟨i.1+1,by omega⟩,j,by
        dsimp;omega,
        by dsimp only[aR];rw[if_neg hj,if_pos hij];congr 3;ext;dsimp;omega,by simp⟩)
     · exact Or.inr (Or.inr ⟨j,i,by
        split_ifs at h2<;>omega,
        by simp[aR,hj,hij],by simp[hj]⟩)
 rcases hk x hx with ⟨m₁,e₁,rfl⟩ | ⟨a₁,b₁,l₁,e₁,rfl⟩ | ⟨a₁,b₁,l₁,e₁,rfl⟩<;>
  (rcases hk y hy with ⟨m₂,e₂,rfl⟩ | ⟨a₂,b₂,l₂,e₂,rfl⟩ | ⟨a₂,b₂,l₂,e₂,rfl⟩<;>
   (rw[e₁,e₂] at he;try cases he))
 · rw[fk hd2 (aN.neg.inj he)]
 · obtain⟨rfl,rfl⟩:=hsi _ _ _ _ l₁ l₂ (aN.pos.inj he);rfl
 · exact absurd (aN.pos.inj he) (hsna _ _ _ _ l₁)
 · exact absurd (aN.pos.inj he).symm (hsna _ _ _ _ l₂)
 · obtain⟨rfl,rfl⟩:=hai _ _ _ _ l₁ l₂ (aN.pos.inj he);rfl
lemma ml{d:Nat}(hd:3<= d): ∀ y∈aG (bj d (Nat.le_of_succ_le hd) 1),∃ x∈a3 d,aR hd x=y:=by
 have hd2:=Nat.le_of_succ_le hd;set Δ:=bj d hd2 1
 have him:(a3 d).image (aR hd)=aG Δ:=eq_of_subset_of_card_le (by
   rintro _ h;obtain⟨x,hx,rfl⟩:=mem_image.1 h
   exact iI hd hx) <| by
   rw[card_image_of_injOn fun _ hx _ hy=>jy hd hx hy,kF hd,ka (dy hd2 1),kB]
   have:=og hd2
   have:d+d*(d-1)=d*d:=by zify[show 1<= d by omega];ring
   omega
 exact fun y hy=>mem_image.1 (him▸hy)
def cT{d:Nat}:List (V d)->aN d->aN d
 | [],z=>z | g :: L,z=>cT L (aj g z)
def bo{d:Nat}:List (V d)->V d->V d
 | [],v=>v | g :: L,v=>bo L (ac g v)
lemma h5{d:Nat}(L:List (V d)): (∀ u v,bo L (u+v)=bo L u+bo L v)/\
 (∀ u v,bo L (u-v)=bo L u-bo L v)/\
 (∀ u,bo L (-u)= -bo L u):=by
 induction L with
 | nil=>simp[bo]
 | cons g L ih=>
  have ha:∀ u v:V d,ac g (u+v)=ac g u+ac g v:=fun _ _=>by simp only[ac,cd];ext;simp;ring
  have hn:∀ u:V d,ac g (-u)= -ac g u:=fun _=>by simp only[ac,e8];ext;simp;ring
  exact⟨fun u v=>by
   simp[bo,ha,ih.1],
   fun u v=>by simp[bo,sub_eq_add_neg,ha,hn,ih.1,ih.2.2],
   fun u=>by simp[bo,hn,ih.2.2]⟩
lemma mm{d:Nat}(L:List (V d)){r:V d}(hr:r∉L): cT L (.neg r)= .neg r:=by
 induction L with
 | nil=>rfl
 | cons g L ih=>rw[List.mem_cons,not_or] at hr;simp[cT,aj,hr.1,ih hr.2]
lemma kH{d:Nat}{Δ:List (V d)}(hΔ:O Δ)
 (L:List (V d)) (hnd:L.Nodup) (hsub:∀ r∈L,r∈Δ) {β:V d} (hβ:β∈aa Δ):
 (bo L β∈posRoots d->cT L (.pos β)= .pos (bo L β))/\
 (∀ r∈L,bo L β= -bo (L.drop (L.idxOf r+1)) r->cT L (.pos β)= .neg r):=by
 induction L generalizing β with
 | nil=>exact⟨fun _=>rfl,by simp⟩
 | cons g L ih=>
  have hgΔ:=hsub g List.mem_cons_self;have hgd:=hΔ.aF hgΔ
  obtain⟨hgn,hndL⟩:=List.nodup_cons.1 hnd
  have hsubL:∀ r∈L,r∈Δ:=fun r hr=>hsub r (List.mem_cons_of_mem g hr)
  have hinv:∀ M v,(∀ x∈M,x∈L)->v∈aa Δ->ag Δ v g=1->
   bo M v∈aa Δ/\ag Δ (bo M v) g=1:=by
   intro M;induction M with
   | nil=>exact fun _ _ hv hz=>⟨hv,hz⟩
   | cons x M ihM=>
    intro v hM hv hzv;have hxL:=hM x List.mem_cons_self;have hxΔ:=hsubL x hxL
    have hzx:ag Δ x g=0:=by rw[ci hΔ hxΔ hgΔ,if_neg fun e=>hgn (by rwa[<-e] at hxL)]
    refine ihM _ (fun y hy=>hM y (List.mem_cons_of_mem x hy))
     (aX hΔ hxΔ hv fun e=>by rw[e] at hzv;omega) ?_
    simp only[ac,fN hΔ (af hv) (dc _ (az hxΔ)) hgΔ,
     eT hΔ _ (az hxΔ) hgΔ,hzv,hzx,mul_zero,sub_zero]
  have hrinj:∀ M,(∀ x∈M,x∈Δ)->Function.Injective (bo M):=by
   intro M;induction M with
   | nil=>exact fun _=>Function.injective_id
   | cons x M ihM=>
    intro hM a b h;have hxd:=hΔ.aF (hM x List.mem_cons_self)
    rw[<-aM hxd a,ihM (fun y hy=>hM y (List.mem_cons_of_mem x hy)) h,aM hxd b]
  have hzg:ag Δ g g=1:=by simp[ci hΔ hgΔ hgΔ]
  by_cases hbg:β=g
  · subst β
    have hrf:bo (g :: L) g= -bo L g:=by simp[bo,bI hgd,(h5 L).2.2]
    refine⟨fun hp=>absurd (hrf▸hp) (be
     (aH.1 (hinv L g (fun _ h=>h) (aT hΔ hgΔ) hzg).1).1),fun r hr he=> ?_⟩
    rw[cT,aj,if_pos rfl,mm L hgn];rcases List.mem_cons.1 hr with rfl | hrL;· rfl
    exfalso;rw[hrf,List.idxOf_cons_ne _ fun e=>hgn (by rwa[e]),List.drop_succ_cons] at he
    have happ:∀ A B (v:V d),bo (A ++ B) v=bo B (bo A v):=by
     intro A;induction A with | nil=>simp[bo] | cons _ _ h=>exact fun B v=>h B _
    have he':=neg_inj.1 he
    conv_lhs at he'=>rw[<-List.take_append_drop (L.idxOf r+1) L,happ]
    have he2:=hrinj _ (fun x hx=>hsubL x (List.mem_of_mem_drop hx)) he'
    have h1:=(hinv (L.take (L.idxOf r+1)) g (fun _ h=>List.mem_of_mem_take h) (aT hΔ hgΔ) hzg).2
    rw[he2,ci hΔ (hsubL r hrL) hgΔ,if_neg fun e=>hgn (by rwa[e])] at h1;omega
  · have ihL:=ih hndL hsubL (aX hΔ hgΔ hβ hbg)
    simp only[cT,bY (hΔ.1 g hgΔ) (aH.1 hβ).1 hbg,bo];refine⟨ihL.1,fun r hr he=> ?_⟩
    rcases List.mem_cons.1 hr with rfl | hrL
    · simp only[List.idxOf_cons_self,List.drop_succ_cons,List.drop_zero] at he
      have h1:=hrinj L hsubL (he.trans ((h5 L).2.2 r).symm)
      exact absurd (by rw[<-aM hgd β,h1,b8,bI hgd,neg_neg]) hbg
    · rw[List.idxOf_cons_ne _ fun e=>hgn (by rwa[e]),List.drop_succ_cons] at he
      exact ihL.2 r hrL he
lemma oh{d:Nat}(Δ:List (V d))(hΔ:O Δ) {x y:aN d} (hx:x∈aG Δ) (hy:y∈aG Δ):
 aV Δ x y↔aV Δ (cT Δ x) (cT Δ y):=by
 suffices ∀ A B,O (A ++ B)->∀ u∈aG (A ++ B),∀ v∈aG (A ++ B),
  aV (A ++ B) u v↔aV (B ++ A) (cT A u) (cT A v) by
  simpa using this Δ [] (by simpa using hΔ) x (by simpa using hx) y (by simpa using hy)
 intro A;induction A with
 | nil=>simp[cT]
 | cons g A ih=>
  intro B hAB u hu v hv;simp only[List.cons_append] at hAB hu hv ⊢
  have hp:(g :: (A ++ B)).Perm (A ++ (B ++ [g])):=by
   simpa[List.append_assoc] using (List.perm_append_singleton g (A ++ B)).symm
  have hm:∀ z∈aG (g :: (A ++ B)),aj g z∈aG (A ++ (B ++ [g])):=
   fun z hz=>fg hp▸(fw hAB List.mem_cons_self).2 hz
  have hr:aV (g :: (A ++ B)) u v↔aV (A ++ (B ++ [g])) (aj g u) (aj g v):=by
   simpa only[List.append_assoc] using eV hAB hu hv
  have hih:=ih (B ++ [g]) (hAB.perm hp) _ (hm u hu) _ (hm v hv)
  simp only[List.append_assoc] at hih;exact hr.trans hih
lemma mn{d:Nat}(hd:3<= d){x:an d}(hx:x∈a3 d): cT (bj d (Nat.le_of_succ_le hd) 1) (aR hd x)=
  aR hd (bG (Nat.one_le_of_lt hd) x):=by
 have hd2:=Nat.le_of_succ_le hd;have hd1:1<= d:=by omega
 set Δ:=bj d hd2 1;have hΔ:=dy hd2 1
 have hΔeq:Δ=(List.finRange d).map (am d hd2):=by simp[Δ,bj]
 let z0:Fin d:=⟨0,by omega⟩;let z1:Fin d:=⟨1,by omega⟩
 let zd:Fin d:=⟨d-1,by omega⟩
 let tail (s:Nat):=((List.finRange d).drop s).map (am d hd2)
 have ht0:∀ i:Fin d,ac (am d hd2 z0) (eVec i)=
  if i.1=0 then -eVec z1 else if i.1=1 then -eVec z0 else eVec i:=fun i=>by
  simp only[am,z0,z1,↓reduceIte,ac,c9,f5,Fin.ext_iff]
  by_cases h0:i.1=0
  · obtain rfl:i=z0:=Fin.ext h0;ext;simp[z0]
  · by_cases h1:i.1=1
    · obtain rfl:i=z1:=Fin.ext h1;ext;simp[z1]
    · simp[h0,h1,Ne.symm h0,Ne.symm h1]
 have htk:∀ k i:Fin d,1<= k.1->ac (am d hd2 k) (eVec i)= if i.1=k.1 then eVec ⟨k.1-1,by omega⟩
  else if i.1=k.1 - 1 then eVec k else eVec i:=fun k i hk=>by
  rw[am,if_neg (show k.1≠0 by omega),ac,gR,f5,f5]
  simp only[Fin.ext_iff]
  by_cases h1:i.1=k.1
  · rw[if_pos h1,if_pos h1.symm,if_neg (by omega),show i=k from Fin.ext h1];ext;simp
  · by_cases h2:i.1=k.1-1
    · rw[if_neg h1,if_neg (Ne.symm h1),if_pos h2,if_pos h2.symm,
       show i=⟨k.1-1,by omega⟩ from Fin.ext h2];ext;simp
    · simp[h1,h2,Ne.symm h1,Ne.symm h2]
 have htail:∀ s (i:Fin d),1<= s->s<= d->bo (tail s) (eVec i)=
  if i.1=s-1 then eVec zd else if s<= i.1 then eVec ⟨i.1-1,by omega⟩ else eVec i:=by
  intro s i hs hsd;obtain⟨t,rfl⟩:∃ t,s=d - t:=⟨d - s,by omega⟩
  induction t generalizing i with
  | zero=>
   simp only[tail,Nat.sub_zero,List.drop_eq_nil_of_le (by simp:(List.finRange d).length<= d),
    List.map_nil,bo]
   have:=i.2;split_ifs<;>[exact congrArg eVec (Fin.ext ‹_›);omega;rfl]
  | succ t iht=>
   have hdr:(List.finRange d).drop (d-(t+1))=
    ⟨d-(t+1),by omega⟩ :: (List.finRange d).drop (d-t):=by
    have h0:=List.drop_eq_getElem_cons (l:=List.finRange d) (i:=d-(t+1)) (by simp;omega)
    simp only[List.getElem_finRange,show d-(t+1)+1=d-t by omega] at h0;exact h0
   simp only[tail,hdr,List.map_cons,bo];rw[htk _ i (by dsimp;omega)];have:=i.2
   by_cases c1:i.1=d-(t+1)
   · rw[if_pos c1,iht _ (by omega) (by omega)];dsimp
     split_ifs<;>first | omega | (congr 1;ext;dsimp;omega)
   · rw[if_neg c1];by_cases c2:i.1=d-(t+1)-1
     · rw[if_pos c2,iht _ (by omega) (by omega)];dsimp;split_ifs<;>first | rfl | omega
     · rw[if_neg c2,iht _ (by omega) (by omega)];split_ifs<;>first | rfl | omega
 have hcop:∀ i:Fin d,bo Δ (eVec i)= if i.1=0 then -eVec z0 else if i.1=1 then -eVec zd
  else eVec ⟨i.1 - 1,by omega⟩:=fun i=>by
  have hdr:List.finRange d=z0 :: (List.finRange d).drop 1:=by
   have h0:=List.drop_eq_getElem_cons (l:=List.finRange d) (i:=0) (by simp;omega)
   simpa using h0
  rw[hΔeq,hdr,List.map_cons,bo,ht0 i];have hn:=(h5 (tail 1)).2.2;split_ifs with h0 h1
  · rw[hn,htail 1 z1 le_rfl (by omega)];simp[z1,z0]
  · rw[hn,htail 1 z0 le_rfl (by omega)];simp[z0]
  · rw[htail 1 i le_rfl (by omega),if_neg (by omega),if_pos (by omega)]
 have hrf_a:∀ m:Fin d,bo (tail (m.1+1)) (am d hd2 m)=
  if m.1=0 then eVec zd+eVec z0 else eVec zd - eVec ⟨m.1 - 1,by omega⟩:=fun m=>by
  have:=m.2;by_cases hm0:m.1=0
  · rw[if_pos hm0,am,if_pos hm0,(h5 _).1]
    dsimp only[tail];simp only[hm0,zero_add]
    rw[htail 1 _ le_rfl (by omega),htail 1 _ le_rfl (by omega)];dsimp[z0,zd];abel
  · rw[if_neg hm0,am,if_neg hm0]
    by_cases hl:m.1+1=d
    · simp only[tail,List.drop_eq_nil_of_le (by simp;omega:(List.finRange d).length<= m.1+1),
       List.map_nil,bo]
      exact congrArg (· - _) (congrArg eVec (Fin.ext (by dsimp[zd];omega)))
    · rw[(h5 _).2.1,htail (m.1+1) m (by omega) (by omega),
       htail (m.1+1) _ (by omega) (by omega)];dsimp
      rw[if_pos (by omega),if_neg (by omega),if_neg (by omega)]
 have hns:∀ m:Fin d,cT Δ (.neg (am d hd2 m))= .pos (bo (tail (m.1+1)) (am d hd2 m)):=fun m=>by
  have hsp:Δ=((List.finRange d).take m.1).map (am d hd2) ++ am d hd2 m :: tail (m.1+1):=by
   rw[hΔeq,<-List.map_cons,<-List.map_append];congr 1
   conv_lhs=>rw[<-List.take_append_drop m.1 (List.finRange d),
    List.drop_eq_getElem_cons (by simp[m.2])];simp
  have hta:∀ A B (z:aN d),cT (A ++ B) z=cT B (cT A z):=by
   intro A;induction A with | nil=>simp[cT] | cons _ _ h=>exact fun B z=>h B _
  have hnm:am d hd2 m∉((List.finRange d).take m.1).map (am d hd2):=fun hm=>by
   obtain⟨k,hk,he⟩:=List.mem_map.1 hm;obtain rfl:=fk hd2 he
   obtain⟨j,hj,ej⟩:=List.mem_iff_getElem.1 hk
   simp at hj ej;have:j=k.1:=congrArg Fin.val ej;omega
  rw[hsp,hta,mm _ hnm,cT,aj,if_pos rfl]
  refine(kH hΔ _ (((List.nodup_finRange d).sublist (List.drop_sublist _ _)).map (fk hd2))
   (fun _ hr=>by obtain⟨k,_,rfl⟩:=List.mem_map.1 hr;exact cj hd2 1 k)
   (aT hΔ (cj hd2 1 m))).1 ?_
  rw[hrf_a];have:=m.2;split_ifs
  · exact gE (by simp[zd,z0,Fin.ext_iff];omega)
  · exact iE (by dsimp[zd];omega)
 have hlin:=h5 Δ
 have hpg:∀ β∈aa Δ,bo Δ β∈posRoots d->cT Δ (.pos β)= .pos (bo Δ β):=
  fun _ hβ=>(kH hΔ Δ hΔ.nodup (fun _ h=>h) hβ).1
 have hng:∀ β∈aa Δ,∀ m:Fin d,bo Δ β= -bo (tail (m.1+1)) (am d hd2 m)->
  cT Δ (.pos β)= .neg (am d hd2 m):=fun β hβ m he=>by
  have hidx:Δ.idxOf (am d hd2 m)=m.1:=by
   have hi:∀ (l:List (Fin d)),(l.map (am d hd2)).idxOf (am d hd2 m)=l.idxOf m:=by
    intro l;induction l with
    | nil=>rfl
    | cons x l ih=>
     by_cases h:x=m
     · subst h;simp
     · rw[List.map_cons,List.idxOf_cons_ne _ h,List.idxOf_cons_ne _ fun e=>h (fk hd2 e),ih]
   rw[hΔeq,hi];simp
  refine(kH hΔ Δ hΔ.nodup (fun _ h=>h) hβ).2 _ (cj hd2 1 m) ?_
  rw[hidx,hΔeq,<-List.map_drop,<-hΔeq];exact he
 cases x with
 | r0 p=>
  by_cases hp0:p.1=0
  · rw[aR,if_pos hp0,hns,hrf_a,if_pos rfl]
    simp[bG,bU,hp0,aR,show d-1≠0 by omega,zd,z0]
  · by_cases hp1:p.1=1
    · rw[aR,if_neg hp0,show aR hd (bG hd1 (.r0 p))= .neg (am d hd2 z1) by
       simp[bG,bU,hp1,aR,z1]]
      exact hng _ (eZ hd2 (by dsimp[z0];omega)).1 z1 (by
        rw[hlin.2.1,hcop,hcop,hrf_a];simp only[hp1,z0,z1,↓reduceIte,
        if_neg Nat.one_ne_zero,Nat.sub_self];abel)
    · have hrf:bo Δ (eVec p-eVec z0)=eVec ⟨p.1-1,by omega⟩+eVec z0:=by
       simp only[hlin.2.1,hcop,if_neg hp0,if_neg hp1,z0,↓reduceIte];abel
      simp only[aR,if_neg hp0,bG,bU,if_neg (show p.1-1≠0 by omega)]
      exact(hpg _ (eZ hd2 (by dsimp;omega)).1
       (hrf▸gE (by simp[z0,Fin.ext_iff];omega))).trans (congrArg _ hrf)
 | r1 p=>
  by_cases hp0:p.1=0
  · rw[aR,if_pos hp0,hns,hrf_a,if_neg (by dsimp;omega)]
    simp[bG,bU,hp0,aR,show d-1≠0 by omega,zd]
  · by_cases hp1:p.1=1
    · rw[aR,if_neg hp0,show aR hd (bG hd1 (.r1 p))= .neg (am d hd2 z0) by
       simp[bG,bU,hp1,aR,z0]]
      exact hng _ (iH hd2 (by omega)).1 z0 (by rw[hlin.1,hcop,hcop,hrf_a];simp[hp1,z0];abel)
    · have hrf:bo Δ (eVec p+eVec z0)=eVec ⟨p.1-1,by omega⟩-eVec z0:=by
       simp[hlin.1,hcop,hp0,hp1,z0];abel
      simp only[aR,if_neg hp0,bG,bU,if_neg (show p.1-1≠0 by omega)]
      exact(hpg _ (iH hd2 (by omega)).1 (hrf▸iE (by dsimp[z0];omega))).trans (congrArg _ hrf)
 | aQ i j=>
  have h2:2<= ai d i j:=bB.1 hx;rw[bR] at h2;have:=i.2;have:=j.2
  by_cases hj0:j.1=0
  · have:1<= i.1/\i.1<= d-2:=by split_ifs at h2<;>omega
    rw[show aR hd (.aQ i j)= .neg (am d hd2 ⟨i.1+1,by omega⟩) by
     dsimp only[aR];rw[if_pos hj0];congr 2;ext;dsimp;omega,
     show aR hd (bG hd1 (.aQ i j))= .pos (eVec zd-eVec i) by
      dsimp only[bG,bU,aR];rw[if_neg (by split_ifs;omega),if_pos (by split_ifs<;>omega)]
      congr 2<;>(congr 1;apply Fin.ext;dsimp only[zd];split_ifs;all_goals omega),
     hns,hrf_a,if_neg (by dsimp;omega)];rfl
  · by_cases hij:i.1< j.1
    · rw[if_pos hij.le] at h2
      have hm1:min (i.1+1) (d-1)=i.1+1:=Nat.min_eq_left (by omega)
      by_cases hi0:i.1=0
      · have hrf:bo Δ (eVec j-eVec z1)=eVec zd+eVec ⟨j.1-1,by omega⟩:=by
         simp[hlin.2.1,hcop,hj0,show j.1≠1 by omega,z1,zd];abel
        have h1:aR hd (.aQ i j)= .pos (eVec j-eVec z1):=by
         dsimp only[aR];rw[if_neg hj0,if_pos hij];congr 3;ext;dsimp[z1];omega
        have h2':aR hd (bG hd1 (.aQ i j))= .pos (eVec zd+eVec ⟨j.1-1,by omega⟩):=by
         simp[bG,bU,hi0,hj0,aR,show j.1-1≠0 by
          omega,
          show ¬ d-1< j.1-1 by omega,zd]
        rw[h1,h2']
        exact(hpg _ (eZ hd2 (by dsimp[z1];omega)).1
         (hrf▸gE (by simp[zd,Fin.ext_iff];omega))).trans (congrArg _ hrf)
      · have hrf:bo Δ (eVec j-eVec ⟨i.1+1,by omega⟩)= eVec ⟨j.1-1,by omega⟩-eVec i:=by
         simp[hlin.2.1,hcop,hj0,show j.1≠1 by omega,hi0]
        simp only[aR,if_neg hj0,if_pos hij,hm1,bG,bU,if_neg hi0,
         if_neg (show j.1-1≠0 by omega),if_pos (show i.1-1< j.1-1 by omega),
         show min (i.1-1+1) (d-1)=i.1 by omega]
        exact(hpg _ (eZ hd2 (by dsimp;omega)).1 (hrf▸iE (by dsimp;omega))).trans (congrArg _ hrf)
    · have hji:j.1< i.1:=by split_ifs at h2<;>omega
      by_cases hj1:j.1=1
      · rw[show aR hd (.aQ i j)= .pos (eVec i+eVec j) by
         dsimp only[aR];rw[if_neg hj0,if_neg hij],
         show aR hd (bG hd1 (.aQ i j))= .neg (am d hd2 i) by
          dsimp only[bG,bU,aR];rw[if_pos (by simp[hj1])];congr 2;ext;dsimp
          rw[if_neg (by omega)];omega]
        exact hng _ (jx hd2 (by omega) hji).1 i (by
          rw[hlin.1,hcop,hcop,hrf_a]
          simp[hj1,show i.1≠0 by omega,show i.1≠1 by omega,zd];abel)
      · have hrf:bo Δ (eVec i+eVec j)= eVec ⟨i.1-1,by omega⟩+eVec ⟨j.1-1,by omega⟩:=by
         simp[hlin.1,hcop,hj0,hj1,show i.1≠0 by omega,show i.1≠1 by omega]
        simp only[aR,if_neg hj0,if_neg hij,bG,bU,
         if_neg (show i.1≠0 by omega),if_neg (show j.1-1≠0 by omega),
         if_neg (show ¬ i.1-1< j.1-1 by omega)]
        exact(hpg _ (jx hd2 (by omega) hji).1
         (hrf▸gE (by simp[Fin.ext_iff];omega))).trans (congrArg _ hrf)
lemma oi{d:Nat}{Δ:List (V d)}(hΔ:O Δ) {r β:V d} (hr:r∈Δ) (hβ:β∈aa Δ):
 β∈aa (Δ.erase r)↔ag Δ β r=0:=by
 have hsub:(Δ.erase r).toFinset⊆Δ.toFinset:=
  fun _ h=>List.mem_toFinset.2 (List.erase_sublist.subset (List.mem_toFinset.1 h))
 refine⟨fun h=> ?_,fun h0=>aH.2 ⟨(aH.1 hβ).1,fun q=>(ag Δ β q).toNat,?_⟩⟩
 · obtain⟨_,cf,hcf⟩:=aH.1 h
   let g q:=if q∈(Δ.erase r).toFinset then cf q else 0
   have hs:β=∑ q∈Δ.toFinset,(g q:Int)•q:=by
    rw[<-sum_subset hsub fun q _ hn=>by simp only[g,if_neg hn,Nat.cast_zero,zero_smul]]
    exact hcf.trans (sum_congr rfl fun q hq=>by simp only[g,if_pos hq])
   have hrn:r∉Δ.erase r:=by
    have hnd:=hΔ.nodup;clear hΔ hβ h hsub hcf g hs
    induction Δ with
    | nil=>simp
    | cons a l ih=>
     obtain⟨han,hl⟩:=List.nodup_cons.1 hnd
     by_cases e:r=a
     · subst e;simpa using han
     · rw[List.erase_cons_tail (by simp[Ne.symm e])]
       exact fun hm=>ih ((List.mem_cons.1 hr).resolve_left e) hl
        ((List.mem_cons.1 hm).resolve_left e)
   rw[cV hΔ (f:=fun q=>(g q:Int)) hs hr];simp[g,hrn]
 · rw[sum_congr rfl fun q hq=>show ((ag Δ β q).toNat:Int)•q=ag Δ β q•q by
    rw[Int.ofNat_toNat,max_eq_left (bn hΔ hβ (List.mem_toFinset.1 (hsub hq)))],
    sum_subset hsub fun q hq hn=>by
     obtain rfl:q=r:=by
      by_contra hne;exact hn (List.mem_toFinset.2
       ((List.mem_erase_of_ne hne).2 (List.mem_toFinset.1 hq)))
     simp[h0]]
   exact cw hΔ (af hβ)
lemma mo{d:Nat}(hd:3<= d){x y:an d} (hx:x∈a3 d) (hy:y∈a3 d):
 aV (bj d (Nat.le_of_succ_le hd) 1) (aR hd x) (aR hd y)↔aI d x y:=by
 have hd2:=Nat.le_of_succ_le hd;have hd1:1<= d:=by omega
 set Δ:=bj d hd2 1;have hΔ:=dy hd2 1;let z0:Fin d:=⟨0,by omega⟩
 have hiter:∀ n u v,u∈a3 d->v∈a3 d->
  (aV Δ (aR hd ((bG hd1)^[n] u)) (aR hd ((bG hd1)^[n] v))↔
   aI d ((bG hd1)^[n] u) ((bG hd1)^[n] v))->
  (aV Δ (aR hd u) (aR hd v)↔aI d u v):=by
  intro n;induction n with
  | zero=>exact fun _ _ _ _ h=>h
  | succ n ih=>
   intro u v hu hv h;rw[oh Δ hΔ (iI hd hu) (iI hd hv),mn hd hu,mn hd hv,<-oe hd1]
   exact ih _ _ (kG hd1 hu) (kG hd1 hv) (by simpa only[Function.iterate_succ_apply] using h)
 have hit_m:∀ n z,z∈a3 d->(bG hd1)^[n] z∈a3 d:=fun n=>by
  induction n with
  | zero=>exact fun _ h=>h
  | succ n ih=>exact fun z hz=>Function.iterate_succ_apply' _ n z▸kG hd1 (ih z hz)
 have hrf0:∀ i:Fin d,(bU hd1)^[i.1] i=z0:=fun i=>Fin.ext <| by
  suffices ∀ n (j:Fin d),n<= j.1->((bU hd1)^[n] j).1=j.1-n by simp[this i.1 i le_rfl,z0]
  intro n;induction n with
  | zero=>exact fun _ _=>rfl
  | succ n ih=>
   intro j hj;rw[Function.iterate_succ_apply,ih (bU hd1 j)]<;>
    (simp[bU,show j.1≠0 by omega];omega)
 have hnn:∀ a b:Fin d,aV Δ (.neg (am d hd2 a)) (.neg (am d hd2 b)):=fun a b=>by
  rw[d7 hΔ (cj hd2 1 a) (bz.2 (Or.inl ⟨_,cj hd2 1 b,rfl⟩))]
  exact(eq_or_ne a b).imp (by rintro rfl;rfl) fun h=>bz.2
   (Or.inl ⟨_,(List.mem_erase_of_ne fun e=>h (fk hd2 e.symm)).2 (cj hd2 1 b),rfl⟩)
 have hval:∀ (m:Fin d) v,v∈a3 d->(aV Δ (.neg (am d hd2 m)) (aR hd v)↔match v with
   | .r0 q=> ¬ (1<= m.1/\m.1<= q.1)
   | .r1 q=>q.1=0\/ ¬ (m.1=0\/(2<= m.1/\m.1<= q.1))
   | .aQ i j=>j.1=0\/(if i.1< j.1 then ¬ (i.1+2<= m.1/\m.1<= j.1)
     else ¬ (m.1<= i.1))):=fun m v hv=>by
  have hnp:∀ {β},β∈aa Δ->(aV Δ (.neg (am d hd2 m)) (.pos β)↔ag Δ β (am d hd2 m)=0):=
   fun hβ=>by
    rw[d7 hΔ (cj hd2 1 m) (bz.2 (Or.inr ⟨_,hβ,rfl⟩)),bz,<-oi hΔ (cj hd2 1 m) hβ];simp
  have:=m.2
  cases v with
  | r0 q=>
   simp only[aR];split_ifs with hq
   · simp[hnn,hq];omega
   · obtain⟨hp,hz⟩:=eZ hd2 (a:=z0) (b:=q) (by dsimp[z0];omega)
     rw[hnp hp,hz];simp[z0]
  | r1 q=>
   simp only[aR];split_ifs with hq
   · simp[hnn,hq]
   · obtain⟨hp,hz⟩:=iH hd2 (b:=q) (by omega)
     rw[hnp hp,hz];simp[hq]
  | aQ i j=>
   have h2:2<= ai d i j:=bB.1 hv;rw[bR] at h2;have:=i.2;have:=j.2;dsimp only[aR];by_cases hj:j.1=0
   · simp[hj,hnn]
   · simp only[hj,↓reduceIte,false_or];split_ifs with hij
     · rw[if_pos hij.le] at h2
       obtain⟨hp,hz⟩:=eZ hd2
        (a:=⟨min (i.1+1) (d-1),min_lt_of_right_lt (Nat.sub_lt (Nat.zero_lt_of_lt hd) Nat.one_pos)⟩)
        (b:=j) (by dsimp;omega)
       rw[hnp hp,hz];dsimp;split_ifs<;>omega
     · obtain⟨hp,hz⟩:=jx hd2 (a:=j) (b:=i) (by omega) (by split_ifs at h2<;>omega)
       rw[hnp hp,hz];split_ifs<;>omega
 have hbase:∀ u v,v∈a3 d->
  (u= .r0 z0\/u= .r1 z0\/∃ m:Fin d,2<= m.1/\u= .aQ ⟨m.1-1,by omega⟩ z0)->
  (aV Δ (aR hd u) (aR hd v)↔aI d u v):=by
  rintro _ v hv (rfl | rfl | ⟨m,hm2,rfl⟩)
  · rw[show aR hd (.r0 z0)= .neg (am d hd2 z0) by simp[aR,z0],hval z0 v hv]
    cases v with
    | r0 q=>simp[aI,z0]
    | r1 q=>simp[aI,Fin.ext_iff,z0,eq_comm]
    | aQ i j=>
     have:=i.2;have:=j.2;have h2:=bB.1 hv
     simp only[aI,bt,bR,z0] at h2 ⊢;split_ifs at h2 ⊢<;>omega
  · rw[show aR hd (.r1 z0)= .neg (am d hd2 ⟨1,by omega⟩) by
     simp[aR,z0],
     hval ⟨1,by omega⟩ v hv]
    cases v with
    | r0 q=>simp[aI,Fin.ext_iff,z0]
    | r1 q=>simp[aI]
    | aQ i j=>
     have:=i.2;have:=j.2;have h2:=bB.1 hv
     simp only[aI,bt,bR,z0] at h2 ⊢;split_ifs at h2 ⊢<;>omega
  · have:=m.2
    rw[show aR hd (.aQ ⟨m.1-1,by omega⟩ z0)= .neg (am d hd2 m) by
     dsimp only[aR];rw[if_pos rfl];congr 2;ext;dsimp;omega,hval m v hv]
    cases v with
    | r0 q=>have:=q.2;simp only[aI,bt,bR,z0];split_ifs<;>omega
    | r1 q=>have:=q.2;simp only[aI,bt,bR,z0];split_ifs<;>omega
    | aQ i j=>
     have:=i.2;have:=j.2;have h2:=bB.1 hv
     simp only[aI,dU,eY,bR,z0] at h2 ⊢
     repeat (split_ifs at h2 ⊢<;>try omega)
 have hrai:∀ n,(∀ p,(bG hd1)^[n] (.r0 p)= .r0 ((bU hd1)^[n] p)\/
   (bG hd1)^[n] (.r0 p)= .r1 ((bU hd1)^[n] p))/\
  (∀ p,(bG hd1)^[n] (.r1 p)= .r0 ((bU hd1)^[n] p)\/(bG hd1)^[n] (.r1 p)= .r1 ((bU hd1)^[n] p))/\
  (∀ i j,(bG hd1)^[n] (.aQ i j)= .aQ ((bU hd1)^[n] i) ((bU hd1)^[n] j)):=by
  intro n;induction n with
  | zero=>simp
  | succ n ih=>
   simp only[Function.iterate_succ_apply']
   exact⟨fun p=>(ih.1 p).symm.imp (by intro e;simp[e,bG]) (by intro e;simp[e,bG]),
    fun p=>(ih.2.1 p).symm.imp (by intro e;simp[e,bG]) (by intro e;simp[e,bG]),
    fun i j=>by simp[ih.2.2,bG]⟩
 cases x with
 | r0 p=>
  exact hiter p.1 _ y hx hy (hbase _ _ (hit_m p.1 y hy) <|
   (by simpa[hrf0 p] using (hrai p.1).1 p:_\/_).imp id Or.inl)
 | r1 p=>
  exact hiter p.1 _ y hx hy (hbase _ _ (hit_m p.1 y hy) <|
   (by simpa[hrf0 p] using (hrai p.1).2.1 p:_\/_).imp id Or.inl)
 | aQ i j=>
  refine hiter j.1 _ y hx hy (hbase _ _ (hit_m j.1 y hy) (Or.inr (Or.inr ?_)))
  have hu':=hit_m j.1 (.aQ i j) hx;rw[(hrai j.1).2.2,hrf0 j] at hu' ⊢
  set i':=(bU hd1)^[j.1] i;have h2:=bB.1 hu';simp only[bR,z0] at h2;have:=i'.2
  exact⟨⟨i'.1+1,by split_ifs at h2<;>omega⟩,by dsimp;split_ifs at h2<;>omega,rfl⟩
lemma oj{d:Nat}(hd:3<= d): fX (bj d (Nat.le_of_succ_le hd) 1)=eN (a3 d) (aI d) d:=by
 let e:{x // x∈a3 d}≃{y // y∈aG (bj d (Nat.le_of_succ_le hd) 1)}:=
  Equiv.ofBijective (fun x=>⟨aR hd x.1,iI hd x.2⟩)
   ⟨fun a b h=>Subtype.ext (jy hd a.2 b.2 (Subtype.ext_iff.1 h)),
    fun y=>let ⟨x,hx,he⟩:=ml hd y.1 y.2;⟨⟨x,hx⟩,Subtype.ext he⟩⟩
 rw[jr (dy _ 1),kB,<-ku d e fun a b=>(mo hd a.2 b.2).symm]
def bw(s n:Nat):Nat:=if s=0 then (if n=0 then 1 else 0)
 else Nat.choose (2*n+s-1) n-(if n=0 then 0 else Nat.choose (2*n+s-1) (n-1))
lemma jz(n:Nat):bw 0 n=if n=0 then 1 else 0:=rfl
lemma iJ(s:Nat):bw s 0=1:=by cases s<;>simp[bw]
lemma kI(n:Nat):(n+1)*catalan n=Nat.choose (2*n) n:=by
 rw[catalan_eq_centralBinom_div,Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n),Nat.centralBinom]
lemma gG(N n:Nat)(h:2*n<= N+1)(hn:1<= n): Nat.choose N (n-1)<= Nat.choose N n:=by
 have h1:=Nat.choose_succ_right_eq N (n-1);have hle:n<= N+1-n:=by omega
 rw[show n-1+1=n by omega,show N-(n-1)=N+1-n by omega] at h1;nlinarith
lemma mq(n:Nat):bw 1 n=catalan n:=by
 rcases n with _ | n;· simp[iJ,catalan_zero]
 refine Nat.eq_of_mul_eq_mul_left (Nat.succ_pos (n+1)) ?_
 rw[bw,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel,Nat.add_sub_cancel,kI]
 have h2:=Nat.choose_succ_right_eq (2*(n+1)) n;rw[show 2*(n+1)-n=n+2 by omega] at h2
 have hle:Nat.choose (2*(n+1)) n<= Nat.choose (2*(n+1)) (n+1):=
  gG (2*(n+1)) (n+1) (by omega) (by omega)
 zify[hle] at h2 ⊢;linarith
lemma ms{s n:Nat}(hs:1<= s)(hn:1<= n): bw s n=bw (s-1) n+bw (s+1) (n-1):=by
 rcases n with _ | (_ | k);· omega
 · rcases eq_or_lt_of_le hs with rfl | hs2
   · simp[bw]
   · simp only[bw,if_neg (show s≠0 by omega),if_neg (show s-1≠0 by omega),
      if_neg (show s+1≠0 by omega),↓reduceIte,if_neg Nat.one_ne_zero,Nat.sub_self,
      Nat.choose_zero_right,show 2*1+s-1=s+1 by omega,
      show 2*1+(s-1)-1=s by omega]
     simp only[Nat.zero_add,Nat.choose_one_right];omega
 · set N:=2*(k+1)+s
   rcases eq_or_lt_of_le hs with rfl | hs2
   · rw[bw,if_neg (by omega),if_neg (by omega),Nat.sub_self,jz,
      if_neg (by omega),zero_add,bw,if_neg (by omega),if_neg (by omega)]
     simp only[Nat.add_sub_cancel,show 2*(k+1)+2-1=2*k+3 by
      omega,
      show 2*(k+1+1)=(2*k+3)+1 by omega]
     rw[Nat.choose_succ_succ (2*k+3) (k+1),Nat.choose_succ_succ (2*k+3) k]
     have hs':Nat.choose (2*k+3) (k+1).succ=Nat.choose (2*k+3) (k+1):=by
      rw[<-Nat.choose_symm (by omega:k+1<=2*k+3)];congr 1;omega
     have hle:Nat.choose (2*k+3) k<= Nat.choose (2*k+3) (k+1):=
      gG (2*k+3) (k+1) (by omega) (by omega)
     change _+_-(_+Nat.choose _ (k+1))=_;omega
   · rw[bw,if_neg (by omega),if_neg (by omega),bw,if_neg (by omega),
      if_neg (by omega),bw,if_neg (by omega),if_neg (by omega)]
     simp only[Nat.add_sub_cancel,show 2*(k+1+1)+s-1=N+1 by
      omega,
      show 2*(k+1+1)+(s-1)-1=N by omega,
      show 2*(k+1)+(s+1)-1=N by omega]
     rw[Nat.choose_succ_succ N (k+1),Nat.choose_succ_succ N k]
     have h1:Nat.choose N k<= Nat.choose N (k+1):=gG N (k+1) (by omega) (by omega)
     have h2:Nat.choose N (k+1)<= Nat.choose N (k+2):=gG N (k+2) (by omega) (by omega)
     change _+Nat.choose N (k+2)-(_+Nat.choose N (k+1))= Nat.choose N (k+2)-_+_;omega
lemma kJ(n:Nat):bw 2 n=catalan (n+1):=by
 simpa[mq,jz] using (ms (s:=1) (n:=n+1) le_rfl (by omega)).symm
lemma kK(s n:Nat): bw (s+1) n=∑ a∈range (n+1),catalan a*bw s (n-a):=by
 induction n using Nat.strongRecOn generalizing s with
 | ind n ih=>
  rcases n with _ | n;· simp[iJ,catalan_zero]
  rcases s with _ | s
  · rw[sum_range_succ,sum_eq_zero fun a ha=>by
     simp[jz,Nat.ne_of_gt (Nat.sub_pos_of_lt (mem_range.1 ha))]]
    simp[jz,mq]
  · rw[ms (by omega) (by omega),Nat.add_sub_cancel,Nat.add_sub_cancel,
     ih n (Nat.lt_succ_self n) (s+2)]
    have hst:∑ a∈range (n+1),catalan a*bw (s+2) (n-a)=
     ∑ m∈range (n+1),catalan (m+1)*bw (s+1) (n-m):=by
     trans ∑ a∈range (n+1),∑ m∈range (n+1),
      if a<= m then catalan a*catalan (m-a)*bw (s+1) (n-m) else 0
     · refine sum_congr rfl fun a ha=> ?_
       have han:=mem_range.1 ha;rw[ih (n-a) (by omega) (s+1),mul_sum,<-sum_filter]
       refine sum_bij (fun c _=>a+c) (fun c hc=>by have:=mem_range.1 hc;simp;omega)
        (fun _ _ _ _ h=>by omega)
        (fun m hm=>⟨m - a,by simp at hm ⊢;omega,by simp at hm;omega⟩)
        (fun c _=>by rw[Nat.add_sub_cancel_left,show n - a - c=n - (a+c) by omega,mul_assoc])
     · rw[sum_comm];refine sum_congr rfl fun m hm=> ?_
       have hmn:=mem_range.1 hm
       have hcat:catalan (m+1)=∑ a∈range (m+1),catalan a*catalan (m-a):=by
        rw[catalan_succ m,<-Fin.sum_univ_eq_sum_range]
       rw[hcat,sum_mul,
        <-sum_subset (range_mono (show m+1<= n+1 by omega))
         (fun _ _ h=>if_neg (by rw[mem_range] at h;omega))]
       exact sum_congr rfl fun _ h=>if_pos (by have:=mem_range.1 h;omega)
    rw[hst,sum_range_succ' _ (n+1)];simp[catalan_zero,add_comm]
lemma kL(b n:Nat): Nat.choose (2*n+b+1) n=
  ∑ a∈range (n+1),catalan a*Nat.choose (2*(n-a)+b) (n-a):=by
 have hsp:∀ c m,Nat.choose (2*m+c) m=
  bw (c+1) m+if m=0 then 0 else Nat.choose (2*(m-1)+(c+2)) (m-1):=by
  rintro c (_ | k);· simp[iJ]
  simp only[bw,if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,show 2*k+(c+2)=2*(k+1)+c by omega]
  exact(Nat.sub_add_cancel (gG _ _ (by omega) (by omega))).symm
 induction n generalizing b with
 | zero=>simp[catalan_zero]
 | succ n ih=>
  have h1:∀ a∈range (n+2),catalan a*Nat.choose (2*(n+1-a)+b) (n+1-a)=
    catalan a*bw (b+1) (n+1-a)+
    if a<= n then catalan a*Nat.choose (2*(n-a)+(b+2)) (n-a) else 0:=by
   intro a ha;have:=mem_range.1 ha;rw[hsp b,mul_add];congr 1
   by_cases h:a<= n
   · rw[if_pos h,if_neg (by omega),show n+1-a - 1=n-a by omega]
   · rw[if_neg h,if_pos (by omega),mul_zero]
  rw[sum_congr rfl h1,sum_add_distrib,<-kK,
   sum_range_succ (fun a=>if a<= n then _ else 0),if_neg (by omega),add_zero,
   sum_congr rfl (fun _ ha=>if_pos (Nat.lt_succ_iff.1 (mem_range.1 ha))),
   <-ih (b+2),show 2*(n+1)+b+1=2*(n+1)+(b+1) by omega,hsp (b+1) (n+1)]
  simp only[if_neg (Nat.succ_ne_zero n),Nat.add_sub_cancel]
  rw[show 2*n+(b+1+2)=2*n+(b+2)+1 by omega]
lemma ol(k N:Nat): bw (k+2) N+ (if 1<= N then 2*∑ a∈range N,
   catalan a*Nat.choose (2*(N-1 - a)+k+2) (N-1 - a) else 0)=
  Nat.choose (2*N+k+2) N:=by
 rcases N with _ | m;· simp[iJ]
 rw[if_pos (by omega),Nat.add_sub_cancel]
 simp only[show ∀ x,2*x+k+2=2*x+(k+2) by intro;omega,<-kL (k+2) m]
 set M:=2*m+(k+2)+1;have hle:Nat.choose M m<= Nat.choose M (m+1):=gG M (m+1) (by omega) (by omega)
 rw[show 2*(m+1)+(k+2)=M+1 by
  omega,Nat.choose_succ_succ M m,
  bw,if_neg (by omega),if_neg (Nat.succ_ne_zero m),
  show 2*(m+1)+(k+2)-1=M by omega,Nat.add_sub_cancel]
 change _=_+Nat.choose M (m+1);omega
lemma om(r M:Nat): ∑ j∈range (M+1),Nat.choose (r+j) r=Nat.choose (r+M+1) (r+1):=by
 induction M with
 | zero=>simp
 | succ M ih=>
  rw[sum_range_succ,ih,show r+(M+1)+1=(r+M+1)+1 by
   omega,
   Nat.choose_succ_succ,add_comm];rfl
lemma mu(M:Nat): ∑ a∈range (M+1),(a+1)*catalan a*bw 2 (M-a)= Nat.choose (2*M+2) M:=by
 have hc:=kL 0 (M+1)
 rw[sum_range_succ' _ (M+1),catalan_zero,one_mul,Nat.sub_zero,add_zero,
  show 2*(M+1)+0+1=(2*M+2)+1 by omega,Nat.choose_succ_succ _ M,
  show 2*(M+1)=2*M+2 by omega] at hc
 suffices ∑ k∈range (M+1),catalan (k+1)*Nat.choose (2*(M-k)) (M-k)=
  ∑ a∈range (M+1),(a+1)*catalan a*bw 2 (M-a) by
  simp only[Nat.add_sub_add_right,add_zero] at hc;change _+Nat.choose _ (M+1)=_ at hc;omega
 exact sum_bij (fun k _=>M - k) (fun _ h=>mem_range.2 (by have:=mem_range.1 h;omega))
  (fun _ h1 _ h2 _=>by have:=mem_range.1 h1;have:=mem_range.1 h2;omega)
  (fun a ha=>⟨M - a,mem_range.2 (by have:=mem_range.1 ha;omega),by have:=mem_range.1 ha;omega⟩)
  (fun k hk=>by
   rw[Nat.sub_sub_self (Nat.lt_succ_iff.1 (mem_range.1 hk)),
   kJ,mul_comm (catalan _),kI])
lemma on{d:Nat}(hd:3<= d): d*catalan (d-1)+2*∑ g∈Icc 1 (d-1),g*catalan (g-1)*catalan (d-g)=
  Nat.choose (2*d-2) (d-1)+2*Nat.choose (2*d-2) (d-2):=by
 have h1:=kI (d-1);have h2:=mu (d-2);rw[show d-1+1=d by omega,show 2*(d-1)=2*d-2 by omega] at h1
 rw[show 2*(d-2)+2=2*d-2 by omega] at h2
 rw[h1,<-h2];congr 2
 exact sum_bij (fun g _=>g - 1) (fun _ h=>by have:=mem_Icc.1 h;simp;omega)
  (fun _ h1 _ h2 _=>by have:=mem_Icc.1 h1;have:=mem_Icc.1 h2;omega)
  (fun a ha=>⟨a+1,by have:=mem_range.1 ha;simp;omega,rfl⟩)
  (fun g hg=>by
   have:=mem_Icc.1 hg;rw[kJ,
   show g-1+1=g by omega,show d-2 - (g-1)+1=d-g by omega])
end
section
open Finset
lemma aY{α:Type*}{U:Finset α}{R:α->α->Prop}{F:Finset α}:
 F∈bm U R↔F⊆U/\∀ x∈F,∀ y∈F,R x y:=by
 rw[bm,mem_filter,mem_powerset]
lemma cK{α:Type*}{U:Finset α}{R:α->α->Prop}{F:Finset α}: bN U R F⊆U:=filter_subset _ _
lemma kM{α:Type*}{R:α->α->Prop}(F:Finset α): bN (∅:Finset α) R F=∅:=filter_empty _
lemma iK{α:Type*}[DecidableEq α]{U V:Finset α}{R:α->α->Prop}{F:Finset α}
 (h:F∈bm U R):F∩V∈bm V R:=
 aY.2 ⟨inter_subset_right,fun a ha b hb=>(aY.1 h).2 a (mem_inter.1 ha).1 b (mem_inter.1 hb).1⟩
lemma mv{α:Type*}{R:α->α->Prop}:bm (∅:Finset α) R={∅}:=by
 ext F;simp only[aY,subset_empty,mem_singleton,and_iff_left_iff_imp];rintro rfl;simp
lemma kN{α β:Type*}{S:Finset α}{R₁:α->α->Prop}
 {T:Finset β} {R₂:β->β->Prop} {k:Nat} (f:α->β)
 (hf:∀ x∈S,f x∈T) (hi:Set.InjOn f ↑S) (hs:∀ y∈T,∃ x∈S,f x=y)
 (hR:∀ x∈S,∀ y∈S,R₁ x y↔R₂ (f x) (f y)):ba S R₁ k↔ba T R₂ k:=
 kt (Equiv.ofBijective (fun a=>⟨f a.1,hf a.1 a.2⟩)
  ⟨fun a b h=>Subtype.ext (hi a.2 b.2 (congrArg Subtype.val h)),
   fun b=>let ⟨x,hx,e⟩:=hs b.1 b.2;⟨⟨x,hx⟩,Subtype.ext e⟩⟩)
  fun a b=>hR a.1 a.2 b.1 b.2
lemma my{α β:Type*}[DecidableEq β]{S:Finset α}{R₁:α->α->Prop}
 {R₂:β->β->Prop} {k:Nat} (f:α->β) (hi:Set.InjOn f ↑S)
 (hR:∀ x∈S,∀ y∈S,R₁ x y↔R₂ (f x) (f y)):
 ba (S.image f) R₂ k↔ba S R₁ k:=
 (kN f (fun _=>mem_image_of_mem f) hi (fun _=>mem_image.1) hR).symm
lemma jA{α β:Type*}[DecidableEq β]{U₁:Finset α}{R₁:α->α->Prop}
 {U₂:Finset β} {R₂:β->β->Prop} (f:α->β)
 (hf:∀ x∈U₁,f x∈U₂) (hi:Set.InjOn f ↑U₁) (hs:∀ y∈U₂,∃ x∈U₁,f x=y)
 (hR:∀ x∈U₁,∀ y∈U₁,R₁ x y↔R₂ (f x) (f y)) {F:Finset α} (hF:F∈bm U₁ R₁):
 F.image f∈bm U₂ R₂/\(F.image f).card=F.card/\
  bN U₂ R₂ (F.image f)=(bN U₁ R₁ F).image f/\
  (∀ k,ba (bN U₂ R₂ (F.image f)) R₂ k↔ba (bN U₁ R₁ F) R₁ k):=by
 obtain⟨hFU,hFR⟩:=aY.1 hF
 have hlk:bN U₂ R₂ (F.image f)=(bN U₁ R₁ F).image f:=by
  ext y;simp only[bC,mem_image,forall_exists_index,and_imp,forall_apply_eq_imp_iff₂]
  refine⟨fun⟨hy,hn,hc⟩=> ?_,fun⟨x,⟨hx,hn,hc⟩,e⟩=>e▸
   ⟨hf x hx,fun⟨a,ha,ea⟩=>hn (hi (hFU ha) hx ea▸ha),
    fun a ha=>(hR a (hFU ha) x hx).1 (hc a ha)⟩⟩
  obtain⟨x,hx,rfl⟩:=hs y hy
  exact⟨x,⟨hx,fun m=>hn ⟨x,m,rfl⟩,fun a ha=>(hR a (hFU ha) x hx).2 (hc a ha)⟩,rfl⟩
 exact⟨aY.2 ⟨image_subset_iff.2 fun x hx=>hf x (hFU hx),
  forall_mem_image.2 fun a ha=>forall_mem_image.2 fun b hb=>
   (hR a (hFU ha) b (hFU hb)).1 (hFR a ha b hb)⟩,
  card_image_of_injOn (hi.mono hFU),hlk,
  fun _=>hlk▸my f (hi.mono cK) fun a ha b hb=>hR a (cK ha) b (cK hb)⟩
lemma kO{α:Type*}{S T:Finset α}(f:α->α) (h1:∀ x∈S,f x∈T) (h2:∀ x∈T,f x∈S)
 (hl:∀ x∈S,f (f x)=x) (hr:∀ x∈T,f (f x)=x):S.card=T.card:=
 card_bij' (fun x _=>f x) (fun x _=>f x) h1 h2 hl hr
lemma gH{α:Type*}{R:α->α->Prop}{k:Nat}: ¬ ba (∅:Finset α) R k:=by
 rintro⟨hk,_,hc⟩;have:=Nat.mul_le_mul hk (show 2<= k+3 by omega);simp at hc;omega
lemma oo{α:Type*}{S:Finset α}{R:α->α->Prop}{k:Nat} (h:ba S R k):S.Nonempty:=
 nonempty_iff_ne_empty.2 fun e=>gH (e▸h)
lemma iL{α:Type*}[DecidableEq α]{A B:Finset α}{R:α->α->Prop}{k:Nat}
 (hdj:Disjoint A B) (hab:∀ a∈A,∀ b∈B,R a b):
 ba (A∪B) R k↔(B=∅/\ba A R k)\/(A=∅/\ba B R k):=by
 refine⟨fun h=> ?_,by rintro(⟨rfl,h⟩ | ⟨rfl,h⟩)<;>simpa using h⟩
 by_cases hA:A=∅
 · exact Or.inr ⟨hA,by simpa[hA] using h⟩
 · have hB:=eq_empty_iff_forall_notMem.2 fun b hb=>disjoint_left.1 hdj
    (h.2.1 A subset_union_left (nonempty_iff_ne_empty.2 hA)
     (fun x hx y hy hn=>hab x hx y ((mem_union.1 hy).resolve_left hn))▸mem_union_right A hb) hb
   exact Or.inl ⟨hB,by simpa[hB] using h⟩
lemma jB{M:Type*}[AddCommMonoid M](a b:Nat)(f:Nat->M):
 ∑ x∈Icc a b,f x=∑ j∈range (b+1-a),f (a+j):=
 sum_bij (fun x _=>x - a) (fun _ h=>mem_range.2 (by have:=mem_Icc.1 h;omega))
  (fun _ h₁ _ h₂ _=>by have:=mem_Icc.1 h₁;have:=mem_Icc.1 h₂;omega)
  (fun j h=>⟨a+j,mem_Icc.2 (by have:=mem_range.1 h;omega),by omega⟩)
  (fun _ h=>congrArg f (by have:=mem_Icc.1 h;omega))
lemma jC{M:Type*}[AddCommMonoid M](a b:Nat)(f:Nat->M):
 ∑ x∈Icc a b,f x=∑ j∈range (b+1-a),f (b-j):=
 sum_bij (fun x _=>b - x) (fun _ h=>mem_range.2 (by have:=mem_Icc.1 h;omega))
  (fun _ h₁ _ h₂ _=>by have:=mem_Icc.1 h₁;have:=mem_Icc.1 h₂;omega)
  (fun j h=>⟨b - j,mem_Icc.2 (by have:=mem_range.1 h;omega),by have:=mem_range.1 h;omega⟩)
  (fun _ h=>congrArg f (by have:=mem_Icc.1 h;omega))
lemma iM{M:Type*}[AddCommMonoid M](a b:Nat)(P:Nat->Prop)[DecidablePred P]
 (f:Nat->M) (c d:Nat) (h:∀ x,(a<= x/\x<= b)/\P x↔c<= x/\x<= d):
 ∑ x∈Icc a b,(if P x then f x else 0)=∑ x∈Icc c d,f x:=by
 rw[<-sum_filter];congr 1;ext x;simp only[mem_filter,mem_Icc,h]
lemma f7{α:Type*}[DecidableEq α](S:Finset α)(P:α->Prop)[DecidablePred P]:
 S.card=(S.filter P).card+(S.filter fun x=> ¬ P x).card:=by
 rw[<-card_union_of_disjoint (disjoint_filter.2 fun _ _ h hn=>hn h)]
 congr 1;ext;simp only[mem_union,mem_filter];tauto
lemma gI{α ι:Type*}[DecidableEq α](S:Finset α)(I:Finset ι)
 (P:ι->α->Prop) [∀ i,DecidablePred (P i)] (hex:∀ x∈S,∃ i∈I,P i x)
 (hun:∀ x∈S,∀ i∈I,∀ j∈I,P i x->P j x->i=j):
 S.card=∑ i∈I,(S.filter (P i)).card:=by
 rw[<-card_biUnion fun i hi j hj hne=>disjoint_left.2 fun x h1 h2=>
  hne (hun x (mem_filter.1 h1).1 i hi j hj (mem_filter.1 h1).2 (mem_filter.1 h2).2)]
 congr 1;ext x;simp only[mem_biUnion,mem_filter]
 exact⟨fun h=>let ⟨i,hi,p⟩:=hex x h;⟨i,hi,h,p⟩,fun⟨_,_,h,_⟩=>h⟩
def aO(n:Nat):Finset (Nat × Nat):=
 (range (n+3)×ˢrange (n+3)).filter fun e=>e.1+2<= e.2/\ ¬ (e.1=0/\e.2=n+2)
lemma aJ{n:Nat}{e:Nat × Nat}: e∈aO n↔e.2<= n+2/\e.1+2<= e.2/\ ¬ (e.1=0/\e.2=n+2):=by
 simp only[aO,mem_filter,mem_product,mem_range];omega
lemma fB:aO 0=∅:=by ext;simp only[aJ,notMem_empty,iff_false];omega
def bV(e₁ e₂:Nat × Nat):Prop:=e₁.1< e₂.1/\e₂.1< e₁.2/\e₁.2< e₂.2
def aK(e₁ e₂:Nat × Nat):Prop:= ¬ bV e₁ e₂/\ ¬ bV e₂ e₁
lemma jD{e₁ e₂:Nat × Nat}:aK e₁ e₂↔aK e₂ e₁:=and_comm
abbrev bb(n:Nat):Finset (Finset (Nat × Nat)):=bm (aO n) aK
abbrev bD(n:Nat)(F:Finset (Nat × Nat)):Finset (Nat × Nat):=bN (aO n) aK F
lemma op(n:Nat):(aO n).card=n*(n+3)/2:=by
 induction n with
 | zero=>simp[fB]
 | succ n ih=>
  rw[f7 (aO (n+1)) fun e=>e.2<= n+2,
   show (aO (n+1)).filter (fun e=>e.2<= n+2)=insert (0,n+2) (aO n) by
    ext⟨_,_⟩;simp only[mem_filter,mem_insert,aJ,Prod.mk.injEq];omega,
   show (aO (n+1)).filter (fun e=> ¬ e.2<= n+2)=(Icc 1 (n+1)).image (·,n+3) by
    ext⟨a,_⟩;simp only[mem_filter,aJ,mem_image,mem_Icc,Prod.mk.injEq]
    exact⟨fun _=>⟨a,by omega,rfl,by omega⟩,fun⟨_,_,rfl,_⟩=>by omega⟩,
   card_insert_of_notMem (by simp[aJ]),ih,
   card_image_of_injective _ fun _ _ h=>(Prod.mk.inj h).1,Nat.card_Icc,
   show (n+1)*(n+1+3)=n*(n+3)+2*(n+2) by ring,
   Nat.add_mul_div_left _ _ (by omega)];omega
lemma oq{k:Nat}(hk:2<= k):ba (aO k) aK k:=by
 refine⟨hk,fun T hTU ⟨e₀,he₀⟩ hsep=>Subset.antisymm hTU ?_,op k⟩
 have step:∀ x∈T,∀ y∈aO k,¬ aK x y->y∈T:=fun x hx y hy h=>
  by_contra fun hn=>h (hsep x hx y hy hn)
 have spM:∀ j,2<= j->j<= k+1->(0,j)∈aO k:=fun _ a _=>aJ.2 ⟨by omega,a,by omega⟩
 have spC:∀ j,2<= j->j<= k+1-> ¬ aK (0,j) (1,k+2):=fun _ _ _=>by simp only[aK,bV];omega
 have eC:∀ e∈aO k,1<= e.1-> ¬ aK (0,e.1+1) e:=fun e he _=>by
  have:=aJ.1 he;simp only[aK,bV];omega
 have:=aJ.1 (hTU he₀)
 obtain⟨j,j1,j2,hj⟩:∃ j,2<= j/\j<= k+1/\(0,j)∈T:=
  if ha:e₀.1=0 then ⟨e₀.2,by omega,by omega,by rwa[<-ha]⟩
  else ⟨e₀.1+1,by omega,by
   omega,step _ he₀ _ (spM _ (by omega) (by omega))
   (mt jD.1 (eC e₀ (hTU he₀) (by omega)))⟩
 have hub:=step _ hj _ (aJ.2 ⟨le_rfl,by omega,by omega⟩) (spC j j1 j2)
 have sp:∀ i,2<= i->i<= k+1->(0,i)∈T:=fun i a b=>step _ hub _ (spM i a b) (mt jD.1 (spC i a b))
 intro e he;have:=aJ.1 he
 exact if ha:e.1=0 then Prod.eta e▸ha▸sp e.2 (by omega) (by omega)
  else step _ (sp (e.1+1) (by omega) (by omega)) _ he (eC e he (by omega))
def ay(n:Nat)(F:Finset (Nat × Nat)):Finset Nat:=
 (Icc 1 (n+1)).filter fun v=>∀ e∈F,¬ (e.1< v/\v< e.2)
abbrev e3(n:Nat)(S:Finset Nat):Finset Nat:=insert 0 (insert (n+2) S)
def dV(n:Nat)(S:Finset Nat):Finset (Nat × Nat):=
 (aO n).filter fun e=>e.1∈e3 n S/\e.2∈e3 n S/\∃ w∈S,e.1< w/\w< e.2
def fC(n:Nat)(F:Finset (Nat × Nat)):Prop:=bD n F=dV n (ay n F)
lemma b0(n:Nat)(F:Finset (Nat × Nat)):ay n F⊆Icc 1 (n+1):=filter_subset _ _
lemma mz{g:Nat}(hg:2<= g)(F:Finset (Nat × Nat)): ay (g-2) F⊆Icc 1 (g-1):=by
 simpa only[show g-2+1=g-1 by omega] using b0 (g-2) F
lemma c8(n:Nat){F:Finset (Nat × Nat)}(hF:F∈bb n): (ay n F).Nonempty:=by
 obtain⟨hFU,hFR⟩:=aY.1 hF
 by_cases hne:F.Nonempty
 · obtain⟨e,he,hmax⟩:=exists_max_image F (fun x=>x.2 - x.1) hne
   have:=aJ.1 (hFU he)
   refine⟨if 1<= e.1 then e.1 else e.2,mem_filter.2
    ⟨mem_Icc.2 (by split_ifs<;>omega),fun f hf=> ?_⟩⟩
   have h:=hFR e he f hf;have:=hmax f hf;simp only[aK,bV] at h;split_ifs<;>omega
 · exact⟨1,mem_filter.2 ⟨mem_Icc.2 ⟨le_rfl,by omega⟩,by simp[not_nonempty_iff_eq_empty.1 hne]⟩⟩
lemma mA{n r:Nat}{F:Finset (Nat × Nat)}(hF:F∈bb n) (hc:(ay n F).card=r+1):
 let v:=(ay n F).min' (c8 n hF)
 v∈Icc 1 (n+1-r)/\v∈ay n F/\∀ w∈ay n F,v<= w:=by
 set S:=ay n F;set v:=S.min' (c8 n hF);have hv:=min'_mem S (c8 n hF)
 have hle:=card_le_card (s:=S) (t:=Icc v (n+1)) fun w hw=>
  mem_Icc.2 ⟨min'_le S w hw,(mem_Icc.1 (b0 n F hw)).2⟩
 rw[hc,Nat.card_Icc] at hle
 exact⟨mem_Icc.2 ⟨(mem_Icc.1 (b0 n F hv)).1,by omega⟩,hv,min'_le S⟩
lemma jE{n u:Nat}{F:Finset (Nat × Nat)}(h1:1<= u)(h2:u<= n+1)
 (hn:u∉ay n F):∃ f∈F,f.1< u/\u< f.2:=by
 simpa[ay,mem_Icc.2 ⟨h1,h2⟩] using hn
lemma jF{n u:Nat}{F:Finset (Nat × Nat)}(hF:F∈bb n)
 (hu:u∈e3 n (ay n F)) {f:Nat × Nat} (hf:f∈F): ¬ (f.1< u/\u< f.2):=by
 have:=aJ.1 ((aY.1 hF).1 hf);simp only[mem_insert] at hu
 rcases hu with rfl | rfl | hu<;>[omega;omega;exact(mem_filter.1 hu).2 f hf]
lemma mB{n:Nat}{F:Finset (Nat × Nat)}(hF:F∈bb n)
 {a b:Nat} (ha:a∈e3 n (ay n F)) (hb:b∈e3 n (ay n F))
 (hab:(a,b)∈aO n) (hgap:∀ w∈ay n F,¬ (a< w/\w< b)):(a,b)∈F:=by
 have:=aJ.1 hab
 obtain⟨f₀,hf₀,hc₀⟩:=jE (by omega) (by omega) fun m=>hgap (a+1) m ⟨by omega,by omega⟩
 obtain⟨f,hfT,hmax⟩:=exists_max_image (F.filter fun f=>f.1< a+1/\a+1< f.2)
  (fun x=>x.2 - x.1) ⟨f₀,mem_filter.2 ⟨hf₀,hc₀⟩⟩
 obtain⟨hfF,_,_⟩:=mem_filter.1 hfT;have:=jF hF ha hfF;have:=jF hF hb hfF
 suffices f.2=b by rwa[show (a,b)=f from Prod.ext (by omega) this.symm]
 by_contra hne
 obtain⟨g,hgF,_⟩:=jE (by omega) (by omega) fun m=>hgap f.2 m ⟨by omega,by omega⟩
 have h:=(aY.1 hF).2 f hfF g hgF;simp only[aK,bV] at h
 have:=hmax g (mem_filter.2 ⟨hgF,by omega⟩);omega
lemma fm{n:Nat}{F:Finset (Nat × Nat)}(hF:F∈bb n):
 dV n (ay n F)=(bD n F).filter fun y=>∃ w∈ay n F,y.1< w/\w< y.2:=by
 ext y;simp only[dV,bN,mem_filter]
 refine⟨fun⟨hy,h1,h2,w,hw,hwy⟩=>⟨⟨hy,fun m=>(mem_filter.1 hw).2 y m hwy,fun f hf=>by
  have:=jF hF h1 hf;have:=jF hF h2 hf;simp only[aK,bV];omega⟩,
  w,hw,hwy⟩,
  fun⟨⟨hy,_,hc⟩,w,hw,hwy⟩=> ?_⟩
 have:=aJ.1 hy;have:=mem_Icc.1 (b0 n F hw)
 have ep:∀ u,(u=y.1\/u=y.2)->u∈e3 n (ay n F):=fun u _=>by
  by_cases h:u=0\/u=n+2;· rcases h with rfl | rfl<;>simp
  refine mem_insert_of_mem (mem_insert_of_mem (by_contra fun hn=> ?_))
  obtain⟨f,hf,_⟩:=jE (by omega) (by omega) hn
  have:=(mem_filter.1 hw).2 f hf;have h:=hc f hf;simp only[aK,bV] at h;omega
 exact⟨hy,ep y.1 (Or.inl rfl),ep y.2 (Or.inr rfl),w,hw,hwy⟩
lemma jG{n:Nat}{F:Finset (Nat × Nat)}(hF:F∈bb n):
 fC n F↔∀ y∈bD n F,∃ w∈ay n F,y.1< w/\w< y.2:=by
 rw[fC,fm hF,eq_comm,filter_eq_self]
lemma mD{n:Nat}{F:Finset (Nat × Nat)}(hF:F∈bb n) (h:bD n F\dV n (ay n F)=∅):fC n F:=
 Subset.antisymm (sdiff_eq_empty_iff_subset.1 h) (by rw[fm hF];exact filter_subset _ _)
lemma ot{n:Nat}{F:Finset (Nat × Nat)}(h:fC n F):
 bD n F\dV n (ay n F)=∅:=by simp[show bD n F=_ from h]
lemma ou{n:Nat}{S:Finset Nat}{e y:Nat × Nat}(he:e∈dV n S)(hy:y∈aO n)
 (hn:∀ w∈S,¬ (y.1< w/\w< y.2)):aK e y:=by
 obtain⟨_,h1,h2,_⟩:=mem_filter.1 he;have:=aJ.1 hy
 have nc:∀ u∈e3 n S,¬ (y.1< u/\u< y.2):=fun u hu=>by
  simp only[mem_insert] at hu;rcases hu with rfl | rfl | hu<;>[omega;omega;exact hn u hu]
 have:=nc e.1 h1;have:=nc e.2 h2;simp only[aK,bV];omega
lemma gJ{n:Nat}{S:Finset Nat}(hS:S⊆Icc 1 (n+1))(hne:S.Nonempty):
 (∀ k,ba (dV n S) aK k↔ba (aO (S.card-1)) aK k)/\(dV n S=∅↔S.card=1):=by
 have:=card_pos.2 hne;set S':=e3 n S
 have bS:∀ u∈S,1<= u/\u< n+2:=fun _ h=>by have:=mem_Icc.1 (hS h);omega
 let iso:Fin (S.card+1+1)≃o S':=S'.orderIsoOfFin (by
  rw[card_insert_of_notMem (by simp;exact fun h=>by have:=bS 0 h;omega),
   card_insert_of_notMem fun h=>(bS _ h).2.ne rfl])
 have bS':∀ x:S',x.1<= n+2:=fun⟨x,hx⟩=>by
  rcases mem_insert.1 hx with rfl | hx;· exact Nat.zero_le _
  rcases mem_insert.1 hx with rfl | hx<;>[exact le_rfl;exact(bS x hx).2.le]
 have e0:(iso 0).1=0:=Nat.eq_zero_of_le_zero <| by
  have:(iso 0).1<=(iso (iso.symm ⟨0,mem_insert_self _ _⟩)).1:=iso.monotone (Fin.zero_le _)
  simpa using this
 have eL:(iso (Fin.last _)).1=n+2:=le_antisymm (bS' _) <| by
  have:(iso (iso.symm ⟨n+2,mem_insert_of_mem (mem_insert_self _ _)⟩)).1<=(iso (Fin.last _)).1:=
   iso.monotone (Fin.le_last _)
  simpa using this
 have hto:∀ a b:Fin (S.card+1+1),a.1+2<= b.1-> ¬ (a.1=0/\b.1=S.card+1)->
  ((iso a).1,(iso b).1)∈dV n S:=fun a b hab hn=>by
  let m:Fin (S.card+1+1):=⟨a.1+1,by omega⟩
  have:(iso 0).1<(iso m).1:=iso.strictMono (Fin.lt_def.2 (by dsimp[m];omega))
  have:(iso m).1<(iso (Fin.last _)).1:=iso.strictMono (Fin.lt_def.2 (by simp[m,Fin.last];omega))
  have hm:(iso m).1∈S:=by
   have c:=(iso m).2;simp only[S',e3,mem_insert] at c;rcases c with h | h | h<;>[omega;omega;exact
    h]
  have:(iso a).1<(iso m).1:=iso.strictMono (Fin.lt_def.2 (Nat.lt_succ_self _))
  have:(iso m).1<(iso b).1:=iso.strictMono (Fin.lt_def.2 hab);have:=bS' (iso b)
  exact mem_filter.2 ⟨aJ.2 ⟨by omega,by
   omega,fun⟨ea,eb⟩=>hn
   ⟨congrArg Fin.val (iso.injective (Subtype.ext (ea.trans e0.symm))),
    congrArg Fin.val (iso.injective (Subtype.ext (eb.trans eL.symm)))⟩⟩,
   (iso a).2,(iso b).2,(iso m).1,hm,by omega,by omega⟩
 have hfr:∀ f∈dV n S,∃ x∈aO (S.card-1),
  ∃ ha:x.1< S.card+2,∃ hb:x.2< S.card+2,((iso ⟨x.1,ha⟩).1,(iso ⟨x.2,hb⟩).1)=f:=
  fun f hf=>by
   obtain⟨hfu,f1,f2,w,hw,hwf⟩:=mem_filter.1 hf
   let a:=iso.symm ⟨f.1,f1⟩;let b:=iso.symm ⟨f.2,f2⟩
   have:a.1<(iso.symm ⟨w,mem_insert_of_mem (mem_insert_of_mem hw)⟩).1:=iso.symm.strictMono hwf.1
   have:(iso.symm ⟨w,mem_insert_of_mem (mem_insert_of_mem hw)⟩).1< b.1:=iso.symm.strictMono hwf.2
   exact⟨(a.1,b.1),aJ.2 ⟨by omega,by
    omega,fun⟨c1,c2⟩=>(aJ.1 hfu).2.2
    ⟨by
     have:a=0:=Fin.ext c1;rw[<-e0,<-this];simp[a],
     by have:b=Fin.last _:=Fin.ext (by dsimp[Fin.last] at c2 ⊢;omega);rw[<-eL,<-this];simp[b]⟩⟩,
    a.2,b.2,by simp[a,b]⟩
 let g (u:Nat):=if h:u< S.card+2 then (iso ⟨u,h⟩).1 else 0
 have bd:∀ {x},x∈aO (S.card-1)->x.1< S.card+2/\x.2< S.card+2:=fun h=>by have:=aJ.1 h;omega
 have glt:∀ {u v},u< S.card+2->v< S.card+2->(g u< g v↔u< v):=
  fun hu hv=>by simp only[g,dif_pos hu,dif_pos hv];exact iso.lt_iff_lt
 exact⟨fun _=>(kN (fun x=>(g x.1,g x.2)) (fun x hx=>by
   obtain⟨u,v⟩:=bd hx;have:=aJ.1 hx;simp only[g,dif_pos u,dif_pos v]
   exact hto _ _ (by dsimp;omega) (by dsimp;omega))
  (fun x hx y hy e=>by
   simp only[g,dif_pos (bd hx).1,dif_pos (bd hx).2,dif_pos (bd hy).1,dif_pos (bd hy).2,
    Prod.mk.injEq] at e
   exact Prod.ext (congrArg Fin.val (iso.injective (Subtype.ext e.1)))
    (congrArg Fin.val (iso.injective (Subtype.ext e.2))))
  (fun f hf=>let ⟨x,hx,u,v,e⟩:=hfr f hf;⟨x,hx,by simpa[g,u,v] using e⟩)
  (fun _ hx _ hy=>by
   simp only[aK,bV,glt (bd hx).1 (bd hy).1,glt (bd hy).1 (bd hx).2,
    glt (bd hx).2 (bd hy).2,glt (bd hy).1 (bd hx).1,glt (bd hx).1 (bd hy).2,
    glt (bd hy).2 (bd hx).2])).symm,
  ⟨fun he=>by_contra fun _=>notMem_empty _
   (he▸hto ⟨0,by omega⟩ ⟨2,by omega⟩ (by dsimp;omega) (by dsimp;omega)),
   fun h1=>eq_empty_iff_forall_notMem.2 fun f hf=>by
    obtain⟨x,hx,_⟩:=hfr f hf;simp[h1,fB] at hx⟩⟩
def bx(v:Nat)(e:Nat × Nat):Nat × Nat:=(e.1+v,e.2+v)
lemma mE(v:Nat):Function.Injective (bx v):=fun⟨_,_⟩ ⟨_,_⟩ h=>by
 simp only[bx,Prod.mk.injEq] at h;ext<;>omega
lemma jH{v:Nat}{a b:Nat × Nat}:aK (bx v a) (bx v b)↔aK a b:=by simp only[bx,aK,bV];omega
def eD(v:Nat)(F:Finset (Nat × Nat)):Finset (Nat × Nat):=
 F.filter fun e=>e.2<= v/\ ¬ (e.1=0/\e.2=v)
def dH(n v:Nat)(F:Finset (Nat × Nat)):Finset (Nat × Nat):=
 (F.filter fun e=>v<= e.1/\ ¬ (e.1=v/\e.2=n+2)).image fun e=>(e.1 - v,e.2 - v)
def cE(v:Nat)(FL FR:Finset (Nat × Nat)):Finset (Nat × Nat):=
 (if 2<= v then {(0,v)} else ∅)∪FL∪FR.image (bx v)
def d8(n v:Nat)(FL FR:Finset (Nat × Nat)):Finset (Nat × Nat):=
 (if v<= n then {(v,n+2)} else ∅)∪cE v FL FR
lemma jI{n v:Nat}{F:Finset (Nat × Nat)}(hF:F∈bb n):eD v F∈bb (v-2):=aY.2 ⟨fun _ h=>by
  obtain⟨hf,_,_⟩:=mem_filter.1 h;have:=aJ.1 ((aY.1 hF).1 hf)
  exact aJ.2 ⟨by omega,by omega,by omega⟩,
  fun x hx y hy=>(aY.1 hF).2 x (mem_filter.1 hx).1 y (mem_filter.1 hy).1⟩
lemma jJ{n v:Nat}{F:Finset (Nat × Nat)}(hF:F∈bb n): dH n v F∈bb (n-v):=by
 obtain⟨hU,hR⟩:=aY.1 hF
 refine aY.2 ⟨forall_mem_image.2 fun _ h=> ?_,
  forall_mem_image.2 fun x hx=>forall_mem_image.2 fun y hy=> ?_⟩
 · obtain⟨hf,_,_⟩:=mem_filter.1 h;have:=aJ.1 (hU hf)
   exact aJ.2 ⟨by omega,by omega,by omega⟩
 · have h:=hR x (mem_filter.1 hx).1 y (mem_filter.1 hy).1
   have:=(mem_filter.1 hx).2.1;have:=(mem_filter.1 hy).2.1
   simp only[aK,bV] at h ⊢;omega
lemma mF{n v:Nat}(hv:v∈Icc 1 (n+1)){FL FR F:Finset (Nat × Nat)}
 (hL:FL∈bb (v-2)) (hR:FR∈bb (n-v))
 (hs1:cE v FL FR⊆F) (hs2:F⊆d8 n v FL FR):
 let U:=bD (v-2) FL∪(bD (n-v) FR).image (bx v)
 F∈bb n/\eD v F=FL/\dH n v F=FR/\(∀ x∈F,¬ (x.1< v/\v< x.2))/\
  U⊆bD n F/\(∀ y∈bD n F,(y.1< v/\v< y.2)\/y=(v,n+2)\/y∈U)/\
  (cE v FL FR).card=(if 2<= v then 1 else 0)+FL.card+FR.card:=by
 obtain⟨hv1,hv2⟩:=mem_Icc.1 hv;obtain⟨hLU,hLR⟩:=aY.1 hL;obtain⟨hRU,hRR⟩:=aY.1 hR
 have dec:∀ x∈d8 n v FL FR,(v<= n/\x=(v,n+2))\/(2<= v/\x=(0,v))\/
  x∈FL\/∃ e∈FR,bx v e=x:=fun x hx=>by
  simp only[d8,cE,mem_union,mem_image] at hx;rcases hx with h | (h | h) | h
  · split_ifs at h<;>simp_all
  · split_ifs at h<;>simp_all
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
 have uL:∀ {e},e∈aO (v - 2)->e∈aO n/\e.2<= v/\ ¬ (e.1=0/\e.2=v):=fun h=>by
  have:=aJ.1 h;exact⟨aJ.2 ⟨by omega,by omega,by omega⟩,by omega,by omega⟩
 have uR:∀ {e},e∈aO (n - v)->bx v e∈aO n/\ ¬ (bx v e=(v,n+2)):=fun h=>by
  have:=aJ.1 h
  exact⟨aJ.2 ⟨by simp[bx];omega,by simp[bx];omega,by simp[bx];omega⟩,
   by simp[bx,Prod.ext_iff];omega⟩
 have hcl:∀ x∈d8 n v FL FR,∀ y∈aO n,(y.2<= v->(∀ a∈FL,aK a y)->aK x y)/\
  (v<= y.1->(∀ b∈FR,aK (bx v b) y)->aK x y):=fun x hx y hy=>by
  have:=aJ.1 hy
  rcases dec x hx with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx | ⟨e,he,rfl⟩
  · simp only[aK,bV];constructor<;>(intro _ _;omega)
  · simp only[aK,bV];constructor<;>(intro _ _;omega)
  · have:=(uL (hLU hx)).2;exact⟨fun _ h=>h x hx,fun _ _=>by simp only[aK,bV];omega⟩
  · exact⟨fun _ _=>by simp only[bx,aK,bV];omega,fun _ h=>h e he⟩
 have hsub:d8 n v FL FR⊆aO n:=fun x hx=>by
  rcases dec x hx with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx | ⟨e,he,rfl⟩
  · exact aJ.2 ⟨le_rfl,by omega,by omega⟩
  · exact aJ.2 ⟨by omega,by omega,by omega⟩
  · exact(uL (hLU hx)).1
  · exact(uR (hRU he)).1
 have hl:eD v F=FL:=by
  ext x;simp only[eD,mem_filter]
  refine⟨fun⟨hx,_,_⟩=> ?_,fun hx=>⟨hs1 (by simp[cE,hx]),(uL (hLU hx)).2⟩⟩
  rcases dec x (hs2 hx) with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx | ⟨e,he,rfl⟩<;>[omega;tauto;exact hx;
   (have:=aJ.1 (hRU he);simp only[bx] at*;omega)]
 have hr:dH n v F=FR:=by
  ext x;simp only[dH,mem_image,mem_filter]
  refine⟨fun⟨y,⟨hy,_,_⟩,ey⟩=> ?_,fun hx=>⟨bx v x,
   ⟨hs1 (mem_union_right _ (mem_image_of_mem _ hx)),Nat.le_add_left _ _,
    by have:=(uR (hRU hx)).2;simpa[Prod.ext_iff] using this⟩,by simp[bx]⟩⟩
  subst ey;rcases dec y (hs2 hy) with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hy | ⟨e,he,rfl⟩
  · tauto
  · omega
  · have:=(uL (hLU hy)).2;have:=aJ.1 (hLU hy);omega
  · simpa[bx] using he
 refine⟨aY.2 ⟨hs2.trans hsub,fun x hx y hy=> ?_⟩,hl,hr,fun x hx=> ?_,
  fun z hz=> ?_,fun y hy=> ?_,?_⟩
 · have cl:=hcl x (hs2 hx) y (hsub (hs2 hy))
   rcases dec y (hs2 hy) with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hy | ⟨e,he,rfl⟩
   · exact cl.2 le_rfl fun b hb=>by have:=aJ.1 (hRU hb);simp only[bx,aK,bV];omega
   · exact cl.1 le_rfl fun a ha=>by have:=(uL (hLU ha)).2;simp only[aK,bV];omega
   · exact cl.1 (uL (hLU hy)).2.1 fun a ha=>hLR a ha y hy
   · exact cl.2 (Nat.le_add_left _ _) fun b hb=>jH.2 (hRR b hb e he)
 · rcases dec x (hs2 hx) with ⟨_,rfl⟩ | ⟨_,rfl⟩ | hx | ⟨_,_,rfl⟩<;>
    [omega;omega;(have:=(uL (hLU hx)).2;omega);(simp only[bx];omega)]
 · rcases mem_union.1 hz with hz | hz
   · obtain⟨hu,hn,hc⟩:=bC.1 hz;obtain⟨hzn,hzv⟩:=uL hu
     exact bC.2 ⟨hzn,fun m=>hn (hl▸mem_filter.2 ⟨m,hzv⟩),
      fun x hx=>(hcl x (hs2 hx) z hzn).1 hzv.1 hc⟩
   · obtain⟨e,he,rfl⟩:=mem_image.1 hz;obtain⟨hu,hn,hc⟩:=bC.1 he
     obtain⟨hzn,hne⟩:=uR hu
     exact bC.2 ⟨hzn,fun m=>hn (hr▸mem_image.2 ⟨_,mem_filter.2
      ⟨m,Nat.le_add_left _ _,by simpa[Prod.ext_iff] using hne⟩,by simp[bx]⟩),
      fun x hx=>(hcl x (hs2 hx) _ hzn).2 (Nat.le_add_left _ _) fun b hb=>jH.2 (hc b hb)⟩
 · obtain⟨hyu,hny,hcy⟩:=bC.1 hy;have:=aJ.1 hyu
   by_cases hcv:y.1< v/\v< y.2;· exact Or.inl hcv
   by_cases heq:y=(v,n+2);· exact Or.inr (Or.inl heq)
   refine Or.inr (Or.inr (if hle:y.2<= v then mem_union_left _ (bC.2
    ⟨aJ.2 ⟨by omega,by
     omega,fun⟨e1,e2⟩=>hny <| hs1 <| by rw[<-Prod.eta y,e1,e2];simp[cE,show 2<= v by omega]⟩,
     fun m=>hny (hs1 (by simp[cE,m])),fun a ha=>hcy a (hs1 (by simp[cE,ha]))⟩)
   else ?_))
   have ey:bx v (y.1-v,y.2-v)=y:=Prod.ext (by dsimp[bx];omega) (by dsimp[bx];omega)
   exact mem_union_right _ (mem_image.2 ⟨(y.1-v,y.2-v),bC.2
    ⟨aJ.2 ⟨by omega,by omega,fun⟨_,_⟩=>heq (Prod.ext (by omega) (by omega))⟩,
     fun m=>hny (hs1 (mem_union_right _ (ey▸mem_image_of_mem _ m))),
     fun b hb=>jH.1 (ey.symm▸hcy _ (hs1 (mem_union_right _ (mem_image_of_mem _ hb))))⟩,ey⟩)
 · rw[cE,card_union_of_disjoint (disjoint_right.2 fun _ hy m=>by
    obtain⟨e,_,rfl⟩:=mem_image.1 hy;rcases mem_union.1 m with m | m
    · split_ifs at m<;>simp_all[bx]
    · have:=aJ.1 (hLU m);simp only[bx] at*;omega),
    card_union_of_disjoint (by
     split_ifs<;>
     [exact disjoint_singleton_left.2 fun m=>(uL (hLU m)).2.2 ⟨rfl,rfl⟩;simp]),
    card_image_of_injective _ (mE v)];split_ifs<;>simp
lemma gK{n v:Nat}(hv:v∈Icc 1 (n+1))
 {FL FR:Finset (Nat × Nat)} (hL:FL∈bb (v-2)) (hR:FR∈bb (n-v)):
 let F:=d8 n v FL FR
 F∈bb n/\ay n F={v}/\eD v F=FL/\dH n v F=FR/\
  F.card=(if 2<= v then 1 else 0)+FL.card+(if v<= n then 1 else 0)+FR.card/\
  bD n F=bD (v-2) FL∪(bD (n-v) FR).image (bx v):=by
 obtain⟨hv1,hv2⟩:=mem_Icc.1 hv
 obtain⟨hf,hl,hr,hncv,hU1,hU2,hcJ⟩:=mF hv hL hR subset_union_right Subset.rfl
 set F:=d8 n v FL FR;have mL:2<= v->(0,v)∈F:=fun h=>by simp[F,d8,cE,h]
 have mR:v<= n->(v,n+2)∈F:=fun h=>by simp[F,d8,h]
 have nR:(v,n+2)∉cE v FL FR:=by
  simp only[cE,bx,mem_union,mem_image,not_or,not_exists,not_and]
  exact⟨⟨by split_ifs<;>simp;omega,fun m=>by have:=aJ.1 ((aY.1 hL).1 m);omega⟩,
   fun e he eq=>by have:=aJ.1 ((aY.1 hR).1 he);injection eq;omega⟩
 refine⟨hf,?_,hl,hr,?_,Subset.antisymm (fun y hy=> ?_) hU1⟩
 · ext w;simp only[ay,mem_filter,mem_Icc,mem_singleton]
   refine⟨fun⟨_,h⟩=>by_contra fun ne=>(lt_or_gt_of_ne ne).elim
    (fun l=>h _ (mL (by omega)) ⟨by omega,l⟩) (fun l=>h _ (mR (by omega)) ⟨l,by omega⟩),
    fun e=>e▸⟨⟨hv1,hv2⟩,hncv⟩⟩
 · change((if v<= n then {(v,n+2)} else ∅)∪cE v FL FR).card=_
   by_cases h:v<= n
   · rw[if_pos h,singleton_union,card_insert_of_notMem nR,hcJ];split_ifs<;>omega
   · rw[if_neg h,empty_union,hcJ];split_ifs<;>omega
 · obtain⟨hyu,hny,hcy⟩:=bC.1 hy;have:=aJ.1 hyu
   rcases hU2 y hy with _ | rfl | h
   · exfalso;by_cases h:2<= v/\0< y.1
     · have:=hcy _ (mL h.1);simp only[aK,bV] at this;omega
     · have:=hcy _ (mR (by omega));simp only[aK,bV] at this;omega
   · exact False.elim (hny (mR (by omega)))
   · exact h
lemma jK{n v:Nat}(hv1:1<= v)(hvn:v<= n)
 {FL FR:Finset (Nat × Nat)} (hL:FL∈bb (v-2)) (hR:FR∈bb (n-v)):
 let F:=cE v FL FR
 F∈bb n/\ay n F=insert v ((ay (n-v) FR).image (· +v))/\eD v F=FL/\dH n v F=FR/\
  F.card=(if 2<= v then 1 else 0)+FL.card+FR.card/\
  (fC n F↔bD (v-2) FL=∅/\fC (n-v) FR):=by
 obtain⟨hf,hl,hr,hncv,hU1,hU2,hcd⟩:=
  mF (mem_Icc.2 ⟨hv1,by omega⟩) hL hR Subset.rfl subset_union_right
 set F:=cE v FL FR
 have hbv:ay n F=insert v ((ay (n-v) FR).image (· +v)):=by
  ext w;simp only[ay,mem_filter,mem_Icc,mem_insert,mem_image]
  refine⟨fun⟨_,hnc⟩=>if h:w< v then
   False.elim (hnc (0,v) (by simp[F,cE,show 2<= v by omega]) ⟨by omega,h⟩)
   else (eq_or_lt_of_le (not_lt.1 h)).imp (·.symm) fun _=>⟨w - v,⟨⟨by omega,by omega⟩,
    fun e he _=>hnc (bx v e) (mem_union_right _ (mem_image_of_mem _ he))
     ⟨by dsimp[bx];omega,by dsimp[bx];omega⟩⟩,by omega⟩,?_⟩
  rintro(rfl | ⟨u,⟨_,hnc⟩,rfl⟩)
  · exact⟨⟨hv1,by omega⟩,hncv⟩
  · refine⟨⟨by omega,by omega⟩,fun x hx=> ?_⟩
    simp only[F,cE,bx,mem_union,mem_image] at hx;rcases hx with (hx | hx) | ⟨e,he,rfl⟩
    · split_ifs at hx<;>[rw[mem_singleton.1 hx];simp at hx];omega
    · have:=aJ.1 ((aY.1 hL).1 hx);omega
    · have:=hnc e he;omega
 refine⟨hf,hbv,hl,hr,hcd,?_⟩
 rw[jG hf,jG hR,eq_empty_iff_forall_notMem]
 obtain⟨u₀,hu₀⟩:=c8 (n-v) hR;have:=mem_Icc.1 (b0 _ _ hu₀)
 have inB:∀ u∈ay (n - v) FR,u+v∈ay n F:=fun u hu=>
  hbv▸mem_insert_of_mem (mem_image_of_mem _ hu)
 refine⟨fun h=>⟨fun y hy=> ?_,fun e he=> ?_⟩,fun⟨heL,hpR⟩ y hy=> ?_⟩
 · obtain⟨w,hw,_⟩:=h y (hU1 (mem_union_left _ hy));have:=aJ.1 (cK hy)
   rw[hbv] at hw;rcases mem_insert.1 hw with rfl | hw;· omega
   obtain⟨_,_,rfl⟩:=mem_image.1 hw;omega
 · obtain⟨w,hw,hwy⟩:=h _ (hU1 (mem_union_right _ (mem_image_of_mem _ he)))
   rw[hbv] at hw;dsimp[bx] at hwy;rcases mem_insert.1 hw with rfl | hw;· omega
   obtain⟨u,hu,rfl⟩:=mem_image.1 hw;exact⟨u,hu,by omega,by omega⟩
 · rcases hU2 y hy with hcv | rfl | hy
   · exact⟨v,hbv▸mem_insert_self _ _,hcv⟩
   · exact⟨u₀+v,inB u₀ hu₀,by omega⟩
   · refine(mem_union.1 hy).elim (fun h=>False.elim (heL y h)) fun h=> ?_
     obtain⟨e,he,rfl⟩:=mem_image.1 h;obtain⟨u,hu,_⟩:=hpR e he
     exact⟨u+v,inB u hu,by dsimp[bx];omega⟩
lemma mG{n v:Nat}{F:Finset (Nat × Nat)}(hF:F∈bb n) (hv:v∈ay n F) (hmin:∀ u∈ay n F,v<= u):
 F.erase (v,n+2)=cE v (eD v F) (dH n v F):=by
 have:=mem_Icc.1 (b0 n F hv)
 ext e;simp only[mem_erase,ne_eq,cE,eD,dH,bx,mem_union,mem_filter,
  mem_image,Prod.ext_iff,not_and_or]
 refine⟨fun⟨hne,he⟩=> ?_,?_⟩
 · have:=aJ.1 ((aY.1 hF).1 he);have:=(mem_filter.1 hv).2 e he
   by_cases hle:e.2<= v
   · exact Or.inl (if h0:e.1=0/\e.2=v then Or.inl (by
      rw[if_pos (by omega),mem_singleton];exact Prod.ext h0.1 h0.2)
      else Or.inr ⟨he,hle,not_and_or.1 h0⟩)
   · exact Or.inr ⟨(e.1-v,e.2-v),⟨e,⟨he,by omega,hne⟩,rfl,rfl⟩,by omega,by omega⟩
 · rintro((he | ⟨he,_,_⟩) | ⟨_,⟨f,⟨hf,_,hne⟩,ea,eb⟩,e1,e2⟩)
   · split_ifs at he with h<;>[rw[mem_singleton.1 he];simp at he]
     exact⟨by
      omega,mB hF (mem_insert_self _ _)
      (mem_insert_of_mem (mem_insert_of_mem hv)) (aJ.2 ⟨by omega,h,by omega⟩)
      fun u hu _=>by have:=hmin u hu;omega⟩
   · exact⟨by omega,he⟩
   · have:=aJ.1 ((aY.1 hF).1 hf)
     exact(show e=f from Prod.ext (by omega) (by omega))▸⟨hne,hf⟩
lemma jL{n v:Nat}{F:Finset (Nat × Nat)}(hF:F∈bb n)
 (hbv:ay n F={v}):F=d8 n v (eD v F) (dH n v F):=by
 have hv:v∈ay n F:=hbv▸mem_singleton_self v;have:=mem_Icc.1 (b0 n F hv)
 rw[d8,<-mG hF hv fun _ h=>by simp[hbv] at h;omega]
 split_ifs with h
 · rw[singleton_union,insert_erase (mB hF (by simp[hbv]) (by simp)
    (aJ.2 ⟨le_rfl,by omega,by omega⟩) (by simp[hbv]))]
 · rw[empty_union,erase_eq_of_notMem fun m=>by have:=aJ.1 ((aY.1 hF).1 m);omega]
lemma mH{n:Nat}{F:Finset (Nat × Nat)}(hF:F∈bb n)(hc:2<=(ay n F).card):
 let v:=(ay n F).min' (c8 n hF)
 1<= v/\v<= n/\F=cE v (eD v F) (dH n v F):=by
 set S:=ay n F;set v:=S.min' (c8 n hF)
 have hv:=min'_mem S (c8 n hF);obtain⟨w,hw,hne⟩:=exists_mem_ne hc v
 have hvw:=lt_of_le_of_ne (min'_le S w hw) hne.symm
 have:=mem_Icc.1 (b0 n F hv);have:=mem_Icc.1 (b0 n F hw)
 exact⟨by omega,by omega,by
  rw[<-mG hF hv (min'_le S),
  erase_eq_of_notMem fun m=>(mem_filter.1 hw).2 _ m ⟨hvw,by omega⟩]⟩
lemma kP(v:Nat)(S:Finset Nat)(hS:∀ u∈S,1<= u): (insert v (S.image (· +v))).card=S.card+1:=by
 rw[card_insert_of_notMem fun h=>by
  obtain⟨u,hu,_⟩:=mem_image.1 h;have:=hS u hu;omega,
  card_image_of_injective _ (add_left_injective v)]
lemma cU(n:Nat):∀ F∈bb n,F.card<= n/\(bD n F=∅↔F.card=n)/\
  (fC n F->F.card+(ay n F).card=n+1):=by
 induction n using Nat.strongRecOn with
 | ind n ih=>
  intro F hF;rcases n with _ | m
  · obtain rfl:F=∅:=by simpa[bb,fB,mv] using hF
    simp[bD,kM,fB,show ay 0 ∅={1} by ext;simp[ay]]
  · set n:=m+1;have hne:=c8 n hF;have:=card_pos.2 hne
    have bi:=(gJ (b0 n F) hne).2
    by_cases h1:(ay n F).card=1
    · obtain⟨v,hv⟩:=card_eq_one.1 h1
      have hvI:=b0 n F (hv▸mem_singleton_self v);have:=mem_Icc.1 hvI
      have hL:=jI (v:=v) hF;have hR:=jJ (v:=v) hF
      have ihL:=ih (v-2) (by omega) _ hL;have ihR:=ih (n-v) (by omega) _ hR
      obtain⟨_,_,_,_,hcd,hlk⟩:=gK hvI hL hR;rw[<-jL hF hv] at hcd hlk
      have hi:bD n F=∅↔F.card=n:=by
       simp only[hlk,union_eq_empty,image_eq_empty,ihL.2.1,ihR.2.1];split_ifs at hcd<;>omega
      exact⟨by split_ifs at hcd<;>omega,hi,fun hp=>by have:=hi.1 (hp.trans (bi.2 h1));omega⟩
    · obtain⟨hv1,hvn,heq⟩:=mH hF (by omega)
      set v:=(ay n F).min' hne;have hL:=jI (v:=v) hF;have hR:=jJ (v:=v) hF
      have ihL:=ih (v-2) (by omega) _ hL;have ihR:=ih (n-v) (by omega) _ hR
      obtain⟨_,hbv,_,_,hcd,hpure⟩:=jK hv1 hvn hL hR;rw[<-heq] at hbv hcd hpure
      refine⟨by
       split_ifs at hcd<;>omega,
       ⟨fun he=>False.elim (h1 (bi.1 (by simp[fm hF,he]))),
        fun _=>by split_ifs at hcd<;>omega⟩,fun hp=> ?_⟩
      have:=ihL.2.1.1 (hpure.1 hp).1;have:=ihR.2.2 (hpure.1 hp).2
      rw[hbv,kP _ _ fun u hu=>(mem_Icc.1 (b0 _ _ hu)).1]
      have:=card_pos.2 (c8 _ hR);split_ifs at hcd<;>omega
lemma jM{n v:Nat}(hv:v∈Icc 1 (n+1))
 (P PL PR:Finset (Nat × Nat)->Prop) [DecidablePred P] [DecidablePred PL] [DecidablePred PR]
 (hiff:∀ {FL FR},FL∈bb (v-2)->FR∈bb (n-v)->(P (d8 n v FL FR)↔PL FL/\PR FR)):
 ((bb n).filter fun F=>ay n F={v}/\P F).card=
  ((bb (v-2)).filter PL).card*((bb (n-v)).filter PR).card:=by
 rw[<-card_product]
 exact card_bij' (fun F _=>(eD v F,dH n v F)) (fun p _=>d8 n v p.1 p.2) (fun F hF=>by
   obtain⟨hf,hbv,hp⟩:=mem_filter.1 hF;have hL:=jI (v:=v) hf;have hR:=jJ (v:=v) hf
   obtain⟨pL,pR⟩:=(hiff hL hR).1 ((jL hf hbv)▸hp)
   exact mem_product.2 ⟨mem_filter.2 ⟨hL,pL⟩,mem_filter.2 ⟨hR,pR⟩⟩)
  (fun _ hp=>let ⟨a,b⟩:=mem_product.1 hp;let ⟨hL,pL⟩:=mem_filter.1 a
   let ⟨hR,pR⟩:=mem_filter.1 b;let ⟨hf,hbv,_⟩:=gK hv hL hR
   mem_filter.2 ⟨hf,hbv,(hiff hL hR).2 ⟨pL,pR⟩⟩)
  (fun _ hF=>(jL (mem_filter.1 hF).1 (mem_filter.1 hF).2.1).symm)
  (fun _ hp=>by
   have g:=gK hv (mem_filter.1 (mem_product.1 hp).1).1 (mem_filter.1 (mem_product.1 hp).2).1
   exact Prod.ext g.2.2.1 g.2.2.2.1)
lemma mJ(n:Nat):cS (aO n) aK n=catalan (n+1):=by
 induction n using Nat.strongRecOn with
 | ind n ih=>
  have mC:∀ m ≤ n,((bb (m-1)).filter (·.card=m-1)).card=catalan m:=by
   rintro(_ | m) hm
   · rw[show 0-1=0 from rfl,bb,fB,mv,catalan_zero]
     rw[filter_true_of_mem (by simp),card_singleton]
   · exact ih m (by omega)
  unfold cS
  rw[gI _ (Icc 1 (n+1)) (fun v F=>ay n F={v}) (fun F hF=>by
    obtain⟨hf,hc⟩:=mem_filter.1 hF
    obtain⟨v,hv⟩:=card_eq_one.1 ((gJ (b0 n F)
     (c8 n hf)).2.1 (by simp[fm hf,(cU n F hf).2.1.2 hc]))
    exact⟨v,b0 n F (hv▸mem_singleton_self v),hv⟩)
   (fun _ _ _ _ _ _ a b=>singleton_injective (a.symm.trans b)),
   catalan_succ,Fin.sum_univ_eq_sum_range fun a=>catalan a*catalan (n - a),
   jB,show n+1+1-1=n+1 by omega]
  refine sum_congr rfl fun a ha=> ?_
  have:=mem_range.1 ha;set v:=1+a;have hv:v∈Icc 1 (n+1):=mem_Icc.2 ⟨by omega,by omega⟩
  rw[filter_filter,show ((bb n).filter fun F=>F.card=n/\ay n F={v})=
   (bb n).filter fun F=>ay n F={v}/\F.card=n from filter_congr fun _ _=>and_comm,
   jM hv (·.card=n) (·.card=v - 2) (·.card=n - v) fun hL hR=>by
    obtain⟨_,_,_,_,hcd,_⟩:=gK hv hL hR
    have:=(cU _ _ hL).1;have:=(cU _ _ hR).1;split_ifs at hcd<;>omega,
   <-mC a (by omega),<-mC (n-a) (by omega),show a-1=v-2 by omega,show n-a - 1=n-v by omega]
lemma h6(m:Nat):((bb (m-1)).filter (·.card=m-1)).card=catalan m:=by
 change cS _ _ _=_;rw[mJ];cases m<;>simp[catalan_zero,catalan_one]
def cH(n r:Nat):Finset (Finset (Nat × Nat)):=
 (bb n).filter fun F=>(ay n F).card=r/\fC n F
lemma dz{n r:Nat}{F:Finset (Nat × Nat)}: F∈cH n r↔F∈bb n/\(ay n F).card=r/\fC n F:=mem_filter
lemma kQ{n r v:Nat}(hr:1<= r)(hv1:1<= v)(hvn:v<= n):
 ((cH n (r+1)).filter fun F=>v∈ay n F/\∀ w∈ay n F,v<= w).card=
  catalan (v-1)*(cH (n-v) r).card:=by
 rw[<-h6 (v-1),show v-1 - 1=v-2 by omega,<-card_product]
 have mkE:∀ F∈(cH n (r+1)).filter fun F=>v∈ay n F/\∀ w∈ay n F,v<= w,
  F=cE v (eD v F) (dH n v F):=fun F hF=>by
  obtain⟨hP,hvS,hvm⟩:=mem_filter.1 hF;obtain⟨hf,hcr,_⟩:=dz.1 hP
  obtain⟨_,_,e⟩:=mH hf (by omega)
  rwa[show (ay n F).min' (c8 n hf)=v from
   le_antisymm (min'_le _ v hvS) (hvm _ (min'_mem _ _))] at e
 refine card_bij' (fun F _=>(eD v F,dH n v F)) (fun p _=>cE v p.1 p.2) (fun F hF=>by
   obtain⟨hf,hcr,hbp⟩:=dz.1 (mem_filter.1 hF).1;have hL:=jI (v:=v) hf;have hR:=jJ (v:=v) hf
   obtain⟨_,hbv,_,_,_,hp⟩:=jK hv1 hvn hL hR;rw[<-mkE F hF] at hbv hp
   rw[hbv,kP _ _ fun u hu=>(mem_Icc.1 (b0 _ _ hu)).1] at hcr
   exact mem_product.2 ⟨mem_filter.2 ⟨hL,(cU _ _ hL).2.1.1 (hp.1 hbp).1⟩,
    dz.2 ⟨hR,Nat.succ.inj hcr,(hp.1 hbp).2⟩⟩)
  (fun⟨FL,FR⟩ hp=>by
   obtain⟨hL,hR⟩:=mem_product.1 hp
   obtain⟨hLf,hLc⟩:=mem_filter.1 hL;obtain⟨hRf,hRc,hRp⟩:=dz.1 hR
   obtain⟨hf,hbv,_,_,_,hp⟩:=jK hv1 hvn hLf hRf
   refine mem_filter.2 ⟨dz.2 ⟨hf,by rw[hbv,kP _ _ fun u hu=>(mem_Icc.1 (b0 _ _ hu)).1,hRc],
    hp.2 ⟨(cU _ _ hLf).2.1.2 hLc,hRp⟩⟩,hbv▸mem_insert_self _ _,fun w hw=> ?_⟩
   rw[hbv] at hw;rcases mem_insert.1 hw with rfl | hw;· exact le_rfl
   obtain⟨_,_,rfl⟩:=mem_image.1 hw;omega)
  (fun F hF=>(mkE F hF).symm)
  (fun⟨_,_⟩ hp=>by
   have g:=jK hv1 hvn (mem_filter.1 (mem_product.1 hp).1).1 (dz.1 (mem_product.1 hp).2).1
   exact Prod.ext g.2.2.1 g.2.2.2.1)
lemma kR{n r:Nat}(hr1:1<= r)(hrn:r<= n+1): (cH n r).card=bw (r+1) (n+1-r):=by
 induction r generalizing n with
 | zero=>omega
 | succ r ih=>
  rcases r with _ | r'
  · rw[Nat.add_sub_cancel,kJ,<-mJ n]
    refine congrArg card (filter_congr fun F hf=>⟨fun⟨_,hbp⟩=>by
     have:=(cU n F hf).2.2 hbp;omega,fun hc=> ?_⟩)
    have hl:=(cU n F hf).2.1.2 hc;have hbi:dV n (ay n F)=∅:=by simp[fm hf,hl]
    exact⟨(gJ (b0 n F) (c8 n hf)).2.1 hbi,hl.trans hbi.symm⟩
  · set r:=r'+1
    rw[gI _ (Icc 1 (n+1 - r)) (fun v F=>v∈ay n F/\∀ w∈ay n F,v<= w)
     (fun F hF=>let ⟨hI,h⟩:=mA (dz.1 hF).1 (dz.1 hF).2.1
      ⟨_,hI,h⟩)
     (fun _ _ _ _ _ _ ⟨a,ma⟩ ⟨b,mb⟩=>le_antisymm (ma _ b) (mb _ a)),
     show n+1-(r+1)=n-r by omega,kK (r+1) (n-r),jB,
     show n+1-r+1-1=n-r+1 by omega]
    exact sum_congr rfl fun a ha=>by
     have:=mem_range.1 ha
     rw[kQ (by omega) (by omega) (by omega),ih (by omega) (by omega)]
     congr 2<;>omega
lemma mK{n r:Nat}(hr:1<= r): (cH n r).card=if r<= n+1 then bw (r+1) (n+1-r) else 0:=by
 split_ifs with h
 · exact kR hr h
 · exact card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun F hF=>by
    have:=card_le_card (b0 n F);rw[(dz.1 hF).2.1,Nat.card_Icc] at this;omega)
lemma ov{n:Nat}(hn:1<= n){F:Finset (Nat × Nat)}(hF:F∈bb n): (0,n+1)∈F↔ay n F={n+1}:=
 ⟨fun hm=>let ⟨v,hv⟩:=c8 n hF
  eq_singleton_iff_unique_mem.2 ⟨show n+1∈ay n F by
   have:=mem_Icc.1 (b0 n F hv)
   exact(show v=n+1 by by_contra _;exact(mem_filter.1 hv).2 _ hm ⟨by omega,by omega⟩)▸hv,
   fun w hw=>by
    have:=mem_Icc.1 (b0 n F hw);by_contra _
    exact(mem_filter.1 hw).2 _ hm ⟨by omega,by omega⟩⟩,
  fun h=>by rw[jL hF h];simp[d8,cE,show 2<= n+1 by omega]⟩
lemma mM(n:Nat): ((bb n).filter fun F=>n+1∈ay n F/\F.card=n).card=catalan n:=by
 have eq1:∀ {F},F∈bb n->F.card=n->(n+1∈ay n F↔ay n F={n+1}):=
  fun{F} hf hc=>⟨fun m=>let ⟨v,hv⟩:=card_eq_one.1 ((gJ (b0 n F)
   (c8 n hf)).2.1 (by simp[fm hf,(cU n F hf).2.1.2 hc]))
   (mem_singleton.1 (hv▸m))▸hv,fun h=>h▸mem_singleton_self _⟩
 rw[filter_congr fun _ hf=>and_congr_left (eq1 hf),
  jM (mem_Icc.2 ⟨by omega,le_rfl⟩) (·.card=n) (·.card=n - 1) (·.card=0) fun hL hR=>by
   obtain⟨_,_,_,_,hcd,_⟩:=gK (mem_Icc.2 ⟨by omega,le_rfl⟩) hL hR
   have:=(cU _ _ hL).1;have:=(cU _ _ hR).1;split_ifs at hcd<;>omega,
  show n+1-2=n-1 by omega,h6 n,show n-(n+1)=0-1 by omega,
  h6 0,catalan_zero,mul_one]
lemma mN{n k:Nat}(hk:2<= k): ((bb n).filter fun F=>(F.card+k=n/\ba (bD n F) aK k)/\
  2<=(ay n F).card)=cH n (k+1):=ext fun F=>by
 simp only[cH,mem_filter];refine⟨fun⟨hf,⟨_,hga⟩,_⟩=> ?_,fun⟨hf,hcr,hbp⟩=> ?_⟩
 · have hs:dV n (ay n F)⊆bD n F:=by rw[fm hf];exact filter_subset _ _
   rw[<-union_sdiff_of_subset hs,iL disjoint_sdiff fun a ha b hb=>
    ou ha (cK (mem_sdiff.1 hb).1) fun w hw hc=>(mem_sdiff.1 hb).2
     (by rw[fm hf];exact mem_filter.2 ⟨(mem_sdiff.1 hb).1,w,hw,hc⟩)] at hga
   have hbp:=mD hf (hga.resolve_right fun h=>by have:=(gJ (b0 n F) (c8 n hf)).2.1 h.1;omega).1
   have:=(cU n F hf).2.2 hbp;exact⟨hf,by omega,hbp⟩
 · have:=(cU n F hf).2.2 hbp
   exact⟨hf,⟨by
    omega,by
    rw[hbp,(gJ (b0 n F) (c8 n hf)).1,hcr]
    exact oq hk⟩,by omega⟩
lemma mO{n v k:Nat}(hv:v∈Icc 1 (n+1)):
 ((bb n).filter fun F=>ay n F={v}/\F.card+k=n/\ba (bD n F) aK k).card=
  cW (aO (v-2)) aK (v-2) k*catalan (n+1-v)+
  catalan (v-1)*cW (aO (n-v)) aK (n-v) k:=by
 have:=mem_Icc.1 hv
 let AP (m:Nat) (G:Finset (Nat × Nat)):=G.card+k=m/\ba (bD m G) aK k
 have shI:∀ G,ba (G.image (bx v)) aK k↔ba G aK k:=fun _=>my _ (mE v).injOn fun _ _ _ _=>jH.symm
 have posM:∀ {m G},ba (bD m G) aK k->0< m:=fun{m _} ha=>by_contra fun _=>
  gH (by rwa[show m=0 by omega,bD,fB,kM] at ha)
 have sp:∀ {FL FR},ba (bD (v-2) FL∪(bD (n-v) FR).image (bx v)) aK k↔
  (bD (n-v) FR=∅/\ba (bD (v-2) FL) aK k)\/
  (bD (v - 2) FL=∅/\ba (bD (n - v) FR) aK k):=fun{_ _}=>by
  rw[iL (disjoint_right.2 (forall_mem_image.2 fun e _ m=>by
    have:=aJ.1 (cK m);simp only[bx] at*;omega))
   (fun a ha=>forall_mem_image.2 fun e he=>by
    have:=aJ.1 (cK ha);have:=aJ.1 (cK he)
    simp only[bx,aK,bV];omega),image_eq_empty,shI]
 change((bb n).filter fun F=>ay n F={v}/\AP n F).card=_
 rw[f7 _ fun F=>bD (n - v) (dH n v F)=∅,filter_filter,filter_filter,<-h6 (n+1-v),<-h6 (v-1),
  show n+1-v - 1=n-v by omega,show v-1 - 1=v-2 by omega]
 simp only[and_assoc];congr 1
 · exact jM hv (fun F=>AP n F/\bD (n - v) (dH n v F)=∅)
    (AP (v - 2)) (·.card=n - v) fun hL hR=>by
    obtain⟨_,_,_,hr,hcd,hlk⟩:=gK hv hL hR;simp only[AP,hr,hlk,hcd,sp,(cU _ _ hR).2.1]
    exact⟨fun⟨⟨hc,h⟩,hRc⟩=>
     have ha:=(h.resolve_right fun h=>gH (((cU _ _ hR).2.1.2 hRc)▸h.2)).2
     have:=posM ha;⟨⟨by split_ifs at hc<;>omega,ha⟩,hRc⟩,
     fun⟨⟨_,ha⟩,hRc⟩=>have:=posM ha;⟨⟨by split_ifs<;>omega,Or.inl ⟨hRc,ha⟩⟩,hRc⟩⟩
 · exact jM hv (fun F=>AP n F/\ ¬ bD (n - v) (dH n v F)=∅)
    (·.card=v - 2) (AP (n - v)) fun hL hR=>by
    obtain⟨_,_,_,hr,hcd,hlk⟩:=gK hv hL hR;simp only[AP,hr,hlk,hcd,sp,(cU _ _ hL).2.1]
    exact⟨fun⟨⟨hc,h⟩,hne⟩=>
     have ⟨hLc,ha⟩:=h.resolve_left fun h=>hne h.1
     have:=posM ha;⟨hLc,by split_ifs at hc<;>omega,ha⟩,
     fun⟨hLc,_,ha⟩=>have:=posM ha
      ⟨⟨by split_ifs<;>omega,Or.inr ⟨hLc,ha⟩⟩,fun e=>gH (e▸ha)⟩⟩
lemma kS{n k:Nat}(hk:2<= k): cW (aO n) aK n k=
  if k<= n then Nat.choose (2*(n-k)+k+2) (n-k) else 0:=by
 induction n using Nat.strongRecOn with
 | ind n ih=>
  split_ifs with hkn
  · set N:=n-k;unfold cW
    rw[f7 _ fun F=>2<=(ay n F).card,filter_filter,mN hk,
     kR (by omega) (by omega),show n+1-(k+1)=N by omega,
     gI _ (Icc 1 (n+1)) (fun v F=>ay n F={v}) (fun F hF=>by
       obtain⟨hA,_⟩:=mem_filter.1 hF;have:=card_pos.2 (c8 n (mem_filter.1 hA).1)
       obtain⟨v,hv⟩:=card_eq_one.1 (show (ay n F).card=1 by omega)
       exact⟨v,b0 n F (hv▸mem_singleton_self v),hv⟩)
      (fun _ _ _ _ _ _ a b=>singleton_injective (a.symm.trans b)),
     sum_congr rfl fun v hv=>show _=cW (aO (v - 2)) aK (v - 2) k*catalan (n+1 - v)+
      catalan (v-1)*cW (aO (n-v)) aK (n-v) k by
      rw[filter_filter,filter_filter,<-mO hv]
      exact congrArg card (filter_congr fun _ _=>
       ⟨fun⟨a,_,b⟩=>⟨b,a⟩,fun⟨b,a⟩=>⟨a,by simp[b],b⟩⟩),
     sum_add_distrib,<-ol k N]
    congr 1
    have s12:∑ v∈Icc 1 (n+1),cW (aO (v-2)) aK (v-2) k*catalan (n+1-v)=
     ∑ v∈Icc 1 (n+1),catalan (v-1)*cW (aO (n-v)) aK (n-v) k:=by
     rw[jC,jB];refine sum_congr rfl fun j hj=> ?_
     have:=mem_range.1 hj;rw[mul_comm]
     exact congrArg₂ (· * ·) (congrArg catalan (by omega))
      (congrArg (fun m=>cW (aO m) aK m k) (by omega))
    have s2:∑ v∈Icc 1 (n+1),catalan (v-1)*cW (aO (n-v)) aK (n-v) k=
     ∑ a∈range N,catalan a*Nat.choose (2*(N-1 - a)+k+2) (N-1 - a):=by
     rw[sum_congr rfl fun v hv=>by
      have:=mem_Icc.1 hv;rw[ih _ (by omega),mul_ite,mul_zero],
      iM 1 (n+1) _ _ 1 N fun _=>by omega,jB,show N+1 - 1=N by omega]
     exact sum_congr rfl fun a ha=>by have:=mem_range.1 ha;congr 2<;>omega
    rw[s12,s2,<-two_mul];split_ifs<;>[rfl;simp[show N=0 by omega]]
  · exact card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun _ h=>by
     have:=(mem_filter.1 h).2.1;omega)
end
section
open Finset
lemma mP{α β:Type*}[DecidableEq β]{U₁:Finset α}{R₁:α->α->Prop}
 {U₂:Finset β} {R₂:β->β->Prop} (f:α->β)
 (hf:∀ x∈U₁,f x∈U₂) (hi:Set.InjOn f ↑U₁) (hs:∀ y∈U₂,∃ x∈U₁,f x=y)
 (hR:∀ x∈U₁,∀ y∈U₁,R₁ x y↔R₂ (f x) (f y))
 (P:Finset α->Prop) [DecidablePred P] (Q:Finset β->Prop) [DecidablePred Q]
 (hPQ:∀ {F},F∈bm U₁ R₁->(P F↔Q (F.image f))):
 ((bm U₁ R₁).filter P).card=((bm U₂ R₂).filter Q).card:=by
 have pull:∀ {G},G∈bm U₂ R₂->
  U₁.filter (f · ∈G)∈bm U₁ R₁/\(U₁.filter (f · ∈G)).image f=G:=fun hG=>
  let ⟨u,r⟩:=aY.1 hG
  ⟨aY.2 ⟨filter_subset _ _,fun _ a _ b=>(hR _ (mem_filter.1 a).1 _ (mem_filter.1 b).1).2
   (r _ (mem_filter.1 a).2 _ (mem_filter.1 b).2)⟩,ext fun y=>by
    simp only[mem_image,mem_filter]
    exact⟨fun⟨_,⟨_,h⟩,e⟩=>e▸h,fun hy=>let ⟨x,hx,e⟩:=hs y (u hy);⟨x,⟨hx,e▸hy⟩,e⟩⟩⟩
 exact card_bij' (fun F _=>F.image f) (fun G _=>U₁.filter (f · ∈G))
  (fun F h=>let ⟨hF,p⟩:=mem_filter.1 h
   mem_filter.2 ⟨(jA f hf hi hs hR hF).1,(hPQ hF).1 p⟩)
  (fun _ h=>let ⟨hG,q⟩:=mem_filter.1 h;let ⟨hF,e⟩:=pull hG
   mem_filter.2 ⟨hF,(hPQ hF).2 (e.symm▸q)⟩)
  (fun F h=>let u:=(aY.1 (mem_filter.1 h).1).1;ext fun x=>by
   simp only[mem_filter,mem_image]
   exact⟨fun⟨hx,_,ha,e⟩=>hi (u ha) hx e▸ha,fun hx=>⟨u hx,x,hx,rfl⟩⟩)
  (fun _ h=>(pull (mem_filter.1 h).1).2)
def dk(n:Nat)(e:Nat × Nat):Nat × Nat:=(n+2-e.2,n+2-e.1)
lemma mQ(n:Nat): (∀ {F},F⊆aO n->(F.image (dk n)).image (dk n)=F/\
  ay n (F.image (dk n))=(ay n F).image (n+2 - ·))/\
 (∀ {r F},F∈cH n r->F.image (dk n)∈cH n r):=by
 have rm:∀ {e},e∈aO n->dk n e∈aO n/\dk n (dk n e)=e:=fun{e} he=>by
  have:=aJ.1 he;simp only[dk,aJ,Prod.ext_iff];omega
 have rb:∀ {F},F⊆aO n->ay n (F.image (dk n))=(ay n F).image (n+2 - ·):=fun hs=>ext fun u=>by
   simp only[ay,dk,mem_filter,mem_Icc,mem_image]
   exact⟨fun⟨_,nc⟩=>⟨n+2 - u,⟨by
    omega,fun e he _=>by
     have:=aJ.1 (hs he);exact nc _ ⟨e,he,rfl⟩ ⟨by omega,by omega⟩⟩,by omega⟩,
    fun⟨_,⟨_,nc⟩,_⟩=>⟨by
     omega,fun _ ⟨e,he,ex⟩ _=>by
     subst ex;have:=aJ.1 (hs he);exact nc e he ⟨by omega,by omega⟩⟩⟩
 refine⟨fun hs=>⟨ext fun e=>by
  simp only[mem_image];exact⟨fun⟨_,⟨a,ha,rfl⟩,ea⟩=>((rm (hs ha)).2.symm.trans ea)▸ha,
   fun he=>⟨_,⟨e,he,rfl⟩,(rm (hs he)).2⟩⟩,rb hs⟩,fun hF=> ?_⟩
 obtain⟨hf,hc,bp⟩:=dz.1 hF;have hs:=(aY.1 hf).1
 have rc:∀ {a b},a∈aO n->b∈aO n->(bV (dk n a) (dk n b)↔bV b a):=
  fun ha hb=>by have:=(aJ.1 ha).1;have:=(aJ.1 hb).1;simp only[bV,dk];omega
 obtain⟨rf,_,rlk,_⟩:=jA (R₂:=aK) (dk n) (fun _ h=>(rm h).1)
  (fun _ a _ b e=>by rw[<-(rm a).2,<-(rm b).2,e]) (fun y hy=>⟨_,(rm hy).1,(rm hy).2⟩)
  (fun _ ha _ hb=>by simp only[aK,rc ha hb,rc hb ha,and_comm]) hf
 refine dz.2 ⟨rf,by
  rw[rb hs,card_image_of_injOn fun _ a _ b _=>by
   have:=mem_Icc.1 (b0 _ _ a);have:=mem_Icc.1 (b0 _ _ b);omega,hc],
  (jG rf).2 ?_⟩
 unfold bD;rw[rlk];refine forall_mem_image.2 fun e he=> ?_
 obtain⟨w,hw,_⟩:=(jG hf).1 bp e he;have:=mem_Icc.1 (b0 _ _ hw);have:=aJ.1 (cK he)
 exact⟨n+2-w,rb hs▸mem_image_of_mem _ hw,by dsimp only[dk];omega⟩
lemma ow{n r:Nat}(hr:1<= r)(hn:1<= n):
 ((cH n (r+1)).filter (n+1∈ay n ·)).card=(cH (n-1) r).card:=by
 obtain⟨h1,h2⟩:=mQ n;have sP:∀ {F},F∈cH n (r+1)->F⊆aO n:=fun h=>(aY.1 (dz.1 h).1).1
 have st:∀ {a b F},n+2-a=b->F∈(cH n (r+1)).filter (a∈ay n ·)->
  F.image (dk n)∈(cH n (r+1)).filter (b∈ay n ·):=fun e h=>
  let ⟨p,m⟩:=mem_filter.1 h;mem_filter.2 ⟨h2 p,(h1 (sP p)).2▸e▸mem_image_of_mem _ m⟩
 rw[kO (·.image (dk n)) (fun _=>st (a:=n+1) (b:=1) (by omega))
  (fun _=>st (a:=1) (b:=n+1) (by omega))
  (fun _ h=>(h1 (sP (mem_filter.1 h).1)).1) (fun _ h=>(h1 (sP (mem_filter.1 h).1)).1),
  show ((cH n (r+1)).filter (1∈ay n ·))=
   (cH n (r+1)).filter fun F=>1∈ay n F/\∀ w∈ay n F,1<= w from
   filter_congr fun F _=>(and_iff_left_of_imp fun _ _ hw=>(mem_Icc.1 (b0 n F hw)).1).symm,
  kQ hr le_rfl hn,catalan_zero,one_mul]
lemma ox{α ι:Type*}[DecidableEq α][DecidableEq ι]{I:Finset ι}
 {B:ι->Finset α} {R:α->α->Prop} {k:Nat}
 (hdj:∀ i∈I,∀ j∈I,i≠j->Disjoint (B i) (B j))
 (hor:∀ i∈I,∀ j∈I,i≠j->∀ a∈B i,∀ b∈B j,R a b):
 ba (I.biUnion B) R k↔∃ i∈I,ba (B i) R k/\∀ j∈I,j≠i->B j=∅:=by
 induction I using Finset.induction_on with
 | empty=>simp[gH]
 | @insert a I hna ih=>
  have ne0:∀ j∈I,a≠j:=fun _ h e=>hna (e▸h)
  have m0:=mem_insert_self a I
  rw[biUnion_insert,iL (disjoint_right.2 fun _ h x=>let ⟨j,hj,y⟩:=mem_biUnion.1 h
    disjoint_left.1 (hdj _ m0 _ (mem_insert_of_mem hj) (ne0 j hj)) x y)
   (fun x hx y hy=>let ⟨j,hj,hy⟩:=mem_biUnion.1 hy
    hor _ m0 _ (mem_insert_of_mem hj) (ne0 j hj) x hx y hy),
   show I.biUnion B=∅↔∀ j∈I,B j=∅ by
    simp only[eq_empty_iff_forall_notMem,mem_biUnion]
    exact⟨fun h j hj x hx=>h x ⟨j,hj,hx⟩,fun h x ⟨j,hj,hx⟩=>h j hj x hx⟩,
   ih (fun _ i _ j=>hdj _ (mem_insert_of_mem i) _ (mem_insert_of_mem j))
    (fun _ i _ j=>hor _ (mem_insert_of_mem i) _ (mem_insert_of_mem j))]
  simp only[mem_insert,exists_eq_or_imp,forall_eq_or_imp,ne_eq,not_true_eq_false,
   IsEmpty.forall_iff,true_and]
  exact⟨fun h=>h.elim (fun⟨e,g⟩=>Or.inl ⟨g,fun j hj _=>e j hj⟩)
   fun⟨e,j,hj,g,r⟩=>Or.inr ⟨j,hj,g,fun _=>e,r⟩,
   fun h=>h.elim (fun⟨g,e⟩=>Or.inl ⟨fun j hj=>e j hj (ne0 j hj).symm,g⟩)
    fun⟨j,hj,g,e,r⟩=>Or.inr ⟨e (ne0 j hj),j,hj,g,r⟩⟩
lemma oy:ba (a3 3) (aI 3) 3:=by
 refine⟨by omega,fun T hTU ⟨x₀,hx₀⟩ hsep=>Subset.antisymm hTU ?_,by rw[kF (by omega)]⟩
 have st:∀ {x y},x∈T->y∈a3 3-> ¬ aI 3 x y->y∈T:=fun hx hy h=>
  by_contra fun n=>h (hsep _ hx _ hy n)
 let s (p:Fin 3) (c:Nat):Fin 3:=⟨(p.1+c) % 3,by omega⟩
 have md:∀ {i j},an.aQ i j∈a3 3-> ¬ aI 3 (.aQ i j) (.r0 (s i 1)):=fun{i j} h=>
  not_not.2 (by
   have h2:2<= ai 3 i j:=bB.1 h;have:=i.2;have:=j.2
   simp only[bt,bR,s] at h2 ⊢;split_ifs at h2 ⊢<;>omega)
 have n1:∀ p,s p 1≠p:=fun p e=>by have:=congrArg Fin.val e;dsimp[s] at this;omega
 have m0:∀ p,an.r0 p∈a3 3:=fun _=>bB.2 trivial
 have m1:∀ q,an.r1 q∈a3 3:=fun _=>bB.2 trivial
 obtain⟨p,hp⟩:∃ p,an.r0 p∈T:=match x₀,hx₀ with
  | .r0 p,h=>⟨p,h⟩ | .r1 q,h=>⟨_,st h (m0 _) (n1 q)⟩
  | .aQ _ _,h=>⟨_,st h (m0 _) (md (hTU h))⟩
 have r0:∀ q,an.r0 q∈T:=fun q=>if h:q=s p 1 then
  st (st hp (m1 (s p 2)) fun e=>by have:=congrArg Fin.val e;dsimp[s] at this;omega) (m0 q)
   fun e=>by have:=congrArg Fin.val (h.symm.trans e);dsimp[s] at this;omega
  else st (st hp (m1 (s p 1)) (n1 p).symm) (m0 q) h
 rintro(q | q | ⟨i,_⟩) y<;>[exact r0 q;exact st (r0 _) (m1 q) (n1 q);exact st (r0 _) y (md y)]
structure gL {α:Type*} [DecidableEq α] (U:Finset α) (R:α->α->Prop) (X A B:Finset α):Prop where
 sym:∀ a b,R a b->R b a
 xF:X∈bm U R
 dj:Disjoint A B
 or:∀ a∈A,∀ b∈B,R a b
 lk:bN U R X=A∪B
lemma gL.iN{α:Type*}[DecidableEq α]{U X A B F:Finset α}{R:α->α->Prop}
 (h:gL U R X A B) (hF:F∈bm U R) (hX:X⊆F):
 F=X∪(F∩A)∪(F∩B)/\F.card=X.card+(F∩A).card+(F∩B).card/\
  bN U R F=bN A R (F∩A)∪bN B R (F∩B):=by
 obtain⟨hU,hR⟩:=aY.1 hF;have nX:∀ z∈X,z∉A∪B:=fun z hz m=>(bC.1 (h.lk.symm▸m)).2.1 hz
 have feq:F=X∪(F∩A)∪(F∩B):=ext fun x=>
  ⟨fun xf=>if hx:x∈X then mem_union_left _ (mem_union_left _ hx) else
   (mem_union.1 (h.lk▸bC.2 ⟨hU xf,hx,fun z hz=>hR z (hX hz) x xf⟩)).elim
    (fun m=>mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨xf,m⟩)))
    (fun m=>mem_union_right _ (mem_inter.2 ⟨xf,m⟩)),
   fun m=>by
    rcases mem_union.1 m with m | m
    · exact(mem_union.1 m).elim (fun a=>hX a) fun a=>(mem_inter.1 a).1
    · exact(mem_inter.1 m).1⟩
 refine⟨feq,?_,ext fun y=> ?_⟩
 · conv_lhs=>rw[feq]
   rw[card_union_of_disjoint (disjoint_right.2 fun z hz m=>(mem_union.1 m).elim
    (fun a=>nX z a (mem_union_right _ (mem_inter.1 hz).2))
    fun a=>disjoint_left.1 h.dj (mem_inter.1 a).2 (mem_inter.1 hz).2),
    card_union_of_disjoint (disjoint_left.2 fun z hz m=>nX z hz (mem_union_left _ (mem_inter.1
     m).2))]
 · simp only[mem_union,bC,mem_inter]
   refine⟨fun⟨yv,ny,cy⟩=>(mem_union.1 (h.lk▸bC.2
    ⟨yv,fun m=>ny (hX m),fun z hz=>cy z (hX hz)⟩)).imp
     (fun m=>⟨m,fun a=>ny a.1,fun x a=>cy x a.1⟩)
     fun m=>⟨m,fun a=>ny a.1,fun x a=>cy x a.1⟩,fun hy=> ?_⟩
   obtain⟨yv,_,cX⟩:=bC.1 (h.lk.symm▸
    hy.elim (fun a=>mem_union_left _ a.1) fun a=>mem_union_right _ a.1)
   refine⟨yv,fun m=>hy.elim (fun a=>a.2.1 ⟨m,a.1⟩) fun a=>a.2.1 ⟨m,a.1⟩,fun x xf=> ?_⟩
   rw[feq] at xf;simp only[mem_union,mem_inter] at xf;rcases xf with (hx | hx) | hx
   · exact cX x hx
   · exact hy.elim (fun a=>a.2.2 x hx) fun a=>h.or x hx.2 y a.1
   · exact hy.elim (fun a=>h.sym _ _ (h.or y a.1 x hx.2)) fun a=>a.2.2 x hx
lemma gL.iO{α:Type*}[DecidableEq α]{U X A B S H:Finset α}{R:α->α->Prop}
 (h:gL U R X A B) (hS:S∈bm A R) (hH:H∈bm B R):
 let F:=X∪S∪H
 F∈bm U R/\F∩A=S/\F∩B=H/\F.card=X.card+S.card+H.card/\bN U R F=bN A R S∪bN B R H:=by
 obtain⟨sX,rX⟩:=aY.1 h.xF;obtain⟨s1,r1⟩:=aY.1 hS;obtain⟨s2,r2⟩:=aY.1 hH
 have xL:∀ {y},y∈A∪B->y∈U/\y∉X/\∀ z∈X,R z y:=fun m=>bC.1 (h.lk.symm▸m)
 have m:∀ {x:α},x∈X∪S∪H->x∈X\/x∈S\/x∈H:=fun h=>by simp only[mem_union] at h;tauto
 have hf:X∪S∪H∈bm U R:=aY.2 ⟨fun _ h=>(m h).elim (fun a=>sX a) fun h=>
   h.elim (fun a=>(xL (mem_union_left _ (s1 a))).1) fun a=>(xL (mem_union_right _ (s2 a))).1,
   fun a ha b hb=>by
    rcases m ha with ha | ha | ha<;>rcases m hb with hb | hb | hb
    · exact rX a ha b hb
    · exact(xL (mem_union_left _ (s1 hb))).2.2 a ha
    · exact(xL (mem_union_right _ (s2 hb))).2.2 a ha
    · exact h.sym _ _ ((xL (mem_union_left _ (s1 ha))).2.2 b hb)
    · exact r1 a ha b hb
    · exact h.or a (s1 ha) b (s2 hb)
    · exact h.sym _ _ ((xL (mem_union_right _ (s2 ha))).2.2 b hb)
    · exact h.sym _ _ (h.or b (s1 hb) a (s2 ha))
    · exact r2 a ha b hb⟩
 have i1:(X∪S∪H)∩A=S:=ext fun _=>⟨fun q=>let ⟨k,u⟩:=mem_inter.1 q
  (m k).elim (fun a=>((xL (mem_union_left _ u)).2.1 a).elim) fun k=>
   k.elim id fun a=>(disjoint_left.1 h.dj u (s2 a)).elim,
  fun a=>mem_inter.2 ⟨mem_union_left _ (mem_union_right _ a),s1 a⟩⟩
 have i2:(X∪S∪H)∩B=H:=ext fun _=>⟨fun q=>let ⟨k,u⟩:=mem_inter.1 q
  (m k).elim (fun a=>((xL (mem_union_right _ u)).2.1 a).elim) fun k=>
   k.elim (fun a=>(disjoint_left.1 h.dj (s1 a) u).elim) id,
  fun a=>mem_inter.2 ⟨mem_union_right _ a,s2 a⟩⟩
 obtain⟨_,fc,fl⟩:=h.iN hf (subset_union_left.trans subset_union_left)
 exact⟨hf,i1,i2,by rwa[i1,i2] at fc,by rwa[i1,i2] at fl⟩
lemma gL.card_bij{α:Type*}[DecidableEq α]{U X A B:Finset α}{R:α->α->Prop}
 (h:gL U R X A B) (P Q₁ Q₂:Finset α->Prop)
 [DecidablePred P] [DecidablePred Q₁] [DecidablePred Q₂]
 (hto:∀ {F},F∈bm U R->X⊆F->P F->Q₁ (F∩A)/\Q₂ (F∩B))
 (hfr:∀ {S H},S∈bm A R->Q₁ S->H∈bm B R->Q₂ H->P (X∪S∪H)):
 ((bm U R).filter fun F=>X⊆F/\P F).card=
  ((bm A R).filter Q₁).card*((bm B R).filter Q₂).card:=by
 rw[<-card_product]
 exact card_bij' (fun F _=>(F∩A,F∩B)) (fun p _=>X∪p.1∪p.2)
  (fun F m=>let ⟨hf,hx,hp⟩:=mem_filter.1 m;let ⟨q1,q2⟩:=hto hf hx hp
   mem_product.2 ⟨mem_filter.2 ⟨iK hf,q1⟩,mem_filter.2 ⟨iK hf,q2⟩⟩)
  (fun p m=>let ⟨m1,m2⟩:=mem_product.1 m
   let ⟨s,q1⟩:=mem_filter.1 m1;let ⟨t,q2⟩:=mem_filter.1 m2
   mem_filter.2 ⟨(h.iO s t).1,subset_union_left.trans subset_union_left,hfr s q1 t q2⟩)
  (fun _ m=>(h.iN (mem_filter.1 m).1 (mem_filter.1 m).2.1).1.symm)
  (fun _ m=>let ⟨m1,m2⟩:=mem_product.1 m
   let g:=h.iO (mem_filter.1 m1).1 (mem_filter.1 m2).1;Prod.ext g.2.1 g.2.2.1)
abbrev cL(d:Nat):Finset (Finset (an d)):=bm (a3 d) (aI d)
abbrev dW(d:Nat)(F:Finset (an d)):Finset (an d):=bN (a3 d) (aI d) F
def aE{d:Nat}(p:Fin d)(u:Nat):Fin d:=⟨(p.1+u) % d,Nat.mod_lt _ p.pos⟩
lemma jN{d:Nat}(p:Fin d):aE p d=p:=Fin.ext (by simp[aE,Nat.mod_eq_of_lt p.2])
lemma iP{d:Nat}(p:Fin d)(a b:Nat):aE (aE p a) b=aE p (a+b):=Fin.ext (by simp[aE,add_assoc])
lemma h7{d:Nat}(a b c:Fin d): ai d a c=if ai d a b+ai d b c< d then ai d a b+ai d b c
  else ai d a b+ai d b c-d:=by
 have:=bR a b;have:=bR b c;have:=bR a c
 have:=a.2;have:=b.2;have:=c.2;split_ifs at* <;>omega
lemma iQ{d:Nat}(a b:Fin d):ai d b a=if a=b then 0 else d-ai d a b:=by
 by_cases h:a=b;· subst h;simp[cr]
 have:=Fin.val_ne_of_ne h;rw[if_neg h,bR,bR];have:=a.2;have:=b.2;split_ifs<;>omega
lemma f8{d:Nat}{a b:Fin d}:0< ai d a b↔a≠b:=Nat.pos_iff_ne_zero.trans (not_congr (iG a b))
lemma dX{d:Nat}(p a b:Fin d): ai d a b=if ai d p a<= ai d p b then ai d p b-ai d p a
  else d+ai d p b-ai d p a:=by
 have:=bR p a;have:=bR p b;have:=bR a b
 have:=p.2;have:=a.2;have:=b.2;split_ifs at* <;>omega
lemma b9{d:Nat}(p:Fin d){u:Nat}(hu:u< d):ai d p (aE p u)=u:=by
 have:=p.2
 have hm:(aE p u).1=if p.1+u< d then p.1+u else p.1+u-d:=by
  dsimp[aE];split_ifs
  · exact Nat.mod_eq_of_lt ‹_›
  · conv_lhs=>rw[show p.1+u=p.1+u-d+d by omega]
    rw[Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
 rw[bR];split_ifs at hm ⊢<;>omega
lemma iR{d:Nat}(p:Fin d){a b:Nat}(hab:a<= b)(hlt:b-a< d): ai d (aE p a) (aE p b)=b-a:=by
 simpa[iP,Nat.add_sub_of_le hab] using b9 (aE p a) hlt
lemma kT{d:Nat}(p:Fin d){a b:Nat}(hab:a< b)(hlt:b-a< d): ai d (aE p b) (aE p a)=d-(b-a):=by
 have h:=iR p hab.le hlt;rw[iQ,if_neg fun e=>by rw[(iG _ _).2 e] at h;omega,h]
lemma mS{d:Nat}(p:Fin d){u v:Nat}(hu:u< d)(hv:v< d) (h:aE p u=aE p v):u=v:=by
 rw[<-b9 p hu,h,b9 p hv]
lemma e4{d:Nat}(p q:Fin d):aE p (ai d p q)=q:=by
 apply Fin.ext;simp only[aE,bR];have:=p.2;have:=q.2;split_ifs
 · rw[Nat.add_sub_of_le ‹_›,Nat.mod_eq_of_lt q.2]
 · rw[show p.1+(q.1+d-p.1)=q.1+d by omega,Nat.add_mod_right,Nat.mod_eq_of_lt q.2]
lemma kU{d s:Nat}(q:Fin d)(hs:s< d):ai d (aE q (d-s)) q=s:=by
 have h:=b9 (aE q (d-s)) hs;rwa[iP,Nat.sub_add_cancel hs.le,jN] at h
lemma mT{d:Nat}(p q:Fin d):aE q (d-ai d p q)=p:=by
 have:=b7 p.pos p q;nth_rw 1 [<-e4 p q]
 rw[iP,Nat.add_sub_of_le this.le,jN]
def bX{d:Nat}(p:Fin d)(e:Nat × Nat):an d:= .aQ (aE p e.1) (aE p e.2)
def gM{d:Nat}(p:Fin d)(g:Nat):Finset (an d):=(aO (g-2)).image (bX p)
def gN{d:Nat}(p:Fin d)(g:Nat)(F:Finset (an d)):Finset (Nat × Nat):=
 (aO (g-2)).filter (bX p · ∈F)
lemma e5{d g:Nat}(_:3<= d)(hgd:g<= d)(p:Fin d){e:Nat × Nat} (he:e∈aO (g-2)):
 2<= g/\e.2<= g/\e.1+2<= e.2/\e.2-e.1< d/\ai d (aE p e.1) (aE p e.2)=e.2-e.1:=by
 have:=aJ.1 he
 have:2<= g:=by_contra fun _=>by simp[show g - 2=0 by omega,fB] at he
 exact⟨‹_›,by omega,by omega,by omega,iR p (by omega) (by omega)⟩
lemma jO{d g:Nat}(hd:3<= d)(hgd:g<= d)(p:Fin d){e:Nat × Nat} (he:e∈aO (g-2)):bX p e∈a3 d:=by
 obtain⟨_,_,_,_,dm⟩:=e5 hd hgd p he;exact bB.2 (by change 2<= ai d _ _;omega)
lemma iS{d g:Nat}(hd:3<= d)(hgd:g<= d)(p:Fin d){a b:Nat × Nat}
 (h1:a∈aO (g-2)) (h2:b∈aO (g-2)) (he:bX p a=bX p b):a=b:=by
 obtain⟨_,_,_,_,d1⟩:=e5 hd hgd p h1;obtain⟨_,_,_,_,d2⟩:=e5 hd hgd p h2
 injection he with ei ej;have ea:=mS p (by omega) (by omega) ei
 rw[ei,ej,d2] at d1;exact Prod.ext ea (by omega)
lemma f9{d g:Nat}(hd:3<= d)(hgd:g<= d)(p:Fin d){e:Nat × Nat} (he:e∈aO (g-2)) (q:Fin d):
 bt d (aE p e.1) (aE p e.2) q↔e.1< ai d p q/\ai d p q< e.2:=by
 obtain⟨_,_,_,_,dm⟩:=e5 hd hgd p he;have:=b7 p.pos p q
 conv_lhs=>rw[<-e4 p q];simp only[bt,dm]
 by_cases h:e.1<= ai d p q
 · rw[iR p h (by omega)];omega
 · rw[kT p (by omega) (by omega)];omega
lemma iT{d g:Nat}(hd:3<= d)(hgd:g<= d)(p:Fin d){a b:Nat × Nat} (h1:a∈aO (g-2)) (h2:b∈aO (g-2)):
 aK a b↔aI d (bX p a) (bX p b):=by
 suffices s:∀ {x y},x∈aO (g-2)->y∈aO (g-2)->x.1<= y.1->(aK x y↔aI d (bX p x) (bX p y)) from
  if h:a.1<= b.1 then s h1 h2 h else jD.trans ((s h2 h1 (by omega)).trans h4)
 intro x y hx hy hl;obtain⟨_,_,_,_,d1⟩:=e5 hd hgd p hx;obtain⟨_,_,_,_,d2⟩:=e5 hd hgd p hy
 simp only[bX,aI,dU,eY,d1,d2,iR p hl (by omega)]
 refine⟨fun h=> ?_,fun _=>by_contra fun h=> ?_⟩
 · rcases(show x.2<= y.1\/y.2<= x.2\/x.1=y.1/\x.2<= y.2 by
    simp only[aK,bV] at h;omega) with c | _ | c
   · exact Or.inr (Or.inr (by rw[iR p c (by omega)];omega))
   · exact Or.inr (Or.inl (by omega))
   · exact Or.inl (by rw[c.1,cr];omega)
 · obtain⟨c1,c2,_⟩:x.1< y.1/\y.1< x.2/\x.2< y.2:=by simp only[aK,bV] at h;omega
   have:=kT p c1 (by omega);have:=kT p c2 (by omega);omega
lemma mV{d g:Nat}(hd:3<= d)(hgd:g<= d)(p:Fin d){U F:Finset (an d)}
 (hF:F∈bm U (aI d)):gN p g F∈bb (g-2):=
 aY.2 ⟨filter_subset _ _,fun _ a _ b=>
  (iT hd hgd p (mem_filter.1 a).1 (mem_filter.1 b).1).2
   ((aY.1 hF).2 _ (mem_filter.1 a).2 _ (mem_filter.1 b).2)⟩
lemma mW{d:Nat}(hd:3<= d)(p i j:Fin d){e:Nat × Nat} (hij:an.aQ i j∈a3 d) (he:e∈aO (d-2))
 (ni: ¬ (e.1< ai d p i/\ai d p i< e.2)) (nj: ¬ (e.1< ai d p j/\ai d p j< e.2)):
 aI d (.aQ i j) (bX p e):=by
 obtain⟨_,_,_,_,dm⟩:=e5 hd le_rfl p he;have:2<= ai d i j:=bB.1 hij
 have:=b7 p.pos i j;have:=b7 p.pos p i;have:=b7 p.pos p j
 have ht:=h7 p i j;have di:=b9 p (u:=e.1) (by omega)
 have d1:=dX p i (aE p e.1);have d2:=dX p j (aE p e.1);rw[di] at d1 d2
 change _\/ai d i _+ai d _ _<= ai d i j\/ai d i j+ai d j _+ai d _ _<= d
 rw[dm];split_ifs at d1 d2 ht<;>omega
lemma oz{d:Nat}(hd:3<= d)(p i j:Fin d){e:Nat × Nat} (he:e∈aO (d-2)) (hcov:bt d i j p)
 (hce:(e.1< ai d p i/\ai d p i< e.2)\/(e.1< ai d p j/\ai d p j< e.2)):
 ¬ aI d (bX p e) (.aQ i j):=by
 obtain⟨_,_,_,_,dm⟩:=e5 hd le_rfl p he;have:=b7 p.pos i j;have:=b7 p.pos p i;have:=b7 p.pos p j
 have ne:p≠i:=fun h=>by subst h;exact hcov.1.ne (cr p).symm
 rw[bt,iQ p i,if_neg ne] at hcov;have ht:=h7 p i j;have di:=b9 p (u:=e.1) (by omega)
 have dj:ai d p (aE p e.2)=if e.2=d then 0 else e.2:=by
  split_ifs with h<;>[rw[h,jN,cr];exact b9 p (by omega)]
 have d1:=dX p i (aE p e.1);have d2:=dX p (aE p e.1) i
 have d3:=dX p (aE p e.2) i;rw[di] at d1 d2;rw[dj] at d3
 change ¬ (ai d i _+ai d _ _<= ai d i j\/ai d _ i+ai d i j<= ai d _ _\/
  ai d _ _+ai d _ i+ai d i j<= d)
 rw[dm];split_ifs at ht d1 d2 d3<;>omega
lemma mX{d g:Nat}(hd:3<= d)(hgd:g<= d)(p:Fin d){x:an d} (hx:x∈a3 d):x∈gM p g↔
  ∃ i j,x= .aQ i j/\ai d p i+ai d i j<= g/\ ¬ (i=p/\ai d i j=g):=by
 refine⟨fun hm=> ?_,fun⟨i,j,hx',hle,hne⟩=> ?_⟩
 · obtain⟨e,he,rfl⟩:=mem_image.1 hm;obtain⟨_,_,_,_,dm⟩:=e5 hd hgd p he
   have da:=b9 p (u:=e.1) (by omega)
   exact⟨_,_,rfl,by
    omega,fun⟨ep,_⟩=>(aJ.1 he).2.2
    ⟨by rw[ep,cr] at da;exact da.symm,by omega⟩⟩
 · subst hx';have:2<= ai d i j:=bB.1 hx
   exact mem_image.2 ⟨(ai d p i,ai d p i+ai d i j),aJ.2 ⟨by omega,by
    omega,
    fun⟨ea,_⟩=>hne ⟨((iG p i).1 ea).symm,by omega⟩⟩,
    by simp[bX,<-iP,e4]⟩
lemma kV{d:Nat}(hd:3<= d)(p:Fin d){x:an d}(hx:x∈a3 d):
 x∈gM p d↔∃ i j,x= .aQ i j/\ ¬ bt d i j p:=by
 rw[mX hd le_rfl p hx]
 refine⟨fun⟨i,j,e,h,_⟩=>⟨i,j,e,fun o=> ?_⟩,fun⟨i,j,e,h⟩=>
  ⟨i,j,e,?_,fun⟨_,eg⟩=>(b7 p.pos i j).ne eg⟩⟩<;>
 · have ds:=iQ p i;have:=b7 p.pos i j;simp only[bt] at*
   split_ifs at ds with ep
   · subst ep;simp at*;try omega
   · have:=f8.2 (Ne.symm ep);omega
def bH{d:Nat}(p:Fin d)(g:Nat):an d:=if g=d then .r1 p else .aQ p (aE p g)
lemma kW{d g:Nat}(hd:3<= d)(hg2:2<= g)(hgd:g<= d)(p:Fin d): bH p g∈a3 d/\bH p g∉gM p g/\
  (∀ u,1<= u->u< g-> ¬ aI d (bH p g) (.r0 (aE p u)))/\
  (∀ e∈aO (g-2),aI d (bH p g) (bX p e)):=by
 refine⟨?_,fun m=> ?_,fun u _ _=> ?_,fun e he=> ?_⟩
 · unfold bH;split_ifs<;>refine bB.2 ?_
   · trivial
   · change 2<= ai d _ _;rwa[b9 p (by omega)]
 · obtain⟨e,he,eh⟩:=mem_image.1 m;unfold bH at eh;split_ifs at eh;· cases eh
   obtain⟨_,_,_,_,dm⟩:=e5 hd hgd p he;injection eh with a b
   have ea:=b9 p (u:=e.1) (by omega);rw[a,cr] at ea
   rw[a,b,b9 p (by omega)] at dm;exact(aJ.1 he).2.2 ⟨ea.symm,by omega⟩
 · have du:=b9 p (u:=u) (by omega);unfold bH;split_ifs
   · exact fun e=>by rw[e,cr] at du;omega
   · exact not_not.2 (by rw[bt,du,b9 p (by omega)];omega)
 · obtain⟨_,_,_,_,dm⟩:=e5 hd hgd p he;unfold bH;split_ifs with h
   · subst h;change ¬ bt g _ _ p;rw[f9 hd le_rfl p he p,cr];omega
   · exact Or.inr (Or.inl (by
      change ai d p _+ai d _ _<= ai d p _
      rw[b9 p (by omega),dm,b9 p (by omega)];omega))
def fD(d:Nat)(M:Finset (Fin d)):Finset (an d):=M.image an.r0∪M.image an.r1∪
  (a3 d).filter fun x=>∃ i∈M,∃ j∈M,x= .aQ i j/\∃ q∈M,bt d i j q
lemma mY{n:Nat}{a b c d:Fin n}(h1:a≠b)(h2:c≠d):
 dU n a b c d↔(a=c\/bt n c d a)/\(b=d\/bt n c d b)/\(a=c\/b=d\/bt n c b a):=by
 have:=Fin.val_ne_of_ne h1;have:=Fin.val_ne_of_ne h2
 have:=a.2;have:=b.2;have:=c.2;have:=d.2
 simp only[dU,bt,bR,Fin.ext_iff];split_ifs<;>omega
lemma mZ{d:Nat}{M:Finset (Fin d)}(hM:2<= M.card): ba (fD d M) (aI d) M.card↔M.card=3:=by
 set m:=M.card
 have djs:∀ {n} {a b c e:Fin n},a≠b->(eY n a b c e↔dU n c e b a):=fun{n a b _ _} h=>by
  have:=iQ a b;rw[if_neg h] at this;have:=b7 a.pos a b;simp only[eY,dU];omega
 by_cases hm2:m=2
 · refine iff_of_false (fun h=> ?_) (by omega)
   have hc:=h.2.2
   rw[fD,show ((a3 d).filter fun x=>
    ∃ i∈M,∃ j∈M,x= .aQ i j/\∃ q∈M,bt d i j q)=∅ from
    eq_empty_iff_forall_notMem.2 fun _ hx=>by
     obtain⟨_,i,hi,j,hj,rfl,q,hq,o⟩:=mem_filter.1 hx
     have hle:=card_le_card (show ({i,j,q}:Finset _)⊆M by simp[insert_subset_iff,hi,hj,hq])
     have no:∀ a,¬ bt d a a q/\ ¬ bt d i a a/\ ¬ bt d a j a:=fun _=>by simp[bt,cr]
     rw[card_insert_of_notMem (by
      simp only[mem_insert,mem_singleton,not_or];exact
       ⟨fun e=>(no i).1 (by rwa[<-e] at o),fun e=>(no i).2.2 (by rwa[<-e] at o)⟩),
      card_pair fun e=>(no j).2.1 (by rwa[<-e] at o)] at hle;omega,
    union_empty,card_union_of_disjoint (disjoint_left.2 (by simp)),
    card_image_of_injective _ fun _ _=>an.r0.inj,
    card_image_of_injective _ fun _ _=>an.r1.inj,hm2] at hc;omega
 · have hm3:3<= m:=by omega
   let iso:Fin m≃o M:=M.orderIsoOfFin rfl
   have eqI:∀ {u v:Fin m},(iso u).1=(iso v).1↔u=v:=
    ⟨fun h=>iso.injective (Subtype.ext h),fun h=>congrArg Subtype.val (congrArg iso h)⟩
   have hio:∀ a b c:Fin m,bt d (iso a).1 (iso b).1 (iso c).1↔bt m a b c:=fun a b c=>by
    have ord:∀ {n} (i j p:Fin n),bt n i j p↔
     (i.1< p.1/\p.1< j.1)\/(j.1< i.1/\p.1< j.1)\/(j.1< i.1/\i.1< p.1):=fun i j p=>by
     simp only[bt,bR];have:=i.2;have:=j.2;have:=p.2;split_ifs<;>omega
    simp only[ord,show ∀ u v:Fin m,(iso u).1.1<(iso v).1.1↔u.1< v.1 from fun _ _=>iso.lt_iff_lt]
   have hsub:∀ {a b c e:Fin m},a≠b->c≠e->
    (dU m a b c e↔dU d (iso a).1 (iso b).1 (iso c).1 (iso e).1):=fun h1 h2=>by
    rw[mY h1 h2,mY (mt eqI.1 h1) (mt eqI.1 h2)];simp only[eqI,hio]
   let fn:an m->an d
    | .r0 a=> .r0 (iso a).1 | .r1 a=> .r1 (iso a).1 | .aQ a b=> .aQ (iso a).1 (iso b).1
   rw[<-kN (R₁:=aI m) fn (by
     rintro(a | a | ⟨a,b⟩) hx
     · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (iso a).2))
     · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (iso a).2))
     · have:2<= ai m a b:=bB.1 hx
       have:=b9 a (u:=1) (by omega)
       have o:=(hio a b (aE a 1)).2 ⟨by omega,by omega⟩
       exact mem_union_right _ (mem_filter.2
        ⟨bB.2 (by change 2<= ai d _ _;simp only[bt] at o;omega),
         _,(iso a).2,_,(iso b).2,rfl,_,(iso _).2,o⟩))
    (by
     rintro(a | a | ⟨a,b⟩) _ (c | c | ⟨c,e⟩) _ h<;>
     simp only[fn,an.r0.injEq,an.r1.injEq,an.aQ.injEq,eqI,reduceCtorEq] at h<;>simp[h])
    (fun y hy=>by
     simp only[fD,mem_union,mem_image,mem_filter] at hy
     rcases hy with (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩) | ⟨_,i,hi,j,hj,rfl,q,hq,o⟩
     · exact⟨.r0 (iso.symm ⟨q,hq⟩),bB.2 trivial,by simp[fn]⟩
     · exact⟨.r1 (iso.symm ⟨q,hq⟩),bB.2 trivial,by simp[fn]⟩
     · have o':bt m (iso.symm ⟨i,hi⟩) (iso.symm ⟨j,hj⟩) (iso.symm ⟨q,hq⟩):=by
        rw[<-hio];simpa using o
       exact⟨.aQ (iso.symm ⟨i,hi⟩) (iso.symm ⟨j,hj⟩),
        bB.2 (by change 2<= ai m _ _;simp only[bt] at o';omega),by simp[fn]⟩)
    (fun x h1 y h2=>by
     cases x<;>cases y<;>try (simp[fn,aI,eqI,hio];done)
     rename_i a b c e
     have n1:a≠b:=fun h=>by cases h;exact(bB.1 h1).not_gt (by change ai m _ _<2;simp[cr])
     have n2:c≠e:=fun h=>by cases h;exact(bB.1 h2).not_gt (by change ai m _ _<2;simp[cr])
     simp only[fn,aI,djs n1,djs (mt eqI.1 n1),hsub n1 n2,hsub n2 n1,hsub n2 n1.symm])]
   refine⟨fun h=> ?_,fun h=>h▸oy⟩
   have hc:=h.2.2;rw[kF hm3] at hc;have:=Nat.div_mul_le_self (m*(m+3)) 2;nlinarith
def b3{d:Nat}(p:Fin d)(g:Nat):Finset (an d):=
 ((Icc 1 (g - 1)).image fun u=>an.r0 (aE p u))∪((if 2<= g then {bH p g} else ∅)∪gM p g)
abbrev dl{d:Nat}(p:Fin d)(g:Nat):Finset (Finset (an d)):=bm (b3 p g) (aI d)
abbrev cM{d:Nat}(p:Fin d)(g:Nat)(H:Finset (an d)):Finset (an d):=bN (b3 p g) (aI d) H
def cx{d:Nat}(p:Fin d)(g:Nat)(S:Finset (an d)):Prop:= ∀ t,1<= t->t< g->an.r0 (aE p t)∉S
lemma m4{d:Nat}(p:Fin d):b3 p 1=∅:=by simp[b3,gM,fB]
lemma iU{d g:Nat}(hg:2<= g)(p:Fin d){x:an d}: x∈b3 p g↔(∃ u∈Icc 1 (g-1),an.r0 (aE p u)=x)\/
  x=bH p g\/∃ e∈aO (g-2),bX p e=x:=by
 simp only[b3,gM,if_pos hg,mem_union,mem_image,mem_singleton]
lemma kX{d g:Nat}(hd:3<= d)(hgd:g<= d)(p:Fin d): b3 p g⊆a3 d:=fun x hx=>by
 by_cases h2:2<= g
 · rcases(iU h2 p).1 hx with ⟨_,_,rfl⟩ | rfl | ⟨_,he,rfl⟩
   · exact bB.2 trivial
   · exact(kW hd h2 hgd p).1
   · exact jO hd hgd p he
 · simp[b3,h2,gM,show g-1=0 by omega,show g-2=0 by omega,fB] at hx
lemma fo{d g:Nat}(hd:3<= d)(hgd:g<= d-1)(p:Fin d){x:an d} (hx:x∈a3 d):x∈b3 p g↔
  (∃ r,x= .r0 r/\1<= ai d p r/\ai d p r< g)\/
  (∃ i j,x= .aQ i j/\ai d p i+ai d i j<= g):=by
 have ne:g≠d:=by omega
 rw[b3,mem_union,mem_union,mX hd (by omega) p hx]
 refine or_congr ?_ ⟨?_,?_⟩
 · simp only[mem_image,mem_Icc]
   exact⟨fun⟨u,_,e⟩=>⟨_,e.symm,by rw[b9 p (by omega)];omega⟩,
    fun⟨r,e,r1,_⟩=>⟨ai d p r,⟨r1,by omega⟩,by rw[e4,e]⟩⟩
 · rintro(h | ⟨i,j,rfl,hle,_⟩)
   · split_ifs at h<;>[rw[mem_singleton.1 h,bH,if_neg ne];simp at h]
     exact⟨_,_,rfl,by rw[cr,zero_add,b9 p (by omega)]⟩
   · exact⟨i,j,rfl,hle⟩
 · rintro⟨i,j,rfl,hle⟩
   by_cases he:i=p/\ai d i j=g
   · have h2:2<= ai d i j:=bB.1 hx;rcases he with ⟨rfl,rfl⟩
     exact Or.inl (by rw[if_pos h2,mem_singleton,bH,if_neg ne,e4])
   · exact Or.inr ⟨i,j,rfl,hle,he⟩
lemma kY{d:Nat}(hd:3<= d)(p:Fin d):dW d {an.r0 p}=b3 p d:=ext fun y=>by
 rw[bC,iU (by omega)]
 simp only[mem_singleton,forall_eq,bH,↓reduceIte,mem_Icc]
 refine⟨fun⟨yv,ny,cy⟩=>match y,yv,ny,cy with
  | .r0 q,_,ny,_=>let:=f8.2 fun e=>ny (congrArg an.r0 e.symm)
   let:=b7 p.pos p q;Or.inl ⟨_,⟨by omega,by omega⟩,congrArg an.r0 (e4 p q)⟩
  | .r1 _,_,_,cy=>Or.inr (Or.inl (congrArg an.r1 cy.symm))
  | .aQ i j,yv,_,cy=>Or.inr (Or.inr (mem_image.1 ((kV hd p yv).2 ⟨i,j,rfl,cy⟩))),?_⟩
 rintro(⟨u,_,rfl⟩ | rfl | ⟨e,he,rfl⟩)
 · exact⟨bB.2 trivial,fun e=>by
    have:=b9 p (u:=u) (by omega);rw[an.r0.inj e,cr] at this;omega,trivial⟩
 · exact⟨bB.2 trivial,by simp,rfl⟩
 · exact⟨jO hd le_rfl p he,by
    simp[bX],by
    change ¬ bt d _ _ _;rw[f9 hd le_rfl p he,cr];omega⟩
lemma iV{d g:Nat}(hd:3<= d)(hg1:1<= g)(hgd:g<= d-1)(p:Fin d): gL (a3 d) (aI d) {.r0 p,.r0 (aE p g)}
  (b3 p g) (b3 (aE p g) (d-g)):=by
 set p':=aE p g;have dg:ai d p p'=g:=b9 p (by omega)
 have hgd':d-g<= d-1:=by omega
 have dp':∀ q,ai d p' q=if g<= ai d p q then ai d p q-g else d+ai d p q-g:=
  fun q=>by rw[dX p p' q,dg]
 have s1:b3 p g⊆a3 d:=kX hd (by omega) p
 have s2:b3 p' (d-g)⊆a3 d:=kX hd (by omega) p'
 refine⟨fun _ _=>h4.1,aY.2 ⟨by simp[insert_subset_iff,bB],by simp[aI]⟩,
  disjoint_left.2 fun y h1 h2=> ?_,fun a ha b hb=> ?_,ext fun y=> ?_⟩
 · rcases(fo hd hgd p (s1 h1)).1 h1 with ⟨r,rfl,_⟩ | ⟨i,j,rfl,_⟩<;>
    rcases(fo hd hgd' p' (s1 h1)).1 h2 with ⟨_,e,_⟩ | ⟨_,_,e,_⟩<;>cases e
   · have:=dp' r;split_ifs at this<;>omega
   · have:2<= ai d i j:=bB.1 (s1 h1);have:=dp' i;split_ifs at this<;>omega
 · rcases(fo hd hgd p (s1 ha)).1 ha with ⟨r,rfl,_⟩ | ⟨i,j,rfl,_⟩<;>
    rcases(fo hd hgd' p' (s2 hb)).1 hb with ⟨r',rfl,_⟩ | ⟨i',j',rfl,_⟩
   · trivial
   · change ¬ bt d i' j' r;have:=dX p i' r;have:=dp' i'
     have:=b7 p.pos p i';simp only[bt];split_ifs at* <;>omega
   · change ¬ bt d i j r';have:=dX p i r';have:=dp' r'
     have:=b7 p.pos p r';simp only[bt];split_ifs at* <;>omega
   · right;right;change ai d i j+ai d j i'+ai d i' j'<= d
     have:2<= ai d i j:=bB.1 (s1 ha);have:2<= ai d i' j':=bB.1 (s2 hb)
     have:=h7 p i j;have:=dX p j i';have:=dp' i'
     have:=b7 p.pos p i';split_ifs at* <;>omega
 · by_cases yv:y∈a3 d
   · rw[bC,mem_union,fo hd hgd p yv,fo hd (by omega) p' yv]
     simp only[yv,true_and,mem_insert,mem_singleton,forall_eq_or_imp,forall_eq]
     cases y with
     | r0 r=>
      simp only[an.r0.injEq,aI,and_true,reduceCtorEq,false_and,exists_false,
       or_false,exists_eq_left']
      have:=dp' r;have:=b7 p.pos p r
      rw[eq_comm (a:=r),eq_comm (a:=r),<-iG p r,<-iG p' r];split_ifs at* <;>omega
     | r1 r=>
      simp only[aI,reduceCtorEq,false_and,exists_false,or_self,iff_false]
      exact fun⟨_,e1,e2⟩=>by rw[e1.trans e2.symm,cr] at dg;omega
     | aQ i j=>
      have:2<= ai d i j:=bB.1 yv;have:=b7 p.pos i j
      have:=b7 p.pos p i;have hi:=dp' i
      have d1:=dX p i p;have d2:=dX p i p';rw[cr] at d1;rw[dg] at d2
      simp only[reduceCtorEq,or_self,not_false_eq_true,true_and,false_and,exists_false,
       false_or,aI,bt,an.aQ.injEq]
      refine⟨fun _=> ?_,?_⟩
      · by_cases ai d p i< g<;>[left;right]<;>
         exact⟨i,j,⟨rfl,rfl⟩,by split_ifs at hi d1 d2<;>omega⟩
      · rintro(⟨_,_,⟨rfl,rfl⟩,_⟩ | ⟨_,_,⟨rfl,rfl⟩,_⟩)<;>split_ifs at hi d1 d2<;>omega
   · exact iff_of_false (fun h=>yv (cK h))
      fun h=>yv ((mem_union.1 h).elim (fun m=>s1 m) fun m=>s2 m)
def ct{d:Nat}(p:Fin d)(g:Nat)(e:Nat × Nat):an d:=if e.2=g+1 then .r0 (aE p e.1)
 else if e.1=0/\e.2=g then bH p g else bX p e
lemma h8{d g:Nat}(hd:3<= d)(hg1:1<= g)(hgd:g<= d)(p:Fin d)
 (P:Finset (Nat × Nat)->Prop) [DecidablePred P] (Q:Finset (an d)->Prop) [DecidablePred Q]
 (hPQ:∀ {E},E∈bb (g-1)->let H:=E.image (ct p g)
  H.card=E.card->(cM p g H=∅↔E.card=g-1)->
  (∀ k,ba (cM p g H) (aI d) k↔ba (bD (g-1) E) aK k)->
  (cx p g H↔g∈ay (g-1) E)->
  (2<= g->(bH p g∈H↔ay (g-1) E={g}))->(P E↔Q H)):
 ((dl p g).filter Q).card=((bb (g-1)).filter P).card:=by
 have u2:∀ {e},e∈aO (g-1)->e.2≠g+1-> ¬ (e.1=0/\e.2=g)->e∈aO (g-2):=
  fun he _ c=>by have:=aJ.1 he;exact aJ.2 ⟨by omega,by omega,by omega⟩
 have hf:∀ e∈aO (g - 1),ct p g e∈b3 p g:=fun e he=>by
  have:=aJ.1 he;rw[iU (by omega) p]
  dsimp only[ct];split_ifs with b c
  · exact Or.inl ⟨e.1,mem_Icc.2 ⟨by omega,by omega⟩,rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr ⟨e,u2 he b c,rfl⟩)
 let ord (a b:Nat × Nat):=b.2< a.2\/b.2=a.2/\a.1<= b.1
 have st0:∀ {a b},a∈aO (g-1)->b∈aO (g-1)->ord a b->(ct p g a=ct p g b->a=b)/\
  (aK a b↔aI d (ct p g a) (ct p g b)):=fun{a b} ha hb ho=>by
  have:=aJ.1 ha;have:=aJ.1 hb;dsimp only[ord] at ho
  obtain⟨_,hcnF,hcr0,hcfl⟩:=kW hd (by omega) hgd p
  dsimp only[ct];split_ifs with a2 b2 c2 c1 b2 c2 b2 c2<;>try omega
  · exact⟨fun h=>Prod.ext (mS p (by omega) (by omega) (an.r0.inj h)) (a2.trans b2.symm),
     iff_of_true (by simp only[aK,bV];omega) trivial⟩
  · exact⟨(fun h=>by unfold bH at h;split_ifs at h),
     iff_of_false (by simp only[aK,bV];omega) (mt h4.1 (hcr0 a.1 (by omega) (by omega)))⟩
  · refine⟨(fun h=>nomatch h),?_⟩
    change _↔ ¬ bt d _ _ _;rw[f9 hd hgd p (u2 hb b2 c2),b9 p (by omega)]
    simp only[aK,bV];omega
  · exact⟨fun _=>Prod.ext (c1.1.trans c2.1.symm) (c1.2.trans c2.2.symm),iff_of_true
     (by simp only[aK,bV];omega) (by cases bH p g<;>simp[aI,dU,cr])⟩
  · exact⟨fun h=>(hcnF (h▸mem_image_of_mem _ (u2 hb b2 c2))).elim,
     iff_of_true (by simp only[aK,bV];omega) (hcfl b (u2 hb b2 c2))⟩
  · exact⟨iS hd hgd p (u2 ha a2 c1) (u2 hb b2 c2),iT hd hgd p (u2 ha a2 c1) (u2 hb b2 c2)⟩
 have hi:Set.InjOn (ct p g) ↑(aO (g - 1)):=fun a ha b hb e=>
  if h:ord a b then (st0 ha hb h).1 e else ((st0 hb ha (by dsimp[ord] at h ⊢;omega)).1 e.symm).symm
 have hR:∀ a∈aO (g-1),∀ b∈aO (g-1),aK a b↔aI d (ct p g a) (ct p g b):=fun a ha b hb=>
  if h:ord a b then (st0 ha hb h).2
  else jD.trans (((st0 hb ha (by dsimp[ord] at h ⊢;omega)).2).trans h4)
 have hs:∀ y∈b3 p g,∃ e∈aO (g - 1),ct p g e=y:=fun y hy=>by
  by_cases h2:2<= g
  · rcases(iU h2 p).1 hy with ⟨u,hu,rfl⟩ | rfl | ⟨e,he,rfl⟩
    · have:=mem_Icc.1 hu
      exact⟨(u,g+1),aJ.2 ⟨by omega,by omega,by omega⟩,by simp[ct]⟩
    · exact⟨(0,g),aJ.2 ⟨by omega,by omega,by omega⟩,by simp[ct]⟩
    · have:=aJ.1 he;exact⟨e,aJ.2 ⟨by omega,by omega,by omega⟩,by
       dsimp only[ct];rw[if_neg (by omega),if_neg (by omega)]⟩
  · simp[show g=1 by omega,m4] at hy
 exact(mP (ct p g) hf hi hs hR P Q fun{E} hE=>by
  have sE:=(aY.1 hE).1
  have mI:∀ {e},e∈aO (g-1)->(ct p g e∈E.image (ct p g)↔e∈E):=
   fun he=>⟨fun m=>let ⟨a,ha,ea⟩:=mem_image.1 m;hi (sE ha) he ea▸ha,mem_image_of_mem _⟩
  obtain⟨_,hc,hlk,hak⟩:=jA (ct p g) hf hi hs hR hE
  refine hPQ hE hc (by unfold cM;rw[hlk,image_eq_empty,(cU _ _ hE).2.1]) hak ?_ fun _=> ?_
  · simp only[cx,ay,mem_filter,mem_Icc,show g-1+1=g by omega,hg1,le_rfl,true_and]
    exact⟨fun hn e he ⟨l1,_⟩=>by
     have:=aJ.1 (sE he);exact hn e.1 (by omega) l1
      (by simpa[ct,show e.2=g+1 by omega] using mem_image_of_mem (ct p g) he),
     fun hb t _ tg m=>hb (t,g+1) ((mI (aJ.2 ⟨by omega,by omega,by omega⟩)).1
      (by simpa[ct] using m)) ⟨tg,by omega⟩⟩
  · rw[show bH p g=ct p g (0,g) by
     simp[ct],
     mI (aJ.2 ⟨by omega,by omega,by omega⟩)]
    simpa only[show g-1+1=g by omega] using ov (n:=g-1) (by omega) hE).symm
lemma m5{d g:Nat}(hd:3<= d)(hg2:2<= g)(hgd:g<= d)(p:Fin d)
 {H:Finset (an d)} (hH:H∈dl p g) (hc:bH p g∈H):cx p g H:=
 fun t a b m=>(kW hd hg2 hgd p).2.2.1 t a b ((aY.1 hH).2 _ hc _ m)
lemma m6{d g k:Nat}(hd:3<= d)(hk:2<= k)(hg2:2<= g)(hgd:g<= d) (p:Fin d):
 ((dl p g).filter fun H=>bH p g∈H/\H.card+k=g - 1/\
  ba (cM p g H) (aI d) k).card=cW (aO (g-2)) aK (g-2) k:=by
 rw[h8 hd (by omega) hgd p (fun E=>ay (g - 1) E={g}/\E.card+k=g - 1/\ba (bD (g - 1) E) aK k) _
  fun _ hc _ ak _ cp=>by rw[hc,ak k,cp hg2],
  mO (mem_Icc.2 ⟨by omega,by omega⟩),show g-1+1-g=0 by omega,
  show g-1 - g=0 by omega,catalan_zero,mul_one,kS (n:=0) hk,
  if_neg (by omega),mul_zero,add_zero]
lemma m7{d g k:Nat}(hd:3<= d)(hk:2<= k)(hg2:2<= g)(hgd:g<= d) (p:Fin d):
 ((dl p g).filter fun H=>bH p g∉H/\cx p g H/\
  H.card+k=g-1/\ba (cM p g H) (aI d) k).card=(cH (g-2) k).card:=by
 rw[h8 hd (by omega) hgd p (fun E=>((E.card+k=g - 1/\ba (bD (g - 1) E) aK k)/\
   2<=(ay (g-1) E).card)/\g-1+1∈ay (g-1) E) _
  fun _ hc _ ak nr cp=>by
   rw[hc,ak k,nr,cp hg2,show g-1+1=g by omega]
   have eq2:∀ {S:Finset Nat},g∈S->(2<= S.card↔S≠{g}):=fun{S} m=>
    ⟨fun h e=>by
     rw[e,card_singleton] at h;omega,fun ne=>by
     have:=card_pos.2 ⟨g,m⟩;by_contra _
     obtain⟨_,hv⟩:=card_eq_one.1 (show S.card=1 by omega)
     exact ne ((mem_singleton.1 (hv▸m))▸hv)⟩
   exact⟨fun⟨⟨q,h2⟩,m⟩=>⟨(eq2 m).1 h2,m,q⟩,fun⟨ne,m,q⟩=>⟨⟨q,(eq2 m).2 ne⟩,m⟩⟩,
  <-filter_filter,mN hk,ow (by omega) (by omega),
  show g-1 - 1=g-2 by omega]
def gO{d:Nat}(p:Fin d)(L:Nat):Finset (Finset (an d)):=(dl p L).filter (cM p L · =∅)
lemma m8{n v:Nat}{E:Finset (Nat × Nat)}(hE:E∈bb n) (hc:E.card=n) (hv:v∈ay n E):ay n E={v}:=
 let ⟨_,h⟩:=card_eq_one.1 ((gJ (b0 n E)
  (c8 n hE)).2.1 (by simp[fm hE,(cU n E hE).2.1.2 hc]))
 (mem_singleton.1 (h▸hv))▸h
lemma kZ{d L:Nat}(hd:3<= d)(hL1:1<= L)(hLd:L<= d)(p:Fin d)
 (P:Finset (Nat × Nat)->Prop) [DecidablePred P] (Q:Finset (an d)->Prop) [DecidablePred Q]
 (hPQ:∀ {E},E∈bb (L-1)->let H:=E.image (ct p L)
  H.card=E.card->(cM p L H=∅↔E.card=L-1)->(cx p L H↔L∈ay (L-1) E)->
  (2<= L->(bH p L∈H↔ay (L-1) E={L}))->(P E↔Q H))
 (hn:∀ E∈bb (L - 1),¬ P E) {H:Finset (an d)} (hH:H∈dl p L): ¬ Q H:=fun hQ=>by
 have:=card_pos.2 ⟨H,mem_filter.2 ⟨hH,hQ⟩⟩
 rw[h8 hd hL1 hLd p P Q fun hE c l _ n k=>hPQ hE c l n k,
  card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun _ h=>hn _ (mem_filter.1 h).1 (mem_filter.1
   h).2)]
  at this;omega
lemma gQ{d L:Nat}(hd:3<= d)(hL1:1<= L)(hLd:L<= d)(p:Fin d):
 (∀ H∈dl p L,cM p L H=∅↔H.card=L-1)/\(∀ H∈dl p L,H.card<= L-1)/\
  (gO p L).card=catalan L/\
  ((gO p L).filter (cx p L)).card=catalan (L-1):=
 ⟨fun _ hH=>by_contra (kZ hd hL1 hLd p
  (fun E=> ¬ (E.card=L - 1↔E.card=L - 1)) (fun H=> ¬ (cM p L H=∅↔H.card=L - 1))
  (fun _ c l _ _=>by rw[c,l]) (fun _ _ h=>h Iff.rfl) hH),
  fun _ hH=>by_contra (kZ hd hL1 hLd p (fun E=> ¬ E.card<= L - 1) (fun H=> ¬ H.card<= L - 1)
   (fun _ c _ _ _=>by rw[c]) (fun E hE n=>n (cU _ E hE).1) hH),
  by rw[gO,h8 hd hL1 hLd p (·.card=L - 1) _ fun _ _ l _ _ _=>l.symm,h6 L],
  by
   rw[gO,filter_filter,h8 hd hL1 hLd p
   (fun E=>L - 1+1∈ay (L - 1) E/\E.card=L - 1) _
   fun _ _ l _ n _=>by rw[show L - 1+1=L by omega,l,n,and_comm],mM (L - 1)]⟩
def bf(d:Nat)(F:Finset (an d)):Finset (Fin d):=univ.filter (an.r0 · ∈F)
def cb(d:Nat)(F:Finset (an d)):Finset (Fin d):=univ.filter (an.r1 · ∈F)
lemma bP{d:Nat}{F:Finset (an d)}{p:Fin d}:p∈bf d F↔an.r0 p∈F:=by simp[bf]
lemma fE{d:Nat}{F:Finset (an d)}{p:Fin d}:p∈cb d F↔an.r1 p∈F:=by simp[cb]
lemma k0{d g:Nat}(hg1:1<= g)(hgd:g<= d-1)(p:Fin d){F:Finset (an d)}
 (hF:F∈cL d) (hp:an.r0 p∈F) (hp':an.r0 (aE p g)∈F):
 2<=(bf d F).card/\(bf d F).Nonempty/\cb d F=∅:=by
 have ne:p≠aE p g:=fun e=>by have h:=b9 p (u:=g) (by omega);rw[<-e,cr] at h;omega
 exact⟨(card_pair ne).symm▸card_le_card (by simp[insert_subset_iff,bP,hp,hp']),
  ⟨p,bP.2 hp⟩,eq_empty_iff_forall_notMem.2 fun q hq=>
   ne (((aY.1 hF).2 _ hp _ (fE.1 hq)).trans ((aY.1 hF).2 _ hp' _ (fE.1 hq)).symm)⟩
def eP{d:Nat}:an d->an d
 | .r0 p=> .r1 p | .r1 p=> .r0 p | .aQ i j=> .aQ i j
lemma m9{d:Nat}(P:Finset (an d)->Prop)[DecidablePred P]
 (hP:∀ {F},F∈cL d->P F->F.card=(F.image eP).card->
  (∀ k,ba (dW d (F.image eP)) (aI d) k↔ba (dW d F) (aI d) k)->
  P (F.image eP)):
 let S:=(cL d).filter P
 S.card=(S.filter fun F=>bf d F=∅/\cb d F=∅).card+
  (S.filter fun F=>∃ p,bf d F={p}/\cb d F={p}).card+
  2*(S.filter fun F=>(bf d F).Nonempty/\cb d F=∅).card:=by
 dsimp only;set S:=(cL d).filter P
 have e0:∀ (A B:Finset (an d)->Prop) [DecidablePred A] [DecidablePred B],
  (S.filter A).filter B=S.filter fun F=>A F/\B F:=fun _ _ _ _=>by rw[filter_filter]
 rw[f7 S fun F=>(bf d F).Nonempty,f7 (S.filter fun F=>(bf d F).Nonempty) fun F=>(cb d F).Nonempty,
  f7 (S.filter fun F=> ¬ (bf d F).Nonempty) fun F=>(cb d F).Nonempty,
  e0,e0,e0,e0]
 simp only[not_nonempty_iff_eq_empty];have swI:Function.Involutive (@eP d):=fun x=>by cases x<;>rfl
 have swM:∀ {x:an d},x∈a3 d->eP x∈a3 d:=fun{x} h=>by
  cases x<;>[exact bB.2 trivial;exact bB.2 trivial;exact h]
 have inv:∀ F:Finset (an d),(F.image eP).image eP=F:=fun F=>by
  simp[image_image,Function.comp_def,swI _]
 have r0s:∀ F,bf d (F.image eP)=cb d F:=fun _=>ext fun q=>by
  simp only[bP,fE,mem_image]
  exact⟨fun⟨x,m,e⟩=>by rwa[<-swI x,e] at m,fun h=>⟨.r1 q,h,rfl⟩⟩
 have st:∀ {F},F∈S->F.image eP∈S:=fun h=>by
  obtain⟨hf,hp⟩:=mem_filter.1 h
  obtain⟨a,b,_,c⟩:=jA (R₂:=aI d) eP (fun _=>swM) swI.injective.injOn
   (fun y hy=>⟨_,swM hy,swI y⟩)
   (fun x _ y _=>by cases x<;>cases y<;>simp[eP,aI]<;>exact eq_comm) hf
  exact mem_filter.2 ⟨a,hP hf hp b.symm c⟩
 rw[show (S.filter fun F=>(bf d F).Nonempty/\(cb d F).Nonempty)=
  S.filter fun F=>∃ p,bf d F={p}/\cb d F={p} from
  filter_congr fun F hF=>⟨fun⟨⟨p,hp⟩,q,hq⟩=>by
   have eq:∀ a∈bf d F,∀ b∈cb d F,a=b:=fun _ a _ b=>
    (aY.1 (mem_filter.1 hF).1).2 _ (bP.1 a) _ (fE.1 b)
   exact⟨p,eq_singleton_iff_unique_mem.2 ⟨hp,fun a ha=>(eq a ha q hq).trans (eq p hp q hq).symm⟩,
    eq_singleton_iff_unique_mem.2 ⟨eq p hp q hq▸hq,fun b hb=>(eq p hp b hb).symm⟩⟩,
   fun⟨p,a,b⟩=>⟨⟨p,by simp[a]⟩,p,by simp[b]⟩⟩,
  show (S.filter fun F=>bf d F=∅/\(cb d F).Nonempty).card=
   (S.filter fun F=>(bf d F).Nonempty/\cb d F=∅).card from
   kO (·.image eP)
    (fun _ h=>let ⟨s,a,b⟩:=mem_filter.1 h;mem_filter.2 ⟨st s,by rwa[r0s],by rwa[<-r0s,inv]⟩)
    (fun _ h=>let ⟨s,a,b⟩:=mem_filter.1 h;mem_filter.2 ⟨st s,by rwa[r0s],by rwa[<-r0s,inv]⟩)
    (fun _ _=>inv _) (fun _ _=>inv _)];ring
lemma iW{d:Nat}(hd:3<= d)(p:Fin d){H:Finset (an d)}(hH:H∈dl p d):
 insert (.r0 p) H∈cL d/\an.r0 p∉H/\(insert (.r0 p) H).card=H.card+1/\
  dW d (insert (.r0 p) H)=cM p d H:=by
 have hL:∀ {x},x∈H->x∈a3 d/\x≠ .r0 p/\aI d (.r0 p) x:=fun{x} m=>by
  have m':x∈dW d {.r0 p}:=by rw[kY hd p];exact(aY.1 hH).1 m
  simpa[bC] using m'
 have np:an.r0 p∉H:=fun m=>(hL m).2.1 rfl
 exact⟨aY.2 ⟨insert_subset_iff.2 ⟨bB.2 trivial,fun _ m=>(hL m).1⟩,fun a ha b hb=>by
   rcases mem_insert.1 ha with rfl | ha<;>rcases mem_insert.1 hb with rfl | hb
   · trivial
   · exact(hL hb).2.2
   · exact h4.1 (hL ha).2.2
   · exact(aY.1 hH).2 a ha b hb⟩,
  np,card_insert_of_notMem np,ext fun y=>by
   simp only[dW,cM,<-kY hd p,bC,mem_insert,mem_singleton,forall_eq_or_imp,forall_eq];tauto⟩
lemma nf{d:Nat}(hd:3<= d)(p:Fin d){F:Finset (an d)} (hF:F∈cL d) (h0:bf d F={p}):
 F.erase (.r0 p)∈dl p d/\cx p d (F.erase (.r0 p))/\insert (.r0 p) (F.erase (.r0 p))=F:=by
 obtain⟨hU,hR⟩:=aY.1 hF;have hp:an.r0 p∈F:=bP.1 (h0▸mem_singleton_self p)
 exact⟨aY.2 ⟨fun x hx=>show x∈b3 p d by
  rw[<-kY hd p];exact bC.2 ⟨hU (mem_of_mem_erase hx),
   by simp[(mem_erase.1 hx).1],by simp[hR _ hp _ (mem_of_mem_erase hx)]⟩,
  fun a ha b hb=>hR a (mem_of_mem_erase ha) b (mem_of_mem_erase hb)⟩,
  fun t _ td m=>by
   have:=b9 p (u:=t) td
   have e:aE p t=p:=mem_singleton.1 (h0▸bP.2 (mem_of_mem_erase m));rw[e,cr] at this;omega,
  insert_erase hp⟩
lemma k1{d:Nat}(hd:3<= d)(b:Bool)(P:Finset (an d)->Prop)[DecidablePred P]
 (Q:Fin d->Finset (an d)->Prop) [∀ p,DecidablePred (Q p)]
 (hiff:∀ p,∀ {H},H∈dl p d->(P (insert (.r0 p) H)↔Q p H)):
 (((cL d).filter P).filter fun F=>∃ p,bf d F={p}/\cb d F=if b then {p} else ∅).card=
  ∑ p:Fin d,((dl p d).filter fun H=>
   (if b then bH p d∈H else bH p d∉H/\cx p d H)/\Q p H).card:=by
 rw[gI _ univ (fun p F=>bf d F={p})
  (fun _ h=>by obtain⟨_,p,h0,_⟩:=mem_filter.1 h;exact⟨p,mem_univ _,h0⟩)
  (fun _ _ _ _ _ _ a c=>singleton_injective (a.symm.trans c))]
 refine sum_congr rfl fun p _=>card_bij' (fun F _=>F.erase (.r0 p)) (fun H _=>insert (.r0 p) H)
  (fun F hF=>by
   obtain⟨hS,h0⟩:=mem_filter.1 hF;obtain⟨hP,q,hq,h1⟩:=mem_filter.1 hS
   obtain⟨hf,hp⟩:=mem_filter.1 hP;rw[singleton_injective (hq.symm.trans h0)] at h1
   obtain⟨hH,hn,ins⟩:=nf hd p hf h0
   refine mem_filter.2 ⟨hH,?_,(hiff p hH).1 (ins.symm▸hp)⟩
   cases b<;>[exact⟨by simp[bH,<-fE,h1],hn⟩;simp[bH,<-fE,h1]])
  (fun H hH=>by
   obtain⟨hf,hb,hq⟩:=mem_filter.1 hH;have hU:=(aY.1 hf).1
   have hn:cx p d H:=by cases b<;>[exact hb.2;exact m5 hd (by omega) le_rfl p hf hb]
   have ch:∀ {x},x∈H->(∃ u∈Icc 1 (d-1),an.r0 (aE p u)=x)\/
    x= .r1 p\/∃ e∈aO (d - 2),bX p e=x:=fun m=>by
    simpa[bH] using (iU (by omega) p).1 (hU m)
   have h0:bf d (insert (.r0 p) H)={p}:=ext fun q=>by
    simp only[bP,mem_insert,an.r0.injEq,mem_singleton,or_iff_left_iff_imp]
    intro m;rcases ch m with ⟨u,hu,e⟩ | e | ⟨_,_,e⟩<;>try cases e
    exact(hn u (mem_Icc.1 hu).1 (by have:=(mem_Icc.1 hu).2;omega) m).elim
   have r1:∀ q,an.r1 q∈H↔q=p/\bH p d∈H:=fun q=>
    ⟨fun m=>by
     rcases ch m with ⟨_,_,e⟩ | e | ⟨_,_,e⟩<;>try cases e
     exact⟨rfl,by simpa[bH] using m⟩,fun⟨e,m⟩=>by simpa[e,bH] using m⟩
   exact mem_filter.2 ⟨mem_filter.2 ⟨mem_filter.2 ⟨(iW hd p hf).1,
    (hiff p hf).2 hq⟩,p,h0,ext fun _=>by cases b<;>simp_all[fE]⟩,h0⟩)
  (fun _ h=>insert_erase (bP.1 ((mem_filter.1 h).2▸mem_singleton_self p)))
  (fun _ h=>erase_insert (iW hd p (mem_filter.1 h).1).2.1)
lemma nh{d:Nat}{P:Finset (Fin d)}(hP:2<= P.card)(p:Fin d):
 ((Icc 1 (d-1)).filter (aE p · ∈P)).Nonempty:=by
 obtain⟨q,hq,ne⟩:=exists_mem_ne hP p;have:=f8.2 ne.symm;have:=b7 p.pos p q
 exact⟨ai d p q,mem_filter.2 ⟨mem_Icc.2 ⟨by omega,by omega⟩,by rwa[e4]⟩⟩
def cz{d:Nat}{P:Finset (Fin d)}(hP:2<= P.card)(p:Fin d):Nat:=
 ((Icc 1 (d-1)).filter (aE p · ∈P)).min' (nh hP p)
lemma dI{d:Nat}{P:Finset (Fin d)}(hP:2<= P.card)(p:Fin d):
 1<= cz hP p/\cz hP p<= d-1/\aE p (cz hP p)∈P/\ ∀ t,1<= t->t< cz hP p->aE p t∉P:=by
 obtain⟨hI,hP'⟩:=mem_filter.1 (min'_mem _ (nh hP p));obtain⟨h1,h2⟩:=mem_Icc.1 hI
 exact⟨h1,h2,hP',fun t a b m=>(min'_le _ t (mem_filter.2
  ⟨mem_Icc.2 ⟨a,b.le.trans h2⟩,m⟩)).not_gt b⟩
lemma k3{d:Nat}{P:Finset (Fin d)}(hP:2<= P.card)(p:Fin d)
 {g:Nat} (hg:g∈Icc 1 (d-1)) (hm:aE p g∈P)
 (hn:∀ t,1<= t->t< g->aE p t∉P):cz hP p=g:=
 eq_of_le_of_not_lt (min'_le _ g (mem_filter.2 ⟨hg,hm⟩))
  fun l=>hn _ (dI hP p).1 l (dI hP p).2.2.1
lemma jP{d:Nat}{P:Finset (Fin d)}(hP:2<= P.card)(q:Fin d): (∃ p∈P,ai d p q< cz hP p)/\
  ∀ p₁∈P,∀ p₂∈P,ai d p₁ q< cz hP p₁->ai d p₂ q< cz hP p₂->p₁=p₂:=by
 let S:=(range d).filter fun s=>aE q (d - s)∈P
 obtain⟨p₀,hp₀⟩:=card_pos.1 (show 0< P.card by omega)
 have neS:S.Nonempty:=⟨ai d p₀ q,mem_filter.2 ⟨mem_range.2 (b7 q.pos p₀ q),by rwa[mT]⟩⟩
 have step:∀ a∈P,∀ b∈P,a≠b->ai d a q< cz hP a->ai d b q<= ai d a q->False:=
  fun a _ b _ ne la _=>(dI hP a).2.2.2 (ai d a b) (f8.2 ne) (by
    have:=bR a b;have:=bR a q;have:=bR b q
    have:=a.2;have:=b.2;have:=q.2;split_ifs at* <;>omega) (by rwa[e4])
 refine⟨?_,fun a ha b hb la lb=>by_contra fun ne=>
  if h:ai d b q<= ai d a q then step a ha b hb ne la h else step b hb a ha (Ne.symm ne) lb (by
   omega)⟩
 set s:=S.min' neS;obtain⟨sr,pP⟩:=mem_filter.1 (min'_mem S neS);have hs:=mem_range.1 sr
 refine⟨_,pP,(kU q hs).symm▸by_contra fun _=> ?_⟩
 obtain⟨_,_,gP,_⟩:=dI hP _;set g:=cz hP (aE q (d-s))
 have:=min'_le S (s-g) (mem_filter.2 ⟨mem_range.2 (by omega),
  by rwa[show d-(s-g)=d-s+g by omega,<-iP]⟩);omega
lemma nk{d g:Nat}(hd:3<= d)(hg:g∈Icc 1 (d-1))(p:Fin d)
 (P Q:Finset (an d)->Prop) [DecidablePred P] [DecidablePred Q]
 (hto:∀ {F},F∈cL d->an.r0 p∈F->an.r0 (aE p g)∈F->P F->
  Q (F∩b3 p g)/\cM (aE p g) (d-g) (F∩b3 (aE p g) (d-g))=∅)
 (hfr:∀ {S H},S∈dl p g->Q S->H∈gO (aE p g) (d-g)->
  P (({.r0 p,.r0 (aE p g)}:Finset (an d))∪S∪H)):
 ((cL d).filter fun F=>an.r0 p∈F/\an.r0 (aE p g)∈F/\cx p g F/\P F).card=
  ((dl p g).filter fun S=>cx p g S/\Q S).card*catalan (d - g):=by
 obtain⟨hg1,hgd⟩:=mem_Icc.1 hg;have os:=iV hd hg1 hgd p
 rw[show ((cL d).filter fun F=>an.r0 p∈F/\an.r0 (aE p g)∈F/\cx p g F/\P F)=
  (cL d).filter fun F=>{.r0 p,.r0 (aE p g)}⊆F/\cx p g F/\P F by
  refine filter_congr fun _ _=> ?_;simp[insert_subset_iff,and_assoc],
  os.card_bij _ (fun S=>cx p g S/\Q S) (cM (aE p g) (d - g) · =∅) (fun{F} hf hx ⟨hn,hp⟩=>by
    have ⟨a,b⟩:an.r0 p∈F/\an.r0 (aE p g)∈F:=by simpa[insert_subset_iff] using hx
    exact⟨⟨fun t u v m=>hn t u v (mem_inter.1 m).1,(hto hf a b hp).1⟩,(hto hf a b hp).2⟩)
   (fun sf ⟨hn,hq⟩ hf hl=>⟨fun t u v m=>hn t u v ((os.iO sf hf).2.1▸mem_inter.2
    ⟨m,mem_union_left _ (mem_image_of_mem _ (mem_Icc.2 ⟨u,by omega⟩))⟩),
    hfr sf hq (mem_filter.2 ⟨hf,hl⟩)⟩),
  <-(gQ hd (by omega) (by omega) (aE p g)).2.2.1];rfl
lemma nl{d g:Nat}(hg1:1<= g)(hgd:g<= d-1)(p:Fin d): ({an.r0 p,.r0 (aE p g)}:Finset (an d)).card=2:=
 card_pair fun e=>by have:=b9 p (u:=g) (by omega);rw[<-an.r0.inj e,cr] at this;omega
def dJ(d:Nat)(F:Finset (an d)):Finset (Fin d):=
 univ.filter fun q=>∀ i j,an.aQ i j∈F-> ¬ bt d i j q
lemma eE{d:Nat}{F:Finset (an d)}{q:Fin d}:
 q∈dJ d F↔∀ i j,an.aQ i j∈F-> ¬ bt d i j q:=by simp[dJ]
lemma k4{d:Nat}(hd:3<= d){F:Finset (an d)}(hF:F∈cL d) (h0:bf d F=∅) (h1:cb d F=∅):
 2<=(dJ d F).card/\∀ p∈dJ d F,F=(gN p d F).image (bX p):=by
 obtain⟨hU,hR⟩:=aY.1 hF;have n0:∀ {q},an.r0 q∉F:=fun m=>notMem_empty _ (h0▸bP.2 m)
 have n1:∀ {q},an.r1 q∉F:=fun m=>notMem_empty _ (h1▸fE.2 m)
 refine⟨if hne:F.Nonempty then ?_ else by
  rw[show dJ d F=univ by
   ext;simp[eE,not_nonempty_iff_eq_empty.1 hne],
   card_fin];omega,
  fun p hp=>ext fun x=>⟨fun m=>match x,m with
   | .r0 _,m=>(n0 m).elim | .r1 _,m=>(n1 m).elim
   | .aQ i j,m=>let ⟨e,he,eh⟩:=mem_image.1 ((kV hd p (hU m)).2
    ⟨i,j,rfl,eE.1 hp i j m⟩);mem_image.2 ⟨e,mem_filter.2 ⟨he,eh.symm▸m⟩,eh⟩,
   fun m=>by obtain⟨_,h,rfl⟩:=mem_image.1 m;exact(mem_filter.1 h).2⟩⟩
 obtain⟨x,hx,hmax⟩:=exists_max_image F (fun | .aQ i j=>ai d i j | _=>0) hne
 rcases x with _ | _ | ⟨i,j⟩<;>[exact(n0 hx).elim;exact(n1 hx).elim;skip]
 have hij:2<= ai d i j:=bB.1 (hU hx)
 have em:∀ q,(q=i\/q=j)->q∈dJ d F:=fun q hq=>eE.2 fun a b ab o=>by
  have:ai d a b<= ai d i j:=hmax (.aQ a b) ab
  have c:dU d i j a b\/dU d a b i j\/eY d i j a b:=hR _ hx _ ab
  have:=b7 i.pos a b;have:=b7 i.pos i j;have:=b7 i.pos a i;have:=b7 i.pos a j
  have d1:=dX a i a;have d2:=dX a i j;have d3:=dX a j a
  rw[cr] at d1 d3;simp only[dU,eY] at c;simp only[bt] at o
  rcases hq with rfl | rfl<;>split_ifs at d1 d2 d3<;>omega
 rw[<-card_pair (show i≠j from fun e=>by subst e;simp[cr] at hij)]
 exact card_le_card (by simp[insert_subset_iff,em i (Or.inl rfl),em j (Or.inr rfl)])
lemma k5{d:Nat}(hd:3<= d)(p:Fin d){G:Finset (Nat × Nat)}(hG:G∈bb (d-2)):
 let F:=G.image (bX p)
 let S:=ay (d-2) G
 let M:=dJ d F
 let Rest:=(bD (d-2) G\dV (d-2) S).image (bX p)
 F∈cL d/\F.card=G.card/\bf d F=∅/\cb d F=∅/\M=insert p (S.image (aE p))/\M.card=S.card+1/\
  dW d F=fD d M∪Rest/\Disjoint (fD d M) Rest/\
  ∀ a∈fD d M,∀ b∈Rest,aI d a b:=by
 have hs:=(aY.1 hG).1;set F:=G.image (bX p);set S:=ay (d-2) G;set M:=dJ d F
 have hSs:=mz (show 2<= d by omega) G
 have du:∀ v∈S,ai d p (aE p v)=v:=fun v hv=>b9 p (by have:=mem_Icc.1 (hSs hv);omega)
 have fO:∀ {i j q},an.aQ i j∈F->(bt d i j q↔
  ∃ e∈G,bX p e= .aQ i j/\e.1< ai d p q/\ai d p q< e.2):=fun m=>
  ⟨fun o=>let ⟨e,he,eh⟩:=mem_image.1 m
   ⟨e,he,eh,by injection eh with a b;rwa[<-a,<-b,f9 hd le_rfl p (hs he)] at o⟩,
   fun⟨e,he,eh,c⟩=>by injection eh with a b;rwa[<-a,<-b,f9 hd le_rfl p (hs he)]⟩
 have hp:p∈M:=eE.2 fun _ _ m o=>by obtain⟨_,_,_,c⟩:=(fO m).1 o;rw[cr] at c;omega
 have miff:∀ q,q∈M↔q=p\/ai d p q∈S:=fun q=>
  ⟨fun hq=>if h:q=p then Or.inl h else Or.inr (mem_filter.2
   ⟨mem_Icc.2 ⟨f8.2 (Ne.symm h),by have:=b7 p.pos p q;omega⟩,
    fun e he c=>eE.1 hq _ _ (mem_image_of_mem _ he)
     ((fO (mem_image_of_mem _ he)).2 ⟨e,he,rfl,c⟩)⟩),
   fun h=>h.elim (fun e=>e▸hp) fun s=>eE.2 fun _ _ m o=>by
    obtain⟨e,he,_,c⟩:=(fO m).1 o;exact(mem_filter.1 s).2 e he c⟩
 have meq:M=insert p (S.image (aE p)):=ext fun q=>by
  simp only[miff,mem_insert,mem_image]
  exact⟨fun h=>h.imp_right fun s=>⟨_,s,e4 p q⟩,
   fun h=>h.imp_right fun⟨v,hv,e⟩=>e▸(du v hv).symm▸hv⟩
 have hno:∀ {e},e∈bD (d-2) G\dV (d-2) S->∀ q∈M,
  ¬ (e.1< ai d p q/\ai d p q< e.2):=fun he q hq=>by
  obtain⟨el,nb⟩:=mem_sdiff.1 he
  exact((miff q).1 hq).elim (fun e=>by rw[e,cr];omega) fun s c=>
   nb (by rw[fm hG];exact mem_filter.2 ⟨el,_,s,c⟩)
 refine⟨aY.2 ⟨image_subset_iff.2 fun _ h=>jO hd le_rfl p (hs h),
  forall_mem_image.2 fun a ha=>forall_mem_image.2 fun b hb=>
   (iT hd le_rfl p (hs ha) (hs hb)).1 ((aY.1 hG).2 a ha b hb)⟩,
  card_image_of_injOn fun _ a _ b=>iS hd le_rfl p (hs a) (hs b),
  by ext;simp[bf,F,bX],by ext;simp[cb,F,bX],
  meq,by
   change M.card=_;rw[meq,card_insert_of_notMem fun m=>by
   obtain⟨v,hv,e⟩:=mem_image.1 m;have dv:=du v hv;have:=mem_Icc.1 (hSs hv)
   rw[e] at dv;simp[cr] at dv;omega,
   card_image_of_injOn fun a ha b hb e=>by rw[<-du a ha,e,du b hb]],
  Subset.antisymm (fun y hy=> ?_) (fun y hy=> ?_),
  disjoint_right.2 (forall_mem_image.2 fun e he m=> ?_),
  fun a ha=>forall_mem_image.2 fun e he=> ?_⟩
 · obtain⟨yv,ny,cy⟩:=bC.1 hy
   cases y with
   | r0 q=>exact mem_union_left _ (mem_union_left _ (mem_union_left _
    (mem_image_of_mem _ (eE.2 fun _ _=>cy _))))
   | r1 q=>exact mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_image_of_mem _ (eE.2 fun _ _=>cy _))))
   | aQ i j=>
    by_cases hcov:bt d i j p
    · have em:∀ q,(q=i\/q=j)->q∈M:=fun q hq=>by_contra fun nq=>by
       have:=f8.2 (show p≠q from fun e=>nq (e▸hp));have:=b7 p.pos p q
       obtain⟨e,he,ce⟩:=jE (by omega) (by omega) (mt (Or.inr ·) (mt (miff q).2 nq))
       exact oz hd p i j (hs he) hcov
        (by rcases hq with rfl | rfl<;>[exact Or.inl ce;exact Or.inr ce]) (cy _ (mem_image_of_mem _
         he))
      exact mem_union_left _ (mem_union_right _ (mem_filter.2
       ⟨yv,i,em i (Or.inl rfl),j,em j (Or.inr rfl),rfl,p,hp,hcov⟩))
    · obtain⟨e,he,eh⟩:=mem_image.1 ((kV hd p yv).2 ⟨i,j,rfl,hcov⟩)
      have el:e∈bD (d - 2) G:=bC.2 ⟨he,fun m=>ny (eh▸mem_image_of_mem _ m),
       fun a ha=>(iT hd le_rfl p (hs ha) he).2 (eh▸cy _ (mem_image_of_mem _ ha))⟩
      by_cases hb:e∈dV (d-2) S
      · obtain⟨_,e1,e2,w,hw,we⟩:=mem_filter.1 hb
        have tM:∀ u∈e3 (d - 2) S,aE p u∈M:=fun u hu=>by
         rw[meq];simp only[e3,show d-2+2=d by omega,mem_insert] at hu
         rcases hu with rfl | rfl | hu<;>[simp[aE,Fin.ext_iff,Nat.mod_eq_of_lt p.2];
          simp[jN];exact mem_insert_of_mem (mem_image_of_mem _ hu)]
        injection eh with ei ej
        exact mem_union_left _ (mem_union_right _ (mem_filter.2
         ⟨yv,i,ei▸tM _ e1,j,ej▸tM _ e2,rfl,_,tM w (by simp[hw]),
          by rwa[<-ei,<-ej,f9 hd le_rfl p he,du w hw]⟩))
      · exact mem_union_right _ (eh▸mem_image_of_mem _ (mem_sdiff.2 ⟨el,hb⟩))
 · simp only[fD,mem_union,mem_image,mem_filter] at hy
   rcases hy with ((⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩) | ⟨yv,i,hi,j,hj,rfl,q,hq,o⟩) | ⟨e,he,rfl⟩
   · exact bC.2 ⟨bB.2 trivial,by
      simp[F,bX],
      forall_mem_image.2 fun _ h=>eE.1 hq _ _ (mem_image_of_mem _ h)⟩
   · exact bC.2 ⟨bB.2 trivial,by
      simp[F,bX],
      forall_mem_image.2 fun _ h=>eE.1 hq _ _ (mem_image_of_mem _ h)⟩
   · exact bC.2 ⟨yv,fun m=>eE.1 hq i j m o,forall_mem_image.2 fun a ha=>
      h4.1 (mW hd p i j yv (hs ha)
       (fun c=>eE.1 hi _ _ (mem_image_of_mem _ ha) ((fO (mem_image_of_mem _ ha)).2 ⟨a,ha,rfl,c⟩))
       (fun c=>eE.1 hj _ _ (mem_image_of_mem _ ha) ((fO (mem_image_of_mem _ ha)).2 ⟨a,ha,rfl,c⟩)))⟩
   · obtain⟨eu,ne,ce⟩:=bC.1 (mem_sdiff.1 he).1
     exact bC.2 ⟨jO hd le_rfl p eu,
      fun m=>let ⟨a,ha,ea⟩:=mem_image.1 m;ne (iS hd le_rfl p (hs ha) eu ea▸ha),
      forall_mem_image.2 fun a ha=>(iT hd le_rfl p (hs ha) eu).1 (ce a ha)⟩
 · simp only[fD,mem_union,mem_image,mem_filter] at m
   rcases m with (⟨_,_,ec⟩ | ⟨_,_,ec⟩) | ⟨_,_,_,_,_,ec,q,hq,o⟩<;>[cases ec;cases ec;skip]
   injection ec with a b
   exact hno he q hq ((f9 hd le_rfl p (cK (mem_sdiff.1 he).1) q).1 (a▸b▸o))
 · have eu:=cK (mem_sdiff.1 he).1
   simp only[fD,mem_union,mem_image,mem_filter] at ha
   rcases ha with (⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩) | ⟨av,i,hi,j,hj,rfl,_⟩<;>
    [skip;skip;exact mW hd p i j av eu (hno he i hi) (hno he j hj)]<;>
    exact(f9 hd le_rfl p eu q).not.2 (hno he q hq)
lemma oA{d:Nat}(hd:3<= d):
 (((cL d).filter (·.card=d)).filter fun F=>(bf d F).Nonempty/\cb d F=∅).card=
  ∑ g∈Icc 1 (d-1),g*catalan (g-1)*catalan (d-g):=by
 set MC:=((cL d).filter (·.card=d)).filter fun F=>(bf d F).Nonempty/\cb d F=∅
 have h2P:∀ {F},F∈MC->2<=(bf d F).card:=fun{F} hF=>by
  obtain⟨hM,h0,h1⟩:=mem_filter.1 hF;obtain⟨hf,hc⟩:=mem_filter.1 hM
  have:=card_pos.2 h0;by_contra _
  obtain⟨p,hp⟩:=card_eq_one.1 (show (bf d F).card=1 by omega)
  obtain⟨hH,hn,ins⟩:=nf hd p hf hp;rw[<-ins,(iW hd p hH).2.2.1] at hc
  exact kZ hd (by omega) le_rfl p (fun E=>ay (d - 1) E≠{d}/\d∈ay (d - 1) E/\E.card=d - 1)
   (fun H=>bH p d∉H/\cx p d H/\H.card=d - 1)
   (fun _ c _ nr cp=>by rw[c,nr,cp (by omega)])
   (fun _ hE ⟨ne,m,c⟩=>ne (m8 hE c m)) hH
   ⟨fun m=>notMem_empty p (h1▸fE.2 (by simpa[bH] using mem_of_mem_erase m)),hn,by omega⟩
 let z0:Fin d:=⟨0,by omega⟩
 let IsGap (g:Nat) (p:Fin d) (F:Finset (an d)):=an.r0 p∈F/\an.r0 (aE p g)∈F/\cx p g F
 rw[gI MC (Icc 1 (d-1)×ˢ(univ:Finset (Fin d))) (fun a F=>ai d a.2 z0< a.1/\IsGap a.1 a.2 F)
  (fun F hF=>by
   obtain⟨p,hp,l⟩:=(jP (h2P hF) z0).1;obtain⟨g1,g2,gm,gn⟩:=dI (h2P hF) p
   exact⟨(_,p),mem_product.2 ⟨mem_Icc.2 ⟨g1,g2⟩,mem_univ _⟩,l,bP.1 hp,
    bP.1 gm,fun t a b m=>gn t a b (bP.2 m)⟩)
  (fun _ hF ⟨a,p⟩ ha ⟨b,q⟩ hb ⟨la,sa⟩ ⟨lb,sb⟩=>by
   have e1:=k3 (h2P hF) p (mem_product.1 ha).1 (bP.2 sa.2.1) fun t u v m=>sa.2.2 t u v (bP.1 m)
   have e2:=k3 (h2P hF) q (mem_product.1 hb).1 (bP.2 sb.2.1) fun t u v m=>sb.2.2 t u v (bP.1 m)
   have ep:=(jP (h2P hF) z0).2 p (bP.2 sa.1) q (bP.2 sb.1) (e1.symm▸la) (e2.symm▸lb)
   subst ep;exact Prod.ext (e1.symm.trans e2) rfl),sum_product]
 refine sum_congr rfl fun g hg=> ?_
 obtain⟨hg1,hgd⟩:=mem_Icc.1 hg
 have hfib:∀ p,(MC.filter (IsGap g p)).card=catalan (g - 1)*catalan (d - g):=fun p=>by
  have os:=iV hd hg1 hgd p;have pc:=nl hg1 hgd p
  rw[show MC.filter (IsGap g p)=(cL d).filter fun F=>
   an.r0 p∈F/\an.r0 (aE p g)∈F/\cx p g F/\F.card=d by
   ext F;simp only[MC,IsGap,mem_filter]
   exact⟨fun⟨⟨⟨hf,c⟩,_⟩,a,b,n⟩=>⟨hf,a,b,n,c⟩,fun⟨hf,a,b,n,c⟩=>
    ⟨⟨⟨hf,c⟩,(k0 hg1 hgd p hf a b).2⟩,a,b,n⟩⟩,
   nk hd hg p (·.card=d) (cM p g · =∅) (fun{F} hf a b hc=>by
     have p1:=gQ hd hg1 (by omega) p
     have p2:=gQ hd (show 1<= d-g by omega) (by omega) (aE p g)
     have i1:F∩b3 p g∈dl p g:=iK hf;have i2:F∩b3 (aE p g) (d-g)∈dl (aE p g) (d-g):=iK hf
     have fc:=(os.iN hf (by simp[insert_subset_iff,a,b])).2.1
     have:=p1.2.1 _ i1;have:=p2.2.1 _ i2;rw[hc,pc] at fc
     exact⟨(p1.1 _ i1).2 (by omega),(p2.1 _ i2).2 (by omega)⟩)
    (fun sf sl hH=>by
     rw[(os.iO sf (mem_filter.1 hH).1).2.2.2.1,pc,((gQ hd hg1 (by omega) p).1 _ sf).1 sl,
      ((gQ hd (by omega) (by omega) (aE p g)).1 _
       (mem_filter.1 hH).1).1 (mem_filter.1 hH).2];omega),
   show ((dl p g).filter fun S=>cx p g S/\cM p g S=∅)= (gO p g).filter (cx p g) by
    rw[gO,filter_filter];exact filter_congr fun _ _=>and_comm,
   (gQ hd hg1 (by omega) p).2.2.2]
 rw[sum_congr rfl fun p _=>show (MC.filter fun F=>ai d p z0< g/\IsGap g p F).card=
  if ai d p z0< g then catalan (g-1)*catalan (d-g) else 0 by
  split_ifs with h
  · rw[<-hfib p];exact congrArg card (filter_congr fun _ _=>and_iff_right h)
  · simp[h],
  <-sum_filter,sum_const,smul_eq_mul,<-mul_assoc]
 exact congrArg (· *_*_) ((card_bij' (fun p _=>ai d p z0) (fun k _=>aE z0 (d - k))
  (fun _ h=>mem_range.2 (mem_filter.1 h).2)
  (fun _ h=>mem_filter.2 ⟨mem_univ _,by have:=mem_range.1 h;rwa[kU z0 (by omega)]⟩)
  (fun p _=>mT p z0)
  (fun _ h=>kU z0 (by have:=mem_range.1 h;omega))).trans (card_range g))
lemma oB{d:Nat}(hd:3<= d): cS (a3 d) (aI d) d=
  Nat.choose (2*d-2) (d-1)+2*Nat.choose (2*d-2) (d-2):=by
 unfold cS
 rw[m9 (·.card=d) fun _ hc e _=>e.symm.trans hc,
  show (((cL d).filter (·.card=d)).filter fun F=>bf d F=∅/\cb d F=∅).card=0 from
   card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun F hF=>by
    obtain⟨hM,h0,h1⟩:=mem_filter.1 hF;obtain⟨hf,hc⟩:=mem_filter.1 hM
    obtain⟨hm,heq⟩:=k4 hd hf h0 h1;obtain⟨p,hp⟩:=card_pos.1 (lt_of_lt_of_le (by omega) hm)
    have hG:=mV hd le_rfl p hf;have:=(cU (d-2) _ hG).1
    rw[congrArg card (heq p hp),card_image_of_injOn fun _ a _ b=>
     iS hd le_rfl p ((aY.1 hG).1 a) ((aY.1 hG).1 b)] at hc
    omega),zero_add,
  show (((cL d).filter (·.card=d)).filter fun F=>∃ p,bf d F={p}/\cb d F={p}).card=
   d*catalan (d-1) by
   refine(k1 hd true (·.card=d) (fun _ H=>H.card=d - 1) fun p {H} hH=>by
    rw[(iW hd p hH).2.2.1];omega).trans ?_
   rw[sum_congr rfl fun p _=>h8 hd (by omega) le_rfl p
    (fun E=>d - 1+1∈ay (d - 1) E/\E.card=d - 1) _ (fun hE hc _ _ _ cp=>by
     simp only[↓reduceIte,hc,cp (by omega),show d-1+1=d by omega]
     exact and_congr_left fun ec=>⟨m8 hE ec,fun e=>e▸mem_singleton_self d⟩),
    sum_const,card_fin,smul_eq_mul,mM (d-1)],
  oA hd,on hd]
lemma oC{d:Nat}(hd:3<= d): 2*cS (a3 d) (aI d) (d-1)= d*cS (a3 d) (aI d) d:=by
 have hd2:2<= d:=by omega
 have iso:∀ m,cS (a3 d) (aI d) m= cS (aG (bj d hd2 1)) _ m:=fun m=>
  mP (aR hd) (fun _=>iI hd) (fun _ a _ b=>jy hd a b)
   (fun y hy=>ml hd (y:=y) hy) (fun _ a _ b=>(mo hd a b).symm)
   (·.card=m) (·.card=m) fun hF=>
   by
    rw[card_image_of_injOn fun _ a _ b=>jy hd
    ((aY.1 hF).1 a) ((aY.1 hF).1 b)]
 have rk:(bj d hd2 1).length=d:=by simp[bj]
 have h:=nZ (dy hd2 1) (by omega)
 rwa[rk,<-iso (d-1),<-iso d] at h
lemma oD{d:Nat}(hd:3<= d): (((univ:Finset (Fin d))×ˢcH (d-2) 2).filter
  fun x=>∀ v∈ay (d - 2) x.2,v<= d - 1 - x.1.1).card=
  Nat.choose (2*d-4) (d-3):=by
 obtain⟨h1,h2⟩:=mQ (d-2);have ed:d-2+2=d:=by omega
 let U:=(univ:Finset (Fin d))×ˢcH (d-2) 2
 let T:=U.filter fun x=>∀ u∈ay (d - 2) x.2,x.1.1+1<= u
 have sU:∀ {G},G∈cH (d - 2) 2->G⊆aO (d - 2):=fun h=>(aY.1 (dz.1 h).1).1
 have bij:(U.filter fun x=>∀ v∈ay (d - 2) x.2,v<= d - 1 - x.1.1).card=T.card:=
  kO (fun x=>(x.1,x.2.image (dk (d - 2))))
   (fun x h=>let ⟨p,l⟩:=mem_filter.1 h;let g:=(mem_product.1 p).2
    mem_filter.2 ⟨mem_product.2 ⟨mem_univ _,h2 g⟩,by
     dsimp only;rw[(h1 (sU g)).2,ed];exact forall_mem_image.2 fun v hv=>by
      have:=l v hv;have:=x.1.2;omega⟩)
   (fun x h=>let ⟨p,l⟩:=mem_filter.1 h;let g:=(mem_product.1 p).2
    mem_filter.2 ⟨mem_product.2 ⟨mem_univ _,h2 g⟩,by
     dsimp only;rw[(h1 (sU g)).2,ed];exact forall_mem_image.2 fun u hu=>by
      have:=l u hu;have:=mem_Icc.1 (b0 _ _ hu);omega⟩)
   (fun _ h=>Prod.ext rfl (h1 (sU (mem_product.1 (mem_filter.1 h).1).2)).1)
   (fun _ h=>Prod.ext rfl (h1 (sU (mem_product.1 (mem_filter.1 h).1).2)).1)
 rw[bij,gI T (range (d-2)) (fun a x=>a+1∈ay (d - 2) x.2/\∀ w∈ay (d - 2) x.2,a+1<= w)
  (fun x hx=>by
   obtain⟨hp,hge⟩:=mem_filter.1 hx;obtain⟨hf,hc,_⟩:=dz.1 (mem_product.1 hp).2
   obtain⟨hI,hm,hmin⟩:=mA hf hc;obtain⟨u1,_⟩:=mem_Icc.1 hI
   set v:=(ay (d-2) x.2).min' (c8 _ hf);have:=hge v hm
   exact⟨v-1,mem_range.2 (by omega),by
    rwa[Nat.sub_add_cancel u1],
    fun w hw=>by have:=hmin w hw;omega⟩)
  (fun _ _ _ _ _ _ ⟨a,ma⟩ ⟨b,mb⟩=>by have:=ma _ b;have:=mb _ a;omega),
  show range (d-2)=range ((d-3)+1) by congr 1;omega,
  show 2*d-4=2*(d-3)+2 by omega,<-mu (d-3)]
 refine sum_congr rfl fun a ha=> ?_
 have:=mem_range.1 ha
 set P:=(cH (d - 2) (1+1)).filter fun G=>a+1∈ay (d-2) G/\∀ w∈ay (d-2) G,a+1<= w
 have hmin:P.card=catalan a*bw 2 (d-3 - a):=
  (congrArg (fun i=>(@filter _ _ i _).card) (funext fun _=>Subsingleton.elim _ _)).trans
   ((kQ (n:=d-2) (r:=1) (v:=a+1) le_rfl (by omega) (by omega)).trans (by
     rw[kR le_rfl (by omega),Nat.add_sub_cancel,Nat.add_sub_cancel,
     show d-2 - (a+1)=d-3 - a by omega]))
 rw[show T.filter (fun x=>a+1∈ay (d - 2) x.2/\∀ w∈ay (d - 2) x.2,a+1<= w)=
  (univ.filter fun p:Fin d=>p.1<= a)×ˢP by
  ext⟨p,G⟩;simp only[T,U,P,mem_filter,mem_product,mem_univ,true_and]
  exact⟨fun⟨⟨hG,ge⟩,u,m⟩=>⟨by have:=ge _ u;omega,hG,u,m⟩,
   fun⟨_,hG,u,m⟩=>⟨⟨hG,fun w hw=>by have:=m w hw;omega⟩,u,m⟩⟩,
  card_product,hmin,<-mul_assoc,
  show (univ.filter fun p:Fin d=>p.1<= a).card=a+1 by
   rw[<-card_range (a+1)]
   exact card_bij' (fun p _=>p.1) (fun j h=>⟨j,by have:=mem_range.1 h;omega⟩)
    (fun _ h=>mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 h).2))
    (fun _ h=>mem_filter.2 ⟨mem_univ _,Nat.le_of_lt_succ (mem_range.1 h)⟩)
    (fun _ _=>rfl) (fun _ _=>rfl)]
abbrev e6(d k:Nat):Finset (Finset (an d)):=
 (cL d).filter fun F=>F.card+k=d/\ba (dW d F) (aI d) k
def h9{d:Nat}(k:Nat)(p:Fin d)(g:Nat)(F:Finset (an d)):Prop:=
 an.r0 p∈F/\an.r0 (aE p g)∈F/\cx p g F/\ba (cM p g (F∩b3 p g)) (aI d) k
lemma oE{d k g:Nat}(hd:3<= d)(hk:2<= k)(hg:g∈Icc 2 (d-1))(p:Fin d):
 (((e6 d k).filter fun F=>2<=(bf d F).card).filter (h9 k p g)).card=
  (if k+1<= g then bw (k+1) (g-1 - k)*catalan (d-g) else 0)+
  (if k+2<= g then Nat.choose (2*(g-2 - k)+k+2) (g-2 - k)*catalan (d-g) else 0):=by
 obtain⟨hg2,hgd⟩:=mem_Icc.1 hg;have hgd0:g<= d:=by omega
 have os:=iV hd (by omega) hgd p;have pc:=nl (by omega) hgd p
 let P (F:Finset (an d)):=F.card+k=d/\ba (dW d F) (aI d) k/\ba (cM p g (F∩b3 p g)) (aI d) k
 let Q (S:Finset (an d)):=S.card+k=g-1/\ba (cM p g S) (aI d) k
 have ch2:=(gQ hd (show 1<= d-g by omega) (by omega) (aE p g)).1
 rw[show (((e6 d k).filter fun F=>2<=(bf d F).card).filter (h9 k p g))=
  (cL d).filter fun F=>an.r0 p∈F/\an.r0 (aE p g)∈F/\cx p g F/\P F by
  ext F;simp only[e6,h9,P,mem_filter]
  exact⟨fun⟨⟨⟨hf,c,a⟩,_⟩,r,r',n,s⟩=>⟨hf,r,r',n,c,a,s⟩,fun⟨hf,r,r',n,c,a,s⟩=>
    ⟨⟨⟨hf,c,a⟩,(k0 (by omega) hgd p hf r r').1⟩,r,r',n,s⟩⟩,
  nk hd (mem_Icc.2 ⟨by omega,hgd⟩) p P Q (fun{F} hf r r' ⟨hc,ha,hs⟩=>by
    obtain⟨_,fc,fl⟩:=os.iN hf (by simp[insert_subset_iff,r,r'])
    unfold dW at ha;rw[fl,iL (os.dj.mono cK cK) fun a ha b hb=>os.or a (cK ha) b (cK hb)] at ha
    have hl2:=(ha.resolve_right fun h=>(oo hs).ne_empty h.1).1
    have:=(ch2 _ (iK hf)).1 hl2;rw[pc] at fc;exact⟨⟨by omega,hs⟩,hl2⟩)
   (fun sf ⟨sc,sa⟩ hH=>by
    obtain⟨_,i1,_,fc,fl⟩:=os.iO sf (mem_filter.1 hH).1
    have:=(ch2 _ (mem_filter.1 hH).1).1 (mem_filter.1 hH).2
    rw[pc] at fc;refine⟨by omega,?_,by rwa[i1]⟩
    have he:bN (b3 (aE p g) (d-g)) (aI d) _=∅:=(mem_filter.1 hH).2
    unfold dW;rw[fl,he,union_empty];exact sa),
  f7 _ (bH p g∈ ·),add_comm,add_mul,filter_filter,filter_filter,
  filter_congr (fun _ _=>show (cx p g _/\Q _)/\bH p g∉_↔
   bH p g∉_/\cx p g _/\Q _ by tauto),m7 hd hk hg2 hgd0 p,
  filter_congr (fun _ hS=>show (cx p g _/\Q _)/\bH p g∈_↔bH p g∈_/\Q _ from
   ⟨fun⟨⟨_,q⟩,c⟩=>⟨c,q⟩,fun⟨c,q⟩=>⟨⟨m5 hd hg2 hgd0 p hS c,q⟩,c⟩⟩),
  m6 hd hk hg2 hgd0 p,
  mK (by omega),show g-2+1-k=g-1 - k by omega,kS hk]
 congr 1<;>(split_ifs<;>simp_all<;>omega)
lemma nm{d:Nat}(hd:3<= d){P:Finset (Fin d)}(h2:2<= P.card)
 {p₁ p₂:Fin d} (_:p₁∈P) (h₂:p₂∈P) (ne:p₁≠p₂):
 b3 p₂ (cz h2 p₂)⊆b3 (aE p₁ (cz h2 p₁)) (d-cz h2 p₁):=
 fun y hy=>by
  obtain⟨_,g2,_,n1⟩:=dI h2 p₁;set g₁:=cz h2 p₁
  obtain⟨_,k2,_,n2⟩:=dI h2 p₂;set g₂:=cz h2 p₂
  set p':=aE p₁ g₁;have:=f8.2 ne;have:=b7 p₁.pos p₁ p₂
  have ge:g₁<= ai d p₁ p₂:=by_contra fun _=>n1 _ (by omega) (by omega) ((e4 p₁ p₂).symm▸h₂)
  have dp:ai d p' p₂=ai d p₁ p₂ - g₁:=by rw[dX p₁,b9 p₁ (by omega),if_pos ge]
  have:ai d p' p₂+g₂<= d - g₁:=by_contra fun _=>n2 (d - ai d p₁ p₂) (by omega) (by omega)
   (by have ds:=iQ p₁ p₂;rw[if_neg ne] at ds;rwa[<-ds,e4])
  have yv:=kX hd (by omega) p₂ hy;rw[fo hd (by omega) p' yv]
  rcases(fo hd k2 p₂ yv).1 hy with ⟨r,rfl,_⟩ | ⟨i,j,rfl,_⟩
  · have tr:=h7 p' p₂ r;exact Or.inl ⟨r,rfl,by split_ifs at tr<;>omega⟩
  · have:2<= ai d i j:=bB.1 yv;have tr:=h7 p' p₂ i
    exact Or.inr ⟨i,j,rfl,by split_ifs at tr<;>omega⟩
lemma oF{d:Nat}(hd:3<= d){F:Finset (an d)}(hf:F∈cL d) (h2:2<=(bf d F).card):
 dW d F=(bf d F).biUnion fun p=>cM p (cz h2 p) (F∩b3 p (cz h2 p)):=by
 set P:=bf d F;let osP p:=iV hd (dI h2 p).1 (dI h2 p).2.1 p
 have bEq:∀ p∈P,cM p (cz h2 p) (F∩b3 p (cz h2 p))= dW d F∩b3 p (cz h2 p):=fun p hp=>by
  unfold dW;rw[((osP p).iN hf (by simp[insert_subset_iff,bP.1 hp,bP.1 (dI h2 p).2.2.1])).2.2]
  exact ext fun _=>⟨fun h=>mem_inter.2 ⟨mem_union_left _ h,cK h⟩,
   fun h=>(mem_union.1 (mem_inter.1 h).1).resolve_right
    fun r=>disjoint_left.1 (osP p).dj (mem_inter.1 h).2 (cK r)⟩
 ext y;simp only[mem_biUnion]
 refine⟨fun hy=> ?_,fun⟨p,hp,m⟩=>by rw[bEq p hp] at m;exact(mem_inter.1 m).1⟩
 obtain⟨yv,ny,cy⟩:=bC.1 hy
 cases y with
 | r0 q=>
  obtain⟨p,hp,l⟩:=(jP h2 q).1
  exact⟨p,hp,by
   rw[bEq p hp];exact mem_inter.2 ⟨hy,(fo hd (dI h2 p).2.1 p yv).2
   (Or.inl ⟨q,rfl,f8.2 fun e=>ny (e▸bP.1 hp),l⟩)⟩⟩
 | r1 _=>
  obtain⟨p₁,h₁⟩:=card_pos.1 (show 0< P.card by omega)
  obtain⟨p₂,h₂,ne⟩:=exists_mem_ne h2 p₁
  exact(ne ((cy _ (bP.1 h₂)).trans (cy _ (bP.1 h₁)).symm)).elim
 | aQ i j=>
  obtain⟨p,hp,l⟩:=(jP h2 i).1;obtain⟨_,_,gm,_⟩:=dI h2 p
  have mU:an.aQ i j∈bN (a3 d) (aI d) {.r0 p,.r0 (aE p (cz h2 p))}:=
   bC.2 ⟨yv,by simp,by simp[cy _ (bP.1 hp),cy _ (bP.1 gm)]⟩
  rw[(osP p).lk] at mU;rcases mem_union.1 mU with h | h
  · exact⟨p,hp,by rw[bEq p hp];exact mem_inter.2 ⟨hy,h⟩⟩
  · rcases(fo hd (by omega) _ yv).1 h with ⟨_,e,_⟩ | ⟨_,_,e,_⟩<;>cases e
    have:2<= ai d i j:=bB.1 yv
    have t:=h7 p (aE p (cz h2 p)) i;rw[b9 p (by omega)] at t;split_ifs at t<;>omega
lemma oG{d k:Nat}(hd:3<= d)(hk:2<= k): ((e6 d k).filter fun F=>2<=(bf d F).card).card=
  (if k<= d-1 then d*∑ g∈Icc (k+1) (d-1),bw (k+1) (g-1 - k)*catalan (d-g) else 0)+
  (if k<= d-3 then d*∑ g∈Icc (k+2) (d-1),
   Nat.choose (2*(g-2 - k)+k+2) (g-2 - k)*catalan (d-g) else 0):=by
 set AC2:=(e6 d k).filter fun F=>2<=(bf d F).card
 set I:=Icc 2 (d-1)×ˢ(univ:Finset (Fin d))
 have exU:∀ F∈AC2,∃ a∈I,h9 k a.2 a.1 F/\∀ b∈I,h9 k b.2 b.1 F->b=a:=fun F hF=>by
   obtain⟨hA,h2⟩:=mem_filter.1 hF;obtain⟨hf,_,hga⟩:=mem_filter.1 hA
   let os p:=iV hd (dI h2 p).1 (dI h2 p).2.1 p
   rw[oF hd hf h2,ox
    (fun p₁ h₁ _ h₂ ne=>(os p₁).dj.mono cK (cK.trans (nm hd h2 h₁ h₂ ne)))
    (fun p₁ h₁ _ h₂ ne x hx y hy=>(os p₁).or x (cK hx) y
     (nm hd h2 h₁ h₂ ne (cK hy)))] at hga
   obtain⟨p,hp,hBp,hun⟩:=hga;obtain⟨_,g2,gm,gn⟩:=dI h2 p
   have hg2:2<= cz h2 p:=by_contra fun _=>gH (k:=k) (R:=aI d)
    (by rwa[show cz h2 p=1 by omega,m4,kM] at hBp)
   refine⟨(_,p),mem_product.2 ⟨mem_Icc.2 ⟨hg2,g2⟩,mem_univ _⟩,
    ⟨bP.1 hp,bP.1 gm,fun t a b m=>gn t a b (bP.2 m),hBp⟩,
    fun⟨_,q⟩ hI ⟨hq,hq',nq,bq⟩=> ?_⟩
   have:=mem_Icc.1 (mem_product.1 hI).1
   have eg:=k3 h2 q (mem_Icc.2 ⟨by omega,by omega⟩) (bP.2 hq') fun t a b m=>nq t a b (bP.1 m)
   have eq:q=p:=by_contra fun ne=>by
    have he:=hun q (bP.2 hq) ne;rw[eg] at he;unfold cM at bq;exact gH (by rwa[he] at bq)
   subst eq;exact Prod.ext eg.symm rfl
 rw[gI AC2 I (fun a F=>h9 k a.2 a.1 F) (fun F h=>let ⟨a,ha,s,_⟩:=exU F h;⟨a,ha,s⟩)
  (fun F h a ha b hb sa sb=>let ⟨_,_,_,u⟩:=exU F h;(u a ha sa).trans (u b hb sb).symm),
  sum_product,sum_congr rfl fun g hg=>by
   rw[sum_congr rfl fun p _=>oE hd hk hg p,sum_const,card_fin,smul_eq_mul,mul_add],
  sum_add_distrib,<-mul_sum,<-mul_sum]
 congr 1<;>split_ifs
 · rw[iM 2 (d - 1) _ _ (k+1) (d - 1) fun _=>by omega]
 · rw[sum_eq_zero fun _ h=>if_neg (by have:=mem_Icc.1 h;omega),mul_zero]
 · rw[iM 2 (d - 1) _ _ (k+2) (d - 1) fun _=>by omega]
 · rw[sum_eq_zero fun _ h=>if_neg (by have:=mem_Icc.1 h;omega),mul_zero]
lemma oH{d k:Nat}(hd:3<= d): ((e6 d k).filter fun F=>bf d F=∅/\cb d F=∅).card=
  if k=3 then Nat.choose (2*d-4) (d-3) else 0:=by
 set AA:=(e6 d k).filter fun F=>bf d F=∅/\cb d F=∅
 have neM:∀ {F},F∈AA->(dJ d F).Nonempty:=fun h=>card_pos.1 <|
  lt_of_lt_of_le (by omega) (k4 hd
   (mem_filter.1 (mem_filter.1 h).1).1 (mem_filter.1 h).2.1 (mem_filter.1 h).2.2).1
 have imp:∀ F (h:F∈AA),let p:=(dJ d F).min' (neM h)
  k=3/\gN p d F∈cH (d-2) 2/\(∀ v∈ay (d-2) (gN p d F),v<= d-1 - p.1)/\
   F=(gN p d F).image (bX p):=fun F h=>by
  obtain⟨hA,h0,h1⟩:=mem_filter.1 h;obtain⟨hf,hcd,hga⟩:=mem_filter.1 hA
  obtain⟨hm2,heq⟩:=k4 hd hf h0 h1;set p:=(dJ d F).min' (neM h);have hp:=min'_mem _ (neM h)
  have hG:=mV hd le_rfl p hf;have feq:=heq p hp
  obtain⟨_,fcd,_,_,meq,mcd,hlk,hdj,hor⟩:=k5 hd p hG
  rw[<-feq] at fcd meq mcd hlk hdj hor;rw[hlk,iL hdj hor] at hga
  obtain⟨hR,hcga⟩:=hga.resolve_right fun e=>notMem_empty (an.r0 p)
   (by rw[<-e.1];exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ hp)))
  have hbp:=mD hG (image_eq_empty.1 hR);have:=(cU _ _ hG).2.2 hbp;have mk:(dJ d F).card=k:=by omega
  have m3:=(mZ hm2).1 (mk▸hcga)
  refine⟨mk.symm.trans m3,dz.2 ⟨hG,by omega,hbp⟩,fun v hv=>by_contra fun _=> ?_,feq⟩
  have:=mem_Icc.1 (mz (show 2<= d by omega) _ hv);have:=p.2
  have hle:p.1<=(p.1+v) % d:=Fin.le_def.1 (min'_le _ (aE p v)
   (meq▸mem_insert_of_mem (mem_image_of_mem _ hv)))
  rw[show p.1+v=p.1+v-d+d by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)] at hle;omega
 split_ifs with hk3
 · subst hk3;rw[<-oD hd]
   exact card_bij' (fun F h=>((dJ d F).min' (neM h),gN ((dJ d F).min' (neM h)) d F))
    (fun x _=>x.2.image (bX x.1))
    (fun F h=>mem_filter.2 ⟨mem_product.2 ⟨mem_univ _,(imp F h).2.1⟩,(imp F h).2.2.1⟩)
    (fun x hx=>by
     obtain⟨hgf,hsc,hbp⟩:=dz.1 (mem_product.1 (mem_filter.1 hx).1).2
     obtain⟨hf,fcd,h0,h1,_,mcd,hlk,_⟩:=k5 hd x.1 hgf;have:=(cU _ _ hgf).2.2 hbp
     have m3:(dJ d (x.2.image (bX x.1))).card=3:=by omega
     exact mem_filter.2 ⟨mem_filter.2 ⟨hf,by
      omega,by
      rw[hlk,ot hbp,image_empty,union_empty,<-m3,mZ (by omega)]
      exact m3⟩,h0,h1⟩)
    (fun F h=>(imp F h).2.2.2.symm)
    (fun x hx=>by
     obtain⟨hp,hle⟩:=mem_filter.1 hx;have hgf:=(dz.1 (mem_product.1 hp).2).1
     have hs:=(aY.1 hgf).1;obtain⟨_,_,_,_,meq,_⟩:=k5 hd x.1 hgf
     have ep:(dJ d (x.2.image (bX x.1))).min' ⟨x.1,by simp[meq]⟩=x.1:=
      le_antisymm (min'_le _ _ (by simp[meq])) (le_min' _ _ _ fun q hq=>by
       rw[meq] at hq;rcases mem_insert.1 hq with rfl | hq;· exact le_rfl
       obtain⟨v,hv,rfl⟩:=mem_image.1 hq;have:=hle v hv;have:=x.1.2
       change x.1.1<=(x.1.1+v) % d;rw[Nat.mod_eq_of_lt (by omega)];omega)
     refine Prod.ext ep (by
      rw[ep];ext e;simp only[gN,mem_filter,mem_image];exact
      ⟨fun⟨he,_,ha,ea⟩=>iS hd le_rfl x.1 (hs ha) he ea▸ha,fun he=>⟨hs he,e,he,rfl⟩⟩))
 · exact card_eq_zero.2 (eq_empty_iff_forall_notMem.2 fun F h=>hk3 (imp F h).1)
lemma oI{d k:Nat}(hd:3<= d)(hk:2<= k)(_:k<= d): cW (a3 d) (aI d) d k=
  (if k=3 then Nat.choose (2*d-4) (d-3) else 0)+
  (if k<= d-2 then d*Nat.choose (2*d-k - 2) (d-k - 2) else 0)+
  (if k<= d-1 then 2*d*bw (k+2) (d-k - 1) else 0)+
  (if k<= d-3 then 2*d*Nat.choose (2*d-k - 2) (d-k - 3) else 0):=by
 let P (F:Finset (an d)):=F.card+k=d/\ba (dW d F) (aI d) k
 let Q (p:Fin d) (H:Finset (an d)):=H.card+k=d-1/\ba (cM p d H) (aI d) k
 have pq:∀ p,∀ {H},H∈dl p d->(P (insert (.r0 p) H)↔Q p H):=fun p {H} hH=>by
  obtain⟨_,_,cc,cl⟩:=iW hd p hH;simp only[P,Q,cc,cl];exact and_congr_left' (by omega)
 have hcB:((e6 d k).filter fun F=>∃ p,bf d F={p}/\cb d F={p}).card=
  if k<= d-2 then d*Nat.choose (2*d-k - 2) (d-k - 2) else 0:=by
  refine(k1 hd true P Q pq).trans ?_
  rw[sum_congr rfl fun p _=>by
   simpa only[↓reduceIte,Q] using m6 hd hk (by omega) le_rfl p,
   sum_const,card_fin,smul_eq_mul,kS hk]
  split_ifs<;>[exact congrArg (d* ·) (by congr 1<;>omega);simp]
 set AC:=(e6 d k).filter fun F=>(bf d F).Nonempty/\cb d F=∅
 have hcC1:(AC.filter fun F=> ¬ 2<=(bf d F).card).card=
  if k<= d-1 then d*bw (k+1) (d-k - 1) else 0:=by
  rw[show (AC.filter fun F=> ¬ 2<=(bf d F).card)=((cL d).filter P).filter fun F=>
   ∃ p,bf d F={p}/\cb d F=if false then {p} else ∅ from
   ext fun F=>by
    simp only[AC,e6,P,Bool.false_eq_true,↓reduceIte,mem_filter]
    exact⟨fun⟨⟨p,h0,h1⟩,_⟩=>let:=card_pos.2 h0
     let ⟨q,e⟩:=card_eq_one.1 (show (bf d F).card=1 by omega);⟨p,q,e,h1⟩,
     fun⟨p,q,h0,h1⟩=>⟨⟨p,⟨q,by simp[h0]⟩,h1⟩,by simp[h0]⟩⟩,
   k1 hd false P Q pq,sum_congr rfl fun p _=>by
    simpa only[Bool.false_eq_true,↓reduceIte,and_assoc] using m7 hd hk (by omega) le_rfl p,
   sum_const,card_fin,smul_eq_mul,mK (by omega),
   show d-2+1=d-1 by omega,mul_ite,mul_zero]
  split_ifs<;>[exact congrArg (d*bw (k+1) ·) (by omega);rfl]
 have hcC:AC.card=(if k<= d-1 then d*bw (k+2) (d-k - 1) else 0)+
  (if k<= d-3 then d*Nat.choose (2*d-k - 2) (d-k - 3) else 0):=by
  rw[f7 AC fun F=>2<=(bf d F).card,add_comm,hcC1,show (AC.filter fun F=>2<=(bf d F).card)=
    (e6 d k).filter fun F=>2<=(bf d F).card from ext fun F=>by
    simp only[AC,mem_filter];exact⟨fun⟨⟨a,_⟩,b⟩=>⟨a,b⟩,fun⟨a,b⟩=>
     let ⟨p,hp⟩:=card_pos.1 (show 0<(bf d F).card by omega)
     let ⟨g1,g2,gm,_⟩:=dI b p
     ⟨⟨a,(k0 g1 g2 p a.1 (bP.1 hp) (bP.1 gm)).2⟩,b⟩⟩,
   oG hd hk,<-add_assoc]
  congr 1
  · split_ifs<;>[rw[<-mul_add];simp];congr 1
    rw[kK (k+1) (d-k - 1),sum_range_succ',catalan_zero,one_mul,Nat.sub_zero,
     add_comm,jC,show d-1+1-(k+1)=d-k - 1 by omega]
    congr 1;exact sum_congr rfl fun j hj=>by have:=mem_range.1 hj;rw[mul_comm];congr 2<;>omega
  · split_ifs<;>[congr 1;rfl];set M:=d-k - 3
    have cc:=kL (k+2) (M+1);set N:=2*M+k+4
    rw[sum_range_succ',catalan_zero,one_mul,Nat.sub_zero,show 2*(M+1)+(k+2)+1=N+1 by
     omega,
     show 2*(M+1)+(k+2)=N by omega,Nat.choose_succ_succ] at cc
    rw[jC,show d-1+1-(k+2)=M+1 by omega,show 2*d-k - 2=N by
     omega,
     show N.choose M=∑ j∈range (M+1),
      catalan (j+1)*(2*(M+1-(j+1))+(k+2)).choose (M+1-(j+1)) by linarith]
    exact sum_congr rfl fun _ h=>by have:=mem_range.1 h;rw[mul_comm];congr 2<;>omega
 unfold cW;rw[m9 P fun _ ⟨c,a⟩ e lk=>⟨e▸c,(lk k).2 a⟩,oH hd,hcB,hcC];split_ifs<;>ring
lemma oJ{d:Nat}(hd:2<= d): (fX (bj d hd 1):Rat)=OMA.S_oeis_a344321.conjecturedCount d:=by
 by_cases hd2:d=2
 · subst hd2;rw[ob];norm_num[OMA.S_oeis_a344321.conjecturedCount]
 have hd3:3<= d:=by omega
 rw[oj hd3]
 have hgf:2*eN (a3 d) (aI d) d= (d+2)*(Nat.choose (2*d-2) (d-1)+2*Nat.choose (2*d-2) (d-2))+
   4*∑ k∈Icc 2 d,cW (a3 d) (aI d) d k:=by
  simp only[eN,if_pos (show 1<= d by omega),<-oB hd3]
  linarith[oC hd3]
 rw[sum_congr rfl fun k hk=>oI hd3 (mem_Icc.1 hk).1 (mem_Icc.1 hk).2] at hgf
 by_cases hd5:d<5
 · rcases(show d=3\/d=4 by omega) with rfl | rfl
   · rw[show Icc 2 3={2,3} by ext;simp;omega] at hgf;norm_num[bw,Nat.choose] at hgf
     rw[show eN _ _ 3=49 by omega];norm_num[OMA.S_oeis_a344321.conjecturedCount,Nat.choose]
   · rw[show Icc 2 4={2,3,4} by ext;simp;omega] at hgf;norm_num[bw,Nat.choose] at hgf
     rw[show eN _ _ 4=246 by omega];norm_num[OMA.S_oeis_a344321.conjecturedCount,Nat.choose]
 set m:=d-2;have hm3:3<= m:=by omega
 have hhs:∀ u b,2<= b->∑ k∈Icc 2 b,(u+b-k).choose (b-k)=(u+b-1).choose (b-2):=fun u b _=>by
   rw[jC,show b+1-2=(b-2)+1 by
    omega,<-Nat.choose_symm (by omega),
    show u+b-1 - (b-2)=u+1 by omega,show u+b-1=u+(b-2)+1 by omega,
    <-om u (b-2)]
   exact sum_congr rfl fun j h=>by have:=mem_range.1 h;rw[show u+b - (b - j)=u+j by
    omega,
    Nat.sub_sub_self (by omega),<-Nat.choose_symm (by omega),Nat.add_sub_cancel]
 have hs:∀ c s,s<=1->
  ∑ k∈Icc 2 d,(if k<= d-2 - s then c*(2*d-k - 2).choose (d-k - 2-s) else 0)=
  c*(2*m+1).choose (m - 2 - s):=fun c s _=>by
  rw[iM 2 d _ _ 2 (m - s) fun _=>by
   omega,<-mul_sum,
   show (2*m+1).choose (m-2 - s)=(m+2+s+(m-s)-1).choose (m-s - 2) by congr 1<;>omega,
   <-hhs (m+2+s) (m-s) (by omega)]
  exact congrArg (c* ·) (sum_congr rfl fun _ hk=>by have:=mem_Icc.1 hk;congr 1<;>omega)
 have hs3:∑ k∈Icc 2 d,(if k<= d-1 then 2*d*bw (k+2) (d-k - 1) else 0)+
  2*d*(2*m+2).choose (m-2)=2*d*(2*m+2).choose (m-1):=by
  have ins:Icc 2 (m+1)=insert (m+1) (Icc 2 m):=by ext;simp only[mem_Icc,mem_insert];omega
  have eA:=hhs (m+2) (m+1) (by omega);rw[ins,sum_insert (by simp),Nat.sub_self] at eA
  rw[iM 2 d _ _ 2 (m+1) fun _=>by omega,<-mul_sum,<-mul_add];congr 1
  rw[ins,sum_insert (by simp),show d-(m+1)-1=0 by
   omega,iJ,
   show (2*m+2).choose (m-2)=(m+3+m-1).choose (m-2) by congr 1;omega,
   <-hhs (m+3) m (by omega),add_assoc,<-sum_add_distrib,sum_congr rfl fun k hk=>by
    have:=mem_Icc.1 hk;rw[bw,if_neg (by omega),if_neg (by omega),
     show 2*(d-k - 1)+(k+2)-1=2*m+3-k by omega,
     show d-k - 1=m+1-k by omega,show m+3+m-k=2*m+3-k by omega,
     show m-k=m+1-k - 1 by omega,
     Nat.sub_add_cancel (gG (2*m+3-k) (m+1-k) (by omega) (by omega)),
     show 2*m+3-k=m+2+(m+1)-k by omega],
   show (2*m+2).choose (m-1)=(m+2+(m+1)-1).choose (m+1-2) by congr 1;omega,
   <-eA,Nat.choose_zero_right]
 simp only[sum_add_distrib] at hgf
 have hs1:∑ k∈Icc 2 d,(if k=3 then (2*d-4).choose (d-3) else 0)=(2*m).choose (m-1):=by
  rw[sum_eq_single 3 (fun _ _ h=>if_neg h) fun h=>(h (mem_Icc.2 ⟨by omega,by omega⟩)).elim,
   if_pos rfl];congr 1;omega
 have hs2:=hs d 0 (by omega);simp only[Nat.sub_zero] at hs2
 have hs4:=hs (2*d) 1 le_rfl
 simp only[show d-2 - 1=d-3 by omega,show m-2 - 1=m-3 by
  omega,
  show ∀ k,d - k - 2 - 1=d - k - 3 from fun _=>by omega] at hs4
 rw[hs1,hs2,hs4,show 2*d-2=2*m+2 by omega,show d-1=m+1 by omega] at hgf
 rw[show d-1=m+1 by omega] at hs3
 have hq:=congrArg ((↑):Nat->Rat) (by
  linarith:
  2*eN (a3 d) (aI d) d+8*d*(2*m+2).choose (m-2)= (d+2)*((2*m+2).choose (m+1)+2*(2*m+2).choose m)+
    4*((2*m).choose (m-1)+d*(2*m+1).choose (m-2)+
     2*d*(2*m+2).choose (m-1)+2*d*(2*m+1).choose (m-3)))
 set r:=(m:Rat);set B:=((2*m).choose m:Rat);have:0< r:=Nat.cast_pos.2 (by omega)
 have st:∀ b a c:Nat,a<= m->m-a+1=c->
  (r+b+a)*(2*m+b).choose (m - a)=(r - a+1)*(2*m+b).choose c:=fun b a _ ha ec=>by
  have e:=Nat.choose_succ_right_eq (2*m+b) (m-a)
  rw[show 2*m+b-(m-a)=m+b+a by omega] at e;nth_rw 1 [ec] at e
  have h:=congrArg ((↑):Nat->Rat) e;push_cast[Nat.cast_sub ha] at h;linarith
 have qt:∀ b:Nat,(r+b+1)*(2*m+b+1).choose m=(2*r+b+1)*(2*m+b).choose m:=fun b=>by
   have e:=Nat.choose_mul_succ_eq (2*m+b) m;rw[show 2*m+b+1-m=m+b+1 by omega] at e
   have h:=congrArg ((↑):Nat->Rat) e;push_cast at h;linarith
 have f0:=st 0 1 m (by omega) (by omega);have f1:=qt 0
 have f2:=st 1 1 m (by omega) (by omega);have f3:=st 1 2 (m-1) (by omega) (by omega)
 have f4:=st 1 3 (m-2) hm3 (by omega);have g1:=qt 1
 have g0:=st 2 0 (m+1) (by omega) rfl;have g2:=st 2 1 m (by omega) (by omega)
 have g3:=st 2 2 (m-1) (by omega) (by omega)
 rw[Nat.sub_zero] at g0;rw[show 2*m+1+1=2*m+2 from rfl] at g1
 norm_num at f0 f1 f2 f3 f4 g0 g1 g2 g3
 have pC:(r+1)*(r+2)*(r+3)*(2*m+1).choose (m-2)=r*(r-1)*(2*r+1)*B:=by
  linear_combination (r+1)*(r+2)*f3+(r-1)*((r+1)*f2+r*f1)
 have p1:(r+2)*(2*m+2).choose m=2*(2*r+1)*B:=
  mul_left_cancel₀ (show r+1≠0 by positivity) (by linear_combination (r+1)*g1+(2*r+2)*f1)
 have p2:(r+2)*(r+3)*(2*m+2).choose (m-1)=2*r*(2*r+1)*B:=by linear_combination (r+2)*g2+r*p1
 rw[show d=m+2 by omega] at hq ⊢;unfold OMA.S_oeis_a344321.conjecturedCount;dsimp only
 push_cast at hq ⊢;change _=B*_/_;rw[show r+2-1=r+1 by ring,eq_div_iff (by positivity)]
 apply mul_left_cancel₀ (show r+4≠0 by positivity)
 linear_combination (r+1)*(r+2)*(r+3)*(r+4)*hq - 8*(r+2)*(r+1)*((r+2)*(r+3)*g3+(r-1)*p2)
  +(r+4)^2*(r+2)*(r+3)*(p1-g0)
  +2*(r+4)^2*(r+1)*(r+3)*p1+4*(r+2)*(r+3)*(r+4)*f0
  +4*(r+2)*(r+4)*pC+8*(r+2)*(r+1)*(r+4)*p2
  +8*(r+2)*((r+1)*(r+2)*(r+3)*f4+(r-2)*pC)
lemma oM:∀ (n:Nat) (c:Equiv.Perm (Fin (n+2))),
 (OMA.S_oeis_a344321.intervalCount c:Rat)=OMA.S_oeis_a344321.conjecturedCount (n+2):=
 fun n c=>by rw[oa n c];exact oJ (by omega)
end
end
end P
theorem OMA.solution : type_of% @OMA.S_oeis_a344321.main := P.oM
